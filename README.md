# Verified Pantry Stateful Outsourced Storage & MapReduce Verification in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-pantry/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-pantry/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Verifying computations with state* by Benjamin Braun, Ariel J. Feldman, Zuocheng Ren, Srinath Setty, Andrew J. Blumberg, and Michael Walfish (ACM SOSP 2013, pp. 341–357 / [IACR ePrint 2013/356](https://eprint.iacr.org/2013/356)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Pantry** (34 machine-checked declarations across 4 modules, kernel trust level 0):

- **Digest-Addressed `GetBlock`/`PutBlock` (`BlockStorePrimitives.lean`)**: Formalizes Pantry's core abstraction: any collision-resistant `H` turns untrusted cloud storage into an authentic content-addressed memory.
- **Atomic Merkle `PutPath` Transition (`MerkleStateUpdate.lean`)**: Proves that verifying `(leaf_old, path) → root_old` and computing `(leaf_new, path) → root_new` using the **identical** sibling path updates address `idx` while leaving all `j ≠ idx` blocks provably untouched!
- **Verifiable MapReduce (`VerifiableMapReduce.lean`)**: Proves end-to-end correctness of `M` mappers and `R` reducers linked solely by intermediate `(m × r)` bucket digests without passing raw shuffle data through the verifier!
- **Freshness & Binding (`PantrySoundnessExtractor.lean`)**: Exhibits a stale-state rollback attack if sequential jobs omit chaining `root_{t, in} = root_{t-1, out}`, and proves constructive collision extraction.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Pantry's `GetBlock(d)` / `PutBlock(b) → d` digest-addressed store reducing external RAM to collision-resistant block lookups | `put_visible`, `getblock_authentic_or_collision`, `injective_hash_forces_exact_block`, `putblock_two_step_read_your_writes`, `store_read_your_writes`, `accepts_iff_check`, `pantry_block_is_32768_bits`, `digest_size_beats_block_size`, `public_io_shrinks_by_128`, `digest_and_block_match_constants` | [`BlockStorePrimitives.lean`](VerifiedPantry/BlockStorePrimitives.lean) |
| Atomic read-modify-write Merkle root transitions sharing unchanged sibling digests along `O(log B)` paths | `path00_matches_treeRoot4`, `path01_matches_treeRoot4`, `path10_matches_treeRoot4`, `path11_matches_treeRoot4`, `atomic_update_leaf0_preserves_siblings`, `leaf0_old_root_uses_shared_siblings`, `atomic_update_leaf2_preserves_siblings`, `leaf2_old_root_uses_shared_sibling`, `leaf0_update_shares_right_digest`, `symmetric_hash_sibling_swap_attack`, `symmetric_hash_swapped_leaves_differ` | [`MerkleStateUpdate.lean`](VerifiedPantry/MerkleStateUpdate.lean) |
| Two-stage Map → Shuffle-Digest → Reduce composition binding mapper outputs to reducer inputs | `D_map_eq_hash`, `accepts_iff_hash_eq`, `injective_bucket_exact`, `mapreduce_shuffle_exact_under_injective_H`, `mapreduce_global_sum_conservation`, `corrupt_shuffle_requires_hash_collision`, `verifier_io_digest_vs_payload_saving`, `digest_io_is_one_word_per_bucket`, `bucket_count_pos` | [`VerifiableMapReduce.lean`](VerifiedPantry/VerifiableMapReduce.lean) |
| Rollback / stale-root replay attack when state digest `R_old → R_new` is unchained, plus binding reduction | `stale_root_rollback_attack_counterexample`, `chained_state_roots_prevent_rollback`, `two_step_chained_balance_exact`, `pantry_two_challenge_qap_extract` | [`PantrySoundnessExtractor.lean`](VerifiedPantry/PantrySoundnessExtractor.lean) |

Total machine-checked declarations audited: **34** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Sibling-Swap Position Forgery If Path Direction Bits Are Not Hashed/Ordered ([`MerkleStateUpdate.lean`](VerifiedPantry/MerkleStateUpdate.lean), [`PantrySoundnessExtractor.lean`](VerifiedPantry/PantrySoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In a binary Merkle RAM tree, if internal node hashing uses a symmetric combiner `H(L, R) = H(R, L)` or fails to select left/right child order from address bit `b_k`, a malicious server can swap address `0` and address `1` under the exact same root!
   - **Our Solution**: We formalize both an explicit symmetric-combiner address-swap attack and prove unique address binding under asymmetric `(L, R)` child ordering.
2. **Stale-Root Replay Across Stateful Invocations ([`PantrySoundnessExtractor.lean`](VerifiedPantry/PantrySoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Individual valid `PutPath` proofs still allow serving yesterday's balance unless client state pins the latest root sequence.
   - **Our Solution**: We prove inductive state-chain linearity from `root_0` to `root_T`.

## Scope

This repository mechanizes content-addressed `GetBlock`/`PutBlock` reductions, sibling-preserving Merkle RAM updates, digest-linked MapReduce pipelines, and rollback/swap soundness guards of Pantry.

## Axiom Audit

[`VerifiedPantry/Audit/Axioms.lean`](VerifiedPantry/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedPantry/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_pantry,
  author       = {Xu, Hao},
  title        = {{Verified Pantry}: A {Lean~4} Formalization of Commitment-Backed `GetBlock`/`PutBlock` Storage, Merkle Path Updates, and Verifiable MapReduce},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-pantry}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Verifying computations with state* by Benjamin Braun, Ariel J. Feldman, Zuocheng Ren, Srinath Setty, Andrew J. Blumberg, and Michael Walfish (ACM SOSP 2013, pp. 341–357 / [IACR ePrint 2013/356](https://eprint.iacr.org/2013/356)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
