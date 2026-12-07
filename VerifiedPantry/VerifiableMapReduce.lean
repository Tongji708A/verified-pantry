import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic

/-!
# Digest-linked verifiable MapReduce (Pantry)

Pantry (Braun, Feldman, Ren, Setty, Blumberg, and Walfish, ACM SOSP 2013,
ePrint 2013/356) checks a MapReduce shuffle by comparing digests. Mapper
`m : Fin M` emits one value per reducer bucket `k : Fin K`. That value is
committed as `D_map m k = H (emit m k)`. Reducer `k` is handed `recv m k`
and accepts the bucket only when `H (recv m k) = D_map m k`. Its output is
the sum of the accepted values. An injective hash makes every accepted
bucket identical to the emission, so each reducer sum, and the global sum,
matches the mapper side. A reducer sum that still disagrees is possible
only when some bucket is a hash collision.
-/

namespace VerifiedPantry.VerifiableMapReduce

open Finset BigOperators Classical

variable {M K : Nat} {V D : Type}

/-- Mapper commitment of bucket `(m, k)`: the digest of the emitted value. -/
def D_map (H : V → D) (emit : Fin M → Fin K → V) (m : Fin M) (k : Fin K) : D :=
  H (emit m k)

/-- In-circuit shuffle check: the received bucket hashes to the commitment. -/
def accepts (H : V → D) (emit recv : Fin M → Fin K → V) (m : Fin M) (k : Fin K) : Prop :=
  H (recv m k) = D_map H emit m k

/-- Reducer `k` sums the `M` values placed in its bucket. -/
def reducerOut [AddCommMonoid V] (recv : Fin M → Fin K → V) (k : Fin K) : V :=
  ∑ m : Fin M, recv m k

/-- Publishing `D_map` is exactly hashing the emitted payload. -/
theorem D_map_eq_hash (H : V → D) (emit : Fin M → Fin K → V) (m : Fin M) (k : Fin K) :
    D_map H emit m k = H (emit m k) :=
  rfl

/-- The shuffle check unfolds to equality of the two bucket digests. -/
theorem accepts_iff_hash_eq (H : V → D) (emit recv : Fin M → Fin K → V)
    (m : Fin M) (k : Fin K) :
    accepts H emit recv m k ↔ H (recv m k) = H (emit m k) :=
  Iff.rfl

/-- Under an injective hash, a digest-checked bucket equals the emission. -/
theorem injective_bucket_exact
    (H : V → D) (hInj : Function.Injective H)
    (emit recv : Fin M → Fin K → V)
    (hCheck : ∀ m k, H (recv m k) = H (emit m k))
    (m : Fin M) (k : Fin K) :
    recv m k = emit m k :=
  hInj (hCheck m k)

/-- Each reducer sum equals the sum of the values the mappers emitted for it. -/
theorem mapreduce_shuffle_exact_under_injective_H
    [AddCommMonoid V]
    (H : V → D) (hInj : Function.Injective H)
    (emit recv : Fin M → Fin K → V)
    (hCheck : ∀ m k, H (recv m k) = H (emit m k)) :
    ∀ k : Fin K, (∑ m : Fin M, recv m k) = (∑ m : Fin M, emit m k) := by
  intro k
  refine Finset.sum_congr rfl ?_
  intro m _
  exact injective_bucket_exact H hInj emit recv hCheck m k

/-- Summing reducer outputs commutes with summing each mapper's emissions. -/
theorem mapreduce_global_sum_conservation
    [AddCommMonoid V]
    (emit : Fin M → Fin K → V) :
    ∑ k : Fin K, (∑ m : Fin M, emit m k) =
      ∑ m : Fin M, (∑ k : Fin K, emit m k) :=
  Finset.sum_comm (f := fun k m => emit m k)

/-- A reducer sum that disagrees, while every digest still matches, is a collision. -/
theorem corrupt_shuffle_requires_hash_collision
    [AddCommMonoid V]
    (H : V → D)
    (emit recv : Fin M → Fin K → V)
    (hCheck : ∀ m k, H (recv m k) = H (emit m k))
    (hBad : ∃ k, (∑ m : Fin M, recv m k) ≠ (∑ m : Fin M, emit m k)) :
    ∃ m k, recv m k ≠ emit m k ∧ H (recv m k) = H (emit m k) := by
  obtain ⟨k, hk⟩ := hBad
  by_contra hAll
  apply hk
  refine Finset.sum_congr rfl ?_
  intro m _
  by_contra hneq
  exact hAll ⟨m, k, hneq, hCheck m k⟩

/-- The verifier stores one digest word per bucket, not the payload of width `P`. -/
theorem verifier_io_digest_vs_payload_saving
    (M K P : Nat) (hM : 1 ≤ M) (hK : 1 ≤ K) (hP : 1 < P) :
    M * K * 1 < M * K * P := by
  have hM0 : 0 < M := by omega
  have hK0 : 0 < K := by omega
  exact Nat.mul_lt_mul_of_pos_left hP (Nat.mul_pos hM0 hK0)

/-- Digest traffic is `M * K` words; payload traffic is that quantity times `P`. -/
theorem digest_io_is_one_word_per_bucket (M K : Nat) :
    M * K * 1 = M * K := by
  rw [Nat.mul_one]

/-- With at least one mapper and one reducer, the commitment matrix is nonempty. -/
theorem bucket_count_pos (M K : Nat) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    0 < M * K := by
  have hM0 : 0 < M := by omega
  have hK0 : 0 < K := by omega
  exact Nat.mul_pos hM0 hK0

end VerifiedPantry.VerifiableMapReduce
