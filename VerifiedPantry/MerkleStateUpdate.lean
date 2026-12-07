import Mathlib.Tactic.Ring

/-!
# Atomic Merkle RAM updates (Pantry)

Pantry (Braun, Feldman, Ren, Setty, Blumberg, and Walfish, ACM SOSP 2013,
ePrint 2013/356) keeps RAM under a Merkle commitment. `PutBlock` replaces
one leaf and recomputes `root_old → root_new` from that leaf together with
the sibling digests already on its path. Unchanged siblings are shared.

This file treats a complete 2-level tree: four leaves, two ordered hashes
per level. The address bit says which child sits on the left, so a parent
hash is directional. A combiner that ignores order accepts a sibling swap
and leaves the published root unchanged.
-/

namespace VerifiedPantry.MerkleStateUpdate

/-- One step from a current digest and its sibling toward the parent.
`bit = false` places `cur` on the left. `bit = true` places `cur` on the right. -/
def merkleStep {D : Type} (H : D → D → D) (bit : Bool) (cur sib : D) : D :=
  if bit then H sib cur else H cur sib

/-- Root of the 4-leaf tree with ordered pairs `(l0, l1)` and `(l2, l3)`. -/
def treeRoot4 {D : Type} (H : D → D → D) (l0 l1 l2 l3 : D) : D :=
  H (H l0 l1) (H l2 l3)

section Paths

variable {D : Type} (H : D → D → D) (l0 l1 l2 l3 : D)

/-- Address `00`: left child of the left subtree. The top sibling is `H l2 l3`. -/
theorem path00_matches_treeRoot4 :
    merkleStep H false (merkleStep H false l0 l1) (H l2 l3) =
      treeRoot4 H l0 l1 l2 l3 :=
  rfl

/-- Address `01`: right child of the left subtree. The sibling at that step is `l0`. -/
theorem path01_matches_treeRoot4 :
    merkleStep H false (merkleStep H true l1 l0) (H l2 l3) =
      treeRoot4 H l0 l1 l2 l3 :=
  rfl

/-- Address `10`: left child of the right subtree. The top sibling is `H l0 l1`. -/
theorem path10_matches_treeRoot4 :
    merkleStep H true (merkleStep H false l2 l3) (H l0 l1) =
      treeRoot4 H l0 l1 l2 l3 :=
  rfl

/-- Address `11`: right child of the right subtree. The sibling at that step is `l2`. -/
theorem path11_matches_treeRoot4 :
    merkleStep H true (merkleStep H true l3 l2) (H l0 l1) =
      treeRoot4 H l0 l1 l2 l3 :=
  rfl

end Paths

section AtomicUpdate

variable {D : Type} (H : D → D → D)

/-- `PutBlock` at address 0. Siblings `(s0, s1) = (l1, H l2 l3)` stay fixed,
so leaves `l1`, `l2`, and `l3` are 100% preserved in `root_new`. -/
theorem atomic_update_leaf0_preserves_siblings (l0' l1 l2 l3 : D) :
    let s0 := l1
    let s1 := H l2 l3
    merkleStep H false (merkleStep H false l0' s0) s1 =
      treeRoot4 H l0' l1 l2 l3 := by
  simp [merkleStep, treeRoot4]

/-- The same sibling pair opens the root from before the write. -/
theorem leaf0_old_root_uses_shared_siblings (l0 l1 l2 l3 : D) :
    let s0 := l1
    let s1 := H l2 l3
    merkleStep H false (merkleStep H false l0 s0) s1 =
      treeRoot4 H l0 l1 l2 l3 := by
  simp [merkleStep, treeRoot4]

/-- `PutBlock` at address 2. The left subtree digest `H l0 l1` is the shared top sibling. -/
theorem atomic_update_leaf2_preserves_siblings (l0 l1 l2' l3 : D) :
    merkleStep H true (merkleStep H false l2' l3) (H l0 l1) =
      treeRoot4 H l0 l1 l2' l3 :=
  rfl

/-- Address 2 before the write uses that same top sibling. -/
theorem leaf2_old_root_uses_shared_sibling (l0 l1 l2 l3 : D) :
    merkleStep H true (merkleStep H false l2 l3) (H l0 l1) =
      treeRoot4 H l0 l1 l2 l3 :=
  rfl

/-- Both roots mention one shared right-subtree digest. Only the left pair changes. -/
theorem leaf0_update_shares_right_digest (l0 l0' l1 l2 l3 : D) :
    treeRoot4 H l0 l1 l2 l3 = H (H l0 l1) (H l2 l3) ∧
      treeRoot4 H l0' l1 l2 l3 = H (H l0' l1) (H l2 l3) :=
  ⟨rfl, rfl⟩

end AtomicUpdate

/-- Buggy combiner: argument order is ignored, so a sibling swap is invisible. -/
def H_sym (a b : Int) : Int := a + b

/-- Swapping address 0 with address 1 keeps `treeRoot4` when `H` is `H_sym`. -/
theorem symmetric_hash_sibling_swap_attack :
    treeRoot4 H_sym (10 : Int) 99 3 4 = treeRoot4 H_sym 99 10 3 4 := by
  unfold treeRoot4 H_sym
  ring

/-- The two swapped leaves are different integers, so the attack is not a no-op on RAM. -/
theorem symmetric_hash_swapped_leaves_differ : (10 : Int) ≠ 99 := by
  decide

end VerifiedPantry.MerkleStateUpdate
