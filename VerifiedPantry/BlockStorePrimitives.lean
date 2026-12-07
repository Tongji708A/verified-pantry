/-!
# Block-store primitives (Pantry)

Pantry (Braun, Feldman, Ren, Setty, Blumberg, and Walfish, ACM SOSP 2013,
ePrint 2013/356) verifies computations that read and write state. `PutBlock`
names a block by its digest. `GetBlock` asks the prover to supply a block
whose image under the hash equals the digest the verifier already holds.
The only way a different block passes that in-circuit check is a collision.
-/

namespace VerifiedPantry.BlockStorePrimitives

/-- Digest width used for the public commitment, in bits. -/
def sha256DigestBits : Nat := 256

/-- Concrete Pantry block payload, in bytes (4 KiB). -/
def pantryBlockBytes : Nat := 4096

/-- Bit length of one 4 KiB block: `4096 * 8 = 32768`. -/
def pantryBlockBits : Nat := pantryBlockBytes * 8

/-- How many times smaller the public digest is than the block it names. -/
def publicIoShrinkFactor : Nat := pantryBlockBits / sha256DigestBits

/-- Untrusted map from digests to blocks, as a relation. -/
structure Store (B D : Type) where
  holds : D → B → Prop

namespace Store

/-- `PutBlock`: `b` is held at `H b`, and previous bindings are kept. -/
def putBlock {B D : Type} (H : B → D) (S : Store B D) (b : B) : Store B D where
  holds d b' := (d = H b ∧ b' = b) ∨ S.holds d b'

/-- `GetBlock` succeeds when the store holds `b` at digest `d`. -/
def getBlock {B D : Type} (S : Store B D) (d : D) (b : B) : Prop :=
  S.holds d b

theorem put_visible {B D : Type} (H : B → D) (S : Store B D) (b : B) :
    (S.putBlock H b).getBlock (H b) b :=
  Or.inl ⟨rfl, rfl⟩

end Store

/-- In-circuit acceptance test for a prover-supplied block. -/
def accepts {B D : Type} (H : B → D) (d : D) (bReturned : B) : Prop :=
  H bReturned = d

section GetPut

variable {B D : Type} (H : B → D)

open Classical

/-- Passing the in-circuit hash check yields the committed block, or a collision. -/
theorem getblock_authentic_or_collision
    (b_expected b_returned : B) (d : D)
    (hCommit : d = H b_expected)
    (hCheck : H b_returned = d) :
    b_returned = b_expected ∨
      (b_returned ≠ b_expected ∧ H b_returned = H b_expected) := by
  by_cases hEq : b_returned = b_expected
  · exact Or.inl hEq
  · exact Or.inr ⟨hEq, hCheck.trans hCommit⟩

/-- An injective hash collapses the collision branch: the block is exact. -/
theorem injective_hash_forces_exact_block
    (hInj : Function.Injective H)
    (b_expected b_returned : B) (d : D)
    (hCommit : d = H b_expected)
    (hCheck : H b_returned = d) :
    b_returned = b_expected := by
  apply hInj
  rw [hCheck, hCommit]

/-- `PutBlock` then `GetBlock` on the published digest returns the written block. -/
theorem putblock_two_step_read_your_writes
    (hInj : Function.Injective H)
    (b1 b_read : B) (d1 : D)
    (hPut : d1 = H b1)
    (hGet : H b_read = d1) :
    b_read = b1 :=
  injective_hash_forces_exact_block H hInj b1 b_read d1 hPut hGet

/-- A fresh digest has only the block just written. -/
theorem store_read_your_writes
    (S : Store B D) (b1 b_read : B)
    (hFresh : ∀ b', ¬ S.holds (H b1) b')
    (hGet : (S.putBlock H b1).getBlock (H b1) b_read) :
    b_read = b1 := by
  cases hGet with
  | inl h => exact h.2
  | inr hOld => exact False.elim (hFresh b_read hOld)

/-- The in-circuit check is exactly `accepts`. -/
theorem accepts_iff_check (b_returned : B) (d : D) :
    accepts H d b_returned ↔ H b_returned = d :=
  Iff.rfl

end GetPut

/-- `4096 * 8` is the 4 KiB block length in bits. -/
theorem pantry_block_is_32768_bits : pantryBlockBits = 32768 := by
  decide

/-- A 256-bit digest is strictly shorter than a 32768-bit block. -/
theorem digest_size_beats_block_size : (256 : Nat) < 32768 := by
  decide

/-- Replacing the block by its digest shrinks public I/O by a factor of 128. -/
theorem public_io_shrinks_by_128 : publicIoShrinkFactor = 128 := by
  decide

/-- The named constants agree with the concrete bit lengths. -/
theorem digest_and_block_match_constants :
    sha256DigestBits = 256 ∧ pantryBlockBits = 32768 := by
  decide

end VerifiedPantry.BlockStorePrimitives
