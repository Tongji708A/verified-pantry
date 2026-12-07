import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stale-root rollback and chained-state soundness (Pantry)

Pantry (Braun, Feldman, Ren, Setty, Blumberg, and Walfish, ACM SOSP 2013,
ePrint 2013/356) verifies a sequence of stateful calls. Each call is checked
against a state root. If call `t` is not forced to open at `root_{t-1,out}`,
a prover can replay an earlier root. The local transition law
`out = in + delta` still holds, but the deposit recorded in the skipped
step disappears from the final balance.

Chaining `root_{t,in} = root_{t-1,out}` restores agreement with
`List.foldl`. A two-challenge unit gap extracts the hidden linear witness
of a degree-1 QAP identity the same way: the difference of the two
openings is the witness.
-/

namespace VerifiedPantry.PantrySoundnessExtractor

/-- One balance update: add the signed delta to the incoming root. -/
def applyDelta (bal delta : ℤ) : ℤ :=
  bal + delta

/-- Opening balance, the `+50` deposit, and the `-30` withdrawal. -/
def bal₀ : ℤ := 100
def depositDelta : ℤ := 50
def withdrawDelta : ℤ := -30

/-- Honest root after the deposit: `100 + 50 = 150`. -/
def balAfterDeposit : ℤ := applyDelta bal₀ depositDelta

/-- Honest root after both steps: `150 + (-30) = 120`. -/
def honestFinal : ℤ := applyDelta balAfterDeposit withdrawDelta

/-- Rolled-back root: withdrawal anchored at the stale opening `100`. -/
def rolledFinal : ℤ := applyDelta bal₀ withdrawDelta

/-- Both steps obey `out = in + delta`, yet `70 ≠ 120`: the `+50` is gone. -/
theorem stale_root_rollback_attack_counterexample :
    balAfterDeposit = bal₀ + depositDelta ∧
      honestFinal = balAfterDeposit + withdrawDelta ∧
        rolledFinal = bal₀ + withdrawDelta ∧
          balAfterDeposit = 150 ∧
            honestFinal = 120 ∧
              rolledFinal = 70 ∧
                rolledFinal ≠ honestFinal ∧
                  honestFinal = bal₀ + depositDelta + withdrawDelta ∧
                    rolledFinal = honestFinal - depositDelta := by
  unfold balAfterDeposit honestFinal rolledFinal applyDelta bal₀ depositDelta withdrawDelta
  decide

/-- Acts projected out of a concrete transition trace. -/
def chainActs {S Act : Type} : List (S × Act × S) → List Act
  | [] => []
  | (_sIn, act, _sOut) :: rest => act :: chainActs rest

/-- A trace is chained when every step applies `step` and the next input
root equals the previous output root (the head input equals `sPrev`). -/
inductive validChain {S Act : Type} (step : S → Act → S) :
    S → List (S × Act × S) → S → Prop
  | nil (s : S) : validChain step s [] s
  | cons {sPrev sIn sOut sFinal : S} {act : Act} {rest : List (S × Act × S)}
      (hAnchor : sIn = sPrev)
      (hStep : sOut = step sIn act)
      (hTail : validChain step sOut rest sFinal) :
      validChain step sPrev ((sIn, act, sOut) :: rest) sFinal

/-- Induction on the trace: a chained run ends at `List.foldl step sInit acts`,
and that final root is the only one the same trace can reach. -/
theorem chained_state_roots_prevent_rollback
    {S Act : Type} (step : S → Act → S) :
    ∀ (sInit sFinal : S) (tr : List (S × Act × S)),
      validChain step sInit tr sFinal →
        sFinal = List.foldl step sInit (chainActs tr) ∧
          ∀ sFinal', validChain step sInit tr sFinal' → sFinal' = sFinal := by
  intro sInit sFinal tr h
  induction h with
  | nil s =>
    refine ⟨?_, ?_⟩
    · simp [chainActs]
    · intro sFinal' h'
      cases h' with
      | nil => rfl
  | cons hAnchor hStep _hTail ih =>
    rcases ih with ⟨ihEq, ihUniq⟩
    refine ⟨?_, ?_⟩
    · simp [chainActs, hAnchor, hStep, ihEq]
    · intro sFinal' h'
      cases h' with
      | cons _hAnchor' _hStep' hTail' =>
        exact ihUniq sFinal' hTail'

/-- Two linked balance updates telescope to the sum of both deltas. -/
theorem two_step_chained_balance_exact
    (r0 r1_in r1_out r2_in r2_out d1 d2 : ℤ)
    (hOpen : r1_in = r0)
    (hStep1 : r1_out = r1_in + d1)
    (hLink : r2_in = r1_out)
    (hStep2 : r2_out = r2_in + d2) :
    r2_out = r0 + d1 + d2 := by
  linarith

/-- Two openings of `c ↦ c * t` whose challenges differ by `1` yield `t`. -/
theorem pantry_two_challenge_qap_extract
    {R : Type} [CommRing R] (c1 c2 y1 y2 t : R)
    (h1 : y1 = c1 * t) (h2 : y2 = c2 * t) (hUnit : c1 - c2 = 1) :
    y1 - y2 = t := by
  have hDiff : y1 - y2 = (c1 - c2) * t := by
    rw [h1, h2]
    ring
  rw [hDiff, hUnit, one_mul]

end VerifiedPantry.PantrySoundnessExtractor
