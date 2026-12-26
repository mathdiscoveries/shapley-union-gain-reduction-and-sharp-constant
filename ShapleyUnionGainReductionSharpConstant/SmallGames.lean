/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShapleyUnionGainReductionSharpConstant.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Small games, computed order by order

For a game with integer worths the Shapley value is an integer sum over all orders of arrival, divided
by the number of orders. For a few players the sum is evaluated by the kernel. The file also shows that
the function `anyFirm` of identical competing firms is nonnegative, monotone and submodular and satisfies
the marginal-sum bound with constant `1`.
-/

open Finset

namespace ShapleyUnionGainReductionSharpConstant

/-! ## Integer games -/

/-- Reduces a Shapley value to a finite integer sum, which `decide` can evaluate. -/
theorem shapley_intCast.{u} {N : Type u} [Fintype N] [DecidableEq N] (v : Finset N → ℤ) (i : N) (a : ℤ)
    (h : ∑ σ : N ≃ Fin (Fintype.card N), (v (insert i (before σ i)) - v (before σ i)) = a) :
    shapley (fun S => (v S : ℝ)) i = (a : ℝ) / ((Fintype.card N).factorial : ℝ) := by
  rw [shapley, Fintype.card_equiv (Fintype.equivFin N), ← h]
  push_cast
  rfl

/-- The worth of a coalition for `f_1(k) = min(k, 1)` and `q = anyFirm`, as an integer. -/
def intWorth.{u} {L : Type} {T : Type u} (w : L → ℕ) (S : Finset (L ⊕ T)) : ℤ :=
  (min (∑ i ∈ S.toLeft, w i) 1 : ℕ) * (if S.toRight.card = 0 then 0 else 1)

/-- Puts the games of `Sanity.lean` into the form that `shapley_intCast` needs. -/
theorem worth_eq_intWorth.{u} {L : Type} {T : Type u} (w : L → ℕ) :
    worth w (anyFirm : Finset T → ℝ) (threshold 1) = fun S => (intWorth w S : ℝ) := by
  funext S
  simp only [worth, intWorth, anyFirm, threshold]
  push_cast
  rfl

/-! ## Identical competing firms -/

/-- A hypothesis of the main theorem, for the example of competing firms. -/
theorem anyFirm_isNonnegMonotone.{u} {T : Type u} : IsNonnegMonotone (anyFirm : Finset T → ℝ) := by
  refine ⟨fun B => ?_, fun B B' h => ?_⟩
  · unfold anyFirm
    split_ifs <;> norm_num
  · have hc := card_le_card h
    unfold anyFirm
    split_ifs with h1 h2 <;> first | omega | norm_num

/-- A hypothesis of the main theorem, for the example of competing firms. -/
theorem anyFirm_isSubmodular.{u} {T : Type u} [DecidableEq T] :
    IsSubmodular (anyFirm : Finset T → ℝ) := by
  intro B B'
  have h1 := card_le_card (inter_subset_left (s₁ := B) (s₂ := B'))
  have h2 := card_le_card (inter_subset_right (s₁ := B) (s₂ := B'))
  have h3 := card_union_le B B'
  unfold anyFirm
  split_ifs <;> first | omega | norm_num

/-- A hypothesis of the main theorem, for the example of competing firms, checked directly. -/
theorem anyFirm_marginalSumBound.{u} {T : Type u} [DecidableEq T] :
    MarginalSumBound 1 (anyFirm : Finset T → ℝ) := by
  intro B
  rcases Nat.lt_or_ge B.card 2 with h | h
  · have hle : ∀ i ∈ B, (anyFirm B - anyFirm (B.erase i) : ℝ) ≤ anyFirm B := fun i _ => by
      linarith [anyFirm_isNonnegMonotone.1 (B.erase i)]
    refine (sum_le_card_nsmul B _ _ hle).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (anyFirm_isNonnegMonotone.1 B)
    exact_mod_cast Nat.lt_succ_iff.mp h
  · have h0 : ∀ i ∈ B, (anyFirm B - anyFirm (B.erase i) : ℝ) = 0 := fun i hi => by
      have hc := card_erase_of_mem hi
      have h1 : ¬ B.card = 0 := by omega
      have h2 : ¬ (B.erase i).card = 0 := by omega
      simp only [anyFirm, h1, h2, ite_false, sub_self]
    rw [sum_eq_zero h0, one_mul]
    exact anyFirm_isNonnegMonotone.1 B

end ShapleyUnionGainReductionSharpConstant
