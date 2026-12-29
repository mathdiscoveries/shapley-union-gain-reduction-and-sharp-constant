/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShapleyUnionGainReductionSharpConstant.Main
public import ShapleyUnionGainReductionSharpConstant.SmallGames
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Witnesses and tests

The file starts with small games: one or two identical firms, two or three workers, a union of two of them,
and the function `f_1(k) = min(k, 1)`. Then it shows, for each compared theorem that has hypotheses, that they
can be met together. For each definition of `Challenge.lean` it has a test that holds and one that fails.
-/

open Finset

namespace ShapleyUnionGainReductionSharpConstant

namespace Sanity

/-! ## Small games -/

/-- One firm and two workers: a worker earns `1 / 6`. -/
theorem workerValue_two : workerValue 2 (anyFirm : Finset (Fin 1) → ℝ) (threshold 1) = 1 / 6 := by
  rw [workerValue, dite_eq_left (by norm_num), worth_eq_intWorth,
    shapley_intCast _ _ 1 (by decide +kernel)]
  norm_num [Fintype.card_sum, Nat.factorial]

/-- The other of the two workers earns the same. -/
theorem workerValue_two_other :
    shapley (worth (fun _ : Fin 2 => 1) (anyFirm : Finset (Fin 1) → ℝ) (threshold 1)) (Sum.inl 1) =
      workerValue 2 (anyFirm : Finset (Fin 1) → ℝ) (threshold 1) := by
  rw [workerValue_two, worth_eq_intWorth, shapley_intCast _ _ 1 (by decide +kernel)]
  norm_num [Fintype.card_sum, Nat.factorial]

theorem workerValue_two_ne :
    workerValue 2 (anyFirm : Finset (Fin 1) → ℝ) (threshold 1) ≠ 1 / 2 := by
  rw [workerValue_two]
  norm_num

/-- One firm and a union of both workers: the union earns `1 / 2`. -/
theorem unionValue_two : unionValue 2 2 (anyFirm : Finset (Fin 1) → ℝ) (threshold 1) = 1 / 2 := by
  rw [unionValue, worth_eq_intWorth, shapley_intCast _ _ 1 (by decide +kernel)]
  norm_num [Fintype.card_sum, Fintype.card_option, Nat.factorial]

theorem unionValue_two_ne :
    unionValue 2 2 (anyFirm : Finset (Fin 1) → ℝ) (threshold 1) ≠ 1 / 3 := by
  rw [unionValue_two]
  norm_num

/-- One firm: a union of both workers gains `1 / 2 - 2 / 6 = 1 / 6`. -/
theorem gain_two : gain 2 2 (anyFirm : Finset (Fin 1) → ℝ) (threshold 1) = 1 / 6 := by
  rw [gain, unionValue_two, workerValue_two]
  norm_num

/-- One firm: a union of two of three workers gains exactly nothing. This is the case of equality
`2 = 1 * (1 + 1)` in the size bound. -/
theorem gain_three.{u} : gain 3 2 (anyFirm : Finset PUnit.{u + 1} → ℝ) (threshold 1) = 0 := by
  rw [gain, unionValue, workerValue, dite_eq_left (by norm_num), worth_eq_intWorth, worth_eq_intWorth,
    shapley_intCast _ _ 1 (by decide +kernel), shapley_intCast _ _ 2 (by decide +kernel)]
  norm_num [Fintype.card_sum, Fintype.card_option, Nat.factorial]

/-- Two firms: a union of two of three workers loses `1 / 60`, although `2 ≥ 1 * (1 + 1)`. The size bound
is not sufficient. -/
theorem gain_three_two_firms :
    gain 3 2 (anyFirm : Finset (Fin 2) → ℝ) (threshold 1) = -(1 / 60) := by
  rw [gain, unionValue, workerValue, dite_eq_left (by norm_num), worth_eq_intWorth, worth_eq_intWorth,
    shapley_intCast _ _ 6 (by decide +kernel), shapley_intCast _ _ 16 (by decide +kernel)]
  norm_num [Fintype.card_sum, Fintype.card_option, Nat.factorial]

theorem gain_three_two_firms_neg :
    ¬ 0 ≤ gain 3 2 (anyFirm : Finset (Fin 2) → ℝ) (threshold 1) := by
  rw [gain_three_two_firms]
  norm_num

/-! ## The hypotheses of the theorems can be met -/

theorem threshold_isConcaveTech_nonvacuous : ∃ (n : ℕ) (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ n), True :=
  ⟨3, 2, by norm_num, by norm_num, trivial⟩

/-- One firm, and a union of two of three workers. -/
theorem union_gain_iff_nonvacuous.{u} :
    ∃ (T : Type u) (_ : Fintype T) (_ : DecidableEq T) (q : Finset T → ℝ) (_ : IsNonnegMonotone q)
      (_ : MarginalSumBound 1 q) (n : ℕ) (s : ℕ) (_ : 2 ≤ s) (_ : s ≤ n), True :=
  ⟨PUnit, inferInstance, inferInstance, anyFirm, anyFirm_isNonnegMonotone, anyFirm_marginalSumBound,
    3, 2, by norm_num, by norm_num, trivial⟩

/-- One firm, and a union of two of three workers, whose gain is zero. -/
theorem union_size_bound_nonvacuous.{u} :
    ∃ (T : Type u) (_ : Fintype T) (_ : DecidableEq T) (q : Finset T → ℝ) (_ : IsNonnegMonotone q)
      (_ : MarginalSumBound 1 q) (_ : ∃ B : Finset T, q B ≠ 0) (n : ℕ) (s : ℕ) (_ : 2 ≤ s) (_ : s < n)
      (_ : 0 ≤ gain n s q (threshold 1)), True :=
  ⟨PUnit, inferInstance, inferInstance, anyFirm, anyFirm_isNonnegMonotone, anyFirm_marginalSumBound,
    ⟨univ, by simp [anyFirm]⟩, 3, 2, by norm_num, by norm_num, gain_three.ge, trivial⟩

/-- One firm, and a union of two of three workers. -/
theorem union_gain_iff_of_submodular_nonvacuous.{u} :
    ∃ (T : Type u) (_ : Fintype T) (_ : DecidableEq T) (q : Finset T → ℝ) (_ : IsNonnegMonotone q)
      (_ : IsSubmodular q) (n : ℕ) (s : ℕ) (_ : 2 ≤ s) (_ : s ≤ n), True :=
  ⟨PUnit, inferInstance, inferInstance, anyFirm, anyFirm_isNonnegMonotone, anyFirm_isSubmodular,
    3, 2, by norm_num, by norm_num, trivial⟩

theorem constant_one_best_possible_nonvacuous : ∃ (κ : ℝ) (_ : 1 < κ), True :=
  ⟨2, by norm_num, trivial⟩

theorem competing_firms_gain_nonvacuous.{u} :
    ∃ (T : Type u) (_ : Fintype T) (_ : DecidableEq T) (_ : 1 ≤ Fintype.card T), True :=
  ⟨PUnit, inferInstance, inferInstance, by simp, trivial⟩

/-- One firm and two workers, who unite. The function is linear. -/
theorem full_union_gain_nonneg_nonvacuous.{u} :
    ∃ (T : Type u) (_ : Fintype T) (_ : DecidableEq T) (q : Finset T → ℝ) (_ : IsNonnegMonotone q)
      (n : ℕ) (_ : 2 ≤ n) (f : ℕ → ℝ) (_ : IsConcaveTech n f), True :=
  ⟨PUnit, inferInstance, inferInstance, anyFirm, anyFirm_isNonnegMonotone, 2, le_rfl, threshold 2,
    threshold_isConcaveTech 2 2 (by norm_num) le_rfl, trivial⟩

/-- One firm, and a union of two of three workers, which is safe because its gain for `f_1` is zero.
The function is `f_1`. -/
theorem safe_union_succ_nonvacuous.{u} :
    ∃ (T : Type u) (_ : Fintype T) (_ : DecidableEq T) (q : Finset T → ℝ) (_ : IsNonnegMonotone q)
      (_ : MarginalSumBound 1 q) (n : ℕ) (s : ℕ) (_ : 2 ≤ s) (_ : s < n)
      (_ : ∀ f, IsConcaveTech n f → 0 ≤ gain n s q f) (f : ℕ → ℝ) (_ : IsConcaveTech n f), True :=
  ⟨PUnit, inferInstance, inferInstance, anyFirm, anyFirm_isNonnegMonotone, anyFirm_marginalSumBound,
    3, 2, le_rfl, by norm_num, (union_gain_iff _ anyFirm_isNonnegMonotone anyFirm_marginalSumBound
      3 2 le_rfl (by norm_num)).1.mpr gain_three.ge, threshold 1,
    threshold_isConcaveTech 3 1 le_rfl (by norm_num), trivial⟩

theorem safe_union_competing_firms_iff_nonvacuous.{u} :
    ∃ (T : Type u) (_ : Fintype T) (_ : DecidableEq T) (_ : 1 ≤ Fintype.card T) (n : ℕ) (s : ℕ)
      (_ : 2 ≤ s) (_ : s ≤ n), True :=
  ⟨PUnit, inferInstance, inferInstance, by simp, 3, 2, le_rfl, by norm_num, trivial⟩

/-! ## Arrival orders and the Shapley value -/

/-- Players `0`, `1`, `2` arrive in this order: only `0` is there before `1`. -/
theorem before_one : before (finCongr (Fintype.card_fin 3).symm) (1 : Fin 3) = {0} := by decide

/-- Nobody arrives before themselves. -/
theorem not_mem_before : ¬ (1 : Fin 3) ∈ before (finCongr (Fintype.card_fin 3).symm) (1 : Fin 3) := by
  decide

/-- Two players who can only produce together share the worth `1` equally. -/
theorem shapley_unanimity :
    shapley (fun S : Finset (Fin 2) => (((if S.card = 2 then 1 else 0 : ℤ)) : ℝ)) 0 = 1 / 2 := by
  rw [shapley_intCast (fun S : Finset (Fin 2) => (if S.card = 2 then 1 else 0 : ℤ)) 0 1
    (by decide +kernel)]
  norm_num [Nat.factorial]

theorem shapley_unanimity_ne :
    shapley (fun S : Finset (Fin 2) => (((if S.card = 2 then 1 else 0 : ℤ)) : ℝ)) 0 ≠ 1 := by
  rw [shapley_unanimity]
  norm_num

/-! ## Worth -/

/-- A union of two workers, one more worker and one firm, with `f_3(k) = min(k, 3)`, are worth `3`. -/
theorem worth_all :
    worth (fun x : Option (Fin 1) => x.elim 2 fun _ => 1) (anyFirm : Finset (Fin 1) → ℝ) (threshold 3)
      univ = 3 := by
  have h1 : ∑ i ∈ (univ : Finset (Option (Fin 1) ⊕ Fin 1)).toLeft,
      (i.elim 2 fun _ => 1 : ℕ) = 3 := by decide
  have h2 : (univ : Finset (Option (Fin 1) ⊕ Fin 1)).toRight.card = 1 := by decide
  rw [worth, h1, anyFirm, h2]
  norm_num [threshold]

/-- This test rules out a worth of `2` for the two workers when the firm is absent. -/
theorem worth_no_firm :
    worth (fun _ : Fin 2 => 1) (anyFirm : Finset (Fin 1) → ℝ) (threshold 2) {Sum.inl 0, Sum.inl 1} ≠
      2 := by
  have h2 : ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 1)).toRight.card = 0 := by decide
  rw [worth, anyFirm, h2]
  norm_num

/-! ## The functions of the number of workers -/

theorem threshold_above : threshold 2 5 = 2 := by norm_num [threshold]

theorem threshold_below : threshold 2 1 ≠ 2 := by norm_num [threshold]

/-- The linear function belongs to `C_4`. -/
theorem isConcaveTech_linear : IsConcaveTech 4 (fun k => (k : ℝ)) := by
  refine ⟨by norm_num, fun k _ => ?_, fun k _ => ?_⟩ <;> push_cast <;> linarith

/-- The square is not concave. -/
theorem not_isConcaveTech_square : ¬ IsConcaveTech 2 (fun k => (k : ℝ) ^ 2) := by
  intro h
  have := h.2.2 0 (by norm_num)
  norm_num at this

/-- A decreasing function does not belong to `C_1`. -/
theorem not_isConcaveTech_decreasing : ¬ IsConcaveTech 1 (fun k => -(k : ℝ)) := by
  intro h
  have := h.2.1 0 (by norm_num)
  norm_num at this

/-! ## The functions of the other players -/

theorem isNonnegMonotone_anyFirm : IsNonnegMonotone (anyFirm : Finset (Fin 2) → ℝ) :=
  anyFirm_isNonnegMonotone

/-- A function that falls when a player joins is not monotone. -/
theorem not_isNonnegMonotone :
    ¬ IsNonnegMonotone (fun B : Finset (Fin 1) => if B.card = 0 then (1 : ℝ) else 0) := by
  intro h
  have := h.2 ∅ univ (empty_subset _)
  norm_num at this

/-- Two players who are both needed: the marginal-sum bound holds with constant `2`. -/
theorem marginalSumBound_two :
    MarginalSumBound 2 (fun B : Finset (Fin 2) => if B.card = 2 then (1 : ℝ) else 0) := by
  intro B
  have hB : B.card ≤ 2 := by simpa using card_le_univ B
  have hle : ∀ i ∈ B, ((if B.card = 2 then (1 : ℝ) else 0) - if (B.erase i).card = 2 then 1 else 0) ≤
      if B.card = 2 then 1 else 0 := fun i _ => by
    split_ifs <;> norm_num
  refine (sum_le_card_nsmul B _ _ hle).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (by exact_mod_cast hB) ?_
  split_ifs <;> norm_num

/-- Two players who are both needed: the bound fails with constant `1`. -/
theorem not_marginalSumBound_one :
    ¬ MarginalSumBound 1 (fun B : Finset (Fin 2) => if B.card = 2 then (1 : ℝ) else 0) := by
  intro h
  have h1 := h univ
  have h2 : ∀ i : Fin 2, (univ.erase i).card = 1 := by decide
  simp only [h2, card_univ, Fintype.card_fin] at h1
  norm_num at h1

theorem isSubmodular_anyFirm : IsSubmodular (anyFirm : Finset (Fin 2) → ℝ) := anyFirm_isSubmodular

/-- Two players who are both needed are complements. -/
theorem not_isSubmodular :
    ¬ IsSubmodular (fun B : Finset (Fin 2) => if B.card = 2 then (1 : ℝ) else 0) := by
  intro h
  have h1 := h {0} {1}
  have h2 : (({0} : Finset (Fin 2)) ∪ {1}).card = 2 := by decide
  have h3 : (({0} : Finset (Fin 2)) ∩ {1}).card = 0 := by decide
  simp only [h2, h3, card_singleton] at h1
  norm_num at h1

theorem anyFirm_univ : anyFirm (univ : Finset (Fin 1)) = 1 := by simp [anyFirm]

theorem anyFirm_empty : anyFirm (∅ : Finset (Fin 1)) ≠ 1 := by simp [anyFirm]

/-! ## The availability polynomial and the integral test -/

/-- One indispensable firm: `p_q(t) = t`. -/
theorem availability_one_firm (t : ℝ) : availability (anyFirm : Finset (Fin 1) → ℝ) t = t := by
  have h : (univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [availability, h, sum_pair (by decide)]
  simp [anyFirm]

theorem availability_one_firm_ne : availability (anyFirm : Finset (Fin 1) → ℝ) (1 / 2) ≠ 1 := by
  rw [availability_one_firm]
  norm_num

/-- No other players: `p_q` is constant. -/
theorem availability_no_players (t : ℝ) : availability (fun _ : Finset (Fin 0) => (1 : ℝ)) t = 1 := by
  have h : (univ : Finset (Finset (Fin 0))) = {∅} := by decide
  rw [availability, h, sum_singleton]
  simp

/-- One firm and a union of both workers: the integral is `1 / 6`, the gain in `gain_two`. -/
theorem integralTest_two : IntegralTest 2 2 (anyFirm : Finset (Fin 1) → ℝ) := by
  have h : ∫ t in (0 : ℝ)..1, availability (anyFirm : Finset (Fin 1) → ℝ) t *
      ((1 - t) ^ (2 - 2) - ((2 : ℕ) : ℝ) * (1 - t) ^ (2 - 1)) = 1 / 6 := by
    have e : ∀ t : ℝ, availability (anyFirm : Finset (Fin 1) → ℝ) t *
        ((1 - t) ^ (2 - 2) - ((2 : ℕ) : ℝ) * (1 - t) ^ (2 - 1)) = 2 * t ^ 2 - t := fun t => by
      rw [availability_one_firm]
      norm_num
      ring
    simp only [e]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_id]
    norm_num
  rw [IntegralTest, h]
  norm_num

/-- No other players and a union of two of three workers: the integral is `1 / 2 - 2 / 3 < 0`. -/
theorem not_integralTest_three : ¬ IntegralTest 3 2 (fun _ : Finset (Fin 0) => (1 : ℝ)) := by
  have h : ∫ t in (0 : ℝ)..1, availability (fun _ : Finset (Fin 0) => (1 : ℝ)) t *
      ((1 - t) ^ (3 - 2) - ((2 : ℕ) : ℝ) * (1 - t) ^ (3 - 1)) = -(1 / 6) := by
    have e : ∀ t : ℝ, availability (fun _ : Finset (Fin 0) => (1 : ℝ)) t *
        ((1 - t) ^ (3 - 2) - ((2 : ℕ) : ℝ) * (1 - t) ^ (3 - 1)) = 3 * t - 2 * t ^ 2 - 1 := fun t => by
      rw [availability_no_players]
      norm_num
      ring
    simp only [e]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_id, intervalIntegral.integral_const]
    norm_num
  rw [IntegralTest, h]
  norm_num

end Sanity

end ShapleyUnionGainReductionSharpConstant
