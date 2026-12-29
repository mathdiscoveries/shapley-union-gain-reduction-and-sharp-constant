/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShapleyUnionGainReductionSharpConstant.Symmetric
public import ShapleyUnionGainReductionSharpConstant.SmallGames

@[expose] public section

/-!
# The examples

Identical competing firms, and the two explicit games for `κ = 2` and `κ = 3 / 2`. Suppose
`q(B) = φ(|B|)` for a real-valued function `φ` on the natural numbers. For `1 ≤ s < n`,
`gain_one_card` expresses the gain for `f_1` as a linear combination of the values of `φ` with
rational coefficients `coefOne`. For `2 ≤ s < n`, `gain_two_card` does the same for `f_2` with
rational coefficients `coefTwo`. For `q(B) = min(|B|, 20)^2` the
gains are therefore rational numbers, which the kernel evaluates. For `q(B) = min(|B|, 30)^(3/2)` the
values of `q` are first enclosed between decimals with ten digits after the point.
-/

open Finset

namespace ShapleyUnionGainReductionSharpConstant

/-! ## Identical competing firms -/

theorem anyFirm_eq_constFromTwo.{u} {T : Type u} :
    (anyFirm : Finset T → ℝ) = constFromTwo 1 0 1 := by
  funext B
  unfold anyFirm constFromTwo
  split_ifs <;> norm_num

/-- The gain for `f_1` in the example of competing firms. -/
theorem gain_anyFirm.{u} {T : Type u} [Fintype T] [DecidableEq T] (hT : 1 ≤ Fintype.card T) (n s : ℕ)
    (hs : 2 ≤ s) (hsn : s ≤ n) :
    gain n s (anyFirm : Finset T → ℝ) (threshold 1) =
      (Fintype.card T : ℝ) / (((n - s : ℕ) + 1 : ℝ) * ((n - s : ℕ) + (Fintype.card T : ℝ) + 1)) -
        (s : ℝ) * (Fintype.card T : ℝ) / ((n : ℝ) * ((n : ℝ) + (Fintype.card T : ℝ))) := by
  rw [gain_threshold_one n s (by omega) hsn, anyFirm_eq_constFromTwo, moment_zero_constFromTwo hT,
    moment_zero_constFromTwo hT]
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have e : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc : (0 : ℝ) < (Fintype.card T : ℝ) := by exact_mod_cast hT
  have hr : (0 : ℝ) ≤ ((n - s : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [e]
  generalize ((n - s : ℕ) : ℝ) = r at hr ⊢
  generalize (Fintype.card T : ℝ) = c at hc ⊢
  have h1 : r + 1 ≠ 0 := by positivity
  have h2 : c + r + 1 ≠ 0 := by positivity
  have h3 : r + c + 1 ≠ 0 := by positivity
  have h4 : (n : ℝ) + c ≠ 0 := by positivity
  have e1 : (n : ℝ) - 1 + 1 = n := by ring
  have e2 : c + ((n : ℝ) - 1) + 1 = n + c := by ring
  rw [e1, e2, zero_mul, zero_div, zero_div]
  have e3 : 1 / (r + 1) - 1 / (c + r + 1) = c / ((r + 1) * (r + c + 1)) := by
    field_simp
    ring
  have e4 : 1 / (n : ℝ) - 1 / (n + c) = c / (n * (n + c)) := by
    field_simp
    ring
  rw [sub_zero, sub_zero, e3, e4]
  ring

/-! ## Rational coefficients of the gains -/

/-- `C(N, j) ∫ t^j (1 - t)^(N - j + m)`, a rational number. -/
def cardWeight (N m j : ℕ) : ℚ :=
  ((N.descFactorial j * (N - j + m).factorial : ℕ) : ℚ) / ((N + m + 1).factorial : ℕ)

/-- The coefficient of `q(B)`, `|B| = j`, in the gain for `f_1`, for a union of `u + 1` of `r + u + 2`
workers and `N` other players. -/
def coefOne (N r u j : ℕ) : ℚ :=
  cardWeight N (r + 1) j - (u + 1) * cardWeight N (r + u + 1) j

/-- The coefficient of `q(B)`, `|B| = j`, in the gain for `f_2`, for a union of `u + 1 ≥ 2` of `r + u + 2`
workers and `N` other players. -/
def coefTwo (N r u j : ℕ) : ℚ :=
  2 * cardWeight N (r + 1) j + (r + 1) * (cardWeight N r j - cardWeight N (r + 1) j) -
    (u + 1) * (cardWeight N (r + u + 1) j +
      (r + u + 1) * (cardWeight N (r + u) j - cardWeight N (r + u + 1) j))

theorem moment_zero_card_rat.{u} {T : Type u} [Fintype T] (φ : ℕ → ℝ) (m : ℕ) :
    moment (availability fun B : Finset T => φ B.card) m 0 =
      ∑ j ∈ range (Fintype.card T + 1), φ j * (cardWeight (Fintype.card T) m j : ℝ) := by
  rw [moment_zero_card]
  refine sum_congr rfl fun j _ => ?_
  rw [cardWeight, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

theorem gain_one_card.{u} {T : Type u} [Fintype T] [DecidableEq T] (φ : ℕ → ℝ) (r u : ℕ) :
    gain (r + u + 2) (u + 1) (fun B : Finset T => φ B.card) (threshold 1) =
      ∑ j ∈ range (Fintype.card T + 1), φ j * (coefOne (Fintype.card T) r u j : ℝ) := by
  have e1 : r + u + 2 - (u + 1) = r + 1 := by omega
  have e2 : r + u + 2 - 1 = r + u + 1 := by omega
  rw [gain_threshold_one _ _ (by omega) (by omega), e1, e2, moment_zero_card_rat, moment_zero_card_rat,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [coefOne]
  push_cast
  ring

theorem gain_two_card.{u} {T : Type u} [Fintype T] [DecidableEq T] (φ : ℕ → ℝ) (r u : ℕ) (hu : 1 ≤ u) :
    gain (r + u + 2) (u + 1) (fun B : Finset T => φ B.card) (threshold 2) =
      ∑ j ∈ range (Fintype.card T + 1), φ j * (coefTwo (Fintype.card T) r u j : ℝ) := by
  rw [gain_threshold_two_eq _ _ hu, moment_zero_card_rat, moment_zero_card_rat, moment_zero_card_rat,
    moment_zero_card_rat]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [coefTwo]
  push_cast
  ring

/-! ## The game for `κ = 2` -/

set_option maxRecDepth 100000 in
theorem kernel_two_one :
    |∑ j ∈ range 236, ((min j 20 : ℕ) : ℚ) ^ 2 * coefOne 235 2 26 j - 0.153216| < 1 / 10 ^ 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem kernel_two_two :
    |∑ j ∈ range 236, ((min j 20 : ℕ) : ℚ) ^ 2 * coefTwo 235 2 26 j - (-2.441295)| < 1 / 10 ^ 6 := by
  decide +kernel

theorem game_two_one :
    |gain 30 27 (fun B : Finset (Fin 235) => ((min B.card 20 : ℕ) : ℝ) ^ 2) (threshold 1) -
      0.153216| < 1 / 10 ^ 6 := by
  have h := gain_one_card (T := Fin 235) (fun j => ((min j 20 : ℕ) : ℝ) ^ 2) 2 26
  rw [Fintype.card_fin] at h
  have k : ((|∑ j ∈ range 236, ((min j 20 : ℕ) : ℚ) ^ 2 * coefOne 235 2 26 j - 0.153216| : ℚ) : ℝ) <
      ((1 / 10 ^ 6 : ℚ) : ℝ) := Rat.cast_lt.mpr kernel_two_one
  push_cast at k
  rw [h]
  push_cast
  exact k

theorem game_two_two :
    |gain 30 27 (fun B : Finset (Fin 235) => ((min B.card 20 : ℕ) : ℝ) ^ 2) (threshold 2) -
      (-2.441295)| < 1 / 10 ^ 6 := by
  have h := gain_two_card (T := Fin 235) (fun j => ((min j 20 : ℕ) : ℝ) ^ 2) 2 26 (by norm_num)
  rw [Fintype.card_fin] at h
  have k : ((|∑ j ∈ range 236, ((min j 20 : ℕ) : ℚ) ^ 2 * coefTwo 235 2 26 j - (-2.441295)| : ℚ) : ℝ) <
      ((1 / 10 ^ 6 : ℚ) : ℝ) := Rat.cast_lt.mpr kernel_two_two
  push_cast at k
  rw [h]
  push_cast
  exact k

theorem min_sq_eq_rpow.{u} {T : Type u} (h : ℕ) :
    (fun B : Finset T => ((min B.card h : ℕ) : ℝ) ^ 2) =
      fun B : Finset T => ((min B.card h : ℕ) : ℝ) ^ (2 : ℝ) := by
  funext B
  exact (Real.rpow_two _).symm

/-! ## The game for `κ = 3 / 2` -/

/-- `⌊10^10 k^(3/2)⌋` for `k ≤ 30`, and `0` for larger `k`. -/
def powTable (k : ℕ) : ℕ :=
   [0, 10000000000, 28284271247, 51961524227, 80000000000, 111803398874, 146969384566,
    185202591774, 226274169979, 270000000000, 316227766016, 364828726939, 415692193816,
    468721665810, 523832034148, 580947501931, 640000000000, 700927956355, 763675323681,
    828190799272, 894427190999, 962340895940, 1031891467161, 1103041250361, 1175755076535,
    1250000000000, 1325745073534, 1402961154130, 1481620734196, 1561697794069, 1643167672515].getD k 0

theorem powTable_spec : ∀ k ∈ range 31,
    powTable k ^ 2 ≤ k ^ 3 * 10 ^ 20 ∧ k ^ 3 * 10 ^ 20 ≤ (powTable k + 1) ^ 2 := by
  decide +kernel

theorem abs_rpow_sub_powTable_le (k : ℕ) (hk : k ≤ 30) :
    |((k : ℕ) : ℝ) ^ (3 / 2 : ℝ) - (powTable k : ℝ) / 10 ^ 10| ≤ 1 / 10 ^ 10 := by
  have h := powTable_spec k (mem_range.mpr (by omega))
  have h1 : ((powTable k : ℝ)) ^ 2 ≤ (k : ℝ) ^ 3 * 10 ^ 20 := by exact_mod_cast h.1
  have h2 : (k : ℝ) ^ 3 * 10 ^ 20 ≤ ((powTable k : ℝ) + 1) ^ 2 := by exact_mod_cast h.2
  have hx : (0 : ℝ) ≤ (k : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq : ((k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (k : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
    norm_num
  generalize (k : ℝ) ^ (3 / 2 : ℝ) = x at hx hsq ⊢
  rw [← hsq] at h1 h2
  have h0 : (0 : ℝ) ≤ (powTable k : ℝ) := Nat.cast_nonneg _
  have h3 : (powTable k : ℝ) ≤ x * 10 ^ 10 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := h1
      _ = _ := by ring
  have h4 : x * 10 ^ 10 ≤ (powTable k : ℝ) + 1 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ = x ^ 2 * 10 ^ 20 := by ring
      _ ≤ _ := h2
  rw [abs_le]
  constructor <;> linarith

/-- Replaces the values of `q` by decimals, at the cost of the absolute values of the coefficients. -/
theorem abs_sum_sub_le (N : ℕ) (c : ℕ → ℚ) :
    |∑ j ∈ range N, ((min j 30 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (c j : ℝ) -
      ((∑ j ∈ range N, (powTable (min j 30) : ℚ) / 10 ^ 10 * c j : ℚ) : ℝ)| ≤
      ((∑ j ∈ range N, 1 / 10 ^ 10 * |c j| : ℚ) : ℝ) := by
  push_cast
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← sub_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h := abs_rpow_sub_powTable_le (min j 30) (min_le_right _ _)
  push_cast at h ⊢
  exact h

set_option maxRecDepth 100000 in
theorem kernel_three_halves_one :
    0.349402 + ∑ j ∈ range 401, 1 / 10 ^ 10 * |coefOne 400 4 54 j| ≤
      ∑ j ∈ range 401, (powTable (min j 30) : ℚ) / 10 ^ 10 * coefOne 400 4 54 j := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem kernel_three_halves_two :
    ∑ j ∈ range 401, (powTable (min j 30) : ℚ) / 10 ^ 10 * coefTwo 400 4 54 j +
      ∑ j ∈ range 401, 1 / 10 ^ 10 * |coefTwo 400 4 54 j| ≤ -0.205594 := by
  decide +kernel

theorem game_three_halves_one :
    0.349402 ≤ gain 60 55
      (fun B : Finset (Fin 400) => ((min B.card 30 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) (threshold 1) := by
  have h := gain_one_card (T := Fin 400) (fun j => ((min j 30 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) 4 54
  rw [Fintype.card_fin] at h
  have k := (Rat.cast_le (K := ℝ)).mpr kernel_three_halves_one
  have b := (abs_le.mp (abs_sum_sub_le 401 (coefOne 400 4 54))).1
  rw [Rat.cast_add] at k
  have e : ((0.349402 : ℚ) : ℝ) = 0.349402 := by norm_num
  rw [e] at k
  refine le_trans ?_ h.ge
  linarith

theorem game_three_halves_two :
    gain 60 55 (fun B : Finset (Fin 400) => ((min B.card 30 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) (threshold 2) ≤
      -0.205594 := by
  have h := gain_two_card (T := Fin 400) (fun j => ((min j 30 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) 4 54 (by norm_num)
  rw [Fintype.card_fin] at h
  have k := (Rat.cast_le (K := ℝ)).mpr kernel_three_halves_two
  have b := (abs_le.mp (abs_sum_sub_le 401 (coefTwo 400 4 54))).2
  rw [Rat.cast_add] at k
  have e : ((-0.205594 : ℚ) : ℝ) = -0.205594 := by norm_num
  rw [e] at k
  refine h.le.trans ?_
  linarith

end ShapleyUnionGainReductionSharpConstant
