/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShapleyUnionGainReductionSharpConstant.Symmetric

@[expose] public section

/-!
# The constant `1` is best possible

Part (ii). The written proof obtains the game from three limits. Here it is explicit. For a natural number
`d ≥ 2` let there be `M = 1600 d² (d + 1)` other players, and let `q(B)` be `0`, `d`, `2 d + 2`,
`2 d + 2`, … for `|B| = 0, 1, 2, 3, …`. This `q` satisfies the marginal-sum bound with every constant
`κ ≥ (d + 2) / (d + 1)`. With `20 d - 1` workers outside the union and
`n = 400 d (40 d³ + 9 d + 3)`, the gain for `f_1` is positive and the gain for `f_2` is negative. Both are
rational functions of `d`. After multiplication by positive denominators, the first gain and the negative
of the second are polynomials in `d - 2` with positive coefficients.
-/

open Finset

namespace ShapleyUnionGainReductionSharpConstant

/-- The hypothesis on `q` in part (ii). -/
theorem marginalSumBound_constFromTwo.{u} {T : Type u} [DecidableEq T] (d : ℕ) (κ : ℝ) (hκ : 1 ≤ κ)
    (hd : (d : ℝ) + 2 ≤ κ * ((d : ℝ) + 1)) :
    MarginalSumBound κ (constFromTwo (2 * (d : ℝ) + 2) ((d : ℝ) + 2) (2 * (d : ℝ) + 2) : Finset T → ℝ) := by
  intro B
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hterm : ∀ i ∈ B, (constFromTwo (2 * (d : ℝ) + 2) ((d : ℝ) + 2) (2 * (d : ℝ) + 2) B -
      constFromTwo (2 * (d : ℝ) + 2) ((d : ℝ) + 2) (2 * (d : ℝ) + 2) (B.erase i) : ℝ) =
      if B.card = 1 then (d : ℝ) else if B.card = 2 then (d : ℝ) + 2 else 0 := fun i hi => by
    have hc := card_erase_of_mem hi
    have hpos : 0 < B.card := card_pos.mpr ⟨i, hi⟩
    rw [constFromTwo, constFromTwo, hc]
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, constFromTwo]
  have hcases : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 ∨ 3 ≤ B.card := by omega
  rcases hcases with h | h | h | h
  · rw [h]
    norm_num
  · rw [h]
    norm_num
    nlinarith
  · rw [h]
    norm_num
    nlinarith
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    nlinarith

theorem isNonnegMonotone_constFromTwo.{u} {T : Type u} (d : ℕ) :
    IsNonnegMonotone
      (constFromTwo (2 * (d : ℝ) + 2) ((d : ℝ) + 2) (2 * (d : ℝ) + 2) : Finset T → ℝ) := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  refine ⟨fun B => ?_, fun B B' h => ?_⟩
  · unfold constFromTwo
    split_ifs <;> first | omega | linarith
  · have hc := card_le_card h
    unfold constFromTwo
    split_ifs <;> first | omega | linarith

/-- `∫ p(t) (1 - t)^(a - 1)` for the function `q` of part (ii) with `M` other players. -/
noncomputable def sharpMoment (d M a : ℝ) : ℝ :=
  (2 * d + 2) / a - (2 * d + 2) / (M + a) - (d + 2) * M / ((M + a - 1) * (M + a))

/-- Common denominator for the gain at `f_1`. -/
theorem sharp_identity_one (d M a n s : ℝ) (h1 : a ≠ 0) (h2 : M + a ≠ 0) (h3 : M + a - 1 ≠ 0) (h4 : n ≠ 0)
    (h5 : M + n ≠ 0) (h6 : M + n - 1 ≠ 0) :
    (sharpMoment d M a - s * sharpMoment d M n) *
        (a * (M + a) * (M + a - 1) * n * (M + n) * (M + n - 1)) =
      ((2 * d + 2) * M * (M + a - 1) - (d + 2) * M * a) * (n * (M + n) * (M + n - 1)) -
        s * ((2 * d + 2) * M * (M + n - 1) - (d + 2) * M * n) * (a * (M + a) * (M + a - 1)) := by
  unfold sharpMoment
  field_simp
  ring

/-- Common denominator for the gain at `f_2`. -/
theorem sharp_identity_two (d M a n s : ℝ) (h1 : a ≠ 0) (h2 : M + a ≠ 0) (h3 : M + a - 1 ≠ 0) (h4 : n ≠ 0)
    (h5 : M + n ≠ 0) (h6 : M + n - 1 ≠ 0) (h7 : a - 1 ≠ 0) (h8 : M + a - 2 ≠ 0) (h9 : n - 1 ≠ 0)
    (h10 : M + n - 2 ≠ 0) :
    (2 * sharpMoment d M a + (a - 1) * (sharpMoment d M (a - 1) - sharpMoment d M a) -
        s * (sharpMoment d M n + (n - 1) * (sharpMoment d M (n - 1) - sharpMoment d M n))) *
        ((a * (M + a) * (M + a - 1) * (a - 1) * (M + a - 2)) *
          (n * (M + n) * (M + n - 1) * (n - 1) * (M + n - 2))) =
      ((3 - a) * ((2 * d + 2) * M * (M + a - 1) - (d + 2) * M * a) * ((a - 1) * (M + a - 2)) +
          (a - 1) * ((2 * d + 2) * M * (M + a - 2) - (d + 2) * M * (a - 1)) * (a * (M + a))) *
          (n * (M + n) * (M + n - 1) * (n - 1) * (M + n - 2)) -
        s * ((2 - n) * ((2 * d + 2) * M * (M + n - 1) - (d + 2) * M * n) * ((n - 1) * (M + n - 2)) +
          (n - 1) * ((2 * d + 2) * M * (M + n - 2) - (d + 2) * M * (n - 1)) * (n * (M + n))) *
          (a * (M + a) * (M + a - 1) * (a - 1) * (M + a - 2)) := by
  have g1 : M + (a - 1) = M + a - 1 := by ring
  have g2 : M + (a - 1) - 1 = M + a - 2 := by ring
  have g3 : M + (n - 1) = M + n - 1 := by ring
  have g4 : M + (n - 1) - 1 = M + n - 2 := by ring
  have k1 : sharpMoment d M a * (a * (M + a) * (M + a - 1)) =
      (2 * d + 2) * M * (M + a - 1) - (d + 2) * M * a := by
    unfold sharpMoment
    field_simp
    ring
  have k2 : sharpMoment d M (a - 1) * ((a - 1) * (M + a - 1) * (M + a - 2)) =
      (2 * d + 2) * M * (M + a - 2) - (d + 2) * M * (a - 1) := by
    unfold sharpMoment
    rw [g2, g1]
    field_simp
    ring
  have k3 : sharpMoment d M n * (n * (M + n) * (M + n - 1)) =
      (2 * d + 2) * M * (M + n - 1) - (d + 2) * M * n := by
    unfold sharpMoment
    field_simp
    ring
  have k4 : sharpMoment d M (n - 1) * ((n - 1) * (M + n - 1) * (M + n - 2)) =
      (2 * d + 2) * M * (M + n - 2) - (d + 2) * M * (n - 1) := by
    unfold sharpMoment
    rw [g4, g3]
    field_simp
    ring
  rw [← k1, ← k2, ← k3, ← k4]
  ring

/-- The first positive polynomial, with `y = d - 2`. -/
theorem sharp_certificate_one (y : ℝ) (hy : 0 ≤ y) (d M a n s : ℝ) (hd : d = y + 2)
    (hM : M = 1600 * d ^ 2 * (d + 1)) (ha : a = 20 * d) (hn : n = 400 * d * (40 * d ^ 3 + 9 * d + 3))
    (hs : s = n - a + 1) :
    0 < ((2 * d + 2) * M * (M + a - 1) - (d + 2) * M * a) * (n * (M + n) * (M + n - 1)) -
        s * ((2 * d + 2) * M * (M + n - 1) - (d + 2) * M * n) * (a * (M + a) * (M + a - 1)) := by
  subst hs hn ha hM hd
  have e : 0 <
      340787200000000000 * y ^ 17 + 11560550400000000000 * y ^ 16 +
      184714526720000000000 * y ^ 15 + 1851158003712000000000 * y ^ 14 +
      13075455827968000000000 * y ^ 13 + 69346287940403200000000 * y ^ 12 +
      287141544342732800000000 * y ^ 11 + 951935335860787200000000 * y ^ 10 +
      2566152695567576064000000 * y ^ 9 + 5667007621507230361600000 * y ^ 8 +
      10251834533714893465600000 * y ^ 7 + 15078839630320415589120000 * y ^ 6 +
      17755727143746010350080000 * y ^ 5 + 16324296529888780184320000 * y ^ 4 +
      11271753886524348917760000 * y ^ 3 + 5488299246548754708480000 * y ^ 2 +
      1677413966179769057280000 * y ^ 1 + 241725098659479367680000 := by
    positivity
  refine e.trans_eq ?_
  ring

/-- The second positive polynomial, with `y = d - 2`. -/
theorem sharp_certificate_two (y : ℝ) (hy : 0 ≤ y) (d M a n s : ℝ) (hd : d = y + 2)
    (hM : M = 1600 * d ^ 2 * (d + 1)) (ha : a = 20 * d) (hn : n = 400 * d * (40 * d ^ 3 + 9 * d + 3))
    (hs : s = n - a + 1) :
    ((3 - a) * ((2 * d + 2) * M * (M + a - 1) - (d + 2) * M * a) * ((a - 1) * (M + a - 2)) +
          (a - 1) * ((2 * d + 2) * M * (M + a - 2) - (d + 2) * M * (a - 1)) * (a * (M + a))) *
          (n * (M + n) * (M + n - 1) * (n - 1) * (M + n - 2)) -
        s * ((2 - n) * ((2 * d + 2) * M * (M + n - 1) - (d + 2) * M * n) * ((n - 1) * (M + n - 2)) +
          (n - 1) * ((2 * d + 2) * M * (M + n - 2) - (d + 2) * M * (n - 1)) * (n * (M + n))) *
          (a * (M + a) * (M + a - 1) * (a - 1) * (M + a - 2)) < 0 := by
  subst hs hn ha hM hd
  have e : 0 <
      19327352832000000000000000000000 * y ^ 29 + 1247494725959680000000000000000000 * y ^ 28 +
      38731326806818816000000000000000000 * y ^ 27 +
      770427122467471360000000000000000000 * y ^ 26 +
      11032965814830497792000000000000000000 * y ^ 25 +
      121173558271923223265280000000000000000 * y ^ 24 +
      1061643790458057459236864000000000000000 * y ^ 23 +
      7619790405776358061899776000000000000000 * y ^ 22 +
      45654491756996445900845875200000000000000 * y ^ 21 +
      231517660650475908778468311040000000000000 * y ^ 20 +
      1003898783861682318843314176000000000000000 * y ^ 19 +
      3750665366899471549576296529920000000000000 * y ^ 18 +
      12141223763046043790142733968998400000000000 * y ^ 17 +
      34186474896249625723716901208064000000000000 * y ^ 16 +
      83939867335003158181510350158561280000000000 * y ^ 15 +
      179942034327253797773694471932870656000000000 * y ^ 14 +
      336781432227421763786500971542675456000000000 * y ^ 13 +
      549652015693872770177048202062852915200000000 * y ^ 12 +
      780311165492080961895102048323898163200000000 * y ^ 11 +
      959810221173847252028190030089743933440000000 * y ^ 10 +
      1017219245507933977146936977105466306560000000 * y ^ 9 +
      921812600106788984816486808695095405363200000 * y ^ 8 +
      706993915201498445068792316150081952256000000 * y ^ 7 +
      452622887668865293189111306855735683491840000 * y ^ 6 +
      237357548692529144567156054672917407170560000 * y ^ 5 +
      99277553020820259677211356630094008125440000 * y ^ 4 +
      31837896098090808224852089486591664209920000 * y ^ 3 +
      7348045873076408513130857094326513909760000 * y ^ 2 +
      1085986096095107908657666856428692111360000 * y ^ 1 +
      77148879733904131375887853370092584960000 := by
    positivity
  refine neg_pos.mp (e.trans_eq ?_)
  ring

/-- The two gains in the explicit family, for `d = x + 2`. -/
theorem sharp_gains.{u} {T : Type u} [Fintype T] [DecidableEq T] (x r u : ℕ)
    (hT : Fintype.card T = 1600 * (x + 2) ^ 2 * (x + 3)) (hr : r + 2 = 20 * (x + 2))
    (hu : r + u + 2 = 400 * (x + 2) * (40 * (x + 2) ^ 3 + 9 * (x + 2) + 3)) (q : Finset T → ℝ)
    (hq : q = constFromTwo (2 * ((x + 2 : ℕ) : ℝ) + 2) (((x + 2 : ℕ) : ℝ) + 2)
      (2 * ((x + 2 : ℕ) : ℝ) + 2)) (hu1 : 1 ≤ u) :
    0 < gain (r + u + 2) (u + 1) q (threshold 1) ∧ gain (r + u + 2) (u + 1) q (threshold 2) < 0 := by
  have hT1 : 1 ≤ Fintype.card T := by
    rw [hT]
    exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (x : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hy ▸ Nat.cast_nonneg x
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = y + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1600 * d ^ 2 * (d + 1) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 20 * d := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 400 * d * (40 * d ^ 3 + 9 * d + 3) := ⟨_, rfl⟩
  have hdx : ((x + 2 : ℕ) : ℝ) = d := by
    rw [hd, hy]
    push_cast
    ring
  have hMT : (Fintype.card T : ℝ) = M := by
    rw [hT, hM, hd, hy]
    push_cast
    ring
  have hra : (r : ℝ) = a - 2 := by
    have h : ((r + 2 : ℕ) : ℝ) = ((20 * (x + 2) : ℕ) : ℝ) := by rw [hr]
    push_cast at h
    rw [ha, hd, hy]
    linarith
  have hun : (u : ℝ) = n - a := by
    have h : ((r + u + 2 : ℕ) : ℝ) =
        ((400 * (x + 2) * (40 * (x + 2) ^ 3 + 9 * (x + 2) + 3) : ℕ) : ℝ) := by rw [hu]
    push_cast at h
    rw [hn, hd, hy]
    linarith
  have hmom : ∀ m : ℕ, moment (availability q) m 0 = sharpMoment d M ((m : ℝ) + 1) := fun m => by
    have g1 : M + ((m : ℝ) + 1) - 1 = M + m := by ring
    rw [hq, moment_zero_constFromTwo hT1, hdx, hMT, sharpMoment, g1, ← add_assoc]
  have hd2 : 2 ≤ d := by linarith
  have ha40 : 40 ≤ a := by linarith
  have hM1 : 1600 ≤ M := by
    rw [hM]
    nlinarith [mul_nonneg hy0 hy0, pow_nonneg hy0 3]
  have hn1 : 2 ≤ n := by
    rw [hn, hd]
    have : (0 : ℝ) ≤ y ^ 2 := by positivity
    have : (0 : ℝ) ≤ y ^ 3 := by positivity
    have : (0 : ℝ) ≤ y ^ 4 := by positivity
    nlinarith
  have p1 : 0 < a := by linarith
  have p2 : 0 < M + a := by linarith
  have p3 : 0 < M + a - 1 := by linarith
  have p4 : 0 < n := by linarith
  have p5 : 0 < M + n := by linarith
  have p6 : 0 < M + n - 1 := by linarith
  have p7 : 0 < a - 1 := by linarith
  have p8 : 0 < M + a - 2 := by linarith
  have p9 : 0 < n - 1 := by linarith
  have p10 : 0 < M + n - 2 := by linarith
  constructor
  · have e1 : r + u + 2 - (u + 1) = r + 1 := by omega
    have e2 : r + u + 2 - 1 = r + u + 1 := by omega
    have h := sharp_certificate_one y hy0 d M a n (n - a + 1) hd hM ha hn rfl
    rw [← sharp_identity_one d M a n _ p1.ne' p2.ne' p3.ne' p4.ne' p5.ne' p6.ne'] at h
    have h' := (mul_pos_iff_of_pos_right (by positivity)).mp h
    rw [gain_threshold_one _ _ (by omega) (by omega), e1, e2, hmom, hmom]
    refine h'.trans_eq ?_
    push_cast
    rw [hra, hun]
    ring_nf
  · have h := sharp_certificate_two y hy0 d M a n (n - a + 1) hd hM ha hn rfl
    rw [← sharp_identity_two d M a n _ p1.ne' p2.ne' p3.ne' p4.ne' p5.ne' p6.ne' p7.ne' p8.ne' p9.ne'
      p10.ne'] at h
    have h' := neg_of_mul_neg_left h (by positivity)
    rw [gain_threshold_two_eq _ _ hu1, hmom, hmom, hmom, hmom]
    refine lt_of_eq_of_lt ?_ h'
    push_cast
    rw [hra, hun]
    ring_nf

theorem exists_gain_sign_change (κ : ℝ) (hκ : 1 < κ) :
    ∃ (N : ℕ) (q : Finset (Fin N) → ℝ) (n s : ℕ),
      IsNonnegMonotone q ∧ MarginalSumBound κ q ∧ 3 ≤ n ∧ 2 ≤ s ∧ s + 1 ≤ n ∧
        0 < gain n s q (threshold 1) ∧ gain n s q (threshold 2) < 0 := by
  obtain ⟨x, hx⟩ := exists_nat_gt (1 / (κ - 1))
  have hκ1 : 0 < κ - 1 := by linarith
  have hx1 : 1 < (x : ℝ) * (κ - 1) := by
    rwa [div_lt_iff₀ hκ1] at hx
  have hr : (20 * x + 38) + 2 = 20 * (x + 2) := by ring
  have hbig : (20 * x + 38) + 2 + 1 ≤ 400 * (x + 2) * (40 * (x + 2) ^ 3 + 9 * (x + 2) + 3) := by
    have h : 400 * (x + 2) * 3 ≤ 400 * (x + 2) * (40 * (x + 2) ^ 3 + 9 * (x + 2) + 3) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    omega
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hbig
  have hu' : (20 * x + 38) + (u + 1) + 2 = 400 * (x + 2) * (40 * (x + 2) ^ 3 + 9 * (x + 2) + 3) := by
    rw [hu]
    ring
  have hg := sharp_gains (T := Fin (1600 * (x + 2) ^ 2 * (x + 3))) x (20 * x + 38) (u + 1)
    (Fintype.card_fin _) hr hu' _ rfl (by omega)
  refine ⟨_, _, _, _, isNonnegMonotone_constFromTwo (x + 2),
    marginalSumBound_constFromTwo (x + 2) κ hκ.le ?_, ?_, ?_, ?_, hg.1, hg.2⟩
  · push_cast
    nlinarith
  · omega
  · omega
  · omega

end ShapleyUnionGainReductionSharpConstant
