# The Lean proof beside the written proof

The written proof is `proof.md`. All names below are in the namespace `ShapleyUnionGainReductionSharpConstant`. As in `proof.md`, r = n - s is the number of workers outside the union, τ is the number of other players, and p_q is the availability polynomial. In Lean, `moment p m k` is C(m, k) times the integral of p(t) t^k (1 - t)^(m - k) over [0, 1]. So b_k is `moment p_q (n - 1) k` and a_j is `moment p_q r j`.

Part (i) and the examples follow the written proof, with a few steps arranged differently. Part (ii) is proved in another way.

In the last column, "proved" means that the named theorem states the step. "Replaced" means that Lean takes another route, which the row describes.

## Lemma 1, integral formulas

| Step | Lean | |
|---|---|---|
| Shapley value as a weighted sum over coalitions | `shapley_eq_sum_subsets`, from the definition by orders of arrival. `card_orders_before` counts the orders in which a given set S arrives before a player i outside S. | proved |
| Beta integral for natural exponents | `integral_pow_mul_one_sub_pow` | proved |
| Shapley value as an integral | `shapley_eq_integral` | proved |
| Formula for W(f) | `workerValue_eq`, for n ≥ 1 and every q and f. `shapley_worker_eq` has the same value for every worker. | proved |
| Formula for U(f) | `unionValue_eq`, for every q and f. Both formulas come from `shapley_worth`. | proved |
| Δ(f_1) = a_0 - s b_0, and its integral | `gain_threshold_one` and `gain_threshold_one_eq_integral`, for 1 ≤ s ≤ n and every q | proved |
| Δ(f_n) = 0 | `gain_threshold_self`, for n ≥ 1 and s ≤ n | proved |
| Integral for Δ(f_2) | `gain_threshold_two_eq_integral`, for 2 ≤ s ≤ n - 1 and every q | proved |

## Lemma 2, differential inequalities

| Step | Lean | |
|---|---|---|
| Derivative of p_q as a sum over i and A | `hasDerivAt_availability`, for every q and every real t, with the sum defined in `availabilityDeriv` | proved |
| p_q' ≥ 0 on [0, 1] | `availabilityDeriv_nonneg`, for nonnegative monotone q | proved |
| t p_q'(t) ≤ p_q(t) on [0, 1] | `mul_availabilityDeriv_le`, for q with the marginal-sum bound with constant 1 | proved |

## Lemma 3, monotonicity of the moments

These theorems are stated for any real function p with a continuous derivative p', and for 0 ≤ k < d. They are used for p_q, with d = r and d = n - 1.

| Step | Lean | |
|---|---|---|
| Integration by parts | `integral_deriv_mul` | proved |
| a_j and b_k are nonnegative | `moment_nonneg`, if p ≥ 0 on [0, 1] | proved |
| Items 1 and 2, one step | `moment_le_succ`, if p' ≥ 0 on [0, 1] | proved |
| Item 3, one step | `moment_succ_le`, if t p'(t) ≤ p(t) on [0, 1]. It is stated without division: (k + 1) times the moment at k + 1 is at most (k + 2) times the moment at k. | proved |
| b_{k+1} - b_k ≤ b_k/(k + 1) ≤ b_0 | `moment_succ_sub_le`, under the same condition, has only b_{k+1} - b_k ≤ b_0, which is what the proof uses. | replaced |

## Lemma 4, the size bound

The second and third row are stated for any real function p with a continuous derivative p' and t p'(t) ≤ p(t) on [0, 1].

| Step | Lean | |
|---|---|---|
| Expansion of a_0 | `integral_one_sub_pow_expand`, for every continuous p. The terms are C(s - 1, l) times the integral of p(t) t^l (1 - t)^(n - 1 - l), not divided binomials times b_l. | replaced |
| b_l ≤ (l + 1) b_0 | `moment_le_mul_moment_zero` | proved |
| a_0 ≤ b_0 n(n + 1)/((r + 1)(r + 2)) | `moment_zero_le`, with u = s - 1. The sum of the coefficients is evaluated with the function t, as in the written proof. | proved |
| b_0 > 0 if q is not identically zero | `moment_zero_pos`, for nonnegative monotone q | proved |
| s ≥ r(r + 1) | `size_bound_of_gain_nonneg`, for 2 ≤ s ≤ n, nonnegative monotone q that is not identically zero and has the marginal-sum bound with constant 1, and Δ(f_1) ≥ 0. The factorization (s - 1)(s - r(r + 1)) is inside its proof. | proved |
| r ≤ s - 1 | A step inside the proof of `gain_nonneg_of_threshold_one`. | proved |

## Completion of part (i)

| Step | Lean | |
|---|---|---|
| f_m is in C_n for 1 ≤ m ≤ n, and (a) implies (b) | `threshold_isConcaveTech` and `union_gain_iff` | proved |
| (b) is equivalent to (c) | `union_gain_iff`, from `gain_threshold_one_eq_integral` | proved |
| f as a nonnegative combination of f_1, …, f_n | `gain_eq_sum_step`, for n ≥ 1 and s ≤ n, writes Δ(f) as the sum over k < n of f(k + 1) - f(k) times D_k. `sum_mul_nonneg_of_antitone` shows that such a sum is nonnegative if the increments are nonnegative and nonincreasing and all partial sums of the D_k are nonnegative. | replaced |
| D_k and its formula | D_k is defined by the formula, as `stepGain`. `gain_threshold_eq_sum` shows that Δ(f_m) is the sum of D_k over k < m, for m ≤ n, n ≥ 1 and s ≤ n. | proved |
| Case 1, k < r | `stepGain_le_succ` has D_k ≤ D_{k+1}, for s ≤ n, r + 1 ≤ s and Δ(f_1) ≥ 0, if p'(t) ≥ 0 and t p'(t) ≤ p(t) on [0, 1]. The written step has the stronger bound D_{k+1} - D_k ≥ Δ(f_1). | replaced |
| Cases 2 and 3, r ≤ k ≤ n - 2 | `stepGain_succ_le` has D_{k+1} ≤ D_k, if p and p' are nonnegative on [0, 1], in one argument for both cases. | proved |
| The three cases for Δ(f_m) | `sum_range_nonneg_of_unimodal`: a finite sequence with a nonnegative first term that rises up to index r, falls afterwards and sums to zero has nonnegative partial sums. | proved |
| (b) implies (a), with q identically zero as a separate case | `gain_nonneg_of_threshold_one` | proved |
| Submodular q | `sum_marginal_le_of_subset`, by induction on a part C of B, and `marginalSumBound_of_submodular`, for nonnegative monotone submodular q | proved |

## Part (ii)

Lean proves `exists_gain_sign_change`, the statement of part (ii), with games that are written down explicitly. No limit is taken.

Let d ≥ 2 be a natural number. There are M = 1600 d² (d + 1) other players, and q(B) is 0 if B is empty, d if B has one member, and 2d + 2 if B has at least two members. This is the function `constFromTwo (2d + 2) (d + 2) (2d + 2)`.

1. The sum over i in B of q(B) - q(B without i) is 0, d, 2(d + 2) and 0 for sets with 0, 1, 2 and at least 3 members. So q satisfies the marginal-sum bound with constant κ if κ ≥ 1 and d + 2 ≤ κ (d + 1) (`marginalSumBound_constFromTwo`). For κ > 1 this holds for all large d. The function is nonnegative and monotone (`isNonnegMonotone_constFromTwo`).
2. The availability polynomial is 2d + 2 - (2d + 2)(1 - t)^M - (d + 2) M t (1 - t)^(M - 1) (`availability_constFromTwo`). So the integral of p_q(t) (1 - t)^m is a rational function of d, M and m (`moment_zero_constFromTwo`), and so are Δ(f_1) and Δ(f_2) (`gain_threshold_one`, `gain_threshold_two_eq`).
3. Let r = 20 d - 1, n = 400 d (40 d³ + 9 d + 3) and s = n - r. After multiplication by a positive common denominator, Δ(f_1) and -Δ(f_2) are polynomials in d - 2 whose coefficients are all positive (`sharp_identity_one`, `sharp_certificate_one`, `sharp_identity_two`, `sharp_certificate_two`). So Δ(f_1) > 0 > Δ(f_2) (`sharp_gains`).

| Step | Lean | |
|---|---|---|
| Step 1: the integrals I_0(X), I_1(X), their limits, and the choice of X and r | The explicit r = 20 d - 1 in `sharp_gains`. | replaced |
| Step 2: the limits as n grows, by dominated convergence | The exact rational values of Δ(f_1) and Δ(f_2) at the explicit n, in `sharp_gains`. | replaced |
| Step 3: q(B) = min(\|B\|, h)^κ is nonnegative and monotone and satisfies the marginal-sum bound with constant κ | `isNonnegMonotone_min_rpow` for κ ≥ 0 and `marginalSumBound_min_rpow` for κ ≥ 1, with any natural number h. They are used for the two explicit games below. The inequality for ψ is the Bernoulli inequality `one_add_mul_self_le_rpow_one_add` of Mathlib. | proved |
| Step 3: uniform convergence of Bernstein polynomials, and the choice of L | The explicit number M of other players and the exact availability polynomial `availability_constFromTwo`. | replaced |
| Conclusion of part (ii) | `exists_gain_sign_change`, for every real κ > 1 | proved |

## The examples in the remark

| Step | Lean | |
|---|---|---|
| Competing firms: p_q(t) = 1 - (1 - t)^c, the formula for Δ(f_1), and its zeros | `competing_firms_gain`, for c ≥ 1. The formula, for 2 ≤ s ≤ n, is `gain_anyFirm`. | proved |
| The game for κ = 2 | `explicit_game_two`. By `gain_one_card` and `gain_two_card` the gains are finite sums with rational coefficients. The kernel evaluates them (`kernel_two_one`, `kernel_two_two`). | proved |
| The game for κ = 3/2 | `explicit_game_three_halves`. The values k^(3/2) for k ≤ 30 are enclosed between decimals that differ by 10^(-10) (`powTable_spec`, `abs_rpow_sub_powTable_le`), and the kernel evaluates the resulting rational bounds (`kernel_three_halves_one`, `kernel_three_halves_two`). | proved |

## The corollaries and safe unions with competing firms

These three theorems are not in `proof.md`. Their proofs are as follows.

- `full_union_gain_nonneg`, for s = n ≥ 2. Then D_k = a_0 - n b_k for k < n. By `stepGain_succ_le` these numbers do not increase with k. They sum to zero, because Δ(f_n) = 0 (`gain_threshold_self`). So D_0 ≥ 0 and all partial sums are nonnegative (`sum_range_nonneg_of_unimodal`). Now `gain_eq_sum_step` and `sum_mul_nonneg_of_antitone` give Δ(f) ≥ 0. Only q ≥ 0 and its monotonicity are used.
- `safe_union_succ`, for 2 ≤ s < n. Assume q is nonnegative and monotone and satisfies the marginal-sum bound with constant 1. Suppose the union of size s has nonnegative gain for every f in C_n. If q is identically zero, all gains vanish. Otherwise let A_m be the integral of p_q(t) (1 - t)^m over [0, 1], and let n = s + r + 1. By `succ_mul_moment_zero_succ_le` we have (r + 2) A_{r+1} ≤ (r + 1) A_r. The hypothesis for f_1 says A_{r+1} ≥ s A_{n-1}, and `size_bound_of_gain_nonneg` gives s ≥ (r + 1)(r + 2) ≥ r + 1. Hence (r + 1) A_r ≥ (r + 2) s A_{n-1} ≥ (r + 1)(s + 1) A_{n-1}, which is Δ(f_1) ≥ 0 for the union of s + 1 workers. Now `gain_nonneg_of_threshold_one` applies.
- `safe_union_competing_firms_iff`, for c ≥ 1 firms, 2 ≤ s ≤ n and r = n - s. By `union_gain_iff` the condition for all f is Δ(f_1) ≥ 0. The formula `gain_anyFirm` factors as c (s - 1) (n - r (r + c + 1)) / ((r + 1)(r + c + 1) n (n + c)), and all factors except the third are positive.
