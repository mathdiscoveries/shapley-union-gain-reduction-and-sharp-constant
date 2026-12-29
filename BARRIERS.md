# Formalization Status (`ShapleyUnionGainReductionSharpConstant`)

**Remaining barriers: 0 of 11 compared theorems. External hypotheses: 0.**

The library proves all 11 compared theorems. They are the main theorem, its four parts, two corollaries
and four theorems about examples, so they are not 11 independent results. The proofs use only the axioms `propext`, `Classical.choice`
and `Quot.sound`. There is no `sorry` outside `Challenge.lean` and no `native_decide`. For the two explicit
games, the Lean kernel uses exact rational arithmetic to evaluate the gain sums for `κ = 2` and
to check bounds on the gains for `κ = 3/2`.

| # | Compared theorem | Role | Status | Module |
|---|---|---|---|---|
| 1 | `one_function_union_test` | main theorem | proved, no external hypothesis | `Main` |
| 2 | `union_gain_iff` | part of 1 | proved, no external hypothesis | `Main` |
| 3 | `union_size_bound` | part of 1 | proved, no external hypothesis | `Main` |
| 4 | `union_gain_iff_of_submodular` | part of 1 | proved, no external hypothesis | `Main` |
| 5 | `constant_one_best_possible` | part of 1 | proved, no external hypothesis | `Main` |
| 6 | `full_union_gain_nonneg` | corollary | proved, no external hypothesis | `Main` |
| 7 | `safe_union_succ` | corollary | proved, no external hypothesis | `Main` |
| 8 | `competing_firms_gain` | example | proved, no external hypothesis | `Main` |
| 9 | `safe_union_competing_firms_iff` | example | proved, no external hypothesis | `Main` |
| 10 | `explicit_game_two` | example | proved, no external hypothesis | `Main` |
| 11 | `explicit_game_three_halves` | example | proved, no external hypothesis | `Main` |

The lemma `threshold_isConcaveTech` in `Main` supports these theorems and is not compared.

`Verify.lean` prints the axioms of the public theorems of the library.

## Not part of the statements

- The size bound is a necessary condition. In `Sanity.lean` a union of two of three workers who face two
  identical firms satisfies it and loses for `f_1`.
- The constant `1` is best possible for the class of all games of this form. No best constant is stated for a
  fixed `q`, or for fixed `n` and `s`.
- The games have identical workers, one union, and worths of the form `f(k) q(B)`.
- The comparison with earlier work in `sources/litsearch.md` is not a mathematical statement and is not
  formalized.
