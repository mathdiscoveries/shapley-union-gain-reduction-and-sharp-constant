# Single-Threshold Reduction and Sharp Marginal-Sum Threshold for Shapley Union Gains (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

When does it pay workers to form a union? Some of `n` identical workers join, and from then on they
bargain as one player. There can be other players too, such as firms, and output can depend on which of
them take part. Everybody is paid the Shapley value, the average contribution to those who arrived
earlier over all orders of arrival. The answer seems to depend on the whole production function.

Under a condition on the other players, a single production function decides. If the union does not lose
when one worker alone already produces everything, `f_1(k) = min(k, 1)`, then it does not lose for any
nondecreasing concave production function that gives `0` without workers. This can be read off one
integral. The other players enter through a nonnegative monotone function `q` of the set of those
present. If some workers stay outside and `q` is not zero, a union that passes this test has at least `(n
- s)(n - s + 1)` members, where `s` is its size. The condition holds for all submodular `q`, and its
constant `1` is best possible.

The size bound is necessary, not sufficient. The constant is best possible for the class of all these
games together, not for each single function `q`.

## Scope and Verified Claims

`Challenge.lean` states 11 theorems. They are the main theorem, its four parts, two corollaries and four
theorems about examples, so they are not 11 independent results. The library proves all of them,
`Solution.lean` exports the proofs and `comparator.json` lists them. There is no `sorry` outside
`Challenge.lean`, no `native_decide` and no external hypothesis. The proofs use only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

Setting for the whole list.

- There are `n` identical workers and a finite set `T`, possibly empty, of other players. A coalition
  with `k` workers and the set `B` of other players is worth `f(k) q(B)`. In every item `q` has
  nonnegative values and is monotone.
- `C_n` is the set of functions `f` with `f(0) = 0` that are nondecreasing and concave on `{0, …, n}`,
  and `f_m(k) = min(k, m)`.
- A union of `s` workers replaces them by one player who brings `s` workers. Its gain is its Shapley
  value minus `s` times the Shapley value that one worker had before.
- The marginal-sum bound with constant `κ` says that for every subset `B` of `T` the losses `q(B) - q(B ∖
  {i})`, summed over `i ∈ B`, are at most `κ q(B)`.
- The availability polynomial `p_q(t)` is the sum of `q(B) t^|B| (1 - t)^(|T| - |B|)` over all subsets
  `B` of `T`. The integral test says that the integral of `p_q(t) ((1 - t)^(n - s) - s (1 - t)^(n - 1))`
  over `[0, 1]` is at least `0`.

The names are in the namespace `ShapleyUnionGainReductionSharpConstant`.

**The main theorem**

1. `one_function_union_test`. Let `2 ≤ s ≤ n`. If `q` satisfies the marginal-sum bound with constant 1,
   the gain is nonnegative for every `f` in `C_n` exactly when it is nonnegative for `f_1`, and exactly
   when the integral test holds. If moreover `q` is not identically zero and `s < n`, a nonnegative gain
   for `f_1` implies `(n - s)(n - s + 1) ≤ s`. The two equivalences hold in particular for every
   submodular `q`. For every real `κ > 1` there are a finite set of other players, a function `q` that
   satisfies the marginal-sum bound with constant `κ`, and `n ≥ 3` and `2 ≤ s ≤ n - 1`, for which the
   gain is positive for `f_1` and negative for `f_2`.

**Its four parts**

2. `union_gain_iff`. Let `2 ≤ s ≤ n`, and let `q` satisfy the marginal-sum bound with constant 1. The
   gain is nonnegative for every `f` in `C_n` exactly when it is nonnegative for `f_1`, and this holds
   exactly when the integral test holds.
3. `union_size_bound`. Let `2 ≤ s < n`, and let `q` satisfy the marginal-sum bound with constant 1 and
   not be identically zero. If the gain for `f_1` is nonnegative, then `(n - s)(n - s + 1) ≤ s`.
4. `union_gain_iff_of_submodular`. Let `2 ≤ s ≤ n`, and let `q` be submodular. Then `q` satisfies the
   marginal-sum bound with constant 1, the gain is nonnegative for every `f` in `C_n` exactly when it is
   nonnegative for `f_1`, and this holds exactly when the integral test holds.
5. `constant_one_best_possible`. For every real `κ > 1` there are a finite set of other players, a
   function `q` that satisfies the marginal-sum bound with constant `κ`, and `n ≥ 3` and `2 ≤ s ≤ n - 1`,
   for which the gain is positive for `f_1` and negative for `f_2`.

**Corollaries**

6. `full_union_gain_nonneg`. Let `n ≥ 2` and `s = n`. The gain is nonnegative for every `f` in `C_n`. The
   marginal-sum bound is not assumed. This case already follows from work of Segal.
7. `safe_union_succ`. Let `2 ≤ s < n`, and let `q` satisfy the marginal-sum bound with constant 1. If the
   gain of a union of `s` workers is nonnegative for every `f` in `C_n`, then so is the gain of a union of
   `s + 1` workers. This is not claimed to be new.

**Examples**

8. `competing_firms_gain`. Let the other players be `c ≥ 1` firms, and let `q` be 1 if at least one firm
   is present and 0 if none is. This `q` has nonnegative values, is monotone and submodular, and `p_q(t)
   = 1 - (1 - t)^c`. For `2 ≤ s ≤ n` and `r = n - s` the gain for `f_1` is `c/((r + 1)(r + c + 1)) -
   sc/(n(n + c))`. For every `r ≥ 1` it is zero if `n = r(r + c + 1)` and `s = r(r + c)`.
9. `safe_union_competing_firms_iff`. Let the other players and `q` be as in the last item. For `2 ≤ s ≤ n`
   and `r = n - s` the gain is nonnegative for every `f` in `C_n` exactly when `r(r + c + 1) ≤ n`.
10. `explicit_game_two`. Let there be 235 other players and `q(B) = min(|B|, 20)^2`. This `q` has
    nonnegative values, is monotone and satisfies the marginal-sum bound with constant 2. For a union of
    27 of 30 workers the gain for `f_1` is positive and differs from 0.153216 by less than one millionth,
    and the gain for `f_2` is negative and differs from -2.441295 by less than one millionth.
11. `explicit_game_three_halves`. Let there be 400 other players and `q(B) = min(|B|, 30)^(3/2)`. This `q`
    has nonnegative values, is monotone and satisfies the marginal-sum bound with constant 3/2. For a
    union of 55 of 60 workers the gain for `f_1` is at least 0.349402 and the gain for `f_2` is at most
    -0.205594.

The library also proves `threshold_isConcaveTech`, that `f_m` belongs to `C_n` for `1 ≤ m ≤ n`. It is a
supporting lemma and not a compared theorem.

## The proof

`sources/proof.md` is the written proof, and `sources/lean-proof.md` compares it with the Lean proof step
by step. The Beta integral turns Shapley values into integrals of `p_q`. The marginal-sum bound with
constant `1` gives `t p_q'(t) ≤ p_q(t)` on `[0, 1]`, which bounds the integrals that belong to one
worker. The size bound follows. Now let the gain for `f_1` be nonnegative and let `q` be nonzero. Then
the gains for the step functions first rise and then fall, and they sum to zero, so all their partial
sums are nonnegative. These partial sums are the gains for `f_1, …, f_n`. For the best constant Lean uses
an explicit family of games in place of the limits of the written proof. The function `q` takes only
three values there, and the gains are rational functions of one parameter.

The corollaries and `safe_union_competing_firms_iff` are not in `sources/proof.md`. The last section of
`sources/lean-proof.md` describes their proofs.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the statements, the proofs under the same names, and
  the list of compared theorems.
- The modules below are in the folder `ShapleyUnionGainReductionSharpConstant`.
- `Defs`: the definitions of `Challenge.lean`.
- `Orders`, `Moments`: the Shapley value as a sum over coalitions and as an integral.
- `Availability`, `SizeBound`, `Reduction`: part (i) of the main theorem.
- `Symmetric`, `Sharp`: functions of the number of other players, and part (ii).
- `SmallGames`, `Examples`: competing firms, games computed order by order, and the two explicit games.
- `Main`: the compared theorems.
- `Sanity`: data that meet the hypotheses of the compared theorems, and tests of the definitions.
- `Verify`: prints the axioms of the public theorems of the library.

## Prior Work and Antecedents

The search log is `sources/litsearch.md`. The case in which all workers unite follows from work of Segal,
and Jeon treats two merging operators who face one essential facility. The search found no earlier work
with the test by `f_1`, the integral test for general `q`, the size bound or the best constant `1`. These
are the nearest works found. The log was closed before the paper was written. For the paper the published
article of Stole and Zwiebel (1996) and Chapter 4 of the dissertation of Cherdron were opened too, and the
abstracts of Derks and Tijs, Inderst and Wey, Chipty and Snyder, Jun and Kim, Bae, and Owen were read.

- Ilya Segal, *[Collusion, Exclusion, and Inclusion in Random-Order Bargaining](https://doi.org/10.1111/1467-937X.00251)*. Proposition 3 and Section 7.1 already imply that a union of all workers (s = n) does not lose for nondecreasing concave f and monotone q. `full_union_gain_nonneg` is this result, and Lean proves it through the integral formula for the gain and not through the third differences of Segal. For s < n the third difference of f enters and that condition does not decide the question.
- Seonghoon Jeon, *[Shapley Bargaining and Merger Incentives in Network Industries with Essential Facilities](https://doi.org/10.15057/13780)*. Theorem 4 treats two merging operators facing one essential facility, with two or three operators in all. For operators of equal size, Jeon gives a strict gain under strict concavity of profit. With one firm (`q = anyFirm`), `s = 2` and `n = 2` or `3`, `safe_union_competing_firms_iff` independently gives `Δ(f) ≥ 0` for every `f` in `C_n` through the test by `f_1`. The strict inequality lies outside the Lean statement.
- Jan Vondrák, *[A note on concentration of submodular functions](https://arxiv.org/abs/1005.2791)*. Applied to a multiple of q - q(∅), Lemma 2.2 gives the marginal-sum bound with constant 1 for nonnegative monotone submodular functions q. This is the first claim of `union_gain_iff_of_submodular`. Lean proves it directly, as `marginalSumBound_of_submodular`, and does not use the lemma of Vondrák.
- Ramón Flores, Elisenda Molina, Juan Tejada, *[The Shapley group value](https://arxiv.org/abs/1412.5429)*. Restates the theorem of Segal and a sufficient condition of Derks and Tijs for profitable mergers.
- Lars A. Stole, Jeffrey Zwiebel, *[Organizational Design and Technology Choice under Intrafirm Bargaining](https://econpapers.repec.org/RePEc:aea:aecrev:v:86:y:1996:i:1:p:195-222)*. A union of all employees who face one firm is desirable for them if the technology is concave. This is the case s = n with one indispensable firm. `full_union_gain_nonneg` contains it, with a proof that does not use this article.
- J. V. Montez, *[Downstream mergers and producer's capacity choice: why bake a larger pie when getting a smaller slice?](https://doi.org/10.1111/j.0741-6261.2007.00120.x)*. Mergers of firms that buy from one producer. By Proposition 2 the share of the producer falls under integration if its capacity is too small to supply all firms fully. If the capacity suffices, the share stays the same. Row C18 of the search log `sources/litsearch.md` leaves out this condition. The text that was read is the working paper.
- Roman Inderst, Christian Wey, *[Bargaining, mergers, and technology choice in bilaterally oligopolistic industries](https://doi.org/10.2307/3087440)*. Mergers on both sides of a market with payoffs given by the Shapley value. Only the abstract was read.
- Malte Cherdron, *[Essays on Heterogeneity in Economic Networks](https://madoc.bib.uni-mannheim.de/69/)*, Chapter 4 with Konrad Stahl. Computes the effect of a merger of two players on the Shapley value of each of the others by third differences. It has no test for a class of production functions.
- Tackseung Jun, Jeong-Yoo Kim, *[Profitability of a merger on networks](https://doi.org/10.1111/j.1467-9957.2010.02175.x)*. Gives conditions under which no group of players on a network gains from a merger. They concern the shape of the network and third differences of the worth. Only the abstract was read, and the exact conditions are not known to us.
- Tasneem Chipty, Christopher M. Snyder, *[The role of firm size in bilateral bargaining: a study of the cable television industry](https://doi.org/10.1162/003465399558111)*. A merger of buyers improves their position if the surplus function of the supplier is concave, in a model of separate negotiations. Only the abstract was read.
- Hyung Bae, *[Impact of labour unions on the merger incentive of firms](https://doi.org/10.1080/1351161042000320407)*. How labour unions change the incentive of firms to merge. The players who merge there are firms and not workers. Only the abstract was read.
- Jean Derks, Stef Tijs, *[On merge properties of the Shapley value](https://doi.org/10.1142/S0219198900000214)*. A sufficient condition for profitable mergers, restated by Flores, Molina and Tejada. Only the abstract was read.
- Peter H. Knudsen, Lars Peter Østerdal, *[Merging and splitting in cooperative games: some (im)possibility results](https://doi.org/10.1007/s00182-012-0337-7)*. Examples in which mergers gain or lose in Shapley value on convex games. The text that was read is the working paper.
- Roger Guesnerie, *[Monopoly, syndicate, and Shapley value: About some conjectures](https://doi.org/10.1016/0022-0531%2877%2990099-0)*. doi:10.1016/0022-0531(77)90099-0. Syndicates in large replica economies. The text that was read is the 1976 working paper.
- Roy Gardner, *[Shapley value and disadvantageous monopolies](https://doi.org/10.1016/0022-0531%2877%2990026-6)*. doi:10.1016/0022-0531(77)90026-6. It compares the monopoly of a whole class in a continuum economy with perfect competition. The text that was read is the working paper of 1976.
- Hélène Ferrer, Guillermo Owen, Fabrice Valognes, *[Stable syndicates of factor owners and distribution of social output: a Shapley value approach](https://doi.org/10.1007/s00355-011-0622-6)*. Asks when members wish to stay in a syndicate of factor owners. Only the abstract was read.
- Hans Haller, *[Collusion properties of values](https://doi.org/10.1007/BF01247318)*. Agreements between two players, mainly in weighted majority games. Only the abstract was read.
- Anat Levy, Lloyd S. Shapley, *[Individual and Collective Wage Bargaining](https://doi.org/10.2307/2527225)*. One employer and unions that face a continuum of workers. Only the abstract was read.
- Lloyd S. Shapley, Martin Shubik, *[Ownership and the Production Function](https://doi.org/10.2307/1879674)*. Values of production games with a landowner and laborers. The text that was read is Cowles Foundation Discussion Paper No. 167 (1964).
- Martin Stancsics, *[The value of being indispensable: a cooperative approach to bargaining with a continuum of players](https://github.com/stanmart/phd-thesis)*. Limit values for large players who face a growing fringe. No fringe players are merged.
- Paolo Di Giannatale, *[Collusive agreements in a cooperative setting](https://hdl.handle.net/11565/4053460)*. Contracts between two players under random-order values.
- S. Béal, S. Ferrières, E. Rémila, P. Solal, *[The proportional Shapley value and applications](https://doi.org/10.1016/j.geb.2017.08.010)*. A Shapley formula for a land production economy. Mergers are not studied.
- L. S. Shapley, *[A value for n-person games](https://doi.org/10.1515/9781400881970-018)*. The origin of the Shapley value.
- G. Owen, *[Multilinear extensions of games](https://doi.org/10.1287/mnsc.18.5.64)*. The polynomial `p_q` is the multilinear extension on the diagonal. Only the abstract was read.
- R. Olfati-Saber, *[A Structural Theory of Cooperative Games with Nonlinear Returns](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7317258)*. Could not be opened. Whether its theorems touch the case studied here remains unchecked.

## Verification

```sh
lake build
lake env lean ShapleyUnionGainReductionSharpConstant/Verify.lean
```

Companion archive page:
https://mathdiscoveries.org/results/shapley-union-gain-reduction-and-sharp-constant

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
