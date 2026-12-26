# Search log

> This package omits the external scripts described here.

Claim: Single-Threshold Reduction and Sharp Marginal-Sum Threshold for Shapley Union Gains
Role: novelty.
Written with the external script (the literature-search skill).

## Restatements

**Field A: total positivity / stochastic comparison of Beta-binomial mixtures (probability).**
Give each player an independent uniform arrival time; condition on the time t of the player whose marginal contribution is measured. The set of present players of T is then a product-Bernoulli(t) random subset, and p_q(t) = E[q(random subset)] is the multilinear extension of q on the diagonal. Let K_N denote a Binomial(N,t) variable. Then
W(f) = int_0^1 p_q(t) E[f(K_{n-1}+1) - f(K_{n-1})] dt and U(f) = int_0^1 p_q(t) E[f(K_{n-s}+s) - f(K_{n-s})] dt.
Every f in C_n is a nonnegative combination of the truncations f_m(k)=min(k,m), 1<=m<=n. The claim: under the hypothesis t p_q'(t) <= p_q(t) (which the marginal-sum bound with constant 1 gives, since t p_q'(t) = E[sum_{i in B}(q(B)-q(B-i))]), a signed Beta-mixture functional is nonnegative on the whole cone of concave functions, for given n>=2 and 2<=s<=n, if and only if it is nonnegative on the first extreme ray f_1. Part (ii): for every kappa>1 the implication fails between f_1 and f_2 for some T, q, n>=3, 2<=s<=n-1. Terms: variation diminishing, single crossing, increasing concave order, order statistics, Beta mixtures, extreme rays. Status: derived reformulation; that a general theorem gives the reduction is only a search lead.

**Field B: self-bounding and submodular set functions (concentration of measure, learning theory, combinatorial optimisation).**
The marginal-sum bound, sum_{i in B}[q(B)-q(B-i)] <= kappa q(B) for every subset B of T, is for kappa=1 the homogeneous sum condition in the definition of a self-bounding function (Boucheron, Lugosi, Massart), without the extra normalisation that each increment is at most 1; for general kappa it is the (a,0)-self-bounding condition with a=kappa. Monotone nonnegative submodular (and XOS / fractionally subadditive) functions satisfy it with kappa=1. The claim: for monotone (1,0)-self-bounding q:2^T->[0,infinity), the diagonal multilinear extension p_q satisfies "p_q(t)/t nonincreasing", and for all n>=2, 2<=s<=n this makes one weighted integral test of p_q decide the sign of a family of integrals indexed by m=1,...,n; the self-bounding constant 1 cannot be raised to any kappa>1. Status: the translation of the hypothesis is exact; a theorem in this field about merging gains is only a search lead.

Outcomes of the two restatement searches:

| restatement | source | actual query | outcome |
|---|---|---|---|
| A | Scholar | Beta mixture binomial single crossing concave functions extreme rays truncation Shapley merging gain | 5 results, none relevant |
| A | arXiv | all:"variation diminishing" AND all:binomial AND all:concave | 1 result, not relevant |
| B | CORE | self-bounding function monotone submodular Shapley value merging players | not run: the shared daily CORE limit was used up |
| B | arXiv (free replacement) | all:"self-bounding" AND all:submodular | 5 results; Vondrak arXiv:1005.2791 gives the submodular case of the hypothesis |
| B | Scholar | self-bounding set function submodular multilinear extension p(t)/t nonincreasing Bernoulli random subset | 3 results, none on merging gains |

## Budget

Read 2026-12-25T19:02:25Z (the external script -b, exit 0):

```
scholar provider: serper (requested: auto)
caps: SERPER_HOUR_STOP=200 SERPER_DAY_STOP=1500 SERPER_POD_MONTH_CAP=250 SERPER_CREDIT_CAP=52400 SCHOLAR_HOUR_STOP=45 SCHOLAR_MONTH_FLOOR=6 POD_SCHOLAR_MONTH_CAP=40 CORE_MINUTE_CAP=8 CORE_DAY_CAP=950
scholar searches this month, this search: 7
scholar searches this month, all pods: 1143
core requests in the last minute: 0; today (UTC): 950
reservations with no outcome: 0 in flight, 0 abandoned (both counted toward the caps)
serper key: present (ok)
serper credits logged: 1216; cap: 52400; cap remaining: 51184
serper searches in the last hour: 152 (stop 200)
serper searches in the last 24 hours: 1220 (stop 1500)
serper searches this month, this search: 7 (cap 250)
```

Not recorded: 432 lines on the local ledger and on other searches' usage.

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-25T19:02:45Z | arxiv |  |  | all:"Shapley value" AND all:union AND all:workers AND all:concave | 0 | 0 | records/20261225T190245Z-arxiv-all-shapley-value-and-all-union-and-all.json |
| 2026-12-25T19:02:47Z | arxiv |  |  | all:"Shapley value" AND all:merger AND all:submodular | 0 | 0 | records/20261225T190247Z-arxiv-all-shapley-value-and-all-merger-and-all.json |
| 2026-12-25T19:02:56Z | arxiv |  |  | all:"random-order" AND all:collusion AND all:bargaining | 0 | 0 | records/20261225T190256Z-arxiv-all-random-order-and-all-collusion-and-a.json |
| 2026-12-25T19:03:06Z | arxiv |  |  | all:"self-bounding" AND all:submodular | 5 | 5 | records/20261225T190306Z-arxiv-all-self-bounding-and-all-submodular.json |
| 2026-12-25T19:03:12Z | arxiv |  |  | all:"variation diminishing" AND all:binomial AND all:concave | 1 | 1 | records/20261225T190312Z-arxiv-all-variation-diminishing-and-all-binomi.json |
| 2026-12-25T19:03:18Z | hexagon |  |  | Shapley value union gain identical workers concave production | 0 | 0 | records/20261225T190318Z-hexagon-shapley-value-union-gain-identical-worke.json |
| 2026-12-25T19:03:19Z | hexagon |  |  | profitability of merging players Shapley value | 0 | 0 | records/20261225T190319Z-hexagon-profitability-of-merging-players-shapley.json |
| 2026-12-25T19:03:30Z | hexagon |  |  | self-bounding function multilinear extension submodular | 0 | 0 | records/20261225T190330Z-hexagon-self-bounding-function-multilinear-exten.json |
| 2026-12-25T19:04:44Z | scholar |  | novelty | Beta mixture binomial single crossing concave functions extreme rays truncation Shapley merging gain |  | 5 | records/20261225T190444Z-scholar-beta-mixture-binomial-single-crossing-co.json |
| 2026-12-25T19:04:48Z | scholar |  | novelty | Shapley value union of workers profitable concave production function syndicate size threshold |  | 10 | records/20261225T190448Z-scholar-shapley-value-union-of-workers-profitabl.json |
| 2026-12-25T19:04:51Z | scholar |  | novelty | Shapley value one firm many identical workers unionization gain |  | 10 | records/20261225T190450Z-scholar-shapley-value-one-firm-many-identical-wo.json |
| 2026-12-25T19:03:40Z | datacite |  |  | Shapley AND (syndicate OR merger OR union) | 136 | 9 | records/20261225T190340Z-datacite-shapley-and-syndicate-or-merger-or-union.json |
| 2026-12-25T19:05:20Z | datacite |  |  | Segal AND (collusion OR "random-order") | 1 | 1 | records/20261225T190520Z-datacite-segal-and-collusion-or-random-order.json |
| 2026-12-25T19:06:28Z | oeis |  |  | Shapley value | 6 | 6 | records/20261225T190628Z-oeis-shapley-value.json |
| 2026-12-25T19:06:31Z | oeis |  |  | 1,3,7,13,21,31,43 | 10+ | 10 | records/20261225T190631Z-oeis-1-3-7-13-21-31-43.json |
| 2026-12-25T19:06:41Z | zbmath |  |  | Shapley value syndicate | 6 | 6 | records/20261225T190641Z-zbmath-shapley-value-syndicate.json |
| 2026-12-25T19:07:00Z | zbmath |  |  | merging players Shapley value | 4 | 4 | records/20261225T190700Z-zbmath-merging-players-shapley-value.json |
| 2026-12-25T19:07:07Z | zbmath |  |  | Shapley value collusion random order | 1 | 1 | records/20261225T190707Z-zbmath-shapley-value-collusion-random-order.json |
| 2026-12-25T19:08:58Z | zbmath |  |  | disadvantageous monopolies Shapley value | 1 | 1 | records/20261225T190858Z-zbmath-disadvantageous-monopolies-shapley-value.json |
| 2026-12-25T19:09:07Z | openalex |  |  | unionization Shapley value workers collusion firm bargaining concave | 9 | 9 | records/20261225T190907Z-openalex-unionization-shapley-value-workers-collu.json |
| 2026-12-25T19:13:02Z | zbmath |  |  | Ownership and the production function | 30 | 10 | records/20261225T191302Z-zbmath-ownership-and-the-production-function.json |
| 2026-12-25T19:14:26Z | scholar |  | novelty | essential player game Shapley value merger of small players concave |  | 10 | records/20261225T191426Z-scholar-essential-player-game-shapley-value-merg.json |
| 2026-12-25T19:14:29Z | scholar |  | novelty | simple majority one seller several buyers glove market Shapley value buyers cartel gain partial syndicate |  | 10 | records/20261225T191429Z-scholar-simple-majority-one-seller-several-buyer.json |
| 2026-12-25T19:14:32Z | scholar |  | novelty | Ownership and the production function Shapley Shubik landowner workers union Shapley value |  | 1 | records/20261225T191432Z-scholar-ownership-and-the-production-function-sh.json |
| 2026-12-25T19:14:34Z | scholar |  | novelty | self-bounding set function submodular multilinear extension p(t)/t nonincreasing Bernoulli random subset |  | 3 | records/20261225T191434Z-scholar-self-bounding-set-function-submodular-mu.json |
| 2026-12-25T19:16:52Z | scholar |  | novelty | essential facility Shapley value horizontal merger downstream operators |  | 10 | records/20261225T191652Z-scholar-essential-facility-shapley-value-horizon.json |
| 2026-12-25T19:16:58Z | scholar |  | novelty | interchangeable firms Shapley value workers union merger gain |  | 10 | records/20261225T191657Z-scholar-interchangeable-firms-shapley-value-work.json |
| 2026-12-25T19:17:02Z | scholar |  | novelty | symmetric game merging players Shapley value concave worth function unprofitable |  | 10 | records/20261225T191701Z-scholar-symmetric-game-merging-players-shapley-v.json |
| 2026-12-25T19:17:04Z | scholar |  | novelty | additive outside players two-sided market Shapley value horizontal merger same side |  | 10 | records/20261225T191704Z-scholar-additive-outside-players-two-sided-marke.json |
| 2026-12-25T19:17:07Z | scholar |  | novelty | On merge properties of the Shapley value |  | 1 | records/20261225T191707Z-scholar-on-merge-properties-of-the-shapley-value.json |
| 2026-12-25T19:17:10Z | scholar |  | novelty | Shapley value and disadvantageous monopolies |  | 1 | records/20261225T191710Z-scholar-shapley-value-and-disadvantageous-monopo.json |
| 2026-12-25T19:17:11Z | scholar |  | novelty | Organizational Design and Technology Choice under Intrafirm Bargaining |  | 10 | records/20261225T191711Z-scholar-organizational-design-and-technology-cho.json |
| 2026-12-25T19:17:14Z | scholar |  | novelty | Ownership and the Production Function |  | 1 | records/20261225T191714Z-scholar-ownership-and-the-production-function.json |
| 2026-12-25T19:17:16Z | scholar |  | novelty | A Structural Theory of Cooperative Games with Nonlinear Returns |  | 1 | records/20261225T191716Z-scholar-a-structural-theory-of-cooperative-games.json |
| 2026-12-25T19:20:05Z | openalex |  |  | Shapley bargaining and merger incentives in network industries with essential facilities | 66 | 10 | records/20261225T192005Z-openalex-shapley-bargaining-and-merger-incentives.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | web | https://web.stanford.edu/~isegal/collusion.pdf | I. Segal, Collusion, Exclusion, and Inclusion in Random-Order Bargaining, The Review of Economic Studies 70(2), 439-460 (2003), doi:10.1111/1467-937X.00251 | relative | Proposition 3 (p. 450): a third-difference condition Δ3_ijk v(S) ≤ [≥] 0 for all i, j in J and every outside player k characterises bilateral collusion gains uniformly over symmetric random-order values. p. 453: "This is consistent with the finding of Stole and Zwiebel (1996a) that substitutable [complementary] workers extract more [less] bargaining surplus from an indispensable firm by forming a collusive union." |
| C2 | scholar | doi:10.1142/S0219198900000214 | J. Derks and S. Tijs, On merge properties of the Shapley value, International Game Theory Review 2(4), 249-257 (2000), doi:10.1142/S0219198900000214 | relative | Text not opened; its main result is restated in Flores, Molina and Tejada, Proposition 2 (candidate C10). |
| C3 | web | https://github.com/stanmart/phd-thesis (src/paper/theory/body.tex) | M. Stancsics, The value of being indispensable: a cooperative approach to bargaining with a continuum of players, PhD thesis chapter, University of Zurich (2024) | relative | "Notably, value in the case of multiple, substitutable big players can reformulated as a random order value with a single big player." The theorems give limits of random-order values as the number of fringe players grows; no fringe players are merged. |
| C4 | web | doi:10.1007/s00355-011-0622-6 | H. Ferrer, G. Owen and F. Valognes, Stable syndicates of factor owners and distribution of social output: a Shapley value approach, Social Choice and Welfare 39(2), 553-565 (2012), doi:10.1007/s00355-011-0622-6 | relative | Abstract at https://ideas.repec.org/a/spr/sochwe/v39y2012i2p553-565.html : "we are interested in their stability, i.e., the willingness of the members of the syndicate to stay in the syndicate" |
| C5 | scholar | The American Economic Review 86(1), 195-222 (1996) | L. A. Stole and J. Zwiebel, Organizational Design and Technology Choice under Intrafirm Bargaining, The American Economic Review 86(1), 195-222 (1996) | relative | Text not opened; its unionization result is described by Jeon (candidate C12) and in the authors' 1993 working paper (candidate C16). |
| C6 | web | doi:10.1007/BF01247318 | H. Haller, Collusion Properties of Values, International Journal of Game Theory (1994), doi:10.1007/BF01247318 | relative | Abstract at https://ideas.repec.org/a/spr/jogath/v23y1994i3p261-81.html : "the sum of their Shapley values with the agreement is less than without the agreement" |
| C7 | web | https://www.cepremap.fr/depot/couv_orange/co7604.pdf | R. Guesnerie, Monopoly, syndicate, and Shapley value: About some conjectures, Journal of Economic Theory 15(2), 235-251 (1977), doi:10.1016/0022-0531(77)90099-0 | relative | Section III (p. 12), on Cobb-Douglas homogeneous markets: the syndicate constituted by all agents of one type is strongly A-stable in replica economies E(n), as soon as n is large enough; Section III.B gives a utility function for which it is not weakly A-stable. |
| C8 | zbmath | doi:10.1016/0022-0531(77)90026-6 | Gardner, Shapley value and disadvantageous monopolies, Journal of Economic Theory (1977), doi:10.1016/0022-0531(77)90026-6 | relative | Text not opened; the author's October 1976 working paper of nearly the same title was read in full (candidate C15), and Segal (candidate C1, pp. 454-455) describes the 1977 propositions. |
| C9 | web | doi:10.2307/2527225 | Levy and Shapley, Individual and Collective Wage Bargaining (1997), doi:10.2307/2527225 | relative | zbMATH summary at https://api.zbmath.org/v1/document/1113488 : "The employer and unions (if any) are atomic players, interacting with an `ocean' of infinitesimal individual, unorganized workers." |
| C10 | web | arXiv:1412.5429 | R. Flores, E. Molina and J. Tejada, The Shapley group value, arXiv:1412.5429 (2014) | relative | Proposition 2 (Derks and Tijs, 2000): a coalition C is profitable "whenever all coalitions with positive Harsanyi dividend are either contained in C or have at most one player in common with C". Theorem 3 expresses the marginal contribution of an entrant to the group value through an average second difference. |
| C11 | web | https://www.economics.ku.dk/research/publications/wp/2005/0519.pdf | P. H. Knudsen and L. P. Osterdal, Merging and splitting in cooperative games: some (im)possibility results, International Journal of Game Theory 41(4), 763-774 (2012), doi:10.1007/s00182-012-0337-7 | relative | "Indeed, the Shapley value is neither merging-proof, nor splitting-proof, not even on the class of on convex games, as showed in Example 1 below." |
| C12 | web | https://hit-u.repo.nii.ac.jp/record/2037139/files/HJeco0470202290.pdf | Jeon, Shapley Bargaining and Merger Incentives in Network Industries with Essential Facilities (2006), doi:10.15057/13780 | relative | p. 233, Theorem 3 (two merging operators, any K) needs sign conditions on both the second and the third derivative of the profit function; Theorem 4: for K=2 or 3 the second-derivative sign alone decides. p. 236: "Stole and Zwiebel (1996, p.211) constructed a simple numerical example with K=2 to illustrate the relationship between unionization and the concavity of production technology." |
| C13 | web | https://iris.unibocconi.it/bitstream/11565/4053460/1/1017060.pdf | Di Giannatale, Collusive agreements in a cooperative setting, PhD thesis (2009), https://hdl.handle.net/11565/4053460 | relative | Proposition 6: "Profits increase by a merger if all third players are complementary at" [the merging pair]; Propositions 1-11 treat contracts between two players A and B under random-order values. |
| C14 | scholar | The Quarterly Journal of Economics 81(1), 88-111 (1967), doi:10.2307/1879674 | Shapley and Shubik, Ownership and the Production Function (1967) | relative | Journal text not opened; the authors' 1964 discussion paper of the same title was read in full (candidate C17). |
| C15 | web | https://dr.lib.iastate.edu/server/api/core/bitstreams/50aff3af-e733-4942-b17c-a03beed9bf69/content | Roy Gardner, Shapley Value and Disadvantageous Monopoly, Iowa State University General Staff Paper No. 42 (October 1976) | relative | "In a situation of resource monopoly, all the resource holders have combined to form an atom, and they come to market as an indivisible trading bloc." Theorem 1: "At least one monopoly is advantageous." |
| C16 | web | https://econwpa.ub.uni-muenchen.de/econ-wp/game/papers/9310/9310001.pdf | L. A. Stole and J. Zwiebel, Organizational Design and Technology Choice with Nonbinding Contracts, working paper (July 1993) | relative | p. 20: "A union is desirable from the firm's point of view (and hence undesirable from the employee's point of view) whenever the underlying technology is convex, while the reverse holds true for concave technology." |
| C17 | web | https://cowles.yale.edu/sites/default/files/2022-08/d0167.pdf | L. S. Shapley and M. Shubik, Ownership and the Production Function, Cowles Foundation Discussion Paper No. 167 (March 12, 1964) | relative | Section 4, The Capitalist and Landless Peasants (p. 6): "The core and the value solutions to this game will both show the same limiting behavior as the number of laborers becomes large; the landlord is in a position to obtain all of the gain from the economic activity." (footnote marks omitted; scanned pages read as images) |
| C18 | web | https://www.economics.uci.edu/files/docs/recruitment/w08/montez.pdf | J. Montez, Downstream mergers and producer's capacity choice: why bake a larger pie when getting a smaller slice? | relative | Proposition 2 (Integration aggravates the hold-up) and Lemma 2: the producer's Shapley share falls under any downstream integration contract. The statements compare the producer's share, not the gain of the merging firms. |
| C19 | arxiv | arXiv:1005.2791 | J. Vondrak, A note on concentration of submodular functions | relative | Lemma 2.2: "Every fractionally subadditive function f : 2N → R+ with marginal values in [0, 1] is self-bounding." Preceding text: "Hence, every non-negative monotone submodular function is also self-bounding." |
| C20 | web | https://crese.univ-fcomte.fr/wp-content/uploads/2025/03/WP-2016-08.pdf | S. Beal, S. Ferrieres, E. Remila and P. Solal, The proportional Shapley value and an application, CRESE Working Paper 2016-08 | relative | Section on land production economies: "Shapley and Shubik (1967) do not provide a formulation of the Shapley value, which is not easy to compute." |
| C21 | scholar | https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7317258 | R. Olfati-Saber, A Structural Theory of Cooperative Games with Nonlinear Returns (SSRN 7317258, 2026) | relative | Not opened (SSRN answered HTTP 403). The web-search description of the page says the worth is the product of a rank-diversity term and an aggregate resource function, both evaluated on the same coalition. |
| C22 | web | https://github.com/kolinhuang0427/open-math-results/tree/main/targets | Local refuter-repository matches (five entries of kolinhuang0427/open-math-results) | irrelevant | The five TARGET.md files were opened: bipartiteness of random subgraphs, colouring 2-colorable 3-uniform hypergraphs, constant-depth quantum circuits BQNC0, a BPP=BQP oracle with one-way functions, and LOP-completeness. None concerns cooperative games. |

## Unavailable

- core: the external script exit 3 at 2026-12-25T19:04:47Z: "refused: cap CORE_DAY_CAP: 950 CORE requests today, UTC (cap 950)"

## Not searched

- CORE: the shared daily request limit was used up, so restatement B was searched on arXiv and Scholar instead.
- Journal texts not opened: Derks and Tijs (2000), Ferrer, Owen and Valognes (2012), Stole and Zwiebel (1996), Haller (1994), Gardner (1977), Levy and Shapley (1997), Shapley and Shubik (1967). Each was judged from an abstract, a later account or an earlier version, as recorded in novelty.json. The 1967 article is longer than the 1964 discussion paper that was read and has an appendix that was not seen.
- Guesnerie (1977) was read in its 1976 CEPREMAP version and Knudsen and Osterdal (2012) in the 2005 working paper; the journal versions were not compared line by line.
- Sites that refused the fetcher and were left alone: HAL-SHS (Ferrer et al.), the Tilburg repository and Maastricht pages (Derks and Tijs), RAND and DTIC (Shapley P-3658), EliScholar, and SSRN (Olfati-Saber 2026, seen only through a web-search description).
- Semantic Scholar: one query ran past its time limit and no result was used.
- Printed monographs, seminar notes and works in other languages were not searched.
