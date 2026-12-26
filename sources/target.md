# Target Statement

## Definitions and Setup

Let $n \ge 2$ be an integer, let $A$ be a set of $n$ identical workers, and let $T$ be a finite set, possibly empty and disjoint from $A$, of other players, who may all be different.

- Let $C_n$ be the set of nondecreasing concave functions $f: \{0, 1, \dots, n\} \to \mathbb{R}$ with $f(0) = 0$, where concave means that $f(k+1) - f(k)$ is nonincreasing in $k \in \{0, 1, \dots, n-1\}$.
- For each integer $m$ with $1 \le m \le n$, let $f_m(k) = \min(k, m)$, which belongs to $C_n$.
- Let $q: 2^T \to [0, \infty)$ be monotone, meaning $q(B) \le q(B')$ whenever $B \subseteq B' \subseteq T$.
- The cooperative game on $A \cup T$ has coalition worth
  $$v(S) = f(|S \cap A|)\, q(S \cap T) \qquad (S \subseteq A \cup T).$$
- Each player is paid the Shapley value, that is, the expected marginal contribution of the player when all players arrive in a uniformly random order. Let $W(f)$ be the Shapley value of one worker in this game.
- For an integer $s$ with $2 \le s \le n$, a union of size $s$ replaces $s$ of the workers by a single player who contributes $s$ workers whenever present; the other $n - s$ workers and the players in $T$ are unchanged. Let $U(f)$ be the Shapley value of the union in the new game, and let
  $$\Delta(f) = U(f) - s W(f)$$
  be its gain, for the given $n$, $s$, $T$, and $q$.
- The availability polynomial of $q$ is
  $$p_q(t) = \sum_{B \subseteq T} q(B)\, t^{|B|} (1 - t)^{|T| - |B|} \qquad (t \in [0, 1]),$$
  with the standard polynomial convention $0^0 = 1$.
- For a real number $\kappa \ge 1$, say that $q$ satisfies the *marginal-sum bound with constant $\kappa$* if, for every subset $B \subseteq T$,
  $$\sum_{i \in B} \bigl[ q(B) - q(B \setminus \{i\}) \bigr] \le \kappa\, q(B),$$
  where $B \setminus \{i\}$ is the set $B$ with the element $i$ removed and an empty sum is $0$.
- The function $q$ is *submodular* if
  $$q(B) + q(B') \ge q(B \cup B') + q(B \cap B') \qquad \text{for all } B, B' \subseteq T.$$

## Theorem

**(i)** Suppose $q$ satisfies the marginal-sum bound with constant $1$. Then for every $n \ge 2$ and every $s \in \{2, \dots, n\}$ the following are equivalent:
- **(a)** $\Delta(f) \ge 0$ for every $f \in C_n$;
- **(b)** $\Delta(f_1) \ge 0$;
- **(c)** $\displaystyle\int_0^1 p_q(t)\,\bigl[(1 - t)^{n-s} - s(1 - t)^{n-1}\bigr]\,dt \ge 0$.

If moreover $q$ is not identically zero and $s < n$, these conditions imply
$$s \ge (n - s)(n - s + 1).$$
In particular, (a), (b), and (c) are equivalent for every monotone submodular $q: 2^T \to [0, \infty)$.

**(ii)** The constant $1$ is best possible: for every real $\kappa > 1$ there exist a finite set $T$, a monotone $q: 2^T \to [0, \infty)$ satisfying the marginal-sum bound with constant $\kappa$, and integers $n \ge 3$ and $2 \le s \le n - 1$, such that
$$\Delta(f_1) > 0 > \Delta(f_2).$$
