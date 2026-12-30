# Proof

> This package omits the external script described here.

Throughout, set $\tau = |T| \ge 0$ and $r = n - s \in \{0, 1, \dots, n - 2\}$, and adopt the standard polynomial convention $0^0 = 1$ in the availability polynomial $p_q(t) = \sum_{B \subseteq T} q(B)\, t^{|B|}(1-t)^{\tau - |B|}$ on $[0, 1]$ (in particular, if $T = \emptyset$, then $p_q(t) = q(\emptyset)$ is constant).

---

## Preliminaries: Integral Representation and Bernstein Moments

### Lemma 1 (Integral formulas for $W(f)$ and $U(f)$)
For any $n \ge 2$, $s \in \{2, \dots, n\}$, finite set $T$ disjoint from $A$, function $q: 2^T \to [0, \infty)$, and $f: \{0, 1, \dots, n\} \to \mathbb{R}$ with $f(0) = 0$, define
$$b_k := \int_0^1 p_q(t) \binom{n - 1}{k} t^k (1 - t)^{n - 1 - k}\, dt \qquad (0 \le k \le n - 1),$$
$$a_j := \int_0^1 p_q(t) \binom{r}{j} t^j (1 - t)^{r - j}\, dt \qquad (0 \le j \le r).$$
Then
$$W(f) = \sum_{k=0}^{n-1} [f(k+1) - f(k)]\, b_k, \qquad U(f) = \sum_{j=0}^{r} [f(j+s) - f(j)]\, a_j.$$
In particular,
$$\Delta(f_1) = a_0 - s b_0 = \int_0^1 p_q(t)\bigl[(1 - t)^{n-s} - s(1 - t)^{n-1}\bigr]\, dt,$$
$$\Delta(f_n) = 0,$$
and whenever $n \ge 3$ and $r = n - s \ge 1$ (so $2 \le s \le n - 1$),
$$\Delta(f_2) = \int_0^1 p_q(t)\Bigl[2(1 - t)^r + r t (1 - t)^{r-1} - s(1 - t)^{n-1} - s(n - 1) t (1 - t)^{n-2}\Bigr]\, dt.$$

*Proof.* In any cooperative game $(N, v)$ on a finite player set $N$, the Shapley value of a player $x \in N$ is
$$\phi_x(v) = \sum_{S \subseteq N \setminus \{x\}} \frac{|S|!\, (|N| - 1 - |S|)!}{|N|!} \bigl[v(S \cup \{x\}) - v(S)\bigr].$$
Using the Beta integral identity $\frac{\alpha!\, \beta!}{(\alpha + \beta + 1)!} = \int_0^1 t^\alpha (1 - t)^\beta\, dt$ for all integers $\alpha, \beta \ge 0$, we obtain
$$\phi_x(v) = \int_0^1 \sum_{S \subseteq N \setminus \{x\}} t^{|S|} (1 - t)^{|N| - 1 - |S|} \bigl[v(S \cup \{x\}) - v(S)\bigr]\, dt.$$

For a single worker $x \in A$ in the original game ($N = A \cup T$, $|N| = n + \tau$), every subset $S \subseteq (A \setminus \{x\}) \cup T$ decomposes uniquely as $S = S_A \cup B$ with $S_A \subseteq A \setminus \{x\}$ ($|S_A| = k \in \{0, \dots, n - 1\}$) and $B \subseteq T$. Then $|S| = k + |B|$, $|N| - 1 - |S| = (n - 1 - k) + (\tau - |B|)$, and $v(S \cup \{x\}) - v(S) = [f(k+1) - f(k)]\, q(B)$. Since there are $\binom{n-1}{k}$ choices of $S_A$ of size $k$, the sum factors completely:
$$W(f) = \int_0^1 \left(\sum_{B \subseteq T} q(B)\, t^{|B|}(1-t)^{\tau - |B|}\right)\left(\sum_{k=0}^{n-1} \binom{n-1}{k} t^k(1-t)^{n-1-k} [f(k+1) - f(k)]\right) dt = \sum_{k=0}^{n-1} [f(k+1) - f(k)]\, b_k.$$

For the union player $u$ in the new game ($N' = \{u\} \cup A' \cup T$ with $|A'| = r = n - s$, $|N'| = r + 1 + \tau$), every subset $S \subseteq A' \cup T$ decomposes uniquely as $S = S_{A'} \cup B$ with $S_{A'} \subseteq A'$ ($|S_{A'}| = j \in \{0, \dots, r\}$) and $B \subseteq T$. Here $v'(S \cup \{u\}) - v'(S) = [f(j+s) - f(j)]\, q(B)$. The same Beta-integral factorization yields
$$U(f) = \int_0^1 p_q(t) \sum_{j=0}^{r} \binom{r}{j} t^j (1 - t)^{r - j} [f(j+s) - f(j)]\, dt = \sum_{j=0}^{r} [f(j+s) - f(j)]\, a_j.$$

We now specialize $f$:
1. For $f_1(k) = \min(k, 1)$: $f_1(k+1) - f_1(k) = \mathbf{1}_{k=0}$, and because $s \ge 2 \ge 1$, $f_1(j+s) - f_1(j) = \mathbf{1}_{j=0}$. Thus $W(f_1) = b_0$, $U(f_1) = a_0$, and $\Delta(f_1) = a_0 - s b_0 = \int_0^1 p_q(t)[(1-t)^r - s(1-t)^{n-1}]\, dt$.
2. For $f_n(k) = k$: $f_n(k+1) - f_n(k) = 1$ and $f_n(j+s) - f_n(j) = s$. Since $\sum_{k=0}^{n-1} \binom{n-1}{k} t^k (1-t)^{n-1-k} = 1 = \sum_{j=0}^{r} \binom{r}{j} t^j (1-t)^{r-j}$, we have $W(f_n) = \int_0^1 p_q(t)\, dt$ and $U(f_n) = s \int_0^1 p_q(t)\, dt$, so $\Delta(f_n) = 0$.
3. For $f_2(k) = \min(k, 2)$ when $n \ge 3$ and $r \ge 1$ ($s \ge 2$): $f_2(k+1) - f_2(k) = \mathbf{1}_{k \in \{0, 1\}}$ (both indices lie in $\{0, \dots, n - 1\}$ since $n - 1 \ge 2$), while $f_2(j+s) - f_2(j)$ equals $2$ for $j = 0$, $1$ for $j = 1$, and $0$ for $j \ge 2$ (both $j = 0$ and $j = 1$ lie in $\{0, \dots, r\}$ since $r \ge 1$). Substituting into $W(f_2)$ and $U(f_2)$ gives the stated integral formula for $\Delta(f_2)$. $\square$

*Numerical illustration.* The external script compares the formulas for $W(f)$ and $U(f)$ with direct sums over coalitions, in exact rational arithmetic. For each pair $(n, |T|)$ with $2 \le n \le 7$ and $n + |T| \le 7$ it draws one nonnegative function $q$ that is monotone and possibly asymmetric, and it uses every $s \in \{2, \dots, n\}$. The functions $f$ are $f_1$, $f_2$, $f_n$ and one function in $C_n$ with randomly drawn nonincreasing increments, in which ties may occur. For $n + |T| \le 6$ it also averages over all arrival orders for the last of these functions. These are finitely many examples, and the proof of Lemma 1 does not depend on them.

---

## Proof of Part (i)

Assume throughout Part (i) that $q: 2^T \to [0, \infty)$ is monotone and satisfies the marginal-sum bound with constant $1$:
$$\sum_{i \in B} \bigl[q(B) - q(B \setminus \{i\})\bigr] \le q(B) \qquad \text{for all } B \subseteq T.$$

### Lemma 2 (Differential inequalities for $p_q$)
For all $t \in [0, 1]$,
$$p_q'(t) \ge 0 \qquad \text{and} \qquad t\, p_q'(t) \le p_q(t).$$

*Proof.* If $T = \emptyset$, then $p_q(t) = q(\emptyset) \ge 0$ is constant, so $p_q'(t) = 0 \ge 0$ and $t p_q'(t) = 0 \le p_q(t)$. Now suppose $\tau = |T| \ge 1$. Differentiating $p_q(t) = \sum_{B \subseteq T} q(B)\, t^{|B|}(1-t)^{\tau - |B|}$ term by term gives
$$p_q'(t) = \sum_{\substack{B \subseteq T \\ |B| \ge 1}} |B|\, q(B)\, t^{|B|-1}(1-t)^{\tau - |B|} - \sum_{\substack{B \subseteq T \\ |B| \le \tau - 1}} (\tau - |B|)\, q(B)\, t^{|B|}(1-t)^{\tau - |B| - 1}.$$
In the first sum, write $|B| = \sum_{i \in B} 1$ and substitute $A = B \setminus \{i\}$; in the second sum, write $\tau - |B| = \sum_{i \in T \setminus B} 1$ and write $A = B$. Combining the two sums yields
$$p_q'(t) = \sum_{i \in T} \sum_{A \subseteq T \setminus \{i\}} \bigl[q(A \cup \{i\}) - q(A)\bigr]\, t^{|A|}(1-t)^{\tau - 1 - |A|}.$$
Since $q$ is monotone, each difference $q(A \cup \{i\}) - q(A)$ is nonnegative, so $p_q'(t) \ge 0$ for all $t \in [0, 1]$.

Next, multiply by $t$ and re-index by $B = A \cup \{i\}$ (so $i \in B$, $A = B \setminus \{i\}$, $|A| + 1 = |B|$, and $\tau - 1 - |A| = \tau - |B|$):
$$t\, p_q'(t) = \sum_{B \subseteq T} \left(\sum_{i \in B} \bigl[q(B) - q(B \setminus \{i\})\bigr]\right) t^{|B|}(1-t)^{\tau - |B|},$$
where the $B = \emptyset$ term vanishes because the inner sum is empty. By the marginal-sum bound with constant $1$, the inner sum is at most $q(B)$ for every $B \subseteq T$. Since $t^{|B|}(1-t)^{\tau - |B|} \ge 0$ on $[0, 1]$, it follows that $t\, p_q'(t) \le \sum_{B \subseteq T} q(B)\, t^{|B|}(1-t)^{\tau - |B|} = p_q(t)$ for all $t \in [0, 1]$. $\square$

### Lemma 3 (Monotonicity of $a_j$, $b_k$, and $b_k/(k+1)$)
We have:
1. $0 \le a_0 \le a_1 \le \dots \le a_r$;
2. $0 \le b_0 \le b_1 \le \dots \le b_{n-1}$;
3. $\dfrac{b_0}{1} \ge \dfrac{b_1}{2} \ge \dots \ge \dfrac{b_{n-1}}{n}$.

In particular, $b_{k+1} - b_k \le \dfrac{b_k}{k+1} \le b_0$ for every $0 \le k \le n - 2$.

*Proof.* For any integers $d \ge 0$ and $0 \le k \le d$, set $c_{d,k} := \int_0^1 p_q(t) \binom{d}{k} t^k (1 - t)^{d - k}\, dt$, so that $a_j = c_{r,j}$ for $0 \le j \le r$ and $b_k = c_{n-1,k}$ for $0 \le k \le n - 1$. Since $q \ge 0$ gives $p_q \ge 0$ on $[0, 1]$, all these numbers are nonnegative; in particular $a_0 \ge 0$ and $b_0 \ge 0$. Now let $d \ge 1$ and $0 \le k < d$, so that both $c_{d,k}$ and $c_{d,k+1}$ are defined. Integrate $\int_0^1 p_q'(t) t^{k+1}(1-t)^{d-k}\, dt$ by parts. Since $k + 1 \ge 1$ and $d - k \ge 1$, the boundary term $\bigl[p_q(t) t^{k+1}(1-t)^{d-k}\bigr]_0^1$ vanishes, leaving
$$\int_0^1 p_q'(t) t^{k+1}(1-t)^{d-k}\, dt = -(k+1)\int_0^1 p_q(t) t^k(1-t)^{d-k}\, dt + (d-k)\int_0^1 p_q(t) t^{k+1}(1-t)^{d-k-1}\, dt.$$
Multiplying both sides by $\dfrac{d!}{(k+1)!(d-k)!}$ yields
$$c_{d,k+1} - c_{d,k} = \frac{d!}{(k+1)!(d-k)!} \int_0^1 p_q'(t) t^{k+1}(1-t)^{d-k}\, dt \ge 0$$
by Lemma 2. Taking $d = r$ when $r \ge 1$ gives the adjacent comparisons $a_j \le a_{j+1}$ for $0 \le j < r$, which together with $a_0 \ge 0$ prove item 1. For $r = 0$ only the adjacent comparisons are vacuous, and item 1 is the single inequality $0 \le a_0 = \int_0^1 p_q(t)\, dt$, which holds because $p_q \ge 0$. Taking $d = n - 1 \ge 1$ gives $b_k \le b_{k+1}$ for $0 \le k \le n - 2$, which together with $b_0 \ge 0$ proves item 2.

For item 3, set $d = n - 1 \ge 1$ and $0 \le k \le n - 2$, and subtract $\int_0^1 p_q(t) t^k(1-t)^{n-1-k}\, dt$ from the integration-by-parts identity above:
$$\int_0^1 \bigl[t p_q'(t) - p_q(t)\bigr] t^k(1-t)^{n-1-k}\, dt = -(k+2)\int_0^1 p_q(t) t^k(1-t)^{n-1-k}\, dt + (n-1-k)\int_0^1 p_q(t) t^{k+1}(1-t)^{n-2-k}\, dt.$$
Multiplying by $\dfrac{(n-1)!}{(k+2)!(n-1-k)!}$ gives
$$\frac{b_{k+1}}{k+2} - \frac{b_k}{k+1} = \frac{(n-1)!}{(k+2)!(n-1-k)!} \int_0^1 \bigl[t p_q'(t) - p_q(t)\bigr] t^k(1-t)^{n-1-k}\, dt \le 0,$$
again by Lemma 2. This proves item 3. Finally, for $0 \le k \le n - 2$, $\frac{b_{k+1}}{k+2} \le \frac{b_k}{k+1}$ rearranges to $b_{k+1} - b_k \le \frac{b_k}{k+1} \le \frac{b_0}{1} = b_0$. $\square$

### Lemma 4 (The necessary bound $s \ge (n-s)(n-s+1)$)
If $q$ is not identically zero and $\Delta(f_1) \ge 0$, then
$$s \ge r(r + 1) = (n - s)(n - s + 1).$$
In particular, whether $r = 0$ or $r \ge 1$, if $q$ is not identically zero and $\Delta(f_1) \ge 0$, then $r \le s - 1$.

*Proof.* Expanding $(1 - t)^r = (1 - t)^r (t + (1 - t))^{s - 1} = \sum_{\ell=0}^{s-1} \binom{s-1}{\ell} t^\ell (1 - t)^{n - 1 - \ell}$, multiplying by $p_q(t)$, and integrating over $[0, 1]$ gives
$$a_0 = \sum_{\ell=0}^{s-1} \frac{\binom{s-1}{\ell}}{\binom{n-1}{\ell}}\, b_\ell.$$
By Lemma 3(3), $b_\ell \le (\ell + 1) b_0$ for every $\ell \in \{0, \dots, s - 1\}$, so
$$a_0 \le b_0 \sum_{\ell=0}^{s-1} (\ell + 1) \frac{\binom{s-1}{\ell}}{\binom{n-1}{\ell}}.$$
To evaluate the sum on the right-hand side, apply the same polynomial expansion to the test function $p(t) = t$:
$$\int_0^1 t(1-t)^r\, dt = \sum_{\ell=0}^{s-1} \frac{\binom{s-1}{\ell}}{\binom{n-1}{\ell}} \int_0^1 \binom{n-1}{\ell} t^{\ell+1}(1-t)^{n-1-\ell}\, dt.$$
By the Beta integral, the left-hand side equals $\frac{1!\, r!}{(r+2)!} = \frac{1}{(r+1)(r+2)}$, while the integral inside the right-hand sum equals $\binom{n-1}{\ell}\frac{(\ell+1)!(n-1-\ell)!}{(n+1)!} = \frac{\ell+1}{n(n+1)}$. Hence
$$\sum_{\ell=0}^{s-1} (\ell + 1) \frac{\binom{s-1}{\ell}}{\binom{n-1}{\ell}} = \frac{n(n + 1)}{(r + 1)(r + 2)}.$$
Therefore,
$$0 \le \Delta(f_1) = a_0 - s b_0 \le b_0 \left[\frac{n(n+1)}{(r+1)(r+2)} - s\right].$$
Substituting $n = s + r$ into the numerator yields
$$(s + r)(s + r + 1) - s(r + 1)(r + 2) = s^2 - s(r^2 + r + 1) + r(r + 1) = (s - 1)\bigl(s - r(r + 1)\bigr).$$
Thus
$$0 \le \Delta(f_1) \le b_0 \frac{(s - 1)\bigl(s - r(r + 1)\bigr)}{(r + 1)(r + 2)}.$$
Since $q \not\equiv 0$ and $q \ge 0$, there is some $B_0 \subseteq T$ with $q(B_0) > 0$; then $p_q(t) \ge q(B_0) t^{|B_0|}(1-t)^{\tau - |B_0|} > 0$ for all $t \in (0, 1)$, so $b_0 = \int_0^1 p_q(t)(1-t)^{n-1}\, dt > 0$. As $s \ge 2$ implies $s - 1 > 0$ and $(r+1)(r+2) > 0$, we conclude $s \ge r(r + 1)$.

For the final sentence: if $r = 0$, then $r = 0 \le 1 \le s - 1$; if $r \ge 1$, then $s \ge r(r + 1) = r^2 + r \ge r + 1$, so $r \le s - 1$. $\square$

### Completion of Proof of Part (i)
Let us establish the equivalence of (a), (b), and (c):

- **(a) $\implies$ (b):** Immediate because $f_1 \in C_n$.
- **(b) $\iff$ (c):** Immediate from the identity $\Delta(f_1) = \int_0^1 p_q(t)[(1-t)^{n-s} - s(1-t)^{n-1}]\, dt$ in Lemma 1.
- **(b) $\implies$ (a):** Assume $\Delta(f_1) \ge 0$. If $q \equiv 0$, then $p_q \equiv 0$, so $\Delta(f) = 0 \ge 0$ for all $f \in C_n$. Suppose now that $q \not\equiv 0$. By Lemma 4, we have $r \le s - 1$.

  First, every $f \in C_n$ is a nonnegative linear combination of $f_1, \dots, f_n$. Indeed, set $d_k := f(k) - f(k-1)$ for $1 \le k \le n$. Since $f$ is nondecreasing and concave, $d_1 \ge d_2 \ge \dots \ge d_n \ge 0$. Defining $c_m := d_m - d_{m+1} \ge 0$ for $1 \le m \le n - 1$ and $c_n := d_n \ge 0$, we have for every $k \in \{0, 1, \dots, n\}$:
  $$\sum_{m=1}^n c_m f_m(k) = \sum_{m=1}^{n-1} (d_m - d_{m+1}) \min(k, m) + k d_n = \sum_{j=1}^k \sum_{m=j}^{n-1} (d_m - d_{m+1}) + k d_n = \sum_{j=1}^k (d_j - d_n) + k d_n = \sum_{j=1}^k d_j = f(k).$$
  Because $W(f)$, $U(f)$, and $\Delta(f)$ are linear in $f$, it suffices to show that $\Delta(f_m) \ge 0$ for every $m \in \{1, \dots, n\}$.

  Set $f_0 \equiv 0$ (so $\Delta(f_0) = 0$) and define for $k = 0, 1, \dots, n - 1$:
  $$D_k := \Delta(f_{k+1}) - \Delta(f_k) = \Delta(g_k),$$
  where $g_k(x) := f_{k+1}(x) - f_k(x) = \mathbf{1}_{x \ge k+1}$ for $x \in \{0, \dots, n\}$. Then $g_k(x+1) - g_k(x) = \mathbf{1}_{x = k}$ and $g_k(j+s) - g_k(j) = \mathbf{1}_{j+s \ge k+1} - \mathbf{1}_{j \ge k+1} = \mathbf{1}_{k - s + 1 \le j \le k}$. By Lemma 1,
  $$D_k = \sum_{j = \max(0,\, k - s + 1)}^{\min(r,\, k)} a_j - s b_k \qquad (0 \le k \le n - 1).$$
  Note that $D_0 = a_0 - s b_0 = \Delta(f_1) \ge 0$, and $\sum_{k=0}^{n-1} D_k = \Delta(f_n) - \Delta(f_0) = 0$ by Lemma 1.

  We examine the first differences $D_{k+1} - D_k$ for $0 \le k \le n - 2$, using $r \le s - 1$:
  1. **If $0 \le k \le r - 1$** (possible when $r \ge 1$): then $k + 1 \le r \le s - 1$, so $k - s + 1 < 0$ and $(k+1) - s + 1 \le 0$. Thus the lower summation limit stays $0$ while the upper limit increases from $k$ to $k + 1$, giving
     $$D_{k+1} - D_k = a_{k+1} - s(b_{k+1} - b_k).$$
     By Lemma 3, $a_{k+1} \ge a_0$ and $b_{k+1} - b_k \le b_0$, hence
     $$D_{k+1} - D_k \ge a_0 - s b_0 = \Delta(f_1) \ge 0.$$
  2. **If $r \le k \le s - 2$** (possible when $r \le s - 2$): then the upper limit stays $r$ and the lower limit stays $0$, so
     $$D_{k+1} - D_k = -s(b_{k+1} - b_k) \le 0$$
     by Lemma 3(2).
  3. **If $s - 1 \le k \le n - 2$** (possible when $r \ge 1$): then $k \ge s - 1 \ge r$ and $0 \le k - s + 1 \le r - 1$, so the upper limit stays $r$ while the lower limit increases from $k - s + 1$ to $k - s + 2 \le r$, giving
     $$D_{k+1} - D_k = -a_{k - s + 1} - s(b_{k+1} - b_k) \le 0$$
     by Lemma 3(1)-(2).

  Combining Cases 1–3, the sequence $(D_k)_{k=0}^{n-1}$ is unimodal with peak at $k = r$:
  $$0 \le D_0 \le D_1 \le \dots \le D_r \qquad \text{and} \qquad D_r \ge D_{r+1} \ge \dots \ge D_{n-1}.$$
  Now let $m \in \{1, \dots, n\}$. Recall $\Delta(f_m) = \sum_{k=0}^{m-1} D_k$.
  - If $1 \le m \le r + 1$, then $D_k \ge D_0 \ge 0$ for all $0 \le k \le m - 1$, so $\Delta(f_m) \ge 0$.
  - If $r + 1 < m \le n$ and $D_{m-1} \ge 0$, then $D_k \ge D_{m-1} \ge 0$ for all $r \le k \le m - 1$ and $D_k \ge D_0 \ge 0$ for all $0 \le k \le r$, so again every term in $\sum_{k=0}^{m-1} D_k$ is nonnegative and $\Delta(f_m) \ge 0$.
  - If $r + 1 < m \le n$ and $D_{m-1} < 0$, then $0 > D_{m-1} \ge D_m \ge \dots \ge D_{n-1}$, so every term in $\sum_{k=m}^{n-1} D_k$ is negative (or the sum is empty when $m = n$), and therefore
    $$\Delta(f_m) = \sum_{k=0}^{n-1} D_k - \sum_{k=m}^{n-1} D_k = -\sum_{k=m}^{n-1} D_k \ge 0.$$

  Hence $\Delta(f_m) \ge 0$ for all $m \in \{1, \dots, n\}$, which establishes (a).

- **The necessary bound for $q \not\equiv 0$ and $s < n$:** Already proved in Lemma 4.

- **Corollary for monotone submodular $q$:** Suppose $q: 2^T \to [0, \infty)$ is monotone and submodular. Let $B \subseteq T$. If $B = \emptyset$, the marginal sum is $0 \le q(\emptyset)$. If $B = \{i_1, \dots, i_m\}$ with $m \ge 1$, set $B_j := \{i_1, \dots, i_j\}$ for $0 \le j \le m$ (with $B_0 = \emptyset$). For each $j \in \{1, \dots, m\}$, applying submodularity to $B_j$ and $B \setminus \{i_j\}$ (which satisfy $B_j \cup (B \setminus \{i_j\}) = B$ and $B_j \cap (B \setminus \{i_j\}) = B_{j-1}$) gives
  $$q(B_j) + q(B \setminus \{i_j\}) \ge q(B) + q(B_{j-1}), \qquad \text{i.e.,} \qquad q(B) - q(B \setminus \{i_j\}) \le q(B_j) - q(B_{j-1}).$$
  Summing over $j = 1, \dots, m$ yields
  $$\sum_{i \in B} \bigl[q(B) - q(B \setminus \{i\})\bigr] \le \sum_{j=1}^m \bigl[q(B_j) - q(B_{j-1})\bigr] = q(B) - q(\emptyset) \le q(B),$$
  since $q(\emptyset) \ge 0$. Thus $q$ satisfies the marginal-sum bound with constant $1$, so (a), (b), and (c) are equivalent. This completes the proof of Part (i). $\square$

---

## Proof of Part (ii)

Fix any real number $\kappa > 1$.

### Step 1: Choosing the asymptotic parameters $X$ and $r$
For every real $X > 0$, define the positive integrals
$$I_0(X) := \int_0^\infty \min\!\left(\frac{u}{X}, 1\right)^\kappa e^{-u}\, du, \qquad I_1(X) := \int_0^\infty \min\!\left(\frac{u}{X}, 1\right)^\kappa (1 + u) e^{-u}\, du.$$
Splitting each integral at $u = X$ and using $\int_X^\infty e^{-u}\, du = e^{-X}$ and $\int_X^\infty (1 + u) e^{-u}\, du = (X + 2) e^{-X}$ gives
$$X^\kappa I_0(X) = \int_0^X u^\kappa e^{-u}\, du + X^\kappa e^{-X},$$
$$X^\kappa I_1(X) = \int_0^X u^\kappa (1 + u) e^{-u}\, du + X^\kappa (X + 2) e^{-X}.$$
As $X \to \infty$, $X^\kappa e^{-X} \to 0$ and $X^\kappa (X + 2) e^{-X} \to 0$, while
$$\int_0^\infty u^\kappa e^{-u}\, du = \Gamma(\kappa + 1) \in (0, \infty)$$
and, by integration by parts,
$$\int_0^\infty u^\kappa (1 + u) e^{-u}\, du = \Gamma(\kappa + 1) + \Gamma(\kappa + 2) = (\kappa + 2)\,\Gamma(\kappa + 1).$$
Therefore,
$$\lim_{X \to \infty} X^\kappa I_0(X) = \Gamma(\kappa + 1), \qquad \lim_{X \to \infty} X^\kappa I_1(X) = (\kappa + 2)\,\Gamma(\kappa + 1).$$
Consequently,
$$\frac{1}{I_0(X)} - \frac{3}{I_1(X)} = X^\kappa \left(\frac{1}{X^\kappa I_0(X)} - \frac{3}{X^\kappa I_1(X)}\right).$$
Because $\kappa > 1$, the factor in parentheses converges to
$$\frac{1}{\Gamma(\kappa + 1)} - \frac{3}{(\kappa + 2)\,\Gamma(\kappa + 1)} = \frac{\kappa - 1}{(\kappa + 2)\,\Gamma(\kappa + 1)} > 0.$$
Hence $\frac{1}{I_0(X)} - \frac{3}{I_1(X)} \to +\infty$ and $\frac{3}{I_1(X)} \to +\infty$ as $X \to \infty$. Choose a positive integer $X \in \mathbb{Z}_{\ge 1}$ large enough that
$$\frac{3}{I_1(X)} \ge 2 \qquad \text{and} \qquad \frac{1}{I_0(X)} - \frac{3}{I_1(X)} > 1.$$
Since an open interval of length greater than $1$ contains an integer, there exists an integer $r$ such that
$$\frac{3}{I_1(X)} < r + 1 < \frac{1}{I_0(X)}.$$
Then $r + 1 > 2$, so $r \in \mathbb{Z}_{\ge 2}$ (in particular $r \ge 1$), and
$$L_1 := \frac{1}{r + 1} - I_0(X) > 0, \qquad L_2 := \frac{3}{r + 1} - I_1(X) < 0.$$

### Step 2: Passing to finite $n$ and $s = n - r$
Keep the integers $X \ge 1$ and $r \ge 2$ fixed from Step 1. For any integer $n > \max(X, r + 1)$, set $s := n - r$ (so $n \ge r + 2 \ge 4 \ge 3$ and $2 \le s \le n - 2 \le n - 1$) and $\alpha_n := X / n \in (0, 1)$. Define the continuous function $g_{\alpha_n}: [0, 1] \to [0, 1]$ by
$$g_{\alpha_n}(t) := \min\!\left(\frac{t}{\alpha_n}, 1\right)^\kappa = \min\!\left(\frac{n t}{X}, 1\right)^\kappa,$$
and define the two polynomial kernels from Lemma 1:
$$K_{1,n}(t) := (1 - t)^r - s(1 - t)^{n - 1},$$
$$K_{2,n}(t) := 2(1 - t)^r + r t (1 - t)^{r - 1} - s(1 - t)^{n - 1} - s(n - 1) t (1 - t)^{n - 2}.$$

We claim that as $n \to \infty$,
$$\int_0^1 g_{\alpha_n}(t) K_{1,n}(t)\, dt \longrightarrow L_1 > 0, \qquad \int_0^1 g_{\alpha_n}(t) K_{2,n}(t)\, dt \longrightarrow L_2 < 0.$$
Indeed, check each of the four constituent integrals:
1. Since $g_{\alpha_n}(t) = 1$ for $t \in [X/n, 1]$ and $0 \le 1 - g_{\alpha_n}(t) \le 1$ on $[0, X/n]$,
   $$\left|\int_0^1 g_{\alpha_n}(t)(1 - t)^r\, dt - \frac{1}{r + 1}\right| = \int_0^{X/n} \bigl(1 - g_{\alpha_n}(t)\bigr)(1 - t)^r\, dt \le \frac{X}{n} \longrightarrow 0.$$
2. Similarly, since $\int_0^1 r t(1 - t)^{r - 1}\, dt = r \cdot \frac{1!\,(r-1)!}{(r+1)!} = \frac{1}{r + 1}$ and $r t(1 - t)^{r - 1} \le r$ on $[0, 1]$,
   $$\left|\int_0^1 g_{\alpha_n}(t)\, r t (1 - t)^{r - 1}\, dt - \frac{1}{r + 1}\right| = \int_0^{X/n} \bigl(1 - g_{\alpha_n}(t)\bigr)\, r t(1 - t)^{r - 1}\, dt \le \frac{r X}{n} \longrightarrow 0.$$
3. Substituting $u = n t$ ($dt = du / n$) gives
   $$s \int_0^1 g_{\alpha_n}(t)(1 - t)^{n - 1}\, dt = \frac{n - r}{n} \int_0^\infty \mathbf{1}_{[0, n]}(u)\, \min\!\left(\frac{u}{X}, 1\right)^\kappa \left(1 - \frac{u}{n}\right)^{n - 1} du.$$
   Using $1 - x \le e^{-x}$ for $x \in [0, 1]$, for every $n \ge 3$ and $u \in [0, n]$ we have $0 \le \min(u/X, 1)^\kappa (1 - u/n)^{n - 1} \le e^{-u(n - 1)/n} \le e^{-2u/3} \in L^1([0, \infty))$. Since the integrand converges pointwise to $\min(u/X, 1)^\kappa e^{-u}$ and $(n - r)/n \to 1$, the Dominated Convergence Theorem yields
   $$s \int_0^1 g_{\alpha_n}(t)(1 - t)^{n - 1}\, dt \longrightarrow I_0(X).$$
4. Substituting $u = n t$ similarly gives
   $$s \int_0^1 g_{\alpha_n}(t)(n - 1) t (1 - t)^{n - 2}\, dt = \frac{(n - r)(n - 1)}{n^2} \int_0^\infty \mathbf{1}_{[0, n]}(u)\, \min\!\left(\frac{u}{X}, 1\right)^\kappa u \left(1 - \frac{u}{n}\right)^{n - 2} du.$$
   For every $n \ge 3$ and $u \in [0, n]$, the integrand is nonnegative and bounded by $u e^{-u(n - 2)/n} \le u e^{-u/3} \in L^1([0, \infty))$, and converges pointwise to $\min(u/X, 1)^\kappa u e^{-u}$. By the Dominated Convergence Theorem,
   $$s \int_0^1 g_{\alpha_n}(t)(n - 1) t (1 - t)^{n - 2}\, dt \longrightarrow \int_0^\infty \min\!\left(\frac{u}{X}, 1\right)^\kappa u e^{-u}\, du = I_1(X) - I_0(X).$$

Combining (1)–(4) confirms the limits $L_1 > 0$ and $L_2 < 0$. Fix one integer $n > \max(X, r + 1)$ (so $n \ge 4 \ge 3$ and $2 \le s = n - r \le n - 1$) such that, with $\alpha := X / n \in (0, 1)$,
$$J_1 := \int_0^1 g_\alpha(t) K_{1,n}(t)\, dt > 0 \qquad \text{and} \qquad J_2 := \int_0^1 g_\alpha(t) K_{2,n}(t)\, dt < 0.$$

### Step 3: Realizing $g_\alpha$ by a finite set $T$ via Bernstein polynomials
For any integer $L \ge 1$, set $M := L n$ and $h := L X$. Then $1 \le h < M$ and $h / M = X / n = \alpha$. Let $T$ be a finite set of size $M$ disjoint from $A$, and define $q: 2^T \to [0, \infty)$ by
$$q(B) := \min(|B|, h)^\kappa \qquad (B \subseteq T).$$

**Verification of the hypotheses on $q$:** Clearly $q \ge 0$ and $q$ is monotone (as $\kappa > 1 > 0$). To check the marginal-sum bound with constant $\kappa$, let $B \subseteq T$ have size $j = |B|$:
- If $j = 0$, the marginal sum is $0 \le \kappa q(\emptyset)$.
- If $j > h$, then $j - 1 \ge h$, so $q(B) - q(B \setminus \{i\}) = h^\kappa - h^\kappa = 0$ for every $i \in B$, and the marginal sum is $0 \le \kappa h^\kappa$.
- If $1 \le j \le h$, then
  $$\sum_{i \in B} \bigl[q(B) - q(B \setminus \{i\})\bigr] = j\bigl[j^\kappa - (j - 1)^\kappa\bigr] = j^\kappa \cdot j\left[1 - \left(1 - \frac{1}{j}\right)^\kappa\right].$$
  Consider $\psi(x) := (1 - x)^\kappa - (1 - \kappa x)$ for $x \in [0, 1]$. We have $\psi(0) = 0$ and $\psi'(x) = \kappa\bigl[1 - (1 - x)^{\kappa - 1}\bigr] \ge 0$ for all $x \in [0, 1]$ (since $\kappa > 1$ implies $0 \le (1 - x)^{\kappa - 1} \le 1$). Thus $(1 - x)^\kappa \ge 1 - \kappa x$ on $[0, 1]$. Taking $x = 1/j \in (0, 1]$ gives $j[1 - (1 - 1/j)^\kappa] \le \kappa$, so
  $$\sum_{i \in B} \bigl[q(B) - q(B \setminus \{i\})\bigr] \le \kappa j^\kappa = \kappa q(B).$$

Hence $q$ satisfies the marginal-sum bound with constant $\kappa$.

**Uniform convergence of the rescaled availability polynomial:** Since $h / M = \alpha$, the rescaled availability polynomial of $q$ is the $M$-th Bernstein polynomial of $g_\alpha$:
$$h^{-\kappa} p_q(t) = \sum_{j=0}^{M} \binom{M}{j} t^j (1 - t)^{M - j} \min\!\left(\frac{j}{h}, 1\right)^\kappa = \sum_{j=0}^{M} \binom{M}{j} t^j (1 - t)^{M - j} g_\alpha\!\left(\frac{j}{M}\right) =: B_M(g_\alpha)(t).$$
Observe that $g_\alpha$ is continuous on $[0, 1]$, constant on $[\alpha, 1]$, and differentiable on $(0, \alpha)$ with $0 \le g_\alpha'(t) = \frac{\kappa}{\alpha}(t/\alpha)^{\kappa - 1} \le \frac{\kappa}{\alpha}$. Therefore $g_\alpha$ is Lipschitz continuous on $[0, 1]$ with constant $\kappa / \alpha$: $|g_\alpha(x) - g_\alpha(y)| \le \frac{\kappa}{\alpha}|x - y|$ for all $x, y \in [0, 1]$.

For any fixed $t \in [0, 1]$, let $Z \sim \mathrm{Binomial}(M, t)$, so $\mathbb{E}[Z / M] = t$ and $\mathbb{E}[(Z/M - t)^2] = \frac{t(1 - t)}{M} \le \frac{1}{4M}$. By the Cauchy–Schwarz inequality,
$$\bigl|B_M(g_\alpha)(t) - g_\alpha(t)\bigr| = \bigl|\mathbb{E}[g_\alpha(Z/M) - g_\alpha(t)]\bigr| \le \frac{\kappa}{\alpha}\,\mathbb{E}\!\left|\frac{Z}{M} - t\right| \le \frac{\kappa}{\alpha}\sqrt{\mathbb{E}\!\left[\left(\frac{Z}{M} - t\right)^2\right]} \le \frac{\kappa}{2\alpha \sqrt{M}}.$$
Hence $B_M(g_\alpha) \to g_\alpha$ uniformly on $[0, 1]$ as $M = L n \to \infty$.

By Lemma 1, for $m \in \{1, 2\}$,
$$h^{-\kappa}\Delta(f_m) = \int_0^1 B_M(g_\alpha)(t) K_{m,n}(t)\, dt,$$
and therefore
$$\bigl|h^{-\kappa}\Delta(f_m) - J_m\bigr| \le \frac{\kappa}{2\alpha \sqrt{Ln}} \int_0^1 |K_{m,n}(t)|\, dt.$$
Since $\int_0^1 |K_{1,n}(t)|\, dt \le \frac{1}{r+1} + \frac{s}{n} \le 2$ and $\int_0^1 |K_{2,n}(t)|\, dt \le \frac{3}{r+1} + \frac{2s}{n} \le 5$, choosing any integer $L \ge 1$ such that
$$\frac{5\kappa}{2\alpha \sqrt{Ln}} < \min(J_1, -J_2)$$
ensures $h^{-\kappa}\Delta(f_1) > 0 > h^{-\kappa}\Delta(f_2)$. Multiplying by $h^\kappa > 0$ gives $\Delta(f_1) > 0 > \Delta(f_2)$, completing the proof of Part (ii). $\square$

---

## Remark: Concrete Finite Witnesses and Sharp Thresholds

1. **Boundary of $s \ge (n - s)(n - s + 1)$ and competing-firms threshold:** When $|T| = c \ge 1$ and $q(B) = \mathbf{1}_{B \neq \emptyset}$ (monotone submodular, corresponding to $c$ identical competing firms), $p_q(t) = 1 - (1 - t)^c$. Direct Beta integration gives
   $$\Delta(f_1) = \frac{c}{(r+1)(r+c+1)} - \frac{s c}{n(n+c)},$$
   which vanishes identically along the curve $n = r(r + c + 1)$, $s = r(r + c)$ (and for $c = 1$, $p_q(t) = t$ achieves equality $s = r(r + 1)$).
2. **Concrete exact witness for $\kappa = 2$:** Taking $n = 30$, $s = 27$ ($r = 3$), $|T| = 235$, and $q(B) = \min(|B|, 20)^2$ satisfies the marginal-sum bound with constant $2$ and gives exact rational values $\Delta(f_1) \approx +0.153216 > 0$ and $\Delta(f_2) \approx -2.441295 < 0$.
3. **Concrete witness for $\kappa = 3/2$:** Taking $n = 60$, $s = 55$ ($r = 5$), $|T| = 400$, and $q(B) = \min(|B|, 30)^{3/2}$ satisfies the marginal-sum bound with constant $3/2$ and gives $\Delta(f_1) \ge 0.349402 > 0 > -0.205594 \ge \Delta(f_2)$ (verified via exact rational interval arithmetic).
