# Evaluation of the main term

These results concern the explicit sequence $L_n$; their proofs do not use the
subgroup count. The main theorem $s_n = L_n(1 + O(2^{-cn}))$ then transfers
them to $s_n$. References are to Sections 3 and 11 of the
[paper](../../paper/main.tex).

## Galois numbers (ANA-GAUSS)

The Gaussian binomial coefficient
$\binom{k}{j}_2 = \prod_{i=0}^{j-1} (2^{k-i}-1)/(2^{j-i}-1)$ counts the
$j$-dimensional subspaces of $\mathbb F_2^k$, and
$G_k = \sum_j \binom{k}{j}_2$ counts all subspaces. With
$\varphi = \prod_{i \ge 1}(1-2^{-i})$,

$$2^{j(k-j)} \le \binom{k}{j}_2 \le \varphi^{-1} 2^{j(k-j)}.$$

Hence $G_k \asymp 2^{\lfloor k^2/4 \rfloor}$ and $G_{k-1}/G_k = O(2^{-k/2})$.
These bounds are used throughout the counting argument. Lemma 11.1 gives the
precise asymptotic

$$G_k = \kappa_{k \bmod 2}\, 2^{\lfloor k^2/4 \rfloor}\bigl(1 + O(k\,2^{-k/2})\bigr),
\qquad \kappa_0 = \varphi^{-1}\sum_{j\in\mathbb Z} 2^{-j^2},\quad
\kappa_1 = \varphi^{-1}\sum_{j\in\mathbb Z} 2^{-j(j-1)}.$$

## The coefficients $c_k$ (ANA-COEF)

With $P(x) = x/2 + x^2/6 + x^4/384$ and $\sum_k c_k x^k = e^{P(x)}$,

$$k\,c_k = \tfrac12 c_{k-1} + \tfrac13 c_{k-2} + \tfrac1{96} c_{k-4}
\qquad (c_j = 0 \text{ for } j < 0),$$

and explicitly $c_k = \sum_{a+2b+4d=k} 1/(2^a a!\,6^b b!\,384^d d!)$. All
$c_k$ are positive and $c_{k-1} \le 2k\,c_k$, so $c_{k-h} \le (2k)^h c_k$.
These crude ratio bounds are what the counting argument uses; it never needs
the saddle-point asymptotics, except for the comparison
$\widetilde c_m/c_m = O(2^{-m/32})$ in the proof of Theorem 1.2. That
comparison uses only the saddle-point bound of Theorem 11.2 for $c_m$ itself.

## Saddle point (ANA-SADDLE)

For $m \ge 1$ let $\rho > 0$ solve $m = \rho/2 + \rho^2/3 + \rho^4/96$, and put
$\sigma^2 = \rho/2 + 2\rho^2/3 + \rho^4/24$. Theorem 11.2 states

$$L_n = n!\,G_m\,\frac{e^{P(\rho)}}{\rho^m\sqrt{2\pi\sigma^2}}
\bigl(1 + O(1/m)\bigr) \times
\begin{cases} 1, & n = 2m,\\ 1 + \rho/6, & n = 2m+1,\end{cases}$$

and $c_{m-1}/c_m = \rho(1 + O(1/m))$. The proof is a direct estimate of
Cauchy's integral on the circle of radius $\rho$, uniform in the parity.

## Elementary formula (ANA-EXPLICIT, THM-EXPLICIT)

Put $M(n) = 2^{n^2/16}\,(n^7/(48e^7))^{n/8}\exp(2\sqrt{n/3} + (48n)^{1/4}/2)$
and let $j$ be the residue of $n$ modulo 4. With the constants

$$C_0 = \frac{\kappa_0}{e^{4/3}\sqrt2},\quad
C_1 = \frac{48^{3/8}\kappa_0}{6e^{4/3}2^{7/16}},\quad
C_2 = \frac{\kappa_1}{e^{4/3}2^{3/4}},\quad
C_3 = \frac{48^{3/8}\kappa_1}{6e^{4/3}2^{11/16}},$$

Theorem 11.3 and Corollary 11.4 give

$$s_n = C_j\,M(n)\Bigl(1 - \frac{4}{(48n)^{1/4}} + O(n^{-1/2})\Bigr)\quad(n \text{ even}),$$
$$s_n = C_j\,n^{3/8}2^{-n/8}M(n)\Bigl(1 + \frac{2}{(48n)^{1/4}} + O(n^{-1/2})\Bigr)\quad(n \text{ odd}).$$

The three approximations have different errors: $s_n/L_n = 1 + O(2^{-cn})$,
the saddle-point formula has relative error $O(1/n)$, and the elementary
formula has relative error of order $n^{-1/4}$, reduced to $O(n^{-1/2})$ by
the correction term.

The program `computations/python/critical_coefficients.py` evaluates $c_k$,
$G_k$ and $L_n$ exactly. Its output is the main term, not a subgroup count.
