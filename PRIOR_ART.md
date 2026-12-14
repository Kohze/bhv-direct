# Priority and a related Fourier argument

The [2011 paper by Bugeaud, Haynes and Velani](https://arxiv.org/pdf/0909.3923#page=12) explicitly predicts full Hausdorff dimension for strict inequality at each fixed prime. Its Corollary 1 concerns a mixed approximation threshold. A dimension formula for that threshold alone does not impose a strict comparison with the ordinary exponent at the same points.

A targeted search on 14 December 2026 for the authors, mixed exact order, strict comparison and restricted-denominator formulations did not identify an earlier explicit proof of that prediction. Search coverage is incomplete. In particular, results formulated in terms of measures and digit restrictions can imply statements about the exponents without naming the prediction. **No claim of priority is made.**

## An indirect route through existing literature

[Han Yu, *Rational points near self-similar sets*, Theorem 1.5](https://arxiv.org/pdf/2101.05910#page=6) gives a convergence result for measures with Fourier $\ell^1$ dimension greater than $1/2$. [Sam Chow and Han Yu, *Simultaneous and multiplicative Diophantine approximation on missing-digit fractals*, Theorem 1.12](https://arxiv.org/pdf/2412.12070#page=5) gives a related criterion in dimension one. Neither criterion is used by the direct Lean proof.

The following deduction is offered for independent scrutiny. It is separate from the machine-checked proof. The cited authors should be credited for the convergence criteria. The application below is our analysis of how those criteria interact with sparse digit restrictions.

Fix a prime $p$ and $0<\delta<1$. Set $n_j=2^{2^j}$ for $j\ge1$. In base $p$, prescribe zero digits at positions $n_j+1$ through $\lfloor(1+\delta)n_j\rfloor$ inclusive. Leave each other digit independent and uniform. Denote the resulting law on the unit interval by $\mu$. If $f(m)$ counts free positions up to $m$, then

$$\liminf_{m\to\infty} f(m)/m=d=1/(1+\delta)>1/2.$$

Indeed the minimum proportions occur at ends of prescribed blocks, and the total size of earlier blocks is $o(n_j)$. For $q=p^{n_j}$ one has $\|qx\|\le p^{1-\delta n_j}$ on the support. Since $|q|_p=q^{-1}$, every exponent below $1+\delta$ is attained infinitely often in the mixed inequality.

### Checking the Fourier hypothesis

Let $\mu_m$ be the law truncated after $m$ places and write
$S_m=\sum_{r=0}^{p^m-1}|\widehat\mu_m(r)|$. Appending $\ell$ fixed zeros multiplies $S_m$ by $p^\ell$ by periodicity. Appending $\ell$ free digits instead gives, with $L=p^\ell$, a new uniform increment $u/(p^mL)$ for $0\le u<L$. For frequencies $r+p^m k$, $0\le k<L$, the extra absolute multiplier is

$$
\left|\frac{1}{L}\sum_{u=0}^{L-1}\exp\left(-2\pi i u(k+r/p^m)/L\right)\right|.
$$

The geometric sum bounds this by the smaller of one and $1/(2\,\mathrm{dist}(k+r/p^m,L\mathbb Z))$, taking the bound one at a zero distance. The sum over $k$ is $O(\log(2L))$ uniformly in $r$, by grouping distances into successive unit intervals. Thus each free block costs at most $O_p(m+1)$ for the first $m$ places. There are $O(\log\log(m+3))$ blocks. Consequently

$$S_m\le p^{m-f(m)+o(m)}.$$

The unused independent tail multiplies Fourier coefficients by factors of modulus at most one. For $p^{m-1}\le R<p^m$, absolute coefficients up to frequency $R$ in both signs therefore sum to at most $2S_m$. This gives Fourier $\ell^1$ dimension at least $d$ in the convention of [Yu, Definition 1.2](https://arxiv.org/pdf/2101.05910#page=5).

### Consequence if the application is accepted

Apply the convergence criterion to $q^{-1-1/k}$ for every positive integer $k$. It gives $\tau\le1$ almost everywhere for $\mu$, and Dirichlet approximation gives the reverse inequality. Each admissible cylinder has mass $p^{-f(m)}$ at level $m$. Endpoints are null since $f(m)\to\infty$. An interval of length at most $p^{-m}$ meets at most two such cylinders apart from endpoints. For any $s<d$ this implies a mass bound by a constant times length to the power $s$, by choosing $m$ with $p^{-m-1}<|I|\le p^{-m}$. Hence the argument suggests the stronger estimate

$$
\dim_H\{x:\tau(x)=1,\ \tau_p(x)\ge1+\delta\}\ge\frac{1}{1+\delta}.
$$

This stronger estimate has not been formalized in this package. It concerns a fixed prime. It does not impose bounded partial quotients. The possibility of such an indirect deduction is a concrete reason to separate proof verification from novelty.
