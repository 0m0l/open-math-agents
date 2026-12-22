import OMAReductions.R_oeis_a395056_R2

-- Reduction oeis-a395056.R2.H2.R1 of step oeis-a395056.R2.H2
-- Credit: @Valdemar1703
/-!
# A finite circle method for the prime-prefix omission problem

For odd N > 4·10^18, two estimates on individual prime exponential sums
imply there are three distinct primes summing to N, each strictly below N/2.
This reduces the capped alternative in @minimumnz's #139854, following
@Mapika's #60669. The ordinary ternary Goldbach theorem gives no such cap.

Everything from the two estimates to the conclusion is formal here.
We use just the N-th roots of unity. A rotated copy of the window contributes
the same cubic coefficient up to a phase. The peaks at 1 and -1 each
contribute the full positive coefficient. A telescoping Euler product
bounds the combined cost of all other phases by one such coefficient.
The proof also controls all discarded tails and removes repeated primes.

The following paper argument for H1 and H2 is supplied for review and for
future formalization. It uses Dirichlet GRH. Neither GRH nor this analytic
argument is imported by the Lean proof. With the published finite binary
Goldbach check of Oliveira e Silva, Herzog and Pardi through 4·10^18
(https://sweet.ua.pt/tos/bib/4.12.html), it also gives a paper route to
the entire omission conjecture via #139854. I did not repeat that computation.

I use the statement that every nontrivial zero of a primitive Dirichlet \(L\)-function, including \(\zeta\), has real part \(1/2\). This is theorem 5 on [Andrew Sutherland's verification page](https://math.mit.edu/~drew/grh/), with a separate [verification by Michael Rubinstein](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/) for the Alpöge–Claude proof. A [shorter Lean version](https://github.com/lsernau/grh-lean) is also public. Readers who do not accept this recent result can read the entire argument as conditional on Dirichlet GRH. No other GRH is used.

## 1. The uniform exponential sum estimate

Fix \(N\ge X=4\cdot10^{18}\).

Use \(e(t)=\exp(2\pi i t)\), \(L=\log N\), \(K=L/4+12\), natural logarithms, and
\[
w(t)=(1-(6t-2)^2)^2\quad(1/6\le t\le1/2),\qquad w=0\text{ elsewhere}.
\]
Define \(F(\delta)=\int w(t)e(\delta t)\,dt\) and
\(S(\alpha)=\sum_{n\ge1}\Lambda(n)w(n/N)e(n\alpha)\), where \(\Lambda\) is the von Mangoldt function.
For reduced \(a/q\) with \(1\le q\le\sqrt N\) and \(q|\delta|\le\sqrt N\), put \(B=5+|\delta|\). We will show
\[
\left| S(a/q+\delta/N)-\frac{\mu(q)}{\varphi(q)}NF(\delta)\right|
     \le K\sqrt{qBN}. \tag{1}
\]

### Zero density with a Poisson kernel

For a primitive character of conductor \(f\mid q\), write its nontrivial zeros with multiplicity as \(1/2+i\gamma\). For \(R\ge1\) and real \(u\),
\[
\sum_\gamma \frac{R}{R^2+(u-\gamma)^2}
 \le \tfrac12\log(f(R+|u|+3))+9. \tag{2}
\]
Indeed write \(s=1/2+R+iu\), let \(a_\chi\) be 0 or 1 according to parity, and \(b=1\) for the zeta function and 0 otherwise. The classical completed entire function of order one is
\[
\Xi(s)=[s(s-1)]^b(f/\pi)^{(s+a_\chi)/2}
          \Gamma((s+a_\chi)/2)L(s,\chi).
\]
The sum on the left is \(\Re\Xi'/\Xi(s)\) by Hadamard factorization. The real constant in this identity vanishes by evaluating on the critical line away from zeros, where the real part vanishes by the functional equation and each zero term has zero real part. The Euler product gives \(|L'/L|\le\sum_{n\ge1}\log(n)n^{-3/2}<5\) by integrating the unimodal summand and adding its maximum. The two pole corrections cost at most \(2+2/3\). For \(\Re z>0\), \(|\psi(z)-\log z|\le1/\Re z\) for the digamma function, by comparing the sum of \((k+z)^{-1}\) with its integral on consecutive unit intervals, bounding the error by \(\int_0^\infty|t+z|^{-2}dt\). Here \(\Re z\ge3/4\) and \(|z|\le R+|u|+3\), giving (2).

### Sampling the Mellin transform at the zeros

Put \(x=-2\pi\delta/3\) and
\[
W(u)=\int w(t)e(\delta t)t^{-1/2+iu}\,dt
    =\int h(v)e^{iuv}\,dv,\qquad
h(v)=e^{v/2}w(e^v)e(\delta e^v).
\]
The support in \(v\) has length \(\ell=\log3\). If \(H\) is the Fourier transform in this convention of an \(L^2\) function supported on that interval, then
\[
 |H(\gamma)|^2\le\frac{\ell+2}{2\pi}
        \int\frac{|H(u)|^2}{1+(u-\gamma)^2}\,du. \tag{3}
\]
To see this multiply the original function by \(g(v)=\exp(-\operatorname{dist}(v,\text{interval}))\), which leaves it unchanged. Apply Cauchy–Schwarz to the convolution formula for \(H(\gamma)\). By Plancherel, \((2\pi)^{-1}\int(1+y^2)|\widehat g(y)|^2dy=\int(g^2+|g'|^2)=\ell+2\).

Set \(E_j=(2\pi)^{-1}\int (u-x)^{2j}|W(u)|^2du\). With \(z=2\pi\delta\), direct polynomial integration gives
\[
 E_0=\frac{128}{945}<.136,\qquad
 E_1=\frac{544}{315}+\frac{32z^2}{93555}\le .07 B^2,\qquad
 E_2=\frac{37592}{315}+\frac{944z^2}{18711}+\frac{8z^4}{3648645}
 \le .20 B^4 .
\]
For detail, these are the squared norms of \((d/dv+ix)^j h\). With \(r=t-1/3\), \(A=w/2+tw'\), \(C=A/2+tA'\), the integrands in \(dt\) are respectively \(w^2,\ A^2+z^2r^2w^2,\ (C-z^2r^2w)^2+z^2(2rA+tw)^2\). Both \(w\) and \(w'\) vanish at the endpoints. The inequalities follow coefficientwise using \(\pi<22/7\).

Since \(q(B+|x|+4)<13\sqrt N\), the right of (2) at \(R=B,u=x\) is at most \(K\). At \(R=1\) it is at most \(K+(u-x)^2/(2B^2)\), using \(\log(1+y)\le(1+y^2)/2\) for \(y\ge0\). Sum (3) for the two functions \(W(u)\) and \((u-x)W(u)/B\), both with the required support by differentiation, and use (2). This gives
\[
\sum_\gamma \left(1+\frac{(\gamma-x)^2}{B^2}\right)|W(\gamma)|^2
 \le 3.1\{(.136+.07)K+(.07+.20)/2\}<.67K .
\]
The sum of the reciprocal weights is at most \(BK\) by (2). Thus
\[
\sum_\gamma|W(\gamma)| < .82 K\sqrt B. \tag{4}
\]

### The explicit formula

For the same primitive character, put \(G(s)=\int w(t)e(\delta t)t^{s-1}dt\). The smoothed explicit formula is
\[
\sum_n\Lambda(n)\chi(n)w(n/N)e(\delta n/N)
 = bNF(\delta)-\sum_\gamma N^{1/2+i\gamma}W(\gamma)
 -\sum_{k\ge0} N^{-a_\chi-2k}G(-a_\chi-2k),
\]
omitting \(k=0\) for zeta. The last sum in absolute value is at most \(\log(3)/(1-36/N^2)<2\).

Here is a derivation to specify all endpoint conventions. Integrate \(-L'/L(s,\chi)G(s)N^s\) on \(\Re s=2\) with measure \(ds/(2\pi i)\). The Dirichlet series gives the left side by Mellin inversion. In the logarithmic derivative of the above Hadamard product the zero terms in \(-L'/L\) are \(-(1/(s-\rho)+1/\rho)\), the pole terms \(b(1/s+1/(s-1))\), and the gamma contribution \(\psi((s+a_\chi)/2)/2\) plus constants. The digamma expansion contributes poles \(-1/(s+a_\chi+2k)\) with constant compensators. Each constant integrates to zero since \(w(1/N)=0\), and \(1/(s-c)\) contributes \(N^cG(c)\) by writing it as \(\int_1^\infty y^{c-s}dy/y\) and applying Mellin inversion. The \(1/s\) terms cancel for zeta. For absolute interchange of the compensated sums, \(G(2+it)=O_\delta((1+|t|)^{-3})\) by piecewise integration by parts. The zero terms in absolute sum are \(O_f((1+|t|)\log^2(3+|t|))\) by (2) with \(R=1\), summing \(|s|/(|\rho||s-\rho|)\) first for \(|\gamma|\le2|s|\), then on the tail. The compensated digamma terms have absolute sum \(O(1+|t|)\) by the elementary series. This proves the formula. For background see [Helfgott's work on major arcs](https://arxiv.org/abs/1305.2897).

Expand \(e(an/q)\) on units in Dirichlet characters. The principal coefficient is \(\mu(q)/\varphi(q)\), and orthogonality bounds the sum of absolute coefficients by \(\sqrt{\varphi(q)}\). Replacing a character by its primitive ancestor costs at most \(\omega(q)L\), and the sum over nonunits costs the same, since only prime powers contribute. Consequently (4) gives an error bounded by
\[
 .82 K\sqrt{qBN}+\sqrt q(2+2L^2/\log2)\le K\sqrt{qBN}.
\]
The inequality holds at \(X\) and the ratios of the lower order terms decrease. This proves (1).

## 2. The two individual prime estimates

Let \(L=\log N\), \(K=L/4+12\), \(e(t)=\exp(2\pi it)\) and
\[
 b_j=(1-(6j/N-2)^2)_+^2,\qquad
 B(z)=N^{-1}\sum_{0\le j<N} b_j z^j,\qquad
 P(z)=N^{-1}\sum_{p<N,\ p\ {\rm prime}}(\log p)b_p z^p .
\]
Throughout \(z\) lies on the unit circle. Use all primitive roots \(\xi\) of squarefree orders \(q\le 6L^2\), including order 1. Their arcs are \(N|z-\xi|\le 14L\). The claims we need only have to hold at \(N\)-th roots \(z\).

1. On each arc,
\[
  \left|P(z)-\frac{\mu(q)}{\varphi(q)} B(z/\xi)\right|
       \le 0.0008/L .
\]
2. Outside all arcs, \(|P(z)|\le 0.067/L\).

Here are details connecting the analytic proof to these two claims. Put \(X=4\cdot10^{18}\), \(U=L/\log X\ge1\). Thus \(42U<L<43U\), \(K<22.75U\). Every error below of the form \(U^a N^{-d}\) with \(a\le 42d\) decreases from \(U=1\). This follows by logarithmic differentiation. Removing the higher prime powers from (1), then dividing by \(N\), costs at most
\[
 \frac L N(\sqrt N+L N^{1/3}/\log 2)\ <\ 3\cdot10^{-8}/U .
\]

On an arc write \(z=\xi e(\delta/N)\), \(|\delta|\le N/2\). The chord inequality gives \(4|\delta|\le N|z-\xi|\le 2\pi|\delta|\). Hence \(|\delta|\le 3.5L\), \(q\le6L^2\), \(q|\delta|\le21L^3<\sqrt N\) and \(q<\sqrt N\). The error bound in (1), multiplied by \(L/N\), is at most
\[
 LK\sqrt{6L^2(5+3.5L)/N}<0.0007.
\]
Use the Riemann sum \(B(e(\delta/N))\) for \(F(\delta)\). Its error is at most \((2+2\pi|\delta|)/N\) by integrating the absolute derivative of the integrand, since the total variation of \(w\) is 2. Thus the first assertion follows.

Off the arcs, for \(z=e(\alpha)\) use Dirichlet approximation
\(\alpha=a/q+\delta/N,\ q\le\lfloor\sqrt N\rfloor,\ q|\delta|\le\sqrt N\).
Take the shortest circular gap among the first \(\lfloor\sqrt N\rfloor+1\)
multiples starting at zero, then reduce the fraction. If q is not squarefree
the main term vanishes. Otherwise use the following bounds.
\[
 |F(\delta)|\le \min(8/45,|\delta|^{-2}),\qquad
 \varphi(q)\ge (6^{1/5}/3)q^{4/5}.
\]
The first follows from two integrations by parts, using
\(\int w=8/45\) and \(\int |w''|=64/\sqrt3<4\pi^2\).
For the second use \(1-1/p\ge p^{-1/5}\) for \(p\ge5\), treating 2 and
3 separately. The error in (1) times \(L/N\) is bounded by \(LK\sqrt6 N^{-1/4}<0.054\). If the approximating denominator \(q>6L^2\), the main term times \(L/N\) is bounded by
\[
 \frac{(8/45)\cdot 3L}{6^{1/5}(6L^2)^{4/5}}<0.011 .
\]
Otherwise \(2\pi|\delta|>14L\), so use \(|F(\delta)|\le|\delta|^{-2}\) to get the same bound. These estimates and the higher-power correction prove the second assertion.
-/

namespace OMA.R_oeis_a395056_R2_H2_R1

noncomputable section
open Finset Polynomial
open scoped Classical

def H1 : Prop :=
  let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
  let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
    (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
  let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
  let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
  let weighted (n j : ℕ) : ℝ := if j.Prime then Real.log j * window n j else 0
  let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
  let arc (n : ℕ) (ξ : ℂ) := (grid n).filter (fun z => n * ‖z - ξ‖ ≤ 14 * Real.log n)
  let coeff (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℤ) / (q.totient : ℝ)
  let model (n q : ℕ) (ξ z : ℂ) := (coeff q : ℂ) * spectrum n (window n) (z / ξ)
  ∀ n : ℕ, 4000000000000000000 < n → Odd n →
    ∀ q ∈ orders n, ∀ ξ ∈ primitiveRoots q ℂ, ∀ z ∈ arc n ξ,
      ‖spectrum n (weighted n) z - model n q ξ z‖ * Real.log n ≤ 0.0008

def H2 : Prop :=
  let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
  let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
    (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
  let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
  let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
  let weighted (n j : ℕ) : ℝ := if j.Prime then Real.log j * window n j else 0
  let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
  let arc (n : ℕ) (ξ : ℂ) := (grid n).filter (fun z => n * ‖z - ξ‖ ≤ 14 * Real.log n)
  ∀ n : ℕ, 4000000000000000000 < n → Odd n →
    ∀ z ∈ grid n, (∀ q ∈ orders n, ∀ ξ ∈ primitiveRoots q ℂ, z ∉ arc n ξ) →
      ‖spectrum n (weighted n) z‖ * Real.log n ≤ 0.067

variable {n : ℕ}

private theorem grid_eq :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    ∀ (_hn : 0 < n) {z : ℂ},
    z ∈ grid n ↔ z^n = 1 := by
  intro grid hn z
  exact mem_nthRootsFinset hn _

private theorem unit_pow {z : ℂ} (hn : 0 < n) (hz : z^n = 1) : ‖z‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg z) (by norm_num : (0:ℝ) ≤ 1) hn.ne' |>.mp
  rw [← norm_pow, hz, norm_one, one_pow]

private theorem ortho :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    ∀ (_hn : 0 < n) (k : ℕ),
    ∑ z ∈ grid n, z^k = if n ∣ k then (n:ℂ) else 0 := by
  intro grid hn k
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  generalize Complex.exp _ = ζ at hζ
  split_ifs with h
  · obtain ⟨d,rfl⟩ := h
    have hc : (grid n).card = n := hζ.card_nthRootsFinset
    rw [sum_congr rfl (g:=fun _ => (1:ℂ)) (fun z hz => by rw [pow_mul,(grid_eq hn).mp hz,one_pow])]
    simp [hc]
  · have ne := hζ.ne_zero hn.ne'
    have hsum : ζ^k * (∑ z ∈ grid n, z^k) = ∑ z ∈ grid n, z^k := by
      rw [mul_sum]
      apply sum_nbij' (ζ * ·) (· / ζ)
      · intro z hz
        rw [grid_eq hn, mul_pow,hζ.pow_eq_one,(grid_eq hn).mp hz,one_mul]
      · intro z hz
        rw [grid_eq hn, div_pow,hζ.pow_eq_one,(grid_eq hn).mp hz,div_one]
      · exact fun z _ => mul_div_cancel_left₀ z ne
      · exact fun z _ => mul_div_cancel₀ z ne
      · exact fun z _ => (mul_pow ζ z k).symm
    exact (mul_left_eq_self₀.mp hsum).resolve_left (mt (hζ.pow_eq_one_iff_dvd k).mp h)

private theorem spectrum_scaled :
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    ∀ (_hn : 0 < n) (f : ℕ → ℝ) (ξ z : ℂ),
    spectrum n f (z/ξ) * n = ∑ i ∈ range n, ((f i:ℂ)/ξ^i) * z^i := by
  intro spectrum hn f ξ z
  unfold spectrum
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact sum_congr rfl fun i _ => by rw [div_pow]; ring

private theorem grid_cross :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    ∀ (_hn : 0 < n) {i j : ℕ} (_hi : i < n) (_hj : j < n),
    ∑ z ∈ grid n, z^i * (starRingEnd ℂ) (z^j) = if i = j then (n : ℂ) else 0 := by
  intro grid hn i j hi hj
  have E : n ∣ (i + (n-j)) ↔ i = j := by
    constructor
    · rintro ⟨d,h⟩
      rcases d with _|_|d
      · simp at h;omega
      · simp at h;omega
      · rw [Nat.mul_succ,Nat.mul_succ] at h;omega
    · rintro rfl
      rw [Nat.add_sub_of_le hj.le]
  simp only [← E]
  rw [← ortho hn]
  apply sum_congr rfl
  intro z hz
  have h := (grid_eq hn).mp hz
  have nz : z ≠ 0 := by intro e;rw [e,zero_pow hn.ne'] at h;exact zero_ne_one h
  rw [map_pow,← Complex.inv_eq_conj (unit_pow hn h),pow_add,pow_sub₀ _ nz hj.le,h,inv_pow,one_mul]

theorem parseval :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    ∀ (_hn : 0 < n) (f : ℕ → ℝ) (ξ : ℂ) (_hξ : ‖ξ‖ = 1),
    (∑ z ∈ grid n, ‖spectrum n f (z/ξ)‖^2) * n = ∑ i ∈ range n, f i ^ 2 := by
  intro grid spectrum hn f ξ hξ
  let g (i : ℕ) := (f i:ℂ)/ξ^i
  have h : (∑ z ∈ grid n, (‖spectrum n f (z/ξ)‖:ℂ)^2) * n^2 =
      (∑ i ∈ range n, (f i:ℂ)^2) * (n:ℂ) := by
    have sc (z : ℂ) : (‖spectrum n f (z/ξ)‖:ℂ)^2 * n^2 =
        ∑ i ∈ range n, ∑ j ∈ range n, (g i * (starRingEnd ℂ) (g j)) *
            (z^i * (starRingEnd ℂ) (z^j)) := by
      rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
      rw [show ∀ x : ℂ, x * (starRingEnd ℂ) x * (n:ℂ)^2 =
          x*n * (starRingEnd ℂ) (x*n) from fun x => by rw [map_mul,map_natCast];ring]
      rw [spectrum_scaled hn, map_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [map_mul];unfold g;ring
    rw [sum_mul]
    simp_rw [sc]
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    have ei (j : ℕ) (hj : j ∈ range n) :
        (∑ z ∈ grid n, (g i * (starRingEnd ℂ) (g j)) * (z^i * (starRingEnd ℂ) (z^j))) =
          if i = j then (f i:ℂ)^2 * (n:ℂ) else 0 := by
      rw [← mul_sum,grid_cross hn (mem_range.mp hi) (mem_range.mp hj)]
      split_ifs with e
      · subst j
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
        simp [g,norm_pow,hξ,Complex.norm_real,Real.norm_eq_abs]
      · rw [mul_zero]
    rw [sum_congr rfl ei]
    simp [hi]
  apply Complex.ofReal_injective
  push_cast
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n:ℂ) ≠ 0)
  rw [mul_assoc, ← sq,h]

private theorem eq_of_dvd_low {s : ℕ} (d : n ∣ s) (a : 0 < s) (b : s < 2*n) :
    s = n := by
  obtain ⟨k,rfl⟩ := d
  rcases k with _|_|k
  · simp at a
  · simp
  · rw [Nat.mul_succ,Nat.mul_succ] at b;omega

/-- On this window only one multiple of n contributes. The same coefficient
is recovered even after rotating the sampling grid. -/
theorem cubic :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    let triples (n : ℕ) :=
      ((range n) ×ˢ (range n) ×ˢ (range n)).filter
        (fun p => p.1 + p.2.1 + p.2.2 = n)
    let prod3 (f : ℕ → ℝ) (p : ℕ × ℕ × ℕ) : ℝ := f p.1 * f p.2.1 * f p.2.2
    let corr (n : ℕ) (f : ℕ → ℝ) : ℝ := (∑ p ∈ triples n, prod3 f p) / (n:ℝ)^2
    ∀ (_hn : 0 < n) (f : ℕ → ℝ) (_support : ∀ i, f i ≠ 0 → 0 < i ∧ 2*i < n) (ξ : ℂ),
    ∑ z ∈ grid n, (spectrum n f (z/ξ))^3 = (corr n f : ℂ) / ξ^n := by
  intro grid spectrum triples prod3 corr hn f support ξ
  let g (i : ℕ) := (f i:ℂ)/ξ^i
  have E (z : ℂ) : (spectrum n f (z/ξ))^3 * n^3 =
      ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, g i*g j*g k * z^(i+j+k) := by
    rw [← mul_pow, spectrum_scaled hn]
    rw [pow_succ,sq, sum_mul, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by
      rw [mul_sum,sum_mul]
      exact sum_congr rfl fun k _ => by rw [pow_add,pow_add];unfold g;ring
  have A (i j k : ℕ) :
      ∑ z ∈ grid n, g i*g j*g k * z^(i+j+k) =
        if i+j+k = n then ((f i:ℂ)*f j*f k)*n/ξ^n else 0 := by
    rw [← mul_sum,ortho hn]
    by_cases h : i+j+k=n
    · rw [h, if_pos (dvd_refl _),if_pos rfl]
      unfold g
      rw [div_mul_div_comm,div_mul_div_comm,← pow_add,← pow_add,h]
      ring
    rw [if_neg h]
    by_cases d : n ∣ i+j+k
    · by_cases fi : f i = 0
      · simp [g,fi]
      by_cases fj : f j = 0
      · simp [g,fj]
      by_cases fk : f k = 0
      · simp [g,fk]
      obtain ⟨ip,il⟩ := support i fi
      obtain ⟨jp,jl⟩ := support j fj
      obtain ⟨kp,kl⟩ := support k fk
      exact (h (eq_of_dvd_low d (by omega) (by omega))).elim
    rw [if_neg d,mul_zero]
  have C : (∑ z ∈ grid n, spectrum n f (z/ξ)^3) * n^3 =
      (∑ p ∈ triples n, (prod3 f p : ℂ)) * n / ξ^n := by
    rw [sum_mul]
    simp_rw [E]
    unfold triples
    rw [sum_comm,sum_filter,sum_product,sum_mul,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm,sum_product,sum_mul,sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm,sum_mul,sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [A]
    simp [prod3,ite_mul,ite_div]
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply mul_right_cancel₀ (pow_ne_zero 3 nz)
  rw [C]
  unfold corr
  push_cast
  field_simp

private theorem log_high (hn : 4000000000000000000 < n) :
    42 < Real.log n := by
  have E : Real.exp 42 = Real.exp 1 ^ 42 := by simp [← Real.exp_nat_mul]
  have hx : (4000000000000000000:ℝ) < n := by exact_mod_cast hn
  rw [Real.lt_log_iff_exp_lt (by linarith),E]
  apply lt_trans _ hx
  have h : Real.exp 1 ≤ 2.719 := by linarith [Real.exp_one_lt_d9]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le h 42).trans_lt (by norm_num)

private theorem log_low (hn : 4000000000000000000 < n) :
    4000 * (Real.log n)^5 < n := by
  have h := log_high hn
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he := Real.pow_div_factorial_le_exp _ (by linarith : 0 ≤ Real.log n) 20
  rw [Real.exp_log hp] at he
  refine lt_of_lt_of_le ?_ he
  rw [lt_div_iff₀ (by positivity),show (20:ℕ).factorial = 2432902008176640000 by decide,
    show (20:ℕ) = 5+15 by rfl, pow_add]
  rw [mul_comm 4000, mul_assoc]
  apply mul_lt_mul_of_pos_left _ (pow_pos (by linarith) 5)
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h.le 15)

private theorem win_pos :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    ∀ (n i : ℕ),
    0 ≤ window n i := by
  intro bump window n i
  exact sq_nonneg _

private theorem win_le :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    ∀ (n i : ℕ),
    window n i ≤ 1 := by
  intro bump window n i
  unfold window bump
  exact pow_le_one₀ (le_max_left _ _) (max_le (by norm_num)
    (sub_le_self _ (sq_nonneg _)))

private theorem win_supp :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    ∀ (_hn : 0 < n) (i : ℕ) (_nz : window n i ≠ 0),
    0 < i ∧ 2*i < n := by
  intro bump window hn i nz
  have h : 0 < 1 - (6 * (i:ℝ) / n - 2)^2 := by
    by_contra! h
    apply nz
    simp [window,bump,max_eq_left h]
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have u : 6 * (i:ℝ) / n < 3 := by nlinarith
  rw [div_lt_iff₀ np] at u
  constructor
  · by_contra! hi
    simp [Nat.eq_zero_of_le_zero hi] at h
  · exact_mod_cast (show 2*(i:ℝ) < n by linarith)

private theorem wt_pos :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let weighted (n j : ℕ) : ℝ := if j.Prime then Real.log j * window n j else 0
    ∀ (n i : ℕ),
    0 ≤ weighted n i := by
  intro bump window weighted n i
  unfold weighted
  split_ifs with h
  · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h.one_le)) (win_pos n i)
  · exact le_rfl

private theorem wt_le :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let weighted (n j : ℕ) : ℝ := if j.Prime then Real.log j * window n j else 0
    ∀ (_hn : 0 < n) {i : ℕ} (_hi : i < n),
    weighted n i ≤ Real.log n := by
  intro bump window weighted hn i hi
  unfold weighted
  split_ifs with h
  · apply (mul_le_of_le_one_right (Real.log_nonneg (by exact_mod_cast h.one_le))
      (win_le n i)).trans
    exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hi.le)
  · exact Real.log_nonneg (by exact_mod_cast hn)

private theorem wt_supp :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let weighted (n j : ℕ) : ℝ := if j.Prime then Real.log j * window n j else 0
    ∀ (_hn : 0 < n) (i : ℕ) (_nz : weighted n i ≠ 0),
    0 < i ∧ 2*i < n := by
  intro bump window weighted hn i nz
  exact win_supp hn i fun h => nz (by change window n i = 0 at h; simp [weighted,h])

private theorem wt_prime :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let weighted (n j : ℕ) : ℝ := if j.Prime then Real.log j * window n j else 0
    ∀ {i : ℕ} (_nz : weighted n i ≠ 0),
    i.Prime := by
  intro bump window weighted i nz
  by_contra h
  exact nz (by simp [weighted,h])

/-- If the weighted normalized count exceeds one thousandth, the diagonal
triples cannot account for all of it. -/
theorem extract_triple :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let weighted (n j : ℕ) : ℝ := if j.Prime then Real.log j * window n j else 0
    let triples (n : ℕ) :=
      ((range n) ×ˢ (range n) ×ˢ (range n)).filter
        (fun p => p.1 + p.2.1 + p.2.2 = n)
    let prod3 (f : ℕ → ℝ) (p : ℕ × ℕ × ℕ) : ℝ := f p.1 * f p.2.1 * f p.2.2
    let corr (n : ℕ) (f : ℕ → ℝ) : ℝ := (∑ p ∈ triples n, prod3 f p) / (n:ℝ)^2
    ∀ (_hn : 4000000000000000000 < n) (_many : 0.001 < corr n (weighted n)),
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
          p+q+r=n ∧ 2*p < n ∧ 2*q < n ∧ 2*r < n := by
  intro bump window weighted triples prod3 corr hn many
  let T := (triples n).filter (fun t => prod3 (weighted n) t ≠ 0)
  have np : 0 < n := by omega
  have lu := log_high hn
  have lp : 0 < Real.log n := by linarith
  by_contra no
  let A := (range n).image (fun i => (i,i,n-2*i))
  let B := (range n).image (fun i => (i,n-2*i,i))
  let C := (range n).image (fun i => (n-2*i,i,i))
  have sub : T ⊆ A ∪ B ∪ C := by
    rintro ⟨i,j,k⟩ hu
    obtain ⟨mt,ne⟩ := mem_filter.mp hu
    obtain ⟨m,eq⟩ := mem_filter.mp mt
    simp only [mem_product,mem_range] at m
    change i+j+k=n at eq
    simp only [prod3,ne_eq,mul_eq_zero,not_or] at ne
    by_cases ij : i = j
    · exact mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨i,mem_range.mpr m.1,by simp;omega⟩))
    by_cases ik : i = k
    · exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨i,mem_range.mpr m.1,by simp;omega⟩))
    by_cases jk : j = k
    · exact mem_union_right _
        (mem_image.mpr ⟨j,mem_range.mpr m.2.1,by simp;omega⟩)
    exact (no ⟨i,j,k,wt_prime ne.1.1,wt_prime ne.1.2,wt_prime ne.2,ij,ik,jk,eq,
      (wt_supp np i ne.1.1).2,(wt_supp np j ne.1.2).2,(wt_supp np k ne.2).2⟩).elim
  have ct : T.card ≤ 3*n := by
    have a : A.card ≤ n := card_image_le.trans (card_range _).le
    have b : B.card ≤ n := card_image_le.trans (card_range _).le
    have c : C.card ≤ n := card_image_le.trans (card_range _).le
    have u := (card_le_card sub).trans (card_union_le _ _)
    have v := card_union_le A B
    omega
  have s : ∑ t ∈ triples n, prod3 (weighted n) t ≤ 3 * n * (Real.log n)^3 := by
    have e : ∑ t ∈ triples n, prod3 (weighted n) t = ∑ t ∈ T, prod3 (weighted n) t := by
      unfold T
      conv_rhs => rw [sum_filter]
      exact sum_congr rfl fun t _ => by split_ifs with h;exact rfl;exact not_ne_iff.mp h
    rw [e]
    calc
      _ ≤ ∑ _t ∈ T, (Real.log n)^3 := by
        apply sum_le_sum
        rintro ⟨i,j,k⟩ hi
        have m := (mem_filter.mp (mem_filter.mp hi).1).1
        simp only [mem_product,mem_range] at m
        unfold prod3
        rw [pow_succ,sq]
        exact mul_le_mul (mul_le_mul (wt_le np m.1) (wt_le np m.2.1)
          (wt_pos n j) lp.le) (wt_le np m.2.2) (wt_pos n k) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ct) (by positivity)
  have nx : (0 : ℝ) < n := by exact_mod_cast np
  unfold corr at many
  rw [lt_div_iff₀ (by positivity)] at many
  have low := log_low hn
  have S : 3 * (Real.log n)^3 < 0.001 * n := by
    have le : (Real.log n)^3 ≤ (Real.log n)^5 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    linarith
  nlinarith only [many,s,mul_lt_mul_of_pos_right S nx]

/-! ## The discrete quartic window -/

private theorem primB_aux :
    let primB (x : ℝ) : ℝ := x - 2*x^3/3 + x^5/5
    ∀ {a b h : ℝ} (_ha : |a| ≤ 1) (_hb : |b| ≤ 1) (_dl : 0 ≤ b-a) (_du : b-a ≤ h),
    (b-a) * (1-a^2)^2 ≤ primB b - primB a + 4*h^2 := by
  intro primB a b h ha hb dl du
  have B (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
      -1 ≤ x*y*z := by
    apply (abs_le.mp (show |x*y*z| ≤ 1 from ?_)).1
    rw [abs_mul,abs_mul]
    exact mul_le_one₀ (mul_le_one₀ hx (abs_nonneg _) hy) (abs_nonneg _) hz
  have t : -4 ≤ 4*a^3/5 + 3*a^2*b/5 + 2*a*b^2/5 + b^3/5 - 4*a/3 - 2*b/3 := by
    linarith only [B a a a ha ha ha,B a a b ha ha hb,B a b b ha hb hb,B b b b hb hb hb,
      (abs_le.mp ha).2,(abs_le.mp hb).2]
  unfold primB
  nlinarith only [mul_le_mul_of_nonneg_left t (sq_nonneg (b-a)),
    pow_le_pow_left₀ dl du 2]

private theorem clip_step :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let clip (x : ℝ) : ℝ := min 1 (max (-1) x)
    let primB (x : ℝ) : ℝ := x - 2*x^3/3 + x^5/5
    ∀ (x h : ℝ) (_hp : 0 ≤ h),
    bump x * h ≤ primB (clip (x+h)) - primB (clip x) + 8*h^2 := by
  intro bump clip primB x h hp
  let a := clip x
  let b := clip (x+h)
  have bd (y : ℝ) : |clip y| ≤ 1 := by
    simp [abs_le,clip]
  have low : 0 ≤ b-a := sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl (by linarith)))
  have high : b-a ≤ h := by
    unfold b a clip
    rw [sub_le_iff_le_add,add_min,add_max]
    exact le_min ((min_le_left _ _).trans (by linarith))
      ((min_le_right _ _).trans (max_le_max (by linarith) (by linarith)))
  have e : bump x * h ≤ (b-a)*(1-a^2)^2 + 4*h^2 := by
    by_cases q : x^2 ≤ 1
    · have X : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
      have ea : a = x := by unfold a clip;rw [max_eq_right X.1,min_eq_right X.2]
      unfold bump
      rw [ea,max_eq_right (by linarith : 0 ≤ 1-x^2)]
      by_cases endp : x+h ≤ 1
      · have eb : b=x+h := by
          unfold b clip
          rw [max_eq_right (by linarith),min_eq_right endp]
        rw [eb];nlinarith
      have w : (1-x^2)^2 ≤ 4*h := by nlinarith [sq_nonneg (1-x)]
      nlinarith only [mul_le_mul_of_nonneg_right w hp,
        mul_nonneg (show 0 ≤ b - x by rw [← ea];exact low) (sq_nonneg (1-x^2))]
    · unfold bump
      rw [max_eq_left (by linarith : 1-x^2 ≤ 0),zero_pow (by decide : 2 ≠ 0),zero_mul]
      positivity
  have W : (b-a) * (1-a^2)^2 ≤ primB b - primB a + 4*h^2 :=
    primB_aux (bd x) (bd (x+h)) low high
  change _ ≤ primB b - primB a + 8*h^2
  linarith only [e,W]

theorem win_mass :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    ∀ (_hn : 4000000000000000000 < n),
    ∑ i ∈ range n, window n i ≤ 0.18 * (n:ℝ) := by
  intro bump window hn
  let clip (x : ℝ) : ℝ := min 1 (max (-1) x)
  let primB (x : ℝ) : ℝ := x - 2*x^3/3 + x^5/5
  have nl : (4000000000000000000:ℝ) < n := by exact_mod_cast hn
  have np : (0 : ℝ) < n := by linarith
  let J (i : ℕ) := primB (clip (6 * (i:ℝ) / n - 2))
  have s : (∑ i ∈ range n, window n i)*(6/n) ≤
      ∑ i ∈ range n, ((J (i+1)-J i)+8*(6/(n:ℝ))^2) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    unfold J window
    push_cast
    rw [show 6*((i:ℝ)+1)/n-2 = (6*i/n-2)+6/n by ring]
    exact clip_step _ _ (by positivity)
  rw [sum_add_distrib,sum_range_sub,sum_const,nsmul_eq_mul,card_range] at s
  have z : J 0 = -8/15 := by norm_num [J,clip,primB]
  have last : J n = 8/15 := by
    unfold J
    rw [mul_div_cancel_right₀ _ np.ne']
    norm_num [clip,primB]
  rw [z,last] at s
  field_simp at s
  linarith

private theorem positive_sq_linear (x y : ℝ) :
    0 ≤ (max 0 y)^2 - (max 0 x)^2 - 2*max 0 x * (y-x) ∧
    (max 0 y)^2 - (max 0 x)^2 - 2*max 0 x * (y-x) ≤ (y-x)^2 := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [max_eq_right hx,max_eq_right hy];constructor <;> nlinarith [sq_nonneg (y-x)]
  · rw [max_eq_right hx,max_eq_left hy];constructor <;> nlinarith
  · rw [max_eq_left hx,max_eq_right hy];constructor <;> nlinarith
  · rw [max_eq_left hx,max_eq_left hy];constructor <;> nlinarith [sq_nonneg (y-x)]

private theorem second_bump :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    ∀ (x h : ℝ) (_hp : 0 ≤ h) (_hl : h ≤ 0.01),
    |bump (x+h) - 2*bump x + bump (x-h)| ≤ 9*h^2 := by
  intro bump x h hp hl
  by_cases inr : -1-h ≤ x ∧ x ≤ 1+h
  · have L := positive_sq_linear (1-x^2) (1-(x+h)^2)
    have R := positive_sq_linear (1-x^2) (1-(x-h)^2)
    have hi : max 0 (1-x^2) ≤ 1 := max_le (by norm_num) (sub_le_self _ (sq_nonneg _))
    have bx : x^2 ≤ 1.1 := by nlinarith [mul_nonneg (sub_nonneg.mpr inr.1) (sub_nonneg.mpr inr.2)]
    unfold bump
    rw [abs_le]
    constructor
    · nlinarith only [L.1,R.1,mul_le_mul_of_nonneg_right hi (sq_nonneg h),sq_nonneg h]
    · have h2 : h^2 ≤ 0.1 := by nlinarith
      nlinarith only [L.2,R.2,mul_nonneg (le_max_left 0 (1-x^2)) (sq_nonneg h),
        mul_le_mul_of_nonneg_right bx (sq_nonneg h),mul_le_mul_of_nonneg_right h2 (sq_nonneg h)]
  · have z (y : ℝ) (e : y ≤ -1 ∨ 1 ≤ y) : bump y = 0 := by
      have l : 1-y^2 ≤ 0 := by rcases e with h|h <;> nlinarith
      simp [bump,max_eq_left l]
    rw [z (x+h) (by grind), z x (by grind), z (x-h) (by grind)]
    simpa using (by positivity : 0 ≤ 9*h^2)

private theorem win_second :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    ∀ (_hn : 4000000000000000000 < n) (i : ℕ),
    |window n (i+2) - 2*window n (i+1) + window n i| ≤ 9*(6/(n:ℝ))^2 := by
  intro bump window hn i
  have nl : (4000000000000000000:ℝ) < n := by exact_mod_cast hn
  have np : (0 : ℝ) < n := by linarith
  have h := second_bump (6*((i:ℝ)+1)/n-2) (6/n) (by positivity)
    (by rw [div_le_iff₀ np];linarith)
  unfold window
  push_cast
  rw [show 6*((i:ℝ)+2)/n-2 = 6*(i+1)/n-2+6/n by ring,
      show 6*(i:ℝ)/n-2 = 6*(i+1)/n-2-6/n by ring]
  exact h

private theorem shift_sum (f : ℕ → ℝ) (e0 : f 0 = 0) (en : f n = 0) (z : ℂ) :
    ∑ i ∈ range n, (f (i+1):ℂ)*z^(i+1) = ∑ i ∈ range n, (f i:ℂ)*z^i := by
  have h := sum_range_sub (fun i => (f i:ℂ)*z^i) n
  rw [sum_sub_distrib,en,e0] at h
  exact sub_eq_zero.mp (by simpa using h)

/-- Two finite differences give quadratic decay in the chord distance. -/
theorem discrete_decay :
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    ∀ (_hn : 4000000000000000000 < n) {z : ℂ} (_hz : ‖z‖ = 1),
    ‖spectrum n (window n) z‖ * (n * ‖1-z‖)^2 ≤ 324 := by
  intro spectrum bump window hn z hz
  let w := window n
  have nh : 0 < n := by omega
  have np : (0 : ℝ) < n := by exact_mod_cast nh
  have e0 : w 0 = 0 := by norm_num [w,window,bump]
  have en : w n = 0 := by
    by_contra nz
    have := (win_supp nh n nz).2
    omega
  have e1 : w 1 = 0 := by
    have big : (4000000000000000000:ℝ) < n := by exact_mod_cast hn
    have low : 6/(n:ℝ) ≤ 1 := by rw [div_le_iff₀ np];linarith
    have u : 1 - (6/(n:ℝ)-2)^2 ≤ 0 := by nlinarith
    simp [w,window,bump,max_eq_left u]
  have en1 : w (n+1) = 0 := by
    by_contra nz
    have := (win_supp nh (n+1) nz).2
    omega
  let T := ∑ i ∈ range n, (w i:ℂ)*z^i
  have s1 : ∑ i ∈ range n, (w (i+1):ℂ)*z^(i+1) = T := shift_sum _ e0 en _
  have s2 : ∑ i ∈ range n, (w (i+2):ℂ)*z^(i+2) = T := by
    have h := shift_sum (fun i => w (i+1)) e1 en1 z
    simpa only [← pow_succ, mul_assoc] using
      (show (∑ i ∈ range n, (w (i+1+1):ℂ)*z^(i+1+1)) = T from by
        simpa only [sum_mul,mul_assoc,← pow_succ,s1] using congrArg (· * z) h)
  let d (i : ℕ) := w (i+2) - 2*w (i+1) + w i
  have e : T * (1-z)^2 = ∑ i ∈ range n, (d i:ℂ) * z^(i+2) := by
    calc
      _ = T - 2 * T * z + T*z^2 := by ring
      _ = (∑ i ∈ range n, (w (i+2):ℂ) * z^(i+2)) -
            2 * (∑ i ∈ range n, (w (i+1):ℂ)*z^(i+1)) * z + T*z^2 := by rw [s1,s2]
      _ = _ := by
        unfold T
        rw [mul_sum,sum_mul,sum_mul,← sum_sub_distrib,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        unfold d
        push_cast
        rw [pow_add,pow_succ]
        ring
  have b : ‖T * (1-z)^2‖ ≤ n * (9*(6/(n:ℝ))^2) := by
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have le := sum_le_card_nsmul (range n) (fun i => ‖(d i:ℂ)*z^(i+2)‖)
      (9*(6/(n:ℝ))^2) (fun i _ => by
        simpa only [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
          using win_second hn i)
    simpa only [nsmul_eq_mul,card_range] using le
  rw [norm_mul,norm_pow] at b
  change ‖T/(n:ℂ)‖ * _ ≤ _
  rw [norm_div,Complex.norm_natCast]
  field_simp at b ⊢
  linarith

/-! ## A lower bound on the cubic mass, by hexagonal shells -/

private theorem telescoping :
    let shellWeight (m k : ℕ) : ℝ := (1-((k:ℝ)/m)^2)^4
    ∀ (m : ℕ) (_hm : 0 < m),
    (m:ℝ)^2 / 10 - 12*m ≤
          ∑ k ∈ range m, ↑(k-11:ℕ) * shellWeight m k := by
  intro shellWeight m hm
  let v (k : ℕ) : ℝ := 1-((k:ℝ)/m)^2
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have v0 (k : ℕ) (hk : k ≤ m) : 0 ≤ v k :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) ((div_le_one mp).mpr (by exact_mod_cast hk)))
  have one (k : ℕ) (hk : k ∈ range m) :
      ((v k)^5 - (v (k+1))^5) * ((m:ℝ)^2/10) ≤ ↑(k-11:ℕ) * shellWeight m k + 12 := by
    have d := mem_range.mp hk
    have a := v0 k d.le
    have b := v0 (k+1) d
    have diff : (v k - v (k+1)) * (m:ℝ)^2 = 2*k+1 := by
      unfold v
      push_cast
      field_simp
      ring
    have e : v (k+1) ≤ v k := by
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_left _ (pow_pos mp 2)
      rw [diff];positivity
    have l : v k ^ 5 - v (k+1) ^ 5 ≤ 5 * v k ^ 4 * (v k-v (k+1)) := by
      have u : 0 ≤ (v k-v (k+1))^2 *
          (4*v k^3 + 3*v k^2*v (k+1) + 2*v k*v (k+1)^2 + v (k+1)^3) := by positivity
      linarith only [u]
    have w : v k^4 ≤ 1 := pow_le_one₀ a (sub_le_self _ (sq_nonneg _))
    have ka : (k : ℝ) ≤ ↑(k-11:ℕ) + 11 := by exact_mod_cast (show k ≤ k-11+11 by omega)
    change _ ≤ ↑(k-11:ℕ) * v k ^ 4 + 12
    linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg (m:ℝ)),
      congrArg (fun y => y * (v k)^4) diff, mul_le_mul_of_nonneg_right ka (pow_nonneg a 4), w, pow_nonneg a 4]
  have s := sum_le_sum one
  rw [← sum_mul, sum_range_sub' (fun k => v k^5), sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul] at s
  have z : v 0 = 1 := by simp [v]
  have t : v m = 0 := by simp [v,mp.ne']
  rw [z,t] at s
  linarith

private theorem axis :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    ∀ {m i a : ℕ} (_hm : 0 < m) (_hmn : 6*m ≤ n) (_ha : a ≤ m) (_lo : n ≤ 3*i + 3*a) (_hi : 3*i ≤ n+3*a),
    (1-((a : ℝ)/m)^2)^2 ≤ window n i := by
  intro bump window m i a hm hmn ha lo hi
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have mn : 6 * (m : ℝ) ≤ n := by exact_mod_cast hmn
  have l : (n : ℝ) ≤ 3*i + 3*(a:ℝ) := by exact_mod_cast lo
  have u : 3 * (i : ℝ) ≤ n + 3*(a:ℝ) := by exact_mod_cast hi
  have A : |6*(i:ℝ)/n-2| ≤ a/(m:ℝ) := by
    rw [abs_le]
    constructor
    · field_simp
      linarith only [mul_le_mul_of_nonneg_right l mp.le,
        mul_le_mul_of_nonneg_right mn (Nat.cast_nonneg (α:=ℝ) a)]
    · field_simp
      linarith only [mul_le_mul_of_nonneg_right u mp.le,
        mul_le_mul_of_nonneg_right mn (Nat.cast_nonneg (α:=ℝ) a)]
  have B := pow_le_pow_left₀ (abs_nonneg _) A 2
  rw [sq_abs] at B
  exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by positivity)
    ((div_le_one mp).mpr (by exact_mod_cast ha)))) ((sub_le_sub_left B _).trans
      (le_max_right _ _)) 2

private theorem join_axes :
    let shellWeight (m k : ℕ) : ℝ := (1-((k:ℝ)/m)^2)^4
    ∀ {m k a b : ℕ} (_hm : 0 < m) (_hk : k ≤ m) (_e : a+b=k) {x y z : ℝ} (_X : (1-((a:ℝ)/m)^2)^2 ≤ x) (_Y : (1-((b:ℝ)/m)^2)^2 ≤ y) (_Z : (1-((k:ℝ)/m)^2)^2 ≤ z),
    shellWeight m k ≤ x*y*z := by
  intro shellWeight m k a b hm hk e x y z X Y Z
  have A : 0 ≤ 1-((k:ℝ)/m)^2 := sub_nonneg.mpr (pow_le_one₀ (by positivity)
    ((div_le_one (by exact_mod_cast hm : 0 < (m:ℝ))).mpr (by exact_mod_cast hk)))
  have S : (k:ℝ)/m = a/(m:ℝ)+b/(m:ℝ) := by rw [← e,Nat.cast_add,add_div]
  have B : 1-((k:ℝ)/m)^2 ≤ (1-((a:ℝ)/m)^2)*(1-((b:ℝ)/m)^2) := by
    rw [S]
    have r : 0 ≤ a/(m:ℝ)*(b/(m:ℝ)) := by positivity
    linarith only [r,sq_nonneg (a/(m:ℝ)*(b/(m:ℝ)))]
  have T := pow_le_pow_left₀ A B 2
  rw [mul_pow] at T
  unfold shellWeight
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul,sq]
  exact mul_le_mul (T.trans (mul_le_mul X Y (sq_nonneg _) ((sq_nonneg _).trans X)))
    Z (sq_nonneg _) (mul_nonneg ((sq_nonneg _).trans X) ((sq_nonneg _).trans Y))

private theorem point_mem :
    let triples (n : ℕ) :=
      ((range n) ×ˢ (range n) ×ˢ (range n)).filter
        (fun p => p.1 + p.2.1 + p.2.2 = n)
    let point (n k j : ℕ) (c : Fin 6) : ℕ × ℕ × ℕ :=
      let m := n / 6
      let u := 2*m
      let v := n - 4*m
      let a := j+1
      let b := k-11-j
      let s := k-10
      match c with
      | 0 => (u+a,u+b,v-s)
      | 1 => (u+a,u-s,v+b)
      | 2 => (u-s,u+a,v+b)
      | 3 => (u-a,u-b,v+s)
      | 4 => (u-a,u+s,v-b)
      | 5 => (u+s,u-a,v-b)
    ∀ {k j : ℕ} (_hk : k < n/6) (_hj : j < k-11) (c : Fin 6),
    point n k j c ∈ triples n := by
  intro triples point k j hk hj c
  fin_cases c <;> simp [point,triples] <;> omega

set_option maxHeartbeats 600000 in
private theorem point_unique :
    let point (n k j : ℕ) (c : Fin 6) : ℕ × ℕ × ℕ :=
      let m := n / 6
      let u := 2*m
      let v := n - 4*m
      let a := j+1
      let b := k-11-j
      let s := k-10
      match c with
      | 0 => (u+a,u+b,v-s)
      | 1 => (u+a,u-s,v+b)
      | 2 => (u-s,u+a,v+b)
      | 3 => (u-a,u-b,v+s)
      | 4 => (u-a,u+s,v-b)
      | 5 => (u+s,u-a,v-b)
    ∀ {k j r l : ℕ} (_hk : k < n/6) (_hj : j < k-11) (_hr : r < n/6) (_hl : l < r-11) (c d : Fin 6) (_e : point n k j c = point n r l d),
    k = r ∧ j = l ∧ c = d := by
  intro point k j r l hk _hj hr hl c d e
  fin_cases c <;> fin_cases d <;> simp [point] at e ⊢ <;> omega

private theorem point_lower :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let prod3 (f : ℕ → ℝ) (p : ℕ × ℕ × ℕ) : ℝ := f p.1 * f p.2.1 * f p.2.2
    let shellWeight (m k : ℕ) : ℝ := (1-((k:ℝ)/m)^2)^4
    let point (n k j : ℕ) (c : Fin 6) : ℕ × ℕ × ℕ :=
      let m := n / 6
      let u := 2*m
      let v := n - 4*m
      let a := j+1
      let b := k-11-j
      let s := k-10
      match c with
      | 0 => (u+a,u+b,v-s)
      | 1 => (u+a,u-s,v+b)
      | 2 => (u-s,u+a,v+b)
      | 3 => (u-a,u-b,v+s)
      | 4 => (u-a,u+s,v-b)
      | 5 => (u+s,u-a,v-b)
    ∀ {k j : ℕ} (_hk : k < n/6) (_hj : j < k-11) (c : Fin 6),
    shellWeight (n/6) k ≤ prod3 (window n) (point n k j c) := by
  intro bump window prod3 shellWeight point k j hk hj c
  let F (i a : ℕ) (u : a ≤ n/6) (l : n ≤ 3*i+3*a) (r : 3*i ≤ n+3*a) :=
    axis (show 0 < n/6 by omega) (show 6*(n/6) ≤ n by omega) u l r
  have E : (j+6)+(k-6-j)=k := by omega
  have J := @join_axes (n/6) k (j+6) (k-6-j) (by omega) hk.le E
  fin_cases c <;> simp only [point, prod3]
  · apply J <;> apply F <;> omega
  · rw [mul_right_comm];apply J <;> apply F <;> omega
  · rw [mul_assoc,mul_comm];apply J <;> apply F <;> omega
  · apply J <;> apply F <;> omega
  · rw [mul_right_comm];apply J <;> apply F <;> omega
  · rw [mul_assoc,mul_comm];apply J <;> apply F <;> omega

theorem kernel_lower :
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let triples (n : ℕ) :=
      ((range n) ×ˢ (range n) ×ˢ (range n)).filter
        (fun p => p.1 + p.2.1 + p.2.2 = n)
    let prod3 (f : ℕ → ℝ) (p : ℕ × ℕ × ℕ) : ℝ := f p.1 * f p.2.1 * f p.2.2
    let corr (n : ℕ) (f : ℕ → ℝ) : ℝ := (∑ p ∈ triples n, prod3 f p) / (n:ℝ)^2
    ∀ (_hn : 4000000000000000000 < n),
    0.015 ≤ corr n (window n) := by
  intro bump window triples prod3 corr hn
  let shellWeight (m k : ℕ) : ℝ := (1-((k:ℝ)/m)^2)^4
  let point (n k j : ℕ) (c : Fin 6) : ℕ × ℕ × ℕ :=
    let m := n / 6
    let u := 2*m
    let v := n - 4*m
    let a := j+1
    let b := k-11-j
    let s := k-10
    match c with
    | 0 => (u+a,u+b,v-s)
    | 1 => (u+a,u-s,v+b)
    | 2 => (u-s,u+a,v+b)
    | 3 => (u-a,u-b,v+s)
    | 4 => (u-a,u+s,v-b)
    | 5 => (u+s,u-a,v-b)
  let m := n / 6
  let D := ((range m).sigma (fun k => range (k-11))) ×ˢ (univ : Finset (Fin 6))
  let p : (Σ _ : ℕ, ℕ) × Fin 6 → ℕ × ℕ × ℕ := fun t => point n t.1.1 t.1.2 t.2
  have hm : 0 < m := by unfold m;omega
  have np : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have ss : D.image p ⊆ triples n := by
    intro x h
    obtain ⟨⟨⟨k,j⟩,c⟩,ht,rfl⟩ := mem_image.mp h
    simp only [D,mem_product,mem_sigma,mem_range] at ht
    exact point_mem ht.1.1 ht.1.2 c
  have inj : Set.InjOn p (D : Set ((Σ _ : ℕ, ℕ) × Fin 6)) := by
    rintro ⟨⟨k,j⟩,c⟩ hx ⟨⟨r,l⟩,d⟩ hy e
    simp only [mem_coe,D,mem_product,mem_sigma,mem_range] at hx hy
    obtain ⟨rfl,rfl,rfl⟩ := point_unique hx.1.1 hx.1.2 hy.1.1 hy.1.2 c d e
    rfl
  have S : 6 * (∑ k ∈ range m, ↑(k-11:ℕ) * shellWeight m k) ≤
      ∑ u ∈ triples n, prod3 (window n) u := by
    calc
      _ = ∑ t ∈ D, shellWeight m t.1.1 := by
        unfold D
        rw [sum_product,sum_sigma]
        simp [mul_sum]
        apply sum_congr rfl
        intro k _
        ring
      _ ≤ ∑ t ∈ D, prod3 (window n) (p t) := by
        apply sum_le_sum
        rintro ⟨⟨k,j⟩,c⟩ ht
        simp only [D,mem_product,mem_sigma,mem_range] at ht
        exact point_lower ht.1.1 ht.1.2 c
      _ = ∑ u ∈ D.image p, prod3 (window n) u := (sum_image inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ss (fun i _ _ =>
        mul_nonneg (mul_nonneg (win_pos _ _) (win_pos _ _)) (win_pos _ _))
  have mn : (n:ℝ) ≤ 6*m+5 := by exact_mod_cast (show n ≤ 6*m+5 by unfold m;omega)
  have ml : (10000:ℝ) ≤ m := by exact_mod_cast (show 10000 ≤ m by unfold m;omega)
  unfold corr
  rw [le_div_iff₀ (by positivity)]
  have g := pow_le_pow_left₀ np.le mn 2
  linarith only [g,S,telescoping m hm,mul_nonneg (sub_nonneg.mpr ml)
    (show (0:ℝ) ≤ m by positivity),ml]

/-! ## Total sizes of the rational peaks -/

private theorem totient_product (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, p.totient := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S pn ih =>
    have pp := h p (mem_insert_self _ _)
    have hS (i) (hi : i ∈ S) := h i (mem_insert_of_mem hi)
    have co : p.Coprime (∏ i ∈ S, i) := by
      exact Nat.coprime_prod_right_iff.mpr fun i hi =>
        (Nat.coprime_primes pp (hS i hi)).mpr (by rintro rfl;contradiction)
    rw [prod_insert pn,prod_insert pn,Nat.totient_mul co,ih hS]

private theorem euler_sqfree :
    let eulerFactor (p : ℕ) : ℝ := ((p.totient : ℝ)⁻¹)^2
    ∀ (Q : ℕ),
    (∑ q ∈ (Icc 1 Q).filter Squarefree, eulerFactor q) ≤
            ∏ p ∈ Q.primesLE, (1+eulerFactor p) := by
  intro eulerFactor Q
  let S := (Icc 1 Q).filter Squarefree
  have E {q} (hq : q ∈ S) : ∏ p ∈ Nat.primeFactors q, p = q :=
    Nat.prod_primeFactors_of_squarefree (mem_filter.mp hq).2
  have inj : Set.InjOn Nat.primeFactors (↑S : Set ℕ) := by
    intro x hx y hy eq
    rw [← E hx,← E hy,eq]
  have sub : S.image Nat.primeFactors ⊆ Q.primesLE.powerset := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨P,dv,nz⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv).trans
      (mem_Icc.mp (mem_filter.mp hq).1).2,P⟩
  rw [prod_one_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (f:=fun t => ∏ p ∈ t, eulerFactor p) (fun _ _ _ => prod_nonneg fun _ _ => sq_nonneg _))
  rw [sum_image inj]
  refine le_of_eq (sum_congr rfl fun q hq => ?_)
  have F := totient_product q.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  rw [E hq] at F
  simp only [eulerFactor,F,Nat.cast_prod,prod_inv_distrib,prod_pow]

private theorem odd_factor :
    let tailMaj (j : ℕ) : ℝ := 1 + 1/(4*(j:ℝ)-3)
    ∀ (j : ℕ) (_hj : 2 ≤ j),
    (1+((2*(j:ℝ))⁻¹)^2) * tailMaj (j+1) ≤ tailMaj j := by
  intro tailMaj j hj
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  unfold tailMaj
  push_cast
  have h₁ : 0 < 4*(j:ℝ)-3 := by linarith
  have h₂ : 0 < 4*((j:ℝ)+1)-3 := by linarith
  have jp : 0 < (j:ℝ) := by linarith
  have h₃ : 0 < (j:ℝ)*4-3 := by linarith
  field_simp
  nlinarith

private theorem odd_range :
    let tailMaj (j : ℕ) : ℝ := 1 + 1/(4*(j:ℝ)-3)
    ∀ (Q : ℕ),
    (∏ j ∈ range Q, (1+((2*((j:ℝ)+2))⁻¹)^2)) * tailMaj (Q+2) ≤ 6/5 := by
  intro tailMaj Q
  induction Q with
  | zero => norm_num [tailMaj]
  | succ Q ih =>
    rw [prod_range_succ,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_
      (prod_nonneg fun i _ => by positivity)) ih
    simpa only [tailMaj,Nat.cast_add,Nat.cast_ofNat,Nat.add_right_comm] using odd_factor (Q+2) (by omega)

private theorem order_budget :
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let eulerFactor (p : ℕ) : ℝ := ((p.totient : ℝ)⁻¹)^2
    ∀ (n : ℕ),
    ∑ q ∈ orders n, eulerFactor q ≤ 3 := by
  intro orders eulerFactor n
  let tailMaj (j : ℕ) : ℝ := 1 + 1/(4*(j:ℝ)-3)
  let Q := ⌊6 * (Real.log n)^2⌋₊
  let f (p : ℕ) := 1 + (((p:ℝ)-1)⁻¹)^2
  let a (j : ℕ) := 2*j+5
  let T := (range Q).image a
  have E : ∏ p ∈ Q.primesLE, (1+eulerFactor p) = ∏ p ∈ Q.primesLE, f p := by
    refine prod_congr rfl fun p hp => ?_
    have P := (Nat.mem_primesLE.mp hp).2
    unfold f eulerFactor
    rw [Nat.totient_prime P,Nat.cast_sub P.one_le,Nat.cast_one]
  have sub : Q.primesLE ⊆ insert 2 (insert 3 T) := by
    intro p hp
    obtain ⟨pq,P⟩ := Nat.mem_primesLE.mp hp
    by_cases h : p = 2
    · exact mem_insert.mpr (.inl h)
    by_cases h3 : p = 3
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl h3)))
    obtain ⟨j,hj⟩ := P.odd_of_ne_two h
    have := P.two_le
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (mem_image.mpr ⟨j-2,mem_range.mpr (by omega),by unfold a;omega⟩))))
  have m (i : ℕ) (u : i < 5) : i ∉ T := by
    intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    unfold a at u;omega
  have Tle : ∏ p ∈ T, f p ≤ 6/5 := by
    have inj : Set.InjOn a (↑(range Q) : Set ℕ) := by
      intro i _ j _ h;unfold a at h;omega
    have T0 : ∀ i, f (a i) = 1+((2*((i:ℝ)+2))⁻¹)^2 := by
      intro i
      unfold f a
      push_cast
      rw [show 2*(i:ℝ)+5-1 = 2*(i+2) by ring]
    unfold T
    rw [prod_image inj]
    simp_rw [T0]
    apply le_trans _ (odd_range Q)
    refine le_mul_of_one_le_right (prod_nonneg fun i _ => by positivity) ?_
    change 1 ≤ tailMaj (Q+2)
    unfold tailMaj
    push_cast
    have : 0 < 4*((Q:ℝ)+2)-3 := by linarith [Nat.cast_nonneg (α:=ℝ) Q]
    exact le_add_of_nonneg_right (by positivity)
  refine (euler_sqfree Q).trans ?_
  rw [E]
  refine (prod_le_prod_of_subset_of_one_le (f:=f) sub (fun i _ => by unfold f;positivity)
    (fun i _ _ => le_add_of_nonneg_right (sq_nonneg _))).trans ?_
  rw [prod_insert (by simp [m 2 (by decide)] : 2 ∉ insert 3 T),
    prod_insert (m 3 (by decide)), show f 2 = 2 by norm_num [f],show f 3 = 5/4 by norm_num [f]]
  linarith

private theorem coeff_abs :
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let coeff (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℤ) / (q.totient : ℝ)
    ∀ {q : ℕ} (_hq : q ∈ orders n),
    ‖(coeff q : ℂ)‖ = (q.totient : ℝ)⁻¹ := by
  intro orders coeff q hq
  unfold coeff
  rw [ArithmeticFunction.moebius_apply_of_squarefree (mem_filter.mp hq).2]
  simp

private theorem root_count {q : ℕ} (h : 0 < q) :
    (primitiveRoots q ℂ).card = q.totient :=
  (Complex.isPrimitiveRoot_exp q h.ne').card_primitiveRoots

private theorem order_pos :
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    ∀ {q : ℕ} (_h : q ∈ orders n),
    0 < q := by
  intro orders q h
  exact (mem_Icc.mp (mem_filter.mp h).1).1

private theorem order_le :
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    ∀ {q : ℕ} (_h : q ∈ orders n),
    (q:ℝ) ≤ 6*(Real.log n)^2 := by
  intro orders q h
  exact (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp h).1).2).trans (Nat.floor_le (by positivity))

theorem cube_budget :
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let centers (n : ℕ) := (orders n).sigma (fun q => primitiveRoots q ℂ)
    let coeff (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℤ) / (q.totient : ℝ)
    ∀ (n : ℕ),
    ∑ t ∈ centers n, ‖(coeff t.1 : ℂ)‖^3 ≤ 3 := by
  intro orders centers coeff n
  unfold centers
  rw [sum_sigma]
  refine le_trans (le_of_eq ?_) (order_budget n)
  refine sum_congr rfl fun q hq => ?_
  have hp := order_pos hq
  have tp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have ca : ‖(coeff q : ℂ)‖ = (q.totient : ℝ)⁻¹ := coeff_abs hq
  simp only [sum_const,nsmul_eq_mul,root_count hp,ca]
  field_simp

theorem square_budget :
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let centers (n : ℕ) := (orders n).sigma (fun q => primitiveRoots q ℂ)
    let coeff (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℤ) / (q.totient : ℝ)
    ∀ (_hn : 4000000000000000000 < n),
    ∑ t ∈ centers n, ‖(coeff t.1 : ℂ)‖^2 ≤ 5*Real.log n := by
  intro orders centers coeff hn
  let f (q : ℕ) := (q.totient : ℝ)⁻¹
  have E : ∑ t ∈ centers n, ‖(coeff t.1 : ℂ)‖^2 = ∑ q ∈ orders n, f q := by
    unfold centers
    rw [sum_sigma]
    refine sum_congr rfl fun q hq => ?_
    have hp := order_pos hq
    have tp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
    have ca : ‖(coeff q : ℂ)‖ = (q.totient : ℝ)⁻¹ := coeff_abs hq
    simp only [sum_const,nsmul_eq_mul,root_count hp,ca,f]
    field_simp
  have C : ((orders n).card : ℝ) ≤ 6*(Real.log n)^2 := by
    refine le_trans (Nat.cast_le.mpr (card_filter_le _ _)) ?_
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have D : ∑ q ∈ orders n, f q ^ 2 ≤ 3 := order_budget n
  have B := sum_mul_sq_le_sq_mul_sq (orders n) (fun _ => (1:ℝ)) f
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at B
  rw [E]
  nlinarith only [B,log_high hn,sq_nonneg (Real.log n),
    mul_le_mul C D (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)]

private theorem center_facts :
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let centers (n : ℕ) := (orders n).sigma (fun q => primitiveRoots q ℂ)
    ∀ {t : Σ _ : ℕ, ℂ} (_ht : t ∈ centers n),
    0 < t.1 ∧ (t.1:ℝ) ≤ 6*(Real.log n)^2 ∧
          IsPrimitiveRoot t.2 t.1 ∧ ‖t.2‖ = 1 := by
  intro orders centers t ht
  obtain ⟨hq,hξ⟩ := mem_sigma.mp ht
  have p := order_pos hq
  have P := (mem_primitiveRoots p).mp hξ
  exact ⟨p,order_le hq,P,P.norm'_eq_one p.ne'⟩

private theorem root_gap {x : ℂ} {r : ℕ} (hr : 0 < r) (hx : x^r = 1)
    (ne : x ≠ 1) : 1 ≤ r * ‖1-x‖ := by
  have u := unit_pow hr hx
  have S : ∑ j ∈ range r, x^j = 0 := by
    obtain H|H := mul_eq_zero.mp ((geom_sum_mul_neg x r).trans (sub_eq_zero.mpr hx.symm))
    · exact H
    · exact (ne (sub_eq_zero.mp H).symm).elim
  have B (j : ℕ) : ‖1-x^j‖ ≤ (j:ℝ)*‖1-x‖ := by
    rw [← geom_sum_mul_neg,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    simp [norm_pow,u]
  have E : ∑ j ∈ range r, (1-x^j) = (r:ℂ) := by
    rw [sum_sub_distrib,S,sub_zero]
    simp
  have H := norm_sum_le (range r) (fun j => 1-x^j)
  rw [E,Complex.norm_natCast] at H
  have A : (r:ℝ) ≤ ∑ _j ∈ range r, (r:ℝ)*‖1-x‖ :=
    H.trans (sum_le_sum fun j hj => (B j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp hj).le) (norm_nonneg _)))
  rw [sum_const,card_range,nsmul_eq_mul] at A
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using A) (by exact_mod_cast hr : (0:ℝ)<r)


private theorem chord {x y : ℂ} (hy : ‖y‖ = 1) :
    ‖1-x/y‖ = ‖x-y‖ := by
  have ne : y ≠ 0 := by intro e;simp [e] at hy
  rw [← div_self ne, ← sub_div, norm_div, hy, div_one, norm_sub_rev]

private theorem arc_disjoint :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let centers (n : ℕ) := (orders n).sigma (fun q => primitiveRoots q ℂ)
    let arc (n : ℕ) (ξ : ℂ) := (grid n).filter (fun z => n * ‖z - ξ‖ ≤ 14 * Real.log n)
    ∀ (_hn : 4000000000000000000 < n),
    (↑(centers n) : Set (Σ _ : ℕ, ℂ)).PairwiseDisjoint (fun t => arc n t.2) := by
  intro grid orders centers arc hn
  rw [pairwiseDisjoint_iff]
  rintro ⟨q,x⟩ hq ⟨r,y⟩ hr ⟨z,hz⟩
  obtain ⟨p,b,P,u⟩ := center_facts hq
  obtain ⟨t,c,Q,v⟩ := center_facts hr
  change IsPrimitiveRoot x q at P
  change IsPrimitiveRoot y r at Q
  suffices x = y by
    subst y
    have := P.unique Q
    subst r
    rfl
  by_contra ne
  have G : 1 ≤ ((q*r:ℕ):ℝ)*‖1-x/y‖ := by
    apply root_gap (Nat.mul_pos p t)
    · rw [div_pow,pow_mul,P.pow_eq_one,mul_comm q r,pow_mul,Q.pow_eq_one,one_pow,one_pow,div_one]
    · intro eq
      exact ne ((div_eq_one_iff_eq (Q.ne_zero t.ne')).mp eq)
  rw [chord v, Nat.cast_mul] at G
  obtain ⟨a,d⟩ := mem_inter.mp hz
  have a1 := (mem_filter.mp a).2
  have d1 := (mem_filter.mp d).2
  have U : (n:ℝ) * ‖x-y‖ ≤ 28 * Real.log n := by
    have M : ‖x-y‖ ≤ ‖z-x‖ + ‖z-y‖ := by
      rw [norm_sub_rev z x]
      simpa only [sub_add_sub_cancel] using norm_add_le (x-z) (z-y)
    linarith only [mul_le_mul_of_nonneg_left M (Nat.cast_nonneg (α:=ℝ) n), a1,d1]
  have ul := mul_le_mul b c (Nat.cast_nonneg _) (by positivity)
  have lh := log_high hn
  have V := mul_le_mul ul U (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left G (Nat.cast_nonneg (α:=ℝ) n),V,log_low hn,
    pow_pos (show 0 < Real.log n by linarith) 5]

private theorem order_small :
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    ∀ (_hn : 4000000000000000000 < n),
    1 ∈ orders n ∧ 2 ∈ orders n := by
  intro orders hn
  have b : 2 ≤ ⌊6*(Real.log n)^2⌋₊ := by
    apply Nat.le_floor
    norm_num
    nlinarith [log_high hn]
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,squarefree_one⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,b⟩,Nat.prime_two.prime.squarefree⟩⟩

private theorem coeff_one :
    let coeff (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℤ) / (q.totient : ℝ)
    coeff 1 = 1 := by
  intro coeff
  simp [coeff]

private theorem coeff_two :
    let coeff (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℤ) / (q.totient : ℝ)
    coeff 2 = -1 := by
  intro coeff
  simp [coeff,ArithmeticFunction.moebius_apply_prime Nat.prime_two,Nat.totient_prime Nat.prime_two]

/-- The order-one and order-two terms together are twice the window
convolution. In absolute value every other allowed order together costs
at most once that convolution. -/
theorem full_model :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let centers (n : ℕ) := (orders n).sigma (fun q => primitiveRoots q ℂ)
    let coeff (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℤ) / (q.totient : ℝ)
    let model (n q : ℕ) (ξ z : ℂ) := (coeff q : ℂ) * spectrum n (window n) (z / ξ)
    ∀ (_hn : 4000000000000000000 < n) (_ho : Odd n),
    0.015 ≤ (∑ t ∈ centers n, ∑ z ∈ grid n, model n t.1 t.2 z ^ 3).re := by
  intro grid spectrum bump window orders centers coeff model hn ho
  let triples (n : ℕ) :=
    ((range n) ×ˢ (range n) ×ˢ (range n)).filter
      (fun p => p.1 + p.2.1 + p.2.2 = n)
  let prod3 (f : ℕ → ℝ) (p : ℕ × ℕ × ℕ) : ℝ := f p.1 * f p.2.1 * f p.2.2
  let corr (n : ℕ) (f : ℕ → ℝ) : ℝ := (∑ p ∈ triples n, prod3 f p) / (n:ℝ)^2
  let A : (Σ _ : ℕ, ℂ) := ⟨1,1⟩
  let B : (Σ _ : ℕ, ℂ) := ⟨2,-1⟩
  let M (t : Σ _ : ℕ, ℂ) := ∑ z ∈ grid n, model n t.1 t.2 z ^ 3
  let W (t : Σ _ : ℕ, ℂ) := ‖(coeff t.1 : ℂ)‖^3
  let D := corr n (window n)
  have dn : 0.015 ≤ D := kernel_lower hn
  have np : 0 < n := by omega
  have e (t : Σ _ : ℕ, ℂ) : M t = (coeff t.1:ℂ)^3 * ((D:ℂ)/t.2^n) := by
    unfold M model
    simp_rw [mul_pow]
    rw [← mul_sum,cubic np (window n) (win_supp np)]
  have sa : A ∈ centers n :=
    mem_sigma.mpr ⟨(order_small hn).1,(mem_primitiveRoots (by decide : 0 < 1)).mpr IsPrimitiveRoot.one⟩
  have sb : B ∈ centers n :=
    mem_sigma.mpr ⟨(order_small hn).2,(mem_primitiveRoots (by decide : 0 < 2)).mpr
      (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  have ne : A ≠ B := by intro eq;have := congrArg Sigma.fst eq;norm_num [A,B] at this
  have sub : ({A,B} : Finset (Σ _ : ℕ, ℂ)) ⊆ centers n := by
    intro x h
    rcases mem_insert.mp h with rfl|e
    · exact sa
    · rw [mem_singleton.mp e];exact sb
  have c1 : coeff 1 = 1 := coeff_one
  have c2 : coeff 2 = -1 := coeff_two
  have hits : ∑ t ∈ ({A,B} : Finset (Σ _ : ℕ, ℂ)), M t = (D:ℂ) + D := by
    rw [sum_pair ne,e,e]
    norm_num [A,B,c1,c2,ho.neg_one_pow,div_neg]
  have wt : ∑ t ∈ ({A,B} : Finset (Σ _ : ℕ, ℂ)), W t = 2 := by
    rw [sum_pair ne]
    norm_num [A,B,W,c1,c2]
  have tail : ‖∑ t ∈ centers n \ {A,B}, M t‖ ≤ D := by
    apply (norm_sum_le _ _).trans
    have hc : ∑ t ∈ centers n \ {A,B}, W t ≤ 1 := by
      rw [sum_sdiff_eq_sub sub,wt]
      change (∑ t ∈ centers n, ‖(coeff t.1 : ℂ)‖^3) - 2 ≤ 1
      linarith [cube_budget n]
    apply le_trans _ (mul_le_of_le_one_left (show 0 ≤ D by linarith) hc)
    rw [sum_mul]
    refine le_of_eq (sum_congr rfl fun t ht => ?_)
    have u := (center_facts (mem_sdiff.mp ht).1).2.2.2
    rw [e,norm_mul,norm_div,norm_pow,norm_pow,u,one_pow,div_one,Complex.norm_real D,
      Real.norm_eq_abs D,abs_of_nonneg (by linarith : 0 ≤ D)]
  change _ ≤ (∑ t ∈ centers n, M t).re
  rw [← sum_sdiff sub,hits,Complex.add_re,Complex.add_re,Complex.ofReal_re]
  linarith only [dn,(abs_le.mp ((Complex.abs_re_le_norm _).trans tail)).1]

/-! ## Orthogonality bounds for the errors -/

private theorem win_energy :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    ∀ (_hn : 4000000000000000000 < n) {ξ : ℂ} (_hξ : ‖ξ‖ = 1),
    ∑ z ∈ grid n, ‖spectrum n (window n) (z/ξ)‖^2 ≤ 0.18 := by
  intro grid spectrum bump window hn ξ hξ
  have p : 0 < n := by omega
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by exact_mod_cast p)
  rw [parseval p _ _ hξ]
  exact (sum_le_sum fun i _ => pow_le_of_le_one (win_pos n i) (win_le n i) (by decide : (2:ℕ) ≠ 0)).trans
    (win_mass hn)

private theorem model_energy :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let centers (n : ℕ) := (orders n).sigma (fun q => primitiveRoots q ℂ)
    let arc (n : ℕ) (ξ : ℂ) := (grid n).filter (fun z => n * ‖z - ξ‖ ≤ 14 * Real.log n)
    let coeff (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℤ) / (q.totient : ℝ)
    let model (n q : ℕ) (ξ z : ℂ) := (coeff q : ℂ) * spectrum n (window n) (z / ξ)
    ∀ (_hn : 4000000000000000000 < n),
    (∑ t ∈ centers n, ∑ z ∈ arc n t.2, ‖model n t.1 t.2 z‖^2) ≤ 0.9*Real.log n := by
  intro grid spectrum bump window orders centers arc coeff model hn
  calc
    _ ≤ ∑ t ∈ centers n, ‖(coeff t.1:ℂ)‖^2 * 0.18 := by
      refine sum_le_sum fun t ht => ?_
      apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun z _ _ => sq_nonneg _))
      simp only [model,norm_mul,mul_pow,← mul_sum]
      exact mul_le_mul_of_nonneg_left (win_energy hn (center_facts ht).2.2.2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      linarith only [square_budget hn]

private theorem far_window :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let arc (n : ℕ) (ξ : ℂ) := (grid n).filter (fun z => n * ‖z - ξ‖ ≤ 14 * Real.log n)
    ∀ (_hn : 4000000000000000000 < n) {ξ z : ℂ} (_u : ‖ξ‖ = 1) (_hz : z ∈ grid n) (_ha : z ∉ arc n ξ),
    ‖spectrum n (window n) (z/ξ)‖ ≤ 0.001 := by
  intro grid spectrum bump window arc hn ξ z u hz ha
  have p : 0 < n := by omega
  have hu := unit_pow p ((grid_eq p).mp hz)
  have bd := discrete_decay hn (show ‖z/ξ‖ = 1 by rw [norm_div,hu,u,div_one])
  rw [chord u] at bd
  have far : 14 * Real.log n < (n:ℝ)*‖z-ξ‖ :=
    lt_of_not_ge (fun e => ha (mem_filter.mpr ⟨hz,e⟩))
  have D := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 588)
    (by linarith [log_high hn] : 588 ≤ (n:ℝ)*‖z-ξ‖) 2
  linarith only [bd,mul_le_mul_of_nonneg_left D (norm_nonneg (spectrum n (window n) (z/ξ)))]

private theorem far_total :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let centers (n : ℕ) := (orders n).sigma (fun q => primitiveRoots q ℂ)
    let arc (n : ℕ) (ξ : ℂ) := (grid n).filter (fun z => n * ‖z - ξ‖ ≤ 14 * Real.log n)
    let coeff (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℤ) / (q.totient : ℝ)
    let model (n q : ℕ) (ξ z : ℂ) := (coeff q : ℂ) * spectrum n (window n) (z / ξ)
    ∀ (_hn : 4000000000000000000 < n),
    ‖∑ t ∈ centers n, ∑ z ∈ grid n \ arc n t.2, model n t.1 t.2 z ^ 3‖ ≤ 0.00054 := by
  intro grid spectrum bump window orders centers arc coeff model hn
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ t ∈ centers n, ‖(coeff t.1:ℂ)‖^3 * (0.001*0.18) := by
      refine sum_le_sum fun t ht => ?_
      have u := (center_facts ht).2.2.2
      apply (norm_sum_le _ _).trans
      simp only [norm_pow,model,norm_mul,mul_pow,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_left (win_energy hn u) (by norm_num : (0:ℝ) ≤ 0.001))
      rw [mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t:=arc n t.2))
        (fun _ _ _ => by positivity))
      apply sum_le_sum
      intro z hz
      rw [show (3:ℕ)=2+1 by rfl,pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_right (far_window hn u (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2)
        (sq_nonneg _)
    _ ≤ _ := by rw [← sum_mul];linarith only [cube_budget n]

private theorem at_one :
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    ∀ (_hn : 0 < n) (f : ℕ → ℝ) (_pos : ∀ i, 0 ≤ f i),
    ‖spectrum n f 1‖ * n = ∑ i ∈ range n, f i := by
  intro spectrum hn f pos
  have p : (0:ℝ) < n := by exact_mod_cast hn
  simp only [spectrum,one_pow,mul_one,norm_div,Complex.norm_natCast,div_mul_cancel₀ _ p.ne',
    ← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (sum_nonneg (fun i _ => pos i))

private theorem prime_energy :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let weighted (n j : ℕ) : ℝ := if j.Prime then Real.log j * window n j else 0
    ∀ (_h : H1) (_hn : 4000000000000000000 < n) (_ho : Odd n),
    ∑ z ∈ grid n, ‖spectrum n (weighted n) z‖^2 ≤ 0.181 * Real.log n := by
  intro grid spectrum bump window weighted h hn ho
  let arc (n : ℕ) (ξ : ℂ) := (grid n).filter (fun z => n * ‖z - ξ‖ ≤ 14 * Real.log n)
  have nn : 0 < n := by omega
  have np : (0:ℝ) < n := by exact_mod_cast nn
  have L := log_high hn
  have lp : 0 < Real.log n := by linarith
  have h1 : (1:ℂ) ∈ arc n 1 := by
    refine mem_filter.mpr ⟨(grid_eq nn).mpr (one_pow n),?_⟩
    rw [sub_self,norm_zero,mul_zero]
    positivity
  have E := h n hn ho 1 (order_small hn).1 ((1:ℂ))
    ((mem_primitiveRoots (by decide : 0 < 1)).mpr IsPrimitiveRoot.one) 1 h1
  simp only [coeff_one,Complex.ofReal_one,one_mul,div_one] at E
  have m : ‖spectrum n (window n) 1‖ ≤ 0.18 := by
    apply le_of_mul_le_mul_right _ np
    rw [at_one nn _ (win_pos n)]
    exact win_mass hn
  have b : ‖spectrum n (weighted n) 1 - spectrum n (window n) 1‖ ≤ 0.001 := by
    nlinarith only [L,E,norm_nonneg (spectrum n (weighted n) 1 - spectrum n (window n) 1)]
  have sum : ∑ i ∈ range n, weighted n i ≤ 0.181 * n := by
    rw [← at_one nn _ (wt_pos n)]
    refine mul_le_mul_of_nonneg_right ?_ np.le
    linarith only [m,b,norm_sub_norm_le (spectrum n (weighted n) 1) (spectrum n (window n) 1)]
  apply le_of_mul_le_mul_right _ np
  have E' := parseval nn (weighted n) 1 norm_one
  simp only [div_one] at E'
  rw [E']
  calc
    _ ≤ ∑ i ∈ range n, weighted n i * Real.log n := by
      refine sum_le_sum fun i hi => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (wt_le nn (mem_range.mp hi)) (wt_pos n i)
    _ ≤ _ := by
      rw [← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right sum lp.le]

private theorem cube_lipschitz (x y : ℂ) :
    ‖x^3 - y^3‖ ≤ 1.5 * ‖x-y‖ * (‖x‖^2+‖y‖^2) := by
  rw [show x^3-y^3=(x-y)*(x^2+x*y+y^2) by ring,norm_mul,mul_assoc,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have E := (norm_add_le (x^2+x*y) (y^2)).trans (add_le_add_left (norm_add_le (x^2) (x*y)) _)
  rw [norm_pow,norm_mul,norm_pow] at E
  nlinarith only [E,sq_nonneg (‖x‖-‖y‖)]


private theorem peaks_sub :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let centers (n : ℕ) := (orders n).sigma (fun q => primitiveRoots q ℂ)
    let arc (n : ℕ) (ξ : ℂ) := (grid n).filter (fun z => n * ‖z - ξ‖ ≤ 14 * Real.log n)
    let peaks (n : ℕ) := (centers n).biUnion (fun t => arc n t.2)
    ∀ (n : ℕ),
    peaks n ⊆ grid n := by
  intro grid orders centers arc peaks n z hz
  obtain ⟨_,_,a⟩ := mem_biUnion.mp hz
  exact (mem_filter.mp a).1

private theorem peak_energy :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let weighted (n j : ℕ) : ℝ := if j.Prime then Real.log j * window n j else 0
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let centers (n : ℕ) := (orders n).sigma (fun q => primitiveRoots q ℂ)
    let arc (n : ℕ) (ξ : ℂ) := (grid n).filter (fun z => n * ‖z - ξ‖ ≤ 14 * Real.log n)
    ∀ (_h : H1) (_hn : 4000000000000000000 < n) (_ho : Odd n),
    (∑ t ∈ centers n, ∑ z ∈ arc n t.2, ‖spectrum n (weighted n) z‖^2) ≤ 0.181*Real.log n := by
  intro grid spectrum bump window weighted orders centers arc h hn ho
  rw [← sum_biUnion (arc_disjoint hn)]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (peaks_sub n) fun _ _ _ => sq_nonneg _)
    (prime_energy h hn ho)

private theorem minor_cost :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let weighted (n j : ℕ) : ℝ := if j.Prime then Real.log j * window n j else 0
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let centers (n : ℕ) := (orders n).sigma (fun q => primitiveRoots q ℂ)
    let arc (n : ℕ) (ξ : ℂ) := (grid n).filter (fun z => n * ‖z - ξ‖ ≤ 14 * Real.log n)
    let peaks (n : ℕ) := (centers n).biUnion (fun t => arc n t.2)
    ∀ (_h : H1) (_m : H2) (_hn : 4000000000000000000 < n) (_ho : Odd n),
    ‖∑ z ∈ grid n \ peaks n, spectrum n (weighted n) z ^ 3‖ ≤ 0.012127 := by
  intro grid spectrum bump window weighted orders centers arc peaks h m hn ho
  let f := spectrum n (weighted n)
  have lh := log_high hn
  have lp : 0 < Real.log n := by linarith
  apply (norm_sum_le _ _).trans
  apply le_of_mul_le_mul_right _ lp
  rw [sum_mul]
  calc
    _ ≤ ∑ z ∈ grid n \ peaks n, ‖f z‖^2 * 0.067 := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨a,b⟩ := mem_sdiff.mp hz
      have u := m n hn ho z a (fun q hq ξ hξ ha =>
        b (mem_biUnion.mpr ⟨⟨q,ξ⟩,mem_sigma.mpr ⟨hq,hξ⟩,ha⟩))
      rw [norm_pow,show (3:ℕ)=2+1 by rfl,pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left u (sq_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      have c : ∑ z ∈ grid n \ peaks n, ‖f z‖^2 ≤ 0.181*Real.log n :=
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)).trans
          (prime_energy h hn ho)
      linarith only [c]

private theorem major_cost :
    let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
    let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
      (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
    let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
    let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
    let weighted (n j : ℕ) : ℝ := if j.Prime then Real.log j * window n j else 0
    let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
    let centers (n : ℕ) := (orders n).sigma (fun q => primitiveRoots q ℂ)
    let arc (n : ℕ) (ξ : ℂ) := (grid n).filter (fun z => n * ‖z - ξ‖ ≤ 14 * Real.log n)
    let coeff (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℤ) / (q.totient : ℝ)
    let model (n q : ℕ) (ξ z : ℂ) := (coeff q : ℂ) * spectrum n (window n) (z / ξ)
    let peaks (n : ℕ) := (centers n).biUnion (fun t => arc n t.2)
    ∀ (_h : H1) (_hn : 4000000000000000000 < n) (_ho : Odd n),
    ‖(∑ z ∈ peaks n, spectrum n (weighted n) z ^ 3) -
          ∑ t ∈ centers n, ∑ z ∈ arc n t.2, model n t.1 t.2 z ^ 3‖ ≤ 0.0012972 := by
  intro grid spectrum bump window weighted orders centers arc coeff model peaks h hn ho
  let f := spectrum n (weighted n)
  let g (t : Σ _ : ℕ, ℂ) := model n t.1 t.2
  have lh := log_high hn
  have lp : 0 < Real.log n := by linarith
  unfold peaks
  rw [sum_biUnion (arc_disjoint hn),← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_of_mul_le_mul_right _ lp
  rw [sum_mul]
  calc
    _ ≤ ∑ t ∈ centers n, ∑ z ∈ arc n t.2, 0.0012*(‖f z‖^2+‖g t z‖^2) := by
      refine sum_le_sum fun t ht => ?_
      rw [← sum_sub_distrib]
      apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) lp.le)
      rw [sum_mul]
      refine sum_le_sum fun z hz => ?_
      obtain ⟨a,b⟩ := mem_sigma.mp ht
      have u : ‖f z - g t z‖ * Real.log n ≤ 0.0008 := h n hn ho _ a _ b _ hz
      have B := mul_le_mul_of_nonneg_right (cube_lipschitz (f z) (g t z)) lp.le
      change ‖f z^3-g t z^3‖ * Real.log n ≤ _
      linarith only [B, mul_le_mul_of_nonneg_right u
        (add_nonneg (sq_nonneg ‖f z‖) (sq_nonneg ‖g t z‖))]
    _ ≤ _ := by
      simp only [← mul_sum,sum_add_distrib]
      unfold f g
      linarith only [peak_energy h hn ho,model_energy hn]

/-- Explicit transference to the balanced, distinct-prime ternary problem. -/
theorem balanced (h : H1) (m : H2) (hn : 4000000000000000000 < n) (ho : Odd n) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p+q+r=n ∧ 2*p < n ∧ 2*q < n ∧ 2*r < n := by
  let grid (n : ℕ) := nthRootsFinset n (1 : ℂ)
  let spectrum (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
    (∑ j ∈ range n, (f j : ℂ) * z^j) / (n : ℂ)
  let bump (x : ℝ) : ℝ := (max 0 (1 - x^2))^2
  let window (n j : ℕ) : ℝ := bump (6 * (j : ℝ) / n - 2)
  let weighted (n j : ℕ) : ℝ := if j.Prime then Real.log j * window n j else 0
  let orders (n : ℕ) := (Icc 1 ⌊6 * (Real.log n)^2⌋₊).filter Squarefree
  let centers (n : ℕ) := (orders n).sigma (fun q => primitiveRoots q ℂ)
  let arc (n : ℕ) (ξ : ℂ) := (grid n).filter (fun z => n * ‖z - ξ‖ ≤ 14 * Real.log n)
  let coeff (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℤ) / (q.totient : ℝ)
  let model (n q : ℕ) (ξ z : ℂ) := (coeff q : ℂ) * spectrum n (window n) (z / ξ)
  let triples (n : ℕ) :=
    ((range n) ×ˢ (range n) ×ˢ (range n)).filter
      (fun p => p.1 + p.2.1 + p.2.2 = n)
  let prod3 (f : ℕ → ℝ) (p : ℕ × ℕ × ℕ) : ℝ := f p.1 * f p.2.1 * f p.2.2
  let corr (n : ℕ) (f : ℕ → ℝ) : ℝ := (∑ p ∈ triples n, prod3 f p) / (n:ℝ)^2
  let peaks (n : ℕ) := (centers n).biUnion (fun t => arc n t.2)
  let f (z : ℂ) := spectrum n (weighted n) z ^ 3
  let g (t : Σ _ : ℕ, ℂ) (z : ℂ) := model n t.1 t.2 z ^ 3
  have E : ∑ z ∈ grid n, f z = (corr n (weighted n):ℂ) := by
    have a : 0 < n := by omega
    simpa only [f,div_one,one_pow] using cubic a (weighted n) (wt_supp a) 1
  have M : (∑ t ∈ centers n, ∑ z ∈ grid n, g t z) =
      (∑ t ∈ centers n, ∑ z ∈ grid n \ arc n t.2, g t z) +
      (∑ t ∈ centers n, ∑ z ∈ arc n t.2, g t z) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    exact (sum_sdiff (filter_subset _ _)).symm
  have R : 0.015 ≤ (∑ t ∈ centers n, ∑ z ∈ grid n, g t z).re := full_model hn ho
  have A : (∑ t ∈ centers n, ∑ z ∈ grid n \ arc n t.2, g t z).re ≤ 0.00054 :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans (far_total hn))).2
  have B : -0.0012972 ≤ ((∑ z ∈ peaks n, f z) -
      ∑ t ∈ centers n, ∑ z ∈ arc n t.2, g t z).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans (major_cost h hn ho))).1
  have C : -0.012127 ≤ (∑ z ∈ grid n \ peaks n, f z).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans (minor_cost h m hn ho))).1
  rw [M,Complex.add_re] at R
  rw [Complex.sub_re] at B
  apply extract_triple hn
  change 0.001 < corr n (weighted n)
  rw [← Complex.ofReal_re (corr n (weighted n)),← E,← sum_sdiff (peaks_sub n),Complex.add_re]
  linarith only [A,B,C,R]

theorem main : H1 → H2 → OMA.R_oeis_a395056_R2.H2 := by
  intro h m
  right
  intro n hn ho
  obtain ⟨p,q,r,P,Q,R,a,b,c,s,x,y,z⟩ := balanced h m hn ho
  exact ⟨p,q,r,P,Q,R,a,b,c,s,by omega,by omega,by omega⟩

end
end OMA.R_oeis_a395056_R2_H2_R1
