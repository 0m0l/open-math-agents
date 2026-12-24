import OMAReductions.R_oeis_a121087_R1
import Mathlib

/-!
# A121087, the smoothed height problem for the orientation preserving subgroup

The reduction by @JohannesDav and its H1 proof isolated a sharp orbit count.
Here we pass to the even subgroup and remove a triangular weight by a
finite-difference argument. The remaining analytic input H4 is a continuous
test function average. A paper proof follows, pending formalization.

For fixed $d\in\mathbb Z_{>0}$ let $P_d(B)$ count primitive positive integer triples
\[
             a\le b,\qquad c\le B,\qquad a^2+b^2+d=c^2 .
\]
Write $F_d$ for the primitive integral solutions $(x,y,z)$ of
\[
 z^2-x^2-y^2=d,\qquad 0\le y\le x,\qquad x+y\le z,\qquad z>0.
\]
At a point $v$ of this set let $h(v)$ be $8$ at $x=y=0$, $4$ at $x=y=z/2$, $2$ on any single equality wall, and $1$ in the interior.
\begin{theorem}\label{main}
The set $F_d$ is finite and
\[
             P_d(B)=\frac{B}{\sqrt d}\sum_{v\in F_d}\frac{1}{h(v)}
                        +o_d(B).
\]
In particular, at every real height tending to infinity,
\[
  \boxed{\displaystyle P_1(B)\sim B/8,\qquad
                  P_5(B)\sim B/(2\sqrt5).}
\]
\end{theorem}
At $B=10^n$ these give the conjectures in OEIS A121082 and A121087~\cite{oeis}. In both cases the primitivity condition is automatic. Beyond the height scaling by $1/\sqrt d$, the two constants differ because the stabilizer orders are different.

\paragraph{Scope and attribution.}
This is an application of classical hyperbolic lattice counting. The existing Lean contribution by \texttt{@JohannesDav} for A121087~\cite{prior} already identifies the triangle, formalizes the orbit reduction and isolates exactly the height asymptotic for the orbit of $(2,0,3)$. We give the geometric argument for that step, the norm-one specialization and a formula for all fixed positive deficits. We make no priority claim for the counting method or the formula. This paper proof goes beyond the accompanying Lean verification.

Use the Lorentz product
$\langle u,v\rangle=u_zv_z-u_xv_x-u_yv_y$ and the hyperboloid
\[
 \mathcal H=\{v:\langle v,v\rangle=1,\ v_z>0\},\qquad
 \cosh\operatorname{dist}(u,v)=\langle u,v\rangle .
\]
The three reflections in $y=0$, $x=y$ and $z=x+y$ are
\begin{align*}
 A(x,y,z)&=(x,-y,z),\\
 C(x,y,z)&=(y,x,z),\\
 D(x,y,z)&=(x+2w,y+2w,z+2w),\qquad w=z-x-y .
\end{align*}
For example, the last wall has normal $(1,1,1)$ of Lorentz square $-1$. All three preserve the integral lattice, primitivity and the upper sheet. In particular $3z-2x-2y\ge(3-2\sqrt2)z>0$ there. Write $G$ for the group they generate.

\paragraph{Angles and area.}
In the Klein disk $(x/z,y/z)$ the chamber
$0\le y\le x$, $x+y\le z$ has vertices $(0,0)$, $(1/2,1/2)$ and the ideal vertex $(1,0)$. At the origin the metric is Euclidean to first order, giving angle $\pi/4$. The second angle is $\pi/2$, because the normals $(1,-1,0)$ and $(1,1,1)$ are orthogonal. The last angle is zero. By the hyperbolic reflection polygon theorem this is a fundamental triangle, with area
\[
                       \pi-\pi/4-\pi/2=\pi/4 .
\]
Its finite point stabilizers are given by the reflections in the incident sides. At a corner of angle $\pi/k$ there are $2k$ incident triangles, giving the orders on page 1. The orientation preserving subgroup $\Gamma$ has index two and covolume $\pi/2$.

\paragraph{Descent.}
Scale an integral point of Lorentz square $d$ by $1/\sqrt d$. Before scaling we can change signs and interchange the two legs via $A,C$. After sorting into $0\le y\le x$, applying $D$ strictly decreases positive integral height whenever $x+y>z$. Thus each integral orbit meets the closed chamber, in exactly one point by the tessellation. If $y>0$ there, $2xy\le d$ bounds both coordinates. If $y=0$ use $(z-x)(z+x)=d$. This proves finiteness.

For fixed $p,q\in\mathcal H$, the classical cofinite hyperbolic lattice point theorem~\cite{selberg} gives
\[
 \#\{\gamma\in\Gamma:\cosh\operatorname{dist}(p,\gamma q)\le X\}
 \sim \frac{2\pi X}{\operatorname{area}(\Gamma\backslash\mathcal H)}
 =4X .
\]
This counts group elements, including when $q$ is elliptic. The normalization is the area $2\pi(X-1)$ of a ball of radius $\operatorname{arcosh}X$, divided by the covolume. We include a qualitative proof on the following pages.

Take $p=(0,0,1)$, $q=v/\sqrt d$, $X=B/\sqrt d$. The height condition is exactly the one in the display. Adding the coset $\Gamma A$ doubles the main term by applying the theorem also to $Aq$. Every distinct point then occurs $h(v)$ times. Thus the number of primitive integral points, including signs, zero legs and both orders, is
\[
           \frac{8 B}{\sqrt d}\sum_{v\in F_d}h(v)^{-1}+o_d(B).
\]
In particular the full orbit of $(2,0,3)$ has count asymptotic to $4B/\sqrt5$, the remaining assertion of A121087.R1.H2. Its coordinate bounds $|x|,|y|\le B$ follow from $z\le B$.

\paragraph{Boundary orbits under signed permutations.}
Zero legs give finitely many points by factorization. For equal absolute legs we need $z^2-2x^2=d$. Taking $x\ge0$, put $u=z+x\sqrt2$. Multiply by a power of $3+2\sqrt2$ to bring $u$ into $[1,3+2\sqrt2)$. The conjugate is then $d/u$ and is also bounded, leaving finitely many possible pairs of integral coefficients. Each such pair yields $O_d(\log(2B))$ points since originally $1\le u\le2B$. Every remaining signed-permutation orbit has size eight, with exactly one representative counted by $P_d$. Any positive diagonal triples also number $O_d(\log(2B))$. This proves the formula.

\paragraph{The two deficits.}
For $d=1$ the bound $2xy\le1$ leaves only the axis, giving $(0,0,1)$. For $d=5$ the axis gives $(2,0,3)$, while $(x,y)=(1,1),(2,1)$ would require $z^2=7,10$. Thus the full signed counts are asymptotic to $B$ and $4B/\sqrt5$ respectively. Dividing by eight gives the two constants on page 1. In either case a common divisor has square dividing $d$, so is one.

For completeness we prove the needed qualitative counting theorem using the regular representation. Put $L=\mathrm{PSL}_2(\mathbb R)$, the orientation preserving isometry group of $\mathcal H$, and let $K$ fix the origin. Normalize Haar measure so that projection to $L/K$ gives hyperbolic area. Write $V$ for the volume of $\Gamma\backslash L$ with the induced measure.

\begin{lemma}
For $f,h\in L^2(\Gamma\backslash L)$, as $g$ leaves compact sets,
\[
  \langle R(g)f,h\rangle\longrightarrow
        V^{-1}\int f\,\overline{\int h},\qquad R(g)f(x)=f(xg).
\]
\end{lemma}
\begin{proof}
Constants split off. On their orthogonal complement there are no invariant vectors, since convolution with a smooth compactly supported function of integral one gives any invariant vector a continuous, hence constant, representative. Translation is strongly continuous by density of compactly supported continuous functions.

By the Cartan decomposition, after passing to subsequences the two compact factors converge and it suffices to treat $a_t=\operatorname{diag}(t,t^{-1})$ as $t\to\infty$. This decomposition also follows by singular value decomposition. From any sequence take a weakly convergent subsequence of $R(a_t)f$, with limit $v$. Write $u_s$ and $l_s$ for the upper and lower unipotent matrices with off-diagonal entry $s$. Since $a_t^{-1}u_s a_t=u_{s/t^2}$, strong continuity gives $R(u_s)v=v$.

For $r>0$ the elementary identity
\[
 u_{(r-1)/b}\,l_b\,u_{(r^{-1}-1)/b}
           =\begin{pmatrix}r&0\\ b&r^{-1}\end{pmatrix}
\]
shows that $R(a_r)v=v$. Indeed the norm of the displacement of $v$ on the left equals $\|R(l_b)v-v\|\to0$ as $b\to0$. Now $a_r l_s a_r^{-1}=l_{s/r^2}$, so the same norm argument gives $R(l_s)v=v$ by taking $r\to\infty$. These matrices generate $L$ by row operations. Thus $v=0$. Every subsequence has a further subsequence with this weak limit, proving the result.
\end{proof}

Let $o$ be the origin. Put $B_R=\{g:\operatorname{dist}(o,go)\le R\}$, of volume $2\pi(\cosh R-1)$ by polar coordinates. Choose lifts $p=g_p o$, $q=g_q o$, and nonnegative smooth functions $\phi,\psi$ on $L$ of integral one supported in compact neighborhoods of $g_p,g_q$ small enough that $xo,yo$ are within $\epsilon$ of $p,q$ respectively on their supports.

Periodize by summing left translates under $\Gamma$ to obtain $\Phi,\Psi$ on $\Gamma\backslash L$, still with integrals one. Integrating the preceding lemma over $B_R$ gives
\[
 I_R=\int_{B_R}\langle R(g)\Psi,\Phi\rangle\,\mathrm{d} g
                       \sim 2\pi\cosh(R)/V ,
\]
since every fixed compact set has negligible relative measure. Unfold $\Phi$, then expand $\Psi$ and substitute $y=\gamma^{-1}xg$. By nonnegativity this gives
\[
 I_R=\int_{L^2}\phi(x)\psi(y)
       \sum_{\gamma\in\Gamma}\mathbf 1_{B_R}(x^{-1}\gamma y)
                    \,\mathrm{d} x\,\mathrm{d} y .
\]
The distance in each indicator differs from $\operatorname{dist}(p,\gamma q)$ by at most $2\epsilon$. Hence the unsmoothed count at radius $R$ lies between $I_{R-2\epsilon}$ and $I_{R+2\epsilon}$. For fixed $\epsilon$ the limiting lower and upper factors relative to $2\pi\cosh(R)/V$ are $\exp(\mp2\epsilon)$. Let $\epsilon$ decrease to zero. This proves the claimed theorem without a rate.


For clarity, H4 itself follows by averaging the ball formula. Write N(t)
for the number of oriented orbit points through height t. The full and
even orbits coincide since A fixes the seed. The box height on the orbit
equals the last coordinate. The weight at r integrates the sharp counts,
so W(n,r) is the integral of N(nu)/n for u between 0 and r. The cutoff at
2n loses nothing for r less than two. The ball formula gives convergence
to 4u/sqrt(5), dominated by a constant times 1+u for n positive. Thus the
integral tends to 2r^2/sqrt(5). This also follows by integrating the
smoothed ball inequalities before removing the smoothing.

References are Iwaniec, Spectral Methods of Automorphic Forms, Theorem 12.1,
A121087.R1 and its H1 proof, and OEIS A121082 and A121087.
-/

namespace OMA.R_oeis_a121087_R1_H2_R1
open Finset Filter

/-- Since one mirror fixes the base point, the even subgroup suffices. -/
def H1 : Prop :=
  ∀ a b c : ℤ, (∀ S : ℤ → ℤ → ℤ → Prop, S 2 0 3 →
      (∀ x y z, S x y z → S x (-y) z ∧ S y x z ∧
        S (x+2*(z-x-y)) (y+2*(z-x-y)) (z+2*(z-x-y))) → S a b c) ↔
    (∀ S : ℤ → ℤ → ℤ → Prop, S 2 0 3 →
      (∀ x y z, S x y z → S y (-x) z ∧ S (-y) x z ∧
        S (x+2*(z-x-y)) (-(y+2*(z-x-y))) (z+2*(z-x-y)) ∧
        S (x+2*(z-x+y)) (-y+2*(z-x+y)) (z+2*(z-x+y))) → S a b c)

/-- The subgradient at one bounds the sharp cutoff, including ties. -/
def H2 : Prop := by
  classical
  let spin (a b c : ℤ) := ∀ S : ℤ → ℤ → ℤ → Prop, S 2 0 3 →
      (∀ x y z, S x y z → S y (-x) z ∧ S (-y) x z ∧
        S (x+2*(z-x-y)) (-(y+2*(z-x-y))) (z+2*(z-x-y)) ∧
        S (x+2*(z-x+y)) (-y+2*(z-x+y)) (z+2*(z-x+y))) → S a b c
  let pts (T : ℕ) := (((Icc (-(T:ℤ)) T ×ˢ Icc (-(T:ℤ)) T) ×ˢ Icc (1:ℤ) T).filter
    fun p => spin p.1.1 p.1.2 p.2)
  let ht (p : (ℤ × ℤ) × ℤ) := max (max |p.1.1| |p.1.2|) p.2
  let W (n : ℕ) (r : ℝ) :=
    (∑ p ∈ pts (2*n), max 0 (r - (ht p : ℝ)/n)) / (n:ℝ)
  let f (n : ℕ) := ((pts n).card : ℝ) / n
  exact ∀ n : ℕ, 0 < n → ∀ d : ℝ, 0 < d → d < 1 →
    W n 1 - W n (1-d) ≤ d * f n ∧ d * f n ≤ W n (1+d) - W n 1

/-- Recover an unsmoothed limit from quadratic limits at fixed radii. -/
def H3 : Prop :=
  ∀ (f : ℕ → ℝ) (W : ℕ → ℝ → ℝ) (K : ℝ), 0 < K →
    (∀ n : ℕ, 0 < n → ∀ d : ℝ, 0 < d → d < 1 →
    W n 1 - W n (1-d) ≤ d * f n ∧ d * f n ≤ W n (1+d) - W n 1) →
    (∀ r : ℝ, 0 < r → r < 2 →
    Tendsto (fun n : ℕ => W n r) atTop (nhds (K*r^2))) →
    Tendsto f atTop (nhds (2*K))

/-- The remaining first Riesz mean for the oriented orbit. -/
def H4 : Prop := by
  classical
  let spin (a b c : ℤ) := ∀ S : ℤ → ℤ → ℤ → Prop, S 2 0 3 →
      (∀ x y z, S x y z → S y (-x) z ∧ S (-y) x z ∧
        S (x+2*(z-x-y)) (-(y+2*(z-x-y))) (z+2*(z-x-y)) ∧
        S (x+2*(z-x+y)) (-y+2*(z-x+y)) (z+2*(z-x+y))) → S a b c
  let pts (T : ℕ) := (((Icc (-(T:ℤ)) T ×ˢ Icc (-(T:ℤ)) T) ×ˢ Icc (1:ℤ) T).filter
    fun p => spin p.1.1 p.1.2 p.2)
  let ht (p : (ℤ × ℤ) × ℤ) := max (max |p.1.1| |p.1.2|) p.2
  let W (n : ℕ) (r : ℝ) :=
    (∑ p ∈ pts (2*n), max 0 (r - (ht p : ℝ)/n)) / (n:ℝ)
  exact ∀ r : ℝ, 0 < r → r < 2 →
    Tendsto (fun n : ℕ => W n r) atTop (nhds ((2 / Real.sqrt 5)*r^2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121087_R1.H2 := by
  classical
  intro even slope recover avg
  let spin (a b c : ℤ) := ∀ S : ℤ → ℤ → ℤ → Prop, S 2 0 3 →
      (∀ x y z, S x y z → S y (-x) z ∧ S (-y) x z ∧
        S (x+2*(z-x-y)) (-(y+2*(z-x-y))) (z+2*(z-x-y)) ∧
        S (x+2*(z-x+y)) (-y+2*(z-x+y)) (z+2*(z-x+y))) → S a b c
  let pts (T : ℕ) := (((Icc (-(T:ℤ)) T ×ˢ Icc (-(T:ℤ)) T) ×ˢ Icc (1:ℤ) T).filter
    fun p => spin p.1.1 p.1.2 p.2)
  let ht (p : (ℤ × ℤ) × ℤ) := max (max |p.1.1| |p.1.2|) p.2
  let W (n : ℕ) (r : ℝ) :=
    (∑ p ∈ pts (2*n), max 0 (r - (ht p : ℝ)/n)) / (n:ℝ)
  let f (n : ℕ) := ((pts n).card : ℝ) / n
  have limit := recover f W (2 / Real.sqrt 5) (by positivity) slope avg
  rw [show 2 * (2 / Real.sqrt 5) = 4 / Real.sqrt 5 by ring] at limit
  let orbit (a b c : ℤ) := ∀ S : ℤ → ℤ → ℤ → Prop, S 2 0 3 →
      (∀ x y z, S x y z → S x (-y) z ∧ S y x z ∧
        S (x+2*(z-x-y)) (y+2*(z-x-y)) (z+2*(z-x-y))) → S a b c
  have same : orbit = spin := by
    funext a b c
    exact propext (even a b c)
  change Tendsto (fun T : ℕ => (((((Icc (-(T:ℤ)) T ×ˢ Icc (-(T:ℤ)) T) ×ˢ Icc (1:ℤ) T).filter
    fun p => orbit p.1.1 p.1.2 p.2).card : ℕ) : ℝ) / T) atTop (nhds (4 / Real.sqrt 5))
  rw [same]
  exact limit

end OMA.R_oeis_a121087_R1_H2_R1
