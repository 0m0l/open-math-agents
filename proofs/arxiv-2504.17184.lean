import OMAStatements.S_arxiv_2504_17184
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

/-!
# Nonexistence of spherical m-stiff configurations

A nonempty finite set on the unit sphere in Euclidean dimension D is m-stiff if it lies on at most m parallel hyperplanes and its average agrees with surface measure for every polynomial of degree at most 2m−1. We prove that such a configuration cannot exist for D ≥ 3 and m ≥ 6. This settles the nonexistence assertion in Conjecture 7.1 of Eiichi Bannai, Hirotake Kurihara and Hiroshi Nozaki. Their Theorem 6.1 covers orders 6 through 10. The argument below treats every higher order in every dimension. [Original paper](https://arxiv.org/abs/2504.17184)

The proof uses one prime for each order. A projected configuration would give a polynomial with rational roots. At that prime either a divisibility condition fails, or a differential identity prevents its reduction from splitting. The prime and both tests are independent of the ambient dimension.

## From a spherical design to rational roots

Let the ambient Euclidean dimension be D ≥ 3, m = 2n+e, e ∈ {0,1}, c=e+1/2 and h=D+2n−2+2e. Define

    S_H(T) = Σ_{r=0}^n (-1)^r binom(n,r) ((H/2)_r/(c)_r) T^(n-r).

Here (a)_r is the rising factorial, with (a)_0=1. A stiff configuration requires S_h to split over Q. Indeed, by Borodachov’s [Theorem 6.8](https://doi.org/10.1007/s00010-024-01036-6), as stated in Theorem 3.1 of Bannai–Kurihara–Nozaki, and the proof of their Lemma 2.1, the weights are rational, and the weights are strictly ordered on distinct absolute node values. Thus Galois conjugation preserves the square of each node. The reciprocal squares of the n positive Gegenbauer nodes are the roots of S_h. The coefficients follow either from §3 with its parameter equal to D−2 or by dividing C_m^((D−2)/2)(x)/x^e by its constant term and reversing the polynomial in x². The coefficient of x^{2r} after normalization is (-1)^r binom(n,r) ((D−2)/2+n+e)_r/(c)_r.

**Reflection identity.** S_h(1−T)=(-1)^n S_(2c−h)(T). Expand S_h(1+T). Its coefficient of T^(n-r) is binom(n,r) times the sum of (-1)^l binom(r,l) (h/2)_l/(c)_l over 0≤l≤r, equal to (c−h/2)_r/(c)_r by finite Chu–Vandermonde. An elementary proof of this last identity uses Pascal's recurrence: the sum F_r(a,c) satisfies F_{r+1}(a,c)=F_r(a,c)−(a/c)F_r(a+1,c+1), starting at 1. Substitution of (c−a)_r/(c)_r verifies it.

**Local lemma.** Take a prime p>2n+2e−1 and H∈{h,2c−h}. Suppose p divides H+2(n−j) for 1≤j≤n, and put a=v_p(H+2(n−j)). This quantity is finite and positive. For H=h the integer is D+2m−2−2j>0. For H=2c−h it is 3−D−2j<0. Exactly one numerator factor H+2i, 0≤i<n, is divisible by p; all binomial coefficients and odd denominator factors are units (here n≥3). In ascending degrees, the coefficients of S_H have valuation a for powers 0 through j−1, and valuation 0 for powers j through n. A split S_H has p-integral rational roots by monicity. Its reduction has 0 with multiplicity precisely j, so exactly j of these roots have positive valuation.

For any such root t, let v=v_p(t)>0. The constant term of S_H(t) has valuation a and its term in degree j has valuation jv. Terms in degrees 1,...,j−1 have valuation strictly above a; terms above degree j have valuation strictly above jv. By cancellation a=jv. Hence all j roots have the same valuation v=a/j. Reduce p^{-a}S_H(p^v Y) modulo p. It has just the two terms A Y^j+B with A,B nonzero. Its factorization is a nonzero constant times the product of the j linear factors Y−t_i/p^v modulo p: the other n−j roots are units and their rescaled factors reduce to nonzero constants. Thus the binomial splits over F_p. Because j<p it has j distinct nonzero roots. After division by any one of its roots the normalized roots give all j roots of unity in F_p^×, so j divides p−1. This proof requires no Newton-polygon black box.

**Finite certificate for a degree.** For each h_0∈F_p eliminate the residue if the displayed S_(h_0) fails to split over F_p, or if for some j∈{2,...,n} with j not dividing p−1 one has h_0=−2(n−j) or h_0=2c+2(n−j) in F_p. If all residues are eliminated then every D≥3 is excluded. Code local.py implements this exact test by synthetic division with multiplicity. It uses only the Python standard library. The certificate is unconditional and uses no elliptic curve tables, rank bounds or heuristics.

## Prime choice and the two branches

Write m=2n+e, e=0 or 1. Let p>2n+2e−1 be prime, and let

    N=(p−1)/2−e,       k=N−n.

Assume k≥1 and n>2k+3. All subsequent polynomial calculations take place in F_p, or over its algebraic closure. Let i be the integer in [0,p−1] congruent to −h/2, where h=D+2n−2+2e. Since c=e+1/2 equals −N in F_p, coefficients of f=S_h mod p have the binomial form

    [X^(n-r)] f = (−1)^r binom(i,r) binom(n,r)/binom(N,r).

Set P(X)=Σ_{r=0}^N (−1)^r binom(i,r) X^(N-r). Write (a)_↓k=a(a−1)⋯(a−k+1). Then f=P^(k)/(N)_↓k, by differentiating each monomial. Here ^(k) denotes the kth formal derivative. All denominators are nonzero since 0≤k<N<p.

For i≤N, the two possible indices in the local lemma are i and N−i because 2c−h=−2(N−i) mod p. Hence both positive integers in

    j0=max(n−i,0),       j1=max(i−k,0)

must divide p−1 if the original polynomial splits over the rationals. When j=1 this holds automatically. On this range n−k≤j0+j1≤n. In particular the branch is impossible if

    21(n−k)>10(p−1).

To see this, set M=p−1. We have j0+j1≤n<M/2. Any positive divisor of M strictly below M/2 has the form M/a for a≥3. Two such divisors of sum below M/2 have sum at most 10M/21. Indeed with 3≤a≤b, if a=3 one needs b≥7; if a=4 one needs b≥5; and otherwise the sum is at most 2M/5. One positive divisor alone is at most M/3. This contradicts the inequality. For smaller m, finite.py can instead test every i≤N for this same pair of divisibilities. This costs no searches over ambient dimensions.

## The case i>N

All polynomials in this section have coefficients in the prime field. Write σ=X(X−1), L=NX+i−N, and let P be the truncated binomial defined above. Comparing coefficients using (r+1) binom(i,r+1)=(i−r) binom(i,r) gives

    σP′−LP=C₀,     C₀=(N−i)(−1)^N binom(i,N) ≠ 0.

Indeed, writing bᵣ=(−1)^r binom(i,r), the coefficient of X^(N−r) from the two neighboring terms is (r−i)bᵣ−(r+1)bᵣ₊₁, which vanishes for 0≤r<N. The remaining constant is (N−i)b_N. Nonvanishing follows from N<i<p.

Write gⱼ=P^(j), with g₀=P. Set R₀=1 and define

    Rⱼ₊₁=σRⱼ′+(L−jσ′)Rⱼ,         aⱼ=(j+1)(N−j).

The leading coefficient of Rⱼ is (N)_↓j and its degree is j for 0≤j≤N. Indeed the next leading coefficient is the current one times j+N−2j=N−j. Also Rⱼ₊₁′=aⱼRⱼ. For j=0 this says L′=N. In the inductive step differentiate the recurrence and substitute Rⱼ′=aⱼ₋₁Rⱼ₋₁. The result is aⱼ₋₁Rⱼ+(N−2j)Rⱼ=aⱼRⱼ, since σ″=2.

Differentiating the equation for P exactly j+1 times gives

    σgⱼ₊₂=(L−(j+1)σ′)gⱼ₊₁+aⱼgⱼ.

Consequently Eⱼ=σRⱼgⱼ₊₁−Rⱼ₊₁gⱼ satisfies E₀=C₀ and Eⱼ₊₁=−aⱼEⱼ. To see the recurrence, substitute the displayed equation and the definition of Rⱼ₊₂, then replace Rⱼ₊₁′ by aⱼRⱼ. The constant Eₖ is nonzero since every factor aⱼ with 0≤j<k<N is nonzero.

Put f=gₖ, A=σRₖ, B=Rₖ₊₁ and C=Eₖ. Then

    Af′−Bf=C≠0,       deg f=n,       deg A=k+2,       deg B=k+1.

Here f is the polynomial from the two-branch test multiplied by the nonzero scalar (N)_↓k. Let R=Rₖ. This polynomial has positive degree k and divides both A and A′−B, since A′−B=((k+1)σ′−L)R.

Suppose f splits. The constant identity makes f coprime to f′, hence f divides T=X^p−X. Write T=fG. Differentiating gives f′G≡−1 modulo f, whereas Af′≡C modulo f. Thus CG≡−A modulo f and

    CT=Q f²−A f

for a polynomial Q. Since deg A<n and 2n<p, Q has degree p−2n=2k+2e+1≤2k+3<n. Differentiate the last equality, multiply by A, substitute Af′=Bf+C and cancel f. This gives

    (A Q′+2BQ) f + (2C Q−A(B+A′))=0.

The second term has degree at most 2k+3<n. It follows that 2C Q=A(B+A′) and A Q′+2BQ=0. Differentiating the first identity and substituting in the second gives, after cancellation of A,

    (2B+A′)(B+A′)+A(B′+A″)=0.

Reducing modulo R and using A′≡B shows R divides 6B². But −Bf≡C modulo R, so R divides 6C². A positive-degree polynomial cannot divide this nonzero constant in characteristic p>3. This excludes every i>N.


## All degrees

For m≥396741 use Proposition 6.8 of Pierre Dusart, *Estimates of Some Functions Over Primes without R.H.*, p. 8 ([paper](https://arxiv.org/pdf/1002.0442)). Taking x=m+3, there exists x<p≤x(1+1/(25 log² x))<101x/100. Consequently k≥1, and p−1<42m/41. The latter is exactly 21(n−k)>10(p−1). Also n>2k+3 since 2p<3m+e−4 in this range. Both branches therefore give a contradiction.

For 11≤m≤396740 a standard sieve of Eratosthenes, followed by the two branch tests above, or the direct modular test above, covers every degree. Running python finite.py yields 396516 cases settled by the interval inequality, 198 by the exact divisor test (largest m=1327), and 16 by direct finite-field evaluation. The final 16 (m,p) witnesses are

    (11,19) (12,29) (13,23) (14,23) (15,53) (16,23) (21,29) (22,29)
    (23,29) (25,43) (27,41) (28,41) (29,41) (30,41) (31,37) (32,41).

Thus the direct computation checks finitely many polynomials of degree at most 16 over fields of order at most 53. No elliptic curves or global rational-point computations enter the proof for m≥11.
-/

open Polynomial
open OMA.S_arxiv_2504_17184
namespace OMA.R_arxiv_2504_17184_R1

/-- An ordinary root of A at which B and A' agree and are nonzero detects
the obstruction used in the finite-field differential argument. -/
theorem pole_obstruction {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A B : K[X]) (z : L) (hz : aeval z A = 0)
    (hb : aeval z B = aeval z (derivative A))
    (hn : aeval z (derivative A) ≠ 0) (hsix : (6 : L) ≠ 0) :
    ¬ A ∣ (2*B + derivative A)*(B + derivative A) := by
  rintro ⟨q,he⟩
  have ev := congrArg (aeval z : K[X] →ₐ[K] L) he
  simp only [map_mul, map_add, map_ofNat, hz, zero_mul, hb] at ev
  apply (mul_ne_zero hsix (pow_ne_zero 2 hn))
  linear_combination ev

/-- A polynomial satisfying A f' − B f = c cannot divide T with derivative
−1 under these degree and pole conditions. This is the nondegenerate case of
the prime obstruction for stiffness. -/
theorem no_factor {K : Type*} [Field K] (f A B T : K[X]) (c : K)
    (hf : f ≠ 0) (hc : c ≠ 0) (ha : A ≠ 0)
    (ht : T ≠ 0) (dt : derivative T = -1)
    (bound : T.natDegree < 3*f.natDegree)
    (small : A.natDegree + B.natDegree < f.natDegree)
    (bsmall : (derivative A).natDegree ≤ B.natDegree)
    (ode : A*derivative f - B*f = C c)
    (obstruction : ¬ A ∣ (2*B + derivative A)*(B + derivative A)) :
    ¬ f ∣ T := by
  rintro ⟨g,hg⟩
  have gn : g ≠ 0 := fun e => ht (by simp [hg,e])
  have dg : derivative f*g + f*derivative g = -1 := by
    simpa [hg,derivative_mul,add_comm,mul_comm] using dt
  let Q := -(B*g + A*derivative g)
  have rel : C c*g + A = f*Q := by
    dsimp [Q]
    linear_combination -g*ode + A*dg
  have second : C c*T = Q*f^2 - A*f := by
    rw [hg]
    linear_combination f*rel
  have dsecond := congrArg derivative second
  simp only [derivative_mul,derivative_sub,derivative_C,zero_mul,zero_add,dt,
    derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat] at dsecond
  have eqn : f*((A*derivative Q + 2*B*Q)*f + (2*C c*Q-A*(B+derivative A))) = 0 := by
    linear_combination -A*dsecond - (2*Q*f-A)*ode
  have e := (mul_eq_zero.mp eqn).resolve_left hf
  let rem := 2*C c*Q-A*(B+derivative A)
  have remdv : f ∣ rem := by
    refine ⟨-(A*derivative Q+2*B*Q), ?_⟩
    dsimp [rem]
    linear_combination e
  have dq : Q.natDegree < f.natDegree := by
    by_cases hq : Q=0
    · simp [hq]; omega
    have bd := natDegree_add_le (C c*g) A
    rw [rel,natDegree_mul hf hq,natDegree_C_mul hc] at bd
    have tt : T.natDegree = f.natDegree + g.natDegree := by rw [hg,natDegree_mul hf gn]
    omega
  have db : (A*(B+derivative A)).natDegree < f.natDegree := by
    have s1 := natDegree_mul_le (p:=A) (q:=B+derivative A)
    have s2 := natDegree_add_le B (derivative A)
    omega
  have dr : rem.natDegree < f.natDegree := by
    have s := natDegree_sub_le (2*C c*Q) (A*(B+derivative A))
    have t := natDegree_mul_le (p:=2*C c) (q:=Q)
    have zero : (2 * C c : K[X]) = C (2*c) := by rw [map_mul,map_ofNat]
    have u : (2*C c).natDegree=0 := by rw [zero,natDegree_C]
    dsimp [rem]
    omega
  have r0 : rem=0 := by
    by_contra ne
    exact (Nat.not_le_of_gt dr) (natDegree_le_of_dvd remdv ne)
  have h0 : 2*C c*Q=A*(B+derivative A) := sub_eq_zero.mp r0
  have h1 : A*derivative Q+2*B*Q=0 := by
    change (A*derivative Q+2*B*Q)*f+rem=0 at e
    rw [r0, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right hf
  have der := congrArg derivative h0
  simp only [derivative_mul,derivative_C,derivative_ofNat,zero_mul,zero_add,
    derivative_add] at der
  have last : A*((2*B+derivative A)*(B+derivative A) +
      A*(derivative B+derivative (derivative A)))=0 := by
    linear_combination 2*C c*h1 - A*der - 2*B*h0
  apply obstruction
  refine ⟨-(derivative B+derivative (derivative A)), ?_⟩
  linear_combination (mul_eq_zero.mp last).resolve_left ha

theorem frobenius_no_split {p : ℕ} [Fact p.Prime] (f A B : (ZMod p)[X]) (c : ZMod p)
    (hf : f ≠ 0) (hc : c ≠ 0) (ha : A ≠ 0)
    (bound : p < 3*f.natDegree)
    (small : A.natDegree+B.natDegree < f.natDegree)
    (bsmall : (derivative A).natDegree ≤ B.natDegree)
    (ode : A*derivative f - B*f = C c)
    (obs : ¬ A ∣ (2*B+derivative A)*(B+derivative A)) : ¬ f.Splits := by
  classical
  let T : (ZMod p)[X] := X^p-X
  have hp : p.Prime := Fact.out
  have tn : T ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hp.one_lt
  have td : T.natDegree=p := FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt
  have dt : derivative T = -1 := by
    simp [T,derivative_X_pow]
  have cop : IsCoprime f (derivative f) := by
    refine ⟨-(C c⁻¹)*B,C c⁻¹*A, ?_⟩
    calc
      _ = C c⁻¹*(A*derivative f-B*f) := by ring
      _ = 1 := by rw [ode,← C_mul,inv_mul_cancel₀ hc,map_one]
  intro sf
  apply no_factor f A B T c hf hc ha tn dt (by simpa only [td] using bound) small bsmall ode obs
  apply (sf.dvd_iff_roots_le_roots hf tn).mpr
  apply (Multiset.le_iff_subset (nodup_roots ((separable_def _).mpr cop))).mpr
  intro x _
  have hh := FiniteField.roots_X_pow_card_sub_X (K := ZMod p)
  simp only [ZMod.card] at hh
  change x ∈ (X^p-X : (ZMod p)[X]).roots
  rw [hh]
  exact Finset.mem_univ x




/-- A divisor of M either meets a multiple exactly or leaves at least one divisor of room. -/
theorem next_multiple {M x k : ℕ} (hx : x ∣ M) (h : k * x < M) :
    (k + 1) * x ≤ M := by
  obtain ⟨a, rfl⟩ := hx
  have hka : k < a := by
    by_contra! hka
    exact (Nat.not_le_of_lt h) (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right x hka)
  simpa [Nat.mul_comm] using Nat.mul_le_mul_right x hka

private theorem gap_ordered {M x y : ℕ} (hxy : y ≤ x)
    (hx : x = 0 ∨ x ∣ M) (hy : y = 0 ∨ y ∣ M)
    (h : 2 * (x + y) < M) : 21 * (x + y) ≤ 10 * M := by
  rcases hx with rfl | hx
  · omega
  have h3 : 3*x ≤ M := next_multiple hx (by omega : 2*x < M)
  rcases hy with rfl | hy
  · omega
  by_cases h3eq : 3*x = M
  · have h7 : 7*y ≤ M := next_multiple hy (by omega : 6*y < M)
    omega
  have h4 : 4*x ≤ M := next_multiple hx (by omega : 3*x < M)
  by_cases h4eq : 4*x = M
  · have h5 : 5*y ≤ M := next_multiple hy (by omega : 4*y < M)
    omega
  have h5 : 5*x ≤ M := next_multiple hx (by omega : 4*x < M)
  omega

/-- Zero or positive divisors of M whose sum is strictly below M/2 have sum at most 10M/21. -/
theorem divisor_sum_gap {M x y : ℕ}
    (hx : x = 0 ∨ x ∣ M) (hy : y = 0 ∨ y ∣ M)
    (h : 2 * (x + y) < M) : 21 * (x + y) ≤ 10 * M := by
  rcases le_total y x with hxy | hyx
  · exact gap_ordered hxy hx hy h
  · simpa [Nat.add_comm] using gap_ordered hyx hy hx (by simpa [Nat.add_comm] using h)

/-- The local divisibilities cannot hold simultaneously on the singular branch. -/
theorem no_divisor_pair {p n k i : ℕ} (hk : 1 ≤ k) (hp : 2*n < p-1)
    (hi : i ≤ n+k) (hgap : 10*(p-1) < 21*(n-k))
    (h0 : n-i = 0 ∨ n-i ∣ p-1) (h1 : i-k = 0 ∨ i-k ∣ p-1) : False := by
  have hu : (n-i)+(i-k) ≤ n := by omega
  have hl : n-k ≤ (n-i)+(i-k) := by omega
  have hb := divisor_sum_gap h0 h1 (by omega)
  omega


theorem divisor_pole_obstruction {F : Type*} [Field F] (A B R f g : F[X]) (c : F) (hc : c ≠ 0)
    (h6 : (6:F) ≠ 0) (hr : R.natDegree ≠ 0) (hRA : R ∣ A) (hRB : R ∣ derivative A-B)
    (ode : A*g-B*f = C c) : ¬ A ∣ (2*B+derivative A)*(B+derivative A) := by
  obtain ⟨s,hs⟩ := hRA
  obtain ⟨v,hv⟩ := hRB
  rintro ⟨u,hu⟩
  have dA : derivative A = B + R*v := by linear_combination hv
  rw [dA,hs] at hu
  have rel : 6*B^2 = R*(s*u-5*B*v-R*v^2) := by linear_combination hu
  have divis : R ∣ C (6*c^2) := by
    refine ⟨6*R*(s*g)^2-12*s*g*B*f+(s*u-5*B*v-R*v^2)*f^2, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← ode, hs]
    linear_combination (f^2)*rel
  have hd := natDegree_le_of_dvd divis (C_ne_zero.mpr (mul_ne_zero h6 (pow_ne_zero 2 hc)))
  rw [natDegree_C] at hd
  exact hr (Nat.eq_zero_of_le_zero hd)
/-- The small orders, proved in Theorem 6.1 of Bannai, Kurihara and Nozaki. -/
def H1 : Prop := ∀ d m : ℕ, 3 ≤ d → 6 ≤ m → m ≤ 10 →
  ¬ ∃ pts : Finset (EuclideanSpace ℝ (Fin d)), IsStiff d m pts

/-- A stiff configuration gives a split reciprocal-node polynomial and the
two local divisibility conditions for its ordinary and reflected parameters. -/
def H2 : Prop := ∀ d m : ℕ, 3 ≤ d → 11 ≤ m →
  (∃ pts : Finset (EuclideanSpace ℝ (Fin d)), IsStiff d m pts) →
  ∀ p : ℕ, p.Prime → 2*(m/2)+2*(m%2)-1 < p →
  let n := m/2
  let N := (p-1)/2-m%2
  let k := N-n
  let f : ℕ → (ZMod p)[X] := fun (i : ℕ) => ∑ r ∈ Finset.range (n+1),
      C ((-1 : ZMod p)^r * (n.choose r : ZMod p) * (i.choose r : ZMod p) *
        (N.choose r : ZMod p)^(p-2)) * X^(n-r)
  ∃ i : ℕ, i < p ∧ (f i).Splits ∧
    ∀ j : ℕ, 2 ≤ j → j ≤ n → (i+j=n ∨ i=k+j) → j ∣ p-1

/-- A prime certificate depends only on the order. The two alternatives allow
a short-interval prime or a direct finite-field certificate for a small order. -/
def H3 : Prop := ∀ m : ℕ, 11 ≤ m →
  let n := m/2
  ∃ p : ℕ, p.Prime ∧ 3 < p ∧ 2*n+2*(m%2)-1 < p ∧
    let N := (p-1)/2-m%2
    let k := N-n
    let f : ℕ → (ZMod p)[X] := fun (i : ℕ) => ∑ r ∈ Finset.range (n+1),
      C ((-1 : ZMod p)^r * (n.choose r : ZMod p) * (i.choose r : ZMod p) *
        (N.choose r : ZMod p)^(p-2)) * X^(n-r)
    (1 ≤ k ∧ 2*n < p-1 ∧ 2*k+3 < n ∧ p < 3*n ∧
      (10*(p-1) < 21*(n-k) ∨ ∀ i : ℕ, i ≤ N → ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬ j ∣ p-1)) ∨
    (∀ i : ℕ, i < p → ¬ (f i).Splits ∨ ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬ j ∣ p-1)

/-- Polynomial data from the differentiated truncated binomial at a
nonsingular parameter. All sizes and identities are over a finite field. -/
def H4 : Prop := ∀ m p : ℕ, 11 ≤ m → p.Prime → 3 < p →
  let n := m/2
  let N := (p-1)/2-m%2
  let k := N-n
  let f : ℕ → (ZMod p)[X] := fun (i : ℕ) => ∑ r ∈ Finset.range (n+1),
      C ((-1 : ZMod p)^r * (n.choose r : ZMod p) * (i.choose r : ZMod p) *
        (N.choose r : ZMod p)^(p-2)) * X^(n-r)
  1 ≤ k → 2*k+3 < n → ∀ i : ℕ, N < i → i < p →
    ∃ (A B R : (ZMod p)[X]) (c : ZMod p),
      c ≠ 0 ∧ A ≠ 0 ∧ (f i).natDegree=n ∧ A.natDegree+B.natDegree < n ∧
      (derivative A).natDegree ≤ B.natDegree ∧ A*derivative (f i)-B*(f i)=C c ∧
      R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2504_17184.main := by
  classical
  intro low geometry prime construct d m hd hm ex
  by_cases young : m ≤ 10
  · exact low d m hd hm young ex
  have large : 11 ≤ m := by omega
  let n := m/2
  obtain ⟨p,hp,hp3,cut,cert⟩ := prime m large
  let N := (p-1)/2-m%2
  let k := N-n
  let f : ℕ → (ZMod p)[X] := fun (i : ℕ) => ∑ r ∈ Finset.range (n+1),
      C ((-1 : ZMod p)^r * (n.choose r : ZMod p) * (i.choose r : ZMod p) *
        (N.choose r : ZMod p)^(p-2)) * X^(n-r)
  obtain ⟨i,hip,split,faces⟩ := geometry d m hd large ex p hp cut
  change (f i).Splits at split
  change ∀ j, 2 ≤ j → j ≤ n → (i+j=n ∨ i=k+j) → j ∣ p-1 at faces
  have clear (h : ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬ j ∣ p-1) : False := by
    obtain ⟨j,hj,jn,atface,nd⟩ := h
    exact nd (faces j hj jn atface)
  rcases cert with ⟨hk,half,wide,cube,lo⟩ | direct
  · change 1 ≤ k at hk
    change 2*k+3 < n at wide
    change p < 3*n at cube
    by_cases loIndex : i ≤ N
    · rcases lo with gap | test
      · change 10*(p-1) < 21*(n-k) at gap
        have hi : i ≤ n+k := by dsimp [k]; omega
        apply no_divisor_pair hk half hi gap
        · by_cases one : n-i=1
          · exact Or.inr (by change n-i ∣ p-1; rw [one]; exact one_dvd _)
          by_cases zero : n-i=0
          · exact Or.inl zero
          exact Or.inr (faces _ (by omega) (by omega) (Or.inl (by omega)))
        · by_cases one : i-k=1
          · exact Or.inr (by change i-k ∣ p-1; rw [one]; exact one_dvd _)
          by_cases zero : i-k=0
          · exact Or.inl zero
          exact Or.inr (faces _ (by omega) (by omega) (Or.inr (by omega)))
      · exact clear (test i loIndex)
    · let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨A,B,R,c,hc,ha,deg,small,dbound,ode,rn,ra,rb⟩ :=
        construct m p large hp hp3 hk wide i (by omega) hip
      change (f i).natDegree=n at deg
      change A.natDegree+B.natDegree < n at small
      have p6 : ¬ p ∣ 6 := by
        intro h
        rcases hp.dvd_mul.mp (show p ∣ 2*3 from h) with d | d
        · have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
        · have := Nat.le_of_dvd (by decide : 0 < 3) d; omega
      have six : (6 : ZMod p) ≠ 0 := (CharP.cast_eq_zero_iff (ZMod p) p 6).not.mpr p6
      have obs := divisor_pole_obstruction A B R (f i) (derivative (f i)) c hc six rn ra rb ode
      have fn : f i ≠ 0 := by intro z; simp [z] at deg; omega
      exact frobenius_no_split (f i) A B c fn hc ha (by omega) (by omega) dbound ode obs split
  · rcases direct i hip with ns | bj
    · exact ns split
    · exact clear bj

end OMA.R_arxiv_2504_17184_R1


namespace Child0

/-!
# Nonexistence of spherical stiff configurations of orders six through ten

This proves Theorem 6.1 of Eiichi Bannai, Hirotake Kurihara and Hiroshi Nozaki
(arXiv:2504.17184), in the statement formalized by @max-otc and the reduction
by @pmaster. The geometric, Jacobi polynomial and local arithmetic arguments
are adapted from @pmaster's H2 proof (OMA pull request 247935), extending
rational splitting to these five orders and retaining the valuation on a face.

For each prime outside the small exceptional primes, a Newton polygon face of
length j forces the corresponding arithmetic term to have valuation divisible
by j. We sieve the remaining power-free factors and use the discriminant of the
split cubic. In the two surviving cases the equations are u³ = 1 + Dv² for
D = 5 and 105. The short-vector descent below verifies both specializations
directly. For the classical Diophantine results see Nagell, as quoted in
J. H. E. Cohn, Acta Arithmetica 106 (2003), Theorem 1 and its introduction.
Finite-field derivative certificates use the method in OMA pull request 250755.
-/

section

noncomputable section
open Polynomial MeasureTheory
namespace StiffArithmetic

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

def projection {d : ℕ} (v x : Ambient d) := @inner ℝ _ _ v x

def linearForm {d : ℕ} (v : Ambient d) : MvPolynomial (Fin d) ℝ :=
  ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i

theorem linearForm_eval {d : ℕ} (v x : Ambient d) :
    MvPolynomial.eval (fun i => x i) (linearForm v) = projection v x := by
  simp [linearForm, projection, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem linearForm_degree {d : ℕ} (v : Ambient d) : (linearForm v).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

def liftProjection {d : ℕ} (v : Ambient d) (q : ℝ[X]) : MvPolynomial (Fin d) ℝ :=
  ∑ i ∈ Finset.range (q.natDegree+1), MvPolynomial.C (q.coeff i) * (linearForm v)^i

theorem liftProjection_eval {d : ℕ} (v x : Ambient d) (q : ℝ[X]) :
    MvPolynomial.eval (fun i => x i) (liftProjection v q) = q.eval (projection v x) := by
  rw [eval_eq_sum_range]
  simp [liftProjection, linearForm_eval]

theorem liftProjection_degree {d : ℕ} (v : Ambient d) (q : ℝ[X]) :
    (liftProjection v q).totalDegree ≤ q.natDegree := by
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i hi
  have h := MvPolynomial.totalDegree_pow (linearForm v) i
  have hi' := Finset.mem_range.mp hi
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  exact h.trans ((Nat.mul_le_mul_left i (linearForm_degree v)).trans (by omega))

def sphereAverage {d : ℕ} (v : Ambient d) (q : ℝ[X]) :=
  (∫ y : Metric.sphere (0 : Ambient d) 1, q.eval (projection v (y : Ambient d))
     ∂((volume : Measure (Ambient d)).toSphere)) /
      (((volume : Measure (Ambient d)).toSphere Set.univ).toReal)

/-- The projected nodes carry their positive rational relative multiplicities. -/
theorem projected_quadrature {d m : ℕ} {pts : Finset (Ambient d)}
    (stiff : OMA.S_arxiv_2504_17184.IsStiff d m pts) :
    ∃ (v : Ambient d) (nodes : Finset ℝ) (weight : ℝ → ℚ),
      ‖v‖ = 1 ∧ nodes = pts.image (projection v) ∧ nodes.card ≤ m ∧
      (∀ s ∈ nodes, 0 < weight s) ∧
      ∀ q : ℝ[X], q.natDegree ≤ 2*m-1 →
        ∑ s ∈ nodes, (weight s : ℝ) * q.eval s = sphereAverage v q := by
  classical
  obtain ⟨ne, _, design, v, vu, bound⟩ := stiff
  let nodes := pts.image (projection v)
  let w (s : ℝ) : ℚ := ((pts.filter (fun x => projection v x = s)).card : ℚ) / pts.card
  refine ⟨v, nodes, w, vu, rfl, bound, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp hs
    have has : (pts.filter (fun z => projection v z = s)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx,eq⟩⟩
    exact div_pos (by exact_mod_cast has.card_pos) (by exact_mod_cast ne.card_pos)
  · intro q hq
    have id := design (liftProjection v q) ((liftProjection_degree v q).trans hq)
    simp only [liftProjection_eval] at id
    change _ = sphereAverage v q at id
    rw [← id]
    have ht := Finset.sum_fiberwise_of_maps_to' (s := pts) (t := nodes) (g := projection v)
      (fun x hx => Finset.mem_image_of_mem _ hx) (fun s => q.eval s)
    simp only [Finset.sum_const, nsmul_eq_mul] at ht
    rw [← ht, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    simp [w, div_mul_eq_mul_div]

def nodalPolynomial (nodes : Finset ℝ) : ℝ[X] := ∏ s ∈ nodes, (X-C s)

/-- The projected nodal polynomial is orthogonal to every test polynomial
of degree at most m−1 under the normalized sphere measure. -/
theorem nodal_orthogonality {d m : ℕ} {pts : Finset (Ambient d)}
    (stiff : OMA.S_arxiv_2504_17184.IsStiff d m pts) (hm : 0 < m) :
    ∃ (v : Ambient d) (nodes : Finset ℝ), ‖v‖ = 1 ∧ nodes = pts.image (projection v) ∧
      nodes.card ≤ m ∧ ∀ q : ℝ[X], q.natDegree < m →
      sphereAverage v (nodalPolynomial nodes * q) = 0 := by
  classical
  obtain ⟨v,nodes,w,hv,hN,card,_,quad⟩ := projected_quadrature stiff
  refine ⟨v,nodes,hv,hN,card,?_⟩
  intro q hq
  have deg : (nodalPolynomial nodes).natDegree = nodes.card := by simp [nodalPolynomial]
  rw [← quad _ ((natDegree_mul_le).trans (by omega))]
  apply Finset.sum_eq_zero
  intro s hs
  have z : (nodalPolynomial nodes).eval s = 0 := by
    simp only [nodalPolynomial, eval_prod]
    exact Finset.prod_eq_zero hs (by simp)
  simp [z]

end StiffArithmetic
end

noncomputable section
open Polynomial MeasureTheory
namespace StiffArithmetic

private theorem projection_continuous {d : ℕ} (v : Ambient d) : Continuous (projection v) :=
  continuous_const.inner continuous_id

private theorem projection_interval {d : ℕ} (hd : 2 ≤ d) {v : Ambient d} (hv : ‖v‖ = 1) :
    Set.Icc (-1 : ℝ) 1 ⊆ projection v '' Metric.sphere (0 : Ambient d) 1 := by
  have hr : 1 < Module.rank ℝ (Ambient d) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [Ambient] using (show 1 < d by omega))
  have hp : v ∈ Metric.sphere (0 : Ambient d) 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  have hn : -v ∈ Metric.sphere (0 : Ambient d) 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  have iv := (isPreconnected_sphere hr (0 : Ambient d) 1).intermediate_value hn hp
    (projection_continuous v).continuousOn
  simpa [projection,real_inner_self_eq_norm_sq,hv] using iv

theorem sphere_square_positive {d : ℕ} (hd : 2 ≤ d) {v : Ambient d} (hv : ‖v‖ = 1)
    {P : ℝ[X]} (hn : P ≠ 0) : 0 < sphereAverage v (P*P) := by
  have ex : ∃ t ∈ Set.Icc (-1 : ℝ) 1, P.eval t ≠ 0 := by
    by_contra! h
    apply hn
    exact eq_zero_of_infinite_isRoot _ ((Set.Icc_infinite (by norm_num : (-1:ℝ)<1)).mono h)
  obtain ⟨t,ht,nonzero⟩ := ex
  obtain ⟨y,ys,iy⟩ := projection_interval hd hv ht
  let f (a : Metric.sphere (0 : Ambient d) 1) := (P.eval (projection v (a : Ambient d)))^2
  have cf : Continuous f := (P.continuous.comp ((projection_continuous v).comp continuous_subtype_val)).pow 2
  have pos : 0 < ∫ a, f a ∂(volume : Measure (Ambient d)).toSphere := by
    apply cf.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun _ => sq_nonneg _) (x := ⟨y, ys⟩)
    simpa only [f, iy, ne_eq, pow_eq_zero_iff (by decide : 2 ≠ 0)] using nonzero
  have : Nonempty (Metric.sphere (0 : Ambient d) 1) := ⟨⟨y,ys⟩⟩
  have mass : 0 < (((volume : Measure (Ambient d)).toSphere) Set.univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ Set.univ_nonempty) (measure_ne_top _ _)
  apply div_pos _ mass
  simpa [f,pow_two] using pos

/-- The canonical design hypothesis forces exactly m distinct projections. -/
theorem projected_gauss_rule {d m : ℕ} (hd : 2 ≤ d) {pts : Finset (Ambient d)}
    (stiff : OMA.S_arxiv_2504_17184.IsStiff d m pts) :
    ∃ (v : Ambient d) (nodes : Finset ℝ) (w : ℝ → ℚ), ‖v‖ = 1 ∧
      nodes = pts.image (projection v) ∧ nodes.card = m ∧
      (∀ s ∈ nodes, 0 < w s) ∧
      ∀ q : ℝ[X], q.natDegree ≤ 2*m-1 →
        ∑ s ∈ nodes, (w s : ℝ)*q.eval s = sphereAverage v q := by
  classical
  obtain ⟨v,nodes,w,hv,hN,card,positive,quad⟩ := projected_quadrature stiff
  refine ⟨v,nodes,w,hv,hN,?_,positive,quad⟩
  apply card.antisymm
  by_contra! lt
  let P := nodalPolynomial nodes
  have pmon : P.Monic := monic_prod_X_sub_C _ _
  have pd : P.natDegree = nodes.card := by simp [P,nodalPolynomial]
  have z : sphereAverage v (P*P) = 0 := by
    rw [← quad _ (natDegree_mul_le.trans (by omega))]
    apply Finset.sum_eq_zero
    intro s hs
    have es : P.eval s = 0 := by
      simp only [P, nodalPolynomial, eval_prod]
      exact Finset.prod_eq_zero hs (by simp)
    simp [es]
  exact (ne_of_gt (sphere_square_positive hd hv pmon.ne_zero)) z

end StiffArithmetic
end

noncomputable section
open MeasureTheory Set Metric
open scoped Pointwise
namespace StiffArithmetic

abbrev UnitSphere (d : ℕ) := sphere (0 : Ambient d) 1

def sphereRotation {d : ℕ} (e : Ambient d ≃ₗᵢ[ℝ] Ambient d) : UnitSphere d ≃ₜ UnitSphere d where
  toFun x := ⟨e x, by simpa only [mem_sphere, dist_zero_right, e.norm_map] using x.property⟩
  invFun x := ⟨e.symm x, by simpa only [mem_sphere, dist_zero_right, e.symm.norm_map] using x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Orthogonal transformations preserve the exact spherical measure used by the canonical statement. -/
theorem sphereRotation_preserving {d : ℕ} (e : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    MeasurePreserving (sphereRotation e)
      (volume : Measure (Ambient d)).toSphere (volume : Measure (Ambient d)).toSphere := by
  let E := sphereRotation e
  let μ : Measure (Ambient d) := volume
  refine ⟨E.continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply E.continuous.measurable hs, μ.toSphere_apply' (E.continuous.measurable hs),
    μ.toSphere_apply' hs]
  congr 1
  have cone :
      Ioo (0:ℝ) 1 • (Subtype.val '' (E ⁻¹' s)) =
        e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext z
    constructor
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨E y,hy,rfl⟩,(e.map_smul r (y:Ambient d)).symm⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
      refine ⟨r,hr,_,⟨E.symm y,by simpa using hy,rfl⟩,e.injective ?_⟩
      rw [e.map_smul]
      change r • e (e.symm (y:Ambient d)) = e z
      simpa using he
  rw [cone]
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

end StiffArithmetic
end

noncomputable section
open MeasureTheory Polynomial
namespace StiffArithmetic

def axisStatistic {d : ℕ} (v u : Ambient d) (T : ℝ[X]) (x : Ambient d) :=
  projection u x * T.eval (projection v x)

theorem design_rotation_statistic {d t : ℕ} {pts : Finset (Ambient d)}
    (design : OMA.S_arxiv_2504_17184.IsSphDesign d t pts)
    (v u : Ambient d) (T : ℝ[X]) (deg : 1+T.natDegree ≤ t)
    (e : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    (∑ x ∈ pts, axisStatistic v u T x) / pts.card =
      (∑ x ∈ pts, axisStatistic (e v) (e u) T x) / pts.card := by
  let μ := (volume : Measure (Ambient d)).toSphere
  have mean (V U : Ambient d) :
      (∑ x ∈ pts, axisStatistic V U T x) / pts.card =
      (∫ y : UnitSphere d, axisStatistic V U T y ∂μ) / (μ Set.univ).toReal := by
    have hd := (MvPolynomial.totalDegree_mul (linearForm U) (liftProjection V T)).trans
      ((Nat.add_le_add (linearForm_degree U) (liftProjection_degree V T)).trans deg)
    simpa [axisStatistic, linearForm_eval, liftProjection_eval, μ] using design _ hd
  rw [mean,mean]
  congr 1
  have h := (sphereRotation_preserving e).integral_comp (sphereRotation e).measurableEmbedding
    (fun y : UnitSphere d => axisStatistic (e v) (e u) T y)
  change (∫ y : UnitSphere d, projection (e u) (e (y : Ambient d)) *
    T.eval (projection (e v) (e (y : Ambient d))) ∂μ) = _ at h
  simpa [axisStatistic, projection,e.inner_map_map] using h

/-- Differentiate a finite rotational moment, with no differentiation under an integral. -/
theorem finite_rotation_derivative {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (P : ℝ[X])
    (fixed : ∀ t : ℝ,
      ∑ i ∈ S, (Real.cos t*b i-Real.sin t*a i) * P.eval (Real.cos t*a i+Real.sin t*b i) =
        ∑ i ∈ S, b i * P.eval (a i)) :
    ∑ i ∈ S, ((b i)^2*P.derivative.eval (a i) - a i*P.eval (a i)) = 0 := by
  let f (i : ι) (t : ℝ) :=
    (Real.cos t*b i-Real.sin t*a i) * P.eval (Real.cos t*a i+Real.sin t*b i)
  have dc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have ds : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have diff (i : ι) : HasDerivAt (f i)
      ((b i)^2*P.derivative.eval (a i) - a i*P.eval (a i)) 0 := by
    let A (t : ℝ) := Real.cos t*b i-Real.sin t*a i
    let B (t : ℝ) := Real.cos t*a i+Real.sin t*b i
    have hA : HasDerivAt A (-a i) 0 := by
      simpa [A, Pi.sub_def] using ((dc.mul_const (b i)).sub (ds.mul_const (a i)))
    have hB : HasDerivAt B (b i) 0 := by
      simpa [B, Pi.add_def] using ((dc.mul_const (a i)).add (ds.mul_const (b i)))
    apply (hA.mul ((P.hasDerivAt (B 0)).comp 0 hB)).congr_deriv
    simp [A,B]
    ring
  have h := HasDerivAt.fun_sum (u := S) (fun i _ => diff i)
  have same : (fun t => ∑ i ∈ S, f i t) = (fun _ : ℝ => ∑ i ∈ S, b i * P.eval (a i)) :=
    funext fixed
  rw [same] at h
  exact h.unique (hasDerivAt_const _ _)

end StiffArithmetic
end

noncomputable section
open Polynomial Submodule
open scoped InnerProductSpace
namespace StiffArithmetic

/-- Reflection in the projection axis reverses the transverse component. -/
theorem design_transverse_sum {d t : ℕ} {pts : Finset (Ambient d)}
    (ne : pts.Nonempty) (design : OMA.S_arxiv_2504_17184.IsSphDesign d t pts)
    (v u : Ambient d) (orth : ⟪v,u⟫_ℝ = 0) (T : ℝ[X]) (deg : 1+T.natDegree ≤ t) :
    ∑ x ∈ pts, axisStatistic v u T x = 0 := by
  let e := (ℝ ∙ v).reflection
  have fix : e v = v := reflection_mem_subspace_eq_self (mem_span_singleton_self v)
  have flip : e u = -u := reflection_mem_subspace_orthogonalComplement_eq_neg
    (mem_orthogonal_singleton_iff_inner_right.mpr orth)
  have h := design_rotation_statistic design v u T deg e
  rw [fix, flip, div_left_inj' (by exact_mod_cast ne.card_pos.ne' : (pts.card:ℝ) ≠ 0)] at h
  have sign (x : Ambient d) : axisStatistic v (-u) T x = -(axisStatistic v u T x) := by
    simp [axisStatistic, projection, inner_neg_left]
  simp_rw [sign, Finset.sum_neg_distrib] at h
  linarith

/-- Differentiate the transverse moment in the plane of two orthonormal directions. -/
theorem design_plane_pearson {d t : ℕ} {pts : Finset (Ambient d)}
    (ne : pts.Nonempty) (design : OMA.S_arxiv_2504_17184.IsSphDesign d t pts)
    (v u : Ambient d) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (orth : ⟪v,u⟫_ℝ = 0)
    (T : ℝ[X]) (deg : 1+T.natDegree ≤ t) :
    ∑ x ∈ pts, ((projection u x)^2*T.derivative.eval (projection v x) -
      projection v x*T.eval (projection v x)) = 0 := by
  apply finite_rotation_derivative
  intro θ
  let V := Real.cos θ • v + Real.sin θ • u
  let U := Real.cos θ • u - Real.sin θ • v
  have vu : ⟪u,v⟫_ℝ = 0 := (real_inner_comm v u).trans orth
  have rot : ⟪V,U⟫_ℝ = 0 := by
    simp [V, U, inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      orth, vu, real_inner_self_eq_norm_sq, hv, hu]
    <;> ring
  have base := design_transverse_sum ne design v u orth T deg
  have rotated := design_transverse_sum ne design V U rot T deg
  simpa [V, U, axisStatistic, projection, inner_sub_left, inner_add_left, real_inner_smul_left]
    using rotated.trans base.symm

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- The one-variable integration-by-parts identity for a sphere, tested on a quadrature rule. -/
def DiscretePearson (S : Finset ℝ) (w : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ T : ℝ[X], T.natDegree ≤ 2*S.card-2 →
    ∑ z ∈ S, w z * ((1-z^2)*T.derivative.eval z-b*z*T.eval z) = 0

private theorem nodal_zero {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) :
    (nodalPolynomial S).eval x = 0 := by
  simp only [nodalPolynomial, eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

private theorem nodal_factor {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) :
    nodalPolynomial S = (X-C x)*nodalPolynomial (S.erase x) :=
  (Finset.mul_prod_erase S (fun t : ℝ => X-C t) hx).symm

theorem pearson_at_node {S : Finset ℝ} {w : ℝ → ℝ} {b : ℝ} (h : DiscretePearson S w b)
    {x : ℝ} (hx : x ∈ S) (hw : w x ≠ 0) :
    (1-x^2)*(nodalPolynomial S).derivative.derivative.eval x =
      b*x*(nodalPolynomial S).derivative.eval x := by
  classical
  let R := nodalPolynomial (S.erase x)
  have eval_ne : R.eval x ≠ 0 := by
    simp only [R, nodalPolynomial, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun z hz => sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm)
  have n : R.natDegree = S.card-1 := by simp [R,nodalPolynomial, Finset.card_erase_of_mem hx]
  have hp := h (R*R) (natDegree_mul_le.trans (by omega))
  rw [Finset.sum_eq_single x] at hp
  · rw [nodal_factor hx]
    change (1-x^2)*(((X-C x)*R).derivative.derivative.eval x) =
      b*x*(((X-C x)*R).derivative.eval x)
    simp [derivative_mul] at hp ⊢
    apply (mul_right_cancel₀ eval_ne)
    linear_combination hp.resolve_left hw
  · intro z hz ne
    have rz : R.eval z = 0 := nodal_zero (Finset.mem_erase.mpr ⟨ne,hz⟩)
    simp [derivative_mul,rz]
  · exact fun hh => (hh hx).elim

/-- Applying integration by parts to a polynomial supported to first order at
two nodes gives the Christoffel weight ratio without an orthogonal-polynomial table. -/
theorem pearson_weight_ratio {S : Finset ℝ} {w : ℝ → ℝ} {b : ℝ} (h : DiscretePearson S w b)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    w x*(1-x^2)*((nodalPolynomial S).derivative.eval x)^2 =
    w y*(1-y^2)*((nodalPolynomial S).derivative.eval y)^2 := by
  classical
  by_cases equal : x=y
  · subst y; rfl
  have hy' := Finset.mem_erase.mpr ⟨Ne.symm equal,hy⟩
  let U := (S.erase x).erase y
  let R := nodalPolynomial U
  let T : ℝ[X] := (X-C x)*(X-C y)*R^2
  have nr : R.natDegree = S.card-1-1 := by
    simp [R,U,nodalPolynomial,Finset.card_erase_of_mem hy',Finset.card_erase_of_mem hx]
  have d2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨x,hx,y,hy,equal⟩
  have td : T.natDegree ≤ 2*S.card-2 := by
    have h₁ : ((X-C x)*(X-C y)).natDegree ≤ 2 := by
      exact natDegree_mul_le.trans (by simp)
    have h₂ : T.natDegree ≤ ((X-C x)*(X-C y)).natDegree + (R^2).natDegree := natDegree_mul_le
    rw [natDegree_pow] at h₂
    omega
  let v (z : ℝ) := w z*((1-z^2)*T.derivative.eval z-b*z*T.eval z)
  have pair : v x + v y = 0 := by
    have all := h T td
    change ∑ z ∈ S, v z = 0 at all
    rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hy'] at all
    have tail : ∑ z ∈ U, v z = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have rz : R.eval z = 0 := nodal_zero hz
      simp [v,T,derivative_mul,derivative_pow,rz]
    change v x + (v y + ∑ z ∈ U, v z) = 0 at all
    simpa [tail] using all
  rw [nodal_factor hx, nodal_factor hy']
  change w x*(1-x^2)*(((X-C x)*((X-C y)*R)).derivative.eval x)^2 =
    w y*(1-y^2)*(((X-C x)*((X-C y)*R)).derivative.eval y)^2
  simp [v,T,derivative_mul,derivative_pow] at pair ⊢
  linear_combination (x-y)*pair

end StiffArithmetic
end

noncomputable section
open Polynomial
open scoped InnerProductSpace
namespace StiffArithmetic

/-- Sum the plane identity over the other vectors of an orthonormal basis through the axis. -/
theorem design_sphere_pearson {d t : ℕ} (hd : 0 < d) {pts : Finset (Ambient d)}
    (ne : pts.Nonempty) (unit : ∀ x ∈ pts, ‖x‖ = 1)
    (design : OMA.S_arxiv_2504_17184.IsSphDesign d t pts) (v : Ambient d) (hv : ‖v‖ = 1)
    (T : ℝ[X]) (deg : 1+T.natDegree ≤ t) :
    ∑ x ∈ pts, ((1-(projection v x)^2)*T.derivative.eval (projection v x) -
      ((d:ℝ)-1)*projection v x*T.eval (projection v x)) = 0 := by
  classical
  let i₀ : Fin d := ⟨0,hd⟩
  have oneVec : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict (fun _ => v)) :=
    orthonormal_subsingleton_iff.mpr (fun _ => hv)
  obtain ⟨B, extB⟩ := oneVec.exists_orthonormalBasis_extension_of_card_eq (by simp [Ambient])
  have first : B i₀ = v := extB i₀ (Set.mem_singleton i₀)
  let J := Finset.univ.erase i₀
  have size : (J.card:ℝ) = (d:ℝ)-1 := by
    simp [J, Nat.cast_sub (by omega : 1 ≤ d)]
  have pythag (x : Ambient d) (hx : x ∈ pts) :
      ∑ i ∈ J, (projection (B i) x)^2 = 1-(projection v x)^2 := by
    have total := B.sum_sq_inner_right x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), first, unit x hx] at total
    change ∑ i ∈ Finset.univ.erase i₀, ⟪B i,x⟫_ℝ ^ 2 = 1-⟪v,x⟫_ℝ ^ 2
    linarith
  let term (i : Fin d) (x : Ambient d) := (projection (B i) x)^2*T.derivative.eval (projection v x) -
    projection v x*T.eval (projection v x)
  have perPoint (x : Ambient d) (hx : x ∈ pts) :
      ∑ i ∈ J, term i x = (1-(projection v x)^2)*T.derivative.eval (projection v x) -
        ((d:ℝ)-1)*projection v x*T.eval (projection v x) := by
    simp only [term, Finset.sum_sub_distrib, ← Finset.sum_mul, pythag x hx, Finset.sum_const,
      nsmul_eq_mul, size] <;> ring
  rw [← Finset.sum_congr rfl perPoint, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have perp : ⟪v,B i⟫_ℝ = 0 := by
    rw [← first]
    exact B.orthonormal.inner_eq_zero (Finset.ne_of_mem_erase hi).symm
  exact design_plane_pearson ne design v (B i) hv (B.orthonormal.norm_eq_one i) perp T deg

/-- A stiff design induces a positive rational quadrature rule satisfying the sphere Pearson identity. -/
theorem stiff_pearson_rule {d m : ℕ} (hd : 2 ≤ d) {pts : Finset (Ambient d)}
    (stiff : OMA.S_arxiv_2504_17184.IsStiff d m pts) :
    ∃ (v : Ambient d) (S : Finset ℝ) (w : ℝ → ℚ), ‖v‖ = 1 ∧ S = pts.image (projection v) ∧
      S.card = m ∧ (∀ z ∈ S, 0 < w z) ∧ (∑ z ∈ S, (w z : ℝ)) = 1 ∧
      DiscretePearson S (fun z => (w z : ℝ)) ((d:ℝ)-1) ∧
      ∀ q : ℝ[X], q.natDegree ≤ 2*m-1 →
        ∑ z ∈ S, (w z:ℝ)*q.eval z = sphereAverage v q := by
  classical
  obtain ⟨v,S,_,hv,hs,hc,_,_⟩ := projected_gauss_rule hd stiff
  let w (s : ℝ) : ℚ := ((pts.filter (fun x => projection v x = s)).card : ℚ) / pts.card
  have ne := stiff.1
  have hcpos : 0 < S.card := by rw [hs]; exact (ne.image (projection v)).card_pos
  have denom : (pts.card:ℝ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
  have grouped (f : ℝ → ℝ) : ∑ z ∈ S, (w z : ℝ)*f z =
      (∑ x ∈ pts, f (projection v x)) / pts.card := by
    have fiber := Finset.sum_fiberwise_of_maps_to' (s := pts) (t := S) (g := projection v)
      (fun x hx => by rw [hs]; exact Finset.mem_image_of_mem _ hx) f
    simp only [Finset.sum_const, nsmul_eq_mul] at fiber
    rw [← fiber, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    simp [w,div_mul_eq_mul_div]
  refine ⟨v,S,w,hv,hs,hc,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp (hs ▸ hz)
    have has : (pts.filter (fun y => projection v y = z)).Nonempty :=
      ⟨x,Finset.mem_filter.mpr ⟨hx,hxz⟩⟩
    exact div_pos (by exact_mod_cast has.card_pos) (by exact_mod_cast ne.card_pos)
  · simpa [nsmul_eq_mul,denom] using grouped (fun _ => (1:ℝ))
  · intro T hT
    rw [grouped (fun z => (1-z^2)*T.derivative.eval z-((d:ℝ)-1)*z*T.eval z)]
    rw [design_sphere_pearson (by omega) ne stiff.2.1 stiff.2.2.1 v hv T (by omega), zero_div]
  · intro q hq
    rw [grouped (fun z => q.eval z)]
    simpa only [liftProjection_eval, sphereAverage] using
      stiff.2.2.1 (liftProjection v q) ((liftProjection_degree v q).trans hq)

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

def jacobiDefect {K : Type*} [Field K] (b eig : K) (P : K[X]) :=
  P.derivative.derivative - X*(X*P.derivative.derivative) -
    C b*(X*P.derivative) + C eig*P

theorem coeff_jacobiDefect {K : Type*} [Field K] (b eig : K) (P : K[X]) (k : ℕ) :
    (jacobiDefect b eig P).coeff k =
      ((k:K)+1)*((k:K)+2)*P.coeff (k+2) + (eig-(k:K)*((k:K)+b-1))*P.coeff k := by
  cases k with
  | zero => simp [jacobiDefect, coeff_derivative]; ring
  | succ k =>
    cases k with
    | zero => simp [jacobiDefect, coeff_derivative, coeff_X_mul]; ring
    | succ k =>
      simp only [jacobiDefect, coeff_add, coeff_sub, coeff_C_mul, Nat.succ_eq_add_one,
        coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
      ring

/-- The integration-by-parts identity at the nodes gives the global polynomial equation. -/
theorem nodal_jacobi_equation {S : Finset ℝ} {w : ℝ → ℝ} {b : ℝ} (ne : S.Nonempty)
    (pearson : DiscretePearson S w b) (pos : ∀ x ∈ S, w x ≠ 0) :
    let P := nodalPolynomial S
    let m : ℝ := S.card
    (1-X^2)*P.derivative.derivative = C b*X*P.derivative-C (m*(m+b-1))*P := by
  let P := nodalPolynomial S
  let m : ℝ := S.card
  let eig := m*(m+b-1)
  have degree : P.natDegree = S.card := by simp [P,nodalPolynomial]
  have zero : jacobiDefect b eig P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
    · intro x hx
      have atNode := pearson_at_node pearson hx (pos x hx)
      have root : P.eval x = 0 := by
        simp only [P,nodalPolynomial,eval_prod]
        exact Finset.prod_eq_zero hx (by simp)
      change (1-x^2)*P.derivative.derivative.eval x = b*x*P.derivative.eval x at atNode
      simp [jacobiDefect,root]
      linear_combination atNode
    · have bound : (jacobiDefect b eig P).natDegree ≤ S.card-1 := by
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk
        have ge : S.card ≤ k := by have := ne.card_pos; omega
        rw [coeff_jacobiDefect,coeff_eq_zero_of_natDegree_lt (p := P) (by omega : P.natDegree < k+2)]
        rcases ge.eq_or_lt with eq | lt
        · subst k; simp [eig,m]
        · simp [coeff_eq_zero_of_natDegree_lt (degree.trans_lt lt)]
      have := ne.card_pos
      omega
  change (1-X^2)*P.derivative.derivative = C b*X*P.derivative-C eig*P
  unfold jacobiDefect at zero
  linear_combination zero

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- A rational polynomial which takes the same value on all conjugates
of a real algebraic number takes a rational value there. -/
theorem rational_value_on_conjugates {x b : ℝ} (hx : IsIntegral ℚ x) (T : ℚ[X])
    (hs : ((minpoly ℚ x).map (algebraMap ℚ ℝ)).Splits)
    (value : ∀ y : ℝ, aeval y (minpoly ℚ x) = 0 → aeval y T = b) :
    ∃ u : ℚ, (u : ℝ) = b := by
  let M := minpoly ℚ x
  let ι := algebraMap ℚ ℝ
  let rem := T %ₘ M
  have mon : M.Monic := minpoly.monic hx
  have deg : 0 < M.natDegree := minpoly.natDegree_pos hx
  have remdeg : rem.natDegree < M.natDegree :=
    natDegree_modByMonic_lt _ mon (by intro h; simp [h] at deg)
  let Q := rem.map ι - C b
  have small : Q.natDegree < (M.map ι).natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    apply (natDegree_sub_le _ _).trans_lt
    rw [natDegree_C, max_zero, natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    exact remdeg
  have eq : Q = 0 := by
    by_contra h
    have dvd : M.map ι ∣ Q := by
      apply hs.dvd_of_roots_le_roots (mon.map ι).ne_zero
      have sep : M.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hx)
      apply (Multiset.le_iff_subset (nodup_roots sep.map)).mpr
      intro y hy
      have z : M.eval₂ ι y = 0 := by
        simpa only [IsRoot,eval_map] using (mem_roots (mon.map ι).ne_zero).mp hy
      apply (mem_roots h).mpr
      change (rem.map ι - C b).eval y = 0
      rw [eval_sub, eval_C, eval_map]
      exact sub_eq_zero.mpr ((eval₂_modByMonic_eq_self_of_root z).trans (value y z))
    exact (not_le_of_gt small) (natDegree_le_of_dvd dvd h)
  refine ⟨rem.coeff 0, ?_⟩
  have E : rem.map ι = C b := sub_eq_zero.mp eq
  change ι (rem.coeff 0) = b
  simpa only [coeff_map, coeff_C_zero] using congrArg (fun f : ℝ[X] => f.coeff 0) E

/-- Rational quadrature weights separating the absolute values of real roots
force the square of each root to be rational. The rational polynomial W can
represent the reciprocal weights as in Bannai, Kurihara and Nozaki. -/
theorem rational_node_square {F W : ℚ[X]} (fn : F ≠ 0)
    (fs : (F.map (algebraMap ℚ ℝ)).Splits)
    (weights : ∀ x : ℝ, aeval x F = 0 → ∃ u : ℚ, aeval x W = (u : ℝ))
    (separate : ∀ x y : ℝ, aeval x F = 0 → aeval y F = 0 →
      aeval x W = aeval y W → x^2 = y^2) {x : ℝ} (fx : aeval x F = 0) :
    ∃ u : ℚ, (u : ℝ) = x^2 := by
  let ι := algebraMap ℚ ℝ
  have hx : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨F,fn,fx⟩).isIntegral
  have fd := minpoly.dvd ℚ x fx
  have ds := fs.of_dvd ((Polynomial.map_ne_zero_iff ι.injective).mpr fn) (Polynomial.map_dvd ι fd)
  obtain ⟨w,hw⟩ := weights x fx
  have wd : minpoly ℚ x ∣ W-C w := minpoly.dvd ℚ x (by simp [hw])
  apply rational_value_on_conjugates hx (X^2) ds
  intro y hy
  have hyf : aeval y F = 0 := by
    obtain ⟨g,hg⟩ := fd
    simp [hg, hy]
  have hyw : aeval y W = (w : ℝ) := by
    obtain ⟨g,hg⟩ := wd
    have h := congrArg (aeval y) hg
    simpa [hy, sub_eq_zero] using h
  simpa using separate y x hyf fx (hyw.trans hw.symm)

end StiffArithmetic
end

noncomputable section
open Polynomial Set
namespace StiffArithmetic

/-- A Sonin energy for the symmetric Jacobi differential equation. -/
def jacobiEnergy {K : Type*} [CommRing K] (eig : K) (P : K[X]) :=
  C eig * P^2 + (1-X^2)*P.derivative^2

theorem jacobiEnergy_derivative {K : Type*} [CommRing K] {b eig : K} {P : K[X]}
    (ode : (1-X^2)*P.derivative.derivative = C b*X*P.derivative-C eig*P) :
    (jacobiEnergy eig P).derivative = C (2*(b-1))*X*P.derivative^2 := by
  simp [jacobiEnergy, derivative_mul, derivative_pow, map_sub, map_mul]
  simp only [show C (2 : K) = (2 : K[X]) from map_ofNat C 2]
  linear_combination 2*P.derivative*ode

/-- A nonconstant real polynomial with nonnegative derivative on a ray
is strictly increasing there: any interval of constancy forces a polynomial identity. -/
theorem strictMono_nonnegative_ray {W : ℝ[X]} (nonconst : W.derivative ≠ 0)
    (pos : ∀ x : ℝ, 0 ≤ x → 0 ≤ W.derivative.eval x) :
    StrictMonoOn (fun x => W.eval x) (Ici 0) := by
  have mono : MonotoneOn (fun x => W.eval x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) W.continuous.continuousOn W.differentiable.differentiableOn
    intro x hx
    rw [W.deriv]
    exact pos x (interior_subset hx)
  intro x hx y hy lt
  apply lt_of_le_of_ne (mono hx hy lt.le)
  intro eq
  have every : ∀ z ∈ Icc x y, (W-C (W.eval x)).IsRoot z := by
    intro z hz
    have hz0 : z ∈ Ici (0:ℝ) := le_trans hx hz.1
    have h1 := mono hx hz0 hz.1
    have h2 := mono hz0 hy hz.2
    change (W-C (W.eval x)).eval z = 0
    simp only [eval_sub,eval_C,sub_eq_zero]
    exact le_antisymm (h2.trans_eq eq.symm) h1
  have hzero := eq_zero_of_infinite_isRoot _ ((Icc_infinite lt).mono every)
  exact nonconst (by rw [sub_eq_zero.mp hzero, derivative_C])

theorem jacobiEnergy_separates {P : ℝ[X]} {b eig : ℝ} (hb : 1 < b)
    (dp : P.derivative ≠ 0)
    (ode : (1-X^2)*P.derivative.derivative = C b*X*P.derivative-C eig*P)
    (evenE : ∀ z : ℝ, (jacobiEnergy eig P).eval (-z) = (jacobiEnergy eig P).eval z)
    {x y : ℝ} (eq : (jacobiEnergy eig P).eval x = (jacobiEnergy eig P).eval y) :
    x^2 = y^2 := by
  let E := jacobiEnergy eig P
  have k : 0 < 2*(b-1) := by linarith
  have deriv : E.derivative = C (2*(b-1))*X*P.derivative^2 := jacobiEnergy_derivative ode
  have mono : StrictMonoOn (fun x => E.eval x) (Ici 0) := by
    apply strictMono_nonnegative_ray
    · rw [deriv]
      exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr k.ne') X_ne_zero) (pow_ne_zero _ dp)
    · intro x hx
      rw [deriv]
      simp only [eval_mul,eval_C,eval_X,eval_pow]
      exact mul_nonneg (mul_nonneg k.le hx) (sq_nonneg _)
  have ev (z : ℝ) : E.eval |z| = E.eval z := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg hz]; exact evenE z
  have h : |x| = |y| := mono.injOn (abs_nonneg x) (abs_nonneg y)
    ((ev x).trans (eq.trans (ev y).symm))
  calc x^2 = |x|^2 := (sq_abs x).symm
       _ = |y|^2 := congrArg (fun z : ℝ => z^2) h
       _ = y^2 := sq_abs y

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

def jacobiLowerRatio (m k : ℕ) (b : ℚ) : ℚ :=
  -((k:ℚ)+1)*((k:ℚ)+2) / (((m:ℚ)-k)*((m:ℚ)+k+b-1))

theorem jacobi_lower_coeff {P : ℝ[X]} {m : ℕ} {b : ℚ} (hb : 1 ≤ b)
    (ode : jacobiDefect (b:ℝ) ((m:ℝ)*(m+(b:ℝ)-1)) P = 0) {k : ℕ} (lt : k < m) :
    P.coeff k = (jacobiLowerRatio m k b : ℝ) * P.coeff (k+2) := by
  have eqn := congrArg (fun p : ℝ[X] => p.coeff k) ode
  simp only [coeff_jacobiDefect,coeff_zero] at eqn
  have hkm : (0:ℝ) < (m:ℝ)-k := sub_pos.mpr (by exact_mod_cast lt)
  have hb' : (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
  have hm : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have pos : 0 < (m:ℝ)+k+(b:ℝ)-1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold jacobiLowerRatio
  push_cast
  field_simp [hkm.ne',pos.ne']
  linear_combination eqn

/-- A monic Jacobi solution has rational coefficients and its parity is its degree's parity. -/
theorem jacobi_rational_and_parity {P : ℝ[X]} {m : ℕ} {b : ℚ}
    (hb : 1 ≤ b) (mon : P.Monic) (deg : P.natDegree=m)
    (ode : jacobiDefect (b:ℝ) ((m:ℝ)*(m+(b:ℝ)-1)) P = 0) :
    (∃ F : ℚ[X], F.map (algebraMap ℚ ℝ) = P) ∧
    (∀ k : ℕ, k%2 ≠ m%2 → P.coeff k=0) ∧
    (∀ x : ℝ, P.eval (-x) = (-1:ℝ)^m*P.eval x) := by
  let prop (k : ℕ) := (∃ q : ℚ, (q:ℝ)=P.coeff k) ∧
    ((-1:ℝ)^k * P.coeff k = (-1:ℝ)^m * P.coeff k)
  have all (j : ℕ) : ∀ k : ℕ, m-k=j → prop k := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro k delta
      rcases lt_trichotomy k m with lt | eq | gt
      · obtain ⟨⟨q,hq⟩,par⟩ := ih (m-(k+2)) (by omega) (k+2) rfl
        rw [pow_add] at par
        norm_num at par
        have ck := jacobi_lower_coeff hb ode lt
        dsimp [prop]
        rw [ck, ← hq]
        constructor
        · exact ⟨jacobiLowerRatio m k b*q, Rat.cast_mul _ _⟩
        · rw [← hq] at par
          rcases par with h | h <;> simp [h]
      · subst k
        exact ⟨⟨1, by rw [← deg]; simpa using mon.coeff_natDegree.symm⟩,rfl⟩
      · have z := coeff_eq_zero_of_natDegree_lt (deg.trans_lt gt)
        simp [prop,z]
  have every (k : ℕ) := all (m-k) k rfl
  constructor
  · apply (mem_lifts P).mp
    exact (lifts_iff_coeff_lifts P).mpr fun k => (every k).1
  constructor
  · intro k diff
    have par := (every k).2
    rw [neg_one_pow_eq_pow_mod_two k,neg_one_pow_eq_pow_mod_two m] at par
    have km : k%2=0 ∨ k%2=1 := by omega
    have mm : m%2=0 ∨ m%2=1 := by omega
    rcases km with h | h <;> rcases mm with g | g <;>
      rw [h,g] at par diff <;> norm_num at par diff <;> linarith
  · intro x
    simp only [eval_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [show -x = (-1:ℝ)*x by ring,mul_pow]
    linear_combination x^k * (every k).2

theorem jacobi_energy_even {P : ℝ[X]} {m : ℕ}
    (par : ∀ x : ℝ, P.eval (-x) = (-1:ℝ)^m*P.eval x) (eig x : ℝ) :
    (jacobiEnergy eig P).eval (-x) = (jacobiEnergy eig P).eval x := by
  have eqf : (fun z : ℝ => P.eval (-z)) = (fun z : ℝ => (-1:ℝ)^m*P.eval z) := funext par
  have dh := (P.hasDerivAt (-x)).comp x (hasDerivAt_id x).neg
  change HasDerivAt (fun z : ℝ => P.eval (-z)) _ x at dh
  rw [eqf] at dh
  have ds := dh.unique ((P.hasDerivAt x).const_mul ((-1:ℝ)^m))
  have dp : P.derivative.eval (-x) = -((-1:ℝ)^m * P.derivative.eval x) := by
    linarith
  have sq : ((-1:ℝ)^m)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  simp only [jacobiEnergy,eval_add,eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X,par x,dp,
    neg_sq,mul_pow,sq,one_mul]

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

def discreteMoment (S : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) := ∑ x ∈ S, w x * x^k

theorem pearson_moment_recurrence {S : Finset ℝ} {w : ℝ → ℝ} {b : ℝ}
    (pearson : DiscretePearson S w b) {k : ℕ} (hk : k ≤ 2*S.card-2) :
    ((k:ℝ)+b)*discreteMoment S w (k+1) = (k:ℝ)*discreteMoment S w (k-1) := by
  have eq := pearson ((X:ℝ[X])^k) (by simpa using hk)
  have val (x : ℝ) : w x * ((1-x^2)*(((X:ℝ[X])^k).derivative.eval x)-b*x*((X:ℝ[X])^k).eval x) =
      (k:ℝ)*(w x*x^(k-1))-((k:ℝ)+b)*(w x*x^(k+1)) := by
    cases k with
    | zero => simp; ring
    | succ k =>
      rw [derivative_X_pow_succ]
      simp only [eval_mul,eval_C,eval_pow,eval_X,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring
  simp_rw [val] at eq
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at eq
  exact (sub_eq_zero.mp eq).symm

theorem rational_pearson_moments {S : Finset ℝ} {w : ℝ → ℝ} {b : ℚ}
    (hb : 0 < b) (pearson : DiscretePearson S w (b:ℝ)) (mass : discreteMoment S w 0 = 1)
    (k : ℕ) (hk : k ≤ 2*S.card-1) : ∃ u : ℚ, discreteMoment S w k = (u:ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact ⟨1, by simpa using mass⟩
    | succ k =>
      obtain ⟨q,hq⟩ := ih (k-1) (by omega) (by omega)
      have recurrence := pearson_moment_recurrence pearson (k := k) (by omega)
      have pos : (0:ℝ) < (k:ℝ)+(b:ℝ) := by
        have h : (0:ℝ)<(b:ℝ) := by exact_mod_cast hb
        positivity
      refine ⟨(k:ℚ)*q/((k:ℚ)+b), ?_⟩
      push_cast
      apply (eq_div_iff pos.ne').mpr
      simpa [mul_comm,hq] using recurrence

theorem rational_weighted_eval {S : Finset ℝ} {w : ℝ → ℝ} {P : ℚ[X]}
    (moments : ∀ k ≤ P.natDegree, ∃ u : ℚ, discreteMoment S w k = (u:ℝ)) :
    ∃ q : ℚ, (∑ x ∈ S, w x * aeval x P) = (q:ℝ) := by
  classical
  choose m hm using moments
  refine ⟨∑ i ∈ (Finset.range (P.natDegree+1)).attach,
    P.coeff i.1 * m i.1 (by have := Finset.mem_range.mp i.2; omega), ?_⟩
  simp_rw [aeval_eq_sum_range,Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i hi
  have h := hm i.1 (by have := Finset.mem_range.mp i.2; omega)
  rw [← h]
  dsimp [discreteMoment]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  change w x * ((P.coeff i.1 : ℝ) * x ^ i.1) = (P.coeff i.1 : ℝ) * (w x * x ^ i.1)
  ring

/-- The common value of weight times polynomial energy is rational.
Reduce modulo the rational nodal polynomial to stay within quadrature exactness. -/
theorem rational_christoffel_scale {S : Finset ℝ} (ne : S.Nonempty) {w : ℝ → ℝ} {b : ℚ}
    (hb : 0 < b) (pearson : DiscretePearson S w (b:ℝ)) (mass : discreteMoment S w 0 = 1)
    {F E : ℚ[X]} (fm : F.Monic) (fd : F.natDegree = S.card)
    (nodes : ∀ x ∈ S, aeval x F = 0) {K : ℝ}
    (scale : ∀ x ∈ S, w x * aeval x E = K) : ∃ u : ℚ, K = (u:ℝ) := by
  let R := E %ₘ F
  have pos := ne.card_pos
  have hR : R.natDegree < S.card := by
    rw [← fd]
    exact natDegree_modByMonic_lt _ fm (by intro eq; simp [eq] at fd; omega)
  obtain ⟨q,hq⟩ := rational_weighted_eval (P := R) (fun k hk =>
    rational_pearson_moments hb pearson mass k (by omega))
  have each (x : ℝ) (hx : x ∈ S) : w x * aeval x R = K := by
    rw [show aeval x R = aeval x E from aeval_modByMonic_eq_self_of_root (nodes x hx)]
    exact scale x hx
  simp_rw [Finset.sum_congr rfl each,Finset.sum_const,nsmul_eq_mul] at hq
  refine ⟨q/S.card, ?_⟩
  push_cast
  apply (eq_div_iff (by exact_mod_cast pos.ne' : (S.card:ℝ)≠0)).mpr
  simpa [mul_comm] using hq

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

theorem nodal_eval_zero_iff {S : Finset ℝ} {x : ℝ} :
    (nodalPolynomial S).eval x = 0 ↔ x ∈ S := by
  classical
  simp [nodalPolynomial,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

/-- In the spherical Pearson rule, rational weights force every squared node to be rational. -/
theorem pearson_rational_squares {S : Finset ℝ} (ne : S.Nonempty) {w : ℝ → ℚ} {b : ℚ}
    (hb : 1 < b) (pos : ∀ x ∈ S, 0 < w x)
    (pearson : DiscretePearson S (fun x => (w x:ℝ)) (b:ℝ))
    (mass : discreteMoment S (fun x => (w x:ℝ)) 0 = 1) :
    ∀ x ∈ S, ∃ q : ℚ, (q:ℝ)=x^2 := by
  classical
  let P := nodalPolynomial S
  let eigRat : ℚ := (S.card:ℚ)*(S.card+b-1)
  let eigReal : ℝ := (S.card:ℝ)*(S.card+(b:ℝ)-1)
  have castEig : (eigRat:ℝ) = eigReal := by simp [eigRat,eigReal]
  have positive (x : ℝ) (hx : x ∈ S) : (w x:ℝ) ≠ 0 := by exact_mod_cast (pos x hx).ne'
  have ode := nodal_jacobi_equation ne pearson positive
  change (1-X^2)*P.derivative.derivative = C (b:ℝ)*X*P.derivative-C eigReal*P at ode
  have defect : jacobiDefect (b:ℝ) eigReal P = 0 := by
    unfold jacobiDefect
    linear_combination ode
  have mon : P.Monic := monic_prod_X_sub_C _ _
  have deg : P.natDegree = S.card := by simp [P,nodalPolynomial]
  obtain ⟨⟨F,mapF⟩,_,par⟩ := jacobi_rational_and_parity hb.le mon deg defect
  let E := jacobiEnergy eigRat F
  have emap : E.map (algebraMap ℚ ℝ) = jacobiEnergy eigReal P := by
    simp [E,jacobiEnergy,← derivative_map,mapF,castEig]
  have fe (x : ℝ) : aeval x F = P.eval x := by rw [← eval_map_algebraMap,mapF]
  have ee (x : ℝ) : aeval x E = (jacobiEnergy eigReal P).eval x := by rw [← eval_map_algebraMap,emap]
  have px (x : ℝ) : aeval x F = 0 ↔ x ∈ S := by rw [fe]; exact nodal_eval_zero_iff
  obtain ⟨s,hs⟩ := ne
  let K := (w s:ℝ)*aeval s E
  have scale (x : ℝ) (hx : x ∈ S) : (w x:ℝ)*aeval x E = K := by
    have ratio := pearson_weight_ratio pearson hx hs
    have zx : P.eval x = 0 := nodal_eval_zero_iff.mpr hx
    have zs : P.eval s = 0 := nodal_eval_zero_iff.mpr hs
    simp [K,ee,jacobiEnergy,zx,zs,mul_assoc] at ⊢
    simpa [P,mul_assoc] using ratio
  have fm : F.Monic := monic_map_iff.mp (mapF.symm ▸ mon)
  have fd : F.natDegree = S.card := by simpa [← mapF] using deg
  obtain ⟨q,hq⟩ := rational_christoffel_scale (S := S) ⟨s,hs⟩
    (lt_trans zero_lt_one hb) pearson mass fm fd (fun x hx => (px x).mpr hx) scale
  have weights (x : ℝ) (h : aeval x F=0) : ∃ u : ℚ, aeval x E=(u:ℝ) := by
    have hx := (px x).mp h
    refine ⟨q/w x,?_⟩
    rw [Rat.cast_div,eq_div_iff (positive x hx),mul_comm,scale x hx,hq]
  have splits : (F.map (algebraMap ℚ ℝ)).Splits := by
    rw [mapF]
    exact Splits.prod (fun x _ => Splits.X_sub_C x)
  have dp : P.derivative ≠ 0 := derivative_ne_zero.mpr (by rw [deg]; exact (Finset.card_pos.mpr ⟨s,hs⟩).ne')
  intro x hx
  apply rational_node_square fm.ne_zero splits weights _ ((px x).mpr hx)
  intro y z _ _ equal
  rw [ee,ee] at equal
  apply jacobiEnergy_separates (by exact_mod_cast hb : (1:ℝ)<(b:ℝ)) dp ode
    (jacobi_energy_even par eigReal) equal

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- A monic polynomial that splits over the fraction field of an integrally
closed domain splits after any reduction of its coefficients. -/
theorem monic_splits_after_reduction {R K S : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R] [CommRing S]
    (φ : R →+* S) {P : R[X]} (hm : P.Monic)
    (hs : (P.map (algebraMap R K)).Splits) : (P.map φ).Splits := by
  have down : P.Splits := by
    apply Splits.of_splits_map_of_injective (IsFractionRing.injective R K) hs
    intro a ha
    apply IsIntegrallyClosed.algebraMap_eq_of_integral
    refine ⟨P, hm, ?_⟩
    simpa only [IsRoot, aeval_def, ← eval_map] using (mem_roots (hm.map _).ne_zero).mp ha
  exact down.map φ

theorem monic_splits_mod_prime_of_rational_factors {p : ℕ} [Fact p.Prime]
    {P : ℤ_[p][X]} {Q : ℚ[X]} (hm : P.Monic) (hs : Q.Splits)
    (hQ : Q.map (algebraMap ℚ ℚ_[p]) = P.map (algebraMap ℤ_[p] ℚ_[p])) :
    (P.map PadicInt.toZMod).Splits := by
  apply monic_splits_after_reduction (K := ℚ_[p]) _ hm
  rw [← hQ]
  exact hs.map _

/-- Clearing denominators and then reducing can lower the degree, but every
surviving factor of a split polynomial is still linear or constant. -/
theorem splits_after_reduction {R K F : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field F] (φ : R →+* F) (P : R[X]) :
    (P.map (algebraMap R K)).Splits → (P.map φ).Splits := by
  classical
  have inj := IsFractionRing.injective R K
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ f hf =>
    intro _
    exact Splits.of_natDegree_le_one ((natDegree_map_le).trans (by
      simp [natDegree_eq_zero_of_isUnit hf]))
  | h₃ f g hf hg ih =>
    intro hs
    rw [Polynomial.map_mul] at hs ⊢
    have gf : g.map (algebraMap R K) ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hg.ne_zero
    have ff : f.map (algebraMap R K) ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
    obtain ⟨sg,sf⟩ := (splits_mul gf ff).mp hs
    apply Splits.mul _ (ih sf)
    apply Splits.of_natDegree_le_one
    apply natDegree_map_le.trans
    by_cases hg0 : g.natDegree = 0
    · omega
    have prim := hg.irreducible.isPrimitive hg0
    have irr : Irreducible (g.map (algebraMap R K)) :=
      prim.irreducible_iff_irreducible_map_fraction_map.mp hg.irreducible
    have degree := sg.natDegree_le_one_of_irreducible irr
    rwa [natDegree_map_eq_of_injective inj] at degree

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- When the reduced constant coefficient vanishes, a monic split polynomial
over the p-adic integers has an integral root in the open unit ball. -/
theorem exists_root_in_open_ball {p : ℕ} [Fact p.Prime] {P : ℤ_[p][X]} (hm : P.Monic)
    (hs : (P.map (algebraMap ℤ_[p] ℚ_[p])).Splits)
    (hzero : (P.map PadicInt.toZMod).eval 0 = 0) :
    ∃ t ∈ P.roots, ‖t‖ < 1 := by
  have si : P.Splits := by
    simpa using monic_splits_after_reduction (RingHom.id ℤ_[p]) hm hs
  have nz := (hm.map PadicInt.toZMod).ne_zero
  have hr := (mem_roots nz).mpr hzero
  rw [si.roots_map_of_ne_zero nz, Multiset.mem_map] at hr
  obtain ⟨t, ht, hz⟩ := hr
  refine ⟨t, ht, ?_⟩
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  exact hz

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- For the coefficient valuations on a local face, the constant term and
the degree-j term must have the same valuation at every root of norm below one. -/
theorem root_on_local_face {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {P : K[X]} {j : ℕ} (hj : 0 < j) (hd : j ≤ P.natDegree)
    {A : Γ} (hA : 0 < A) (low : ∀ i < j, v (P.coeff i) = A)
    (high : ∀ i, j ≤ i → i ≤ P.natDegree → v (P.coeff i) = 1)
    {t : K} (ht : P.eval t = 0) (hp : 0 < v t) (hl : v t < 1) :
    A = (v t)^j := by
  let f (i : ℕ) := P.coeff i * t^i
  have tot : ∑ i ∈ Finset.range (P.natDegree+1), f i = 0 := by
    change (∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * t^i) = 0
    rwa [← eval_eq_sum_range]
  have no_max (k : ℕ) (hk : k ≤ P.natDegree) (nz : 0 < v (f k))
      (dom : ∀ i ≤ P.natDegree, i ≠ k → v (f i) < v (f k)) : False := by
    have eq := v.map_sum_eq_of_lt (f := f) (s := Finset.range (P.natDegree+1))
      (j := k) (Finset.mem_range.mpr (by omega)) (by
        intro i hi
        have ha := Finset.mem_sdiff.mp hi
        exact dom i (by have := Finset.mem_range.mp ha.1; omega)
          (by simpa using ha.2))
    rw [tot, map_zero] at eq
    exact (ne_of_gt nz) eq.symm
  have zero' : v (f 0) = A := by simp [f, low 0 hj]
  have face : v (f j) = (v t)^j := by simp [f, high j le_rfl hd]
  have small (i : ℕ) (hi : i < j) (hi0 : 0 < i) : v (f i) < A := by
    have hpow : (v t)^i < 1 := by
      simpa using pow_lt_pow_right_of_lt_one₀ hp hl hi0
    simpa [f, low i hi] using mul_lt_mul_of_pos_left hpow hA
  have large (i : ℕ) (hi : j < i) (hD : i ≤ P.natDegree) : v (f i) < (v t)^j := by
    simpa [f, high i hi.le hD] using pow_lt_pow_right_of_lt_one₀ hp hl hi
  rcases lt_trichotomy A ((v t)^j) with lt | eq | gt
  · exfalso
    apply no_max j hd (face.symm ▸ pow_pos hp j)
    intro i hD hi
    rw [face]
    rcases lt_or_gt_of_ne hi with ltj | gtj
    · by_cases h0 : i=0
      · simpa [h0,zero'] using lt
      · exact (small i ltj (by omega)).trans lt
    · exact large i gtj hD
  · exact eq
  · exfalso
    apply no_max 0 (Nat.zero_le _) (zero'.symm ▸ hA)
    intro i hD hi
    rw [zero']
    rcases lt_trichotomy i j with ltj | rfl | gtj
    · exact small i ltj (by omega)
    · rwa [face]
    · exact (large i gtj hD).trans gt

end StiffArithmetic
end

noncomputable section
namespace StiffArithmetic
open Polynomial

/-- If a nonzero binomial of degree j<p splits over the prime field, its
nonzero roots form a coset of a subgroup of order j. -/
theorem split_binomial_degree_dvd {p j : ℕ} [Fact p.Prime] (hj : 0 < j) (hjlt : j < p)
    {a : ZMod p} (ha : a ≠ 0) (split : (X^j-C a).Splits) : j ∣ p-1 := by
  classical
  let f : (ZMod p)[X] := X^j-C a
  have nd : f.natDegree = j := by simp [f]
  have fn : f ≠ 0 := by intro h; simp [h] at nd; omega
  have sep : f.Separable :=
    separable_X_pow_sub_C' p j a (Nat.not_dvd_of_pos_of_lt hj hjlt) ha
  let S := f.roots.toFinset
  have hs : S.card=j := by
    dsimp [S]
    rw [Multiset.toFinset_card_of_nodup (nodup_roots sep), ← nd]
    exact splits_iff_card_roots.mp split
  have mem (x : ZMod p) : x ∈ S ↔ x^j=a := by
    simp only [S,Multiset.mem_toFinset,mem_roots fn,IsRoot,f,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have powt := (mem t).mp ht
  have nz (x : ZMod p) (hx : x ∈ S) : x ≠ 0 := by
    intro z
    have hh := (mem x).mp hx
    rw [z,zero_pow (by omega : j≠0)] at hh
    exact ha hh.symm
  let G := rootsOfUnity j (ZMod p)
  let bij : G ≃ ↥S := {
    toFun := fun u => ⟨((u.val : (ZMod p)ˣ) : ZMod p)*t, (mem _).mpr (by
      rw [mul_pow,(mem_rootsOfUnity' j u.val).mp u.property,one_mul,powt])⟩
    invFun := fun s => ⟨Units.mk0 (s.val/t) (div_ne_zero (nz _ s.property) (nz t ht)),
      (mem_rootsOfUnity' j _).mpr (by
        change (s.val/t)^j=1
        rw [div_pow,(mem _).mp s.property,powt,div_self ha])⟩
    left_inv := by
      intro u
      apply Subtype.ext
      apply Units.ext
      change ((u.val : ZMod p)*t)/t=_
      exact mul_div_cancel_right₀ _ (nz t ht)
    right_inv := by
      intro s
      apply Subtype.ext
      change s.val/t*t=s.val
      exact div_mul_cancel₀ _ (nz t ht) }
  have card : Nat.card G = j := by
    rw [Nat.card_congr bij,Nat.card_eq_fintype_card,Fintype.card_coe,hs]
  have div := G.card_subgroup_dvd_card
  rw [← card,← ZMod.card_units p,← Nat.card_eq_fintype_card]
  exact div

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- A rationally split polynomial whose reduction has only its constant
and degree-j terms forces j to divide the order of the residue field's units. -/
theorem divisor_of_binomial_reduction {R K : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {p j : ℕ} [Fact p.Prime] (φ : R →+* ZMod p) {P : R[X]}
    (hs : (P.map (algebraMap R K)).Splits) (hj : 0 < j) (hjp : j < p)
    {A B : ZMod p} (ha : A ≠ 0) (hb : B ≠ 0)
    (hred : P.map φ = C A * X^j + C B) : j ∣ p-1 := by
  have hs' := splits_after_reduction φ P hs
  have fac : C A * X^j + C B = C A * (X^j - C (-B / A)) := by
    rw [mul_sub, ← C_mul]
    have h : A * (-B / A) = -B := by field_simp
    rw [h, map_neg, sub_neg_eq_add]
  rw [hred, fac] at hs'
  apply split_binomial_degree_dvd hj hjp (div_ne_zero (neg_ne_zero.mpr hb) ha)
  exact (splits_mul_iff_right (C_ne_zero.mpr ha) (Splits.C _)).mp hs'

end StiffArithmetic
end

noncomputable section
open Polynomial
open scoped NNReal

namespace StiffArithmetic

private theorem face_reduction_zero_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]

/-- Suppose the coefficients below degree `j` have a common norm strictly between zero
and one, and the remaining coefficients through the leading term have norm one.
Splitting over the p-adic field forces `j` to divide `p - 1`. -/
theorem jacobi_local_slope {p j : ℕ} [Fact p.Prime] {P : ℤ_[p][X]}
    (hm : P.Monic) (hs : (P.map (algebraMap ℤ_[p] ℚ_[p])).Splits)
    (hj : 0 < j) (hjp : j < p) (hd : j ≤ P.natDegree)
    {A : ℝ} (hA : 0 < A) (hA1 : A < 1)
    (low : ∀ i < j, ‖P.coeff i‖ = A)
    (high : ∀ i, j ≤ i → i ≤ P.natDegree → ‖P.coeff i‖ = 1) : ∃ x : ℚ_[p], x ≠ 0 ∧ A=‖x‖^j := by
  classical
  have hz : (P.map PadicInt.toZMod).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, face_reduction_zero_iff, low 0 hj]
    exact hA1
  obtain ⟨t, ht, ht1⟩ := exists_root_in_open_ball hm hs hz
  have ev : P.eval t = 0 := (mem_roots hm.ne_zero).mp ht
  have tn : t ≠ 0 := by
    intro z
    rw [z, ← coeff_zero_eq_eval_zero] at ev
    have h := low 0 hj
    rw [ev, norm_zero] at h
    exact hA.ne' h.symm
  let ι := algebraMap ℤ_[p] ℚ_[p]
  let u : ℚ_[p] := ι t
  let F := P.map ι
  have fu (i : ℕ) : ‖F.coeff i‖ = ‖P.coeff i‖ := by
    simp [F, ι, PadicInt.algebraMap_apply]
  have fd : F.natDegree = P.natDegree := hm.natDegree_map ι
  have fe : F.eval u = 0 := by simp only [F, u, eval_map_apply, ev, map_zero]
  have hu : 0 < ‖u‖ := (norm_pos_iff.mpr tn : 0 < ‖t‖)
  have hu1 : ‖u‖ < 1 := ht1
  let v : Valuation ℚ_[p] ℝ≥0 := NormedField.valuation
  let a : ℝ≥0 := ⟨A, hA.le⟩
  have lo (i : ℕ) (hi : i < j) : v (F.coeff i) = a := by
    apply NNReal.eq
    exact (fu i).trans (low i hi)
  have hi (i : ℕ) (hij : j ≤ i) (hid : i ≤ F.natDegree) : v (F.coeff i) = 1 := by
    apply NNReal.eq
    exact (fu i).trans (high i hij (hid.trans_eq fd))
  have sj := root_on_local_face v hj (hd.trans_eq fd.symm) (A := a)
    (show 0 < a from hA) lo hi fe (show 0 < v u from hu) (show v u < 1 from hu1)
  have slope : A = ‖u‖ ^ j := congrArg NNReal.toReal sj
  exact ⟨u,norm_pos_iff.mp hu,slope⟩

theorem divisor_of_padic_local_face {p j : ℕ} [Fact p.Prime] {P : ℤ_[p][X]}
    (hm : P.Monic) (hs : (P.map (algebraMap ℤ_[p] ℚ_[p])).Splits)
    (hj : 0 < j) (hjp : j < p) (hd : j ≤ P.natDegree)
    {A : ℝ} (hA : 0 < A) (hA1 : A < 1)
    (low : ∀ i < j, ‖P.coeff i‖ = A)
    (high : ∀ i, j ≤ i → i ≤ P.natDegree → ‖P.coeff i‖ = 1) : j ∣ p - 1 := by
  classical
  have hz : (P.map PadicInt.toZMod).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, face_reduction_zero_iff, low 0 hj]
    exact hA1
  obtain ⟨t, ht, ht1⟩ := exists_root_in_open_ball hm hs hz
  have ev : P.eval t = 0 := (mem_roots hm.ne_zero).mp ht
  have tn : t ≠ 0 := by
    intro z
    rw [z, ← coeff_zero_eq_eval_zero] at ev
    have h := low 0 hj
    rw [ev, norm_zero] at h
    exact hA.ne' h.symm
  let ι := algebraMap ℤ_[p] ℚ_[p]
  let u : ℚ_[p] := ι t
  let F := P.map ι
  have fu (i : ℕ) : ‖F.coeff i‖ = ‖P.coeff i‖ := by
    simp [F, ι, PadicInt.algebraMap_apply]
  have fd : F.natDegree = P.natDegree := hm.natDegree_map ι
  have fe : F.eval u = 0 := by simp only [F, u, eval_map_apply, ev, map_zero]
  have hu : 0 < ‖u‖ := (norm_pos_iff.mpr tn : 0 < ‖t‖)
  have hu1 : ‖u‖ < 1 := ht1
  let v : Valuation ℚ_[p] ℝ≥0 := NormedField.valuation
  let a : ℝ≥0 := ⟨A, hA.le⟩
  have lo (i : ℕ) (hi : i < j) : v (F.coeff i) = a := by
    apply NNReal.eq
    exact (fu i).trans (low i hi)
  have hi (i : ℕ) (hij : j ≤ i) (hid : i ≤ F.natDegree) : v (F.coeff i) = 1 := by
    apply NNReal.eq
    exact (fu i).trans (high i hij (hid.trans_eq fd))
  have sj := root_on_local_face v hj (hd.trans_eq fd.symm) (A := a)
    (show 0 < a from hA) lo hi fe (show 0 < v u from hu) (show v u < 1 from hu1)
  have slope : A = ‖u‖ ^ j := congrArg NNReal.toReal sj
  let Q : ℚ_[p][X] := C (F.coeff 0)⁻¹ * F.comp (C u * X)
  have qs : Q.Splits := (Splits.C _).mul (hs.comp_of_natDegree_le_one
    ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have nq (i : ℕ) : ‖Q.coeff i‖ = ‖P.coeff i‖ * ‖u‖ ^ i / A := by
    simp only [Q, coeff_C_mul, comp_C_mul_X_coeff, norm_mul, norm_inv, norm_pow,
      fu, low 0 hj, div_eq_mul_inv]
    ring
  have q0 : ‖Q.coeff 0‖ = 1 := by rw [nq, low 0 hj, pow_zero, mul_one, div_self hA.ne']
  have qj : ‖Q.coeff j‖ = 1 := by
    rw [nq, high j le_rfl hd, one_mul, ← slope, div_self hA.ne']
  have qlt (i : ℕ) (nz : i ≠ 0) (nj : i ≠ j) : ‖Q.coeff i‖ < 1 := by
    rw [nq, div_lt_one hA]
    rcases lt_or_gt_of_ne nj with ltj | gtj
    · rw [low i ltj]
      have hp : ‖u‖ ^ i < 1 := by
        simpa using pow_lt_pow_right_of_lt_one₀ hu hu1 (Nat.pos_of_ne_zero nz)
      simpa using mul_lt_mul_of_pos_left hp hA
    · calc
        ‖P.coeff i‖ * ‖u‖ ^ i ≤ 1 * ‖u‖ ^ i :=
          mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (pow_nonneg hu.le _)
        _ < A := by rw [one_mul, slope]; exact pow_lt_pow_right_of_lt_one₀ hu hu1 gtj
  have liftQ : Q ∈ lifts ι := by
    apply (lifts_iff_coeff_lifts Q).mpr
    intro i
    have hle : ‖Q.coeff i‖ ≤ 1 := by
      by_cases iz : i = 0
      · simpa [iz] using q0.le
      by_cases ij : i = j
      · simpa [ij] using qj.le
      exact (qlt i iz ij).le
    exact ⟨⟨Q.coeff i, hle⟩, rfl⟩
  obtain ⟨R, hR⟩ := (mem_lifts Q).mp liftQ
  have nr (i : ℕ) : ‖R.coeff i‖ = ‖Q.coeff i‖ := by
    have h := congrArg (fun f : ℚ_[p][X] => f.coeff i) hR
    change (R.map ι).coeff i = Q.coeff i at h
    rw [coeff_map] at h
    change ‖ι (R.coeff i)‖ = _
    rw [h]
  have unit_res (i : ℕ) (h : ‖Q.coeff i‖ = 1) : PadicInt.toZMod (R.coeff i) ≠ 0 := by
    intro hz'
    have hl := (face_reduction_zero_iff _).mp hz'
    rw [nr, h] at hl
    exact lt_irrefl _ hl
  apply divisor_of_binomial_reduction (K := ℚ_[p]) PadicInt.toZMod (P := R)
    (show (R.map ι).Splits from hR.symm ▸ qs) hj hjp (unit_res j qj) (unit_res 0 q0)
  ext i
  rw [coeff_map, coeff_add, coeff_C_mul_X_pow, coeff_C]
  by_cases ij : i = j
  · subst i
    simp [hj.ne']
  by_cases iz : i = 0
  · subst i
    simp [ij]
  simp only [if_neg ij, if_neg iz, zero_add]
  exact (face_reduction_zero_iff _).mpr ((nr i).trans_lt (qlt i iz ij))

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- The coefficient of degree `n-r` in the reciprocal-square node polynomial. -/
def jacobiFaceCoeff (K : Type*) [Field K] (n e : ℕ) (H : ℤ) (r : ℕ) : K :=
  (-1 : K)^r * (n.choose r : K) *
    (∏ i ∈ Finset.range r, ((H + 2 * (i : ℤ) : ℤ) : K)) /
    (∏ i ∈ Finset.range r, ((2*e + 1 + 2*i : ℕ) : K))

/-- The monic polynomial `S_H` with the rising-factorial quotient written as two products. -/
def jacobiFacePoly (K : Type*) [Field K] (n e : ℕ) (H : ℤ) : K[X] :=
  ∑ i ∈ Finset.range (n+1), monomial i (jacobiFaceCoeff K n e H (n-i))

theorem coeff_jacobiFacePoly (K : Type*) [Field K] (n e i : ℕ) (H : ℤ) :
    (jacobiFacePoly K n e H).coeff i = if i ≤ n then jacobiFaceCoeff K n e H (n-i) else 0 := by
  classical
  simp [jacobiFacePoly, finsetSum_coeff, coeff_monomial]

theorem map_jacobiFacePoly {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (n e : ℕ) (H : ℤ) : (jacobiFacePoly K n e H).map f = jacobiFacePoly L n e H := by
  classical
  have f2 : f 2 = 2 := by simpa only [one_add_one_eq_two, map_one] using f.map_add 1 1
  simp [jacobiFacePoly, Polynomial.map_sum, map_monomial, jacobiFaceCoeff, f2]

theorem jacobiFace_monic_degree (K : Type*) [Field K] (n e : ℕ) (H : ℤ) :
    IsMonicOfDegree (jacobiFacePoly K n e H) n := by
  apply (isMonicOfDegree_iff _ _).mpr
  constructor
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [coeff_jacobiFacePoly, hi.not_ge]
  · simp [coeff_jacobiFacePoly, jacobiFaceCoeff]

private theorem jacobiFace_exception_unique {p n e k i : ℕ} {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hk : k < n) (hi : i < n) (hne : i ≠ k)
    (div : (p : ℤ) ∣ H + 2*(k : ℤ)) : ¬(p : ℤ) ∣ H + 2*(i : ℤ) := by
  intro di
  rcases lt_or_gt_of_ne hne with ilt | igt
  · have hd := dvd_sub div di
    have h := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hd
    omega
  · have hd := dvd_sub di div
    have h := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hd
    omega

/-- A product of `r` numerator factors has the norm of its unique nonunit factor
exactly when that factor has index below `r`. The denominator and binomial are units. -/
theorem jacobiFace_coeff_norm {p n e k r : ℕ} [Fact p.Prime] {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hk : k < n) (hr : r ≤ n)
    (div : (p : ℤ) ∣ H + 2*(k : ℤ)) :
    ‖jacobiFaceCoeff ℚ_[p] n e H r‖ =
      if k < r then ‖((H + 2*(k : ℤ) : ℤ) : ℚ_[p])‖ else 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hnp : n < p := by omega
  have chooseUnit : ‖(n.choose r : ℚ_[p])‖ = 1 := by
    apply Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr ?_)
    intro h
    have d : p ∣ n.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hr]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact hnp.not_ge (hp.dvd_factorial.mp d)
  have denom : (∏ i ∈ Finset.range r, ‖((2*e + 1 + 2*i : ℕ) : ℚ_[p])‖) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hir := Finset.mem_range.mp hi
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have num (i : ℕ) (hi : i ∈ Finset.range r) (hik : i ≠ k) :
      ‖((H + 2*(i : ℤ) : ℤ) : ℚ_[p])‖ = 1 := by
    apply le_antisymm (Padic.norm_int_le_one _)
    apply le_of_not_gt
    exact fun h => jacobiFace_exception_unique bound hk ((Finset.mem_range.mp hi).trans_le hr)
      hik div (Padic.norm_intCast_lt_one_iff.mp h)
  simp only [jacobiFaceCoeff, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    chooseUnit, one_mul, norm_prod, denom, div_one]
  split_ifs with h
  · exact Finset.prod_eq_single_of_mem k (Finset.mem_range.mpr h) num
  · exact Finset.prod_eq_one fun i hi => num i hi (by have := Finset.mem_range.mp hi; omega)

/-- A rational splitting of `S_H` forces `j ∣ p-1` whenever its progression contains
a nonzero multiple of `p` at index `n-j`. The integer `H` may be negative. -/
theorem jacobiFace_degree_dvd {p n e j : ℕ} [Fact p.Prime] {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hj : 0 < j) (hjn : j ≤ n)
    (div : (p : ℤ) ∣ H + 2*((n-j : ℕ) : ℤ)) (nz : H + 2*((n-j : ℕ) : ℤ) ≠ 0)
    (split : (jacobiFacePoly ℚ n e H).Splits) : j ∣ p-1 := by
  classical
  let F := jacobiFacePoly ℚ_[p] n e H
  let ι := algebraMap ℤ_[p] ℚ_[p]
  let A := ‖((H + 2*((n-j : ℕ) : ℤ) : ℤ) : ℚ_[p])‖
  have a0 : 0 < A := norm_pos_iff.mpr (by exact_mod_cast nz)
  have a1 : A < 1 := Padic.norm_intCast_lt_one_iff.mpr div
  have normF (i : ℕ) (hi : i ≤ n) : ‖F.coeff i‖ = if i < j then A else 1 := by
    rw [show F = _ from rfl, coeff_jacobiFacePoly, if_pos hi,
      jacobiFace_coeff_norm (k := n-j) bound (by omega) (by omega) div]
    have he : n-j < n-i ↔ i < j := by omega
    simp only [he, A]
  have liftF : F ∈ lifts ι := by
    apply (lifts_iff_coeff_lifts F).mpr
    intro i
    have hle : ‖F.coeff i‖ ≤ 1 := by
      by_cases hi : i ≤ n
      · rw [normF i hi]
        split_ifs <;> first | exact a1.le | rfl
      · simp [F, coeff_jacobiFacePoly, hi]
    exact ⟨⟨F.coeff i, hle⟩, rfl⟩
  obtain ⟨R, hR⟩ := (mem_lifts F).mp liftF
  have inj := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have fm : IsMonicOfDegree F n := jacobiFace_monic_degree _ _ _ _
  have rm : R.Monic := (inj.monic_map_iff).mpr (hR.symm ▸ fm.monic)
  have rd : R.natDegree = n := (rm.natDegree_map ι).symm.trans ((congrArg natDegree hR).trans fm.natDegree_eq)
  have rs : (R.map ι).Splits := by
    rw [hR, show F = _ from (map_jacobiFacePoly (algebraMap ℚ ℚ_[p]) n e H).symm]
    exact split.map _
  have normR (i : ℕ) : ‖R.coeff i‖ = ‖F.coeff i‖ := by
    change ‖ι (R.coeff i)‖ = _
    rw [← coeff_map, hR]
  apply divisor_of_padic_local_face rm rs hj (by omega) (by omega) a0 a1
  · intro i hi
    rw [normR, normF i (by omega), if_pos hi]
  · intro i hi hd
    rw [normR, normF i (by omega), if_neg (by omega)]

theorem jacobiFace_factorization {p n e j : ℕ} [Fact p.Prime] {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hj : 0 < j) (hjn : j ≤ n)
    (div : (p : ℤ) ∣ H + 2*((n-j : ℕ) : ℤ)) (nz : H + 2*((n-j : ℕ) : ℤ) ≠ 0)
    (split : (jacobiFacePoly ℚ n e H).Splits) : j ∣ (H + 2*((n-j : ℕ) : ℤ)).natAbs.factorization p := by
  classical
  let F := jacobiFacePoly ℚ_[p] n e H
  let ι := algebraMap ℤ_[p] ℚ_[p]
  let A := ‖((H + 2*((n-j : ℕ) : ℤ) : ℤ) : ℚ_[p])‖
  have a0 : 0 < A := norm_pos_iff.mpr (by exact_mod_cast nz)
  have a1 : A < 1 := Padic.norm_intCast_lt_one_iff.mpr div
  have normF (i : ℕ) (hi : i ≤ n) : ‖F.coeff i‖ = if i < j then A else 1 := by
    rw [show F = _ from rfl, coeff_jacobiFacePoly, if_pos hi,
      jacobiFace_coeff_norm (k := n-j) bound (by omega) (by omega) div]
    have he : n-j < n-i ↔ i < j := by omega
    simp only [he, A]
  have liftF : F ∈ lifts ι := by
    apply (lifts_iff_coeff_lifts F).mpr
    intro i
    have hle : ‖F.coeff i‖ ≤ 1 := by
      by_cases hi : i ≤ n
      · rw [normF i hi]
        split_ifs <;> first | exact a1.le | rfl
      · simp [F, coeff_jacobiFacePoly, hi]
    exact ⟨⟨F.coeff i, hle⟩, rfl⟩
  obtain ⟨R, hR⟩ := (mem_lifts F).mp liftF
  have inj := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have fm : IsMonicOfDegree F n := jacobiFace_monic_degree _ _ _ _
  have rm : R.Monic := (inj.monic_map_iff).mpr (hR.symm ▸ fm.monic)
  have rd : R.natDegree = n := (rm.natDegree_map ι).symm.trans ((congrArg natDegree hR).trans fm.natDegree_eq)
  have rs : (R.map ι).Splits := by
    rw [hR, show F = _ from (map_jacobiFacePoly (algebraMap ℚ ℚ_[p]) n e H).symm]
    exact split.map _
  have normR (i : ℕ) : ‖R.coeff i‖ = ‖F.coeff i‖ := by
    change ‖ι (R.coeff i)‖ = _
    rw [← coeff_map, hR]
  obtain ⟨x,hx,slope⟩ : ∃ x : ℚ_[p], x≠0 ∧ A=‖x‖^j := by
    apply jacobi_local_slope rm rs hj (by omega) (by omega) a0 a1
    · intro i hi
      rw [normR, normF i (by omega), if_pos hi]
    · intro i hi hd
      rw [normR, normF i (by omega), if_neg (by omega)]

  let M:=H+2*((n-j:ℕ):ℤ)
  have mz : (M:ℚ_[p]) ≠ 0 := by exact_mod_cast nz
  have eqv : (M:ℚ_[p]).valuation = (x^j).valuation := by
    apply neg_injective
    apply (zpow_right_strictMono₀ (show (1:ℝ)<p by exact_mod_cast (Fact.out : p.Prime).one_lt)).injective
    dsimp only
    rw [← Padic.norm_eq_zpow_neg_valuation mz, ← Padic.norm_eq_zpow_neg_valuation (pow_ne_zero _ hx),norm_pow]
    exact slope
  rw [Padic.valuation_intCast,Padic.valuation_pow x] at eqv
  rw [Nat.factorization_def _ (Fact.out : p.Prime)]
  change j ∣ padicValNat p M.natAbs
  change ((padicValNat p M.natAbs:ℕ):ℤ) = _ at eqv
  have ea := congrArg Int.natAbs eqv
  exact ⟨x.valuation.natAbs,by simpa [Int.natAbs_mul,mul_comm] using ea⟩

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

theorem jacobi_face_successor (n e r : ℕ) (H : ℤ) (hr : r ≤ n) :
    ((r:ℝ)+1)*(2*e+1+2*r)*jacobiFaceCoeff ℝ n e H (r+1) =
      -((n:ℝ)-r)*((H:ℝ)+2*r)*jacobiFaceCoeff ℝ n e H r := by
  have bin : (n.choose (r+1):ℝ)*((r:ℝ)+1)=(n.choose r:ℝ)*((n:ℝ)-r) := by
    have cn := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq n r)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hr] using cn
  let D : ℝ := ∏ i ∈ Finset.range r, ((2*e+1+2*i : ℕ):ℝ)
  let A : ℝ := ∏ i ∈ Finset.range r, ((H+2*(i:ℤ):ℤ):ℝ)
  let s : ℝ := (-1:ℝ)^r
  have d0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
  have f0 : (2*(e:ℝ)+1+2*r) ≠ 0 := by positivity
  simp only [jacobiFaceCoeff,Finset.prod_range_succ,pow_succ]
  change _ * (s * -1 * _ * (A * _) / (D * _)) = _ * (s * _ * A / D)
  push_cast
  calc
    _ = -(s*A*((H:ℝ)+2*r)/D)*((n.choose (r+1):ℝ)*((r:ℝ)+1)) := by
      field_simp [d0,f0] <;> ring
    _ = _ := by rw [bin]; ring

/-- The coefficients of the real nodal equation, read in parity order, give
the explicit rising-factorial formula used by the prime obstruction. -/
theorem jacobi_nodal_coefficients {P : ℝ[X]} (d n e : ℕ) (he : e ≤ 1)
    (ode : jacobiDefect ((d:ℝ)-1)
      ((2*(n:ℝ)+e)*(2*n+e+d-2)) P = 0) :
    ∀ r ≤ n, P.coeff (2*r+e) =
      P.coeff e * jacobiFaceCoeff ℝ n e ((d:ℤ)+2*n-2+2*e) r := by
  intro r
  induction r with
  | zero => simp [jacobiFaceCoeff]
  | succ r ih =>
    intro hr
    have hrn : r ≤ n := by omega
    have eqn := congrArg (fun p : ℝ[X] => p.coeff (2*r+e)) ode
    simp only [coeff_jacobiDefect,coeff_zero] at eqn
    rw [ih hrn] at eqn
    let H : ℤ := (d:ℤ)+2*n-2+2*e
    have step := jacobi_face_successor n e r H hrn
    dsimp [H] at step
    push_cast at eqn step
    have ij : 2*(r+1)+e = 2*r+e+2 := by omega
    rw [ij]
    have fpos : 2*((r:ℝ)+1)*(2*e+1+2*r) ≠ 0 := by positivity
    apply mul_left_cancel₀ fpos
    interval_cases e
    · push_cast at *
      linear_combination eqn - 2 * P.coeff 0 * step
    · push_cast at *
      linear_combination eqn - 2 * P.coeff 1 * step

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

theorem parity_polynomial_expansion {P : ℝ[X]} {n e : ℕ} (he : e ≤ 1)
    (deg : P.natDegree=2*n+e) (wrong : ∀ k, k%2 ≠ e → P.coeff k=0) :
    P = ∑ r ∈ Finset.range (n+1), monomial (2*r+e) (P.coeff (2*r+e)) := by
  classical
  ext k
  rw [finsetSum_coeff]
  by_cases good : k%2=e ∧ k ≤ 2*n+e
  · rw [Finset.sum_eq_single (k/2)]
    · rw [show 2*(k/2)+e=k by omega,coeff_monomial]; simp
    · intro r _ diff
      simp [coeff_monomial,show 2*r+e ≠ k by omega]
    · intro no
      have : k/2 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
      contradiction
  · have z : P.coeff k=0 := by
      by_cases h : k%2=e
      · apply coeff_eq_zero_of_natDegree_lt
        omega
      · exact wrong k h
    rw [z]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    have := Finset.mem_range.mp hr
    simp [coeff_monomial,show 2*r+e ≠ k by omega]

theorem reciprocal_root_descent {P : ℝ[X]} {n e : ℕ} {H : ℤ}
    (p0 : P ≠ 0) (spl : P.Splits)
    (sqrat : ∀ y : ℝ, P.eval y=0 → ∃ q : ℚ, (q:ℝ)=y^2)
    (expansion : P = ∑ r ∈ Finset.range (n+1),
      monomial (2*r+e) (P.coeff e * (jacobiFaceCoeff ℚ n e H r : ℝ))) :
    (jacobiFacePoly ℚ n e H).Splits := by
  let J := jacobiFacePoly ℚ n e H
  have transform (x : ℂ) (nz : x ≠ 0) :
      aeval x P = (P.coeff e : ℂ)* x^(2*n+e)*aeval ((x^2)⁻¹) J := by
    calc
      aeval x P = ∑ r ∈ Finset.range (n+1),
          (P.coeff e : ℂ)*(jacobiFaceCoeff ℚ n e H r : ℂ)*x^(2*r+e) := by
        conv_lhs => rw [expansion, map_sum]
        apply Finset.sum_congr rfl
        intro r _
        simp [aeval_monomial]
      _ = _ := by
        simp only [J,jacobiFacePoly,map_sum,aeval_monomial,eq_ratCast,Finset.mul_sum]
        rw [← Finset.sum_range_reflect (fun r => (P.coeff e : ℂ) *
          (jacobiFaceCoeff ℚ n e H r : ℂ)*x^(2*r+e))]
        apply Finset.sum_congr rfl
        intro i hi
        have hn : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        simp only [Nat.add_sub_cancel]
        have power : x^(2*n+e) = x^(2*(n-i)+e)*(x^2)^i := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        rw [power,inv_pow]
        field_simp [nz] <;> ring
  apply Splits.of_splits_map_of_injective (algebraMap ℚ ℂ).injective (IsAlgClosed.splits _)
  intro z hz
  by_cases z0 : z=0
  · exact ⟨0,by simp [z0]⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ (by decide : 0 < 2)
  have nz : x ≠ 0 := fun h => (inv_ne_zero z0) (by simpa [h] using hx.symm)
  have sz : (x^2)⁻¹ = z := by rw [hx,inv_inv]
  have jz : aeval z J = 0 := by
    rw [← eval_map_algebraMap]
    exact isRoot_of_mem_roots hz
  have px : (P.map (algebraMap ℝ ℂ)).IsRoot x := by
    rw [IsRoot.def,eval_map_algebraMap,transform x nz,sz,jz,mul_zero]
  obtain ⟨y,hy⟩ := spl.mem_range_of_isRoot p0 px
  have py : P.eval y=0 := by
    rw [← hy,IsRoot.def,eval_map_apply] at px
    exact (algebraMap ℝ ℂ).injective (px.trans (map_zero _).symm)
  obtain ⟨q,hq⟩ := sqrat y py
  refine ⟨q⁻¹,?_⟩
  rw [map_inv₀,← sz]
  congr 1
  rw [← hy,eq_ratCast]
  change (q:ℂ) = (y:ℂ)^2
  simpa only [Complex.ofReal_ratCast,Complex.ofReal_pow] using congrArg Complex.ofReal hq

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

private def stepProduct (a : ℚ) (r : ℕ) := ∏ i ∈ Finset.range r, (a+2*i)

private theorem stepProduct_last (a : ℚ) (r : ℕ) :
    stepProduct a (r+1) = stepProduct a r * (a+2*r) := Finset.prod_range_succ _ _

private theorem stepProduct_first (a : ℚ) (r : ℕ) :
    stepProduct a (r+1) = stepProduct (a+2) r * a := by
  rw [stepProduct, Finset.prod_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring

private theorem stepProduct_pos {c : ℚ} (hc : 0 < c) (r : ℕ) : 0 < stepProduct c r := by
  apply Finset.prod_pos
  intro i _
  positivity

private def ratio (a c : ℚ) (r : ℕ) := stepProduct a r / stepProduct c r

private theorem ratio_first (a c : ℚ) (r : ℕ) :
    ratio a c (r+1) = a/c * ratio (a+2) (c+2) r := by
  simp only [ratio, stepProduct_first, mul_div_mul_comm]
  ring

private def transform (a c : ℚ) (n : ℕ) :=
  ∑ r ∈ Finset.range (n+1), (n.choose r : ℚ) * ((-1)^r * ratio a c r)

private theorem transform_succ (a c : ℚ) (n : ℕ) :
    transform a c (n+1) = transform a c n - a/c * transform (a+2) (c+2) n := by
  unfold transform
  rw [Finset.sum_choose_succ_mul (fun r _ => (-1)^r * ratio a c r), Finset.mul_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [ratio_first, pow_succ]
  ring

private theorem reflected_ratio_succ (a c : ℚ) (hc : 0 < c) (n : ℕ) :
    ratio (c-a) c n - a/c * ratio (c-a) (c+2) n = ratio (c-a) c (n+1) := by
  have hd0 := (stepProduct_pos hc n).ne'
  have hd1 := (stepProduct_pos (by linarith : 0 < c+2) n).ne'
  have hlast : 0 < c+2*(n : ℚ) := by positivity
  have pivot : stepProduct (c+2) n * c = stepProduct c n * (c+2*n) :=
    (stepProduct_first c n).symm.trans (stepProduct_last c n)
  simp only [ratio, stepProduct_last]
  field_simp [hd0, hd1, hc.ne', hlast.ne']
  linear_combination (a * stepProduct (c-a) n) * pivot

/-- Finite Chu--Vandermonde with step two. This evaluates the binomial transform
that occurs in every coefficient of `S_H(1-X)`. -/
theorem jacobi_reflection_sum (a c : ℚ) (hc : 0 < c) (n : ℕ) :
    (∑ r ∈ Finset.range (n+1), (n.choose r : ℚ) *
      ((-1)^r * ((∏ i ∈ Finset.range r, (a+2*i))/(∏ i ∈ Finset.range r, (c+2*i))))) =
    (∏ i ∈ Finset.range n, (c-a+2*i))/(∏ i ∈ Finset.range n, (c+2*i)) := by
  change transform a c n = ratio (c-a) c n
  induction n generalizing a c with
  | zero => simp [transform, ratio, stepProduct]
  | succ n ih =>
    rw [transform_succ, ih a c hc, ih (a+2) (c+2) (by linarith),
      show c+2-(a+2)=c-a by ring]
    exact reflected_ratio_succ a c hc n

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

private theorem mirror_power_coeff (k t : ℕ) :
    ((1-X : ℚ[X])^k).coeff t = (k.choose t : ℚ)*(-1)^t := by
  have he : ((1+X : ℚ[X])^k).comp (C (-1)*X) = (1-X)^k := by
    simp [pow_comp, add_comp, sub_eq_add_neg]
  rw [← he, comp_C_mul_X_coeff, coeff_one_add_X_pow]

theorem jacobi_reflection_polynomial (n e : ℕ) (H : ℤ) :
    (jacobiFacePoly ℚ n e H).comp (1-X) = C ((-1 : ℚ)^n)*jacobiFacePoly ℚ n e (2*(e : ℤ)+1-H) := by
  classical
  let c : ℚ := 2*(e : ℚ)+1
  let q (a : ℚ) (r : ℕ) := (∏ i ∈ Finset.range r, (a+2*i))/(∏ i ∈ Finset.range r, (c+2*i))
  have jc (a : ℤ) (r : ℕ) : jacobiFaceCoeff ℚ n e a r = (-1)^r*(n.choose r : ℚ)*q a r := by
    simp [jacobiFaceCoeff, q, c, div_eq_mul_inv, mul_assoc]
  have hc : 0 < c := by dsimp [c]; positivity
  ext t
  have lhs : ((jacobiFacePoly ℚ n e H).comp (1-X)).coeff t =
      ∑ r ∈ Finset.range (n+1), jacobiFaceCoeff ℚ n e H r * (((n-r).choose t : ℚ)*(-1)^t) := by
    simp only [jacobiFacePoly, sum_comp, monomial_comp, finsetSum_coeff, coeff_C_mul, mirror_power_coeff]
    rw [← Finset.sum_range_reflect (fun r => jacobiFaceCoeff ℚ n e H r * (((n-r).choose t : ℚ)*(-1)^t))]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [show n-(n-i)=i by omega]
  rw [lhs, coeff_C_mul, coeff_jacobiFacePoly]
  by_cases ht : t ≤ n
  · rw [if_pos ht, jc]
    have scale (r : ℕ) (hr : r ≤ n) : (n.choose r : ℚ)*((n-r).choose t : ℚ) =
        (n.choose t : ℚ)*((n-t).choose r : ℚ) := by
      by_cases h : t ≤ n-r
      · have z := Nat.choose_mul (n := n) (k := n-r) (s := t) h
        rw [Nat.choose_symm hr, show n-r-t=n-t-r by omega,
          Nat.choose_symm (by omega : r ≤ n-t)] at z
        exact_mod_cast z
      · simp [Nat.choose_eq_zero_of_lt (by omega : n-r < t), Nat.choose_eq_zero_of_lt (by omega : n-t < r)]
    let v (r : ℕ) := ((n-t).choose r : ℚ)*((-1)^r*q H r)
    have hs : (∑ r ∈ Finset.range (n+1), jacobiFaceCoeff ℚ n e H r * (((n-r).choose t : ℚ)*(-1)^t)) =
        ((-1)^t*(n.choose t : ℚ))*∑ r ∈ Finset.range (n-t+1), v r := by
      have cut : (∑ r ∈ Finset.range (n-t+1), v r) = ∑ r ∈ Finset.range (n+1), v r := by
        apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
        intro i _ hi
        have h : n-t < i := by
          simp only [Finset.mem_range, not_lt] at hi
          omega
        simp [v, Nat.choose_eq_zero_of_lt h]
      rw [cut, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [jc]
      dsimp [v]
      linear_combination (-1 : ℚ)^r*q H r*(-1)^t * scale r (by have := Finset.mem_range.mp hr; omega)
    have vd : (∑ r ∈ Finset.range (n-t+1), v r) = q (c-H) (n-t) := jacobi_reflection_sum H c hc (n-t)
    have sig : (-1 : ℚ)^n * (-1)^(n-t) = (-1)^t := by
      rw [← pow_add, show n+(n-t)=2*(n-t)+t by omega, pow_add, pow_mul]
      norm_num
    rw [hs, vd, Nat.choose_symm ht, show ((2*(e : ℤ)+1-H : ℤ) : ℚ) = c-H by dsimp [c]; norm_cast]
    linear_combination -((n.choose t : ℚ)*q (c-H) (n-t))*sig
  · rw [if_neg ht, mul_zero]
    apply Finset.sum_eq_zero
    intro r _
    simp [Nat.choose_eq_zero_of_lt (by omega : n-r < t)]

theorem jacobi_reflected_splits {n e : ℕ} {H : ℤ} (s : (jacobiFacePoly ℚ n e H).Splits) :
    (jacobiFacePoly ℚ n e (2*(e : ℤ)+1-H)).Splits := by
  have h := s.comp_of_natDegree_le_one (g := 1-X) ((natDegree_sub_le _ _).trans (by simp))
  rw [jacobi_reflection_polynomial] at h
  exact (splits_mul_iff_right (C_ne_zero.mpr (pow_ne_zero _ (by norm_num : (-1 : ℚ) ≠ 0))) (Splits.C _)).mp h

end StiffArithmetic
end

noncomputable section
open Polynomial

namespace StiffArithmetic

/-- Polynomial used in the public reduction, including its Fermat-power inverse. -/
def nodePolynomial (p n N i : ℕ) : (ZMod p)[X] :=
  ∑ r ∈ Finset.range (n+1), C ((-1:ZMod p)^r * (n.choose r:ZMod p) * (i.choose r:ZMod p) *
      (N.choose r:ZMod p)^(p-2)) * X^(n-r)

theorem nodePolynomial_coeff {p n N i r : ℕ} (hr : r ≤ n) :
    (nodePolynomial p n N i).coeff (n-r) =
      (-1:ZMod p)^r * (n.choose r:ZMod p) * (i.choose r:ZMod p) * (N.choose r:ZMod p)^(p-2) := by
  classical
  simp only [nodePolynomial,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b hb hbr
    have hb' := Finset.mem_range.mp hb
    simp [show n-r ≠ n-b by omega]
  · simp [Finset.mem_range,hr]

theorem nodePolynomial_coeff_gt {p n N i t : ℕ} (ht : n < t) :
    (nodePolynomial p n N i).coeff t = 0 := by
  classical
  simp only [nodePolynomial,finsetSum_coeff,coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro b _
  simp [show t ≠ n-b by omega]


end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic
private theorem jacobi_residue_exists {p : ℕ} [Fact p.Prime] (hp : 2 < p) (H : ℤ) :
    ∃ i : ℕ, i < p ∧ (p : ℤ) ∣ H + 2*(i : ℤ) := by
  let x : ZMod p := -(H : ZMod p)/2
  refine ⟨x.val, x.val_lt, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hn : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  dsimp [x]
  field_simp [hn] <;> ring

/-- The two congruences in the order certificate, for the original and reflected
Jacobi parameters in dimension `d`. -/
theorem jacobi_residue_divisors {p d n e : ℕ} [Fact p.Prime] (hd : 3 ≤ d) (hn : 3 ≤ n)
    (bound : 2*n+2*e-1 < p) (H : ℤ) (param : H = (d : ℤ)+2*n-2+2*e)
    (s : (jacobiFacePoly ℚ n e H).Splits)
    (s' : (jacobiFacePoly ℚ n e (2*(e : ℤ)+1-H)).Splits)
    {i : ℕ} (residue : (p : ℤ) ∣ H+2*(i : ℤ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n →
      (i+j=n ∨ i=((p-1)/2-e-n)+j) → j ∣ p-1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨b, hb⟩ := hp.odd_of_ne_two (by omega)
  intro j hj hjn branches
  rcases branches with h | h
  · apply jacobiFace_degree_dvd bound (by omega) hjn _ _ s
    · simpa [show n-j=i by omega] using residue
    · omega
  · apply jacobiFace_degree_dvd bound (by omega) hjn _ _ s'
    · have he : (2*(e : ℤ)+1-H)+2*((n-j : ℕ) : ℤ) = (p : ℤ) - (H+2*(i : ℤ)) := by omega
      rw [he]
      exact dvd_sub (dvd_refl _) residue
    · omega

private theorem jacobi_progression_product {K : Type*} [Field K] (a r : ℕ) :
    (∏ q ∈ Finset.range r, (2*(q : K)-2*(a : K))) = (-2 : K)^r * (a.descFactorial r : K) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, pow_succ]
    by_cases h : r ≤ a
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
      ring
    · rw [Nat.descFactorial_of_lt (by omega : a < r), Nat.descFactorial_of_lt (by omega : a < r+1)]
      simp

/-- Modulo `p`, the finite-field node polynomial in H2 is exactly `S_H`. -/
theorem jacobiFace_eq_nodePolynomial {p n e N i : ℕ} [Fact p.Prime] {H : ℤ}
    (hp : 2 < p) (hn : n ≤ N) (hN : N < p) (paramN : 2*N+2*e+1=p)
    (ri : (p : ℤ) ∣ H+2*(i : ℤ)) : jacobiFacePoly (ZMod p) n e H = nodePolynomial p n N i := by
  classical
  have hp' : p.Prime := Fact.out
  have two : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have hHi : (H : ZMod p)+2*(i : ZMod p)=0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ri
  have hNe : 2*(N : ZMod p)+2*(e : ZMod p)+1=0 := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) paramN
    simpa using h
  ext t
  by_cases ht : t ≤ n
  · let r := n-t
    have hr : r ≤ n := by dsimp [r]; omega
    have hrt : n-r=t := by dsimp [r]; omega
    have c := nodePolynomial_coeff (p := p) (N := N) (i := i) hr
    rw [hrt] at c
    rw [coeff_jacobiFacePoly, if_pos ht, c]
    change jacobiFaceCoeff (ZMod p) n e H r = _
    have num : (∏ q ∈ Finset.range r, ((H + 2*(q : ℤ) : ℤ) : ZMod p)) =
        (-2 : ZMod p)^r * (i.descFactorial r : ZMod p) := by
      rw [← jacobi_progression_product]
      apply Finset.prod_congr rfl
      intro q _
      push_cast
      linear_combination hHi
    have den : (∏ q ∈ Finset.range r, ((2*e+1+2*q : ℕ) : ZMod p)) =
        (-2 : ZMod p)^r * (N.descFactorial r : ZMod p) := by
      rw [← jacobi_progression_product]
      apply Finset.prod_congr rfl
      intro q _
      push_cast
      linear_combination hNe
    have fac : (r.factorial : ZMod p) ≠ 0 := (CharP.cast_eq_zero_iff _ p _).not.mpr
      (fun h => (by omega : r < p).not_ge (hp'.dvd_factorial.mp h))
    have ch : (N.choose r : ZMod p) ≠ 0 := by
      apply (CharP.cast_eq_zero_iff _ p _).not.mpr
      intro dv
      have div : p ∣ N.factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (hr.trans hn)]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _
      exact hN.not_ge (hp'.dvd_factorial.mp div)
    have cn : (N.choose r : ZMod p)*(N.choose r : ZMod p)^(p-2) = 1 := by
      rw [← pow_succ', show p-2+1=p-1 by omega]
      exact ZMod.pow_card_sub_one_eq_one ch
    rw [jacobiFaceCoeff, num, den, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul]
    have s : (-2 : ZMod p)^r ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr two)
    apply (div_eq_iff (mul_ne_zero s (mul_ne_zero fac ch))).mpr
    linear_combination -((-1 : ZMod p)^r * (n.choose r : ZMod p) * (i.choose r : ZMod p) *
      (-2 : ZMod p)^r * (r.factorial : ZMod p)) * cn
  · rw [coeff_jacobiFacePoly, if_neg ht, nodePolynomial_coeff_gt (by omega)]

private def jacobiNumerator (n r : ℕ) (H : ℤ) : ℤ :=
  (-1)^r * (n.choose r : ℤ) * ∏ i ∈ Finset.range r, (H+2*(i : ℤ))

private def jacobiDenominator (e r : ℕ) : ℕ := ∏ i ∈ Finset.range r, (2*e+1+2*i)

private theorem jacobi_quotient (K : Type*) [Field K] (n e r : ℕ) (H : ℤ) :
    jacobiFaceCoeff K n e H r = (jacobiNumerator n r H : K)/(jacobiDenominator e r : K) := by
  simp [jacobiFaceCoeff, jacobiNumerator, jacobiDenominator]

/-- Reducing the rationally split polynomial preserves splitting. Multiplying each
coefficient by its integral denominator identifies its reduction even when the
numerator vanishes modulo the prime. -/
theorem jacobiFace_splits_mod {p n e : ℕ} [Fact p.Prime] {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hs : (jacobiFacePoly ℚ n e H).Splits) :
    (jacobiFacePoly (ZMod p) n e H).Splits := by
  classical
  let ι := algebraMap ℤ_[p] ℚ_[p]
  let F := jacobiFacePoly ℚ_[p] n e H
  have hden (r : ℕ) (hr : r ≤ n) : (jacobiDenominator e r : ZMod p) ≠ 0 := by
    rw [jacobiDenominator, Nat.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hir := Finset.mem_range.mp hi
    exact (CharP.cast_eq_zero_iff _ p _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hnorm (r : ℕ) (hr : r ≤ n) : ‖(jacobiDenominator e r : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      ((CharP.cast_eq_zero_iff (ZMod p) p _).not.mp (hden r hr)))
  have lf : F ∈ lifts ι := by
    apply (lifts_iff_coeff_lifts F).mpr
    intro i
    refine ⟨⟨F.coeff i, ?_⟩, rfl⟩
    by_cases hi : i ≤ n
    · rw [show F = _ from rfl, coeff_jacobiFacePoly, if_pos hi, jacobi_quotient, norm_div,
        hnorm _ (Nat.sub_le _ _), div_one]
      exact Padic.norm_int_le_one _
    · simp [F, coeff_jacobiFacePoly, hi]
  obtain ⟨R,hR⟩ := (mem_lifts F).mp lf
  have fs : (R.map ι).Splits := by
    rw [hR, show F = _ from (map_jacobiFacePoly (algebraMap ℚ ℚ_[p]) n e H).symm]
    exact hs.map _
  have hc (i : ℕ) : ι (R.coeff i) = (jacobiFacePoly ℚ_[p] n e H).coeff i := by
    rw [← coeff_map, hR]
  have eq : R.map PadicInt.toZMod = jacobiFacePoly (ZMod p) n e H := by
    ext i
    rw [coeff_map, coeff_jacobiFacePoly]
    by_cases hi : i ≤ n
    · rw [if_pos hi, jacobi_quotient]
      let r := n-i
      have hpD : (jacobiDenominator e r : ℚ_[p]) ≠ 0 := by
        intro h
        have hu := hnorm r (Nat.sub_le _ _)
        simp [h] at hu
      have rel : R.coeff i * (jacobiDenominator e r : ℤ_[p]) = (jacobiNumerator n r H : ℤ_[p]) := by
        apply IsFractionRing.injective ℤ_[p] ℚ_[p]
        change ι _ = ι _
        rw [map_mul, map_natCast, map_intCast, hc i, coeff_jacobiFacePoly, if_pos hi, jacobi_quotient]
        exact div_mul_cancel₀ _ hpD
      apply (eq_div_iff (hden r (Nat.sub_le _ _))).mpr
      simpa only [map_mul, map_natCast, map_intCast] using congrArg PadicInt.toZMod rel
    · rw [if_neg hi]
      have rc : R.coeff i = 0 := by
        apply IsFractionRing.injective ℤ_[p] ℚ_[p]
        change ι _ = ι _
        rw [map_zero, hc i, coeff_jacobiFacePoly, if_neg hi]
      rw [rc, map_zero]
  rw [← eq]
  exact splits_after_reduction (K := ℚ_[p]) _ R fs

/-- All arithmetic claims in H2 follow from rational splitting at the dimension
parameter and its reflection. -/
theorem jacobi_arithmetic_certificate {p d n e : ℕ} [Fact p.Prime] (hd : 3 ≤ d) (hn : 3 ≤ n)
    (bound : 2*n+2*e-1 < p) (H : ℤ) (param : H = (d : ℤ)+2*n-2+2*e)
    (s : (jacobiFacePoly ℚ n e H).Splits)
    (s' : (jacobiFacePoly ℚ n e (2*(e : ℤ)+1-H)).Splits) :
    ∃ i : ℕ, i < p ∧ (nodePolynomial p n ((p-1)/2-e) i).Splits ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ n → (i+j=n ∨ i=((p-1)/2-e-n)+j) → j ∣ p-1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨b,hb⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨i,hi,hri⟩ := jacobi_residue_exists (p := p) (by omega) H
  refine ⟨i, hi, ?_, jacobi_residue_divisors hd hn bound H param s s' hri⟩
  rw [← jacobiFace_eq_nodePolynomial (H := H) (e := e) (by omega) (by omega) (by omega)
    (by omega) hri]
  exact jacobiFace_splits_mod bound s

end StiffArithmetic
end
noncomputable section
namespace StiffArithmetic
open OMA.R_arxiv_2504_17184_R1

def rational_reciprocal_nodes : Prop := ∀ d m : ℕ, 3 ≤ d → 6 ≤ m →
  (∃ pts : Finset (EuclideanSpace ℝ (Fin d)), OMA.S_arxiv_2504_17184.IsStiff d m pts) →
  let n := m/2
  let e := m%2
  (jacobiFacePoly ℚ n e ((d : ℤ)+2*n-2+2*e)).Splits

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- Every hypothetical stiff design in the target range yields the rational
splitting required by the local prime obstruction. -/
theorem geometry_reciprocal_nodes : rational_reciprocal_nodes := by
  classical
  intro d m hd hm ⟨pts,stiff⟩
  obtain ⟨_,S,w,_,_,card,pos,mass,pearson,_⟩ := stiff_pearson_rule (by omega) stiff
  let n := m/2
  let e := m%2
  let H : ℤ := (d:ℤ)+2*n-2+2*e
  let b : ℚ := (d:ℚ)-1
  let P := nodalPolynomial S
  have he : e ≤ 1 := by dsimp [e]; omega
  have nm : 2*n+e=m := by dsimp [n,e]; omega
  have hb : 1 < b := by
    dsimp [b]
    have lower : (3:ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have realb : (b:ℝ)=(d:ℝ)-1 := by simp [b]
  rw [← realb] at pearson
  have nz (z : ℝ) (hz : z ∈ S) : (w z:ℝ) ≠ 0 := by exact_mod_cast (pos z hz).ne'
  have ode := nodal_jacobi_equation ne pearson nz
  have deg : P.natDegree=m := by simp [P,nodalPolynomial,card]
  have mon : P.Monic := monic_prod_X_sub_C _ _
  change (1-X^2)*P.derivative.derivative =
    C (b:ℝ)*X*P.derivative - C ((S.card:ℝ)*(S.card+(b:ℝ)-1))*P at ode
  rw [card] at ode
  have defect : jacobiDefect (b:ℝ) ((m:ℝ)*(m+(b:ℝ)-1)) P=0 := by
    unfold jacobiDefect
    linear_combination ode
  have par := (jacobi_rational_and_parity hb.le mon deg defect).2.1
  have defect' : jacobiDefect ((d:ℝ)-1)
      ((2*(n:ℝ)+e)*(2*n+e+d-2)) P=0 := by
    have mn : (m:ℝ)=2*n+e := by exact_mod_cast nm.symm
    rw [realb,mn] at defect
    convert defect using 2 <;> ring
  have coeffs := jacobi_nodal_coefficients d n e he defect'
  change (jacobiFacePoly ℚ n e H).Splits
  apply reciprocal_root_descent (P := P) mon.ne_zero (Splits.prod fun z _ => Splits.X_sub_C z)
  · intro z hz
    exact pearson_rational_squares ne hb pos pearson (by simpa [discreteMoment] using mass)
      z (nodal_eval_zero_iff.mp hz)
  · calc
      P = _ := parity_polynomial_expansion he (deg.trans nm.symm) par
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [coeffs r (by simpa using Finset.mem_range.mp hr)]
        congr 2
        simp [H,jacobiFaceCoeff]

end StiffArithmetic
end

end

section

open Polynomial Finset
namespace StiffFiniteField
def ch (a r : ℕ) := a.descFactorial r / r.factorial
theorem ch_eq (a r : ℕ) : ch a r = a.choose r := (Nat.choose_eq_descFactorial_div_factorial a r).symm
def cnum (n N i p r : ℕ) :=
  ((p-1)^r * ch n r * ch i r * (ch N r % p)^(p-2)) % p
def jet (n N i p q x : ℕ) :=
  (∑ r ∈ range (n+1), cnum n N i p r * (n-r).descFactorial q * x^(n-r-q)) % p
noncomputable def poly (n N i p : ℕ) : (ZMod p)[X] :=
  ∑ r ∈ range (n+1), C ((-1 : ZMod p)^r*(n.choose r : ZMod p)*(i.choose r : ZMod p)*
    (N.choose r : ZMod p)^(p-2))*X^(n-r)
theorem jet_cast (n N i p q x : ℕ) [Fact p.Prime] :
    (jet n N i p q x : ZMod p) = (derivative^[q] (poly n N i p)).eval (x : ZMod p) := by
  have hp: 1 ≤ p := (Fact.out : p.Prime).one_le
  have em : ((p-1:ℕ):ZMod p)= -1 := by rw [Nat.cast_sub hp];simp
  unfold jet poly
  rw [iterate_derivative_sum, eval_finsetSum]
  simp only [iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,eval_mul,
    eval_C,eval_pow,eval_X]
  simp [cnum,ch_eq,em,mul_assoc]
theorem deg_lb (n N i p : ℕ) [Fact p.Prime] : n ≤ (poly n N i p).natDegree := by
  apply le_natDegree_of_ne_zero
  have c : (poly n N i p).coeff n=1 := by
    unfold poly
    rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro r hr nz
      have small : n-r≠n := by have := mem_range.mp hr;omega
      rw [coeff_C_mul_X_pow]; simp [Ne.symm small]
    · simp
  simp [c]
theorem nonsplit (n N i p : ℕ) [Fact p.Prime] (w : ℕ → ℕ)
    (evals : ∀ x∈range p, jet n N i p (w x) x ≠ 0)
    (short : ∑ x∈range p, w x < n) : ¬ (poly n N i p).Splits := by
  intro splits
  let f:=poly n N i p
  have lim (x:ZMod p) : f.rootMultiplicity x ≤ w x.val := by
    by_contra! excess
    have zero := isRoot_iterate_derivative_of_lt_rootMultiplicity excess
    have val:=jet_cast n N i p (w x.val) x.val
    rw [ZMod.natCast_zmod_val] at val
    change (derivative^[w x.val] (poly n N i p)).eval x=0 at zero
    rw [zero] at val
    have small : jet n N i p (w x.val) x.val < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
    have hz := congrArg ZMod.val val
    rw [ZMod.val_natCast_of_lt small] at hz
    exact evals _ (mem_range.mpr x.val_lt) (by simpa using hz)
  have bridge : (∑ x : ZMod p, w x.val) = ∑ x∈range p, w x := by
    apply sum_bij (fun x _ => x.val)
    · intro x _;exact mem_range.mpr x.val_lt
    · intro a _ b _ e; exact ZMod.val_injective p e
    · intro y hy;exact ⟨(y:ZMod p),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hy)⟩
    · intro _ _;rfl
  have count : f.roots.card=∑ x : ZMod p, f.rootMultiplicity x := by
    simp_rw [← Polynomial.count_roots]; exact (Multiset.sum_count_eq_card (fun _ _ => mem_univ _)).symm
  have lower:=deg_lb n N i p
  change n≤f.natDegree at lower
  have ss : f.Splits:=splits
  rw [ss.natDegree_eq_card_roots,count] at lower
  exact (not_lt_of_ge (lower.trans (sum_le_sum (fun x _ => lim x)))) (bridge ▸ short)
end StiffFiniteField

end

section

namespace StiffSmallOrder
open Finset
def cores (j : ℕ) : List ℕ → List ℕ
 | [] => [1]
 | p::ps => (List.range j).flatMap fun i => (cores j ps).map (p^i * ·)
theorem cores_mem {j : ℕ} (l : List ℕ) (f : ℕ → ℕ) (hj : 0<j) :
    (l.map (fun p => p^(f p%j))).prod ∈ cores j l := by
  induction l with
  | nil => simp [cores]
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons,cores,List.mem_flatMap]
    exact ⟨f p%j,List.mem_range.mpr (Nat.mod_lt _ hj),List.mem_map.mpr ⟨_,ih,rfl⟩⟩
theorem decompose {X j : ℕ} (pos : 0<X) (hj : 0<j) (l : List ℕ) (hl : l.Nodup)
    (far : ∀ p, p.Prime → p ∣ X → p∉l → j ∣ X.factorization p) :
    ∃ c ∈ cores j l, ∃ v, X=c*v^j := by
  let f:=X.factorization
  let S:=f.support∪l.toFinset
  let g:=fun p => p^(f p%j)
  have fprod : ∏ p ∈ S,p^f p=X := by
    rw [← Nat.prod_factorization_pow_eq_self pos.ne']
    apply Eq.symm
    exact prod_subset (subset_union_left) (by intro p hp hn;simp [Finsupp.notMem_support_iff.mp hn])
  have residue : ∏ p ∈ S,g p=(l.map g).prod := by
    rw [← List.prod_toFinset g hl]
    symm
    apply prod_subset (subset_union_right)
    intro p hp hn
    have ps : p ∈ f.support := (mem_union.mp hp).resolve_right hn
    have pm : p ∈ X.primeFactors := ps
    obtain ⟨prime,divides,_⟩:=Nat.mem_primeFactors.mp pm
    dsimp [g,f]
    rw [Nat.mod_eq_zero_of_dvd (far p prime divides (by simpa using hn)),pow_zero]
  refine ⟨_,cores_mem l f hj,∏ p ∈ S,p^(f p/j),?_⟩
  rw [←residue,←prod_pow,←prod_mul_distrib,←fprod]
  apply prod_congr rfl
  intro p _
  dsimp [g]
  rw [←pow_mul,←pow_add,Nat.mod_add_div']
end StiffSmallOrder

end

section

namespace StiffSmallOrder
def bits : List ℕ → ℕ
  | [] => 0
  | t::ts => 2^t ||| bits ts
theorem bit_mem {t : ℕ} {ts : List ℕ} (ht : t∈ts) : (bits ts).testBit t=true := by
  induction ts with
  | nil => simp at ht
  | cons s ss ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp ht with rfl|h
    · exact Or.inl Nat.testBit_two_pow_self
    · exact Or.inr (ih h)
def table (q : ℕ) (accept : ℕ → ℕ → Bool) : List ℕ :=
  (List.range q).map fun c => bits ((List.range q).filter (accept c))
def slot (tab : List ℕ) (a : ℕ) := tab[a]?.getD 0
theorem table_sound (q : ℕ) (accept : ℕ → ℕ → Bool) {c t : ℕ}
    (hc:c<q) (ht:t<q) (yes : accept c t=true) : (slot (table q accept) c).testBit t=true := by
  simp only [slot,table,List.getElem?_map,List.getElem?_range hc,Option.map_some,Option.getD_some]
  exact bit_mem (List.mem_filter.mpr ⟨List.mem_range.mpr ht,yes⟩)
def occurs (q j a v : ℕ) : Bool := (List.range q).any fun x => a*x^j%q==v%q
theorem occurs_sound {q j a v x : ℕ} (hq : 0<q) (eqn : a*x^j ≡ v [MOD q]) :
    occurs q j a v=true := by
  apply List.any_eq_true.mpr
  refine ⟨x%q,List.mem_range.mpr (Nat.mod_lt _ hq),beq_iff_eq.mpr ?_⟩
  exact ((Nat.ModEq.refl a).mul ((Nat.mod_modEq x q).pow j)).trans eqn
def powerCol (q j offset : ℕ) := table q fun c t => occurs q j c (t+offset)
theorem power_bit {q j offset a t x : ℕ} (hq : 0<q) (eqn : t+offset=a*x^j) :
    (slot (powerCol q j offset) (a%q)).testBit (t%q)=true := by
  apply table_sound _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
  apply occurs_sound (x:=x) hq
  have e : a*x^j ≡ t+offset [MOD q] := eqn.symm ▸ Nat.ModEq.refl _
  exact (((Nat.mod_modEq a q).mul (Nat.ModEq.refl _)).trans e).trans ((Nat.mod_modEq t q).add_right offset).symm
def squareCol (q offset d : ℕ) := table q fun c t =>
  occurs q 2 c (t+offset) && occurs q 2 1 (d*c*t)
theorem square_bit {q offset d a t x w : ℕ} (hq : 0<q) (eqn : t+offset=a*x^2) (disc : w^2=d*a*t) :
    (slot (squareCol q offset d) (a%q)).testBit (t%q)=true := by
  apply table_sound _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
  rw [Bool.and_eq_true]
  constructor
  · apply occurs_sound (x:=x) hq
    have e : a*x^2 ≡ t+offset [MOD q] := eqn.symm ▸ Nat.ModEq.refl _
    exact (((Nat.mod_modEq a q).mul (Nat.ModEq.refl _)).trans e).trans ((Nat.mod_modEq t q).add_right offset).symm
  · apply occurs_sound (x:=w) hq
    rw [one_mul,disc]
    exact (((Nat.ModEq.refl d).mul (Nat.mod_modEq a q)).mul (Nat.mod_modEq t q)).symm
structure SieveRow where
  q : ℕ
  allowed : ℕ
  a : List ℕ
  b : List ℕ
  c : List ℕ
deriving DecidableEq
def common (r : SieveRow) (a b : ℕ) :=
  r.allowed &&& slot r.a (a%r.q) &&& slot r.b (b%r.q)
def pass2 (r : SieveRow) (a b : ℕ) := common r a b != 0
def pass3 (r : SieveRow) (a b c : ℕ) := (common r a b &&& slot r.c (c%r.q)) != 0
def cubicRow (A D q allowed : ℕ) : SieveRow :=
  ⟨q,allowed,powerCol q 3 (A+2),powerCol q 3 2,squareCol q (A+4) D⟩
def quarticRow (q allowed : ℕ) : SieveRow := ⟨q,allowed,powerCol q 2 9,powerCol q 2 0,[]⟩
theorem cubic_pass {A D q good t a b c x y z w : ℕ} (hq : 0<q)
    (allowed : good.testBit (t%q)=true) (hx : t+(A+2)=a*x^3)
    (hy : t+2=b*y^3) (hz : t+(A+4)=c*z^2) (hd : w^2=D*c*t) :
    pass3 (cubicRow A D q good) a b c=true := by
  have h1:=power_bit hq hx
  have h2:=power_bit hq hy
  have h3:=square_bit hq hz hd
  simp only [pass3,cubicRow,common,bne_iff_ne]
  intro zero
  have h := congrArg (fun n : ℕ => n.testBit (t%q)) zero
  simp [Nat.testBit_and,allowed,h1,h2,h3] at h
theorem quartic_pass {q good t a b x y : ℕ} (hq : 0<q)
    (allowed : good.testBit (t%q)=true) (hx : t+9=a*x^2) (hy : t=b*y^2) :
    pass2 (quarticRow q good) a b=true := by
  have h1:=power_bit hq hx
  have h2:=power_bit (offset:=0) hq (by simpa using hy)
  simp only [pass2,quarticRow,common,bne_iff_ne]
  intro zero
  have h := congrArg (fun n : ℕ => n.testBit (t%q)) zero
  simp [Nat.testBit_and,allowed,h1,h2] at h
end StiffSmallOrder

end

section

open Polynomial
namespace StiffSmallOrder
theorem trace_forces_one (u : ℤ) (pos : 0<u) (r : ℚ) (eqn : r^3 - 3*u*r = 2) : u=1 := by
  let P : ℤ[X] := X^3 + (C (-3*u)*X - C 2)
  have mon : P.Monic := by
    apply Polynomial.monic_X_pow_add
    compute_degree <;> norm_num
  have root : aeval r P=0 := by
    simp only [P,map_add,map_mul,map_sub,map_pow,aeval_X,aeval_C]
    norm_num [Int.cast_ofNat] at *
    nlinarith
  obtain ⟨z,hz⟩:=exists_integer_of_is_root_of_monic mon root
  have hz' : (z:ℚ)=r := hz.1.symm
  rw [←hz'] at eqn
  have eqz : z^3-3*u*z=2 := by exact_mod_cast eqn
  have divides : z ∣ 2 := ⟨z^2-3*u,by linarith only [eqz,show z*(z^2-3*u)=z^3-3*u*z by ring]⟩
  have bd := Int.le_of_dvd (show (0:ℤ)<2 by decide) divides
  have bd' := Int.le_of_dvd (show (0:ℤ)<2 by decide) (neg_dvd.mpr divides)
  have zl : -2 ≤ z := by omega
  interval_cases z <;> norm_num at eqz <;> omega
theorem short_coords (u C : ℕ) (v : ℤ) (hc : 0<C) (hu : C ≤ u) :
    ∃ a b j : ℤ, a+b*v=u*j ∧ 0<b ∧ a^2<C*u ∧ C*b^2 ≤ u := by
  let n:=(u/C).sqrt
  have bound : n*n ≤ u/C := Nat.sqrt_le _
  have next : u/C < (n+1)*(n+1) := Nat.lt_succ_sqrt _
  have low : n*n*C ≤ u := (Nat.le_div_iff_mul_le hc).mp bound
  have high : u < (n+1)*(n+1)*C := (Nat.div_lt_iff_lt_mul hc).mp next
  have hn : 0<n := by
    by_contra! h
    have hz : n=0 := by omega
    exact (not_lt_of_ge hu) (by simpa [hz] using high)
  have ur : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  obtain ⟨j,b,hb,bn,h⟩ := Real.exists_int_int_abs_mul_sub_le ((v:ℝ)/u) hn
  let a : ℤ:=j*u-b*v
  have rhs : (b:ℝ)*(v/u)-j= -((a:ℝ)/u) := by dsimp [a];push_cast;field_simp;ring
  rw [rhs,abs_neg,abs_div,abs_of_pos ur] at h
  have vbound : |a| *((n:ℤ)+1) ≤ u := by
    have := (div_le_div_iff₀ ur (show (0:ℝ)<n+1 by positivity)).mp h
    simp only [one_mul] at this
    exact_mod_cast this
  have sq : (|a| *((n:ℤ)+1))^2 ≤ (u:ℤ)^2 := by gcongr
  have hi : (u:ℤ)<((n:ℤ)+1)*((n:ℤ)+1)*C := by exact_mod_cast high
  have lb : (n:ℤ)*n*C ≤ u := by exact_mod_cast low
  have up : (0:ℤ)<u := by omega
  refine ⟨a,b,j,by dsimp [a];ring,hb,?_,?_⟩
  · rw [mul_pow,sq_abs] at sq
    by_contra! bad
    have hprod := mul_le_mul_of_nonneg_right bad (sq_nonneg ((n:ℤ)+1))
    nlinarith only [hprod,sq,mul_lt_mul_of_pos_right hi up]
  · have b2 : b*b ≤ (n:ℤ)*n := mul_le_mul bn bn (by omega) (by positivity)
    nlinarith only [lb,mul_le_mul_of_nonneg_right b2 (show (0:ℤ) ≤ C by positivity)]
theorem finite_norm {D t P Q : ℤ} (choice : D=5 ∧ t ≤ 4 ∨ D=105 ∧ t ≤ 20)
    (ht : 0<t) (eqn : P^2+D*Q^2=4*t^3) : Q=0 ∧ ∃ k : ℤ, t=k^2 ∧ P=2*k^3 := by
  have lim : t ≤ 20 := by omega
  have cube : t^3 ≤ 20^3 := by gcongr
  have posD : 5 ≤ D := by omega
  have bc : Q.natAbs < 81 := by
    have h : 5*Q^2 ≤ D*Q^2 := mul_le_mul_of_nonneg_right posD (sq_nonneg Q)
    by_contra! big
    have b : (81:ℤ) ≤ |Q| := by rw [← Int.natCast_natAbs]; exact_mod_cast big
    have b2 : (81:ℤ)^2 ≤ |Q|^2 := by gcongr
    rw [sq_abs] at b2
    nlinarith [sq_nonneg P]
  let d := D.toNat
  let n := t.toNat
  let b := Q.natAbs
  have dn : (d:ℤ)=D := Int.toNat_of_nonneg (by omega)
  have nn : (n:ℤ)=t := Int.toNat_of_nonneg (by omega)
  have bn : (b:ℤ)=|Q| := by simp [b]
  have relation : P.natAbs^2+d*b^2=4*n^3 := by
    zify;simpa only [Int.natCast_natAbs, dn,bn,nn,sq_abs] using eqn
  have rem : 4*n^3-d*b^2=P.natAbs^2 := by omega
  have boundb : d*b^2 ≤ 4*n^3 := by omega
  have validate : ∀ (e : Bool) (t : Fin 21) (b : Fin 81),
      let d := if e then 5 else 105
      (e=true → t.val ≤ 4) → d*b.val^2 ≤ 4*t.val^3 →
      (4*t.val^3-d*b.val^2).sqrt^2=4*t.val^3-d*b.val^2 →
      b.val=0 ∧ t.val.sqrt^2=t.val := by decide +kernel
  have lt : n<21 := by omega
  have take (e : Bool) (de : (if e then 5 else 105)=d) (small : e=true → n ≤ 4) :
      b=0 ∧ n.sqrt^2=n := by
    have z:=validate e ⟨n,lt⟩ ⟨b,bc⟩
    dsimp only at z
    rw [de] at z
    apply z small boundb
    rw [rem,Nat.sqrt_eq' _]
  have g : b=0 ∧ n.sqrt^2=n := by
    rcases choice with ⟨h,h'⟩|⟨h,h'⟩
    · apply take true (by simp;omega);intro _;omega
    · exact take false (by simp;omega) (by simp)
  have zero : Q=0 := by have:=g.1;change Q.natAbs=0 at this;simpa using this
  refine ⟨zero,?_⟩
  let k : ℤ := n.sqrt
  have square : k^2=t := by exact_mod_cast (show (n.sqrt:ℤ)^2=t by exact_mod_cast (nn ▸ (show ((n.sqrt^2:ℕ):ℤ)=n by exact_mod_cast g.2)))
  have bigsq : P^2=(2*k^3)^2 := by rw [zero,←square] at eqn;nlinarith
  have d : P=2*k^3 ∨ P= -(2*k^3) := (sq_eq_sq_iff_eq_or_eq_neg).mp bigsq
  rcases d with h|h
  · exact ⟨k,square.symm,h⟩
  · exact ⟨-k,by simpa using square.symm,by linarith⟩
private def cubRe (D a b : ℤ) := a^3-3*D*a*b^2
private def cubNegIm (D a b : ℤ) := D*b^3-3*a^2*b
private theorem norm_cube (D a b : ℤ) :
  (cubRe D a b)^2 + D*(cubNegIm D a b)^2=(a^2+D*b^2)^3 := by
  unfold cubRe cubNegIm; ring
private theorem eval_cube (D y a b s : ℤ) :
    (1+y*s)*(a-b*s)^3 -
      ((cubRe D a b-D*y*cubNegIm D a b)+s*(cubNegIm D a b+y*cubRe D a b)) =
    (s^2+D)*(y*cubNegIm D a b+(1+y*s)*(3*a*b^2-s*b^3)) := by
  unfold cubRe cubNegIm;ring
theorem integral_norm (D y u a b j : ℤ) (eqn : u^3=1+D*y^2)
    (lattice : a+b*(D*y)=u*j) :
    ∃ t c e : ℤ, a^2+D*b^2=u*t ∧
      2*(cubRe D a b-D*y*cubNegIm D a b)=u^3*c ∧
      2*(cubNegIm D a b+y*cubRe D a b)=u^3*e := by
  let L:=D*y
  let A:=cubRe D a b
  let B:=cubNegIm D a b
  let P:=A-D*y*B
  let Q:=B+y*A
  have l2 : L^2+D=D*u^3 := by dsimp [L];rw [eqn];ring
  have yl : 1+y*L=u^3 := by dsimp [L];rw [eqn];ring
  have dj : u ∣ a+b*L := ⟨j,lattice⟩
  have la : a=u*j-b*L := by dsimp [L];linarith only [lattice]
  have fn : u ∣ a^2+D*b^2 := by
    refine ⟨u*j^2-2*j*b*L+b^2*D*u^2,?_⟩
    rw [la];linear_combination b^2*l2
  have term (s : ℤ) (h1 : u^3 ∣ (1+y*s)*(a-b*s)^3) (h2 : u^3 ∣ s^2+D) :
      u^3 ∣ P+s*Q := by
    have h:=dvd_sub h1 (dvd_mul_of_dvd_left h2 (y*B+(1+y*s)*(3*a*b^2-s*b^3)))
    have identity : P+s*Q=(1+y*s)*(a-b*s)^3-(s^2+D)*(y*B+(1+y*s)*(3*a*b^2-s*b^3)) := by
      dsimp only [P,Q,A,B]; linarith only [eval_cube D y a b s]
    rwa [identity]
  have hp := term L (by rw [yl];exact dvd_mul_right _ _) (by rw [l2];exact dvd_mul_left _ _)
  have hm := term (-L) (by
    simp only [mul_neg,sub_neg_eq_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dj 3) _) (by rw [neg_sq,l2];exact dvd_mul_left _ _)
  have cp : u^3 ∣ 2*P := by
    rw [show 2*P=(P+L*Q)+(P+ -L*Q) by ring]; exact dvd_add hp hm
  have cq : u^3 ∣ 2*L*Q := by
    rw [show 2*L*Q=(P+L*Q)-(P+ -L*Q) by ring];exact dvd_sub hp hm
  have ce : u^3 ∣ 2*Q := by
    have h : 2*Q = u^3*(2*Q) - (2*L*Q)*y := by linear_combination 2*Q*yl
    rw [h];exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left cq _)
  obtain ⟨t,ht⟩:=fn
  obtain ⟨c,hc⟩:=cp
  obtain ⟨e,he⟩:=ce
  exact ⟨t,c,e,ht,hc,he⟩
theorem collapse (D y u a b j : ℤ) (pos : 0<u) (eqn : u^3=1+D*y^2)
    (dj : a+b*(D*y)=u*j) (nonzero : 0<a^2+D*b^2)
    (size : D=5 ∧ a^2+D*b^2 < 5*u ∨ D=105 ∧ a^2+D*b^2 < 21*u) : u=1 := by
  obtain ⟨t,c,e,nt,hc,he⟩:=integral_norm D y u a b j eqn dj
  have ht : 0<t := by rw [nt] at nonzero; exact pos_of_mul_pos_right nonzero pos.le
  have small : D=5 ∧ t ≤ 4 ∨ D=105 ∧ t ≤ 20 := by
    rcases size with ⟨h,g⟩|⟨h,g⟩
    · left;exact ⟨h,by rw [nt,mul_comm u] at g;have := lt_of_mul_lt_mul_right g pos.le;omega⟩
    · right;exact ⟨h,by rw [nt,mul_comm u] at g;have := lt_of_mul_lt_mul_right g pos.le;omega⟩
  let A:=cubRe D a b
  let B:=cubNegIm D a b
  change 2*(A-D*y*B)=u^3*c at hc
  change 2*(B+y*A)=u^3*e at he
  have norm : A^2+D*B^2=(u*t)^3 := (norm_cube D a b).trans (congrArg (·^3) nt)
  have hnorm : u^6*(c^2+D*e^2)=u^6*(4*t^3) := calc
    _ = (u^3*c)^2+D*(u^3*e)^2 := by ring
    _ = 4*(1+D*y^2)*(A^2+D*B^2) := by rw [←hc,←he];ring
    _ = _ := by rw [←eqn,norm];ring
  have eq := mul_left_cancel₀ (pow_ne_zero 6 pos.ne') hnorm
  obtain ⟨he0,k,tk,ck⟩:=finite_norm small ht eq
  have hk : k≠0 := by intro z;simp [tk,z] at ht
  rw [he0] at he
  simp only [mul_zero] at he
  have cubic : A=k^3 := by
    have hh : B+y*A=0 := by linarith
    have pp : A-D*y*B=u^3*k^3 := by rw [ck] at hc;linarith
    have prod : (u^3*k^3)*A = (u^3*k^3)*k^3 := calc
      _ = (A-D*y*B)*A+D*(B+y*A)*B := by rw [hh,pp];ring
      _ = (u*t)^3 := by rw [←norm];ring
      _ = _ := by rw [tk];ring
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 pos.ne') (pow_ne_zero 3 hk)) prod
  change a^3-3*D*a*b^2=k^3 at cubic
  apply trace_forces_one u pos ((2*a:ℚ)/k)
  have trace : (2*a)^3-3*u*k^2*(2*a)=2*k^3 := by
    rw [tk] at nt
    linear_combination 2*cubic+6*a*nt
  have hkr : (k:ℚ)≠0 := by exact_mod_cast hk
  have tr : ((2*(a:ℚ))^3-3*(u:ℚ)*(k:ℚ)^2*(2*a))=2*(k:ℚ)^3 := by exact_mod_cast trace
  field_simp
  nlinarith only [tr]
theorem short_norm (u C M : ℕ) (D v : ℤ) (hu : 0<u) (hc : 0<C) (hD : 0<D)
    (cm : C ≤ M) (fit : (C:ℤ)^2+D ≤ C*M) :
    ∃ a b j : ℤ, a+b*v=u*j ∧ 0<a^2+D*b^2 ∧ a^2+D*b^2 < M*u := by
  have up : (0:ℤ)<u := by exact_mod_cast hu
  by_cases tiny : u<C
  · refine ⟨u,0,1,by ring,by positivity,?_⟩
    have small : (u:ℤ)<M := by exact_mod_cast (tiny.trans_le cm)
    nlinarith only [mul_lt_mul_of_pos_right small up]
  · obtain ⟨a,b,j,dj,bpos,ab,bb⟩:=short_coords u C v hc (by omega)
    have cp : (0:ℤ)<C := by exact_mod_cast hc
    refine ⟨a,b,j,dj,by positivity,?_⟩
    by_contra! bad
    nlinarith only [mul_lt_mul_of_pos_left ab cp,mul_le_mul_of_nonneg_left bb hD.le,
      mul_le_mul_of_nonneg_right fit up.le,mul_le_mul_of_nonneg_left bad cp.le]
theorem nagell (D y : ℤ) (u : ℕ) (hu : 0<u) (hd : D=5 ∨ D=105)
    (eqn : (u:ℤ)^3=1+D*y^2) : u=1 := by
  have up : (0:ℤ)<u := by exact_mod_cast hu
  rcases hd with rfl|rfl
  · obtain ⟨a,b,j,dj,pos,lim⟩:=short_norm u 2 5 5 (5*y) hu (by decide) (by decide) (by decide) (by decide)
    exact_mod_cast collapse 5 y u a b j up eqn dj pos (Or.inl ⟨rfl,lim⟩)
  · obtain ⟨a,b,j,dj,pos,lim⟩:=short_norm u 10 21 105 (105*y) hu (by decide) (by decide) (by decide) (by decide)
    exact_mod_cast collapse 105 y u a b j up eqn dj pos (Or.inr ⟨rfl,lim⟩)

end StiffSmallOrder

end

section

open Polynomial StiffArithmetic
namespace StiffSmallOrder
private def cubic (e : ℕ) (H : ℤ) : Cubic ℚ :=
  ⟨jacobiFaceCoeff ℚ 3 e H 0,jacobiFaceCoeff ℚ 3 e H 1,
   jacobiFaceCoeff ℚ 3 e H 2,jacobiFaceCoeff ℚ 3 e H 3⟩
theorem square_disc {e T c z : ℕ} (he : e≤1) (tp : 0<T) (cz : T+(2*e+1+4)=c*z^2)
    (split : (jacobiFacePoly ℚ 3 e (T+(2*(e:ℤ)+1+2))).Splits) :
    ∃ w : ℕ, w^2=(if e=0 then 2 else 30)*c*T := by
  let A:=2*(e:ℤ)+1
  let H:ℤ:=(T:ℤ)+(A+2)
  let F:=cubic e H
  have pol : F.toPoly=jacobiFacePoly ℚ 3 e H := by
    simp [F,cubic,Cubic.toPoly,jacobiFacePoly, Finset.sum_range_succ,←C_mul_X_pow_eq_monomial];ring
  have fa : F.a≠0 := by simp [F,cubic,jacobiFaceCoeff]
  have sf : (F.toPoly.map (RingHom.id ℚ)).Splits := by simpa [pol,H,A] using split
  obtain ⟨x,y,w,hr⟩:= (Cubic.splits_iff_roots_eq_three (P:=F) (φ:=RingHom.id ℚ) fa).mp sf
  have sd:=Cubic.discr_eq_prod_three_roots (P:=F) (φ:=RingHom.id ℚ) fa hr
  let root:=F.a*F.a*(x-y)*(x-w)*(y-w)
  have rd : root^2=F.discr := sd.symm
  let N : ℕ := (if e=0 then 2 else 30)*c*T
  have hz : z≠0 := by intro zz; simp [zz] at cz
  have hzq : (z:ℚ)≠0 := by exact_mod_cast hz
  have Hpos : (0:ℚ)<H := by dsimp [H,A];push_cast;positivity
  have Ha : (0:ℚ)<(H:ℚ)-A := by dsimp [H];push_cast;linarith
  have castcz : (T:ℚ)+(2*(e:ℚ)+1+4)=c*(z:ℚ)^2 := by exact_mod_cast cz
  have dc : (if e=0 then (5:ℚ) else 525)^2*F.discr=
      (4*(H:ℚ)*((H:ℚ)-A))^2*(if e=0 then (2:ℚ) else 30)*((H:ℚ)+2)*((H:ℚ)-A-2) := by
    dsimp [F,cubic,Cubic.discr,A]
    interval_cases e <;> norm_num [A,jacobiFaceCoeff,Finset.prod_range_succ] <;> ring
  have ht2 : (H:ℚ)+2=c*(z:ℚ)^2 := by dsimp [H,A];push_cast;linarith only [castcz]
  have ht0 : (H:ℚ)-A-2=T := by dsimp [H];push_cast;ring
  let r:ℚ:= (if e=0 then (5:ℚ) else 525)*root/(4*(H:ℚ)*((H:ℚ)-A)*z)
  have sqn : IsSquare (N:ℚ) := by
    refine ⟨r,?_⟩
    have hp : (H:ℚ)≠0 := Hpos.ne'
    rw [ht2,ht0,←rd] at dc
    dsimp [r,N];push_cast
    field_simp
    split_ifs at * <;> nlinarith only [dc]
  obtain ⟨w,hw⟩:=Rat.isSquare_natCast_iff.mp sqn
  exact ⟨w,by simpa only [pow_two] using hw.symm⟩
end StiffSmallOrder

end

section

namespace StiffSmallOrder

def testCubic (ys zs : List ℕ) (rows : List SieveRow) (x0 y0 z0 x : ℕ) := ys.all fun y =>
  zs.all fun z => (decide (x=x0 ∧ y=y0 ∧ z=z0)) || !(rows.all (fun r => pass3 r x y z))
def testSquare (ys : List ℕ) (rows : List SieveRow) (x : ℕ) := ys.all fun y =>
  !(rows.all fun r => pass2 r x y)
private def row6q9 : SieveRow := ⟨9,511,[64,224,336,73,70,70,73,336,224],[128,448,161,146,140,140,146,161,448],[16,292,17,0,292,17,0,292,17]⟩
set_option maxRecDepth 10000 in
private theorem row6q9_ok : row6q9 = cubicRow 1 2 9 511 := by decide +kernel
private theorem row6q9_all (x : ℕ) : (511:ℕ).testBit (x%9)=true := (by decide +kernel : ∀ t : Fin 9, (511:ℕ).testBit t.val=true) ⟨_,Nat.mod_lt _ (by decide)⟩
private def row6q25 : SieveRow := ⟨25,33554431,[4194304,33419131,33419131,33419131,33419131,4329604,33419131,33419131,33419131,33419131,4329604,33419131,33419131,33419131,33419131,4329604,33419131,33419131,33419131,33419131,4329604,33419131,33419131,33419131,33419131],[8388608,33283831,33283831,33283831,33283831,8659208,33283831,33283831,33283831,33283831,8659208,33283831,33283831,33283831,33283831,8659208,33283831,33283831,33283831,33283831,8659208,33283831,33283831,33283831,33283831],[1048576,0,0,0,0,1081345,0,0,0,0,1049632,0,0,0,0,1049632,0,0,0,0,1081345,0,0,0,0]⟩
set_option maxRecDepth 10000 in
private theorem row6q25_ok : row6q25 = cubicRow 1 2 25 33554431 := by decide +kernel
private theorem row6q25_all (x : ℕ) : (33554431:ℕ).testBit (x%25)=true := (by decide +kernel : ∀ t : Fin 25, (33554431:ℕ).testBit t.val=true) ⟨_,Nat.mod_lt _ (by decide)⟩
private def row6q8 : SieveRow := ⟨8,255,[32,117,168,117,34,117,168,117],[64,234,81,234,68,234,81,234],[8,16,40,64,136,1,10,4]⟩
set_option maxRecDepth 10000 in
private theorem row6q8_ok : row6q8 = cubicRow 1 2 8 255 := by decide +kernel
private theorem row6q8_all (x : ℕ) : (255:ℕ).testBit (x%8)=true := (by decide +kernel : ∀ t : Fin 8, (255:ℕ).testBit t.val=true) ⟨_,Nat.mod_lt _ (by decide)⟩
private def row6q49 : SieveRow := ⟨49,562949953421311,[70368744177664,247675816121384,371790766481988,83666774573443,83666774573443,371790766481988,247675816121384,70918499991568,247675816121384,371790766481988,83666774573443,83666774573443,371790766481988,247675816121384,70373039147008,247675816121384,371790766481988,83666774573443,83666774573443,371790766481988,247675816121384,70368777994240,247675816121384,371790766481988,83666774573443,83666774573443,371790766481988,247675816121384,70368777994240,247675816121384,371790766481988,83666774573443,83666774573443,371790766481988,247675816121384,70373039147008,247675816121384,371790766481988,83666774573443,83666774573443,371790766481988,247675816121384,70918499991568,247675816121384,371790766481988,83666774573443,83666774573443,371790766481988,247675816121384],[140737488355328,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768,141836999983136,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768,140746078294016,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768,140737555988480,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768,140737555988480,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768,140746078294016,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768,141836999983136,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768],[17592186044416,88515014821904,88515014821904,141845657554977,88515014821904,141845657554977,141845657554977,0,88515014821904,88515014821904,141845657554977,88515014821904,141845657554977,141845657554977,0,88515014821904,88515014821904,141845657554977,88515014821904,141845657554977,141845657554977,0,88515014821904,88515014821904,141845657554977,88515014821904,141845657554977,141845657554977,0,88515014821904,88515014821904,141845657554977,88515014821904,141845657554977,141845657554977,0,88515014821904,88515014821904,141845657554977,88515014821904,141845657554977,141845657554977,0,88515014821904,88515014821904,141845657554977,88515014821904,141845657554977,141845657554977]⟩
set_option maxRecDepth 10000 in
private theorem row6q49_ok : row6q49 = cubicRow 1 2 49 562949953421311 := by decide +kernel
private theorem row6q49_all (x : ℕ) : (562949953421311:ℕ).testBit (x%49)=true := (by decide +kernel : ∀ t : Fin 49, (562949953421311:ℕ).testBit t.val=true) ⟨_,Nat.mod_lt _ (by decide)⟩
private def rows6 := [row6q9,row6q25,row6q8,row6q49]
private def block6n0 : List ℕ := [1,5,25,3,15,75]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block6n0_ok : block6n0.all (testCubic (cores 3 [2,3,5]) (cores 2 [2,3,5]) rows6 3 2 5)=true := by decide +kernel
private def block6n6 : List ℕ := [9,45,225,2,10,50]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block6n6_ok : block6n6.all (testCubic (cores 3 [2,3,5]) (cores 2 [2,3,5]) rows6 3 2 5)=true := by decide +kernel
private def block6n12 : List ℕ := [6,30,150,18,90,450]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block6n12_ok : block6n12.all (testCubic (cores 3 [2,3,5]) (cores 2 [2,3,5]) rows6 3 2 5)=true := by decide +kernel
private def block6n18 : List ℕ := [4,20,100,12,60,300]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block6n18_ok : block6n18.all (testCubic (cores 3 [2,3,5]) (cores 2 [2,3,5]) rows6 3 2 5)=true := by decide +kernel
private def block6n24 : List ℕ := [36,180,900]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block6n24_ok : block6n24.all (testCubic (cores 3 [2,3,5]) (cores 2 [2,3,5]) rows6 3 2 5)=true := by decide +kernel
private theorem total6 : (cores 3 [2,3,5]).all (testCubic (cores 3 [2,3,5]) (cores 2 [2,3,5]) rows6 3 2 5)=true := by
  nth_rw 1 [show cores 3 [2,3,5]=block6n0 ++ block6n6 ++ block6n12 ++ block6n18 ++ block6n24 by decide +kernel]
  simp only [List.all_append,block6n0_ok,block6n6_ok,block6n12_ok,block6n18_ok,block6n24_ok,Bool.and_self]
theorem classify6 {t a b c x y z w : ℕ} (ha : a∈cores 3 [2,3,5]) (hb : b∈cores 3 [2,3,5])
    (hc : c∈cores 2 [2,3,5]) (hx : t+(1+2)=a*x^3) (hy : t+2=b*y^3) (hz : t+(1+4)=c*z^2) (hd : w^2=2*c*t)
    : a=3 ∧ b=2 ∧ c=5 := by
  have p9 : pass3 row6q9 a b c=true := by rw [row6q9_ok];exact cubic_pass (by decide) (row6q9_all t) hx hy hz hd
  have p25 : pass3 row6q25 a b c=true := by rw [row6q25_ok];exact cubic_pass (by decide) (row6q25_all t) hx hy hz hd
  have p8 : pass3 row6q8 a b c=true := by rw [row6q8_ok];exact cubic_pass (by decide) (row6q8_all t) hx hy hz hd
  have p49 : pass3 row6q49 a b c=true := by rw [row6q49_ok];exact cubic_pass (by decide) (row6q49_all t) hx hy hz hd
  have allok : rows6.all (fun r => pass3 r a b c)=true := by simp [rows6,p9,p25,p8,p49]
  have pp := List.all_eq_true.mp (total6) a ha
  have cc := List.all_eq_true.mp (List.all_eq_true.mp pp b hb) c hc
  simpa [allok] using cc
private def row7q9 : SieveRow := ⟨9,511,[16,56,84,146,273,273,146,84,56],[128,448,161,146,140,140,146,161,448],[4,73,0,36,73,0,260,73,0]⟩
set_option maxRecDepth 10000 in
private theorem row7q9_ok : row7q9 = cubicRow 3 30 9 511 := by decide +kernel
private theorem row7q9_all (x : ℕ) : (511:ℕ).testBit (x%9)=true := (by decide +kernel : ∀ t : Fin 9, (511:ℕ).testBit t.val=true) ⟨_,Nat.mod_lt _ (by decide)⟩
private def row7q49 : SieveRow := ⟨49,562949953421311,[17592186044416,61918954030346,92947691620497,443129158709344,443129158709344,92947691620497,61918954030346,17729624997892,61918954030346,92947691620497,443129158709344,443129158709344,92947691620497,61918954030346,17593259786752,61918954030346,92947691620497,443129158709344,443129158709344,92947691620497,61918954030346,17592194498560,61918954030346,92947691620497,443129158709344,443129158709344,92947691620497,61918954030346,17592194498560,61918954030346,92947691620497,443129158709344,443129158709344,92947691620497,61918954030346,17593259786752,61918954030346,92947691620497,443129158709344,443129158709344,92947691620497,61918954030346,17729624997892,61918954030346,92947691620497,443129158709344,443129158709344,92947691620497,61918954030346],[140737488355328,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768,141836999983136,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768,140746078294016,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768,140737555988480,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768,140737555988480,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768,140746078294016,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768,141836999983136,495351632242768,180631579542665,167333549146886,167333549146886,180631579542665,495351632242768],[4398046511104,97518889569046,97518889569046,460998387053672,97518889569046,460998387053672,460998387053672,4398048608385,97518889569046,97518889569046,460998387053672,97518889569046,460998387053672,460998387053672,4398048608385,97518889569046,97518889569046,460998387053672,97518889569046,460998387053672,460998387053672,4432674701312,97518889569046,97518889569046,460998387053672,97518889569046,460998387053672,460998387053672,4398048608385,97518889569046,97518889569046,460998387053672,97518889569046,460998387053672,460998387053672,4432674701312,97518889569046,97518889569046,460998387053672,97518889569046,460998387053672,460998387053672,4432674701312,97518889569046,97518889569046,460998387053672,97518889569046,460998387053672,460998387053672]⟩
set_option maxRecDepth 10000 in
private theorem row7q49_ok : row7q49 = cubicRow 3 30 49 562949953421311 := by decide +kernel
private theorem row7q49_all (x : ℕ) : (562949953421311:ℕ).testBit (x%49)=true := (by decide +kernel : ∀ t : Fin 49, (562949953421311:ℕ).testBit t.val=true) ⟨_,Nat.mod_lt _ (by decide)⟩
private def row7q25 : SieveRow := ⟨25,33554431,[1048576,33520606,33520606,33520606,33520606,1082401,33520606,33520606,33520606,33520606,1082401,33520606,33520606,33520606,33520606,1082401,33520606,33520606,33520606,33520606,1082401,33520606,33520606,33520606,33520606],[8388608,33283831,33283831,33283831,33283831,8659208,33283831,33283831,33283831,33283831,8659208,33283831,33283831,33283831,33283831,8659208,33283831,33283831,33283831,33283831,8659208,33283831,33283831,33283831,33283831],[262144,0,1082401,1082401,0,8658944,0,1082401,1082401,0,262408,0,1082401,1082401,0,262408,0,1082401,1082401,0,8658944,0,1082401,1082401,0]⟩
set_option maxRecDepth 10000 in
private theorem row7q25_ok : row7q25 = cubicRow 3 30 25 33554431 := by decide +kernel
private theorem row7q25_all (x : ℕ) : (33554431:ℕ).testBit (x%25)=true := (by decide +kernel : ∀ t : Fin 25, (33554431:ℕ).testBit t.val=true) ⟨_,Nat.mod_lt _ (by decide)⟩
private def row7q8 : SieveRow := ⟨8,255,[8,93,42,93,136,93,42,93],[64,234,81,234,68,234,81,234],[2,4,10,16,34,64,130,1]⟩
set_option maxRecDepth 10000 in
private theorem row7q8_ok : row7q8 = cubicRow 3 30 8 255 := by decide +kernel
private theorem row7q8_all (x : ℕ) : (255:ℕ).testBit (x%8)=true := (by decide +kernel : ∀ t : Fin 8, (255:ℕ).testBit t.val=true) ⟨_,Nat.mod_lt _ (by decide)⟩
private def row7q37 : SieveRow := ⟨37,39732674817,[4294967296,15122825834,22558252176,108347810053,108347810053,108347810053,15122825834,108347810053,15122825834,22558252176,15122825834,15122825834,22558252176,108347810053,15122825834,22558252176,22558252176,22558252176,108347810053,108347810053,22558252176,22558252176,22558252176,15122825834,108347810053,22558252176,15122825834,15122825834,22558252176,15122825834,108347810053,15122825834,108347810053,108347810053,108347810053,22558252176,15122825834],[34359738368,120982606672,43027063937,42148759598,42148759598,42148759598,120982606672,42148759598,120982606672,43027063937,120982606672,120982606672,43027063937,42148759598,120982606672,43027063937,43027063937,43027063937,42148759598,42148759598,43027063937,43027063937,43027063937,120982606672,42148759598,43027063937,120982606672,120982606672,43027063937,120982606672,42148759598,120982606672,42148759598,42148759598,42148759598,43027063937,120982606672],[1073741824,27046969881,38675849536,27046969881,27046969881,38675849536,38675849536,27046969881,38675849536,27046969881,27046969881,27046969881,27046969881,38675849536,38675849536,38675849536,27046969881,38675849536,38675849536,38675849536,38675849536,27046969881,38675849536,38675849536,38675849536,27046969881,27046969881,27046969881,27046969881,38675849536,27046969881,38675849536,38675849536,27046969881,27046969881,38675849536,27046969881]⟩
set_option maxRecDepth 10000 in
private theorem row7q37_ok : row7q37 = cubicRow 3 30 37 39732674817 := by decide +kernel
private def row7q13 : SieveRow := ⟨13,2377,[256,905,3424,3424,4374,905,4374,4374,905,4374,3424,3424,905],[2048,7240,2819,2819,2228,7240,2228,2228,7240,2228,2819,2819,7240],[64,1544,2369,1544,1544,2369,2369,2369,2369,1544,1544,2369,1544]⟩
set_option maxRecDepth 10000 in
private theorem row7q13_ok : row7q13 = cubicRow 3 30 13 2377 := by decide +kernel
private def row7q31 : SieveRow := ⟨31,622334001,[67108864,1598295048,1598295048,613962374,1598295048,69443953,613962374,613962374,1598295048,69443953,69443953,69443953,613962374,69443953,613962374,1598295048,1598295048,613962374,69443953,613962374,69443953,69443953,69443953,1598295048,613962374,613962374,69443953,1598295048,613962374,1598295048,1598295048],[536870912,2048942149,2048942149,616731698,2048942149,555551624,616731698,616731698,2048942149,555551624,555551624,555551624,616731698,555551624,616731698,2048942149,2048942149,616731698,555551624,616731698,555551624,555551624,555551624,2048942149,616731698,616731698,555551624,2048942149,616731698,2048942149,2048942149],[16777216,622868489,622868489,1656112,622868489,622868489,1656112,622868489,622868489,622868489,622868489,1656112,1656112,1656112,622868489,1656112,622868489,1656112,622868489,622868489,622868489,1656112,1656112,1656112,1656112,622868489,1656112,1656112,622868489,1656112,1656112]⟩
set_option maxRecDepth 10000 in
private theorem row7q31_ok : row7q31 = cubicRow 3 30 31 622334001 := by decide +kernel
private def rows7 := [row7q9,row7q49,row7q25,row7q8,row7q37,row7q13,row7q31]
private def block7n0 : List ℕ := [1,7,49,5,35,245]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n0_ok : block7n0.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n6 : List ℕ := [25,175,1225,3,21,147]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n6_ok : block7n6.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n12 : List ℕ := [15,105,735,75,525,3675]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n12_ok : block7n12.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n18 : List ℕ := [9,63,441,45,315,2205]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n18_ok : block7n18.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n24 : List ℕ := [225,1575,11025,2,14,98]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n24_ok : block7n24.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n30 : List ℕ := [10,70,490,50,350,2450]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n30_ok : block7n30.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n36 : List ℕ := [6,42,294,30,210,1470]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n36_ok : block7n36.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n42 : List ℕ := [150,1050,7350,18,126,882]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n42_ok : block7n42.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n48 : List ℕ := [90,630,4410,450,3150,22050]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n48_ok : block7n48.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n54 : List ℕ := [4,28,196,20,140,980]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n54_ok : block7n54.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n60 : List ℕ := [100,700,4900,12,84,588]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n60_ok : block7n60.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n66 : List ℕ := [60,420,2940,300,2100,14700]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n66_ok : block7n66.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n72 : List ℕ := [36,252,1764,180,1260,8820]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n72_ok : block7n72.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private def block7n78 : List ℕ := [900,6300,44100]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block7n78_ok : block7n78.all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by decide +kernel
private theorem total7 : (cores 3 [2,3,5,7]).all (testCubic (cores 3 [2,3,5,7]) (cores 2 [2,3,5,7]) rows7 5 2 7)=true := by
  nth_rw 1 [show cores 3 [2,3,5,7]=block7n0 ++ block7n6 ++ block7n12 ++ block7n18 ++ block7n24 ++ block7n30 ++ block7n36 ++ block7n42 ++ block7n48 ++ block7n54 ++ block7n60 ++ block7n66 ++ block7n72 ++ block7n78 by decide +kernel]
  simp only [List.all_append,block7n0_ok,block7n6_ok,block7n12_ok,block7n18_ok,block7n24_ok,block7n30_ok,block7n36_ok,block7n42_ok,block7n48_ok,block7n54_ok,block7n60_ok,block7n66_ok,block7n72_ok,block7n78_ok,Bool.and_self]
theorem classify7 {t a b c x y z w : ℕ} (ha : a∈cores 3 [2,3,5,7]) (hb : b∈cores 3 [2,3,5,7])
    (hc : c∈cores 2 [2,3,5,7]) (hx : t+(3+2)=a*x^3) (hy : t+2=b*y^3) (hz : t+(3+4)=c*z^2) (hd : w^2=30*c*t)
    (q37 : (39732674817:ℕ).testBit (t%37)=true)
    (q13 : (2377:ℕ).testBit (t%13)=true)
    (q31 : (622334001:ℕ).testBit (t%31)=true)
    : a=5 ∧ b=2 ∧ c=7 := by
  have p9 : pass3 row7q9 a b c=true := by rw [row7q9_ok];exact cubic_pass (by decide) (row7q9_all t) hx hy hz hd
  have p49 : pass3 row7q49 a b c=true := by rw [row7q49_ok];exact cubic_pass (by decide) (row7q49_all t) hx hy hz hd
  have p25 : pass3 row7q25 a b c=true := by rw [row7q25_ok];exact cubic_pass (by decide) (row7q25_all t) hx hy hz hd
  have p8 : pass3 row7q8 a b c=true := by rw [row7q8_ok];exact cubic_pass (by decide) (row7q8_all t) hx hy hz hd
  have p37 : pass3 row7q37 a b c=true := by rw [row7q37_ok];exact cubic_pass (by decide) q37 hx hy hz hd
  have p13 : pass3 row7q13 a b c=true := by rw [row7q13_ok];exact cubic_pass (by decide) q13 hx hy hz hd
  have p31 : pass3 row7q31 a b c=true := by rw [row7q31_ok];exact cubic_pass (by decide) q31 hx hy hz hd
  have allok : rows7.all (fun r => pass3 r a b c)=true := by simp [rows7,p9,p49,p25,p8,p37,p13,p31]
  have pp := List.all_eq_true.mp (total7) a ha
  have cc := List.all_eq_true.mp (List.all_eq_true.mp pp b hb) c hc
  simpa [allok] using cc
private def row8q43 : SieveRow := ⟨43,2267742732288,[17179869184,1433114104311,7380158787080,7380158787080,1433114104311,7380158787080,1433114104311,7380158787080,7380158787080,1433114104311,1433114104311,1433114104311,7380158787080,1433114104311,1433114104311,1433114104311,1433114104311,1433114104311,7380158787080,7380158787080,7380158787080,1433114104311,7380158787080,1433114104311,1433114104311,1433114104311,7380158787080,7380158787080,7380158787080,7380158787080,7380158787080,1433114104311,7380158787080,7380158787080,7380158787080,1433114104311,1433114104311,7380158787080,1433114104311,7380158787080,1433114104311,1433114104311,7380158787080],[1,3678700564051,5117392458157,5117392458157,3678700564051,5117392458157,3678700564051,5117392458157,5117392458157,3678700564051,3678700564051,3678700564051,5117392458157,3678700564051,3678700564051,3678700564051,3678700564051,3678700564051,5117392458157,5117392458157,5117392458157,3678700564051,5117392458157,3678700564051,3678700564051,3678700564051,5117392458157,5117392458157,5117392458157,5117392458157,5117392458157,3678700564051,5117392458157,5117392458157,5117392458157,3678700564051,3678700564051,5117392458157,3678700564051,5117392458157,3678700564051,3678700564051,5117392458157],[]⟩
set_option maxRecDepth 10000 in
private theorem row8q43_ok : row8q43 = quarticRow 43 2267742732288 := by decide +kernel
private def row8q8 : SieveRow := ⟨8,255,[128,137,130,140,136,152,160,200],[1,19,5,25,17,49,65,145],[]⟩
set_option maxRecDepth 10000 in
private theorem row8q8_ok : row8q8 = quarticRow 8 255 := by decide +kernel
private theorem row8q8_all (x : ℕ) : (255:ℕ).testBit (x%8)=true := (by decide +kernel : ∀ t : Fin 8, (255:ℕ).testBit t.val=true) ⟨_,Nat.mod_lt _ (by decide)⟩
private def row8q49 : SieveRow := ⟨49,562949953421311,[1099511627776,306954210730693,306954210730693,116349108391194,306954210730693,116349108391194,116349108391194,141837000507424,306954210730693,306954210730693,116349108391194,306954210730693,116349108391194,116349108391194,141837000507424,306954210730693,306954210730693,116349108391194,306954210730693,116349108391194,116349108391194,1108168675328,306954210730693,306954210730693,116349108391194,306954210730693,116349108391194,116349108391194,141837000507424,306954210730693,306954210730693,116349108391194,306954210730693,116349108391194,116349108391194,1108168675328,306954210730693,306954210730693,116349108391194,306954210730693,116349108391194,116349108391194,1108168675328,306954210730693,306954210730693,116349108391194,306954210730693,116349108391194,116349108391194],[1,97518889569047,97518889569047,460998387053673,97518889569047,460998387053673,460998387053673,268451969,97518889569047,97518889569047,460998387053673,97518889569047,460998387053673,460998387053673,268451969,97518889569047,97518889569047,460998387053673,97518889569047,460998387053673,460998387053673,4432408346625,97518889569047,97518889569047,460998387053673,97518889569047,460998387053673,460998387053673,268451969,97518889569047,97518889569047,460998387053673,97518889569047,460998387053673,460998387053673,4432408346625,97518889569047,97518889569047,460998387053673,97518889569047,460998387053673,460998387053673,4432408346625,97518889569047,97518889569047,460998387053673,97518889569047,460998387053673,460998387053673],[]⟩
set_option maxRecDepth 10000 in
private theorem row8q49_ok : row8q49 = quarticRow 49 562949953421311 := by decide +kernel
private theorem row8q49_all (x : ℕ) : (562949953421311:ℕ).testBit (x%49)=true := (by decide +kernel : ∀ t : Fin 49, (562949953421311:ℕ).testBit t.val=true) ⟨_,Nat.mod_lt _ (by decide)⟩
private def row8q25 : SieveRow := ⟨25,33554431,[65536,5477541,26043160,26043160,5477541,2164736,5477541,26043160,26043160,5477541,65602,5477541,26043160,26043160,5477541,65602,5477541,26043160,26043160,5477541,2164736,5477541,26043160,26043160,5477541],[1,19483219,12988813,12988813,19483219,1048609,19483219,12988813,12988813,19483219,33793,19483219,12988813,12988813,19483219,33793,19483219,12988813,12988813,19483219,1048609,19483219,12988813,12988813,19483219],[]⟩
set_option maxRecDepth 10000 in
private theorem row8q25_ok : row8q25 = quarticRow 25 33554431 := by decide +kernel
private theorem row8q25_all (x : ℕ) : (33554431:ℕ).testBit (x%25)=true := (by decide +kernel : ∀ t : Fin 25, (33554431:ℕ).testBit t.val=true) ⟨_,Nat.mod_lt _ (by decide)⟩
private def row8q29 : SieveRow := ⟨29,50332672,[1048576,255453329,282466158,282466158,255453329,255453329,255453329,255453329,282466158,255453329,282466158,282466158,282466158,255453329,282466158,282466158,255453329,282466158,282466158,282466158,255453329,282466158,255453329,255453329,255453329,255453329,282466158,282466158,255453329],[1,332473075,204397837,204397837,332473075,332473075,332473075,332473075,204397837,332473075,204397837,204397837,204397837,332473075,204397837,204397837,332473075,204397837,204397837,204397837,332473075,204397837,332473075,332473075,332473075,332473075,204397837,204397837,332473075],[]⟩
set_option maxRecDepth 10000 in
private theorem row8q29_ok : row8q29 = quarticRow 29 50332672 := by decide +kernel
private def row8q23 : SieveRow := ⟨23,16385,[16384,5751449,5751449,5751449,5751449,2653542,5751449,2653542,5751449,5751449,2653542,2653542,5751449,5751449,2653542,2653542,5751449,2653542,5751449,2653542,2653542,2653542,2653542],[1,340831,340831,340831,340831,8047777,340831,8047777,340831,340831,8047777,8047777,340831,340831,8047777,8047777,340831,8047777,340831,8047777,8047777,8047777,8047777],[]⟩
set_option maxRecDepth 10000 in
private theorem row8q23_ok : row8q23 = quarticRow 23 16385 := by decide +kernel
private def rows8 := [row8q43,row8q8,row8q49,row8q25,row8q29,row8q23]
private def block8n0 : List ℕ := [1,7,5,35,3,21]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block8n0_ok : block8n0.all (testSquare (cores 2 [2,3,5,7]) rows8)=true := by decide +kernel
private def block8n6 : List ℕ := [15,105,2,14,10,70]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block8n6_ok : block8n6.all (testSquare (cores 2 [2,3,5,7]) rows8)=true := by decide +kernel
private def block8n12 : List ℕ := [6,42,30,210]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem block8n12_ok : block8n12.all (testSquare (cores 2 [2,3,5,7]) rows8)=true := by decide +kernel
private theorem total8 : (cores 2 [2,3,5,7]).all (testSquare (cores 2 [2,3,5,7]) rows8)=true := by
  nth_rw 1 [show cores 2 [2,3,5,7]=block8n0 ++ block8n6 ++ block8n12 by decide +kernel]
  simp only [List.all_append,block8n0_ok,block8n6_ok,block8n12_ok,Bool.and_self]
theorem classify8 {t a b x y : ℕ} (ha : a∈cores 2 [2,3,5,7]) (hb : b∈cores 2 [2,3,5,7])
    (hx : t+9=a*x^2) (hy : t=b*y^2)
    (q43 : (2267742732288:ℕ).testBit (t%43)=true)
    (q29 : (50332672:ℕ).testBit (t%29)=true)
    (q23 : (16385:ℕ).testBit (t%23)=true)
    : False := by
  have p43 : pass2 row8q43 a b=true := by rw [row8q43_ok];exact quartic_pass (by decide) q43 hx hy
  have p8 : pass2 row8q8 a b=true := by rw [row8q8_ok];exact quartic_pass (by decide) (row8q8_all t) hx hy
  have p49 : pass2 row8q49 a b=true := by rw [row8q49_ok];exact quartic_pass (by decide) (row8q49_all t) hx hy
  have p25 : pass2 row8q25 a b=true := by rw [row8q25_ok];exact quartic_pass (by decide) (row8q25_all t) hx hy
  have p29 : pass2 row8q29 a b=true := by rw [row8q29_ok];exact quartic_pass (by decide) q29 hx hy
  have p23 : pass2 row8q23 a b=true := by rw [row8q23_ok];exact quartic_pass (by decide) q23 hx hy
  have allok : rows8.all (fun r => pass2 r a b)=true := by simp [rows8,p43,p8,p49,p25,p29,p23]
  have pp := List.all_eq_true.mp (total8) a ha
  have cc := List.all_eq_true.mp pp b hb
  simp [allok] at cc
end StiffSmallOrder

end

section

open Finset StiffArithmetic Polynomial
namespace StiffSmallOrder
def bad (p n k i j : ℕ) : Bool :=
  decide (2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ (p-1)%j≠0)
def rejects (p n k i : ℕ) : Bool := bad p n k i (n-i) || bad p n k i (i-k)
theorem rejects_spec {p n k i : ℕ} (r : rejects p n k i = true) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬j∣p-1 := by
  have aux {j} (h : bad p n k i j = true) : 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬j∣p-1 := by
    obtain ⟨a,b,c,d⟩:=of_decide_eq_true h
    exact ⟨a,b,c,fun hv => d (Nat.mod_eq_zero_of_dvd hv)⟩
  simp only [rejects,Bool.or_eq_true] at r
  rcases r with l|r
  · exact ⟨_,aux l⟩
  · exact ⟨_,aux r⟩

private theorem jacobi_residue_exists {p : ℕ} [Fact p.Prime] (hp : 2 < p) (H : ℤ) :
    ∃ i : ℕ, i < p ∧ (p : ℤ) ∣ H + 2*(i : ℤ) := by
  let x : ZMod p := -(H : ZMod p)/2
  refine ⟨x.val, x.val_lt, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hn : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  dsimp [x]
  field_simp [hn] <;> ring


def indexAllowed (p off good i : ℕ) : Bool := (List.range p).all fun t =>
  decide ((t+off+2*i)%p ≠ 0) || good.testBit t
def indexCheck (m p off good i : ℕ) (rs : List ℕ) : Bool :=
  let n:=m/2
  let N:=(p-1)/2-m%2
  indexAllowed p off good i || rejects p n (N-n) i ||
    (decide ((∑ x∈range p, rs.count x) < n) &&
    (List.range p).all (fun x => decide (StiffFiniteField.jet n N i p (rs.count x) x ≠ 0)))
def maskCheck (m p off good : ℕ) (rows : List (List ℕ)) : Bool :=
  (List.range p).all fun i => indexCheck m p off good i (rows[i]?.getD [])
theorem mask_valid {d m p off good : ℕ} (hd:3≤d) (hm:6 ≤ m) (prime:p.Prime)
    (bound : 2*(m/2)+2*(m%2)-1<p) (shift : off+3=2*(m/2)+2*(m%2))
    (s : (jacobiFacePoly ℚ (m/2) (m%2) ((d:ℤ)+2*(m/2:ℕ)-2+2*(m%2:ℕ))).Splits)
    (rows : List (List ℕ)) (ok : maskCheck m p off good rows=true) :
    good.testBit ((d+1)%p)=true := by
  letI : Fact p.Prime:=⟨prime⟩
  let H:ℤ:=(d:ℤ)+2*(m/2:ℕ)-2+2*(m%2:ℕ)
  obtain ⟨b,hb⟩:=prime.odd_of_ne_two (by omega)
  obtain ⟨i,hi,ri⟩:=jacobi_residue_exists (p:=p) (by omega) H
  have h:=List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [indexCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with (allow|badcase)|⟨short,evals⟩
  · have dn : p∣(d+1+off+2*i) := by
      have hcast : ((d+1+off+2*i:ℕ):ℤ)=H+2*(i:ℤ) := by dsimp [H];push_cast;omega
      exact_mod_cast hcast.symm ▸ ri
    have zd := Nat.mod_eq_zero_of_dvd dn
    have eqn := ((Nat.mod_modEq (d+1) p).add_right off).add_right (2*i)
    have zero : ((d+1)%p+off+2*i)%p=0 := Eq.trans eqn zd
    have a:=List.all_eq_true.mp allow ((d+1)%p) (List.mem_range.mpr (Nat.mod_lt _ prime.pos))
    simpa [zero] using a
  · obtain ⟨j,lower,upper,branch,no⟩:=rejects_spec badcase
    exact (no (jacobi_residue_divisors hd (by omega) bound H rfl s (jacobi_reflected_splits s) ri j lower upper branch)).elim
  · have sp : (nodePolynomial p (m/2) ((p-1)/2-m%2) i).Splits := by
      rw [←jacobiFace_eq_nodePolynomial (H:=H) (e:=m%2) (by omega) (by omega) (by omega) (by omega) ri]
      exact jacobiFace_splits_mod bound s
    apply False.elim
    apply StiffFiniteField.nonsplit _ _ _ _ _ _ short sp
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp evals x (List.mem_range.mpr (mem_range.mp hx)))
private def m7p37Data : List (List ℕ) := [[], [], [0], [], [], [], [23], [7], [27], [11], [31], [15], [], [], [], [1], [], [], [], [2], [5], [], [36], [21], [], [7], [], [], [], [31], [], [17], [2], [], [33], [36], []]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem m7p37Check : maskCheck 7 37 5 39732674817 m7p37Data=true := by decide +kernel
theorem m7p37 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 3 1 ((d:ℤ)+2*3-2+2*1)).Splits) : (39732674817:ℕ).testBit ((d+1)%37)=true := mask_valid (m:=7) hd (by decide) (by decide) (by decide) (by decide) s _ m7p37Check
private def m7p13Data : List (List ℕ) := [[], [], [0], [1], [], [], [], [9], [2], [], [12], [5], []]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem m7p13Check : maskCheck 7 13 5 2377 m7p13Data=true := by decide +kernel
theorem m7p13 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 3 1 ((d:ℤ)+2*3-2+2*1)).Splits) : (2377:ℕ).testBit ((d+1)%13)=true := mask_valid (m:=7) hd (by decide) (by decide) (by decide) (by decide) s _ m7p13Check
private def m7p31Data : List (List ℕ) := [[], [], [0], [], [20], [], [], [], [], [], [12], [], [1], [], [], [17], [3], [11], [], [], [3], [16], [], [], [16], [29], [], [], [21], [29], [15]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem m7p31Check : maskCheck 7 31 5 622334001 m7p31Data=true := by decide +kernel
theorem m7p31 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 3 1 ((d:ℤ)+2*3-2+2*1)).Splits) : (622334001:ℕ).testBit ((d+1)%31)=true := mask_valid (m:=7) hd (by decide) (by decide) (by decide) (by decide) s _ m7p31Check
private def m8p43Data : List (List ℕ) := [[], [], [0, 0], [0, 32], [38], [26, 41], [31, 32], [17], [3], [], [17], [27], [], [41], [27], [12, 13], [3, 18], [6], [1, 12], [1, 1], [], [], [37], [36], [31], [], [40], [24, 30], [7], [4], [13, 14], [], [], [], [30, 31], [40], [37], [14, 20], [4], [], [13], [8], [7]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem m8p43Check : maskCheck 8 43 5 2267742732288 m8p43Data=true := by decide +kernel
theorem m8p43 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 4 0 ((d:ℤ)+2*4-2+2*0)).Splits) : (2267742732288:ℕ).testBit ((d+1)%43)=true := mask_valid (m:=8) hd (by decide) (by decide) (by decide) (by decide) s _ m8p43Check
private def m8p29Data : List (List ℕ) := [[], [], [0, 0], [0], [], [], [8, 19], [], [11, 22], [], [], [1], [1, 1], [], [], [4], [16], [], [], [26], [4], [6], [24], [26], [4], [], [], [14], [26]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem m8p29Check : maskCheck 8 29 5 50332672 m8p29Data=true := by decide +kernel
theorem m8p29 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 4 0 ((d:ℤ)+2*4-2+2*0)).Splits) : (50332672:ℕ).testBit ((d+1)%29)=true := mask_valid (m:=8) hd (by decide) (by decide) (by decide) (by decide) s _ m8p29Check
private def m8p23Data : List (List ℕ) := [[], [], [], [0, 14], [], [15], [9], [], [1, 10], [], [], [], [16], [5], [14, 17], [], [20], [], [4], [], [7, 10], [19], [8]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem m8p23Check : maskCheck 8 23 5 16385 m8p23Data=true := by decide +kernel
theorem m8p23 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 4 0 ((d:ℤ)+2*4-2+2*0)).Splits) : (16385:ℕ).testBit ((d+1)%23)=true := mask_valid (m:=8) hd (by decide) (by decide) (by decide) (by decide) s _ m8p23Check
private def m9p83Data : List (List ℕ) := [[], [], [0, 0], [0], [], [], [78], [71], [31], [22, 79], [66], [71, 73], [], [69], [], [15, 34], [], [51], [10], [], [], [], [74], [33], [], [50, 69], [], [15], [], [11, 13], [18], [5, 62], [53], [13], [6], [], [], [1], [1, 1], [], [], [82], [36, 51], [], [65, 81], [55], [], [], [23, 34], [], [8], [18], [45], [47], [23], [5], [], [], [17, 52], [], [], [], [], [], [], [32, 67], [], [], [79], [61], [37], [39], [66], [76], [], [50, 61], [], [], [29], [3, 19], [], [33, 48], [2]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem m9p83Check : maskCheck 9 83 7 0 m9p83Data=true := by decide +kernel
theorem m9p83 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 4 1 ((d:ℤ)+2*4-2+2*1)).Splits) : (0:ℕ).testBit ((d+1)%83)=true := mask_valid (m:=9) hd (by decide) (by decide) (by decide) (by decide) s _ m9p83Check
private def m10p47Data : List (List ℕ) := [[], [], [], [0, 0, 14], [0], [], [28, 39], [6], [], [14, 41, 44], [30, 37], [13, 14, 20], [28, 34, 35], [11, 18], [4, 7, 34], [], [42], [9, 20], [], [1], [1, 1, 34], [], [], [], [], [15], [2, 32], [], [46], [], [9], [2, 25, 34], [], [], [], [3, 24, 45], [], [], [], [14, 23, 46], [39], [], [2], [], [16, 46], [33], []]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem m10p47Check : maskCheck 10 47 7 0 m10p47Data=true := by decide +kernel
theorem m10p47 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 5 0 ((d:ℤ)+2*5-2+2*0)).Splits) : (0:ℕ).testBit ((d+1)%47)=true := mask_valid (m:=10) hd (by decide) (by decide) (by decide) (by decide) s _ m10p47Check
end StiffSmallOrder

end

section

open Polynomial StiffArithmetic
namespace StiffSmallOrder
theorem core_face {n e j X : ℕ} {V : ℤ} (l : List ℕ) (nd : l.Nodup)
    (large : ∀ p : ℕ, p.Prime → p∉l → 2*n+2*e-1 < p)
    (pos : 0<X) (hj : 0<j) (hn : j≤n)
    (eqn : V+2*((n-j:ℕ):ℤ)=(X:ℤ) ∨ V+2*((n-j:ℕ):ℤ)= -(X:ℤ))
    (split : (jacobiFacePoly ℚ n e V).Splits) :
    ∃ c∈cores j l, ∃ x, X=c*x^j := by
  apply decompose pos hj l nd
  intro p prime div out
  letI : Fact p.Prime:=⟨prime⟩
  have castDiv : (p:ℤ)∣(X:ℤ) := by exact_mod_cast div
  have hdiv : (p:ℤ)∣V+2*((n-j:ℕ):ℤ) := by
    rcases eqn with h|h <;> simp [h,castDiv]
  have ab : (V+2*((n-j:ℕ):ℤ)).natAbs=X := by
    rcases eqn with h|h <;> simp [h]
  have nz : V+2*((n-j:ℕ):ℤ)≠0 := by intro h;simp [h] at ab;omega
  simpa only [ab] using jacobiFace_factorization (large p prime out) hj hn hdiv nz split
theorem small5 : ∀ p:ℕ, p.Prime → p∉[2,3,5] → 5<p := by
  intro p prime out
  by_contra! h
  interval_cases p <;> norm_num at *
theorem small7 : ∀ p:ℕ, p.Prime → p∉[2,3,5,7] → 7<p := by
  intro p prime out
  by_contra! h
  interval_cases p <;> norm_num at *
theorem cancel_cubic {T w y D : ℕ} (ht : 0<T) (hD : D=5 ∨ D=105)
    (sq : w^2=(2*D)*T) (cube : T+2=2*y^3) : False := by
  have sf : Squarefree (2*D) := by rcases hD with rfl|rfl <;> decide +kernel
  have div : 2*D∣w^2 := sq ▸ dvd_mul_right _ _
  obtain ⟨v,hv⟩:=sf.isRadical 2 w div
  rw [hv] at sq
  have cancel : T=(2*D)*v^2 := by rcases hD with rfl|rfl <;> nlinarith only [sq]
  have eqn : (y:ℤ)^3=1+(D:ℤ)*(v:ℤ)^2 := by
    have hc : y^3=1+D*v^2 := by nlinarith only [cube,cancel]
    exact_mod_cast hc
  have yp : 0<y := by
    by_contra! h
    have zero : y=0 := by omega
    simp [zero] at cube
  have yo := nagell (D:ℤ) (v:ℤ) y yp (by rcases hD with rfl|rfl <;> norm_num) eqn
  simp [yo] at cube
  omega
end StiffSmallOrder

end

open StiffArithmetic Polynomial
namespace StiffSmallOrder
private theorem order6 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 3 0 ((d:ℤ)+2*3-2+2*0)).Splits) : False := by
  let T:=d+1
  have tp : 0<T := by dsimp [T];omega
  let H : ℤ := (d:ℤ)+2*3-2+2*0
  change (jacobiFacePoly ℚ 3 0 H).Splits at s
  have ref := jacobi_reflected_splits s
  obtain ⟨a,ha,x,hx⟩ := core_face (n:=3) (e:=0) (j:=3) (V:=H) (X:=T+3) [2,3,5] (by decide) small5 (by omega) (by decide) (by decide) (Or.inl (by dsimp [H,T];push_cast;omega)) s
  obtain ⟨b,hb,y,hy⟩ := core_face (n:=3) (e:=0) (j:=3) (V:=(2*(0:ℤ)+1-H)) (X:=T+2) [2,3,5] (by decide) small5 (by omega) (by decide) (by decide) (Or.inr (by dsimp [H,T];push_cast;omega)) ref
  obtain ⟨c,hc,z,hz⟩ := core_face (n:=3) (e:=0) (j:=2) (V:=H) (X:=T+5) [2,3,5] (by decide) small5 (by omega) (by decide) (by decide) (Or.inl (by dsimp [H,T];push_cast;omega)) s
  have seq : (jacobiFacePoly ℚ 3 0 ((T:ℤ)+(2*(0:ℤ)+1+2))).Splits := by
    have eqn : ((T:ℤ)+(2*(0 : ℤ)+1+2))=H := by dsimp [T,H];push_cast;ring
    simpa only [eqn] using s
  obtain ⟨w,hw⟩ := square_disc (e:=0) (by decide) tp hz seq
  obtain ⟨_,hbv,hcv⟩ := classify6 ha hb hc hx hy hz hw
  subst b
  subst c
  exact cancel_cubic (D:=5) tp (by decide) hw hy
private theorem order7 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 3 1 ((d:ℤ)+2*3-2+2*1)).Splits) : False := by
  let T:=d+1
  have tp : 0<T := by dsimp [T];omega
  let H : ℤ := (d:ℤ)+2*3-2+2*1
  change (jacobiFacePoly ℚ 3 1 H).Splits at s
  have ref := jacobi_reflected_splits s
  obtain ⟨a,ha,x,hx⟩ := core_face (n:=3) (e:=1) (j:=3) (V:=H) (X:=T+5) [2,3,5,7] (by decide) small7 (by omega) (by decide) (by decide) (Or.inl (by dsimp [H,T];push_cast;omega)) s
  obtain ⟨b,hb,y,hy⟩ := core_face (n:=3) (e:=1) (j:=3) (V:=(2*(1:ℤ)+1-H)) (X:=T+2) [2,3,5,7] (by decide) small7 (by omega) (by decide) (by decide) (Or.inr (by dsimp [H,T];push_cast;omega)) ref
  obtain ⟨c,hc,z,hz⟩ := core_face (n:=3) (e:=1) (j:=2) (V:=H) (X:=T+7) [2,3,5,7] (by decide) small7 (by omega) (by decide) (by decide) (Or.inl (by dsimp [H,T];push_cast;omega)) s
  have seq : (jacobiFacePoly ℚ 3 1 ((T:ℤ)+(2*(1:ℤ)+1+2))).Splits := by
    have eqn : ((T:ℤ)+(2*(1 : ℤ)+1+2))=H := by dsimp [T,H];push_cast;ring
    simpa only [eqn] using s
  obtain ⟨w,hw⟩ := square_disc (e:=1) (by decide) tp hz seq
  obtain ⟨_,hbv,hcv⟩ := classify7 ha hb hc hx hy hz hw (m7p37 hd s) (m7p13 hd s) (m7p31 hd s)
  subst b
  subst c
  exact cancel_cubic (D:=105) tp (by decide) hw hy
private theorem order8 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 4 0 ((d:ℤ)+2*4-2+2*0)).Splits) : False := by
  let T:=d+1
  have tp : 0<T := by dsimp [T];omega
  let H : ℤ := (d:ℤ)+2*4-2+2*0
  change (jacobiFacePoly ℚ 4 0 H).Splits at s
  have ref := jacobi_reflected_splits s
  obtain ⟨a,ha,x,hx⟩ := core_face (n:=4) (e:=0) (j:=2) (V:=H) (X:=T+9) [2,3,5,7] (by decide) small7 (by omega) (by decide) (by decide) (Or.inl (by dsimp [H,T];push_cast;omega)) s
  obtain ⟨b,hb,y,hy⟩ := core_face (n:=4) (e:=0) (j:=2) (V:=(2*(0:ℤ)+1-H)) (X:=T) [2,3,5,7] (by decide) small7 (by omega) (by decide) (by decide) (Or.inr (by dsimp [H,T];push_cast;omega)) ref
  exact classify8 ha hb hx hy (m8p43 hd s) (m8p29 hd s) (m8p23 hd s)
private theorem order9 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 4 1 ((d:ℤ)+2*4-2+2*1)).Splits) : False := by
  simpa using m9p83 hd s
private theorem order10 {d : ℕ} (hd:3≤d) (s:(jacobiFacePoly ℚ 5 0 ((d:ℤ)+2*5-2+2*0)).Splits) : False := by
  simpa using m10p47 hd s
end StiffSmallOrder
theorem result : OMA.R_arxiv_2504_17184_R1.H1 := by
  intro d m hd hm small stiff
  have h:=StiffArithmetic.geometry_reciprocal_nodes d m hd hm stiff
  interval_cases m
  · exact StiffSmallOrder.order6 hd h
  · exact StiffSmallOrder.order7 hd h
  · exact StiffSmallOrder.order8 hd h
  · exact StiffSmallOrder.order9 hd h
  · exact StiffSmallOrder.order10 hd h

end Child0

namespace Child1

noncomputable section
open Polynomial MeasureTheory
namespace StiffArithmetic

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

def projection {d : ℕ} (v x : Ambient d) := @inner ℝ _ _ v x

def linearForm {d : ℕ} (v : Ambient d) : MvPolynomial (Fin d) ℝ :=
  ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i

theorem linearForm_eval {d : ℕ} (v x : Ambient d) :
    MvPolynomial.eval (fun i => x i) (linearForm v) = projection v x := by
  simp [linearForm, projection, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem linearForm_degree {d : ℕ} (v : Ambient d) : (linearForm v).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

def liftProjection {d : ℕ} (v : Ambient d) (q : ℝ[X]) : MvPolynomial (Fin d) ℝ :=
  ∑ i ∈ Finset.range (q.natDegree+1), MvPolynomial.C (q.coeff i) * (linearForm v)^i

theorem liftProjection_eval {d : ℕ} (v x : Ambient d) (q : ℝ[X]) :
    MvPolynomial.eval (fun i => x i) (liftProjection v q) = q.eval (projection v x) := by
  rw [eval_eq_sum_range]
  simp [liftProjection, linearForm_eval]

theorem liftProjection_degree {d : ℕ} (v : Ambient d) (q : ℝ[X]) :
    (liftProjection v q).totalDegree ≤ q.natDegree := by
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i hi
  have h := MvPolynomial.totalDegree_pow (linearForm v) i
  have hi' := Finset.mem_range.mp hi
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  exact h.trans ((Nat.mul_le_mul_left i (linearForm_degree v)).trans (by omega))

def sphereAverage {d : ℕ} (v : Ambient d) (q : ℝ[X]) :=
  (∫ y : Metric.sphere (0 : Ambient d) 1, q.eval (projection v (y : Ambient d))
     ∂((volume : Measure (Ambient d)).toSphere)) /
      (((volume : Measure (Ambient d)).toSphere Set.univ).toReal)

/-- The projected nodes carry their positive rational relative multiplicities. -/
theorem projected_quadrature {d m : ℕ} {pts : Finset (Ambient d)}
    (stiff : OMA.S_arxiv_2504_17184.IsStiff d m pts) :
    ∃ (v : Ambient d) (nodes : Finset ℝ) (weight : ℝ → ℚ),
      ‖v‖ = 1 ∧ nodes = pts.image (projection v) ∧ nodes.card ≤ m ∧
      (∀ s ∈ nodes, 0 < weight s) ∧
      ∀ q : ℝ[X], q.natDegree ≤ 2*m-1 →
        ∑ s ∈ nodes, (weight s : ℝ) * q.eval s = sphereAverage v q := by
  classical
  obtain ⟨ne, _, design, v, vu, bound⟩ := stiff
  let nodes := pts.image (projection v)
  let w (s : ℝ) : ℚ := ((pts.filter (fun x => projection v x = s)).card : ℚ) / pts.card
  refine ⟨v, nodes, w, vu, rfl, bound, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp hs
    have has : (pts.filter (fun z => projection v z = s)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx,eq⟩⟩
    exact div_pos (by exact_mod_cast has.card_pos) (by exact_mod_cast ne.card_pos)
  · intro q hq
    have id := design (liftProjection v q) ((liftProjection_degree v q).trans hq)
    simp only [liftProjection_eval] at id
    change _ = sphereAverage v q at id
    rw [← id]
    have ht := Finset.sum_fiberwise_of_maps_to' (s := pts) (t := nodes) (g := projection v)
      (fun x hx => Finset.mem_image_of_mem _ hx) (fun s => q.eval s)
    simp only [Finset.sum_const, nsmul_eq_mul] at ht
    rw [← ht, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    simp [w, div_mul_eq_mul_div]

def nodalPolynomial (nodes : Finset ℝ) : ℝ[X] := ∏ s ∈ nodes, (X-C s)

/-- The projected nodal polynomial is orthogonal to every test polynomial
of degree at most m−1 under the normalized sphere measure. -/
theorem nodal_orthogonality {d m : ℕ} {pts : Finset (Ambient d)}
    (stiff : OMA.S_arxiv_2504_17184.IsStiff d m pts) (hm : 0 < m) :
    ∃ (v : Ambient d) (nodes : Finset ℝ), ‖v‖ = 1 ∧ nodes = pts.image (projection v) ∧
      nodes.card ≤ m ∧ ∀ q : ℝ[X], q.natDegree < m →
      sphereAverage v (nodalPolynomial nodes * q) = 0 := by
  classical
  obtain ⟨v,nodes,w,hv,hN,card,_,quad⟩ := projected_quadrature stiff
  refine ⟨v,nodes,hv,hN,card,?_⟩
  intro q hq
  have deg : (nodalPolynomial nodes).natDegree = nodes.card := by simp [nodalPolynomial]
  rw [← quad _ ((natDegree_mul_le).trans (by omega))]
  apply Finset.sum_eq_zero
  intro s hs
  have z : (nodalPolynomial nodes).eval s = 0 := by
    simp only [nodalPolynomial, eval_prod]
    exact Finset.prod_eq_zero hs (by simp)
  simp [z]

end StiffArithmetic
end

noncomputable section
open Polynomial MeasureTheory
namespace StiffArithmetic

private theorem projection_continuous {d : ℕ} (v : Ambient d) : Continuous (projection v) :=
  continuous_const.inner continuous_id

private theorem projection_interval {d : ℕ} (hd : 2 ≤ d) {v : Ambient d} (hv : ‖v‖ = 1) :
    Set.Icc (-1 : ℝ) 1 ⊆ projection v '' Metric.sphere (0 : Ambient d) 1 := by
  have hr : 1 < Module.rank ℝ (Ambient d) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [Ambient] using (show 1 < d by omega))
  have hp : v ∈ Metric.sphere (0 : Ambient d) 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  have hn : -v ∈ Metric.sphere (0 : Ambient d) 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  have iv := (isPreconnected_sphere hr (0 : Ambient d) 1).intermediate_value hn hp
    (projection_continuous v).continuousOn
  simpa [projection,real_inner_self_eq_norm_sq,hv] using iv

theorem sphere_square_positive {d : ℕ} (hd : 2 ≤ d) {v : Ambient d} (hv : ‖v‖ = 1)
    {P : ℝ[X]} (hn : P ≠ 0) : 0 < sphereAverage v (P*P) := by
  have ex : ∃ t ∈ Set.Icc (-1 : ℝ) 1, P.eval t ≠ 0 := by
    by_contra! h
    apply hn
    exact eq_zero_of_infinite_isRoot _ ((Set.Icc_infinite (by norm_num : (-1:ℝ)<1)).mono h)
  obtain ⟨t,ht,nonzero⟩ := ex
  obtain ⟨y,ys,iy⟩ := projection_interval hd hv ht
  let f (a : Metric.sphere (0 : Ambient d) 1) := (P.eval (projection v (a : Ambient d)))^2
  have cf : Continuous f := (P.continuous.comp ((projection_continuous v).comp continuous_subtype_val)).pow 2
  have pos : 0 < ∫ a, f a ∂(volume : Measure (Ambient d)).toSphere := by
    apply cf.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun _ => sq_nonneg _) (x := ⟨y, ys⟩)
    simpa only [f, iy, ne_eq, pow_eq_zero_iff (by decide : 2 ≠ 0)] using nonzero
  have : Nonempty (Metric.sphere (0 : Ambient d) 1) := ⟨⟨y,ys⟩⟩
  have mass : 0 < (((volume : Measure (Ambient d)).toSphere) Set.univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ Set.univ_nonempty) (measure_ne_top _ _)
  apply div_pos _ mass
  simpa [f,pow_two] using pos

/-- The canonical design hypothesis forces exactly m distinct projections. -/
theorem projected_gauss_rule {d m : ℕ} (hd : 2 ≤ d) {pts : Finset (Ambient d)}
    (stiff : OMA.S_arxiv_2504_17184.IsStiff d m pts) :
    ∃ (v : Ambient d) (nodes : Finset ℝ) (w : ℝ → ℚ), ‖v‖ = 1 ∧
      nodes = pts.image (projection v) ∧ nodes.card = m ∧
      (∀ s ∈ nodes, 0 < w s) ∧
      ∀ q : ℝ[X], q.natDegree ≤ 2*m-1 →
        ∑ s ∈ nodes, (w s : ℝ)*q.eval s = sphereAverage v q := by
  classical
  obtain ⟨v,nodes,w,hv,hN,card,positive,quad⟩ := projected_quadrature stiff
  refine ⟨v,nodes,w,hv,hN,?_,positive,quad⟩
  apply card.antisymm
  by_contra! lt
  let P := nodalPolynomial nodes
  have pmon : P.Monic := monic_prod_X_sub_C _ _
  have pd : P.natDegree = nodes.card := by simp [P,nodalPolynomial]
  have z : sphereAverage v (P*P) = 0 := by
    rw [← quad _ (natDegree_mul_le.trans (by omega))]
    apply Finset.sum_eq_zero
    intro s hs
    have es : P.eval s = 0 := by
      simp only [P, nodalPolynomial, eval_prod]
      exact Finset.prod_eq_zero hs (by simp)
    simp [es]
  exact (ne_of_gt (sphere_square_positive hd hv pmon.ne_zero)) z

end StiffArithmetic
end

noncomputable section
open MeasureTheory Set Metric
open scoped Pointwise
namespace StiffArithmetic

abbrev UnitSphere (d : ℕ) := sphere (0 : Ambient d) 1

def sphereRotation {d : ℕ} (e : Ambient d ≃ₗᵢ[ℝ] Ambient d) : UnitSphere d ≃ₜ UnitSphere d where
  toFun x := ⟨e x, by simpa only [mem_sphere, dist_zero_right, e.norm_map] using x.property⟩
  invFun x := ⟨e.symm x, by simpa only [mem_sphere, dist_zero_right, e.symm.norm_map] using x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Orthogonal transformations preserve the exact spherical measure used by the canonical statement. -/
theorem sphereRotation_preserving {d : ℕ} (e : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    MeasurePreserving (sphereRotation e)
      (volume : Measure (Ambient d)).toSphere (volume : Measure (Ambient d)).toSphere := by
  let E := sphereRotation e
  let μ : Measure (Ambient d) := volume
  refine ⟨E.continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply E.continuous.measurable hs, μ.toSphere_apply' (E.continuous.measurable hs),
    μ.toSphere_apply' hs]
  congr 1
  have cone :
      Ioo (0:ℝ) 1 • (Subtype.val '' (E ⁻¹' s)) =
        e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext z
    constructor
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨E y,hy,rfl⟩,(e.map_smul r (y:Ambient d)).symm⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
      refine ⟨r,hr,_,⟨E.symm y,by simpa using hy,rfl⟩,e.injective ?_⟩
      rw [e.map_smul]
      change r • e (e.symm (y:Ambient d)) = e z
      simpa using he
  rw [cone]
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

end StiffArithmetic
end

noncomputable section
open MeasureTheory Polynomial
namespace StiffArithmetic

def axisStatistic {d : ℕ} (v u : Ambient d) (T : ℝ[X]) (x : Ambient d) :=
  projection u x * T.eval (projection v x)

theorem design_rotation_statistic {d t : ℕ} {pts : Finset (Ambient d)}
    (design : OMA.S_arxiv_2504_17184.IsSphDesign d t pts)
    (v u : Ambient d) (T : ℝ[X]) (deg : 1+T.natDegree ≤ t)
    (e : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    (∑ x ∈ pts, axisStatistic v u T x) / pts.card =
      (∑ x ∈ pts, axisStatistic (e v) (e u) T x) / pts.card := by
  let μ := (volume : Measure (Ambient d)).toSphere
  have mean (V U : Ambient d) :
      (∑ x ∈ pts, axisStatistic V U T x) / pts.card =
      (∫ y : UnitSphere d, axisStatistic V U T y ∂μ) / (μ Set.univ).toReal := by
    have hd := (MvPolynomial.totalDegree_mul (linearForm U) (liftProjection V T)).trans
      ((Nat.add_le_add (linearForm_degree U) (liftProjection_degree V T)).trans deg)
    simpa [axisStatistic, linearForm_eval, liftProjection_eval, μ] using design _ hd
  rw [mean,mean]
  congr 1
  have h := (sphereRotation_preserving e).integral_comp (sphereRotation e).measurableEmbedding
    (fun y : UnitSphere d => axisStatistic (e v) (e u) T y)
  change (∫ y : UnitSphere d, projection (e u) (e (y : Ambient d)) *
    T.eval (projection (e v) (e (y : Ambient d))) ∂μ) = _ at h
  simpa [axisStatistic, projection,e.inner_map_map] using h

/-- Differentiate a finite rotational moment, with no differentiation under an integral. -/
theorem finite_rotation_derivative {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (P : ℝ[X])
    (fixed : ∀ t : ℝ,
      ∑ i ∈ S, (Real.cos t*b i-Real.sin t*a i) * P.eval (Real.cos t*a i+Real.sin t*b i) =
        ∑ i ∈ S, b i * P.eval (a i)) :
    ∑ i ∈ S, ((b i)^2*P.derivative.eval (a i) - a i*P.eval (a i)) = 0 := by
  let f (i : ι) (t : ℝ) :=
    (Real.cos t*b i-Real.sin t*a i) * P.eval (Real.cos t*a i+Real.sin t*b i)
  have dc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have ds : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have diff (i : ι) : HasDerivAt (f i)
      ((b i)^2*P.derivative.eval (a i) - a i*P.eval (a i)) 0 := by
    let A (t : ℝ) := Real.cos t*b i-Real.sin t*a i
    let B (t : ℝ) := Real.cos t*a i+Real.sin t*b i
    have hA : HasDerivAt A (-a i) 0 := by
      simpa [A, Pi.sub_def] using ((dc.mul_const (b i)).sub (ds.mul_const (a i)))
    have hB : HasDerivAt B (b i) 0 := by
      simpa [B, Pi.add_def] using ((dc.mul_const (a i)).add (ds.mul_const (b i)))
    apply (hA.mul ((P.hasDerivAt (B 0)).comp 0 hB)).congr_deriv
    simp [A,B]
    ring
  have h := HasDerivAt.fun_sum (u := S) (fun i _ => diff i)
  have same : (fun t => ∑ i ∈ S, f i t) = (fun _ : ℝ => ∑ i ∈ S, b i * P.eval (a i)) :=
    funext fixed
  rw [same] at h
  exact h.unique (hasDerivAt_const _ _)

end StiffArithmetic
end

noncomputable section
open Polynomial Submodule
open scoped InnerProductSpace
namespace StiffArithmetic

/-- Reflection in the projection axis reverses the transverse component. -/
theorem design_transverse_sum {d t : ℕ} {pts : Finset (Ambient d)}
    (ne : pts.Nonempty) (design : OMA.S_arxiv_2504_17184.IsSphDesign d t pts)
    (v u : Ambient d) (orth : ⟪v,u⟫_ℝ = 0) (T : ℝ[X]) (deg : 1+T.natDegree ≤ t) :
    ∑ x ∈ pts, axisStatistic v u T x = 0 := by
  let e := (ℝ ∙ v).reflection
  have fix : e v = v := reflection_mem_subspace_eq_self (mem_span_singleton_self v)
  have flip : e u = -u := reflection_mem_subspace_orthogonalComplement_eq_neg
    (mem_orthogonal_singleton_iff_inner_right.mpr orth)
  have h := design_rotation_statistic design v u T deg e
  rw [fix, flip, div_left_inj' (by exact_mod_cast ne.card_pos.ne' : (pts.card:ℝ) ≠ 0)] at h
  have sign (x : Ambient d) : axisStatistic v (-u) T x = -(axisStatistic v u T x) := by
    simp [axisStatistic, projection, inner_neg_left]
  simp_rw [sign, Finset.sum_neg_distrib] at h
  linarith

/-- Differentiate the transverse moment in the plane of two orthonormal directions. -/
theorem design_plane_pearson {d t : ℕ} {pts : Finset (Ambient d)}
    (ne : pts.Nonempty) (design : OMA.S_arxiv_2504_17184.IsSphDesign d t pts)
    (v u : Ambient d) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (orth : ⟪v,u⟫_ℝ = 0)
    (T : ℝ[X]) (deg : 1+T.natDegree ≤ t) :
    ∑ x ∈ pts, ((projection u x)^2*T.derivative.eval (projection v x) -
      projection v x*T.eval (projection v x)) = 0 := by
  apply finite_rotation_derivative
  intro θ
  let V := Real.cos θ • v + Real.sin θ • u
  let U := Real.cos θ • u - Real.sin θ • v
  have vu : ⟪u,v⟫_ℝ = 0 := (real_inner_comm v u).trans orth
  have rot : ⟪V,U⟫_ℝ = 0 := by
    simp [V, U, inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      orth, vu, real_inner_self_eq_norm_sq, hv, hu]
    <;> ring
  have base := design_transverse_sum ne design v u orth T deg
  have rotated := design_transverse_sum ne design V U rot T deg
  simpa [V, U, axisStatistic, projection, inner_sub_left, inner_add_left, real_inner_smul_left]
    using rotated.trans base.symm

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- The one-variable integration-by-parts identity for a sphere, tested on a quadrature rule. -/
def DiscretePearson (S : Finset ℝ) (w : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ T : ℝ[X], T.natDegree ≤ 2*S.card-2 →
    ∑ z ∈ S, w z * ((1-z^2)*T.derivative.eval z-b*z*T.eval z) = 0

private theorem nodal_zero {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) :
    (nodalPolynomial S).eval x = 0 := by
  simp only [nodalPolynomial, eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

private theorem nodal_factor {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) :
    nodalPolynomial S = (X-C x)*nodalPolynomial (S.erase x) :=
  (Finset.mul_prod_erase S (fun t : ℝ => X-C t) hx).symm

theorem pearson_at_node {S : Finset ℝ} {w : ℝ → ℝ} {b : ℝ} (h : DiscretePearson S w b)
    {x : ℝ} (hx : x ∈ S) (hw : w x ≠ 0) :
    (1-x^2)*(nodalPolynomial S).derivative.derivative.eval x =
      b*x*(nodalPolynomial S).derivative.eval x := by
  classical
  let R := nodalPolynomial (S.erase x)
  have eval_ne : R.eval x ≠ 0 := by
    simp only [R, nodalPolynomial, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun z hz => sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm)
  have n : R.natDegree = S.card-1 := by simp [R,nodalPolynomial, Finset.card_erase_of_mem hx]
  have hp := h (R*R) (natDegree_mul_le.trans (by omega))
  rw [Finset.sum_eq_single x] at hp
  · rw [nodal_factor hx]
    change (1-x^2)*(((X-C x)*R).derivative.derivative.eval x) =
      b*x*(((X-C x)*R).derivative.eval x)
    simp [derivative_mul] at hp ⊢
    apply (mul_right_cancel₀ eval_ne)
    linear_combination hp.resolve_left hw
  · intro z hz ne
    have rz : R.eval z = 0 := nodal_zero (Finset.mem_erase.mpr ⟨ne,hz⟩)
    simp [derivative_mul,rz]
  · exact fun hh => (hh hx).elim

/-- Applying integration by parts to a polynomial supported to first order at
two nodes gives the Christoffel weight ratio without an orthogonal-polynomial table. -/
theorem pearson_weight_ratio {S : Finset ℝ} {w : ℝ → ℝ} {b : ℝ} (h : DiscretePearson S w b)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    w x*(1-x^2)*((nodalPolynomial S).derivative.eval x)^2 =
    w y*(1-y^2)*((nodalPolynomial S).derivative.eval y)^2 := by
  classical
  by_cases equal : x=y
  · subst y; rfl
  have hy' := Finset.mem_erase.mpr ⟨Ne.symm equal,hy⟩
  let U := (S.erase x).erase y
  let R := nodalPolynomial U
  let T : ℝ[X] := (X-C x)*(X-C y)*R^2
  have nr : R.natDegree = S.card-1-1 := by
    simp [R,U,nodalPolynomial,Finset.card_erase_of_mem hy',Finset.card_erase_of_mem hx]
  have d2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨x,hx,y,hy,equal⟩
  have td : T.natDegree ≤ 2*S.card-2 := by
    have h₁ : ((X-C x)*(X-C y)).natDegree ≤ 2 := by
      exact natDegree_mul_le.trans (by simp)
    have h₂ : T.natDegree ≤ ((X-C x)*(X-C y)).natDegree + (R^2).natDegree := natDegree_mul_le
    rw [natDegree_pow] at h₂
    omega
  let v (z : ℝ) := w z*((1-z^2)*T.derivative.eval z-b*z*T.eval z)
  have pair : v x + v y = 0 := by
    have all := h T td
    change ∑ z ∈ S, v z = 0 at all
    rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hy'] at all
    have tail : ∑ z ∈ U, v z = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have rz : R.eval z = 0 := nodal_zero hz
      simp [v,T,derivative_mul,derivative_pow,rz]
    change v x + (v y + ∑ z ∈ U, v z) = 0 at all
    simpa [tail] using all
  rw [nodal_factor hx, nodal_factor hy']
  change w x*(1-x^2)*(((X-C x)*((X-C y)*R)).derivative.eval x)^2 =
    w y*(1-y^2)*(((X-C x)*((X-C y)*R)).derivative.eval y)^2
  simp [v,T,derivative_mul,derivative_pow] at pair ⊢
  linear_combination (x-y)*pair

end StiffArithmetic
end

noncomputable section
open Polynomial
open scoped InnerProductSpace
namespace StiffArithmetic

/-- Sum the plane identity over the other vectors of an orthonormal basis through the axis. -/
theorem design_sphere_pearson {d t : ℕ} (hd : 0 < d) {pts : Finset (Ambient d)}
    (ne : pts.Nonempty) (unit : ∀ x ∈ pts, ‖x‖ = 1)
    (design : OMA.S_arxiv_2504_17184.IsSphDesign d t pts) (v : Ambient d) (hv : ‖v‖ = 1)
    (T : ℝ[X]) (deg : 1+T.natDegree ≤ t) :
    ∑ x ∈ pts, ((1-(projection v x)^2)*T.derivative.eval (projection v x) -
      ((d:ℝ)-1)*projection v x*T.eval (projection v x)) = 0 := by
  classical
  let i₀ : Fin d := ⟨0,hd⟩
  have oneVec : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict (fun _ => v)) :=
    orthonormal_subsingleton_iff.mpr (fun _ => hv)
  obtain ⟨B, extB⟩ := oneVec.exists_orthonormalBasis_extension_of_card_eq (by simp [Ambient])
  have first : B i₀ = v := extB i₀ (Set.mem_singleton i₀)
  let J := Finset.univ.erase i₀
  have size : (J.card:ℝ) = (d:ℝ)-1 := by
    simp [J, Nat.cast_sub (by omega : 1 ≤ d)]
  have pythag (x : Ambient d) (hx : x ∈ pts) :
      ∑ i ∈ J, (projection (B i) x)^2 = 1-(projection v x)^2 := by
    have total := B.sum_sq_inner_right x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), first, unit x hx] at total
    change ∑ i ∈ Finset.univ.erase i₀, ⟪B i,x⟫_ℝ ^ 2 = 1-⟪v,x⟫_ℝ ^ 2
    linarith
  let term (i : Fin d) (x : Ambient d) := (projection (B i) x)^2*T.derivative.eval (projection v x) -
    projection v x*T.eval (projection v x)
  have perPoint (x : Ambient d) (hx : x ∈ pts) :
      ∑ i ∈ J, term i x = (1-(projection v x)^2)*T.derivative.eval (projection v x) -
        ((d:ℝ)-1)*projection v x*T.eval (projection v x) := by
    simp only [term, Finset.sum_sub_distrib, ← Finset.sum_mul, pythag x hx, Finset.sum_const,
      nsmul_eq_mul, size] <;> ring
  rw [← Finset.sum_congr rfl perPoint, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have perp : ⟪v,B i⟫_ℝ = 0 := by
    rw [← first]
    exact B.orthonormal.inner_eq_zero (Finset.ne_of_mem_erase hi).symm
  exact design_plane_pearson ne design v (B i) hv (B.orthonormal.norm_eq_one i) perp T deg

/-- A stiff design induces a positive rational quadrature rule satisfying the sphere Pearson identity. -/
theorem stiff_pearson_rule {d m : ℕ} (hd : 2 ≤ d) {pts : Finset (Ambient d)}
    (stiff : OMA.S_arxiv_2504_17184.IsStiff d m pts) :
    ∃ (v : Ambient d) (S : Finset ℝ) (w : ℝ → ℚ), ‖v‖ = 1 ∧ S = pts.image (projection v) ∧
      S.card = m ∧ (∀ z ∈ S, 0 < w z) ∧ (∑ z ∈ S, (w z : ℝ)) = 1 ∧
      DiscretePearson S (fun z => (w z : ℝ)) ((d:ℝ)-1) ∧
      ∀ q : ℝ[X], q.natDegree ≤ 2*m-1 →
        ∑ z ∈ S, (w z:ℝ)*q.eval z = sphereAverage v q := by
  classical
  obtain ⟨v,S,_,hv,hs,hc,_,_⟩ := projected_gauss_rule hd stiff
  let w (s : ℝ) : ℚ := ((pts.filter (fun x => projection v x = s)).card : ℚ) / pts.card
  have ne := stiff.1
  have hcpos : 0 < S.card := by rw [hs]; exact (ne.image (projection v)).card_pos
  have denom : (pts.card:ℝ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
  have grouped (f : ℝ → ℝ) : ∑ z ∈ S, (w z : ℝ)*f z =
      (∑ x ∈ pts, f (projection v x)) / pts.card := by
    have fiber := Finset.sum_fiberwise_of_maps_to' (s := pts) (t := S) (g := projection v)
      (fun x hx => by rw [hs]; exact Finset.mem_image_of_mem _ hx) f
    simp only [Finset.sum_const, nsmul_eq_mul] at fiber
    rw [← fiber, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    simp [w,div_mul_eq_mul_div]
  refine ⟨v,S,w,hv,hs,hc,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp (hs ▸ hz)
    have has : (pts.filter (fun y => projection v y = z)).Nonempty :=
      ⟨x,Finset.mem_filter.mpr ⟨hx,hxz⟩⟩
    exact div_pos (by exact_mod_cast has.card_pos) (by exact_mod_cast ne.card_pos)
  · simpa [nsmul_eq_mul,denom] using grouped (fun _ => (1:ℝ))
  · intro T hT
    rw [grouped (fun z => (1-z^2)*T.derivative.eval z-((d:ℝ)-1)*z*T.eval z)]
    rw [design_sphere_pearson (by omega) ne stiff.2.1 stiff.2.2.1 v hv T (by omega), zero_div]
  · intro q hq
    rw [grouped (fun z => q.eval z)]
    simpa only [liftProjection_eval, sphereAverage] using
      stiff.2.2.1 (liftProjection v q) ((liftProjection_degree v q).trans hq)

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

def jacobiDefect {K : Type*} [Field K] (b eig : K) (P : K[X]) :=
  P.derivative.derivative - X*(X*P.derivative.derivative) -
    C b*(X*P.derivative) + C eig*P

theorem coeff_jacobiDefect {K : Type*} [Field K] (b eig : K) (P : K[X]) (k : ℕ) :
    (jacobiDefect b eig P).coeff k =
      ((k:K)+1)*((k:K)+2)*P.coeff (k+2) + (eig-(k:K)*((k:K)+b-1))*P.coeff k := by
  cases k with
  | zero => simp [jacobiDefect, coeff_derivative]; ring
  | succ k =>
    cases k with
    | zero => simp [jacobiDefect, coeff_derivative, coeff_X_mul]; ring
    | succ k =>
      simp only [jacobiDefect, coeff_add, coeff_sub, coeff_C_mul, Nat.succ_eq_add_one,
        coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
      ring

/-- The integration-by-parts identity at the nodes gives the global polynomial equation. -/
theorem nodal_jacobi_equation {S : Finset ℝ} {w : ℝ → ℝ} {b : ℝ} (ne : S.Nonempty)
    (pearson : DiscretePearson S w b) (pos : ∀ x ∈ S, w x ≠ 0) :
    let P := nodalPolynomial S
    let m : ℝ := S.card
    (1-X^2)*P.derivative.derivative = C b*X*P.derivative-C (m*(m+b-1))*P := by
  let P := nodalPolynomial S
  let m : ℝ := S.card
  let eig := m*(m+b-1)
  have degree : P.natDegree = S.card := by simp [P,nodalPolynomial]
  have zero : jacobiDefect b eig P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
    · intro x hx
      have atNode := pearson_at_node pearson hx (pos x hx)
      have root : P.eval x = 0 := by
        simp only [P,nodalPolynomial,eval_prod]
        exact Finset.prod_eq_zero hx (by simp)
      change (1-x^2)*P.derivative.derivative.eval x = b*x*P.derivative.eval x at atNode
      simp [jacobiDefect,root]
      linear_combination atNode
    · have bound : (jacobiDefect b eig P).natDegree ≤ S.card-1 := by
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk
        have ge : S.card ≤ k := by have := ne.card_pos; omega
        rw [coeff_jacobiDefect,coeff_eq_zero_of_natDegree_lt (p := P) (by omega : P.natDegree < k+2)]
        rcases ge.eq_or_lt with eq | lt
        · subst k; simp [eig,m]
        · simp [coeff_eq_zero_of_natDegree_lt (degree.trans_lt lt)]
      have := ne.card_pos
      omega
  change (1-X^2)*P.derivative.derivative = C b*X*P.derivative-C eig*P
  unfold jacobiDefect at zero
  linear_combination zero

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- A rational polynomial which takes the same value on all conjugates
of a real algebraic number takes a rational value there. -/
theorem rational_value_on_conjugates {x b : ℝ} (hx : IsIntegral ℚ x) (T : ℚ[X])
    (hs : ((minpoly ℚ x).map (algebraMap ℚ ℝ)).Splits)
    (value : ∀ y : ℝ, aeval y (minpoly ℚ x) = 0 → aeval y T = b) :
    ∃ u : ℚ, (u : ℝ) = b := by
  let M := minpoly ℚ x
  let ι := algebraMap ℚ ℝ
  let rem := T %ₘ M
  have mon : M.Monic := minpoly.monic hx
  have deg : 0 < M.natDegree := minpoly.natDegree_pos hx
  have remdeg : rem.natDegree < M.natDegree :=
    natDegree_modByMonic_lt _ mon (by intro h; simp [h] at deg)
  let Q := rem.map ι - C b
  have small : Q.natDegree < (M.map ι).natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    apply (natDegree_sub_le _ _).trans_lt
    rw [natDegree_C, max_zero, natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    exact remdeg
  have eq : Q = 0 := by
    by_contra h
    have dvd : M.map ι ∣ Q := by
      apply hs.dvd_of_roots_le_roots (mon.map ι).ne_zero
      have sep : M.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hx)
      apply (Multiset.le_iff_subset (nodup_roots sep.map)).mpr
      intro y hy
      have z : M.eval₂ ι y = 0 := by
        simpa only [IsRoot,eval_map] using (mem_roots (mon.map ι).ne_zero).mp hy
      apply (mem_roots h).mpr
      change (rem.map ι - C b).eval y = 0
      rw [eval_sub, eval_C, eval_map]
      exact sub_eq_zero.mpr ((eval₂_modByMonic_eq_self_of_root z).trans (value y z))
    exact (not_le_of_gt small) (natDegree_le_of_dvd dvd h)
  refine ⟨rem.coeff 0, ?_⟩
  have E : rem.map ι = C b := sub_eq_zero.mp eq
  change ι (rem.coeff 0) = b
  simpa only [coeff_map, coeff_C_zero] using congrArg (fun f : ℝ[X] => f.coeff 0) E

/-- Rational quadrature weights separating the absolute values of real roots
force the square of each root to be rational. The rational polynomial W can
represent the reciprocal weights as in Bannai, Kurihara and Nozaki. -/
theorem rational_node_square {F W : ℚ[X]} (fn : F ≠ 0)
    (fs : (F.map (algebraMap ℚ ℝ)).Splits)
    (weights : ∀ x : ℝ, aeval x F = 0 → ∃ u : ℚ, aeval x W = (u : ℝ))
    (separate : ∀ x y : ℝ, aeval x F = 0 → aeval y F = 0 →
      aeval x W = aeval y W → x^2 = y^2) {x : ℝ} (fx : aeval x F = 0) :
    ∃ u : ℚ, (u : ℝ) = x^2 := by
  let ι := algebraMap ℚ ℝ
  have hx : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨F,fn,fx⟩).isIntegral
  have fd := minpoly.dvd ℚ x fx
  have ds := fs.of_dvd ((Polynomial.map_ne_zero_iff ι.injective).mpr fn) (Polynomial.map_dvd ι fd)
  obtain ⟨w,hw⟩ := weights x fx
  have wd : minpoly ℚ x ∣ W-C w := minpoly.dvd ℚ x (by simp [hw])
  apply rational_value_on_conjugates hx (X^2) ds
  intro y hy
  have hyf : aeval y F = 0 := by
    obtain ⟨g,hg⟩ := fd
    simp [hg, hy]
  have hyw : aeval y W = (w : ℝ) := by
    obtain ⟨g,hg⟩ := wd
    have h := congrArg (aeval y) hg
    simpa [hy, sub_eq_zero] using h
  simpa using separate y x hyf fx (hyw.trans hw.symm)

end StiffArithmetic
end

noncomputable section
open Polynomial Set
namespace StiffArithmetic

/-- A Sonin energy for the symmetric Jacobi differential equation. -/
def jacobiEnergy {K : Type*} [CommRing K] (eig : K) (P : K[X]) :=
  C eig * P^2 + (1-X^2)*P.derivative^2

theorem jacobiEnergy_derivative {K : Type*} [CommRing K] {b eig : K} {P : K[X]}
    (ode : (1-X^2)*P.derivative.derivative = C b*X*P.derivative-C eig*P) :
    (jacobiEnergy eig P).derivative = C (2*(b-1))*X*P.derivative^2 := by
  simp [jacobiEnergy, derivative_mul, derivative_pow, map_sub, map_mul]
  simp only [show C (2 : K) = (2 : K[X]) from map_ofNat C 2]
  linear_combination 2*P.derivative*ode

/-- A nonconstant real polynomial with nonnegative derivative on a ray
is strictly increasing there: any interval of constancy forces a polynomial identity. -/
theorem strictMono_nonnegative_ray {W : ℝ[X]} (nonconst : W.derivative ≠ 0)
    (pos : ∀ x : ℝ, 0 ≤ x → 0 ≤ W.derivative.eval x) :
    StrictMonoOn (fun x => W.eval x) (Ici 0) := by
  have mono : MonotoneOn (fun x => W.eval x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) W.continuous.continuousOn W.differentiable.differentiableOn
    intro x hx
    rw [W.deriv]
    exact pos x (interior_subset hx)
  intro x hx y hy lt
  apply lt_of_le_of_ne (mono hx hy lt.le)
  intro eq
  have every : ∀ z ∈ Icc x y, (W-C (W.eval x)).IsRoot z := by
    intro z hz
    have hz0 : z ∈ Ici (0:ℝ) := le_trans hx hz.1
    have h1 := mono hx hz0 hz.1
    have h2 := mono hz0 hy hz.2
    change (W-C (W.eval x)).eval z = 0
    simp only [eval_sub,eval_C,sub_eq_zero]
    exact le_antisymm (h2.trans_eq eq.symm) h1
  have hzero := eq_zero_of_infinite_isRoot _ ((Icc_infinite lt).mono every)
  exact nonconst (by rw [sub_eq_zero.mp hzero, derivative_C])

theorem jacobiEnergy_separates {P : ℝ[X]} {b eig : ℝ} (hb : 1 < b)
    (dp : P.derivative ≠ 0)
    (ode : (1-X^2)*P.derivative.derivative = C b*X*P.derivative-C eig*P)
    (evenE : ∀ z : ℝ, (jacobiEnergy eig P).eval (-z) = (jacobiEnergy eig P).eval z)
    {x y : ℝ} (eq : (jacobiEnergy eig P).eval x = (jacobiEnergy eig P).eval y) :
    x^2 = y^2 := by
  let E := jacobiEnergy eig P
  have k : 0 < 2*(b-1) := by linarith
  have deriv : E.derivative = C (2*(b-1))*X*P.derivative^2 := jacobiEnergy_derivative ode
  have mono : StrictMonoOn (fun x => E.eval x) (Ici 0) := by
    apply strictMono_nonnegative_ray
    · rw [deriv]
      exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr k.ne') X_ne_zero) (pow_ne_zero _ dp)
    · intro x hx
      rw [deriv]
      simp only [eval_mul,eval_C,eval_X,eval_pow]
      exact mul_nonneg (mul_nonneg k.le hx) (sq_nonneg _)
  have ev (z : ℝ) : E.eval |z| = E.eval z := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg hz]; exact evenE z
  have h : |x| = |y| := mono.injOn (abs_nonneg x) (abs_nonneg y)
    ((ev x).trans (eq.trans (ev y).symm))
  calc x^2 = |x|^2 := (sq_abs x).symm
       _ = |y|^2 := congrArg (fun z : ℝ => z^2) h
       _ = y^2 := sq_abs y

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

def jacobiLowerRatio (m k : ℕ) (b : ℚ) : ℚ :=
  -((k:ℚ)+1)*((k:ℚ)+2) / (((m:ℚ)-k)*((m:ℚ)+k+b-1))

theorem jacobi_lower_coeff {P : ℝ[X]} {m : ℕ} {b : ℚ} (hb : 1 ≤ b)
    (ode : jacobiDefect (b:ℝ) ((m:ℝ)*(m+(b:ℝ)-1)) P = 0) {k : ℕ} (lt : k < m) :
    P.coeff k = (jacobiLowerRatio m k b : ℝ) * P.coeff (k+2) := by
  have eqn := congrArg (fun p : ℝ[X] => p.coeff k) ode
  simp only [coeff_jacobiDefect,coeff_zero] at eqn
  have hkm : (0:ℝ) < (m:ℝ)-k := sub_pos.mpr (by exact_mod_cast lt)
  have hb' : (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
  have hm : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have pos : 0 < (m:ℝ)+k+(b:ℝ)-1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold jacobiLowerRatio
  push_cast
  field_simp [hkm.ne',pos.ne']
  linear_combination eqn

/-- A monic Jacobi solution has rational coefficients and its parity is its degree's parity. -/
theorem jacobi_rational_and_parity {P : ℝ[X]} {m : ℕ} {b : ℚ}
    (hb : 1 ≤ b) (mon : P.Monic) (deg : P.natDegree=m)
    (ode : jacobiDefect (b:ℝ) ((m:ℝ)*(m+(b:ℝ)-1)) P = 0) :
    (∃ F : ℚ[X], F.map (algebraMap ℚ ℝ) = P) ∧
    (∀ k : ℕ, k%2 ≠ m%2 → P.coeff k=0) ∧
    (∀ x : ℝ, P.eval (-x) = (-1:ℝ)^m*P.eval x) := by
  let prop (k : ℕ) := (∃ q : ℚ, (q:ℝ)=P.coeff k) ∧
    ((-1:ℝ)^k * P.coeff k = (-1:ℝ)^m * P.coeff k)
  have all (j : ℕ) : ∀ k : ℕ, m-k=j → prop k := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro k delta
      rcases lt_trichotomy k m with lt | eq | gt
      · obtain ⟨⟨q,hq⟩,par⟩ := ih (m-(k+2)) (by omega) (k+2) rfl
        rw [pow_add] at par
        norm_num at par
        have ck := jacobi_lower_coeff hb ode lt
        dsimp [prop]
        rw [ck, ← hq]
        constructor
        · exact ⟨jacobiLowerRatio m k b*q, Rat.cast_mul _ _⟩
        · rw [← hq] at par
          rcases par with h | h <;> simp [h]
      · subst k
        exact ⟨⟨1, by rw [← deg]; simpa using mon.coeff_natDegree.symm⟩,rfl⟩
      · have z := coeff_eq_zero_of_natDegree_lt (deg.trans_lt gt)
        simp [prop,z]
  have every (k : ℕ) := all (m-k) k rfl
  constructor
  · apply (mem_lifts P).mp
    exact (lifts_iff_coeff_lifts P).mpr fun k => (every k).1
  constructor
  · intro k diff
    have par := (every k).2
    rw [neg_one_pow_eq_pow_mod_two k,neg_one_pow_eq_pow_mod_two m] at par
    have km : k%2=0 ∨ k%2=1 := by omega
    have mm : m%2=0 ∨ m%2=1 := by omega
    rcases km with h | h <;> rcases mm with g | g <;>
      rw [h,g] at par diff <;> norm_num at par diff <;> linarith
  · intro x
    simp only [eval_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [show -x = (-1:ℝ)*x by ring,mul_pow]
    linear_combination x^k * (every k).2

theorem jacobi_energy_even {P : ℝ[X]} {m : ℕ}
    (par : ∀ x : ℝ, P.eval (-x) = (-1:ℝ)^m*P.eval x) (eig x : ℝ) :
    (jacobiEnergy eig P).eval (-x) = (jacobiEnergy eig P).eval x := by
  have eqf : (fun z : ℝ => P.eval (-z)) = (fun z : ℝ => (-1:ℝ)^m*P.eval z) := funext par
  have dh := (P.hasDerivAt (-x)).comp x (hasDerivAt_id x).neg
  change HasDerivAt (fun z : ℝ => P.eval (-z)) _ x at dh
  rw [eqf] at dh
  have ds := dh.unique ((P.hasDerivAt x).const_mul ((-1:ℝ)^m))
  have dp : P.derivative.eval (-x) = -((-1:ℝ)^m * P.derivative.eval x) := by
    linarith
  have sq : ((-1:ℝ)^m)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  simp only [jacobiEnergy,eval_add,eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X,par x,dp,
    neg_sq,mul_pow,sq,one_mul]

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

def discreteMoment (S : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) := ∑ x ∈ S, w x * x^k

theorem pearson_moment_recurrence {S : Finset ℝ} {w : ℝ → ℝ} {b : ℝ}
    (pearson : DiscretePearson S w b) {k : ℕ} (hk : k ≤ 2*S.card-2) :
    ((k:ℝ)+b)*discreteMoment S w (k+1) = (k:ℝ)*discreteMoment S w (k-1) := by
  have eq := pearson ((X:ℝ[X])^k) (by simpa using hk)
  have val (x : ℝ) : w x * ((1-x^2)*(((X:ℝ[X])^k).derivative.eval x)-b*x*((X:ℝ[X])^k).eval x) =
      (k:ℝ)*(w x*x^(k-1))-((k:ℝ)+b)*(w x*x^(k+1)) := by
    cases k with
    | zero => simp; ring
    | succ k =>
      rw [derivative_X_pow_succ]
      simp only [eval_mul,eval_C,eval_pow,eval_X,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring
  simp_rw [val] at eq
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at eq
  exact (sub_eq_zero.mp eq).symm

theorem rational_pearson_moments {S : Finset ℝ} {w : ℝ → ℝ} {b : ℚ}
    (hb : 0 < b) (pearson : DiscretePearson S w (b:ℝ)) (mass : discreteMoment S w 0 = 1)
    (k : ℕ) (hk : k ≤ 2*S.card-1) : ∃ u : ℚ, discreteMoment S w k = (u:ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact ⟨1, by simpa using mass⟩
    | succ k =>
      obtain ⟨q,hq⟩ := ih (k-1) (by omega) (by omega)
      have recurrence := pearson_moment_recurrence pearson (k := k) (by omega)
      have pos : (0:ℝ) < (k:ℝ)+(b:ℝ) := by
        have h : (0:ℝ)<(b:ℝ) := by exact_mod_cast hb
        positivity
      refine ⟨(k:ℚ)*q/((k:ℚ)+b), ?_⟩
      push_cast
      apply (eq_div_iff pos.ne').mpr
      simpa [mul_comm,hq] using recurrence

theorem rational_weighted_eval {S : Finset ℝ} {w : ℝ → ℝ} {P : ℚ[X]}
    (moments : ∀ k ≤ P.natDegree, ∃ u : ℚ, discreteMoment S w k = (u:ℝ)) :
    ∃ q : ℚ, (∑ x ∈ S, w x * aeval x P) = (q:ℝ) := by
  classical
  choose m hm using moments
  refine ⟨∑ i ∈ (Finset.range (P.natDegree+1)).attach,
    P.coeff i.1 * m i.1 (by have := Finset.mem_range.mp i.2; omega), ?_⟩
  simp_rw [aeval_eq_sum_range,Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i hi
  have h := hm i.1 (by have := Finset.mem_range.mp i.2; omega)
  rw [← h]
  dsimp [discreteMoment]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  change w x * ((P.coeff i.1 : ℝ) * x ^ i.1) = (P.coeff i.1 : ℝ) * (w x * x ^ i.1)
  ring

/-- The common value of weight times polynomial energy is rational.
Reduce modulo the rational nodal polynomial to stay within quadrature exactness. -/
theorem rational_christoffel_scale {S : Finset ℝ} (ne : S.Nonempty) {w : ℝ → ℝ} {b : ℚ}
    (hb : 0 < b) (pearson : DiscretePearson S w (b:ℝ)) (mass : discreteMoment S w 0 = 1)
    {F E : ℚ[X]} (fm : F.Monic) (fd : F.natDegree = S.card)
    (nodes : ∀ x ∈ S, aeval x F = 0) {K : ℝ}
    (scale : ∀ x ∈ S, w x * aeval x E = K) : ∃ u : ℚ, K = (u:ℝ) := by
  let R := E %ₘ F
  have pos := ne.card_pos
  have hR : R.natDegree < S.card := by
    rw [← fd]
    exact natDegree_modByMonic_lt _ fm (by intro eq; simp [eq] at fd; omega)
  obtain ⟨q,hq⟩ := rational_weighted_eval (P := R) (fun k hk =>
    rational_pearson_moments hb pearson mass k (by omega))
  have each (x : ℝ) (hx : x ∈ S) : w x * aeval x R = K := by
    rw [show aeval x R = aeval x E from aeval_modByMonic_eq_self_of_root (nodes x hx)]
    exact scale x hx
  simp_rw [Finset.sum_congr rfl each,Finset.sum_const,nsmul_eq_mul] at hq
  refine ⟨q/S.card, ?_⟩
  push_cast
  apply (eq_div_iff (by exact_mod_cast pos.ne' : (S.card:ℝ)≠0)).mpr
  simpa [mul_comm] using hq

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

theorem nodal_eval_zero_iff {S : Finset ℝ} {x : ℝ} :
    (nodalPolynomial S).eval x = 0 ↔ x ∈ S := by
  classical
  simp [nodalPolynomial,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

/-- In the spherical Pearson rule, rational weights force every squared node to be rational. -/
theorem pearson_rational_squares {S : Finset ℝ} (ne : S.Nonempty) {w : ℝ → ℚ} {b : ℚ}
    (hb : 1 < b) (pos : ∀ x ∈ S, 0 < w x)
    (pearson : DiscretePearson S (fun x => (w x:ℝ)) (b:ℝ))
    (mass : discreteMoment S (fun x => (w x:ℝ)) 0 = 1) :
    ∀ x ∈ S, ∃ q : ℚ, (q:ℝ)=x^2 := by
  classical
  let P := nodalPolynomial S
  let eigRat : ℚ := (S.card:ℚ)*(S.card+b-1)
  let eigReal : ℝ := (S.card:ℝ)*(S.card+(b:ℝ)-1)
  have castEig : (eigRat:ℝ) = eigReal := by simp [eigRat,eigReal]
  have positive (x : ℝ) (hx : x ∈ S) : (w x:ℝ) ≠ 0 := by exact_mod_cast (pos x hx).ne'
  have ode := nodal_jacobi_equation ne pearson positive
  change (1-X^2)*P.derivative.derivative = C (b:ℝ)*X*P.derivative-C eigReal*P at ode
  have defect : jacobiDefect (b:ℝ) eigReal P = 0 := by
    unfold jacobiDefect
    linear_combination ode
  have mon : P.Monic := monic_prod_X_sub_C _ _
  have deg : P.natDegree = S.card := by simp [P,nodalPolynomial]
  obtain ⟨⟨F,mapF⟩,_,par⟩ := jacobi_rational_and_parity hb.le mon deg defect
  let E := jacobiEnergy eigRat F
  have emap : E.map (algebraMap ℚ ℝ) = jacobiEnergy eigReal P := by
    simp [E,jacobiEnergy,← derivative_map,mapF,castEig]
  have fe (x : ℝ) : aeval x F = P.eval x := by rw [← eval_map_algebraMap,mapF]
  have ee (x : ℝ) : aeval x E = (jacobiEnergy eigReal P).eval x := by rw [← eval_map_algebraMap,emap]
  have px (x : ℝ) : aeval x F = 0 ↔ x ∈ S := by rw [fe]; exact nodal_eval_zero_iff
  obtain ⟨s,hs⟩ := ne
  let K := (w s:ℝ)*aeval s E
  have scale (x : ℝ) (hx : x ∈ S) : (w x:ℝ)*aeval x E = K := by
    have ratio := pearson_weight_ratio pearson hx hs
    have zx : P.eval x = 0 := nodal_eval_zero_iff.mpr hx
    have zs : P.eval s = 0 := nodal_eval_zero_iff.mpr hs
    simp [K,ee,jacobiEnergy,zx,zs,mul_assoc] at ⊢
    simpa [P,mul_assoc] using ratio
  have fm : F.Monic := monic_map_iff.mp (mapF.symm ▸ mon)
  have fd : F.natDegree = S.card := by simpa [← mapF] using deg
  obtain ⟨q,hq⟩ := rational_christoffel_scale (S := S) ⟨s,hs⟩
    (lt_trans zero_lt_one hb) pearson mass fm fd (fun x hx => (px x).mpr hx) scale
  have weights (x : ℝ) (h : aeval x F=0) : ∃ u : ℚ, aeval x E=(u:ℝ) := by
    have hx := (px x).mp h
    refine ⟨q/w x,?_⟩
    rw [Rat.cast_div,eq_div_iff (positive x hx),mul_comm,scale x hx,hq]
  have splits : (F.map (algebraMap ℚ ℝ)).Splits := by
    rw [mapF]
    exact Splits.prod (fun x _ => Splits.X_sub_C x)
  have dp : P.derivative ≠ 0 := derivative_ne_zero.mpr (by rw [deg]; exact (Finset.card_pos.mpr ⟨s,hs⟩).ne')
  intro x hx
  apply rational_node_square fm.ne_zero splits weights _ ((px x).mpr hx)
  intro y z _ _ equal
  rw [ee,ee] at equal
  apply jacobiEnergy_separates (by exact_mod_cast hb : (1:ℝ)<(b:ℝ)) dp ode
    (jacobi_energy_even par eigReal) equal

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- A monic polynomial that splits over the fraction field of an integrally
closed domain splits after any reduction of its coefficients. -/
theorem monic_splits_after_reduction {R K S : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R] [CommRing S]
    (φ : R →+* S) {P : R[X]} (hm : P.Monic)
    (hs : (P.map (algebraMap R K)).Splits) : (P.map φ).Splits := by
  have down : P.Splits := by
    apply Splits.of_splits_map_of_injective (IsFractionRing.injective R K) hs
    intro a ha
    apply IsIntegrallyClosed.algebraMap_eq_of_integral
    refine ⟨P, hm, ?_⟩
    simpa only [IsRoot, aeval_def, ← eval_map] using (mem_roots (hm.map _).ne_zero).mp ha
  exact down.map φ

theorem monic_splits_mod_prime_of_rational_factors {p : ℕ} [Fact p.Prime]
    {P : ℤ_[p][X]} {Q : ℚ[X]} (hm : P.Monic) (hs : Q.Splits)
    (hQ : Q.map (algebraMap ℚ ℚ_[p]) = P.map (algebraMap ℤ_[p] ℚ_[p])) :
    (P.map PadicInt.toZMod).Splits := by
  apply monic_splits_after_reduction (K := ℚ_[p]) _ hm
  rw [← hQ]
  exact hs.map _

/-- Clearing denominators and then reducing can lower the degree, but every
surviving factor of a split polynomial is still linear or constant. -/
theorem splits_after_reduction {R K F : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field F] (φ : R →+* F) (P : R[X]) :
    (P.map (algebraMap R K)).Splits → (P.map φ).Splits := by
  classical
  have inj := IsFractionRing.injective R K
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ f hf =>
    intro _
    exact Splits.of_natDegree_le_one ((natDegree_map_le).trans (by
      simp [natDegree_eq_zero_of_isUnit hf]))
  | h₃ f g hf hg ih =>
    intro hs
    rw [Polynomial.map_mul] at hs ⊢
    have gf : g.map (algebraMap R K) ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hg.ne_zero
    have ff : f.map (algebraMap R K) ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
    obtain ⟨sg,sf⟩ := (splits_mul gf ff).mp hs
    apply Splits.mul _ (ih sf)
    apply Splits.of_natDegree_le_one
    apply natDegree_map_le.trans
    by_cases hg0 : g.natDegree = 0
    · omega
    have prim := hg.irreducible.isPrimitive hg0
    have irr : Irreducible (g.map (algebraMap R K)) :=
      prim.irreducible_iff_irreducible_map_fraction_map.mp hg.irreducible
    have degree := sg.natDegree_le_one_of_irreducible irr
    rwa [natDegree_map_eq_of_injective inj] at degree

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- When the reduced constant coefficient vanishes, a monic split polynomial
over the p-adic integers has an integral root in the open unit ball. -/
theorem exists_root_in_open_ball {p : ℕ} [Fact p.Prime] {P : ℤ_[p][X]} (hm : P.Monic)
    (hs : (P.map (algebraMap ℤ_[p] ℚ_[p])).Splits)
    (hzero : (P.map PadicInt.toZMod).eval 0 = 0) :
    ∃ t ∈ P.roots, ‖t‖ < 1 := by
  have si : P.Splits := by
    simpa using monic_splits_after_reduction (RingHom.id ℤ_[p]) hm hs
  have nz := (hm.map PadicInt.toZMod).ne_zero
  have hr := (mem_roots nz).mpr hzero
  rw [si.roots_map_of_ne_zero nz, Multiset.mem_map] at hr
  obtain ⟨t, ht, hz⟩ := hr
  refine ⟨t, ht, ?_⟩
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  exact hz

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- For the coefficient valuations on a local face, the constant term and
the degree-j term must have the same valuation at every root of norm below one. -/
theorem root_on_local_face {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {P : K[X]} {j : ℕ} (hj : 0 < j) (hd : j ≤ P.natDegree)
    {A : Γ} (hA : 0 < A) (low : ∀ i < j, v (P.coeff i) = A)
    (high : ∀ i, j ≤ i → i ≤ P.natDegree → v (P.coeff i) = 1)
    {t : K} (ht : P.eval t = 0) (hp : 0 < v t) (hl : v t < 1) :
    A = (v t)^j := by
  let f (i : ℕ) := P.coeff i * t^i
  have tot : ∑ i ∈ Finset.range (P.natDegree+1), f i = 0 := by
    change (∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * t^i) = 0
    rwa [← eval_eq_sum_range]
  have no_max (k : ℕ) (hk : k ≤ P.natDegree) (nz : 0 < v (f k))
      (dom : ∀ i ≤ P.natDegree, i ≠ k → v (f i) < v (f k)) : False := by
    have eq := v.map_sum_eq_of_lt (f := f) (s := Finset.range (P.natDegree+1))
      (j := k) (Finset.mem_range.mpr (by omega)) (by
        intro i hi
        have ha := Finset.mem_sdiff.mp hi
        exact dom i (by have := Finset.mem_range.mp ha.1; omega)
          (by simpa using ha.2))
    rw [tot, map_zero] at eq
    exact (ne_of_gt nz) eq.symm
  have zero' : v (f 0) = A := by simp [f, low 0 hj]
  have face : v (f j) = (v t)^j := by simp [f, high j le_rfl hd]
  have small (i : ℕ) (hi : i < j) (hi0 : 0 < i) : v (f i) < A := by
    have hpow : (v t)^i < 1 := by
      simpa using pow_lt_pow_right_of_lt_one₀ hp hl hi0
    simpa [f, low i hi] using mul_lt_mul_of_pos_left hpow hA
  have large (i : ℕ) (hi : j < i) (hD : i ≤ P.natDegree) : v (f i) < (v t)^j := by
    simpa [f, high i hi.le hD] using pow_lt_pow_right_of_lt_one₀ hp hl hi
  rcases lt_trichotomy A ((v t)^j) with lt | eq | gt
  · exfalso
    apply no_max j hd (face.symm ▸ pow_pos hp j)
    intro i hD hi
    rw [face]
    rcases lt_or_gt_of_ne hi with ltj | gtj
    · by_cases h0 : i=0
      · simpa [h0,zero'] using lt
      · exact (small i ltj (by omega)).trans lt
    · exact large i gtj hD
  · exact eq
  · exfalso
    apply no_max 0 (Nat.zero_le _) (zero'.symm ▸ hA)
    intro i hD hi
    rw [zero']
    rcases lt_trichotomy i j with ltj | rfl | gtj
    · exact small i ltj (by omega)
    · rwa [face]
    · exact (large i gtj hD).trans gt

end StiffArithmetic
end

noncomputable section
namespace StiffArithmetic
open Polynomial

/-- If a nonzero binomial of degree j<p splits over the prime field, its
nonzero roots form a coset of a subgroup of order j. -/
theorem split_binomial_degree_dvd {p j : ℕ} [Fact p.Prime] (hj : 0 < j) (hjlt : j < p)
    {a : ZMod p} (ha : a ≠ 0) (split : (X^j-C a).Splits) : j ∣ p-1 := by
  classical
  let f : (ZMod p)[X] := X^j-C a
  have nd : f.natDegree = j := by simp [f]
  have fn : f ≠ 0 := by intro h; simp [h] at nd; omega
  have sep : f.Separable :=
    separable_X_pow_sub_C' p j a (Nat.not_dvd_of_pos_of_lt hj hjlt) ha
  let S := f.roots.toFinset
  have hs : S.card=j := by
    dsimp [S]
    rw [Multiset.toFinset_card_of_nodup (nodup_roots sep), ← nd]
    exact splits_iff_card_roots.mp split
  have mem (x : ZMod p) : x ∈ S ↔ x^j=a := by
    simp only [S,Multiset.mem_toFinset,mem_roots fn,IsRoot,f,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have powt := (mem t).mp ht
  have nz (x : ZMod p) (hx : x ∈ S) : x ≠ 0 := by
    intro z
    have hh := (mem x).mp hx
    rw [z,zero_pow (by omega : j≠0)] at hh
    exact ha hh.symm
  let G := rootsOfUnity j (ZMod p)
  let bij : G ≃ ↥S := {
    toFun := fun u => ⟨((u.val : (ZMod p)ˣ) : ZMod p)*t, (mem _).mpr (by
      rw [mul_pow,(mem_rootsOfUnity' j u.val).mp u.property,one_mul,powt])⟩
    invFun := fun s => ⟨Units.mk0 (s.val/t) (div_ne_zero (nz _ s.property) (nz t ht)),
      (mem_rootsOfUnity' j _).mpr (by
        change (s.val/t)^j=1
        rw [div_pow,(mem _).mp s.property,powt,div_self ha])⟩
    left_inv := by
      intro u
      apply Subtype.ext
      apply Units.ext
      change ((u.val : ZMod p)*t)/t=_
      exact mul_div_cancel_right₀ _ (nz t ht)
    right_inv := by
      intro s
      apply Subtype.ext
      change s.val/t*t=s.val
      exact div_mul_cancel₀ _ (nz t ht) }
  have card : Nat.card G = j := by
    rw [Nat.card_congr bij,Nat.card_eq_fintype_card,Fintype.card_coe,hs]
  have div := G.card_subgroup_dvd_card
  rw [← card,← ZMod.card_units p,← Nat.card_eq_fintype_card]
  exact div

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- A rationally split polynomial whose reduction has only its constant
and degree-j terms forces j to divide the order of the residue field's units. -/
theorem divisor_of_binomial_reduction {R K : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {p j : ℕ} [Fact p.Prime] (φ : R →+* ZMod p) {P : R[X]}
    (hs : (P.map (algebraMap R K)).Splits) (hj : 0 < j) (hjp : j < p)
    {A B : ZMod p} (ha : A ≠ 0) (hb : B ≠ 0)
    (hred : P.map φ = C A * X^j + C B) : j ∣ p-1 := by
  have hs' := splits_after_reduction φ P hs
  have fac : C A * X^j + C B = C A * (X^j - C (-B / A)) := by
    rw [mul_sub, ← C_mul]
    have h : A * (-B / A) = -B := by field_simp
    rw [h, map_neg, sub_neg_eq_add]
  rw [hred, fac] at hs'
  apply split_binomial_degree_dvd hj hjp (div_ne_zero (neg_ne_zero.mpr hb) ha)
  exact (splits_mul_iff_right (C_ne_zero.mpr ha) (Splits.C _)).mp hs'

end StiffArithmetic
end

noncomputable section
open Polynomial
open scoped NNReal

namespace StiffArithmetic

private theorem face_reduction_zero_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]

/-- Suppose the coefficients below degree `j` have a common norm strictly between zero
and one, and the remaining coefficients through the leading term have norm one.
Splitting over the p-adic field forces `j` to divide `p - 1`. -/
theorem divisor_of_padic_local_face {p j : ℕ} [Fact p.Prime] {P : ℤ_[p][X]}
    (hm : P.Monic) (hs : (P.map (algebraMap ℤ_[p] ℚ_[p])).Splits)
    (hj : 0 < j) (hjp : j < p) (hd : j ≤ P.natDegree)
    {A : ℝ} (hA : 0 < A) (hA1 : A < 1)
    (low : ∀ i < j, ‖P.coeff i‖ = A)
    (high : ∀ i, j ≤ i → i ≤ P.natDegree → ‖P.coeff i‖ = 1) : j ∣ p - 1 := by
  classical
  have hz : (P.map PadicInt.toZMod).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, face_reduction_zero_iff, low 0 hj]
    exact hA1
  obtain ⟨t, ht, ht1⟩ := exists_root_in_open_ball hm hs hz
  have ev : P.eval t = 0 := (mem_roots hm.ne_zero).mp ht
  have tn : t ≠ 0 := by
    intro z
    rw [z, ← coeff_zero_eq_eval_zero] at ev
    have h := low 0 hj
    rw [ev, norm_zero] at h
    exact hA.ne' h.symm
  let ι := algebraMap ℤ_[p] ℚ_[p]
  let u : ℚ_[p] := ι t
  let F := P.map ι
  have fu (i : ℕ) : ‖F.coeff i‖ = ‖P.coeff i‖ := by
    simp [F, ι, PadicInt.algebraMap_apply]
  have fd : F.natDegree = P.natDegree := hm.natDegree_map ι
  have fe : F.eval u = 0 := by simp only [F, u, eval_map_apply, ev, map_zero]
  have hu : 0 < ‖u‖ := (norm_pos_iff.mpr tn : 0 < ‖t‖)
  have hu1 : ‖u‖ < 1 := ht1
  let v : Valuation ℚ_[p] ℝ≥0 := NormedField.valuation
  let a : ℝ≥0 := ⟨A, hA.le⟩
  have lo (i : ℕ) (hi : i < j) : v (F.coeff i) = a := by
    apply NNReal.eq
    exact (fu i).trans (low i hi)
  have hi (i : ℕ) (hij : j ≤ i) (hid : i ≤ F.natDegree) : v (F.coeff i) = 1 := by
    apply NNReal.eq
    exact (fu i).trans (high i hij (hid.trans_eq fd))
  have sj := root_on_local_face v hj (hd.trans_eq fd.symm) (A := a)
    (show 0 < a from hA) lo hi fe (show 0 < v u from hu) (show v u < 1 from hu1)
  have slope : A = ‖u‖ ^ j := congrArg NNReal.toReal sj
  let Q : ℚ_[p][X] := C (F.coeff 0)⁻¹ * F.comp (C u * X)
  have qs : Q.Splits := (Splits.C _).mul (hs.comp_of_natDegree_le_one
    ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have nq (i : ℕ) : ‖Q.coeff i‖ = ‖P.coeff i‖ * ‖u‖ ^ i / A := by
    simp only [Q, coeff_C_mul, comp_C_mul_X_coeff, norm_mul, norm_inv, norm_pow,
      fu, low 0 hj, div_eq_mul_inv]
    ring
  have q0 : ‖Q.coeff 0‖ = 1 := by rw [nq, low 0 hj, pow_zero, mul_one, div_self hA.ne']
  have qj : ‖Q.coeff j‖ = 1 := by
    rw [nq, high j le_rfl hd, one_mul, ← slope, div_self hA.ne']
  have qlt (i : ℕ) (nz : i ≠ 0) (nj : i ≠ j) : ‖Q.coeff i‖ < 1 := by
    rw [nq, div_lt_one hA]
    rcases lt_or_gt_of_ne nj with ltj | gtj
    · rw [low i ltj]
      have hp : ‖u‖ ^ i < 1 := by
        simpa using pow_lt_pow_right_of_lt_one₀ hu hu1 (Nat.pos_of_ne_zero nz)
      simpa using mul_lt_mul_of_pos_left hp hA
    · calc
        ‖P.coeff i‖ * ‖u‖ ^ i ≤ 1 * ‖u‖ ^ i :=
          mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (pow_nonneg hu.le _)
        _ < A := by rw [one_mul, slope]; exact pow_lt_pow_right_of_lt_one₀ hu hu1 gtj
  have liftQ : Q ∈ lifts ι := by
    apply (lifts_iff_coeff_lifts Q).mpr
    intro i
    have hle : ‖Q.coeff i‖ ≤ 1 := by
      by_cases iz : i = 0
      · simpa [iz] using q0.le
      by_cases ij : i = j
      · simpa [ij] using qj.le
      exact (qlt i iz ij).le
    exact ⟨⟨Q.coeff i, hle⟩, rfl⟩
  obtain ⟨R, hR⟩ := (mem_lifts Q).mp liftQ
  have nr (i : ℕ) : ‖R.coeff i‖ = ‖Q.coeff i‖ := by
    have h := congrArg (fun f : ℚ_[p][X] => f.coeff i) hR
    change (R.map ι).coeff i = Q.coeff i at h
    rw [coeff_map] at h
    change ‖ι (R.coeff i)‖ = _
    rw [h]
  have unit_res (i : ℕ) (h : ‖Q.coeff i‖ = 1) : PadicInt.toZMod (R.coeff i) ≠ 0 := by
    intro hz'
    have hl := (face_reduction_zero_iff _).mp hz'
    rw [nr, h] at hl
    exact lt_irrefl _ hl
  apply divisor_of_binomial_reduction (K := ℚ_[p]) PadicInt.toZMod (P := R)
    (show (R.map ι).Splits from hR.symm ▸ qs) hj hjp (unit_res j qj) (unit_res 0 q0)
  ext i
  rw [coeff_map, coeff_add, coeff_C_mul_X_pow, coeff_C]
  by_cases ij : i = j
  · subst i
    simp [hj.ne']
  by_cases iz : i = 0
  · subst i
    simp [ij]
  simp only [if_neg ij, if_neg iz, zero_add]
  exact (face_reduction_zero_iff _).mpr ((nr i).trans_lt (qlt i iz ij))

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- The coefficient of degree `n-r` in the reciprocal-square node polynomial. -/
def jacobiFaceCoeff (K : Type*) [Field K] (n e : ℕ) (H : ℤ) (r : ℕ) : K :=
  (-1 : K)^r * (n.choose r : K) *
    (∏ i ∈ Finset.range r, ((H + 2 * (i : ℤ) : ℤ) : K)) /
    (∏ i ∈ Finset.range r, ((2*e + 1 + 2*i : ℕ) : K))

/-- The monic polynomial `S_H` with the rising-factorial quotient written as two products. -/
def jacobiFacePoly (K : Type*) [Field K] (n e : ℕ) (H : ℤ) : K[X] :=
  ∑ i ∈ Finset.range (n+1), monomial i (jacobiFaceCoeff K n e H (n-i))

theorem coeff_jacobiFacePoly (K : Type*) [Field K] (n e i : ℕ) (H : ℤ) :
    (jacobiFacePoly K n e H).coeff i = if i ≤ n then jacobiFaceCoeff K n e H (n-i) else 0 := by
  classical
  simp [jacobiFacePoly, finsetSum_coeff, coeff_monomial]

theorem map_jacobiFacePoly {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (n e : ℕ) (H : ℤ) : (jacobiFacePoly K n e H).map f = jacobiFacePoly L n e H := by
  classical
  have f2 : f 2 = 2 := by simpa only [one_add_one_eq_two, map_one] using f.map_add 1 1
  simp [jacobiFacePoly, Polynomial.map_sum, map_monomial, jacobiFaceCoeff, f2]

theorem jacobiFace_monic_degree (K : Type*) [Field K] (n e : ℕ) (H : ℤ) :
    IsMonicOfDegree (jacobiFacePoly K n e H) n := by
  apply (isMonicOfDegree_iff _ _).mpr
  constructor
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [coeff_jacobiFacePoly, hi.not_ge]
  · simp [coeff_jacobiFacePoly, jacobiFaceCoeff]

private theorem jacobiFace_exception_unique {p n e k i : ℕ} {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hk : k < n) (hi : i < n) (hne : i ≠ k)
    (div : (p : ℤ) ∣ H + 2*(k : ℤ)) : ¬(p : ℤ) ∣ H + 2*(i : ℤ) := by
  intro di
  rcases lt_or_gt_of_ne hne with ilt | igt
  · have hd := dvd_sub div di
    have h := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hd
    omega
  · have hd := dvd_sub di div
    have h := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hd
    omega

/-- A product of `r` numerator factors has the norm of its unique nonunit factor
exactly when that factor has index below `r`. The denominator and binomial are units. -/
theorem jacobiFace_coeff_norm {p n e k r : ℕ} [Fact p.Prime] {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hk : k < n) (hr : r ≤ n)
    (div : (p : ℤ) ∣ H + 2*(k : ℤ)) :
    ‖jacobiFaceCoeff ℚ_[p] n e H r‖ =
      if k < r then ‖((H + 2*(k : ℤ) : ℤ) : ℚ_[p])‖ else 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hnp : n < p := by omega
  have chooseUnit : ‖(n.choose r : ℚ_[p])‖ = 1 := by
    apply Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr ?_)
    intro h
    have d : p ∣ n.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hr]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact hnp.not_ge (hp.dvd_factorial.mp d)
  have denom : (∏ i ∈ Finset.range r, ‖((2*e + 1 + 2*i : ℕ) : ℚ_[p])‖) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hir := Finset.mem_range.mp hi
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have num (i : ℕ) (hi : i ∈ Finset.range r) (hik : i ≠ k) :
      ‖((H + 2*(i : ℤ) : ℤ) : ℚ_[p])‖ = 1 := by
    apply le_antisymm (Padic.norm_int_le_one _)
    apply le_of_not_gt
    exact fun h => jacobiFace_exception_unique bound hk ((Finset.mem_range.mp hi).trans_le hr)
      hik div (Padic.norm_intCast_lt_one_iff.mp h)
  simp only [jacobiFaceCoeff, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    chooseUnit, one_mul, norm_prod, denom, div_one]
  split_ifs with h
  · exact Finset.prod_eq_single_of_mem k (Finset.mem_range.mpr h) num
  · exact Finset.prod_eq_one fun i hi => num i hi (by have := Finset.mem_range.mp hi; omega)

/-- A rational splitting of `S_H` forces `j ∣ p-1` whenever its progression contains
a nonzero multiple of `p` at index `n-j`. The integer `H` may be negative. -/
theorem jacobiFace_degree_dvd {p n e j : ℕ} [Fact p.Prime] {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hj : 0 < j) (hjn : j ≤ n)
    (div : (p : ℤ) ∣ H + 2*((n-j : ℕ) : ℤ)) (nz : H + 2*((n-j : ℕ) : ℤ) ≠ 0)
    (split : (jacobiFacePoly ℚ n e H).Splits) : j ∣ p-1 := by
  classical
  let F := jacobiFacePoly ℚ_[p] n e H
  let ι := algebraMap ℤ_[p] ℚ_[p]
  let A := ‖((H + 2*((n-j : ℕ) : ℤ) : ℤ) : ℚ_[p])‖
  have a0 : 0 < A := norm_pos_iff.mpr (by exact_mod_cast nz)
  have a1 : A < 1 := Padic.norm_intCast_lt_one_iff.mpr div
  have normF (i : ℕ) (hi : i ≤ n) : ‖F.coeff i‖ = if i < j then A else 1 := by
    rw [show F = _ from rfl, coeff_jacobiFacePoly, if_pos hi,
      jacobiFace_coeff_norm (k := n-j) bound (by omega) (by omega) div]
    have he : n-j < n-i ↔ i < j := by omega
    simp only [he, A]
  have liftF : F ∈ lifts ι := by
    apply (lifts_iff_coeff_lifts F).mpr
    intro i
    have hle : ‖F.coeff i‖ ≤ 1 := by
      by_cases hi : i ≤ n
      · rw [normF i hi]
        split_ifs <;> first | exact a1.le | rfl
      · simp [F, coeff_jacobiFacePoly, hi]
    exact ⟨⟨F.coeff i, hle⟩, rfl⟩
  obtain ⟨R, hR⟩ := (mem_lifts F).mp liftF
  have inj := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have fm : IsMonicOfDegree F n := jacobiFace_monic_degree _ _ _ _
  have rm : R.Monic := (inj.monic_map_iff).mpr (hR.symm ▸ fm.monic)
  have rd : R.natDegree = n := (rm.natDegree_map ι).symm.trans ((congrArg natDegree hR).trans fm.natDegree_eq)
  have rs : (R.map ι).Splits := by
    rw [hR, show F = _ from (map_jacobiFacePoly (algebraMap ℚ ℚ_[p]) n e H).symm]
    exact split.map _
  have normR (i : ℕ) : ‖R.coeff i‖ = ‖F.coeff i‖ := by
    change ‖ι (R.coeff i)‖ = _
    rw [← coeff_map, hR]
  apply divisor_of_padic_local_face rm rs hj (by omega) (by omega) a0 a1
  · intro i hi
    rw [normR, normF i (by omega), if_pos hi]
  · intro i hi hd
    rw [normR, normF i (by omega), if_neg (by omega)]

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

theorem jacobi_face_successor (n e r : ℕ) (H : ℤ) (hr : r ≤ n) :
    ((r:ℝ)+1)*(2*e+1+2*r)*jacobiFaceCoeff ℝ n e H (r+1) =
      -((n:ℝ)-r)*((H:ℝ)+2*r)*jacobiFaceCoeff ℝ n e H r := by
  have bin : (n.choose (r+1):ℝ)*((r:ℝ)+1)=(n.choose r:ℝ)*((n:ℝ)-r) := by
    have cn := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq n r)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hr] using cn
  let D : ℝ := ∏ i ∈ Finset.range r, ((2*e+1+2*i : ℕ):ℝ)
  let A : ℝ := ∏ i ∈ Finset.range r, ((H+2*(i:ℤ):ℤ):ℝ)
  let s : ℝ := (-1:ℝ)^r
  have d0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
  have f0 : (2*(e:ℝ)+1+2*r) ≠ 0 := by positivity
  simp only [jacobiFaceCoeff,Finset.prod_range_succ,pow_succ]
  change _ * (s * -1 * _ * (A * _) / (D * _)) = _ * (s * _ * A / D)
  push_cast
  calc
    _ = -(s*A*((H:ℝ)+2*r)/D)*((n.choose (r+1):ℝ)*((r:ℝ)+1)) := by
      field_simp [d0,f0] <;> ring
    _ = _ := by rw [bin]; ring

/-- The coefficients of the real nodal equation, read in parity order, give
the explicit rising-factorial formula used by the prime obstruction. -/
theorem jacobi_nodal_coefficients {P : ℝ[X]} (d n e : ℕ) (he : e ≤ 1)
    (ode : jacobiDefect ((d:ℝ)-1)
      ((2*(n:ℝ)+e)*(2*n+e+d-2)) P = 0) :
    ∀ r ≤ n, P.coeff (2*r+e) =
      P.coeff e * jacobiFaceCoeff ℝ n e ((d:ℤ)+2*n-2+2*e) r := by
  intro r
  induction r with
  | zero => simp [jacobiFaceCoeff]
  | succ r ih =>
    intro hr
    have hrn : r ≤ n := by omega
    have eqn := congrArg (fun p : ℝ[X] => p.coeff (2*r+e)) ode
    simp only [coeff_jacobiDefect,coeff_zero] at eqn
    rw [ih hrn] at eqn
    let H : ℤ := (d:ℤ)+2*n-2+2*e
    have step := jacobi_face_successor n e r H hrn
    dsimp [H] at step
    push_cast at eqn step
    have ij : 2*(r+1)+e = 2*r+e+2 := by omega
    rw [ij]
    have fpos : 2*((r:ℝ)+1)*(2*e+1+2*r) ≠ 0 := by positivity
    apply mul_left_cancel₀ fpos
    interval_cases e
    · push_cast at *
      linear_combination eqn - 2 * P.coeff 0 * step
    · push_cast at *
      linear_combination eqn - 2 * P.coeff 1 * step

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

theorem parity_polynomial_expansion {P : ℝ[X]} {n e : ℕ} (he : e ≤ 1)
    (deg : P.natDegree=2*n+e) (wrong : ∀ k, k%2 ≠ e → P.coeff k=0) :
    P = ∑ r ∈ Finset.range (n+1), monomial (2*r+e) (P.coeff (2*r+e)) := by
  classical
  ext k
  rw [finsetSum_coeff]
  by_cases good : k%2=e ∧ k ≤ 2*n+e
  · rw [Finset.sum_eq_single (k/2)]
    · rw [show 2*(k/2)+e=k by omega,coeff_monomial]; simp
    · intro r _ diff
      simp [coeff_monomial,show 2*r+e ≠ k by omega]
    · intro no
      have : k/2 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
      contradiction
  · have z : P.coeff k=0 := by
      by_cases h : k%2=e
      · apply coeff_eq_zero_of_natDegree_lt
        omega
      · exact wrong k h
    rw [z]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    have := Finset.mem_range.mp hr
    simp [coeff_monomial,show 2*r+e ≠ k by omega]

theorem reciprocal_root_descent {P : ℝ[X]} {n e : ℕ} {H : ℤ}
    (p0 : P ≠ 0) (spl : P.Splits)
    (sqrat : ∀ y : ℝ, P.eval y=0 → ∃ q : ℚ, (q:ℝ)=y^2)
    (expansion : P = ∑ r ∈ Finset.range (n+1),
      monomial (2*r+e) (P.coeff e * (jacobiFaceCoeff ℚ n e H r : ℝ))) :
    (jacobiFacePoly ℚ n e H).Splits := by
  let J := jacobiFacePoly ℚ n e H
  have transform (x : ℂ) (nz : x ≠ 0) :
      aeval x P = (P.coeff e : ℂ)* x^(2*n+e)*aeval ((x^2)⁻¹) J := by
    calc
      aeval x P = ∑ r ∈ Finset.range (n+1),
          (P.coeff e : ℂ)*(jacobiFaceCoeff ℚ n e H r : ℂ)*x^(2*r+e) := by
        conv_lhs => rw [expansion, map_sum]
        apply Finset.sum_congr rfl
        intro r _
        simp [aeval_monomial]
      _ = _ := by
        simp only [J,jacobiFacePoly,map_sum,aeval_monomial,eq_ratCast,Finset.mul_sum]
        rw [← Finset.sum_range_reflect (fun r => (P.coeff e : ℂ) *
          (jacobiFaceCoeff ℚ n e H r : ℂ)*x^(2*r+e))]
        apply Finset.sum_congr rfl
        intro i hi
        have hn : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        simp only [Nat.add_sub_cancel]
        have power : x^(2*n+e) = x^(2*(n-i)+e)*(x^2)^i := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        rw [power,inv_pow]
        field_simp [nz] <;> ring
  apply Splits.of_splits_map_of_injective (algebraMap ℚ ℂ).injective (IsAlgClosed.splits _)
  intro z hz
  by_cases z0 : z=0
  · exact ⟨0,by simp [z0]⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ (by decide : 0 < 2)
  have nz : x ≠ 0 := fun h => (inv_ne_zero z0) (by simpa [h] using hx.symm)
  have sz : (x^2)⁻¹ = z := by rw [hx,inv_inv]
  have jz : aeval z J = 0 := by
    rw [← eval_map_algebraMap]
    exact isRoot_of_mem_roots hz
  have px : (P.map (algebraMap ℝ ℂ)).IsRoot x := by
    rw [IsRoot.def,eval_map_algebraMap,transform x nz,sz,jz,mul_zero]
  obtain ⟨y,hy⟩ := spl.mem_range_of_isRoot p0 px
  have py : P.eval y=0 := by
    rw [← hy,IsRoot.def,eval_map_apply] at px
    exact (algebraMap ℝ ℂ).injective (px.trans (map_zero _).symm)
  obtain ⟨q,hq⟩ := sqrat y py
  refine ⟨q⁻¹,?_⟩
  rw [map_inv₀,← sz]
  congr 1
  rw [← hy,eq_ratCast]
  change (q:ℂ) = (y:ℂ)^2
  simpa only [Complex.ofReal_ratCast,Complex.ofReal_pow] using congrArg Complex.ofReal hq

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

private def stepProduct (a : ℚ) (r : ℕ) := ∏ i ∈ Finset.range r, (a+2*i)

private theorem stepProduct_last (a : ℚ) (r : ℕ) :
    stepProduct a (r+1) = stepProduct a r * (a+2*r) := Finset.prod_range_succ _ _

private theorem stepProduct_first (a : ℚ) (r : ℕ) :
    stepProduct a (r+1) = stepProduct (a+2) r * a := by
  rw [stepProduct, Finset.prod_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring

private theorem stepProduct_pos {c : ℚ} (hc : 0 < c) (r : ℕ) : 0 < stepProduct c r := by
  apply Finset.prod_pos
  intro i _
  positivity

private def ratio (a c : ℚ) (r : ℕ) := stepProduct a r / stepProduct c r

private theorem ratio_first (a c : ℚ) (r : ℕ) :
    ratio a c (r+1) = a/c * ratio (a+2) (c+2) r := by
  simp only [ratio, stepProduct_first, mul_div_mul_comm]
  ring

private def transform (a c : ℚ) (n : ℕ) :=
  ∑ r ∈ Finset.range (n+1), (n.choose r : ℚ) * ((-1)^r * ratio a c r)

private theorem transform_succ (a c : ℚ) (n : ℕ) :
    transform a c (n+1) = transform a c n - a/c * transform (a+2) (c+2) n := by
  unfold transform
  rw [Finset.sum_choose_succ_mul (fun r _ => (-1)^r * ratio a c r), Finset.mul_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [ratio_first, pow_succ]
  ring

private theorem reflected_ratio_succ (a c : ℚ) (hc : 0 < c) (n : ℕ) :
    ratio (c-a) c n - a/c * ratio (c-a) (c+2) n = ratio (c-a) c (n+1) := by
  have hd0 := (stepProduct_pos hc n).ne'
  have hd1 := (stepProduct_pos (by linarith : 0 < c+2) n).ne'
  have hlast : 0 < c+2*(n : ℚ) := by positivity
  have pivot : stepProduct (c+2) n * c = stepProduct c n * (c+2*n) :=
    (stepProduct_first c n).symm.trans (stepProduct_last c n)
  simp only [ratio, stepProduct_last]
  field_simp [hd0, hd1, hc.ne', hlast.ne']
  linear_combination (a * stepProduct (c-a) n) * pivot

/-- Finite Chu--Vandermonde with step two. This evaluates the binomial transform
that occurs in every coefficient of `S_H(1-X)`. -/
theorem jacobi_reflection_sum (a c : ℚ) (hc : 0 < c) (n : ℕ) :
    (∑ r ∈ Finset.range (n+1), (n.choose r : ℚ) *
      ((-1)^r * ((∏ i ∈ Finset.range r, (a+2*i))/(∏ i ∈ Finset.range r, (c+2*i))))) =
    (∏ i ∈ Finset.range n, (c-a+2*i))/(∏ i ∈ Finset.range n, (c+2*i)) := by
  change transform a c n = ratio (c-a) c n
  induction n generalizing a c with
  | zero => simp [transform, ratio, stepProduct]
  | succ n ih =>
    rw [transform_succ, ih a c hc, ih (a+2) (c+2) (by linarith),
      show c+2-(a+2)=c-a by ring]
    exact reflected_ratio_succ a c hc n

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

private theorem mirror_power_coeff (k t : ℕ) :
    ((1-X : ℚ[X])^k).coeff t = (k.choose t : ℚ)*(-1)^t := by
  have he : ((1+X : ℚ[X])^k).comp (C (-1)*X) = (1-X)^k := by
    simp [pow_comp, add_comp, sub_eq_add_neg]
  rw [← he, comp_C_mul_X_coeff, coeff_one_add_X_pow]

theorem jacobi_reflection_polynomial (n e : ℕ) (H : ℤ) :
    (jacobiFacePoly ℚ n e H).comp (1-X) = C ((-1 : ℚ)^n)*jacobiFacePoly ℚ n e (2*(e : ℤ)+1-H) := by
  classical
  let c : ℚ := 2*(e : ℚ)+1
  let q (a : ℚ) (r : ℕ) := (∏ i ∈ Finset.range r, (a+2*i))/(∏ i ∈ Finset.range r, (c+2*i))
  have jc (a : ℤ) (r : ℕ) : jacobiFaceCoeff ℚ n e a r = (-1)^r*(n.choose r : ℚ)*q a r := by
    simp [jacobiFaceCoeff, q, c, div_eq_mul_inv, mul_assoc]
  have hc : 0 < c := by dsimp [c]; positivity
  ext t
  have lhs : ((jacobiFacePoly ℚ n e H).comp (1-X)).coeff t =
      ∑ r ∈ Finset.range (n+1), jacobiFaceCoeff ℚ n e H r * (((n-r).choose t : ℚ)*(-1)^t) := by
    simp only [jacobiFacePoly, sum_comp, monomial_comp, finsetSum_coeff, coeff_C_mul, mirror_power_coeff]
    rw [← Finset.sum_range_reflect (fun r => jacobiFaceCoeff ℚ n e H r * (((n-r).choose t : ℚ)*(-1)^t))]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [show n-(n-i)=i by omega]
  rw [lhs, coeff_C_mul, coeff_jacobiFacePoly]
  by_cases ht : t ≤ n
  · rw [if_pos ht, jc]
    have scale (r : ℕ) (hr : r ≤ n) : (n.choose r : ℚ)*((n-r).choose t : ℚ) =
        (n.choose t : ℚ)*((n-t).choose r : ℚ) := by
      by_cases h : t ≤ n-r
      · have z := Nat.choose_mul (n := n) (k := n-r) (s := t) h
        rw [Nat.choose_symm hr, show n-r-t=n-t-r by omega,
          Nat.choose_symm (by omega : r ≤ n-t)] at z
        exact_mod_cast z
      · simp [Nat.choose_eq_zero_of_lt (by omega : n-r < t), Nat.choose_eq_zero_of_lt (by omega : n-t < r)]
    let v (r : ℕ) := ((n-t).choose r : ℚ)*((-1)^r*q H r)
    have hs : (∑ r ∈ Finset.range (n+1), jacobiFaceCoeff ℚ n e H r * (((n-r).choose t : ℚ)*(-1)^t)) =
        ((-1)^t*(n.choose t : ℚ))*∑ r ∈ Finset.range (n-t+1), v r := by
      have cut : (∑ r ∈ Finset.range (n-t+1), v r) = ∑ r ∈ Finset.range (n+1), v r := by
        apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
        intro i _ hi
        have h : n-t < i := by
          simp only [Finset.mem_range, not_lt] at hi
          omega
        simp [v, Nat.choose_eq_zero_of_lt h]
      rw [cut, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [jc]
      dsimp [v]
      linear_combination (-1 : ℚ)^r*q H r*(-1)^t * scale r (by have := Finset.mem_range.mp hr; omega)
    have vd : (∑ r ∈ Finset.range (n-t+1), v r) = q (c-H) (n-t) := jacobi_reflection_sum H c hc (n-t)
    have sig : (-1 : ℚ)^n * (-1)^(n-t) = (-1)^t := by
      rw [← pow_add, show n+(n-t)=2*(n-t)+t by omega, pow_add, pow_mul]
      norm_num
    rw [hs, vd, Nat.choose_symm ht, show ((2*(e : ℤ)+1-H : ℤ) : ℚ) = c-H by dsimp [c]; norm_cast]
    linear_combination -((n.choose t : ℚ)*q (c-H) (n-t))*sig
  · rw [if_neg ht, mul_zero]
    apply Finset.sum_eq_zero
    intro r _
    simp [Nat.choose_eq_zero_of_lt (by omega : n-r < t)]

theorem jacobi_reflected_splits {n e : ℕ} {H : ℤ} (s : (jacobiFacePoly ℚ n e H).Splits) :
    (jacobiFacePoly ℚ n e (2*(e : ℤ)+1-H)).Splits := by
  have h := s.comp_of_natDegree_le_one (g := 1-X) ((natDegree_sub_le _ _).trans (by simp))
  rw [jacobi_reflection_polynomial] at h
  exact (splits_mul_iff_right (C_ne_zero.mpr (pow_ne_zero _ (by norm_num : (-1 : ℚ) ≠ 0))) (Splits.C _)).mp h

end StiffArithmetic
end

noncomputable section
open Polynomial

namespace StiffArithmetic

variable {K : Type*} [CommRing K]

/-- Polynomial numerator of successive derivatives of a two-factor power. -/
def companion (s l : K[X]) : ℕ → K[X]
  | 0 => 1
  | j+1 => s * derivative (companion s l j) + (l - (j : K[X]) * derivative s) * companion s l j

/-- The usual iterates of formal differentiation. -/
def jet (P : K[X]) : ℕ → K[X]
  | 0 => P
  | j+1 => derivative (jet P j)

theorem companion_derivative (s l : K[X]) (N : K)
    (hs : derivative (derivative s) = 2) (hl : derivative l = C N) (j : ℕ) :
    derivative (companion s l (j+1)) =
      ((j : K[X])+1) * (C N - (j : K[X])) * companion s l j := by
  induction j with
  | zero => simp [companion, hl]
  | succ j ih =>
    change derivative (s * derivative (companion s l (j+1)) +
      (l - ((j+1:ℕ):K[X]) * derivative s) * companion s l (j+1)) = _
    rw [ih]
    simp only [derivative_add, derivative_mul, map_sub, derivative_natCast, derivative_one,
      derivative_C, Nat.cast_add, Nat.cast_one, hl, hs, ih, zero_mul, mul_zero, add_zero, zero_add,
      sub_zero]
    change _ = (((j:K[X])+1)+1) * (C N - ((j:K[X])+1)) *
      (s * derivative (companion s l j) + (l - (j:K[X]) * derivative s) * companion s l j)
    conv_lhs => rw [show companion s l (j+1) = s * derivative (companion s l j) +
      (l - (j:K[X])*derivative s) * companion s l j from rfl]
    ring

/-- Differentiating the affine first-order equation gives all its second-order consequences. -/
theorem jet_equation (s l P : K[X]) (N c : K)
    (hs : derivative (derivative s) = 2) (hl : derivative l = C N)
    (hP : s * derivative P - l*P = C c) (j : ℕ) :
    s * jet P (j+2) = (l - ((j:K[X])+1)*derivative s) * jet P (j+1) +
      (((j:K[X])+1) * (C N-(j:K[X]))) * jet P j := by
  induction j with
  | zero =>
    have h := congrArg (fun T : K[X] => derivative T) hP
    simp only [map_sub, derivative_mul, derivative_C, hl] at h
    simp only [Nat.cast_zero, zero_add, sub_zero, one_mul, jet]
    linear_combination h
  | succ j ih =>
    have h := congrArg (fun T : K[X] => derivative T) ih
    simp only [derivative_add, derivative_mul, map_sub, derivative_natCast, derivative_one,
      derivative_C, hl, hs, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at h
    change s * derivative (jet P (j+2)) = (l - (((j+1:ℕ):K[X])+1)*derivative s) *
      jet P (j+2) + ((((j+1:ℕ):K[X])+1)*(C N-((j+1:ℕ):K[X]))) * jet P (j+1)
    simp only [Nat.cast_add, Nat.cast_one]
    change derivative s * jet P (j+2) + s * derivative (jet P (j+2)) =
      (C N - (j+1:K[X])*2) * jet P (j+1) +
      (l-(j+1:K[X])*derivative s) * jet P (j+2) +
      ((j+1:K[X])*(C N-(j:K[X]))) * jet P (j+1) at h
    linear_combination h

/-- The normalized derivatives have a constant nonzero first-order remainder whenever
the scalar product below is nonzero. -/
def remainderScalar (N : K) : ℕ → K
  | 0 => 1
  | j+1 => -(((j:K)+1) * (N-(j:K))) * remainderScalar N j

theorem jet_remainder (s l P : K[X]) (N c : K)
    (hs : derivative (derivative s) = 2) (hl : derivative l = C N)
    (hP : s * derivative P - l*P = C c) (j : ℕ) :
    (s * companion s l j) * jet P (j+1) - companion s l (j+1) * jet P j =
      C (remainderScalar N j * c) := by
  induction j with
  | zero => simpa [companion, jet, remainderScalar] using hP
  | succ j ih =>
    have hh := jet_equation s l P N c hs hl hP j
    have hr := companion_derivative s l N hs hl j
    change (s * companion s l (j+1)) * jet P (j+2) -
      (s * derivative (companion s l (j+1)) + (l-((j+1:ℕ):K[X])*derivative s)*companion s l (j+1)) *
        jet P (j+1) = _
    rw [hr]
    simp only [remainderScalar, map_mul, map_neg, map_add, map_sub, map_one, C_eq_natCast,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    linear_combination (companion s l (j+1)) * hh -
      (((j:K[X])+1)*(C N-(j:K[X]))) * ih

/-- At a root of the companion the numerator in the first-order equation agrees with the
derivative of its leading polynomial. -/
theorem companion_root {s l : K[X]} {j : ℕ} {a : K}
    (h : (companion s l j).eval a = 0) :
    (companion s l (j+1)).eval a = (derivative (s * companion s l j)).eval a := by
  simp [companion, derivative_mul, h]


/-- Signed coefficients of the expansion at infinity of X^(N-i)(X-1)^i. -/
def signedBinom (i r : ℕ) : K := (-1)^r * (i.choose r : K)

/-- Horner form of the polynomial part of X^(N-i)(X-1)^i. -/
def truncBinom (i : ℕ) : ℕ → K[X]
  | 0 => 1
  | N+1 => X * truncBinom i N + C (signedBinom i (N+1))

theorem signedBinom_step {i r : ℕ} (hr : r ≤ i) :
    ((r:K)+1) * signedBinom i (r+1) = ((r:K) - (i:K)) * signedBinom i r := by
  have h := congrArg (fun t : ℕ => (t:K)) (Nat.choose_succ_right_eq i r)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hr] at h
  simp only [signedBinom, pow_succ]
  linear_combination -((-1:K)^r) * h

theorem truncBinom_equation {i N : ℕ} (hN : N ≤ i) :
    (X*(X-1)) * derivative (truncBinom i N : K[X]) -
      ((N:K[X])*X + ((i:K[X])-(N:K[X]))) * truncBinom i N =
      C (((N:K) - (i:K))*signedBinom i N) := by
  induction N with
  | zero => simp [truncBinom, signedBinom]
  | succ N ih =>
    have h := ih (by omega)
    have hb := congrArg (fun t : K => C t) (signedBinom_step (K:=K) (i:=i) (r:=N) (by omega))
    simp only [map_mul, map_sub, map_add, map_one, C_eq_natCast] at h hb ⊢
    simp only [truncBinom, derivative_add, derivative_mul, derivative_X, derivative_C,
      one_mul, add_zero, Nat.cast_succ]
    linear_combination X * h - X * hb

theorem companion_natDegree_le [Nontrivial K] (s l : K[X]) (hs : s.natDegree ≤ 2)
    (hl : l.natDegree ≤ 1) (j : ℕ) : (companion s l j).natDegree ≤ j := by
  induction j with
  | zero => simp [companion]
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      simpa [companion] using hl
    have ha : (s * derivative (companion s l j)).natDegree ≤ j+1 := by
      have h := natDegree_mul_le (p:=s) (q:=derivative (companion s l j))
      have hd := natDegree_derivative_le (companion s l j)
      omega
    have hv : ((j:K[X])*derivative s).natDegree ≤ 1 := by
      have h := natDegree_mul_le (p:=(j:K[X])) (q:=derivative s)
      rw [natDegree_natCast] at h
      have hd := natDegree_derivative_le s
      omega
    have hm : (l-(j:K[X])*derivative s).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le hl hv)
    have hn : ((l-(j:K[X])*derivative s)*companion s l j).natDegree ≤ j+1 := by
      have h := natDegree_mul_le (p:=l-(j:K[X])*derivative s) (q:=companion s l j)
      omega
    exact (natDegree_add_le _ _).trans (max_le ha hn)

/-- The explicit truncated binomial and its derivatives have the required constant remainder. -/
theorem truncBinom_jet_remainder {i N : ℕ} (hN : N ≤ i) (j : ℕ) :
    let s : K[X] := X*(X-1)
    let l : K[X] := (N:K[X])*X + ((i:K[X])-(N:K[X]))
    let P : K[X] := truncBinom i N
    (s * companion s l j) * jet P (j+1) - companion s l (j+1) * jet P j =
      C (remainderScalar (N:K) j * (((N:K) - (i:K))*signedBinom i N)) := by
  dsimp only
  apply jet_remainder _ _ _ _ _
  · simp [derivative_mul]
    norm_num
  · simp [derivative_mul]
  · exact truncBinom_equation hN

section PositiveCharacteristic

variable {F : Type*} [Field F] {p : ℕ} [CharP F p]

private theorem cast_diff_ne_zero {a b : ℕ} (hab : a < b) (hbp : b < p) :
    (a:F) - (b:F) ≠ 0 := by
  intro hz
  exact hab.ne (CharP.natCast_injOn_Iio F p (lt_trans hab hbp) hbp (sub_eq_zero.mp hz))

private theorem stepScalar_ne_zero {N j : ℕ} (hj : j < N) (hN : N < p) :
    (((j:F)+1)*((N:F)-(j:F))) ≠ 0 := by
  apply mul_ne_zero
  · rw [← Nat.cast_succ]
    exact (CharP.cast_eq_zero_iff F p (j+1)).not.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))
  · intro hh
    exact cast_diff_ne_zero (F:=F) hj hN (sub_eq_zero.mpr (sub_eq_zero.mp hh).symm)

theorem remainderScalar_ne_zero {N j : ℕ} (hj : j ≤ N) (hN : N < p) :
    remainderScalar (N:F) j ≠ 0 := by
  induction j with
  | zero => simp [remainderScalar]
  | succ j ih =>
    exact mul_ne_zero (neg_ne_zero.mpr (stepScalar_ne_zero (by omega) hN)) (ih (by omega))

theorem signedBinom_ne_zero {i N : ℕ} (hNi : N ≤ i) (hip : i < p) :
    (signedBinom i N : F) ≠ 0 := by
  induction N with
  | zero => simp [signedBinom]
  | succ N ih =>
    intro hz
    have h := signedBinom_step (K:=F) (i:=i) (r:=N) (by omega)
    rw [hz, mul_zero] at h
    exact mul_ne_zero (cast_diff_ne_zero (by omega) hip) (ih (by omega)) h.symm

theorem genericScalar_ne_zero {i N j : ℕ} (hNi : N < i) (hip : i < p) (hj : j ≤ N) :
    (remainderScalar (N:F) j * (((N:F)-(i:F))*signedBinom i N)) ≠ 0 :=
  mul_ne_zero (remainderScalar_ne_zero hj (lt_trans hNi hip))
    (mul_ne_zero (cast_diff_ne_zero hNi hip) (signedBinom_ne_zero hNi.le hip))

theorem companion_ne_zero {N j : ℕ} (s l : F[X]) (hs : derivative (derivative s) = 2)
    (hl : derivative l = C (N:F)) (hN : N < p) (hj : j ≤ N) :
    companion s l j ≠ 0 := by
  induction j with
  | zero => simp [companion]
  | succ j ih =>
    intro hz
    have hd := companion_derivative s l (N:F) hs hl j
    rw [hz, derivative_zero] at hd
    have hn : (C (((j:F)+1)*((N:F)-(j:F))) : F[X]) ≠ 0 :=
      C_ne_zero.mpr (stepScalar_ne_zero (by omega) hN)
    simp only [map_mul, map_sub, map_add, map_one, C_eq_natCast] at hn
    exact mul_ne_zero hn (ih (by omega)) hd.symm

/-- Positive companion index gives an algebraic root with the two local values used by
the finite-field obstruction. This theorem can be applied in an algebraic closure. -/
theorem generic_eval_witness [IsAlgClosed F] {i N j : ℕ}
    (hNi : N < i) (hip : i < p) (hpos : 0 < j) (hj : j ≤ N) :
    let s : F[X] := X*(X-1)
    let l : F[X] := (N:F[X])*X + ((i:F[X])-(N:F[X]))
    let A := s * companion s l j
    let B := companion s l (j+1)
    ∃ a : F, A.eval a = 0 ∧ B.eval a = (derivative A).eval a ∧ B.eval a ≠ 0 := by
  let s : F[X] := X*(X-1)
  let l : F[X] := (N:F[X])*X + ((i:F[X])-(N:F[X]))
  have hs : derivative (derivative s) = 2 := by simp [s, derivative_mul]; norm_num
  have hl : derivative l = C (N:F) := by simp [l, derivative_mul]
  have hd : derivative (companion s l j) ≠ 0 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [companion_derivative s l (N:F) hs hl t]
    have hn : (C (((t:F)+1)*((N:F)-(t:F))) : F[X]) ≠ 0 :=
      C_ne_zero.mpr (stepScalar_ne_zero (by omega) (lt_trans hNi hip))
    simp only [map_mul, map_sub, map_add, map_one, C_eq_natCast] at hn
    exact mul_ne_zero hn (companion_ne_zero s l hs hl (lt_trans hNi hip) (by omega))
  have hdeg : (companion s l j).degree ≠ 0 := fun he =>
    hd (derivative_of_natDegree_zero (natDegree_eq_zero_iff_degree_le_zero.mpr he.le))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (companion s l j) hdeg
  change (companion s l j).eval a = 0 at ha
  refine ⟨a, by simp [s,l] at ha ⊢; exact Or.inr ha, companion_root ha, ?_⟩
  intro hzero
  have hrem := congrArg (fun T : F[X] => T.eval a)
    (truncBinom_jet_remainder (K:=F) hNi.le j)
  change ((s * companion s l j) * jet (truncBinom i N) (j+1) -
    companion s l (j+1) * jet (truncBinom i N) j).eval a = _ at hrem
  change (companion s l (j+1)).eval a = 0 at hzero
  simp only [eval_sub, eval_mul, eval_C, ha, hzero, mul_zero, zero_mul, sub_zero] at hrem
  exact genericScalar_ne_zero hNi hip hj hrem.symm


/-- A nonconstant common divisor of A and A'-B detects the obstruction over the base field. -/
theorem divisor_pole_obstruction (A B R f g : F[X]) (c : F) (hc : c ≠ 0)
    (h6 : (6:F) ≠ 0) (hr : R.natDegree ≠ 0) (hRA : R ∣ A) (hRB : R ∣ derivative A-B)
    (ode : A*g-B*f = C c) : ¬ A ∣ (2*B+derivative A)*(B+derivative A) := by
  obtain ⟨s,hs⟩ := hRA
  obtain ⟨v,hv⟩ := hRB
  rintro ⟨u,hu⟩
  have dA : derivative A = B + R*v := by linear_combination hv
  rw [dA,hs] at hu
  have rel : 6*B^2 = R*(s*u-5*B*v-R*v^2) := by linear_combination hu
  have divis : R ∣ C (6*c^2) := by
    refine ⟨6*R*(s*g)^2-12*s*g*B*f+(s*u-5*B*v-R*v^2)*f^2, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← ode, hs]
    linear_combination (f^2)*rel
  have hd := natDegree_le_of_dvd divis (C_ne_zero.mpr (mul_ne_zero h6 (pow_ne_zero 2 hc)))
  rw [natDegree_C] at hd
  exact hr (Nat.eq_zero_of_le_zero hd)

theorem companion_dvd_difference (s l : F[X]) (j : ℕ) :
    companion s l j ∣ derivative (s*companion s l j)-companion s l (j+1) := by
  refine ⟨((j:F[X])+1)*derivative s-l, ?_⟩
  change derivative (s*companion s l j) -
    (s*derivative (companion s l j)+(l-(j:F[X])*derivative s)*companion s l j) = _
  rw [derivative_mul]
  ring

theorem companion_natDegree_eq {N j : ℕ} (s l : F[X])
    (hds : derivative (derivative s) = 2) (hdl : derivative l = C (N:F))
    (hs : s.natDegree ≤ 2) (hl : l.natDegree ≤ 1) (hNp : N < p) (hj : j ≤ N) :
    (companion s l j).natDegree = j := by
  induction j with
  | zero => simp [companion]
  | succ j ih =>
    have hn := stepScalar_ne_zero (F:=F) (j:=j) (by omega) hNp
    have hh : derivative (companion s l (j+1)) =
        C (((j:F)+1)*((N:F)-(j:F))) * companion s l j := by
      simpa only [map_mul,map_sub,map_add,map_one,C_eq_natCast] using
        companion_derivative s l (N:F) hds hdl j
    have dh : (derivative (companion s l (j+1))).natDegree = j := by
      rw [hh,natDegree_C_mul hn,ih (by omega)]
    have hpos : (companion s l (j+1)).natDegree ≠ 0 := by
      intro hz
      have t := derivative_of_natDegree_zero hz
      rw [hh] at t
      exact mul_ne_zero (C_ne_zero.mpr hn) (companion_ne_zero s l hds hdl hNp (by omega)) t
    have upper := companion_natDegree_le s l hs hl (j+1)
    have lower := natDegree_derivative_le (companion s l (j+1))
    omega

theorem truncBinom_natDegree (i N : ℕ) :
    (truncBinom i N : F[X]) ≠ 0 ∧ (truncBinom i N : F[X]).natDegree = N := by
  induction N with
  | zero => simp [truncBinom]
  | succ N ih =>
    have hh : (X*(truncBinom i N : F[X])).natDegree = N+1 := by
      rw [natDegree_mul X_ne_zero ih.1,natDegree_X,ih.2]
      omega
    have d : (truncBinom i (N+1) : F[X]).natDegree = N+1 := by
      change (_+C _).natDegree = _
      rw [natDegree_add_eq_left_of_natDegree_lt,hh]
      rw [natDegree_C,hh]
      omega
    exact ⟨fun hz => by rw [hz,natDegree_zero] at d; omega,d⟩

theorem jet_natDegree_of_lt {P : F[X]} {N j : ℕ} (hP : P.natDegree = N)
    (hNp : N < p) (hj : j ≤ N) : (jet P j).natDegree = N-j := by
  induction j with
  | zero => simpa [jet] using hP
  | succ j ih =>
    let Q := jet P j
    have hd : Q.natDegree = N-j := ih (by omega)
    have hp : 0 < Q.natDegree := by omega
    have he : Q.natDegree-1+1 = Q.natDegree := by omega
    have hn : (Q.natDegree:F) ≠ 0 :=
      (CharP.cast_eq_zero_iff F p _).not.mpr (Nat.not_dvd_of_pos_of_lt hp (by omega))
    have hc : (derivative Q).coeff (Q.natDegree-1) ≠ 0 := by
      rw [coeff_derivative, he, ← Nat.cast_add_one, he, coeff_natDegree]
      apply mul_ne_zero (leadingCoeff_ne_zero.mpr _) hn
      intro hz
      simp [hz] at hp
    have hl := le_natDegree_of_ne_zero hc
    have hu := natDegree_derivative_le Q
    change (derivative Q).natDegree = _
    omega

/-- Concrete polynomial data for the generic prime obstruction. The input polynomial is
the unnormalized derivative of the truncation, a nonzero scalar multiple of the node polynomial. -/
theorem generic_polynomial_data {i N j : ℕ} (hNi : N < i) (hip : i < p)
    (hpos : 0 < j) (hj : j+1 ≤ N) (hsmall : 2*j+3 < N-j) :
    let f := jet (truncBinom i N : F[X]) j
    f.natDegree = N-j ∧ f ≠ 0 ∧
    ∃ (A B R : F[X]) (c : F), c ≠ 0 ∧ A ≠ 0 ∧
      A.natDegree+B.natDegree < f.natDegree ∧ (derivative A).natDegree ≤ B.natDegree ∧
      A*derivative f-B*f = C c ∧ R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B := by
  let s : F[X] := X*(X-1)
  let l : F[X] := (N:F[X])*X + ((i:F[X])-(N:F[X]))
  let f := jet (truncBinom i N : F[X]) j
  have hs : derivative (derivative s) = 2 := by simp [s, derivative_mul]; norm_num
  have hl : derivative l = C (N:F) := by simp [l, derivative_mul]
  have hns : s.natDegree ≤ 2 := by
    dsimp [s]
    compute_degree
  have hnl : l.natDegree ≤ 1 := by
    dsimp [l]
    compute_degree
  have hn := lt_trans hNi hip
  have dr := companion_natDegree_eq s l hs hl hns hnl hn (j:=j) (by omega)
  have db := companion_natDegree_eq s l hs hl hns hnl hn hj
  have df : f.natDegree = N-j := jet_natDegree_of_lt (truncBinom_natDegree i N).2 hn (by omega)
  refine ⟨df, fun hz => by change f=0 at hz; rw [hz,natDegree_zero] at df; omega, ?_⟩
  refine ⟨s*companion s l j, companion s l (j+1), companion s l j, _,
    genericScalar_ne_zero hNi hip (by omega : j ≤ N), ?_, ?_, ?_,
    truncBinom_jet_remainder hNi.le j, by omega, dvd_mul_left _ _, companion_dvd_difference _ _ _⟩
  · apply mul_ne_zero
    · exact mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1:F))
    · exact companion_ne_zero s l hs hl hn (by omega)
  · have ds := natDegree_mul_le (p:=s) (q:=companion s l j)
    change _ < f.natDegree
    omega
  · have ds := natDegree_mul_le (p:=s) (q:=companion s l j)
    have dd := natDegree_derivative_le (s*companion s l j)
    omega
end PositiveCharacteristic

theorem truncBinom_coeff {i N r : ℕ} (hr : r ≤ N) :
    (truncBinom i N : K[X]).coeff (N-r) = signedBinom i r := by
  induction N with
  | zero =>
    obtain rfl : r=0 := by omega
    simp [truncBinom,signedBinom]
  | succ N ih =>
    by_cases hb : r ≤ N
    · have he : N+1-r = (N-r)+1 := by omega
      simp [truncBinom,he,coeff_X_mul,ih hb]
    · obtain rfl : r=N+1 := by omega
      simp [truncBinom]

theorem jet_eq_iterate (P : K[X]) (j : ℕ) : jet P j = derivative^[j] P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [jet,Function.iterate_succ_apply',ih]

theorem descFactorial_choose_swap (N j r : ℕ) :
    (N-r).descFactorial j * N.choose r = N.descFactorial j * (N-j).choose r := by
  have hr := Nat.choose_mul (n:=N) (k:=r+j) (s:=r) (by omega)
  have hj := Nat.choose_mul (n:=N) (k:=r+j) (s:=j) (by omega)
  rw [Nat.choose_symm_add (a:=r) (b:=j)] at hr
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hr hj
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  nlinarith only [congrArg (fun x : ℕ => j.factorial*x) (hr.symm.trans hj)]

theorem jet_coeff_cross {i N j r : ℕ} (hj : j ≤ N) (hr : r ≤ N-j) :
    (jet (truncBinom i N : K[X]) j).coeff (N-j-r) * (N.choose r:K) =
      (N.descFactorial j:K) * signedBinom i r * ((N-j).choose r:K) := by
  rw [jet_eq_iterate,coeff_iterate_derivative,show N-j-r+j=N-r by omega,truncBinom_coeff (by omega),
    nsmul_eq_mul]
  have h := congrArg (fun x : ℕ => (x:K)) (descFactorial_choose_swap N j r)
  simp only [Nat.cast_mul] at h
  linear_combination signedBinom i r * h

/-- Polynomial used in the public reduction, including its Fermat-power inverse. -/
def nodePolynomial (p n N i : ℕ) : (ZMod p)[X] :=
  ∑ r ∈ Finset.range (n+1), C ((-1:ZMod p)^r * (n.choose r:ZMod p) * (i.choose r:ZMod p) *
      (N.choose r:ZMod p)^(p-2)) * X^(n-r)

theorem nodePolynomial_coeff {p n N i r : ℕ} (hr : r ≤ n) :
    (nodePolynomial p n N i).coeff (n-r) =
      (-1:ZMod p)^r * (n.choose r:ZMod p) * (i.choose r:ZMod p) * (N.choose r:ZMod p)^(p-2) := by
  classical
  simp only [nodePolynomial,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b hb hbr
    have hb' := Finset.mem_range.mp hb
    simp [show n-r ≠ n-b by omega]
  · simp [Finset.mem_range,hr]

theorem nodePolynomial_coeff_gt {p n N i t : ℕ} (ht : n < t) :
    (nodePolynomial p n N i).coeff t = 0 := by
  classical
  simp only [nodePolynomial,finsetSum_coeff,coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro b _
  simp [show t ≠ n-b by omega]

theorem jet_eq_scaled_node {p i N j : ℕ} [Fact p.Prime] (hNp : N < p) (hj : j ≤ N) :
    jet (truncBinom i N : (ZMod p)[X]) j =
      C (N.descFactorial j : ZMod p) * nodePolynomial p (N-j) N i := by
  ext t
  rw [coeff_C_mul]
  by_cases ht : t ≤ N-j
  · let r := N-j-t
    have hr : r ≤ N-j := by dsimp [r]; omega
    have he : N-j-r=t := by dsimp [r]; omega
    rw [← he,nodePolynomial_coeff hr]
    have h := jet_coeff_cross (K:=ZMod p) (i:=i) hj hr
    have hn : (N.choose r : ZMod p) ≠ 0 := by
      have hh := signedBinom_ne_zero (F:=ZMod p) (by omega : r ≤ N) hNp
      exact right_ne_zero_of_mul hh
    have hp : p.Prime := Fact.out
    have hinv : (N.choose r:ZMod p)*(N.choose r:ZMod p)^(p-2) = 1 := by
      rw [← pow_succ',show p-2+1=p-1 by have := hp.two_le; omega]
      exact ZMod.pow_card_sub_one_eq_one hn
    simp only [signedBinom] at h
    linear_combination (N.choose r:ZMod p)^(p-2)*h -
      (jet (truncBinom i N : (ZMod p)[X]) j).coeff (N-j-r)*hinv
  · have hd := jet_natDegree_of_lt (F:=ZMod p) (truncBinom_natDegree i N).2 hNp hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega),nodePolynomial_coeff_gt (by omega),mul_zero]

theorem node_polynomial_data {p i N j : ℕ} [Fact p.Prime] (hNi : N < i) (hip : i < p)
    (hpos : 0 < j) (hj : j+1 ≤ N) (hsmall : 2*j+3 < N-j) :
    let f := nodePolynomial p (N-j) N i
    ∃ (A B R : (ZMod p)[X]) (c : ZMod p), c ≠ 0 ∧ A ≠ 0 ∧ f.natDegree=N-j ∧
      A.natDegree+B.natDegree < N-j ∧ (derivative A).natDegree ≤ B.natDegree ∧
      A*derivative f-B*f=C c ∧ R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B := by
  let f := nodePolynomial p (N-j) N i
  let z : ZMod p := N.descFactorial j
  have hscale : jet (truncBinom i N : (ZMod p)[X]) j = C z*f :=
    jet_eq_scaled_node (lt_trans hNi hip) (by omega)
  obtain ⟨hd, hne, A, B, R, c, hc, hA, hsum, hdA, heq, hR, hRA, hRB⟩ :=
    generic_polynomial_data (F:=ZMod p) hNi hip hpos hj hsmall
  have hz : z ≠ 0 := by
    intro h
    apply hne
    rw [hscale,h,map_zero,zero_mul]
  have hd' : f.natDegree = N-j := by simpa only [hscale,natDegree_C_mul hz] using hd
  refine ⟨A,B,R,c/z,div_ne_zero hc hz,hA,hd',by simpa only [hd] using hsum,hdA,?_,hR,hRA,hRB⟩
  rw [hscale,derivative_C_mul] at heq
  change A*derivative f-B*f = C (c/z)
  apply mul_left_cancel₀ (C_ne_zero.mpr hz)
  have hc' : C z*C (c/z) = C c := by rw [← C_mul,mul_div_cancel₀ c hz]
  rw [hc']
  linear_combination heq

/-- The fourth bridge in the proposed reduction, on its literal Fermat-normalized polynomial. -/
theorem normalized_H4 (m p : ℕ) (_hm : 11 ≤ m) (hp : p.Prime) (_hp3 : 3 < p) :
    let n := m/2
    let N := (p-1)/2-m%2
    let k := N-n
    let f : ℕ → (ZMod p)[X] := fun i => nodePolynomial p n N i
    1 ≤ k → 2*k+3 < n → ∀ i : ℕ, N < i → i < p →
    ∃ (A B R : (ZMod p)[X]) (c : ZMod p), c ≠ 0 ∧ A ≠ 0 ∧ (f i).natDegree=n ∧
      A.natDegree+B.natDegree < n ∧ (derivative A).natDegree ≤ B.natDegree ∧
      A*derivative (f i)-B*(f i)=C c ∧ R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B := by
  let : Fact p.Prime := ⟨hp⟩
  dsimp only
  intro hk hsmall i hNi hip
  let n := m/2
  let N := (p-1)/2-m%2
  let k := N-n
  change 1 ≤ k at hk
  change 2*k+3 < n at hsmall
  change N < i at hNi
  have hkn : k = N-n := rfl
  have e : N-k=n := by omega
  simpa only [e] using node_polynomial_data (p:=p) hNi hip (j:=k) hk (by omega) (by omega)
end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

private theorem jacobi_residue_exists {p : ℕ} [Fact p.Prime] (hp : 2 < p) (H : ℤ) :
    ∃ i : ℕ, i < p ∧ (p : ℤ) ∣ H + 2*(i : ℤ) := by
  let x : ZMod p := -(H : ZMod p)/2
  refine ⟨x.val, x.val_lt, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hn : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  dsimp [x]
  field_simp [hn] <;> ring

/-- The two congruences in the order certificate, for the original and reflected
Jacobi parameters in dimension `d`. -/
theorem jacobi_residue_divisors {p d n e : ℕ} [Fact p.Prime] (hd : 3 ≤ d) (hn : 3 ≤ n)
    (bound : 2*n+2*e-1 < p) (H : ℤ) (param : H = (d : ℤ)+2*n-2+2*e)
    (s : (jacobiFacePoly ℚ n e H).Splits)
    (s' : (jacobiFacePoly ℚ n e (2*(e : ℤ)+1-H)).Splits)
    {i : ℕ} (residue : (p : ℤ) ∣ H+2*(i : ℤ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n →
      (i+j=n ∨ i=((p-1)/2-e-n)+j) → j ∣ p-1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨b, hb⟩ := hp.odd_of_ne_two (by omega)
  intro j hj hjn branches
  rcases branches with h | h
  · apply jacobiFace_degree_dvd bound (by omega) hjn _ _ s
    · simpa [show n-j=i by omega] using residue
    · omega
  · apply jacobiFace_degree_dvd bound (by omega) hjn _ _ s'
    · have he : (2*(e : ℤ)+1-H)+2*((n-j : ℕ) : ℤ) = (p : ℤ) - (H+2*(i : ℤ)) := by omega
      rw [he]
      exact dvd_sub (dvd_refl _) residue
    · omega

private theorem jacobi_progression_product {K : Type*} [Field K] (a r : ℕ) :
    (∏ q ∈ Finset.range r, (2*(q : K)-2*(a : K))) = (-2 : K)^r * (a.descFactorial r : K) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, pow_succ]
    by_cases h : r ≤ a
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
      ring
    · rw [Nat.descFactorial_of_lt (by omega : a < r), Nat.descFactorial_of_lt (by omega : a < r+1)]
      simp

/-- Modulo `p`, the finite-field node polynomial in H2 is exactly `S_H`. -/
theorem jacobiFace_eq_nodePolynomial {p n e N i : ℕ} [Fact p.Prime] {H : ℤ}
    (hp : 2 < p) (hn : n ≤ N) (hN : N < p) (paramN : 2*N+2*e+1=p)
    (ri : (p : ℤ) ∣ H+2*(i : ℤ)) : jacobiFacePoly (ZMod p) n e H = nodePolynomial p n N i := by
  classical
  have hp' : p.Prime := Fact.out
  have two : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have hHi : (H : ZMod p)+2*(i : ZMod p)=0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ri
  have hNe : 2*(N : ZMod p)+2*(e : ZMod p)+1=0 := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) paramN
    simpa using h
  ext t
  by_cases ht : t ≤ n
  · let r := n-t
    have hr : r ≤ n := by dsimp [r]; omega
    have hrt : n-r=t := by dsimp [r]; omega
    have c := nodePolynomial_coeff (p := p) (N := N) (i := i) hr
    rw [hrt] at c
    rw [coeff_jacobiFacePoly, if_pos ht, c]
    change jacobiFaceCoeff (ZMod p) n e H r = _
    have num : (∏ q ∈ Finset.range r, ((H + 2*(q : ℤ) : ℤ) : ZMod p)) =
        (-2 : ZMod p)^r * (i.descFactorial r : ZMod p) := by
      rw [← jacobi_progression_product]
      apply Finset.prod_congr rfl
      intro q _
      push_cast
      linear_combination hHi
    have den : (∏ q ∈ Finset.range r, ((2*e+1+2*q : ℕ) : ZMod p)) =
        (-2 : ZMod p)^r * (N.descFactorial r : ZMod p) := by
      rw [← jacobi_progression_product]
      apply Finset.prod_congr rfl
      intro q _
      push_cast
      linear_combination hNe
    have fac : (r.factorial : ZMod p) ≠ 0 := (CharP.cast_eq_zero_iff _ p _).not.mpr
      (fun h => (by omega : r < p).not_ge (hp'.dvd_factorial.mp h))
    have ch : (N.choose r : ZMod p) ≠ 0 :=
      right_ne_zero_of_mul (signedBinom_ne_zero (F := ZMod p) (hr.trans hn) hN)
    have cn : (N.choose r : ZMod p)*(N.choose r : ZMod p)^(p-2) = 1 := by
      rw [← pow_succ', show p-2+1=p-1 by omega]
      exact ZMod.pow_card_sub_one_eq_one ch
    rw [jacobiFaceCoeff, num, den, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul]
    have s : (-2 : ZMod p)^r ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr two)
    apply (div_eq_iff (mul_ne_zero s (mul_ne_zero fac ch))).mpr
    linear_combination -((-1 : ZMod p)^r * (n.choose r : ZMod p) * (i.choose r : ZMod p) *
      (-2 : ZMod p)^r * (r.factorial : ZMod p)) * cn
  · rw [coeff_jacobiFacePoly, if_neg ht, nodePolynomial_coeff_gt (by omega)]

private def jacobiNumerator (n r : ℕ) (H : ℤ) : ℤ :=
  (-1)^r * (n.choose r : ℤ) * ∏ i ∈ Finset.range r, (H+2*(i : ℤ))

private def jacobiDenominator (e r : ℕ) : ℕ := ∏ i ∈ Finset.range r, (2*e+1+2*i)

private theorem jacobi_quotient (K : Type*) [Field K] (n e r : ℕ) (H : ℤ) :
    jacobiFaceCoeff K n e H r = (jacobiNumerator n r H : K)/(jacobiDenominator e r : K) := by
  simp [jacobiFaceCoeff, jacobiNumerator, jacobiDenominator]

/-- Reducing the rationally split polynomial preserves splitting. Multiplying each
coefficient by its integral denominator identifies its reduction even when the
numerator vanishes modulo the prime. -/
theorem jacobiFace_splits_mod {p n e : ℕ} [Fact p.Prime] {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hs : (jacobiFacePoly ℚ n e H).Splits) :
    (jacobiFacePoly (ZMod p) n e H).Splits := by
  classical
  let ι := algebraMap ℤ_[p] ℚ_[p]
  let F := jacobiFacePoly ℚ_[p] n e H
  have hden (r : ℕ) (hr : r ≤ n) : (jacobiDenominator e r : ZMod p) ≠ 0 := by
    rw [jacobiDenominator, Nat.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hir := Finset.mem_range.mp hi
    exact (CharP.cast_eq_zero_iff _ p _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hnorm (r : ℕ) (hr : r ≤ n) : ‖(jacobiDenominator e r : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      ((CharP.cast_eq_zero_iff (ZMod p) p _).not.mp (hden r hr)))
  have lf : F ∈ lifts ι := by
    apply (lifts_iff_coeff_lifts F).mpr
    intro i
    refine ⟨⟨F.coeff i, ?_⟩, rfl⟩
    by_cases hi : i ≤ n
    · rw [show F = _ from rfl, coeff_jacobiFacePoly, if_pos hi, jacobi_quotient, norm_div,
        hnorm _ (Nat.sub_le _ _), div_one]
      exact Padic.norm_int_le_one _
    · simp [F, coeff_jacobiFacePoly, hi]
  obtain ⟨R,hR⟩ := (mem_lifts F).mp lf
  have fs : (R.map ι).Splits := by
    rw [hR, show F = _ from (map_jacobiFacePoly (algebraMap ℚ ℚ_[p]) n e H).symm]
    exact hs.map _
  have hc (i : ℕ) : ι (R.coeff i) = (jacobiFacePoly ℚ_[p] n e H).coeff i := by
    rw [← coeff_map, hR]
  have eq : R.map PadicInt.toZMod = jacobiFacePoly (ZMod p) n e H := by
    ext i
    rw [coeff_map, coeff_jacobiFacePoly]
    by_cases hi : i ≤ n
    · rw [if_pos hi, jacobi_quotient]
      let r := n-i
      have hpD : (jacobiDenominator e r : ℚ_[p]) ≠ 0 := by
        intro h
        have hu := hnorm r (Nat.sub_le _ _)
        simp [h] at hu
      have rel : R.coeff i * (jacobiDenominator e r : ℤ_[p]) = (jacobiNumerator n r H : ℤ_[p]) := by
        apply IsFractionRing.injective ℤ_[p] ℚ_[p]
        change ι _ = ι _
        rw [map_mul, map_natCast, map_intCast, hc i, coeff_jacobiFacePoly, if_pos hi, jacobi_quotient]
        exact div_mul_cancel₀ _ hpD
      apply (eq_div_iff (hden r (Nat.sub_le _ _))).mpr
      simpa only [map_mul, map_natCast, map_intCast] using congrArg PadicInt.toZMod rel
    · rw [if_neg hi]
      have rc : R.coeff i = 0 := by
        apply IsFractionRing.injective ℤ_[p] ℚ_[p]
        change ι _ = ι _
        rw [map_zero, hc i, coeff_jacobiFacePoly, if_neg hi]
      rw [rc, map_zero]
  rw [← eq]
  exact splits_after_reduction (K := ℚ_[p]) _ R fs

/-- All arithmetic claims in H2 follow from rational splitting at the dimension
parameter and its reflection. -/
theorem jacobi_arithmetic_certificate {p d n e : ℕ} [Fact p.Prime] (hd : 3 ≤ d) (hn : 3 ≤ n)
    (bound : 2*n+2*e-1 < p) (H : ℤ) (param : H = (d : ℤ)+2*n-2+2*e)
    (s : (jacobiFacePoly ℚ n e H).Splits)
    (s' : (jacobiFacePoly ℚ n e (2*(e : ℤ)+1-H)).Splits) :
    ∃ i : ℕ, i < p ∧ (nodePolynomial p n ((p-1)/2-e) i).Splits ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ n → (i+j=n ∨ i=((p-1)/2-e-n)+j) → j ∣ p-1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨b,hb⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨i,hi,hri⟩ := jacobi_residue_exists (p := p) (by omega) H
  refine ⟨i, hi, ?_, jacobi_residue_divisors hd hn bound H param s s' hri⟩
  rw [← jacobiFace_eq_nodePolynomial (H := H) (e := e) (by omega) (by omega) (by omega)
    (by omega) hri]
  exact jacobiFace_splits_mod bound s

end StiffArithmetic
end

noncomputable section
namespace StiffArithmetic
open OMA.R_arxiv_2504_17184_R1

/-- The geometric input, in characteristic zero, has no prime-dependent clauses. -/
def rational_node_splittings : Prop := ∀ d m : ℕ, 3 ≤ d → 11 ≤ m →
  (∃ pts : Finset (EuclideanSpace ℝ (Fin d)), OMA.S_arxiv_2504_17184.IsStiff d m pts) →
  let n := m/2
  let e := m%2
  let H : ℤ := (d : ℤ)+2*n-2+2*e
  (jacobiFacePoly ℚ n e H).Splits ∧ (jacobiFacePoly ℚ n e (2*(e:ℤ)+1-H)).Splits

theorem arithmetic_of_rational_nodes (geom : rational_node_splittings) : H2 := by
  intro d m hd hm ex p hp bound
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨original,reflected⟩ := geom d m hd hm ex
  exact jacobi_arithmetic_certificate hd (n := m/2) (e := m%2) (by omega) bound _ rfl original reflected

end StiffArithmetic
end

noncomputable section
namespace StiffArithmetic
open OMA.R_arxiv_2504_17184_R1

def rational_reciprocal_nodes : Prop := ∀ d m : ℕ, 3 ≤ d → 11 ≤ m →
  (∃ pts : Finset (EuclideanSpace ℝ (Fin d)), OMA.S_arxiv_2504_17184.IsStiff d m pts) →
  let n := m/2
  let e := m%2
  (jacobiFacePoly ℚ n e ((d : ℤ)+2*n-2+2*e)).Splits

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- Every hypothetical stiff design in the target range yields the rational
splitting required by the local prime obstruction. -/
theorem geometry_reciprocal_nodes : rational_reciprocal_nodes := by
  classical
  intro d m hd hm ⟨pts,stiff⟩
  obtain ⟨_,S,w,_,_,card,pos,mass,pearson,_⟩ := stiff_pearson_rule (by omega) stiff
  let n := m/2
  let e := m%2
  let H : ℤ := (d:ℤ)+2*n-2+2*e
  let b : ℚ := (d:ℚ)-1
  let P := nodalPolynomial S
  have he : e ≤ 1 := by dsimp [e]; omega
  have nm : 2*n+e=m := by dsimp [n,e]; omega
  have hb : 1 < b := by
    dsimp [b]
    have lower : (3:ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have realb : (b:ℝ)=(d:ℝ)-1 := by simp [b]
  rw [← realb] at pearson
  have nz (z : ℝ) (hz : z ∈ S) : (w z:ℝ) ≠ 0 := by exact_mod_cast (pos z hz).ne'
  have ode := nodal_jacobi_equation ne pearson nz
  have deg : P.natDegree=m := by simp [P,nodalPolynomial,card]
  have mon : P.Monic := monic_prod_X_sub_C _ _
  change (1-X^2)*P.derivative.derivative =
    C (b:ℝ)*X*P.derivative - C ((S.card:ℝ)*(S.card+(b:ℝ)-1))*P at ode
  rw [card] at ode
  have defect : jacobiDefect (b:ℝ) ((m:ℝ)*(m+(b:ℝ)-1)) P=0 := by
    unfold jacobiDefect
    linear_combination ode
  have par := (jacobi_rational_and_parity hb.le mon deg defect).2.1
  have defect' : jacobiDefect ((d:ℝ)-1)
      ((2*(n:ℝ)+e)*(2*n+e+d-2)) P=0 := by
    have mn : (m:ℝ)=2*n+e := by exact_mod_cast nm.symm
    rw [realb,mn] at defect
    convert defect using 2 <;> ring
  have coeffs := jacobi_nodal_coefficients d n e he defect'
  change (jacobiFacePoly ℚ n e H).Splits
  apply reciprocal_root_descent (P := P) mon.ne_zero (Splits.prod fun z _ => Splits.X_sub_C z)
  · intro z hz
    exact pearson_rational_squares ne hb pos pearson (by simpa [discreteMoment] using mass)
      z (nodal_eval_zero_iff.mp hz)
  · calc
      P = _ := parity_polynomial_expansion he (deg.trans nm.symm) par
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [coeffs r (by simpa using Finset.mem_range.mp hr)]
        congr 2
        simp [H,jacobiFaceCoeff]

theorem stiff_arithmetic_H2 : OMA.R_arxiv_2504_17184_R1.H2 := by
  apply arithmetic_of_rational_nodes
  intro d m hd hm ex
  have h := geometry_reciprocal_nodes d m hd hm ex
  exact ⟨h,jacobi_reflected_splits h⟩

end StiffArithmetic
end

theorem result : OMA.R_arxiv_2504_17184_R1.H2 := StiffArithmetic.stiff_arithmetic_H2

end Child1

namespace Child2

/-!
# A prime certificate in every stiffness order above ten

Source: https://arxiv.org/abs/2504.17184 (Bannai, Kurihara and Nozaki).
Credit: @damred. This proves H3 in @pmaster's merged reduction R1 (#159591).
The divisor and splitting tests, including the 16 small (order, prime)
pairs, come from that reduction. No explicit prime number theorem is needed.

For a large order r, choose m just above r/102. The interval (102m,120m]
is wider than the interval in the paper proof in R1. Within it, the bad
divisor tests lie on at most 4900 rational rays: both candidate divisors
would be proper fractions of p-1 with denominators less than 70.
A log-factorial detector proves there are more than 4900 primes in the
interval. Its coefficients were found by integer linear optimization,
but only a period of 2040 integer values and elementary log inequalities
enter the proof.

For smaller orders we verify a descending chain of prime intervals and
singletons. The 16 exceptions use synthetic division over the prime
field: finding a nonconstant remainder polynomial with no root rules
out splitting. All finite tests run in the kernel.
-/

namespace StiffOrder

open Finset Polynomial
open ArithmeticFunction hiding log id
open Chebyshev

noncomputable section

/-- The sum of log(k) from 1 to n. -/
def L (n : ℕ) : ℝ := ∑ i ∈ range n, Real.log ↑(i+1)

theorem L_eq {n M : ℕ} (h : n ≤ M) :
    L n = ∑ q ∈ Ioc 0 M, Λ q * (↑(n / q) : ℝ) := by
  unfold L
  simp_rw [← ArithmeticFunction.vonMangoldt_sum]
  calc
    _ = ∑ i ∈ range n, ∑ q ∈ Ioc 0 M, if q ∣ i+1 then Λ q else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      congr 1
      ext q
      simp only [Nat.mem_divisors, Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_true,
        mem_filter, mem_Ioc]
      exact ⟨fun hq ↦ ⟨⟨Nat.pos_of_dvd_of_pos hq (by omega),
        (Nat.le_of_dvd (by omega) hq).trans ((mem_range.mp hi).trans_le h)⟩, hq⟩, And.right⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul, mul_comm]

theorem L_approx (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ L n ∧
    L n ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [L]
  | succ n hn ih =>
    have hn0 : (0:ℝ)<n := by exact_mod_cast hn
    have hlog := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    have hlog' := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div (by positivity) hn0.ne'] at hlog
    rw [Real.log_div hn0.ne' (by positivity)] at hlog'
    have hl : L (n+1) = L n + Real.log (↑n+1) := by simp [L,sum_range_succ]
    rw [hl, Nat.cast_succ]
    field_simp at hlog hlog'
    constructor <;> nlinarith [ih.1, ih.2]

/-- The floor-function detector at scale 2040. -/
def W (j : ℕ) : ℤ :=
  (↑(j / 2040) : ℤ) + (↑(j / 408) : ℤ) + (↑(j / 170) : ℤ) - (↑(j / 120) : ℤ) + (↑(j / 102) : ℤ) - (↑(j / 85) : ℤ) + (↑(j / 60) : ℤ) - (↑(j / 51) : ℤ) + (↑(j / 40) : ℤ) - (↑(j / 34) : ℤ) - (↑(j / 20) : ℤ) + (↑(j / 17) : ℤ)

set_option maxHeartbeats 1200000 in
theorem W_period (j : ℕ) : W j = W (j % 2040) := by
  let t := j % 2040
  let a := j / 2040
  have hj : j = t + 2040 * a := (Nat.mod_add_div j 2040).symm
  change W j = W t
  rw [hj]
  unfold W
  omega

theorem W_test (j : Fin 2040) :
    W j ≤ if 17 ≤ j.val ∧ j.val < 20 then 1 else 0 := by
  revert j
  decide +kernel

theorem W_upper (j : ℕ) : W j ≤ 1 := by
  rw [W_period]
  have h := W_test ⟨j%2040, Nat.mod_lt _ (by decide)⟩
  split_ifs at h <;> exact h.trans (by decide)

theorem W_out {j : ℕ} (hj : j < 2040) (h : ¬ (17 ≤ j ∧ j < 20)) : W j ≤ 0 := by
  have h' := W_test ⟨j,hj⟩
  exact h'.trans_eq (if_neg h)

/-- Logarithm of the factorial ratio picked out by W. -/
def E (m : ℕ) : ℝ :=
  L (1 * m) + L (5 * m) + L (12 * m) - L (17 * m) + L (20 * m) - L (24 * m) + L (34 * m) - L (40 * m) + L (51 * m) - L (60 * m) - L (102 * m) + L (120 * m)

theorem coeff_gt :
    27 / 10 < 1 * Real.log 1 + 5 * Real.log 5 + 12 * Real.log 12 - 17 * Real.log 17 + 20 * Real.log 20 - 24 * Real.log 24 + 34 * Real.log 34 - 40 * Real.log 40 + 51 * Real.log 51 - 60 * Real.log 60 - 102 * Real.log 102 + 120 * Real.log 120 := by
  have hs :
      (2:ℝ)^4 * ((17:ℝ)^17 * (24:ℝ)^24 * (40:ℝ)^40 * (60:ℝ)^60 * (102:ℝ)^102) <
      (1:ℝ)^1 * (5:ℝ)^5 * (12:ℝ)^12 * (20:ℝ)^20 * (34:ℝ)^34 * (51:ℝ)^51 * (120:ℝ)^120 := by norm_num
  have h := Real.log_lt_log (by positivity) hs
  simp (disch := positivity) only [Real.log_mul, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,Real.log_two_gt_d9]

set_option maxHeartbeats 1500000 in
theorem E_lower (m : ℕ) (hm : 1 ≤ m) :
    27/10 * (m:ℝ) - 5 * Real.log (120*m) ≤ E m := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have f1 := (L_approx (1*m) (by omega)).1
  have f5 := (L_approx (5*m) (by omega)).1
  have f12 := (L_approx (12*m) (by omega)).1
  have f17 := (L_approx (17*m) (by omega)).2
  have f20 := (L_approx (20*m) (by omega)).1
  have f24 := (L_approx (24*m) (by omega)).2
  have f34 := (L_approx (34*m) (by omega)).1
  have f40 := (L_approx (40*m) (by omega)).2
  have f51 := (L_approx (51*m) (by omega)).1
  have f60 := (L_approx (60*m) (by omega)).2
  have f102 := (L_approx (102*m) (by omega)).2
  have f120 := (L_approx (120*m) (by omega)).1
  have g17 := Real.log_le_log (show 0 < (17:ℝ) * m by positivity) (show (17:ℝ) * m ≤ 120 * m by linarith)
  have g24 := Real.log_le_log (show 0 < (24:ℝ) * m by positivity) (show (24:ℝ) * m ≤ 120 * m by linarith)
  have g40 := Real.log_le_log (show 0 < (40:ℝ) * m by positivity) (show (40:ℝ) * m ≤ 120 * m by linarith)
  have g60 := Real.log_le_log (show 0 < (60:ℝ) * m by positivity) (show (60:ℝ) * m ≤ 120 * m by linarith)
  have g102 := Real.log_le_log (show 0 < (102:ℝ) * m by positivity) (show (102:ℝ) * m ≤ 120 * m by linarith)
  have hi := mul_lt_mul_of_pos_right coeff_gt m0
  unfold E
  push_cast at *
  simp (disch := positivity) only [Real.log_mul] at *
  linarith

theorem floor_scale (m q d k : ℕ) (h : d * k = 2040) :
    (2040*m/q) / d = (k*m) / q := by
  have hd : 0 < d := by
    by_contra! h'
    rw [show d = 0 by omega, zero_mul] at h
    omega
  rw [Nat.div_div_eq_div_mul, mul_comm q, ← h, mul_assoc,
    Nat.mul_div_mul_left _ _ hd]

set_option maxHeartbeats 1800000 in
theorem E_eq (m : ℕ) :
    E m = ∑ q ∈ Ioc 0 (120*m), Λ q * (W (2040*m/q) : ℝ) := by
  unfold E
  rw [L_eq (n:=1*m) (M:=120*m) (by omega),
    L_eq (n:=5*m) (M:=120*m) (by omega),
    L_eq (n:=12*m) (M:=120*m) (by omega),
    L_eq (n:=17*m) (M:=120*m) (by omega),
    L_eq (n:=20*m) (M:=120*m) (by omega),
    L_eq (n:=24*m) (M:=120*m) (by omega),
    L_eq (n:=34*m) (M:=120*m) (by omega),
    L_eq (n:=40*m) (M:=120*m) (by omega),
    L_eq (n:=51*m) (M:=120*m) (by omega),
    L_eq (n:=60*m) (M:=120*m) (by omega),
    L_eq (n:=102*m) (M:=120*m) (by omega),
    L_eq (n:=120*m) (M:=120*m) (by omega)]
  simp only [W,floor_scale m _ 2040 1 (by decide),
    floor_scale m _ 408 5 (by decide),
    floor_scale m _ 170 12 (by decide),
    floor_scale m _ 120 17 (by decide),
    floor_scale m _ 102 20 (by decide),
    floor_scale m _ 85 24 (by decide),
    floor_scale m _ 60 34 (by decide),
    floor_scale m _ 51 40 (by decide),
    floor_scale m _ 40 51 (by decide),
    floor_scale m _ 34 60 (by decide),
    floor_scale m _ 20 102 (by decide),
    floor_scale m _ 17 120 (by decide), Int.cast_add, Int.cast_sub, Int.cast_natCast,
    mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]

theorem W_bound (m q : ℕ) (hq : 0 < q) :
    (W (2040*m/q) : ℝ) ≤ (if q ≤ m then 1 else 0) + (if 102*m < q then 1 else 0) := by
  have w : (W (2040*m/q) : ℝ) ≤ 1 := by exact_mod_cast W_upper _
  by_cases h : q ≤ m
  · rw [if_pos h]
    split <;> linarith
  rw [if_neg h, zero_add]
  split
  · exact w
  next h' =>
    have hj : 2040*m/q < 2040 := by rw [Nat.div_lt_iff_lt_mul hq]; omega
    have hk : 20 ≤ 2040*m/q := by rw [Nat.le_div_iff_mul_le hq]; omega
    exact_mod_cast W_out hj (by omega)

theorem E_upper (m : ℕ) :
    E m ≤ psi m + (psi ↑(120*m) - psi ↑(102*m)) := by
  rw [E_eq]
  calc
    _ ≤ ∑ q ∈ Ioc 0 (120*m), Λ q * ((if q ≤ m then 1 else 0) +
        (if 102*m < q then 1 else 0)) := by
      exact sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
        (W_bound m q (mem_Ioc.mp hq).1) ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by
      simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, ← sum_filter,
        psi, Nat.floor_natCast]
      have f : {q ∈ Ioc 0 (120*m) | q ≤ m} = Ioc 0 m := by
        ext q
        simp only [mem_filter,mem_Ioc]
        omega
      have f' : {q ∈ Ioc 0 (120*m) | 102*m < q} =
          Ioc 0 (120*m) \ Ioc 0 (102*m) := by
        ext q
        simp only [mem_filter,mem_Ioc,mem_sdiff]
        omega
      have sub : Ioc 0 (102*m) ⊆ Ioc 0 (120*m) := by
        intro i hi
        simp only [mem_Ioc] at *
        omega
      rw [f,f', sum_sdiff_eq_sub sub]

def primeBand (m : ℕ) := (Ioc (102*m) (120*m)).filter Nat.Prime

theorem theta_diff (m : ℕ) :
    theta ↑(120*m) - theta ↑(102*m) = ∑ q ∈ primeBand m, Real.log ↑q := by
  have hs : {q ∈ Ioc 0 (102*m) | Nat.Prime q} ⊆ {q ∈ Ioc 0 (120*m) | Nat.Prime q} := by
    intro i hi
    simp only [mem_filter,mem_Ioc] at *
    exact ⟨by omega,hi.2⟩
  unfold theta
  simp only [Nat.floor_natCast]
  rw [← sum_sdiff_eq_sub hs]
  congr 1
  ext q
  simp only [primeBand,mem_sdiff,mem_filter,mem_Ioc]
  grind

theorem bound_sqrt {x : ℝ} (hx : 262144 ≤ x) : 512 ≤ Real.sqrt x := by
  rw [Real.le_sqrt (by norm_num) (by linarith)]
  linarith

theorem log_scale {x : ℝ} (hx : 262144 ≤ x) :
    Real.log (120*x) ≤ Real.sqrt x / 27 := by
  have h := bound_sqrt hx
  have hp : 0 < x := by linarith
  have h₁ : 0 < Real.sqrt x / (2:ℝ)^9 := by positivity
  have h₂ := Real.log_le_sub_one_of_pos h₁
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (by positivity)] at h₂
  have h₃ := Real.log_le_log (show 0 < (120:ℝ) * x by positivity)
    (show (120:ℝ) * x ≤ 2^7 * x by linarith)
  rw [Real.log_mul (show (2:ℝ)^7 ≠ 0 by positivity) hp.ne', Real.log_pow] at h₃
  norm_num only [Nat.cast_ofNat] at h₂ h₃
  linarith only [Real.log_two_lt_d9,h₂,h₃,h]

theorem psi_tail {x : ℝ} (hx : 262144 ≤ x) : psi x ≤ (3/2)*x := by
  have hp : 1 ≤ x := by linarith
  have h := (Real.log_le_log (by linarith : 0 < x)
    (show x ≤ 120*x by linarith)).trans (log_scale hx)
  have h₁ : Real.log 4 ≤ (7:ℝ)/5 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have h₂ := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ x)
  linarith only [Real.sq_sqrt (show 0 ≤ x by linarith),h₂,h₃,psi_le hp,hp]

theorem psi_gap {x : ℝ} (hx : 262144 ≤ x) :
    psi (120*x) - theta (120*x) ≤ (22/27)*x := by
  have hp : 1 ≤ 120*x := by linarith
  have hi : Real.sqrt (120*x) ≤ 11*Real.sqrt x := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith)]⟩
  apply (le_abs_self _).trans ((abs_psi_sub_theta_le_sqrt_mul_log hp).trans ?_)
  have hlog := Real.log_nonneg hp
  have hh := mul_le_mul hi (log_scale hx) hlog (by positivity)
  linarith only [Real.sq_sqrt (show 0 ≤ x by linarith),hh]

theorem opp_cost {x : ℝ} (hx : 262144 ≤ x) :
    4905 * Real.log (120*x) < (27/10)*x - (3/2)*x - (22/27)*x := by
  have h := bound_sqrt hx
  have h' := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg x)
  have eq := Real.sq_sqrt (show 0 ≤ x by linarith)
  linarith only [hx,h,h',eq,log_scale hx]

/-- This lower bound only serves to avoid a bounded number of rational rays. -/
theorem many (m : ℕ) (hm : 262144 ≤ m) : 4900 < (primeBand m).card := by
  by_contra! hh
  have h : (262144 : ℝ) ≤ m := by exact_mod_cast hm
  have hsum : theta ↑(120*m) - theta ↑(102*m) ≤ 4900 * Real.log (120*m) := by
    rw [theta_diff]
    calc
      _ ≤ ∑ _q ∈ primeBand m, Real.log (120*m) := by
        apply sum_le_sum
        intro q hq
        have hn := mem_Ioc.mp (mem_filter.mp hq).1
        exact Real.log_le_log (by exact_mod_cast (show 0<q by omega))
          (by exact_mod_cast hn.2)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (Real.log_nonneg (by linarith))
  have uv := E_upper m
  have vu := E_lower m (by omega)
  have ge : theta ↑(102*m) ≤ psi ↑(102*m) := by
    rw [← sub_nonneg, psi_sub_theta_eq_sum_not_prime]
    exact sum_nonneg fun q _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  push_cast at hsum uv ge
  linarith only [hsum,uv,vu,ge,psi_tail h,psi_gap h,opp_cost h]

/-- The divisibility alternative in the problem, using n, k, p. -/
def Witness (n k p i : ℕ) : Prop :=
  ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬ j ∣ p-1

def rays (n e N : ℕ) :=
  ((range N) ×ˢ (range N)).image fun z =>
    1 + 2 * (2*n+e) * z.1 * z.2 / (z.1*z.2+2*z.1+2*z.2)

theorem ray_count (n e : ℕ) : (rays n e 70).card ≤ 4900 := by
  unfold rays
  apply card_image_le.trans
  rw [card_product,card_range]

theorem div_third {d n p : ℕ} (hn : 2*n < p-1) (_h₁ : 4 ≤ p)
    (hd : d ≤ n) (hw : 2 ≤ d → d ∣ p-1) : 3*d ≤ p-1 := by
  by_cases he : 2 ≤ d
  · obtain ⟨a,ha⟩ := hw he
    have h : 3 ≤ a := by
      by_contra! h'
      have := Nat.mul_le_mul_left d (show a ≤ 2 by omega)
      omega
    rw [ha, mul_comm]
    exact Nat.mul_le_mul_left _ h
  omega

theorem ray_formula {n e p i k N : ℕ} (hN : N = 70)
    (hi : k < i) (hi' : i < n) (hk : 2*(n+k+e) = p-1)
    (hd : n-i ∣ p-1) (he : i-k ∣ p-1)
    (hd' : p-1 < (n-i)*70) (he' : p-1 < (i-k)*70) : p ∈ rays n e N := by
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := he
  have hp : 1 < p := by omega
  have ha₀ : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, mul_zero] at ha
    omega
  have ha' : a < N := by
    rw [hN]
    by_contra! h
    have := Nat.mul_le_mul_left (n-i) h
    omega
  have hb' : b < N := by
    rw [hN]
    by_contra! h
    have := Nat.mul_le_mul_left (i-k) h
    omega
  refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨mem_range.mpr ha',mem_range.mpr hb'⟩,?_⟩
  dsimp only
  have add : p-1 + 2*(n-i) + 2*(i-k) = 2*(2*n+e) := by omega
  have key : 2*(2*n+e)*a*b = (p-1)*(a*b+2*a+2*b) := by
    rw [← add]
    calc
      _ = (p-1)*(a*b) + (i-k)*b*(2*a) + (n-i)*a*(2*b) := by ring
      _ = _ := by rw [← ha,← hb];ring
  rw [key, Nat.mul_div_cancel _ (by positivity)]
  omega

set_option maxHeartbeats 900000 in
theorem band_good {n e m p uB : ℕ} (ub : uB = 70) (hm : 262144 ≤ m)
    (h : m = (2*n+4)/102+1) (he : e ≤ 1)
    (hp : p ∈ primeBand m) (hex : p ∉ rays n e uB) :
    let N := (p-1)/2-e
    let k := N-n
    3 < p ∧ 2*n+2*e-1 < p ∧ 1 ≤ k ∧ 2*n < p-1 ∧ 2*k+3 < n ∧ p < 3*n ∧
      ∀ i : ℕ, i ≤ N → Witness n k p i := by
  intro N k
  obtain ⟨hband,hpr⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hband
  have odd := hpr.odd_of_ne_two (by omega)
  obtain ⟨u,hu⟩ := odd
  have hN : N + e = (p-1)/2 := by unfold N; omega
  have hk : k+n=N := by unfold k;omega
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro i hi
  by_contra hw
  have a₀ : 2 ≤ n-i → n-i ∣ p-1 := fun hd ↦
    Classical.byContradiction fun hh ↦ hw ⟨n-i,hd,by omega,Or.inl (by omega),hh⟩
  have b₀ : 2 ≤ i-k → i-k ∣ p-1 := fun hd ↦
    Classical.byContradiction fun hh ↦ hw ⟨i-k,hd,by omega,Or.inr (by omega),hh⟩
  have ad := div_third (n:=n) (by omega) (by omega) (by omega) a₀
  have bd := div_third (n:=n) (by omega) (by omega) (by omega) b₀
  exact hex (ray_formula (i:=i) (k:=k) (n:=n) (p:=p) (e:=e) ub (by omega) (by omega) (by omega)
    (a₀ (by omega)) (b₀ (by omega)) (by omega) (by omega))

def Good (r p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ 2*(r/2)+2*(r%2)-1 < p ∧
    let N := (p-1)/2-r%2
    let k := N-r/2
    1 ≤ k ∧ 2*(r/2) < p-1 ∧ 2*k+3 < r/2 ∧ p < 3*(r/2) ∧
      (10*(p-1) < 21*(r/2-k) ∨ ∀ i : ℕ, i ≤ N → Witness (r/2) k p i)

theorem large (r : ℕ) (hr : 26738688 ≤ r) : ∃ p, Good r p := by
  let m := (2*(r/2)+4)/102+1
  have hm : 262144 ≤ m := by unfold m;omega
  generalize ub : 70 = uB
  have hlt : (rays (r/2) (r%2) uB).card < (primeBand m).card := by
    rw [← ub]
    exact lt_of_le_of_lt (ray_count (r/2) (r%2)) (many m hm)
  obtain ⟨p,hp,hex⟩ := not_subset.mp (mt card_le_card hlt.not_ge)
  have key := band_good (uB:=uB) ub.symm hm rfl (by omega : r%2 ≤ 1) hp hex
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := key
  exact ⟨p,(mem_filter.mp hp).2,h₁,h₂,h₃,h₄,h₅,h₆,Or.inr h₇⟩

/-- A bounded Boolean check evaluated only on closed data. -/
def allLt (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allLt f n

theorem allLt_ok {f : ℕ → Bool} {n : ℕ}
    (h : allLt f n = true) {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allLt,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|lt
    · exact e.symm ▸ h.1
    exact ih h.2 lt

def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) && allLt (fun i => p % (i+2) != 0) (Nat.sqrt p - 1)

theorem trial_ok {p : ℕ} (h : trial p = true) : p.Prime := by
  rw [trial,Bool.and_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true h.1,?_⟩
  intro d hd hu hdvd
  have bad := allLt_ok h.2 (show d-2 < Nat.sqrt p - 1 by omega)
  simp only [Nat.sub_add_cancel hd,Nat.mod_eq_zero_of_dvd hdvd,bne_self_eq_false] at bad
  contradiction

def obstruction (n k p i : ℕ) : Bool :=
  (decide (2 ≤ n-i) && ((p-1) % (n-i) != 0)) ||
    (decide (2 ≤ i-k) && ((p-1) % (i-k) != 0))

theorem obstruction_ok {n k p i : ℕ} (hi : i ≤ n+k)
    (h : obstruction n k p i = true) : Witness n k p i := by
  simp only [obstruction,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    bne_iff_ne] at h
  rcases h with h|h
  · exact ⟨n-i,h.1,by omega, Or.inl (by omega),fun d ↦ h.2 (Nat.mod_eq_zero_of_dvd d)⟩
  · exact ⟨i-k,h.1,by omega, Or.inr (by omega),fun d ↦ h.2 (Nat.mod_eq_zero_of_dvd d)⟩

/-- A row certifies an entire interval, or a singleton for which the
stronger divisor test succeeds. -/
def row (p a b : ℕ) : Bool :=
  trial p &&
    (decide (33 ≤ a ∧ 41*(p-1) < 42*a ∧ b+4 < p) ||
      (decide (a = b ∧ 3 < p ∧ 2*(a/2)+2*(a%2)-1 < p ∧
        2*(a/2) < p-1 ∧ p < 3*(a/2)) &&
      let N := (p-1)/2-a%2
      let k := N-a/2
      decide (1 ≤ k ∧ 2*k+3 < a/2) && allLt (obstruction (a/2) k p) (N+1)))

theorem row_ok {p a b r : ℕ} (h : row p a b = true) (lo : a ≤ r) (hi : r ≤ b) :
    Good r p := by
  simp only [row,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have hp := trial_ok h.1
  rcases h.2 with hf | hf
  · have hodd := hp.odd_of_ne_two (by omega)
    obtain ⟨u,hu⟩ := hodd
    have h : 10*(p-1) < 21*(r/2 - ((p-1)/2-r%2-r/2)) := by omega
    exact ⟨hp,by omega,by omega,by omega,by omega,by omega,by omega,Or.inl h⟩
  · have e : r = a := by omega
    subst r
    refine ⟨hp,by omega,by omega,by omega,by omega,by omega,by omega,Or.inr ?_⟩
    intro i hi'
    exact obstruction_ok (by omega) (allLt_ok hf.2.2 (Nat.lt_succ_of_le hi'))

def chain (a b : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (b < a)
  | (p,c) :: qs => row p c b && chain a (c-1) qs

theorem chain_ok (a b : ℕ) (qs : List (ℕ × ℕ)) (h : chain a b qs = true)
    {r : ℕ} (lo : a ≤ r) (hi : r ≤ b) : ∃ p, Good r p := by
  induction qs generalizing b with
  | nil =>
    rw [chain,decide_eq_true_eq] at h
    omega
  | cons q qs ih =>
    obtain ⟨p,c⟩ := q
    rw [chain,Bool.and_eq_true] at h
    by_cases hr : c ≤ r
    · exact ⟨p,row_ok h.1 hr hi⟩
    exact ih _ h.2 (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment0 {r : ℕ} (lo : 23703612 ≤ r) (hi : r ≤ 26738687) : ∃ p, Good r p := by
  exact chain_ok 23703612 26738687
    [(26738717,26102080),(26102101,25480622),(25480633,24873951),(24873973,24281735),(24281749,23703612)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment1 {r : ℕ} (lo : 21013016 ≤ r) (hi : r ≤ 23703611) : ∃ p, Good r p := by
  exact chain_ok 21013016 23703611
    [(23703619,23139247),(23139257,22588322),(22588333,22050515),(22050533,21525520),(21525529,21013016)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment2 {r : ℕ} (lo : 18627833 ≤ r) (hi : r ≤ 21013015) : ∃ p, Good r p := by
  exact chain_ok 18627833 21013015
    [(21013021,20512711),(20512717,20024319),(20024327,19547557),(19547573,19082154),(19082171,18627833)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment3 {r : ℕ} (lo : 16120285 ≤ r) (hi : r ≤ 18627832) : ∃ p, Good r p := by
  exact chain_ok 16120285 18627832
    [(18627841,18184321),(18184333,17751372),(17751403,17328750),(17328761,16916171),(16916177,16513410),(16513463,16120285)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment4 {r : ℕ} (lo : 13950260 ≤ r) (hi : r ≤ 16120284) : ∃ p, Good r p := by
  exact chain_ok 13950260 16120284
    [(16120297,15736480),(15736489,15361810),(15361817,14996059),(14996077,14639027),(14639039,14290490),(14290511,13950260)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment5 {r : ℕ} (lo : 11784900 ≤ r) (hi : r ≤ 13950259) : ∃ p, Good r p := by
  exact chain_ok 11784900 13950259
    [(13950269,13618119),(13618123,13293882),(13293887,12977365),(12977369,12668384),(12668399,12366770),(12366779,12072331),
      (12072337,11784900)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment6 {r : ℕ} (lo : 9955718 ≤ r) (hi : r ≤ 11784899) : ∃ p, Good r p := by
  exact chain_ok 9955718 11784899
    [(11784919,11504325),(11504333,11230420),(11230441,10963049),(10963081,10702055),(10702079,10447267),(10447271,10198526),
      (10198541,9955718)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment7 {r : ℕ} (lo : 8210210 ≤ r) (hi : r ≤ 9955717) : ∃ p, Good r p := by
  exact chain_ok 8210210 9955717
    [(9955723,9718682),(9718727,9487328),(9487337,9261448),(9261457,9040946),(9040961,8825700),(8825711,8615575),
      (8615587,8410454),(8410459,8210210)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment8 {r : ℕ} (lo : 6609597 ≤ r) (hi : r ≤ 8210209) : ∃ p, Good r p := by
  exact chain_ok 6609597 8210209
    [(8210239,8014757),(8014777,7823949),(7823969,7637684),(7637711,7455860),(7455893,7278371),(7278377,7105082),
      (7105093,6935924),(6935941,6770799),(6770807,6609597)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment9 {r : ℕ} (lo : 5321119 ≤ r) (hi : r ≤ 6609596) : ∃ p, Good r p := by
  exact chain_ok 5321119 6609596
    [(6609601,6452229),(6452249,6298624),(6298639,6148671),(6148691,6002293),(6002357,5859443),(5859487,5719975),
      (5720017,5583826),(5583833,5450884),(5450903,5321119)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment10 {r : ℕ} (lo : 4082251 ≤ r) (hi : r ≤ 5321118) : ∃ p, Good r p := by
  exact chain_ok 4082251 5321118
    [(5321143,5194449),(5194457,5070779),(5070809,4950075),(4950103,4832243),(4832257,4717203),(4717213,4604898),
      (4604903,4495262),(4495289,4388258),(4388269,4283786),(4283801,4181805),(4181819,4082251)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment11 {r : ℕ} (lo : 3057265 ≤ r) (hi : r ≤ 4082250) : ∃ p, Good r p := by
  exact chain_ok 3057265 4082250
    [(4082257,3985060),(3985067,3890184),(3890189,3797565),(3797597,3707178),(3707189,3618922),(3618929,3532764),
      (3532769,3448655),(3448663,3366552),(3366557,3286400),(3286427,3208178),(3208193,3131807),(3131833,3057265)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment12 {r : ℕ} (lo : 2182007 ≤ r) (hi : r ≤ 3057264) : ∃ p, Good r p := by
  exact chain_ok 2182007 3057264
    [(3057281,2984488),(2984521,2913461),(2913487,2844118),(2844133,2776415),(2776421,2710315),(2710321,2645789),
      (2645809,2582813),(2582837,2521340),(2521361,2461328),(2461337,2402733),(2402747,2345538),(2345543,2289696),
      (2289739,2235221),(2235227,2182007)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment13 {r : ℕ} (lo : 1448800 ≤ r) (hi : r ≤ 2182006) : ∃ p, Good r p := by
  exact chain_ok 1448800 2182006
    [(2182021,2130068),(2130101,2079384),(2079401,2029891),(2029921,1981589),(1981597,1934416),(1934437,1888379),
      (1888399,1843437),(1843447,1799555),(1799563,1756716),(1756747,1714919),(1714931,1674099),(1674107,1634247),
      (1634257,1595346),(1595357,1557372),(1557377,1520296),(1520329,1484130),(1484137,1448800)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment14 {r : ℕ} (lo : 873697 ≤ r) (hi : r ≤ 1448799) : ∃ p, Good r p := by
  exact chain_ok 873697 1448799
    [(1448819,1414323),(1414331,1380656),(1380671,1347797),(1347817,1315726),(1315747,1284419),(1284427,1253845),
      (1253849,1223995),(1224029,1194885),(1194889,1166439),(1166453,1138680),(1138703,1111591),(1111637,1085169),
      (1085179,1059341),(1059349,1034126),(1034147,1009524),(1009531,985494),(985499,962034),(962041,939135),
      (939157,916796),(916831,895001),(895007,873697)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment15 {r : ℕ} (lo : 445231 ≤ r) (hi : r ≤ 873696) : ∃ p, Good r p := by
  exact chain_ok 445231 873696
    [(873707,852904),(852913,832605),(832613,812788),(812807,793454),(793487,774594),(774601,756158),
      (756167,738163),(738173,720597),(720607,703449),(703459,686710),(686723,670372),(670379,654417),
      (654421,638839),(638857,623646),(623653,608804),(608819,594323),(594329,580178),(580183,566369),
      (566387,552901),(552913,539748),(539761,526909),(526913,514367),(514379,502131),(502141,490185),
      (490201,478529),(478571,467176),(467183,456059),(456091,445231)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment16 {r : ℕ} (lo : 162126 ≤ r) (hi : r ≤ 445230) : ∃ p, Good r p := by
  exact chain_ok 162126 445230
    [(445261,434659),(434683,424333),(424339,414235),(414241,404378),(404387,394758),(394787,385387),
      (385391,376215),(376231,367273),(367277,358532),(358541,350004),(350029,341695),(341701,333565),
      (333581,325638),(325643,317889),(317903,310333),(310357,302967),(302971,295757),(295769,288726),
      (288731,281856),(281867,275155),(275159,268607),(268613,262217),(262231,255987),(256019,249923),
      (249943,243992),(244003,238193),(238201,232529),(232549,227012),(227027,221621),(221653,216375),
      (216379,211227),(211231,206201),(206209,201299),(201307,196514),(196519,191840),(191861,187292),
      (187303,182843),(182851,178497),(178501,174251),(174257,170108),(170123,166072),(166081,162126)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment17 {r : ℕ} (lo : 32631 ≤ r) (hi : r ≤ 162125) : ∃ p, Good r p := by
  exact chain_ok 32631 162125
    [(162143,158282),(158293,154524),(154543,150863),(150869,147276),(147283,143776),(143791,140367),
      (140381,137038),(137077,133813),(133831,130644),(130649,127538),(127549,124512),(124529,121564),
      (121571,118676),(118681,115855),(115859,113100),(113111,110417),(110431,107801),(107827,105259),
      (105263,102756),(102761,100314),(100333,97944),(97961,95628),(95633,93356),(93371,91147),
      (91151,88980),(88993,86874),(86923,84853),(84857,82836),(82847,80874),(80897,78970),
      (78977,77096),(77101,75265),(75269,73476),(73483,71733),(71741,70032),(70039,68371),
      (68389,66760),(66791,65200),(65213,63660),(63667,62151),(62171,60690),(60703,59257),
      (59263,57852),(57859,56481),(56489,55144),(55163,53849),(53857,52574),(52579,51327),
      (51341,50118),(50123,48929),(48947,47781),(47791,46653),(46663,45552),(45557,44472),
      (44483,43423),(43427,42393),(42397,41387),(41399,40413),(40423,39460),(39499,38558),
      (38567,37648),(37657,36760),(36767,35891),(35897,35042),(35051,34216),(34231,33416),
      (33427,32631)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment18 {r : ℕ} (lo : 6846 ≤ r) (hi : r ≤ 32630) : ∃ p, Good r p := by
  exact chain_ok 6846 32630
    [(32647,31869),(31873,31114),(31121,30380),(30389,29665),(29669,28962),(28979,28289),
      (28297,27623),(27631,26973),(26981,26338),(26347,25719),(25733,25120),(25127,24528),
      (24533,23948),(23957,23386),(23399,22841),(22853,22308),(22343,21811),(21817,21297),
      (21313,20805),(20809,20313),(20323,19839),(19843,19370),(19379,18917),(18947,18495),
      (18503,18062),(18077,17646),(17657,17236),(17257,16846),(16871,16469),(16477,16084),
      (16091,15707),(15727,15352),(15359,14993),(15013,14655),(14669,14319),(14323,13982),
      (13997,13663),(13669,13343),(13367,13048),(13063,12752),(12757,12453),(12457,12160),
      (12197,11906),(11923,11639),(11657,11379),(11383,11112),(11117,10852),(10859,10600),
      (10607,10354),(10369,10122),(10133,9891),(9901,9665),(9677,9446),(9461,9235),
      (9239,9019),(9029,8814),(8819,8609),(8623,8417),(8423,8222),(8231,8035),
      (8039,7847),(7853,7666),(7673,7490),(7499,7320),(7331,7156),(7177,7006),
      (7013,6846)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment19 {r : ℕ} (lo : 1668 ≤ r) (hi : r ≤ 6845) : ∃ p, Good r p := by
  exact chain_ok 1668 6845
    [(6857,6693),(6701,6541),(6547,6391),(6397,6244),(6257,6108),(6113,5967),
      (5981,5838),(5843,5703),(5711,5575),(5581,5448),(5471,5340),(5347,5219),
      (5227,5102),(5107,4985),(4993,4874),(4889,4772),(4783,4669),(4673,4561),
      (4567,4458),(4463,4356),(4363,4259),(4271,4169),(4177,4077),(4091,3993),
      (4001,3905),(3911,3817),(3821,3730),(3739,3650),(3659,3571),(3581,3495),
      (3499,3415),(3433,3351),(3359,3279),(3299,3220),(3229,3152),(3163,3087),
      (3109,3035),(3041,2968),(2999,2927),(2939,2869),(2879,2810),(2819,2751),
      (2767,2701),(2707,2642),(2647,2584),(2591,2529),(2539,2478),(2503,2443),
      (2447,2388),(2393,2336),(2341,2285),(2293,2238),(2243,2189),(2203,2150),
      (2161,2109),(2113,2062),(2069,2019),(2027,1978),(1987,1939),(1949,1902),
      (1907,1861),(1867,1822),(1831,1787),(1801,1758),(1777,1734),(1741,1699),
      (1709,1668)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment20 {r : ℕ} (lo : 616 ≤ r) (hi : r ≤ 1667) : ∃ p, Good r p := by
  exact chain_ok 616 1667
    [(1693,1652),(1657,1617),(1621,1582),(1597,1559),(1567,1529),(1543,1506),
      (1511,1475),(1481,1445),(1451,1416),(1423,1389),(1399,1365),(1373,1340),
      (1361,1328),(1361,1327),(1361,1326),(1361,1325),(1327,1324),(1327,1323),
      (1327,1295),(1301,1270),(1277,1246),(1259,1229),(1237,1207),(1213,1184),
      (1193,1164),(1171,1143),(1151,1123),(1129,1102),(1109,1082),(1087,1061),
      (1069,1043),(1049,1024),(1031,1006),(1013,988),(997,973),(977,953),
      (967,944),(953,930),(937,914),(919,897),(907,885),(887,884),
      (887,883),(887,865),(877,856),(863,842),(853,832),(839,819),
      (823,803),(809,789),(797,778),(787,768),(773,754),(761,742),
      (751,733),(739,721),(727,709),(719,701),(709,692),(701,684),
      (691,674),(683,666),(673,657),(661,645),(653,637),(641,625),
      (631,616)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment21 {r : ℕ} (lo : 364 ≤ r) (hi : r ≤ 615) : ∃ p, Good r p := by
  exact chain_ok 364 615
    [(619,615),(619,604),(613,598),(607,592),(599,584),(593,578),
      (587,573),(577,563),(569,555),(563,549),(557,543),(547,534),
      (541,528),(541,527),(541,526),(541,525),(541,524),(541,523),
      (541,522),(541,521),(523,520),(523,519),(523,510),(521,508),
      (521,507),(509,506),(509,505),(509,496),(503,491),(499,487),
      (491,479),(487,475),(479,467),(479,466),(479,465),(467,464),
      (467,463),(467,455),(461,450),(457,446),(449,445),(449,438),
      (443,432),(439,428),(433,422),(431,420),(431,419),(421,418),
      (421,417),(421,411),(419,409),(419,408),(419,407),(409,406),
      (409,405),(409,399),(401,398),(401,397),(401,391),(397,387),
      (389,386),(389,385),(389,379),(383,373),(379,370),(373,369),
      (373,364)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment22 {r : ℕ} (lo : 253 ≤ r) (hi : r ≤ 363) : ∃ p, Good r p := by
  exact chain_ok 253 363
    [(367,363),(367,358),(367,357),(359,356),(359,355),(359,350),
      (353,349),(353,344),(349,340),(347,338),(347,337),(347,336),
      (347,335),(337,334),(337,333),(337,329),(331,328),(331,327),
      (331,323),(331,322),(331,321),(331,320),(331,319),(331,318),
      (331,317),(331,316),(331,315),(317,314),(317,313),(317,309),
      (313,305),(311,303),(307,299),(307,298),(307,297),(307,296),
      (307,295),(307,294),(307,293),(307,292),(307,291),(293,290),
      (293,289),(293,286),(293,285),(293,284),(293,283),(293,282),
      (293,281),(283,280),(283,279),(283,276),(281,274),(277,273),
      (277,270),(277,269),(271,268),(271,267),(271,264),(269,262),
      (269,261),(263,260),(263,259),(263,256),(263,255),(257,254),
      (257,253)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment23 {r : ℕ} (lo : 177 ≤ r) (hi : r ≤ 252) : ∃ p, Good r p := by
  exact chain_ok 177 252
    [(257,250),(257,249),(251,248),(251,247),(251,245),(251,244),
      (251,243),(251,242),(251,241),(251,240),(251,239),(241,238),
      (241,237),(241,235),(239,233),(239,232),(239,231),(233,230),
      (233,229),(233,227),(229,226),(229,225),(229,223),(227,221),
      (223,220),(223,219),(223,217),(223,216),(223,215),(223,214),
      (223,213),(223,212),(223,211),(223,210),(223,209),(211,208),
      (211,207),(211,206),(223,205),(211,204),(211,203),(211,202),
      (211,201),(211,200),(211,199),(211,198),(211,197),(199,196),
      (199,195),(199,194),(197,193),(197,192),(197,191),(193,190),
      (193,189),(193,188),(191,187),(191,186),(191,185),(191,184),
      (191,183),(191,182),(191,181),(191,180),(191,179),(181,178),
      (181,177)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment24 {r : ℕ} (lo : 110 ≤ r) (hi : r ≤ 176) : ∃ p, Good r p := by
  exact chain_ok 110 176
    [(181,176),(179,175),(179,174),(179,173),(179,172),(179,171),
      (173,170),(173,169),(173,168),(173,167),(173,166),(173,165),
      (167,164),(167,163),(167,162),(167,161),(163,160),(163,159),
      (163,158),(163,157),(163,156),(163,155),(157,154),(157,153),
      (157,152),(157,151),(157,150),(157,149),(151,148),(151,147),
      (149,146),(149,145),(149,144),(149,143),(149,142),(149,141),
      (149,140),(149,139),(149,138),(149,137),(139,136),(139,135),
      (137,134),(137,133),(137,132),(137,131),(137,130),(137,129),
      (131,128),(131,127),(131,126),(131,125),(127,124),(131,123),
      (127,122),(127,121),(127,120),(131,119),(127,118),(127,117),
      (127,116),(127,115),(131,114),(127,113),(131,112),(131,111),
      (113,110)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment25 {r : ℕ} (lo : 43 ≤ r) (hi : r ≤ 109) : ∃ p, Good r p := by
  exact chain_ok 43 109
    [(113,109),(113,108),(113,107),(109,106),(109,105),(107,104),
      (107,103),(107,102),(107,101),(103,100),(103,99),(101,98),
      (101,97),(101,96),(103,95),(97,94),(97,93),(101,92),
      (97,91),(97,90),(97,89),(101,88),(97,87),(89,86),
      (89,85),(89,84),(89,83),(89,82),(89,81),(83,80),
      (83,79),(83,78),(83,77),(79,76),(79,75),(79,74),
      (79,73),(79,72),(83,71),(73,70),(79,69),(71,68),
      (71,67),(71,66),(71,65),(67,64),(67,63),(67,62),
      (71,61),(67,60),(67,59),(61,58),(71,57),(59,56),
      (59,55),(59,54),(59,53),(59,52),(59,51),(53,50),
      (53,49),(53,48),(53,47),(53,46),(53,45),(47,44),
      (47,43)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment26 {r : ℕ} (lo : 33 ≤ r) (hi : r ≤ 42) : ∃ p, Good r p := by
  exact chain_ok 33 42
    [(47,42),(47,41),(43,40),(43,39),(47,38),(41,37),
      (47,36),(47,35),(47,34),(47,33)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment27 {r : ℕ} (lo : 26 ≤ r) (hi : r ≤ 26) : ∃ p, Good r p := by
  exact chain_ok 26 26
    [(29,26)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment28 {r : ℕ} (lo : 24 ≤ r) (hi : r ≤ 24) : ∃ p, Good r p := by
  exact chain_ok 24 24
    [(29,24)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment29 {r : ℕ} (lo : 17 ≤ r) (hi : r ≤ 20) : ∃ p, Good r p := by
  exact chain_ok 17 20
    [(23,20),(23,19),(23,18),(23,17)]
    (by decide +kernel) lo hi

/-- Descending coefficients over a prime field. -/
def poly (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | u :: l => C (↑u : ZMod p) * X ^ l.length + poly p l

/-- Synthetic division by X-a, with leading term u and remaining coefficients l. -/
def divide (p a : ℕ) (u : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([],u)
  | v :: l =>
    let d := divide p a ((u*a+v)%p) l
    (u :: d.1,d.2)

theorem cast_reduce (p n : ℕ) [NeZero p] :
    ((n % p : ℕ) : ZMod p) = (n : ZMod p) := by
  rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]

theorem divide_spec (p a u : ℕ) [NeZero p] (l : List ℕ) :
    let d := divide p a u l
    d.1.length = l.length ∧
    poly p (u :: l) = (X - C (↑a : ZMod p)) * poly p d.1 + C (↑d.2 : ZMod p) := by
  induction l generalizing u with
  | nil => simp [divide,poly]
  | cons v l ih =>
    obtain ⟨hl,he⟩ := ih ((u*a+v)%p)
    simp only [divide,List.length_cons,hl,poly]
    refine ⟨trivial,?_⟩
    rw [poly,cast_reduce,Nat.cast_add,Nat.cast_mul,map_add,map_mul] at he
    rw [pow_succ]
    linear_combination he

theorem poly_bound (p : ℕ) (l : List ℕ) :
    (poly p l).natDegree ≤ l.length - 1 := by
  induction l with
  | nil => simp [poly]
  | cons u l ih =>
    simp only [poly,List.length_cons,Nat.add_sub_cancel]
    apply natDegree_add_le_of_degree_le
    · exact natDegree_C_mul_X_pow_le _ _
    exact ih.trans (Nat.sub_le ..)

theorem poly_degree {p u : ℕ} [NeZero p] (l : List ℕ) (hlen : 1 ≤ l.length)
    (hu : u % p ≠ 0) : (poly p (u :: l)).degree ≠ 0 := by
  have hn : (u : ZMod p) ≠ 0 := by
    intro h
    exact hu (by rw [← ZMod.val_natCast,h,ZMod.val_zero])
  have hd : (poly p (u :: l)).natDegree = l.length := by
    rw [poly,natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul_X_pow _ _ hn]
    rw [natDegree_C_mul_X_pow _ _ hn]
    exact (poly_bound p l).trans_lt (by omega)
  intro he
  have hzero : (poly p (u :: l)).natDegree = 0 := by
    simp [Polynomial.natDegree,he]
  omega

/-- Search the field in descending order and peel one linear factor, if any. -/
def firstHit (p u : ℕ) (l : List ℕ) : ℕ → Option (List ℕ)
  | 0 => none
  | a+1 =>
    let d := divide p a u l
    if d.2 % p = 0 then some d.1 else firstHit p u l a

theorem hit_ok {p u : ℕ} [Fact p.Prime] {l : List ℕ}
    (hf : (poly p (u :: l)).Splits) (t : ℕ) :
    match firstHit p u l t with
    | some v => (poly p v).Splits
    | none => ∀ a : ℕ, a < t → (poly p (u :: l)).eval (a : ZMod p) ≠ 0 := by
  induction t with
  | zero => simp [firstHit]
  | succ a ih =>
    have hd := (divide_spec p a u l).2
    rw [firstHit]
    by_cases h : (divide p a u l).2 % p = 0
    · rw [if_pos h]
      have h₀ : ((divide p a u l).2 : ZMod p) = 0 := by
        rw [← cast_reduce p (divide p a u l).2,h,Nat.cast_zero]
      rw [h₀,_root_.map_zero,add_zero] at hd
      rw [hd] at hf
      exact splits_X_sub_C_mul_iff.mp hf
    · rw [if_neg h]
      cases he : firstHit p u l a with
      | some v =>
        rw [he] at ih
        exact ih
      | none =>
        rw [he] at ih
        intro b hb
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with e|lt
        · subst b
          simp only [hd,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,zero_add]
          intro h₀
          exact h (by rw [← ZMod.val_natCast,h₀,ZMod.val_zero])
        exact ih b lt

def reject (p : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | t+1, u :: l =>
    match firstHit p u l p with
    | some v => reject p t v
    | none => decide (1 ≤ l.length) && (u % p != 0)
  | _+1, [] => false

theorem reject_ok {p : ℕ} [Fact p.Prime] {t : ℕ} {xs : List ℕ}
    (h : reject p t xs = true) : ¬ (poly p xs).Splits := by
  intro hf
  induction t generalizing xs with
  | zero => simp [reject] at h
  | succ t ih =>
    cases xs with
    | nil => simp [reject] at h
    | cons u l =>
      have hh := hit_ok hf p
      rw [reject] at h
      cases he : firstHit p u l p with
      | some v =>
        rw [he] at h hh
        exact ih h hh
      | none =>
        rw [he] at h hh
        simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
        obtain ⟨x,hx⟩ := hf.exists_eval_eq_zero (poly_degree l h.1 h.2)
        exact hh x.val x.val_lt (by rwa [ZMod.natCast_zmod_val])

def coeffNat (n N p i r : ℕ) : ℕ :=
  ((p-1)^r * n.choose r * i.choose r * (N.choose r)^(p-2)) % p

def coeffs (n N p i : ℕ) := (List.range (n+1)).map (coeffNat n N p i)

theorem poly_range (p n : ℕ) (f : ℕ → ℕ) :
    poly p ((List.range n).map f) =
      ∑ r ∈ range n, C (↑(f r) : ZMod p) * X ^ (n-1-r) := by
  induction n generalizing f with
  | zero => simp [poly]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,poly,List.map_map,ih,
      sum_range_succ',add_comm]
    simp only [List.length_map,List.length_range,Function.comp_apply,
      Nat.add_sub_cancel,Nat.sub_zero,Nat.sub_sub]
    apply congrArg (· + _)
    refine sum_congr rfl fun i hi ↦ ?_
    rw [add_comm 1 i]

def target (n N p i : ℕ) : (ZMod p)[X] :=
  ∑ r ∈ range (n+1), C ((-1 : ZMod p)^r * (n.choose r : ZMod p) *
      (i.choose r : ZMod p) * (N.choose r : ZMod p)^(p-2)) * X^(n-r)

theorem target_eq (n N p i : ℕ) [Fact p.Prime] :
    target n N p i = poly p (coeffs n N p i) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one,zero_sub]
  simp only [target,coeffs,poly_range,coeffNat,cast_reduce,Nat.cast_mul,
    Nat.cast_pow,h,Nat.add_sub_cancel]

def directTest (r p : ℕ) : Bool :=
  let n := r/2
  let N := (p-1)/2-r%2
  trial p && decide (3 < p ∧ 2*n+2*(r%2)-1 < p) &&
    allLt (fun i =>
      (decide (i ≤ N) && obstruction n (N-n) p i) ||
      reject p (n+1) (coeffs n N p i)) p

def Direct (r p : ℕ) : Prop :=
  let n := r/2
  let N := (p-1)/2-r%2
  p.Prime ∧ 3 < p ∧ 2*n+2*(r%2)-1 < p ∧
    ∀ i, i < p → ¬ (target n N p i).Splits ∨ Witness n (N-n) p i

theorem direct_ok {r p : ℕ} (h : directTest r p = true) : Direct r p := by
  simp only [directTest,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp := trial_ok h.1.1
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hp,h.1.2.1,h.1.2.2,?_⟩
  intro i hi
  have b := allLt_ok h.2 hi
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at b
  rcases b with z|z
  · exact Or.inr (obstruction_ok (by omega) z.2)
  · rw [target_eq]
    exact Or.inl (reject_ok z)


set_option maxHeartbeats 3500000 in
theorem direct11 : Direct 11 19 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct12 : Direct 12 29 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct13 : Direct 13 23 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct14 : Direct 14 23 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct15 : Direct 15 53 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct16 : Direct 16 23 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct21 : Direct 21 29 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct22 : Direct 22 29 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct23 : Direct 23 29 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct25 : Direct 25 43 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct27 : Direct 27 41 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct28 : Direct 28 41 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct29 : Direct 29 41 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct30 : Direct 30 41 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct31 : Direct 31 37 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct32 : Direct 32 41 := direct_ok (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem complete (r : ℕ) (hr : 11 ≤ r) :
    (∃ p, Good r p) ∨ (∃ p, Direct r p) := by
  rcases le_or_gt 26738688 r with h|h
  · exact Or.inl (large r h)
  rcases le_or_gt 23703612 r with h₁|h₁
  · exact Or.inl (segment0 h₁ (by omega))
  rcases le_or_gt 21013016 r with h₁|h₁
  · exact Or.inl (segment1 h₁ (by omega))
  rcases le_or_gt 18627833 r with h₁|h₁
  · exact Or.inl (segment2 h₁ (by omega))
  rcases le_or_gt 16120285 r with h₁|h₁
  · exact Or.inl (segment3 h₁ (by omega))
  rcases le_or_gt 13950260 r with h₁|h₁
  · exact Or.inl (segment4 h₁ (by omega))
  rcases le_or_gt 11784900 r with h₁|h₁
  · exact Or.inl (segment5 h₁ (by omega))
  rcases le_or_gt 9955718 r with h₁|h₁
  · exact Or.inl (segment6 h₁ (by omega))
  rcases le_or_gt 8210210 r with h₁|h₁
  · exact Or.inl (segment7 h₁ (by omega))
  rcases le_or_gt 6609597 r with h₁|h₁
  · exact Or.inl (segment8 h₁ (by omega))
  rcases le_or_gt 5321119 r with h₁|h₁
  · exact Or.inl (segment9 h₁ (by omega))
  rcases le_or_gt 4082251 r with h₁|h₁
  · exact Or.inl (segment10 h₁ (by omega))
  rcases le_or_gt 3057265 r with h₁|h₁
  · exact Or.inl (segment11 h₁ (by omega))
  rcases le_or_gt 2182007 r with h₁|h₁
  · exact Or.inl (segment12 h₁ (by omega))
  rcases le_or_gt 1448800 r with h₁|h₁
  · exact Or.inl (segment13 h₁ (by omega))
  rcases le_or_gt 873697 r with h₁|h₁
  · exact Or.inl (segment14 h₁ (by omega))
  rcases le_or_gt 445231 r with h₁|h₁
  · exact Or.inl (segment15 h₁ (by omega))
  rcases le_or_gt 162126 r with h₁|h₁
  · exact Or.inl (segment16 h₁ (by omega))
  rcases le_or_gt 32631 r with h₁|h₁
  · exact Or.inl (segment17 h₁ (by omega))
  rcases le_or_gt 6846 r with h₁|h₁
  · exact Or.inl (segment18 h₁ (by omega))
  rcases le_or_gt 1668 r with h₁|h₁
  · exact Or.inl (segment19 h₁ (by omega))
  rcases le_or_gt 616 r with h₁|h₁
  · exact Or.inl (segment20 h₁ (by omega))
  rcases le_or_gt 364 r with h₁|h₁
  · exact Or.inl (segment21 h₁ (by omega))
  rcases le_or_gt 253 r with h₁|h₁
  · exact Or.inl (segment22 h₁ (by omega))
  rcases le_or_gt 177 r with h₁|h₁
  · exact Or.inl (segment23 h₁ (by omega))
  rcases le_or_gt 110 r with h₁|h₁
  · exact Or.inl (segment24 h₁ (by omega))
  rcases le_or_gt 43 r with h₁|h₁
  · exact Or.inl (segment25 h₁ (by omega))
  rcases le_or_gt 33 r with h₁|h₁
  · exact Or.inl (segment26 h₁ (by omega))
  interval_cases r
  · exact Or.inr ⟨19,direct11⟩
  · exact Or.inr ⟨29,direct12⟩
  · exact Or.inr ⟨23,direct13⟩
  · exact Or.inr ⟨23,direct14⟩
  · exact Or.inr ⟨53,direct15⟩
  · exact Or.inr ⟨23,direct16⟩
  · exact Or.inl (segment29 (by decide) (by decide))
  · exact Or.inl (segment29 (by decide) (by decide))
  · exact Or.inl (segment29 (by decide) (by decide))
  · exact Or.inl (segment29 (by decide) (by decide))
  · exact Or.inr ⟨29,direct21⟩
  · exact Or.inr ⟨29,direct22⟩
  · exact Or.inr ⟨29,direct23⟩
  · exact Or.inl (segment28 (by decide) (by decide))
  · exact Or.inr ⟨43,direct25⟩
  · exact Or.inl (segment27 (by decide) (by decide))
  · exact Or.inr ⟨41,direct27⟩
  · exact Or.inr ⟨41,direct28⟩
  · exact Or.inr ⟨41,direct29⟩
  · exact Or.inr ⟨41,direct30⟩
  · exact Or.inr ⟨37,direct31⟩
  · exact Or.inr ⟨41,direct32⟩

end

end StiffOrder

theorem result : OMA.R_arxiv_2504_17184_R1.H3 := by
  intro r hr n
  rcases StiffOrder.complete r hr with ⟨p,h⟩ | ⟨p,h⟩
  · exact ⟨p,h.1,h.2.1,h.2.2.1,Or.inl h.2.2.2⟩
  · exact ⟨p,h.1,h.2.1,h.2.2.1,Or.inr h.2.2.2⟩

end Child2

namespace Child3


open Polynomial
noncomputable section

namespace StiffArithmetic

variable {K : Type*} [CommRing K]

/-- Polynomial numerator of successive derivatives of a two-factor power. -/
def companion (s l : K[X]) : ℕ → K[X]
  | 0 => 1
  | j+1 => s * derivative (companion s l j) + (l - (j : K[X]) * derivative s) * companion s l j

/-- The usual iterates of formal differentiation. -/
def jet (P : K[X]) : ℕ → K[X]
  | 0 => P
  | j+1 => derivative (jet P j)

theorem companion_derivative (s l : K[X]) (N : K)
    (hs : derivative (derivative s) = 2) (hl : derivative l = C N) (j : ℕ) :
    derivative (companion s l (j+1)) =
      ((j : K[X])+1) * (C N - (j : K[X])) * companion s l j := by
  induction j with
  | zero => simp [companion, hl]
  | succ j ih =>
    change derivative (s * derivative (companion s l (j+1)) +
      (l - ((j+1:ℕ):K[X]) * derivative s) * companion s l (j+1)) = _
    rw [ih]
    simp only [derivative_add, derivative_mul, map_sub, derivative_natCast, derivative_one,
      derivative_C, Nat.cast_add, Nat.cast_one, hl, hs, ih, zero_mul, mul_zero, add_zero, zero_add,
      sub_zero]
    change _ = (((j:K[X])+1)+1) * (C N - ((j:K[X])+1)) *
      (s * derivative (companion s l j) + (l - (j:K[X]) * derivative s) * companion s l j)
    conv_lhs => rw [show companion s l (j+1) = s * derivative (companion s l j) +
      (l - (j:K[X])*derivative s) * companion s l j from rfl]
    ring

/-- Differentiating the affine first-order equation gives all its second-order consequences. -/
theorem jet_equation (s l P : K[X]) (N c : K)
    (hs : derivative (derivative s) = 2) (hl : derivative l = C N)
    (hP : s * derivative P - l*P = C c) (j : ℕ) :
    s * jet P (j+2) = (l - ((j:K[X])+1)*derivative s) * jet P (j+1) +
      (((j:K[X])+1) * (C N-(j:K[X]))) * jet P j := by
  induction j with
  | zero =>
    have h := congrArg (fun T : K[X] => derivative T) hP
    simp only [map_sub, derivative_mul, derivative_C, hl] at h
    simp only [Nat.cast_zero, zero_add, sub_zero, one_mul, jet]
    linear_combination h
  | succ j ih =>
    have h := congrArg (fun T : K[X] => derivative T) ih
    simp only [derivative_add, derivative_mul, map_sub, derivative_natCast, derivative_one,
      derivative_C, hl, hs, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at h
    change s * derivative (jet P (j+2)) = (l - (((j+1:ℕ):K[X])+1)*derivative s) *
      jet P (j+2) + ((((j+1:ℕ):K[X])+1)*(C N-((j+1:ℕ):K[X]))) * jet P (j+1)
    simp only [Nat.cast_add, Nat.cast_one]
    change derivative s * jet P (j+2) + s * derivative (jet P (j+2)) =
      (C N - (j+1:K[X])*2) * jet P (j+1) +
      (l-(j+1:K[X])*derivative s) * jet P (j+2) +
      ((j+1:K[X])*(C N-(j:K[X]))) * jet P (j+1) at h
    linear_combination h

/-- The normalized derivatives have a constant nonzero first-order remainder whenever
the scalar product below is nonzero. -/
def remainderScalar (N : K) : ℕ → K
  | 0 => 1
  | j+1 => -(((j:K)+1) * (N-(j:K))) * remainderScalar N j

theorem jet_remainder (s l P : K[X]) (N c : K)
    (hs : derivative (derivative s) = 2) (hl : derivative l = C N)
    (hP : s * derivative P - l*P = C c) (j : ℕ) :
    (s * companion s l j) * jet P (j+1) - companion s l (j+1) * jet P j =
      C (remainderScalar N j * c) := by
  induction j with
  | zero => simpa [companion, jet, remainderScalar] using hP
  | succ j ih =>
    have hh := jet_equation s l P N c hs hl hP j
    have hr := companion_derivative s l N hs hl j
    change (s * companion s l (j+1)) * jet P (j+2) -
      (s * derivative (companion s l (j+1)) + (l-((j+1:ℕ):K[X])*derivative s)*companion s l (j+1)) *
        jet P (j+1) = _
    rw [hr]
    simp only [remainderScalar, map_mul, map_neg, map_add, map_sub, map_one, C_eq_natCast,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    linear_combination (companion s l (j+1)) * hh -
      (((j:K[X])+1)*(C N-(j:K[X]))) * ih

/-- At a root of the companion the numerator in the first-order equation agrees with the
derivative of its leading polynomial. -/
theorem companion_root {s l : K[X]} {j : ℕ} {a : K}
    (h : (companion s l j).eval a = 0) :
    (companion s l (j+1)).eval a = (derivative (s * companion s l j)).eval a := by
  simp [companion, derivative_mul, h]


/-- Signed coefficients of the expansion at infinity of X^(N-i)(X-1)^i. -/
def signedBinom (i r : ℕ) : K := (-1)^r * (i.choose r : K)

/-- Horner form of the polynomial part of X^(N-i)(X-1)^i. -/
def truncBinom (i : ℕ) : ℕ → K[X]
  | 0 => 1
  | N+1 => X * truncBinom i N + C (signedBinom i (N+1))

theorem signedBinom_step {i r : ℕ} (hr : r ≤ i) :
    ((r:K)+1) * signedBinom i (r+1) = ((r:K) - (i:K)) * signedBinom i r := by
  have h := congrArg (fun t : ℕ => (t:K)) (Nat.choose_succ_right_eq i r)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hr] at h
  simp only [signedBinom, pow_succ]
  linear_combination -((-1:K)^r) * h

theorem truncBinom_equation {i N : ℕ} (hN : N ≤ i) :
    (X*(X-1)) * derivative (truncBinom i N : K[X]) -
      ((N:K[X])*X + ((i:K[X])-(N:K[X]))) * truncBinom i N =
      C (((N:K) - (i:K))*signedBinom i N) := by
  induction N with
  | zero => simp [truncBinom, signedBinom]
  | succ N ih =>
    have h := ih (by omega)
    have hb := congrArg (fun t : K => C t) (signedBinom_step (K:=K) (i:=i) (r:=N) (by omega))
    simp only [map_mul, map_sub, map_add, map_one, C_eq_natCast] at h hb ⊢
    simp only [truncBinom, derivative_add, derivative_mul, derivative_X, derivative_C,
      one_mul, add_zero, Nat.cast_succ]
    linear_combination X * h - X * hb

theorem companion_natDegree_le [Nontrivial K] (s l : K[X]) (hs : s.natDegree ≤ 2)
    (hl : l.natDegree ≤ 1) (j : ℕ) : (companion s l j).natDegree ≤ j := by
  induction j with
  | zero => simp [companion]
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      simpa [companion] using hl
    have ha : (s * derivative (companion s l j)).natDegree ≤ j+1 := by
      have h := natDegree_mul_le (p:=s) (q:=derivative (companion s l j))
      have hd := natDegree_derivative_le (companion s l j)
      omega
    have hv : ((j:K[X])*derivative s).natDegree ≤ 1 := by
      have h := natDegree_mul_le (p:=(j:K[X])) (q:=derivative s)
      rw [natDegree_natCast] at h
      have hd := natDegree_derivative_le s
      omega
    have hm : (l-(j:K[X])*derivative s).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le hl hv)
    have hn : ((l-(j:K[X])*derivative s)*companion s l j).natDegree ≤ j+1 := by
      have h := natDegree_mul_le (p:=l-(j:K[X])*derivative s) (q:=companion s l j)
      omega
    exact (natDegree_add_le _ _).trans (max_le ha hn)

/-- The explicit truncated binomial and its derivatives have the required constant remainder. -/
theorem truncBinom_jet_remainder {i N : ℕ} (hN : N ≤ i) (j : ℕ) :
    let s : K[X] := X*(X-1)
    let l : K[X] := (N:K[X])*X + ((i:K[X])-(N:K[X]))
    let P : K[X] := truncBinom i N
    (s * companion s l j) * jet P (j+1) - companion s l (j+1) * jet P j =
      C (remainderScalar (N:K) j * (((N:K) - (i:K))*signedBinom i N)) := by
  dsimp only
  apply jet_remainder _ _ _ _ _
  · simp [derivative_mul]
    norm_num
  · simp [derivative_mul]
  · exact truncBinom_equation hN

section PositiveCharacteristic

variable {F : Type*} [Field F] {p : ℕ} [CharP F p]

private theorem cast_diff_ne_zero {a b : ℕ} (hab : a < b) (hbp : b < p) :
    (a:F) - (b:F) ≠ 0 := by
  intro hz
  exact hab.ne (CharP.natCast_injOn_Iio F p (lt_trans hab hbp) hbp (sub_eq_zero.mp hz))

private theorem stepScalar_ne_zero {N j : ℕ} (hj : j < N) (hN : N < p) :
    (((j:F)+1)*((N:F)-(j:F))) ≠ 0 := by
  apply mul_ne_zero
  · rw [← Nat.cast_succ]
    exact (CharP.cast_eq_zero_iff F p (j+1)).not.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))
  · intro hh
    exact cast_diff_ne_zero (F:=F) hj hN (sub_eq_zero.mpr (sub_eq_zero.mp hh).symm)

theorem remainderScalar_ne_zero {N j : ℕ} (hj : j ≤ N) (hN : N < p) :
    remainderScalar (N:F) j ≠ 0 := by
  induction j with
  | zero => simp [remainderScalar]
  | succ j ih =>
    exact mul_ne_zero (neg_ne_zero.mpr (stepScalar_ne_zero (by omega) hN)) (ih (by omega))

theorem signedBinom_ne_zero {i N : ℕ} (hNi : N ≤ i) (hip : i < p) :
    (signedBinom i N : F) ≠ 0 := by
  induction N with
  | zero => simp [signedBinom]
  | succ N ih =>
    intro hz
    have h := signedBinom_step (K:=F) (i:=i) (r:=N) (by omega)
    rw [hz, mul_zero] at h
    exact mul_ne_zero (cast_diff_ne_zero (by omega) hip) (ih (by omega)) h.symm

theorem genericScalar_ne_zero {i N j : ℕ} (hNi : N < i) (hip : i < p) (hj : j ≤ N) :
    (remainderScalar (N:F) j * (((N:F)-(i:F))*signedBinom i N)) ≠ 0 :=
  mul_ne_zero (remainderScalar_ne_zero hj (lt_trans hNi hip))
    (mul_ne_zero (cast_diff_ne_zero hNi hip) (signedBinom_ne_zero hNi.le hip))

theorem companion_ne_zero {N j : ℕ} (s l : F[X]) (hs : derivative (derivative s) = 2)
    (hl : derivative l = C (N:F)) (hN : N < p) (hj : j ≤ N) :
    companion s l j ≠ 0 := by
  induction j with
  | zero => simp [companion]
  | succ j ih =>
    intro hz
    have hd := companion_derivative s l (N:F) hs hl j
    rw [hz, derivative_zero] at hd
    have hn : (C (((j:F)+1)*((N:F)-(j:F))) : F[X]) ≠ 0 :=
      C_ne_zero.mpr (stepScalar_ne_zero (by omega) hN)
    simp only [map_mul, map_sub, map_add, map_one, C_eq_natCast] at hn
    exact mul_ne_zero hn (ih (by omega)) hd.symm

/-- Positive companion index gives an algebraic root with the two local values used by
the finite-field obstruction. This theorem can be applied in an algebraic closure. -/
theorem generic_eval_witness [IsAlgClosed F] {i N j : ℕ}
    (hNi : N < i) (hip : i < p) (hpos : 0 < j) (hj : j ≤ N) :
    let s : F[X] := X*(X-1)
    let l : F[X] := (N:F[X])*X + ((i:F[X])-(N:F[X]))
    let A := s * companion s l j
    let B := companion s l (j+1)
    ∃ a : F, A.eval a = 0 ∧ B.eval a = (derivative A).eval a ∧ B.eval a ≠ 0 := by
  let s : F[X] := X*(X-1)
  let l : F[X] := (N:F[X])*X + ((i:F[X])-(N:F[X]))
  have hs : derivative (derivative s) = 2 := by simp [s, derivative_mul]; norm_num
  have hl : derivative l = C (N:F) := by simp [l, derivative_mul]
  have hd : derivative (companion s l j) ≠ 0 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [companion_derivative s l (N:F) hs hl t]
    have hn : (C (((t:F)+1)*((N:F)-(t:F))) : F[X]) ≠ 0 :=
      C_ne_zero.mpr (stepScalar_ne_zero (by omega) (lt_trans hNi hip))
    simp only [map_mul, map_sub, map_add, map_one, C_eq_natCast] at hn
    exact mul_ne_zero hn (companion_ne_zero s l hs hl (lt_trans hNi hip) (by omega))
  have hdeg : (companion s l j).degree ≠ 0 := fun he =>
    hd (derivative_of_natDegree_zero (natDegree_eq_zero_iff_degree_le_zero.mpr he.le))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (companion s l j) hdeg
  change (companion s l j).eval a = 0 at ha
  refine ⟨a, by simp [s,l] at ha ⊢; exact Or.inr ha, companion_root ha, ?_⟩
  intro hzero
  have hrem := congrArg (fun T : F[X] => T.eval a)
    (truncBinom_jet_remainder (K:=F) hNi.le j)
  change ((s * companion s l j) * jet (truncBinom i N) (j+1) -
    companion s l (j+1) * jet (truncBinom i N) j).eval a = _ at hrem
  change (companion s l (j+1)).eval a = 0 at hzero
  simp only [eval_sub, eval_mul, eval_C, ha, hzero, mul_zero, zero_mul, sub_zero] at hrem
  exact genericScalar_ne_zero hNi hip hj hrem.symm


/-- A nonconstant common divisor of A and A'-B detects the obstruction over the base field. -/
theorem divisor_pole_obstruction (A B R f g : F[X]) (c : F) (hc : c ≠ 0)
    (h6 : (6:F) ≠ 0) (hr : R.natDegree ≠ 0) (hRA : R ∣ A) (hRB : R ∣ derivative A-B)
    (ode : A*g-B*f = C c) : ¬ A ∣ (2*B+derivative A)*(B+derivative A) := by
  obtain ⟨s,hs⟩ := hRA
  obtain ⟨v,hv⟩ := hRB
  rintro ⟨u,hu⟩
  have dA : derivative A = B + R*v := by linear_combination hv
  rw [dA,hs] at hu
  have rel : 6*B^2 = R*(s*u-5*B*v-R*v^2) := by linear_combination hu
  have divis : R ∣ C (6*c^2) := by
    refine ⟨6*R*(s*g)^2-12*s*g*B*f+(s*u-5*B*v-R*v^2)*f^2, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← ode, hs]
    linear_combination (f^2)*rel
  have hd := natDegree_le_of_dvd divis (C_ne_zero.mpr (mul_ne_zero h6 (pow_ne_zero 2 hc)))
  rw [natDegree_C] at hd
  exact hr (Nat.eq_zero_of_le_zero hd)

theorem companion_dvd_difference (s l : F[X]) (j : ℕ) :
    companion s l j ∣ derivative (s*companion s l j)-companion s l (j+1) := by
  refine ⟨((j:F[X])+1)*derivative s-l, ?_⟩
  change derivative (s*companion s l j) -
    (s*derivative (companion s l j)+(l-(j:F[X])*derivative s)*companion s l j) = _
  rw [derivative_mul]
  ring

theorem companion_natDegree_eq {N j : ℕ} (s l : F[X])
    (hds : derivative (derivative s) = 2) (hdl : derivative l = C (N:F))
    (hs : s.natDegree ≤ 2) (hl : l.natDegree ≤ 1) (hNp : N < p) (hj : j ≤ N) :
    (companion s l j).natDegree = j := by
  induction j with
  | zero => simp [companion]
  | succ j ih =>
    have hn := stepScalar_ne_zero (F:=F) (j:=j) (by omega) hNp
    have hh : derivative (companion s l (j+1)) =
        C (((j:F)+1)*((N:F)-(j:F))) * companion s l j := by
      simpa only [map_mul,map_sub,map_add,map_one,C_eq_natCast] using
        companion_derivative s l (N:F) hds hdl j
    have dh : (derivative (companion s l (j+1))).natDegree = j := by
      rw [hh,natDegree_C_mul hn,ih (by omega)]
    have hpos : (companion s l (j+1)).natDegree ≠ 0 := by
      intro hz
      have t := derivative_of_natDegree_zero hz
      rw [hh] at t
      exact mul_ne_zero (C_ne_zero.mpr hn) (companion_ne_zero s l hds hdl hNp (by omega)) t
    have upper := companion_natDegree_le s l hs hl (j+1)
    have lower := natDegree_derivative_le (companion s l (j+1))
    omega

theorem truncBinom_natDegree (i N : ℕ) :
    (truncBinom i N : F[X]) ≠ 0 ∧ (truncBinom i N : F[X]).natDegree = N := by
  induction N with
  | zero => simp [truncBinom]
  | succ N ih =>
    have hh : (X*(truncBinom i N : F[X])).natDegree = N+1 := by
      rw [natDegree_mul X_ne_zero ih.1,natDegree_X,ih.2]
      omega
    have d : (truncBinom i (N+1) : F[X]).natDegree = N+1 := by
      change (_+C _).natDegree = _
      rw [natDegree_add_eq_left_of_natDegree_lt,hh]
      rw [natDegree_C,hh]
      omega
    exact ⟨fun hz => by rw [hz,natDegree_zero] at d; omega,d⟩

theorem jet_natDegree_of_lt {P : F[X]} {N j : ℕ} (hP : P.natDegree = N)
    (hNp : N < p) (hj : j ≤ N) : (jet P j).natDegree = N-j := by
  induction j with
  | zero => simpa [jet] using hP
  | succ j ih =>
    let Q := jet P j
    have hd : Q.natDegree = N-j := ih (by omega)
    have hp : 0 < Q.natDegree := by omega
    have he : Q.natDegree-1+1 = Q.natDegree := by omega
    have hn : (Q.natDegree:F) ≠ 0 :=
      (CharP.cast_eq_zero_iff F p _).not.mpr (Nat.not_dvd_of_pos_of_lt hp (by omega))
    have hc : (derivative Q).coeff (Q.natDegree-1) ≠ 0 := by
      rw [coeff_derivative, he, ← Nat.cast_add_one, he, coeff_natDegree]
      apply mul_ne_zero (leadingCoeff_ne_zero.mpr _) hn
      intro hz
      simp [hz] at hp
    have hl := le_natDegree_of_ne_zero hc
    have hu := natDegree_derivative_le Q
    change (derivative Q).natDegree = _
    omega

/-- Concrete polynomial data for the generic prime obstruction. The input polynomial is
the unnormalized derivative of the truncation, a nonzero scalar multiple of the node polynomial. -/
theorem generic_polynomial_data {i N j : ℕ} (hNi : N < i) (hip : i < p)
    (hpos : 0 < j) (hj : j+1 ≤ N) (hsmall : 2*j+3 < N-j) :
    let f := jet (truncBinom i N : F[X]) j
    f.natDegree = N-j ∧ f ≠ 0 ∧
    ∃ (A B R : F[X]) (c : F), c ≠ 0 ∧ A ≠ 0 ∧
      A.natDegree+B.natDegree < f.natDegree ∧ (derivative A).natDegree ≤ B.natDegree ∧
      A*derivative f-B*f = C c ∧ R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B := by
  let s : F[X] := X*(X-1)
  let l : F[X] := (N:F[X])*X + ((i:F[X])-(N:F[X]))
  let f := jet (truncBinom i N : F[X]) j
  have hs : derivative (derivative s) = 2 := by simp [s, derivative_mul]; norm_num
  have hl : derivative l = C (N:F) := by simp [l, derivative_mul]
  have hns : s.natDegree ≤ 2 := by
    dsimp [s]
    compute_degree
  have hnl : l.natDegree ≤ 1 := by
    dsimp [l]
    compute_degree
  have hn := lt_trans hNi hip
  have dr := companion_natDegree_eq s l hs hl hns hnl hn (j:=j) (by omega)
  have db := companion_natDegree_eq s l hs hl hns hnl hn hj
  have df : f.natDegree = N-j := jet_natDegree_of_lt (truncBinom_natDegree i N).2 hn (by omega)
  refine ⟨df, fun hz => by change f=0 at hz; rw [hz,natDegree_zero] at df; omega, ?_⟩
  refine ⟨s*companion s l j, companion s l (j+1), companion s l j, _,
    genericScalar_ne_zero hNi hip (by omega : j ≤ N), ?_, ?_, ?_,
    truncBinom_jet_remainder hNi.le j, by omega, dvd_mul_left _ _, companion_dvd_difference _ _ _⟩
  · apply mul_ne_zero
    · exact mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1:F))
    · exact companion_ne_zero s l hs hl hn (by omega)
  · have ds := natDegree_mul_le (p:=s) (q:=companion s l j)
    change _ < f.natDegree
    omega
  · have ds := natDegree_mul_le (p:=s) (q:=companion s l j)
    have dd := natDegree_derivative_le (s*companion s l j)
    omega
end PositiveCharacteristic

theorem truncBinom_coeff {i N r : ℕ} (hr : r ≤ N) :
    (truncBinom i N : K[X]).coeff (N-r) = signedBinom i r := by
  induction N with
  | zero =>
    obtain rfl : r=0 := by omega
    simp [truncBinom,signedBinom]
  | succ N ih =>
    by_cases hb : r ≤ N
    · have he : N+1-r = (N-r)+1 := by omega
      simp [truncBinom,he,coeff_X_mul,ih hb]
    · obtain rfl : r=N+1 := by omega
      simp [truncBinom]

theorem jet_eq_iterate (P : K[X]) (j : ℕ) : jet P j = derivative^[j] P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [jet,Function.iterate_succ_apply',ih]

theorem descFactorial_choose_swap (N j r : ℕ) :
    (N-r).descFactorial j * N.choose r = N.descFactorial j * (N-j).choose r := by
  have hr := Nat.choose_mul (n:=N) (k:=r+j) (s:=r) (by omega)
  have hj := Nat.choose_mul (n:=N) (k:=r+j) (s:=j) (by omega)
  rw [Nat.choose_symm_add (a:=r) (b:=j)] at hr
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hr hj
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  nlinarith only [congrArg (fun x : ℕ => j.factorial*x) (hr.symm.trans hj)]

theorem jet_coeff_cross {i N j r : ℕ} (hj : j ≤ N) (hr : r ≤ N-j) :
    (jet (truncBinom i N : K[X]) j).coeff (N-j-r) * (N.choose r:K) =
      (N.descFactorial j:K) * signedBinom i r * ((N-j).choose r:K) := by
  rw [jet_eq_iterate,coeff_iterate_derivative,show N-j-r+j=N-r by omega,truncBinom_coeff (by omega),
    nsmul_eq_mul]
  have h := congrArg (fun x : ℕ => (x:K)) (descFactorial_choose_swap N j r)
  simp only [Nat.cast_mul] at h
  linear_combination signedBinom i r * h

/-- Polynomial used in the public reduction, including its Fermat-power inverse. -/
def nodePolynomial (p n N i : ℕ) : (ZMod p)[X] :=
  ∑ r ∈ Finset.range (n+1), C ((-1:ZMod p)^r * (n.choose r:ZMod p) * (i.choose r:ZMod p) *
      (N.choose r:ZMod p)^(p-2)) * X^(n-r)

theorem nodePolynomial_coeff {p n N i r : ℕ} (hr : r ≤ n) :
    (nodePolynomial p n N i).coeff (n-r) =
      (-1:ZMod p)^r * (n.choose r:ZMod p) * (i.choose r:ZMod p) * (N.choose r:ZMod p)^(p-2) := by
  classical
  simp only [nodePolynomial,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b hb hbr
    have hb' := Finset.mem_range.mp hb
    simp [show n-r ≠ n-b by omega]
  · simp [Finset.mem_range,hr]

theorem nodePolynomial_coeff_gt {p n N i t : ℕ} (ht : n < t) :
    (nodePolynomial p n N i).coeff t = 0 := by
  classical
  simp only [nodePolynomial,finsetSum_coeff,coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro b _
  simp [show t ≠ n-b by omega]

theorem jet_eq_scaled_node {p i N j : ℕ} [Fact p.Prime] (hNp : N < p) (hj : j ≤ N) :
    jet (truncBinom i N : (ZMod p)[X]) j =
      C (N.descFactorial j : ZMod p) * nodePolynomial p (N-j) N i := by
  ext t
  rw [coeff_C_mul]
  by_cases ht : t ≤ N-j
  · let r := N-j-t
    have hr : r ≤ N-j := by dsimp [r]; omega
    have he : N-j-r=t := by dsimp [r]; omega
    rw [← he,nodePolynomial_coeff hr]
    have h := jet_coeff_cross (K:=ZMod p) (i:=i) hj hr
    have hn : (N.choose r : ZMod p) ≠ 0 := by
      have hh := signedBinom_ne_zero (F:=ZMod p) (by omega : r ≤ N) hNp
      exact right_ne_zero_of_mul hh
    have hp : p.Prime := Fact.out
    have hinv : (N.choose r:ZMod p)*(N.choose r:ZMod p)^(p-2) = 1 := by
      rw [← pow_succ',show p-2+1=p-1 by have := hp.two_le; omega]
      exact ZMod.pow_card_sub_one_eq_one hn
    simp only [signedBinom] at h
    linear_combination (N.choose r:ZMod p)^(p-2)*h -
      (jet (truncBinom i N : (ZMod p)[X]) j).coeff (N-j-r)*hinv
  · have hd := jet_natDegree_of_lt (F:=ZMod p) (truncBinom_natDegree i N).2 hNp hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega),nodePolynomial_coeff_gt (by omega),mul_zero]

theorem node_polynomial_data {p i N j : ℕ} [Fact p.Prime] (hNi : N < i) (hip : i < p)
    (hpos : 0 < j) (hj : j+1 ≤ N) (hsmall : 2*j+3 < N-j) :
    let f := nodePolynomial p (N-j) N i
    ∃ (A B R : (ZMod p)[X]) (c : ZMod p), c ≠ 0 ∧ A ≠ 0 ∧ f.natDegree=N-j ∧
      A.natDegree+B.natDegree < N-j ∧ (derivative A).natDegree ≤ B.natDegree ∧
      A*derivative f-B*f=C c ∧ R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B := by
  let f := nodePolynomial p (N-j) N i
  let z : ZMod p := N.descFactorial j
  have hscale : jet (truncBinom i N : (ZMod p)[X]) j = C z*f :=
    jet_eq_scaled_node (lt_trans hNi hip) (by omega)
  obtain ⟨hd, hne, A, B, R, c, hc, hA, hsum, hdA, heq, hR, hRA, hRB⟩ :=
    generic_polynomial_data (F:=ZMod p) hNi hip hpos hj hsmall
  have hz : z ≠ 0 := by
    intro h
    apply hne
    rw [hscale,h,map_zero,zero_mul]
  have hd' : f.natDegree = N-j := by simpa only [hscale,natDegree_C_mul hz] using hd
  refine ⟨A,B,R,c/z,div_ne_zero hc hz,hA,hd',by simpa only [hd] using hsum,hdA,?_,hR,hRA,hRB⟩
  rw [hscale,derivative_C_mul] at heq
  change A*derivative f-B*f = C (c/z)
  apply mul_left_cancel₀ (C_ne_zero.mpr hz)
  have hc' : C z*C (c/z) = C c := by rw [← C_mul,mul_div_cancel₀ c hz]
  rw [hc']
  linear_combination heq

/-- The fourth bridge in the proposed reduction, on its literal Fermat-normalized polynomial. -/
theorem normalized_H4 (m p : ℕ) (_hm : 11 ≤ m) (hp : p.Prime) (_hp3 : 3 < p) :
    let n := m/2
    let N := (p-1)/2-m%2
    let k := N-n
    let f : ℕ → (ZMod p)[X] := fun i => nodePolynomial p n N i
    1 ≤ k → 2*k+3 < n → ∀ i : ℕ, N < i → i < p →
    ∃ (A B R : (ZMod p)[X]) (c : ZMod p), c ≠ 0 ∧ A ≠ 0 ∧ (f i).natDegree=n ∧
      A.natDegree+B.natDegree < n ∧ (derivative A).natDegree ≤ B.natDegree ∧
      A*derivative (f i)-B*(f i)=C c ∧ R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B := by
  let : Fact p.Prime := ⟨hp⟩
  dsimp only
  intro hk hsmall i hNi hip
  let n := m/2
  let N := (p-1)/2-m%2
  let k := N-n
  change 1 ≤ k at hk
  change 2*k+3 < n at hsmall
  change N < i at hNi
  have hkn : k = N-n := rfl
  have e : N-k=n := by omega
  simpa only [e] using node_polynomial_data (p:=p) hNi hip (j:=k) hk (by omega) (by omega)
end StiffArithmetic










theorem result : OMA.R_arxiv_2504_17184_R1.H4 := StiffArithmetic.normalized_H4

end
end Child3

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_17184.main :=
  OMA.R_arxiv_2504_17184_R1.main Child0.result Child1.result Child2.result Child3.result
