import FormalConjectures.GreensOpenProblems.«82»
/-!
# Computing the least number of zeros of an n-term cosine sum

For each positive n, the following two-sided algorithm gives the exact answer
and an effective bound on the height of an attaining set.

1. At stage s = 0,1,2,... test the integers k from 0 through s by lowerCheck.
   Let f be the largest successful k, with 0 as the default.
2. In the box of n distinct integers of absolute value at most s, use
   upperCheck to ask whether some tuple has at most f zeros. If so, return f.

See floorAt, Stops, termination, heightBound, answerAt, attained and stationary.
The first successful stage bounds the absolute values in a minimizing tuple.
The lower tests are the essential part. They work uniformly over all integer
frequencies, including 0 and pairs of opposite signs. The lower bound at
stage s is monotone in s and is exact at every stage after termination.

## How to decide a stage

The arithmetic primitives needed are the standard decision procedures for
Presburger arithmetic and for the first-order theory of real closed fields.
The definitions use the mathematical semantics of these primitives. Lean
proves the reductions, termination and correctness. The file does not
implement either general decision procedure or give a practical complexity
bound. In particular it gives no sharp asymptotic for the answer.

* An angle of period one has coordinate E(t) on the complex unit circle.
  circleCount tests for k distinct circle points with a specified property.
  In real and imaginary coordinates this uses only polynomial conditions.
  Negative powers use conjugation. upper_iff and gate_count reduce the two
  sorts of cardinality comparisons to this test.
* In lowerCheck enumerate d≤n and all integer rows of total absolute size
  at most s. They express the n frequencies as affine functions of m in
  d integer parameters. For each such chart use either gateCheck, where
  the signs must obey Generic, or pathCheck, which recurses to depth at
  most d. Each choice of Chart in that recursion has size at most s.
* In gateCheck, after B,c≤s are fixed, enumerate u in the finite residue
  box of side Q = (B!)^(k+c+states A). Resolve every unequal pair modulo
  p^(k+c+states A) for each prime p≤B. For the u passing Full, test k
  distinct points in the union of the common fibers with the Q-torsion
  zeros. The only dependence here on the unbounded variable w is through
  Same c u w, a fixed-modulus linear congruence.
* In boxCheck the two integers N,M are bounded by s. GridSize is a rational
  inequality. The center j in arcWindow is integral of sup norm at most s.
  arcWindow is a polynomial test with bounded integer choices. Each lifted
  angle consists of a unit complex number and its integral turn count.
  valid, validP and validS bound these integers by s, 2s or 3s. The order
  on a single turn is computed by two semicircles and a determinant sign.
  Addition uses multiplication of circle coordinates with a carry detected
  by before. The lemmas through arcWindow_iff justify all these bounds and
  comparisons. Uniqueness in arcSlice is among valid candidates.
* Once these finite and real algebraic tests are evaluated, integerCone
  uses positiveSystem with fixed slopes and affine integer intercepts.
  Thus all unbounded integer variables, including the outer frequency tuple,
  are subject only to linear comparisons, equalities, and congruences.
  Presburger decidability applies to this remaining coverage question.

## Why the lower tests are complete

Suppose there is a true lower bound k but no finite stage certifies it.
Choose an uncovered tuple at each stage and pass to an ultrafilter.
Remove fixed affine relations until every nonzero integral affine form
is eventually nonvanishing. Normalize the slopes and choose an integral
direction respecting all equalities of limiting speeds. Split off this
direction as the last parameter. The torus sum is now a Laurent polynomial
on the last circle with coefficients depending on the base point.

At full degree and maximal distinct-root count, every unit root persists
locally as a unique branch, by reflection of the polynomial for the squared
modulus. A divided-difference determinant for the logarithmic derivative
detects maximal rank even at repeated roots. Independence of exponentials
excludes motion along the branch in the separated limiting direction.
A small perturbation now gives a robust crossing box. Discrete Fourier
sampling of a binomial kernel forces visits in k disjoint time ranges
under the explicit short-relation and GridSize tests. This gives pathCheck.

In the absence of such a crossing, only finitely many angles on a generic
base line have any roots. Project the identically vanishing fibers by
summing squares of the grouped coefficients. This remains a positive
integral Fourier sum. Induction treats its roots. For all other fibers
we can exclude non-torsion roots by avoiding finitely many last slopes.
A large prime dividing the order of a remaining root must divide one
of finitely many nonzero determinants. The Chinese remainder theorem
allows us to avoid the corresponding classes while preserving prescribed
small-prime congruences. See choose_last and Quiet.sparse.

Finally the small primes require only the finite gateCheck. A simultaneous
carry vector for the exponent differences permits deletion of a repeated
block of p-adic digits. Cyclotomic conjugation and lifting ensure that a
large-order root created by shortening would already force many roots
before shortening. Gate.sound, Sparse.gate and Family.complete finish the
argument without any bound in advance on the original coefficients.

## Background

The imported Formal Conjectures statement cites Bedert and Juškevičius
with Sahasrabudhe for asymptotic bounds. The earlier desk notes of
@Ico-NLE on Green82.green_82 explain per-polynomial Chebyshev and Sturm
counts and give small examples. Here the uniform lower certificates supply
termination over the unbounded family. The Lean argument below is independent
of those examples and uses no asymptotic estimates for cosine sums.
-/

/-
# Trigonometric polynomials and their restrictions
-/
namespace Frequency
noncomputable section
open scoped ComplexConjugate
open Polynomial

def E (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * (2 * Real.pi * Complex.I))

theorem E_ne (t : ℝ) : E t ≠ 0 := Complex.exp_ne_zero _

theorem E_real (t : ℝ) : E t = Complex.exp (((2*Real.pi*t:ℝ):ℂ) * Complex.I) := by
  unfold E
  push_cast
  congr 1
  ring

theorem E_con (t : ℝ) : conj (E t) = E (-t) := by
  rw [E_real,E_real,Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Real.cos_neg,
    Real.sin_neg,Complex.ofReal_neg,neg_mul]

theorem E_norm (t : ℝ) : ‖E t‖ = 1 := E_real t ▸ Complex.norm_exp_ofReal_mul_I _

theorem E_cont : Continuous E := by unfold E; fun_prop

theorem E_zmul (a : ℤ) (t : ℝ) : E (a*t) = E t ^ a := by
  unfold E
  push_cast
  rw [mul_assoc,Complex.exp_int_mul]

theorem E_nmul (a : ℕ) (t : ℝ) : E (a*t) = E t ^ a := by
  simpa using E_zmul (a:ℤ) t

theorem E_add (s t : ℝ) : E (s+t) = E s * E t := by
  unfold E
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]

theorem E_int (n : ℤ) : E n = 1 := by
  unfold E
  push_cast
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem E_zero : E 0 = 1 := by simpa using E_int 0

theorem E_eq (s t : ℝ) : E s = E t ↔ ∃ k : ℤ, s = t + k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨k,Complex.ofReal_injective ?_⟩
    apply mul_right_cancel₀ (show (2 * Real.pi * Complex.I : ℂ) ≠ 0 by
      exact mul_ne_zero (by exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
    rw [Complex.ofReal_add,Complex.ofReal_intCast,add_mul]
    exact hk
  · rintro ⟨k,rfl⟩
    rw [E_add,E_int,mul_one]

def unitInterval := Set.Ico (0:ℝ) 1

theorem E_inj : Set.InjOn E unitInterval := by
  intro x hx y hy h
  obtain ⟨k,hk⟩ := (E_eq x y).mp h
  have h₁ : (-1 : ℤ) < k := by
    exact_mod_cast (show (-1:ℝ) < k by linarith [hx.1,hy.2])
  have h₂ : k < (1 : ℤ) := by
    exact_mod_cast (show (k:ℝ) < 1 by linarith [hx.2,hy.1])
  have : k = 0 := by omega
  simpa [this] using hk

/-- One-dimensional Laurent polynomials, represented by their values on the circle. -/
def Fourier (f : ℝ → ℂ) : Prop :=
  ∃ (k : ℕ) (p : Polynomial ℂ), ∀ t, f t * E t ^ k = p.eval (E t)

namespace Fourier
variable {f g : ℝ → ℂ}

theorem const (c : ℂ) : Fourier fun _ => c := ⟨0,C c,by simp⟩

theorem character (a : ℤ) : Fourier fun t => E (a*t) := by
  refine ⟨(-a).toNat,X^a.toNat,fun t => ?_⟩
  dsimp only
  rw [E_zmul, eval_pow, eval_X,← zpow_natCast, ← zpow_add₀ (E_ne t)]
  rw [show a + ((-a).toNat:ℤ) = a.toNat by omega,zpow_natCast]

theorem add (hf : Fourier f) (hg : Fourier g) : Fourier fun t => f t + g t := by
  obtain ⟨k,p,hp⟩ := hf
  obtain ⟨l,q,hq⟩ := hg
  refine ⟨k+l,p*X^l+q*X^k,fun t => ?_⟩
  rw [eval_add,eval_mul,eval_mul,eval_pow,eval_pow,eval_X,←hp,←hq,pow_add]
  ring

theorem mul (hf : Fourier f) (hg : Fourier g) : Fourier fun t => f t * g t := by
  obtain ⟨k,p,hp⟩ := hf
  obtain ⟨l,q,hq⟩ := hg
  refine ⟨k+l,p*q,fun t => ?_⟩
  rw [eval_mul,←hp,←hq,pow_add]
  ring

theorem pow (hf : Fourier f) (n : ℕ) : Fourier fun t => f t ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, Fourier (f i)) : Fourier fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, Fourier (f i)) : Fourier fun t => ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem finite (hf : Fourier f) {u : ℝ} (hu : f u ≠ 0) :
    {t | t ∈ unitInterval ∧ f t = 0}.Finite := by
  obtain ⟨k,p,hp⟩ := hf
  have hne : p ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hu (pow_ne_zero _ (E_ne u))) ((hp u).trans (eval_zero))
  apply Set.Finite.of_injOn (f := E) _ (E_inj.mono fun _ ht => ht.1)
    (Polynomial.finite_setOfPred_isRoot hne)
  exact fun t ht => show p.eval (E t) = 0 by rw [←hp,ht.2,zero_mul]

end Fourier

abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Angles (d : ℕ) := Fin d → ℝ
abbrev Form (d : ℕ) := ℤ × Lattice d

variable {d : ℕ} {I : Type} [Fintype I]

def evalI (a : Form d) (m : Lattice d) : ℤ := a.1 + a.2 ⬝ᵥ m

def evalR (a : Form d) (t : ℝ) (x : Angles d) : ℝ :=
  a.1 * t + ∑ j, a.2 j * x j

def line (m : Lattice d) (t : ℝ) : Angles d := fun i => m i * t

def torus (A : I → Form d) (t : ℝ) (x : Angles d) : ℂ := ∑ i, E (evalR (A i) t x)

def restricted (A : I → Form d) (m : Lattice d) (t : ℝ) : ℂ :=
  ∑ i, E (evalI (A i) m * t)

def zeros (A : I → Form d) (m : Lattice d) :=
  {t | t ∈ unitInterval ∧ restricted A m t = 0}

def forced (A : I → Form d) :=
  {t | t ∈ unitInterval ∧ ∀ x, torus A t x = 0}

theorem val_line (a : Form d) (m : Lattice d) (t : ℝ) :
    evalR a t (line m t) = evalI a m * t := by
  simp only [evalR,evalI,line,dotProduct,Int.cast_add, Int.cast_sum,Int.cast_mul,
    add_mul,Finset.sum_mul,mul_assoc]

theorem torus_line (A : I → Form d) (m : Lattice d) (t : ℝ) :
    torus A t (line m t) = restricted A m t := by simp [torus,restricted,val_line]

theorem val_sub (a b : Form d) (t : ℝ) (x : Angles d) :
    evalR (a-b) t x = evalR a t x - evalR b t x := by
  simp only [evalR,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,Int.cast_sub,sub_mul,
    Finset.sum_sub_distrib]
  ring

theorem eval_sub (a b : Form d) (m : Lattice d) :
    evalI (a-b) m = evalI a m - evalI b m := by
  simp only [evalI,Prod.fst_sub,Prod.snd_sub,sub_dotProduct]
  ring

theorem forced_sub (A : I → Form d) (m : Lattice d) : forced A ⊆ zeros A m := by
  exact fun t ht => ⟨ht.1,(torus_line A m t).symm.trans (ht.2 _)⟩

theorem zeros_finite [Nonempty I] (A : I → Form d) (m : Lattice d) :
    (zeros A m).Finite := by
  have hp : Fourier (restricted A m) :=
    Fourier.sum Finset.univ (f := fun i t => E (evalI (A i) m*t))
      fun _ _ => Fourier.character _
  exact hp.finite (u := 0) (by simp [restricted,E_zero,Fintype.card_ne_zero])

end
end Frequency

/-
# Separation of terms at roots of unity
-/
namespace Frequency
noncomputable section
open Polynomial
variable {I : Type} [Fintype I]
def pts (a : I → ℤ) (z : ℂ) := ∑ i, z ^ a i

theorem transfer {q : ℕ} (hq : 0 < q) {z w : ℂ} (hz : IsPrimitiveRoot z q)
    (hw : IsPrimitiveRoot w q) (a : I → ℤ) (h : pts a z = 0) : pts a w = 0 := by
  let k := ∑ i, (a i).natAbs
  let P : ℚ[X] := ∑ i, X ^ (a i + k).toNat
  have hP {x : ℂ} (hx : x ≠ 0) : aeval x P = pts a x * x ^ k := by
    unfold P pts
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hk : (a i).natAbs ≤ k :=
      Finset.single_le_sum (f := fun j => (a j).natAbs) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [map_pow,aeval_X,←zpow_natCast,Int.toNat_of_nonneg (by omega),
      zpow_add₀ hx,zpow_natCast]
  have hd : minpoly ℚ w ∣ P := by
    rw [← cyclotomic_eq_minpoly_rat hw hq,cyclotomic_eq_minpoly_rat hz hq]
    exact minpoly.dvd ℚ z (by rw [hP (hz.ne_zero hq.ne'),h,zero_mul])
  obtain ⟨Q,hQ⟩ := hd
  have hh := hP (hw.ne_zero hq.ne')
  rw [hQ,map_mul,minpoly.aeval,zero_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ (hw.ne_zero hq.ne'))

theorem geom {n : ℕ} {x : ℂ} (h : x ^ n = 1) :
    ∑ i ∈ Finset.range n, x ^ i = if x = 1 then (n:ℂ) else 0 := by
  split_ifs with he
  · simp [he]
  exact (mul_eq_zero.mp ((geom_sum_mul x n).trans (sub_eq_zero.mpr h))).resolve_right
    (sub_ne_zero.mpr he)

theorem extract {n v : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z (v*n))
    (hv : 0 < v) (a : I → ℤ) (r : ℤ) :
    ∑ j ∈ Finset.range n, pts a (z ^ (1+v*j)) * ((z^v)^(-r))^j =
    (n:ℂ) * ∑ i ∈ Finset.univ.filter (fun i => (n:ℤ) ∣ a i - r), z ^ a i := by
  have hz' := hz.ne_zero (Nat.mul_pos hv hn).ne'
  have hμ : IsPrimitiveRoot (z^v) n := hz.pow (Nat.mul_pos hv hn) rfl
  simp only [pts,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : ℕ) : (z ^ (1+v*j)) ^ a i * ((z ^ v)^(-r)) ^ j =
      z ^ a i * (((z^v)^(a i-r)) ^ j) := by
    rw [pow_add,pow_one,pow_mul,mul_zpow,sub_eq_add_neg,zpow_add₀ (pow_ne_zero _ hz'),
      mul_pow,←mul_assoc]
    rw [←zpow_natCast (z^v) j,←zpow_mul,←zpow_natCast ((z^v)^a i) j,←zpow_mul,
      mul_comm (j:ℤ)]
  simp_rw [h]
  rw [←Finset.mul_sum]
  have hp : ((z^v)^(a i-r))^n = 1 := by
    rw [←zpow_natCast,←zpow_mul,hμ.zpow_eq_one_iff_dvd]
    exact dvd_mul_left _ _
  simp only [geom hp,hμ.zpow_eq_one_iff_dvd]
  split_ifs <;> ring

theorem extract_all {n v : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z (v*n))
    (hv : 0 < v) (a : I → ℤ) (h : pts a z = 0)
    (hc : ∀ j, (1+v*j).Coprime n) (r : ℤ) :
    ∑ i ∈ Finset.univ.filter (fun i => (n:ℤ) ∣ a i - r), z ^ a i = 0 := by
  have he (j : ℕ) : pts a (z ^ (1+v*j)) = 0 := by
    apply transfer (Nat.mul_pos hv hn) hz _ a h
    apply hz.pow_of_coprime
    rw [Nat.coprime_mul_iff_right,Nat.coprime_add_mul_left_left]
    exact ⟨Nat.coprime_one_left _,hc j⟩
  have ht := extract hn hz hv a r
  simp only [he,zero_mul,Finset.sum_const_zero] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (by exact_mod_cast hn.ne')

theorem missing {p : ℕ} (hp : Fintype.card I < p) (a : I → ℤ) :
    ∃ r : ℤ, ∀ i, ¬(p:ℤ) ∣ a i - r := by
  have hp' : 0 < (p:ℤ) := by omega
  let f (i : I) : Fin p := ⟨(a i % (p:ℤ)).toNat, by
    have := Int.emod_lt_of_pos (a i) hp'
    omega⟩
  have hn : ¬ Function.Surjective f :=
    fun h => hp.not_ge (by simpa using Fintype.card_le_of_surjective f h)
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  refine ⟨j,fun i h => hj i (Fin.ext ?_)⟩
  have hmod : ((j:ℕ):ℤ) % p = a i % p := Int.modEq_iff_dvd.mpr h
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hmod
  change (a i % (p:ℤ)).toNat = _
  omega

theorem extract_large {p v : ℕ} (hp : p.Prime) {z : ℂ} (hz : IsPrimitiveRoot z (v*p))
    (hv : 0 < v) (a : I → ℤ) (h : pts a z = 0) (hcard : Fintype.card I < p) (r : ℤ) :
    ∑ i ∈ Finset.univ.filter (fun i => (p:ℤ) ∣ a i - r), z ^ a i = 0 := by
  have he (j : ℕ) (hj : ¬p ∣ 1+v*j) : pts a (z ^ (1+v*j)) = 0 := by
    apply transfer (Nat.mul_pos hv hp.pos) hz _ a h
    apply hz.pow_of_coprime
    rw [Nat.coprime_mul_iff_right,Nat.coprime_add_mul_left_left]
    exact ⟨Nat.coprime_one_left _,(hp.coprime_iff_not_dvd.mpr hj).symm⟩
  by_cases hall : ∀ j, (1+v*j).Coprime p
  · exact extract_all hp.pos hz hv a h hall r
  push Not at hall
  obtain ⟨k,hk⟩ := hall
  have hd : p ∣ 1+v*k := by
    by_contra hn
    exact hk (hp.coprime_iff_not_dvd.mpr hn).symm
  have hnv : ¬p ∣ v := fun h' => hp.not_dvd_one (by
    have := Nat.dvd_sub hd (dvd_mul_of_dvd_left h' k)
    simpa using this)
  have eqmod {i j : ℕ} (hi : i < p) (hj : j < p)
      (h1 : p ∣ 1+v*i) (h2 : p ∣ 1+v*j) : i = j := by
    have h3 : p ∣ v*(i-j) := by simpa [Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub h1 h2
    have h4 : p ∣ v*(j-i) := by simpa [Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub h2 h1
    have h5 := (hp.dvd_mul.mp h3).resolve_left hnv
    have h6 := (hp.dvd_mul.mp h4).resolve_left hnv
    have := Nat.eq_zero_of_dvd_of_lt h5 (by omega)
    have := Nat.eq_zero_of_dvd_of_lt h6 (by omega)
    omega
  let j := k % p
  have hj : j < p := Nat.mod_lt _ hp.pos
  have hd' : p ∣ 1+v*j := by
    unfold j
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have hm := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [Nat.add_mod,Nat.mul_mod] at hm
    exact hm
  have one (s : ℤ) :
      pts a (z ^ (1+v*j)) * ((z^v)^(-s))^j =
      (p:ℂ) * ∑ i ∈ Finset.univ.filter (fun i => (p:ℤ) ∣ a i - s), z ^ a i := by
    rw [←extract hp.pos hz hv a s,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    intro i hi hne
    rw [he i (fun hh => hne (eqmod (Finset.mem_range.mp hi) hj hh hd')),zero_mul]
  obtain ⟨s,hs⟩ := missing hcard a
  have hs' := one s
  rw [Finset.filter_eq_empty_iff.mpr (fun i _ => hs i),Finset.sum_empty,mul_zero] at hs'
  have hnz := hz.ne_zero (Nat.mul_pos hv hp.pos).ne'
  have hj0 := (mul_eq_zero.mp hs').resolve_right
    (pow_ne_zero _ (zpow_ne_zero _ (pow_ne_zero _ hnz)))
  have hr := one r
  rw [hj0,zero_mul] at hr
  exact (mul_eq_zero.mp hr.symm).resolve_left (by exact_mod_cast hp.ne_zero)

end
end Frequency

/-
# Valuation ranges of the torsion zeros
-/
namespace Frequency
noncomputable section
variable {I : Type} [Fintype I]

def Blocks (a : I → ℤ) (z : ℂ) (n : ℕ) :=
  ∀ r : ℤ, ∑ i ∈ Finset.univ.filter (fun i => (n:ℤ) ∣ a i - r), z ^ a i = 0

theorem Blocks.weight {a : I → ℤ} {z : ℂ} {n : ℕ} (h : Blocks a z n)
    (f : I → ℂ) (hf : ∀ i j, (n:ℤ) ∣ a i - a j → f i = f j) :
    ∑ i, z ^ a i * f i = 0 := by
  classical
  let u (i : I) := a i % n
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image u)
    (g := u) (fun i hi => Finset.mem_image_of_mem u hi)]
  apply Finset.sum_eq_zero
  intro r hr
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
  have eq (i : I) : u i = u j ↔ (n:ℤ) ∣ a i - a j :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.trans Int.dvd_iff_emod_eq_zero.symm)
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => u i = u j), z ^ a i * f j :=
      Finset.sum_congr rfl fun i hi => by rw [hf i j ((eq i).mp (Finset.mem_filter.mp hi).2)]
    _ = 0 := by simp only [eq,←Finset.sum_mul,h (a j),zero_mul]

theorem Blocks.pair [Nonempty I] {a : I → ℤ} {z : ℂ} {n : ℕ} (h : Blocks a z n)
    (hz : z ≠ 0) : ∃ i j, a i ≠ a j ∧ (n:ℤ) ∣ a i - a j := by
  by_contra! hn
  have he := h.weight (fun i => (z ^ a i)⁻¹) (fun i j hd => by
    rw [show a i = a j by by_contra hne; exact hn i j hne hd])
  simp [zpow_ne_zero _ hz,Fintype.card_ne_zero] at he

theorem power_blocks {p e q : ℕ} (hp : p.Prime) (hq : 0 < q) (hd : p^(e+1) ∣ q)
    {z : ℂ} (hz : IsPrimitiveRoot z q) (a : I → ℤ) (h : pts a z = 0) :
    Blocks a z (p^e) := by
  obtain ⟨u,hu⟩ := hd
  have he : q = (p*u)*(p^e) := by rw [hu,pow_succ]; ring
  have hv : 0 < p*u := Nat.pos_of_ne_zero fun h0 => by rw [he,h0,zero_mul] at hq; omega
  rw [he] at hz
  refine extract_all (pow_pos hp.pos _) hz hv a h ?_
  intro j
  apply Nat.Coprime.pow_right
  rw [mul_assoc,Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

theorem many_torsion [Nonempty I] {A : I → Form d} {m : Lattice d} {t : ℝ}
    (ht : t ∈ zeros A m) {p e : ℕ} (hp : p.Prime)
    (hq : 0 < orderOf (E t)) (hd : p^(e+1) ∣ orderOf (E t)) :
    p ^ e ≤ (zeros A m).ncard := by
  let a (i : I) := evalI (A i) m
  have ha : pts a (E t) = 0 := by simpa [pts,restricted,E_zmul,a] using ht.2
  have hb := power_blocks hp hq hd (IsPrimitiveRoot.orderOf (E t)) a ha
  let N := p ^ e
  have hN : N ≠ 0 := pow_ne_zero _ hp.ne_zero
  let w := E (1/(N:ℝ))
  have hw : IsPrimitiveRoot w N := by
    have he : w = Complex.exp (2 * Real.pi * Complex.I / N) := by
      unfold w E
      push_cast
      congr 1
      ring
    rw [he]
    exact Complex.isPrimitiveRoot_exp _ hN
  let f (j : Fin N) := Int.fract (t + j.val * (1/(N:ℝ)))
  have hf (j : Fin N) : E (f j) = E t * w ^ j.val := by
    unfold f
    rw [←Int.self_sub_floor,sub_eq_add_neg,E_add,E_add,E_nmul,←Int.cast_neg,E_int,mul_one]
  have inj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    apply hw.pow_inj i.isLt j.isLt
    exact mul_left_cancel₀ (E_ne t) (by rw [←hf,←hf,he])
  have hm (j : Fin N) : f j ∈ zeros A m := by
    refine ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
    change (∑ i, E (a i * f j)) = 0
    simp only [E_zmul,hf,mul_zpow]
    apply hb.weight
    intro i l h
    have hw' : w ^ (a i - a l) = 1 := (hw.zpow_eq_one_iff_dvd _).mpr h
    rw [zpow_sub₀ (hw.ne_zero hN),div_eq_one_iff_eq (zpow_ne_zero _ (hw.ne_zero hN))] at hw'
    rw [←zpow_natCast,←zpow_mul,mul_comm (j.val:ℤ),zpow_mul,
      ←zpow_mul,←zpow_mul,mul_comm (j.val:ℤ),zpow_mul,zpow_mul,hw']
  have hle := Set.ncard_le_ncard_of_injOn f (s := Set.univ) (fun i _ => hm i) inj.injOn
    (zeros_finite A m)
  simpa [N] using hle

def SmallOrder (B q : ℕ) := 0 < q ∧ ∀ p, Nat.Prime p → p ∣ q → p ≤ B

def Tall (k q : ℕ) := ∃ p, Nat.Prime p ∧ p^(k+1) ∣ q

theorem small_dvd {B q k : ℕ} (hs : SmallOrder B q) (ht : ¬ Tall k q) :
    q ∣ Nat.factorial B ^ k := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  by_cases he0 : e = 0
  · simp [he0]
  have hB := hs.2 p hp ((dvd_pow_self p he0).trans he)
  have hle : e ≤ k := le_of_not_gt fun hg =>
    ht ⟨p,hp,(pow_dvd_pow _ hg).trans he⟩
  exact (pow_dvd_pow _ hle).trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hB) _)

theorem small_of_dvd {B q k : ℕ} (hd : q ∣ Nat.factorial B ^ k) : SmallOrder B q := by
  exact ⟨Nat.pos_of_dvd_of_pos hd (pow_pos (Nat.factorial_pos _) _),
    fun p hp h => hp.dvd_factorial.mp (hp.dvd_of_dvd_pow (h.trans hd))⟩

theorem uniformly_small [Nonempty I] {a : I → ℤ} {z : ℂ} {q B k : ℕ}
    (hs : SmallOrder B q) (hz : IsPrimitiveRoot z q) (h : pts a z = 0)
    (hc : ∀ p, Nat.Prime p → p ≤ B → ∀ i j, ((p:ℤ)^k ∣ a i - a j) → a i = a j) :
    q ∣ Nat.factorial B ^ k := by
  apply small_dvd hs
  rintro ⟨p,hp,hd⟩
  have hle := hs.2 p hp ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hd)
  obtain ⟨i,j,hn,he⟩ := (power_blocks hp hs.1 hd hz a h).pair (hz.ne_zero hs.1.ne')
  exact hn (hc p hp hle i j (by simpa using he))

end
end Frequency

/-
# Lifting after deleting an interval of p-adic digits
-/
namespace Frequency
noncomputable section
variable {I : Type} [Fintype I]

theorem lift_index {p v : ℕ} (hp : p.Prime) (hv : ¬ p ∣ v) (e r : ℕ) :
    ∃ d : ℕ, d.Coprime (p^e*v) ∧ p^r*d ≡ 1 [MOD v] ∧ d ≡ 1 [MOD p^e] := by
  let b := Nat.chineseRemainder (hp.coprime_pow_of_not_dvd (m := r+e) hv).symm (p^r) 1
  have hb : b.val ≡ p^r [MOD p^r*p^e] := by rw [←pow_add]; exact b.prop.1
  obtain ⟨d,hd⟩ := (hb.dvd_iff (dvd_mul_right _ _)).mpr (dvd_refl _)
  have h1 := b.prop.2
  rw [hd] at hb h1
  have h2 : d ≡ 1 [MOD p^e] :=
    Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hp.ne_zero) (by simpa only [mul_one] using hb)
  refine ⟨d,?_,h1,h2⟩
  rw [Nat.coprime_mul_iff_right]
  constructor
  · exact Nat.coprime_of_dvd fun q hq hqd hqe => hq.not_dvd_one ((h2.dvd_iff hqe).mp hqd)
  · exact Nat.coprime_of_dvd fun q hq hqd hqv =>
      hq.not_dvd_one ((h1.dvd_iff hqv).mp (dvd_mul_of_dvd_right hqd (p^r)))

theorem zpow_mod {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : IsPrimitiveRoot z q)
    {x y : ℤ} (h : x ≡ y [ZMOD (q:ℤ)]) : z^x = z^y := by
  have hh := (hz.zpow_eq_one_iff_dvd _).mpr h.dvd
  rw [zpow_sub₀ (hz.ne_zero hq.ne'),div_eq_one_iff_eq (zpow_ne_zero _ (hz.ne_zero hq.ne'))] at hh
  exact hh.symm

theorem pts_congr {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : IsPrimitiveRoot z q)
    {a b : I → ℤ} (h : ∀ i, a i ≡ b i [ZMOD (q:ℤ)]) : pts a z = pts b z :=
  Finset.sum_congr rfl fun i _ => zpow_mod hq hz (h i)

theorem mod_combine {q s : ℕ} (hc : q.Coprime s) {x y : ℤ}
    (h : x ≡ y [ZMOD (q:ℤ)]) (h' : x ≡ y [ZMOD (s:ℤ)]) :
    x ≡ y [ZMOD ((q*s:ℕ):ℤ)] := by
  rw [Int.modEq_iff_dvd,Int.natCast_dvd]
  exact hc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h.dvd) (Int.natCast_dvd.mp h'.dvd)

theorem prop_mod {q s : ℕ} (hqs : q ∣ s) {x y : ℤ}
    (h : x ≡ y [ZMOD (s:ℤ)]) : x ≡ y [ZMOD (q:ℤ)] :=
  Int.ModEq.of_dvd (by exact_mod_cast hqs) h

/-- Only differences that agree through the lower digits enter the lift. -/
theorem lift_root {p e r v : ℕ} (hp : p.Prime) (hv : ¬p ∣ v) (he : 0 < e)
    {z : ℂ} (hz : IsPrimitiveRoot z (p^e*v)) {w : ℂ} (hw : IsPrimitiveRoot w (p^(r+e)*v))
    {a b : I → ℤ} (hv' : ∀ i, a i ≡ b i [ZMOD (v:ℤ)])
    (hp' : ∀ i j, (p:ℤ)^(e-1) ∣ b i-b j →
      a i-a j ≡ (p:ℤ)^r*(b i-b j) [ZMOD (p:ℤ)^(r+e)]) (h : pts b z = 0) :
    pts a w = 0 := by
  have hv0 : 0 < v := Nat.pos_of_ne_zero fun h0 => hv (h0 ▸ dvd_zero _)
  have hq := Nat.mul_pos (pow_pos hp.pos e) hv0
  have hq' := Nat.mul_pos (pow_pos hp.pos (r+e)) hv0
  have hw0 := hw.ne_zero hq'.ne'
  obtain ⟨d,hd,hdv,hdp⟩ := lift_index hp hv e r
  let u := w^(p^r*d)
  have hu : IsPrimitiveRoot u (p^e*v) := by
    unfold u
    rw [pow_mul]
    exact (hw.pow hq' (by rw [pow_add,mul_assoc])).pow_of_coprime d hd
  have hu0 := hu.ne_zero hq.ne'
  have hblock := power_blocks (e := e-1) hp hq
    (by rw [Nat.sub_add_cancel he]; exact dvd_mul_right _ _) hu b
    (transfer hq hz hu b h)
  have hh := hblock.weight (fun i => w ^ a i / u ^ b i)
  have hdif (i j : I) (hij : ((p^(e-1):ℕ):ℤ) ∣ b i-b j) :
      w ^ (a i - a j) = u ^ (b i - b j) := by
    unfold u
    rw [←zpow_natCast,←zpow_mul]
    apply zpow_mod hq' hw
    apply mod_combine (hp.coprime_pow_of_not_dvd hv).symm
    · have h1 := hp' i j (by simpa using hij)
      have h2 : ((p:ℤ)^r * d) ≡ (p:ℤ)^r [ZMOD (p:ℤ)^(r+e)] := by
        rw [pow_add]
        have hdp' : (d:ℤ) ≡ 1 [ZMOD (p:ℤ)^e] := by
          simpa using (Int.natCast_modEq_iff.mpr hdp)
        simpa only [mul_one] using (hdp'.mul_left' (c := (p:ℤ)^r))
      push_cast
      exact h1.trans (h2.mul_right _).symm
    · have h3 : ((p^r*d:ℕ):ℤ) ≡ 1 [ZMOD (v:ℤ)] := by
        simpa only [Nat.cast_one] using (Int.natCast_modEq_iff.mpr hdv)
      exact ((hv' i).sub (hv' j)).trans
        (by simpa only [one_mul] using (h3.mul_right (b i-b j)).symm)
  have heq (i j : I) (hij : ((p^(e-1):ℕ):ℤ) ∣ b i-b j) :
      w ^ a i / u ^ b i = w ^ a j / u ^ b j := by
    have h0 := hdif i j hij
    rw [zpow_sub₀ hw0,zpow_sub₀ hu0,div_eq_div_iff (zpow_ne_zero _ hw0)
      (zpow_ne_zero _ hu0)] at h0
    rw [div_eq_div_iff (zpow_ne_zero _ hu0) (zpow_ne_zero _ hu0),h0,mul_comm]
  simpa only [pts,mul_div_cancel₀ _ (zpow_ne_zero _ hu0)] using hh heq

end
end Frequency

/-
# A finite bound for the number of p-adic digit levels
-/
namespace Frequency
noncomputable section
variable {d : ℕ} {I : Type} [Fintype I]

def Same (q : ℕ) (m u : Lattice d) := ∀ i, m i ≡ u i [ZMOD (q:ℤ)]

namespace Same
variable {q r : ℕ} {m u w : Lattice d}

theorem symm (h : Same q m u) : Same q u m := fun i => (h i).symm

theorem trans (h : Same q m u) (h' : Same q u w) : Same q m w :=
  fun i => (h i).trans (h' i)

theorem of_dvd (h : Same q m u) (hr : r ∣ q) : Same r m u := fun i => prop_mod hr (h i)

theorem eval (h : Same q m u) (a : Form d) :
    evalI a m ≡ evalI a u [ZMOD (q:ℤ)] := by
  unfold evalI dotProduct
  apply (Int.ModEq.refl _).add
  rw [Int.modEq_iff_dvd,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => ((h i).mul_left (a.2 i)).dvd

end Same

def rowSize (a : Form d) : ℕ := a.1.natAbs + ∑ i, (a.2 i).natAbs

def residues (m : Lattice d) (q : ℕ) : Lattice d := fun i => m i % (q:ℤ)

def discard (m : Lattice d) (q : ℕ) : Lattice d := fun i => m i / (q:ℤ)

def fuse (m u : Lattice d) (q : ℕ) : Lattice d :=
  fun i => m i + q * u i

theorem residues_eq (m : Lattice d) (q : ℕ) :
    fuse (residues m q) (discard m q) q = m :=
  funext fun _ => Int.emod_add_mul_ediv _ _

theorem residues_same (m : Lattice d) (q : ℕ) : Same q (residues m q) m := by
  intro i
  exact Int.emod_emod _ _

theorem fuse_same (m u : Lattice d) (q : ℕ) : Same q (fuse (residues m q) u q) m := by
  intro i
  exact (show m i % (q:ℤ) + (q:ℤ)* u i ≡ m i [ZMOD (q:ℤ)] by
    unfold Int.ModEq
    rw [Int.add_mul_emod_self_left, Int.emod_emod])

theorem fuse_eval (a : Form d) (m u : Lattice d) (q : ℕ) :
    evalI a (fuse m u q) = evalI a m + q * (a.2 ⬝ᵥ u) := by
  unfold evalI fuse dotProduct
  rw [add_assoc,Finset.mul_sum,←Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem eval_bound (a : Form d) {q : ℕ} (hq : 0 < q) (m : Lattice d) :
    |evalI a (residues m q)| ≤ (q:ℤ)*rowSize a := by
  unfold rowSize evalI dotProduct residues
  push_cast
  rw [mul_add, Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  · exact le_mul_of_one_le_left (abs_nonneg _) (by omega)
  · apply Finset.sum_le_sum
    intro i _
    have hu := Int.emod_lt_of_pos (m i) (by exact_mod_cast hq : 0 < (q:ℤ))
    have hl := Int.emod_nonneg (m i) (by omega : (q:ℤ) ≠ 0)
    rw [abs_mul,abs_of_nonneg hl,mul_comm]
    exact mul_le_mul_of_nonneg_right hu.le (abs_nonneg _)

def capacity (A : I → Form d) := ∑ e : I × I, rowSize (A e.1 - A e.2)
def states (A : I → Form d) := (2*capacity A + 2)^(Fintype.card (I × I))

theorem edge_bound (A : I → Form d) (i j : I) : rowSize (A i - A j) ≤ capacity A :=
  Finset.single_le_sum (f := fun e : I × I => rowSize (A e.1 - A e.2))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i,j))

def carry (a : Form d) (m : Lattice d) (q : ℕ) :=
  evalI a (residues m q) / (q:ℤ)

theorem carry_eq (a : Form d) (m : Lattice d) {q : ℕ} (hd : (q:ℤ) ∣ evalI a m) :
    (q:ℤ)*carry a m q = evalI a (residues m q) :=
  Int.mul_ediv_cancel' (((residues_same m q).eval a).dvd_iff.mpr hd)

theorem carry_bound {a : Form d} {m : Lattice d} {q R : ℕ} (hq : 0 < q)
    (hd : (q:ℤ) ∣ evalI a m) (hR : rowSize a ≤ R) : |carry a m q| ≤ R := by
  have hq' : 0 < (q:ℤ) := by exact_mod_cast hq
  apply le_of_mul_le_mul_left _ hq'
  rw [← abs_of_pos hq',← abs_mul,abs_of_pos hq',carry_eq a m hd]
  exact (eval_bound a hq m).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hR) hq'.le)

def tag (A : I → Form d) (m : Lattice d) (p : ℕ) (hp : 0 < p) (l : ℕ)
    (e : I × I) : Option (Fin (2 * capacity A + 1)) :=
  let a := A e.1 - A e.2
  if h : ((p^l:ℕ):ℤ) ∣ evalI a m then
    some ⟨(carry a m (p^l) + capacity A).toNat, by
      have hv := carry_bound (pow_pos hp _) h (edge_bound A e.1 e.2)
      have := abs_le.mp hv
      omega⟩
  else none

theorem same_tag {A : I → Form d} {m : Lattice d} {p i j : ℕ} {hp : 0 < p}
    (ht : tag A m p hp i = tag A m p hp j) (x y : I)
    (hd : ((p^i:ℕ):ℤ) ∣ evalI (A x - A y) m) :
    ((p^j:ℕ):ℤ) ∣ evalI (A x - A y) m ∧
      carry (A x - A y) m (p^i) = carry (A x - A y) m (p^j) := by
  have h := congrFun ht (x,y)
  simp only [tag,hd,dif_pos] at h
  split at h
  · rename_i hj
    simp only [Option.some.injEq,Fin.mk.injEq] at h
    have := abs_le.mp (carry_bound (pow_pos hp _) hd (edge_bound A x y))
    have := abs_le.mp (carry_bound (pow_pos hp _) hj (edge_bound A x y))
    exact ⟨hj,by omega⟩
  · contradiction

theorem delete_digits (A : I → Form d) (m : Lattice d) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    ∃ l r : ℕ, k ≤ l ∧ 0 < r ∧ l+r ≤ k+states A ∧
      ∃ u : Lattice d, Same (p^l) u m ∧
      ∀ i j, ((p^l:ℕ):ℤ) ∣ evalI (A i-A j) m →
        evalI (A i-A j) m = (p:ℤ)^r * evalI (A i-A j) u := by
  classical
  let f (i : Fin (states A + 1)) := tag A m p hp (k+i)
  have hcard : Fintype.card (I × I → Option (Fin (2*capacity A+1))) <
      Fintype.card (Fin (states A+1)) := by simp [states]
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : i < j generalizing i j with ih
  · exact ih j i hn.symm he.symm (lt_of_le_of_ne (le_of_not_gt hlt) hn.symm)
  let l := k+i.val
  let r := j.val-i.val
  have hr : l+r = k+j.val := by unfold l r; omega
  have ht : tag A m p hp l = tag A m p hp (l+r) := hr.symm ▸ he
  refine ⟨l,r,by unfold l; omega,by unfold r; omega,by omega,
    fuse (residues m (p^l)) (discard m (p^(l+r))) (p^l), fuse_same _ _ _,?_⟩
  intro x y h
  obtain ⟨h',hc⟩ := same_tag ht x y h
  let a := A x-A y
  have H : evalI a m = evalI a (residues m (p^(l+r))) +
      (p^(l+r):ℕ) * (a.2 ⬝ᵥ discard m (p^(l+r))) := by
    rw [←fuse_eval,residues_eq]
  change evalI a m = (p:ℤ)^r * evalI a _
  rw [H,fuse_eval,←carry_eq a m h,←carry_eq a m h',hc,pow_add]
  push_cast
  ring

end
end Frequency

/-
# Local congruence windows
-/
namespace Frequency
noncomputable section
variable {d : ℕ} {I : Type} [Fintype I] {A : I → Form d} {m u : Lattice d}
  {B k p q n : ℕ}

def coeffs (A : I → Form d) (m : Lattice d) (i : I) := evalI (A i) m

def Generic (A : I → Form d) (m : Lattice d) :=
  ∀ i j, evalI (A i-A j) m = 0 → A i = A j

def Resolved (A : I → Form d) (m : Lattice d) (p k : ℕ) :=
  ∀ i j, ((p^k:ℕ):ℤ) ∣ evalI (A i-A j) m → A i = A j

def Full (A : I → Form d) (m : Lattice d) (B k : ℕ) :=
  ∀ p, Nat.Prime p → p ≤ B → Resolved A m p k

def Close (B k : ℕ) (m u : Lattice d) :=
  ∀ p, Nat.Prime p → p ≤ B → Same (p^k) m u

def Limit (A : I → Form d) (m : Lattice d) (B k : ℕ) :=
  ∃ q : ℕ, SmallOrder B q ∧ Tall k q ∧ ∃ z : ℂ,
    IsPrimitiveRoot z q ∧ pts (coeffs A m) z = 0

theorem full_of_generic (h : Generic A m) (B : ℕ) : ∃ k, Full A m B k := by
  let k := ∑ e : I × I, (evalI (A e.1-A e.2) m).natAbs
  refine ⟨k, fun p hp _ i j hd => h i j ?_⟩
  by_contra hn
  have h₁ := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd)
  have h₂ : (evalI (A i-A j) m).natAbs ≤ k :=
    Finset.single_le_sum (f := fun e : I × I => (evalI (A e.1-A e.2) m).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i,j))
  exact (Nat.lt_pow_self hp.one_lt).not_ge (h₁.trans h₂)

omit [Fintype I] in
theorem Resolved.of_same (h : Resolved A m p k) (he : Same (p^k) m u) :
    Resolved A u p k := fun i j hd => h i j (((he.eval _).dvd_iff).mpr hd)

omit [Fintype I] in
theorem Resolved.mono (h : Resolved A m p k) (hk : k ≤ n) :
    Resolved A m p n := fun i j hd =>
  h i j ((show ((p^k:ℕ):ℤ) ∣ ((p^n:ℕ):ℤ) by exact_mod_cast pow_dvd_pow p hk).trans hd)

omit [Fintype I] in
theorem Full.mono (h : Full A m B k) (hk : k ≤ n) :
    Full A m B n := fun p hp hp' => (h p hp hp').mono hk

theorem Full.low [Nonempty I] (h : Full A m B k) (hs : SmallOrder B q)
    {z : ℂ} (hz : IsPrimitiveRoot z q) (he : pts (coeffs A m) z = 0) :
    ¬Tall k q := by
  rintro ⟨p,hp,hd⟩
  have hpB := hs.2 p hp ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans hd)
  obtain ⟨i,j,hn,hh⟩ := (power_blocks hp hs.1 hd hz _ he).pair (hz.ne_zero hs.1.ne')
  have ha := h p hp hpB i j (by rw [eval_sub];exact hh)
  exact hn (congrArg (fun a => evalI a m) ha)

theorem Close.symm (h : Close B k m u) : Close B k u m :=
  fun p hp h' => (h p hp h').symm

theorem Close.trans {w : Lattice d} (h : Close B k m u) (h' : Close B k u w) :
    Close B k m w := fun p hp hp' => (h p hp hp').trans (h' p hp hp')

theorem Close.of_same (h : Same (Nat.factorial B^k) m u) : Close B k m u :=
  fun _ hp hp' => h.of_dvd (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hp') _)

theorem low_exp {e : ℕ} (h : ¬Tall k q) (hp : p.Prime) (hd : p^e ∣ q) : e ≤ k :=
  le_of_not_gt fun hg => h ⟨p,hp,(pow_dvd_pow p hg).trans hd⟩

theorem Close.same (h : Close B k m u) (hs : SmallOrder B q) (ht : ¬Tall k q) :
    Same q m u := by
  intro i
  rw [Int.modEq_iff_dvd,Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  have hB := hs.2 p hp ((dvd_pow_self _ he).trans hd)
  exact Int.natCast_dvd.mp (((h p hp hB).of_dvd (pow_dvd_pow _ (low_exp ht hp hd))) i).dvd

theorem same_other {v : ℕ}
    (h : ∀ r, Nat.Prime r → r ≤ B → r ≠ p → Same (r^k) m u)
    (hs : SmallOrder B q) (ht : ¬Tall k q)
    (hv : ¬p ∣ v) (hdv : v ∣ q) : Same v m u := by
  intro i
  rw [Int.modEq_iff_dvd,Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro r e hr hd
  by_cases he : e = 0
  · simp [he]
  have hrv := (dvd_pow_self _ he).trans hd
  have hrp : r ≠ p := by rintro rfl; exact hv hrv
  have hB := hs.2 r hr (hrv.trans hdv)
  exact Int.natCast_dvd.mp (((h r hr hB hrp).of_dvd
    (pow_dvd_pow _ (low_exp ht hr (hd.trans hdv)))) i).dvd

theorem common_residue {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (x y : ℤ) :
    ∃ w : ℤ, w ≡ x [ZMOD (p:ℤ)] ∧ w ≡ y [ZMOD (q:ℤ)] := by
  let h := Nat.chineseRemainder hc (x % p).toNat (y % q).toNat
  refine ⟨h.val,?_,?_⟩
  · have he := Int.natCast_modEq_iff.mpr h.prop.1
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))] at he
    exact he.trans (Int.emod_emod _ _)
  · have he := Int.natCast_modEq_iff.mpr h.prop.2
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))] at he
    exact he.trans (Int.emod_emod _ _)

theorem join_at (hp : p.Prime) (B k : ℕ) (m u : Lattice d) :
    ∃ w, Same (p^k) w u ∧
      ∀ r, Nat.Prime r → r ≤ B → r ≠ p → Same (r^k) w m := by
  obtain ⟨e,v,hv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero B)
    p hp.ne_one
  have hv' : 0 < v := Nat.pos_of_ne_zero fun h0 => hv (h0 ▸ dvd_zero _)
  have hc : (p^k).Coprime (v^k) := ((hp.coprime_iff_not_dvd.mpr hv).pow_left k).pow_right k
  choose w hw hw' using fun i => common_residue (pow_pos hp.pos k) (pow_pos hv' k) hc (u i) (m i)
  refine ⟨w,hw,fun r hr hrB hrp => ?_⟩
  have hd := Nat.dvd_factorial hr.pos hrB
  rw [he] at hd
  have hrv := (((Nat.coprime_primes hr hp).mpr hrp).pow_right e).dvd_of_dvd_mul_left hd
  exact Same.of_dvd (m := w) (u := m) (q := v^k) hw' (pow_dvd_pow_of_dvd hrv k)

theorem high_at_lift {e r v : ℕ} (hp : p.Prime) (hpB : p ≤ B)
    (hs : SmallOrder B (p^e*v)) (ht : Tall k (p^e*v)) :
    SmallOrder B (p^(r+e)*v) ∧ Tall k (p^(r+e)*v) := by
  rw [pow_add,mul_assoc]
  obtain ⟨q,hq,hd⟩ := ht
  refine ⟨⟨Nat.mul_pos (pow_pos hp.pos _) hs.1,fun a ha h => ?_⟩,
    q,hq,hd.trans (dvd_mul_left _ _)⟩
  rcases ha.dvd_mul.mp h with h|h
  · exact (Nat.prime_dvd_prime_iff_eq ha hp).mp (ha.dvd_of_dvd_pow h) ▸ hpB
  exact hs.2 a ha h

end
end Frequency

/-
# Simultaneous reduction of small prime data
-/
namespace Frequency
noncomputable section
variable {d : ℕ} {I : Type} [Fintype I] {A : I → Form d} {m u : Lattice d}
  {B k p n l r : ℕ}

def Reduced (A : I → Form d) (B k : ℕ) (m u : Lattice d) :=
  Close B k u m ∧ (Limit A u B k → Limit A m B k)

theorem Reduced.trans {w : Lattice d} (h : Reduced A B k m u) (h' : Reduced A B k u w) :
    Reduced A B k m w := ⟨h'.1.trans h.1,h.2 ∘ h'.2⟩

variable [Nonempty I]

theorem cut_transfer (hp : p.Prime) (hpB : p ≤ B) (hkl : k ≤ l) (hln : l ≤ n)
    (hf : Full A u B n) (hu : Same (p^l) u m)
    (ho : ∀ a, Nat.Prime a → a ≤ B → a ≠ p → Same (a^n) u m)
    (hd : ∀ i j, ((p^l:ℕ):ℤ) ∣ evalI (A i-A j) m →
      evalI (A i-A j) m ≡ (p:ℤ)^r * evalI (A i-A j) u [ZMOD (p:ℤ)^(r+n)]) :
    Reduced A B k m u := by
  refine ⟨fun a ha haB => ?_,?_⟩
  · by_cases h : a = p
    · subst a; exact hu.of_dvd (pow_dvd_pow p hkl)
    exact (ho a ha haB h).of_dvd (pow_dvd_pow a (hkl.trans hln))
  rintro ⟨q,hs,ht,z,hz,hz'⟩
  have ht' := hf.low hs hz hz'
  obtain ⟨e,v,hv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hs.1.ne' p hp.ne_one
  subst q
  have hv' : Same v u m := same_other ho hs ht' hv (dvd_mul_left _ _)
  have hv0 : 0 < v := Nat.pos_of_ne_zero fun h0 => hv (h0 ▸ dvd_zero _)
  by_cases he : e ≤ l
  · refine ⟨_,hs,ht,z,hz,?_⟩
    rw [←hz']
    apply pts_congr hs.1 hz
    exact fun i => mod_combine (hp.coprime_pow_of_not_dvd hv).symm
      ((hu.of_dvd (pow_dvd_pow _ he)).symm.eval (A i)) (hv'.symm.eval (A i))
  have hh : 0 < e := by omega
  have hen := low_exp ht' hp (dvd_mul_right (p^e) v)
  obtain ⟨hs',ht''⟩ := high_at_lift (r := r) hp hpB hs ht
  have hw := Complex.isPrimitiveRoot_exp _ hs'.1.ne'
  refine ⟨_,hs',ht'',_,hw,lift_root hp hv hh hz hw (fun i => hv'.symm.eval (A i)) ?_ hz'⟩
  intro i j hij
  have hu' : ((p^l:ℕ):ℤ) ∣ evalI (A i-A j) u := by
    rw [eval_sub]
    exact (show ((p^l:ℕ):ℤ) ∣ (p:ℤ)^(e-1) by
      push_cast
      exact pow_dvd_pow _ (by omega)).trans hij
  have hg := hd i j (((hu.eval _).dvd_iff).mp hu')
  rw [eval_sub,eval_sub] at hg
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (Nat.add_le_add_left hen _)) hg

theorem cut_one (hp : p.Prime) (hpB : p ≤ B) (h : Full A m B (n+1))
    (hk : k + states A ≤ n) :
    ∃ u, Reduced A B k m u ∧ Full A u B (n+1) ∧ Resolved A u p n ∧
      ∀ a, Nat.Prime a → a ≤ B → a ≠ p → Same (a^(n+1)) u m := by
  obtain ⟨l,r,hkl,hr,hlr,x,hx,hd⟩ := delete_digits A m hp.pos k
  obtain ⟨u,hu,ho⟩ := join_at hp B (n+1) m x
  have hua := (hu.of_dvd (pow_dvd_pow _ (show l ≤ n+1 by omega))).trans hx
  have hres : Resolved A u p n := by
    intro i j hij
    have h₁ : ((p^n:ℕ):ℤ) ∣ evalI (A i-A j) x :=
      (((hu.of_dvd (pow_dvd_pow p (Nat.le_succ n))).eval _).dvd_iff).mp hij
    have h₂ : ((p^l:ℕ):ℤ) ∣ evalI (A i-A j) m :=
      ((hx.eval _).dvd_iff).mp ((show ((p^l:ℕ):ℤ) ∣ ((p^n:ℕ):ℤ) by
        push_cast;exact pow_dvd_pow _ (by omega)).trans h₁)
    apply h p hp hpB i j
    rw [hd i j h₂]
    push_cast at h₁ ⊢
    exact (pow_dvd_pow _ (show n+1 ≤ r+n by omega)).trans
      (by rw [pow_add];exact mul_dvd_mul_left _ h₁)
  have hf : Full A u B (n+1) := by
    intro a ha haB
    by_cases he : a = p
    · subst a; exact hres.mono (Nat.le_succ _)
    exact (h a ha haB).of_same (ho a ha haB he).symm
  refine ⟨u,cut_transfer (r := r) hp hpB hkl (by omega) hf hua ho ?_,hf,hres,ho⟩
  intro i j hij
  rw [hd i j hij,pow_add]
  have hh := hu.symm.eval (A i-A j)
  push_cast at hh
  exact hh.mul_left'

theorem cut_set (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ B)
    (h : Full A m B (n+1)) (hk : k + states A ≤ n) :
    ∃ u, Reduced A B k m u ∧ Full A u B (n+1) ∧ ∀ p ∈ s, Resolved A u p n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨m,⟨fun _ _ _ _ => Int.ModEq.refl _,id⟩,h,by simp⟩
  | @insert p s hp ih =>
    obtain ⟨v,hv,hf,hr⟩ := ih (fun i hi => hs i (by simp [hi]))
    obtain ⟨hp',hB⟩ := hs p (by simp)
    obtain ⟨u,hu,hu',hp'',ho⟩ := cut_one hp' hB hf hk
    refine ⟨u,hv.trans hu,hu',fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl|has
    · exact hp''
    obtain ⟨ha',haB⟩ := hs a ha
    have he : a ≠ p := fun h' => hp (h' ▸ has)
    exact (hr a has).of_same
      ((ho a ha' haB he).symm.of_dvd (pow_dvd_pow _ (Nat.le_succ _)))

theorem compress (h : Generic A m) (B k : ℕ) :
    ∃ u, Reduced A B k m u ∧ Full A u B (k + states A) := by
  obtain ⟨n,hn⟩ := full_of_generic h B
  clear h
  induction n generalizing m with
  | zero => exact ⟨m,⟨fun _ _ _ _ => Int.ModEq.refl _,id⟩,hn.mono (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases hle : k + states A ≤ n
    · let s := (Finset.range (B+1)).filter Nat.Prime
      have hs : ∀ p ∈ s, p.Prime ∧ p ≤ B := by simp [s]; grind
      obtain ⟨v,hv,-,hf⟩ := cut_set s hs hn hle
      obtain ⟨w,hw,hw'⟩ := ih (m := v) (fun p hp hpB => hf p (by simp [s,hp,hpB]))
      exact ⟨w,hv.trans hw,hw'⟩
    exact ⟨m,⟨fun _ _ _ _ => Int.ModEq.refl _,id⟩,hn.mono (by omega)⟩

end
end Frequency

/-
# A finite algebraic check giving uniform lower bounds on generic tuples
-/
namespace Frequency
noncomputable section
variable {d : ℕ} {I : Type} [Fintype I] {A : I → Form d} {m u : Lattice d}
  {B k c n : ℕ}

def torRoots (A : I → Form d) (m : Lattice d) (B : ℕ) :=
  {t | t ∈ zeros A m ∧ SmallOrder B (orderOf (E t))}

def fixedRoots (A : I → Form d) (m : Lattice d) (N : ℕ) :=
  {t | t ∈ zeros A m ∧ E t ^ N = 1}

def cost (A : I → Form d) (B c k : ℕ) :=
  Nat.factorial B ^ (k+c+states A)

/-- All sums here are Laurent polynomials on products of unit circles. The box and the orders
are bounded explicitly. Common fibers are tested by simultaneous vanishing of Fourier coefficients. -/
def Gate (A : I → Form d) (B c k : ℕ) (w : Lattice d) : Prop :=
  0 < c ∧ c ≤ B ∧
  ∀ u : Lattice d, (∀ i, 0 ≤ u i ∧ u i < cost A B c k) → Same c u w →
    Full A u B (k+c+states A) →
      k ≤ (forced A ∪ fixedRoots A u (cost A B c k)).ncard

theorem restriction_pts (A : I → Form d) (m : Lattice d) (t : ℝ) :
    restricted A m t = pts (coeffs A m) (E t) := by
  simp only [restricted,E_zmul,pts,coeffs]

theorem close_modulus (h : Close B (k+c) u m) (hc : 0 < c) (hcB : c ≤ B) :
    Same c u m := by
  apply h.same
  · exact ⟨hc,fun _ _ h => (Nat.le_of_dvd hc h).trans hcB⟩
  rintro ⟨p,hp,hd⟩
  have hlt := Nat.lt_pow_self (n := k+c+1) hp.one_lt
  have := Nat.le_of_dvd hc hd
  omega

variable [Nonempty I]

theorem Limit.many (h : Limit A m B k) : k ≤ (zeros A m).ncard := by
  obtain ⟨q,hs,⟨p,hp,hd⟩,z,hz,he⟩ := h
  let t := Int.fract (1 / (q:ℝ))
  have ht : E t = Complex.exp (2 * Real.pi * Complex.I / q) := by
    unfold t
    rw [←Int.self_sub_floor,sub_eq_add_neg,E_add,←Int.cast_neg,E_int,mul_one]
    unfold E
    push_cast
    congr 1
    ring
  have hq : IsPrimitiveRoot (E t) q := by
    rw [ht]; exact Complex.isPrimitiveRoot_exp _ hs.1.ne'
  have hm : t ∈ zeros A m :=
    ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
      (restriction_pts _ _ _).trans (transfer hs.1 hz hq _ he)⟩
  exact (Nat.lt_pow_self hp.one_lt).le.trans
    (many_torsion hm hp (hq.eq_orderOf ▸ hs.1) (hq.eq_orderOf ▸ hd))

theorem Gate.sound {w : Lattice d} (g : Gate A B c k w) (hm : Generic A m)
    (hc : Same c m w) : k ≤ (zeros A m).ncard := by
  obtain ⟨h₀,hB,hg⟩ := g
  obtain ⟨v,hr,hf⟩ := compress hm B (k+c)
  let Q := cost A B c k
  let u := residues v Q
  have hQ : 0 < Q := pow_pos (Nat.factorial_pos _) _
  have huv : Same Q u v := residues_same v Q
  have hu : Full A u B (k+c+states A) := fun p hp hpB =>
    (hf p hp hpB).of_same (Close.of_same huv.symm p hp hpB)
  have hv : Reduced A B (k+c) v u := by
    refine ⟨fun p hp hpB => (Close.of_same huv p hp hpB).of_dvd
      (pow_dvd_pow _ (by omega)),?_⟩
    rintro ⟨q,hs,ht,z,hz,he⟩
    have hlow := hu.low hs hz he
    have hq : q ∣ Q := small_dvd hs hlow
    exact ⟨q,hs,ht,z,hz,(pts_congr hs.1 hz
      (fun i => (huv.symm.of_dvd hq).eval (A i))).trans he⟩
  have hu' := hr.trans hv
  have hn := hg u (fun i => ⟨Int.emod_nonneg _ (by omega : (Q:ℤ) ≠ 0),
    Int.emod_lt_of_pos _ (by exact_mod_cast hQ)⟩)
    ((close_modulus hu'.1 h₀ hB).trans hc) hu
  by_cases he : Limit A u B (k+c)
  · exact (Nat.le_add_right _ _).trans (hu'.2 he).many
  refine hn.trans (Set.ncard_le_ncard ?_ (zeros_finite A m))
  apply Set.union_subset (forced_sub A m)
  intro t ht
  have hs := small_of_dvd (orderOf_dvd_iff_pow_eq_one.mpr ht.2)
  have hz := IsPrimitiveRoot.orderOf (E t)
  have hh := (restriction_pts A u t).symm.trans ht.1.2
  have hlow : ¬Tall (k+c) (orderOf (E t)) :=
    fun h' => he ⟨_,hs,h',_,hz,hh⟩
  have hsame := hu'.1.same hs hlow
  exact ⟨ht.1.1,(restriction_pts _ _ _).trans
    ((pts_congr hs.1 hz (fun i => hsame.symm.eval (A i))).trans hh)⟩

theorem gate_of_dense {w : Lattice d} (hc : 0 < c) (hcB : c ≤ B)
    (h : ∀ u, Same c u w → ∀ N : ℕ, SmallOrder B N →
      ∃ m, Same N m u ∧ k ≤ (forced A ∪ torRoots A m B).ncard) : Gate A B c k w := by
  refine ⟨hc,hcB,fun u _ hu hf => ?_⟩
  let Q := cost A B c k
  obtain ⟨m,hm,hn⟩ := h u hu Q (small_of_dvd (B := B) (k := k+c+states A) dvd_rfl)
  have hf' : Full A m B (k+c+states A) :=
    fun p hp hpB => (hf p hp hpB).of_same (Close.of_same hm.symm p hp hpB)
  apply hn.trans
  apply Set.ncard_le_ncard _ ((zeros_finite A u).subset
    (Set.union_subset (forced_sub A u) (show fixedRoots A u Q ⊆ zeros A u from fun _ ht => ht.1)))
  refine Set.union_subset_union_right _ ?_
  intro t ht
  have hz := IsPrimitiveRoot.orderOf (E t)
  have he := (restriction_pts A m t).symm.trans ht.1.2
  have hq : orderOf (E t) ∣ Q := small_dvd ht.2 (hf'.low ht.2 hz he)
  exact ⟨⟨ht.1.1,(restriction_pts _ _ _).trans
    ((pts_congr ht.2.1 hz (fun i => (hm.symm.of_dvd hq).eval (A i))).trans he)⟩,
      orderOf_dvd_iff_pow_eq_one.mp hq⟩

end
end Frequency

/-
# Projection of the identically vanishing fibers
-/
namespace Frequency
noncomputable section
open scoped ComplexConjugate
variable {d : ℕ} {I : Type} [Fintype I]

def graph (A : I → Form d) (b : I → ℤ) (t : ℝ) (x : Angles d) (s : ℝ) :=
  ∑ i, E (evalR (A i) t x + b i * s)

def extended (A : I → Form d) (b : I → ℤ) (m : Lattice d) (L : ℤ) (i : I) :=
  evalI (A i) m + b i * L

theorem graph_line (A : I → Form d) (b : I → ℤ) (m : Lattice d) (L : ℤ) (t : ℝ) :
    graph A b t (line m t) (L*t) = pts (extended A b m L) (E t) := by
  unfold graph pts extended
  apply Finset.sum_congr rfl
  intro i _
  rw [val_line,←E_zmul]
  push_cast
  rw [add_mul,mul_assoc]

abbrev Pairs (b : I → ℤ) := {e : I × I // b e.1 = b e.2}

omit [Fintype I] in
theorem pairs_nonempty [Nonempty I] (b : I → ℤ) : Nonempty (Pairs b) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨⟨(i,i),rfl⟩⟩

def project (A : I → Form d) (b : I → ℤ) (e : Pairs b) : Form d :=
  A e.1.1 - A e.1.2

def groupCoeff (A : I → Form d) (b : I → ℤ) (t : ℝ) (x : Angles d) (w : ℤ) :=
  ∑ i ∈ Finset.univ.filter (fun i => b i = w), E (evalR (A i) t x)

theorem project_eval (A : I → Form d) (b : I → ℤ) (t : ℝ) (x : Angles d) :
    torus (project A b) t x =
      ↑(∑ w ∈ Finset.univ.image b, ‖groupCoeff A b t x w‖ ^ 2 : ℝ) := by
  classical
  let c (i : I) := E (evalR (A i) t x)
  have he : torus (project A b) t x = ∑ i, c i * conj (groupCoeff A b t x (b i)) := by
    trans ∑ e ∈ Finset.univ.filter (fun e : I × I => b e.1 = b e.2),
      c e.1 * conj (c e.2)
    · rw [Finset.sum_subtype _ (p := fun e : I × I => b e.1 = b e.2)
        (by intro e; simp)]
      apply Finset.sum_congr rfl
      intro i _
      simp only [project,c,val_sub,E_con]
      rw [sub_eq_add_neg,E_add]
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [groupCoeff,map_sum,Finset.mul_sum,Finset.sum_filter,c,eq_comm,
        apply_ite (starRingEnd ℂ),map_zero,mul_ite,mul_zero]
  rw [he,←Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image b) (g := b) (fun i hi => Finset.mem_image_of_mem b hi),
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  conv_rhs => lhs; unfold groupCoeff
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

theorem graph_coeff (A : I → Form d) (b : I → ℤ) (t : ℝ) (x : Angles d) (s : ℝ) :
    graph A b t x s =
      ∑ w ∈ Finset.univ.image b, groupCoeff A b t x w * E (w*s) := by
  rw [graph,← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image b) (g := b) (fun i hi => Finset.mem_image_of_mem b hi)]
  apply Finset.sum_congr rfl
  intro w _
  rw [groupCoeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [E_add,(Finset.mem_filter.mp hi).2]

theorem coefficient_zero (A : I → Form d) (b : I → ℤ) (t : ℝ) (x : Angles d)
    (h : ∀ s, graph A b t x s = 0) (w : ℤ) : groupCoeff A b t x w = 0 := by
  let M := (∑ i, (b i-w).natAbs) + 1
  have hM : 0 < M := Nat.succ_pos _
  let z := E (1/(M:ℝ))
  have hz : IsPrimitiveRoot z M := by
    have he : z = Complex.exp (2 * Real.pi * Complex.I / M) := by
      unfold z E
      push_cast
      congr 1
      ring
    rw [he]
    exact Complex.isPrimitiveRoot_exp _ hM.ne'
  have ht (i : I) : z^(b i-w) = 1 ↔ b i = w := by
    rw [hz.zpow_eq_one_iff_dvd,Int.natCast_dvd]
    constructor
    · intro hd
      by_contra hn
      have hu := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)) hd
      have hl : (b i-w).natAbs < M := Nat.lt_succ_of_le
        (Finset.single_le_sum (f := fun j => (b j-w).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      exact hl.not_ge hu
    · intro he; simp [he]
  have hm : ∑ j ∈ Finset.range M, graph A b t x (j*(1/(M:ℝ))) * E (-w*(j*(1/(M:ℝ)))) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h,zero_mul]
  simp only [graph, Finset.sum_mul] at hm
  rw [Finset.sum_comm] at hm
  have hs (i : I) (j : ℕ) :
      E (evalR (A i) t x + b i*(j*(1/(M:ℝ)))) * E (-w*(j*(1/(M:ℝ)))) =
      E (evalR (A i) t x) * (z^(b i-w))^j := by
    rw [← E_add,← E_zmul,← E_nmul,← E_add]
    congr 1
    push_cast
    ring
  simp_rw [hs,←Finset.mul_sum] at hm
  have hh (i : I) : ∑ j ∈ Finset.range M, (z^(b i-w))^j = if b i = w then (M:ℂ) else 0 := by
    have hh : (z^(b i-w))^M = 1 := by
      rw [←zpow_natCast,←zpow_mul,hz.zpow_eq_one_iff_dvd]
      exact dvd_mul_left _ _
    simp only [geom hh,ht]
  simp_rw [hh,mul_ite,mul_zero,←Finset.sum_filter,← Finset.sum_mul] at hm
  exact (mul_eq_zero.mp hm).resolve_right (by exact_mod_cast hM.ne')

theorem project_iff (A : I → Form d) (b : I → ℤ) (t : ℝ) (x : Angles d) :
    torus (project A b) t x = 0 ↔ ∀ s, graph A b t x s = 0 := by
  rw [project_eval,Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (by intro i _; positivity)]
  constructor
  · intro h s
    rw [graph_coeff]
    apply Finset.sum_eq_zero
    intro w hw
    have he : groupCoeff A b t x w = 0 := by simpa using h w hw
    rw [he,zero_mul]
  · intro h w _
    simp [coefficient_zero A b t x h w]

theorem graph_fourier (A : I → Form d) (b : I → ℤ) (t : ℝ) (x : Angles d) :
    Fourier (graph A b t x) := by
  have he : graph A b t x = fun s => ∑ i, E (evalR (A i) t x) * E (b i * s) := by
    ext s; simp [graph,E_add]
  rw [he]
  exact Fourier.sum _ (f := fun i s => E (evalR (A i) t x) * E (b i * s))
    fun i _ => (Fourier.const _).mul (Fourier.character _)

end
end Frequency

/-
# Choosing the last slope by congruences
-/
namespace Frequency
noncomputable section
variable {I : Type} [Fintype I]

theorem avoid_class {p : ℕ} (hp : p.Prime) (hc : Fintype.card I < p)
    (a b : I → ℤ) (hb : ∀ i, (b i).natAbs < p) :
    ∃ r : ℤ, ∀ i, b i ≠ 0 → ¬(p:ℤ) ∣ a i + b i*r := by
  have he (i : I) : ∃ w : ℤ, ∀ x : ℤ, b i ≠ 0 → (p:ℤ) ∣ a i + b i*x →
      (p:ℤ) ∣ w-x := by
    by_cases h : ∃ w : ℤ, (p:ℤ) ∣ a i + b i*w
    · obtain ⟨w,hw⟩ := h
      refine ⟨w,fun x h' hx => ?_⟩
      have hn : ¬ (p:ℤ) ∣ b i :=
        fun hd => (hb i).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h') (Int.natCast_dvd.mp hd))
      have hd : (p:ℤ) ∣ b i*(w-x) := by
        rw [show b i*(w-x) = a i + b i*w - (a i + b i*x) by ring]
        exact dvd_sub hw hx
      exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).resolve_left hn
    exact ⟨0,fun x _ hx => (h ⟨x,hx⟩).elim⟩
  choose w hw using he
  obtain ⟨r,hr⟩ := missing hc w
  exact ⟨r,fun i hi hd => hr i (hw i r hi hd)⟩

theorem avoid_congruences (s : Finset ℕ) {q : ℕ} (hq : 0 < q) (r : ℤ)
    (hp : ∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ q)
    (f : ℕ → ℤ) {U : Set ℤ} (hU : U.Finite) :
    ∃ x : ℤ, x ∉ U ∧ x ≡ r [ZMOD (q:ℤ)] ∧ ∀ p ∈ s, x ≡ f p [ZMOD (p:ℤ)] := by
  induction s using Finset.induction_on generalizing q r with
  | empty =>
    let g (i : ℤ) := r + q*i
    have hq' : (q:ℤ) ≠ 0 := by omega
    have hg : Function.Injective g :=
      fun _ _ he => mul_left_cancel₀ hq' (add_left_cancel he)
    obtain ⟨x,⟨i,rfl⟩,hx⟩ := ((Set.infinite_range_of_injective hg).sdiff hU).nonempty
    exact ⟨g i,hx,by unfold Int.ModEq g; rw [Int.add_mul_emod_self_left],by simp⟩
  | @insert p s hps ih =>
    obtain ⟨hp',hpq⟩ := hp p (by simp)
    obtain ⟨w,hw,hw'⟩ := common_residue hp'.pos hq (hp'.coprime_iff_not_dvd.mpr hpq) (f p) r
    have hs (a : ℕ) (ha : a ∈ s) : Nat.Prime a ∧ ¬a ∣ p*q := by
      obtain ⟨ha',haq⟩ := hp a (by simp [ha])
      have hne : a ≠ p := fun he => hps (he ▸ ha)
      exact ⟨ha',fun hd => hne ((Nat.prime_dvd_prime_iff_eq ha' hp').mp
        ((ha'.dvd_mul.mp hd).resolve_right haq))⟩
    obtain ⟨x,hx,hx',hx''⟩ := ih (Nat.mul_pos hp'.pos hq) w hs
    refine ⟨x,hx,(prop_mod (dvd_mul_left _ _) hx').trans hw',fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact (prop_mod (dvd_mul_right _ _) hx').trans hw
    exact hx'' a ha

theorem avoid_primes (a b : I → ℤ) (s : Finset ℕ) {B q : ℕ} (hq : SmallOrder B q)
    (hB : Fintype.card I ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (r : ℤ) {U : Set ℤ} (hU : U.Finite) :
    ∃ x : ℤ, x ∉ U ∧ x ≡ r [ZMOD (q:ℤ)] ∧
      ∀ p ∈ s, Nat.Prime p → B < p → ∀ i, b i ≠ 0 → ¬(p:ℤ) ∣ a i + b i*x := by
  let T := s.filter (fun p => Nat.Prime p ∧ B < p)
  have he (p : ℕ) : ∃ w, ∀ i, p ∈ T → b i ≠ 0 → ¬(p:ℤ) ∣ a i+b i*w := by
    by_cases h : p ∈ T
    · obtain ⟨hp,hpB⟩ := (Finset.mem_filter.mp h).2
      obtain ⟨w,hw⟩ := avoid_class hp (hB.trans_lt hpB) a b (fun i => (hb i).trans_lt hpB)
      exact ⟨w,fun i _ => hw i⟩
    exact ⟨0,fun _ h' => (h h').elim⟩
  choose f hf using he
  have hp (p : ℕ) (h : p ∈ T) : Nat.Prime p ∧ ¬p ∣ q := by
    obtain ⟨hp,hpB⟩ := (Finset.mem_filter.mp h).2
    exact ⟨hp,fun hd => hpB.not_ge (hq.2 p hp hd)⟩
  obtain ⟨x,hx,hx',hx''⟩ := avoid_congruences T hq.1 r hp f hU
  refine ⟨x,hx,hx',fun p hs hp' hpB i hi h => ?_⟩
  have ht : p ∈ T := Finset.mem_filter.mpr ⟨hs,hp',hpB⟩
  exact hf p i ht hi (((Int.ModEq.refl _).add ((hx'' p ht).mul_left (b i))).dvd_iff.mp h)

end
end Frequency

/-
# Large-prime torsion forces a nonzero determinant
-/
namespace Frequency
noncomputable section
variable {d : ℕ} {I : Type} [Fintype I]

def Clear (m : Lattice d) (S : Finset (Form d)) :=
  ∀ a ∈ S, a ≠ 0 → evalI a m ≠ 0

def diff {R : Type} [Sub R] (u : I → R) (e : I × I) := u e.1 - u e.2

def times (k : ℤ) (a : Form d) : Form d := (k*a.1,fun i => k*a.2 i)

theorem times_int (k : ℤ) (a : Form d) (m : Lattice d) :
    evalI (times k a) m = k * evalI a m := by
  simp only [evalI,times,dotProduct,mul_add,Finset.mul_sum,mul_assoc]

theorem times_real (k : ℤ) (a : Form d) (t : ℝ) (x : Angles d) :
    evalR (times k a) t x = k * evalR a t x := by
  simp only [evalR,times,Int.cast_mul,mul_add,Finset.mul_sum,mul_assoc]

def minors (A : I → Form d) (b : I → ℤ) :=
  Finset.univ.image fun e : (I × I) × (I × I) =>
    times (diff b e.1) (diff A e.2) - times (diff b e.2) (diff A e.1)

def exceptional (A : I → Form d) (b : I → ℤ) (m : Lattice d) :=
  (minors A b).biUnion fun a => (evalI a m).natAbs.primeFactors

omit [Fintype I] in
theorem diff_ext (A : I → Form d) (b : I → ℤ) (m : Lattice d) (L : ℤ) (e : I × I) :
    diff (extended A b m L) e = evalI (diff A e) m + diff b e * L := by
  simp only [diff,extended,eval_sub]; ring

theorem align {A : I → Form d} {b : I → ℤ} {m : Lattice d} {L : ℤ}
    {t : ℝ} {p : ℕ} (h : Blocks (extended A b m L) (E t) p)
    (v : ℝ) (x : Angles d) (s : ℝ)
    (he : ∀ e : I × I, (p:ℤ) ∣ diff (extended A b m L) e →
      evalR (diff A e) v x + diff b e*s = ((diff (extended A b m L) e:ℤ):ℝ)*t) :
    graph A b v x s = 0 := by
  let f (i : I) := evalR (A i) v x + b i*s - extended A b m L i * t
  have hf (i j : I) (hd : (p:ℤ) ∣ extended A b m L i - extended A b m L j) :
      E (f i) = E (f j) := by
    have h' := he (i,j) hd
    simp only [diff,val_sub,Int.cast_sub,sub_mul] at h'
    unfold f
    congr 1
    linarith
  have hh := h.weight (fun i => E (f i)) hf
  simp only [←E_zmul,←E_add,f,add_sub_cancel] at hh
  exact hh

theorem mixed {A : I → Form d} {b : I → ℤ} {m : Lattice d} {L : ℤ}
    {t : ℝ} {p : ℕ} (h : Blocks (extended A b m L) (E t) p)
    (hbad : ¬∀ s, graph A b t (line m t) s = 0) :
    ∃ e : I × I, diff b e ≠ 0 ∧ (p:ℤ) ∣ diff (extended A b m L) e := by
  by_contra! he
  apply hbad
  intro s
  apply align h
  intro e hd
  have h0 : diff b e = 0 := by by_contra h'; exact he e h' hd
  rw [diff_ext,h0,val_line]
  simp

theorem large_prime {A : I → Form d} {b : I → ℤ} {m : Lattice d} {L : ℤ}
    {t : ℝ} {p : ℕ} (hp : p.Prime) (h : Blocks (extended A b m L) (E t) p)
    (hclear : Clear m (minors A b)) (hgap : ∃ v x, ∀ s, graph A b v x s ≠ 0)
    (hbad : ¬∀ s, graph A b t (line m t) s = 0) : p ∈ exceptional A b m := by
  obtain ⟨e,he,hd⟩ := mixed h hbad
  obtain ⟨v,x,hx⟩ := hgap
  by_contra hp'
  let s := (L:ℝ)*t + (evalI (diff A e) m*t - evalR (diff A e) v x)/diff b e
  apply hx s
  apply align h
  intro f hf
  let D := times (diff b e) (diff A f) - times (diff b f) (diff A e)
  have hD : D ∈ minors A b := Finset.mem_image.mpr ⟨(e,f),Finset.mem_univ _,rfl⟩
  have hdp : (p:ℤ) ∣ evalI D m := by
    have he' : evalI D m =
        diff b e * diff (extended A b m L) f - diff b f * diff (extended A b m L) e := by
      simp only [D,eval_sub,times_int,diff_ext]; ring
    rw [he']
    exact dvd_sub (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hd _)
  have h0 : D = 0 := by
    by_contra hn
    have ht := hclear D hD hn
    exact hp' (Finset.mem_biUnion.mpr ⟨D,hD,Nat.mem_primeFactors.mpr
      ⟨hp,Int.natCast_dvd.mp hdp,Int.natAbs_ne_zero.mpr ht⟩⟩)
  have h₁ : evalI D m = 0 := by simp [h0,evalI]
  have h₂ : evalR D v x = 0 := by simp [h0,evalR]
  simp only [D,eval_sub,times_int,sub_eq_zero] at h₁
  simp only [D,val_sub,times_real,sub_eq_zero] at h₂
  have h₃ := congrArg (Int.cast : ℤ → ℝ) h₁
  push_cast at h₃
  unfold s
  rw [diff_ext]
  push_cast
  have he' : ((diff b e:ℤ):ℝ) ≠ 0 := by exact_mod_cast he
  field_simp
  linear_combination h₂ - t * h₃

end
end Frequency

/-
# Removing all but the forced roots and the small-prime torsion
-/
namespace Frequency
noncomputable section
variable {d : ℕ} {I : Type} [Fintype I]
  {A : I → Form d} {b : I → ℤ} {m : Lattice d} {B q : ℕ}

theorem graph_period (A : I → Form d) (b : I → ℤ) (t : ℝ) (x : Angles d) {s v : ℝ}
    (he : E s = E v) : graph A b t x s = graph A b t x v := by
  simp only [graph,E_add,E_zmul,he]

theorem E_fract (x : ℝ) : E (Int.fract x) = E x := by
  rw [←Int.self_sub_floor,sub_eq_add_neg,E_add,←Int.cast_neg,E_int,mul_one]

theorem outside_finite {t : ℝ} {x : Angles d}
    (ht : orderOf (E t) = 0) (hn : ¬∀ s, graph A b t x s = 0) :
    {L : ℤ | graph A b t x (L*t) = 0}.Finite := by
  push Not at hn
  obtain ⟨s,hs⟩ := hn
  let f (L : ℤ) := Int.fract (L*t)
  have hi : Function.Injective f := by
    intro a c h
    have he := congrArg E h
    unfold f at he
    rw [E_fract,E_fract,E_zmul,E_zmul] at he
    have hz : E t ^ (a-c) = 1 := by
      rw [zpow_sub₀ (E_ne _),he,div_self (zpow_ne_zero _ (E_ne _))]
    have hd := ((IsPrimitiveRoot.orderOf _).zpow_eq_one_iff_dvd _).mp hz
    simpa [ht,sub_eq_zero] using hd
  apply Set.Finite.of_injOn (f := f) _ hi.injOn ((graph_fourier A b t x).finite hs)
  exact fun L hL => ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
    (graph_period A b t x (E_fract _)).trans hL⟩

def independent (A : I → Form d) (b : I → ℤ) (m : Lattice d) :=
  {t | t ∈ unitInterval ∧ ∃ s, graph A b t (line m t) s = 0}

def cutoff (b : I → ℤ) := Fintype.card (I × I) + ∑ e : I × I, (diff b e).natAbs

theorem choose_last [Nonempty I] (hgap : ∃ v x, ∀ s, graph A b v x s ≠ 0)
    (hclear : Clear m (minors A b)) (hfin : (independent A b m).Finite)
    (hB : cutoff b ≤ B) (hq : SmallOrder B q) (r : ℤ)
    {U : Set ℤ} (hU : U.Finite) :
    ∃ L : ℤ, L ∉ U ∧ L ≡ r [ZMOD (q:ℤ)] ∧
      ∀ t ∈ unitInterval, graph A b t (line m t) (L*t) = 0 →
        (∀ s, graph A b t (line m t) s = 0) ∨ SmallOrder B (orderOf (E t)) := by
  classical
  let bad := {t ∈ independent A b m | orderOf (E t) = 0 ∧
    ¬∀ s, graph A b t (line m t) s = 0}
  let W : Set ℤ := ⋃ t ∈ bad, {L : ℤ | graph A b t (line m t) (L*t) = 0}
  have hbad : bad.Finite := hfin.subset (fun _ ht => ht.1)
  have hW : W.Finite := hbad.biUnion (fun _ ht => outside_finite ht.2.1 ht.2.2)
  have hcard : Fintype.card (I × I) ≤ B :=
    (Nat.le_add_right _ _).trans hB
  have hb (e : I × I) : (diff b e).natAbs ≤ B :=
    (Finset.single_le_sum (f := fun i : I × I => (diff b i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans ((Nat.le_add_left _ _).trans hB)
  obtain ⟨L,hL,hL',ho⟩ := avoid_primes (fun e => evalI (diff A e) m) (diff b)
    (exceptional A b m) hq hcard hb r (hU.union hW)
  refine ⟨L,fun h => hL (.inl h), hL',fun t ht hz => ?_⟩
  by_cases he : ∀ s, graph A b t (line m t) s = 0
  · exact .inl he
  right
  have ht' : t ∈ independent A b m := ⟨ht,_,hz⟩
  have hq' : 0 < orderOf (E t) := Nat.pos_of_ne_zero (fun h => hL (.inr
    (Set.mem_iUnion₂.mpr ⟨t,show t ∈ bad from ⟨ht',h,he⟩,hz⟩)))
  refine ⟨hq',fun p hp hd => le_of_not_gt ?_⟩
  intro hgt
  have hi : Fintype.card I ≤ B := by
    rw [Fintype.card_prod] at hcard
    exact le_trans (Nat.le_mul_of_pos_right _ Fintype.card_pos) hcard
  obtain ⟨v,hv⟩ := hd
  rw [mul_comm] at hv
  have hv' : 0 < v := Nat.pos_of_ne_zero fun h => by rw [hv,h,zero_mul] at hq';omega
  have hz' : IsPrimitiveRoot (E t) (v*p) := hv ▸ IsPrimitiveRoot.orderOf _
  rw [graph_line] at hz
  have hblock : Blocks (extended A b m L) (E t) p :=
    extract_large hp hz' hv' _ hz (hi.trans_lt hgt)
  have hp' := large_prime hp hblock hclear hgap he
  obtain ⟨e,he',hde⟩ := mixed hblock he
  rw [diff_ext] at hde
  exact ho p hp' hp hgt e he' hde

end
end Frequency

/-
# A rank certificate for the number of distinct complex roots

The logarithmic derivative sampled on two disjoint lists gives a divided-difference
matrix factoring through the set of roots, with multiplicities on the diagonal.
-/
namespace Frequency
noncomputable section
open Polynomial Filter Topology
open scoped Classical
abbrev Places (P : ℂ[X]) := (P.roots.toFinset : Type)

theorem at_place {P : ℂ[X]} (a : Places P) : P.eval a.val = 0 :=
  (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp a.property))

variable {J : Type} [Fintype J] [DecidableEq J]

def samples (P : ℂ[X]) (x : J → ℂ) : Matrix J (Places P) ℂ :=
  Matrix.of fun i a => P.eval (x i) / (x i - a)

def counts (P : ℂ[X]) : Matrix (Places P) (Places P) ℂ :=
  Matrix.diagonal fun a => ↑(P.roots.count a.val)

theorem counts_det (P : ℂ[X]) : (counts P).det ≠ 0 := by
  rw [counts, Matrix.det_diagonal,Finset.prod_ne_zero_iff]
  intro i _
  exact_mod_cast (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp i.property)).ne'

omit [DecidableEq J] in
def divided (P : ℂ[X]) (x y : J → ℂ) : Matrix J J ℂ :=
  Matrix.of fun i j =>
    (P.derivative.eval (x i) * P.eval (y j) - P.eval (x i) * P.derivative.eval (y j))
     / (y j - x i)

theorem log_quot (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0) :
    P.derivative.eval x = P.eval x * ∑ a : Places P, (P.roots.count a.val : ℂ) / (x - a) := by
  rw [(IsAlgClosed.splits P).eval_derivative_eq_eval_mul_sum hx,Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul,mul_one_div]
  exact congrArg (P.eval x * ·) (Finset.sum_attach _ _).symm

omit [Fintype J] [DecidableEq J] in
theorem divided_eq (P : ℂ[X]) (x y : J → ℂ) (hx : ∀ i, P.eval (x i) ≠ 0)
    (hy : ∀ i, P.eval (y i) ≠ 0) (hne : ∀ i j, y j ≠ x i) :
    divided P x y = samples P x * counts P * (samples P y).transpose := by
  ext i j
  simp only [divided,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rw [log_quot P _ (hx i), log_quot P _ (hy j)]
  simp only [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  have hu : x i - a.val ≠ 0 := sub_ne_zero.mpr fun e => hx i (e ▸ at_place a)
  have hv : y j - a.val ≠ 0 := sub_ne_zero.mpr fun e => hy j (e ▸ at_place a)
  have hw := sub_ne_zero.mpr (hne i j)
  simp only [samples,counts,Matrix.of_apply,Matrix.diagonal_apply,mul_ite,mul_zero,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  field_simp
  ring

def rankCheck (x y : J → ℂ) (P : ℂ[X]) :=
  (∏ i, P.eval (x i)) * (∏ i, P.eval (y i)) * (divided P x y).det

theorem rankCheck_sound (x y : J → ℂ) (P : ℂ[X])
    (hxy : ∀ i j, y j ≠ x i) (h : rankCheck x y P ≠ 0) :
    Fintype.card J ≤ Fintype.card (Places P) := by
  simp only [rankCheck,ne_eq,mul_eq_zero,not_or,Finset.prod_eq_zero_iff,
    not_exists,not_and,Finset.mem_univ,forall_const] at h
  have he := Matrix.rank_of_isUnit (divided P x y)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h.2))
  rw [← he,divided_eq P x y h.1.1 h.1.2 hxy]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

end
end Frequency

/-
# Witnessing the rank by nearby samples
-/
namespace Frequency
noncomputable section
open Polynomial Filter Topology
open scoped Classical

theorem shift_ne (a b : ℂ) : ∀ᶠ u : ℂ in 𝓝[≠] 0, a + u ≠ b := by
  by_cases hab : a = b
  · subst b
    exact Filter.Eventually.mono (show ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ 0 from
      self_mem_nhdsWithin) fun u hu => by simpa
  exact ((show ContinuousAt (fun u : ℂ => a + u) 0 by fun_prop).eventually_ne
    (y := b) (by simpa)).filter_mono nhdsWithin_le_nhds

def scaled (P : ℂ[X]) (u : ℂ) : Matrix (Places P) (Places P) ℂ :=
  Matrix.of fun i j => if i = j then 1 else u / (i.val + u - j.val)

theorem scaled_near (P : ℂ[X]) : ∀ᶠ u : ℂ in 𝓝[≠] 0, (scaled P u).det ≠ 0 := by
  have hi : scaled P 0 = 1 := by ext; simp [scaled, Matrix.one_apply]
  have hc (i j : Places P) : ContinuousAt (fun u => scaled P u i j) 0 := by
    by_cases he : i = j
    · simp [he,scaled]
      exact continuousAt_const
    simp only [scaled,Matrix.of_apply,if_neg he]
    exact continuousAt_id.div (by fun_prop) (by simpa [sub_eq_zero] using
      (show i.val ≠ j.val from fun h => he (Subtype.ext h)))
  have hd : ContinuousAt (fun u => (scaled P u).det) 0 := by
    unfold ContinuousAt
    simp only [Matrix.det_apply']
    apply tendsto_finsetSum
    intro σ _
    apply Tendsto.const_mul
    exact tendsto_finsetProd _ fun i _ => hc _ _
  exact (hd.eventually_ne (y := 0) (by simp [hi])).filter_mono nhdsWithin_le_nhds

theorem sample_exists (P : ℂ[X]) (hP : P ≠ 0) (S : Finset ℂ) :
    ∃ x : Places P → ℂ, (∀ i, P.eval (x i) ≠ 0) ∧
      (∀ i, x i ∉ S) ∧ (samples P x).det ≠ 0 := by
  have ha : ∀ᶠ u : ℂ in 𝓝[≠] 0, ∀ i : Places P, ∀ j : ↥(S ∪ P.roots.toFinset),
      i.val + u ≠ j.val := eventually_all.mpr fun _ =>
        eventually_all.mpr fun _ => shift_ne _ _
  obtain ⟨u,hau,hd,hu⟩ := (ha.and ((scaled_near P).and
    (show ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ 0 from self_mem_nhdsWithin))).exists
  let x (i : Places P) := i.val + u
  have he (i : Places P) : P.eval (x i) ≠ 0 := by
    intro hi
    exact hau i ⟨x i, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP).mpr hi))⟩ rfl
  refine ⟨x,he,fun i hi => hau i ⟨_,Finset.mem_union_left _ hi⟩ rfl,?_⟩
  have hm : Matrix.diagonal (fun i => u / P.eval (x i)) * samples P x = scaled P u := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [samples,scaled,Matrix.of_apply]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, show x i - i.val = u by simp [x]]
      field_simp [he i]
    rw [if_neg hij]
    have hne : x i - j.val ≠ 0 := sub_ne_zero.mpr
      (hau i ⟨j.val,Finset.mem_union_right _ j.property⟩)
    change _ = u / (x i - j.val)
    field_simp [he i]
  rw [← hm, Matrix.det_mul] at hd
  exact right_ne_zero_of_mul hd

theorem rankCheck_exists (P : ℂ[X]) (hP : P ≠ 0) :
    ∃ x y : Places P → ℂ, (∀ i j, y j ≠ x i) ∧ rankCheck x y P ≠ 0 := by
  obtain ⟨x,hx,-,h₁⟩ := sample_exists P hP ∅
  obtain ⟨y,hy,hd,h₂⟩ := sample_exists P hP (Finset.univ.image x)
  have hn (i j) : y j ≠ x i := fun h => hd j (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩)
  refine ⟨x,y,hn,?_⟩
  rw [rankCheck,divided_eq P x y hx hy hn,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hx i)
    (Finset.prod_ne_zero_iff.mpr fun i _ => hy i))
    (mul_ne_zero (mul_ne_zero h₁ (counts_det _)) h₂)

end
end Frequency

/-
# Rank certificates vary trigonometric-polynomially
-/
namespace Frequency
noncomputable section
open Polynomial

abbrev Point (d : ℕ) := ℝ × Angles d
variable {d : ℕ}

def trajectory (m : Lattice d) (t : ℝ) : Point d := (t,line m t)

structure Trig (f : Point d → ℂ) : Prop where
  cont : Continuous f
  along : ∀ m : Lattice d, Fourier fun t => f (trajectory m t)

namespace Trig
variable {f g : Point d → ℂ}

theorem const (c : ℂ) : Trig (d := d) fun _ => c :=
  ⟨continuous_const,fun _ => Fourier.const _⟩

theorem character (a : Form d) : Trig fun p => E (evalR a p.1 p.2) := by
  refine ⟨E_cont.comp (show Continuous (fun p : Point d => evalR a p.1 p.2) by
    unfold evalR; fun_prop),fun m => ?_⟩
  simp only [trajectory,val_line]
  exact Fourier.character _

theorem mul (hf : Trig f) (hg : Trig g) : Trig fun p => f p * g p :=
  ⟨hf.cont.mul hg.cont,fun m => (hf.along m).mul (hg.along m)⟩

theorem sub (hf : Trig f) (hg : Trig g) : Trig fun p => f p - g p := by
  refine ⟨hf.cont.sub hg.cont, fun m => ?_⟩
  simpa only [neg_one_mul,←sub_eq_add_neg] using
    (hf.along m).add ((Fourier.const (-1)).mul (hg.along m))

theorem div (hf : Trig f) (c : ℂ) : Trig fun p => f p / c := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const _)

theorem sum {J : Type} (s : Finset J) {f : J → Point d → ℂ}
    (h : ∀ i ∈ s, Trig (f i)) : Trig fun p => ∑ i ∈ s, f i p :=
  ⟨continuous_finsetSum _ (fun i hi => (h i hi).cont),fun m => Fourier.sum _
    (f := fun i t => f i (trajectory m t)) (fun i hi => (h i hi).along m)⟩

theorem prod {J : Type} (s : Finset J) {f : J → Point d → ℂ}
    (h : ∀ i ∈ s, Trig (f i)) : Trig fun p => ∏ i ∈ s, f i p :=
  ⟨continuous_finsetProd _ (fun i hi => (h i hi).cont),fun m => Fourier.prod _
    (f := fun i t => f i (trajectory m t)) (fun i hi => (h i hi).along m)⟩

variable {J : Type} [Fintype J] [DecidableEq J]

theorem det {M : Point d → Matrix J J ℂ} (h : ∀ i j, Trig fun p => M p i j) :
    Trig fun p => (M p).det := by
  simp only [Matrix.det_apply']
  apply Trig.sum
  intro σ _
  apply (Trig.const _).mul
  exact Trig.prod _ (f := fun i p => M p (σ i) i) fun _ _ => h _ _

theorem check (x y : J → ℂ) {P : Point d → ℂ[X]}
    (he : ∀ z, Trig fun p => (P p).eval z)
    (hd : ∀ z, Trig fun p => (P p).derivative.eval z) :
    Trig fun p => rankCheck x y (P p) := by
  unfold rankCheck
  apply Trig.mul
  · exact (Trig.prod _ (f := fun i p => (P p).eval (x i)) fun _ _ => he _).mul
      (Trig.prod _ (f := fun i p => (P p).eval (y i)) fun _ _ => he _)
  apply Trig.det
  intro i j
  exact (((hd _).mul (he _)).sub ((he _).mul (hd _))).div _

end Trig
end
end Frequency

/-
# A self-inversive polynomial for the fiber
-/
namespace Frequency
noncomputable section
open Polynomial
open scoped ComplexConjugate
variable {d : ℕ} {I : Type} [Fintype I] [Nonempty I]

def width (b : I → ℤ) :=
  (Finset.univ.image fun e : I × I => (diff b e).natAbs).max'
    (Finset.univ_nonempty.image _)

theorem width_bound (b : I → ℤ) (e : I × I) : (diff b e).natAbs ≤ width b :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem (fun i => (diff b i).natAbs) (Finset.mem_univ e))

def indexOf (b : I → ℤ) (e : I × I) := ((width b : ℤ) + diff b e).toNat

theorem index_attain (b : I → ℤ) : ∃ e, 2 * width b = indexOf b e := by
  obtain ⟨e,-,he⟩ := Finset.mem_image.mp (Finset.max'_mem
    (Finset.univ.image fun e : I × I => (diff b e).natAbs)
    (Finset.univ_nonempty.image _))
  change (diff b e).natAbs = width b at he
  by_cases h : 0 ≤ diff b e
  · exact ⟨e,by unfold indexOf; omega⟩
  · refine ⟨e.swap,?_⟩
    rw [indexOf,show diff b e.swap = -diff b e by simp [diff]]
    omega

def fiber (A : I → Form d) (b : I → ℤ) (p : Point d) : ℂ[X] :=
  ∑ e : I × I, C (E (evalR (diff A e) p.1 p.2)) * X ^ indexOf b e

theorem fiber_degree (A : I → Form d) (b : I → ℤ) (p : Point d) :
    (fiber A b p).natDegree ≤ 2 * width b := by
  apply natDegree_sum_le_of_forall_le
  intro e _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow,indexOf]
  have := width_bound b e
  omega

theorem fiber_top (A : I → Form d) (b : I → ℤ) :
    (fiber A b (0,0)).coeff (2 * width b) ≠ 0 := by
  simp only [fiber,finsetSum_coeff,coeff_C_mul_X_pow,evalR,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,add_zero,E_zero,←Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,Nat.cast_ne_zero]
  obtain ⟨e,he⟩ := index_attain b
  exact (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩).ne'

theorem fiber_coeff (A : I → Form d) (b : I → ℤ) (n : ℕ) :
    Trig fun p => (fiber A b p).coeff n := by
  simp only [fiber,finsetSum_coeff,coeff_C_mul_X_pow,←Finset.sum_filter]
  exact Trig.sum _ (f := fun e p => E (evalR (diff A e) p.1 p.2)) fun _ _ => Trig.character _

theorem fiber_eval (A : I → Form d) (b : I → ℤ) (z : ℂ) :
    Trig fun p => (fiber A b p).eval z := by
  simp only [fiber,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply Trig.sum
  intro e _
  exact (Trig.character _).mul (Trig.const _)

theorem fiber_deriv (A : I → Form d) (b : I → ℤ) (z : ℂ) :
    Trig fun p => (fiber A b p).derivative.eval z := by
  simp only [fiber,derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C]
  apply Trig.sum
  intro e _
  exact (Trig.character _).mul (Trig.const _)

theorem fiber_zero (A : I → Form d) (b : I → ℤ) (p : Point d) {z : ℂ} (hz : z ≠ 0) :
    (fiber A b p).eval z = 0 ↔
      ∑ e : I × I, E (evalR (diff A e) p.1 p.2) * z ^ diff b e = 0 := by
  have he (e : I × I) : z ^ indexOf b e = z ^ diff b e * z ^ width b := by
    rw [←zpow_natCast,←zpow_natCast,←zpow_add₀ hz]
    have := width_bound b e
    rw [show (indexOf b e : ℤ) = diff b e + width b by unfold indexOf; omega]
  simp only [fiber,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,he,←mul_assoc,
    ← Finset.sum_mul,mul_eq_zero,or_iff_left (pow_ne_zero _ hz)]

theorem fiber_unit (A : I → Form d) (b : I → ℤ) (p : Point d) (s : ℝ) :
    (fiber A b p).eval (E s) = 0 ↔ graph A b p.1 p.2 s = 0 := by
  rw [fiber_zero A b p (E_ne s),Fintype.sum_prod_type]
  have he : graph A b p.1 p.2 s * conj (graph A b p.1 p.2 s) = 0 ↔
      graph A b p.1 p.2 s = 0 := by simp
  rw [← he]
  simp only [graph,map_sum,E_con,Finset.sum_mul,Finset.mul_sum,← E_add,diff,
    val_sub,← E_zmul,Int.cast_sub]
  rw [Finset.sum_comm]
  apply iff_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

theorem reflected (A : I → Form d) (b : I → ℤ) (p : Point d) {z : ℂ} (hz : z ≠ 0)
    (h : (fiber A b p).eval z = 0) : (fiber A b p).eval (conj z)⁻¹ = 0 := by
  rw [fiber_zero A b p hz] at h
  rw [fiber_zero A b p (inv_ne_zero (by simpa))]
  have hh := congrArg (starRingEnd ℂ) h
  rw [map_zero,map_sum,←Equiv.sum_comp (Equiv.prodComm I I)] at hh
  refine Eq.trans (Finset.sum_congr rfl ?_) hh
  intro e _
  simp only [Equiv.prodComm_apply,map_mul,E_con,map_zpow₀,diff,val_sub,
    Prod.fst_swap,Prod.snd_swap,neg_sub,inv_zpow]
  rw [←zpow_neg,neg_sub]

end
end Frequency

/-
# Maximal-rank fibers
-/
namespace Frequency
noncomputable section
open Polynomial Filter Topology
open scoped Classical
variable {d : ℕ} {I : Type} [Fintype I] [Nonempty I]
  {A : I → Form d} {b : I → ℤ} {p : Point d}

def FullDegree (A : I → Form d) (b : I → ℤ) (p : Point d) :=
  (fiber A b p).coeff (2 * width b) ≠ 0

structure Regular (A : I → Form d) (b : I → ℤ) (p : Point d) : Prop where
  full : FullDegree A b p
  maximal : ∀ q, FullDegree A b q →
    Fintype.card (Places (fiber A b q)) ≤ Fintype.card (Places (fiber A b p))

theorem FullDegree.ne (h : FullDegree A b p) : fiber A b p ≠ 0 :=
  fun e => h (by rw [e,coeff_zero])

theorem FullDegree.degree (h : FullDegree A b p) : (fiber A b p).natDegree = 2 * width b :=
  natDegree_eq_of_le_of_coeff_ne_zero (fiber_degree A b p) h

theorem FullDegree.near (h : FullDegree A b p) : ∀ᶠ q in 𝓝 p, FullDegree A b q :=
  (fiber_coeff A b _).cont.continuousAt.eventually_ne h

theorem regular_exists (A : I → Form d) (b : I → ℤ) :
    ∃ p : Point d, Regular A b p := by
  let S := {r : ℕ | ∃ p : Point d,
    FullDegree A b p ∧ Fintype.card (Places (fiber A b p)) = r}
  have hs : S.Nonempty := ⟨_,(0,0),fiber_top A b,rfl⟩
  have hb : BddAbove S := by
    refine ⟨2 * width b,?_⟩
    rintro r ⟨p,hp,rfl⟩
    unfold Places
    rw [← hp.degree,Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  obtain ⟨p,hp,he⟩ := Nat.sSup_mem hs hb
  exact ⟨p,hp,fun q hq => he.symm ▸ le_csSup hb ⟨q,hq,rfl⟩⟩

theorem rank_witness (A : I → Form d) (b : I → ℤ) :
    ∃ f : Point d → ℂ, Trig f ∧ (∃ p, f p ≠ 0) ∧ ∀ q, f q ≠ 0 → Regular A b q := by
  obtain ⟨p,hp⟩ := regular_exists A b
  obtain ⟨x,y,hxy,hne⟩ := rankCheck_exists _ hp.full.ne
  refine ⟨_,(fiber_coeff A b (2 * width b)).mul
    (Trig.check x y (fiber_eval A b) (fiber_deriv A b)),⟨p,mul_ne_zero hp.full hne⟩,
    fun q hq => ⟨left_ne_zero_of_mul hq,fun r hr => ?_⟩⟩
  exact (hp.maximal r hr).trans (rankCheck_sound _ _ _ hxy (right_ne_zero_of_mul hq))

theorem separation {J : Type} [Finite J] {x : J → ℂ} (hi : Function.Injective x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, dist (x i) (x j) < 2 * δ → i = j := by
  have he : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i j, dist (x i) (x j) < 2 * δ → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    have hlt : 2 * (0:ℝ) < dist (x i) (x j) := by simpa using dist_pos.mpr (hi.ne h)
    exact ((show ContinuousAt (fun δ : ℝ => 2 * δ) 0 by fun_prop).eventually
      (gt_mem_nhds hlt)).mono fun _ hh hu => (hu.not_ge (le_of_lt hh)).elim
  exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists

theorem product_lower {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (s : Multiset ℂ)
    (hs : ∀ w ∈ s, δ ≤ dist z w) :
    δ ^ s.card ≤ ‖(s.map fun x => z - x).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact mul_le_mul (by simpa only [dist_eq_norm] using hs a (Multiset.mem_cons_self _ _))
      (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)) (by positivity) (norm_nonneg _)

theorem FullDegree.persistence (hp : FullDegree A b p) {z : ℂ} (hz : (fiber A b p).eval z = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 p, ∃ a : Places (fiber A b q), dist z a.val < δ := by
  let D := 2 * width b
  have hl : ‖(fiber A b p).eval z‖ < ‖(fiber A b p).coeff D‖ * δ^D := by
    rw [hz,norm_zero]
    exact mul_pos (norm_pos_iff.mpr hp) (by positivity)
  have he := ((fiber_eval A b z).cont.norm.continuousAt).eventually_lt
    (((fiber_coeff A b D).cont.norm.mul continuous_const).continuousAt) hl
  filter_upwards [hp.near,he] with q hq h
  by_contra! nh
  change ‖(fiber A b q).eval z‖ < ‖(fiber A b q).coeff D‖ * δ^D at h
  have hs := IsAlgClosed.splits (fiber A b q)
  rw [hs.eval_eq_prod_roots,norm_mul] at h
  apply h.not_ge
  rw [show D = _ from hq.degree.symm,← leadingCoeff]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [hs.natDegree_eq_card_roots]
  exact product_lower hδ _ _ fun a ha => nh ⟨a,Multiset.mem_toFinset.mpr ha⟩

end
end Frequency

/-
# Persistence of a single branch
-/
namespace Frequency
noncomputable section
open Polynomial Filter Topology
open scoped Classical ComplexConjugate
variable {d : ℕ} {I : Type} [Fintype I] [Nonempty I]
  {A : I → Form d} {b : I → ℤ} {p : Point d}

theorem Regular.single (hp : Regular A b p) (a : Places (fiber A b p)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, ∀ z w : ℂ,
      (fiber A b q).eval z = 0 → (fiber A b q).eval w = 0 →
      dist a.val z < δ → dist a.val w < δ → z = w := by
  obtain ⟨δ,hδ,hsep⟩ := separation (x := fun i : Places (fiber A b p) => i.val)
    Subtype.val_injective
  refine ⟨δ,hδ,?_⟩
  have hn : ∀ᶠ q in 𝓝 p, ∀ i : Places (fiber A b p), ∃ j : Places (fiber A b q),
      dist i.val j.val < δ := eventually_all.mpr fun i => hp.full.persistence (at_place i) hδ
  filter_upwards [hp.full.near,hn] with q hq hy
  choose v hv using hy
  have htag (i j : Places (fiber A b p)) (h : dist i.val (v j).val < δ) : i = j := by
    apply hsep
    linarith [dist_triangle_right i.val j.val (v j).val,hv j]
  have hin : Function.Injective v := fun i j he => htag i j (he ▸ hv i)
  have hsur := ((Fintype.bijective_iff_injective_and_card v).mpr
    ⟨hin,le_antisymm (Fintype.card_le_of_injective v hin) (hp.maximal q hq)⟩).2
  have haux (z : ℂ) (hz : (fiber A b q).eval z = 0) (h : dist a.val z < δ) :
      (v a).val = z := by
    obtain ⟨j,hj⟩ := hsur ⟨z,Multiset.mem_toFinset.mpr ((mem_roots hq.ne).mpr hz)⟩
    have ha := htag a j (by rw [hj]; exact h)
    rw [ha,hj]
  exact fun z w hz hw h₁ h₂ => (haux z hz h₁).symm.trans (haux w hw h₂)

def liftAngle (s : ℝ) (z : ℂ) := s + Complex.arg (z / E s) / (2 * Real.pi)

theorem liftAngle_id (s : ℝ) : liftAngle s (E s) = s := by
  simp [liftAngle,div_self (E_ne _)]

theorem liftAngle_near (s : ℝ) : ContinuousAt (liftAngle s) (E s) := by
  have he : E s / E s ∈ Complex.slitPlane := by simp [div_self (E_ne _)]
  exact continuousAt_const.add (((Complex.continuousAt_arg he).comp (f := fun z => z / E s)
    (continuousAt_id.div_const (E s))).div_const _)

theorem liftAngle_exp (s : ℝ) (z : ℂ) (hz : ‖z‖ = 1) : E (liftAngle s z) = z := by
  have hn : ‖z / E s‖ = 1 := by rw [norm_div,E_norm,hz,div_one]
  have he := Complex.norm_mul_exp_arg_mul_I (z / E s)
  rw [hn,Complex.ofReal_one,one_mul] at he
  rw [liftAngle,E_add,E_real (Complex.arg _ / _),
    mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0),he,mul_div_cancel₀ _ (E_ne s)]

theorem Regular.persist_real (hp : Regular A b p) {s : ℝ} (hs : graph A b p.1 p.2 s = 0)
    {U : Set ℝ} (hU : U ∈ 𝓝 s) :
    ∀ᶠ q in 𝓝 p, ∃ u ∈ U, graph A b q.1 q.2 u = 0 := by
  have hz := (fiber_unit _ _ _ _).mpr hs
  let a : Places (fiber A b p) := ⟨E s,Multiset.mem_toFinset.mpr
    ((mem_roots hp.full.ne).mpr hz)⟩
  obtain ⟨δ,hδ,hn⟩ := hp.single a
  have he : (conj (E s))⁻¹ = E s := by rw [←Complex.inv_eq_conj (E_norm _),inv_inv]
  have hc : ContinuousAt (fun z : ℂ => (conj z)⁻¹) (E s) :=
    (show ContinuousAt (fun z : ℂ => conj z) (E s) by fun_prop).inv₀ (by simp [E_ne])
  have ht : ∀ᶠ z in 𝓝 (E s), z ≠ 0 ∧ liftAngle s z ∈ U ∧
      dist (E s) z < δ ∧ dist (E s) (conj z)⁻¹ < δ := by
    refine (continuousAt_id.eventually_ne (E_ne s)).and
      (((liftAngle_near s).eventually_mem (by rwa [liftAngle_id])).and ?_)
    have hc' := hc.eventually_mem (s := Metric.ball (E s) δ)
      (by simp only [he]; exact Metric.ball_mem_nhds _ hδ)
    exact ((show ∀ᶠ z in 𝓝 (E s), z ∈ Metric.ball (E s) δ from
      Metric.ball_mem_nhds _ hδ).and hc').mono fun z hz =>
      ⟨by rw [dist_comm]; exact hz.1,by rw [dist_comm]; exact hz.2⟩
  obtain ⟨ε,hε,heps⟩ := Metric.eventually_nhds_iff.mp ht
  filter_upwards [hn,hp.full.persistence hz hε] with q hq hst
  obtain ⟨w,hw⟩ := hst
  obtain ⟨h₀,h₁,h₂,h₃⟩ := heps (y := w.val) (by rw [dist_comm]; exact hw)
  have hr := hq w.val _ (at_place w) (reflected A b q h₀ (at_place w)) h₂ h₃
  have ht' := congrArg norm hr
  rw [norm_inv,Complex.norm_conj] at ht'
  have hpos := norm_pos_iff.mpr h₀
  have hn' : ‖w.val‖ = 1 := by
    have hsq : ‖w.val‖ * ‖w.val‖ = 1 := by
      conv_lhs => rhs; rw [ht']
      exact mul_inv_cancel₀ hpos.ne'
    nlinarith
  exact ⟨_,h₁,(fiber_unit _ _ _ _).mp (by rw [liftAngle_exp _ _ hn']; exact at_place w)⟩

end
end Frequency

/-
# A closed-set crossing test
-/
namespace Frequency
noncomputable section
open Filter Topology
abbrev Strip (d : ℕ) := Point d × ℝ
variable {d : ℕ} {I : Type} [Fintype I]
  {A : I → Form d} {b : I → ℤ} {p : Point d} {l h : ℝ}

def height (A : I → Form d) (b : I → ℤ) (z : Strip d) := graph A b z.1.1 z.1.2 z.2

theorem height_cont (A : I → Form d) (b : I → ℤ) : Continuous (height A b) := by
  unfold height graph
  apply continuous_finsetSum
  intro i _
  apply E_cont.comp
  unfold evalR
  fun_prop

def slice (A : I → Form d) (b : I → ℤ) (l h : ℝ) (p : Point d) :=
  ∃! s : ℝ, s ∈ Set.Icc l h ∧ height A b (p,s) = 0

theorem Regular.patch [Nonempty I] (hp : Regular A b p) {s : ℝ}
    (hs : height A b (p,s) = 0) :
    ∃ l h : ℝ, s ∈ Set.Icc l h ∧ ∀ᶠ q in 𝓝 p, slice A b l h q := by
  have hz := (fiber_unit _ _ _ _).mpr hs
  let a : Places (fiber A b p) := ⟨E s,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hp.full.ne).mpr hz)⟩
  obtain ⟨δ,hδ,hn⟩ := hp.single a
  have he := E_cont.continuousAt (x := s)
  obtain ⟨ε,hε,heps⟩ := Metric.eventually_nhds_iff.mp
    (he.eventually_mem (Metric.ball_mem_nhds _ hδ))
  let r := min (ε / 2) (1/4)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr₂ : r ≤ 1/4 := min_le_right _ _
  have hw {x} (hx : x ∈ Set.Icc (s-r) (s+r)) : dist a.val (E x) < δ := by
    rw [dist_comm]
    exact heps (y := x) (by rw [Real.dist_eq,abs_lt];constructor <;> linarith [hx.1,hx.2])
  have hm : Set.Icc (s-r) (s+r) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  refine ⟨s-r,s+r,mem_of_mem_nhds hm,?_⟩
  filter_upwards [hn,hp.persist_real hs hm] with q hq hy
  obtain ⟨u,hu,hu'⟩ := hy
  refine ⟨u,⟨hu,hu'⟩,?_⟩
  rintro v ⟨hv,hv'⟩
  have ha := hq (E v) (E u) ((fiber_unit _ _ _ _).mpr hv')
    ((fiber_unit _ _ _ _).mpr hu') (hw hv) (hw hu)
  obtain ⟨k,hk⟩ := (E_eq _ _).mp ha
  have hlo : (-1:ℤ) < k := by
    exact_mod_cast (show (-1:ℝ) < k by linarith [hv.1,hu.2])
  have hhi : k < (1:ℤ) := by
    exact_mod_cast (show (k:ℝ) < 1 by linarith [hv.2,hu.1])
  have : k = 0 := by omega
  simpa [this] using hk

def side (A : I → Form d) (b : I → ℤ) (l h : ℝ) (R : ℝ → ℝ → Prop) : Set (Strip d) :=
  {z | ∃ u ∈ Set.Icc l h, height A b (z.1,u) = 0 ∧ R z.2 u}

theorem side_closed (A : I → Form d) (b : I → ℤ) (l h : ℝ) {R : ℝ → ℝ → Prop}
    (hR : IsClosed {p : ℝ × ℝ | R p.1 p.2}) : IsClosed (side A b l h R) := by
  let K := Set.Icc l h
  let S := {v : Strip d × K | height A b (v.1.1,v.2.val) = 0} ∩
    {v : Strip d × K | R v.1.2 v.2.val}
  have he : side A b l h R = Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨s,hs,he,hr⟩
      exact ⟨(z,⟨s,hs⟩),⟨he,hr⟩,rfl⟩
    · rintro ⟨⟨w,u⟩,⟨he,hr⟩,rfl⟩
      exact ⟨u.val,u.property,he,hr⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  exact (isClosed_eq ((height_cont A b).comp
    (show Continuous (fun v : Strip d × K => (v.1.1,v.2.val)) by fun_prop)) continuous_const).inter
    (hR.preimage (show Continuous (fun v : Strip d × K => (v.1.2,v.2.val)) by fun_prop))

abbrev low (A : I → Form d) (b : I → ℤ) (l h : ℝ) := side A b l h (· ≤ ·)
abbrev high (A : I → Form d) (b : I → ℤ) (l h : ℝ) := side A b l h (· ≥ ·)

theorem low_closed (A : I → Form d) (b : I → ℤ) (l h : ℝ) : IsClosed (low A b l h) :=
  side_closed A b l h (isClosed_le continuous_fst continuous_snd)

theorem high_closed (A : I → Form d) (b : I → ℤ) (l h : ℝ) : IsClosed (high A b l h) :=
  side_closed A b l h (isClosed_le continuous_snd continuous_fst)

theorem slice.union {z : Strip d} (hz : slice A b l h z.1) :
    z ∈ low A b l h ∪ high A b l h := by
  obtain ⟨u,⟨hu,he⟩,-⟩ := hz
  exact (le_total z.2 u).imp (fun h => ⟨u,hu,he,h⟩) (fun h => ⟨u,hu,he,h⟩)

theorem slice.inter {z : Strip d} (hz : slice A b l h z.1)
    (hu : z ∈ low A b l h ∩ high A b l h) : height A b z = 0 := by
  obtain ⟨⟨s,hs,he,hs'⟩,⟨u,hu,hf,hu'⟩⟩ := hu
  have : s = u := ExistsUnique.unique hz ⟨hs,he⟩ ⟨hu,hf⟩
  subst s
  exact (show z = (z.1,u) from Prod.ext rfl (le_antisymm hs' hu')) ▸ he

end
end Frequency

/-
# Crossing a graph inside a box
-/
namespace Frequency
noncomputable section
open Filter Topology
variable {d : ℕ} {I : Type} [Fintype I]
  {A : I → Form d} {b : I → ℤ} {p : Point d} {l h r R : ℝ} {z v : Strip d}

def edge (A : I → Form d) (b : I → ℤ) (l h : ℝ) (p : Point d) (R : ℝ) :
    Set (Strip d × Strip d) :=
  {w | w.1.1 ∈ Metric.ball p R ∧ w.2.1 ∈ Metric.ball p R ∧
    ((w.1 ∉ low A b l h ∧ w.2 ∉ high A b l h) ∨ (w.2 ∉ low A b l h ∧ w.1 ∉ high A b l h))}

theorem edge_open (A : I → Form d) (b : I → ℤ) (l h : ℝ) (p : Point d) (R : ℝ) :
    IsOpen (edge A b l h p R) := by
  refine (Metric.isOpen_ball.preimage (continuous_fst.comp continuous_fst)).inter ?_
  refine (Metric.isOpen_ball.preimage (continuous_fst.comp continuous_snd)).inter ?_
  have hu := (low_closed A b l h).isOpen_compl
  have hv := (high_closed A b l h).isOpen_compl
  exact ((hu.preimage continuous_fst).inter (hv.preimage continuous_snd)).union
    ((hu.preimage continuous_snd).inter (hv.preimage continuous_fst))

theorem edge_cross (hp : ∀ q ∈ Metric.ball p R, slice A b l h q)
    (he : (z,z+v) ∈ edge A b l h p R) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, height A b (z+u • v) = 0 := by
  let S := (fun t : ℝ => z+t • v) '' Set.Icc (0:ℝ) 1
  have hs : IsPreconnected S := isPreconnected_Icc.image _ (by fun_prop)
  have ha : z ∈ S := ⟨0,by simp,by simp⟩
  have hb : z+v ∈ S := ⟨1,by simp,by simp⟩
  have hu {w : Strip d} (hw : w ∈ S) : slice A b l h w.1 := by
    obtain ⟨t,ht,rfl⟩ := hw
    apply hp
    apply (convex_ball _ _).segment_subset he.1 he.2.1
    rw [segment_eq_image']
    exact ⟨t,ht,by simp⟩
  have hsub : S ⊆ low A b l h ∪ high A b l h := fun _ hw => (hu hw).union
  have hpairs : (S ∩ low A b l h).Nonempty ∧ (S ∩ high A b l h).Nonempty := by
    rcases he.2.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨⟨_,hb,(hsub hb).resolve_right h₂⟩,⟨_,ha,(hsub ha).resolve_left h₁⟩⟩
    · exact ⟨⟨_,ha,(hsub ha).resolve_right h₂⟩,⟨_,hb,(hsub hb).resolve_left h₁⟩⟩
  obtain ⟨w,hw,hw'⟩ := isPreconnected_closed_iff.mp hs _ _ (low_closed A b l h)
    (high_closed A b l h) hsub hpairs.1 hpairs.2
  have hh := (hu hw).inter hw'
  obtain ⟨t,ht,rfl⟩ := hw
  exact ⟨t,ht,hh⟩

/-- All tests inside the box compare angles by linear inequalities and evaluate
integer-frequency trigonometric polynomials. -/
structure Bridge (A : I → Form d) (b : I → ℤ) (l h : ℝ) (p : Point d) (R : ℝ)
    (z v : Strip d) (r : ℝ) : Prop where
  pos : 0 < r
  patch : ∀ q ∈ Metric.ball p R, slice A b l h q
  join : ∀ w y : Strip d, dist w z < r → dist y (z+v) < r → (w,y) ∈ edge A b l h p R

theorem Bridge.cross (hb : Bridge A b l h p R z v r) {w u : Strip d}
    (hw : dist w z < r/2) (hu : dist u v < r/2) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, height A b (w+t • u) = 0 :=
  edge_cross hb.patch (hb.join w (w+u) (by linarith [hb.pos])
    ((dist_add_add_le _ _ _ _).trans_lt (by linarith)))

theorem bridge_of_edge (hp : ∀ q ∈ Metric.ball p R, slice A b l h q)
    (he : (z,z+v) ∈ edge A b l h p R) :
    ∃ r : ℝ, Bridge A b l h p R z v r := by
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp (edge_open A b l h p R) _ he
  exact ⟨r,hr,hp,fun w y hw hy => hu (by rw [Metric.mem_ball,Prod.dist_eq];exact max_lt hw hy)⟩

theorem low_shift {s a : ℝ} (hs : slice A b l h p)
    (hu : s ∈ Set.Icc l h) (hz : height A b (p,s) = 0) (ha : 0 < a) :
    (p,s+a) ∉ low A b l h := by
  rintro ⟨u,hu',he,hu''⟩
  have := ExistsUnique.unique hs ⟨hu,hz⟩ ⟨hu',he⟩
  exact (not_le_of_gt (by linarith : u < s+a)) hu''

theorem high_shift {s a : ℝ} (hs : slice A b l h p)
    (hu : s ∈ Set.Icc l h) (hz : height A b (p,s) = 0) (ha : 0 < a) :
    (p,s-a) ∉ high A b l h := by
  rintro ⟨u,hu',he,hu''⟩
  have := ExistsUnique.unique hs ⟨hu,hz⟩ ⟨hu',he⟩
  exact (not_le_of_gt (by linarith : s-a < u)) hu''

theorem offset_edge {s : ℝ} (hp : ∀ q ∈ Metric.ball p R, slice A b l h q) (hR : 0 < R)
    (hu : s ∈ Set.Icc l h) (hz : height A b (p,s) = 0)
    (hv : p + v.1 ∈ Metric.ball p R) (hne : height A b ((p,s)+v) ≠ 0) :
    ∃ w : Strip d, (w,w+v) ∈ edge A b l h p R := by
  have hbase := Metric.mem_ball_self hR (x := p)
  have hno : (p,s)+v ∉ low A b l h ∩ high A b l h :=
    fun h => hne (slice.inter (z := (p,s)+v) (hp _ hv) h)
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  by_cases hmem : (p,s)+v ∈ high A b l h
  · have hh : (p,s)+v ∉ low A b l h := fun e => hno ⟨e,hmem⟩
    have hc : ContinuousAt (fun a : ℝ => (p,s-a)+v) 0 := by fun_prop
    have hn := hc.eventually_mem ((low_closed A b l h).isOpen_compl.mem_nhds
      (by simpa using hh))
    obtain ⟨a,ha,ha'⟩ := (hpos.and (hn.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨(p,s-a),hbase,hv,.inr ⟨ha',high_shift (hp p hbase) hu hz ha⟩⟩
  have hc : ContinuousAt (fun a : ℝ => (p,s+a)+v) 0 := by fun_prop
  have hn := hc.eventually_mem ((high_closed A b l h).isOpen_compl.mem_nhds
    (by simpa using hmem))
  obtain ⟨a,ha,ha'⟩ := (hpos.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨(p,s+a),hbase,hv,.inl ⟨low_shift (hp p hbase) hu hz ha,ha'⟩⟩

end
end Frequency

/-
# Independence of finite systems of oscillations on an arbitrary open interval
-/
namespace Frequency
noncomputable section
open Filter Topology

theorem separate_speeds {a b : ℝ} (h : a ≠ b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, E (a*t) ≠ E (b*t) := by
  have ht : ∀ᶠ t : ℝ in 𝓝 0, |a*t-b*t| < 1 :=
    (show ContinuousAt (fun t => |a*t-b*t|) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)] with t hu hv
  intro he
  obtain ⟨k,hk⟩ := (E_eq _ _).mp he
  rw [abs_lt] at hu
  have hlo : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
  have hhi : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  exact h (mul_right_cancel₀ hv.ne' (by simpa [show k = 0 by omega] using hk))

theorem indep_speeds (S : Finset ℝ) (c : ℝ → ℂ)
    (hz : ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ w ∈ S, c w * E (w*t) = 0) :
    ∀ w ∈ S, c w = 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hz
    have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ w ∈ S, E (w*δ) ≠ E (a*δ) :=
      (eventually_all_finset _).mpr fun w hw => separate_speeds
        (fun e => ha (e ▸ hw))
    obtain ⟨δ,hδ,hd⟩ := (hs.and (show ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioo 0 r from
      Ioo_mem_nhdsGT hr)).exists
    let d (w : ℝ) := c w * (E (w*δ) - E (a*δ))
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ w ∈ S, d w * E (w*t) = 0 := by
      filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 (r-δ) from
        Ioo_mem_nhdsGT (sub_pos.mpr hd.2)] with t ht
      have h₁ : ∑ w ∈ insert a S, c w * E (w*(t+δ)) = 0 :=
        h (show t+δ ∈ Set.Ioo 0 r from ⟨by linarith [ht.1,hd.1],by linarith [ht.2]⟩)
      have h₂ : ∑ w ∈ insert a S, c w * E (w*t) = 0 :=
        h (show t ∈ Set.Ioo 0 r from ⟨ht.1,by linarith [ht.2,hd.1]⟩)
      have hh : ∑ w ∈ insert a S, d w * E (w*t) = 0 := by
        rw [←sub_zero (0:ℂ),←h₁]
        calc
          _ = (∑ w ∈ insert a S, c w * E (w*(t+δ))) -
              (∑ w ∈ insert a S, c w * E (w*t)) * E (a*δ) := by
            rw [Finset.sum_mul,←Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro w _
            rw [mul_add,E_add]
            unfold d
            ring
          _ = _ := by rw [h₂,zero_mul,h₁]
      simpa only [Finset.sum_insert ha,d,sub_self,mul_zero,zero_mul,zero_add] using hh
    have hc (w) (hw : w ∈ S) : c w = 0 :=
      (mul_eq_zero.mp (ih d he w hw)).resolve_right (sub_ne_zero.mpr (hδ w hw))
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · obtain ⟨t,ht⟩ := hz.exists
      rw [Finset.sum_insert ha,Finset.sum_eq_zero (fun i hi => by rw [hc i hi,zero_mul]),
        add_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_right (E_ne _)
    · exact hc _ hw

variable {I : Type} [Fintype I]

theorem transfer_speeds (v : I → ℝ) (c g : I → ℂ) (hg : ∀ i j, v i = v j → g i = g j)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ i, c i * E (v i * t) = 0) :
    ∑ i, c i * g i = 0 := by
  classical
  let S := Finset.univ.image v
  let C (w : ℝ) := ∑ i ∈ Finset.univ.filter (fun i => v i = w), c i
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ w ∈ S, C w * E (w*t) = 0 := by
    filter_upwards [h] with t ht
    rw [←Finset.sum_fiberwise_of_maps_to (t := S) (g := v)
      (fun i hi => Finset.mem_image_of_mem v hi)] at ht
    rw [←ht]
    apply Finset.sum_congr rfl
    intro w _
    unfold C
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [←Finset.sum_fiberwise_of_maps_to (t := S) (g := v)
    (fun i hi => Finset.mem_image_of_mem v hi)]
  apply Finset.sum_eq_zero
  intro w hw
  obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hw
  have hg' : C (v j) * g j = 0 := by rw [indep_speeds S C he _ hw,zero_mul]
  rw [←hg']
  unfold C
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [hg i j (Finset.mem_filter.mp hi).2]

end
end Frequency

/-
# A separated direction gives a robust crossing at every regular zero
-/
namespace Frequency
noncomputable section
open Filter Topology
variable {d : ℕ} {I : Type} [Fintype I]
  {A : I → Form d} {b : I → ℤ} {p : Point d} {z v : Strip d}

def phase (A : I → Form d) (b : I → ℤ) (z : Strip d) (i : I) :=
  evalR (A i) z.1.1 z.1.2 + b i*z.2

def Separates (A : I → Form d) (b : I → ℤ) (v : Strip d) : Prop :=
  ∀ i j, phase A b v i = phase A b v j → b i = b j

omit [Fintype I] in
theorem phase_move (A : I → Form d) (b : I → ℤ) (z v : Strip d) (t : ℝ) (i : I) :
    phase A b (z+t • v) i = phase A b z i + phase A b v i * t := by
  simp only [phase,evalR,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,add_mul,Finset.sum_add_distrib,
    Finset.sum_mul]
  simp_rw [show ∀ j, (↑((A i).2 j):ℝ) * (t * v.1.2 j) =
    ↑((A i).2 j) * v.1.2 j * t from fun _ => by ring]
  ring

theorem full_not_flat [Nonempty I] (hp : FullDegree A b p) :
    ¬ ∀ u, height A b (p,u) = 0 := by
  intro h
  have hf : unitInterval.Finite :=
    Set.Finite.of_injOn (f := E) (fun u _ => (fiber_unit _ _ _ _).mpr (h u))
      E_inj (Polynomial.finite_setOfPred_isRoot hp.ne)
  exact (Set.Ico_infinite (show (0:ℝ) < 1 by norm_num)).not_finite hf

theorem no_tangent [Nonempty I] (hp : FullDegree A b z.1)
    (hv : Separates A b v) :
    ¬ ∀ᶠ t : ℝ in 𝓝[>] 0, height A b (z+t • v) = 0 := by
  intro h
  apply full_not_flat hp
  intro u
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ i, E (phase A b z i) * E (phase A b v i * t) = 0 := by
    filter_upwards [h] with t ht
    change ∑ i, E (phase A b (z+t • v) i) = 0 at ht
    simpa only [phase_move,E_add] using ht
  let g (i : I) := E (b i * (u-z.2))
  have hh := transfer_speeds _ _ g (fun i j he => by unfold g; rw [hv i j he]) hs
  rw [← hh]
  unfold height graph
  apply Finset.sum_congr rfl
  intro i _
  rw [show g i = _ from rfl,← E_add]
  unfold phase
  congr 1
  ring

theorem regular_bridge [Nonempty I] (hp : Regular A b z.1)
    (hz : height A b z = 0) (hv : Separates A b v) :
    ∃ (t : ℝ) (_ : 0 < t) (l h R : ℝ) (w : Strip d) (r : ℝ),
      Bridge A b l h z.1 R w (t • v) r := by
  obtain ⟨l,h,hs,hn⟩ := hp.patch (s := z.2) hz
  obtain ⟨R,hR,hp'⟩ := Metric.mem_nhds_iff.mp hn
  have hc : ContinuousAt (fun t : ℝ => z.1 + (t • v).1) 0 := by fun_prop
  have hd := hc.eventually_mem (s := Metric.ball z.1 R) (by
    simp only [zero_smul,Prod.fst_zero,add_zero]
    exact Metric.ball_mem_nhds _ hR)
  have he : ∃ t : ℝ, 0 < t ∧ z.1 + (t • v).1 ∈ Metric.ball z.1 R ∧
      height A b (z+t • v) ≠ 0 := by
    by_contra! hf
    apply no_tangent hp.full hv
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)] with t ht hu
    exact hf _ hu ht
  obtain ⟨t,ht,ht',hne⟩ := he
  have hy : ∀ q ∈ Metric.ball z.1 R, slice A b l h q := fun _ h => hp' h
  obtain ⟨w,hw⟩ := offset_edge (v := t • v) hy hR hs hz ht' hne
  exact ⟨t,ht,l,h,R,w,bridge_of_edge hy hw⟩

end
end Frequency

/-
# Discrete Fourier sampling
-/
namespace Frequency
noncomputable section
open Filter Topology

variable {J : Type} [Fintype J]

theorem mean_char (a : ℤ) {M : ℕ} (h : a.natAbs < M) :
    ∑ j ∈ Finset.range M, E (a*(j*(1/(M:ℝ)))) = if a = 0 then (M:ℂ) else 0 := by
  have hM : 0 < M := by omega
  let z := E (1/(M:ℝ))
  have hz : IsPrimitiveRoot z M := by
    have he : z = Complex.exp (2 * Real.pi * Complex.I / M) := by
      unfold z E
      push_cast
      congr 1
      ring
    rw [he]
    exact Complex.isPrimitiveRoot_exp _ hM.ne'
  have he (j : ℕ) : E (a*(j*(1/(M:ℝ)))) = (z^a)^j := by
    rw [←E_zmul,←E_nmul]
    congr 1
    ring
  have ha : (z^a)^M = 1 := by
    rw [←zpow_natCast,←zpow_mul,hz.zpow_eq_one_iff_dvd]
    exact dvd_mul_left _ _
  have hd : z^a = 1 ↔ a = 0 := by
    rw [hz.zpow_eq_one_iff_dvd,Int.natCast_dvd]
    exact ⟨fun e => by
      by_contra hn; exact h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) e),
      by rintro rfl; simp⟩
  simp_rw [he,geom ha,hd]

theorem sample_amplitude (a : J → ℤ) (ha : Function.Injective a) (c : J → ℂ) (i : J) :
    ∃ t : ℝ, ‖c i‖ ≤ ‖∑ j, c j * E (a j*t)‖ := by
  classical
  let M := (∑ j, (a j-a i).natAbs)+1
  have hM : 0 < M := Nat.succ_pos _
  let t (l : ℕ) := (l:ℝ)*(1/(M:ℝ))
  let f (u : ℝ) := ∑ j, c j * E (a j*u)
  have hh : ∑ l ∈ Finset.range M, f (t l) * E (-a i * t l) = c i * M := by
    simp only [f,Finset.sum_mul,mul_assoc,←E_add]
    rw [Finset.sum_comm]
    have he (j : J) (l : ℕ) :
        a j*t l + -a i*t l = ((a j-a i : ℤ):ℝ)*t l := by push_cast; ring
    simp_rw [he,←Finset.mul_sum]
    have hu (j : J) : ∑ l ∈ Finset.range M, E (((a j-a i:ℤ):ℝ)*t l) =
        if j = i then (M:ℂ) else 0 := by
      have hl : (a j-a i).natAbs < M := Nat.lt_succ_of_le
        (Finset.single_le_sum (f := fun k => (a k-a i).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j))
      simpa only [sub_eq_zero,ha.eq_iff] using mean_char _ hl
    simp only [hu]
    simp
  by_contra! hno
  have hb := norm_sum_le (Finset.range M) (fun l => f (t l) * E (-a i * t l))
  rw [hh,norm_mul,Complex.norm_natCast] at hb
  have hlt : ∑ l ∈ Finset.range M, ‖f (t l) * E (-a i*t l)‖ <
      ∑ _l ∈ Finset.range M, ‖c i‖ := by
    apply Finset.sum_lt_sum_of_nonempty (show (Finset.range M).Nonempty from ⟨0,Finset.mem_range.mpr hM⟩)
    exact fun l _ => by rw [norm_mul,E_norm,mul_one];exact hno _
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm] at hlt
  exact hlt.not_ge hb

theorem amplitude_peak (a : J → ℤ) (ha : Function.Injective a) (c : J → ℂ)
    (hc : 1 ≤ ∑ i, ‖c i‖) :
    ∃ t : ℝ, 1 ≤ (Fintype.card J:ℝ) * ‖∑ i, c i * E (a i*t)‖ := by
  have hn : Finset.univ.Nonempty (α := J) := by
    by_contra! h
    rw [h,Finset.sum_empty] at hc
    norm_num at hc
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image _ (fun i => ‖c i‖) hn
  obtain ⟨t,ht⟩ := sample_amplitude a ha c i
  refine ⟨t,hc.trans ?_⟩
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ (fun i => ‖c i‖)
    _ (fun j hj => (hmax j hj).trans ht)

end
end Frequency

/-
# A sharply peaked trigonometric polynomial and quantitative tails
-/
namespace Frequency
noncomputable section
open Filter Topology

def peak (x : ℝ) := (E x + 1)/2

theorem peak_one (x : ℝ) : ‖peak x‖ ≤ 1 := by
  rw [peak,norm_div,Complex.norm_ofNat]
  have h := norm_add_le (E x) 1
  rw [E_norm,norm_one] at h
  linarith

theorem chord (x : ℝ) : 4 * |x - round x| ≤ ‖E x - 1‖ := by
  let y := x - round x
  have hy : |y| ≤ 1/2 := abs_sub_round _
  have he : E x = E y := (E_eq _ _).mpr ⟨round x,by unfold y;ring⟩
  rw [he,E_real,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    show 2 * Real.pi * y / 2 = Real.pi * y by ring]
  have hs : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hh := Real.mul_abs_le_abs_sin hs
  rw [abs_mul,abs_of_pos Real.pi_pos,←mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at hh
  change 4 * |y| ≤ _
  linarith

theorem peak_small {δ : ℝ} (hδ : 0 < δ) (_hδ' : δ ≤ 1) {x : ℝ}
    (hx : δ ≤ |x-round x|) : ‖peak x‖ ≤ 1-δ^2 := by
  have h := parallelogram_law_with_norm ℂ (E x) 1
  rw [E_norm,norm_one] at h
  rw [peak,norm_div,Complex.norm_ofNat]
  have hs : 4*δ ≤ ‖E x - 1‖ := by linarith [chord x]
  have he : (4*δ)^2 ≤ ‖E x - 1‖^2 := by gcongr
  have hp : 0 ≤ 1-δ^2 := by nlinarith
  nlinarith [sq_nonneg (δ^2)]

def GridSize (D N : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ((N:ℝ)+1)^D * (1-δ^2)^N < 1

theorem grid_exists (D : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ N : ℕ, GridSize D N δ := by
  have ha : 0 ≤ 1 - δ^2 := by nlinarith
  have hb : 1 - δ^2 < 1 := by nlinarith
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one D ha hb).const_mul ((2:ℝ)^D)
  rw [mul_zero] at hh
  obtain ⟨n,hn,hlt⟩ := ((eventually_ge_atTop 1).and
    (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨n,hδ,hδ',lt_of_le_of_lt ?_ hlt⟩
  rw [←mul_assoc,←mul_pow]
  gcongr
  linarith

variable {J : Type} [Fintype J]

def wave (N : ℕ) (x : J → ℝ) := ∏ i, peak (x i) ^ N

theorem wave_hit {N : ℕ} {δ : ℝ} (hg : GridSize (Fintype.card J) N δ) {x : J → ℝ}
    (h : 1 ≤ ((N:ℝ)+1)^Fintype.card J * ‖wave N x‖) (i : J) :
    |x i - round (x i)| < δ := by
  classical
  by_contra! hn
  have hb : ‖wave N x‖ ≤ (1-δ^2)^N := by
    rw [wave,norm_prod,←Finset.mul_prod_erase _ _ (Finset.mem_univ i),norm_pow]
    have ht : ∏ j ∈ Finset.univ.erase i, ‖peak (x j)^N‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ =>
        by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (peak_one _)
    exact (mul_le_of_le_one_right (by positivity) ht).trans
      (pow_le_pow_left₀ (norm_nonneg _) (peak_small hg.1 hg.2.1 hn) _)
  exact hg.2.2.not_ge (h.trans (mul_le_mul_of_nonneg_left hb (by positivity)))

end
end Frequency

/-
# An explicit box test for density of an integer direction
-/
namespace Frequency
noncomputable section
open Filter Topology
variable {J : Type} [Fintype J]

theorem E_sum (f : J → ℝ) : E (∑ i, f i) = ∏ i, E (f i) := by
  classical
  suffices ∀ s : Finset J, E (∑ i ∈ s, f i) = ∏ i ∈ s, E (f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [E_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,E_add,ih]

def coeffAt (N : ℕ) (j : Fin (N+1)) : ℂ := (N.choose j.val:ℂ) / 2^N

theorem peak_expand (N : ℕ) (x : ℝ) :
    peak x ^ N = ∑ j : Fin (N+1), coeffAt N j * E (j.val * x) := by
  rw [peak,div_pow,add_pow,Finset.sum_div,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [E_nmul,one_pow,mul_one,coeffAt]
  ring

abbrev Codes (J : Type) (N : ℕ) := J → Fin (N+1)

def weight {N : ℕ} (u : Codes J N) := ∏ i, coeffAt N (u i)

theorem wave_expand [DecidableEq J] (N : ℕ) (x : J → ℝ) :
    wave N x = ∑ u : Codes J N, weight u * E (∑ i, (u i).val*x i) := by
  classical
  simp only [wave,peak_expand,Fintype.prod_sum,Finset.prod_mul_distrib,weight,E_sum]

def code (N : ℕ) (a : J → ℤ) (u : Codes J N) : ℤ := ∑ i, (u i).val * a i

theorem dense_grid {N : ℕ} {δ : ℝ} (hg : GridSize (Fintype.card J) N δ)
    (a : J → ℤ) (ha : Function.Injective (code N a)) (y : J → ℝ) :
    ∃ (t : ℝ) (k : J → ℤ), ∀ i, |a i*t - y i - k i| < δ := by
  classical
  let c (u : Codes J N) := weight u * E (-(∑ i, (u i).val*y i))
  have hc : 1 ≤ ∑ u : Codes J N, ‖c u‖ := by
    have ht : ∑ u : Codes J N, weight u = 1 := by
      have he := wave_expand (J := J) N 0
      simpa [wave,peak,E_zero,show (1+1:ℂ)/2 = 1 by norm_num] using he.symm
    simp only [c,norm_mul,E_norm,mul_one]
    simpa only [ht,norm_one] using norm_sum_le (Finset.univ : Finset (Codes J N)) weight
  obtain ⟨t,ht⟩ := amplitude_peak _ ha c hc
  let x (i : J) := a i*t - y i
  have he : wave N x = ∑ u : Codes J N, c u * E (code N a u*t) := by
    rw [wave_expand]
    apply Finset.sum_congr rfl
    intro u _
    unfold c x code
    rw [mul_assoc,←E_add]
    congr 2
    push_cast
    rw [Finset.sum_mul,← Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [←he] at ht
  have hcard : Fintype.card (Codes J N) = (N+1)^Fintype.card J := by
    unfold Codes;rw [Fintype.card_fun,Fintype.card_fin]
  rw [hcard] at ht
  push_cast at ht
  exact ⟨t,fun i => round (x i),wave_hit hg ht⟩

end
end Frequency

/-
# Avoidance of an explicit family of hyperplanes gives visits in all boxes
-/
namespace Frequency
noncomputable section
variable {d N : ℕ} {δ : ℝ}

abbrev Labels (d N : ℕ) := Codes (Option (Fin d)) N

def label (u : Labels d N) : Form d := ((u none).val,fun i => (u (some i)).val)

theorem label_inj : Function.Injective (label (d := d) (N := N)) := by
  intro u v h
  ext j
  cases j with
  | none => exact Nat.cast_inj (R := ℤ) |>.mp (congrArg Prod.fst h)
  | some i => exact Nat.cast_inj (R := ℤ) |>.mp (congrArg (fun a => a.2 i) h)

def short (d N : ℕ) :=
  Finset.univ.image (diff (label (d := d) (N := N)))

def vector (m : Lattice d) : Option (Fin d) → ℤ := fun i => i.elim 1 m

theorem code_value (m : Lattice d) (u : Labels d N) :
    code N (vector m) u = evalI (label u) m := by
  simp [code,vector,Fintype.sum_option,evalI,label,dotProduct]

theorem no_short {m : Lattice d} (h : Clear m (short d N)) :
    Function.Injective (code N (vector m)) := by
  intro u v he
  rw [code_value,code_value] at he
  by_contra hn
  have hx : diff label (u,v) ≠ 0 := sub_ne_zero.mpr (label_inj.ne hn)
  exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (u,v))) hx
    (by rw [diff,eval_sub,he,sub_self])

def Coincide (p q : Point d) := E p.1 = E q.1 ∧ ∀ i, E (p.2 i) = E (q.2 i)

theorem E_equal_of_offset (x y : ℝ) (k : ℤ) :
    E (y + (x-y-k)) = E x :=
  (E_eq _ _).mpr ⟨-k,by push_cast;ring⟩

theorem visit {m : Lattice d} (hg : GridSize (d+1) N δ) (hm : Clear m (short d N))
    (p : Point d) :
    ∃ (t : ℝ) (q : Point d), Coincide q (trajectory m t) ∧ dist q p < δ := by
  have hc : Fintype.card (Option (Fin d)) = d+1 := by simp
  let y : Option (Fin d) → ℝ := fun i => i.elim p.1 p.2
  obtain ⟨t,k,hk⟩ := dense_grid (N := N) (δ := δ) (by rwa [hc]) _ (no_short hm) y
  let u (i) := (vector m i:ℝ)*t-y i-k i
  let q : Point d := (p.1+u none,fun j => p.2 j+u (some j))
  refine ⟨t,q,⟨?_,fun j => ?_⟩,?_⟩
  · simpa [q,u,vector,y,trajectory] using E_equal_of_offset t p.1 (k none)
  · exact E_equal_of_offset _ _ _
  rw [Prod.dist_eq,max_lt_iff,dist_pi_lt_iff hg.1]
  exact ⟨by simpa [q,Real.dist_eq,u] using hk none,fun j =>
    by simpa [q,Real.dist_eq,u] using hk (some j)⟩

theorem Coincide.eval {p q : Point d} (h : Coincide p q) (a : Form d) :
    E (evalR a p.1 p.2) = E (evalR a q.1 q.2) := by
  simp only [evalR,E_add,E_sum,E_zmul,h.1,h.2]

variable {I : Type} [Fintype I]

theorem Coincide.torus_eq {p q : Point d} (h : Coincide p q) (A : I → Form d) :
    torus A p.1 p.2 = torus A q.1 q.2 :=
  Finset.sum_congr rfl fun _ _ => h.eval _

theorem Coincide.fiber_eq [Nonempty I] {p q : Point d} (h : Coincide p q)
    (A : I → Form d) (b : I → ℤ) : fiber A b p = fiber A b q :=
  Finset.sum_congr rfl fun _ _ => by rw [h.eval]

end
end Frequency

/-
# Outside the crossing case, almost every base angle has an empty fiber
-/
namespace Frequency
noncomputable section
open Filter Topology
variable {d : ℕ} {I : Type} [Fintype I] [Nonempty I]
  {A : I → Form d} {b : I → ℤ} {m : Lattice d}

theorem regular_hit (A : I → Form d) (b : I → ℤ) :
    ∃ N : ℕ, ∀ m : Lattice d, Clear m (short d N) →
      ∃ t, Regular A b (trajectory m t) := by
  obtain ⟨f,hf,⟨p,hp⟩,hn⟩ := rank_witness A b
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (hf.cont.continuousAt.eventually_ne hp)
  obtain ⟨N,hN⟩ := grid_exists (d+1) (lt_min hr zero_lt_one) (min_le_right _ _)
  refine ⟨N,fun m hm => ?_⟩
  obtain ⟨t,q,hq,ht⟩ := visit hN hm p
  have hu := hn q (he (ht.trans_le (min_le_left _ _)))
  have hh := hq.fiber_eq A b
  refine ⟨t,⟨?_,fun u hu' => ?_⟩⟩
  · rw [FullDegree,← hh];exact hu.full
  rw [←hh];exact hu.maximal u hu'

theorem rare_fibers {t : ℝ} (ht : Regular A b (trajectory m t))
    (hn : ∀ p, Regular A b p → ∀ s, graph A b p.1 p.2 s ≠ 0) :
    (independent A b m).Finite := by
  classical
  obtain ⟨x,y,hxy,hne⟩ := rankCheck_exists _ ht.full.ne
  have hg := (fiber_coeff A b (2 * width b)).mul
    (Trig.check x y (fiber_eval A b) (fiber_deriv A b))
  refine ((hg.along m).finite (u := t) (mul_ne_zero ht.full hne)).subset ?_
  rintro v ⟨hv,s,hs⟩
  refine ⟨hv,?_⟩
  by_contra hu
  have hr : Regular A b (trajectory m v) :=
    ⟨left_ne_zero_of_mul hu,fun p hp => (ht.maximal p hp).trans
      (rankCheck_sound x y _ hxy (right_ne_zero_of_mul hu))⟩
  exact hn _ hr _ hs

def NoBridge (A : I → Form d) (b : I → ℤ) (v : Strip d) :=
  ∀ (t : ℝ), 0 < t → ∀ l h p R w r, ¬Bridge A b l h p R w (t • v) r

theorem NoBridge.rare {v : Strip d} (h : NoBridge A b v) (hv : Separates A b v) :
    (∃ t x, ∀ s, graph A b t x s ≠ 0) ∧
    ∃ N : ℕ, ∀ m : Lattice d, Clear m (short d N) → (independent A b m).Finite := by
  have hn (p) (hp : Regular A b p) (s) : graph A b p.1 p.2 s ≠ 0 := by
    intro hs
    obtain ⟨t,ht,l,u,R,w,r,he⟩ := regular_bridge (z := (p,s)) hp hs hv
    exact h t ht l u p R w r he
  obtain ⟨p,hp⟩ := regular_exists A b
  obtain ⟨N,hN⟩ := regular_hit A b
  refine ⟨⟨_,_,hn p hp⟩,N,fun m hm => ?_⟩
  obtain ⟨t,ht⟩ := hN m hm
  exact rare_fibers ht hn

end
end Frequency

/-
# Visits and crossings for a graph with one distinguished direction
-/
namespace Frequency
noncomputable section
variable {d N : ℕ} {δ : ℝ} {I : Type} [Fintype I]

def velocity (m : Lattice d) (L : ℤ) : Strip d := ((1,fun i => m i),L)

def packed (z : Strip d) : Point (d+1) := (z.1.1,Fin.cons z.2 z.1.2)

def unpack (p : Point (d+1)) : Strip d := ((p.1,fun i => p.2 i.succ),p.2 0)

theorem pack_path (m : Lattice d) (L : ℤ) (t : ℝ) :
    packed (t • velocity m L) = trajectory (Fin.cons L m) t := by
  ext i
  · simp [packed,velocity,trajectory]
  · cases i using Fin.cases <;> simp [packed,velocity,trajectory,line,mul_comm]

theorem strip_visit {m : Lattice d} {L : ℤ} (hg : GridSize (d+2) N δ)
    (hm : Clear (Fin.cons L m) (short (d+1) N)) (z : Strip d) :
    ∃ (t : ℝ) (w : Strip d), Coincide (packed w) (packed (t • velocity m L)) ∧
        dist w z < δ := by
  obtain ⟨t,p,hp,h⟩ := visit hg hm (packed z)
  have he : packed (unpack p) = p := by
    ext i
    · rfl
    · cases i using Fin.cases <;> simp [packed,unpack]
  refine ⟨t,unpack p,by rw [he,pack_path];exact hp,?_⟩
  rw [Prod.dist_eq,max_lt_iff,dist_pi_lt_iff hg.1] at h
  rw [Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff,dist_pi_lt_iff hg.1]
  exact ⟨⟨h.1,fun i => by simpa [packed,unpack] using h.2 i.succ⟩,
    by simpa [packed,unpack] using h.2 0⟩

theorem Coincide.add {p q : Point d} (h : Coincide p q) (z : Point d) :
    Coincide (p+z) (q+z) := by
  simp [Coincide,E_add,h.1,h.2]

theorem packed_add (z w : Strip d) : packed (z+w) = packed z + packed w := by
  ext i
  · rfl
  · cases i using Fin.cases <;> simp [packed]

theorem height_path (A : I → Form d) (b : I → ℤ) (m : Lattice d) (L : ℤ) (t : ℝ) :
    height A b (t • velocity m L) = pts (extended A b m L) (E t) := by
  rw [←graph_line]
  simp [height,velocity,mul_comm]
  congr 1
  funext i
  simp [line,mul_comm]

theorem height_coincide (A : I → Form d) (b : I → ℤ) {z w : Strip d}
    (h : Coincide (packed z) (packed w)) : height A b z = height A b w := by
  have hx : Coincide z.1 w.1 := ⟨h.1, fun i => by simpa [packed] using h.2 i.succ⟩
  have hy : E z.2 = E w.2 := by simpa [packed] using h.2 0
  simp only [height,graph,E_add,E_zmul,hx.eval,hy]

theorem height_move (A : I → Form d) (b : I → ℤ) {z : Strip d} {t u : ℝ}
    {m : Lattice d} {L : ℤ} (h : Coincide (packed z) (packed (t • velocity m L)))
    (hz : height A b (z + u • velocity m L) = 0) :
    pts (extended A b m L) (E (z.1.1 + u)) = 0 := by
  have he := h.add (packed (u • velocity m L))
  rw [←packed_add,←packed_add,←add_smul] at he
  have hb := height_coincide A b he
  rw [height_path] at hb
  have ht : E z.1.1 = E t := by simpa [packed,velocity] using h.1
  rw [E_add,ht,← E_add,← hb,hz]

end
end Frequency

/-
# A bounded crossing certificate forces an arbitrary prescribed number of zeros
-/
namespace Frequency
noncomputable section
variable {d N k : ℕ} {I : Type} [Fintype I] {A : I → Form d} {b : I → ℤ}
  {m : Lattice d} {L : ℤ} {δ l h R r a : ℝ} {z v : Strip d} {p : Point d}

def spacing (k : ℕ) (δ : ℝ) := 5 * ((k:ℝ)+1) * δ

def spread (s δ : ℝ) (i : Fin k) := s+4*i.val*δ

theorem spaced {s : ℝ} (hδ : 0 < δ) (hd : spacing k δ < 1) {x : Fin k → ℝ}
    (hx : ∀ i, |x i - spread s δ i| < 2*δ) :
    Function.Injective fun i => Int.fract (x i) := by
  have hb (i : Fin k) : s-2*δ < x i ∧ x i < s-2*δ+1 := by
    have hn : (i.val:ℝ) < k := by exact_mod_cast i.isLt
    have hs := abs_lt.mp (hx i)
    unfold spacing at hd
    unfold spread at hs
    have : 0 ≤ (i.val:ℝ) * δ := by positivity
    constructor <;> nlinarith
  have hi : StrictMono x := by
    intro i j hij
    have hle : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hu := abs_lt.mp (hx i)
    have hv := abs_lt.mp (hx j)
    unfold spread at hu hv
    nlinarith
  intro i j he
  have he' := congrArg E he
  rw [E_fract,E_fract] at he'
  obtain ⟨n,hn⟩ := (E_eq _ _).mp he'
  have hlo : (-1:ℤ) < n := by exact_mod_cast (show (-1:ℝ) < n by linarith [hb i,hb j])
  have hhi : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith [hb i,hb j])
  exact hi.injective (by simpa [show n = 0 by omega] using hn)

theorem Bridge.force (he : Bridge A b l h p R z v r) (hg : GridSize (d+2) N δ)
    (hm : Clear (Fin.cons L m) (short (d+1) N)) (hsmall : spacing k δ < r/2)
    (ha : 0 < a) (ha' : a < δ) (hv : dist (a • velocity m L) v < r/2) (i : Fin k) :
    ∃ x : ℝ, |x - spread z.1.1 δ i| < 2*δ ∧ pts (extended A b m L) (E x) = 0 := by
  let y : Strip d := ((spread z.1.1 δ i,z.1.2),z.2)
  obtain ⟨t,w,hw,hwy⟩ := strip_visit hg hm y
  have hδ := hg.1
  have h₀ : dist y z = 4*i.val*δ := by
    have h' : 0 ≤ 4*(i.val:ℝ)*δ := by positivity
    simp [y,Prod.dist_eq,spread,abs_of_pos hδ,max_eq_left h']
  have he' : dist w z < r/2 := by
    have hi : (i.val:ℝ) < k := by exact_mod_cast i.isLt
    unfold spacing at hsmall
    have hn : 0 ≤ (k:ℝ)*δ := by positivity
    nlinarith [dist_triangle w y z]
  obtain ⟨u,hu,hu'⟩ := he.cross he' hv
  rw [smul_smul] at hu'
  refine ⟨_,?_,height_move A b hw hu'⟩
  rw [Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff] at hwy
  have hw' : |w.1.1 - spread z.1.1 δ i| < δ := by simpa only [Real.dist_eq] using hwy.1.1
  rw [abs_lt] at hw' ⊢
  constructor <;> nlinarith [hu.1,hu.2]

theorem Bridge.many (he : Bridge A b l h p R z v r) (hg : GridSize (d+2) N δ)
    (hm : Clear (Fin.cons L m) (short (d+1) N))
    (hd : spacing k δ < 1) (hsmall : spacing k δ < r/2)
    (ha : 0 < a) (ha' : a < δ) (hv : dist (a • velocity m L) v < r/2) :
    ∃ f : Fin k → ℝ, Function.Injective f ∧
      ∀ i, f i ∈ unitInterval ∧ graph A b (f i) (line m (f i)) (L*f i) = 0 := by
  choose x hx ht using he.force hg hm hsmall ha ha' hv
  refine ⟨_,spaced hg.1 hd hx,fun i => ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩⟩
  rw [graph_line,E_fract,ht]

end
end Frequency

/-
# Finite crossing data and rational cones of integer directions
-/
namespace Frequency
noncomputable section
open Filter Topology
variable {d N M k s s' : ℕ} {I : Type} [Fintype I] {A : I → Form d} {b : I → ℤ}
  {m : Lattice d} {L : ℤ} {δ l h R r : ℝ} {z v : Strip d} {p : Point d}

abbrev Center (d : ℕ) := Form d × ℤ

def realCenter (j : Center d) : Strip d := ((j.1.1,fun i => j.1.2 i),j.2)

def mesh (M : ℕ) : ℝ := 1 / ((M:ℝ)+1)

theorem mesh_pos (M : ℕ) : 0 < mesh M := by unfold mesh;positivity

theorem mesh_le (M : ℕ) : mesh M ≤ 1 := by
  rw [mesh,div_le_iff₀ (by positivity : 0 < (M:ℝ)+1)]
  simp

theorem center_exists (v : Strip d) (hδ : 0 < δ) :
    ∃ j : Center d, dist v (δ • realCenter j) < δ := by
  let x := δ⁻¹ • v
  let j : Center d := ((round x.1.1,fun i => round (x.1.2 i)),round x.2)
  have hl (a : ℝ) : dist a (round a:ℝ) < 1 :=
    by rw [Real.dist_eq];exact (abs_sub_round a).trans_lt (by norm_num)
  have h : dist x (realCenter j) < 1 := by
    rw [Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff,dist_pi_lt_iff zero_lt_one]
    exact ⟨⟨hl _,fun _ => hl _⟩,hl _⟩
  refine ⟨j,?_⟩
  have hd := (dist_smul_le δ x (realCenter j)).trans_lt
    (mul_lt_mul_of_pos_left h (norm_pos_iff.mpr hδ.ne'))
  rwa [show δ • x = v from smul_inv_smul₀ hδ.ne' _,Real.norm_eq_abs,
    abs_of_pos hδ,mul_one] at hd

def Window (s k : ℕ) (A : I → Form d) (b : I → ℤ) (δ : ℝ) (j : Center d) : Prop :=
  ‖realCenter j‖ ≤ s ∧ spacing k δ < 1 ∧
    ∃ l h p R z v r, ‖(l,h,p,R,z,v,r)‖ ≤ (s:ℝ) ∧
      Bridge A b l h p R z v r ∧ spacing k δ < r/2 ∧ dist v (δ • realCenter j) < δ

def Cone (m : Lattice d) (L : ℤ) (δ : ℝ) (j : Center d) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < δ ∧ dist (a • velocity m L) (δ • realCenter j) < δ

def BoxCross (s k : ℕ) (A : I → Form d) (b : I → ℤ) (m : Lattice d) (L : ℤ) : Prop :=
  ∃ N ≤ s, ∃ M ≤ s, GridSize (d+2) N (mesh M) ∧ Clear (Fin.cons L m) (short (d+1) N) ∧
    ∃ j, Window s k A b (mesh M) j ∧ Cone m L (mesh M) j

theorem Window.mono {j : Center d} (h : Window s k A b δ j) (hs : s ≤ s') :
    Window s' k A b δ j := by
  obtain ⟨hc,ht,l,u,p,R,z,v,r,hh,hb⟩ := h
  exact ⟨hc.trans (Nat.cast_le.mpr hs),ht,l,u,p,R,z,v,r,hh.trans (Nat.cast_le.mpr hs),hb⟩

theorem BoxCross.mono (h : BoxCross s k A b m L) (hs : s ≤ s') :
    BoxCross s' k A b m L := by
  obtain ⟨N,hN,M,hM,hg,hm,j,hw,hc⟩ := h
  exact ⟨N,hN.trans hs,M,hM.trans hs,hg,hm,j,hw.mono hs,hc⟩

theorem BoxCross.sound (h : BoxCross s k A b m L) :
    ∃ f : Fin k → ℝ, Function.Injective f ∧
      ∀ i, f i ∈ unitInterval ∧ graph A b (f i) (line m (f i)) (L*f i) = 0 := by
  obtain ⟨N,-,M,-,hg,hm,j,⟨-,hd,l,u,p,R,z,v,r,-,hb,hr,hv⟩,a,ha,ha',he⟩ := h
  refine hb.many hg hm hd hr ha ha' ?_
  have hδ : 0 < mesh M := mesh_pos _
  apply (dist_triangle_right _ _ (mesh M • realCenter j)).trans_lt
  unfold spacing at hr
  have hn : 0 ≤ (k:ℝ)*mesh M := by positivity
  linarith

theorem Bridge.window (hb : Bridge A b l h p R z v r) (k : ℕ) :
    ∃ (s M N : ℕ) (j : Center d), N ≤ s ∧ M ≤ s ∧ GridSize (d+2) N (mesh M) ∧
      Window s k A b (mesh M) j ∧ dist v (mesh M • realCenter j) < mesh M := by
  have ht : Tendsto (fun M => spacing k (mesh M)) atTop (𝓝 0) := by
    simpa [spacing,mesh] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (5*((k:ℝ)+1))
  obtain ⟨M,hM⟩ := (ht.eventually (gt_mem_nhds
    (lt_min zero_lt_one (half_pos hb.pos)))).exists
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hM
  obtain ⟨N,hN⟩ := grid_exists (d+2) (mesh_pos M) (mesh_le M)
  obtain ⟨j,hj⟩ := center_exists v (mesh_pos M)
  obtain ⟨s,hs⟩ := exists_nat_gt (max ‖realCenter j‖ ‖(l,h,p,R,z,v,r)‖)
  let S := max (max M N) s
  have hh : max ‖realCenter j‖ ‖(l,h,p,R,z,v,r)‖ ≤ (S:ℝ) :=
    hs.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  exact ⟨S,M,N,j,by unfold S;omega,by unfold S;omega,hN,⟨(max_le_iff.mp hh).1,h₁,
    l,h,p,R,z,v,r,(max_le_iff.mp hh).2,hb,h₂,hj⟩,hj⟩

end
end Frequency

/-
# Limits of integer directions
-/
namespace Frequency
noncomputable section
open Filter Topology
variable {d : ℕ} {U : Ultrafilter ℕ} {I : Type} [Fintype I]
  {A : I → Form d} {b : I → ℤ}

def Escapes (U : Ultrafilter ℕ) (m : ℕ → Lattice d) : Prop :=
  ∀ a : Form d, a ≠ 0 → ∀ᶠ i in U, evalI a (m i) ≠ 0

theorem Escapes.clear {m : ℕ → Lattice d} (h : Escapes U m) (S : Finset (Form d)) :
    ∀ᶠ i in U, Clear (m i) S := by
  refine (eventually_all_finset _).mpr fun a _ => ?_
  by_cases ha : a = 0
  · exact Eventually.of_forall fun _ h => (h ha).elim
  exact (h a ha).mono fun _ e _ => e

variable {m : ℕ → Lattice d} {L : ℕ → ℤ} {v : Strip d}

structure Flight (U : Ultrafilter ℕ) (m : ℕ → Lattice d) (L : ℕ → ℤ) (v : Strip d)
    (a : ℕ → ℝ) : Prop where
  pos : ∀ᶠ i in U, 0 < a i
  small : Tendsto a U (𝓝 0)
  limit : Tendsto (fun i => a i • velocity (m i) (L i)) U (𝓝 v)

theorem Flight.scaled {a : ℕ → ℝ} (h : Flight U m L v a) {t : ℝ} (ht : 0 < t) :
    Flight U m L (t • v) (fun i => t * a i) := by
  refine ⟨h.pos.mono fun _ hi => mul_pos ht hi,?_,?_⟩
  · simpa using h.small.const_mul t
  simpa only [smul_smul] using h.limit.const_smul t

theorem Flight.cross {a : ℕ → ℝ} (h : Flight U m L v a)
    (hm : Escapes U (fun i => Fin.cons (L i) (m i)))
    {l u R r : ℝ} {p : Point d} {z : Strip d}
    (he : Bridge A b l u p R z v r) (k : ℕ) :
    ∃ s : ℕ, ∀ᶠ i in U, BoxCross s k A b (m i) (L i) := by
  obtain ⟨s,M,N,j,hN,hM,hg,hw,hv⟩ := he.window k
  have hn := h.limit.eventually (Metric.isOpen_ball.mem_nhds
    (show v ∈ Metric.ball (mesh M • realCenter j) (mesh M) from hv))
  refine ⟨s,?_⟩
  filter_upwards [hn,h.pos,h.small.eventually (gt_mem_nhds (mesh_pos M)),
    hm.clear (short (d+1) N)] with i hi hp ha hc
  exact ⟨N,hN,M,hM,hg,hc,j,hw,_,hp,ha,hi⟩

theorem Flight.no_bridge {a : ℕ → ℝ} (h : Flight U m L v a)
    (hm : Escapes U (fun i => Fin.cons (L i) (m i))) {k : ℕ}
    (hno : ∀ s, ∀ᶠ i in U, ¬ BoxCross s k A b (m i) (L i)) :
    NoBridge A b v := by
  intro t ht l u p R w r hb
  obtain ⟨s,hs⟩ := (h.scaled ht).cross hm hb k
  obtain ⟨i,hi,h'⟩ := (hs.and (hno s)).exists
  exact h' hi

end
end Frequency

/-
# Splitting off one integral direction
-/
namespace Frequency
noncomputable section
variable {d : ℕ} {I : Type} [Fintype I]

structure Chart (d : ℕ) where
  pivot : Fin (d+1)
  dir : Lattice (d+1)
  start : ℤ
  pos : 0 < dir pivot

namespace Chart
variable (C : Chart d)

def join (m : Lattice d) (L : ℤ) : Lattice (d+1) :=
  fun i => C.pivot.insertNth (α := fun _ => ℤ) C.start m i + C.dir i * L

def place (t : ℝ) (x : Angles d) (s : ℝ) : Angles (d+1) :=
  fun i => C.pivot.insertNth (α := fun _ => ℝ) (C.start*t) x i + C.dir i*s

def peel (a : Form (d+1)) : Form d :=
  (a.1 + a.2 C.pivot * C.start,fun j => a.2 (C.pivot.succAbove j))

def pitch (a : Form (d+1)) : ℤ := a.2 ⬝ᵥ C.dir

def base (A : I → Form (d+1)) : I → Form d := C.peel ∘ A

def last (A : I → Form (d+1)) : I → ℤ := C.pitch ∘ A

theorem pivot_value (m : Lattice d) (L : ℤ) :
    C.join m L C.pivot = C.start + C.dir C.pivot * L := by simp [join]

theorem rest_value (m : Lattice d) (L : ℤ) (i : Fin d) :
    C.join m L (C.pivot.succAbove i) = m i + C.dir (C.pivot.succAbove i)*L := by simp [join]

theorem val (a : Form (d+1)) (m : Lattice d) (L : ℤ) :
    evalI a (C.join m L) = evalI (C.peel a) m + C.pitch a * L := by
  simp only [evalI,dotProduct,join,pitch,peel,mul_add,Finset.sum_add_distrib,
    Finset.sum_mul]
  rw [Fin.sum_univ_succAbove (fun i =>
    a.2 i * C.pivot.insertNth (α := fun _ => ℤ) C.start m i) C.pivot]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,mul_assoc]
  ring

theorem real_val (a : Form (d+1)) (t : ℝ) (x : Angles d) (s : ℝ) :
    evalR a t (C.place t x s) = evalR (C.peel a) t x + C.pitch a*s := by
  simp only [evalR,dotProduct,place,pitch,peel,Int.cast_add,Int.cast_sum,Int.cast_mul,
    mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Fin.sum_univ_succAbove (fun i =>
    a.2 i * C.pivot.insertNth (α := fun _ => ℝ) (C.start*t) x i) C.pivot]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,mul_assoc]
  ring

theorem graph_eq (A : I → Form (d+1)) (t : ℝ) (x : Angles d) (s : ℝ) :
    graph (C.base A) (C.last A) t x s = torus A t (C.place t x s) :=
  Finset.sum_congr rfl fun _ _ => by rw [C.real_val]; rfl

theorem along (A : I → Form (d+1)) (m : Lattice d) (L : ℤ) (t : ℝ) :
    graph (C.base A) (C.last A) t (line m t) (L*t) = restricted A (C.join m L) t := by
  rw [graph_line,restriction_pts]
  congr 1
  funext i
  exact (C.val _ _ _).symm

theorem onto (t : ℝ) (y : Angles (d+1)) : ∃ x s, C.place t x s = y := by
  let s := (y C.pivot - C.start*t) / C.dir C.pivot
  let x (j) := y (C.pivot.succAbove j) - C.dir (C.pivot.succAbove j)*s
  refine ⟨x,s,?_⟩
  funext i
  cases i using Fin.succAboveCases C.pivot
  · have hn : (C.dir C.pivot:ℝ) ≠ 0 := by exact_mod_cast C.pos.ne'
    simp only [place,Fin.insertNth_apply_same,s,mul_div_cancel₀ _ hn]
    ring
  · simp [place,x]

theorem forced_eq (A : I → Form (d+1)) :
    forced (project (C.base A) (C.last A)) = forced A := by
  ext t
  simp only [forced,Set.mem_ofPred_eq,project_iff,graph_eq]
  refine and_congr_right fun _ => ⟨fun he y => ?_,fun he _ _ => he _⟩
  obtain ⟨x,s,rfl⟩ := C.onto t y
  exact he x s

theorem zero_of_pitch {a : Form (d+1)} (ha : C.pitch a = 0)
    (hb : C.peel a = 0) : a = 0 := by
  have hx (i : Fin d) : a.2 (C.pivot.succAbove i) = 0 :=
    congrArg (fun x : Form d => x.2 i) hb
  have he : a.2 C.pivot = 0 := by
    rw [pitch,dotProduct,Fin.sum_univ_succAbove _ C.pivot] at ha
    simpa only [hx,zero_mul,Finset.sum_const_zero,add_zero,mul_eq_zero,
      or_iff_left C.pos.ne'] using ha
  apply Prod.ext
  · simpa [peel,he] using congrArg Prod.fst hb
  funext i
  cases i using Fin.succAboveCases C.pivot
  · exact he
  · exact hx _

end Chart
end
end Frequency

/-
# Inverting a chart up to the pivot multiplier
-/
namespace Frequency
noncomputable section
open Filter
variable {d : ℕ}

namespace Chart
variable (C : Chart d)

def correction (a : Form (d+1)) :=
  a.2 0 - ∑ i : Fin d, a.2 i.succ * C.dir (C.pivot.succAbove i)

def back (a : Form (d+1)) : Form (d+1) :=
  (C.dir C.pivot * a.1 - C.correction a * C.start,
    C.pivot.insertNth (C.correction a) (fun i => C.dir C.pivot * a.2 i.succ))

theorem pitch_back (a : Form (d+1)) :
    C.pitch (C.back a) = C.dir C.pivot * a.2 0 := by
  rw [pitch,dotProduct,Fin.sum_univ_succAbove _ C.pivot]
  simp only [back,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,correction,
    mul_assoc,←Finset.mul_sum]
  ring

theorem peel_back (a : Form (d+1)) :
    C.peel (C.back a) = times (C.dir C.pivot) (a.1,fun j => a.2 j.succ) := by
  simp [peel,back,times]

theorem back_val (a : Form (d+1)) (m : Lattice d) (L : ℤ) :
    evalI (C.back a) (C.join m L) = C.dir C.pivot * evalI a (Fin.cons L m) := by
  rw [val,peel_back,pitch_back,times_int]
  conv_rhs => rw [evalI,dotProduct,Fin.sum_univ_succ]
  simp only [evalI,dotProduct,Fin.cons_zero,Fin.cons_succ]
  ring

theorem back_ne {a : Form (d+1)} (ha : a ≠ 0) : C.back a ≠ 0 := by
  intro he
  apply ha
  have hp := C.peel_back a
  have ht := C.pitch_back a
  rw [he] at hp ht
  have hu : a.2 0 = 0 := by simpa [pitch,C.pos.ne',eq_comm] using ht
  refine Prod.ext ?_ ?_
  · have hx := congrArg Prod.fst hp
    simpa [peel,times,eq_comm,C.pos.ne] using hx
  funext i
  cases i using Fin.cases with
  | zero => exact hu
  | succ j =>
    have hx := congrArg (fun a : Form d => a.2 j) hp
    simpa [peel,times,eq_comm,C.pos.ne] using hx

variable {U : Ultrafilter ℕ} {m : ℕ → Lattice d} {L : ℕ → ℤ} {y : ℕ → Lattice (d+1)}

theorem escapes (hy : Escapes U y) (he : ∀ᶠ i in U, y i = C.join (m i) (L i)) :
    Escapes U (fun i => Fin.cons (L i) (m i)) := by
  intro a ha
  filter_upwards [hy _ (C.back_ne ha),he] with i hi h
  rw [h,C.back_val] at hi
  exact right_ne_zero_of_mul hi

end Chart

theorem Escapes.tail {U : Ultrafilter ℕ} {m : ℕ → Lattice d} {L : ℕ → ℤ}
    (h : Escapes U (fun i => Fin.cons (L i) (m i))) : Escapes U m := by
  intro a ha
  let u : Form (d+1) := (a.1,Fin.cons 0 a.2)
  have hu : u ≠ 0 := by
    intro he
    apply ha
    refine Prod.ext (show u.1 = (0 : Form (d+1)).1 from congrArg Prod.fst he) ?_
    funext j
    simpa [u] using congrArg (fun b : Form (d+1) => b.2 j.succ) he
  filter_upwards [h _ hu] with i hi
  rw [evalI,dotProduct,Fin.sum_univ_succ] at hi
  simpa [u,evalI,dotProduct] using hi

end
end Frequency

/-
# Congruence classes in a chart
-/
namespace Frequency.Chart
noncomputable section
variable {d q : ℕ} (C : Chart d)

def step := (C.dir C.pivot).toNat

theorem step_int : (C.step:ℤ) = C.dir C.pivot := Int.toNat_of_nonneg C.pos.le

theorem step_pos : 0 < C.step := by have := C.step_int; have := C.pos; omega

theorem join_same {m n : Lattice d} {L K : ℤ} (h : Same q m n) (hl : L ≡ K [ZMOD (q:ℤ)]) :
    Same q (C.join m L) (C.join n K) := by
  intro i
  cases i using Fin.succAboveCases C.pivot with
  | x =>
    rw [C.pivot_value,C.pivot_value]
    exact (Int.ModEq.refl _).add (hl.mul_left _)
  | p j =>
    rw [C.rest_value,C.rest_value]
    exact (h _).add (hl.mul_left _)

def lower (y : Lattice (d+1)) (L : ℤ) : Lattice d :=
  fun i => y (C.pivot.succAbove i) - C.dir (C.pivot.succAbove i)*L

theorem lower_eq {y : Lattice (d+1)} {L : ℤ}
    (h : y C.pivot = C.start + C.dir C.pivot * L) :
    y = C.join (C.lower y L) L := by
  funext i
  cases i using Fin.succAboveCases C.pivot
  · rw [pivot_value,h]
  · rw [rest_value,lower,sub_add_cancel]

theorem lift_same {y : Lattice (d+1)} {m : Lattice d} {L : ℤ}
    (h : Same (C.step*q) y (C.join m L)) :
    ∃ n : Lattice d, ∃ K : ℤ, y = C.join n K ∧ Same q n m := by
  have hh := (h C.pivot).symm
  rw [pivot_value,Nat.cast_mul,C.step_int,Int.modEq_iff_dvd] at hh
  obtain ⟨a,ha⟩ := hh
  let K := L + q*a
  have hy : y C.pivot = C.start + C.dir C.pivot * K := by unfold K;linear_combination ha
  have he : K ≡ L [ZMOD (q:ℤ)] := by unfold K Int.ModEq;rw [Int.add_mul_emod_self_left]
  refine ⟨_,K,C.lower_eq hy,fun i => ?_⟩
  have hi := h.of_dvd (dvd_mul_left q C.step) (C.pivot.succAbove i)
  rw [C.rest_value] at hi
  simpa [lower] using hi.sub (he.mul_left (C.dir (C.pivot.succAbove i)))

end
end Frequency.Chart

/-
# Normalized limiting directions
-/
namespace Frequency
noncomputable section
open Filter Topology
variable {d : ℕ} {U : Ultrafilter ℕ}

def castVec (m : Lattice d) : Angles d := fun i => m i

def coord (i : Fin d) : Form d := (0,Pi.single i 1)

theorem coord_val (m : Lattice d) (i : Fin d) : evalI (coord i) m = m i := by
  simp [coord,evalI]

theorem Escapes.coord {m : ℕ → Lattice d} (h : Escapes U m) (j : Fin d) (n : ℤ) :
    ∀ᶠ i in U, m i j ≠ n := by
  let a : Form d := Frequency.coord j - (n,0)
  have ha : a ≠ 0 := by
    intro he
    have hh := congrArg (fun x : Form d => x.2 j) he
    simp [a,Frequency.coord] at hh
  filter_upwards [h _ ha] with i hi
  rw [show a = _ from rfl,eval_sub,coord_val] at hi
  simpa [evalI,sub_eq_zero] using hi

theorem Escapes.norm {m : ℕ → Lattice (d+1)} (h : Escapes U m) :
    Tendsto (fun i => ‖castVec (m i)‖) U atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have he : ∀ᶠ i in U, ∀ n ∈ Set.Icc (-⌈b⌉) ⌈b⌉, m i 0 ≠ n :=
    (eventually_all_finite (Set.finite_Icc _ _)).mpr fun n _ => h.coord 0 n
  filter_upwards [he] with i hi
  apply le_trans _ (norm_le_pi_norm _ 0)
  by_contra! hn
  change ‖((m i 0:ℤ):ℝ)‖ < b at hn
  rw [Real.norm_eq_abs,abs_lt] at hn
  have hm := Int.le_ceil b
  exact hi (m i 0) ⟨by exact_mod_cast (show -(⌈b⌉:ℝ) ≤ m i 0 by linarith),
    by exact_mod_cast (show (m i 0:ℝ) ≤ ⌈b⌉ by linarith)⟩ rfl

structure Normalized (U : Ultrafilter ℕ) (m : ℕ → Lattice d)
    (a : ℕ → ℝ) (x : Angles d) : Prop where
  pos : ∀ᶠ i in U, 0 < a i
  small : Tendsto a U (𝓝 0)
  along : Tendsto (fun i => a i • castVec (m i)) U (𝓝 x)
  ne : x ≠ 0

theorem Escapes.normalize {m : ℕ → Lattice (d+1)} (h : Escapes U m) :
    ∃ a x, Normalized U m a x := by
  let a (i : ℕ) := ‖castVec (m i)‖⁻¹
  let v (i : ℕ) := a i • castVec (m i)
  have he : ∀ᶠ i in U, 0 < ‖castVec (m i)‖ := h.norm.eventually (eventually_gt_atTop _)
  have hs : ∀ᶠ i in U, v i ∈ Metric.sphere 0 1 := by
    filter_upwards [he] with i hi
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (norm_pos_iff.mp hi)
  have hm : (Ultrafilter.map v U : Filter (Angles (d+1))) ≤ 𝓟 (Metric.sphere 0 1) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact hs
  obtain ⟨x,hx,ht⟩ := (isCompact_sphere _ _).ultrafilter_le_nhds _ hm
  rw [Ultrafilter.coe_map] at ht
  refine ⟨a,x,he.mono (fun _ hi => inv_pos.mpr hi),h.norm.inv_tendsto_atTop,ht,?_⟩
  exact norm_ne_zero_iff.mp (by rw [Metric.mem_sphere,dist_zero_right] at hx;rw [hx];simp)

theorem Normalized.coord {m : ℕ → Lattice d} {a : ℕ → ℝ} {x : Angles d}
    (h : Normalized U m a x) (j : Fin d) :
    Tendsto (fun i => a i * m i j) U (𝓝 (x j)) :=
  (tendsto_pi_nhds.mp h.along) j

end
end Frequency

/-
# Choosing a rational direction preserving all linear dependencies
-/
namespace Frequency
noncomputable section
open Filter Topology
variable {d : ℕ} {U : Ultrafilter ℕ}

theorem clear_rat (x : Fin d → ℚ) :
    ∃ (n : ℕ) (_ : 0 < n) (u : Lattice d), ∀ i, (u i:ℚ) = n*x i := by
  let n := ∏ i, (x i).den
  have hn : 0 < n := Finset.prod_pos (fun i _ => (x i).den_pos)
  have he (i) : ∃ z : ℤ, (z:ℚ) = n*x i := by
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    change n = (x i).den * k at hk
    refine ⟨k*(x i).num,?_⟩
    have ht := Rat.num_div_den (x i)
    rw [div_eq_iff (by exact_mod_cast (x i).den_ne_zero)] at ht
    rw [hk]
    push_cast
    rw [ht]
    ring
  choose u hu using he
  exact ⟨n,hn,u,hu⟩

def speed (c : Lattice d) (x : Angles d) := ∑ i, c i * x i

theorem direction {x : Angles d} (hx : x ≠ 0) :
    ∃ (p : Fin d) (u : Lattice d), 0 < u p ∧
      ∀ c : Lattice d, speed c x = 0 → c ⬝ᵥ u = 0 := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hx
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ (show x p ≠ 0 from hp)
  obtain ⟨n,hn,u,hu⟩ := clear_rat (fun i => f (x i))
  refine ⟨p,u,?_,fun c hc => ?_⟩
  · have : (0:ℚ) < u p := by rw [hu,hf,mul_one];exact_mod_cast hn
    exact_mod_cast this
  have he := congrArg f hc
  unfold speed at he
  have hmap (i) : f (c i * x i) = (c i:ℚ)*f (x i) := by
    simpa only [zsmul_eq_mul] using map_zsmul f (c i) (x i)
  rw [map_sum,map_zero] at he
  simp_rw [hmap] at he
  apply Int.cast_injective (α := ℚ)
  rw [dotProduct,Int.cast_sum,Int.cast_zero]
  calc
    _ = (n:ℚ) * ∑ i, (c i:ℚ)*f (x i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul,hu];ring
    _ = 0 := by rw [he,mul_zero]

namespace Chart
variable (C : Chart d)

def drift (x : Angles (d+1)) : Strip d :=
  let s := x C.pivot / C.dir C.pivot
  ((0,fun j => x (C.pivot.succAbove j) - C.dir (C.pivot.succAbove j)*s),s)

theorem recover (x : Angles (d+1)) :
    C.place (C.drift x).1.1 (C.drift x).1.2 (C.drift x).2 = x := by
  funext i
  cases i using Fin.succAboveCases C.pivot
  · have hn : (C.dir C.pivot:ℝ) ≠ 0 := by exact_mod_cast C.pos.ne'
    simp [place,drift,mul_div_cancel₀ _ hn]
  · simp [place,drift]

theorem separates {I : Type} (A : I → Form (d+1)) {x : Angles (d+1)}
    (h : ∀ c : Lattice (d+1), speed c x = 0 → c ⬝ᵥ C.dir = 0) :
    Separates (C.base A) (C.last A) (C.drift x) := by
  intro i j he
  have hphase (i) : phase (C.base A) (C.last A) (C.drift x) i = speed (A i).2 x := by
    simp only [phase,base,last,Function.comp_apply,←C.real_val,C.recover]
    simp [evalR,speed,drift]
  rw [hphase,hphase] at he
  have hx : speed ((A i).2-(A j).2) x = 0 := by
    simpa only [speed,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib] using
      sub_eq_zero.mpr he
  have hs := h _ hx
  rw [sub_dotProduct] at hs
  exact sub_eq_zero.mp hs

end Chart
end
end Frequency

/-
# The chart attached to a limiting direction
-/
namespace Frequency
noncomputable section
open Filter Topology
variable {d : ℕ} {U : Ultrafilter ℕ}
  {y : ℕ → Lattice (d+1)} {m : ℕ → Lattice d} {L : ℕ → ℤ}
  {x : Angles (d+1)} {a : ℕ → ℝ}

theorem Chart.flight (C : Chart d) (hy : Normalized U y a x)
    (he : ∀ᶠ i in U, y i = C.join (m i) (L i)) : Flight U m L (C.drift x) a := by
  let s := x C.pivot / C.dir C.pivot
  have ht : Tendsto (fun i => a i * L i) U (𝓝 s) := by
    have hu := ((hy.coord C.pivot).sub (hy.small.mul_const (C.start:ℝ))).div_const
      (C.dir C.pivot:ℝ)
    rw [zero_mul,sub_zero] at hu
    apply hu.congr'
    filter_upwards [he] with i hi
    rw [hi,C.pivot_value]
    have hn : (C.dir C.pivot:ℝ) ≠ 0 := by exact_mod_cast C.pos.ne'
    push_cast
    field_simp
    ring
  have hv : Tendsto (fun i => a i • castVec (m i)) U (𝓝 (C.drift x).1.2) := by
    rw [tendsto_pi_nhds]
    intro j
    let k := C.pivot.succAbove j
    apply ((hy.coord k).sub (ht.const_mul (C.dir k:ℝ))).congr'
    filter_upwards [he] with i hi
    change a i * y i (C.pivot.succAbove j) - _ = a i * m i j
    rw [hi,C.rest_value]
    push_cast
    unfold k
    ring
  refine ⟨hy.pos,hy.small,?_⟩
  apply ((hy.small.prodMk_nhds hv).prodMk_nhds ht).congr'
  exact Eventually.of_forall fun i => by simp [velocity]; rfl

theorem residue_stable (U : Ultrafilter ℕ) (f : ℕ → ℤ) (q : ℤ) (hq : 0 < q) :
    ∃ r : ℤ, ∀ᶠ i in U, f i % q = r := by
  have h : ∀ᶠ i in U, ∃ r ∈ Set.Ico 0 q, f i % q = r :=
    Eventually.of_forall fun i =>
      ⟨_,⟨Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq⟩,rfl⟩
  obtain ⟨r,-,hr⟩ := (Ultrafilter.eventually_exists_mem_iff
    (Set.finite_Ico _ _)).mp h
  exact ⟨r,hr⟩

theorem Escapes.route (h : Escapes U y) {I : Type} (A : I → Form (d+1)) :
    ∃ (C : Chart d) (m : ℕ → Lattice d) (L : ℕ → ℤ) (v : Strip d) (a : ℕ → ℝ),
      (∀ᶠ i in U, y i = C.join (m i) (L i)) ∧
      Escapes U (fun i => Fin.cons (L i) (m i)) ∧ Flight U m L v a ∧
      Separates (C.base A) (C.last A) v := by
  obtain ⟨w,z,hw⟩ := h.normalize
  obtain ⟨p,u,hu,hs⟩ := direction hw.ne
  obtain ⟨r,hr⟩ := residue_stable U (fun i => y i p) (u p) hu
  let C : Chart d := ⟨p,u,r,hu⟩
  let K (i) := y i p / u p
  let n (i) := C.lower (y i) (K i)
  have he : ∀ᶠ i in U, y i = C.join (n i) (K i) := by
    filter_upwards [hr] with i hi
    apply C.lower_eq
    change y i p = r + u p * (y i p / u p)
    rw [←hi,Int.emod_add_mul_ediv]
  exact ⟨C,n,K,C.drift z,w,he,C.escapes h he,C.flight hw he,C.separates A hs⟩

end
end Frequency

/-
# A recursive family of lower certificates for crossings
-/
namespace Frequency
noncomputable section
open Filter
variable {d s k : ℕ} {I : Type} [Fintype I] {A : I → Form d}
  {m : Lattice d} {U : Ultrafilter ℕ}

def Chart.size (C : Chart d) := rowSize (C.start,C.dir)

def Chart.next (C : Chart d) (A : I → Form (d+1)) :=
  project (C.base A) (C.last A)

def Detect (s k : ℕ) : (d : ℕ) → {I : Type} → [Fintype I] →
    (I → Form d) → Lattice d → Prop
  | 0,_,_,_,_ => False
  | d+1,_,_,A,y =>
    ∃ (C : Chart d) (_ : C.size ≤ s) (m : Lattice d) (L : ℤ), y = C.join m L ∧
      (BoxCross s k (C.base A) (C.last A) m L ∨ Detect s k d (C.next A) m)

theorem Detect.mono {s' : ℕ} (he : Detect s k d A m) (hs : s ≤ s') :
    Detect s' k d A m := by
  induction d generalizing I with
  | zero => exact he
  | succ d ih =>
    rw [Detect] at he ⊢
    obtain ⟨C,hC,u,L,h,ha⟩ := he
    exact ⟨C,hC.trans hs,u,L,h,ha.imp (fun z => z.mono hs) (fun z => ih z)⟩

theorem Detect.witness (he : Detect s k d A m) :
    ∃ f : Fin k → ℝ, Function.Injective f ∧ ∀ i, f i ∈ zeros A m := by
  induction d generalizing I with
  | zero => exact False.elim he
  | succ d ih =>
    rw [Detect] at he
    obtain ⟨C,-,u,L,rfl,h|h⟩ := he
    · obtain ⟨f,hf,hh⟩ := h.sound
      exact ⟨f,hf,fun i => ⟨(hh i).1,(C.along _ _ _ _).symm.trans (hh i).2⟩⟩
    obtain ⟨f,hf,hh⟩ := ih h
    refine ⟨f,hf,fun i => ⟨(hh i).1,(C.along _ _ _ _).symm.trans ?_⟩⟩
    exact (project_iff _ _ _ _).mp ((torus_line _ _ _).trans (hh i).2) _

theorem Detect.sound [Nonempty I] (he : Detect s k d A m) :
    k ≤ (zeros A m).ncard := by
  obtain ⟨f,hf,hh⟩ := he.witness
  have hle := Set.ncard_le_ncard_of_injOn f (s := Set.univ) (fun i _ => hh i) hf.injOn
    (zeros_finite A m)
  simpa using hle

def Quiet (U : Ultrafilter ℕ) (k : ℕ) (A : I → Form d) (y : ℕ → Lattice d) :=
  ∀ s, ∀ᶠ i in U, ¬ Detect s k d A (y i)

theorem Quiet.pass {A : I → Form (d+1)} {y : ℕ → Lattice (d+1)}
    {u : ℕ → Lattice d} {L : ℕ → ℤ} {C : Chart d}
    (h : Quiet U k A y) (he : ∀ᶠ i in U, y i = C.join (u i) (L i)) :
    (∀ s, ∀ᶠ i in U, ¬BoxCross s k (C.base A) (C.last A) (u i) (L i)) ∧
      Quiet U k (C.next A) u := by
  constructor
  · intro t
    filter_upwards [he,h (max t C.size)] with i hi hn
    intro hp
    apply hn
    rw [Detect]
    exact ⟨C,le_max_right _ _,_,_,hi,.inl (hp.mono (le_max_left _ _))⟩
  intro t
  filter_upwards [he,h (max t C.size)] with i hi hn
  intro hp
  apply hn
  rw [Detect]
  exact ⟨C,le_max_right _ _,_,_,hi,.inr (hp.mono (le_max_left _ _))⟩

end
end Frequency

/-
# Dense approximation by slopes with only common and small-prime roots
-/
namespace Frequency
noncomputable section
open Filter
variable {d B c k : ℕ} {I : Type} [Fintype I] {U : Ultrafilter ℕ}

def Sparse (A : I → Form d) (B c : ℕ) (w : Lattice d) : Prop :=
  ∀ u, Same c u w → ∀ b ≥ B, ∀ q, SmallOrder b q → ∀ S : Finset (Form d),
    ∃ m, Same q m u ∧ Clear m S ∧ zeros A m ⊆ forced A ∪ torRoots A m b

theorem sparse_zero (A : I → Form 0) (w : Lattice 0) : Sparse A 0 1 w := by
  intro u _ b _ q _ S
  refine ⟨u,fun _ => Int.ModEq.refl _,fun a _ ha he => ha ?_,?_⟩
  · exact Prod.ext (by simpa [evalI,dotProduct] using he) (Subsingleton.elim _ _)
  rintro t ⟨ht,hz⟩
  exact .inl ⟨ht,fun x => by rw [Subsingleton.elim x (line u t),torus_line];exact hz⟩

theorem Chart.lift_clear {C : Chart d} {m : Lattice d} {L : ℤ}
    {S : Finset (Form (d+1))} (h : Clear m (S.image C.peel))
    (hL : L ∉ S.image (fun a => -evalI (C.peel a) m / C.pitch a)) :
    Clear (C.join m L) S := by
  intro a ha hn he
  rw [C.val] at he
  by_cases hp : C.pitch a = 0
  · rw [hp,zero_mul,add_zero] at he
    exact h _ (Finset.mem_image_of_mem _ ha) (fun e => hn (C.zero_of_pitch hp e)) he
  apply hL
  apply Finset.mem_image.mpr
  refine ⟨a,ha,?_⟩
  rw [show -evalI (C.peel a) m = C.pitch a * L by linarith,Int.mul_ediv_cancel_left _ hp]

theorem Chart.pull_sparse [Nonempty I] {A : I → Form (d+1)} {w : Lattice d}
    {C : Chart d} {v : Strip d} (hn : NoBridge (C.base A) (C.last A) v)
    (hv : Separates (C.base A) (C.last A) v) (h : Sparse (C.next A) B c w) (L : ℤ) :
    Sparse A (max B (cutoff (C.last A))) (C.step*c) (C.join w L) := by
  intro y hy b hb q hq S
  obtain ⟨u,K,rfl,hu⟩ := C.lift_same hy
  obtain ⟨hg,N,hN⟩ := hn.rare hv
  let T := S.image C.peel ∪ minors (C.base A) (C.last A) ∪ short d N
  obtain ⟨m,hm,ht,hz⟩ := h u hu b (max_le_iff.mp hb).1 q hq T
  have h₁ : Clear m (S.image C.peel) :=
    fun a ha => ht a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
  have h₂ : Clear m (minors (C.base A) (C.last A)) :=
    fun a ha => ht a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
  have h₃ : Clear m (short d N) := fun a ha => ht a (Finset.mem_union_right _ ha)
  let bad := S.image (fun a => -evalI (C.peel a) m / C.pitch a)
  obtain ⟨M,hM,he,hr⟩ := choose_last hg h₂ (hN _ h₃) (max_le_iff.mp hb).2 hq K
    bad.finite_toSet
  refine ⟨C.join m M,C.join_same hm he,C.lift_clear h₁ hM,?_⟩
  intro t ht'
  have hu' : graph (C.base A) (C.last A) t (line m t) (M*t) = 0 :=
    (C.along A _ _ _).trans ht'.2
  rcases hr t ht'.1 hu' with hh|hh
  · have hx : t ∈ zeros (C.next A) m :=
      ⟨ht'.1,(torus_line _ _ _).symm.trans ((project_iff _ _ _ _).mpr hh)⟩
    rcases hz hx with hu''|hu''
    · left
      rw [←C.forced_eq]
      exact hu''
    exact .inr ⟨ht',hu''.2⟩
  exact .inr ⟨ht',hh⟩

theorem Quiet.sparse [Nonempty I] {A : I → Form d} {y : ℕ → Lattice d}
    (h : Quiet U k A y) (hy : Escapes U y) :
    ∃ B c : ℕ, 0 < c ∧ ∀ᶠ i in U, Sparse A B c (y i) := by
  induction d generalizing I with
  | zero => exact ⟨0,1,by norm_num,Eventually.of_forall fun _ => sparse_zero _ _⟩
  | succ d ih =>
    obtain ⟨C,m,L,v,a,he,hm,hf,hv⟩ := hy.route A
    obtain ⟨hx,hq⟩ := h.pass he
    have hn := hf.no_bridge hm hx
    let _ := pairs_nonempty (C.last A)
    obtain ⟨B,c,hc,hs⟩ := ih hq hm.tail
    refine ⟨max B (cutoff (C.last A)),C.step*c,Nat.mul_pos C.step_pos hc,?_⟩
    filter_upwards [he,hs] with i hi ht
    rw [hi]
    exact Chart.pull_sparse hn hv ht _

end
end Frequency

/-
# Removing exact affine relations from an arbitrary sequence
-/
namespace Frequency
noncomputable section
open Filter
variable {d n : ℕ} {U : Ultrafilter ℕ} {y : ℕ → Lattice d}

theorem stable_class (U : Ultrafilter ℕ) (y : ℕ → Lattice d) {q : ℤ} (hq : q ≠ 0)
    {P : ℕ → Prop} (hp : ∀ᶠ i in U, P i) :
    ∃ j, P j ∧ ∀ᶠ i in U, ∀ l, q ∣ y i l - y j l := by
  choose r hr using fun l => residue_stable U (fun i => y i l) |q| (abs_pos.mpr hq)
  have hu : ∀ᶠ i in U, ∀ l, y i l % |q| = r l := eventually_all.mpr hr
  obtain ⟨j,hj,hj'⟩ := (hp.and hu).exists
  refine ⟨j,hj,?_⟩
  filter_upwards [hu] with i hi
  intro l
  rw [←abs_dvd]
  exact Int.modEq_iff_dvd.mp ((hj' l).trans (hi l).symm)

theorem exact_relation (h : ¬Escapes U y) :
    ∃ (a : Form d) (p : Fin d), a.2 p ≠ 0 ∧ ∀ᶠ i in U, evalI a (y i) = 0 := by
  unfold Escapes at h
  push Not at h
  obtain ⟨a,ha,he⟩ := h
  have ht : ∀ᶠ i in U, evalI a (y i) = 0 := by
    exact he
  have hu : a.2 ≠ 0 := by
    intro hz
    obtain ⟨i,hi⟩ := ht.exists
    exact ha (Prod.ext (by simpa [evalI,hz] using hi) hz)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  exact ⟨a,j,hj,ht⟩

def collapse (a : Form (d+1)) (p : Fin (d+1)) (w : Lattice (d+1))
    (b : Form (d+1)) : Form d :=
  (evalI b w,fun j => b.2 (p.succAbove j)*a.2 p - b.2 p*a.2 (p.succAbove j))

theorem collapse_val {a : Form (d+1)} {p : Fin (d+1)} (hp : a.2 p ≠ 0)
    {w v : Lattice (d+1)} (hw : evalI a w = 0) (hv : evalI a v = 0)
    {m : Lattice d} (hm : ∀ j, v (p.succAbove j) - w (p.succAbove j) = a.2 p * m j)
    (b : Form (d+1)) : evalI b v = evalI (collapse a p w b) m := by
  have hd (c : Form (d+1)) : evalI c v - evalI c w =
      c.2 p * (v p - w p) + a.2 p * ∑ j, c.2 (p.succAbove j)*m j := by
    rw [evalI,evalI,add_sub_add_left_eq_sub,← dotProduct_sub,dotProduct,
      Fin.sum_univ_succAbove _ p]
    simp only [Pi.sub_apply,hm,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have ha := hd a
  rw [hw,hv,sub_zero,←mul_add] at ha
  have he := (mul_eq_zero.mp ha.symm).resolve_left hp
  conv_rhs => rw [collapse,evalI]
  apply sub_eq_iff_eq_add'.mp
  rw [hd b,dotProduct,show v p - w p = _ from eq_neg_of_add_eq_zero_left he]
  simp only [Finset.mul_sum,sub_mul,Finset.sum_sub_distrib,mul_neg,mul_assoc]
  rw [neg_add_eq_sub]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem collapse_sequence {y : ℕ → Lattice (d+1)} (h : ¬Escapes U y) :
    ∃ (f : Form (d+1) → Form d) (z : ℕ → Lattice d),
      ∀ᶠ i in U, ∀ b, evalI b (y i) = evalI (f b) (z i) := by
  obtain ⟨a,p,hp,he⟩ := exact_relation h
  obtain ⟨j,hj,hh⟩ := stable_class U y hp he
  let z (i : ℕ) (k : Fin d) := (y i (p.succAbove k) - y j (p.succAbove k)) / a.2 p
  refine ⟨collapse a p (y j),z,?_⟩
  filter_upwards [he,hh] with i hi hu
  exact collapse_val hp hj hi (fun k => (Int.mul_ediv_cancel' (hu _)).symm)

theorem remove_relations (U : Ultrafilter ℕ) (A : Fin n → Form d)
    (y : ℕ → Lattice d) :
    ∃ e ≤ d, ∃ (B : Fin n → Form e) (z : ℕ → Lattice e),
      Escapes U z ∧ ∀ᶠ i in U, coeffs A (y i) = coeffs B (z i) := by
  induction d with
  | zero =>
    refine ⟨0,le_rfl,A,y,?_,Eventually.of_forall fun _ => rfl⟩
    by_contra h
    obtain ⟨_,i,_⟩ := exact_relation h
    exact Fin.elim0 i
  | succ d ih =>
    by_cases hy : Escapes U y
    · exact ⟨_,le_rfl,A,y,hy,Eventually.of_forall fun _ => rfl⟩
    obtain ⟨f,v,hv⟩ := collapse_sequence hy
    obtain ⟨e,he,B,z,hz,h⟩ := ih (f ∘ A) v
    refine ⟨e,Nat.le_succ_of_le he,B,z,hz,?_⟩
    filter_upwards [hv,h] with i hi hi'
    exact (funext (fun j => hi (A j))).trans hi'

end
end Frequency

/-
# Passing to cosine sums
-/
namespace Frequency
noncomputable section
open Filter
variable {d n : ℕ} {A : Fin n → Form d} {m : Lattice d}

def signed (A : Fin n → Form d) : Fin n ⊕ Fin n → Form d :=
  Sum.elim A (fun i => times (-1) (A i))

def cosZeros (a : Lattice n) :=
  {t | t ∈ unitInterval ∧ ∑ i, Real.cos (2 * Real.pi * a i * t) = 0}

theorem pair_sum (x t : ℝ) :
    E (x*t) + E (-x*t) = 2 * (Real.cos (2 * Real.pi * x * t) : ℂ) := by
  rw [neg_mul,←E_con,E_real,Complex.exp_ofReal_mul_I,←mul_assoc]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem signed_eq (A : Fin n → Form d) (m : Lattice d) :
    zeros (signed A) m = cosZeros (coeffs A m) := by
  ext t
  simp only [zeros,cosZeros,Set.mem_ofPred_eq,restricted,Fintype.sum_sum_type,
    signed,Sum.elim_inl,Sum.elim_inr,times_int,neg_one_mul,Int.cast_neg,coeffs,
    ←Finset.sum_add_distrib,pair_sum,←Finset.mul_sum,←Complex.ofReal_sum]
  simp only [mul_eq_zero,or_iff_right (two_ne_zero : (2:ℂ) ≠ 0),Complex.ofReal_eq_zero]

theorem cosZeros_finite [NeZero n] (a : Lattice n) : (cosZeros a).Finite := by
  have he : coeffs coord a = a := funext fun _ => coord_val _ _
  rw [←he,←signed_eq]
  exact zeros_finite _ _

theorem Generic.inject [NeZero n] (h : Generic (signed A) m)
    (ha : Function.Injective A) : Function.Injective (coeffs A m) := by
  intro i j he
  apply ha
  exact h (.inl i) (.inl j) (by rw [eval_sub];exact sub_eq_zero.mpr he)

theorem Clear.generic {I : Type} [Fintype I] {A : I → Form d}
    (h : Clear m (Finset.univ.image (diff A))) : Generic A m :=
  fun i j he => by
    by_contra hn
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i,j))) (sub_ne_zero.mpr hn) he

def Family (n k : ℕ) : Prop := ∀ a : Lattice n, Function.Injective a → k ≤ (cosZeros a).ncard

theorem Sparse.gate [NeZero n] {B c k : ℕ} (hs : Sparse (signed A) B c m)
    (hc : 0 < c) (ha : Function.Injective A) (h : Family n k) :
    Gate (signed A) (max B c) c k m := by
  apply gate_of_dense hc (le_max_right _ _)
  intro u hu N hN
  obtain ⟨w,hw,hr,he⟩ := hs u hu _ (le_max_left _ _) N hN
    (Finset.univ.image (diff (signed A)))
  refine ⟨w,hw,?_⟩
  have hk := h _ (hr.generic.inject ha)
  rw [←signed_eq] at hk
  exact hk.trans (Set.ncard_le_ncard he
    ((zeros_finite (signed A) w).subset (Set.union_subset (forced_sub _ _)
      (fun _ ht => ht.1))))

end
end Frequency

/-
# Completeness of the lower certificates
-/
namespace Frequency
noncomputable section
open Filter
variable {s n k : ℕ}

def sizeRows {d : ℕ} (A : Fin n → Form d) := ∑ j, rowSize (A j)

def Certified (s k : ℕ) (a : Lattice n) : Prop :=
  ∃ d ≤ n, ∃ A : Fin n → Form d, sizeRows A ≤ s ∧ ∃ m : Lattice d,
    coeffs A m = a ∧ (Detect s k d (signed A) m ∨
      (Generic (signed A) m ∧ ∃ B ≤ s, ∃ c ≤ s, Gate (signed A) B c k m))

def Covers (s n k : ℕ) : Prop :=
  ∀ a : Lattice n, Function.Injective a → Certified s k a

theorem Certified.mono {a : Lattice n} {s' : ℕ} (h : Certified s k a) (hs : s ≤ s') :
    Certified s' k a := by
  obtain ⟨d,hd,A,hA,m,he,h⟩ := h
  refine ⟨d,hd,A,hA.trans hs,m,he,?_⟩
  rcases h with hh|⟨hg,B,hB,c,hc,hg'⟩
  · exact .inl (hh.mono hs)
  exact .inr ⟨hg,B,hB.trans hs,c,hc.trans hs,hg'⟩

theorem Covers.mono {s' : ℕ} (h : Covers s n k) (hs : s ≤ s') :
    Covers s' n k := fun a ha => (h a ha).mono hs

theorem Covers.sound [NeZero n] (h : Covers s n k) : Family n k := by
  intro a ha
  obtain ⟨d,-,A,-,m,rfl,he⟩ := h a ha
  rw [←signed_eq]
  rcases he with h'|⟨hg,B,-,c,-,h'⟩
  · exact h'.sound
  exact h'.sound hg (fun _ => Int.ModEq.refl _)

theorem Family.complete [NeZero n] (h : Family n k) : ∃ s, Covers s n k := by
  classical
  by_contra hf
  have he : ∀ s, ∃ a : Lattice n, Function.Injective a ∧ ¬Certified s k a := by
    intro s
    by_contra! hn
    exact hf ⟨s,hn⟩
  choose a ha hn using he
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hu (s : ℕ) : ∀ᶠ i in U, s ≤ i := (eventually_ge_atTop s).filter_mono hU
  obtain ⟨d,hd,A,m,hm,he'⟩ := remove_relations U coord a
  have hc : ∀ᶠ i in U, coeffs A (m i) = a i :=
    he'.mono fun i hi => hi.symm.trans (funext fun _ => coord_val _ _)
  have hA : Function.Injective A := by
    obtain ⟨i,hi⟩ := hc.exists
    intro j l heq
    apply ha i
    rw [←hi,coeffs,coeffs,heq]
  have hq : Quiet U k (signed A) m := by
    intro s
    filter_upwards [hc,hu s,hu (sizeRows A)] with i hi hs hh
    exact fun hx => hn i ⟨d,hd,A,hh,m i,hi,.inl (hx.mono hs)⟩
  obtain ⟨B,c,hc',hs⟩ := hq.sparse hm
  have hg := hm.clear (Finset.univ.image (diff (signed A)))
  have ht : ∀ᶠ i in U, Certified i k (a i) := by
    filter_upwards [hc,hu (sizeRows A),hs,hg,hu (max B c)] with i hi hsize hsp hgen hB
    exact ⟨d,hd,A,hsize,m i,hi,.inr ⟨hgen.generic,_,hB,c,(le_max_right _ _).trans hB,
      hsp.gate hc' hA h⟩⟩
  obtain ⟨i,hi⟩ := ht.exists
  exact hn i hi

theorem lower_iff [NeZero n] : Family n k ↔ ∃ s, Covers s n k :=
  ⟨Family.complete,fun ⟨_,h⟩ => h.sound⟩

end
end Frequency

/-
# Polynomial tests on circles, with multiplicities discarded
-/
namespace Frequency
noncomputable section
open scoped ComplexConjugate
variable {d n k : ℕ}

def Circle (z : ℂ) : Prop := z * conj z = 1

theorem E_circle (t : ℝ) : Circle (E t) := by
  rw [Circle,←Complex.inv_eq_conj (E_norm _),mul_inv_cancel₀ (E_ne _)]

theorem Circle.lift {z : ℂ} (h : Circle z) : ∃ t ∈ unitInterval, E t = z := by
  have he := congrArg norm h
  rw [norm_mul,Complex.norm_conj,norm_one] at he
  have hn : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  exact ⟨Int.fract (liftAngle 0 z),⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
    (E_fract _).trans (liftAngle_exp _ _ hn)⟩

def characterVal (a : ℤ) (z : ℂ) := z ^ a.toNat * (conj z) ^ (-a).toNat

theorem character_E (a : ℤ) (t : ℝ) : characterVal a (E t) = E (a*t) := by
  rw [characterVal,←Complex.inv_eq_conj (E_norm _),inv_pow,←zpow_natCast,
    ←zpow_natCast,←zpow_neg,←zpow_add₀ (E_ne _),E_zmul]
  rw [show (a.toNat:ℤ) + -((-a).toNat:ℤ) = a by omega]

def circleCount (k : ℕ) (P : ℂ → Prop) : Prop :=
  ∃ z : Fin k → ℂ, Function.Injective z ∧ ∀ i, Circle (z i) ∧ P (z i)

theorem circle_count {P : ℂ → Prop} {S : Set ℝ} (hf : S.Finite)
    (he : ∀ t, t ∈ S ↔ t ∈ unitInterval ∧ P (E t)) :
    k ≤ S.ncard ↔ circleCount k P := by
  classical
  constructor
  · intro h
    have hc : Fintype.card (Fin k) ≤ Fintype.card ↥hf.toFinset := by
      rw [Fintype.card_fin,Fintype.card_coe,←Set.ncard_eq_toFinset_card S hf]
      exact h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    have hh (i) := (he _).mp (hf.mem_toFinset.mp (f i).property)
    exact ⟨fun i => E (f i).val,fun i j e => f.injective
      (Subtype.ext (E_inj (hh i).1 (hh j).1 e)),fun i => ⟨E_circle _,(hh i).2⟩⟩
  rintro ⟨z,hz,h⟩
  choose f hf' he' using fun i => (h i).1.lift
  have hi : Function.Injective f := by
    intro i j h
    exact hz (by rw [←he',←he',h])
  have hm (i) : f i ∈ S := (he _).mpr ⟨hf' i,by rw [he'];exact (h _).2⟩
  simpa using Set.ncard_le_ncard_of_injOn f (s := Set.univ) (fun i _ => hm i) hi.injOn hf

def upperCheck (k : ℕ) (a : Lattice n) :=
  ¬circleCount (k+1) (fun z => ∑ i, (characterVal (a i) z + characterVal (-a i) z) = 0)

theorem upper_iff [NeZero n] (a : Lattice n) (k : ℕ) :
    upperCheck k a ↔ (cosZeros a).ncard ≤ k := by
  rw [upperCheck,←Nat.not_lt]
  refine not_congr (circle_count (cosZeros_finite a) ?_).symm
  intro t
  simp only [cosZeros,Set.mem_ofPred_eq,character_E,Int.cast_neg,pair_sum,←Finset.mul_sum,
    ←Complex.ofReal_sum,mul_eq_zero,or_iff_right (two_ne_zero : (2:ℂ) ≠ 0),
    Complex.ofReal_eq_zero]

variable {I : Type} [Fintype I]

def evalCircle (a : Form d) (z : ℂ) (u : Fin d → ℂ) :=
  characterVal a.1 z * ∏ i, characterVal (a.2 i) (u i)

theorem evalCircle_E (a : Form d) (t : ℝ) (x : Angles d) :
    evalCircle a (E t) (E ∘ x) = E (evalR a t x) := by
  simp only [evalCircle,Function.comp_apply,character_E,evalR,E_add,E_sum]

def commonCheck (A : I → Form d) (z : ℂ) :=
  ∀ u : Fin d → ℂ, (∀ i, Circle (u i)) → ∑ i, evalCircle (A i) z u = 0

theorem common_iff (A : I → Form d) (t : ℝ) :
    commonCheck A (E t) ↔ ∀ x, torus A t x = 0 := by
  constructor
  · intro h x
    simpa only [evalCircle_E,torus] using h (E ∘ x) (fun _ => E_circle _)
  intro h u hu
  choose x _ hx using fun i => (hu i).lift
  rw [show u = E ∘ x from funext fun i => (hx i).symm]
  simpa only [evalCircle_E,torus] using h x

theorem gate_count [Nonempty I] (A : I → Form d) (m : Lattice d) (Q k : ℕ) :
    k ≤ (forced A ∪ fixedRoots A m Q).ncard ↔
      circleCount k (fun z => commonCheck A z ∨
        ((∑ i, characterVal (evalI (A i) m) z) = 0 ∧ z^Q = 1)) := by
  refine circle_count ((zeros_finite A m).subset
    (Set.union_subset (forced_sub A m) (fun _ ht => ht.1))) ?_
  intro t
  simp only [forced,fixedRoots,zeros,Set.mem_union,Set.mem_ofPred_eq,
    common_iff,character_E,restricted]
  tauto

end
end Frequency

/-
# Linear inequalities between angles as polynomial sign tests
-/
namespace Frequency
noncomputable section
open scoped Classical ComplexConjugate

/-- Half-open upper semicircle, beginning at 1. -/
def upperHalf (z : ℂ) := z = 1 ∨ 0 < z.im

def before (z w : ℂ) := (upperHalf z ∧ ¬upperHalf w) ∨
  ((upperHalf z ↔ upperHalf w) ∧ 0 < (w * conj z).im)

theorem E_im (t : ℝ) : (E t).im = Real.sin (2 * Real.pi * t) := by
  rw [E_real,Complex.exp_ofReal_mul_I,Complex.add_im,Complex.ofReal_im,
    Complex.mul_I_im,Complex.ofReal_re,zero_add]

theorem E_im_pos {t : ℝ} (hl : -(1/2) ≤ t) (hh : t < 1/2) :
    0 < (E t).im ↔ 0 < t := by
  rw [E_im]
  have hp := Real.pi_pos
  constructor
  · intro he
    by_contra! h
    exact he.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith) (by nlinarith))
  intro h
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

theorem upperHalf_iff {t : ℝ} (h : t ∈ unitInterval) : upperHalf (E t) ↔ t < 1/2 := by
  have h₁ : E t = 1 ↔ t = 0 := by
    rw [←E_zero]
    exact ⟨E_inj h ⟨le_rfl,zero_lt_one⟩,fun e => congrArg _ e⟩
  rw [upperHalf,h₁]
  by_cases ht : t < 1/2
  · rw [E_im_pos (by linarith [h.1]) ht]
    exact iff_of_true (h.1.eq_or_lt.imp Eq.symm id) ht
  have he : E t = E (t-1) := (E_eq _ _).mpr ⟨1,by norm_num⟩
  rw [he,E_im_pos (by linarith) (by linarith [h.2])]
  exact iff_of_false (by rintro (h'|h') <;> linarith [h.2]) ht

theorem before_iff {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    before (E x) (E y) ↔ x < y := by
  rw [before,upperHalf_iff hx,upperHalf_iff hy,E_con,←E_add]
  by_cases hu : x < 1/2 ↔ y < 1/2
  · have hm : -(1/2) ≤ y + -x ∧ y + -x < 1/2 := by
      rcases le_or_gt (1/2:ℝ) x with h|h
      · have : ¬y < 1/2 := mt hu.mpr h.not_gt
        constructor <;> linarith [hx.2,hy.2]
      · constructor <;> linarith [hx.1,hy.1,hu.mp h]
    rw [E_im_pos hm.1 hm.2]
    constructor
    · rintro (⟨a,b⟩|⟨-,h⟩)
      · exact (b (hu.mp a)).elim
      linarith
    · exact fun h => .inr ⟨hu,by linarith⟩
  by_cases h : x < 1/2
  · have hh : ¬y < 1/2 := fun he => hu (iff_of_true h he)
    exact iff_of_true (.inl ⟨h,hh⟩) (by linarith)
  have hh : y < 1/2 := by_contra fun he => hu (iff_of_false h he)
  exact iff_of_false (by rintro (⟨he,-⟩|⟨he,-⟩); exact h he;exact hu he)
    (by linarith)

theorem before_fract (x y : ℝ) : before (E x) (E y) ↔ Int.fract x < Int.fract y := by
  simpa only [E_fract] using before_iff (x := Int.fract x) (y := Int.fract y)
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

abbrev Angle := ℤ × ℂ

def angle (x : ℝ) : Angle := (⌊x⌋,E x)
def integerAngle (n : ℤ) : Angle := (n,1)
def earlier (x y : Angle) := x.1 < y.1 ∨ (x.1 = y.1 ∧ before x.2 y.2)
def plus (x y : Angle) : Angle :=
  (x.1+y.1+if before (x.2*y.2) x.2 then 1 else 0,x.2*y.2)

theorem integerAngle_eq (n : ℤ) : integerAngle n = angle n := by
  simp [integerAngle,angle,E_int]

theorem earlier_iff (x y : ℝ) : earlier (angle x) (angle y) ↔ x < y := by
  simp only [earlier,angle,before_fract]
  constructor
  · rintro (h|⟨h,h'⟩)
    · have : (⌊x⌋:ℝ)+1 ≤ ⌊y⌋ := by exact_mod_cast (show ⌊x⌋+1 ≤ ⌊y⌋ by omega)
      linarith [Int.lt_floor_add_one x,Int.floor_le y]
    rw [Int.fract,Int.fract,h] at h'
    linarith
  intro h
  rcases (Int.floor_mono h.le).eq_or_lt with he|he
  · right
    exact ⟨he,by rw [Int.fract,Int.fract,he];linarith⟩
  exact .inl he

theorem angle_inj : Function.Injective angle := by
  intro x y h
  exact le_antisymm (le_of_not_gt (by rw [←earlier_iff,←h,earlier_iff];simp))
    (le_of_not_gt (by rw [←earlier_iff,h,earlier_iff];simp))

theorem plus_eq (x y : ℝ) : plus (angle x) (angle y) = angle (x+y) := by
  simp only [plus,angle,←E_add,before_fract,Prod.mk.injEq,and_true]
  obtain ⟨k,hk⟩ := Int.fract_add x y
  have hm := Int.fract_add_le x y
  have hn := Int.fract_add_fract_le x y
  have hi : k ≤ 0 := by exact_mod_cast (show (k:ℝ) ≤ 0 by linarith)
  have hj : (-1:ℤ) ≤ k := by exact_mod_cast (show (-1:ℝ) ≤ k by linarith)
  have he : (⌊x+y⌋:ℝ) = ⌊x⌋ + (⌊y⌋:ℝ) - k := by
    rw [Int.fract,Int.fract,Int.fract] at hk
    linarith
  have hh : ⌊x+y⌋ = ⌊x⌋ + ⌊y⌋ - k := by exact_mod_cast he
  split_ifs with ha
  · have : k = -1 := by
      by_contra hn'
      have : k = 0 := by omega
      rw [this,Int.cast_zero] at hk
      linarith [Int.fract_nonneg y]
    omega
  · have : k = 0 := by
      by_contra hn'
      have : k = -1 := by omega
      rw [this,Int.cast_neg,Int.cast_one] at hk
      linarith [Int.fract_lt_one y]
    omega

end
end Frequency

/-
# Finite lifts for points in a bounded angle box
-/
namespace Frequency
noncomputable section
variable {s d : ℕ}

def repeatAngle (x : Angle) : ℕ → Angle
  | 0 => integerAngle 0
  | n+1 => plus (repeatAngle x n) x

theorem repeatAngle_eq (x : ℝ) (n : ℕ) :
    repeatAngle (angle x) n = angle (n * x) := by
  induction n with
  | zero => simp [repeatAngle,integerAngle_eq]
  | succ n ih => simp [repeatAngle,ih,plus_eq,add_mul]

def valid (s : ℕ) (a : Angle) :=
  a.1.natAbs ≤ s ∧ Circle a.2 ∧ ¬earlier (integerAngle s) a ∧
    ¬earlier a (integerAngle (-s))

theorem valid_iff (s : ℕ) (x : ℝ) : valid s (angle x) ↔ |x| ≤ s := by
  simp only [valid,angle,integerAngle]
  change ⌊x⌋.natAbs ≤ s ∧ Circle (E x) ∧
    ¬earlier (integerAngle s) (angle x) ∧ ¬earlier (angle x) (integerAngle (-s)) ↔ _
  rw [integerAngle_eq,integerAngle_eq,earlier_iff,earlier_iff,
    Int.cast_natCast,Int.cast_neg,Int.cast_natCast,not_lt,not_lt,abs_le]
  refine ⟨fun h => ⟨h.2.2.2,h.2.2.1⟩,fun h => ⟨?_,E_circle _,h.2,h.1⟩⟩
  have h₁ : -(s:ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa using h.1)
  have h₂ : ⌊x⌋ ≤ (s:ℤ) := by
    simpa using Int.floor_mono h.2
  omega

theorem valid.rep {a : Angle} (h : valid s a) : ∃ x : ℝ, |x| ≤ s ∧ angle x = a := by
  obtain ⟨t,ht,he⟩ := h.2.1.lift
  have hh : angle (t + a.1) = a := by
    have ht' : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ht
    simp [angle,Int.floor_add_intCast,ht',E_add,E_int,he]
  exact ⟨_,(valid_iff _ _).mp (by rw [hh]; exact h),hh⟩

abbrev ArcPoint (d : ℕ) := Angle × (Fin d → Angle)
abbrev ArcStrip (d : ℕ) := ArcPoint d × Angle

def pointOf (p : Point d) : ArcPoint d := (angle p.1,angle ∘ p.2)
def stripOf (z : Strip d) : ArcStrip d := (pointOf z.1,angle z.2)

def validP (s : ℕ) (p : ArcPoint d) := valid s p.1 ∧ ∀ i, valid s (p.2 i)
def validS (s : ℕ) (z : ArcStrip d) := validP s z.1 ∧ valid s z.2

theorem validP_iff (s : ℕ) (p : Point d) : validP s (pointOf p) ↔ ‖p‖ ≤ s := by
  rw [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg (by positivity)]
  simp only [validP,pointOf,Function.comp_apply,valid_iff,Real.norm_eq_abs]

theorem validS_iff (s : ℕ) (z : Strip d) : validS s (stripOf z) ↔ ‖z‖ ≤ s := by
  rw [Prod.norm_def,max_le_iff]
  simp only [validS,stripOf,validP_iff,valid_iff,Real.norm_eq_abs]

theorem validP.rep {p : ArcPoint d} (h : validP s p) :
    ∃ q : Point d, ‖q‖ ≤ s ∧ pointOf q = p := by
  obtain ⟨t,-,ht⟩ := h.1.rep
  choose x _ hx using fun i => (h.2 i).rep
  have he : pointOf (t,x) = p := Prod.ext ht (funext hx)
  exact ⟨_,(validP_iff _ _).mp (by rw [he];exact h),he⟩

theorem validS.rep {z : ArcStrip d} (h : validS s z) :
    ∃ w : Strip d, ‖w‖ ≤ s ∧ stripOf w = z := by
  obtain ⟨p,-,hp⟩ := h.1.rep
  obtain ⟨t,-,ht⟩ := h.2.rep
  have he : stripOf (p,t) = z := Prod.ext hp ht
  exact ⟨_,(validS_iff _ _).mp (by rw [he];exact h),he⟩

def near (x y r : Angle) := earlier x (plus y r) ∧ earlier y (plus x r)

def nearP (p q : ArcPoint d) (r : Angle) :=
  near p.1 q.1 r ∧ ∀ i, near (p.2 i) (q.2 i) r

def nearS (z w : ArcStrip d) (r : Angle) := nearP z.1 w.1 r ∧ near z.2 w.2 r

theorem near_iff (x y r : ℝ) : near (angle x) (angle y) (angle r) ↔ dist x y < r := by
  rw [near,plus_eq,plus_eq,earlier_iff,earlier_iff,Real.dist_eq,abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

theorem nearP_iff (p q : Point d) (r : ℝ) :
    nearP (pointOf p) (pointOf q) (angle r) ↔ dist p q < r := by
  simp only [nearP,pointOf,Function.comp_apply,near_iff]
  rw [Prod.dist_eq,max_lt_iff]
  exact and_congr_right fun h => (dist_pi_lt_iff (lt_of_le_of_lt dist_nonneg h)).symm

theorem nearS_iff (z w : Strip d) (r : ℝ) :
    nearS (stripOf z) (stripOf w) (angle r) ↔ dist z w < r := by
  rw [Prod.dist_eq,max_lt_iff]
  simp only [nearS,stripOf,nearP_iff,near_iff]

def shiftS (z w : ArcStrip d) : ArcStrip d :=
  ((plus z.1.1 w.1.1,fun i => plus (z.1.2 i) (w.1.2 i)),plus z.2 w.2)

theorem shiftS_eq (z w : Strip d) : shiftS (stripOf z) (stripOf w) = stripOf (z+w) := by
  simp only [shiftS,stripOf,pointOf,Function.comp_def,plus_eq,Prod.fst_add,Prod.snd_add,
    Pi.add_apply]

end
end Frequency

/-
# Algebraic form of the local root and separation conditions
-/
namespace Frequency
noncomputable section
variable {s d : ℕ} {I : Type} [Fintype I] {A : I → Form d} {b : I → ℤ}
  {l h : ℝ} {p : Point d}

def arcRoot (s : ℕ) (A : I → Form d) (b : I → ℤ) (l h : Angle)
    (p : ArcPoint d) (u : Angle) :=
  valid s u ∧ ¬earlier u l ∧ ¬earlier h u ∧
    ∑ i, evalCircle (A i) p.1.2 (fun j => (p.2 j).2) * characterVal (b i) u.2 = 0

def arcSlice (s : ℕ) (A : I → Form d) (b : I → ℤ) (l h : Angle)
    (p : ArcPoint d) := ∃! u : Angle, arcRoot s A b l h p u

theorem arcRoot_iff (hl : |l| ≤ s) (hh : |h| ≤ s) (u : ℝ) :
    arcRoot s A b (angle l) (angle h) (pointOf p) (angle u) ↔
      u ∈ Set.Icc l h ∧ height A b (p,u) = 0 := by
  rw [arcRoot,valid_iff,earlier_iff,earlier_iff,not_lt,not_lt,Set.mem_Icc]
  change |u| ≤ s ∧ l ≤ u ∧ u ≤ h ∧
    ∑ i, evalCircle (A i) (E p.1) (E ∘ p.2) * characterVal (b i) (E u) = 0 ↔ _
  simp only [evalCircle_E,character_E,←E_add,height,graph]
  exact ⟨fun hu => ⟨⟨hu.2.1,hu.2.2.1⟩,hu.2.2.2⟩, fun ⟨⟨hu,hv⟩,hz⟩ =>
    ⟨abs_le.mpr ⟨(abs_le.mp hl).1.trans hu,hv.trans (abs_le.mp hh).2⟩,hu,hv,hz⟩⟩

theorem arcSlice_iff (hl : |l| ≤ s) (hh : |h| ≤ s) :
    arcSlice s A b (angle l) (angle h) (pointOf p) ↔ slice A b l h p := by
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨t,-,rfl⟩ := hu.1.rep
    exact ⟨t,(arcRoot_iff hl hh _).mp hu,fun v hv =>
      angle_inj (he _ ((arcRoot_iff hl hh _).mpr hv))⟩
  rintro ⟨u,hu,he⟩
  refine ⟨angle u,(arcRoot_iff hl hh _).mpr hu,fun v hv => ?_⟩
  obtain ⟨t,-,rfl⟩ := hv.1.rep
  exact congrArg angle (he _ ((arcRoot_iff hl hh _).mp hv))

def arcLow (s : ℕ) (A : I → Form d) (b : I → ℤ) (l h : Angle) (w : ArcStrip d) :=
  ∃ u, arcRoot s A b l h w.1 u ∧ ¬earlier u w.2

def arcHigh (s : ℕ) (A : I → Form d) (b : I → ℤ) (l h : Angle) (w : ArcStrip d) :=
  ∃ u, arcRoot s A b l h w.1 u ∧ ¬earlier w.2 u

theorem arcLow_iff (hl : |l| ≤ s) (hh : |h| ≤ s) (w : Strip d) :
    arcLow s A b (angle l) (angle h) (stripOf w) ↔ w ∈ low A b l h := by
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨t,-,rfl⟩ := hu.1.rep
    obtain ⟨ht,ht'⟩ := (arcRoot_iff hl hh t).mp hu
    exact ⟨t,ht,ht',le_of_not_gt (mt (earlier_iff _ _).mpr he)⟩
  rintro ⟨t,ht,ht',he⟩
  exact ⟨angle t,(arcRoot_iff hl hh t).mpr ⟨ht,ht'⟩,mt (earlier_iff _ _).mp (not_lt.mpr he)⟩

theorem arcHigh_iff (hl : |l| ≤ s) (hh : |h| ≤ s) (w : Strip d) :
    arcHigh s A b (angle l) (angle h) (stripOf w) ↔ w ∈ high A b l h := by
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨t,-,rfl⟩ := hu.1.rep
    obtain ⟨ht,ht'⟩ := (arcRoot_iff hl hh t).mp hu
    exact ⟨t,ht,ht',le_of_not_gt (mt (earlier_iff _ _).mpr he)⟩
  rintro ⟨t,ht,ht',he⟩
  exact ⟨angle t,(arcRoot_iff hl hh t).mpr ⟨ht,ht'⟩,mt (earlier_iff _ _).mp (not_lt.mpr he)⟩

def arcEdge (s : ℕ) (A : I → Form d) (b : I → ℤ) (l h : Angle) (p : ArcPoint d)
    (R : Angle) (w y : ArcStrip d) :=
  nearP w.1 p R ∧ nearP y.1 p R ∧
    ((¬arcLow s A b l h w ∧ ¬arcHigh s A b l h y) ∨
      (¬arcLow s A b l h y ∧ ¬arcHigh s A b l h w))

theorem arcEdge_iff (hl : |l| ≤ s) (hh : |h| ≤ s) (R : ℝ) (w y : Strip d) :
    arcEdge s A b (angle l) (angle h) (pointOf p) (angle R) (stripOf w) (stripOf y) ↔
    (w,y) ∈ edge A b l h p R := by
  rw [arcEdge,arcLow_iff hl hh,arcLow_iff hl hh,arcHigh_iff hl hh,arcHigh_iff hl hh]
  simp only [stripOf,nearP_iff,edge,Set.mem_ofPred_eq,Metric.mem_ball]

end
end Frequency

/-
# Polynomial form of the full crossing box
-/
namespace Frequency
noncomputable section
variable {s d : ℕ} {I : Type} [Fintype I] {A : I → Form d} {b : I → ℤ}
  {l h R r : ℝ} {p : Point d} {z v : Strip d}

def arcBridge (s : ℕ) (A : I → Form d) (b : I → ℤ) (l h : Angle) (p : ArcPoint d)
    (R : Angle) (z v : ArcStrip d) (r : Angle) :=
  earlier (integerAngle 0) r ∧
  (∀ q, validP (2*s) q → nearP q p R → arcSlice s A b l h q) ∧
    ∀ w y, validS (3*s) w → validS (3*s) y → nearS w z r →
      nearS y (shiftS z v) r → arcEdge s A b l h p R w y

theorem norm_le_norm_add_dist {E : Type} [NormedAddCommGroup E] (a b : E) :
    ‖a‖ ≤ ‖b‖ + dist a b := by
  simpa [add_comm] using dist_triangle a b 0

theorem arcBridge_iff (hl : |l| ≤ s) (hh : |h| ≤ s) (hp : ‖p‖ ≤ s)
    (hR : |R| ≤ s) (hz : ‖z‖ ≤ s) (hv : ‖v‖ ≤ s) (hr : |r| ≤ s) :
    arcBridge s A b (angle l) (angle h) (pointOf p) (angle R) (stripOf z)
      (stripOf v) (angle r) ↔ Bridge A b l h p R z v r := by
  rw [arcBridge,integerAngle_eq,Int.cast_zero,earlier_iff,shiftS_eq]
  constructor
  · rintro ⟨ha,hb,hc⟩
    refine ⟨ha,fun q hq => ?_,fun w y hw hy => ?_⟩
    · rw [Metric.mem_ball] at hq
      have hn : ‖q‖ ≤ ((2*s:ℕ):ℝ) := by
        push_cast;linarith [norm_le_norm_add_dist q p,dist_comm p q,le_abs_self R]
      exact (arcSlice_iff hl hh).mp
        (hb _ ((validP_iff _ _).mpr hn) ((nearP_iff _ _ _).mpr hq))
    have hn : ‖w‖ ≤ ((3*s:ℕ):ℝ) := by
      push_cast;linarith [norm_le_norm_add_dist w z,dist_comm z w,le_abs_self r]
    have hm : ‖y‖ ≤ ((3*s:ℕ):ℝ) := by
      push_cast;linarith [norm_le_norm_add_dist y (z+v),dist_comm (z+v) y,
        norm_add_le z v,le_abs_self r]
    exact (arcEdge_iff hl hh _ _ _).mp (hc _ _ ((validS_iff _ _).mpr hn)
      ((validS_iff _ _).mpr hm) ((nearS_iff _ _ _).mpr hw) ((nearS_iff _ _ _).mpr hy))
  intro hb
  refine ⟨hb.pos,fun q hq he => ?_,fun w y hw hy hw' hy' => ?_⟩
  · obtain ⟨u,-,rfl⟩ := hq.rep
    exact (arcSlice_iff hl hh).mpr (hb.patch _ ((nearP_iff _ _ _).mp he))
  obtain ⟨a,-,rfl⟩ := hw.rep
  obtain ⟨c,-,rfl⟩ := hy.rep
  exact (arcEdge_iff hl hh _ _ _).mpr
    (hb.join _ _ ((nearS_iff _ _ _).mp hw') ((nearS_iff _ _ _).mp hy'))

end
end Frequency

/-
# The bounded real algebraic decision in the direction test
-/
namespace Frequency
noncomputable section
variable {s d k M : ℕ} {I : Type} [Fintype I] {A : I → Form d} {b : I → ℤ}

def repeatS (n : ℕ) (v : ArcStrip d) : ArcStrip d :=
  ((repeatAngle v.1.1 n,fun i => repeatAngle (v.1.2 i) n),repeatAngle v.2 n)

def integerS (j : Center d) : ArcStrip d :=
  ((integerAngle j.1.1,fun i => integerAngle (j.1.2 i)),integerAngle j.2)

theorem repeatS_eq (n : ℕ) (v : Strip d) :
    repeatS n (stripOf v) = stripOf ((n:ℝ) • v) := by
  simp only [repeatS,stripOf,pointOf,Function.comp_def,repeatAngle_eq,Prod.smul_fst,
    Prod.smul_snd,Pi.smul_apply,smul_eq_mul]

theorem integerS_eq (j : Center d) : integerS j = stripOf (realCenter j) := by
  simp only [integerS,integerAngle_eq,stripOf,pointOf,Function.comp_def,realCenter]

theorem dist_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 < c) (x y : E) : dist (c • x) (c • y) = c * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc]

theorem arc_center (M : ℕ) (v : Strip d) (j : Center d) :
    nearS (repeatS (M+1) (stripOf v)) (integerS j) (integerAngle 1) ↔
    dist v (mesh M • realCenter j) < mesh M := by
  rw [repeatS_eq,integerS_eq,integerAngle_eq,Int.cast_one,nearS_iff]
  have hp : 0 < (M:ℝ)+1 := by positivity
  have he := dist_scale hp v (mesh M • realCenter j)
  rw [mesh,one_div,smul_inv_smul₀ hp.ne'] at he
  rw [Nat.cast_add,Nat.cast_one,he,mesh,lt_div_iff₀ hp,mul_comm,one_div]

theorem arc_width (M k : ℕ) (r : ℝ) :
    earlier (integerAngle (10*(k+1))) (repeatAngle (angle r) (M+1)) ↔
      spacing k (mesh M) < r/2 := by
  rw [integerAngle_eq,repeatAngle_eq,earlier_iff,spacing,mesh,← mul_div_assoc,
    div_lt_iff₀ (by positivity : 0 < (M:ℝ)+1)]
  push_cast
  constructor <;> intro h <;> linarith

def arcWindow (s k : ℕ) (A : I → Form d) (b : I → ℤ) (M : ℕ) (j : Center d) :=
  ‖realCenter j‖ ≤ s ∧ spacing k (mesh M) < 1 ∧
    ∃ l h p R z v r, valid s l ∧ valid s h ∧ validP s p ∧ valid s R ∧
      validS s z ∧ validS s v ∧ valid s r ∧
      arcBridge s A b l h p R z v r ∧
      earlier (integerAngle (10*(k+1))) (repeatAngle r (M+1)) ∧
      nearS (repeatS (M+1) v) (integerS j) (integerAngle 1)

theorem arcWindow_iff (j : Center d) :
    arcWindow s k A b M j ↔ Window s k A b (mesh M) j := by
  rw [Window,arcWindow]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨l,h,p,R,z,v,r,hl,hh,hp,hR,hz,hv,hr,hb,hw,hj⟩
    obtain ⟨l',hl',rfl⟩ := hl.rep
    obtain ⟨h',hh',rfl⟩ := hh.rep
    obtain ⟨p',hp',rfl⟩ := hp.rep
    obtain ⟨R',hR',rfl⟩ := hR.rep
    obtain ⟨z',hz',rfl⟩ := hz.rep
    obtain ⟨v',hv',rfl⟩ := hv.rep
    obtain ⟨r',hr',rfl⟩ := hr.rep
    refine ⟨l',h',p',R',z',v',r',?_,
      (arcBridge_iff hl' hh' hp' hR' hz' hv' hr').mp hb,(arc_width _ _ _).mp hw,
      (arc_center _ _ _).mp hj⟩
    simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hp' hz' hv' ⊢
    exact ⟨hl',hh',hp',hR',hz',hv',hr'⟩
  rintro ⟨l,h,p,R,z,v,r,ht,hb,hw,hj⟩
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at ht
  have hl : |l| ≤ s := ht.1
  have hh : |h| ≤ s := ht.2.1
  have hp : ‖p‖ ≤ s := by simpa only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] using ht.2.2.1
  have hR : |R| ≤ s := ht.2.2.2.1
  have hz : ‖z‖ ≤ s := by
    simpa only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] using ht.2.2.2.2.1
  have hv : ‖v‖ ≤ s := by
    simpa only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] using ht.2.2.2.2.2.1
  have hr : |r| ≤ s := ht.2.2.2.2.2.2
  exact ⟨angle l,angle h,pointOf p,angle R,stripOf z,stripOf v,angle r,
    (valid_iff _ _).mpr hl,(valid_iff _ _).mpr hh,(validP_iff _ _).mpr hp,
    (valid_iff _ _).mpr hR,(validS_iff _ _).mpr hz,(validS_iff _ _).mpr hv,
    (valid_iff _ _).mpr hr,(arcBridge_iff hl hh hp hR hz hv hr).mpr hb,
    (arc_width _ _ _).mpr hw,(arc_center _ _ _).mpr hj⟩

end
end Frequency

/-
# Eliminating the scale in the direction test
-/
namespace Frequency
noncomputable section
open Filter Topology
variable {J : Type} [Fintype J]

def positiveSystem (a b : J → ℤ) :=
  (∀ i, a i = 0 → 0 < b i) ∧
   ∀ i j, 0 < a i → a j < 0 → b i * a j < b j * a i

theorem positive_iff (a b : J → ℤ) (hpos : ∃ i, 0 < a i) :
    positiveSystem a b ↔ ∃ t : ℝ, ∀ i, 0 < a i*t + b i := by
  classical
  constructor
  · intro h
    let S := Finset.univ.filter (fun i => 0 < a i)
    have hn : S.Nonempty := by
      obtain ⟨i,hi⟩ := hpos
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S (fun i => -(b i:ℝ)/a i) hn
    have hj' := (Finset.mem_filter.mp hj).2
    let u := -(b j:ℝ)/a j
    have hu : (a j:ℝ)*u + b j = 0 := by
      rw [show u = _ from rfl,mul_div_cancel₀ _ (by exact_mod_cast hj'.ne')]
      ring
    have he : ∀ᶠ t : ℝ in 𝓝[>] u, ∀ i, 0 < a i*t + b i := by
      apply eventually_all.mpr
      intro i
      by_cases hi : 0 < a i
      · have hi' : (0:ℝ) < a i := by exact_mod_cast hi
        have hl := (div_le_iff₀ hi').mp
          (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
        change -(b i:ℝ) ≤ u * a i at hl
        filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] u, u < t from self_mem_nhdsWithin] with t ht
        nlinarith
      have hp : 0 < a i*u + b i := by
        rcases (le_of_not_gt hi).eq_or_lt with hh|hh
        · simpa [hh] using (show (0:ℝ) < b i by exact_mod_cast h.1 i hh)
        have hjr : (0:ℝ) < a j := by exact_mod_cast hj'
        apply pos_of_mul_pos_left _ hjr.le
        have hh' : (b j:ℝ) * a i < b i * a j := by exact_mod_cast h.2 j i hj' hh
        nlinarith [congrArg (fun z : ℝ => z*a i) hu]
      exact ((show ContinuousAt (fun t : ℝ => a i*t+b i) u by fun_prop).eventually_mem
        (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds
    exact he.exists
  rintro ⟨t,ht⟩
  constructor
  · intro i hi
    simpa [hi] using ht i
  intro i j hi hj
  have hu : (a j:ℝ) < 0 := by exact_mod_cast hj
  have hv : (0:ℝ) < a i := by exact_mod_cast hi
  have ht' : (b i:ℝ)*a j < b j*a i := by
    nlinarith [mul_neg_of_pos_of_neg (ht i) hu,mul_pos (ht j) hv]
  exact_mod_cast ht'

end
end Frequency

/-
# Integer comparisons for cone membership
-/
namespace Frequency
noncomputable section
variable {d : ℕ} {δ : ℝ}

abbrev Coords (d : ℕ) := Option (Option (Fin d))
abbrev Sides (d : ℕ) := Option (Coords d ⊕ Coords d)

def coords (j : Center d) (i : Coords d) := i.elim j.2 (fun k => k.elim j.1.1 j.1.2)

def slopes (j : Center d) : Sides d → ℤ
  | none => 1
  | some (.inl i) => 1 - coords j i
  | some (.inr i) => 1 + coords j i

def intercepts (w : Center d) : Sides d → ℤ
  | none => -1
  | some (.inl i) => coords w i
  | some (.inr i) => - coords w i

def integerCone (m : Lattice d) (L : ℤ) (j : Center d) :=
  positiveSystem (slopes j) (intercepts ((1,m),L))

theorem bounds_iff (w j : Center d) (t : ℝ) :
    (∀ u, 0 < slopes j u * t + intercepts w u) ↔
      1 < t ∧ dist (realCenter w) (t • realCenter j) < t := by
  have he (ht : 1 < t) :
      dist (realCenter w) (t • realCenter j) < t ↔
        ∀ i, |(coords w i:ℝ) - t*coords j i| < t := by
    simp only [Prod.dist_eq,max_lt_iff,dist_pi_lt_iff (by linarith : 0 < t),
      realCenter,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Real.dist_eq,Pi.smul_apply]
    constructor
    · rintro ⟨⟨h,h'⟩,h''⟩ (_|(_|i))
      · exact h''
      · exact h
      · exact h' i
    exact fun h => ⟨⟨h (some none),fun i => h (some (some i))⟩,h none⟩
  constructor
  · intro h
    have ht : 1 < t := by simpa [slopes,intercepts,←sub_eq_add_neg] using h none
    refine ⟨ht,(he ht).mpr (fun i => abs_lt.mpr ?_)⟩
    have h₁ := h (some (.inl i))
    have h₂ := h (some (.inr i))
    simp only [slopes,intercepts,Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_neg] at h₁ h₂
    constructor <;> linarith
  rintro ⟨ht,h⟩ (_|i)
  · simp [slopes,intercepts,←sub_eq_add_neg,ht]
  cases i with
  | inl j' =>
    simp only [slopes,intercepts,Int.cast_sub,Int.cast_one]
    linarith [abs_lt.mp ((he ht).mp h j')]
  | inr j' =>
    simp only [slopes,intercepts,Int.cast_add,Int.cast_one,Int.cast_neg]
    linarith [abs_lt.mp ((he ht).mp h j')]

theorem integerCone_iff (m : Lattice d) (L : ℤ) (j : Center d) (hδ : 0 < δ) :
    integerCone m L j ↔ Cone m L δ j := by
  rw [integerCone,positive_iff _ _ ⟨none,show (0:ℤ) < 1 by norm_num⟩]
  simp_rw [bounds_iff]
  rw [show realCenter ((1,m),L) = velocity m L by simp [realCenter,velocity]]
  constructor
  · rintro ⟨t,ht,h⟩
    have hpos : 0 < t := by linarith
    have hp := div_pos hδ hpos
    refine ⟨δ/t,hp,(div_lt_self hδ ht),?_⟩
    have hh := mul_lt_mul_of_pos_left h hp
    rwa [←dist_scale hp,smul_smul,div_mul_cancel₀ _ hpos.ne'] at hh
  rintro ⟨a,ha,ha',h⟩
  refine ⟨δ/a,(one_lt_div ha).mpr ha',?_⟩
  apply (mul_lt_mul_iff_right₀ ha).mp
  rwa [←dist_scale ha,smul_smul,mul_div_cancel₀ _ ha.ne']

end
end Frequency

/-
# Integer linear and real algebraic tests for a complete lower bound

All nonlinear tests in the following procedure are independent of the unbounded
integer variables. The only unbounded integer arithmetic remaining in lowerCheck
is addition, comparison, and multiplication or congruence by fixed integers.
-/
namespace Frequency
noncomputable section
variable {d s n k : ℕ} {I : Type} [Fintype I]

def gateCheck (A : I → Form d) (B c k : ℕ) (w : Lattice d) : Prop :=
  0 < c ∧ c ≤ B ∧
  ∀ u : Lattice d, (∀ i, 0 ≤ u i ∧ u i < cost A B c k) → Same c u w →
    Full A u B (k+c+states A) →
    circleCount k (fun z => commonCheck A z ∨
      ((∑ i, characterVal (evalI (A i) u) z) = 0 ∧ z^(cost A B c k) = 1))

theorem gateCheck_iff [Nonempty I] (A : I → Form d) (B c k : ℕ) (w : Lattice d) :
    gateCheck A B c k w ↔ Gate A B c k w := by
  simp only [gateCheck,Gate,gate_count]

def boxCheck (s k : ℕ) (A : I → Form d) (b : I → ℤ) (m : Lattice d) (L : ℤ) : Prop :=
  ∃ N ≤ s, ∃ M ≤ s, GridSize (d+2) N (mesh M) ∧ Clear (Fin.cons L m) (short (d+1) N) ∧
    ∃ j, arcWindow s k A b M j ∧ integerCone m L j

theorem boxCheck_iff (s k : ℕ) (A : I → Form d) (b : I → ℤ) (m : Lattice d) (L : ℤ) :
    boxCheck s k A b m L ↔ BoxCross s k A b m L := by
  simp only [boxCheck,BoxCross,arcWindow_iff,← integerCone_iff _ _ _ (mesh_pos _)]

def pathCheck (s k : ℕ) : (d : ℕ) → {I : Type} → [Fintype I] →
    (I → Form d) → Lattice d → Prop
  | 0,_,_,_,_ => False
  | d+1,_,_,A,y =>
    ∃ (C : Chart d) (_ : C.size ≤ s) (m : Lattice d) (L : ℤ), y = C.join m L ∧
      (boxCheck s k (C.base A) (C.last A) m L ∨ pathCheck s k d (C.next A) m)

theorem pathCheck_iff (A : I → Form d) (m : Lattice d) :
    pathCheck s k d A m ↔ Detect s k d A m := by
  induction d generalizing I with
  | zero => rfl
  | succ d ih => simp only [pathCheck,Detect,boxCheck_iff,ih]

def lowerCheck (s n k : ℕ) : Prop :=
  ∀ a : Lattice n, Function.Injective a →
    ∃ d ≤ n, ∃ A : Fin n → Form d, sizeRows A ≤ s ∧ ∃ m : Lattice d,
      coeffs A m = a ∧ (pathCheck s k d (signed A) m ∨
        (Generic (signed A) m ∧ ∃ B ≤ s, ∃ c ≤ s, gateCheck (signed A) B c k m))

theorem lowerCheck_iff [NeZero n] : lowerCheck s n k ↔ Covers s n k := by
  simp only [lowerCheck,Covers,Certified,pathCheck_iff,gateCheck_iff]

theorem lower_complete [NeZero n] : (∃ s, lowerCheck s n k) ↔ Family n k := by
  simp only [lowerCheck_iff,lower_iff]

end
end Frequency

/-
# The terminating search

At stage s, the candidate lower bound is the largest successful integer k≤s.
For the upper test only frequencies in the box of radius s are used.
-/
namespace Frequency
noncomputable section
open scoped Classical
variable {s n k : ℕ}

def floorAt (s n : ℕ) :=
  (Finset.range (s+1)).sup (fun k => if lowerCheck s n k then k else 0)

def Stops (n s : ℕ) :=
  ∃ a : Lattice n, (∀ i, (a i).natAbs ≤ s) ∧ Function.Injective a ∧ upperCheck (floorAt s n) a

theorem floorAt.sound [NeZero n] (s : ℕ) : Family n (floorAt s n) := by
  intro a ha
  rw [floorAt,Finset.sup_le_iff]
  intro k _
  split_ifs with h
  · exact (lowerCheck_iff.mp h).sound a ha
  · exact Nat.zero_le _

theorem floorAt.lower [NeZero n] (h : Covers s n k) (hk : k ≤ s) :
    k ≤ floorAt s n := by
  have hl := Finset.le_sup (s := Finset.range (s+1))
    (f := fun j => if lowerCheck s n j then j else 0)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rwa [if_pos (lowerCheck_iff.mpr h)] at hl

theorem floorAt.mono [NeZero n] {s' : ℕ} (h : s ≤ s') : floorAt s n ≤ floorAt s' n := by
  rw [floorAt,Finset.sup_le_iff]
  intro k hk
  split_ifs with e
  · exact floorAt.lower ((lowerCheck_iff.mp e).mono h)
      ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans h)
  exact Nat.zero_le _

theorem Stops.mono [NeZero n] {s' : ℕ} (h : Stops n s) (hs : s ≤ s') : Stops n s' := by
  obtain ⟨a,ha,hi,hu⟩ := h
  exact ⟨a,fun i => (ha i).trans hs,hi,(upper_iff _ _).mpr
    (((upper_iff _ _).mp hu).trans (floorAt.mono hs))⟩

theorem termination (n : ℕ) [NeZero n] : ∃ s, Stops n s := by
  let S (j : ℕ) := ∃ a : Lattice n, Function.Injective a ∧ (cosZeros a).ncard = j
  have hs : ∃ j, S j := by
    let x : Lattice n := fun i => i.val
    exact ⟨_,x,fun i j h => Fin.ext (Nat.cast_inj (R := ℤ) |>.mp h),rfl⟩
  have hf : Family n (Nat.find hs) := fun a ha => Nat.find_min' hs ⟨a,ha,rfl⟩
  obtain ⟨b,hb⟩ := hf.complete
  obtain ⟨a,hi,ha⟩ := Nat.find_spec hs
  let s := max (max b (Nat.find hs)) (∑ j, (a j).natAbs)
  have h₁ : b ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : Nat.find hs ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨s,a,fun i => ?_,hi,(upper_iff _ _).mpr (ha.le.trans (floorAt.lower (hb.mono h₁) h₂))⟩
  exact (Finset.single_le_sum (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (le_max_right _ _)

def heightBound (n : ℕ+) := Nat.find (termination n)

def answerAt (n : ℕ+) : ℕ := floorAt (heightBound n) n

theorem attained (n : ℕ+) : ∃ a : Lattice n, (∀ i, (a i).natAbs ≤ heightBound n) ∧
    Function.Injective a ∧ (cosZeros a).ncard = answerAt n := by
  obtain ⟨a,ha,hi,hu⟩ := Nat.find_spec (termination n)
  exact ⟨a,ha,hi,le_antisymm ((upper_iff _ _).mp hu) (floorAt.sound _ a hi)⟩

theorem stationary (n : ℕ+) {s : ℕ} (h : heightBound n ≤ s) :
    floorAt s n = answerAt n := by
  obtain ⟨a,-,hi,he⟩ := attained n
  exact le_antisymm ((floorAt.sound _ a hi).trans he.le) (floorAt.mono h)

end
end Frequency

/-
# The minimum over finite sets of integers
-/
namespace Frequency
noncomputable section

theorem exact_value (n : ℕ+) : (answerAt n : ℕ∞) = Green82.minZeros n := by
  rw [Green82.minZeros]
  apply le_antisymm
  · apply le_iInf
    intro A
    let e := (Finset.equivFinOfCardEq A.property).symm
    let a : Lattice n := fun i => (e i).val
    have hi : Function.Injective a := fun i j h => e.injective (Subtype.ext h)
    have he (t : ℝ) : ∑ j ∈ A.val, Real.cos (2 * Real.pi * j * t) =
        ∑ i, Real.cos (2 * Real.pi * a i * t) := by
      rw [←Finset.sum_coe_sort]
      exact (Equiv.sum_comp e _).symm
    simp_rw [he]
    exact ENat.natCast_le_natCast.mpr (floorAt.sound _ a hi)
  obtain ⟨a,-,hi,ha⟩ := attained n
  let A : {A : Finset ℤ // A.card = n} :=
    ⟨Finset.univ.image a,by rw [Finset.card_image_of_injective _ hi];simp⟩
  apply iInf_le_of_le A
  have he (t : ℝ) : ∑ j ∈ A.val, Real.cos (2 * Real.pi * j * t) =
      ∑ i, Real.cos (2 * Real.pi * a i * t) := Finset.sum_image hi.injOn
  simp_rw [he]
  exact ENat.natCast_le_natCast.mpr ha.le

end
end Frequency

noncomputable def OMA.answer : ℕ+ → ℕ∞ := fun n => Frequency.answerAt n

theorem OMA.solution : Green82.green_82.answer = OMA.answer → type_of% @Green82.green_82 := by
  intro h
  rw [h]
  exact funext Frequency.exact_value
