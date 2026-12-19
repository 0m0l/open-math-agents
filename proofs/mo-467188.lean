import OMAStatements.S_mo_467188
import Mathlib

-- Credit: @damred

/-!
# Gaussian primes in translates of rank-two lattices

Source: Daniel Lang, [MathOverflow 467188](https://mathoverflow.net/questions/467188);
formalization credited in statements/mo-467188.lean. Achim Krause's
comment there points to the ideal-lattice case and Dirichlet's theorem
over the Gaussian integers.

We prove the required Gaussian progression theorem here. The elementary
step is to choose a residue class prime to a rational modulus inside the
translate. For each rational prime dividing the modulus we avoid the two
conjugate divisibility conditions simultaneously, and then use CRT.

The analytic step uses David Loeffler's Hurwitz theta kernels, Mellin
continuation, and Michael Stoll's L-series and complex positivity
results from mathlib.
All sums over primes or elements retain every associate, so the unit count
appears in the logarithmic-derivative identity. Orthogonality (in the
style of Stoll's DirichletCharacter.sum_characters_eq_zero) projects
onto a residue class up to units.

Write F for the product over unit-invariant characters of the entire
factors (the principal series is multiplied by s−1). If a unit class
contains only finitely many primes, its filtered prime-power sum is
regular across 1. An identity for a twisted derivative of the product
then gives F(1) = 0; no individual series needs to be divided out.

Consequently B = F/(s−1) would be entire. On the far right one has
B' = −L B with L a Dirichlet series with nonnegative coefficients,
from the same identity for the trivial class. Normalize B(c) to 1 at
some large positive real c; Leibniz then gives alternating derivatives
at c. The Taylor expansion makes B(−1)/B(c) at least 1, contrary to
the zero from the reciprocal gamma factor.
-/


/-! ## The local obstruction, CRT, and the adjugate inclusion -/

namespace AffinePrime

abbrev G := GaussianInt

def grid (a x w : G) (s t : ℤ) : G := a + s • x + t • w

def Primitive (a x w : G) : Prop :=
  ∀ π : G, Prime π → ¬(π ∣ a ∧ π ∣ x ∧ π ∣ w)

lemma free_prime {a x w : G} (h : Primitive a x w) {π : G} (hp : Prime π) :
    ∃ s t : ℤ, ¬ π ∣ grid a x w s t := by
  by_contra! hh
  have ha : π ∣ a := by simpa [grid] using hh 0 0
  have hx : π ∣ x := by simpa [grid] using dvd_sub (hh 1 0) ha
  have hw : π ∣ w := by simpa [grid] using dvd_sub (hh 0 1) ha
  exact h π hp ⟨ha,hx,hw⟩

lemma twice_additive (z : G) : z + star z = 2 * (z.re : G) := by
  ext <;> simp; ring

lemma two_lines {a x w : G} (h : Primitive a x w) {π : G} (hp : Prime π) :
    ∃ s t : ℤ, ¬ π ∣ grid a x w s t * star (grid a x w s t) := by
  obtain ⟨s,t,hu⟩ := free_prime h hp
  obtain ⟨s',t',hv⟩ := free_prime h (show Prime (star π) from
    (MulEquiv.prime_iff (starRingAut (R := G))).2 hp)
  let u := grid a x w s t
  let v := grid a x w s' t'
  have hv' : ¬π ∣ star v := by
    intro ht
    exact hv (by simpa [v] using map_dvd (starRingAut (R := G)) ht)
  by_contra! hall
  have hu' : π ∣ star u := (hp.dvd_mul.mp (hall s t)).resolve_left hu
  have hv0 : π ∣ v := (hp.dvd_mul.mp (hall s' t')).resolve_right hv'
  have htwo : ¬π ∣ (2:G) := by
    intro ht
    apply hu
    have hs : π ∣ u + star u := by rw [twice_additive]; exact dvd_mul_of_dvd_left ht _
    simpa using dvd_sub hs hu'
  have H : grid a x w (2*s-s') (2*t-t') = 2*u-v := by
    simp only [u,v,grid,zsmul_eq_mul]
    push_cast; ring
  have H' := hall (2*s-s') (2*t-t')
  rw [H] at H'
  rcases hp.dvd_mul.mp H' with h1 | h1
  · have : π ∣ 2*u := by simpa using dvd_add h1 hv0
    exact hu ((hp.dvd_mul.mp this).resolve_left htwo)
  · rw [star_sub, star_mul, star_ofNat] at h1
    exact hv' (by simpa using dvd_sub (dvd_mul_of_dvd_left hu' 2) h1)

lemma local_norm {a x w : G} (h : Primitive a x w) {p : ℕ} (hp : p.Prime) :
    ∃ s t : ℤ, ¬(p:ℤ) ∣ (grid a x w s t).norm := by
  have hnu : ¬ IsUnit (p : G) := by
    rw [Zsqrtd.isUnit_iff_norm_isUnit, Zsqrtd.norm_natCast]
    intro hu
    have hp' : Prime (p:ℤ) := by simpa [Int.prime_iff_natAbs_prime]
    exact hp'.not_isUnit (isUnit_of_mul_isUnit_left hu)
  obtain ⟨π,hir,hπ⟩ := WfDvdMonoid.exists_irreducible_factor hnu (by exact_mod_cast hp.ne_zero)
  obtain ⟨s,t,ho⟩ := two_lines h (irreducible_iff_prime.mp hir)
  refine ⟨s,t,fun hv => ho ?_⟩
  rw [← Zsqrtd.norm_eq_mul_conj]
  exact dvd_trans hπ (by simpa only [Int.coe_castRingHom, Int.cast_natCast] using map_dvd (Int.castRingHom G) hv)

lemma simultaneous (q : ℕ) (a : ℕ → ℤ) :
    ∃ k : ℤ, ∀ p ∈ q.primeFactors, k ≡ a p [ZMOD p] := by
  let A (p : ℕ) := (a p % (p:ℤ)).toNat
  have prime {p : ℕ} (hp : p ∈ q.primeFactors) := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset A id q.primeFactors
    (fun p hp => (prime hp).ne_zero) (by
      intro p hp r hr hpr
      exact (Nat.coprime_primes (prime hp) (prime hr)).mpr hpr)
  refine ⟨k,fun p hp => (Int.natCast_modEq_iff.mpr (hk p hp)).trans ?_⟩
  unfold A
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (prime hp).ne_zero))]
  simp [Int.ModEq]

lemma grid_norm {p s t u v : ℤ} (hs : s ≡ u [ZMOD p]) (ht : t ≡ v [ZMOD p]) (a x w : G) :
    (grid a x w s t).norm ≡ (grid a x w u v).norm [ZMOD p] := by
  have hh (r i j : ℤ) :
      r + s*i + t*j ≡ r + u*i + v*j [ZMOD p] :=
    ((Int.ModEq.refl r).add (hs.mul_right i)).add (ht.mul_right j)
  simp only [grid, Zsqrtd.norm_def, zsmul_eq_mul, Zsqrtd.re_add, Zsqrtd.im_add,
    Zsqrtd.re_smul, Zsqrtd.im_smul]
  exact ((hh ..).mul (hh ..)).sub (((hh ..).mul_left _).mul (hh ..))

lemma primitive_shift {a x w : G} (h : Primitive a x w) (q : ℕ) (hq : q ≠ 0) :
    ∃ s t : ℤ, IsCoprime (grid a x w s t) (q:G) := by
  have ha (p : ℕ) : ∃ s t : ℤ, p.Prime → ¬(p:ℤ) ∣ (grid a x w s t).norm := by
    by_cases hp : p.Prime
    · obtain ⟨s,t,hs⟩ := local_norm h hp
      exact ⟨s,t,fun _ => hs⟩
    exact ⟨0,0,fun h => (hp h).elim⟩
  choose s t ht using ha
  obtain ⟨S,hS⟩ := simultaneous q s
  obtain ⟨T,hT⟩ := simultaneous q t
  let b := grid a x w S T
  have hc : IsCoprime b.norm (q:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    by_contra hc
    obtain ⟨p,hp,hpn,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hm := Nat.mem_primeFactors.mpr ⟨hp,hpq,hq⟩
    apply ht p hp
    apply (grid_norm (hS p hm) (hT p hm) a x w).dvd_iff.mp
    exact Int.natCast_dvd.mpr hpn
  have hh := hc.map (Int.castRingHom G)
  simp only [Int.coe_castRingHom, Zsqrtd.norm_eq_mul_conj, Int.cast_natCast] at hh
  exact ⟨S,T,hh.of_isCoprime_of_dvd_left (dvd_mul_right b _)⟩

def N (z : G) : ℕ := z.norm.natAbs

@[simp] lemma cast_N (z : G) : (N z : ℤ) = z.norm := GaussianInt.abs_natCast_norm _

@[simp] lemma n_mul (z w : G) : N (z*w) = N z * N w := by
  simp only [N, Zsqrtd.norm_mul, Int.natAbs_mul]

@[simp] lemma n_one : N 1 = 1 := by simp [N]

@[simp] lemma n_zero_iff (z : G) : N z = 0 ↔ z = 0 := by
  simp [N,GaussianInt.norm_eq_zero]

lemma norm_one_iff (z : G) : N z = 1 ↔ IsUnit z := by
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq]
  rfl

lemma norm_prime {p : G} (hp : Prime p) : 2 ≤ N p := by
  have hi : N p ≠ 1 := fun h => hp.not_isUnit ((norm_one_iff _).mp h)
  have hz : N p ≠ 0 := fun h => hp.ne_zero ((n_zero_iff _).mp h)
  omega

lemma finite_disc (b : ℕ) : {z : G | N z ≤ b}.Finite := by
  have h := Set.finite_Icc (-(b:ℤ)) (b:ℤ)
  refine ((h.prod h).image (fun z => (⟨z.1,z.2⟩:G))).subset ?_
  intro z hz
  change N z ≤ b at hz
  rw [N,GaussianInt.natAbs_norm_eq] at hz
  have hx : z.re.natAbs ≤ z.re.natAbs*z.re.natAbs := Nat.le_mul_self _
  have hy : z.im.natAbs ≤ z.im.natAbs*z.im.natAbs := Nat.le_mul_self _
  exact ⟨(z.re,z.im),⟨⟨by dsimp;omega,by dsimp;omega⟩,⟨by dsimp;omega,by dsimp;omega⟩⟩,rfl⟩

lemma finite_units : Finite Gˣ := by
  letI := (finite_disc 1).to_subtype
  exact Finite.of_injective
    (fun u : Gˣ => (⟨u.val,((norm_one_iff _).mpr u.isUnit).le⟩ : {z : G | N z ≤ 1}))
    (by intro u v he; exact Units.ext (congrArg Subtype.val he))

lemma need {a x w : G} (hi : {z : G | Prime z ∧ ∃ s t : ℤ, z = grid a x w s t}.Infinite) :
    Primitive a x w := by
  rintro π hp ⟨ha,hx,hw⟩
  letI := finite_units
  apply hi
  refine (Set.finite_range (fun u : Gˣ => π * u.val)).subset ?_
  rintro z ⟨hz,s,t,rfl⟩
  apply hp.associated_of_dvd hz
  simp only [grid,zsmul_eq_mul]
  exact dvd_add (dvd_add ha (dvd_mul_of_dvd_right hx _)) (dvd_mul_of_dvd_right hw _)

def det (x w : G) : ℤ := x.re * w.im - x.im * w.re

lemma parallel (x w z : G) :
    (det x w:G)*z = det z w • x + det x z • w := by
  ext <;> simp only [zsmul_eq_mul,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_smul,
    Zsqrtd.im_smul,det] <;> ring

lemma pullback {a x w z : G} {s t : ℤ} (h : ((det x w).natAbs:G) ∣ z-grid a x w s t) :
    ∃ i j : ℤ, z = grid a x w i j := by
  have hd : ((det x w):G) ∣ ((det x w).natAbs:G) := by
    have h0 : det x w ∣ ((det x w).natAbs:ℤ) := by simp
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using map_dvd (Int.castRingHom G) h0
  obtain ⟨y,hy⟩ := hd.trans h
  rw [parallel] at hy
  refine ⟨s + det y w,t + det x y,?_⟩
  rw [sub_eq_iff_eq_add.mp hy]
  simp only [grid,add_smul]
  abel

end AffinePrime

/-! ## Passing to residue classes modulo rational integers -/

namespace AffinePrime
noncomputable section

abbrev I (q : ℕ) := Ideal.span ({(q : G)} : Set G)
abbrev Q (q : ℕ) := G ⧸ I q
abbrev proj (q : ℕ) := Ideal.Quotient.mk (I q)

lemma proj_eq {q : ℕ} {z w : G} : proj q z = proj q w ↔ (q:G) ∣ z - w :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

lemma proj_mod (q : ℕ) (z : G) : proj q (z % (q:G)) = proj q z := by
  rw [proj_eq, EuclideanDomain.mod_eq_sub_mul_div]
  simp

lemma finite_Q {q : ℕ} (hq : q ≠ 0) : Finite (Q q) := by
  letI := (finite_disc (N q)).to_subtype
  refine Finite.of_surjective (fun z : {z : G | N z ≤ N q} => proj q z.val) ?_
  intro r
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨⟨z % (q : G),(GaussianInt.natAbs_norm_mod_lt _ (by exact_mod_cast hq : (q:G) ≠ 0)).le⟩,
    proj_mod _ _⟩

lemma nontrivial_Q {q : ℕ} (hq : 1 < q) : Nontrivial (Q q) := by
  refine ⟨1,0,fun he => ?_⟩
  have hd : (q:G) ∣ (1:G) := by
    simpa using proj_eq.mp (show proj q 1 = proj q 0 by simpa)
  have hh := (norm_one_iff _).mpr (isUnit_of_dvd_one hd)
  simp only [N,Zsqrtd.norm_natCast,Int.natAbs_mul,Int.natAbs_natCast] at hh
  nlinarith

def lift {q : ℕ} (r : Q q) := (Ideal.Quotient.mk_surjective r).choose

@[simp] lemma proj_lift {q : ℕ} (r : Q q) : proj q (lift r) = r :=
  (Ideal.Quotient.mk_surjective r).choose_spec

def splitEq {q : ℕ} (hq : q ≠ 0) : Q q × G ≃ G :=
  Equiv.ofBijective (fun r => lift r.1 + (q:G) * r.2) (by
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ h
      change lift a + (q:G)*x = lift b + (q:G)*y at h
      have hab : a = b := by
        rw [← proj_lift a, ← proj_lift b, proj_eq]
        exact ⟨y-x, by rw [mul_sub]; linear_combination h⟩
      subst b
      have hx := mul_left_cancel₀ (by exact_mod_cast hq : (q:G) ≠ 0) (add_left_cancel h)
      exact Prod.ext rfl hx
    · intro z
      obtain ⟨x,hx⟩ := proj_eq.mp (proj_lift (proj q z)).symm
      exact ⟨(proj q z,x), by dsimp; rw [← hx]; abel⟩)

lemma isUnit_proj {q : ℕ} {z : G} (h : IsCoprime z (q:G)) :
    IsUnit (proj q z) := by
  have hzero : proj q (q:G) = 0 := by
    rw [← map_zero (proj q),proj_eq]; simp
  have he := h.map (proj q)
  rw [hzero] at he
  exact isCoprime_zero_right.mp he

def Progressions : Prop :=
  ∀ q : ℕ, 1 < q → ∀ b : Q q, IsUnit b →
    {z : G | Prime z ∧ proj q z = b}.Infinite

lemma conclude (hh : Progressions) (a x w : G) (hd : det x w ≠ 0) :
    {z : G | Prime z ∧ ∃ s t : ℤ, z = grid a x w s t}.Infinite ↔ Primitive a x w := by
  refine ⟨need,fun h => ?_⟩
  let q := 2 * (det x w).natAbs
  have hq : 1 < q := by dsimp [q]; omega
  obtain ⟨s,t,hs⟩ := primitive_shift h q (by omega)
  refine (hh q hq _ (isUnit_proj hs)).mono ?_
  rintro z ⟨hp,hz⟩
  exact ⟨hp,pullback (dvd_trans (by simp [q]) (proj_eq.mp hz))⟩

end
end AffinePrime

/-! ## Convergence on the Gaussian lattice and grouping by norm -/

namespace AffinePrime
noncomputable section
open Complex Set

def coords : G ≃ ℤ × ℤ where
  toFun z := (z.re,z.im)
  invFun z := ⟨z.1,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma cast_N_real (z : G) : (N z : ℝ) = (z.re:ℝ)^2 + (z.im:ℝ)^2 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (cast_N z)
  rw [Zsqrtd.norm_def] at h
  push_cast at h
  nlinarith

lemma inv_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun z : G => 1 / (N z : ℝ) ^ σ) := by
  let f (n : ℤ) := 1 / |(n:ℝ) + 1/2| ^ σ
  have hf : Summable f := (Real.summable_one_div_int_add_rpow _ _).mpr hσ
  have hf0 : 0 ≤ f := by intro n; dsimp [f]; positivity
  have hr : Summable (fun z : G => (2:ℝ)^σ * (f z.re * f z.im)) :=
    (coords.summable_iff.mpr (hf.mul_of_nonneg hf hf0 hf0)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_) hr
  by_cases hz : N z = 0
  · rw [hz,Nat.cast_zero,Real.zero_rpow (by linarith : σ ≠ 0),div_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (hf0 _) (hf0 _))
  have hv (n : ℤ) : 0 < |(n:ℝ) + 1/2| := by
    rw [abs_pos]
    rcases lt_or_ge n 0 with hn|hn
    · have : (n:ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      linarith
    · have : 0 ≤ (n:ℝ) := by exact_mod_cast hn
      linarith
  have hn : (1:ℝ) ≤ N z := by exact_mod_cast (show 1 ≤ N z by omega)
  have hh : |(z.re:ℝ)+1/2| * |(z.im:ℝ)+1/2| ≤ 2 * N z := by
    rw [← abs_mul,abs_le]
    rw [cast_N_real] at hn ⊢
    constructor
    · nlinarith [sq_nonneg ((z.re:ℝ)+1/2 + ((z.im:ℝ)+1/2)),
        sq_nonneg ((z.re:ℝ)-1/2),sq_nonneg ((z.im:ℝ)-1/2)]
    · nlinarith [sq_nonneg ((z.re:ℝ)+1/2 - ((z.im:ℝ)+1/2)),
        sq_nonneg ((z.re:ℝ)-1/2),sq_nonneg ((z.im:ℝ)-1/2)]
  dsimp [f]
  rw [div_mul_div_comm,one_mul,← Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    ← mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos (mul_pos (hv _) (hv _)) _)).mpr
  rw [one_mul,← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hh (by linarith)

def coeff {ι : Type} (m : ι → ℕ) (w : ι → ℂ) (n : ℕ) :=
  ∑' i : m ⁻¹' {n}, w i.val

lemma grouped {ι : Type} (m : ι → ℕ) (w : ι → ℂ) {s a : ℂ} (hs : s ≠ 0)
    (h : HasSum (fun i => w i / (m i : ℂ) ^ s) a) :
    LSeriesHasSum (coeff m w) s a := by
  refine (h.tsum_fiberwise m).congr_fun ?_
  intro n
  rw [LSeries.term_def]
  by_cases hn : n = 0
  · subst n
    simp only [if_true]
    have hw (i : m ⁻¹' {(0:ℕ)}) : m i.val = 0 := i.property
    simp [hw,Complex.zero_cpow hs]
  · rw [if_neg hn,coeff,← tsum_div_const]
    apply tsum_congr
    intro i
    rw [show m i.val = n from i.property]

lemma coeff_log {ι : Type} (m : ι → ℕ) (w : ι → ℂ) :
    LSeries.logMul (coeff m w) = coeff m (fun i => Complex.log (m i) * w i) := by
  funext n
  change Complex.log n * ∑' i : m ⁻¹' {n}, w i.val = _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  dsimp only
  rw [show m i.val = n from i.property]

end
end AffinePrime

/-! ## A product of two real theta kernels gives weight one -/

namespace AffinePrime
noncomputable section
open Complex Filter Topology Asymptotics Set MeasureTheory HurwitzZeta

lemma pair_decay (f g : ℝ → ℂ) (a b : ℂ)
    (hf : ∀ r : ℝ, (f · - a) =O[atTop] (· ^ r))
    (hg : ∀ r : ℝ, (g · - b) =O[atTop] (· ^ r)) (r : ℝ) :
    (fun x => f x * g x - a*b) =O[atTop] (· ^ r) := by
  have H : (fun x => (f x - a) * (g x - b)) =O[atTop] (fun x => x ^ r) := by
    simpa using (hf r).mul (hg 0)
  have e : (fun x => f x * g x - a*b) =
      (fun x => (f x-a)*(g x-b)+a*(g x-b)+b*(f x-a)) := by
    funext x; ring
  rw [e]
  exact (H.add ((hg r).const_mul_left a)).add ((hf r).const_mul_left b)

def kernel (a b : UnitAddCircle) : WeakFEPair ℂ where
  f x := (hurwitzEvenFEPair a).f x * (hurwitzEvenFEPair b).f x
  g x := (hurwitzEvenFEPair a).g x * (hurwitzEvenFEPair b).g x
  hf_int := ((continuous_ofReal.comp_continuousOn (continuousOn_evenKernel a)).mul
    (continuous_ofReal.comp_continuousOn (continuousOn_evenKernel b))).locallyIntegrableOn
      measurableSet_Ioi
  hg_int := ((continuous_ofReal.comp_continuousOn (continuousOn_cosKernel a)).mul
    (continuous_ofReal.comp_continuousOn (continuousOn_cosKernel b))).locallyIntegrableOn
      measurableSet_Ioi
  k := 1
  hk := one_pos
  ε := 1
  hε := one_ne_zero
  f₀ := (hurwitzEvenFEPair a).f₀ * (hurwitzEvenFEPair b).f₀
  g₀ := 1
  hf_top := pair_decay _ _ _ _ (hurwitzEvenFEPair a).hf_top (hurwitzEvenFEPair b).hf_top
  hg_top r := by
    simpa only [hurwitzEvenFEPair, one_mul] using
      pair_decay _ _ _ _ (hurwitzEvenFEPair a).hg_top (hurwitzEvenFEPair b).hg_top r
  h_feq x hx := by
    rw [(hurwitzEvenFEPair a).h_feq x hx, (hurwitzEvenFEPair b).h_feq x hx]
    have hh : x ^ ((1:ℝ)/2) * x ^ ((1:ℝ)/2) = x := by
      rw [← Real.rpow_add (show 0 < x from hx), add_halves, Real.rpow_one]
    simp only [hurwitzEvenFEPair, one_mul, smul_eq_mul, Real.rpow_one]
    conv => rhs; lhs; rw [← hh, ofReal_mul]
    ring


def theta (q : ℕ) (z : G) : WeakFEPair ℂ :=
  kernel ((z.re:ℝ) / q : ℝ) ((z.im:ℝ) / q : ℝ)

lemma theta_at_zero {q : ℕ} (hq : 0 < q) {z : G} (hz : ¬ (q:G) ∣ z) :
    (theta q z).f₀ = 0 := by
  have H (x : ℤ) (h : ((x / q : ℝ) : UnitAddCircle) = 0) : (q:ℤ) ∣ x := by
    obtain ⟨t,ht⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
    rw [zsmul_eq_mul,mul_one] at ht
    have : (x:ℝ) = q * (t:ℝ) := by
      rw [mul_comm]
      exact ((eq_div_iff (by positivity : (q:ℝ) ≠ 0)).mp ht).symm
    exact ⟨t,by exact_mod_cast this⟩
  simp only [theta,kernel,hurwitzEvenFEPair]
  split_ifs with hr hi <;> try simp
  obtain ⟨u,hu⟩ := H _ hr
  obtain ⟨v,hv⟩ := H _ hi
  refine (hz ⟨(⟨u,v⟩:G),?_⟩).elim
  ext <;> simp [hu,hv]

lemma theta_series {q : ℕ} (hq : 0 < q) (z : G) {x : ℝ} (hx : 0 < x) :
    HasSum (fun v : G => (Real.exp (-Real.pi * (N (z + q*v) / (q:ℝ)^2) * x) : ℂ))
      ((theta q z).f x) := by
  have ha := hasSum_int_evenKernel ((z.re:ℝ)/q) hx
  have hb := hasSum_int_evenKernel ((z.im:ℝ)/q) hx
  have hc := ha.mul hb (summable_mul_of_summable_norm ha.summable.norm hb.summable.norm)
  have h' := (coords.hasSum_iff).mpr (Complex.hasSum_ofReal.mpr hc)
  simp only [theta,kernel,hurwitzEvenFEPair,Function.comp_apply,← ofReal_mul]
  refine h'.congr_fun ?_
  · intro v
    simp only [coords, Equiv.coe_fn_mk, Function.comp_apply, ← Real.exp_add,cast_N_real,
      Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_natCast,
      Zsqrtd.im_natCast,zero_mul, mul_zero,add_zero]
    apply congrArg Complex.ofReal
    apply congrArg Real.exp
    push_cast
    field_simp [show (q:ℝ) ≠ 0 by positivity]
    ring

def scale (q : ℕ) (s : ℂ) :=
  (Real.pi:ℂ)^s * (Gamma s)⁻¹ * ((q:ℂ)^2)^(-s)

lemma scale_diff {q : ℕ} (hq : 0 < q) : Differentiable ℂ (scale q) := by
  intro s
  exact ((differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))).mul
    (differentiable_one_div_Gamma _)).mul
    (differentiableAt_id.neg.const_cpow (Or.inl (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hq.ne'))))

lemma scale_neg (q : ℕ) : scale q (-1) = 0 := by
  have ht := Complex.Gamma_neg_nat_eq_zero 1
  norm_num at ht
  simp [scale,ht]

lemma scale_one {q : ℕ} (hq : 0 < q) : scale q 1 ≠ 0 := by
  simp only [scale,cpow_one,Gamma_one,inv_one,mul_one]
  exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    (cpow_ne_zero_iff.mpr (Or.inl (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hq.ne'))))

lemma theta_mellin {q : ℕ} (hq : 0 < q) {z : G} (hz : ¬ (q:G) ∣ z)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : G => 1 / (N (z + q*v) : ℂ)^s)
      (scale q s * ((theta q z).Λ₀ s + 1 / (s - 1))) := by
  letI : Countable G := Countable.of_equiv _ coords.symm
  let f (v : G) := z + q*v
  let p (v : G) := (N (f v):ℝ) / (q:ℝ)^2
  have hf (v : G) : f v ≠ 0 := by
    intro he
    apply hz
    refine ⟨-v,?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left he
  have hp (v : G) : 0 < p v := by
    have h : 0 < N (f v) := Nat.pos_of_ne_zero (mt (n_zero_iff _).mp (hf v))
    dsimp [p]; positivity
  have hi : Function.Injective f := by
    intro u v h
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne' : (q:G) ≠ 0) (add_left_cancel h)
  have summ : Summable (fun v : G => ‖(1:ℂ)‖ / p v ^ s.re) := by
    refine ((inv_summable hs).comp_injective hi |>.mul_left (((q:ℝ)^2)^s.re)).congr ?_
    intro i
    simp only [p,Function.comp_apply,norm_one,Real.div_rpow (Nat.cast_nonneg _) (by positivity : (0:ℝ) ≤ (q:ℝ)^2)]
    rw [div_div_eq_mul_div, one_mul,← mul_div_assoc,mul_one]
  have hs0 : 0 < s.re := by linarith
  have h₀ := theta_at_zero hq hz
  have hm := (theta q z).hasMellin (s := s) (by exact hs)
  have hS := hasSum_mellin_pi_mul₀ (a := fun _ : G => (1:ℂ))
    (F := fun t => (theta q z).f t - (theta q z).f₀)
    (fun i => (hp i).le) hs0 (by
      intro t ht
      rw [h₀,sub_zero]
      refine (theta_series hq z ht).congr_fun fun i => ?_
      rw [if_neg (hp i).ne',one_mul]) summ
  rw [hm.2] at hS
  have he : (theta q z).Λ s = (theta q z).Λ₀ s + 1 / (s - 1) := by
    rw [WeakFEPair.Λ,h₀,smul_zero,sub_zero]
    change _ - (1 / ((↑(1:ℝ):ℂ)-s)) • (1:ℂ) = _
    rw [ofReal_one,smul_eq_mul,mul_one, ← neg_sub s 1, div_neg,sub_neg_eq_add]
  rw [he] at hS
  refine (hS.mul_left (scale q s)).congr_fun ?_
  intro v
  have hπ : (Real.pi:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have hq' : ((q:ℂ)^2)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hq.ne')))
  have hΓ := Gamma_ne_zero_of_re_pos hs0
  have hh := div_cpow_ofReal_nonneg (Nat.cast_nonneg (N (f v))) (sq_nonneg (q:ℝ)) s
  dsimp only [p]
  rw [ofReal_div,hh]
  simp only [scale,ofReal_natCast,ofReal_pow,cpow_neg,f]
  field_simp

end
end AffinePrime

/-! ## Continuation of the character series, with the principal pole removed -/

namespace AffinePrime
noncomputable section
open Complex Set Classical

abbrev Ch (q : ℕ) := MulChar (Q q) ℂ
variable {q : ℕ} [Fintype (Q q)] [Nontrivial (Q q)]

lemma char_norm (χ : Ch q) (z : Q q) : ‖χ z‖ ≤ 1 := by
  by_cases hz : IsUnit z
  · letI := Fintype.ofFinite (Q q)ˣ
    have h := congrArg (fun f : Ch q => f z) χ.pow_card_eq_one
    simp only [MulChar.pow_apply' _ Fintype.card_ne_zero,MulChar.one_apply hz] at h
    exact (Complex.norm_eq_one_of_pow_eq_one h Fintype.card_ne_zero).le
  simp [χ.map_nonunit hz]

lemma gaussian_sum {s : ℂ} (hs : 1 < s.re) (χ : Ch q) :
    Summable (fun z : G => χ (proj q z) / (N z : ℂ)^s) := by
  refine Summable.of_norm_bounded (inv_summable hs) ?_
  intro z
  by_cases hz : N z = 0
  · have h0 := (n_zero_iff _).mp hz
    subst z
    simp [χ.map_nonunit not_isUnit_zero,hz,Complex.zero_cpow (show s ≠ 0 by rintro rfl;norm_num at hs),Real.zero_rpow (show s.re ≠ 0 by linarith)]
  rw [norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hz)]
  exact div_le_div_of_nonneg_right (char_norm _ _) (by positivity)

def part (χ : Ch q) (s : ℂ) : ℂ :=
  ∑ a : Q q, χ a * (theta q (lift a)).Λ₀ s

def factor (χ : Ch q) (s : ℂ) : ℂ :=
  scale q s * (if χ = 1 then (s-1)*part χ s + ∑ a : Q q, χ a else part χ s)

lemma part_diff (χ : Ch q) : Differentiable ℂ (part χ) :=
  fun _ => DifferentiableAt.fun_sum fun a _ =>
    (differentiableAt_const _).mul ((theta q (lift a)).differentiable_Λ₀ _)

lemma factor_diff (hq : 0 < q) (χ : Ch q) : Differentiable ℂ (factor χ) := by
  apply (scale_diff hq).mul
  by_cases h : χ = 1
  · simp only [if_pos h]
    exact (((differentiable_id.sub_const _).mul (part_diff _)).add_const _)
  simpa [h] using part_diff χ

lemma factor_neg (χ : Ch q) : factor χ (-1) = 0 := by simp [factor,scale_neg]

lemma factor_one (hq : 0 < q) : factor (1 : Ch q) 1 ≠ 0 := by
  simp only [factor,if_true,sub_self,zero_mul,zero_add]
  rw [MulChar.sum_one_eq_card_units]
  exact mul_ne_zero (scale_one hq) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma proj_split (hq : q ≠ 0) (r : Q q) (z : G) :
    proj q (splitEq hq (r,z)) = r := by
  apply Eq.trans _ (proj_lift r)
  apply proj_eq.mpr
  change (q:G) ∣ lift r + q*z - lift r
  simp

lemma char_sum (hq : 0 < q) (χ : Ch q) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : G => χ (proj q z) / (N z:ℂ)^s)
      (scale q s * (part χ s + (∑ a : Q q, χ a) / (s-1))) := by
  let f (z : G) := χ (proj q z) / (N z:ℂ)^s
  let g (r : Q q) := scale q s * (χ r * (theta q (lift r)).Λ₀ s + χ r / (s-1))
  have hr (r : Q q) : HasSum (fun z : G => f (splitEq hq.ne' (r,z))) (g r) := by
    simp only [f,proj_split]
    by_cases hz : r = 0
    · simp [hz,g,χ.map_nonunit not_isUnit_zero]
    have hd : ¬(q:G) ∣ lift r := by
      intro h
      exact hz (by simpa using (proj_eq.mpr (show (q:G) ∣ lift r - 0 by simpa)))
    refine (?_ : χ r * (scale q s * ((theta q (lift r)).Λ₀ s + 1 / (s - 1))) = g r) ▸ ?_
    · dsimp [g];ring
    · refine ((theta_mellin hq hd hs).mul_left (χ r)).congr_fun fun z => ?_
      rw [← mul_div_assoc,mul_one]
      rfl
  have hf : Summable f := gaussian_sum hs χ
  have hh := ((splitEq hq.ne').summable_iff.mpr hf).hasSum.prod_fiberwise hr
  have he : ∑' x, (f ∘ (splitEq hq.ne')) x = scale q s * (part χ s + (∑ a : Q q, χ a)/(s-1)) := by
    rw [← hh.tsum_eq,tsum_fintype,part,Finset.sum_div,← Finset.sum_add_distrib,Finset.mul_sum]
  rw [← he]
  exact (splitEq hq.ne').hasSum_iff.mp ((splitEq hq.ne').summable_iff.mpr hf).hasSum

def series (χ : Ch q) := LSeries (coeff N (fun z => χ (proj q z)))

lemma factor_eq (hq : 0 < q) (χ : Ch q) {s : ℂ} (hs : 1 < s.re) :
    factor χ s = (if χ = 1 then s-1 else 1) * series χ s := by
  have h0 : s ≠ 0 := by rintro rfl;norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl;norm_num at hs)
  rw [factor,series,(grouped N (fun z => χ (proj q z)) h0 (char_sum hq χ hs)).LSeries_eq]
  split_ifs with h
  · field_simp
  · rw [MulChar.sum_eq_zero_of_ne_one h]
    ring

end
end AffinePrime

/-! ## Counting prime-power divisors with the full unit multiplicity -/

namespace AffinePrime
noncomputable section
open Complex Set Classical

abbrev P := {p : G // Prime p}
abbrev Event := P × ℕ

def power (e : Event) : G := e.1.val^(e.2+1)
def weight (p : P) : ℂ := log (N p.val)

lemma prime_pow_norm (p : P) (k : ℕ) : N (p.val^k) = N p.val ^k := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ,n_mul,ih,pow_succ]

lemma n_pos {z : G} (h : z ≠ 0) : 0 < N z := Nat.pos_of_ne_zero (mt (n_zero_iff z).mp h)

lemma le_norm_dvd {x z : G} (h : x ∣ z) (hz : z ≠ 0) : N x ≤ N z := by
  obtain ⟨y,rfl⟩ := h
  rw [n_mul]
  exact Nat.le_mul_of_pos_right _ (n_pos (right_ne_zero_of_mul hz))

lemma weight_sum (a : P) :
    HasSum (fun p : P => if p.val ∣ a.val then weight p else 0)
      ((Nat.card Gˣ:ℂ) * weight a) := by
  classical
  let f (u : Gˣ) : P := ⟨a.val*u.val, (show Associated a.val (a.val*u.val) from ⟨u,rfl⟩).prime_iff.mp a.property⟩
  have hf : Function.Injective f := fun _ _ h =>
    Units.ext (mul_left_cancel₀ a.property.ne_zero (congrArg Subtype.val h))
  refine (hf.hasSum_iff ?_).mp ?_
  · intro p hp
    split_ifs with h
    · obtain ⟨u,hu⟩ := (p.property.associated_of_dvd a.property h).symm
      exact (hp ⟨u,Subtype.ext hu⟩).elim
    rfl
  · letI := finite_units
    letI := Fintype.ofFinite Gˣ
    have he : HasSum (fun _ : Gˣ => weight a) ((Nat.card Gˣ:ℂ)*weight a) := by
      simpa [Nat.card_eq_fintype_card] using hasSum_fintype (fun _ : Gˣ => weight a)
    refine he.congr_fun ?_
    intro u
    have hd : (f u).val ∣ a.val := (show Associated a.val (f u).val from ⟨u,rfl⟩).symm.dvd
    simp only [Function.comp_apply,if_pos hd]
    simp [weight,f,(norm_one_iff u.val).mpr u.isUnit]

open Classical in
def summand (z : G) (e : Event) : ℂ :=
  if power e ∣ z then weight e.1 else 0

lemma hit_summable {z : G} (hz : z ≠ 0) : Summable (summand z) := by
  have hf : {p : P | N p.val ≤ N z}.Finite :=
    (finite_disc (N z)).preimage Subtype.val_injective.injOn
  have hg := hf.prod (Set.finite_Iio (N z))
  refine summable_of_hasFiniteSupport (hg.subset ?_)
  rintro ⟨p,k⟩ he
  change summand z (p,k) ≠ 0 at he
  have hd : p.val^(k+1) ∣ z := by
    by_contra h
    exact he (by simp [summand,power,h])
  refine ⟨le_norm_dvd (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) hd) hz,?_⟩
  have h := le_norm_dvd hd hz
  rw [prime_pow_norm] at h
  exact Nat.lt_trans (Nat.lt_succ_self _) (lt_of_lt_of_le Nat.lt_two_pow_self
    ((Nat.pow_le_pow_left (norm_prime p.property) _).trans h))

lemma prime_step (a p : P) {b : G} (hb : b ≠ 0) :
    (∑' k, summand (a.val*b) (p,k)) =
      (∑' k, summand b (p,k)) + (if p.val ∣ a.val then weight p else 0) := by
  classical
  by_cases hd : p.val ∣ a.val
  · have hj := (p.property.associated_of_dvd a.property hd).mul_right b
    have hf := (hit_summable (mul_ne_zero a.property.ne_zero hb)).prod_factor p
    rw [hf.tsum_eq_zero_add, if_pos hd, add_comm]
    congr 1
    · apply tsum_congr
      intro k
      have hk : power (p,k+1) ∣ a.val*b ↔ power (p,k) ∣ b := by
        rw [← hj.dvd_iff_dvd_right,power,power]
        exact (show p.val^((k+1)+1) ∣ p.val*b ↔ p.val^(k+1) ∣ b by
          rw [pow_succ' _ (k+1),mul_dvd_mul_iff_left p.property.ne_zero])
      unfold summand
      by_cases hd' : power (p,k) ∣ b
      · rw [if_pos (hk.mpr hd'), if_pos hd']
      rw [if_neg (mt hk.mp hd'),if_neg hd']
    · simp [summand,power,dvd_mul_of_dvd_left hd]
  · rw [if_neg hd,add_zero]
    apply tsum_congr
    intro k
    have hd' : power (p,k) ∣ a.val*b ↔ power (p,k) ∣ b :=
      ⟨p.property.pow_dvd_of_dvd_mul_left _ hd, fun h => dvd_mul_of_dvd_right h _⟩
    unfold summand
    by_cases hv : power (p,k) ∣ b
    · rw [if_pos (hd'.mpr hv),if_pos hv]
    rw [if_neg (mt hd'.mp hv),if_neg hv]

lemma sum_log_norm {z : G} (hz : z ≠ 0) :
    (∑' e, summand z e) = (Nat.card Gˣ:ℂ) * log (N z) := by
  classical
  induction z using WellFounded.induction (measure N).wf with
  | h z ih =>
    by_cases hu : IsUnit z
    · have hm (e : Event) : summand z e = 0 := by
        have h : ¬power e ∣ z := fun hd => e.1.property.not_isUnit
          (isUnit_of_dvd_unit (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero e.2)) hd) hu)
        simp [summand,h]
      simp [hm,(norm_one_iff _).mpr hu]
    obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hz
    let a : P := ⟨p,irreducible_iff_prime.mp hp⟩
    obtain ⟨b,hb⟩ := hd
    change z = a.val*b at hb
    subst z
    have hb := right_ne_zero_of_mul hz
    have h1 := ih b (show N b < N (a.val*b) by rw [n_mul]; nlinarith [n_pos hb, norm_prime a.property]) hb
    have h2 := (hit_summable hb).prod
    have h3 := weight_sum a
    rw [(hit_summable hz).tsum_prod]
    simp_rw [prime_step a _ hb]
    rw [h2.tsum_add h3.summable, ← (hit_summable hb).tsum_prod,h1,h3.tsum_eq,weight,n_mul]
    have hp0 : (N a.val:ℝ) ≠ 0 := by exact_mod_cast (n_pos a.property.ne_zero).ne'
    have hb0 : (N b:ℝ) ≠ 0 := by exact_mod_cast (n_pos hb).ne'
    simp only [← Complex.natCast_log]
    rw [Nat.cast_mul, Real.log_mul hp0 hb0,ofReal_add]
    ring

end
end AffinePrime

/-! ## Convergence of weighted prime-power sums and their tails -/

namespace AffinePrime
noncomputable section
open Complex Set

lemma weight_norm (p : P) : ‖weight p‖ = Real.log (N p.val) := by
  rw [weight, ← Complex.natCast_log, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg _)]

lemma ge_two (p : P) : (2:ℝ) ≤ N p.val := by exact_mod_cast norm_prime p.property

lemma pweight (p : P) (k l : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (h : 3/2 ≤ ((l:ℝ)+1)*σ) :
    ‖weight p‖ / (N (power (p,k+l)):ℝ)^σ ≤
      4 * (1 / (N p.val:ℝ)^((5:ℝ)/4)) * ((2:ℝ)^(-σ))^k := by
  let m : ℝ := N p.val
  have hm : 2 ≤ m := ge_two p
  have h0 : 0 < m := by linarith
  have hl : Real.log m ≤ 4 * m^((1:ℝ)/4) := by
    linarith [Real.log_le_rpow_div h0.le (by norm_num : (0:ℝ)<1/4)]
  rw [weight_norm,power,prime_pow_norm,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)]
  change Real.log m / m ^ (((k+l+1:ℕ):ℝ)*σ) ≤ 4 * (1 / m^((5:ℝ)/4)) * ((2:ℝ)^(-σ))^k
  have ht : m ^ ((3:ℝ)/2) * ((2:ℝ)^σ)^k ≤ m ^ (((k+l+1:ℕ):ℝ)*σ) := by
    calc
      _ ≤ m ^ ((3:ℝ)/2) * (m^σ)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (Real.rpow_le_rpow (by norm_num) hm hσ.le) k) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast h0.le, ← Real.rpow_add h0]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        push_cast
        linarith
  calc
    _ ≤ (4 * m^((1:ℝ)/4)) / (m^((3:ℝ)/2)*((2:ℝ)^σ)^k) :=
      div_le_div₀ (by positivity) hl (by positivity) ht
    _ = _ := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_pow]
      have he : m ^ ((3:ℝ)/2) = m ^ ((1:ℝ)/4) * m ^ ((5:ℝ)/4) := by
        rw [← Real.rpow_add h0]
        norm_num
      rw [he]
      field_simp

lemma weights_sum {σ : ℝ} (hσ : 0 < σ) (l : ℕ) (h : 3/2 ≤ ((l:ℝ)+1)*σ) :
    Summable (fun e : Event => ‖weight e.1‖ / (N (power (e.1,e.2+l)):ℝ)^σ) := by
  have h0 : (2:ℝ)^(-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr := summable_geometric_of_lt_one (by positivity) h0
  have hs : Summable (fun p : P => 4 * (1 / (N p.val:ℝ)^((5:ℝ)/4))) :=
    ((inv_summable (by norm_num : (1:ℝ)<5/4)).comp_injective
      (Subtype.val_injective (p := Prime))).mul_left 4
  exact Summable.of_nonneg_of_le (fun _ => by positivity) (fun e => pweight e.1 e.2 l hσ h)
    (hs.mul_of_nonneg hr (by intro;dsimp;positivity) (by intro;dsimp;positivity))

def mass (e : Event) := N (power e)
def flow (g : Event → ℂ) := LSeries (coeff mass g)

lemma event_norm (e : Event) : 0 < mass e := n_pos (pow_ne_zero _ e.1.property.ne_zero)

lemma flow_sum (g : Event → ℂ) {C : ℝ} (_hc : 0 ≤ C)
    (hg : ∀ e, ‖g e‖ ≤ C * ‖weight e.1‖)
    {s : ℂ} (hs : 0 < s.re) (l : ℕ) (h : 3/2 ≤ ((l:ℝ)+1)*s.re) :
    Summable (fun e : Event => g (e.1,e.2+l) / (mass (e.1,e.2+l):ℂ)^s) := by
  refine Summable.of_norm_bounded ((weights_sum hs l h).mul_left C) ?_
  intro e
  rw [norm_div,Complex.norm_natCast_cpow_of_pos (event_norm _),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hg _) (by positivity)

lemma flow_hasSum (g : Event → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ e, ‖g e‖ ≤ C * ‖weight e.1‖) {s : ℂ} (hs : 2 ≤ s.re) :
    HasSum (fun e : Event => g e / (mass e:ℂ)^s) (flow g s) := by
  have h1 : Summable (fun e : Event => g e / (mass e:ℂ)^s) := by
    simpa using flow_sum g hc hg (s := s) (by linarith) 0 (by simp;linarith)
  have h2 := grouped mass g (show s ≠ 0 by rintro rfl; norm_num at hs) h1.hasSum
  rw [flow,h2.LSeries_eq]
  exact h1.hasSum

lemma flow_near (g : Event → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ e, ‖g e‖ ≤ C * ‖weight e.1‖)
    (hf : {p : P | g (p,0) ≠ 0}.Finite) :
    LSeries.abscissaOfAbsConv (coeff mass g) ≤ ((3/4:ℝ):EReal) := by
  let s : ℂ := 3/4
  have hs : s.re = 3/4 := by norm_num [s]
  let F (e : Event) := g e / (mass e:ℂ)^s
  have htail : Summable (fun e : Event => F (e.1,e.2+1)) :=
    flow_sum g hc hg (by rw [hs];norm_num) 1 (by rw [hs];norm_num)
  have h0 : Summable (fun p : P => F (p,0)) := by
    refine summable_of_hasFiniteSupport (hf.subset ?_)
    intro p hp h
    exact hp (by simp [F,h])
  have h1 : Summable F := by
    rw [← summable_norm_iff, summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    have hk (p : P) : Summable (fun n : ℕ => ‖F (p,n)‖) :=
      (summable_nat_add_iff 1).mp (htail.norm.prod_factor p)
    refine ⟨hk,?_⟩
    refine (h0.norm.add htail.norm.prod).congr fun p => ?_
    exact ((hk p).tsum_eq_zero_add).symm
  have h2 := grouped mass g (show s ≠ 0 by norm_num [s]) h1.hasSum
  exact h2.LSeriesSummable.abscissaOfAbsConv_le.trans_eq (by rw [hs])

end
end AffinePrime

/-! ## A logarithmic derivative identity without dividing by any L-function -/

namespace AffinePrime
noncomputable section
open Complex Set Classical

lemma u_pos : 0 < Nat.card Gˣ := by
  letI := finite_units
  exact Nat.card_pos

lemma u_ne : (Nat.card Gˣ:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr u_pos.ne'

variable {q : ℕ} [Fintype (Q q)] [Nontrivial (Q q)]

def event (χ : Ch q) (e : Event) := χ (proj q (power e)) * weight e.1

lemma event_sum (χ : Ch q) {s : ℂ} (hs : 2 ≤ s.re) :
    HasSum (fun e : Event => event χ e / (mass e:ℂ)^s) (flow (event χ) s) := by
  refine flow_hasSum _ (C := 1) zero_le_one ?_ hs
  intro e
  rw [event,norm_mul]
  exact mul_le_mul_of_nonneg_right (char_norm _ _) (norm_nonneg _)

lemma series_sum (χ : Ch q) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : G => χ (proj q z) / (N z:ℂ)^s) (series χ s) := by
  have h := (gaussian_sum hs χ).hasSum
  rw [series,(grouped N (fun z => χ (proj q z)) (show s ≠ 0 by rintro rfl;norm_num at hs) h).LSeries_eq]
  exact h

lemma series_abscissa (χ : Ch q) :
    LSeries.abscissaOfAbsConv (coeff N (fun z => χ (proj q z))) ≤ ((2:ℝ):EReal) := by
  simpa using (grouped N (fun z => χ (proj q z)) (show (2:ℂ) ≠ 0 by norm_num)
    (series_sum χ (by norm_num))).LSeriesSummable.abscissaOfAbsConv_le

def includePair (a : Event × G) : G × Event := (power a.1 * a.2, a.1)

lemma includePair_inj : Function.Injective includePair := by
  rintro ⟨e,x⟩ ⟨e',y⟩ h
  simp only [includePair,Prod.mk.injEq] at h
  obtain ⟨h,rfl⟩ := h
  exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero _ e.1.property.ne_zero) h)

lemma cross {α β : Type} {f : α → ℂ} {g : β → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun x : α × β => f x.1 * g x.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm (f:=f) (g:=g) hf.summable.norm hg.summable.norm)

set_option maxHeartbeats 450000 in
lemma convolve (χ : Ch q) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun z : G => log (N z) * χ (proj q z) / (N z:ℂ)^s)
      (flow (event χ) s * series χ s / (Nat.card Gˣ:ℂ)) := by
  let f (z : G) := χ (proj q z) / (N z:ℂ)^s
  let F (x : G × Event) := f x.1 * summand x.1 x.2
  have hf := event_sum χ hs.le
  have hg := series_sum χ (s:=s) (by linarith)
  have hc : HasSum F (flow (event χ) s * series χ s) := by
    refine (includePair_inj.hasSum_iff ?_).mp ?_
    · rintro ⟨z,e⟩ hx
      have hn : ¬ power e ∣ z := by
        rintro ⟨a,rfl⟩
        exact hx ⟨(e,a),rfl⟩
      simp [F,summand,hn]
    · refine (cross hf hg).congr_fun ?_
      rintro ⟨e,x⟩
      simp only [Function.comp_apply,F,includePair,f,summand,dvd_mul_right,if_true,
        event,mass,map_mul,n_mul,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
      ring
  refine (hc.div_const (Nat.card Gˣ:ℂ)).prod_fiberwise ?_
  intro z
  by_cases hz : z = 0
  · subst z
    simp only [F,f,map_zero,χ.map_nonunit not_isUnit_zero,zero_div,zero_mul,mul_zero]
    exact hasSum_zero
  have he := (((hit_summable hz).hasSum.mul_left (f z)).div_const (Nat.card Gˣ:ℂ))
  rw [sum_log_norm hz] at he
  have hc' : f z * ((Nat.card Gˣ:ℂ)*log (N z)) / (Nat.card Gˣ:ℂ) =
      log (N z) * χ (proj q z) / (N z:ℂ)^s := by
    rw [div_eq_iff u_ne]
    dsimp [f]
    ring
  rw [hc'] at he
  exact he

lemma log_derivative (χ : Ch q) {s : ℂ} (hs : 2 < s.re) :
    deriv (series χ) s = - (flow (event χ) s * series χ s / (Nat.card Gˣ:ℂ)) := by
  have h0 : s ≠ 0 := by rintro rfl;norm_num at hs
  have ha := (series_abscissa χ).trans_lt (show ((2:ℝ):EReal) < (s.re:EReal) by exact_mod_cast hs)
  have hh := grouped N (fun z => log (N z) * χ (proj q z)) h0 (convolve χ hs)
  rw [series,LSeries_deriv ha,coeff_log,hh.LSeries_eq]
  rfl

end
end AffinePrime

/-! ## Orthogonality on classes modulo the image of the global units -/

namespace AffinePrime
noncomputable section
open Complex Set Classical

variable {q : ℕ} [Fintype (Q q)] [Nontrivial (Q q)]

def good (q : ℕ) [Fintype (Q q)] : Finset (Ch q) :=
  letI := Fintype.ofFinite (Ch q)
  Finset.univ.filter (fun χ : Ch q => ∀ u : Gˣ, χ (proj q u.val) = 1)

lemma good_iff {χ : Ch q} :
    χ ∈ good q ↔ ∀ u : Gˣ, χ (proj q u.val) = 1 := by
  simp [good]

lemma good_one : (1 : Ch q) ∈ good q :=
  good_iff.mpr fun u => MulChar.one_apply (u.isUnit.map (proj q))

lemma orthogonal (y : Q q) (hy : ¬ ∃ u : Gˣ, y * proj q u.val = 1) :
    (∑ χ ∈ good q, χ y) = 0 := by
  letI := Fintype.ofFinite (Ch q)
  letI := finite_units
  letI := Fintype.ofFinite Gˣ
  have hu (u : Gˣ) : ∑ χ : Ch q, χ (y * proj q u.val) = 0 := by
    obtain ⟨ψ,hψ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Q q) ℂ
      (show y * proj q u.val ≠ 1 from fun h => hy ⟨u,h⟩)
    refine eq_zero_of_mul_eq_self_left hψ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective ψ) _ _ fun χ => rfl
  have hv (χ : Ch q) : ∑ u : Gˣ, χ (y * proj q u.val) =
      if (∀ u : Gˣ, χ (proj q u.val) = 1) then χ y * Fintype.card Gˣ else 0 := by
    split_ifs with h
    · simp [map_mul,h,mul_comm]
    · push Not at h
      obtain ⟨u,hu⟩ := h
      refine eq_zero_of_mul_eq_self_left hu ?_
      rw [Finset.mul_sum]
      refine Fintype.sum_bijective _ (Group.mulLeft_bijective u) _ _ fun v => ?_
      simp only [Units.val_mul,map_mul]
      ring
  have hd : (∑ χ : Ch q, ∑ u : Gˣ, χ (y * proj q u.val)) = 0 := by
    rw [Finset.sum_comm]
    simp only [hu,Finset.sum_const_zero]
  apply (mul_eq_zero.mp (show (∑ χ ∈ good q, χ y) * (Fintype.card Gˣ:ℂ) = 0 from ?_)).resolve_right
  · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_mul,good,Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl ?_) hd
  intro χ _
  rw [hv]
  split_ifs <;> rfl

lemma char_filter (y : Q q) :
    (∑ χ ∈ good q, χ y) =
      if ∃ u : Gˣ, y * proj q u.val = 1 then ((good q).card:ℂ) else 0 := by
  split_ifs with h
  · obtain ⟨u,hu⟩ := h
    have he (χ : Ch q) (hχ : χ ∈ good q) : χ y = 1 := by
      simpa only [map_mul,good_iff.mp hχ u,mul_one,map_one] using congrArg χ hu
    simp [Finset.sum_congr rfl he]
  exact orthogonal y h

lemma first_term (χ : Ch q) (hχ : χ ∈ good q) :
    coeff N (fun z => χ (proj q z)) 1 = (Nat.card Gˣ:ℂ) := by
  let e : Gˣ ≃ (N ⁻¹' {1}) :=
    { toFun := fun u => ⟨u.val,(norm_one_iff _).mpr u.isUnit⟩
      invFun := fun z => ((norm_one_iff _).mp z.property).unit
      left_inv := fun _ => Units.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [coeff,← e.tsum_eq]
  change (∑' u : Gˣ, χ (proj q u.val)) = _
  simp only [good_iff.mp hχ,tsum_const,nsmul_eq_mul,mul_one]

end
end AffinePrime

/-! ## Filtering the prime-power series -/

namespace AffinePrime
noncomputable section
open Complex Set Classical
open scoped ComplexOrder

variable {q : ℕ} [Fintype (Q q)] [Nontrivial (Q q)]

def average (y : Q q) (e : Event) : ℂ :=
  ((∑ χ ∈ good q, χ (y * proj q (power e))) * weight e.1) / (Nat.card Gˣ:ℂ)

lemma avg_bound (y : Q q) (e : Event) :
    ‖average y e‖ ≤ ((good q).card:ℝ) / Nat.card Gˣ * ‖weight e.1‖ := by
  simp only [average,norm_div,norm_mul,Complex.norm_natCast,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := good q) (fun χ _ => char_norm χ (y * proj q (power e))))

lemma avg_pos (y : Q q) : 0 ≤ coeff mass (average y) := by
  intro n
  apply tsum_nonneg
  intro e
  change 0 ≤ average y e.val
  rw [average,char_filter,weight,← Complex.natCast_log]
  split_ifs
  · simp only [← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_div,
      Complex.zero_le_real]
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (by positivity)
  simp

lemma avg_sum (y : Q q) {s : ℂ} (hs : 2 < s.re) :
    flow (average y) s = (∑ χ ∈ good q, χ y * flow (event χ) s) / (Nat.card Gˣ:ℂ) := by
  have ha (χ : Ch q) (_ : χ ∈ good q) :
      HasSum (fun e : Event => χ y * (event χ e / (mass e:ℂ)^s))
        (χ y * flow (event χ) s) := (event_sum χ hs.le).mul_left _
  refine (flow_hasSum (average y) (C:=((good q).card:ℝ)/Nat.card Gˣ) (by positivity) (avg_bound y) hs.le).unique ?_
  refine ((hasSum_sum ha).div_const (Nat.card Gˣ:ℂ)).congr_fun ?_
  intro e
  rw [average,Finset.sum_mul,Finset.sum_div,Finset.sum_div,Finset.sum_div]
  exact Finset.sum_congr rfl fun χ _ => by rw [map_mul,event];ring

lemma avg_abscissa (y : Q q) :
    LSeries.abscissaOfAbsConv (coeff mass (average y)) ≤ ((2:ℝ):EReal) := by
  have h := flow_hasSum (average y) (C:=((good q).card:ℝ)/Nat.card Gˣ) (by positivity) (avg_bound y) (s:=2) (by norm_num)
  simpa using (grouped mass (average y) (by norm_num) h).LSeriesSummable.abscissaOfAbsConv_le

lemma avg_near {b y : Q q} (hy : b*y=1) (hb : {z : G | Prime z ∧ proj q z = b}.Finite) :
    LSeries.abscissaOfAbsConv (coeff mass (average y)) ≤ ((3/4:ℝ):EReal) := by
  refine flow_near _ (C:=((good q).card:ℝ)/Nat.card Gˣ) (by positivity) (avg_bound y) ?_
  letI := finite_units
  have ht := (hb.prod (finite_univ (α := Gˣ))).image (fun x => x.1 * x.2.val)
  refine (ht.preimage (Subtype.val_injective (p := Prime)).injOn).subset ?_
  intro p hp
  have hh : ∃ u : Gˣ, y * proj q (power (p,0)) * proj q u.val = 1 := by
    by_contra hn
    exact hp (by rw [average,orthogonal _ hn,zero_mul,zero_div])
  obtain ⟨u,hu⟩ := hh
  refine ⟨(p.val * u.val,u⁻¹),⟨⟨?_,?_⟩,mem_univ _⟩,?_⟩
  · exact (show Associated p.val (p.val*u.val) from ⟨u,rfl⟩).prime_iff.mp p.property
  · simpa [power,← mul_assoc,hy] using congrArg (fun z => b*z) hu
  · simp [mul_assoc]

end
end AffinePrime

/-! ## The entire product and the twisted derivative -/

namespace AffinePrime
noncomputable section
open Complex Set Classical Filter Topology

variable {q : ℕ} [Fintype (Q q)] [Nontrivial (Q q)]

def entire (q : ℕ) [Fintype (Q q)] (s : ℂ) : ℂ := ∏ χ ∈ good q, factor χ s

def twisted (y : Q q) (s : ℂ) : ℂ :=
  ∑ χ ∈ good q, χ y * deriv (factor χ) s * ∏ η ∈ (good q).erase χ, factor η s

lemma entire_diff (hq : 0 < q) : Differentiable ℂ (entire q) :=
  Differentiable.fun_finsetProd fun χ _ => factor_diff hq χ

lemma twisted_diff (hq : 0 < q) (y : Q q) : Differentiable ℂ (twisted y) := by
  intro s
  refine DifferentiableAt.fun_sum fun χ _ => ?_
  apply DifferentiableAt.mul
  · exact (differentiableAt_const _).mul ((factor_diff hq χ).analyticAt s).deriv.differentiableAt
  · exact DifferentiableAt.fun_finsetProd fun η _ => factor_diff hq η s

lemma twisted_one (hq : 0 < q) : twisted (1 : Q q) = deriv (entire q) := by
  funext z
  unfold entire
  rw [deriv_fun_finsetProd (fun χ _ => factor_diff hq χ z)]
  refine Finset.sum_congr rfl fun χ _ => ?_
  simp only [map_one,mul_one,smul_eq_mul,mul_comm]

lemma entire_neg : entire q (-1) = 0 :=
  Finset.prod_eq_zero good_one (factor_neg _)

lemma entire_some (hq : 0 < q) : ∃ c : ℝ, 2 < c ∧ entire q c ≠ 0 := by
  have hn : ∀ᶠ c : ℝ in atTop, ∀ χ ∈ good q, series χ c ≠ 0 := by
    refine (eventually_all_finset _).mpr fun χ hχ => ?_
    have ht := LSeries.tendsto_atTop ((series_abscissa χ).trans_lt (EReal.coe_lt_top _))
    rw [first_term χ hχ] at ht
    exact ht.eventually_ne u_ne
  obtain ⟨c,hc,h⟩ := ((eventually_gt_atTop (2:ℝ)).and hn).exists
  refine ⟨c,hc,Finset.prod_ne_zero_iff.mpr fun χ hχ => ?_⟩
  rw [factor_eq hq χ (by simp;linarith)]
  refine mul_ne_zero ?_ (h χ hχ)
  split_ifs
  · exact sub_ne_zero.mpr (by exact_mod_cast (show c ≠ 1 by linarith))
  · exact one_ne_zero

lemma factor_deriv (hq : 0 < q) (χ : Ch q) {s : ℂ} (hs : 2 < s.re) :
    (s-1) * deriv (factor χ) s =
      ((if χ = 1 then 1 else 0) - (s-1)*flow (event χ) s / (Nat.card Gˣ:ℂ)) * factor χ s := by
  have hn : factor χ =ᶠ[𝓝 s] (fun z => (if χ = 1 then z-1 else 1)*series χ z) := by
    filter_upwards [continuous_re.continuousAt.eventually (Ioi_mem_nhds (show 1 < s.re by linarith))] with z hz
    exact factor_eq hq χ hz
  have ha := (series_abscissa χ).trans_lt (show ((2:ℝ):EReal) < (s.re:EReal) by exact_mod_cast hs)
  have hds : DifferentiableAt ℂ (series χ) s := (LSeries_hasDerivAt ha).differentiableAt
  rw [hn.deriv_eq,hn.eq_of_nhds]
  by_cases h : χ = 1
  · simp only [if_pos h]
    rw [deriv_fun_mul ((hasDerivAt_id' s).sub_const 1).differentiableAt hds,
      ((hasDerivAt_id' s).sub_const 1).deriv,log_derivative χ hs]
    ring
  · simp only [if_neg h,one_mul]
    rw [log_derivative χ hs]
    ring

end
end AffinePrime

/-! ## A Taylor-sign argument using the Leibniz rule -/

namespace AffinePrime
noncomputable section
open Complex Set Filter Topology
open scoped ComplexOrder

lemma alternate {c : ℝ} {b : ℂ → ℂ} {a : ℕ → ℂ} (hb : Differentiable ℂ b)
    (hc : b c = 1) (ha : 0 ≤ a) (hab : LSeries.abscissaOfAbsConv a < c)
    (hd : deriv b =ᶠ[𝓝 (c:ℂ)] -(LSeries a * b)) (n : ℕ) :
    0 ≤ (-1)^n * iteratedDeriv n b (c:ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
  cases n with
  | zero => simp [hc]
  | succ n =>
    have hh : AnalyticAt ℂ (LSeries a) (c:ℂ) := LSeries_analyticOnNhd a _ hab
    rw [iteratedDeriv_succ',hd.iteratedDeriv_eq,iteratedDeriv_neg,
      iteratedDeriv_mul hh.contDiffAt (hb.analyticAt c).contDiffAt,pow_succ]
    rw [mul_neg,mul_neg_one,neg_mul,neg_neg,Finset.mul_sum]
    refine Finset.sum_nonneg fun i hi => ?_
    have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h1 := LSeries.iteratedDeriv_alternating ha hab i
    have h2 := ih (n-i) (by omega)
    have he : (-1:ℂ)^n = (-1:ℂ)^i * (-1:ℂ)^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hle]
    rw [he]
    convert mul_nonneg (Nat.cast_nonneg (n.choose i) : (0:ℂ) ≤ _) (mul_nonneg h1 h2) using 1
    ring

lemma positive_not_zero {c : ℝ} {B : ℂ → ℂ} {a : ℕ → ℂ} (hb : Differentiable ℂ B)
    (hc : B c ≠ 0) (hlt : 2 < c) (ha : 0 ≤ a) (hab : LSeries.abscissaOfAbsConv a < c)
    (hd : ∀ z : ℂ, 2 < z.re → deriv B z = -(LSeries a z * B z)) : B (-1) ≠ 0 := by
  intro hz
  let b : ℂ → ℂ := fun z => B z / B c
  have hb' : Differentiable ℂ b := hb.div_const _
  have hc' : b c = 1 := div_self hc
  have he : deriv b =ᶠ[𝓝 (c:ℂ)] -(LSeries a * b) := by
    filter_upwards [continuous_re.continuousAt.eventually (Ioi_mem_nhds
      (show 2 < (c:ℂ).re from hlt))] with z h
    simp only [b,deriv_div_const,hd z h,Pi.neg_apply,Pi.mul_apply]
    ring
  have hle : (-1:ℂ) ≤ c := by exact_mod_cast (show (-1:ℝ) ≤ c by linarith)
  have hh := hb'.apply_le_of_iteratedDeriv_alternating (fun n _ => alternate hb' hc' ha hab he n) hle
  rw [hc',show b (-1) = 0 by simp [b,hz]] at hh
  exact one_ne_zero (le_antisymm hh zero_le_one)

end
end AffinePrime

/-! ## Removing the hypothetical zero at one -/

namespace AffinePrime
noncomputable section
open Complex Set Filter Topology
open scoped ComplexOrder

lemma impossible {F : ℂ → ℂ} {a : ℕ → ℂ} (hf : Differentiable ℂ F)
    (hc : ∃ c : ℝ, 2 < c ∧ F c ≠ 0) (ha : 0 ≤ a)
    (hab : LSeries.abscissaOfAbsConv a ≤ ((2:ℝ):EReal))
    (hd : ∀ s : ℂ, 2 < s.re → (s-1)*deriv F s = (1-(s-1)*LSeries a s)*F s)
    (hz : F (-1) = 0) : F 1 ≠ 0 := by
  intro h1
  let B := dslope F 1
  have hb : Differentiable ℂ B :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn)
  have he (s : ℂ) : (s-1)*B s = F s := sub_smul_dslope_of_zero h1 s
  have hd' (s : ℂ) (hs : 2 < s.re) : deriv B s = -(LSeries a s * B s) := by
    have hdF : deriv F s = B s + (s-1)*deriv B s := by
      have h := ((hasDerivAt_id' s).sub_const 1).mul (hb s).hasDerivAt
      rw [show (fun z : ℂ => z-1) * B = F from funext he,one_mul] at h
      exact h.deriv
    have h := hd s hs
    rw [hdF,← he s] at h
    have h0 : s-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
    apply mul_left_cancel₀ (mul_ne_zero h0 h0)
    linear_combination h
  obtain ⟨c,hc,hn⟩ := hc
  have hn' : B c ≠ 0 := by
    intro h
    exact hn (by rw [← he c,h,mul_zero])
  have haa := hab.trans_lt (show ((2:ℝ):EReal) < c by exact_mod_cast hc)
  refine positive_not_zero hb hn' hc ha haa hd' ?_
  exact (mul_eq_zero.mp ((he (-1)).trans hz)).resolve_left (by norm_num)

end
end AffinePrime

/-! ## The analytic implication of a finite prime class -/

namespace AffinePrime
noncomputable section
open Complex Set Classical Filter Topology
variable {q : ℕ} [Fintype (Q q)] [Nontrivial (Q q)]

lemma twisted_identity (hq : 0 < q) {y : Q q} (hy : IsUnit y) (s : ℂ) (hs : 2 < s.re) :
    (s-1)*twisted y s = (1-(s-1)*flow (average y) s)*entire q s := by
  have he (χ : Ch q) (hχ : χ ∈ good q) :
      (s-1)*(χ y * deriv (factor χ) s * ∏ η ∈ (good q).erase χ, factor η s) =
        ((if χ = 1 then χ y else 0) - (s-1)*(χ y * flow (event χ) s)/(Nat.card Gˣ:ℂ)) * entire q s := by
    rw [entire,← Finset.mul_prod_erase (good q) (fun η => factor η s) hχ]
    calc
      _ = χ y * ((s-1) * deriv (factor χ) s) * ∏ η ∈ (good q).erase χ, factor η s := by ring
      _ = _ := by rw [factor_deriv hq χ hs];split_ifs <;> ring
  rw [twisted,Finset.mul_sum,Finset.sum_congr rfl he,← Finset.sum_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',if_pos good_one,MulChar.one_apply hy,← Finset.sum_div,← Finset.mul_sum,avg_sum y hs]
  ring

lemma twisted_continuation (hq : 0 < q) {y : Q q} (hy : IsUnit y)
    (ha : LSeries.abscissaOfAbsConv (coeff mass (average y)) ≤ ((3/4:ℝ):EReal)) :
    entire q 1 = 0 := by
  let U := {s : ℂ | 3/4 < s.re}
  have hf : AnalyticOnNhd ℂ (flow (average y)) U := by
    intro z hz
    apply LSeries_analyticOnNhd
    exact ha.trans_lt (by exact_mod_cast (show 3/4 < z.re from hz))
  have hg : AnalyticOnNhd ℂ (fun s => (s-1)*twisted y s) U :=
    fun s _ => ((analyticAt_id.sub analyticAt_const).mul ((twisted_diff hq y).analyticAt s))
  have hh : AnalyticOnNhd ℂ (fun s => (1-(s-1)*flow (average y) s)*entire q s) U := by
    intro s hs
    exact (analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul (hf s hs))).mul
      ((entire_diff hq).analyticAt s)
  have h := hg.eqOn_of_preconnected_of_eventuallyEq hh (convex_halfSpace_re_gt _).isPreconnected
    (show (3:ℂ) ∈ U by norm_num [U])
    (by
      filter_upwards [continuous_re.continuousAt.eventually (Ioi_mem_nhds
        (show 2 < (3:ℂ).re by norm_num))] with z hz
      exact twisted_identity hq hy z hz)
  simpa using (h (show (1:ℂ) ∈ U by norm_num [U])).symm

end
end AffinePrime

/-! ## Gaussian progressions and the lattice theorem -/

namespace AffinePrime

lemma progressions : Progressions := by
  intro q hq b hb hf
  have hq' : 0 < q := by omega
  letI := finite_Q hq'.ne'
  letI := Fintype.ofFinite (Q q)
  letI := nontrivial_Q hq
  let y := (hb.unit⁻¹).val
  have hy : b*y = 1 := hb.unit.val_inv
  have hzero := twisted_continuation hq' (show IsUnit y from (hb.unit⁻¹).isUnit) (avg_near hy hf)
  refine impossible (entire_diff hq') (entire_some hq') (avg_pos (1 : Q q))
    (avg_abscissa _) ?_ entire_neg hzero
  intro s hs
  simpa only [twisted_one hq',flow] using twisted_identity hq' (show IsUnit (1 : Q q) from isUnit_one) s hs

end AffinePrime

theorem OMA.solution : type_of% @OMA.S_mo_467188.main := by
  intro a x w hd
  exact AffinePrime.conclude AffinePrime.progressions a x w hd
