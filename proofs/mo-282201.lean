import OMAStatements.S_mo_282201

/-!
Source: https://mathoverflow.net/questions/282201
Credit: @Cameron-Lyons (Codex)
-/

namespace OMA.S_mo_282201
noncomputable section
open scoped Classical
open Polynomial
variable {R K : Type} [CommRing R] [Field K]

section Frac
variable [IsDomain R] [UniqueFactorizationMonoid R]
variable {F : Type} [Field F] [Algebra R F] [IsFractionRing R F]
open IsFractionRing

/-- The squarefree denominator test, including content primes. -/
lemma strip_den {a : R} (ha : Squarefree a) {x : F}
    (hx : IsIntegral R (algebraMap R F a * x^2)) :
    ∃ y : R, algebraMap R F y = x := by
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  have e : x * algebraMap R F (den R x) = algebraMap R F (num R x) := by
    simpa only [mk'_num_den] using IsLocalization.mk'_spec F (num R x) (den R x)
  have eq : a * (num R x)^2 = (den R x : R) * (den R x : R) * c := by
    apply IsFractionRing.injective R F
    rw [map_mul, map_pow, map_mul, map_mul, hc, ← e]
    ring
  have hd : (den R x : R) ∣ (num R x)^2 :=
    ha.dvd_of_squarefree_of_mul_dvd_mul_right ⟨c,eq⟩
  exact isInteger_of_isUnit_den ((num_den_reduced R x).pow_left hd (dvd_refl _))

lemma no_square {a : R} (ha : Squarefree a) (hu : ¬ IsUnit a) (x : F)
    (e : x^2 = algebraMap R F a) : False := by
  obtain ⟨d, rfl⟩ := strip_den (R := R) (x := x) squarefree_one
    (by rw [map_one, one_mul, e]; exact isIntegral_algebraMap)
  have eq : d*d = a := IsFractionRing.injective R F (by rw [← sq, map_pow, e])
  exact hu (eq ▸ (ha d eq.dvd).mul (ha d eq.dvd))

end Frac

def genHom [IsDomain R] (a : R) :
    Cover a →ₐ[R] Cover (algebraMap R (FractionRing R) a) where
  toFun := generic a
  map_zero' := by ext <;> simp [generic]
  map_one' := by
    exact QuadraticAlgebra.ext (map_one (algebraMap R (FractionRing R)))
      (map_zero (algebraMap R (FractionRing R)))
  map_mul' := by intros; ext <;> simp [generic]
  map_add' := by intros; ext <;> simp [generic]
  commutes' r := by
    change (⟨algebraMap R (FractionRing R) r, algebraMap R _ 0⟩ :
      Cover (algebraMap R (FractionRing R) a)) = ⟨algebraMap R _ r, 0⟩
    rw [map_zero]

lemma gen_inj [IsDomain R] (a : R) : Function.Injective (generic a) := by
  intro b c h
  exact QuadraticAlgebra.ext (IsFractionRing.injective R (FractionRing R)
    (congrArg QuadraticAlgebra.re h)) (IsFractionRing.injective R (FractionRing R)
    (congrArg QuadraticAlgebra.im h))

def pullHom (a u : R) : Cover (u^2*a) →ₐ[R] Cover a where
  toFun := pull a u
  map_zero' := by ext <;> simp [pull]
  map_one' := by exact QuadraticAlgebra.ext rfl (mul_zero u)
  map_mul' := by intros; ext <;> simp [pull] <;> ring
  map_add' := by intros; ext <;> simp [pull, mul_add]
  commutes' r := by ext <;> simp [pull, QuadraticAlgebra.algebraMap_eq, Cover]

lemma pull_inj [IsDomain R] (a : R) {u : R} (hu : u ≠ 0) :
    Function.Injective (pull a u) := by
  intro b c h
  have h₁ := congrArg QuadraticAlgebra.re h
  have h₂ := congrArg QuadraticAlgebra.im h
  exact QuadraticAlgebra.ext h₁ (mul_left_cancel₀ hu h₂)

lemma generic_unit [IsDomain R] [UniqueFactorizationMonoid R]
    {a : R} (ha : Squarefree a) (hn : ¬ IsUnit a)
    (q : Cover (algebraMap R (FractionRing R) a)) (hq : q ≠ 0) : IsUnit q := by
  have h : q.norm ≠ 0 := by
    intro h
    simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero, sub_eq_zero] at h
    by_cases hi : q.im = 0
    · have hr : q.re = 0 := by simpa [hi] using h
      exact hq (QuadraticAlgebra.ext hr hi)
    · apply no_square ha hn (q.re / q.im)
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hi), sq, sq, h, mul_assoc]
  exact QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (isUnit_iff_ne_zero.mpr h)

def reflect (a : R) : Cover a →ₐ[R] Cover a where
  toFun q := ⟨q.re, -q.im⟩
  map_zero' := QuadraticAlgebra.ext rfl neg_zero
  map_one' := QuadraticAlgebra.ext rfl neg_zero
  map_mul' := by intros; ext <;> simp; ring
  map_add' := by intros; ext <;> simp; ring
  commutes' _ := QuadraticAlgebra.ext rfl neg_zero

lemma integral_coords [IsDomain R] [UniqueFactorizationMonoid R]
    {F : Type} [Field F] [Algebra R F] [IsFractionRing R F]
    {a : R} (ha : Squarefree a) (h₂ : IsUnit (2:R))
    {q : Cover (algebraMap R F a)} (hq : IsIntegral R q) :
    (∃ r, algebraMap R F r = q.re) ∧ (∃ s, algebraMap R F s = q.im) := by
  have hi := hq.map (reflect (algebraMap R F a))
  have ht := hq.add hi
  have hn := hq.mul hi
  have t : q + reflect _ q = algebraMap F _ (2 * q.re) := by
    ext <;> simp [reflect, QuadraticAlgebra.algebraMap_eq]; ring
  have n : q * reflect _ q =
      algebraMap F _ (q.re^2 - algebraMap R F a * q.im^2) := by
    ext <;> simp [reflect, QuadraticAlgebra.algebraMap_eq] <;> ring
  rw [t] at ht
  rw [n] at hn
  have hin : Function.Injective (algebraMap F (Cover (algebraMap R F a))) :=
    QuadraticAlgebra.algebraMap_injective
  have ht' := IsIntegral.tower_bot hin ht
  have hn' := IsIntegral.tower_bot hin hn
  obtain ⟨h, hh⟩ := h₂.exists_right_inv
  have ee : (2 : F) * algebraMap R F h = 1 := by
    simpa only [two_mul, map_add, map_one] using congrArg (algebraMap R F) hh
  have hr : IsIntegral R q.re := by
    have eq : q.re = 2 * q.re * algebraMap R F h := by
      rw [mul_right_comm, ee, one_mul]
    rw [eq]
    exact ht'.mul isIntegral_algebraMap
  refine ⟨IsIntegrallyClosed.isIntegral_iff.mp hr, strip_den ha ?_⟩
  simpa only [sub_sub_cancel] using (hr.pow 2).sub hn'

lemma integral_image [IsDomain R] [UniqueFactorizationMonoid R]
    {a : R} (ha : Squarefree a) (h₂ : IsUnit (2:R))
    (q : Cover (algebraMap R (FractionRing R) a)) :
    IsIntegral R q ↔ ∃ b, generic a b = q := by
  constructor
  · intro hq
    obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := integral_coords ha h₂ hq
    exact ⟨⟨r,s⟩, QuadraticAlgebra.ext hr hs⟩
  · rintro ⟨b,rfl⟩
    exact (IsIntegral.of_finite R b).map (genHom a)

lemma common_quotients [IsDomain R] [UniqueFactorizationMonoid R]
    (a : R) {u : R} (hu : u ≠ 0)
    (q : Cover (algebraMap R (FractionRing R) a)) :
    ∃ r s, s ≠ 0 ∧ q * generic a (pull a u s) = generic a (pull a u r) := by
  have den (x : FractionRing R) : ∃ n d : R, d ≠ 0 ∧
      algebraMap R (FractionRing R) n = x * algebraMap R (FractionRing R) d := by
    obtain ⟨n,d,hd,hnd⟩ := IsFractionRing.div_surjective R x
    exact ⟨n,d,mem_nonZeroDivisors_iff_ne_zero.mp hd,
      (div_eq_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd)).mp hnd⟩
  obtain ⟨n,d,hd,e⟩ := den q.re
  obtain ⟨m,c,hc,f⟩ := den q.im
  refine ⟨⟨n*c*u,m*d⟩,⟨d*c*u,0⟩,?_,?_⟩
  · exact fun h => mul_ne_zero (mul_ne_zero hd hc) hu (congrArg QuadraticAlgebra.re h)
  · ext <;> simp [generic,pull,e,f] <;> ring

lemma in_image (a u : R) (b : Cover a) : b ∈ Set.range (pull a u) ↔ u ∣ b.im := by
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨r.im,rfl⟩
  · rintro ⟨s,e⟩
    exact ⟨⟨b.re,s⟩,QuadraticAlgebra.ext rfl e.symm⟩

lemma full_conductor (a u : R) (b : Cover a) :
    (∀ c, b * c ∈ Set.range (pull a u)) ↔ algebraMap R (Cover a) u ∣ b := by
  rw [QuadraticAlgebra.algebraMap_dvd_iff]
  simp only [in_image]
  constructor
  · intro h
    exact ⟨by simpa using h ⟨0,1⟩, by simpa using h ⟨1,0⟩⟩
  · rintro ⟨hr,hi⟩ c
    simpa using dvd_add (dvd_mul_of_dvd_left hr c.im) (dvd_mul_of_dvd_left hi c.re)

lemma chart_normalization [IsDomain R] [UniqueFactorizationMonoid R]
    (h₂ : IsUnit (2:R)) {a u : R} (ha : Squarefree a) (hn : ¬ IsUnit a) (hu : u ≠ 0) :
    NormalizationChart a u := by
  let S := Cover (algebraMap R (FractionRing R) a)
  have : NoZeroDivisors S := by
    constructor
    intro b c h
    by_cases hb : b = 0
    · exact Or.inl hb
    · exact Or.inr ((generic_unit ha hn b hb).mul_right_inj.mp (h.trans (mul_zero b).symm))
  have : IsDomain S := NoZeroDivisors.to_isDomain S
  have : IsDomain (Cover a) := Function.Injective.isDomain (genHom a) (gen_inj a)
  have : IsDomain (Cover (u^2 * a)) :=
    Function.Injective.isDomain (pullHom a u) (pull_inj a hu)
  exact ⟨inferInstance, inferInstance, pull_inj a hu, map_add (pullHom a u),
    map_mul (pullHom a u), map_one (pullHom a u), gen_inj a, generic_unit ha hn,
    common_quotients a hu, integral_image ha h₂, full_conductor a u⟩

lemma quadratic_dual (a : R) : PerfectDual a := by
  intro L
  let B : Cover a := ⟨1,0⟩
  let W : Cover a := ⟨0,1⟩
  refine ⟨⟨L W,L B⟩,?_,?_⟩
  · intro c
    have eq : c.re • B + c.im • W = c := by ext <;> simp [B,W]
    calc
      L c = L (c.re • B + c.im • W) := congrArg L eq.symm
      _ = _ := by rw [map_add,map_smul,map_smul]; simp; ring
  · intro b hb
    ext
    · simpa [W] using (hb W).symm
    · simpa [B] using (hb B).symm

lemma derivative_multiple {f d : R[X]} (h : d*d ∣ f) : d ∣ derivative f := by
  obtain ⟨c,rfl⟩ := h
  refine ⟨derivative d*c + derivative d*c + d*derivative c,?_⟩
  rw [derivative_mul, derivative_mul]
  ring

lemma cubic_sqfree {p : R} (u : IsUnit (3:R)) :
    Squarefree (1 + C p * X^3 : R[X]) := by
  intro d hd
  have hf := dvd_trans (dvd_mul_right d d) hd
  have hg := derivative_multiple hd
  have t : d ∣ 3 := by
    convert dvd_sub (dvd_mul_of_dvd_right hf (3 : R[X])) (dvd_mul_of_dvd_right hg X) using 1
    simp [derivative_pow,map_ofNat]
    ring
  exact isUnit_of_dvd_unit t (by simpa [map_ofNat] using u.map C)

lemma x_factor [IsDomain R] [UniqueFactorizationMonoid R] (p : R) (u : IsUnit (3:R)) :
    Squarefree (X * (1 + C p * X^3) : R[X]) := by
  refine squarefree_mul_iff.mpr ⟨prime_X.irreducible.isRelPrime_iff_not_dvd.mpr ?_,
    prime_X.squarefree, cubic_sqfree u⟩
  rw [X_dvd_iff]
  simp

lemma other_sqfree [IsDomain R] [UniqueFactorizationMonoid R] {p : R} (hp : p ≠ 0) (u : IsUnit (3:R)) :
    Squarefree (X^3 + C p : R[X]) := by
  have h : IsRelPrime X (X^3 + C p) := by
    apply prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
    rw [X_dvd_iff]
    simp [hp]
  intro d hd
  have hf := dvd_trans (dvd_mul_right d d) hd
  have hg : d ∣ 3 * X^2 := by simpa [derivative_pow,map_ofNat] using derivative_multiple hd
  have hu : IsUnit (3 : R[X]) := by simpa [map_ofNat] using u.map C
  exact h.pow_left ((hu.dvd_mul_left).mp hg) hf

lemma charts [CharZero K] : NormalizationChart (nearS K) X ∧
    NormalizationChart (awayS K) 1 := by
  have hu : IsUnit (3 : K[X]) := by
    simpa [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (3 : K) ≠ 0)).map C
  have h₂ : IsUnit (2 : Polynomial (K[X])) := by
    simpa [map_ofNat] using
      ((isUnit_iff_ne_zero.mpr (by norm_num : (2 : K) ≠ 0)).map C).map C
  have hp : polynomial12 K ≠ 0 := by
    intro h
    have e := congrArg (fun f : K[X] => f.coeff 0) h
    simp [polynomial12] at e
  refine ⟨chart_normalization h₂ (x_factor _ hu) ?_ X_ne_zero,
    chart_normalization h₂ (other_sqfree hp hu) ?_ one_ne_zero⟩
  · exact fun h => prime_X.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right X _) h)
  · intro h
    obtain ⟨c,_,e⟩ := Polynomial.isUnit_iff.mp h
    have eq := congrArg (fun f : Polynomial (K[X]) => f.coeff 3) e
    simp [awayS] at eq

lemma smooth_model [CharZero K] : jacobianTest K := by
  constructor
  · intro v w t hw
    by_contra! e
    obtain ⟨e₁,e₂,e₃⟩ := e
    have w0 : w = 0 := (mul_eq_zero.mp e₁).resolve_left (by norm_num)
    have v0 : v = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp e₂).resolve_left (by norm_num))
    have t0 : t = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp e₃).resolve_left (by norm_num))
    simp [w0,v0,t0] at hw
  · rintro _ _ rfl
    simp

lemma forward {p : Coord K} (hp : valid 0 p) : valid 1 (nu p) := by
  refine ⟨hp.1,hp.2.1,?_⟩
  have h : p.w^2 = branch p := by simpa using hp.2.2
  change (p.u * p.w)^2 = p.u^2 * branch p
  rw [mul_pow,h]

lemma vanishes {p : Coord K} {e : ℕ} (hp : valid e p) (hu : p.u = 0) : p.w = 0 := by
  apply eq_zero_of_pow_eq_zero (n := 2)
  rw [hp.2.2]
  simp [branch,hu]

lemma tangent {p : Coord K} (hp : valid 0 p) : ramified p ↔ p.u = 0 := by
  constructor
  · rintro ⟨d,hd,_,he⟩
    have h := congrArg QuadraticAlgebra.im he
    simp at h
    exact h.resolve_right hd
  · intro hu
    refine ⟨1,one_ne_zero,?_,?_⟩
    · ext <;> simp [sq,vanishes hp hu,branch,hu]
    · ext <;> simp [nu,hu]

lemma bijection (q : Coord K) (hq : valid 1 q) :
    ∃! p, valid 0 p ∧ nu p = q := by
  rcases q with ⟨x,y,u,v,w⟩
  have h : w^2 = u^2 * (u * (v^3 + (x^12+y^12)*u^3)) := hq.2.2
  by_cases hu : u = 0
  · have hw : w = 0 := vanishes hq hu
    subst u w
    refine ⟨⟨x,y,0,v,0⟩,⟨⟨hq.1,hq.2.1,by simp [branch]⟩,by simp [nu]⟩,?_⟩
    rintro ⟨x',y',u',v',w'⟩ ⟨hp,he⟩
    simp [nu] at he
    rcases he with ⟨rfl,rfl,hz,rfl,_⟩
    have e : w' = 0 := vanishes hp hz
    simp [e,hz]
  · refine ⟨⟨x,y,u,v,w/u⟩,⟨⟨hq.1,hq.2.1,?_⟩,by simp [nu];field_simp⟩,?_⟩
    · simp [branch,div_pow,h,mul_div_cancel_left₀ _ (pow_ne_zero 2 hu)]
    · rintro ⟨x',y',u',v',w'⟩ ⟨_,he⟩
      simp [nu] at he
      rcases he with ⟨rfl,rfl,rfl,rfl,rfl⟩
      simp [hu]

lemma test_even {a b e : ℕ} {p : Coord K} (hp : valid e p) (hf : fixed e a b p)
    {r s : ℕ} (ha : r+s = a) (hb : 4*s ≤ b) :
    p.u^r * p.v^s = 0 := by
  have test (i j : ℕ) (h : i+j+4*s = b) :
      p.x^i * p.y^j * p.u^r * p.v^s = 0 := by
    have hm : (fun c : Coord K => c.x^i * c.y^j * c.u^r * c.v^s * c.w^0)
        ∈ monomials e a b K := ⟨i,j,r,s,0, Nat.zero_le _,by simp [ha],by simp [h],rfl⟩
    simpa using hf _ (Submodule.subset_span hm)
  rcases hp.1 with hx|hy
  · have h := test (b-4*s) 0 (by omega)
    simpa [mul_assoc,hx] using h
  · have h := test 0 (b-4*s) (by omega)
    simpa [mul_assoc,hy] using h

/-- The same formula holds on both models, for every degree in the
nonnegative quadrant. Only even monomials are needed to show generation,
but the obstruction has to apply to odd sections as well. -/
lemma all_fixed {e : ℕ} {p : Coord K} (hp : valid e p) (a b : ℕ) :
    fixed e a b p ↔ p.u = 0 ∧ b < 4*a := by
  constructor
  · intro hf
    have t := test_even hp hf (r := a) (s := 0) (by simp) (by simp)
    have hu : p.u = 0 := by
      apply eq_zero_of_pow_eq_zero (n := a)
      simpa using t
    refine ⟨hu,lt_of_not_ge ?_⟩
    intro hb
    have w := test_even hp hf (r := 0) (s := a) (by simp) hb
    exact (pow_ne_zero a (hp.2.1.resolve_left (not_not.mpr hu))) (by simpa using w)
  · rintro ⟨hu,hb⟩ f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i,j,r,s,t,ht,h₁,h₂,rfl⟩ := hg
      by_cases hw : t = 0
      · subst t
        have hr : r ≠ 0 := by simp at h₁ h₂; omega
        simp [hu,zero_pow hr]
      · simp [vanishes hp hu,zero_pow hw]
    | zero => rfl
    | add f g _ _ hf hg => simp [hf,hg]
    | smul c f _ hf => simp [hf]

lemma systems {p : Coord K} (hp : valid 0 p) (h k : ℕ) (hk : 4*h < k)
    (m l : ℕ) (_hm : 0 < m) (_hl : 0 < l) :
    (stable 1 h k m l (nu p) ↔ p.u = 0 ∧ l*k < 4*(m+l*h)) ∧
    ¬ stable 0 h k m l p := by
  constructor
  · constructor
    · intro st
      simpa [nu] using (all_fixed (forward hp) _ _).mp (st 1 one_pos)
    · rintro ⟨hu,hlt⟩ n hn
      refine (all_fixed (forward hp) _ _).mpr ⟨hu,?_⟩
      simpa only [mul_one,mul_left_comm n 4] using Nat.mul_lt_mul_of_pos_left hlt hn
  · intro st
    have hb := ((all_fixed hp _ _).mp (st 1 one_pos)).2
    simp only [one_mul,mul_zero,zero_add] at hb
    apply (Nat.not_lt_of_ge (Nat.mul_le_mul_left l (Nat.le_of_lt hk)))
    rwa [mul_left_comm l 4]

lemma limits {p : Coord K} (hp : valid 0 p) (h k : ℕ) (hk : 4*h < k) :
    (diminished 1 h k (nu p) ↔ p.u = 0) ∧ ¬ diminished 0 h k p := by
  constructor
  · constructor
    · rintro ⟨m,l,hm,hl,st⟩
      exact ((systems hp h k hk m l hm hl).1.mp st).1
    · intro hu
      refine ⟨k+1,1,Nat.succ_pos _,one_pos,
        (systems hp h k hk _ _ (Nat.succ_pos k) one_pos).1.mpr ⟨hu,?_⟩⟩
      simp only [one_mul]
      omega
  · rintro ⟨m,l,hm,hl,st⟩
    exact (systems hp h k hk m l hm hl).2 st

lemma all_terms (e a b : ℕ) :
    evaluateTerm '' (⋂ i : Bool, ⋂ j : Bool, allowedOn e a b i j) =
    monomials e a b K := by
  ext f
  constructor
  · rintro ⟨⟨i,j,r,s,t⟩,hd,rfl⟩
    simp only [Set.mem_iInter] at hd
    have h₁ := hd true true
    have h₂ := hd false false
    simp only [allowedOn,Set.mem_ofPred_eq,if_true,Bool.false_eq_true,if_false] at h₁ h₂
    exact ⟨i.toNat,j.toNat,r.toNat,s.toNat,t,h₁.1,by omega,by omega,rfl⟩
  · rintro ⟨i,j,r,s,t,ht,h₁,h₂,rfl⟩
    refine ⟨⟨i,j,r,s,t⟩,?_,?_⟩
    · simp only [Set.mem_iInter]
      intro z q
      cases z <;> cases q <;>
        simp only [allowedOn,Set.mem_ofPred_eq,if_true,Bool.false_eq_true,if_false] <;>
        exact ⟨ht,by omega,by omega,by omega,by omega⟩
    · funext p
      simp [evaluateTerm]

lemma complete_system (e a b : ℕ) :
    gluedValues e a b K = Submodule.span K (monomials e a b K) := by
  unfold gluedValues
  simp only [← Finsupp.supported_iInter]
  rw [Finsupp.supported_eq_span_single, Submodule.map_span,Set.image_image]
  simpa only [Finsupp.linearCombination_single, one_smul] using
    congrArg (Submodule.span K) (all_terms (K := K) e a b)

lemma canonical_frames : canonicalTransitions K := by
  refine ⟨?_,?_,?_⟩
  · intro d hd
    apply QuadraticAlgebra.ext
    · change (d * invertJet d).re = 1
      simp [invertJet,hd]
    · change (d * invertJet d).im = 0
      simp [invertJet]
      field_simp
      ring
  · intro t v ht
    have h4 (z : Cover (0:K)) : z^4 = z*z*z*z := by ring
    simp [jac,transition,invertJet,h4]
    field_simp
  · intro e t v hv
    simp [jac,transition,invertJet,pow_add]
    field_simp

theorem cusp_example :
    ∀ (K : Type) [Field K] [CharZero K],
    jacobianTest K ∧ canonicalTransitions K ∧
    (∀ e a b, gluedValues e a b K = Submodule.span K (monomials e a b K)) ∧
    NormalizationChart (nearS K) X ∧ NormalizationChart (awayS K) 1 ∧
    (∀ a : Polynomial (K[X]), PerfectDual a) ∧
    (∀ q : Coord K, valid 1 q → ∃! p : Coord K, valid 0 p ∧ nu p = q) ∧
    (∃ p : Coord K, valid 0 p ∧ ramified p) ∧
    (∃ q : Coord K, valid 1 q ∧ ¬ fixed 1 1 0 q) ∧
    ∀ p : Coord K, valid 0 p →
      valid 1 (nu p) ∧ (ramified p ↔ p.u = 0) ∧
      (∀ a b : ℕ,
        (fixed 1 a b (nu p) ↔ p.u = 0 ∧ b < 4*a) ∧
        (fixed 0 a b p ↔ p.u = 0 ∧ b < 4*a)) ∧
      ∀ h k : ℕ, 0 < h → 4*h < k →
        (∀ m l : ℕ, 0 < m → 0 < l →
          (stable 1 h k m l (nu p) ↔ p.u = 0 ∧ l*k < 4*(m+l*h)) ∧
          ¬ stable 0 h k m l p) ∧
        (diminished 1 h k (nu p) ↔ p.u = 0) ∧
        ¬ diminished 0 h k p := by
  intro K _ _
  refine ⟨smooth_model,canonical_frames,complete_system,charts.1,charts.2,
    quadratic_dual,bijection,?_,?_,?_⟩
  · let p : Coord K := ⟨1,0,0,1,0⟩
    have hp : valid 0 p := by simp [valid,branch,p]
    exact ⟨p,hp,(tangent hp).mpr rfl⟩
  · let q : Coord K := ⟨1,0,1,0,1⟩
    have hq : valid 1 q := by simp [valid,branch,q]
    exact ⟨q,hq,fun f => one_ne_zero ((all_fixed hq _ _).mp f).1⟩
  · intro p hp
    refine ⟨forward hp,tangent hp,fun a b => ⟨all_fixed (forward hp) a b,
      all_fixed hp a b⟩,?_⟩
    intro h k _ hk
    exact ⟨systems hp h k hk,(limits hp h k hk).1,(limits hp h k hk).2⟩

end
end OMA.S_mo_282201

open OMA.S_mo_282201

theorem OMA.solution : type_of% @OMA.S_mo_282201.main := by
  exact cusp_example
