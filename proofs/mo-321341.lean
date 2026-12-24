import OMAStatements.S_mo_321341

/-!
# Disproof of MathOverflow 321341

We construct an explicit normal affine 3-fold `X = Spec R` over `ℂ` with an isolated rational
singularity at the origin `𝔪 = (x, y, z, w)` (codimension `3`) whose blow-up `Bl_{𝔪} X` is
non-normal:
`R = ℂ[x, y, z, w] / (w^2 - x^4 - y^4 - z^4)`.

1. `R` is an integrally closed finite-type `ℂ`-algebra domain, and `𝔪 = (x, y, z, w)` is a prime
   ideal of height `≥ 3`.
2. In the standard blow-up chart `B = R[𝔪 / x] ⊆ Frac(R)`, the element `α = w / x^2` satisfies
   `α^2 = 1 + (y / x)^4 + (z / x)^4 ∈ B`, so `α` is integral over `B`, yet `α ∉ B` (every element
   of `B` has `w`-coefficient divisible by `1 / x` inside `ℂ[x, y/x, z/x]`, whereas `x * α` would
   give `1 / x ∈ ℂ[x, y/x, z/x]`, impossible). Thus `Bl_{𝔪} X` is not normal.
3. The weighted blow-up `π : Y = Proj 𝒜 ⟶ Spec R` with weights `(1, 1, 1, 2)` is a proper
   birational morphism from a smooth `ℂ`-scheme `Y` (covered by three affine charts isomorphic to
   `ℂ[t, u, v, w'] / (w'^2 - 1 - u^4 - v^4)`), with `π.app ⊤ : Γ(Spec R, ⊤) ⟶ Γ(Y, ⊤)` bijective
   and ordered Čech cohomology `Ȟ^{q+1}(U, 𝒪_Y) = 0` for all `q ≥ 0` (explicitly via Laurent
   monomial filters on the three-chart cover `U`). Hence `Spec R` has rational singularities.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped Classical

noncomputable section

namespace OMA.P_mo_321341

/-! ### Generic quadratic extension `A ⊕ A · w` with `w^2 = d` -/

structure QuadExt (A : Type*) (d : A) where
  a : A
  b : A

namespace QuadExt

variable {A B : Type*} {d : A} {d' : B}

lemma ext {u v : QuadExt A d} (ha : u.a = v.a) (hb : u.b = v.b) : u = v := by
  cases u; cases v; simp only [mk.injEq]; exact ⟨ha, hb⟩

section Ring

variable [CommRing A]

instance : Zero (QuadExt A d) := ⟨⟨0, 0⟩⟩
instance : One (QuadExt A d) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExt A d) := ⟨fun u v => ⟨u.a + v.a, u.b + v.b⟩⟩
instance : Neg (QuadExt A d) := ⟨fun u => ⟨-u.a, -u.b⟩⟩
instance : Sub (QuadExt A d) := ⟨fun u v => ⟨u.a - v.a, u.b - v.b⟩⟩
instance : Mul (QuadExt A d) :=
  ⟨fun u v => ⟨u.a * v.a + u.b * v.b * d, u.a * v.b + u.b * v.a⟩⟩
instance : NatCast (QuadExt A d) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (QuadExt A d) := ⟨fun n => ⟨n, 0⟩⟩

private lemma add_a_aux (u v : QuadExt A d) : (u + v).a = u.a + v.a := rfl
private lemma add_b_aux (u v : QuadExt A d) : (u + v).b = u.b + v.b := rfl
private lemma mul_a_aux (u v : QuadExt A d) : (u * v).a = u.a * v.a + u.b * v.b * d := rfl
private lemma mul_b_aux (u v : QuadExt A d) : (u * v).b = u.a * v.b + u.b * v.a := rfl
private lemma zero_a_aux : (0 : QuadExt A d).a = 0 := rfl
private lemma zero_b_aux : (0 : QuadExt A d).b = 0 := rfl
private lemma one_a_aux : (1 : QuadExt A d).a = 1 := rfl
private lemma one_b_aux : (1 : QuadExt A d).b = 0 := rfl

instance : CommRing (QuadExt A d) where
  add_assoc u v w := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add u := ext (zero_add _) (zero_add _)
  add_zero u := ext (add_zero _) (add_zero _)
  add_comm u v := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel u := ext (neg_add_cancel _) (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg u v := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc u v w := ext (by simp only [mul_a_aux, mul_b_aux]; ring)
    (by simp only [mul_a_aux, mul_b_aux]; ring)
  one_mul u := ext (by simp only [mul_a_aux, one_a_aux, one_b_aux]; ring)
    (by simp only [mul_b_aux, one_a_aux, one_b_aux]; ring)
  mul_one u := ext (by simp only [mul_a_aux, one_a_aux, one_b_aux]; ring)
    (by simp only [mul_b_aux, one_a_aux, one_b_aux]; ring)
  zero_mul u := ext (by simp only [mul_a_aux, zero_a_aux, zero_b_aux]; ring)
    (by simp only [mul_b_aux, zero_a_aux, zero_b_aux]; ring)
  mul_zero u := ext (by simp only [mul_a_aux, zero_a_aux, zero_b_aux]; ring)
    (by simp only [mul_b_aux, zero_a_aux, zero_b_aux]; ring)
  left_distrib u v w := ext (by simp only [mul_a_aux, add_a_aux, add_b_aux]; ring)
    (by simp only [mul_b_aux, add_a_aux, add_b_aux]; ring)
  right_distrib u v w := ext (by simp only [mul_a_aux, add_a_aux, add_b_aux]; ring)
    (by simp only [mul_b_aux, add_a_aux, add_b_aux]; ring)
  mul_comm u v := ext (by simp only [mul_a_aux]; ring)
    (by simp only [mul_b_aux]; ring)
  natCast_zero := ext Nat.cast_zero rfl
  natCast_succ n := ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := ext (Int.cast_natCast n) rfl
  intCast_negSucc n := ext (Int.cast_negSucc n) neg_zero.symm

lemma sum_a {ι : Type*} (s : Finset ι) (f : ι → QuadExt A d) :
    (∑ i ∈ s, f i).a = ∑ i ∈ s, (f i).a := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_a_aux, ih]

lemma sum_b {ι : Type*} (s : Finset ι) (f : ι → QuadExt A d) :
    (∑ i ∈ s, f i).b = ∑ i ∈ s, (f i).b := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_b_aux, ih]

@[simp] lemma zero_a : (0 : QuadExt A d).a = 0 := rfl
@[simp] lemma zero_b : (0 : QuadExt A d).b = 0 := rfl
@[simp] lemma one_a : (1 : QuadExt A d).a = 1 := rfl
@[simp] lemma one_b : (1 : QuadExt A d).b = 0 := rfl
@[simp] lemma add_a (u v : QuadExt A d) : (u + v).a = u.a + v.a := rfl
@[simp] lemma add_b (u v : QuadExt A d) : (u + v).b = u.b + v.b := rfl
@[simp] lemma neg_a (u : QuadExt A d) : (-u).a = -u.a := rfl
@[simp] lemma neg_b (u : QuadExt A d) : (-u).b = -u.b := rfl
@[simp] lemma sub_a (u v : QuadExt A d) : (u - v).a = u.a - v.a := rfl
@[simp] lemma sub_b (u v : QuadExt A d) : (u - v).b = u.b - v.b := rfl
@[simp] lemma mul_a (u v : QuadExt A d) : (u * v).a = u.a * v.a + u.b * v.b * d := rfl
@[simp] lemma mul_b (u v : QuadExt A d) : (u * v).b = u.a * v.b + u.b * v.a := rfl
@[simp] lemma natCast_a (n : ℕ) : (n : QuadExt A d).a = n := rfl
@[simp] lemma natCast_b (n : ℕ) : (n : QuadExt A d).b = 0 := rfl
@[simp] lemma intCast_a (n : ℤ) : (n : QuadExt A d).a = n := rfl
@[simp] lemma intCast_b (n : ℤ) : (n : QuadExt A d).b = 0 := rfl

def ofA (d : A) : A →+* QuadExt A d where
  toFun s := ⟨s, 0⟩
  map_one' := rfl
  map_mul' _ _ := ext (by simp) (by simp)
  map_zero' := rfl
  map_add' _ _ := ext rfl (by simp)

@[simp] lemma ofA_a (s : A) : (ofA d s).a = s := rfl
@[simp] lemma ofA_b (s : A) : (ofA d s).b = 0 := rfl

lemma ofA_pow (s : A) (n : ℕ) : (⟨s, 0⟩ : QuadExt A d) ^ n = ⟨s ^ n, 0⟩ := by
  simpa [ofA] using (map_pow (ofA d) s n).symm

instance : Algebra A (QuadExt A d) := (ofA d).toAlgebra

@[simp] lemma algebraMap_self_a (s : A) : (algebraMap A (QuadExt A d) s).a = s := rfl
@[simp] lemma algebraMap_self_b (s : A) : (algebraMap A (QuadExt A d) s).b = 0 := rfl

def map [CommRing B] (f : A →+* B) (hf : f d = d') : QuadExt A d →+* QuadExt B d' where
  toFun u := ⟨f u.a, f u.b⟩
  map_one' := ext (map_one f) (map_zero f)
  map_mul' u v := ext (by simp [hf]) (by simp)
  map_zero' := ext (map_zero f) (map_zero f)
  map_add' u v := ext (map_add f u.a v.a) (map_add f u.b v.b)

@[simp] lemma map_a [CommRing B] (f : A →+* B) (hf : f d = d') (u : QuadExt A d) :
    (map f hf u).a = f u.a := rfl
@[simp] lemma map_b [CommRing B] (f : A →+* B) (hf : f d = d') (u : QuadExt A d) :
    (map f hf u).b = f u.b := rfl

lemma map_injective [CommRing B] (f : A →+* B) (hf : f d = d') (hinj : Function.Injective f) :
    Function.Injective (map f hf) := fun _ _ h =>
  ext (hinj (congr_arg QuadExt.a h)) (hinj (congr_arg QuadExt.b h))

def conj (d : A) : QuadExt A d →ₐ[A] QuadExt A d where
  toFun u := ⟨u.a, -u.b⟩
  map_one' := ext rfl neg_zero
  map_mul' _ _ := ext (by simp) (by simp; ring)
  map_zero' := ext rfl neg_zero
  map_add' _ _ := ext rfl (neg_add _ _)
  commutes' _ := ext rfl neg_zero

@[simp] lemma conj_a (u : QuadExt A d) : (conj d u).a = u.a := rfl
@[simp] lemma conj_b (u : QuadExt A d) : (conj d u).b = -u.b := rfl

lemma isDomain_of_not_isSquare [IsDomain A]
    (h : ∀ a b : A, a ^ 2 = b ^ 2 * d → a = 0 ∧ b = 0) :
    IsDomain (QuadExt A d) := by
  have : Nontrivial (QuadExt A d) :=
    ⟨⟨0, 1, fun heq => zero_ne_one (congr_arg QuadExt.a heq)⟩⟩
  have : NoZeroDivisors (QuadExt A d) := ⟨by
    intro u v huv
    by_cases hu : u = 0
    · exact Or.inl hu
    · right
      have hnorm : conj d u * u = ⟨u.a ^ 2 - u.b ^ 2 * d, 0⟩ := by
        apply ext <;> simp <;> ring
      have hne : u.a ^ 2 - u.b ^ 2 * d ≠ 0 := fun h0 =>
        hu (ext (h u.a u.b (sub_eq_zero.mp h0)).1 (h u.a u.b (sub_eq_zero.mp h0)).2)
      have hprod : (conj d u * u) * v = 0 := by rw [mul_assoc, huv, mul_zero]
      rw [hnorm] at hprod
      have ha : (u.a ^ 2 - u.b ^ 2 * d) * v.a = 0 := by simpa using congr_arg QuadExt.a hprod
      have hb : (u.a ^ 2 - u.b ^ 2 * d) * v.b = 0 := by simpa using congr_arg QuadExt.b hprod
      exact ext ((mul_eq_zero.mp ha).resolve_left hne) ((mul_eq_zero.mp hb).resolve_left hne)⟩
  exact NoZeroDivisors.to_isDomain (QuadExt A d)

end Ring

end QuadExt

/-! ### UFD squarefree helper lemmas -/

lemma dvd_of_sq_dvd_sq_mul_squarefree {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {d : A} (hd : Squarefree d) (hd0 : d ≠ 0) :
    ∀ s r : A, s ^ 2 ∣ r ^ 2 * d → s ∣ r := by
  intro s
  induction s using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro r hr
    rw [zero_pow (by norm_num), zero_dvd_iff, mul_eq_zero, sq_eq_zero_iff] at hr
    simp [hr.resolve_right hd0]
  | h₂ u hu =>
    intro r _
    exact hu.dvd
  | h₃ s' p _ hp ih =>
    intro r hr
    have hpr : p ∣ r := by
      by_contra hnpr
      have hp2 : p ^ 2 ∣ r ^ 2 * d := dvd_trans ⟨s' ^ 2, by ring⟩ hr
      have hpd : p ∣ d := (hp.dvd_mul.mp (dvd_trans ⟨p, by ring⟩ hp2)).resolve_left
        (fun h => hnpr (hp.dvd_of_dvd_pow h))
      rcases hpd with ⟨d', rfl⟩
      rcases hp2 with ⟨c, hc⟩
      have h1 : p * c = r ^ 2 * d' := mul_left_cancel₀ hp.ne_zero (by linear_combination -hc)
      have hpd' : p ∣ d' := (hp.dvd_mul.mp ⟨c, h1.symm⟩).resolve_left
        (fun h => hnpr (hp.dvd_of_dvd_pow h))
      rcases hpd' with ⟨e, rfl⟩
      exact hp.not_isUnit (hd p ⟨e, by ring⟩)
    rcases hpr with ⟨r', rfl⟩
    rcases hr with ⟨c, hc⟩
    have h1 : s' ^ 2 ∣ r' ^ 2 * d := ⟨c, mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
      (by linear_combination hc)⟩
    exact mul_dvd_mul_left p (ih r' h1)

lemma not_isSquare_of_squarefree {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {d : A} (hd : Squarefree d) (_hd0 : d ≠ 0) (hdu : ¬ IsUnit d) :
    ∀ a b : A, a ^ 2 = b ^ 2 * d → a = 0 ∧ b = 0 := by
  intro a b hab
  by_cases hb0 : b = 0
  · subst hb0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      sq_eq_zero_iff] at hab
    exact ⟨hab, rfl⟩
  · exfalso
    have hba : b ∣ a :=
      dvd_of_sq_dvd_sq_mul_squarefree squarefree_one one_ne_zero b a ⟨d, by rw [mul_one, hab]⟩
    rcases hba with ⟨c, rfl⟩
    have hc2 : c ^ 2 = d := mul_left_cancel₀ (pow_ne_zero 2 hb0) (by linear_combination hab)
    have hcu : IsUnit c := hd c ⟨1, by rw [← hc2]; ring⟩
    exact hdu (hc2 ▸ hcu.pow 2)

lemma squarefree_sum_fourth {k : ℕ} (hk : 2 ≤ k) :
    Squarefree (∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ 4) := by
  set F : MvPolynomial (Fin k) ℂ := ∑ i : Fin k, MvPolynomial.X i ^ 4
  intro q hq
  rcases hq with ⟨h, hF⟩
  have h4 : IsUnit (4 : MvPolynomial (Fin k) ℂ) := by
    have h4eq : (4 : MvPolynomial (Fin k) ℂ) = MvPolynomial.C (4 : ℂ) :=
      (map_ofNat MvPolynomial.C 4).symm
    rw [h4eq]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℂ) ≠ 0)).map MvPolynomial.C
  have hderiv : ∀ i : Fin k, q ∣ (4 : MvPolynomial (Fin k) ℂ) * MvPolynomial.X i ^ 3 := by
    intro i
    have hd := congr_arg (MvPolynomial.pderiv i) hF
    have hLHS : MvPolynomial.pderiv i F = 4 * MvPolynomial.X i ^ 3 := by
      simp only [F, map_sum, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hLHS, Derivation.leibniz, Derivation.leibniz] at hd
    refine ⟨q * MvPolynomial.pderiv i h + h * MvPolynomial.pderiv i q +
      MvPolynomial.pderiv i q * h, ?_⟩
    rw [hd]; ring
  have hq0 : q ∣ MvPolynomial.X (⟨0, by omega⟩ : Fin k) ^ 3 :=
    h4.dvd_mul_left.mp (hderiv ⟨0, by omega⟩)
  have hq1 : q ∣ MvPolynomial.X (⟨1, by omega⟩ : Fin k) ^ 3 :=
    h4.dvd_mul_left.mp (hderiv ⟨1, by omega⟩)
  by_contra hnu
  have hq_ne : q ≠ 0 := by
    rintro rfl
    have h0 := congr_arg (MvPolynomial.eval (fun _ => (1 : ℂ))) hF
    simp [F] at h0
    omega
  obtain ⟨p, hp_irr, hpq⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq_ne
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hp0 : p ∣ MvPolynomial.X (⟨0, by omega⟩ : Fin k) :=
    hp_prime.dvd_of_dvd_pow (hpq.trans hq0)
  have hp1 : p ∣ MvPolynomial.X (⟨1, by omega⟩ : Fin k) :=
    hp_prime.dvd_of_dvd_pow (hpq.trans hq1)
  rcases hp0 with ⟨u, hu⟩
  have hu_unit : IsUnit u := by
    have hdeg := congr_arg MvPolynomial.totalDegree hu
    rw [MvPolynomial.totalDegree_X] at hdeg
    have hp_pos : 0 < p.totalDegree := by
      by_contra h0
      have h0' : p.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0'
      have hc : p.coeff 0 ≠ 0 := fun hc0 => hp_prime.ne_zero (by rw [h0', hc0, map_zero])
      exact hp_prime.not_isUnit (h0' ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
    have hu_ne : u ≠ 0 := by rintro rfl; simp at hu
    have hadd := MvPolynomial.totalDegree_mul_of_isDomain hp_prime.ne_zero hu_ne
    have hu_zero : u.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hu_zero
    have hc : u.coeff 0 ≠ 0 := fun hc0 => by
      have : u = 0 := by rw [hu_zero, hc0, map_zero]
      rw [this, mul_zero] at hu
      exact MvPolynomial.X_ne_zero _ hu
    exact hu_zero ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
  have hX01 : MvPolynomial.X (⟨0, by omega⟩ : Fin k) ∣ MvPolynomial.X (⟨1, by omega⟩ : Fin k) :=
    (hu ▸ (hu_unit.mul_right_dvd).mpr dvd_rfl).trans hp1
  rcases hX01 with ⟨v, hv⟩
  have hev := congr_arg (MvPolynomial.eval (fun j : Fin k => if (j : ℕ) = 1 then (1 : ℂ) else 0)) hv
  simp at hev

/-! ### The counterexample ring `R = ℂ[x, y, z, w] / (w^2 - x^4 - y^4 - z^4)` -/

abbrev S := MvPolynomial (Fin 3) ℂ
def P : S := MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4
abbrev R := QuadExt S P

lemma squarefree_P : Squarefree P := by
  simpa [P, Fin.sum_univ_three] using squarefree_sum_fourth (k := 3) (by omega)

lemma P_ne_zero : P ≠ 0 := fun h0 => by
  have := congr_arg (MvPolynomial.eval (fun _ => (1 : ℂ))) h0
  simp [P] at this; norm_num at this

lemma P_not_isUnit : ¬ IsUnit P := fun hu => by
  have := hu.map (MvPolynomial.eval (0 : Fin 3 → ℂ))
  simp [P] at this

lemma not_isSquare_P : ∀ a b : S, a ^ 2 = b ^ 2 * P → a = 0 ∧ b = 0 :=
  not_isSquare_of_squarefree squarefree_P P_ne_zero P_not_isUnit

instance : IsDomain R := QuadExt.isDomain_of_not_isSquare not_isSquare_P

instance : Algebra ℂ R := ((QuadExt.ofA P).comp MvPolynomial.C).toAlgebra
instance : IsScalarTower ℂ S R := IsScalarTower.of_algebraMap_eq fun _ => rfl

@[simp] lemma algebraMap_C_R_a (c : ℂ) : (algebraMap ℂ R c).a = MvPolynomial.C c := rfl
@[simp] lemma algebraMap_C_R_b (c : ℂ) : (algebraMap ℂ R c).b = 0 := rfl

def rx : R := ⟨MvPolynomial.X 0, 0⟩
def ry : R := ⟨MvPolynomial.X 1, 0⟩
def rz : R := ⟨MvPolynomial.X 2, 0⟩
def rw_el : R := ⟨0, 1⟩

lemma rw_el_sq : rw_el ^ 2 = rx ^ 4 + ry ^ 4 + rz ^ 4 := by
  rw [pow_two]
  have hx4 : rx ^ 4 = ⟨MvPolynomial.X 0 ^ 4, 0⟩ := QuadExt.ofA_pow _ 4
  have hy4 : ry ^ 4 = ⟨MvPolynomial.X 1 ^ 4, 0⟩ := QuadExt.ofA_pow _ 4
  have hz4 : rz ^ 4 = ⟨MvPolynomial.X 2 ^ 4, 0⟩ := QuadExt.ofA_pow _ 4
  rw [hx4, hy4, hz4]
  apply QuadExt.ext
  · change (0 : S) * 0 + 1 * 1 * P =
      MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4
    simp [P]
  · change (0 : S) * 1 + 1 * 0 = 0 + 0 + 0
    simp

lemma R_eq_add_mul_rw (u : R) : u = QuadExt.ofA P u.a + QuadExt.ofA P u.b * rw_el := by
  apply QuadExt.ext <;> simp [rw_el]

instance : Algebra.FiniteType ℂ R := by
  let gens : Finset R := {rx, ry, rz, rw_el}
  refine ⟨⟨gens, ?_⟩⟩
  rw [eq_top_iff]
  intro u _
  have hS : ∀ s : S, QuadExt.ofA P s ∈ Algebra.adjoin ℂ (gens : Set R) := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C c =>
      change algebraMap ℂ R c ∈ _
      exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq =>
      rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      fin_cases i
      · exact Algebra.subset_adjoin (by simp [gens, rx, QuadExt.ofA])
      · exact Algebra.subset_adjoin (by simp [gens, ry, QuadExt.ofA])
      · exact Algebra.subset_adjoin (by simp [gens, rz, QuadExt.ofA])
  rw [R_eq_add_mul_rw u]
  exact add_mem (hS u.a) (mul_mem (hS u.b) (Algebra.subset_adjoin (by simp [gens])))

/-! ### Explicit fraction field `K` and `IsIntegrallyClosed R` -/

abbrev FS := FractionRing S
def PK : FS := algebraMap S FS P
abbrev K := QuadExt FS PK

lemma K_norm_ne_zero {u : K} (hu : u ≠ 0) : u.a ^ 2 - u.b ^ 2 * PK ≠ 0 := by
  intro h0
  obtain ⟨⟨a₁, s₁⟩, ha₁⟩ := IsLocalization.surj (nonZeroDivisors S) u.a
  obtain ⟨⟨b₁, s₂⟩, hb₁⟩ := IsLocalization.surj (nonZeroDivisors S) u.b
  have h1 : (algebraMap S FS (a₁ * s₂)) ^ 2 = (algebraMap S FS (b₁ * s₁)) ^ 2 * PK := by
    have hmul : (algebraMap S FS s₁ * algebraMap S FS s₂) ^ 2 * (u.a ^ 2 - u.b ^ 2 * PK) = 0 := by
      rw [h0, mul_zero]
    have ha' : algebraMap S FS s₁ * u.a = algebraMap S FS a₁ := by rwa [mul_comm]
    have hb' : algebraMap S FS s₂ * u.b = algebraMap S FS b₁ := by rwa [mul_comm]
    have hcalc : (algebraMap S FS s₁ * algebraMap S FS s₂) ^ 2 * (u.a ^ 2 - u.b ^ 2 * PK) =
        (algebraMap S FS (a₁ * s₂)) ^ 2 - (algebraMap S FS (b₁ * s₁)) ^ 2 * PK := by
      simp only [map_mul]
      linear_combination
        (algebraMap S FS s₂ ^ 2 * (algebraMap S FS s₁ * u.a + algebraMap S FS a₁)) *
          ha' -
        (algebraMap S FS s₁ ^ 2 * PK * (algebraMap S FS s₂ * u.b + algebraMap S FS b₁)) * hb'
    rw [hcalc] at hmul
    exact sub_eq_zero.mp hmul
  have h2 : (a₁ * s₂) ^ 2 = (b₁ * s₁) ^ 2 * P := by
    apply IsFractionRing.injective S FS
    simpa [PK, map_pow, map_mul] using h1
  obtain ⟨hza, hzb⟩ := not_isSquare_P _ _ h2
  have hs₁ : (s₁ : S) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s₁.2
  have hs₂ : (s₂ : S) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s₂.2
  have ha0 : a₁ = 0 := (mul_eq_zero.mp hza).resolve_right hs₂
  have hb0 : b₁ = 0 := (mul_eq_zero.mp hzb).resolve_right hs₁
  have hua : u.a = 0 := by
    rw [ha0, map_zero] at ha₁
    exact (mul_eq_zero.mp ha₁).resolve_right fun h =>
      hs₁ (IsFractionRing.injective S FS (by rw [h, map_zero]))
  have hub : u.b = 0 := by
    rw [hb0, map_zero] at hb₁
    exact (mul_eq_zero.mp hb₁).resolve_right fun h =>
      hs₂ (IsFractionRing.injective S FS (by rw [h, map_zero]))
  exact hu (QuadExt.ext hua hub)

instance : Field K :=
  { (inferInstance : CommRing K) with
    inv := fun u =>
      if u = 0 then 0 else ⟨u.a / (u.a ^ 2 - u.b ^ 2 * PK), -u.b / (u.a ^ 2 - u.b ^ 2 * PK)⟩
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congr_arg QuadExt.a h)⟩
    mul_inv_cancel := fun u hu => by
      have hn := K_norm_ne_zero hu
      simp only [hu, ↓reduceIte]
      apply QuadExt.ext
      · simp; field_simp [hn]; ring
      · simp; field_simp [hn]; ring
    inv_zero := by simp
    nnqsmul := _
    qsmul := _ }

def ofR : R →+* K := QuadExt.map (algebraMap S FS) rfl

instance : Algebra R K := ofR.toAlgebra
instance : Algebra S K := (ofR.comp (QuadExt.ofA P)).toAlgebra
instance : IsScalarTower S R K := IsScalarTower.of_algebraMap_eq fun _ => rfl

@[simp] lemma algebraMap_R_K_a (u : R) : (algebraMap R K u).a = algebraMap S FS u.a := rfl
@[simp] lemma algebraMap_R_K_b (u : R) : (algebraMap R K u).b = algebraMap S FS u.b := rfl
@[simp] lemma algebraMap_S_K_a (s : S) : (algebraMap S K s).a = algebraMap S FS s := rfl
@[simp] lemma algebraMap_S_K_b (s : S) : (algebraMap S K s).b = 0 := map_zero (algebraMap S FS)

lemma ofR_injective : Function.Injective ofR :=
  QuadExt.map_injective (algebraMap S FS) rfl (IsFractionRing.injective S FS)

instance : IsFractionRing R K where
  map_units s := isUnit_iff_ne_zero.mpr fun h =>
    mem_nonZeroDivisors_iff_ne_zero.mp s.2 (ofR_injective (by rw [map_zero]; exact h))
  surj z := by
    obtain ⟨⟨a₁, s₁⟩, ha₁⟩ := IsLocalization.surj (nonZeroDivisors S) z.a
    obtain ⟨⟨b₁, s₂⟩, hb₁⟩ := IsLocalization.surj (nonZeroDivisors S) z.b
    have hs : QuadExt.ofA P (s₁ * s₂) ∈ nonZeroDivisors R := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have := congr_arg QuadExt.a h0
      simp at this
    refine ⟨(⟨a₁ * s₂, b₁ * s₁⟩, ⟨QuadExt.ofA P (s₁ * s₂), hs⟩), ?_⟩
    apply QuadExt.ext
    · simp only [QuadExt.mul_a, algebraMap_R_K_a, algebraMap_R_K_b, QuadExt.ofA_a, QuadExt.ofA_b,
        map_zero, mul_zero, zero_mul, add_zero]
      rw [map_mul, map_mul]
      linear_combination algebraMap S FS s₂ * ha₁
    · simp only [QuadExt.mul_b, algebraMap_R_K_a, algebraMap_R_K_b, QuadExt.ofA_a, QuadExt.ofA_b,
        map_zero, mul_zero, zero_add]
      rw [map_mul, map_mul]
      linear_combination algebraMap S FS s₁ * hb₁
  exists_of_eq h := ⟨1, by simpa using ofR_injective h⟩

instance : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff K]
  intro x hx
  have hRS : Algebra.IsIntegral S R := ⟨fun r => by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * r.a) * Polynomial.X +
        Polynomial.C (r.a ^ 2 - r.b ^ 2 * P), by monicity!, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, pow_two]
    apply QuadExt.ext <;> simp <;> ring⟩
  have hxS : IsIntegral S x := isIntegral_trans (R := S) (A := R) x hx
  let conjS : K →ₐ[S] K := {
    toRingHom := (QuadExt.conj PK).toRingHom
    commutes' := fun _ => by apply QuadExt.ext <;> simp [QuadExt.conj]
  }
  have hcxS : IsIntegral S (conjS x) := hxS.map conjS
  have hsum : IsIntegral S (x + conjS x) := hxS.add hcxS
  let iFS : FS →ₐ[S] K := {
    toRingHom := QuadExt.ofA PK
    commutes' := fun _ => by apply QuadExt.ext <;> simp
  }
  have hiFS_inj : Function.Injective iFS := fun _ _ h => congr_arg QuadExt.a h
  have h2a_eq : iFS (2 * x.a) = x + conjS x := by
    apply QuadExt.ext
    · change 2 * x.a = x.a + x.a; rw [two_mul]
    · change 0 = x.b + -x.b; simp
  have h2a_int : IsIntegral S (2 * x.a) := by
    rw [← isIntegral_algHom_iff iFS hiFS_inj, h2a_eq]
    exact hsum
  obtain ⟨a2, ha2⟩ := (isIntegrallyClosed_iff FS).mp inferInstance h2a_int
  let a0 : S := MvPolynomial.C (2⁻¹ : ℂ) * a2
  have ha0 : algebraMap S FS a0 = x.a := by
    have hmul : (2 : FS) * algebraMap S FS a0 = 2 * x.a := by
      rw [← ha2]
      change (2 : FS) * algebraMap S FS (MvPolynomial.C (2⁻¹ : ℂ) * a2) = algebraMap S FS a2
      rw [map_mul, ← mul_assoc]
      have h2inv : (2 : FS) * algebraMap S FS (MvPolynomial.C (2⁻¹ : ℂ)) = 1 := by
        have : (2 : S) * MvPolynomial.C (2⁻¹ : ℂ) = 1 := by
          rw [← map_ofNat MvPolynomial.C 2, ← map_mul]; norm_num
        rw [← map_ofNat (algebraMap S FS) 2, ← map_mul, this, map_one]
      rw [h2inv, one_mul]
    exact mul_left_cancel₀ (by norm_num : (2 : FS) ≠ 0) hmul
  have hiFS_a0 : iFS x.a = algebraMap S K a0 := by
    rw [← ha0]
    apply QuadExt.ext
    · rfl
    · exact (algebraMap_S_K_b a0).symm
  have hdiff : IsIntegral S (x - iFS x.a) := hxS.sub (hiFS_a0 ▸ isIntegral_algebraMap)
  have hsq : IsIntegral S ((x - iFS x.a) ^ 2) := hdiff.pow 2
  have hsq_eq : iFS (x.b ^ 2 * PK) = (x - iFS x.a) ^ 2 := by
    conv_rhs => rw [pow_two]
    apply QuadExt.ext
    · change x.b ^ 2 * PK = (x.a - x.a) * (x.a - x.a) + (x.b - 0) * (x.b - 0) * PK; ring
    · change 0 = (x.a - x.a) * (x.b - 0) + (x.b - 0) * (x.a - x.a); ring
  have hb2P_int : IsIntegral S (x.b ^ 2 * PK) := by
    rw [← isIntegral_algHom_iff iFS hiFS_inj, hsq_eq]
    exact hsq
  obtain ⟨c, hc⟩ := (isIntegrallyClosed_iff FS).mp inferInstance hb2P_int
  obtain ⟨⟨r, s⟩, hxb⟩ := IsLocalization.surj (nonZeroDivisors S) x.b
  have hs_ne : (s : S) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
  have hsr : (s : S) ^ 2 ∣ r ^ 2 * P := by
    refine ⟨c, ?_⟩
    apply IsFractionRing.injective S FS
    have hb' : algebraMap S FS s * x.b = algebraMap S FS r := by rwa [mul_comm]
    have hcalc : algebraMap S FS (r ^ 2 * P) =
        (algebraMap S FS s) ^ 2 * (x.b ^ 2 * PK) := by
      simp only [map_mul, map_pow]
      change algebraMap S FS r ^ 2 * PK = (algebraMap S FS s) ^ 2 * (x.b ^ 2 * PK)
      linear_combination -(algebraMap S FS s * x.b + algebraMap S FS r) * PK * hb'
    rw [hcalc, ← hc]
    simp [map_mul, map_pow]
  obtain ⟨b0, hb0⟩ := dvd_of_sq_dvd_sq_mul_squarefree squarefree_P P_ne_zero s r hsr
  have hb0_eq : algebraMap S FS b0 = x.b := by
    have hmul : algebraMap S FS s * algebraMap S FS b0 = algebraMap S FS s * x.b := by
      rw [← map_mul, ← hb0, mul_comm, hxb]
    exact mul_left_cancel₀
      (fun h0 => hs_ne (IsFractionRing.injective S FS (by rw [h0, map_zero]))) hmul
  exact ⟨⟨a0, b0⟩, QuadExt.ext ha0 hb0_eq⟩

/-! ### The maximal ideal `𝔪 = (x, y, z, w)` has height `≥ 3` -/

def evalOrigin : R →+* ℂ where
  toFun u := MvPolynomial.eval (0 : Fin 3 → ℂ) u.a
  map_one' := by simp
  map_mul' u v := by simp [P]
  map_zero' := by simp
  map_add' u v := by simp

def maxIdeal : Ideal R := RingHom.ker evalOrigin

lemma maxIdeal_isPrime : maxIdeal.IsPrime := RingHom.ker_isPrime evalOrigin
lemma rx_mem_maxIdeal : rx ∈ maxIdeal := by simp [maxIdeal, evalOrigin, rx]
lemma rx_ne_zero : rx ≠ 0 := fun h => MvPolynomial.X_ne_zero 0 (congr_arg QuadExt.a h)
lemma ry_mem_maxIdeal : ry ∈ maxIdeal := by simp [maxIdeal, evalOrigin, ry]
lemma rz_mem_maxIdeal : rz ∈ maxIdeal := by simp [maxIdeal, evalOrigin, rz]
lemma rw_el_mem_maxIdeal : rw_el ∈ maxIdeal := by simp [maxIdeal, evalOrigin, rw_el]

abbrev S2 := MvPolynomial (Fin 2) ℂ
def P2 : S2 := MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4
abbrev R2 := QuadExt S2 P2

lemma squarefree_P2 : Squarefree P2 := by
  simpa [P2, Fin.sum_univ_two] using squarefree_sum_fourth (k := 2) (by omega)

lemma P2_ne_zero : P2 ≠ 0 := fun h0 => by
  have := congr_arg (MvPolynomial.eval (fun _ => (1 : ℂ))) h0
  simp [P2] at this

lemma P2_not_isUnit : ¬ IsUnit P2 := fun hu => by
  have := hu.map (MvPolynomial.eval (0 : Fin 2 → ℂ))
  simp [P2] at this

instance : IsDomain R2 :=
  QuadExt.isDomain_of_not_isSquare
    (not_isSquare_of_squarefree squarefree_P2 P2_ne_zero P2_not_isUnit)

def mapS_to_S2 : S →ₐ[ℂ] S2 := MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1]

def mapToR2 : R →+* R2 :=
  QuadExt.map mapS_to_S2.toRingHom (by simp [mapS_to_S2, P, P2])

def mapS_to_Poly : S →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval ![0, 0, Polynomial.X]

def mapToPoly : R →+* Polynomial ℂ where
  toFun u := mapS_to_Poly u.a + mapS_to_Poly u.b * Polynomial.X ^ 2
  map_one' := by simp
  map_mul' u v := by
    have hP : mapS_to_Poly P = Polynomial.X ^ 4 := by simp [mapS_to_Poly, P]
    simp only [QuadExt.mul_a, QuadExt.mul_b, map_add, map_mul, hP]
    ring
  map_zero' := by simp
  map_add' u v := by simp only [QuadExt.add_a, QuadExt.add_b, map_add]; ring

lemma maxIdeal_height_ge_three : (3 : ℕ∞) ≤ maxIdeal.height := by
  have : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
  have : (RingHom.ker mapToR2).IsPrime := RingHom.ker_isPrime mapToR2
  have : (RingHom.ker mapToPoly).IsPrime := RingHom.ker_isPrime mapToPoly
  have : maxIdeal.IsPrime := maxIdeal_isPrime
  have h01 : (⊥ : Ideal R) < RingHom.ker mapToR2 := by
    refine lt_of_le_of_ne bot_le fun h => ?_
    have hrx : rx ∈ RingHom.ker mapToR2 := by
      rw [RingHom.mem_ker]; apply QuadExt.ext <;> simp [mapToR2, mapS_to_S2, rx]
    rw [← h] at hrx
    exact MvPolynomial.X_ne_zero 0 (congr_arg QuadExt.a (Ideal.mem_bot.mp hrx))
  have h12 : RingHom.ker mapToR2 < RingHom.ker mapToPoly := by
    refine lt_of_le_of_ne (fun u hu => ?_) fun h => ?_
    · rw [RingHom.mem_ker] at hu ⊢
      have ha : mapS_to_S2 u.a = 0 := congr_arg QuadExt.a hu
      have hb : mapS_to_S2 u.b = 0 := congr_arg QuadExt.b hu
      let ev2 : S2 →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval ![0, Polynomial.X]
      have hcomp : mapS_to_Poly = ev2.comp mapS_to_S2 := by
        ext i; fin_cases i <;> simp [mapS_to_Poly, mapS_to_S2, ev2]
      change mapS_to_Poly u.a + mapS_to_Poly u.b * Polynomial.X ^ 2 = 0
      rw [hcomp]
      simp [ha, hb]
    · have hry : ry ∈ RingHom.ker mapToPoly := by
        rw [RingHom.mem_ker]; simp [mapToPoly, mapS_to_Poly, ry]
      rw [← h, RingHom.mem_ker] at hry
      have := congr_arg QuadExt.a hry
      simp [mapToR2, mapS_to_S2, ry] at this
  have h23 : RingHom.ker mapToPoly < maxIdeal := by
    refine lt_of_le_of_ne (fun u hu => ?_) fun h => ?_
    · rw [RingHom.mem_ker] at hu
      rw [maxIdeal, RingHom.mem_ker]
      have hev := congr_arg (Polynomial.eval (0 : ℂ)) hu
      have hcomp : (Polynomial.aeval (0 : ℂ)).comp mapS_to_Poly =
          MvPolynomial.aeval (0 : Fin 3 → ℂ) := by
        ext i; fin_cases i <;> simp [mapS_to_Poly]
      change MvPolynomial.eval (0 : Fin 3 → ℂ) u.a = 0
      have h1 : Polynomial.eval 0 (mapS_to_Poly u.a) = MvPolynomial.eval (0 : Fin 3 → ℂ) u.a := by
        have := congr_fun (congr_arg DFunLike.coe hcomp) u.a
        simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using this
      rw [← h1]
      simpa [mapToPoly] using hev
    · have hrz : rz ∈ maxIdeal := rz_mem_maxIdeal
      rw [← h, RingHom.mem_ker] at hrz
      simp [mapToPoly, mapS_to_Poly, rz] at hrz
  have step1 := Ideal.height_add_one_le_of_lt_of_isPrime h01
  have step2 := Ideal.height_add_one_le_of_lt_of_isPrime h12
  have step3 := Ideal.height_add_one_le_of_lt_of_isPrime h23
  have h0 : (0 : ℕ∞) ≤ (⊥ : Ideal R).height := zero_le
  calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by rfl
    _ ≤ (⊥ : Ideal R).height + 1 + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker mapToR2).height + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker mapToPoly).height + 1 := by gcongr
    _ ≤ maxIdeal.height := step3

/-! ### Non-normality of the blow-up chart `R[𝔪 / rx]` -/

def mapBlowupC : S →ₐ[ℂ] FS :=
  MvPolynomial.aeval ![algebraMap S FS (MvPolynomial.X 0),
    algebraMap S FS (MvPolynomial.X 1) / algebraMap S FS (MvPolynomial.X 0),
    algebraMap S FS (MvPolynomial.X 2) / algebraMap S FS (MvPolynomial.X 0)]

lemma inv_X0_not_mem_mapBlowupC_range :
    (algebraMap S FS (MvPolynomial.X 0))⁻¹ ∉ mapBlowupC.range.toSubring := by
  have hx0_ne : algebraMap S FS (MvPolynomial.X 0) ≠ 0 := fun h => by
    have h0 : (MvPolynomial.X 0 : S) = 0 :=
      IsFractionRing.injective S FS (by rw [h, map_zero])
    exact MvPolynomial.X_ne_zero 0 h0
  rintro ⟨g, hg⟩
  have hg' : mapBlowupC g = (algebraMap S FS (MvPolynomial.X 0))⁻¹ := hg
  set N := g.totalDegree + 1
  let term : (Fin 3 →₀ ℕ) → S := fun m =>
    MvPolynomial.C (g.coeff m) * MvPolynomial.X 0 ^ (N - (m 1 + m 2) + m 0) *
      MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2
  let u : S := ∑ m ∈ g.support, term m
  have hu_eq : algebraMap S FS (MvPolynomial.X 0) ^ N * mapBlowupC g = algebraMap S FS u := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m 1 + m 2 ≤ N := by
      have htd := MvPolynomial.le_totalDegree hm
      have hsum : m.sum (fun _ e => e) = m 0 + m 1 + m 2 := by
        simp [Finsupp.sum_fintype, Fin.sum_univ_three]
      omega
    have hk : N - (m 1 + m 2) + (m 1 + m 2) = N := Nat.sub_add_cancel hmN
    have hmon : mapBlowupC (MvPolynomial.monomial m (g.coeff m)) =
        algebraMap S FS (MvPolynomial.C (g.coeff m)) *
          algebraMap S FS (MvPolynomial.X 0) ^ m 0 *
          (algebraMap S FS (MvPolynomial.X 1) / algebraMap S FS (MvPolynomial.X 0)) ^ m 1 *
          (algebraMap S FS (MvPolynomial.X 2) / algebraMap S FS (MvPolynomial.X 0)) ^ m 2 := by
      unfold mapBlowupC
      rw [MvPolynomial.aeval_monomial]
      have hC : algebraMap ℂ FS (g.coeff m) = algebraMap S FS (MvPolynomial.C (g.coeff m)) :=
        IsScalarTower.algebraMap_apply ℂ S FS (g.coeff m)
      rw [hC]
      simp [Finsupp.prod_fintype, Fin.prod_univ_three, mul_assoc]
    rw [hmon]
    simp only [term, map_mul, map_pow, div_pow]
    have hNpow : algebraMap S FS (MvPolynomial.X 0) ^ N =
        algebraMap S FS (MvPolynomial.X 0) ^ (N - (m 1 + m 2)) *
          (algebraMap S FS (MvPolynomial.X 0) ^ m 1 *
            algebraMap S FS (MvPolynomial.X 0) ^ m 2) := by
      rw [← pow_add, ← pow_add, hk]
    rw [hNpow, pow_add]
    field_simp [hx0_ne]
  have hu_val : u = MvPolynomial.X 0 ^ g.totalDegree := by
    apply IsFractionRing.injective S FS
    rw [← hu_eq, hg']
    simp only [N, pow_succ, map_pow]
    rw [mul_assoc, mul_inv_cancel₀ hx0_ne, mul_one]
  let evT : S →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, 0, 0]
  have hevX0 : evT (MvPolynomial.X 0) = Polynomial.X := by simp [evT]
  have hevX1 : evT (MvPolynomial.X 1) = 0 := by simp [evT]
  have hevX2 : evT (MvPolynomial.X 2) = 0 := by simp [evT]
  have hev_div : Polynomial.X ^ N ∣ evT u := by
    change Polynomial.X ^ N ∣ evT (∑ m ∈ g.support, term m)
    rw [map_sum]
    refine Finset.dvd_sum fun m _ => ?_
    change Polynomial.X ^ N ∣
      evT (MvPolynomial.C (g.coeff m) * MvPolynomial.X 0 ^ (N - (m 1 + m 2) + m 0) *
        MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2)
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hevX0, hevX1, hevX2]
    by_cases hm1 : m 1 = 0
    · by_cases hm2 : m 2 = 0
      · rw [hm1, hm2, add_zero, Nat.sub_zero, pow_zero, mul_one, mul_one]
        exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (Nat.le_add_right N (m 0))) _
      · rw [zero_pow hm2, mul_zero]; exact dvd_zero _
    · rw [zero_pow hm1, mul_zero, zero_mul]; exact dvd_zero _
  rw [hu_val, map_pow, hevX0] at hev_div
  rcases hev_div with ⟨q, hq⟩
  have hcoeff := congr_arg (fun p : Polynomial ℂ => p.coeff g.totalDegree) hq
  rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul'] at hcoeff
  have hlt : ¬ N ≤ g.totalDegree := by omega
  simp [hlt] at hcoeff

lemma not_isIntegrallyClosed_blowup :
    ¬ IsIntegrallyClosed (Algebra.adjoin R {q : FractionRing R |
      ∃ a ∈ maxIdeal,
        q = algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) rx}) := by
  set B := Algebra.adjoin R {q : FractionRing R |
    ∃ a ∈ maxIdeal,
      q = algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) rx}
  intro hIC
  let eK : FractionRing R ≃ₐ[R] K := IsLocalization.algEquiv (nonZeroDivisors R) (FractionRing R) K
  let C_FS : Subring FS := mapBlowupC.range.toSubring
  have hx0_ne : algebraMap S FS (MvPolynomial.X 0) ≠ 0 := fun h => by
    have h0 : (MvPolynomial.X 0 : S) = 0 :=
      IsFractionRing.injective S FS (by rw [h, map_zero])
    exact MvPolynomial.X_ne_zero 0 h0
  have hX0_mem : algebraMap S FS (MvPolynomial.X 0) ∈ C_FS :=
    ⟨MvPolynomial.X 0, by simp [mapBlowupC]⟩
  have hY_mem : algebraMap S FS (MvPolynomial.X 1) / algebraMap S FS (MvPolynomial.X 0) ∈ C_FS :=
    ⟨MvPolynomial.X 1, by simp [mapBlowupC]⟩
  have hZ_mem : algebraMap S FS (MvPolynomial.X 2) / algebraMap S FS (MvPolynomial.X 0) ∈ C_FS :=
    ⟨MvPolynomial.X 2, by simp [mapBlowupC]⟩
  have hS_mem : ∀ s : S, algebraMap S FS s ∈ C_FS := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C c =>
      refine ⟨MvPolynomial.C c, ?_⟩
      change mapBlowupC (MvPolynomial.C c) = algebraMap S FS (MvPolynomial.C c)
      unfold mapBlowupC
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply ℂ S FS]
      rfl
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      fin_cases i
      · exact hX0_mem
      · change algebraMap S FS (MvPolynomial.X 1) ∈ C_FS
        have h1 : algebraMap S FS (MvPolynomial.X 1) =
            algebraMap S FS (MvPolynomial.X 0) *
              (algebraMap S FS (MvPolynomial.X 1) / algebraMap S FS (MvPolynomial.X 0)) := by
          field_simp [hx0_ne]
        rw [h1]; exact mul_mem hX0_mem hY_mem
      · change algebraMap S FS (MvPolynomial.X 2) ∈ C_FS
        have h2 : algebraMap S FS (MvPolynomial.X 2) =
            algebraMap S FS (MvPolynomial.X 0) *
              (algebraMap S FS (MvPolynomial.X 2) / algebraMap S FS (MvPolynomial.X 0)) := by
          field_simp [hx0_ne]
        rw [h2]; exact mul_mem hX0_mem hZ_mem
  have hS_div_mem : ∀ s : S, MvPolynomial.eval (0 : Fin 3 → ℂ) s = 0 →
      algebraMap S FS s / algebraMap S FS (MvPolynomial.X 0) ∈ C_FS := by
    intro s hs
    have hsum : s = ∑ m ∈ s.support, MvPolynomial.monomial m (s.coeff m) :=
      MvPolynomial.as_sum s
    rw [hsum, map_sum, Finset.sum_div]
    refine Subring.sum_mem _ fun m hm => ?_
    have hm0 : m ≠ 0 := by
      rintro rfl
      have : s.coeff 0 = 0 := by rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, hs]
      exact (MvPolynomial.mem_support_iff.mp hm) this
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, 1 ≤ m i := by
      by_contra hall
      push Not at hall
      apply hm0; ext i; exact Nat.lt_one_iff.mp (hall i)
    let m' : Fin 3 →₀ ℕ := m - Finsupp.single i 1
    have hm_eq : m = m' + Finsupp.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [m']; omega
      · simp [m', Finsupp.single_apply, Ne.symm hji]
    have hfac : MvPolynomial.monomial m (s.coeff m) =
        MvPolynomial.monomial m' (s.coeff m) * MvPolynomial.X i := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, ← hm_eq]
    rw [hfac, map_mul, mul_div_assoc]
    refine mul_mem (hS_mem _) ?_
    fin_cases i
    · change algebraMap S FS (MvPolynomial.X 0) / algebraMap S FS (MvPolynomial.X 0) ∈ C_FS
      rw [div_self hx0_ne]; exact one_mem _
    · exact hY_mem
    · exact hZ_mem
  have hP_div : PK / algebraMap S FS (MvPolynomial.X 0) ^ 2 ∈ C_FS := by
    have h1 : PK / algebraMap S FS (MvPolynomial.X 0) ^ 2 =
        algebraMap S FS (MvPolynomial.X 0) ^ 2 *
          (1 + (algebraMap S FS (MvPolynomial.X 1) / algebraMap S FS (MvPolynomial.X 0)) ^ 4 +
            (algebraMap S FS (MvPolynomial.X 2) / algebraMap S FS (MvPolynomial.X 0)) ^ 4) := by
      simp only [PK, P, map_add, map_pow]
      field_simp [hx0_ne]
    rw [h1]
    exact mul_mem (pow_mem hX0_mem 2)
      (add_mem (add_mem (one_mem _) (pow_mem hY_mem 4)) (pow_mem hZ_mem 4))
  have hB_in_BK : ∀ q ∈ B,
      (eK q).a ∈ C_FS ∧ algebraMap S FS (MvPolynomial.X 0) * (eK q).b ∈ C_FS := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, rfl⟩
      have hrx_eq : eK (algebraMap R (FractionRing R) rx) =
          ⟨algebraMap S FS (MvPolynomial.X 0), 0⟩ := by
        rw [AlgEquiv.commutes]; apply QuadExt.ext <;> simp [rx]
      have ha_eq : eK (algebraMap R (FractionRing R) a) =
          ⟨algebraMap S FS a.a, algebraMap S FS a.b⟩ := by
        rw [AlgEquiv.commutes]; apply QuadExt.ext <;> simp
      have hdiv : eK (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) rx) =
          ⟨algebraMap S FS a.a / algebraMap S FS (MvPolynomial.X 0),
            algebraMap S FS a.b / algebraMap S FS (MvPolynomial.X 0)⟩ := by
        rw [map_div₀, ha_eq, hrx_eq]
        apply (div_eq_iff (fun h => hx0_ne (congr_arg QuadExt.a h))).mpr
        apply QuadExt.ext <;> simp [div_mul_cancel₀ _ hx0_ne]
      rw [hdiv]
      refine ⟨hS_div_mem a.a ha, ?_⟩
      simp only [mul_div_cancel₀ _ hx0_ne]
      exact hS_mem a.b
    | algebraMap r =>
      rw [AlgEquiv.commutes]
      exact ⟨hS_mem r.a, mul_mem hX0_mem (hS_mem r.b)⟩
    | add x y _ _ hx hy =>
      rw [map_add]
      exact ⟨add_mem hx.1 hy.1, by rw [QuadExt.add_b, mul_add]; exact add_mem hx.2 hy.2⟩
    | mul x y _ _ hx hy =>
      rw [map_mul]
      refine ⟨?_, ?_⟩
      · rw [QuadExt.mul_a]
        refine add_mem (mul_mem hx.1 hy.1) ?_
        have hrew : (eK x).b * (eK y).b * PK =
            (algebraMap S FS (MvPolynomial.X 0) * (eK x).b) *
              (algebraMap S FS (MvPolynomial.X 0) * (eK y).b) *
              (PK / algebraMap S FS (MvPolynomial.X 0) ^ 2) := by
          field_simp [hx0_ne]
        rw [hrew]
        exact mul_mem (mul_mem hx.2 hy.2) hP_div
      · rw [QuadExt.mul_b, mul_add]
        have h1 : algebraMap S FS (MvPolynomial.X 0) * ((eK x).a * (eK y).b) =
            (eK x).a * (algebraMap S FS (MvPolynomial.X 0) * (eK y).b) := by ring
        have h2 : algebraMap S FS (MvPolynomial.X 0) * ((eK x).b * (eK y).a) =
            (algebraMap S FS (MvPolynomial.X 0) * (eK x).b) * (eK y).a := by ring
        rw [h1, h2]
        exact add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1)
  have : IsFractionRing B (FractionRing R) := {
    map_units := fun s => isUnit_iff_ne_zero.mpr fun h =>
      mem_nonZeroDivisors_iff_ne_zero.mp s.2 (Subtype.ext h)
    surj := fun z => by
      obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors R) z
      have hsB : (⟨algebraMap R (FractionRing R) s, Subalgebra.algebraMap_mem B s⟩ : B) ∈
          nonZeroDivisors B := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro h0
        have hval := congr_arg Subtype.val h0
        exact mem_nonZeroDivisors_iff_ne_zero.mp s.2
          (IsFractionRing.injective R (FractionRing R) (by simpa using hval))
      exact ⟨(⟨algebraMap R (FractionRing R) r, Subalgebra.algebraMap_mem B r⟩, ⟨_, hsB⟩), hz⟩
    exists_of_eq := fun h => ⟨1, by simpa using Subtype.ext h⟩
  }
  let α : FractionRing R :=
    algebraMap R (FractionRing R) rw_el / algebraMap R (FractionRing R) rx ^ 2
  have hα_sq : α ^ 2 = 1 +
      (algebraMap R (FractionRing R) ry / algebraMap R (FractionRing R) rx) ^ 4 +
      (algebraMap R (FractionRing R) rz / algebraMap R (FractionRing R) rx) ^ 4 := by
    have hrx_ne : algebraMap R (FractionRing R) rx ≠ 0 := fun h => by
      have h0 : rx = 0 := IsFractionRing.injective R (FractionRing R) (by simpa using h)
      exact MvPolynomial.X_ne_zero 0 (congr_arg QuadExt.a h0)
    have hrw2 : algebraMap R (FractionRing R) rw_el ^ 2 =
        algebraMap R (FractionRing R) rx ^ 4 + algebraMap R (FractionRing R) ry ^ 4 +
          algebraMap R (FractionRing R) rz ^ 4 := by
      rw [← map_pow, rw_el_sq]; simp
    simp only [α, div_pow, hrw2]
    field_simp [hrx_ne]
  have hα_sq_mem : α ^ 2 ∈ B := by
    rw [hα_sq]
    refine add_mem (add_mem (one_mem B) ?_) ?_
    · exact pow_mem (Algebra.subset_adjoin (show _ ∈ {q : FractionRing R |
        ∃ a ∈ maxIdeal, q = algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) rx}
        from ⟨ry, ry_mem_maxIdeal, rfl⟩)) 4
    · exact pow_mem (Algebra.subset_adjoin (show _ ∈ {q : FractionRing R |
        ∃ a ∈ maxIdeal, q = algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) rx}
        from ⟨rz, rz_mem_maxIdeal, rfl⟩)) 4
  have hα_int : IsIntegral B α := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨α ^ 2, hα_sq_mem⟩, by monicity!, ?_⟩
    simp
  obtain ⟨⟨q, hqB⟩, hq_eq⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp hIC hα_int
  have hα_mem : α ∈ B := by
    have : q = α := hq_eq
    exact this ▸ hqB
  have hmem := (hB_in_BK α hα_mem).2
  have heK_α : eK α = ⟨0, (algebraMap S FS (MvPolynomial.X 0) ^ 2)⁻¹⟩ := by
    have hrx_eq : eK (algebraMap R (FractionRing R) rx) =
        ⟨algebraMap S FS (MvPolynomial.X 0), 0⟩ := by
      rw [AlgEquiv.commutes]; apply QuadExt.ext <;> simp [rx]
    have hrw_eq : eK (algebraMap R (FractionRing R) rw_el) = ⟨0, 1⟩ := by
      rw [AlgEquiv.commutes]; apply QuadExt.ext <;> simp [rw_el]
    simp only [α, map_div₀, map_pow, hrw_eq, hrx_eq]
    have hrx2 : (⟨algebraMap S FS (MvPolynomial.X 0), 0⟩ : K) ^ 2 =
        ⟨algebraMap S FS (MvPolynomial.X 0) ^ 2, 0⟩ := by
      apply QuadExt.ext <;> simp [pow_two]
    rw [hrx2]
    apply (div_eq_iff (fun h => pow_ne_zero 2 hx0_ne (congr_arg QuadExt.a h))).mpr
    apply QuadExt.ext
    · simp
    · simp [inv_mul_cancel₀ (pow_ne_zero 2 hx0_ne)]
  rw [heK_α] at hmem
  have hinv_mem : (algebraMap S FS (MvPolynomial.X 0))⁻¹ ∈ C_FS := by
    convert hmem using 1
    field_simp [hx0_ne]
  exact inv_X0_not_mem_mapBlowupC_range hinv_mem

/-! ### Stage 2a: Weighted blow-up `Proj 𝒜 ⟶ Spec R`, properness, `H^0`, and Čech vanishing -/

def totDeg (m : Fin 3 →₀ ℕ) : ℕ := m 0 + m 1 + m 2

lemma totDeg_add (m₁ m₂ : Fin 3 →₀ ℕ) : totDeg (m₁ + m₂) = totDeg m₁ + totDeg m₂ := by
  simp only [totDeg, Finsupp.add_apply]; omega

lemma totDeg_P {m : Fin 3 →₀ ℕ} (hm : P.coeff m ≠ 0) : totDeg m = 4 := by
  have hP : P = MvPolynomial.monomial (Finsupp.single 0 4) 1 +
      MvPolynomial.monomial (Finsupp.single 1 4) 1 +
      MvPolynomial.monomial (Finsupp.single 2 4) 1 := by
    simp only [P, MvPolynomial.X_pow_eq_monomial]
  rw [hP, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hm
  by_cases h0 : Finsupp.single (0 : Fin 3) 4 = m
  · subst h0; simp [totDeg]
  · by_cases h1 : Finsupp.single (1 : Fin 3) 4 = m
    · subst h1; simp [totDeg]
    · by_cases h2 : Finsupp.single (2 : Fin 3) 4 = m
      · subst h2; simp [totDeg]
      · simp [h0, h1, h2] at hm

def memA (d : ℕ) (r : R) : Prop :=
  (∀ m, r.a.coeff m ≠ 0 → d ≤ totDeg m) ∧
  (∀ m, r.b.coeff m ≠ 0 → d ≤ totDeg m + 2)

lemma memA_zero_deg (r : R) : memA 0 r := ⟨fun _ _ => zero_le, fun _ _ => zero_le⟩

lemma memA_zero (d : ℕ) : memA d 0 :=
  ⟨fun _ h => (h (by simp)).elim, fun _ h => (h (by simp)).elim⟩

lemma memA_add {d : ℕ} {r₁ r₂ : R} (h₁ : memA d r₁) (h₂ : memA d r₂) : memA d (r₁ + r₂) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [QuadExt.add_a, MvPolynomial.coeff_add] at hm
    by_cases ha : r₁.a.coeff m = 0
    · exact h₂.1 m fun hb => hm (by simp [ha, hb])
    · exact h₁.1 m ha
  · rw [QuadExt.add_b, MvPolynomial.coeff_add] at hm
    by_cases hb : r₁.b.coeff m = 0
    · exact h₂.2 m fun hb2 => hm (by simp [hb, hb2])
    · exact h₁.2 m hb

lemma memA_neg {d : ℕ} {r : R} (h : memA d r) : memA d (-r) := by
  refine ⟨fun m hm => h.1 m fun h0 => hm (by simp [h0]),
    fun m hm => h.2 m fun h0 => hm (by simp [h0])⟩

lemma coeff_mul_ne_zero {p q : S} {m : Fin 3 →₀ ℕ} (h : (p * q).coeff m ≠ 0) :
    ∃ m₁ m₂ : Fin 3 →₀ ℕ, m₁ + m₂ = m ∧ p.coeff m₁ ≠ 0 ∧ q.coeff m₂ ≠ 0 := by
  rw [MvPolynomial.coeff_mul] at h
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x.1, x.2, by simpa using hx, left_ne_zero_of_mul hne,
    right_ne_zero_of_mul hne⟩

lemma memA_mul {d₁ d₂ : ℕ} {r₁ r₂ : R} (h₁ : memA d₁ r₁) (h₂ : memA d₂ r₂) :
    memA (d₁ + d₂) (r₁ * r₂) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [QuadExt.mul_a, MvPolynomial.coeff_add] at hm
    by_cases h1 : (r₁.a * r₂.a).coeff m ≠ 0
    · obtain ⟨m₁, m₂, rfl, hm1, hm2⟩ := coeff_mul_ne_zero h1
      rw [totDeg_add]; exact add_le_add (h₁.1 m₁ hm1) (h₂.1 m₂ hm2)
    · have h2 : (r₁.b * r₂.b * P).coeff m ≠ 0 := fun h0 => hm (by simp [not_not.mp h1, h0])
      obtain ⟨m12, mP, rfl, hm12, hmP⟩ := coeff_mul_ne_zero h2
      obtain ⟨m₁, m₂, rfl, hm1, hm2⟩ := coeff_mul_ne_zero hm12
      have h4 := totDeg_P hmP
      have hle1 := h₁.2 m₁ hm1
      have hle2 := h₂.2 m₂ hm2
      rw [totDeg_add, totDeg_add]; omega
  · rw [QuadExt.mul_b, MvPolynomial.coeff_add] at hm
    by_cases h1 : (r₁.a * r₂.b).coeff m ≠ 0
    · obtain ⟨m₁, m₂, rfl, hm1, hm2⟩ := coeff_mul_ne_zero h1
      have hle1 := h₁.1 m₁ hm1; have hle2 := h₂.2 m₂ hm2
      rw [totDeg_add]; omega
    · have h2 : (r₁.b * r₂.a).coeff m ≠ 0 := fun h0 => hm (by simp [not_not.mp h1, h0])
      obtain ⟨m₁, m₂, rfl, hm1, hm2⟩ := coeff_mul_ne_zero h2
      have hle1 := h₁.2 m₁ hm1; have hle2 := h₂.1 m₂ hm2
      rw [totDeg_add]; omega

lemma memA_sum {ι : Type*} {s : Finset ι} {d : ℕ} {f : ι → R}
    (hf : ∀ i ∈ s, memA d (f i)) : memA d (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using memA_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memA_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The Rees ring `ReesA ⊆ R[T]` of the weighted filtration `memA`. -/
def ReesA : Subring (Polynomial R) where
  carrier := {f : Polynomial R | ∀ d, memA d (f.coeff d)}
  mul_mem' {f g} hf hg d := by
    rw [Polynomial.coeff_mul]
    refine memA_sum fun x hx => ?_
    have hxd : x.1 + x.2 = d := by simpa using hx
    rw [← hxd]
    exact memA_mul (hf x.1) (hg x.2)
  one_mem' d := by
    by_cases hd : d = 0
    · subst hd; exact memA_zero_deg _
    · rw [Polynomial.coeff_one, if_neg hd]; exact memA_zero d
  add_mem' {f g} hf hg d := by rw [Polynomial.coeff_add]; exact memA_add (hf d) (hg d)
  zero_mem' d := by rw [Polynomial.coeff_zero]; exact memA_zero d
  neg_mem' {f} hf d := by rw [Polynomial.coeff_neg]; exact memA_neg (hf d)

/-- Degree-`d` homogeneous piece `𝒜 d` of `ReesA`. -/
def 𝒜 (d : ℕ) : AddSubgroup ReesA where
  carrier := {f : ReesA | ∀ k, k ≠ d → f.val.coeff k = 0}
  add_mem' {f g} hf hg k hk := by
    change (f.val + g.val).coeff k = 0
    rw [Polynomial.coeff_add, hf k hk, hg k hk, add_zero]
  zero_mem' k _ := Polynomial.coeff_zero k
  neg_mem' {f} hf k hk := by
    change (-f.val).coeff k = 0
    rw [Polynomial.coeff_neg, hf k hk, neg_zero]

instance : SetLike.GradedMonoid 𝒜 where
  one_mem k hk := by
    change (1 : Polynomial R).coeff k = 0
    rw [Polynomial.coeff_one, if_neg hk]
  mul_mem {i j} {f g} hf hg k hk := by
    change (f.val * g.val).coeff k = 0
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = k := by simpa using hx
    by_cases h1 : x.1 = i
    · have h2 : x.2 ≠ j := fun h2 => hk (by omega)
      rw [hg x.2 h2, mul_zero]
    · rw [hf x.1 h1, zero_mul]

/-- Homogeneous monomial `r * T^d` in `ReesA` when `memA d r`. -/
def mkHom (d : ℕ) (r : R) (hr : memA d r) : 𝒜 d :=
  ⟨⟨Polynomial.monomial d r, fun k => by
      rw [Polynomial.coeff_monomial]
      split_ifs with h
      · subst h; exact hr
      · exact memA_zero k⟩,
   fun k hk => by rw [Polynomial.coeff_monomial, if_neg (Ne.symm hk)]⟩

@[simp] lemma mkHom_val_val (d : ℕ) (r : R) (hr : memA d r) :
    (mkHom d r hr : ReesA).val = Polynomial.monomial d r := rfl

lemma eq_mkHom_of_mem_𝒜 {d : ℕ} {f : ReesA} (hf : f ∈ 𝒜 d) :
    f.val = Polynomial.monomial d (f.val.coeff d) := by
  ext k
  rw [Polynomial.coeff_monomial]
  split_ifs with h
  · subst h; rfl
  · exact hf k (Ne.symm h)

instance : DirectSum.Decomposition 𝒜 where
  decompose' f :=
    ∑ d ∈ f.val.support, DirectSum.of (fun n => ↥(𝒜 n)) d (mkHom d (f.val.coeff d) (f.prop d))
  left_inv f := by
    apply Subtype.ext
    change (DirectSum.coeAddMonoidHom 𝒜
      (∑ d ∈ f.val.support, DirectSum.of (fun n => ↥(𝒜 n)) d
        (mkHom d (f.val.coeff d) (f.prop d)))).val = f.val
    rw [map_sum, AddSubmonoidClass.coe_finset_sum]
    have hterm : ∀ d, (DirectSum.coeAddMonoidHom 𝒜
        (DirectSum.of (fun n => ↥(𝒜 n)) d (mkHom d (f.val.coeff d) (f.prop d)))).val =
        Polynomial.monomial d (f.val.coeff d) := fun d => by
      rw [DirectSum.coeAddMonoidHom_of]; rfl
    simp_rw [hterm]
    exact (Polynomial.as_sum_support f.val).symm
  right_inv x := by
    refine DirectSum.induction_on x ?_ (fun d y => ?_) (fun x₁ x₂ hx₁ hx₂ => ?_)
    · simp
    · dsimp only
      rw [DirectSum.coeAddMonoidHom_of]
      have hval : (y : ReesA).val = Polynomial.monomial d ((y : ReesA).val.coeff d) :=
        eq_mkHom_of_mem_𝒜 y.prop
      by_cases hy0 : (y : ReesA).val.coeff d = 0
      · have hy : y = 0 := Subtype.ext (Subtype.ext (by rw [hval, hy0, map_zero]; rfl))
        subst hy; simp
      · have hsupp : (y : ReesA).val.support = {d} := by
          rw [hval, Polynomial.support_monomial d hy0]
        rw [hsupp, Finset.sum_singleton]
        congr 1
        apply Subtype.ext; apply Subtype.ext
        exact hval.symm
    · dsimp only at hx₁ hx₂ ⊢
      rw [map_add]
      have hlin : ∀ f g : ReesA,
          (∑ d ∈ (f + g).val.support, DirectSum.of (fun n => ↥(𝒜 n)) d
            (mkHom d ((f + g).val.coeff d) ((f + g).prop d))) =
          (∑ d ∈ f.val.support, DirectSum.of (fun n => ↥(𝒜 n)) d
            (mkHom d (f.val.coeff d) (f.prop d))) +
          (∑ d ∈ g.val.support, DirectSum.of (fun n => ↥(𝒜 n)) d
            (mkHom d (g.val.coeff d) (g.prop d))) := by
        intro f g
        apply DirectSum.ext
        intro k
        rw [DirectSum.add_apply]
        have hsum_eval : ∀ (h : ReesA),
            (∑ d ∈ h.val.support, DirectSum.of (fun n => ↥(𝒜 n)) d
              (mkHom d (h.val.coeff d) (h.prop d))) k =
            mkHom k (h.val.coeff k) (h.prop k) := by
          intro h
          rw [DFinsupp.finsetSum_apply]
          by_cases hk : k ∈ h.val.support
          · rw [Finset.sum_eq_single k]
            · exact DirectSum.of_eq_same _ _
            · intro b _ hbk; exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hbk)
            · intro hnk; exact (hnk hk).elim
          · rw [Finset.sum_eq_zero]
            · apply Subtype.ext; apply Subtype.ext
              have h0 : h.val.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
              simp [mkHom, h0]
            · intro b hb
              exact DirectSum.of_eq_of_ne _ _ _ fun hkb => hk (hkb ▸ hb)
        rw [hsum_eval (f + g), hsum_eval f, hsum_eval g]
        apply Subtype.ext; apply Subtype.ext
        change Polynomial.monomial k ((f.val + g.val).coeff k) =
          Polynomial.monomial k (f.val.coeff k) + Polynomial.monomial k (g.val.coeff k)
        rw [Polynomial.coeff_add, map_add]
      rw [hlin, hx₁, hx₂]

instance : GradedRing 𝒜 := ⟨⟩

/-- Degree-`0` ring isomorphism `𝒜 0 ≃+* R`. -/
def e0 : 𝒜 0 ≃+* R where
  toFun f := f.val.val.coeff 0
  invFun r := mkHom 0 r (memA_zero_deg r)
  left_inv f := by
    apply Subtype.ext; apply Subtype.ext
    exact (eq_mkHom_of_mem_𝒜 f.prop).symm
  right_inv r := by simp [mkHom]
  map_mul' f g := by
    change (f.val.val * g.val.val).coeff 0 = f.val.val.coeff 0 * g.val.val.coeff 0
    rw [Polynomial.mul_coeff_zero]
  map_add' f g := by
    change (f.val.val + g.val.val).coeff 0 = f.val.val.coeff 0 + g.val.val.coeff 0
    rw [Polynomial.coeff_add]

/-! ### Five homogeneous generators of `ReesA` over `𝒜 0` and properness -/

lemma memA_rx : memA 1 rx := by
  refine ⟨fun m hm => ?_, fun m hm => (hm (by simp [rx])).elim⟩
  have : m = Finsupp.single 0 1 := by
    rw [rx, MvPolynomial.X, MvPolynomial.coeff_monomial] at hm
    by_contra hne; exact hm (if_neg (Ne.symm hne))
  subst this; simp [totDeg]

lemma memA_ry : memA 1 ry := by
  refine ⟨fun m hm => ?_, fun m hm => (hm (by simp [ry])).elim⟩
  have : m = Finsupp.single 1 1 := by
    rw [ry, MvPolynomial.X, MvPolynomial.coeff_monomial] at hm
    by_contra hne; exact hm (if_neg (Ne.symm hne))
  subst this; simp [totDeg]

lemma memA_rz : memA 1 rz := by
  refine ⟨fun m hm => ?_, fun m hm => (hm (by simp [rz])).elim⟩
  have : m = Finsupp.single 2 1 := by
    rw [rz, MvPolynomial.X, MvPolynomial.coeff_monomial] at hm
    by_contra hne; exact hm (if_neg (Ne.symm hne))
  subst this; simp [totDeg]

lemma memA_rw_one : memA 1 rw_el :=
  ⟨fun _ h => (h (by simp [rw_el])).elim, fun _ _ => by omega⟩

lemma memA_rw_two : memA 2 rw_el :=
  ⟨fun _ h => (h (by simp [rw_el])).elim, fun _ _ => by omega⟩

def xT : ReesA := (mkHom 1 rx memA_rx).val
def yT : ReesA := (mkHom 1 ry memA_ry).val
def zT : ReesA := (mkHom 1 rz memA_rz).val
def wT : ReesA := (mkHom 1 rw_el memA_rw_one).val
def wT2 : ReesA := (mkHom 2 rw_el memA_rw_two).val

lemma xT_mem : xT ∈ 𝒜 1 := (mkHom 1 rx memA_rx).prop
lemma yT_mem : yT ∈ 𝒜 1 := (mkHom 1 ry memA_ry).prop
lemma zT_mem : zT ∈ 𝒜 1 := (mkHom 1 rz memA_rz).prop
lemma wT_mem : wT ∈ 𝒜 1 := (mkHom 1 rw_el memA_rw_one).prop
lemma wT2_mem : wT2 ∈ 𝒜 2 := (mkHom 2 rw_el memA_rw_two).prop

lemma adjoin_five_eq_top :
    Algebra.adjoin (𝒜 0) ({xT, yT, zT, wT, wT2} : Set ReesA) = ⊤ := by
  set B := Algebra.adjoin (𝒜 0) ({xT, yT, zT, wT, wT2} : Set ReesA)
  have hxT : xT ∈ B := Algebra.subset_adjoin (by simp)
  have hyT : yT ∈ B := Algebra.subset_adjoin (by simp)
  have hzT : zT ∈ B := Algebra.subset_adjoin (by simp)
  have hwT : wT ∈ B := Algebra.subset_adjoin (by simp)
  have hwT2 : wT2 ∈ B := Algebra.subset_adjoin (by simp)
  have hdeg0 : ∀ r : R, (mkHom 0 r (memA_zero_deg r) : ReesA) ∈ B := fun r =>
    Subalgebra.algebraMap_mem B (mkHom 0 r (memA_zero_deg r))
  have hmon_even : ∀ (d : ℕ) (m : Fin 3 →₀ ℕ) (c : ℂ) (hd : d ≤ totDeg m),
      (mkHom d ⟨MvPolynomial.monomial m c, 0⟩
        ⟨fun m' hm' => by
          rw [MvPolynomial.coeff_monomial] at hm'
          by_cases h : m = m'
          · subst h; exact hd
          · exact (hm' (if_neg h)).elim,
         fun _ h => (h (by simp)).elim⟩ : ReesA) ∈ B := by
    intro d
    induction d with
    | zero =>
      intro m c _
      exact hdeg0 _
    | succ d ih =>
      intro m c hd
      have hpos : 1 ≤ m 0 + m 1 + m 2 := by simp only [totDeg] at hd; omega
      have hsplit : ∃ i : Fin 3, 1 ≤ m i := by
        by_contra hall; push Not at hall
        have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; omega
      obtain ⟨i, hi⟩ := hsplit
      let m' : Fin 3 →₀ ℕ := m - Finsupp.single i 1
      have hm_eq : m = m' + Finsupp.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [m']; omega
        · simp [m', Finsupp.single_apply, Ne.symm hji]
      have hd' : d ≤ totDeg m' := by
        have htd := totDeg_add m' (Finsupp.single i 1)
        rw [← hm_eq] at htd
        have h1 : totDeg (Finsupp.single i 1) = 1 := by fin_cases i <;> simp [totDeg]
        omega
      have hm'_mem : memA d ⟨MvPolynomial.monomial m' c, 0⟩ :=
        ⟨fun m'' hm'' => by
          rw [MvPolynomial.coeff_monomial] at hm''
          by_cases h : m' = m''
          · subst h; exact hd'
          · exact (hm'' (if_neg h)).elim,
         fun _ h => (h (by simp)).elim⟩
      have hmul_mem : (mkHom d ⟨MvPolynomial.monomial m' c, 0⟩ hm'_mem : ReesA) *
          (![xT, yT, zT] i) ∈ B := by
        refine mul_mem (ih m' c hd') ?_
        fin_cases i
        · exact hxT
        · exact hyT
        · exact hzT
      convert hmul_mem using 1
      apply Subtype.ext
      change Polynomial.monomial (d + 1) ⟨MvPolynomial.monomial m c, 0⟩ =
        Polynomial.monomial d ⟨MvPolynomial.monomial m' c, 0⟩ *
          (![xT, yT, zT] i).val
      have hgi : (![xT, yT, zT] i).val = Polynomial.monomial 1 ⟨MvPolynomial.X i, 0⟩ := by
        fin_cases i <;> rfl
      rw [hgi, Polynomial.monomial_mul_monomial]
      congr 1
      apply QuadExt.ext
      · change MvPolynomial.monomial m c = MvPolynomial.monomial m' c * MvPolynomial.X i + 0 * 0 * P
        rw [mul_zero, zero_mul, add_zero, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
          ← hm_eq]
      · simp
  have hhom : ∀ (d : ℕ) (r : R) (hr : memA d r), (mkHom d r hr : ReesA) ∈ B := by
    intro d r hr
    have ha_sum : r.a = ∑ m ∈ r.a.support, MvPolynomial.monomial m (r.a.coeff m) :=
      MvPolynomial.as_sum r.a
    have hb_sum : r.b = ∑ m ∈ r.b.support, MvPolynomial.monomial m (r.b.coeff m) :=
      MvPolynomial.as_sum r.b
    have ha_mem : (mkHom d ⟨r.a, 0⟩ ⟨hr.1, fun _ h => (h (by simp)).elim⟩ : ReesA) ∈ B := by
      have heq : (mkHom d ⟨r.a, 0⟩ ⟨hr.1, fun _ h => (h (by simp)).elim⟩ : ReesA) =
          ∑ m ∈ r.a.support.attach,
            (mkHom d ⟨MvPolynomial.monomial m.1 (r.a.coeff m.1), 0⟩
              ⟨fun m' hm' => by
                rw [MvPolynomial.coeff_monomial] at hm'
                by_cases h : m.1 = m'
                · subst h; exact hr.1 m.1 (MvPolynomial.mem_support_iff.mp m.2)
                · exact (hm' (if_neg h)).elim,
               fun _ h => (h (by simp)).elim⟩ : ReesA) := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        change Polynomial.monomial d ⟨r.a, 0⟩ =
          ∑ m ∈ r.a.support.attach,
            Polynomial.monomial d (⟨MvPolynomial.monomial m.1 (r.a.coeff m.1), 0⟩ : R)
        rw [← map_sum]
        congr 1
        apply QuadExt.ext
        · rw [QuadExt.sum_a]; dsimp only
          rw [Finset.sum_attach (f := fun m => MvPolynomial.monomial m (r.a.coeff m))]
          exact ha_sum
        · rw [QuadExt.sum_b]; simp
      rw [heq]
      refine Subalgebra.sum_mem B fun m _ =>
        hmon_even d m.1 (r.a.coeff m.1) (hr.1 m.1 (MvPolynomial.mem_support_iff.mp m.2))
    have hb_mem : (mkHom d ⟨0, r.b⟩ ⟨fun _ h => (h (by simp)).elim, hr.2⟩ : ReesA) ∈ B := by
      rcases d with _ | _ | d'
      · exact hdeg0 _
      · have hprod : (mkHom 0 ⟨r.b, 0⟩ (memA_zero_deg _) : ReesA) * wT ∈ B :=
          mul_mem (hdeg0 _) hwT
        convert hprod using 1
        apply Subtype.ext
        change Polynomial.monomial 1 ⟨0, r.b⟩ =
          Polynomial.monomial 0 ⟨r.b, 0⟩ * Polynomial.monomial 1 rw_el
        rw [Polynomial.monomial_mul_monomial, zero_add]
        congr 1; apply QuadExt.ext <;> simp [rw_el]
      · have hr' : memA d' ⟨r.b, 0⟩ :=
          ⟨fun m hm => by have := hr.2 m hm; omega, fun _ h => (h (by simp)).elim⟩
        have heven : (mkHom d' ⟨r.b, 0⟩ hr' : ReesA) ∈ B := by
          have heq : (mkHom d' ⟨r.b, 0⟩ hr' : ReesA) =
              ∑ m ∈ r.b.support.attach,
                (mkHom d' ⟨MvPolynomial.monomial m.1 (r.b.coeff m.1), 0⟩
                  ⟨fun m' hm' => by
                    rw [MvPolynomial.coeff_monomial] at hm'
                    by_cases h : m.1 = m'
                    · subst h; exact hr'.1 m.1 (MvPolynomial.mem_support_iff.mp m.2)
                    · exact (hm' (if_neg h)).elim,
                   fun _ h => (h (by simp)).elim⟩ : ReesA) := by
            apply Subtype.ext
            rw [AddSubmonoidClass.coe_finsetSum]
            change Polynomial.monomial d' ⟨r.b, 0⟩ =
              ∑ m ∈ r.b.support.attach,
                Polynomial.monomial d' (⟨MvPolynomial.monomial m.1 (r.b.coeff m.1), 0⟩ : R)
            rw [← map_sum]; congr 1
            apply QuadExt.ext
            · rw [QuadExt.sum_a]; dsimp only
              rw [Finset.sum_attach (f := fun m => MvPolynomial.monomial m (r.b.coeff m))]
              exact hb_sum
            · rw [QuadExt.sum_b]; simp
          rw [heq]
          exact Subalgebra.sum_mem B fun m _ =>
            hmon_even d' m.1 (r.b.coeff m.1) (hr'.1 m.1 (MvPolynomial.mem_support_iff.mp m.2))
        have hprod : (mkHom d' ⟨r.b, 0⟩ hr' : ReesA) * wT2 ∈ B := mul_mem heven hwT2
        convert hprod using 1
        apply Subtype.ext
        change Polynomial.monomial (d' + 2) ⟨0, r.b⟩ =
          Polynomial.monomial d' ⟨r.b, 0⟩ * Polynomial.monomial 2 rw_el
        rw [Polynomial.monomial_mul_monomial]
        congr 1; apply QuadExt.ext <;> simp [rw_el]
    have hr_split : (mkHom d r hr : ReesA) =
        (mkHom d ⟨r.a, 0⟩ ⟨hr.1, fun _ h => (h (by simp)).elim⟩ : ReesA) +
        (mkHom d ⟨0, r.b⟩ ⟨fun _ h => (h (by simp)).elim, hr.2⟩ : ReesA) := by
      apply Subtype.ext
      change Polynomial.monomial d r =
        Polynomial.monomial d ⟨r.a, 0⟩ + Polynomial.monomial d ⟨0, r.b⟩
      rw [← map_add]; congr 1; apply QuadExt.ext <;> simp
    rw [hr_split]
    exact add_mem ha_mem hb_mem
  rw [eq_top_iff]
  intro f _
  have hf_sum : f = ∑ d ∈ f.val.support, (mkHom d (f.val.coeff d) (f.prop d) : ReesA) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change f.val = ∑ d ∈ f.val.support, Polynomial.monomial d (f.val.coeff d)
    exact Polynomial.as_sum_support f.val
  rw [hf_sum]
  exact Subalgebra.sum_mem B fun d _ => hhom d (f.val.coeff d) (f.prop d)

instance : Algebra.FiniteType (𝒜 0) ReesA := by
  let gens : Finset ReesA := {xT, yT, zT, wT, wT2}
  refine ⟨⟨gens, ?_⟩⟩
  simpa [gens] using adjoin_five_eq_top

/-- The resolution morphism `π : Proj 𝒜 ⟶ Spec R`. -/
def π : Proj 𝒜 ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom e0.symm.toRingHom)

lemma isProper_π : IsProper π := by
  haveI : IsIso (CommRingCat.ofHom e0.symm.toRingHom) :=
    (e0.symm.toCommRingCatIso.isIso_hom)
  haveI : IsIso (Spec.map (CommRingCat.ofHom e0.symm.toRingHom)) := inferInstance
  unfold π
  infer_instance

/-- The three chart generators `xT, yT, zT` and affine open cover `U_0, U_1, U_2` of `Proj 𝒜`. -/
def gen : Fin 3 → ReesA := ![xT, yT, zT]

lemma gen_mem (i : Fin 3) : gen i ∈ 𝒜 1 := by
  fin_cases i
  · exact xT_mem
  · exact yT_mem
  · exact zT_mem

def U (i : Fin 3) : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (gen i)

lemma isAffineOpen_U (i : Fin 3) : IsAffineOpen (U i) :=
  Proj.isAffineOpen_basicOpen 𝒜 (gen i) (gen_mem i) Nat.one_pos

lemma basicOpen_add_le (f g : ReesA) :
    Proj.basicOpen 𝒜 (f + g) ≤ Proj.basicOpen 𝒜 f ⊔ Proj.basicOpen 𝒜 g := by
  intro x hx
  simp only [Proj.mem_basicOpen, TopologicalSpace.Opens.mem_sup] at hx ⊢
  by_contra h; push Not at h
  exact hx (x.asHomogeneousIdeal.toIdeal.add_mem h.1 h.2)

lemma wT_sq_eq : wT ^ 2 =
    (mkHom 0 (rx ^ 2) (memA_zero_deg _) : ReesA) * xT ^ 2 +
    (mkHom 0 (ry ^ 2) (memA_zero_deg _) : ReesA) * yT ^ 2 +
    (mkHom 0 (rz ^ 2) (memA_zero_deg _) : ReesA) * zT ^ 2 := by
  apply Subtype.ext
  change (Polynomial.monomial 1 rw_el) ^ 2 =
    Polynomial.monomial 0 (rx ^ 2) * (Polynomial.monomial 1 rx) ^ 2 +
    Polynomial.monomial 0 (ry ^ 2) * (Polynomial.monomial 1 ry) ^ 2 +
    Polynomial.monomial 0 (rz ^ 2) * (Polynomial.monomial 1 rz) ^ 2
  simp only [Polynomial.monomial_pow, Polynomial.monomial_mul_monomial, one_mul, zero_add,
    ← map_add]
  congr 1
  rw [rw_el_sq]; ring

lemma wT2_sq_eq : wT2 ^ 2 = xT ^ 4 + yT ^ 4 + zT ^ 4 := by
  apply Subtype.ext
  change (Polynomial.monomial 2 rw_el) ^ 2 =
    (Polynomial.monomial 1 rx) ^ 4 + (Polynomial.monomial 1 ry) ^ 4 +
      (Polynomial.monomial 1 rz) ^ 4
  simp only [Polynomial.monomial_pow, one_mul, ← map_add]
  congr 1
  exact rw_el_sq

lemma iSup_U_eq_top : ⨆ i : Fin 3, U i = ⊤ := by
  let g5 : Fin 5 → ReesA := ![xT, yT, zT, wT, wT2]
  have h5_deg : ∀ j : Fin 5, ∃ n, g5 j ∈ 𝒜 n := fun j => by
    fin_cases j
    · exact ⟨1, xT_mem⟩
    · exact ⟨1, yT_mem⟩
    · exact ⟨1, zT_mem⟩
    · exact ⟨1, wT_mem⟩
    · exact ⟨2, wT2_mem⟩
  have h5_range : Set.range g5 = ({xT, yT, zT, wT, wT2} : Set ReesA) := by
    ext a
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp [g5]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  have h5_top : ⨆ j : Fin 5, Proj.basicOpen 𝒜 (g5 j) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' 𝒜 g5 h5_deg (by rw [h5_range]; exact adjoin_five_eq_top)
  rw [eq_top_iff, ← h5_top]
  refine iSup_le fun j => ?_
  fin_cases j
  · exact le_iSup U 0
  · exact le_iSup U 1
  · exact le_iSup U 2
  · change Proj.basicOpen 𝒜 wT ≤ ⨆ i, U i
    rw [← Proj.basicOpen_pow 𝒜 wT 2 (by omega), wT_sq_eq]
    refine (basicOpen_add_le _ _).trans (sup_le ((basicOpen_add_le _ _).trans (sup_le ?_ ?_)) ?_)
    · exact ((Proj.basicOpen_mono 𝒜 _ _ ⟨_, mul_comm _ _⟩).trans_eq
        (Proj.basicOpen_pow 𝒜 xT 2 (by omega))).trans (le_iSup U 0)
    · exact ((Proj.basicOpen_mono 𝒜 _ _ ⟨_, mul_comm _ _⟩).trans_eq
        (Proj.basicOpen_pow 𝒜 yT 2 (by omega))).trans (le_iSup U 1)
    · exact ((Proj.basicOpen_mono 𝒜 _ _ ⟨_, mul_comm _ _⟩).trans_eq
        (Proj.basicOpen_pow 𝒜 zT 2 (by omega))).trans (le_iSup U 2)
  · change Proj.basicOpen 𝒜 wT2 ≤ ⨆ i, U i
    rw [← Proj.basicOpen_pow 𝒜 wT2 2 (by omega), wT2_sq_eq]
    refine (basicOpen_add_le _ _).trans (sup_le ((basicOpen_add_le _ _).trans (sup_le ?_ ?_)) ?_)
    · exact (Proj.basicOpen_pow 𝒜 xT 4 (by omega)).le.trans (le_iSup U 0)
    · exact (Proj.basicOpen_pow 𝒜 yT 4 (by omega)).le.trans (le_iSup U 1)
    · exact (Proj.basicOpen_pow 𝒜 zT 4 (by omega)).le.trans (le_iSup U 2)

/-! ### Laurent ring `Q_L` and universal embedding `toLaurent` -/

abbrev Laurent := AddMonoidAlgebra ℂ (Fin 3 → ℤ)

def Lx (i : Fin 3) : Laurent := AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1
def LxInv (i : Fin 3) : Laurent := AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1

lemma Lx_mul_LxInv (i : Fin 3) : Lx i * LxInv i = 1 := by
  simp only [Lx, LxInv, AddMonoidAlgebra.single_mul_single, mul_one, ← Pi.single_add,
    add_neg_cancel, Pi.single_zero]
  rfl

lemma isUnit_Lx (i : Fin 3) : IsUnit (Lx i) :=
  isUnit_iff_exists_inv.mpr ⟨LxInv i, Lx_mul_LxInv i⟩

def P_L : Laurent := Lx 0 ^ 4 + Lx 1 ^ 4 + Lx 2 ^ 4
abbrev Q_L := QuadExt Laurent P_L

lemma Q_L_ext_coeff {u v : Q_L}
    (ha : ∀ e, u.a.coeff e = v.a.coeff e) (hb : ∀ e, u.b.coeff e = v.b.coeff e) : u = v :=
  QuadExt.ext (AddMonoidAlgebra.ext (Finsupp.ext ha)) (AddMonoidAlgebra.ext (Finsupp.ext hb))

def S_to_L : S →ₐ[ℂ] Laurent := MvPolynomial.aeval Lx

lemma Lx_pow (i : Fin 3) (n : ℕ) :
    Lx i ^ n = AddMonoidAlgebra.single (Pi.single i (n : ℤ)) 1 := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, ih, Lx, AddMonoidAlgebra.single_mul_single, mul_one, ← Pi.single_add,
      Nat.cast_succ]

lemma S_to_L_monomial' (m : Fin 3 →₀ ℕ) (c : ℂ) :
    S_to_L (MvPolynomial.monomial m c) = AddMonoidAlgebra.single (fun i => (m i : ℤ)) c := by
  unfold S_to_L
  rw [MvPolynomial.aeval_monomial]
  have hprod : m.prod (fun i n => Lx i ^ n) =
      AddMonoidAlgebra.single (fun i => (m i : ℤ)) (1 : ℂ) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Lx_pow, Lx_pow, Lx_pow,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, mul_one]
    congr 1; ext i; fin_cases i <;> simp
  rw [hprod]
  change (AddMonoidAlgebra.single 0 c : Laurent) * AddMonoidAlgebra.single _ 1 = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma S_to_L_coeff (s : S) (e : Fin 3 → ℤ) :
    (S_to_L s).coeff e =
      if ∀ i, 0 ≤ e i then s.coeff (Finsupp.equivFunOnFinite.symm fun i => (e i).toNat) else 0 := by
  conv_lhs => rw [MvPolynomial.as_sum s]
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  simp only [S_to_L_monomial', AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with he
  · let m0 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (e i).toNat
    have hm0 : (fun i => (m0 i : ℤ)) = e := by
      ext i; exact Int.toNat_of_nonneg (he i)
    by_cases hsupp : m0 ∈ s.support
    · rw [Finset.sum_eq_single m0]
      · rw [if_pos hm0]
      · intro m _ hm
        rw [if_neg]
        intro hme; apply hm; ext i
        exact Int.ofNat.inj (congr_fun (hme.trans hm0.symm) i)
      · intro hn; exact (hn hsupp).elim
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hsupp).symm
      · intro m hm
        rw [if_neg]
        intro hme; apply hsupp
        have : m = m0 := by
          ext i; exact Int.ofNat.inj (congr_fun (hme.trans hm0.symm) i)
        exact this ▸ hm
  · rw [Finset.sum_eq_zero]
    intro m _
    rw [if_neg]
    intro hme
    apply he; intro i; rw [← hme]; exact Int.natCast_nonneg (m i)

lemma S_to_L_injective : Function.Injective S_to_L := by
  intro s₁ s₂ h
  ext m
  have he := congr_arg (fun p : Laurent => p.coeff (fun i => (m i : ℤ))) h
  rw [S_to_L_coeff, S_to_L_coeff, if_pos (fun i => Int.natCast_nonneg (m i)),
    if_pos (fun i => Int.natCast_nonneg (m i))] at he
  have hm : (Finsupp.equivFunOnFinite.symm fun i => ((m i : ℤ)).toNat) = m := by
    ext i; simp
  rwa [hm] at he

lemma mem_range_S_to_L {p : Laurent} (hp : ∀ e, p.coeff e ≠ 0 → ∀ i, 0 ≤ e i) :
    ∃ s : S, S_to_L s = p := by
  refine ⟨∑ e ∈ p.coeff.support,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (e i).toNat) (p.coeff e), ?_⟩
  apply AddMonoidAlgebra.ext
  ext e
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  simp only [S_to_L_monomial', AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hmem : e ∈ p.coeff.support
  · rw [Finset.sum_eq_single e]
    · have h0 : (fun i => (((e i).toNat : ℕ) : ℤ)) = e := by
        ext i; exact Int.toNat_of_nonneg (hp e (Finsupp.mem_support_iff.mp hmem) i)
      exact if_pos h0
    · intro e' he' hne
      rw [if_neg]
      intro heq; apply hne; ext i
      have hi : ((e' i).toNat : ℤ) = e i := congr_fun heq i
      rw [Int.toNat_of_nonneg (hp e' (Finsupp.mem_support_iff.mp he') i)] at hi
      exact hi
    · intro hn; exact (hn hmem).elim
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem]
    intro e' he'
    rw [if_neg]
    intro heq
    have h0 : e' = e := by
      ext i
      have hi : ((e' i).toNat : ℤ) = e i := congr_fun heq i
      rw [Int.toNat_of_nonneg (hp e' (Finsupp.mem_support_iff.mp he') i)] at hi
      exact hi
    exact hmem (h0 ▸ he')

def R_to_QL : R →+* Q_L :=
  QuadExt.map S_to_L.toRingHom (by simp [S_to_L, P, P_L])

lemma R_to_QL_injective : Function.Injective R_to_QL :=
  QuadExt.map_injective S_to_L.toRingHom _ S_to_L_injective

lemma mem_range_R_to_QL {u : Q_L}
    (ha : ∀ e, u.a.coeff e ≠ 0 → ∀ i, 0 ≤ e i)
    (hb : ∀ e, u.b.coeff e ≠ 0 → ∀ i, 0 ≤ e i) :
    ∃ r : R, R_to_QL r = u := by
  obtain ⟨sa, hsa⟩ := mem_range_S_to_L ha
  obtain ⟨sb, hsb⟩ := mem_range_S_to_L hb
  exact ⟨⟨sa, sb⟩, QuadExt.ext hsa hsb⟩

/-- Evaluation of `ReesA ⊆ R[T]` at `T = 1`, composed with `R →+* Q_L`. -/
def evalOne : ReesA →+* R := (Polynomial.evalRingHom (1 : R)).comp ReesA.subtype
def reesToQL : ReesA →+* Q_L := R_to_QL.comp evalOne

lemma evalOne_of_mem_𝒜 {d : ℕ} {f : ReesA} (hf : f ∈ 𝒜 d) :
    evalOne f = f.val.coeff d := by
  change Polynomial.eval 1 f.val = f.val.coeff d
  conv_lhs => rw [eq_mkHom_of_mem_𝒜 hf]
  rw [Polynomial.eval_monomial, one_pow, mul_one]

lemma reesToQL_gen (i : Fin 3) : reesToQL (gen i) = QuadExt.ofA P_L (Lx i) := by
  have h1 : evalOne (gen i) = ⟨MvPolynomial.X i, 0⟩ := by
    rw [evalOne_of_mem_𝒜 (gen_mem i)]
    fin_cases i <;> simp [gen, xT, yT, zT, mkHom, rx, ry, rz]
  change R_to_QL (evalOne (gen i)) = QuadExt.ofA P_L (Lx i)
  rw [h1]
  apply QuadExt.ext <;> simp [R_to_QL, S_to_L]

/-- Product `∏ i ∈ s, gen i` in `ReesA` for a finset `s : Finset (Fin 3)`. -/
def prodGen (s : Finset (Fin 3)) : ReesA := ∏ i ∈ s, gen i

lemma prodGen_mem (s : Finset (Fin 3)) : prodGen s ∈ 𝒜 s.card := by
  induction s using Finset.induction_on with
  | empty => simpa [prodGen] using SetLike.one_mem_graded 𝒜
  | insert i s hi ih =>
    rw [prodGen, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_comm]
    exact SetLike.mul_mem_graded (gen_mem i) ih

lemma reesToQL_prodGen (s : Finset (Fin 3)) :
    reesToQL (prodGen s) = QuadExt.ofA P_L (∏ i ∈ s, Lx i) := by
  simp only [prodGen, map_prod, reesToQL_gen]

lemma isUnit_reesToQL_prodGen (s : Finset (Fin 3)) : IsUnit (reesToQL (prodGen s)) := by
  rw [reesToQL_prodGen]
  have hprod : IsUnit (∏ i ∈ s, Lx i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.prod_insert hj]; exact (isUnit_Lx j).mul ih
  exact hprod.map (QuadExt.ofA P_L)

lemma basicOpen_prodGen {s : Finset (Fin 3)} (hs : s.Nonempty) :
    Proj.basicOpen 𝒜 (prodGen s) = ⨅ i ∈ s, U i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp [prodGen, U]
  | cons i s hi hs ih =>
    rw [prodGen, Finset.prod_cons, Proj.basicOpen_mul, ← prodGen, ih]
    apply le_antisymm
    · refine le_iInf fun j => le_iInf fun hj => ?_
      rcases Finset.mem_cons.mp hj with rfl | hjs
      · exact inf_le_left
      · exact inf_le_right.trans (biInf_le U hjs)
    · refine le_inf (biInf_le U (Finset.mem_cons_self i s)) ?_
      exact le_iInf fun j => le_iInf fun hj => biInf_le U (Finset.mem_cons_of_mem hj)

/-- Universal embedding `Away 𝒜 f →+* Q_L` for any `f` whose `reesToQL` image is a unit. -/
def toLaurent (f : ReesA) (hf : IsUnit (reesToQL f)) :
    HomogeneousLocalization.Away 𝒜 f →+* Q_L :=
  (IsLocalization.Away.lift f hf).comp
    (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))

@[simp] lemma e0_symm_toRingHom_apply (r : R) : e0 (e0.symm.toRingHom r) = r :=
  e0.apply_symm_apply r

lemma toLaurent_mk {f : ReesA} {d : ℕ} (hfd : f ∈ 𝒜 d) (hf : IsUnit (reesToQL f))
    (n : ℕ) (a : ReesA) (ha : a ∈ 𝒜 (n * d)) :
    toLaurent f hf (HomogeneousLocalization.Away.mk 𝒜 hfd n a ha) * (reesToQL f) ^ n =
      reesToQL a := by
  have hfn : f ^ n ∈ Submonoid.powers f := ⟨n, rfl⟩
  change IsLocalization.Away.lift f hf (Localization.mk a ⟨f ^ n, hfn⟩) * (reesToQL f) ^ n =
    reesToQL a
  have hlift : (reesToQL f) ^ n =
      IsLocalization.Away.lift f hf (algebraMap ReesA (Localization.Away f) (f ^ n)) := by
    rw [IsLocalization.Away.lift_eq (S := Localization.Away f) f hf (f ^ n), map_pow]
  rw [Localization.mk_eq_mk', hlift, ← map_mul, mul_comm]
  rw [show algebraMap ReesA (Localization.Away f) (f ^ n) *
      IsLocalization.mk' (Localization.Away f) a ⟨f ^ n, hfn⟩ =
      algebraMap ReesA (Localization.Away f) a from
    IsLocalization.mk'_spec' (Localization.Away f) a ⟨f ^ n, hfn⟩]
  exact IsLocalization.Away.lift_eq (S := Localization.Away f) f hf a

lemma toLaurent_injective {f : ReesA} {d : ℕ} (hfd : f ∈ 𝒜 d) (hf : IsUnit (reesToQL f)) :
    Function.Injective (toLaurent f hf) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hfd z
  have ha' : a ∈ 𝒜 (n * d) := by simpa [smul_eq_mul] using ha
  have h0 : reesToQL a = 0 := by
    rw [← toLaurent_mk hfd hf n a ha', hz, zero_mul]
  have ha0 : evalOne a = 0 := R_to_QL_injective (by rwa [map_zero])
  have hcoeff : a.val.coeff (n * d) = 0 := by rwa [← evalOne_of_mem_𝒜 ha']
  have ha_zero : a = 0 := Subtype.ext (by rw [eq_mkHom_of_mem_𝒜 ha', hcoeff, map_zero]; rfl)
  apply HomogeneousLocalization.mk_eq_zero_of_num
  exact Subtype.ext ha_zero

lemma toLaurent_fromZeroRingHom (f : ReesA) (hf : IsUnit (reesToQL f)) (x : 𝒜 0) :
    toLaurent f hf (HomogeneousLocalization.fromZeroRingHom 𝒜 _ x) = R_to_QL (e0 x) := by
  change IsLocalization.Away.lift f hf (Localization.mk x.val 1) = R_to_QL (e0 x)
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
  change R_to_QL (evalOne x.val) = R_to_QL (e0 x)
  rw [evalOne_of_mem_𝒜 x.prop]; rfl

lemma toLaurent_awayMap {f g x : ReesA} {d e : ℕ}
    (hfd : f ∈ 𝒜 d) (hge : g ∈ 𝒜 e) (hx : x = f * g)
    (hf : IsUnit (reesToQL f)) (hxu : IsUnit (reesToQL x))
    (z : HomogeneousLocalization.Away 𝒜 f) :
    toLaurent x hxu (HomogeneousLocalization.awayMap 𝒜 hge hx z) = toLaurent f hf z := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hfd z
  have ha' : a ∈ 𝒜 (n * d) := by simpa [smul_eq_mul] using ha
  have hag : a * g ^ n ∈ 𝒜 (n * (d + e)) := by
    rw [mul_add]
    exact SetLike.mul_mem_graded ha' (by simpa [smul_eq_mul] using SetLike.pow_mem_graded n hge)
  have hmul : toLaurent x hxu (HomogeneousLocalization.awayMap 𝒜 hge hx
      (HomogeneousLocalization.Away.mk 𝒜 hfd n a ha)) * (reesToQL x) ^ n =
      toLaurent f hf (HomogeneousLocalization.Away.mk 𝒜 hfd n a ha) * (reesToQL x) ^ n := by
    rw [HomogeneousLocalization.awayMap_mk]
    have h1 := toLaurent_mk (hx ▸ SetLike.mul_mem_graded hfd hge) hxu n (a * g ^ n) hag
    rw [h1, map_mul, map_pow, hx, map_mul, mul_pow, ← mul_assoc, toLaurent_mk hfd hf n a ha']
  exact ((hxu.pow n).mul_left_inj).mp hmul

/-- Exponent predicate characterizing the image of `Away 𝒜 (prodGen s)` inside `Q_L`. -/
def inChart (s : Finset (Fin 3)) (u : Q_L) : Prop :=
  (∀ e : Fin 3 → ℤ, u.a.coeff e ≠ 0 → 0 ≤ e 0 + e 1 + e 2 ∧ ∀ j, j ∉ s → 0 ≤ e j) ∧
  (∀ e : Fin 3 → ℤ, u.b.coeff e ≠ 0 → -2 ≤ e 0 + e 1 + e 2 ∧ ∀ j, j ∉ s → 0 ≤ e j)

lemma prod_Lx_pow (s : Finset (Fin 3)) (n : ℕ) :
    (∏ i ∈ s, Lx i) ^ n =
      AddMonoidAlgebra.single (fun i => if i ∈ s then (n : ℤ) else 0) 1 := by
  have h1 : ∏ i ∈ s, Lx i = AddMonoidAlgebra.single (fun i => if i ∈ s then (1 : ℤ) else 0) 1 := by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, ih, Lx, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; ext i
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij]
  rw [h1]
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; ext i; by_cases his : i ∈ s <;> simp [his]

lemma mul_single_coeff (p : Laurent) (v : Fin 3 → ℤ) (e : Fin 3 → ℤ) :
    (p * AddMonoidAlgebra.single v (1 : ℂ)).coeff e = p.coeff (e - v) := by
  have hp : p = ∑ x ∈ p.coeff.support, AddMonoidAlgebra.single x (p.coeff x) := by
    apply AddMonoidAlgebra.ext
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single]
    exact (Finsupp.sum_single p.coeff).symm
  conv_lhs => rw [hp]
  rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  simp only [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hmem : e - v ∈ p.coeff.support
  · rw [Finset.sum_eq_single (e - v)]
    · simp
    · intro x _ hne; rw [if_neg]; intro heq; apply hne; exact eq_sub_of_add_eq heq
    · intro hn; exact (hn hmem).elim
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem]
    intro x hx; rw [if_neg]; intro heq
    exact hmem (eq_sub_of_add_eq heq ▸ hx)

lemma toLaurent_mem_inChart {s : Finset (Fin 3)}
    (z : HomogeneousLocalization.Away 𝒜 (prodGen s)) :
    inChart s (toLaurent (prodGen s) (isUnit_reesToQL_prodGen s) z) := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 (prodGen_mem s) z
  have ha' : a ∈ 𝒜 (n * s.card) := by simpa [smul_eq_mul] using ha
  set u := toLaurent (prodGen s) (isUnit_reesToQL_prodGen s)
      (HomogeneousLocalization.Away.mk 𝒜 (prodGen_mem s) n a ha)
  have hmul : u * (reesToQL (prodGen s)) ^ n = R_to_QL (a.val.coeff (n * s.card)) := by
    rw [toLaurent_mk (prodGen_mem s) (isUnit_reesToQL_prodGen s) n a ha']
    change R_to_QL (evalOne a) = _
    rw [evalOne_of_mem_𝒜 ha']
  have hr : memA (n * s.card) (a.val.coeff (n * s.card)) := a.prop (n * s.card)
  let r := a.val.coeff (n * s.card)
  let v : Fin 3 → ℤ := fun i => if i ∈ s then (n : ℤ) else 0
  have hv_sum : v 0 + v 1 + v 2 = (n * s.card : ℕ) := by
    have : ∑ i : Fin 3, v i = (n * s.card : ℕ) := by
      simp only [v, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
      push_cast; ring
    simpa [Fin.sum_univ_three] using this
  have hpow : (reesToQL (prodGen s)) ^ n = QuadExt.ofA P_L (AddMonoidAlgebra.single v 1) := by
    rw [reesToQL_prodGen, ← map_pow, prod_Lx_pow]
  rw [hpow] at hmul
  have ha_eq : u.a * AddMonoidAlgebra.single v 1 = S_to_L r.a := by
    have := congr_arg QuadExt.a hmul
    simpa [r, R_to_QL] using this
  have hb_eq : u.b * AddMonoidAlgebra.single v 1 = S_to_L r.b := by
    have := congr_arg QuadExt.b hmul
    simpa [r, R_to_QL] using this
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · have he' : (S_to_L r.a).coeff (e + v) = u.a.coeff e := by
      rw [← ha_eq, mul_single_coeff, add_sub_cancel_right]
    rw [S_to_L_coeff] at he'
    split_ifs at he' with hnn
    · have hcoeff : r.a.coeff (Finsupp.equivFunOnFinite.symm fun i => (e i + v i).toNat) ≠ 0 :=
        he'.symm ▸ he
      have hdeg := hr.1 _ hcoeff
      have hsum : (totDeg (Finsupp.equivFunOnFinite.symm fun i => (e i + v i).toNat) : ℤ) =
          (e 0 + e 1 + e 2) + (v 0 + v 1 + v 2) := by
        change (((e 0 + v 0).toNat + (e 1 + v 1).toNat + (e 2 + v 2).toNat : ℕ) : ℤ) = _
        have hnn' : ∀ i, 0 ≤ e i + v i := hnn
        push_cast
        rw [Int.toNat_of_nonneg (hnn' 0), Int.toNat_of_nonneg (hnn' 1),
          Int.toNat_of_nonneg (hnn' 2)]
        ring
      refine ⟨by omega, fun j hj => ?_⟩
      have := hnn j; simp [v, hj] at this; exact this
    · exact (he he'.symm).elim
  · have he' : (S_to_L r.b).coeff (e + v) = u.b.coeff e := by
      rw [← hb_eq, mul_single_coeff, add_sub_cancel_right]
    rw [S_to_L_coeff] at he'
    split_ifs at he' with hnn
    · have hcoeff : r.b.coeff (Finsupp.equivFunOnFinite.symm fun i => (e i + v i).toNat) ≠ 0 :=
        he'.symm ▸ he
      have hdeg := hr.2 _ hcoeff
      have hsum : (totDeg (Finsupp.equivFunOnFinite.symm fun i => (e i + v i).toNat) : ℤ) =
          (e 0 + e 1 + e 2) + (v 0 + v 1 + v 2) := by
        change (((e 0 + v 0).toNat + (e 1 + v 1).toNat + (e 2 + v 2).toNat : ℕ) : ℤ) = _
        have hnn' : ∀ i, 0 ≤ e i + v i := hnn
        push_cast
        rw [Int.toNat_of_nonneg (hnn' 0), Int.toNat_of_nonneg (hnn' 1),
          Int.toNat_of_nonneg (hnn' 2)]
        ring
      refine ⟨by omega, fun j hj => ?_⟩
      have := hnn j; simp [v, hj] at this; exact this
    · exact (he he'.symm).elim

lemma exists_of_inChart {s : Finset (Fin 3)} {u : Q_L} (hu : inChart s u) :
    ∃ z : HomogeneousLocalization.Away 𝒜 (prodGen s),
      toLaurent (prodGen s) (isUnit_reesToQL_prodGen s) z = u := by
  let supp := u.a.coeff.support ∪ u.b.coeff.support
  let n : ℕ := supp.sup fun e => (e 0).natAbs + (e 1).natAbs + (e 2).natAbs
  let v : Fin 3 → ℤ := fun i => if i ∈ s then (n : ℤ) else 0
  have hv_sum : v 0 + v 1 + v 2 = (n * s.card : ℕ) := by
    have : ∑ i : Fin 3, v i = (n * s.card : ℕ) := by
      simp only [v, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
      push_cast; ring
    simpa [Fin.sum_univ_three] using this
  have hpow : (reesToQL (prodGen s)) ^ n = QuadExt.ofA P_L (AddMonoidAlgebra.single v 1) := by
    rw [reesToQL_prodGen, ← map_pow, prod_Lx_pow]
  let u' : Q_L := u * (reesToQL (prodGen s)) ^ n
  have hu'_a : ∀ e, u'.a.coeff e = u.a.coeff (e - v) := fun e => by
    have h1 : u'.a = u.a * AddMonoidAlgebra.single v 1 := by
      dsimp [u']; rw [hpow]; simp
    rw [h1, mul_single_coeff]
  have hu'_b : ∀ e, u'.b.coeff e = u.b.coeff (e - v) := fun e => by
    have h1 : u'.b = u.b * AddMonoidAlgebra.single v 1 := by
      dsimp [u']; rw [hpow]; simp
    rw [h1, mul_single_coeff]
  have hnn_a : ∀ e, u'.a.coeff e ≠ 0 → ∀ i, 0 ≤ e i := by
    intro e he i
    rw [hu'_a] at he
    by_cases his : i ∈ s
    · have hmem : e - v ∈ supp := Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr he)
      have hle : ((e - v) 0).natAbs + ((e - v) 1).natAbs + ((e - v) 2).natAbs ≤ n :=
        Finset.le_sup (f := fun x : Fin 3 → ℤ => (x 0).natAbs + (x 1).natAbs + (x 2).natAbs) hmem
      have hi_le : ((e - v) i).natAbs ≤ n := by
        have h0 : ((e - v) 0).natAbs ≤ n := by omega
        have h1 : ((e - v) 1).natAbs ≤ n := by omega
        have h2 : ((e - v) 2).natAbs ≤ n := by omega
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      have hvi : v i = (n : ℤ) := by simp [v, his]
      have hsub : (e - v) i = e i - (n : ℤ) := by simp [hvi]
      rw [hsub] at hi_le; omega
    · have h0 := (hu.1 (e - v) he).2 i his
      have hvi : v i = 0 := by simp [v, his]
      simp [hvi] at h0; exact h0
  have hnn_b : ∀ e, u'.b.coeff e ≠ 0 → ∀ i, 0 ≤ e i := by
    intro e he i
    rw [hu'_b] at he
    by_cases his : i ∈ s
    · have hmem : e - v ∈ supp := Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr he)
      have hle : ((e - v) 0).natAbs + ((e - v) 1).natAbs + ((e - v) 2).natAbs ≤ n :=
        Finset.le_sup (f := fun x : Fin 3 → ℤ => (x 0).natAbs + (x 1).natAbs + (x 2).natAbs) hmem
      have hi_le : ((e - v) i).natAbs ≤ n := by
        have h0 : ((e - v) 0).natAbs ≤ n := by omega
        have h1 : ((e - v) 1).natAbs ≤ n := by omega
        have h2 : ((e - v) 2).natAbs ≤ n := by omega
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      have hvi : v i = (n : ℤ) := by simp [v, his]
      have hsub : (e - v) i = e i - (n : ℤ) := by simp [hvi]
      rw [hsub] at hi_le; omega
    · have h0 := (hu.2 (e - v) he).2 i his
      have hvi : v i = 0 := by simp [v, his]
      simp [hvi] at h0; exact h0
  obtain ⟨r, hr⟩ := mem_range_R_to_QL hnn_a hnn_b
  have hmemA : memA (n * s.card) r := by
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · let e : Fin 3 → ℤ := fun i => (m i : ℤ)
      have he : u'.a.coeff e ≠ 0 := by
        have h1 : (S_to_L r.a).coeff e = r.a.coeff m := by
          rw [S_to_L_coeff, if_pos (fun i => Int.natCast_nonneg (m i))]
          congr 1; ext i; simp [e]
        have h2 : (S_to_L r.a).coeff e = u'.a.coeff e :=
          congr_arg (fun p : Laurent => p.coeff e) (congr_arg QuadExt.a hr)
        rw [← h2, h1]; exact hm
      rw [hu'_a] at he
      have hsum := (hu.1 (e - v) he).1
      have : (totDeg m : ℤ) = (e 0 - v 0) + (e 1 - v 1) + (e 2 - v 2) + (v 0 + v 1 + v 2) := by
        simp [totDeg, e]; ring
      simp only [Pi.sub_apply] at hsum; omega
    · let e : Fin 3 → ℤ := fun i => (m i : ℤ)
      have he : u'.b.coeff e ≠ 0 := by
        have h1 : (S_to_L r.b).coeff e = r.b.coeff m := by
          rw [S_to_L_coeff, if_pos (fun i => Int.natCast_nonneg (m i))]
          congr 1; ext i; simp [e]
        have h2 : (S_to_L r.b).coeff e = u'.b.coeff e :=
          congr_arg (fun p : Laurent => p.coeff e) (congr_arg QuadExt.b hr)
        rw [← h2, h1]; exact hm
      rw [hu'_b] at he
      have hsum := (hu.2 (e - v) he).1
      have : (totDeg m : ℤ) = (e 0 - v 0) + (e 1 - v 1) + (e 2 - v 2) + (v 0 + v 1 + v 2) := by
        simp [totDeg, e]; ring
      simp only [Pi.sub_apply] at hsum; omega
  let a := mkHom (n * s.card) r hmemA
  refine ⟨HomogeneousLocalization.Away.mk 𝒜 (prodGen_mem s) n a.val a.prop, ?_⟩
  apply ((isUnit_reesToQL_prodGen s).pow n).mul_left_inj.mp
  rw [toLaurent_mk (prodGen_mem s) (isUnit_reesToQL_prodGen s) n a.val a.prop]
  change R_to_QL (evalOne a.val) = u'
  rw [evalOne_of_mem_𝒜 a.prop]
  simpa [a, mkHom] using hr

/-! ### Linking `Γ(Proj 𝒜, ⨅ i ∈ s, U i)` with `Q_L` -/

/-- The canonical embedding `Γ(Proj 𝒜, V) →+* Q_L` when `V = Proj.basicOpen 𝒜 (prodGen s)`. -/
def secToQL (s : Finset (Fin 3)) (hs : s.Nonempty) (V : (Proj 𝒜).Opens)
    (hV : V = Proj.basicOpen 𝒜 (prodGen s)) :
    Γ(Proj 𝒜, V) →+* Q_L :=
  (toLaurent (prodGen s) (isUnit_reesToQL_prodGen s)).comp <|
    ((Proj 𝒜).presheaf.map (eqToHom hV.symm).op ≫
      (Proj.basicOpenIsoAway 𝒜 (prodGen s) (prodGen_mem s) hs.card_pos).inv).hom

lemma secToQL_injective (s : Finset (Fin 3)) (hs : s.Nonempty) (V : (Proj 𝒜).Opens)
    (hV : V = Proj.basicOpen 𝒜 (prodGen s)) :
    Function.Injective (secToQL s hs V hV) := by
  unfold secToQL
  refine (toLaurent_injective (prodGen_mem s) (isUnit_reesToQL_prodGen s)).comp ?_
  let iso : Γ(Proj 𝒜, V) ≅ CommRingCat.of (HomogeneousLocalization.Away 𝒜 (prodGen s)) :=
    (Proj 𝒜).presheaf.mapIso (eqToIso hV.symm).op ≪≫
      (Proj.basicOpenIsoAway 𝒜 (prodGen s) (prodGen_mem s) hs.card_pos).symm
  exact (ConcreteCategory.bijective_of_isIso iso.hom).1

lemma secToQL_mem_inChart (s : Finset (Fin 3)) (hs : s.Nonempty) (V : (Proj 𝒜).Opens)
    (hV : V = Proj.basicOpen 𝒜 (prodGen s)) (t : Γ(Proj 𝒜, V)) :
    inChart s (secToQL s hs V hV t) :=
  toLaurent_mem_inChart _

lemma exists_sec_of_inChart (s : Finset (Fin 3)) (hs : s.Nonempty) (V : (Proj 𝒜).Opens)
    (hV : V = Proj.basicOpen 𝒜 (prodGen s)) {u : Q_L} (hu : inChart s u) :
    ∃ t : Γ(Proj 𝒜, V), secToQL s hs V hV t = u := by
  obtain ⟨z, hz⟩ := exists_of_inChart hu
  let iso := (Proj 𝒜).presheaf.mapIso (eqToIso hV.symm).op ≪≫
    (Proj.basicOpenIsoAway 𝒜 (prodGen s) (prodGen_mem s) hs.card_pos).symm
  refine ⟨iso.inv.hom z, ?_⟩
  unfold secToQL
  have hcancel : iso.hom.hom (iso.inv.hom z) = z := by
    change (iso.inv ≫ iso.hom).hom z = z
    rw [iso.inv_hom_id]; rfl
  change toLaurent (prodGen s) (isUnit_reesToQL_prodGen s) (iso.hom.hom (iso.inv.hom z)) = u
  rw [hcancel, hz]

lemma secToQL_res {s₁ s₂ : Finset (Fin 3)} (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    (hsub : s₁ ⊆ s₂) {V₁ V₂ : (Proj 𝒜).Opens}
    (hV₁ : V₁ = Proj.basicOpen 𝒜 (prodGen s₁))
    (hV₂ : V₂ = Proj.basicOpen 𝒜 (prodGen s₂))
    (hle : V₂ ≤ V₁) (t : Γ(Proj 𝒜, V₁)) :
    secToQL s₂ hs₂ V₂ hV₂ (((Proj 𝒜).presheaf.map (homOfLE hle).op).hom t) =
      secToQL s₁ hs₁ V₁ hV₁ t := by
  have hprod_eq : prodGen s₂ = prodGen s₁ * prodGen (s₂ \ s₁) := by
    simp only [prodGen]
    exact (Finset.prod_sdiff hsub).symm.trans (mul_comm _ _)
  let iso₁ := Proj.basicOpenIsoAway 𝒜 (prodGen s₁) (prodGen_mem s₁) hs₁.card_pos
  let iso₂ := Proj.basicOpenIsoAway 𝒜 (prodGen s₂) (prodGen_mem s₂) hs₂.card_pos
  let z : HomogeneousLocalization.Away 𝒜 (prodGen s₁) :=
    ((Proj 𝒜).presheaf.map (eqToHom hV₁.symm).op ≫ iso₁.inv).hom t
  have ht : ((Proj 𝒜).presheaf.map (eqToHom hV₁.symm).op).hom t = iso₁.hom.hom z := by
    dsimp only [z]
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
    change _ = (iso₁.inv ≫ iso₁.hom).hom _
    rw [iso₁.inv_hom_id]; rfl
  have hcomm : CommRingCat.ofHom
        (HomogeneousLocalization.awayMap 𝒜 (prodGen_mem (s₂ \ s₁)) hprod_eq) ≫
      iso₂.hom = iso₁.hom ≫ (Proj 𝒜).presheaf.map
        (homOfLE (Proj.basicOpen_mono 𝒜 _ _ ⟨_, hprod_eq⟩)).op :=
    Proj.awayMap_awayToSection 𝒜 (prodGen_mem (s₂ \ s₁)) hprod_eq
  have hmap_eq : (Proj 𝒜).presheaf.map (homOfLE hle).op ≫
      (Proj 𝒜).presheaf.map (eqToHom hV₂.symm).op =
      (Proj 𝒜).presheaf.map (eqToHom hV₁.symm).op ≫
        (Proj 𝒜).presheaf.map (homOfLE (Proj.basicOpen_mono 𝒜 _ _ ⟨_, hprod_eq⟩)).op := by
    rw [← Functor.map_comp, ← Functor.map_comp]; rfl
  have hz₂ : ((Proj 𝒜).presheaf.map (homOfLE hle).op ≫
      (Proj 𝒜).presheaf.map (eqToHom hV₂.symm).op ≫ iso₂.inv).hom t =
      HomogeneousLocalization.awayMap 𝒜 (prodGen_mem (s₂ \ s₁)) hprod_eq z := by
    have hstep : ((Proj 𝒜).presheaf.map (homOfLE hle).op ≫
        (Proj 𝒜).presheaf.map (eqToHom hV₂.symm).op).hom t =
        iso₂.hom.hom (HomogeneousLocalization.awayMap 𝒜 (prodGen_mem (s₂ \ s₁)) hprod_eq z) := by
      rw [hmap_eq, CommRingCat.hom_comp, RingHom.comp_apply, ht]
      change (iso₁.hom ≫ (Proj 𝒜).presheaf.map
          (homOfLE (Proj.basicOpen_mono 𝒜 _ _ ⟨_, hprod_eq⟩)).op).hom z = _
      rw [← hcomm]; rfl
    rw [← Category.assoc, CommRingCat.hom_comp, RingHom.comp_apply, hstep]
    change (iso₂.hom ≫ iso₂.inv).hom _ = _
    rw [iso₂.hom_inv_id]; rfl
  unfold secToQL
  change toLaurent (prodGen s₂) (isUnit_reesToQL_prodGen s₂)
      (((Proj 𝒜).presheaf.map (homOfLE hle).op ≫
        (Proj 𝒜).presheaf.map (eqToHom hV₂.symm).op ≫ iso₂.inv).hom t) =
    toLaurent (prodGen s₁) (isUnit_reesToQL_prodGen s₁) z
  rw [hz₂]
  exact toLaurent_awayMap (prodGen_mem s₁) (prodGen_mem (s₂ \ s₁)) hprod_eq
    (isUnit_reesToQL_prodGen s₁) (isUnit_reesToQL_prodGen s₂) z

lemma U_eq_basicOpen_singleton (i : Fin 3) : U i = Proj.basicOpen 𝒜 (prodGen {i}) := by
  simp [U, prodGen]

lemma π_appTop_res_away_comp (i : Fin 3) :
    π.appTop ≫ (Proj 𝒜).presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op ≫
      (Proj 𝒜).presheaf.map (eqToHom (U_eq_basicOpen_singleton i).symm).op ≫
      (Proj.basicOpenIsoAway 𝒜 (prodGen {i}) (prodGen_mem {i}) (by simp)).inv =
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫
      CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (prodGen {i}))).comp
          e0.symm.toRingHom) := by
  have hpos : 0 < ({i} : Finset (Fin 3)).card := by simp
  let ψ : R →+* HomogeneousLocalization.Away 𝒜 (prodGen {i}) :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (prodGen {i}))).comp
      e0.symm.toRingHom
  let isoSpec := Proj.basicOpenIsoSpec 𝒜 (prodGen {i}) (prodGen_mem {i}) hpos
  let isoAway := Proj.basicOpenIsoAway 𝒜 (prodGen {i}) (prodGen_mem {i}) hpos
  let isoΓ := Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (prodGen {i})))
  have hcomp : (Proj.basicOpen 𝒜 (prodGen {i})).ι ≫ π =
      isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ) := by
    have h1 : Proj.awayι 𝒜 (prodGen {i}) (prodGen_mem {i}) hpos ≫ π =
        Spec.map (CommRingCat.ofHom ψ) := by
      unfold π
      rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
      rfl
    rw [← h1]
    dsimp only [Proj.awayι, isoSpec]
    rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have happ := congr_arg Scheme.Hom.appTop hcomp
  simp only [Scheme.Hom.comp_appTop] at happ
  have hspec : (Spec.map (CommRingCat.ofHom ψ)).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom ψ ≫ isoΓ.inv := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv isoΓ).mpr (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ))
  have hι : (Proj.basicOpen 𝒜 (prodGen {i})).ι.appTop =
      (Proj 𝒜).presheaf.map (homOfLE (le_top : Proj.basicOpen 𝒜 (prodGen {i}) ≤ ⊤)).op ≫
        (Proj.basicOpen 𝒜 (prodGen {i})).topIso.inv := by
    refine (Scheme.Opens.ι_appTop _).trans ?_
    refine Eq.trans ?_ (congr_arg (_ ≫ ·) (Scheme.Opens.topIso_inv _).symm)
    refine Eq.trans ?_ ((Proj 𝒜).presheaf.map_comp _ _)
    exact congr_arg (Proj 𝒜).presheaf.map (Subsingleton.elim _ _)
  have hspec_top : isoSpec.hom.appTop =
      isoΓ.hom ≫ isoAway.hom ≫ (Proj.basicOpen 𝒜 (prodGen {i})).topIso.inv := by
    dsimp only [isoSpec, isoAway, isoΓ]
    rw [Scheme.Hom.appTop, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec_app_top,
      Proj.basicOpenIsoAway_hom]
  rw [hι, hspec, hspec_top] at happ
  have happ2 : π.appTop ≫
      (Proj 𝒜).presheaf.map (homOfLE (le_top : Proj.basicOpen 𝒜 (prodGen {i}) ≤ ⊤)).op =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom ψ ≫ isoAway.hom := by
    apply (cancel_mono (Proj.basicOpen 𝒜 (prodGen {i})).topIso.inv).mp
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using happ
  have hres_eq : (Proj 𝒜).presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op ≫
      (Proj 𝒜).presheaf.map (eqToHom (U_eq_basicOpen_singleton i).symm).op =
      (Proj 𝒜).presheaf.map (homOfLE (le_top : Proj.basicOpen 𝒜 (prodGen {i}) ≤ ⊤)).op :=
    ((Proj 𝒜).presheaf.map_comp _ _).symm.trans
      (congr_arg (Proj 𝒜).presheaf.map (Subsingleton.elim _ _))
  calc π.appTop ≫ (Proj 𝒜).presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op ≫
        (Proj 𝒜).presheaf.map (eqToHom (U_eq_basicOpen_singleton i).symm).op ≫ isoAway.inv
      = π.appTop ≫ ((Proj 𝒜).presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op ≫
          (Proj 𝒜).presheaf.map (eqToHom (U_eq_basicOpen_singleton i).symm).op) ≫ isoAway.inv := by
        rw [Category.assoc ((Proj 𝒜).presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op)]
    _ = (π.appTop ≫
          (Proj 𝒜).presheaf.map (homOfLE (le_top : Proj.basicOpen 𝒜 (prodGen {i}) ≤ ⊤)).op) ≫
          isoAway.inv := by
        rw [hres_eq, Category.assoc]
    _ = ((Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom ψ ≫ isoAway.hom) ≫
          isoAway.inv := by
        rw [happ2]
    _ = (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom ψ := by
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma secToQL_π_app_top (i : Fin 3) (s : Γ(Spec (CommRingCat.of R), ⊤)) :
    secToQL {i} (Finset.singleton_nonempty i) (U i) (U_eq_basicOpen_singleton i)
      (((Proj 𝒜).presheaf.map (homOfLE le_top).op).hom ((π.app ⊤).hom s)) =
      R_to_QL ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom s) := by
  let ψ : R →+* HomogeneousLocalization.Away 𝒜 (prodGen {i}) :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (prodGen {i}))).comp
      e0.symm.toRingHom
  let isoAway := Proj.basicOpenIsoAway 𝒜 (prodGen {i}) (prodGen_mem {i}) (by simp)
  have heval := congr_arg
    (fun f => toLaurent (prodGen {i}) (isUnit_reesToQL_prodGen {i}) (f.hom s))
    (π_appTop_res_away_comp i)
  change toLaurent (prodGen {i}) (isUnit_reesToQL_prodGen {i})
      ((π.appTop ≫ (Proj 𝒜).presheaf.map (homOfLE le_top).op ≫
        (Proj 𝒜).presheaf.map (eqToHom (U_eq_basicOpen_singleton i).symm).op ≫ isoAway.inv).hom s) =
    R_to_QL ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom s)
  rw [heval]
  dsimp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, ψ]
  rw [toLaurent_fromZeroRingHom]
  simp

lemma bijective_π_app_top : Function.Bijective (π.app ⊤).hom := by
  constructor
  · intro s₁ s₂ hs
    have h0 := congr_arg
      (fun t => secToQL {0} (Finset.singleton_nonempty 0) (U 0) (U_eq_basicOpen_singleton 0)
        (((Proj 𝒜).presheaf.map (homOfLE le_top).op).hom t)) hs
    rw [secToQL_π_app_top, secToQL_π_app_top] at h0
    have h1 := R_to_QL_injective h0
    have h2 := congr_arg (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom h1
    change ((Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ (Scheme.ΓSpecIso _).inv).hom s₁ =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ (Scheme.ΓSpecIso _).inv).hom s₂ at h2
    rw [Iso.hom_inv_id] at h2
    exact h2
  · intro t
    let u : Fin 3 → Q_L := fun i =>
      secToQL {i} (Finset.singleton_nonempty i) (U i) (U_eq_basicOpen_singleton i)
        (((Proj 𝒜).presheaf.map (homOfLE le_top).op).hom t)
    have hu_eq : ∀ i j : Fin 3, u i = u j := by
      intro i j
      have hij : U i ⊓ U j = Proj.basicOpen 𝒜 (prodGen {i, j}) := by
        rw [basicOpen_prodGen (by simp)]
        apply le_antisymm
        · refine le_iInf fun k => le_iInf fun hk => ?_
          rcases Finset.mem_insert.mp hk with rfl | hkj
          · exact inf_le_left
          · rw [Finset.mem_singleton.mp hkj]; exact inf_le_right
        · exact le_inf (biInf_le U (by simp)) (biInf_le U (by simp))
      have h1 := secToQL_res (s₁ := {i}) (s₂ := {i, j}) (by simp) (by simp)
        (by simp) (U_eq_basicOpen_singleton i) hij inf_le_left
        (((Proj 𝒜).presheaf.map (homOfLE le_top).op).hom t)
      have h2 := secToQL_res (s₁ := {j}) (s₂ := {i, j}) (by simp) (by simp)
        (by simp) (U_eq_basicOpen_singleton j) hij inf_le_right
        (((Proj 𝒜).presheaf.map (homOfLE le_top).op).hom t)
      change u i = u j
      dsimp only [u]
      rw [← h1, ← h2]
      have hres : ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left (a := U i) (b := U j))).op).hom
            (((Proj 𝒜).presheaf.map (homOfLE (le_top (a := U i))).op).hom t) =
          ((Proj 𝒜).presheaf.map (homOfLE (inf_le_right (a := U i) (b := U j))).op).hom
            (((Proj 𝒜).presheaf.map (homOfLE (le_top (a := U j))).op).hom t) := by
        have hL : (Proj 𝒜).presheaf.map (homOfLE (le_top (a := U i))).op ≫
            (Proj 𝒜).presheaf.map (homOfLE (inf_le_left (a := U i) (b := U j))).op =
            (Proj 𝒜).presheaf.map (homOfLE (le_top (a := U i ⊓ U j))).op :=
          ((Proj 𝒜).presheaf.map_comp _ _).symm.trans
            (congr_arg (Proj 𝒜).presheaf.map (Subsingleton.elim _ _))
        have hR : (Proj 𝒜).presheaf.map (homOfLE (le_top (a := U j))).op ≫
            (Proj 𝒜).presheaf.map (homOfLE (inf_le_right (a := U i) (b := U j))).op =
            (Proj 𝒜).presheaf.map (homOfLE (le_top (a := U i ⊓ U j))).op :=
          ((Proj 𝒜).presheaf.map_comp _ _).symm.trans
            (congr_arg (Proj 𝒜).presheaf.map (Subsingleton.elim _ _))
        exact congr_arg (fun f => f.hom t) (hL.trans hR.symm)
      rw [hres]
    have hc0 : inChart {0} (u 0) :=
      secToQL_mem_inChart {0} (Finset.singleton_nonempty 0) (U 0) (U_eq_basicOpen_singleton 0) _
    have hc1 : inChart {1} (u 0) := by
      rw [hu_eq 0 1]
      exact secToQL_mem_inChart {1} (Finset.singleton_nonempty 1) (U 1)
        (U_eq_basicOpen_singleton 1) _
    have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
    have h10 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
    have h20 : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
    have hnn_a : ∀ e, (u 0).a.coeff e ≠ 0 → ∀ i : Fin 3, 0 ≤ e i := by
      intro e he i
      fin_cases i
      · exact (hc1.1 e he).2 0 h01
      · exact (hc0.1 e he).2 1 h10
      · exact (hc0.1 e he).2 2 h20
    have hnn_b : ∀ e, (u 0).b.coeff e ≠ 0 → ∀ i : Fin 3, 0 ≤ e i := by
      intro e he i
      fin_cases i
      · exact (hc1.2 e he).2 0 h01
      · exact (hc0.2 e he).2 1 h10
      · exact (hc0.2 e he).2 2 h20
    obtain ⟨r, hr⟩ := mem_range_R_to_QL hnn_a hnn_b
    let s : Γ(Spec (CommRingCat.of R), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r
    refine ⟨s, ?_⟩
    refine (Proj 𝒜).sheaf.eq_of_locally_eq' U ⊤ (fun i => homOfLE le_top)
      iSup_U_eq_top.ge ((π.app ⊤).hom s) t fun i => ?_
    apply secToQL_injective {i} (Finset.singleton_nonempty i) (U i) (U_eq_basicOpen_singleton i)
    change secToQL {i} (Finset.singleton_nonempty i) (U i) (U_eq_basicOpen_singleton i)
        (((Proj 𝒜).presheaf.map (homOfLE le_top).op).hom ((π.app ⊤).hom s)) = u i
    rw [secToQL_π_app_top, ← hu_eq 0 i, ← hr]
    congr 1
    change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Scheme.ΓSpecIso _).hom).hom r = r
    rw [Iso.inv_hom_id]; rfl

/-! ### Ordered Čech cohomology vanishing `CechVanishes U q` for all `q : ℕ` -/

def imgSet {q : ℕ} (σ : Fin (q + 1) ↪o Fin 3) : Finset (Fin 3) :=
  Finset.univ.image σ

lemma imgSet_nonempty {q : ℕ} (σ : Fin (q + 1) ↪o Fin 3) : (imgSet σ).Nonempty :=
  ⟨σ 0, Finset.mem_image_of_mem σ (Finset.mem_univ 0)⟩

lemma cechOpen_eq_basicOpen {q : ℕ} (σ : Fin (q + 1) ↪o Fin 3) :
    OMA.S_mo_321341.cechOpen U σ = Proj.basicOpen 𝒜 (prodGen (imgSet σ)) := by
  rw [basicOpen_prodGen (imgSet_nonempty σ)]
  apply le_antisymm
  · refine le_iInf fun i => le_iInf fun hi => ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact iInf_le (fun j => U (σ j)) k
  · refine le_iInf fun k => biInf_le U (Finset.mem_image_of_mem σ (Finset.mem_univ k))

def embCech {q : ℕ} (σ : Fin (q + 1) ↪o Fin 3) : Γ(Proj 𝒜, OMA.S_mo_321341.cechOpen U σ) →+* Q_L :=
  secToQL (imgSet σ) (imgSet_nonempty σ) (OMA.S_mo_321341.cechOpen U σ) (cechOpen_eq_basicOpen σ)

lemma map_cechDiff {Y : Scheme.{0}} {m q : ℕ} (U : Fin m → Y.Opens)
    {B : Type} [CommRing B] (c : OMA.S_mo_321341.CechCochain U q) (τ : Fin (q + 2) ↪o Fin m)
    (f : Γ(Y, OMA.S_mo_321341.cechOpen U τ) →+* B) :
    f (OMA.S_mo_321341.cechDiff U q c τ) =
      ∑ r : Fin (q + 2), ((-1 : ℤ) ^ (r : ℕ)) •
        f (((Y.presheaf.map (homOfLE (show OMA.S_mo_321341.cechOpen U τ ≤
          OMA.S_mo_321341.cechOpen U ((Fin.succAboveOrderEmb r).trans τ) from
          le_iInf fun k => iInf_le (fun j => U (τ j)) (r.succAbove k))).op).hom)
          (c ((Fin.succAboveOrderEmb r).trans τ))) :=
  (map_sum f _ _).trans (Finset.sum_congr rfl fun _ _ => map_zsmul f _ _)

lemma embCech_cechDiff {q : ℕ} (c : OMA.S_mo_321341.CechCochain U q) (τ : Fin (q + 2) ↪o Fin 3) :
    embCech τ (OMA.S_mo_321341.cechDiff U q c τ) =
      ∑ r : Fin (q + 2), ((-1 : ℤ) ^ (r : ℕ)) •
        embCech ((Fin.succAboveOrderEmb r).trans τ) (c ((Fin.succAboveOrderEmb r).trans τ)) := by
  rw [map_cechDiff]
  refine Finset.sum_congr rfl fun r _ => congr_arg _ ?_
  have hsub : imgSet ((Fin.succAboveOrderEmb r).trans τ) ⊆ imgSet τ := by
    intro i hi
    simp only [imgSet, Finset.mem_image, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨k, rfl⟩
    exact ⟨r.succAbove k, rfl⟩
  dsimp only [embCech]
  exact secToQL_res (imgSet_nonempty _) (imgSet_nonempty _) hsub
    (cechOpen_eq_basicOpen _) (cechOpen_eq_basicOpen _) _ _

/-- Monomial filter on `Q_L` keeping only exponents `e` satisfying predicate `P`. -/
def filterQL (P : (Fin 3 → ℤ) → Prop) (u : Q_L) : Q_L :=
  ⟨AddMonoidAlgebra.ofCoeff (Finsupp.filter P u.a.coeff),
   AddMonoidAlgebra.ofCoeff (Finsupp.filter P u.b.coeff)⟩

@[simp] lemma filterQL_a (P : (Fin 3 → ℤ) → Prop) (u : Q_L) (e : Fin 3 → ℤ) :
    (filterQL P u).a.coeff e = if P e then u.a.coeff e else 0 := by
  simp [filterQL, Finsupp.filter_apply]

@[simp] lemma filterQL_b (P : (Fin 3 → ℤ) → Prop) (u : Q_L) (e : Fin 3 → ℤ) :
    (filterQL P u).b.coeff e = if P e then u.b.coeff e else 0 := by
  simp [filterQL, Finsupp.filter_apply]

/-- Canonical order embeddings into `Fin 3`. -/
def emb01 : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono ![0, 1] (by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
def emb02 : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono ![0, 2] (by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
def emb12 : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono ![1, 2] (by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
def emb012 : Fin 3 ↪o Fin 3 := RelEmbedding.refl (· ≤ ·)

@[simp] lemma emb01_apply (k : Fin 2) : emb01 k = ![0, 1] k := rfl
@[simp] lemma emb02_apply (k : Fin 2) : emb02 k = ![0, 2] k := rfl
@[simp] lemma emb12_apply (k : Fin 2) : emb12 k = ![1, 2] k := rfl

lemma emb2_cases (σ : Fin 2 ↪o Fin 3) : σ = emb01 ∨ σ = emb02 ∨ σ = emb12 := by
  have hlt : σ 0 < σ 1 := σ.strictMono (by decide : (0 : Fin 2) < 1)
  have h0 := (σ 0).isLt; have h1 := (σ 1).isLt
  have hval : (σ 0 : ℕ) < (σ 1 : ℕ) := hlt
  have hcases : ((σ 0 : ℕ) = 0 ∧ (σ 1 : ℕ) = 1) ∨ ((σ 0 : ℕ) = 0 ∧ (σ 1 : ℕ) = 2) ∨
      ((σ 0 : ℕ) = 1 ∧ (σ 1 : ℕ) = 2) := by omega
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left; ext k; fin_cases k <;> simp [ha, hb]
  · right; left; ext k; fin_cases k <;> simp [ha, hb]
  · right; right; ext k; fin_cases k <;> simp [ha, hb]

lemma emb3_eq (σ : Fin 3 ↪o Fin 3) : σ = emb012 := by
  have h01 : (σ 0 : ℕ) < (σ 1 : ℕ) := σ.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : (σ 1 : ℕ) < (σ 2 : ℕ) := σ.strictMono (by decide : (1 : Fin 3) < 2)
  have h2 := (σ 2).isLt
  ext k; fin_cases k <;> simp [emb012] <;> omega

lemma cechVanishes_U : ∀ q : ℕ, OMA.S_mo_321341.CechVanishes U q := by
  intro q
  rcases q with _ | _ | q'
  · -- `q = 0`: `Ȟ^1(U, 𝒪) = 0`
    intro c hc
    set u01 : Q_L := embCech emb01 (c emb01)
    set u02 : Q_L := embCech emb02 (c emb02)
    set u12 : Q_L := embCech emb12 (c emb12)
    have hcocycle : u12 - u02 + u01 = 0 := by
      have h0 := congr_arg (embCech emb012) (congr_fun hc emb012)
      rw [embCech_cechDiff, Pi.zero_apply, map_zero, Fin.sum_univ_three] at h0
      have hf0 : (Fin.succAboveOrderEmb (0 : Fin 3)).trans emb012 = emb12 := by
        ext k; fin_cases k <;> decide
      have hf1 : (Fin.succAboveOrderEmb (1 : Fin 3)).trans emb012 = emb02 := by
        ext k; fin_cases k <;> decide
      have hf2 : (Fin.succAboveOrderEmb (2 : Fin 3)).trans emb012 = emb01 := by
        ext k; fin_cases k <;> decide
      rw [hf0, hf1, hf2] at h0
      simpa [u01, u02, u12, sub_eq_add_neg] using h0
    have hc01 : inChart {0, 1} u01 := by
      have h : inChart (imgSet emb01) u01 := secToQL_mem_inChart (imgSet emb01)
        (imgSet_nonempty emb01) (OMA.S_mo_321341.cechOpen U emb01)
        (cechOpen_eq_basicOpen emb01) (c emb01)
      have himg : imgSet emb01 = {0, 1} := by ext i; fin_cases i <;> decide
      rwa [himg] at h
    have hc02 : inChart {0, 2} u02 := by
      have h : inChart (imgSet emb02) u02 := secToQL_mem_inChart (imgSet emb02)
        (imgSet_nonempty emb02) (OMA.S_mo_321341.cechOpen U emb02)
        (cechOpen_eq_basicOpen emb02) (c emb02)
      have himg : imgSet emb02 = {0, 2} := by ext i; fin_cases i <;> decide
      rwa [himg] at h
    have hc12 : inChart {1, 2} u12 := by
      have h : inChart (imgSet emb12) u12 := secToQL_mem_inChart (imgSet emb12)
        (imgSet_nonempty emb12) (OMA.S_mo_321341.cechOpen U emb12)
        (cechOpen_eq_basicOpen emb12) (c emb12)
      have himg : imgSet emb12 = {1, 2} := by ext i; fin_cases i <;> decide
      rwa [himg] at h
    have hneg_a : ∀ e, e 0 < 0 → u01.a.coeff e = u02.a.coeff e := by
      intro e he
      have hu12 : u12.a.coeff e = 0 := by
        by_contra hne; have := (hc12.1 e hne).2 0 (by decide); omega
      have hsum := congr_arg (fun u : Q_L => u.a.coeff e) hcocycle
      simp only [QuadExt.add_a, QuadExt.sub_a, QuadExt.zero_a, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.coe_add, Finsupp.coe_sub,
        Finsupp.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hu12, zero_sub] at hsum
      exact eq_of_sub_eq_zero (by linear_combination hsum)
    have hneg_b : ∀ e, e 0 < 0 → u01.b.coeff e = u02.b.coeff e := by
      intro e he
      have hu12 : u12.b.coeff e = 0 := by
        by_contra hne; have := (hc12.2 e hne).2 0 (by decide); omega
      have hsum := congr_arg (fun u : Q_L => u.b.coeff e) hcocycle
      simp only [QuadExt.add_b, QuadExt.sub_b, QuadExt.zero_b, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.coe_add, Finsupp.coe_sub,
        Finsupp.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hu12, zero_sub] at hsum
      exact eq_of_sub_eq_zero (by linear_combination hsum)
    let b0_ql : Q_L := -filterQL (fun e => e 0 < 0) u01
    let b1_ql : Q_L := filterQL (fun e => 0 ≤ e 0) u01
    let b2_ql : Q_L := filterQL (fun e => 0 ≤ e 0) u02
    have hb0_in : inChart {0} b0_ql := by
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · simp only [b0_ql, QuadExt.neg_a, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply,
          neg_ne_zero, filterQL_a] at he
        split_ifs at he with hlt
        · refine ⟨(hc01.1 e he).1, fun j hj => ?_⟩
          fin_cases j
          · exact (hj (by simp)).elim
          · exact (hc02.1 e (hneg_a e hlt ▸ he)).2 1 (by decide)
          · exact (hc01.1 e he).2 2 (by decide)
        · exact (he rfl).elim
      · simp only [b0_ql, QuadExt.neg_b, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply,
          neg_ne_zero, filterQL_b] at he
        split_ifs at he with hlt
        · refine ⟨(hc01.2 e he).1, fun j hj => ?_⟩
          fin_cases j
          · exact (hj (by simp)).elim
          · exact (hc02.2 e (hneg_b e hlt ▸ he)).2 1 (by decide)
          · exact (hc01.2 e he).2 2 (by decide)
        · exact (he rfl).elim
    have hb1_in : inChart {1} b1_ql := by
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · simp only [b1_ql, filterQL_a] at he
        split_ifs at he with hge
        · refine ⟨(hc01.1 e he).1, fun j hj => ?_⟩
          fin_cases j
          · exact hge
          · exact (hj (by simp)).elim
          · exact (hc01.1 e he).2 2 (by decide)
        · exact (he rfl).elim
      · simp only [b1_ql, filterQL_b] at he
        split_ifs at he with hge
        · refine ⟨(hc01.2 e he).1, fun j hj => ?_⟩
          fin_cases j
          · exact hge
          · exact (hj (by simp)).elim
          · exact (hc01.2 e he).2 2 (by decide)
        · exact (he rfl).elim
    have hb2_in : inChart {2} b2_ql := by
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · simp only [b2_ql, filterQL_a] at he
        split_ifs at he with hge
        · refine ⟨(hc02.1 e he).1, fun j hj => ?_⟩
          fin_cases j
          · exact hge
          · exact (hc02.1 e he).2 1 (by decide)
          · exact (hj (by simp)).elim
        · exact (he rfl).elim
      · simp only [b2_ql, filterQL_b] at he
        split_ifs at he with hge
        · refine ⟨(hc02.2 e he).1, fun j hj => ?_⟩
          fin_cases j
          · exact hge
          · exact (hc02.2 e he).2 1 (by decide)
          · exact (hj (by simp)).elim
        · exact (he rfl).elim
    have hb_ql_in : ∀ σ : Fin 1 ↪o Fin 3, inChart (imgSet σ) (![b0_ql, b1_ql, b2_ql] (σ 0)) := by
      intro σ
      have himg : imgSet σ = {σ 0} := by
        ext i; simp only [imgSet, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩; rw [Fin.eq_zero k]
        · rintro rfl; exact ⟨0, rfl⟩
      rw [himg]
      by_cases h0 : σ 0 = 0
      · rw [h0]; exact hb0_in
      · by_cases h1 : σ 0 = 1
        · rw [h1]; exact hb1_in
        · have h2 : σ 0 = 2 := by
            have := (σ 0).isLt; ext; omega
          rw [h2]; exact hb2_in
    choose b hb using fun σ : Fin 1 ↪o Fin 3 =>
      exists_sec_of_inChart (imgSet σ) (imgSet_nonempty σ) (OMA.S_mo_321341.cechOpen U σ)
        (cechOpen_eq_basicOpen σ) (hb_ql_in σ)
    refine ⟨b, ?_⟩
    funext τ
    apply secToQL_injective (imgSet τ) (imgSet_nonempty τ)
      (OMA.S_mo_321341.cechOpen U τ) (cechOpen_eq_basicOpen τ)
    change embCech τ (OMA.S_mo_321341.cechDiff U 0 b τ) = embCech τ (c τ)
    rw [embCech_cechDiff, Fin.sum_univ_two]
    have h0 : embCech ((Fin.succAboveOrderEmb (0 : Fin 2)).trans τ)
        (b ((Fin.succAboveOrderEmb (0 : Fin 2)).trans τ)) =
        ![b0_ql, b1_ql, b2_ql] (τ 1) := hb _
    have h1 : embCech ((Fin.succAboveOrderEmb (1 : Fin 2)).trans τ)
        (b ((Fin.succAboveOrderEmb (1 : Fin 2)).trans τ)) =
        ![b0_ql, b1_ql, b2_ql] (τ 0) := hb _
    rw [h0, h1]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
    rcases emb2_cases τ with rfl | rfl | rfl
    · change b1_ql + -b0_ql = u01
      apply Q_L_ext_coeff <;> intro e <;>
        simp only [b0_ql, b1_ql, QuadExt.add_a, QuadExt.add_b, QuadExt.neg_a, QuadExt.neg_b,
          AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, Finsupp.coe_add,
          Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, filterQL_a, filterQL_b, neg_neg] <;>
        by_cases h : 0 ≤ e 0 <;> simp [h, not_lt.mpr, lt_of_not_ge]
    · change b2_ql + -b0_ql = u02
      apply Q_L_ext_coeff <;> intro e
      · simp only [b0_ql, b2_ql, QuadExt.add_a, QuadExt.neg_a, AddMonoidAlgebra.coeff_add,
          AddMonoidAlgebra.coeff_neg, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply,
          Pi.neg_apply, filterQL_a, neg_neg]
        by_cases h : 0 ≤ e 0
        · simp [h, not_lt.mpr h]
        · have hlt : e 0 < 0 := lt_of_not_ge h
          simp [h, hlt, hneg_a e hlt]
      · simp only [b0_ql, b2_ql, QuadExt.add_b, QuadExt.neg_b, AddMonoidAlgebra.coeff_add,
          AddMonoidAlgebra.coeff_neg, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply,
          Pi.neg_apply, filterQL_b, neg_neg]
        by_cases h : 0 ≤ e 0
        · simp [h, not_lt.mpr h]
        · have hlt : e 0 < 0 := lt_of_not_ge h
          simp [h, hlt, hneg_b e hlt]
    · change b2_ql + -b1_ql = u12
      apply Q_L_ext_coeff <;> intro e
      · have hsum := congr_arg (fun u : Q_L => u.a.coeff e) hcocycle
        simp only [QuadExt.add_a, QuadExt.sub_a, QuadExt.zero_a, AddMonoidAlgebra.coeff_add,
          AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.coe_add,
          Finsupp.coe_sub, Finsupp.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hsum
        simp only [b1_ql, b2_ql, QuadExt.add_a, QuadExt.neg_a, AddMonoidAlgebra.coeff_add,
          AddMonoidAlgebra.coeff_neg, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply,
          Pi.neg_apply, filterQL_a]
        by_cases h : 0 ≤ e 0
        · simp only [h, ↓reduceIte]; linear_combination -hsum
        · have hlt : e 0 < 0 := lt_of_not_ge h
          have hu12 : u12.a.coeff e = 0 := by
            by_contra hne; have := (hc12.1 e hne).2 0 (by decide); omega
          simp [h, hu12]
      · have hsum := congr_arg (fun u : Q_L => u.b.coeff e) hcocycle
        simp only [QuadExt.add_b, QuadExt.sub_b, QuadExt.zero_b, AddMonoidAlgebra.coeff_add,
          AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.coe_add,
          Finsupp.coe_sub, Finsupp.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hsum
        simp only [b1_ql, b2_ql, QuadExt.add_b, QuadExt.neg_b, AddMonoidAlgebra.coeff_add,
          AddMonoidAlgebra.coeff_neg, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply,
          Pi.neg_apply, filterQL_b]
        by_cases h : 0 ≤ e 0
        · simp only [h, ↓reduceIte]; linear_combination -hsum
        · have hlt : e 0 < 0 := lt_of_not_ge h
          have hu12 : u12.b.coeff e = 0 := by
            by_contra hne; have := (hc12.2 e hne).2 0 (by decide); omega
          simp [h, hu12]
  · -- `q = 1`: `Ȟ^2(U, 𝒪) = 0`
    intro c _
    set u012 : Q_L := embCech emb012 (c emb012)
    have hc012 : inChart {0, 1, 2} u012 := by
      have h : inChart (imgSet emb012) u012 := secToQL_mem_inChart (imgSet emb012)
        (imgSet_nonempty emb012) (OMA.S_mo_321341.cechOpen U emb012)
        (cechOpen_eq_basicOpen emb012) (c emb012)
      have himg : imgSet emb012 = {0, 1, 2} := by ext i; fin_cases i <;> decide
      rwa [himg] at h
    let b01_ql : Q_L := filterQL (fun e => 0 ≤ e 2) u012
    let b02_ql : Q_L := -filterQL (fun e => e 2 < 0 ∧ 0 ≤ e 1) u012
    let b12_ql : Q_L := filterQL (fun e => e 2 < 0 ∧ e 1 < 0) u012
    let pickB : (Fin 2 ↪o Fin 3) → Q_L := fun σ =>
      if σ = emb01 then b01_ql else if σ = emb02 then b02_ql else b12_ql
    have hne02_01 : emb02 ≠ emb01 := fun h => by
      have := congr_fun (congr_arg DFunLike.coe h) 1
      simp at this
    have hne12_01 : emb12 ≠ emb01 := fun h => by
      have := congr_fun (congr_arg DFunLike.coe h) 0
      simp at this
    have hne12_02 : emb12 ≠ emb02 := fun h => by
      have := congr_fun (congr_arg DFunLike.coe h) 0
      simp at this
    have hpick_in : ∀ σ : Fin 2 ↪o Fin 3, inChart (imgSet σ) (pickB σ) := by
      intro σ
      rcases emb2_cases σ with rfl | rfl | rfl
      · have himg : imgSet emb01 = {0, 1} := by ext i; fin_cases i <;> decide
        rw [himg]; simp only [pickB, ↓reduceIte]
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · simp only [b01_ql, filterQL_a] at he
          split_ifs at he with h2
          · refine ⟨(hc012.1 e he).1, fun j hj => ?_⟩; fin_cases j <;> simp_all
          · exact (he rfl).elim
        · simp only [b01_ql, filterQL_b] at he
          split_ifs at he with h2
          · refine ⟨(hc012.2 e he).1, fun j hj => ?_⟩; fin_cases j <;> simp_all
          · exact (he rfl).elim
      · have himg : imgSet emb02 = {0, 2} := by ext i; fin_cases i <;> decide
        rw [himg]; simp only [pickB, hne02_01, ↓reduceIte]
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · simp only [b02_ql, QuadExt.neg_a, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg,
            Pi.neg_apply, neg_ne_zero, filterQL_a] at he
          split_ifs at he with h12
          · refine ⟨(hc012.1 e he).1, fun j hj => ?_⟩; fin_cases j <;> simp_all
          · exact (he rfl).elim
        · simp only [b02_ql, QuadExt.neg_b, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg,
            Pi.neg_apply, neg_ne_zero, filterQL_b] at he
          split_ifs at he with h12
          · refine ⟨(hc012.2 e he).1, fun j hj => ?_⟩; fin_cases j <;> simp_all
          · exact (he rfl).elim
      · have himg : imgSet emb12 = {1, 2} := by ext i; fin_cases i <;> decide
        rw [himg]; simp only [pickB, hne12_01, hne12_02, ↓reduceIte]
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · simp only [b12_ql, filterQL_a] at he
          split_ifs at he with h12
          · have hsum := (hc012.1 e he).1
            have he0 : 0 ≤ e 0 := by omega
            refine ⟨hsum, fun j hj => ?_⟩
            fin_cases j
            · exact he0
            · exact (hj (by simp)).elim
            · exact (hj (by simp)).elim
          · exact (he rfl).elim
        · simp only [b12_ql, filterQL_b] at he
          split_ifs at he with h12
          · have hsum := (hc012.2 e he).1
            have he0 : 0 ≤ e 0 := by omega
            refine ⟨hsum, fun j hj => ?_⟩
            fin_cases j
            · exact he0
            · exact (hj (by simp)).elim
            · exact (hj (by simp)).elim
          · exact (he rfl).elim
    choose b hb using fun σ : Fin 2 ↪o Fin 3 =>
      exists_sec_of_inChart (imgSet σ) (imgSet_nonempty σ) (OMA.S_mo_321341.cechOpen U σ)
        (cechOpen_eq_basicOpen σ) (hpick_in σ)
    refine ⟨b, ?_⟩
    funext τ
    rw [emb3_eq τ]
    apply secToQL_injective (imgSet emb012) (imgSet_nonempty emb012)
      (OMA.S_mo_321341.cechOpen U emb012) (cechOpen_eq_basicOpen emb012)
    change embCech emb012 (OMA.S_mo_321341.cechDiff U 1 b emb012) = u012
    rw [embCech_cechDiff, Fin.sum_univ_three]
    have hf0 : (Fin.succAboveOrderEmb (0 : Fin 3)).trans emb012 = emb12 := by
      ext k; fin_cases k <;> decide
    have hf1 : (Fin.succAboveOrderEmb (1 : Fin 3)).trans emb012 = emb02 := by
      ext k; fin_cases k <;> decide
    have hf2 : (Fin.succAboveOrderEmb (2 : Fin 3)).trans emb012 = emb01 := by
      ext k; fin_cases k <;> decide
    dsimp only [embCech]
    rw [hb, hb, hb, hf0, hf1, hf2]
    simp only [pickB, hne12_01, hne12_02, hne02_01, ↓reduceIte, Fin.val_zero, pow_zero, one_zsmul,
      Fin.val_one, pow_one, neg_one_zsmul, Fin.val_two]
    apply Q_L_ext_coeff <;> intro e <;>
      simp only [b01_ql, b02_ql, b12_ql, QuadExt.add_a, QuadExt.add_b, QuadExt.neg_a,
        QuadExt.neg_b, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, Finsupp.coe_add,
        Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, filterQL_a, filterQL_b, neg_neg, one_zsmul] <;>
      by_cases h2 : 0 ≤ e 2 <;> by_cases h1 : 0 ≤ e 1 <;>
      simp [h2, h1, not_lt.mpr, lt_of_not_ge]
  · -- `q ≥ 2`: `Fin (q' + 4) ↪o Fin 3` is empty
    intro c _
    refine ⟨0, ?_⟩
    funext σ
    exfalso
    have hcard := Fintype.card_le_of_injective σ σ.injective
    simp only [Fintype.card_fin] at hcard
    omega

/-! ### Stage 2b: Smoothness of `Proj 𝒜` over `ℂ` and birationality of `π` -/

abbrev ChartBase := MvPolynomial (Fin 3) ℂ
def PChart : ChartBase := 1 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4
abbrev ChartRing := QuadExt ChartBase PChart

instance : Algebra ℂ ChartRing := ((QuadExt.ofA PChart).comp MvPolynomial.C).toAlgebra
instance : IsScalarTower ℂ ChartBase ChartRing := IsScalarTower.of_algebraMap_eq fun _ => rfl

@[simp] lemma algebraMap_C_ChartRing_a (c : ℂ) :
    (algebraMap ℂ ChartRing c).a = MvPolynomial.C c := rfl
@[simp] lemma algebraMap_C_ChartRing_b (c : ℂ) :
    (algebraMap ℂ ChartRing c).b = 0 := rfl

def cT : ChartRing := ⟨MvPolynomial.X 0, 0⟩
def cY : ChartRing := ⟨MvPolynomial.X 1, 0⟩
def cZ : ChartRing := ⟨MvPolynomial.X 2, 0⟩
def cW : ChartRing := ⟨0, 1⟩

lemma cW_sq : cW ^ 2 = 1 + cY ^ 4 + cZ ^ 4 := by
  rw [pow_two]
  have hy4 : cY ^ 4 = ⟨MvPolynomial.X 1 ^ 4, 0⟩ := QuadExt.ofA_pow _ 4
  have hz4 : cZ ^ 4 = ⟨MvPolynomial.X 2 ^ 4, 0⟩ := QuadExt.ofA_pow _ 4
  rw [hy4, hz4]
  apply QuadExt.ext
  · change (0 : ChartBase) * 0 + 1 * 1 * PChart = 1 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4
    simp [PChart]
  · change (0 : ChartBase) * 1 + 1 * 0 = 0 + 0 + 0
    simp

lemma span_cW_cY_cZ_eq_top : Ideal.span ({cW, cY, cZ} : Set ChartRing) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hw : cW ∈ Ideal.span ({cW, cY, cZ} : Set ChartRing) := Ideal.subset_span (by simp)
  have hy : cY ∈ Ideal.span ({cW, cY, cZ} : Set ChartRing) := Ideal.subset_span (by simp)
  have hz : cZ ∈ Ideal.span ({cW, cY, cZ} : Set ChartRing) := Ideal.subset_span (by simp)
  have h1 : (1 : ChartRing) = cW * cW - cY ^ 3 * cY - cZ ^ 3 * cZ := by
    have := cW_sq; linear_combination -this
  rw [h1]
  exact sub_mem (sub_mem (Ideal.mul_mem_left _ cW hw) (Ideal.mul_mem_left _ (cY ^ 3) hy))
    (Ideal.mul_mem_left _ (cZ ^ 3) hz)

def chartVal : Fin 4 → ChartRing := ![cT, cY, cZ, cW]

def chartRel : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 3 ^ 2 - 1 - MvPolynomial.X 1 ^ 4 - MvPolynomial.X 2 ^ 4

def emb3To4 : ChartBase →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

lemma aeval_chartVal_emb3To4 (u : ChartBase) :
    MvPolynomial.aeval chartVal (emb3To4 u) = QuadExt.ofA PChart u := by
  induction u using MvPolynomial.induction_on with
  | C c =>
    rw [show emb3To4 (MvPolynomial.C c) = MvPolynomial.C c from AlgHom.commutes emb3To4 c,
      MvPolynomial.aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    have hX : MvPolynomial.aeval chartVal (emb3To4 (MvPolynomial.X i)) =
        QuadExt.ofA PChart (MvPolynomial.X i) := by
      fin_cases i
      · change MvPolynomial.aeval chartVal (emb3To4 (MvPolynomial.X 0)) =
          QuadExt.ofA PChart (MvPolynomial.X 0)
        have h0 : emb3To4 (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [emb3To4]
        rw [h0, MvPolynomial.aeval_X]; rfl
      · change MvPolynomial.aeval chartVal (emb3To4 (MvPolynomial.X 1)) =
          QuadExt.ofA PChart (MvPolynomial.X 1)
        have h1 : emb3To4 (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [emb3To4]
        rw [h1, MvPolynomial.aeval_X]; rfl
      · change MvPolynomial.aeval chartVal (emb3To4 (MvPolynomial.X 2)) =
          QuadExt.ofA PChart (MvPolynomial.X 2)
        have h2 : emb3To4 (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [emb3To4]
        rw [h2, MvPolynomial.aeval_X]; rfl
    rw [hX]

lemma aeval_chartVal_surjective :
    Function.Surjective (MvPolynomial.aeval (R := ℂ) chartVal) := by
  intro r
  refine ⟨emb3To4 r.a + emb3To4 r.b * MvPolynomial.X 3, ?_⟩
  rw [map_add, map_mul, aeval_chartVal_emb3To4, aeval_chartVal_emb3To4, MvPolynomial.aeval_X]
  apply QuadExt.ext <;> simp [chartVal, cW]

lemma aeval_chartVal_chartRel : MvPolynomial.aeval (R := ℂ) chartVal chartRel = 0 := by
  have h1 : chartVal 1 = cY := rfl
  have h2 : chartVal 2 = cZ := rfl
  have h3 : chartVal 3 = cW := rfl
  simp only [chartRel, map_sub, map_pow, map_one, MvPolynomial.aeval_X, h1, h2, h3]
  rw [cW_sq]; ring

lemma ker_aeval_chartVal :
    Ideal.span ({chartRel} : Set (MvPolynomial (Fin 4) ℂ)) =
      RingHom.ker (MvPolynomial.aeval (R := ℂ) chartVal).toRingHom := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact aeval_chartVal_chartRel
  · intro p hp
    have hred : ∀ q : MvPolynomial (Fin 4) ℂ,
        ∃ u v : ChartBase,
          q - (emb3To4 u + emb3To4 v * MvPolynomial.X 3) ∈
            Ideal.span ({chartRel} : Set (MvPolynomial (Fin 4) ℂ)) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        refine ⟨MvPolynomial.C c, 0, ?_⟩
        simp [emb3To4]
      | add p₁ p₂ h₁ h₂ =>
        rcases h₁ with ⟨u₁, v₁, hp₁⟩
        rcases h₂ with ⟨u₂, v₂, hp₂⟩
        refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
        have heq : (p₁ + p₂) - (emb3To4 (u₁ + u₂) + emb3To4 (v₁ + v₂) * MvPolynomial.X 3) =
            (p₁ - (emb3To4 u₁ + emb3To4 v₁ * MvPolynomial.X 3)) +
            (p₂ - (emb3To4 u₂ + emb3To4 v₂ * MvPolynomial.X 3)) := by
          simp only [map_add]; ring
        rw [heq]; exact add_mem hp₁ hp₂
      | mul_X p₁ i h₁ =>
        rcases h₁ with ⟨u, v, hp₁⟩
        fin_cases i
        · refine ⟨u * MvPolynomial.X 0, v * MvPolynomial.X 0, ?_⟩
          change p₁ * MvPolynomial.X 0 -
            (emb3To4 (u * MvPolynomial.X 0) + emb3To4 (v * MvPolynomial.X 0) * MvPolynomial.X 3) ∈ _
          have hX : emb3To4 (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [emb3To4]
          have heq : p₁ * MvPolynomial.X 0 -
              (emb3To4 (u * MvPolynomial.X 0) + emb3To4 (v * MvPolynomial.X 0) * MvPolynomial.X 3) =
              (p₁ - (emb3To4 u + emb3To4 v * MvPolynomial.X 3)) * MvPolynomial.X 0 := by
            simp only [map_mul, hX]; ring
          rw [heq]; exact Ideal.mul_mem_right _ _ hp₁
        · refine ⟨u * MvPolynomial.X 1, v * MvPolynomial.X 1, ?_⟩
          change p₁ * MvPolynomial.X 1 -
            (emb3To4 (u * MvPolynomial.X 1) + emb3To4 (v * MvPolynomial.X 1) * MvPolynomial.X 3) ∈ _
          have hX : emb3To4 (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [emb3To4]
          have heq : p₁ * MvPolynomial.X 1 -
              (emb3To4 (u * MvPolynomial.X 1) + emb3To4 (v * MvPolynomial.X 1) * MvPolynomial.X 3) =
              (p₁ - (emb3To4 u + emb3To4 v * MvPolynomial.X 3)) * MvPolynomial.X 1 := by
            simp only [map_mul, hX]; ring
          rw [heq]; exact Ideal.mul_mem_right _ _ hp₁
        · refine ⟨u * MvPolynomial.X 2, v * MvPolynomial.X 2, ?_⟩
          change p₁ * MvPolynomial.X 2 -
            (emb3To4 (u * MvPolynomial.X 2) + emb3To4 (v * MvPolynomial.X 2) * MvPolynomial.X 3) ∈ _
          have hX : emb3To4 (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [emb3To4]
          have heq : p₁ * MvPolynomial.X 2 -
              (emb3To4 (u * MvPolynomial.X 2) + emb3To4 (v * MvPolynomial.X 2) * MvPolynomial.X 3) =
              (p₁ - (emb3To4 u + emb3To4 v * MvPolynomial.X 3)) * MvPolynomial.X 2 := by
            simp only [map_mul, hX]; ring
          rw [heq]; exact Ideal.mul_mem_right _ _ hp₁
        · refine ⟨v * PChart, u, ?_⟩
          change p₁ * MvPolynomial.X 3 -
            (emb3To4 (v * PChart) + emb3To4 u * MvPolynomial.X 3) ∈ _
          have hP : emb3To4 PChart = 1 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 := by
            simp [emb3To4, PChart]
          have heq : p₁ * MvPolynomial.X 3 -
              (emb3To4 (v * PChart) + emb3To4 u * MvPolynomial.X 3) =
              (p₁ - (emb3To4 u + emb3To4 v * MvPolynomial.X 3)) * MvPolynomial.X 3 +
              emb3To4 v * chartRel := by
            simp only [map_mul, hP, chartRel]; ring
          rw [heq]
          exact add_mem (Ideal.mul_mem_right _ _ hp₁)
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton chartRel)))
    obtain ⟨u, v, huv⟩ := hred p
    have hmem_ker : ∀ q ∈ Ideal.span ({chartRel} : Set (MvPolynomial (Fin 4) ℂ)),
        MvPolynomial.aeval (R := ℂ) chartVal q = 0 := by
      intro q hq
      rw [Ideal.mem_span_singleton] at hq
      rcases hq with ⟨a, rfl⟩
      rw [map_mul, aeval_chartVal_chartRel, zero_mul]
    have h0 : MvPolynomial.aeval (R := ℂ) chartVal
        (emb3To4 u + emb3To4 v * MvPolynomial.X 3) = 0 := by
      have hsub := hmem_ker _ huv
      rw [map_sub] at hsub
      have hp0 : MvPolynomial.aeval (R := ℂ) chartVal p = 0 := hp
      rw [hp0, zero_sub, neg_eq_zero] at hsub
      exact hsub
    rw [map_add, map_mul, aeval_chartVal_emb3To4, aeval_chartVal_emb3To4,
      MvPolynomial.aeval_X] at h0
    have hu : u = 0 := by simpa [chartVal, cW] using congr_arg QuadExt.a h0
    have hv : v = 0 := by simpa [chartVal, cW] using congr_arg QuadExt.b h0
    rw [hu, hv, map_zero, zero_mul, add_zero, sub_zero] at huv
    exact huv

def chartPresentation : Algebra.Presentation ℂ ChartRing (Fin 4) Unit where
  __ := Algebra.Generators.ofSurjective chartVal aeval_chartVal_surjective
  relation _ := chartRel
  span_range_relation_eq_ker := by
    rw [Set.range_const, Algebra.Generators.ker_eq_ker_aeval_val]
    exact ker_aeval_chartVal

def chartPreSub (idx : Fin 4) : Algebra.PreSubmersivePresentation ℂ ChartRing (Fin 4) Unit where
  __ := chartPresentation
  map _ := idx
  map_inj _ _ _ := rfl

lemma chartPreSub_jacobian (idx : Fin 4) :
    (chartPreSub idx).jacobian =
      MvPolynomial.aeval chartVal (MvPolynomial.pderiv idx chartRel) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique]
  change MvPolynomial.aeval chartVal ((chartPreSub idx).jacobiMatrix () ()) = _
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rfl

lemma isStandardSmooth_chartRing_away (t : ChartRing) (idx : Fin 4)
    (hjac : IsUnit (algebraMap ChartRing (Localization.Away t) (chartPreSub idx).jacobian)) :
    RingHom.IsStandardSmooth
      ((algebraMap ChartRing (Localization.Away t)).comp (algebraMap ℂ ChartRing)) := by
  have hcomp_eq : (algebraMap ChartRing (Localization.Away t)).comp (algebraMap ℂ ChartRing) =
      algebraMap ℂ (Localization.Away t) := rfl
  rw [hcomp_eq, RingHom.isStandardSmooth_algebraMap]
  let Q : Algebra.PreSubmersivePresentation ChartRing (Localization.Away t) Unit Unit :=
    Algebra.PreSubmersivePresentation.localizationAway (Localization.Away t) t
  let P : Algebra.SubmersivePresentation ℂ (Localization.Away t) (Unit ⊕ Fin 4) (Unit ⊕ Unit) := {
    toPreSubmersivePresentation := Q.comp (chartPreSub idx)
    jacobian_isUnit := by
      rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        Algebra.smul_def, Algebra.PreSubmersivePresentation.localizationAway_jacobian]
      exact hjac.mul (IsLocalization.Away.algebraMap_isUnit t)
  }
  exact P.isStandardSmooth

lemma smooth_chartRing : RingHom.Smooth (algebraMap ℂ ChartRing) := by
  rw [RingHom.smooth_iff_locally_isStandardSmooth]
  refine ⟨{cW, cY, cZ}, span_cW_cY_cZ_eq_top, ?_⟩
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  have h2u : IsUnit (2 : ChartRing) := by
    rw [← map_ofNat (algebraMap ℂ ChartRing) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map _
  have h4u : IsUnit (-4 : ChartRing) := by
    rw [← map_ofNat (algebraMap ℂ ChartRing) 4, ← map_neg]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (-4 : ℂ) ≠ 0)).map _
  rcases ht with rfl | rfl | rfl
  · refine isStandardSmooth_chartRing_away cW 3 ?_
    rw [chartPreSub_jacobian 3]
    have hd : MvPolynomial.pderiv (3 : Fin 4) chartRel = 2 * MvPolynomial.X 3 := by
      simp [chartRel, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [hd, map_mul, map_ofNat, MvPolynomial.aeval_X]
    change IsUnit (algebraMap ChartRing (Localization.Away cW) (2 * cW))
    rw [map_mul]
    exact (h2u.map _).mul (IsLocalization.Away.algebraMap_isUnit cW)
  · refine isStandardSmooth_chartRing_away cY 1 ?_
    rw [chartPreSub_jacobian 1]
    have hd : MvPolynomial.pderiv (1 : Fin 4) chartRel = -(4 * MvPolynomial.X 1 ^ 3) := by
      simp [chartRel, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [hd, map_neg, map_mul, map_ofNat, map_pow, MvPolynomial.aeval_X]
    have heq : -(4 * (chartVal 1) ^ 3) = (-4 : ChartRing) * cY ^ 3 := by
      change -(4 * cY ^ 3) = (-4) * cY ^ 3; ring
    rw [heq, map_mul, map_pow]
    exact (h4u.map _).mul ((IsLocalization.Away.algebraMap_isUnit cY).pow 3)
  · refine isStandardSmooth_chartRing_away cZ 2 ?_
    rw [chartPreSub_jacobian 2]
    have hd : MvPolynomial.pderiv (2 : Fin 4) chartRel = -(4 * MvPolynomial.X 2 ^ 3) := by
      simp [chartRel, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [hd, map_neg, map_mul, map_ofNat, map_pow, MvPolynomial.aeval_X]
    have heq : -(4 * (chartVal 2) ^ 3) = (-4 : ChartRing) * cZ ^ 3 := by
      change -(4 * cZ ^ 3) = (-4) * cZ ^ 3; ring
    rw [heq, map_mul, map_pow]
    exact (h4u.map _).mul ((IsLocalization.Away.algebraMap_isUnit cZ).pow 3)

/-! ### Explicit isomorphism `ChartRing ≃+* Away 𝒜 (prodGen {i})` via `Q_L` -/

def chartPerm : Fin 3 → (Fin 3 ≃ Fin 3)
  | 0 => Equiv.refl (Fin 3)
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 0 2

lemma chartPerm_zero (i : Fin 3) : chartPerm i 0 = i := by
  fin_cases i <;> decide

def chartBaseToL (i : Fin 3) : ChartBase →ₐ[ℂ] Laurent :=
  MvPolynomial.aeval ![Lx (chartPerm i 0),
    Lx (chartPerm i 1) * LxInv (chartPerm i 0),
    Lx (chartPerm i 2) * LxInv (chartPerm i 0)]

def chartExp (i : Fin 3) (m : Fin 3 →₀ ℕ) : Fin 3 → ℤ :=
  fun j =>
    if j = chartPerm i 0 then (m 0 : ℤ) - (m 1 : ℤ) - (m 2 : ℤ)
    else if j = chartPerm i 1 then (m 1 : ℤ)
    else (m 2 : ℤ)

lemma chartExp_perm (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    chartExp i m (chartPerm i 0) = (m 0 : ℤ) - (m 1 : ℤ) - (m 2 : ℤ) ∧
    chartExp i m (chartPerm i 1) = (m 1 : ℤ) ∧
    chartExp i m (chartPerm i 2) = (m 2 : ℤ) := by
  have h10 : chartPerm i 1 ≠ chartPerm i 0 := fun h => by
    have := (chartPerm i).injective h; exact absurd this (by decide)
  have h20 : chartPerm i 2 ≠ chartPerm i 0 := fun h => by
    have := (chartPerm i).injective h; exact absurd this (by decide)
  have h21 : chartPerm i 2 ≠ chartPerm i 1 := fun h => by
    have := (chartPerm i).injective h; exact absurd this (by decide)
  exact ⟨by simp [chartExp], by simp [chartExp, h10], by simp [chartExp, h20, h21]⟩

lemma chartExp_sum (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    chartExp i m 0 + chartExp i m 1 + chartExp i m 2 = (m 0 : ℤ) := by
  have hsum : ∑ j : Fin 3, chartExp i m j = ∑ k : Fin 3, chartExp i m (chartPerm i k) :=
    (Equiv.sum_comp (chartPerm i) (chartExp i m)).symm
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  obtain ⟨h0, h1, h2⟩ := chartExp_perm i m
  rw [hsum, h0, h1, h2]; ring

lemma chartExp_injective (i : Fin 3) : Function.Injective (chartExp i) := by
  intro m₁ m₂ h
  have h0 := chartExp_sum i m₁
  have h0' := chartExp_sum i m₂
  rw [h] at h0
  obtain ⟨_, h1a, h2a⟩ := chartExp_perm i m₁
  obtain ⟨_, h1b, h2b⟩ := chartExp_perm i m₂
  have hm0 : m₁ 0 = m₂ 0 := Int.ofNat.inj (h0.symm.trans h0')
  have hm1 : m₁ 1 = m₂ 1 := Int.ofNat.inj (h1a.symm.trans ((congr_fun h _).trans h1b))
  have hm2 : m₁ 2 = m₂ 2 := Int.ofNat.inj (h2a.symm.trans ((congr_fun h _).trans h2b))
  ext k; fin_cases k
  · exact hm0
  · exact hm1
  · exact hm2

lemma LxInv_pow (i : Fin 3) (n : ℕ) :
    LxInv i ^ n = AddMonoidAlgebra.single (Pi.single i (-(n : ℤ))) 1 := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, ih, LxInv, AddMonoidAlgebra.single_mul_single, mul_one, ← Pi.single_add]
    congr 2; push_cast; ring

lemma chartBaseToL_monomial (i : Fin 3) (m : Fin 3 →₀ ℕ) (c : ℂ) :
    chartBaseToL i (MvPolynomial.monomial m c) = AddMonoidAlgebra.single (chartExp i m) c := by
  unfold chartBaseToL
  rw [MvPolynomial.aeval_monomial]
  have hprod : m.prod (fun k n =>
      (![Lx (chartPerm i 0), Lx (chartPerm i 1) * LxInv (chartPerm i 0),
        Lx (chartPerm i 2) * LxInv (chartPerm i 0)] k) ^ n) =
      AddMonoidAlgebra.single (chartExp i m) (1 : ℂ) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_pow, Lx_pow, LxInv_pow, AddMonoidAlgebra.single_mul_single, mul_one]
    apply congr_arg (fun e => AddMonoidAlgebra.single e (1 : ℂ))
    ext j
    have h10 : chartPerm i 1 ≠ chartPerm i 0 := fun h =>
      absurd ((chartPerm i).injective h) (by decide)
    have h20 : chartPerm i 2 ≠ chartPerm i 0 := fun h =>
      absurd ((chartPerm i).injective h) (by decide)
    have h21 : chartPerm i 2 ≠ chartPerm i 1 := fun h =>
      absurd ((chartPerm i).injective h) (by decide)
    by_cases hj0 : j = chartPerm i 0
    · subst hj0
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h10.symm,
        Pi.single_eq_of_ne h20.symm, chartExp, ↓reduceIte]
      ring
    · by_cases hj1 : j = chartPerm i 1
      · subst hj1
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hj0,
          Pi.single_eq_of_ne h21.symm, chartExp, hj0, ↓reduceIte]
        ring
      · have hj2 : j = chartPerm i 2 := by
          obtain ⟨k, rfl⟩ := (chartPerm i).surjective j
          fin_cases k
          · exact (hj0 rfl).elim
          · exact (hj1 rfl).elim
          · rfl
        subst hj2
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hj0,
          Pi.single_eq_of_ne hj1, chartExp, hj0, hj1, ↓reduceIte]
        ring
  rw [hprod]
  change (AddMonoidAlgebra.single 0 c : Laurent) * AddMonoidAlgebra.single _ 1 = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma chartBaseToL_coeff (i : Fin 3) (u : ChartBase) (m : Fin 3 →₀ ℕ) :
    (chartBaseToL i u).coeff (chartExp i m) = u.coeff m := by
  conv_lhs => rw [MvPolynomial.as_sum u]
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [chartBaseToL_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hm : m ∈ u.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hne; rw [if_neg (fun h => hne (chartExp_injective i h))]
    · intro hn; exact (hn hm).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hm]
    intro m' hm'
    rw [if_neg (fun h => by have hEq := chartExp_injective i h; subst hEq; exact hm hm')]

lemma chartBaseToL_injective (i : Fin 3) : Function.Injective (chartBaseToL i) := by
  intro u₁ u₂ h
  ext m
  rw [← chartBaseToL_coeff i u₁ m, ← chartBaseToL_coeff i u₂ m, h]

lemma chartBaseToL_mem (i : Fin 3) (u : ChartBase) (e : Fin 3 → ℤ)
    (he : (chartBaseToL i u).coeff e ≠ 0) :
    0 ≤ e 0 + e 1 + e 2 ∧ ∀ j, j ≠ i → 0 ≤ e j := by
  rw [MvPolynomial.as_sum u, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at he
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [chartBaseToL_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hm
  have hme : chartExp i m = e := by
    by_contra hne; exact hm (if_neg hne)
  subst hme
  refine ⟨by rw [chartExp_sum]; exact Int.natCast_nonneg _, fun j hj => ?_⟩
  rw [← chartPerm_zero i] at hj
  obtain ⟨k, rfl⟩ := (chartPerm i).surjective j
  obtain ⟨_, h1, h2⟩ := chartExp_perm i m
  fin_cases k
  · exact (hj rfl).elim
  · change 0 ≤ chartExp i m (chartPerm i 1); rw [h1]; exact Int.natCast_nonneg _
  · change 0 ≤ chartExp i m (chartPerm i 2); rw [h2]; exact Int.natCast_nonneg _

lemma exists_chartBase_of_mem (i : Fin 3) (p : Laurent)
    (hp : ∀ e, p.coeff e ≠ 0 → 0 ≤ e 0 + e 1 + e 2 ∧ ∀ j, j ≠ i → 0 ≤ e j) :
    ∃ u : ChartBase, chartBaseToL i u = p := by
  let toM : (Fin 3 → ℤ) → (Fin 3 →₀ ℕ) := fun e =>
    Finsupp.equivFunOnFinite.symm ![(e 0 + e 1 + e 2).toNat, (e (chartPerm i 1)).toNat,
      (e (chartPerm i 2)).toNat]
  have htoM : ∀ e, p.coeff e ≠ 0 → chartExp i (toM e) = e := by
    intro e he
    obtain ⟨hsum, hnn⟩ := hp e he
    have h10 : chartPerm i 1 ≠ i := by fin_cases i <;> decide
    have h20 : chartPerm i 2 ≠ i := by fin_cases i <;> decide
    obtain ⟨h0, h1, h2⟩ := chartExp_perm i (toM e)
    have hm0 : ((toM e 0 : ℕ) : ℤ) = e 0 + e 1 + e 2 :=
      Int.toNat_of_nonneg hsum
    have hm1 : ((toM e 1 : ℕ) : ℤ) = e (chartPerm i 1) :=
      Int.toNat_of_nonneg (hnn _ h10)
    have hm2 : ((toM e 2 : ℕ) : ℤ) = e (chartPerm i 2) :=
      Int.toNat_of_nonneg (hnn _ h20)
    have he_sum : e (chartPerm i 0) + e (chartPerm i 1) + e (chartPerm i 2) = e 0 + e 1 + e 2 := by
      have := Equiv.sum_comp (chartPerm i) e
      simpa [Fin.sum_univ_three] using this
    ext j
    obtain ⟨k, rfl⟩ := (chartPerm i).surjective j
    fin_cases k
    · change chartExp i (toM e) (chartPerm i 0) = e (chartPerm i 0)
      rw [h0, hm0, hm1, hm2]; linarith
    · change chartExp i (toM e) (chartPerm i 1) = e (chartPerm i 1); rw [h1, hm1]
    · change chartExp i (toM e) (chartPerm i 2) = e (chartPerm i 2); rw [h2, hm2]
  refine ⟨∑ e ∈ p.coeff.support, MvPolynomial.monomial (toM e) (p.coeff e), ?_⟩
  apply AddMonoidAlgebra.ext
  ext e
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [chartBaseToL_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hmem : e ∈ p.coeff.support
  · rw [Finset.sum_eq_single e]
    · exact if_pos (htoM e (Finsupp.mem_support_iff.mp hmem))
    · intro e' he' hne
      rw [if_neg (fun h => hne ((htoM e' (Finsupp.mem_support_iff.mp he')).symm.trans h))]
    · intro hn; exact (hn hmem).elim
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem]
    intro e' he'
    rw [if_neg (fun h => by
      have hEq : e' = e := (htoM e' (Finsupp.mem_support_iff.mp he')).symm.trans h
      subst hEq; exact hmem he')]

lemma chartBaseToL_PChart (i : Fin 3) :
    chartBaseToL i PChart = P_L * LxInv i ^ 4 := by
  have hmul : chartBaseToL i PChart * Lx i ^ 4 = P_L := by
    have hX1 : chartBaseToL i (MvPolynomial.X 1) = Lx (chartPerm i 1) * LxInv i := by
      change MvPolynomial.aeval _ (MvPolynomial.X 1) = _
      rw [MvPolynomial.aeval_X]; simp [chartPerm_zero]
    have hX2 : chartBaseToL i (MvPolynomial.X 2) = Lx (chartPerm i 2) * LxInv i := by
      change MvPolynomial.aeval _ (MvPolynomial.X 2) = _
      rw [MvPolynomial.aeval_X]; simp [chartPerm_zero]
    simp only [PChart, map_add, map_one, map_pow, hX1, hX2]
    have hi : LxInv i * Lx i = 1 := (mul_comm _ _).trans (Lx_mul_LxInv i)
    have h1 : (Lx (chartPerm i 1) * LxInv i) ^ 4 * Lx i ^ 4 = Lx (chartPerm i 1) ^ 4 := by
      rw [mul_pow, mul_assoc, ← mul_pow, hi, one_pow, mul_one]
    have h2 : (Lx (chartPerm i 2) * LxInv i) ^ 4 * Lx i ^ 4 = Lx (chartPerm i 2) ^ 4 := by
      rw [mul_pow, mul_assoc, ← mul_pow, hi, one_pow, mul_one]
    rw [add_mul, add_mul, one_mul, h1, h2]
    have hsum : ∑ k : Fin 3, Lx (chartPerm i k) ^ 4 = ∑ j : Fin 3, Lx j ^ 4 :=
      Equiv.sum_comp (chartPerm i) (fun j => Lx j ^ 4)
    simp only [Fin.sum_univ_three, chartPerm_zero] at hsum
    simpa [P_L] using hsum
  calc chartBaseToL i PChart
      = chartBaseToL i PChart * (Lx i ^ 4 * LxInv i ^ 4) := by
          rw [← mul_pow, Lx_mul_LxInv, one_pow, mul_one]
    _ = (chartBaseToL i PChart * Lx i ^ 4) * LxInv i ^ 4 := by ring
    _ = P_L * LxInv i ^ 4 := by rw [hmul]

def chartToQL (i : Fin 3) : ChartRing →+* Q_L where
  toFun u := ⟨chartBaseToL i u.a, chartBaseToL i u.b * LxInv i ^ 2⟩
  map_one' := QuadExt.ext (map_one _) (by simp)
  map_mul' u v := by
    apply QuadExt.ext
    · simp only [QuadExt.mul_a, map_add, map_mul, chartBaseToL_PChart]
      ring
    · simp only [QuadExt.mul_b, map_add, map_mul]
      ring
  map_zero' := QuadExt.ext (map_zero _) (by simp)
  map_add' u v := QuadExt.ext (map_add (chartBaseToL i) u.a v.a) (by simp [add_mul])

lemma chartToQL_injective (i : Fin 3) : Function.Injective (chartToQL i) := by
  intro u₁ u₂ h
  have ha := chartBaseToL_injective i (congr_arg QuadExt.a h)
  have hb0 := congr_arg QuadExt.b h
  change chartBaseToL i u₁.b * LxInv i ^ 2 = chartBaseToL i u₂.b * LxInv i ^ 2 at hb0
  have hb1 : chartBaseToL i u₁.b = chartBaseToL i u₂.b := by
    have hmul := congr_arg (· * Lx i ^ 2) hb0
    have hi : LxInv i ^ 2 * Lx i ^ 2 = 1 := by
      rw [← mul_pow, mul_comm, Lx_mul_LxInv, one_pow]
    simpa [mul_assoc, hi] using hmul
  exact QuadExt.ext ha (chartBaseToL_injective i hb1)

lemma sub_single_sum (e : Fin 3 → ℤ) (i : Fin 3) (c : ℤ) :
    (e - (Pi.single i c : Fin 3 → ℤ)) 0 + (e - (Pi.single i c : Fin 3 → ℤ)) 1 +
      (e - (Pi.single i c : Fin 3 → ℤ)) 2 = e 0 + e 1 + e 2 - c := by
  fin_cases i <;> simp <;> ring

lemma chartToQL_mem_inChart (i : Fin 3) (u : ChartRing) :
    inChart {i} (chartToQL i u) := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · have h := chartBaseToL_mem i u.a e he
    exact ⟨h.1, fun j hj => h.2 j (Finset.notMem_singleton.mp hj)⟩
  · change (chartBaseToL i u.b * LxInv i ^ 2).coeff e ≠ 0 at he
    rw [LxInv_pow, mul_single_coeff] at he
    have h := chartBaseToL_mem i u.b (e - Pi.single i (-2 : ℤ)) he
    have hsum := sub_single_sum e i (-2 : ℤ)
    refine ⟨by linarith [h.1], fun j hj => ?_⟩
    have hji : j ≠ i := Finset.notMem_singleton.mp hj
    have := h.2 j hji
    simpa [Pi.single_eq_of_ne hji] using this

lemma exists_chart_of_inChart (i : Fin 3) {u : Q_L} (hu : inChart {i} u) :
    ∃ x : ChartRing, chartToQL i x = u := by
  obtain ⟨ua, hua⟩ := exists_chartBase_of_mem i u.a fun e he =>
    ⟨(hu.1 e he).1, fun j hj => (hu.1 e he).2 j (Finset.notMem_singleton.mpr hj)⟩
  obtain ⟨ub, hub⟩ := exists_chartBase_of_mem i (u.b * Lx i ^ 2) fun e he => by
    rw [Lx_pow, mul_single_coeff] at he
    have h := hu.2 (e - Pi.single i (2 : ℤ)) he
    have hsum := sub_single_sum e i (2 : ℤ)
    refine ⟨by linarith [h.1], fun j hj => ?_⟩
    have := h.2 j (Finset.notMem_singleton.mpr hj)
    simpa [Pi.single_eq_of_ne hj] using this
  refine ⟨⟨ua, ub⟩, QuadExt.ext hua ?_⟩
  change chartBaseToL i ub * LxInv i ^ 2 = u.b
  rw [hub, mul_assoc, ← mul_pow, Lx_mul_LxInv, one_pow, mul_one]

lemma smooth_away_gen (i : Fin 3) :
    RingHom.Smooth (((HomogeneousLocalization.fromZeroRingHom 𝒜
      (Submonoid.powers (prodGen {i}))).comp e0.symm.toRingHom).comp (algebraMap ℂ R)) := by
  let φ : ℂ →+* HomogeneousLocalization.Away 𝒜 (prodGen {i}) :=
    ((HomogeneousLocalization.fromZeroRingHom 𝒜
      (Submonoid.powers (prodGen {i}))).comp e0.symm.toRingHom).comp (algebraMap ℂ R)
  have hbij : ∀ x : ChartRing,
      ∃! z : HomogeneousLocalization.Away 𝒜 (prodGen {i}),
        toLaurent (prodGen {i}) (isUnit_reesToQL_prodGen {i}) z = chartToQL i x := by
    intro x
    obtain ⟨z, hz⟩ := exists_of_inChart (chartToQL_mem_inChart i x)
    exact ⟨z, hz, fun z' hz' =>
      toLaurent_injective (prodGen_mem {i}) (isUnit_reesToQL_prodGen {i}) (hz'.trans hz.symm)⟩
  let toAway : ChartRing →+* HomogeneousLocalization.Away 𝒜 (prodGen {i}) := {
    toFun := fun x => (hbij x).choose
    map_one' := toLaurent_injective (prodGen_mem {i}) (isUnit_reesToQL_prodGen {i})
      (by rw [((hbij 1).choose_spec).1, map_one, map_one])
    map_mul' := fun x y => toLaurent_injective (prodGen_mem {i}) (isUnit_reesToQL_prodGen {i})
      (by rw [((hbij (x * y)).choose_spec).1, map_mul, map_mul,
        ((hbij x).choose_spec).1, ((hbij y).choose_spec).1])
    map_zero' := toLaurent_injective (prodGen_mem {i}) (isUnit_reesToQL_prodGen {i})
      (by rw [((hbij 0).choose_spec).1, map_zero, map_zero])
    map_add' := fun x y => toLaurent_injective (prodGen_mem {i}) (isUnit_reesToQL_prodGen {i})
      (by rw [((hbij (x + y)).choose_spec).1, map_add, map_add,
        ((hbij x).choose_spec).1, ((hbij y).choose_spec).1])
  }
  have htoAway_bij : Function.Bijective toAway := by
    refine ⟨fun x₁ x₂ h => ?_, fun z => ?_⟩
    · apply chartToQL_injective i
      rw [← ((hbij x₁).choose_spec).1, ← ((hbij x₂).choose_spec).1]
      exact congr_arg _ h
    · obtain ⟨x, hx⟩ := exists_chart_of_inChart i (toLaurent_mem_inChart z)
      refine ⟨x, toLaurent_injective (prodGen_mem {i}) (isUnit_reesToQL_prodGen {i}) ?_⟩
      exact (((hbij x).choose_spec).1).trans hx
  let eqv : ChartRing ≃+* HomogeneousLocalization.Away 𝒜 (prodGen {i}) :=
    RingEquiv.ofBijective toAway htoAway_bij
  have hcomp : eqv.toRingHom.comp (algebraMap ℂ ChartRing) = φ := by
    apply RingHom.ext; intro c
    apply toLaurent_injective (prodGen_mem {i}) (isUnit_reesToQL_prodGen {i})
    change toLaurent (prodGen {i}) (isUnit_reesToQL_prodGen {i})
        ((hbij (algebraMap ℂ ChartRing c)).choose) =
      toLaurent (prodGen {i}) (isUnit_reesToQL_prodGen {i}) (φ c)
    rw [((hbij _).choose_spec).1]
    dsimp only [φ, RingHom.comp_apply]
    rw [toLaurent_fromZeroRingHom, e0_symm_toRingHom_apply]
    apply QuadExt.ext
    · change chartBaseToL i (MvPolynomial.C c) = S_to_L (MvPolynomial.C c)
      simp [chartBaseToL, S_to_L]
    · simp [chartToQL, R_to_QL]
  change φ.Smooth
  rw [← hcomp]
  exact RingHom.Smooth.propertyIsLocal.respectsIso.1 _ eqv smooth_chartRing

lemma smooth_π_comp_sX :
    Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) := by
  let sX : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth) (Q := RingHom.Smooth)
    (fun i : Fin 3 => (⟨U i, isAffineOpen_U i⟩ : (Proj 𝒜).affineOpens)) iSup_U_eq_top fun i => ?_
  have hpos : 0 < ({i} : Finset (Fin 3)).card := by simp
  let isoAway := Proj.basicOpenIsoAway 𝒜 (prodGen {i}) (prodGen_mem {i}) hpos
  let isoU : Γ(Proj 𝒜, U i) ≅
      CommRingCat.of (HomogeneousLocalization.Away 𝒜 (prodGen {i})) :=
    (Proj 𝒜).presheaf.mapIso (eqToIso (U_eq_basicOpen_singleton i).symm).op ≪≫ isoAway.symm
  let ψ : R →+* HomogeneousLocalization.Away 𝒜 (prodGen {i}) :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (prodGen {i}))).comp
      e0.symm.toRingHom
  have happLE : (π ≫ sX).appLE ⊤ (U i) (by simp) =
      sX.appTop ≫ π.appTop ≫ (Proj 𝒜).presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op := by
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop]
    exact congr_arg ((π ≫ sX).appTop ≫ ·) (congr_arg (Proj 𝒜).presheaf.map (Subsingleton.elim _ _))
  have hmap : ((π ≫ sX).appLE ⊤ (U i) (by simp)) ≫ isoU.hom =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
        CommRingCat.ofHom (ψ.comp (algebraMap ℂ R)) := by
    rw [happLE]
    dsimp only [isoU]
    simp only [Category.assoc, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    have hOp : (eqToIso (U_eq_basicOpen_singleton i).symm).op.hom =
        (eqToHom (U_eq_basicOpen_singleton i).symm).op := Subsingleton.elim _ _
    rw [hOp, π_appTop_res_away_comp i, ← Category.assoc sX.appTop,
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap ℂ R)), Category.assoc]
    rfl
  let e1 := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv
  let e2 := isoU.symm.commRingCatIsoToRingEquiv
  have hhom : ((π ≫ sX).appLE ⊤ (U i) (by simp)).hom =
      e2.toRingHom.comp ((ψ.comp (algebraMap ℂ R)).comp e1.toRingHom) := by
    have h1 : (π ≫ sX).appLE ⊤ (U i) (by simp) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
          CommRingCat.ofHom (ψ.comp (algebraMap ℂ R)) ≫ isoU.inv := by
      rw [← Category.assoc]
      exact (Iso.eq_comp_inv isoU).mpr hmap
    rw [h1]; rfl
  rw [hhom]
  exact RingHom.Smooth.propertyIsLocal.respectsIso.1 _ e2
    (RingHom.Smooth.propertyIsLocal.respectsIso.2 _ e1 (smooth_away_gen i))

/-! ### Birationality: `Scheme.BirationalOver π (𝟙 (Spec R))` -/

lemma algebraMap_X_ne_zero (i : Fin 3) : algebraMap S FS (MvPolynomial.X i) ≠ 0 := fun h =>
  MvPolynomial.X_ne_zero i (IsFractionRing.injective S FS (by rw [h, map_zero]))

def L_to_FS : Laurent →+* FS :=
  (AddMonoidAlgebra.lift ℂ FS (Fin 3 → ℤ) {
    toFun := fun e =>
      (algebraMap S FS (MvPolynomial.X 0)) ^ (Multiplicative.toAdd e 0) *
      (algebraMap S FS (MvPolynomial.X 1)) ^ (Multiplicative.toAdd e 1) *
      (algebraMap S FS (MvPolynomial.X 2)) ^ (Multiplicative.toAdd e 2)
    map_one' := by simp
    map_mul' := fun x y => by
      simp only [toAdd_mul, Pi.add_apply, zpow_add₀ (algebraMap_X_ne_zero 0),
        zpow_add₀ (algebraMap_X_ne_zero 1), zpow_add₀ (algebraMap_X_ne_zero 2)]
      ring
  }).toRingHom

lemma L_to_FS_single (e : Fin 3 → ℤ) (c : ℂ) :
    L_to_FS (AddMonoidAlgebra.single e c) =
      algebraMap ℂ FS c *
        ((algebraMap S FS (MvPolynomial.X 0)) ^ (e 0) *
         (algebraMap S FS (MvPolynomial.X 1)) ^ (e 1) *
         (algebraMap S FS (MvPolynomial.X 2)) ^ (e 2)) := by
  simp [L_to_FS, AddMonoidAlgebra.lift_single, Algebra.smul_def]

lemma L_to_FS_S_to_L (s : S) : L_to_FS (S_to_L s) = algebraMap S FS s := by
  induction s using MvPolynomial.induction_on with
  | C c =>
    have hC : S_to_L (MvPolynomial.C c) = AddMonoidAlgebra.single 0 c := by
      simp [S_to_L, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.smul_single]
    rw [hC, L_to_FS_single, IsScalarTower.algebraMap_apply ℂ S FS]
    simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    have hX : L_to_FS (S_to_L (MvPolynomial.X i)) = algebraMap S FS (MvPolynomial.X i) := by
      have h1 : S_to_L (MvPolynomial.X i) = Lx i := by simp [S_to_L]
      rw [h1, Lx, L_to_FS_single]
      fin_cases i <;> simp
    rw [hX]

lemma L_to_FS_injective : Function.Injective L_to_FS := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  let n : ℕ := p.coeff.support.sup fun e => (e 0).natAbs + (e 1).natAbs + (e 2).natAbs
  let v : Fin 3 → ℤ := fun _ => (n : ℤ)
  have hnn : ∀ e, (p * AddMonoidAlgebra.single v 1).coeff e ≠ 0 → ∀ i : Fin 3, 0 ≤ e i := by
    intro e he i
    rw [mul_single_coeff] at he
    have hmem : e - v ∈ p.coeff.support := Finsupp.mem_support_iff.mpr he
    have hle : ((e - v) 0).natAbs + ((e - v) 1).natAbs + ((e - v) 2).natAbs ≤ n :=
      Finset.le_sup (f := fun x : Fin 3 → ℤ => (x 0).natAbs + (x 1).natAbs + (x 2).natAbs) hmem
    have h0 : ((e - v) 0).natAbs ≤ n := by omega
    have h1 : ((e - v) 1).natAbs ≤ n := by omega
    have h2 : ((e - v) 2).natAbs ≤ n := by omega
    have hi : ((e - v) i).natAbs ≤ n := by fin_cases i; exacts [h0, h1, h2]
    have hsub : (e - v) i = e i - (n : ℤ) := rfl
    rw [hsub] at hi; omega
  obtain ⟨s, hs⟩ := mem_range_S_to_L hnn
  have hs0 : s = 0 := by
    apply IsFractionRing.injective S FS
    rw [map_zero, ← L_to_FS_S_to_L, hs, map_mul, hp, zero_mul]
  rw [hs0, map_zero] at hs
  have hu : IsUnit (AddMonoidAlgebra.single v (1 : ℂ)) := by
    have hv : v = fun i : Fin 3 => if i ∈ (Finset.univ : Finset (Fin 3)) then (n : ℤ) else 0 := by
      ext i; simp [v]
    have : AddMonoidAlgebra.single v (1 : ℂ) = (∏ i : Fin 3, Lx i) ^ n := by
      rw [prod_Lx_pow, hv]
    rw [this, Fin.prod_univ_three]
    exact (((isUnit_Lx 0).mul (isUnit_Lx 1)).mul (isUnit_Lx 2)).pow n
  exact hu.mul_left_eq_zero.mp hs.symm

def QL_to_K : Q_L →+* K :=
  QuadExt.map L_to_FS (by
    have hLx : ∀ i : Fin 3, L_to_FS (Lx i) = algebraMap S FS (MvPolynomial.X i) := fun i => by
      rw [Lx, L_to_FS_single]; fin_cases i <;> simp
    simp [P_L, PK, P, hLx])

lemma QL_to_K_injective : Function.Injective QL_to_K :=
  QuadExt.map_injective L_to_FS _ L_to_FS_injective

lemma isDomain_away (i : Fin 3) :
    IsDomain (HomogeneousLocalization.Away 𝒜 (prodGen {i})) :=
  (QL_to_K_injective.comp (toLaurent_injective (prodGen_mem {i})
    (isUnit_reesToQL_prodGen {i}))).isDomain (QL_to_K.comp (toLaurent _ _))

lemma dense_basicOpen_of_isDomain {B : Type} [CommRing B] [IsDomain B] {f : B} (hf : f ≠ 0) :
    Dense ((PrimeSpectrum.basicOpen f).carrier : Set (Spec (CommRingCat.of B))) := by
  rw [dense_iff_inter_open]
  intro W hW ⟨p, hp⟩
  obtain ⟨_, ⟨g, rfl⟩, hpg, hgW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hW
  have hg : g ≠ 0 := by
    rintro rfl; exact hpg (by simp)
  let pbot : PrimeSpectrum B := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨pbot, hgW ?_, ?_⟩
  · change g ∉ (⊥ : Ideal B); simpa using hg
  · change f ∉ (⊥ : Ideal B); simpa using hf

def ψAway (i : Fin 3) : R →+* HomogeneousLocalization.Away 𝒜 (prodGen {i}) :=
  (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (prodGen {i}))).comp
    e0.symm.toRingHom

lemma hpos_singleton (i : Fin 3) : 0 < ({i} : Finset (Fin 3)).card := by simp

lemma awayι_comp_π (i : Fin 3) :
    Proj.awayι 𝒜 (prodGen {i}) (prodGen_mem {i}) (hpos_singleton i) ≫ π =
      Spec.map (CommRingCat.ofHom (ψAway i)) := by
  unfold π ψAway
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

lemma awayι_preimage_rx (i : Fin 3) :
    Proj.awayι 𝒜 (prodGen {i}) (prodGen_mem {i}) (hpos_singleton i) ⁻¹ᵁ
      (π ⁻¹ᵁ (PrimeSpectrum.basicOpen rx : (Spec (CommRingCat.of R)).Opens)) =
      PrimeSpectrum.basicOpen (ψAway i rx) := by
  apply TopologicalSpace.Opens.ext
  ext q
  change π (Proj.awayι 𝒜 (prodGen {i}) (prodGen_mem {i}) (hpos_singleton i) q) ∈
      (PrimeSpectrum.basicOpen rx : (Spec (CommRingCat.of R)).Opens) ↔
    q ∈ PrimeSpectrum.basicOpen (ψAway i rx)
  rw [← Scheme.Hom.comp_apply, awayι_comp_π i]
  change PrimeSpectrum.comap (ψAway i) q ∈ PrimeSpectrum.basicOpen rx ↔
    q ∈ PrimeSpectrum.basicOpen (ψAway i rx)
  rfl

lemma ψAway_rx_ne (i : Fin 3) : ψAway i rx ≠ 0 := fun h0 => by
  have hL := congr_arg (toLaurent (prodGen {i}) (isUnit_reesToQL_prodGen {i})) h0
  rw [map_zero] at hL
  dsimp only [ψAway, RingHom.comp_apply] at hL
  rw [toLaurent_fromZeroRingHom, e0_symm_toRingHom_apply] at hL
  have h1 := congr_arg (fun u : Q_L => u.a.coeff (Pi.single 0 1)) hL
  have h2 : (R_to_QL rx).a = Lx 0 := by simp [R_to_QL, S_to_L, rx]
  rw [h2, Lx] at h1
  simp at h1

lemma preimage_rx_le_U0 :
    π ⁻¹ᵁ (PrimeSpectrum.basicOpen rx : (Spec (CommRingCat.of R)).Opens) ≤ U 0 := by
  intro p hp
  have hp_top : p ∈ (⨆ i : Fin 3, U i) := iSup_U_eq_top.symm ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp_top
  by_cases hi0 : i = 0
  · subst hi0; exact hi
  · have hi_range :
        p ∈ (Proj.awayι 𝒜 (prodGen {i}) (prodGen_mem {i}) (hpos_singleton i)).opensRange := by
      rw [Proj.opensRange_awayι, ← U_eq_basicOpen_singleton i]; exact hi
    obtain ⟨q, rfl⟩ := hi_range
    have hq : q ∈ PrimeSpectrum.basicOpen (ψAway i rx) := by
      rw [← awayι_preimage_rx i]; exact hp
    let ti : HomogeneousLocalization.Away 𝒜 (prodGen {i}) :=
      HomogeneousLocalization.Away.isLocalizationElem (prodGen_mem {i}) (gen_mem 0)
    have hdiv : ti ∣ ψAway i rx := by
      refine ⟨ψAway i (⟨MvPolynomial.X i, 0⟩ : R), ?_⟩
      apply toLaurent_injective (prodGen_mem {i}) (isUnit_reesToQL_prodGen {i})
      rw [map_mul]
      dsimp only [ψAway, RingHom.comp_apply]
      rw [toLaurent_fromZeroRingHom, toLaurent_fromZeroRingHom, e0_symm_toRingHom_apply,
        e0_symm_toRingHom_apply]
      have hti : toLaurent (prodGen {i}) (isUnit_reesToQL_prodGen {i}) ti *
          reesToQL (prodGen {i}) = reesToQL (gen 0) := by
        have := toLaurent_mk (prodGen_mem {i}) (isUnit_reesToQL_prodGen {i}) 1
          ((gen 0) ^ ({i} : Finset (Fin 3)).card)
          (by simpa using SetLike.pow_mem_graded 1 (gen_mem 0))
        simpa [ti, HomogeneousLocalization.Away.isLocalizationElem] using this
      have hti_val : toLaurent (prodGen {i}) (isUnit_reesToQL_prodGen {i}) ti =
          QuadExt.ofA P_L (Lx 0 * LxInv i) := by
        apply (isUnit_reesToQL_prodGen {i}).mul_left_inj.mp
        rw [hti, reesToQL_gen 0, reesToQL_prodGen, Finset.prod_singleton]
        apply QuadExt.ext
        · simp [mul_assoc, (mul_comm (LxInv i) (Lx i)).trans (Lx_mul_LxInv i)]
        · simp
      rw [hti_val]
      apply QuadExt.ext
      · change S_to_L (MvPolynomial.X 0) =
          Lx 0 * LxInv i * S_to_L (MvPolynomial.X i) + 0 * 0 * P_L
        have hS : ∀ k : Fin 3, S_to_L (MvPolynomial.X k) = Lx k := fun k => by simp [S_to_L]
        rw [hS 0, hS i, mul_zero, zero_mul, add_zero, mul_assoc,
          (mul_comm (LxInv i) (Lx i)).trans (Lx_mul_LxInv i), mul_one]
      · simp [R_to_QL, rx]
    have hq_ti : q ∈ PrimeSpectrum.basicOpen ti := by
      rcases hdiv with ⟨r, hr⟩
      intro hti_mem
      exact hq (hr ▸ Ideal.mul_mem_right r _ hti_mem)
    have hloc := HomogeneousLocalization.Away.isLocalization_mul
      (prodGen_mem {i}) (gen_mem 0) (x := prodGen {i} * gen 0) rfl (by simp)
    letI := (HomogeneousLocalization.awayMap 𝒜 (gen_mem 0) (x := prodGen {i} * gen 0) rfl).toAlgebra
    have hrange : Set.range (Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.awayMap 𝒜 (gen_mem 0) (x := prodGen {i} * gen 0) rfl))) =
        ((PrimeSpectrum.basicOpen ti).carrier : Set _) :=
      PrimeSpectrum.localization_away_comap_range
        (HomogeneousLocalization.Away 𝒜 (prodGen {i} * gen 0)) ti
    obtain ⟨q', hq'⟩ := hrange.symm.subset hq_ti
    rw [← hq', ← Scheme.Hom.comp_apply, Proj.SpecMap_awayMap_awayι]
    have hmem_prod : Proj.awayι 𝒜 (prodGen {i} * gen 0)
        (SetLike.mul_mem_graded (prodGen_mem {i}) (gen_mem 0)) (by simp) q' ∈
        Proj.basicOpen 𝒜 (prodGen {i} * gen 0) := by
      rw [← Proj.opensRange_awayι 𝒜 (prodGen {i} * gen 0)
        (SetLike.mul_mem_graded (prodGen_mem {i}) (gen_mem 0)) (by simp)]
      exact ⟨q', rfl⟩
    rw [Proj.basicOpen_mul] at hmem_prod
    exact hmem_prod.2

lemma bijective_ψAway0_loc :
    Function.Bijective (IsLocalization.Away.map
      (Localization.Away rx) (Localization.Away (ψAway 0 rx)) (ψAway 0) rx) := by
  let ψ0 := ψAway 0
  let locR := Localization.Away rx
  let locA := Localization.Away (ψ0 rx)
  let ψ_loc : locR →+* locA := IsLocalization.Away.map locR locA ψ0 rx
  have hψ_loc_eq : ∀ r : R, ψ_loc (algebraMap R locR r) = algebraMap _ locA (ψ0 r) :=
    fun r => IsLocalization.map_eq _ r
  have hunit_rx : IsUnit (algebraMap R locR (evalOne (prodGen {0}))) := by
    have : evalOne (prodGen {0}) = rx := by
      rw [evalOne_of_mem_𝒜 (prodGen_mem {0})]
      simp [prodGen, gen, xT, mkHom]
    rw [this]
    exact IsLocalization.Away.algebraMap_isUnit rx
  let invBase : HomogeneousLocalization.Away 𝒜 (prodGen {0}) →+* locR :=
    (IsLocalization.Away.lift (prodGen {0}) (g := (algebraMap R locR).comp evalOne) hunit_rx).comp
      (algebraMap (HomogeneousLocalization.Away 𝒜 (prodGen {0})) (Localization.Away (prodGen {0})))
  have hinvBase_ψ0 : ∀ r : R, invBase (ψ0 r) = algebraMap R locR r := fun r => by
    dsimp only [invBase, ψ0, ψAway, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
    change IsLocalization.Away.lift (prodGen {0}) hunit_rx (Localization.mk (e0.symm r).val 1) = _
    rw [Localization.mk_one_eq_algebraMap,
      IsLocalization.Away.lift_eq (S := Localization.Away (prodGen {0}))]
    change algebraMap R locR (evalOne (e0.symm r).val) = algebraMap R locR r
    rw [evalOne_of_mem_𝒜 (e0.symm r).prop]
    exact congr_arg (algebraMap R locR) (e0.apply_symm_apply r)
  have hunit_invBase : IsUnit (invBase (ψ0 rx)) := by
    rw [hinvBase_ψ0 rx]; exact IsLocalization.Away.algebraMap_isUnit rx
  let invLoc : locA →+* locR := IsLocalization.Away.lift (ψ0 rx) hunit_invBase
  have hleft : invLoc.comp ψ_loc = RingHom.id locR := by
    apply IsLocalization.ringHom_ext (Submonoid.powers rx)
    apply RingHom.ext; intro r
    change invLoc (ψ_loc (algebraMap R locR r)) = algebraMap R locR r
    rw [hψ_loc_eq, IsLocalization.Away.lift_eq (S := locA), hinvBase_ψ0]
  have hright : ψ_loc.comp invLoc = RingHom.id locA := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (ψ0 rx))
    apply RingHom.ext; intro z
    change ψ_loc (invLoc (algebraMap _ locA z)) = algebraMap _ locA z
    rw [IsLocalization.Away.lift_eq (S := locA)]
    obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 (prodGen_mem {0}) z
    have ha' : a ∈ 𝒜 (n * ({0} : Finset (Fin 3)).card) := by simpa [smul_eq_mul] using ha
    have hmul_invBase : invBase (HomogeneousLocalization.Away.mk 𝒜 (prodGen_mem {0}) n a ha) *
        algebraMap R locR rx ^ n = algebraMap R locR (evalOne a) := by
      have hfn : (prodGen {0}) ^ n ∈ Submonoid.powers (prodGen {0}) := ⟨n, rfl⟩
      change IsLocalization.Away.lift (prodGen {0}) (g := (algebraMap R locR).comp evalOne)
          hunit_rx (Localization.mk a ⟨_, hfn⟩) *
        algebraMap R locR rx ^ n = algebraMap R locR (evalOne a)
      have hlift : algebraMap R locR rx ^ n =
          IsLocalization.Away.lift (prodGen {0}) (g := (algebraMap R locR).comp evalOne) hunit_rx
            (algebraMap ReesA (Localization.Away (prodGen {0})) ((prodGen {0}) ^ n)) := by
        rw [IsLocalization.Away.lift_eq (S := Localization.Away (prodGen {0})), map_pow]
        congr 1
        change algebraMap R locR rx = algebraMap R locR (evalOne (prodGen {0}))
        rw [evalOne_of_mem_𝒜 (prodGen_mem {0})]; simp [prodGen, gen, xT, mkHom]
      rw [Localization.mk_eq_mk', hlift, ← map_mul, mul_comm]
      rw [show algebraMap ReesA (Localization.Away (prodGen {0})) ((prodGen {0}) ^ n) *
            IsLocalization.mk' (Localization.Away (prodGen {0})) a ⟨_, hfn⟩ =
            algebraMap ReesA (Localization.Away (prodGen {0})) a from
          IsLocalization.mk'_spec' (Localization.Away (prodGen {0})) a ⟨_, hfn⟩,
        IsLocalization.Away.lift_eq (S := Localization.Away (prodGen {0}))]
      rfl
    have hmul_z : HomogeneousLocalization.Away.mk 𝒜 (prodGen_mem {0}) n a ha * (ψ0 rx) ^ n =
        ψ0 (evalOne a) := by
      apply toLaurent_injective (prodGen_mem {0}) (isUnit_reesToQL_prodGen {0})
      rw [map_mul, map_pow]
      have hψrx : toLaurent (prodGen {0}) (isUnit_reesToQL_prodGen {0}) (ψ0 rx) =
          reesToQL (prodGen {0}) := by
        dsimp only [ψ0, ψAway, RingHom.comp_apply]
        rw [toLaurent_fromZeroRingHom, e0_symm_toRingHom_apply,
          reesToQL_prodGen, Finset.prod_singleton]
        apply QuadExt.ext <;> simp [R_to_QL, S_to_L, rx]
      rw [hψrx, toLaurent_mk (prodGen_mem {0}) (isUnit_reesToQL_prodGen {0}) n a ha']
      dsimp only [ψ0, ψAway, RingHom.comp_apply]
      rw [toLaurent_fromZeroRingHom, e0_symm_toRingHom_apply]; rfl
    apply ((IsLocalization.Away.algebraMap_isUnit (S := locA) (ψ0 rx)).pow n).mul_left_inj.mp
    have h1 : ψ_loc (invBase (HomogeneousLocalization.Away.mk 𝒜 (prodGen_mem {0}) n a ha)) *
        algebraMap _ locA (ψ0 rx) ^ n = ψ_loc (algebraMap R locR (evalOne a)) := by
      rw [← hψ_loc_eq rx, ← map_pow, ← map_mul, hmul_invBase]
    rw [h1, hψ_loc_eq, ← map_pow, ← map_mul, hmul_z]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨invLoc, fun x => congr_fun (congr_arg DFunLike.coe hleft) x,
      fun y => congr_fun (congr_arg DFunLike.coe hright) y⟩

lemma birationalOver_π :
    Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) := by
  let target : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen rx
  let source : (Proj 𝒜).Opens := π ⁻¹ᵁ target
  have hrx_ne : rx ≠ 0 := fun h => MvPolynomial.X_ne_zero 0 (congr_arg QuadExt.a h)
  have hdense_target : Dense (target : Set (Spec (CommRingCat.of R))) :=
    dense_basicOpen_of_isDomain hrx_ne
  have hdense_source : Dense (source : Set (Proj 𝒜)) := by
    rw [dense_iff_inter_open]
    intro W hW ⟨p, hp⟩
    have hp_top : p ∈ (⨆ i : Fin 3, U i) := iSup_U_eq_top.symm ▸ trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp_top
    haveI : IsDomain (HomogeneousLocalization.Away 𝒜 (prodGen {i})) := isDomain_away i
    let ιi := Proj.awayι 𝒜 (prodGen {i}) (prodGen_mem {i}) (hpos_singleton i)
    have hhi : p ∈ ιi.opensRange := by
      rw [Proj.opensRange_awayι, ← U_eq_basicOpen_singleton i]; exact hi
    obtain ⟨q, rfl⟩ := hhi
    have hW' : IsOpen (ιi ⁻¹' W) := hW.preimage ιi.continuous
    have hdense_i := dense_basicOpen_of_isDomain (ψAway_rx_ne i)
    obtain ⟨q', hq'W, hq's⟩ :=
      (dense_iff_inter_open.mp hdense_i) (ιi ⁻¹' W) hW' ⟨q, hp⟩
    refine ⟨ιi q', hq'W, ?_⟩
    have : q' ∈ ιi ⁻¹ᵁ source := by rw [awayι_preimage_rx i]; exact hq's
    exact this
  let ψ0 := ψAway 0
  let locR := Localization.Away rx
  let locA := Localization.Away (ψ0 rx)
  let ψ_loc : locR →+* locA := IsLocalization.Away.map locR locA ψ0 rx
  let eqvLoc : locR ≃+* locA := RingEquiv.ofBijective ψ_loc bijective_ψAway0_loc
  haveI : IsIso (CommRingCat.ofHom ψ_loc) := eqvLoc.toCommRingCatIso.isIso_hom
  let ι0 := Proj.awayι 𝒜 (prodGen {0}) (prodGen_mem {0}) (hpos_singleton 0)
  let j_target : Spec (CommRingCat.of locR) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R locR))
  let j_source : Spec (CommRingCat.of locA) ⟶ Proj 𝒜 :=
    Spec.map (CommRingCat.ofHom (algebraMap _ locA)) ≫ ι0
  haveI : IsOpenImmersion j_target := AlgebraicGeometry.IsOpenImmersion.of_isLocalization rx
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap
      (HomogeneousLocalization.Away 𝒜 (prodGen {0})) locA))) :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization (ψ0 rx)
  haveI : IsOpenImmersion j_source := IsOpenImmersion.comp _ _
  have hrange_target : Set.range j_target = Set.range target.ι := by
    rw [Scheme.Opens.range_ι]
    exact PrimeSpectrum.localization_away_comap_range locR rx
  have hrange_source : Set.range j_source = Set.range source.ι := by
    rw [Scheme.Opens.range_ι]
    have hr : j_source.opensRange = source := by
      rw [Scheme.Hom.opensRange_comp]
      have h1 : (Spec.map (CommRingCat.ofHom (algebraMap
          (HomogeneousLocalization.Away 𝒜 (prodGen {0})) locA))).opensRange =
          PrimeSpectrum.basicOpen (ψ0 rx) :=
        TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range locA (ψ0 rx))
      rw [h1, ← awayι_preimage_rx 0, ι0.image_preimage_eq_opensRange_inf, Proj.opensRange_awayι,
        ← U_eq_basicOpen_singleton 0, inf_eq_right.mpr preimage_rx_le_U0]
    exact congr_arg TopologicalSpace.Opens.carrier hr
  let e_target : Spec (CommRingCat.of locR) ≅ target.toScheme :=
    IsOpenImmersion.isoOfRangeEq j_target target.ι hrange_target
  let e_source : Spec (CommRingCat.of locA) ≅ source.toScheme :=
    IsOpenImmersion.isoOfRangeEq j_source source.ι hrange_source
  let pIso : (Proj 𝒜).PartialIso (Spec (CommRingCat.of R)) := {
    source := source
    dense_source := hdense_source
    target := target
    dense_target := hdense_target
    iso := e_source.symm ≪≫ asIso (Spec.map (CommRingCat.ofHom ψ_loc)) ≪≫ e_target
  }
  refine ⟨pIso, ?_⟩
  change e_source.inv ≫ Spec.map (CommRingCat.ofHom ψ_loc) ≫ e_target.hom ≫ target.ι ≫ 𝟙 _ =
    source.ι ≫ π
  rw [Category.comp_id, IsOpenImmersion.isoOfRangeEq_hom_fac]
  have hsq : Spec.map (CommRingCat.ofHom ψ_loc) ≫ j_target = j_source ≫ π := by
    dsimp only [j_target, j_source]
    rw [Category.assoc, awayι_comp_π 0, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro r
    change ψ_loc (algebraMap R locR r) = algebraMap _ locA (ψ0 r)
    exact IsLocalization.map_eq _ r
  rw [hsq, ← Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac]

end OMA.P_mo_321341

end
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321341.main) := by
  intro h
  have hrat : OMA.S_mo_321341.HasRationalSingularities OMA.P_mo_321341.R :=
    ⟨AlgebraicGeometry.Proj OMA.P_mo_321341.𝒜, OMA.P_mo_321341.π,
      OMA.P_mo_321341.smooth_π_comp_sX,
      OMA.P_mo_321341.isProper_π,
      OMA.P_mo_321341.birationalOver_π,
      OMA.P_mo_321341.bijective_π_app_top,
      3, OMA.P_mo_321341.U,
      OMA.P_mo_321341.isAffineOpen_U,
      OMA.P_mo_321341.iSup_U_eq_top,
      OMA.P_mo_321341.cechVanishes_U⟩
  have hnorm := h OMA.P_mo_321341.R hrat OMA.P_mo_321341.maxIdeal
    OMA.P_mo_321341.maxIdeal_isPrime OMA.P_mo_321341.maxIdeal_height_ge_three
  exact OMA.P_mo_321341.not_isIntegrallyClosed_blowup
    (hnorm OMA.P_mo_321341.rx OMA.P_mo_321341.rx_mem_maxIdeal OMA.P_mo_321341.rx_ne_zero)
