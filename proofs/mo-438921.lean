import OMAStatements.S_mo_438921

open OMA.S_mo_438921 CategoryTheory

namespace OMA.P_mo_438921

/-! ### Part 1: The square-zero ring `S[ε₁, ε₂]/(ε₁², ε₁ε₂, ε₂²)` -/

structure SqZero2 (S : Type) where
  a : S
  b : S
  c : S

namespace SqZero2

variable {S : Type}

lemma ext {x y : SqZero2 S} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

section CommRing
variable [CommRing S]

instance : Zero (SqZero2 S) := ⟨⟨0, 0, 0⟩⟩
instance : One (SqZero2 S) := ⟨⟨1, 0, 0⟩⟩
instance : Add (SqZero2 S) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg (SqZero2 S) := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Sub (SqZero2 S) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
instance : Mul (SqZero2 S) :=
  ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a⟩⟩
instance : SMul ℕ (SqZero2 S) := ⟨fun n x => ⟨n • x.a, n • x.b, n • x.c⟩⟩
instance : SMul ℤ (SqZero2 S) := ⟨fun n x => ⟨n • x.a, n • x.b, n • x.c⟩⟩

@[simp] lemma zero_a : (0 : SqZero2 S).a = 0 := rfl
@[simp] lemma zero_b : (0 : SqZero2 S).b = 0 := rfl
@[simp] lemma zero_c : (0 : SqZero2 S).c = 0 := rfl
@[simp] lemma one_a : (1 : SqZero2 S).a = 1 := rfl
@[simp] lemma one_b : (1 : SqZero2 S).b = 0 := rfl
@[simp] lemma one_c : (1 : SqZero2 S).c = 0 := rfl
@[simp] lemma add_a (x y : SqZero2 S) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : SqZero2 S) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : SqZero2 S) : (x + y).c = x.c + y.c := rfl
@[simp] lemma neg_a (x : SqZero2 S) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : SqZero2 S) : (-x).b = -x.b := rfl
@[simp] lemma neg_c (x : SqZero2 S) : (-x).c = -x.c := rfl
@[simp] lemma sub_a (x y : SqZero2 S) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : SqZero2 S) : (x - y).b = x.b - y.b := rfl
@[simp] lemma sub_c (x y : SqZero2 S) : (x - y).c = x.c - y.c := rfl
@[simp] lemma mul_a (x y : SqZero2 S) : (x * y).a = x.a * y.a := rfl
@[simp] lemma mul_b (x y : SqZero2 S) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[simp] lemma mul_c (x y : SqZero2 S) : (x * y).c = x.a * y.c + x.c * y.a := rfl

instance : CommRing (SqZero2 S) where
  add_assoc x y z := by apply ext <;> simp <;> ring
  zero_add x := by apply ext <;> simp
  add_zero x := by apply ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply ext <;> simp
  add_comm x y := by apply ext <;> simp <;> ring
  mul_assoc x y z := by apply ext <;> simp <;> ring
  one_mul x := by apply ext <;> simp
  mul_one x := by apply ext <;> simp
  left_distrib x y z := by apply ext <;> simp <;> ring
  right_distrib x y z := by apply ext <;> simp <;> ring
  zero_mul x := by apply ext <;> simp
  mul_zero x := by apply ext <;> simp
  mul_comm x y := by apply ext <;> simp <;> ring
  sub_eq_add_neg x y := by apply ext <;> simp [sub_eq_add_neg]

def inl : S →+* SqZero2 S where
  toFun s := ⟨s, 0, 0⟩
  map_one' := rfl
  map_mul' x y := by apply ext <;> simp
  map_zero' := rfl
  map_add' x y := by apply ext <;> simp

@[simp] lemma inl_a (s : S) : (inl s).a = s := rfl
@[simp] lemma inl_b (s : S) : (inl s).b = 0 := rfl
@[simp] lemma inl_c (s : S) : (inl s).c = 0 := rfl

def projA : SqZero2 S →+* S where
  toFun x := x.a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Algebra S (SqZero2 S) := RingHom.toAlgebra inl

@[simp] lemma algebraMap_a (s : S) : (algebraMap S (SqZero2 S) s).a = s := rfl
@[simp] lemma algebraMap_b (s : S) : (algebraMap S (SqZero2 S) s).b = 0 := rfl
@[simp] lemma algebraMap_c (s : S) : (algebraMap S (SqZero2 S) s).c = 0 := rfl
@[simp] lemma smul_a (s : S) (x : SqZero2 S) : (s • x).a = s * x.a := rfl
@[simp] lemma smul_b (s : S) (x : SqZero2 S) : (s • x).b = s * x.b := by
  change (inl s * x).b = s * x.b; simp [inl]
@[simp] lemma smul_c (s : S) (x : SqZero2 S) : (s • x).c = s * x.c := by
  change (inl s * x).c = s * x.c; simp [inl]

def linearEquivFin3 : SqZero2 S ≃ₗ[S] (Fin 3 → S) where
  toFun x i := match i with
    | ⟨0, _⟩ => x.a
    | ⟨1, _⟩ => x.b
    | ⟨2, _⟩ => x.c
  invFun f := ⟨f 0, f 1, f 2⟩
  left_inv x := by apply ext <;> rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' s x := by
    funext i
    fin_cases i <;> simp

instance : Module.Finite S (SqZero2 S) :=
  Module.Finite.equiv linearEquivFin3.symm

instance [IsNoetherianRing S] : IsNoetherianRing (SqZero2 S) :=
  isNoetherian_of_tower S (inferInstance : IsNoetherian S (SqZero2 S))

lemma isUnit_iff {x : SqZero2 S} : IsUnit x ↔ IsUnit x.a := by
  constructor
  · rintro ⟨u, rfl⟩
    exact isUnit_iff_exists_inv.mpr ⟨(u⁻¹ : (SqZero2 S)ˣ).1.a, congrArg SqZero2.a u.mul_inv⟩
  · rintro ⟨u, hu⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : Sˣ), -(u⁻¹ : Sˣ) ^ 2 * x.b, -(u⁻¹ : Sˣ) ^ 2 * x.c⟩, ?_⟩
    apply ext
    · simp [← hu]
    · simp only [mul_b, one_b, ← hu]
      have h1 : (u : S) * (u⁻¹ : Sˣ) = 1 := Units.mul_inv u
      calc (u : S) * (-(u⁻¹ : Sˣ) ^ 2 * x.b) + x.b * (u⁻¹ : Sˣ)
          = -((u : S) * (u⁻¹ : Sˣ)) * (u⁻¹ : Sˣ) * x.b + x.b * (u⁻¹ : Sˣ) := by ring
        _ = 0 := by rw [h1]; ring
    · simp only [mul_c, one_c, ← hu]
      have h1 : (u : S) * (u⁻¹ : Sˣ) = 1 := Units.mul_inv u
      calc (u : S) * (-(u⁻¹ : Sˣ) ^ 2 * x.c) + x.c * (u⁻¹ : Sˣ)
          = -((u : S) * (u⁻¹ : Sˣ)) * (u⁻¹ : Sˣ) * x.c + x.c * (u⁻¹ : Sˣ) := by ring
        _ = 0 := by rw [h1]; ring

instance [Nontrivial S] : Nontrivial (SqZero2 S) :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg SqZero2.a h)⟩⟩

instance [IsLocalRing S] : IsLocalRing (SqZero2 S) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    simp only [isUnit_iff, sub_a, one_a]
    exact IsLocalRing.isUnit_or_isUnit_one_sub_self x.a

def map {T : Type} [CommRing T] (f : S →+* T) : SqZero2 S →+* SqZero2 T where
  toFun x := ⟨f x.a, f x.b, f x.c⟩
  map_one' := by apply ext <;> simp
  map_mul' x y := by apply ext <;> simp
  map_zero' := by apply ext <;> simp
  map_add' x y := by apply ext <;> simp

@[simp] lemma map_a {T : Type} [CommRing T] (f : S →+* T) (x : SqZero2 S) :
    (map f x).a = f x.a := rfl
@[simp] lemma map_b {T : Type} [CommRing T] (f : S →+* T) (x : SqZero2 S) :
    (map f x).b = f x.b := rfl
@[simp] lemma map_c {T : Type} [CommRing T] (f : S →+* T) (x : SqZero2 S) :
    (map f x).c = f x.c := rfl

lemma pow_inl (s : S) (n : ℕ) : (inl s) ^ n = inl (s ^ n) :=
  (map_pow inl s n).symm

end CommRing
end SqZero2

/-! ### Part 2: Two power series algebraically independent over `ℚ(X)` -/

abbrev PS : Type := PowerSeries ℚ
abbrev L : Type := FractionRing PS

lemma ps_uncountable : ¬ Countable PS := by
  intro h
  have hinj : Function.Injective (fun (f : ℕ → Bool) =>
      (PowerSeries.mk fun n => if f n then (1 : ℚ) else 0 : PS)) := by
    intro f g hfg
    funext n
    have hn := congrArg (PowerSeries.coeff n) hfg
    simp only [PowerSeries.coeff_mk] at hn
    cases hf : f n <;> cases hg : g n <;> simp_all
  have : Countable (ℕ → Bool) := Function.Injective.countable hinj
  exact not_countable_nat_to_bool this
where
  not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
    intro h
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
    let g : ℕ → Bool := fun n => !(e n n)
    obtain ⟨k, hk⟩ := he g
    have := congrFun hk k
    simp [g] at this

instance countable_polynomial {R : Type} [Semiring R] [Countable R] : Countable (Polynomial R) := by
  classical
  refine Function.Injective.countable
    (f := fun p : Polynomial R => p.support.image fun n => (n, p.coeff n)) ?_
  intro p q hpq
  dsimp only at hpq
  ext n
  by_cases hpn : p.coeff n = 0
  · rw [hpn]
    by_contra hqn
    have hmem : (n, q.coeff n) ∈ q.support.image fun k => (k, q.coeff k) :=
      Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr (Ne.symm hqn))
    rw [← hpq, Finset.mem_image] at hmem
    obtain ⟨k, -, hkn⟩ := hmem
    rcases Prod.mk.inj hkn with ⟨rfl, hc⟩
    exact hqn (hpn.symm.trans hc)
  · have hmem : (n, p.coeff n) ∈ p.support.image fun k => (k, p.coeff k) :=
      Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hpn)
    rw [hpq, Finset.mem_image] at hmem
    obtain ⟨k, -, hkn⟩ := hmem
    rcases Prod.mk.inj hkn with ⟨rfl, hc⟩
    exact hc.symm

lemma exists_transcendental_in_PS (K : Subfield L) [Countable K] :
    ∃ g : PS, ∀ p : Polynomial K, p ≠ 0 → Polynomial.aeval (algebraMap PS L g) p ≠ 0 := by
  classical
  have hS : Set.Countable (⋃ (p : {p : Polynomial K // p ≠ 0}),
      {x : L | Polynomial.aeval x p.1 = 0}) := by
    refine Set.countable_iUnion fun ⟨p, hp⟩ => ?_
    have hmap : p.map (algebraMap K L) ≠ 0 :=
      Polynomial.map_ne_zero hp
    refine Set.Finite.countable ((p.map (algebraMap K L)).roots.toFinset.finite_toSet.subset ?_)
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap,
      Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact hx
  have hpre : Set.Countable {g : PS | algebraMap PS L g ∈
      ⋃ (p : {p : Polynomial K // p ≠ 0}), {x : L | Polynomial.aeval x p.1 = 0}} :=
    hS.preimage (IsFractionRing.injective PS L)
  have hne : (Set.univ \ {g : PS | algebraMap PS L g ∈
      ⋃ (p : {p : Polynomial K // p ≠ 0}), {x : L | Polynomial.aeval x p.1 = 0}}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
    have : Set.Countable (Set.univ : Set PS) := hpre.mono hempty
    exact ps_uncountable (Set.countable_univ_iff.mp this)
  obtain ⟨g, -, hg⟩ := hne
  refine ⟨g, fun p hp hzero => hg ?_⟩
  exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hzero⟩

lemma X_transcendental_over_rat :
    Function.Injective (Polynomial.aeval (R := ℚ) (algebraMap PS L PowerSeries.X)) := by
  have hmap (r : Polynomial ℚ) : Polynomial.aeval (R := ℚ) (algebraMap PS L PowerSeries.X) r =
      algebraMap PS L (Polynomial.aeval (R := ℚ) (PowerSeries.X : PS) r) := by
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow,
        ← IsScalarTower.algebraMap_apply ℚ PS L a]
  intro p q hpq
  rw [hmap p, hmap q] at hpq
  have h3 := IsFractionRing.injective PS L hpq
  ext n
  have hcoeff (r : Polynomial ℚ) :
      PowerSeries.coeff n (Polynomial.aeval (PowerSeries.X : PS) r) = r.coeff n := by
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]
    | monomial m a =>
      simp only [Polynomial.aeval_monomial, Polynomial.coeff_monomial,
        PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases h : m = n
      · subst h; simp
      · have h' : n ≠ m := Ne.symm h
        simp [h, h']
  rw [← hcoeff p, ← hcoeff q, h3]

lemma countable_fractionRing {R : Type} [CommRing R] [IsDomain R] [Countable R] :
    Countable (FractionRing R) := by
  have hsurj : Function.Surjective (fun p : R × nonZeroDivisors R => Localization.mk p.1 p.2) := by
    intro x
    induction x using Localization.induction_on with
    | H p => exact ⟨p, rfl⟩
  exact hsurj.countable

lemma exists_two_indep_PS :
    ∃ (g₁ g₂ : PS),
      Function.Injective (MvPolynomial.eval₂ (algebraMap ℚ L)
        (![algebraMap PS L PowerSeries.X, algebraMap PS L g₁, algebraMap PS L g₂] : Fin 3 → L)) := by
  let xL : L := algebraMap PS L PowerSeries.X
  let ev₁ : MvPolynomial (Fin 1) ℚ →+* L :=
    MvPolynomial.eval₂Hom (algebraMap ℚ L) ![xL]
  have hev₁_inj : Function.Injective ev₁ := by
    intro p q hpq
    let e₁ : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] Polynomial ℚ :=
      MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)
    have hcomp : ∀ r : MvPolynomial (Fin 1) ℚ,
        ev₁ r = Polynomial.aeval xL (e₁ r) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp [ev₁, e₁]
      | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]
      | mul_X r i hr =>
        fin_cases i
        rw [map_mul, map_mul, map_mul, hr]
        congr 1
        simp [ev₁, e₁]
    apply e₁.injective
    apply X_transcendental_over_rat
    rw [← hcomp p, ← hcomp q, hpq]
  let f₁ : FractionRing (MvPolynomial (Fin 1) ℚ) →+* L := IsFractionRing.lift hev₁_inj
  let K₀ : Subfield L := f₁.fieldRange
  have : Countable (MvPolynomial (Fin 1) ℚ) :=
    Function.Injective.countable (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).injective
  have : Countable (FractionRing (MvPolynomial (Fin 1) ℚ)) := countable_fractionRing
  have : Countable K₀ :=
    Function.Surjective.countable (f := fun z => (⟨f₁ z, ⟨z, rfl⟩⟩ : K₀)) fun ⟨_, z, hz⟩ =>
      ⟨z, Subtype.ext hz⟩
  obtain ⟨g₁, hg₁⟩ := exists_transcendental_in_PS K₀
  let g₁L : L := algebraMap PS L g₁
  let ev₂ : MvPolynomial (Fin 2) ℚ →+* L :=
    MvPolynomial.eval₂Hom (algebraMap ℚ L) ![xL, g₁L]
  have hev₁_mem : ∀ r : MvPolynomial (Fin 1) ℚ, ev₁ r ∈ K₀ := fun r =>
    ⟨algebraMap _ _ r, IsFractionRing.lift_algebraMap hev₁_inj r⟩
  have hev₂_inj : Function.Injective ev₂ := by
    let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let e₂ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
      (MvPolynomial.renameEquiv ℚ sw).trans (MvPolynomial.finSuccEquiv ℚ 1)
    have hcomp : ∀ r : MvPolynomial (Fin 2) ℚ,
        ev₂ r = Polynomial.aeval g₁L ((e₂ r).map (ev₁.codRestrict K₀ hev₁_mem)) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a =>
        have he2C : e₂ (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
        rw [he2C, Polynomial.map_C, Polynomial.aeval_C]
        change ev₂ (MvPolynomial.C a) = ev₁ (MvPolynomial.C a)
        simp [ev₂, ev₁]
      | add r₁ r₂ h₁ h₂ => simp [h₁, h₂, Polynomial.map_add]
      | mul_X r i hr =>
        fin_cases i
        · have hsw0 : sw 0 = Fin.succ 0 := by decide
          rw [map_mul, map_mul, Polynomial.map_mul, map_mul, hr]
          congr 1
          have he2 : e₂ (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
            simp only [e₂, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
              MvPolynomial.rename_X, hsw0, MvPolynomial.finSuccEquiv_X_succ]
          change ev₂ (MvPolynomial.X 0) =
            Polynomial.aeval g₁L ((e₂ (MvPolynomial.X 0)).map (ev₁.codRestrict K₀ hev₁_mem))
          rw [he2, Polynomial.map_C, Polynomial.aeval_C]
          change ev₂ (MvPolynomial.X 0) = ev₁ (MvPolynomial.X 0)
          simp [ev₂, ev₁]
        · have hsw1 : sw 1 = 0 := by decide
          rw [map_mul, map_mul, Polynomial.map_mul, map_mul, hr]
          congr 1
          simp [ev₂, e₂, hsw1, MvPolynomial.finSuccEquiv_X_zero]
    rw [injective_iff_map_eq_zero]
    intro r hr
    rw [hcomp r] at hr
    by_contra hr0
    have he₂0 : e₂ r ≠ 0 := fun h => hr0 (e₂.injective (by simpa using h))
    have hmap0 : (e₂ r).map (ev₁.codRestrict K₀ hev₁_mem) ≠ 0 := by
      intro h
      apply he₂0
      apply Polynomial.ext; intro n
      have hn := congrArg (fun p => p.coeff n) h
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
      rw [Polynomial.coeff_zero]
      exact hev₁_inj ((congrArg Subtype.val hn).trans (map_zero ev₁).symm)
    exact hg₁ _ hmap0 hr
  let f₂ : FractionRing (MvPolynomial (Fin 2) ℚ) →+* L := IsFractionRing.lift hev₂_inj
  let K₁ : Subfield L := f₂.fieldRange
  have : Countable (MvPolynomial (Fin 2) ℚ) :=
    Function.Injective.countable (MvPolynomial.finSuccEquiv ℚ 1).injective
  have : Countable (FractionRing (MvPolynomial (Fin 2) ℚ)) := countable_fractionRing
  have : Countable K₁ :=
    Function.Surjective.countable (f := fun z => (⟨f₂ z, ⟨z, rfl⟩⟩ : K₁)) fun ⟨_, z, hz⟩ =>
      ⟨z, Subtype.ext hz⟩
  obtain ⟨g₂, hg₂⟩ := exists_transcendental_in_PS K₁
  let g₂L : L := algebraMap PS L g₂
  refine ⟨g₁, g₂, ?_⟩
  let ev₃ : MvPolynomial (Fin 3) ℚ →+* L :=
    MvPolynomial.eval₂Hom (algebraMap ℚ L) ![xL, g₁L, g₂L]
  have hev₂_mem : ∀ r : MvPolynomial (Fin 2) ℚ, ev₂ r ∈ K₁ := fun r =>
    ⟨algebraMap _ _ r, IsFractionRing.lift_algebraMap hev₂_inj r⟩
  have hev₃_inj : Function.Injective ev₃ := by
    let sw : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
    let e₃ : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
      (MvPolynomial.renameEquiv ℚ sw).trans (MvPolynomial.finSuccEquiv ℚ 2)
    let sw₂ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let ev₂' : MvPolynomial (Fin 2) ℚ →+* L :=
      ev₂.comp (MvPolynomial.renameEquiv ℚ sw₂).toRingHom
    have hev₂'_inj : Function.Injective ev₂' :=
      hev₂_inj.comp (MvPolynomial.renameEquiv ℚ sw₂).injective
    have hev₂'_mem : ∀ r, ev₂' r ∈ K₁ := fun r => hev₂_mem _
    have hcomp : ∀ r : MvPolynomial (Fin 3) ℚ,
        ev₃ r = Polynomial.aeval g₂L ((e₃ r).map (ev₂'.codRestrict K₁ hev₂'_mem)) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a =>
        have he3C : e₃ (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
        rw [he3C, Polynomial.map_C, Polynomial.aeval_C]
        change ev₃ (MvPolynomial.C a) = ev₂ (MvPolynomial.rename sw₂ (MvPolynomial.C a))
        simp [ev₃, ev₂]
      | add r₁ r₂ h₁ h₂ => simp [h₁, h₂, Polynomial.map_add]
      | mul_X r i hr =>
        fin_cases i
        · have hsw0 : sw 0 = Fin.succ 1 := by decide
          have hsw₂1 : sw₂ 1 = 0 := by decide
          rw [map_mul, map_mul, Polynomial.map_mul, map_mul, hr]
          congr 1
          have he3 : e₃ (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 1) := by
            simp only [e₃, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
              MvPolynomial.rename_X, hsw0, MvPolynomial.finSuccEquiv_X_succ]
          change ev₃ (MvPolynomial.X 0) =
            Polynomial.aeval g₂L ((e₃ (MvPolynomial.X 0)).map (ev₂'.codRestrict K₁ hev₂'_mem))
          rw [he3, Polynomial.map_C, Polynomial.aeval_C]
          change ev₃ (MvPolynomial.X 0) = ev₂ (MvPolynomial.rename sw₂ (MvPolynomial.X 1))
          simp [ev₃, ev₂, hsw₂1]
        · have hsw1 : sw 1 = Fin.succ 0 := by decide
          have hsw₂0 : sw₂ 0 = 1 := by decide
          rw [map_mul, map_mul, Polynomial.map_mul, map_mul, hr]
          congr 1
          have he3 : e₃ (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by
            simp only [e₃, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
              MvPolynomial.rename_X, hsw1, MvPolynomial.finSuccEquiv_X_succ]
          change ev₃ (MvPolynomial.X 1) =
            Polynomial.aeval g₂L ((e₃ (MvPolynomial.X 1)).map (ev₂'.codRestrict K₁ hev₂'_mem))
          rw [he3, Polynomial.map_C, Polynomial.aeval_C]
          change ev₃ (MvPolynomial.X 1) = ev₂ (MvPolynomial.rename sw₂ (MvPolynomial.X 0))
          simp [ev₃, ev₂, hsw₂0]
        · have hsw2 : sw 2 = 0 := by decide
          rw [map_mul, map_mul, Polynomial.map_mul, map_mul, hr]
          congr 1
          simp [ev₃, e₃, hsw2, MvPolynomial.finSuccEquiv_X_zero]
    rw [injective_iff_map_eq_zero]
    intro r hr
    rw [hcomp r] at hr
    by_contra hr0
    have he₃0 : e₃ r ≠ 0 := fun h => hr0 (e₃.injective (by simpa using h))
    have hmap0 : (e₃ r).map (ev₂'.codRestrict K₁ hev₂'_mem) ≠ 0 := by
      intro h
      apply he₃0
      apply Polynomial.ext; intro n
      have hn := congrArg (fun p => p.coeff n) h
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
      rw [Polynomial.coeff_zero]
      exact hev₂'_inj ((congrArg Subtype.val hn).trans (map_zero ev₂').symm)
    exact hg₂ _ hmap0 hr
  exact hev₃_inj

/-! ### Part 3: Derivations on `FractionRing (MvPolynomial (Fin 3) ℚ)` and the ring `A` -/

abbrev Poly3 : Type := MvPolynomial (Fin 3) ℚ
abbrev Frac3 : Type := FractionRing Poly3

noncomputable def liftDeriv (d : Poly3 →ₗ[ℚ] Poly3)
    (hd : ∀ a b, d (a * b) = a * d b + b * d a) : Frac3 → Frac3 :=
  fun z => Localization.liftOn z
    (fun a s =>
      (algebraMap Poly3 Frac3 (s.1 * d a - a * d s.1)) /
        (algebraMap Poly3 Frac3 s.1) ^ 2)
    (by
      intro a₁ a₂ s₁ s₂ h
      rw [Localization.r_iff_exists] at h
      obtain ⟨c, hc⟩ := h
      have hs₁ : algebraMap Poly3 Frac3 s₁.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s₁.2
      have hs₂ : algebraMap Poly3 Frac3 s₂.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s₂.2
      have hc0 : c.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
      have hrel : s₂.1 * a₁ = s₁.1 * a₂ := mul_left_cancel₀ hc0 (by linear_combination hc)
      have hdrel := congrArg d hrel
      simp only [hd] at hdrel
      rw [div_eq_div_iff (pow_ne_zero 2 hs₁) (pow_ne_zero 2 hs₂)]
      have h1 : algebraMap Poly3 Frac3 (s₂.1 * a₁) = algebraMap Poly3 Frac3 (s₁.1 * a₂) :=
        congrArg (algebraMap Poly3 Frac3) hrel
      have h2 : algebraMap Poly3 Frac3 (s₂.1 * d a₁ + a₁ * d s₂.1) =
          algebraMap Poly3 Frac3 (s₁.1 * d a₂ + a₂ * d s₁.1) :=
        congrArg (algebraMap Poly3 Frac3) hdrel
      simp only [map_sub, map_add, map_mul] at h1 h2 ⊢
      linear_combination
        (algebraMap Poly3 Frac3 s₁.1) * (algebraMap Poly3 Frac3 s₂.1) * h2 -
        (algebraMap Poly3 Frac3 s₁.1 * algebraMap Poly3 Frac3 (d s₂.1) +
          algebraMap Poly3 Frac3 s₂.1 * algebraMap Poly3 Frac3 (d s₁.1)) * h1)

lemma liftDeriv_mk (d : Poly3 →ₗ[ℚ] Poly3) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (a : Poly3) (s : nonZeroDivisors Poly3) :
    liftDeriv d hd (Localization.mk a s) =
      (algebraMap Poly3 Frac3 (s.1 * d a - a * d s.1)) / (algebraMap Poly3 Frac3 s.1) ^ 2 :=
  rfl

lemma liftDeriv_algebraMap (d : Poly3 →ₗ[ℚ] Poly3)
    (hd : ∀ a b, d (a * b) = a * d b + b * d a) (a : Poly3) :
    liftDeriv d hd (algebraMap Poly3 Frac3 a) = algebraMap Poly3 Frac3 (d a) := by
  have hd1 : d 1 = 0 := by
    have := hd 1 1
    simp only [mul_one, one_mul] at this
    linear_combination -this
  have : algebraMap Poly3 Frac3 a = Localization.mk a 1 := by
    simp
  rw [this, liftDeriv_mk]
  simp [hd1]

lemma liftDeriv_add (d : Poly3 →ₗ[ℚ] Poly3) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (x y : Frac3) :
    liftDeriv d hd (x + y) = liftDeriv d hd x + liftDeriv d hd y := by
  induction x using Localization.induction_on with
  | H p =>
    induction y using Localization.induction_on with
    | H q =>
      rcases p with ⟨a, s⟩
      rcases q with ⟨b, t⟩
      rw [Localization.add_mk, liftDeriv_mk, liftDeriv_mk, liftDeriv_mk]
      have hs : algebraMap Poly3 Frac3 s.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
      have ht : algebraMap Poly3 Frac3 t.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors t.2
      simp only [Submonoid.coe_mul, map_add, hd, map_sub, map_mul]
      field_simp [hs, ht]
      ring

lemma liftDeriv_mul (d : Poly3 →ₗ[ℚ] Poly3) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (x y : Frac3) :
    liftDeriv d hd (x * y) = x * liftDeriv d hd y + y * liftDeriv d hd x := by
  induction x using Localization.induction_on with
  | H p =>
    induction y using Localization.induction_on with
    | H q =>
      rcases p with ⟨a, s⟩
      rcases q with ⟨b, t⟩
      rw [Localization.mk_mul, liftDeriv_mk, liftDeriv_mk, liftDeriv_mk]
      have hs : algebraMap Poly3 Frac3 s.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
      have ht : algebraMap Poly3 Frac3 t.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors t.2
      have hmk1 : Localization.mk a s =
          algebraMap Poly3 Frac3 a / algebraMap Poly3 Frac3 s.1 := by
        rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
      have hmk2 : Localization.mk b t =
          algebraMap Poly3 Frac3 b / algebraMap Poly3 Frac3 t.1 := by
        rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
      rw [hmk1, hmk2]
      simp only [Submonoid.coe_mul, hd, map_sub, map_add, map_mul]
      field_simp [hs, ht]
      ring

lemma liftDeriv_zero (d : Poly3 →ₗ[ℚ] Poly3) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    liftDeriv d hd 0 = 0 := by
  have := liftDeriv_algebraMap d hd 0
  simpa using this

lemma liftDeriv_neg (d : Poly3 →ₗ[ℚ] Poly3) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (x : Frac3) : liftDeriv d hd (-x) = -liftDeriv d hd x := by
  have h := liftDeriv_add d hd x (-x)
  rw [add_neg_cancel, liftDeriv_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma liftDeriv_inv (d : Poly3 →ₗ[ℚ] Poly3) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    {x : Frac3} (hx : x ≠ 0) :
    liftDeriv d hd x⁻¹ = -(x⁻¹ ^ 2) * liftDeriv d hd x := by
  have h1 : liftDeriv d hd (1 : Frac3) = 0 := by
    have := liftDeriv_mul d hd 1 1
    simp only [mul_one, one_mul] at this
    linear_combination -this
  have h := liftDeriv_mul d hd x x⁻¹
  rw [mul_inv_cancel₀ hx, h1] at h
  have h' : x * liftDeriv d hd x⁻¹ = -x⁻¹ * liftDeriv d hd x := by
    linear_combination -h
  calc liftDeriv d hd x⁻¹ = x⁻¹ * (x * liftDeriv d hd x⁻¹) := by field_simp [hx]
    _ = x⁻¹ * (-x⁻¹ * liftDeriv d hd x) := by rw [h']
    _ = -(x⁻¹ ^ 2) * liftDeriv d hd x := by ring

noncomputable def x3 : Frac3 := algebraMap Poly3 Frac3 (MvPolynomial.X 0)
noncomputable def y3 : Frac3 := algebraMap Poly3 Frac3 (MvPolynomial.X 1)
noncomputable def z3 : Frac3 := algebraMap Poly3 Frac3 (MvPolynomial.X 2)

lemma x3_ne_zero : x3 ≠ 0 := by
  unfold x3
  intro h
  have := IsFractionRing.injective Poly3 Frac3 (h.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero 0 this

noncomputable def D₁ (w : Frac3) : Frac3 :=
  x3⁻¹ * liftDeriv (MvPolynomial.pderiv 1).toLinearMap (fun a b => by simp) w

noncomputable def D₂ (w : Frac3) : Frac3 :=
  x3⁻¹ * liftDeriv (MvPolynomial.pderiv 2).toLinearMap (fun a b => by simp) w

lemma D₁_add (u v : Frac3) : D₁ (u + v) = D₁ u + D₁ v := by
  simp [D₁, liftDeriv_add, mul_add]
lemma D₂_add (u v : Frac3) : D₂ (u + v) = D₂ u + D₂ v := by
  simp [D₂, liftDeriv_add, mul_add]
lemma D₁_neg (u : Frac3) : D₁ (-u) = -D₁ u := by
  simp [D₁, liftDeriv_neg]
lemma D₂_neg (u : Frac3) : D₂ (-u) = -D₂ u := by
  simp [D₂, liftDeriv_neg]
lemma D₁_zero : D₁ 0 = 0 := by simp [D₁, liftDeriv_zero]
lemma D₂_zero : D₂ 0 = 0 := by simp [D₂, liftDeriv_zero]
lemma D₁_mul (u v : Frac3) : D₁ (u * v) = u * D₁ v + v * D₁ u := by
  simp only [D₁, liftDeriv_mul]; ring
lemma D₂_mul (u v : Frac3) : D₂ (u * v) = u * D₂ v + v * D₂ u := by
  simp only [D₂, liftDeriv_mul]; ring
lemma D₁_inv {u : Frac3} (hu : u ≠ 0) : D₁ u⁻¹ = -(u⁻¹ ^ 2) * D₁ u := by
  simp only [D₁, liftDeriv_inv _ _ hu]; ring
lemma D₂_inv {u : Frac3} (hu : u ≠ 0) : D₂ u⁻¹ = -(u⁻¹ ^ 2) * D₂ u := by
  simp only [D₂, liftDeriv_inv _ _ hu]; ring
lemma D₁_C (q : ℚ) : D₁ (algebraMap ℚ Frac3 q) = 0 := by
  have : algebraMap ℚ Frac3 q = algebraMap Poly3 Frac3 (MvPolynomial.C q) :=
    IsScalarTower.algebraMap_apply ℚ Poly3 Frac3 q
  rw [this, D₁, liftDeriv_algebraMap]
  simp
lemma D₂_C (q : ℚ) : D₂ (algebraMap ℚ Frac3 q) = 0 := by
  have : algebraMap ℚ Frac3 q = algebraMap Poly3 Frac3 (MvPolynomial.C q) :=
    IsScalarTower.algebraMap_apply ℚ Poly3 Frac3 q
  rw [this, D₂, liftDeriv_algebraMap]
  simp
lemma D₁_x3 : D₁ x3 = 0 := by
  rw [x3, D₁, liftDeriv_algebraMap]; simp
lemma D₂_x3 : D₂ x3 = 0 := by
  rw [x3, D₂, liftDeriv_algebraMap]; simp
lemma D₁_one : D₁ 1 = 0 := by
  have := D₁_C 1
  rwa [map_one] at this
lemma D₂_one : D₂ 1 = 0 := by
  have := D₂_C 1
  rwa [map_one] at this
lemma D₁_x3_pow (n : ℕ) : D₁ (x3 ^ n) = 0 := by
  induction n with
  | zero => exact D₁_one
  | succ k ih => rw [pow_succ, D₁_mul, ih, D₁_x3]; ring
lemma D₂_x3_pow (n : ℕ) : D₂ (x3 ^ n) = 0 := by
  induction n with
  | zero => exact D₂_one
  | succ k ih => rw [pow_succ, D₂_mul, ih, D₂_x3]; ring
lemma D₁_y3 : D₁ y3 = x3⁻¹ := by
  rw [y3, D₁, liftDeriv_algebraMap]; simp
lemma D₂_y3 : D₂ y3 = 0 := by
  rw [y3, D₂, liftDeriv_algebraMap]; simp
lemma D₁_z3 : D₁ z3 = 0 := by
  rw [z3, D₁, liftDeriv_algebraMap]; simp
lemma D₂_z3 : D₂ z3 = x3⁻¹ := by
  rw [z3, D₂, liftDeriv_algebraMap]; simp

noncomputable def g₁_ps : PS := Classical.choose exists_two_indep_PS
noncomputable def g₂_ps : PS := Classical.choose (Classical.choose_spec exists_two_indep_PS)

lemma evPoly3_injective :
    Function.Injective (MvPolynomial.eval₂Hom (algebraMap ℚ L)
      (![algebraMap PS L PowerSeries.X, algebraMap PS L g₁_ps, algebraMap PS L g₂_ps] : Fin 3 → L)) :=
  Classical.choose_spec (Classical.choose_spec exists_two_indep_PS)

noncomputable def evF : Frac3 →+* L :=
  IsFractionRing.lift evPoly3_injective

lemma evF_injective : Function.Injective evF := evF.injective

lemma evF_x3 : evF x3 = algebraMap PS L PowerSeries.X := by
  simp [evF, x3]
lemma evF_y3 : evF y3 = algebraMap PS L g₁_ps := by
  simp [evF, y3]
lemma evF_z3 : evF z3 = algebraMap PS L g₂_ps := by
  simp [evF, z3]
lemma evF_rat (q : ℚ) : evF (algebraMap ℚ Frac3 q) = algebraMap PS L (PowerSeries.C q) := by
  have h1 : algebraMap ℚ Frac3 q = algebraMap Poly3 Frac3 (MvPolynomial.C q) :=
    IsScalarTower.algebraMap_apply ℚ Poly3 Frac3 q
  rw [h1, evF, IsFractionRing.lift_algebraMap]
  simp only [MvPolynomial.eval₂Hom_C, ← PowerSeries.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply ℚ PS L q]

def InV (w : Frac3) : Prop := ∃ f : PS, algebraMap PS L f = evF w

lemma inV_zero : InV 0 := ⟨0, by simp⟩
lemma inV_one : InV 1 := ⟨1, by simp⟩
lemma inV_add {u v : Frac3} (hu : InV u) (hv : InV v) : InV (u + v) := by
  obtain ⟨f, hf⟩ := hu; obtain ⟨g, hg⟩ := hv
  exact ⟨f + g, by simp [hf, hg]⟩
lemma inV_neg {u : Frac3} (hu : InV u) : InV (-u) := by
  obtain ⟨f, hf⟩ := hu; exact ⟨-f, by simp [hf]⟩
lemma inV_mul {u v : Frac3} (hu : InV u) (hv : InV v) : InV (u * v) := by
  obtain ⟨f, hf⟩ := hu; obtain ⟨g, hg⟩ := hv
  exact ⟨f * g, by simp [hf, hg]⟩
lemma inV_x3 : InV x3 := ⟨PowerSeries.X, evF_x3.symm⟩
lemma inV_x3_pow (n : ℕ) : InV (x3 ^ n) := by
  induction n with
  | zero => exact inV_one
  | succ k ih => rw [pow_succ]; exact inV_mul ih inV_x3
lemma inV_y3 : InV y3 := ⟨g₁_ps, evF_y3.symm⟩
lemma inV_z3 : InV z3 := ⟨g₂_ps, evF_z3.symm⟩
lemma inV_rat (q : ℚ) : InV (algebraMap ℚ Frac3 q) := ⟨PowerSeries.C q, (evF_rat q).symm⟩

noncomputable def psOf {w : Frac3} (hw : InV w) : PS := Classical.choose hw

lemma algebraMap_psOf {w : Frac3} (hw : InV w) : algebraMap PS L (psOf hw) = evF w :=
  Classical.choose_spec hw

lemma psOf_eq_iff {w : Frac3} (hw : InV w) (f : PS) :
    psOf hw = f ↔ algebraMap PS L f = evF w := by
  constructor
  · rintro rfl; exact algebraMap_psOf hw
  · intro h; exact IsFractionRing.injective PS L ((algebraMap_psOf hw).trans h.symm)

lemma psOf_zero : psOf inV_zero = 0 := (psOf_eq_iff _ _).mpr (by simp)
lemma psOf_one : psOf inV_one = 1 := (psOf_eq_iff _ _).mpr (by simp)
lemma psOf_x3 : psOf inV_x3 = PowerSeries.X := (psOf_eq_iff _ _).mpr evF_x3.symm
lemma psOf_add {u v : Frac3} (hu : InV u) (hv : InV v) :
    psOf (inV_add hu hv) = psOf hu + psOf hv :=
  (psOf_eq_iff _ _).mpr (by simp [algebraMap_psOf])
lemma psOf_mul {u v : Frac3} (hu : InV u) (hv : InV v) :
    psOf (inV_mul hu hv) = psOf hu * psOf hv :=
  (psOf_eq_iff _ _).mpr (by simp [algebraMap_psOf])

lemma inV_of_dvd_X_pow {w : Frac3} {n : ℕ} (hw : InV w) (h : PowerSeries.X ^ n ∣ psOf hw) :
    InV (w / x3 ^ n) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  have hx : evF (x3 ^ n) ≠ 0 := by
    rw [map_pow, evF_x3, ← map_pow]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n PowerSeries.X_ne_zero))
  rw [map_div₀, eq_div_iff hx, map_pow, evF_x3, ← map_pow, ← map_mul, mul_comm g, ← hg,
    algebraMap_psOf]

lemma inV_inv_of_isUnit {w : Frac3} (hw : InV w) (hu : IsUnit (psOf hw)) :
    InV w⁻¹ := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨(u⁻¹ : PSˣ), ?_⟩
  rw [map_inv₀]
  apply eq_inv_of_mul_eq_one_left
  rw [← algebraMap_psOf hw, ← hu, ← map_mul]
  simp

noncomputable def ASubring : Subring Frac3 where
  carrier := { w | InV w ∧ InV (D₁ w) ∧ InV (D₂ w) }
  mul_mem' {u v} hu hv := by
    refine ⟨inV_mul hu.1 hv.1, ?_, ?_⟩
    · rw [D₁_mul]; exact inV_add (inV_mul hu.1 hv.2.1) (inV_mul hv.1 hu.2.1)
    · rw [D₂_mul]; exact inV_add (inV_mul hu.1 hv.2.2) (inV_mul hv.1 hu.2.2)
  one_mem' := ⟨inV_one, by rw [D₁_one]; exact inV_zero, by rw [D₂_one]; exact inV_zero⟩
  add_mem' {u v} hu hv :=
    ⟨inV_add hu.1 hv.1, by rw [D₁_add]; exact inV_add hu.2.1 hv.2.1,
      by rw [D₂_add]; exact inV_add hu.2.2 hv.2.2⟩
  zero_mem' := ⟨inV_zero, by rw [D₁_zero]; exact inV_zero, by rw [D₂_zero]; exact inV_zero⟩
  neg_mem' {u} hu :=
    ⟨inV_neg hu.1, by rw [D₁_neg]; exact inV_neg hu.2.1, by rw [D₂_neg]; exact inV_neg hu.2.2⟩

abbrev A : Type := ASubring
abbrev B : Type := SqZero2 PS
abbrev C : Type := SqZero2 L

noncomputable def xA : A := ⟨x3, inV_x3, by rw [D₁_x3]; exact inV_zero, by rw [D₂_x3]; exact inV_zero⟩
noncomputable def a₁A : A :=
  ⟨x3 * y3, inV_mul inV_x3 inV_y3,
    by rw [D₁_mul, D₁_x3, D₁_y3, mul_inv_cancel₀ x3_ne_zero]; simp [inV_one],
    by rw [D₂_mul, D₂_x3, D₂_y3]; simp [inV_zero]⟩
noncomputable def a₂A : A :=
  ⟨x3 * z3, inV_mul inV_x3 inV_z3,
    by rw [D₁_mul, D₁_x3, D₁_z3]; simp [inV_zero],
    by rw [D₂_mul, D₂_x3, D₂_z3, mul_inv_cancel₀ x3_ne_zero]; simp [inV_one]⟩
noncomputable def ratA (q : ℚ) : A :=
  ⟨algebraMap ℚ Frac3 q, inV_rat q,
    by rw [D₁_C]; exact inV_zero, by rw [D₂_C]; exact inV_zero⟩

noncomputable def phi : A →+* B where
  toFun z := ⟨psOf z.2.1, psOf z.2.2.1, psOf z.2.2.2⟩
  map_one' := by
    apply SqZero2.ext <;> rw [psOf_eq_iff] <;> simp [D₁_one, D₂_one]
  map_mul' u v := by
    apply SqZero2.ext
    · rw [psOf_eq_iff]; simp [algebraMap_psOf]
    · rw [psOf_eq_iff]; simp [D₁_mul, algebraMap_psOf, mul_comm]
    · rw [psOf_eq_iff]; simp [D₂_mul, algebraMap_psOf, mul_comm]
  map_zero' := by
    apply SqZero2.ext <;> rw [psOf_eq_iff] <;> simp [D₁_zero, D₂_zero]
  map_add' u v := by
    apply SqZero2.ext
    · rw [psOf_eq_iff]; simp [algebraMap_psOf]
    · rw [psOf_eq_iff]; simp [D₁_add, algebraMap_psOf]
    · rw [psOf_eq_iff]; simp [D₂_add, algebraMap_psOf]

@[simp] lemma phi_a (z : A) : (phi z).a = psOf z.2.1 := rfl
@[simp] lemma phi_b (z : A) : (phi z).b = psOf z.2.2.1 := rfl
@[simp] lemma phi_c (z : A) : (phi z).c = psOf z.2.2.2 := rfl

lemma phi_xA : phi xA = SqZero2.inl PowerSeries.X := by
  apply SqZero2.ext
  · exact psOf_x3
  · rw [phi_b, psOf_eq_iff]; simp [xA, D₁_x3]
  · rw [phi_c, psOf_eq_iff]; simp [xA, D₂_x3]

lemma phi_ratA (q : ℚ) : phi (ratA q) = SqZero2.inl (PowerSeries.C q) := by
  apply SqZero2.ext
  · rw [phi_a, psOf_eq_iff]; exact (evF_rat q).symm
  · rw [phi_b, psOf_eq_iff]; change algebraMap PS L 0 = evF (D₁ (algebraMap ℚ Frac3 q)); rw [D₁_C]; simp
  · rw [phi_c, psOf_eq_iff]; change algebraMap PS L 0 = evF (D₂ (algebraMap ℚ Frac3 q)); rw [D₂_C]; simp

lemma phi_a₁A : phi a₁A = ⟨PowerSeries.X * g₁_ps, 1, 0⟩ := by
  apply SqZero2.ext
  · rw [phi_a, psOf_eq_iff]; simp [a₁A, evF_x3, evF_y3]
  · rw [phi_b, psOf_eq_iff]; simp [a₁A, D₁_mul, D₁_x3, D₁_y3, mul_inv_cancel₀ x3_ne_zero]
  · rw [phi_c, psOf_eq_iff]; simp [a₁A, D₂_mul, D₂_x3, D₂_y3]

lemma phi_a₂A : phi a₂A = ⟨PowerSeries.X * g₂_ps, 0, 1⟩ := by
  apply SqZero2.ext
  · rw [phi_a, psOf_eq_iff]; simp [a₂A, evF_x3, evF_z3]
  · rw [phi_b, psOf_eq_iff]; simp [a₂A, D₁_mul, D₁_x3, D₁_z3]
  · rw [phi_c, psOf_eq_iff]; simp [a₂A, D₂_mul, D₂_x3, D₂_z3, mul_inv_cancel₀ x3_ne_zero]

lemma phi_injective : Function.Injective phi := by
  intro u v huv
  have ha := congrArg SqZero2.a huv
  apply Subtype.ext
  apply evF_injective
  rw [← algebraMap_psOf u.2.1, ← algebraMap_psOf v.2.1]
  exact congrArg (algebraMap PS L) ha

/-! ### Part 4: `A` is a 1-dimensional Noetherian local Cohen-Macaulay domain -/

lemma isUnit_A_iff (z : A) : IsUnit z ↔ IsUnit (phi z).a := by
  constructor
  · intro h
    have := h.map phi
    exact SqZero2.isUnit_iff.mp this
  · intro hu
    have hz0 : z.1 ≠ 0 := by
      intro h0
      have hpa : (phi z).a = 0 := by
        rw [phi, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        exact (psOf_eq_iff z.2.1 0).mpr (by simp [h0])
      rw [hpa] at hu
      exact not_isUnit_zero hu
    have hinvV : InV z.1⁻¹ := inV_inv_of_isUnit z.2.1 hu
    have hinvA : z.1⁻¹ ∈ ASubring := by
      refine ⟨hinvV, ?_, ?_⟩
      · rw [D₁_inv hz0, sq]; exact inV_mul (inV_neg (inV_mul hinvV hinvV)) z.2.2.1
      · rw [D₂_inv hz0, sq]; exact inV_mul (inV_neg (inV_mul hinvV hinvV)) z.2.2.2
    exact isUnit_iff_exists_inv.mpr ⟨⟨z.1⁻¹, hinvA⟩, Subtype.ext (mul_inv_cancel₀ hz0)⟩

instance : IsLocalRing A :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z => by
    rw [isUnit_A_iff, isUnit_A_iff]
    simpa using IsLocalRing.isUnit_or_isUnit_one_sub_self (phi z).a

lemma mem_maximalIdeal_A_iff (z : A) :
    z ∈ IsLocalRing.maximalIdeal A ↔ PowerSeries.constantCoeff (phi z).a = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_A_iff,
    PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

lemma xA_ne_zero : xA ≠ 0 := fun h => x3_ne_zero (congrArg Subtype.val h)

lemma xA_mem_maximalIdeal : xA ∈ IsLocalRing.maximalIdeal A := by
  rw [mem_maximalIdeal_A_iff, phi_xA]; simp

lemma exists_mul_eq_xA_pow {z : A} (hz : z ≠ 0) :
    ∃ m : ℕ, ∃ h : A, z * h = xA ^ (2 * m) := by
  have hz1 : z.1 ≠ 0 := fun h => hz (Subtype.ext h)
  have hf0 : psOf z.2.1 ≠ 0 := fun h => hz1 (evF_injective (by
    rw [← algebraMap_psOf z.2.1, h]; simp))
  let f : PS := psOf z.2.1
  let m : ℕ := f.order.toNat
  let u : PS := PowerSeries.divXPowOrder f
  have hfu : PowerSeries.X ^ m * u = f := PowerSeries.X_pow_order_mul_divXPowOrder
  have hu_unit : IsUnit u := PowerSeries.isUnit_divided_by_X_pow_order hf0
  let uF : Frac3 := z.1 / x3 ^ m
  have huV : InV uF := inV_of_dvd_X_pow z.2.1 ⟨u, hfu.symm⟩
  have hps_uF : psOf huV = u := by
    rw [psOf_eq_iff]
    have hx : evF (x3 ^ m) ≠ 0 := by
      rw [map_pow, evF_x3, ← map_pow]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m PowerSeries.X_ne_zero))
    rw [map_div₀, eq_div_iff hx, map_pow, evF_x3, ← map_pow, ← map_mul, mul_comm u, hfu,
      algebraMap_psOf]
  have huF0 : uF ≠ 0 := div_ne_zero hz1 (pow_ne_zero m x3_ne_zero)
  have huF_invV : InV uF⁻¹ := inV_inv_of_isUnit huV (by rwa [hps_uF])
  let hF : Frac3 := x3 ^ m * uF⁻¹
  have hx_pow_mul : x3 ^ m * uF = z.1 := mul_div_cancel₀ z.1 (pow_ne_zero m x3_ne_zero)
  have hD₁_xpow : D₁ (x3 ^ m) = 0 := D₁_x3_pow m
  have hD₂_xpow : D₂ (x3 ^ m) = 0 := D₂_x3_pow m
  have hD₁_z : x3 ^ m * D₁ uF = D₁ z.1 := by
    rw [← hx_pow_mul, D₁_mul, hD₁_xpow]; ring
  have hD₂_z : x3 ^ m * D₂ uF = D₂ z.1 := by
    rw [← hx_pow_mul, D₂_mul, hD₂_xpow]; ring
  have hhA : hF ∈ ASubring := by
    refine ⟨inV_mul (inV_x3_pow m) huF_invV, ?_, ?_⟩
    · have : D₁ hF = -(uF⁻¹ * uF⁻¹) * D₁ z.1 := by
        simp only [hF, D₁_mul, hD₁_xpow, D₁_inv huF0, ← hD₁_z]; ring
      rw [this]
      exact inV_mul (inV_neg (inV_mul huF_invV huF_invV)) z.2.2.1
    · have : D₂ hF = -(uF⁻¹ * uF⁻¹) * D₂ z.1 := by
        simp only [hF, D₂_mul, hD₂_xpow, D₂_inv huF0, ← hD₂_z]; ring
      rw [this]
      exact inV_mul (inV_neg (inV_mul huF_invV huF_invV)) z.2.2.2
  refine ⟨m, ⟨hF, hhA⟩, Subtype.ext ?_⟩
  change z.1 * (x3 ^ m * uF⁻¹) = x3 ^ (2 * m)
  rw [← hx_pow_mul, two_mul, pow_add]
  field_simp [huF0]

lemma phi_surj_mod_x (b : B) : ∃ z : A, ∃ b' : B, b = phi z + SqZero2.inl PowerSeries.X * b' := by
  let q₀ : ℚ := PowerSeries.constantCoeff b.a
  let q₁ : ℚ := PowerSeries.constantCoeff b.b
  let q₂ : ℚ := PowerSeries.constantCoeff b.c
  let z : A := ratA q₀ + ratA q₁ * a₁A + ratA q₂ * a₂A
  have hdiff_a : PowerSeries.constantCoeff (b - phi z).a = 0 := by
    simp [z, phi_ratA, phi_a₁A, phi_a₂A, q₀]
  have hdiff_b : PowerSeries.constantCoeff (b - phi z).b = 0 := by
    simp [z, phi_ratA, phi_a₁A, phi_a₂A, q₁]
  have hdiff_c : PowerSeries.constantCoeff (b - phi z).c = 0 := by
    simp [z, phi_ratA, phi_a₁A, phi_a₂A, q₂]
  obtain ⟨fa, hfa⟩ := PowerSeries.X_dvd_iff.mpr hdiff_a
  obtain ⟨fb, hfb⟩ := PowerSeries.X_dvd_iff.mpr hdiff_b
  obtain ⟨fc, hfc⟩ := PowerSeries.X_dvd_iff.mpr hdiff_c
  refine ⟨z, ⟨fa, fb, fc⟩, ?_⟩
  apply eq_add_of_sub_eq'
  apply SqZero2.ext
  · simpa [SqZero2.inl] using hfa
  · simpa [SqZero2.inl] using hfb
  · simpa [SqZero2.inl] using hfc

lemma phi_surj_mod_x_pow (n : ℕ) (b : B) :
    ∃ z : A, ∃ b' : B, b = phi z + (SqZero2.inl PowerSeries.X) ^ n * b' := by
  induction n generalizing b with
  | zero => exact ⟨0, b, by simp⟩
  | succ k ih =>
    obtain ⟨z₀, b₁, hb₁⟩ := phi_surj_mod_x b
    obtain ⟨z₁, b₂, hb₂⟩ := ih b₁
    refine ⟨z₀ + xA * z₁, b₂, ?_⟩
    rw [hb₁, hb₂, map_add, map_mul, phi_xA]
    ring

lemma phi_preimage_x_pow (n : ℕ) (z : A) (b' : B)
    (h : phi z = (SqZero2.inl PowerSeries.X) ^ n * b') :
    ∃ w : A, z = xA ^ n * w := by
  rw [SqZero2.pow_inl] at h
  have ha : PowerSeries.X ^ n ∣ psOf z.2.1 :=
    ⟨b'.a, by
      have := congrArg SqZero2.a h
      simp only [phi_a, SqZero2.mul_a, SqZero2.inl_a] at this
      exact this⟩
  have hb : PowerSeries.X ^ n ∣ psOf z.2.2.1 :=
    ⟨b'.b, by
      have := congrArg SqZero2.b h
      simp only [phi_b, SqZero2.mul_b, SqZero2.inl_a, SqZero2.inl_b, zero_mul, add_zero] at this
      exact this⟩
  have hc : PowerSeries.X ^ n ∣ psOf z.2.2.2 :=
    ⟨b'.c, by
      have := congrArg SqZero2.c h
      simp only [phi_c, SqZero2.mul_c, SqZero2.inl_a, SqZero2.inl_c, zero_mul, add_zero] at this
      exact this⟩
  have hwV : InV (z.1 / x3 ^ n) := inV_of_dvd_X_pow z.2.1 ha
  have hD₁_xpow : D₁ (x3 ^ n) = 0 := D₁_x3_pow n
  have hD₂_xpow : D₂ (x3 ^ n) = 0 := D₂_x3_pow n
  have hD₁_div : D₁ (z.1 / x3 ^ n) = D₁ z.1 / x3 ^ n := by
    have hxn : x3 ^ n ≠ 0 := pow_ne_zero n x3_ne_zero
    have := D₁_mul (x3 ^ n) (z.1 / x3 ^ n)
    rw [mul_div_cancel₀ _ hxn, hD₁_xpow] at this
    rw [eq_div_iff hxn]; linear_combination this.symm
  have hD₂_div : D₂ (z.1 / x3 ^ n) = D₂ z.1 / x3 ^ n := by
    have hxn : x3 ^ n ≠ 0 := pow_ne_zero n x3_ne_zero
    have := D₂_mul (x3 ^ n) (z.1 / x3 ^ n)
    rw [mul_div_cancel₀ _ hxn, hD₂_xpow] at this
    rw [eq_div_iff hxn]; linear_combination this.symm
  have hwA : z.1 / x3 ^ n ∈ ASubring :=
    ⟨hwV, by rw [hD₁_div]; exact inV_of_dvd_X_pow z.2.2.1 hb,
      by rw [hD₂_div]; exact inV_of_dvd_X_pow z.2.2.2 hc⟩
  refine ⟨⟨z.1 / x3 ^ n, hwA⟩, Subtype.ext ?_⟩
  change z.1 = x3 ^ n * (z.1 / x3 ^ n)
  exact (mul_div_cancel₀ z.1 (pow_ne_zero n x3_ne_zero)).symm

noncomputable def quotEquiv (n : ℕ) :
    (A ⧸ Ideal.span ({xA ^ n} : Set A)) ≃+*
      (B ⧸ Ideal.span ({(SqZero2.inl PowerSeries.X) ^ n} : Set B)) := by
  let f : A →+* B ⧸ Ideal.span ({(SqZero2.inl PowerSeries.X) ^ n} : Set B) :=
    (Ideal.Quotient.mk _).comp phi
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨z, b', hb⟩ := phi_surj_mod_x_pow n b
    refine ⟨z, ?_⟩
    simp only [f, RingHom.coe_comp, Function.comp_apply]
    rw [Ideal.Quotient.eq, hb]
    have : phi z - (phi z + SqZero2.inl PowerSeries.X ^ n * b') =
        SqZero2.inl PowerSeries.X ^ n * (-b') := by ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hker : RingHom.ker f = Ideal.span ({xA ^ n} : Set A) := by
    ext z
    simp only [f, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨b', hb'⟩
      exact phi_preimage_x_pow n z b' hb'
    · rintro ⟨w, rfl⟩
      exact ⟨phi w, by rw [map_mul, map_pow, phi_xA]⟩
  exact (Ideal.quotientEquivAlgOfEq ℤ hker.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective hsurj)

lemma quotEquiv_mk (n : ℕ) (z : A) :
    quotEquiv n (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (phi z) := by
  rfl

instance : IsNoetherianRing A := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact Submodule.fg_bot
  · obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨m, h, hzh⟩ := exists_mul_eq_xA_pow hz0
    have hxpow_mem : xA ^ (2 * m) ∈ I := by
      rw [← hzh]; exact I.mul_mem_right h hzI
    let J : Ideal A := Ideal.span ({xA ^ (2 * m)} : Set A)
    have hJI : J ≤ I := Ideal.span_singleton_le_iff_mem I |>.mpr hxpow_mem
    have hnoethQ : IsNoetherianRing (A ⧸ J) :=
      isNoetherianRing_of_ringEquiv _ (quotEquiv (2 * m)).symm
    have hfgQ : (I.map (Ideal.Quotient.mk J)).FG :=
      IsNoetherian.noetherian _
    obtain ⟨S, hS⟩ := hfgQ
    have hlift : ∀ s ∈ S, ∃ a ∈ I, Ideal.Quotient.mk J a = s := by
      intro s hs
      have : s ∈ I.map (Ideal.Quotient.mk J) := by rw [← hS]; exact Ideal.subset_span hs
      exact Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective |>.mp this
    classical
    let T : Finset A := insert (xA ^ (2 * m)) (S.attach.image fun s => Classical.choose (hlift s.1 s.2))
    refine ⟨T, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro a ha
      simp only [T, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
        Set.mem_image] at ha
      rcases ha with rfl | ⟨⟨s, hs⟩, -, rfl⟩
      · exact hxpow_mem
      · exact (Classical.choose_spec (hlift s hs)).1
    · intro a ha
      have hmk : Ideal.Quotient.mk J a ∈ Ideal.span (S : Set (A ⧸ J)) := by
        rw [hS]; exact Ideal.mem_map_of_mem _ ha
      have hsub : Ideal.span (S : Set (A ⧸ J)) ≤
          (Ideal.span (T : Set A)).map (Ideal.Quotient.mk J) := by
        rw [Ideal.span_le]
        intro s hs
        rw [← (Classical.choose_spec (hlift s hs)).2]
        apply Ideal.mem_map_of_mem
        apply Ideal.subset_span
        simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        exact Or.inr ⟨s, hs, rfl⟩
      obtain ⟨t, ht, hta⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hsub hmk)
      have hdiff : a - t ∈ J := Ideal.Quotient.eq.mp hta.symm
      have hJle : J ≤ Ideal.span (T : Set A) := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      have := Ideal.add_mem _ (hJle hdiff) ht
      simpa using this

lemma mem_maximalIdeal_sq_dvd_xA {r : A} (hr : r ∈ IsLocalRing.maximalIdeal A) :
    xA ∣ r ^ 2 := by
  rw [mem_maximalIdeal_A_iff] at hr
  obtain ⟨f, hf⟩ := PowerSeries.X_dvd_iff.mpr hr
  have hsq : phi (r ^ 2) = SqZero2.inl PowerSeries.X *
      ⟨PowerSeries.X * f ^ 2, 2 * f * (phi r).b, 2 * f * (phi r).c⟩ := by
    rw [map_pow]
    apply SqZero2.ext
    · simp only [sq, SqZero2.mul_a, SqZero2.inl_a, hf]; ring
    · simp only [sq, SqZero2.mul_b, SqZero2.inl_a, SqZero2.inl_b, hf]; ring
    · simp only [sq, SqZero2.mul_c, SqZero2.inl_a, SqZero2.inl_c, hf]; ring
  obtain ⟨w, hw⟩ := phi_preimage_x_pow 1 (r ^ 2) _ (by simpa using hsq)
  exact ⟨w, by simpa using hw⟩

lemma ringKrullDim_A : ringKrullDim A = 1 := by
  rw [ringKrullDim_eq_one_iff_of_isLocalRing_isDomain]
  refine ⟨?_, ?_⟩
  · intro hfield
    have hne : xA ≠ 0 := xA_ne_zero
    have hu : IsUnit xA := (hfield.mul_inv_cancel hne).elim fun y hy =>
      isUnit_iff_exists_inv.mpr ⟨y, hy⟩
    have := xA_mem_maximalIdeal
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at this
    exact this hu
  · intro z hz r hr
    obtain ⟨m, h, hzh⟩ := exists_mul_eq_xA_pow hz
    obtain ⟨w, hw⟩ := mem_maximalIdeal_sq_dvd_xA hr
    refine ⟨4 * m, ?_⟩
    rw [Ideal.mem_span_singleton]
    have : r ^ (4 * m) = (r ^ 2) ^ (2 * m) := by rw [← pow_mul]; ring_nf
    rw [this, hw, mul_pow, ← hzh]
    exact ⟨h * w ^ (2 * m), by ring⟩

lemma depth_A : Module.depth A A = 1 := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨rs, hrs, rfl⟩
    cases rs with
    | nil => simp
    | cons r₁ rs' =>
      cases rs' with
      | nil => simp
      | cons r₂ rs'' =>
        exfalso
        rw [RingTheory.Sequence.isRegular_cons_iff] at hrs
        obtain ⟨hreg₁, hrs'⟩ := hrs
        have hnt : Nontrivial (QuotSMulTop r₁ A) := hrs'.nontrivial
        have hr₁_ne : r₁ ≠ 0 := by
          intro h0
          rw [h0] at hreg₁
          exact zero_ne_one (hreg₁ (by simp : (0 : A) • (0 : A) = (0 : A) • (1 : A)))
        have hr₂_mem : r₂ ∈ IsLocalRing.maximalIdeal A := by
          by_contra hnot
          have hu : IsUnit r₂ := by
            rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hnot
          have htop : (⊤ : Submodule A (QuotSMulTop r₁ A)) =
              Ideal.ofList (r₂ :: rs'') • ⊤ := by
            have h1 : Ideal.ofList (r₂ :: rs'') = ⊤ :=
              Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (List.mem_cons_self ..)) hu
            have h2 : (⊤ : Ideal A) • (⊤ : Submodule A (QuotSMulTop r₁ A)) = ⊤ :=
              le_antisymm le_top fun q _ => by
                simpa using Submodule.smul_mem_smul (show (1 : A) ∈ (⊤ : Ideal A) from trivial)
                  (Submodule.mem_top (x := q))
            rw [h1, h2]
          exact hrs'.top_ne_smul htop
        rw [RingTheory.Sequence.isRegular_cons_iff] at hrs'
        obtain ⟨hreg₂, -⟩ := hrs'
        obtain ⟨m, h, hzh⟩ := exists_mul_eq_xA_pow hr₁_ne
        obtain ⟨w, hw⟩ := mem_maximalIdeal_sq_dvd_xA hr₂_mem
        have hdvd : r₁ ∣ r₂ ^ (4 * m) := by
          have : r₂ ^ (4 * m) = (r₂ ^ 2) ^ (2 * m) := by rw [← pow_mul]; ring_nf
          rw [this, hw, mul_pow, ← hzh]
          exact ⟨h * w ^ (2 * m), by ring⟩
        have hreg_pow : IsSMulRegular (QuotSMulTop r₁ A) (r₂ ^ (4 * m)) :=
          hreg₂.pow (4 * m)
        have hzero : ∀ q : QuotSMulTop r₁ A, (r₂ ^ (4 * m)) • q = 0 := by
          intro q
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          obtain ⟨c, hc⟩ := hdvd
          refine Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mpr ⟨c * a, Submodule.mem_top, ?_⟩
          change r₁ * (c * a) = r₂ ^ (4 * m) * a
          rw [hc]; ring
        obtain ⟨q₁, q₂, hne⟩ := hnt
        exact hne (hreg_pow (show (r₂ ^ (4 * m)) • q₁ = (r₂ ^ (4 * m)) • q₂ by
          rw [hzero q₁, hzero q₂]))
  · refine le_sSup ⟨[xA], ?_, by simp⟩
    rw [RingTheory.Sequence.isRegular_cons_iff]
    refine ⟨IsSMulRegular.of_right_eq_zero_of_smul fun {a} ha =>
      (mul_eq_zero.mp ha).resolve_left xA_ne_zero, ?_⟩
    have hnt : Nontrivial (QuotSMulTop xA A) := by
      refine ⟨⟨Submodule.Quotient.mk 0, Submodule.Quotient.mk 1, fun h => ?_⟩⟩
      rw [Submodule.Quotient.eq, zero_sub] at h
      obtain ⟨c, -, hc⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
      have hu : IsUnit xA := isUnit_iff_exists_inv.mpr ⟨-c, by
        change xA * (-c) = 1
        have hc' : xA * c = -1 := hc
        linear_combination -hc'⟩
      have := xA_mem_maximalIdeal
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at this
      exact this hu
    exact RingTheory.Sequence.IsRegular.nil A (QuotSMulTop xA A)

lemma isCohenMacaulayLocal_A : IsCohenMacaulayLocal A := by
  unfold IsCohenMacaulayLocal
  rw [ringKrullDim_A, depth_A]
  rfl

/-! ### Part 5: `B` is flat over `A` (as the `xA`-adic completion of `A`), and `C` is flat over `B` -/

noncomputable instance algebraAB : Algebra A B := RingHom.toAlgebra phi

noncomputable def B_equiv_adicCompletion :
    B ≃ₗ[A] AdicCompletion (Ideal.span ({xA} : Set A)) A := by
  let I : Ideal A := Ideal.span ({xA} : Set A)
  have hIpow (n : ℕ) : (I ^ n • (⊤ : Submodule A A)) = Ideal.span ({xA ^ n} : Set A) := by
    change I ^ n * ⊤ = Ideal.span ({xA ^ n} : Set A)
    rw [Ideal.mul_top, Ideal.span_singleton_pow]
  let toQuot (n : ℕ) : B →ₗ[A] A ⧸ (I ^ n • (⊤ : Submodule A A)) :=
    { toFun := fun b =>
        (Submodule.quotEquivOfEq _ _ (hIpow n)).symm
          ((quotEquiv n).symm (Ideal.Quotient.mk _ b))
      map_add' := fun x y => by simp
      map_smul' := fun a b => by
        simp only [RingHom.id_apply]
        have h1 : Ideal.Quotient.mk (Ideal.span {(SqZero2.inl PowerSeries.X) ^ n}) (a • b) =
            Ideal.Quotient.mk _ (phi a) * Ideal.Quotient.mk _ b := rfl
        have h2 : (quotEquiv n).symm (Ideal.Quotient.mk _ (phi a)) =
            Ideal.Quotient.mk (Ideal.span {xA ^ n}) a := by
          apply (quotEquiv n).injective
          rw [RingEquiv.apply_symm_apply, quotEquiv_mk]
        rw [h1, map_mul, h2]
        rfl }
  have hcompat : ∀ {m n : ℕ} (h : m ≤ n) (b : B),
      AdicCompletion.transitionMap I A h (toQuot n b) = toQuot m b := by
    intro m n h b
    obtain ⟨z, b', hb⟩ := phi_surj_mod_x_pow n b
    have heval (k : ℕ) (hk : k ≤ n) :
        toQuot k b = Submodule.Quotient.mk z := by
      simp only [toQuot, LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearEquiv.symm_apply_eq]
      apply (quotEquiv k).injective
      have hmk : Ideal.Quotient.mk (Ideal.span {(SqZero2.inl PowerSeries.X) ^ k}) b =
          Ideal.Quotient.mk _ (phi z) := by
        rw [Ideal.Quotient.eq, hb]
        have : phi z + SqZero2.inl PowerSeries.X ^ n * b' - phi z =
            SqZero2.inl PowerSeries.X ^ k * (SqZero2.inl PowerSeries.X ^ (n - k) * b') := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]; ring
        rw [this]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      rw [RingEquiv.apply_symm_apply, hmk]
      exact (quotEquiv_mk k z).symm
    rw [heval n le_rfl, heval m h]
    rfl
  let f : B →ₗ[A] AdicCompletion I A :=
    AdicCompletion.lift I toQuot (fun h => by ext b; exact hcompat h b)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · -- Injective
    rw [injective_iff_map_eq_zero]
    intro b hb
    have hcoeff (k : ℕ) : PowerSeries.coeff k b.a = 0 ∧
        PowerSeries.coeff k b.b = 0 ∧ PowerSeries.coeff k b.c = 0 := by
      have h0 : toQuot (k + 1) b = 0 := by
        have := congrArg (fun x : AdicCompletion I A => x.1 (k + 1)) hb
        simpa [f] using this
      simp only [toQuot, LinearMap.coe_mk, AddHom.coe_mk] at h0
      have h0' : Ideal.Quotient.mk (Ideal.span ({(SqZero2.inl PowerSeries.X) ^ (k + 1)} : Set B)) b = 0 := by
        have h1 : (quotEquiv (k + 1)).symm (Ideal.Quotient.mk _ b) = 0 :=
          (Submodule.quotEquivOfEq _ _ (hIpow (k + 1))).symm.injective (by simpa using h0)
        exact (quotEquiv (k + 1)).symm.injective (by simpa using h1)
      have hmem : b ∈ Ideal.span ({(SqZero2.inl PowerSeries.X) ^ (k + 1)} : Set B) :=
        Ideal.Quotient.eq_zero_iff_mem.mp h0'
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      rw [SqZero2.pow_inl] at hc
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg (PowerSeries.coeff k ∘ SqZero2.a) hc
        simp only [Function.comp_apply, SqZero2.mul_a, SqZero2.inl_a,
          PowerSeries.coeff_X_pow_mul', Nat.not_le.mpr (Nat.lt_succ_self k), ↓reduceIte] at this
        exact this
      · have := congrArg (PowerSeries.coeff k ∘ SqZero2.b) hc
        simp only [Function.comp_apply, SqZero2.mul_b, SqZero2.inl_a, SqZero2.inl_b,
          zero_mul, add_zero, PowerSeries.coeff_X_pow_mul',
          Nat.not_le.mpr (Nat.lt_succ_self k), ↓reduceIte] at this
        exact this
      · have := congrArg (PowerSeries.coeff k ∘ SqZero2.c) hc
        simp only [Function.comp_apply, SqZero2.mul_c, SqZero2.inl_a, SqZero2.inl_c,
          zero_mul, add_zero, PowerSeries.coeff_X_pow_mul',
          Nat.not_le.mpr (Nat.lt_succ_self k), ↓reduceIte] at this
        exact this
    apply SqZero2.ext <;> ext k
    · exact (hcoeff k).1
    · exact (hcoeff k).2.1
    · exact (hcoeff k).2.2
  · -- Surjective
    intro y
    let liftA (n : ℕ) : A := Classical.choose (Submodule.Quotient.mk_surjective _ (y.1 n))
    have hliftA (n : ℕ) : Submodule.Quotient.mk (liftA n) = y.1 n :=
      Classical.choose_spec (Submodule.Quotient.mk_surjective _ (y.1 n))
    let b : B :=
      ⟨PowerSeries.mk fun k => PowerSeries.coeff k (phi (liftA (k + 1))).a,
       PowerSeries.mk fun k => PowerSeries.coeff k (phi (liftA (k + 1))).b,
       PowerSeries.mk fun k => PowerSeries.coeff k (phi (liftA (k + 1))).c⟩
    refine ⟨b, ?_⟩
    ext n
    change toQuot n b = y.1 n
    rw [← hliftA n]
    simp only [toQuot, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.symm_apply_eq]
    apply (quotEquiv n).injective
    have hmk : Ideal.Quotient.mk (Ideal.span {(SqZero2.inl PowerSeries.X) ^ n}) b =
        Ideal.Quotient.mk _ (phi (liftA n)) := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hcompat_y (k : ℕ) (hk : k < n) :
          PowerSeries.coeff k (phi (liftA (k + 1))).a = PowerSeries.coeff k (phi (liftA n)).a ∧
          PowerSeries.coeff k (phi (liftA (k + 1))).b = PowerSeries.coeff k (phi (liftA n)).b ∧
          PowerSeries.coeff k (phi (liftA (k + 1))).c = PowerSeries.coeff k (phi (liftA n)).c := by
        have htrans : AdicCompletion.transitionMap I A (Nat.succ_le_of_lt hk) (y.1 n) = y.1 (k + 1) :=
          y.2 (Nat.succ_le_of_lt hk)
        rw [← hliftA n, ← hliftA (k + 1)] at htrans
        have hdiff : liftA n - liftA (k + 1) ∈ I ^ (k + 1) • (⊤ : Submodule A A) :=
          (Submodule.Quotient.eq _).mp htrans
        rw [hIpow (k + 1), Ideal.mem_span_singleton] at hdiff
        obtain ⟨w, hw⟩ := hdiff
        have hphi : phi (liftA n) - phi (liftA (k + 1)) =
            SqZero2.inl (PowerSeries.X ^ (k + 1)) * phi w := by
          rw [← map_sub, hw, map_mul, map_pow, phi_xA, SqZero2.pow_inl]
        refine ⟨?_, ?_, ?_⟩
        · have := congrArg (PowerSeries.coeff k ∘ SqZero2.a) hphi
          simp only [Function.comp_apply, SqZero2.sub_a, map_sub, SqZero2.mul_a,
            SqZero2.inl_a, PowerSeries.coeff_X_pow_mul'] at this
          simp only [Nat.not_le.mpr (Nat.lt_succ_self k), ↓reduceIte] at this
          exact (sub_eq_zero.mp this).symm
        · have := congrArg (PowerSeries.coeff k ∘ SqZero2.b) hphi
          simp only [Function.comp_apply, SqZero2.sub_b, map_sub, SqZero2.mul_b,
            SqZero2.inl_a, SqZero2.inl_b, zero_mul, add_zero, PowerSeries.coeff_X_pow_mul'] at this
          simp only [Nat.not_le.mpr (Nat.lt_succ_self k), ↓reduceIte] at this
          exact (sub_eq_zero.mp this).symm
        · have := congrArg (PowerSeries.coeff k ∘ SqZero2.c) hphi
          simp only [Function.comp_apply, SqZero2.sub_c, map_sub, SqZero2.mul_c,
            SqZero2.inl_a, SqZero2.inl_c, zero_mul, add_zero, PowerSeries.coeff_X_pow_mul'] at this
          simp only [Nat.not_le.mpr (Nat.lt_succ_self k), ↓reduceIte] at this
          exact (sub_eq_zero.mp this).symm
      have hdvd_ps (p : PS) (hp : ∀ k < n, PowerSeries.coeff k p = 0) :
          PowerSeries.X ^ n ∣ p := by
        refine ⟨PowerSeries.mk fun k => PowerSeries.coeff (k + n) p, ?_⟩
        ext k
        by_cases hk : k < n
        · rw [hp k hk, PowerSeries.coeff_X_pow_mul']
          simp [Nat.not_le.mpr hk]
        · have hk' : n ≤ k := Nat.le_of_not_lt hk
          rw [PowerSeries.coeff_X_pow_mul']
          simp [hk', Nat.sub_add_cancel hk']
      obtain ⟨fa, hfa⟩ := hdvd_ps (b - phi (liftA n)).a fun k hk => by
        simp only [SqZero2.sub_a, map_sub, b, PowerSeries.coeff_mk, (hcompat_y k hk).1, sub_self]
      obtain ⟨fb, hfb⟩ := hdvd_ps (b - phi (liftA n)).b fun k hk => by
        simp only [SqZero2.sub_b, map_sub, b, PowerSeries.coeff_mk, (hcompat_y k hk).2.1, sub_self]
      obtain ⟨fc, hfc⟩ := hdvd_ps (b - phi (liftA n)).c fun k hk => by
        simp only [SqZero2.sub_c, map_sub, b, PowerSeries.coeff_mk, (hcompat_y k hk).2.2, sub_self]
      refine ⟨⟨fa, fb, fc⟩, ?_⟩
      rw [SqZero2.pow_inl]
      apply SqZero2.ext
      · simp only [SqZero2.mul_a, SqZero2.inl_a]; exact hfa
      · simp only [SqZero2.mul_b, SqZero2.inl_a, SqZero2.inl_b, zero_mul, add_zero]; exact hfb
      · simp only [SqZero2.mul_c, SqZero2.inl_a, SqZero2.inl_c, zero_mul, add_zero]; exact hfc
    rw [RingEquiv.apply_symm_apply, hmk]
    exact (quotEquiv_mk n (liftA n)).symm

instance flat_A_B : Module.Flat A B :=
  Module.Flat.of_linearEquiv B_equiv_adicCompletion

noncomputable instance algebraBC : Algebra B C :=
  RingHom.toAlgebra (SqZero2.map (algebraMap PS L))

lemma isLocalization_B_C : IsLocalization.Away (SqZero2.inl PowerSeries.X : B) C := by
  have hPS_loc : IsLocalization.Away (PowerSeries.X : PS) L := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero))).pow n
    · intro z
      obtain ⟨f, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := PS) z
      have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
      let m : ℕ := s.order.toNat
      let u : PS := PowerSeries.divXPowOrder s
      have hsu : PowerSeries.X ^ m * u = s := PowerSeries.X_pow_order_mul_divXPowOrder
      obtain ⟨u', hu'⟩ := PowerSeries.isUnit_divided_by_X_pow_order hs0
      refine ⟨⟨f * (u'⁻¹ : PSˣ), ⟨PowerSeries.X ^ m, m, rfl⟩⟩, ?_⟩
      simp only [map_mul, map_pow]
      have hsL : algebraMap PS L s ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
      rw [div_mul_eq_mul_div, div_eq_iff hsL, ← hsu, map_mul, map_pow]
      have : algebraMap PS L (u'⁻¹ : PSˣ) * algebraMap PS L u = 1 := by
        rw [← map_mul, show u = (u' : PS) from hu'.symm, Units.inv_mul, map_one]
      linear_combination -(algebraMap PS L f * algebraMap PS L PowerSeries.X ^ m * this)
    · intro f g hfg
      refine ⟨1, ?_⟩
      simpa using IsFractionRing.injective PS L hfg
  let := hPS_loc
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n ?_
    rw [SqZero2.isUnit_iff]
    exact IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero))
  · intro c
    obtain ⟨⟨fa, ⟨_, ma, rfl⟩⟩, hfa⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.X : PS)) c.a
    obtain ⟨⟨fb, ⟨_, mb, rfl⟩⟩, hfb⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.X : PS)) c.b
    obtain ⟨⟨fc, ⟨_, mc, rfl⟩⟩, hfc⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.X : PS)) c.c
    let m := max ma (max mb mc)
    have hma : ma ≤ m := le_max_left _ _
    have hmb : mb ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmc : mc ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨⟨⟨PowerSeries.X ^ (m - ma) * fa, PowerSeries.X ^ (m - mb) * fb,
        PowerSeries.X ^ (m - mc) * fc⟩,
      ⟨(SqZero2.inl PowerSeries.X) ^ m, m, rfl⟩⟩, ?_⟩
    simp only [RingHom.algebraMap_toAlgebra, SqZero2.pow_inl]
    apply SqZero2.ext
    · simp only [SqZero2.mul_a, SqZero2.map_a, SqZero2.inl_a]
      rw [← Nat.add_sub_of_le hma, pow_add, map_mul, ← mul_assoc, hfa, map_mul, mul_comm]
      simp
    · simp only [SqZero2.mul_b, SqZero2.map_a, SqZero2.map_b, SqZero2.inl_a, SqZero2.inl_b,
        map_zero, mul_zero, zero_add]
      rw [← Nat.add_sub_of_le hmb, pow_add, map_mul, ← mul_assoc, hfb, map_mul, mul_comm]
      simp
    · simp only [SqZero2.mul_c, SqZero2.map_a, SqZero2.map_c, SqZero2.inl_a, SqZero2.inl_c,
        map_zero, mul_zero, zero_add]
      rw [← Nat.add_sub_of_le hmc, pow_add, map_mul, ← mul_assoc, hfc, map_mul, mul_comm]
      simp
  · intro b₁ b₂ hb
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    apply SqZero2.ext
    · exact IsFractionRing.injective PS L (congrArg SqZero2.a hb)
    · exact IsFractionRing.injective PS L (congrArg SqZero2.b hb)
    · exact IsFractionRing.injective PS L (congrArg SqZero2.c hb)

instance flat_B_C : Module.Flat B C :=
  letI := isLocalization_B_C
  IsLocalization.flat C (Submonoid.powers (SqZero2.inl PowerSeries.X : B))

/-! ### Part 6: Flat base change for vanishing of `Ext` -/

section FlatBaseChange

open TensorProduct

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R] [Module.Flat R S]

noncomputable def baseChangeHomTensor (N M : Type) [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] :
    S ⊗[R] (N →ₗ[R] M) →ₗ[S] (S ⊗[R] N →ₗ[S] S ⊗[R] M) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        { toFun := fun f => s • LinearMap.baseChange S f
          map_add' := fun f g => by simp [LinearMap.baseChange_add]
          map_smul' := fun r f => by
            apply LinearMap.ext
            intro x
            induction x using TensorProduct.induction_on with
            | zero => simp
            | tmul s' n =>
              simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, smul_tmul',
                RingHom.id_apply, smul_eq_mul]
              exact (TensorProduct.smul_tmul r (s * s') (f n)).symm
            | add x y hx hy => rw [map_add, map_add, hx, hy] }
      map_add' := fun s₁ s₂ => by ext f x; simp [add_smul]
      map_smul' := fun s₁ s₂ => by ext f x; simp [mul_smul] }

@[simp]
lemma baseChangeHomTensor_tmul (N M : Type) [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] (s : S) (f : N →ₗ[R] M) :
    baseChangeHomTensor (R := R) (S := S) N M (s ⊗ₜ f) = s • LinearMap.baseChange S f := by
  simp [baseChangeHomTensor]

lemma baseChangeHomTensor_bijective_fin (k : ℕ) (M : Type) [AddCommGroup M] [Module R M] :
    Function.Bijective (baseChangeHomTensor (R := R) (S := S) (Fin k → R) M) := by
  let e1 : ((Fin k → R) →ₗ[R] M) ≃ₗ[R] (Fin k → M) :=
    LinearEquiv.piRing R M (Fin k) R
  let e2 : S ⊗[R] ((Fin k → R) →ₗ[R] M) ≃ₗ[S] (Fin k → S ⊗[R] M) :=
    (AlgebraTensorModule.congr (LinearEquiv.refl S S) e1).trans
      (TensorProduct.piRight R S S (fun _ : Fin k => M))
  let e3 : (S ⊗[R] (Fin k → R)) ≃ₗ[S] (Fin k → S) :=
    TensorProduct.piScalarRight R S S (Fin k)
  let e4 : (S ⊗[R] (Fin k → R) →ₗ[S] S ⊗[R] M) ≃ₗ[S] (Fin k → S ⊗[R] M) :=
    (LinearEquiv.congrLeft (S ⊗[R] M) S e3).trans
      (LinearEquiv.piRing S (S ⊗[R] M) (Fin k) S)
  have hcomp : e4.toLinearMap ∘ₗ baseChangeHomTensor (R := R) (S := S) (Fin k → R) M =
      e2.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s f
    ext i
    have hsingle : e3.symm (Pi.single i 1) = (1 : S) ⊗ₜ[R] (Pi.single i (1 : R)) := by
      apply e3.injective
      ext j
      simp [e3, Pi.single_apply]
    change (s • LinearMap.baseChange S f) (e3.symm (Pi.single i 1)) =
      (e2 (s ⊗ₜ[R] f)) i
    rw [hsingle]
    simp [e2, e1, smul_tmul']
  have hbij : Function.Bijective (e4.toLinearMap ∘ₗ baseChangeHomTensor (R := R) (S := S) (Fin k → R) M) := by
    rw [hcomp]; exact e2.bijective
  exact (Function.Bijective.of_comp_iff' e4.bijective _).mp hbij

lemma baseChangeHomTensor_surjective_of_finite (N M : Type) [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] [Module.Finite R N] :
    Function.Surjective (baseChangeHomTensor (R := R) (S := S) N M) := by
  obtain ⟨k₀, p, hp⟩ := Module.Finite.exists_fin' R N
  have hker_fg : Module.Finite R (LinearMap.ker p) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  obtain ⟨k₁, q, hq⟩ := Module.Finite.exists_fin' R (LinearMap.ker p)
  let d : (Fin k₁ → R) →ₗ[R] (Fin k₀ → R) := (LinearMap.ker p).subtype.comp q
  have hpd : p.comp d = 0 := by
    apply LinearMap.ext; intro x; exact (q x).2
  have hex_R : Function.Exact d p := by
    rw [LinearMap.exact_iff]
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hq ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact (q y).2
  intro g
  let g₀ : S ⊗[R] (Fin k₀ → R) →ₗ[S] S ⊗[R] M := g.comp (LinearMap.baseChange S p)
  obtain ⟨u₀, hu₀⟩ := (baseChangeHomTensor_bijective_fin (R := R) (S := S) k₀ M).2 g₀
  -- Define precomposition maps on Hom_R(-, M)
  let p_star : (N →ₗ[R] M) →ₗ[R] ((Fin k₀ → R) →ₗ[R] M) :=
    { toFun := fun f => f.comp p
      map_add' := fun f₁ f₂ => by apply LinearMap.ext; intro; simp
      map_smul' := fun r f => by apply LinearMap.ext; intro; simp }
  let d_star : ((Fin k₀ → R) →ₗ[R] M) →ₗ[R] ((Fin k₁ → R) →ₗ[R] M) :=
    { toFun := fun f => f.comp d
      map_add' := fun f₁ f₂ => by apply LinearMap.ext; intro; simp
      map_smul' := fun r f => by apply LinearMap.ext; intro; simp }
  have hex_hom : Function.Exact p_star d_star := by
    rw [LinearMap.exact_iff]
    ext f
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hfd
      have hker : LinearMap.ker p ≤ LinearMap.ker f := by
        intro x hx
        obtain ⟨y, hy⟩ := (hex_R x).mp hx
        rw [← hy]
        exact LinearMap.congr_fun hfd y
      let eP := p.quotKerEquivOfSurjective hp
      refine ⟨(Submodule.liftQ (LinearMap.ker p) f hker).comp eP.symm.toLinearMap, ?_⟩
      apply LinearMap.ext; intro x
      simp only [p_star, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply]
      have : eP.symm (p x) = Submodule.Quotient.mk x := by
        apply eP.injective
        simp [eP]
      rw [this]
      rfl
    · rintro ⟨h, rfl⟩
      apply LinearMap.ext; intro y
      simp only [d_star, p_star, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.zero_apply]
      rw [show p (d y) = 0 from LinearMap.congr_fun hpd y, map_zero]
  have hex_S : Function.Exact (p_star.lTensor S) (d_star.lTensor S) :=
    Module.Flat.lTensor_exact S hex_hom
  have hnat_d : ∀ u : S ⊗[R] ((Fin k₀ → R) →ₗ[R] M),
      baseChangeHomTensor (R := R) (S := S) (Fin k₁ → R) M (d_star.lTensor S u) =
        (baseChangeHomTensor (R := R) (S := S) (Fin k₀ → R) M u).comp (LinearMap.baseChange S d) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul s f =>
      apply LinearMap.ext; intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s' y => simp [d_star, smul_tmul']
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    | add x y hx hy => simp [hx, hy, LinearMap.add_comp]
  have hd_u₀ : d_star.lTensor S u₀ = 0 := by
    apply (baseChangeHomTensor_bijective_fin (R := R) (S := S) k₁ M).1
    rw [map_zero, hnat_d, hu₀]
    apply LinearMap.ext; intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s' y =>
      simp only [g₀, LinearMap.coe_comp, Function.comp_apply, LinearMap.baseChange_tmul,
        LinearMap.zero_apply]
      rw [show p (d y) = 0 from LinearMap.congr_fun hpd y, tmul_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  obtain ⟨u, hu⟩ := (hex_S u₀).mp hd_u₀
  refine ⟨u, ?_⟩
  have hnat_p : ∀ v : S ⊗[R] (N →ₗ[R] M),
      baseChangeHomTensor (R := R) (S := S) (Fin k₀ → R) M (p_star.lTensor S v) =
        (baseChangeHomTensor (R := R) (S := S) N M v).comp (LinearMap.baseChange S p) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul s f =>
      apply LinearMap.ext; intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s' y => simp [p_star, smul_tmul']
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    | add x y hx hy => simp [hx, hy, LinearMap.add_comp]
  have hcomp_eq : (baseChangeHomTensor (R := R) (S := S) N M u).comp (LinearMap.baseChange S p) =
      g.comp (LinearMap.baseChange S p) := by
    rw [← hnat_p u, hu, hu₀]
  have hsurj_p : Function.Surjective (LinearMap.baseChange S p) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul s n =>
      obtain ⟨x, rfl⟩ := hp n
      exact ⟨s ⊗ₜ x, by simp⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩
  apply LinearMap.ext; intro z
  obtain ⟨w, rfl⟩ := hsurj_p z
  exact LinearMap.congr_fun hcomp_eq w

lemma subsingleton_ext_baseChange (M : Type) [AddCommGroup M] [Module R M] :
    ∀ (k : ℕ) (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N],
      Subsingleton (Abelian.Ext (ModuleCat.of R N) (ModuleCat.of R M) (k + 1)) →
        Subsingleton (Abelian.Ext (ModuleCat.of S (S ⊗[R] N)) (ModuleCat.of S (S ⊗[R] M)) (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro N _ _ _ hsub
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' R N
    let K := LinearMap.ker p
    have hK_fg : Module.Finite R K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    let Sc : ShortComplex (ModuleCat.{0} R) := p.shortComplexKer
    have hSc : Sc.ShortExact := LinearMap.shortExact_shortComplexKer hp
    -- Base change of the short exact sequence to S
    let iS : ModuleCat.of S (S ⊗[R] K) ⟶ ModuleCat.of S (S ⊗[R] (Fin m → R)) :=
      ModuleCat.ofHom (LinearMap.baseChange S K.subtype)
    let pS : ModuleCat.of S (S ⊗[R] (Fin m → R)) ⟶ ModuleCat.of S (S ⊗[R] N) :=
      ModuleCat.ofHom (LinearMap.baseChange S p)
    have hipS : iS ≫ pS = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul s x => simp [iS, pS]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    let ScS : ShortComplex (ModuleCat.{0} S) := ShortComplex.mk iS pS hipS
    have hScS : ScS.ShortExact := by
      refine
        { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact ScS).mpr ?_
          mono_f := (ModuleCat.mono_iff_injective iS).mpr ?_
          epi_g := (ModuleCat.epi_iff_surjective pS).mpr ?_ }
      · exact Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map p)
      · exact Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype
      · exact LinearMap.lTensor_surjective S hp
    have hprojS : Projective ScS.X₂ := by
      let e : S ⊗[R] (Fin m → R) ≃ₗ[S] (Fin m → S) :=
        TensorProduct.piScalarRight R S S (Fin m)
      have : Module.Projective S (S ⊗[R] (Fin m → R)) :=
        Module.Projective.of_equiv e.symm
      exact inferInstance
    -- Surjectivity of Hom_R(P, M) → Hom_R(K, M)
    have hsurj_R : Function.Surjective (fun f : (Fin m → R) →ₗ[R] M => f.comp K.subtype) := by
      intro g
      have hg0 : hSc.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom g)) (add_comm 1 0) = 0 :=
        Subsingleton.elim _ _
      obtain ⟨e₂, he₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSc (ModuleCat.of R M)
        (Abelian.Ext.mk₀ (ModuleCat.ofHom g)) (add_comm 1 0) hg0
      obtain ⟨f, rfl⟩ := Abelian.Ext.homEquiv₀.symm.surjective e₂
      refine ⟨f.hom, ?_⟩
      have hmk : Abelian.Ext.mk₀ (Sc.f ≫ f) = Abelian.Ext.mk₀ (ModuleCat.ofHom g) := by
        simpa [Abelian.Ext.mk₀_comp_mk₀] using he₂
      have hf' := Abelian.Ext.homEquiv₀.symm.injective hmk
      ext x
      exact congrArg (fun φ : ModuleCat.of R K ⟶ ModuleCat.of R M => φ x) hf'
    -- Surjectivity of Hom_S(S⊗P, S⊗M) → Hom_S(S⊗K, S⊗M)
    have hsurj_S : Function.Surjective
        (fun f : (S ⊗[R] (Fin m → R)) →ₗ[S] (S ⊗[R] M) => f.comp (LinearMap.baseChange S K.subtype)) := by
      intro g
      obtain ⟨u, rfl⟩ := baseChangeHomTensor_surjective_of_finite (R := R) (S := S) K M g
      let i_star : ((Fin m → R) →ₗ[R] M) →ₗ[R] (K →ₗ[R] M) :=
        { toFun := fun f => f.comp K.subtype
          map_add' := fun _ _ => by apply LinearMap.ext; intro; simp
          map_smul' := fun _ _ => by apply LinearMap.ext; intro; simp }
      obtain ⟨v, rfl⟩ := LinearMap.lTensor_surjective S (g := i_star) hsurj_R u
      refine ⟨baseChangeHomTensor (R := R) (S := S) (Fin m → R) M v, ?_⟩
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul s f =>
        apply LinearMap.ext; intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul s' x => simp [i_star, smul_tmul']
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      | add x y hx hy => simp [hx, hy, LinearMap.add_comp]
    refine subsingleton_of_forall_eq 0 fun e => ?_
    obtain ⟨e₁, he₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hScS (ModuleCat.of S (S ⊗[R] M)) e
      (Abelian.Ext.eq_zero_of_projective _) (add_comm 1 0)
    obtain ⟨g, rfl⟩ := Abelian.Ext.homEquiv₀.symm.surjective e₁
    obtain ⟨f, hf⟩ := hsurj_S g.hom
    have hfg : ScS.f ≫ ModuleCat.ofHom f = g := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; exact LinearMap.congr_fun hf z
    rw [← he₁, ← hfg]
    change hScS.extClass.comp (Abelian.Ext.mk₀ (ScS.f ≫ ModuleCat.ofHom f)) (add_comm 1 0) = 0
    rw [← Abelian.Ext.mk₀_comp_mk₀]
    exact hScS.extClass_comp_assoc _
  | succ k ih =>
    intro N _ _ _ hsub
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' R N
    let K := LinearMap.ker p
    have hK_fg : Module.Finite R K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    let Sc : ShortComplex (ModuleCat.{0} R) := p.shortComplexKer
    have hSc : Sc.ShortExact := LinearMap.shortExact_shortComplexKer hp
    have hK_sub : Subsingleton (Abelian.Ext (ModuleCat.of R K) (ModuleCat.of R M) (k + 1)) := by
      refine subsingleton_of_forall_eq 0 fun e₁ => ?_
      have he₁ : hSc.extClass.comp e₁ (add_comm 1 (k + 1)) = 0 := Subsingleton.elim _ _
      obtain ⟨e₂, he₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSc (ModuleCat.of R M) e₁
        (add_comm 1 (k + 1)) he₁
      rw [← he₂, Abelian.Ext.eq_zero_of_projective e₂, Abelian.Ext.comp_zero]
    have hKS_sub : Subsingleton (Abelian.Ext (ModuleCat.of S (S ⊗[R] K)) (ModuleCat.of S (S ⊗[R] M)) (k + 1)) :=
      ih K hK_sub
    let iS : ModuleCat.of S (S ⊗[R] K) ⟶ ModuleCat.of S (S ⊗[R] (Fin m → R)) :=
      ModuleCat.ofHom (LinearMap.baseChange S K.subtype)
    let pS : ModuleCat.of S (S ⊗[R] (Fin m → R)) ⟶ ModuleCat.of S (S ⊗[R] N) :=
      ModuleCat.ofHom (LinearMap.baseChange S p)
    have hipS : iS ≫ pS = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul s x => simp [iS, pS]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    let ScS : ShortComplex (ModuleCat.{0} S) := ShortComplex.mk iS pS hipS
    have hScS : ScS.ShortExact := by
      refine
        { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact ScS).mpr ?_
          mono_f := (ModuleCat.mono_iff_injective iS).mpr ?_
          epi_g := (ModuleCat.epi_iff_surjective pS).mpr ?_ }
      · exact Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map p)
      · exact Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype
      · exact LinearMap.lTensor_surjective S hp
    have hprojS : Projective ScS.X₂ := by
      let e : S ⊗[R] (Fin m → R) ≃ₗ[S] (Fin m → S) :=
        TensorProduct.piScalarRight R S S (Fin m)
      have : Module.Projective S (S ⊗[R] (Fin m → R)) :=
        Module.Projective.of_equiv e.symm
      exact inferInstance
    refine subsingleton_of_forall_eq 0 fun e => ?_
    obtain ⟨e₁, he₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hScS (ModuleCat.of S (S ⊗[R] M)) e
      (Abelian.Ext.eq_zero_of_projective _) (add_comm 1 (k + 1))
    rw [← he₁, Subsingleton.elim e₁ 0, Abelian.Ext.comp_zero]

end FlatBaseChange

/-! ### Part 7: `Ext^i_C(L, C) ≠ 0` for all `i ≥ 1` -/

noncomputable instance moduleCL : Module C L :=
  Module.compHom L (SqZero2.projA : C →+* L)

@[simp] lemma smul_CL (c : C) (l : L) : c • l = c.a * l := rfl

lemma ext_C_L_C_not_subsingleton :
    ∀ k : ℕ, ¬ Subsingleton (Abelian.Ext (ModuleCat.of C L) (ModuleCat.of C C) (k + 1)) := by
  let iL : (L × L) →ₗ[C] C :=
    { toFun := fun p => ⟨0, p.1, p.2⟩
      map_add' := fun _ _ => by apply SqZero2.ext <;> simp
      map_smul' := fun c p => by apply SqZero2.ext <;> simp }
  let pL : C →ₗ[C] L :=
    { toFun := fun c => c.a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hip : ModuleCat.ofHom iL ≫ ModuleCat.ofHom pL = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p; rfl
  let Sc : ShortComplex (ModuleCat.{0} C) :=
    ShortComplex.mk (ModuleCat.ofHom iL) (ModuleCat.ofHom pL) hip
  have hSc : Sc.ShortExact := by
    refine
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact Sc).mpr ?_
        mono_f := (ModuleCat.mono_iff_injective _).mpr ?_
        epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
    · intro c
      constructor
      · intro hca
        refine ⟨(c.b, c.c), ?_⟩
        apply SqZero2.ext
        · exact hca.symm
        · rfl
        · rfl
      · rintro ⟨p, rfl⟩; rfl
    · intro p q hpq
      ext
      · exact congrArg SqZero2.b hpq
      · exact congrArg SqZero2.c hpq
    · intro l
      exact ⟨⟨l, 0, 0⟩, rfl⟩
  have hprojC : Projective Sc.X₂ := inferInstance
  intro k
  induction k with
  | zero =>
    intro hsub
    let g : (L × L) →ₗ[C] C :=
      { toFun := fun p => ⟨0, p.1, 0⟩
        map_add' := fun _ _ => by apply SqZero2.ext <;> simp
        map_smul' := fun c p => by apply SqZero2.ext <;> simp }
    have hg0 : hSc.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom g)) (add_comm 1 0) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨e₂, he₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSc (ModuleCat.of C C)
      (Abelian.Ext.mk₀ (ModuleCat.ofHom g)) (add_comm 1 0) hg0
    obtain ⟨f, rfl⟩ := Abelian.Ext.homEquiv₀.symm.surjective e₂
    have hmk : Abelian.Ext.mk₀ (Sc.f ≫ f) = Abelian.Ext.mk₀ (ModuleCat.ofHom g) := by
      simpa [Abelian.Ext.mk₀_comp_mk₀] using he₂
    have hf := Abelian.Ext.homEquiv₀.symm.injective hmk
    have h1 := congrArg (fun φ : ModuleCat.of C (L × L) ⟶ ModuleCat.of C C => (φ (1, 0)).b) hf
    have h2 := congrArg (fun φ : ModuleCat.of C (L × L) ⟶ ModuleCat.of C C => (φ (0, 1)).c) hf
    have hf_smul (c : C) : f c = c * f 1 := by
      have := f.hom.map_smul c 1
      simpa using this
    have h1' : (f 1).a = 1 := by
      have : f (Sc.f (1, 0)) = ⟨0, 1, 0⟩ * f 1 := hf_smul ⟨0, 1, 0⟩
      have hb := congrArg SqZero2.b this
      simp only [SqZero2.mul_b, zero_mul, one_mul, zero_add] at hb
      exact hb.symm.trans h1
    have h2' : (f 1).a = 0 := by
      have : f (Sc.f (0, 1)) = ⟨0, 0, 1⟩ * f 1 := hf_smul ⟨0, 0, 1⟩
      have hc := congrArg SqZero2.c this
      simp only [SqZero2.mul_c, zero_mul, one_mul, zero_add] at hc
      exact hc.symm.trans h2
    exact one_ne_zero (h1'.symm.trans h2')
  | succ k ih =>
    intro hsub
    apply ih
    -- Show Ext^{k+1}(L × L, C) = 0, then retract L ↪ L × L gives Ext^{k+1}(L, C) = 0
    have hprod : Subsingleton (Abelian.Ext (ModuleCat.of C (L × L)) (ModuleCat.of C C) (k + 1)) := by
      refine subsingleton_of_forall_eq 0 fun e₁ => ?_
      have he₁ : hSc.extClass.comp e₁ (add_comm 1 (k + 1)) = 0 := Subsingleton.elim _ _
      obtain ⟨e₂, he₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSc (ModuleCat.of C C) e₁
        (add_comm 1 (k + 1)) he₁
      rw [← he₂, Abelian.Ext.eq_zero_of_projective e₂, Abelian.Ext.comp_zero]
    let inlL : ModuleCat.of C L ⟶ ModuleCat.of C (L × L) :=
      ModuleCat.ofHom (LinearMap.inl C L L)
    let fstL : ModuleCat.of C (L × L) ⟶ ModuleCat.of C L :=
      ModuleCat.ofHom (LinearMap.fst C L L)
    refine subsingleton_of_forall_eq 0 fun e => ?_
    have h0 : (Abelian.Ext.mk₀ fstL).comp e (zero_add (k + 1)) = 0 := Subsingleton.elim _ _
    have h1 : (Abelian.Ext.mk₀ inlL).comp ((Abelian.Ext.mk₀ fstL).comp e (zero_add (k + 1))) (zero_add (k + 1)) = 0 := by
      rw [h0, Abelian.Ext.comp_zero]
    rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add (k + 1)) (zero_add (k + 1)),
      Abelian.Ext.mk₀_comp_mk₀] at h1
    have hid : inlL ≫ fstL = 𝟙 (ModuleCat.of C L) := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro l; rfl
    rw [hid, Abelian.Ext.mk₀_id_comp] at h1
    exact h1

/-! ### Part 8: Putting it all together to refute `main` -/

noncomputable instance moduleBPS : Module B PS :=
  Module.compHom PS (SqZero2.projA : B →+* PS)

@[simp] lemma smul_BPS (b : B) (f : PS) : b • f = b.a * f := rfl

open TensorProduct in
lemma not_finiteInjDimMCM_A : ¬ Nonempty (FiniteInjDimMCM A) := by
  rintro ⟨⟨M, hAG, hMod, hFin, hNT, hDepth, n, hInj⟩⟩
  let := hAG
  let := hMod
  let := hFin
  let := hNT
  let := hInj
  -- Step 1: Ext^{n+1}_A(A/m_A, M) = 0 and Ext^{n+2}_A(A/m_A, M) = 0
  let mA := IsLocalRing.maximalIdeal A
  have hExtA (i : ℕ) (hi : n + 1 ≤ i) :
      Subsingleton (Abelian.Ext (ModuleCat.of A (A ⧸ mA)) (ModuleCat.of A M) i) :=
    HasInjectiveDimensionLT.subsingleton (ModuleCat.of A M) (n + 1) i hi _
  -- Step 2: Base change to B: Ext^i_B(B ⊗_A (A/m_A), B ⊗_A M) = 0 for i ≥ n + 1
  have hExtB_tens (i : ℕ) (hi : n + 1 ≤ i) :
      Subsingleton (Abelian.Ext (ModuleCat.of B (B ⊗[A] (A ⧸ mA))) (ModuleCat.of B (B ⊗[A] M)) i) := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    exact subsingleton_ext_baseChange (R := A) (S := B) M k (A ⧸ mA) (hExtA (k + 1) hi)
  -- Step 3: Show B ⊗_A (A/m_A) ≃ₗ[B] B / m_B
  let mB : Ideal B := IsLocalRing.maximalIdeal B
  have hmem_mB (b : B) : b ∈ mB ↔ PowerSeries.constantCoeff b.a = 0 := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, SqZero2.isUnit_iff,
      PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
  have hmA_map : Ideal.map phi mA = mB := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap, hmem_mB, ← mem_maximalIdeal_A_iff]
      exact hz
    · intro b hb
      rw [hmem_mB] at hb
      obtain ⟨z, b', hzb⟩ := phi_surj_mod_x b
      have hz_mem : z ∈ mA := by
        rw [mem_maximalIdeal_A_iff]
        have := congrArg (PowerSeries.constantCoeff ∘ SqZero2.a) hzb
        simp [hb] at this
        exact this.symm
      rw [hzb]
      refine Ideal.add_mem _ (Ideal.mem_map_of_mem phi hz_mem) ?_
      rw [← phi_xA]
      exact Ideal.mul_mem_right b' _ (Ideal.mem_map_of_mem phi xA_mem_maximalIdeal)
  let e_res : B ⊗[A] (A ⧸ mA) ≃ₗ[B] (B ⧸ mB) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B mA).symm.toLinearEquiv.trans
      (Submodule.quotEquivOfEq _ _ hmA_map)
  let e_resB : ModuleCat.of B (B ⊗[A] (A ⧸ mA)) ≅ ModuleCat.of B (B ⧸ mB) :=
    e_res.toModuleIso
  have hExtB_res (i : ℕ) (hi : n + 1 ≤ i) :
      Subsingleton (Abelian.Ext (ModuleCat.of B (B ⧸ mB)) (ModuleCat.of B (B ⊗[A] M)) i) := by
    have := hExtB_tens i hi
    refine subsingleton_of_forall_eq 0 fun e => ?_
    have h0 : (Abelian.Ext.mk₀ e_resB.hom).comp e (zero_add i) = 0 := Subsingleton.elim _ _
    have h1 := congrArg (fun x => (Abelian.Ext.mk₀ e_resB.inv).comp x (zero_add i)) h0
    rw [Abelian.Ext.comp_zero,
      ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add i) (zero_add i),
      Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.mk₀_id_comp] at h1
    exact h1
  -- Step 4: Short exact sequence 0 → PS →[·X] PS → B / mB → 0 of B-modules + Nakayama!
  let mulX_PS : PS →ₗ[B] PS :=
    { toFun := fun f => PowerSeries.X * f
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun b f => by simp only [RingHom.id_apply, smul_BPS]; ring }
  let mkQ_PS : PS →ₗ[B] (B ⧸ mB) :=
    { toFun := fun f => Ideal.Quotient.mk mB ⟨f, 0, 0⟩
      map_add' := fun f₁ f₂ => by
        have : (⟨f₁ + f₂, 0, 0⟩ : B) = ⟨f₁, 0, 0⟩ + ⟨f₂, 0, 0⟩ := by apply SqZero2.ext <;> simp
        rw [this, map_add]
      map_smul' := fun b f => by
        simp only [RingHom.id_apply, smul_BPS]
        change Ideal.Quotient.mk mB ⟨b.a * f, 0, 0⟩ =
          Ideal.Quotient.mk mB (b * ⟨f, 0, 0⟩)
        rw [Ideal.Quotient.eq, hmem_mB]
        simp }
  have hcomp_PS : ModuleCat.ofHom mulX_PS ≫ ModuleCat.ofHom mkQ_PS = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
    change Ideal.Quotient.mk mB ⟨PowerSeries.X * f, 0, 0⟩ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hmem_mB]
    simp
  let ScPS : ShortComplex (ModuleCat.{0} B) :=
    ShortComplex.mk (ModuleCat.ofHom mulX_PS) (ModuleCat.ofHom mkQ_PS) hcomp_PS
  have hScPS : ScPS.ShortExact := by
    refine
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact ScPS).mpr ?_
        mono_f := (ModuleCat.mono_iff_injective _).mpr ?_
        epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
    · intro f
      change Ideal.Quotient.mk mB ⟨f, 0, 0⟩ = 0 ↔ f ∈ Set.range mulX_PS
      rw [Ideal.Quotient.eq_zero_iff_mem, hmem_mB, ← PowerSeries.X_dvd_iff]
      exact ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩
    · intro f₁ f₂ h
      exact mul_left_cancel₀ PowerSeries.X_ne_zero h
    · intro q
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨b.a, ?_⟩
      change Ideal.Quotient.mk mB ⟨b.a, 0, 0⟩ = Ideal.Quotient.mk mB b
      rw [Ideal.Quotient.eq, hmem_mB]
      simp
  have hExtB_PS_sub : Subsingleton (Abelian.Ext (ModuleCat.of B PS) (ModuleCat.of B (B ⊗[A] M)) (n + 1)) := by
    have : Module.Finite B PS :=
      Module.Finite.of_surjective (f := ({
        toFun := fun b : B => b.a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } : B →ₗ[B] PS)) (fun p => ⟨⟨p, 0, 0⟩, rfl⟩)
    have : Module.Finite B (B ⊗[A] M) := inferInstance
    let E := Abelian.Ext (ModuleCat.of B PS) (ModuleCat.of B (B ⊗[A] M)) (n + 1)
    have : Module.Finite B E := ModuleCat.finite_ext B _ _ (n + 1)
    have hsurj_X : ∀ e : E, ∃ e' : E, (SqZero2.inl PowerSeries.X : B) • e' = e := by
      intro e
      have := hExtB_res (n + 2) (by omega)
      have he0 : hScPS.extClass.comp e (add_comm 1 (n + 1)) = 0 := Subsingleton.elim _ _
      obtain ⟨e', he'⟩ := Abelian.Ext.contravariant_sequence_exact₁ hScPS (ModuleCat.of B (B ⊗[A] M)) e
        (add_comm 1 (n + 1)) he0
      refine ⟨e', ?_⟩
      have hsmul : ModuleCat.ofHom mulX_PS = (SqZero2.inl PowerSeries.X : B) • 𝟙 (ModuleCat.of B PS) := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro f; simp [mulX_PS, SqZero2.inl]
      change (Abelian.Ext.mk₀ (ModuleCat.ofHom mulX_PS)).comp e' (zero_add (n + 1)) = e at he'
      rw [hsmul] at he'
      simpa [Abelian.Ext.mk₀_smul, Abelian.Ext.smul_comp, Abelian.Ext.mk₀_id_comp] using he'
    have htop : (⊤ : Submodule B E) ≤ mB • (⊤ : Submodule B E) := by
      intro e _
      obtain ⟨e', rfl⟩ := hsurj_X e
      have hx_mB : (SqZero2.inl PowerSeries.X : B) ∈ mB := by
        rw [hmem_mB]; simp [SqZero2.inl]
      exact Submodule.smul_mem_smul hx_mB Submodule.mem_top
    have hbot : (⊤ : Submodule B E) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot mB ⊤
        (Module.Finite.fg_top (R := B) (M := E)) htop
        (by rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal B) bot_ne_top])
    refine subsingleton_of_forall_eq 0 fun e => ?_
    have : e ∈ (⊥ : Submodule B E) := hbot ▸ Submodule.mem_top
    exact (Submodule.mem_bot B).mp this
  -- Step 5: Base change from B to C: Ext^{n+1}_C(C ⊗_B PS, C ⊗_B (B ⊗_A M)) = 0
  have : Module.Finite B PS :=
    Module.Finite.of_surjective (f := ({
      toFun := fun b : B => b.a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } : B →ₗ[B] PS)) (fun p => ⟨⟨p, 0, 0⟩, rfl⟩)
  have hExtC_tens : Subsingleton (Abelian.Ext (ModuleCat.of C (C ⊗[B] PS))
      (ModuleCat.of C (C ⊗[B] (B ⊗[A] M))) (n + 1)) :=
    subsingleton_ext_baseChange (R := B) (S := C) (B ⊗[A] M) n PS hExtB_PS_sub
  -- Step 6: Show C ⊗_B PS ≃ₗ[C] L
  let e_CPS_L : C ⊗[B] PS ≃ₗ[C] L := by
    letI : Module B L := Module.compHom L ((SqZero2.projA : C →+* L).comp (algebraMap B C))
    haveI : IsScalarTower B C L := ⟨fun b c l => by
      change (algebraMap B C b * c).a * l = (algebraMap B C b).a * (c.a * l)
      simp [mul_assoc]⟩
    let toL : C ⊗[B] PS →ₗ[C] L :=
      TensorProduct.AlgebraTensorModule.lift
        { toFun := fun c =>
            { toFun := fun f => c.a * algebraMap PS L f
              map_add' := fun _ _ => by simp [mul_add]
              map_smul' := fun b f => by
                change c.a * algebraMap PS L (b.a * f) = (algebraMap B C b).a * (c.a * algebraMap PS L f)
                simp only [map_mul, RingHom.algebraMap_toAlgebra, SqZero2.map_a]
                ring }
          map_add' := fun _ _ => by apply LinearMap.ext; intro; simp [add_mul]
          map_smul' := fun _ _ => by apply LinearMap.ext; intro; simp [mul_assoc] }
    let fromL : L →ₗ[C] C ⊗[B] PS :=
      { toFun := fun l => (⟨l, 0, 0⟩ : C) ⊗ₜ[B] (1 : PS)
        map_add' := fun l₁ l₂ => by
          have : (⟨l₁ + l₂, 0, 0⟩ : C) = ⟨l₁, 0, 0⟩ + ⟨l₂, 0, 0⟩ := by apply SqZero2.ext <;> simp
          rw [this, TensorProduct.add_tmul]
        map_smul' := fun c l => by
          change (⟨c.a * l, 0, 0⟩ : C) ⊗ₜ[B] (1 : PS) = c • ((⟨l, 0, 0⟩ : C) ⊗ₜ[B] (1 : PS))
          rw [TensorProduct.smul_tmul']
          have hnil (u v : L) : (⟨0, u, v⟩ : C) ⊗ₜ[B] (1 : PS) = 0 := by
            have h1 : (⟨0, u, v⟩ : C) = ⟨u, 0, 0⟩ * (algebraMap B C ⟨0, 1, 0⟩) +
                ⟨v, 0, 0⟩ * (algebraMap B C ⟨0, 0, 1⟩) := by
              apply SqZero2.ext <;> simp [RingHom.algebraMap_toAlgebra]
            rw [h1, TensorProduct.add_tmul]
            have hz1 : (⟨u, 0, 0⟩ * algebraMap B C ⟨0, 1, 0⟩) ⊗ₜ[B] (1 : PS) = 0 := by
              rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, smul_BPS]; simp
            have hz2 : (⟨v, 0, 0⟩ * algebraMap B C ⟨0, 0, 1⟩) ⊗ₜ[B] (1 : PS) = 0 := by
              rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, smul_BPS]; simp
            rw [hz1, hz2, add_zero]
          have hsplit : c * ⟨l, 0, 0⟩ = ⟨c.a * l, 0, 0⟩ + ⟨0, c.b * l, c.c * l⟩ := by
            apply SqZero2.ext <;> simp
          rw [smul_eq_mul, hsplit, TensorProduct.add_tmul, hnil, add_zero] }
    refine LinearEquiv.ofLinearMap toL fromL ?_ ?_
    · apply LinearMap.ext; intro l; simp [toL, fromL]
    · apply TensorProduct.AlgebraTensorModule.ext
      intro c f
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, toL, fromL,
        TensorProduct.AlgebraTensorModule.lift_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hnil (u v : L) : (⟨0, u, v⟩ : C) ⊗ₜ[B] f = 0 := by
        have h1 : (⟨0, u, v⟩ : C) = ⟨u, 0, 0⟩ * (algebraMap B C ⟨0, 1, 0⟩) +
            ⟨v, 0, 0⟩ * (algebraMap B C ⟨0, 0, 1⟩) := by
          apply SqZero2.ext <;> simp [RingHom.algebraMap_toAlgebra]
        rw [h1, TensorProduct.add_tmul]
        have hz1 : (⟨u, 0, 0⟩ * algebraMap B C ⟨0, 1, 0⟩) ⊗ₜ[B] f = 0 := by
          rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, smul_BPS]; simp
        have hz2 : (⟨v, 0, 0⟩ * algebraMap B C ⟨0, 0, 1⟩) ⊗ₜ[B] f = 0 := by
          rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, smul_BPS]; simp
        rw [hz1, hz2, add_zero]
      have hsplit : c = ⟨c.a, 0, 0⟩ + ⟨0, c.b, c.c⟩ := by apply SqZero2.ext <;> simp
      conv_rhs => rw [hsplit, TensorProduct.add_tmul, hnil, add_zero]
      have htoL : toL (c ⊗ₜ[B] f) = c.a * algebraMap PS L f := rfl
      change (⟨toL (c ⊗ₜ[B] f), 0, 0⟩ : C) ⊗ₜ[B] (1 : PS) = (⟨c.a, 0, 0⟩ : C) ⊗ₜ[B] f
      rw [htoL]
      have h2 : (⟨c.a * algebraMap PS L f, 0, 0⟩ : C) =
          ⟨c.a, 0, 0⟩ * algebraMap B C ⟨f, 0, 0⟩ := by
        apply SqZero2.ext <;> simp [RingHom.algebraMap_toAlgebra]
      rw [h2, mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, smul_BPS]
      simp
  -- Step 7: Show M[1/xA] is nontrivial over the field A[1/xA], hence C is a direct summand of C ⊗_B (B ⊗_A M)
  let K_A := Localization.Away xA
  have : IsDomain K_A :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers xA) K_A (by
      rintro _ ⟨k, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k xA_ne_zero))
  have : IsField K_A := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    intro z hz
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, haz⟩ := IsLocalization.surj (Submonoid.powers xA) z
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at haz
      have hu : IsUnit (algebraMap A K_A (xA ^ k)) :=
        IsLocalization.map_units (M := Submonoid.powers xA) K_A ⟨xA ^ k, k, rfl⟩
      exact hz (hu.mul_left_eq_zero.mp haz)
    obtain ⟨m, h, hzh⟩ := exists_mul_eq_xA_pow ha0
    have hu2m : IsUnit (algebraMap A K_A (xA ^ (2 * m))) :=
      IsLocalization.map_units (M := Submonoid.powers xA) K_A ⟨xA ^ (2 * m), 2 * m, rfl⟩
    obtain ⟨u, hu⟩ := hu2m
    refine ⟨algebraMap A K_A (xA ^ k * h) * (u⁻¹ : K_Aˣ), ?_⟩
    calc z * (algebraMap A K_A (xA ^ k * h) * (u⁻¹ : K_Aˣ))
        = (z * algebraMap A K_A (xA ^ k)) * algebraMap A K_A h * (u⁻¹ : K_Aˣ) := by
          rw [map_mul]; ring
      _ = algebraMap A K_A a * algebraMap A K_A h * (u⁻¹ : K_Aˣ) := by rw [haz]
      _ = algebraMap A K_A (a * h) * (u⁻¹ : K_Aˣ) := by rw [map_mul]
      _ = (u : K_A) * (u⁻¹ : K_Aˣ) := by rw [hzh, hu]
      _ = 1 := Units.mul_inv u
  let : Field K_A := IsField.toField ‹IsField K_A›
  let M_loc := LocalizedModule (Submonoid.powers xA) M
  have hM_loc_nt : Nontrivial M_loc := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    obtain ⟨S, hS⟩ := hFin.fg_top
    have hkill : ∀ m ∈ S, ∃ k : ℕ, xA ^ k • m = 0 := by
      intro m _
      have h0 : LocalizedModule.mk m (1 : Submonoid.powers xA) =
          LocalizedModule.mk 0 (1 : Submonoid.powers xA) := Subsingleton.elim _ _
      rw [LocalizedModule.mk_eq] at h0
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := h0
      exact ⟨k, by simpa [Submonoid.smul_def] using hk⟩
    classical
    let K_max : ℕ := S.attach.sup fun s => Classical.choose (hkill s.1 s.2)
    have hkill_all : ∀ m : M, xA ^ K_max • m = 0 := by
      intro m
      have hm : m ∈ Submodule.span A (S : Set M) := by rw [hS]; trivial
      refine Submodule.span_induction (fun s hs => ?_) (by simp)
        (fun x y _ _ hx hy => by rw [smul_add, hx, hy, add_zero])
        (fun a x _ hx => by rw [smul_comm, hx, smul_zero]) hm
      let k := Classical.choose (hkill s hs)
      have hk : xA ^ k • s = 0 := Classical.choose_spec (hkill s hs)
      have hle : k ≤ K_max := Finset.le_sup (f := fun t : {x // x ∈ S} =>
        Classical.choose (hkill t.1 t.2)) (Finset.mem_attach S ⟨s, hs⟩)
      rw [← Nat.add_sub_of_le hle, pow_add, mul_comm, mul_smul, hk, smul_zero]
    -- Now show Module.depth A M = 0, contradicting hDepth : Module.depth A M = Module.depth A A = 1
    have hdepth0 : Module.depth A M = 0 := by
      rw [← bot_eq_zero, eq_bot_iff]
      refine sSup_le ?_
      rintro _ ⟨rs, hrs, rfl⟩
      cases rs with
      | nil => simp
      | cons r rs' =>
        exfalso
        have hrs_orig := hrs
        rw [RingTheory.Sequence.isRegular_cons_iff] at hrs
        obtain ⟨hreg, htail⟩ := hrs
        have hr_mem : r ∈ mA := by
          by_contra hnotm
          have hu : IsUnit r := by
            rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hnotm
          have htop : (⊤ : Submodule A M) = Ideal.ofList (r :: rs') • ⊤ := by
            have h1 : Ideal.ofList (r :: rs') = ⊤ :=
              Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (List.mem_cons_self ..)) hu
            have h2 : (⊤ : Ideal A) • (⊤ : Submodule A M) = ⊤ :=
              le_antisymm le_top fun m _ => by
                simpa using Submodule.smul_mem_smul (show (1 : A) ∈ (⊤ : Ideal A) from trivial)
                  (Submodule.mem_top (x := m))
            rw [h1, h2]
          exact hrs_orig.top_ne_smul htop
        obtain ⟨w, hw⟩ := mem_maximalIdeal_sq_dvd_xA hr_mem
        have hr_kill : ∀ m : M, (r ^ (2 * K_max)) • m = 0 := by
          intro m
          have : r ^ (2 * K_max) = (r ^ 2) ^ K_max := by rw [← pow_mul]
          rw [this, hw, mul_pow, mul_comm, mul_smul, hkill_all, smul_zero]
        have hreg_pow : IsSMulRegular M (r ^ (2 * K_max)) := hreg.pow (2 * K_max)
        obtain ⟨m₁, m₂, hne⟩ := hNT
        exact hne (hreg_pow (show (r ^ (2 * K_max)) • m₁ = (r ^ (2 * K_max)) • m₂ by
          rw [hr_kill m₁, hr_kill m₂]))
    rw [depth_A] at hDepth
    rw [hdepth0] at hDepth
    exact zero_ne_one hDepth
  -- Since M_loc is a nontrivial vector space over the field K_A, there is a K_A-linear retraction K_A → M_loc → K_A
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : M_loc)
  let span_v₀ : K_A →ₗ[K_A] M_loc := LinearMap.toSpanSingleton K_A M_loc v₀
  have hspan_inj : LinearMap.ker span_v₀ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    have h0 : (a - b) • v₀ = 0 := by simpa [span_v₀, sub_smul] using sub_eq_zero.mpr hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv₀)
  obtain ⟨ψ, hψ_comp⟩ := LinearMap.exists_leftInverse_of_injective span_v₀ hspan_inj
  have hψ : ψ v₀ = 1 := by
    have := LinearMap.congr_fun hψ_comp (1 : K_A)
    simpa [span_v₀] using this
  -- Map K_A →+* C via A → B → C
  let phiAC : A →+* C := (algebraMap B C).comp phi
  let : Algebra A C := RingHom.toAlgebra phiAC
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  let := isLocalization_B_C
  have hphiAC_x : IsUnit (phiAC xA) := by
    change IsUnit (algebraMap B C (phi xA))
    rw [phi_xA]
    exact IsLocalization.map_units (M := Submonoid.powers (SqZero2.inl PowerSeries.X : B)) C
      ⟨SqZero2.inl PowerSeries.X, 1, by simp⟩
  let kAC : K_A →+* C :=
    IsLocalization.lift (M := Submonoid.powers xA) (g := phiAC) (by
      rintro ⟨_, k, rfl⟩; rw [map_pow]; exact hphiAC_x.pow k)
  let : Algebra K_A C := RingHom.toAlgebra kAC
  obtain ⟨m₀, ⟨_, k₀, rfl⟩, hm₀⟩ :
      ∃ m₀ : M, ∃ s : Submonoid.powers xA, LocalizedModule.mk m₀ s = v₀ := by
    induction v₀ using LocalizedModule.induction_on with
    | h m s => exact ⟨m, s, rfl⟩
  have h_inv_x : IsUnit (algebraMap B C (SqZero2.inl PowerSeries.X)) :=
    IsLocalization.map_units (M := Submonoid.powers (SqZero2.inl PowerSeries.X : B)) C
      ⟨SqZero2.inl PowerSeries.X, 1, by simp⟩
  let uX : Cˣ := h_inv_x.unit
  have huX : (uX : C) = algebraMap B C (SqZero2.inl PowerSeries.X) := rfl
  let secC : C →ₗ[C] C ⊗[B] (B ⊗[A] M) :=
    { toFun := fun c => (c * (uX⁻¹ : Cˣ) ^ k₀) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m₀)
      map_add' := fun c₁ c₂ => by rw [add_mul, TensorProduct.add_tmul]
      map_smul' := fun c₁ c₂ => by
        simp only [RingHom.id_apply, smul_eq_mul, TensorProduct.smul_tmul', mul_assoc] }
  let liftBM_bil : B →ₗ[A] M →ₗ[A] C :=
    { toFun := fun b =>
        { toFun := fun m => algebraMap B C b * kAC (ψ (LocalizedModule.mk m 1))
          map_add' := fun m₁ m₂ => by
            have hmk : LocalizedModule.mk (m₁ + m₂) (1 : Submonoid.powers xA) =
                LocalizedModule.mk m₁ 1 + LocalizedModule.mk m₂ 1 := by
              rw [LocalizedModule.mk_add_mk]; simp
            rw [hmk, map_add, map_add, mul_add]
          map_smul' := fun a m => by
            have hmk : LocalizedModule.mk (a • m) (1 : Submonoid.powers xA) =
                algebraMap A K_A a • LocalizedModule.mk m 1 := by
              rw [algebraMap_smul, LocalizedModule.smul'_mk]
            rw [hmk, map_smul, smul_eq_mul, map_mul]
            have hka : kAC (algebraMap A K_A a) = algebraMap B C (phi a) :=
              IsLocalization.lift_eq _ a
            rw [hka]
            change algebraMap B C b * (algebraMap B C (phi a) * kAC _) =
              algebraMap B C (phi a) * (algebraMap B C b * kAC _)
            ring }
      map_add' := fun b₁ b₂ => by apply LinearMap.ext; intro m; simp [add_mul]
      map_smul' := fun a b => by
        apply LinearMap.ext; intro m
        change algebraMap B C (phi a * b) * kAC _ =
          algebraMap B C (phi a) * (algebraMap B C b * kAC _)
        rw [map_mul, mul_assoc] }
  let liftBM : B ⊗[A] M →ₗ[A] C := TensorProduct.lift liftBM_bil
  let retC : C ⊗[B] (B ⊗[A] M) →ₗ[C] C :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c =>
          { toFun := fun bm => c * liftBM bm
            map_add' := fun x y => by rw [map_add, mul_add]
            map_smul' := fun b x => by
              simp only [RingHom.id_apply]
              induction x using TensorProduct.induction_on with
              | zero => simp
              | tmul b' m =>
                simp only [TensorProduct.smul_tmul', smul_eq_mul, liftBM, TensorProduct.lift.tmul,
                  liftBM_bil, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
                change c * (algebraMap B C b * algebraMap B C b' * kAC _) =
                  algebraMap B C b * (c * (algebraMap B C b' * kAC _))
                ring
              | add x y hx hy =>
                rw [smul_add, map_add, mul_add, hx, hy, ← smul_add, map_add, mul_add] }
        map_add' := fun c₁ c₂ => by apply LinearMap.ext; intro bm; simp [add_mul]
        map_smul' := fun c₁ c₂ => by apply LinearMap.ext; intro bm; simp [mul_assoc] }
  have hret_sec : retC.comp secC = LinearMap.id := by
    apply LinearMap.ext; intro c
    have hstep : retC (secC c) = (c * (uX⁻¹ : Cˣ) ^ k₀) * liftBM ((1 : B) ⊗ₜ[A] m₀) := rfl
    change retC (secC c) = c
    rw [hstep]
    have hlift : liftBM ((1 : B) ⊗ₜ[A] m₀) = algebraMap B C 1 * kAC (ψ (LocalizedModule.mk m₀ 1)) :=
      TensorProduct.lift.tmul (1 : B) m₀
    rw [hlift, map_one, one_mul]
    have hv₀_eq : LocalizedModule.mk m₀ (1 : Submonoid.powers xA) =
        algebraMap A K_A (xA ^ k₀) • v₀ := by
      rw [← hm₀, algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      exact ⟨1, by simp [Submonoid.smul_def]⟩
    rw [hv₀_eq, map_smul, hψ, smul_eq_mul, mul_one, IsLocalization.lift_eq]
    have hphi_pow : phiAC (xA ^ k₀) = (uX : C) ^ k₀ := by
      rw [map_pow]
      change (algebraMap B C (phi xA)) ^ k₀ = (uX : C) ^ k₀
      rw [phi_xA, huX]
    rw [hphi_pow, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  -- Step 8: Retract Ext^{n+1}_C(L, C) from Ext^{n+1}_C(C ⊗_B PS, C ⊗_B (B ⊗_A M)) = 0!
  have hExtC_L_C : Subsingleton (Abelian.Ext (ModuleCat.of C L) (ModuleCat.of C C) (n + 1)) := by
    refine subsingleton_of_forall_eq 0 fun e => ?_
    let e_iso : ModuleCat.of C (C ⊗[B] PS) ≅ ModuleCat.of C L := e_CPS_L.toModuleIso
    have h0 : (Abelian.Ext.mk₀ e_iso.hom).comp (e.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom secC)) (add_zero (n + 1)))
        (zero_add (n + 1)) = 0 := Subsingleton.elim _ _
    have h1 := congrArg (fun x =>
      (Abelian.Ext.mk₀ e_iso.inv).comp (x.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom retC)) (add_zero (n + 1)))
        (zero_add (n + 1))) h0
    rw [Abelian.Ext.zero_comp, Abelian.Ext.comp_zero] at h1
    rw [Abelian.Ext.comp_assoc _ _ _ (zero_add (n + 1)) (add_zero (n + 1)) (by omega)] at h1
    rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add (n + 1)) (by omega),
      Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.mk₀_id_comp] at h1
    rw [Abelian.Ext.comp_assoc _ _ _ (add_zero (n + 1)) (add_zero 0) (by omega),
      Abelian.Ext.mk₀_comp_mk₀] at h1
    have hsr : ModuleCat.ofHom secC ≫ ModuleCat.ofHom retC = 𝟙 (ModuleCat.of C C) := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro c; exact LinearMap.congr_fun hret_sec c
    rw [hsr, Abelian.Ext.comp_mk₀_id] at h1
    exact h1
  exact ext_C_L_C_not_subsingleton n hExtC_L_C

end OMA.P_mo_438921

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438921.main) := by
  intro hmain
  exact OMA.P_mo_438921.not_finiteInjDimMCM_A
    (hmain OMA.P_mo_438921.A OMA.P_mo_438921.isCohenMacaulayLocal_A)
