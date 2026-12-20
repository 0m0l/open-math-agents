import OMAStatements.S_mo_267562
import Mathlib

-- Problem: mo-267562
-- Upstream: https://mathoverflow.net/questions/267562
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_267562
open CategoryTheory OMA.S_mo_267562
section
variable {G X Y Z : Type} [Group G] [MulAction G X] [MulAction G Y] [Groupoid.{0} Z]
  (act : G → Z ⥤ Z) (u : 𝟭 Z ≅ act 1)
  (μ : ∀ g h : G, act h ⋙ act g ≅ act (g * h))

noncomputable abbrev grp : Groupoid.{0} (EquivMapObj (X := X) act u μ) where
  Hom p q := EquivMapHom p q
  id p := ⟨fun _ => 𝟙 _, by simp⟩
  comp f h := ⟨fun x => f.val x ≫ h.val x, by
    intro g x
    rw [Functor.map_comp, ← Category.assoc, f.property, Category.assoc, h.property,
      Category.assoc]⟩
  id_comp f := Subtype.ext (funext fun x => Category.id_comp (f.val x))
  comp_id f := Subtype.ext (funext fun x => Category.comp_id (f.val x))
  assoc f h k := Subtype.ext (funext fun x => Category.assoc (f.val x) (h.val x) (k.val x))
  inv f := ⟨fun x => inv (f.val x), by
    intro g x
    rw [Functor.map_inv]
    apply (cancel_epi (f.val (g • x))).mp
    rw [← Category.assoc, ← f.property, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, IsIso.hom_inv_id_assoc]⟩
  inv_comp f := Subtype.ext (funext fun x => IsIso.inv_hom_id (f.val x))
  comp_inv f := Subtype.ext (funext fun x => IsIso.hom_inv_id (f.val x))

abbrev pull (f : Y → X) (hf : ∀ (g : G) y, f (g • y) = g • f y)
    (p : EquivMapObj (X := X) act u μ) : EquivMapObj (X := Y) act u μ :=
  ⟨⟨fun y => p.val.1 (f y), fun g y =>
    eqToHom (congrArg p.val.1 (hf g y)) ≫ p.val.2 g (f y)⟩, by
    constructor
    · intro y
      simpa using p.property.1 (f y)
    · intro g h y
      have nat (a b : X) (e : a = b) :
          p.val.2 g a ≫ (act g).map (eqToHom (congrArg p.val.1 e)) =
          eqToHom (congrArg (fun x => p.val.1 (g • x)) e) ≫ p.val.2 g b := by
        subst b
        simp
      dsimp
      rw [Functor.map_comp]
      rw [Category.assoc, Category.assoc, ← Category.assoc (p.val.2 g (f (h • y))) ((act g).map (eqToHom (congrArg p.val.1 (hf h y)))), nat _ _ (hf h y)]
      rw [← p.property.2 g h (f y)]
      simp⟩

def pullF (f : Y → X) (hf : ∀ (g : G) y, f (g • y) = g • f y) :
    letI := grp (X := X) act u μ
    letI := grp (X := Y) act u μ
    EquivMapObj (X := X) act u μ ⥤ EquivMapObj (X := Y) act u μ := by
  letI := grp (X := X) act u μ
  letI := grp (X := Y) act u μ
  exact {
  obj := pull act u μ f hf
  map {p q} η := ⟨fun y => η.val (f y), by
    intro g y
    have nat (a b : X) (e : a = b) :
        eqToHom (congrArg p.val.1 e) ≫ η.val b =
        η.val a ≫ eqToHom (congrArg q.val.1 e) := by
      subst b
      simp
    change (_ ≫ p.val.2 g (f y)) ≫ _ = η.val (f (g • y)) ≫ _ ≫ _
    rw [Category.assoc, η.property, ← Category.assoc, nat _ _ (hf g y), Category.assoc]⟩
  map_id _ := rfl
  map_comp _ _ := rfl }
end

open DirectSum Polynomial
section
variable {A R : Type} [CommRing A] [CommRing R] (D : ℤ → AddSubgroup A) [GradedRing D]

theorem extend (f : A →+* R) (hf : ∀ i : ℤ, i < 0 → ∀ a ∈ D i, f a = 0) :
    ∃ F : A →+* Polynomial R, ∀ i : ℤ, ∀ a ∈ D i, F a = monomial i.toNat (f a) := by
  let t : ∀ i : ℤ, D i →+ Polynomial R := fun i =>
    { toFun := fun a => monomial i.toNat (f a)
      map_zero' := by simp
      map_add' := by simp }
  have one : t 0 (⟨1, SetLike.one_mem_graded D⟩) = 1 := by
    change monomial 0 (f 1) = 1
    simp
  have mul : ∀ {i j : ℤ} (a : D i) (b : D j),
      t (i+j) (⟨a.val * b.val, SetLike.mul_mem_graded a.property b.property⟩) = t i a * t j b := by
    intro i j a b
    change monomial (i+j).toNat (f (a.val * b.val)) =
      monomial i.toNat (f a.val) * monomial j.toNat (f b.val)
    rw [map_mul, monomial_mul_monomial]
    by_cases hi : i < 0
    · simp [hf i hi _ a.property]
    by_cases hj : j < 0
    · simp [hf j hj _ b.property]
    rw [show (i+j).toNat = i.toNat + j.toNat by omega]
  refine ⟨(toSemiring t one mul).comp (decomposeRingEquiv D).toRingHom, ?_⟩
  intro i a ha
  change toSemiring t one mul (decompose D a) = _
  rw [decompose_of_mem D ha, toSemiring_of]
  rfl
end
theorem affine {A R : Type} [CommRing A] [CommRing R] (D : ℤ → AddSubgroup A) [GradedRing D] :
    Nonempty (GradedAttrHom (R := R) D ≃ ((A ⧸ negDegIdeal D) →+* R)) := by
  let E := evalRingHom (1 : R)
  have ev (n : ℕ) (r : R) : E (monomial n r) = r := by
    change eval 1 _ = _
    simp [eval_monomial]
  let L : GradedAttrHom (R := R) D → ((A ⧸ negDegIdeal D) →+* R) := fun p =>
    Ideal.Quotient.lift _ (E.comp p.val) (by
      have h : negDegIdeal D ≤ RingHom.ker (E.comp p.val) := by
        apply Ideal.span_le.mpr
        rintro a ⟨i, hi, ha⟩
        show E (p.val a) = 0
        rw [(p.property i a ha).1 hi, map_zero]
      exact fun _ ha => h ha)
  refine ⟨Equiv.ofBijective L ⟨?_, ?_⟩⟩
  · intro p q hp
    apply Subtype.ext
    apply RingHom.ext
    refine Decomposition.inductionOn D (by simp) ?_ ?_
    · intro i a
      by_cases hi : i < 0
      · rw [(p.property i _ a.property).1 hi, (q.property i _ a.property).1 hi]
      obtain ⟨r, hr⟩ := (p.property i _ a.property).2 i.toNat (by omega)
      obtain ⟨s, hs⟩ := (q.property i _ a.property).2 i.toNat (by omega)
      have e : E (p.val a) = E (q.val a) :=
        DFunLike.congr_fun hp (Ideal.Quotient.mk _ a.val)
      rw [hr, hs, ev, ev] at e
      rw [hr, hs, e]
    · intro a b ha hb
      rw [map_add, map_add, ha, hb]
  · intro q
    let f := q.comp (Ideal.Quotient.mk (negDegIdeal D))
    have hf : ∀ i : ℤ, i < 0 → ∀ a ∈ D i, f a = 0 := by
      intro i hi a ha
      change q (Ideal.Quotient.mk _ a) = 0
      unfold negDegIdeal at *
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (show
        a ∈ {x : A | ∃ n : ℤ, n < 0 ∧ x ∈ D n} from ⟨i, hi, ha⟩)), map_zero]
    obtain ⟨F, hF⟩ := extend D f hf
    have hg : ∀ i : ℤ, ∀ a ∈ D i, (i < 0 → F a = 0) ∧
        ∀ m : ℕ, i = (m : ℤ) → ∃ r : R, F a = monomial m r := by
      intro i a ha
      rw [hF i a ha]
      constructor
      · intro hi
        simp [hf i hi a ha]
      · rintro m rfl
        exact ⟨f a, by simp⟩
    refine ⟨⟨F, hg⟩, Ideal.Quotient.ringHom_ext ?_⟩
    change E.comp F = f
    apply RingHom.ext
    refine Decomposition.inductionOn D (by simp) ?_ ?_
    · intro i a
      rw [RingHom.comp_apply, hF i _ a.property, ev]
    · intro a b ha hb
      rw [map_add, map_add, ha, hb]

end OMA.Aux_mo_267562
open CategoryTheory OMA.S_mo_267562 OMA.Aux_mo_267562

theorem OMA.solution : type_of% @OMA.S_mo_267562.main := by
  refine ⟨?_, ?_, ?_, ?_, fun _ _ _ _ D _ => affine D⟩
  · intro G X Z _ _ _ act u μ
    exact ⟨grp act u μ, fun p q => ⟨Equiv.refl _⟩⟩
  · intro G X Z _ _ _
    let _ := discreteGroupoid Z
    refine ⟨fun p q => inferInstance, ⟨{
      toFun := fun p => ⟨fun x => (p.val.1 x).as,
        fun g x => Discrete.eq_of_hom (p.val.2 g x)⟩
      invFun := fun f => ⟨⟨fun x => Discrete.mk (f.val x),
        fun g x => Discrete.eqToHom (f.property g x)⟩,
        fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩
      left_inv := by
        rintro ⟨⟨f, θ⟩, h⟩
        apply Subtype.ext
        exact congrArg (Sigma.mk f) (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }⟩⟩
  · intro R Z _ _ act u μ
    refine ⟨grp act u μ, grp act u μ, ?_⟩
    let _ := grp (X := R) act u μ
    let _ := grp (X := PUnit) act u μ
    refine ⟨pullF act u μ (fun _ : PUnit => (0 : R)) (by simp),
      pullF act u μ (fun _ : R => PUnit.unit) (by intros; rfl),
      { obj := fun p => p.val.1 1
        map := fun η => η.val 1
        map_id := by intros; rfl
        map_comp := by intros; rfl }, ?_, fun _ => rfl, fun _ => rfl⟩
    have e (p : EquivMapObj (X := PUnit) act u μ) :
        (pullF act u μ (fun _ : R => PUnit.unit) (by intros; rfl) ⋙
          pullF act u μ (fun _ : PUnit => (0 : R)) (by simp)).obj p = p := by
      apply Subtype.ext
      refine Sigma.ext rfl ?_
      apply heq_of_eq
      funext g x
      cases x
      simp [pullF, pull]
    have tr {p q : EquivMapObj (X := PUnit) act u μ} (h : p = q) (x : PUnit) :
        (eqToHom h).val x = eqToHom (congrArg (fun z => z.val.1 x) h) := by
      subst q
      rfl
    refine CategoryTheory.Functor.ext e ?_
    intro p q η
    apply Subtype.ext
    funext x
    change η.val x = (eqToHom (e p)).val x ≫ η.val x ≫ (eqToHom (e q).symm).val x
    rw [tr, tr]
    cases x
    simp [pullF, pull]
    exact (Category.id_comp (η.val PUnit.unit)).symm
  · intro R H _ _
    dsimp
    refine ⟨⟨⟨fun _ => SingleObj.star H, fun _ _ => 𝟙 _⟩, by simp⟩,
      ⟨⟨fun _ => SingleObj.star H, fun _ _ => 𝟙 _⟩, by simp⟩, ?_, ?_⟩
    · exact ⟨{
        toFun := fun η => η.val PUnit.unit
        invFun := fun h => ⟨fun _ => h, by simp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }⟩
    · refine ⟨fun h => ⟨fun _ => h, by simp⟩, ?_⟩
      intro a b e
      exact congrFun (congrArg Subtype.val e) 0
