import OMAStatements.S_mo_492623
import Mathlib

-- Problem: mo-492623
-- Upstream: https://mathoverflow.net/questions/492623
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_492623
open OMA.S_mo_492623 Set Topology
open scoped unitInterval
noncomputable section
universe u
variable {B Y M N : Type u} [TopologicalSpace B] [TopologicalSpace Y]
  [TopologicalSpace M] [TopologicalSpace N] {i : B → Y} {p r : B ≃ₜ B} {q : Y → M}

lemma descend {t : Y → N} (h : Glues i p q) (k : Glues i p t) :
    ∃ f : M ≃ₜ N, ∀ y, f (q y) = t y := by
  obtain ⟨a, ha⟩ := h.1.surjective.hasRightInverse
  obtain ⟨b, hb⟩ := k.1.surjective.hasRightInverse
  have eq (x y) : q x = q y ↔ t x = t y :=
    (h.2.2.2 x y).trans (k.2.2.2 x y).symm
  have A (y) : t (a (q y)) = t y := (eq _ _).mp (ha _)
  have B' (y) : q (b (t y)) = q y := (eq _ _).mpr (hb _)
  refine ⟨{ toFun := t ∘ a
            invFun := q ∘ b
            left_inv := fun x => (B' (a x)).trans (ha x)
            right_inv := fun x => (A (b x)).trans (hb x)
            continuous_toFun := h.1.continuous_iff.mpr ?_
            continuous_invFun := k.1.continuous_iff.mpr ?_ }, A⟩
  · exact (show (t ∘ a) ∘ q = t from funext A).symm ▸ k.1.continuous
  · exact (show (q ∘ b) ∘ t = q from funext B').symm ▸ h.1.continuous

lemma transport (h : Glues i p q) {e : Y ≃ₜ Y} {a : B ≃ₜ B}
    (he : ∀ b, e (i b) = i (a b)) :
    Glues i (a * p * a⁻¹) (q ∘ e.symm) := by
  refine ⟨h.1.comp e.symm.isQuotientMap, ?_, ?_, ?_⟩
  · intro b
    simp only [Homeomorph.mul_apply, Homeomorph.inv_apply, Homeomorph.symm_apply_apply,
      h.2.1 _, Homeomorph.apply_symm_apply]
  · intro b hb
    apply h.2.2.1 (a.symm b)
    exact a.injective (hb.trans (a.apply_symm_apply b).symm)
  · intro x y
    rw [Function.comp_apply, Function.comp_apply, h.2.2.2, e.symm.injective.eq_iff]
    apply or_congr_right
    constructor
    · rintro ⟨b, hx, hy⟩
      refine ⟨a b, (e.symm_apply_eq.mp hx).trans (he b), ?_⟩
      simpa using (e.symm_apply_eq.mp hy).trans (he (p b))
    · rintro ⟨b, rfl, rfl⟩
      refine ⟨a.symm b, e.symm_apply_eq.mpr ?_, e.symm_apply_eq.mpr ?_⟩
      · rw [he, a.apply_symm_apply]
      · rw [he]; rfl

lemma orbit (hi : Function.Injective i) (h : Glues i p q) (r : B ≃ₜ B) :
    r ∈ Markings i q ↔ ∃ a : B ≃ₜ B, Extends i a ∧ r = a * p * a⁻¹ := by
  constructor
  · rintro ⟨e, a, he, hr⟩
    refine ⟨a, ⟨e, he⟩, ?_⟩
    ext b
    have H := (hr.2.2.2 (i b) (i (r b))).mpr (.inr ⟨b, rfl, rfl⟩)
    rcases ((transport h he).2.2.2 _ _).mp H with H' | ⟨c, hc, hd⟩
    · exact (hr.2.2.1 b (hi H').symm).elim
    · obtain rfl := hi hc
      exact hi hd
  · rintro ⟨a, ⟨e, he⟩, rfl⟩
    exact ⟨e, a, he, transport h he⟩

lemma cover (hi : Function.Injective i) (h : Glues i p q)
    {Γ : Type u} [Group Γ] (φ : (B ≃ₜ B) →* Γ) :
    (φ '' Markings i q).Finite ↔ FiniteCover i p φ := by
  let f := fun a => φ (a * p * a⁻¹)
  have E : φ '' Markings i q = f '' {a | Extends i a} := by
    ext x
    simp only [mem_image, orbit hi h, mem_ofPred_eq]
    unfold f
    aesop
  have C (c a) : f c = f a ↔ Commute ((φ c)⁻¹ * φ a) (φ p) := by
    simp only [f, map_mul, map_inv, Commute, SemiconjBy]
    constructor
    · intro H
      calc
        _ = (φ c)⁻¹ * (φ a * φ p * (φ a)⁻¹) * φ a := by group
        _ = _ := by rw [← H]; group
    · intro H
      calc
        _ = φ c * (φ p * ((φ c)⁻¹ * φ a)) * (φ a)⁻¹ := by group
        _ = _ := by rw [← H]; group
  rw [E]
  constructor
  · intro hf
    obtain ⟨s, hs, fin, eq⟩ := hf.exists_subset_finite_image_eq (Subset.refl _)
    refine ⟨s, fin, fun _ ha => hs ha, fun a ha => ?_⟩
    simp_rw [← C]
    change f a ∈ f '' s
    rw [eq]
    exact mem_image_of_mem f ha
  · rintro ⟨s, fin, _, hs⟩
    apply (fin.image f).subset
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, hc, H⟩ := hs a ha
    exact ⟨c, hc, (C c a).mpr H⟩

lemma degree {n m : ℕ} (H : C(I × Circle, Circle))
    (h₀ : ∀ z, H (0,z) = z ^ n) (h₁ : ∀ z, H (1,z) = z ^ m) : n = m := by
  let K : C(I × Circle, Circle) := ⟨fun x => H x / x.2 ^ n, by fun_prop⟩
  let f : C(Circle, ℝ) := ContinuousMap.const _ 0
  have hf : ∀ z, K (0,z) = Circle.exp (f z) := by simp [K, h₀, f]
  let L := Circle.isCoveringMap_exp.liftHomotopy K f hf
  have hL (z) : Circle.exp (L (1,z)) = z ^ m / z ^ n := by
    exact (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K f hf) (1,z)).trans
      (by simp [K, h₁])
  have E : (fun x : ℝ => L (1, Circle.exp x) + n • x) =
      fun x : ℝ => L (1,1) + m • x := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0
    · simp
    · funext x
      simp only [Function.comp_apply, Circle.exp_add, hL, Circle.exp_nsmul]
      simp
  have A := congrFun E (2 * Real.pi)
  simp only [Circle.exp_two_pi, add_right_inj, nsmul_eq_mul] at A
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) A

def shear {X : Type u} [TopologicalSpace X] (g : C(X, Circle)) (n : ℕ) :
    (X × Circle) ≃ₜ (X × Circle) where
  toFun x := (x.1, x.2 * g x.1 ^ n)
  invFun x := (x.1, x.2 / g x.1 ^ n)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end
end OMA.Aux_mo_492623

open OMA.S_mo_492623 OMA.Aux_mo_492623 Topology
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_492623.main := by
  constructor
  · intro B Y M _ _ _ i p q hi h
    refine ⟨?_, orbit hi h, fun _ _ φ => cover hi h φ⟩
    intro N _ r t ht
    constructor
    · rintro ⟨f, e, a, he, hf⟩
      have E : q ∘ e.symm = f.symm ∘ t := by
        funext y
        exact f.eq_symm_apply.mpr (by rw [Function.comp_apply, hf, e.apply_symm_apply])
      refine ⟨e, a, he, ?_⟩
      rw [E]
      refine ⟨f.symm.isQuotientMap.comp ht.1, ht.2.1, ht.2.2.1, fun x y => ?_⟩
      rw [Function.comp_apply, Function.comp_apply, f.symm.injective.eq_iff, ht.2.2.2]
    · rintro ⟨e, a, he, hr⟩
      obtain ⟨f, hf⟩ := descend hr ht
      exact ⟨f, e, a, he, fun y => by simpa using hf (e y)⟩
  · intro D F W Z M _ _ _ _ _ j l p q h hd
    obtain ⟨u, v, hu, hv⟩ := hd
    let a := fun n => (shear (u.comp j) n).sumCongr (Homeomorph.refl W)
    let e := fun n => (shear u n).sumCongr (Homeomorph.refl Z)
    let r := fun n => a n * p * (a n)⁻¹
    refine ⟨r, fun n => ?_, ?_⟩
    · have he : ∀ b, e n (pairedInclusion j l b) = pairedInclusion j l (a n b) := by
        rintro (b | b) <;> rfl
      exact ⟨e n, a n, he, transport h he⟩
    · intro n m hne
      rintro ⟨H, H₀, H₁⟩
      let g : C(Circle, (D × Circle) ⊕ W) :=
        ⟨fun z => p (.inl (v z, 1)), by fun_prop⟩
      let d : C((D × Circle) ⊕ W, Circle) :=
        ⟨Sum.elim Prod.snd (fun _ => 1), continuous_snd.sumElim continuous_const⟩
      have E (k : ℕ) (z : Circle) : d (r k (g z)) = z ^ k := by
        obtain ⟨w, hw⟩ := hv z
        have A : (a k)⁻¹ (g z) = g z := by
          change (a k)⁻¹ (p (.inl (v z, 1))) = p (.inl (v z, 1))
          rw [hw]
          rfl
        unfold r
        rw [Homeomorph.mul_apply, Homeomorph.mul_apply, A]
        change d (a k (p (p (.inl (v z, 1))))) = _
        rw [h.2.1 _]
        change 1 * u (j (v z)) ^ k = _
        rw [hu, one_mul]
      apply hne
      let K : C(I × Circle, Circle) := ⟨fun x => d (H (x.1, g x.2)), by fun_prop⟩
      exact degree K (fun z => by simpa only [K, ContinuousMap.coe_mk, H₀] using E n z)
        (fun z => by simpa only [K, ContinuousMap.coe_mk, H₁] using E m z)
