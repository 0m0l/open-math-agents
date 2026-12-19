import OMAStatements.S_mo_460941
import Mathlib

namespace OMA.W273

open OMA.S_mo_460941 CategoryTheory

section
variable {R : Type} [CommRing R]

theorem stable_proj {M M₀ : Type} [AddCommGroup M] [Module R M] [AddCommGroup M₀] [Module R M₀]
    [Module.Finite R M₀] (α : M →ₗ[R] M₀) (α' : M₀ →ₗ[R] M)
    (h1 : StableEq (α'.comp α) LinearMap.id) (h2 : StableEq (α.comp α') LinearMap.id) :
    ProjectivelyIso R M M₀ := by
  obtain ⟨P1, _, _, hP1f, hP1p, g1, k1, e1⟩ := h1
  obtain ⟨P2, _, _, hP2f, hP2p, g2, k2, e2⟩ := h2
  have E1 : ∀ m, k1 (g1 m) = α' (α m) - m := fun m => by
    have := LinearMap.congr_fun e1 m
    simpa using this.symm
  have E2 : ∀ x, k2 (g2 x) = α (α' x) - x := fun x => by
    have := LinearMap.congr_fun e2 x
    simpa using this.symm
  let σ : M →ₗ[R] M₀ × P1 := α.prod (-g1)
  let τ : M₀ × P1 →ₗ[R] M := α'.coprod k1
  have hτσ : ∀ m, τ (σ m) = m := fun m => by
    have : τ (σ m) = α' (α m) + k1 (-(g1 m)) := rfl
    rw [this, map_neg, E1]
    abel
  let π : M₀ × P1 →ₗ[R] M₀ × P1 := LinearMap.id - σ.comp τ
  have hπ : ∀ x, π x ∈ LinearMap.ker τ := fun x => by
    rw [LinearMap.mem_ker]
    simp only [π, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.comp_apply, map_sub,
      hτσ, sub_self]
  have hπK : ∀ x, x ∈ LinearMap.ker τ → π x = x := fun x hx => by
    rw [LinearMap.mem_ker] at hx
    simp only [π, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.comp_apply, hx, map_zero,
      sub_zero]
  let f1 : M × LinearMap.ker τ →ₗ[R] M₀ × P1 := σ.coprod (LinearMap.ker τ).subtype
  let f2 : M₀ × P1 →ₗ[R] M × LinearMap.ker τ := τ.prod (π.codRestrict (LinearMap.ker τ) hπ)
  have h12 : f1.comp f2 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have : (f1.comp f2) x = σ (τ x) + (x - σ (τ x)) := rfl
    rw [this]
    simp
  have h21 : f2.comp f1 = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨m, ⟨k, hk⟩⟩
    have hk' : τ k = 0 := hk
    apply Prod.ext
    · have : ((f2.comp f1) (m, ⟨k, hk⟩)).1 = τ (σ m + k) := rfl
      rw [this, map_add, hτσ, hk', add_zero]
      rfl
    · apply Subtype.ext
      have : (((f2.comp f1) (m, ⟨k, hk⟩)).2 : M₀ × P1) = (σ m + k) - σ (τ (σ m + k)) := rfl
      rw [this, map_add, hτσ, hk', add_zero]
      simp
  have hKf : Module.Finite R (LinearMap.ker τ) :=
    Module.Finite.of_surjective (π.codRestrict (LinearMap.ker τ) hπ) (by
      rintro ⟨k, hk⟩
      exact ⟨k, Subtype.ext (hπK k hk)⟩)
  let A : M₀ × P1 →ₗ[R] P2 × P1 × P1 :=
    (g2.comp (LinearMap.fst R M₀ P1)).prod ((LinearMap.snd R M₀ P1).prod
      ((g1.comp α').comp (LinearMap.fst R M₀ P1)))
  let B : P2 × P1 × P1 →ₗ[R] M₀ × P1 :=
    ((-k2).comp (LinearMap.fst R P2 (P1 × P1)) -
      (α.comp k1).comp ((LinearMap.fst R P1 P1).comp (LinearMap.snd R P2 (P1 × P1)))).prod
    ((LinearMap.fst R P1 P1).comp (LinearMap.snd R P2 (P1 × P1)) +
      (LinearMap.snd R P1 P1).comp (LinearMap.snd R P2 (P1 × P1)) +
      (g1.comp k1).comp ((LinearMap.fst R P1 P1).comp (LinearMap.snd R P2 (P1 × P1))))
  have hBA : ∀ x, B (A x) = π x := by
    rintro ⟨m0, p⟩
    apply Prod.ext
    · have : (B (A (m0, p))).1 = -(k2 (g2 m0)) - α (k1 p) := rfl
      have h3 : (π (m0, p)).1 = m0 - α (α' m0 + k1 p) := rfl
      rw [this, h3, E2, map_add]
      abel
    · have : (B (A (m0, p))).2 = p + g1 (α' m0) + g1 (k1 p) := rfl
      have h3 : (π (m0, p)).2 = p - (-(g1 (α' m0 + k1 p))) := rfl
      rw [this, h3, map_add]
      abel
  have hKp : Module.Projective R (LinearMap.ker τ) :=
    Module.Projective.of_split (M := P2 × P1 × P1) (A.comp (LinearMap.ker τ).subtype)
      ((π.comp B).codRestrict (LinearMap.ker τ) (fun x => hπ _)) (by
        apply LinearMap.ext
        rintro ⟨k, hk⟩
        apply Subtype.ext
        simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply,
          hBA, LinearMap.id_coe, id_eq]
        rw [hπK k hk, hπK k hk])
  exact ⟨LinearMap.ker τ, P1, inferInstance, inferInstance, inferInstance, inferInstance,
    hKf, hKp, hP1f, hP1p, ⟨LinearEquiv.ofLinearMap f1 f2 h12 h21⟩⟩

theorem pushout_ses {M₀ N₀ I₀ C : Type} [AddCommGroup M₀] [Module R M₀] [AddCommGroup N₀]
    [Module R N₀] [AddCommGroup I₀] [Module R I₀] [AddCommGroup C] [Module R C]
    (f : M₀ →ₗ[R] N₀) (i₀ : M₀ →ₗ[R] I₀) (g : N₀ →ₗ[R] C) (q : I₀ →ₗ[R] C)
    (hi : Function.Injective i₀)
    (h : IsPushout (ModuleCat.ofHom f) (ModuleCat.ofHom i₀) (ModuleCat.ofHom g)
      (ModuleCat.ofHom q)) :
    IsShortExact (f.prod (-i₀)) (g.coprod q) := by
  have hw : ∀ m, g (f m) = q (i₀ m) := fun m => by
    have h1 := congrArg (fun k => k.hom m) h.w
    simpa using h1
  have hφ : ∀ m, (f.prod (-i₀)) m = (f m, -(i₀ m)) := fun m => rfl
  have hψ : ∀ n i, (g.coprod q) (n, i) = g n + q i := fun n i => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rw [hφ, hφ] at hab
    have h1 := congrArg Prod.snd hab
    exact hi (neg_injective h1)
  · have key : ModuleCat.ofHom (LinearMap.range (g.coprod q)).mkQ =
        ModuleCat.ofHom (0 : C →ₗ[R] C ⧸ LinearMap.range (g.coprod q)) := by
      apply h.hom_ext
      · ext x
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
          Submodule.mkQ_apply, LinearMap.zero_apply]
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨(x, 0), by rw [hψ]; simp⟩
      · ext x
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
          Submodule.mkQ_apply, LinearMap.zero_apply]
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨(0, x), by rw [hψ]; simp⟩
    intro c
    have h1 := congrArg (fun k => k.hom c) key
    simp only [ModuleCat.hom_ofHom, Submodule.mkQ_apply, LinearMap.zero_apply] at h1
    exact (Submodule.Quotient.mk_eq_zero _).1 h1
  · rintro ⟨n, i⟩
    constructor
    · intro hy
      rw [hψ] at hy
      have hcomm : ModuleCat.ofHom f ≫ ModuleCat.ofHom
            ((LinearMap.range (f.prod (-i₀))).mkQ.comp (LinearMap.inl R N₀ I₀)) =
          ModuleCat.ofHom i₀ ≫ ModuleCat.ofHom
            ((LinearMap.range (f.prod (-i₀))).mkQ.comp (LinearMap.inr R N₀ I₀)) := by
        ext m
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
          Submodule.mkQ_apply, LinearMap.inl_apply, LinearMap.inr_apply]
        rw [Submodule.Quotient.eq]
        refine ⟨m, ?_⟩
        rw [hφ]
        simp
      have d1 := congrArg (fun k => k.hom n) (h.inl_desc _ _ hcomm)
      have d2 := congrArg (fun k => k.hom i) (h.inr_desc _ _ hcomm)
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        Submodule.mkQ_apply, LinearMap.inl_apply, LinearMap.inr_apply] at d1 d2
      have d3 : (h.desc _ _ hcomm).hom (g n + q i) = 0 := by rw [hy, map_zero]
      rw [map_add, d1, d2, ← Submodule.Quotient.mk_add] at d3
      have d4 := (Submodule.Quotient.mk_eq_zero _).1 d3
      simpa using d4
    · rintro ⟨m, hm⟩
      rw [hφ] at hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      rw [hψ, hw, map_neg]
      abel

theorem ext_retract {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (i : B →ₗ[R] A) (r : A →ₗ[R] B) (hri : r.comp i = LinearMap.id) (n : ℕ)
    (hA : Subsingleton (Abelian.Ext (ModuleCat.of R A) (ModuleCat.of R R) n)) :
    Subsingleton (Abelian.Ext (ModuleCat.of R B) (ModuleCat.of R R) n) := by
  have key : ∀ x : Abelian.Ext (ModuleCat.of R B) (ModuleCat.of R R) n, x = 0 := by
    intro x
    have h1 : (Abelian.Ext.mk₀ (ModuleCat.ofHom r)).comp x (zero_add n) = 0 :=
      Subsingleton.elim _ _
    have h2 := Abelian.Ext.mk₀_comp_mk₀_assoc (ModuleCat.ofHom i) (ModuleCat.ofHom r) x
    rw [h1, Abelian.Ext.comp_zero] at h2
    have h3 : ModuleCat.ofHom i ≫ ModuleCat.ofHom r = 𝟙 (ModuleCat.of R B) := by
      rw [← ModuleCat.ofHom_comp, hri]
      rfl
    rw [h3, Abelian.Ext.mk₀_id_comp] at h2
    exact h2.symm
  exact ⟨fun x y => by rw [key x, key y]⟩

theorem ext_prod {A P : Type} [AddCommGroup A] [Module R A] [AddCommGroup P] [Module R P]
    (n : ℕ) (hA : Subsingleton (Abelian.Ext (ModuleCat.of R A) (ModuleCat.of R R) n))
    (hP : Subsingleton (Abelian.Ext (ModuleCat.of R P) (ModuleCat.of R R) n)) :
    Subsingleton (Abelian.Ext (ModuleCat.of R (A × P)) (ModuleCat.of R R) n) := by
  have key : ∀ x : Abelian.Ext (ModuleCat.of R (A × P)) (ModuleCat.of R R) n, x = 0 := by
    intro x
    have hid : ModuleCat.ofHom (LinearMap.fst R A P) ≫ ModuleCat.ofHom (LinearMap.inl R A P) +
        ModuleCat.ofHom (LinearMap.snd R A P) ≫ ModuleCat.ofHom (LinearMap.inr R A P) =
        𝟙 (ModuleCat.of R (A × P)) := by
      ext x <;> simp
    have h0 := Abelian.Ext.mk₀_id_comp x
    rw [← hid, Abelian.Ext.mk₀_add, Abelian.Ext.add_comp, ← Abelian.Ext.mk₀_comp_mk₀_assoc,
      ← Abelian.Ext.mk₀_comp_mk₀_assoc] at h0
    have a1 : (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.inl R A P))).comp x (zero_add n) = 0 :=
      Subsingleton.elim _ _
    have a2 : (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.inr R A P))).comp x (zero_add n) = 0 :=
      Subsingleton.elim _ _
    rw [a1, a2, Abelian.Ext.comp_zero, Abelian.Ext.comp_zero, add_zero] at h0
    exact h0.symm
  exact ⟨fun x y => by rw [key x, key y]⟩

theorem ext_proj {P : Type} [AddCommGroup P] [Module R P] [Module.Projective R P] (n : ℕ)
    (hn : 0 < n) : Subsingleton (Abelian.Ext (ModuleCat.of R P) (ModuleCat.of R R) n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : CategoryTheory.Projective (ModuleCat.of R P) :=
    (ModuleCat.of R P).projective_of_categoryTheory_projective
  exact ⟨fun x y => by
    rw [Abelian.Ext.eq_zero_of_projective x, Abelian.Ext.eq_zero_of_projective y]⟩

theorem mcm_prod {A P : Type} [AddCommGroup A] [Module R A] [AddCommGroup P] [Module R P]
    (hA : IsMCM R A) (hPf : Module.Finite R P) (hPp : Module.Projective R P) :
    IsMCM R (A × P) := by
  obtain ⟨hAf, hAe⟩ := hA
  exact ⟨inferInstance, fun n hn => ext_prod n (hAe n hn) (ext_proj n hn)⟩

theorem mcm_transfer {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (hA : IsMCM R A) (h : ProjectivelyIso R A B) : IsMCM R B := by
  obtain ⟨P, Q, _, _, _, _, hPf, hPp, hQf, hQp, ⟨e⟩⟩ := h
  have h1 := mcm_prod hA hPf hPp
  obtain ⟨h1f, h1e⟩ := h1
  have hBQf : Module.Finite R (B × Q) := Module.Finite.equiv e
  refine ⟨Module.Finite.of_surjective (LinearMap.fst R B Q) LinearMap.fst_surjective, ?_⟩
  intro n hn
  have h2 : Subsingleton (Abelian.Ext (ModuleCat.of R (B × Q)) (ModuleCat.of R R) n) :=
    ext_retract (e.symm : B × Q →ₗ[R] A × P) (e : A × P →ₗ[R] B × Q) (by ext x <;> simp) n
      (h1e n hn)
  exact ext_retract (LinearMap.inl R B Q) (LinearMap.fst R B Q) (by ext x; simp) n h2

end

end OMA.W273

open OMA.S_mo_460941 in
theorem OMA.solution : type_of% @OMA.S_mo_460941.main := by
  intro R _ _ _ _ M N L SM _ _ _ _ _ _ _ _ u v w htri
  obtain ⟨hM, hN, hL, hSM, I_M, _, _, i_M, p_M, hIf, hIp, hses, M₀, N₀, I₀, SM₀, C,
    _, _, _, _, _, _, _, _, _, _, i₀, p₀, f, g, q, h, hM₀, hN₀, hSM₀, hI₀f, hI₀p, hses₀, hpo,
    hhg, hhq, α, α', β, β', γ, γ', δ, δ', k, sα, sα', sβ, sβ', sγ, sγ', -⟩ := htri
  have hSES := OMA.W273.pushout_ses f i₀ g q hses₀.1 hpo
  have hM₀f : Module.Finite R M₀ := hM₀.1
  have hN₀f : Module.Finite R N₀ := hN₀.1
  have hNI : IsMCM R (N₀ × I₀) := OMA.W273.mcm_prod hN₀ hI₀f hI₀p
  have hNIf : Module.Finite R (N₀ × I₀) := hNI.1
  have hCf : Module.Finite R C := Module.Finite.of_surjective (g.coprod q) hSES.2.1
  have pM : ProjectivelyIso R M M₀ := OMA.W273.stable_proj α α' sα sα'
  have pN0 : ProjectivelyIso R N N₀ := OMA.W273.stable_proj β β' sβ sβ'
  have pL : ProjectivelyIso R L C := OMA.W273.stable_proj γ γ' sγ sγ'
  have pN : ProjectivelyIso R N (N₀ × I₀) := by
    obtain ⟨P, Q, _, _, _, _, hPf, hPp, hQf, hQp, ⟨e⟩⟩ := pN0
    refine ⟨P × I₀, Q, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hQf, hQp, ⟨?_⟩⟩
    exact (LinearEquiv.prodAssoc R N P I₀).symm ≪≫ₗ (e.prodCongr (LinearEquiv.refl R I₀)) ≪≫ₗ
      (LinearEquiv.prodAssoc R N₀ Q I₀) ≪≫ₗ
      ((LinearEquiv.refl R N₀).prodCongr (LinearEquiv.prodComm R Q I₀)) ≪≫ₗ
      (LinearEquiv.prodAssoc R N₀ I₀ Q).symm
  exact ⟨M₀, N₀ × I₀, C, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, f.prod (-i₀), g.coprod q, hM₀, hNI,
    OMA.W273.mcm_transfer hL pL, hSES, pM, pN, pL⟩
