import OMAStatements.S_mo_484529

namespace MO484529

open OMA.S_mo_484529
open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

universe u v w

section Basics

variable {K : Type w} [Field K]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]

private abbrev Mod (K : Type w) [Field K] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear K C] := C ⥤ ModuleCat.{v} K

/-! ### Part 1: Yoneda, finite-dimensional End, Fitting's lemma, finite local splitting -/

private lemma rep_hom_ext {X : C} {F : Mod K C} {η₁ η₂ : representableLeft K C X ⟶ F}
    (h : η₁.app X (𝟙 X) = η₂.app X (𝟙 X)) : η₁ = η₂ := by
  ext Y f
  let f' : X ⟶ Y := f
  have h1 := congrArg (fun k => k (𝟙 X)) (η₁.naturality f')
  have h2 := congrArg (fun k => k (𝟙 X)) (η₂.naturality f')
  have hid : ((representableLeft K C X).map f') (𝟙 X) = f' := Category.id_comp f'
  change (η₁.app Y) f' = (η₂.app Y) f'
  rw [← hid]
  calc (η₁.app Y) (((representableLeft K C X).map f') (𝟙 X))
      = (F.map f') ((η₁.app X) (𝟙 X)) := h1
    _ = (F.map f') ((η₂.app X) (𝟙 X)) := by rw [h]
    _ = (η₂.app Y) (((representableLeft K C X).map f') (𝟙 X)) := h2.symm

private noncomputable def yonedaEndEquiv (X : C) :
    End (representableLeft K C X) ≃ₗ[K] (X ⟶ X) where
  toFun η := η.app X (𝟙 X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    { app := fun Y => ModuleCat.ofHom
        { toFun := fun (f : X ⟶ Y) => v ≫ f
          map_add' := fun f g => Preadditive.comp_add _ _ _ _ _ _
          map_smul' := fun c f => Linear.comp_smul _ _ _ _ _ _ }
      naturality := fun Y Z g => by
        ext f
        let f' : X ⟶ Y := f
        change v ≫ (f' ≫ g) = (v ≫ f') ≫ g
        rw [Category.assoc] }
  left_inv η := by
    apply rep_hom_ext
    let v : X ⟶ X := η.app X (𝟙 X)
    change v ≫ 𝟙 X = v
    rw [Category.comp_id]
  right_inv v := by
    change v ≫ 𝟙 X = v
    rw [Category.comp_id]

private lemma finite_end_representable (hloc : LocallyFiniteDimensional K C) (X : C) :
    Module.Finite K (End (representableLeft K C X)) := by
  have : Module.Finite K (X ⟶ X) := hloc X X
  exact Module.Finite.equiv (yonedaEndEquiv X).symm

private lemma one_sub_mul_geom_sum {A : Type*} [Ring A] (a : A) (n : ℕ) :
    (1 - a) * ∑ k ∈ Finset.range n, a ^ k = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private lemma geom_sum_mul_one_sub {A : Type*} [Ring A] (a : A) (n : ℕ) :
    (∑ k ∈ Finset.range n, a ^ k) * (1 - a) = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

private lemma isLocalRing_of_finite_no_idempotent {A : Type*} [Ring A] [Algebra K A]
    [Module.Finite K A] [Nontrivial A]
    (hidem : ∀ e : A, e * e = e → e = 0 ∨ e = 1) :
    IsLocalRing A := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  let V : ℕ → Submodule K A := fun n => LinearMap.range (LinearMap.mulLeft K (a ^ n))
  have hanti : ∀ n : ℕ, V (n + 1) ≤ V n := by
    rintro n _ ⟨x, rfl⟩
    refine ⟨a * x, ?_⟩
    change a ^ n * (a * x) = a ^ (n + 1) * x
    rw [← mul_assoc, pow_succ]
  have hfin_stab : ∃ n : ℕ, 1 ≤ n ∧ V (2 * n) = V n := by
    have hmin_exists : ∃ m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k →
        Module.finrank K (V m) ≤ Module.finrank K (V k) := by
      classical
      let S : Set ℕ := Set.range fun k : ℕ => Module.finrank K (V (k + 1))
      have hne : S.Nonempty := ⟨Module.finrank K (V 1), 0, rfl⟩
      obtain ⟨k, hk⟩ := Nat.sInf_mem hne
      dsimp only at hk
      refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le _), fun j hj => ?_⟩
      rw [hk]
      exact Nat.sInf_le ⟨j - 1, by dsimp only; rw [Nat.sub_add_cancel hj]⟩
    obtain ⟨n, hn1, hmin⟩ := hmin_exists
    have hle_sub : V (2 * n) ≤ V n := by
      have hstep : ∀ d : ℕ, V (n + d) ≤ V n := by
        intro d
        induction d with
        | zero => exact le_rfl
        | succ d ih => exact (hanti (n + d)).trans ih
      simpa [two_mul] using hstep n
    have hfr : Module.finrank K (V (2 * n)) = Module.finrank K (V n) :=
      le_antisymm (Submodule.finrank_mono hle_sub) (hmin (2 * n) (by omega))
    exact ⟨n, hn1, Submodule.eq_of_le_of_finrank_eq hle_sub hfr⟩
  obtain ⟨n, hn1, hstab⟩ := hfin_stab
  set b : A := a ^ n
  let φ : V n →ₗ[K] V n :=
    { toFun := fun x => ⟨b * x.val, ⟨x.val, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (mul_add b x.val y.val)
      map_smul' := fun c x => Subtype.ext (Algebra.mul_smul_comm c b x.val) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    have hy2 : y ∈ V (2 * n) := hstab.symm ▸ hy
    rcases hy2 with ⟨x, rfl⟩
    refine ⟨⟨b * x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
    change b * (b * x) = a ^ (2 * n) * x
    rw [← mul_assoc, ← pow_add, two_mul]
  have hφ_inj : Function.Injective φ :=
    LinearMap.injective_iff_surjective.mpr hφ_surj
  obtain ⟨e, he⟩ := hφ_surj ⟨b, ⟨1, by simp [b]⟩⟩
  have hbe : b * e.val = b := congrArg Subtype.val he
  have hee_mem : e.val * e.val - e.val ∈ V n := by
    rcases e.prop with ⟨z, hz⟩
    change b * z = e.val at hz
    refine ⟨z * e.val - z, ?_⟩
    change b * (z * e.val - z) = e.val * e.val - e.val
    rw [mul_sub, ← mul_assoc, hz]
  have hidem_e : e.val * e.val = e.val := by
    have h0 : φ ⟨e.val * e.val - e.val, hee_mem⟩ = φ 0 := by
      apply Subtype.ext
      change b * (e.val * e.val - e.val) = b * 0
      rw [mul_sub, ← mul_assoc, hbe, hbe, sub_self, mul_zero]
    have := congrArg Subtype.val (hφ_inj h0)
    exact sub_eq_zero.mp this
  rcases hidem e.val hidem_e with he0 | he1
  · right
    have hbn : a ^ n = 0 := by simpa [b, he0] using hbe.symm
    let inv1 : A := ∑ k ∈ Finset.range n, a ^ k
    have hleft : (1 - a) * inv1 = 1 := by
      dsimp only [inv1]; rw [one_sub_mul_geom_sum, hbn, sub_zero]
    have hright : inv1 * (1 - a) = 1 := by
      dsimp only [inv1]; rw [geom_sum_mul_one_sub, hbn, sub_zero]
    exact ⟨⟨1 - a, inv1, hleft, hright⟩, rfl⟩
  · left
    have h1mem : (1 : A) ∈ V n := he1 ▸ e.prop
    rcases h1mem with ⟨c, hc⟩
    change b * c = 1 at hc
    have hsurj_a : Function.Surjective (LinearMap.mulLeft K a) := by
      intro y
      refine ⟨a ^ (n - 1) * (c * y), ?_⟩
      change a * (a ^ (n - 1) * (c * y)) = y
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn1]
      change b * c * y = y
      rw [hc, one_mul]
    have hinj_a : Function.Injective (LinearMap.mulLeft K a) :=
      LinearMap.injective_iff_surjective.mpr hsurj_a
    obtain ⟨d, hd⟩ := hsurj_a 1
    change a * d = 1 at hd
    have hda : d * a = 1 := by
      apply hinj_a
      change a * (d * a) = a * 1
      rw [← mul_assoc, hd, one_mul, mul_one]
    exact ⟨⟨a, d, hd, hda⟩, rfl⟩

private lemma split_idempotent {X : Mod K C} (e : X ⟶ X) (he : e ≫ e = e) :
    ∃ (eiso : X ≅ kernel (𝟙 X - e) ⊞ kernel e),
      biprod.inl ≫ eiso.inv = kernel.ι (𝟙 X - e) ∧
      biprod.inr ≫ eiso.inv = kernel.ι e ∧
      eiso.hom ≫ biprod.fst ≫ kernel.ι (𝟙 X - e) = e ∧
      eiso.hom ≫ biprod.snd ≫ kernel.ι e = 𝟙 X - e := by
  have h1 : e ≫ (𝟙 X - e) = 0 := by simp [he]
  have h2 : (𝟙 X - e) ≫ e = 0 := by simp [he]
  let q₁ : X ⟶ kernel (𝟙 X - e) := kernel.lift (𝟙 X - e) e h1
  let q₂ : X ⟶ kernel e := kernel.lift e (𝟙 X - e) h2
  let i₁ : kernel (𝟙 X - e) ⟶ X := kernel.ι (𝟙 X - e)
  let i₂ : kernel e ⟶ X := kernel.ι e
  have hq1i1 : q₁ ≫ i₁ = e := kernel.lift_ι _ _ _
  have hq2i2 : q₂ ≫ i₂ = 𝟙 X - e := kernel.lift_ι _ _ _
  have hi1e : i₁ ≫ e = i₁ := by
    have hcond : i₁ ≫ (𝟙 X - e) = 0 := kernel.condition _
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hcond
    exact hcond.symm
  have hi2e : i₂ ≫ e = 0 := kernel.condition _
  have hi1q1 : i₁ ≫ q₁ = 𝟙 _ := by
    rw [← cancel_mono i₁, Category.assoc, hq1i1, Category.id_comp, hi1e]
  have hi2q2 : i₂ ≫ q₂ = 𝟙 _ := by
    rw [← cancel_mono i₂, Category.assoc, hq2i2, Category.id_comp, Preadditive.comp_sub,
      Category.comp_id, hi2e, sub_zero]
  have hi1q2 : i₁ ≫ q₂ = 0 := by
    rw [← cancel_mono i₂, Category.assoc, hq2i2, zero_comp]
    exact kernel.condition _
  have hi2q1 : i₂ ≫ q₁ = 0 := by
    rw [← cancel_mono i₁, Category.assoc, hq1i1, zero_comp, hi2e]
  let hom : X ⟶ kernel (𝟙 X - e) ⊞ kernel e := biprod.lift q₁ q₂
  let inv : kernel (𝟙 X - e) ⊞ kernel e ⟶ X := biprod.desc i₁ i₂
  have hhi : hom ≫ inv = 𝟙 X := by
    dsimp only [hom, inv]
    rw [biprod.lift_desc, hq1i1, hq2i2, add_sub_cancel]
  have hih : inv ≫ hom = 𝟙 (kernel (𝟙 X - e) ⊞ kernel e) := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [hom, inv, hi1q1]
      · simp [hom, inv, hi1q2]
    · apply biprod.hom_ext
      · simp [hom, inv, hi2q1]
      · simp [hom, inv, hi2q2]
  refine ⟨⟨hom, inv, hhi, hih⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [inv]; exact biprod.inl_desc _ _
  · dsimp only [inv]; exact biprod.inr_desc _ _
  · dsimp only [hom]; rw [biprod.lift_fst_assoc, hq1i1]
  · dsimp only [hom]; rw [biprod.lift_snd_assoc, hq2i2]

private lemma indecomposable_of_isLocalRing_end {X : Mod K C} [IsLocalRing (End X)] :
    Indecomposable X := by
  refine ⟨?_, ?_⟩
  · intro h0
    have h10 : (1 : End X) = 0 := (IsZero.iff_id_eq_zero X).mp h0
    exact zero_ne_one h10.symm
  · intro Y Z a
    let e : End X := a.hom ≫ biprod.fst ≫ biprod.inl ≫ a.inv
    have he : e * e = e := by
      change e ≫ e = e
      simp [e]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show e + (1 - e) = 1 by abel) with ⟨u, hu⟩ | ⟨u, hu⟩
    · right
      have he1 : e = 1 := by
        rw [← hu] at he ⊢
        have hmul : u.val * (u.val - 1) = 0 := by rw [mul_sub, mul_one, he, sub_self]
        have := congrArg (fun z => u.inv * z) hmul
        rw [← mul_assoc, u.inv_val, one_mul, mul_zero] at this
        exact sub_eq_zero.mp this
      have hZ0 : (𝟙 Z) = 0 := by
        calc 𝟙 Z = biprod.inr ≫ a.inv ≫ 𝟙 X ≫ a.hom ≫ biprod.snd := by simp
          _ = biprod.inr ≫ a.inv ≫ (e : X ⟶ X) ≫ a.hom ≫ biprod.snd := by
              rw [← End.one_def, ← he1]
          _ = 0 := by simp [e]
      exact (IsZero.iff_id_eq_zero Z).mpr hZ0
    · left
      have h1e : 1 - e = 1 := by
        have hid : (1 - e) * (1 - e) = 1 - e := by
          calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
            _ = 1 - e := by rw [he]; abel
        rw [← hu] at hid ⊢
        have hmul : u.val * (u.val - 1) = 0 := by rw [mul_sub, mul_one, hid, sub_self]
        have := congrArg (fun z => u.inv * z) hmul
        rw [← mul_assoc, u.inv_val, one_mul, mul_zero] at this
        exact sub_eq_zero.mp this
      have he0 : e = 0 := sub_eq_self.mp h1e
      have hY0 : (𝟙 Y) = 0 := by
        calc 𝟙 Y = biprod.inl ≫ a.inv ≫ (e : X ⟶ X) ≫ a.hom ≫ biprod.fst := by simp [e]
          _ = 0 := by rw [he0]; simp
      exact (IsZero.iff_id_eq_zero Y).mpr hY0

private lemma isLocalRing_end_of_indecomposable {X : Mod K C} [Module.Finite K (End X)]
    (hind : Indecomposable X) : IsLocalRing (End X) := by
  have : Nontrivial (End X) :=
    ⟨⟨1, 0, fun h => hind.1 ((IsZero.iff_id_eq_zero X).mpr h)⟩⟩
  refine isLocalRing_of_finite_no_idempotent (K := K) fun e he => ?_
  let e' : X ⟶ X := e
  have he' : e' ≫ e' = e' := he
  obtain ⟨eiso, _, _, h1, h2⟩ := split_idempotent e' he'
  rcases hind.2 (kernel (𝟙 X - e')) (kernel e') eiso with hY | hZ
  · left
    have h0 : kernel.ι (𝟙 X - e') = 0 := hY.eq_of_src _ _
    change e' = 0
    rw [← h1, h0, comp_zero, comp_zero]
  · right
    have h0 : kernel.ι e' = 0 := hZ.eq_of_src _ _
    have hsub : 𝟙 X - e' = 0 := by rw [← h2, h0, comp_zero, comp_zero]
    exact (sub_eq_zero.mp hsub).symm

private lemma finite_end_of_retract {Y X : Mod K C} [Module.Finite K (End X)]
    (i : Y ⟶ X) (p : X ⟶ Y) (hip : i ≫ p = 𝟙 Y) :
    Module.Finite K (End Y) := by
  let emb : End Y →ₗ[K] End X :=
    { toFun := fun f => p ≫ (f : Y ⟶ Y) ≫ i
      map_add' := fun f g => by
        let f' : Y ⟶ Y := f
        let g' : Y ⟶ Y := g
        change p ≫ (f' + g') ≫ i = p ≫ f' ≫ i + p ≫ g' ≫ i
        rw [Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c f => by
        let f' : Y ⟶ Y := f
        change p ≫ (c • f') ≫ i = c • (p ≫ f' ≫ i)
        rw [Linear.smul_comp, Linear.comp_smul] }
  have hinj : Function.Injective emb := by
    intro f g hfg
    let f' : Y ⟶ Y := f
    let g' : Y ⟶ Y := g
    have h : i ≫ (p ≫ f' ≫ i) ≫ p = i ≫ (p ≫ g' ≫ i) ≫ p :=
      congrArg (fun h => i ≫ h ≫ p) hfg
    have h1 : i ≫ (p ≫ f' ≫ i) ≫ p = f' := by
      rw [← Category.assoc, ← Category.assoc, hip, Category.id_comp, Category.assoc, hip, Category.comp_id]
    have h2 : i ≫ (p ≫ g' ≫ i) ≫ p = g' := by
      rw [← Category.assoc, ← Category.assoc, hip, Category.id_comp, Category.assoc, hip, Category.comp_id]
    exact h1.symm.trans (h.trans h2)
  exact Module.Finite.of_injective emb hinj

private lemma finrank_end_lt_of_biprod {X Y Z : Mod K C} [Module.Finite K (End X)]
    (a : X ≅ Y ⊞ Z) (hY : ¬ IsZero Y) (hZ : ¬ IsZero Z) :
    Module.finrank K (End Y) < Module.finrank K (End X) ∧
    Module.finrank K (End Z) < Module.finrank K (End X) := by
  have : Module.Finite K (End Y) :=
    finite_end_of_retract (biprod.inl ≫ a.inv) (a.hom ≫ biprod.fst) (by simp)
  have : Module.Finite K (End Z) :=
    finite_end_of_retract (biprod.inr ≫ a.inv) (a.hom ≫ biprod.snd) (by simp)
  let embY : End Y →ₗ[K] End X :=
    { toFun := fun f => a.hom ≫ biprod.fst ≫ (f : Y ⟶ Y) ≫ biprod.inl ≫ a.inv
      map_add' := fun f g => by
        let f' : Y ⟶ Y := f; let g' : Y ⟶ Y := g
        change a.hom ≫ biprod.fst ≫ (f' + g') ≫ biprod.inl ≫ a.inv =
          a.hom ≫ biprod.fst ≫ f' ≫ biprod.inl ≫ a.inv +
          a.hom ≫ biprod.fst ≫ g' ≫ biprod.inl ≫ a.inv
        rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
      map_smul' := fun c f => by
        let f' : Y ⟶ Y := f
        change a.hom ≫ biprod.fst ≫ (c • f') ≫ biprod.inl ≫ a.inv =
          c • (a.hom ≫ biprod.fst ≫ f' ≫ biprod.inl ≫ a.inv)
        rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul] }
  let embZ : End Z →ₗ[K] End X :=
    { toFun := fun g => a.hom ≫ biprod.snd ≫ (g : Z ⟶ Z) ≫ biprod.inr ≫ a.inv
      map_add' := fun f g => by
        let f' : Z ⟶ Z := f; let g' : Z ⟶ Z := g
        change a.hom ≫ biprod.snd ≫ (f' + g') ≫ biprod.inr ≫ a.inv =
          a.hom ≫ biprod.snd ≫ f' ≫ biprod.inr ≫ a.inv +
          a.hom ≫ biprod.snd ≫ g' ≫ biprod.inr ≫ a.inv
        rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
      map_smul' := fun c f => by
        let f' : Z ⟶ Z := f
        change a.hom ≫ biprod.snd ≫ (c • f') ≫ biprod.inr ≫ a.inv =
          c • (a.hom ≫ biprod.snd ≫ f' ≫ biprod.inr ≫ a.inv)
        rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul] }
  have hinjY : Function.Injective embY := fun f g h => by
    let f' : Y ⟶ Y := f; let g' : Y ⟶ Y := g
    have h0 := congrArg (fun k => biprod.inl ≫ a.inv ≫ k ≫ a.hom ≫ biprod.fst) h
    have hL : biprod.inl ≫ a.inv ≫ (embY f) ≫ a.hom ≫ biprod.fst = f' := by
      dsimp only [embY]; simp [f']
    have hR : biprod.inl ≫ a.inv ≫ (embY g) ≫ a.hom ≫ biprod.fst = g' := by
      dsimp only [embY]; simp [g']
    exact hL.symm.trans (h0.trans hR)
  have hinjZ : Function.Injective embZ := fun f g h => by
    let f' : Z ⟶ Z := f; let g' : Z ⟶ Z := g
    have h0 := congrArg (fun k => biprod.inr ≫ a.inv ≫ k ≫ a.hom ≫ biprod.snd) h
    have hL : biprod.inr ≫ a.inv ≫ (embZ f) ≫ a.hom ≫ biprod.snd = f' := by
      dsimp only [embZ]; simp [f']
    have hR : biprod.inr ≫ a.inv ≫ (embZ g) ≫ a.hom ≫ biprod.snd = g' := by
      dsimp only [embZ]; simp [g']
    exact hL.symm.trans (h0.trans hR)
  have hdisj : Disjoint (LinearMap.range embY) (LinearMap.range embZ) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨f, rfl⟩ ⟨g, hg⟩
    have h0 := congrArg (fun k => biprod.inl ≫ a.inv ≫ k ≫ a.hom ≫ biprod.fst) hg
    have hL : biprod.inl ≫ a.inv ≫ (embZ g) ≫ a.hom ≫ biprod.fst = 0 := by
      dsimp only [embZ]; simp
    have hR : biprod.inl ≫ a.inv ≫ (embY f) ≫ a.hom ≫ biprod.fst = (f : Y ⟶ Y) := by
      dsimp only [embY]; simp
    have hf0 : f = 0 := hR.symm.trans (h0.symm.trans hL)
    rw [hf0, map_zero]
  have hsum : Module.finrank K (End Y) + Module.finrank K (End Z) ≤ Module.finrank K (End X) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range embY) (LinearMap.range embZ)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
    rw [LinearMap.finrank_range_of_inj hinjY, LinearMap.finrank_range_of_inj hinjZ] at h1
    calc Module.finrank K (End Y) + Module.finrank K (End Z)
        = Module.finrank K ↥(LinearMap.range embY ⊔ LinearMap.range embZ) := h1.symm
      _ ≤ Module.finrank K (End X) := Submodule.finrank_le _
  have hposY : 0 < Module.finrank K (End Y) := by
    have : Nontrivial (End Y) := ⟨⟨1, 0, fun h => hY ((IsZero.iff_id_eq_zero Y).mpr h)⟩⟩
    exact Module.finrank_pos
  have hposZ : 0 < Module.finrank K (End Z) := by
    have : Nontrivial (End Z) := ⟨⟨1, 0, fun h => hZ ((IsZero.iff_id_eq_zero Z).mpr h)⟩⟩
    exact Module.finrank_pos
  omega

private lemma sigma_ι_eqToHom [HasCoproducts.{v} (Mod K C)] {A : Type v} (G : A → Mod K C)
    {a b : A} (h : a = b) : eqToHom (by rw [h]) ≫ Sigma.ι G b = Sigma.ι G a := by
  subst h; simp

private noncomputable def sigmaEquivIso [HasCoproducts.{v} (Mod K C)]
    {A B : Type v} (e : A ≃ B) (F : B → Mod K C) :
    (∐ fun a : A => F (e a)) ≅ ∐ F where
  hom := Sigma.desc fun a => Sigma.ι F (e a)
  inv := Sigma.desc fun b => eqToHom (by rw [e.apply_symm_apply]) ≫ Sigma.ι (fun a => F (e a)) (e.symm b)
  hom_inv_id := by
    apply Sigma.hom_ext
    intro a
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc, Category.comp_id]
    exact sigma_ι_eqToHom (fun x => F (e x)) (e.symm_apply_apply a).symm
  inv_hom_id := by
    apply Sigma.hom_ext
    intro b
    rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, Category.comp_id]
    exact sigma_ι_eqToHom F (e.apply_symm_apply b).symm

private noncomputable def sigmaSumIsoBiprod [HasCoproducts.{v} (Mod K C)]
    {A B : Type v} (H : A ⊕ B → Mod K C) :
    (∐ fun a => H (Sum.inl a)) ⊞ (∐ fun b => H (Sum.inr b)) ≅ ∐ H where
  hom := biprod.desc
    (Sigma.desc fun a => Sigma.ι H (Sum.inl a))
    (Sigma.desc fun b => Sigma.ι H (Sum.inr b))
  inv := Sigma.desc fun x => match x with
    | Sum.inl a => Sigma.ι (fun a => H (Sum.inl a)) a ≫ biprod.inl
    | Sum.inr b => Sigma.ι (fun b => H (Sum.inr b)) b ≫ biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Category.comp_id]
      apply Sigma.hom_ext
      intro a
      rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
    · rw [biprod.inr_desc_assoc, Category.comp_id]
      apply Sigma.hom_ext
      intro b
      rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
  inv_hom_id := by
    apply Sigma.hom_ext
    rintro (a | b)
    · rw [Sigma.ι_desc_assoc, Category.assoc, biprod.inl_desc, Sigma.ι_desc, Category.comp_id]
    · rw [Sigma.ι_desc_assoc, Category.assoc, biprod.inr_desc, Sigma.ι_desc, Category.comp_id]

private lemma finite_local_decomp_of_finite_end [HasCoproducts.{v} (Mod K C)] :
    ∀ (d : ℕ) (X : Mod K C) [Module.Finite K (End X)],
      Module.finrank K (End X) ≤ d →
      ∃ (n : ℕ) (L : ULift.{v} (Fin n) → Mod K C),
        Nonempty (X ≅ ∐ L) ∧ ∀ j, IsLocalRing (End (L j)) := by
  intro d
  induction d with
  | zero =>
    intro X _ hle
    have h0 : Module.finrank K (End X) = 0 := Nat.eq_zero_of_le_zero hle
    have : Subsingleton (End X) := Module.finrank_zero_iff.mp h0
    have h10 : (1 : End X) = 0 := Subsingleton.elim _ _
    have hX0 : IsZero X := (IsZero.iff_id_eq_zero X).mpr h10
    refine ⟨0, fun j => j.down.elim0, ⟨?_⟩, fun j => j.down.elim0⟩
    have hcop0 : IsZero (∐ fun j : ULift.{v} (Fin 0) => (j.down.elim0 : Mod K C)) := by
      rw [IsZero.iff_id_eq_zero]
      apply Sigma.hom_ext
      intro j; exact j.down.elim0
    exact hX0.iso hcop0
  | succ d ih =>
    intro X _ hle
    by_cases hX0 : IsZero X
    · refine ⟨0, fun j => j.down.elim0, ⟨?_⟩, fun j => j.down.elim0⟩
      have hcop0 : IsZero (∐ fun j : ULift.{v} (Fin 0) => (j.down.elim0 : Mod K C)) := by
        rw [IsZero.iff_id_eq_zero]
        apply Sigma.hom_ext
        intro j; exact j.down.elim0
      exact hX0.iso hcop0
    · by_cases hind : Indecomposable X
      · have hloc := isLocalRing_end_of_indecomposable hind
        refine ⟨1, fun _ => X, ⟨?_⟩, fun _ => hloc⟩
        let hom : X ⟶ ∐ fun _ : ULift.{v} (Fin 1) => X := Sigma.ι (fun _ : ULift.{v} (Fin 1) => X) ⟨0⟩
        let inv : (∐ fun _ : ULift.{v} (Fin 1) => X) ⟶ X := Sigma.desc fun _ => 𝟙 X
        refine ⟨hom, inv, by simp [hom, inv], ?_⟩
        apply Sigma.hom_ext
        rintro ⟨j⟩
        fin_cases j
        simp [hom, inv]
      · have hsplit : ∃ Y Z : Mod K C, Nonempty (X ≅ Y ⊞ Z) ∧ ¬ IsZero Y ∧ ¬ IsZero Z := by
          unfold Indecomposable at hind
          push Not at hind
          obtain ⟨Y, Z, a, hYZ⟩ := hind hX0
          exact ⟨Y, Z, ⟨a⟩, hYZ.1, hYZ.2⟩
        obtain ⟨Y, Z, ⟨a⟩, hY, hZ⟩ := hsplit
        have : Module.Finite K (End Y) :=
          finite_end_of_retract (biprod.inl ≫ a.inv) (a.hom ≫ biprod.fst) (by simp)
        have : Module.Finite K (End Z) :=
          finite_end_of_retract (biprod.inr ≫ a.inv) (a.hom ≫ biprod.snd) (by simp)
        have ⟨hltY, hltZ⟩ := finrank_end_lt_of_biprod a hY hZ
        obtain ⟨n₁, L₁, ⟨e₁⟩, hL₁⟩ := ih Y (by omega)
        obtain ⟨n₂, L₂, ⟨e₂⟩, hL₂⟩ := ih Z (by omega)
        let eqv : ULift.{v} (Fin n₁) ⊕ ULift.{v} (Fin n₂) ≃ ULift.{v} (Fin (n₁ + n₂)) :=
          (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans
            (finSumFinEquiv.trans Equiv.ulift.symm)
        let L : ULift.{v} (Fin (n₁ + n₂)) → Mod K C := fun j =>
          Sum.elim L₁ L₂ (eqv.symm j)
        have hlocL : ∀ j, IsLocalRing (End (L j)) := by
          intro j
          have hall : ∀ x : ULift.{v} (Fin n₁) ⊕ ULift.{v} (Fin n₂),
              IsLocalRing (End (Sum.elim L₁ L₂ x)) := fun x => Sum.casesOn x hL₁ hL₂
          exact hall (eqv.symm j)
        have hcomp : (∐ Sum.elim L₁ L₂) ≅ ∐ L := by
          have h1 : (fun x => L (eqv x)) = Sum.elim L₁ L₂ := by
            funext x; simp [L]
          exact eqToIso (congrArg (fun f => ∐ f) h1.symm) ≪≫ sigmaEquivIso eqv L
        refine ⟨n₁ + n₂, L, ⟨a ≪≫ biprod.mapIso e₁ e₂ ≪≫ sigmaSumIsoBiprod (Sum.elim L₁ L₂) ≪≫ hcomp⟩, hlocL⟩

/-! ### Part 2: DirectSum coproducts in `ModuleCat`, `sigmaSplit`, & compactness -/

private noncomputable def sigmaSplitIso [HasCoproducts.{v} (Mod K C)]
    {A : Type v} (Q : A → Mod K C) (S : Set A) :
    (∐ Q) ≅ (∐ fun s : S => Q s.val) ⊞ (∐ fun s : (Sᶜ : Set A) => Q s.val) := by
  classical
  exact
    { hom := Sigma.desc fun a =>
        if h : a ∈ S then Sigma.ι (fun s : S => Q s.val) ⟨a, h⟩ ≫ biprod.inl
        else Sigma.ι (fun s : (Sᶜ : Set A) => Q s.val) ⟨a, h⟩ ≫ biprod.inr
      inv := biprod.desc
        (Sigma.desc fun s : S => Sigma.ι Q s.val)
        (Sigma.desc fun s : (Sᶜ : Set A) => Sigma.ι Q s.val)
      hom_inv_id := by
        apply Sigma.hom_ext
        intro a
        by_cases h : a ∈ S
        · rw [Sigma.ι_desc_assoc, dif_pos h, Category.assoc, biprod.inl_desc, Sigma.ι_desc, Category.comp_id]
        · rw [Sigma.ι_desc_assoc, dif_neg h, Category.assoc, biprod.inr_desc, Sigma.ι_desc, Category.comp_id]
      inv_hom_id := by
        apply biprod.hom_ext'
        · rw [biprod.inl_desc_assoc, Category.comp_id]
          apply Sigma.hom_ext
          rintro ⟨a, ha⟩
          rw [Sigma.ι_desc_assoc, Sigma.ι_desc, dif_pos ha]
        · rw [biprod.inr_desc_assoc, Category.comp_id]
          apply Sigma.hom_ext
          rintro ⟨a, ha⟩
          have hna : a ∉ S := ha
          rw [Sigma.ι_desc_assoc, Sigma.ι_desc, dif_neg hna] }

private noncomputable def directSumCofan (A : Type v) [DecidableEq A] (M : A → ModuleCat.{v} K) :
    Cofan M :=
  Cofan.mk (ModuleCat.of K (DirectSum A fun a => (M a : Type v))) fun a =>
    ModuleCat.ofHom (DirectSum.lof K A (fun a => (M a : Type v)) a)

private noncomputable def directSumIsColimit (A : Type v) [DecidableEq A] (M : A → ModuleCat.{v} K) :
    IsColimit (directSumCofan A M) :=
  Cofan.IsColimit.mk (directSumCofan A M)
    (fun s => ModuleCat.ofHom (DirectSum.toModule K A (s.pt : Type v) fun a => (s.inj a).hom))
    (fun s a => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => ?_
      change DirectSum.toModule K A (s.pt : Type v) (fun b => (s.inj b).hom)
        (DirectSum.lof K A (fun b => (M b : Type v)) a x) = (s.inj a).hom x
      rw [DirectSum.toModule_lof])
    (fun s m hm => by
      apply ModuleCat.hom_ext
      refine DirectSum.linearMap_ext K fun a => ?_
      refine LinearMap.ext fun x => ?_
      have ha : (m.hom) (DirectSum.lof K A (fun b => (M b : Type v)) a x) = (s.inj a).hom x :=
        congrArg (fun h => h x) (hm a)
      change (m.hom) (DirectSum.lof K A (fun b => (M b : Type v)) a x) =
        DirectSum.toModule K A (s.pt : Type v) (fun b => (s.inj b).hom)
          (DirectSum.lof K A (fun b => (M b : Type v)) a x)
      rw [DirectSum.toModule_lof]
      exact ha)

private noncomputable def evalCoproductIsoDirectSum [HasCoproducts.{v} (Mod K C)]
    (A : Type v) [DecidableEq A] (Q : A → Mod K C) (X : C) :
    (∐ Q).obj X ≅ ModuleCat.of K (DirectSum A fun a => ((Q a).obj X : Type v)) := by
  haveI : HasColimitsOfShape (Discrete A) (ModuleCat.{v} K) := inferInstance
  let e1 : (∐ Q).obj X ≅ colimit (Discrete.functor Q ⋙ (evaluation C (ModuleCat.{v} K)).obj X) :=
    colimitObjIsoColimitCompEvaluation (Discrete.functor Q) X
  let isoDiag : Discrete.functor Q ⋙ (evaluation C (ModuleCat.{v} K)).obj X ≅
      Discrete.functor (fun a => (Q a).obj X) :=
    Discrete.natIso fun _ => Iso.refl _
  let e2 : colimit (Discrete.functor Q ⋙ (evaluation C (ModuleCat.{v} K)).obj X) ≅
      ∐ (fun a => (Q a).obj X) :=
    HasColimit.isoOfNatIso isoDiag
  let e3 : (∐ (fun a => (Q a).obj X)) ≅ ModuleCat.of K (DirectSum A fun a => ((Q a).obj X : Type v)) :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (directSumIsColimit A fun a => (Q a).obj X)
  exact e1 ≪≫ e2 ≪≫ e3

private lemma evalCoproductIsoDirectSum_ι [HasCoproducts.{v} (Mod K C)]
    (A : Type v) [DecidableEq A] (Q : A → Mod K C) (X : C) (a : A) :
    (Sigma.ι Q a).app X ≫ (evalCoproductIsoDirectSum A Q X).hom =
      ModuleCat.ofHom (DirectSum.lof K A (fun b => ((Q b).obj X : Type v)) a) := by
  let e1 := colimitObjIsoColimitCompEvaluation (Discrete.functor Q) X
  let isoDiag : Discrete.functor Q ⋙ (evaluation C (ModuleCat.{v} K)).obj X ≅
      Discrete.functor (fun a => (Q a).obj X) :=
    Discrete.natIso fun _ => Iso.refl _
  let e2 := HasColimit.isoOfNatIso isoDiag
  let e3 := IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit (Discrete.functor fun a => (Q a).obj X))
    (directSumIsColimit A fun a => (Q a).obj X)
  change (Sigma.ι Q a).app X ≫ e1.hom ≫ e2.hom ≫ e3.hom = _
  rw [← Category.assoc, colimitObjIsoColimitCompEvaluation_ι_app_hom (Discrete.functor Q) ⟨a⟩ X,
    ← Category.assoc]
  have h2 : colimit.ι (Discrete.functor Q ⋙ (evaluation C (ModuleCat.{v} K)).obj X) ⟨a⟩ ≫ e2.hom =
      colimit.ι (Discrete.functor fun b => (Q b).obj X) ⟨a⟩ := by
    simp [e2, isoDiag]
  rw [h2]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (directSumIsColimit A fun b => (Q b).obj X) ⟨a⟩

private def IsCompactObj [HasCoproducts.{v} (Mod K C)] (L : Mod K C) : Prop :=
  ∀ (A : Type v) (Q : A → Mod K C) (f : L ⟶ ∐ Q),
    ∃ (S : Finset A) (g : L ⟶ ∐ fun s : S => Q s.val),
      f = g ≫ Sigma.desc fun s => Sigma.ι Q s.val

private lemma isCompactObj_of_retract [HasCoproducts.{v} (Mod K C)] {L R : Mod K C}
    (i : L ⟶ R) (p : R ⟶ L) (hip : i ≫ p = 𝟙 L) (hR : IsCompactObj R) :
    IsCompactObj L := by
  intro A Q f
  obtain ⟨S, g, hg⟩ := hR A Q (p ≫ f)
  refine ⟨S, i ≫ g, ?_⟩
  rw [Category.assoc, ← hg, ← Category.assoc, hip, Category.id_comp]

private lemma isCompactObj_representable [HasCoproducts.{v} (Mod K C)] (X : C) :
    IsCompactObj (representableLeft K C X) := by
  classical
  intro A Q f
  let eX := evalCoproductIsoDirectSum A Q X
  let w : DirectSum A (fun a => ((Q a).obj X : Type v)) := eX.hom (f.app X (𝟙 X))
  let S : Finset A := w.support
  let sp := sigmaSplitIso Q (S : Set A)
  let g : representableLeft K C X ⟶ ∐ fun s : S => Q s.val :=
    f ≫ sp.hom ≫ biprod.fst ≫
      Sigma.desc (fun s : (S : Set A) => Sigma.ι (fun t : S => Q t.val) ⟨s.val, s.prop⟩)
  refine ⟨S, g, ?_⟩
  apply rep_hom_ext
  let projEndo : (∐ Q) ⟶ (∐ Q) :=
    sp.hom ≫ biprod.fst ≫ Sigma.desc fun s : (S : Set A) => Sigma.ι Q s.val
  have hgcomp : g ≫ Sigma.desc (fun s : S => Sigma.ι Q s.val) = f ≫ projEndo := by
    dsimp only [g, projEndo]
    rw [Category.assoc, Category.assoc, Category.assoc]
    congr 3
    apply Sigma.hom_ext
    rintro ⟨a, ha⟩
    simp
  rw [hgcomp]
  symm
  apply (ConcreteCategory.bijective_of_isIso eX.hom).1
  change eX.hom ((projEndo.app X) (f.app X (𝟙 X))) = eX.hom (f.app X (𝟙 X))
  let dirProj : DirectSum A (fun a => ((Q a).obj X : Type v)) →ₗ[K]
      DirectSum A (fun a => ((Q a).obj X : Type v)) :=
    DirectSum.toModule K A _ fun a =>
      if a ∈ S then DirectSum.lof K A (fun b => ((Q b).obj X : Type v)) a else 0
  have hcomm : eX.inv ≫ projEndo.app X ≫ eX.hom = ModuleCat.ofHom dirProj := by
    apply ModuleCat.hom_ext
    refine DirectSum.linearMap_ext K fun a => ?_
    refine LinearMap.ext fun v => ?_
    have hι := evalCoproductIsoDirectSum_ι A Q X a
    have hinv : eX.inv (DirectSum.lof K A (fun b => ((Q b).obj X : Type v)) a v) =
        (Sigma.ι Q a).app X v := by
      have h1 : (Sigma.ι Q a).app X ≫ eX.hom ≫ eX.inv =
          ModuleCat.ofHom (DirectSum.lof K A (fun b => ((Q b).obj X : Type v)) a) ≫ eX.inv := by
        rw [← Category.assoc, hι]
      rw [eX.hom_inv_id, Category.comp_id] at h1
      exact (congrArg (fun h => h v) h1).symm
    change eX.hom ((projEndo.app X) (eX.inv (DirectSum.lof K A (fun b => ((Q b).obj X : Type v)) a v))) =
      dirProj (DirectSum.lof K A (fun b => ((Q b).obj X : Type v)) a v)
    rw [hinv, DirectSum.toModule_lof]
    by_cases ha : a ∈ S
    · have ha' : a ∈ (S : Set A) := Finset.mem_coe.mpr ha
      have hact : Sigma.ι Q a ≫ projEndo = Sigma.ι Q a := by
        dsimp only [projEndo, sp, sigmaSplitIso]
        rw [Sigma.ι_desc_assoc, dif_pos ha', Category.assoc, biprod.inl_fst_assoc, Sigma.ι_desc]
      have hactX : (projEndo.app X) ((Sigma.ι Q a).app X v) = (Sigma.ι Q a).app X v := by
        have := congrArg (fun η => η.app X v) hact
        simpa using this
      rw [hactX, if_pos ha]
      exact congrArg (fun h => h v) hι
    · have ha' : a ∉ (S : Set A) := by simpa using ha
      have hact : Sigma.ι Q a ≫ projEndo = 0 := by
        dsimp only [projEndo, sp, sigmaSplitIso]
        rw [Sigma.ι_desc_assoc, dif_neg ha', Category.assoc, biprod.inr_fst_assoc, zero_comp, comp_zero]
      have hactX : (projEndo.app X) ((Sigma.ι Q a).app X v) = 0 := by
        have := congrArg (fun η => η.app X v) hact
        simpa using this
      rw [hactX, if_neg ha]
      simp
  have hfix : dirProj w = w := by
    have hlin : ∀ z : DirectSum A (fun a => ((Q a).obj X : Type v)),
        ∀ b : A, dirProj z b = if b ∈ S then z b else 0 := by
      intro z
      refine DirectSum.induction_on z ?_ ?_ ?_
      · intro b; simp
      · intro a v b
        change dirProj (DirectSum.lof K A (fun i => ((Q i).obj X : Type v)) a v) b = _
        rw [DirectSum.toModule_lof]
        by_cases ha : a ∈ S
        · rw [if_pos ha]
          by_cases hba : b = a
          · subst hba; simp [ha]
          · have h0 := DirectSum.of_eq_of_ne (β := fun i => ((Q i).obj X : Type v)) a b v hba
            rw [DirectSum.lof_eq_of, h0]
            simp
        · rw [if_neg ha]
          simp only [LinearMap.zero_apply, DirectSum.zero_apply]
          by_cases hba : b = a
          · subst hba; simp [ha]
          · have h0 := DirectSum.of_eq_of_ne (β := fun i => ((Q i).obj X : Type v)) a b v hba
            simp [h0]
      · intro z₁ z₂ hz₁ hz₂ b
        simp only [map_add, DirectSum.add_apply, hz₁ b, hz₂ b]
        split_ifs <;> simp
    ext b
    rw [hlin w b]
    by_cases hb : b ∈ S
    · simp [hb]
    · simp [hb, DFinsupp.notMem_support_iff.mp hb]
  have hstep := congrArg (fun h => h w) hcomm
  have hinv_w : eX.inv w = f.app X (𝟙 X) := by
    dsimp only [w]
    exact congrArg (fun h => h (f.app X (𝟙 X))) eX.hom_inv_id
  change eX.hom ((projEndo.app X) (f.app X (𝟙 X))) = w
  rw [← hinv_w]
  simpa [hfix] using hstep

/-! ### Part 3: Categorical Exchange Lemma, Finite Extraction, and Finite Krull-Schmidt -/

private lemma exchange_one {M L N P Q : Mod K C}
    (hL : IsZero L ∨ IsLocalRing (End L))
    (e₁ : M ≅ L ⊞ N) (e₂ : M ≅ P ⊞ Q) :
    ∃ (P₁ P' Q₁ Q' : Mod K C) (eP : P ≅ P₁ ⊞ P') (eQ : Q ≅ Q₁ ⊞ Q')
      (Φ : L ⊞ (P' ⊞ Q') ≅ M),
      ((IsZero P₁ ∧ Nonempty (Q₁ ≅ L)) ∨ (Nonempty (P₁ ≅ L) ∧ IsZero Q₁) ∨ (IsZero P₁ ∧ IsZero Q₁)) ∧
      biprod.inl ≫ Φ.hom = biprod.inl ≫ e₁.inv ∧
      biprod.inl ≫ biprod.inr ≫ Φ.hom = biprod.inr ≫ eP.inv ≫ biprod.inl ≫ e₂.inv ∧
      biprod.inr ≫ biprod.inr ≫ Φ.hom = biprod.inr ≫ eQ.inv ≫ biprod.inr ≫ e₂.inv := by
  rcases hL with hL0 | hLoc
  · let hPiso : P ≅ (0 : Mod K C) ⊞ P :=
      { hom := biprod.inr
        inv := biprod.snd
        hom_inv_id := by simp
        inv_hom_id := by
          apply biprod.hom_ext'
          · exact (isZero_zero _).eq_of_src _ _
          · simp }
    let hQiso : Q ≅ (0 : Mod K C) ⊞ Q :=
      { hom := biprod.inr
        inv := biprod.snd
        hom_inv_id := by simp
        inv_hom_id := by
          apply biprod.hom_ext'
          · exact (isZero_zero _).eq_of_src _ _
          · simp }
    let Φ : L ⊞ (P ⊞ Q) ≅ M :=
      { hom := biprod.snd ≫ e₂.inv
        inv := e₂.hom ≫ biprod.inr
        hom_inv_id := by
          apply biprod.hom_ext'
          · exact hL0.eq_of_src _ _
          · simp
        inv_hom_id := by simp }
    refine ⟨0, P, 0, Q, hPiso, hQiso, Φ, Or.inr (Or.inr ⟨isZero_zero _, isZero_zero _⟩),
      hL0.eq_of_src _ _, by simp [Φ, hPiso], by simp [Φ, hQiso]⟩
  · have : IsLocalRing (End L) := hLoc
    let ιL : L ⟶ M := biprod.inl ≫ e₁.inv
    let pL : M ⟶ L := e₁.hom ≫ biprod.fst
    let ιP : P ⟶ M := biprod.inl ≫ e₂.inv
    let pP : M ⟶ P := e₂.hom ≫ biprod.fst
    let ιQ : Q ⟶ M := biprod.inr ≫ e₂.inv
    let pQ : M ⟶ Q := e₂.hom ≫ biprod.snd
    have hιLpL : ιL ≫ pL = 𝟙 L := by simp [ιL, pL]
    have hsumPQ : pP ≫ ιP + pQ ≫ ιQ = 𝟙 M := by
      calc pP ≫ ιP + pQ ≫ ιQ
          = e₂.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e₂.inv := by
            dsimp only [pP, ιP, pQ, ιQ]
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        _ = 𝟙 M := by rw [biprod.total, Category.id_comp, Iso.hom_inv_id]
    let uP : End L := ιL ≫ pP ≫ ιP ≫ pL
    let uQ : End L := ιL ≫ pQ ≫ ιQ ≫ pL
    have huPQ : uP + uQ = (1 : End L) := by
      change ιL ≫ pP ≫ ιP ≫ pL + ιL ≫ pQ ≫ ιQ ≫ pL = 𝟙 L
      calc ιL ≫ pP ≫ ιP ≫ pL + ιL ≫ pQ ≫ ιQ ≫ pL
          = ιL ≫ (pP ≫ ιP + pQ ≫ ιQ) ≫ pL := by
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        _ = ιL ≫ pL := by rw [hsumPQ, Category.id_comp]
        _ = 𝟙 L := hιLpL
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one huPQ with ⟨u, hu⟩ | ⟨u, hu⟩
    · -- Case 1: uP is a unit — split P
      let uInv : L ⟶ L := u.inv
      have hu1 : (uP : L ⟶ L) ≫ uInv = 𝟙 L := by
        change u.inv * uP = 1
        rw [← hu]; exact u.inv_val
      let f : L ⟶ P := ιL ≫ pP
      let g : P ⟶ L := ιP ≫ pL ≫ uInv
      have hfg : f ≫ g = 𝟙 L := by
        calc f ≫ g = (uP : L ⟶ L) ≫ uInv := by simp [f, g, uP, Category.assoc]
          _ = 𝟙 L := hu1
      let e : P ⟶ P := g ≫ f
      have he : e ≫ e = e := by
        calc e ≫ e = g ≫ (f ≫ g) ≫ f := by simp [e, Category.assoc]
          _ = g ≫ f := by rw [hfg, Category.id_comp]
      obtain ⟨eP, _, hP', hPe1, hPe2⟩ := split_idempotent e he
      let P₁ := kernel (𝟙 P - e)
      let P' := kernel e
      have hP1iso : P₁ ≅ L :=
        { hom := kernel.ι (𝟙 P - e) ≫ g
          inv := f ≫ eP.hom ≫ biprod.fst
          hom_inv_id := by
            rw [← cancel_mono (kernel.ι (𝟙 P - e)), Category.id_comp]
            have hcond : kernel.ι (𝟙 P - e) ≫ e = kernel.ι (𝟙 P - e) := by
              have hc := kernel.condition (𝟙 P - e)
              rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hc
              exact hc.symm
            calc (kernel.ι (𝟙 P - e) ≫ g) ≫ (f ≫ eP.hom ≫ biprod.fst) ≫ kernel.ι (𝟙 P - e)
                = kernel.ι (𝟙 P - e) ≫ (g ≫ f) ≫ (eP.hom ≫ biprod.fst ≫ kernel.ι (𝟙 P - e)) := by
                  simp only [Category.assoc]
              _ = kernel.ι (𝟙 P - e) ≫ (e ≫ e) := by rw [hPe1]
              _ = kernel.ι (𝟙 P - e) := by rw [he, hcond]
          inv_hom_id := by
            calc (f ≫ eP.hom ≫ biprod.fst) ≫ kernel.ι (𝟙 P - e) ≫ g
                = f ≫ (eP.hom ≫ biprod.fst ≫ kernel.ι (𝟙 P - e)) ≫ g := by simp only [Category.assoc]
              _ = f ≫ e ≫ g := by rw [hPe1]
              _ = (f ≫ g) ≫ (f ≫ g) := by simp [e, Category.assoc]
              _ = 𝟙 L := by rw [hfg, Category.id_comp] }
      let hQiso : Q ≅ (0 : Mod K C) ⊞ Q :=
        { hom := biprod.inr
          inv := biprod.snd
          hom_inv_id := by simp
          inv_hom_id := by
            apply biprod.hom_ext'
            · exact (isZero_zero _).eq_of_src _ _
            · simp }
      let ψL : M ⟶ L := pP ≫ g
      let ψP' : M ⟶ P' := pP ≫ eP.hom ≫ biprod.snd
      let ψQ : M ⟶ Q := pQ - ψL ≫ ιL ≫ pQ
      let Φhom : L ⊞ (P' ⊞ Q) ⟶ M :=
        biprod.desc ιL (biprod.desc (kernel.ι e ≫ ιP) ιQ)
      let Φinv : M ⟶ L ⊞ (P' ⊞ Q) :=
        biprod.lift ψL (biprod.lift ψP' ψQ)
      have hΦinv_hom : Φinv ≫ Φhom = 𝟙 M := by
        dsimp only [Φinv, Φhom]
        rw [biprod.lift_desc, biprod.lift_desc]
        have hP'eq : ψP' ≫ kernel.ι e ≫ ιP = pP ≫ (𝟙 P - e) ≫ ιP := by
          calc ψP' ≫ kernel.ι e ≫ ιP
              = pP ≫ (eP.hom ≫ biprod.snd ≫ kernel.ι e) ≫ ιP := by
                dsimp only [ψP']; simp only [Category.assoc]
            _ = pP ≫ (𝟙 P - e) ≫ ιP := by rw [hPe2]
        rw [hP'eq]
        have hQterm : ψQ ≫ ιQ = pQ ≫ ιQ - ψL ≫ ιL ≫ pQ ≫ ιQ := by
          simp [ψQ, Category.assoc]
        rw [hQterm]
        have hPterm : pP ≫ (𝟙 P - e) ≫ ιP = pP ≫ ιP - ψL ≫ ιL ≫ pP ≫ ιP := by
          simp [ψL, e, f, Category.assoc]
        rw [hPterm]
        have hsum : ψL ≫ ιL ≫ pP ≫ ιP + ψL ≫ ιL ≫ pQ ≫ ιQ = ψL ≫ ιL := by
          rw [← Preadditive.comp_add, ← Preadditive.comp_add, hsumPQ, Category.comp_id]
        calc ψL ≫ ιL + (pP ≫ ιP - ψL ≫ ιL ≫ pP ≫ ιP + (pQ ≫ ιQ - ψL ≫ ιL ≫ pQ ≫ ιQ))
            = (ψL ≫ ιL - (ψL ≫ ιL ≫ pP ≫ ιP + ψL ≫ ιL ≫ pQ ≫ ιQ)) + (pP ≫ ιP + pQ ≫ ιQ) := by abel
          _ = 𝟙 M := by rw [hsum, sub_self, zero_add, hsumPQ]
      have hΦhom_inv : Φhom ≫ Φinv = 𝟙 (L ⊞ (P' ⊞ Q)) := by
        have hιL_ψL : ιL ≫ ψL = 𝟙 L := by
          dsimp only [ψL]; rw [← Category.assoc]; exact hfg
        have hιL_ψP' : ιL ≫ ψP' = 0 := by
          rw [← cancel_mono (kernel.ι e), zero_comp]
          calc (ιL ≫ ψP') ≫ kernel.ι e
              = f ≫ (eP.hom ≫ biprod.snd ≫ kernel.ι e) := by
                dsimp only [ψP', f]; simp only [Category.assoc]
            _ = f ≫ (𝟙 P - g ≫ f) := by rw [hPe2]
            _ = 0 := by
                rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hfg,
                  Category.id_comp, sub_self]
        have hιL_ψQ : ιL ≫ ψQ = 0 := by
          simp [ψQ, ← Category.assoc, hιL_ψL]
        have hP'_g : kernel.ι e ≫ g = 0 := by
          have : kernel.ι e ≫ e ≫ g = 0 := by
            rw [← Category.assoc, kernel.condition, zero_comp]
          simpa [e, Category.assoc, hfg] using this
        have hP'_ψL : kernel.ι e ≫ ιP ≫ ψL = 0 := by
          dsimp only [ψL]
          rw [← Category.assoc (ιP), show ιP ≫ pP = 𝟙 P by simp [ιP, pP], Category.id_comp, hP'_g]
        have hP'_ψP' : kernel.ι e ≫ ιP ≫ ψP' = 𝟙 P' := by
          dsimp only [ψP']
          rw [← Category.assoc (ιP), show ιP ≫ pP = 𝟙 P by simp [ιP, pP], Category.id_comp,
            ← hP', Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_snd]
        have hP'_ψQ : kernel.ι e ≫ ιP ≫ ψQ = 0 := by
          have hιPpQ : ιP ≫ pQ = 0 := by simp [ιP, pQ]
          dsimp only [ψQ]
          calc kernel.ι e ≫ ιP ≫ (pQ - ψL ≫ ιL ≫ pQ)
              = kernel.ι e ≫ (ιP ≫ pQ) - (kernel.ι e ≫ ιP ≫ ψL) ≫ ιL ≫ pQ := by
                simp only [Preadditive.comp_sub, Category.assoc]
            _ = 0 := by rw [hιPpQ, hP'_ψL]; simp
        have hQ_ψL : ιQ ≫ ψL = 0 := by
          have hιQpP : ιQ ≫ pP = 0 := by simp [ιQ, pP]
          simp [ψL, ← Category.assoc, hιQpP]
        have hQ_ψP' : ιQ ≫ ψP' = 0 := by
          have hιQpP : ιQ ≫ pP = 0 := by simp [ιQ, pP]
          simp [ψP', ← Category.assoc, hιQpP]
        have hQ_ψQ : ιQ ≫ ψQ = 𝟙 Q := by
          have hιQpQ : ιQ ≫ pQ = 𝟙 Q := by simp [ιQ, pQ]
          dsimp only [ψQ]
          rw [Preadditive.comp_sub, hιQpQ, ← Category.assoc, ← Category.assoc, hQ_ψL,
            zero_comp, zero_comp, sub_zero]
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp [Φhom, Φinv, hιL_ψL]
          · apply biprod.hom_ext
            · simp [Φhom, Φinv, hιL_ψP']
            · simp [Φhom, Φinv, hιL_ψQ]
        · apply biprod.hom_ext'
          · apply biprod.hom_ext
            · simp [Φhom, Φinv, hP'_ψL]
            · apply biprod.hom_ext
              · simp [Φhom, Φinv, hP'_ψP']
              · simp [Φhom, Φinv, hP'_ψQ]
          · apply biprod.hom_ext
            · simp [Φhom, Φinv, hQ_ψL]
            · apply biprod.hom_ext
              · simp [Φhom, Φinv, hQ_ψP']
              · simp [Φhom, Φinv, hQ_ψQ]
      refine ⟨P₁, P', 0, Q, eP, hQiso, ⟨Φhom, Φinv, hΦhom_inv, hΦinv_hom⟩,
        Or.inr (Or.inl ⟨⟨hP1iso⟩, isZero_zero _⟩),
        by simp [Φhom, ιL],
        by calc biprod.inl ≫ biprod.inr ≫ Φhom = kernel.ι e ≫ ιP := by simp [Φhom]
            _ = biprod.inr ≫ eP.inv ≫ biprod.inl ≫ e₂.inv := by rw [← hP']; simp [ιP],
        by simp [Φhom, hQiso, ιQ]⟩
    · -- Case 2: uQ is a unit — split Q symmetrically
      let uInv : L ⟶ L := u.inv
      have hu1 : (uQ : L ⟶ L) ≫ uInv = 𝟙 L := by
        change u.inv * uQ = 1
        rw [← hu]; exact u.inv_val
      let f : L ⟶ Q := ιL ≫ pQ
      let g : Q ⟶ L := ιQ ≫ pL ≫ uInv
      have hfg : f ≫ g = 𝟙 L := by
        calc f ≫ g = (uQ : L ⟶ L) ≫ uInv := by simp [f, g, uQ, Category.assoc]
          _ = 𝟙 L := hu1
      let e : Q ⟶ Q := g ≫ f
      have he : e ≫ e = e := by
        calc e ≫ e = g ≫ (f ≫ g) ≫ f := by simp [e, Category.assoc]
          _ = g ≫ f := by rw [hfg, Category.id_comp]
      obtain ⟨eQ, _, hQ', hQe1, hQe2⟩ := split_idempotent e he
      let Q₁ := kernel (𝟙 Q - e)
      let Q' := kernel e
      have hQ1iso : Q₁ ≅ L :=
        { hom := kernel.ι (𝟙 Q - e) ≫ g
          inv := f ≫ eQ.hom ≫ biprod.fst
          hom_inv_id := by
            rw [← cancel_mono (kernel.ι (𝟙 Q - e)), Category.id_comp]
            have hcond : kernel.ι (𝟙 Q - e) ≫ e = kernel.ι (𝟙 Q - e) := by
              have hc := kernel.condition (𝟙 Q - e)
              rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hc
              exact hc.symm
            calc (kernel.ι (𝟙 Q - e) ≫ g) ≫ (f ≫ eQ.hom ≫ biprod.fst) ≫ kernel.ι (𝟙 Q - e)
                = kernel.ι (𝟙 Q - e) ≫ (g ≫ f) ≫ (eQ.hom ≫ biprod.fst ≫ kernel.ι (𝟙 Q - e)) := by
                  simp only [Category.assoc]
              _ = kernel.ι (𝟙 Q - e) ≫ (e ≫ e) := by rw [hQe1]
              _ = kernel.ι (𝟙 Q - e) := by rw [he, hcond]
          inv_hom_id := by
            calc (f ≫ eQ.hom ≫ biprod.fst) ≫ kernel.ι (𝟙 Q - e) ≫ g
                = f ≫ (eQ.hom ≫ biprod.fst ≫ kernel.ι (𝟙 Q - e)) ≫ g := by simp only [Category.assoc]
              _ = f ≫ e ≫ g := by rw [hQe1]
              _ = (f ≫ g) ≫ (f ≫ g) := by simp [e, Category.assoc]
              _ = 𝟙 L := by rw [hfg, Category.id_comp] }
      let hPiso : P ≅ (0 : Mod K C) ⊞ P :=
        { hom := biprod.inr
          inv := biprod.snd
          hom_inv_id := by simp
          inv_hom_id := by
            apply biprod.hom_ext'
            · exact (isZero_zero _).eq_of_src _ _
            · simp }
      let ψL : M ⟶ L := pQ ≫ g
      let ψQ' : M ⟶ Q' := pQ ≫ eQ.hom ≫ biprod.snd
      let ψP : M ⟶ P := pP - ψL ≫ ιL ≫ pP
      let Φhom : L ⊞ (P ⊞ Q') ⟶ M :=
        biprod.desc ιL (biprod.desc ιP (kernel.ι e ≫ ιQ))
      let Φinv : M ⟶ L ⊞ (P ⊞ Q') :=
        biprod.lift ψL (biprod.lift ψP ψQ')
      have hΦinv_hom : Φinv ≫ Φhom = 𝟙 M := by
        dsimp only [Φinv, Φhom]
        rw [biprod.lift_desc, biprod.lift_desc]
        have hQ'eq : ψQ' ≫ kernel.ι e ≫ ιQ = pQ ≫ (𝟙 Q - e) ≫ ιQ := by
          calc ψQ' ≫ kernel.ι e ≫ ιQ
              = pQ ≫ (eQ.hom ≫ biprod.snd ≫ kernel.ι e) ≫ ιQ := by
                dsimp only [ψQ']; simp only [Category.assoc]
            _ = pQ ≫ (𝟙 Q - e) ≫ ιQ := by rw [hQe2]
        rw [hQ'eq]
        have hPterm : ψP ≫ ιP = pP ≫ ιP - ψL ≫ ιL ≫ pP ≫ ιP := by
          simp [ψP, Category.assoc]
        rw [hPterm]
        have hQterm : pQ ≫ (𝟙 Q - e) ≫ ιQ = pQ ≫ ιQ - ψL ≫ ιL ≫ pQ ≫ ιQ := by
          simp [ψL, e, f, Category.assoc]
        rw [hQterm]
        have hsum : ψL ≫ ιL ≫ pP ≫ ιP + ψL ≫ ιL ≫ pQ ≫ ιQ = ψL ≫ ιL := by
          rw [← Preadditive.comp_add, ← Preadditive.comp_add, hsumPQ, Category.comp_id]
        calc ψL ≫ ιL + (pP ≫ ιP - ψL ≫ ιL ≫ pP ≫ ιP + (pQ ≫ ιQ - ψL ≫ ιL ≫ pQ ≫ ιQ))
            = (ψL ≫ ιL - (ψL ≫ ιL ≫ pP ≫ ιP + ψL ≫ ιL ≫ pQ ≫ ιQ)) + (pP ≫ ιP + pQ ≫ ιQ) := by abel
          _ = 𝟙 M := by rw [hsum, sub_self, zero_add, hsumPQ]
      have hΦhom_inv : Φhom ≫ Φinv = 𝟙 (L ⊞ (P ⊞ Q')) := by
        have hιL_ψL : ιL ≫ ψL = 𝟙 L := by
          dsimp only [ψL]; rw [← Category.assoc]; exact hfg
        have hιL_ψQ' : ιL ≫ ψQ' = 0 := by
          rw [← cancel_mono (kernel.ι e), zero_comp]
          calc (ιL ≫ ψQ') ≫ kernel.ι e
              = f ≫ (eQ.hom ≫ biprod.snd ≫ kernel.ι e) := by
                dsimp only [ψQ', f]; simp only [Category.assoc]
            _ = f ≫ (𝟙 Q - g ≫ f) := by rw [hQe2]
            _ = 0 := by
                rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hfg,
                  Category.id_comp, sub_self]
        have hιL_ψP : ιL ≫ ψP = 0 := by
          simp [ψP, ← Category.assoc, hιL_ψL]
        have hQ'_g : kernel.ι e ≫ g = 0 := by
          have : kernel.ι e ≫ e ≫ g = 0 := by
            rw [← Category.assoc, kernel.condition, zero_comp]
          simpa [e, Category.assoc, hfg] using this
        have hQ'_ψL : kernel.ι e ≫ ιQ ≫ ψL = 0 := by
          dsimp only [ψL]
          rw [← Category.assoc (ιQ), show ιQ ≫ pQ = 𝟙 Q by simp [ιQ, pQ], Category.id_comp, hQ'_g]
        have hQ'_ψQ' : kernel.ι e ≫ ιQ ≫ ψQ' = 𝟙 Q' := by
          dsimp only [ψQ']
          rw [← Category.assoc (ιQ), show ιQ ≫ pQ = 𝟙 Q by simp [ιQ, pQ], Category.id_comp,
            ← hQ', Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_snd]
        have hQ'_ψP : kernel.ι e ≫ ιQ ≫ ψP = 0 := by
          have hιQpP : ιQ ≫ pP = 0 := by simp [ιQ, pP]
          dsimp only [ψP]
          calc kernel.ι e ≫ ιQ ≫ (pP - ψL ≫ ιL ≫ pP)
              = kernel.ι e ≫ (ιQ ≫ pP) - (kernel.ι e ≫ ιQ ≫ ψL) ≫ ιL ≫ pP := by
                simp only [Preadditive.comp_sub, Category.assoc]
            _ = 0 := by rw [hιQpP, hQ'_ψL]; simp
        have hP_ψL : ιP ≫ ψL = 0 := by
          have hιPpQ : ιP ≫ pQ = 0 := by simp [ιP, pQ]
          simp [ψL, ← Category.assoc, hιPpQ]
        have hP_ψQ' : ιP ≫ ψQ' = 0 := by
          have hιPpQ : ιP ≫ pQ = 0 := by simp [ιP, pQ]
          simp [ψQ', ← Category.assoc, hιPpQ]
        have hP_ψP : ιP ≫ ψP = 𝟙 P := by
          have hιPpP : ιP ≫ pP = 𝟙 P := by simp [ιP, pP]
          dsimp only [ψP]
          rw [Preadditive.comp_sub, hιPpP, ← Category.assoc, ← Category.assoc, hP_ψL,
            zero_comp, zero_comp, sub_zero]
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp [Φhom, Φinv, hιL_ψL]
          · apply biprod.hom_ext
            · simp [Φhom, Φinv, hιL_ψP]
            · simp [Φhom, Φinv, hιL_ψQ']
        · apply biprod.hom_ext'
          · apply biprod.hom_ext
            · simp [Φhom, Φinv, hP_ψL]
            · apply biprod.hom_ext
              · simp [Φhom, Φinv, hP_ψP]
              · simp [Φhom, Φinv, hP_ψQ']
          · apply biprod.hom_ext
            · simp [Φhom, Φinv, hQ'_ψL]
            · apply biprod.hom_ext
              · simp [Φhom, Φinv, hQ'_ψP]
              · simp [Φhom, Φinv, hQ'_ψQ']
      refine ⟨0, P, Q₁, Q', hPiso, eQ, ⟨Φhom, Φinv, hΦhom_inv, hΦinv_hom⟩,
        Or.inl ⟨isZero_zero _, ⟨hQ1iso⟩⟩,
        by simp [Φhom, ιL],
        by simp [Φhom, hPiso, ιP],
        by calc biprod.inr ≫ biprod.inr ≫ Φhom = kernel.ι e ≫ ιQ := by simp [Φhom]
            _ = biprod.inr ≫ eQ.inv ≫ biprod.inr ≫ e₂.inv := by rw [← hQ']; simp [ιQ]⟩

private noncomputable def cancel_same_inl {M L N R : Mod K C}
    (e₁ : M ≅ L ⊞ N) (e₂ : L ⊞ R ≅ M)
    (hinl : biprod.inl ≫ e₂.hom = biprod.inl ≫ e₁.inv) :
    R ≅ N where
  hom := biprod.inr ≫ e₂.hom ≫ e₁.hom ≫ biprod.snd
  inv := biprod.inr ≫ e₁.inv ≫ e₂.inv ≫ biprod.snd
  hom_inv_id := by
    have h1 : biprod.inr ≫ e₂.hom ≫ e₁.hom ≫ biprod.fst ≫ biprod.inl ≫ e₁.inv ≫ e₂.inv ≫ biprod.snd = 0 := by
      have hmid : biprod.inl ≫ e₁.inv ≫ e₂.inv ≫ biprod.snd = 0 := by
        rw [← Category.assoc, ← hinl, Category.assoc, Iso.hom_inv_id_assoc, biprod.inl_snd]
      rw [hmid, comp_zero, comp_zero, comp_zero, comp_zero]
    have htot : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (L ⊞ N) := biprod.total
    have h2 : biprod.inr ≫ e₂.hom ≫ e₁.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
        e₁.inv ≫ e₂.inv ≫ biprod.snd = 𝟙 R := by
      rw [htot, Category.id_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, biprod.inr_snd]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc] at h2
    rw [h1, zero_add] at h2
    simpa [Category.assoc] using h2
  inv_hom_id := by
    have h1 : biprod.inr ≫ e₁.inv ≫ e₂.inv ≫ biprod.fst ≫ biprod.inl ≫ e₂.hom ≫ e₁.hom ≫ biprod.snd = 0 := by
      have hmid : biprod.inl ≫ e₂.hom ≫ e₁.hom ≫ biprod.snd = 0 := by
        rw [← Category.assoc, hinl, Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_snd]
      rw [hmid, comp_zero, comp_zero, comp_zero, comp_zero]
    have htot : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (L ⊞ R) := biprod.total
    have h2 : biprod.inr ≫ e₁.inv ≫ e₂.inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
        e₂.hom ≫ e₁.hom ≫ biprod.snd = 𝟙 N := by
      rw [htot, Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, biprod.inr_snd]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc] at h2
    rw [h1, zero_add] at h2
    simpa [Category.assoc] using h2

private noncomputable def sigmaFinSuccIso [HasCoproducts.{v} (Mod K C)]
    {n : ℕ} (L : ULift.{v} (Fin (n + 1)) → Mod K C) :
    (∐ L) ≅ L ⟨0⟩ ⊞ (∐ fun k : ULift.{v} (Fin n) => L ⟨k.down.succ⟩) where
  hom := Sigma.desc fun j =>
    Fin.cases (motive := fun i => L ⟨i⟩ ⟶ L ⟨0⟩ ⊞ (∐ fun k : ULift.{v} (Fin n) => L ⟨k.down.succ⟩))
      biprod.inl (fun k => Sigma.ι (fun k : ULift.{v} (Fin n) => L ⟨k.down.succ⟩) ⟨k⟩ ≫ biprod.inr)
      j.down
  inv := biprod.desc (Sigma.ι L ⟨0⟩)
    (Sigma.desc fun k : ULift.{v} (Fin n) => Sigma.ι L ⟨k.down.succ⟩)
  hom_inv_id := by
    apply Sigma.hom_ext
    rintro ⟨j⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Sigma.ι_desc_assoc, Fin.cases_zero, biprod.inl_desc, Category.comp_id]
    · rw [Sigma.ι_desc_assoc, Fin.cases_succ, Category.assoc, biprod.inr_desc, Sigma.ι_desc, Category.comp_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Sigma.ι_desc, Fin.cases_zero, Category.comp_id]
    · rw [biprod.inr_desc_assoc, Category.comp_id]
      apply Sigma.hom_ext
      rintro ⟨k⟩
      rw [Sigma.ι_desc_assoc, Sigma.ι_desc, Fin.cases_succ]

private lemma krull_schmidt_fin [HasCoproducts.{v} (Mod K C)] :
    ∀ (n : ℕ) (L : ULift.{v} (Fin n) → Mod K C)
      (_hL : ∀ j, IsZero (L j) ∨ IsLocalRing (End (L j)))
      (P Q : Mod K C) (_e : (∐ L) ≅ P ⊞ Q),
      ∃ (k : ℕ) (R : ULift.{v} (Fin k) → Mod K C),
        Nonempty (P ≅ ∐ R) ∧ ∀ j, Indecomposable (R j) := by
  intro n
  induction n with
  | zero =>
    intro L _ P Q e
    have h0 : IsZero (∐ L) := by
      rw [IsZero.iff_id_eq_zero]
      apply Sigma.hom_ext
      intro j; exact j.down.elim0
    have hP0 : IsZero P := by
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 P = biprod.inl ≫ e.inv ≫ 𝟙 (∐ L) ≫ e.hom ≫ biprod.fst := by simp
        _ = 0 := by rw [(IsZero.iff_id_eq_zero _).mp h0]; simp
    refine ⟨0, fun j => j.down.elim0, ⟨?_⟩, fun j => j.down.elim0⟩
    have hcop0 : IsZero (∐ fun j : ULift.{v} (Fin 0) => (j.down.elim0 : Mod K C)) := by
      rw [IsZero.iff_id_eq_zero]
      apply Sigma.hom_ext
      intro j; exact j.down.elim0
    exact hP0.iso hcop0
  | succ n ih =>
    intro L hL P Q e
    let L0 : Mod K C := L ⟨0⟩
    let L' : ULift.{v} (Fin n) → Mod K C := fun j => L ⟨j.down.succ⟩
    let eSplit : (∐ L) ≅ L0 ⊞ (∐ L') := sigmaFinSuccIso L
    obtain ⟨P₁, P', Q₁, Q', eP, eQ, Φ, hcase, hinl, _, _⟩ :=
      exchange_one (hL ⟨0⟩) eSplit e
    have hrem : P' ⊞ Q' ≅ ∐ L' := cancel_same_inl eSplit Φ hinl
    obtain ⟨k, R, ⟨eR⟩, hR⟩ := ih L' (fun j => hL ⟨j.down.succ⟩) P' Q' hrem.symm
    rcases hcase with ⟨hP10, _⟩ | ⟨⟨hP1L0⟩, _⟩ | ⟨hP10, _⟩
    · have hPP' : P ≅ P' :=
        eP ≪≫
        { hom := biprod.snd, inv := biprod.inr
          hom_inv_id := by apply biprod.hom_ext'; exact hP10.eq_of_src _ _; simp
          inv_hom_id := by simp }
      exact ⟨k, R, ⟨hPP' ≪≫ eR⟩, hR⟩
    · rcases hL ⟨0⟩ with hL00 | hL0loc
      · have hP10 : IsZero P₁ := hL00.of_iso hP1L0
        have hPP' : P ≅ P' :=
          eP ≪≫
          { hom := biprod.snd, inv := biprod.inr
            hom_inv_id := by apply biprod.hom_ext'; exact hP10.eq_of_src _ _; simp
            inv_hom_id := by simp }
        exact ⟨k, R, ⟨hPP' ≪≫ eR⟩, hR⟩
      · have : IsLocalRing (End L0) := hL0loc
        have hind0 : Indecomposable L0 := indecomposable_of_isLocalRing_end
        let R' : ULift.{v} (Fin (k + 1)) → Mod K C := fun j =>
          Fin.cases L0 (fun m => R ⟨m⟩) j.down
        have hR' : ∀ j, Indecomposable (R' j) := by
          rintro ⟨j⟩
          refine Fin.cases hind0 (fun m => hR ⟨m⟩) j
        have hCombine : L0 ⊞ (∐ R) ≅ ∐ R' := (sigmaFinSuccIso R').symm
        exact ⟨k + 1, R', ⟨eP ≪≫ biprod.mapIso hP1L0 eR ≪≫ hCombine⟩, hR'⟩
    · have hPP' : P ≅ P' :=
        eP ≪≫
        { hom := biprod.snd, inv := biprod.inr
          hom_inv_id := by apply biprod.hom_ext'; exact hP10.eq_of_src _ _; simp
          inv_hom_id := by simp }
      exact ⟨k, R, ⟨hPP' ≪≫ eR⟩, hR⟩

private lemma exchange_fin [HasCoproducts.{v} (Mod K C)] :
    ∀ (n : ℕ) (L : ULift.{v} (Fin n) → Mod K C)
      (_hL : ∀ j, IsZero (L j) ∨ IsLocalRing (End (L j)))
      (M N P Q : Mod K C) (e₁ : M ≅ (∐ L) ⊞ N) (e₂ : M ≅ P ⊞ Q),
      ∃ (P₁ P' Q₁ Q' : Mod K C) (eP : P ≅ P₁ ⊞ P') (eQ : Q ≅ Q₁ ⊞ Q')
        (Φ : (∐ L) ⊞ (P' ⊞ Q') ≅ M),
        biprod.inl ≫ Φ.hom = biprod.inl ≫ e₁.inv ∧
        biprod.inl ≫ biprod.inr ≫ Φ.hom = biprod.inr ≫ eP.inv ≫ biprod.inl ≫ e₂.inv ∧
        biprod.inr ≫ biprod.inr ≫ Φ.hom = biprod.inr ≫ eQ.inv ≫ biprod.inr ≫ e₂.inv := by
  intro n
  induction n with
  | zero =>
    intro L _ M N P Q e₁ e₂
    have h0 : IsZero (∐ L) := by
      rw [IsZero.iff_id_eq_zero]
      apply Sigma.hom_ext
      intro j; exact j.down.elim0
    let hPiso : P ≅ (0 : Mod K C) ⊞ P :=
      { hom := biprod.inr, inv := biprod.snd, hom_inv_id := by simp
        inv_hom_id := by apply biprod.hom_ext'; exact (isZero_zero _).eq_of_src _ _; simp }
    let hQiso : Q ≅ (0 : Mod K C) ⊞ Q :=
      { hom := biprod.inr, inv := biprod.snd, hom_inv_id := by simp
        inv_hom_id := by apply biprod.hom_ext'; exact (isZero_zero _).eq_of_src _ _; simp }
    let Φ : (∐ L) ⊞ (P ⊞ Q) ≅ M :=
      { hom := biprod.snd ≫ e₂.inv
        inv := e₂.hom ≫ biprod.inr
        hom_inv_id := by apply biprod.hom_ext'; exact h0.eq_of_src _ _; simp
        inv_hom_id := by simp }
    refine ⟨0, P, 0, Q, hPiso, hQiso, Φ, h0.eq_of_src _ _, by simp [Φ, hPiso], by simp [Φ, hQiso]⟩
  | succ n ih =>
    intro L hL M N P Q e₁ e₂
    let L0 : Mod K C := L ⟨0⟩
    let L' : ULift.{v} (Fin n) → Mod K C := fun j => L ⟨j.down.succ⟩
    let eSplit : (∐ L) ≅ L0 ⊞ (∐ L') := sigmaFinSuccIso L
    let eAssoc : (L0 ⊞ (∐ L')) ⊞ N ≅ L0 ⊞ ((∐ L') ⊞ N) :=
      { hom := biprod.desc (biprod.desc biprod.inl (biprod.inl ≫ biprod.inr)) (biprod.inr ≫ biprod.inr)
        inv := biprod.desc (biprod.inl ≫ biprod.inl) (biprod.desc (biprod.inr ≫ biprod.inl) biprod.inr)
        hom_inv_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext' <;> simp
          · simp
        inv_hom_id := by
          apply biprod.hom_ext'
          · simp
          · apply biprod.hom_ext' <;> simp }
    let e₁' : M ≅ L0 ⊞ ((∐ L') ⊞ N) := e₁ ≪≫ biprod.mapIso eSplit (Iso.refl N) ≪≫ eAssoc
    obtain ⟨Pa, P0, Qa, Q0, ePa, eQa, Φ0, _, hinl0, hP0, hQ0⟩ :=
      exchange_one (hL ⟨0⟩) e₁' e₂
    let M' := P0 ⊞ Q0
    let hM'iso : M' ≅ (∐ L') ⊞ N := cancel_same_inl e₁' Φ0 hinl0
    obtain ⟨Pb, P', Qb, Q', ePb, eQb, Φ1, hinl1, hP1, hQ1⟩ :=
      ih L' (fun j => hL ⟨j.down.succ⟩) M' N P0 Q0 hM'iso (Iso.refl M')
    let eP : P ≅ (Pa ⊞ Pb) ⊞ P' :=
      ePa ≪≫ biprod.mapIso (Iso.refl Pa) ePb ≪≫
        { hom := biprod.desc (biprod.inl ≫ biprod.inl) (biprod.desc (biprod.inr ≫ biprod.inl) biprod.inr)
          inv := biprod.desc (biprod.desc biprod.inl (biprod.inl ≫ biprod.inr)) (biprod.inr ≫ biprod.inr)
          hom_inv_id := by
            apply biprod.hom_ext'
            · simp
            · apply biprod.hom_ext' <;> simp
          inv_hom_id := by
            apply biprod.hom_ext'
            · apply biprod.hom_ext' <;> simp
            · simp }
    let eQ : Q ≅ (Qa ⊞ Qb) ⊞ Q' :=
      eQa ≪≫ biprod.mapIso (Iso.refl Qa) eQb ≪≫
        { hom := biprod.desc (biprod.inl ≫ biprod.inl) (biprod.desc (biprod.inr ≫ biprod.inl) biprod.inr)
          inv := biprod.desc (biprod.desc biprod.inl (biprod.inl ≫ biprod.inr)) (biprod.inr ≫ biprod.inr)
          hom_inv_id := by
            apply biprod.hom_ext'
            · simp
            · apply biprod.hom_ext' <;> simp
          inv_hom_id := by
            apply biprod.hom_ext'
            · apply biprod.hom_ext' <;> simp
            · simp }
    let t : (∐ L') ⟶ L0 := biprod.inl ≫ biprod.inr ≫ e₁'.inv ≫ Φ0.inv ≫ biprod.fst
    let S : L0 ⊞ ((∐ L') ⊞ (P' ⊞ Q')) ≅ L0 ⊞ ((∐ L') ⊞ (P' ⊞ Q')) :=
      { hom := biprod.desc biprod.inl
          (biprod.desc (t ≫ biprod.inl + biprod.inl ≫ biprod.inr) (biprod.inr ≫ biprod.inr))
        inv := biprod.desc biprod.inl
          (biprod.desc (-(t ≫ biprod.inl) + biprod.inl ≫ biprod.inr) (biprod.inr ≫ biprod.inr))
        hom_inv_id := by
          apply biprod.hom_ext'
          · simp
          · apply biprod.hom_ext' <;> simp
        inv_hom_id := by
          apply biprod.hom_ext'
          · simp
          · apply biprod.hom_ext' <;> simp }
    let Φ_step : L0 ⊞ ((∐ L') ⊞ (P' ⊞ Q')) ≅ M :=
      S ≪≫ biprod.mapIso (Iso.refl L0) Φ1 ≪≫ Φ0
    let Φ_assoc : (L0 ⊞ (∐ L')) ⊞ (P' ⊞ Q') ≅ L0 ⊞ ((∐ L') ⊞ (P' ⊞ Q')) :=
      { hom := biprod.desc (biprod.desc biprod.inl (biprod.inl ≫ biprod.inr)) (biprod.inr ≫ biprod.inr)
        inv := biprod.desc (biprod.inl ≫ biprod.inl) (biprod.desc (biprod.inr ≫ biprod.inl) biprod.inr)
        hom_inv_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext' <;> simp
          · simp
        inv_hom_id := by
          apply biprod.hom_ext'
          · simp
          · apply biprod.hom_ext' <;> simp }
    let Φ : (∐ L) ⊞ (P' ⊞ Q') ≅ M :=
      biprod.mapIso eSplit (Iso.refl _) ≪≫ Φ_assoc ≪≫ Φ_step
    refine ⟨Pa ⊞ Pb, P', Qa ⊞ Qb, Q', eP, eQ, Φ, ?_, ?_, ?_⟩
    · apply Sigma.hom_ext
      rintro ⟨j⟩
      refine Fin.cases ?_ (fun k => ?_) j
      · have h0 : Sigma.ι L ⟨0⟩ ≫ biprod.inl ≫ Φ.hom = biprod.inl ≫ Φ0.hom := by
          dsimp only [Φ, Φ_assoc, Φ_step, S, eSplit, sigmaFinSuccIso, L0]
          simp only [Iso.trans_hom, biprod.mapIso_hom, biprod.inl_map_assoc, Sigma.ι_desc_assoc,
            Fin.cases_zero, biprod.inl_desc_assoc, Iso.refl_hom, Category.id_comp]
          rfl
        rw [h0, hinl0]
        dsimp only [e₁', eAssoc, eSplit, sigmaFinSuccIso, L0]
        simp only [Iso.trans_inv, biprod.mapIso_inv, biprod.inl_desc_assoc, biprod.inl_map_assoc,
          Iso.refl_inv, Category.assoc]
      · have hlhs : Sigma.ι L ⟨k.succ⟩ ≫ biprod.inl ≫ Φ.hom =
            Sigma.ι L' ⟨k⟩ ≫ (t ≫ biprod.inl ≫ Φ0.hom + (biprod.inl ≫ Φ1.hom) ≫ biprod.inr ≫ Φ0.hom) := by
          dsimp only [Φ, Φ_assoc, Φ_step, S, eSplit, sigmaFinSuccIso, L']
          simp only [Iso.trans_hom, biprod.mapIso_hom, biprod.inl_map_assoc, Sigma.ι_desc_assoc,
            Fin.cases_succ, biprod.inr_desc_assoc, biprod.inl_desc_assoc, Preadditive.add_comp,
            biprod.inr_map_assoc, Iso.refl_hom, Category.id_comp, Category.assoc]
          rfl
        rw [hlhs, hinl1]
        have hmid : t ≫ biprod.inl ≫ Φ0.hom + (biprod.inl ≫ hM'iso.inv) ≫ biprod.inr ≫ Φ0.hom =
            biprod.inl ≫ biprod.inr ≫ e₁'.inv := by
          dsimp only [t, hM'iso, cancel_same_inl]
          have htot : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (L0 ⊞ M') := biprod.total
          calc biprod.inl ≫ biprod.inr ≫ e₁'.inv ≫ Φ0.inv ≫ biprod.fst ≫ biprod.inl ≫ Φ0.hom +
                (biprod.inl ≫ biprod.inr ≫ e₁'.inv ≫ Φ0.inv ≫ biprod.snd) ≫ biprod.inr ≫ Φ0.hom
              = biprod.inl ≫ biprod.inr ≫ e₁'.inv ≫ Φ0.inv ≫
                  (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ Φ0.hom := by
                simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
            _ = biprod.inl ≫ biprod.inr ≫ e₁'.inv := by
                rw [htot, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
        rw [hmid]
        dsimp only [e₁', eAssoc, eSplit, sigmaFinSuccIso, L']
        simp only [Iso.trans_inv, biprod.mapIso_inv, biprod.inr_desc_assoc, biprod.inl_desc_assoc,
          biprod.inl_map_assoc, Sigma.ι_desc_assoc, Iso.refl_inv, Category.assoc]
    · calc biprod.inl ≫ biprod.inr ≫ Φ.hom
          = (biprod.inl ≫ biprod.inr ≫ Φ1.hom) ≫ biprod.inr ≫ Φ0.hom := by
            dsimp only [Φ, Φ_assoc, Φ_step, S]
            simp only [Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom, biprod.inr_map_assoc,
              biprod.inr_desc_assoc, Category.id_comp, Category.assoc]
            rfl
        _ = (biprod.inr ≫ ePb.inv ≫ biprod.inl) ≫ biprod.inr ≫ Φ0.hom := by
            rw [hP1]; simp only [Iso.refl_inv]; dsimp only [M']; rw [Category.comp_id]
        _ = biprod.inr ≫ ePb.inv ≫ (biprod.inl ≫ biprod.inr ≫ Φ0.hom) := by
            simp only [Category.assoc]
        _ = biprod.inr ≫ ePb.inv ≫ biprod.inr ≫ ePa.inv ≫ biprod.inl ≫ e₂.inv := by
            rw [hP0]
        _ = biprod.inr ≫ eP.inv ≫ biprod.inl ≫ e₂.inv := by
            simp [eP]
    · calc biprod.inr ≫ biprod.inr ≫ Φ.hom
          = (biprod.inr ≫ biprod.inr ≫ Φ1.hom) ≫ biprod.inr ≫ Φ0.hom := by
            dsimp only [Φ, Φ_assoc, Φ_step, S]
            simp only [Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom, biprod.inr_map_assoc,
              biprod.inr_desc_assoc, Category.id_comp, Category.assoc]
            rfl
        _ = (biprod.inr ≫ eQb.inv ≫ biprod.inr) ≫ biprod.inr ≫ Φ0.hom := by
            rw [hQ1]; simp only [Iso.refl_inv]; dsimp only [M']; rw [Category.comp_id]
        _ = biprod.inr ≫ eQb.inv ≫ (biprod.inr ≫ biprod.inr ≫ Φ0.hom) := by
            simp only [Category.assoc]
        _ = biprod.inr ≫ eQb.inv ≫ biprod.inr ≫ eQa.inv ≫ biprod.inr ≫ e₂.inv := by
            rw [hQ0]
        _ = biprod.inr ≫ eQ.inv ≫ biprod.inr ≫ e₂.inv := by
            simp [eQ]

private lemma finite_extraction [HasCoproducts.{v} (Mod K C)]
    {n : ℕ} (L : ULift.{v} (Fin n) → Mod K C)
    (hL : ∀ j, IsZero (L j) ∨ IsLocalRing (End (L j)))
    {M N P Q : Mod K C} (e₁ : M ≅ (∐ L) ⊞ N) (e₂ : M ≅ P ⊞ Q) :
    ∃ (P₁ P' Q' : Mod K C) (eP : P ≅ P₁ ⊞ P'),
      Nonempty (N ≅ P' ⊞ Q') ∧
      (∃ (k : ℕ) (R : ULift.{v} (Fin k) → Mod K C),
        Nonempty (P₁ ≅ ∐ R) ∧ ∀ j, Indecomposable (R j)) ∧
      (∀ (Z : Mod K C) (u : Z ⟶ P) (v : Z ⟶ ∐ L),
        u ≫ biprod.inl ≫ e₂.inv = v ≫ biprod.inl ≫ e₁.inv →
        u ≫ eP.hom ≫ biprod.snd = 0) := by
  obtain ⟨P₁₀, P', Q₁₀, Q', eP0, eQ0, Φ, hinl, hP', hQ'⟩ := exchange_fin n L hL M N P Q e₁ e₂
  let ιP : P ⟶ M := biprod.inl ≫ e₂.inv
  let pP : M ⟶ P := e₂.hom ≫ biprod.fst
  let ιP' : P' ⟶ P := biprod.inr ≫ eP0.inv
  let r : P ⟶ P' := ιP ≫ Φ.inv ≫ biprod.snd ≫ biprod.fst
  have hιP'r : ιP' ≫ r = 𝟙 P' := by
    calc ιP' ≫ r = (biprod.inr ≫ eP0.inv ≫ biprod.inl ≫ e₂.inv) ≫ Φ.inv ≫ biprod.snd ≫ biprod.fst := by
          simp only [ιP', r, ιP, Category.assoc]
      _ = (biprod.inl ≫ biprod.inr ≫ Φ.hom) ≫ Φ.inv ≫ biprod.snd ≫ biprod.fst := by rw [← hP']
      _ = 𝟙 P' := by simp
  let er : P ⟶ P := r ≫ ιP'
  have her : er ≫ er = er := by
    calc er ≫ er = r ≫ (ιP' ≫ r) ≫ ιP' := by simp only [er, Category.assoc]
      _ = er := by rw [hιP'r, Category.id_comp]
  obtain ⟨eSplit, hK1, hK2, hKe1, hKe2⟩ := split_idempotent er her
  let P₁ := kernel er
  let hK1iso : kernel (𝟙 P - er) ≅ P' :=
    { hom := kernel.ι (𝟙 P - er) ≫ r
      inv := ιP' ≫ eSplit.hom ≫ biprod.fst
      hom_inv_id := by
        rw [← cancel_mono (kernel.ι (𝟙 P - er)), Category.id_comp]
        have hcond : kernel.ι (𝟙 P - er) ≫ er = kernel.ι (𝟙 P - er) := by
          have hc := kernel.condition (𝟙 P - er)
          rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hc
          exact hc.symm
        calc (kernel.ι (𝟙 P - er) ≫ r) ≫ (ιP' ≫ eSplit.hom ≫ biprod.fst) ≫ kernel.ι (𝟙 P - er)
            = kernel.ι (𝟙 P - er) ≫ (r ≫ ιP') ≫ (eSplit.hom ≫ biprod.fst ≫ kernel.ι (𝟙 P - er)) := by
              simp only [Category.assoc]
          _ = kernel.ι (𝟙 P - er) ≫ (er ≫ er) := by rw [hKe1]
          _ = kernel.ι (𝟙 P - er) := by rw [her, hcond]
      inv_hom_id := by
        calc (ιP' ≫ eSplit.hom ≫ biprod.fst) ≫ kernel.ι (𝟙 P - er) ≫ r
            = ιP' ≫ (eSplit.hom ≫ biprod.fst ≫ kernel.ι (𝟙 P - er)) ≫ r := by
              simp only [Category.assoc]
          _ = (ιP' ≫ r) ≫ (ιP' ≫ r) := by rw [hKe1]; simp only [er, Category.assoc]
          _ = 𝟙 P' := by rw [hιP'r, Category.id_comp] }
  let eSwap : kernel (𝟙 P - er) ⊞ P₁ ≅ P₁ ⊞ kernel (𝟙 P - er) :=
    { hom := biprod.desc biprod.inr biprod.inl
      inv := biprod.desc biprod.inr biprod.inl
      hom_inv_id := by apply biprod.hom_ext' <;> simp
      inv_hom_id := by apply biprod.hom_ext' <;> simp }
  let eP : P ≅ P₁ ⊞ P' := eSplit ≪≫ eSwap ≪≫ biprod.mapIso (Iso.refl P₁) hK1iso
  have heRem : N ≅ P' ⊞ Q' := (cancel_same_inl e₁ Φ hinl).symm
  -- Show P₁ is a retract (hence direct summand) of ∐ L
  let α : P₁ ⟶ ∐ L := kernel.ι er ≫ ιP ≫ Φ.inv ≫ biprod.fst
  have hβ_cond : (biprod.inl ≫ Φ.hom ≫ pP ≫ (𝟙 P - er)) ≫ er = 0 := by
    rw [Category.assoc, Category.assoc, Category.assoc, Preadditive.sub_comp, Category.id_comp, her,
      sub_self, comp_zero, comp_zero, comp_zero]
  let β : (∐ L) ⟶ P₁ := kernel.lift er (biprod.inl ≫ Φ.hom ≫ pP ≫ (𝟙 P - er)) hβ_cond
  have hαβ : α ≫ β = 𝟙 P₁ := by
    rw [← cancel_mono (kernel.ι er), Category.assoc, kernel.lift_ι, Category.id_comp]
    have hP1_r : kernel.ι er ≫ r = 0 := by
      have : kernel.ι er ≫ er ≫ r = 0 := by rw [← Category.assoc, kernel.condition, zero_comp]
      simpa [er, Category.assoc, hιP'r] using this
    have h1 : kernel.ι er ≫ ιP ≫ Φ.inv ≫ (biprod.snd ≫ biprod.fst ≫ biprod.inl ≫ biprod.inr) ≫ Φ.hom ≫ pP = 0 := by
      have hr0 : kernel.ι er ≫ ιP ≫ Φ.inv ≫ biprod.snd ≫ biprod.fst = 0 := by
        simpa [r, Category.assoc] using hP1_r
      calc kernel.ι er ≫ ιP ≫ Φ.inv ≫ (biprod.snd ≫ biprod.fst ≫ biprod.inl ≫ biprod.inr) ≫ Φ.hom ≫ pP
          = (kernel.ι er ≫ ιP ≫ Φ.inv ≫ biprod.snd ≫ biprod.fst) ≫ biprod.inl ≫ biprod.inr ≫ Φ.hom ≫ pP := by
            simp only [Category.assoc]
        _ = 0 := by rw [hr0]; simp
    have h2 : kernel.ι er ≫ ιP ≫ Φ.inv ≫ (biprod.snd ≫ biprod.snd ≫ biprod.inr ≫ biprod.inr) ≫ Φ.hom ≫ pP = 0 := by
      have hQpP : biprod.inr ≫ biprod.inr ≫ Φ.hom ≫ pP = 0 := by
        calc biprod.inr ≫ biprod.inr ≫ Φ.hom ≫ pP
            = (biprod.inr ≫ biprod.inr ≫ Φ.hom) ≫ pP := by simp only [Category.assoc]
          _ = biprod.inr ≫ eQ0.inv ≫ (biprod.inr ≫ e₂.inv ≫ pP) := by rw [hQ']; simp only [Category.assoc]
          _ = 0 := by simp [pP]
      calc kernel.ι er ≫ ιP ≫ Φ.inv ≫ (biprod.snd ≫ biprod.snd ≫ biprod.inr ≫ biprod.inr) ≫ Φ.hom ≫ pP
          = kernel.ι er ≫ ιP ≫ Φ.inv ≫ biprod.snd ≫ biprod.snd ≫ (biprod.inr ≫ biprod.inr ≫ Φ.hom ≫ pP) := by
            simp only [Category.assoc]
        _ = 0 := by rw [hQpP]; simp
    have htot1 : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 ((∐ L) ⊞ (P' ⊞ Q')) := biprod.total
    have htot2 : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (P' ⊞ Q') := biprod.total
    have hmid : kernel.ι er ≫ ιP ≫ Φ.inv ≫ (biprod.fst ≫ biprod.inl) ≫ Φ.hom ≫ pP = kernel.ι er := by
      have hfull : kernel.ι er ≫ ιP ≫ Φ.inv ≫
          (biprod.fst ≫ biprod.inl +
            biprod.snd ≫ biprod.fst ≫ biprod.inl ≫ biprod.inr +
            biprod.snd ≫ biprod.snd ≫ biprod.inr ≫ biprod.inr) ≫ Φ.hom ≫ pP = kernel.ι er := by
        have hsum : biprod.fst ≫ biprod.inl +
            biprod.snd ≫ biprod.fst ≫ biprod.inl ≫ biprod.inr +
            biprod.snd ≫ biprod.snd ≫ biprod.inr ≫ biprod.inr = 𝟙 ((∐ L) ⊞ (P' ⊞ Q')) := by
          calc biprod.fst ≫ biprod.inl +
                biprod.snd ≫ biprod.fst ≫ biprod.inl ≫ biprod.inr +
                biprod.snd ≫ biprod.snd ≫ biprod.inr ≫ biprod.inr
              = biprod.fst ≫ biprod.inl +
                biprod.snd ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ biprod.inr := by
                simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, add_assoc]
            _ = biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr := by rw [htot2, Category.id_comp]
            _ = 𝟙 _ := htot1
        rw [hsum, Category.id_comp, Iso.inv_hom_id_assoc]
        simp [ιP, pP]
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc] at hfull h1 h2 ⊢
      rw [h1, h2, add_zero, add_zero] at hfull
      exact hfull
    calc α ≫ biprod.inl ≫ Φ.hom ≫ pP ≫ (𝟙 P - er)
        = (kernel.ι er ≫ ιP ≫ Φ.inv ≫ (biprod.fst ≫ biprod.inl) ≫ Φ.hom ≫ pP) ≫ (𝟙 P - er) := by
          dsimp only [α]; simp only [Category.assoc]
      _ = kernel.ι er ≫ (𝟙 P - er) := by rw [hmid]
      _ = kernel.ι er := by rw [Preadditive.comp_sub, Category.comp_id, kernel.condition, sub_zero]
  let eL : (∐ L) ⟶ (∐ L) := β ≫ α
  have heL : eL ≫ eL = eL := by
    calc eL ≫ eL = β ≫ (α ≫ β) ≫ α := by simp only [eL, Category.assoc]
      _ = eL := by rw [hαβ, Category.id_comp]
  obtain ⟨eLsplit, _, _, hLe1, _⟩ := split_idempotent eL heL
  have hP1isoL : P₁ ≅ kernel (𝟙 (∐ L) - eL) :=
    { hom := α ≫ eLsplit.hom ≫ biprod.fst
      inv := kernel.ι (𝟙 (∐ L) - eL) ≫ β
      hom_inv_id := by
        calc (α ≫ eLsplit.hom ≫ biprod.fst) ≫ kernel.ι (𝟙 (∐ L) - eL) ≫ β
            = α ≫ (eLsplit.hom ≫ biprod.fst ≫ kernel.ι (𝟙 (∐ L) - eL)) ≫ β := by
              simp only [Category.assoc]
          _ = (α ≫ β) ≫ (α ≫ β) := by rw [hLe1]; simp only [eL, Category.assoc]
          _ = 𝟙 P₁ := by rw [hαβ, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono (kernel.ι (𝟙 (∐ L) - eL)), Category.id_comp]
        have hcond : kernel.ι (𝟙 (∐ L) - eL) ≫ eL = kernel.ι (𝟙 (∐ L) - eL) := by
          have hc := kernel.condition (𝟙 (∐ L) - eL)
          rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hc
          exact hc.symm
        calc (kernel.ι (𝟙 (∐ L) - eL) ≫ β) ≫ (α ≫ eLsplit.hom ≫ biprod.fst) ≫ kernel.ι (𝟙 (∐ L) - eL)
            = kernel.ι (𝟙 (∐ L) - eL) ≫ eL ≫ (eLsplit.hom ≫ biprod.fst ≫ kernel.ι (𝟙 (∐ L) - eL)) := by
              simp only [eL, Category.assoc]
          _ = kernel.ι (𝟙 (∐ L) - eL) := by rw [hLe1, ← Category.assoc, hcond, hcond] }
  have hks := krull_schmidt_fin n L hL P₁ (kernel eL)
    (eLsplit ≪≫ biprod.mapIso hP1isoL.symm (Iso.refl (kernel eL)))
  refine ⟨P₁, P', Q', eP, ⟨heRem⟩, hks, ?_⟩
  intro Z u v huv
  have hur : u ≫ r = 0 := by
    calc u ≫ r = (u ≫ biprod.inl ≫ e₂.inv) ≫ Φ.inv ≫ biprod.snd ≫ biprod.fst := by
          dsimp only [r, ιP]; simp only [Category.assoc]
      _ = v ≫ (biprod.inl ≫ e₁.inv) ≫ Φ.inv ≫ biprod.snd ≫ biprod.fst := by
          rw [huv]; simp only [Category.assoc]
      _ = v ≫ (biprod.inl ≫ Φ.hom) ≫ Φ.inv ≫ biprod.snd ≫ biprod.fst := by rw [← hinl]
      _ = 0 := by simp
  have hSwapSnd : eSwap.hom ≫ biprod.snd = biprod.fst := by
    apply biprod.hom_ext' <;> simp [eSwap]
  calc u ≫ eP.hom ≫ biprod.snd
      = u ≫ eSplit.hom ≫ (eSwap.hom ≫ biprod.snd) ≫ hK1iso.hom := by
        dsimp only [eP]
        simp only [Iso.trans_hom, biprod.mapIso_hom, biprod.map_snd, Category.assoc]
    _ = u ≫ (eSplit.hom ≫ biprod.fst ≫ kernel.ι (𝟙 P - er)) ≫ r := by
        rw [hSwapSnd]; dsimp only [hK1iso]; simp only [Category.assoc]
        rfl
    _ = (u ≫ r) ≫ ιP' ≫ r := by rw [hKe1]; dsimp only [er]; simp only [Category.assoc]
    _ = 0 := by rw [hur, zero_comp]

/-! ### Part 4: Flattening coproducts, bijective-app iso, & countable direct summand decomposition -/

private noncomputable def sigmaSigmaIso [HasCoproducts.{v} (Mod K C)]
    {A : Type v} {B : A → Type v} (F : (a : A) → B a → Mod K C) :
    (∐ fun a : A => ∐ fun b : B a => F a b) ≅ ∐ fun p : Σ a : A, B a => F p.1 p.2 where
  hom := Sigma.desc fun a => Sigma.desc fun b => Sigma.ι (fun p : Σ a : A, B a => F p.1 p.2) ⟨a, b⟩
  inv := Sigma.desc fun p => Sigma.ι (fun b : B p.1 => F p.1 b) p.2 ≫
    Sigma.ι (fun a : A => ∐ fun b : B a => F a b) p.1
  hom_inv_id := by
    apply Sigma.hom_ext; intro a
    apply Sigma.hom_ext; intro b
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Sigma.ι_desc, Category.comp_id]
  inv_hom_id := by
    apply Sigma.hom_ext; rintro ⟨a, b⟩
    rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, Sigma.ι_desc, Category.comp_id]

private lemma isIso_of_bijective_app {F G : Mod K C} (α : F ⟶ G)
    (hbij : ∀ X : C, Function.Bijective (α.app X)) : IsIso α := by
  have : ∀ X : C, IsIso (α.app X) := fun X => by
    let e := LinearEquiv.ofBijective (α.app X).hom (hbij X)
    have hiso : α.app X = (e.toModuleIso).hom := by
      apply ModuleCat.hom_ext; rfl
    rw [hiso]
    infer_instance
  exact NatIso.isIso_of_isIso_app α

private lemma isCompactObj_zero [HasCoproducts.{v} (Mod K C)] :
    IsCompactObj (0 : Mod K C) := by
  intro A Q f
  refine ⟨∅, 0, ?_⟩
  exact (isZero_zero _).eq_of_src _ _

private lemma finset_card_iso [HasCoproducts.{v} (Mod K C)]
    {A : Type v} (Q : A → Mod K C) (S : Finset A) :
    ∃ (L : ULift.{v} (Fin S.card) → Mod K C),
      Nonempty ((∐ fun s : (S : Set A) => Q s.val) ≅ ∐ L) ∧
      ∀ j, ∃ a : A, L j = Q a := by
  classical
  let eqv1 : (S : Set A) ≃ S := Equiv.refl _
  let eqv2 : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  let eqv : (S : Set A) ≃ ULift.{v} (Fin S.card) := (eqv1.trans eqv2).trans Equiv.ulift.symm
  let L : ULift.{v} (Fin S.card) → Mod K C := fun j => Q (eqv.symm j).val
  have heq : (fun s : (S : Set A) => L (eqv s)) = fun s : (S : Set A) => Q s.val := by
    funext s; simp [L]
  refine ⟨L, ⟨eqToIso (congrArg (fun f => ∐ f) heq.symm) ≪≫ sigmaEquivIso eqv L⟩,
    fun j => ⟨(eqv.symm j).val, rfl⟩⟩

private lemma evalCoproductIsoDirectSum_inv_apply [HasCoproducts.{v} (Mod K C)]
    (A : Type v) [DecidableEq A] (F : A → Mod K C) (X : C)
    [∀ (i : A) (x : ((F i).obj X : Type v)), Decidable (x ≠ 0)]
    (w : DirectSum A fun a => ((F a).obj X : Type v)) :
    (evalCoproductIsoDirectSum A F X).inv.hom w =
      ∑ a ∈ w.support, ((Sigma.ι F a).app X).hom (w a) := by
  conv_lhs => rw [← DirectSum.sum_support_of w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hι := congrArg (fun f => f ≫ (evalCoproductIsoDirectSum A F X).inv)
    (evalCoproductIsoDirectSum_ι A F X a)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hι
  have hval := congrArg (fun f => f.hom (w a)) hι.symm
  simpa [DirectSum.lof_eq_of] using hval

private lemma evalCoproduct_eq_sum [HasCoproducts.{v} (Mod K C)]
    (A : Type v) [DecidableEq A] (F : A → Mod K C) (X : C) (x : (∐ F).obj X) :
    ∃ (s : Finset A) (v : ∀ a : A, (F a).obj X),
      x = ∑ a ∈ s, ((Sigma.ι F a).app X).hom (v a) := by
  classical
  let e := evalCoproductIsoDirectSum A F X
  let w : DirectSum A fun a => ((F a).obj X : Type v) := e.hom.hom x
  refine ⟨w.support, fun a => w a, ?_⟩
  have hinv : e.inv.hom w = x := by
    have := congrArg (fun f => f.hom x) e.hom_inv_id
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at this
    exact this
  rw [← hinv]
  exact evalCoproductIsoDirectSum_inv_apply A F X w

private structure StepState [HasCoproducts.{v} (Mod K C)]
    (Q : ULift.{v} ℕ → Mod K C) (P R : Mod K C) (eM : (∐ Q) ≅ P ⊞ R) (k : ℕ) where
  Sk : Mod K C
  Pk : Mod K C
  Rk : Mod K C
  A : Set (ULift.{v} ℕ)
  eSplit : P ≅ Sk ⊞ Pk
  eRem : (∐ fun a : A => Q a.val) ≅ Pk ⊞ Rk
  habsorb : ∀ n : ℕ, n < k →
    ∃ g : Q ⟨n⟩ ⟶ Sk, Sigma.ι Q ⟨n⟩ ≫ eM.hom ≫ biprod.fst = g ≫ biprod.inl ≫ eSplit.inv

private noncomputable def stepBase [HasCoproducts.{v} (Mod K C)]
    (Q : ULift.{v} ℕ → Mod K C) (P R : Mod K C) (eM : (∐ Q) ≅ P ⊞ R) :
    StepState Q P R eM 0 where
  Sk := 0
  Pk := P
  Rk := R
  A := Set.univ
  eSplit :=
    { hom := biprod.inr
      inv := biprod.snd
      hom_inv_id := by simp
      inv_hom_id := by
        apply biprod.hom_ext'
        · exact (isZero_zero _).eq_of_src _ _
        · simp }
  eRem := (sigmaEquivIso (Equiv.Set.univ (ULift.{v} ℕ)) Q) ≪≫ eM
  habsorb _ hn := (Nat.not_lt_zero _ hn).elim

private structure StepTransition [HasCoproducts.{v} (Mod K C)]
    {Q : ULift.{v} ℕ → Mod K C} {P R : Mod K C} {eM : (∐ Q) ≅ P ⊞ R} {k : ℕ}
    (st : StepState Q P R eM k) where
  Pnew : Mod K C
  hPnew : ∃ (m : ℕ) (S : ULift.{v} (Fin m) → Mod K C),
    Nonempty (Pnew ≅ ∐ S) ∧ ∀ t, Indecomposable (S t)
  next : StepState Q P R eM (k + 1)
  hSk : next.Sk = (st.Sk ⊞ Pnew)
  hinl : biprod.inl ≫ eqToHom hSk.symm ≫ biprod.inl ≫ next.eSplit.inv = biprod.inl ≫ st.eSplit.inv

private noncomputable def stepNext [HasCoproducts.{v} (Mod K C)]
    {Q : ULift.{v} ℕ → Mod K C}
    (hcomp : ∀ n, IsCompactObj (Q n))
    (hloc : ∀ n, IsZero (Q n) ∨ IsLocalRing (End (Q n)))
    {P R : Mod K C} {eM : (∐ Q) ≅ P ⊞ R} {k : ℕ}
    (st : StepState Q P R eM k) :
    StepTransition st := by
  classical
  let uk : Q ⟨k⟩ ⟶ P := Sigma.ι Q ⟨k⟩ ≫ eM.hom ≫ biprod.fst
  let vk : Q ⟨k⟩ ⟶ st.Pk := uk ≫ st.eSplit.hom ≫ biprod.snd
  let wk : Q ⟨k⟩ ⟶ ∐ fun a : st.A => Q a.val := vk ≫ biprod.inl ≫ st.eRem.inv
  have hexS := hcomp ⟨k⟩ st.A (fun a => Q a.val) wk
  let S : Finset st.A := hexS.choose
  let gS : Q ⟨k⟩ ⟶ ∐ fun s : S => Q s.val.val := hexS.choose_spec.choose
  have hgS : wk = gS ≫ Sigma.desc fun s : S => Sigma.ι (fun a : st.A => Q a.val) s.val :=
    hexS.choose_spec.choose_spec
  let Sset : Set st.A := (S : Set st.A)
  let spS := sigmaSplitIso (fun a : st.A => Q a.val) Sset
  have hcard := finset_card_iso (fun a : st.A => Q a.val) S
  let L : ULift.{v} (Fin S.card) → Mod K C := hcard.choose
  let eSL : (∐ fun s : Sset => Q s.val.val) ≅ ∐ L := Classical.choice hcard.choose_spec.1
  have hLloc : ∀ j, IsZero (L j) ∨ IsLocalRing (End (L j)) := fun j => by
    obtain ⟨a, ha⟩ := hcard.choose_spec.2 j
    change IsZero (hcard.choose j) ∨ IsLocalRing (End (hcard.choose j))
    exact ha.symm ▸ hloc a.val
  let e1 : (∐ fun a : st.A => Q a.val) ≅ (∐ L) ⊞ (∐ fun a : (Ssetᶜ : Set st.A) => Q a.val.val) :=
    spS ≪≫ biprod.mapIso eSL (Iso.refl _)
  have hex := finite_extraction L hLloc e1 st.eRem
  let Pnew : Mod K C := hex.choose
  let Pk' : Mod K C := hex.choose_spec.choose
  let Rk' : Mod K C := hex.choose_spec.choose_spec.choose
  let ePk : st.Pk ≅ Pnew ⊞ Pk' := hex.choose_spec.choose_spec.choose_spec.choose
  let eRem0 : (∐ fun a : (Ssetᶜ : Set st.A) => Q a.val.val) ≅ Pk' ⊞ Rk' :=
    Classical.choice hex.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hPnew_dec := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have habs_new := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  let A' : Set (ULift.{v} ℕ) := { x : ULift.{v} ℕ | ∃ h : x ∈ st.A, (⟨x, h⟩ : st.A) ∉ Sset }
  let eqvA : (Ssetᶜ : Set st.A) ≃ A' :=
    { toFun := fun s => ⟨s.val.val, s.val.prop, s.prop⟩
      invFun := fun x => ⟨⟨x.val, x.prop.1⟩, x.prop.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eRem' : (∐ fun a : A' => Q a.val) ≅ Pk' ⊞ Rk' :=
    (sigmaEquivIso eqvA (fun a : A' => Q a.val)).symm ≪≫ eRem0
  let eAssocP : (st.Sk ⊞ (Pnew ⊞ Pk')) ≅ (st.Sk ⊞ Pnew) ⊞ Pk' :=
    { hom := biprod.desc (biprod.inl ≫ biprod.inl) (biprod.desc (biprod.inr ≫ biprod.inl) biprod.inr)
      inv := biprod.desc (biprod.desc biprod.inl (biprod.inl ≫ biprod.inr)) (biprod.inr ≫ biprod.inr)
      hom_inv_id := by
        apply biprod.hom_ext'
        · simp
        · apply biprod.hom_ext' <;> simp
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext' <;> simp
        · simp }
  let eSplit' : P ≅ (st.Sk ⊞ Pnew) ⊞ Pk' :=
    st.eSplit ≪≫ biprod.mapIso (Iso.refl st.Sk) ePk ≪≫ eAssocP
  have hvk_zero : vk ≫ ePk.hom ≫ biprod.snd = 0 := by
    let vL : Q ⟨k⟩ ⟶ ∐ L :=
      gS ≫ Sigma.desc (fun s : S => Sigma.ι (fun t : Sset => Q t.val.val) ⟨s.val, s.prop⟩) ≫ eSL.hom
    apply habs_new (Q ⟨k⟩) vk vL
    change wk = vL ≫ biprod.inl ≫ e1.inv
    rw [hgS]
    dsimp only [vL, e1, spS, sigmaSplitIso]
    simp only [Iso.trans_inv, biprod.mapIso_inv, biprod.inl_map_assoc, Iso.hom_inv_id_assoc,
      biprod.inl_desc, Category.assoc]
    congr 1
    apply Sigma.hom_ext
    rintro ⟨a, ha⟩
    simp
  have habsorb' : ∀ n : ℕ, n < k + 1 →
      ∃ g : Q ⟨n⟩ ⟶ st.Sk ⊞ Pnew,
        Sigma.ι Q ⟨n⟩ ≫ eM.hom ≫ biprod.fst = g ≫ biprod.inl ≫ eSplit'.inv := by
    intro n hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | hnk
    · obtain ⟨g0, hg0⟩ := st.habsorb n hlt
      refine ⟨g0 ≫ biprod.inl, ?_⟩
      rw [hg0]
      dsimp only [eSplit', eAssocP]
      simp only [Iso.trans_inv, biprod.mapIso_inv, biprod.inl_desc_assoc, Iso.refl_inv,
        biprod.inl_map_assoc, Category.id_comp, Category.assoc]
    · subst hnk
      let g1 : Q ⟨n⟩ ⟶ st.Sk := uk ≫ st.eSplit.hom ≫ biprod.fst
      let g2 : Q ⟨n⟩ ⟶ Pnew := vk ≫ ePk.hom ≫ biprod.fst
      refine ⟨biprod.lift g1 g2, ?_⟩
      have htotP : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (st.Sk ⊞ st.Pk) := biprod.total
      have htotPk : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (Pnew ⊞ Pk') := biprod.total
      have hvk_eq : vk = g2 ≫ biprod.inl ≫ ePk.inv := by
        calc vk = vk ≫ ePk.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ ePk.inv := by
              rw [htotPk, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
          _ = g2 ≫ biprod.inl ≫ ePk.inv + (vk ≫ ePk.hom ≫ biprod.snd) ≫ biprod.inr ≫ ePk.inv := by
              dsimp only [g2]; simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
          _ = g2 ≫ biprod.inl ≫ ePk.inv := by rw [hvk_zero, zero_comp, add_zero]
      have huk_eq : uk = g1 ≫ biprod.inl ≫ st.eSplit.inv +
          g2 ≫ biprod.inl ≫ ePk.inv ≫ biprod.inr ≫ st.eSplit.inv := by
        calc uk = uk ≫ st.eSplit.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ st.eSplit.inv := by
              rw [htotP, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
          _ = g1 ≫ biprod.inl ≫ st.eSplit.inv + vk ≫ biprod.inr ≫ st.eSplit.inv := by
              dsimp only [g1, vk]; simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
          _ = g1 ≫ biprod.inl ≫ st.eSplit.inv + g2 ≫ biprod.inl ≫ ePk.inv ≫ biprod.inr ≫ st.eSplit.inv := by
              rw [hvk_eq]; simp only [Category.assoc]
      change uk = biprod.lift g1 g2 ≫ biprod.inl ≫ eSplit'.inv
      rw [huk_eq]
      dsimp only [eSplit', eAssocP]
      simp only [Iso.trans_inv, biprod.mapIso_inv, biprod.inl_desc_assoc, biprod.lift_desc_assoc,
        biprod.inl_map_assoc, biprod.inr_map_assoc, Iso.refl_inv, Category.id_comp, Category.assoc,
        Preadditive.add_comp]
  exact
    { Pnew := Pnew
      hPnew := hPnew_dec
      next := ⟨st.Sk ⊞ Pnew, Pk', Rk', A', eSplit', eRem', habsorb'⟩
      hSk := rfl
      hinl := by
        dsimp only [eSplit', eAssocP]
        simp only [eqToHom_refl, Category.id_comp, Iso.trans_inv, biprod.mapIso_inv,
          biprod.inl_desc_assoc, biprod.inl_map_assoc, Iso.refl_inv, Category.id_comp, Category.assoc] }

private lemma countable_summand_decomp [HasCoproducts.{v} (Mod K C)]
    (Q : ULift.{v} ℕ → Mod K C)
    (hcomp : ∀ n, IsCompactObj (Q n))
    (hloc : ∀ n, IsZero (Q n) ∨ IsLocalRing (End (Q n)))
    (P R : Mod K C) (eM : (∐ Q) ≅ P ⊞ R) :
    HasIndecomposableDecomposition K C P := by
  classical
  -- Build the sequence of states st k and transitions tr k
  let st : (k : ℕ) → StepState Q P R eM k :=
    Nat.rec (stepBase Q P R eM) (fun _ s => (stepNext hcomp hloc s).next)
  let tr : (k : ℕ) → StepTransition (st k) := fun k => stepNext hcomp hloc (st k)
  let Piece : ULift.{v} ℕ → Mod K C := fun k => (tr k.down).Pnew
  let incl : ∀ k : ULift.{v} ℕ, Piece k ⟶ P := fun k =>
    biprod.inr ≫ eqToHom (tr k.down).hSk.symm ≫ biprod.inl ≫ (st (k.down + 1)).eSplit.inv
  -- Build prefix isos: ePrefix k : (∐ fun i : {n : ULift ℕ // n.down < k} => Piece i.val) ≅ (st k).Sk
  let PreObj (k : ℕ) : Mod K C := ∐ fun i : { n : ULift.{v} ℕ // n.down < k } => Piece i.val
  let incPre (k : ℕ) : PreObj k ⟶ ∐ Piece :=
    Sigma.desc fun i => Sigma.ι Piece i.val
  have hPre : ∀ k : ℕ, ∃ e : PreObj k ≅ (st k).Sk,
      e.hom ≫ biprod.inl ≫ (st k).eSplit.inv = incPre k ≫ Sigma.desc incl := by
    intro k
    induction k with
    | zero =>
      have h0 : IsZero (PreObj 0) := by
        rw [IsZero.iff_id_eq_zero]; apply Sigma.hom_ext; intro i; exact (Nat.not_lt_zero _ i.prop).elim
      let e0 : PreObj 0 ≅ (st 0).Sk :=
        { hom := 0
          inv := 0
          hom_inv_id := h0.eq_of_src _ _
          inv_hom_id := (isZero_zero _).eq_of_src _ _ }
      refine ⟨e0, ?_⟩
      exact h0.eq_of_src _ _
    | succ k ih =>
      obtain ⟨ek, hek⟩ := ih
      let eStep : PreObj (k + 1) ≅ PreObj k ⊞ Piece ⟨k⟩ :=
        { hom := Sigma.desc fun i =>
            if h : i.val.down < k then
              Sigma.ι (fun j : { n : ULift.{v} ℕ // n.down < k } => Piece j.val) ⟨i.val, h⟩ ≫ biprod.inl
            else
              eqToHom (by
                have hk : i.val = ⟨k⟩ := by
                  ext; exact le_antisymm (Nat.lt_succ_iff.mp i.prop) (Nat.not_lt.mp h)
                rw [hk]) ≫ biprod.inr
          inv := biprod.desc
            (Sigma.desc fun j =>
              Sigma.ι (fun i : { n : ULift.{v} ℕ // n.down < k + 1 } => Piece i.val)
                ⟨j.val, Nat.lt_succ_of_lt j.prop⟩)
            (Sigma.ι (fun i : { n : ULift.{v} ℕ // n.down < k + 1 } => Piece i.val)
              ⟨⟨k⟩, Nat.lt_succ_self k⟩)
          hom_inv_id := by
            apply Sigma.hom_ext
            rintro ⟨⟨n⟩, hn⟩
            rw [Sigma.ι_desc_assoc, Category.comp_id]
            by_cases h : n < k
            · rw [dif_pos h, Category.assoc, biprod.inl_desc, Sigma.ι_desc]
            · rw [dif_neg h, Category.assoc, biprod.inr_desc]
              have hnk : n = k := le_antisymm (Nat.lt_succ_iff.mp hn) (Nat.not_lt.mp h)
              subst hnk
              simp
          inv_hom_id := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc, Category.comp_id]
              apply Sigma.hom_ext
              rintro ⟨⟨n⟩, hn⟩
              rw [Sigma.ι_desc_assoc, Sigma.ι_desc, dif_pos hn]
            · rw [biprod.inr_desc_assoc, Sigma.ι_desc, dif_neg (Nat.lt_irrefl k), Category.comp_id]
              simp }
      let ek1 : PreObj (k + 1) ≅ (st (k + 1)).Sk :=
        eStep ≪≫ biprod.mapIso ek (Iso.refl (Piece ⟨k⟩)) ≪≫ eqToIso (tr k).hSk.symm
      refine ⟨ek1, ?_⟩
      apply Sigma.hom_ext
      rintro ⟨⟨n⟩, hn⟩
      rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
      change Sigma.ι _ ⟨⟨n⟩, hn⟩ ≫ (eStep.hom ≫ biprod.map ek.hom (𝟙 (Piece ⟨k⟩)) ≫
          eqToHom (tr k).hSk.symm) ≫ biprod.inl ≫ (st (k + 1)).eSplit.inv = incl ⟨n⟩
      by_cases h : n < k
      · have h1 : Sigma.ι (fun i : { n : ULift.{v} ℕ // n.down < k + 1 } => Piece i.val) ⟨⟨n⟩, hn⟩ ≫
            eStep.hom = Sigma.ι (fun j : { n : ULift.{v} ℕ // n.down < k } => Piece j.val) ⟨⟨n⟩, h⟩ ≫
            biprod.inl := by
          dsimp only [eStep]; rw [Sigma.ι_desc, dif_pos h]
        calc Sigma.ι _ ⟨⟨n⟩, hn⟩ ≫ (eStep.hom ≫ biprod.map ek.hom (𝟙 (Piece ⟨k⟩)) ≫
              eqToHom (tr k).hSk.symm) ≫ biprod.inl ≫ (st (k + 1)).eSplit.inv
            = Sigma.ι (fun j : { n : ULift.{v} ℕ // n.down < k } => Piece j.val) ⟨⟨n⟩, h⟩ ≫
              ek.hom ≫ biprod.inl ≫ eqToHom (tr k).hSk.symm ≫ biprod.inl ≫ (st (k + 1)).eSplit.inv := by
              simp only [Category.assoc]
              rw [← Category.assoc _ eStep.hom, h1]
              simp only [Category.assoc, biprod.inl_map_assoc]
              rfl
          _ = Sigma.ι (fun j : { n : ULift.{v} ℕ // n.down < k } => Piece j.val) ⟨⟨n⟩, h⟩ ≫
              (ek.hom ≫ biprod.inl ≫ (st k).eSplit.inv) := by
              rw [(tr k).hinl]
          _ = incl ⟨n⟩ := by
              rw [hek]; dsimp only [incPre]; rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
      · have hnk : n = k := le_antisymm (Nat.lt_succ_iff.mp hn) (Nat.not_lt.mp h)
        subst hnk
        have h1 : Sigma.ι (fun i : { m : ULift.{v} ℕ // m.down < n + 1 } => Piece i.val) ⟨⟨n⟩, hn⟩ ≫
            eStep.hom = biprod.inr := by
          dsimp only [eStep]; rw [Sigma.ι_desc, dif_neg h]; simp
        calc Sigma.ι _ ⟨⟨n⟩, hn⟩ ≫ (eStep.hom ≫ biprod.map ek.hom (𝟙 (Piece ⟨n⟩)) ≫
              eqToHom (tr n).hSk.symm) ≫ biprod.inl ≫ (st (n + 1)).eSplit.inv
            = biprod.inr ≫ eqToHom (tr n).hSk.symm ≫ biprod.inl ≫ (st (n + 1)).eSplit.inv := by
              simp only [Category.assoc]
              rw [← Category.assoc _ eStep.hom, h1]
              simp only [biprod.inr_map_assoc, Category.id_comp]
              rfl
          _ = incl ⟨n⟩ := rfl
  let Θ : (∐ Piece) ⟶ P := Sigma.desc incl
  have hΘ_iso : IsIso Θ := by
    apply isIso_of_bijective_app
    intro X
    constructor
    · -- Injectivity of Θ.app X
      intro x₁ x₂ hxeq
      let eD := evalCoproductIsoDirectSum (ULift.{v} ℕ) Piece X
      have hdiff : (Θ.app X).hom (x₁ - x₂) = 0 := by rw [map_sub, hxeq, sub_self]
      let w : DirectSum (ULift.{v} ℕ) (fun n => ((Piece n).obj X : Type v)) := eD.hom.hom (x₁ - x₂)
      have hw_eq : eD.inv.hom w = x₁ - x₂ := by
        have := congrArg (fun f => f.hom (x₁ - x₂)) eD.hom_inv_id
        simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at this
        exact this
      let k : ℕ := w.support.sup (fun n => n.down) + 1
      have hk_lt : ∀ n ∈ w.support, n.down < k := fun n hn =>
        Nat.lt_succ_of_le (Finset.le_sup (f := fun m : ULift.{v} ℕ => m.down) hn)
      let z : (PreObj k).obj X :=
        ∑ n ∈ w.support.attach,
          ((Sigma.ι (fun i : { m : ULift.{v} ℕ // m.down < k } => Piece i.val)
            ⟨n.val, hk_lt n.val n.prop⟩).app X).hom (w n.val)
      have hz_inc : ((incPre k).app X).hom z = x₁ - x₂ := by
        rw [← hw_eq, evalCoproductIsoDirectSum_inv_apply]
        dsimp only [z]
        rw [map_sum]
        have hterm : ∀ n : { a // a ∈ w.support },
            ((incPre k).app X).hom
              (((Sigma.ι (fun i : { m : ULift.{v} ℕ // m.down < k } => Piece i.val)
                ⟨n.val, hk_lt n.val n.prop⟩).app X).hom (w n.val)) =
            ((Sigma.ι Piece n.val).app X).hom (w n.val) := fun n => by
          have hcomp_i : Sigma.ι (fun i : { m : ULift.{v} ℕ // m.down < k } => Piece i.val)
              ⟨n.val, hk_lt n.val n.prop⟩ ≫ incPre k = Sigma.ι Piece n.val := by
            dsimp only [incPre]; rw [Sigma.ι_desc]
          have := congrArg (fun f => (f.app X).hom (w n.val)) hcomp_i
          simpa only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] using this
        simp only [hterm]
        exact Finset.sum_attach w.support (fun a => ((Sigma.ι Piece a).app X).hom (w a))
      obtain ⟨ek, hek⟩ := hPre k
      have hleft : (incPre k ≫ Θ) ≫ (st k).eSplit.hom ≫ biprod.fst ≫ ek.inv = 𝟙 (PreObj k) := by
        change (incPre k ≫ Sigma.desc incl) ≫ _ = _
        rw [← hek]
        simp
      have hz0 : z = 0 := by
        have h1 := congrArg (fun f => (f.app X).hom z) hleft
        have h2 : ((incPre k ≫ Θ).app X).hom z = 0 := by
          change (Θ.app X).hom (((incPre k).app X).hom z) = 0
          rw [hz_inc, hdiff]
        have h3 : (((incPre k ≫ Θ) ≫ (st k).eSplit.hom ≫ biprod.fst ≫ ek.inv).app X).hom z = 0 := by
          change (((st k).eSplit.hom ≫ biprod.fst ≫ ek.inv).app X).hom (((incPre k ≫ Θ).app X).hom z) = 0
          rw [h2, map_zero]
        rw [h3] at h1
        simpa using h1.symm
      rw [hz0, map_zero] at hz_inc
      exact sub_eq_zero.mp hz_inc.symm
    · -- Surjectivity of Θ.app X
      intro y
      let x : (∐ Q).obj X := ((biprod.inl ≫ eM.inv).app X).hom y
      obtain ⟨s, v, hv⟩ := evalCoproduct_eq_sum (ULift.{v} ℕ) Q X x
      have hy_eq : y = ∑ n ∈ s, ((Sigma.ι Q n ≫ eM.hom ≫ biprod.fst).app X).hom (v n) := by
        have h1 : ((eM.hom ≫ biprod.fst).app X).hom x = y := by
          have hcomp_id : (biprod.inl ≫ eM.inv) ≫ (eM.hom ≫ biprod.fst) = 𝟙 P := by simp
          have := congrArg (fun f => (f.app X).hom y) hcomp_id
          simpa only [x, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
            NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply] using this
        rw [← h1, hv, map_sum]
        rfl
      have hmem : y ∈ LinearMap.range (Θ.app X).hom := by
        rw [hy_eq]
        refine Submodule.sum_mem _ fun n _ => ?_
        obtain ⟨g, hg⟩ := (st (n.down + 1)).habsorb n.down (Nat.lt_succ_self n.down)
        obtain ⟨ek, hek⟩ := hPre (n.down + 1)
        have hfac : Sigma.ι Q n ≫ eM.hom ≫ biprod.fst =
            (g ≫ ek.inv ≫ incPre (n.down + 1)) ≫ Θ := by
          calc Sigma.ι Q n ≫ eM.hom ≫ biprod.fst
              = g ≫ biprod.inl ≫ (st (n.down + 1)).eSplit.inv := hg
            _ = g ≫ ek.inv ≫ (ek.hom ≫ biprod.inl ≫ (st (n.down + 1)).eSplit.inv) := by
                simp only [Iso.inv_hom_id_assoc]
            _ = (g ≫ ek.inv ≫ incPre (n.down + 1)) ≫ Θ := by
                rw [hek]; simp only [Θ, Category.assoc]
        refine ⟨((g ≫ ek.inv ≫ incPre (n.down + 1)).app X).hom (v n), ?_⟩
        have := congrArg (fun f => (f.app X).hom (v n)) hfac.symm
        simpa using this
      exact hmem
  -- Flatten each Piece k into its finite coproduct of indecomposables via sigmaSigmaIso
  have hPiece_dec : ∀ k : ULift.{v} ℕ, ∃ (m : ℕ) (S : ULift.{v} (Fin m) → Mod K C),
      Nonempty (Piece k ≅ ∐ S) ∧ ∀ t, Indecomposable (S t) := fun k => (tr k.down).hPnew
  let m : ULift.{v} ℕ → ℕ := fun k => (hPiece_dec k).choose
  let S : (k : ULift.{v} ℕ) → ULift.{v} (Fin (m k)) → Mod K C := fun k => (hPiece_dec k).choose_spec.choose
  let ePiece : ∀ k : ULift.{v} ℕ, Piece k ≅ ∐ (S k) := fun k =>
    Classical.choice (hPiece_dec k).choose_spec.choose_spec.1
  have hS_ind : ∀ k t, Indecomposable (S k t) := fun k =>
    (hPiece_dec k).choose_spec.choose_spec.2
  let J : Type v := Σ k : ULift.{v} ℕ, ULift.{v} (Fin (m k))
  let F : J → Mod K C := fun p => S p.1 p.2
  let eCop : (∐ Piece) ≅ (∐ fun k : ULift.{v} ℕ => ∐ S k) :=
    { hom := Sigma.desc fun k => (ePiece k).hom ≫ Sigma.ι (fun k => ∐ S k) k
      inv := Sigma.desc fun k => (ePiece k).inv ≫ Sigma.ι Piece k
      hom_inv_id := by
        apply Sigma.hom_ext; intro k
        rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply Sigma.hom_ext; intro k
        rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, Iso.inv_hom_id_assoc, Category.comp_id] }
  let eP : P ≅ ∐ F := (asIso Θ).symm ≪≫ eCop ≪≫ sigmaSigmaIso S
  exact ⟨J, F, ⟨eP⟩, fun p => hS_ind p.1 p.2⟩

/-! ### Part 5: Kaplansky well-order reduction & Main Theorem -/

private lemma countable_set_summand_decomp [HasCoproducts.{v} (Mod K C)]
    {A : Type v} (Q : A → Mod K C)
    (hcomp : ∀ a, IsCompactObj (Q a))
    (hloc : ∀ a, IsZero (Q a) ∨ IsLocalRing (End (Q a)))
    (D : Set A) (hD : D.Countable)
    (K0 R0 : Mod K C) (eMD : (∐ fun d : D => Q d.val) ≅ K0 ⊞ R0) :
    HasIndecomposableDecomposition K C K0 := by
  classical
  have : Countable D := Set.countable_coe_iff.mpr hD
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat D
  let Q' : ULift.{v} ℕ → Mod K C := fun n =>
    if h : ∃ d : D, f d = n.down then Q h.choose.val else 0
  have hcomp' : ∀ n, IsCompactObj (Q' n) := fun n => by
    dsimp only [Q']
    split_ifs with h
    · exact hcomp h.choose.val
    · exact isCompactObj_zero
  have hloc' : ∀ n, IsZero (Q' n) ∨ IsLocalRing (End (Q' n)) := fun n => by
    by_cases h : ∃ d : D, f d = n.down
    · have hq : Q' n = Q h.choose.val := by dsimp only [Q']; rw [dif_pos h]
      exact hq.symm ▸ hloc h.choose.val
    · have hq : Q' n = 0 := by dsimp only [Q']; rw [dif_neg h]
      exact hq.symm ▸ Or.inl (isZero_zero _)
  have hSigma_eq : ∀ (n₁ n₂ : ULift.{v} ℕ) (h : n₁ = n₂),
      eqToHom (congrArg Q' h) ≫ Sigma.ι Q' n₂ = Sigma.ι Q' n₁ := by
    rintro _ _ rfl; simp
  have hSigma_d : ∀ (d₁ d₂ : D) (h : d₁ = d₂),
      eqToHom (by rw [h]) ≫ Sigma.ι (fun d : D => Q d.val) d₂ = Sigma.ι (fun d : D => Q d.val) d₁ := by
    rintro _ _ rfl; simp
  let ePad : (∐ Q') ≅ (∐ fun d : D => Q d.val) :=
    { hom := Sigma.desc fun n =>
        if h : ∃ d : D, f d = n.down then
          eqToHom (by dsimp only [Q']; rw [dif_pos h]) ≫ Sigma.ι (fun d : D => Q d.val) h.choose
        else 0
      inv := Sigma.desc fun d =>
        eqToHom (by
          have h : ∃ d' : D, f d' = f d := ⟨d, rfl⟩
          have hch : h.choose = d := hf h.choose_spec
          dsimp only [Q']; rw [dif_pos h, hch]) ≫ Sigma.ι Q' ⟨f d⟩
      hom_inv_id := by
        apply Sigma.hom_ext
        intro n
        rw [Sigma.ι_desc_assoc, Category.comp_id]
        by_cases h : ∃ d : D, f d = n.down
        · rw [dif_pos h, Category.assoc, Sigma.ι_desc, ← Category.assoc, eqToHom_trans]
          have heq : n = ⟨f h.choose⟩ := by ext; exact h.choose_spec.symm
          exact hSigma_eq n ⟨f h.choose⟩ heq
        · rw [dif_neg h, zero_comp]
          have hQ0 : Q' n = 0 := by dsimp only [Q']; rw [dif_neg h]
          have hz : IsZero (Q' n) := hQ0.symm ▸ isZero_zero _
          exact hz.eq_of_src _ _
      inv_hom_id := by
        apply Sigma.hom_ext
        intro d
        rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, Category.comp_id]
        split_ifs with h
        · have hch : d = h.choose := (hf h.choose_spec).symm
          rw [← Category.assoc, eqToHom_trans]
          exact hSigma_d d h.choose hch
        · exact (h ⟨d, rfl⟩).elim }
  exact countable_summand_decomp Q' hcomp' hloc' K0 R0 (ePad ≪≫ eMD)

private noncomputable def subIncl [HasCoproducts.{v} (Mod K C)]
    {A : Type v} (Q : A → Mod K C) (B : Set A) :
    (∐ fun b : B => Q b.val) ⟶ ∐ Q :=
  Sigma.desc fun b => Sigma.ι Q b.val

private noncomputable def subSubsetIncl [HasCoproducts.{v} (Mod K C)]
    {A : Type v} (Q : A → Mod K C) {B₁ B₂ : Set A} (h : B₁ ⊆ B₂) :
    (∐ fun b : B₁ => Q b.val) ⟶ (∐ fun b : B₂ => Q b.val) :=
  Sigma.desc fun b => Sigma.ι (fun c : B₂ => Q c.val) ⟨b.val, h b.prop⟩

private noncomputable def subProj [HasCoproducts.{v} (Mod K C)]
    {A : Type v} (Q : A → Mod K C) (B : Set A) :
    (∐ Q) ⟶ ∐ fun b : B => Q b.val := by
  classical
  exact Sigma.desc fun a => if h : a ∈ B then Sigma.ι (fun b : B => Q b.val) ⟨a, h⟩ else 0

private lemma subIncl_subProj [HasCoproducts.{v} (Mod K C)]
    {A : Type v} (Q : A → Mod K C) (B : Set A) :
    subIncl Q B ≫ subProj Q B = 𝟙 (∐ fun b : B => Q b.val) := by
  classical
  apply Sigma.hom_ext; rintro ⟨a, ha⟩
  dsimp only [subIncl, subProj]
  rw [Sigma.ι_desc_assoc, Sigma.ι_desc, dif_pos ha, Category.comp_id]

private lemma subIncl_subProj_disjoint [HasCoproducts.{v} (Mod K C)]
    {A : Type v} (Q : A → Mod K C) {B₁ B₂ : Set A} (hdisj : Disjoint B₁ B₂) :
    subIncl Q B₁ ≫ subProj Q B₂ = 0 := by
  classical
  apply Sigma.hom_ext; rintro ⟨a, ha⟩
  dsimp only [subIncl, subProj]
  rw [Sigma.ι_desc_assoc, Sigma.ι_desc, dif_neg (Set.disjoint_left.mp hdisj ha), comp_zero]

private noncomputable def subIdem [HasCoproducts.{v} (Mod K C)]
    {A : Type v} (Q : A → Mod K C) (e : (∐ Q) ⟶ (∐ Q)) (B : Set A) :
    (∐ fun b : B => Q b.val) ⟶ (∐ fun b : B => Q b.val) :=
  subIncl Q B ≫ e ≫ subProj Q B

private lemma subIdem_idem [HasCoproducts.{v} (Mod K C)]
    {A : Type v} (Q : A → Mod K C) {e : (∐ Q) ⟶ (∐ Q)} (he : e ≫ e = e)
    {B : Set A} (hinv : subIncl Q B ≫ e = subIdem Q e B ≫ subIncl Q B) :
    subIdem Q e B ≫ subIdem Q e B = subIdem Q e B := by
  calc subIdem Q e B ≫ subIdem Q e B
      = (subIdem Q e B ≫ subIncl Q B) ≫ e ≫ subProj Q B := by
        dsimp only [subIdem]; simp only [Category.assoc]
    _ = (subIncl Q B ≫ e) ≫ e ≫ subProj Q B := by rw [← hinv]
    _ = subIncl Q B ≫ (e ≫ e) ≫ subProj Q B := by simp only [Category.assoc]
    _ = subIdem Q e B := by rw [he]; rfl

private lemma block_idem_decomp {M₁ M₂ M_D : Mod K C}
    {i12 : M₁ ⟶ M₂} {p21 : M₂ ⟶ M₁} {iD : M_D ⟶ M₂} {pD : M₂ ⟶ M_D}
    {e1 : M₁ ⟶ M₁} {e2 : M₂ ⟶ M₂} {w : kernel (𝟙 M₂ - e2) ⟶ M₂}
    (hw : w ≫ e2 = w) (hsplit : p21 ≫ i12 + pD ≫ iD = 𝟙 M₂) (hi12_eB : i12 ≫ e2 = e1 ≫ i12) :
    w = (w ≫ p21 ≫ e1) ≫ i12 + (w ≫ pD) ≫ iD ≫ e2 := by
  calc w = w ≫ e2 := hw.symm
    _ = w ≫ (p21 ≫ i12 + pD ≫ iD) ≫ e2 := by rw [hsplit, Category.id_comp]
    _ = w ≫ p21 ≫ (i12 ≫ e2) + (w ≫ pD) ≫ iD ≫ e2 := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    _ = (w ≫ p21 ≫ e1) ≫ i12 + (w ≫ pD) ≫ iD ≫ e2 := by
        rw [hi12_eB]; simp only [Category.assoc]

private lemma block_idem_step {M₁ M₂ M_D M P : Mod K C}
    (i12 : M₁ ⟶ M₂) (p21 : M₂ ⟶ M₁) (iD : M_D ⟶ M₂) (pD : M₂ ⟶ M_D)
    (e1 : M₁ ⟶ M₁) (e2 : M₂ ⟶ M₂) (e : M ⟶ M)
    (ι₁ : M₁ ⟶ M) (ι₂ : M₂ ⟶ M) (ιD : M_D ⟶ M) (πD : M ⟶ M_D)
    (ιP : P ⟶ M) (pP : M ⟶ P)
    (he : pP ≫ ιP = e) (he_pP : e ≫ pP = pP)
    (heB₁ : e1 ≫ e1 = e1) (heB₂ : e2 ≫ e2 = e2)
    (hinv₂ : ι₂ ≫ e = e2 ≫ ι₂)
    (hiD_ι : iD ≫ ι₂ = ιD) (hi12_ι : i12 ≫ ι₂ = ι₁)
    (hpD : ι₂ ≫ πD = pD) (hi12_pD : i12 ≫ pD = 0)
    (hsplit : p21 ≫ i12 + pD ≫ iD = 𝟙 M₂) (hi12_eB : i12 ≫ e2 = e1 ≫ i12) :
    let eD := iD ≫ e2 ≫ pD
    let Ka := kernel (𝟙 M_D - eD)
    let jK : Ka ⟶ P := kernel.ι (𝟙 M_D - eD) ≫ ιD ≫ pP
    eD ≫ eD = eD ∧
    jK ≫ ιP = kernel.ι (𝟙 M_D - eD) ≫ iD ≫ e2 ≫ ι₂ ∧
    jK ≫ ιP ≫ πD = kernel.ι (𝟙 M_D - eD) ∧
    (∃ (u1 : kernel (𝟙 M₂ - e2) ⟶ kernel (𝟙 M₁ - e1))
       (u2 : kernel (𝟙 M₂ - e2) ⟶ Ka),
      kernel.ι (𝟙 M₂ - e2) ≫ ι₂ ≫ pP =
        u1 ≫ kernel.ι (𝟙 M₁ - e1) ≫ ι₁ ≫ pP + u2 ≫ jK) := by
  intro eD Ka jK
  have heB_pD : e2 ≫ pD = pD ≫ eD := by
    calc e2 ≫ pD
        = (p21 ≫ i12 + pD ≫ iD) ≫ e2 ≫ pD := by rw [hsplit, Category.id_comp]
      _ = p21 ≫ (i12 ≫ e2) ≫ pD + pD ≫ eD := by
          dsimp only [eD]; simp only [Preadditive.add_comp, Category.assoc]
      _ = p21 ≫ e1 ≫ (i12 ≫ pD) + pD ≫ eD := by rw [hi12_eB]; simp only [Category.assoc]
      _ = pD ≫ eD := by rw [hi12_pD, comp_zero, comp_zero, zero_add]
  have heD_idem : eD ≫ eD = eD := by
    calc eD ≫ eD = iD ≫ e2 ≫ (pD ≫ eD) := by dsimp only [eD]; simp only [Category.assoc]
      _ = iD ≫ (e2 ≫ e2) ≫ pD := by rw [← heB_pD]; simp only [Category.assoc]
      _ = eD := by rw [heB₂]
  have hjK_in : jK ≫ ιP = kernel.ι (𝟙 M_D - eD) ≫ iD ≫ e2 ≫ ι₂ := by
    calc jK ≫ ιP = kernel.ι (𝟙 M_D - eD) ≫ ιD ≫ (pP ≫ ιP) := by
          dsimp only [jK]; simp only [Category.assoc]
      _ = kernel.ι (𝟙 M_D - eD) ≫ iD ≫ (ι₂ ≫ e) := by rw [he, ← hiD_ι]; simp only [Category.assoc]
      _ = kernel.ι (𝟙 M_D - eD) ≫ iD ≫ e2 ≫ ι₂ := by rw [hinv₂]
  have hjK_proj : jK ≫ ιP ≫ πD = kernel.ι (𝟙 M_D - eD) := by
    have hcond : kernel.ι (𝟙 M_D - eD) ≫ eD = kernel.ι (𝟙 M_D - eD) := by
      have hc := kernel.condition (𝟙 M_D - eD)
      rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hc
      exact hc.symm
    calc jK ≫ ιP ≫ πD = (jK ≫ ιP) ≫ πD := (Category.assoc _ _ _).symm
      _ = kernel.ι (𝟙 M_D - eD) ≫ iD ≫ e2 ≫ (ι₂ ≫ πD) := by rw [hjK_in]; simp only [Category.assoc]
      _ = kernel.ι (𝟙 M_D - eD) ≫ eD := by rw [hpD]
      _ = kernel.ι (𝟙 M_D - eD) := hcond
  refine ⟨heD_idem, hjK_in, hjK_proj, ?_⟩
  let w := kernel.ι (𝟙 M₂ - e2)
  have hw : w ≫ e2 = w := by
    have hc := kernel.condition (𝟙 M₂ - e2)
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hc
    exact hc.symm
  have h1_cond : (w ≫ p21 ≫ e1) ≫ (𝟙 M₁ - e1) = 0 := by
    rw [Category.assoc, Category.assoc, Preadditive.comp_sub, Category.comp_id,
      heB₁, sub_self, comp_zero, comp_zero]
  have h2_cond : (w ≫ pD) ≫ (𝟙 M_D - eD) = 0 := by
    calc (w ≫ pD) ≫ (𝟙 M_D - eD)
        = w ≫ pD - w ≫ (pD ≫ eD) := by rw [Preadditive.comp_sub, Category.comp_id, Category.assoc]
      _ = w ≫ pD - (w ≫ e2) ≫ pD := by rw [← heB_pD, Category.assoc]
      _ = 0 := by rw [hw, sub_self]
  let u1 := kernel.lift (𝟙 M₁ - e1) (w ≫ p21 ≫ e1) h1_cond
  let u2 := kernel.lift (𝟙 M_D - eD) (w ≫ pD) h2_cond
  refine ⟨u1, u2, ?_⟩
  have hw_decomp : w = (w ≫ p21 ≫ e1) ≫ i12 + (w ≫ pD) ≫ iD ≫ e2 :=
    block_idem_decomp hw hsplit hi12_eB
  calc w ≫ ι₂ ≫ pP
      = ((w ≫ p21 ≫ e1) ≫ i12 + (w ≫ pD) ≫ iD ≫ e2) ≫ ι₂ ≫ pP := by rw [← hw_decomp]
    _ = (w ≫ p21 ≫ e1) ≫ (i12 ≫ ι₂) ≫ pP + (w ≫ pD) ≫ iD ≫ (e2 ≫ ι₂) ≫ pP := by
        simp only [Preadditive.add_comp, Category.assoc]
    _ = (w ≫ p21 ≫ e1) ≫ ι₁ ≫ pP + (w ≫ pD) ≫ (iD ≫ ι₂) ≫ (e ≫ pP) := by
        rw [hi12_ι, ← hinv₂]; simp only [Category.assoc]
    _ = (w ≫ p21 ≫ e1) ≫ ι₁ ≫ pP + (w ≫ pD) ≫ ιD ≫ pP := by rw [hiD_ι, he_pP]
    _ = u1 ≫ kernel.ι (𝟙 M₁ - e1) ≫ ι₁ ≫ pP + u2 ≫ jK := by
        dsimp only [jK, u1, u2]
        rw [kernel.lift_ι_assoc, kernel.lift_ι_assoc]

private lemma subIdem_diff_step [HasCoproducts.{v} (Mod K C)]
    {A : Type v} (Q : A → Mod K C) {P R : Mod K C} (eM : (∐ Q) ≅ P ⊞ R)
    {B₁ B₂ : Set A} (h12 : B₁ ⊆ B₂)
    (hinv₁ : subIncl Q B₁ ≫ (eM.hom ≫ biprod.fst ≫ biprod.inl ≫ eM.inv) =
      subIdem Q (eM.hom ≫ biprod.fst ≫ biprod.inl ≫ eM.inv) B₁ ≫ subIncl Q B₁)
    (hinv₂ : subIncl Q B₂ ≫ (eM.hom ≫ biprod.fst ≫ biprod.inl ≫ eM.inv) =
      subIdem Q (eM.hom ≫ biprod.fst ≫ biprod.inl ≫ eM.inv) B₂ ≫ subIncl Q B₂) :
    let e := eM.hom ≫ biprod.fst ≫ biprod.inl ≫ eM.inv
    let D := B₂ \ B₁
    let iD : (∐ fun d : D => Q d.val) ⟶ (∐ fun b : B₂ => Q b.val) :=
      subSubsetIncl Q (fun _ hd => hd.1)
    let pD : (∐ fun b : B₂ => Q b.val) ⟶ (∐ fun d : D => Q d.val) :=
      subIncl Q B₂ ≫ subProj Q D
    let eD := iD ≫ subIdem Q e B₂ ≫ pD
    let Ka := kernel (𝟙 (∐ fun d : D => Q d.val) - eD)
    let jK : Ka ⟶ P := kernel.ι (𝟙 _ - eD) ≫ subIncl Q D ≫ eM.hom ≫ biprod.fst
    eD ≫ eD = eD ∧
    jK ≫ biprod.inl ≫ eM.inv = kernel.ι (𝟙 _ - eD) ≫ iD ≫ subIdem Q e B₂ ≫ subIncl Q B₂ ∧
    jK ≫ biprod.inl ≫ eM.inv ≫ subProj Q D = kernel.ι (𝟙 _ - eD) ∧
    (∃ (u1 : kernel (𝟙 _ - subIdem Q e B₂) ⟶ kernel (𝟙 _ - subIdem Q e B₁))
       (u2 : kernel (𝟙 _ - subIdem Q e B₂) ⟶ Ka),
      kernel.ι (𝟙 _ - subIdem Q e B₂) ≫ subIncl Q B₂ ≫ eM.hom ≫ biprod.fst =
        u1 ≫ kernel.ι (𝟙 _ - subIdem Q e B₁) ≫ subIncl Q B₁ ≫ eM.hom ≫ biprod.fst +
        u2 ≫ jK) := by
  classical
  intro e D iD pD eD Ka jK
  have he : e ≫ e = e := by
    dsimp only [e]; simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst_assoc]
  have he_pP : e ≫ eM.hom ≫ biprod.fst = eM.hom ≫ biprod.fst := by
    dsimp only [e]; simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst, Category.comp_id]
  have heB₁ : subIdem Q e B₁ ≫ subIdem Q e B₁ = subIdem Q e B₁ := subIdem_idem Q he hinv₁
  have heB₂ : subIdem Q e B₂ ≫ subIdem Q e B₂ = subIdem Q e B₂ := subIdem_idem Q he hinv₂
  let i12 : (∐ fun b : B₁ => Q b.val) ⟶ (∐ fun b : B₂ => Q b.val) :=
    Sigma.desc fun b => Sigma.ι (fun c : B₂ => Q c.val) ⟨b.val, h12 b.prop⟩
  let p21 : (∐ fun b : B₂ => Q b.val) ⟶ (∐ fun b : B₁ => Q b.val) :=
    subIncl Q B₂ ≫ subProj Q B₁
  have hiD_ι : iD ≫ subIncl Q B₂ = subIncl Q D := by
    apply Sigma.hom_ext; rintro ⟨d, hd⟩; dsimp only [iD, subSubsetIncl, subIncl]; rw [Sigma.ι_desc_assoc, Sigma.ι_desc, Sigma.ι_desc]
  have hi12_ι : i12 ≫ subIncl Q B₂ = subIncl Q B₁ := by
    apply Sigma.hom_ext; rintro ⟨b, hb⟩; dsimp only [i12, subIncl]; rw [Sigma.ι_desc_assoc, Sigma.ι_desc, Sigma.ι_desc]
  have hi12_pD : i12 ≫ pD = 0 := by
    dsimp only [pD]
    rw [← Category.assoc, hi12_ι]
    exact subIncl_subProj_disjoint Q (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1)
  have hsplit : p21 ≫ i12 + pD ≫ iD = 𝟙 (∐ fun b : B₂ => Q b.val) := by
    apply Sigma.hom_ext; rintro ⟨b, hb⟩
    rw [Preadditive.comp_add, Category.comp_id]
    dsimp only [p21, i12, pD, iD, subSubsetIncl, subIncl, subProj]
    by_cases h1 : b ∈ B₁
    · have h2 : b ∉ D := fun h => h.2 h1
      rw [← Category.assoc, Sigma.ι_desc_assoc, Sigma.ι_desc, dif_pos h1, Sigma.ι_desc,
        ← Category.assoc, Sigma.ι_desc_assoc, Sigma.ι_desc, dif_neg h2, zero_comp, add_zero]
    · have h2 : b ∈ D := ⟨hb, h1⟩
      rw [← Category.assoc, Sigma.ι_desc_assoc, Sigma.ι_desc, dif_neg h1, zero_comp,
        ← Category.assoc, Sigma.ι_desc_assoc, Sigma.ι_desc, dif_pos h2, Sigma.ι_desc, zero_add]
  have hi12_eB : i12 ≫ subIdem Q e B₂ = subIdem Q e B₁ ≫ i12 := by
    have hinv₁' : subIncl Q B₁ ≫ e = subIdem Q e B₁ ≫ subIncl Q B₁ := hinv₁
    have hinv₂' : subIncl Q B₂ ≫ e = subIdem Q e B₂ ≫ subIncl Q B₂ := hinv₂
    have h1 : (i12 ≫ subIdem Q e B₂) ≫ subIncl Q B₂ = (subIdem Q e B₁ ≫ i12) ≫ subIncl Q B₂ := by
      calc (i12 ≫ subIdem Q e B₂) ≫ subIncl Q B₂
          = i12 ≫ (subIdem Q e B₂ ≫ subIncl Q B₂) := Category.assoc _ _ _
        _ = i12 ≫ (subIncl Q B₂ ≫ e) := by rw [← hinv₂']
        _ = (i12 ≫ subIncl Q B₂) ≫ e := (Category.assoc _ _ _).symm
        _ = subIncl Q B₁ ≫ e := by rw [hi12_ι]
        _ = subIdem Q e B₁ ≫ subIncl Q B₁ := hinv₁'
        _ = (subIdem Q e B₁ ≫ i12) ≫ subIncl Q B₂ := by rw [← hi12_ι, Category.assoc]
    have h2 := congrArg (fun f => f ≫ subProj Q B₂) h1
    simpa only [Category.assoc, subIncl_subProj Q B₂, Category.comp_id] using h2
  have hres := block_idem_step i12 p21 iD pD (subIdem Q e B₁) (subIdem Q e B₂) e
    (subIncl Q B₁) (subIncl Q B₂) (subIncl Q D) (subProj Q D)
    (biprod.inl ≫ eM.inv) (eM.hom ≫ biprod.fst)
    (by dsimp only [e]; simp only [Category.assoc]) he_pP heB₁ heB₂ hinv₂ hiD_ι hi12_ι rfl hi12_pD hsplit hi12_eB
  refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
  dsimp only [jK]
  simpa only [Category.assoc] using hres.2.2.1

private lemma kaplansky_decomp [HasCoproducts.{v} (Mod K C)]
    {A : Type v} (Q : A → Mod K C)
    (hcomp : ∀ a, IsCompactObj (Q a))
    (hloc : ∀ a, IsZero (Q a) ∨ IsLocalRing (End (Q a)))
    (P R : Mod K C) (eM : (∐ Q) ≅ P ⊞ R) :
    HasIndecomposableDecomposition K C P := by
  classical
  let e : (∐ Q) ⟶ (∐ Q) := eM.hom ≫ biprod.fst ≫ biprod.inl ≫ eM.inv
  have he : e ≫ e = e := by
    dsimp only [e]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst_assoc]
  have he_pP : e ≫ eM.hom ≫ biprod.fst = eM.hom ≫ biprod.fst := by
    dsimp only [e]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst, Category.comp_id]
  have hstep_ex : ∀ a : A, ∃ (S : Finset A) (g : Q a ⟶ ∐ fun s : S => Q s.val),
      Sigma.ι Q a ≫ e = g ≫ Sigma.desc fun s => Sigma.ι Q s.val :=
    fun a => hcomp a A Q (Sigma.ι Q a ≫ e)
  let S0 : A → Finset A := fun a => (hstep_ex a).choose
  let g0 : ∀ a : A, Q a ⟶ ∐ fun s : S0 a => Q s.val := fun a => (hstep_ex a).choose_spec.choose
  have hg0 : ∀ a : A, Sigma.ι Q a ≫ e = g0 a ≫ Sigma.desc fun s : S0 a => Sigma.ι Q s.val :=
    fun a => (hstep_ex a).choose_spec.choose_spec
  let step : A → Finset A := fun a => insert a (S0 a)
  let clN : ℕ → Set A → Set A := fun n S =>
    Nat.rec S (fun _ T => ⋃ a ∈ T, (step a : Set A)) n
  let Cl : Set A → Set A := fun S => ⋃ n : ℕ, clN n S
  have hmem_Cl : ∀ a : A, a ∈ Cl {a} := fun a =>
    Set.mem_iUnion.mpr ⟨0, Set.mem_singleton a⟩
  have hCl_countable : ∀ a : A, (Cl {a}).Countable := fun a => by
    apply Set.countable_iUnion
    intro n
    induction n with
    | zero => exact Set.countable_singleton a
    | succ n ih => exact ih.biUnion fun b _ => (step b).countable_toSet
  have hCl_closed : ∀ (S : Set A) (a : A), a ∈ Cl S → (step a : Set A) ⊆ Cl S := by
    intro S a ha x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨n + 1, Set.mem_biUnion hn hx⟩
  have hinv_eB : ∀ B : Set A, (∀ a ∈ B, (step a : Set A) ⊆ B) →
      subIncl Q B ≫ e = subIdem Q e B ≫ subIncl Q B := by
    intro B hB
    apply Sigma.hom_ext
    rintro ⟨a, ha⟩
    have hιa : Sigma.ι (fun b : B => Q b.val) ⟨a, ha⟩ ≫ subIncl Q B = Sigma.ι Q a := by
      dsimp only [subIncl]; rw [Sigma.ι_desc]
    calc Sigma.ι (fun b : B => Q b.val) ⟨a, ha⟩ ≫ subIncl Q B ≫ e
        = Sigma.ι Q a ≫ e := by rw [← Category.assoc, hιa]
      _ = g0 a ≫ Sigma.desc fun s : S0 a => Sigma.ι Q s.val := hg0 a
      _ = g0 a ≫ (Sigma.desc fun s : S0 a => Sigma.ι Q s.val) ≫ subProj Q B ≫ subIncl Q B := by
          congr 1
          apply Sigma.hom_ext
          rintro ⟨s, hs⟩
          have hsB : s ∈ B := hB a ha (Finset.mem_insert_of_mem hs)
          dsimp only [subProj, subIncl]
          rw [Sigma.ι_desc, Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, dif_pos hsB, Sigma.ι_desc]
      _ = (Sigma.ι Q a ≫ e) ≫ subProj Q B ≫ subIncl Q B := by rw [← Category.assoc, ← hg0 a]
      _ = Sigma.ι (fun b : B => Q b.val) ⟨a, ha⟩ ≫ subIdem Q e B ≫ subIncl Q B := by
          rw [← hιa]; dsimp only [subIdem]; simp only [Category.assoc]
  let PB : (B : Set A) → Mod K C := fun B => kernel (𝟙 (∐ fun b : B => Q b.val) - subIdem Q e B)
  let jB : (B : Set A) → PB B ⟶ P := fun B =>
    kernel.ι (𝟙 _ - subIdem Q e B) ≫ subIncl Q B ≫ eM.hom ≫ biprod.fst
  have hiota_fac : ∀ (B : Set A), (∀ a ∈ B, (step a : Set A) ⊆ B) →
      ∀ a ∈ B, ∃ t : Q a ⟶ PB B, Sigma.ι Q a ≫ eM.hom ≫ biprod.fst = t ≫ jB B := by
    intro B hB a ha
    have heB := subIdem_idem Q he (hinv_eB B hB)
    have hcond : (Sigma.ι (fun b : B => Q b.val) ⟨a, ha⟩ ≫ subIdem Q e B) ≫ (𝟙 _ - subIdem Q e B) = 0 := by
      rw [Category.assoc, Preadditive.comp_sub, Category.comp_id, heB, sub_self, comp_zero]
    refine ⟨kernel.lift (𝟙 _ - subIdem Q e B) (Sigma.ι (fun b : B => Q b.val) ⟨a, ha⟩ ≫ subIdem Q e B) hcond, ?_⟩
    dsimp only [jB]
    symm
    calc kernel.lift (𝟙 _ - subIdem Q e B) (Sigma.ι (fun b : B => Q b.val) ⟨a, ha⟩ ≫ subIdem Q e B) hcond ≫
            kernel.ι (𝟙 _ - subIdem Q e B) ≫ subIncl Q B ≫ eM.hom ≫ biprod.fst
        = (Sigma.ι (fun b : B => Q b.val) ⟨a, ha⟩ ≫ subIdem Q e B) ≫ subIncl Q B ≫ eM.hom ≫ biprod.fst := by
          rw [kernel.lift_ι_assoc]
      _ = Sigma.ι (fun b : B => Q b.val) ⟨a, ha⟩ ≫ (subIdem Q e B ≫ subIncl Q B) ≫ eM.hom ≫ biprod.fst := by
          rw [Category.assoc, Category.assoc]
      _ = (Sigma.ι (fun b : B => Q b.val) ⟨a, ha⟩ ≫ subIncl Q B) ≫ (e ≫ eM.hom ≫ biprod.fst) := by
          rw [← hinv_eB B hB]
          simp only [Category.assoc]
      _ = Sigma.ι Q a ≫ eM.hom ≫ biprod.fst := by
          rw [he_pP]; dsimp only [subIncl]; rw [Sigma.ι_desc]
  -- Well-ordering filtration on A using WellOrderingRel
  let r : A → A → Prop := WellOrderingRel
  let Blt : A → Set A := fun a => ⋃ (b : A) (_ : r b a), Cl {b}
  let Ble : A → Set A := fun a => Blt a ∪ Cl {a}
  let Da : A → Set A := fun a => Ble a \ Blt a
  have hBlt_closed : ∀ a : A, ∀ x ∈ Blt a, (step x : Set A) ⊆ Blt a := by
    intro a x hx y hy
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hba, hxb⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hba, hCl_closed {b} x hxb hy⟩⟩
  have hBle_closed : ∀ a : A, ∀ x ∈ Ble a, (step x : Set A) ⊆ Ble a := by
    intro a x hx y hy
    rcases hx with h1 | h2
    · exact Or.inl (hBlt_closed a x h1 hy)
    · exact Or.inr (hCl_closed {a} x h2 hy)
  have hDa_countable : ∀ a : A, (Da a).Countable := fun a =>
    (hCl_countable a).mono (fun x hx => hx.1.resolve_left hx.2)
  have hBle_sub_Blt : ∀ a b : A, r b a → Ble b ⊆ Blt a := by
    intro a b hba x hx
    rcases hx with h1 | h2
    · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp h1
      obtain ⟨hcb, hxc⟩ := Set.mem_iUnion.mp hc
      exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨IsTrans.trans c b a hcb hba, hxc⟩⟩
    · exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hba, h2⟩⟩
  let iD := fun a : A => subSubsetIncl Q (fun _ hx => hx.1 : Da a ⊆ Ble a)
  let eD := fun a : A => iD a ≫ subIdem Q e (Ble a) ≫ subIncl Q (Ble a) ≫ subProj Q (Da a)
  let Ka : A → Mod K C := fun a => kernel (𝟙 _ - eD a)
  let jK : ∀ a : A, Ka a ⟶ P := fun a =>
    kernel.ι (𝟙 _ - eD a) ≫ subIncl Q (Da a) ≫ eM.hom ≫ biprod.fst
  have hstep_prop := fun a : A =>
    subIdem_diff_step Q eM (fun x hx => Or.inl hx : Blt a ⊆ Ble a)
      (hinv_eB (Blt a) (hBlt_closed a)) (hinv_eB (Ble a) (hBle_closed a))
  have heD_idem : ∀ a : A, eD a ≫ eD a = eD a := fun a => (hstep_prop a).1
  have hjK_in_Ble : ∀ a : A, jK a ≫ biprod.inl ≫ eM.inv =
      kernel.ι (𝟙 _ - eD a) ≫ iD a ≫ subIdem Q e (Ble a) ≫ subIncl Q (Ble a) := fun a =>
    (hstep_prop a).2.1
  have hjK_proj : ∀ a : A, jK a ≫ biprod.inl ≫ eM.inv ≫ subProj Q (Da a) =
      kernel.ι (𝟙 _ - eD a) := fun a => (hstep_prop a).2.2.1
  have hjB_split : ∀ a : A, ∃ (u1 : PB (Ble a) ⟶ PB (Blt a)) (u2 : PB (Ble a) ⟶ Ka a),
      jB (Ble a) = u1 ≫ jB (Blt a) + u2 ≫ jK a := fun a => (hstep_prop a).2.2.2
  have hjK_disj : ∀ a b : A, r b a → jK b ≫ biprod.inl ≫ eM.inv ≫ subProj Q (Da a) = 0 := fun a b hba => by
    have hdisj : Disjoint (Ble b) (Da a) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => hx2.2 (hBle_sub_Blt a b hba hx1)
    calc jK b ≫ biprod.inl ≫ eM.inv ≫ subProj Q (Da a)
        = (jK b ≫ biprod.inl ≫ eM.inv) ≫ subProj Q (Da a) := by simp only [Category.assoc]
      _ = kernel.ι (𝟙 _ - eD b) ≫ iD b ≫ subIdem Q e (Ble b) ≫ (subIncl Q (Ble b) ≫ subProj Q (Da a)) := by
          rw [hjK_in_Ble b]; simp only [Category.assoc]
      _ = 0 := by rw [subIncl_subProj_disjoint Q hdisj, comp_zero, comp_zero, comp_zero]
  let Θ : (∐ Ka) ⟶ P := Sigma.desc jK
  have exists_rmax : ∀ s : Finset A, s.Nonempty → ∃ m ∈ s, ∀ b ∈ s, b ≠ m → r b m := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro h; exact (Finset.not_nonempty_empty h).elim
    | @insert a s ha ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨a, Finset.mem_singleton_self a, fun b hb hne => (hne (Finset.mem_singleton.mp hb)).elim⟩
      · obtain ⟨m, hm, hmax⟩ := ih hs
        rcases trichotomous_of WellOrderingRel a m with ham | rfl | hma
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun b hb hne => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact ham
          · exact hmax b hbs hne
        · exact (ha hm).elim
        · refine ⟨a, Finset.mem_insert_self a s, fun b hb hne => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact (hne rfl).elim
          · rcases eq_or_ne b m with rfl | hbm
            · exact hma
            · exact IsTrans.trans b m a (hmax b hbs hbm) hma
  have hΘ_iso : IsIso Θ := by
    apply isIso_of_bijective_app
    intro X
    constructor
    · -- Injectivity of Θ.app X
      intro x₁ x₂ hxeq
      let eDS := evalCoproductIsoDirectSum A Ka X
      let w : DirectSum A (fun a => ((Ka a).obj X : Type v)) := eDS.hom.hom (x₁ - x₂)
      have hw_eq : eDS.inv.hom w = x₁ - x₂ := by
        have := congrArg (fun f => f.hom (x₁ - x₂)) eDS.hom_inv_id
        simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at this
        exact this
      have hw_zero : w = 0 := by
        by_contra hne
        have hsupp : w.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          apply hne
          ext a
          by_contra ha
          have : a ∈ w.support := DFinsupp.mem_support_iff.mpr ha
          rw [hempty] at this
          exact Finset.notMem_empty a this
        obtain ⟨m, hm, hmax⟩ := exists_rmax w.support hsupp
        let proj := biprod.inl ≫ eM.inv ≫ subProj Q (Da m)
        let ιKm := kernel.ι (𝟙 _ - eD m)
        have h0 : ((Θ ≫ proj).app X).hom (x₁ - x₂) = 0 := by
          change (proj.app X).hom ((Θ.app X).hom (x₁ - x₂)) = 0
          rw [map_sub, hxeq, sub_self, map_zero]
        have hsum : ((Θ ≫ proj).app X).hom (x₁ - x₂) =
            ∑ b ∈ w.support, ((jK b ≫ proj).app X).hom (w b) := by
          rw [← hw_eq, evalCoproductIsoDirectSum_inv_apply, map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hιΘ : Sigma.ι Ka b ≫ Θ ≫ proj = jK b ≫ proj := by
            dsimp only [Θ]; rw [Sigma.ι_desc_assoc]
          have := congrArg (fun f => (f.app X).hom (w b)) hιΘ
          simpa only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] using this
        have hsingle : ∑ b ∈ w.support, ((jK b ≫ proj).app X).hom (w b) =
            (ιKm.app X).hom (w m) := by
          rw [Finset.sum_eq_single m]
          · have := congrArg (fun f => (f.app X).hom (w m)) (hjK_proj m)
            exact this
          · intro b hb hbm
            have hrbm : r b m := hmax b hb hbm
            have hzero : jK b ≫ proj = 0 := hjK_disj m b hrbm
            rw [hzero]
            simp
          · intro hnm; exact (hnm hm).elim
        rw [hsum, hsingle] at h0
        obtain ⟨es, hK1, _, _, _⟩ := split_idempotent (eD m) (heD_idem m)
        have hretract : ιKm ≫ (es.hom ≫ biprod.fst) = 𝟙 (Ka m) := by
          dsimp only [ιKm, Ka]
          rw [← hK1]
          simp
        have hwm0 : w m = 0 := by
          have h1 := congrArg (fun f => (f.app X).hom (w m)) hretract
          have hcomp0 : ((ιKm ≫ (es.hom ≫ biprod.fst)).app X).hom (w m) = 0 := by
            change ((es.hom ≫ biprod.fst).app X).hom ((ιKm.app X).hom (w m)) = 0
            rw [h0, map_zero]
          rw [hcomp0] at h1
          exact h1.symm
        exact (DFinsupp.mem_support_iff.mp hm) hwm0
      rw [hw_zero, map_zero] at hw_eq
      exact sub_eq_zero.mp hw_eq.symm
    · -- Surjectivity of Θ.app X by WF induction on WellOrderingRel
      have hclaim : ∀ a : A, ∀ z : (PB (Ble a)).obj X,
          ((jB (Ble a)).app X).hom z ∈ LinearMap.range (Θ.app X).hom := by
        intro a
        refine WellOrderingRel.isWellOrder.wf.induction
          (C := fun a => ∀ z : (PB (Ble a)).obj X, ((jB (Ble a)).app X).hom z ∈ LinearMap.range (Θ.app X).hom) a ?_
        intro a ih z
        obtain ⟨u1, u2, hu⟩ := hjB_split a
        have hval : ((jB (Ble a)).app X).hom z =
            ((jB (Blt a)).app X).hom ((u1.app X).hom z) +
            ((jK a).app X).hom ((u2.app X).hom z) := by
          have := congrArg (fun f => (f.app X).hom z) hu
          simpa only [NatTrans.app_add, NatTrans.comp_app, ModuleCat.hom_add, ModuleCat.hom_comp,
            LinearMap.add_apply, LinearMap.comp_apply] using this
        rw [hval]
        refine Submodule.add_mem _ ?_ ?_
        · let z1 := (u1.app X).hom z
          let ιBlt := kernel.ι (𝟙 _ - subIdem Q e (Blt a))
          let x1 := (ιBlt.app X).hom z1
          obtain ⟨s, v, hv⟩ := evalCoproduct_eq_sum (Blt a) (fun b => Q b.val) X x1
          have hz1_eq : ((jB (Blt a)).app X).hom z1 =
              ∑ b ∈ s, ((Sigma.ι Q b.val ≫ eM.hom ≫ biprod.fst).app X).hom (v b) := by
            have h1 : ((jB (Blt a)).app X).hom z1 =
                ((subIncl Q (Blt a) ≫ eM.hom ≫ biprod.fst).app X).hom x1 := rfl
            rw [h1, hv, map_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hιb : Sigma.ι (fun c : Blt a => Q c.val) b ≫ subIncl Q (Blt a) ≫ eM.hom ≫ biprod.fst =
                Sigma.ι Q b.val ≫ eM.hom ≫ biprod.fst := by
              dsimp only [subIncl]; rw [Sigma.ι_desc_assoc]
            have := congrArg (fun f => (f.app X).hom (v b)) hιb
            simpa only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] using this
          rw [hz1_eq]
          refine Submodule.sum_mem _ fun b _ => ?_
          obtain ⟨c, hc⟩ := Set.mem_iUnion.mp b.prop
          obtain ⟨hca, hbc⟩ := Set.mem_iUnion.mp hc
          obtain ⟨t, ht⟩ := hiota_fac (Ble c) (hBle_closed c) b.val (Or.inr hbc)
          have htval : ((Sigma.ι Q b.val ≫ eM.hom ≫ biprod.fst).app X).hom (v b) =
              ((jB (Ble c)).app X).hom ((t.app X).hom (v b)) := by
            have := congrArg (fun f => (f.app X).hom (v b)) ht
            simpa only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] using this
          rw [htval]
          exact ih c hca ((t.app X).hom (v b))
        · refine ⟨((Sigma.ι Ka a).app X).hom ((u2.app X).hom z), ?_⟩
          have hιa : Sigma.ι Ka a ≫ Θ = jK a := by dsimp only [Θ]; rw [Sigma.ι_desc]
          have := congrArg (fun f => (f.app X).hom ((u2.app X).hom z)) hιa
          simpa only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] using this
      intro y
      let x : (∐ Q).obj X := ((biprod.inl ≫ eM.inv).app X).hom y
      obtain ⟨s, v, hv⟩ := evalCoproduct_eq_sum A Q X x
      have hy_eq : y = ∑ a ∈ s, ((Sigma.ι Q a ≫ eM.hom ≫ biprod.fst).app X).hom (v a) := by
        have h1 : ((eM.hom ≫ biprod.fst).app X).hom x = y := by
          have hcomp_id : (biprod.inl ≫ eM.inv) ≫ (eM.hom ≫ biprod.fst) = 𝟙 P := by simp
          have := congrArg (fun f => (f.app X).hom y) hcomp_id
          simpa only [x, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
            NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply] using this
        rw [← h1, hv, map_sum]
        rfl
      have hmem : y ∈ LinearMap.range (Θ.app X).hom := by
        rw [hy_eq]
        refine Submodule.sum_mem _ fun a _ => ?_
        obtain ⟨t, ht⟩ := hiota_fac (Ble a) (hBle_closed a) a (Or.inr (hmem_Cl a))
        have htval : ((Sigma.ι Q a ≫ eM.hom ≫ biprod.fst).app X).hom (v a) =
            ((jB (Ble a)).app X).hom ((t.app X).hom (v a)) := by
          have := congrArg (fun f => (f.app X).hom (v a)) ht
          simpa only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] using this
        rw [htval]
        exact hclaim a ((t.app X).hom (v a))
      exact hmem
  have hKa_dec : ∀ a : A, HasIndecomposableDecomposition K C (Ka a) := fun a => by
    obtain ⟨es, _, _, _, _⟩ := split_idempotent (eD a) (heD_idem a)
    exact countable_set_summand_decomp Q hcomp hloc (Da a) (hDa_countable a) (Ka a) (kernel (eD a)) es
  let Ja : A → Type v := fun a => (hKa_dec a).choose
  let Sa : (a : A) → Ja a → Mod K C := fun a => (hKa_dec a).choose_spec.choose
  let eKa : ∀ a : A, Ka a ≅ ∐ (Sa a) := fun a =>
    Classical.choice (hKa_dec a).choose_spec.choose_spec.1
  have hSa_ind : ∀ a j, Indecomposable (Sa a j) := fun a =>
    (hKa_dec a).choose_spec.choose_spec.2
  let J : Type v := Σ a : A, Ja a
  let F : J → Mod K C := fun p => Sa p.1 p.2
  let eCop : (∐ Ka) ≅ (∐ fun a : A => ∐ Sa a) :=
    { hom := Sigma.desc fun a => (eKa a).hom ≫ Sigma.ι (fun a => ∐ Sa a) a
      inv := Sigma.desc fun a => (eKa a).inv ≫ Sigma.ι Ka a
      hom_inv_id := by
        apply Sigma.hom_ext; intro a
        rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply Sigma.hom_ext; intro a
        rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, Iso.inv_hom_id_assoc, Category.comp_id] }
  exact ⟨J, F, ⟨(asIso Θ).symm ≪≫ eCop ≪≫ sigmaSigmaIso Sa⟩, fun p => hSa_ind p.1 p.2⟩

private lemma main_proof [HasCoproducts.{v} (Mod K C)]
    (hfin : LocallyFiniteDimensional K C)
    (M P : Mod K C)
    (hcop : IsCoproductOfRepresentables K C M)
    (hsumm : IsDirectSummand K C P M) :
    HasIndecomposableDecomposition K C P := by
  obtain ⟨I, x, ⟨eRep⟩⟩ := hcop
  obtain ⟨R, ⟨ePR⟩⟩ := hsumm
  have hrep_dec : ∀ i : I, ∃ (n : ℕ) (L : ULift.{v} (Fin n) → Mod K C),
      Nonempty (representableLeft K C (x i) ≅ ∐ L) ∧
      ∀ j, IsLocalRing (End (L j)) := fun i => by
    have : Module.Finite K (End (representableLeft K C (x i))) :=
      finite_end_representable hfin (x i)
    exact finite_local_decomp_of_finite_end
      (Module.finrank K (End (representableLeft K C (x i))))
      (representableLeft K C (x i)) le_rfl
  let n : I → ℕ := fun i => (hrep_dec i).choose
  let L : (i : I) → ULift.{v} (Fin (n i)) → Mod K C := fun i => (hrep_dec i).choose_spec.choose
  let eL : ∀ i : I, representableLeft K C (x i) ≅ ∐ (L i) := fun i =>
    Classical.choice (hrep_dec i).choose_spec.choose_spec.1
  have hL_loc : ∀ i j, IsLocalRing (End (L i j)) := fun i =>
    (hrep_dec i).choose_spec.choose_spec.2
  have hL_comp : ∀ i j, IsCompactObj (L i j) := fun i j => by
    classical
    let ιj : L i j ⟶ representableLeft K C (x i) := Sigma.ι (L i) j ≫ (eL i).inv
    let pj : representableLeft K C (x i) ⟶ L i j :=
      (eL i).hom ≫ Sigma.desc fun k => if h : k = j then eqToHom (by rw [h]) else 0
    have hretract : ιj ≫ pj = 𝟙 (L i j) := by
      dsimp only [ιj, pj]
      rw [Category.assoc, Iso.inv_hom_id_assoc, Sigma.ι_desc, dif_pos rfl, eqToHom_refl]
    exact isCompactObj_of_retract ιj pj hretract (isCompactObj_representable (x i))
  let A : Type v := Σ i : I, ULift.{v} (Fin (n i))
  let Q : A → Mod K C := fun p => L p.1 p.2
  let eCop : (∐ fun i : I => representableLeft K C (x i)) ≅ (∐ fun i : I => ∐ L i) :=
    { hom := Sigma.desc fun i => (eL i).hom ≫ Sigma.ι (fun i => ∐ L i) i
      inv := Sigma.desc fun i => (eL i).inv ≫ Sigma.ι (fun i => representableLeft K C (x i)) i
      hom_inv_id := by
        apply Sigma.hom_ext; intro i
        rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply Sigma.hom_ext; intro i
        rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, Iso.inv_hom_id_assoc, Category.comp_id] }
  let eM : (∐ Q) ≅ P ⊞ R := (sigmaSigmaIso L).symm ≪≫ eCop.symm ≪≫ eRep.symm ≪≫ ePR
  exact kaplansky_decomp Q (fun p => hL_comp p.1 p.2) (fun p => Or.inr (hL_loc p.1 p.2)) P R eM

end Basics

end MO484529

theorem OMA.solution : type_of% @OMA.S_mo_484529.main := by
  intro K _ C _ _ _ _ hfin M P _ hcop hsumm
  exact MO484529.main_proof hfin M P hcop hsumm
