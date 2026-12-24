import OMAStatements.S_mo_425177
import Mathlib.Tactic

open CategoryTheory

theorem W18M_part1 {k : Type} [CommRing k] {C D : Type} [Category.{0} C] [Category.{0} D]
    [∀ A B : C, AddCommGroup (A ⟶ B)] [∀ A B : C, Module k (A ⟶ B)]
    [∀ X Y : D, AddCommGroup (X ⟶ Y)] [∀ X Y : D, Module k (X ⟶ Y)]
    (F : D ⥤ C) (G : C ⥤ D) (adj : F ⊣ G) (S_C : C ≌ C) (S_D : D ≌ D)
    (serreC : ∀ A B : C, (A ⟶ B) ≃ₗ[k] ((B ⟶ S_C.functor.obj A) →ₗ[k] k))
    (serreD : ∀ X Y : D, (X ⟶ Y) ≃ₗ[k] ((Y ⟶ S_D.functor.obj X) →ₗ[k] k))
    (hC1 : ∀ {A' A B : C} (a : A' ⟶ A) (f : A ⟶ B) (h : B ⟶ S_C.functor.obj A'),
        serreC A' B (a ≫ f) h = serreC A B f (h ≫ S_C.functor.map a))
    (hC2 : ∀ {A B B' : C} (f : A ⟶ B) (b : B ⟶ B') (h : B' ⟶ S_C.functor.obj A),
        serreC A B' (f ≫ b) h = serreC A B f (b ≫ h))
    (hD1 : ∀ {X' X Y : D} (x : X' ⟶ X) (f : X ⟶ Y) (h : Y ⟶ S_D.functor.obj X'),
        serreD X' Y (x ≫ f) h = serreD X Y f (h ≫ S_D.functor.map x))
    (hD2 : ∀ {X Y Y' : D} (f : X ⟶ Y) (y : Y ⟶ Y') (h : Y' ⟶ S_D.functor.obj X),
        serreD X Y' (f ≫ y) h = serreD X Y f (y ≫ h))
    (hDadd : ∀ {X Y Z : D} (g : Y ⟶ Z) (f₁ f₂ : X ⟶ Y), (f₁ + f₂) ≫ g = f₁ ≫ g + f₂ ≫ g)
    (hDsmul : ∀ {X Y Z : D} (g : Y ⟶ Z) (c : k) (f : X ⟶ Y), (c • f) ≫ g = c • (f ≫ g))
    (hadd : ∀ (Y : D) (A : C) (f₁ f₂ : Y ⟶ G.obj A),
        (adj.homEquiv Y A).symm (f₁ + f₂) =
          (adj.homEquiv Y A).symm f₁ + (adj.homEquiv Y A).symm f₂)
    (hsmul : ∀ (Y : D) (A : C) (c : k) (f : Y ⟶ G.obj A),
        (adj.homEquiv Y A).symm (c • f) = c • (adj.homEquiv Y A).symm f) :
    Nonempty ((S_C.functor ⋙ G ⋙ S_D.inverse) ⊣ F) := by
  let L := S_C.functor ⋙ G ⋙ S_D.inverse
  let post : ∀ (Y Z : D), (Y ⟶ S_D.functor.obj (S_D.inverse.obj Z)) ≃ₗ[k] (Y ⟶ Z) :=
    fun Y Z =>
    { toFun := fun h => h ≫ (S_D.counitIso.app Z).hom
      invFun := fun h => h ≫ (S_D.counitIso.app Z).inv
      left_inv := fun h => by simp
      right_inv := fun h => by simp
      map_add' := fun a b => hDadd _ a b
      map_smul' := fun c a => hDsmul _ c a }
  let adjL : ∀ (Y : D) (A : C), (Y ⟶ G.obj A) ≃ₗ[k] (F.obj Y ⟶ A) := fun Y A =>
    { toEquiv := (adj.homEquiv Y A).symm
      map_add' := hadd Y A
      map_smul' := hsmul Y A }
  let E : ∀ (A : C) (Y : D), (L.obj A ⟶ Y) ≃ₗ[k] (A ⟶ F.obj Y) := fun A Y =>
    (((serreD (L.obj A) Y).trans (post Y (G.obj (S_C.functor.obj A))).symm.dualMap).trans
      (adjL Y (S_C.functor.obj A)).symm.dualMap).trans (serreC A (F.obj Y)).symm
  have fA : ∀ (A : C) (Y : D) (g : A ⟶ F.obj Y) (h : Y ⟶ S_D.functor.obj (L.obj A)),
      serreD (L.obj A) Y ((E A Y).symm g) h =
        serreC A (F.obj Y) g ((adj.homEquiv Y (S_C.functor.obj A)).symm
          (h ≫ (S_D.counitIso.app (G.obj (S_C.functor.obj A))).hom)) := by
    intro A Y g h
    simp [E, post, adjL, LinearEquiv.dualMap]
  have fB : ∀ (A : C) (Y : D) (f : L.obj A ⟶ Y) (h : F.obj Y ⟶ S_C.functor.obj A),
      serreC A (F.obj Y) (E A Y f) h =
        serreD (L.obj A) Y f ((adj.homEquiv Y (S_C.functor.obj A) h) ≫
          (S_D.counitIso.app (G.obj (S_C.functor.obj A))).inv) := by
    intro A Y f h
    simp [E, post, adjL, LinearEquiv.dualMap]
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun A Y => (E A Y).toEquiv
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }⟩
  · intro X' X Y f g
    show (E X' Y).symm (f ≫ g) = L.map f ≫ (E X Y).symm g
    apply (serreD (L.obj X') Y).injective
    ext h
    rw [fA, hD1, fA, hC1]
    congr 1
    rw [← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    have hnat := S_D.counitIso.hom.naturality (G.map (S_C.functor.map f))
    simp only [Functor.comp_map, Functor.id_map] at hnat
    simp only [L, Functor.comp_map, Category.assoc]
    rw [Iso.app_hom, Iso.app_hom, hnat]
  · intro X Y Y' f g
    show E X Y' (f ≫ g) = E X Y f ≫ F.map g
    apply (serreC X (F.obj Y')).injective
    ext h
    rw [fB, hD2, hC2, fB]
    congr 1
    rw [← Category.assoc, Adjunction.homEquiv_naturality_left]

theorem OMA.solution : type_of% @OMA.S_mo_425177.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ C D _ _ _ _ _ _ F G adj S_C S_D serreC serreD hC1 hC2 hD1 hD2 hDadd hDsmul hadd hsmul
    exact W18M_part1 F G adj S_C S_D serreC serreD hC1 hC2 hD1 hD2 hDadd hDsmul hadd hsmul
  · intro R _ f hf
    refine ⟨fun r₁ r₂ h => ?_, ?_, ?_⟩
    · have := hf (r₁ - r₂) (by rw [mul_sub, h, sub_self]); exact sub_eq_zero.mp this
    · intro M _ _ d hdd
      have hsg : ∀ m : ℤ, (if (m + 1) % 2 = 0 then (1:R) else -1) =
          -(if m % 2 = 0 then (1:R) else -1) := by
        intro m
        by_cases h : m % 2 = 0
        · have h' : ¬ ((m + 1) % 2 = 0) := by omega
          rw [if_pos h, if_neg h']
        · have h' : (m + 1) % 2 = 0 := by omega
          rw [if_neg h, if_pos h', neg_neg]
      have hsq : ∀ m : ℤ, (-(if m % 2 = 0 then (1:R) else -1)) *
          (-(if m % 2 = 0 then (1:R) else -1)) = 1 := by
        intro m; split_ifs <;> simp
      refine ⟨fun n =>
        { toFun := fun p => (p.1, (-(if n % 2 = 0 then (1:R) else -1)) • p.2)
          invFun := fun p => (p.1, (-(if n % 2 = 0 then (1:R) else -1)) • p.2)
          map_add' := fun p q => by simp [smul_add]
          map_smul' := fun c p => by simp
          left_inv := fun p => by simp only [smul_smul, hsq, one_smul]
          right_inv := fun p => by simp only [smul_smul, hsq, one_smul] }, fun n x => ?_⟩
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · refine Prod.ext ?_ ?_
        · simp only [map_sub, map_smul, hdd, hsg, Prod.fst_zero]
          rw [neg_smul]; abel
        · simp only [hdd, Prod.snd_zero]
      · refine Prod.ext ?_ ?_
        · simp only [map_add, map_smul, map_neg, hdd, Prod.fst_zero, smul_neg]
          abel
        · simp only [map_neg, hdd, neg_zero, Prod.snd_zero]
      · simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        refine Prod.ext ?_ ?_
        · simp only [smul_neg, smul_smul, neg_smul, mul_comm f]; abel
        · simp only [hsg, neg_smul, neg_neg]
          rw [map_neg, map_smul, neg_neg]
    · intro M₀ N _ _ _ _ hN
      have hmem : ∀ (φ : N →ₗ[R] M₀) (x : N),
          φ x ∈ LinearMap.ker (f • (LinearMap.id : M₀ →ₗ[R] M₀)) := by
        intro φ x
        rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply, ← map_smul, hN, map_zero]
      exact ⟨{ toFun := fun φ => LinearMap.codRestrict _ φ (hmem φ)
               invFun := fun ψ => (LinearMap.ker (f • (LinearMap.id : M₀ →ₗ[R] M₀))).subtype ∘ₗ ψ
               map_add' := fun φ ψ => by ext x; simp
               map_smul' := fun c φ => by ext x; simp
               left_inv := fun φ => by ext x; simp
               right_inv := fun ψ => by ext x; simp }⟩
  · intro k _ _
    have hsnd : ∀ x : DualNumber k, (DualNumber.eps * x).snd = x.fst := by
      intro x; rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps]; ring
    have hfst : ∀ x : DualNumber k, (DualNumber.eps * x).fst = 0 := by
      intro x; rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]
    have himg : ∀ x : DualNumber k, (∃ y : DualNumber k, DualNumber.eps * y = x) ↔ x.fst = 0 := by
      intro x
      constructor
      · rintro ⟨y, rfl⟩; exact hfst y
      · intro hx
        refine ⟨TrivSqZeroExt.inl x.snd, TrivSqZeroExt.ext ?_ ?_⟩
        · rw [hfst, hx]
        · rw [hsnd]; rfl
    refine ⟨⟨?_, DualNumber.eps_mul_eps⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro h
      have := congrArg TrivSqZeroExt.snd h
      rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at this
      exact one_ne_zero this
    · intro x
      rw [himg]
      constructor
      · intro h
        have := congrArg TrivSqZeroExt.snd h
        rw [hsnd, TrivSqZeroExt.snd_zero] at this
        exact this
      · intro h
        exact TrivSqZeroExt.ext (by rw [hfst]; rfl) (by rw [hsnd, h]; rfl)
    · intro x
      rw [himg, TrivSqZeroExt.fstHom_apply]
    · intro a
      exact ⟨TrivSqZeroExt.inl a, by simp⟩
    · refine ⟨1, ?_, ?_⟩
      · simp
      · rintro ⟨y, hy⟩
        simp at hy
    · intro φ hφ x
      rw [hφ, TrivSqZeroExt.fstHom_apply, DualNumber.fst_eps, zero_mul]
    · refine ⟨TrivSqZeroExt.fst, fun r x => ?_, ?_⟩
      · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fstHom_apply]
      · simp
