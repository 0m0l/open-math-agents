import OMAStatements.S_mo_146516
import Mathlib

open CategoryTheory Opposite Simplicial SimplexCategory SSet Limits

private lemma mkOfSucc_val {n : ℕ} (i : Fin n) (a : Fin 2) :
    ((SimplexCategory.mkOfSucc i).toOrderHom a).val = i.val + a.val := by
  fin_cases a
  · exact Fin.val_castSucc i
  · exact Fin.val_succ i

private lemma mkOfSucc_mono_inj {n : ℕ} (i : Fin n) :
    Function.Injective (SimplexCategory.mkOfSucc i).toOrderHom := by
  intro a b h
  have hv := congrArg Fin.val h
  rw [mkOfSucc_val, mkOfSucc_val] at hv
  exact Fin.ext (by omega)

private noncomputable def mySpine (n : ℕ) : (Δ[n] : SSet.{0}).Subcomplex :=
  ⨆ i : Fin n, Subcomplex.ofSimplex
    ((stdSimplex.objEquiv (n := ⦋n⦌) (m := op ⦋1⦌)).symm (SimplexCategory.mkOfSucc i))

private lemma mem_mySpine_iff {n m : ℕ} (σ : (Δ[n] : SSet.{0}) _⦋m⦌) :
    σ ∈ (mySpine n).obj (op ⦋m⦌) ↔
      ∃ (i : Fin n) (θ : ⦋m⦌ ⟶ ⦋1⦌),
        θ ≫ SimplexCategory.mkOfSucc i = stdSimplex.objEquiv (n := ⦋n⦌) (m := op ⦋m⦌) σ := by
  dsimp only [mySpine]
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨i, θ, hθ⟩
    exact ⟨i, θ, congrArg (stdSimplex.objEquiv (n := ⦋n⦌) (m := op ⦋m⦌)) hθ⟩
  · rintro ⟨i, θ, hθ⟩
    exact ⟨i, θ, (stdSimplex.objEquiv (n := ⦋n⦌) (m := op ⦋m⦌)).injective hθ⟩

private lemma spineVertexMem (n : ℕ) (j : Fin (n + 1)) (hn : 0 < n) :
    stdSimplex.obj₀Equiv.symm j ∈ (mySpine n).obj (op ⦋0⦌) := by
  rw [mem_mySpine_iff]
  by_cases hj : j.val < n
  · refine ⟨⟨j.val, hj⟩, SimplexCategory.δ 1, ?_⟩
    ext a; fin_cases a
    change ((SimplexCategory.mkOfSucc ⟨j.val, hj⟩).toOrderHom
      ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0)).val = j.val
    rw [mkOfSucc_val]
    simp [SimplexCategory.δ, Fin.succAbove]
  · have hjl : j.val = n := by omega
    refine ⟨⟨n - 1, by omega⟩, SimplexCategory.δ 0, ?_⟩
    ext a; fin_cases a
    change ((SimplexCategory.mkOfSucc ⟨n - 1, by omega⟩).toOrderHom
      ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0)).val = j.val
    rw [mkOfSucc_val]
    change n - 1 + 1 = j.val
    omega

private lemma spineArrowMem (n : ℕ) (i : Fin n) :
    (stdSimplex.spineId.{0} n).arrow i ∈ (mySpine n).obj (op ⦋1⦌) := by
  rw [mem_mySpine_iff]
  refine ⟨i, 𝟙 ⦋1⦌, ?_⟩
  ext a
  change ((SimplexCategory.mkOfSucc i).toOrderHom a).val =
    ((stdSimplex.spineId.{0} n).arrow i a).val
  rw [mkOfSucc_val]
  fin_cases a <;> simp [stdSimplex.spineId_arrow_apply_zero.{0}, stdSimplex.spineId_arrow_apply_one.{0}]

private lemma spine_edge_overlap {n m : ℕ} (i₁ i₂ : Fin n) (θ₁ θ₂ : ⦋m⦌ ⟶ ⦋1⦌)
    (heq : θ₁ ≫ SimplexCategory.mkOfSucc i₁ = θ₂ ≫ SimplexCategory.mkOfSucc i₂) :
    i₁ = i₂ ∨
      (∃ (c₁ c₂ : Fin 2),
        (∀ a : Fin (m + 1), θ₁.toOrderHom a = c₁) ∧
        (∀ a : Fin (m + 1), θ₂.toOrderHom a = c₂) ∧
        (SimplexCategory.mkOfSucc i₁).toOrderHom c₁ =
          (SimplexCategory.mkOfSucc i₂).toOrderHom c₂) := by
  by_cases hi : i₁ = i₂
  · exact Or.inl hi
  · right
    have hpt : ∀ a : Fin (m + 1),
        i₁.val + (θ₁.toOrderHom a).val = i₂.val + (θ₂.toOrderHom a).val := fun a => by
      have := congrArg (fun f : ⦋m⦌ ⟶ ⦋n⦌ => (f.toOrderHom a).val) heq
      change ((SimplexCategory.mkOfSucc i₁).toOrderHom (θ₁.toOrderHom a)).val =
        ((SimplexCategory.mkOfSucc i₂).toOrderHom (θ₂.toOrderHom a)).val at this
      rwa [mkOfSucc_val, mkOfSucc_val] at this
    have hne : i₁.val ≠ i₂.val := fun h => hi (Fin.ext h)
    have h0 := hpt 0
    have hlt1 : (θ₁.toOrderHom 0).val < 2 := (θ₁.toOrderHom 0).isLt
    have hlt2 : (θ₂.toOrderHom 0).val < 2 := (θ₂.toOrderHom 0).isLt
    refine ⟨θ₁.toOrderHom 0, θ₂.toOrderHom 0, ?_, ?_, ?_⟩
    · intro a
      have ha := hpt a
      have ha1 : (θ₁.toOrderHom a).val < 2 := (θ₁.toOrderHom a).isLt
      have ha2 : (θ₂.toOrderHom a).val < 2 := (θ₂.toOrderHom a).isLt
      apply Fin.ext; omega
    · intro a
      have ha := hpt a
      have ha1 : (θ₁.toOrderHom a).val < 2 := (θ₁.toOrderHom a).isLt
      have ha2 : (θ₂.toOrderHom a).val < 2 := (θ₂.toOrderHom a).isLt
      apply Fin.ext; omega
    · apply Fin.ext; rw [mkOfSucc_val, mkOfSucc_val]; exact h0

private lemma path_map_const_eq {X : SSet.{0}} {n m : ℕ} (p : X.Path n)
    (i : Fin n) (θ : ⦋m⦌ ⟶ ⦋1⦌) (c : Fin 2)
    (hc : ∀ a : Fin (m + 1), θ.toOrderHom a = c) :
    X.map θ.op (p.arrow i) =
      X.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
        (p.vertex ((SimplexCategory.mkOfSucc i).toOrderHom c)) := by
  have hfac : θ = SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ c := by
    ext a; simp [hc a, SimplexCategory.const]
  rw [hfac, op_comp, X.map_comp]
  change X.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
    (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op (p.arrow i)) = _
  congr 1
  fin_cases c
  · dsimp only
    have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by
      ext a; fin_cases a; rfl
    change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op (p.arrow i) = _
    rw [hδ]; exact p.arrow_src i
  · dsimp only
    have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by
      ext a; fin_cases a; rfl
    change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op (p.arrow i) = _
    rw [hδ]; exact p.arrow_tgt i

private noncomputable def spineHomEquiv (X : SSet.{0}) (n : ℕ) (hn : 0 < n) :
    ((mySpine n : SSet.{0}) ⟶ X) ≃ X.Path n where
  toFun f :=
    { vertex := fun j => f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, spineVertexMem n j hn⟩
      arrow := fun i => f.app (op ⦋1⦌) ⟨(stdSimplex.spineId.{0} n).arrow i, spineArrowMem n i⟩
      arrow_src := fun i => by
        have h := ConcreteCategory.congr_hom
          (f.naturality (SimplexCategory.δ (1 : Fin 2)).op)
          ⟨(stdSimplex.spineId.{0} n).arrow i, spineArrowMem n i⟩
        have hv : ((mySpine n).toSSet.map (SimplexCategory.δ (1 : Fin 2)).op)
            ⟨(stdSimplex.spineId.{0} n).arrow i, spineArrowMem n i⟩ =
            ⟨stdSimplex.obj₀Equiv.symm i.castSucc, spineVertexMem n i.castSucc hn⟩ := by
          apply Subtype.ext
          apply (stdSimplex.objEquiv (n := ⦋n⦌) (m := op ⦋0⦌)).injective
          ext a; fin_cases a
          exact congrArg Fin.val (stdSimplex.spineId_arrow_apply_zero.{0} n i)
        change X.map (SimplexCategory.δ (1 : Fin 2)).op
            (f.app (op ⦋1⦌) ⟨(stdSimplex.spineId.{0} n).arrow i, spineArrowMem n i⟩) =
          f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i.castSucc, spineVertexMem n i.castSucc hn⟩
        rw [← hv]
        exact h.symm
      arrow_tgt := fun i => by
        have h := ConcreteCategory.congr_hom
          (f.naturality (SimplexCategory.δ (0 : Fin 2)).op)
          ⟨(stdSimplex.spineId.{0} n).arrow i, spineArrowMem n i⟩
        have hv : ((mySpine n).toSSet.map (SimplexCategory.δ (0 : Fin 2)).op)
            ⟨(stdSimplex.spineId.{0} n).arrow i, spineArrowMem n i⟩ =
            ⟨stdSimplex.obj₀Equiv.symm i.succ, spineVertexMem n i.succ hn⟩ := by
          apply Subtype.ext
          apply (stdSimplex.objEquiv (n := ⦋n⦌) (m := op ⦋0⦌)).injective
          ext a; fin_cases a
          exact congrArg Fin.val (stdSimplex.spineId_arrow_apply_one.{0} n i)
        change X.map (SimplexCategory.δ (0 : Fin 2)).op
            (f.app (op ⦋1⦌) ⟨(stdSimplex.spineId.{0} n).arrow i, spineArrowMem n i⟩) =
          f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i.succ, spineVertexMem n i.succ hn⟩
        rw [← hv]
        exact h.symm }
  invFun p :=
    { app := fun ⟨k⟩ => TypeCat.ofHom fun σ => by
        induction k using SimplexCategory.rec with
        | _ m =>
          have hmem := (mem_mySpine_iff σ.1).mp σ.2
          exact X.map hmem.choose_spec.choose.op (p.arrow hmem.choose)
      naturality := fun ⟨k₁⟩ ⟨k₂⟩ φ => by
        ext σ
        induction k₁ using SimplexCategory.rec with
        | _ m₁ =>
          induction k₂ using SimplexCategory.rec with
          | _ m₂ =>
            dsimp only [types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply]
            have h1 := (mem_mySpine_iff σ.1).mp σ.2
            set i₁ := h1.choose
            set θ₁ := h1.choose_spec.choose
            have hθ₁ : θ₁ ≫ SimplexCategory.mkOfSucc i₁ =
                stdSimplex.objEquiv (n := ⦋n⦌) (m := op ⦋m₁⦌) σ.1 :=
              h1.choose_spec.choose_spec
            have h2 := (mem_mySpine_iff (((mySpine n : SSet.{0}).map φ) σ).1).mp
              (((mySpine n : SSet.{0}).map φ) σ).2
            set i₂ := h2.choose
            set θ₂ := h2.choose_spec.choose
            have hθ₂ : θ₂ ≫ SimplexCategory.mkOfSucc i₂ =
                stdSimplex.objEquiv (n := ⦋n⦌) (m := op ⦋m₂⦌) (((mySpine n : SSet.{0}).map φ) σ).1 :=
              h2.choose_spec.choose_spec
            have hcomp_eq : (φ.unop ≫ θ₁) ≫ SimplexCategory.mkOfSucc i₁ =
                θ₂ ≫ SimplexCategory.mkOfSucc i₂ := by
              rw [Category.assoc, hθ₁, hθ₂]; rfl
            change X.map θ₂.op (p.arrow i₂) = X.map φ (X.map θ₁.op (p.arrow i₁))
            have hrhs : X.map φ (X.map θ₁.op (p.arrow i₁)) =
                X.map (φ.unop ≫ θ₁).op (p.arrow i₁) := by
              rw [op_comp, X.map_comp]; rfl
            rw [hrhs]
            rcases spine_edge_overlap i₂ i₁ θ₂ (φ.unop ≫ θ₁) hcomp_eq.symm with
              hi | ⟨c₂, c₁, hc₂, hc₁, hveq⟩
            · have hθeq : θ₂ = φ.unop ≫ θ₁ := by
                ext a
                exact congrArg Fin.val (mkOfSucc_mono_inj i₂ (by
                  have := congrArg (fun f => f.toOrderHom a) hcomp_eq.symm
                  simpa [hi] using this))
              simp only [hi, hθeq]
            · rw [path_map_const_eq p i₂ θ₂ c₂ hc₂,
                path_map_const_eq p i₁ (φ.unop ≫ θ₁) c₁ hc₁, hveq] }
  left_inv f := by
    ext ⟨k⟩ σ
    induction k using SimplexCategory.rec with
    | _ m =>
      have hmem := (mem_mySpine_iff σ.1).mp σ.2
      set i := hmem.choose
      set θ := hmem.choose_spec.choose
      have hθ : θ ≫ SimplexCategory.mkOfSucc i =
          stdSimplex.objEquiv (n := ⦋n⦌) (m := op ⦋m⦌) σ.1 :=
        hmem.choose_spec.choose_spec
      have heq_σ : ((mySpine n : SSet.{0}).map θ.op)
          ⟨(stdSimplex.spineId.{0} n).arrow i, spineArrowMem n i⟩ = σ := by
        apply Subtype.ext
        apply (stdSimplex.objEquiv (n := ⦋n⦌) (m := op ⦋m⦌)).injective
        change θ ≫ stdSimplex.objEquiv ((stdSimplex.spineId.{0} n).arrow i) = stdSimplex.objEquiv σ.1
        rw [← hθ]
        congr 1
      have hnat := ConcreteCategory.congr_hom (f.naturality θ.op)
        ⟨(stdSimplex.spineId.{0} n).arrow i, spineArrowMem n i⟩
      change X.map θ.op (f.app (op ⦋1⦌) ⟨(stdSimplex.spineId.{0} n).arrow i, spineArrowMem n i⟩) =
        f.app (op ⦋m⦌) σ
      rw [← heq_σ]
      exact hnat.symm
  right_inv p := by
    cases n with
    | zero => omega
    | succ k =>
      apply SSet.Path.ext'
      intro i
      have hmem := (mem_mySpine_iff ((stdSimplex.spineId.{0} (k + 1)).arrow i)).mp
        (spineArrowMem (k + 1) i)
      set i' := hmem.choose
      set θ := hmem.choose_spec.choose
      have hθ : θ ≫ SimplexCategory.mkOfSucc i' =
          stdSimplex.objEquiv.{0} ((stdSimplex.spineId.{0} (k + 1)).arrow i) :=
        hmem.choose_spec.choose_spec
      have hcomp : θ ≫ SimplexCategory.mkOfSucc i' =
          (𝟙 ⦋1⦌) ≫ SimplexCategory.mkOfSucc i := by
        rw [hθ]; ext a
        change ((stdSimplex.spineId.{0} (k + 1)).arrow i a).val =
          ((SimplexCategory.mkOfSucc i).toOrderHom a).val
        rw [mkOfSucc_val]
        fin_cases a <;>
          simp [stdSimplex.spineId_arrow_apply_zero.{0}, stdSimplex.spineId_arrow_apply_one.{0}]
      change X.map θ.op (p.arrow i') = p.arrow i
      rcases spine_edge_overlap i' i θ (𝟙 ⦋1⦌) hcomp with hi | ⟨_, _, _, hc₂, _⟩
      · have hθeq : θ = 𝟙 ⦋1⦌ := by
          ext a
          exact congrArg Fin.val (mkOfSucc_mono_inj i' (by
            have := congrArg (fun f => f.toOrderHom a) hcomp
            simpa [hi] using this))
        simp only [hi, hθeq, op_id, X.map_id]; rfl
      · exfalso
        exact absurd ((hc₂ 0).trans (hc₂ 1).symm) (by decide)

private lemma spineHomEquiv_precomp (X : SSet.{0}) (k : ℕ) (g : (Δ[k + 2] : SSet.{0}) ⟶ X) :
    spineHomEquiv X (k + 2) (by omega) ((mySpine (k + 2)).ι ≫ g) =
      X.spine (k + 2) (yonedaEquiv g) := by
  apply SSet.Path.ext'
  intro i
  rw [SSet.spine_arrow]
  have h := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.mkOfSucc i).op)
    ((stdSimplex.objEquiv (n := ⦋k + 2⦌) (m := op ⦋k + 2⦌)).symm (𝟙 ⦋k + 2⦌))
  have hsrc : (Δ[k + 2] : SSet.{0}).map (SimplexCategory.mkOfSucc i).op
      ((stdSimplex.objEquiv (n := ⦋k + 2⦌) (m := op ⦋k + 2⦌)).symm (𝟙 ⦋k + 2⦌)) =
      (stdSimplex.spineId.{0} (k + 2)).arrow i := by
    apply (stdSimplex.objEquiv (n := ⦋k + 2⦌) (m := op ⦋1⦌)).injective
    ext a
    change ((SimplexCategory.mkOfSucc i).toOrderHom a).val =
      ((stdSimplex.spineId.{0} (k + 2)).arrow i a).val
    rw [mkOfSucc_val]
    fin_cases a <;>
      simp [stdSimplex.spineId_arrow_apply_zero.{0}, stdSimplex.spineId_arrow_apply_one.{0}]
  change g.app (op ⦋1⦌) ((stdSimplex.spineId.{0} (k + 2)).arrow i) =
    X.map (SimplexCategory.mkOfSucc i).op
      (g.app (op ⦋k + 2⦌) ((stdSimplex.objEquiv (n := ⦋k + 2⦌) (m := op ⦋k + 2⦌)).symm (𝟙 ⦋k + 2⦌)))
  rw [← hsrc]
  exact h

private lemma isStrictSegal_of_spine_bij (X : SSet.{0})
    (h : ∀ k : ℕ, Function.Bijective (X.spine (k + 2))) : X.IsStrictSegal := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    have hv : ∀ x : X _⦋0⦌, (X.spine 0 x).vertex 0 = x := fun x => by
      rw [SSet.spine_vertex]
      have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext a; fin_cases a; rfl
      rw [this, op_id, X.map_id]; rfl
    refine ⟨fun x y hxy => ?_, fun p => ⟨p.vertex 0, SSet.Path.ext₀ (hv (p.vertex 0))⟩⟩
    have := congrArg (fun q : X.Path 0 => q.vertex 0) hxy
    rwa [hv, hv] at this
  | succ n =>
    cases n with
    | zero =>
      have ha : ∀ x : X _⦋1⦌, (X.spine 1 x).arrow 0 = x := fun x => by
        rw [SSet.spine_arrow]
        have : SimplexCategory.mkOfSucc (0 : Fin 1) = 𝟙 ⦋1⦌ := by ext a; fin_cases a <;> rfl
        rw [this, op_id, X.map_id]; rfl
      refine ⟨fun x y hxy => ?_, fun p => ⟨p.arrow 0, SSet.Path.ext' fun i => by
        fin_cases i; exact ha (p.arrow 0)⟩⟩
      have := congrArg (fun q : X.Path 1 => q.arrow 0) hxy
      rwa [ha, ha] at this
    | succ k => exact h k

private noncomputable def strictSegalW : MorphismProperty SSet.{0} :=
  MorphismProperty.ofHoms (fun k : ℕ => (mySpine (k + 2)).ι)

private lemma isLocal_iff_isStrictSegal (X : SSet.{0}) :
    strictSegalW.isLocal X ↔ X.IsStrictSegal := by
  constructor
  · intro hX
    apply isStrictSegal_of_spine_bij
    intro k
    have hbij := hX (mySpine (k + 2)).ι (MorphismProperty.ofHoms.mk k)
    have hcomp : (spineHomEquiv X (k + 2) (by omega)) ∘
        (fun g : (Δ[k + 2] : SSet.{0}) ⟶ X => (mySpine (k + 2)).ι ≫ g) =
        X.spine (k + 2) ∘ (yonedaEquiv (X := X) (n := ⦋k + 2⦌)) :=
      funext (spineHomEquiv_precomp X k)
    have hbij1 : Function.Bijective
        ((spineHomEquiv X (k + 2) (by omega)) ∘
          (fun g : (Δ[k + 2] : SSet.{0}) ⟶ X => (mySpine (k + 2)).ι ≫ g)) :=
      (spineHomEquiv X (k + 2) (by omega)).bijective.comp hbij
    rw [hcomp] at hbij1
    exact (Function.Bijective.of_comp_iff (X.spine (k + 2))
      (yonedaEquiv (X := X) (n := ⦋k + 2⦌)).bijective).mp hbij1
  · intro hX A B f hf
    cases hf with
    | mk k =>
      have hbijS : Function.Bijective (X.spine (k + 2)) := hX.segal (k + 2)
      have hcomp : (spineHomEquiv X (k + 2) (by omega)) ∘
          (fun g : (Δ[k + 2] : SSet.{0}) ⟶ X => (mySpine (k + 2)).ι ≫ g) =
          X.spine (k + 2) ∘ (yonedaEquiv (X := X) (n := ⦋k + 2⦌)) :=
        funext (spineHomEquiv_precomp X k)
      have hbijR : Function.Bijective (X.spine (k + 2) ∘ (yonedaEquiv (X := X) (n := ⦋k + 2⦌))) :=
        hbijS.comp (yonedaEquiv (X := X) (n := ⦋k + 2⦌)).bijective
      rw [← hcomp] at hbijR
      exact (Function.Bijective.of_comp_iff'
        (spineHomEquiv X (k + 2) (by omega)).bijective _).mp hbijR

private lemma cat_of_strictSegal (X : SSet.{0}) [hSS : X.IsStrictSegal] :
    ∃ C : Cat.{0, 0}, Nonempty (nerve C ≅ X) := by
  let sx := SSet.StrictSegal.ofIsStrictSegal X
  have hsp_inj : ∀ {n : ℕ}, Function.Injective (X.spine n) := fun {n} => (hSS.segal n).injective
  have hmk0 : ∀ (h0 : 0 < 2), SimplexCategory.mkOfSucc (⟨0, h0⟩ : Fin 2) = SimplexCategory.δ (2 : Fin 3) :=
    fun _ => SimplexCategory.mkOfSucc_zero_eq_δ
  have hmk1 : ∀ (h1 : 1 < 2), SimplexCategory.mkOfSucc (⟨1, h1⟩ : Fin 2) = SimplexCategory.δ (0 : Fin 3) :=
    fun _ => SimplexCategory.mkOfSucc_one_eq_δ
  have hmap_comp : ∀ {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (s : X.obj (op c)),
      X.map f.op (X.map g.op s) = X.map (f ≫ g).op s := fun f g s => by
    rw [op_comp, X.map_comp]; rfl
  let HomT : X _⦋0⦌ → X _⦋0⦌ → Type 0 :=
    fun x y => { f : X _⦋1⦌ // X.δ 1 f = x ∧ X.δ 0 f = y }
  let mk2 : ∀ {x y z : X _⦋0⦌}, HomT x y → HomT y z → X.Path 2 := fun {x y z} f g =>
    { vertex := ![x, y, z]
      arrow := ![f.1, g.1]
      arrow_src := fun i => by fin_cases i; exact f.2.1; exact g.2.1
      arrow_tgt := fun i => by fin_cases i; exact f.2.2; exact g.2.2 }
  let σ2 : ∀ {x y z : X _⦋0⦌}, HomT x y → HomT y z → X _⦋2⦌ :=
    fun f g => sx.spineToSimplex (mk2 f g)
  have hσ2_δ2 : ∀ {x y z : X _⦋0⦌} (f : HomT x y) (g : HomT y z), X.δ 2 (σ2 f g) = f.1 := by
    intro x y z f g
    have hsp := congrArg (fun p : X.Path 2 => p.arrow 0) (sx.spine_spineToSimplex_apply (mk2 f g))
    rw [SSet.spine_arrow] at hsp
    have hδ : SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ (2 : Fin 3) :=
      SimplexCategory.mkOfSucc_zero_eq_δ
    rw [hδ] at hsp
    exact hsp
  have hσ2_δ0 : ∀ {x y z : X _⦋0⦌} (f : HomT x y) (g : HomT y z), X.δ 0 (σ2 f g) = g.1 := by
    intro x y z f g
    have hsp := congrArg (fun p : X.Path 2 => p.arrow 1) (sx.spine_spineToSimplex_apply (mk2 f g))
    rw [SSet.spine_arrow] at hsp
    have hδ : SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ (0 : Fin 3) :=
      SimplexCategory.mkOfSucc_one_eq_δ
    rw [hδ] at hsp
    exact hsp
  have hδδ : ∀ {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) (s : X _⦋n + 2⦌),
      X.δ i (X.δ j.succ s) = X.δ j (X.δ i.castSucc s) := fun hij s =>
    ConcreteCategory.congr_hom (X.δ_comp_δ hij) s
  have hδσ_self : ∀ {n : ℕ} (i : Fin (n + 1)) (s : X _⦋n⦌),
      X.δ i.castSucc (X.σ i s) = s := fun i s =>
    ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := i)) s
  have hδσ_succ : ∀ {n : ℕ} (i : Fin (n + 1)) (s : X _⦋n⦌),
      X.δ i.succ (X.σ i s) = s := fun i s =>
    ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := i)) s
  let compH : ∀ {x y z : X _⦋0⦌}, HomT x y → HomT y z → HomT x z := fun {x y z} f g =>
    ⟨X.δ 1 (σ2 f g),
      by
        have h1 : X.δ 1 (X.δ 1 (σ2 f g)) = X.δ 1 (X.δ 2 (σ2 f g)) :=
          (hδδ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl (σ2 f g)).symm
        rw [h1, hσ2_δ2]; exact f.2.1,
      by
        have h1 : X.δ 0 (X.δ 1 (σ2 f g)) = X.δ 0 (X.δ 0 (σ2 f g)) :=
          hδδ (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl (σ2 f g)
        rw [h1, hσ2_δ0]; exact g.2.2⟩
  let idH : ∀ x : X _⦋0⦌, HomT x x := fun x =>
    ⟨X.σ 0 x, hδσ_succ (0 : Fin 1) x, hδσ_self (0 : Fin 1) x⟩
  let catInst : SmallCategory (X _⦋0⦌) :=
    { Hom := HomT
      id := idH
      comp := compH
      id_comp := fun {x y} f => by
        apply Subtype.ext
        have heq : σ2 (idH x) f = X.σ 0 f.1 := by
          apply hsp_inj
          apply SSet.Path.ext'
          intro i; fin_cases i
          · simp only [SSet.spine_arrow]
            rw [hmk0]
            change X.δ 2 (σ2 (idH x) f) = X.δ 2 (X.σ 0 f.1)
            rw [hσ2_δ2]
            have h : X.δ (2 : Fin 3) (X.σ (0 : Fin 2) f.1) =
                X.σ (0 : Fin 1) (X.δ (1 : Fin 2) f.1) := by
              rw [show X.δ (2 : Fin 3) (X.σ (0 : Fin 2) f.1) =
                X.map (SimplexCategory.δ (2 : Fin 3)).op (X.map (SimplexCategory.σ (0 : Fin 2)).op f.1) from rfl,
                show X.σ (0 : Fin 1) (X.δ (1 : Fin 2) f.1) =
                X.map (SimplexCategory.σ (0 : Fin 1)).op (X.map (SimplexCategory.δ (1 : Fin 2)).op f.1) from rfl,
                hmap_comp, hmap_comp]
              exact congrArg (fun α : ⦋1⦌ ⟶ ⦋1⦌ => X.map α.op f.1) (by ext a; fin_cases a <;> rfl)
            rw [h, f.2.1]
          · simp only [SSet.spine_arrow]
            rw [hmk1]
            change X.δ 0 (σ2 (idH x) f) = X.δ 0 (X.σ 0 f.1)
            rw [hσ2_δ0]
            exact (hδσ_self (0 : Fin 2) f.1).symm
        change X.δ 1 (σ2 (idH x) f) = f.1
        rw [heq]
        exact hδσ_succ (0 : Fin 2) f.1
      comp_id := fun {x y} f => by
        apply Subtype.ext
        have heq : σ2 f (idH y) = X.σ 1 f.1 := by
          apply hsp_inj
          apply SSet.Path.ext'
          intro i; fin_cases i
          · simp only [SSet.spine_arrow]
            rw [hmk0]
            change X.δ 2 (σ2 f (idH y)) = X.δ 2 (X.σ 1 f.1)
            rw [hσ2_δ2]
            exact (hδσ_succ (1 : Fin 2) f.1).symm
          · simp only [SSet.spine_arrow]
            rw [hmk1]
            change X.δ 0 (σ2 f (idH y)) = X.δ 0 (X.σ 1 f.1)
            rw [hσ2_δ0]
            have h : X.δ (0 : Fin 3) (X.σ (1 : Fin 2) f.1) =
                X.σ (0 : Fin 1) (X.δ (0 : Fin 2) f.1) := by
              rw [show X.δ (0 : Fin 3) (X.σ (1 : Fin 2) f.1) =
                X.map (SimplexCategory.δ (0 : Fin 3)).op (X.map (SimplexCategory.σ (1 : Fin 2)).op f.1) from rfl,
                show X.σ (0 : Fin 1) (X.δ (0 : Fin 2) f.1) =
                X.map (SimplexCategory.σ (0 : Fin 1)).op (X.map (SimplexCategory.δ (0 : Fin 2)).op f.1) from rfl,
                hmap_comp, hmap_comp]
              exact congrArg (fun α : ⦋1⦌ ⟶ ⦋1⦌ => X.map α.op f.1) (by ext a; fin_cases a <;> rfl)
            rw [h, f.2.2]
        change X.δ 1 (σ2 f (idH y)) = f.1
        rw [heq]
        exact hδσ_self (1 : Fin 2) f.1
      assoc := fun {w x y z} f g h => by
        apply Subtype.ext
        let p3 : X.Path 3 :=
          { vertex := ![w, x, y, z]
            arrow := ![f.1, g.1, h.1]
            arrow_src := fun i => by fin_cases i; exact f.2.1; exact g.2.1; exact h.2.1
            arrow_tgt := fun i => by fin_cases i; exact f.2.2; exact g.2.2; exact h.2.2 }
        let τ : X _⦋3⦌ := sx.spineToSimplex p3
        have hτ : ∀ i : Fin 3, X.map (SimplexCategory.mkOfSucc i).op τ = p3.arrow i := fun i => by
          have := congrArg (fun p : X.Path 3 => p.arrow i) (sx.spine_spineToSimplex_apply p3)
          rwa [SSet.spine_arrow] at this
        have hτ0 : X.map (SimplexCategory.mkOfSucc (0 : Fin 3)).op τ = f.1 := hτ 0
        have hτ1 : X.map (SimplexCategory.mkOfSucc (1 : Fin 3)).op τ = g.1 := hτ 1
        have hτ2 : X.map (SimplexCategory.mkOfSucc (2 : Fin 3)).op τ = h.1 := hτ 2
        have hτ_δ3 : X.δ 3 τ = σ2 f g := by
          apply hsp_inj
          apply SSet.Path.ext'
          intro i; fin_cases i
          · simp only [SSet.spine_arrow]; rw [hmk0]
            change X.map (SimplexCategory.δ (2 : Fin 3)).op (X.map (SimplexCategory.δ (3 : Fin 4)).op τ) = X.δ 2 (σ2 f g)
            rw [hσ2_δ2, ← hτ0, hmap_comp]
            exact congrArg (fun α : ⦋1⦌ ⟶ ⦋3⦌ => X.map α.op τ) (by ext a; fin_cases a <;> rfl)
          · simp only [SSet.spine_arrow]; rw [hmk1]
            change X.map (SimplexCategory.δ (0 : Fin 3)).op (X.map (SimplexCategory.δ (3 : Fin 4)).op τ) = X.δ 0 (σ2 f g)
            rw [hσ2_δ0, ← hτ1, hmap_comp]
            exact congrArg (fun α : ⦋1⦌ ⟶ ⦋3⦌ => X.map α.op τ) (by ext a; fin_cases a <;> rfl)
        have hτ_δ0 : X.δ 0 τ = σ2 g h := by
          apply hsp_inj
          apply SSet.Path.ext'
          intro i; fin_cases i
          · simp only [SSet.spine_arrow]; rw [hmk0]
            change X.map (SimplexCategory.δ (2 : Fin 3)).op (X.map (SimplexCategory.δ (0 : Fin 4)).op τ) = X.δ 2 (σ2 g h)
            rw [hσ2_δ2, ← hτ1, hmap_comp]
            exact congrArg (fun α : ⦋1⦌ ⟶ ⦋3⦌ => X.map α.op τ) (by ext a; fin_cases a <;> rfl)
          · simp only [SSet.spine_arrow]; rw [hmk1]
            change X.map (SimplexCategory.δ (0 : Fin 3)).op (X.map (SimplexCategory.δ (0 : Fin 4)).op τ) = X.δ 0 (σ2 g h)
            rw [hσ2_δ0, ← hτ2, hmap_comp]
            exact congrArg (fun α : ⦋1⦌ ⟶ ⦋3⦌ => X.map α.op τ) (by ext a; fin_cases a <;> rfl)
        have hτ_δ1 : X.δ 1 τ = σ2 (compH f g) h := by
          apply hsp_inj
          apply SSet.Path.ext'
          intro i; fin_cases i
          · simp only [SSet.spine_arrow]; rw [hmk0]
            change X.δ 2 (X.δ 1 τ) = X.δ 2 (σ2 (compH f g) h)
            rw [hσ2_δ2]
            change X.δ 2 (X.δ 1 τ) = X.δ 1 (σ2 f g)
            have hA : X.δ (2 : Fin 3) (X.δ (1 : Fin 4) τ) = X.δ (1 : Fin 3) (X.δ (3 : Fin 4) τ) := by
              rw [show X.δ (2 : Fin 3) (X.δ (1 : Fin 4) τ) =
                X.map (SimplexCategory.δ (2 : Fin 3)).op (X.map (SimplexCategory.δ (1 : Fin 4)).op τ) from rfl,
                show X.δ (1 : Fin 3) (X.δ (3 : Fin 4) τ) =
                X.map (SimplexCategory.δ (1 : Fin 3)).op (X.map (SimplexCategory.δ (3 : Fin 4)).op τ) from rfl,
                hmap_comp, hmap_comp]
              exact congrArg (fun α : ⦋1⦌ ⟶ ⦋3⦌ => X.map α.op τ) (by ext a; fin_cases a <;> rfl)
            rw [hA, hτ_δ3]
          · simp only [SSet.spine_arrow]; rw [hmk1]
            change X.map (SimplexCategory.δ (0 : Fin 3)).op (X.map (SimplexCategory.δ (1 : Fin 4)).op τ) = X.δ 0 (σ2 (compH f g) h)
            rw [hσ2_δ0, ← hτ2, hmap_comp]
            exact congrArg (fun α : ⦋1⦌ ⟶ ⦋3⦌ => X.map α.op τ) (by ext a; fin_cases a <;> rfl)
        have hτ_δ2 : X.δ 2 τ = σ2 f (compH g h) := by
          apply hsp_inj
          apply SSet.Path.ext'
          intro i; fin_cases i
          · simp only [SSet.spine_arrow]; rw [hmk0]
            change X.map (SimplexCategory.δ (2 : Fin 3)).op (X.map (SimplexCategory.δ (2 : Fin 4)).op τ) = X.δ 2 (σ2 f (compH g h))
            rw [hσ2_δ2, ← hτ0, hmap_comp]
            exact congrArg (fun α : ⦋1⦌ ⟶ ⦋3⦌ => X.map α.op τ) (by ext a; fin_cases a <;> rfl)
          · simp only [SSet.spine_arrow]; rw [hmk1]
            change X.δ 0 (X.δ 2 τ) = X.δ 0 (σ2 f (compH g h))
            rw [hσ2_δ0]
            change X.δ 0 (X.δ 2 τ) = X.δ 1 (σ2 g h)
            have hB : X.δ (0 : Fin 3) (X.δ (2 : Fin 4) τ) = X.δ (1 : Fin 3) (X.δ (0 : Fin 4) τ) := by
              rw [show X.δ (0 : Fin 3) (X.δ (2 : Fin 4) τ) =
                X.map (SimplexCategory.δ (0 : Fin 3)).op (X.map (SimplexCategory.δ (2 : Fin 4)).op τ) from rfl,
                show X.δ (1 : Fin 3) (X.δ (0 : Fin 4) τ) =
                X.map (SimplexCategory.δ (1 : Fin 3)).op (X.map (SimplexCategory.δ (0 : Fin 4)).op τ) from rfl,
                hmap_comp, hmap_comp]
              exact congrArg (fun α : ⦋1⦌ ⟶ ⦋3⦌ => X.map α.op τ) (by ext a; fin_cases a <;> rfl)
            rw [hB, hτ_δ0]
        change X.δ 1 (σ2 (compH f g) h) = X.δ 1 (σ2 f (compH g h))
        rw [← hτ_δ1, ← hτ_δ2]
        exact (hδδ (i := (1 : Fin 3)) (j := (1 : Fin 3)) le_rfl τ).symm }
  let C : Cat.{0, 0} := Cat.of (X _⦋0⦌)
  let pathOfCA : ∀ {n : ℕ}, ComposableArrows C n → X.Path n := fun {n} F =>
    { vertex := fun i => F.obj i
      arrow := fun i => (F.map (homOfLE (Fin.castSucc_le_succ i))).1
      arrow_src := fun i => (F.map (homOfLE (Fin.castSucc_le_succ i))).2.1
      arrow_tgt := fun i => (F.map (homOfLE (Fin.castSucc_le_succ i))).2.2 }
  let mk1 : ∀ {n : ℕ} {i j : Fin (n + 1)}, i ≤ j → (⦋1⦌ ⟶ ⦋n⦌) := fun {_ i j} hij =>
    SimplexCategory.mkHom ⟨![i, j], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  let mk2H : ∀ {n : ℕ} {i j k : Fin (n + 1)}, i ≤ j → j ≤ k → (⦋2⦌ ⟶ ⦋n⦌) := fun {_ i j k} hij hjk =>
    SimplexCategory.mkHom ⟨![i, j, k], by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [le_trans hij hjk]⟩
  have hcomp_hom : ∀ {n : ℕ} (F : ComposableArrows C n) (i j : Fin (n + 1)) (hij : i ≤ j),
      (F.map (homOfLE hij)).1 =
        X.map (mk1 hij).op (sx.spineToSimplex (pathOfCA F)) := by
    intro n F i j hij
    have haux : ∀ (k : ℕ) (a b : Fin (n + 1)) (hab : a ≤ b), b.val - a.val = k →
        (F.map (homOfLE hab)).1 = X.map (mk1 hab).op (sx.spineToSimplex (pathOfCA F)) := by
      intro k
      induction k with
      | zero =>
        intro a b hab hk
        have hab_eq : a = b := Fin.ext (by omega)
        subst hab_eq
        have hm : homOfLE hab = 𝟙 a := Subsingleton.elim _ _
        rw [hm, F.map_id]
        have hfac : mk1 hab = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ a := by
          ext r; fin_cases r <;> rfl
        rw [hfac, op_comp, X.map_comp]
        change X.σ 0 (F.obj a) = X.σ 0 (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op
          (sx.spineToSimplex (pathOfCA F)))
        have hv := congrArg (fun p : X.Path n => p.vertex a)
          (sx.spine_spineToSimplex_apply (pathOfCA F))
        rw [SSet.spine_vertex] at hv
        exact congrArg (X.σ 0) hv.symm
      | succ k ih =>
        intro a b hab hk
        have hb_lt : b.val < n + 1 := b.isLt
        let j' : Fin (n + 1) := ⟨b.val - 1, by omega⟩
        have hj'_lt : j'.val < n := by dsimp [j']; omega
        let jIdx : Fin n := ⟨j'.val, hj'_lt⟩
        have haj' : a ≤ j' := by change a.val ≤ b.val - 1; omega
        have hj'b : j' ≤ b := by change b.val - 1 ≤ b.val; omega
        have hdiff : j'.val - a.val = k := by dsimp [j']; omega
        have hm : homOfLE hab = homOfLE haj' ≫ homOfLE hj'b := Subsingleton.elim _ _
        rw [hm, F.map_comp]
        have hstep : (F.map (homOfLE hj'b)).1 = (pathOfCA F).arrow jIdx := by
          have hb_eq : b = jIdx.succ := Fin.ext (by dsimp [jIdx, j']; omega)
          dsimp only [pathOfCA]
          generalize_proofs hp
          have : ∀ (x : Fin (n + 1)) (hx : jIdx.castSucc ≤ x) (he : x = jIdx.succ),
              (F.map (homOfLE hx)).1 = (F.map (homOfLE (Fin.castSucc_le_succ jIdx))).1 := by
            intro x hx he; subst he; rfl
          exact this b hj'b hb_eq
        have hτ : X.map (mk2H haj' hj'b).op (sx.spineToSimplex (pathOfCA F)) =
            σ2 (F.map (homOfLE haj')) (F.map (homOfLE hj'b)) := by
          apply hsp_inj
          apply SSet.Path.ext'
          intro r; fin_cases r
          · simp only [SSet.spine_arrow]; rw [hmk0]
            let f1 : HomT (F.obj a) (F.obj j') := F.map (homOfLE haj')
            let f2 : HomT (F.obj j') (F.obj b) := F.map (homOfLE hj'b)
            refine Eq.trans ?_ (hσ2_δ2 f1 f2).symm
            rw [show f1.1 = X.map (mk1 haj').op (sx.spineToSimplex (pathOfCA F)) from
              ih a j' haj' hdiff]
            change X.map (SimplexCategory.δ (2 : Fin 3)).op
              (X.map (mk2H haj' hj'b).op (sx.spineToSimplex (pathOfCA F))) = _
            rw [hmap_comp]
            exact congrArg (fun α : ⦋1⦌ ⟶ ⦋n⦌ => X.map α.op (sx.spineToSimplex (pathOfCA F)))
              (by ext t; fin_cases t <;> rfl)
          · simp only [SSet.spine_arrow]; rw [hmk1]
            let f1 : HomT (F.obj a) (F.obj j') := F.map (homOfLE haj')
            let f2 : HomT (F.obj j') (F.obj b) := F.map (homOfLE hj'b)
            refine Eq.trans ?_ (hσ2_δ0 f1 f2).symm
            rw [show f2.1 = (pathOfCA F).arrow jIdx from hstep]
            change X.map (SimplexCategory.δ (0 : Fin 3)).op
              (X.map (mk2H haj' hj'b).op (sx.spineToSimplex (pathOfCA F))) = _
            rw [hmap_comp]
            have hsp := congrArg (fun p : X.Path n => p.arrow jIdx)
              (sx.spine_spineToSimplex_apply (pathOfCA F))
            rw [SSet.spine_arrow] at hsp
            rw [← hsp]
            exact congrArg (fun α : ⦋1⦌ ⟶ ⦋n⦌ => X.map α.op (sx.spineToSimplex (pathOfCA F)))
              (by ext t; fin_cases t; · exact (Fin.val_castSucc jIdx).symm
                  · change b.val = jIdx.succ.val; simp [jIdx, j']; omega)
        change X.δ 1 (σ2 (F.map (homOfLE haj')) (F.map (homOfLE hj'b))) = _
        rw [← hτ]
        change X.map (SimplexCategory.δ (1 : Fin 3)).op
          (X.map (mk2H haj' hj'b).op (sx.spineToSimplex (pathOfCA F))) = _
        rw [hmap_comp]
        exact congrArg (fun α : ⦋1⦌ ⟶ ⦋n⦌ => X.map α.op (sx.spineToSimplex (pathOfCA F)))
          (by ext t; fin_cases t <;> rfl)
    exact haux (j.val - i.val) i j hij rfl
  let φ : nerve C ⟶ X :=
    { app := fun ⟨k⟩ => TypeCat.ofHom fun F => by
        induction k using SimplexCategory.rec with
        | _ n => exact sx.spineToSimplex (pathOfCA F)
      naturality := fun ⟨k₁⟩ ⟨k₂⟩ α => by
        ext F
        induction k₁ using SimplexCategory.rec with
        | _ n =>
          induction k₂ using SimplexCategory.rec with
          | _ m =>
            dsimp only [types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply]
            apply hsp_inj
            cases m with
            | zero =>
              apply SSet.Path.ext₀
              have h1 : (X.spine 0 (sx.spineToSimplex (pathOfCA ((nerve C).map α F)))).vertex 0 =
                  (pathOfCA ((nerve C).map α F)).vertex 0 :=
                congrArg (fun p : X.Path 0 => p.vertex 0)
                  (sx.spine_spineToSimplex_apply (pathOfCA ((nerve C).map α F)))
              have h2 : (X.spine n (sx.spineToSimplex (pathOfCA F))).vertex (α.unop.toOrderHom 0) =
                  (pathOfCA F).vertex (α.unop.toOrderHom 0) :=
                congrArg (fun p : X.Path n => p.vertex (α.unop.toOrderHom 0))
                  (sx.spine_spineToSimplex_apply (pathOfCA F))
              have h2' : X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (α.unop.toOrderHom 0)).op
                    (sx.spineToSimplex (pathOfCA F)) =
                  (pathOfCA F).vertex (α.unop.toOrderHom 0) := by
                rwa [SSet.spine_vertex] at h2
              have h3 : (X.spine 0 (X.map α (sx.spineToSimplex (pathOfCA F)))).vertex 0 =
                  X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (α.unop.toOrderHom 0)).op
                    (sx.spineToSimplex (pathOfCA F)) := by
                rw [SSet.spine_vertex]
                change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
                  (X.map α.unop.op (sx.spineToSimplex (pathOfCA F))) = _
                rw [hmap_comp]
                exact congrArg (fun β : ⦋0⦌ ⟶ ⦋n⦌ => X.map β.op (sx.spineToSimplex (pathOfCA F)))
                  (by ext t; fin_cases t; rfl)
              change (X.spine 0 (sx.spineToSimplex (pathOfCA ((nerve C).map α F)))).vertex 0 =
                (X.spine 0 (X.map α (sx.spineToSimplex (pathOfCA F)))).vertex 0
              exact h1.trans (Eq.trans rfl (h3.trans h2').symm)
            | succ m =>
              apply SSet.Path.ext'
              intro i
              have h1 : (X.spine (m + 1) (sx.spineToSimplex (pathOfCA ((nerve C).map α F)))).arrow i =
                  (pathOfCA ((nerve C).map α F)).arrow i :=
                congrArg (fun p : X.Path (m + 1) => p.arrow i)
                  (sx.spine_spineToSimplex_apply (pathOfCA ((nerve C).map α F)))
              change (X.spine (m + 1) (sx.spineToSimplex (pathOfCA ((nerve C).map α F)))).arrow i =
                (X.spine (m + 1) (X.map α (sx.spineToSimplex (pathOfCA F)))).arrow i
              rw [h1, SSet.spine_arrow]
              change (F.map (homOfLE (α.unop.toOrderHom.monotone (Fin.castSucc_le_succ i)))).1 =
                X.map (SimplexCategory.mkOfSucc i).op (X.map α.unop.op (sx.spineToSimplex (pathOfCA F)))
              rw [hmap_comp, hcomp_hom F _ _ _]
              exact congrArg (fun β : ⦋1⦌ ⟶ ⦋n⦌ => X.map β.op (sx.spineToSimplex (pathOfCA F)))
                (by ext a; fin_cases a <;> rfl) }
  have hφ_iso : IsIso φ := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro ⟨k⟩
    induction k using SimplexCategory.rec with
    | _ n =>
      rw [isIso_iff_bijective]
      let eCA : ComposableArrows C n ≃ X.Path n :=
        { toFun := pathOfCA
          invFun := fun p =>
            let recMap : ∀ {a b : Fin (n + 1)}, a ≤ b → HomT (p.vertex a) (p.vertex b) :=
              fun {a b} hab => by
                refine ⟨X.map (mk1 hab).op (sx.spineToSimplex p), ?_, ?_⟩
                · have hv := congrArg (fun q : X.Path n => q.vertex a)
                    (sx.spine_spineToSimplex_apply p)
                  rw [SSet.spine_vertex] at hv
                  rw [← hv]
                  change X.map (SimplexCategory.δ (1 : Fin 2)).op
                    (X.map (mk1 hab).op (sx.spineToSimplex p)) = _
                  rw [hmap_comp]
                  exact congrArg (fun β : ⦋0⦌ ⟶ ⦋n⦌ => X.map β.op (sx.spineToSimplex p))
                    (by ext x; fin_cases x; rfl)
                · have hv := congrArg (fun q : X.Path n => q.vertex b)
                    (sx.spine_spineToSimplex_apply p)
                  rw [SSet.spine_vertex] at hv
                  rw [← hv]
                  change X.map (SimplexCategory.δ (0 : Fin 2)).op
                    (X.map (mk1 hab).op (sx.spineToSimplex p)) = _
                  rw [hmap_comp]
                  exact congrArg (fun β : ⦋0⦌ ⟶ ⦋n⦌ => X.map β.op (sx.spineToSimplex p))
                    (by ext x; fin_cases x; rfl)
            { obj := p.vertex
              map := fun f => recMap (leOfHom f)
              map_id := fun a => by
                apply Subtype.ext
                have hfac : mk1 (le_refl a) = SimplexCategory.σ (0 : Fin 1) ≫
                    SimplexCategory.const ⦋0⦌ ⦋n⦌ a := by ext x; fin_cases x <;> rfl
                change X.map (mk1 (le_refl a)).op (sx.spineToSimplex p) = (idH (p.vertex a)).1
                rw [hfac, op_comp, X.map_comp]
                change X.σ 0 (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op
                  (sx.spineToSimplex p)) = X.σ 0 (p.vertex a)
                congr 1
                have hv := congrArg (fun q : X.Path n => q.vertex a)
                  (sx.spine_spineToSimplex_apply p)
                rwa [SSet.spine_vertex] at hv
              map_comp := fun {a b c} f g => by
                apply Subtype.ext
                have hab : a ≤ b := leOfHom f
                have hbc : b ≤ c := leOfHom g
                have hτ : X.map (mk2H hab hbc).op (sx.spineToSimplex p) =
                    σ2 (recMap hab) (recMap hbc) := by
                  apply hsp_inj
                  apply SSet.Path.ext'
                  intro r; fin_cases r
                  · simp only [SSet.spine_arrow]; rw [hmk0]
                    change X.map (SimplexCategory.δ (2 : Fin 3)).op
                      (X.map (mk2H hab hbc).op (sx.spineToSimplex p)) = X.δ 2 (σ2 _ _)
                    rw [hσ2_δ2, hmap_comp]
                    exact congrArg (fun β : ⦋1⦌ ⟶ ⦋n⦌ => X.map β.op (sx.spineToSimplex p))
                      (by ext x; fin_cases x <;> rfl)
                  · simp only [SSet.spine_arrow]; rw [hmk1]
                    change X.map (SimplexCategory.δ (0 : Fin 3)).op
                      (X.map (mk2H hab hbc).op (sx.spineToSimplex p)) = X.δ 0 (σ2 _ _)
                    rw [hσ2_δ0, hmap_comp]
                    exact congrArg (fun β : ⦋1⦌ ⟶ ⦋n⦌ => X.map β.op (sx.spineToSimplex p))
                      (by ext x; fin_cases x <;> rfl)
                change X.map (mk1 (le_trans hab hbc)).op (sx.spineToSimplex p) =
                  X.δ 1 (σ2 (recMap hab) (recMap hbc))
                rw [← hτ]
                change _ = X.map (SimplexCategory.δ (1 : Fin 3)).op
                  (X.map (mk2H hab hbc).op (sx.spineToSimplex p))
                rw [hmap_comp]
                exact congrArg (fun β : ⦋1⦌ ⟶ ⦋n⦌ => X.map β.op (sx.spineToSimplex p))
                  (by ext x; fin_cases x <;> rfl) }
          left_inv := fun F => by
            dsimp only
            refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
            intro i j f
            apply Subtype.ext
            have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
            refine Eq.trans ?_ (congrArg Subtype.val (by
              show F.map f = eqToHom _ ≫ F.map f ≫ eqToHom _
              simp [eqToHom_refl]))
            change X.map (mk1 (leOfHom f)).op (sx.spineToSimplex (pathOfCA F)) = (F.map f).1
            rw [hf]
            exact (hcomp_hom F i j (leOfHom f)).symm
          right_inv := fun p => by
            cases n with
            | zero =>
              exact SSet.Path.ext₀ rfl
            | succ n =>
              apply SSet.Path.ext'
              intro i
              have hv := congrArg (fun q : X.Path (n + 1) => q.arrow i)
                (sx.spine_spineToSimplex_apply p)
              rw [SSet.spine_arrow] at hv
              change X.map (mk1 (Fin.castSucc_le_succ i)).op (sx.spineToSimplex p) = p.arrow i
              rw [← hv]
              exact congrArg (fun β : ⦋1⦌ ⟶ ⦋n + 1⦌ => X.map β.op (sx.spineToSimplex p))
                (by ext x; fin_cases x <;> rfl) }
      have hcomp : (φ.app (op ⦋n⦌) : ComposableArrows C n → X _⦋n⦌) = (sx.spineEquiv n).symm ∘ eCA :=
        rfl
      rw [hcomp]
      exact (sx.spineEquiv n).symm.bijective.comp eCA.bijective
  exact ⟨C, ⟨asIso φ⟩⟩

private def mkTop (α : Type 0) (t : TopologicalSpace α) : TopCat.{0} :=
  @TopCat.of α t

private lemma not_isLocallyPresentable_topCat : ¬ IsLocallyPresentable.{0} TopCat.{0} := by
  intro hLP
  obtain ⟨κ, hκ, hκLP⟩ := IsLocallyPresentable.exists_cardinal.{0} TopCat.{0}
  obtain ⟨P, hPsmall, hPsg, _⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator TopCat.{0} κ).mp hκLP
  have : Small.{0} (Subtype P) := hPsmall
  let ι : Type 0 := Shrink.{0} (Subtype P)
  let G : ι → TopCat.{0} := fun i => ((equivShrink (Subtype P)).symm i).1
  let lam : Cardinal.{0} := max (⨆ i : ι, Cardinal.mk (G i)) Cardinal.aleph0.{0}
  have hlam_inf : Cardinal.aleph0.{0} ≤ lam := le_max_right _ _
  have hG_le : ∀ (X : TopCat.{0}), P X → Cardinal.mk X ≤ lam := by
    intro X hX
    let i : ι := equivShrink (Subtype P) ⟨X, hX⟩
    have hi : G i = X := by simp [G, i]
    rw [← hi]
    exact (le_ciSup (Cardinal.bddAbove_of_small (s := Set.range fun j : ι => Cardinal.mk (G j)))
      i).trans (le_max_left _ _)
  let α : Type 0 := Set lam.out
  have hlam_lt : lam < Cardinal.mk α := by
    calc lam = Cardinal.mk lam.out := (Cardinal.mk_out lam).symm
      _ < 2 ^ Cardinal.mk lam.out := Cardinal.cantor _
      _ = Cardinal.mk α := Cardinal.mk_set.symm
  let tCofin : TopologicalSpace α :=
    { IsOpen := fun U => U = ∅ ∨ Cardinal.mk (Uᶜ : Set α) ≤ lam
      isOpen_univ := Or.inr (by simp)
      isOpen_inter := fun U V hU hV => by
        rcases hU with rfl | hU
        · exact Or.inl (Set.empty_inter V)
        · rcases hV with rfl | hV
          · exact Or.inl (Set.inter_empty U)
          · refine Or.inr ?_
            rw [Set.compl_inter]
            exact (Cardinal.mk_union_le _ _).trans (by
              calc Cardinal.mk (Uᶜ : Set α) + Cardinal.mk (Vᶜ : Set α)
                  ≤ lam + lam := add_le_add hU hV
                _ = lam := Cardinal.add_eq_self hlam_inf)
      isOpen_sUnion := fun S hS => by
        by_cases hne : ∃ U ∈ S, U ≠ ∅
        · obtain ⟨U, hUS, hUne⟩ := hne
          have hUc : Cardinal.mk (Uᶜ : Set α) ≤ lam := (hS U hUS).resolve_left hUne
          refine Or.inr ?_
          have hsub : ((⋃₀ S)ᶜ : Set α) ⊆ Uᶜ :=
            Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS)
          exact (Cardinal.mk_le_mk_of_subset hsub).trans hUc
        · push Not at hne
          left
          exact Set.sUnion_eq_empty.mpr hne }
  let Xd : TopCat.{0} := mkTop α ⊥
  let Xc : TopCat.{0} := mkTop α tCofin
  let m : Xd ⟶ Xc := TopCat.ofHom (X := Xd) (Y := Xc)
    { toFun := fun x => x
      continuous_toFun := continuous_def.mpr fun _ _ => trivial }
  have : Mono m := (TopCat.mono_iff_injective m).mpr fun _ _ h => h
  have hsurj : ∀ (Y : TopCat.{0}) (_ : P Y),
      Function.Surjective (fun f : Y ⟶ Xd => f ≫ m) := by
    intro Y hY f
    have hcont : @Continuous Y Xd Y.str Xd.str f.hom.toFun := by
      refine continuous_def.mpr fun S _ => ?_
      have hsing : ∀ a : Xc, IsOpen (f ⁻¹' {a}) := by
        intro a
        let U : Set Xc := (Set.range f \ {a})ᶜ
        have hUopen : IsOpen U := Or.inr (by
          have hsub : (Uᶜ : Set Xc) ⊆ Set.range f := by
            intro x hx
            exact (show x ∈ Set.range f \ {a} by rwa [compl_compl] at hx).1
          calc Cardinal.mk (Uᶜ : Set Xc)
              ≤ Cardinal.mk (Set.range f) := Cardinal.mk_le_mk_of_subset hsub
            _ ≤ Cardinal.mk Y := Cardinal.mk_range_le
            _ ≤ lam := hG_le Y hY)
        have hpre : f ⁻¹' U = f ⁻¹' {a} := by
          ext y; simp [U]
        rw [← hpre]
        exact f.hom.continuous_toFun.isOpen_preimage U hUopen
      have hS : (f.hom.toFun : Y → Xc) ⁻¹' S = ⋃ a ∈ S, f ⁻¹' {a} := by
        ext y; simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
        exact ⟨fun h => ⟨f y, h, rfl⟩, fun ⟨a, ha, he⟩ => by
          show f y ∈ S; rwa [he]⟩
      change IsOpen ((f.hom.toFun : Y → Xc) ⁻¹' S)
      rw [hS]
      exact isOpen_biUnion fun a _ => hsing a
    exact ⟨TopCat.ofHom (X := Y) (Y := Xd) ⟨f.hom.toFun, hcont⟩, by ext y; rfl⟩
  have : IsIso m := hPsg.isIso_of_mono m hsurj
  have hne : Nonempty α := by
    rw [← Cardinal.mk_ne_zero_iff]
    intro hz
    rw [hz] at hlam_lt
    exact not_lt_of_ge (by simp) hlam_lt
  let a0 : α := Classical.arbitrary α
  have hopen_inv : @IsOpen α tCofin {a0} := by
    have hcont_inv : Continuous (inv m).hom.toFun := (inv m).hom.continuous_toFun
    have hpre : (inv m) ⁻¹' {a0} = {a0} := by
      ext x
      have hx : (inv m).hom x = x :=
        congrArg (fun g : Xc ⟶ Xc => g.hom x) (IsIso.inv_hom_id m)
      change (inv m).hom x ∈ ({a0} : Set α) ↔ x ∈ ({a0} : Set α)
      rw [hx]
      rfl
    have hgoal : IsOpen ((inv m).hom.toFun ⁻¹' ({a0} : Set Xd)) :=
      hcont_inv.isOpen_preimage {a0} trivial
    change IsOpen ((inv m) ⁻¹' {a0}) at hgoal
    rw [hpre] at hgoal
    exact hgoal
  rcases hopen_inv with hemp | hcard
  · exact Set.singleton_ne_empty a0 hemp
  · have hle : Cardinal.mk α ≤ lam := by
      have h1 : (Set.univ : Set α) = {a0} ∪ {a0}ᶜ := by ext x; simp
      have hmk : Cardinal.mk α = Cardinal.mk (Set.univ : Set α) := Cardinal.mk_univ.symm
      rw [hmk, h1]
      exact (Cardinal.mk_union_le _ _).trans (by
        have hs : Cardinal.mk ({a0} : Set α) = 1 := Cardinal.mk_singleton a0
        rw [hs]
        calc 1 + Cardinal.mk ({a0}ᶜ : Set α)
            ≤ lam + lam := add_le_add (le_trans Cardinal.one_le_aleph0 hlam_inf) hcard
          _ = lam := Cardinal.add_eq_self hlam_inf)
    exact not_lt_of_ge hle hlam_lt

theorem OMA.solution : type_of% @OMA.S_mo_146516.main := by
  intro hreg
  have hCat : IsLocallyFinitelyPresentable.{0} Cat.{0, 0} := by
    have hW : ∀ ⦃X Y : SSet.{0}⦄ (f : X ⟶ Y), strictSegalW f →
        IsCardinalPresentable.{0} X Cardinal.aleph0.{0} ∧
          IsCardinalPresentable.{0} Y Cardinal.aleph0.{0} := by
      rintro _ _ _ ⟨k⟩
      exact ⟨inferInstance, inferInstance⟩
    have : MorphismProperty.IsSmall.{0} strictSegalW := by
      refine ⟨?_⟩
      have heq : strictSegalW.toSet =
          Set.range (fun k : ℕ => Arrow.mk (mySpine (k + 2)).ι) := by
        ext f
        simp only [MorphismProperty.mem_toSet_iff, strictSegalW, MorphismProperty.ofHoms_iff,
          Set.mem_range]
        exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
      rw [heq]
      exact small_range _
    have hLoc : IsCardinalLocallyPresentable.{0} strictSegalW.isLocal.FullSubcategory
        Cardinal.aleph0.{0} :=
      MorphismProperty.isLocallyPresentable_isLocal strictSegalW Cardinal.aleph0.{0} hW
    let R : Cat.{0, 0} ⥤ strictSegalW.isLocal.FullSubcategory :=
      ObjectProperty.lift strictSegalW.isLocal nerveFunctor (fun C =>
        (isLocal_iff_isStrictSegal (nerve C)).mpr inferInstance)
    have : R.Full := ⟨fun {C D} f =>
      ⟨nerveFunctor.preimage f.hom,
        ObjectProperty.hom_ext strictSegalW.isLocal (nerveFunctor.map_preimage f.hom)⟩⟩
    have : R.Faithful := ⟨fun {C D} {f g} h =>
      nerveFunctor.map_injective (congrArg (fun k => k.hom) h)⟩
    have : R.EssSurj := ⟨fun ⟨X, hX⟩ => by
      have : X.IsStrictSegal := (isLocal_iff_isStrictSegal X).mp hX
      obtain ⟨C, ⟨e⟩⟩ := cat_of_strictSegal X
      exact ⟨C, ⟨ObjectProperty.isoMk strictSegalW.isLocal e⟩⟩⟩
    let invR : strictSegalW.isLocal.FullSubcategory ⥤ Cat.{0, 0} :=
      { obj := fun Y => R.objPreimage Y
        map := fun {Y₁ Y₂} f =>
          R.preimage ((R.objObjPreimageIso Y₁).hom ≫ f ≫ (R.objObjPreimageIso Y₂).inv)
        map_id := fun Y => by
          apply R.map_injective; simp
        map_comp := fun {Y₁ Y₂ Y₃} f g => by
          apply R.map_injective; simp }
    let e : Cat.{0, 0} ≌ strictSegalW.isLocal.FullSubcategory :=
      CategoryTheory.Equivalence.mk R invR
        (NatIso.ofComponents (fun C => R.preimageIso (R.objObjPreimageIso (R.obj C)).symm)
          (fun {C D} f => by apply R.map_injective; simp [invR]))
        (NatIso.ofComponents (fun Y => R.objObjPreimageIso Y)
          (fun {Y₁ Y₂} f => by simp [invR]))
    exact e.symm.isCardinalLocallyPresentable Cardinal.aleph0.{0}
  exact ⟨hCat, fun hLFP => not_isLocallyPresentable_topCat ⟨Cardinal.aleph0.{0}, hreg, hLFP⟩,
    not_isLocallyPresentable_topCat⟩
