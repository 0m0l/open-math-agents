-- Credit: @longvvy
import OMAReductions.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H1_R1

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Metric Set Topology

namespace H2Proof

/-! ## Section 1: Standard simplices and concrete singular chain complex -/

abbrev Δ (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

noncomputable def faceFun {n : ℕ} (i : Fin (n + 2)) : Δ n → Δ (n + 1) :=
  stdSimplex.map (Fin.succAbove i)

noncomputable def faceMap {n : ℕ} (i : Fin (n + 2)) : C(Δ n, Δ (n + 1)) :=
  ⟨faceFun i, stdSimplex.continuous_map _⟩

lemma succAbove_succAbove_le {n : ℕ} {i j : Fin (n + 2)} (h : i.val ≤ j.val) (t : Fin (n + 1)) :
    j.succ.succAbove (i.succAbove t) = i.castSucc.succAbove (j.succAbove t) := by
  ext
  have hi := i.isLt
  have hj := j.isLt
  have ht := t.isLt
  by_cases h1 : t.castSucc < i
  · have h1v : t.val < i.val := h1
    have h2 : t.castSucc < j := by show t.val < j.val; omega
    have h3 : t.castSucc.castSucc < j.succ := by show t.val < j.val + 1; omega
    have h4 : t.castSucc.castSucc < i.castSucc := by show t.val < i.val; omega
    simp [Fin.succAbove, h1, h2, h3, h4]
  · have h1v : i.val ≤ t.val := not_lt.mp h1
    by_cases h2 : t.castSucc < j
    · have h2v : t.val < j.val := h2
      have h3 : t.succ.castSucc < j.succ := by show t.val + 1 < j.val + 1; omega
      have h4 : ¬ t.castSucc.castSucc < i.castSucc := by show ¬ t.val < i.val; omega
      simp [Fin.succAbove, h1, h2, h4]
    · have h2v : j.val ≤ t.val := not_lt.mp h2
      have h3 : ¬ t.succ.castSucc < j.succ := by show ¬ t.val + 1 < j.val + 1; omega
      have h4 : ¬ t.succ.castSucc < i.castSucc := by show ¬ t.val + 1 < i.val; omega
      have h5 : ¬ t.castSucc.succ < i.castSucc := by show ¬ t.val + 1 < i.val; omega
      simp [Fin.succAbove, h1, h2, h5]

lemma mem_support_mapDomain_of_inj {α β : Type*} {f : α → β}
    {x : α →₀ ℤ} {b : β} (hb : b ∈ (Finsupp.mapDomain f x).support) :
    ∃ a ∈ x.support, f a = b := by
  classical
  have := Finsupp.mapDomain_support hb
  simpa only [Finset.mem_image] using this

lemma faceMap_comp_faceMap {n : ℕ} {i j : Fin (n + 2)} (h : i.val ≤ j.val) :
    (faceMap (n := n + 1) j.succ).comp (faceMap (n := n) i) =
    (faceMap (n := n + 1) i.castSucc).comp (faceMap (n := n) j) := by
  ext s k
  change stdSimplex.map (Fin.succAbove j.succ) (stdSimplex.map (Fin.succAbove i) s) k =
         stdSimplex.map (Fin.succAbove i.castSucc) (stdSimplex.map (Fin.succAbove j) s) k
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  exact congrArg (fun φ => (stdSimplex.map φ s) k) (funext (succAbove_succAbove_le h))

abbrev SC (X : Type) [TopologicalSpace X] (n : ℕ) := C(Δ n, X) →₀ ℤ

noncomputable def sFace {X : Type} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 2)) (σ : C(Δ (n + 1), X)) : C(Δ n, X) :=
  σ.comp (faceMap i)

lemma sFace_sFace {X : Type} [TopologicalSpace X] {n : ℕ} (σ : C(Δ (n + 2), X)) {i j : Fin (n + 2)}
    (h : i.val ≤ j.val) :
    sFace i (sFace j.succ σ) = sFace j (sFace i.castSucc σ) := by
  ext s
  change σ ((faceMap j.succ).comp (faceMap i) s) = σ ((faceMap i.castSucc).comp (faceMap j) s)
  rw [faceMap_comp_faceMap h]

noncomputable def bdry {X : Type} [TopologicalSpace X] (n : ℕ) : SC X (n + 1) →ₗ[ℤ] SC X n :=
  Finsupp.linearCombination ℤ fun σ =>
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (sFace i σ) (1 : ℤ)

@[simp]
lemma bdry_single {X : Type} [TopologicalSpace X] (n : ℕ) (σ : C(Δ (n + 1), X)) :
    bdry n (Finsupp.single σ 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (sFace i σ) (1 : ℤ) := by
  simp [bdry]

lemma bdry_bdry {X : Type} [TopologicalSpace X] (n : ℕ) (x : SC X (n + 2)) :
    bdry n (bdry (n + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ (1 : ℤ) by simp,
      map_smul, map_smul]
    suffices bdry n (bdry (n + 1) (Finsupp.single σ 1)) = 0 by
      simpa [this] using congrArg (c • ·) this
    simp only [bdry_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
    have hsplit : ∀ (f : Fin (n + 3) → Fin (n + 2) → SC X n),
        ∑ j : Fin (n + 3), ∑ i : Fin (n + 2), f j i =
        ∑ p : Fin (n + 2) × Fin (n + 2),
          if p.1.val ≤ p.2.val then f p.2.succ p.1 + f p.1.castSucc p.2 else 0 := by
      intro f
      rw [Fintype.sum_prod_type]
      rw [show (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), f j i) =
          (∑ p : Fin (n + 3) × Fin (n + 2), f p.1 p.2) from
            (Fintype.sum_prod_type (fun p : Fin (n + 3) × Fin (n + 2) => f p.1 p.2)).symm]
      let S₁ : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ.filter (fun p => p.2.val < p.1.val)
      let S₂ : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ.filter (fun p => p.1.val ≤ p.2.val)
      have hpart : (∑ p : Fin (n + 3) × Fin (n + 2), f p.1 p.2) =
          ∑ p ∈ S₁, f p.1 p.2 + ∑ p ∈ S₂, f p.1 p.2 := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega)]
        congr 1; ext p; simp [lt_or_ge]
      rw [hpart]
      have h1 : ∑ p ∈ S₁, f p.1 p.2 =
          ∑ p : Fin (n + 2) × Fin (n + 2), if p.1.val ≤ p.2.val then f p.2.succ p.1 else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p hp => (p.2, p.1.pred (by
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            intro h; rw [h] at hp; simp at hp))) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          simp only [Fin.val_pred]; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Prod.mk.injEq] at heq
          refine Prod.ext ?_ heq.1
          have := congrArg Fin.succ heq.2
          simpa using this
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(q.2.succ, q.1), ?_, ?_⟩
          · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
          · ext <;> simp
        · intro p hp
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp
      have h2 : ∑ p ∈ S₂, f p.1 p.2 =
          ∑ p : Fin (n + 2) × Fin (n + 2), if p.1.val ≤ p.2.val then f p.1.castSucc p.2 else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p hp => (p.1.castPred (by
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            intro h; rw [h] at hp; simp at hp; omega), p.2)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          simp only [Fin.coe_castPred]; exact hp
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Prod.mk.injEq] at heq
          refine Prod.ext ?_ heq.2
          have := congrArg Fin.castSucc heq.1
          simpa using this
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(q.1.castSucc, q.2), ?_, ?_⟩
          · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]; exact hq
          · ext <;> simp
        · intro p hp
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp
      rw [h1, h2, ← Finset.sum_add_distrib,
        ← Fintype.sum_prod_type (fun p : Fin (n + 2) × Fin (n + 2) =>
          if p.1.val ≤ p.2.val then f p.2.succ p.1 + f p.1.castSucc p.2 else 0)]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    have := hsplit (fun j i => ((-1 : ℤ) ^ j.val * (-1 : ℤ) ^ i.val) •
      Finsupp.single (sFace i (sFace j σ)) 1)
    rw [this]
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hle
    · rw [sFace_sFace σ hle, Fin.val_succ, Fin.val_castSucc, ← add_smul]
      have hsign : (-1 : ℤ) ^ (p.2.val + 1) * (-1 : ℤ) ^ p.1.val +
          (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val = 0 := by ring
      rw [hsign, zero_smul]
    · rfl

noncomputable def pushSC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) : SC X n →ₗ[ℤ] SC Y n :=
  Finsupp.lmapDomain ℤ ℤ (fun σ => f.comp σ)

@[simp]
lemma pushSC_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) (σ : C(Δ n, X)) (c : ℤ) :
    pushSC f n (Finsupp.single σ c) = Finsupp.single (f.comp σ) c := by
  simp [pushSC]

@[simp]
lemma pushSC_id {X : Type} [TopologicalSpace X] (n : ℕ) (x : SC X n) :
    pushSC (ContinuousMap.id X) n x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single σ c => simp

lemma pushSC_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (x : SC X n) :
    pushSC g n (pushSC f n x) = pushSC (g.comp f) n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single σ c => simp [ContinuousMap.comp_assoc]

lemma bdry_pushSC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) (x : SC X (n + 1)) :
    bdry n (pushSC f (n + 1) x) = pushSC f n (bdry n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ (1 : ℤ) by simp,
      map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [pushSC_single, bdry_single, map_sum, map_smul]
    rfl

lemma pushSC_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (pushSC f n) :=
  Finsupp.mapDomain_injective fun σ₁ σ₂ h => by
    ext s; exact hf (DFunLike.congr_fun h s)

noncomputable def aug {X : Type} [TopologicalSpace X] : SC X 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => (1 : ℤ)

@[simp]
lemma aug_single {X : Type} [TopologicalSpace X] (σ : C(Δ 0, X)) :
    aug (Finsupp.single σ 1) = 1 := by
  simp [aug]

@[simp]
lemma aug_pushSC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : SC X 0) :
    aug (pushSC f 0 x) = aug x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, map_smul]
    simp only [pushSC_single, aug_single, map_smul, smul_eq_mul, mul_one]

lemma aug_bdry {X : Type} [TopologicalSpace X] (x : SC X 1) :
    aug (bdry 0 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, map_smul]
    simp [Fin.sum_univ_two]

/-! ## Section 2: Bridge to Mathlib's `singularHomologyFunctor` -/

section Bridge
open scoped Simplicial

lemma toSSetObjEquiv_δ {X : Type} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 2))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
    sFace i (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n + 1⦌) σ) := by
  ext s
  rfl

noncomputable def toSCMap (X : Type) [TopologicalSpace X] (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).X n ⟶
      ModuleCat.of ℤ (SC X n) :=
  Sigma.desc fun σ =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (SC X n)
      (Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌) σ) 1))

noncomputable def fromSCMap (X : Type) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.of ℤ (SC X n) ⟶
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).X n :=
  ModuleCat.ofHom (Finsupp.linearCombination ℤ fun τ =>
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm τ)).hom 1)

lemma fromSC_comp_toSC (X : Type) [TopologicalSpace X] (n : ℕ) :
    fromSCMap X n ≫ toSCMap X n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro τ
  apply LinearMap.ext_ring
  have h1 : (fromSCMap X n).hom (Finsupp.single τ 1) =
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm τ)).hom 1 := by
    let g : C(Δ n, X) → ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).X n :=
      fun τ => ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm τ)).hom 1
    change Finsupp.linearCombination ℤ g (Finsupp.single τ 1) = g τ
    rw [Finsupp.linearCombination_single]
    exact (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).X n).isModule.one_smul (g τ)
  change (toSCMap X n).hom ((fromSCMap X n).hom (Finsupp.single τ 1)) = Finsupp.single τ 1
  rw [h1]
  have h2 : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm τ) ≫ toSCMap X n =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (SC X n) (Finsupp.single τ 1)) := by
    change Limits.Sigma.ι _ _ ≫ Limits.Sigma.desc _ = _
    rw [Limits.Sigma.ι_desc]
    simp only [Equiv.apply_symm_apply]
  have h3 := congrArg (fun f => f.hom 1) h2
  simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using h3

lemma toSC_comp_fromSC (X : Type) [TopologicalSpace X] (n : ℕ) :
    toSCMap X n ≫ fromSCMap X n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have h1 : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫
      toSCMap X n =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (SC X n)
        (Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌) σ) 1)) :=
    Limits.Sigma.ι_desc _ σ
  have h2 := congrArg (fun f => f.hom 1) h1
  have h2' : (toSCMap X n).hom
      (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1) =
    Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌) σ) 1 := by
      simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using h2
  change (fromSCMap X n).hom ((toSCMap X n).hom
      (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1)) =
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1
  rw [h2']
  let g : C(Δ n, X) → ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).X n :=
    fun τ => ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm τ)).hom 1
  change Finsupp.linearCombination ℤ g
      (Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌) σ) 1) = _
  rw [Finsupp.linearCombination_single]
  refine ((((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).X n).isModule.one_smul _).trans ?_
  simp [g]

lemma d_comp_toSC (X : Type) [TopologicalSpace X] (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n ≫
      toSCMap X n =
    toSCMap X (n + 1) ≫ ModuleCat.ofHom (bdry n) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have hι : ∀ (k : ℕ) (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌),
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) τ ≫
        toSCMap X k =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (SC X k)
        (Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋k⦌) τ) 1)) := by
    intro k τ
    exact Limits.Sigma.ι_desc _ τ
  have hd : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n ≫
        toSCMap X n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (SC X n)
          (Finsupp.single (sFace i (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n + 1⦌) σ)) 1)) := by
    rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, hι n, toSSetObjEquiv_δ]
  have hr : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫
      toSCMap X (n + 1) ≫ ModuleCat.ofHom (bdry n) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (SC X n)
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          Finsupp.single (sFace i (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n + 1⦌) σ)) 1)) := by
    rw [← Category.assoc, hι (n + 1)]
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    simp
  rw [hd, hr]
  simp [ModuleCat.hom_sum, LinearMap.sum_apply, LinearMap.smul_apply]

lemma fromSC_comp_d (X : Type) [TopologicalSpace X] (n : ℕ) :
    fromSCMap X (n + 1) ≫
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n =
    ModuleCat.ofHom (bdry n) ≫ fromSCMap X n := by
  have h := congrArg (fun f => fromSCMap X (n + 1) ≫ f ≫ fromSCMap X n) (d_comp_toSC X n)
  rw [Category.assoc, Category.assoc, toSC_comp_fromSC, Category.comp_id,
    ← Category.assoc (fromSCMap X (n + 1)), fromSC_comp_toSC, Category.id_comp] at h
  exact h

lemma not_isZero_homology_of_nonboundary (X : Type) [TopologicalSpace X] (k : ℕ) (z : SC X (k + 1))
    (hz : bdry k z = 0) (hnb : ¬ ∃ w : SC X (k + 2), bdry (k + 1) w = z) :
    ¬ IsZero (((singularHomologyFunctor (ModuleCat ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  intro hzero
  let C := (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)
  have hex : C.ExactAt (k + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology C (k + 1)).mpr hzero
  have hexSC : (C.sc' (k + 2) (k + 1) k).Exact :=
    (HomologicalComplex.exactAt_iff' C (k + 2) (k + 1) k (by simp) (by simp)).mp hex
  have hker : ∀ x : C.X (k + 1), C.d (k + 1) k x = 0 → ∃ y : C.X (k + 2), C.d (k + 2) (k + 1) y = x := by
    exact (ShortComplex.moduleCat_exact_iff (C.sc' (k + 2) (k + 1) k)).mp hexSC
  let x := (fromSCMap X (k + 1)).hom z
  have hx : (C.d (k + 1) k).hom x = 0 := by
    change (fromSCMap X (k + 1) ≫ C.d (k + 1) k).hom z = 0
    rw [fromSC_comp_d]
    simp [hz]
  obtain ⟨y, hy⟩ := hker x hx
  apply hnb
  refine ⟨(toSCMap X (k + 2)).hom y, ?_⟩
  change (toSCMap X (k + 2) ≫ ModuleCat.ofHom (bdry (k + 1))).hom y = z
  rw [← d_comp_toSC X (k + 1)]
  change (toSCMap X (k + 1)).hom ((C.d (k + 2) (k + 1)).hom y) = z
  rw [hy]
  change (fromSCMap X (k + 1) ≫ toSCMap X (k + 1)).hom z = z
  rw [fromSC_comp_toSC]
  rfl

end Bridge

/-! ## Section 3: Affine chains, barycentric subdivision `S`, and homotopy `T` -/

abbrev AffSimp (k n : ℕ) := Fin (n + 1) → Δ k
abbrev AffChain (k n : ℕ) := AffSimp k n →₀ ℤ

def affFace {k n : ℕ} (i : Fin (n + 2)) (v : AffSimp k (n + 1)) : AffSimp k n :=
  v ∘ Fin.succAbove i

lemma affFace_affFace {k n : ℕ} (v : AffSimp k (n + 2)) {i j : Fin (n + 2)}
    (h : i.val ≤ j.val) :
    affFace i (affFace j.succ v) = affFace j (affFace i.castSucc v) := by
  funext t
  change v (j.succ.succAbove (i.succAbove t)) = v (i.castSucc.succAbove (j.succAbove t))
  rw [succAbove_succAbove_le h t]

noncomputable def affBdry {k : ℕ} (n : ℕ) : AffChain k (n + 1) →ₗ[ℤ] AffChain k n :=
  Finsupp.linearCombination ℤ fun v =>
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (affFace i v) (1 : ℤ)

@[simp]
lemma affBdry_single {k : ℕ} (n : ℕ) (v : AffSimp k (n + 1)) :
    affBdry n (Finsupp.single v 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (affFace i v) (1 : ℤ) := by
  simp [affBdry]

lemma affBdry_affBdry {k : ℕ} (n : ℕ) (α : AffChain k (n + 2)) :
    affBdry n (affBdry (n + 1) α) = 0 := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul]
    suffices affBdry n (affBdry (n + 1) (Finsupp.single v 1)) = 0 by
      simpa [this] using congrArg (c • ·) this
    simp only [affBdry_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
    have hsplit : ∀ (f : Fin (n + 3) → Fin (n + 2) → AffChain k n),
        ∑ j : Fin (n + 3), ∑ i : Fin (n + 2), f j i =
        ∑ p : Fin (n + 2) × Fin (n + 2),
          if p.1.val ≤ p.2.val then f p.2.succ p.1 + f p.1.castSucc p.2 else 0 := by
      intro f
      rw [show (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), f j i) =
          (∑ p : Fin (n + 3) × Fin (n + 2), f p.1 p.2) from
            (Fintype.sum_prod_type (fun p : Fin (n + 3) × Fin (n + 2) => f p.1 p.2)).symm]
      let S₁ : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ.filter (fun p => p.2.val < p.1.val)
      let S₂ : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ.filter (fun p => p.1.val ≤ p.2.val)
      have hpart : (∑ p : Fin (n + 3) × Fin (n + 2), f p.1 p.2) =
          ∑ p ∈ S₁, f p.1 p.2 + ∑ p ∈ S₂, f p.1 p.2 := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega)]
        congr 1; ext p; simp [lt_or_ge]
      rw [hpart]
      have h1 : ∑ p ∈ S₁, f p.1 p.2 =
          ∑ p : Fin (n + 2) × Fin (n + 2), if p.1.val ≤ p.2.val then f p.2.succ p.1 else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p hp => (p.2, p.1.pred (by
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            intro h; rw [h] at hp; simp at hp))) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          simp only [Fin.val_pred]; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (by simpa using congrArg Fin.succ heq.2) heq.1
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(q.2.succ, q.1), ?_, ?_⟩
          · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
          · ext <;> simp
        · intro p _; simp
      have h2 : ∑ p ∈ S₂, f p.1 p.2 =
          ∑ p : Fin (n + 2) × Fin (n + 2), if p.1.val ≤ p.2.val then f p.1.castSucc p.2 else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p hp => (p.1.castPred (by
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            intro h; rw [h] at hp; simp at hp; omega), p.2)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          simp only [Fin.coe_castPred]; exact hp
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (by simpa using congrArg Fin.castSucc heq.1) heq.2
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(q.1.castSucc, q.2), ?_, ?_⟩
          · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]; exact hq
          · ext <;> simp
        · intro p _; simp
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    rw [hsplit]
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hle
    · rw [affFace_affFace v hle, Fin.val_succ, Fin.val_castSucc, ← add_smul]
      have hsign : (-1 : ℤ) ^ (p.2.val + 1) * (-1 : ℤ) ^ p.1.val +
          (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val = 0 := by ring
      rw [hsign, zero_smul]
    · rfl

noncomputable def affAug {k : ℕ} : AffChain k 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => (1 : ℤ)

@[simp]
lemma affAug_single {k : ℕ} (v : AffSimp k 0) :
    affAug (Finsupp.single v 1) = 1 := by
  simp [affAug]

lemma affAug_affBdry {k : ℕ} (α : AffChain k 1) :
    affAug (affBdry 0 α) = 0 := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul]
    simp [Fin.sum_univ_two]

noncomputable def affCone {k : ℕ} (b : Δ k) (n : ℕ) : AffChain k n →ₗ[ℤ] AffChain k (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ (fun v : AffSimp k n => Fin.cons b v)

@[simp]
lemma affCone_single {k : ℕ} (b : Δ k) (n : ℕ) (v : AffSimp k n) :
    affCone b n (Finsupp.single v 1) = Finsupp.single (Fin.cons b v) 1 := by
  simp [affCone]

lemma affCone_eq_mapDomain {k : ℕ} (b : Δ k) (n : ℕ) (α : AffChain k n) :
    affCone b n α = Finsupp.mapDomain (fun v : AffSimp k n => Fin.cons b v) α := by
  rfl

lemma affFace_zero_cons {k n : ℕ} (b : Δ k) (v : AffSimp k n) :
    affFace 0 (Fin.cons b v) = v := by
  ext i; simp [affFace]

lemma affFace_succ_cons {k n : ℕ} (b : Δ k) (v : AffSimp k (n + 1)) (i : Fin (n + 2)) :
    affFace i.succ (Fin.cons b v) = Fin.cons b (affFace i v) := by
  ext j
  cases j using Fin.cases with
  | zero => simp [affFace]
  | succ t => simp [affFace, Fin.succ_succAbove_succ]

lemma affCone_bdry_zero {k : ℕ} (b : Δ k) (α : AffChain k 0) :
    affBdry 0 (affCone b 0 α) = α - affAug α • Finsupp.single (fun _ => b) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg, add_smul]; abel
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
    have hbase : affBdry 0 (affCone b 0 (Finsupp.single v 1)) =
        Finsupp.single v 1 - Finsupp.single (fun _ => b) 1 := by
      rw [affCone_single, affBdry_single, Fin.sum_univ_two, affFace_zero_cons]
      have h1 : affFace 1 (Fin.cons b v) = (fun _ : Fin 1 => b) := by
        funext i; simp [affFace, Fin.eq_zero i]
      rw [h1]
      simp [sub_eq_add_neg]
    rw [hbase, affAug_single, smul_eq_mul, mul_one, smul_sub]

lemma affCone_bdry_succ {k : ℕ} (b : Δ k) (n : ℕ) (α : AffChain k (n + 1)) :
    affBdry (n + 1) (affCone b (n + 1) α) = α - affCone b n (affBdry n α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]; abel
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
    have hbase : affBdry (n + 1) (affCone b (n + 1) (Finsupp.single v 1)) =
        Finsupp.single v 1 - affCone b n (affBdry n (Finsupp.single v 1)) := by
      simp only [affCone_single, affBdry_single, map_sum, map_smul]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, affFace_zero_cons, Fin.val_succ, pow_succ,
        mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, affFace_succ_cons]
      abel
    rw [hbase, smul_sub, ← map_smul]

/-- Barycenter of an affine simplex `v : Fin (n + 1) → Δ k`. -/
noncomputable def bary {k n : ℕ} (v : AffSimp k n) : Δ k :=
  ⟨fun c => (∑ i : Fin (n + 1), v i c) / (n + 1 : ℝ),
    ⟨fun c => div_nonneg (Finset.sum_nonneg fun i _ => (v i).2.1 c) (by positivity), by
      rw [← Finset.sum_div, Finset.sum_comm]
      have : ∑ i : Fin (n + 1), ∑ c : Fin (k + 1), v i c = (n + 1 : ℝ) := by
        simp [stdSimplex.sum_eq_one]
      rw [this, div_self (by positivity)]⟩⟩

/-- Realization of an affine simplex `v : Fin (n + 1) → Δ k` as a continuous map `Δ n → Δ k`. -/
noncomputable def realizeAffFun {k n : ℕ} (v : AffSimp k n) (s : Δ n) : Δ k :=
  ⟨fun c => ∑ i : Fin (n + 1), s i * v i c,
    ⟨fun c => Finset.sum_nonneg fun i _ => mul_nonneg (s.2.1 i) ((v i).2.1 c), by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]
      exact s.2.2⟩⟩

noncomputable def realizeAff {k n : ℕ} (v : AffSimp k n) : C(Δ n, Δ k) :=
  ⟨realizeAffFun v, by
    refine Continuous.subtype_mk (continuous_pi fun c => ?_) _
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩

lemma realizeAff_vertex {k n : ℕ} (v : AffSimp k n) (i : Fin (n + 1)) :
    realizeAff v (stdSimplex.vertex i) = v i := by
  ext c
  change ∑ j : Fin (n + 1), (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j * v j c = v i c
  simp [Pi.single_apply]

lemma faceMap_apply_eq_sum {n : ℕ} (i : Fin (n + 2)) (s : Δ n) (j : Fin (n + 2)) :
    faceMap i s j = ∑ u ∈ Finset.univ.filter (fun u : Fin (n + 1) => i.succAbove u = j), s u := by
  change FunOnFinite.linearMap ℝ ℝ (Fin.succAbove i) s j = _
  simp [FunOnFinite.linearMap_apply_apply]

lemma realizeAff_comp_faceMap {k n : ℕ} (v : AffSimp k (n + 1)) (i : Fin (n + 2)) :
    (realizeAff v).comp (faceMap i) = realizeAff (affFace i v) := by
  ext s c
  change ∑ j : Fin (n + 2), faceMap i s j * v j c =
         ∑ t : Fin (n + 1), s t * v (i.succAbove t) c
  rw [Fin.sum_univ_succAbove _ i]
  have hzero : faceMap i s i = 0 := by
    rw [faceMap_apply_eq_sum]; simp [Fin.succAbove_ne]
  rw [hzero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [faceMap_apply_eq_sum]
  have : (Finset.univ.filter fun u : Fin (n + 1) => i.succAbove u = i.succAbove t) = {t} := by
    ext u; simp [Fin.succAbove_right_injective.eq_iff]
  rw [this, Finset.sum_singleton]

lemma realizeAff_comp_map {k₁ k₂ n : ℕ} (w : AffSimp k₁ k₂) (v : AffSimp k₂ n) :
    (realizeAff w).comp (realizeAff v) = realizeAff (fun i => realizeAff w (v i)) := by
  ext s c
  change ∑ j : Fin (k₂ + 1), (∑ i : Fin (n + 1), s i * v i j) * w j c =
         ∑ i : Fin (n + 1), s i * (∑ j : Fin (k₂ + 1), v i j * w j c)
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Push an affine chain on `Δ k` along a continuous map `σ : C(Δ k, X)`. -/
noncomputable def evalAff {X : Type} [TopologicalSpace X] {k n : ℕ} (σ : C(Δ k, X)) : AffChain k n →ₗ[ℤ] SC X n :=
  Finsupp.linearCombination ℤ fun v => Finsupp.single (σ.comp (realizeAff v)) (1 : ℤ)

@[simp]
lemma evalAff_single {X : Type} [TopologicalSpace X] {k n : ℕ} (σ : C(Δ k, X)) (v : AffSimp k n) :
    evalAff σ (Finsupp.single v 1) = Finsupp.single (σ.comp (realizeAff v)) 1 := by
  simp [evalAff]

lemma bdry_evalAff {X : Type} [TopologicalSpace X] {k n : ℕ} (σ : C(Δ k, X)) (α : AffChain k (n + 1)) :
    bdry n (evalAff σ α) = evalAff σ (affBdry n α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [evalAff_single, bdry_single, affBdry_single, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ) ^ i.val • ·) ?_
    have hc : sFace i (σ.comp (realizeAff v)) = σ.comp (realizeAff (affFace i v)) := by
      apply ContinuousMap.ext; intro s
      change σ ((realizeAff v).comp (faceMap i) s) = σ (realizeAff (affFace i v) s)
      rw [realizeAff_comp_faceMap]
    rw [hc]

lemma pushSC_evalAff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k n : ℕ} (f : C(X, Y)) (σ : C(Δ k, X)) (α : AffChain k n) :
    pushSC f n (evalAff σ α) = evalAff (f.comp σ) α := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
    simp [ContinuousMap.comp_assoc]

/-- Push an affine chain along an affine map `realizeAff w : Δ m → Δ k`. -/
noncomputable def mapAff {k m n : ℕ} (w : AffSimp k m) : AffChain m n →ₗ[ℤ] AffChain k n :=
  Finsupp.lmapDomain ℤ ℤ (fun v i => realizeAff w (v i))

@[simp]
lemma mapAff_single {k m n : ℕ} (w : AffSimp k m) (v : AffSimp m n) (c : ℤ) :
    mapAff w (Finsupp.single v c) = Finsupp.single (fun i => realizeAff w (v i)) c := by
  simp [mapAff]

lemma evalAff_mapAff {X : Type} [TopologicalSpace X] {k m n : ℕ} (σ : C(Δ k, X)) (w : AffSimp k m) (α : AffChain m n) :
    evalAff σ (mapAff w α) = evalAff (σ.comp (realizeAff w)) α := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
    simp only [mapAff_single, evalAff_single]
    have hc : σ.comp (realizeAff (fun i => realizeAff w (v i))) =
        (σ.comp (realizeAff w)).comp (realizeAff v) := by
      apply ContinuousMap.ext; intro s
      change σ (realizeAff (fun i => realizeAff w (v i)) s) = σ ((realizeAff w).comp (realizeAff v) s)
      rw [realizeAff_comp_map]
    rw [hc]

lemma realizeAff_bary {k m n : ℕ} (w : AffSimp k m) (v : AffSimp m n) :
    realizeAff w (bary v) = bary (fun i => realizeAff w (v i)) := by
  ext c
  change ∑ j : Fin (m + 1), ((∑ i : Fin (n + 1), v i j) / (n + 1 : ℝ)) * w j c =
         (∑ i : Fin (n + 1), ∑ j : Fin (m + 1), v i j * w j c) / (n + 1 : ℝ)
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  exact Finset.sum_comm

lemma mapAff_affCone {k m n : ℕ} (w : AffSimp k m) (b : Δ m) (α : AffChain m n) :
    mapAff w (affCone b n α) = affCone (realizeAff w b) n (mapAff w α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
    simp only [affCone_single, mapAff_single]
    have hv : (fun i => realizeAff w (Fin.cons (α := fun _ => Δ m) b v i)) =
        Fin.cons (realizeAff w b) (fun i => realizeAff w (v i)) := by
      funext i; cases i using Fin.cases <;> simp
    rw [hv, map_smul, affCone_single]

lemma mapAff_affBdry {k m n : ℕ} (w : AffSimp k m) (α : AffChain m (n + 1)) :
    mapAff w (affBdry n α) = affBdry n (mapAff w α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
    simp only [affBdry_single, mapAff_single, map_sum, map_smul]
    rfl

/-- Barycentric subdivision operator `S` on affine chains. -/
noncomputable def affS {k : ℕ} : ∀ n : ℕ, AffChain k n →ₗ[ℤ] AffChain k n
  | 0 => LinearMap.id
  | n + 1 =>
    Finsupp.linearCombination ℤ fun v =>
      affCone (bary v) n (affS n (affBdry n (Finsupp.single v 1)))

@[simp]
lemma affS_zero {k : ℕ} (α : AffChain k 0) : affS 0 α = α := rfl

lemma affS_succ_single {k : ℕ} (n : ℕ) (v : AffSimp k (n + 1)) :
    affS (n + 1) (Finsupp.single v 1) =
      affCone (bary v) n (affS n (affBdry n (Finsupp.single v 1))) := by
  simp [affS]

lemma affBdry_affS {k : ℕ} : ∀ (n : ℕ) (α : AffChain k (n + 1)),
    affBdry n (affS (n + 1) α) = affS n (affBdry n α)
  | 0, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single v c =>
      rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
      congr 1
      rw [affS_succ_single, affCone_bdry_zero, affS_zero, affAug_affBdry]
      simp
  | n + 1, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single v c =>
      rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
      rw [affS_succ_single, affCone_bdry_succ, affBdry_affS n, affBdry_affBdry]
      simp

lemma mapAff_affS {k m : ℕ} (w : AffSimp k m) : ∀ (n : ℕ) (α : AffChain m n),
    mapAff w (affS n α) = affS n (mapAff w α)
  | 0, α => rfl
  | n + 1, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single v c =>
      rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
      rw [affS_succ_single, mapAff_affCone, mapAff_affS w n, mapAff_affBdry, mapAff_single,
        realizeAff_bary, map_smul, affS_succ_single]

/-- Barycentric subdivision chain homotopy `T` on affine chains. -/
noncomputable def affT {k : ℕ} : ∀ n : ℕ, AffChain k n →ₗ[ℤ] AffChain k (n + 1)
  | 0 => 0
  | n + 1 =>
    Finsupp.linearCombination ℤ fun v =>
      affCone (bary v) (n + 1)
        (Finsupp.single v 1 - affS (n + 1) (Finsupp.single v 1) -
          affT n (affBdry n (Finsupp.single v 1)))

@[simp]
lemma affT_zero {k : ℕ} (α : AffChain k 0) : affT 0 α = 0 := rfl

lemma affT_succ_single {k : ℕ} (n : ℕ) (v : AffSimp k (n + 1)) :
    affT (n + 1) (Finsupp.single v 1) =
      affCone (bary v) (n + 1)
        (Finsupp.single v 1 - affS (n + 1) (Finsupp.single v 1) -
          affT n (affBdry n (Finsupp.single v 1))) := by
  simp [affT]

lemma affT_homotopy_zero {k : ℕ} (α : AffChain k 0) :
    affBdry 0 (affT 0 α) = α - affS 0 α := by
  simp

lemma affT_homotopy_succ {k : ℕ} : ∀ (n : ℕ) (α : AffChain k (n + 1)),
    affBdry (n + 1) (affT (n + 1) α) + affT n (affBdry n α) = α - affS (n + 1) α
  | 0, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add]
      calc _ = (affBdry 1 (affT 1 f) + affT 0 (affBdry 0 f)) +
               (affBdry 1 (affT 1 g) + affT 0 (affBdry 0 g)) := by abel
        _ = (f - affS 1 f) + (g - affS 1 g) := by rw [hf, hg]
        _ = _ := by abel
    | single v c =>
      rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul,
        map_smul, map_smul]
      simp only [affT_zero, affT_succ_single, affCone_bdry_succ, affBdry_affS,
        affS_zero, map_sub, map_zero, smul_zero, add_zero]
      rw [← smul_sub]
      congr 1; abel
  | n + 1, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add]
      calc _ = (affBdry (n + 1 + 1) (affT (n + 1 + 1) f) + affT (n + 1) (affBdry (n + 1) f)) +
               (affBdry (n + 1 + 1) (affT (n + 1 + 1) g) + affT (n + 1) (affBdry (n + 1) g)) := by abel
        _ = (f - affS (n + 1 + 1) f) + (g - affS (n + 1 + 1) g) := by rw [hf, hg]
        _ = _ := by abel
    | single v c =>
      rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
      have hcycle : affBdry (n + 1)
          (Finsupp.single v 1 - affS (n + 2) (Finsupp.single v 1) -
            affT (n + 1) (affBdry (n + 1) (Finsupp.single v 1))) = 0 := by
        simp only [map_sub, affBdry_affS]
        have ih := affT_homotopy_succ n (affBdry (n + 1) (Finsupp.single v 1))
        rw [affBdry_affBdry, map_zero, add_zero] at ih
        rw [ih, sub_self]
      have hbdry := affCone_bdry_succ (bary v) (n + 1)
        (Finsupp.single v 1 - affS (n + 2) (Finsupp.single v 1) -
          affT (n + 1) (affBdry (n + 1) (Finsupp.single v 1)))
      rw [hcycle, map_zero, sub_zero] at hbdry
      simp only [affT_succ_single, hbdry, map_smul]
      rw [← smul_add, ← smul_sub]
      congr 1; abel

lemma mapAff_affT {k m : ℕ} (w : AffSimp k m) : ∀ (n : ℕ) (α : AffChain m n),
    mapAff w (affT n α) = affT n (mapAff w α)
  | 0, α => by simp
  | n + 1, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single v c =>
      rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
      rw [affT_succ_single, mapAff_affCone,
        map_sub, map_sub, map_sub, mapAff_single, mapAff_affS w (n + 1), mapAff_affT w n,
        mapAff_affBdry, mapAff_single, realizeAff_bary, map_smul, affT_succ_single, ← map_sub]

/-- Identity affine `n`-simplex on `Δ n`. -/
def idAff (n : ℕ) : AffSimp n n := stdSimplex.vertex

lemma realizeAff_idAff (n : ℕ) : realizeAff (idAff n) = ContinuousMap.id (Δ n) := by
  ext s c
  change ∑ i : Fin (n + 1), s i * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) c = s c
  simp [Pi.single_apply]

/-- Singular barycentric subdivision `subdiv` and chain homotopy `subdivH`. -/
noncomputable def subdiv {X : Type} [TopologicalSpace X] (n : ℕ) : SC X n →ₗ[ℤ] SC X n :=
  Finsupp.linearCombination ℤ fun σ => evalAff σ (affS n (Finsupp.single (idAff n) 1))

noncomputable def subdivH {X : Type} [TopologicalSpace X] (n : ℕ) : SC X n →ₗ[ℤ] SC X (n + 1) :=
  Finsupp.linearCombination ℤ fun σ => evalAff σ (affT n (Finsupp.single (idAff n) 1))

@[simp]
lemma subdiv_single {X : Type} [TopologicalSpace X] (n : ℕ) (σ : C(Δ n, X)) :
    subdiv n (Finsupp.single σ 1) = evalAff σ (affS n (Finsupp.single (idAff n) 1)) := by
  simp [subdiv]

@[simp]
lemma subdivH_single {X : Type} [TopologicalSpace X] (n : ℕ) (σ : C(Δ n, X)) :
    subdivH n (Finsupp.single σ 1) = evalAff σ (affT n (Finsupp.single (idAff n) 1)) := by
  simp [subdivH]

lemma subdiv_evalAff {X : Type} [TopologicalSpace X] {k n : ℕ} (σ : C(Δ k, X)) (α : AffChain k n) :
    subdiv n (evalAff σ α) = evalAff σ (affS n α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [show subdiv n (evalAff σ (Finsupp.single v 1)) =
        evalAff σ (affS n (Finsupp.single v 1)) by
      rw [evalAff_single, subdiv_single, ← evalAff_mapAff, mapAff_affS, mapAff_single]
      have hvv : (fun i => realizeAff v (idAff n i)) = v := funext fun i => realizeAff_vertex v i
      rw [hvv]]

lemma subdivH_evalAff {X : Type} [TopologicalSpace X] {k n : ℕ} (σ : C(Δ k, X)) (α : AffChain k n) :
    subdivH n (evalAff σ α) = evalAff σ (affT n α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [show subdivH n (evalAff σ (Finsupp.single v 1)) =
        evalAff σ (affT n (Finsupp.single v 1)) by
      rw [evalAff_single, subdivH_single, ← evalAff_mapAff, mapAff_affT, mapAff_single]
      have hvv : (fun i => realizeAff v (idAff n i)) = v := funext fun i => realizeAff_vertex v i
      rw [hvv]]

lemma bdry_subdiv {X : Type} [TopologicalSpace X] (n : ℕ) (x : SC X (n + 1)) :
    bdry n (subdiv (n + 1) x) = subdiv n (bdry n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hσ : Finsupp.single σ 1 = evalAff σ (Finsupp.single (idAff (n + 1)) 1) := by
      simp [realizeAff_idAff]
    rw [hσ, subdiv_evalAff, bdry_evalAff, affBdry_affS, bdry_evalAff, subdiv_evalAff]

lemma subdivH_homotopy_zero {X : Type} [TopologicalSpace X] (x : SC X 0) :
    bdry 0 (subdivH 0 x) = x - subdiv 0 x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]; abel
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    have hσ : Finsupp.single σ 1 = evalAff σ (Finsupp.single (idAff 0) 1) := by
      simp [realizeAff_idAff]
    rw [hσ, subdivH_evalAff, bdry_evalAff, affT_homotopy_zero, map_sub, subdiv_evalAff]

lemma subdivH_homotopy_succ {X : Type} [TopologicalSpace X] (n : ℕ) (x : SC X (n + 1)) :
    bdry (n + 1) (subdivH (n + 1) x) + subdivH n (bdry n x) = x - subdiv (n + 1) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add]
    calc _ = (bdry (n + 1) (subdivH (n + 1) f) + subdivH n (bdry n f)) +
             (bdry (n + 1) (subdivH (n + 1) g) + subdivH n (bdry n g)) := by abel
      _ = (f - subdiv (n + 1) f) + (g - subdiv (n + 1) g) := by rw [hf, hg]
      _ = _ := by abel
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, map_smul, map_smul,
      map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    have hσ : Finsupp.single σ 1 = evalAff σ (Finsupp.single (idAff (n + 1)) 1) := by
      simp [realizeAff_idAff]
    rw [hσ, subdivH_evalAff, bdry_evalAff, bdry_evalAff, subdivH_evalAff, subdiv_evalAff,
      ← map_add, affT_homotopy_succ, map_sub]

lemma subdiv_iter_evalAff {X : Type} [TopologicalSpace X] {k n : ℕ} (σ : C(Δ k, X)) (m : ℕ) (α : AffChain k n) :
    (subdiv n)^[m] (evalAff σ α) = evalAff σ ((affS n)^[m] α) := by
  induction m generalizing α with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply, subdiv_evalAff, ih]

/-! ## Section 4: Diameter shrinking & Lebesgue number lemma -/

def HasDiamLE {k n : ℕ} (r : ℝ) (v : AffSimp k n) : Prop :=
  ∀ i j : Fin (n + 1), dist (v i) (v j) ≤ r

lemma dist_stdSimplex_iff {k : ℕ} (x y : Δ k) {r : ℝ} (hr : 0 ≤ r) :
    dist x y ≤ r ↔ ∀ c : Fin (k + 1), |x c - y c| ≤ r := by
  change dist (x : Fin (k + 1) → ℝ) y ≤ r ↔ _
  rw [dist_pi_le_iff hr]
  simp [Real.dist_eq]

lemma hasDiamLE_realizeAff {k n : ℕ} {r : ℝ} (hr : 0 ≤ r) {v : AffSimp k n} (hv : HasDiamLE r v)
    (s t : Δ n) : dist (realizeAff v s) (realizeAff v t) ≤ r := by
  rw [dist_stdSimplex_iff _ _ hr]
  intro c
  have h1 : realizeAff v s c = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), s i * t j * v i c := by
    change ∑ i : Fin (n + 1), s i * v i c = _
    refine Finset.sum_congr rfl fun i _ => ?_
    calc s i * v i c = s i * (∑ j : Fin (n + 1), t j) * v i c := by rw [stdSimplex.sum_eq_one t, mul_one]
      _ = ∑ j : Fin (n + 1), s i * t j * v i c := by rw [Finset.mul_sum, Finset.sum_mul]
  have h2 : realizeAff v t c = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), s i * t j * v j c := by
    rw [Finset.sum_comm]
    change ∑ j : Fin (n + 1), t j * v j c = _
    refine Finset.sum_congr rfl fun j _ => ?_
    calc t j * v j c = (∑ i : Fin (n + 1), s i) * t j * v j c := by rw [stdSimplex.sum_eq_one s, one_mul]
      _ = ∑ i : Fin (n + 1), s i * t j * v j c := by rw [Finset.sum_mul, Finset.sum_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin (n + 1), (∑ j : Fin (n + 1), s i * t j * v i c -
          ∑ j : Fin (n + 1), s i * t j * v j c)|
      ≤ ∑ i : Fin (n + 1), |∑ j : Fin (n + 1), s i * t j * (v i c - v j c)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ => congrArg abs ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), s i * t j * r := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (show 0 ≤ s i * t j from mul_nonneg (s.2.1 i) (t.2.1 j))]
        exact mul_le_mul_of_nonneg_left ((dist_stdSimplex_iff _ _ hr).mp (hv i j) c)
          (mul_nonneg (s.2.1 i) (t.2.1 j))
    _ = r := by
        calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), s i * t j * r
            = ∑ i : Fin (n + 1), s i * ((∑ j : Fin (n + 1), t j) * r) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ i : Fin (n + 1), s i) * r := by
              rw [stdSimplex.sum_eq_one t, one_mul, Finset.sum_mul]
          _ = r := by rw [stdSimplex.sum_eq_one s, one_mul]

lemma dist_bary_vertex_le {k n : ℕ} {r : ℝ} (hr : 0 ≤ r) {v : AffSimp k n} (hv : HasDiamLE r v)
    (i : Fin (n + 1)) : dist (bary v) (v i) ≤ ((n : ℝ) / (n + 1 : ℝ)) * r := by
  rw [dist_stdSimplex_iff _ _ (by positivity)]
  intro c
  have heq : bary v c - v i c = (∑ j : Fin (n + 1), (v j c - v i c)) / (n + 1 : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ (by positivity)]
    rfl
  rw [heq, abs_div, abs_of_pos (show (0 : ℝ) < n + 1 by positivity)]
  calc |∑ j : Fin (n + 1), (v j c - v i c)| / (n + 1 : ℝ)
      ≤ (∑ j : Fin (n + 1), |v j c - v i c|) / (n + 1 : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((n : ℝ) * r) / (n + 1 : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [sub_self, abs_zero, zero_add]
        calc ∑ j ∈ Finset.univ.erase i, |v j c - v i c|
            ≤ ∑ _j ∈ Finset.univ.erase i, r :=
              Finset.sum_le_sum fun j _ => (dist_stdSimplex_iff _ _ hr).mp (hv j i) c
          _ = (n : ℝ) * r := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              simp
    _ = ((n : ℝ) / (n + 1 : ℝ)) * r := by ring

lemma affS_support_subset_range {k : ℕ} :
    ∀ (n : ℕ) (v : AffSimp k n) (w : AffSimp k n),
      w ∈ (affS n (Finsupp.single v 1)).support →
      ∀ j : Fin (n + 1), ∃ s : Δ n, realizeAff v s = w j
  | 0, v, w, hw, j => by
    rw [affS_zero] at hw
    have heq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst heq
    exact ⟨stdSimplex.vertex j, realizeAff_vertex w j⟩
  | n + 1, v, w, hw, j => by
    rw [affS_succ_single, affBdry_single, map_sum, map_sum] at hw
    have ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
    rw [map_smul, map_smul] at hwi
    have hwi' := Finsupp.support_smul hwi
    rw [affCone_eq_mapDomain] at hwi'
    obtain ⟨w', hw', rfl⟩ := mem_support_mapDomain_of_inj hwi'
    cases j using Fin.cases with
    | zero =>
      refine ⟨stdSimplex.barycenter, ?_⟩
      ext c
      rw [Fin.cons_zero]
      change ∑ j : Fin (n + 2), (stdSimplex.barycenter : Δ (n + 1)) j * v j c =
             (∑ j : Fin (n + 2), v j c) / ((n + 1 : ℕ) + 1 : ℝ)
      have hb : ∀ j : Fin (n + 2), (stdSimplex.barycenter : Δ (n + 1)) j = ((n + 1 : ℕ) + 1 : ℝ)⁻¹ := by
        intro j
        change (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 2))).val j = _
        rw [stdSimplex.barycenter_apply, Fintype.card_fin]
        push_cast; ring
      simp_rw [hb, ← Finset.mul_sum, div_eq_inv_mul]
    | succ t =>
      obtain ⟨s, hs⟩ := affS_support_subset_range n (affFace i v) w' hw' t
      refine ⟨faceMap i s, ?_⟩
      change (realizeAff v).comp (faceMap i) s = w' t
      rw [realizeAff_comp_faceMap, hs]

lemma affS_diam_le {k : ℕ} :
    ∀ (n : ℕ) {r : ℝ} (_hr : 0 ≤ r) (v : AffSimp k n) (_hv : HasDiamLE r v)
      (w : AffSimp k n), w ∈ (affS n (Finsupp.single v 1)).support →
      HasDiamLE (((n : ℝ) / (n + 1 : ℝ)) * r) w
  | 0, r, hr, v, hv, w, hw => by
    rw [affS_zero] at hw
    have heq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    intro i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  | n + 1, r, hr, v, hv, w, hw => by
    have hmem := hw
    rw [affS_succ_single, affBdry_single, map_sum, map_sum] at hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
    rw [map_smul, map_smul] at hwi
    have hwi' := Finsupp.support_smul hwi
    rw [affCone_eq_mapDomain] at hwi'
    obtain ⟨w', hw', rfl⟩ := mem_support_mapDomain_of_inj hwi'
    have hface : HasDiamLE r (affFace i v) := fun a b => hv (i.succAbove a) (i.succAbove b)
    have hih := affS_diam_le n hr (affFace i v) hface w' hw'
    have hfrac : (n : ℝ) / (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    have hbv : ∀ j : Fin (n + 1), dist (bary v) (w' j) ≤ (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) * r := by
      intro j
      obtain ⟨s, hs⟩ := affS_support_subset_range n (affFace i v) w' hw' j
      rw [← hs]
      have hconv : dist (bary v) (realizeAff (affFace i v) s) ≤
          (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) * r := by
        rw [dist_stdSimplex_iff _ _ (by positivity)]
        intro c
        have heq : bary v c - realizeAff (affFace i v) s c =
            ∑ t : Fin (n + 1), s t * (bary v c - affFace i v t c) := by
          change bary v c - ∑ t : Fin (n + 1), s t * affFace i v t c = _
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, stdSimplex.sum_eq_one s, one_mul]
        rw [heq]
        calc |∑ t : Fin (n + 1), s t * (bary v c - affFace i v t c)|
            ≤ ∑ t : Fin (n + 1), |s t * (bary v c - affFace i v t c)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t : Fin (n + 1), s t * ((((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) * r) := by
              refine Finset.sum_le_sum fun t _ => ?_
              rw [abs_mul, abs_of_nonneg (show 0 ≤ s t from s.2.1 t)]
              exact mul_le_mul_of_nonneg_left
                ((dist_stdSimplex_iff _ _ (by positivity)).mp (dist_bary_vertex_le hr hv (i.succAbove t)) c)
                (s.2.1 t)
          _ = (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) * r := by
              rw [← Finset.sum_mul, stdSimplex.sum_eq_one s, one_mul]
      exact hconv
    intro a b
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => simp; positivity
      | succ t => exact hbv t
    | succ s =>
      cases b using Fin.cases with
      | zero => rw [dist_comm]; exact hbv s
      | succ t => exact (hih s t).trans (mul_le_mul_of_nonneg_right hfrac hr)

lemma affS_iter_diam_le {k n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (v : AffSimp k n)
    (hv : HasDiamLE r v) (w : AffSimp k n)
    (hw : w ∈ ((affS n)^[m] (Finsupp.single v 1)).support) :
    HasDiamLE (((n : ℝ) / (n + 1 : ℝ)) ^ m * r) w := by
  induction m generalizing w with
  | zero =>
    rw [Function.iterate_zero_apply] at hw
    have heq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst heq
    simpa using hv
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hw
    have hexpand : affS n ((affS n)^[m] (Finsupp.single v 1)) =
        ∑ u ∈ ((affS n)^[m] (Finsupp.single v 1)).support,
          ((affS n)^[m] (Finsupp.single v 1) u) • affS n (Finsupp.single u 1) := by
      conv_lhs => rw [← Finsupp.sum_single ((affS n)^[m] (Finsupp.single v 1))]
      simp only [Finsupp.sum, map_sum]
      congr 1; ext u
      rw [show Finsupp.single u ((affS n)^[m] (Finsupp.single v 1) u) =
          ((affS n)^[m] (Finsupp.single v 1) u) • Finsupp.single u 1 by simp, map_smul]
    rw [hexpand] at hw
    obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
    have hwu' := Finsupp.support_smul hwu
    have hdu := ih u hu
    have hstep := affS_diam_le n (by positivity) u hdu w hwu'
    simpa only [pow_succ', mul_assoc] using hstep

lemma exists_small_affS_diam {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ w ∈ ((affS n)^[m] (Finsupp.single (idAff n) 1)).support,
      ∀ s t : Δ n, dist (realizeAff w s) (realizeAff w t) < δ := by
  have hlt : ((n : ℝ) / (n + 1 : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hnn : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ hlt
  refine ⟨m, fun w hw s t => ?_⟩
  have hid : HasDiamLE 1 (idAff n) := fun i j => by
    rw [dist_stdSimplex_iff _ _ zero_le_one]
    intro c
    simp only [idAff, stdSimplex.vertex_coe, Pi.single_apply]
    split_ifs <;> norm_num
  have hdw := affS_iter_diam_le m zero_le_one (idAff n) hid w hw
  rw [mul_one] at hdw
  exact (hasDiamLE_realizeAff (by positivity) hdw s t).trans_lt hm

/-! ## Section 5: Small simplices & Hatcher's subdivision operator `S_ρ` -/

def IsSmall {X : Type} [TopologicalSpace X] (U V : Set X) {n : ℕ} (σ : C(Δ n, X)) : Prop :=
  range σ ⊆ U ∨ range σ ⊆ V

def IsSmallChain {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ) (x : SC X n) : Prop :=
  ∀ σ ∈ x.support, IsSmall U V σ

lemma isSmall_comp {X : Type} [TopologicalSpace X] {U V : Set X} {m n : ℕ} {σ : C(Δ m, X)}
    (h : IsSmall U V σ) (f : C(Δ n, Δ m)) : IsSmall U V (σ.comp f) := by
  rcases h with hU | hV
  · exact Or.inl fun _ ⟨s, hs⟩ => hU ⟨f s, hs⟩
  · exact Or.inr fun _ ⟨s, hs⟩ => hV ⟨f s, hs⟩

lemma isSmallChain_zero {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ) : IsSmallChain U V n 0 := by
  intro σ hσ; simp at hσ

lemma isSmallChain_add {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ} {x y : SC X n}
    (hx : IsSmallChain U V n x) (hy : IsSmallChain U V n y) :
    IsSmallChain U V n (x + y) := by
  classical
  intro σ hσ
  rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
  · exact hx σ h
  · exact hy σ h

lemma isSmallChain_smul {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ} (c : ℤ) {x : SC X n}
    (hx : IsSmallChain U V n x) : IsSmallChain U V n (c • x) :=
  fun σ hσ => hx σ (Finsupp.support_smul hσ)

lemma isSmallChain_sum {X ι : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ} (s : Finset ι) (f : ι → SC X n)
    (hf : ∀ i ∈ s, IsSmallChain U V n (f i)) : IsSmallChain U V n (∑ i ∈ s, f i) := by
  classical
  intro σ hσ
  obtain ⟨i, hi, hσi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hσ)
  exact hf i hi σ hσi

lemma isSmallChain_evalAff {X : Type} [TopologicalSpace X] {U V : Set X} {k n : ℕ} {σ : C(Δ k, X)}
    (hσ : IsSmall U V σ) (α : AffChain k n) : IsSmallChain U V n (evalAff σ α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [isSmallChain_zero]
  | add f g hf hg => rw [map_add]; exact isSmallChain_add hf hg
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, evalAff_single]
    refine isSmallChain_smul c fun τ hτ => ?_
    have heq : τ = σ.comp (realizeAff v) := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
    subst heq
    exact isSmall_comp hσ (realizeAff v)

lemma isSmallChain_subdiv {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ} {x : SC X n}
    (hx : IsSmallChain U V n x) : IsSmallChain U V n (subdiv n x) := by
  rw [show subdiv n x = subdiv n (Finsupp.sum x Finsupp.single) by rw [Finsupp.sum_single]]
  rw [Finsupp.sum, map_sum]
  refine isSmallChain_sum _ _ fun σ hσ => ?_
  rw [show Finsupp.single σ (x σ) = (x σ) • Finsupp.single σ 1 by simp, map_smul, subdiv_single]
  exact isSmallChain_smul _ (isSmallChain_evalAff (hx σ hσ) _)

lemma isSmallChain_subdiv_iter {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ} (m : ℕ) {x : SC X n}
    (hx : IsSmallChain U V n x) : IsSmallChain U V n ((subdiv n)^[m] x) := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [Function.iterate_succ_apply']; exact isSmallChain_subdiv ih

lemma isSmallChain_subdivH {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ} {x : SC X n}
    (hx : IsSmallChain U V n x) : IsSmallChain U V (n + 1) (subdivH n x) := by
  rw [show subdivH n x = subdivH n (Finsupp.sum x Finsupp.single) by rw [Finsupp.sum_single]]
  rw [Finsupp.sum, map_sum]
  refine isSmallChain_sum _ _ fun σ hσ => ?_
  rw [show Finsupp.single σ (x σ) = (x σ) • Finsupp.single σ 1 by simp, map_smul, subdivH_single]
  exact isSmallChain_smul _ (isSmallChain_evalAff (hx σ hσ) _)

lemma exists_small_subdiv {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) {n : ℕ} (σ : C(Δ n, X)) :
    ∃ m : ℕ, IsSmallChain U V n ((subdiv n)^[m] (Finsupp.single σ 1)) := by
  have hc : ∀ s : Δ n, ∃ i : Bool, s ∈ if i then σ ⁻¹' U else σ ⁻¹' V := by
    intro s
    have hmem : σ s ∈ U ∪ V := hcov ▸ mem_univ _
    rcases hmem with hs | hs
    · exact ⟨true, hs⟩
    · exact ⟨false, hs⟩
  have hopen : ∀ i : Bool, IsOpen (if i then σ ⁻¹' U else σ ⁻¹' V) := by
    intro i; cases i
    · exact hV.preimage σ.continuous
    · exact hU.preimage σ.continuous
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen
    (fun s _ => mem_iUnion.mpr (hc s))
  obtain ⟨m, hm⟩ := exists_small_affS_diam (n := n) hδ
  refine ⟨m, ?_⟩
  have hσ : Finsupp.single σ 1 = evalAff σ (Finsupp.single (idAff n) 1) := by
    simp [realizeAff_idAff]
  rw [hσ, subdiv_iter_evalAff]
  set α := (affS n)^[m] (Finsupp.single (idAff n) 1)
  rw [show evalAff σ α = evalAff σ (Finsupp.sum α Finsupp.single) by rw [Finsupp.sum_single]]
  rw [Finsupp.sum, map_sum]
  refine isSmallChain_sum _ _ fun w hw => ?_
  rw [show Finsupp.single w (α w) = (α w) • Finsupp.single w 1 by simp, map_smul, evalAff_single]
  refine isSmallChain_smul _ fun τ hτ => ?_
  have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
  subst heq
  let s₀ : Δ n := stdSimplex.vertex 0
  obtain ⟨i, hi⟩ := hleb (realizeAff w s₀) (mem_univ _)
  have hsub : range (realizeAff w) ⊆ Metric.ball (realizeAff w s₀) δ := by
    rintro _ ⟨t, rfl⟩
    exact hm w hw t s₀
  cases i
  · exact Or.inr fun _ ⟨t, ht⟩ => ht ▸ hi (hsub ⟨t, rfl⟩)
  · exact Or.inl fun _ ⟨t, ht⟩ => ht ▸ hi (hsub ⟨t, rfl⟩)

/-- `σ` and all its iterated faces become `{U,V}`-small after `m` subdivisions. -/
def IsSmallWithFaces {X : Type} [TopologicalSpace X] (U V : Set X) : ∀ {n : ℕ}, C(Δ n, X) → ℕ → Prop
  | 0, _, _ => True
  | n + 1, σ, m =>
    IsSmallChain U V (n + 1) ((subdiv (n + 1))^[m] (Finsupp.single σ 1)) ∧
    ∀ i : Fin (n + 2), IsSmallWithFaces U V (sFace i σ) m

lemma isSmallWithFaces_mono {X : Type} [TopologicalSpace X] {U V : Set X} :
    ∀ {n : ℕ} {σ : C(Δ n, X)} {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      IsSmallWithFaces U V σ m₁ → IsSmallWithFaces U V σ m₂
  | 0, _, _, _, _, _ => trivial
  | n + 1, σ, m₁, m₂, hle, ⟨hs, hf⟩ => by
    refine ⟨?_, fun i => isSmallWithFaces_mono hle (hf i)⟩
    have heq : m₂ = (m₂ - m₁) + m₁ := by omega
    rw [heq, Function.iterate_add_apply]
    exact isSmallChain_subdiv_iter (m₂ - m₁) hs

lemma isSmallWithFaces_of_isSmall {X : Type} [TopologicalSpace X] {U V : Set X} :
    ∀ {n : ℕ} {σ : C(Δ n, X)}, IsSmall U V σ → IsSmallWithFaces U V σ 0
  | 0, _, _ => trivial
  | n + 1, σ, hσ =>
    ⟨by
      simp only [Function.iterate_zero_apply]
      intro τ hτ
      have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
      exact heq ▸ hσ,
     fun i => isSmallWithFaces_of_isSmall (isSmall_comp hσ (faceMap i))⟩

lemma exists_isSmallWithFaces {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) :
    ∀ {n : ℕ} (σ : C(Δ n, X)), ∃ m : ℕ, IsSmallWithFaces U V σ m
  | 0, _ => ⟨0, trivial⟩
  | n + 1, σ => by
    obtain ⟨m₀, hm₀⟩ := exists_small_subdiv hU hV hcov σ
    have hfi : ∀ i : Fin (n + 2), ∃ m : ℕ, IsSmallWithFaces U V (sFace i σ) m :=
      fun i => exists_isSmallWithFaces hU hV hcov (sFace i σ)
    choose mf hmf using hfi
    let M := max m₀ (Finset.univ.sup mf)
    refine ⟨M, ?_, fun i => isSmallWithFaces_mono ?_ (hmf i)⟩
    · have heq : M = (M - m₀) + m₀ := by omega
      rw [heq, Function.iterate_add_apply]
      exact isSmallChain_subdiv_iter (M - m₀) hm₀
    · exact (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)

noncomputable def rho {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) {n : ℕ} (σ : C(Δ n, X)) : ℕ :=
  Classical.choose (exists_isSmallWithFaces hU hV hcov σ)

-- Use Nat.find for minimality!
noncomputable def rhoMin {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) {n : ℕ} (σ : C(Δ n, X)) : ℕ := by
  classical
  exact Nat.find (exists_isSmallWithFaces hU hV hcov σ)

lemma rhoMin_spec {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) {n : ℕ} (σ : C(Δ n, X)) :
    IsSmallWithFaces U V σ (rhoMin hU hV hcov σ) := by
  classical
  exact Nat.find_spec (exists_isSmallWithFaces hU hV hcov σ)

lemma rhoMin_zero_of_isSmall {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) {n : ℕ} {σ : C(Δ n, X)} (hσ : IsSmall U V σ) :
    rhoMin hU hV hcov σ = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (isSmallWithFaces_of_isSmall hσ))

lemma rhoMin_zero_deg {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) (σ : C(Δ 0, X)) :
    rhoMin hU hV hcov σ = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (show IsSmallWithFaces U V σ 0 from trivial))

lemma rhoMin_face_le {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) {n : ℕ} (σ : C(Δ (n + 1), X)) (i : Fin (n + 2)) :
    rhoMin hU hV hcov (sFace i σ) ≤ rhoMin hU hV hcov σ := by
  classical
  exact Nat.find_min' _ ((rhoMin_spec hU hV hcov σ).2 i)

/-- Finite telescoping chain homotopy `D_m = ∑_{j < m} subdivH ∘ subdiv^j`. -/
noncomputable def DOp {X : Type} [TopologicalSpace X] (m n : ℕ) : SC X n →ₗ[ℤ] SC X (n + 1) :=
  ∑ j ∈ Finset.range m, (subdivH n).comp ((subdiv n) ^ j)

@[simp]
lemma DOp_zero {X : Type} [TopologicalSpace X] (n : ℕ) : DOp (X := X) 0 n = 0 := by
  simp [DOp]

lemma subdiv_pow_apply {X : Type} [TopologicalSpace X] (n j : ℕ) (x : SC X n) :
    ((subdiv n) ^ j) x = (subdiv n)^[j] x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']

lemma DOp_apply {X : Type} [TopologicalSpace X] (m n : ℕ) (x : SC X n) :
    DOp m n x = ∑ j ∈ Finset.range m, subdivH n ((subdiv n)^[j] x) := by
  simp [DOp, LinearMap.sum_apply, subdiv_pow_apply]

lemma DOp_succ {X : Type} [TopologicalSpace X] (m n : ℕ) (x : SC X n) :
    DOp (m + 1) n x = DOp m n x + subdivH n ((subdiv n)^[m] x) := by
  simp [DOp_apply, Finset.sum_range_succ]

lemma bdry_subdiv_iter {X : Type} [TopologicalSpace X] (m n : ℕ) (x : SC X (n + 1)) :
    bdry n ((subdiv (n + 1))^[m] x) = (subdiv n)^[m] (bdry n x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', bdry_subdiv, ih, Function.iterate_succ_apply']

lemma bdry_DOp_succ {X : Type} [TopologicalSpace X] (m n : ℕ) (x : SC X (n + 1)) :
    bdry (n + 1) (DOp m (n + 1) x) + DOp m n (bdry n x) = x - (subdiv (n + 1))^[m] x := by
  induction m with
  | zero => simp [DOp_zero]
  | succ m ih =>
    rw [DOp_succ, DOp_succ, map_add]
    have hstep := subdivH_homotopy_succ n ((subdiv (n + 1))^[m] x)
    rw [bdry_subdiv_iter] at hstep
    calc bdry (n + 1) (DOp m (n + 1) x) + bdry (n + 1) (subdivH (n + 1) ((subdiv (n + 1))^[m] x)) +
            (DOp m n (bdry n x) + subdivH n ((subdiv n)^[m] (bdry n x)))
        = (bdry (n + 1) (DOp m (n + 1) x) + DOp m n (bdry n x)) +
            (bdry (n + 1) (subdivH (n + 1) ((subdiv (n + 1))^[m] x)) +
              subdivH n ((subdiv n)^[m] (bdry n x))) := by abel
      _ = (x - (subdiv (n + 1))^[m] x) +
            ((subdiv (n + 1))^[m] x - subdiv (n + 1) ((subdiv (n + 1))^[m] x)) := by rw [ih, hstep]
      _ = x - (subdiv (n + 1))^[m + 1] x := by rw [Function.iterate_succ_apply']; abel

lemma DOp_sub_small {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {x : SC X n} (hx : IsSmallChain U V n ((subdiv n)^[m₁] x)) :
    IsSmallChain U V (n + 1) (DOp m₂ n x - DOp m₁ n x) := by
  induction m₂ with
  | zero =>
    have : m₁ = 0 := by omega
    subst this; simp [isSmallChain_zero]
  | succ m₂ ih =>
    by_cases h : m₁ = m₂ + 1
    · subst h; simp [isSmallChain_zero]
    · have hle' : m₁ ≤ m₂ := by omega
      have heq : DOp (m₂ + 1) n x - DOp m₁ n x =
          (DOp m₂ n x - DOp m₁ n x) + subdivH n ((subdiv n)^[m₂] x) := by
        rw [DOp_succ]; abel
      rw [heq]
      refine isSmallChain_add (ih hle') (isSmallChain_subdivH ?_)
      have hm : m₂ = (m₂ - m₁) + m₁ := by omega
      rw [hm, Function.iterate_add_apply]
      exact isSmallChain_subdiv_iter (m₂ - m₁) hx

/-- Hatcher's adaptive subdivision chain map `S_ρ` landing in `{U, V}`-small chains. -/
noncomputable def Drho {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) (n : ℕ) : SC X n →ₗ[ℤ] SC X (n + 1) :=
  Finsupp.linearCombination ℤ fun σ =>
    DOp (rhoMin hU hV hcov σ) n (Finsupp.single σ 1)

@[simp]
lemma Drho_single {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) (n : ℕ) (σ : C(Δ n, X)) :
    Drho hU hV hcov n (Finsupp.single σ 1) =
      DOp (rhoMin hU hV hcov σ) n (Finsupp.single σ 1) := by
  simp [Drho]

lemma Drho_zero_eq_zero {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) (x : SC X 0) :
    Drho hU hV hcov 0 x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, Drho_single,
      rhoMin_zero_deg, DOp_zero]
    simp

noncomputable def Srho {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) : ∀ n : ℕ, SC X n →ₗ[ℤ] SC X n
  | 0 => LinearMap.id
  | n + 1 => LinearMap.id - (bdry (n + 1)).comp (Drho hU hV hcov (n + 1)) -
      (Drho hU hV hcov n).comp (bdry n)

lemma bdry_Srho {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) (n : ℕ) (x : SC X (n + 1)) :
    bdry n (Srho hU hV hcov (n + 1) x) = Srho hU hV hcov n (bdry n x) := by
  cases n with
  | zero =>
    simp [Srho, bdry_bdry, Drho_zero_eq_zero]
  | succ n =>
    simp [Srho, map_sub, bdry_bdry]

lemma Srho_of_isSmallChain {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) (n : ℕ) {x : SC X n} (hx : IsSmallChain U V n x) :
    Srho hU hV hcov n x = x := by
  cases n with
  | zero => rfl
  | succ n =>
    have hD1 : Drho hU hV hcov (n + 1) x = 0 := by
      conv_lhs => rw [← Finsupp.sum_single x]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      rw [show Finsupp.single σ (x σ) = (x σ) • Finsupp.single σ 1 by simp, map_smul,
        Drho_single, rhoMin_zero_of_isSmall hU hV hcov (hx σ hσ), DOp_zero]
      simp
    have hD0 : Drho hU hV hcov n (bdry n x) = 0 := by
      conv_lhs => rw [← Finsupp.sum_single x]
      rw [Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      rw [show Finsupp.single σ (x σ) = (x σ) • Finsupp.single σ 1 by simp, map_smul, map_smul,
        bdry_single, map_sum]
      simp only [map_smul, Drho_single]
      have h0 : ∀ i : Fin (n + 2), rhoMin hU hV hcov (sFace i σ) = 0 :=
        fun i => rhoMin_zero_of_isSmall hU hV hcov (isSmall_comp (hx σ hσ) (faceMap i))
      simp [h0, DOp_zero]
    simp [Srho, hD1, hD0]

lemma Srho_isSmallChain {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) (n : ℕ) (x : SC X n) :
    IsSmallChain U V n (Srho hU hV hcov n x) := by
  cases n with
  | zero =>
    intro σ _
    have hmem : σ (stdSimplex.vertex 0) ∈ U ∪ V := hcov ▸ mem_univ _
    rcases hmem with h | h
    · exact Or.inl fun _ ⟨s, hs⟩ => by
        have : s = stdSimplex.vertex 0 := Subsingleton.elim _ _
        rwa [← hs, this]
    · exact Or.inr fun _ ⟨s, hs⟩ => by
        have : s = stdSimplex.vertex 0 := Subsingleton.elim _ _
        rwa [← hs, this]
  | succ n =>
    rw [show Srho hU hV hcov (n + 1) x = Srho hU hV hcov (n + 1) (Finsupp.sum x Finsupp.single) by rw [Finsupp.sum_single]]
    rw [Finsupp.sum, map_sum]
    refine isSmallChain_sum _ _ fun σ _ => ?_
    rw [show Finsupp.single σ (x σ) = (x σ) • Finsupp.single σ 1 by simp, map_smul]
    refine isSmallChain_smul _ ?_
    rw [show Srho hU hV hcov (n + 1) (Finsupp.single σ 1) = _ from rfl]
    let m := rhoMin hU hV hcov σ
    have hspec := rhoMin_spec hU hV hcov σ
    have heq : Srho hU hV hcov (n + 1) (Finsupp.single σ 1) =
        (subdiv (n + 1))^[m] (Finsupp.single σ 1) +
        (DOp m n (bdry n (Finsupp.single σ 1)) - Drho hU hV hcov n (bdry n (Finsupp.single σ 1))) := by
      simp only [Srho, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, Drho_single]
      have htel := bdry_DOp_succ m n (Finsupp.single σ 1)
      have : Finsupp.single σ 1 - bdry (n + 1) (DOp m (n + 1) (Finsupp.single σ 1)) =
          (subdiv (n + 1))^[m] (Finsupp.single σ 1) + DOp m n (bdry n (Finsupp.single σ 1)) := by
        calc Finsupp.single σ 1 - bdry (n + 1) (DOp m (n + 1) (Finsupp.single σ 1))
            = (bdry (n + 1) (DOp m (n + 1) (Finsupp.single σ 1)) + DOp m n (bdry n (Finsupp.single σ 1)) +
                (subdiv (n + 1))^[m] (Finsupp.single σ 1)) - bdry (n + 1) (DOp m (n + 1) (Finsupp.single σ 1)) := by
              rw [htel]; abel
          _ = _ := by abel
      calc _ = (Finsupp.single σ 1 - bdry (n + 1) (DOp m (n + 1) (Finsupp.single σ 1))) -
                Drho hU hV hcov n (bdry n (Finsupp.single σ 1)) := rfl
        _ = _ := by rw [this]; abel
    rw [heq]
    refine isSmallChain_add hspec.1 ?_
    rw [bdry_single, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine isSmallChain_sum _ _ fun i _ => ?_
    rw [map_smul, map_smul, ← smul_sub, Drho_single]
    refine isSmallChain_smul _ ?_
    cases n with
    | zero =>
      have : ∀ (τ : C(Δ 0, X)), IsSmallChain U V 1 (DOp m 0 (Finsupp.single τ 1)) := by
        intro τ
        have hτ : IsSmall U V τ := by
          have hmem : τ (stdSimplex.vertex 0) ∈ U ∪ V := hcov ▸ mem_univ _
          rcases hmem with h | h
          · exact Or.inl fun _ ⟨s, hs⟩ => by
              rw [← hs, show s = stdSimplex.vertex 0 from Subsingleton.elim _ _]; exact h
          · exact Or.inr fun _ ⟨s, hs⟩ => by
              rw [← hs, show s = stdSimplex.vertex 0 from Subsingleton.elim _ _]; exact h
        have hsmall0 : IsSmallChain U V 0 (Finsupp.single τ 1) := by
          intro ρ hρ
          have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hρ)
          exact heq ▸ hτ
        have hsub := DOp_sub_small (Nat.zero_le m) hsmall0
        rwa [DOp_zero, LinearMap.zero_apply, sub_zero] at hsub
      simpa [rhoMin_zero_deg hU hV hcov (sFace i σ), DOp_zero] using this (sFace i σ)
    | succ n' =>
      exact DOp_sub_small (rhoMin_face_le hU hV hcov σ i) (rhoMin_spec hU hV hcov (sFace i σ)).1

/-! ## Section 6: Small chain splitting & intersection pullback -/

noncomputable def incU {X : Type} [TopologicalSpace X] (U : Set X) : C(↥U, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

lemma split_smallChain {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ} {z : SC X n}
    (hz : IsSmallChain U V n z) :
    ∃ (a : SC ↥U n) (b : SC ↥V n),
      pushSC (incU U) n a + pushSC (incU V) n b = z := by
  classical
  have hlift : ∀ (S : Set X) (σ : C(Δ n, X)), range σ ⊆ S →
      ∃ τ : C(Δ n, ↥S), (incU S).comp τ = σ :=
    fun S σ hσ => ⟨⟨fun s => ⟨σ s, hσ ⟨s, rfl⟩⟩, σ.continuous.subtype_mk _⟩, rfl⟩
  let AU : Finset C(Δ n, X) := z.support.filter (fun σ => range σ ⊆ U)
  let AV : Finset C(Δ n, X) := z.support.filter (fun σ => ¬ range σ ⊆ U)
  have hAU : ∀ σ ∈ AU, ∃ τ : C(Δ n, ↥U), (incU U).comp τ = σ :=
    fun σ hσ => hlift U σ (Finset.mem_filter.mp hσ).2
  have hAV : ∀ σ ∈ AV, ∃ τ : C(Δ n, ↥V), (incU V).comp τ = σ := fun σ hσ => by
    have ⟨hm, hnu⟩ := Finset.mem_filter.mp hσ
    exact hlift V σ ((hz σ hm).resolve_left hnu)
  choose τU hτU using hAU
  choose τV hτV using hAV
  refine ⟨∑ σ : AU, Finsupp.single (τU σ.1 σ.2) (z σ.1),
          ∑ σ : AV, Finsupp.single (τV σ.1 σ.2) (z σ.1), ?_⟩
  simp only [map_sum, pushSC_single, hτU, hτV]
  rw [Finset.sum_coe_sort AU (fun σ => Finsupp.single σ (z σ)),
      Finset.sum_coe_sort AV (fun σ => Finsupp.single σ (z σ)),
      ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  have hunion : AU ∪ AV = z.support := by
    ext σ; simp only [AU, AV, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hu : range σ ⊆ U
      · exact Or.inl ⟨h, hu⟩
      · exact Or.inr ⟨h, hu⟩
  rw [hunion]
  exact Finsupp.sum_single z

lemma pullback_inter {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    {a : SC ↥U n} {b : SC ↥V n}
    (heq : pushSC (incU U) n a = pushSC (incU V) n b) :
    ∃ u : SC ↥(U ∩ V) n,
      pushSC ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩ n u = a := by
  let incUV : C(↥(U ∩ V), ↥U) := ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩
  have hmemV : ∀ σ ∈ a.support, range ((incU U).comp σ) ⊆ V := by
    intro σ hσ
    have h1 : (incU U).comp σ ∈ (pushSC (incU U) n a).support := by
      have : (pushSC (incU U) n a) ((incU U).comp σ) = a σ := by
        simpa [pushSC] using Finsupp.mapDomain_apply
          (fun σ₁ σ₂ h => by apply ContinuousMap.ext; intro s; exact Subtype.ext (DFunLike.congr_fun h s)) a σ
      exact Finsupp.mem_support_iff.mpr (this ▸ Finsupp.mem_support_iff.mp hσ)
    rw [heq] at h1
    obtain ⟨τ, hτ, hcomp⟩ := mem_support_mapDomain_of_inj h1
    rintro _ ⟨s, rfl⟩
    have hs : (τ s).val = (σ s).val := DFunLike.congr_fun hcomp s
    change (σ s).val ∈ V
    exact hs ▸ (τ s).2
  have hlift : ∀ σ : a.support, ∃ w : C(Δ n, ↥(U ∩ V)), incUV.comp w = σ.1 := by
    rintro ⟨σ, hσ⟩
    refine ⟨⟨fun s => ⟨(σ s).val, ⟨(σ s).2, hmemV σ hσ ⟨s, rfl⟩⟩⟩,
      (continuous_subtype_val.comp σ.continuous).subtype_mk _⟩, ?_⟩
    apply ContinuousMap.ext; intro s; rfl
  choose w hw using hlift
  refine ⟨∑ σ : a.support, Finsupp.single (w σ) (a σ.1), ?_⟩
  simp only [map_sum, pushSC_single]
  have hsum : ∑ x : a.support, Finsupp.single (incUV.comp (w x)) (a x.1) =
      ∑ x : a.support, Finsupp.single x.1 (a x.1) :=
    Finset.sum_congr rfl fun x _ => by rw [hw x]
  change ∑ x : a.support, Finsupp.single (incUV.comp (w x)) (a x.1) = a
  rw [hsum]
  exact (Finset.sum_coe_sort a.support (fun σ => Finsupp.single σ (a σ))).trans (Finsupp.sum_single a)

/-! ## Section 7: Spheres, hemispheres, spherical cone, and induction `S^0 → S^4` -/

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Sph (n : ℕ) := ↥(sphere (0 : E n) 1)

lemma sph_norm {n : ℕ} (x : Sph n) : ‖x.val‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using x.property

lemma norm_sq_split {n : ℕ} (v : E (n + 1)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + ‖(WithLp.toLp 2 (fun i : Fin (n + 1) => v i.succ) : E n)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

noncomputable def northPole (n : ℕ) : Sph (n + 1) :=
  ⟨EuclideanSpace.single 0 1, by rw [mem_sphere, dist_zero_right]; simp⟩

noncomputable def southPole (n : ℕ) : Sph (n + 1) :=
  ⟨EuclideanSpace.single 0 (-1), by rw [mem_sphere, dist_zero_right]; simp⟩

def Upos (n : ℕ) : Set (Sph (n + 1)) := {x | -(1 : ℝ) / 2 < x.val 0}
def Uneg (n : ℕ) : Set (Sph (n + 1)) := {x | x.val 0 < (1 : ℝ) / 2}

lemma isOpen_Upos (n : ℕ) : IsOpen (Upos n) :=
  isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)

lemma isOpen_Uneg (n : ℕ) : IsOpen (Uneg n) :=
  isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) continuous_const

lemma Upos_union_Uneg (n : ℕ) : Upos n ∪ Uneg n = univ := by
  ext x; simp only [mem_union, mem_univ, iff_true, Upos, Uneg, mem_ofPred_eq]
  by_contra h; push Not at h; linarith

lemma northPole_mem (n : ℕ) : northPole n ∈ Upos n := by
  simp [Upos, northPole]; norm_num

lemma southPole_mem (n : ℕ) : southPole n ∈ Uneg n := by
  simp [Uneg, southPole]; norm_num

-- Cleaner version with the exact hypothesis `-(1/2) < s * x0`:
lemma radial_star {n : ℕ} (s : ℝ) (hs : s = 1 ∨ s = -1) (x : Sph (n + 1))
    (hx : -(1 : ℝ) / 2 < s * x.val 0) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let p : E (n + 1) := EuclideanSpace.single 0 s
    let v : E (n + 1) := t • p + (1 - t) • x.val
    v ≠ 0 ∧ -(1 : ℝ) / 2 < s * (‖v‖⁻¹ • v) 0 := by
  intro p v
  have hnorm_p : ‖p‖ = 1 := by simp [p]; rcases hs with rfl | rfl <;> norm_num
  have hnorm_x : ‖x.val‖ = 1 := sph_norm x
  have hv0 : v 0 = t * s + (1 - t) * x.val 0 := by simp [v, p]
  have hsv : s * v 0 = t + (1 - t) * (s * x.val 0) := by
    rw [hv0]; rcases hs with rfl | rfl <;> ring
  have hvsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (1 - t) ^ 2 * (1 - (x.val 0) ^ 2) := by
    rw [norm_sq_split v, hv0]
    have hxt := norm_sq_split x.val
    rw [hnorm_x, one_pow] at hxt
    have htail : (WithLp.toLp 2 (fun i : Fin (n + 1) => v i.succ) : E n) =
        (1 - t) • (WithLp.toLp 2 (fun i : Fin (n + 1) => x.val i.succ) : E n) := by
      ext i; simp [v, p]
    rw [htail, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith
  have hx0sq : (x.val 0) ^ 2 ≤ 1 := by
    have := norm_sq_split x.val
    rw [hnorm_x, one_pow] at this
    nlinarith [sq_nonneg ‖(WithLp.toLp 2 (fun i : Fin (n + 1) => x.val i.succ) : E n)‖]
  have hvpos : 0 < ‖v‖ ^ 2 := by
    by_cases ht : t = 1
    · subst ht; rw [hvsq, hv0]; rcases hs with rfl | rfl <;> norm_num
    · have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht)
      by_cases hx1 : (x.val 0) ^ 2 = 1
      · have hsx_pos : 0 < s * x.val 0 := by rcases hs with rfl | rfl <;> nlinarith
        have hsv_pos : 0 < s * v 0 := by rw [hsv]; nlinarith
        have hv0_ne : v 0 ≠ 0 := fun h => by rw [h, mul_zero] at hsv_pos; exact lt_irrefl 0 hsv_pos
        rw [hvsq]; positivity
      · have : 0 < 1 - (x.val 0) ^ 2 :=
          lt_of_le_of_ne (sub_nonneg.mpr hx0sq) (Ne.symm (sub_ne_zero.mpr (Ne.symm hx1)))
        rw [hvsq]; positivity
  have hnorm_pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  refine ⟨norm_pos_iff.mp hnorm_pos, ?_⟩
  change -(1 : ℝ) / 2 < s * (‖v‖⁻¹ * v 0)
  rw [show s * (‖v‖⁻¹ * v 0) = (s * v 0) / ‖v‖ by ring, lt_div_iff₀ hnorm_pos]
  by_cases hpos : 0 ≤ s * v 0
  · linarith
  · push Not at hpos
    have hsq_eq : (v 0) ^ 2 = (s * v 0) ^ 2 := by rcases hs with rfl | rfl <;> ring
    have hsx_sq : (x.val 0) ^ 2 = (s * x.val 0) ^ 2 := by rcases hs with rfl | rfl <;> ring
    have h1t : 0 < 1 - t := by
      by_contra h; push Not at h
      have : t = 1 := by linarith
      rw [this] at hsv; linarith
    have hsx_neg : s * x.val 0 < 0 := by nlinarith
    have hsx_sq_lt : 4 * (s * x.val 0) ^ 2 < 1 := by nlinarith
    have hsv_sq_le : (s * v 0) ^ 2 ≤ (1 - t) ^ 2 * (s * x.val 0) ^ 2 := by nlinarith
    have h3 : 4 * (s * v 0) ^ 2 < ‖v‖ ^ 2 := by
      rw [hvsq, hsq_eq, hsx_sq]
      nlinarith [sq_pos_of_pos h1t]
    nlinarith

/-- Generic spherical cone on a star-shaped open subset `U ⊆ Sph (n + 1)` with pole `p`. -/
noncomputable def sConeFun {n : ℕ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (U : Set (Sph (n + 1))) (hU : ∀ x : Sph (n + 1), x ∈ U ↔ -(1 : ℝ) / 2 < s * x.val 0)
    (k : ℕ) (σ : C(Δ k, ↥U)) (t : Δ (k + 1)) : ↥U :=
  let p : E (n + 1) := EuclideanSpace.single 0 s
  let pole : ↥U := ⟨⟨p, by rw [mem_sphere, dist_zero_right]; simp [p]; rcases hs with rfl | rfl <;> norm_num⟩,
    (hU _).mpr (by simp [p]; rcases hs with rfl | rfl <;> norm_num)⟩
  if ht : t 0 = 1 then
    pole
  else
    let denom : ℝ := 1 - t 0
    have hdenom : 0 < denom := sub_pos.mpr (lt_of_le_of_ne (stdSimplex.le_one t 0) ht)
    let t_tail : Δ k := ⟨fun j => t j.succ / denom,
      ⟨fun j => div_nonneg (t.2.1 j.succ) hdenom.le, by
        rw [← Finset.sum_div]
        have hsum := t.2.2
        rw [Fin.sum_univ_succ] at hsum
        have : ∑ j : Fin (k + 1), t j.succ = denom := by
          change ∑ j : Fin (k + 1), t.val j.succ = 1 - t.val 0; linarith
        rw [this, div_self hdenom.ne']⟩⟩
    let v : E (n + 1) := t 0 • p + (1 - t 0) • (σ t_tail).val.val
    have hstar := radial_star s hs (σ t_tail).val ((hU _).mp (σ t_tail).property)
      (t 0) (t.2.1 0) (stdSimplex.le_one t 0)
    ⟨⟨‖v‖⁻¹ • v, by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hstar.1)),
        inv_mul_cancel₀ (norm_pos_iff.mpr hstar.1).ne']⟩,
     (hU _).mpr hstar.2⟩

lemma sConeFun_continuous {n : ℕ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (U : Set (Sph (n + 1))) (hU : ∀ x : Sph (n + 1), x ∈ U ↔ -(1 : ℝ) / 2 < s * x.val 0)
    (k : ℕ) (σ : C(Δ k, ↥U)) :
    Continuous (sConeFun s hs U hU k σ) := by
  let p : E (n + 1) := EuclideanSpace.single 0 s
  have hnorm_p : ‖p‖ = 1 := by simp [p]; rcases hs with rfl | rfl <;> norm_num
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases ht : t 0 = 1
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h0 : Continuous (fun u : Δ (k + 1) => u 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    have hnb : ∀ᶠ u in 𝓝 t, |u 0 - 1| < ε / 4 := by
      have : ∀ᶠ u in 𝓝 t, dist (u 0) (t 0) < ε / 4 :=
        (h0.continuousAt).eventually (Metric.ball_mem_nhds _ (by positivity))
      simpa [ht, Real.dist_eq] using this
    filter_upwards [hnb] with u hu
    change dist (sConeFun s hs U hU k σ u).val.val (sConeFun s hs U hU k σ t).val.val < ε
    simp only [sConeFun, ht, dite_true]
    by_cases hu1 : u 0 = 1
    · simp only [hu1, dite_true, dist_self]; exact hε
    · simp only [hu1, dite_false]
      set denom : ℝ := 1 - u 0
      have hdenom_pos : 0 < denom := sub_pos.mpr (lt_of_le_of_ne (stdSimplex.le_one u 0) hu1)
      let tail : Δ k := ⟨fun j => u j.succ / denom,
        ⟨fun j => div_nonneg (u.2.1 j.succ) hdenom_pos.le, by
          rw [← Finset.sum_div]
          have hsum := u.2.2; rw [Fin.sum_univ_succ] at hsum
          have : ∑ j : Fin (k + 1), u j.succ = denom := by
            change ∑ j : Fin (k + 1), u.val j.succ = 1 - u.val 0; linarith
          rw [this, div_self hdenom_pos.ne']⟩⟩
      set v : E (n + 1) := u 0 • p + (1 - u 0) • (σ tail).val.val
      have hdenom_lt : denom < ε / 4 := by
        have := abs_of_neg (show u 0 - 1 < 0 by linarith)
        rw [this] at hu; linarith
      have hv_diff : ‖v - p‖ ≤ 2 * denom := by
        have : v - p = denom • ((σ tail).val.val - p) := by
          simp [v, denom]; module
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hdenom_pos]
        have htri : ‖(σ tail).val.val - p‖ ≤ 2 := by
          calc ‖(σ tail).val.val - p‖ ≤ ‖(σ tail).val.val‖ + ‖p‖ := norm_sub_le _ _
            _ = 1 + 1 := by rw [sph_norm, hnorm_p]
            _ = 2 := by norm_num
        nlinarith
      have hnorm_v_ge : 1 - 2 * denom ≤ ‖v‖ := by
        have := norm_sub_norm_le p v
        rw [hnorm_p, norm_sub_rev] at this
        linarith
      have hnorm_v_ne : ‖v‖ ≠ 0 := by
        have hstar := radial_star s hs (σ tail).val ((hU _).mp (σ tail).property) (u 0) (u.2.1 0) (stdSimplex.le_one u 0)
        exact (norm_pos_iff.mpr hstar.1).ne'
      have hfinal : ‖‖v‖⁻¹ • v - p‖ ≤ 4 * denom := by
        calc ‖‖v‖⁻¹ • v - p‖
            = ‖(‖v‖⁻¹ • v - v) + (v - p)‖ := by abel_nf
          _ ≤ ‖‖v‖⁻¹ • v - v‖ + ‖v - p‖ := norm_add_le _ _
          _ = |1 - ‖v‖| + ‖v - p‖ := by
              congr 1
              rw [show ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v by rw [sub_smul, one_smul],
                norm_smul, Real.norm_eq_abs,
                show (‖v‖⁻¹ - 1) = (1 - ‖v‖) / ‖v‖ by field_simp,
                abs_div, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hnorm_v_ne)),
                div_mul_cancel₀ _ hnorm_v_ne]
          _ ≤ ‖v - p‖ + ‖v - p‖ := by
              gcongr
              rw [← hnorm_p, abs_sub_comm]
              exact abs_norm_sub_norm_le v p
          _ ≤ 4 * denom := by linarith
      rw [dist_eq_norm]
      linarith
  · have hopen : IsOpen {u : Δ (k + 1) | u 0 ≠ 1} :=
      isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)
    have hcont_on : ContinuousOn (sConeFun s hs U hU k σ) {u : Δ (k + 1) | u 0 ≠ 1} := by
      let tailFun : {u : Δ (k + 1) | u 0 ≠ 1} → Δ k := fun u =>
        ⟨fun j => u.1 j.succ / (1 - u.1 0),
          ⟨fun j => div_nonneg (u.1.2.1 j.succ) (sub_pos.mpr (lt_of_le_of_ne (stdSimplex.le_one u.1 0) u.2)).le, by
            rw [← Finset.sum_div]
            have hsum := u.1.2.2; rw [Fin.sum_univ_succ] at hsum
            have : ∑ j : Fin (k + 1), u.1 j.succ = 1 - u.1 0 := by
              change ∑ j : Fin (k + 1), u.1.val j.succ = 1 - u.1.val 0; linarith
            rw [this,
              div_self (sub_pos.mpr (lt_of_le_of_ne (stdSimplex.le_one u.1 0) u.2)).ne']⟩⟩
      have htail_cont : Continuous tailFun := by
        refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
        exact ((continuous_apply j.succ).comp (continuous_subtype_val.comp continuous_subtype_val)).div
          (continuous_const.sub ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)))
          (fun u => (sub_pos.mpr (lt_of_le_of_ne (stdSimplex.le_one u.1 0) u.2)).ne')
      let vFun : {u : Δ (k + 1) | u 0 ≠ 1} → E (n + 1) := fun u =>
        u.1 0 • p + (1 - u.1 0) • (σ (tailFun u)).val.val
      have hv_cont : Continuous vFun := by
        have hu0 : Continuous (fun u : {u : Δ (k + 1) | u 0 ≠ 1} => u.1 0) :=
          (continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)
        exact (hu0.smul continuous_const).add
          ((continuous_const.sub hu0).smul
            (continuous_subtype_val.comp (continuous_subtype_val.comp (σ.continuous.comp htail_cont))))
      have hv_ne : ∀ u, ‖vFun u‖ ≠ 0 := fun u => by
        have hstar := radial_star s hs (σ (tailFun u)).val ((hU _).mp (σ (tailFun u)).property)
          (u.1 0) (u.1.2.1 0) (stdSimplex.le_one u.1 0)
        exact (norm_pos_iff.mpr hstar.1).ne'
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : Set.domRestrict {u : Δ (k + 1) | u 0 ≠ 1} (sConeFun s hs U hU k σ) =
          fun u => ⟨⟨‖vFun u‖⁻¹ • vFun u, by
            rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (norm_ne_zero_iff.mp (hv_ne u)))),
              inv_mul_cancel₀ (hv_ne u)]⟩, by
            have hstar := radial_star s hs (σ (tailFun u)).val ((hU _).mp (σ (tailFun u)).property)
              (u.1 0) (u.1.2.1 0) (stdSimplex.le_one u.1 0)
            exact (hU _).mpr hstar.2⟩ := by
        funext u; apply Subtype.ext; apply Subtype.ext
        change (sConeFun s hs U hU k σ u.1).val.val = ‖vFun u‖⁻¹ • vFun u
        simp only [sConeFun, show u.1 0 ≠ 1 from u.2, dite_false]
        rfl
      rw [heq]
      exact ((hv_cont.norm.inv₀ hv_ne).smul hv_cont).subtype_mk _ |>.subtype_mk _
    exact hcont_on.continuousAt (hopen.mem_nhds ht)

noncomputable def sConeSimp {n : ℕ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (U : Set (Sph (n + 1))) (hU : ∀ x : Sph (n + 1), x ∈ U ↔ -(1 : ℝ) / 2 < s * x.val 0)
    (k : ℕ) (σ : C(Δ k, ↥U)) : C(Δ (k + 1), ↥U) :=
  ⟨sConeFun s hs U hU k σ, sConeFun_continuous s hs U hU k σ⟩

lemma sFace_zero_sConeSimp {n : ℕ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (U : Set (Sph (n + 1))) (hU : ∀ x : Sph (n + 1), x ∈ U ↔ -(1 : ℝ) / 2 < s * x.val 0)
    (k : ℕ) (σ : C(Δ k, ↥U)) :
    sFace 0 (sConeSimp s hs U hU k σ) = σ := by
  ext t c
  have h0 : faceMap 0 t 0 = 0 := by
    rw [faceMap_apply_eq_sum]; simp
  have hsucc : ∀ j : Fin (k + 1), faceMap 0 t j.succ = t j := by
    intro j
    rw [faceMap_apply_eq_sum]
    have : (Finset.univ.filter fun u : Fin (k + 1) => Fin.succAbove 0 u = j.succ) = {j} := by
      ext u; simp
    rw [this, Finset.sum_singleton]
  change (sConeFun s hs U hU k σ (faceMap 0 t)).val.val c = (σ t).val.val c
  simp only [sConeFun, h0, zero_ne_one, dite_false, sub_zero, zero_smul, zero_add, one_smul,
    sph_norm, inv_one]
  have htail_id : (⟨fun j : Fin (k + 1) => faceMap 0 t j.succ / 1,
      ⟨fun j => by dsimp only; rw [div_one]; exact (faceMap 0 t).2.1 j.succ,
       by simp_rw [div_one, hsucc]; exact t.2.2⟩⟩ : Δ k) = t := by
    ext j; change faceMap 0 t j.succ / 1 = t j; rw [div_one, hsucc]
  exact congrArg (fun (y : Δ k) => (σ y).val.val c) htail_id

lemma sFace_one_sConeSimp_zero {n : ℕ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (U : Set (Sph (n + 1))) (hU : ∀ x : Sph (n + 1), x ∈ U ↔ -(1 : ℝ) / 2 < s * x.val 0)
    (σ : C(Δ 0, ↥U)) :
    sFace 1 (sConeSimp s hs U hU 0 σ) =
      ContinuousMap.const (Δ 0)
        ⟨⟨EuclideanSpace.single 0 s, by rw [mem_sphere, dist_zero_right]; simp; rcases hs with rfl | rfl <;> norm_num⟩,
         (hU _).mpr (by simp; rcases hs with rfl | rfl <;> norm_num)⟩ := by
  ext t c
  have h0 : faceMap 1 t 0 = 1 := by
    rw [faceMap_apply_eq_sum]
    have : (Finset.univ.filter fun u : Fin 1 => Fin.succAbove (1 : Fin 2) u = 0) = {0} := by
      ext u; fin_cases u; simp
    simp [this, stdSimplex.eq_one_of_unique]
  change (sConeFun s hs U hU 0 σ (faceMap 1 t)).val.val c = _
  simp [sConeFun, h0]

lemma sFace_succ_sConeSimp {n : ℕ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (U : Set (Sph (n + 1))) (hU : ∀ x : Sph (n + 1), x ∈ U ↔ -(1 : ℝ) / 2 < s * x.val 0)
    (k : ℕ) (σ : C(Δ (k + 1), ↥U)) (i : Fin (k + 2)) :
    sFace i.succ (sConeSimp s hs U hU (k + 1) σ) =
      sConeSimp s hs U hU k (sFace i σ) := by
  ext t c
  have h0 : faceMap i.succ t 0 = t 0 := by
    rw [faceMap_apply_eq_sum]
    have : (Finset.univ.filter fun u : Fin (k + 2) => i.succ.succAbove u = 0) = {0} := by
      ext u; cases u using Fin.cases with
      | zero => simp [Fin.succAbove]
      | succ r => simp [Fin.succ_succAbove_succ]
    simp [this]
  have htail_eq : ∀ (ht : t 0 ≠ 1) (j : Fin (k + 2)),
      faceMap i.succ t j.succ / (1 - t 0) =
      faceMap i ⟨fun r => t r.succ / (1 - t 0),
        ⟨fun r => div_nonneg (t.2.1 r.succ) (sub_pos.mpr (lt_of_le_of_ne (stdSimplex.le_one t 0) ht)).le, by
          rw [← Finset.sum_div]
          have hsum := t.2.2; rw [Fin.sum_univ_succ] at hsum
          have : ∑ r : Fin (k + 1), t r.succ = 1 - t 0 := by
            change ∑ r : Fin (k + 1), t.val r.succ = 1 - t.val 0; linarith
          rw [this,
            div_self (sub_pos.mpr (lt_of_le_of_ne (stdSimplex.le_one t 0) ht)).ne']⟩⟩ j := by
    intro ht j
    rw [faceMap_apply_eq_sum, faceMap_apply_eq_sum, Finset.sum_div]
    refine Finset.sum_bij (fun u hu => u.pred (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        intro h; subst h; simp [Fin.succAbove] at hu
        exact (Fin.succ_ne_zero j hu.symm).elim)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hu' : (u.pred (by
          intro h; subst h; simp [Fin.succAbove] at hu
          exact (Fin.succ_ne_zero j hu.symm).elim)).succ = u := Fin.succ_pred _ _
      rw [← hu', Fin.succ_succAbove_succ] at hu
      exact Fin.succ_injective _ hu
    · intro u₁ _ u₂ _ h; simpa using congrArg Fin.succ h
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨r.succ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_succAbove_succ, hr]
    · intro u hu
      change t u / (1 - t 0) = t ((u.pred (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        intro h; subst h; simp [Fin.succAbove] at hu
        exact (Fin.succ_ne_zero j hu.symm).elim)).succ) / (1 - t 0)
      rw [Fin.succ_pred]
  change (sConeFun s hs U hU (k + 1) σ (faceMap i.succ t)).val.val c =
         (sConeFun s hs U hU k (sFace i σ) t).val.val c
  by_cases ht : t 0 = 1
  · simp [sConeFun, h0, ht]
  · simp only [sConeFun, h0, ht, dite_false]
    have hdenom : 0 < 1 - t 0 := sub_pos.mpr (lt_of_le_of_ne (stdSimplex.le_one t 0) ht)
    let lhsT : Δ (k + 1) := ⟨fun j => faceMap i.succ t j.succ / (1 - t 0),
      ⟨fun j => div_nonneg ((faceMap i.succ t).2.1 j.succ) hdenom.le, by
        rw [← Finset.sum_div]
        have hsum := (faceMap i.succ t).2.2; rw [Fin.sum_univ_succ] at hsum
        have : ∑ j : Fin (k + 2), faceMap i.succ t j.succ = 1 - t 0 := by
          have h0' : (faceMap i.succ t).val 0 = t.val 0 := h0
          change ∑ j : Fin (k + 2), (faceMap i.succ t).val j.succ = 1 - t.val 0; linarith
        rw [this, div_self hdenom.ne']⟩⟩
    let rhsT : Δ k := ⟨fun r => t r.succ / (1 - t 0),
      ⟨fun r => div_nonneg (t.2.1 r.succ) hdenom.le, by
        rw [← Finset.sum_div]
        have hsum := t.2.2; rw [Fin.sum_univ_succ] at hsum
        have : ∑ r : Fin (k + 1), t r.succ = 1 - t 0 := by
          change ∑ r : Fin (k + 1), t.val r.succ = 1 - t.val 0; linarith
        rw [this, div_self hdenom.ne']⟩⟩
    have hmap : lhsT = faceMap i rhsT := by
      ext j; exact htail_eq ht j
    have hσ : (σ lhsT).val.val = ((sFace i σ) rhsT).val.val := by
      rw [hmap]; rfl
    exact congrArg (fun (y : E (n + 1)) =>
      ((‖t 0 • EuclideanSpace.single 0 s + (1 - t 0) • y‖⁻¹ •
        (t 0 • EuclideanSpace.single 0 s + (1 - t 0) • y)) : E (n + 1)) c) hσ

noncomputable def sCone {n : ℕ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (U : Set (Sph (n + 1))) (hU : ∀ x : Sph (n + 1), x ∈ U ↔ -(1 : ℝ) / 2 < s * x.val 0)
    (k : ℕ) : SC ↥U k →ₗ[ℤ] SC ↥U (k + 1) :=
  Finsupp.linearCombination ℤ fun σ => Finsupp.single (sConeSimp s hs U hU k σ) 1

lemma bdry_sCone_zero {n : ℕ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (U : Set (Sph (n + 1))) (hU : ∀ x : Sph (n + 1), x ∈ U ↔ -(1 : ℝ) / 2 < s * x.val 0)
    (x : SC ↥U 0) (haug : aug x = 0) :
    bdry 0 (sCone s hs U hU 0 x) = x := by
  let pole : ↥U := ⟨⟨EuclideanSpace.single 0 s,
    by rw [mem_sphere, dist_zero_right]; simp; rcases hs with rfl | rfl <;> norm_num⟩,
    (hU _).mpr (by simp; rcases hs with rfl | rfl <;> norm_num)⟩
  suffices ∀ y : SC ↥U 0, bdry 0 (sCone s hs U hU 0 y) =
      y - aug y • Finsupp.single (ContinuousMap.const (Δ 0) pole) 1 by
    rw [this, haug, zero_smul, sub_zero]
  intro y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg, add_smul]; abel
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, map_smul, map_smul]
    have hbase : bdry 0 (sCone s hs U hU 0 (Finsupp.single σ 1)) =
        Finsupp.single σ 1 - Finsupp.single (ContinuousMap.const (Δ 0) pole) 1 := by
      rw [show sCone s hs U hU 0 (Finsupp.single σ 1) = Finsupp.single (sConeSimp s hs U hU 0 σ) 1 by
        simp [sCone]]
      rw [bdry_single, Fin.sum_univ_two, sFace_zero_sConeSimp, sFace_one_sConeSimp_zero]
      simp [pole, sub_eq_add_neg]
    rw [hbase, aug_single, smul_eq_mul, mul_one, smul_sub]

lemma bdry_sCone_succ {n : ℕ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (U : Set (Sph (n + 1))) (hU : ∀ x : Sph (n + 1), x ∈ U ↔ -(1 : ℝ) / 2 < s * x.val 0)
    (k : ℕ) (x : SC ↥U (k + 1)) (hcyc : bdry k x = 0) :
    bdry (k + 1) (sCone s hs U hU (k + 1) x) = x := by
  suffices ∀ y : SC ↥U (k + 1), bdry (k + 1) (sCone s hs U hU (k + 1) y) =
      y - sCone s hs U hU k (bdry k y) by
    rw [this, hcyc, map_zero, sub_zero]
  intro y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]; abel
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, map_smul, map_smul,
      map_smul, ← smul_sub]
    congr 1
    simp only [sCone, Finsupp.linearCombination_single, one_smul, bdry_single, map_sum, map_smul]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, sFace_zero_sConeSimp,
      Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
      sFace_succ_sConeSimp]
    abel

/-- Equatorial inclusion `S^n ↪ S^{n+1}` inserting `0` at coordinate `0`. -/
noncomputable def eqMap (n : ℕ) : C(Sph n, Sph (n + 1)) :=
  ⟨fun x => ⟨WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 x.val.ofLp), by
    rw [mem_sphere, dist_zero_right]
    have h := norm_sq_split (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 x.val.ofLp) : E (n + 1))
    simp only [Fin.cons_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, Fin.cons_succ] at h
    have hx := sph_norm x
    change ‖(WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 x.val.ofLp) : E (n + 1))‖ = 1
    have heq : (WithLp.toLp 2 (fun i : Fin (n + 1) => x.val.ofLp i) : E n) = x.val := rfl
    rw [heq, hx, one_pow] at h
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 x.val.ofLp) : E (n + 1))]⟩,
   by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    cases i using Fin.cases with
    | zero => simp [continuous_const]
    | succ j => exact (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val⟩

lemma eqMap_mem_inter (n : ℕ) (x : Sph n) : eqMap n x ∈ Upos n ∩ Uneg n := by
  simp [Upos, Uneg, eqMap]; norm_num

noncomputable def eqRet (n : ℕ) : C(↥(Upos n ∩ Uneg n), Sph n) :=
  ⟨fun x =>
    let tail : E n := WithLp.toLp 2 (fun i : Fin (n + 1) => x.val.val i.succ)
    have ht_pos : 0 < ‖tail‖ := by
      have h := norm_sq_split x.val.val
      rw [sph_norm, one_pow] at h
      have h1 : -(1 : ℝ) / 2 < x.val.val 0 := x.property.1
      have h2 : x.val.val 0 < (1 : ℝ) / 2 := x.property.2
      nlinarith [norm_nonneg tail]
    ⟨‖tail‖⁻¹ • tail, by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht_pos), inv_mul_cancel₀ ht_pos.ne']⟩,
   by
    let tailFun : ↥(Upos n ∩ Uneg n) → E n := fun x =>
      WithLp.toLp 2 (fun i : Fin (n + 1) => x.val.val i.succ)
    have htail_cont : Continuous tailFun :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        (PiLp.continuous_apply 2 _ i.succ).comp (continuous_subtype_val.comp continuous_subtype_val))
    have htail_ne : ∀ x, ‖tailFun x‖ ≠ 0 := fun x => by
      have h := norm_sq_split x.val.val
      rw [sph_norm, one_pow] at h
      have h1 : -(1 : ℝ) / 2 < x.val.val 0 := x.property.1
      have h2 : x.val.val 0 < (1 : ℝ) / 2 := x.property.2
      nlinarith [norm_nonneg (tailFun x)]
    exact ((htail_cont.norm.inv₀ htail_ne).smul htail_cont).subtype_mk _⟩

lemma eqRet_eqMap (n : ℕ) (x : Sph n) :
    eqRet n ⟨eqMap n x, eqMap_mem_inter n x⟩ = x := by
  apply Subtype.ext
  change ‖(WithLp.toLp 2 (fun i : Fin (n + 1) => x.val.ofLp i) : E n)‖⁻¹ • x.val = x.val
  have heq : (WithLp.toLp 2 (fun i : Fin (n + 1) => x.val.ofLp i) : E n) = x.val := rfl
  rw [heq, sph_norm, inv_one, one_smul]

/-- Key Mayer–Vietoris inductive step for non-boundary cycles. -/
lemma nonboundary_step {n : ℕ} (z : SC (Sph n) n)
    (hfill : ∀ (s : ℝ) (_hs : s = 1 ∨ s = -1) (U : Set (Sph (n + 1)))
      (_hU : ∀ x : Sph (n + 1), x ∈ U ↔ -(1 : ℝ) / 2 < s * x.val 0)
      (hsub : ∀ x : Sph n, eqMap n x ∈ U),
      ∃ a : SC ↥U (n + 1), bdry n a =
        pushSC ⟨fun x => ⟨eqMap n x, hsub x⟩, (eqMap n).continuous.subtype_mk _⟩ n z)
    (hnb : ¬ ∃ w : SC (Sph n) (n + 1), bdry n w = z) :
    ∃ z' : SC (Sph (n + 1)) (n + 1), bdry n z' = 0 ∧
      ¬ ∃ w : SC (Sph (n + 1)) (n + 2), bdry (n + 1) w = z' := by
  have hUpos : ∀ x : Sph (n + 1), x ∈ Upos n ↔ -(1 : ℝ) / 2 < (1 : ℝ) * x.val 0 := by
    intro x; simp [Upos]
  have hUneg : ∀ x : Sph (n + 1), x ∈ Uneg n ↔ -(1 : ℝ) / 2 < (-1 : ℝ) * x.val 0 := by
    intro x; simp [Uneg]; constructor <;> intro h <;> linarith
  obtain ⟨a, ha⟩ := hfill 1 (Or.inl rfl) (Upos n) hUpos (fun x => (eqMap_mem_inter n x).1)
  obtain ⟨b, hb⟩ := hfill (-1) (Or.inr rfl) (Uneg n) hUneg (fun x => (eqMap_mem_inter n x).2)
  let z' : SC (Sph (n + 1)) (n + 1) := pushSC (incU (Upos n)) (n + 1) a - pushSC (incU (Uneg n)) (n + 1) b
  refine ⟨z', ?_, ?_⟩
  · change bdry n (pushSC (incU (Upos n)) (n + 1) a - pushSC (incU (Uneg n)) (n + 1) b) = 0
    rw [map_sub, bdry_pushSC, bdry_pushSC, ha, hb, pushSC_comp, pushSC_comp]
    have : (incU (Upos n)).comp ⟨fun x => ⟨eqMap n x, (eqMap_mem_inter n x).1⟩,
              (eqMap n).continuous.subtype_mk _⟩ =
           (incU (Uneg n)).comp ⟨fun x => ⟨eqMap n x, (eqMap_mem_inter n x).2⟩,
              (eqMap n).continuous.subtype_mk _⟩ := rfl
    rw [this, sub_self]
  · rintro ⟨w, hw⟩
    have hz'_small : IsSmallChain (Upos n) (Uneg n) (n + 1) z' := by
      have ha_s : IsSmallChain (Upos n) (Uneg n) (n + 1) (pushSC (incU (Upos n)) (n + 1) a) := by
        rw [show pushSC (incU (Upos n)) (n + 1) a = pushSC (incU (Upos n)) (n + 1) (Finsupp.sum a Finsupp.single) by rw [Finsupp.sum_single]]
        rw [Finsupp.sum, map_sum]
        refine isSmallChain_sum _ _ fun σ _ => ?_
        rw [show Finsupp.single σ (a σ) = (a σ) • Finsupp.single σ 1 by simp, map_smul, pushSC_single]
        refine isSmallChain_smul _ fun τ hτ => ?_
        have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
        exact heq ▸ Or.inl fun _ ⟨s, hs⟩ => hs ▸ (σ s).2
      have hb_s : IsSmallChain (Upos n) (Uneg n) (n + 1) (pushSC (incU (Uneg n)) (n + 1) b) := by
        rw [show pushSC (incU (Uneg n)) (n + 1) b = pushSC (incU (Uneg n)) (n + 1) (Finsupp.sum b Finsupp.single) by rw [Finsupp.sum_single]]
        rw [Finsupp.sum, map_sum]
        refine isSmallChain_sum _ _ fun σ _ => ?_
        rw [show Finsupp.single σ (b σ) = (b σ) • Finsupp.single σ 1 by simp, map_smul, pushSC_single]
        refine isSmallChain_smul _ fun τ hτ => ?_
        have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
        exact heq ▸ Or.inr fun _ ⟨s, hs⟩ => hs ▸ (σ s).2
      rw [show z' = pushSC (incU (Upos n)) (n + 1) a + (-1 : ℤ) • pushSC (incU (Uneg n)) (n + 1) b by
        simp [z', sub_eq_add_neg]]
      exact isSmallChain_add ha_s (isSmallChain_smul _ hb_s)
    let w' := Srho (isOpen_Upos n) (isOpen_Uneg n) (Upos_union_Uneg n) (n + 2) w
    have hw' : bdry (n + 1) w' = z' := by
      rw [bdry_Srho, hw, Srho_of_isSmallChain _ _ _ _ hz'_small]
    have hw'_small : IsSmallChain (Upos n) (Uneg n) (n + 2) w' :=
      Srho_isSmallChain _ _ _ _ w
    obtain ⟨c, d, hcd⟩ := split_smallChain hw'_small
    have hsplit : pushSC (incU (Upos n)) (n + 1) (a - bdry (n + 1) c) =
        pushSC (incU (Uneg n)) (n + 1) (b + bdry (n + 1) d) := by
      have := congrArg (bdry (n + 1)) hcd
      rw [map_add, hw', bdry_pushSC, bdry_pushSC] at this
      simp only [map_sub, map_add]
      -- `bdry c + bdry d = a - b`
      have heq1 : pushSC (incU (Upos n)) (n + 1) a - pushSC (incU (Uneg n)) (n + 1) b =
          pushSC (incU (Upos n)) (n + 1) (bdry (n + 1) c) +
          pushSC (incU (Uneg n)) (n + 1) (bdry (n + 1) d) := by
        calc _ = z' := rfl
          _ = _ := this.symm
      calc pushSC (incU (Upos n)) (n + 1) a - pushSC (incU (Upos n)) (n + 1) (bdry (n + 1) c)
          = (pushSC (incU (Upos n)) (n + 1) a - pushSC (incU (Uneg n)) (n + 1) b) +
              pushSC (incU (Uneg n)) (n + 1) b - pushSC (incU (Upos n)) (n + 1) (bdry (n + 1) c) := by abel
        _ = pushSC (incU (Uneg n)) (n + 1) b + pushSC (incU (Uneg n)) (n + 1) (bdry (n + 1) d) := by
              rw [heq1]; abel
    obtain ⟨u, hu⟩ := pullback_inter hsplit
    let incUV_U : C(↥(Upos n ∩ Uneg n), ↥(Upos n)) :=
      ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩
    let eqUV : C(Sph n, ↥(Upos n ∩ Uneg n)) :=
      ⟨fun x => ⟨eqMap n x, eqMap_mem_inter n x⟩, (eqMap n).continuous.subtype_mk _⟩
    have hbu : bdry n u = pushSC eqUV n z := by
      apply pushSC_injective incUV_U (Set.inclusion_injective Set.inter_subset_left) n
      rw [← bdry_pushSC, hu, map_sub, bdry_bdry, sub_zero, ha, pushSC_comp]
      rfl
    apply hnb
    refine ⟨pushSC (eqRet n) (n + 1) u, ?_⟩
    rw [bdry_pushSC, hbu, pushSC_comp]
    have hret : (eqRet n).comp eqUV = ContinuousMap.id (Sph n) := by
      ext x c; exact congrArg (fun y : Sph n => y.val c) (eqRet_eqMap n x)
    rw [hret, pushSC_id]

lemma exists_nonboundary_S0 :
    ∃ z : SC (Sph 0) 0, aug z = 0 ∧ ¬ ∃ w : SC (Sph 0) 1, bdry 0 w = z := by
  let p : Sph 0 := ⟨EuclideanSpace.single 0 1, by rw [mem_sphere, dist_zero_right]; simp⟩
  let q : Sph 0 := ⟨EuclideanSpace.single 0 (-1), by rw [mem_sphere, dist_zero_right]; simp⟩
  let cp : C(Δ 0, Sph 0) := ContinuousMap.const (Δ 0) p
  let cq : C(Δ 0, Sph 0) := ContinuousMap.const (Δ 0) q
  let z : SC (Sph 0) 0 := Finsupp.single cp 1 - Finsupp.single cq 1
  refine ⟨z, by simp [z], ?_⟩
  let ε : SC (Sph 0) 0 →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ fun σ => if 0 < (σ (stdSimplex.vertex 0)).val 0 then 1 else 0
  have hε_bdry : ∀ w : SC (Sph 0) 1, ε (bdry 0 w) = 0 := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single σ c =>
      rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, map_smul]
      suffices ε (bdry 0 (Finsupp.single σ 1)) = 0 by
        simpa [this] using congrArg (c • ·) this
      have hconn : (0 < (sFace 0 σ (stdSimplex.vertex 0)).val 0) ↔
          (0 < (sFace 1 σ (stdSimplex.vertex 0)).val 0) := by
        have hne : ∀ s : Δ 1, (σ s).val 0 ≠ 0 := by
          intro s h0
          have h := sph_norm (σ s)
          rw [EuclideanSpace.norm_eq] at h
          simp [h0] at h
        let f : Δ 1 → ℝ := fun s => (σ s).val 0
        have hf : Continuous f := (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp σ.continuous)
        have hpos_open : IsOpen {s : Δ 1 | 0 < f s} := isOpen_lt continuous_const hf
        have hneg_open : IsOpen {s : Δ 1 | f s < 0} := isOpen_lt hf continuous_const
        have hcompl : {s : Δ 1 | 0 < f s}ᶜ = {s : Δ 1 | f s < 0} := by
          ext s; simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
          exact ⟨fun h => lt_of_le_of_ne h (hne s), le_of_lt⟩
        have hclopen : IsClopen {s : Δ 1 | 0 < f s} := ⟨isOpen_compl_iff.mp (hcompl ▸ hneg_open), hpos_open⟩
        rcases isClopen_iff.mp hclopen with hemp | huniv
        · constructor <;> intro h <;> exact ((Set.eq_empty_iff_forall_notMem.mp hemp _) h).elim
        · constructor <;> intro _ <;> exact (Set.eq_univ_iff_forall.mp huniv _)
      simp [ε, Fin.sum_univ_two, hconn]
  rintro ⟨w, hw⟩
  have h1 := hε_bdry w
  rw [hw] at h1
  simp [ε, z, cp, cq, p, q] at h1
  norm_num at h1

lemma exists_nonboundary_S1 :
    ∃ z : SC (Sph 1) 1, bdry 0 z = 0 ∧ ¬ ∃ w : SC (Sph 1) 2, bdry 1 w = z := by
  obtain ⟨z0, haug0, hnb0⟩ := exists_nonboundary_S0
  have := nonboundary_step z0
    (fun s hs U hU hsub =>
      ⟨sCone s hs U hU 0 (pushSC ⟨fun x => ⟨eqMap 0 x, hsub x⟩, (eqMap 0).continuous.subtype_mk _⟩ 0 z0),
       bdry_sCone_zero s hs U hU _ (by rw [aug_pushSC, haug0])⟩)
    hnb0
  exact this

lemma exists_nonboundary_succ {m : ℕ}
    (h : ∃ z : SC (Sph (m + 1)) (m + 1), bdry m z = 0 ∧
      ¬ ∃ w : SC (Sph (m + 1)) (m + 2), bdry (m + 1) w = z) :
    ∃ z : SC (Sph (m + 2)) (m + 2), bdry (m + 1) z = 0 ∧
      ¬ ∃ w : SC (Sph (m + 2)) (m + 3), bdry (m + 2) w = z := by
  obtain ⟨z, hcyc, hnb⟩ := h
  exact nonboundary_step z
    (fun s hs U hU hsub =>
      let j : C(Sph (m + 1), ↥U) := ⟨fun x => ⟨eqMap (m + 1) x, hsub x⟩, (eqMap (m + 1)).continuous.subtype_mk _⟩
      ⟨sCone s hs U hU (m + 1) (pushSC j (m + 1) z),
       bdry_sCone_succ s hs U hU m _ (by rw [bdry_pushSC, hcyc, map_zero])⟩)
    hnb

lemma exists_nonboundary_S4 :
    ∃ z : SC (Sph 4) 4, bdry 3 z = 0 ∧ ¬ ∃ w : SC (Sph 4) 5, bdry 4 w = z :=
  exists_nonboundary_succ (exists_nonboundary_succ (exists_nonboundary_succ exists_nonboundary_S1))

end H2Proof

theorem OMA.solution : OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H1_R1.H2 := by
  obtain ⟨z, hz, hnb⟩ := H2Proof.exists_nonboundary_S4
  exact H2Proof.not_isZero_homology_of_nonboundary
    (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) 3 z hz hnb
