import OMAStatements.S_mo_495257
import Mathlib

/-!
# Proof for MO 495257

Every smooth top-degree differential form on an open subset `U ⊆ ℝ^{2n}` (`n ≥ 1`) is exact
(`H^{2n}_dR(U) = 0`), constructed via a filled compact exhaustion without trapped components,
shell-by-shell mass pushing along overlapping open-box chains, and the compactly-supported
box Poincaré lemma. For `n = 0`, `Pf(Ω(t))` is identically the constant `0`-form `1`.
-/

namespace Mo495257Proof

open OMA.S_mo_495257 ContinuousAlternatingMap Set Filter MeasureTheory
open scoped Topology

abbrev stdBasis (m : ℕ) (i : Fin m) : Fin m → ℝ := Pi.single i (1 : ℝ)

lemma wedgeCoords_apply_strictMono {m : ℕ} :
    ∀ (k : ℕ) (idx row : Fin k → Fin m), StrictMono idx → StrictMono row →
      wedgeCoords k idx (fun r => stdBasis m (row r)) = if idx = row then 1 else 0
  | 0, idx, row, _, _ => by
      have h : idx = row := Subsingleton.elim idx row
      simp [wedgeCoords, h]
  | k + 1, idx, row, hidx, hrow => by
      simp only [wedgeCoords, alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hih : ∀ t : Fin (k + 1),
          wedgeCoords k (idx ∘ Fin.succ)
            (t.removeNth (fun r => stdBasis m (row r))) =
          if idx ∘ Fin.succ = row ∘ t.succAbove then 1 else 0 := by
        intro t
        have hrem : t.removeNth (fun r => stdBasis m (row r)) =
            fun r => stdBasis m ((row ∘ t.succAbove) r) := rfl
        rw [hrem]
        exact wedgeCoords_apply_strictMono k (idx ∘ Fin.succ) (row ∘ t.succAbove)
          (hidx.comp Fin.strictMono_succ) (hrow.comp (Fin.strictMono_succAbove t))
      simp_rw [hih]
      rcases lt_trichotomy (idx 0) (row 0) with hlt | heq | hgt
      · have hne : idx ≠ row := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        rw [if_neg hne]
        apply Finset.sum_eq_zero
        intro t _
        have hlt_t : idx 0 < row t := lt_of_lt_of_le hlt (hrow.monotone (Fin.zero_le t))
        have h0 : stdBasis m (row t) (idx 0) = 0 :=
          Pi.single_eq_of_ne (M := fun _ => ℝ) (ne_of_lt hlt_t) (1 : ℝ)
        rw [h0]
        simp
      · have hzero : ∀ t : Fin (k + 1), t ≠ 0 → stdBasis m (row t) (idx 0) = 0 := by
          intro t ht
          have hne_rt : idx 0 ≠ row t := by
            rw [heq]
            exact fun h => ht (hrow.injective h.symm)
          exact Pi.single_eq_of_ne (M := fun _ => ℝ) hne_rt (1 : ℝ)
        rw [Finset.sum_eq_single 0]
        · have h1 : stdBasis m (row 0) (idx 0) = 1 := by
            rw [heq]; exact Pi.single_eq_same (M := fun _ => ℝ) (row 0) (1 : ℝ)
          have hsucc : (0 : Fin (k + 1)).succAbove = Fin.succ := by
            ext r; simp [Fin.succAbove]
          rw [h1, hsucc]
          simp only [Fin.val_zero, pow_zero, one_smul, one_mul]
          by_cases hs : idx ∘ Fin.succ = row ∘ Fin.succ
          · have hfull : idx = row := funext fun r =>
              Fin.cases heq (fun s => congrFun hs s) r
            simp [hfull]
          · have hfull : idx ≠ row := fun h => hs (by rw [h])
            simp [hs, hfull]
        · intro t _ ht
          simp [hzero t ht]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · have hne : idx ≠ row := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
        rw [if_neg hne]
        apply Finset.sum_eq_zero
        intro t _
        by_cases ht : t = 0
        · subst ht
          have h0 : stdBasis m (row 0) (idx 0) = 0 :=
            Pi.single_eq_of_ne (M := fun _ => ℝ) (ne_of_gt hgt) (1 : ℝ)
          simp [h0]
        · by_cases hk : k = 0
          · subst hk
            exact absurd (Fin.eq_zero t) ht
          · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
            let z : Fin k := ⟨0, hkpos⟩
            have hlt_s : (row ∘ t.succAbove) z < (idx ∘ Fin.succ) z := by
              have ht0 : (0 : Fin (k + 1)) < t := Fin.pos_of_ne_zero ht
              have hsz : t.succAbove z = 0 := by
                simp [Fin.succAbove, z, ht0]
              simp only [Function.comp_apply, hsz]
              exact lt_trans hgt (hidx (Fin.succ_pos z))
            have hne_s : idx ∘ Fin.succ ≠ row ∘ t.succAbove := fun h => by
              have := congrFun h z
              exact ne_of_gt hlt_s this
            simp [hne_s]

lemma wedgeCoords_id_basis (m : ℕ) :
    wedgeCoords m id (stdBasis m) = 1 := by
  have := wedgeCoords_apply_strictMono m id id strictMono_id strictMono_id
  simpa using this

lemma wedgeCoords_succAbove_removeNth {k : ℕ} (i j : Fin (k + 1)) :
    wedgeCoords k j.succAbove (i.removeNth (stdBasis (k + 1))) = if i = j then 1 else 0 := by
  have hrem : i.removeNth (stdBasis (k + 1)) =
      fun r => stdBasis (k + 1) (i.succAbove r) := rfl
  rw [hrem]
  rw [wedgeCoords_apply_strictMono k j.succAbove i.succAbove
    (Fin.strictMono_succAbove j) (Fin.strictMono_succAbove i)]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : j.succAbove ≠ i.succAbove := by
      intro h
      have hset : Set.range j.succAbove = Set.range i.succAbove := by rw [h]
      rw [Fin.range_succAbove, Fin.range_succAbove] at hset
      have : i ∈ ({j}ᶜ : Set (Fin (k + 1))) := by simp [hij]
      rw [hset] at this
      simp at this
    simp [hij, hne]

lemma topForm_eq_smul_wedgeCoords {m : ℕ}
    (ω : (Fin m → ℝ) [⋀^Fin m]→L[ℝ] ℝ) :
    ω = ω (stdBasis m) • wedgeCoords m id := by
  ext v
  let e := Pi.basisFun ℝ (Fin m)
  have h1 := congrFun (congrArg DFunLike.coe (ω.toAlternatingMap.eq_smul_basis_det e)) v
  have h2 := congrFun (congrArg DFunLike.coe
    ((wedgeCoords m id).toAlternatingMap.eq_smul_basis_det e)) v
  have he : (e : Fin m → Fin m → ℝ) = stdBasis m := funext fun i => Pi.basisFun_apply ℝ (Fin m) i
  simp only [AlternatingMap.smul_apply, smul_eq_mul, coe_toAlternatingMap, he] at h1 h2
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, h1, h2, wedgeCoords_id_basis, one_mul]

noncomputable def interiorVol {k : ℕ}
    (X : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (x : Fin (k + 1) → ℝ) : (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (j : ℕ) * X x j) • wedgeCoords k j.succAbove

lemma contDiffOn_interiorVol {k : ℕ} {U : Set (Fin (k + 1) → ℝ)}
    {X : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (interiorVol X) U := by
  unfold interiorVol
  refine ContDiffOn.sum fun j _ => ?_
  have hXj : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => X x j) U :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) j).contDiff.comp_contDiffOn
      hX
  exact (contDiffOn_const.mul hXj).smul contDiffOn_const

lemma extDeriv_interiorVol {k : ℕ}
    {X : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)} {x : Fin (k + 1) → ℝ}
    (hX : DifferentiableAt ℝ X x) :
    extDeriv (interiorVol X) x =
      (∑ j : Fin (k + 1), fderiv ℝ (fun y => X y j) x (stdBasis (k + 1) j)) •
        wedgeCoords (k + 1) id := by
  rw [topForm_eq_smul_wedgeCoords (extDeriv (interiorVol X) x)]
  congr 1
  have hdiff : DifferentiableAt ℝ (interiorVol X) x := by
    unfold interiorVol
    refine DifferentiableAt.fun_sum fun j _ => ?_
    have hXj : DifferentiableAt ℝ (fun y => X y j) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) j).differentiableAt).comp
        x hX
    exact ((differentiableAt_const _).mul hXj).smul (differentiableAt_const _)
  rw [extDeriv_apply hdiff]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : (fun y => interiorVol X y (i.removeNth (stdBasis (k + 1)))) =
      fun y => (-1 : ℝ) ^ (i : ℕ) * X y i := by
    ext y
    simp only [interiorVol, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, wedgeCoords_succAbove_removeNth]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hfun]
  have hXi : DifferentiableAt ℝ (fun y => X y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) i).differentiableAt.comp
      x hX
  rw [fderiv_const_mul hXi, _root_.smul_apply, smul_eq_mul, zsmul_eq_mul]
  push_cast
  have hev : Even ((i : ℕ) + (i : ℕ)) := by rw [← two_mul]; exact even_two_mul (i : ℕ)
  rw [← mul_assoc, ← pow_add, hev.neg_one_pow, one_mul]

lemma contDiffOn_wedgeOneForm {m : ℕ} {U : Set (Fin m → ℝ)}
    {α β : (Fin m → ℝ) → ((Fin m → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)}
    (hα : ContDiffOn ℝ (⊤ : ℕ∞) α U) (hβ : ContDiffOn ℝ (⊤ : ℕ∞) β U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => wedgeOneForm (α x) (β x)) U := by
  unfold wedgeOneForm
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin m → ℝ) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => e (α x)) U := e.contDiff.comp_contDiffOn hα
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (e (α x)).smulRight (β x)) U :=
    h1.smulRight hβ
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin m → ℝ) ℝ
    (n := 1)).contDiff.comp_contDiffOn h2

lemma contDiffOn_curvatureMatrix {n : ℕ} {U : Set (Euc n)} (hU : IsOpen U)
    {A : ℝ → Euc n → Fin (2 * n) → Fin (2 * n) → (Euc n [⋀^Fin 1]→L[ℝ] ℝ)}
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc n => A p.1 p.2 i j) (Set.univ ×ˢ U))
    (t : ℝ) (i j : Fin (2 * n)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => curvatureMatrix A t x i j) U := by
  have hAt : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A t x a b) U := by
    intro a b
    have hpair : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Euc n => (t, x)) U :=
      contDiffOn_const.prodMk contDiffOn_id
    refine (hA a b).comp hpair (fun x hx => ⟨Set.mem_univ t, hx⟩)
  unfold curvatureMatrix
  refine ContDiffOn.add ?_ (ContDiffOn.sum fun k _ => contDiffOn_wedgeOneForm (hAt i k) (hAt k j))
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun y => A t y i j)) U :=
    (hAt i j).fderiv_of_isOpen hU (by simp)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Euc n) ℝ
    (n := 1)).contDiff.comp_contDiffOn hf

lemma contDiffOn_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {s : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | insert a s ha ih =>
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (f a) U := hf a (Finset.mem_insert_self a s)
      have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, f i x) U :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simpa [Finset.prod_insert ha] using h1.mul h2

lemma contDiffOn_pfaffianCoeff {n : ℕ} {U : Set (Euc n)} (hU : IsOpen U)
    {A : ℝ → Euc n → Fin (2 * n) → Fin (2 * n) → (Euc n [⋀^Fin 1]→L[ℝ] ℝ)}
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc n => A p.1 p.2 i j) (Set.univ ×ˢ U))
    (t : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => pfaffianCoeff (curvatureMatrix A t x)) U := by
  unfold pfaffianCoeff
  refine contDiffOn_const.mul (ContDiffOn.sum fun σ _ => ContDiffOn.sum fun τ _ => ?_)
  refine contDiffOn_const.mul (contDiffOn_finset_prod fun k _ => ?_)
  let v : Fin 2 → Euc n := ![Pi.single (τ (pairIdx k 0)) (1 : ℝ),
    Pi.single (τ (pairIdx k 1)) (1 : ℝ)]
  let ev : (Euc n [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc n) ℝ v).comp
      (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := Euc n) (F := ℝ)
        (ι := Fin 2)).toContinuousLinearMap
  exact ev.contDiff.comp_contDiffOn
    (contDiffOn_curvatureMatrix hU hA t (σ (pairIdx k 0)) (σ (pairIdx k 1)))



lemma contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, f i x) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simpa [Finset.prod_insert ha] using h1.mul h2

lemma intervalIntegral_eq_zero_of_forall {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ uIoc a b, f t = 0) : ∫ t in a..b, f t = 0 := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) (ae_of_all _ fun t ht => hf t ht)]
  exact intervalIntegral.integral_zero

/-- Smoothness of fixed-endpoint `0..1` parametric interval integrals into any Banach space. -/
lemma contDiff_intervalIntegral_zero_one_nat {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (H : E × ℝ → F), ContDiff ℝ (k : WithTop ℕ∞) H →
      ContDiff ℝ (k : WithTop ℕ∞) (fun x => ∫ s in (0 : ℝ)..1, H (x, s))
  | 0, F, _, _, _, H, hH => by
      simp only [Nat.cast_zero] at hH ⊢
      rw [contDiff_zero] at hH ⊢
      rw [continuous_iff_continuousAt]
      intro x₀
      have hcont : Continuous (fun p : E × ℝ => H p) := hH
      have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
        (isCompact_closedBall x₀ 1).prod isCompact_Icc
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
      refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun x =>
          (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
        refine ae_of_all _ fun s hs => ?_
        have hs' : s ∈ Icc (0 : ℝ) 1 := by
          simpa [uIoc_of_le (zero_le_one' ℝ)] using Ioc_subset_Icc_self hs
        exact hC (x, s) ⟨hx, hs'⟩
      · exact intervalIntegrable_const
      · exact ae_of_all _ fun s _ =>
          (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt
  | k + 1, F, _, _, _, H, hH => by
      simp only [Nat.cast_add, Nat.cast_one] at hH ⊢
      rw [contDiff_succ_iff_fderiv]
      have hH_diff : Differentiable ℝ H := hH.differentiable (by simp)
      let G : E × ℝ → E →L[ℝ] F := fun p =>
        (fderiv ℝ H p).comp (ContinuousLinearMap.inl ℝ E ℝ)
      have hG : ContDiff ℝ (k : WithTop ℕ∞) G := by
        have hfH : ContDiff ℝ (k : WithTop ℕ∞) (fderiv ℝ H) := by
          have := (contDiff_succ_iff_fderiv.mp hH).2.2
          exact this
        let compInl : ((E × ℝ) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
          (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)
        exact compInl.contDiff.comp hfH
      have hhas : ∀ x : E,
          HasFDerivAt (fun y => ∫ s in (0 : ℝ)..1, H (y, s))
            (∫ s in (0 : ℝ)..1, G (x, s)) x := by
        intro x
        have hK : IsCompact (Metric.closedBall x 1 ×ˢ Icc (0 : ℝ) 1) :=
          (isCompact_closedBall x 1).prod isCompact_Icc
        obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuous.continuousOn
        have hstep := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
          (μ := volume) (F := fun y s => H (y, s)) (F' := fun y s => G (y, s))
          (s := Metric.ball x 1) (bound := fun _ => C) (a := (0 : ℝ)) (b := 1)
          (Metric.ball_mem_nhds x zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
        · exact hstep
        · exact Eventually.of_forall fun y =>
            (hH.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · exact (hH.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        · exact (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · refine ae_of_all _ fun s hs y hy => ?_
          have hs' : s ∈ Icc (0 : ℝ) 1 := by
            simpa [uIoc_of_le (zero_le_one' ℝ)] using Ioc_subset_Icc_self hs
          exact hC (y, s) ⟨Metric.ball_subset_closedBall hy, hs'⟩
        · exact intervalIntegrable_const
        · refine ae_of_all _ fun s _ y _ => ?_
          have hinl : (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ) =
              ContinuousLinearMap.inl ℝ E ℝ := by ext v <;> simp
          have hcomp : HasFDerivAt (fun z : E => (z, s)) (ContinuousLinearMap.inl ℝ E ℝ) y := by
            rw [← hinl]
            exact (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
          exact (hH_diff (y, s)).hasFDerivAt.comp y hcomp
      refine ⟨fun x => (hhas x).differentiableAt, by simp, ?_⟩
      have hfeq : fderiv ℝ (fun y => ∫ s in (0 : ℝ)..1, H (y, s)) =
          fun x => ∫ s in (0 : ℝ)..1, G (x, s) := by
        ext x
        rw [(hhas x).fderiv]
      rw [hfeq]
      exact contDiff_intervalIntegral_zero_one_nat k G hG

lemma contDiff_intervalIntegral_zero_one {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {H : E × ℝ → F} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ s in (0 : ℝ)..1, H (x, s)) := by
  rw [contDiff_infty]
  intro k
  exact contDiff_intervalIntegral_zero_one_nat k H
    (hH.of_le (WithTop.coe_le_coe.mpr le_top))

lemma contDiff_intervalIntegral_const_bounds {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : Fin m) (a b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin m → ℝ => ∫ t in a..b, g (Function.update x j t)) := by
  have hrewrite : (fun x : Fin m → ℝ => ∫ t in a..b, g (Function.update x j t)) =
      fun x => (b - a) * ∫ s in (0 : ℝ)..1, g (Function.update x j (a + (b - a) * s)) := by
    ext x
    have h1 := intervalIntegral.smul_integral_comp_mul_left
      (f := fun u => g (Function.update x j (a + u))) (a := (0 : ℝ)) (b := 1) (b - a)
    have h2 := intervalIntegral.integral_comp_add_left
      (f := fun t => g (Function.update x j t)) (a := (0 : ℝ)) (b := b - a) a
    simp only [smul_eq_mul, mul_zero, mul_one, add_zero, add_sub_cancel] at h1 h2
    rw [h1, h2]
  rw [hrewrite]
  have hH : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin m → ℝ) × ℝ => g (Function.update p.1 j (a + (b - a) * p.2))) := by
    have hupd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (Fin m → ℝ) × ℝ => Function.update p.1 j (a + (b - a) * p.2)) := by
      rw [contDiff_pi]
      intro i
      by_cases hij : i = j
      · subst hij
        simpa using contDiff_const.add (contDiff_const.mul contDiff_snd)
      · simp only [Function.update_of_ne hij]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.comp
          contDiff_fst
    exact hg.comp hupd
  exact contDiff_const.mul (contDiff_intervalIntegral_zero_one hH)

lemma contDiff_intervalIntegral_var_upper {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : Fin m) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin m → ℝ => ∫ t in a..(x j), g (Function.update x j t)) := by
  have hrewrite : (fun x : Fin m → ℝ => ∫ t in a..(x j), g (Function.update x j t)) =
      fun x => (x j - a) * ∫ s in (0 : ℝ)..1, g (Function.update x j (a + (x j - a) * s)) := by
    ext x
    have h1 := intervalIntegral.smul_integral_comp_mul_left
      (f := fun u => g (Function.update x j (a + u))) (a := (0 : ℝ)) (b := 1) (x j - a)
    have h2 := intervalIntegral.integral_comp_add_left
      (f := fun t => g (Function.update x j t)) (a := (0 : ℝ)) (b := x j - a) a
    simp only [smul_eq_mul, mul_zero, mul_one, add_zero, add_sub_cancel] at h1 h2
    rw [h1, h2]
  rw [hrewrite]
  have hxj : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin m → ℝ => x j - a) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).contDiff).sub contDiff_const
  have hH : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin m → ℝ) × ℝ => g (Function.update p.1 j (a + (p.1 j - a) * p.2))) := by
    have hupd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (Fin m → ℝ) × ℝ => Function.update p.1 j (a + (p.1 j - a) * p.2)) := by
      rw [contDiff_pi]
      intro i
      by_cases hij : i = j
      · subst hij
        simpa using contDiff_const.add ((hxj.comp contDiff_fst).mul contDiff_snd)
      · simp only [Function.update_of_ne hij]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.comp
          contDiff_fst
    exact hg.comp hupd
  exact hxj.mul (contDiff_intervalIntegral_zero_one hH)

/-- Open box `∏ i, (a i, b i)` in `ℝ^m`. -/
def OpenBox {m : ℕ} (a b : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {x | ∀ i, a i < x i ∧ x i < b i}

lemma isOpen_openBox {m : ℕ} (a b : Fin m → ℝ) : IsOpen (OpenBox a b) := by
  have : OpenBox a b = ⋂ i : Fin m, {x | a i < x i ∧ x i < b i} := by
    ext x; simp [OpenBox]
  rw [this]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)

/-- Normalized 1D smooth bump supported inside `(u, v)` with `∫ t in u..v, bump1D u v t = 1`. -/
noncomputable def rawBump1D (u v : ℝ) (huv : u < v) : ContDiffBump ((u + v) / 2 : ℝ) :=
  { rIn := (v - u) / 6
    rOut := (v - u) / 3
    rIn_pos := by linarith
    rIn_lt_rOut := by linarith }

lemma rawBump1D_integral_pos (u v : ℝ) (huv : u < v) :
    0 < ∫ t in u..v, (rawBump1D u v huv) t := by
  let φ := rawBump1D u v huv
  have hle : u ≤ v := le_of_lt huv
  have hcont : Continuous φ := φ.continuous
  have hpos : 0 < φ ((u + v) / 2) := φ.pos_of_mem_ball (Metric.mem_ball_self φ.rOut_pos)
  have hnonneg : ∀ t ∈ Ioc u v, 0 ≤ φ t := fun t _ => φ.nonneg
  exact intervalIntegral.integral_pos huv hcont.continuousOn hnonneg
    ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, hpos⟩

noncomputable def bump1D (u v : ℝ) (huv : u < v) (t : ℝ) : ℝ :=
  (∫ s in u..v, (rawBump1D u v huv) s)⁻¹ * (rawBump1D u v huv) t

lemma bump1D_contDiff (u v : ℝ) (huv : u < v) :
    ContDiff ℝ (⊤ : ℕ∞) (bump1D u v huv) :=
  contDiff_const.mul (rawBump1D u v huv).contDiff

lemma bump1D_nonneg (u v : ℝ) (huv : u < v) (t : ℝ) : 0 ≤ bump1D u v huv t :=
  mul_nonneg (inv_nonneg.mpr (le_of_lt (rawBump1D_integral_pos u v huv))) (rawBump1D u v huv).nonneg

lemma bump1D_integral (u v : ℝ) (huv : u < v) :
    ∫ t in u..v, bump1D u v huv t = 1 := by
  unfold bump1D
  rw [intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ (ne_of_gt (rawBump1D_integral_pos u v huv))

lemma bump1D_tsupport_subset (u v : ℝ) (huv : u < v) :
    tsupport (bump1D u v huv) ⊆ Ioo u v := by
  have hc : (∫ s in u..v, (rawBump1D u v huv) s)⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (rawBump1D_integral_pos u v huv))
  have hsupp : Function.support (bump1D u v huv) = Function.support (rawBump1D u v huv) := by
    ext t
    simp [bump1D, Function.mem_support, hc]
  have htsupp : tsupport (bump1D u v huv) = Metric.closedBall ((u + v) / 2) ((v - u) / 3) := by
    have h1 : tsupport (bump1D u v huv) = tsupport (rawBump1D u v huv) := by
      simp [tsupport, hsupp]
    rw [h1]
    exact (rawBump1D u v huv).tsupport_eq
  rw [htsupp]
  intro t ht
  simp only [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
  exact ⟨by linarith, by linarith⟩

lemma bump1D_eq_zero_of_notMem (u v : ℝ) (huv : u < v) {t : ℝ} (ht : t ∉ Ioo u v) :
    bump1D u v huv t = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => ht (bump1D_tsupport_subset u v huv h))

/-- Product bump on an open box `OpenBox a b`. -/
noncomputable def bumpBox {m : ℕ} (a b : Fin m → ℝ) (hab : ∀ i, a i < b i)
    (x : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, bump1D (a i) (b i) (hab i) (x i)

lemma bumpBox_contDiff {m : ℕ} (a b : Fin m → ℝ) (hab : ∀ i, a i < b i) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpBox a b hab) := by
  unfold bumpBox
  refine contDiff_finset_prod fun i _ => ?_
  exact (bump1D_contDiff (a i) (b i) (hab i)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff

lemma bumpBox_tsupport_subset {m : ℕ} (a b : Fin m → ℝ) (hab : ∀ i, a i < b i) :
    tsupport (bumpBox a b hab) ⊆ OpenBox a b := by
  let K : Set (Fin m → ℝ) := {x | ∀ i, x i ∈ tsupport (bump1D (a i) (b i) (hab i))}
  have hK_closed : IsClosed K := by
    have : K = ⋂ i : Fin m, (fun x : Fin m → ℝ => x i) ⁻¹'
        tsupport (bump1D (a i) (b i) (hab i)) := by ext x; simp [K]
    rw [this]
    exact isClosed_iInter fun i => (isClosed_tsupport _).preimage (continuous_apply i)
  have hsupp : Function.support (bumpBox a b hab) ⊆ K := by
    intro x hx i
    by_contra hnot
    have h0 : bump1D (a i) (b i) (hab i) (x i) = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hts : tsupport (bumpBox a b hab) ⊆ K := closure_minimal hsupp hK_closed
  exact hts.trans fun x hx i => bump1D_tsupport_subset (a i) (b i) (hab i) (hx i)

lemma bumpBox_hasCompactSupport {m : ℕ} (a b : Fin m → ℝ) (hab : ∀ i, a i < b i) :
    HasCompactSupport (bumpBox a b hab) := by
  have hsub : tsupport (bumpBox a b hab) ⊆ Set.pi Set.univ (fun i => Icc (a i) (b i)) := by
    intro x hx i _
    exact Ioo_subset_Icc_self (bumpBox_tsupport_subset a b hab hx i)
  exact (isCompact_univ_pi fun i => isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hsub

/-- Iterated 1D interval integral over the first `k` coordinates of `ℝ^m`. -/
noncomputable def iterIntegral {m : ℕ} (a b : Fin m → ℝ) (g : (Fin m → ℝ) → ℝ) :
    (k : ℕ) → (k ≤ m) → (Fin m → ℝ) → ℝ
  | 0, _, x => g x
  | k + 1, hk, x =>
      ∫ t in a ⟨k, hk⟩..b ⟨k, hk⟩,
        iterIntegral a b g k (Nat.le_of_succ_le hk) (Function.update x ⟨k, hk⟩ t)

/-- Box integral of `g` over `[a, b]` defined as the `m`-fold iterated 1D integral. -/
noncomputable def boxInt {m : ℕ} (a b : Fin m → ℝ) (g : (Fin m → ℝ) → ℝ) : ℝ :=
  iterIntegral a b g m le_rfl 0

lemma iterIntegral_contDiff {m : ℕ} (a b : Fin m → ℝ) {g : (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ (k : ℕ) (hk : k ≤ m), ContDiff ℝ (⊤ : ℕ∞) (iterIntegral a b g k hk)
  | 0, _ => hg
  | k + 1, hk =>
      contDiff_intervalIntegral_const_bounds
        (iterIntegral_contDiff a b hg k (Nat.le_of_succ_le hk)) ⟨k, hk⟩ _ _

lemma iterIntegral_indep {m : ℕ} (a b : Fin m → ℝ) (g : (Fin m → ℝ) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m) (x y : Fin m → ℝ),
      (∀ i : Fin m, k ≤ i.1 → x i = y i) →
      iterIntegral a b g k hk x = iterIntegral a b g k hk y
  | 0, _, x, y, h => by
      have : x = y := funext fun i => h i (Nat.zero_le _)
      simp [iterIntegral, this]
  | k + 1, hk, x, y, h => by
      simp only [iterIntegral]
      refine intervalIntegral.integral_congr fun t _ => ?_
      refine iterIntegral_indep a b g k (Nat.le_of_succ_le hk) _ _ fun i hi => ?_
      by_cases hik : i = ⟨k, hk⟩
      · subst hik; simp
      · have hgt : k + 1 ≤ i.1 :=
          Nat.succ_le_of_lt (lt_of_le_of_ne hi (fun he => hik (Fin.ext he.symm)))
        simp [Function.update_of_ne hik, h i hgt]

lemma iterIntegral_eq_boxInt {m : ℕ} (a b : Fin m → ℝ) (g : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    iterIntegral a b g m le_rfl x = boxInt a b g :=
  iterIntegral_indep a b g m le_rfl x 0 (fun i hi => absurd hi (not_le_of_gt i.2))

lemma iterIntegral_eq_zero_of_out {m : ℕ} (a b : Fin m → ℝ) {g : (Fin m → ℝ) → ℝ}
    (hsupp : ∀ x, x ∉ OpenBox a b → g x = 0) :
    ∀ (k : ℕ) (hk : k ≤ m) (x : Fin m → ℝ) (i : Fin m),
      k ≤ i.1 → x i ∉ Ioo (a i) (b i) → iterIntegral a b g k hk x = 0
  | 0, _, x, i, _, hi => hsupp x (fun h => hi (h i))
  | k + 1, hk, x, i, hik, hi => by
      simp only [iterIntegral]
      have hne : i ≠ ⟨k, hk⟩ := fun h => by subst h; exact Nat.not_succ_le_self k hik
      have hzero : ∀ t : ℝ, iterIntegral a b g k (Nat.le_of_succ_le hk)
          (Function.update x ⟨k, hk⟩ t) = 0 := fun t => by
        refine iterIntegral_eq_zero_of_out a b hsupp k (Nat.le_of_succ_le hk) _ i
          (Nat.le_of_succ_le hik) ?_
        simpa [Function.update_of_ne hne] using hi
      simp [hzero]

lemma iterIntegral_add {m : ℕ} (a b : Fin m → ℝ) {g₁ g₂ : (Fin m → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂) :
    ∀ (k : ℕ) (hk : k ≤ m) (x : Fin m → ℝ),
      iterIntegral a b (fun y => g₁ y + g₂ y) k hk x =
        iterIntegral a b g₁ k hk x + iterIntegral a b g₂ k hk x
  | 0, _, _ => rfl
  | k + 1, hk, x => by
      simp only [iterIntegral]
      have h1 := iterIntegral_contDiff a b hg₁ k (Nat.le_of_succ_le hk)
      have h2 := iterIntegral_contDiff a b hg₂ k (Nat.le_of_succ_le hk)
      have hcongr : (fun t => iterIntegral a b (fun y => g₁ y + g₂ y) k (Nat.le_of_succ_le hk)
          (Function.update x ⟨k, hk⟩ t)) =
          fun t => iterIntegral a b g₁ k (Nat.le_of_succ_le hk) (Function.update x ⟨k, hk⟩ t) +
            iterIntegral a b g₂ k (Nat.le_of_succ_le hk) (Function.update x ⟨k, hk⟩ t) :=
        funext fun t => iterIntegral_add a b hg₁ hg₂ k (Nat.le_of_succ_le hk) _
      rw [hcongr, intervalIntegral.integral_add]
      · exact (h1.continuous.comp
          (continuous_const.update ⟨k, hk⟩ continuous_id)).intervalIntegrable (μ := volume) _ _
      · exact (h2.continuous.comp
          (continuous_const.update ⟨k, hk⟩ continuous_id)).intervalIntegrable (μ := volume) _ _

lemma iterIntegral_const_mul {m : ℕ} (a b : Fin m → ℝ) (c : ℝ) (g : (Fin m → ℝ) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m) (x : Fin m → ℝ),
      iterIntegral a b (fun y => c * g y) k hk x = c * iterIntegral a b g k hk x
  | 0, _, _ => rfl
  | k + 1, hk, x => by
      simp only [iterIntegral]
      simp_rw [iterIntegral_const_mul a b c g k (Nat.le_of_succ_le hk)]
      exact intervalIntegral.integral_const_mul c _

lemma boxInt_add {m : ℕ} (a b : Fin m → ℝ) {g₁ g₂ : (Fin m → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂) :
    boxInt a b (fun y => g₁ y + g₂ y) = boxInt a b g₁ + boxInt a b g₂ :=
  iterIntegral_add a b hg₁ hg₂ m le_rfl 0

lemma boxInt_sub {m : ℕ} (a b : Fin m → ℝ) {g₁ g₂ : (Fin m → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂) :
    boxInt a b (fun y => g₁ y - g₂ y) = boxInt a b g₁ - boxInt a b g₂ := by
  have : (fun y => g₁ y - g₂ y) = fun y => g₁ y + (-1) * g₂ y := by ext y; ring
  rw [this, boxInt_add a b hg₁ (contDiff_const.mul hg₂)]
  have hm1 : boxInt a b (fun y => (-1 : ℝ) * g₂ y) = (-1 : ℝ) * boxInt a b g₂ :=
    iterIntegral_const_mul a b (-1) g₂ m le_rfl 0
  rw [hm1]
  ring

lemma boxInt_const_mul {m : ℕ} (a b : Fin m → ℝ) (c : ℝ) (g : (Fin m → ℝ) → ℝ) :
    boxInt a b (fun y => c * g y) = c * boxInt a b g :=
  iterIntegral_const_mul a b c g m le_rfl 0

lemma iterIntegral_bumpBox {m : ℕ} (a b : Fin m → ℝ) (hab : ∀ i, a i < b i) :
    ∀ (k : ℕ) (hk : k ≤ m) (x : Fin m → ℝ),
      iterIntegral a b (bumpBox a b hab) k hk x =
        ∏ i : Fin m, if k ≤ i.1 then bump1D (a i) (b i) (hab i) (x i) else 1
  | 0, _, x => by
      simp [iterIntegral, bumpBox]
  | k + 1, hk, x => by
      simp only [iterIntegral]
      simp_rw [iterIntegral_bumpBox a b hab k (Nat.le_of_succ_le hk)]
      let c := ∏ i : Fin m, if k + 1 ≤ i.1 then bump1D (a i) (b i) (hab i) (x i) else 1
      have hfactor : ∀ t : ℝ,
          (∏ i : Fin m, if k ≤ i.1 then
              bump1D (a i) (b i) (hab i) (Function.update x ⟨k, hk⟩ t i) else 1) =
            bump1D (a ⟨k, hk⟩) (b ⟨k, hk⟩) (hab ⟨k, hk⟩) t * c := by
        intro t
        let kf : Fin m := ⟨k, hk⟩
        have hsplit : (∏ i : Fin m, if k ≤ i.1 then
            bump1D (a i) (b i) (hab i) (Function.update x kf t i) else 1) =
            (if k ≤ kf.1 then
              bump1D (a kf) (b kf) (hab kf) (Function.update x kf t kf)
              else 1) *
            ∏ i ∈ Finset.univ.erase kf,
              if k ≤ i.1 then
                bump1D (a i) (b i) (hab i) (Function.update x kf t i) else 1 :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kf)).symm
        rw [hsplit]
        simp only [kf, le_refl, ↓reduceIte, Function.update_self]
        congr 1
        have hc_split : c = (if k + 1 ≤ kf.1 then
            bump1D (a kf) (b kf) (hab kf) (x kf) else 1) *
            ∏ i ∈ Finset.univ.erase kf,
              if k + 1 ≤ i.1 then bump1D (a i) (b i) (hab i) (x i) else 1 :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kf)).symm
        rw [hc_split]
        simp only [kf, Nat.not_succ_le_self, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ kf := (Finset.mem_erase.mp hi).1
        have hne_val : i.1 ≠ k := fun h => hne (Fin.ext h)
        have hiff : (k ≤ i.1) ↔ (k + 1 ≤ i.1) := by omega
        have hupd : Function.update x ⟨k, hk⟩ t i = x i := Function.update_of_ne hne t x
        simp only [hiff, hupd]
      simp_rw [hfactor]
      rw [intervalIntegral.integral_mul_const, bump1D_integral, one_mul]

lemma boxInt_bumpBox {m : ℕ} (a b : Fin m → ℝ) (hab : ∀ i, a i < b i) :
    boxInt a b (bumpBox a b hab) = 1 := by
  unfold boxInt
  rw [iterIntegral_bumpBox a b hab m le_rfl 0]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [not_le_of_gt i.2]

/-- If `g` is supported inside both `OpenBox a₁ b₁` and `OpenBox a₂ b₂`, then
`boxInt a₁ b₁ g = boxInt a₂ b₂ g`. -/
lemma iterIntegral_eq_of_support_inter {m : ℕ}
    (a₁ b₁ a₂ b₂ : Fin m → ℝ) (hab₁ : ∀ i, a₁ i < b₁ i) (hab₂ : ∀ i, a₂ i < b₂ i)
    {g : (Fin m → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp₁ : ∀ x, x ∉ OpenBox a₁ b₁ → g x = 0)
    (hsupp₂ : ∀ x, x ∉ OpenBox a₂ b₂ → g x = 0) :
    ∀ (k : ℕ) (hk : k ≤ m) (x : Fin m → ℝ),
      iterIntegral a₁ b₁ g k hk x = iterIntegral a₂ b₂ g k hk x
  | 0, _, _ => rfl
  | k + 1, hk, x => by
      simp only [iterIntegral]
      have hih : ∀ t : ℝ,
          iterIntegral a₁ b₁ g k (Nat.le_of_succ_le hk) (Function.update x ⟨k, hk⟩ t) =
          iterIntegral a₂ b₂ g k (Nat.le_of_succ_le hk) (Function.update x ⟨k, hk⟩ t) :=
        fun t => iterIntegral_eq_of_support_inter a₁ b₁ a₂ b₂ hab₁ hab₂ hg hsupp₁ hsupp₂ k
          (Nat.le_of_succ_le hk) _
      simp_rw [hih]
      let h : ℝ → ℝ := fun t =>
        iterIntegral a₂ b₂ g k (Nat.le_of_succ_le hk) (Function.update x ⟨k, hk⟩ t)
      let kf : Fin m := ⟨k, hk⟩
      have hcont : Continuous h :=
        (iterIntegral_contDiff a₂ b₂ hg k (Nat.le_of_succ_le hk)).continuous.comp
          (continuous_const.update kf continuous_id)
      have hz1 : ∀ t, t ∉ Ioo (a₁ kf) (b₁ kf) → h t = 0 := fun t ht => by
        show iterIntegral a₂ b₂ g k (Nat.le_of_succ_le hk) (Function.update x kf t) = 0
        rw [← hih t]
        refine iterIntegral_eq_zero_of_out a₁ b₁ hsupp₁ k (Nat.le_of_succ_le hk) _ kf le_rfl ?_
        rwa [Function.update_self]
      have hz2 : ∀ t, t ∉ Ioo (a₂ kf) (b₂ kf) → h t = 0 := fun t ht => by
        show iterIntegral a₂ b₂ g k (Nat.le_of_succ_le hk) (Function.update x kf t) = 0
        refine iterIntegral_eq_zero_of_out a₂ b₂ hsupp₂ k (Nat.le_of_succ_le hk) _ kf le_rfl ?_
        rwa [Function.update_self]
      let u := min (a₁ kf) (a₂ kf)
      let v := max (b₁ kf) (b₂ kf)
      have heq1 : (∫ t in a₁ kf..b₁ kf, h t) = ∫ t in u..v, h t := by
        have h1 : ∫ t in u..a₁ kf, h t = 0 := by
          refine intervalIntegral_eq_zero_of_forall fun t ht => hz1 t ?_
          rw [uIoc_of_le (min_le_left _ _)] at ht
          intro hmem; linarith [ht.2, hmem.1]
        have h2 : ∫ t in b₁ kf..v, h t = 0 := by
          refine intervalIntegral_eq_zero_of_forall fun t ht => hz1 t ?_
          rw [uIoc_of_le (le_max_left _ _)] at ht
          intro hmem; linarith [ht.1, hmem.2]
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := volume) u (a₁ kf))
          (hcont.intervalIntegrable (μ := volume) (a₁ kf) (b₁ kf))
        have hb := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := volume) u (b₁ kf))
          (hcont.intervalIntegrable (μ := volume) (b₁ kf) v)
        linarith
      have heq2 : (∫ t in a₂ kf..b₂ kf, h t) = ∫ t in u..v, h t := by
        have h1 : ∫ t in u..a₂ kf, h t = 0 := by
          refine intervalIntegral_eq_zero_of_forall fun t ht => hz2 t ?_
          rw [uIoc_of_le (min_le_right _ _)] at ht
          intro hmem; linarith [ht.2, hmem.1]
        have h2 : ∫ t in b₂ kf..v, h t = 0 := by
          refine intervalIntegral_eq_zero_of_forall fun t ht => hz2 t ?_
          rw [uIoc_of_le (le_max_right _ _)] at ht
          intro hmem; linarith [ht.1, hmem.2]
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := volume) u (a₂ kf))
          (hcont.intervalIntegrable (μ := volume) (a₂ kf) (b₂ kf))
        have hb := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := volume) u (b₂ kf))
          (hcont.intervalIntegrable (μ := volume) (b₂ kf) v)
        linarith
      rw [heq1, heq2]

lemma boxInt_eq_of_support_inter {m : ℕ}
    (a₁ b₁ a₂ b₂ : Fin m → ℝ) (hab₁ : ∀ i, a₁ i < b₁ i) (hab₂ : ∀ i, a₂ i < b₂ i)
    {g : (Fin m → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp₁ : ∀ x, x ∉ OpenBox a₁ b₁ → g x = 0)
    (hsupp₂ : ∀ x, x ∉ OpenBox a₂ b₂ → g x = 0) :
    boxInt a₁ b₁ g = boxInt a₂ b₂ g :=
  iterIntegral_eq_of_support_inter a₁ b₁ a₂ b₂ hab₁ hab₂ hg hsupp₁ hsupp₂ m le_rfl 0

/-- Compactly-supported Poincaré lemma on an open box: if `g ∈ C_c^∞(OpenBox a b)` has
`boxInt a b g = 0`, then there exists a smooth vector field `X : (Fin m → ℝ) → (Fin m → ℝ)` with
`tsupport X ⊆ OpenBox a b` and `∑ j, ∂_j X_j = g` everywhere on `ℝ^m`. -/
lemma exists_div_eq_on_box {m : ℕ} (a b : Fin m → ℝ) (hab : ∀ i, a i < b i)
    {g : (Fin m → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : tsupport g ⊆ OpenBox a b) (hzero : boxInt a b g = 0) :
    ∃ X : (Fin m → ℝ) → (Fin m → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) X ∧
      tsupport X ⊆ OpenBox a b ∧
      ∀ x : Fin m → ℝ,
        (∑ j : Fin m, fderiv ℝ (fun y => X y j) x (Pi.single j (1 : ℝ))) = g x := by
  have hg_out : ∀ x, x ∉ OpenBox a b → g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))
  -- Compactness of `tsupport g` inside `OpenBox a b` gives a smaller closed box `[c, d] ⊆ (a, b)`
  -- containing BOTH `tsupport g` and `tsupport (bumpBox a b hab)`.
  have hcomp_g : IsCompact (tsupport g) := by
    have hsub : tsupport g ⊆ Set.pi Set.univ (fun i => Icc (a i) (b i)) :=
      fun x hx i _ => Ioo_subset_Icc_self (hsupp hx i)
    exact (isCompact_univ_pi fun i => isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hsub
  have hex_cd : ∀ i : Fin m, ∃ c d : ℝ, a i < c ∧ c < d ∧ d < b i ∧
      (∀ x ∈ tsupport g, x i ∈ Icc c d) ∧
      (tsupport (bump1D (a i) (b i) (hab i)) ⊆ Icc c d) := by
    intro i
    let K : Set ℝ := (fun x : Fin m → ℝ => x i) '' (tsupport g) ∪
      tsupport (bump1D (a i) (b i) (hab i))
    have hK_comp : IsCompact K := by
      refine (hcomp_g.image (continuous_apply i)).union ?_
      have hsub : tsupport (bump1D (a i) (b i) (hab i)) ⊆ Icc (a i) (b i) :=
        (bump1D_tsupport_subset (a i) (b i) (hab i)).trans Ioo_subset_Icc_self
      exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub
    have hK_sub : K ⊆ Ioo (a i) (b i) := by
      rintro t (⟨x, hx, rfl⟩ | ht)
      · exact hsupp hx i
      · exact bump1D_tsupport_subset (a i) (b i) (hab i) ht
    have hK_ne : K.Nonempty := by
      refine ⟨(a i + b i) / 2, Or.inr (subset_tsupport _ ?_)⟩
      have hpos : 0 < bump1D (a i) (b i) (hab i) ((a i + b i) / 2) := by
        unfold bump1D
        exact mul_pos (inv_pos.mpr (rawBump1D_integral_pos _ _ (hab i)))
          ((rawBump1D _ _ (hab i)).pos_of_mem_ball
            (Metric.mem_ball_self (rawBump1D _ _ (hab i)).rOut_pos))
      exact ne_of_gt hpos
    obtain ⟨tMin, htMin, hleMin⟩ := hK_comp.exists_isMinOn hK_ne continuousOn_id
    obtain ⟨tMax, htMax, hgeMax⟩ := hK_comp.exists_isMaxOn hK_ne continuousOn_id
    have h1 := hK_sub htMin
    have h2 := hK_sub htMax
    refine ⟨(a i + tMin) / 2, (tMax + b i) / 2, by linarith [h1.1], ?_, by linarith [h2.2], ?_, ?_⟩
    · have : tMin ≤ tMax := hleMin htMax
      linarith [h1.1, h2.2]
    · intro x hx
      have hmem : x i ∈ K := Or.inl ⟨x, hx, rfl⟩
      have hmin : tMin ≤ x i := hleMin hmem
      have hmax : x i ≤ tMax := hgeMax hmem
      exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
    · intro t ht
      have hmem : t ∈ K := Or.inr ht
      have hmin : tMin ≤ t := hleMin hmem
      have hmax : t ≤ tMax := hgeMax hmem
      exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  choose c d hac hcd hdb hg_cd hbump_cd using hex_cd
  -- Define vector field `X` coordinate-by-coordinate.
  let pref : Fin m → (Fin m → ℝ) → ℝ := fun j x =>
    ∏ i : Fin m, if i.1 < j.1 then bump1D (a i) (b i) (hab i) (x i) else 1
  let integrand : Fin m → (Fin m → ℝ) → ℝ := fun j x =>
    iterIntegral a b g j.1 (Nat.le_of_lt j.2) x -
      bump1D (a j) (b j) (hab j) (x j) * iterIntegral a b g (j.1 + 1) j.2 x
  let X : (Fin m → ℝ) → (Fin m → ℝ) := fun x j =>
    pref j x * ∫ t in a j..(x j), integrand j (Function.update x j t)
  have hint_cd : ∀ j : Fin m, ContDiff ℝ (⊤ : ℕ∞) (integrand j) := fun j => by
    refine (iterIntegral_contDiff a b hg j.1 (Nat.le_of_lt j.2)).sub ?_
    exact ((bump1D_contDiff (a j) (b j) (hab j)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).contDiff).mul
      (iterIntegral_contDiff a b hg (j.1 + 1) j.2)
  have hX_cd : ContDiff ℝ (⊤ : ℕ∞) X := by
    rw [contDiff_pi]
    intro j
    have hpref : ContDiff ℝ (⊤ : ℕ∞) (pref j) := by
      refine contDiff_finset_prod fun i _ => ?_
      by_cases hij : i.1 < j.1
      · simp only [hij, ↓reduceIte]
        exact (bump1D_contDiff (a i) (b i) (hab i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff
      · simp only [hij, ↓reduceIte]
        exact contDiff_const
    exact hpref.mul (contDiff_intervalIntegral_var_upper (hint_cd j) j (a j))
  have hX_supp : tsupport X ⊆ OpenBox a b := by
    let K : Set (Fin m → ℝ) := Set.pi Set.univ (fun i => Icc (c i) (d i))
    have hK_closed : IsClosed K := isClosed_set_pi fun _ _ => isClosed_Icc
    have hK_sub : K ⊆ OpenBox a b := fun x hx i =>
      ⟨lt_of_lt_of_le (hac i) (hx i (mem_univ i)).1, lt_of_le_of_lt (hx i (mem_univ i)).2 (hdb i)⟩
    have hsupp_K : Function.support X ⊆ K := by
      intro x hx i _
      by_contra hnot
      have hzero_X : X x = 0 := by
        ext j
        simp only [Pi.zero_apply, X]
        rcases lt_trichotomy i.1 j.1 with hij | hij | hij
        · have h0 : bump1D (a i) (b i) (hab i) (x i) = 0 :=
            image_eq_zero_of_notMem_tsupport (fun h => hnot (hbump_cd i h))
          have hp0 : pref j x = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp [hij, h0]
          simp [hp0]
        · have heq : i = j := Fin.ext hij
          subst heq
          have hiter_cd : ∀ t, t ∉ Icc (c i) (d i) →
              iterIntegral a b g i.1 (Nat.le_of_lt i.2) (Function.update x i t) = 0 := by
            intro t ht
            have hrec : ∀ (k : ℕ) (hk : k ≤ m) (z : Fin m → ℝ),
                k ≤ i.1 → z i ∉ Icc (c i) (d i) → iterIntegral a b g k hk z = 0 := by
              intro k
              induction k with
              | zero =>
                  intro _ z _ hzi
                  exact image_eq_zero_of_notMem_tsupport (fun h => hzi (hg_cd i z h))
              | succ k ih =>
                  intro hk z hki hzi
                  simp only [iterIntegral]
                  have hne : i ≠ ⟨k, hk⟩ := fun h => by subst h; exact Nat.not_succ_le_self k hki
                  have hz : ∀ s : ℝ, iterIntegral a b g k (Nat.le_of_succ_le hk)
                      (Function.update z ⟨k, hk⟩ s) = 0 := fun s =>
                    ih (Nat.le_of_succ_le hk) _ (Nat.le_of_succ_le hki)
                      (by simpa [Function.update_of_ne hne] using hzi)
                  simp [hz]
            exact hrec i.1 (Nat.le_of_lt i.2) (Function.update x i t) le_rfl (by simpa using ht)
          have hint_zero_out : ∀ t, t ∉ Icc (c i) (d i) →
              integrand i (Function.update x i t) = 0 := by
            intro t ht
            have h1 := hiter_cd t ht
            have h2 : bump1D (a i) (b i) (hab i) t = 0 :=
              image_eq_zero_of_notMem_tsupport (fun h => ht (hbump_cd i h))
            simp [integrand, h1, h2]
          have hlt_or_gt : x i < c i ∨ d i < x i := by
            simp only [mem_Icc, not_and_or, not_le] at hnot
            exact hnot
          have hint0 : (∫ t in a i..(x i), integrand i (Function.update x i t)) = 0 := by
            rcases hlt_or_gt with hlt | hgt
            · refine intervalIntegral_eq_zero_of_forall fun t ht => ?_
              apply hint_zero_out t
              intro hmem
              rcases le_total (a i) (x i) with hax | hxa
              · rw [uIoc_of_le hax] at ht; linarith [ht.2, hmem.1]
              · rw [uIoc_of_ge hxa] at ht; linarith [ht.2, hmem.1, hac i]
            · -- `x i > d i`: integral on `a i..x i` equals integral on `a i..b i` (= 0).
              have hcont_i : Continuous (fun t => integrand i (Function.update x i t)) :=
                (hint_cd i).continuous.comp (continuous_const.update i continuous_id)
              have htail : ∫ t in b i..(x i), integrand i (Function.update x i t) = 0 := by
                refine intervalIntegral_eq_zero_of_forall fun t ht => ?_
                apply hint_zero_out t
                intro hmem
                rcases le_total (b i) (x i) with hbx | hxb
                · rw [uIoc_of_le hbx] at ht; linarith [ht.1, hmem.2, hdb i]
                · rw [uIoc_of_ge hxb] at ht; linarith [ht.1, hmem.2]
              have hsplit := intervalIntegral.integral_add_adjacent_intervals
                (hcont_i.intervalIntegrable (μ := volume) (a i) (b i))
                (hcont_i.intervalIntegrable (μ := volume) (b i) (x i))
              have hfull : ∫ t in a i..(b i), integrand i (Function.update x i t) = 0 := by
                have hsub_eq : (fun t => integrand i (Function.update x i t)) =
                    fun t => iterIntegral a b g i.1 (Nat.le_of_lt i.2) (Function.update x i t) -
                      bump1D (a i) (b i) (hab i) t *
                        iterIntegral a b g (i.1 + 1) i.2 x := by
                  ext t
                  simp only [integrand, Function.update_self]
                  congr 2
                  exact iterIntegral_indep a b g (i.1 + 1) i.2 _ x fun r hr => by
                    have hne : r ≠ i := fun h => by subst h; exact Nat.not_succ_le_self r.1 hr
                    exact Function.update_of_ne hne t x
                rw [hsub_eq, intervalIntegral.integral_sub]
                · rw [intervalIntegral.integral_mul_const, bump1D_integral, one_mul]
                  have : (∫ t in a i..(b i),
                      iterIntegral a b g i.1 (Nat.le_of_lt i.2) (Function.update x i t)) =
                      iterIntegral a b g (i.1 + 1) i.2 x := rfl
                  rw [this, sub_self]
                · exact ((iterIntegral_contDiff a b hg i.1 (Nat.le_of_lt i.2)).continuous.comp
                    (continuous_const.update i continuous_id)).intervalIntegrable (μ := volume) _ _
                · exact (((bump1D_contDiff (a i) (b i) (hab i)).continuous).mul
                    continuous_const).intervalIntegrable (μ := volume) _ _
              linarith
          simp [hint0]
        · -- `j.1 < i.1`: `iterIntegral j` and `iterIntegral (j+1)` vanish as `x i ∉ [c i, d i]`.
          have hrec : ∀ (k : ℕ) (hk : k ≤ m) (z : Fin m → ℝ),
              k ≤ i.1 → z i ∉ Icc (c i) (d i) → iterIntegral a b g k hk z = 0 := by
            intro k
            induction k with
            | zero =>
                intro _ z _ hzi
                exact image_eq_zero_of_notMem_tsupport (fun h => hzi (hg_cd i z h))
            | succ k ih =>
                intro hk z hki hzi
                simp only [iterIntegral]
                have hne : i ≠ ⟨k, hk⟩ := fun h => by subst h; exact Nat.not_succ_le_self k hki
                have hz : ∀ s : ℝ, iterIntegral a b g k (Nat.le_of_succ_le hk)
                    (Function.update z ⟨k, hk⟩ s) = 0 := fun s =>
                  ih (Nat.le_of_succ_le hk) _ (Nat.le_of_succ_le hki)
                    (by simpa [Function.update_of_ne hne] using hzi)
                simp [hz]
          have hne_ij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
          have hint0 : ∀ t : ℝ, integrand j (Function.update x j t) = 0 := fun t => by
            have h1 := hrec j.1 (Nat.le_of_lt j.2) (Function.update x j t) (le_of_lt hij)
              (by simpa [Function.update_of_ne hne_ij] using hnot)
            have h2 := hrec (j.1 + 1) j.2 (Function.update x j t) (Nat.succ_le_of_lt hij)
              (by simpa [Function.update_of_ne hne_ij] using hnot)
            simp [integrand, h1, h2]
          simp [hint0]
      exact hx hzero_X
    exact (closure_minimal hsupp_K hK_closed).trans hK_sub
  refine ⟨X, hX_cd, hX_supp, fun x => ?_⟩
  -- Compute each coordinate derivative `∂_j X_j` via 1D FTC along `t ↦ x + t • e_j`.
  have hpart : ∀ j : Fin m,
      fderiv ℝ (fun y => X y j) x (Pi.single j (1 : ℝ)) =
        pref j x * iterIntegral a b g j.1 (Nat.le_of_lt j.2) x -
        (∏ i : Fin m, if i.1 < j.1 + 1 then bump1D (a i) (b i) (hab i) (x i) else 1) *
          iterIntegral a b g (j.1 + 1) j.2 x := by
    intro j
    have hdiff : DifferentiableAt ℝ (fun y => X y j) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).differentiableAt.comp x
        (hX_cd.differentiable (by simp) x))
    have hline : HasDerivAt (fun t : ℝ => x + t • (Pi.single j (1 : ℝ) : Fin m → ℝ))
        (Pi.single j (1 : ℝ) : Fin m → ℝ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • (Pi.single j (1 : ℝ) : Fin m → ℝ))
          ((1 : ℝ) • (Pi.single j (1 : ℝ) : Fin m → ℝ)) 0 :=
        (hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Fin m → ℝ)
      rw [one_smul] at h1
      exact h1.const_add x
    have hcomp_deriv : HasDerivAt (fun t : ℝ => X (x + t • Pi.single j (1 : ℝ)) j)
        (fderiv ℝ (fun y => X y j) x (Pi.single j (1 : ℝ))) 0 := by
      have hdiff0 : HasFDerivAt (fun y => X y j) (fderiv ℝ (fun y => X y j) x)
          (x + (0 : ℝ) • Pi.single j (1 : ℝ)) := by simpa using hdiff.hasFDerivAt
      exact hdiff0.comp_hasDerivAt (0 : ℝ) hline
    have hfun_eq : (fun t : ℝ => X (x + t • Pi.single j (1 : ℝ)) j) =
        fun t : ℝ => pref j x * ∫ s in a j..(x j + t), integrand j (Function.update x j s) := by
      ext t
      have hupd : x + t • Pi.single j (1 : ℝ) = Function.update x j (x j + t) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hupd]
      simp only [X, Function.update_self]
      have hpref_eq : pref j (Function.update x j (x j + t)) = pref j x := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hij : i.1 < j.1
        · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
          simp [hij, Function.update_of_ne hne]
        · simp [hij]
      have hint_eq : ∀ s : ℝ,
          Function.update (Function.update x j (x j + t)) j s = Function.update x j s :=
        fun s => Function.update_idem (x j + t) s x
      simp_rw [hpref_eq, hint_eq]
    have hcont_i : Continuous (fun s => integrand j (Function.update x j s)) :=
      (hint_cd j).continuous.comp (continuous_const.update j continuous_id)
    have hftc : HasDerivAt (fun u : ℝ => ∫ s in a j..u, integrand j (Function.update x j s))
        (integrand j (Function.update x j (x j))) (x j) :=
      intervalIntegral.integral_hasDerivAt_right (hcont_i.intervalIntegrable _ _)
        (hcont_i.stronglyMeasurableAtFilter _ _) hcont_i.continuousAt
    have hshift : HasDerivAt (fun t : ℝ => x j + t) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add (x j)
    have hcomp_ftc : HasDerivAt
        (fun t : ℝ => pref j x * ∫ s in a j..(x j + t), integrand j (Function.update x j s))
        (pref j x * integrand j x) 0 := by
      have hftc0 : HasDerivAt (fun u : ℝ => ∫ s in a j..u, integrand j (Function.update x j s))
          (integrand j x) (x j + (0 : ℝ)) := by simpa using hftc
      have h1 : HasDerivAt (fun t : ℝ => ∫ s in a j..(x j + t), integrand j (Function.update x j s))
          (integrand j x * 1) 0 := hftc0.comp (0 : ℝ) hshift
      simp only [mul_one] at h1
      exact h1.const_mul (pref j x)
    rw [hfun_eq] at hcomp_deriv
    have heq := hcomp_deriv.unique hcomp_ftc
    rw [heq]
    have hprod_succ :
        (∏ i : Fin m, if i.1 < j.1 + 1 then bump1D (a i) (b i) (hab i) (x i) else 1) =
        pref j x * bump1D (a j) (b j) (hab j) (x j) := by
      have h1 := (Finset.mul_prod_erase Finset.univ
        (fun i : Fin m => if i.1 < j.1 + 1 then bump1D (a i) (b i) (hab i) (x i) else 1)
        (Finset.mem_univ j)).symm
      have h2 := (Finset.mul_prod_erase Finset.univ
        (fun i : Fin m => if i.1 < j.1 then bump1D (a i) (b i) (hab i) (x i) else 1)
        (Finset.mem_univ j)).symm
      rw [h1]
      change _ = (∏ i : Fin m, if i.1 < j.1 then bump1D (a i) (b i) (hab i) (x i) else 1) * _
      rw [h2]
      simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl, one_mul, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i.1 ≠ j.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hiff : (i.1 < j.1 + 1) ↔ (i.1 < j.1) := by omega
      simp [hiff]
    simp only [integrand]
    rw [hprod_succ]
    ring
  simp_rw [hpart]
  -- Telescope the sum over `j : Fin m`!
  let term : (k : ℕ) → (k ≤ m) → ℝ := fun k hk =>
    (∏ i : Fin m, if i.1 < k then bump1D (a i) (b i) (hab i) (x i) else 1) *
      iterIntegral a b g k hk x
  have htel : ∀ (n : ℕ) (hn : n ≤ m),
      (∑ j : Fin n,
        (term j.1 (Nat.le_trans (Nat.le_of_lt j.2) hn) -
          term (j.1 + 1) (Nat.le_trans j.2 hn))) =
        term 0 (Nat.zero_le m) - term n hn := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
        intro hn
        rw [Fin.sum_univ_castSucc]
        have hih := ih (Nat.le_of_succ_le hn)
        have hEq : (∑ i : Fin n,
            (term i.castSucc.1 (Nat.le_trans (Nat.le_of_lt i.castSucc.2) hn) -
              term (i.castSucc.1 + 1) (Nat.le_trans i.castSucc.2 hn))) =
            ∑ i : Fin n,
              (term i.1 (Nat.le_trans (Nat.le_of_lt i.2) (Nat.le_of_succ_le hn)) -
                term (i.1 + 1) (Nat.le_trans i.2 (Nat.le_of_succ_le hn))) := rfl
        rw [hEq, hih]
        simp only [Fin.val_last]
        ring
  have hsum := htel m le_rfl
  have hterm0 : term 0 (Nat.zero_le m) = g x := by
    simp [term, iterIntegral]
  have htermm : term m le_rfl = 0 := by
    simp [term, iterIntegral_eq_boxInt, hzero]
  rw [hterm0, htermm, sub_zero] at hsum
  simpa [term, pref] using hsum



/-- Compact set `K_j ⊆ U` in `ℝ^m` with `‖x‖ ≤ j + 1` and `‖x - y‖ ≥ 1 / (j + 1)` for `y ∉ U`. -/
def baseCompact {m : ℕ} (U : Set (Fin m → ℝ)) (j : ℕ) : Set (Fin m → ℝ) :=
  {x | ‖x‖ ≤ (j : ℝ) + 1 ∧ ∀ y, y ∉ U → (1 : ℝ) / ((j : ℝ) + 1) ≤ ‖x - y‖}

lemma baseCompact_subset_U {m : ℕ} (U : Set (Fin m → ℝ)) (j : ℕ) :
    baseCompact U j ⊆ U := by
  intro x hx
  by_contra hnot
  have h := hx.2 x hnot
  have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  simp only [sub_self, norm_zero] at h
  linarith

lemma baseCompact_isClosed {m : ℕ} (U : Set (Fin m → ℝ)) (j : ℕ) :
    IsClosed (baseCompact U j) := by
  have h1 : IsClosed {x : Fin m → ℝ | ‖x‖ ≤ (j : ℝ) + 1} :=
    isClosed_le continuous_norm continuous_const
  have h2 : IsClosed {x : Fin m → ℝ | ∀ y, y ∉ U → (1 : ℝ) / ((j : ℝ) + 1) ≤ ‖x - y‖} := by
    have : {x : Fin m → ℝ | ∀ y, y ∉ U → (1 : ℝ) / ((j : ℝ) + 1) ≤ ‖x - y‖} =
        ⋂ (y : Fin m → ℝ) (_ : y ∉ U), {x | (1 : ℝ) / ((j : ℝ) + 1) ≤ ‖x - y‖} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  exact h1.inter h2

lemma baseCompact_isCompact {m : ℕ} (U : Set (Fin m → ℝ)) (j : ℕ) :
    IsCompact (baseCompact U j) :=
  (isCompact_closedBall (0 : Fin m → ℝ) ((j : ℝ) + 1)).of_isClosed_subset
    (baseCompact_isClosed U j)
    (fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1)

lemma baseCompact_subset_interior {m : ℕ} (U : Set (Fin m → ℝ)) (j : ℕ) :
    baseCompact U j ⊆ interior (baseCompact U (j + 1)) := by
  let V : Set (Fin m → ℝ) :=
    {x | ‖x‖ < (j : ℝ) + 2 ∧ ∃ δ > (0 : ℝ), ∀ y, y ∉ U → (1 : ℝ) / ((j : ℝ) + 2) + δ ≤ ‖x - y‖}
  have hV_sub : V ⊆ baseCompact U (j + 1) := by
    intro x ⟨h1, δ, hδ, h2⟩
    refine ⟨by push_cast; linarith, fun y hy => ?_⟩
    have := h2 y hy
    have hcast : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith
  have hK_sub : baseCompact U j ⊆ V := by
    intro x hx
    refine ⟨by linarith [hx.1], (1 : ℝ) / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2), ?_, fun y hy => ?_⟩
    · have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have h2 : (j : ℝ) + 1 < (j : ℝ) + 2 := by linarith
      exact sub_pos.mpr (one_div_lt_one_div_of_lt h1 h2)
    · have := hx.2 y hy
      linarith
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨h1, δ, hδ, h2⟩
    let ε := min (((j : ℝ) + 2 - ‖x‖) / 2) (δ / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x hε) fun z hz => ?_
    have hzx : ‖z - x‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzx1 : ‖z - x‖ < ((j : ℝ) + 2 - ‖x‖) / 2 := lt_of_lt_of_le hzx (min_le_left _ _)
    have hzx2 : ‖z - x‖ < δ / 2 := lt_of_lt_of_le hzx (min_le_right _ _)
    refine ⟨?_, δ / 2, by linarith, fun y hy => ?_⟩
    · calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ < (j : ℝ) + 2 := by linarith
    · have hxy := h2 y hy
      have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
        calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by abel_nf
          _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
      rw [norm_sub_rev x z] at htri
      linarith
  exact hK_sub.trans (interior_maximal hV_sub hV_open)

lemma iUnion_interior_baseCompact {m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U) :
    (⋃ j : ℕ, interior (baseCompact U j)) = U := by
  ext x
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hx⟩
    exact baseCompact_subset_U U j (interior_subset hx)
  · intro hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨j, hj1⟩ := exists_nat_gt (max ‖x‖ (1 / r))
    have hmem : x ∈ baseCompact U j := by
      refine ⟨le_trans (le_max_left _ _) (by linarith), fun y hy => ?_⟩
      have hdist : r ≤ ‖x - y‖ := by
        by_contra hlt
        push Not at hlt
        exact hy (hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt))
      have h1r : 1 / ((j : ℝ) + 1) ≤ r := by
        have hgt : 1 / r < (j : ℝ) + 1 := lt_of_le_of_lt (le_max_right _ _) (by linarith)
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hr] at hgt
        linarith
      exact le_trans h1r hdist
    exact mem_iUnion.mpr ⟨j + 1, baseCompact_subset_interior U j hmem⟩

/-- Filled compact set `Khat U j`: `K_j` together with all bounded connected components of
`(K_j)ᶜ` that lie entirely inside `U`. -/
def filledCompact {m : ℕ} (U : Set (Fin m → ℝ)) (j : ℕ) : Set (Fin m → ℝ) :=
  baseCompact U j ∪
    {z | z ∉ baseCompact U j ∧
      connectedComponentIn (baseCompact U j)ᶜ z ⊆ Metric.closedBall 0 ((j : ℝ) + 1) ∧
      connectedComponentIn (baseCompact U j)ᶜ z ⊆ U}

lemma baseCompact_subset_filledCompact {m : ℕ} (U : Set (Fin m → ℝ)) (j : ℕ) :
    baseCompact U j ⊆ filledCompact U j := subset_union_left

lemma filledCompact_subset_U {m : ℕ} (U : Set (Fin m → ℝ)) (j : ℕ) :
    filledCompact U j ⊆ U := by
  rintro x (hx | ⟨hnot, _, hsub⟩)
  · exact baseCompact_subset_U U j hx
  · exact hsub (mem_connectedComponentIn hnot)

lemma filledCompact_subset_closedBall {m : ℕ} (U : Set (Fin m → ℝ)) (j : ℕ) :
    filledCompact U j ⊆ Metric.closedBall 0 ((j : ℝ) + 1) := by
  rintro x (hx | ⟨hnot, hsub, _⟩)
  · simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
  · exact hsub (mem_connectedComponentIn hnot)

lemma filledCompact_isClosed {m : ℕ} (U : Set (Fin m → ℝ)) (j : ℕ) :
    IsClosed (filledCompact U j) := by
  rw [← isOpen_compl_iff]
  have hopen_c : IsOpen (baseCompact U j)ᶜ := (baseCompact_isClosed U j).isOpen_compl
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxnot : x ∉ baseCompact U j := fun h => hx (Or.inl h)
  have hcomp_open : IsOpen (connectedComponentIn (baseCompact U j)ᶜ x) :=
    hopen_c.connectedComponentIn
  refine Filter.mem_of_superset (hcomp_open.mem_nhds (mem_connectedComponentIn hxnot)) ?_
  intro y hy hyin
  rcases hyin with hyK | ⟨_, hball, hU⟩
  · exact connectedComponentIn_subset (baseCompact U j)ᶜ x hy hyK
  · have heq : connectedComponentIn (baseCompact U j)ᶜ y =
        connectedComponentIn (baseCompact U j)ᶜ x := (connectedComponentIn_eq hy).symm
    rw [heq] at hball hU
    exact hx (Or.inr ⟨hxnot, hball, hU⟩)

lemma filledCompact_isCompact {m : ℕ} (U : Set (Fin m → ℝ)) (j : ℕ) :
    IsCompact (filledCompact U j) :=
  (isCompact_closedBall (0 : Fin m → ℝ) ((j : ℝ) + 1)).of_isClosed_subset
    (filledCompact_isClosed U j) (filledCompact_subset_closedBall U j)

/-- Key topological lemma: no connected component of `U \ filledCompact U j` is contained in any
compact subset `L ⊆ U`. -/
lemma filledCompact_no_trapped_component {m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U) (j : ℕ)
    {x : Fin m → ℝ} (hx : x ∈ U \ filledCompact U j) {L : Set (Fin m → ℝ)}
    (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ y ∈ U \ L, y ∈ connectedComponentIn (U \ filledCompact U j) x := by
  by_contra hno
  push Not at hno
  let D := connectedComponentIn (U \ filledCompact U j) x
  have hDL : D ⊆ L := by
    intro y hy
    by_contra hyL
    have hyU : y ∈ U := (connectedComponentIn_subset _ _ hy).1
    exact hno y ⟨hyU, hyL⟩ hy
  have hKopen : IsOpen (baseCompact U j)ᶜ := (baseCompact_isClosed U j).isOpen_compl
  have hUopen : IsOpen (U \ filledCompact U j) := hU.sdiff (filledCompact_isClosed U j)
  have hxnotK : x ∉ baseCompact U j := fun h => hx.2 (Or.inl h)
  let C := connectedComponentIn (baseCompact U j)ᶜ x
  have hC_disj : Disjoint C (filledCompact U j) := by
    rw [Set.disjoint_left]
    intro y hyC hyF
    rcases hyF with hyK | ⟨_, hball, hCU⟩
    · exact connectedComponentIn_subset _ _ hyC hyK
    · have heq : connectedComponentIn (baseCompact U j)ᶜ y = C := (connectedComponentIn_eq hyC).symm
      rw [heq] at hball hCU
      exact hx.2 (Or.inr ⟨hxnotK, hball, hCU⟩)
  have hDC : D ⊆ C :=
    connectedComponentIn_mono x (fun y hy => fun h => hy.2 (Or.inl h))
  have hD_open : IsOpen D := hUopen.connectedComponentIn
  have hD_closed_in_C : closure D ∩ C ⊆ D := by
    intro y ⟨hycl, hyC⟩
    have hyL : y ∈ L := (hL.isClosed.closure_subset_iff.mpr hDL) hycl
    have hyU : y ∈ U := hLU hyL
    have hyF : y ∉ filledCompact U j := Set.disjoint_left.mp hC_disj hyC
    have hyUF : y ∈ U \ filledCompact U j := ⟨hyU, hyF⟩
    have hD_closed_UF : closure D ∩ (U \ filledCompact U j) ⊆ D := by
      intro z ⟨hzcl, hzUF⟩
      have hsub : (Subtype.val : ↥(U \ filledCompact U j) → Fin m → ℝ) ⁻¹' D =
          connectedComponent ⟨x, hx⟩ := by
        ext ⟨w, hw⟩
        simp [D, connectedComponentIn_eq_image hx]
      have himg : (Subtype.val : ↥(U \ filledCompact U j) → Fin m → ℝ) ''
          ((Subtype.val : ↥(U \ filledCompact U j) → Fin m → ℝ) ⁻¹' D) = D := by
        rw [Subtype.image_preimage_coe]
        exact inter_eq_right.mpr (connectedComponentIn_subset _ _)
      have hcl_sub : (⟨z, hzUF⟩ : ↥(U \ filledCompact U j)) ∈
          closure ((Subtype.val : ↥(U \ filledCompact U j) → Fin m → ℝ) ⁻¹' D) := by
        rw [closure_subtype, himg]
        exact hzcl
      rw [hsub, isClosed_connectedComponent.closure_eq] at hcl_sub
      have hmem : (⟨z, hzUF⟩ : ↥(U \ filledCompact U j)) ∈
          (Subtype.val : ↥(U \ filledCompact U j) → Fin m → ℝ) ⁻¹' D := by
        rwa [hsub]
      exact hmem
    exact hD_closed_UF ⟨hycl, hyUF⟩
  have hC_eq_D : C = D := by
    have hC_conn : IsPreconnected C := isPreconnected_connectedComponentIn
    have hC_sub : C ⊆ D ∪ (closure D)ᶜ := by
      intro y hyC
      by_cases hycl : y ∈ closure D
      · exact Or.inl (hD_closed_in_C ⟨hycl, hyC⟩)
      · exact Or.inr hycl
    have hC_disj' : Disjoint (C ∩ D) (C ∩ (closure D)ᶜ) := by
      rw [Set.disjoint_left]
      intro y ⟨_, hyD⟩ ⟨_, hynot⟩
      exact hynot (subset_closure hyD)
    have hneD : (C ∩ D).Nonempty :=
      ⟨x, mem_connectedComponentIn hxnotK, mem_connectedComponentIn hx⟩
    have hC_empty : ¬ (C ∩ (closure D)ᶜ).Nonempty := by
      intro hne2
      have hsep := hC_conn D (closure D)ᶜ hD_open isClosed_closure.isOpen_compl hC_sub hneD hne2
      obtain ⟨z, hzC, hzD, hznot⟩ := hsep
      exact hznot (subset_closure hzD)
    refine Subset.antisymm (fun y hyC => ?_) hDC
    by_contra hyD
    have hycl : y ∉ closure D := fun h => hyD (hD_closed_in_C ⟨h, hyC⟩)
    exact hC_empty ⟨y, hyC, hycl⟩
  have hCU : C ⊆ U := hC_eq_D ▸ (hDL.trans hLU)
  have hCball : C ⊆ Metric.closedBall 0 ((j : ℝ) + 1) := by
    intro y hyC
    by_contra hnot
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    let ray : Set (Fin m → ℝ) := (fun t : ℝ => t • y) '' Ici 1
    have hray_conn : IsPreconnected ray :=
      isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
    have hray_sub : ray ⊆ (baseCompact U j)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hK
      have hnorm : ‖t • y‖ = t * ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (le_trans zero_le_one ht)]
      have hgt : (j : ℝ) + 1 < t * ‖y‖ := by
        nlinarith [mem_Ici.mp ht]
      linarith [hK.1]
    have hy_ray : y ∈ ray := ⟨1, show (1 : ℝ) ≤ 1 from le_rfl, one_smul ℝ y⟩
    have hray_C : ray ⊆ C := by
      have : ray ⊆ connectedComponentIn (baseCompact U j)ᶜ y :=
        hray_conn.subset_connectedComponentIn hy_ray hray_sub
      rwa [← connectedComponentIn_eq hyC] at this
    have hray_L : ray ⊆ L := hray_C.trans (hC_eq_D ▸ hDL)
    obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall (0 : Fin m → ℝ)
    have hpos_y : 0 < ‖y‖ := lt_of_le_of_lt (by positivity) hnot
    let t := max 1 ((|R| + 1) / ‖y‖)
    have ht1 : (1 : ℝ) ≤ t := le_max_left _ _
    have hmem_L : t • y ∈ L := hray_L ⟨t, ht1, rfl⟩
    have hleR : ‖t • y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem_L
    have hnorm_t : ‖t • y‖ = t * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_trans zero_le_one ht1)]
    have hge : |R| + 1 ≤ t * ‖y‖ := by
      have : (|R| + 1) / ‖y‖ ≤ t := le_max_right _ _
      exact (div_le_iff₀ hpos_y).mp this
    have : R ≤ |R| := le_abs_self R
    linarith
  exact hx.2 (Or.inr ⟨hxnotK, hCball, hCU⟩)

/-- For `m ≥ 1`, no connected component of an open set `U ⊆ ℝ^m` lies in a compact `L ⊆ U`. -/
lemma isOpen_no_trapped_component {m : ℕ} (hm : 0 < m) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {x : Fin m → ℝ} (hx : x ∈ U) {L : Set (Fin m → ℝ)} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ y ∈ U \ L, y ∈ connectedComponentIn U x := by
  by_contra hno
  push Not at hno
  let D := connectedComponentIn U x
  have hDL : D ⊆ L := by
    intro y hy
    by_contra hyL
    exact hno y ⟨connectedComponentIn_subset U x hy, hyL⟩ hy
  have hD_open : IsOpen D := hU.connectedComponentIn
  have hD_closed : IsClosed D := by
    rw [← closure_subset_iff_isClosed]
    intro y hycl
    have hyL : y ∈ L := (hL.isClosed.closure_subset_iff.mpr hDL) hycl
    have hyU : y ∈ U := hLU hyL
    have hsub : (Subtype.val : U → Fin m → ℝ) ⁻¹' D = connectedComponent ⟨x, hx⟩ := by
      ext ⟨w, hw⟩; simp [D, connectedComponentIn_eq_image hx]
    have himg : (Subtype.val : U → Fin m → ℝ) '' ((Subtype.val : U → Fin m → ℝ) ⁻¹' D) = D := by
      rw [Subtype.image_preimage_coe]
      exact inter_eq_right.mpr (connectedComponentIn_subset U x)
    have hcl_sub : (⟨y, hyU⟩ : U) ∈ closure ((Subtype.val : U → Fin m → ℝ) ⁻¹' D) := by
      rw [closure_subtype, himg]; exact hycl
    rw [hsub, isClosed_connectedComponent.closure_eq] at hcl_sub
    have hmem : (⟨y, hyU⟩ : U) ∈ (Subtype.val : U → Fin m → ℝ) ⁻¹' D := by
      rwa [hsub]
    exact hmem
  have hclopen : IsClopen D := ⟨hD_closed, hD_open⟩
  have hDuniv : D = Set.univ := hclopen.eq_univ ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall (0 : Fin m → ℝ)
  let z : Fin m → ℝ := fun _ => |R| + 1
  have hzL : z ∈ L := hDL (hDuniv ▸ Set.mem_univ z)
  have hleR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hzL
  have hge : |R| + 1 ≤ ‖z‖ := by
    have h1 := norm_le_pi_norm z ⟨0, hm⟩
    have h2 : ‖z ⟨0, hm⟩‖ = |R| + 1 := by
      simp only [z, Real.norm_eq_abs]
      exact abs_of_nonneg (by positivity)
    linarith
  linarith [le_abs_self R]

/-- Existence of a filled compact exhaustion `L_0 = ∅ ⊆ int(L_1) ⊆ L_1 ⊆ int(L_2) ⊆ ...` of open
`U ⊆ ℝ^m` (`m ≥ 1`) with no trapped components. -/
lemma exists_good_exhaustion {m : ℕ} (hm : 0 < m) {U : Set (Fin m → ℝ)} (hU : IsOpen U) :
    ∃ L : ℕ → Set (Fin m → ℝ),
      L 0 = ∅ ∧
      (∀ s, IsCompact (L s)) ∧
      (∀ s, L s ⊆ U) ∧
      (∀ s, L s ⊆ interior (L (s + 1))) ∧
      (⋃ s, interior (L s)) = U ∧
      (∀ s, ∀ x ∈ U \ L s, ∃ y ∈ U \ L (s + 1), y ∈ connectedComponentIn (U \ L s) x) := by
  have hex_step : ∀ (K : Set (Fin m → ℝ)), IsCompact K → K ⊆ U →
      ∃ j : ℕ, K ⊆ interior (filledCompact U j) := by
    intro K hK hKU
    have hcov : K ⊆ ⋃ j : ℕ, interior (baseCompact U j) := by
      rw [iUnion_interior_baseCompact hU]; exact hKU
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun j => interior (baseCompact U j))
      (fun _ => isOpen_interior) hcov
    let J := t.sup id
    refine ⟨J + 1, ht.trans ?_⟩
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    have hjJ : j ≤ J := Finset.le_sup (f := id) hj
    have hmono : ∀ a b, a ≤ b → baseCompact U a ⊆ baseCompact U b := by
      intro a b hab z hz
      refine ⟨le_trans hz.1 (by exact_mod_cast Nat.add_le_add_right hab 1), fun y hy => ?_⟩
      have h1 : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      exact le_trans h1 (hz.2 y hy)
    have hsub1 : baseCompact U j ⊆ baseCompact U J := hmono j J hjJ
    have hsub2 : baseCompact U J ⊆ interior (baseCompact U (J + 1)) :=
      baseCompact_subset_interior U J
    have hsub3 : interior (baseCompact U (J + 1)) ⊆ interior (filledCompact U (J + 1)) :=
      interior_mono (baseCompact_subset_filledCompact U (J + 1))
    exact hsub3 (hsub2 (hsub1 (interior_subset hxj)))
  -- Define sequence of indices `idx : ℕ → ℕ` by recursion so `L 0 = ∅` and
  -- `L (s + 1) = filledCompact U (idx s)`.
  have hnext : ∀ (s : ℕ) (j : ℕ), ∃ j' : ℕ,
      filledCompact U j ⊆ interior (filledCompact U j') ∧
      baseCompact U s ⊆ interior (filledCompact U j') := by
    intro s j
    obtain ⟨j', hj'⟩ := hex_step (filledCompact U j ∪ baseCompact U s)
      ((filledCompact_isCompact U j).union (baseCompact_isCompact U s))
      (union_subset (filledCompact_subset_U U j) (baseCompact_subset_U U s))
    exact ⟨j', subset_union_left.trans hj', subset_union_right.trans hj'⟩
  let idx : ℕ → ℕ := Nat.rec 0 (fun s j => Classical.choose (hnext s j))
  have hidx_step : ∀ s,
      filledCompact U (idx s) ⊆ interior (filledCompact U (idx (s + 1))) ∧
      baseCompact U s ⊆ interior (filledCompact U (idx (s + 1))) :=
    fun s => Classical.choose_spec (hnext s (idx s))
  let L : ℕ → Set (Fin m → ℝ) := fun s =>
    match s with
    | 0 => ∅
    | s + 1 => filledCompact U (idx s)
  refine ⟨L, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    cases s with
    | zero => exact isCompact_empty
    | succ s => exact filledCompact_isCompact U (idx s)
  · intro s
    cases s with
    | zero => exact empty_subset U
    | succ s => exact filledCompact_subset_U U (idx s)
  · intro s
    cases s with
    | zero => exact empty_subset _
    | succ s => exact (hidx_step s).1
  · apply Subset.antisymm
    · refine iUnion_subset fun s => interior_subset.trans ?_
      cases s with
      | zero => exact empty_subset U
      | succ s => exact filledCompact_subset_U U (idx s)
    · rw [← iUnion_interior_baseCompact hU]
      refine iUnion_subset fun j => ?_
      exact (interior_subset.trans (hidx_step j).2).trans
        (subset_iUnion (fun s => interior (L s)) (j + 2))
  · intro s x hx
    cases s with
    | zero =>
        simp only [L, sdiff_empty] at hx ⊢
        exact isOpen_no_trapped_component hm hU hx (filledCompact_isCompact U (idx 0))
          (filledCompact_subset_U U (idx 0))
    | succ s =>
        exact filledCompact_no_trapped_component hU (idx s) hx
          (filledCompact_isCompact U (idx (s + 1))) (filledCompact_subset_U U (idx (s + 1)))


/-- An open box strictly contained in `W` with `a i < b i`. -/
structure BoxIn {m : ℕ} (W : Set (Fin m → ℝ)) where
  a : Fin m → ℝ
  b : Fin m → ℝ
  hab : ∀ i, a i < b i
  sub : OpenBox a b ⊆ W

lemma exists_boxIn_mem {m : ℕ} {W : Set (Fin m → ℝ)} (hW : IsOpen W) {x : Fin m → ℝ}
    (hx : x ∈ W) : ∃ B : BoxIn W, x ∈ OpenBox B.a B.b := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW x hx
  refine ⟨⟨fun i => x i - r / 2, fun i => x i + r / 2, fun i => by linarith, ?_⟩, ?_⟩
  · intro y hy
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  · intro i; exact ⟨by linarith, by linarith⟩

/-- A chain of overlapping open boxes inside `W` connecting `B₀` to `B_last`. -/
inductive BoxChain {m : ℕ} (W : Set (Fin m → ℝ)) : BoxIn W → BoxIn W → Prop
  | refl (B : BoxIn W) : BoxChain W B B
  | step {B₁ B₂ B₃ : BoxIn W} (hinter : (OpenBox B₁.a B₁.b ∩ OpenBox B₂.a B₂.b).Nonempty)
      (hrest : BoxChain W B₂ B₃) : BoxChain W B₁ B₃

lemma BoxChain.trans {m : ℕ} {W : Set (Fin m → ℝ)} {B₁ B₂ B₃ : BoxIn W}
    (h1 : BoxChain W B₁ B₂) (h2 : BoxChain W B₂ B₃) : BoxChain W B₁ B₃ := by
  induction h1 with
  | refl _ => exact h2
  | step hinter _ ih => exact BoxChain.step hinter (ih h2)

lemma BoxChain.symm {m : ℕ} {W : Set (Fin m → ℝ)} {B₁ B₂ : BoxIn W}
    (h : BoxChain W B₁ B₂) : BoxChain W B₂ B₁ := by
  induction h with
  | refl B => exact BoxChain.refl B
  | step hinter _ ih =>
      exact ih.trans (BoxChain.step (by simpa [inter_comm] using hinter) (BoxChain.refl _))

/-- Any two open boxes inside an open set `W` whose points lie in the same connected component
of `W` are connected by a finite chain of overlapping open boxes inside `W`. -/
lemma exists_boxChain_of_mem_connectedComponent {m : ℕ} {W : Set (Fin m → ℝ)} (hW : IsOpen W)
    (B₀ B₁ : BoxIn W) {x y : Fin m → ℝ}
    (hx : x ∈ OpenBox B₀.a B₀.b) (hy : y ∈ OpenBox B₁.a B₁.b)
    (hconn : y ∈ connectedComponentIn W x) :
    BoxChain W B₀ B₁ := by
  let S : Set (Fin m → ℝ) :=
    {z ∈ W | ∃ B : BoxIn W, z ∈ OpenBox B.a B.b ∧ BoxChain W B₀ B}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨_, B, hzB, hch⟩
    have hBopen : IsOpen (OpenBox B.a B.b) := by
      have : OpenBox B.a B.b = ⋂ i : Fin m, {w | B.a i < w i ∧ w i < B.b i} := by
        ext w; simp [OpenBox]
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (continuous_apply i)).inter
          (isOpen_lt (continuous_apply i) continuous_const)
    exact Filter.mem_of_superset (hBopen.mem_nhds hzB) fun w hw => ⟨B.sub hw, B, hw, hch⟩
  let T : Set (Fin m → ℝ) := W \ S
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzW, hznotS⟩
    obtain ⟨B, hzB⟩ := exists_boxIn_mem hW hzW
    have hBopen : IsOpen (OpenBox B.a B.b) := by
      have : OpenBox B.a B.b = ⋂ i : Fin m, {w | B.a i < w i ∧ w i < B.b i} := by
        ext w; simp [OpenBox]
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (continuous_apply i)).inter
          (isOpen_lt (continuous_apply i) continuous_const)
    refine Filter.mem_of_superset (hBopen.mem_nhds hzB) fun w hw => ⟨B.sub hw, ?_⟩
    rintro ⟨_, B', hwB', hch'⟩
    exact hznotS ⟨hzW, B, hzB, hch'.trans (BoxChain.step ⟨w, hwB', hw⟩ (BoxChain.refl B))⟩
  have hC_conn : IsPreconnected (connectedComponentIn W x) := isPreconnected_connectedComponentIn
  have hC_sub : connectedComponentIn W x ⊆ S ∪ T := fun z hz => by
    have hzW := connectedComponentIn_subset W x hz
    by_cases hzS : z ∈ S
    · exact Or.inl hzS
    · exact Or.inr ⟨hzW, hzS⟩
  have hxS : x ∈ S := ⟨B₀.sub hx, B₀, hx, BoxChain.refl B₀⟩
  have hneS : (connectedComponentIn W x ∩ S).Nonempty :=
    ⟨x, mem_connectedComponentIn (B₀.sub hx), hxS⟩
  have hyS : y ∈ S := by
    by_contra hynotS
    have hyT : y ∈ T := ⟨B₁.sub hy, hynotS⟩
    obtain ⟨z, _, hzS, hzT⟩ := hC_conn S T hS_open hT_open hC_sub hneS ⟨y, hconn, hyT⟩
    exact hzT.2 hzS
  obtain ⟨_, B, hyB, hch⟩ := hyS
  exact hch.trans (BoxChain.step ⟨y, hyB, hy⟩ (BoxChain.refl B₁))


-- Part 4: Shell-by-shell mass pushing & final theorem assembly

noncomputable def divVec {m : ℕ} (X : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, fderiv ℝ (fun y => X y j) x (Pi.single j (1 : ℝ))

lemma divVec_zero {m : ℕ} (x : Fin m → ℝ) :
    divVec (fun _ : Fin m → ℝ => (0 : Fin m → ℝ)) x = 0 := by
  simp [divVec]

lemma divVec_add {m : ℕ} {X₁ X₂ : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ}
    (h1 : DifferentiableAt ℝ X₁ x) (h2 : DifferentiableAt ℝ X₂ x) :
    divVec (fun y => X₁ y + X₂ y) x = divVec X₁ x + divVec X₂ x := by
  unfold divVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd1 : DifferentiableAt ℝ (fun y => X₁ y j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).differentiableAt.comp x h1
  have hd2 : DifferentiableAt ℝ (fun y => X₂ y j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).differentiableAt.comp x h2
  have hsum : (fun y => (X₁ y + X₂ y) j) = fun y => X₁ y j + X₂ y j := rfl
  rw [hsum, fderiv_fun_add hd1 hd2, _root_.add_apply]

lemma divVec_const_smul {m : ℕ} (c : ℝ) {X : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ}
    (hX : DifferentiableAt ℝ X x) :
    divVec (fun y => c • X y) x = c * divVec X x := by
  unfold divVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : DifferentiableAt ℝ (fun y => X y j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).differentiableAt.comp x hX
  have hsm : (fun y => (c • X y) j) = fun y => c * X y j := rfl
  rw [hsm, fderiv_const_mul hd, _root_.smul_apply, smul_eq_mul]

lemma differentiableAt_sum_fun {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → E → F) {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
      have heq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
        funext y; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).fun_add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma divVec_sum {m : ℕ} {ι : Type*} (s : Finset ι) (X : ι → (Fin m → ℝ) → (Fin m → ℝ))
    {x : Fin m → ℝ} (hX : ∀ i ∈ s, DifferentiableAt ℝ (X i) x) :
    divVec (fun y => ∑ i ∈ s, X i y) x = ∑ i ∈ s, divVec (X i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divVec_zero]
  | insert a s ha ih =>
      have h1 : DifferentiableAt ℝ (X a) x := hX a (Finset.mem_insert_self a s)
      have h2 : DifferentiableAt ℝ (fun y => ∑ i ∈ s, X i y) x :=
        differentiableAt_sum_fun s X fun i hi => hX i (Finset.mem_insert_of_mem hi)
      have heq : (fun y => ∑ i ∈ insert a s, X i y) = fun y => X a y + ∑ i ∈ s, X i y := by
        funext y; exact Finset.sum_insert ha
      rw [heq, divVec_add h1 h2, ih (fun i hi => hX i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha]

lemma tsupport_const_mul_subset {α : Type*} [TopologicalSpace α] (c : ℝ) (f : α → ℝ) :
    tsupport (fun x => c * f x) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
  by_contra h0
  exact hx (by simp [image_eq_zero_of_notMem_tsupport h0])

lemma tsupport_const_smul_subset {α β : Type*} [TopologicalSpace α]
    [AddCommGroup β] [Module ℝ β] (c : ℝ) (f : α → β) :
    tsupport (fun x => c • f x) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
  by_contra h0
  exact hx (by simp [image_eq_zero_of_notMem_tsupport h0])

lemma hasCompactSupport_const_mul {α : Type*} [TopologicalSpace α] (c : ℝ) {f : α → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x => c * f x) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_const_mul_subset c f)

lemma hasCompactSupport_const_smul {α β : Type*} [TopologicalSpace α]
    [AddCommGroup β] [Module ℝ β] (c : ℝ) {f : α → β} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => c • f x) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_const_smul_subset c f)

lemma hasCompactSupport_sum_fun {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have heq : (fun x : α => ∑ i ∈ (∅ : Finset ι), f i x) = (0 : α → β) := by
        ext x; simp
      rw [heq]
      exact HasCompactSupport.zero
  | insert a s ha ih =>
      have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma tsupport_sum_fun_subset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α → β) {W : Set α} (hf : ∀ i ∈ s, tsupport (f i) ⊆ W) :
    tsupport (fun x => ∑ i ∈ s, f i x) ⊆ W := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (tsupport_add _ _).trans (union_subset (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma divVec_congr_nhds {m : ℕ} {X₁ X₂ : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ}
    (h : X₁ =ᶠ[𝓝 x] X₂) : divVec X₁ x = divVec X₂ x := by
  unfold divVec
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (fun y => X₁ y j) =ᶠ[𝓝 x] (fun y => X₂ y j) := h.mono fun y hy => congrFun hy j
  rw [hj.fderiv_eq]

lemma hasCompactSupport_of_tsupport_subset_box {m : ℕ} {α : Type*} [Zero α]
    {a b : Fin m → ℝ} {f : (Fin m → ℝ) → α} (h : tsupport f ⊆ OpenBox a b) :
    HasCompactSupport f := by
  have hsub : tsupport f ⊆ Set.pi Set.univ (fun i => Icc (a i) (b i)) :=
    fun x hx i _ => Ioo_subset_Icc_self (h hx i)
  exact (isCompact_univ_pi fun i => isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hsub

/-- Push a unit-integral box bump along a finite chain of overlapping open boxes inside `W`. -/
lemma push_along_boxChain {m : ℕ} {W : Set (Fin m → ℝ)} {B₀ B₁ : BoxIn W}
    (hch : BoxChain W B₀ B₁) :
    ∃ X : (Fin m → ℝ) → (Fin m → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) X ∧
      HasCompactSupport X ∧
      tsupport X ⊆ W ∧
      ∀ x, divVec X x = bumpBox B₀.a B₀.b B₀.hab x - bumpBox B₁.a B₁.b B₁.hab x := by
  induction hch with
  | refl B =>
      refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, by simp, fun x => ?_⟩
      simp [divVec_zero]
  | @step B₁ B₂ B₃ hinter _ ih =>
      obtain ⟨X₃, hX₃_cd, hX₃_cs, hX₃_sub, hX₃_div⟩ := ih
      obtain ⟨p, hp1, hp2⟩ := hinter
      let a' : Fin m → ℝ := fun i => max (B₁.a i) (B₂.a i)
      let b' : Fin m → ℝ := fun i => min (B₁.b i) (B₂.b i)
      have hab' : ∀ i, a' i < b' i := fun i =>
        lt_of_lt_of_le (max_lt (hp1 i).1 (hp2 i).1)
          (le_min (le_of_lt (hp1 i).2) (le_of_lt (hp2 i).2))
      have hsub1 : OpenBox a' b' ⊆ OpenBox B₁.a B₁.b := fun x hx i =>
        ⟨lt_of_le_of_lt (le_max_left _ _) (hx i).1, lt_of_lt_of_le (hx i).2 (min_le_left _ _)⟩
      have hsub2 : OpenBox a' b' ⊆ OpenBox B₂.a B₂.b := fun x hx i =>
        ⟨lt_of_le_of_lt (le_max_right _ _) (hx i).1, lt_of_lt_of_le (hx i).2 (min_le_right _ _)⟩
      let ρ := bumpBox a' b' hab'
      have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := bumpBox_contDiff a' b' hab'
      have hρ_ts : tsupport ρ ⊆ OpenBox a' b' := bumpBox_tsupport_subset a' b' hab'
      have hρ_out : ∀ x, x ∉ OpenBox a' b' → ρ x = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun h => hx (hρ_ts h))
      have hρ_int1 : boxInt B₁.a B₁.b ρ = 1 := by
        rw [boxInt_eq_of_support_inter B₁.a B₁.b a' b' B₁.hab hab' hρ_cd
          (fun x hx => hρ_out x (fun h => hx (hsub1 h))) hρ_out]
        exact boxInt_bumpBox a' b' hab'
      have hρ_int2 : boxInt B₂.a B₂.b ρ = 1 := by
        rw [boxInt_eq_of_support_inter B₂.a B₂.b a' b' B₂.hab hab' hρ_cd
          (fun x hx => hρ_out x (fun h => hx (hsub2 h))) hρ_out]
        exact boxInt_bumpBox a' b' hab'
      -- Solve `divVec Y₁ = bumpBox B₁ - ρ` on `B₁`.
      let g₁ : (Fin m → ℝ) → ℝ := fun x => bumpBox B₁.a B₁.b B₁.hab x - ρ x
      have hg₁_cd : ContDiff ℝ (⊤ : ℕ∞) g₁ := (bumpBox_contDiff B₁.a B₁.b B₁.hab).sub hρ_cd
      have hg₁_ts : tsupport g₁ ⊆ OpenBox B₁.a B₁.b :=
        (tsupport_sub _ _).trans (union_subset (bumpBox_tsupport_subset _ _ _) (hρ_ts.trans hsub1))
      have hg₁_int : boxInt B₁.a B₁.b g₁ = 0 := by
        rw [boxInt_sub B₁.a B₁.b (bumpBox_contDiff _ _ _) hρ_cd, boxInt_bumpBox, hρ_int1, sub_self]
      obtain ⟨Y₁, hY₁_cd, hY₁_ts, hY₁_div⟩ :=
        exists_div_eq_on_box B₁.a B₁.b B₁.hab hg₁_cd hg₁_ts hg₁_int
      -- Solve `divVec Y₂ = ρ - bumpBox B₂` on `B₂`.
      let g₂ : (Fin m → ℝ) → ℝ := fun x => ρ x - bumpBox B₂.a B₂.b B₂.hab x
      have hg₂_cd : ContDiff ℝ (⊤ : ℕ∞) g₂ := hρ_cd.sub (bumpBox_contDiff B₂.a B₂.b B₂.hab)
      have hg₂_ts : tsupport g₂ ⊆ OpenBox B₂.a B₂.b :=
        (tsupport_sub _ _).trans (union_subset (hρ_ts.trans hsub2) (bumpBox_tsupport_subset _ _ _))
      have hg₂_int : boxInt B₂.a B₂.b g₂ = 0 := by
        rw [boxInt_sub B₂.a B₂.b hρ_cd (bumpBox_contDiff _ _ _), hρ_int2, boxInt_bumpBox, sub_self]
      obtain ⟨Y₂, hY₂_cd, hY₂_ts, hY₂_div⟩ :=
        exists_div_eq_on_box B₂.a B₂.b B₂.hab hg₂_cd hg₂_ts hg₂_int
      -- Sum `Y₁ + Y₂ + X₃`.
      let X : (Fin m → ℝ) → (Fin m → ℝ) := fun x => Y₁ x + Y₂ x + X₃ x
      refine ⟨X, (hY₁_cd.add hY₂_cd).add hX₃_cd, ?_, ?_, fun x => ?_⟩
      · exact ((hasCompactSupport_of_tsupport_subset_box hY₁_ts).add
          (hasCompactSupport_of_tsupport_subset_box hY₂_ts)).add hX₃_cs
      · refine (tsupport_add _ _).trans (union_subset ?_ hX₃_sub)
        exact (tsupport_add _ _).trans (union_subset (hY₁_ts.trans B₁.sub) (hY₂_ts.trans B₂.sub))
      · have hd1 : DifferentiableAt ℝ Y₁ x := hY₁_cd.differentiable (by simp) x
        have hd2 : DifferentiableAt ℝ Y₂ x := hY₂_cd.differentiable (by simp) x
        have hd3 : DifferentiableAt ℝ X₃ x := hX₃_cd.differentiable (by simp) x
        have hd12 : DifferentiableAt ℝ (fun y => Y₁ y + Y₂ y) x := hd1.fun_add hd2
        have h1 : divVec Y₁ x = g₁ x := hY₁_div x
        have h2 : divVec Y₂ x = g₂ x := hY₂_div x
        change divVec (fun y => (Y₁ y + Y₂ y) + X₃ y) x = _
        rw [divVec_add hd12 hd3, divVec_add hd1 hd2, h1, h2, hX₃_div x]
        simp only [g₁, g₂]
        ring

/-- Finite family of smooth box-supported nonnegative bumps whose sum is strictly positive on
a compact subset `K` of an open set `W`. -/
lemma exists_bump_pos_on_compact {m : ℕ} {W K : Set (Fin m → ℝ)} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ (q : ℕ) (B : Fin q → BoxIn W) (φ : Fin q → (Fin m → ℝ) → ℝ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i)) ∧
      (∀ i x, 0 ≤ φ i x) ∧
      (∀ i, HasCompactSupport (φ i)) ∧
      (∀ i, tsupport (φ i) ⊆ OpenBox (B i).a (B i).b) ∧
      (∀ x ∈ K, 0 < ∑ i : Fin q, φ i x) := by
  have hex : ∀ x : K, ∃ (B : BoxIn W) (ψ : (Fin m → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ y, 0 ≤ ψ y) ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ OpenBox B.a B.b ∧ 0 < ψ x.1 := by
    intro ⟨x, hx⟩
    obtain ⟨B, hxB⟩ := exists_boxIn_mem hW (hKW hx)
    have hBopen : IsOpen (OpenBox B.a B.b) := isOpen_openBox B.a B.b
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hBopen x hxB
    let b : ContDiffBump x :=
      { rIn := r / 4
        rOut := r / 2
        rIn_pos := by linarith
        rIn_lt_rOut := by linarith }
    have hts : tsupport (b : (Fin m → ℝ) → ℝ) ⊆ OpenBox B.a B.b := by
      rw [b.tsupport_eq]
      exact (Metric.closedBall_subset_ball (by show r / 2 < r; linarith)).trans hball
    exact ⟨B, b, b.contDiff, fun _ => b.nonneg, b.hasCompactSupport, hts,
      b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)⟩
  choose Bx ψx hψ_cd hψ_nn hψ_cs hψ_ts hψ_pos using hex
  let Uopen : K → Set (Fin m → ℝ) := fun x => {y | 0 < ψx x y}
  have hUopen : ∀ x : K, IsOpen (Uopen x) := fun x =>
    isOpen_lt continuous_const (hψ_cd x).continuous
  have hcov : K ⊆ ⋃ x : K, Uopen x := fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, hψ_pos ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover Uopen hUopen hcov
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  refine ⟨t.card, fun i => Bx (e i).1, fun i => ψx (e i).1,
    fun i => hψ_cd (e i).1, fun i => hψ_nn (e i).1, fun i => hψ_cs (e i).1,
    fun i => hψ_ts (e i).1, fun y hy => ?_⟩
  have hymem := ht hy
  simp only [mem_iUnion, exists_prop] at hymem
  obtain ⟨x₀, hx₀t, hyU⟩ := hymem
  let i₀ : Fin t.card := e.symm ⟨x₀, hx₀t⟩
  have hpos_i₀ : 0 < ψx (e i₀).1 y := by
    have : e i₀ = ⟨x₀, hx₀t⟩ := e.apply_symm_apply ⟨x₀, hx₀t⟩
    rw [this]; exact hyU
  exact lt_of_lt_of_le hpos_i₀
    (Finset.single_le_sum (fun i _ => hψ_nn (e i).1 y) (Finset.mem_univ i₀))

/-- Decompose a compactly supported smooth function `g ∈ C_c^∞(W)` into a finite sum of smooth
functions supported in open boxes inside `W`. -/
lemma split_compact_support_into_boxes {m : ℕ} {W : Set (Fin m → ℝ)} (hW : IsOpen W)
    {g : (Fin m → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hcs : HasCompactSupport g)
    (hsub : tsupport g ⊆ W) :
    ∃ (q : ℕ) (B : Fin q → BoxIn W) (gp : Fin q → (Fin m → ℝ) → ℝ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (gp i)) ∧
      (∀ i, HasCompactSupport (gp i)) ∧
      (∀ i, tsupport (gp i) ⊆ OpenBox (B i).a (B i).b) ∧
      (∀ x, (∑ i : Fin q, gp i x) = g x) := by
  obtain ⟨q, B, φ, hφ_cd, hφ_nn, hφ_cs, hφ_ts, hφ_pos⟩ :=
    exists_bump_pos_on_compact hW hcs hsub
  let S : (Fin m → ℝ) → ℝ := fun x => ∑ i : Fin q, φ i x
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S := ContDiff.sum fun i _ => hφ_cd i
  let V : Set (Fin m → ℝ) := {x | 0 < S x}
  have hV_open : IsOpen V := isOpen_lt continuous_const hS_cd.continuous
  have hKV : tsupport g ⊆ V := hφ_pos
  let gp : Fin q → (Fin m → ℝ) → ℝ := fun i x => if x ∈ V then (φ i x / S x) * g x else 0
  refine ⟨q, B, gp, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxV : x ∈ V
    · have heq : gp i =ᶠ[𝓝 x] fun y => (φ i y / S y) * g y :=
        Filter.mem_of_superset (hV_open.mem_nhds hxV) fun y hy => if_pos hy
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (φ i y / S y) * g y) x :=
        (((hφ_cd i).contDiffAt.div hS_cd.contDiffAt (ne_of_gt hxV)).mul hg.contDiffAt)
      exact hcd.congr_of_eventuallyEq heq
    · have hxnotK : x ∉ tsupport g := fun h => hxV (hKV h)
      have heq : gp i =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        refine Filter.mem_of_superset ((isClosed_tsupport g).isOpen_compl.mem_nhds hxnotK) ?_
        intro y hy
        have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport hy
        by_cases hyV : y ∈ V <;> simp [gp, hyV, hgy]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  · intro i
    have hsupp : Function.support (gp i) ⊆ tsupport (φ i) := by
      intro x hx
      by_contra hnot
      have h0 : φ i x = 0 := image_eq_zero_of_notMem_tsupport hnot
      by_cases hxV : x ∈ V <;> simp [gp, hxV, h0] at hx
    exact (hφ_cs i).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hsupp (isClosed_tsupport _))
  · intro i
    have hsupp : Function.support (gp i) ⊆ tsupport (φ i) := by
      intro x hx
      by_contra hnot
      have h0 : φ i x = 0 := image_eq_zero_of_notMem_tsupport hnot
      by_cases hxV : x ∈ V <;> simp [gp, hxV, h0] at hx
    exact (closure_minimal hsupp (isClosed_tsupport _)).trans (hφ_ts i)
  · intro x
    by_cases hxV : x ∈ V
    · simp only [gp, hxV, ↓reduceIte, ← Finset.sum_mul, ← Finset.sum_div]
      have hne : S x ≠ 0 := ne_of_gt hxV
      change (S x / S x) * g x = g x
      rw [div_self hne, one_mul]
    · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxV (hKV h))
      simp [gp, hxV, hgx]

/-- Push a single box-supported function in `W` into `W_next ⊆ W` along a box chain. -/
lemma push_single_box {m : ℕ} {W W_next : Set (Fin m → ℝ)} (hW : IsOpen W) (hWn : IsOpen W_next)
    (hsub_W : W_next ⊆ W) (B : BoxIn W)
    (hreach : ∀ x ∈ W, ∃ y ∈ W_next, y ∈ connectedComponentIn W x)
    {g : (Fin m → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : tsupport g ⊆ OpenBox B.a B.b) :
    ∃ (X : (Fin m → ℝ) → (Fin m → ℝ)) (r : (Fin m → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) X ∧ HasCompactSupport X ∧ tsupport X ⊆ W ∧
      ContDiff ℝ (⊤ : ℕ∞) r ∧ HasCompactSupport r ∧ tsupport r ⊆ W_next ∧
      ∀ x, divVec X x = g x - r x := by
  let x₀ : Fin m → ℝ := fun i => (B.a i + B.b i) / 2
  have hx₀B : x₀ ∈ OpenBox B.a B.b := fun i => by
    have h := B.hab i
    exact ⟨by show B.a i < (B.a i + B.b i) / 2; linarith,
      by show (B.a i + B.b i) / 2 < B.b i; linarith⟩
  obtain ⟨y, hyWn, hconn⟩ := hreach x₀ (B.sub hx₀B)
  obtain ⟨B', hyB'⟩ := exists_boxIn_mem hWn hyWn
  let B'W : BoxIn W := ⟨B'.a, B'.b, B'.hab, B'.sub.trans hsub_W⟩
  have hch : BoxChain W B B'W :=
    exists_boxChain_of_mem_connectedComponent hW B B'W hx₀B hyB' hconn
  obtain ⟨X₂, hX₂_cd, hX₂_cs, hX₂_sub, hX₂_div⟩ := push_along_boxChain hch
  let c : ℝ := boxInt B.a B.b g
  let g₀ : (Fin m → ℝ) → ℝ := fun x => g x - c * bumpBox B.a B.b B.hab x
  have hg₀_cd : ContDiff ℝ (⊤ : ℕ∞) g₀ := hg.sub (contDiff_const.mul (bumpBox_contDiff _ _ _))
  have hg₀_ts : tsupport g₀ ⊆ OpenBox B.a B.b := by
    refine (tsupport_sub _ _).trans (union_subset hsupp ?_)
    exact (tsupport_const_mul_subset c _).trans (bumpBox_tsupport_subset _ _ _)
  have hg₀_int : boxInt B.a B.b g₀ = 0 := by
    rw [boxInt_sub B.a B.b hg (contDiff_const.mul (bumpBox_contDiff _ _ _)),
      boxInt_const_mul, boxInt_bumpBox, mul_one, sub_self]
  obtain ⟨X₁, hX₁_cd, hX₁_ts, hX₁_div⟩ :=
    exists_div_eq_on_box B.a B.b B.hab hg₀_cd hg₀_ts hg₀_int
  let X : (Fin m → ℝ) → (Fin m → ℝ) := fun x => X₁ x + c • X₂ x
  let r : (Fin m → ℝ) → ℝ := fun x => c * bumpBox B'.a B'.b B'.hab x
  have hX_cd : ContDiff ℝ (⊤ : ℕ∞) X := by
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x => c • X₂ x) :=
      (c • ContinuousLinearMap.id ℝ (Fin m → ℝ)).contDiff.comp hX₂_cd
    exact hX₁_cd.add hsm
  refine ⟨X, r, hX_cd, ?_, ?_,
    contDiff_const.mul (bumpBox_contDiff _ _ _), ?_, ?_, fun x => ?_⟩
  · exact (hasCompactSupport_of_tsupport_subset_box hX₁_ts).add
      (hasCompactSupport_const_smul c hX₂_cs)
  · refine (tsupport_add _ _).trans (union_subset (hX₁_ts.trans B.sub) ?_)
    exact (tsupport_const_smul_subset c _).trans hX₂_sub
  · exact hasCompactSupport_const_mul c (bumpBox_hasCompactSupport B'.a B'.b B'.hab)
  · exact (tsupport_const_mul_subset c _).trans ((bumpBox_tsupport_subset _ _ _).trans B'.sub)
  · have hd1 : DifferentiableAt ℝ X₁ x := hX₁_cd.differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ X₂ x := hX₂_cd.differentiable (by simp) x
    have hd2' : DifferentiableAt ℝ (fun y => c • X₂ y) x := hd2.const_smul c
    have h1 : divVec X₁ x = g₀ x := hX₁_div x
    change divVec (fun y => X₁ y + c • X₂ y) x = _
    rw [divVec_add hd1 hd2', divVec_const_smul c hd2, h1, hX₂_div x]
    simp only [g₀, r, B'W]
    ring

/-- Push any compactly supported smooth function in `W` into `W_next ⊆ W`. -/
lemma push_shell {m : ℕ} {W W_next : Set (Fin m → ℝ)} (hW : IsOpen W) (hWn : IsOpen W_next)
    (hsub_W : W_next ⊆ W) (hreach : ∀ x ∈ W, ∃ y ∈ W_next, y ∈ connectedComponentIn W x)
    {g : (Fin m → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hcs : HasCompactSupport g)
    (hsub : tsupport g ⊆ W) :
    ∃ (X : (Fin m → ℝ) → (Fin m → ℝ)) (r : (Fin m → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) X ∧ HasCompactSupport X ∧ tsupport X ⊆ W ∧
      ContDiff ℝ (⊤ : ℕ∞) r ∧ HasCompactSupport r ∧ tsupport r ⊆ W_next ∧
      ∀ x, divVec X x = g x - r x := by
  obtain ⟨q, B, gp, hgp_cd, _, hgp_ts, hgp_sum⟩ :=
    split_compact_support_into_boxes hW hg hcs hsub
  have hex : ∀ i : Fin q, ∃ (X : (Fin m → ℝ) → (Fin m → ℝ)) (r : (Fin m → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) X ∧ HasCompactSupport X ∧ tsupport X ⊆ W ∧
      ContDiff ℝ (⊤ : ℕ∞) r ∧ HasCompactSupport r ∧ tsupport r ⊆ W_next ∧
      ∀ x, divVec X x = gp i x - r x :=
    fun i => push_single_box hW hWn hsub_W (B i) hreach (hgp_cd i) (hgp_ts i)
  choose Xp rp hX_cd hX_cs hX_sub hr_cd hr_cs hr_sub hdiv using hex
  let X : (Fin m → ℝ) → (Fin m → ℝ) := fun x => ∑ i : Fin q, Xp i x
  let r : (Fin m → ℝ) → ℝ := fun x => ∑ i : Fin q, rp i x
  refine ⟨X, r, ContDiff.sum fun i _ => hX_cd i,
    hasCompactSupport_sum_fun Finset.univ Xp (fun i _ => hX_cs i),
    tsupport_sum_fun_subset Finset.univ Xp (fun i _ => hX_sub i),
    ContDiff.sum fun i _ => hr_cd i,
    hasCompactSupport_sum_fun Finset.univ rp (fun i _ => hr_cs i),
    tsupport_sum_fun_subset Finset.univ rp (fun i _ => hr_sub i), fun x => ?_⟩
  rw [divVec_sum Finset.univ Xp (fun i _ => (hX_cd i).differentiable (by simp) x)]
  simp_rw [hdiv]
  rw [Finset.sum_sub_distrib, hgp_sum x]

/-- Global shell decomposition of any smooth function `f` on an open set `U ⊆ ℝ^m` relative to a
good compact exhaustion `L`. -/
lemma shell_decompose_smooth {m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {L : ℕ → Set (Fin m → ℝ)} (hL0 : L 0 = ∅) (hLcomp : ∀ s, IsCompact (L s))
    (hLU : ∀ s, L s ⊆ U) (hLstep : ∀ s, L s ⊆ interior (L (s + 1)))
    (hLcov : (⋃ s, interior (L s)) = U)
    {f : (Fin m → ℝ) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∃ fs : ℕ → (Fin m → ℝ) → ℝ,
      (∀ s, ContDiff ℝ (⊤ : ℕ∞) (fs s)) ∧
      (∀ s, HasCompactSupport (fs s)) ∧
      (∀ s, tsupport (fs s) ⊆ U \ L s) ∧
      (∀ t, ∀ x ∈ interior (L t), (∑ s ∈ Finset.range t, fs s x) = f x) := by
  classical
  have hLmono : ∀ a b, a ≤ b → L a ⊆ L b := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step k _ ih => exact ih.trans ((hLstep k).trans interior_subset)
  -- For each `s : ℕ`, build a smooth compactly supported bump `φ s ≥ 0` supported in
  -- `W s := interior (L (s + 3)) \ L s` and strictly positive on compact
  -- `C s := if s = 0 then L 2 else L (s + 2) \ interior (L (s + 1))`.
  have hφ_ex : ∀ s : ℕ, ∃ φ : (Fin m → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ interior (L (s + 3)) \ L s ∧
      ∀ x ∈ (if s = 0 then L 2 else L (s + 2) \ interior (L (s + 1))), 0 < φ x := by
    intro s
    let W : Set (Fin m → ℝ) := interior (L (s + 3)) \ L s
    let C : Set (Fin m → ℝ) := if s = 0 then L 2 else L (s + 2) \ interior (L (s + 1))
    have hWopen : IsOpen W := isOpen_interior.sdiff (hLcomp s).isClosed
    have hCcomp : IsCompact C := by
      by_cases hs : s = 0
      · simp [C, hs, hLcomp 2]
      · simp only [C, hs, ↓reduceIte]
        exact (hLcomp (s + 2)).diff isOpen_interior
    have hCW : C ⊆ W := by
      by_cases hs : s = 0
      · subst hs
        simp only [C, W, ↓reduceIte, hL0, sdiff_empty]
        exact hLstep 2
      · simp only [C, W, hs, ↓reduceIte]
        intro x ⟨hx1, hx2⟩
        exact ⟨hLstep (s + 2) hx1, fun hxs => hx2 (hLstep s hxs)⟩
    obtain ⟨q, B, ψ, hψ_cd, hψ_nn, hψ_cs, hψ_ts, hψ_pos⟩ :=
      exists_bump_pos_on_compact hWopen hCcomp hCW
    refine ⟨fun x => ∑ i : Fin q, ψ i x, ContDiff.sum fun i _ => hψ_cd i,
      fun x => Finset.sum_nonneg fun i _ => hψ_nn i x,
      hasCompactSupport_sum_fun Finset.univ ψ (fun i _ => hψ_cs i),
      tsupport_sum_fun_subset Finset.univ ψ (fun i _ => (hψ_ts i).trans (B i).sub), hψ_pos⟩
  choose φ hφ_cd hφ_nn hφ_cs hφ_ts hφ_pos using hφ_ex
  have hφ_zero : ∀ t s, t ≤ s → ∀ x ∈ L t, φ s x = 0 := fun t s hts x hx => by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact (hφ_ts s hmem).2 (hLmono t s hts hx)
  let S : (Fin m → ℝ) → ℝ := fun x => ∑' s : ℕ, φ s x
  have hS_eq : ∀ t, ∀ x ∈ L t, S x = ∑ s ∈ Finset.range t, φ s x := by
    intro t x hx
    unfold S
    refine tsum_eq_sum fun s hs => ?_
    have hts : t ≤ s := not_lt.mp (by simpa [Finset.mem_range] using hs)
    exact hφ_zero t s hts x hx
  have hS_pos : ∀ x ∈ U, 0 < S x := by
    intro x hx
    have hex_k : ∃ k : ℕ, x ∈ L (k + 2) := by
      have hx' : x ∈ ⋃ s, interior (L s) := hLcov.symm ▸ hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx'
      exact ⟨s, hLmono s (s + 2) (by omega) (interior_subset hs)⟩
    let k := Nat.find hex_k
    have hk : x ∈ L (k + 2) := Nat.find_spec hex_k
    have hpos_k : 0 < φ k x := by
      apply hφ_pos k x
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
        simpa [hk0] using hk
      · simp only [hk0, ↓reduceIte]
        refine ⟨hk, fun hxint => ?_⟩
        have hprev : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one
        have hkprev : k - 1 + 2 = k + 1 := by omega
        exact Nat.find_min hex_k hprev (hkprev ▸ interior_subset hxint)
    have hSeq := hS_eq (k + 2) x hk
    rw [hSeq]
    exact lt_of_lt_of_le hpos_k
      (Finset.single_le_sum (fun s _ => hφ_nn s x) (Finset.mem_range.mpr (by omega)))
  have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S U := by
    intro x hx
    have hx' : x ∈ ⋃ t, interior (L t) := hLcov.symm ▸ hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp hx'
    have heq : S =ᶠ[𝓝 x] fun y => ∑ s ∈ Finset.range t, φ s y :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds ht) fun y hy =>
        hS_eq t y (interior_subset hy)
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ∑ s ∈ Finset.range t, φ s y) x :=
      (ContDiff.sum fun s _ => hφ_cd s).contDiffAt
    exact (hcd.congr_of_eventuallyEq heq).contDiffWithinAt
  let fs : ℕ → (Fin m → ℝ) → ℝ := fun s x => if x ∈ U then (φ s x / S x) * f x else 0
  refine ⟨fs, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ U
    · have heq : fs s =ᶠ[𝓝 x] fun y => (φ s y / S y) * f y :=
        Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy => if_pos hy
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (φ s y / S y) * f y) x :=
        (((hφ_cd s).contDiffAt.div (hS_cd.contDiffAt (hU.mem_nhds hxU))
          (ne_of_gt (hS_pos x hxU))).mul (hf.contDiffAt (hU.mem_nhds hxU)))
      exact hcd.congr_of_eventuallyEq heq
    · have hxnot : x ∉ tsupport (φ s) := fun h =>
        hxU (hLU (s + 3) (interior_subset (hφ_ts s h).1))
      have heq : fs s =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        refine Filter.mem_of_superset ((isClosed_tsupport (φ s)).isOpen_compl.mem_nhds hxnot) ?_
        intro y hy
        have h0 : φ s y = 0 := image_eq_zero_of_notMem_tsupport hy
        by_cases hyU : y ∈ U
        · simp [fs, hyU, h0]
        · simp [fs, hyU]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  · intro s
    have hsupp : Function.support (fs s) ⊆ tsupport (φ s) := by
      intro x hx
      by_contra hnot
      have h0 : φ s x = 0 := image_eq_zero_of_notMem_tsupport hnot
      by_cases hxU : x ∈ U
      · simp [fs, hxU, h0] at hx
      · simp [fs, hxU] at hx
    exact (hφ_cs s).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hsupp (isClosed_tsupport _))
  · intro s
    have hsupp : Function.support (fs s) ⊆ tsupport (φ s) := by
      intro x hx
      by_contra hnot
      have h0 : φ s x = 0 := image_eq_zero_of_notMem_tsupport hnot
      by_cases hxU : x ∈ U
      · simp [fs, hxU, h0] at hx
      · simp [fs, hxU] at hx
    refine (closure_minimal hsupp (isClosed_tsupport _)).trans ((hφ_ts s).trans ?_)
    exact fun x ⟨h1, h2⟩ => ⟨hLU (s + 3) (interior_subset h1), h2⟩
  · intro t x hx
    have hxL : x ∈ L t := interior_subset hx
    have hxU : x ∈ U := hLU t hxL
    simp only [fs, hxU, ↓reduceIte, ← Finset.sum_mul, ← Finset.sum_div]
    rw [← hS_eq t x hxL, div_self (ne_of_gt (hS_pos x hxU)), one_mul]

/-- Every smooth scalar function on an open subset `U ⊆ ℝ^m` (`m ≥ 1`) is the divergence of a
smooth vector field on `U` (`H^m_dR(U) = 0`). -/
lemma exists_div_eq_on_open {m : ℕ} (hm : 0 < m) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {f : (Fin m → ℝ) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∃ X : (Fin m → ℝ) → (Fin m → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) X U ∧
      ∀ x ∈ U, divVec X x = f x := by
  obtain ⟨L, hL0, hLcomp, hLU, hLstep, hLcov, hLreach⟩ := exists_good_exhaustion hm hU
  obtain ⟨fs, hfs_cd, hfs_cs, hfs_ts, hfs_sum⟩ :=
    shell_decompose_smooth hU hL0 hLcomp hLU hLstep hLcov hf
  have hLmono : ∀ a b, a ≤ b → L a ⊆ L b := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step k _ ih => exact ih.trans ((hLstep k).trans interior_subset)
  -- Recursive state at shell `s`: remainder `r : (Fin m → ℝ) → ℝ` supported in `U \ L s`.
  let Rem (s : ℕ) := {r : (Fin m → ℝ) → ℝ //
    ContDiff ℝ (⊤ : ℕ∞) r ∧ HasCompactSupport r ∧ tsupport r ⊆ U \ L s}
  let StepOut (s : ℕ) :=
    Σ (X : (Fin m → ℝ) → (Fin m → ℝ)),
      {r' : Rem (s + 1) //
        ContDiff ℝ (⊤ : ℕ∞) X ∧ HasCompactSupport X ∧ tsupport X ⊆ U \ L s}
  have hstep : ∀ (s : ℕ) (r : Rem s),
      ∃ (X : (Fin m → ℝ) → (Fin m → ℝ)) (r' : Rem (s + 1)),
        ContDiff ℝ (⊤ : ℕ∞) X ∧ HasCompactSupport X ∧ tsupport X ⊆ U \ L s ∧
        ∀ x, divVec X x = fs s x + r.1 x - r'.1 x := by
    intro s ⟨r, hr_cd, hr_cs, hr_ts⟩
    have hWs : IsOpen (U \ L s) := hU.sdiff (hLcomp s).isClosed
    have hWs1 : IsOpen (U \ L (s + 1)) := hU.sdiff (hLcomp (s + 1)).isClosed
    have hsubW : U \ L (s + 1) ⊆ U \ L s :=
      sdiff_subset_sdiff_right (hLmono s (s + 1) (Nat.le_succ s))
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => fs s x + r x) := (hfs_cd s).add hr_cd
    have hg_cs : HasCompactSupport (fun x => fs s x + r x) := (hfs_cs s).add hr_cs
    have hg_ts : tsupport (fun x => fs s x + r x) ⊆ U \ L s :=
      (tsupport_add _ _).trans (union_subset (hfs_ts s) hr_ts)
    obtain ⟨X, r', hX_cd, hX_cs, hX_ts, hr'_cd, hr'_cs, hr'_ts, hdiv⟩ :=
      push_shell hWs hWs1 hsubW (hLreach s) hg_cd hg_cs hg_ts
    exact ⟨X, ⟨r', hr'_cd, hr'_cs, hr'_ts⟩, hX_cd, hX_cs, hX_ts, hdiv⟩
  let rem0 : Rem 0 := ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, by simp⟩
  let remSeq : (s : ℕ) → Rem s :=
    Nat.rec rem0 (fun s r => Classical.choose (Classical.choose_spec (hstep s r)))
  let XSeq : ℕ → (Fin m → ℝ) → (Fin m → ℝ) :=
    fun s => Classical.choose (hstep s (remSeq s))
  have hXSeq_spec : ∀ s,
      ContDiff ℝ (⊤ : ℕ∞) (XSeq s) ∧
      HasCompactSupport (XSeq s) ∧
      tsupport (XSeq s) ⊆ U \ L s ∧
      ∀ x, divVec (XSeq s) x = fs s x + (remSeq s).1 x - (remSeq (s + 1)).1 x := by
    intro s
    have h := Classical.choose_spec (Classical.choose_spec (hstep s (remSeq s)))
    exact h
  let X : (Fin m → ℝ) → (Fin m → ℝ) := fun x => ∑' s : ℕ, XSeq s x
  have hX_eq_fin : ∀ t, ∀ x ∈ L t, X x = ∑ s ∈ Finset.range t, XSeq s x := by
    intro t x hx
    unfold X
    refine tsum_eq_sum fun s hs => ?_
    have hts : t ≤ s := not_lt.mp (by simpa [Finset.mem_range] using hs)
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact ((hXSeq_spec s).2.2.1 hmem).2 (hLmono t s hts hx)
  refine ⟨X, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ ⋃ t, interior (L t) := hLcov.symm ▸ hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp hx'
    have heq : X =ᶠ[𝓝 x] fun y => ∑ s ∈ Finset.range t, XSeq s y :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds ht) fun y hy =>
        hX_eq_fin t y (interior_subset hy)
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ∑ s ∈ Finset.range t, XSeq s y) x :=
      (ContDiff.sum fun s _ => (hXSeq_spec s).1).contDiffAt
    exact (hcd.congr_of_eventuallyEq heq).contDiffWithinAt
  · intro x hx
    have hx' : x ∈ ⋃ t, interior (L t) := hLcov.symm ▸ hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp hx'
    have heq : X =ᶠ[𝓝 x] fun y => ∑ s ∈ Finset.range t, XSeq s y :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds ht) fun y hy =>
        hX_eq_fin t y (interior_subset hy)
    rw [divVec_congr_nhds heq]
    rw [divVec_sum (Finset.range t) XSeq (fun s _ => ((hXSeq_spec s).1).differentiable (by simp) x)]
    simp_rw [(hXSeq_spec _).2.2.2]
    have htel : ∀ n : ℕ,
        (∑ s ∈ Finset.range n, (fs s x + (remSeq s).1 x - (remSeq (s + 1)).1 x)) =
          (∑ s ∈ Finset.range n, fs s x) + (remSeq 0).1 x - (remSeq n).1 x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
          ring
    rw [htel t, hfs_sum t x ht]
    have hr0 : (remSeq 0).1 x = 0 := rfl
    have hrt : (remSeq t).1 x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact ((remSeq t).2.2.2 hmem).2 (interior_subset ht)
    rw [hr0, hrt, add_zero, sub_zero]



lemma main_proof :
    ∀ (n : ℕ) (U : Set (Euc n)), IsOpen U →
      ∀ (A : ℝ → Euc n → Fin (2 * n) → Fin (2 * n) → (Euc n [⋀^Fin 1]→L[ℝ] ℝ)),
        (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × Euc n => A p.1 p.2 i j) (Set.univ ×ˢ U)) →
        (∀ t, ∀ x ∈ U, ∀ i j,
          curvatureMatrix A t x i j = -curvatureMatrix A t x j i) →
        ∀ t₁ t₂ : ℝ,
          SameDeRhamClass U
            (pfaffianForm (curvatureMatrix A t₁))
            (pfaffianForm (curvatureMatrix A t₂)) := by
  intro n U hU A hA _ t₁ t₂
  cases n with
  | zero =>
      intro x _
      simp [pfaffianForm, pfaffianCoeff]
  | succ k =>
      have hm : 0 < 2 * (k + 1) := by omega
      let f : Euc (k + 1) → ℝ := fun x =>
        pfaffianCoeff (curvatureMatrix A t₁ x) - pfaffianCoeff (curvatureMatrix A t₂ x)
      have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
        (contDiffOn_pfaffianCoeff hU hA t₁).sub (contDiffOn_pfaffianCoeff hU hA t₂)
      obtain ⟨X, hX_cd, hX_div⟩ := exists_div_eq_on_open hm hU hf
      refine ⟨interiorVol X, contDiffOn_interiorVol hX_cd, fun x hx => ?_⟩
      have hXdiff : DifferentiableAt ℝ X x :=
        (hX_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      have hext := extDeriv_interiorVol (k := 2 * k + 1) hXdiff
      rw [hext]
      change divVec X x • wedgeCoords (2 * (k + 1)) id = _
      rw [hX_div x hx]
      simp only [f, pfaffianForm]
      exact sub_smul (pfaffianCoeff (curvatureMatrix A t₁ x))
        (pfaffianCoeff (curvatureMatrix A t₂ x)) (wedgeCoords (2 * (k + 1)) id)

end Mo495257Proof

theorem OMA.solution : type_of% @OMA.S_mo_495257.main :=
  Mo495257Proof.main_proof
