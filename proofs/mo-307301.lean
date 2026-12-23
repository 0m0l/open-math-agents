import OMAStatements.S_mo_307301
import Mathlib

namespace OMA.Mo307301Proof

open Set Filter MeasureTheory Matrix
open scoped Topology ContDiff BigOperators
open OMA.S_mo_307301

/-! ## Section 1: Coordinate calculus, alternating forms, and affine chart normalization -/

private noncomputable def eVec {n : ℕ} (i : Fin n) : Coord n :=
  Pi.single i 1

private lemma contDiffOn_prod_univ {n : ℕ} {ι : Type*} [Fintype ι]
    {g : ι → Coord n → ℝ} {W : Set (Coord n)}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) W) :
    ContDiffOn ℝ ∞ (fun x => ∏ i : ι, g i x) W := by
  classical
  have : ∀ s : Finset ι, ContDiffOn ℝ ∞ (fun x => ∏ i ∈ s, g i x) W := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | insert a s ha ih => simpa [Finset.prod_insert ha] using (hg a).mul ih
  exact this Finset.univ

private noncomputable def pDeriv {n : ℕ} (i : Fin n) (F : Coord n → ℝ) (x : Coord n) : ℝ :=
  fderiv ℝ F x (eVec i)

private noncomputable def iterPDeriv {n : ℕ} (i : Fin n) : ℕ → (Coord n → ℝ) → Coord n → ℝ
  | 0, F => F
  | m + 1, F => pDeriv i (iterPDeriv i m F)

private lemma contDiff_pDeriv {n : ℕ} (i : Fin n) {F : Coord n → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (pDeriv i F) :=
  (hF.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

private lemma pDeriv_comm_at {n : ℕ} (i j : Fin n) {F : Coord n → ℝ} {x : Coord n}
    (hF : ContDiffAt ℝ ∞ F x) :
    pDeriv i (pDeriv j F) x = pDeriv j (pDeriv i F) x := by
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) :=
    by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top
  have hsym : IsSymmSndFDerivAt ℝ F x := (hF.of_le h2).isSymmSndFDerivAt le_rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt (by simp)
  have heval : ∀ a b : Fin n,
      pDeriv a (pDeriv b F) x = fderiv ℝ (fderiv ℝ F) x (eVec a) (eVec b) := by
    intro a b
    unfold pDeriv
    let ev : (Coord n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eVec b)
    change fderiv ℝ (ev ∘ fderiv ℝ F) x (eVec a) = _
    rw [(ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]; rfl
  rw [heval i j, heval j i, hsym.eq]

private lemma coord_expand {n : ℕ} (v : Coord n) :
    v = ∑ i : Fin n, v i • eVec i := by
  ext j; simp [eVec, Pi.single_apply]

private lemma alt_expand {n k : ℕ} (α : Coord n [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → Coord n) :
    α v = ∑ I : Fin k → Fin n, (∏ r : Fin k, v r (I r)) * α (fun r => eVec (I r)) := by
  have hv : v = fun r => ∑ i : Fin n, v r i • eVec i :=
    funext fun r => coord_expand (v r)
  conv_lhs => rw [hv]
  change α.toMultilinearMap (fun r => ∑ i ∈ Finset.univ, v r i • eVec i) = _
  rw [MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hs := α.toMultilinearMap.map_smul_univ (fun r => v r (I r)) (fun r => eVec (I r))
  simpa [smul_eq_mul] using hs

private lemma alt_ext_eVec {n k : ℕ} {α β : Coord n [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ I : Fin k → Fin n, α (fun r => eVec (I r)) = β (fun r => eVec (I r))) :
    α = β := by
  ext v
  rw [alt_expand α v, alt_expand β v]
  exact Finset.sum_congr rfl fun I _ => by rw [h I]

/-- Continuous linear evaluation of a `k`-form at a fixed tuple `v`. -/
private noncomputable def evalAltCLM {n k : ℕ} (v : Fin k → Coord n) :
    (Coord n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ where
  toFun α := α v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const v

/-- Elementary basis `k`-form `dx_{I 0} ∧ ⋯ ∧ dx_{I (k-1)}` defined by determinant. -/
private lemma evalAltCLM_apply {n k : ℕ} (v : Fin k → Coord n)
    (α : Coord n [⋀^Fin k]→L[ℝ] ℝ) : evalAltCLM v α = α v := rfl

private noncomputable def elemAlt {n k : ℕ} (I : Fin k → Fin n) :
    Coord n [⋀^Fin k]→L[ℝ] ℝ :=
  let proj : Coord n →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (I r)
  let a : AlternatingMap ℝ (Coord n) ℝ (Fin k) :=
    (Matrix.detRowAlternating : AlternatingMap ℝ (Fin k → ℝ) ℝ (Fin k)).compLinearMap
      proj.toLinearMap
  a.mkContinuous (Fintype.card (Equiv.Perm (Fin k)) : ℝ) fun v => by
    change ‖Matrix.det (Matrix.of fun s r : Fin k => v s (I r))‖ ≤ _
    rw [Matrix.det_apply]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        ‖Equiv.Perm.sign σ • ∏ s : Fin k, v (σ s) (I s)‖ ≤ ∏ s : Fin k, ‖v s‖ := by
      intro σ
      have hsign : ‖(Equiv.Perm.sign σ : ℤ) • ∏ s : Fin k, v (σ s) (I s)‖ =
          ‖∏ s : Fin k, v (σ s) (I s)‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [Units.smul_def, hsign, norm_prod, ← Equiv.prod_comp σ (fun s => ‖v s‖)]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        fun s _ => norm_le_pi_norm (v (σ s)) (I s)
    refine (Finset.sum_le_sum fun σ _ => hterm σ).trans ?_
    simp [Finset.sum_const, nsmul_eq_mul]

private lemma elemAlt_apply {n k : ℕ} (I : Fin k → Fin n) (v : Fin k → Coord n) :
    elemAlt I v = Matrix.det (Matrix.of fun s r : Fin k => v s (I r)) :=
  rfl

private lemma elemAlt_eVec_self {n k : ℕ} {I : Fin k → Fin n} (hI : Function.Injective I) :
    elemAlt I (fun r => eVec (I r)) = 1 := by
  rw [elemAlt_apply]
  have h1 : (Matrix.of fun s r : Fin k => eVec (I s) (I r)) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext s r
    simp only [Matrix.of_apply, eVec, Pi.single_apply, Matrix.one_apply, hI.eq_iff, eq_comm]
  rw [h1, Matrix.det_one]

private def IsSkewFamily {n p : ℕ} {α : Type*} [Neg α] [Zero α]
    (c : (Fin p → Fin n) → α) : Prop :=
  (∀ (I : Fin p → Fin n) (r s : Fin p), r ≠ s → c (I ∘ Equiv.swap r s) = -c I) ∧
    ∀ (I : Fin p → Fin n) (r s : Fin p), r ≠ s → I r = I s → c I = 0

private lemma isSkewFamily_comp_perm {n p : ℕ} {α : Type*} [Ring α]
    {c : (Fin p → Fin n) → α} (hc : IsSkewFamily c)
    (I : Fin p → Fin n) (σ : Equiv.Perm (Fin p)) :
    c (I ∘ σ) = (Equiv.Perm.sign σ : ℤ) • c I := by
  refine Equiv.Perm.swap_induction_on
    (motive := fun g => ∀ J : Fin p → Fin n, c (J ∘ g) = (Equiv.Perm.sign g : ℤ) • c J) σ
    (fun J => by simp) (fun g a b hab ihg J => ?_) I
  change c ((J ∘ Equiv.swap a b) ∘ g) = _
  rw [ihg (J ∘ Equiv.swap a b), hc.1 J a b hab, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
  simp [Units.val_neg, smul_neg, neg_smul]

private noncomputable def formOfSkew {n p : ℕ} (c : (Fin p → Fin n) → Coord n → ℝ)
    (x : Coord n) : Coord n [⋀^Fin p]→L[ℝ] ℝ :=
  ((Nat.factorial p : ℝ)⁻¹) • ∑ I : Fin p → Fin n, c I x • elemAlt I

private lemma formOfSkew_eVec {n p : ℕ} {c : (Fin p → Fin n) → Coord n → ℝ} {x : Coord n}
    (hc : IsSkewFamily (fun I => c I x)) (J : Fin p → Fin n) :
    formOfSkew c x (fun r => eVec (J r)) = c J x := by
  unfold formOfSkew
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  have hsum : (∑ I : Fin p → Fin n, c I x * elemAlt I (fun r => eVec (J r))) =
      (Nat.factorial p : ℝ) * c J x := by
    simp only [elemAlt_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hσ : ∀ σ : Equiv.Perm (Fin p),
        (∑ I : Fin p → Fin n,
          c I x * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ s : Fin p, eVec (J (σ s)) (I s))) =
        c J x := by
      intro σ
      rw [Finset.sum_eq_single (J ∘ σ)]
      · have hp : (∏ s : Fin p, eVec (J (σ s)) (J (σ s))) = 1 :=
          Finset.prod_eq_one fun s _ => by simp [eVec]
        have hcs := isSkewFamily_comp_perm hc J σ
        rw [zsmul_eq_mul] at hcs
        change c (J ∘ σ) x * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ s, eVec (J (σ s)) (J (σ s))) = _
        rw [hp, mul_one, hcs]
        have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
        calc ((Equiv.Perm.sign σ : ℤ) : ℝ) * c J x * ((Equiv.Perm.sign σ : ℤ) : ℝ)
            = (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) * c J x := by ring
          _ = c J x := by rw [hsq, one_mul]
      · intro I _ hne
        have hex : ∃ s : Fin p, I s ≠ J (σ s) := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨s, hs⟩ := hex
        have hp : (∏ t : Fin p, eVec (J (σ t)) (I t)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ s) (by simp [eVec, hs])
        rw [hp, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hσ, Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]
  rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))]

private lemma alt_eq_formOfSkew {n p : ℕ} (eta : Form n p) (x : Coord n) :
    eta x = formOfSkew (fun I y => eta y (fun r => eVec (I r))) x := by
  have hsk : IsSkewFamily (fun I : Fin p → Fin n => eta x (fun r => eVec (I r))) :=
    ⟨fun I a b hab => (eta x).map_swap (fun r => eVec (I r)) hab,
     fun I a b hab hI => (eta x).map_eq_zero_of_eq (fun r => eVec (I r)) (by simp [hI]) hab⟩
  exact alt_ext_eVec fun J => (formOfSkew_eVec (c := fun I y => eta y (fun r =>
    eVec (I r))) hsk J).symm

private lemma contDiffOn_form_iff {n p : ℕ} {eta : Form n p} {W : Set (Coord n)} :
    ContDiffOn ℝ ∞ eta W ↔
      ∀ I : Fin p → Fin n, ContDiffOn ℝ ∞ (fun x => eta x (fun r => eVec (I r))) W := by
  refine ⟨fun h I => (evalAltCLM (fun r => eVec (I r))).contDiff.comp_contDiffOn h, fun h => ?_⟩
  have heq : eta = fun x => ((Nat.factorial p : ℝ)⁻¹) •
      ∑ I : Fin p → Fin n, (eta x (fun r => eVec (I r))) • elemAlt I :=
    funext fun x => alt_eq_formOfSkew eta x
  rw [heq]
  exact (ContDiffOn.sum fun I _ => (h I).smul contDiffOn_const).const_smul ((Nat.factorial p : ℝ)⁻¹)

private lemma contDiffOn_det {n : ℕ} {M : Coord n → Matrix (Fin n) (Fin n) ℝ}
    {W : Set (Coord n)} (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) W) :
    ContDiffOn ℝ ∞ (fun x => (M x).det) W := by
  have heq : (fun x => (M x).det) = fun x =>
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M x (σ i) i := by
    ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (contDiffOn_prod_univ fun i => hM (σ i) i)

private lemma contDiffOn_inv_entry {n : ℕ} {M : Coord n → Matrix (Fin n) (Fin n) ℝ}
    {W : Set (Coord n)} (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) W)
    (hdet : ∀ x ∈ W, (M x).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (M x)⁻¹ i j) W := by
  have hadj : ContDiffOn ℝ ∞ (fun x => (M x).adjugate i j) W := by
    have heq : (fun x => (M x).adjugate i j) =
        fun x => (Matrix.updateRow (M x) j (Pi.single i 1)).det :=
      funext fun x => Matrix.adjugate_apply (M x) i j
    rw [heq]
    refine contDiffOn_det fun a b => ?_
    by_cases haj : a = j
    · subst haj; simpa [Matrix.updateRow_self] using contDiffOn_const
    · simpa [Matrix.updateRow_ne haj] using hM a b
  refine (((contDiffOn_det hM).inv hdet).mul hadj).congr fun x _ => ?_
  dsimp only [Pi.inv_apply]
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

private lemma contDiffOn_sqrt_det {n : ℕ} {g : MetricCoefficients n} {W : Set (Coord n)}
    (hg : IsChartMetric g W) :
    ContDiffOn ℝ ∞ (fun x => Real.sqrt (g x).det) W := fun x hx =>
  (contDiffOn_det hg.1 x hx).sqrt (hg.2 x hx).det_pos.ne'

private noncomputable def metricTensor {n k : ℕ} (h : MetricCoefficients n) (x : Coord n)
    (M L : Fin k → Fin n) : ℝ :=
  Real.sqrt (h x).det * ∏ r : Fin k, (h x)⁻¹ (M r) (L r)

private lemma raisedDensity_eVec {n k : ℕ} (h : MetricCoefficients n) (eta : Form n k)
    (x : Coord n) (M : Fin k → Fin n) :
    raisedDensity h eta x (fun r => eVec (M r)) =
      ∑ L : Fin k → Fin n,
        (Real.sqrt (h x).det * ∏ r : Fin k, (h x)⁻¹ (L r) (M r)) *
          eta x (fun r => eVec (L r)) := by
  unfold raisedDensity
  simp only [ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
  rw [alt_expand (eta x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hmv : ∀ r : Fin k, ((h x)⁻¹ *ᵥ eVec (M r)) (L r) = (h x)⁻¹ (L r) (M r) := fun r => by
    simp [Matrix.mulVec, dotProduct, eVec, Pi.single_apply]
  change Real.sqrt (h x).det * ((∏ r, ((h x)⁻¹ *ᵥ eVec (M r)) (L r)) * _) = _
  simp_rw [hmv, mul_assoc]

private lemma contDiffOn_raisedDensity {n k : ℕ} {g : MetricCoefficients n} {W : Set (Coord n)}
    (hg : IsChartMetric g W) {eta : Form n k} (heta : ContDiffOn ℝ ∞ eta W) :
    ContDiffOn ℝ ∞ (raisedDensity g eta) W := by
  rw [contDiffOn_form_iff]
  intro M
  simp_rw [raisedDensity_eVec]
  exact ContDiffOn.sum fun L _ =>
    ((contDiffOn_sqrt_det hg).mul (contDiffOn_prod_univ fun r =>
      contDiffOn_inv_entry hg.1 (fun x hx => (hg.2 x hx).det_pos.ne') (L r) (M r))).mul
      (contDiffOn_form_iff.mp heta L)

private lemma contDiffOn_pull {n k : ℕ} {f : Coord n → Coord n} {S U : Set (Coord n)}
    (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) {eta : Form n k} (heta : ContDiffOn ℝ ∞ eta U) :
    ContDiffOn ℝ ∞ (pull f eta) (S ∩ f ⁻¹' U) := by
  rw [contDiffOn_form_iff]
  intro M
  have hexp : ∀ x, pull f eta x (fun r => eVec (M r)) =
      ∑ L : Fin k → Fin n, (∏ r : Fin k, fderiv ℝ f x (eVec (M r)) (L r)) *
        eta (f x) (fun r => eVec (L r)) := fun x => by
    unfold pull
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, alt_expand (eta (f x))]
    rfl
  simp_rw [hexp]
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) S := fun x hx =>
    ((hf.contDiffAt (hS.mem_nhds hx)).fderiv_right
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffWithinAt
  refine ContDiffOn.sum fun L _ => (contDiffOn_prod_univ fun r => ?_).mul ?_
  · let ev : (Coord n →L[ℝ] Coord n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (L r)).comp (ContinuousLinearMap.apply ℝ (Coord n) (eVec (M r)))
    exact (ev.contDiff.comp_contDiffOn hfd).mono inter_subset_left
  · exact (contDiffOn_form_iff.mp heta L).comp (hf.mono inter_subset_left) fun _ hx => hx.2

private noncomputable def divForm {n q : ℕ} (F : Form n (q + 1)) (x : Coord n)
    (vs : Fin q → Coord n) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ F x (eVec i)) (Fin.cons (eVec i) vs)

private lemma continuousOn_divForm {n q : ℕ} {F : Form n (q + 1)} {W : Set (Coord n)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) (vs : Fin q → Coord n) :
    ContinuousOn (fun x => divForm F x vs) W := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ F) W := fun x hx =>
    ((hF.contDiffAt (hW.mem_nhds hx)).fderiv_right
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffWithinAt
  refine continuousOn_finsetSum _ fun i _ => ?_
  let ev : (Coord n →L[ℝ] (Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (evalAltCLM (Fin.cons (eVec i) vs)).comp (ContinuousLinearMap.apply ℝ _ (eVec i))
  exact (ev.contDiff.comp_contDiffOn hfd).continuousOn

private lemma divForm_linearmul {n q : ℕ} {F : Form n (q + 1)} {x : Coord n}
    (hF : DifferentiableAt ℝ F x) (i : Fin n) (v : Fin (q + 1) → Coord n) :
    (fderiv ℝ F x (eVec i)) v = pDeriv i (fun y => F y v) x := by
  unfold pDeriv
  change _ = fderiv ℝ (evalAltCLM v ∘ F) x (eVec i)
  rw [((evalAltCLM v).hasFDerivAt.comp x hF.hasFDerivAt).fderiv]; rfl

private lemma coclosedOn_iff_comp {n q : ℕ} {h : MetricCoefficients n} {U : Set (Coord n)}
    (hU : IsOpen U) (hh : IsChartMetric h U) {eta : Form n (q + 1)}
    (heta : ContDiffOn ℝ ∞ eta U) :
    CoclosedOn h U eta ↔
      ∀ x ∈ U, ∀ K : Fin q → Fin n,
        (∑ i : Fin n,
          pDeriv i (fun y =>
            ∑ L : Fin (q + 1) → Fin n,
              metricTensor h y (Fin.cons i K) L * eta y (fun r => eVec (L r))) x) = 0 := by
  have hsym_t : ∀ y ∈ U, ∀ M L : Fin (q + 1) → Fin n,
      Real.sqrt (h y).det * (∏ r, (h y)⁻¹ (L r) (M r)) = metricTensor h y M L := by
    intro y hy M L
    have hinv_s : (h y)⁻¹ᵀ = (h y)⁻¹ := by
      have hht : (h y)ᵀ = h y := (hh.2 y hy).isHermitian.eq
      rw [Matrix.transpose_nonsing_inv, hht]
    unfold metricTensor; congr 1
    exact Finset.prod_congr rfl fun r _ => congrFun (congrFun hinv_s (M r)) (L r)
  have hev : ∀ x ∈ U, ∀ (i : Fin n) (K : Fin q → Fin n),
      (fderiv ℝ (raisedDensity h eta) x (eVec i))
          (Fin.cons (eVec i) (fun r => eVec (K r))) =
        pDeriv i (fun y =>
          ∑ L : Fin (q + 1) → Fin n,
            metricTensor h y (Fin.cons i K) L * eta y (fun r => eVec (L r))) x := by
    intro x hx i K
    have hd : DifferentiableAt ℝ (raisedDensity h eta) x :=
      (((contDiffOn_raisedDensity hh heta).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp :
        (∞ : WithTop ℕ∞) ≠ 0))
    rw [divForm_linearmul hd]
    unfold pDeriv
    have hfg : (fun y => raisedDensity h eta y (Fin.cons (eVec i) (fun r => eVec (K r)))) =ᶠ[nhds x]
        fun y => ∑ L : Fin (q + 1) → Fin n,
          metricTensor h y (Fin.cons i K) L * eta y (fun r => eVec (L r)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hc : Fin.cons (eVec i) (fun r => eVec (K r)) =
          fun r : Fin (q + 1) => eVec (Fin.cons (α := fun _ => Fin n) i K r) := by
        ext r j; refine Fin.cases ?_ ?_ r <;> simp
      rw [hc, raisedDensity_eVec]
      exact Finset.sum_congr rfl fun L _ => by rw [hsym_t y hy]
    rw [hfg.fderiv_eq]
  refine ⟨fun hc x hx K => ?_, fun hc x hx vs => ?_⟩
  · rw [← hc x hx (fun r => eVec (K r))]
    exact Finset.sum_congr rfl fun i _ => (hev x hx i K).symm
  · have hexp : ∀ i : Fin n,
        (fderiv ℝ (raisedDensity h eta) x (eVec i)) (Fin.cons (eVec i) vs) =
          ∑ K : Fin q → Fin n, (∏ r : Fin q, vs r (K r)) *
            (fderiv ℝ (raisedDensity h eta) x (eVec i))
              (Fin.cons (eVec i) (fun r => eVec (K r))) := by
      intro i
      rw [alt_expand (fderiv ℝ (raisedDensity h eta) x (eVec i))]
      let w : Fin (q + 1) → Coord n := Fin.cons (eVec i) vs
      let term : (Fin (q + 1) → Fin n) → ℝ := fun I => (∏ r : Fin (q + 1), w r (I r)) *
        (fderiv ℝ (raisedDensity h eta) x (eVec i)) (fun r => eVec (I r))
      change (∑ I, term I) = _
      rw [← (Fin.consEquiv (fun _ : Fin (q + 1) => Fin n)).sum_comp term]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun K _ => ?_
        change (∏ r, w r ((Fin.cons i K : Fin (q + 1) → Fin n) r)) *
          (fderiv ℝ (raisedDensity h eta) x (eVec i)) (fun r => eVec ((Fin.cons i K : Fin (q + 1) →
          Fin n) r)) = _
        dsimp only [w]
        have hc : (fun r : Fin (q + 1) => eVec ((Fin.cons i K : Fin (q + 1) → Fin n) r)) =
            Fin.cons (eVec i) (fun r => eVec (K r)) := by
          ext r j; refine Fin.cases ?_ ?_ r <;> simp
        rw [Fin.prod_univ_succ, hc]; simp [eVec]
      · intro j _ hji
        refine Finset.sum_eq_zero fun K _ => ?_
        change (∏ r, w r ((Fin.cons j K : Fin (q + 1) → Fin n) r)) *
          (fderiv ℝ (raisedDensity h eta) x (eVec i)) (fun r => eVec ((Fin.cons j K : Fin (q + 1) →
          Fin n) r)) = 0
        rw [Fin.prod_univ_succ]; simp [w, eVec, hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    change ∑ i : Fin n, (fderiv ℝ (raisedDensity h eta) x (eVec i)) (Fin.cons (eVec i) vs) = 0
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun K _ => ?_
    rw [← Finset.mul_sum]
    have h0 : (∑ i : Fin n, (fderiv ℝ (raisedDensity h eta) x (eVec i))
        (Fin.cons (eVec i) (fun r => eVec (K r)))) = 0 := by
      simp_rw [hev x hx]; exact hc x hx K
    rw [h0, mul_zero]

private lemma exists_congr_one_of_posDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B ∧ Bᵀ * H * B = 1 := by
  have hherm : H.IsHermitian := hH.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_orth : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self hherm.eigenvectorUnitary)
  have hspec : Uᵀ * H * U = Matrix.diagonal hherm.eigenvalues := by
    have hs : H = U * Matrix.diagonal hherm.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hherm.spectral_theorem
    calc Uᵀ * H * U = Uᵀ * (U * Matrix.diagonal hherm.eigenvalues * Uᵀ) * U := by rw [← hs]
      _ = (Uᵀ * U) * Matrix.diagonal hherm.eigenvalues * (Uᵀ * U) := by
          simp [Matrix.mul_assoc]
      _ = Matrix.diagonal hherm.eigenvalues := by simp [hU_orth]
  have hpos : ∀ i : Fin n, 0 < hherm.eigenvalues i := hH.eigenvalues_pos
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i => (Real.sqrt (hherm.eigenvalues i))⁻¹
  let B : Matrix (Fin n) (Fin n) ℝ := U * D
  have hB_eq : Bᵀ * H * B = 1 := by
    have h1 : Bᵀ * H * B = Dᵀ * (Uᵀ * H * U) * D := by
      simp [B, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, hspec]
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      calc (Real.sqrt (hherm.eigenvalues i))⁻¹ * hherm.eigenvalues i *
              (Real.sqrt (hherm.eigenvalues i))⁻¹
          = (Real.sqrt (hherm.eigenvalues i))⁻¹ ^ 2 * hherm.eigenvalues i := by ring
        _ = (hherm.eigenvalues i)⁻¹ * hherm.eigenvalues i := by
            rw [inv_pow, Real.sq_sqrt (hpos i).le]
        _ = 1 := inv_mul_cancel₀ (hpos i).ne'
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  refine ⟨B, ?_, hB_eq⟩
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (Bᵀ * H * B).det = 1 := by rw [hB_eq, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  exact isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at hdet

private noncomputable def pullMatrixCLM {n k : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (Coord n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (Coord n [⋀^Fin k]→L[ℝ] ℝ) where
  toFun α := α.compContinuousLinearMap C.mulVecLin.toContinuousLinearMap
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  cont := by
    let L := C.mulVecLin.toContinuousLinearMap
    have hbd : ∀ α : Coord n [⋀^Fin k]→L[ℝ] ℝ,
        ‖α.compContinuousLinearMap L‖ ≤ (‖L‖ ^ k) * ‖α‖ := fun α =>
      (α.compContinuousLinearMap L).opNorm_le_bound
        (mul_nonneg (pow_nonneg (norm_nonneg L) k) (norm_nonneg α)) fun v => by
          calc ‖α (L ∘ v)‖ ≤ ‖α‖ * ∏ r : Fin k, ‖L (v r)‖ := α.le_opNorm _
            _ ≤ ‖α‖ * ∏ r : Fin k, (‖L‖ * ‖v r‖) :=
                mul_le_mul_of_nonneg_left
                  (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                    fun r _ => L.le_opNorm (v r)) (norm_nonneg α)
            _ = (‖L‖ ^ k) * ‖α‖ * ∏ r : Fin k, ‖v r‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                ring
    let lm : (Coord n [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] (Coord n [⋀^Fin k]→L[ℝ] ℝ) :=
      { toFun := fun α => α.compContinuousLinearMap L
        map_add' := fun _ _ => by ext; rfl
        map_smul' := fun _ _ => by ext; rfl }
    exact (lm.mkContinuous (‖L‖ ^ k) hbd).continuous

private lemma pullMatrixCLM_apply {n k : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (α : Coord n [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → Coord n) :
    pullMatrixCLM C α v = α (fun m => C *ᵥ v m) := rfl

private lemma extDeriv_comp_affine {n k : ℕ} (c₀ : Coord n) (C : Matrix (Fin n) (Fin n) ℝ)
    {eta : Form n k} {z : Coord n} (heta : DifferentiableAt ℝ eta (C *ᵥ (z - c₀))) :
    extDeriv (fun y => pullMatrixCLM C (eta (C *ᵥ (y - c₀)))) z =
      pullMatrixCLM C (extDeriv eta (C *ᵥ (z - c₀))) := by
  let L : Coord n →L[ℝ] Coord n := C.mulVecLin.toContinuousLinearMap
  let aff : Coord n → Coord n := fun y => L (y - c₀)
  have haff : ∀ y, HasFDerivAt aff L y := fun y => by
    have hsub : HasFDerivAt (fun w : Coord n => w - c₀) (ContinuousLinearMap.id ℝ _) y := by
      exact ((hasFDerivAt_id (𝕜 := ℝ) y).sub (hasFDerivAt_const (𝕜 :=
        ℝ) c₀ y)).congr_fderiv (sub_zero _)
    exact ((L.hasFDerivAt (x := y - c₀)).comp y hsub).congr_fderiv (ContinuousLinearMap.comp_id L)
  have hdiff : DifferentiableAt ℝ (fun y => pullMatrixCLM C (eta (aff y))) z :=
    (pullMatrixCLM C).differentiableAt.comp z (heta.comp z (haff z).differentiableAt)
  ext v
  change extDeriv (fun y => pullMatrixCLM C (eta (aff y))) z v = (extDeriv eta (aff z)) (L ∘ v)
  have heta' : DifferentiableAt ℝ eta (aff z) := heta
  rw [extDeriv_apply hdiff v, extDeriv_apply heta' (L ∘ v)]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  have hrem : ∀ y, (pullMatrixCLM C (eta (aff y))) (r.removeNth v) =
      evalAltCLM (r.removeNth (L ∘ v)) (eta (aff y)) := fun y => by
    change eta (aff y) (L ∘ r.removeNth v) = eta (aff y) (r.removeNth (L ∘ v))
    rfl
  simp_rw [hrem]
  let evr := evalAltCLM (r.removeNth (L ∘ v))
  have h1 := ((evr.hasFDerivAt.comp (aff z) heta.hasFDerivAt).comp z (haff z)).fderiv
  have h2 := (evr.hasFDerivAt.comp (aff z) heta.hasFDerivAt).fderiv
  change fderiv ℝ ((evr ∘ eta) ∘ aff) z (v r) = fderiv ℝ (evr ∘ eta) (aff z) (L (v r))
  rw [h1, ContinuousLinearMap.comp_apply, h2]

private lemma affine_pushforward_harmonic {n q : ℕ} {h : MetricCoefficients n}
    {T : Set (Coord n)} (y₀ : Coord n) {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B)
    {V' : Set (Coord n)} (hV' : IsOpen V') (h0V' : (0 : Coord n) ∈ V')
    (hsub : MapsTo (fun z => y₀ + B *ᵥ z) V' T)
    {eta' : Form n (q + 1)} (heta' : ContDiffOn ℝ ∞ eta' V')
    (hh : IsChartMetric h T)
    (hclosed' : ∀ z ∈ V', extDeriv eta' z = 0)
    (hcocl' : CoclosedOn (fun z => Bᵀ * h (y₀ + B *ᵥ z) * B) V' eta') :
    let ψ : Coord n → Coord n := fun y => B⁻¹ *ᵥ (y - y₀)
    let V : Set (Coord n) := ψ ⁻¹' V'
    let eta : Form n (q + 1) := fun y => pullMatrixCLM B⁻¹ (eta' (ψ y))
    IsOpen V ∧ y₀ ∈ V ∧ V ⊆ T ∧ ContDiffOn ℝ ∞ eta V ∧
      (∀ y ∈ V, extDeriv eta y = 0) ∧ CoclosedOn h V eta := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  let ψ : Coord n → Coord n := fun y => B⁻¹ *ᵥ (y - y₀)
  let LBinv : Coord n →L[ℝ] Coord n := (B⁻¹).mulVecLin.toContinuousLinearMap
  have hψ_smooth : ContDiff ℝ ∞ ψ := LBinv.contDiff.comp (contDiff_id.sub contDiff_const)
  have hφψ : ∀ y, y₀ + B *ᵥ ψ y = y := fun y => by
    simp [ψ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBdet]
  let V : Set (Coord n) := ψ ⁻¹' V'
  have hV_open : IsOpen V := hV'.preimage hψ_smooth.continuous
  have hy₀ : y₀ ∈ V := by simpa [V, ψ] using h0V'
  have hV_sub : V ⊆ T := fun y hy => hφψ y ▸ hsub hy
  let eta : Form n (q + 1) := fun y => pullMatrixCLM B⁻¹ (eta' (ψ y))
  have heta_smooth : ContDiffOn ℝ ∞ eta V :=
    (pullMatrixCLM B⁻¹).contDiff.comp_contDiffOn (heta'.comp hψ_smooth.contDiffOn fun _ hy => hy)
  have hclosed : ∀ y ∈ V, extDeriv eta y = 0 := fun y hy => by
    have hd : DifferentiableAt ℝ eta' (ψ y) :=
      ((heta'.contDiffAt (hV'.mem_nhds hy)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    rw [extDeriv_comp_affine y₀ B⁻¹ hd, hclosed' (ψ y) hy, map_zero]
  refine ⟨hV_open, hy₀, hV_sub, heta_smooth, hclosed, ?_⟩
  let h' : MetricCoefficients n := fun z => Bᵀ * h (y₀ + B *ᵥ z) * B
  let LBt : Coord n →L[ℝ] Coord n := (Bᵀ).mulVecLin.toContinuousLinearMap
  have hh' : IsChartMetric h' V' := by
    refine ⟨fun a b => ?_, fun z hz => ?_⟩
    · have hexp : (fun z => h' z a b) = fun z =>
          ∑ r : Fin n, ∑ s : Fin n, B r a * h (y₀ + B *ᵥ z) r s * B s b := by
        ext z
        simp only [h', Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
      rw [hexp]
      have hφ_cd : ContDiff ℝ ∞ (fun z => y₀ + B *ᵥ z) :=
        contDiff_const.add B.mulVecLin.toContinuousLinearMap.contDiff
      exact ContDiffOn.sum fun r _ => ContDiffOn.sum fun s _ =>
        (contDiffOn_const.mul ((hh.1 r s).comp hφ_cd.contDiffOn hsub)).mul contDiffOn_const
    · have hp := hh.2 (y₀ + B *ᵥ z) (hsub hz)
      exact hp.conjTranspose_mul_mul_same (fun v w hvw => by
        have := congrArg (B⁻¹ *ᵥ ·) hvw
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBdet] using this)
  have hrd_eq : ∀ y ∈ V, raisedDensity h eta y =
      (|B.det|⁻¹) • pullMatrixCLM Bᵀ (raisedDensity h' eta' (ψ y)) := by
    intro y hy
    have hpos : 0 < (h y).det := (hh.2 y (hV_sub hy)).det_pos
    have hdet' : (h' (ψ y)).det = B.det ^ 2 * (h y).det := by
      simp only [h', hφψ y, Matrix.det_mul, Matrix.det_transpose]; ring
    have hsqrt' : Real.sqrt (h y).det = |B.det|⁻¹ * Real.sqrt (h' (ψ y)).det := by
      rw [hdet', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        inv_mul_cancel_left₀ (abs_ne_zero.mpr hBdet.ne_zero)]
    have hBt_det : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact hBdet
    have hmat : B⁻¹ * (h y)⁻¹ = (h' (ψ y))⁻¹ * Bᵀ := by
      have hinv' : (h' (ψ y))⁻¹ = B⁻¹ * (h y)⁻¹ * (Bᵀ)⁻¹ := by
        simp only [h', hφψ y]
        rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
      rw [hinv', Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBt_det,
        Matrix.mul_one]
    ext v
    change Real.sqrt (h y).det * eta' (ψ y) (fun r => B⁻¹ *ᵥ ((h y)⁻¹ *ᵥ v r)) =
      |B.det|⁻¹ * (Real.sqrt (h' (ψ y)).det *
        eta' (ψ y) (fun r => (h' (ψ y))⁻¹ *ᵥ (Bᵀ *ᵥ v r)))
    rw [hsqrt', mul_assoc]
    congr 2; exact congrArg (eta' (ψ y)) (funext fun r => funext fun j => by
      simpa [Matrix.mulVec_mulVec] using congrArg (fun M => (M *ᵥ v r) j) hmat)
  have hψ_fd : ∀ w, HasFDerivAt ψ LBinv w := fun w => by
    have hsub' : HasFDerivAt (fun u : Coord n => u - y₀) (ContinuousLinearMap.id ℝ _) w := by
      exact ((hasFDerivAt_id (𝕜 := ℝ) w).sub (hasFDerivAt_const (𝕜 :=
        ℝ) y₀ w)).congr_fderiv (sub_zero _)
    exact ((LBinv.hasFDerivAt (x := w -
      y₀)).comp w hsub').congr_fderiv (ContinuousLinearMap.comp_id LBinv)
  intro y hy vs
  have hev : raisedDensity h eta =ᶠ[nhds y]
      fun w => (|B.det|⁻¹) • pullMatrixCLM Bᵀ (raisedDensity h' eta' (ψ w)) :=
    Filter.eventually_of_mem (hV_open.mem_nhds hy) fun w hw => hrd_eq w hw
  have hd' : DifferentiableAt ℝ (raisedDensity h' eta') (ψ y) :=
    ((contDiffOn_raisedDensity hh' heta').contDiffAt (hV'.mem_nhds hy)).differentiableAt (by simp :
      (∞ : WithTop ℕ∞) ≠ 0)
  have hfd : ∀ i : Fin n,
      (fderiv ℝ (raisedDensity h eta) y (eVec i)) (Fin.cons (eVec i) vs) =
        |B.det|⁻¹ * (fderiv ℝ (raisedDensity h' eta') (ψ y) (LBinv (eVec i)))
          (Fin.cons (LBt (eVec i)) (fun r => LBt (vs r))) := by
    intro i
    rw [hev.fderiv_eq]
    have hd2 : HasFDerivAt (fun w => (|B.det|⁻¹) • pullMatrixCLM Bᵀ (raisedDensity h' eta' (ψ w)))
        ((|B.det|⁻¹) • (((pullMatrixCLM Bᵀ).comp (fderiv ℝ (raisedDensity h' eta') (ψ y))).comp
          LBinv)) y :=
      (((pullMatrixCLM Bᵀ).hasFDerivAt.comp (ψ y) hd'.hasFDerivAt).comp y
        (hψ_fd y)).const_smul (|B.det|⁻¹)
    rw [hd2.fderiv]
    change |B.det|⁻¹ * (fderiv ℝ (raisedDensity h' eta') (ψ y) (LBinv (eVec i)))
        (LBt ∘ Fin.cons (eVec i) vs) = _
    congr 2; ext r j; refine Fin.cases ?_ ?_ r <;> simp
  change ∑ i : Fin n, (fderiv ℝ (raisedDensity h eta) y (eVec i)) (Fin.cons (eVec i) vs) = 0
  simp_rw [hfd, ← Finset.mul_sum]
  suffices h0 : (∑ i : Fin n,
      (fderiv ℝ (raisedDensity h' eta') (ψ y) (LBinv (eVec i)))
        (Fin.cons (LBt (eVec i)) (fun r => LBt (vs r)))) = 0 by rw [h0, mul_zero]
  let D := fderiv ℝ (raisedDensity h' eta') (ψ y)
  have hexp : ∀ i : Fin n,
      (D (LBinv (eVec i))) (Fin.cons (LBt (eVec i)) (fun r => LBt (vs r))) =
        ∑ a : Fin n, ∑ b : Fin n, (B⁻¹ a i * B i b) *
          (D (eVec a)) (Fin.cons (eVec b) (fun r => LBt (vs r))) := by
    intro i
    have h1 : LBinv (eVec i) = ∑ a : Fin n, B⁻¹ a i • eVec a := by
      rw [coord_expand (LBinv (eVec i))]
      exact Finset.sum_congr rfl fun a _ => by
        simp [LBinv, eVec]
    have h2 : LBt (eVec i) = ∑ b : Fin n, B i b • eVec b := by
      rw [coord_expand (LBt (eVec i))]
      exact Finset.sum_congr rfl fun b _ => by
        simp [LBt, eVec]
    rw [h1, map_sum, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, h2]
    let w0 : Fin (q + 1) → Coord n := Fin.cons 0 (fun r => LBt (vs r))
    have hc : ∀ u : Coord n, Fin.cons u (fun r => LBt (vs r)) = Function.update w0 0 u :=
      fun u => by ext r j; refine Fin.cases ?_ ?_ r <;> simp [w0]
    rw [hc]
    change (B⁻¹ a i) * (D (eVec a)).toAlternatingMap (Function.update w0 0 (∑ b : Fin n,
      B i b • eVec b)) = _
    rw [(D (eVec a)).toAlternatingMap.map_update_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [(D (eVec a)).toAlternatingMap.map_update_smul, smul_eq_mul]
    change B⁻¹ a i * (B i b * (D (eVec a)) (Function.update w0 0 (eVec b))) = _
    rw [← hc (eVec b)]; ring
  have hsum_exp : (∑ i : Fin n, (D (LBinv (eVec i))) (Fin.cons (LBt (eVec i)) (fun r =>
    LBt (vs r)))) =
      ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, (B⁻¹ a i * B i b) *
        (D (eVec a)) (Fin.cons (eVec b) (fun r => LBt (vs r))) :=
    Finset.sum_congr rfl fun i _ => hexp i
  rw [hsum_exp, Finset.sum_comm]
  have hswap : (∑ a : Fin n, ∑ i : Fin n, ∑ b : Fin n, (B⁻¹ a i * B i b) *
      (D (eVec a)) (Fin.cons (eVec b) (fun r => LBt (vs r)))) =
      ∑ a : Fin n, ∑ b : Fin n, (B⁻¹ * B) a b *
        (D (eVec a)) (Fin.cons (eVec b) (fun r => LBt (vs r))) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, Matrix.mul_apply]
  rw [hswap, Matrix.nonsing_inv_mul _ hBdet]
  have hdiag : ∀ a : Fin n, (∑ b : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) a b *
      (D (eVec a)) (Fin.cons (eVec b) (fun r => LBt (vs r)))) =
      (D (eVec a)) (Fin.cons (eVec a) (fun r => LBt (vs r))) := fun a => by
    simp [Matrix.one_apply]
  simp_rw [hdiag]
  exact hcocl' (ψ y) hy (fun r => LBt (vs r))

/-! ## Section 4: SVD dichotomy and Piola conformal/homothetic invariance -/

/-- Test linear harmonic `(q+1)`-form `(z_a dz_a - z_b dz_b) ∧ dz_{js 0} ∧ ⋯ ∧ dz_{js (q-1)}`. -/
private noncomputable def linHarmForm {n q : ℕ} (a b : Fin n) (js : Fin q → Fin n)
    (z : Coord n) : Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  z a • elemAlt (Fin.cons a js) - z b • elemAlt (Fin.cons b js)

private lemma linHarmForm_closed {n q : ℕ} (a b : Fin n) (js : Fin q → Fin n) (z : Coord n) :
    extDeriv (linHarmForm a b js) z = 0 := by
  have hterm : ∀ c : Fin n,
      extDeriv (fun y : Coord n => y c • elemAlt (Fin.cons c js)) z = 0 := by
    intro c
    let u : Form n q := fun y => ((2 : ℝ)⁻¹ * (y c) ^ 2) • elemAlt js
    have hu : ContDiff ℝ ∞ u :=
      (contDiff_const.mul (((ContinuousLinearMap.proj (R :=
        ℝ) c : Coord n →L[ℝ] ℝ).contDiff).pow 2)).smul
        contDiff_const
    have hdu : extDeriv u = fun y : Coord n => y c • elemAlt (Fin.cons c js) := by
      funext y; refine alt_ext_eVec fun I => ?_
      rw [extDeriv_apply (hu.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))]
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, elemAlt_apply]
      have hfd : ∀ r : Fin (q + 1),
          fderiv ℝ (fun w : Coord n =>
            (2 : ℝ)⁻¹ * w c ^ 2 *
              Matrix.det (Matrix.of fun s t : Fin q => (r.removeNth fun m => eVec (I m)) s (js t)))
            y (eVec (I r)) =
          y c * eVec (I r) c *
            Matrix.det (Matrix.of fun s t : Fin q => eVec (r.removeNth I s) (js t)) := by
        intro r
        have hpr : HasFDerivAt (fun w : Coord n => w c)
            (ContinuousLinearMap.proj (R := ℝ) c : Coord n →L[ℝ] ℝ) y :=
          (ContinuousLinearMap.proj (R := ℝ) c : Coord n →L[ℝ] ℝ).hasFDerivAt
        have hsq : HasFDerivAt (fun w : Coord n => (2 : ℝ)⁻¹ * w c ^ 2 *
          Matrix.det (Matrix.of fun s t : Fin q => (r.removeNth fun m =>
          eVec (I m)) s (js t))) _ y :=
          ((hpr.pow 2).const_mul (2 : ℝ)⁻¹).mul_const _
        change (fderiv ℝ (fun w : Coord n => (2 : ℝ)⁻¹ * w c ^ 2 *
          Matrix.det (Matrix.of fun s t : Fin q => (r.removeNth fun m =>
          eVec (I m)) s (js t))) y) (eVec (I r)) = _
        rw [hsq.fderiv]
        have hrem : ∀ s t : Fin q,
            (r.removeNth fun m => eVec (I m)) s (js t) = eVec (r.removeNth I s) (js t) :=
          fun s t => by simp [Fin.removeNth]
        have hm : (Matrix.of fun s t : Fin q => (r.removeNth fun m => eVec (I m)) s (js t)) =
          Matrix.of fun s t : Fin q => eVec (r.removeNth I s) (js t) := by ext s t; exact hrem s t
        rw [hm]
        change (Matrix.det (Matrix.of fun s t : Fin q => eVec (r.removeNth I s) (js t))) *
          ((2 : ℝ)⁻¹ * ((2 • y c ^ 1) * eVec (I r) c)) = _
        rw [two_nsmul]; ring
      have hse : ∀ r : Fin (q + 1), (-1) ^ r.val • fderiv ℝ (fun x : Coord n =>
        u x (r.removeNth fun m => eVec (I m))) y (eVec (I r)) = (-1) ^ r.val * (y c *
        eVec (I r) c * Matrix.det (Matrix.of fun s t : Fin q => eVec (r.removeNth I s) (js t))) :=
        fun r => by rw [zsmul_eq_mul]; change (((-1 : ℤ) ^ r.val : ℤ) : ℝ) * (fderiv ℝ (fun w =>
        (2 : ℝ)⁻¹ * w c ^ 2 * Matrix.det (Matrix.of fun s t : Fin q => (r.removeNth fun m =>
        eVec (I m)) s (js t))) y) (eVec (I r)) = _; rw [hfd r]; push_cast; rfl
      simp_rw [hse]
      rw [Matrix.det_succ_column_zero]
      simp only [Fin.cons_zero, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hrem : (Matrix.of fun s t : Fin q => eVec (r.removeNth I s) (js t)) =
          (Matrix.of fun s r : Fin (q + 1) => eVec (I s) ((Fin.cons c js : Fin (q + 1) →
            Fin n) r)).submatrix r.succAbove Fin.succ := by
        ext s t; rfl
      rw [hrem]; ring
    rw [← hdu]
    have h0 := extDerivWithin_extDerivWithin_apply (s := Set.univ) (x := z)
      hu.contDiffAt.contDiffWithinAt (by
        simp only [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top)
      uniqueDiffOn_univ (by simp) (mem_univ z)
    simpa using h0
  have hd1 : DifferentiableAt ℝ (fun y : Coord n => y a • elemAlt (Fin.cons a js)) z :=
    ((ContinuousLinearMap.proj (R := ℝ) a : Coord n →L[ℝ] ℝ).differentiableAt).smul_const _
  have hd2 : DifferentiableAt ℝ (fun y : Coord n => y b • elemAlt (Fin.cons b js)) z :=
    ((ContinuousLinearMap.proj (R := ℝ) b : Coord n →L[ℝ] ℝ).differentiableAt).smul_const _
  have hneg : extDeriv (fun y : Coord n => -(y b • elemAlt (Fin.cons b js))) z =
      -extDeriv (fun y : Coord n => y b • elemAlt (Fin.cons b js)) z := by
    ext v
    have hd2n : DifferentiableAt ℝ (fun y : Coord n => -(y b • elemAlt (Fin.cons b js))) z :=
      hd2.neg
    rw [extDeriv_apply hd2n, ContinuousAlternatingMap.neg_apply, extDeriv_apply hd2,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (-1) ^ r.val • fderiv ℝ (-(fun x : Coord n =>
      (x b • elemAlt (Fin.cons b js)) (r.removeNth v))) z (v r) = _
    rw [fderiv_neg]; simp
  have hlh : linHarmForm a b js = (fun y => y a • elemAlt (Fin.cons a js)) +
      (fun y => -(y b • elemAlt (Fin.cons b js))) := by
    funext y; simp [linHarmForm, sub_eq_add_neg]
  have hd2n : DifferentiableAt ℝ (fun y : Coord n => -(y b • elemAlt (Fin.cons b js))) z := hd2.neg
  rw [hlh, extDeriv_add hd1 hd2n, hneg, hterm a, hterm b]; simp

private lemma svd_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (U W : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ),
      Uᵀ * U = 1 ∧ Wᵀ * W = 1 ∧ (∀ i, 0 ≤ s i) ∧
      M = U * Matrix.diagonal s * Wᵀ := by
  have hherm : (Mᵀ * M).IsHermitian := by
    change (Mᵀ * M)ᵀ = Mᵀ * M; simp [Matrix.transpose_mul]
  let W : Matrix (Fin n) (Fin n) ℝ := (hherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hW_orth : Wᵀ * W = 1 := by
    simpa [W, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self hherm.eigenvectorUnitary)
  have hW_orth' : W * Wᵀ = 1 := mul_eq_one_comm.mpr hW_orth
  let ev := hherm.eigenvalues
  have hspec : Wᵀ * (Mᵀ * M) * W = Matrix.diagonal ev := by
    have hs : Mᵀ * M = W * Matrix.diagonal ev * Wᵀ := by
      simpa [W, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hherm.spectral_theorem
    calc Wᵀ * (Mᵀ * M) * W = (Wᵀ * W) * Matrix.diagonal ev * (Wᵀ * W) := by
          rw [hs]; simp [Matrix.mul_assoc]
      _ = Matrix.diagonal ev := by simp [hW_orth]
  have hev_nn : ∀ i : Fin n, 0 ≤ ev i := fun i => by
    have h1 : ev i = dotProduct (M *ᵥ (W *ᵥ eVec i)) (M *ᵥ (W *ᵥ eVec i)) := by
      have := congrFun (congrFun hspec i) i
      simp only [Matrix.diagonal_apply_eq] at this
      rw [← this]
      have htr : Wᵀ * (Mᵀ * M) * W = (M * W)ᵀ * (M * W) := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [htr, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm : (M * W) j i = (M *ᵥ (W *ᵥ eVec i)) j := by
        have := congrFun (Matrix.mulVec_mulVec (eVec i) M W) j
        rw [this]; simp [Matrix.mulVec, dotProduct, eVec, Pi.single_apply]
      rw [Matrix.transpose_apply, hm]
    rw [h1]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  let s : Fin n → ℝ := fun i => Real.sqrt (ev i)
  have hs_nn : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  -- Build orthonormal columns `U_i` in `EuclideanSpace ℝ (Fin n)` extending `{s_i⁻¹ • M W e_i |
  -- s_i > 0}`.
  let toE := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let col : Fin n → EuclideanSpace ℝ (Fin n) := fun i => toE ((M * W) *ᵥ eVec i)
  have hcol_inner : ∀ i j : Fin n,
      inner ℝ (col i) (col j) = if i = j then ev i else 0 := by
    intro i j
    have h1 := congrFun (congrFun hspec i) j
    rw [Matrix.diagonal_apply] at h1
    rw [← h1, EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct ((M * W) *ᵥ eVec j) ((M * W) *ᵥ eVec i) =
      (Wᵀ * (Mᵀ * M) * W) i j
    have htr : Wᵀ * (Mᵀ * M) * W = (M * W)ᵀ * (M * W) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, eVec,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  let P : Set (Fin n) := {i : Fin n | 0 < s i}
  let vAll : Fin n → EuclideanSpace ℝ (Fin n) := fun i => (s i)⁻¹ • col i
  have hvP_on : Orthonormal ℝ (P.domRestrict vAll) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [Set.domRestrict_apply, vAll, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hcol_inner,
      Subtype.ext_iff]
    by_cases hij : i.1 = j.1
    · rw [if_pos hij, if_pos hij, ← hij]
      have hsi : 0 < s i.1 := i.2
      have hsq : s i.1 ^ 2 = ev i.1 := Real.sq_sqrt (hev_nn i.1)
      rw [← hsq]; field_simp
    · simp [hij]
  obtain ⟨b, hb⟩ := hvP_on.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin n) (by simp)
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i => (b i).ofLp a
  have hU_orth : Uᵀ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [U, dotProduct, mul_comm] using this
  refine ⟨U, W, s, hU_orth, hW_orth, hs_nn, ?_⟩
  have hMW : M * W = U * Matrix.diagonal s := by
    ext a i
    have hUcol : (U * Matrix.diagonal s) a i = s i * (b i).ofLp a := by
      simp [U, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
    rw [hUcol]
    by_cases hi : 0 < s i
    · have hiP : i ∈ P := hi
      have hbi : b i = (s i)⁻¹ • col i := hb i hiP
      rw [hbi]
      simp only [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hi.ne', one_mul]
      simp [col, toE, eVec]
    · have hs0 : s i = 0 := le_antisymm (not_lt.mp hi) (hs_nn i)
      have hev0 : ev i = 0 := by
        have := Real.sq_sqrt (hev_nn i); rw [show Real.sqrt (ev i) = 0 from hs0] at this
        linarith
      have hnorm0 : inner ℝ (col i) (col i) = 0 := by rw [hcol_inner, if_pos rfl, hev0]
      have hcol0 : col i = 0 := inner_self_eq_zero.mp hnorm0
      have : ((M * W) *ᵥ eVec i) a = 0 := congrFun (congrArg WithLp.ofLp hcol0) a
      rw [hs0, zero_mul]
      exact (by simpa [Matrix.mulVec, dotProduct, eVec, Pi.single_apply] using this : (M * W) a i =
        0)
  calc M = M * (W * Wᵀ) := by rw [hW_orth', Matrix.mul_one]
    _ = (M * W) * Wᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = U * Matrix.diagonal s * Wᵀ := by rw [hMW]

/-- Jacobi derivative of `Matrix.det` and derivative of `Matrix.inv`. -/
private lemma hasFDerivAt_matrix_det {n : ℕ} {M : Coord n → Matrix (Fin n) (Fin n) ℝ}
    {M' : Fin n → Fin n → Coord n →L[ℝ] ℝ} {x : Coord n}
    (hM : ∀ a b, HasFDerivAt (fun y => M y a b) (M' a b) x)
    (hunit : IsUnit (M x).det) :
    HasFDerivAt (fun y => (M y).det)
      ((M x).det • ∑ a : Fin n, ∑ b : Fin n, ((M x)⁻¹ b a) • M' a b) x := by
  have heq : (fun y => (M y).det) = fun y =>
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ b : Fin n, M y (σ b) b := by
    ext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      HasFDerivAt (fun y => ∏ b : Fin n, M y (σ b) b)
        (∑ b : Fin n, (∏ c ∈ Finset.univ.erase b, M x (σ c) c) • M' (σ b) b) x :=
    fun σ => HasFDerivAt.finsetProd (fun b _ => hM (σ b) b)
  have hsum : HasFDerivAt (fun y => (M y).det)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        ∑ b : Fin n, (∏ c ∈ Finset.univ.erase b, M x (σ c) c) • M' (σ b) b) x := by
    rw [heq]
    exact HasFDerivAt.fun_sum fun σ _ => (hprod σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  refine hsum.congr_fderiv ?_
  ext v
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  have hcof : ∀ a b : Fin n, (M x).det * (M x)⁻¹ b a = (M x).adjugate b a := by
    intro a b
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      mul_inv_cancel_left₀ hunit.ne_zero]
  simp_rw [← mul_assoc, hcof]
  have hadj_exp : ∀ a b : Fin n, (M x).adjugate b a =
      ∑ σ : Equiv.Perm (Fin n), if σ b = a then
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ c ∈ Finset.univ.erase b, M x (σ c) c else 0 := by
    intro a b
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
    have hrest : (∏ c ∈ Finset.univ.erase b,
        Matrix.updateRow (M x) a (Pi.single b 1) (σ c) c) =
        if σ b = a then ∏ c ∈ Finset.univ.erase b, M x (σ c) c else
          Matrix.updateRow (M x) a (Pi.single b 1) (σ b) b * 0 := by
      by_cases h : σ b = a
      · rw [if_pos h]
        refine Finset.prod_congr rfl fun c hc => ?_
        have hcb : c ≠ b := Finset.ne_of_mem_erase hc
        have hne : σ c ≠ a := fun hca => hcb (σ.injective (hca.trans h.symm))
        rw [Matrix.updateRow_ne hne]
      · rw [if_neg h, mul_zero]
        by_cases h0 : ∃ c ∈ Finset.univ.erase b, σ c = a
        · obtain ⟨c, hc, hca⟩ := h0
          refine Finset.prod_eq_zero hc ?_
          rw [hca, Matrix.updateRow_self, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hc)]
        · exfalso; apply h0
          exact ⟨σ.symm a, Finset.mem_erase.mpr
            ⟨fun hs => h (by rw [← hs, Equiv.apply_symm_apply]), Finset.mem_univ _⟩,
            Equiv.apply_symm_apply σ a⟩
    by_cases h : σ b = a
    · rw [if_pos h, hrest, if_pos h, h, Matrix.updateRow_self, Pi.single_eq_same, one_mul,
        Units.smul_def, zsmul_eq_mul]
    · rw [if_neg h, Units.smul_def, zsmul_eq_mul]
      have : Matrix.updateRow (M x) a (Pi.single b 1) (σ b) b *
          (∏ c ∈ Finset.univ.erase b, Matrix.updateRow (M x) a (Pi.single b 1) (σ c) c) = 0 := by
        rw [hrest, if_neg h]; ring
      rw [this, mul_zero]
  simp_rw [hadj_exp, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext b; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (σ b)]
  · simp [mul_assoc]
  · intro a _ ha; simp [ha.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hasFDerivAt_matrix_inv {n : ℕ} {M : Coord n → Matrix (Fin n) (Fin n) ℝ}
    {M' : Fin n → Fin n → Coord n →L[ℝ] ℝ} {x : Coord n}
    (hM : ∀ a b, HasFDerivAt (fun y => M y a b) (M' a b) x)
    (hunit : IsUnit (M x).det) (i j : Fin n) :
    HasFDerivAt (fun y => (M y)⁻¹ i j)
      (-(∑ a : Fin n, ∑ b : Fin n, ((M x)⁻¹ i a * (M x)⁻¹ b j) • M' a b)) x := by
  have hcont_det : ContinuousAt (fun y => (M y).det) x :=
    (hasFDerivAt_matrix_det hM hunit).continuousAt
  have hev_unit : ∀ᶠ y in nhds x, IsUnit (M y).det :=
    (hcont_det.eventually_ne hunit.ne_zero).mono fun y hy => isUnit_iff_ne_zero.mpr hy
  have hinv_diff : ∀ p q : Fin n, DifferentiableAt ℝ (fun y => (M y)⁻¹ p q) x := by
    intro p q
    have hadj : DifferentiableAt ℝ (fun y => (M y).adjugate p q) x := by
      have heq : (fun y => (M y).adjugate p q) = fun y =>
          ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ c : Fin n, Matrix.updateRow (M y) q (Pi.single p 1) (σ c) c := by
        ext y; simp [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [heq]
      refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_mul ?_ _
      have hpr : ∀ S : Finset (Fin n), (∀ c ∈ S, DifferentiableAt ℝ (fun y : Coord n =>
        Matrix.updateRow (M y) q (Pi.single p 1) (σ c) c) x) →
        DifferentiableAt ℝ (fun y : Coord n => ∏ c ∈ S,
        Matrix.updateRow (M y) q (Pi.single p 1) (σ c) c) x := fun S =>
        Finset.induction_on S (fun _ => by simp) (fun a t hat ih ht => by
          simp_rw [Finset.prod_insert hat]
          exact (ht a (Finset.mem_insert_self a t)).mul
            (ih fun c hc => ht c (Finset.mem_insert_of_mem hc)))
      refine hpr Finset.univ fun c _ => ?_
      by_cases hcq : σ c = q
      · have hfn_c : (fun y => Matrix.updateRow (M y) q (Pi.single p 1) (σ c) c) =
            fun _ => (Pi.single p (1 : ℝ) : Coord n) c := by
          ext y; rw [hcq, Matrix.updateRow_self]
        rw [hfn_c]; exact differentiableAt_const _
      · have hfn_c : (fun y => Matrix.updateRow (M y) q (Pi.single p 1) (σ c) c) =
            fun y => M y (σ c) c := by
          ext y; rw [Matrix.updateRow_ne hcq]
        rw [hfn_c]; exact (hM (σ c) c).differentiableAt
    have hfn : (fun y => (M y)⁻¹ p q) = fun y => ((M y).det)⁻¹ * (M y).adjugate p q := by
      ext y; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hfn]
    exact ((hasFDerivAt_matrix_det hM hunit).differentiableAt.inv hunit.ne_zero).mul hadj
  refine (hinv_diff i j).hasFDerivAt.congr_fderiv ?_
  have hprod_id : ∀ a : Fin n,
      fderiv ℝ (fun y => ∑ b : Fin n, M y a b * (M y)⁻¹ b j) x = 0 := by
    intro a
    have hev : (fun y => ∑ b : Fin n, M y a b * (M y)⁻¹ b j) =ᶠ[nhds x]
        fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) a j :=
      hev_unit.mono fun y hy => by
        change (M y * (M y)⁻¹) a j = _; rw [Matrix.mul_nonsing_inv _ hy]
    rw [hev.fderiv_eq]; exact fderiv_const_apply _
  have hprod_fd : ∀ a : Fin n,
      (∑ b : Fin n, (M x)⁻¹ b j • M' a b) +
        (∑ b : Fin n, M x a b • fderiv ℝ (fun y => (M y)⁻¹ b j) x) = 0 := by
    intro a
    have hd : HasFDerivAt (fun y => ∑ b : Fin n, M y a b * (M y)⁻¹ b j)
        (∑ b : Fin n, ((M x)⁻¹ b j • M' a b +
          M x a b • fderiv ℝ (fun y => (M y)⁻¹ b j) x)) x :=
      HasFDerivAt.fun_sum fun b _ => by
        have hm := (hM a b).mul (hinv_diff b j).hasFDerivAt
        refine hm.congr_fderiv ?_
        ext u; simp [smul_eq_mul]; ring
    rw [← Finset.sum_add_distrib, ← hd.fderiv, hprod_id a]
  ext v
  have hcomb : ∑ a : Fin n, (M x)⁻¹ i a *
      ((∑ b : Fin n, (M x)⁻¹ b j * M' a b v) +
        (∑ b : Fin n, M x a b * fderiv ℝ (fun y => (M y)⁻¹ b j) x v)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have := congrArg (fun L => L v) (hprod_fd a)
    simp only [_root_.add_apply, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, _root_.zero_apply] at this
    rw [this, mul_zero]
  have hpart2 : (∑ a : Fin n, (M x)⁻¹ i a *
      ∑ b : Fin n, M x a b * fderiv ℝ (fun y => (M y)⁻¹ b j) x v) =
      fderiv ℝ (fun y => (M y)⁻¹ i j) x v := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have : ∀ b : Fin n, (∑ a : Fin n, (M x)⁻¹ i a * M x a b *
        fderiv ℝ (fun y => (M y)⁻¹ b j) x v) =
        ((M x)⁻¹ * M x) i b * fderiv ℝ (fun y => (M y)⁻¹ b j) x v := fun b => by
      rw [← Finset.sum_mul, Matrix.mul_apply]
    simp_rw [this, Matrix.nonsing_inv_mul _ hunit, Matrix.one_apply]
    simp
  simp_rw [mul_add] at hcomb
  rw [Finset.sum_add_distrib, hpart2] at hcomb
  have hgoal : -(∑ a : Fin n, ∑ b : Fin n, ((M x)⁻¹ i a * (M x)⁻¹ b j) * M' a b v) =
      -(∑ a : Fin n, (M x)⁻¹ i a * ∑ b : Fin n, (M x)⁻¹ b j * M' a b v) := by
    simp [Finset.mul_sum, mul_assoc]
  simp only [_root_.neg_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  linarith

/-- Piola divergence identity for any smooth local diffeomorphism `f` and smooth `(q+1)`-form `F`:
`divForm (x ↦ det(df x) • pullMatrixCLM ((df x)⁻¹ᵀ) (F (f x))) x₀ vs =
  det(df x₀) * divForm F (f x₀) (fun r => ((df x₀)⁻¹ᵀ) *ᵥ vs r)`. -/
private noncomputable def jacMat {n : ℕ} (f : Coord n → Coord n) (x : Coord n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a i => fderiv ℝ f x (eVec i) a

private lemma jacMat_mulVec {n : ℕ} (f : Coord n → Coord n) (x v : Coord n) :
    jacMat f x *ᵥ v = fderiv ℝ f x v := by
  conv_rhs => rw [coord_expand v]
  rw [map_sum]
  ext a
  simp [jacMat, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma piola_div_identity {n q : ℕ} {f : Coord n → Coord n} {S U : Set (Coord n)}
    (hS : IsOpen S) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f S)
    {F : Form n (q + 1)} (hF : ContDiffOn ℝ ∞ F U)
    {x₀ : Coord n} (hx₀ : x₀ ∈ S ∩ f ⁻¹' U) (hdet : IsUnit (jacMat f x₀).det)
    (vs : Fin q → Coord n) :
    let PiF : Form n (q + 1) := fun x =>
      (jacMat f x).det • pullMatrixCLM (jacMat f x)⁻¹ᵀ (F (f x))
    divForm PiF x₀ vs =
      (jacMat f x₀).det * divForm F (f x₀) (fun r => (jacMat f x₀)⁻¹ᵀ *ᵥ vs r) := by
  intro PiF
  have hf_at : ContDiffAt ℝ ∞ f x₀ := hf.contDiffAt (hS.mem_nhds hx₀.1)
  have hF_at : ContDiffAt ℝ ∞ F (f x₀) := hF.contDiffAt (hU.mem_nhds hx₀.2)
  let A : Coord n → Matrix (Fin n) (Fin n) ℝ := jacMat f
  have hA_cd : ∀ a j, ContDiffAt ℝ ∞ (fun x => A x a j) x₀ := fun a j => by
    let ev : (Coord n →L[ℝ] Coord n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R :=
        ℝ) a : Coord n →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ (Coord n) (eVec j))
    exact (ev.contDiff.contDiffAt (x := fderiv ℝ f x₀)).comp x₀
      (hf_at.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))
  have hA_fd : ∀ a j, HasFDerivAt (fun x => A x a j)
      (fderiv ℝ (fun x => A x a j) x₀) x₀ := fun a j =>
    (hA_cd a j).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) |>.hasFDerivAt
  have hA_sym : ∀ a i j : Fin n,
      fderiv ℝ (fun x => A x a j) x₀ (eVec i) =
        fderiv ℝ (fun x => A x a i) x₀ (eVec j) := by
    intro a i j
    have hfa : ContDiffAt ℝ ∞ (fun x => f x a) x₀ :=
      ((ContinuousLinearMap.proj (R := ℝ) a : Coord n →L[ℝ] ℝ).contDiff.contDiffAt (x :=
        f x₀)).comp x₀ hf_at
    have heq : ∀ l : Fin n, (fun x => A x a l) =ᶠ[nhds x₀] pDeriv l (fun x => f x a) := by
      intro l
      filter_upwards [hS.mem_nhds hx₀.1] with x hx
      have hd : DifferentiableAt ℝ f x :=
        ((hf.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      let pa : Coord n →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
      change fderiv ℝ f x (eVec l) a = fderiv ℝ (pa ∘ f) x (eVec l)
      rw [(pa.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]; rfl
    change pDeriv i (fun x => A x a j) x₀ = pDeriv j (fun x => A x a i) x₀
    unfold pDeriv
    rw [(heq j).fderiv_eq, (heq i).fderiv_eq]
    exact pDeriv_comm_at i j hfa
  have hdet_fd := hasFDerivAt_matrix_det hA_fd hdet
  have hinv_fd := fun l c => hasFDerivAt_matrix_inv hA_fd hdet l c
  let A0 := A x₀
  let F0 := F (f x₀)
  let dF0 := fderiv ℝ F (f x₀)
  let dA : Fin n → Fin n → Fin n → ℝ := fun a j i => fderiv ℝ (fun x => A x a j) x₀ (eVec i)
  have hdA_sym : ∀ a i j, dA a j i = dA a i j := hA_sym
  -- Compute each summand `(fderiv ℝ PiF x₀ (eVec i)) (Fin.cons (eVec i) vs)` via scalar evaluation.
  have hPiF_diff : DifferentiableAt ℝ PiF x₀ := by
    have hcomp_diff : ∀ M : Fin (q + 1) → Fin n,
        DifferentiableAt ℝ (fun x => PiF x (fun r => eVec (M r))) x₀ := fun M => by
      have hexp : (fun x => PiF x (fun r => eVec (M r))) = fun x =>
          (A x).det * ∑ L : Fin (q + 1) → Fin n,
            (∏ r : Fin (q + 1), (A x)⁻¹ (M r) (L r)) *
              F (f x) (fun r => eVec (L r)) := funext fun x => by
        change (A x).det * F (f x) (fun r => (A x)⁻¹ᵀ *ᵥ eVec (M r)) = _
        rw [alt_expand (F (f x))]
        congr 1; refine Finset.sum_congr rfl fun L _ => ?_
        congr 1; refine Finset.prod_congr rfl fun r _ => ?_
        simp [Matrix.mulVec, dotProduct, eVec, Pi.single_apply]
      rw [hexp]
      have hprL : ∀ L : Fin (q + 1) → Fin n, ∀ S : Finset (Fin (q + 1)),
          DifferentiableAt ℝ (fun y : Coord n => ∏ r ∈ S, (A y)⁻¹ (M r) (L r)) x₀ := fun L S =>
        Finset.induction_on S (by simp) fun a t hat ih => by
          simp_rw [Finset.prod_insert hat]; exact (hinv_fd (M a) (L a)).differentiableAt.mul ih
      refine hdet_fd.differentiableAt.mul (DifferentiableAt.fun_sum fun L _ =>
        (hprL L Finset.univ).mul ?_)
      exact ((evalAltCLM _).differentiableAt.comp (f x₀)
        (hF_at.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))).comp x₀ (hf_at.differentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    have hPiF_eq : PiF = fun x => ((Nat.factorial (q + 1) : ℝ)⁻¹) •
        ∑ M : Fin (q + 1) → Fin n, (PiF x (fun r => eVec (M r))) • elemAlt M :=
      funext fun x => alt_eq_formOfSkew PiF x
    rw [hPiF_eq]
    exact (DifferentiableAt.fun_sum (u := Finset.univ) fun M _ =>
      (hcomp_diff M).smul_const (elemAlt M)).const_smul ((Nat.factorial (q + 1) : ℝ)⁻¹)
  let w : Fin n → Fin (q + 1) → Coord n := fun i => Fin.cons (eVec i) vs
  let Bv : Fin n → Fin (q + 1) → Coord n := fun i r => A0⁻¹ᵀ *ᵥ w i r
  have hterm : ∀ i : Fin n,
      (fderiv ℝ PiF x₀ (eVec i)) (w i) =
        (A0.det * ∑ a : Fin n, ∑ l : Fin n, A0⁻¹ l a * dA a l i) * F0 (Bv i) +
        A0.det * (dF0 (fderiv ℝ f x₀ (eVec i))) (Bv i) +
        A0.det * ∑ r : Fin (q + 1),
          F0 (Function.update (Bv i) r
            (fun c => -(∑ l : Fin n, w i r l *
              ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i))) := by
    intro i
    rw [divForm_linearmul hPiF_diff]
    have hexp : (fun x => PiF x (w i)) = fun x =>
        (A x).det * ∑ L : Fin (q + 1) → Fin n,
          (∏ r : Fin (q + 1), ∑ l : Fin n, w i r l * (A x)⁻¹ l (L r)) *
            F (f x) (fun r => eVec (L r)) := funext fun x => by
      change (A x).det * F (f x) (fun r => (A x)⁻¹ᵀ *ᵥ w i r) = _
      rw [alt_expand (F (f x))]
      congr 1; refine Finset.sum_congr rfl fun L _ => ?_
      congr 1; refine Finset.prod_congr rfl fun r _ => ?_
      simp [Matrix.mulVec, dotProduct, mul_comm]
    have hfactor_fd : ∀ (L : Fin (q + 1) → Fin n) (r : Fin (q + 1)),
        HasDerivAt (fun t : ℝ => ∑ l : Fin n, w i r l * (A (x₀ + t • eVec i))⁻¹ l (L r))
          (-(∑ l : Fin n, w i r l *
            ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j (L r) * dA a j i)) 0 := by
      intro L r
      have hline : HasDerivAt (fun t : ℝ => x₀ + t • eVec i) (eVec i) 0 := by
        simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec i)).const_add x₀
      have hs : HasDerivAt (fun t : ℝ =>
          ∑ l : Fin n, w i r l * (A (x₀ + t • eVec i))⁻¹ l (L r))
          (∑ l : Fin n, w i r l *
            (-(∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j (L r) * dA a j i))) 0 := by
        refine HasDerivAt.fun_sum fun l _ => ?_
        have hc := (hinv_fd l (L r)).comp_hasDerivAt_of_eq 0 hline (by simp)
        simpa [A0, dA, neg_apply, _root_.sum_apply,
          _root_.smul_apply, smul_eq_mul, mul_assoc] using hc.const_mul (w i r l)
      simpa [Finset.sum_neg_distrib] using hs
    have hline : HasDerivAt (fun t : ℝ => x₀ + t • eVec i) (eVec i) 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec i)).const_add x₀
    have hline0 : x₀ + (0 : ℝ) • eVec i = x₀ := by simp
    have hdet_d : HasDerivAt (fun t : ℝ => (A (x₀ + t • eVec i)).det)
        (A0.det * ∑ a : Fin n, ∑ l : Fin n, A0⁻¹ l a * dA a l i) 0 := by
      refine (hdet_fd.comp_hasDerivAt_of_eq 0 hline hline0.symm).congr_deriv ?_
      simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul]; rfl
    have hF_d : ∀ L : Fin (q + 1) → Fin n,
        HasDerivAt (fun t : ℝ => F (f (x₀ + t • eVec i)) (fun r => eVec (L r)))
          ((dF0 (fderiv ℝ f x₀ (eVec i))) (fun r => eVec (L r))) 0 := fun L => by
      have hf1 := (hf_at.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
      have hF1 := (hF_at.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
      have hc := ((evalAltCLM (fun r => eVec (L r))).hasFDerivAt.comp (f x₀) hF1).comp x₀ hf1
      exact hc.comp_hasDerivAt_of_eq 0 hline hline0.symm
    have hprod_d : ∀ L : Fin (q + 1) → Fin n,
        HasDerivAt (fun t : ℝ =>
          ∏ r : Fin (q + 1), ∑ l : Fin n, w i r l * (A (x₀ + t • eVec i))⁻¹ l (L r))
          (∑ r : Fin (q + 1), (∏ s ∈ Finset.univ.erase r, (Bv i s) (L s)) *
            (-(∑ l : Fin n, w i r l *
              ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j (L r) * dA a j i))) 0 := fun L => by
      have hp := HasDerivAt.finsetProd (u := Finset.univ)
        (fun r _ => hfactor_fd L r)
      have hval : ∀ s : Fin (q + 1),
          (∑ l : Fin n, w i s l * A0⁻¹ l (L s)) = Bv i s (L s) := fun s => by
        simp [Bv, Matrix.mulVec, dotProduct, mul_comm]
      have hp' : HasDerivAt (fun t : ℝ => ∏ r : Fin (q + 1), ∑ l : Fin n, w i r l * (A (x₀ +
        t • eVec i))⁻¹ l (L r)) _ 0 :=
        hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [Finset.prod_apply])
      refine hp'.congr_deriv ?_
      simp only [hline0]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1; exact Finset.prod_congr rfl fun s _ => hval s
    have hval_prod : ∀ L : Fin (q + 1) → Fin n,
        (∏ s : Fin (q + 1), ∑ l : Fin n, w i s l * A0⁻¹ l (L s)) =
          ∏ s : Fin (q + 1), Bv i s (L s) := fun L =>
      Finset.prod_congr rfl fun s _ => by simp [Bv, Matrix.mulVec, dotProduct, mul_comm]
    have htot_d : HasDerivAt (fun t : ℝ => PiF (x₀ + t • eVec i) (w i))
        ((A0.det * ∑ a : Fin n, ∑ l : Fin n, A0⁻¹ l a * dA a l i) * F0 (Bv i) +
          A0.det * (dF0 (fderiv ℝ f x₀ (eVec i))) (Bv i) +
          A0.det * ∑ r : Fin (q + 1),
            F0 (Function.update (Bv i) r
              (fun c => -(∑ l : Fin n, w i r l *
                ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i)))) 0 := by
      have hsum_d : HasDerivAt (fun t : ℝ => ∑ L : Fin (q + 1) → Fin n,
          (∏ r : Fin (q + 1), ∑ l : Fin n, w i r l * (A (x₀ + t • eVec i))⁻¹ l (L r)) *
            F (f (x₀ + t • eVec i)) (fun r => eVec (L r)))
          (∑ L : Fin (q + 1) → Fin n,
            ((∑ r : Fin (q + 1), (∏ s ∈ Finset.univ.erase r, Bv i s (L s)) *
              (-(∑ l : Fin n, w i r l *
                ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j (L r) * dA a j i))) *
                F0 (fun r => eVec (L r)) +
              (∏ s : Fin (q + 1), Bv i s (L s)) *
                (dF0 (fderiv ℝ f x₀ (eVec i))) (fun r => eVec (L r)))) 0 :=
        HasDerivAt.fun_sum fun L _ => by
          refine ((hprod_d L).mul (hF_d L)).congr_deriv ?_
          simp only [hline0]
          have hv : (∏ s : Fin (q + 1), ∑ l : Fin n, w i s l * (A x₀)⁻¹ l (L s)) = ∏ s,
            Bv i s (L s) := hval_prod L
          rw [hv]
      have hm : HasDerivAt (fun t : ℝ => PiF (x₀ + t • eVec i) (w i)) _ 0 :=
        (hdet_d.mul hsum_d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
          congrFun hexp (x₀ + t • eVec i))
      refine hm.congr_deriv ?_
      simp only [hline0, Finset.sum_add_distrib]
      have he1 : (∑ L : Fin (q + 1) → Fin n,
          (∏ s, ∑ l, w i s l * A0⁻¹ l (L s)) * F0 (fun r => eVec (L r))) = F0 (Bv i) := by
        simp_rw [hval_prod]; exact (alt_expand F0 (Bv i)).symm
      have he2 : (∑ L : Fin (q + 1) → Fin n,
          (∏ s, Bv i s (L s)) * (dF0 (fderiv ℝ f x₀ (eVec i))) (fun r => eVec (L r))) =
          (dF0 (fderiv ℝ f x₀ (eVec i))) (Bv i) :=
        (alt_expand _ (Bv i)).symm
      have he3 : (∑ L : Fin (q + 1) → Fin n,
          (∑ r : Fin (q + 1), (∏ s ∈ Finset.univ.erase r, Bv i s (L s)) *
            (-(∑ l : Fin n, w i r l *
              ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j (L r) * dA a j i))) *
            F0 (fun t => eVec (L t))) =
          ∑ r : Fin (q + 1), F0 (Function.update (Bv i) r
            (fun c => -(∑ l : Fin n, w i r l *
              ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i))) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [alt_expand F0]
        refine Finset.sum_congr rfl fun L _ => ?_
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self,
          mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun s hs => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
      change (A0.det * ∑ a, ∑ l, A0⁻¹ l a * dA a l i) * _ + A0.det * (_ + _) = _
      rw [he1, he2, he3]; ring
    have hpd : HasDerivAt (fun t : ℝ => PiF (x₀ + t • eVec i) (w i))
        (pDeriv i (fun x => PiF x (w i)) x₀) 0 := by
      have hd1 : DifferentiableAt ℝ (fun x => PiF x (w i)) x₀ :=
        (evalAltCLM (w i)).differentiableAt.comp x₀ hPiF_diff
      have hd1_l : HasFDerivAt (fun x => PiF x (w i))
          (fderiv ℝ (fun x => PiF x (w i)) x₀) (x₀ + (0 : ℝ) • eVec i) := by
        simpa only [hline0] using hd1.hasFDerivAt
      exact hd1_l.comp_hasDerivAt 0 hline
    exact hpd.unique htot_d
  -- Sum over `i : Fin n`: (1) Jacobi + `r = 0` slot cancel by `hdA_sym`;
  -- (2) each `r = t.succ` slot vanishes by skew-symmetry of `F0` vs symmetry of `hdA_sym`;
  -- (3) chain-rule term equals `A0.det * divForm F (f x₀) (fun t => A0⁻¹ᵀ *ᵥ vs t)`.
  unfold divForm
  simp_rw [show ∀ i : Fin n, Fin.cons (eVec i) vs = w i from fun _ => rfl, hterm,
    Fin.sum_univ_succ, Finset.sum_add_distrib, ← Finset.mul_sum]
  let rest : Fin q → Coord n := fun t => A0⁻¹ᵀ *ᵥ vs t
  have hBv_eq : ∀ i : Fin n, Bv i = Fin.cons (fun b => A0⁻¹ i b) rest := fun i => by
    ext r b; refine Fin.cases ?_ ?_ r
    · simp [Bv, w, Matrix.mulVec, dotProduct, eVec, Pi.single_apply]
    · intro t; rfl
  have hF0_lin : ∀ u : Coord n,
      F0 (Fin.cons u rest) = ∑ b : Fin n, u b * F0 (Fin.cons (eVec b) rest) := fun u => by
    let z0 : Fin (q + 1) → Coord n := Fin.cons 0 rest
    have hc : ∀ y : Coord n, Fin.cons y rest = Function.update z0 0 y := fun y => by
      ext r j; refine Fin.cases ?_ ?_ r <;> simp [z0]
    conv_lhs => rw [hc u, coord_expand u]
    change F0.toAlternatingMap (Function.update z0 0 (∑ b, u b • eVec b)) = _
    rw [F0.toAlternatingMap.map_update_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [F0.toAlternatingMap.map_update_smul, smul_eq_mul]
    change u b * F0 (Function.update z0 0 (eVec b)) = _
    rw [← hc (eVec b)]
  -- (1) Jacobi + `r = 0` cancels identically:
  have hcancel0 : (∑ i : Fin n,
      (A0.det * ∑ a : Fin n, ∑ l : Fin n, A0⁻¹ l a * dA a l i) * F0 (Bv i)) +
      A0.det * (∑ i : Fin n, F0 (Function.update (Bv i) 0
        (fun c => -(∑ l : Fin n, w i 0 l *
          ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i)))) = 0 := by
    have hr0 : ∀ i : Fin n,
        Function.update (Bv i) 0
          (fun c => -(∑ l : Fin n, w i 0 l *
            ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i)) =
        Fin.cons (fun b => -(∑ a : Fin n, ∑ l : Fin n, A0⁻¹ i a * A0⁻¹ l b * dA a l i)) rest := by
      intro i
      ext r b; refine Fin.cases ?_ ?_ r
      · simp [w, eVec, Pi.single_apply]
      · intro t; rw [Function.update_of_ne (Fin.succ_ne_zero t), hBv_eq]; rfl
    have hs1 : (∑ i : Fin n, (A0.det * ∑ a, ∑ l, A0⁻¹ l a * dA a l i) * F0 (Bv i)) =
        ∑ i : Fin n, (A0.det * ∑ a, ∑ l, A0⁻¹ l a * dA a l i) * (∑ b, A0⁻¹ i b *
          F0 (Fin.cons (eVec b) rest)) :=
      Finset.sum_congr rfl fun i _ => by rw [hBv_eq i, hF0_lin]
    have hs2 : (∑ i : Fin n, F0 (Function.update (Bv i) 0 fun c => -∑ l, w i 0 l * ∑ a, ∑ j,
      A0⁻¹ l a * A0⁻¹ j c * dA a j i)) =
        ∑ i : Fin n, ∑ b, (-(∑ a, ∑ l, A0⁻¹ i a * A0⁻¹ l b * dA a l i)) *
          F0 (Fin.cons (eVec b) rest) :=
      Finset.sum_congr rfl fun i _ => by rw [hr0 i, hF0_lin]
    rw [hs1, hs2]
    have hdiff0 : ∀ b : Fin n,
        (∑ i : Fin n, (∑ a : Fin n, ∑ l : Fin n, A0⁻¹ l a * dA a l i) * A0⁻¹ i b) +
          (∑ i : Fin n, -(∑ a : Fin n, ∑ l : Fin n, A0⁻¹ i a * A0⁻¹ l b * dA a l i)) = 0 := by
      intro b
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_neg_distrib]
      have hswap : (∑ i : Fin n, ∑ a : Fin n, ∑ l : Fin n, A0⁻¹ i a * A0⁻¹ l b * dA a l i) =
          ∑ i : Fin n, ∑ a : Fin n, ∑ l : Fin n, A0⁻¹ l a * dA a l i * A0⁻¹ i b := by
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext a; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun l _ => ?_
        rw [hdA_sym a i l]; ring
      rw [hswap, add_neg_cancel]
    have hlhs : (∑ i : Fin n,
        (A0.det * ∑ a, ∑ l, A0⁻¹ l a * dA a l i) *
          ∑ b, A0⁻¹ i b * F0 (Fin.cons (eVec b) rest)) +
        A0.det * (∑ i : Fin n, ∑ b,
          -(∑ a, ∑ l, A0⁻¹ i a * A0⁻¹ l b * dA a l i) * F0 (Fin.cons (eVec b) rest)) =
        A0.det * ∑ b : Fin n,
          ((∑ i, (∑ a, ∑ l, A0⁻¹ l a * dA a l i) * A0⁻¹ i b) +
            (∑ i, -(∑ a, ∑ l, A0⁻¹ i a * A0⁻¹ l b * dA a l i))) *
            F0 (Fin.cons (eVec b) rest) := by
      conv_rhs => rw [Finset.sum_congr rfl fun b _ => add_mul _ _ _, Finset.sum_add_distrib,
        mul_add]
      congr 1
      · trans (∑ i : Fin n, ∑ b : Fin n, A0.det * (((∑ a, ∑ l, A0⁻¹ l a * dA a l i) * A0⁻¹ i b) *
        F0 (Fin.cons (eVec b) rest)))
        · refine Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
        · rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul, Finset.mul_sum]
      · rw [Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    rw [hlhs, Finset.sum_eq_zero fun b _ => by rw [hdiff0 b, zero_mul], mul_zero]
  -- (2) Higher slots `r = t.succ` vanish by skew-symmetry of `F0` vs `hdA_sym`:
  have hcancel_succ : (∑ i : Fin n, ∑ t : Fin q,
      F0 (Function.update (Bv i) t.succ
        (fun c => -(∑ l : Fin n, w i t.succ l *
          ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i)))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    let base : Fin (q + 1) → Coord n := Fin.cons 0 rest
    have hexp_t : ∀ i : Fin n,
        F0 (Function.update (Bv i) t.succ
          (fun c => -(∑ l : Fin n, w i t.succ l *
            ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i))) =
        -(∑ l : Fin n, vs t l * ∑ a : Fin n, A0⁻¹ l a *
          ∑ j : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            (A0⁻¹ i b * A0⁻¹ j c * dA a j i) *
              F0 (Function.update (Function.update base 0 (eVec b)) t.succ (eVec c))) := by
      intro i
      let u1 : Coord n := fun b => A0⁻¹ i b
      let u2 : Coord n := fun c => -(∑ l : Fin n, vs t l *
        ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i)
      have hupd : Function.update (Bv i) t.succ
          (fun c => -(∑ l : Fin n, w i t.succ l *
            ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i)) =
          Function.update (Function.update base 0 u1) t.succ u2 := by
        ext r m
        by_cases hrt : r = t.succ
        · subst hrt; simp [u2, w]
        · rw [Function.update_of_ne hrt, Function.update_of_ne hrt, hBv_eq]
          refine Fin.cases ?_ ?_ r
          · simp [base, u1]
          · intro s; simp [base]
      rw [hupd, coord_expand u2]
      change F0.toAlternatingMap (Function.update (Function.update base 0 u1) t.succ (∑ c,
        u2 c • eVec c)) = _
      rw [F0.toAlternatingMap.map_update_sum]
      have hsc : ∀ c : Fin n,
        F0.toAlternatingMap (Function.update (Function.update base 0 u1) t.succ (u2 c • eVec c)) =
          u2 c * F0 (Function.update (Function.update base 0 (∑ b,
            u1 b • eVec b)) t.succ (eVec c)) := fun c => by
        rw [F0.toAlternatingMap.map_update_smul, smul_eq_mul, ← coord_expand u1]; rfl
      simp_rw [hsc]
      have h0_sum : ∀ c : Fin n,
          F0 (Function.update (Function.update base 0 (∑ b, u1 b • eVec b)) t.succ (eVec c)) =
          ∑ b : Fin n, u1 b *
            F0 (Function.update (Function.update base 0 (eVec b)) t.succ (eVec c)) := fun c => by
        rw [Function.update_comm (Fin.succ_ne_zero t).symm _ _ base]
        change F0.toAlternatingMap (Function.update (Function.update base t.succ (eVec c)) 0 (∑ b,
          u1 b • eVec b)) = _
        rw [F0.toAlternatingMap.map_update_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [F0.toAlternatingMap.map_update_smul, smul_eq_mul]
        change u1 b * F0 (Function.update (Function.update base t.succ (eVec c)) 0 (eVec b)) = _
        rw [Function.update_comm (Fin.succ_ne_zero t) _ _ base]
      simp_rw [h0_sum]
      dsimp only [u1, u2]
      have hexp_inner : ∀ c : Fin n, (-(∑ l, vs t l * ∑ a, ∑ j, A0⁻¹ l a * A0⁻¹ j c * dA a j i)) *
          (∑ b, A0⁻¹ i b * F0 (Function.update (Function.update base 0 (eVec b)) t.succ (eVec c))) =
          -(∑ l, ∑ a, ∑ j, ∑ b, vs t l * (A0⁻¹ l a * (A0⁻¹ i b * A0⁻¹ j c * dA a j i *
            F0 (Function.update (Function.update base 0 (eVec b)) t.succ (eVec c))))) := fun c => by
        rw [neg_mul, neg_inj, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hexp_inner, Finset.sum_neg_distrib]
      congr 1
      -- Reorder finite sums `(c, l, a, j, b) -> (l, a, j, b, c)`
      trans (∑ c : Fin n, ∑ l : Fin n, ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n,
        vs t l * (A0⁻¹ l a * (A0⁻¹ i b * A0⁻¹ j c * dA a j i *
          F0 (Function.update (Function.update base 0 (eVec b)) t.succ (eVec c)))))
      · exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun b _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        trans (∑ a : Fin n, vs t l * (A0⁻¹ l a * ∑ j, ∑ b, ∑ c, A0⁻¹ i b * A0⁻¹ j c * dA a j i *
          F0 (Function.update (Function.update base 0 (eVec b)) t.succ (eVec c))))
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          trans (∑ j : Fin n, vs t l * (A0⁻¹ l a * ∑ b, ∑ c, A0⁻¹ i b * A0⁻¹ j c * dA a j i *
            F0 (Function.update (Function.update base 0 (eVec b)) t.succ (eVec c))))
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
          · simp only [Finset.mul_sum]
        · rw [← Finset.mul_sum]
    simp_rw [hexp_t, Finset.sum_neg_distrib, neg_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    simp_rw [← Finset.mul_sum]
    suffices h1 : ∀ a : Fin n, (∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (A0⁻¹ i b * A0⁻¹ j c * dA a j i) *
          F0 (Function.update (Function.update base 0 (eVec b)) t.succ (eVec c))) = 0 by
      refine mul_eq_zero_of_right (vs t l) ?_
      trans (∑ a : Fin n, A0⁻¹ l a * (∑ i, ∑ j, ∑ b, ∑ c, (A0⁻¹ i b * A0⁻¹ j c * dA a j i) *
        F0 (Function.update (Function.update base 0 (eVec b)) t.succ (eVec c))))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      · simp [h1]
    intro a
    have hskew_bc : ∀ b c : Fin n,
        F0 (Function.update (Function.update base 0 (eVec c)) t.succ (eVec b)) =
          -F0 (Function.update (Function.update base 0 (eVec b)) t.succ (eVec c)) := by
      intro b c
      let vbc := Function.update (Function.update base 0 (eVec b)) t.succ (eVec c)
      have hsw : vbc ∘ Equiv.swap 0 t.succ =
          Function.update (Function.update base 0 (eVec c)) t.succ (eVec b) := by
        ext r m
        by_cases hr0 : r = 0
        · subst hr0; simp [vbc, (Fin.succ_ne_zero t).symm]
        · by_cases hrt : r = t.succ
          · subst hrt; simp [vbc, (Fin.succ_ne_zero t).symm]
          · simp [vbc, Equiv.swap_apply_of_ne_of_ne hr0 hrt, hr0, hrt]
      rw [← hsw]
      exact F0.map_swap vbc (Fin.succ_ne_zero t).symm
    have hself : (∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (A0⁻¹ i b * A0⁻¹ j c * dA a j i) *
          F0 (Function.update (Function.update base 0 (eVec b)) t.succ (eVec c))) =
        -(∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (A0⁻¹ i b * A0⁻¹ j c * dA a j i) *
          F0 (Function.update (Function.update base 0 (eVec b)) t.succ (eVec c))) := by
      conv_lhs =>
        rw [Finset.sum_comm]
        arg 2; ext j; arg 2; ext i; rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hskew_bc b c, hdA_sym a i j]; ring
    linarith
  -- (3) Chain-rule term equals `A0.det * divForm F (f x₀) rest`:
  have hchain : (∑ i : Fin n, (dF0 (fderiv ℝ f x₀ (eVec i))) (Bv i)) =
      ∑ a : Fin n, (dF0 (eVec a)) (Fin.cons (eVec a) rest) := by
    have hexp_c : ∀ i : Fin n, (dF0 (fderiv ℝ f x₀ (eVec i))) (Bv i) =
        ∑ a : Fin n, ∑ b : Fin n, (A0 a i * A0⁻¹ i b) *
          (dF0 (eVec a)) (Fin.cons (eVec b) rest) := fun i => by
      have h1 : fderiv ℝ f x₀ (eVec i) = ∑ a : Fin n, A0 a i • eVec a := by
        simpa [A0, A, jacMat] using coord_expand (fderiv ℝ f x₀ (eVec i))
      rw [h1, map_sum, ContinuousAlternatingMap.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hBv_eq]
      let z0 : Fin (q + 1) → Coord n := Fin.cons 0 rest
      have hc : ∀ y : Coord n, Fin.cons y rest = Function.update z0 0 y := fun y => by
        ext r j; refine Fin.cases ?_ ?_ r <;> simp [z0]
      have hu : (fun b : Fin n => A0⁻¹ i b) = ∑ b : Fin n, A0⁻¹ i b • eVec b :=
        coord_expand _
      rw [hu, hc]
      change A0 a i * (dF0 (eVec a)).toAlternatingMap (Function.update z0 0 (∑ b,
        A0⁻¹ i b • eVec b)) = _
      rw [(dF0 (eVec a)).toAlternatingMap.map_update_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [(dF0 (eVec a)).toAlternatingMap.map_update_smul, smul_eq_mul]
      change A0 a i * (A0⁻¹ i b * (dF0 (eVec a)) (Function.update z0 0 (eVec b))) = _
      rw [← hc (eVec b)]; ring
    simp_rw [hexp_c]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have : ∀ b : Fin n, (∑ i : Fin n, (A0 a i * A0⁻¹ i b) *
        (dF0 (eVec a)) (Fin.cons (eVec b) rest)) =
        (A0 * A0⁻¹) a b * (dF0 (eVec a)) (Fin.cons (eVec b) rest) := fun b => by
      rw [← Finset.sum_mul, Matrix.mul_apply]
    simp_rw [this]
    have hmul1 : A0 * A0⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    simp_rw [hmul1, Matrix.one_apply]
    simp
  have hsplit_end : (∑ i : Fin n,
      (F0 (Function.update (Bv i) 0
          (fun c => -(∑ l : Fin n, w i 0 l *
            ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i))) +
        ∑ t : Fin q, F0 (Function.update (Bv i) t.succ
          (fun c => -(∑ l : Fin n, w i t.succ l *
            ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i))))) =
      (∑ i : Fin n, F0 (Function.update (Bv i) 0
          (fun c => -(∑ l : Fin n, w i 0 l *
            ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i)))) +
      (∑ i : Fin n, ∑ t : Fin q, F0 (Function.update (Bv i) t.succ
          (fun c => -(∑ l : Fin n, w i t.succ l *
            ∑ a : Fin n, ∑ j : Fin n, A0⁻¹ l a * A0⁻¹ j c * dA a j i)))) :=
    Finset.sum_add_distrib
  rw [hsplit_end, hcancel_succ, add_zero, hchain]
  change (∑ i, (A0.det * ∑ a, ∑ l, A0⁻¹ l a * dA a l i) * F0 (Bv i)) +
      A0.det * (∑ a, (dF0 (eVec a)) (Fin.cons (eVec a) rest)) +
      A0.det * (∑ i, F0 (Function.update (Bv i) 0 _)) =
    A0.det * (∑ a, (dF0 (eVec a)) (Fin.cons (eVec a) rest))
  linarith [hcancel0]

/-- Conformal pullback identity on `{x : IsUnit (jacMat f x).det}`: when
`(jacMat f x)ᵀ * h (f x) * jacMat f x = lam x • g x` with `lam x > 0`,
`raisedDensity g (pull f eta) x = lam x ^ ((q + 1 : ℝ) - n / 2) • |det(df x)| •
  pullMatrixCLM ((df x)⁻¹ᵀ) (raisedDensity h eta (f x))`. -/
private lemma conformal_raisedDensity_eq {n q : ℕ} {g h : MetricCoefficients n}
    {f : Coord n → Coord n} {x : Coord n} {lam : ℝ}
    (hlam : 0 < lam) (hg : (g x).PosDef) (hh : (h (f x)).PosDef)
    (hconf : (jacMat f x)ᵀ * h (f x) * jacMat f x = lam • g x)
    (eta : Form n (q + 1)) :
    IsUnit (jacMat f x).det ∧
      raisedDensity g (pull f eta) x =
        (lam ^ (((q + 1 : ℕ) : ℝ) - (n : ℝ) / 2) * |(jacMat f x).det|) •
          pullMatrixCLM (jacMat f x)⁻¹ᵀ (raisedDensity h eta (f x)) := by
  let A := jacMat f x
  have hgx_eq : g x = lam⁻¹ • (Aᵀ * h (f x) * A) := by
    rw [hconf, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  have hdet_g : (g x).det = (lam⁻¹) ^ n * A.det ^ 2 * (h (f x)).det := by
    rw [hgx_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    ring
  have hAdet_ne : A.det ≠ 0 := fun h0 => by
    have := hg.det_pos; rw [hdet_g, h0] at this; norm_num at this
  have hAdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet_ne
  refine ⟨hAdet, ?_⟩
  have hsqrt_g : Real.sqrt (g x).det =
      lam ^ (-(n : ℝ) / 2) * |A.det| * Real.sqrt (h (f x)).det := by
    rw [hdet_g, Real.sqrt_mul (mul_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) n) (sq_nonneg _)),
      Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr hlam.le) n), Real.sqrt_sq_eq_abs]
    congr 2
    rw [← Real.rpow_natCast lam⁻¹ n, Real.inv_rpow hlam.le,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le, ← Real.rpow_mul hlam.le]
    congr 1; ring
  have hmat : A * (g x)⁻¹ = lam • ((h (f x))⁻¹ * A⁻¹ᵀ) := by
    have hAt : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hAdet
    have hH : IsUnit (h (f x)).det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
    have hM : IsUnit (Aᵀ * h (f x) * A) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul]
      exact (hAt.mul hH).mul hAdet
    have hinv_smul : (g x)⁻¹ = lam • (Aᵀ * h (f x) * A)⁻¹ := by
      rw [hgx_eq]
      have h1 : (lam⁻¹ • (Aᵀ * h (f x) * A)) * (lam • (Aᵀ * h (f x) * A)⁻¹) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)]
      exact Matrix.inv_eq_right_inv h1
    rw [hinv_smul, Matrix.mul_smul, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      ← Matrix.mul_assoc A, Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mul,
      Matrix.transpose_nonsing_inv]
  ext v
  change Real.sqrt (g x).det * eta (f x) (fun r => fderiv ℝ f x ((g x)⁻¹ *ᵥ v r)) =
    (lam ^ (((q + 1 : ℕ) : ℝ) - (n : ℝ) / 2) * |A.det|) *
      (Real.sqrt (h (f x)).det * eta (f x) (fun r => (h (f x))⁻¹ *ᵥ (A⁻¹ᵀ *ᵥ v r)))
  have harg : (fun r : Fin (q + 1) => fderiv ℝ f x ((g x)⁻¹ *ᵥ v r)) =
      fun r => lam • ((h (f x))⁻¹ *ᵥ (A⁻¹ᵀ *ᵥ v r)) := by
    ext r j
    rw [← jacMat_mulVec, Matrix.mulVec_mulVec]
    change ((A * (g x)⁻¹) *ᵥ v r) j = _
    rw [hmat, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Pi.smul_apply]
  have hsmul_alt : eta (f x) (fun r => lam • ((h (f x))⁻¹ *ᵥ (A⁻¹ᵀ *ᵥ v r))) =
      lam ^ (q + 1) * eta (f x) (fun r => (h (f x))⁻¹ *ᵥ (A⁻¹ᵀ *ᵥ v r)) := by
    have := (eta (f x)).toMultilinearMap.map_smul_univ (fun _ : Fin (q + 1) => lam)
      (fun r => (h (f x))⁻¹ *ᵥ (A⁻¹ᵀ *ᵥ v r))
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using this
  have hrpow : lam ^ (-(n : ℝ) / 2) * lam ^ (q + 1) =
      lam ^ (((q + 1 : ℕ) : ℝ) - (n : ℝ) / 2) := by
    rw [← Real.rpow_natCast lam (q + 1), ← Real.rpow_add hlam]
    congr 1; ring
  rw [harg, hsmul_alt, hsqrt_g]
  calc lam ^ (-(n : ℝ) / 2) * |A.det| * Real.sqrt (h (f x)).det *
          (lam ^ (q + 1) * eta (f x) (fun r => (h (f x))⁻¹ *ᵥ (A⁻¹ᵀ *ᵥ v r)))
      = (lam ^ (-(n : ℝ) / 2) * lam ^ (q + 1)) * |A.det| *
          (Real.sqrt (h (f x)).det * eta (f x) (fun r => (h (f x))⁻¹ *ᵥ (A⁻¹ᵀ *ᵥ v r))) := by
          ring
    _ = _ := by rw [hrpow]

/-- Vanishing of a `(q+1)`-form pulled back along a linear map of rank at most `q`. -/
private lemma pull_eq_zero_of_finrank_le {n q : ℕ} (L : Coord n →L[ℝ] Coord n)
    (hrank : Module.finrank ℝ (LinearMap.range L.toLinearMap) ≤ q)
    (α : Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    α.compContinuousLinearMap L = 0 := by
  ext v
  change α (fun r => L (v r)) = 0
  let R := LinearMap.range L.toLinearMap
  let w : Fin (q + 1) → R := fun r => ⟨L (v r), LinearMap.mem_range_self _ (v r)⟩
  have hnot_li : ¬ LinearIndependent ℝ w := fun hli => by
    have hle : q + 1 ≤ Module.finrank ℝ (LinearMap.range L.toLinearMap) := by
      simpa [R, Fintype.card_fin] using hli.fintype_card_le_finrank
    omega
  have hnot_li' : ¬ LinearIndependent ℝ (fun r : Fin (q + 1) => L (v r)) := fun hli =>
    hnot_li (LinearIndependent.of_comp R.subtype hli)
  exact α.toAlternatingMap.map_linearDependent _ hnot_li'

abbrev Freq (n : ℕ) := Fin n → ℤ

noncomputable def l1Freq {n : ℕ} (ξ : Freq n) : ℝ :=
  ∑ i : Fin n, |(ξ i : ℝ)|

noncomputable def l2SqFreq {n : ℕ} (ξ : Freq n) : ℝ :=
  ∑ i : Fin n, (ξ i : ℝ) ^ 2

noncomputable def l2Freq {n : ℕ} (ξ : Freq n) : ℝ :=
  Real.sqrt (l2SqFreq ξ)

lemma l1Freq_nonneg {n : ℕ} (ξ : Freq n) : 0 ≤ l1Freq ξ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l2Freq_nonneg {n : ℕ} (ξ : Freq n) : 0 ≤ l2Freq ξ :=
  Real.sqrt_nonneg _

lemma l1Freq_neg {n : ℕ} (ξ : Freq n) : l1Freq (-ξ) = l1Freq ξ := by
  simp [l1Freq]

lemma l1Freq_add_le {n : ℕ} (η ζ : Freq n) : l1Freq (η + ζ) ≤ l1Freq η + l1Freq ζ := by
  unfold l1Freq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply, Int.cast_add]
  exact abs_add_le _ _

lemma l1Freq_sub_le {n : ℕ} (ξ ζ : Freq n) : l1Freq (ξ - ζ) ≤ l1Freq ξ + l1Freq ζ := by
  simpa [sub_eq_add_neg, l1Freq_neg] using l1Freq_add_le ξ (-ζ)

lemma abs_coord_le_l2Freq {n : ℕ} (ξ : Freq n) (i : Fin n) :
    |(ξ i : ℝ)| ≤ l2Freq ξ := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j => (ξ j : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))

lemma l2Freq_le_l1Freq {n : ℕ} (ξ : Freq n) : l2Freq ξ ≤ l1Freq ξ := by
  rw [l2Freq, Real.sqrt_le_left (l1Freq_nonneg ξ)]
  unfold l2SqFreq l1Freq
  have h1 : (∑ i : Fin n, (ξ i : ℝ) ^ 2) = ∑ i : Fin n, |(ξ i : ℝ)| ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq_abs _).symm
  rw [h1]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

lemma one_le_l2SqFreq {n : ℕ} {ξ : Freq n} (hξ : ξ ≠ 0) : 1 ≤ l2SqFreq ξ := by
  have hex : ∃ i : Fin n, ξ i ≠ 0 := by
    by_contra h; push Not at h; exact hξ (funext h)
  obtain ⟨i, hi⟩ := hex
  have h1 : (1 : ℝ) ≤ (ξ i : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |ξ i| := Int.one_le_abs hi
    have hr : (1 : ℝ) ≤ |(ξ i : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs (ξ i : ℝ)]
  exact h1.trans (Finset.single_le_sum (f := fun j => (ξ j : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma one_le_l2Freq {n : ℕ} {ξ : Freq n} (hξ : ξ ≠ 0) : 1 ≤ l2Freq ξ := by
  simpa [l2Freq] using Real.sqrt_le_sqrt (one_le_l2SqFreq hξ)

lemma summable_int_one_add_sq_inv :
    Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹) := by
  have hp : Summable (fun j : ℕ => ((j : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have hnat : Summable (fun j : ℕ => (1 + (j : ℝ) ^ 2)⁻¹) := by
    rw [← summable_nat_add_iff 1] at hp ⊢
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) hp
    have hpos : 0 < ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
    exact inv_anti₀ hpos (by linarith)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, hnat.congr fun j => by push_cast; ring_nf⟩

lemma summable_freq_inv_pow (n : ℕ) :
    Summable (fun ξ : Freq n => ∏ i : Fin n, (1 + (ξ i : ℝ) ^ 2)⁻¹) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    let e : ℤ × Freq m ≃ Freq (m + 1) := Fin.consEquiv fun _ => ℤ
    have hnn1 : ∀ k : ℤ, 0 ≤ (1 + (k : ℝ) ^ 2)⁻¹ := fun k =>
      inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg _))
    have hnn2 : ∀ ξ' : Freq m, 0 ≤ ∏ i : Fin m, (1 + (ξ' i : ℝ) ^ 2)⁻¹ := fun ξ' =>
      Finset.prod_nonneg fun i _ => hnn1 (ξ' i)
    have hprod : Summable (fun p : ℤ × Freq m =>
        (1 + (p.1 : ℝ) ^ 2)⁻¹ * ∏ i : Fin m, (1 + (p.2 i : ℝ) ^ 2)⁻¹) :=
      (summable_prod_of_nonneg fun p => mul_nonneg (hnn1 p.1) (hnn2 p.2)).mpr
        ⟨fun k => ih.mul_left (1 + (k : ℝ) ^ 2)⁻¹,
         by simpa only [tsum_mul_left] using summable_int_one_add_sq_inv.mul_right _⟩
    have hcongr : ∀ p : ℤ × Freq m,
        (1 + (p.1 : ℝ) ^ 2)⁻¹ * (∏ i : Fin m, (1 + (p.2 i : ℝ) ^ 2)⁻¹) =
          ∏ i : Fin (m + 1), (1 + (e p i : ℝ) ^ 2)⁻¹ := fun p => by
      have h1 : e p = Fin.cons p.1 p.2 := rfl
      rw [h1, Fin.prod_univ_succ]; rfl
    exact (Equiv.summable_iff e).mp (hprod.congr hcongr)

lemma summable_one_add_l1Freq_inv (n : ℕ) :
    Summable (fun ξ : Freq n => ((1 + l1Freq ξ) ^ (2 * n))⁻¹) := by
  refine Summable.of_nonneg_of_le
    (fun ξ => inv_nonneg.mpr (pow_nonneg (by linarith [l1Freq_nonneg ξ]) _))
    (fun ξ => ?_) (summable_freq_inv_pow n)
  have hP_pos : 0 < ∏ j : Fin n, (1 + (ξ j : ℝ) ^ 2) :=
    Finset.prod_pos fun j _ => by positivity
  have hfac : ∀ j : Fin n, 1 + (ξ j : ℝ) ^ 2 ≤ (1 + l1Freq ξ) ^ 2 := fun j => by
    have hj : |(ξ j : ℝ)| ≤ l1Freq ξ :=
      Finset.single_le_sum (f := fun i => |(ξ i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_abs (ξ j : ℝ), abs_nonneg (ξ j : ℝ), l1Freq_nonneg ξ]
  have hprod : (∏ j : Fin n, (1 + (ξ j : ℝ) ^ 2)) ≤ (1 + l1Freq ξ) ^ (2 * n) :=
    (Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => hfac j).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul])
  have hpinv : (∏ i : Fin n, (1 + (ξ i : ℝ) ^ 2)⁻¹) = (∏ i : Fin n, (1 + (ξ i : ℝ) ^ 2))⁻¹ :=
    Finset.prod_inv_distrib (s := Finset.univ) (f := fun i : Fin n => 1 + (ξ i : ℝ) ^ 2)
  rw [hpinv]
  exact inv_anti₀ hP_pos hprod

noncomputable def phaseCLM {n : ℕ} (ξ : Freq n) : Coord n →L[ℝ] ℝ :=
  ∑ i : Fin n, (ξ i : ℝ) • ContinuousLinearMap.proj (R := ℝ) i

lemma phaseCLM_apply {n : ℕ} (ξ : Freq n) (z : Coord n) :
    phaseCLM ξ z = ∑ i : Fin n, (ξ i : ℝ) * z i := by
  simp [phaseCLM, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]

lemma norm_phaseCLM_le {n : ℕ} (ξ : Freq n) : ‖phaseCLM ξ‖ ≤ l1Freq ξ :=
  ContinuousLinearMap.opNorm_le_bound _ (l1Freq_nonneg ξ) fun z => by
    rw [phaseCLM_apply, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold l1Freq; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (abs_nonneg _)

noncomputable def expMode {n : ℕ} (ξ : Freq n) (z : Coord n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (phaseCLM ξ z : ℂ))

lemma norm_expMode {n : ℕ} (ξ : Freq n) (z : Coord n) : ‖expMode ξ z‖ = 1 := by
  unfold expMode
  have h : 2 * (Real.pi : ℂ) * Complex.I * (phaseCLM ξ z : ℂ) =
      ((2 * Real.pi * phaseCLM ξ z : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma expMode_zero {n : ℕ} (z : Coord n) : expMode (0 : Freq n) z = 1 := by
  simp [expMode, phaseCLM_apply]

lemma expMode_zero_pt {n : ℕ} (ξ : Freq n) : expMode ξ (0 : Coord n) = 1 := by
  simp [expMode, phaseCLM_apply]

lemma expMode_add {n : ℕ} (η ζ : Freq n) (z : Coord n) :
    expMode (η + ζ) z = expMode η z * expMode ζ z := by
  simp only [expMode, ← Complex.exp_add, phaseCLM_apply, Pi.add_apply, Int.cast_add, add_mul,
    Finset.sum_add_distrib, Complex.ofReal_add, mul_add]

lemma expMode_sub {n : ℕ} (ξ ζ : Freq n) (z : Coord n) :
    expMode (ξ - ζ) z = expMode ξ z * expMode (-ζ) z := by
  simpa [sub_eq_add_neg] using expMode_add ξ (-ζ) z

lemma hasFDerivAt_expMode {n : ℕ} (ξ : Freq n) (z : Coord n) :
    HasFDerivAt (expMode ξ)
      ((2 * Real.pi * Complex.I * expMode ξ z) •
        (Complex.ofRealCLM.comp (phaseCLM ξ))) z := by
  let L : Coord n →L[ℝ] ℂ :=
    (2 * (Real.pi : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (phaseCLM ξ))
  have hc := (Complex.hasDerivAt_exp (L z)).comp_hasFDerivAt z L.hasFDerivAt
  refine hc.congr_fderiv ?_
  ext v
  simp only [expMode, L, _root_.smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  ring

lemma contDiff_expMode {n : ℕ} (ξ : Freq n) : ContDiff ℝ ∞ (expMode ξ) := by
  unfold expMode
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (phaseCLM ξ).contDiff))

lemma norm_iteratedFDeriv_expMode_le {n : ℕ} (m : ℕ) (ξ : Freq n) (z : Coord n) :
    ‖iteratedFDeriv ℝ m (expMode ξ) z‖ ≤ (2 * Real.pi * l1Freq ξ) ^ m := by
  let α : ℂ := 2 * Real.pi * Complex.I
  let L : Coord n →L[ℝ] ℂ := α • (Complex.ofRealCLM.comp (phaseCLM ξ))
  have hL_norm : ‖L‖ ≤ 2 * Real.pi * l1Freq ξ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by positivity) (l1Freq_nonneg ξ)) fun v => ?_
    simp only [L, α, _root_.smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    have hp := (phaseCLM ξ).le_opNorm v
    have hpn := norm_phaseCLM_le ξ
    have : ‖phaseCLM ξ v‖ ≤ l1Freq ξ * ‖v‖ :=
      hp.trans (mul_le_mul_of_nonneg_right hpn (norm_nonneg v))
    nlinarith [Real.pi_pos, norm_nonneg v]
  have hfn : expMode ξ = fun w => Complex.exp (L w) := by
    ext w; simp [expMode, L, α]
  have hiter : ∀ (k : ℕ) (w : Coord n),
      ‖iteratedFDeriv ℝ k (expMode ξ) w‖ ≤ ‖L‖ ^ k := by
    intro k
    induction k with
    | zero => intro w; simp [norm_expMode]
    | succ k ih =>
      intro w
      have hstep : expMode ξ = expMode ξ := rfl
      have hfd_eq : fderiv ℝ (expMode ξ) = fun y => expMode ξ y • L := by
        ext y v
        rw [(hasFDerivAt_expMode ξ y).fderiv]
        simp only [L, α, _root_.smul_apply, ContinuousLinearMap.comp_apply,
          Complex.ofRealCLM_apply, smul_eq_mul]; ring
      rw [iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply, LinearIsometryEquiv.norm_map, hfd_eq]
      let post : ℂ →L[ℝ] (Coord n →L[ℝ] ℂ) :=
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) L
      have hpost_eq : (fun y => expMode ξ y • L) = post ∘ expMode ξ := rfl
      have hpost_norm : ∀ c : ℂ, ‖post c‖ ≤ ‖L‖ * ‖c‖ := fun c =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
          simp only [post, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
            _root_.smul_apply, norm_smul]
          have := L.le_opNorm v
          nlinarith [norm_nonneg c]
      have hcomp : iteratedFDeriv ℝ k (post ∘ expMode ξ) w =
        post.compContinuousMultilinearMap (iteratedFDeriv ℝ k (expMode ξ) w) :=
        post.iteratedFDeriv_comp_left (contDiff_expMode ξ).contDiffAt (WithTop.coe_le_coe.mpr
        le_top)
      rw [hpost_eq, hcomp]
      refine ContinuousMultilinearMap.opNorm_le_bound (M := ‖L‖ ^ (k +
        1)) (pow_nonneg (norm_nonneg L) _) fun vs => ?_
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
      calc ‖post (iteratedFDeriv ℝ k (expMode ξ) w vs)‖
          ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (expMode ξ) w vs‖ := hpost_norm _
        _ ≤ ‖L‖ * (‖iteratedFDeriv ℝ k (expMode ξ) w‖ * ∏ r, ‖vs r‖) :=
            mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ vs) (norm_nonneg L)
        _ ≤ ‖L‖ * (‖L‖ ^ k * ∏ r, ‖vs r‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (ih w) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
              (norm_nonneg L)
        _ = ‖L‖ ^ (k + 1) * ∏ r, ‖vs r‖ := by rw [pow_succ']; ring
  exact (hiter m z).trans (pow_le_pow_left₀ (norm_nonneg L) hL_norm m)

noncomputable def evalSeries {n : ℕ} (c : Freq n → ℂ) (z : Coord n) : ℂ :=
  ∑' ξ : Freq n, c ξ * expMode ξ z

lemma summable_evalSeries {n : ℕ} {c : Freq n → ℂ} (hc : Summable fun ξ => ‖c ξ‖)
    (z : Coord n) : Summable (fun ξ : Freq n => c ξ * expMode ξ z) :=
  Summable.of_norm_bounded hc fun ξ => by rw [norm_mul, norm_expMode, mul_one]

lemma contDiff_evalSeries {n : ℕ} {c : Freq n → ℂ}
    (hc : ∀ s : ℕ, Summable fun ξ : Freq n => (1 + l1Freq ξ) ^ s * ‖c ξ‖) :
    ContDiff ℝ ∞ (evalSeries c) := by
  rw [contDiff_infty]
  intro N
  refine contDiff_tsum_of_eventually (N := (N : ℕ∞))
    (v := fun k ξ => (2 * Real.pi) ^ k * ((1 + l1Freq ξ) ^ k * ‖c ξ‖))
    (fun ξ => contDiff_const.mul ((contDiff_expMode ξ).of_le (WithTop.coe_le_coe.mpr le_top)))
    (fun k _ => (hc k).mul_left _) (fun k _ => Filter.Eventually.of_forall fun ξ z => ?_)
  let mulC : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ (c ξ) 1
  have hmc : (fun w => c ξ * expMode ξ w) = mulC ∘ expMode ξ := by
    ext w; simp [mulC]
  have hmc_norm : ∀ u : ℂ, ‖mulC u‖ = ‖c ξ‖ * ‖u‖ := fun u => by simp [mulC]
  rw [hmc, mulC.iteratedFDeriv_comp_left (contDiff_expMode ξ).contDiffAt (WithTop.coe_le_coe.mpr
    le_top)]
  have hle_mc : ‖mulC.compContinuousMultilinearMap (iteratedFDeriv ℝ k (expMode ξ) z)‖ ≤
      ‖c ξ‖ * ‖iteratedFDeriv ℝ k (expMode ξ) z‖ :=
    ContinuousMultilinearMap.opNorm_le_bound (M := ‖c ξ‖ *
      ‖iteratedFDeriv ℝ k (expMode ξ) z‖) (by positivity) fun vs => by
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        hmc_norm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ vs) (norm_nonneg _)
  calc ‖mulC.compContinuousMultilinearMap (iteratedFDeriv ℝ k (expMode ξ) z)‖
      ≤ ‖c ξ‖ * ‖iteratedFDeriv ℝ k (expMode ξ) z‖ := hle_mc
    _ ≤ ‖c ξ‖ * (2 * Real.pi * l1Freq ξ) ^ k :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_expMode_le k ξ z) (norm_nonneg _)
    _ ≤ ‖c ξ‖ * (2 * Real.pi * (1 + l1Freq ξ)) ^ k :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (by positivity) (l1Freq_nonneg ξ))
            (by nlinarith [Real.pi_pos, l1Freq_nonneg ξ]) k) (norm_nonneg _)
    _ = (2 * Real.pi) ^ k * ((1 + l1Freq ξ) ^ k * ‖c ξ‖) := by rw [mul_pow]; ring

lemma fderiv_evalSeries_eVec {n : ℕ} {c : Freq n → ℂ}
    (hc : Summable fun ξ : Freq n => (1 + l1Freq ξ) * ‖c ξ‖) (i : Fin n) (z : Coord n) :
    fderiv ℝ (evalSeries c) z (eVec i) =
      evalSeries (fun ξ => 2 * Real.pi * Complex.I * (ξ i : ℂ) * c ξ) z := by
  have hc0 : Summable fun ξ : Freq n => ‖c ξ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun ξ => by nlinarith [l1Freq_nonneg ξ, norm_nonneg (c ξ)]) hc
  have hfd := hasFDerivAt_tsum
    (u := fun ξ : Freq n => 2 * Real.pi * ((1 + l1Freq ξ) * ‖c ξ‖))
    (hc.mul_left _)
    (fun ξ w => (hasFDerivAt_expMode ξ w).const_mul (c ξ))
    (fun ξ w => by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (by positivity) (mul_nonneg (by linarith [l1Freq_nonneg ξ]) (norm_nonneg _)))
        fun v => ?_
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul,
        norm_mul, norm_expMode, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, mul_one]
      have hp : ‖phaseCLM ξ v‖ ≤ (1 + l1Freq ξ) * ‖v‖ :=
        ((phaseCLM ξ).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right ((norm_phaseCLM_le ξ).trans (by linarith)) (norm_nonneg v))
      have : ‖c ξ‖ * (2 * Real.pi * ‖phaseCLM ξ v‖) ≤
          ‖c ξ‖ * (2 * Real.pi * ((1 + l1Freq ξ) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (norm_nonneg _)
      linarith)
    (summable_evalSeries hc0 0) z
  unfold evalSeries; rw [hfd.fderiv]
  have hsum_fd : Summable fun ξ : Freq n =>
      c ξ • ((2 * Real.pi * Complex.I * expMode ξ z) •
        (Complex.ofRealCLM.comp (phaseCLM ξ))) := by
    refine Summable.of_norm_bounded (hc.mul_left (2 * Real.pi)) fun ξ => ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by positivity) (mul_nonneg (by linarith [l1Freq_nonneg ξ]) (norm_nonneg _)))
      fun v => ?_
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul,
      norm_mul, norm_expMode, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, mul_one]
    have hp : ‖phaseCLM ξ v‖ ≤ (1 + l1Freq ξ) * ‖v‖ :=
      ((phaseCLM ξ).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((norm_phaseCLM_le ξ).trans (by linarith)) (norm_nonneg v))
    have : ‖c ξ‖ * (2 * Real.pi * ‖phaseCLM ξ v‖) ≤ ‖c ξ‖ * (2 * Real.pi * ((1 + l1Freq ξ) *
      ‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (norm_nonneg _)
    linarith
  let ev : (Coord n →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (eVec i)
  change ev (∑' ξ, _) = _
  rw [ev.map_tsum hsum_fd]
  refine tsum_congr fun ξ => ?_
  have hph : phaseCLM ξ (eVec i) = (ξ i : ℝ) := by
    simp [phaseCLM_apply, eVec, Pi.single_apply]
  simp only [ev, ContinuousLinearMap.apply_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, hph, smul_eq_mul, Complex.ofReal_intCast]
  ring

lemma evalSeries_mul {n : ℕ} {a b : Freq n → ℂ}
    (ha : Summable fun η => ‖a η‖) (hb : Summable fun ζ => ‖b ζ‖) (z : Coord n) :
    evalSeries a z * evalSeries b z =
      evalSeries (fun ξ => ∑' ζ : Freq n, a (ξ - ζ) * b ζ) z := by
  unfold evalSeries
  have hprod : Summable (fun p : Freq n × Freq n =>
      (a p.1 * expMode p.1 z) * (b p.2 * expMode p.2 z)) := by
    refine Summable.of_norm_bounded
      (ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) fun p => ?_
    simp [norm_expMode]
  rw [(summable_evalSeries ha z).tsum_mul_tsum (summable_evalSeries hb z) hprod]
  let e : Freq n × Freq n ≃ Freq n × Freq n :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun q => (q.1 - q.2, q.2)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  rw [← e.symm.tsum_eq]
  have hprod' : Summable (fun q : Freq n × Freq n =>
      a (q.1 - q.2) * b q.2 * expMode q.1 z) := by
    refine (e.symm.summable_iff.mpr hprod).congr fun q => ?_
    dsimp only [Function.comp_def, e, Equiv.coe_fn_symm_mk]
    rw [expMode_sub]
    have hinv : expMode (-q.2) z * expMode q.2 z = 1 := by
      rw [← expMode_add, neg_add_cancel, expMode_zero]
    calc a (q.1 - q.2) * (expMode q.1 z * expMode (-q.2) z) * (b q.2 * expMode q.2 z)
        = a (q.1 - q.2) * b q.2 * expMode q.1 z * (expMode (-q.2) z * expMode q.2 z) := by ring
      _ = a (q.1 - q.2) * b q.2 * expMode q.1 z := by rw [hinv, mul_one]
  have hcongr : (∑' q : Freq n × Freq n,
      (a (e.symm q).1 * expMode (e.symm q).1 z) * (b (e.symm q).2 * expMode (e.symm q).2 z)) =
      ∑' q : Freq n × Freq n, a (q.1 - q.2) * b q.2 * expMode q.1 z := by
    refine tsum_congr fun q => ?_
    simp only [e, Equiv.coe_fn_symm_mk, expMode_sub]
    have hinv : expMode (-q.2) z * expMode q.2 z = 1 := by
      rw [← expMode_add, neg_add_cancel, expMode_zero]
    calc a (q.1 - q.2) * (expMode q.1 z * expMode (-q.2) z) * (b q.2 * expMode q.2 z)
        = a (q.1 - q.2) * b q.2 * expMode q.1 z * (expMode (-q.2) z * expMode q.2 z) := by ring
      _ = a (q.1 - q.2) * b q.2 * expMode q.1 z := by rw [hinv, mul_one]
  rw [hcongr, hprod'.tsum_prod]
  exact tsum_congr fun ξ => by dsimp only; exact tsum_mul_right

/-! ### Concave subadditive weight `w_ε(t) = t / (1 + ε t)` and tame bootstrap inequality -/

noncomputable def concaveW (ε t : ℝ) : ℝ := t / (1 + ε * t)

lemma concaveW_props {ε : ℝ} (hε : 0 < ε) :
    (∀ t ≥ 0, 0 ≤ concaveW ε t) ∧
    (∀ t ≥ 0, concaveW ε t ≤ t) ∧
    (∀ t ≥ 0, concaveW ε t ≤ ε⁻¹) ∧
    (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → concaveW ε a ≤ concaveW ε b) ∧
    (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → concaveW ε (a + b) ≤ concaveW ε a + concaveW ε b) := by
  refine ⟨fun t ht => div_nonneg ht (by positivity),
    fun t ht => div_le_self ht (by nlinarith),
    fun t ht => ?_, fun {a b} ha hab => ?_, fun {a b} ha hb => ?_⟩
  · unfold concaveW; rw [div_le_iff₀ (by positivity)]
    have : ε⁻¹ * (1 + ε * t) = ε⁻¹ + t := by field_simp
    rw [this]; linarith [inv_pos.mpr hε]
  · have hb : 0 ≤ b := ha.trans hab
    rw [concaveW, concaveW, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have hab : 0 ≤ a + b := add_nonneg ha hb
    have hda : 0 < 1 + ε * a := by positivity
    have hdb : 0 < 1 + ε * b := by positivity
    have hdab : 0 < 1 + ε * (a + b) := by positivity
    rw [concaveW, concaveW, concaveW, div_add_div _ _ hda.ne' hdb.ne',
      div_le_div_iff₀ hdab (mul_pos hda hdb)]
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg hε.le ha) hb]

lemma tame_pow_add_le (s : ℕ) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (1 + a + x) ^ (s + 1) ≤
      (1 + x) ^ (s + 1) + ((s + 1 : ℕ) : ℝ) * (1 + a) ^ (s + 1) * (1 + x) ^ s := by
  induction s with
  | zero => simp; linarith
  | succ s ih =>
    have hprod : 1 + a + x ≤ (1 + a) * (1 + x) := by nlinarith
    have hpow : (1 + a + x) ^ (s + 1) * a ≤ (1 + a) ^ (s + 2) * (1 + x) ^ (s + 1) := by
      calc (1 + a + x) ^ (s + 1) * a
          ≤ ((1 + a) * (1 + x)) ^ (s + 1) * (1 + a) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hprod _) (by linarith) ha (by positivity)
        _ = (1 + a) ^ (s + 2) * (1 + x) ^ (s + 1) := by rw [mul_pow]; ring
    have h1a : 1 ≤ 1 + a := by linarith
    calc (1 + a + x) ^ (s + 2)
        = (1 + a + x) ^ (s + 1) * (1 + x) + (1 + a + x) ^ (s + 1) * a := by ring
      _ ≤ ((1 + x) ^ (s + 1) + ((s + 1 : ℕ) : ℝ) * (1 + a) ^ (s + 1) * (1 + x) ^ s) * (1 + x) +
          (1 + a) ^ (s + 2) * (1 + x) ^ (s + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right ih (by positivity)) hpow
      _ ≤ (1 + x) ^ (s + 2) +
          ((s + 1 : ℕ) : ℝ) * (1 + a) ^ (s + 2) * (1 + x) ^ (s + 1) +
          (1 + a) ^ (s + 2) * (1 + x) ^ (s + 1) := by
          have : (1 + a) ^ (s + 1) ≤ (1 + a) ^ (s + 2) :=
            le_mul_of_one_le_right (by positivity) h1a
          have hterm : ((s + 1 : ℕ) : ℝ) * (1 + a) ^ (s + 1) * (1 + x) ^ (s + 1) ≤
              ((s + 1 : ℕ) : ℝ) * (1 + a) ^ (s + 2) * (1 + x) ^ (s + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
              (by positivity)
          have hexp : ((1 + x) ^ (s + 1) +
              ((s + 1 : ℕ) : ℝ) * (1 + a) ^ (s + 1) * (1 + x) ^ s) * (1 + x) =
              (1 + x) ^ (s + 2) +
                ((s + 1 : ℕ) : ℝ) * (1 + a) ^ (s + 1) * (1 + x) ^ (s + 1) := by ring
          linarith
      _ = (1 + x) ^ (s + 2) + ((s + 2 : ℕ) : ℝ) * (1 + a) ^ (s + 2) * (1 + x) ^ (s + 1) := by
          push_cast; ring

lemma tame_freq_weight_le {n : ℕ} (s : ℕ) {ε : ℝ} (hε : 0 < ε) (ξ ζ : Freq n) :
    (1 + concaveW ε (l1Freq ξ)) ^ (s + 1) ≤
      (1 + concaveW ε (l1Freq ζ)) ^ (s + 1) +
        ((s + 1 : ℕ) : ℝ) * (1 + l1Freq (ξ - ζ)) ^ (s + 1) * (1 + l1Freq ζ) ^ s := by
  obtain ⟨h0, hle, _, hmono, hsub⟩ := concaveW_props hε
  have htri : l1Freq ξ ≤ l1Freq (ξ - ζ) + l1Freq ζ := by
    have := l1Freq_add_le (ξ - ζ) ζ; simpa using this
  have hw : 1 + concaveW ε (l1Freq ξ) ≤ 1 + l1Freq (ξ - ζ) + concaveW ε (l1Freq ζ) := by
    have h1 := (hmono (l1Freq_nonneg ξ) htri).trans
      (hsub (l1Freq_nonneg _) (l1Freq_nonneg _))
    have h2 := hle (l1Freq (ξ - ζ)) (l1Freq_nonneg _)
    linarith
  have h1 := (pow_le_pow_left₀ (by linarith [h0 _ (l1Freq_nonneg ξ)]) hw (s + 1)).trans
    (tame_pow_add_le s (l1Freq_nonneg _) (h0 _ (l1Freq_nonneg ζ)))
  have h2 : (1 + concaveW ε (l1Freq ζ)) ^ s ≤ (1 + l1Freq ζ) ^ s :=
    pow_le_pow_left₀ (by linarith [h0 _ (l1Freq_nonneg ζ)])
      (by linarith [hle _ (l1Freq_nonneg ζ)]) s
  refine h1.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left h2
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [l1Freq_nonneg (ξ - ζ)]) _))

/-! ### Multidimensional Fourier coefficients, IBP decay, and pointwise Fourier inversion -/

noncomputable def cubeSet (n : ℕ) : Set (Coord n) :=
  Set.pi Set.univ fun _ : Fin n => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)

lemma measurableSet_cubeSet (n : ℕ) : MeasurableSet (cubeSet n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma isCompact_cubeSet (n : ℕ) : IsCompact (cubeSet n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma volume_cubeSet (n : ℕ) : volume (cubeSet n) = 1 := by
  rw [cubeSet, MeasureTheory.volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc]
  norm_num

noncomputable def fCoeffC {n : ℕ} (F : Coord n → ℂ) (ξ : Freq n) : ℂ :=
  ∫ z in cubeSet n, expMode (-ξ) z * F z

noncomputable def fCoeff {n : ℕ} (F : Coord n → ℝ) (ξ : Freq n) : ℂ :=
  fCoeffC (fun z => (F z : ℂ)) ξ

lemma norm_fCoeff_le {n : ℕ} {F : Coord n → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ z ∈ cubeSet n, |F z| ≤ M) (ξ : Freq n) :
    ‖fCoeff F ξ‖ ≤ M := by
  unfold fCoeff fCoeffC
  refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := M)
    (by rw [volume_cubeSet]; exact ENNReal.one_lt_top)
    fun z hz => ?_).trans ?_
  · rw [norm_mul, norm_expMode, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hbd z hz
  · simp [Measure.real, volume_cubeSet]

lemma expMode_insertNth {m : ℕ} (i : Fin (m + 1)) (η : Freq (m + 1)) (t : ℝ) (y : Coord m) :
    expMode η (i.insertNth t y) =
      expMode (fun j => η (i.succAbove j)) y *
        Complex.exp (2 * Real.pi * Complex.I * (η i : ℂ) * (t : ℂ)) := by
  unfold expMode
  rw [← Complex.exp_add]; congr 1
  simp only [phaseCLM_apply, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

lemma fCoeffC_split {m : ℕ} (i : Fin (m + 1)) {G : Coord (m + 1) → ℂ} (hG : Continuous G)
    (ξ : Freq (m + 1)) :
    fCoeffC G ξ = ∫ y in cubeSet m, expMode (-(fun j => ξ (i.succAbove j))) y *
      (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ i : ℂ) * (t : ℂ))) *
          G (i.insertNth t y)) := by
  unfold fCoeffC
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  let I1 : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hpre : e.symm ⁻¹' cubeSet (m + 1) = I1 ×ˢ cubeSet m := by
    ext ⟨t, y⟩
    simp only [cubeSet, I1, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact ⟨fun h => ⟨by simpa using h i, fun j => by simpa using h (i.succAbove j)⟩,
      fun ⟨hi, hj⟩ k => by
        by_cases hki : k = i
        · subst hki; simpa using hi
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simpa using hj j⟩
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding _ (cubeSet (m + 1)), hpre]
  let H : ℝ × Coord m → ℂ := fun p => expMode (-ξ) (e.symm p) * G (e.symm p)
  have he_cont : Continuous e.symm := continuous_pi fun k => by
    by_cases h : k = i
    · subst h
      have hfst : (fun p : ℝ × Coord m => e.symm p k) = Prod.fst := by ext p; simp [e]
      exact hfst ▸ continuous_fst
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
      have hsnd : (fun p : ℝ × Coord m => e.symm p (i.succAbove j)) = fun p => p.2 j := by
        ext p; simp [e]
      exact hsnd ▸ ((continuous_apply j).comp continuous_snd)
  have hH_cont : Continuous H :=
    ((contDiff_expMode (-ξ)).continuous.comp he_cont).mul (hG.comp he_cont)
  have hH_int : IntegrableOn H (I1 ×ˢ cubeSet m) volume :=
    hH_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_cubeSet m))
  change ∫ p in I1 ×ˢ cubeSet m, H p = _
  have hvol : (volume : Measure (ℝ × Coord m)) = volume.prod volume := rfl
  have hH_int' : IntegrableOn H (I1 ×ˢ cubeSet m) (volume.prod volume) := hH_int
  rw [hvol, MeasureTheory.setIntegral_prod _ hH_int']
  have hH_rst : Integrable H ((volume.restrict I1).prod (volume.restrict (cubeSet m))) := by
    rwa [Measure.prod_restrict]
  rw [MeasureTheory.integral_integral_swap hH_rst]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_cubeSet m) fun y _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  have he : e.symm (t, y) = i.insertNth t y := rfl
  simp only [H, he, expMode_insertNth]
  have h1 : (fun j : Fin m => (-ξ) (i.succAbove j)) = -(fun j => ξ (i.succAbove j)) := rfl
  have h2 : 2 * Real.pi * Complex.I * (((-ξ) i : ℤ) : ℂ) * (t : ℂ) =
      -(2 * Real.pi * Complex.I * (ξ i : ℂ) * (t : ℂ)) := by
    simp only [Pi.neg_apply, Int.cast_neg]; ring
  rw [h1, h2, mul_assoc]

lemma fCoeff_pDeriv {n : ℕ} (i : Fin n) {F : Coord n → ℝ} (hF : ContDiff ℝ ∞ F)
    (hsupp : ∀ z : Coord n, 3 / 8 < ‖z‖ → F z = 0) (ξ : Freq n) :
    fCoeff (pDeriv i F) ξ = (2 * Real.pi * Complex.I * (ξ i : ℂ)) * fCoeff F ξ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hpF_cd : ContDiff ℝ ∞ (pDeriv i F) := by
      unfold pDeriv
      exact ((ContinuousLinearMap.apply ℝ ℝ (eVec i)).contDiff.comp
        (hF.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)))
    unfold fCoeff
    rw [fCoeffC_split i (G := fun z =>
      (pDeriv i F z : ℂ)) (Complex.continuous_ofReal.comp hpF_cd.continuous),
      fCoeffC_split i (G := fun z => (F z : ℂ)) (Complex.continuous_ofReal.comp hF.continuous),
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_cubeSet m) fun y _ => ?_
    let α : ℂ := 2 * Real.pi * Complex.I * (ξ i : ℂ)
    change expMode (-(fun j => ξ (i.succAbove j))) y *
        (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          Complex.exp (-(α * (t : ℂ))) * (pDeriv i F (i.insertNth t y) : ℂ)) =
      α * (expMode (-(fun j => ξ (i.succAbove j))) y *
        (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          Complex.exp (-(α * (t : ℂ))) * (F (i.insertNth t y) : ℂ)))
    suffices h1d : (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          Complex.exp (-(α * (t : ℂ))) * (pDeriv i F (i.insertNth t y) : ℂ)) =
        α * (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          Complex.exp (-(α * (t : ℂ))) * (F (i.insertNth t y) : ℂ)) by
      rw [h1d]; ring
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2)]
    let u : ℝ → ℂ := fun t => Complex.exp (-(α * (t : ℂ)))
    let u' : ℝ → ℂ := fun t => -α * u t
    let v : ℝ → ℂ := fun t => (F (i.insertNth t y) : ℂ)
    let v' : ℝ → ℂ := fun t => (pDeriv i F (i.insertNth t y) : ℂ)
    have hu : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => -(α * (s : ℂ))) (-α) t :=
        (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α).neg).congr_deriv (by simp)
      simpa [u, u', mul_comm] using h1.cexp
    have hv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t => by
      have hins : HasDerivAt (fun s : ℝ => i.insertNth s y) (eVec i) t := by
        rw [hasDerivAt_pi]; intro j
        by_cases hji : j = i
        · subst hji; simp only [Fin.insertNth_apply_same, eVec, Pi.single_eq_same];
          exact hasDerivAt_id' t
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simpa [eVec, Fin.succAbove_ne] using hasDerivAt_const t (y k)
      have hFr : HasDerivAt (fun s : ℝ => F (i.insertNth s y)) (pDeriv i F (i.insertNth t y)) t :=
        ((hF.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠
          0)).hasFDerivAt).comp_hasDerivAt
          t hins
      refine ((Complex.ofRealCLM.hasFDerivAt (x :=
        F (i.insertNth t y))).comp_hasDerivAt t hFr).congr_deriv ?_
      simp [v']
    have hu'_cont : Continuous u' :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_neg.comp (continuous_const.mul Complex.continuous_ofReal)))
    have hv'_cont : Continuous v' :=
      Complex.continuous_ofReal.comp (hpF_cd.continuous.comp
        (continuous_pi fun k => by
          by_cases h : k = i
          · rw [h]
            have h1 : (fun s : ℝ => Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i s y i) = id :=
              by
              ext s; exact Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) => ℝ) i s y
            rw [h1]; exact continuous_id
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
            have h1 : (fun s : ℝ => Fin.insertNth (α := fun _ : Fin (m + 1) =>
              ℝ) i s y (i.succAbove j)) =
                fun _ => y j := by
              ext s; exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℝ) i s y j
            rw [h1]; exact continuous_const))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (fun t _ => hu t) (fun t _ => hv t)
      (hu'_cont.intervalIntegrable (-(1 / 2 : ℝ)) (1 / 2 : ℝ))
      (hv'_cont.intervalIntegrable (-(1 / 2 : ℝ)) (1 / 2 : ℝ))
    have hbd_zero : ∀ t : ℝ, |t| = 1 / 2 → v t = 0 := fun t ht => by
      let pt : Coord (m + 1) := Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i t y
      have hnt : 3 / 8 < ‖pt‖ := by
        have hle : |t| ≤ ‖pt‖ := by
          have hp : pt i = t := Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) => ℝ) i t y
          simpa [hp, Real.norm_eq_abs] using norm_le_pi_norm pt i
        linarith
      simp [v, pt, hsupp pt hnt]
    have hv_top : v (1 / 2) = 0 := hbd_zero _ (by norm_num)
    have hv_bot : v (-(1 / 2)) = 0 := hbd_zero _ (by norm_num)
    change ∫ t in (-(1 / 2 : ℝ))..(1 / 2), u t * v' t =
      α * ∫ t in (-(1 / 2 : ℝ))..(1 / 2), u t * v t
    rw [hibp, hv_top, hv_bot, mul_zero, mul_zero, sub_self, zero_sub]
    have heq : (fun t : ℝ => u' t * v t) = fun t => (-α) * (u t * v t) := by
      ext t; simp [u', mul_assoc]
    simp_rw [heq, intervalIntegral.integral_const_mul]
    ring

lemma contDiff_iterPDeriv {n : ℕ} (i : Fin n) (k : ℕ) {F : Coord n → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (iterPDeriv i k F) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    exact (ContinuousLinearMap.apply ℝ ℝ (eVec i)).contDiff.comp
      (ih.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))

lemma supp_iterPDeriv {n : ℕ} (i : Fin n) (k : ℕ) {F : Coord n → ℝ}
    (hsupp : ∀ z : Coord n, 3 / 8 < ‖z‖ → F z = 0) :
    ∀ z : Coord n, 3 / 8 < ‖z‖ → iterPDeriv i k F z = 0 := by
  induction k with
  | zero => exact hsupp
  | succ k ih =>
    intro z hz
    have hopen : IsOpen {w : Coord n | (3 / 8 : ℝ) < ‖w‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev : iterPDeriv i k F =ᶠ[𝓝 z] (0 : Coord n → ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => ih w hw
    simp [iterPDeriv, pDeriv, hev.fderiv_eq]

lemma fCoeff_iterPDeriv {n : ℕ} (i : Fin n) (k : ℕ) {F : Coord n → ℝ} (hF : ContDiff ℝ ∞ F)
    (hsupp : ∀ z : Coord n, 3 / 8 < ‖z‖ → F z = 0) (ξ : Freq n) :
    fCoeff (iterPDeriv i k F) ξ = (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ k * fCoeff F ξ := by
  induction k with
  | zero => simp [iterPDeriv]
  | succ k ih =>
    rw [iterPDeriv, fCoeff_pDeriv i (contDiff_iterPDeriv i k hF) (supp_iterPDeriv i k hsupp),
      ih, pow_succ']
    ring

noncomputable def fCoeffDecayConst (n s : ℕ) : ℝ :=
  ((n + 1 : ℝ) ^ (s + 2 * n)) * ∑' ξ : Freq n, ((1 + l1Freq ξ) ^ (2 * n))⁻¹

lemma fCoeffDecayConst_pos (n s : ℕ) : 0 < fCoeffDecayConst n s := by
  unfold fCoeffDecayConst
  refine mul_pos (by positivity) ?_
  exact (summable_one_add_l1Freq_inv n).tsum_pos
    (fun ξ => inv_nonneg.mpr (pow_nonneg (by linarith [l1Freq_nonneg ξ]) _))
    0 (by simp [l1Freq])

/-- Rapid weighted `ℓ¹` decay of Fourier coefficients of any smooth function vanishing for
`‖z‖ > 3/8`, with an explicit linear constant depending only on `(n, s)`. -/
lemma summable_weighted_fCoeff_bound {n : ℕ} (s : ℕ) {F : Coord n → ℝ} (hF : ContDiff ℝ ∞ F)
    (hsupp : ∀ z : Coord n, 3 / 8 < ‖z‖ → F z = 0) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ k ≤ s + 2 * n, ∀ z ∈ cubeSet n,
      |F z| ≤ M ∧ ∀ i : Fin n, |iterPDeriv i k F z| ≤ M) :
    Summable (fun ξ : Freq n => (1 + l1Freq ξ) ^ s * ‖fCoeff F ξ‖) ∧
      (∑' ξ : Freq n, (1 + l1Freq ξ) ^ s * ‖fCoeff F ξ‖) ≤ fCoeffDecayConst n s * M := by
  let N : ℕ := s + 2 * n
  have hpt : ∀ ξ : Freq n,
      (1 + l1Freq ξ) ^ N * ‖fCoeff F ξ‖ ≤ ((n + 1 : ℝ) ^ N) * M := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have h0 : ‖fCoeff F 0‖ ≤ M := norm_fCoeff_le hM (fun z hz => (hbd 0 (Nat.zero_le _) z hz).1) 0
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ N := one_le_pow₀ (by linarith)
      simp only [l1Freq, Pi.zero_apply, Int.cast_zero, abs_zero, Finset.sum_const_zero, add_zero,
        one_pow, one_mul]
      exact h0.trans (le_mul_of_one_le_left hM h1)
    · have hex : ∃ i : Fin n, ξ i ≠ 0 := by
        by_contra h; push Not at h; exact hξ (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => |(ξ j : ℝ)|) hne
      have hi1 : (1 : ℝ) ≤ |(ξ i : ℝ)| := by
        have h1 : (1 : ℝ) ≤ |(ξ i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
        exact h1.trans (himax i₀ (Finset.mem_univ i₀))
      have hl1 : 1 + l1Freq ξ ≤ (n + 1 : ℝ) * |(ξ i : ℝ)| := by
        have hsum : l1Freq ξ ≤ (n : ℝ) * |(ξ i : ℝ)| := by
          unfold l1Freq
          calc ∑ j : Fin n, |(ξ j : ℝ)|
              ≤ ∑ _j : Fin n, |(ξ i : ℝ)| := Finset.sum_le_sum fun j hj => himax j hj
            _ = (n : ℝ) * |(ξ i : ℝ)| := by simp
        nlinarith
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hiter : (2 * Real.pi * |(ξ i : ℝ)|) ^ N * ‖fCoeff F ξ‖ ≤ M := by
        have hfc := congrArg norm (fCoeff_iterPDeriv i N hF hsupp ξ)
        rw [norm_mul, norm_pow] at hfc
        have hbase : ‖(2 * Real.pi * Complex.I * (ξ i : ℂ))‖ = 2 * Real.pi * |(ξ i : ℝ)| := by
          simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        rw [hbase] at hfc
        rw [← hfc]
        exact norm_fCoeff_le hM (fun z hz => (hbd N le_rfl z hz).2 i) ξ
      have hle_pow : |(ξ i : ℝ)| ^ N ≤ (2 * Real.pi * |(ξ i : ℝ)|) ^ N :=
        pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) h2pi) N
      calc (1 + l1Freq ξ) ^ N * ‖fCoeff F ξ‖
          ≤ ((n + 1 : ℝ) * |(ξ i : ℝ)|) ^ N * ‖fCoeff F ξ‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [l1Freq_nonneg ξ]) hl1 N)
              (norm_nonneg _)
        _ = ((n + 1 : ℝ) ^ N) * (|(ξ i : ℝ)| ^ N * ‖fCoeff F ξ‖) := by rw [mul_pow, mul_assoc]
        _ ≤ ((n + 1 : ℝ) ^ N) * ((2 * Real.pi * |(ξ i : ℝ)|) ^ N * ‖fCoeff F ξ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_pow (norm_nonneg _))
              (by positivity)
        _ ≤ ((n + 1 : ℝ) ^ N) * M := mul_le_mul_of_nonneg_left hiter (by positivity)
  have hdom : ∀ ξ : Freq n,
      (1 + l1Freq ξ) ^ s * ‖fCoeff F ξ‖ ≤
        ((n + 1 : ℝ) ^ N * M) * ((1 + l1Freq ξ) ^ (2 * n))⁻¹ := fun ξ => by
    have hpos : 0 < (1 + l1Freq ξ) ^ (2 * n) := pow_pos (by linarith [l1Freq_nonneg ξ]) _
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hpow_eq : (1 + l1Freq ξ) ^ s * (1 + l1Freq ξ) ^ (2 * n) = (1 + l1Freq ξ) ^ N :=
      (pow_add _ s (2 * n)).symm
    calc (1 + l1Freq ξ) ^ s * ‖fCoeff F ξ‖ * (1 + l1Freq ξ) ^ (2 * n)
        = ((1 + l1Freq ξ) ^ s * (1 + l1Freq ξ) ^ (2 * n)) * ‖fCoeff F ξ‖ := by ring
      _ = (1 + l1Freq ξ) ^ N * ‖fCoeff F ξ‖ := by rw [hpow_eq]
      _ ≤ (n + 1 : ℝ) ^ N * M := hpt ξ
  have hsum_maj : Summable fun ξ : Freq n =>
      ((n + 1 : ℝ) ^ N * M) * ((1 + l1Freq ξ) ^ (2 * n))⁻¹ :=
    (summable_one_add_l1Freq_inv n).mul_left _
  have hsum : Summable fun ξ : Freq n => (1 + l1Freq ξ) ^ s * ‖fCoeff F ξ‖ :=
    Summable.of_nonneg_of_le (fun ξ =>
      mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg ξ]) s) (norm_nonneg _)) hdom hsum_maj
  refine ⟨hsum, (hsum.tsum_le_tsum hdom hsum_maj).trans ?_⟩
  rw [tsum_mul_left]; unfold fCoeffDecayConst N; linarith

/-- Pointwise multidimensional Fourier inversion on `(-1/2, 1/2)^n` for any continuous function
`G : Coord n → ℂ` vanishing for `‖z‖ > 3/8` with `fCoeffC G ∈ ℓ¹(ℤ^n)`. -/
lemma evalSeries_fCoeffC_eq : ∀ {n : ℕ} {G : Coord n → ℂ}, Continuous G →
    (∀ z : Coord n, 3 / 8 < ‖z‖ → G z = 0) →
    Summable (fun ξ : Freq n => ‖fCoeffC G ξ‖) →
    ∀ {z : Coord n}, (∀ i : Fin n, |z i| < 1 / 2) →
      evalSeries (fCoeffC G) z = G z
  | 0, G, _, _, _, z, _ => by
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    unfold evalSeries fCoeffC
    rw [tsum_fintype]
    have huniv : (Finset.univ : Finset (Freq 0)) = {0} := by
      ext ξ; exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim ξ 0), fun _ =>
        Finset.mem_univ ξ⟩
    rw [huniv, Finset.sum_singleton, neg_zero, expMode_zero, mul_one]
    have hconst : ∀ w : Coord 0, expMode 0 w * G w = G 0 := fun w => by
      rw [expMode_zero, one_mul, Subsingleton.elim w 0]
    simp_rw [hconst]
    rw [MeasureTheory.setIntegral_const, Measure.real, volume_cubeSet]
    simp
  | m + 1, G, hG, hsupp, hsum, z, hz => by
    let eFreq : ℤ × Freq m ≃ Freq (m + 1) := Fin.consEquiv fun _ => ℤ
    have hsum_pair : Summable fun p : ℤ × Freq m => ‖fCoeffC G (eFreq p)‖ :=
      eFreq.summable_iff.mpr hsum
    -- Slice `G_k(y) = ∫_{[-1/2, 1/2]} exp(-2π i k t) G(Fin.cons t y) dt`
    let slice : ℤ → Coord m → ℂ := fun k y =>
      ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) * G (Fin.cons t y)
    have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : Coord (m + 1), ‖G w‖ ≤ M := by
      obtain ⟨w₀, _, hw₀⟩ := (isCompact_closedBall (0 : Coord (m + 1)) 1).exists_isMaxOn
        ⟨0, by simp⟩ hG.norm.continuousOn
      refine ⟨‖G w₀‖, norm_nonneg _, fun w => ?_⟩
      by_cases hw : ‖w‖ ≤ 1
      · exact hw₀ (by simpa using hw)
      · push Not at hw
        rw [hsupp w (by linarith), norm_zero]; exact norm_nonneg _
    obtain ⟨M, _, hM⟩ := hM_exists
    have hslice_cont : ∀ k : ℤ, Continuous (slice k) := fun k => by
      refine MeasureTheory.continuous_of_dominated
        (bound := fun _ : ℝ => M)
        (fun y => ((Complex.continuous_exp.comp
          (continuous_neg.comp (continuous_const.mul Complex.continuous_ofReal))).mul
          (hG.comp (show Continuous fun t : ℝ => (Fin.cons t y : Coord (m +
            1)) from continuous_pi (Fin.cases continuous_id fun _ =>
            continuous_const)))).aestronglyMeasurable)
        (fun y => Filter.Eventually.of_forall fun t => by
          have hexp : ‖Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))‖ = 1 := by
            have : -(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
                ((-(2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp, one_mul]; exact hM _)
        (MeasureTheory.integrableOn_const (by simp))
        (Filter.Eventually.of_forall fun t => continuous_const.mul
          (hG.comp (show Continuous fun y : Coord m => (Fin.cons t y : Coord (m +
            1)) from continuous_pi (Fin.cases continuous_const fun j => continuous_apply j))))
    have hslice_supp : ∀ k : ℤ, ∀ y : Coord m, 3 / 8 < ‖y‖ → slice k y = 0 := fun k y hy => by
      have hzero : ∀ t : ℝ, G (Fin.cons t y) = 0 := fun t => by
        have hle : ‖y‖ ≤ ‖(Fin.cons t y : Coord (m + 1))‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
            simpa using norm_le_pi_norm (Fin.cons t y : Coord (m + 1)) j.succ
        exact hsupp _ (lt_of_lt_of_le hy hle)
      simp [slice, hzero]
    have hslice_fc : ∀ (k : ℤ) (ξ' : Freq m),
        fCoeffC (slice k) ξ' = fCoeffC G (Fin.cons k ξ') := fun k ξ' => by
      have hsp := fCoeffC_split (0 : Fin (m + 1)) hG (Fin.cons k ξ')
      have h1 : (fun j : Fin m => (Fin.cons k ξ' : Freq (m + 1)) ((0 : Fin (m + 1)).succAbove j)) =
        ξ' := rfl
      have h2 : (Fin.cons k ξ' : Freq (m + 1)) 0 = k := rfl
      have h3 : ∀ (t : ℝ) (w : Coord m), Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) 0 t w =
        Fin.cons t w := fun t w => by ext j; refine Fin.cases rfl (fun _ => rfl) j
      simp_rw [h1, h2, h3] at hsp
      exact hsp.symm
    let y : Coord m := Fin.tail z
    have hy : ∀ j : Fin m, |y j| < 1 / 2 := fun j => hz j.succ
    have hslice_inv : ∀ k : ℤ, evalSeries (fun ξ' => fCoeffC G (Fin.cons k ξ')) y = slice k y := by
      intro k
      have hs_k : Summable fun ξ' : Freq m => ‖fCoeffC (slice k) ξ'‖ := by
        simp_rw [hslice_fc]
        exact hsum_pair.prod_factor k
      have hih := evalSeries_fCoeffC_eq (hslice_cont k) (hslice_supp k) hs_k hy
      simpa only [evalSeries, hslice_fc] using hih
    -- Apply 1D Fourier inversion on `AddCircle (1 : ℝ)` to `t ↦ G (Fin.cons t y)`
    let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    let g0 : ℝ → ℂ := fun t => G (Fin.cons t y)
    have hg0_end : ∀ t : ℝ, |t| = 1 / 2 → g0 t = 0 := fun t ht => by
      have hle : |t| ≤ ‖(Fin.cons t y : Coord (m + 1))‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (Fin.cons t y : Coord (m + 1)) 0
      exact hsupp _ (by linarith)
    have hper_eq : g0 (-(1 / 2 : ℝ)) = g0 (-(1 / 2 : ℝ) + 1) := by
      rw [hg0_end _ (by norm_num), hg0_end _ (by norm_num)]
    have hg0_cont : Continuous g0 :=
      hG.comp (continuous_pi (Fin.cases continuous_id fun _ => continuous_const))
    let gC : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨AddCircle.liftIco (1 : ℝ) (-(1 / 2 : ℝ)) g0,
        AddCircle.liftIco_continuous hper_eq hg0_cont.continuousOn⟩
    have hfc_gC : ∀ k : ℤ, fourierCoeff gC k = slice k y := fun k => by
      rw [fourierCoeff_eq_intervalIntegral gC k (-(1 / 2 : ℝ))]
      have htop : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
      rw [htop]
      simp only [one_div, inv_one, one_smul]
      have hneg : (-(2 : ℝ)⁻¹) = -(1 / 2 : ℝ) := by norm_num
      have hpos' : ((2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num
      rw [intervalIntegral.integral_of_le (by norm_num : (-(2 : ℝ)⁻¹) ≤ 2⁻¹), hneg, hpos',
        ← MeasureTheory.integral_Ico_eq_integral_Ioc]
      dsimp only [slice]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Ico_eq_integral_Ioc]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
      have hval : gC (t : AddCircle (1 : ℝ)) = g0 t :=
        AddCircle.liftIco_coe_apply (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) (f := g0) (x := t) ⟨ht.1,
          by linarith [ht.2]⟩
      rw [hval, fourier_coe_apply]
      simp only [smul_eq_mul, Int.cast_neg, Complex.ofReal_one, g0]
      congr 1; congr 1; norm_num
    have hfc_sum : Summable (fourierCoeff gC) := by
      have hrow_sm : Summable fun k : ℤ => ∑' ξ' : Freq m, ‖fCoeffC G (Fin.cons k ξ')‖ :=
        hsum_pair.prod
      refine Summable.of_norm_bounded hrow_sm fun k => ?_
      rw [hfc_gC k, ← hslice_inv k]
      unfold evalSeries
      have hsk : Summable fun ξ' : Freq m => ‖fCoeffC G (Fin.cons k ξ') * expMode ξ' y‖ :=
        (hsum_pair.prod_factor k).congr fun ξ' => by rw [norm_mul, norm_expMode, mul_one]; rfl
      refine (norm_tsum_le_tsum_norm hsk).trans (le_of_eq (tsum_congr fun ξ' => ?_))
      rw [norm_mul, norm_expMode, mul_one]
    have h1d := hasSum_fourier_series_of_summable (f := gC) hfc_sum
    have h1d_ev : HasSum (fun k : ℤ => slice k y *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (z 0 : ℂ))) (G z) := by
      have hev := ((ContinuousMap.evalCLM ℂ (z 0 : AddCircle (1 : ℝ))).hasSum h1d)
      have hz0_mem : z 0 ∈ Set.Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
        have := abs_lt.mp (hz 0); constructor <;> linarith
      have hgC_z0 : gC (z 0 : AddCircle (1 : ℝ)) = G z := by
        change AddCircle.liftIco (1 : ℝ) (-(1 / 2 : ℝ)) g0 (z 0 : AddCircle (1 : ℝ)) = G z
        rw [AddCircle.liftIco_coe_apply (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) (f := g0) (x :=
          z 0) hz0_mem]
        simp [g0, y, Fin.cons_self_tail]
      simp only [ContinuousMap.evalCLM_apply] at hev
      rw [hgC_z0] at hev
      refine hev.congr_fun fun k => ?_
      change slice k y * Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑(z 0)) =
        fourierCoeff gC k * fourier k (z 0 : AddCircle (1 : ℝ))
      rw [hfc_gC k, fourier_coe_apply]; simp only [Complex.ofReal_one, div_one]
    -- Reassemble `evalSeries (fCoeffC G) z` via Fubini over `ℤ × Freq m`
    unfold evalSeries
    rw [← eFreq.tsum_eq]
    have hterm_sum : Summable fun p : ℤ × Freq m =>
        fCoeffC G (eFreq p) * expMode (eFreq p) z :=
      Summable.of_norm_bounded hsum_pair fun p => by rw [norm_mul, norm_expMode, mul_one]
    rw [hterm_sum.tsum_prod]
    have hrow : ∀ k : ℤ, (∑' ξ' : Freq m,
        fCoeffC G (eFreq (k, ξ')) * expMode (eFreq (k, ξ')) z) =
        slice k y * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (z 0 : ℂ)) := fun k => by
      have hsplit : ∀ ξ' : Freq m,
          fCoeffC G (eFreq (k, ξ')) * expMode (eFreq (k, ξ')) z =
            (fCoeffC G (Fin.cons k ξ') * expMode ξ' y) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (z 0 : ℂ)) := fun ξ' => by
        have hz_eq : z = Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) 0 (z 0) y := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        conv_lhs => arg 2; rw [hz_eq]
        have hek : eFreq (k, ξ') = Fin.cons k ξ' := rfl
        rw [hek, expMode_insertNth 0]
        have ht1 : (fun j : Fin m => (Fin.cons k ξ' : Freq (m + 1)) ((0 : Fin (m +
          1)).succAbove j)) = ξ' := rfl
        have ht2 : (Fin.cons k ξ' : Freq (m + 1)) 0 = k := rfl
        rw [ht1, ht2]; ring
      simp_rw [hsplit, tsum_mul_right]
      rw [← hslice_inv k]; rfl
    simp_rw [hrow]
    exact h1d_ev.tsum_eq

lemma evalSeries_fCoeff_eq {n : ℕ} {F : Coord n → ℝ} (hF : ContDiff ℝ ∞ F)
    (hsupp : ∀ z : Coord n, 3 / 8 < ‖z‖ → F z = 0)
    {z : Coord n} (hz : ∀ i : Fin n, |z i| < 1 / 2) :
    evalSeries (fCoeff F) z = (F z : ℂ) := by
  have hFbdd : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ w ∈ cubeSet n, |F w| ≤ M0 := by
    obtain ⟨w₀, _, hw₀⟩ := (isCompact_cubeSet n).exists_isMaxOn
      ⟨0, fun _ _ => by constructor <;> norm_num⟩ hF.continuous.abs.continuousOn
    exact ⟨|F w₀|, abs_nonneg _, fun w hw => hw₀ hw⟩
  have hIbdd : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧
      ∀ i : Fin n, ∀ w ∈ cubeSet n, |iterPDeriv i k F w| ≤ Mk := fun k => by
    have hex : ∀ i : Fin n, ∃ mi : ℝ, 0 ≤ mi ∧ ∀ w ∈ cubeSet n, |iterPDeriv i k F w| ≤ mi :=
      fun i => by
        obtain ⟨w₀, _, hw₀⟩ := (isCompact_cubeSet n).exists_isMaxOn
          ⟨0, fun _ _ => by constructor <;> norm_num⟩
          (contDiff_iterPDeriv i k hF).continuous.abs.continuousOn
        exact ⟨|iterPDeriv i k F w₀|, abs_nonneg _, fun w hw => hw₀ hw⟩
    choose m hm0 hm using hex
    exact ⟨∑ i : Fin n, m i, Finset.sum_nonneg fun i _ => hm0 i, fun i w hw =>
      (hm i w hw).trans (Finset.single_le_sum (fun j _ => hm0 j) (Finset.mem_univ i))⟩
  obtain ⟨M0, hM0, hF0⟩ := hFbdd
  choose Mk hMk0 hIk using hIbdd
  let M : ℝ := M0 + ∑ p : Fin (2 * n + 1), Mk p.1
  have hM : 0 ≤ M := add_nonneg hM0 (Finset.sum_nonneg fun p _ => hMk0 p.1)
  have hsum : Summable fun ξ : Freq n => ‖fCoeff F ξ‖ := by
    have h0 := (summable_weighted_fCoeff_bound 0 hF hsupp hM fun k hk w hw => by
      refine ⟨(hF0 w hw).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hMk0 p.1)),
        fun i => (hIk k i w hw).trans ?_⟩
      have hle : Mk k ≤ ∑ p : Fin (2 * n + 1), Mk p.1 :=
        Finset.single_le_sum (f := fun p : Fin (2 * n + 1) => Mk p.1) (fun p _ => hMk0 p.1)
          (Finset.mem_univ ⟨k, by omega⟩)
      dsimp only [M]; linarith).1
    simpa using h0
  exact evalSeries_fCoeffC_eq (Complex.continuous_ofReal.comp hF.continuous)
    (fun w hw => by simp [hsupp w hw]) hsum hz

/-! ### Wiener-algebra Neumann-series elliptic solver & tame `C^∞` bootstrap -/

def IsSkewC {n p : ℕ} (c : (Fin p → Fin n) → ℂ) : Prop :=
  ∀ (I : Fin p → Fin n) (σ : Equiv.Perm (Fin p)),
    c (I ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * c I

lemma isSkewC_cons_tail {n q : ℕ} {g : (Fin (q + 1) → Fin n) → ℂ} (hg : IsSkewC g)
    (i : Fin n) : IsSkewC (fun K : Fin q → Fin n => g (Fin.cons i K)) := by
  intro K σ
  let e : Fin (q + 1) ≃ Option (Fin q) := finSuccEquiv q
  let τ : Equiv.Perm (Fin (q + 1)) := e.symm.permCongr σ.optionCongr
  have hcomp : Fin.cons i (K ∘ σ) = Fin.cons i K ∘ τ := by
    ext r; refine Fin.cases ?_ ?_ r <;> simp [τ, e]
  have hsign : Equiv.Perm.sign τ = Equiv.Perm.sign σ := by
    dsimp only [τ]; rw [Equiv.Perm.sign_permCongr]; clear hcomp τ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul π x y hxy ih =>
      have hm : (Equiv.swap x y * π).optionCongr = (Equiv.swap x y).optionCongr * π.optionCongr :=
        by
        ext u; cases u <;> rfl
      have hsw : (Equiv.swap x y).optionCongr = Equiv.swap (some x) (some y) := by
        ext u; cases u <;> simp [Equiv.swap_apply_def]
      have hsne : (some x : Option (Fin q)) ≠ some y := fun h => hxy (Option.some.inj h)
      rw [hm, map_mul, Equiv.Perm.sign_mul, hsw, Equiv.Perm.sign_swap hsne,
        Equiv.Perm.sign_swap hxy, ih]
  change g (Fin.cons i (K ∘ σ)) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * g (Fin.cons i K)
  rw [hcomp, hg _ τ, hsign]

lemma isSkewC_cons_swap {n p : ℕ} {g : (Fin (p + 2) → Fin n) → ℂ} (hg : IsSkewC g)
    (i j : Fin n) (J : Fin p → Fin n) :
    g (Fin.cons i (Fin.cons j J)) = -g (Fin.cons j (Fin.cons i J)) := by
  let τ : Equiv.Perm (Fin (p + 2)) := Equiv.swap 0 1
  have hcomp : Fin.cons i (Fin.cons j J) = Fin.cons j (Fin.cons i J) ∘ τ := by
    ext r
    by_cases h0 : r = 0
    · subst h0; simp [τ]
    · obtain ⟨t, rfl⟩ := Fin.eq_succ_of_ne_zero h0
      by_cases h1 : t = 0
      · subst h1; simp [τ]
      · obtain ⟨s, rfl⟩ := Fin.eq_succ_of_ne_zero h1
        have hs0 : s.succ.succ ≠ (0 : Fin (p + 2)) := Fin.succ_ne_zero _
        have hs1 : s.succ.succ ≠ (1 : Fin (p + 2)) := by
          intro h; exact Fin.succ_ne_zero s (Fin.succ_injective _ h)
        simp [τ, Equiv.swap_apply_of_ne_of_ne hs0 hs1]
  have h01 : (0 : Fin (p + 2)) ≠ 1 := Fin.zero_ne_one
  rw [hcomp, hg _ τ, Equiv.Perm.sign_swap h01]
  simp

/-- Exterior-derivative symbol preserves skew-symmetry in multi-indices. -/
lemma isSkewC_extDeriv_symbol {n q : ℕ} (μ : Fin n → ℂ)
    {v : (Fin q → Fin n) → ℂ} (hv : IsSkewC v) :
    IsSkewC (fun L : Fin (q + 1) → Fin n =>
      ∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) * μ (L r) * v (r.removeNth L)) := by
  let dv : (Fin (q + 1) → Fin n) → ℂ := fun L =>
    ∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) * μ (L r) * v (r.removeNth L)
  have hadj : ∀ (L : Fin (q + 1) → Fin n) (a : Fin q),
      dv (L ∘ Equiv.swap a.castSucc a.succ) = -dv L := by
    intro L a
    let τ : Equiv.Perm (Fin (q + 1)) := Equiv.swap a.castSucc a.succ
    have hne : a.castSucc ≠ a.succ := Fin.castSucc_lt_succ.ne
    have hterm : ∀ r : Fin (q + 1),
        ((-1 : ℂ) ^ (τ r).val) * μ (L (τ (τ r))) * v ((τ r).removeNth (L ∘ τ)) =
          -((-1 : ℂ) ^ r.val * μ (L r) * v (r.removeNth L)) := by
      intro r
      rw [Equiv.swap_apply_self]
      by_cases hr1 : r = a.castSucc
      · subst hr1
        rw [Equiv.swap_apply_left]
        have hrem : a.succ.removeNth (L ∘ τ) = a.castSucc.removeNth L := by
          funext j
          change L (Equiv.swap a.castSucc a.succ (a.succ.succAbove j)) = L (a.castSucc.succAbove j)
          refine congrArg L ?_; simp only [Fin.succAbove]
          by_cases hj : j.castSucc < a.castSucc
          · have hj' : j.castSucc < a.succ := lt_trans hj Fin.castSucc_lt_succ
            rw [if_pos hj', if_pos hj]
            exact Equiv.swap_apply_of_ne_of_ne (ne_of_lt hj) (ne_of_lt hj')
          · have hle : a.castSucc ≤ j.castSucc := not_lt.mp hj
            by_cases hja : j = a
            · rw [hja, if_pos Fin.castSucc_lt_succ, if_neg (lt_irrefl _), Equiv.swap_apply_left]
            · have hlt : a < j := lt_of_le_of_ne (Fin.castSucc_le_castSucc_iff.mp hle) (Ne.symm hja)
              have hj' : ¬ j.castSucc < a.succ := not_lt.mpr (Fin.succ_le_castSucc_iff.mpr hlt)
              rw [if_neg hj', if_neg hj]
              exact Equiv.swap_apply_of_ne_of_ne
                (ne_of_gt (lt_trans Fin.castSucc_lt_succ (Fin.succ_lt_succ_iff.mpr hlt)))
                (Fin.succ_lt_succ_iff.mpr hlt).ne'
        rw [hrem, Fin.val_succ, pow_succ, Fin.val_castSucc]; ring
      · by_cases hr2 : r = a.succ
        · subst hr2
          rw [Equiv.swap_apply_right]
          have hrem : a.castSucc.removeNth (L ∘ τ) = a.succ.removeNth L := by
            funext j
            change L (Equiv.swap a.castSucc a.succ (a.castSucc.succAbove j)) =
              L (a.succ.succAbove j)
            refine congrArg L ?_; simp only [Fin.succAbove]
            by_cases hj : j.castSucc < a.castSucc
            · have hj' : j.castSucc < a.succ := lt_trans hj Fin.castSucc_lt_succ
              rw [if_pos hj, if_pos hj']
              exact Equiv.swap_apply_of_ne_of_ne (ne_of_lt hj) (ne_of_lt hj')
            · have hle : a.castSucc ≤ j.castSucc := not_lt.mp hj
              by_cases hja : j = a
              · rw [hja, if_neg (lt_irrefl _), if_pos Fin.castSucc_lt_succ, Equiv.swap_apply_right]
              · have hlt : a < j :=
                lt_of_le_of_ne (Fin.castSucc_le_castSucc_iff.mp hle) (Ne.symm hja)
                have hj' : ¬ j.castSucc < a.succ := not_lt.mpr (Fin.succ_le_castSucc_iff.mpr hlt)
                rw [if_neg hj, if_neg hj']
                exact Equiv.swap_apply_of_ne_of_ne
                  (ne_of_gt (lt_trans Fin.castSucc_lt_succ (Fin.succ_lt_succ_iff.mpr hlt)))
                  (Fin.succ_lt_succ_iff.mpr hlt).ne'
          rw [hrem, Fin.val_succ, pow_succ, Fin.val_castSucc]; ring
        · have hτr : τ r = r := Equiv.swap_apply_of_ne_of_ne hr1 hr2
          rw [hτr]
          obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq (Ne.symm hr1)
          obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq (Ne.symm hr2)
          have hj12 : j₁ ≠ j₂ := fun h => hne (hj₁.symm.trans (h ▸ hj₂))
          have hrem : r.removeNth (L ∘ τ) = r.removeNth L ∘ Equiv.swap j₁ j₂ := by
            ext j; simp only [Fin.removeNth, Function.comp_apply]
            by_cases h1 : j = j₁
            · subst h1; rw [hj₁, Equiv.swap_apply_left, Equiv.swap_apply_left, hj₂]
            · by_cases h2 : j = j₂
              · subst h2; rw [hj₂, Equiv.swap_apply_right, Equiv.swap_apply_right, hj₁]
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
                  (fun h => h1 (Fin.succAbove_right_injective (h.trans hj₁.symm)))
                  (fun h => h2 (Fin.succAbove_right_injective (h.trans hj₂.symm)))]
          rw [hrem, hv _ (Equiv.swap j₁ j₂), Equiv.Perm.sign_swap hj12]
          simp
    change (∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) * μ (L (τ r)) * v (r.removeNth (L ∘ τ))) =
      -∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) * μ (L r) * v (r.removeNth L)
    rw [← Equiv.sum_comp τ (fun r => ((-1 : ℂ) ^ r.val) * μ (L (τ r)) * v (r.removeNth (L ∘ τ))),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => hterm r
  have hswap_step : ∀ (d : ℕ) (L : Fin (q + 1) → Fin n) (x y : Fin (q + 1)),
      x < y → y.val - x.val = d + 1 → dv (L ∘ Equiv.swap x y) = -dv L := by
    intro d
    induction d with
    | zero =>
      intro L x y _ hd
      let a : Fin q := ⟨x.val, by omega⟩
      have hxa : x = a.castSucc := Fin.ext rfl
      have hya : y = a.succ := Fin.ext (by change y.val = x.val + 1; omega)
      rw [hxa, hya]; exact hadj L a
    | succ d ih =>
      intro L x y _ hd
      let a : Fin q := ⟨y.val - 1, by omega⟩
      have hya : y = a.succ := Fin.ext (by change y.val = y.val - 1 + 1; omega)
      have hxm : x < a.castSucc := Fin.lt_def.mpr (by change x.val < y.val - 1; omega)
      have hconj : Equiv.swap x y =
          (Equiv.swap a.castSucc a.succ * Equiv.swap x a.castSucc) *
            Equiv.swap a.castSucc a.succ := by
        have hsx : Equiv.swap a.castSucc a.succ x = x :=
          Equiv.swap_apply_of_ne_of_ne hxm.ne (ne_of_lt (lt_trans hxm (Fin.castSucc_lt_succ (i :=
            a))))
        have hsm : Equiv.swap a.castSucc a.succ a.castSucc = y := by
          rw [Equiv.swap_apply_left, hya]
        have h1 : x ≠ a.castSucc := ne_of_lt hxm
        have h2 : x ≠ a.succ := ne_of_lt (lt_trans hxm (Fin.castSucc_lt_succ (i := a)))
        have h3 : a.castSucc ≠ a.succ := ne_of_lt (Fin.castSucc_lt_succ (i := a))
        rw [← hya] at h2 h3 ⊢
        ext k
        simp only [Equiv.Perm.mul_apply]
        by_cases hkx : k = x
        · subst hkx
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left,
            Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hky : k = y
          · subst hky
            rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne h1 h2]
          · by_cases hka : k = a.castSucc
            · subst hka
              rw [Equiv.swap_apply_of_ne_of_ne h1.symm h3, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne h2.symm h3.symm, Equiv.swap_apply_right]
            · simp [Equiv.swap_apply_of_ne_of_ne hkx hky, Equiv.swap_apply_of_ne_of_ne hka hky,
                Equiv.swap_apply_of_ne_of_ne hkx hka]
      have hcomp : L ∘ Equiv.swap x y =
          ((L ∘ Equiv.swap a.castSucc a.succ) ∘ Equiv.swap x a.castSucc) ∘
            Equiv.swap a.castSucc a.succ := by
        rw [hconj]; rfl
      rw [hcomp, hadj, ih _ x a.castSucc hxm (by change y.val - 1 - x.val = d + 1; omega), hadj]
      ring
  have hswap : ∀ (L : Fin (q + 1) → Fin n) {x y : Fin (q + 1)}, x ≠ y →
      dv (L ∘ Equiv.swap x y) = -dv L := by
    intro L x y hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · exact hswap_step (y.val - x.val - 1) L x y h (by omega)
    · rw [Equiv.swap_comm]; exact hswap_step (x.val - y.val - 1) L y x h (by omega)
  intro L σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul π x y hxy ih =>
  have hconj_eq : Equiv.swap x y * π = π * Equiv.swap (π.symm x) (π.symm y) := by
    ext k; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    by_cases h1 : π k = x
    · have hk : k = π.symm x := by rw [← h1]; simp
      rw [if_pos h1, if_pos hk, π.apply_symm_apply]
    · by_cases h2 : π k = y
      · have hk : k = π.symm y := by rw [← h2]; simp
        have hne1 : π.symm y ≠ π.symm x := fun h => hxy (π.symm.injective h.symm)
        rw [if_neg h1, if_pos h2, hk, if_neg hne1, if_pos rfl, π.apply_symm_apply]
      · have hk1 : k ≠ π.symm x := fun h => h1 (by rw [h]; simp)
        have hk2 : k ≠ π.symm y := fun h => h2 (by rw [h]; simp)
        simp [h1, h2, hk1, hk2]
  have hne' : π.symm x ≠ π.symm y := fun h => hxy (π.symm.injective h)
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, hconj_eq]
  have hc' : L ∘ ⇑(π * Equiv.swap (π.symm x) (π.symm y)) =
      (L ∘ ⇑π) ∘ ⇑(Equiv.swap (π.symm x) (π.symm y)) := rfl
  have ih' : dv (L ∘ ⇑π) = ((↑(Equiv.Perm.sign π) : ℤ) : ℂ) * dv L := ih
  change dv (L ∘ ⇑(π * Equiv.swap (π.symm x) (π.symm y))) = ((↑(-1 * Equiv.Perm.sign π) : ℤ) : ℂ) *
    dv L
  rw [hc', hswap (L ∘ ⇑π) hne', ih']
  push_cast; ring

lemma isSkewC_tensor_contract {n q : ℕ}
    {A : (Fin (q + 1) → Fin n) → (Fin (q + 1) → Fin n) → ℂ}
    (hA : ∀ M L (σ : Equiv.Perm (Fin (q + 1))), A (M ∘ σ) (L ∘ σ) = A M L)
    {w : (Fin (q + 1) → Fin n) → ℂ} (hw : IsSkewC w) :
    IsSkewC (fun M => ∑ L : Fin (q + 1) → Fin n, A M L * w L) := by
  intro M σ
  let eL : (Fin (q + 1) → Fin n) ≃ (Fin (q + 1) → Fin n) :=
    Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))
  change (∑ L, A (M ∘ σ) L * w L) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ L, A M L * w L
  rw [← eL.sum_comp (fun L => A (M ∘ σ) L * w L), Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  have he : eL L = L ∘ σ := rfl
  rw [he, hA M L σ, hw L σ]; ring

noncomputable def rieszMult {n : ℕ} (i : Fin n) (ξ : Freq n) : ℂ :=
  (((ξ i : ℝ) / l2Freq ξ : ℝ) : ℂ)

lemma norm_rieszMult_le_one {n : ℕ} (i : Fin n) (ξ : Freq n) : ‖rieszMult i ξ‖ ≤ 1 := by
  unfold rieszMult
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (l2Freq_nonneg ξ)]
  by_cases h0 : l2Freq ξ = 0
  · simp [h0]
  · exact (div_le_one (lt_of_le_of_ne (l2Freq_nonneg ξ) (Ne.symm h0))).mpr
      (abs_coord_le_l2Freq ξ i)

noncomputable def stepOp {n q : ℕ}
    (aHat : (Fin (q + 1) → Fin n) → (Fin (q + 1) → Fin n) → Freq n → ℂ)
    (v : (Fin q → Fin n) → Freq n → ℂ) (K : Fin q → Fin n) (ξ : Freq n) : ℂ :=
  if ξ = 0 then 0
  else
    -(∑ i : Fin n, rieszMult i ξ *
      ∑ L : Fin (q + 1) → Fin n, ∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) *
        ∑' ζ : Freq n, aHat (Fin.cons i K) L (ξ - ζ) * rieszMult (L r) ζ * v (r.removeNth L) ζ)

noncomputable def modeL1 {n q : ℕ} (s : ℕ) (v : (Fin q → Fin n) → Freq n → ℂ) : ℝ :=
  ∑ K : Fin q → Fin n, ∑' ξ : Freq n, (1 + l1Freq ξ) ^ s * ‖v K ξ‖

noncomputable def stepMult (n q : ℕ) : ℝ :=
  ((n ^ q : ℕ) : ℝ) * (n : ℝ) * ((n ^ (q + 1) : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ)

lemma conv_l1_le {n : ℕ} {a b : Freq n → ℝ}
    (ha0 : ∀ η, 0 ≤ a η) (hb0 : ∀ ζ, 0 ≤ b ζ)
    (ha : Summable a) (hb : Summable b) :
    (∀ ξ, Summable fun ζ => a (ξ - ζ) * b ζ) ∧
      Summable (fun ξ => ∑' ζ, a (ξ - ζ) * b ζ) ∧
      (∑' ξ, ∑' ζ, a (ξ - ζ) * b ζ) = (∑' η, a η) * (∑' ζ, b ζ) := by
  have hprod : Summable fun p : Freq n × Freq n => a p.1 * b p.2 :=
    ha.mul_of_nonneg hb ha0 hb0
  let e : Freq n × Freq n ≃ Freq n × Freq n :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hprod' : Summable fun p : Freq n × Freq n => a (p.1 - p.2) * b p.2 :=
    e.symm.summable_iff.mpr hprod
  refine ⟨fun ξ => hprod'.prod_factor ξ, hprod'.prod, ?_⟩
  have hts : (∑' p : Freq n × Freq n, a (p.1 - p.2) * b p.2) = ∑' q : Freq n × Freq n, a q.1 *
    b q.2 := e.symm.tsum_eq (fun q : Freq n × Freq n => a q.1 * b q.2)
  rw [← hprod'.tsum_prod, hts]
  calc (∑' q : Freq n × Freq n, a q.1 * b q.2)
      = ∑' η : Freq n, ∑' ζ : Freq n, a η * b ζ := hprod.tsum_prod
    _ = ∑' η : Freq n, a η * (∑' ζ : Freq n, b ζ) := tsum_congr fun η => tsum_mul_left
    _ = (∑' η : Freq n, a η) * (∑' ζ : Freq n, b ζ) := tsum_mul_right

lemma stepOp_props {n q : ℕ}
    {aHat : (Fin (q + 1) → Fin n) → (Fin (q + 1) → Fin n) → Freq n → ℂ}
    (ha_perm : ∀ M L η (σ : Equiv.Perm (Fin (q + 1))), aHat (M ∘ σ) (L ∘ σ) η = aHat M L η)
    {v : (Fin q → Fin n) → Freq n → ℂ} (hv_skew : ∀ ξ, IsSkewC (fun K => v K ξ))
    {α : ℝ} (hα : 0 ≤ α)
    (ha_sum : ∀ M L, Summable (fun η => ‖aHat M L η‖) ∧ (∑' η, ‖aHat M L η‖) ≤ α)
    (hv_sum : ∀ K, Summable fun ξ => ‖v K ξ‖) :
    (∀ K, stepOp aHat v K 0 = 0) ∧
      (∀ ξ, IsSkewC (fun K => stepOp aHat v K ξ)) ∧
      (∀ K, Summable fun ξ => ‖stepOp aHat v K ξ‖) ∧
      modeL1 0 (stepOp aHat v) ≤ (stepMult n q * α) * modeL1 0 v := by
  have hpt : ∀ K ξ, ‖stepOp aHat v K ξ‖ ≤
      ∑ i : Fin n, ∑ L : Fin (q + 1) → Fin n, ∑ r : Fin (q + 1),
        ∑' ζ : Freq n, ‖aHat (Fin.cons i K) L (ξ - ζ)‖ * ‖v (r.removeNth L) ζ‖ := by
    intro K ξ
    unfold stepOp
    split_ifs
    · rw [norm_zero]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun L _ =>
        Finset.sum_nonneg fun r _ => tsum_nonneg fun ζ => by positivity
    · rw [norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_rieszMult_le_one i ξ)).trans ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hconv := (conv_l1_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (ha_sum (Fin.cons i K) L).1 (hv_sum (r.removeNth L))).1 ξ
      have hterm : ∀ ζ, ‖aHat (Fin.cons i K) L (ξ - ζ) * rieszMult (L r) ζ * v (r.removeNth L) ζ‖ ≤
          ‖aHat (Fin.cons i K) L (ξ - ζ)‖ * ‖v (r.removeNth L) ζ‖ := fun ζ => by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (norm_nonneg _) (norm_rieszMult_le_one _ _)) (norm_nonneg _)
      exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ =>
        norm_nonneg _) hterm hconv)).trans
        ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hconv).tsum_le_tsum hterm hconv)
  have hmaj_sum : ∀ K, Summable fun ξ : Freq n =>
      ∑ i : Fin n, ∑ L : Fin (q + 1) → Fin n, ∑ r : Fin (q + 1),
        ∑' ζ : Freq n, ‖aHat (Fin.cons i K) L (ξ - ζ)‖ * ‖v (r.removeNth L) ζ‖ := fun K =>
    summable_sum fun i _ => summable_sum fun L _ => summable_sum fun r _ =>
      (conv_l1_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (ha_sum (Fin.cons i K) L).1 (hv_sum (r.removeNth L))).2.1
  have hsum_step : ∀ K, Summable fun ξ => ‖stepOp aHat v K ξ‖ := fun K =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hpt K) (hmaj_sum K)
  refine ⟨fun K => by simp [stepOp], fun ξ K σ => ?_, hsum_step, ?_⟩
  · unfold stepOp
    split_ifs
    · simp
    · rw [mul_neg, neg_inj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomm : ∀ z : ℂ, ((Equiv.Perm.sign σ : ℤ) : ℂ) * (rieszMult i ξ * z) = rieszMult i ξ *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * z) := fun _ => by ring
      rw [hcomm]; congr 1
      have hsm_L : ∀ (M : Fin (q + 1) → Fin n) (L : Fin (q + 1) → Fin n) (r : Fin (q + 1)),
          Summable fun ζ : Freq n =>
            ((-1 : ℂ) ^ r.val) * (aHat M L (ξ - ζ) * rieszMult (L r) ζ * v (r.removeNth L) ζ) := by
        intro M L r
        have hcv := (conv_l1_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
          (ha_sum M L).1 (hv_sum (r.removeNth L))).1 ξ
        refine Summable.of_norm_bounded hcv fun ζ => ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (norm_nonneg _) (norm_rieszMult_le_one _ _)) (norm_nonneg _)
      have hswap_tsum : ∀ M : Fin (q + 1) → Fin n,
          (∑ L : Fin (q + 1) → Fin n, ∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) *
            ∑' ζ : Freq n, aHat M L (ξ - ζ) * rieszMult (L r) ζ * v (r.removeNth L) ζ) =
          ∑' ζ : Freq n, ∑ L : Fin (q + 1) → Fin n, aHat M L (ξ - ζ) *
            (∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) * rieszMult (L r) ζ * v (r.removeNth L) ζ) := by
        intro M
        have h1 : ∀ L r, ((-1 : ℂ) ^ r.val) *
            (∑' ζ : Freq n, aHat M L (ξ - ζ) * rieszMult (L r) ζ * v (r.removeNth L) ζ) =
            ∑' ζ : Freq n, ((-1 : ℂ) ^ r.val) *
              (aHat M L (ξ - ζ) * rieszMult (L r) ζ * v (r.removeNth L) ζ) :=
          fun L r => tsum_mul_left.symm
        simp_rw [h1]
        have h2 : ∀ L, (∑ r : Fin (q + 1), ∑' ζ : Freq n,
            ((-1 : ℂ) ^ r.val) * (aHat M L (ξ - ζ) * rieszMult (L r) ζ * v (r.removeNth L) ζ)) =
            ∑' ζ : Freq n, ∑ r : Fin (q + 1),
              ((-1 : ℂ) ^ r.val) * (aHat M L (ξ - ζ) * rieszMult (L r) ζ * v (r.removeNth L) ζ) :=
          fun L => (Summable.tsum_finsetSum fun r _ => hsm_L M L r).symm
        simp_rw [h2]
        rw [← Summable.tsum_finsetSum fun L _ => summable_sum fun r _ => hsm_L M L r]
        exact tsum_congr fun ζ => Finset.sum_congr rfl fun L _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      rw [hswap_tsum (Fin.cons i (K ∘ σ)), hswap_tsum (Fin.cons i K), ← tsum_mul_left]
      refine tsum_congr fun ζ => ?_
      have hsk_M : IsSkewC (fun M : Fin (q + 1) → Fin n =>
          ∑ L : Fin (q + 1) → Fin n, aHat M L (ξ - ζ) *
            (∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) * rieszMult (L r) ζ *
              v (r.removeNth L) ζ)) :=
        isSkewC_tensor_contract (fun M L τ => ha_perm M L (ξ - ζ) τ)
          (isSkewC_extDeriv_symbol (fun j => rieszMult j ζ) (hv_skew ζ))
      exact isSkewC_cons_tail hsk_M i K σ
  · have hv0 : 0 ≤ modeL1 0 v := Finset.sum_nonneg fun K _ => tsum_nonneg fun _ => by positivity
    have hv_single : ∀ K', (∑' ζ : Freq n, ‖v K' ζ‖) ≤ modeL1 0 v := fun K' => by
      have : (∑' ζ : Freq n, ‖v K' ζ‖) = ∑' ζ : Freq n, (1 + l1Freq ζ) ^ 0 * ‖v K' ζ‖ := by simp
      rw [this]
      simpa [modeL1] using Finset.single_le_sum (f := fun K : Fin q → Fin n => ∑' ζ,
        ‖v K ζ‖) (fun K _ => tsum_nonneg fun _ => norm_nonneg _) (Finset.mem_univ K')
    unfold modeL1
    simp only [pow_zero, one_mul]
    calc ∑ K : Fin q → Fin n, ∑' ξ : Freq n, ‖stepOp aHat v K ξ‖
        ≤ ∑ K : Fin q → Fin n, ∑' ξ : Freq n,
            ∑ i : Fin n, ∑ L : Fin (q + 1) → Fin n, ∑ r : Fin (q + 1),
              ∑' ζ : Freq n, ‖aHat (Fin.cons i K) L (ξ - ζ)‖ * ‖v (r.removeNth L) ζ‖ :=
          Finset.sum_le_sum fun K _ => (hsum_step K).tsum_le_tsum (hpt K) (hmaj_sum K)
      _ ≤ ∑ _K : Fin q → Fin n, ∑ _i : Fin n, ∑ _L : Fin (q + 1) → Fin n, ∑ _r : Fin (q + 1),
            α * modeL1 0 v := by
          refine Finset.sum_le_sum fun K _ => ?_
          have hcv_sm : ∀ (i : Fin n) (L : Fin (q + 1) → Fin n) (r : Fin (q + 1)),
              Summable (fun ξ => ∑' ζ, ‖aHat (Fin.cons i K) L (ξ - ζ)‖ * ‖v (r.removeNth L) ζ‖) ∧
                (∑' ξ, ∑' ζ, ‖aHat (Fin.cons i K) L (ξ - ζ)‖ * ‖v (r.removeNth L) ζ‖) =
                  (∑' η, ‖aHat (Fin.cons i K) L η‖) * (∑' ζ, ‖v (r.removeNth L) ζ‖) :=
            fun i L r => (conv_l1_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
              (ha_sum (Fin.cons i K) L).1 (hv_sum (r.removeNth L))).2
          rw [Summable.tsum_finsetSum fun i _ => summable_sum fun L _ => summable_sum fun r _ =>
            (hcv_sm i L r).1]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Summable.tsum_finsetSum fun L _ => summable_sum fun r _ => (hcv_sm i L r).1]
          refine Finset.sum_le_sum fun L _ => ?_
          rw [Summable.tsum_finsetSum fun r _ => (hcv_sm i L r).1]
          refine Finset.sum_le_sum fun r _ => ?_
          rw [(hcv_sm i L r).2]
          exact mul_le_mul (ha_sum (Fin.cons i K) L).2 (hv_single (r.removeNth L))
            (tsum_nonneg fun _ => norm_nonneg _) hα
      _ = (stepMult n q * α) * modeL1 0 v := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            Finset.prod_const, nsmul_eq_mul, stepMult]
          push_cast; ring
      _ = (stepMult n q * α) * ∑ x, ∑' ξ : Freq n, ‖v x ξ‖ := by simp [modeL1]

/-- Single inductive tame-bootstrap step `s → s + 1` using bounded concave weight `concaveW ε`. -/
lemma real_summable_of_sum_le {ι : Type*} {f : ι → ℝ} (c : ℝ) (hf : ∀ i, 0 ≤ f i)
    (hle : ∀ F : Finset ι, ∑ i ∈ F, f i ≤ c) : Summable f := by
  let g : ι → NNReal := fun i => ⟨f i, hf i⟩
  have hts : (∑' i : ι, (g i : ENNReal)) ≤ ENNReal.ofReal c := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    have h1 : (∑ i ∈ F, (g i : ENNReal)) = ENNReal.ofReal (∑ i ∈ F, f i) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hf i]
      exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_eq_coe_nnreal (hf i)).symm
    rw [h1]; exact ENNReal.ofReal_le_ofReal (hle F)
  have hne : (∑' i : ι, (g i : ENNReal)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hts ENNReal.ofReal_lt_top)
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)

lemma wiener_bootstrap_step {n q : ℕ}
    {aHat : (Fin (q + 1) → Fin n) → (Fin (q + 1) → Fin n) → Freq n → ℂ}
    (α : ℕ → ℝ) (hα0 : ∀ s, 0 ≤ α s)
    (ha_sum : ∀ s M L, Summable (fun η => (1 + l1Freq η) ^ s * ‖aHat M L η‖) ∧
      (∑' η, (1 + l1Freq η) ^ s * ‖aHat M L η‖) ≤ α s)
    (hsmall : stepMult n q * α 0 ≤ 1 / 2)
    {rhs c : (Fin q → Fin n) → Freq n → ℂ}
    (hrhs_sum : ∀ s K, Summable fun ξ => (1 + l1Freq ξ) ^ s * ‖rhs K ξ‖)
    (hc_sum0 : ∀ K, Summable fun ξ => ‖c K ξ‖)
    (hc_fix : ∀ K ξ, c K ξ = rhs K ξ + stepOp aHat c K ξ)
    (s : ℕ) (hcs : ∀ K, Summable fun ξ => (1 + l1Freq ξ) ^ s * ‖c K ξ‖) :
    (∀ K, Summable fun ξ => (1 + l1Freq ξ) ^ (s + 1) * ‖c K ξ‖) ∧
      modeL1 (s + 1) c ≤ 2 * (modeL1 (s + 1) rhs +
        ((s + 1 : ℕ) : ℝ) * (stepMult n q * α (s + 1)) * modeL1 s c) := by
  have ha0 : ∀ M L, Summable (fun η => ‖aHat M L η‖) ∧ (∑' η, ‖aHat M L η‖) ≤ α 0 :=
    fun M L => by simpa using ha_sum 0 M L
  let B : ℝ := modeL1 (s + 1) rhs +
    ((s + 1 : ℕ) : ℝ) * (stepMult n q * α (s + 1)) * modeL1 s c
  have hB_eps : ∀ {ε : ℝ}, 0 < ε →
      (∑ K : Fin q → Fin n,
        ∑' ξ : Freq n, (1 + concaveW ε (l1Freq ξ)) ^ (s + 1) * ‖c K ξ‖) ≤ 2 * B := by
    intro ε hε
    obtain ⟨hw0, hwle, hwtop, _, _⟩ := concaveW_props hε
    let wt : Freq n → ℝ := fun ξ => (1 + concaveW ε (l1Freq ξ)) ^ (s + 1)
    have hwt_nn : ∀ ξ, 0 ≤ wt ξ := fun ξ => pow_nonneg (by linarith [hw0 _ (l1Freq_nonneg ξ)]) _
    have hwt_bd : ∀ ξ, wt ξ ≤ (1 + ε⁻¹) ^ (s + 1) := fun ξ =>
      pow_le_pow_left₀ (by linarith [hw0 _ (l1Freq_nonneg ξ)])
        (by linarith [hwtop _ (l1Freq_nonneg ξ)]) _
    have hwt_le : ∀ ξ, wt ξ ≤ (1 + l1Freq ξ) ^ (s + 1) := fun ξ =>
      pow_le_pow_left₀ (by linarith [hw0 _ (l1Freq_nonneg ξ)])
        (by linarith [hwle _ (l1Freq_nonneg ξ)]) _
    have hwc_sum : ∀ K, Summable fun ξ => wt ξ * ‖c K ξ‖ := fun K =>
      Summable.of_nonneg_of_le (fun ξ => mul_nonneg (hwt_nn ξ) (norm_nonneg _))
        (fun ξ => mul_le_mul_of_nonneg_right (hwt_bd ξ) (norm_nonneg _))
        ((hc_sum0 K).mul_left _)
    let W : ℝ := ∑ K : Fin q → Fin n, ∑' ξ : Freq n, wt ξ * ‖c K ξ‖
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun K _ =>
      tsum_nonneg fun ξ => mul_nonneg (hwt_nn ξ) (norm_nonneg _)
    have hW_single : ∀ K', (∑' ζ, wt ζ * ‖c K' ζ‖) ≤ W := fun K' =>
      Finset.single_le_sum (fun K _ => tsum_nonneg fun ξ => mul_nonneg (hwt_nn ξ) (norm_nonneg _))
        (Finset.mem_univ K')
    have hcs_single : ∀ K', (∑' ζ, (1 + l1Freq ζ) ^ s * ‖c K' ζ‖) ≤ modeL1 s c := fun K' =>
      Finset.single_le_sum (f := fun K : Fin q → Fin n => ∑' ζ, (1 + l1Freq ζ) ^ s *
        ‖c K ζ‖) (fun K _ => tsum_nonneg fun ξ =>
        mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg ξ]) s) (norm_nonneg _)) (Finset.mem_univ
        K')
    have hstep_wt : W ≤ modeL1 (s + 1) rhs + (stepMult n q * α 0) * W +
        ((s + 1 : ℕ) : ℝ) * (stepMult n q * α (s + 1)) * modeL1 s c := by
      have hK : ∀ K, (∑' ξ, wt ξ * ‖c K ξ‖) ≤
          (∑' ξ, (1 + l1Freq ξ) ^ (s + 1) * ‖rhs K ξ‖) +
          (∑ i : Fin n, ∑ L : Fin (q + 1) → Fin n, ∑ r : Fin (q + 1),
            (α 0 * W + ((s + 1 : ℕ) : ℝ) * α (s + 1) * modeL1 s c)) := by
        intro K
        let c1 := fun (i : Fin n) (L : Fin (q + 1) → Fin n) (r : Fin (q + 1)) =>
          conv_l1_le (fun _ => norm_nonneg _)
            (fun ζ => mul_nonneg (hwt_nn ζ) (norm_nonneg _))
            (ha0 (Fin.cons i K) L).1 (hwc_sum (r.removeNth L))
        let c2 := fun (i : Fin n) (L : Fin (q + 1) → Fin n) (r : Fin (q + 1)) =>
          conv_l1_le (a := fun η => (1 + l1Freq η) ^ (s + 1) * ‖aHat (Fin.cons i K) L η‖)
            (b := fun ζ => (1 + l1Freq ζ) ^ s * ‖c (r.removeNth L) ζ‖)
            (fun η => mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg η]) _) (norm_nonneg _))
              (fun ζ => mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg ζ]) _) (norm_nonneg _))
            (ha_sum (s + 1) (Fin.cons i K) L).1 (hcs (r.removeNth L))
        have hpt : ∀ ξ : Freq n, wt ξ * ‖c K ξ‖ ≤
            (1 + l1Freq ξ) ^ (s + 1) * ‖rhs K ξ‖ +
            ∑ i : Fin n, ∑ L : Fin (q + 1) → Fin n, ∑ r : Fin (q + 1),
              ((∑' ζ, ‖aHat (Fin.cons i K) L (ξ - ζ)‖ * (wt ζ * ‖c (r.removeNth L) ζ‖)) +
               ((s + 1 : ℕ) : ℝ) * (∑' ζ,
                  ((1 + l1Freq (ξ - ζ)) ^ (s + 1) * ‖aHat (Fin.cons i K) L (ξ - ζ)‖) *
                  ((1 + l1Freq ζ) ^ s * ‖c (r.removeNth L) ζ‖))) := by
          intro ξ
          have htri : wt ξ * ‖c K ξ‖ ≤
              (1 + l1Freq ξ) ^ (s + 1) * ‖rhs K ξ‖ + wt ξ * ‖stepOp aHat c K ξ‖ := by
            rw [hc_fix K ξ]
            have h1 := mul_le_mul_of_nonneg_left (norm_add_le (rhs K ξ) (stepOp aHat c K ξ))
              (hwt_nn ξ)
            have h2 := mul_le_mul_of_nonneg_right (hwt_le ξ) (norm_nonneg (rhs K ξ))
            linarith
          refine htri.trans (add_le_add le_rfl ?_)
          unfold stepOp
          split_ifs
          · rw [norm_zero, mul_zero]
            exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun L _ =>
              Finset.sum_nonneg fun r _ => add_nonneg
                (tsum_nonneg fun ζ =>
                  mul_nonneg (norm_nonneg _) (mul_nonneg (hwt_nn ζ) (norm_nonneg _)))
                (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun ζ =>
                  mul_nonneg (mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg (ξ -
                  ζ)]) _) (norm_nonneg _)) (mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg ζ])
                  _) (norm_nonneg _))))
          · rw [norm_neg]
            have hst : ‖∑ i : Fin n, rieszMult i ξ *
                ∑ L : Fin (q + 1) → Fin n, ∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) *
                  ∑' ζ : Freq n, aHat (Fin.cons i K) L (ξ - ζ) * rieszMult (L r) ζ *
                    c (r.removeNth L) ζ‖ ≤
                ∑ i : Fin n, ∑ L : Fin (q + 1) → Fin n, ∑ r : Fin (q + 1),
                  ∑' ζ : Freq n, ‖aHat (Fin.cons i K) L (ξ - ζ)‖ * ‖c (r.removeNth L) ζ‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              rw [norm_mul]
              refine (mul_le_of_le_one_left (norm_nonneg _) (norm_rieszMult_le_one i ξ)).trans ?_
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => ?_)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
              rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
              have hcv := (conv_l1_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
                (ha0 (Fin.cons i K) L).1 (hc_sum0 (r.removeNth L))).1 ξ
              have hbd : ∀ ζ,
                  ‖aHat (Fin.cons i K) L (ξ - ζ) * rieszMult (L r) ζ * c (r.removeNth L) ζ‖ ≤
                    ‖aHat (Fin.cons i K) L (ξ - ζ)‖ * ‖c (r.removeNth L) ζ‖ := fun ζ => by
                rw [norm_mul, norm_mul]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right (norm_nonneg _) (norm_rieszMult_le_one _ _))
                  (norm_nonneg _)
              have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hcv
              exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hbd hcv)
            refine (mul_le_mul_of_nonneg_left hst (hwt_nn ξ)).trans ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun L _ =>
              Finset.sum_le_sum fun r _ => ?_
            rw [← tsum_mul_left]
            have hs_lhs := ((conv_l1_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
              (ha0 (Fin.cons i K) L).1 (hc_sum0 (r.removeNth L))).1 ξ).mul_left (wt ξ)
            have hs_rhs := ((c1 i L r).1 ξ).add (((c2 i L r).1 ξ).mul_left ((s + 1 : ℕ) : ℝ))
            refine (hs_lhs.tsum_le_tsum (fun ζ => ?_) hs_rhs).trans
              (le_of_eq ((((c1 i L r).1 ξ).tsum_add (((c2 i L r).1 ξ).mul_left ((s +
                1 : ℕ) : ℝ))).trans (by rw [tsum_mul_left])))
            have htame := tame_freq_weight_le s hε ξ ζ
            have hmul := mul_le_mul_of_nonneg_right htame
              (mul_nonneg (norm_nonneg (aHat (Fin.cons i K) L (ξ - ζ)))
                (norm_nonneg (c (r.removeNth L) ζ)))
            linarith [show wt ξ * (‖aHat (Fin.cons i K) L (ξ - ζ)‖ * ‖c (r.removeNth L) ζ‖) =
                (1 + concaveW ε (l1Freq ξ)) ^ (s + 1) *
                  (‖aHat (Fin.cons i K) L (ξ - ζ)‖ * ‖c (r.removeNth L) ζ‖) from rfl,
              show ‖aHat (Fin.cons i K) L (ξ - ζ)‖ * (wt ζ * ‖c (r.removeNth L) ζ‖) +
                ((s + 1 : ℕ) : ℝ) * (((1 + l1Freq (ξ - ζ)) ^ (s + 1) *
                  ‖aHat (Fin.cons i K) L (ξ - ζ)‖) *
                  ((1 + l1Freq ζ) ^ s * ‖c (r.removeNth L) ζ‖)) =
                ((1 + concaveW ε (l1Freq ζ)) ^ (s + 1) +
                  ((s + 1 : ℕ) : ℝ) * (1 + l1Freq (ξ - ζ)) ^ (s + 1) * (1 + l1Freq ζ) ^ s) *
                  (‖aHat (Fin.cons i K) L (ξ - ζ)‖ * ‖c (r.removeNth L) ζ‖) by ring]
        have hsm_inner : ∀ (i : Fin n) (L : Fin (q + 1) → Fin n) (r : Fin (q + 1)),
          Summable fun ξ : Freq n =>
            (∑' ζ, ‖aHat (Fin.cons i K) L (ξ - ζ)‖ * (wt ζ * ‖c (r.removeNth L) ζ‖)) +
            ((s + 1 : ℕ) : ℝ) * (∑' ζ,
              ((1 + l1Freq (ξ - ζ)) ^ (s + 1) * ‖aHat (Fin.cons i K) L (ξ - ζ)‖) *
              ((1 + l1Freq ζ) ^ s * ‖c (r.removeNth L) ζ‖)) :=
          fun i L r => (c1 i L r).2.1.add ((c2 i L r).2.1.mul_left _)
        have hsm_3 : Summable fun ξ : Freq n => ∑ i : Fin n, ∑ L : Fin (q + 1) → Fin n,
          ∑ r : Fin (q + 1), ((∑' ζ, ‖aHat (Fin.cons i K) L (ξ - ζ)‖ * (wt ζ *
          ‖c (r.removeNth L) ζ‖)) + ((s + 1 : ℕ) : ℝ) * (∑' ζ, ((1 + l1Freq (ξ - ζ)) ^ (s + 1) *
          ‖aHat (Fin.cons i K) L (ξ - ζ)‖) * ((1 + l1Freq ζ) ^ s * ‖c (r.removeNth L) ζ‖))) :=
          summable_sum fun i _ => summable_sum fun L _ => summable_sum fun r _ => hsm_inner i L r
        have hsm_rhs := (hrhs_sum (s + 1) K).add hsm_3
        refine ((hwc_sum K).tsum_le_tsum hpt hsm_rhs).trans ?_
        rw [(hrhs_sum (s + 1) K).tsum_add hsm_3]
        refine add_le_add le_rfl ?_
        rw [Summable.tsum_finsetSum fun i _ => summable_sum fun L _ =>
          summable_sum fun r _ => hsm_inner i L r]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Summable.tsum_finsetSum fun L _ => summable_sum fun r _ => hsm_inner i L r]
        refine Finset.sum_le_sum fun L _ => ?_
        rw [Summable.tsum_finsetSum fun r _ => hsm_inner i L r]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [((c1 i L r).2.1).tsum_add (((c2 i L r).2.1).mul_left _), tsum_mul_left,
          (c1 i L r).2.2, (c2 i L r).2.2]
        have hpart1 : (∑' η, ‖aHat (Fin.cons i K) L η‖) *
            (∑' ζ, wt ζ * ‖c (r.removeNth L) ζ‖) ≤ α 0 * W :=
          mul_le_mul (ha0 (Fin.cons i K) L).2 (hW_single _)
            (tsum_nonneg fun _ => mul_nonneg (hwt_nn _) (norm_nonneg _)) (hα0 0)
        have hpart2 : (∑' η, (1 + l1Freq η) ^ (s + 1) * ‖aHat (Fin.cons i K) L η‖) *
            (∑' ζ, (1 + l1Freq ζ) ^ s * ‖c (r.removeNth L) ζ‖) ≤
            α (s + 1) * modeL1 s c :=
          mul_le_mul (ha_sum (s + 1) (Fin.cons i K) L).2 (hcs_single (r.removeNth L))
            (tsum_nonneg fun ζ =>
              mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg ζ]) s) (norm_nonneg _))
            (hα0 (s + 1))
        have hsnn : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        push_cast at hsnn ⊢; nlinarith
      calc W ≤ ∑ K : Fin q → Fin n,
            ((∑' ξ, (1 + l1Freq ξ) ^ (s + 1) * ‖rhs K ξ‖) +
              ∑ _i : Fin n, ∑ _L : Fin (q + 1) → Fin n, ∑ _r : Fin (q + 1),
                (α 0 * W + ((s + 1 : ℕ) : ℝ) * α (s + 1) * modeL1 s c)) :=
            Finset.sum_le_sum fun K _ => hK K
        _ = modeL1 (s + 1) rhs + (stepMult n q * α 0) * W +
            ((s + 1 : ℕ) : ℝ) * (stepMult n q * α (s + 1)) * modeL1 s c := by
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
              Finset.prod_const, nsmul_eq_mul, stepMult, modeL1]
            push_cast; ring
    have hhalf : (stepMult n q * α 0) * W ≤ (1 / 2 : ℝ) * W :=
      mul_le_mul_of_nonneg_right hsmall hW_nn
    have hW_le : W ≤ B + (1 / 2 : ℝ) * W := by dsimp only [B]; linarith
    linarith
  -- Let `ε → 0⁺` on every finite subset `F : Finset (Freq n)`
  have hfin : ∀ F : Finset (Freq n),
      (∑ K : Fin q → Fin n, ∑ ξ ∈ F, (1 + l1Freq ξ) ^ (s + 1) * ‖c K ξ‖) ≤ 2 * B := by
    intro F
    have htend : Tendsto (fun ε : ℝ =>
        ∑ K : Fin q → Fin n, ∑ ξ ∈ F,
          (1 + concaveW ε (l1Freq ξ)) ^ (s + 1) * ‖c K ξ‖)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ K : Fin q → Fin n, ∑ ξ ∈ F, (1 + l1Freq ξ) ^ (s + 1) * ‖c K ξ‖)) := by
      refine tendsto_finsetSum _ fun K _ => tendsto_finsetSum _ fun ξ _ => ?_
      have h1 : Tendsto (fun ε : ℝ => 1 + concaveW ε (l1Freq ξ))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 + l1Freq ξ)) := by
        unfold concaveW
        have hc : ContinuousAt (fun ε : ℝ => 1 + l1Freq ξ / (1 + ε * l1Freq ξ)) 0 := by
          refine continuousAt_const.add (continuousAt_const.div ?_ (by simp))
          exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact (h1.pow (s + 1)).mul tendsto_const_nhds
    refine le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => ?_)
    have hε' : 0 < ε := hε
    obtain ⟨hw0, _, hwtop, _, _⟩ := concaveW_props hε'
    have hwc : ∀ K, Summable fun ξ =>
        (1 + concaveW ε (l1Freq ξ)) ^ (s + 1) * ‖c K ξ‖ := fun K =>
      Summable.of_nonneg_of_le
        (fun ξ => mul_nonneg (pow_nonneg (by linarith [hw0 _ (l1Freq_nonneg ξ)]) _) (norm_nonneg _))
        (fun ξ => mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by linarith [hw0 _ (l1Freq_nonneg ξ)])
            (by linarith [hwtop (l1Freq ξ) (l1Freq_nonneg ξ)] :
              1 + concaveW ε (l1Freq ξ) ≤ 1 + ε⁻¹) (s + 1)) (norm_nonneg _))
        ((hc_sum0 K).mul_left ((1 + ε⁻¹) ^ (s + 1)))
    exact (Finset.sum_le_sum fun K _ => (hwc K).sum_le_tsum F fun ξ _ =>
      mul_nonneg (pow_nonneg (by linarith [hw0 _ (l1Freq_nonneg ξ)]) _) (norm_nonneg _)).trans
      (hB_eps hε')
  have hnn1 : ∀ K (ξ : Freq n), 0 ≤ (1 + l1Freq ξ) ^ (s + 1) * ‖c K ξ‖ := fun K ξ =>
    mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg ξ]) _) (norm_nonneg _)
  have hcs1 : ∀ K, Summable fun ξ => (1 + l1Freq ξ) ^ (s + 1) * ‖c K ξ‖ := fun K =>
    real_summable_of_sum_le (2 * B) (hnn1 K) fun F =>
      (Finset.single_le_sum (f := fun K' : Fin q → Fin n => ∑ ξ ∈ F, (1 + l1Freq ξ) ^ (s + 1) *
        ‖c K' ξ‖)
        (fun K' _ => Finset.sum_nonneg fun ξ _ => hnn1 K' ξ)
        (Finset.mem_univ K)).trans (hfin F)
  refine ⟨hcs1, ?_⟩
  change (∑ K, ∑' ξ, (1 + l1Freq ξ) ^ (s + 1) * ‖c K ξ‖) ≤ 2 * B
  have hprod_s : Summable fun p : (Fin q → Fin n) × Freq n =>
      (1 + l1Freq p.2) ^ (s + 1) * ‖c p.1 p.2‖ :=
    (summable_prod_of_nonneg fun p => hnn1 p.1 p.2).mpr ⟨hcs1, (hasSum_fintype _).summable⟩
  have hft : (∑ K : Fin q → Fin n, ∑' ξ : Freq n, (1 + l1Freq ξ) ^ (s + 1) * ‖c K ξ‖) =
    ∑' p : (Fin q → Fin n) × Freq n, (1 + l1Freq p.2) ^ (s + 1) * ‖c p.1 p.2‖ :=
    by rw [hprod_s.tsum_prod, tsum_fintype]
  rw [hft]
  refine hprod_s.tsum_le_of_sum_le fun G => ?_
  let F : Finset (Freq n) := G.image Prod.snd
  have hsub : G ⊆ (Finset.univ : Finset (Fin q → Fin n)) ×ˢ F :=
    fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ p.1, Finset.mem_image_of_mem _ hp⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hnn1 p.1 p.2).trans ?_
  rw [Finset.sum_product]
  exact hfin F

/-- Complete Neumann-series fixed point + tame `C^∞` bootstrap for `c = rhs + stepOp aHat c`. -/
private lemma tsum_swap_nat_freq {α β : Type*} (g : α → β → ℂ)
    (hpr : Summable fun p : α × β => g p.1 p.2) :
    (∑' a : α, ∑' b : β, g a b) = ∑' b : β, ∑' a : α, g a b := by
  have hsw : Summable fun p : β × α => g p.2 p.1 :=
    hpr.comp_injective (Equiv.prodComm β α).injective
  calc (∑' a : α, ∑' b : β, g a b)
      = ∑' p : α × β, g p.1 p.2 := hpr.tsum_prod.symm
    _ = ∑' p : β × α, g p.2 p.1 :=
        ((Equiv.prodComm β α).tsum_eq (fun p : α × β => g p.1 p.2)).symm
    _ = ∑' b : β, ∑' a : α, g a b := hsw.tsum_prod

private lemma stepOp_tsum_iter {n q : ℕ}
    (aHat : (Fin (q + 1) → Fin n) → (Fin (q + 1) → Fin n) → Freq n → ℂ)
    (α0 : ℝ) (hα0 : 0 ≤ α0)
    (ha0 : ∀ M L, Summable (fun η => ‖aHat M L η‖) ∧ (∑' η, ‖aHat M L η‖) ≤ α0)
    (iter : ℕ → (Fin q → Fin n) → Freq n → ℂ)
    (hiter_sum : ∀ m K, Summable fun ξ => ‖iter m K ξ‖)
    (hsum_m : ∀ K, Summable fun m : ℕ => ∑' ξ : Freq n, ‖iter m K ξ‖)
    (K : Fin q → Fin n) (ξ : Freq n) :
    (∑' m : ℕ, stepOp aHat (iter m) K ξ) =
      stepOp aHat (fun K' ζ => ∑' m : ℕ, iter m K' ζ) K ξ := by
  by_cases hξ : ξ = 0
  · simp [stepOp, hξ]
  · simp only [stepOp, if_neg hξ]
    have hsup : ∀ M L η, ‖aHat M L η‖ ≤ α0 := fun M L η =>
      ((ha0 M L).1.le_tsum η fun _ _ => norm_nonneg _).trans (ha0 M L).2
    have hterm_sm : ∀ (i : Fin n) (L : Fin (q + 1) → Fin n) (r : Fin (q + 1)),
        Summable fun p : ℕ × Freq n =>
          aHat (Fin.cons i K) L (ξ - p.2) * rieszMult (L r) p.2 * iter p.1 (r.removeNth L) p.2 := by
      intro i L r
      refine Summable.of_norm ((summable_prod_of_nonneg (f := fun p : ℕ × Freq n =>
        ‖aHat (Fin.cons i K) L (ξ - p.2) * rieszMult (L r) p.2 * iter p.1 (r.removeNth L) p.2‖)
        (fun _ => norm_nonneg _)).mpr ⟨fun m => ?_, ?_⟩)
      · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ζ => ?_)
          ((hiter_sum m (r.removeNth L)).mul_left α0)
        rw [norm_mul, norm_mul]
        exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _)
          (norm_rieszMult_le_one _ _)).trans (hsup _ _ _)) le_rfl (norm_nonneg _) hα0
      · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun m => ?_)
          ((hsum_m (r.removeNth L)).mul_left α0)
        have hle : ∀ ζ, ‖aHat (Fin.cons i K) L (ξ - ζ) * rieszMult (L r) ζ *
            iter m (r.removeNth L) ζ‖ ≤ α0 * ‖iter m (r.removeNth L) ζ‖ := fun ζ => by
          rw [norm_mul, norm_mul]
          exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _)
            (norm_rieszMult_le_one _ _)).trans (hsup _ _ _)) le_rfl (norm_nonneg _) hα0
        have hmaj := (hiter_sum m (r.removeNth L)).mul_left α0
        exact ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hmaj).tsum_le_tsum
          hle hmaj).trans (le_of_eq tsum_mul_left)
    rw [tsum_neg]; congr 1
    rw [Summable.tsum_finsetSum fun i _ => (summable_sum fun L _ => summable_sum fun r _ =>
      (hterm_sm i L r).prod.mul_left _).mul_left _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tsum_mul_left]; congr 1
    rw [Summable.tsum_finsetSum fun L _ => summable_sum fun r _ =>
      (hterm_sm i L r).prod.mul_left _]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Summable.tsum_finsetSum fun r _ => (hterm_sm i L r).prod.mul_left _]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [tsum_mul_left]; congr 1
    rw [tsum_swap_nat_freq _ (hterm_sm i L r)]
    exact tsum_congr fun ζ => by dsimp only; exact tsum_mul_left

lemma wiener_fixedPoint_smooth {n q : ℕ}
    {aHat : (Fin (q + 1) → Fin n) → (Fin (q + 1) → Fin n) → Freq n → ℂ}
    (ha_perm : ∀ M L η (σ : Equiv.Perm (Fin (q + 1))), aHat (M ∘ σ) (L ∘ σ) η = aHat M L η)
    (α : ℕ → ℝ) (hα0 : ∀ s, 0 ≤ α s)
    (ha_sum : ∀ s M L, Summable (fun η => (1 + l1Freq η) ^ s * ‖aHat M L η‖) ∧
      (∑' η, (1 + l1Freq η) ^ s * ‖aHat M L η‖) ≤ α s)
    (hsmall : stepMult n q * α 0 ≤ 1 / 2)
    {rhs : (Fin q → Fin n) → Freq n → ℂ}
    (hrhs_zero : ∀ K, rhs K 0 = 0)
    (hrhs_skew : ∀ ξ, IsSkewC (fun K => rhs K ξ))
    (hrhs_sum : ∀ s K, Summable fun ξ => (1 + l1Freq ξ) ^ s * ‖rhs K ξ‖) :
    ∃ c : (Fin q → Fin n) → Freq n → ℂ,
      (∀ K, c K 0 = 0) ∧
      (∀ ξ, IsSkewC (fun K => c K ξ)) ∧
      (∀ K ξ, c K ξ = rhs K ξ + stepOp aHat c K ξ) ∧
      (∀ s K, Summable fun ξ => (1 + l1Freq ξ) ^ s * ‖c K ξ‖) ∧
      modeL1 0 c ≤ 2 * modeL1 0 rhs ∧
      modeL1 1 c ≤ 2 * (modeL1 1 rhs + (stepMult n q * α 1) * modeL1 0 c) := by
  have ha0 : ∀ M L, Summable (fun η => ‖aHat M L η‖) ∧ (∑' η, ‖aHat M L η‖) ≤ α 0 := fun M L => by
    simpa using ha_sum 0 M L
  have hr0 : ∀ K, Summable fun ξ => ‖rhs K ξ‖ := fun K => by simpa using hrhs_sum 0 K
  let iter : ℕ → (Fin q → Fin n) → Freq n → ℂ := fun m => (stepOp aHat)^[m] rhs
  have hiter : ∀ m : ℕ,
      (∀ K, iter m K 0 = 0) ∧
      (∀ ξ, IsSkewC (fun K => iter m K ξ)) ∧
      (∀ K, Summable fun ξ => ‖iter m K ξ‖) ∧
      modeL1 0 (iter m) ≤ (1 / 2 : ℝ) ^ m * modeL1 0 rhs := by
    intro m
    induction m with
    | zero => exact ⟨hrhs_zero, hrhs_skew, hr0, by simp [iter]⟩
    | succ m ih =>
      have hnext : iter (m + 1) = stepOp aHat (iter m) := Function.iterate_succ_apply' _ m rhs
      rw [hnext]
      obtain ⟨hz, hsk, hsm, hbd⟩ := stepOp_props ha_perm ih.2.1 (hα0 0) ha0 ih.2.2.1
      refine ⟨hz, hsk, hsm, ?_⟩
      have hm0 : 0 ≤ modeL1 0 (iter m) :=
        Finset.sum_nonneg fun K _ => tsum_nonneg fun _ => by positivity
      calc modeL1 0 (stepOp aHat (iter m))
          ≤ (stepMult n q * α 0) * modeL1 0 (iter m) := hbd
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * modeL1 0 rhs) :=
            mul_le_mul hsmall ih.2.2.2 hm0 (by norm_num)
        _ = (1 / 2 : ℝ) ^ (m + 1) * modeL1 0 rhs := by rw [pow_succ']; ring
  have hrhs_nn : 0 ≤ modeL1 0 rhs :=
    Finset.sum_nonneg fun K _ => tsum_nonneg fun _ => by positivity
  have hgeom : Summable fun m : ℕ => (1 / 2 : ℝ) ^ m * modeL1 0 rhs :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hgeom_val : (∑' m : ℕ, (1 / 2 : ℝ) ^ m * modeL1 0 rhs) = 2 * modeL1 0 rhs := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hiter_l1_sum : ∀ K, Summable fun m : ℕ => ∑' ξ : Freq n, ‖iter m K ξ‖ := fun K =>
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
      (fun m => by
        have h1 : (∑' ξ, ‖iter m K ξ‖) ≤ modeL1 0 (iter m) := by
          have : (∑' ξ, ‖iter m K ξ‖) = ∑' ξ, (1 + l1Freq ξ) ^ 0 * ‖iter m K ξ‖ := by simp
          rw [this]
          exact Finset.single_le_sum (f := fun K' : Fin q → Fin n => ∑' ξ, (1 + l1Freq ξ) ^ 0 *
            ‖iter m K' ξ‖)
            (fun K' _ => tsum_nonneg fun _ => by positivity) (Finset.mem_univ K)
        exact h1.trans (hiter m).2.2.2) hgeom
  have hpt_sum : ∀ K ξ, Summable fun m : ℕ => ‖iter m K ξ‖ := fun K ξ =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => (hiter m).2.2.1 K |>.le_tsum ξ fun _ _ => norm_nonneg _) (hiter_l1_sum K)
  let c : (Fin q → Fin n) → Freq n → ℂ := fun K ξ => ∑' m : ℕ, iter m K ξ
  have hc_zero : ∀ K, c K 0 = 0 := fun K => by simp [c, (hiter _).1 K]
  have hc_skew : ∀ ξ, IsSkewC (fun K => c K ξ) := fun ξ K σ => by
    simp only [c, ← tsum_mul_left]
    exact tsum_congr fun m => (hiter m).2.1 ξ K σ
  have hc_sum0 : ∀ K, Summable fun ξ : Freq n => ‖c K ξ‖ := fun K => by
    refine real_summable_of_sum_le (∑' m : ℕ, ∑' ξ : Freq n, ‖iter m K ξ‖) (fun _ =>
      norm_nonneg _) fun F => ?_
    calc ∑ ξ ∈ F, ‖c K ξ‖
        ≤ ∑ ξ ∈ F, ∑' m : ℕ, ‖iter m K ξ‖ :=
          Finset.sum_le_sum fun ξ _ => norm_tsum_le_tsum_norm (hpt_sum K ξ)
      _ = ∑' m : ℕ, ∑ ξ ∈ F, ‖iter m K ξ‖ :=
          (Summable.tsum_finsetSum fun ξ _ => hpt_sum K ξ).symm
      _ ≤ ∑' m : ℕ, ∑' ξ : Freq n, ‖iter m K ξ‖ :=
          (summable_sum fun ξ _ => hpt_sum K ξ).tsum_le_tsum
            (fun m => ((hiter m).2.2.1 K).sum_le_tsum F fun _ _ => norm_nonneg _) (hiter_l1_sum K)
  have hc_l1 : modeL1 0 c ≤ 2 * modeL1 0 rhs := by
    unfold modeL1
    simp only [pow_zero, one_mul]
    have hswap : ∀ F : Finset (Freq n),
        (∑ K : Fin q → Fin n, ∑ ξ ∈ F, ‖c K ξ‖) ≤ 2 * modeL1 0 rhs := fun F => by
      calc ∑ K : Fin q → Fin n, ∑ ξ ∈ F, ‖c K ξ‖
          ≤ ∑ K : Fin q → Fin n, ∑ ξ ∈ F, ∑' m : ℕ, ‖iter m K ξ‖ :=
            Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun ξ _ =>
              norm_tsum_le_tsum_norm (hpt_sum K ξ)
        _ = ∑' m : ℕ, ∑ K : Fin q → Fin n, ∑ ξ ∈ F, ‖iter m K ξ‖ := by
            simp_rw [← Summable.tsum_finsetSum fun ξ _ => hpt_sum _ ξ]
            exact (Summable.tsum_finsetSum fun K _ => summable_sum fun ξ _ => hpt_sum K ξ).symm
        _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m * modeL1 0 rhs := by
            refine (summable_sum fun K _ => summable_sum fun ξ _ => hpt_sum K ξ).tsum_le_tsum
              (fun m => ?_) hgeom
            refine (Finset.sum_le_sum fun K _ => ?_).trans (hiter m).2.2.2
            refine (((hiter m).2.2.1 K).sum_le_tsum F fun _ _ => norm_nonneg _).trans_eq ?_
            simp
        _ = 2 * modeL1 0 rhs := hgeom_val
    -- Pass `F → univ` term by term:
    have hprod_sum : Summable fun p : (Fin q → Fin n) × Freq n => ‖c p.1 p.2‖ :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hc_sum0, (hasSum_fintype _).summable⟩
    have hft : (∑ K : Fin q → Fin n, ∑' ξ : Freq n, ‖c K ξ‖) = ∑' p : (Fin q → Fin n) × Freq n,
      ‖c p.1 p.2‖ := by rw [hprod_sum.tsum_prod, tsum_fintype]
    rw [hft]
    refine hprod_sum.tsum_le_of_sum_le fun G => ?_
    let F : Finset (Freq n) := G.image Prod.snd
    have hsub : G ⊆ (Finset.univ : Finset (Fin q → Fin n)) ×ˢ F :=
      fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ p.1, Finset.mem_image_of_mem _ hp⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans ?_
    rw [Finset.sum_product]
    simpa [modeL1] using hswap F
  -- Fixed-point equation `c K ξ = rhs K ξ + stepOp aHat c K ξ`
  have hc_fix : ∀ K ξ, c K ξ = rhs K ξ + stepOp aHat c K ξ := by
    intro K ξ
    have hsplit := ((hpt_sum K ξ).of_norm).tsum_eq_zero_add
    have hsh : (∑' m : ℕ, iter (m + 1) K ξ) = ∑' m : ℕ, stepOp aHat (iter m) K ξ :=
      tsum_congr fun m => by rw [show iter (m + 1) =
        stepOp aHat (iter m) from Function.iterate_succ_apply' _ m rhs]
    change c K ξ = rhs K ξ + ∑' m : ℕ, iter (m + 1) K ξ at hsplit
    rw [hsplit, hsh]; congr 1
    exact stepOp_tsum_iter aHat (α 0) (hα0 0) (fun M L => by simpa using ha_sum 0 M L) iter
      (fun m K' => (hiter m).2.2.1 K')
      (fun K' => Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
        (fun m => by
          have he : (∑' ζ, ‖iter m K' ζ‖) = ∑' ζ, (1 + l1Freq ζ) ^ 0 * ‖iter m K' ζ‖ := by simp
          rw [he]
          exact (Finset.single_le_sum
            (fun K'' _ => tsum_nonneg fun _ => by positivity) (Finset.mem_univ K')).trans
            (hiter m).2.2.2)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (modeL1 0 rhs))) K ξ
  have hboot := fun (s : ℕ) hcs =>
    wiener_bootstrap_step α hα0 ha_sum hsmall hrhs_sum hc_sum0 hc_fix s hcs
  have hc_all : ∀ s K, Summable fun ξ => (1 + l1Freq ξ) ^ s * ‖c K ξ‖ := by
    intro s
    induction s with
    | zero => intro K; simpa using hc_sum0 K
    | succ s ih => exact (hboot s ih).1
  have hc_l1_1 : modeL1 1 c ≤ 2 * (modeL1 1 rhs + (stepMult n q * α 1) * modeL1 0 c) := by
    have := (hboot 0 (hc_all 0)).2
    simpa using this
  exact ⟨c, hc_zero, hc_skew, hc_fix, hc_all, hc_l1, hc_l1_1⟩

/-! ### Uniform `O(r)` `C^m` estimate via 1D Fundamental Theorem of Calculus in `r` -/

lemma ftc_param_iterPDeriv_bound {n : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {Φ : ℝ × Coord n → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ (Set.Ioo (-r₀) r₀ ×ˢ Set.univ))
    (hzero : ∀ z : Coord n, Φ (0, z) = 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 ≤ r → r ≤ r₀ / 2 → ∀ k ≤ N, ∀ z ∈ cubeSet n,
      |Φ (r, z)| ≤ C * r ∧ ∀ i : Fin n, |iterPDeriv i k (fun w => Φ (r, w)) z| ≤ C * r := by
  let U : Set (ℝ × Coord n) := Set.Ioo (-r₀) r₀ ×ˢ Set.univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hiter_cd : ∀ (i : Fin n) (k : ℕ),
      ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => iterPDeriv i k (fun w => Φ (p.1, w)) p.2) U := by
    intro i k
    induction k with
    | zero => exact hΦ
    | succ k ih =>
      let G : ℝ × Coord n → ℝ := fun p => iterPDeriv i k (fun w => Φ (p.1, w)) p.2
      have hG_fd : ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => fderiv ℝ G p (0, eVec i)) U :=
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), eVec i)).contDiff.comp_contDiffOn
          (ih.fderiv_of_isOpen hU (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)))
      refine hG_fd.congr fun p hp => ?_
      have hGd : DifferentiableAt ℝ G p :=
        (ih.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hins : HasFDerivAt (fun w : Coord n => (p.1, w))
          (ContinuousLinearMap.inr ℝ ℝ (Coord n)) p.2 :=
        (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have hc := (hGd.hasFDerivAt.comp p.2 hins).fderiv
      change (fderiv ℝ (G ∘ fun w => (p.1, w)) p.2) (eVec i) = fderiv ℝ G p (0, eVec i)
      rw [hc]; rfl
  -- General 1D FTC bound for any `Ψ` smooth on `U` with `Ψ (0, z) = 0`:
  have hftc : ∀ {Ψ : ℝ × Coord n → ℝ}, ContDiffOn ℝ ∞ Ψ U → (∀ z, Ψ (0, z) = 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 ≤ r → r ≤ r₀ / 2 → ∀ z ∈ cubeSet n, |Ψ (r, z)| ≤ C * r := by
    intro Ψ hΨ hΨ0
    let dΨ : ℝ × Coord n → ℝ := fun p => fderiv ℝ Ψ p (1, 0)
    have hdΨ : ContDiffOn ℝ ∞ dΨ U :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Coord n))).contDiff.comp_contDiffOn
        (hΨ.fderiv_of_isOpen hU (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))
    let Kset : Set (ℝ × Coord n) := Set.Icc (-(r₀ / 2)) (r₀ / 2) ×ˢ cubeSet n
    have hK_comp : IsCompact Kset := isCompact_Icc.prod (isCompact_cubeSet n)
    have hK_sub : Kset ⊆ U := fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, Set.mem_univ _⟩
    have hK_ne : Kset.Nonempty :=
      ⟨(0, 0), ⟨by linarith, by linarith⟩, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
    obtain ⟨p₀, _, hp₀⟩ := hK_comp.exists_isMaxOn hK_ne (hdΨ.continuousOn.mono hK_sub).abs
    refine ⟨|dΨ p₀|, abs_nonneg _, fun {r} hr0' hrr z hz => ?_⟩
    have hderiv : ∀ t ∈ Set.uIcc 0 r, HasDerivAt (fun s : ℝ => Ψ (s, z)) (dΨ (t, z)) t := by
      intro t ht
      rw [Set.uIcc_of_le hr0'] at ht
      have hmem : (t, z) ∈ U := ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, Set.mem_univ _⟩
      have hd := (hΨ.contDiffAt (hU.mem_nhds hmem)).differentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hins : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : Coord n)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      exact hd.hasFDerivAt.comp_hasDerivAt t hins
    have hint : IntervalIntegrable (fun t => dΨ (t, z)) volume 0 r := by
      refine (ContinuousOn.intervalIntegrable fun t ht => ?_)
      rw [Set.uIcc_of_le hr0'] at ht
      have hmem : (t, z) ∈ U := ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, Set.mem_univ _⟩
      have hpc : ContinuousAt (fun s : ℝ => (s, z)) t :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp (g := dΨ) (f := fun s : ℝ => (s,
        z)) (hdΨ.continuousOn.continuousAt (hU.mem_nhds hmem)) hpc).continuousWithinAt
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hΨ0 z, sub_zero] at heq
    rw [← heq, ← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => dΨ (t, z)) (a :=
      0) (b := r) (C := |dΨ p₀|)
      fun t ht => by
        rw [Set.uIoc_of_le hr0'] at ht
        rw [Real.norm_eq_abs]
        exact hp₀ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hz⟩
    exact hbd.trans_eq (by rw [sub_zero, abs_of_nonneg hr0'])
  obtain ⟨C0, hC0, hbd0⟩ := hftc hΦ hzero
  have hiz : ∀ (i : Fin n) (k : ℕ) (z : Coord n),
      iterPDeriv i k (fun w => Φ (0, w)) z = 0 := by
    intro i k
    induction k with
    | zero => exact hzero
    | succ k ih =>
      intro z
      have hfn : iterPDeriv i k (fun w => Φ (0, w)) = 0 := funext ih
      simp [iterPDeriv, pDeriv, hfn]
  choose Cik hCik0 hbdik using fun (p : Fin (N + 1) × Fin n) =>
    hftc (hiter_cd p.2 p.1.1) (hiz p.2 p.1.1)
  let C : ℝ := C0 + ∑ p : Fin (N + 1) × Fin n, Cik p
  refine ⟨C, add_nonneg hC0 (Finset.sum_nonneg fun p _ => hCik0 p),
    fun {r} hr0' hrr k hk z hz => ⟨?_, fun i => ?_⟩⟩
  · refine (hbd0 hr0' hrr z hz).trans
      (mul_le_mul_of_nonneg_right ?_ hr0')
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hCik0 p)
  · let p : Fin (N + 1) × Fin n := (⟨k, by omega⟩, i)
    refine (hbdik p hr0' hrr z hz).trans (mul_le_mul_of_nonneg_right ?_ hr0')
    have : Cik p ≤ ∑ p' : Fin (N + 1) × Fin n, Cik p' :=
      Finset.single_le_sum (fun p' _ => hCik0 p') (Finset.mem_univ p)
    dsimp only [C]; linarith

/-! ## Section 3: Cutoff metric, smooth local harmonic `0`-jet and `1`-jet approximation -/

private noncomputable def bump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 3 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def bumpND {n : ℕ} (z : Coord n) : ℝ :=
  ∏ i : Fin n, bump1D (z i)

private lemma bumpND_props (n : ℕ) :
    ContDiff ℝ ∞ (bumpND (n := n)) ∧
      (∀ z : Coord n, 0 ≤ bumpND z ∧ bumpND z ≤ 1) ∧
      (∀ z ∈ Metric.closedBall (0 : Coord n) (1 / 4), bumpND z = 1) ∧
      (∀ z : Coord n, 3 / 8 < ‖z‖ → bumpND z = 0) := by
  refine ⟨?_, fun z => ⟨?_, ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
  · have hpr : ∀ S : Finset (Fin n),
        ContDiff ℝ ∞ (fun z : Coord n => ∏ i ∈ S, bump1D (z i)) := fun S =>
      Finset.induction_on S contDiff_const fun a t hat ih => by
        have heq : (fun z : Coord n => ∏ i ∈ insert a t, bump1D (z i)) =
            fun z => bump1D (z a) * ∏ i ∈ t, bump1D (z i) :=
          funext fun z => Finset.prod_insert hat
        rw [heq]
        exact (bump1D.contDiff.comp
          (ContinuousLinearMap.proj (R := ℝ) a : Coord n →L[ℝ] ℝ).contDiff).mul ih
    exact hpr Finset.univ
  · exact Finset.prod_nonneg fun i _ => bump1D.nonneg' (z i)
  · exact Finset.prod_le_one (fun i _ => bump1D.nonneg' (z i)) fun i _ => bump1D.le_one
  · refine Finset.prod_eq_one fun i _ => bump1D.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have h1 : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i
    have h2 : ‖z‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact h1.trans h2
  · have hex : ∃ i : Fin n, 3 / 8 < |z i| := by
      by_contra hall; push Not at hall
      have hle : ‖z‖ ≤ 3 / 8 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
        simpa [Real.norm_eq_abs] using hall i
      linarith
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine bump1D.zero_of_le_dist ?_
    simpa [bump1D, dist_zero_right, Real.norm_eq_abs] using hi.le

private noncomputable def cutMetric {n : ℕ} (h' : MetricCoefficients n) (t : ℝ) (z : Coord n) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 + bumpND z • (h' (t • z) - 1)

private noncomputable def deltaTensor {n k : ℕ} (M L : Fin k → Fin n) : ℝ :=
  ∏ r : Fin k, if M r = L r then (1 : ℝ) else 0

private lemma metricTensor_one {n k : ℕ} (M L : Fin k → Fin n) :
    metricTensor (fun _ : Coord n => (1 : Matrix (Fin n) (Fin n) ℝ)) 0 M L = deltaTensor M L := by
  simp [metricTensor, deltaTensor, Matrix.one_apply]

private lemma cutMetric_setup {n : ℕ} {h' : MetricCoefficients n} {W : Set (Coord n)}
    (hW : IsOpen W) (h0W : 0 ∈ W) (hh' : IsChartMetric h' W) (hh'0 : h' 0 = 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      (∀ {t : ℝ}, |t| < r₀ → ∀ z ∈ Metric.closedBall (0 : Coord n) 1, t • z ∈ W) ∧
      (∀ a b : Fin n, ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => cutMetric h' p.1 p.2 a b)
        (Set.Ioo (-r₀) r₀ ×ˢ Set.univ)) ∧
      (∀ {t : ℝ}, |t| < r₀ → ∀ z : Coord n, (cutMetric h' t z).PosDef) ∧
      (∀ z : Coord n, cutMetric h' 0 z = 1) ∧
      (∀ t : ℝ, ∀ z : Coord n, 3 / 8 < ‖z‖ → cutMetric h' t z = 1) ∧
      (∀ t : ℝ, ∀ z ∈ Metric.closedBall (0 : Coord n) (1 / 4),
        cutMetric h' t z = h' (t • z)) := by
  obtain ⟨hb_cd, hb_01, hb_one, hb_zero⟩ := bumpND_props n
  obtain ⟨δ₁, hδ₁, hballW⟩ := Metric.isOpen_iff.mp hW 0 h0W
  let errFn : Coord n → ℝ := fun w =>
    ∑ a : Fin n, ∑ b : Fin n, |h' w a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b|
  have herr_cont : ContinuousAt errFn 0 := by
    have hc : ContinuousOn errFn W := continuousOn_finsetSum _ fun a _ =>
      continuousOn_finsetSum _ fun b _ => ((hh'.1 a b).continuousOn.sub continuousOn_const).abs
    exact hc.continuousAt (hW.mem_nhds h0W)
  have herr0 : errFn 0 = 0 := by simp [errFn, hh'0]
  have hev : ∀ᶠ w in 𝓝 (0 : Coord n), errFn w < 1 / 2 :=
    herr_cont.tendsto.eventually (by rw [herr0]; exact Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨δ₂, hδ₂, hballE⟩ := Metric.eventually_nhds_iff.mp hev
  let r₀ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hr₀ : 0 < r₀ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hmemW : ∀ {t : ℝ}, |t| < r₀ → ∀ z ∈ Metric.closedBall (0 : Coord n) 1, t • z ∈ W := by
    intro t ht z hz
    apply hballW
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have htr : |t| < δ₁ / 2 := lt_of_lt_of_le ht (min_le_left _ _)
    nlinarith [abs_nonneg t, norm_nonneg z]
  have hmemE : ∀ {t : ℝ}, |t| < r₀ → ∀ z ∈ Metric.closedBall (0 : Coord n) 1,
      errFn (t • z) < 1 / 2 := by
    intro t ht z hz
    apply hballE
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have htr : |t| < δ₂ / 2 := lt_of_lt_of_le ht (min_le_right _ _)
    nlinarith [abs_nonneg t, norm_nonneg z]
  refine ⟨r₀, hr₀, hmemW, fun a b => ?_, fun {t} ht z => ?_,
    fun z => by simp [cutMetric, hh'0],
    fun t z hz => by simp [cutMetric, hb_zero z hz],
    fun t z hz => by simp [cutMetric, hb_one z hz]⟩
  · intro p hp
    by_cases hz : ‖p.2‖ < 1
    · let O₁ : Set (ℝ × Coord n) := Set.Ioo (-r₀) r₀ ×ˢ Metric.ball (0 : Coord n) 1
      have hO₁ : IsOpen O₁ := isOpen_Ioo.prod Metric.isOpen_ball
      have hp₁ : p ∈ O₁ := ⟨hp.1, by simpa [Metric.mem_ball, dist_zero_right] using hz⟩
      have hsm : ContDiff ℝ ∞ (fun q : ℝ × Coord n => q.1 • q.2) :=
        contDiff_fst.smul contDiff_snd
      have hmaps : MapsTo (fun q : ℝ × Coord n => q.1 • q.2) O₁ W := fun q hq =>
        hmemW (abs_lt.mpr hq.1) q.2 (Metric.ball_subset_closedBall hq.2)
      have hcd₁ : ContDiffOn ℝ ∞ (fun q : ℝ × Coord n => cutMetric h' q.1 q.2 a b) O₁ := by
        have hexp : (fun q : ℝ × Coord n => cutMetric h' q.1 q.2 a b) = fun q =>
            (1 : Matrix (Fin n) (Fin n) ℝ) a b +
              bumpND q.2 * (h' (q.1 • q.2) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b) := rfl
        rw [hexp]
        exact contDiffOn_const.add ((hb_cd.comp contDiff_snd).contDiffOn.mul
          (((hh'.1 a b).comp hsm.contDiffOn hmaps).sub contDiffOn_const))
      exact (hcd₁.contDiffAt (hO₁.mem_nhds hp₁)).contDiffWithinAt
    · have hz' : (3 / 8 : ℝ) < ‖p.2‖ := by linarith
      let O₂ : Set (ℝ × Coord n) := Set.Ioo (-r₀) r₀ ×ˢ {w : Coord n | (3 / 8 : ℝ) < ‖w‖}
      have hO₂ : IsOpen O₂ := isOpen_Ioo.prod (isOpen_lt continuous_const continuous_norm)
      have hp₂ : p ∈ O₂ := ⟨hp.1, hz'⟩
      have hcd₂ : ContDiffOn ℝ ∞ (fun q : ℝ × Coord n => cutMetric h' q.1 q.2 a b) O₂ :=
        (contDiffOn_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) a b)).congr fun q hq => by
          simp [cutMetric, hb_zero q.2 hq.2]
      exact (hcd₂.contDiffAt (hO₂.mem_nhds hp₂)).contDiffWithinAt
  · by_cases hz : 3 / 8 < ‖z‖
    · rw [show cutMetric h' t z = 1 by simp [cutMetric, hb_zero z hz]]
      exact Matrix.PosDef.one
    · push Not at hz
      have hz1 : z ∈ Metric.closedBall (0 : Coord n) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hsym : (cutMetric h' t z).IsHermitian := by
        ext a b
        have hhs : h' (t • z) b a = h' (t • z) a b :=
          congrFun (congrFun (hh'.2 _ (hmemW ht z hz1)).isHermitian.eq a) b
        simp [cutMetric, Matrix.one_apply, hhs, eq_comm]
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun v hv => ?_⟩
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hex_i : ∃ i₀ : Fin n, ‖v‖ = |v i₀| := by
        have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
          rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with he | hne
          · exfalso; exact hv (funext fun i =>
            False.elim (Finset.notMem_empty i (he ▸ Finset.mem_univ i)))
          · exact hne
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |v i|) hne
        refine ⟨i₀, le_antisymm ?_ (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i₀)⟩
        exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => by
          simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hv_sq : ‖v‖ ^ 2 ≤ ∑ a : Fin n, v a ^ 2 := by
        have h1 : ‖v‖ ^ 2 = v i₀ ^ 2 := by rw [hi₀, sq_abs]
        rw [h1]
        exact Finset.single_le_sum (fun a _ => sq_nonneg (v a)) (Finset.mem_univ i₀)
      have herr_bd : |∑ a : Fin n, ∑ b : Fin n,
          v a * (bumpND z * (h' (t • z) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b)) * v b| ≤
          (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine ((Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _).trans ?_)
        have hterm : ∀ a b : Fin n,
            |v a * (bumpND z * (h' (t • z) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b)) * v b| ≤
              ‖v‖ ^ 2 * |h' (t • z) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b| := fun a b => by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hb_01 z).1]
          have hva : |v a| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v a
          have hvb : |v b| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v b
          have hbm : bumpND z * |h' (t • z) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤
              |h' (t • z) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b| :=
            mul_le_of_le_one_left (abs_nonneg _) (hb_01 z).2
          have h1 : |v a| * |v b| ≤ ‖v‖ ^ 2 := by
            rw [sq]; exact mul_le_mul hva hvb (abs_nonneg _) hnv.le
          calc |v a| * (bumpND z * |h' (t • z) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b|) * |v b|
              = (|v a| * |v b|) *
                  (bumpND z * |h' (t • z) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b|) := by ring
            _ ≤ ‖v‖ ^ 2 * |h' (t • z) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b| :=
                mul_le_mul h1 hbm (mul_nonneg (hb_01 z).1 (abs_nonneg _)) (sq_nonneg _)
        calc ∑ a : Fin n, ∑ b : Fin n,
              |v a * (bumpND z * (h' (t • z) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b)) * v b|
            ≤ ∑ a : Fin n, ∑ b : Fin n,
                ‖v‖ ^ 2 * |h' (t • z) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b| :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
          _ = ‖v‖ ^ 2 * errFn (t • z) := by simp [errFn, Finset.mul_sum]
          _ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
              have he := (hmemE ht z hz1).le
              nlinarith [sq_nonneg ‖v‖]
      have hexpand : star v ⬝ᵥ (cutMetric h' t z *ᵥ v) =
          (∑ a : Fin n, v a ^ 2) + ∑ a : Fin n, ∑ b : Fin n,
            v a * (bumpND z * (h' (t • z) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b)) * v b := by
        have h1 : ∀ a : Fin n, (cutMetric h' t z *ᵥ v) a =
            v a + ∑ b : Fin n, bumpND z * (h' (t • z) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b) *
              v b := fun a => by
          simp [Matrix.mulVec, dotProduct, cutMetric, Matrix.one_apply, add_mul,
            Finset.sum_add_distrib, mul_assoc]
        simp only [star_trivial, dotProduct, h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => (sq (v a)).symm
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hexpand]
      have hlow := neg_le_of_abs_le herr_bd
      nlinarith [sq_pos_of_pos hnv]

/-- Smoothness of `metricTensor` on a parameter × space open set. -/
private lemma contDiffOn_param_metricTensor {n k : ℕ} {r₀ : ℝ}
    {H : ℝ → Coord n → Matrix (Fin n) (Fin n) ℝ}
    (hH_cd : ∀ a b : Fin n,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => H p.1 p.2 a b) (Set.Ioo (-r₀) r₀ ×ˢ Set.univ))
    (hH_pd : ∀ {t : ℝ}, |t| < r₀ → ∀ z : Coord n, (H t z).PosDef)
    (M L : Fin k → Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => metricTensor (H p.1) p.2 M L)
      (Set.Ioo (-r₀) r₀ ×ˢ Set.univ) := by
  let U : Set (ℝ × Coord n) := Set.Ioo (-r₀) r₀ ×ˢ Set.univ
  have hprod_cd : ∀ {ι : Type} (S : Finset ι) (g : ι → ℝ × Coord n → ℝ),
      (∀ i ∈ S, ContDiffOn ℝ ∞ (g i) U) → ContDiffOn ℝ ∞ (fun p => ∏ i ∈ S, g i p) U := by
    intro ι S g
    classical
    refine Finset.induction_on S (fun _ => contDiffOn_const) fun a s has ih hs => ?_
    have heq : (fun p => ∏ i ∈ insert a s, g i p) = fun p => g a p * ∏ i ∈ s, g i p :=
      funext fun p => Finset.prod_insert has
    rw [heq]
    exact (hs a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))
  have hdet_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => (H p.1 p.2).det) U := by
    have hexp : (fun p : ℝ × Coord n => (H p.1 p.2).det) = fun p =>
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n, H p.1 p.2 (σ i) i := by
      ext p; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hexp]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (hprod_cd Finset.univ _ fun i _ => hH_cd (σ i) i)
  have hdet_ne : ∀ p ∈ U, (H p.1 p.2).det ≠ 0 := fun p hp =>
    (hH_pd (abs_lt.mpr hp.1) p.2).det_pos.ne'
  have hsqrt_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => Real.sqrt (H p.1 p.2).det) U :=
    fun p hp => (hdet_cd p hp).sqrt (hdet_ne p hp)
  have hinv_cd : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => (H p.1 p.2)⁻¹ a b) U := by
    intro a b
    have hadj : ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => (H p.1 p.2).adjugate a b) U := by
      have hexp : (fun p : ℝ × Coord n => (H p.1 p.2).adjugate a b) = fun p =>
          ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin n, Matrix.updateRow (H p.1 p.2) b (Pi.single a 1) (σ i) i := by
        ext p; simp [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [hexp]
      refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (hprod_cd Finset.univ _ fun i _ => ?_)
      by_cases h : σ i = b
      · have hc : (fun p : ℝ × Coord n =>
            Matrix.updateRow (H p.1 p.2) b (Pi.single a 1) (σ i) i) =
            fun _ => (Pi.single a (1 : ℝ) : Coord n) i := by
          ext p; rw [h, Matrix.updateRow_self]
        rw [hc]; exact contDiffOn_const
      · have hc : (fun p : ℝ × Coord n =>
            Matrix.updateRow (H p.1 p.2) b (Pi.single a 1) (σ i) i) =
            fun p => H p.1 p.2 (σ i) i := by
          ext p; rw [Matrix.updateRow_ne h]
        rw [hc]; exact hH_cd (σ i) i
    have hexp : (fun p : ℝ × Coord n => (H p.1 p.2)⁻¹ a b) =
        fun p => ((H p.1 p.2).det)⁻¹ * (H p.1 p.2).adjugate a b := by
      ext p; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hexp]
    exact (hdet_cd.inv hdet_ne).mul hadj
  exact hsqrt_cd.mul (hprod_cd Finset.univ _ fun r _ => hinv_cd (M r) (L r))

private lemma evalSeries_re_pDeriv {n : ℕ} {b : Freq n → ℂ}
    (hb : Summable fun ξ : Freq n => (1 + l1Freq ξ) * ‖b ξ‖)
    (i : Fin n) (z : Coord n) :
    pDeriv i (fun w => (evalSeries b w).re) z =
      (evalSeries (fun ξ => 2 * Real.pi * Complex.I * (ξ i : ℂ) * b ξ) z).re := by
  have hb0 : Summable fun ξ : Freq n => ‖b ξ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun ξ => by
        have h1 : (1 : ℝ) ≤ 1 + l1Freq ξ := by linarith [l1Freq_nonneg ξ]
        exact (one_mul ‖b ξ‖).symm.le.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) hb
  have hd : DifferentiableAt ℝ (evalSeries b) z :=
    (hasFDerivAt_tsum_of_isPreconnected (f := fun ξ w => b ξ * expMode ξ w)
      (u := fun ξ => (2 * Real.pi) * ((1 + l1Freq ξ) * ‖b ξ‖))
      (hb.mul_left (2 * Real.pi)) isOpen_univ isPreconnected_univ
      (fun ξ w _ => (hasFDerivAt_expMode ξ w).const_mul (b ξ))
      (fun ξ w _ => by
        let df : Coord n →L[ℝ] ℂ :=
          (b ξ) • ((2 * (Real.pi : ℂ) * Complex.I * expMode ξ w) •
            (Complex.ofRealCLM.comp (phaseCLM ξ)))
        change ‖df‖ ≤ _
        refine ContinuousLinearMap.opNorm_le_bound df
          (mul_nonneg (mul_pos two_pos Real.pi_pos).le
            (mul_nonneg (by linarith [l1Freq_nonneg ξ]) (norm_nonneg (b ξ)))) fun v => ?_
        change ‖b ξ * ((2 * (Real.pi : ℂ) * Complex.I * expMode ξ w) * ((phaseCLM ξ v : ℝ) : ℂ))‖ ≤
          _
        rw [norm_mul, norm_mul, norm_mul, norm_expMode, mul_one, norm_mul, Complex.norm_I, mul_one,
          norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_real]
        have hp : ‖phaseCLM ξ v‖ ≤ (1 + l1Freq ξ) * ‖v‖ :=
          ((phaseCLM ξ).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right ((norm_phaseCLM_le ξ).trans
              (by linarith [l1Freq_nonneg ξ])) (norm_nonneg v))
        have hm := mul_le_mul_of_nonneg_left hp
          (mul_nonneg (norm_nonneg (b ξ)) (mul_pos two_pos Real.pi_pos).le)
        linarith)
      (Set.mem_univ (0 : Coord n)) (summable_evalSeries hb0 0)
      (Set.mem_univ z)).differentiableAt
  have hre : HasFDerivAt (fun w => (evalSeries b w).re)
      (Complex.reCLM.comp (fderiv ℝ (evalSeries b) z)) z :=
    Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt
  exact (congrArg (fun L => L (eVec i)) hre.fderiv).trans
    (congrArg Complex.re (fderiv_evalSeries_eVec hb i z))

private lemma pDeriv_u_from_modes {n q : ℕ} (uHat : (Fin q → Fin n) → Freq n → ℂ)
    (hu_skew : ∀ ξ, IsSkewC (fun K => uHat K ξ))
    (hu_all : ∀ s K, Summable fun ξ : Freq n => (1 + l1Freq ξ) ^ s * ‖uHat K ξ‖) :
    let duHat : (Fin (q + 1) → Fin n) → Freq n → ℂ := fun L ξ =>
      ∑ m : Fin (q + 1), ((-1 : ℂ) ^ m.val) *
        (2 * Real.pi * Complex.I * (ξ (L m) : ℂ)) * uHat (m.removeNth L) ξ
    let u : Form n q := formOfSkew (fun K w => (evalSeries (uHat K) w).re)
    ContDiff ℝ ∞ u ∧
      (∀ z L, extDeriv u z (fun m => eVec (L m)) = (evalSeries (duHat L) z).re) ∧
      ContDiff ℝ ∞ (extDeriv u) ∧
      (∀ z, extDeriv (extDeriv u) z = 0) := by
  intro duHat u
  have hu_eval : ∀ z K, u z (fun r => eVec (K r)) = (evalSeries (uHat K) z).re := fun z K =>
    formOfSkew_eVec ⟨fun M a b hab => by
      have h1 : evalSeries (uHat (M ∘ Equiv.swap a b)) z = -evalSeries (uHat M) z := by
        unfold evalSeries; rw [← tsum_neg]
        refine tsum_congr fun ξ => ?_
        rw [show uHat (M ∘ Equiv.swap a b) ξ = _ from hu_skew ξ M (Equiv.swap a b),
          Equiv.Perm.sign_swap hab]; simp
      simpa using congrArg Complex.re h1,
      fun M a b hab hM => by
        have hcomp : M ∘ Equiv.swap a b = M := by
          funext r; by_cases h1 : r = a
          · subst h1; simpa using hM.symm
          · by_cases h2 : r = b
            · subst h2; simpa using hM
            · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
        have h1 : evalSeries (uHat M) z = -evalSeries (uHat M) z := by
          conv_lhs => rw [← hcomp]
          unfold evalSeries; rw [← tsum_neg]
          refine tsum_congr fun ξ => ?_
          rw [show uHat (M ∘ Equiv.swap a b) ξ = _ from hu_skew ξ M (Equiv.swap a b),
            Equiv.Perm.sign_swap hab]; simp
        have hre := congrArg Complex.re h1; simp only [Complex.neg_re] at hre; linarith⟩ K
  have hu_cd : ContDiff ℝ ∞ u :=
    contDiffOn_univ.mp (contDiffOn_form_iff.mpr fun K =>
      ((Complex.reCLM.contDiff.comp
        (contDiff_evalSeries (fun s => hu_all s K))).contDiffOn).congr
        fun z _ => hu_eval z K)
  have hdu_eval : ∀ z L, extDeriv u z (fun m => eVec (L m)) = (evalSeries (duHat L) z).re := by
    intro z L
    have hu_diff : DifferentiableAt ℝ u z :=
      hu_cd.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [extDeriv_apply hu_diff]
    have hterm : ∀ m : Fin (q + 1),
        (-1) ^ m.val • fderiv ℝ (fun w => u w (m.removeNth fun s => eVec (L s))) z (eVec (L m)) =
        ((-1 : ℝ) ^ m.val) *
          (evalSeries (fun ξ => (2 * Real.pi * Complex.I * (ξ (L m) : ℂ)) *
            uHat (m.removeNth L) ξ) z).re := fun m => by
      have hfn : (fun w => u w (m.removeNth fun s => eVec (L s))) =
          fun w => (evalSeries (uHat (m.removeNth L)) w).re := by
        funext w
        have hrm : (m.removeNth fun s => eVec (L s)) = fun s => eVec (m.removeNth L s) := by
          funext s; rfl
        rw [hrm, hu_eval]
      rw [hfn, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      congr 1
      exact evalSeries_re_pDeriv (by simpa only [pow_one] using hu_all 1 (m.removeNth L)) (L m) z
    simp_rw [hterm]
    have hsm_m : ∀ m : Fin (q + 1), Summable fun ξ : Freq n =>
        ((-1 : ℂ) ^ m.val) * (2 * Real.pi * Complex.I * (ξ (L m) : ℂ)) *
          uHat (m.removeNth L) ξ * expMode ξ z := fun m =>
      Summable.of_norm_bounded
        ((hu_all 1 (m.removeNth L)).mul_left (2 * Real.pi)) fun ξ => by
          rw [norm_mul, norm_mul, norm_mul, norm_expMode, mul_one, norm_pow, norm_neg, norm_one,
            one_pow, one_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
            norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, pow_one]
          have hle : |(ξ (L m) : ℝ)| ≤ 1 + l1Freq ξ := by
            have := Finset.single_le_sum (f := fun j : Fin n => |(ξ j : ℝ)|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ (L m))
            dsimp only [l1Freq]; linarith
          calc 2 * Real.pi * |(ξ (L m) : ℝ)| * ‖uHat (m.removeNth L) ξ‖
              ≤ 2 * Real.pi * (1 + l1Freq ξ) * ‖uHat (m.removeNth L) ξ‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hle (mul_pos two_pos Real.pi_pos).le) (norm_nonneg _)
            _ = 2 * Real.pi * ((1 + l1Freq ξ) * ‖uHat (m.removeNth L) ξ‖) := by ring
    have hdu_eq : evalSeries (duHat L) z =
        ∑ m : Fin (q + 1), ((-1 : ℂ) ^ m.val) *
          evalSeries (fun ξ => (2 * Real.pi * Complex.I * (ξ (L m) : ℂ)) *
            uHat (m.removeNth L) ξ) z := by
      unfold evalSeries
      have h1 : (∑' ξ, duHat L ξ * expMode ξ z) =
          ∑ m : Fin (q + 1), ∑' ξ, ((-1 : ℂ) ^ m.val) *
            (2 * Real.pi * Complex.I * (ξ (L m) : ℂ)) *
            uHat (m.removeNth L) ξ * expMode ξ z := by
        simp_rw [duHat, Finset.sum_mul]
        exact Summable.tsum_finsetSum fun m _ => hsm_m m
      rw [h1]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← tsum_mul_left]; exact tsum_congr fun ξ => by ring
    rw [hdu_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsign_im : (((-1 : ℂ) ^ m.val)).im = 0 := by
      have : ((-1 : ℂ) ^ m.val) = (((-1 : ℝ) ^ m.val : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    have hsign_re : (((-1 : ℂ) ^ m.val)).re = (-1 : ℝ) ^ m.val := by
      have : ((-1 : ℂ) ^ m.val) = (((-1 : ℝ) ^ m.val : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    simp [Complex.mul_re, hsign_re, hsign_im]
  have hdu_cd : ContDiff ℝ ∞ (extDeriv u) := by
    refine contDiffOn_univ.mp (contDiffOn_form_iff.mpr fun L => ?_)
    have hsm_L : ∀ s : ℕ, Summable fun ξ : Freq n => (1 + l1Freq ξ) ^ s * ‖duHat L ξ‖ := fun s =>
      Summable.of_norm_bounded
        (summable_sum (s := Finset.univ) fun (m : Fin (q + 1)) _ =>
          (hu_all (s + 1) (m.removeNth L)).mul_left (2 * Real.pi)) fun ξ => by
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg ξ]) s)
            (norm_nonneg _))]
          refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
            (pow_nonneg (by linarith [l1Freq_nonneg ξ]) s)).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            norm_mul, norm_mul, Complex.norm_I, mul_one,
            norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, pow_succ]
          have hle : |(ξ (L m) : ℝ)| ≤ 1 + l1Freq ξ := by
            have := Finset.single_le_sum (f := fun j : Fin n => |(ξ j : ℝ)|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ (L m))
            dsimp only [l1Freq]; linarith
          calc (1 + l1Freq ξ) ^ s * (2 * Real.pi * |(ξ (L m) : ℝ)| * ‖uHat (m.removeNth L) ξ‖)
              ≤ (1 + l1Freq ξ) ^ s *
                  (2 * Real.pi * (1 + l1Freq ξ) * ‖uHat (m.removeNth L) ξ‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hle (mul_pos two_pos Real.pi_pos).le)
                    (norm_nonneg _))
                  (pow_nonneg (by linarith [l1Freq_nonneg ξ]) s)
            _ = 2 * Real.pi * ((1 + l1Freq ξ) ^ s * (1 + l1Freq ξ) * ‖uHat (m.removeNth L) ξ‖) :=
                by ring
    exact ((Complex.reCLM.contDiff.comp (contDiff_evalSeries hsm_L)).contDiffOn).congr
      fun z _ => hdu_eval z L
  have hddu : ∀ z, extDeriv (extDeriv u) z = 0 := fun z => by
    have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top
    exact congrFun (extDeriv_extDeriv (hu_cd.of_le h2) le_rfl) z
  exact ⟨hu_cd, hdu_eval, hdu_cd, hddu⟩

/-- `0`-jet and `1`-jet bounds at `0` for `φ₀ - extDeriv u` from `s = 0, 1` Wiener norms of `c`. -/
private lemma du_jet01_bounds {n q : ℕ}
    {φ₀ du : Form n (q + 1)}
    (hφ_cd : ContDiff ℝ ∞ φ₀) (hdu_cd : ContDiff ℝ ∞ du)
    {c : (Fin q → Fin n) → Freq n → ℂ}
    {duHat : (Fin (q + 1) → Fin n) → Freq n → ℂ}
    (hc0_all : ∀ K, Summable fun ξ : Freq n => ‖c K ξ‖)
    (hc1_all : ∀ K, Summable fun ξ : Freq n => (1 + l1Freq ξ) * ‖c K ξ‖)
    (hdu0_sum : ∀ L, Summable fun ξ : Freq n => ‖duHat L ξ‖)
    (hdu1_sum : ∀ L, Summable fun ξ : Freq n => (1 + l1Freq ξ) * ‖duHat L ξ‖)
    (hdu_norm : ∀ (L : Fin (q + 1) → Fin n) (ξ : Freq n),
      ‖duHat L ξ‖ ≤ ∑ m : Fin (q + 1), ‖c (m.removeNth L) ξ‖)
    (hdu_eval : ∀ (z : Coord n) (L : Fin (q + 1) → Fin n),
      du z (fun m => eVec (L m)) = (evalSeries (duHat L) z).re)
    {c0Bound c1Bound r C : ℝ} (hr : 0 ≤ r) (hC_nn : 0 ≤ C)
    (hc0_bd : modeL1 0 c ≤ c0Bound * r)
    (hc1_bd : modeL1 1 c ≤ c1Bound * r)
    (hK0_le : ((Nat.factorial (q + 1) : ℝ)⁻¹ * ∑ I : Fin (q + 1) → Fin n, ‖elemAlt I‖) *
        ((q + 1 : ℕ) : ℝ) * c0Bound ≤ C)
    (hK1_le : (n : ℝ) *
        (((Nat.factorial (q + 1) : ℝ)⁻¹ * ∑ I : Fin (q + 1) → Fin n, ‖elemAlt I‖) *
          ((q + 1 : ℕ) : ℝ) * (2 * Real.pi * c1Bound)) ≤ C) :
    ‖(φ₀ 0 - du 0) - φ₀ 0‖ ≤ C * r ∧
    ‖fderiv ℝ (fun w => φ₀ w - du w) 0 - fderiv ℝ φ₀ 0‖ ≤ C * r := by
  let altSumNorm : ℝ := (Nat.factorial (q + 1) : ℝ)⁻¹ * ∑ I : Fin (q + 1) → Fin n, ‖elemAlt I‖
  have halt_bound : ∀ (α : Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ) {M : ℝ},
      (∀ I : Fin (q + 1) → Fin n, |α (fun m => eVec (I m))| ≤ M) →
      ‖α‖ ≤ altSumNorm * M := fun α {M} hM => by
    have hae : α = (Nat.factorial (q + 1) : ℝ)⁻¹ •
        ∑ I : Fin (q + 1) → Fin n, (α (fun m => eVec (I m))) • elemAlt I := by
      have := alt_eq_formOfSkew (fun _ : Coord n => α) (0 : Coord n)
      simpa [formOfSkew] using this
    rw [hae, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hsum : ‖∑ I : Fin (q + 1) → Fin n, (α (fun m => eVec (I m))) • elemAlt I‖ ≤
        (∑ I : Fin (q + 1) → Fin n, ‖elemAlt I‖) * M := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (hM I) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hsum
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by dsimp only [altSumNorm]; ring)
  have hc0_le : ∀ K, (∑' ξ : Freq n, ‖c K ξ‖) ≤ c0Bound * r := fun K => by
    have h1 : (∑' ξ : Freq n, ‖c K ξ‖) ≤ ∑ K' : Fin q → Fin n, ∑' ξ, ‖c K' ξ‖ :=
      Finset.single_le_sum (f := fun K' : Fin q → Fin n => ∑' ξ, ‖c K' ξ‖)
        (fun _ _ => tsum_nonneg fun _ => norm_nonneg _) (Finset.mem_univ K)
    have hm : (∑ K' : Fin q → Fin n, ∑' ξ, ‖c K' ξ‖) = modeL1 0 c := by
      simp only [modeL1, pow_zero, one_mul]
    exact h1.trans (hm.symm ▸ hc0_bd)
  have hc1_le : ∀ K, (∑' ξ : Freq n, (1 + l1Freq ξ) * ‖c K ξ‖) ≤ c1Bound * r := fun K => by
    have h1 : (∑' ξ : Freq n, (1 + l1Freq ξ) * ‖c K ξ‖) ≤
        ∑ K' : Fin q → Fin n, ∑' ξ, (1 + l1Freq ξ) * ‖c K' ξ‖ :=
      Finset.single_le_sum (f := fun K' : Fin q → Fin n => ∑' ξ, (1 + l1Freq ξ) * ‖c K' ξ‖)
        (fun _ _ => tsum_nonneg fun ξ =>
          mul_nonneg (by linarith [l1Freq_nonneg ξ]) (norm_nonneg _))
        (Finset.mem_univ K)
    have hm : (∑ K' : Fin q → Fin n, ∑' ξ, (1 + l1Freq ξ) * ‖c K' ξ‖) = modeL1 1 c := by
      simp only [modeL1, pow_one]
    exact h1.trans (hm.symm ▸ hc1_bd)
  have hdu0_comp : ∀ L : Fin (q + 1) → Fin n,
      |du 0 (fun m => eVec (L m))| ≤ ((q + 1 : ℕ) : ℝ) * (c0Bound * r) := fun L => by
    rw [hdu_eval 0 L]
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold evalSeries
    have hsm0 : Summable fun ξ : Freq n => ‖duHat L ξ * expMode ξ 0‖ :=
      (hdu0_sum L).congr fun ξ => by rw [norm_mul, norm_expMode, mul_one]
    refine (norm_tsum_le_tsum_norm hsm0).trans ?_
    have hnorm_eq : (∑' ξ : Freq n, ‖duHat L ξ * expMode ξ 0‖) = ∑' ξ : Freq n, ‖duHat L ξ‖ :=
      tsum_congr fun ξ => by rw [norm_mul, norm_expMode, mul_one]
    rw [hnorm_eq]
    let gm0 : Fin (q + 1) → Freq n → ℝ := fun m ξ => ‖c (m.removeNth L) ξ‖
    have hgm0 : ∀ m ∈ (Finset.univ : Finset (Fin (q + 1))), Summable (gm0 m) :=
      fun m _ => hc0_all (m.removeNth L)
    refine (((hdu0_sum L).tsum_le_tsum (fun ξ => hdu_norm L ξ)
      (summable_sum hgm0)).trans_eq (Summable.tsum_finsetSum (f := gm0) hgm0)).trans ?_
    exact (Finset.sum_le_sum fun m _ => hc0_le (m.removeNth L)).trans
      (by simp [Finset.sum_const, nsmul_eq_mul])
  have hnorm0 : ‖(φ₀ 0 - du 0) - φ₀ 0‖ ≤ C * r := by
    have hsub : (φ₀ 0 - du 0) - φ₀ 0 = -du 0 := by abel
    rw [hsub, norm_neg]
    refine (halt_bound (du 0) hdu0_comp).trans ?_
    exact (le_of_eq (by ring :
      altSumNorm * (((q + 1 : ℕ) : ℝ) * (c0Bound * r)) =
        (altSumNorm * ((q + 1 : ℕ) : ℝ) * c0Bound) * r)).trans
      (mul_le_mul_of_nonneg_right hK0_le hr)
  have hdu1_comp : ∀ (j : Fin n) (L : Fin (q + 1) → Fin n),
      |pDeriv j (fun w => du w (fun m => eVec (L m))) 0| ≤
        ((q + 1 : ℕ) : ℝ) * (2 * Real.pi * (c1Bound * r)) := fun j L => by
    have hfn : (fun w => du w (fun m => eVec (L m))) = fun w => (evalSeries (duHat L) w).re :=
      funext fun w => hdu_eval w L
    rw [hfn, evalSeries_re_pDeriv (hdu1_sum L) j 0]
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold evalSeries
    have hsm1 : Summable fun ξ : Freq n => 2 * Real.pi * ((1 + l1Freq ξ) * ‖duHat L ξ‖) :=
      (hdu1_sum L).mul_left (2 * Real.pi)
    have hpt : ∀ ξ : Freq n,
        ‖(2 * (Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * duHat L ξ) * expMode ξ 0‖ ≤
          2 * Real.pi * ((1 + l1Freq ξ) * ‖duHat L ξ‖) := fun ξ => by
      rw [norm_mul, norm_expMode, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_intCast]
      have hj0 : |(ξ j : ℝ)| ≤ l1Freq ξ :=
        Finset.single_le_sum (f := fun l : Fin n => |(ξ l : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      have hj : |(ξ j : ℝ)| ≤ 1 + l1Freq ξ := by linarith
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hj (mul_pos two_pos Real.pi_pos).le) (norm_nonneg (duHat L ξ))
      linarith
    have hsmL : Summable fun ξ : Freq n =>
        ‖(2 * (Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * duHat L ξ) * expMode ξ 0‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsm1
    refine ((norm_tsum_le_tsum_norm hsmL).trans (hsmL.tsum_le_tsum hpt hsm1)).trans ?_
    rw [tsum_mul_left]
    have hts : (∑' ξ : Freq n, (1 + l1Freq ξ) * ‖duHat L ξ‖) ≤
        ((q + 1 : ℕ) : ℝ) * (c1Bound * r) := by
      let gm : Fin (q + 1) → Freq n → ℝ :=
        fun m ξ => (1 + l1Freq ξ) * ‖c (m.removeNth L) ξ‖
      have hgm : ∀ m ∈ (Finset.univ : Finset (Fin (q + 1))), Summable (gm m) :=
        fun m _ => hc1_all (m.removeNth L)
      have hgm_sum : Summable (fun ξ : Freq n => ∑ m : Fin (q + 1), gm m ξ) :=
        summable_sum hgm
      have hle1 : (∑' ξ : Freq n, (1 + l1Freq ξ) * ‖duHat L ξ‖) ≤
          ∑' ξ : Freq n, ∑ m : Fin (q + 1), gm m ξ :=
        (hdu1_sum L).tsum_le_tsum (fun ξ => by
          dsimp only [gm]; rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hdu_norm L ξ) (by linarith [l1Freq_nonneg ξ])) hgm_sum
      have heq1 : (∑' ξ : Freq n, ∑ m : Fin (q + 1), gm m ξ) =
          ∑ m : Fin (q + 1), ∑' ξ : Freq n, gm m ξ :=
        Summable.tsum_finsetSum (f := gm) hgm
      refine (hle1.trans_eq heq1).trans ?_
      exact (Finset.sum_le_sum fun m _ => hc1_le (m.removeNth L)).trans
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have := mul_le_mul_of_nonneg_left hts (mul_pos two_pos Real.pi_pos).le
    linarith
  have hnorm1 : ‖fderiv ℝ (fun w => φ₀ w - du w) 0 - fderiv ℝ φ₀ 0‖ ≤ C * r := by
    have hd1 : DifferentiableAt ℝ φ₀ 0 :=
      hφ_cd.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hd2 : DifferentiableAt ℝ du 0 :=
      hdu_cd.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hfd_sub : fderiv ℝ (fun w => φ₀ w - du w) 0 - fderiv ℝ φ₀ 0 = -fderiv ℝ du 0 := by
      rw [fderiv_fun_sub hd1 hd2]; abel
    rw [hfd_sub]
    refine (norm_neg (fderiv ℝ du 0)).trans_le ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_nn hr) fun v => ?_
    have hv_exp : fderiv ℝ du 0 v = ∑ j : Fin n, v j • fderiv ℝ du 0 (eVec j) := by
      conv_lhs => rw [coord_expand v, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    have hfj : ∀ j : Fin n, ‖fderiv ℝ du 0 (eVec j)‖ ≤
        altSumNorm * (((q + 1 : ℕ) : ℝ) * (2 * Real.pi * (c1Bound * r))) := fun j =>
      halt_bound (fderiv ℝ du 0 (eVec j)) fun I => by
        have hev : (fderiv ℝ du 0 (eVec j)) (fun m => eVec (I m)) =
            pDeriv j (fun w => du w (fun m => eVec (I m))) 0 := by
          unfold pDeriv
          have hc := ((evalAltCLM (fun m => eVec (I m))).hasFDerivAt.comp 0 hd2.hasFDerivAt).fderiv
          change _ = fderiv ℝ (evalAltCLM (fun m => eVec (I m)) ∘ du) 0 (eVec j)
          rw [hc]; rfl
        rw [hev]; exact hdu1_comp j I
    rw [hv_exp]
    have h1 : ‖∑ j : Fin n, v j • fderiv ℝ du 0 (eVec j)‖ ≤
        ((n : ℝ) * (altSumNorm * ((q + 1 : ℕ) : ℝ) * (2 * Real.pi * c1Bound)) * r) * ‖v‖ := by
      let bnd : ℝ := ‖v‖ * (altSumNorm * (((q + 1 : ℕ) : ℝ) * (2 * Real.pi * (c1Bound * r))))
      have hle_sum : (∑ j : Fin n, ‖v j • fderiv ℝ du 0 (eVec j)‖) ≤ ∑ _j : Fin n, bnd :=
        Finset.sum_le_sum fun j _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j) (hfj j)
            (norm_nonneg (fderiv ℝ du 0 (eVec j))) (norm_nonneg v)
      refine (norm_sum_le _ _).trans (hle_sum.trans ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, bnd]
      exact le_of_eq (by ring)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1_le hr)
      (norm_nonneg v))
  exact ⟨hnorm0, hnorm1⟩

/-- Core Wiener-algebra local harmonic perturbation theorem: given a smooth metric `h'` on an
open neighborhood `W` of `0` with `h' 0 = 1` and any globally smooth, closed, flat-coclosed
`(q+1)`-form `φ₀` on `Coord n`, for every sufficiently small `r > 0` there is a smooth `(q+1)`-form
`eta` on `Coord n` that is globally closed, `h'(r • ·)`-coclosed on `Metric.ball 0 (1 / 4)`, and
satisfies `‖eta 0 - φ₀ 0‖ ≤ C * r` and `‖fderiv ℝ eta 0 - fderiv ℝ φ₀ 0‖ ≤ C * r` with `C > 0`
independent of `r`. -/
private lemma local_harmonic_perturbation {n q : ℕ} {h' : MetricCoefficients n}
    {W : Set (Coord n)} (hW : IsOpen W) (h0W : 0 ∈ W) (hh' : IsChartMetric h' W)
    (hh'0 : h' 0 = 1) (φ₀ : Form n (q + 1)) (hφ_cd : ContDiff ℝ ∞ φ₀)
    (hφ_closed : ∀ z : Coord n, extDeriv φ₀ z = 0)
    (hφ_cocl : ∀ (z : Coord n) (K : Fin q → Fin n),
      ∑ i : Fin n, pDeriv i (fun w => φ₀ w (fun r => eVec ((Fin.cons i K : Fin (q + 1) →
        Fin n) r))) z = 0) :
    ∃ (r₁ C : ℝ), 0 < r₁ ∧ 0 < C ∧ ∀ {r : ℝ}, 0 < r → r ≤ r₁ →
      (∀ z ∈ Metric.ball (0 : Coord n) (1 / 4), r • z ∈ W) ∧
      ∃ eta : Form n (q + 1),
        ContDiff ℝ ∞ eta ∧
        (∀ z : Coord n, extDeriv eta z = 0) ∧
        CoclosedOn (fun z => h' (r • z)) (Metric.ball 0 (1 / 4)) eta ∧
        ‖eta 0 - φ₀ 0‖ ≤ C * r ∧
        ‖fderiv ℝ eta 0 - fderiv ℝ φ₀ 0‖ ≤ C * r := by
  obtain ⟨r₀, hr₀, hmemW, hcut_cd, hcut_pd, hcut_0, hcut_supp, hcut_in⟩ :=
    cutMetric_setup hW h0W hh' hh'0
  let U : Set (ℝ × Coord n) := Set.Ioo (-r₀) r₀ ×ˢ Set.univ
  -- Perturbation tensor `aT t z M L = metricTensor (cutMetric h' t) z M L - deltaTensor M L`
  let aT : ℝ → Coord n → (Fin (q + 1) → Fin n) → (Fin (q + 1) → Fin n) → ℝ :=
    fun t z M L => metricTensor (cutMetric h' t) z M L - deltaTensor M L
  have haT_cd : ∀ M L, ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => aT p.1 p.2 M L) U := fun M L =>
    (contDiffOn_param_metricTensor hcut_cd hcut_pd M L).sub contDiffOn_const
  have haT_cd_z : ∀ {t : ℝ}, |t| < r₀ → ∀ M L, ContDiff ℝ ∞ (fun z => aT t z M L) := by
    intro t ht M L
    rw [contDiff_iff_contDiffAt]; intro z
    have hmem : (t, z) ∈ U := ⟨abs_lt.mp ht, Set.mem_univ z⟩
    have hc : ContDiff ℝ ∞ (fun w : Coord n => (t, w)) := contDiff_const.prodMk contDiff_id
    exact ((haT_cd M L).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)).comp z
      hc.contDiffAt
  have haT_0 : ∀ M L z, aT 0 z M L = 0 := fun M L z => by
    simp [aT, metricTensor, deltaTensor, hcut_0 z, Matrix.one_apply]
  have haT_supp : ∀ t M L, ∀ z : Coord n, 3 / 8 < ‖z‖ → aT t z M L = 0 := fun t M L z hz => by
    simp [aT, metricTensor, deltaTensor, hcut_supp t z hz, Matrix.one_apply]
  have haT_perm : ∀ t z M L (σ : Equiv.Perm (Fin (q + 1))),
      aT t z (M ∘ σ) (L ∘ σ) = aT t z M L := fun t z M L σ => by
    simp only [aT, metricTensor, deltaTensor, Function.comp_apply]
    rw [Equiv.prod_comp σ (fun r => (cutMetric h' t z)⁻¹ (M r) (L r)),
      Equiv.prod_comp σ (fun r => if M r = L r then (1 : ℝ) else 0)]
  -- Source defect `gD t M z = ∑ L, aT t z M L * φ₀ z (eVec L)`
  let gD : ℝ → (Fin (q + 1) → Fin n) → Coord n → ℝ := fun t M z =>
    ∑ L : Fin (q + 1) → Fin n, aT t z M L * φ₀ z (fun r => eVec (L r))
  have hgD_cd : ∀ M, ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => gD p.1 M p.2) U := fun M =>
    ContDiffOn.sum fun L _ => (haT_cd M L).mul
      (((evalAltCLM (fun r => eVec (L r))).contDiff.comp (hφ_cd.comp contDiff_snd)).contDiffOn)
  have hgD_cd_z : ∀ {t : ℝ}, |t| < r₀ → ∀ M, ContDiff ℝ ∞ (gD t M) := fun {t} ht M =>
    ContDiff.sum fun L _ => (haT_cd_z ht M L).mul
      ((evalAltCLM (fun r => eVec (L r))).contDiff.comp hφ_cd)
  have hgD_0 : ∀ M z, gD 0 M z = 0 := fun M z => by simp [gD, haT_0]
  have hgD_supp : ∀ t M, ∀ z : Coord n, 3 / 8 < ‖z‖ → gD t M z = 0 := fun t M z hz => by
    simp [gD, haT_supp t _ _ z hz]
  have hφ_skew : ∀ (z : Coord n) (L : Fin (q + 1) → Fin n) (σ : Equiv.Perm (Fin (q + 1))),
      φ₀ z (fun r => eVec (L (σ r))) = ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        φ₀ z (fun r => eVec (L r)) := fun z L σ => by
    have hmp := (φ₀ z).toAlternatingMap.map_perm (fun r => eVec (L r)) σ
    simp only [Units.smul_def, zsmul_eq_mul] at hmp
    exact hmp
  have hgD_skew : ∀ (t : ℝ) (z : Coord n) (M : Fin (q + 1) → Fin n)
      (σ : Equiv.Perm (Fin (q + 1))),
      gD t (M ∘ σ) z = ((Equiv.Perm.sign σ : ℤ) : ℝ) * gD t M z := fun t z M σ => by
    dsimp only [gD]
    let eL : (Fin (q + 1) → Fin n) ≃ (Fin (q + 1) → Fin n) :=
      Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))
    rw [← eL.sum_comp (fun L => aT t z (M ∘ σ) L * φ₀ z (fun r => eVec (L r))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    have he : eL L = L ∘ σ := rfl
    rw [he, haT_perm t z M L σ]
    change aT t z M L * φ₀ z (fun r => eVec (L (σ r))) = _
    rw [hφ_skew z L σ]; ring
  -- Apply 1D-FTC uniform `O(r)` weighted `ℓ¹_s` bound to `aT` and `gD` for EVERY `s : ℕ`.
  have ha_unif : ∀ s : ℕ, ∃ As : ℝ, 0 ≤ As ∧ ∀ {r : ℝ}, 0 < r → r ≤ r₀ / 2 →
      ∀ M L : Fin (q + 1) → Fin n,
        Summable (fun η : Freq n => (1 + l1Freq η) ^ s * ‖fCoeff (fun z => aT r z M L) η‖) ∧
          (∑' η : Freq n, (1 + l1Freq η) ^ s * ‖fCoeff (fun z => aT r z M L) η‖) ≤ As * r := by
    intro s
    choose cML hcML0 hbdML using fun p : (Fin (q + 1) → Fin n) × (Fin (q + 1) → Fin n) =>
      ftc_param_iterPDeriv_bound hr₀ (Φ := fun q' =>
        aT q'.1 q'.2 p.1 p.2) (haT_cd p.1 p.2) (haT_0 p.1 p.2) (s + 2 * n)
    let Cmax : ℝ := ∑ p : (Fin (q + 1) → Fin n) × (Fin (q + 1) → Fin n), cML p
    have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun p _ => hcML0 p
    refine ⟨fCoeffDecayConst n s * Cmax,
      mul_nonneg (fCoeffDecayConst_pos n s).le hCmax0, fun {r} hr hrr M L => ?_⟩
    have hrt : |r| < r₀ := by rw [abs_of_pos hr]; linarith
    have hle_c : cML (M, L) ≤ Cmax :=
      Finset.single_le_sum (fun p _ => hcML0 p) (Finset.mem_univ (M, L))
    obtain ⟨hsm, hts⟩ := summable_weighted_fCoeff_bound s (haT_cd_z hrt M L) (haT_supp r M L)
      (mul_nonneg hCmax0 hr.le) fun k hk z hz => by
        obtain ⟨h1, h2⟩ := hbdML (M, L) hr.le hrr k hk z hz
        exact ⟨h1.trans (mul_le_mul_of_nonneg_right hle_c hr.le),
          fun i => (h2 i).trans (mul_le_mul_of_nonneg_right hle_c hr.le)⟩
    exact ⟨hsm, hts.trans_eq (mul_assoc _ _ _).symm⟩
  have hg_unif : ∀ s : ℕ, ∃ Bs : ℝ, 0 ≤ Bs ∧ ∀ {r : ℝ}, 0 < r → r ≤ r₀ / 2 →
      ∀ M : Fin (q + 1) → Fin n,
        Summable (fun ξ : Freq n => (1 + l1Freq ξ) ^ s * ‖fCoeff (gD r M) ξ‖) ∧
          (∑' ξ : Freq n, (1 + l1Freq ξ) ^ s * ‖fCoeff (gD r M) ξ‖) ≤ Bs * r := by
    intro s
    choose cM hcM0 hbdM using fun M : Fin (q + 1) → Fin n =>
      ftc_param_iterPDeriv_bound hr₀ (Φ := fun q' => gD q'.1 M q'.2) (hgD_cd M) (hgD_0 M) (s + 2 *
        n)
    let Cmax : ℝ := ∑ M : Fin (q + 1) → Fin n, cM M
    have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun M _ => hcM0 M
    refine ⟨fCoeffDecayConst n s * Cmax,
      mul_nonneg (fCoeffDecayConst_pos n s).le hCmax0, fun {r} hr hrr M => ?_⟩
    have hrt : |r| < r₀ := by rw [abs_of_pos hr]; linarith
    have hle_c : cM M ≤ Cmax :=
      Finset.single_le_sum (fun M' _ => hcM0 M') (Finset.mem_univ M)
    obtain ⟨hsm, hts⟩ := summable_weighted_fCoeff_bound s (hgD_cd_z hrt M) (hgD_supp r M)
      (mul_nonneg hCmax0 hr.le) fun k hk z hz => by
        obtain ⟨h1, h2⟩ := hbdM M hr.le hrr k hk z hz
        exact ⟨h1.trans (mul_le_mul_of_nonneg_right hle_c hr.le),
          fun i => (h2 i).trans (mul_le_mul_of_nonneg_right hle_c hr.le)⟩
    exact ⟨hsm, hts.trans_eq (mul_assoc _ _ _).symm⟩
  choose A hA0 hAbd using ha_unif
  choose B hB0 hBbd using hg_unif
  -- Choose `r₁ > 0` so `r₁ ≤ r₀ / 2` and `stepMult n q * (A 0 * r₁) ≤ 1 / 2`.
  let r₁ : ℝ := min (r₀ / 2) ((2 * (stepMult n q * A 0 + 1))⁻¹)
  have hsm_nn : 0 ≤ stepMult n q := by unfold stepMult; positivity
  have hden_pos : 0 < 2 * (stepMult n q * A 0 + 1) := by have := mul_nonneg hsm_nn (hA0 0); linarith
  have hr₁ : 0 < r₁ := lt_min (half_pos hr₀) (inv_pos.mpr hden_pos)
  -- Explicit `r`-independent norm constants for `extDeriv u`:
  let c0Bound : ℝ := 2 * ((n ^ q : ℕ) : ℝ) * (n : ℝ) * B 0
  let c1Bound : ℝ := 2 * (((n ^ q : ℕ) : ℝ) * (n : ℝ) * B 1 +
    stepMult n q * (A 1 * r₁) * c0Bound)
  let altSumNorm : ℝ := ((Nat.factorial (q + 1) : ℝ)⁻¹) *
    ∑ I : Fin (q + 1) → Fin n, ‖elemAlt I‖
  let K0 : ℝ := altSumNorm * ((q + 1 : ℕ) : ℝ) * c0Bound
  let K1 : ℝ := altSumNorm * ((q + 1 : ℕ) : ℝ) * (n : ℝ) * (2 * Real.pi * c1Bound)
  let C : ℝ := max K0 K1 + 1
  have hC_pos : 0 < C := by
    have hB00 := hB0 0
    have has_nn : 0 ≤ altSumNorm :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hc0_nn : 0 ≤ c0Bound := by dsimp only [c0Bound]; positivity
    have : 0 ≤ max K0 K1 :=
      le_max_of_le_left (mul_nonneg (mul_nonneg has_nn (Nat.cast_nonneg _)) hc0_nn)
    linarith
  refine ⟨r₁, C, hr₁, hC_pos, fun {r} hr hrr => ?_⟩
  have hrr0 : r ≤ r₀ / 2 := hrr.trans (min_le_left _ _)
  have hrt : |r| < r₀ := by rw [abs_of_pos hr]; linarith
  have hball_in : ∀ z ∈ Metric.ball (0 : Coord n) (1 / 4), r • z ∈ W := fun z hz =>
    hmemW hrt z (by
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖z‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      linarith)
  refine ⟨hball_in, ?_⟩
  -- Run the Wiener-algebra Neumann-series solver + tame `C^∞` bootstrap.
  let aHat : (Fin (q + 1) → Fin n) → (Fin (q + 1) → Fin n) → Freq n → ℂ :=
    fun M L η => fCoeff (fun z => aT r z M L) η
  let gHat : (Fin (q + 1) → Fin n) → Freq n → ℂ := fun M ξ => fCoeff (gD r M) ξ
  let rhs : (Fin q → Fin n) → Freq n → ℂ := fun K ξ =>
    if ξ = 0 then 0 else -Complex.I * ∑ i : Fin n, rieszMult i ξ * gHat (Fin.cons i K) ξ
  have haHat_perm : ∀ M L η (σ : Equiv.Perm (Fin (q + 1))),
      aHat (M ∘ σ) (L ∘ σ) η = aHat M L η := fun M L η σ => by
    simp only [aHat, fCoeff, fCoeffC, haT_perm r _ M L σ]
  have hgHat_skew : ∀ ξ, IsSkewC (fun M => gHat M ξ) := by
    intro ξ M σ
    simp only [gHat, fCoeff, fCoeffC]
    have heq : (fun z : Coord n => expMode (-ξ) z * (gD r (M ∘ σ) z : ℂ)) =
        fun z => ((Equiv.Perm.sign σ : ℤ) : ℂ) * (expMode (-ξ) z * (gD r M z : ℂ)) := by
      ext z; rw [hgD_skew r z M σ]; push_cast; ring
    simp_rw [heq]; rw [MeasureTheory.integral_const_mul]
  have hsmall : stepMult n q * (A 0 * r) ≤ 1 / 2 := by
    have hr_inv : r ≤ 1 / (2 * (stepMult n q * A 0 + 1)) := by
      simpa only [one_div] using hrr.trans (min_le_right _ _)
    have h1 : r * (2 * (stepMult n q * A 0 + 1)) ≤ 1 := (le_div_iff₀ hden_pos).mp hr_inv
    nlinarith [mul_nonneg hsm_nn (hA0 0), hr.le]
  have hrhs_pt : ∀ K ξ, ‖rhs K ξ‖ ≤ ∑ i : Fin n, ‖gHat (Fin.cons i K) ξ‖ := fun K ξ => by
    dsimp only [rhs]; split_ifs
    · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_rieszMult_le_one i ξ)
  have hrhs_sum : ∀ s K, Summable fun ξ : Freq n => (1 + l1Freq ξ) ^ s * ‖rhs K ξ‖ := by
    intro s K
    refine Summable.of_nonneg_of_le
      (fun ξ => mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg ξ]) s) (norm_nonneg _))
      (fun ξ => (mul_le_mul_of_nonneg_left (hrhs_pt K ξ)
        (pow_nonneg (by linarith [l1Freq_nonneg ξ]) s)).trans_eq (Finset.mul_sum _ _ _))
      (summable_sum fun i _ => (hBbd s hr hrr0 (Fin.cons i K)).1)
  have hrhs_mode : ∀ s : ℕ, modeL1 s rhs ≤ ((n ^ q : ℕ) : ℝ) * (n : ℝ) * (B s * r) := fun s => by
    unfold modeL1
    calc ∑ K : Fin q → Fin n, ∑' ξ : Freq n, (1 + l1Freq ξ) ^ s * ‖rhs K ξ‖
        ≤ ∑ K : Fin q → Fin n, ∑ i : Fin n,
            ∑' ξ : Freq n, (1 + l1Freq ξ) ^ s * ‖gHat (Fin.cons i K) ξ‖ := by
          refine Finset.sum_le_sum fun K _ => ?_
          rw [← Summable.tsum_finsetSum fun i _ => (hBbd s hr hrr0 (Fin.cons i K)).1]
          exact (hrhs_sum s K).tsum_le_tsum
            (fun ξ => (mul_le_mul_of_nonneg_left (hrhs_pt K ξ)
              (pow_nonneg (by linarith [l1Freq_nonneg ξ]) s)).trans_eq (Finset.mul_sum _ _ _))
            (summable_sum fun i _ => (hBbd s hr hrr0 (Fin.cons i K)).1)
      _ ≤ ∑ _K : Fin q → Fin n, ∑ _i : Fin n, B s * r :=
          Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun i _ =>
            (hBbd s hr hrr0 (Fin.cons i K)).2
      _ = ((n ^ q : ℕ) : ℝ) * (n : ℝ) * (B s * r) := by
          simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hrhs_skew : ∀ ξ, IsSkewC (fun K => rhs K ξ) := by
    intro ξ K σ
    change rhs (K ∘ σ) ξ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * rhs K ξ
    dsimp only [rhs]; split_ifs
    · simp
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsk : gHat (Fin.cons i (K ∘ σ)) ξ =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * gHat (Fin.cons i K) ξ :=
        isSkewC_cons_tail (hgHat_skew ξ) i K σ
      rw [hsk]; ring
  obtain ⟨c, hc_zero, hc_skew, hc_fix, hc_all, hc_l1_0, hc_l1_1⟩ :=
    wiener_fixedPoint_smooth haHat_perm (fun s => A s * r) (fun s => mul_nonneg (hA0 s) hr.le)
      (fun s M L => hAbd s hr hrr0 M L) hsmall (fun K => by simp [rhs]) hrhs_skew hrhs_sum
  have hc0_bd : modeL1 0 c ≤ c0Bound * r := by
    have := hrhs_mode 0; dsimp only [c0Bound]; linarith
  have hc1_bd : modeL1 1 c ≤ c1Bound * r := by
    have h1 := hrhs_mode 1
    have h2 : (stepMult n q * (A 1 * r)) * modeL1 0 c ≤
        (stepMult n q * (A 1 * r₁)) * (c0Bound * r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrr (hA0 1)) hsm_nn)
        hc0_bd (Finset.sum_nonneg fun K _ => tsum_nonneg fun _ => by positivity)
        (mul_nonneg hsm_nn (mul_nonneg (hA0 1) hr₁.le))
    dsimp only [c1Bound]; linarith
  -- Construct smooth `q`-form potential `u` from Fourier coefficients `uHat K ξ`.
  let uHat : (Fin q → Fin n) → Freq n → ℂ := fun K ξ =>
    if ξ = 0 then 0 else (((2 * Real.pi * l2Freq ξ : ℝ) : ℂ))⁻¹ * c K ξ
  have huHat_le : ∀ K ξ, ‖uHat K ξ‖ ≤ ‖c K ξ‖ := fun K ξ => by
    dsimp only [uHat]; split_ifs
    · simp
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (by positivity) (l2Freq_nonneg ξ))]
      have hge1 : (1 : ℝ) ≤ 2 * Real.pi * l2Freq ξ := by
        have h1 := one_le_l2Freq ‹ξ ≠ 0›
        have hpi := Real.pi_gt_three
        nlinarith
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hge1)
  have huHat_sum : ∀ s K, Summable fun ξ : Freq n => (1 + l1Freq ξ) ^ s * ‖uHat K ξ‖ :=
    fun s K => Summable.of_nonneg_of_le
      (fun ξ => mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg ξ]) s) (norm_nonneg _))
      (fun ξ => mul_le_mul_of_nonneg_left (huHat_le K ξ)
        (pow_nonneg (by linarith [l1Freq_nonneg ξ]) s))
      (hc_all s K)
  have hsym_eq : ∀ (j : Fin n) (K : Fin q → Fin n) (ξ : Freq n),
      (2 * Real.pi * Complex.I * (ξ j : ℂ)) * uHat K ξ =
        Complex.I * rieszMult j ξ * c K ξ := fun j K ξ => by
    by_cases hξ : ξ = 0
    · subst hξ; simp [uHat, hc_zero K]
    · have hl2 : 0 < l2Freq ξ := lt_of_lt_of_le one_pos (one_le_l2Freq hξ)
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      have hl2c : ((l2Freq ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl2.ne'
      simp only [uHat, if_neg hξ, rieszMult]
      push_cast; field_simp [hpi, hl2c]
  -- Fourier-mode PDE: `-(2π)^2 l2SqFreq ξ * uHat K ξ = ∑ i, (2π I ξ_i) * Hhat (Fin.cons i K) ξ`.
  let duHat : (Fin (q + 1) → Fin n) → Freq n → ℂ := fun L ζ =>
    ∑ m : Fin (q + 1), ((-1 : ℂ) ^ m.val) *
      ((2 * Real.pi * Complex.I * (ζ (L m) : ℂ)) * uHat (m.removeNth L) ζ)
  have hduHat_sum : ∀ s L, Summable fun ζ : Freq n => (1 + l1Freq ζ) ^ s * ‖duHat L ζ‖ := by
    intro s L
    refine Summable.of_nonneg_of_le
      (fun ζ => mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg ζ]) s) (norm_nonneg _))
      (fun ζ => ?_)
      (summable_sum (s := Finset.univ) fun (m : Fin (q + 1)) _ => hc_all s (m.removeNth L))
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_))
      (pow_nonneg (by linarith [l1Freq_nonneg ζ]) s)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hsym_eq, norm_mul, norm_mul,
      Complex.norm_I, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_rieszMult_le_one _ _)
  have hduHat_skew : ∀ ζ, IsSkewC (fun L => duHat L ζ) := fun ζ => by
    have heq : (fun L : Fin (q + 1) → Fin n => duHat L ζ) = fun L =>
        ∑ m : Fin (q + 1), ((-1 : ℂ) ^ m.val) * (Complex.I * rieszMult (L m) ζ) *
          c (m.removeNth L) ζ := by
      ext L; dsimp only [duHat]; refine Finset.sum_congr rfl fun m _ => by rw [hsym_eq]; ring
    rw [heq]
    exact isSkewC_extDeriv_symbol (fun j => Complex.I * rieszMult j ζ) (hc_skew ζ)
  let Hhat : (Fin (q + 1) → Fin n) → Freq n → ℂ := fun M ξ =>
    gHat M ξ - ∑ L : Fin (q + 1) → Fin n, ∑' ζ : Freq n, aHat M L (ξ - ζ) * duHat L ζ
  have hconv_a_du : ∀ M L ξ, Summable fun ζ : Freq n => aHat M L (ξ - ζ) * duHat L ζ := by
    intro M L ξ
    refine Summable.of_norm_bounded
      ((conv_l1_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (by simpa using (hAbd 0 hr hrr0 M L).1) (by simpa using hduHat_sum 0 L)).1 ξ)
      fun ζ => by rw [norm_mul]
  have hHhat_skew : ∀ ξ, IsSkewC (fun M => Hhat M ξ) := by
    intro ξ M σ
    have hg1 : gHat (M ∘ σ) ξ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * gHat M ξ := hgHat_skew ξ M σ
    change Hhat (M ∘ σ) ξ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * Hhat M ξ
    dsimp only [Hhat]
    rw [hg1, mul_sub]; congr 1
    have hsw : ∀ M' : Fin (q + 1) → Fin n,
        (∑ L : Fin (q + 1) → Fin n, ∑' ζ : Freq n, aHat M' L (ξ - ζ) * duHat L ζ) =
        ∑' ζ : Freq n, ∑ L : Fin (q + 1) → Fin n, aHat M' L (ξ - ζ) * duHat L ζ :=
      fun M' => (Summable.tsum_finsetSum fun L _ => hconv_a_du M' L ξ).symm
    rw [hsw (M ∘ σ), hsw M, ← tsum_mul_left]
    refine tsum_congr fun ζ => ?_
    exact isSkewC_tensor_contract (A := fun M' L => aHat M' L (ξ - ζ))
      (fun M' L τ => haHat_perm M' L (ξ - ζ) τ) (hduHat_skew ζ) M σ
  have hmode_pde : ∀ (K : Fin q → Fin n) (ξ : Freq n),
      -(((2 * Real.pi) ^ 2 * l2SqFreq ξ : ℝ) : ℂ) * uHat K ξ =
        ∑ i : Fin n, (2 * Real.pi * Complex.I * (ξ i : ℂ)) * Hhat (Fin.cons i K) ξ := by
    intro K ξ
    by_cases hξ : ξ = 0
    · subst hξ; simp [uHat]
    · have hl2 : 0 < l2Freq ξ := lt_of_lt_of_le one_pos (one_le_l2Freq hξ)
      have hsq : l2Freq ξ ^ 2 = l2SqFreq ξ :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hlhs : -(((2 * Real.pi) ^ 2 * l2SqFreq ξ : ℝ) : ℂ) * uHat K ξ =
          -(((2 * Real.pi * l2Freq ξ : ℝ) : ℂ)) * c K ξ := by
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
        have hl2c : ((l2Freq ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl2.ne'
        simp only [uHat, if_neg hξ, ← hsq]; push_cast; field_simp [hpi, hl2c]
      rw [hlhs, hc_fix K ξ, mul_add]
      have hrhs_eq : -(((2 * Real.pi * l2Freq ξ : ℝ) : ℂ)) * rhs K ξ =
          ∑ i : Fin n, (2 * Real.pi * Complex.I * (ξ i : ℂ)) * gHat (Fin.cons i K) ξ := by
        have hl2c : ((l2Freq ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl2.ne'
        simp only [rhs, if_neg hξ, rieszMult]
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        have hdiv : ((l2Freq ξ : ℝ) : ℂ) * ((ξ i : ℂ) / ((l2Freq ξ : ℝ) : ℂ)) = (ξ i : ℂ) :=
          mul_div_cancel₀ _ hl2c
        calc -(2 * (Real.pi : ℂ) * (l2Freq ξ : ℂ)) * -Complex.I *
              ((ξ i : ℂ) / (l2Freq ξ : ℂ) * gHat (Fin.cons i K) ξ)
            = 2 * (Real.pi : ℂ) * Complex.I *
                ((l2Freq ξ : ℂ) * ((ξ i : ℂ) / (l2Freq ξ : ℂ))) * gHat (Fin.cons i K) ξ := by ring
          _ = 2 * (Real.pi : ℂ) * Complex.I * (ξ i : ℂ) * gHat (Fin.cons i K) ξ := by rw [hdiv]
      have hstep_eq : -(((2 * Real.pi * l2Freq ξ : ℝ) : ℂ)) * stepOp aHat c K ξ =
          -(∑ i : Fin n, (2 * Real.pi * Complex.I * (ξ i : ℂ)) *
              ∑ L : Fin (q + 1) → Fin n, ∑' ζ : Freq n,
                aHat (Fin.cons i K) L (ξ - ζ) * duHat L ζ) := by
        have hl2c : ((l2Freq ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl2.ne'
        simp only [stepOp, if_neg hξ]
        rw [neg_mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfac : (((2 * Real.pi * l2Freq ξ : ℝ) : ℂ)) * (-Complex.I) * rieszMult i ξ =
            -(2 * Real.pi * Complex.I * (ξ i : ℂ)) := by
          simp only [rieszMult]; push_cast
          have hdiv : (l2Freq ξ : ℂ) * ((ξ i : ℂ) / (l2Freq ξ : ℂ)) = (ξ i : ℂ) :=
            mul_div_cancel₀ _ hl2c
          calc 2 * (Real.pi : ℂ) * (l2Freq ξ : ℂ) * (-Complex.I) * ((ξ i : ℂ) / (l2Freq ξ : ℂ))
              = -(2 * (Real.pi : ℂ) * Complex.I * ((l2Freq ξ : ℂ) *
                ((ξ i : ℂ) / (l2Freq ξ : ℂ)))) :=
                by ring
            _ = -(2 * (Real.pi : ℂ) * Complex.I * (ξ i : ℂ)) := by rw [hdiv]
        have hassoc : ∀ S : ℂ,
            (((2 * Real.pi * l2Freq ξ : ℝ) : ℂ)) * (rieszMult i ξ * S) =
              ((((2 * Real.pi * l2Freq ξ : ℝ) : ℂ)) * (-Complex.I) * rieszMult i ξ) *
                (Complex.I * S) := fun S => by
          calc (((2 * Real.pi * l2Freq ξ : ℝ) : ℂ)) * (rieszMult i ξ * S)
              = (((2 * Real.pi * l2Freq ξ : ℝ) : ℂ)) * rieszMult i ξ * S * (-(Complex.I ^ 2)) := by
                rw [Complex.I_sq, neg_neg, mul_one]; ring
            _ = ((((2 * Real.pi * l2Freq ξ : ℝ) : ℂ)) * (-Complex.I) * rieszMult i ξ) *
                (Complex.I * S) := by ring
        rw [hassoc, hfac, neg_mul, neg_inj, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun L _ => ?_
        have hsm_m : ∀ m : Fin (q + 1), Summable fun ζ : Freq n =>
            ((-1 : ℂ) ^ m.val) *
              (aHat (Fin.cons i K) L (ξ - ζ) *
                ((2 * Real.pi * Complex.I * (ζ (L m) : ℂ)) * uHat (m.removeNth L) ζ)) := by
          intro m
          refine Summable.of_norm_bounded
            ((conv_l1_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
              (by simpa using (hAbd 0 hr hrr0 (Fin.cons i K) L).1)
              (by simpa using hc_all 0 (m.removeNth L))).1 ξ) fun ζ => ?_
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, hsym_eq,
            norm_mul, norm_mul, Complex.norm_I, one_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (norm_nonneg _) (norm_rieszMult_le_one _ _)) (norm_nonneg _)
        rw [Finset.mul_sum]
        trans (∑ m : Fin (q + 1), ∑' ζ : Freq n, ((-1 : ℂ) ^ m.val) *
            (aHat (Fin.cons i K) L (ξ - ζ) *
              ((2 * Real.pi * Complex.I * (ζ (L m) : ℂ)) * uHat (m.removeNth L) ζ)))
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [← mul_assoc, ← tsum_mul_left]
          refine tsum_congr fun ζ => ?_
          rw [hsym_eq]; ring
        · rw [← Summable.tsum_finsetSum fun m _ => hsm_m m]
          refine tsum_congr fun ζ => ?_
          dsimp only [duHat]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
      rw [hrhs_eq, hstep_eq, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm
  -- Gauge identity `δ₀ u = 0` on Fourier modes:
  have hgauge : ∀ (p : ℕ) (hpq : q = p + 1),
      ∀ (J : Fin p → Fin n) (ξ : Freq n),
        ∑ j : Fin n, (2 * Real.pi * Complex.I * (ξ j : ℂ)) *
          uHat (fun m : Fin q => Fin.cons (α := fun _ => Fin n) j J (m.cast hpq)) ξ = 0 := by
    intro p hpq J ξ
    subst hpq
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · have hlap_ne : -(((2 * Real.pi) ^ 2 * l2SqFreq ξ : ℝ) : ℂ) ≠ 0 := by
        have hpos : 0 < (2 * Real.pi) ^ 2 * l2SqFreq ξ :=
          mul_pos (by positivity) (lt_of_lt_of_le one_pos (one_le_l2SqFreq hξ))
        exact neg_ne_zero.mpr (by exact_mod_cast hpos.ne')
      refine mul_left_cancel₀ hlap_ne ?_
      rw [mul_zero, Finset.mul_sum]
      have hexp : (∑ j : Fin n, -(((2 * Real.pi) ^ 2 * l2SqFreq ξ : ℝ) : ℂ) *
          ((2 * Real.pi * Complex.I * (ξ j : ℂ)) * uHat (Fin.cons j J) ξ)) =
          ∑ j : Fin n, ∑ i : Fin n,
            ((2 * Real.pi * Complex.I * (ξ j : ℂ)) * (2 * Real.pi * Complex.I * (ξ i : ℂ))) *
              Hhat (Fin.cons i (Fin.cons j J)) ξ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : -(((2 * Real.pi) ^ 2 * l2SqFreq ξ : ℝ) : ℂ) *
            ((2 * Real.pi * Complex.I * (ξ j : ℂ)) * uHat (Fin.cons j J) ξ) =
            (2 * Real.pi * Complex.I * (ξ j : ℂ)) *
              (-(((2 * Real.pi) ^ 2 * l2SqFreq ξ : ℝ) : ℂ) * uHat (Fin.cons j J) ξ) := by ring
        rw [h1, hmode_pde (Fin.cons j J) ξ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      change (∑ j : Fin n, -(((2 * Real.pi) ^ 2 * l2SqFreq ξ : ℝ) : ℂ) *
        ((2 * Real.pi * Complex.I * (ξ j : ℂ)) * uHat (Fin.cons j J) ξ)) = 0
      rw [hexp]
      have hanti : (∑ j : Fin n, ∑ i : Fin n,
          ((2 * Real.pi * Complex.I * (ξ j : ℂ)) * (2 * Real.pi * Complex.I * (ξ i : ℂ))) *
            Hhat (Fin.cons i (Fin.cons j J)) ξ) =
          -(∑ j : Fin n, ∑ i : Fin n,
            ((2 * Real.pi * Complex.I * (ξ j : ℂ)) * (2 * Real.pi * Complex.I * (ξ i : ℂ))) *
              Hhat (Fin.cons i (Fin.cons j J)) ξ) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsw := isSkewC_cons_swap (hHhat_skew ξ) j i J
        rw [hsw]; ring
      have h2 : (2 : ℂ) * (∑ j : Fin n, ∑ i : Fin n,
          ((2 * Real.pi * Complex.I * (ξ j : ℂ)) * (2 * Real.pi * Complex.I * (ξ i : ℂ))) *
            Hhat (Fin.cons i (Fin.cons j J)) ξ) = 0 := by
        calc (2 : ℂ) * _ = _ + _ := two_mul _
          _ = -_ + _ := by conv_lhs => arg 1; rw [hanti]
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hdiv_du : ∀ (K : Fin q → Fin n) (ξ : Freq n),
      (∑ i : Fin n, (2 * Real.pi * Complex.I * (ξ i : ℂ)) * duHat (Fin.cons i K) ξ) =
        -(((2 * Real.pi) ^ 2 * l2SqFreq ξ : ℝ) : ℂ) * uHat K ξ := by
    intro K ξ
    have hlap_id : (∑ i : Fin n, (2 * Real.pi * Complex.I * (ξ i : ℂ)) *
        ((2 * Real.pi * Complex.I * (ξ i : ℂ)) * uHat K ξ)) =
        -(((2 * Real.pi) ^ 2 * l2SqFreq ξ : ℝ) : ℂ) * uHat K ξ := by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]; congr 1
      unfold l2SqFreq; push_cast
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hIi : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (4 * (Real.pi : ℂ) ^ 2 * (ξ i : ℂ) ^ 2) * hIi
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · subst hq0
      have h0 : ∀ i : Fin n, duHat (Fin.cons i K) ξ =
          (2 * Real.pi * Complex.I * (ξ i : ℂ)) * uHat K ξ := fun i => by
        dsimp only [duHat]; rw [Fin.sum_univ_one]
        have hr : Fin.removeNth (α := fun _ => Fin n) (0 : Fin 1) (Fin.cons i K) = K :=
          Subsingleton.elim _ _
        simp [hr]
      simp_rw [h0]; exact hlap_id
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
      have hsplit : ∀ i : Fin n, duHat (Fin.cons i K) ξ =
          (2 * Real.pi * Complex.I * (ξ i : ℂ)) * uHat K ξ -
            ∑ t : Fin (p + 1), ((-1 : ℂ) ^ t.val) * (2 * Real.pi * Complex.I * (ξ (K t) : ℂ)) *
              uHat (Fin.cons i (t.removeNth K)) ξ := fun i => by
        dsimp only [duHat]; rw [Fin.sum_univ_succ]
        have h0 : Fin.removeNth (α := fun _ => Fin n) (0 : Fin (p + 2)) (Fin.cons i K) = K := by
          funext s; rfl
        have hs : ∀ t : Fin (p + 1),
            Fin.removeNth (α := fun _ => Fin n) t.succ (Fin.cons i K) =
            Fin.cons i (t.removeNth K) := fun t => by
          funext s; refine Fin.cases rfl (fun u => ?_) s
          simp [Fin.removeNth, Fin.succ_succAbove_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, h0, Fin.val_succ, pow_succ,
          Fin.cons_succ, hs, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun t _ => by ring
      simp_rw [hsplit, mul_sub, Finset.sum_sub_distrib]
      have hzero2 : (∑ i : Fin n, (2 * Real.pi * Complex.I * (ξ i : ℂ)) *
          ∑ t : Fin (p + 1), ((-1 : ℂ) ^ t.val) * (2 * Real.pi * Complex.I * (ξ (K t) : ℂ)) *
            uHat (Fin.cons i (t.removeNth K)) ξ) = 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t _ => ?_
        have heq : (∑ i : Fin n, (2 * Real.pi * Complex.I * (ξ i : ℂ)) *
            (((-1 : ℂ) ^ t.val) * (2 * Real.pi * Complex.I * (ξ (K t) : ℂ)) *
              uHat (Fin.cons i (t.removeNth K)) ξ)) =
            (((-1 : ℂ) ^ t.val) * (2 * Real.pi * Complex.I * (ξ (K t) : ℂ))) *
              (∑ i : Fin n, (2 * Real.pi * Complex.I * (ξ i : ℂ)) *
                uHat (Fin.cons i (t.removeNth K)) ξ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        have hg0 : (∑ i : Fin n, (2 * Real.pi * Complex.I * (ξ i : ℂ)) *
            uHat (Fin.cons i (t.removeNth K)) ξ) = 0 := hgauge p rfl (t.removeNth K) ξ
        rw [heq, hg0, mul_zero]
      rw [hzero2, sub_zero]; exact hlap_id
  -- Build smooth real `q`-form `u` and set `eta := φ₀ - extDeriv u`.
  let u : Form n q := formOfSkew (fun K w => (evalSeries (uHat K) w).re)
  have huHat_sk : ∀ ξ, IsSkewC (fun K => uHat K ξ) := fun ξ K σ => by
    by_cases hξ : ξ = 0
    · simp [uHat, hξ]
    · have hcs : c (K ∘ ⇑σ) ξ = ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * c K ξ := hc_skew ξ K σ
      simp only [uHat, if_neg hξ]; rw [hcs]; ring
  obtain ⟨hu_cd, hdu_eval0, hdu_cd, hddu⟩ := pDeriv_u_from_modes uHat huHat_sk huHat_sum
  have hdu_eval : ∀ (z : Coord n) (L : Fin (q + 1) → Fin n),
      extDeriv u z (fun m => eVec (L m)) = (evalSeries (duHat L) z).re := fun z L => by
    rw [hdu_eval0 z L]; congr 2; ext ξ
    exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
  have hpDeriv_re : ∀ {b : Freq n → ℂ},
      (Summable fun ξ : Freq n => (1 + l1Freq ξ) * ‖b ξ‖) →
      ∀ (i : Fin n) (z : Coord n),
        pDeriv i (fun w => (evalSeries b w).re) z =
          (evalSeries (fun ξ => 2 * Real.pi * Complex.I * (ξ i : ℂ) * b ξ) z).re :=
    fun hb i z => evalSeries_re_pDeriv hb i z
  let eta : Form n (q + 1) := fun z => φ₀ z - extDeriv u z
  have heta_cd : ContDiff ℝ ∞ eta := hφ_cd.sub hdu_cd
  -- (1) `eta` is globally closed (`d φ₀ = 0` and `d(d u) = 0`):
  have heta_closed : ∀ z : Coord n, extDeriv eta z = 0 := fun z => by
    have hdd : extDeriv (extDeriv u) z = 0 := by
      simpa using extDerivWithin_extDerivWithin_apply (s := Set.univ) (x := z)
        hu_cd.contDiffAt.contDiffWithinAt
        (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
        uniqueDiffOn_univ (by simp) (Set.mem_univ z)
    have hd1 : DifferentiableAt ℝ φ₀ z :=
      hφ_cd.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hd2 : DifferentiableAt ℝ (extDeriv u) z :=
      hdu_cd.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hneg : extDeriv (fun w => -extDeriv u w) z = -extDeriv (extDeriv u) z := by
      ext v
      have hd2n : DifferentiableAt ℝ (fun w => -extDeriv u w) z := hd2.neg
      rw [extDeriv_apply hd2n, ContinuousAlternatingMap.neg_apply, extDeriv_apply hd2,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      change (-1) ^ m.val • fderiv ℝ (-(fun w => extDeriv u w (m.removeNth v))) z (v m) = _
      rw [fderiv_neg]; simp
    have hsub : eta = φ₀ + fun w => -extDeriv u w := funext fun w => sub_eq_add_neg _ _
    have hd2n : DifferentiableAt ℝ (fun w => -extDeriv u w) z := hd2.fun_neg
    rw [hsub, extDeriv_add hd1 hd2n, hneg, hφ_closed z, hdd, neg_zero, add_zero]
  -- (2) `eta` is coclosed for `z ↦ h' (r • z)` on `Metric.ball 0 (1 / 4)`:
  have heta_cocl : CoclosedOn (fun z => h' (r • z)) (Metric.ball 0 (1 / 4)) eta := by
    have hhr_metric : IsChartMetric (fun z => h' (r • z)) (Metric.ball 0 (1 / 4)) := by
      refine ⟨fun a b => ?_, fun z hz => hh'.2 _ (hball_in z hz)⟩
      have hsc : ContDiff ℝ ∞ (fun z : Coord n => r • z) := contDiff_id.const_smul r
      exact (hh'.1 a b).comp hsc.contDiffOn hball_in
    rw [coclosedOn_iff_comp Metric.isOpen_ball hhr_metric heta_cd.contDiffOn]
    intro z hz K
    -- On `Metric.ball 0 (1 / 4)`, `h' (r • w) = cutMetric h' r w` and `|w i| < 1 / 2`.
    have hcube : ∀ w ∈ Metric.ball (0 : Coord n) (1 / 4), ∀ j : Fin n, |w j| < 1 / 2 := by
      intro w hw j
      have h1 : |w j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w j
      have h2 : ‖w‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      linarith
    have hdelta_sum : ∀ (β : Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ) (M : Fin (q + 1) → Fin n),
        (∑ L : Fin (q + 1) → Fin n, deltaTensor M L * β (fun m => eVec (L m))) =
          β (fun m => eVec (M m)) := fun β M => by
      rw [Finset.sum_eq_single M]
      · simp [deltaTensor]
      · intro L _ hLM
        have hex : ∃ m, M m ≠ L m := by by_contra h; push Not at h; exact hLM (funext h).symm
        obtain ⟨m, hm⟩ := hex
        have h0 : deltaTensor M L = 0 := Finset.prod_eq_zero (Finset.mem_univ m) (if_neg hm)
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ M) h
    have hfn_eq : ∀ i : Fin n,
        (fun w : Coord n => ∑ L, metricTensor (fun y => h' (r • y)) w (Fin.cons i K) L *
          eta w (fun m => eVec (L m))) =ᶠ[𝓝 z]
        fun w => φ₀ w (fun m => eVec ((Fin.cons i K : Fin (q + 1) → Fin n) m)) +
          ((evalSeries (Hhat (Fin.cons i K)) w).re -
            (evalSeries (duHat (Fin.cons i K)) w).re) := by
      intro i
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => ?_
      have hmt : ∀ M L, metricTensor (fun y => h' (r • y)) w M L =
          deltaTensor M L + aT r w M L := fun M L => by
        have hceq : metricTensor (fun y => h' (r • y)) w M L =
            metricTensor (cutMetric h' r) w M L := by
          simp only [metricTensor, hcut_in r w (Metric.ball_subset_closedBall hw)]
        rw [hceq]; dsimp only [aT]; ring
      have hre_H : (evalSeries (Hhat (Fin.cons i K)) w).re =
          gD r (Fin.cons i K) w -
            ∑ L, aT r w (Fin.cons i K) L * (evalSeries (duHat L) w).re := by
        have hconv_s : ∀ L, Summable fun ξ : Freq n =>
            (∑' ζ : Freq n, aHat (Fin.cons i K) L (ξ - ζ) * duHat L ζ) * expMode ξ w := fun L =>
          Summable.of_norm_bounded
            ((conv_l1_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
              (by simpa using (hAbd 0 hr hrr0 (Fin.cons i K) L).1)
              (by simpa using hduHat_sum 0 L)).2.1)
            fun ξ => by
              rw [norm_mul, norm_expMode, mul_one]
              exact (norm_tsum_le_tsum_norm (hconv_a_du (Fin.cons i K) L ξ).norm).trans
                ((hconv_a_du (Fin.cons i K) L ξ).norm.tsum_le_tsum
                  (fun ζ => by rw [norm_mul])
                  ((conv_l1_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
                    (by simpa using (hAbd 0 hr hrr0 (Fin.cons i K) L).1)
                    (by simpa using hduHat_sum 0 L)).1 ξ))
        have hH_ev : evalSeries (Hhat (Fin.cons i K)) w =
            evalSeries (gHat (Fin.cons i K)) w -
              ∑ L, evalSeries (aHat (Fin.cons i K) L) w * evalSeries (duHat L) w := by
          have hmul : ∀ L, evalSeries (aHat (Fin.cons i K) L) w * evalSeries (duHat L) w =
              evalSeries (fun ξ => ∑' ζ, aHat (Fin.cons i K) L (ξ - ζ) * duHat L ζ) w :=
            fun L => evalSeries_mul (by simpa using (hAbd 0 hr hrr0 (Fin.cons i K) L).1)
              (by simpa using hduHat_sum 0 L) w
          simp_rw [hmul]
          unfold evalSeries
          have h1 : (fun ξ : Freq n => Hhat (Fin.cons i K) ξ * expMode ξ w) = fun ξ =>
              gHat (Fin.cons i K) ξ * expMode ξ w -
                ∑ L, (∑' ζ, aHat (Fin.cons i K) L (ξ - ζ) * duHat L ζ) * expMode ξ w := by
            ext ξ; simp [Hhat, sub_mul, Finset.sum_mul]
          simp_rw [h1]
          rw [(summable_evalSeries (by simpa using (hBbd 0 hr hrr0 (Fin.cons i K)).1) w).tsum_sub
            (summable_sum fun L _ => hconv_s L),
            Summable.tsum_finsetSum fun L _ => hconv_s L]
        rw [hH_ev, evalSeries_fCoeff_eq (hgD_cd_z hrt (Fin.cons i K))
          (hgD_supp r (Fin.cons i K)) (hcube w hw)]
        have ha_ev : ∀ L, evalSeries (aHat (Fin.cons i K) L) w = (aT r w (Fin.cons i K) L : ℂ) :=
          fun L => evalSeries_fCoeff_eq (haT_cd_z hrt (Fin.cons i K) L)
            (haT_supp r (Fin.cons i K) L) (hcube w hw)
        simp_rw [ha_ev]
        simp [Complex.sub_re, Complex.re_sum, Complex.mul_re]
      simp only [eta, ContinuousAlternatingMap.sub_apply, hmt, hre_H]
      simp_rw [← hdu_eval w]
      have hexp : (∑ L, (deltaTensor (Fin.cons i K) L + aT r w (Fin.cons i K) L) *
          (φ₀ w (fun m => eVec (L m)) - extDeriv u w (fun m => eVec (L m)))) =
          (∑ L, deltaTensor (Fin.cons i K) L * φ₀ w (fun m => eVec (L m))) +
          gD r (Fin.cons i K) w -
          (∑ L, deltaTensor (Fin.cons i K) L * extDeriv u w (fun m => eVec (L m))) -
          (∑ L, aT r w (Fin.cons i K) L * extDeriv u w (fun m => eVec (L m))) := by
        dsimp only [gD]
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun L _ => by ring
      rw [hexp, hdelta_sum (φ₀ w) (Fin.cons i K), hdelta_sum (extDeriv u w) (Fin.cons i K)]
      ring
    have hHhat_sum1 : ∀ M, Summable fun ξ : Freq n => (1 + l1Freq ξ) * ‖Hhat M ξ‖ := fun M => by
      have hsub_sm : ∀ L, Summable fun ξ : Freq n =>
          (1 + l1Freq ξ) * ‖∑' ζ, aHat M L (ξ - ζ) * duHat L ζ‖ := fun L => by
        have hmaj := (conv_l1_le
          (a := fun η => (1 + l1Freq η) * ‖aHat M L η‖)
          (b := fun ζ => (1 + l1Freq ζ) * ‖duHat L ζ‖)
          (fun η => mul_nonneg (by linarith [l1Freq_nonneg η]) (norm_nonneg _))
          (fun ζ => mul_nonneg (by linarith [l1Freq_nonneg ζ]) (norm_nonneg _))
          (by simpa using (hAbd 1 hr hrr0 M L).1)
          (by simpa using hduHat_sum 1 L))
        refine Summable.of_nonneg_of_le
          (fun ξ => mul_nonneg (by linarith [l1Freq_nonneg ξ]) (norm_nonneg _))
          (fun ξ => ?_) hmaj.2.1
        have h1 := mul_le_mul_of_nonneg_left
          ((norm_tsum_le_tsum_norm (hconv_a_du M L ξ).norm).trans
            ((hconv_a_du M L ξ).norm.tsum_le_tsum (fun ζ => le_of_eq (norm_mul _ _))
              ((conv_l1_le (a := fun η => ‖aHat M L η‖) (b := fun ζ => ‖duHat L ζ‖)
                (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
                (by simpa using (hAbd 0 hr hrr0 M L).1)
                (by simpa using hduHat_sum 0 L)).1 ξ)))
          (by linarith [l1Freq_nonneg ξ] : 0 ≤ 1 + l1Freq ξ)
        refine h1.trans ?_
        rw [← tsum_mul_left]
        refine (((conv_l1_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
          (by simpa using (hAbd 0 hr hrr0 M L).1)
          (by simpa using hduHat_sum 0 L)).1 ξ).mul_left _).tsum_le_tsum (fun ζ => ?_) (hmaj.1 ξ)
        have htri : 1 + l1Freq ξ ≤ (1 + l1Freq (ξ - ζ)) * (1 + l1Freq ζ) := by
          have h0 : l1Freq ξ ≤ l1Freq (ξ - ζ) + l1Freq ζ := by
            simpa using l1Freq_add_le (ξ - ζ) ζ
          nlinarith [mul_nonneg (l1Freq_nonneg (ξ - ζ)) (l1Freq_nonneg ζ)]
        calc (1 + l1Freq ξ) * (‖aHat M L (ξ - ζ)‖ * ‖duHat L ζ‖)
            ≤ ((1 + l1Freq (ξ - ζ)) * (1 + l1Freq ζ)) *
                (‖aHat M L (ξ - ζ)‖ * ‖duHat L ζ‖) :=
              mul_le_mul_of_nonneg_right htri (by positivity)
          _ = ((1 + l1Freq (ξ - ζ)) * ‖aHat M L (ξ - ζ)‖) *
                ((1 + l1Freq ζ) * ‖duHat L ζ‖) := by ring
      have hg1 : Summable fun ξ : Freq n => (1 + l1Freq ξ) * ‖gHat M ξ‖ := by
        simpa only [pow_one] using (hBbd 1 hr hrr0 M).1
      have hmaj1 : Summable fun ξ : Freq n =>
          (1 + l1Freq ξ) * ‖gHat M ξ‖ +
            ∑ L : Fin (q + 1) → Fin n,
              (1 + l1Freq ξ) * ‖∑' ζ, aHat M L (ξ - ζ) * duHat L ζ‖ :=
        hg1.add (summable_sum fun L _ => hsub_sm L)
      refine Summable.of_nonneg_of_le
        (fun ξ => mul_nonneg (by linarith [l1Freq_nonneg ξ]) (norm_nonneg _))
        (fun ξ => ?_) hmaj1
      have h1 : ‖Hhat M ξ‖ ≤ ‖gHat M ξ‖ + ∑ L, ‖∑' ζ, aHat M L (ξ - ζ) * duHat L ζ‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith [l1Freq_nonneg ξ] : 0 ≤ 1 + l1Freq ξ)
      rwa [mul_add, Finset.mul_sum] at h2
    have hpd_i : ∀ i : Fin n,
        pDeriv i (fun w => ∑ L, metricTensor (fun y => h' (r • y)) w (Fin.cons i K) L *
          eta w (fun m => eVec (L m))) z =
        pDeriv i (fun w => φ₀ w (fun m => eVec ((Fin.cons i K : Fin (q + 1) → Fin n) m))) z +
          ((evalSeries (fun ξ => 2 * Real.pi * Complex.I * (ξ i : ℂ) *
              Hhat (Fin.cons i K) ξ) z).re -
            (evalSeries (fun ξ => 2 * Real.pi * Complex.I * (ξ i : ℂ) *
              duHat (Fin.cons i K) ξ) z).re) := by
      intro i
      unfold pDeriv
      rw [(hfn_eq i).fderiv_eq]
      have hd_φ : DifferentiableAt ℝ (fun w => φ₀ w (fun m => eVec ((Fin.cons i K : Fin (q + 1) →
        Fin n) m))) z :=
        ((evalAltCLM _).contDiff.comp hφ_cd).contDiffAt.differentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hdiff_re : ∀ {c' : Freq n → ℂ},
          Summable (fun ξ => (1 + l1Freq ξ) * ‖c' ξ‖) →
          DifferentiableAt ℝ (fun w => (evalSeries c' w).re) z := fun {c'} hc' => by
        have hc0 : Summable fun ξ => ‖c' ξ‖ :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun ξ => by nlinarith [l1Freq_nonneg ξ, norm_nonneg (c' ξ)]) hc'
        exact Complex.reCLM.differentiableAt.comp z
          (hasFDerivAt_tsum (u := fun ξ => 2 * Real.pi * ((1 + l1Freq ξ) * ‖c' ξ‖))
            (hc'.mul_left _) (fun ξ w => (hasFDerivAt_expMode ξ w).const_mul (c' ξ))
            (fun ξ w => ContinuousLinearMap.opNorm_le_bound _
              (mul_nonneg (by positivity)
                (mul_nonneg (by linarith [l1Freq_nonneg ξ]) (norm_nonneg _)))
              fun v => by
                simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
                  Complex.ofRealCLM_apply, smul_eq_mul, norm_mul, norm_expMode, Complex.norm_I,
                  norm_mul, Complex.norm_ofNat, Complex.norm_real,
                    Real.norm_of_nonneg Real.pi_pos.le,
                  mul_one]
                have hp : ‖phaseCLM ξ v‖ ≤ (1 + l1Freq ξ) * ‖v‖ :=
                  ((phaseCLM ξ).le_opNorm v).trans
                    (mul_le_mul_of_nonneg_right ((norm_phaseCLM_le ξ).trans (by linarith))
                      (norm_nonneg v))
                have hle := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
                  (norm_nonneg (c' ξ))
                linarith)
            (summable_evalSeries hc0 0) z).differentiableAt
      have hd_H := hdiff_re (hHhat_sum1 (Fin.cons i K))
      have hd_D := hdiff_re (by simpa only [pow_one] using hduHat_sum 1 (Fin.cons i K))
      rw [fderiv_fun_add hd_φ (hd_H.fun_sub hd_D), _root_.add_apply, fderiv_fun_sub hd_H hd_D,
        _root_.sub_apply]
      exact congrArg₂ (· + ·) rfl (congrArg₂ (· - ·)
        (hpDeriv_re (hHhat_sum1 (Fin.cons i K)) i z)
        (hpDeriv_re (by simpa only [pow_one] using hduHat_sum 1 (Fin.cons i K)) i z))
    simp_rw [hpd_i]
    rw [Finset.sum_add_distrib, hφ_cocl z K, zero_add, Finset.sum_sub_distrib]
    have hsm_dH : ∀ i : Fin n, Summable fun ξ : Freq n =>
        (2 * Real.pi * Complex.I * (ξ i : ℂ) * Hhat (Fin.cons i K) ξ) * expMode ξ z := fun i => by
      refine Summable.of_norm_bounded ((hHhat_sum1 (Fin.cons i K)).mul_left (2 * Real.pi))
        fun ξ => ?_
      rw [norm_mul, norm_expMode, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_intCast]
      have hi0 : |(ξ i : ℝ)| ≤ l1Freq ξ :=
        Finset.single_le_sum (f := fun j : Fin n => |(ξ j : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
      have hi : |(ξ i : ℝ)| ≤ 1 + l1Freq ξ := by linarith
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) (norm_nonneg (Hhat (Fin.cons i K) ξ))
      linarith
    have hsm_dD : ∀ i : Fin n, Summable fun ξ : Freq n =>
        (2 * Real.pi * Complex.I * (ξ i : ℂ) * duHat (Fin.cons i K) ξ) * expMode ξ z := fun i => by
      refine Summable.of_norm_bounded
        ((show Summable fun ξ => (1 + l1Freq ξ) * ‖duHat (Fin.cons i K) ξ‖ by
          simpa using hduHat_sum 1 (Fin.cons i K)).mul_left (2 * Real.pi)) fun ξ => ?_
      rw [norm_mul, norm_expMode, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_intCast]
      have hi0 : |(ξ i : ℝ)| ≤ l1Freq ξ :=
        Finset.single_le_sum (f := fun j : Fin n => |(ξ j : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
      have hi : |(ξ i : ℝ)| ≤ 1 + l1Freq ξ := by linarith
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) (norm_nonneg (duHat (Fin.cons i K) ξ))
      linarith
    have heq_sums : (∑ i : Fin n,
        evalSeries (fun ξ => 2 * Real.pi * Complex.I * (ξ i : ℂ) * Hhat (Fin.cons i K) ξ) z) =
        ∑ i : Fin n,
        evalSeries (fun ξ => 2 * Real.pi * Complex.I * (ξ i : ℂ) * duHat (Fin.cons i K) ξ) z := by
      unfold evalSeries
      rw [← Summable.tsum_finsetSum fun i _ => hsm_dH i,
        ← Summable.tsum_finsetSum fun i _ => hsm_dD i]
      refine tsum_congr fun ξ => ?_
      simp only [← Finset.sum_mul, ← hmode_pde K ξ, hdiv_du K ξ]
    rw [← Complex.re_sum, ← Complex.re_sum, heq_sums, sub_self]
  -- (3) `0`-jet and `1`-jet `O(r)` bounds at `z = 0`:
  have hdu_norm_le : ∀ (L : Fin (q + 1) → Fin n) (ξ : Freq n),
      ‖duHat L ξ‖ ≤ ∑ m : Fin (q + 1), ‖c (m.removeNth L) ξ‖ := fun L ξ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hsym_eq, norm_mul, norm_mul,
        Complex.norm_I, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_rieszMult_le_one _ _))
  obtain ⟨hnorm0, hnorm1⟩ := du_jet01_bounds hφ_cd hdu_cd
    (fun K => by simpa only [pow_zero, one_mul] using hc_all 0 K)
    (fun K => by simpa only [pow_one] using hc_all 1 K)
    (fun L => by simpa only [pow_zero, one_mul] using hduHat_sum 0 L)
    (fun L => by simpa only [pow_one] using hduHat_sum 1 L)
    hdu_norm_le hdu_eval hr.le hC_pos.le hc0_bd hc1_bd
    ((le_max_left K0 K1).trans (by linarith [show max K0 K1 ≤
      C from le_add_of_nonneg_right zero_le_one]))
    ((le_of_eq (by dsimp only [K1, altSumNorm]; ring)).trans
      ((le_max_right K0 K1).trans (le_add_of_nonneg_right zero_le_one)))
  exact ⟨eta, heta_cd, heta_closed, heta_cocl, hnorm0, hnorm1⟩

/-- Dilation `ζ y = eta (r⁻¹ • y)` preserves smoothness, closedness, and coclosedness from
`z ↦ h' (r • z)` on `ball 0 (1 / 4)` to `h'` on `ball 0 (r / 4)`. -/
private lemma rescale_harmonic_ball {n q : ℕ} {h' : MetricCoefficients n} {W : Set (Coord n)}
    (hh' : IsChartMetric h' W) {r : ℝ} (hr : 0 < r)
    (hball : ∀ z ∈ Metric.ball (0 : Coord n) (1 / 4), r • z ∈ W)
    {eta : Form n (q + 1)} (heta_cd : ContDiff ℝ ∞ eta)
    (heta_cl : ∀ z : Coord n, extDeriv eta z = 0)
    (heta_co : CoclosedOn (fun z => h' (r • z)) (Metric.ball 0 (1 / 4)) eta) :
    Metric.ball (0 : Coord n) (r / 4) ⊆ W ∧
      ContDiff ℝ ∞ (fun y : Coord n => eta (r⁻¹ • y)) ∧
      (∀ y : Coord n, extDeriv (fun w => eta (r⁻¹ • w)) y = 0) ∧
      CoclosedOn h' (Metric.ball 0 (r / 4)) (fun y => eta (r⁻¹ • y)) := by
  have hB : IsUnit (r • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero n hr.ne')
  have hsub : MapsTo (fun z : Coord n => (0 : Coord n) + (r • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z)
      (Metric.ball 0 (1 / 4)) W := fun z hz => by
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using hball z hz
  have hco_scaled : CoclosedOn
      (fun z => (r • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ *
        h' ((0 : Coord n) + (r • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z) *
        (r • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (Metric.ball 0 (1 / 4)) eta := by
    intro z hz vs
    have hrd : raisedDensity
        (fun w => (r • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ *
          h' ((0 : Coord n) + (r • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w) *
          (r • (1 : Matrix (Fin n) (Fin n) ℝ))) eta =ᶠ[𝓝 z]
        (r ^ (n : ℝ) * (r ^ (-(2 : ℝ))) ^ (q + 1)) •
          raisedDensity (fun w => h' (r • w)) eta := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => ?_
      have hpd : (h' (r • w)).PosDef := hh'.2 _ (hball w hw)
      have hmat : (r • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ *
          h' ((0 : Coord n) + (r • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w) *
          (r • (1 : Matrix (Fin n) (Fin n) ℝ)) = (r ^ 2) • h' (r • w) := by
        simp [Matrix.transpose_smul, Matrix.smul_mulVec, smul_smul, sq]
      have hinv : ((r ^ 2) • h' (r • w))⁻¹ = (r ^ 2)⁻¹ • (h' (r • w))⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'),
          one_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hpd.det_pos.ne')]
      have hsqrt : Real.sqrt ((r ^ 2) • h' (r • w)).det =
          r ^ (n : ℝ) * Real.sqrt (h' (r • w)).det := by
        rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity)]
        congr 1
        have : (r ^ 2) ^ n = (r ^ n) ^ 2 := by ring
        rw [this, Real.sqrt_sq (pow_nonneg hr.le n), Real.rpow_natCast]
      ext v
      simp only [raisedDensity, hmat, hsqrt, hinv, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        smul_eq_mul]
      have harg : (fun m : Fin (q + 1) =>
          (((r ^ 2)⁻¹ • (h' (r • w))⁻¹).mulVecLin.toContinuousLinearMap) (v m)) =
          fun m => (r ^ (-(2 : ℝ))) • ((h' (r • w))⁻¹ *ᵥ v m) := by
        ext m j
        have hr2 : (r ^ 2)⁻¹ = r ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg hr.le]; norm_cast
        show (((r ^ 2)⁻¹ • (h' (r • w))⁻¹) *ᵥ v m) j =
          (r ^ (-(2 : ℝ)) • ((h' (r • w))⁻¹ *ᵥ v m)) j
        rw [Matrix.smul_mulVec, hr2]
      change r ^ (n : ℝ) * Real.sqrt (h' (r • w)).det *
          eta w (fun m => (((r ^ 2)⁻¹ • (h' (r • w))⁻¹).mulVecLin.toContinuousLinearMap) (v m)) = _
      rw [harg]
      have halt := (eta w).toMultilinearMap.map_smul_univ
        (fun _ : Fin (q + 1) => r ^ (-(2 : ℝ))) (fun m => (h' (r • w))⁻¹ *ᵥ v m)
      change r ^ (n : ℝ) * Real.sqrt (h' (r • w)).det *
          (eta w).toMultilinearMap (fun m => r ^ (-(2 : ℝ)) • ((h' (r • w))⁻¹ *ᵥ v m)) = _
      rw [halt]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      change r ^ (n : ℝ) * Real.sqrt (h' (r • w)).det *
          ((r ^ (-(2 : ℝ))) ^ (q + 1) * eta w (fun m => (h' (r • w))⁻¹ *ᵥ v m)) =
        r ^ (n : ℝ) * (r ^ (-(2 : ℝ))) ^ (q + 1) *
          (Real.sqrt (h' (r • w)).det * eta w (fun m => (h' (r • w))⁻¹ *ᵥ v m))
      ring
    have hsm : ∀ i : Fin n,
        (fderiv ℝ (raisedDensity (fun w => (r • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ *
          h' ((0 : Coord n) + (r • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w) *
          (r • (1 : Matrix (Fin n) (Fin n) ℝ))) eta) z (eVec i)) (Fin.cons (eVec i) vs) =
        (r ^ (n : ℝ) * (r ^ (-(2 : ℝ))) ^ (q + 1)) *
          (fderiv ℝ (raisedDensity (fun w => h' (r • w)) eta) z (eVec i)) (Fin.cons (eVec i) vs) :=
      fun i => by
        have hhm : IsChartMetric (fun w => h' (r • w)) (Metric.ball 0 (1 / 4)) :=
          ⟨fun a b => (hh'.1 a b).comp (contDiff_id.const_smul r).contDiffOn hball,
            fun w hw => hh'.2 _ (hball w hw)⟩
        have hdd : DifferentiableAt ℝ (raisedDensity (fun w => h' (r • w)) eta) z :=
          ((contDiffOn_raisedDensity hhm heta_cd.contDiffOn).contDiffAt
            (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        rw [hrd.fderiv_eq, fderiv_const_smul hdd]; simp
    change ∑ i : Fin n, _ = (0 : ℝ)
    simp_rw [show ∀ i : Fin n, (Pi.single i (1 : ℝ) : Coord n) = eVec i from fun _ => rfl, hsm]
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (heta_co z hz vs)
  let V : Set (Coord n) := (fun y : Coord n => (r • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (y -
    0)) ⁻¹' Metric.ball 0 (1 / 4)
  let ηV : Form n (q + 1) := fun y => pullMatrixCLM (r • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    (eta ((r • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (y - 0)))
  have hηV_def : ∀ y, ηV y = pullMatrixCLM (r • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    (eta ((r • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (y - 0))) := fun _ => rfl
  obtain ⟨_, _, hV_sub, _, _, hηV_co⟩ :=
    affine_pushforward_harmonic (y₀ := (0 : Coord n)) hB Metric.isOpen_ball
      (Metric.mem_ball_self (by norm_num)) hsub heta_cd.contDiffOn hh'
      (fun z _ => heta_cl z) hco_scaled
  have hBinv : (r • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = r⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hV_eq : Metric.ball (0 : Coord n) (r / 4) ⊆ V := fun y hy => by
    change (r • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (y - 0) ∈ Metric.ball (0 : Coord n) (1 / 4)
    rw [hBinv, sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec, Metric.mem_ball, dist_zero_right,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hy' : ‖y‖ < r / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    rw [inv_mul_lt_iff₀ hr]; linarith
  have hηV_eq : ∀ y : Coord n, eta (r⁻¹ • y) = (r ^ (q + 1)) • ηV y := fun y => by
    rw [hηV_def y, hBinv, sub_zero]
    ext v
    have halt := (eta (r⁻¹ • y)).toMultilinearMap.map_smul_univ
      (fun _ : Fin (q + 1) => r⁻¹) v
    simp only [ContinuousAlternatingMap.smul_apply, pullMatrixCLM_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul]
    change (eta (r⁻¹ • y)).toMultilinearMap v =
      r ^ (q + 1) * (eta (r⁻¹ • y)).toMultilinearMap (fun m => r⁻¹ • v m)
    rw [halt]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
      ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  have hζ_cd : ContDiff ℝ ∞ (fun y : Coord n => eta (r⁻¹ • y)) :=
    heta_cd.comp (contDiff_id.const_smul r⁻¹)
  have hζ_cl : ∀ y : Coord n, extDeriv (fun w => eta (r⁻¹ • w)) y = 0 := fun y => by
    let pForm : Form n (q + 1) := fun w => pullMatrixCLM (r⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (eta ((r⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (w - 0)))
    have hp_cd : ContDiff ℝ ∞ pForm :=
      (pullMatrixCLM _).contDiff.comp (heta_cd.comp
        ((r⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin.toContinuousLinearMap.contDiff.comp
          (contDiff_id.sub contDiff_const)))
    have hp_cl : ∀ z, extDeriv pForm z = 0 := fun z => by
      have hp := extDeriv_comp_affine (0 : Coord n) (r⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
        (eta := eta) (z := z) (heta_cd.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      change extDeriv pForm z = _ at hp
      rw [hp, heta_cl _, map_zero]
    have hfn : (fun w : Coord n => eta (r⁻¹ • w)) = fun w => (r ^ (q + 1)) • pForm w := by
      funext w; ext v
      have halt := (eta (r⁻¹ • w)).toMultilinearMap.map_smul_univ (fun _ : Fin (q + 1) => r⁻¹) v
      simp only [pForm, sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
        ContinuousAlternatingMap.smul_apply, pullMatrixCLM_apply, smul_eq_mul]
      change (eta (r⁻¹ • w)).toMultilinearMap v =
        r ^ (q + 1) * (eta (r⁻¹ • w)).toMultilinearMap (fun m => r⁻¹ • v m)
      rw [halt]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
    have hd : DifferentiableAt ℝ pForm y :=
      hp_cd.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hds : DifferentiableAt ℝ (fun w => (r ^ (q + 1)) • pForm w) y := hd.fun_const_smul _
    rw [hfn]; ext v; rw [extDeriv_apply hds]
    have ht : ∀ m : Fin (q + 2),
        (-1) ^ m.val • fderiv ℝ (fun w => ((r ^ (q + 1)) • pForm w) (m.removeNth v)) y (v m) =
          r ^ (q + 1) * ((-1) ^ m.val • fderiv ℝ (fun w => pForm w (m.removeNth v)) y (v m)) :=
      fun m => by
        have hdm : DifferentiableAt ℝ (fun w => pForm w (m.removeNth v)) y :=
          (evalAltCLM (m.removeNth v)).differentiableAt.comp y hd
        have hf1 : (fun w => ((r ^ (q + 1)) • pForm w) (m.removeNth v)) =
            (r ^ (q + 1)) • (fun w => pForm w (m.removeNth v)) := rfl
        rw [hf1, fderiv_const_smul hdm]
        simp only [_root_.smul_apply, smul_eq_mul, zsmul_eq_mul]; ring
    simp_rw [ht, ← Finset.mul_sum]
    have h0v : (extDeriv pForm y) v = 0 := by rw [hp_cl y]; rfl
    rw [extDeriv_apply hd] at h0v
    rw [h0v, mul_zero]; rfl
  have hζ_co : CoclosedOn h' (Metric.ball 0 (r / 4)) (fun y => eta (r⁻¹ • y)) := by
    intro y hy vs
    have hrd_sc : raisedDensity h' (fun w => eta (r⁻¹ • w)) =
        (r ^ (q + 1)) • raisedDensity h' ηV := by
      funext w; ext v; simp [raisedDensity, hηV_eq w, mul_left_comm]
    have hηV_cd : ContDiffOn ℝ ∞ ηV (Metric.ball 0 (r / 4)) := by
      have : ηV = fun w => ((r ^ (q + 1))⁻¹) • eta (r⁻¹ • w) := by
        funext w; rw [hηV_eq w, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
      rw [this]; exact (hζ_cd.const_smul _).contDiffOn
    have hd_rd : DifferentiableAt ℝ (raisedDensity h' ηV) y :=
      ((contDiffOn_raisedDensity ⟨fun a b => (hh'.1 a b).mono (hV_eq.trans hV_sub),
        fun w hw => hh'.2 w (hV_sub (hV_eq hw))⟩ hηV_cd).contDiffAt
        (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    simp_rw [show ∀ i : Fin n, (Pi.single i (1 : ℝ) : Coord n) = eVec i from fun _ => rfl]
    have hterm : ∀ i : Fin n,
        (fderiv ℝ (raisedDensity h' (fun w => eta (r⁻¹ • w))) y (eVec i)) (Fin.cons (eVec i) vs) =
          (r ^ (q + 1)) * (fderiv ℝ (raisedDensity h' ηV) y (eVec i)) (Fin.cons (eVec i) vs) :=
      fun i => by rw [hrd_sc, fderiv_const_smul hd_rd]; simp
    simp_rw [hterm, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (hηV_co y (hV_eq hy) vs)
  exact ⟨hV_eq.trans hV_sub, hζ_cd, hζ_cl, hζ_co⟩

/-- Simultaneous `0`-jet local harmonic basis approximation with uniform `1`-jet bound. -/
private lemma exists_local_harmonic_0jet_family {n q : ℕ} {h' : MetricCoefficients n}
    {W : Set (Coord n)} (hW : IsOpen W) (h0W : 0 ∈ W) (hh' : IsChartMetric h' W)
    (hh'0 : h' 0 = 1) :
    ∃ (r₀ C₀ : ℝ), 0 < r₀ ∧ 0 < C₀ ∧ ∀ {r : ℝ}, 0 < r → r ≤ r₀ →
      Metric.ball (0 : Coord n) (r / 4) ⊆ W ∧
      ∃ ζ : (Fin (q + 1) → Fin n) → Form n (q + 1),
        ∀ I : Fin (q + 1) → Fin n,
          ContDiff ℝ ∞ (ζ I) ∧
          (∀ y : Coord n, extDeriv (ζ I) y = 0) ∧
          CoclosedOn h' (Metric.ball 0 (r / 4)) (ζ I) ∧
          ‖ζ I 0 - elemAlt I‖ ≤ C₀ * r ∧
          ‖fderiv ℝ (ζ I) 0‖ ≤ C₀ := by
  have hper : ∀ I : Fin (q + 1) → Fin n, ∃ (rI CI : ℝ), 0 < rI ∧ 0 < CI ∧
      ∀ {r : ℝ}, 0 < r → r ≤ rI →
        Metric.ball (0 : Coord n) (r / 4) ⊆ W ∧
        ∃ ζI : Form n (q + 1),
          ContDiff ℝ ∞ ζI ∧ (∀ y, extDeriv ζI y = 0) ∧
          CoclosedOn h' (Metric.ball 0 (r / 4)) ζI ∧
          ‖ζI 0 - elemAlt I‖ ≤ CI * r ∧ ‖fderiv ℝ ζI 0‖ ≤ CI := fun I => by
    have hcl : ∀ z : Coord n, extDeriv (fun _ : Coord n => elemAlt I) z = 0 := fun z => by
      ext v; rw [extDeriv_apply (differentiableAt_const _)]; simp
    have hco : ∀ (z : Coord n) (K : Fin q → Fin n),
        ∑ i : Fin n, pDeriv i (fun _ : Coord n => elemAlt I (fun m =>
          eVec ((Fin.cons i K : Fin (q + 1) → Fin n) m))) z =
          0 := fun z K => by simp [pDeriv]
    obtain ⟨rI, CI, hrI, hCI, hsol⟩ :=
      local_harmonic_perturbation hW h0W hh' hh'0 (fun _ => elemAlt I) contDiff_const hcl hco
    refine ⟨rI, CI, hrI, hCI, fun {r} hr hrr => ?_⟩
    obtain ⟨hball, eta, heta_cd, heta_cl, heta_co, hn0, hn1⟩ := hsol hr hrr
    obtain ⟨hsub, hζ_cd, hζ_cl, hζ_co⟩ :=
      rescale_harmonic_ball hh' hr hball heta_cd heta_cl heta_co
    refine ⟨hsub, fun y => eta (r⁻¹ • y), hζ_cd, hζ_cl, hζ_co, by simpa using hn0, ?_⟩
    have hsc_fd : HasFDerivAt (fun y : Coord n => r⁻¹ • y)
        (r⁻¹ • ContinuousLinearMap.id ℝ (Coord n)) 0 :=
      (hasFDerivAt_id (0 : Coord n)).const_smul r⁻¹
    have heta_d : DifferentiableAt ℝ eta 0 :=
      heta_cd.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hfd_eq : fderiv ℝ (fun y : Coord n => eta (r⁻¹ • y)) 0 = r⁻¹ • fderiv ℝ eta 0 := by
      have heta_fd : HasFDerivAt eta (fderiv ℝ eta 0) (r⁻¹ • (0 : Coord n)) := by
        simpa only [smul_zero] using heta_d.hasFDerivAt
      have hc := (heta_fd.comp (0 : Coord n) hsc_fd).fderiv
      have hcomp_eq : (fun y : Coord n => eta (r⁻¹ • y)) = eta ∘ fun y => r⁻¹ • y := rfl
      rw [hcomp_eq, hc]; ext v w; simp
    have hn1' : ‖fderiv ℝ eta 0‖ ≤ CI * r := by
      have hsub : fderiv ℝ eta 0 - fderiv ℝ (fun _ : Coord n => elemAlt I) 0 = fderiv ℝ eta 0 := by
        have hc : fderiv ℝ (fun _ : Coord n => elemAlt I) 0 = 0 := by simp
        rw [hc]; exact sub_zero (fderiv ℝ eta 0)
      exact hsub ▸ hn1
    rw [hfd_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ hCI.le fun v => ?_
    rw [_root_.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc r⁻¹ * ‖fderiv ℝ eta 0 v‖
        ≤ r⁻¹ * (‖fderiv ℝ eta 0‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((fderiv ℝ eta 0).le_opNorm v) (inv_nonneg.mpr hr.le)
      _ ≤ r⁻¹ * ((CI * r) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1' (norm_nonneg v))
            (inv_nonneg.mpr hr.le)
      _ = CI * ‖v‖ := by field_simp [hr.ne']
  choose rI CI hrI hCI hsolI using hper
  by_cases hne : (Finset.univ : Finset (Fin (q + 1) → Fin n)).Nonempty
  · let r₀ : ℝ := Finset.univ.inf' hne rI
    let C₀ : ℝ := Finset.univ.sup' hne CI
    have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hne).mpr fun I _ => hrI I
    obtain ⟨I₀, hI₀⟩ := hne
    have hC₀ : 0 < C₀ := lt_of_lt_of_le (hCI I₀) (Finset.le_sup' CI hI₀)
    refine ⟨r₀, C₀, hr₀, hC₀, fun {r} hr hrr => ?_⟩
    have hr_le : ∀ I, r ≤ rI I := fun I => hrr.trans (Finset.inf'_le rI (Finset.mem_univ I))
    have hsub : Metric.ball (0 : Coord n) (r / 4) ⊆ W := (hsolI I₀ hr (hr_le I₀)).1
    choose ζ hζ using fun I => (hsolI I hr (hr_le I)).2
    refine ⟨hsub, ζ, fun I => ⟨(hζ I).1, (hζ I).2.1, (hζ I).2.2.1,
      (hζ I).2.2.2.1.trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' CI (Finset.mem_univ I)) hr.le),
      (hζ I).2.2.2.2.trans (Finset.le_sup' CI (Finset.mem_univ I))⟩⟩
  · -- Empty `Fin (q + 1) → Fin n` implies `n = 0`
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW 0 h0W
    refine ⟨δ, 1, hδ, one_pos, fun {r} hr hrr => ⟨fun y hy => hball ?_,
      fun I => absurd (Finset.mem_univ I) (Finset.not_nonempty_iff_eq_empty.mp hne ▸
        Finset.notMem_empty I),
      fun I => absurd (Finset.mem_univ I) (Finset.not_nonempty_iff_eq_empty.mp hne ▸
        Finset.notMem_empty I)⟩⟩
    rw [Metric.mem_ball] at hy ⊢; linarith

/-- `1`-jet local harmonic approximation with EXACT vanishing `omega 0 = 0` at the origin! -/
private lemma extDeriv_const_smul_eq_zero {n k : ℕ} (s : ℝ) {β : Form n k}
    (hβ : ContDiff ℝ ∞ β) (hβ0 : ∀ y, extDeriv β y = 0) (y : Coord n) :
    extDeriv (fun w => s • β w) y = 0 := by
  have hd : DifferentiableAt ℝ β y :=
    hβ.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hds : DifferentiableAt ℝ (fun w => s • β w) y := hd.fun_const_smul s
  ext v
  rw [extDeriv_apply hds]
  have ht : ∀ m : Fin (k + 1),
      (-1) ^ m.val • fderiv ℝ (fun w => (s • β w) (m.removeNth v)) y (v m) =
        s * ((-1) ^ m.val • fderiv ℝ (fun w => β w (m.removeNth v)) y (v m)) := fun m => by
    have hdm : DifferentiableAt ℝ (fun w => β w (m.removeNth v)) y :=
      (evalAltCLM (m.removeNth v)).differentiableAt.comp y hd
    have hfn : (fun w => (s • β w) (m.removeNth v)) = s • (fun w => β w (m.removeNth v)) := rfl
    rw [hfn, fderiv_const_smul hdm]
    simp only [_root_.smul_apply, smul_eq_mul, zsmul_eq_mul]; ring
  simp_rw [ht, ← Finset.mul_sum]
  have h0v : (extDeriv β y) v = 0 := by rw [hβ0 y]; rfl
  rw [extDeriv_apply hd] at h0v
  rw [h0v, mul_zero]; rfl

private lemma extDeriv_sum_smul_eq_zero {n k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (ζ : ι → Form n k)
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i)) (hcl : ∀ i y, extDeriv (ζ i) y = 0) (y : Coord n) :
    extDeriv (fun w => ∑ i : ι, c i • ζ i w) y = 0 := by
  have hfin : ∀ S : Finset ι, extDeriv (fun w => ∑ i ∈ S, c i • ζ i w) y = 0 := fun S =>
    Finset.induction_on S
      (by
        change extDeriv (fun _ : Coord n => (0 : Coord n [⋀^Fin k]→L[ℝ] ℝ)) y = 0
        ext v; rw [extDeriv_apply (differentiableAt_const _)]; simp)
      fun i t hit ih => by
        have hfn : (fun w => ∑ j ∈ insert i t, c j • ζ j w) =
            (fun w => c i • ζ i w) + (fun w => ∑ j ∈ t, c j • ζ j w) :=
          funext fun w => Finset.sum_insert hit
        have hd1 : DifferentiableAt ℝ (fun w => c i • ζ i w) y :=
          ((hζ i).contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).fun_const_smul _
        have hd2 : DifferentiableAt ℝ (fun w => ∑ j ∈ t, c j • ζ j w) y :=
          DifferentiableAt.fun_sum fun j _ =>
            ((hζ j).contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).fun_const_smul _
        rw [hfn, extDeriv_add hd1 hd2, extDeriv_const_smul_eq_zero (c i) (hζ i) (hcl i) y,
          ih, add_zero]
  exact hfin Finset.univ

private lemma coclosedOn_const_smul {n q : ℕ} {h' : MetricCoefficients n} {V : Set (Coord n)}
    (hV : IsOpen V) (hh' : IsChartMetric h' V) (s : ℝ) {β : Form n (q + 1)}
    (hβ : ContDiff ℝ ∞ β) (hco : CoclosedOn h' V β) :
    CoclosedOn h' V (fun w => s • β w) := by
  intro y hy vs
  have hrd : raisedDensity h' (fun w => s • β w) = s • raisedDensity h' β := by
    funext w; ext v; simp [raisedDensity, mul_left_comm]
  have hdd : DifferentiableAt ℝ (raisedDensity h' β) y :=
    ((contDiffOn_raisedDensity hh' hβ.contDiffOn).contDiffAt
      (hV.mem_nhds hy)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have ht : ∀ i : Fin n,
      (fderiv ℝ (raisedDensity h' (fun w => s • β w)) y (Pi.single i 1))
        (Fin.cons (Pi.single i 1) vs) =
      s * (fderiv ℝ (raisedDensity h' β) y (Pi.single i 1))
        (Fin.cons (Pi.single i 1) vs) := fun i => by
    rw [hrd, fderiv_const_smul hdd]; rfl
  simp_rw [ht, ← Finset.mul_sum]
  exact mul_eq_zero_of_right s (hco y hy vs)

private lemma coclosedOn_add_forms {n q : ℕ} {h' : MetricCoefficients n} {V : Set (Coord n)}
    (hV : IsOpen V) (hh' : IsChartMetric h' V) {β₁ β₂ : Form n (q + 1)}
    (h1 : ContDiff ℝ ∞ β₁) (h2 : ContDiff ℝ ∞ β₂)
    (hc1 : CoclosedOn h' V β₁) (hc2 : CoclosedOn h' V β₂) :
    CoclosedOn h' V (fun w => β₁ w + β₂ w) := by
  intro y hy vs
  have hrd : raisedDensity h' (fun w => β₁ w + β₂ w) =
      raisedDensity h' β₁ + raisedDensity h' β₂ := by
    funext w; ext v; simp [raisedDensity, mul_add]
  have hd1 : DifferentiableAt ℝ (raisedDensity h' β₁) y :=
    ((contDiffOn_raisedDensity hh' h1.contDiffOn).contDiffAt
      (hV.mem_nhds hy)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hd2 : DifferentiableAt ℝ (raisedDensity h' β₂) y :=
    ((contDiffOn_raisedDensity hh' h2.contDiffOn).contDiffAt
      (hV.mem_nhds hy)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have ht : ∀ i : Fin n,
      (fderiv ℝ (raisedDensity h' (fun w => β₁ w + β₂ w)) y (Pi.single i 1))
        (Fin.cons (Pi.single i 1) vs) =
      (fderiv ℝ (raisedDensity h' β₁) y (Pi.single i 1)) (Fin.cons (Pi.single i 1) vs) +
      (fderiv ℝ (raisedDensity h' β₂) y (Pi.single i 1)) (Fin.cons (Pi.single i 1) vs) := fun i =>
        by
    rw [hrd, fderiv_add hd1 hd2]; rfl
  simp_rw [ht]
  rw [Finset.sum_add_distrib, hc1 y hy vs, hc2 y hy vs, add_zero]

private lemma coclosedOn_sum_smul {n q : ℕ} {h' : MetricCoefficients n} {V : Set (Coord n)}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hV : IsOpen V) (hh' : IsChartMetric h' V) (c : ι → ℝ) (ζ : ι → Form n (q + 1))
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i)) (hco : ∀ i, CoclosedOn h' V (ζ i)) :
    CoclosedOn h' V (fun w => ∑ i : ι, c i • ζ i w) := by
  have hfin : ∀ S : Finset ι, CoclosedOn h' V (fun w => ∑ i ∈ S, c i • ζ i w) := fun S =>
    Finset.induction_on S
      (fun y _ vs => by
        have hrd0 : raisedDensity h'
            (fun w : Coord n => ∑ j ∈ (∅ : Finset ι), c j • ζ j w) =
            fun _ => (0 : Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ) := by
          funext w; ext v; simp [raisedDensity]
        change ∑ i : Fin n,
          (fderiv ℝ (raisedDensity h' (fun w => ∑ j ∈ (∅ : Finset ι), c j • ζ j w))
            y (Pi.single i 1)) (Fin.cons (Pi.single i 1) vs) = 0
        rw [hrd0]; simp)
      fun i t hit ih => by
        have hfn : (fun w => ∑ j ∈ insert i t, c j • ζ j w) =
            fun w => c i • ζ i w + ∑ j ∈ t, c j • ζ j w := funext fun w => Finset.sum_insert hit
        rw [hfn]
        exact coclosedOn_add_forms hV hh' ((hζ i).const_smul (c i))
          (ContDiff.sum fun j _ => (hζ j).const_smul (c j))
          (coclosedOn_const_smul hV hh' (c i) (hζ i) (hco i)) ih
  exact hfin Finset.univ

private lemma neumann_invert_alt {n k : ℕ}
    (Ψ : (Coord n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (Coord n [⋀^Fin k]→L[ℝ] ℝ))
    (hE_norm : ‖ContinuousLinearMap.id ℝ (Coord n [⋀^Fin k]→L[ℝ] ℝ) - Ψ‖ ≤ 1 / 2)
    (γ : Coord n [⋀^Fin k]→L[ℝ] ℝ) :
    ∃ α : Coord n [⋀^Fin k]→L[ℝ] ℝ, Ψ α = γ ∧ ‖α‖ ≤ 2 * ‖γ‖ := by
  let Eop := ContinuousLinearMap.id ℝ (Coord n [⋀^Fin k]→L[ℝ] ℝ) - Ψ
  have hiter_bd : ∀ m : ℕ, ‖(Eop^[m]) γ‖ ≤ (1 / 2 : ℝ) ^ m * ‖γ‖ := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (Eop.le_opNorm _).trans
        (mul_le_mul hE_norm ih (norm_nonneg _) (by norm_num))
  have hfd : FiniteDimensional ℝ (Coord n [⋀^Fin k]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective
      { toFun := fun (β : Coord n [⋀^Fin k]→L[ℝ] ℝ) (I : Fin k → Fin n) =>
          β (fun m => eVec (I m))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (fun β₁ β₂ h => alt_ext_eVec fun I => congrFun h I)
  have hcomp : CompleteSpace (Coord n [⋀^Fin k]→L[ℝ] ℝ) := by
    let _ : FiniteDimensional ℝ (Coord n [⋀^Fin k]→L[ℝ] ℝ) := hfd
    exact FiniteDimensional.complete ℝ (Coord n [⋀^Fin k]→L[ℝ] ℝ)
  have hgeom : Summable fun m : ℕ => (1 / 2 : ℝ) ^ m * ‖γ‖ :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖γ‖
  have hsum_norm : Summable fun m : ℕ => ‖(Eop^[m]) γ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hiter_bd hgeom
  have hsum_α : Summable fun m : ℕ => (Eop^[m]) γ :=
    @Summable.of_norm _ _ _ hcomp _ hsum_norm
  refine ⟨∑' m : ℕ, (Eop^[m]) γ, ?_, ?_⟩
  · have hEα : Eop (∑' m : ℕ, (Eop^[m]) γ) = ∑' m : ℕ, (Eop^[m + 1]) γ := by
      rw [Eop.map_tsum hsum_α]
      exact tsum_congr fun m => (Function.iterate_succ_apply' Eop m γ).symm
    have hsplit : (∑' m : ℕ, (Eop^[m]) γ) = γ + ∑' m : ℕ, (Eop^[m + 1]) γ := by
      simpa using hsum_α.tsum_eq_zero_add
    have hsub : (∑' m : ℕ, (Eop^[m]) γ) - Eop (∑' m : ℕ, (Eop^[m]) γ) = γ := by
      rw [hEα]; nth_rw 1 [hsplit]; abel
    have hΨeq : Ψ (∑' m : ℕ, (Eop^[m]) γ) =
        (∑' m : ℕ, (Eop^[m]) γ) - Eop (∑' m : ℕ, (Eop^[m]) γ) := by
      simp [Eop, _root_.sub_apply]
    exact hΨeq.trans hsub
  · refine (norm_tsum_le_tsum_norm hsum_norm).trans
      ((hsum_norm.tsum_le_tsum hiter_bd hgeom).trans_eq ?_)
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma hasFDerivAt_mul_of_right_zero {n : ℕ} {aF bF : Coord n → ℝ}
    {x₀ : Coord n} {bL : Coord n →L[ℝ] ℝ}
    (ha_cont : ContinuousAt aF x₀) (hb0 : bF x₀ = 0) (hb_fd : HasFDerivAt bF bL x₀) :
    HasFDerivAt (fun x => aF x * bF x) (aF x₀ • bL) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : (fun h' : Coord n =>
      aF (x₀ + h') * bF (x₀ + h') - aF x₀ * bF x₀ - (aF x₀ • bL) h') =
      fun h' => aF x₀ * (bF (x₀ + h') - bF x₀ - bL h') +
        (aF (x₀ + h') - aF x₀) * bF (x₀ + h') := by
    ext h'; simp [hb0, _root_.smul_apply, smul_eq_mul]; ring
  rw [hdiff]
  have ho1 : (fun h' : Coord n => aF x₀ * (bF (x₀ + h') - bF x₀ - bL h')) =o[𝓝 0] id :=
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hb_fd).const_mul_left (aF x₀)
  have hO_b : (fun h' : Coord n => bF (x₀ + h')) =O[𝓝 0] id := by
    have h1 : (fun h' : Coord n => bF (x₀ + h') - bF x₀ - bL h') =O[𝓝 0] id :=
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp hb_fd).isBigO
    have h2 : (fun h' : Coord n => bL h') =O[𝓝 0] id := bL.isBigO_id (𝓝 0)
    simpa [hb0] using h1.add h2
  have ho_a : (fun h' : Coord n => aF (x₀ + h') - aF x₀) =o[𝓝 0] (fun _ : Coord n => (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    have hadd : ContinuousAt (fun h' : Coord n => x₀ + h') 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hadd0 : (fun h' : Coord n => x₀ + h') 0 = x₀ := by simp
    have hc : ContinuousAt (fun h' : Coord n => aF (x₀ + h') - aF x₀) 0 :=
      (ContinuousAt.comp (show ContinuousAt aF ((fun h' => x₀ + h') 0) from hadd0.symm ▸ ha_cont)
        hadd).sub continuousAt_const
    simpa using hc.tendsto
  have ho2 : (fun h' : Coord n => (aF (x₀ + h') - aF x₀) * bF (x₀ + h')) =o[𝓝 0] id := by
    simpa only [smul_eq_mul, one_smul] using ho_a.smul_isBigO hO_b
  exact ho1.add ho2

lemma exists_local_harmonic_1jet {n q : ℕ} {h' : MetricCoefficients n}
    {W : Set (Coord n)} (hW : IsOpen W) (h0W : 0 ∈ W) (hh' : IsChartMetric h' W)
    (hh'0 : h' 0 = 1) {a b : Fin n} (js : Fin q → Fin n)
    (hjs_a : ∀ t, js t ≠ a) (hjs_b : ∀ t, js t ≠ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V' : Set (Coord n)) (omega : Form n (q + 1)),
      IsOpen V' ∧ (0 : Coord n) ∈ V' ∧ V' ⊆ W ∧
      ContDiffOn ℝ ∞ omega V' ∧
      (∀ z ∈ V', extDeriv omega z = 0) ∧
      CoclosedOn h' V' omega ∧
      omega 0 = 0 ∧
      ‖fderiv ℝ omega 0 - fderiv ℝ (linHarmForm a b js) 0‖ < ε := by
  let φ₀ : Form n (q + 1) := linHarmForm a b js
  have hφ_cd : ContDiff ℝ ∞ φ₀ :=
    (((ContinuousLinearMap.proj (R := ℝ) a : Coord n →L[ℝ] ℝ).contDiff).smul contDiff_const).sub
      (((ContinuousLinearMap.proj (R := ℝ) b : Coord n →L[ℝ] ℝ).contDiff).smul contDiff_const)
  have hφ_cocl : ∀ (z : Coord n) (K : Fin q → Fin n),
      ∑ i : Fin n, pDeriv i (fun w => φ₀ w (fun m => eVec ((Fin.cons i K : Fin (q + 1) →
        Fin n) m))) z = 0 := by
    intro z K
    have hterm_c : ∀ c : Fin n, (∀ t, js t ≠ c) →
        (∑ i : Fin n, pDeriv i
          (fun w : Coord n => w c * elemAlt (Fin.cons c js) (fun m =>
            eVec ((Fin.cons i K : Fin (q + 1) → Fin n) m))) z) =
        Matrix.det (Matrix.of fun s t : Fin q => eVec (K s) (js t)) := fun c hjs_c => by
      have hpd : ∀ i : Fin n, pDeriv i
          (fun w : Coord n => w c * elemAlt (Fin.cons c js) (fun m =>
            eVec ((Fin.cons i K : Fin (q + 1) → Fin n) m))) z =
          (if i = c then (1 : ℝ) else 0) *
            elemAlt (Fin.cons c js) (fun m => eVec ((Fin.cons i K : Fin (q + 1) → Fin n) m)) :=
              fun i => by
        unfold pDeriv
        have hd : HasFDerivAt (fun w : Coord n => w c * elemAlt (Fin.cons c js) (fun m =>
          eVec ((Fin.cons i K : Fin (q + 1) → Fin n) m))) _ z :=
          ((ContinuousLinearMap.proj (R := ℝ) c : Coord n →L[ℝ] ℝ).hasFDerivAt (x := z)).mul_const _
        rw [hd.fderiv]; simp [eVec, Pi.single_apply, eq_comm]
      simp_rw [hpd]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        elemAlt_apply]
      rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single (0 : Fin (q + 1))]
      · simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, eVec, Pi.single_eq_same,
          Matrix.of_apply]
        congr 1
      · intro m _ hm0
        obtain ⟨t, rfl⟩ := Fin.eq_succ_of_ne_zero hm0
        simp [eVec, (hjs_c t).symm]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hsub_pd : ∀ i : Fin n,
        pDeriv i (fun w => φ₀ w (fun m => eVec ((Fin.cons i K : Fin (q + 1) → Fin n) m))) z =
          pDeriv i (fun w => w a * elemAlt (Fin.cons a js) (fun m => eVec ((Fin.cons i K : Fin (q +
            1) → Fin n) m))) z -
          pDeriv i (fun w => w b * elemAlt (Fin.cons b js) (fun m => eVec ((Fin.cons i K : Fin (q +
            1) → Fin n) m))) z :=
      fun i => by
        unfold pDeriv
        have hd1 : DifferentiableAt ℝ (fun w : Coord n => w a * elemAlt (Fin.cons a js) (fun m =>
          eVec ((Fin.cons i K : Fin (q + 1) → Fin n) m))) z :=
          ((ContinuousLinearMap.proj (R := ℝ) a : Coord n →L[ℝ] ℝ).differentiableAt (x :=
            z)).mul_const _
        have hd2 : DifferentiableAt ℝ (fun w : Coord n => w b * elemAlt (Fin.cons b js) (fun m =>
          eVec ((Fin.cons i K : Fin (q + 1) → Fin n) m))) z :=
          ((ContinuousLinearMap.proj (R := ℝ) b : Coord n →L[ℝ] ℝ).differentiableAt (x :=
            z)).mul_const _
        exact congrArg (fun L => L (eVec i)) (fderiv_fun_sub hd1 hd2)
    simp_rw [hsub_pd]
    rw [Finset.sum_sub_distrib, hterm_c a hjs_a, hterm_c b hjs_b, sub_self]
  obtain ⟨r₁, C₁, hr₁, hC₁, hsol1⟩ :=
    local_harmonic_perturbation hW h0W hh' hh'0 φ₀ hφ_cd (linHarmForm_closed a b js) hφ_cocl
  obtain ⟨r₀, C₀, hr₀, hC₀, hsol0⟩ := exists_local_harmonic_0jet_family hW h0W hh' hh'0
  -- Choose `r > 0` tiny enough for (a) Neumann inversion of the `0`-jet basis perturbation `Ψ_r`
  -- and (b) `C₁ * r + 2 * M_ev * C₀ * C₁ * r ^ 2 < ε`.
  let Mev : ℝ := ((Nat.factorial (q + 1) : ℝ)⁻¹) *
    ∑ I : Fin (q + 1) → Fin n, ‖evalAltCLM (fun m => eVec (I m))‖
  have hMev_nn : 0 ≤ Mev := by positivity
  let r : ℝ := min (min r₁ r₀)
    (min ((2 * (Mev * C₀ + 1))⁻¹) ((ε / 2) / (C₁ + 2 * Mev * C₀ * C₁ + 1)))
  have hr_pos : 0 < r := lt_min (lt_min hr₁ hr₀)
    (lt_min (inv_pos.mpr (by positivity)) (div_pos (half_pos hε) (by positivity)))
  have hrr1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr0 : r ≤ r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hr_inv : r ≤ (2 * (Mev * C₀ + 1))⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_eps : r ≤ (ε / 2) / (C₁ + 2 * Mev * C₀ * C₁ + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hball1, eta, heta_cd, heta_cl, heta_co, hn0, hn1⟩ := hsol1 hr_pos hrr1
  obtain ⟨hsubW, hζ1_cd, hζ1_cl, hζ1_co⟩ :=
    rescale_harmonic_ball hh' hr_pos hball1 heta_cd heta_cl heta_co
  obtain ⟨_, ζ, hζ⟩ := hsol0 hr_pos hrr0
  -- Rescaled `1`-jet form `omega₁ y = r • eta (r⁻¹ • y)`:
  let omega₁ : Form n (q + 1) := fun y => r • eta (r⁻¹ • y)
  have hφ0_zero : φ₀ 0 = 0 := by simp [φ₀, linHarmForm]
  have homega1_0 : ‖omega₁ 0‖ ≤ C₁ * r ^ 2 := by
    have h0 : ‖eta 0‖ ≤ C₁ * r := by simpa [hφ0_zero] using hn0
    dsimp only [omega₁]
    rw [smul_zero, norm_smul, Real.norm_of_nonneg hr_pos.le]
    nlinarith [hr_pos.le]
  have homega1_fd : fderiv ℝ omega₁ 0 = fderiv ℝ eta 0 := by
    have hsc : HasFDerivAt (fun y : Coord n => r⁻¹ • y)
        (r⁻¹ • ContinuousLinearMap.id ℝ (Coord n)) 0 :=
      (hasFDerivAt_id (0 : Coord n)).const_smul r⁻¹
    have hd : HasFDerivAt eta (fderiv ℝ eta 0) (r⁻¹ • (0 : Coord n)) := by
      simpa using (heta_cd.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    have hc := ((hd.comp (0 : Coord n) hsc).const_smul r).fderiv
    exact hc.trans (by ext v w; simp [smul_smul, mul_inv_cancel₀ hr_pos.ne'])
  -- Invert `Ψ α = ((q+1)!)⁻¹ • ∑ I, (α (eVec I)) • ζ I 0` via 4-line Neumann series.
  let Ψ : (Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ) →L[ℝ] (Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ) :=
    ((Nat.factorial (q + 1) : ℝ)⁻¹) • ∑ I : Fin (q + 1) → Fin n,
      (evalAltCLM (fun m => eVec (I m))).smulRight (ζ I 0)
  let Eop : (Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ) →L[ℝ] (Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ) :=
    ContinuousLinearMap.id ℝ _ - Ψ
  have hE_norm : ‖Eop‖ ≤ 1 / 2 := by
    have hMr : Mev * C₀ * r ≤ 1 / 2 := by
      have hp : 0 < 2 * (Mev * C₀ + 1) := by positivity
      have := (le_div_iff₀ hp).mp (show r ≤ 1 / (2 * (Mev * C₀ +
        1)) by simpa only [one_div] using hr_inv)
      nlinarith [hMev_nn, hC₀.le, hr_pos.le]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun α => ?_
    have hdiff : Eop α = ((Nat.factorial (q + 1) : ℝ)⁻¹) •
        ∑ I : Fin (q + 1) → Fin n, (α (fun m => eVec (I m))) • (elemAlt I - ζ I 0) := by
      have hα_eq : α = ((Nat.factorial (q + 1) : ℝ)⁻¹) • ∑ I : Fin (q + 1) → Fin n, (α (fun m =>
        eVec (I m))) • elemAlt I :=
        alt_eq_formOfSkew (fun _ : Coord n => α) (0 : Coord n)
      simp only [Eop, Ψ, _root_.sub_apply, ContinuousLinearMap.id_apply,
        _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
        smul_sub, Finset.sum_sub_distrib]
      rw [← hα_eq]; rfl
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hsum_le : ‖∑ I : Fin (q + 1) → Fin n,
        (α (fun m => eVec (I m))) • (elemAlt I - ζ I 0)‖ ≤
        (∑ I : Fin (q + 1) → Fin n, ‖evalAltCLM (fun m => eVec (I m))‖) *
          (‖α‖ * (C₀ * r)) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
      rw [norm_smul, norm_sub_rev]
      have ha : ‖α (fun m => eVec (I m))‖ ≤ ‖evalAltCLM (fun m => eVec (I m))‖ * ‖α‖ :=
        (evalAltCLM (fun m => eVec (I m))).le_opNorm α
      have hb : ‖ζ I 0 - elemAlt I‖ ≤ C₀ * r := (hζ I).2.2.2.1
      calc ‖α (fun m => eVec (I m))‖ * ‖ζ I 0 - elemAlt I‖
          ≤ (‖evalAltCLM (fun m => eVec (I m))‖ * ‖α‖) * (C₀ * r) :=
            mul_le_mul ha hb (norm_nonneg _) (by positivity)
        _ = ‖evalAltCLM (fun m => eVec (I m))‖ * (‖α‖ * (C₀ * r)) := by ring
    calc ((Nat.factorial (q + 1) : ℝ)⁻¹) *
          ‖∑ I : Fin (q + 1) → Fin n, (α (fun m => eVec (I m))) • (elemAlt I - ζ I 0)‖
        ≤ (Mev * C₀ * r) * ‖α‖ :=
          (mul_le_mul_of_nonneg_left hsum_le
            (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by dsimp only [Mev]; ring)
      _ ≤ (1 / 2 : ℝ) * ‖α‖ := mul_le_mul_of_nonneg_right hMr (norm_nonneg α)
  obtain ⟨α, hΨα, hα_norm⟩ := neumann_invert_alt Ψ hE_norm (omega₁ 0)
  let cI : (Fin (q + 1) → Fin n) → ℝ := fun I =>
    ((Nat.factorial (q + 1) : ℝ)⁻¹) * α (fun m => eVec (I m))
  let corr : Form n (q + 1) := fun y => ∑ I : Fin (q + 1) → Fin n, cI I • ζ I y
  have hcorr_cd : ContDiff ℝ ∞ corr := ContDiff.sum fun I _ => (hζ I).1.const_smul (cI I)
  let omega : Form n (q + 1) := fun y => omega₁ y - corr y
  have homega0 : omega 0 = 0 := by
    have hc0 : corr 0 = Ψ α := by
      simp only [corr, cI, Ψ, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
        _root_.smul_apply, evalAltCLM_apply, Finset.smul_sum, smul_smul]
    show omega₁ 0 - corr 0 = 0
    rw [hc0, hΨα, sub_self]
  have homega_cd : ContDiff ℝ ∞ omega := (hζ1_cd.const_smul r).sub hcorr_cd
  have hcorr_cl : ∀ y : Coord n, extDeriv corr y = 0 :=
    extDeriv_sum_smul_eq_zero cI ζ (fun I => (hζ I).1) (fun I => (hζ I).2.1)
  have homega_cl : ∀ y : Coord n, extDeriv omega y = 0 := fun y => by
    have hfn : omega = (fun w => r • eta (r⁻¹ • w)) + (fun w => (-1 : ℝ) • corr w) := by
      funext w; show r • eta (r⁻¹ • w) - corr w = r • eta (r⁻¹ • w) + (-1 : ℝ) • corr w
      ext vs; simp [sub_eq_add_neg]
    have hd1 : DifferentiableAt ℝ (fun w => r • eta (r⁻¹ • w)) y :=
      (hζ1_cd.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).fun_const_smul r
    have hd2 : DifferentiableAt ℝ (fun w => (-1 : ℝ) • corr w) y :=
      (hcorr_cd.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).fun_const_smul (-1)
    rw [hfn, extDeriv_add hd1 hd2, extDeriv_const_smul_eq_zero r hζ1_cd hζ1_cl y,
      extDeriv_const_smul_eq_zero (-1) hcorr_cd hcorr_cl y, add_zero]
  let V' : Set (Coord n) := Metric.ball 0 (r / 4)
  have hh'V : IsChartMetric h' V' :=
    ⟨fun p l => (hh'.1 p l).mono hsubW, fun y hy => hh'.2 y (hsubW hy)⟩
  have hcorr_co : CoclosedOn h' V' corr :=
    coclosedOn_sum_smul Metric.isOpen_ball hh'V cI ζ (fun I => (hζ I).1) (fun I => (hζ I).2.2.1)
  have homega_co : CoclosedOn h' V' omega := by
    have hfn : omega = fun w => r • eta (r⁻¹ • w) + (-1 : ℝ) • corr w := by
      funext w; show r • eta (r⁻¹ • w) - corr w = r • eta (r⁻¹ • w) + (-1 : ℝ) • corr w
      ext vs; simp [sub_eq_add_neg]
    rw [hfn]
    exact coclosedOn_add_forms Metric.isOpen_ball hh'V (hζ1_cd.const_smul r)
      (hcorr_cd.const_smul (-1))
      (coclosedOn_const_smul Metric.isOpen_ball hh'V r hζ1_cd hζ1_co)
      (coclosedOn_const_smul Metric.isOpen_ball hh'V (-1) hcorr_cd hcorr_co)
  -- Final `1`-jet error bound `< ε`:
  have hfd_err : ‖fderiv ℝ omega 0 - fderiv ℝ φ₀ 0‖ < ε := by
    have hd_o1 : DifferentiableAt ℝ omega₁ 0 :=
      (hζ1_cd.const_smul r).contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hd_co : DifferentiableAt ℝ corr 0 :=
      (ContDiff.sum fun I _ => (hζ I).1.const_smul (cI I)).contDiffAt.differentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hsplit : fderiv ℝ omega 0 - fderiv ℝ φ₀ 0 =
        (fderiv ℝ eta 0 - fderiv ℝ φ₀ 0) - fderiv ℝ corr 0 := by
      change fderiv ℝ (omega₁ - corr) 0 - fderiv ℝ φ₀ 0 = _
      rw [fderiv_sub hd_o1 hd_co, homega1_fd]; abel
    have hfd_corr : ‖fderiv ℝ corr 0‖ ≤ 2 * Mev * C₀ * C₁ * r ^ 2 := by
      have hsum_fd : fderiv ℝ corr 0 = ∑ I : Fin (q + 1) → Fin n, cI I • fderiv ℝ (ζ I) 0 := by
        have h1 : ∀ I, HasFDerivAt (fun w => cI I • ζ I w) (cI I • fderiv ℝ (ζ I) 0) 0 := fun I =>
          (((hζ I).1.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠
            0)).hasFDerivAt).fun_const_smul (cI I)
        exact (HasFDerivAt.fun_sum fun I _ => h1 I).fderiv
      rw [hsum_fd]
      refine (norm_sum_le Finset.univ (fun I => cI I • fderiv ℝ (ζ I) 0)).trans ?_
      have hterm : ∀ I, ‖cI I • fderiv ℝ (ζ I) 0‖ ≤
          ((Nat.factorial (q + 1) : ℝ)⁻¹) *
            ‖evalAltCLM (fun m => eVec (I m))‖ * (‖α‖ * C₀) := fun I => by
        have hns : ‖cI I • fderiv ℝ (ζ I) 0‖ ≤ |cI I| * ‖fderiv ℝ (ζ I) 0‖ :=
          ContinuousLinearMap.opNorm_le_bound _
            (mul_nonneg (abs_nonneg (cI I)) (norm_nonneg (fderiv ℝ (ζ I) 0))) fun v => by
              rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
              exact mul_le_mul_of_nonneg_left ((fderiv ℝ (ζ I) 0).le_opNorm v) (abs_nonneg _)
        refine hns.trans ?_; dsimp only [cI]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        have ha : |α (fun m => eVec (I m))| ≤ ‖evalAltCLM (fun m => eVec (I m))‖ * ‖α‖ := by
          have h1 := (evalAltCLM (fun m => eVec (I m))).le_opNorm α
          rwa [evalAltCLM_apply, Real.norm_eq_abs] at h1
        refine (mul_le_mul (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (Nat.cast_nonneg _)))
          (hζ I).2.2.2.2 (norm_nonneg (fderiv ℝ (ζ I) 0)) (by positivity)).trans_eq (by ring)
      refine (Finset.sum_le_sum fun I _ => hterm I).trans ?_
      have hα_bd : ‖α‖ ≤ 2 * C₁ * r ^ 2 := by nlinarith [hα_norm, homega1_0]
      calc ∑ I : Fin (q + 1) → Fin n,
            ((Nat.factorial (q + 1) : ℝ)⁻¹) * ‖evalAltCLM (fun m => eVec (I m))‖ * (‖α‖ * C₀)
          = Mev * C₀ * ‖α‖ := by
            dsimp only [Mev]; simp_rw [Finset.mul_sum, ← Finset.sum_mul]; ring
        _ ≤ Mev * C₀ * (2 * C₁ * r ^ 2) :=
            mul_le_mul_of_nonneg_left hα_bd (mul_nonneg hMev_nn hC₀.le)
        _ = 2 * Mev * C₀ * C₁ * r ^ 2 := by ring
    let Ktot : ℝ := 2 * Mev * C₀ * C₁
    have hK_nn : 0 ≤ Ktot := mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hMev_nn) hC₀.le) hC₁.le
    have hr_le1 : r ≤ 1 := by
      have hp : (1 : ℝ) ≤ 2 * (Mev * C₀ + 1) := by linarith [mul_nonneg hMev_nn hC₀.le]
      exact hr_inv.trans ((inv_anti₀ one_pos hp).trans (by rw [inv_one]))
    have hr2_le : r ^ 2 ≤ r := by
      rw [sq]; exact (mul_le_mul_of_nonneg_right hr_le1 hr_pos.le).trans_eq (one_mul r)
    have htot : (C₁ + Ktot) * r < ε := by
      have hden : 0 < C₁ + Ktot + 1 := add_pos (add_pos_of_pos_of_nonneg hC₁ hK_nn) one_pos
      have hre : r ≤ (ε / 2) / (C₁ + Ktot + 1) := by simpa only [Ktot] using hr_eps
      have h1 : r * (C₁ + Ktot + 1) ≤ ε / 2 := (le_div_iff₀ hden).mp hre
      linarith [hr_pos, hε]
    have hle1 : ‖fderiv ℝ omega 0 - fderiv ℝ φ₀ 0‖ ≤ C₁ * r + Ktot * r ^ 2 := by
      rw [hsplit]
      exact (norm_sub_le (fderiv ℝ eta 0 - fderiv ℝ φ₀ 0) (fderiv ℝ corr 0)).trans
        (add_le_add hn1 hfd_corr)
    have hle2 : C₁ * r + Ktot * r ^ 2 ≤ (C₁ + Ktot) * r := by
      linarith [mul_le_mul_of_nonneg_left hr2_le hK_nn]
    exact lt_of_le_of_lt (hle1.trans hle2) htot

  exact ⟨V', omega, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), hsubW,
    homega_cd.contDiffOn, fun z _ => homega_cl z, homega_co, homega0, hfd_err⟩

/-! ## Section 5: Pointwise SVD dichotomy, conformality/homothety, and `main_proof` -/

/-- At every `x₀ ∈ S`, preserving local harmonic `(q+1)`-forms forces either
`rank(df x₀) ≤ q` or `(jacMat f x₀)ᵀ * h (f x₀) * jacMat f x₀ = lam • g x₀` with `lam > 0`. -/
private lemma pointwise_dichotomy {n q : ℕ} (hqn : q + 1 < n) {S T : Set (Coord n)}
    (hS : IsOpen S) (hT : IsOpen T) {g h : MetricCoefficients n}
    (hg : IsChartMetric g S) (hh : IsChartMetric h T)
    {f : Coord n → Coord n} (hf : ContDiffOn ℝ ∞ f S) (hfST : MapsTo f S T)
    (hpres : PreservesCoclosed q S T g h f (fun U form => ∀ x ∈ U, extDeriv form x = 0))
    {x₀ : Coord n} (hx₀ : x₀ ∈ S) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ f x₀).toLinearMap) ≤ q ∨
      ∃ lam : ℝ, 0 < lam ∧ (jacMat f x₀)ᵀ * h (f x₀) * jacMat f x₀ = lam • g x₀ := by
  let y₀ : Coord n := f x₀
  have hy₀ : y₀ ∈ T := hfST hx₀
  obtain ⟨P, hP, hPg⟩ := exists_congr_one_of_posDef (hg.2 x₀ hx₀)
  obtain ⟨B, hB, hBh⟩ := exists_congr_one_of_posDef (hh.2 y₀ hy₀)
  obtain ⟨U, W, s, hU_orth, hW_orth, hs_nn, hsvd⟩ := svd_matrix (B⁻¹ * jacMat f x₀ * P)
  have hU_unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (by
    have := congrArg Matrix.det hU_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at this; norm_num at this)
  have hW_unit : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr (by
    have := congrArg Matrix.det hW_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at this; norm_num at this)
  have hU_orth' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU_orth
  have hW_orth' : W * Wᵀ = 1 := mul_eq_one_comm.mp hW_orth
  let B₁ : Matrix (Fin n) (Fin n) ℝ := B * U
  let P₁ : Matrix (Fin n) (Fin n) ℝ := P * W
  have hB₁ : IsUnit B₁ := hB.mul hU_unit
  have hP₁ : IsUnit P₁ := hP.mul hW_unit
  have hB₁_det : IsUnit B₁.det := (Matrix.isUnit_iff_isUnit_det B₁).mp hB₁
  have hP₁_det : IsUnit P₁.det := (Matrix.isUnit_iff_isUnit_det P₁).mp hP₁
  have hB₁h : B₁ᵀ * h y₀ * B₁ = 1 := by
    calc (B * U)ᵀ * h y₀ * (B * U) = Uᵀ * (Bᵀ * h y₀ * B) * U := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hBh, Matrix.mul_one, hU_orth]
  have hP₁g : P₁ᵀ * g x₀ * P₁ = 1 := by
    calc (P * W)ᵀ * g x₀ * (P * W) = Wᵀ * (Pᵀ * g x₀ * P) * W := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hPg, Matrix.mul_one, hW_orth]
  have hB₁_inv : B₁⁻¹ = Uᵀ * B⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (B * U) * (Uᵀ * B⁻¹) = B * (U * Uᵀ) * B⁻¹ := by simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [hU_orth', Matrix.mul_one,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hB)]
  have hdiag : B₁⁻¹ * jacMat f x₀ * P₁ = Matrix.diagonal s := by
    calc B₁⁻¹ * jacMat f x₀ * P₁ = Uᵀ * (B⁻¹ * jacMat f x₀ * P) * W := by
          simp [hB₁_inv, P₁, Matrix.mul_assoc]
      _ = Uᵀ * (U * Matrix.diagonal s * Wᵀ) * W := by rw [hsvd]
      _ = (Uᵀ * U) * Matrix.diagonal s * (Wᵀ * W) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal s := by rw [hU_orth, hW_orth, Matrix.one_mul, Matrix.mul_one]
  have hjac_eq : jacMat f x₀ = B₁ * Matrix.diagonal s * P₁⁻¹ := by
    calc jacMat f x₀ = B₁ * (B₁⁻¹ * jacMat f x₀ * P₁) * P₁⁻¹ := by
          simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP₁_det,
            Matrix.mul_nonsing_inv_cancel_left _ _ hB₁_det]
      _ = B₁ * Matrix.diagonal s * P₁⁻¹ := by rw [hdiag]
  have hginv_eq : (g x₀)⁻¹ = P₁ * P₁ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    have hP₁t_det : IsUnit P₁ᵀ.det := by rw [Matrix.det_transpose]; exact hP₁_det
    have hg_eq : g x₀ = P₁ᵀ⁻¹ * P₁⁻¹ := by
      calc g x₀ = P₁ᵀ⁻¹ * (P₁ᵀ * g x₀ * P₁) * P₁⁻¹ := by
            simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP₁_det,
              Matrix.nonsing_inv_mul_cancel_left _ _ hP₁t_det]
        _ = P₁ᵀ⁻¹ * P₁⁻¹ := by rw [hP₁g, Matrix.mul_one]
    rw [hg_eq]
    simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hP₁_det,
      Matrix.nonsing_inv_mul _ hP₁t_det]
  have hM0 : B₁⁻¹ * jacMat f x₀ * (g x₀)⁻¹ = Matrix.diagonal s * P₁ᵀ := by
    rw [hjac_eq, hginv_eq]
    calc B₁⁻¹ * (B₁ * Matrix.diagonal s * P₁⁻¹) * (P₁ * P₁ᵀ)
        = (B₁⁻¹ * B₁) * Matrix.diagonal s * (P₁⁻¹ * P₁) * P₁ᵀ := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal s * P₁ᵀ := by
          rw [Matrix.nonsing_inv_mul _ hB₁_det, Matrix.nonsing_inv_mul _ hP₁_det,
            Matrix.one_mul, Matrix.mul_one]
  -- Singular-value algebraic relation `(∏ t, s (js t)) * (s a ^ 2 - s b ^ 2) = 0`.
  have hsv_rel : ∀ {a b : Fin n}, a ≠ b → ∀ (js : Fin q → Fin n),
      Function.Injective js → (∀ t, js t ≠ a) → (∀ t, js t ≠ b) →
      (∏ t : Fin q, s (js t)) * (s a ^ 2 - s b ^ 2) = 0 := by
    intro a b hab js hjs_inj hjs_a hjs_b
    let φB : Coord n → Coord n := fun z => y₀ + B₁ *ᵥ z
    have hφB_cd : ContDiff ℝ ∞ φB :=
      contDiff_const.add B₁.mulVecLin.toContinuousLinearMap.contDiff
    let W' : Set (Coord n) := φB ⁻¹' T
    have hW'_open : IsOpen W' := hT.preimage hφB_cd.continuous
    have h0W' : (0 : Coord n) ∈ W' := by change y₀ + B₁ *ᵥ 0 ∈ T; simpa using hy₀
    let h' : MetricCoefficients n := fun z => B₁ᵀ * h (φB z) * B₁
    have hh' : IsChartMetric h' W' := by
      refine ⟨fun p l => ?_, fun z hz => ?_⟩
      · have hexp : (fun z => h' z p l) = fun z =>
            ∑ c : Fin n, B₁ c p * ∑ d : Fin n, h (φB z) c d * B₁ d l := by
          ext z; simp [h', Matrix.mul_apply, Finset.mul_sum, mul_assoc]
        rw [hexp]
        exact ContDiffOn.sum fun c _ => contDiffOn_const.mul (ContDiffOn.sum fun d _ =>
          ((hh.1 c d).comp hφB_cd.contDiffOn (mapsTo_preimage φB T)).mul contDiffOn_const)
      · exact (hh.2 (φB z) hz).conjTranspose_mul_mul_same fun u v huv => by
          have h1 : B₁⁻¹ *ᵥ (B₁ *ᵥ u) = B₁⁻¹ *ᵥ (B₁ *ᵥ v) := congrArg (B₁⁻¹ *ᵥ ·) huv
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ hB₁_det, Matrix.one_mulVec, Matrix.one_mulVec] at h1
          exact h1
    have hh'0 : h' 0 = 1 := by simp [h', φB, hB₁h]
    -- Define the continuous linear functional `Λ(D) = (∏ t, s (js t)) * ∑ c, s c ^ 2 * D (eVec c)
    -- (c::js)`
    let Λ : (Coord n →L[ℝ] (Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ)) → ℝ := fun D =>
      (∏ t : Fin q, s (js t)) *
        ∑ c : Fin n, s c ^ 2 * (D (eVec c)) (Fin.cons (eVec c) (fun t => eVec (js t)))
    have hΛ_zero_approx : ∀ {ε : ℝ}, 0 < ε →
        ∃ D : Coord n →L[ℝ] (Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ),
          ‖D - fderiv ℝ (linHarmForm a b js) 0‖ < ε ∧ Λ D = 0 := by
      intro ε hε
      obtain ⟨V', omega, hV'_open, h0V', hV'_sub, homega_cd, homega_cl, homega_co,
        homega_0, hfd_err⟩ :=
        exists_local_harmonic_1jet hW'_open h0W' hh' hh'0 js hjs_a hjs_b hε
      let V : Set (Coord n) := (fun y : Coord n => B₁⁻¹ *ᵥ (y - y₀)) ⁻¹' V'
      let eta : Form n (q + 1) := fun y => pullMatrixCLM B₁⁻¹ (omega (B₁⁻¹ *ᵥ (y - y₀)))
      have heta_def : ∀ y, eta y = pullMatrixCLM B₁⁻¹ (omega (B₁⁻¹ *ᵥ (y - y₀))) := fun _ => rfl
      have hsubB : MapsTo (fun z => y₀ + B₁ *ᵥ z) V' T := fun z hz => hV'_sub hz
      obtain ⟨hV_open, hy₀V, hV_sub, heta_cd, heta_cl, heta_co⟩ :=
        affine_pushforward_harmonic (y₀ := y₀) hB₁ hV'_open h0V' hsubB homega_cd hh
          homega_cl homega_co
      have hcocl_pull := hpres V hV_open hV_sub eta heta_cd heta_cl heta_co
      have hx₀_mem : x₀ ∈ S ∩ f ⁻¹' V := ⟨hx₀, hy₀V⟩
      -- Compute `fderiv ℝ (raisedDensity g (pull f eta)) x₀ (eVec i)` using `omega 0 = 0`.
      let ψ : Coord n → Coord n := fun y => B₁⁻¹ *ᵥ (y - y₀)
      have hψf0 : ψ (f x₀) = 0 := by simp [ψ, y₀]
      let Mmat : Coord n → Matrix (Fin n) (Fin n) ℝ := fun x => B₁⁻¹ * jacMat f x * (g x)⁻¹
      have hrd_eq : ∀ x, raisedDensity g (pull f eta) x =
          Real.sqrt (g x).det • pullMatrixCLM (Mmat x) (omega (ψ (f x))) := fun x => by
        ext v
        simp only [raisedDensity, pull, heta_def, pullMatrixCLM_apply,
          ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
        congr 1; congr 1; funext m; ext j
        have hjm : fderiv ℝ f x ((g x)⁻¹ *ᵥ v m) = jacMat f x *ᵥ ((g x)⁻¹ *ᵥ v m) :=
          (jacMat_mulVec f x _).symm
        change (B₁⁻¹ *ᵥ fderiv ℝ f x ((g x)⁻¹ *ᵥ v m)) j = (Mmat x *ᵥ v m) j
        rw [hjm]; simp [Mmat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      -- Differentiate `x ↦ α_x (β x)` where `β x = omega (ψ (f x))` vanishes at `x₀`.
      have hβ_fd : HasFDerivAt (fun x => omega (ψ (f x)))
          ((fderiv ℝ omega 0).comp (B₁⁻¹.mulVecLin.toContinuousLinearMap.comp (fderiv ℝ f x₀)))
          x₀ := by
        have hf_fd : HasFDerivAt f (fderiv ℝ f x₀) x₀ :=
          ((hf.contDiffAt (hS.mem_nhds hx₀)).differentiableAt
            (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
        have hψ_fd : HasFDerivAt ψ B₁⁻¹.mulVecLin.toContinuousLinearMap y₀ := by
          have hsub : HasFDerivAt (fun y : Coord n => y - y₀)
              (ContinuousLinearMap.id ℝ (Coord n)) y₀ := by
            simpa using (hasFDerivAt_id y₀).sub (hasFDerivAt_const (𝕜 := ℝ) y₀ y₀)
          simpa using B₁⁻¹.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp y₀ hsub
        have ho_fd : HasFDerivAt omega (fderiv ℝ omega 0) (ψ y₀) := by
          rw [hψf0]
          exact ((homega_cd.contDiffAt (hV'_open.mem_nhds h0V')).differentiableAt
            (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
        exact (ho_fd.comp y₀ hψ_fd).comp x₀ hf_fd
      have hM_cont : ∀ p l, ContinuousAt (fun x => Mmat x p l) x₀ := fun p l => by
        have hjac_cd : ∀ c d, ContDiffOn ℝ ∞ (fun x => jacMat f x c d) S := fun c d =>
          (ContinuousLinearMap.proj (R := ℝ) c : Coord n →L[ℝ] ℝ).contDiff.comp_contDiffOn
            (((ContinuousLinearMap.apply ℝ (Coord n) (eVec d)).contDiff).comp_contDiffOn
              (hf.fderiv_of_isOpen hS (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)))
        have hginv_cd := fun c d => contDiffOn_inv_entry hg.1
          (fun x hx => (hg.2 x hx).det_pos.ne') c d
        have hexp : (fun x => Mmat x p l) = fun x =>
            ∑ c : Fin n, ∑ d : Fin n, B₁⁻¹ p c * jacMat f x c d * (g x)⁻¹ d l := by
          ext x; simp only [Mmat, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        rw [hexp]
        exact tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ =>
          ((continuousAt_const.mul ((hjac_cd c d).continuousOn.continuousAt (hS.mem_nhds hx₀))).mul
            ((hginv_cd d l).continuousOn.continuousAt (hS.mem_nhds hx₀)))
      have hfd_rd : ∀ (i : Fin n) (w : Fin (q + 1) → Coord n),
          (fderiv ℝ (raisedDensity g (pull f eta)) x₀ (eVec i)) w =
            Real.sqrt (g x₀).det *
              (fderiv ℝ omega 0 (B₁⁻¹ *ᵥ fderiv ℝ f x₀ (eVec i)))
                (fun m => Mmat x₀ *ᵥ w m) := by
        intro i w
        have hexp : (fun x => raisedDensity g (pull f eta) x w) = fun x =>
            ∑ I : Fin (q + 1) → Fin n,
              (Real.sqrt (g x).det * ∏ m : Fin (q + 1), (Mmat x *ᵥ w m) (I m)) *
                (omega (ψ (f x)) (fun m => eVec (I m))) := by
          ext x
          rw [hrd_eq x, ContinuousAlternatingMap.smul_apply, pullMatrixCLM_apply, smul_eq_mul,
            alt_expand (omega (ψ (f x))), Finset.mul_sum]
          exact Finset.sum_congr rfl fun I _ => by ring
        have hterm_fd : ∀ I : Fin (q + 1) → Fin n,
            HasFDerivAt (fun x =>
              (Real.sqrt (g x).det * ∏ m : Fin (q + 1), (Mmat x *ᵥ w m) (I m)) *
                (omega (ψ (f x)) (fun m => eVec (I m))))
              ((Real.sqrt (g x₀).det * ∏ m : Fin (q + 1), (Mmat x₀ *ᵥ w m) (I m)) •
                ((evalAltCLM (fun m => eVec (I m))).comp
                  ((fderiv ℝ omega 0).comp
                    (B₁⁻¹.mulVecLin.toContinuousLinearMap.comp (fderiv ℝ f x₀))))) x₀ := by
          intro I
          let aF : Coord n → ℝ := fun x =>
            Real.sqrt (g x).det * ∏ m : Fin (q + 1), (Mmat x *ᵥ w m) (I m)
          let bF : Coord n → ℝ := fun x => omega (ψ (f x)) (fun m => eVec (I m))
          have ha_cont : ContinuousAt aF x₀ := by
            have hs : ContinuousAt (fun x => Real.sqrt (g x).det) x₀ :=
              ((contDiffOn_sqrt_det hg).continuousOn.continuousAt (hS.mem_nhds hx₀))
            have hp : ContinuousAt (fun x => ∏ m : Fin (q + 1), (Mmat x *ᵥ w m) (I m)) x₀ := by
              have hpr : ∀ S' : Finset (Fin (q + 1)),
                  ContinuousAt (fun x => ∏ m ∈ S', (Mmat x *ᵥ w m) (I m)) x₀ := fun S' =>
                Finset.induction_on S' continuousAt_const fun m t hmt ih => by
                  have hfn : (fun x => ∏ s' ∈ insert m t, (Mmat x *ᵥ w s') (I s')) =
                      fun x => (∑ l, Mmat x (I m) l * w m l) *
                        ∏ s' ∈ t, (Mmat x *ᵥ w s') (I s') := by
                    ext x; rw [Finset.prod_insert hmt]; simp [Matrix.mulVec, dotProduct]
                  rw [hfn]
                  exact (tendsto_finsetSum _ fun l _ =>
                    (hM_cont (I m) l).mul continuousAt_const).mul ih
              exact hpr Finset.univ
            exact hs.mul hp
          let bL : Coord n →L[ℝ] ℝ := (evalAltCLM (fun m => eVec (I m))).comp
            ((fderiv ℝ omega 0).comp
              (B₁⁻¹.mulVecLin.toContinuousLinearMap.comp (fderiv ℝ f x₀)))
          have hb_fd : HasFDerivAt bF bL x₀ :=
            (evalAltCLM (fun m => eVec (I m))).hasFDerivAt.comp x₀ hβ_fd
          have hb0 : bF x₀ = 0 := by simp [bF, hψf0, homega_0]
          -- Product rule at a zero `bF x₀ = 0` needs only `ContinuousAt aF x₀`.
          exact hasFDerivAt_mul_of_right_zero ha_cont hb0 hb_fd
        have hsum_fd := HasFDerivAt.fun_sum (u := Finset.univ) fun I _ => hterm_fd I
        have hrd_diff : DifferentiableAt ℝ (raisedDensity g (pull f eta)) x₀ := by
          have hopen_SV : IsOpen (S ∩ f ⁻¹' V) :=
            hf.continuousOn.isOpen_inter_preimage hS hV_open
          have hmaps_SV : MapsTo f (S ∩ f ⁻¹' V) V := fun x hx => hx.2
          exact ((contDiffOn_raisedDensity
            ⟨fun p l => (hg.1 p l).mono Set.inter_subset_left,
              fun x hx => hg.2 x hx.1⟩
            (contDiffOn_pull hS hf heta_cd)).contDiffAt
            (hopen_SV.mem_nhds hx₀_mem)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        have h1 := ((evalAltCLM w).hasFDerivAt.comp x₀ hrd_diff.hasFDerivAt).fderiv
        have h2 : fderiv ℝ (evalAltCLM w ∘ raisedDensity g (pull f eta)) x₀ =
            fderiv ℝ (fun x => ∑ I : Fin (q + 1) → Fin n,
              (Real.sqrt (g x).det * ∏ m, (Mmat x *ᵥ w m) (I m)) *
                (omega (ψ (f x)) (fun m => eVec (I m)))) x₀ := congrArg (fun F =>
                  fderiv ℝ F x₀) hexp
        change ((evalAltCLM w).comp (fderiv ℝ (raisedDensity g (pull f eta)) x₀)) (eVec i) = _
        rw [← h1, h2, hsum_fd.fderiv]
        simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
          evalAltCLM_apply, smul_eq_mul]
        rw [alt_expand (fderiv ℝ omega 0 (B₁⁻¹ *ᵥ fderiv ℝ f x₀ (eVec i))), Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        change (Real.sqrt (g x₀).det * ∏ m, (Mmat x₀ *ᵥ w m) (I m)) *
            ((fderiv ℝ omega 0 (B₁⁻¹ *ᵥ fderiv ℝ f x₀ (eVec i))) (fun m => eVec (I m))) = _
        ring
      -- Evaluate `hcocl_pull x₀ hx₀_mem vs` at `vs t = P₁ᵀ⁻¹ *ᵥ eVec (js t)`.
      have hP₁t_det : IsUnit P₁ᵀ.det := by rw [Matrix.det_transpose]; exact hP₁_det
      let vs : Fin q → Coord n := fun t => P₁ᵀ⁻¹ *ᵥ eVec (js t)
      have hzero := hcocl_pull x₀ hx₀_mem vs
      change ∑ i : Fin n,
        (fderiv ℝ (raisedDensity g (pull f eta)) x₀ (eVec i)) (Fin.cons (eVec i) vs) = 0 at hzero
      simp_rw [hfd_rd] at hzero
      rw [← Finset.mul_sum] at hzero
      have hsum0 : (∑ i : Fin n,
          (fderiv ℝ omega 0 (B₁⁻¹ *ᵥ fderiv ℝ f x₀ (eVec i)))
            (fun m => Mmat x₀ *ᵥ Fin.cons (α := fun _ => Coord n) (eVec i) vs m)) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (Real.sqrt_pos.mpr (hg.2 x₀ hx₀).det_pos).ne'
      -- Collapse the `i`-sum via `∑ i, P₁⁻¹ c i * P₁ i d = δ_{c, d}`.
      let D := fderiv ℝ omega 0
      let tailS : Fin q → Coord n := fun t => s (js t) • eVec (js t)
      have harg1 : ∀ i : Fin n, B₁⁻¹ *ᵥ fderiv ℝ f x₀ (eVec i) =
          ∑ c : Fin n, (s c * P₁⁻¹ c i) • eVec c := fun i => by
        rw [← jacMat_mulVec, hjac_eq]
        have h1 : B₁⁻¹ *ᵥ ((B₁ * Matrix.diagonal s * P₁⁻¹) *ᵥ eVec i) =
            (Matrix.diagonal s * P₁⁻¹) *ᵥ eVec i := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc B₁, ← Matrix.mul_assoc B₁⁻¹,
            Matrix.nonsing_inv_mul _ hB₁_det, Matrix.one_mul]
        rw [h1, coord_expand ((Matrix.diagonal s * P₁⁻¹) *ᵥ eVec i)]
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        simp [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, eVec, Pi.single_apply]
      have harg2 : ∀ i : Fin n, (fun m : Fin (q + 1) =>
            Mmat x₀ *ᵥ Fin.cons (α := fun _ => Coord n) (eVec i) vs m) =
          Fin.cons (α := fun _ => Coord n) (∑ d : Fin n, (s d * P₁ i d) • eVec d) tailS := fun i =>
            by
        funext m; refine Fin.cases ?_ ?_ m
        · have hm0 : Mmat x₀ *ᵥ eVec i = (Matrix.diagonal s * P₁ᵀ) *ᵥ eVec i :=
            congrArg (· *ᵥ eVec i) hM0
          show Mmat x₀ *ᵥ eVec i = ∑ d : Fin n, (s d * P₁ i d) • eVec d
          rw [hm0, ← Matrix.mulVec_mulVec, coord_expand (Matrix.diagonal s *ᵥ (P₁ᵀ *ᵥ eVec i))]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Matrix.mulVec_diagonal]; congr 1; congr 1
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, eVec, Pi.single_apply]
        · intro t
          have hm0 : Mmat x₀ *ᵥ vs t = (Matrix.diagonal s * P₁ᵀ) *ᵥ vs t :=
            congrArg (· *ᵥ vs t) hM0
          show Mmat x₀ *ᵥ vs t = tailS t
          rw [hm0]; dsimp only [vs, tailS]
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ hP₁t_det, Matrix.mul_one]
          ext j; simp only [Matrix.mulVec_diagonal, eVec, Pi.single_apply, Pi.smul_apply,
            smul_eq_mul, mul_ite, mul_one, mul_zero]
          split_ifs with hj <;> simp [hj]
      have hexp_i : ∀ i : Fin n,
          (D (B₁⁻¹ *ᵥ fderiv ℝ f x₀ (eVec i)))
            (fun m => Mmat x₀ *ᵥ Fin.cons (α := fun _ => Coord n) (eVec i) vs m) =
          ∑ c : Fin n, ∑ d : Fin n, (P₁⁻¹ c i * P₁ i d) *
            (s c * s d * (D (eVec c)) (Fin.cons (eVec d) tailS)) := fun i => by
        rw [harg1 i, harg2 i, map_sum, ContinuousAlternatingMap.sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        let z0 : Fin (q + 1) → Coord n := Fin.cons 0 tailS
        have hc : ∀ u : Coord n, Fin.cons u tailS = Function.update z0 0 u := fun u => by
          ext m j; refine Fin.cases rfl (fun _ => rfl) m
        rw [hc]
        change (s c * P₁⁻¹ c i) *
          (D (eVec c)).toAlternatingMap
            (Function.update z0 0 (∑ d : Fin n, (s d * P₁ i d) • eVec d)) = _
        rw [(D (eVec c)).toAlternatingMap.map_update_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [(D (eVec c)).toAlternatingMap.map_update_smul, smul_eq_mul]
        change (s c * P₁⁻¹ c i) *
          ((s d * P₁ i d) * (D (eVec c)) (Function.update z0 0 (eVec d))) = _
        rw [← hc (eVec d)]; ring
      have hcollapse : (∑ i : Fin n,
          (D (B₁⁻¹ *ᵥ fderiv ℝ f x₀ (eVec i)))
            (fun m => Mmat x₀ *ᵥ Fin.cons (α := fun _ => Coord n) (eVec i) vs m)) = Λ D := by
        simp_rw [hexp_i]
        rw [Finset.sum_comm]
        trans (∑ c : Fin n, s c ^ 2 * (D (eVec c)) (Fin.cons (eVec c) tailS))
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          trans (∑ d : Fin n, (P₁⁻¹ * P₁) c d *
              (s c * s d * (D (eVec c)) (Fin.cons (eVec d) tailS)))
          · refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_mul, Matrix.mul_apply]
          · rw [Matrix.nonsing_inv_mul _ hP₁_det]
            simp [Matrix.one_apply, sq]
        · have hpull_s : ∀ c : Fin n,
              (D (eVec c)) (Fin.cons (eVec c) tailS) =
                (∏ t : Fin q, s (js t)) *
                  (D (eVec c)) (Fin.cons (eVec c) (fun t => eVec (js t))) := fun c => by
            have hfn : Fin.cons (α := fun _ => Coord n) (eVec c) tailS = fun m : Fin (q + 1) =>
                (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (fun t => s (js t)) m) •
                  (Fin.cons (α := fun _ => Coord n) (eVec c) (fun t => eVec (js t)) m) := by
              ext m j; refine Fin.cases (by simp) (fun t => by simp [tailS]) m
            rw [hfn]
            have := (D (eVec c)).toMultilinearMap.map_smul_univ
              (Fin.cons (1 : ℝ) (fun t => s (js t)))
              (Fin.cons (eVec c) (fun t => eVec (js t)))
            simpa [Fin.prod_univ_succ] using this
          simp_rw [hpull_s]
          dsimp only [Λ]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
      exact ⟨D, hfd_err, hcollapse.symm.trans hsum0⟩
    -- Continuity of `Λ` implies `Λ (fderiv ℝ (linHarmForm a b js) 0) = 0`.
    have hΛ_cont : Continuous Λ :=
      continuous_const.mul (continuous_finsetSum _ fun c _ => continuous_const.mul
        ((evalAltCLM (Fin.cons (eVec c) (fun t => eVec (js t)))).continuous.comp
          ((ContinuousLinearMap.apply ℝ _ (eVec c)).continuous)))
    have hΛ0 : Λ (fderiv ℝ (linHarmForm a b js) 0) = 0 := by
      by_contra hne
      let D₀ : Coord n →L[ℝ] Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
        fderiv ℝ (linHarmForm a b js) 0
      have hopen : IsOpen {D : Coord n →L[ℝ] Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ |
          |Λ D - Λ D₀| < |Λ D₀|} :=
        isOpen_lt (continuous_abs.comp (hΛ_cont.sub continuous_const)) continuous_const
      have hD₀_in : D₀ ∈ {D : Coord n →L[ℝ] Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ |
          |Λ D - Λ D₀| < |Λ D₀|} := by
        change |Λ D₀ - Λ D₀| < |Λ D₀|; rw [sub_self, abs_zero]; exact abs_pos.mpr hne
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen D₀ hD₀_in
      obtain ⟨D, hD_lt, hD0⟩ := hΛ_zero_approx hδ
      have hdist : dist D D₀ < δ := (dist_eq_norm D D₀).trans_lt hD_lt
      have hmem : |Λ D - Λ D₀| < |Λ D₀| := hδ_sub (Metric.mem_ball.mpr hdist)
      rw [hD0, zero_sub, abs_neg] at hmem
      exact lt_irrefl _ hmem
    -- Evaluate `Λ (fderiv ℝ (linHarmForm a b js) 0) = (∏ t, s (js t)) * (s a ^ 2 - s b ^ 2)`.
    have hfd_lin : ∀ c : Fin n,
        (fderiv ℝ (linHarmForm a b js) 0 (eVec c))
          (Fin.cons (eVec c) (fun t => eVec (js t))) =
        (if c = a then (1 : ℝ) else 0) - (if c = b then (1 : ℝ) else 0) := fun c => by
      have hd1 : HasFDerivAt (fun z : Coord n => z a • elemAlt (Fin.cons a js))
          ((ContinuousLinearMap.proj (R := ℝ) a : Coord n →L[ℝ] ℝ).smulRight
            (elemAlt (Fin.cons a js))) 0 :=
        HasFDerivAt.smul_const ((ContinuousLinearMap.proj (R :=
          ℝ) a : Coord n →L[ℝ] ℝ).hasFDerivAt (x := 0)) (elemAlt (Fin.cons a js))
      have hd2 : HasFDerivAt (fun z : Coord n => z b • elemAlt (Fin.cons b js))
          ((ContinuousLinearMap.proj (R := ℝ) b : Coord n →L[ℝ] ℝ).smulRight
            (elemAlt (Fin.cons b js))) 0 :=
        HasFDerivAt.smul_const ((ContinuousLinearMap.proj (R :=
          ℝ) b : Coord n →L[ℝ] ℝ).hasFDerivAt (x := 0)) (elemAlt (Fin.cons b js))
      have hdet1 : ∀ d : Fin n, (∀ t, js t ≠ d) →
          elemAlt (Fin.cons d js)
            (Fin.cons (α := fun _ => Coord n) (eVec d) (fun t => eVec (js t))) = 1 :=
        fun d hjs_d => by
          have hinj : Function.Injective (Fin.cons (α := fun _ => Fin n) d js) := by
            intro r₁ r₂
            refine Fin.cases ?_ ?_ r₁
            · refine Fin.cases (fun _ => rfl) (fun t₂ h' => absurd h'.symm (hjs_d t₂)) r₂
            · intro t₁; refine Fin.cases (fun h' => absurd h' (hjs_d t₁))
                (fun t₂ h' => congrArg Fin.succ (hjs_inj h')) r₂
          have hfn : Fin.cons (α := fun _ => Coord n) (eVec d) (fun t => eVec (js t)) =
              fun r => eVec (Fin.cons (α := fun _ => Fin n) d js r) := by
            funext r; refine Fin.cases rfl (fun _ => rfl) r
          rw [hfn]; exact elemAlt_eVec_self hinj
      change fderiv ℝ ((fun z : Coord n => z a • elemAlt (Fin.cons a js)) -
        (fun z : Coord n => z b • elemAlt (Fin.cons b js))) 0 (eVec c) _ = _
      rw [(hd1.sub hd2).fderiv]
      simp only [_root_.sub_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, eVec, Pi.single_apply]
      by_cases hca : c = a
      · subst hca
        have hd := hdet1 c hjs_a; dsimp only [eVec] at hd
        simp [hab, hab.symm, hd]
      · by_cases hcb : c = b
        · subst hcb
          have hd := hdet1 c hjs_b; dsimp only [eVec] at hd
          simp [hab, hab.symm, hd]
        · simp [hca, Ne.symm hca, hcb, Ne.symm hcb]
    have hval : Λ (fderiv ℝ (linHarmForm a b js) 0) =
        (∏ t : Fin q, s (js t)) * (s a ^ 2 - s b ^ 2) := by
      dsimp only [Λ]; congr 1
      simp_rw [hfd_lin]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    exact hval ▸ hΛ0
  -- Deduce dichotomy: `posS.card ≤ q` (`rank ≤ q`) OR `posS = univ` and all `s i ^ 2` equal.
  let posS : Finset (Fin n) := Finset.univ.filter fun i : Fin n => 0 < s i
  by_cases hcard : posS.card ≤ q
  · left
    have hsub_span : (LinearMap.range (fderiv ℝ f x₀).toLinearMap : Submodule ℝ (Coord n)) ≤
        Submodule.span ℝ ((fun i : Fin n => B₁ *ᵥ eVec i) '' (posS : Set (Fin n))) := by
      rintro _ ⟨v, rfl⟩
      change fderiv ℝ f x₀ v ∈ _
      rw [← jacMat_mulVec, hjac_eq]
      have hexp : (B₁ * Matrix.diagonal s * P₁⁻¹) *ᵥ v =
          ∑ i ∈ posS, (s i * (P₁⁻¹ *ᵥ v) i) • (B₁ *ᵥ eVec i) := by
        have h1 : (B₁ * Matrix.diagonal s * P₁⁻¹) *ᵥ v =
            B₁ *ᵥ (Matrix.diagonal s *ᵥ (P₁⁻¹ *ᵥ v)) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have h2 : Matrix.diagonal s *ᵥ (P₁⁻¹ *ᵥ v) =
            ∑ i : Fin n, (s i * (P₁⁻¹ *ᵥ v) i) • eVec i := by
          rw [coord_expand (Matrix.diagonal s *ᵥ (P₁⁻¹ *ᵥ v))]
          exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_diagonal]
        have h3 : (∑ i : Fin n, (s i * (P₁⁻¹ *ᵥ v) i) • (B₁ *ᵥ eVec i)) =
            ∑ i ∈ posS, (s i * (P₁⁻¹ *ᵥ v) i) • (B₁ *ᵥ eVec i) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          have hs0 : s i = 0 := le_antisymm
            (not_lt.mp fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)) (hs_nn i)
          simp [hs0]
        rw [h1, h2, Matrix.mulVec_sum]
        simp_rw [Matrix.mulVec_smul]; exact h3
      rw [hexp]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, hi, rfl⟩)
    calc Module.finrank ℝ (LinearMap.range (fderiv ℝ f x₀).toLinearMap)
        ≤ Module.finrank ℝ
            (Submodule.span ℝ ((fun i : Fin n => B₁ *ᵥ eVec i) '' (posS : Set (Fin n)))) :=
          Submodule.finrank_mono hsub_span
      _ ≤ (posS.image fun i : Fin n => B₁ *ᵥ eVec i).card := by
          let imgS : Finset (Coord n) := posS.image fun i : Fin n => B₁ *ᵥ eVec i
          have hcoe : ((imgS : Set (Coord n))) =
              (fun i : Fin n => B₁ *ᵥ eVec i) '' (posS : Set (Fin n)) := Finset.coe_image
          rw [← hcoe]
          exact finrank_span_finset_le_card imgS
      _ ≤ posS.card := Finset.card_image_le
      _ ≤ q := hcard
  · right
    have hge : q + 1 ≤ posS.card := by omega
    -- Step 1: EVERY `b : Fin n` has `0 < s b`.
    have hall_pos : ∀ b : Fin n, 0 < s b := by
      intro b
      by_contra hb
      have hsb0 : s b = 0 := le_antisymm (not_lt.mp hb) (hs_nn b)
      have hb_not : b ∉ posS := fun hm => hb (Finset.mem_filter.mp hm).2
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < posS.card)
      have hsa : 0 < s a := (Finset.mem_filter.mp ha).2
      have hab : a ≠ b := fun h => hb_not (h ▸ ha)
      have herase : q ≤ (posS.erase a).card := by
        rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq herase
      let eJ : Fin q ≃ J := Fintype.equivOfCardEq (by simp [hJ_card])
      let js : Fin q → Fin n := fun t => (eJ t).1
      have hjs_inj : Function.Injective js := fun t₁ t₂ h => eJ.injective (Subtype.ext h)
      have hjs_mem : ∀ t, js t ∈ posS.erase a := fun t => hJ_sub (eJ t).2
      have hjs_a : ∀ t, js t ≠ a := fun t => (Finset.mem_erase.mp (hjs_mem t)).1
      have hjs_b : ∀ t, js t ≠ b := fun t h =>
        hb_not (h ▸ (Finset.mem_erase.mp (hjs_mem t)).2)
      have hprod_pos : 0 < ∏ t : Fin q, s (js t) :=
        Finset.prod_pos fun t _ => (Finset.mem_filter.mp (Finset.mem_erase.mp (hjs_mem t)).2).2
      have hrel := hsv_rel hab js hjs_inj hjs_a hjs_b
      have hdiff0 : s a ^ 2 - s b ^ 2 = 0 := (mul_eq_zero.mp hrel).resolve_left hprod_pos.ne'
      rw [hsb0] at hdiff0
      nlinarith [sq_pos_of_pos hsa]
    -- Step 2: Using `q + 1 < n`, all `s i ^ 2` are equal to `lam := s i₀ ^ 2 > 0`.
    let i₀ : Fin n := ⟨0, by omega⟩
    let lam : ℝ := s i₀ ^ 2
    have hlam : 0 < lam := sq_pos_of_pos (hall_pos i₀)
    have hall_eq : ∀ a : Fin n, s a ^ 2 = lam := fun a => by
      by_cases ha : a = i₀
      · subst ha; rfl
      · let rem : Finset (Fin n) := (Finset.univ.erase a).erase i₀
        have hrem_card : q ≤ rem.card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ha, Finset.mem_univ i₀⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
          omega
        obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hrem_card
        let eJ : Fin q ≃ J := Fintype.equivOfCardEq (by simp [hJ_card])
        let js : Fin q → Fin n := fun t => (eJ t).1
        have hjs_inj : Function.Injective js := fun t₁ t₂ h => eJ.injective (Subtype.ext h)
        have hjs_mem : ∀ t, js t ∈ rem := fun t => hJ_sub (eJ t).2
        have hjs_i0 : ∀ t, js t ≠ i₀ := fun t => (Finset.mem_erase.mp (hjs_mem t)).1
        have hjs_a : ∀ t, js t ≠ a := fun t =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hjs_mem t)).2).1
        have hprod_pos : 0 < ∏ t : Fin q, s (js t) :=
          Finset.prod_pos fun t _ => hall_pos (js t)
        have hrel := hsv_rel ha js hjs_inj hjs_a hjs_i0
        have hdiff0 : s a ^ 2 - s i₀ ^ 2 = 0 :=
          (mul_eq_zero.mp hrel).resolve_left hprod_pos.ne'
        dsimp only [lam]; linarith
    refine ⟨lam, hlam, ?_⟩
    have hdsq : (Matrix.diagonal s)ᵀ * Matrix.diagonal s = lam • (1 : Matrix (Fin n) (Fin n) ℝ) :=
      by
      ext c d
      by_cases hcd : c = d
      · subst hcd; simp [Matrix.diagonal_transpose, ← sq, hall_eq c]
      · simp [Matrix.diagonal_transpose, hcd]
    have hP₁t_det : IsUnit P₁ᵀ.det := by rw [Matrix.det_transpose]; exact hP₁_det
    have hg_eq : P₁⁻¹ᵀ * P₁⁻¹ = g x₀ := by
      rw [Matrix.transpose_nonsing_inv]
      symm
      calc g x₀ = P₁ᵀ⁻¹ * (P₁ᵀ * g x₀ * P₁) * P₁⁻¹ := by
            simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP₁_det,
              Matrix.nonsing_inv_mul_cancel_left _ _ hP₁t_det]
        _ = P₁ᵀ⁻¹ * P₁⁻¹ := by rw [hP₁g, Matrix.mul_one]
    calc (jacMat f x₀)ᵀ * h y₀ * jacMat f x₀
        = P₁⁻¹ᵀ * ((Matrix.diagonal s)ᵀ * (B₁ᵀ * h y₀ * B₁) * Matrix.diagonal s) * P₁⁻¹ := by
          rw [hjac_eq]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P₁⁻¹ᵀ * (lam • 1) * P₁⁻¹ := by rw [hB₁h, Matrix.mul_one, hdsq]
      _ = lam • g x₀ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hg_eq]

/-- At every full-rank point `x₀ ∈ S ∩ f ⁻¹' U` (`IsUnit (jacMat f x₀).det`), conformal
invariance (`2(q+1) = n`) and local homothety (`2(q+1) ≠ n`, via `0`-jet local harmonic forms and
the Piola identity) force `divForm (raisedDensity g (pull f form)) x₀ vs = 0` for EVERY smooth
`h`-coclosed `(q+1)`-form `form` on `U`. -/
private lemma coclosed_at_full_rank {n q : ℕ} (hqn : q + 1 < n) {S T : Set (Coord n)}
    (hS : IsOpen S) (hT : IsOpen T) {g h : MetricCoefficients n}
    (hg : IsChartMetric g S) (hh : IsChartMetric h T)
    {f : Coord n → Coord n} (hf : ContDiffOn ℝ ∞ f S) (hfST : MapsTo f S T)
    (hpres : PreservesCoclosed q S T g h f (fun U form => ∀ x ∈ U, extDeriv form x = 0))
    {U : Set (Coord n)} (hU : IsOpen U) (hUT : U ⊆ T)
    {form : Form n (q + 1)} (hform_cd : ContDiffOn ℝ ∞ form U) (hform_co : CoclosedOn h U form)
    {x₀ : Coord n} (hx₀ : x₀ ∈ S ∩ f ⁻¹' U) (hdet : IsUnit (jacMat f x₀).det)
    (vs : Fin q → Coord n) :
    divForm (raisedDensity g (pull f form)) x₀ vs = 0 := by
  have hjac_cd : ∀ c d, ContDiffOn ℝ ∞ (fun x => jacMat f x c d) S := fun c d =>
    (ContinuousLinearMap.proj (R := ℝ) c : Coord n →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (((ContinuousLinearMap.apply ℝ (Coord n) (eVec d)).contDiff).comp_contDiffOn
        (hf.fderiv_of_isOpen hS (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)))
  have hdet_cd : ContDiffOn ℝ ∞ (fun x => (jacMat f x).det) S := contDiffOn_det hjac_cd
  let Sn : Set (Coord n) := {x ∈ S | (jacMat f x).det ≠ 0}
  have hSn_open : IsOpen Sn :=
    hdet_cd.continuousOn.isOpen_inter_preimage hS isOpen_compl_singleton
  have hx₀_Sn : x₀ ∈ Sn := ⟨hx₀.1, hdet.ne_zero⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  have hg00_pos : ∀ x ∈ S, 0 < g x i₀ i₀ := fun x hx => by
    have he : eVec i₀ ≠ (0 : Coord n) := fun h0 => by
      have := congrFun h0 i₀; simp [eVec] at this
    have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp (hg.2 x hx)).2 he
    simpa [dotProduct, Matrix.mulVec, eVec, Pi.single_apply] using hp
  let lamFn : Coord n → ℝ := fun x =>
    ((jacMat f x)ᵀ * h (f x) * jacMat f x) i₀ i₀ / g x i₀ i₀
  have hconf_Sn : ∀ x ∈ Sn, 0 < lamFn x ∧
      (jacMat f x)ᵀ * h (f x) * jacMat f x = lamFn x • g x := by
    intro x hx
    rcases pointwise_dichotomy hqn hS hT hg hh hf hfST hpres hx.1 with hlow | ⟨lam, hlam, hceq⟩
    · exfalso
      have hsurj : Function.Surjective (fderiv ℝ f x).toLinearMap := fun w => by
        refine ⟨(jacMat f x)⁻¹ *ᵥ w, ?_⟩
        change fderiv ℝ f x _ = w
        rw [← jacMat_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx.2), Matrix.one_mulVec]
      have hfull : Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) = n := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
      omega
    · have hval : lamFn x = lam := by
        dsimp only [lamFn]
        rw [hceq, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hg00_pos x hx.1).ne']
      rw [hval]; exact ⟨hlam, hceq⟩
  have hlam_cd : ContDiffOn ℝ ∞ lamFn S := by
    have hnum : ContDiffOn ℝ ∞ (fun x => ((jacMat f x)ᵀ * h (f x) * jacMat f x) i₀ i₀) S := by
      have hexp : (fun x => ((jacMat f x)ᵀ * h (f x) * jacMat f x) i₀ i₀) = fun x =>
          ∑ c : Fin n, jacMat f x c i₀ * ∑ d : Fin n, h (f x) c d * jacMat f x d i₀ := by
        ext x
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      rw [hexp]
      exact ContDiffOn.sum fun c _ => (hjac_cd c i₀).mul (ContDiffOn.sum fun d _ =>
        ((hh.1 c d).comp hf hfST).mul (hjac_cd d i₀))
    exact hnum.div (hg.1 i₀ i₀) fun x hx => (hg00_pos x hx).ne'
  have hlam_diff : DifferentiableAt ℝ lamFn x₀ :=
    (hlam_cd.contDiffAt (hS.mem_nhds hx₀.1)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hlam0_pos : 0 < lamFn x₀ := (hconf_Sn x₀ hx₀_Sn).1
  -- Locally constant sign `σ₀ ∈ {1, -1}` of `(jacMat f x).det` near `x₀`:
  let σ₀ : ℝ := if 0 < (jacMat f x₀).det then 1 else -1
  have hσ₀_ne : σ₀ ≠ 0 := by dsimp only [σ₀]; split_ifs <;> norm_num
  have hsign_ev : ∀ᶠ x in 𝓝 x₀, |(jacMat f x).det| = σ₀ * (jacMat f x).det := by
    have hcont : ContinuousAt (fun x => (jacMat f x).det) x₀ :=
      hdet_cd.continuousOn.continuousAt (hS.mem_nhds hx₀.1)
    by_cases hpos : 0 < (jacMat f x₀).det
    · have hσ : σ₀ = 1 := if_pos hpos
      refine (hcont.tendsto.eventually (Ioi_mem_nhds hpos)).mono fun x hx => ?_
      rw [hσ, one_mul, abs_of_pos hx]
    · have hneg : (jacMat f x₀).det < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdet.ne_zero
      have hσ : σ₀ = -1 := if_neg hpos
      refine (hcont.tendsto.eventually (Iio_mem_nhds hneg)).mono fun x hx => ?_
      rw [hσ, neg_one_mul, abs_of_neg hx]
  -- Universal conformal divergence formula at `x₀` via `conformal_raisedDensity_eq` + Piola.
  let αe : ℝ := ((q + 1 : ℕ) : ℝ) - (n : ℝ) / 2
  have hdiv_formula : ∀ {V : Set (Coord n)}, IsOpen V → V ⊆ T → f x₀ ∈ V →
      ∀ {eta : Form n (q + 1)}, ContDiffOn ℝ ∞ eta V → CoclosedOn h V eta →
      ∀ ws : Fin q → Coord n,
        divForm (raisedDensity g (pull f eta)) x₀ ws =
          σ₀ * αe * lamFn x₀ ^ (αe - 1) * (jacMat f x₀).det *
            ∑ i : Fin n, pDeriv i lamFn x₀ *
              (pullMatrixCLM (jacMat f x₀)⁻¹ᵀ (raisedDensity h eta (f x₀)))
                (Fin.cons (eVec i) ws) := by
    intro V hV hVT hfxV eta heta_cd heta_co ws
    let PiF : Form n (q + 1) := fun x =>
      (jacMat f x).det • pullMatrixCLM (jacMat f x)⁻¹ᵀ (raisedDensity h eta (f x))
    let sc : Coord n → ℝ := fun x => σ₀ * lamFn x ^ αe
    have hopen : IsOpen (Sn ∩ f ⁻¹' V) :=
      (hf.continuousOn.mono fun x hx => hx.1).isOpen_inter_preimage hSn_open hV
    have hev_eq : raisedDensity g (pull f eta) =ᶠ[𝓝 x₀] fun x => sc x • PiF x := by
      refine Filter.eventually_of_mem (Filter.inter_mem (hopen.mem_nhds ⟨hx₀_Sn,
        hfxV⟩) hsign_ev) fun x ⟨hx, hsgn⟩ => ?_
      obtain ⟨hlp, hcf⟩ := hconf_Sn x hx.1
      have hcr := (conformal_raisedDensity_eq hlp (hg.2 x hx.1.1)
        (hh.2 (f x) (hVT hx.2)) hcf eta).2
      rw [hcr, hsgn]; dsimp only [sc, PiF, αe]; rw [smul_smul]; congr 1; ring
    have hsc_fd : HasFDerivAt sc ((σ₀ * (αe * lamFn x₀ ^ (αe - 1))) • fderiv ℝ lamFn x₀) x₀ := by
      have hrp := ((HasFDerivAt.rpow_const (f := lamFn) (f' := fderiv ℝ lamFn x₀)
        (x := x₀) (p := αe) hlam_diff.hasFDerivAt (Or.inl hlam0_pos.ne'))).const_mul σ₀
      refine hrp.congr_fderiv ?_
      ext v; simp [_root_.smul_apply, smul_eq_mul]; ring
    have hhV : IsChartMetric h V := ⟨fun c d => (hh.1 c d).mono hVT, fun y hy => hh.2 y (hVT hy)⟩
    have hrd_cd : ContDiffOn ℝ ∞ (raisedDensity h eta) V := contDiffOn_raisedDensity hhV heta_cd
    have hPiF_diff : DifferentiableAt ℝ PiF x₀ := by
      have hmaps : MapsTo f (Sn ∩ f ⁻¹' V) V := fun x hx => hx.2
      have hjac_inv : ∀ c d, ContDiffOn ℝ ∞ (fun x => (jacMat f x)⁻¹ c d) Sn := fun c d =>
        contDiffOn_inv_entry (fun p l => (hjac_cd p l).mono fun x hx => hx.1)
          (fun x hx => hx.2) c d
      have hPiF_cd : ContDiffOn ℝ ∞ PiF (Sn ∩ f ⁻¹' V) := by
        refine contDiffOn_form_iff.mpr fun I => ?_
        have hexp : (fun x => PiF x (fun m => eVec (I m))) = fun x =>
            (jacMat f x).det * ∑ L : Fin (q + 1) → Fin n,
              (∏ m : Fin (q + 1), (jacMat f x)⁻¹ (I m) (L m)) *
                (raisedDensity h eta (f x) (fun m => eVec (L m))) := by
          ext x
          simp only [PiF, ContinuousAlternatingMap.smul_apply, pullMatrixCLM_apply, smul_eq_mul]
          congr 1
          rw [alt_expand (raisedDensity h eta (f x))]
          refine Finset.sum_congr rfl fun L _ => ?_
          congr 1; refine Finset.prod_congr rfl fun m _ => ?_
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, eVec, Pi.single_apply]
        rw [hexp]
        exact (hdet_cd.mono fun x hx => hx.1.1).mul (ContDiffOn.sum fun L _ =>
          (contDiffOn_prod_univ fun m =>
            (hjac_inv (I m) (L m)).mono Set.inter_subset_left).mul
            (((evalAltCLM _).contDiff.comp_contDiffOn hrd_cd).comp
              (hf.mono fun x hx => hx.1.1) hmaps))
      exact (hPiF_cd.contDiffAt (hopen.mem_nhds ⟨hx₀_Sn, hfxV⟩)).differentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hprod_fd := (hsc_fd.smul hPiF_diff.hasFDerivAt).fderiv
    have hpiola : divForm PiF x₀ ws = 0 := by
      have hp := piola_div_identity hS hV hf hrd_cd ⟨hx₀.1, hfxV⟩ hdet ws
      dsimp only [PiF]
      have hco0 : divForm (raisedDensity h eta) (f x₀) (fun r => (jacMat f x₀)⁻¹ᵀ *ᵥ ws r) = 0 :=
        heta_co (f x₀) hfxV _
      rw [hp, hco0, mul_zero]
    unfold divForm
    have hterm : ∀ i : Fin n,
        (fderiv ℝ (raisedDensity g (pull f eta)) x₀ (eVec i)) (Fin.cons (eVec i) ws) =
          (σ₀ * αe * lamFn x₀ ^ (αe - 1) * (jacMat f x₀).det) *
            (pDeriv i lamFn x₀ *
              (pullMatrixCLM (jacMat f x₀)⁻¹ᵀ (raisedDensity h eta (f x₀)))
                (Fin.cons (eVec i) ws)) +
          sc x₀ * (fderiv ℝ PiF x₀ (eVec i)) (Fin.cons (eVec i) ws) := fun i => by
      have hpf : fderiv ℝ (fun x => sc x • PiF x) x₀ = sc x₀ • fderiv ℝ PiF x₀ + ((σ₀ * (αe *
        lamFn x₀ ^ (αe - 1))) • fderiv ℝ lamFn x₀).smulRight (PiF x₀) := hprod_fd
      rw [hev_eq.fderiv_eq, hpf]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, PiF, pDeriv,
        smul_eq_mul]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h0 : divForm PiF x₀ ws = 0 := hpiola
    unfold divForm at h0
    rw [h0, mul_zero, add_zero]
  by_cases hα0 : αe = 0
  · rw [hdiv_formula hU hUT hx₀.2 hform_cd hform_co vs, hα0]; ring
  · -- Non-middle dimension `αe ≠ 0`: test with `0`-jet local harmonic forms to get `∇ lamFn = 0`:
    have hgrad0 : ∀ l : Fin n, pDeriv l lamFn x₀ = 0 := by
      let y₀ : Coord n := f x₀
      have hy₀ : y₀ ∈ T := hUT hx₀.2
      obtain ⟨B, hB, hBh⟩ := exists_congr_one_of_posDef (hh.2 y₀ hy₀)
      have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
      have hBt_det : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact hB_det
      let φB : Coord n → Coord n := fun z => y₀ + B *ᵥ z
      have hφB_cd : ContDiff ℝ ∞ φB :=
        contDiff_const.add B.mulVecLin.toContinuousLinearMap.contDiff
      let W' : Set (Coord n) := φB ⁻¹' T
      have hW'_open : IsOpen W' := hT.preimage hφB_cd.continuous
      have h0W' : (0 : Coord n) ∈ W' := by change y₀ + B *ᵥ 0 ∈ T; simpa using hy₀
      let h' : MetricCoefficients n := fun z => Bᵀ * h (φB z) * B
      have hh' : IsChartMetric h' W' := by
        refine ⟨fun c d => ?_, fun z hz => ?_⟩
        · have hexp : (fun z => h' z c d) = fun z =>
              ∑ p : Fin n, B p c * ∑ l : Fin n, h (φB z) p l * B l d := by
            ext z; simp [h', Matrix.mul_apply, Finset.mul_sum, mul_assoc]
          rw [hexp]
          exact ContDiffOn.sum fun p _ => contDiffOn_const.mul (ContDiffOn.sum fun l _ =>
            ((hh.1 p l).comp hφB_cd.contDiffOn (mapsTo_preimage φB T)).mul contDiffOn_const)
        · exact (hh.2 (φB z) hz).conjTranspose_mul_mul_same fun u v huv => by
            have h1 : B⁻¹ *ᵥ (B *ᵥ u) = B⁻¹ *ᵥ (B *ᵥ v) := congrArg (B⁻¹ *ᵥ ·) huv
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mulVec, Matrix.one_mulVec] at h1
            exact h1
      have hh'0 : h' 0 = 1 := by simp [h', φB, hBh]
      obtain ⟨r₀, C₀, hr₀, _, hsol0⟩ := exists_local_harmonic_0jet_family (q :=
        q) hW'_open h0W' hh' hh'0
      -- Invertible matrix `Q = Bᵀ * (jacMat f x₀)⁻¹ᵀ`.
      have hhinv : (h y₀)⁻¹ = B * Bᵀ := by
        refine Matrix.inv_eq_right_inv ?_
        have hhy : h y₀ = Bᵀ⁻¹ * B⁻¹ := by
          calc h y₀ = Bᵀ⁻¹ * (Bᵀ * h y₀ * B) * B⁻¹ := by
                simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB_det,
                  Matrix.nonsing_inv_mul_cancel_left _ _ hBt_det]
            _ = Bᵀ⁻¹ * B⁻¹ := by rw [hBh, Matrix.mul_one]
        rw [hhy]
        simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hB_det,
          Matrix.nonsing_inv_mul _ hBt_det]
      let Q : Matrix (Fin n) (Fin n) ℝ := Bᵀ * (jacMat f x₀)⁻¹ᵀ
      have hQ_det : IsUnit Q.det := by
        rw [Matrix.det_mul, Matrix.det_transpose B, Matrix.det_transpose, Matrix.det_nonsing_inv,
          Ring.inverse_eq_inv']
        exact hB_det.mul (isUnit_iff_ne_zero.mpr (inv_ne_zero hdet.ne_zero))
      have hQ_row : ∀ m : Fin n, (Q *ᵥ (fun l => pDeriv l lamFn x₀)) m = 0 := by
        intro m
        have herase : q ≤ (Finset.univ.erase m).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]; omega
        obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq herase
        let eJ : Fin q ≃ J := Fintype.equivOfCardEq (by simp [hJ_card])
        let js : Fin q → Fin n := fun t => (eJ t).1
        have hjs_inj : Function.Injective js := fun t₁ t₂ h => eJ.injective (Subtype.ext h)
        have hjs_m : ∀ t, js t ≠ m := fun t => (Finset.mem_erase.mp (hJ_sub (eJ t).2)).1
        let I₀ : Fin (q + 1) → Fin n := Fin.cons m js
        let ws : Fin q → Coord n := fun t => Q⁻¹ *ᵥ eVec (js t)
        let Φ : (Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ) → ℝ := fun β =>
          ∑ i : Fin n, pDeriv i lamFn x₀ *
            β (Fin.cons (Q *ᵥ eVec i) (fun t => eVec (js t)))
        have hΦ_r : ∀ {r : ℝ}, 0 < r → r ≤ r₀ →
            ∃ β : Coord n [⋀^Fin (q + 1)]→L[ℝ] ℝ, ‖β - elemAlt I₀‖ ≤ C₀ * r ∧ Φ β = 0 := by
          intro r hr hrr
          obtain ⟨hsubW, ζ, hζ⟩ := hsol0 hr hrr
          let V : Set (Coord n) := (fun y : Coord n => B⁻¹ *ᵥ (y - y₀)) ⁻¹' Metric.ball 0 (r / 4)
          let eta : Form n (q + 1) := fun y => pullMatrixCLM B⁻¹ (ζ I₀ (B⁻¹ *ᵥ (y - y₀)))
          have heta_def : ∀ y, eta y = pullMatrixCLM B⁻¹ (ζ I₀ (B⁻¹ *ᵥ (y - y₀))) := fun _ => rfl
          have hsubB : MapsTo (fun z => y₀ + B *ᵥ z) (Metric.ball 0 (r / 4)) T := fun z hz =>
            hsubW hz
          obtain ⟨hV_open, hy₀V, hV_sub, heta_cd, heta_cl, heta_co⟩ :=
            affine_pushforward_harmonic (y₀ := y₀) hB Metric.isOpen_ball
              (Metric.mem_ball_self (by positivity)) hsubB (hζ I₀).1.contDiffOn hh
              (fun z _ => (hζ I₀).2.1 z) (hζ I₀).2.2.1
          have hpull0 : divForm (raisedDensity g (pull f eta)) x₀ ws = 0 :=
            hpres V hV_open hV_sub eta heta_cd heta_cl heta_co x₀ ⟨hx₀.1, hy₀V⟩ ws
          rw [hdiv_formula hV_open hV_sub hy₀V heta_cd heta_co ws] at hpull0
          have hcoef_ne : σ₀ * αe * lamFn x₀ ^ (αe - 1) * (jacMat f x₀).det ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hσ₀_ne hα0)
              (Real.rpow_pos_of_pos hlam0_pos _).ne') hdet.ne_zero
          have hsum0 : (∑ i : Fin n, pDeriv i lamFn x₀ *
              (pullMatrixCLM (jacMat f x₀)⁻¹ᵀ (raisedDensity h eta y₀))
                (Fin.cons (eVec i) ws)) = 0 :=
            (mul_eq_zero.mp hpull0).resolve_left hcoef_ne
          have heval : ∀ i : Fin n,
              (pullMatrixCLM (jacMat f x₀)⁻¹ᵀ (raisedDensity h eta y₀)) (Fin.cons (eVec i) ws) =
                Real.sqrt (h y₀).det *
                  (ζ I₀ 0) (Fin.cons (Q *ᵥ eVec i) (fun t => eVec (js t))) := fun i => by
            simp only [pullMatrixCLM_apply, raisedDensity, heta_def, sub_self, Matrix.mulVec_zero,
              ContinuousAlternatingMap.smul_apply, smul_eq_mul]
            change Real.sqrt (h y₀).det *
                (ζ I₀ 0) (fun r => B⁻¹ *ᵥ ((h y₀)⁻¹ *ᵥ ((jacMat f x₀)⁻¹ᵀ *ᵥ
                  Fin.cons (α := fun _ => Coord n) (eVec i) ws r))) =
              Real.sqrt (h y₀).det * (ζ I₀ 0) (Fin.cons (Q *ᵥ eVec i) (fun t => eVec (js t)))
            congr 1; congr 1
            have hMQ : ∀ u : Coord n, B⁻¹ *ᵥ ((h y₀)⁻¹ *ᵥ ((jacMat f x₀)⁻¹ᵀ *ᵥ u)) = Q *ᵥ u :=
              fun u => by
                rw [hhinv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
                have hassoc : B⁻¹ * ((B * Bᵀ) * (jacMat f x₀)⁻¹ᵀ) = Q := by
                  rw [← Matrix.mul_assoc B⁻¹, ← Matrix.mul_assoc B⁻¹,
                    Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mul]
                rw [Matrix.mul_assoc B⁻¹, hassoc]
            funext r; refine Fin.cases ?_ ?_ r
            · exact hMQ (eVec i)
            · intro t
              show B⁻¹ *ᵥ ((h y₀)⁻¹ *ᵥ ((jacMat f x₀)⁻¹ᵀ *ᵥ ws t)) = eVec (js t)
              rw [hMQ (ws t)]
              simp only [ws, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ_det,
                Matrix.one_mulVec]
          have hsum1 : Real.sqrt (h y₀).det * Φ (ζ I₀ 0) = 0 := by
            dsimp only [Φ]; rw [Finset.mul_sum]
            rw [← hsum0]; exact Finset.sum_congr rfl fun i _ => by rw [heval i]; ring
          exact ⟨ζ I₀ 0, (hζ I₀).2.2.2.1,
            (mul_eq_zero.mp hsum1).resolve_left (Real.sqrt_pos.mpr (hh.2 y₀ hy₀).det_pos).ne'⟩
        have hΦ_cont : Continuous Φ :=
          continuous_finsetSum _ fun i _ => continuous_const.mul
            (evalAltCLM (Fin.cons (Q *ᵥ eVec i) (fun t => eVec (js t)))).continuous
        have hΦ0 : Φ (elemAlt I₀) = 0 := by
          by_contra hne
          obtain ⟨δ, hδ, hδ_lt⟩ :=
            Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := elemAlt I₀)) _ (abs_pos.mpr hne)
          let r : ℝ := min r₀ ((δ / 2) / (C₀ + 1))
          have hr : 0 < r := lt_min hr₀ (div_pos (half_pos hδ) (by positivity))
          obtain ⟨β, hβ_le, hβ0⟩ := hΦ_r hr (min_le_left _ _)
          have hlt : C₀ * r < δ := by
            have h1 : r * (C₀ + 1) ≤ δ / 2 :=
              (le_div_iff₀ (by positivity : 0 < C₀ + 1)).mp (min_le_right r₀ ((δ / 2) / (C₀ + 1)))
            nlinarith [hr, hδ]
          have := hδ_lt (lt_of_le_of_lt (by simpa [dist_eq_norm] using hβ_le) hlt)
          rw [Real.dist_eq, hβ0, zero_sub, abs_neg] at this
          exact lt_irrefl _ this
        -- Evaluate `Φ (elemAlt I₀) = (Q *ᵥ gradLam) m`.
        have helem : ∀ i : Fin n,
            elemAlt I₀ (Fin.cons (Q *ᵥ eVec i) (fun t => eVec (js t))) = Q m i := fun i => by
          let A0 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := Matrix.of fun r₁ r₂ =>
            (Fin.cons (α := fun _ => Coord n) (Q *ᵥ eVec i) (fun t => eVec (js t)) r₁) (I₀ r₂)
          change A0.det = Q m i
          rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (q + 1))]
          · have hsub1 : A0.submatrix Fin.succ Fin.succ = 1 := by
              ext t₁ t₂
              simp [A0, I₀, Matrix.one_apply, eVec, Pi.single_apply, hjs_inj.eq_iff, eq_comm]
            have h00 : A0 0 0 = Q m i := by
              show (Q *ᵥ eVec i) m = Q m i
              simp [Matrix.mulVec, dotProduct, eVec, Pi.single_apply]
            have hsc0 : (Fin.succAbove (0 : Fin (q + 1))) = Fin.succ := Fin.succAbove_zero
            rw [hsc0, hsub1, Matrix.det_one, h00]; simp
          · intro r _ hr0
            obtain ⟨t, rfl⟩ := Fin.eq_succ_of_ne_zero hr0
            rcases Nat.eq_zero_or_pos q with hq0 | hqpos
            · exact Fin.elim0 (Fin.cast hq0 t)
            · have hsub0 : (A0.submatrix Fin.succ t.succ.succAbove).det = 0 := by
                refine Matrix.det_eq_zero_of_column_eq_zero ⟨0, hqpos⟩ fun s => ?_
                have hlt : (⟨0, hqpos⟩ : Fin q).castSucc < t.succ := Fin.succ_pos t
                have hsc : t.succ.succAbove ⟨0, hqpos⟩ = 0 :=
                  Fin.succAbove_of_castSucc_lt _ _ hlt
                show eVec (js s) (I₀ (t.succ.succAbove ⟨0, hqpos⟩)) = 0
                rw [hsc]; simp [I₀, eVec, (hjs_m s).symm]
              rw [hsub0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ 0) h
        have hval : Φ (elemAlt I₀) = (Q *ᵥ (fun l => pDeriv l lamFn x₀)) m := by
          dsimp only [Φ]; simp_rw [helem]
          simp [Matrix.mulVec, dotProduct, mul_comm]
        exact hval ▸ hΦ0
      have hQ0 : Q *ᵥ (fun l => pDeriv l lamFn x₀) = 0 := funext hQ_row
      have hgrad0 : (fun l => pDeriv l lamFn x₀) = 0 := by
        have h1 := congrArg (Q⁻¹ *ᵥ ·) hQ0
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ_det] using h1
      exact fun l => congrFun hgrad0 l
    rw [hdiv_formula hU hUT hx₀.2 hform_cd hform_co vs]
    simp [hgrad0]

/-- Main theorem: preserving smooth local closed and co-closed `(q+1)`-forms (`q + 1 < n`)
implies preserving ALL smooth local co-closed `(q+1)`-forms, without any rank assumption. -/
theorem main_proof :
    ∀ (n q : ℕ), q + 1 < n → ∀ (S T : Set (Coord n)), IsOpen S → IsOpen T →
      ∀ (g h : MetricCoefficients n), IsChartMetric g S → IsChartMetric h T →
      ∀ f : Coord n → Coord n, ContDiffOn ℝ ∞ f S → MapsTo f S T →
        PreservesCoclosed q S T g h f (fun U form => ∀ x ∈ U, extDeriv form x = 0) →
        PreservesCoclosed q S T g h f (fun _ _ => True) := by
  intro n q hqn S T hS hT g h hg hh f hf hfST hpres U hU hUT form hform_cd _ hform_co x₀ hx₀ vs
  let SU : Set (Coord n) := S ∩ f ⁻¹' U
  have hSU_open : IsOpen SU := hf.continuousOn.isOpen_inter_preimage hS hU
  have hgSU : IsChartMetric g SU :=
    ⟨fun a b => (hg.1 a b).mono Set.inter_subset_left, fun x hx => hg.2 x hx.1⟩
  have hmaps_SU : MapsTo f SU U := fun x hx => hx.2
  have hrd_cd : ContDiffOn ℝ ∞ (raisedDensity g (pull f form)) SU :=
    contDiffOn_raisedDensity hgSU
      (contDiffOn_pull hS hf hform_cd)
  have hdiv_cont : ContinuousOn (fun x => divForm (raisedDensity g (pull f form)) x vs) SU :=
    continuousOn_divForm hSU_open hrd_cd vs
  -- Continuity + open-dense dichotomy between full-rank points and open low-rank points.
  change divForm (raisedDensity g (pull f form)) x₀ vs = 0
  by_contra hne
  have hev := Metric.continuousWithinAt_iff.mp (hdiv_cont x₀ hx₀) _ (abs_pos.mpr hne)
  obtain ⟨δ, hδ, hδ_lt⟩ := hev
  let O : Set (Coord n) := Metric.ball x₀ δ ∩ SU
  have hO_open : IsOpen O := Metric.isOpen_ball.inter hSU_open
  have hx₀_O : x₀ ∈ O := ⟨Metric.mem_ball_self hδ, hx₀⟩
  by_cases hex_full : ∃ x ∈ O, IsUnit (jacMat f x).det
  · obtain ⟨x, hxO, hdet_x⟩ := hex_full
    have h0 := coclosed_at_full_rank hqn hS hT hg hh hf hfST hpres hU hUT hform_cd hform_co
      hxO.2 hdet_x vs
    have hlt := hδ_lt hxO.2 hxO.1
    rw [Real.dist_eq, h0, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  · push Not at hex_full
    -- Every `x ∈ O` has non-unit `(jacMat f x).det`, hence `rank(df x) ≤ q` by dichotomy,
    -- so `pull f form x = 0` and `raisedDensity g (pull f form) x = 0` on all of `O`.
    have hrd_zero : raisedDensity g (pull f form) =ᶠ[𝓝 x₀] 0 := by
      refine Filter.eventually_of_mem (hO_open.mem_nhds hx₀_O) fun x hxO => ?_
      rcases pointwise_dichotomy hqn hS hT hg hh hf hfST hpres hxO.2.1 with hlow | ⟨lam, hlam, hc⟩
      · have hp0 : pull f form x = 0 := pull_eq_zero_of_finrank_le (fderiv ℝ f x) hlow (form (f x))
        ext v; simp [raisedDensity, hp0]
      · exfalso
        have hdet_x := (conformal_raisedDensity_eq hlam (hg.2 x hxO.2.1)
          (hh.2 (f x) (hUT hxO.2.2)) hc form).1
        exact hex_full x hxO hdet_x
    have h0 : divForm (raisedDensity g (pull f form)) x₀ vs = 0 := by
      unfold divForm; rw [hrd_zero.fderiv_eq]; simp
    exact hne h0

end OMA.Mo307301Proof

theorem OMA.solution : type_of% @OMA.S_mo_307301.main :=
  OMA.Mo307301Proof.main_proof
