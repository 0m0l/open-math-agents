import OMAStatements.S_mo_513425
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
Disproof of the automatic Whitney regularity claim for Bialynicki-Birula stratifications
(Braden-MacPherson, *From moment graphs to intersection cohomology*, §1.1, p. 2;
MathOverflow 513425).

We take `X = IG(2, 5) ⊆ Gr(2, 5) ⊆ ℙ^9(ℂ)`, the smooth irreducible 5-dimensional complex
projective odd symplectic Grassmannian cut out in Plucker coordinates by the five quadratic
Grassmann-Plucker relations together with the linear isotropic relation `p_{15} + p_{24} = 0`,
with diagonal algebraic 3-torus `T = (ℂˣ)^3` acting on `ℂ^5` by
`diag(t_1, t_2, t_3, t_2⁻¹, t_1⁻¹)` and generic cocharacter
`lam(α) = (α⁻⁵, α⁻², 1)`. Then `X^T = X^{ℂˣ}` consists of the 8 non-isotropic coordinate
2-planes, each admitting a contracting cocharacter on its standard Plucker affine chart;
`X` has finitely many (20) one-dimensional `T`-orbits; the 8 Bialynicki-Birula cells are
`T`-invariant algebraic affine spaces of dimensions `5, 4, 3, 3, 2, 2, 1, 0` whose closures
are exact unions of BB cells; yet for the 4-cell `C_{13}` and the 1-cell `C_{35} ⊆ cl(C_{13})`,
along `x_n = [p_{13} = (n+1)⁻³, p_{23} = (n+1)⁻¹, p_{35} = 1] ∈ C_{13}` converging to
`e_{35} ∈ C_{35}`, the tangent spaces `T_{x_n} C_{13}` converge to
`span{e_{13}, e_{23}, e_{34}, e_{25}}`, which does not contain `T_{e_{35}} C_{35} = span{e_{45}}`,
violating Whitney condition (a) (and hence also Whitney condition (b)).
-/

namespace Mo513425

open OMA.S_mo_513425 MvPolynomial Filter Topology

/-! ### Section 1: Classical topology and standard affine charts on `ℙ^N(ℂ)` -/

noncomputable def projMkMap (N : ℕ) :
    {w : Fin (N + 1) → ℂ // w ≠ 0} → ProjSpace N :=
  fun v => Projectivization.mk ℂ v.1 v.2

lemma continuous_projMkMap (N : ℕ) : Continuous (projMkMap N) :=
  continuous_coinduced_rng

lemma chartVec_ne_zero {N : ℕ} (i : Fin (N + 1)) (z : Fin N → ℂ) :
    chartVec i z ≠ 0 :=
  fun h => one_ne_zero
    ((Fin.insertNth_apply_same (α := fun _ => ℂ) i (1 : ℂ) z).symm.trans (congr_fun h i))

lemma continuous_chartVec {N : ℕ} (i : Fin (N + 1)) :
    Continuous (chartVec i : (Fin N → ℂ) → (Fin (N + 1) → ℂ)) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = i
  · subst hj
    simpa [chartVec] using (continuous_const : Continuous fun _ : Fin N → ℂ => (1 : ℂ))
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
    simpa [chartVec] using continuous_apply r

lemma continuous_chartToProj {N : ℕ} (i : Fin (N + 1)) :
    Continuous (chartToProj i : (Fin N → ℂ) → ProjSpace N) :=
  (continuous_projMkMap N).comp
    ((continuous_chartVec i).subtype_mk fun z => chartVec_ne_zero i z)

lemma mk_eq_mk_iff_unit {N : ℕ} {u v : Fin (N + 1) → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk ℂ u hu = Projectivization.mk ℂ v hv ↔ ∃ c : ℂˣ, v = c • u := by
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨c⁻¹, by rw [← hc, inv_smul_smul]⟩,
    fun ⟨c, hc⟩ => ⟨c⁻¹, by rw [hc, inv_smul_smul]⟩⟩

lemma eval_smul_homog {N k : ℕ} {f : MvPolynomial (Fin (N + 1)) ℂ}
    (hk : f.IsHomogeneous k) (c : ℂ) (u : Fin (N + 1) → ℂ) :
    eval (c • u) f = c ^ k * eval u f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : (∑ i ∈ d.support, d i) = k := by
    have hw := hk (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hw
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

lemma eq_chartToProj_of_ne_zero {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0)
    {i : Fin (N + 1)} (hi : v i ≠ 0) :
    Projectivization.mk ℂ v hv = chartToProj i (fun r => v (i.succAbove r) / v i) := by
  symm
  rw [chartToProj, mk_eq_mk_iff_unit]
  refine ⟨Units.mk0 (v i) hi, funext fun j => ?_⟩
  change v j = v i * chartVec i (fun r => v (i.succAbove r) / v i) j
  by_cases hj : j = i
  · subst hj; simp [chartVec]
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [chartVec, mul_div_cancel₀ _ hi]

lemma chartToProj_injective {N : ℕ} (i : Fin (N + 1)) :
    Function.Injective (chartToProj i : (Fin N → ℂ) → ProjSpace N) := by
  intro z₁ z₂ h
  rw [chartToProj, chartToProj, mk_eq_mk_iff_unit] at h
  obtain ⟨c, hc⟩ := h
  have hci : (c : ℂ) = 1 := by
    have h0 : chartVec i z₂ i = (c : ℂ) * chartVec i z₁ i := congr_fun hc i
    simpa [chartVec] using h0.symm
  ext r
  have h0 : chartVec i z₂ (i.succAbove r) = (c : ℂ) * chartVec i z₁ (i.succAbove r) :=
    congr_fun hc (i.succAbove r)
  simpa [chartVec, hci] using h0.symm

lemma isClosed_homogZeroLocus {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ))
    (hS : ∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k) :
    IsClosed (homogZeroLocus S) := by
  rw [isClosed_coinduced]
  change IsClosed (projMkMap N ⁻¹' homogZeroLocus S)
  have hpre : projMkMap N ⁻¹' homogZeroLocus S =
      ⋂ f ∈ S, {v : {w : Fin (N + 1) → ℂ // w ≠ 0} | MvPolynomial.eval v.1 f = 0} := by
    ext v
    simp only [Set.mem_preimage, projMkMap, homogZeroLocus, Set.mem_iInter]
    refine ⟨fun h f hf => h f hf v.1 v.2 rfl, fun h f hf u hu hmk => ?_⟩
    obtain ⟨c, hcv⟩ := (mk_eq_mk_iff_unit hu v.2).mp hmk
    obtain ⟨k, hk⟩ := hS f hf
    have hev : eval ((c : ℂ) • u) f = (c : ℂ) ^ k * eval u f := eval_smul_homog hk (c : ℂ) u
    have hcv' : v.1 = (c : ℂ) • u := hcv; rw [← hcv', h f hf] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero k c.ne_zero)
  rw [hpre]
  have hce : ∀ f : MvPolynomial (Fin (N + 1)) ℂ,
      Continuous (fun w : Fin (N + 1) → ℂ => eval w f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using continuous_const
    | add p q hp hq =>
      have : (fun w => eval w (p + q)) = fun w => eval w p + eval w q := funext fun _ => map_add _ _ _
      rw [this]; exact hp.add hq
    | mul_X p j hp =>
      have : (fun w => eval w (p * X j)) = fun w => eval w p * w j := funext fun _ => by simp
      rw [this]; exact hp.mul (continuous_apply j)
  exact isClosed_biInter fun f _ =>
    isClosed_eq ((hce f).comp continuous_subtype_val) continuous_const

lemma mem_homogZeroLocus_mk {N : ℕ} {S : Set (MvPolynomial (Fin (N + 1)) ℂ)}
    (hS : ∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k) {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ homogZeroLocus S ↔ ∀ f ∈ S, eval v f = 0 := by
  refine ⟨fun h f hf => h f hf v hv rfl, fun h f hf u hu hmk => ?_⟩
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff_unit hv hu).mp hmk.symm
  obtain ⟨k, hk⟩ := hS f hf
  rw [show (c • v : Fin (N + 1) → ℂ) = (c : ℂ) • v from rfl] at hc; rw [hc, eval_smul_homog hk, h f hf, mul_zero]

lemma isClosed_of_isProjZariskiClosed {N : ℕ} {Z : Set (ProjSpace N)}
    (hZ : IsProjZariskiClosed Z) : IsClosed Z := by
  obtain ⟨S, hS, rfl⟩ := hZ
  exact isClosed_homogZeroLocus S hS

def coordNonzeroSet {N : ℕ} (i : Fin (N + 1)) : Set (ProjSpace N) :=
  (homogZeroLocus {X i})ᶜ

lemma mem_coordNonzeroSet_mk {N : ℕ} (i : Fin (N + 1)) {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ coordNonzeroSet i ↔ v i ≠ 0 := by
  rw [coordNonzeroSet, Set.mem_compl_iff,
    mem_homogZeroLocus_mk (fun _ hf => ⟨1, hf.symm ▸ isHomogeneous_X ℂ i⟩)]
  simp

lemma isOpen_coordNonzeroSet {N : ℕ} (i : Fin (N + 1)) :
    IsOpen (coordNonzeroSet (N := N) i) :=
  (isClosed_homogZeroLocus {X i} (fun _ hf => ⟨1, hf.symm ▸ isHomogeneous_X ℂ i⟩)).isOpen_compl

lemma t2Space_projSpace (N : ℕ) : T2Space (ProjSpace N) := by
  refine ⟨fun p q hpq => ?_⟩
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h v hv =>
  obtain ⟨i, hui⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
  by_cases hvi : v i ≠ 0
  · let g : ProjSpace N → (Fin N → ℂ) := fun x =>
      fun r => x.rep (i.succAbove r) / x.rep i
    have hgeq : ∀ (w : Fin (N + 1) → ℂ) (hw : w ≠ 0), w i ≠ 0 →
        g (Projectivization.mk ℂ w hw) = fun r => w (i.succAbove r) / w i := by
      intro w hw hwi
      have hmk : Projectivization.mk ℂ (Projectivization.mk ℂ w hw).rep
          (Projectivization.rep_nonzero _) = Projectivization.mk ℂ w hw :=
        Projectivization.mk_rep _
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff_unit hw (Projectivization.rep_nonzero _)).mp hmk.symm
      ext r
      have hcr : (Projectivization.mk ℂ w hw).rep (i.succAbove r) = (c : ℂ) * w (i.succAbove r) :=
        congr_fun hc (i.succAbove r)
      have hci : (Projectivization.mk ℂ w hw).rep i = (c : ℂ) * w i := congr_fun hc i
      change (Projectivization.mk ℂ w hw).rep (i.succAbove r) /
        (Projectivization.mk ℂ w hw).rep i = _
      rw [hcr, hci]
      exact mul_div_mul_left _ _ c.ne_zero
    have hgne : g (Projectivization.mk ℂ u hu) ≠ g (Projectivization.mk ℂ v hv) := by
      intro heq
      apply hpq
      rw [eq_chartToProj_of_ne_zero hu hui, eq_chartToProj_of_ne_zero hv hvi]
      rw [hgeq u hu hui, hgeq v hv hvi] at heq
      exact congr_arg (chartToProj i) heq
    obtain ⟨V₁, V₂, hV₁, hV₂, h1, h2, hdisj⟩ := t2_separation hgne
    have hopen : ∀ V : Set (Fin N → ℂ), IsOpen V →
        IsOpen (coordNonzeroSet i ∩ g ⁻¹' V) := by
      intro V hV
      rw [isOpen_coinduced]
      change IsOpen (projMkMap N ⁻¹' (coordNonzeroSet i ∩ g ⁻¹' V))
      have hpre : projMkMap N ⁻¹' (coordNonzeroSet i ∩ g ⁻¹' V) =
          {w : {w : Fin (N + 1) → ℂ // w ≠ 0} | w.1 i ≠ 0} ∩
          (fun w : {w : Fin (N + 1) → ℂ // w ≠ 0} =>
            fun r => w.1 (i.succAbove r) / w.1 i) ⁻¹' V := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, projMkMap, mem_coordNonzeroSet_mk,
          Set.mem_ofPred]
        exact and_congr_right fun hwi => by rw [hgeq w.1 w.2 hwi]
      rw [hpre]
      have ho1 : IsOpen {w : {w : Fin (N + 1) → ℂ // w ≠ 0} | w.1 i ≠ 0} :=
        isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
      have hcont : ContinuousOn
          (fun w : {w : Fin (N + 1) → ℂ // w ≠ 0} =>
            fun r => w.1 (i.succAbove r) / w.1 i)
          {w | w.1 i ≠ 0} := by
        refine continuousOn_pi.mpr fun r => ContinuousOn.div ?_ ?_ (fun _ hw => hw)
        · exact ((continuous_apply _).comp continuous_subtype_val).continuousOn
        · exact ((continuous_apply i).comp continuous_subtype_val).continuousOn
      exact hcont.isOpen_inter_preimage ho1 hV
    exact ⟨coordNonzeroSet i ∩ g ⁻¹' V₁, coordNonzeroSet i ∩ g ⁻¹' V₂,
      hopen V₁ hV₁, hopen V₂ hV₂,
      ⟨(mem_coordNonzeroSet_mk i hu).mpr hui, h1⟩,
      ⟨(mem_coordNonzeroSet_mk i hv).mpr hvi, h2⟩,
      (hdisj.preimage _).mono Set.inter_subset_right Set.inter_subset_right⟩
  · push Not at hvi
    obtain ⟨j, hvj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
    let Uij : Set (ProjSpace N) := coordNonzeroSet i ∪ coordNonzeroSet j
    let h : ProjSpace N → ℝ := fun x => ‖x.rep i‖ / (‖x.rep i‖ + ‖x.rep j‖)
    have hheq : ∀ (w : Fin (N + 1) → ℂ) (hw : w ≠ 0),
        (w i ≠ 0 ∨ w j ≠ 0) →
        h (Projectivization.mk ℂ w hw) = ‖w i‖ / (‖w i‖ + ‖w j‖) := by
      intro w hw _
      have hmk : Projectivization.mk ℂ (Projectivization.mk ℂ w hw).rep
          (Projectivization.rep_nonzero _) = Projectivization.mk ℂ w hw :=
        Projectivization.mk_rep _
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff_unit hw (Projectivization.rep_nonzero _)).mp hmk.symm
      have hci : (Projectivization.mk ℂ w hw).rep i = (c : ℂ) * w i := congr_fun hc i
      have hcj : (Projectivization.mk ℂ w hw).rep j = (c : ℂ) * w j := congr_fun hc j
      change ‖(Projectivization.mk ℂ w hw).rep i‖ /
        (‖(Projectivization.mk ℂ w hw).rep i‖ + ‖(Projectivization.mk ℂ w hw).rep j‖) = _
      rw [hci, hcj, norm_mul, norm_mul, ← mul_add,
        mul_div_mul_left _ _ (norm_ne_zero_iff.mpr c.ne_zero)]
    have hne : h (Projectivization.mk ℂ u hu) ≠ h (Projectivization.mk ℂ v hv) := by
      rw [hheq u hu (Or.inl hui), hheq v hv (Or.inr hvj), hvi, norm_zero, zero_div]
      exact (div_pos (norm_pos_iff.mpr hui)
        (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hui) (norm_nonneg _))).ne'
    obtain ⟨V₁, V₂, hV₁, hV₂, h1, h2, hdisj⟩ := t2_separation hne
    have hopen : ∀ V : Set ℝ, IsOpen V → IsOpen (Uij ∩ h ⁻¹' V) := by
      intro V hV
      rw [isOpen_coinduced]
      change IsOpen (projMkMap N ⁻¹' (Uij ∩ h ⁻¹' V))
      let W : Set {w : Fin (N + 1) → ℂ // w ≠ 0} := {w | w.1 i ≠ 0 ∨ w.1 j ≠ 0}
      have hpre : projMkMap N ⁻¹' (Uij ∩ h ⁻¹' V) =
          W ∩ (fun w : {w : Fin (N + 1) → ℂ // w ≠ 0} =>
            ‖w.1 i‖ / (‖w.1 i‖ + ‖w.1 j‖)) ⁻¹' V := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, Uij, Set.mem_union, projMkMap,
          mem_coordNonzeroSet_mk, W]
        exact and_congr_right fun hwij => by rw [hheq w.1 w.2 hwij]
      rw [hpre]
      have hoW : IsOpen W :=
        (isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)).union
          (isOpen_ne.preimage ((continuous_apply j).comp continuous_subtype_val))
      have hcont : ContinuousOn
          (fun w : {w : Fin (N + 1) → ℂ // w ≠ 0} => ‖w.1 i‖ / (‖w.1 i‖ + ‖w.1 j‖)) W := by
        refine ContinuousOn.div ?_ ?_ ?_
        · exact (((continuous_apply i).comp continuous_subtype_val).norm).continuousOn
        · exact ((((continuous_apply i).comp continuous_subtype_val).norm).add
            (((continuous_apply j).comp continuous_subtype_val).norm)).continuousOn
        · intro w hw
          rcases hw with hi | hj
          · exact (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hi) (norm_nonneg _)).ne'
          · exact (add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hj)).ne'
      exact hcont.isOpen_inter_preimage hoW hV
    exact ⟨Uij ∩ h ⁻¹' V₁, Uij ∩ h ⁻¹' V₂, hopen V₁ hV₁, hopen V₂ hV₂,
      ⟨Or.inl ((mem_coordNonzeroSet_mk i hu).mpr hui), h1⟩,
      ⟨Or.inr ((mem_coordNonzeroSet_mk j hv).mpr hvj), h2⟩,
      (hdisj.preimage _).mono Set.inter_subset_right Set.inter_subset_right⟩

noncomputable def stdPt {N : ℕ} (i : Fin (N + 1)) : ProjSpace N :=
  chartToProj i 0

lemma chartVec_zero_apply {N : ℕ} (i j : Fin (N + 1)) :
    chartVec i (0 : Fin N → ℂ) j = if j = i then 1 else 0 := by
  by_cases hj : j = i
  · subst hj; simp [chartVec]
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [chartVec, hj]

lemma stdPt_injective (N : ℕ) : Function.Injective (stdPt (N := N)) := by
  intro i j h
  by_contra hij
  rw [stdPt, stdPt, chartToProj, chartToProj, mk_eq_mk_iff_unit] at h
  obtain ⟨c, hc⟩ := h
  have h0 : chartVec j 0 i = (c : ℂ) * chartVec i 0 i := congr_fun hc i
  rw [chartVec_zero_apply, chartVec_zero_apply, if_neg hij, if_pos rfl, mul_one] at h0
  exact c.ne_zero h0.symm

lemma puncturedZeroFilter_neBot : puncturedZeroFilter.NeBot := by
  refine Filter.comap_neBot fun S hS => ?_
  rw [mem_nhdsWithin] at hS
  obtain ⟨U, hUo, h0U, hUS⟩ := hS
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  let z : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hz0 : z ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hzU : z ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith)
  have hzS : z ∈ S := hUS ⟨hzU, hz0⟩
  exact ⟨Units.mk0 z hz0, hzS⟩

lemma tendsto_coe_puncturedZero :
    Filter.Tendsto (fun α : ℂˣ => (α : ℂ)) puncturedZeroFilter (nhds 0) :=
  (tendsto_comap : Filter.Tendsto (fun α : ℂˣ => (α : ℂ)) puncturedZeroFilter
    (nhdsWithin 0 {(0 : ℂ)}ᶜ)).mono_right nhdsWithin_le_nhds

lemma tendsto_zpow_pos_puncturedZero {k : ℤ} (hk : 0 < k) :
    Filter.Tendsto (fun α : ℂˣ => ((α ^ k : ℂˣ) : ℂ)) puncturedZeroFilter (nhds 0) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
  have h1 : Filter.Tendsto (fun α : ℂˣ => (α : ℂ) ^ (n + 1)) puncturedZeroFilter (nhds 0) := by
    simpa [zero_pow (Nat.succ_ne_zero n)] using
      (Filter.Tendsto.pow tendsto_coe_puncturedZero (n + 1))
  exact h1.congr fun α => by rw [zpow_natCast, Units.val_pow_eq_pow_val]

lemma mem_projClosure_of_curve {N : ℕ} {S : Set (ProjSpace N)} {p : ProjSpace N}
    {w : Fin (N + 1) → ℂ} (hw : w ≠ 0) (hp : Projectivization.mk ℂ w hw = p)
    (γ : ℂˣ → (Fin (N + 1) → ℂ))
    (hγ0 : ∀ α : ℂˣ, γ α ≠ 0)
    (hγS : ∀ α : ℂˣ, Projectivization.mk ℂ (γ α) (hγ0 α) ∈ S)
    (hlim : Filter.Tendsto γ puncturedZeroFilter (nhds w)) :
    p ∈ projClosure S := by
  have : puncturedZeroFilter.NeBot := puncturedZeroFilter_neBot
  rw [projClosure, ← hp]
  have ht : Filter.Tendsto (projMkMap N ∘ fun α => ⟨γ α, hγ0 α⟩)
      puncturedZeroFilter (nhds (projMkMap N ⟨w, hw⟩)) :=
    ((continuous_projMkMap N).tendsto ⟨w, hw⟩).comp (tendsto_subtype_rng.mpr hlim)
  exact mem_closure_of_tendsto ht (Eventually.of_forall hγS)

/-! ### Section 2: The odd symplectic Grassmannian `IG(2, 5) ⊆ ℙ^9(ℂ)` -/

/- Coordinate indexing of `Fin 10`:
   `0:(1,2), 1:(1,3), 2:(1,4), 3:(2,3), 4:(3,4), 5:(2,5), 6:(3,5), 7:(4,5), 8:(1,5), 9:(2,4)`. -/

noncomputable def igPoly : Fin 6 → MvPolynomial (Fin 10) ℂ
  | 0 => X 0 * X 4 - X 1 * X 9 + X 2 * X 3
  | 1 => X 0 * X 6 - X 1 * X 5 + X 8 * X 3
  | 2 => X 0 * X 7 - X 2 * X 5 + X 8 * X 9
  | 3 => X 1 * X 7 - X 2 * X 6 + X 8 * X 4
  | 4 => X 3 * X 7 - X 9 * X 6 + X 5 * X 4
  | 5 => X 8 + X 9

lemma igPoly_isHomogeneous (a : Fin 6) : ∃ k : ℕ, (igPoly a).IsHomogeneous k := by
  have h2 : ∀ i j : Fin 10, (X i * X j : MvPolynomial (Fin 10) ℂ).IsHomogeneous 2 :=
    fun i j => (isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ j)
  fin_cases a
  · exact ⟨2, ((h2 0 4).sub (h2 1 9)).add (h2 2 3)⟩
  · exact ⟨2, ((h2 0 6).sub (h2 1 5)).add (h2 8 3)⟩
  · exact ⟨2, ((h2 0 7).sub (h2 2 5)).add (h2 8 9)⟩
  · exact ⟨2, ((h2 1 7).sub (h2 2 6)).add (h2 8 4)⟩
  · exact ⟨2, ((h2 3 7).sub (h2 9 6)).add (h2 5 4)⟩
  · exact ⟨1, (isHomogeneous_X ℂ 8).add (isHomogeneous_X ℂ 9)⟩

def IG25 : Set (ProjSpace 9) :=
  homogZeroLocus (Set.range igPoly)

lemma isProjZariskiClosed_IG25 : IsProjZariskiClosed IG25 :=
  ⟨Set.range igPoly, by rintro _ ⟨a, rfl⟩; exact igPoly_isHomogeneous a, rfl⟩

lemma isClosed_IG25 : IsClosed IG25 :=
  isClosed_of_isProjZariskiClosed isProjZariskiClosed_IG25

def InIGVec (v : Fin 10 → ℂ) : Prop :=
  v 0 * v 4 - v 1 * v 9 + v 2 * v 3 = 0 ∧
  v 0 * v 6 - v 1 * v 5 + v 8 * v 3 = 0 ∧
  v 0 * v 7 - v 2 * v 5 + v 8 * v 9 = 0 ∧
  v 1 * v 7 - v 2 * v 6 + v 8 * v 4 = 0 ∧
  v 3 * v 7 - v 9 * v 6 + v 5 * v 4 = 0 ∧
  v 8 + v 9 = 0

lemma mem_IG25_mk {v : Fin 10 → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ IG25 ↔ InIGVec v := by
  have hhom : ∀ f ∈ Set.range igPoly, ∃ k : ℕ, f.IsHomogeneous k := by
    rintro _ ⟨a, rfl⟩; exact igPoly_isHomogeneous a
  rw [IG25, mem_homogZeroLocus_mk hhom]
  rw [Set.forall_mem_range]
  refine ⟨fun h => ⟨by simpa [igPoly] using h 0, by simpa [igPoly] using h 1,
    by simpa [igPoly] using h 2, by simpa [igPoly] using h 3,
    by simpa [igPoly] using h 4, by simpa [igPoly] using h 5⟩,
    fun ⟨h0, h1, h2, h3, h4, h5⟩ a => ?_⟩
  fin_cases a <;> simpa [igPoly]

lemma stdPt_mem_IG25 (a : Fin 8) : stdPt (Fin.castLE (by omega) a) ∈ IG25 := by
  rw [stdPt, chartToProj, mem_IG25_mk]
  fin_cases a <;> simp [InIGVec, chartVec_zero_apply]

lemma v89_eq_zero_of_low {v : Fin 10 → ℂ} (hv : InIGVec v)
    (h0 : v 0 = 0) (h2 : v 2 = 0) : v 8 = 0 ∧ v 9 = 0 := by
  rcases hv with ⟨_, _, hE2, _, _, hE5⟩
  have h9 : v 9 = -v 8 := eq_neg_of_add_eq_zero_right hE5
  rw [h0, h2, h9] at hE2
  have h8sq : v 8 * v 8 = 0 := by linear_combination -hE2
  have h8 : v 8 = 0 := mul_self_eq_zero.mp h8sq
  exact ⟨h8, by rw [h9, h8, neg_zero]⟩

/- Restriction of a polynomial on `Fin 10` to the `i`-th standard affine chart `Fin 9`. -/
noncomputable def restrictChartPoly (i : Fin 10) (P : MvPolynomial (Fin 10) ℂ) :
    MvPolynomial (Fin 9) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C (Fin.insertNth (α := fun _ => MvPolynomial (Fin 9) ℂ) i (1 : MvPolynomial (Fin 9) ℂ) X) P

lemma eval_restrictChartPoly (i : Fin 10) (P : MvPolynomial (Fin 10) ℂ) (z : Fin 9 → ℂ) :
    eval z (restrictChartPoly i P) = eval (chartVec i z) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [restrictChartPoly]
  | add p q hp hq => simp only [restrictChartPoly, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p j hp =>
    simp only [restrictChartPoly, eval₂_mul, eval₂_X, map_mul, eval_X] at hp ⊢
    rw [hp]; congr 1
    by_cases hj : j = i
    · subst hj; simp [chartVec]
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj; simp [chartVec]

lemma pderiv_restrictChartPoly (i : Fin 10) (P : MvPolynomial (Fin 10) ℂ)
    (r : Fin 9) (z : Fin 9 → ℂ) :
    eval z (MvPolynomial.pderiv r (restrictChartPoly i P)) =
      eval (chartVec i z) (MvPolynomial.pderiv (i.succAbove r) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [restrictChartPoly]
  | add p q hp hq =>
    simp only [restrictChartPoly, eval₂_add, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    have hmul : restrictChartPoly i (p * X j) =
        restrictChartPoly i p *
          Fin.insertNth (α := fun _ => MvPolynomial (Fin 9) ℂ) i 1 X j := by
      simp [restrictChartPoly]
    rw [hmul, Derivation.leibniz, Derivation.leibniz]
    simp only [map_add, smul_eq_mul, map_mul, eval_restrictChartPoly, eval_X]
    rw [hp]
    have hxj : eval z (Fin.insertNth (α := fun _ => MvPolynomial (Fin 9) ℂ) i 1 X j) =
        chartVec i z j := by
      by_cases hj : j = i
      · subst hj; simp [chartVec]
      · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hj; simp [chartVec]
    have hdj : eval z (MvPolynomial.pderiv r
        (Fin.insertNth (α := fun _ => MvPolynomial (Fin 9) ℂ) i 1 X j)) =
        eval (chartVec i z) (MvPolynomial.pderiv (i.succAbove r) (X j)) := by
      by_cases hj : j = i
      · subst hj
        have hne : j ≠ j.succAbove r := (Fin.succAbove_ne j r).symm
        rw [Fin.insertNth_apply_same (α := fun _ => MvPolynomial (Fin 9) ℂ),
          Derivation.map_one_eq_zero, MvPolynomial.pderiv_X_of_ne hne, map_zero, map_zero]
      · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Fin.insertNth_apply_succAbove (α := fun _ => MvPolynomial (Fin 9) ℂ)]
        by_cases hsr : s = r
        · subst hsr; simp
        · have hne : i.succAbove s ≠ i.succAbove r :=
            fun h => hsr (Fin.succAbove_right_injective h)
          rw [MvPolynomial.pderiv_X_of_ne hsr, MvPolynomial.pderiv_X_of_ne hne, map_zero, map_zero]
    rw [hxj, hdj]

def chartEqIdx : Fin 9 → Fin 4 → Fin 6
  | 0 => ![0, 1, 2, 5]
  | 1 => ![0, 1, 3, 5]
  | 2 => ![0, 2, 3, 5]
  | 3 => ![0, 1, 4, 5]
  | 4 => ![0, 3, 4, 5]
  | 5 => ![1, 2, 4, 5]
  | 6 => ![1, 3, 4, 5]
  | 7 => ![2, 3, 4, 5]
  | 8 => ![1, 2, 3, 5]

noncomputable def chartPolys (c : Fin 9) : Fin 4 → MvPolynomial (Fin 9) ℂ :=
  fun a => restrictChartPoly (Fin.castLE (by omega) c) (igPoly (chartEqIdx c a))

lemma chartPolys_iff_mem_IG25 (c : Fin 9) (z : Fin 9 → ℂ) :
    chartToProj (Fin.castLE (by omega) c) z ∈ IG25 ↔
      ∀ a : Fin 4, eval z (chartPolys c a) = 0 := by
  let i : Fin 10 := Fin.castLE (by omega) c
  let v : Fin 10 → ℂ := chartVec i z
  have hvi : v i = 1 := Fin.insertNth_apply_same (α := fun _ => ℂ) i (1 : ℂ) z
  rw [chartToProj, mem_IG25_mk]
  refine ⟨fun h a => ?_, fun h => ?_⟩
  · rw [chartPolys, eval_restrictChartPoly]
    rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
    fin_cases c <;> fin_cases a <;>
      simpa [chartEqIdx, igPoly, i, v]
  · have hE : ∀ a : Fin 4, eval v (igPoly (chartEqIdx c a)) = 0 := by
      intro a; simpa [chartPolys, eval_restrictChartPoly, i, v] using h a
    have h0 := hE 0; have h1 := hE 1; have h2 := hE 2; have h3 := hE 3
    fin_cases c
    · simp only [chartEqIdx, igPoly, map_add, map_sub, map_mul, eval_X, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      have hv0 : v 0 = 1 := hvi
      refine ⟨h0, h1, h2, ?_, ?_, h3⟩
      · rw [← one_mul (v 1 * v 7 - v 2 * v 6 + v 8 * v 4), ← hv0]; linear_combination v 1 * h2 - v 2 * h1 + v 8 * h0
      · rw [← one_mul (v 3 * v 7 - v 9 * v 6 + v 5 * v 4), ← hv0]; linear_combination v 3 * h2 - v 9 * h1 + v 5 * h0
    · simp only [chartEqIdx, igPoly, map_add, map_sub, map_mul, eval_X, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      have hv1 : v 1 = 1 := hvi
      refine ⟨h0, h1, ?_, h2, ?_, h3⟩
      · rw [← one_mul (v 0 * v 7 - v 2 * v 5 + v 8 * v 9), ← hv1]; linear_combination v 0 * h2 + v 2 * h1 - v 8 * h0
      · rw [← one_mul (v 3 * v 7 - v 9 * v 6 + v 5 * v 4), ← hv1]; linear_combination v 3 * h2 - v 4 * h1 + v 6 * h0
    · simp only [chartEqIdx, igPoly, map_add, map_sub, map_mul, eval_X, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      have hv2 : v 2 = 1 := hvi
      refine ⟨h0, ?_, h1, h2, ?_, h3⟩
      · rw [← one_mul (v 0 * v 6 - v 1 * v 5 + v 8 * v 3), ← hv2]; linear_combination v 1 * h1 - v 0 * h2 + v 8 * h0
      · rw [← one_mul (v 3 * v 7 - v 9 * v 6 + v 5 * v 4), ← hv2]; linear_combination v 7 * h0 - v 4 * h1 + v 9 * h2
    · simp only [chartEqIdx, igPoly, map_add, map_sub, map_mul, eval_X, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      have hv3 : v 3 = 1 := hvi
      refine ⟨h0, h1, ?_, ?_, h2, h3⟩
      · rw [← one_mul (v 0 * v 7 - v 2 * v 5 + v 8 * v 9), ← hv3]; linear_combination v 0 * h2 + v 9 * h1 - v 5 * h0
      · rw [← one_mul (v 1 * v 7 - v 2 * v 6 + v 8 * v 4), ← hv3]; linear_combination v 1 * h2 + v 4 * h1 - v 6 * h0
    · simp only [chartEqIdx, igPoly, map_add, map_sub, map_mul, eval_X, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      have hv4 : v 4 = 1 := hvi
      refine ⟨h0, ?_, ?_, h1, h2, h3⟩
      · rw [← one_mul (v 0 * v 6 - v 1 * v 5 + v 8 * v 3), ← hv4]; linear_combination v 3 * h1 - v 1 * h2 + v 6 * h0
      · rw [← one_mul (v 0 * v 7 - v 2 * v 5 + v 8 * v 9), ← hv4]; linear_combination v 7 * h0 + v 9 * h1 - v 2 * h2
    · simp only [chartEqIdx, igPoly, map_add, map_sub, map_mul, eval_X, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      have hv5 : v 5 = 1 := hvi
      refine ⟨?_, h0, h1, ?_, h2, h3⟩
      · rw [← one_mul (v 0 * v 4 - v 1 * v 9 + v 2 * v 3), ← hv5]; linear_combination v 0 * h2 + v 9 * h0 - v 3 * h1
      · rw [← one_mul (v 1 * v 7 - v 2 * v 6 + v 8 * v 4), ← hv5]; linear_combination v 6 * h1 + v 8 * h2 - v 7 * h0
    · simp only [chartEqIdx, igPoly, map_add, map_sub, map_mul, eval_X, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      have hv6 : v 6 = 1 := hvi
      refine ⟨?_, h0, ?_, h1, h2, h3⟩
      · rw [← one_mul (v 0 * v 4 - v 1 * v 9 + v 2 * v 3), ← hv6]; linear_combination v 1 * h2 + v 4 * h0 - v 3 * h1
      · rw [← one_mul (v 0 * v 7 - v 2 * v 5 + v 8 * v 9), ← hv6]; linear_combination v 7 * h0 + v 5 * h1 - v 8 * h2
    · simp only [chartEqIdx, igPoly, map_add, map_sub, map_mul, eval_X, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      have hv7 : v 7 = 1 := hvi
      refine ⟨?_, ?_, h0, h1, h2, h3⟩
      · rw [← one_mul (v 0 * v 4 - v 1 * v 9 + v 2 * v 3), ← hv7]; linear_combination v 2 * h2 + v 4 * h0 - v 9 * h1
      · rw [← one_mul (v 0 * v 6 - v 1 * v 5 + v 8 * v 3), ← hv7]; linear_combination v 6 * h0 + v 8 * h2 - v 5 * h1
    · simp only [chartEqIdx, igPoly, map_add, map_sub, map_mul, eval_X, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      have hv8 : v 8 = 1 := hvi
      refine ⟨?_, h0, h1, h2, ?_, h3⟩
      · rw [← one_mul (v 0 * v 4 - v 1 * v 9 + v 2 * v 3), ← hv8]; linear_combination v 0 * h2 + v 2 * h0 - v 1 * h1
      · rw [← one_mul (v 3 * v 7 - v 9 * v 6 + v 5 * v 4), ← hv8]; linear_combination v 7 * h0 + v 5 * h2 - v 6 * h1

lemma fullJacobian_apply (v w : Fin 10 → ℂ) (b : Fin 6) :
    (∑ j : Fin 10, eval v (MvPolynomial.pderiv j (igPoly b)) * w j) =
      match b with
      | 0 => v 4 * w 0 + v 0 * w 4 - v 9 * w 1 - v 1 * w 9 + v 3 * w 2 + v 2 * w 3
      | 1 => v 6 * w 0 + v 0 * w 6 - v 5 * w 1 - v 1 * w 5 + v 3 * w 8 + v 8 * w 3
      | 2 => v 7 * w 0 + v 0 * w 7 - v 5 * w 2 - v 2 * w 5 + v 9 * w 8 + v 8 * w 9
      | 3 => v 7 * w 1 + v 1 * w 7 - v 6 * w 2 - v 2 * w 6 + v 4 * w 8 + v 8 * w 4
      | 4 => v 7 * w 3 + v 3 * w 7 - v 6 * w 9 - v 9 * w 6 + v 4 * w 5 + v 5 * w 4
      | 5 => w 8 + w 9 := by
  have dx : ∀ (j k : Fin 10), eval v (MvPolynomial.pderiv j (X k)) = if k = j then 1 else 0 := by
    intro j k
    by_cases h : k = j
    · subst h; simp
    · rw [MvPolynomial.pderiv_X_of_ne h, map_zero, if_neg h]
  have sum_dx : ∀ k : Fin 10,
      (∑ j : Fin 10, eval v (MvPolynomial.pderiv j (X k)) * w j) = w k := by
    intro k; simp_rw [dx, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; exact if_neg hjk.symm
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have sum_dmul : ∀ a c : Fin 10,
      (∑ j : Fin 10, eval v (MvPolynomial.pderiv j (X a * X c)) * w j) =
        v a * w c + v c * w a := by
    intro a c
    have hstep : ∀ j : Fin 10,
        eval v (MvPolynomial.pderiv j (X a * X c)) * w j =
          v a * (eval v (MvPolynomial.pderiv j (X c)) * w j) +
          v c * (eval v (MvPolynomial.pderiv j (X a)) * w j) := fun j => by
      rw [Derivation.leibniz]; simp only [map_add, smul_eq_mul, map_mul, eval_X]; ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, sum_dx]
  fin_cases b
  · simp only [igPoly, map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, sum_dmul]; ring
  · simp only [igPoly, map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, sum_dmul]; ring
  · simp only [igPoly, map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, sum_dmul]; ring
  · simp only [igPoly, map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, sum_dmul]; ring
  · simp only [igPoly, map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, sum_dmul]; ring
  · simp only [igPoly, map_add, add_mul, Finset.sum_add_distrib, sum_dx]

lemma polyJacobian_chartPolys_apply (c : Fin 9) (z dz : Fin 9 → ℂ) (a : Fin 4) :
    polyJacobian (chartPolys c) z dz a =
      ∑ j : Fin 10, eval (chartVec (Fin.castLE (by omega) c) z)
        (MvPolynomial.pderiv j (igPoly (chartEqIdx c a))) *
        (Fin.insertNth (α := fun _ => ℂ) (Fin.castLE (by omega) c) (0 : ℂ) dz j) := by
  let i : Fin 10 := Fin.castLE (by omega) c
  change (∑ r : Fin 9, eval z (MvPolynomial.pderiv r (chartPolys c a)) * dz r) = _
  simp only [chartPolys, pderiv_restrictChartPoly]
  symm
  rw [i.sum_univ_succAbove]
  simp [i]

lemma surjective_polyJacobian_chartPolys (c : Fin 9) (z : Fin 9 → ℂ)
    (hz : chartToProj (Fin.castLE (by omega) c) z ∈ IG25) :
    Function.Surjective (polyJacobian (chartPolys c) z) := by
  intro y
  let i : Fin 10 := Fin.castLE (by omega) c
  let v : Fin 10 → ℂ := chartVec i z
  have hvi : v i = 1 := Fin.insertNth_apply_same (α := fun _ => ℂ) i (1 : ℂ) z
  suffices ∃ w : Fin 10 → ℂ, w i = 0 ∧
      ∀ a : Fin 4, (∑ j : Fin 10, eval v (MvPolynomial.pderiv j (igPoly (chartEqIdx c a))) * w j) =
        y a by
    obtain ⟨w, hwi, hw⟩ := this
    refine ⟨fun r => w (i.succAbove r), funext fun a => ?_⟩
    rw [polyJacobian_chartPolys_apply]
    have hweq : Fin.insertNth (α := fun _ => ℂ) i (0 : ℂ) (fun r => w (i.succAbove r)) = w := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hwi]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj; simp
    rw [hweq]
    exact hw a
  have hIG : InIGVec v := (mem_IG25_mk (chartVec_ne_zero i z)).mp hz
  have mkVec : ∀ (w : Fin 10 → ℂ), w i = 0 →
      (∀ a : Fin 4,
        (match chartEqIdx c a with
        | 0 => v 4 * w 0 + v 0 * w 4 - v 9 * w 1 - v 1 * w 9 + v 3 * w 2 + v 2 * w 3
        | 1 => v 6 * w 0 + v 0 * w 6 - v 5 * w 1 - v 1 * w 5 + v 3 * w 8 + v 8 * w 3
        | 2 => v 7 * w 0 + v 0 * w 7 - v 5 * w 2 - v 2 * w 5 + v 9 * w 8 + v 8 * w 9
        | 3 => v 7 * w 1 + v 1 * w 7 - v 6 * w 2 - v 2 * w 6 + v 4 * w 8 + v 8 * w 4
        | 4 => v 7 * w 3 + v 3 * w 7 - v 6 * w 9 - v 9 * w 6 + v 4 * w 5 + v 5 * w 4
        | 5 => w 8 + w 9) = y a) →
      w i = 0 ∧ ∀ a : Fin 4,
        (∑ j : Fin 10, eval v (MvPolynomial.pderiv j (igPoly (chartEqIdx c a))) * w j) = y a :=
    fun w h1 h2 => ⟨h1, fun a => (fullJacobian_apply v w (chartEqIdx c a)).trans (h2 a)⟩
  fin_cases c
  · have hv : v 0 = 1 := hvi
    refine ⟨![0, 0, 0, 0, y 0, 0, y 1 - v 3 * y 3, y 2 - v 9 * y 3, y 3, 0],
      mkVec _ rfl fun a => ?_⟩
    fin_cases a <;> simp [chartEqIdx, hv]
  · have hv : v 1 = 1 := hvi
    refine ⟨![0, 0, 0, 0, 0, -y 1 + v 3 * (y 3 + y 0), 0, y 2 - v 4 * (y 3 + y 0),
        y 3 + y 0, -y 0], mkVec _ rfl fun a => ?_⟩
    fin_cases a <;> simp [chartEqIdx, hv]
  · have hv : v 2 = 1 := hvi
    refine ⟨![0, 0, 0, y 0, 0, -y 1 + v 9 * y 3, -y 2 + v 4 * y 3, 0, y 3, 0],
      mkVec _ rfl fun a => ?_⟩
    fin_cases a <;> simp [chartEqIdx, hv]
  · have hv : v 3 = 1 := hvi
    refine ⟨![0, 0, y 0 + v 1 * (y 3 - y 1), 0, 0, 0, 0, y 2 + v 6 * (y 3 - y 1),
        y 1, y 3 - y 1], mkVec _ rfl fun a => ?_⟩
    fin_cases a <;> simp [chartEqIdx, hv]
  · have hv : v 4 = 1 := hvi
    refine ⟨![y 0 + v 1 * (y 3 - y 1), 0, 0, 0, 0, y 2 + v 6 * (y 3 - y 1), 0, 0, y 1, y 3 - y 1],
      mkVec _ rfl fun a => ?_⟩
    fin_cases a <;> simp [chartEqIdx, hv]
  · have hv : v 5 = 1 := hvi
    refine ⟨![0, -y 0 + v 3 * y 3, -y 1 + v 9 * y 3, 0, y 2, 0, 0, 0, y 3, 0],
      mkVec _ rfl fun a => ?_⟩
    fin_cases a <;> simp [chartEqIdx, hv]
  · have hv : v 6 = 1 := hvi
    refine ⟨![y 0 - v 3 * (y 3 + y 2), 0, -y 1 + v 4 * (y 3 + y 2), 0, 0, 0, 0, 0,
        y 3 + y 2, -y 2], mkVec _ rfl fun a => ?_⟩
    fin_cases a <;> simp [chartEqIdx, hv]
  · have hv : v 7 = 1 := hvi
    refine ⟨![y 0 - v 9 * y 3, y 1 - v 4 * y 3, 0, y 2, 0, 0, 0, 0, y 3, 0],
      mkVec _ rfl fun a => ?_⟩
    fin_cases a <;> simp [chartEqIdx, hv]
  · have hv : v 8 = 1 := hvi
    rcases hIG with ⟨_, _, hE2, _, _, hE5⟩
    have hv9 : v 9 = -1 := by rw [hv] at hE5; linear_combination hE5
    have hdet : v 0 * v 7 - v 2 * v 5 = 1 := by rw [hv, hv9] at hE2; linear_combination hE2
    by_cases hv7 : v 7 ≠ 0
    · let t0 : ℂ := (y 1 - y 3) / v 7
      refine ⟨![t0, 0, 0, y 0 - v 6 * t0, y 2, 0, 0, 0, 0, y 3],
        mkVec _ rfl fun a => ?_⟩
      fin_cases a <;> simp [chartEqIdx, hv, t0, mul_div_cancel₀ _ hv7]
    · push Not at hv7
      have hv5 : v 5 ≠ 0 := by
        intro hv5; rw [hv7, hv5] at hdet; norm_num at hdet
      let t2 : ℂ := -(y 1 - y 3) / v 5
      refine ⟨![0, 0, t2, y 0, y 2 + v 6 * t2, 0, 0, 0, 0, y 3],
        mkVec _ rfl fun a => ?_⟩
      fin_cases a <;> simp [chartEqIdx, hv, t2, mul_div_cancel₀ _ hv5]

/-! ### Section 3: Algebraic torus action, fixed points, contracting cocharacters, 1-dim orbits -/

def igWt : Fin 10 → Fin 3 → ℤ
  | 0 => ![1, 1, 0]
  | 1 => ![1, 0, 1]
  | 2 => ![1, -1, 0]
  | 3 => ![0, 1, 1]
  | 4 => ![0, -1, 1]
  | 5 => ![-1, 1, 0]
  | 6 => ![-1, 0, 1]
  | 7 => ![-1, -1, 0]
  | 8 => ![0, 0, 0]
  | 9 => ![0, 0, 0]

def charEval (w : Fin 3 → ℤ) (t : AlgTorus 3) : ℂˣ :=
  ∏ k : Fin 3, (t k) ^ w k

lemma charEval_one (w : Fin 3 → ℤ) : charEval w 1 = 1 := by
  simp [charEval]

lemma charEval_mul (w : Fin 3 → ℤ) (s t : AlgTorus 3) :
    charEval w (s * t) = charEval w s * charEval w t := by
  simp only [charEval, Pi.mul_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => mul_zpow (s k) (t k) (w k)

noncomputable def scaleLin (t : AlgTorus 3) : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 10 → ℂ) where
  toFun v j := (charEval (igWt j) t : ℂ) * v j
  map_add' u v := funext fun j => mul_add _ (u j) (v j)
  map_smul' c v := funext fun j => by simp [mul_left_comm]

lemma scaleLin_injective (t : AlgTorus 3) : Function.Injective (scaleLin t) := by
  intro u v h
  ext j
  exact mul_left_cancel₀ (charEval (igWt j) t).ne_zero (congr_fun h j)

noncomputable def igAct (t : AlgTorus 3) : ProjSpace 9 → ProjSpace 9 :=
  Projectivization.map (scaleLin t) (scaleLin_injective t)

lemma igAct_mk (t : AlgTorus 3) {v : Fin 10 → ℂ} (hv : v ≠ 0) :
    igAct t (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (scaleLin t v)
        (fun h => hv (scaleLin_injective t (h.trans (map_zero _).symm))) :=
  Projectivization.map_mk (scaleLin t) (scaleLin_injective t) v hv

lemma igAct_mem_IG25 (t : AlgTorus 3) {p : ProjSpace 9} (hp : p ∈ IG25) :
    igAct t p ∈ IG25 := by
  induction p using Projectivization.ind with | h v hv =>
  rw [igAct_mk, mem_IG25_mk]
  rcases (mem_IG25_mk hv).mp hp with ⟨h0, h1, h2, h3, h4, h5⟩
  have cE : ∀ j : Fin 10, (scaleLin t v) j =
      ((t 0 ^ igWt j 0 : ℂˣ) : ℂ) * ((t 1 ^ igWt j 1 : ℂˣ) : ℂ) *
      ((t 2 ^ igWt j 2 : ℂˣ) : ℂ) * v j := by
    intro j
    simp [scaleLin, charEval, Fin.prod_univ_three, mul_assoc]
  have u0 : ((t 0 : ℂ) * ((t 0)⁻¹ : ℂˣ)) = 1 := by exact_mod_cast Units.mul_inv (t 0)
  have u1 : ((t 1 : ℂ) * ((t 1)⁻¹ : ℂˣ)) = 1 := by exact_mod_cast Units.mul_inv (t 1)
  have inv_eq : ∀ u : ℂˣ, ((u ^ (-1 : ℤ) : ℂˣ) : ℂ) = ((u⁻¹ : ℂˣ) : ℂ) := fun _ => by simp
  simp only [InIGVec, cE, igWt, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zpow_one, zpow_zero, Units.val_one, inv_eq]
  have f0 : ((t 0 : ℂ) * ((t 0)⁻¹ : ℂˣ)) = 1 := u0
  have f1 : ((t 1 : ℂ) * ((t 1)⁻¹ : ℂˣ)) = 1 := u1
  refine ⟨?_, ?_, ?_, ?_, ?_, by linear_combination h5⟩
  · trans (t 0 : ℂ) * (t 2 : ℂ) * (v 0 * v 4 * ((t 1 : ℂ) * ((t 1)⁻¹ : ℂˣ)) -
        v 1 * v 9 + v 2 * v 3 * ((t 1 : ℂ) * ((t 1)⁻¹ : ℂˣ)))
    · ring
    · rw [f1, mul_one, mul_one, h0, mul_zero]
  · trans (t 2 : ℂ) * (v 0 * v 6 * ((t 0 : ℂ) * ((t 0)⁻¹ : ℂˣ)) * ((t 1 : ℂ) * 1) -
        v 1 * v 5 * ((t 0 : ℂ) * ((t 0)⁻¹ : ℂˣ)) * (t 1 : ℂ) + v 8 * v 3 * (t 1 : ℂ))
    · ring
    · rw [f0]; linear_combination (t 1 : ℂ) * (t 2 : ℂ) * h1
  · trans v 0 * v 7 * ((t 0 : ℂ) * ((t 0)⁻¹ : ℂˣ)) * ((t 1 : ℂ) * ((t 1)⁻¹ : ℂˣ)) -
        v 2 * v 5 * ((t 0 : ℂ) * ((t 0)⁻¹ : ℂˣ)) * ((t 1 : ℂ) * ((t 1)⁻¹ : ℂˣ)) + v 8 * v 9
    · ring
    · rw [f0, f1]; linear_combination h2
  · trans (t 2 : ℂ) * ((t 1)⁻¹ : ℂˣ) * (v 1 * v 7 * ((t 0 : ℂ) * ((t 0)⁻¹ : ℂˣ)) -
        v 2 * v 6 * ((t 0 : ℂ) * ((t 0)⁻¹ : ℂˣ)) + v 8 * v 4)
    · ring
    · rw [f0]; linear_combination (t 2 : ℂ) * ((t 1)⁻¹ : ℂˣ) * h3
  · trans (t 2 : ℂ) * ((t 0)⁻¹ : ℂˣ) * (v 3 * v 7 * ((t 1 : ℂ) * ((t 1)⁻¹ : ℂˣ)) -
        v 9 * v 6 + v 5 * v 4 * ((t 1 : ℂ) * ((t 1)⁻¹ : ℂˣ)))
    · ring
    · rw [f1]; linear_combination (t 2 : ℂ) * ((t 0)⁻¹ : ℂˣ) * h4

noncomputable def factorPoly (k : Fin 3) (e : ℤ) :
    MvPolynomial ((Fin 3 ⊕ Fin 3) ⊕ Fin 9) ℂ :=
  if 0 ≤ e then X (Sum.inl (Sum.inl k)) ^ e.natAbs
  else X (Sum.inl (Sum.inr k)) ^ e.natAbs

noncomputable def charMonPoly (w : Fin 3 → ℤ) :
    MvPolynomial ((Fin 3 ⊕ Fin 3) ⊕ Fin 9) ℂ :=
  ∏ k : Fin 3, factorPoly k (w k)

lemma eval_charMonPoly (w : Fin 3 → ℤ) (t : AlgTorus 3) (z : Fin 9 → ℂ) :
    eval (torusChartAssign t z) (charMonPoly w) = (charEval w t : ℂ) := by
  have hf : ∀ k : Fin 3,
      eval (torusChartAssign t z) (factorPoly k (w k)) = ((t k ^ w k : ℂˣ) : ℂ) := fun k => by
    by_cases hk : 0 ≤ w k
    · have he : w k = ((w k).natAbs : ℤ) := (Int.natAbs_of_nonneg hk).symm
      simp only [factorPoly, if_pos hk, map_pow, eval_X, torusChartAssign, Sum.elim_inl]
      conv_rhs => rw [he, zpow_natCast, Units.val_pow_eq_pow_val]
    · push Not at hk
      have he : w k = -((w k).natAbs : ℤ) := by omega
      simp only [factorPoly, if_neg (not_le.mpr hk), map_pow, eval_X, torusChartAssign,
        Sum.elim_inl, Sum.elim_inr]
      conv_rhs => rw [he, zpow_neg, zpow_natCast]
      rw [← inv_pow]; exact (Units.val_pow_eq_pow_val ((t k)⁻¹) (w k).natAbs).symm
  rw [charMonPoly, charEval, Fin.prod_univ_three, Fin.prod_univ_three,
    map_mul, map_mul, Units.val_mul, Units.val_mul, hf 0, hf 1, hf 2]

lemma isRegularTorusAction_IG25 : IsRegularTorusAction IG25 igAct := by
  refine ⟨?_, ?_, fun t x hx => igAct_mem_IG25 t hx, ?_⟩
  · intro x _
    induction x using Projectivization.ind with | h v hv =>
    rw [igAct_mk]
    congr 1; ext j; simp [scaleLin, charEval_one]
  · intro s t x _
    induction x using Projectivization.ind with | h v hv =>
    rw [igAct_mk, igAct_mk, igAct_mk]
    congr 1; ext j; simp [scaleLin, charEval_mul, mul_assoc]
  · intro t₀ x₀ hx₀
    induction x₀ using Projectivization.ind with | h v hv =>
    obtain ⟨i, hvi⟩ : ∃ i : Fin 10, v i ≠ 0 := Function.ne_iff.mp hv
    let z₀ : Fin 9 → ℂ := fun r => v (i.succAbove r) / v i
    refine ⟨i, i, z₀,
      fun r => charMonPoly (igWt (i.succAbove r)) * X (Sum.inr r),
      charMonPoly (igWt i),
      (eq_chartToProj_of_ne_zero hv hvi).symm, ?_, ?_⟩
    · rw [eval_charMonPoly]; exact (charEval (igWt i) t₀).ne_zero
    · intro t z _ _
      have hnum : ∀ r : Fin 9,
          eval (torusChartAssign t z) (charMonPoly (igWt (i.succAbove r)) * X (Sum.inr r)) /
            eval (torusChartAssign t z) (charMonPoly (igWt i)) =
          ((charEval (igWt (i.succAbove r)) t : ℂ) * z r) / (charEval (igWt i) t : ℂ) := fun r => by
        rw [map_mul, eval_charMonPoly, eval_charMonPoly, eval_X]; rfl
      simp_rw [hnum]
      rw [chartToProj, igAct_mk]
      have hsi : scaleLin t (chartVec i z) i ≠ 0 := by
        simp [scaleLin, chartVec, (charEval (igWt i) t).ne_zero]
      rw [eq_chartToProj_of_ne_zero _ hsi]
      congr 1; ext r
      simp only [scaleLin, LinearMap.coe_mk, AddHom.coe_mk, chartVec,
        Fin.insertNth_apply_same (α := fun _ => ℂ),
        Fin.insertNth_apply_succAbove (α := fun _ => ℂ), mul_one]

def fixedPtSet : Set (ProjSpace 9) :=
  Set.range fun a : Fin 8 => stdPt (Fin.castLE (by omega) a)

lemma torusFixedPoints_eq : torusFixedPoints IG25 igAct = fixedPtSet := by
  ext p
  simp only [torusFixedPoints, fixedPtSet, Set.mem_range]
  refine ⟨fun ⟨hp, hfix⟩ => ?_, fun ⟨a, ha⟩ => ?_⟩
  · induction p using Projectivization.ind with | h v hv =>
    have hIG : InIGVec v := (mem_IG25_mk hv).mp hp
    by_cases hex : ∃ a : Fin 8, v (Fin.castLE (by omega) a) ≠ 0
    · obtain ⟨a, hva⟩ := hex
      let ia : Fin 10 := Fin.castLE (by omega) a
      refine ⟨a, ?_⟩
      have hzero : ∀ j : Fin 10, j ≠ ia → v j = 0 := by
        intro j hja
        by_contra hvj
        have hweq : ∀ k : Fin 3, igWt j k = igWt ia k := by
          intro k
          let u2 : ℂˣ := Units.mk0 2 (by norm_num)
          let tk : AlgTorus 3 := Function.update 1 k u2
          have htk := hfix tk
          rw [igAct_mk, mk_eq_mk_iff_unit] at htk
          obtain ⟨c, hc⟩ := htk
          have hca := congr_fun hc ia
          have hcj := congr_fun hc j
          have heval : ∀ m : Fin 10, (charEval (igWt m) tk : ℂ) = (2 : ℂ) ^ igWt m k := by
            intro m
            simp only [charEval, tk]
            rw [Finset.prod_eq_single k]
            · simp [u2]
            · intro b _ hbk; simp [Function.update_of_ne hbk]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          change v ia = (c : ℂ) * ((charEval (igWt ia) tk : ℂ) * v ia) at hca
          change v j = (c : ℂ) * ((charEval (igWt j) tk : ℂ) * v j) at hcj
          rw [heval ia] at hca
          rw [heval j] at hcj
          have h1 : (c : ℂ) * (2 : ℂ) ^ igWt ia k = 1 :=
            mul_right_cancel₀ hva (by linear_combination -hca)
          have h2 : (c : ℂ) * (2 : ℂ) ^ igWt j k = 1 :=
            mul_right_cancel₀ hvj (by linear_combination -hcj)
          have hpow : (2 : ℂ) ^ igWt j k = (2 : ℂ) ^ igWt ia k :=
            mul_left_cancel₀ c.ne_zero (h2.trans h1.symm)
          have hpowR : (2 : ℝ) ^ igWt j k = (2 : ℝ) ^ igWt ia k :=
            Complex.ofReal_injective (by simpa using hpow)
          exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpowR
        have : igWt j = igWt ia := funext hweq
        exact hja (by change j = Fin.castLE _ a; fin_cases a <;> fin_cases j <;> simp [igWt, ia] at this ⊢)
      rw [eq_chartToProj_of_ne_zero hv hva]; apply congr_arg (chartToProj ia); ext r
      rw [hzero (ia.succAbove r) (Fin.succAbove_ne ia r), zero_div, Pi.zero_apply]
    · push Not at hex
      have h0 : v 0 = 0 := hex 0
      have h2 : v 2 = 0 := hex 2
      obtain ⟨h8, h9⟩ := v89_eq_zero_of_low hIG h0 h2
      refine absurd (funext fun j => ?_) hv
      fin_cases j
      exacts [hex 0, hex 1, hex 2, hex 3, hex 4, hex 5, hex 6, hex 7, h8, h9]
  · subst ha
    let ia : Fin 10 := Fin.castLE (by omega) a
    refine ⟨stdPt_mem_IG25 a, fun t => ?_⟩
    rw [stdPt, chartToProj, igAct_mk, mk_eq_mk_iff_unit]
    refine ⟨(charEval (igWt ia) t)⁻¹, funext fun j => ?_⟩
    change chartVec ia 0 j =
      (((charEval (igWt ia) t)⁻¹ : ℂˣ) : ℂ) * ((charEval (igWt j) t : ℂ) * chartVec ia 0 j)
    by_cases hj : j = ia
    · rw [hj, ← mul_assoc]
      have : (((charEval (igWt ia) t)⁻¹ : ℂˣ) : ℂ) * (charEval (igWt ia) t : ℂ) = 1 := by
        exact_mod_cast Units.inv_mul (charEval (igWt ia) t)
      rw [this, one_mul]
    · simp [chartVec_zero_apply, hj]

def mkCochar (w : Fin 3 → ℤ) : ℂˣ →* AlgTorus 3 where
  toFun α k := α ^ w k
  map_one' := funext fun _ => one_zpow _
  map_mul' α β := funext fun k => mul_zpow α β (w k)

lemma isAlgCocharacter_mkCochar (w : Fin 3 → ℤ) : IsAlgCocharacter (mkCochar w) :=
  ⟨w, fun _ _ => rfl⟩

lemma charEval_mkCochar (u w : Fin 3 → ℤ) (α : ℂˣ) :
    charEval u (mkCochar w α) = α ^ (∑ k : Fin 3, w k * u k) := by
  simp only [charEval, mkCochar, MonoidHom.coe_mk, OneHom.coe_mk, ← zpow_mul,
    Fin.prod_univ_three, Fin.sum_univ_three, zpow_add]

lemma tendstoProj_cochar_stdPt {w : Fin 3 → ℤ} {i : Fin 10} {v : Fin 10 → ℂ} (hv : v ≠ 0)
    (hvi : v i ≠ 0)
    (hpos : ∀ j : Fin 10, j ≠ i → v j ≠ 0 →
      0 < (∑ k : Fin 3, w k * igWt j k) - (∑ k : Fin 3, w k * igWt i k)) :
    TendstoProj puncturedZeroFilter
      (fun α => igAct (mkCochar w α) (Projectivization.mk ℂ v hv)) (stdPt i) := by
  let d : Fin 10 → ℤ := fun j => (∑ k : Fin 3, w k * igWt j k) - (∑ k : Fin 3, w k * igWt i k)
  let g : ℂˣ → (Fin 9 → ℂ) := fun α r =>
    ((α ^ d (i.succAbove r) : ℂˣ) : ℂ) * (v (i.succAbove r) / v i)
  have heq : ∀ α : ℂˣ,
      igAct (mkCochar w α) (Projectivization.mk ℂ v hv) = chartToProj i (g α) := by
    intro α
    rw [igAct_mk]
    have hsi : scaleLin (mkCochar w α) v i ≠ 0 :=
      mul_ne_zero (charEval (igWt i) _).ne_zero hvi
    rw [eq_chartToProj_of_ne_zero _ hsi]
    congr 1; ext r
    simp only [scaleLin, LinearMap.coe_mk, AddHom.coe_mk, charEval_mkCochar, g, d, zpow_sub]
    rw [Units.val_mul]
    have hmul : (((α ^ ∑ k : Fin 3, w k * igWt i k : ℂˣ) : ℂ)) *
        (((α ^ ∑ k : Fin 3, w k * igWt i k)⁻¹ : ℂˣ) : ℂ) = 1 := by
      exact_mod_cast Units.mul_inv (α ^ ∑ k : Fin 3, w k * igWt i k)
    have hne : (((α ^ ∑ k : Fin 3, w k * igWt i k : ℂˣ) : ℂ)) ≠ 0 :=
      (α ^ ∑ k : Fin 3, w k * igWt i k : ℂˣ).ne_zero
    set A : ℂ := ((α ^ ∑ k : Fin 3, w k * igWt (i.succAbove r) k : ℂˣ) : ℂ)
    set B : ℂ := ((α ^ ∑ k : Fin 3, w k * igWt i k : ℂˣ) : ℂ)
    set Bi : ℂ := (((α ^ ∑ k : Fin 3, w k * igWt i k)⁻¹ : ℂˣ) : ℂ)
    have hBi : Bi = B⁻¹ := mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)
    rw [hBi]; field_simp [hne, hvi]
  have hg : Filter.Tendsto g puncturedZeroFilter (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun r => ?_
    by_cases hvr : v (i.succAbove r) = 0
    · simpa [g, hvr] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℂˣ => (0 : ℂ)) _ (nhds 0))
    · simpa [g] using
        (tendsto_zpow_pos_puncturedZero (hpos _ (Fin.succAbove_ne i r) hvr)).mul_const
          (v (i.succAbove r) / v i)
  change Filter.Tendsto _ _ _
  simp_rw [heq]
  exact ((continuous_chartToProj i).tendsto 0).comp hg

lemma hasContractingCocharacters_IG25 : HasContractingCocharacters IG25 igAct := by
  intro x hx
  rw [torusFixedPoints_eq] at hx
  obtain ⟨a, rfl⟩ := hx
  let ia : Fin 10 := Fin.castLE (by omega) a
  let w : Fin 3 → ℤ := fun k => -igWt ia k
  refine ⟨mkCochar w, IG25 \ homogZeroLocus {X ia}, isAlgCocharacter_mkCochar w,
    ⟨Set.sdiff_subset, homogZeroLocus {X ia},
      ⟨{X ia}, fun f hf => ⟨1, hf.symm ▸ isHomogeneous_X ℂ ia⟩, rfl⟩, rfl⟩,
    ⟨stdPt_mem_IG25 a, ?_⟩, ?_⟩
  · change stdPt ia ∈ coordNonzeroSet ia
    rw [stdPt, chartToProj, mem_coordNonzeroSet_mk]
    simp [chartVec]
  · intro y ⟨_, hy⟩
    induction y using Projectivization.ind with | h v hv =>
    have hvi : v ia ≠ 0 := (mem_coordNonzeroSet_mk ia hv).mp hy
    refine tendstoProj_cochar_stdPt hv hvi fun j hja _ => ?_
    fin_cases a <;> fin_cases j <;> simp [ia, w, igWt, Fin.sum_univ_three] at hja ⊢

noncomputable def wtDiffForm (i j : Fin 10) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun u := ∑ k : Fin 3, ((igWt j k - igWt i k : ℤ) : ℂ) * u k
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.mul_sum, mul_left_comm]

lemma stabLie_eq {v : Fin 10 → ℂ} (hv : v ≠ 0) {i : Fin 10} (hvi : v i ≠ 0) :
    {u : Fin 3 → ℂ | ∀ s : ℂ,
      igAct (expTorus (s • u)) (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ v hv} =
    {u : Fin 3 → ℂ | ∀ j : Fin 10, v j ≠ 0 → wtDiffForm i j u = 0} := by
  have hexp_char : ∀ (w : Fin 3 → ℤ) (u : Fin 3 → ℂ) (s : ℂ),
      (charEval w (expTorus (s • u)) : ℂ) =
        Complex.exp (s * ∑ k : Fin 3, (w k : ℂ) * u k) := by
    intro w u s
    simp only [charEval, expTorus, Fin.prod_univ_three, Units.val_mul, Fin.sum_univ_three,
      Pi.smul_apply, smul_eq_mul]
    have hz : ∀ (z : ℂ) (m : ℤ),
        ((Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z) ^ m : ℂˣ) : ℂ) =
          Complex.exp ((m : ℂ) * z) := by
      intro z m
      rw [Units.val_zpow_eq_zpow_val]
      change (Complex.exp z) ^ m = Complex.exp ((m : ℂ) * z)
      rw [← Complex.exp_int_mul, mul_comm]
    rw [hz, hz, hz, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  ext u
  simp only [Set.mem_ofPred]
  refine ⟨fun h j hvj => ?_, fun h s => ?_⟩
  · have heq : ∀ s : ℂ, Complex.exp (s * wtDiffForm i j u) = 1 := by
      intro s
      have hs := h s
      rw [igAct_mk, mk_eq_mk_iff_unit] at hs
      obtain ⟨c, hc⟩ := hs
      have hci : v i = (c : ℂ) * (Complex.exp (s * ∑ k, (igWt i k : ℂ) * u k) * v i) := by
        have h0 : v i = (c : ℂ) * ((charEval (igWt i) (expTorus (s • u)) : ℂ) * v i) :=
          congr_fun hc i
        rwa [hexp_char] at h0
      have hcj : v j = (c : ℂ) * (Complex.exp (s * ∑ k, (igWt j k : ℂ) * u k) * v j) := by
        have h0 : v j = (c : ℂ) * ((charEval (igWt j) (expTorus (s • u)) : ℂ) * v j) :=
          congr_fun hc j
        rwa [hexp_char] at h0
      have h1 : (c : ℂ) * Complex.exp (s * ∑ k, (igWt i k : ℂ) * u k) = 1 :=
        mul_right_cancel₀ hvi (by linear_combination -hci)
      have h2 : (c : ℂ) * Complex.exp (s * ∑ k, (igWt j k : ℂ) * u k) = 1 :=
        mul_right_cancel₀ hvj (by linear_combination -hcj)
      have h3 : Complex.exp (s * ∑ k, (igWt j k : ℂ) * u k) =
          Complex.exp (s * ∑ k, (igWt i k : ℂ) * u k) :=
        mul_left_cancel₀ c.ne_zero (h2.trans h1.symm)
      have hsub : s * wtDiffForm i j u =
          s * (∑ k, (igWt j k : ℂ) * u k) - s * (∑ k, (igWt i k : ℂ) * u k) := by
        simp [wtDiffForm, Fin.sum_univ_three]; ring
      rw [hsub, Complex.exp_sub, h3, div_self (Complex.exp_ne_zero _)]
    have hd1 : HasDerivAt (fun s : ℂ => Complex.exp (s * wtDiffForm i j u))
        (Complex.exp ((0 : ℂ) * wtDiffForm i j u) * (1 * wtDiffForm i j u)) 0 :=
      ((hasDerivAt_id (0 : ℂ)).mul_const (wtDiffForm i j u)).cexp
    have hd2 : HasDerivAt (fun s : ℂ => Complex.exp (s * wtDiffForm i j u)) 0 0 := by
      simpa [funext heq] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
    simpa using hd1.unique hd2
  · rw [igAct_mk, mk_eq_mk_iff_unit]
    let ci : ℂ := ∑ k, (igWt i k : ℂ) * u k
    refine ⟨Units.mk0 (Complex.exp (-s * ci)) (Complex.exp_ne_zero _), funext fun j => ?_⟩
    change v j = Complex.exp (-s * ci) * ((charEval (igWt j) (expTorus (s • u)) : ℂ) * v j)
    by_cases hvj : v j = 0
    · simp [hvj]
    · rw [hexp_char, ← mul_assoc, ← Complex.exp_add]
      have hsum : -s * ci + s * (∑ k, (igWt j k : ℂ) * u k) = s * wtDiffForm i j u := by
        simp [ci, wtDiffForm, Fin.sum_univ_three]; ring
      rw [hsum, h j hvj, mul_zero, Complex.exp_zero, one_mul]

lemma finrank_le_one_of_indep_forms {H : Submodule ℂ (Fin 3 → ℂ)}
    (f g : (Fin 3 → ℂ) →ₗ[ℂ] ℂ)
    (hf : H ≤ LinearMap.ker f) (hg : H ≤ LinearMap.ker g)
    (u₁ u₂ : Fin 3 → ℂ)
    (h11 : f u₁ ≠ 0) (h12 : g u₁ = 0) (h22 : g u₂ ≠ 0) :
    Module.finrank ℂ H ≤ 1 := by
  let L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearMap.pi ![f, g]
  have hker : H ≤ LinearMap.ker L := by
    intro x hx; ext a; fin_cases a
    · exact hf hx
    · exact hg hx
  have hsurj : Function.Surjective L := by
    intro y
    let c₂ : ℂ := y 1 / g u₂
    let c₁ : ℂ := (y 0 - c₂ * f u₂) / f u₁
    refine ⟨c₁ • u₁ + c₂ • u₂, funext fun a => ?_⟩
    fin_cases a
    · change f (c₁ • u₁ + c₂ • u₂) = y 0
      simp only [map_add, map_smul, smul_eq_mul, c₁]
      field_simp [h11]; ring
    · change g (c₁ • u₁ + c₂ • u₂) = y 1
      simp only [map_add, map_smul, smul_eq_mul, h12, mul_zero, zero_add, c₂]
      exact div_mul_cancel₀ _ h22
  obtain ⟨v₁, hv₁⟩ := hsurj ![1, 0]
  obtain ⟨v₂, hv₂⟩ := hsurj ![0, 1]
  let P : Submodule ℂ (Fin 3 → ℂ) := Submodule.span ℂ {v₁, v₂}
  have hdisj : Disjoint H P := by
    rw [Submodule.disjoint_def]
    intro x hxH hxP
    rw [Submodule.mem_span_insert] at hxP
    obtain ⟨a, y, hy, rfl⟩ := hxP
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨b, rfl⟩ := hy
    have hLx : L (a • v₁ + b • v₂) = 0 := hker hxH
    simp only [map_add, map_smul, hv₁, hv₂] at hLx
    have ha : a = 0 := by simpa using congr_fun hLx 0
    have hb : b = 0 := by simpa using congr_fun hLx 1
    simp [ha, hb]
  let bH := Module.finBasis ℂ H
  by_contra hgt; push Not at hgt
  have h0lt : 0 < Module.finrank ℂ H := by omega
  have h1lt : 1 < Module.finrank ℂ H := by omega
  let h₀ : H := bH ⟨0, h0lt⟩
  let h₁ : H := bH ⟨1, h1lt⟩
  have hli4 : LinearIndependent ℂ (![h₀.1, h₁.1, v₁, v₂] : Fin 4 → (Fin 3 → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    rw [Fin.sum_univ_four] at hc
    dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have hmemH : c 2 • v₁ + c 3 • v₂ ∈ H := by
      have heq : c 2 • v₁ + c 3 • v₂ = -(c 0 • h₀.1 + c 1 • h₁.1) :=
        eq_neg_of_add_eq_zero_left (by rw [add_assoc (c 0 • h₀.1 + c 1 • h₁.1), add_comm] at hc; exact hc)
      rw [heq]; exact H.neg_mem (H.add_mem (H.smul_mem _ h₀.2) (H.smul_mem _ h₁.2))
    have hmemP : c 2 • v₁ + c 3 • v₂ ∈ P :=
      P.add_mem (P.smul_mem _ (Submodule.subset_span (by simp)))
        (P.smul_mem _ (Submodule.subset_span (by simp)))
    have hvp0 : c 2 • v₁ + c 3 • v₂ = 0 := Submodule.disjoint_def.mp hdisj _ hmemH hmemP
    have hLv := congr_arg L hvp0
    simp only [map_add, map_smul, map_zero, hv₁, hv₂] at hLv
    have hc2 : c 2 = 0 := by simpa using congr_fun hLv 0
    have hc3 : c 3 = 0 := by simpa using congr_fun hLv 1
    rw [add_assoc (c 0 • h₀.1 + c 1 • h₁.1), hvp0, add_zero] at hc
    have hsub : c 0 • h₀ + c 1 • h₁ = 0 := Subtype.ext hc
    have hli2 := bH.linearIndependent.comp (![⟨0, h0lt⟩, ⟨1, h1lt⟩] : Fin 2 → Fin (Module.finrank ℂ H))
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    have hcs := Fintype.linearIndependent_iff.mp hli2 ![c 0, c 1] (by
      simpa [Fin.sum_univ_two, h₀, h₁] using hsub)
    fin_cases k
    exacts [hcs 0, hcs 1, hc2, hc3]
  have hcard := hli4.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  omega

lemma cross_ne_zero_gives_indep {i j₁ j₂ : Fin 10} {H : Submodule ℂ (Fin 3 → ℂ)}
    (h1 : H ≤ LinearMap.ker (wtDiffForm i j₁))
    (h2 : H ≤ LinearMap.ker (wtDiffForm i j₂))
    (hcr : let a := fun k => igWt j₁ k - igWt i k
           let b := fun k => igWt j₂ k - igWt i k
           a 0 * b 1 - a 1 * b 0 ≠ 0 ∨ a 0 * b 2 - a 2 * b 0 ≠ 0 ∨
           a 1 * b 2 - a 2 * b 1 ≠ 0) :
    Module.finrank ℂ H ≤ 1 := by
  let a : Fin 3 → ℂ := fun k => ((igWt j₁ k - igWt i k : ℤ) : ℂ)
  let b : Fin 3 → ℂ := fun k => ((igWt j₂ k - igWt i k : ℤ) : ℂ)
  have hcrC : a 0 * b 1 - a 1 * b 0 ≠ 0 ∨ a 0 * b 2 - a 2 * b 0 ≠ 0 ∨
      a 1 * b 2 - a 2 * b 1 ≠ 0 := by
    dsimp only at hcr
    rcases hcr with h | h | h
    · left; intro he; apply h
      exact (Int.cast_eq_zero (α := ℂ)).mp (by dsimp only [a, b] at he; push_cast at he ⊢; exact he)
    · right; left; intro he; apply h
      exact (Int.cast_eq_zero (α := ℂ)).mp (by dsimp only [a, b] at he; push_cast at he ⊢; exact he)
    · right; right; intro he; apply h
      exact (Int.cast_eq_zero (α := ℂ)).mp (by dsimp only [a, b] at he; push_cast at he ⊢; exact he)
  have hb0 : b 0 ≠ 0 ∨ b 1 ≠ 0 ∨ b 2 ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨g0, g1, g2⟩
    simp [g0, g1, g2] at hcrC
  have ex_u2 : ∃ u₂ : Fin 3 → ℂ, wtDiffForm i j₂ u₂ ≠ 0 := by
    rcases hb0 with h | h | h
    · exact ⟨![1, 0, 0], fun he => h (by
        simp only [wtDiffForm, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
          add_zero] at he; exact he)⟩
    · exact ⟨![0, 1, 0], fun he => h (by
        simp only [wtDiffForm, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
          add_zero, zero_add] at he; exact he)⟩
    · exact ⟨![0, 0, 1], fun he => h (by
        simp only [wtDiffForm, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
          zero_add] at he; exact he)⟩
  obtain ⟨u₂, hu₂⟩ := ex_u2
  rcases hcrC with h | h | h
  · refine finrank_le_one_of_indep_forms _ _ h1 h2 ![b 1, -b 0, 0] u₂ ?_ ?_ hu₂
    · intro he; apply h
      simp only [wtDiffForm, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he
      dsimp only [a, b]; linear_combination he
    · simp [wtDiffForm, Fin.sum_univ_three, b]; ring
  · refine finrank_le_one_of_indep_forms _ _ h1 h2 ![b 2, 0, -b 0] u₂ ?_ ?_ hu₂
    · intro he; apply h
      simp only [wtDiffForm, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he
      dsimp only [a, b]; linear_combination he
    · simp [wtDiffForm, Fin.sum_univ_three, b]; ring
  · refine finrank_le_one_of_indep_forms _ _ h1 h2 ![0, b 2, -b 1] u₂ ?_ ?_ hu₂
    · intro he; apply h
      simp only [wtDiffForm, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he
      dsimp only [a, b]; linear_combination he
    · simp [wtDiffForm, Fin.sum_univ_three, b]; ring

lemma orbit_eq_of_act {x y : ProjSpace 9} (t₀ : AlgTorus 3) (ht : igAct t₀ y = x) :
    Set.range (fun t : AlgTorus 3 => igAct t x) =
      Set.range (fun t : AlgTorus 3 => igAct t y) := by
  have hmul : ∀ (s t : AlgTorus 3) (p : ProjSpace 9), igAct s (igAct t p) = igAct (s * t) p := by
    intro s t p
    induction p using Projectivization.ind with | h v hv =>
    rw [igAct_mk, igAct_mk, igAct_mk]
    congr 1; ext j; simp [scaleLin, charEval_mul, mul_assoc]
  ext z; simp only [Set.mem_range]
  refine ⟨fun ⟨t, htz⟩ => ⟨t * t₀, by rw [← hmul, ht, htz]⟩,
    fun ⟨t, htz⟩ => ⟨t * t₀⁻¹, by have hm2 := hmul (t * t₀⁻¹) t₀ y; rw [inv_mul_cancel_right] at hm2; rw [← htz, ← hm2, ht]⟩⟩

noncomputable def twoPtRep (a b : Fin 8) : ProjSpace 9 :=
  let ia : Fin 10 := Fin.castLE (by omega) a
  let ib : Fin 10 := Fin.castLE (by omega) b
  if hab : a = b then stdPt ia
  else
    let w : Fin 10 → ℂ := fun j => if j = ia then (1 : ℂ) else if j = ib then (1 : ℂ) else (0 : ℂ)
    Projectivization.mk ℂ w (fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by have h0 : w ia = 0 := congr_fun h ia; simp only [w, if_pos rfl] at h0; exact h0))

noncomputable def conicRep1 : ProjSpace 9 :=
  Projectivization.mk ℂ (![1, 0, 0, 0, 0, 0, 0, 1, 1, -1] : Fin 10 → ℂ)
    (fun h => one_ne_zero (congr_fun h 0))

noncomputable def conicRep2 : ProjSpace 9 :=
  Projectivization.mk ℂ (![0, 0, 1, 0, 0, -1, 0, 0, 1, -1] : Fin 10 → ℂ)
    (fun h => one_ne_zero (congr_fun h 2))

lemma exists_croot {c : ℂˣ} {m : ℤ} (hm : m ≠ 0) : ∃ u : ℂˣ, u ^ m = c := by
  let z : ℂ := Complex.exp (Complex.log (c : ℂ) / (m : ℂ))
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  refine ⟨Units.mk0 z (Complex.exp_ne_zero _), Units.ext ?_⟩
  rw [Units.val_zpow_eq_zpow_val]; change z ^ m = (c : ℂ)
  rw [← Complex.exp_int_mul, mul_comm, div_mul_cancel₀ _ hmC, Complex.exp_log c.ne_zero]

lemma igWt_norm_sq (a : Fin 8) :
    let w := igWt (Fin.castLE (by omega) a)
    w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 2 := by
  fin_cases a <;> simp [igWt]

lemma igWt_inj {a b : Fin 8}
    (h : igWt (Fin.castLE (by omega) a) = igWt (Fin.castLE (by omega) b)) : a = b := by
  have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
  fin_cases a <;> fin_cases b <;> simp [igWt] at h0 h1 h2 ⊢

lemma sphere_no_three_collinear {wa wb wc : Fin 3 → ℤ}
    (na : wa 0 ^ 2 + wa 1 ^ 2 + wa 2 ^ 2 = 2)
    (nb : wb 0 ^ 2 + wb 1 ^ 2 + wb 2 ^ 2 = 2)
    (nc : wc 0 ^ 2 + wc 1 ^ 2 + wc 2 ^ 2 = 2)
    (hba : wb ≠ wa) (hca : wc ≠ wa) (hcb : wc ≠ wb) :
    (wb 0 - wa 0) * (wc 1 - wa 1) - (wb 1 - wa 1) * (wc 0 - wa 0) ≠ 0 ∨
    (wb 0 - wa 0) * (wc 2 - wa 2) - (wb 2 - wa 2) * (wc 0 - wa 0) ≠ 0 ∨
    (wb 1 - wa 1) * (wc 2 - wa 2) - (wb 2 - wa 2) * (wc 1 - wa 1) ≠ 0 := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨c01, c02, c12⟩
  generalize hu0 : wb 0 - wa 0 = u0 at c01 c02
  generalize hu1 : wb 1 - wa 1 = u1 at c01 c12
  generalize hu2 : wb 2 - wa 2 = u2 at c02 c12
  generalize hv0' : wc 0 - wa 0 = v0 at c01 c02
  generalize hv1' : wc 1 - wa 1 = v1 at c01 c12
  generalize hv2' : wc 2 - wa 2 = v2 at c02 c12
  generalize hSeq : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = S
  generalize hDeq : u0 * v0 + u1 * v1 + u2 * v2 = D
  have hS : S ≠ 0 := by
    intro hz
    have hsum : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 0 := hSeq.trans hz
    have q0 := sq_nonneg u0; have q1 := sq_nonneg u1; have q2 := sq_nonneg u2
    have h0 : wb 0 = wa 0 := sub_eq_zero.mp (hu0.trans (sq_eq_zero_iff.mp (by linarith)))
    have h1 : wb 1 = wa 1 := sub_eq_zero.mp (hu1.trans (sq_eq_zero_iff.mp (by linarith)))
    have h2 : wb 2 = wa 2 := sub_eq_zero.mp (hu2.trans (sq_eq_zero_iff.mp (by linarith)))
    exact hba (funext fun | 0 => h0 | 1 => h1 | 2 => h2)
  have du : S = -(2 * (wa 0 * u0 + wa 1 * u1 + wa 2 * u2)) := by
    linear_combination -hSeq + nb - na - (wb 0 - wa 0 + u0) * hu0
      - (wb 1 - wa 1 + u1) * hu1 - (wb 2 - wa 2 + u2) * hu2 - 2 * wa 0 * hu0
      - 2 * wa 1 * hu1 - 2 * wa 2 * hu2
  have dv : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = -(2 * (wa 0 * v0 + wa 1 * v1 + wa 2 * v2)) := by
    linear_combination nc - na - (wc 0 - wa 0 + v0) * hv0'
      - (wc 1 - wa 1 + v1) * hv1' - (wc 2 - wa 2 + v2) * hv2' - 2 * wa 0 * hv0'
      - 2 * wa 1 * hv1' - 2 * wa 2 * hv2'
  have hv0 : S * v0 = D * u0 := by linear_combination -v0 * hSeq + u0 * hDeq - u1 * c01 - u2 * c02
  have hv1 : S * v1 = D * u1 := by linear_combination -v1 * hSeq + u1 * hDeq + u0 * c01 - u2 * c12
  have hv2 : S * v2 = D * u2 := by linear_combination -v2 * hSeq + u2 * hDeq + u0 * c02 + u1 * c12
  have e1 : S ^ 2 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) = D ^ 2 * S := by
    linear_combination (S * v0 + D * u0) * hv0 + (S * v1 + D * u1) * hv1
      + (S * v2 + D * u2) * hv2 + D ^ 2 * hSeq
  have e2 : S * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) = D * S := by
    linear_combination S * dv - 2 * wa 0 * hv0 - 2 * wa 1 * hv1 - 2 * wa 2 * hv2 - D * du
  have hId : S * (S * (D * (D - S))) = 0 := by linear_combination -S * e1 + S ^ 2 * e2
  have hDD : D * (D - S) = 0 := mul_left_cancel₀ hS (by
    rw [mul_zero]; exact mul_left_cancel₀ hS (by rw [mul_zero]; exact hId))
  rcases mul_eq_zero.mp hDD with hD0 | hDS
  · have z0 : v0 = 0 := mul_left_cancel₀ hS (by rw [hv0, hD0, zero_mul, mul_zero])
    have z1 : v1 = 0 := mul_left_cancel₀ hS (by rw [hv1, hD0, zero_mul, mul_zero])
    have z2 : v2 = 0 := mul_left_cancel₀ hS (by rw [hv2, hD0, zero_mul, mul_zero])
    exact hca (funext fun
      | 0 => sub_eq_zero.mp (hv0'.trans z0)
      | 1 => sub_eq_zero.mp (hv1'.trans z1)
      | 2 => sub_eq_zero.mp (hv2'.trans z2))
  · have hD : D = S := sub_eq_zero.mp hDS
    have z0 : v0 = u0 := mul_left_cancel₀ hS (by rw [hv0, hD])
    have z1 : v1 = u1 := mul_left_cancel₀ hS (by rw [hv1, hD])
    have z2 : v2 = u2 := mul_left_cancel₀ hS (by rw [hv2, hD])
    exact hcb (funext fun
      | 0 => sub_left_inj.mp (hv0'.trans (z0.trans hu0.symm))
      | 1 => sub_left_inj.mp (hv1'.trans (z1.trans hu1.symm))
      | 2 => sub_left_inj.mp (hv2'.trans (z2.trans hu2.symm)))

lemma igWt_no_three_collinear {a b c : Fin 8} (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) :
    let u := fun k => igWt (Fin.castLE (by omega) b) k - igWt (Fin.castLE (by omega) a) k
    let v := fun k => igWt (Fin.castLE (by omega) c) k - igWt (Fin.castLE (by omega) a) k
    u 0 * v 1 - u 1 * v 0 ≠ 0 ∨ u 0 * v 2 - u 2 * v 0 ≠ 0 ∨ u 1 * v 2 - u 2 * v 1 ≠ 0 :=
  sphere_no_three_collinear (igWt_norm_sq a) (igWt_norm_sq b) (igWt_norm_sq c)
    (fun h => hba (igWt_inj h)) (fun h => hca (igWt_inj h)) (fun h => hcb (igWt_inj h))

lemma hasFinitelyManyOneDimOrbits_IG25 : HasFinitelyManyOneDimOrbits IG25 igAct := by
  let orb : ProjSpace 9 → Set (ProjSpace 9) := fun p => Set.range fun t => igAct t p
  let S : Set (Set (ProjSpace 9)) :=
    (Set.range fun p : Fin 8 × Fin 8 => orb (twoPtRep p.1 p.2)) ∪
    {orb conicRep1, orb conicRep2}
  have hSfin : S.Finite :=
    (Set.finite_range _).union ((Set.finite_singleton _).insert _)
  refine hSfin.subset fun O hO => ?_
  obtain ⟨x, hx, rfl, H, hH, hdim⟩ := hO
  have hfr : Module.finrank ℂ H = 2 := by omega
  induction x using Projectivization.ind with | h v hv =>
  have hIG : InIGVec v := (mem_IG25_mk hv).mp hx
  have hker : ∀ i j : Fin 10, v i ≠ 0 → v j ≠ 0 → H ≤ LinearMap.ker (wtDiffForm i j) := by
    intro i j hvi hvj u hu
    have hu' : u ∈ (H : Set (Fin 3 → ℂ)) := hu
    rw [hH, stabLie_eq hv hvi] at hu'
    exact hu' j hvj
  by_cases hv8 : v 8 = 0
  · have hv9 : v 9 = 0 := by linear_combination hIG.2.2.2.2.2 - hv8
    have hex1 : ∃ a : Fin 8, v (Fin.castLE (by omega) a) ≠ 0 := by
      by_contra hall; push Not at hall
      refine hv (funext fun j => ?_)
      fin_cases j
      exacts [hall 0, hall 1, hall 2, hall 3, hall 4, hall 5, hall 6, hall 7, hv8, hv9]
    obtain ⟨a, hva⟩ := hex1
    let ia : Fin 10 := Fin.castLE (by omega) a
    have hex2 : ∃ b : Fin 8, b ≠ a ∧ v (Fin.castLE (by omega) b) ≠ 0 := by
      by_contra hall; push Not at hall
      have htop : H = ⊤ := by
        ext u
        simp only [Submodule.mem_top, iff_true]
        change u ∈ (H : Set (Fin 3 → ℂ))
        rw [hH, stabLie_eq hv hva]
        intro j hvj
        have hja : j = ia := by
          fin_cases j
          · exact congr_arg (Fin.castLE (by omega)) (by_contra fun h => hvj (hall 0 h))
          · exact congr_arg (Fin.castLE (by omega)) (by_contra fun h => hvj (hall 1 h))
          · exact congr_arg (Fin.castLE (by omega)) (by_contra fun h => hvj (hall 2 h))
          · exact congr_arg (Fin.castLE (by omega)) (by_contra fun h => hvj (hall 3 h))
          · exact congr_arg (Fin.castLE (by omega)) (by_contra fun h => hvj (hall 4 h))
          · exact congr_arg (Fin.castLE (by omega)) (by_contra fun h => hvj (hall 5 h))
          · exact congr_arg (Fin.castLE (by omega)) (by_contra fun h => hvj (hall 6 h))
          · exact congr_arg (Fin.castLE (by omega)) (by_contra fun h => hvj (hall 7 h))
          · exact absurd hv8 hvj
          · exact absurd hv9 hvj
        rw [hja]; simp [wtDiffForm, ia]
      rw [htop, finrank_top, Module.finrank_fin_fun] at hfr; omega
    obtain ⟨b, hba, hvb⟩ := hex2
    let ib : Fin 10 := Fin.castLE (by omega) b
    have hno3 : ∀ c : Fin 8, c ≠ a → c ≠ b → v (Fin.castLE (by omega) c) = 0 := by
      intro c hca hcb
      by_contra hvc
      let ic : Fin 10 := Fin.castLE (by omega) c
      have hle : Module.finrank ℂ H ≤ 1 :=
        cross_ne_zero_gives_indep (hker ia ib hva hvb) (hker ia ic hva hvc)
          (igWt_no_three_collinear hba hca hcb)
      omega
    have hdiff : ∃ k : Fin 3, igWt ib k - igWt ia k ≠ 0 := by
      by_contra hall; push Not at hall
      exact hba (igWt_inj (funext fun k => sub_eq_zero.mp (hall k)))
    obtain ⟨k, hk⟩ := hdiff
    obtain ⟨u, hu⟩ := exists_croot (c := Units.mk0 (v ib / v ia) (div_ne_zero hvb hva)) hk
    let t₀ : AlgTorus 3 := Function.update 1 k u
    left
    refine ⟨(a, b), (orbit_eq_of_act t₀ ?_).symm⟩
    have hab : a ≠ b := hba.symm
    have hne_ab : ia ≠ ib := fun h => hab (Fin.ext (by simpa [ia, ib] using congr_arg Fin.val h))
    have hch : ∀ m : Fin 10, (charEval (igWt m) t₀ : ℂ) = ((u ^ igWt m k : ℂˣ) : ℂ) := by
      intro m; simp only [charEval, t₀]
      rw [Finset.prod_eq_single k]
      · simp
      · intro r _ hrk; simp [Function.update_of_ne hrk]
      · intro h; exact absurd (Finset.mem_univ k) h
    dsimp only; rw [twoPtRep, dif_neg hab, igAct_mk]
    refine (mk_eq_mk_iff_unit _ hv).mpr ⟨Units.mk0 (v ia) hva * (u ^ igWt ia k)⁻¹, funext fun j => ?_⟩
    change v j = (v ia * (((u ^ igWt ia k)⁻¹ : ℂˣ) : ℂ)) *
      ((charEval (igWt j) t₀ : ℂ) * (if j = ia then 1 else if j = ib then 1 else 0))
    by_cases hja : j = ia
    · rw [hja, if_pos rfl, hch, mul_one, mul_assoc]
      have : (((u ^ igWt ia k)⁻¹ : ℂˣ) : ℂ) * ((u ^ igWt ia k : ℂˣ) : ℂ) = 1 := by
        exact_mod_cast Units.inv_mul (u ^ igWt ia k)
      rw [this, mul_one]
    · by_cases hjb : j = ib
      · rw [if_neg hja, hjb, if_pos rfl, hch, mul_one, mul_assoc]
        have hpow : (((u ^ igWt ia k)⁻¹ : ℂˣ) : ℂ) * ((u ^ igWt ib k : ℂˣ) : ℂ) =
            v ib / v ia := by
          have h1 : (u ^ igWt ia k)⁻¹ * u ^ igWt ib k = u ^ (igWt ib k - igWt ia k) := by
            rw [sub_eq_add_neg, zpow_add, zpow_neg, mul_comm]
          simpa [Units.val_mul] using congr_arg Units.val (h1.trans hu)
        rw [hpow, mul_div_cancel₀ _ hva]
      · rw [if_neg hja, if_neg hjb, mul_zero, mul_zero]
        have hjz : v j = 0 := by
          fin_cases j
          · exact hno3 0 (fun h => hja (by simp [ia, ← h])) (fun h => hjb (by simp [ib, ← h]))
          · exact hno3 1 (fun h => hja (by simp [ia, ← h])) (fun h => hjb (by simp [ib, ← h]))
          · exact hno3 2 (fun h => hja (by simp [ia, ← h])) (fun h => hjb (by simp [ib, ← h]))
          · exact hno3 3 (fun h => hja (by simp [ia, ← h])) (fun h => hjb (by simp [ib, ← h]))
          · exact hno3 4 (fun h => hja (by simp [ia, ← h])) (fun h => hjb (by simp [ib, ← h]))
          · exact hno3 5 (fun h => hja (by simp [ia, ← h])) (fun h => hjb (by simp [ib, ← h]))
          · exact hno3 6 (fun h => hja (by simp [ia, ← h])) (fun h => hjb (by simp [ib, ← h]))
          · exact hno3 7 (fun h => hja (by simp [ia, ← h])) (fun h => hjb (by simp [ib, ← h]))
          · exact hv8
          · exact hv9
        exact hjz
  · have hv9 : v 9 = -v 8 := eq_neg_of_add_eq_zero_right hIG.2.2.2.2.2
    have hE2 := hIG.2.2.1
    have hpair : ∀ a b : Fin 8,
        v (Fin.castLE (by omega) a) ≠ 0 → v (Fin.castLE (by omega) b) ≠ 0 →
        a = b ∨ (a = 0 ∧ b = 7) ∨ (a = 7 ∧ b = 0) ∨ (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) := by
      intro a b hva hvb
      by_contra hnot
      have hle : Module.finrank ℂ H ≤ 1 :=
        cross_ne_zero_gives_indep
          (hker 8 (Fin.castLE (by omega) a) hv8 hva)
          (hker 8 (Fin.castLE (by omega) b) hv8 hvb)
          (by fin_cases a <;> fin_cases b <;> simp [igWt] at hnot ⊢)
      omega
    have h07_or_25 : (v 0 ≠ 0 ∧ v 7 ≠ 0) ∨ (v 2 ≠ 0 ∧ v 5 ≠ 0) := by
      by_contra hnot
      have h07 : v 0 * v 7 = 0 := by
        by_cases h0 : v 0 = 0
        · simp [h0]
        · have h7 : v 7 = 0 := by_contra fun h7 => hnot (Or.inl ⟨h0, h7⟩)
          simp [h7]
      have h25 : v 2 * v 5 = 0 := by
        by_cases h2 : v 2 = 0
        · simp [h2]
        · have h5 : v 5 = 0 := by_contra fun h5 => hnot (Or.inr ⟨h2, h5⟩)
          simp [h5]
      rw [h07, h25, hv9] at hE2
      exact hv8 (mul_self_eq_zero.mp (by linear_combination -hE2))
    right
    rcases h07_or_25 with ⟨hv0, hv7⟩ | ⟨hv2, hv5⟩
    · have hother : ∀ a : Fin 8, a ≠ 0 → a ≠ 7 → v (Fin.castLE (by omega) a) = 0 := by
        intro a ha0 ha7; by_contra hva
        rcases hpair 0 a hv0 hva with h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          simp_all
      have h2 : v 2 = 0 := hother 2 (by omega) (by omega)
      have hprod : v 0 * v 7 = v 8 * v 8 := by
        rw [h2, hv9] at hE2; linear_combination hE2
      let c : ℂˣ := Units.mk0 (v 0 / v 8) (div_ne_zero hv0 hv8)
      have hv7eq : v 7 = ((c⁻¹ : ℂˣ) : ℂ) * v 8 := by
        change v 7 = (v 0 / v 8)⁻¹ * v 8
        rw [inv_div]
        field_simp [hv0, hv8]
        linear_combination hprod
      left
      refine orbit_eq_of_act ![c, 1, 1] ?_
      rw [conicRep1, igAct_mk, mk_eq_mk_iff_unit]
      refine ⟨Units.mk0 (v 8) hv8, funext fun j => ?_⟩
      fin_cases j
      · change v 0 = v 8 * ((charEval (igWt 0) ![c, 1, 1] : ℂ) * 1)
        simp [charEval, Fin.prod_univ_three, igWt, c, mul_div_cancel₀ _ hv8]
      · simpa [scaleLin] using hother 1 (by omega) (by omega)
      · simpa [scaleLin] using h2
      · simpa [scaleLin] using hother 3 (by omega) (by omega)
      · simpa [scaleLin] using hother 4 (by omega) (by omega)
      · simpa [scaleLin] using hother 5 (by omega) (by omega)
      · simpa [scaleLin] using hother 6 (by omega) (by omega)
      · change v 7 = v 8 * ((charEval (igWt 7) ![c, 1, 1] : ℂ) * 1)
        rw [hv7eq]; simp [charEval, Fin.prod_univ_three, igWt, mul_comm]
      · change v 8 = v 8 * ((charEval (igWt 8) ![c, 1, 1] : ℂ) * 1)
        simp [charEval, Fin.prod_univ_three, igWt]
      · change v 9 = v 8 * ((charEval (igWt 9) ![c, 1, 1] : ℂ) * (-1))
        rw [hv9]; simp [charEval, Fin.prod_univ_three, igWt]
    · have hother : ∀ a : Fin 8, a ≠ 2 → a ≠ 5 → v (Fin.castLE (by omega) a) = 0 := by
        intro a ha2 ha5; by_contra hva
        rcases hpair 2 a hv2 hva with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;>
          simp_all
      have h0 : v 0 = 0 := hother 0 (by omega) (by omega)
      have hprod : v 2 * v 5 = -(v 8 * v 8) := by
        rw [h0, hv9] at hE2; linear_combination -hE2
      let c : ℂˣ := Units.mk0 (v 2 / v 8) (div_ne_zero hv2 hv8)
      have hv5eq : v 5 = -(((c⁻¹ : ℂˣ) : ℂ) * v 8) := by
        change v 5 = -((v 2 / v 8)⁻¹ * v 8)
        rw [inv_div]
        field_simp [hv2, hv8]
        linear_combination hprod
      right; apply Set.mem_singleton_iff.mpr
      refine orbit_eq_of_act ![c, 1, 1] ?_
      rw [conicRep2, igAct_mk, mk_eq_mk_iff_unit]
      refine ⟨Units.mk0 (v 8) hv8, funext fun j => ?_⟩
      fin_cases j
      · simpa [scaleLin] using h0
      · simpa [scaleLin] using hother 1 (by omega) (by omega)
      · change v 2 = v 8 * ((charEval (igWt 2) ![c, 1, 1] : ℂ) * 1)
        simp [charEval, Fin.prod_univ_three, igWt, c, mul_div_cancel₀ _ hv8]
      · simpa [scaleLin] using hother 3 (by omega) (by omega)
      · simpa [scaleLin] using hother 4 (by omega) (by omega)
      · change v 5 = v 8 * ((charEval (igWt 5) ![c, 1, 1] : ℂ) * (-1))
        rw [hv5eq]; simp [charEval, Fin.prod_univ_three, igWt, mul_comm]
      · simpa [scaleLin] using hother 6 (by omega) (by omega)
      · simpa [scaleLin] using hother 7 (by omega) (by omega)
      · change v 8 = v 8 * ((charEval (igWt 8) ![c, 1, 1] : ℂ) * 1)
        simp [charEval, Fin.prod_univ_three, igWt]
      · change v 9 = v 8 * ((charEval (igWt 9) ![c, 1, 1] : ℂ) * (-1))
        rw [hv9]; simp [charEval, Fin.prod_univ_three, igWt]

/-! ### Section 4: The Bialynicki-Birula decomposition is a `T`-invariant affine stratification -/

def igLamWt : Fin 3 → ℤ := ![-5, -2, 0]

def igLam : ℂˣ →* AlgTorus 3 := mkCochar igLamWt

lemma cocharFixedPoints_eq : cocharFixedPoints IG25 igAct igLam = torusFixedPoints IG25 igAct := by
  refine Set.Subset.antisymm ?_ (fun x ⟨hx, h⟩ => ⟨hx, fun α => h (igLam α)⟩)
  rw [torusFixedPoints_eq]
  intro p ⟨hp, hfix⟩
  induction p using Projectivization.ind with | h v hv =>
  have hIG : InIGVec v := (mem_IG25_mk hv).mp hp
  have hex : ∃ a : Fin 8, v (Fin.castLE (by omega) a) ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨h8, h9⟩ := v89_eq_zero_of_low hIG (hall 0) (hall 2)
    refine hv (funext fun j => ?_)
    fin_cases j
    exacts [hall 0, hall 1, hall 2, hall 3, hall 4, hall 5, hall 6, hall 7, h8, h9]
  obtain ⟨a, hva⟩ := hex
  let ia : Fin 10 := Fin.castLE (by omega) a
  refine ⟨a, ?_⟩
  have hzero : ∀ j : Fin 10, j ≠ ia → v j = 0 := by
    intro j hja; by_contra hvj
    let u2 : ℂˣ := Units.mk0 2 (by norm_num)
    have h2 := hfix u2
    rw [igLam, igAct_mk, mk_eq_mk_iff_unit] at h2
    obtain ⟨c, hc⟩ := h2
    have hca := congr_fun hc ia
    have hcj := congr_fun hc j
    change v ia = (c : ℂ) * ((charEval (igWt ia) (mkCochar igLamWt u2) : ℂ) * v ia) at hca
    change v j = (c : ℂ) * ((charEval (igWt j) (mkCochar igLamWt u2) : ℂ) * v j) at hcj
    rw [charEval_mkCochar] at hca hcj
    have e1 : (c : ℂ) * (2 : ℂ) ^ (∑ k : Fin 3, igLamWt k * igWt ia k) = 1 :=
      mul_right_cancel₀ hva (by simpa [u2, mul_assoc] using hca.symm)
    have e2 : (c : ℂ) * (2 : ℂ) ^ (∑ k : Fin 3, igLamWt k * igWt j k) = 1 :=
      mul_right_cancel₀ hvj (by simpa [u2, mul_assoc] using hcj.symm)
    have epC : (2 : ℂ) ^ (∑ k : Fin 3, igLamWt k * igWt j k) =
        (2 : ℂ) ^ (∑ k : Fin 3, igLamWt k * igWt ia k) :=
      mul_left_cancel₀ c.ne_zero (e2.trans e1.symm)
    have ep : (2 : ℝ) ^ (∑ k : Fin 3, igLamWt k * igWt j k) =
        (2 : ℝ) ^ (∑ k : Fin 3, igLamWt k * igWt ia k) :=
      Complex.ofReal_injective (by simpa using epC)
    have ew : (∑ k : Fin 3, igLamWt k * igWt j k) = (∑ k : Fin 3, igLamWt k * igWt ia k) :=
      zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) ep
    exact hja (by fin_cases a <;> fin_cases j <;> simp [ia, igLamWt, igWt, Fin.sum_univ_three] at ew ⊢)
  rw [eq_chartToProj_of_ne_zero hv hva]; apply congr_arg (chartToProj ia); ext r
  rw [hzero (ia.succAbove r) (Fin.succAbove_ne ia r), zero_div, Pi.zero_apply]

def InCellVec (a : Fin 8) (v : Fin 10 → ℂ) : Prop :=
  InIGVec v ∧ v (Fin.castLE (by omega) a) ≠ 0 ∧
    ∀ b : Fin 8, b < a → v (Fin.castLE (by omega) b) = 0

lemma tendsto_of_inCellVec {a : Fin 8} {v : Fin 10 → ℂ} (hv : v ≠ 0) (hc : InCellVec a v) :
    Projectivization.mk ℂ v hv ∈ bbCell IG25 igAct igLam (stdPt (Fin.castLE (by omega) a)) := by
  rcases hc with ⟨hIG, hva, hlow⟩
  refine ⟨(mem_IG25_mk hv).mpr hIG, ?_⟩
  refine tendstoProj_cochar_stdPt (w := igLamWt) hv hva fun j hja hvj => ?_
  by_cases hj8 : j.1 < 8
  · have hsuff : ∀ b : Fin 8, a < b →
        0 < (∑ k : Fin 3, igLamWt k * igWt (Fin.castLE (by omega) b) k) -
            (∑ k : Fin 3, igLamWt k * igWt (Fin.castLE (by omega) a) k) := by
      intro b hgt
      have hval : a.1 < b.1 := hgt
      have lw : ∀ c : Fin 8, (∑ k : Fin 3, igLamWt k * igWt (Fin.castLE (by omega) c) k) =
          (![-7, -5, -3, -2, 2, 3, 5, 7] : Fin 8 → ℤ) c := by
        intro c; fin_cases c <;> simp [igLamWt, igWt, Fin.sum_univ_three]
      rw [lw a, lw b]
      fin_cases a <;> fin_cases b <;> simp at hval ⊢
    let b : Fin 8 := ⟨j.1, hj8⟩
    have hj_eq : j = Fin.castLE (by omega) b := rfl
    have hnotlt : ¬ b < a := fun hlt => hvj (hj_eq ▸ hlow b hlt)
    have hne : b ≠ a := fun he => hja (by rw [hj_eq, he])
    exact hsuff b (lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm)
  · have ha4 : a.1 < 4 := by
      by_contra hge
      have h0 : v 0 = 0 := hlow 0 (by omega)
      have h2 : v 2 = 0 := hlow 2 (by omega)
      obtain ⟨h8, h9⟩ := v89_eq_zero_of_low hIG h0 h2
      fin_cases j <;> simp_all
    fin_cases a <;> fin_cases j <;>
      simp [igLamWt, igWt, Fin.sum_univ_three] at ha4 hj8 ⊢

lemma exists_inCellVec {v : Fin 10 → ℂ} (hv : v ≠ 0) (hIG : InIGVec v) :
    ∃ a : Fin 8, InCellVec a v := by
  have hex : ∃ n : ℕ, ∃ hn : n < 8, v ⟨n, by omega⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨h8, h9⟩ := v89_eq_zero_of_low hIG (hall 0 (by omega)) (hall 2 (by omega))
    refine hv (funext fun j => ?_)
    fin_cases j
    exacts [hall 0 (by omega), hall 1 (by omega), hall 2 (by omega), hall 3 (by omega),
      hall 4 (by omega), hall 5 (by omega), hall 6 (by omega), hall 7 (by omega), h8, h9]
  classical
  let n := Nat.find hex
  obtain ⟨hn, hvn⟩ := Nat.find_spec hex
  refine ⟨⟨n, hn⟩, hIG, hvn, fun b hb => ?_⟩
  by_contra hvb
  exact Nat.find_min hex hb ⟨b.2, hvb⟩

lemma mem_bbCell_mk {a : Fin 8} {v : Fin 10 → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ bbCell IG25 igAct igLam (stdPt (Fin.castLE (by omega) a)) ↔
      InCellVec a v := by
  have : T2Space (ProjSpace 9) := t2Space_projSpace 9
  have : puncturedZeroFilter.NeBot := puncturedZeroFilter_neBot
  refine ⟨fun h => ?_, tendsto_of_inCellVec hv⟩
  have hIG : InIGVec v := (mem_IG25_mk hv).mp h.1
  obtain ⟨b, hb⟩ := exists_inCellVec hv hIG
  have hb' := (tendsto_of_inCellVec hv hb).2
  have hst := tendsto_nhds_unique h.2 hb'
  have hinj := stdPt_injective 9 hst
  have hab : a = b := Fin.ext (by simpa using congr_arg Fin.val hinj)
  exact hab ▸ hb

lemma bbCell_disjoint {a b : Fin 8} (hab : a ≠ b) :
    Disjoint (bbCell IG25 igAct igLam (stdPt (Fin.castLE (by omega) a)))
      (bbCell IG25 igAct igLam (stdPt (Fin.castLE (by omega) b))) := by
  rw [Set.disjoint_left]
  intro p ha hb
  induction p using Projectivization.ind with | h v hv =>
  rw [mem_bbCell_mk hv] at ha hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact ha.2.1 (hb.2.2 a h)
  · exact hb.2.1 (ha.2.2 b h)

abbrev cellDim : Fin 8 → ℕ
  | 0 => 5
  | 1 => 4
  | 2 => 3
  | 3 => 3
  | 4 => 2
  | 5 => 2
  | 6 => 1
  | 7 => 0

noncomputable def cellVecPoly : (a : Fin 8) → Fin 10 → MvPolynomial (Fin (cellDim a)) ℂ
  | 0 =>
    let x : Fin 5 → MvPolynomial (Fin 5) ℂ := X
    ![1, x 0, x 1, x 2, -(x 0 * x 4) - x 1 * x 2, x 3,
      x 0 * x 3 - x 4 * x 2, x 1 * x 3 + x 4 * x 4, x 4, -x 4]
  | 1 =>
    let x : Fin 4 → MvPolynomial (Fin 4) ℂ := X
    ![0, 1, x 0, x 1, x 2, -(x 0 * (x 1 * x 1)), x 3,
      x 0 * x 3 + x 0 * x 1 * x 2, -(x 0 * x 1), x 0 * x 1]
  | 2 =>
    let x : Fin 3 → MvPolynomial (Fin 3) ℂ := X
    ![0, 0, 1, 0, x 0, -(x 2 * x 2), x 2 * x 0, x 1, x 2, -x 2]
  | 3 =>
    let x : Fin 3 → MvPolynomial (Fin 3) ℂ := X
    ![0, 0, 0, 1, x 0, x 1, x 2, -(x 1 * x 0), 0, 0]
  | 4 =>
    let x : Fin 2 → MvPolynomial (Fin 2) ℂ := X
    ![0, 0, 0, 0, 1, 0, x 0, x 1, 0, 0]
  | 5 =>
    let x : Fin 2 → MvPolynomial (Fin 2) ℂ := X
    ![0, 0, 0, 0, 0, 1, x 0, x 1, 0, 0]
  | 6 =>
    let x : Fin 1 → MvPolynomial (Fin 1) ℂ := X
    ![0, 0, 0, 0, 0, 0, 1, x 0, 0, 0]
  | 7 =>
    (![0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : Fin 10 → MvPolynomial (Fin 0) ℂ)

def cellCols : (a : Fin 8) → Fin (cellDim a) → Fin 10
  | 0 => ![1, 2, 3, 5, 8]
  | 1 => ![2, 3, 4, 6]
  | 2 => ![4, 7, 8]
  | 3 => ![4, 5, 6]
  | 4 => ![6, 7]
  | 5 => ![6, 7]
  | 6 => ![7]
  | 7 => Fin.elim0

noncomputable def cellPhi (a : Fin 8) (u : Fin (cellDim a) → ℂ) : ProjSpace 9 :=
  let ia : Fin 10 := Fin.castLE (by omega) a
  chartToProj ia (fun r => eval u (cellVecPoly a (ia.succAbove r)))

lemma chartVec_cellPhi (a : Fin 8) (u : Fin (cellDim a) → ℂ) :
    chartVec (Fin.castLE (by omega) a)
      (fun r => eval u (cellVecPoly a ((Fin.castLE (by omega) a : Fin 10).succAbove r))) =
    fun j => eval u (cellVecPoly a j) := by
  let ia : Fin 10 := Fin.castLE (by omega) a
  ext j
  by_cases hj : j = ia
  · subst hj
    have h1 : eval u (cellVecPoly a ia) = 1 := by
      fin_cases a <;> exact map_one _
    rw [h1, chartVec, Fin.insertNth_apply_same (α := fun _ => ℂ)]
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
    exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) ia 1 _ r

lemma eval_cellVecPoly_0' (u : Fin (cellDim 0) → ℂ) :
    ∀ j : Fin 10, eval u (cellVecPoly 0 j) =
      (![1, u 0, u 1, u 2, -(u 0 * u 4) - u 1 * u 2, u 3,
        u 0 * u 3 - u 4 * u 2, u 1 * u 3 + u 4 * u 4, u 4, -u 4] : Fin 10 → ℂ) j := by
  intro j; fin_cases j <;> simp [cellVecPoly]

lemma eval_cellVecPoly_1' (u : Fin (cellDim 1) → ℂ) :
    ∀ j : Fin 10, eval u (cellVecPoly 1 j) =
      (![0, 1, u 0, u 1, u 2, -(u 0 * (u 1 * u 1)), u 3,
        u 0 * u 3 + u 0 * u 1 * u 2, -(u 0 * u 1), u 0 * u 1] : Fin 10 → ℂ) j := by
  intro j; fin_cases j <;> simp [cellVecPoly]

lemma eval_cellVecPoly_2' (u : Fin (cellDim 2) → ℂ) :
    ∀ j : Fin 10, eval u (cellVecPoly 2 j) =
      (![0, 0, 1, 0, u 0, -(u 2 * u 2), u 2 * u 0, u 1, u 2, -u 2] : Fin 10 → ℂ) j := by
  intro j; fin_cases j <;> simp [cellVecPoly]

lemma eval_cellVecPoly_3' (u : Fin (cellDim 3) → ℂ) :
    ∀ j : Fin 10, eval u (cellVecPoly 3 j) =
      (![0, 0, 0, 1, u 0, u 1, u 2, -(u 1 * u 0), 0, 0] : Fin 10 → ℂ) j := by
  intro j; fin_cases j <;> simp [cellVecPoly]

lemma eval_cellVecPoly_4' (u : Fin (cellDim 4) → ℂ) :
    ∀ j : Fin 10, eval u (cellVecPoly 4 j) =
      (![0, 0, 0, 0, 1, 0, u 0, u 1, 0, 0] : Fin 10 → ℂ) j := by
  intro j; fin_cases j <;> simp [cellVecPoly]

lemma eval_cellVecPoly_5' (u : Fin (cellDim 5) → ℂ) :
    ∀ j : Fin 10, eval u (cellVecPoly 5 j) =
      (![0, 0, 0, 0, 0, 1, u 0, u 1, 0, 0] : Fin 10 → ℂ) j := by
  intro j; fin_cases j <;> simp [cellVecPoly]

lemma eval_cellVecPoly_6' (u : Fin (cellDim 6) → ℂ) :
    ∀ j : Fin 10, eval u (cellVecPoly 6 j) =
      (![0, 0, 0, 0, 0, 0, 1, u 0, 0, 0] : Fin 10 → ℂ) j := by
  intro j; fin_cases j <;> simp [cellVecPoly]

lemma eval_cellVecPoly_7' (u : Fin (cellDim 7) → ℂ) :
    ∀ j : Fin 10, eval u (cellVecPoly 7 j) =
      (![0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : Fin 10 → ℂ) j := by
  intro j; fin_cases j <;> simp [cellVecPoly]

lemma cellPhi_mem (a : Fin 8) (u : Fin (cellDim a) → ℂ) :
    cellPhi a u ∈ bbCell IG25 igAct igLam (stdPt (Fin.castLE (by omega) a)) := by
  rw [cellPhi, chartToProj, mem_bbCell_mk]
  rw [chartVec_cellPhi]
  match a, u with
  | 0, u => refine ⟨by unfold InIGVec; simp only [eval_cellVecPoly_0' u]; exact ⟨by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring⟩, by change eval u (cellVecPoly 0 0) ≠ 0; rw [eval_cellVecPoly_0']; exact one_ne_zero, fun b hb => absurd hb (Nat.not_lt_zero b.1)⟩
  | 1, u => refine ⟨by unfold InIGVec; simp only [eval_cellVecPoly_1' u]; exact ⟨by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring⟩, by change eval u (cellVecPoly 1 1) ≠ 0; rw [eval_cellVecPoly_1']; exact one_ne_zero, fun b hb => by have hbv : b.1 < 1 := hb; fin_cases b <;> (first | (dsimp only at hbv; omega) | (change eval u (cellVecPoly 1 _) = 0; rw [eval_cellVecPoly_1']; rfl))⟩
  | 2, u => refine ⟨by unfold InIGVec; simp only [eval_cellVecPoly_2' u]; exact ⟨by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring⟩, by change eval u (cellVecPoly 2 2) ≠ 0; rw [eval_cellVecPoly_2']; exact one_ne_zero, fun b hb => by have hbv : b.1 < 2 := hb; fin_cases b <;> (first | (dsimp only at hbv; omega) | (change eval u (cellVecPoly 2 _) = 0; rw [eval_cellVecPoly_2']; rfl))⟩
  | 3, u => refine ⟨by unfold InIGVec; simp only [eval_cellVecPoly_3' u]; exact ⟨by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring⟩, by change eval u (cellVecPoly 3 3) ≠ 0; rw [eval_cellVecPoly_3']; exact one_ne_zero, fun b hb => by have hbv : b.1 < 3 := hb; fin_cases b <;> (first | (dsimp only at hbv; omega) | (change eval u (cellVecPoly 3 _) = 0; rw [eval_cellVecPoly_3']; rfl))⟩
  | 4, u => refine ⟨by unfold InIGVec; simp only [eval_cellVecPoly_4' u]; exact ⟨by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring⟩, by change eval u (cellVecPoly 4 4) ≠ 0; rw [eval_cellVecPoly_4']; exact one_ne_zero, fun b hb => by have hbv : b.1 < 4 := hb; fin_cases b <;> (first | (dsimp only at hbv; omega) | (change eval u (cellVecPoly 4 _) = 0; rw [eval_cellVecPoly_4']; rfl))⟩
  | 5, u => refine ⟨by unfold InIGVec; simp only [eval_cellVecPoly_5' u]; exact ⟨by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring⟩, by change eval u (cellVecPoly 5 5) ≠ 0; rw [eval_cellVecPoly_5']; exact one_ne_zero, fun b hb => by have hbv : b.1 < 5 := hb; fin_cases b <;> (first | (dsimp only at hbv; omega) | (change eval u (cellVecPoly 5 _) = 0; rw [eval_cellVecPoly_5']; rfl))⟩
  | 6, u => refine ⟨by unfold InIGVec; simp only [eval_cellVecPoly_6' u]; exact ⟨by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring⟩, by change eval u (cellVecPoly 6 6) ≠ 0; rw [eval_cellVecPoly_6']; exact one_ne_zero, fun b hb => by have hbv : b.1 < 6 := hb; fin_cases b <;> (first | (dsimp only at hbv; omega) | (change eval u (cellVecPoly 6 _) = 0; rw [eval_cellVecPoly_6']; rfl))⟩
  | 7, u => refine ⟨by unfold InIGVec; simp only [eval_cellVecPoly_7' u]; exact ⟨by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring⟩, by change eval u (cellVecPoly 7 7) ≠ 0; rw [eval_cellVecPoly_7']; exact one_ne_zero, fun b hb => by have hbv : b.1 < 7 := hb; fin_cases b <;> (first | (dsimp only at hbv; omega) | (change eval u (cellVecPoly 7 _) = 0; rw [eval_cellVecPoly_7']; rfl))⟩

noncomputable def cellPsi (a : Fin 8) (p : ProjSpace 9) : Fin (cellDim a) → ℂ :=
  let ia : Fin 10 := Fin.castLE (by omega) a
  fun s => p.rep (cellCols a s) / p.rep ia

lemma cellPsi_mk (a : Fin 8) {v : Fin 10 → ℂ} (hv : v ≠ 0) :
    cellPsi a (Projectivization.mk ℂ v hv) =
      fun s => v (cellCols a s) / v (Fin.castLE (by omega) a) := by
  let ia : Fin 10 := Fin.castLE (by omega) a
  have hmk := Projectivization.mk_rep (Projectivization.mk ℂ v hv)
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff_unit hv (Projectivization.rep_nonzero _)).mp hmk.symm
  ext s
  have h1 : (Projectivization.mk ℂ v hv).rep (cellCols a s) = (c : ℂ) * v (cellCols a s) :=
    congr_fun hc (cellCols a s)
  have h2 : (Projectivization.mk ℂ v hv).rep ia = (c : ℂ) * v ia := congr_fun hc ia
  change (Projectivization.mk ℂ v hv).rep (cellCols a s) /
    (Projectivization.mk ℂ v hv).rep ia = _
  rw [h1, h2]
  exact mul_div_mul_left _ _ c.ne_zero

lemma cellVec_recover (a : Fin 8) {v : Fin 10 → ℂ} (hc : InCellVec a v)
    (hv1 : v (Fin.castLE (by omega) a) = 1) :
    (fun j => eval (fun s => v (cellCols a s)) (cellVecPoly a j)) = v := by
  rcases hc with ⟨⟨h0, h1, h2, h3, h4, h5⟩, _, hlow⟩
  have h9 : v 9 = -v 8 := eq_neg_of_add_eq_zero_right h5
  have hz : ∀ (b : Fin 8), b.1 < a.1 → v (Fin.castLE (by omega) b) = 0 := fun b hb => hlow b hb
  fin_cases a
  · change v 0 = 1 at hv1
    ext j; fin_cases j <;> simp [cellVecPoly, cellCols, hv1, h9]
    · rw [hv1, h9] at h0; linear_combination -h0
    · rw [hv1] at h1; linear_combination -h1
    · rw [hv1, h9] at h2; linear_combination -h2
  · change v 1 = 1 at hv1
    have z0 : v 0 = 0 := hz 0 (by simp)
    have e9 : v 9 = v 2 * v 3 := by rw [z0, hv1] at h0; linear_combination -h0
    have e8 : v 8 = -(v 2 * v 3) := by linear_combination h5 - e9
    have e5 : v 5 = -(v 2 * (v 3 * v 3)) := by
      rw [z0, hv1, e8] at h1; linear_combination -h1
    have e7 : v 7 = v 2 * v 6 + v 2 * v 3 * v 4 := by
      rw [hv1, e8] at h3; linear_combination h3
    ext j; fin_cases j <;> simp [cellVecPoly, cellCols, z0, hv1, e5, e7, e8, e9]
  · change v 2 = 1 at hv1
    have z0 : v 0 = 0 := hz 0 (by simp)
    have z1 : v 1 = 0 := hz 1 (by simp)
    have e3 : v 3 = 0 := by rw [z0, z1, hv1] at h0; linear_combination h0
    have e5 : v 5 = -(v 8 * v 8) := by
      rw [z0, hv1, h9] at h2; linear_combination -h2
    have e6 : v 6 = v 8 * v 4 := by
      rw [z1, hv1] at h3; linear_combination -h3
    ext j; fin_cases j <;> simp [cellVecPoly, cellCols, z0, z1, hv1, e3, e5, e6, h9]
  · change v 3 = 1 at hv1
    have z0 : v 0 = 0 := hz 0 (by simp)
    have z1 : v 1 = 0 := hz 1 (by simp)
    have z2 : v 2 = 0 := hz 2 (by simp)
    have e8 : v 8 = 0 := by rw [z0, z1, hv1] at h1; linear_combination h1
    have e9 : v 9 = 0 := by rw [h9, e8, neg_zero]
    have e7 : v 7 = -(v 5 * v 4) := by
      rw [hv1, e9] at h4; linear_combination h4
    ext j; fin_cases j <;> simp [cellVecPoly, cellCols, z0, z1, z2, hv1, e7, e8, e9]
  · change v 4 = 1 at hv1
    have z0 : v 0 = 0 := hz 0 (by simp)
    have z1 : v 1 = 0 := hz 1 (by simp)
    have z2 : v 2 = 0 := hz 2 (by simp)
    have z3 : v 3 = 0 := hz 3 (by simp)
    obtain ⟨e8, e9⟩ := v89_eq_zero_of_low ⟨h0, h1, h2, h3, h4, h5⟩ z0 z2
    have e5 : v 5 = 0 := by rw [z3, e9, hv1] at h4; linear_combination h4
    ext j; fin_cases j <;> simp [cellVecPoly, cellCols, z0, z1, z2, z3, hv1, e5, e8, e9]
  · change v 5 = 1 at hv1
    have z0 : v 0 = 0 := hz 0 (by simp); have z1 : v 1 = 0 := hz 1 (by simp)
    have z2 : v 2 = 0 := hz 2 (by simp); have z3 : v 3 = 0 := hz 3 (by simp)
    have z4 : v 4 = 0 := hz 4 (by simp)
    obtain ⟨e8, e9⟩ := v89_eq_zero_of_low ⟨h0, h1, h2, h3, h4, h5⟩ z0 z2
    ext j; fin_cases j <;> simp [cellVecPoly, cellCols, z0, z1, z2, z3, z4, hv1, e8, e9]
  · change v 6 = 1 at hv1
    have z0 : v 0 = 0 := hz 0 (by simp); have z1 : v 1 = 0 := hz 1 (by simp)
    have z2 : v 2 = 0 := hz 2 (by simp); have z3 : v 3 = 0 := hz 3 (by simp)
    have z4 : v 4 = 0 := hz 4 (by simp); have z5 : v 5 = 0 := hz 5 (by simp)
    obtain ⟨e8, e9⟩ := v89_eq_zero_of_low ⟨h0, h1, h2, h3, h4, h5⟩ z0 z2
    ext j; fin_cases j <;> simp [cellVecPoly, cellCols, z0, z1, z2, z3, z4, z5, hv1, e8, e9]
  · change v 7 = 1 at hv1
    have z0 : v 0 = 0 := hz 0 (by simp); have z1 : v 1 = 0 := hz 1 (by simp)
    have z2 : v 2 = 0 := hz 2 (by simp); have z3 : v 3 = 0 := hz 3 (by simp)
    have z4 : v 4 = 0 := hz 4 (by simp); have z5 : v 5 = 0 := hz 5 (by simp)
    have z6 : v 6 = 0 := hz 6 (by simp)
    obtain ⟨e8, e9⟩ := v89_eq_zero_of_low ⟨h0, h1, h2, h3, h4, h5⟩ z0 z2
    ext j; fin_cases j <;>
      simp [cellVecPoly, cellCols, z0, z1, z2, z3, z4, z5, z6, hv1, e8, e9]


lemma isAlgebraicAffineSpace_bbCell (a : Fin 8) :
    IsAlgebraicAffineSpace (bbCell IG25 igAct igLam (stdPt (Fin.castLE (by omega) a))) := by
  let ia : Fin 10 := Fin.castLE (by omega) a
  refine ⟨cellDim a, cellPhi a, cellPsi a, cellPhi_mem a, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [cellPhi, chartToProj, cellPsi_mk a _, chartVec_cellPhi]
    have h1 : eval u (cellVecPoly a (Fin.castLE (by omega) a)) = 1 := by
      fin_cases a <;> exact map_one _
    ext s; dsimp only; rw [h1, div_one]
    exact (show ∀ (b : Fin 8) (w : Fin (cellDim b) → ℂ) (t : Fin (cellDim b)),
        eval w (cellVecPoly b (cellCols b t)) = w t from fun b => by
      fin_cases b <;> intro w t
      · fin_cases t <;> exact eval_X _
      · fin_cases t <;> exact eval_X _
      · fin_cases t <;> exact eval_X _
      · fin_cases t <;> exact eval_X _
      · fin_cases t <;> exact eval_X _
      · fin_cases t <;> exact eval_X _
      · fin_cases t; exact eval_X _
      · exact t.elim0) a u s
  · intro p hp
    induction p using Projectivization.ind with | h v hv =>
    have hc : InCellVec a v := (mem_bbCell_mk hv).mp hp
    set z : Fin 9 → ℂ := fun r => v (ia.succAbove r) / v ia
    have hpeq : Projectivization.mk ℂ v hv = chartToProj ia z :=
      eq_chartToProj_of_ne_zero hv hc.2.1
    have hzc : InCellVec a (chartVec ia z) := by
      rw [hpeq] at hp; exact (mem_bbCell_mk (chartVec_ne_zero ia z)).mp hp
    rw [hpeq]
    have hzi : chartVec ia z ia = 1 := Fin.insertNth_apply_same (α := fun _ => ℂ) ia (1 : ℂ) z
    rw [chartToProj, cellPsi_mk a _]
    have hps : (fun s => chartVec ia z (cellCols a s) / chartVec ia z ia) =
        fun s => chartVec ia z (cellCols a s) := funext fun s => by rw [hzi, div_one]
    rw [hps, cellPhi, chartToProj]
    congr 1
    rw [chartVec_cellPhi]
    exact cellVec_recover a hzc hzi
  · intro _
    refine ⟨ia, fun r => cellVecPoly a (ia.succAbove r), 1,
      by simp, fun u _ => ?_⟩
    change cellPhi a u = chartToProj ia (fun r => eval u (cellVecPoly a (ia.succAbove r)) / eval u 1)
    simp_rw [map_one, div_one]; rfl
  · intro p₀ hp₀
    induction p₀ using Projectivization.ind with | h v hv =>
    have hc : InCellVec a v := (mem_bbCell_mk hv).mp hp₀
    refine ⟨ia, fun r => v (ia.succAbove r) / v ia,
      fun s => restrictChartPoly ia (X (cellCols a s)), 1,
      (eq_chartToProj_of_ne_zero hv hc.2.1).symm, by simp,
      fun z _ _ => ?_⟩
    rw [chartToProj, cellPsi_mk a (chartVec_ne_zero ia z)]
    have hzi : chartVec ia z ia = 1 := Fin.insertNth_apply_same (α := fun _ => ℂ) ia 1 z
    ext s; dsimp only
    rw [hzi, eval_restrictChartPoly, map_one, eval_X]

/- Closure poset and exact stratification property for all 8 cells. -/

def cellAbove : Fin 8 → Set (Fin 8)
  | 0 => {0, 1, 2, 3, 4, 5, 6, 7}
  | 1 => {1, 2, 3, 4, 5, 6, 7}
  | 2 => {2, 4, 5, 6, 7}
  | 3 => {3, 4, 5, 6, 7}
  | 4 => {4, 6, 7}
  | 5 => {5, 6, 7}
  | 6 => {6, 7}
  | 7 => {7}

def cellVanish : Fin 8 → Set (Fin 10)
  | 0 => ∅
  | 1 => {0}
  | 2 => {0, 1, 3}
  | 3 => {0, 1, 2, 8, 9}
  | 4 => {0, 1, 2, 3, 5, 8, 9}
  | 5 => {0, 1, 2, 3, 4, 8, 9}
  | 6 => {0, 1, 2, 3, 4, 5, 8, 9}
  | 7 => {0, 1, 2, 3, 4, 5, 6, 8, 9}

lemma bbCell_subset_closure_step {a b : Fin 8}
    (h : ∀ u : Fin (cellDim b) → ℂ,
      ∃ (g : ℂˣ → (Fin (cellDim a) → ℂ)) (s : ℂˣ → ℂˣ),
        Filter.Tendsto (fun α : ℂˣ => fun j : Fin 10 =>
          (s α : ℂ) * eval (g α) (cellVecPoly a j))
          puncturedZeroFilter (nhds (fun j : Fin 10 => eval u (cellVecPoly b j)))) :
    bbCell IG25 igAct igLam (stdPt (Fin.castLE (by omega) b)) ⊆
      projClosure (bbCell IG25 igAct igLam (stdPt (Fin.castLE (by omega) a))) := by
  intro p hp
  have hpeq : cellPhi b (cellPsi b p) = p := by
    induction p using Projectivization.ind with | h v hv =>
    have hc : InCellVec b v := (mem_bbCell_mk hv).mp hp
    let ib : Fin 10 := Fin.castLE (by omega) b
    have h1 := eq_chartToProj_of_ne_zero hv hc.2.1
    set z : Fin 9 → ℂ := fun r => v (ib.succAbove r) / v ib
    have hzc : InCellVec b (chartVec ib z) := by
      rw [h1] at hp; exact (mem_bbCell_mk (chartVec_ne_zero ib z)).mp hp
    rw [h1, chartToProj, cellPsi_mk b _]
    have hzi : chartVec ib z ib = 1 := Fin.insertNth_apply_same (α := fun _ => ℂ) ib 1 z
    have hps : (fun s => chartVec ib z (cellCols b s) / chartVec ib z ib) =
        fun s => chartVec ib z (cellCols b s) := funext fun s => by rw [hzi, div_one]
    rw [hps, cellPhi, chartToProj]
    congr 1; rw [chartVec_cellPhi]; exact cellVec_recover b hzc hzi
  rw [← hpeq]
  set u : Fin (cellDim b) → ℂ := cellPsi b p
  obtain ⟨g, s, hlim⟩ := h u
  let ib : Fin 10 := Fin.castLE (by omega) b
  let ia : Fin 10 := Fin.castLE (by omega) a
  have hw : (fun j : Fin 10 => eval u (cellVecPoly b j)) ≠ 0 := by
    rw [← chartVec_cellPhi]; exact chartVec_ne_zero ib _
  have hmkb : Projectivization.mk ℂ (fun j => eval u (cellVecPoly b j)) hw = cellPhi b u := by
    rw [cellPhi, chartToProj, mk_eq_mk_iff_unit]
    exact ⟨1, by rw [one_smul]; exact chartVec_cellPhi b u⟩
  have hγ0 : ∀ α : ℂˣ,
      (fun j : Fin 10 => (s α : ℂ) * eval (g α) (cellVecPoly a j)) ≠ 0 := by
    intro α h0
    have h1 : eval (g α) (cellVecPoly a ia) = 1 := by fin_cases a <;> exact map_one _
    have h0i : (s α : ℂ) * eval (g α) (cellVecPoly a ia) = 0 := congr_fun h0 ia
    rw [h1, mul_one] at h0i
    exact (s α).ne_zero h0i
  refine mem_projClosure_of_curve hw hmkb _ hγ0 (fun α => ?_) hlim
  have hmka : Projectivization.mk ℂ
      (fun j : Fin 10 => (s α : ℂ) * eval (g α) (cellVecPoly a j)) (hγ0 α) =
      cellPhi a (g α) := by
    symm
    rw [cellPhi, chartToProj, mk_eq_mk_iff_unit]
    exact ⟨s α, funext fun j => by
      change (s α : ℂ) * eval (g α) (cellVecPoly a j) = (s α : ℂ) * chartVec ia _ j
      rw [chartVec_cellPhi]⟩
  rw [hmka]
  exact cellPhi_mem a (g α)

lemma tendsto_add_zero_mul (c : ℂ) :
    Filter.Tendsto (fun α : ℂˣ => (α : ℂ) * c) puncturedZeroFilter (nhds 0) := by
  simpa using tendsto_coe_puncturedZero.mul_const c

lemma cover_edges :
    let C : Fin 8 → Set (ProjSpace 9) :=
      fun a => bbCell IG25 igAct igLam (stdPt (Fin.castLE (by omega) a))
    (C 1 ⊆ projClosure (C 0)) ∧
    (C 2 ⊆ projClosure (C 1)) ∧
    (C 3 ⊆ projClosure (C 1)) ∧
    (C 4 ⊆ projClosure (C 2)) ∧
    (C 5 ⊆ projClosure (C 2)) ∧
    (C 4 ⊆ projClosure (C 3)) ∧
    (C 5 ⊆ projClosure (C 3)) ∧
    (C 6 ⊆ projClosure (C 4)) ∧
    (C 6 ⊆ projClosure (C 5)) ∧
    (C 7 ⊆ projClosure (C 6)) := by
  have hα : Filter.Tendsto (fun α : ℂˣ => (α : ℂ)) puncturedZeroFilter (nhds 0) :=
    tendsto_coe_puncturedZero
  have inv_c : ∀ α : ℂˣ, (α : ℂ) * (α : ℂ)⁻¹ = 1 := fun α => mul_inv_cancel₀ α.ne_zero
  have mk_lim : ∀ (f : ℂ → ℂ) (y : ℂ), Continuous f → f 0 = y →
      Filter.Tendsto (fun α : ℂˣ => f (α : ℂ)) puncturedZeroFilter (nhds y) :=
    fun f y hf hy => hy ▸ (hf.tendsto 0).comp hα
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 0 → 1
    refine bbCell_subset_closure_step (a := 0) (b := 1) fun (u : Fin 4 → ℂ) => ?_
    refine ⟨fun α => (![(α : ℂ)⁻¹, u 0 * (α : ℂ)⁻¹, u 1 * (α : ℂ)⁻¹,
        -(u 0 * (u 1 * u 1)) * (α : ℂ)⁻¹ - u 1 * u 2 + u 3,
        -(u 0 * u 1) * (α : ℂ)⁻¹ - u 2] : Fin 5 → ℂ),
      fun α => α, tendsto_pi_nhds.mpr fun j => ?_⟩
    simp only [eval_cellVecPoly_0' _, eval_cellVecPoly_1' _]
    fin_cases j <;> (dsimp; try simp_rw [mul_zero])
    · exact mk_lim (fun z => z * 1) 0 (continuous_id.mul continuous_const) (by ring)
    · exact (mk_lim (fun _ => 1) 1 continuous_const rfl).congr fun α => (inv_c α).symm
    · exact (mk_lim (fun _ => u 0) (u 0) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun _ => u 1) (u 1) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun _ => u 2) (u 2) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]; try ring
    · exact (mk_lim (fun z => -(u 0 * (u 1 * u 1)) + z * (u 3 - u 1 * u 2))
        (-(u 0 * (u 1 * u 1))) (by fun_prop) (by ring)).congr fun α => by
        field_simp [α.ne_zero]; try ring
    · exact (mk_lim (fun _ => u 3) (u 3) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]; try ring
    · exact (mk_lim (fun z => u 0 * u 3 + u 0 * u 1 * u 2 + z * (u 2 * u 2))
        (u 0 * u 3 + u 0 * u 1 * u 2) (by fun_prop) (by ring)).congr fun α => by
        field_simp [α.ne_zero]; try ring
    · exact (mk_lim (fun z => -(u 0 * u 1) - z * u 2) (-(u 0 * u 1))
        (by fun_prop) (by ring)).congr fun α => by field_simp [α.ne_zero]; try ring
    · exact (mk_lim (fun z => u 0 * u 1 + z * u 2) (u 0 * u 1)
        (by fun_prop) (by ring)).congr fun α => by field_simp [α.ne_zero]; try ring
  · -- 1 → 2
    refine bbCell_subset_closure_step (a := 1) (b := 2) fun (u : Fin 3 → ℂ) => ?_
    refine ⟨fun α => (![(α : ℂ)⁻¹, -u 2, u 0 * (α : ℂ)⁻¹, u 2 * u 0 * (α : ℂ)⁻¹ + u 1] : Fin 4 → ℂ),
      fun α => α, tendsto_pi_nhds.mpr fun j => ?_⟩
    simp only [eval_cellVecPoly_1' _, eval_cellVecPoly_2' _]
    fin_cases j <;> (dsimp; try simp_rw [mul_zero])
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun z => z * 1) 0 (continuous_id.mul continuous_const) (by ring)
    · exact (mk_lim (fun _ => 1) 1 continuous_const rfl).congr fun α => (inv_c α).symm
    · exact mk_lim (fun z => z * (-u 2)) 0 (by fun_prop) (by ring)
    · exact (mk_lim (fun _ => u 0) (u 0) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun _ => -(u 2 * u 2)) (-(u 2 * u 2)) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]; try ring
    · exact (mk_lim (fun z => u 2 * u 0 + z * u 1) (u 2 * u 0) (by fun_prop) (by ring)).congr
        fun α => by field_simp [α.ne_zero]; try ring
    · exact (mk_lim (fun _ => u 1) (u 1) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]; try ring
    · exact (mk_lim (fun _ => u 2) (u 2) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]; try ring
    · exact (mk_lim (fun _ => -u 2) (-u 2) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]; try ring
  · -- 1 → 3
    refine bbCell_subset_closure_step (a := 1) (b := 3) fun (u : Fin 3 → ℂ) => ?_
    refine ⟨fun α => (![-(u 1 * (α : ℂ)), (α : ℂ)⁻¹, u 0 * (α : ℂ)⁻¹, u 2 * (α : ℂ)⁻¹] : Fin 4 → ℂ),
      fun α => α, tendsto_pi_nhds.mpr fun j => ?_⟩
    simp only [eval_cellVecPoly_1' _, eval_cellVecPoly_3' _]
    fin_cases j <;> (dsimp; try simp_rw [mul_zero])
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun z => z * 1) 0 (continuous_id.mul continuous_const) (by ring)
    · exact mk_lim (fun z => z * -(u 1 * z)) 0 (by fun_prop) (by ring)
    · exact (mk_lim (fun _ => 1) 1 continuous_const rfl).congr fun α => (inv_c α).symm
    · exact (mk_lim (fun _ => u 0) (u 0) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun _ => u 1) (u 1) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]; try ring
    · exact (mk_lim (fun _ => u 2) (u 2) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun z => -(u 1 * u 0) - z * (u 1 * u 2)) (-(u 1 * u 0))
        (by fun_prop) (by ring)).congr fun α => by field_simp [α.ne_zero]; try ring
    · exact (mk_lim (fun z => z * u 1) 0 (by fun_prop) (by ring)).congr fun α => by
        field_simp [α.ne_zero]; try ring
    · exact (mk_lim (fun z => -(z * u 1)) 0 (by fun_prop) (by ring)).congr fun α => by
        field_simp [α.ne_zero]; try ring
  · -- 2 → 4
    refine bbCell_subset_closure_step (a := 2) (b := 4) fun (u : Fin 2 → ℂ) => ?_
    refine ⟨fun α => (![(α : ℂ)⁻¹, u 1 * (α : ℂ)⁻¹, u 0] : Fin 3 → ℂ), fun α => α,
      tendsto_pi_nhds.mpr fun j => ?_⟩
    simp only [eval_cellVecPoly_2' _, eval_cellVecPoly_4' _]
    fin_cases j <;> (dsimp; try simp_rw [mul_zero])
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun z => z * 1) 0 (continuous_id.mul continuous_const) (by ring)
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact (mk_lim (fun _ => 1) 1 continuous_const rfl).congr fun α => (inv_c α).symm
    · exact mk_lim (fun z => z * -(u 0 * u 0)) 0 (by fun_prop) (by ring)
    · exact (mk_lim (fun _ => u 0) (u 0) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun _ => u 1) (u 1) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
    · exact mk_lim (fun z => z * u 0) 0 (by fun_prop) (by ring)
    · exact mk_lim (fun z => z * -u 0) 0 (by fun_prop) (by ring)
  · -- 2 → 5
    refine bbCell_subset_closure_step (a := 2) (b := 5) fun (u : Fin 2 → ℂ) => ?_
    refine ⟨fun α => (![-(u 0 * (α : ℂ)⁻¹), -(u 1 * ((α : ℂ)⁻¹ * (α : ℂ)⁻¹)), (α : ℂ)⁻¹] : Fin 3 → ℂ),
      fun α => -(α * α), tendsto_pi_nhds.mpr fun j => ?_⟩
    simp only [eval_cellVecPoly_2' _, eval_cellVecPoly_5' _, Units.val_neg, Units.val_mul]
    fin_cases j <;> (dsimp; try simp_rw [mul_zero])
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun z => -(z * z) * 1) 0 (by fun_prop) (by ring)
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact (mk_lim (fun z => z * u 0) 0 (by fun_prop) (by ring)).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun _ => 1) 1 continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun _ => u 0) (u 0) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun _ => u 1) (u 1) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun z => -z) 0 (by fun_prop) (by ring)).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun z => z * 1) 0 (continuous_id.mul continuous_const) (by ring)).congr fun α => by
        field_simp [α.ne_zero]
  · -- 3 → 4
    refine bbCell_subset_closure_step (a := 3) (b := 4) fun (u : Fin 2 → ℂ) => ?_
    refine ⟨fun α => (![(α : ℂ)⁻¹, -u 1, u 0 * (α : ℂ)⁻¹] : Fin 3 → ℂ), fun α => α,
      tendsto_pi_nhds.mpr fun j => ?_⟩
    simp only [eval_cellVecPoly_3' _, eval_cellVecPoly_4' _]
    fin_cases j <;> (dsimp; try simp_rw [mul_zero])
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun z => z * 1) 0 (continuous_id.mul continuous_const) (by ring)
    · exact (mk_lim (fun _ => 1) 1 continuous_const rfl).congr fun α => (inv_c α).symm
    · exact mk_lim (fun z => z * -u 1) 0 (by fun_prop) (by ring)
    · exact (mk_lim (fun _ => u 0) (u 0) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun _ => u 1) (u 1) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]; try ring
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
  · -- 3 → 5
    refine bbCell_subset_closure_step (a := 3) (b := 5) fun (u : Fin 2 → ℂ) => ?_
    refine ⟨fun α => (![-u 1, (α : ℂ)⁻¹, u 0 * (α : ℂ)⁻¹] : Fin 3 → ℂ), fun α => α,
      tendsto_pi_nhds.mpr fun j => ?_⟩
    simp only [eval_cellVecPoly_3' _, eval_cellVecPoly_5' _]
    fin_cases j <;> (dsimp; try simp_rw [mul_zero])
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun z => z * 1) 0 (continuous_id.mul continuous_const) (by ring)
    · exact mk_lim (fun z => z * -u 1) 0 (by fun_prop) (by ring)
    · exact (mk_lim (fun _ => 1) 1 continuous_const rfl).congr fun α => (inv_c α).symm
    · exact (mk_lim (fun _ => u 0) (u 0) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
    · exact (mk_lim (fun _ => u 1) (u 1) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]; try ring
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
  · -- 4 → 6
    refine bbCell_subset_closure_step (a := 4) (b := 6) fun (u : Fin 1 → ℂ) => ?_
    refine ⟨fun α => (![(α : ℂ)⁻¹, u 0 * (α : ℂ)⁻¹] : Fin 2 → ℂ), fun α => α,
      tendsto_pi_nhds.mpr fun j => ?_⟩
    simp only [eval_cellVecPoly_4' _, eval_cellVecPoly_6' _]
    fin_cases j <;> (dsimp; try simp_rw [mul_zero])
    any_goals exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun z => z * 1) 0 (continuous_id.mul continuous_const) (by ring)
    · exact (mk_lim (fun _ => 1) 1 continuous_const rfl).congr fun α => (inv_c α).symm
    · exact (mk_lim (fun _ => u 0) (u 0) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
  · -- 5 → 6
    refine bbCell_subset_closure_step (a := 5) (b := 6) fun (u : Fin 1 → ℂ) => ?_
    refine ⟨fun α => (![(α : ℂ)⁻¹, u 0 * (α : ℂ)⁻¹] : Fin 2 → ℂ), fun α => α,
      tendsto_pi_nhds.mpr fun j => ?_⟩
    simp only [eval_cellVecPoly_5' _, eval_cellVecPoly_6' _]
    fin_cases j <;> (dsimp; try simp_rw [mul_zero])
    any_goals exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun z => z * 1) 0 (continuous_id.mul continuous_const) (by ring)
    · exact (mk_lim (fun _ => 1) 1 continuous_const rfl).congr fun α => (inv_c α).symm
    · exact (mk_lim (fun _ => u 0) (u 0) continuous_const rfl).congr fun α => by
        field_simp [α.ne_zero]
  · -- 6 → 7
    refine bbCell_subset_closure_step (a := 6) (b := 7) fun (_ : Fin 0 → ℂ) => ?_
    refine ⟨fun α => (![(α : ℂ)⁻¹] : Fin 1 → ℂ), fun α => α, tendsto_pi_nhds.mpr fun j => ?_⟩
    simp only [eval_cellVecPoly_6' _, eval_cellVecPoly_7' _]
    fin_cases j <;> (dsimp; try simp_rw [mul_zero])
    any_goals exact mk_lim (fun _ => 0) 0 continuous_const (by ring)
    · exact mk_lim (fun z => z * 1) 0 (continuous_id.mul continuous_const) (by ring)
    · exact (mk_lim (fun _ => 1) 1 continuous_const rfl).congr fun α => (inv_c α).symm

lemma projClosure_bbCell_eq (a : Fin 8) :
    projClosure (bbCell IG25 igAct igLam (stdPt (Fin.castLE (by omega) a))) =
      ⋃ b ∈ cellAbove a, bbCell IG25 igAct igLam (stdPt (Fin.castLE (by omega) b)) := by
  let C : Fin 8 → Set (ProjSpace 9) :=
    fun c => bbCell IG25 igAct igLam (stdPt (Fin.castLE (by omega) c))
  change closure (C a) = ⋃ b ∈ cellAbove a, C b
  refine Set.Subset.antisymm ?_ ?_
  · let Z : Set (ProjSpace 9) :=
      IG25 ∩ homogZeroLocus ((fun j : Fin 10 => (X j : MvPolynomial (Fin 10) ℂ)) '' cellVanish a)
    have hZcl : IsClosed Z := isClosed_IG25.inter
      (isClosed_homogZeroLocus _ (by rintro _ ⟨j, _, rfl⟩; exact ⟨1, isHomogeneous_X ℂ j⟩))
    have hCaZ : C a ⊆ Z := by
      intro p hp
      induction p using Projectivization.ind with | h v hv =>
      have hc : InCellVec a v := (mem_bbCell_mk hv).mp hp
      refine ⟨(mem_IG25_mk hv).mpr hc.1, ?_⟩
      rw [mem_homogZeroLocus_mk (by rintro _ ⟨j, _, rfl⟩; exact ⟨1, isHomogeneous_X ℂ j⟩)]
      rintro _ ⟨j, hj, rfl⟩
      rw [eval_X]
      rcases hc with ⟨hIG, _, hlow⟩
      by_cases hlt : j.1 < a.1
      · exact hlow ⟨j.1, by omega⟩ hlt
      · have h89 : a.1 ≥ 4 → v 8 = 0 ∧ v 9 = 0 := fun ha4 =>
          v89_eq_zero_of_low hIG (hlow 0 (show (0 : ℕ) < a.1 by omega))
            (hlow 2 (show (2 : ℕ) < a.1 by omega))
        have h3_89 : a = 3 → v 8 = 0 ∧ v 9 = 0 := fun ha3 => by
          subst ha3
          have z0 : v 0 = 0 := hlow 0 (by simp)
          have z1 : v 1 = 0 := hlow 1 (by simp)
          have h3ne : v 3 ≠ 0 := ((mem_bbCell_mk hv).mp hp).2.1
          have h8 : v 8 = 0 := mul_right_cancel₀ h3ne
            (by have h1 := hIG.2.1; rw [z0, z1] at h1; linear_combination h1)
          exact ⟨h8, by linear_combination hIG.2.2.2.2.2 - h8⟩
        by_cases h23 : a = 2 ∧ j = 3
        · rcases h23 with ⟨rfl, rfl⟩
          have z0 : v 0 = 0 := hlow 0 (by simp)
          have z1 : v 1 = 0 := hlow 1 (by simp)
          have h2ne : v 2 ≠ 0 := ((mem_bbCell_mk hv).mp hp).2.1
          exact mul_left_cancel₀ h2ne (by have h0 := hIG.1; rw [z0, z1] at h0; linear_combination h0)
        · by_cases h45 : a = 4 ∧ j = 5
          · rcases h45 with ⟨rfl, rfl⟩
            have z3 : v 3 = 0 := hlow 3 (by simp)
            have z9 : v 9 = 0 := (h89 (by simp)).2
            have h4ne : v 4 ≠ 0 := ((mem_bbCell_mk hv).mp hp).2.1
            exact mul_right_cancel₀ h4ne
              (by have h4 := hIG.2.2.2.2.1; rw [z3, z9] at h4; linear_combination h4)
          · have hcases : (a = 3 ∨ a.1 ≥ 4) ∧ (j = 8 ∨ j = 9) := by
              fin_cases a <;> fin_cases j <;> simp [cellVanish] at hj hlt h23 h45 ⊢
            have hpair : v 8 = 0 ∧ v 9 = 0 := hcases.1.elim h3_89 h89
            rcases hcases.2 with rfl | rfl
            exacts [hpair.1, hpair.2]
    have hZsub : Z ⊆ ⋃ b ∈ cellAbove a, C b := by
      intro p ⟨hpIG, hpV⟩
      induction p using Projectivization.ind with | h v hv =>
      rw [mem_homogZeroLocus_mk (by rintro _ ⟨j, _, rfl⟩; exact ⟨1, isHomogeneous_X ℂ j⟩)] at hpV
      obtain ⟨b, hb⟩ := exists_inCellVec hv ((mem_IG25_mk hv).mp hpIG)
      refine Set.mem_biUnion ?_ ((mem_bbCell_mk hv).mpr hb)
      by_contra hnot
      have hmem : (Fin.castLE (by omega) b : Fin 10) ∈ cellVanish a := by
        fin_cases a <;> fin_cases b <;> simp [cellAbove, cellVanish] at hnot ⊢
      exact hb.2.1 (by simpa using hpV _ ⟨_, hmem, rfl⟩)
    exact (closure_minimal hCaZ hZcl).trans hZsub
  · rcases cover_edges with ⟨e01, e12, e13, e24, e25, e34, e35, e46, e56, e67⟩
    have tr : ∀ {x y z : Fin 8}, C x ⊆ closure (C y) → C y ⊆ closure (C z) →
        C x ⊆ closure (C z) := fun h1 h2 => h1.trans (closure_minimal h2 isClosed_closure)
    have e47 := tr e67 e46
    have e57 := tr e67 e56
    have e26 := tr e46 e24; have e27 := tr e47 e24
    have e36 := tr e46 e34; have e37 := tr e47 e34
    have e14 := tr e24 e12; have e15 := tr e25 e12; have e16 := tr e26 e12; have e17 := tr e27 e12
    have e02 := tr e12 e01; have e03 := tr e13 e01; have e04 := tr e14 e01
    have e05 := tr e15 e01; have e06 := tr e16 e01; have e07 := tr e17 e01
    refine Set.iUnion₂_subset fun b hb => ?_
    fin_cases a <;> fin_cases b <;> simp [cellAbove] at hb
    exacts [subset_closure, e01, e02, e03, e04, e05, e06, e07,
      subset_closure, e12, e13, e14, e15, e16, e17,
      subset_closure, e24, e25, e26, e27,
      subset_closure, e34, e35, e36, e37,
      subset_closure, e46, e47,
      subset_closure, e56, e57,
      subset_closure, e67,
      subset_closure]

lemma isBBStratification_IG25 : IsBBStratification IG25 igAct igLam := by
  refine ⟨isAlgCocharacter_mkCochar igLamWt, cocharFixedPoints_eq, ?_, ?_, ?_, ?_⟩
  · intro y hy
    induction y using Projectivization.ind with | h v hv =>
    obtain ⟨a, ha⟩ := exists_inCellVec hv ((mem_IG25_mk hv).mp hy)
    rw [torusFixedPoints_eq]
    exact ⟨stdPt (Fin.castLE (by omega) a), ⟨a, rfl⟩, (mem_bbCell_mk hv).mpr ha⟩
  · intro x hx t y hy
    rw [torusFixedPoints_eq] at hx
    obtain ⟨a, rfl⟩ := hx
    induction y using Projectivization.ind with | h v hv =>
    have hc : InCellVec a v := (mem_bbCell_mk hv).mp hy
    rw [igAct_mk, mem_bbCell_mk]
    refine ⟨(mem_IG25_mk _).mp (igAct_mk t hv ▸ igAct_mem_IG25 t hy.1),
      mul_ne_zero (charEval _ t).ne_zero hc.2.1,
      fun b hb => by simp [scaleLin, hc.2.2 b hb]⟩
  · intro x hx
    rw [torusFixedPoints_eq] at hx
    obtain ⟨a, rfl⟩ := hx
    exact isAlgebraicAffineSpace_bbCell a
  · intro x hx
    rw [torusFixedPoints_eq] at hx
    obtain ⟨a, rfl⟩ := hx
    refine ⟨(fun b : Fin 8 => stdPt (Fin.castLE (by omega) b)) '' cellAbove a, ?_, ?_⟩
    · rw [torusFixedPoints_eq]; rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
    · rw [projClosure_bbCell_eq a, Set.biUnion_image]

/-! ### Section 5: Smoothness and Zariski irreducibility of `IG(2, 5)` -/

lemma isProjIrreducible_IG25 : IsProjIrreducible IG25 := by
  refine ⟨⟨stdPt 0, stdPt_mem_IG25 0⟩, fun Z₁ Z₂ hZ₁ hZ₂ hcov => ?_⟩
  obtain ⟨S₁, hS₁, rfl⟩ := hZ₁
  obtain ⟨S₂, hS₂, rfl⟩ := hZ₂
  let C0 := bbCell IG25 igAct igLam (stdPt 0)
  have hdense : IG25 ⊆ closure C0 := by
    intro p hp
    induction p using Projectivization.ind with | h v hv =>
    obtain ⟨a, ha⟩ := exists_inCellVec hv ((mem_IG25_mk hv).mp hp)
    have hcl := projClosure_bbCell_eq 0
    change closure C0 = _ at hcl
    rw [hcl]
    exact Set.mem_biUnion (by fin_cases a <;> simp [cellAbove]) ((mem_bbCell_mk hv).mpr ha)
  suffices C0 ⊆ homogZeroLocus S₁ ∨ C0 ⊆ homogZeroLocus S₂ by
    rcases this with h1 | h2
    · left; exact hdense.trans (closure_minimal h1 (isClosed_homogZeroLocus S₁ hS₁))
    · right; exact hdense.trans (closure_minimal h2 (isClosed_homogZeroLocus S₂ hS₂))
  let pull : MvPolynomial (Fin 10) ℂ → MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.eval₂ MvPolynomial.C (cellVecPoly 0)
  have hpull : ∀ (f : MvPolynomial (Fin 10) ℂ) (u : Fin 5 → ℂ),
      eval u (pull f) = eval (fun j => eval u (cellVecPoly 0 j)) f := by
    intro f u; induction f using MvPolynomial.induction_on with
    | C c => simp [pull]
    | add p q hp hq => simp [pull, hp, hq]
    | mul_X p j hp => simp [pull, hp]
  have hmemZ : ∀ (S : Set (MvPolynomial (Fin 10) ℂ)),
      (∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k) → ∀ u : Fin 5 → ℂ,
      cellPhi 0 u ∈ homogZeroLocus S ↔ ∀ f ∈ S, eval u (pull f) = 0 := by
    intro S hS u
    simp only [cellPhi, chartToProj, mem_homogZeroLocus_mk hS, hpull]
    exact forall₂_congr fun f _ => by rw [chartVec_cellPhi 0 u]
  have hsurj : ∀ p ∈ C0, ∃ u : Fin 5 → ℂ, cellPhi 0 u = p := by
    intro p hp
    induction p using Projectivization.ind with | h v hv =>
    have hc : InCellVec 0 v := (mem_bbCell_mk hv).mp hp
    have h1 := eq_chartToProj_of_ne_zero hv hc.2.1
    set z : Fin 9 → ℂ := fun r => v ((0 : Fin 10).succAbove r) / v 0
    have hzc : InCellVec 0 (chartVec 0 z) := by
      rw [h1] at hp; exact (mem_bbCell_mk (chartVec_ne_zero 0 z)).mp hp
    have hzi : chartVec 0 z 0 = 1 := Fin.insertNth_apply_same (α := fun _ => ℂ) 0 1 z
    refine ⟨fun s => chartVec 0 z (cellCols 0 s), ?_⟩
    rw [h1, cellPhi, chartToProj, chartToProj]
    congr 1; rw [chartVec_cellPhi]; exact cellVec_recover 0 hzc hzi
  by_contra hnot
  rw [not_or, Set.not_subset, Set.not_subset] at hnot
  rcases hnot with ⟨⟨p₁, hp₁, hnp₁⟩, ⟨p₂, hp₂, hnp₂⟩⟩
  obtain ⟨u₁, rfl⟩ := hsurj p₁ hp₁
  obtain ⟨u₂, rfl⟩ := hsurj p₂ hp₂
  rw [hmemZ S₁ hS₁] at hnp₁; push Not at hnp₁; obtain ⟨f₁, hf₁, hne₁⟩ := hnp₁
  rw [hmemZ S₂ hS₂] at hnp₂; push Not at hnp₂; obtain ⟨f₂, hf₂, hne₂⟩ := hnp₂
  have hp1 : pull f₁ ≠ 0 := fun h => hne₁ (by simp [h])
  have hp2 : pull f₂ ≠ 0 := fun h => hne₂ (by simp [h])
  have hprod : pull f₁ * pull f₂ ≠ 0 := mul_ne_zero hp1 hp2
  have hexu : ∃ u : Fin 5 → ℂ, eval u (pull f₁ * pull f₂) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hprod (MvPolynomial.funext fun u => by simp [hall u])
  obtain ⟨u, hu⟩ := hexu
  rw [map_mul] at hu
  rcases hcov ((cellPhi_mem 0 u).1) with h1 | h2
  · exact (mul_ne_zero_iff.mp hu).1 (((hmemZ S₁ hS₁ u).mp h1) f₁ hf₁)
  · exact (mul_ne_zero_iff.mp hu).2 (((hmemZ S₂ hS₂ u).mp h2) f₂ hf₂)

lemma isSmoothProjVariety_IG25 : IsSmoothProjVariety 5 IG25 := by
  refine ⟨by omega, isProjZariskiClosed_IG25, isProjIrreducible_IG25, fun p hp => ?_⟩
  induction p using Projectivization.ind with | h v hv =>
  have hIG : InIGVec v := (mem_IG25_mk hv).mp hp
  have hex : ∃ c : Fin 9, v (Fin.castLE (by omega) c) ≠ 0 := by
    by_contra hall; push Not at hall
    have h8 : v 8 = 0 := hall 8
    have h9 : v 9 = 0 := by linear_combination hIG.2.2.2.2.2 - h8
    refine hv (funext fun j => ?_)
    fin_cases j
    exacts [hall 0, hall 1, hall 2, hall 3, hall 4, hall 5, hall 6, hall 7, hall 8, h9]
  obtain ⟨c, hvc⟩ := hex
  let i : Fin 10 := Fin.castLE (by omega) c
  let z₀ : Fin 9 → ℂ := fun r => v (i.succAbove r) / v i
  have hzp : chartToProj i z₀ = Projectivization.mk ℂ v hv :=
    (eq_chartToProj_of_ne_zero hv hvc).symm
  refine ⟨i, z₀, 1, chartPolys c, hzp, by simp,
    fun z _ => chartPolys_iff_mem_IG25 c z,
    surjective_polyJacobian_chartPolys c z₀ (hzp.symm ▸ hp)⟩

/-! ### Section 6: Failure of Whitney condition (a) for `(C_{35}, C_{13})` at `e_{35}` -/

/- In chart `i = 6` (`p_{35} = 1`), `(6 : Fin 10).succAbove` maps `0..8` to:
   `0↦0(p12), 1↦1(p13), 2↦2(p14), 3↦3(p23), 4↦4(p34), 5↦5(p25), 6↦7(p45), 7↦8(p15), 8↦9(p24)`. -/

def eBas (r : Fin 9) : Fin 9 → ℂ := Pi.single r 1

noncomputable def mNat (n : ℕ) : ℂ := (n + 1 : ℂ)

lemma chartVec6_eq (z : Fin 9 → ℂ) :
    chartVec 6 z = ![z 0, z 1, z 2, z 3, z 4, z 5, 1, z 6, z 7, z 8] := by
  ext j; fin_cases j
  exacts [Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 6 1 z 0,
    Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 6 1 z 1,
    Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 6 1 z 2,
    Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 6 1 z 3,
    Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 6 1 z 4,
    Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 6 1 z 5,
    Fin.insertNth_apply_same (α := fun _ => ℂ) 6 1 z,
    Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 6 1 z 6,
    Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 6 1 z 7,
    Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 6 1 z 8]

lemma hasDerivAt_pi9 {f : ℂ → Fin 9 → ℂ} {f' : Fin 9 → ℂ} {x : ℂ} :
    HasDerivAt f f' x ↔ ∀ r : Fin 9, HasDerivAt (fun t => f t r) (f' r) x :=
  ⟨fun h r => by
    exact ((ContinuousLinearMap.proj (R := ℂ) r).hasFDerivAt (x := f x)).comp_hasDerivAt
      x h,
   fun h => by
    have hf : HasFDerivAt f (ContinuousLinearMap.pi fun r =>
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f' r)) x :=
      hasFDerivAt_pi.mpr fun r => (h r).hasFDerivAt
    simpa using hf.hasDerivAt⟩

lemma mNat_ne_zero (n : ℕ) : mNat n ≠ 0 := by
  unfold mNat; exact_mod_cast Nat.succ_ne_zero n

noncomputable def seqX (n : ℕ) : Fin 9 → ℂ :=
  (mNat n)⁻¹ ^ 3 • eBas 1 + (mNat n)⁻¹ • eBas 3

noncomputable def vecV4 (n : ℕ) : Fin 9 → ℂ :=
  eBas 5 - (mNat n)⁻¹ • eBas 6 + (mNat n)⁻¹ ^ 2 • eBas 7 -
    (mNat n)⁻¹ ^ 2 • eBas 8 - (mNat n)⁻¹ ^ 4 • eBas 2

noncomputable def subTy : Submodule ℂ (Fin 9 → ℂ) :=
  Submodule.span ℂ {eBas 6}

noncomputable def subTx (n : ℕ) : Submodule ℂ (Fin 9 → ℂ) :=
  Submodule.span ℂ {eBas 1, eBas 3, eBas 4, vecV4 n}

noncomputable def subTau : Submodule ℂ (Fin 9 → ℂ) :=
  Submodule.span ℂ {eBas 1, eBas 3, eBas 4, eBas 5}

lemma mem_chart6_C6 (z : Fin 9 → ℂ) :
    z ∈ chartPreimage 6 (bbCell IG25 igAct igLam (stdPt 6)) ↔
      ∀ r : Fin 9, r ≠ 6 → z r = 0 := by
  have hiff : chartToProj 6 z ∈ bbCell IG25 igAct igLam (stdPt 6) ↔ InCellVec 6 (chartVec 6 z) :=
    mem_bbCell_mk (a := 6) (chartVec_ne_zero 6 z)
  change chartToProj 6 z ∈ bbCell IG25 igAct igLam (stdPt 6) ↔ _
  rw [hiff]
  refine ⟨fun ⟨hIG, _, hlow⟩ r hr => ?_, fun h => ?_⟩
  · rw [chartVec6_eq] at hIG hlow
    have z0 : z 0 = 0 := hlow 0 (by omega)
    have z2 : z 2 = 0 := hlow 2 (by omega)
    obtain ⟨h8, h9⟩ := v89_eq_zero_of_low hIG z0 z2
    fin_cases r
    exacts [z0, hlow 1 (by omega), z2, hlow 3 (by omega), hlow 4 (by omega),
      hlow 5 (by omega), absurd rfl hr, h8, h9]
  · have hz : ∀ r : Fin 9, r ≠ 6 → z r = 0 := h
    have cv : chartVec 6 z = ![0, 0, 0, 0, 0, 0, 1, z 6, 0, 0] := by
      rw [chartVec6_eq]; ext j; fin_cases j <;> simp [hz]
    rw [cv]
    refine ⟨by simp [InIGVec], by simp, fun b hb => ?_⟩
    fin_cases b <;> simp at hb ⊢

lemma mem_chart6_C1 (z : Fin 9 → ℂ) :
    z ∈ chartPreimage 6 (bbCell IG25 igAct igLam (stdPt 1)) ↔
      InIGVec (chartVec 6 z) ∧ z 0 = 0 ∧ z 1 ≠ 0 := by
  simp only [chartPreimage, chartToProj]
  have hiff : chartToProj 6 z ∈ bbCell IG25 igAct igLam (stdPt 1) ↔ InCellVec 1 (chartVec 6 z) :=
    mem_bbCell_mk (a := 1) (chartVec_ne_zero 6 z)
  change chartToProj 6 z ∈ bbCell IG25 igAct igLam (stdPt 1) ↔ _
  rw [hiff, InCellVec]
  have c0 : chartVec 6 z 0 = z 0 := rfl
  have c1 : chartVec 6 z 1 = z 1 := rfl
  refine ⟨fun ⟨hIG, hz1, hlow⟩ => ⟨hIG, c0 ▸ hlow 0 (by omega), c1 ▸ hz1⟩,
    fun ⟨hIG, hz0, hz1⟩ => ⟨hIG, c1.symm ▸ hz1, fun b hb => by
      fin_cases b <;> simp at hb; exact c0.symm ▸ hz0⟩⟩

lemma seqX_mem (n : ℕ) :
    seqX n ∈ chartPreimage 6 (bbCell IG25 igAct igLam (stdPt 1)) := by
  rw [mem_chart6_C1]
  have hm : mNat n ≠ 0 := mNat_ne_zero n
  have cv : chartVec 6 (seqX n) =
      ![0, (mNat n)⁻¹ ^ 3, 0, (mNat n)⁻¹, 0, 0, 1, 0, 0, 0] := by
    rw [chartVec6_eq]; ext j; fin_cases j <;> simp [seqX, eBas]
  refine ⟨by rw [cv]; simp [InIGVec], by simp [seqX, eBas], ?_⟩
  simpa [seqX, eBas] using pow_ne_zero 3 (inv_ne_zero hm)

lemma tendsto_mNat_inv : Filter.Tendsto (fun n : ℕ => (mNat n)⁻¹) Filter.atTop (nhds 0) := by
  have hR : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hC : Filter.Tendsto (fun n : ℕ => (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hR
  exact hC.congr fun n => by simp [mNat]

lemma tendsto_seqX : Filter.Tendsto seqX Filter.atTop (nhds 0) := by
  have h1 := tendsto_mNat_inv
  have h3 : Filter.Tendsto (fun n : ℕ => (mNat n)⁻¹ ^ 3) Filter.atTop (nhds 0) := by
    simpa using h1.pow 3
  have h := (h3.smul_const (eBas 1)).add (h1.smul_const (eBas 3))
  simp only [zero_smul, add_zero] at h; exact h

lemma tendsto_vecV4 : Filter.Tendsto vecV4 Filter.atTop (nhds (eBas 5)) := by
  have h1 := tendsto_mNat_inv
  have h2 : Filter.Tendsto (fun n : ℕ => (mNat n)⁻¹ ^ 2) Filter.atTop (nhds 0) := by
    simpa using h1.pow 2
  have h4 : Filter.Tendsto (fun n : ℕ => (mNat n)⁻¹ ^ 4) Filter.atTop (nhds 0) := by
    simpa using h1.pow 4
  have h := ((((tendsto_const_nhds (x := eBas 5)).sub (h1.smul_const (eBas 6))).add
    (h2.smul_const (eBas 7))).sub (h2.smul_const (eBas 8))).sub (h4.smul_const (eBas 2))
  simp only [zero_smul, sub_zero, add_zero] at h; exact h

lemma hasTangentSpace_C6 :
    HasTangentSpace (chartPreimage 6 (bbCell IG25 igAct igLam (stdPt 6))) 0 subTy := by
  ext v
  simp only [SetLike.mem_coe, subTy, Submodule.mem_span_singleton, IsTangentVec]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨γ, _, hmem, hderiv⟩ => ?_⟩
  · subst hc
    refine ⟨fun t => (c * t) • eBas 6, by simp, Eventually.of_forall fun t => ?_, ?_⟩
    · rw [mem_chart6_C6]; intro r hr; simp [eBas, hr]
    · simpa [mul_one] using ((hasDerivAt_id (0 : ℂ)).const_mul c).smul_const (eBas 6)
  · refine ⟨v 6, funext fun r => ?_⟩
    by_cases hr : r = 6
    · subst hr; simp [eBas]
    · have h0 : (fun t => γ t r) =ᶠ[nhds (0 : ℂ)] fun _ => (0 : ℂ) :=
        hmem.mono fun t ht => (mem_chart6_C6 (γ t)).mp ht r hr
      have hd1 : HasDerivAt (fun t => γ t r) (v r) 0 :=
        (hasDerivAt_pi9.mp hderiv) r
      have hd2 : HasDerivAt (fun t => γ t r) 0 0 :=
        (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq h0
      rw [hd1.unique hd2]
      simp [eBas, hr]

lemma mem_span4_iff {u₁ u₂ u₃ u₄ v : Fin 9 → ℂ} :
    v ∈ Submodule.span ℂ ({u₁, u₂, u₃, u₄} : Set (Fin 9 → ℂ)) ↔
      ∃ c₁ c₂ c₃ c₄ : ℂ, v = c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄ := by
  refine ⟨fun hv => ?_, fun ⟨c₁, c₂, c₃, c₄, h⟩ => ?_⟩
  · rw [Submodule.mem_span_insert] at hv
    obtain ⟨c₁, w₁, hw₁, rfl⟩ := hv
    rw [Submodule.mem_span_insert] at hw₁
    obtain ⟨c₂, w₂, hw₂, rfl⟩ := hw₁
    rw [Submodule.mem_span_insert] at hw₂
    obtain ⟨c₃, w₃, hw₃, rfl⟩ := hw₂
    rw [Submodule.mem_span_singleton] at hw₃
    obtain ⟨c₄, rfl⟩ := hw₃
    exact ⟨c₁, c₂, c₃, c₄, by module⟩
  · subst h
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma hasTangentSpace_C1 (n : ℕ) :
    HasTangentSpace (chartPreimage 6 (bbCell IG25 igAct igLam (stdPt 1)))
      (seqX n) (subTx n) := by
  let m : ℂ := mNat n
  have hm : m ≠ 0 := mNat_ne_zero n
  have hmi3 : m⁻¹ ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero hm)
  ext v
  simp only [SetLike.mem_coe, subTx, mem_span4_iff, IsTangentVec]
  refine ⟨fun ⟨c₁, c₂, c₃, c₄, hv⟩ => ?_, fun ⟨γ, hγ0, hmem, hderiv⟩ => ?_⟩
  · subst hv
    let p1 : ℂ → ℂ := fun t => m⁻¹ ^ 3 + c₁ * t
    let p3 : ℂ → ℂ := fun t => m⁻¹ + c₂ * t
    let p4 : ℂ → ℂ := fun t => c₃ * t
    let q : ℂ → ℂ := fun t => -(m⁻¹ * c₄ * t)
    let γ : ℂ → (Fin 9 → ℂ) := fun t =>
      ![0,
        p1 t,
        q t * p1 t,
        p3 t,
        p4 t,
        -(q t * (p3 t * p3 t) / p1 t),
        q t * (1 + p3 t * p4 t / p1 t),
        -(q t * p3 t),
        q t * p3 t]
    have hp1_0 : p1 0 = m⁻¹ ^ 3 := by simp [p1]
    have hp1_cont : Continuous p1 := by fun_prop
    have hp1_ne : ∀ᶠ t in nhds (0 : ℂ), p1 t ≠ 0 :=
      hp1_cont.continuousAt.eventually_ne (hp1_0.symm ▸ hmi3)
    refine ⟨γ, ?_, hp1_ne.mono fun t ht => ?_, hasDerivAt_pi9.mpr fun r => ?_⟩
    · ext r; fin_cases r <;> simp [γ, p1, p3, p4, q, seqX, eBas, m]
    · rw [mem_chart6_C1]
      refine ⟨?_, rfl, ht⟩
      have cv : chartVec 6 (γ t) =
          ![0, p1 t, q t * p1 t, p3 t, p4 t, -(q t * (p3 t * p3 t) / p1 t),
            1, q t * (1 + p3 t * p4 t / p1 t), -(q t * p3 t), q t * p3 t] := by
        rw [chartVec6_eq]; ext j; fin_cases j <;> simp [γ]
      rw [cv]
      unfold InIGVec; dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨by ring, ?_, ?_, by field_simp [ht]; ring, ?_, by ring⟩
      · field_simp [ht]; ring
      · field_simp [ht]; ring
      · field_simp [ht]; ring
    · have dp1 : HasDerivAt p1 c₁ 0 := by
        simpa [p1] using ((hasDerivAt_id (0 : ℂ)).const_mul c₁).const_add (m⁻¹ ^ 3)
      have dp3 : HasDerivAt p3 c₂ 0 := by
        simpa [p3] using ((hasDerivAt_id (0 : ℂ)).const_mul c₂).const_add m⁻¹
      have dp4 : HasDerivAt p4 c₃ 0 := by
        simpa [p4] using (hasDerivAt_id (0 : ℂ)).const_mul c₃
      have dq : HasDerivAt q (-(m⁻¹ * c₄)) 0 := by
        exact HasDerivAt.neg (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (m⁻¹ * c₄))
      have hq0 : q 0 = 0 := by simp [q]
      have hp3_0 : p3 0 = m⁻¹ := by simp [p3]
      have hp4_0 : p4 0 = 0 := by simp [p4]
      fin_cases r
      · simpa [γ, eBas, vecV4] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
      · simpa [γ, eBas, vecV4] using dp1
      · refine (dq.mul dp1).congr_deriv ?_
        simp [eBas, vecV4, hp1_0, hq0, m]; ring
      · simpa [γ, eBas, vecV4] using dp3
      · simpa [γ, eBas, vecV4] using dp4
      · refine (HasDerivAt.neg ((dq.mul (dp3.mul dp3)).div dp1 (hp1_0.symm ▸ hmi3))).congr_deriv ?_
        have hm' : mNat n ≠ 0 := hm
        simp [eBas, vecV4, hp1_0, hp3_0, hq0, m]
        field_simp [hm']
      · have hdiv := ((dp3.mul dp4).div dp1 (hp1_0.symm ▸ hmi3)).const_add 1
        refine (dq.mul hdiv).congr_deriv ?_
        simp [eBas, vecV4, hp1_0, hp3_0, hp4_0, hq0, m]; ring
      · refine (HasDerivAt.neg (dq.mul dp3)).congr_deriv ?_
        simp [eBas, vecV4, hp3_0, hq0, m]; ring
      · refine (dq.mul dp3).congr_deriv ?_
        simp [eBas, vecV4, hp3_0, hq0, m]; ring
  · have d : ∀ r : Fin 9, HasDerivAt (fun t => γ t r) (v r) 0 := hasDerivAt_pi9.mp hderiv
    have g0 : ∀ r : Fin 9, γ 0 r = seqX n r := fun r => congr_fun hγ0 r
    have hrels : ∀ᶠ t in nhds (0 : ℂ),
        γ t 0 = 0 ∧
        γ t 1 * γ t 8 = γ t 2 * γ t 3 ∧
        γ t 1 * γ t 5 = γ t 7 * γ t 3 ∧
        γ t 1 * γ t 6 = γ t 2 - γ t 7 * γ t 4 ∧
        γ t 7 + γ t 8 = 0 := by
      refine hmem.mono fun t ht => ?_
      obtain ⟨⟨h0, h1, _, h3, _, h5⟩, hz0, _⟩ := (mem_chart6_C1 (γ t)).mp ht
      simp only [chartVec, Fin.isValue] at h0 h1 h3 h5
      change γ t 0 * γ t 4 - γ t 1 * γ t 8 + γ t 2 * γ t 3 = 0 at h0
      change γ t 0 * 1 - γ t 1 * γ t 5 + γ t 7 * γ t 3 = 0 at h1
      change γ t 1 * γ t 6 - γ t 2 * 1 + γ t 7 * γ t 4 = 0 at h3
      change γ t 7 + γ t 8 = 0 at h5
      exact ⟨hz0, by rw [hz0] at h0; linear_combination -h0,
        by rw [hz0] at h1; linear_combination -h1, by linear_combination h3, h5⟩
    have hv0 : v 0 = 0 :=
      (d 0).unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
        (hrels.mono fun _ h => h.1))
    have hv78 : v 7 + v 8 = 0 :=
      ((d 7).add (d 8)).unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
        (hrels.mono fun _ h => h.2.2.2.2))
    have he8 : m⁻¹ ^ 3 * v 8 = v 2 * m⁻¹ := by
      have hL := (d 1).mul (d 8)
      have hR : HasDerivAt (fun t => γ t 1 * γ t 8) (v 2 * seqX n 3 + seqX n 2 * v 3) 0 := by
        simpa [g0] using ((d 2).mul (d 3)).congr_of_eventuallyEq (hrels.mono fun _ h => h.2.1)
      have heq := hL.unique hR
      simpa [g0, seqX, eBas, m] using heq
    have he5 : m⁻¹ ^ 3 * v 5 = v 7 * m⁻¹ := by
      have hL := (d 1).mul (d 5)
      have hR : HasDerivAt (fun t => γ t 1 * γ t 5) (v 7 * seqX n 3 + seqX n 7 * v 3) 0 := by
        simpa [g0] using ((d 7).mul (d 3)).congr_of_eventuallyEq (hrels.mono fun _ h => h.2.2.1)
      have heq := hL.unique hR
      simpa [g0, seqX, eBas, m] using heq
    have he6 : m⁻¹ ^ 3 * v 6 = v 2 := by
      have hL := (d 1).mul (d 6)
      have hR : HasDerivAt (fun t => γ t 1 * γ t 6)
          (v 2 - (v 7 * seqX n 4 + seqX n 7 * v 4)) 0 := by
        simpa [g0] using ((d 2).sub ((d 7).mul (d 4))).congr_of_eventuallyEq
          (hrels.mono fun _ h => h.2.2.2.1)
      have heq := hL.unique hR
      simpa [g0, seqX, eBas, m] using heq
    have hv7 : v 7 = m⁻¹ ^ 2 * v 5 := by
      field_simp [hm] at he5 ⊢; linear_combination -he5
    have hv8 : v 8 = -(m⁻¹ ^ 2 * v 5) := by linear_combination hv78 - hv7
    have hv2 : v 2 = -(m⁻¹ ^ 4 * v 5) := by
      have : v 2 = m⁻¹ ^ 2 * v 8 := by field_simp [hm] at he8 ⊢; linear_combination -he8
      rw [this, hv8]; ring
    have hv6 : v 6 = -(m⁻¹ * v 5) := by
      rw [hv2] at he6
      field_simp [hm] at he6 ⊢; linear_combination he6
    refine ⟨v 1, v 3, v 4, v 5, funext fun r => ?_⟩
    fin_cases r <;>
      (simp [eBas, vecV4, hv0, hv2, hv6, hv7, hv8, m]; try ring)

lemma finrank_span4_eq {w : Fin 9 → ℂ} (hw1 : w 1 = 0) (hw3 : w 3 = 0)
    (hw4 : w 4 = 0) (hw5 : w 5 = 1) :
    Module.finrank ℂ (Submodule.span ℂ ({eBas 1, eBas 3, eBas 4, w} : Set (Fin 9 → ℂ))) = 4 := by
  let f : Fin 4 → (Fin 9 → ℂ) := ![eBas 1, eBas 3, eBas 4, w]
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h5 : c 3 = 0 := by
      simpa [f, Fin.sum_univ_four, eBas, hw5] using congr_fun hc 5
    have h1 : c 0 = 0 := by
      simpa [f, Fin.sum_univ_four, eBas, hw1, h5] using congr_fun hc 1
    have h3 : c 1 = 0 := by
      simpa [f, Fin.sum_univ_four, eBas, hw3, h5] using congr_fun hc 3
    have h4 : c 2 = 0 := by
      simpa [f, Fin.sum_univ_four, eBas, hw4, h5] using congr_fun hc 4
    fin_cases i
    exacts [h1, h3, h4, h5]
  have hrange : Set.range f = {eBas 1, eBas 3, eBas 4, w} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, f]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

lemma tendstoGrassmann_Tx : TendstoGrassmann subTx subTau := by
  have hfrTau : Module.finrank ℂ subTau = 4 :=
    finrank_span4_eq (by simp [eBas]) (by simp [eBas]) (by simp [eBas]) (by simp [eBas])
  refine ⟨fun n => ?_, fun v hv => ?_⟩
  · rw [hfrTau]
    exact finrank_span4_eq (by simp [vecV4, eBas]) (by simp [vecV4, eBas])
      (by simp [vecV4, eBas]) (by simp [vecV4, eBas])
  · rw [subTau, mem_span4_iff] at hv
    obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := hv
    refine ⟨fun n => c₁ • eBas 1 + c₂ • eBas 3 + c₃ • eBas 4 + c₄ • vecV4 n,
      fun n => by rw [subTx, mem_span4_iff]; exact ⟨c₁, c₂, c₃, c₄, rfl⟩, ?_⟩
    exact tendsto_const_nhds.add (tendsto_vecV4.const_smul c₄)

lemma not_satisfiesWhitneyA :
    ¬ SatisfiesWhitneyA (bbCell IG25 igAct igLam (stdPt 6))
        (bbCell IG25 igAct igLam (stdPt 1)) := by
  intro hW
  have hy : (0 : Fin 9 → ℂ) ∈ chartPreimage 6 (bbCell IG25 igAct igLam (stdPt 6)) := by
    rw [mem_chart6_C6]; intro _ _; rfl
  have hle : subTy ≤ subTau :=
    hW 6 0 seqX subTy subTx subTau hy seqX_mem tendsto_seqX
      hasTangentSpace_C6 hasTangentSpace_C1 tendstoGrassmann_Tx
  have hmem : eBas 6 ∈ subTau := hle (Submodule.subset_span (Set.mem_singleton _))
  rw [subTau, mem_span4_iff] at hmem
  obtain ⟨c₁, c₂, c₃, c₄, heq⟩ := hmem
  have := congr_fun heq 6
  simp [eBas] at this

lemma not_isWhitneyBBStratification_IG25 :
    ¬ IsWhitneyBBStratification IG25 igAct igLam := by
  intro ⟨_, hpair⟩
  have hp1 : stdPt 1 ∈ torusFixedPoints IG25 igAct := by
    rw [torusFixedPoints_eq]; exact ⟨1, rfl⟩
  have hp6 : stdPt 6 ∈ torusFixedPoints IG25 igAct := by
    rw [torusFixedPoints_eq]; exact ⟨6, rfl⟩
  have hne : (stdPt 1 : ProjSpace 9) ≠ stdPt 6 :=
    fun h => absurd (congr_arg Fin.val (stdPt_injective 9 h)) (by simp)
  have hsub : bbCell IG25 igAct igLam (stdPt 6) ⊆
      projClosure (bbCell IG25 igAct igLam (stdPt 1)) := by
    rw [show (stdPt 1 : ProjSpace 9) = stdPt (Fin.castLE (by omega) (1 : Fin 8)) from rfl,
      projClosure_bbCell_eq 1]
    intro x hx
    have h6 : (6 : Fin 8) ∈ cellAbove 1 := by simp [cellAbove]
    exact Set.mem_biUnion h6 hx
  exact not_satisfiesWhitneyA (hpair (stdPt 1) hp1 (stdPt 6) hp6 hne hsub).1

end Mo513425

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513425.main) := by
  intro hmain
  exact Mo513425.not_isWhitneyBBStratification_IG25
    (hmain 9 5 3 Mo513425.IG25 Mo513425.igAct Mo513425.igLam
      Mo513425.isSmoothProjVariety_IG25
      Mo513425.isRegularTorusAction_IG25
      Mo513425.hasContractingCocharacters_IG25
      Mo513425.hasFinitelyManyOneDimOrbits_IG25
      Mo513425.isBBStratification_IG25)
