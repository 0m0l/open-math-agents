import OMAReductions.R_oeis_a076870_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a076870_R1.H1`: minimal spherical `n`-designs in `ℝ⁴` for `n = 0, 1, 2`
have sizes `a 0 = 1`, `a 1 = 2`, and `a 2 = 5`.
-/

open MeasureTheory Metric Set
open scoped Pointwise BigOperators
open OMA.S_oeis_a076870

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private noncomputable def sphereProb : Measure S3 :=
  ((volume : Measure E4).toSphere Set.univ)⁻¹ • (volume : Measure E4).toSphere

private lemma toSphere_ne_zero : (volume : Measure E4).toSphere Set.univ ≠ 0 := by
  have hne : (volume : Measure E4).toSphere ≠ 0 :=
    (Measure.toSphere_eq_zero_iff_finrank volume).not.mpr
      (ne_of_gt (Module.finrank_pos (R := ℝ) (M := E4)))
  intro h
  exact hne (Measure.measure_univ_eq_zero.mp h)

private lemma toSphere_ne_top : (volume : Measure E4).toSphere Set.univ ≠ ⊤ :=
  measure_ne_top _ _

private lemma sphereProb_univ : sphereProb Set.univ = 1 := by
  rw [sphereProb, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel toSphere_ne_zero toSphere_ne_top

private noncomputable def sphereRot (e : E4 ≃ₗᵢ[ℝ] E4) : S3 ≃ₜ S3 :=
  e.toHomeomorph.subtype fun x => by
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.coe_toHomeomorph, e.norm_map]

private lemma sphereRot_preserves (e : E4 ≃ₗᵢ[ℝ] E4) :
    MeasurePreserving (sphereRot e)
      (volume : Measure E4).toSphere (volume : Measure E4).toSphere := by
  refine ⟨(sphereRot e).measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (sphereRot e).measurable hs,
    Measure.toSphere_apply' _ ((sphereRot e).measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereRot e ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, v, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, e u, ⟨sphereRot e u, hu, rfl⟩, by simp⟩
    · rintro ⟨r, hr, v, ⟨u, hu, rfl⟩, he⟩
      refine ⟨r, hr, e.symm u, ⟨(sphereRot e).symm u, ?_, rfl⟩, ?_⟩
      · simpa using hu
      · apply e.injective
        simpa using he
  rw [hset]
  have he := e.measurePreserving.map_eq
  have hm := e.toMeasurableEquiv.measurableEmbedding.map_apply volume
    (Ioo (0 : ℝ) 1 • (Subtype.val '' s))
  simp only [LinearIsometryEquiv.coe_toMeasurableEquiv] at hm
  rw [he] at hm
  exact hm.symm

private lemma sphereAvg_rot (e : E4 ≃ₗᵢ[ℝ] E4) (g : S3 → ℝ) :
    (⨍ x : S3, g (sphereRot e x) ∂(volume : Measure E4).toSphere) =
      ⨍ x : S3, g x ∂(volume : Measure E4).toSphere := by
  have hmp : MeasurePreserving (sphereRot e) sphereProb sphereProb :=
    (sphereRot_preserves e).smul_measure _
  exact hmp.integral_comp (sphereRot e).measurableEmbedding g

private lemma sphere_continuous_integrable {g : S3 → ℝ} (hg : Continuous g) :
    Integrable g sphereProb := by
  have : IsProbabilityMeasure sphereProb := ⟨sphereProb_univ⟩
  have : CompactSpace S3 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)
  exact integrableOn_univ.mp (hg.continuousOn.integrableOn_compact isCompact_univ)

private lemma sphere_coord_continuous (i : Fin 4) :
    Continuous (fun x : S3 => (x : E4) i) :=
  (PiLp.continuous_apply 2 (fun _ => ℝ) i).comp continuous_subtype_val

private lemma sphereAvg_const (c : ℝ) :
    (⨍ _ : S3, c ∂(volume : Measure E4).toSphere) = c := by
  have : IsProbabilityMeasure sphereProb := ⟨sphereProb_univ⟩
  change ∫ _ : S3, c ∂sphereProb = c
  simp [integral_const]

private def flipCoord (i₀ : Fin 4) : E4 ≃ₗᵢ[ℝ] E4 where
  toFun x := WithLp.toLp 2 (fun i => if i = i₀ then -x i else x i)
  invFun x := WithLp.toLp 2 (fun i => if i = i₀ then -x i else x i)
  map_add' x y := by
    apply WithLp.ofLp_injective
    ext i
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    apply WithLp.ofLp_injective
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv x := by
    apply WithLp.ofLp_injective
    ext i
    dsimp only
    split_ifs <;> ring
  right_inv x := by
    apply WithLp.ofLp_injective
    ext i
    dsimp only
    split_ifs <;> ring
  norm_map' x := by
    simp only [PiLp.norm_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖if i = i₀ then -x i else x i‖ ^ 2 = ‖x i‖ ^ 2
    split_ifs <;> simp

private def swapCoord (i₀ j₀ : Fin 4) : E4 ≃ₗᵢ[ℝ] E4 where
  toFun x := WithLp.toLp 2 (fun i => x (Equiv.swap i₀ j₀ i))
  invFun x := WithLp.toLp 2 (fun i => x (Equiv.swap i₀ j₀ i))
  map_add' x y := by
    apply WithLp.ofLp_injective
    ext i
    simp
  map_smul' c x := by
    apply WithLp.ofLp_injective
    ext i
    simp
  left_inv x := by
    apply WithLp.ofLp_injective
    ext i
    simp
  right_inv x := by
    apply WithLp.ofLp_injective
    ext i
    simp
  norm_map' x := by
    simp only [PiLp.norm_eq_of_L2]
    congr 1
    exact Equiv.sum_comp (Equiv.swap i₀ j₀) (fun i => ‖x i‖ ^ 2)

private lemma sphereAvg_coord (i : Fin 4) :
    (⨍ x : S3, (x : E4) i ∂(volume : Measure E4).toSphere) = 0 := by
  have hrot := sphereAvg_rot (flipCoord i) (fun x : S3 => (x : E4) i)
  have hneg : (fun x : S3 => ((sphereRot (flipCoord i) x : E4) i)) =
      fun x : S3 => -((x : E4) i) := by
    ext x
    change (if i = i then -(x : E4) i else (x : E4) i) = -(x : E4) i
    simp
  rw [hneg] at hrot
  change ∫ x : S3, -(x : E4) i ∂sphereProb = ∫ x : S3, (x : E4) i ∂sphereProb at hrot
  rw [integral_neg] at hrot
  change - (⨍ x : S3, (x : E4) i ∂(volume : Measure E4).toSphere) =
    ⨍ x : S3, (x : E4) i ∂(volume : Measure E4).toSphere at hrot
  linarith

private lemma sphereAvg_coord_mul_ne {i j : Fin 4} (hij : i ≠ j) :
    (⨍ x : S3, (x : E4) i * (x : E4) j ∂(volume : Measure E4).toSphere) = 0 := by
  have hrot := sphereAvg_rot (flipCoord i) (fun x : S3 => (x : E4) i * (x : E4) j)
  have hneg : (fun x : S3 => ((sphereRot (flipCoord i) x : E4) i) *
      ((sphereRot (flipCoord i) x : E4) j)) =
      fun x : S3 => -((x : E4) i * (x : E4) j) := by
    ext x
    change (if i = i then -(x : E4) i else (x : E4) i) *
      (if j = i then -(x : E4) j else (x : E4) j) = -((x : E4) i * (x : E4) j)
    simp [hij.symm]
  rw [hneg] at hrot
  change ∫ x : S3, -((x : E4) i * (x : E4) j) ∂sphereProb =
    ∫ x : S3, (x : E4) i * (x : E4) j ∂sphereProb at hrot
  rw [integral_neg] at hrot
  change - (⨍ x : S3, (x : E4) i * (x : E4) j ∂(volume : Measure E4).toSphere) =
    ⨍ x : S3, (x : E4) i * (x : E4) j ∂(volume : Measure E4).toSphere at hrot
  linarith

private lemma sphereAvg_coord_sq_eq (i j : Fin 4) :
    (⨍ x : S3, (x : E4) i ^ 2 ∂(volume : Measure E4).toSphere) =
      ⨍ x : S3, (x : E4) j ^ 2 ∂(volume : Measure E4).toSphere := by
  have hrot := sphereAvg_rot (swapCoord i j) (fun x : S3 => (x : E4) i ^ 2)
  have heq : (fun x : S3 => ((sphereRot (swapCoord i j) x : E4) i) ^ 2) =
      fun x : S3 => (x : E4) j ^ 2 := by
    ext x
    change ((x : E4) (Equiv.swap i j i)) ^ 2 = (x : E4) j ^ 2
    simp
  rw [heq] at hrot
  exact hrot.symm

private lemma sphereAvg_coord_sq (i : Fin 4) :
    (⨍ x : S3, (x : E4) i ^ 2 ∂(volume : Measure E4).toSphere) = 1 / 4 := by
  have hsum_one : (fun x : S3 => ∑ j : Fin 4, (x : E4) j ^ 2) = fun _ : S3 => (1 : ℝ) := by
    ext x
    have hnx : ‖(x : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hsq := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 4 => ℝ) (x : E4)
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    linarith [sq_eq_one_iff.mpr (Or.inl hnx) |>.symm]
  have hint : ∫ x : S3, (∑ j : Fin 4, (x : E4) j ^ 2) ∂sphereProb =
      ∑ j : Fin 4, ∫ x : S3, (x : E4) j ^ 2 ∂sphereProb :=
    integral_finsetSum Finset.univ fun j _ =>
      sphere_continuous_integrable ((sphere_coord_continuous j).pow 2)
  have havg_sum : ∑ j : Fin 4, (⨍ x : S3, (x : E4) j ^ 2 ∂(volume : Measure E4).toSphere) = 1 := by
    change ∑ j : Fin 4, ∫ x : S3, (x : E4) j ^ 2 ∂sphereProb = 1
    rw [← hint, hsum_one]
    exact sphereAvg_const 1
  have hconst : ∑ j : Fin 4, (⨍ x : S3, (x : E4) j ^ 2 ∂(volume : Measure E4).toSphere) =
      4 * ⨍ x : S3, (x : E4) i ^ 2 ∂(volume : Measure E4).toSphere := by
    have hcon : ∀ j : Fin 4, (⨍ x : S3, (x : E4) j ^ 2 ∂(volume : Measure E4).toSphere) =
        ⨍ x : S3, (x : E4) i ^ 2 ∂(volume : Measure E4).toSphere :=
      fun j => sphereAvg_coord_sq_eq j i
    simp_rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

private lemma ev_continuous (f : MvPolynomial (Fin 4) ℝ) :
    Continuous (fun x : S3 => ev f (x : E4)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa [ev] using continuous_const
  | add p q hp hq =>
      simp only [ev, map_add]
      exact hp.add hq
  | mul_X p i hp =>
      simp only [ev, map_mul, MvPolynomial.eval_X]
      exact hp.mul (sphere_coord_continuous i)

private lemma sphereAvg_linear_design_of_cond (X : Finset E4) (hXnorm : ∀ x ∈ X, ‖x‖ = 1)
    (hXne : X.card ≠ 0)
    (hdeg1 : ∀ i : Fin 4, ∑ x ∈ X, x i = 0)
    (hdeg2_eq : ∀ i : Fin 4, (∑ x ∈ X, x i ^ 2) / (X.card : ℝ) = 1 / 4)
    (hdeg2_ne : ∀ i j : Fin 4, i ≠ j → ∑ x ∈ X, x i * x j = 0) :
    IsSphericalDesign 2 X := by
  refine ⟨hXnorm, fun f hf => ?_⟩
  rw [MvPolynomial.as_sum f]
  have hL : (∑ x ∈ X, ev (∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d)) x) / (X.card : ℝ) =
      ∑ d ∈ f.support, f.coeff d * ((∑ x ∈ X, ev (MvPolynomial.monomial d 1) x) / (X.card : ℝ)) := by
    simp only [ev, map_sum]
    have hswap : ∑ x ∈ X, ∑ d ∈ f.support, MvPolynomial.eval (fun i => x i)
        (MvPolynomial.monomial d (f.coeff d)) =
        ∑ d ∈ f.support, f.coeff d *
          ∑ x ∈ X, MvPolynomial.eval (fun i => x i) (MvPolynomial.monomial d 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [MvPolynomial.eval_monomial]
    rw [hswap, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hR : (⨍ x : S3, ev (∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d)) (x : E4)
        ∂(volume : Measure E4).toSphere) =
      ∑ d ∈ f.support, f.coeff d *
        (⨍ x : S3, ev (MvPolynomial.monomial d 1) (x : E4) ∂(volume : Measure E4).toSphere) := by
    change ∫ x : S3, ev (∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d)) (x : E4) ∂sphereProb =
      ∑ d ∈ f.support, f.coeff d *
        ∫ x : S3, ev (MvPolynomial.monomial d 1) (x : E4) ∂sphereProb
    have hfn : (fun x : S3 => ev (∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d)) (x : E4)) =
        fun x : S3 => ∑ d ∈ f.support, f.coeff d * ev (MvPolynomial.monomial d 1) (x : E4) := by
      ext x
      simp only [ev, map_sum, MvPolynomial.eval_monomial, one_mul]
    rw [hfn, integral_finsetSum f.support]
    · refine Finset.sum_congr rfl fun d _ => integral_const_mul _ _
    · intro d _
      exact (sphere_continuous_integrable (ev_continuous (MvPolynomial.monomial d 1))).const_mul _
  rw [hL, hR]
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  have hdeg_d : d.sum (fun _ e => e) ≤ 2 :=
    le_trans (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hd) hf
  have hd_sum : d.sum (fun _ e => e) = d 0 + d 1 + d 2 + d 3 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
  rw [hd_sum] at hdeg_d
  have hev_m : ∀ x : E4, ev (MvPolynomial.monomial d 1) x =
      x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2 * x 3 ^ d 3 := by
    intro x
    simp [ev, MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_four, mul_assoc]
  simp_rw [hev_m]
  have hi_deg1 : ∀ i : Fin 4,
      (∑ x ∈ X, x i) / (X.card : ℝ) =
        ⨍ x : S3, (x : E4) i ∂(volume : Measure E4).toSphere := by
    intro i; rw [hdeg1 i, zero_div, sphereAvg_coord i]
  have hi_deg2 : ∀ i : Fin 4,
      (∑ x ∈ X, x i ^ 2) / (X.card : ℝ) =
        ⨍ x : S3, (x : E4) i ^ 2 ∂(volume : Measure E4).toSphere := by
    intro i; rw [hdeg2_eq i, sphereAvg_coord_sq i]
  have hij_deg2 : ∀ i j : Fin 4, i ≠ j →
      (∑ x ∈ X, x i * x j) / (X.card : ℝ) =
        ⨍ x : S3, (x : E4) i * (x : E4) j ∂(volume : Measure E4).toSphere := by
    intro i j hij; rw [hdeg2_ne i j hij, zero_div, sphereAvg_coord_mul_ne hij]
  rcases h0 : d 0 with _ | _ | _ | k0 <;>
  rcases h1 : d 1 with _ | _ | _ | k1 <;>
  rcases h2 : d 2 with _ | _ | _ | k2 <;>
  rcases h3 : d 3 with _ | _ | _ | k3 <;>
  try (omega)
  all_goals simp [one_add_one_eq_two]
  · exact (div_self (Nat.cast_ne_zero.mpr hXne)).trans (sphereAvg_const 1).symm
  · exact hi_deg1 3
  · exact hi_deg2 3
  · exact hi_deg1 2
  · exact hij_deg2 2 3 (by decide)
  · exact hi_deg2 2
  · exact hi_deg1 1
  · exact hij_deg2 1 3 (by decide)
  · exact hij_deg2 1 2 (by decide)
  · exact hi_deg2 1
  · exact hi_deg1 0
  · exact hij_deg2 0 3 (by decide)
  · exact hij_deg2 0 2 (by decide)
  · exact hij_deg2 0 1 (by decide)
  · exact hi_deg2 0

private lemma zero_card_not_design (n : ℕ) (X : Finset E4) (hX : IsSphericalDesign n X) :
    1 ≤ X.card := by
  by_contra hlt
  have hcard : X.card = 0 := by omega
  have h1 := hX.2 (1 : MvPolynomial (Fin 4) ℝ) (by simp)
  simp [hcard, ev, sphereAvg_const] at h1

private lemma a_zero_eq : a 0 = 1 := by
  let e0 : E4 := WithLp.toLp 2 ![1, 0, 0, 0]
  have he0_norm : ‖e0‖ = 1 := by
    simp [e0, PiLp.norm_eq_of_L2, Fin.sum_univ_four]
  have hdes : IsSphericalDesign 0 {e0} := by
    refine ⟨fun x hx => by rw [Finset.mem_singleton.mp hx]; exact he0_norm, fun f hf => ?_⟩
    have hf0 : f = MvPolynomial.C (f.coeff 0) := by
      rw [MvPolynomial.as_sum f]
      rcases eq_or_ne f.support ∅ with h | h
      · simp [h]
      · have hsup : ∀ d ∈ f.support, d = 0 := by
          intro d hd
          have hle : d.sum (fun _ e => e) ≤ 0 :=
            le_trans (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hd) hf
          ext i
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at hle
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          have hd0 : d 0 = 0 := by omega
          have hd1 : d 1 = 0 := by omega
          have hd2 : d 2 = 0 := by omega
          have hd3 : d 3 = 0 := by omega
          fin_cases i <;> assumption
        have heq : f.support = {0} :=
          Finset.eq_singleton_iff_nonempty_unique_mem.mpr
            ⟨Finset.nonempty_iff_ne_empty.mpr h, hsup⟩
        simp [heq]
    conv_lhs => rw [hf0]
    conv_rhs => rw [hf0]
    simp [ev, sphereAvg_const]
  refine le_antisymm (Nat.sInf_le ⟨{e0}, Finset.card_singleton e0, hdes⟩) ?_
  refine le_csInf ⟨1, ⟨{e0}, Finset.card_singleton e0, hdes⟩⟩ ?_
  rintro m ⟨X, rfl, hX⟩
  exact zero_card_not_design 0 X hX

private lemma a_one_eq : a 1 = 2 := by
  let e0 : E4 := WithLp.toLp 2 ![1, 0, 0, 0]
  let X1 : Finset E4 := {e0, -e0}
  have hne : e0 ≠ -e0 := by
    intro h
    have h0 := congrArg (fun v : E4 => v 0) h
    simp [e0] at h0
    norm_num at h0
  have hcard : X1.card = 2 := Finset.card_pair hne
  have hnorm : ∀ x ∈ X1, ‖x‖ = 1 := by
    have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_eq_of_L2, Fin.sum_univ_four]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact he0
    · rw [Finset.mem_singleton.mp hx', norm_neg]
      exact he0
  have hdes : IsSphericalDesign 1 X1 := by
    refine ⟨hnorm, fun f hf => ?_⟩
    rw [MvPolynomial.as_sum f]
    have hL : (∑ x ∈ X1, ev (∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d)) x) / (X1.card : ℝ) =
        ∑ d ∈ f.support, f.coeff d * ((∑ x ∈ X1, ev (MvPolynomial.monomial d 1) x) / (X1.card : ℝ)) := by
      simp only [ev, map_sum]
      have hswap : ∑ x ∈ X1, ∑ d ∈ f.support, MvPolynomial.eval (fun i => x i)
          (MvPolynomial.monomial d (f.coeff d)) =
          ∑ d ∈ f.support, f.coeff d *
            ∑ x ∈ X1, MvPolynomial.eval (fun i => x i) (MvPolynomial.monomial d 1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [MvPolynomial.eval_monomial]
      rw [hswap, Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    have hR : (⨍ x : S3, ev (∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d)) (x : E4)
          ∂(volume : Measure E4).toSphere) =
        ∑ d ∈ f.support, f.coeff d *
          (⨍ x : S3, ev (MvPolynomial.monomial d 1) (x : E4) ∂(volume : Measure E4).toSphere) := by
      change ∫ x : S3, ev (∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d)) (x : E4) ∂sphereProb =
        ∑ d ∈ f.support, f.coeff d *
          ∫ x : S3, ev (MvPolynomial.monomial d 1) (x : E4) ∂sphereProb
      have hfn : (fun x : S3 => ev (∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d)) (x : E4)) =
          fun x : S3 => ∑ d ∈ f.support, f.coeff d * ev (MvPolynomial.monomial d 1) (x : E4) := by
        ext x
        simp only [ev, map_sum, MvPolynomial.eval_monomial, one_mul]
      rw [hfn, integral_finsetSum f.support]
      · refine Finset.sum_congr rfl fun d _ => integral_const_mul _ _
      · intro d _
        exact (sphere_continuous_integrable (ev_continuous (MvPolynomial.monomial d 1))).const_mul _
    rw [hL, hR]
    refine Finset.sum_congr rfl fun d hd => ?_
    congr 1
    have hdeg_d : d.sum (fun _ e => e) ≤ 1 :=
      le_trans (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hd) hf
    have hd_sum : d.sum (fun _ e => e) = d 0 + d 1 + d 2 + d 3 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    rw [hd_sum] at hdeg_d
    have hev_m : ∀ x : E4, ev (MvPolynomial.monomial d 1) x =
        x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2 * x 3 ^ d 3 := by
      intro x
      simp [ev, MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_four, mul_assoc]
    simp_rw [hev_m]
    have hcoord_sum : ∀ i : Fin 4, ∑ x ∈ X1, x i = 0 := by
      intro i
      rw [Finset.sum_pair hne]
      simp [e0]
    rcases h0 : d 0 with _ | _ | k0 <;>
    rcases h1 : d 1 with _ | _ | k1 <;>
    rcases h2 : d 2 with _ | _ | k2 <;>
    rcases h3 : d 3 with _ | _ | k3 <;>
    try (omega)
    all_goals simp
    · rw [hcard]; norm_num; exact (sphereAvg_const 1).symm
    · rw [hcoord_sum 3, zero_div, sphereAvg_coord 3]
    · rw [hcoord_sum 2, zero_div, sphereAvg_coord 2]
    · rw [hcoord_sum 1, zero_div, sphereAvg_coord 1]
    · rw [hcoord_sum 0, zero_div, sphereAvg_coord 0]
  refine le_antisymm (Nat.sInf_le ⟨X1, hcard, hdes⟩) ?_
  refine le_csInf ⟨2, ⟨X1, hcard, hdes⟩⟩ ?_
  rintro m ⟨X, rfl, hX⟩
  have hge1 : 1 ≤ X.card := zero_card_not_design 1 X hX
  by_contra hlt
  have hm1 : X.card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hm1
  subst hp
  let f : MvPolynomial (Fin 4) ℝ :=
    ∑ i : Fin 4, MvPolynomial.C (p i) * MvPolynomial.X i
  have hf_deg : f.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum Finset.univ _) (Finset.sup_le fun i _ => ?_)
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
  have hdes_f := hX.2 f hf_deg
  have hp_norm : ‖p‖ = 1 := hX.1 p (Finset.mem_singleton_self p)
  have hL : (∑ x ∈ ({p} : Finset E4), ev f x) / (({p} : Finset E4).card : ℝ) = 1 := by
    have hsq := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 4 => ℝ) p
    simp only [hp_norm, one_pow, Real.norm_eq_abs, sq_abs] at hsq
    simp only [f, ev, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one,
      map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, ← sq]
    exact hsq.symm
  have hR : (⨍ x : S3, ev f (x : E4) ∂(volume : Measure E4).toSphere) = 0 := by
    have heq : (fun x : S3 => ev f (x : E4)) =
        fun x : S3 => ∑ i : Fin 4, p i * (x : E4) i := by
      ext x; simp [f, ev]
    change ∫ x : S3, ev f (x : E4) ∂sphereProb = 0
    rw [heq, integral_finsetSum Finset.univ fun i _ =>
      (sphere_continuous_integrable (sphere_coord_continuous i)).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul]
    have h0 := sphereAvg_coord i
    change ∫ x : S3, (x : E4) i ∂sphereProb = 0 at h0
    rw [h0, mul_zero]
  linarith

private lemma a_two_lower (X : Finset E4) (hX : IsSphericalDesign 2 X) : 5 ≤ X.card := by
  have hge1 : 1 ≤ X.card := zero_card_not_design 2 X hX
  by_contra hlt
  have hm4 : X.card ≤ 4 := by omega
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hge1
  let Y := X.erase p0
  have hYcard : Y.card ≤ 3 := by
    have h1 : Y.card = X.card - 1 := Finset.card_erase_of_mem hp0
    omega
  let T : (Fin 4 → ℝ) →ₗ[ℝ] (Y → ℝ) :=
    { toFun := fun v q => ∑ i : Fin 4, q.1 i * v i
      map_add' := fun u v => by
        ext q; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext q
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (Y → ℝ) :=
      Submodule.finrank_le (LinearMap.range T)
    have h3 : Module.finrank ℝ (Y → ℝ) = Y.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have h4 : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  have hker_nt : Nontrivial (LinearMap.ker T) :=
    Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨v, hvker⟩, hvne⟩ := exists_ne (0 : LinearMap.ker T)
  have hv_ne : v ≠ 0 := by
    intro h
    apply hvne
    exact Subtype.ext h
  have hv_ortho : ∀ q ∈ Y, ∑ i : Fin 4, q i * v i = 0 := by
    intro q hq
    exact congrFun (LinearMap.mem_ker.mp hvker) ⟨q, hq⟩
  let f1 : MvPolynomial (Fin 4) ℝ :=
    ∑ i : Fin 4, MvPolynomial.C (v i) * MvPolynomial.X i
  have hf1_deg : f1.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum Finset.univ _) (Finset.sup_le fun i _ => ?_)
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
  have havg1 : (⨍ x : S3, ev f1 (x : E4) ∂(volume : Measure E4).toSphere) = 0 := by
    have heq : (fun x : S3 => ev f1 (x : E4)) =
        fun x : S3 => ∑ i : Fin 4, v i * (x : E4) i := by
      ext x; simp [f1, ev]
    change ∫ x : S3, ev f1 (x : E4) ∂sphereProb = 0
    rw [heq, integral_finsetSum Finset.univ fun i _ =>
      (sphere_continuous_integrable (sphere_coord_continuous i)).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul]
    have h0 := sphereAvg_coord i
    change ∫ x : S3, (x : E4) i ∂sphereProb = 0 at h0
    rw [h0, mul_zero]
  have hdes1 := hX.2 f1 (le_trans hf1_deg (by omega))
  rw [havg1] at hdes1
  have hsum1 : ∑ x ∈ X, ev f1 x = 0 := by
    have hcpos : (0 : ℝ) < X.card := by exact_mod_cast hge1
    exact (div_eq_zero_iff.mp hdes1).resolve_right hcpos.ne'
  have hsplit : ∑ x ∈ X, ev f1 x = ev f1 p0 + ∑ q ∈ Y, ev f1 q :=
    (Finset.add_sum_erase X (fun x => ev f1 x) hp0).symm
  have hY0 : ∑ q ∈ Y, ev f1 q = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    simpa [f1, ev, mul_comm] using hv_ortho q hq
  have hp0_zero : ev f1 p0 = 0 := by linarith
  have hX_zero : ∀ x ∈ X, ev f1 x = 0 := by
    intro x hx
    by_cases hxp : x = p0
    · rw [hxp]; exact hp0_zero
    · have hxq : x ∈ Y := Finset.mem_erase.mpr ⟨hxp, hx⟩
      simpa [f1, ev, mul_comm] using hv_ortho x hxq
  let f2 : MvPolynomial (Fin 4) ℝ := f1 ^ 2
  have hf2_deg : f2.totalDegree ≤ 2 := by
    have hpow := MvPolynomial.totalDegree_pow f1 2
    dsimp [f2]
    omega
  have hdes2 := hX.2 f2 hf2_deg
  have hL2 : (∑ x ∈ X, ev f2 x) / (X.card : ℝ) = 0 := by
    have hsum2 : ∑ x ∈ X, ev f2 x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp [f2, ev, show MvPolynomial.eval (fun i => x i) f1 = 0 from hX_zero x hx]
    rw [hsum2, zero_div]
  have hR2 : (⨍ x : S3, ev f2 (x : E4) ∂(volume : Measure E4).toSphere) =
      (1 / 4 : ℝ) * ∑ i : Fin 4, v i ^ 2 := by
    have heq : (fun x : S3 => ev f2 (x : E4)) =
        fun x : S3 => ∑ i : Fin 4, ∑ j : Fin 4, (v i * v j) * ((x : E4) i * (x : E4) j) := by
      ext x
      have hf1x : ev f1 (x : E4) = ∑ i : Fin 4, v i * (x : E4) i := by
        simp [f1, ev]
      simp only [f2, ev, map_pow]
      change (ev f1 (x : E4)) ^ 2 = _
      rw [hf1x, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    change ∫ x : S3, ev f2 (x : E4) ∂sphereProb = (1 / 4 : ℝ) * ∑ i : Fin 4, v i ^ 2
    rw [heq, integral_finsetSum Finset.univ]
    · have hinner : ∀ i : Fin 4,
          (∫ x : S3, ∑ j : Fin 4, (v i * v j) * ((x : E4) i * (x : E4) j) ∂sphereProb) =
          (1 / 4 : ℝ) * v i ^ 2 := by
        intro i
        rw [integral_finsetSum Finset.univ]
        · rw [Finset.sum_eq_single i]
          · rw [integral_const_mul]
            have hsq := sphereAvg_coord_sq i
            change ∫ x : S3, (x : E4) i ^ 2 ∂sphereProb = 1 / 4 at hsq
            have hsq' : ∫ x : S3, (x : E4) i * (x : E4) i ∂sphereProb = 1 / 4 := by
              simpa only [sq] using hsq
            rw [hsq']
            ring
          · intro j _ hji
            rw [integral_const_mul]
            have hne := sphereAvg_coord_mul_ne hji.symm
            change ∫ x : S3, (x : E4) i * (x : E4) j ∂sphereProb = 0 at hne
            rw [hne, mul_zero]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        · intro j _
          exact (sphere_continuous_integrable
            ((sphere_coord_continuous i).mul (sphere_coord_continuous j))).const_mul _
      simp_rw [hinner, ← Finset.mul_sum]
    · intro i _
      exact integrable_finsetSum Finset.univ fun j _ =>
        (sphere_continuous_integrable
          ((sphere_coord_continuous i).mul (sphere_coord_continuous j))).const_mul _
  have hsum_v_zero : ∑ i : Fin 4, v i ^ 2 = 0 := by linarith
  have hsq0 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), v i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).mp hsum_v_zero
  apply hv_ne
  ext i
  exact sq_eq_zero_iff.mp (hsq0 i (Finset.mem_univ i))

private def mkE4 (x0 x1 x2 x3 : ℝ) : E4 :=
  WithLp.toLp 2 fun i : Fin 4 =>
    if i = 0 then x0 else if i = 1 then x1 else if i = 2 then x2 else x3

@[simp] private lemma mkE4_0 (x0 x1 x2 x3 : ℝ) : (mkE4 x0 x1 x2 x3) 0 = x0 := by simp [mkE4]
@[simp] private lemma mkE4_1 (x0 x1 x2 x3 : ℝ) : (mkE4 x0 x1 x2 x3) 1 = x1 := by simp [mkE4]
@[simp] private lemma mkE4_2 (x0 x1 x2 x3 : ℝ) : (mkE4 x0 x1 x2 x3) 2 = x2 := by simp [mkE4]
@[simp] private lemma mkE4_3 (x0 x1 x2 x3 : ℝ) : (mkE4 x0 x1 x2 x3) 3 = x3 := by simp [mkE4]

private def pts5 (p0 p1 p2 p3 p4 : E4) : Fin 5 → E4
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4

private lemma a_two_eq : a 2 = 5 := by
  let s : ℝ := Real.sqrt 5
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let α : ℝ := (1 + 3 * s) / 8
  let β : ℝ := (1 - s) / 8
  let p0 : E4 := mkE4 (-1 / 2) (-1 / 2) (-1 / 2) (-1 / 2)
  let p1 : E4 := mkE4 α β β β
  let p2 : E4 := mkE4 β α β β
  let p3 : E4 := mkE4 β β α β
  let p4 : E4 := mkE4 β β β α
  have hs_lt : s < 5 := by nlinarith [hs2]
  let pts : Fin 5 → E4 := pts5 p0 p1 p2 p3 p4
  have hpts_inj : Function.Injective pts := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso
         have h0 := congrArg (fun v : E4 => v 0) hab
         have h1 := congrArg (fun v : E4 => v 1) hab
         have h2 := congrArg (fun v : E4 => v 2) hab
         have h3 := congrArg (fun v : E4 => v 3) hab
         simp [pts, pts5, p0, p1, p2, p3, p4] at h0 h1 h2 h3
         dsimp [α, β] at h0 h1 h2 h3
         linarith)
  let X2 : Finset E4 := Finset.univ.image pts
  have hcard : X2.card = 5 := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
  have hnorm : ∀ x ∈ X2, ‖x‖ = 1 := by
    have hαβ_norm : α ^ 2 + 3 * β ^ 2 = 1 := by
      dsimp [α, β]
      linear_combination (3 / 16 : ℝ) * hs2
    have hp0_norm : ‖p0‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp only [Fin.sum_univ_four, p0, mkE4_0, mkE4_1, mkE4_2, mkE4_3,
        Real.norm_eq_abs, sq_abs]
      norm_num
    have hp1_norm : ‖p1‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp only [Fin.sum_univ_four, p1, mkE4_0, mkE4_1, mkE4_2, mkE4_3,
        Real.norm_eq_abs, sq_abs]
      rw [show α ^ 2 + β ^ 2 + β ^ 2 + β ^ 2 = α ^ 2 + 3 * β ^ 2 by ring, hαβ_norm, Real.sqrt_one]
    have hp2_norm : ‖p2‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp only [Fin.sum_univ_four, p2, mkE4_0, mkE4_1, mkE4_2, mkE4_3,
        Real.norm_eq_abs, sq_abs]
      rw [show β ^ 2 + α ^ 2 + β ^ 2 + β ^ 2 = α ^ 2 + 3 * β ^ 2 by ring, hαβ_norm, Real.sqrt_one]
    have hp3_norm : ‖p3‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp only [Fin.sum_univ_four, p3, mkE4_0, mkE4_1, mkE4_2, mkE4_3,
        Real.norm_eq_abs, sq_abs]
      rw [show β ^ 2 + β ^ 2 + α ^ 2 + β ^ 2 = α ^ 2 + 3 * β ^ 2 by ring, hαβ_norm, Real.sqrt_one]
    have hp4_norm : ‖p4‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp only [Fin.sum_univ_four, p4, mkE4_0, mkE4_1, mkE4_2, mkE4_3,
        Real.norm_eq_abs, sq_abs]
      rw [show β ^ 2 + β ^ 2 + β ^ 2 + α ^ 2 = α ^ 2 + 3 * β ^ 2 by ring, hαβ_norm, Real.sqrt_one]
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases k
    · exact hp0_norm
    · exact hp1_norm
    · exact hp2_norm
    · exact hp3_norm
    · exact hp4_norm
  have hsum_X : ∀ g : E4 → ℝ, ∑ x ∈ X2, g x = ∑ k : Fin 5, g (pts k) :=
    fun g => Finset.sum_image fun a _ b _ hab => hpts_inj hab
  have hdeg1 : ∀ i : Fin 4, ∑ x ∈ X2, x i = 0 := by
    intro i
    rw [hsum_X, Fin.sum_univ_five]
    fin_cases i <;>
    · simp [pts, pts5, p0, p1, p2, p3, p4]
      dsimp [α, β]
      ring
  have hdeg2_eq : ∀ i : Fin 4, (∑ x ∈ X2, x i ^ 2) / (X2.card : ℝ) = 1 / 4 := by
    intro i
    rw [hcard, hsum_X, Fin.sum_univ_five]
    have hval : (-1 / 2 : ℝ) ^ 2 + α ^ 2 + 3 * β ^ 2 = 5 / 4 := by
      dsimp [α, β]
      linear_combination (3 / 16 : ℝ) * hs2
    fin_cases i <;>
    · simp [pts, pts5, p0, p1, p2, p3, p4]
      linarith [hval]
  have hdeg2_ne : ∀ i j : Fin 4, i ≠ j → ∑ x ∈ X2, x i * x j = 0 := by
    intro i j hij
    rw [hsum_X, Fin.sum_univ_five]
    have hval : (-1 / 2 : ℝ) * (-1 / 2) + 2 * α * β + 2 * β ^ 2 = 0 := by
      dsimp [α, β]
      linear_combination (-1 / 16 : ℝ) * hs2
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [pts, pts5, p0, p1, p2, p3, p4]
         linarith [hval])
  have hdes : IsSphericalDesign 2 X2 :=
    sphereAvg_linear_design_of_cond X2 hnorm (by rw [hcard]; decide)
      hdeg1 hdeg2_eq hdeg2_ne
  refine le_antisymm (Nat.sInf_le ⟨X2, hcard, hdes⟩) ?_
  refine le_csInf ⟨5, ⟨X2, hcard, hdes⟩⟩ ?_
  rintro m ⟨X, rfl, hX⟩
  exact a_two_lower X hX

theorem OMA.solution : OMA.R_oeis_a076870_R1.H1 :=
  ⟨a_zero_eq, a_one_eq, a_two_eq⟩
