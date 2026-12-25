import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Finite determination of weight-two cusp forms on Γ₀(N)

Credit: @pankajarm. Step H2 of the fixed-level reduction by
@kasugano-haluka (PR #154312, GitHub @kasugan0-haruka).

Take the norm of the difference to level one. One factor is the
difference itself and the remaining factors are bounded at infinity.
Passing to the punctured q-disc shows that the norm has at least the
same order of vanishing. Apply Mathlib's level-one Sturm bound at weight
twice the index. Thus coefficients 0 through floor(index / 6) suffice.
-/

open Matrix UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
open Filter Asymptotics Topology
noncomputable section

open scoped CongruenceSubgroup
open ModularForm

private theorem toCuspO {f g : ℍ → ℂ} (h : f =O[atImInfty] g) :
    cuspFunction 1 f =O[𝓝[≠] (0 : ℂ)] cuspFunction 1 g := by
  have t := tendsto_comap_im_ofComplex.comp (Function.Periodic.invQParam_tendsto one_pos)
  refine (h.comp_tendsto t).congr' ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with q hq <;>
    simp only [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq, Function.comp_apply]

private theorem q_order_eq {f : ℍ → ℂ} (ha : AnalyticAt ℂ (cuspFunction 1 f) 0) :
    (qExpansion 1 f).order = analyticOrderAt (cuspFunction 1 f) 0 := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
  constructor
  · intro hn i hi
    have hc := PowerSeries.coeff_of_lt_order i ((ENat.natCast_lt_natCast.mpr hi).trans_le hn)
    rw [qExpansion_coeff] at hc
    exact (mul_eq_zero.mp hc).resolve_left (by simp [Nat.factorial_ne_zero])
  · intro hd
    exact PowerSeries.nat_le_order _ _ fun i hi ↦ by rw [qExpansion_coeff, hd i hi, mul_zero]

private theorem analytic_order_le_of_bigO {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (h : f =O[𝓝[≠] 0] g) :
    analyticOrderAt g 0 ≤ analyticOrderAt f 0 := by
  by_contra! hlt
  obtain ⟨n, hn⟩ : ∃ n : ℕ, analyticOrderAt f 0 = n :=
    ⟨_, (ENat.natCast_toNat hlt.ne_top).symm⟩
  rw [hn] at hlt
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt g 0 := by
    rw [Nat.cast_add_one, ENat.natCast_add_one_le_iff]
    exact hlt
  obtain ⟨u, hu, hu0, heu⟩ := hf.analyticOrderAt_eq_natCast.mp hn
  obtain ⟨v, hv, hev⟩ := (natCast_le_analyticOrderAt hg).mp hle
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  have hbound : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖u z‖ ≤ C * (‖z‖ * ‖v z‖) := by
    filter_upwards [hC, heu.filter_mono nhdsWithin_le_nhds,
      hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hfu hgv hz0
    have hz' : z ≠ 0 := hz0
    rw [hfu, hgv, sub_zero, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow,
      norm_pow, pow_succ, mul_assoc, mul_left_comm C] at hz
    exact le_of_mul_le_mul_left hz (by positivity)
  have huv : ‖u 0‖ ≤ C * (‖(0 : ℂ)‖ * ‖v 0‖) :=
    le_of_tendsto_of_tendsto hu.continuousAt.norm.continuousWithinAt
      (continuousAt_const.mul (continuousAt_id.norm.mul hv.continuousAt.norm)).continuousWithinAt
      hbound
  simp [hu0] at huv

open SlashInvariantForm in
private theorem norm_le_form {N : ℕ} [NeZero N]
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) =O[atImInfty] (f : ℍ → ℂ) := by
  classical
  let Q := 𝒮ℒ ⧸ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ
  let : Fintype Q := Fintype.ofFinite Q
  let e : Q := ⟦(1 : 𝒮ℒ)⟧
  have bdd (q : Q) : IsBoundedAtImInfty (quotientFunc f q) := by
    induction q using Quotient.inductionOn with
    | h r =>
      rw [quotientFunc_mk]
      obtain ⟨g, hg⟩ := (𝒮ℒ).inv_mem r.property
      rw [← hg]
      have h := ModularFormClass.bdd_at_infty_slash f g
      rw [ModularForm.SL_slash] at h
      exact h
  have prodB : (∏ q ∈ Finset.univ.erase e, quotientFunc f q) =O[atImInfty] (1 : ℍ → ℝ) := by
    rw [Finset.prod_fn, show (1 : ℍ → ℝ) = fun _ ↦ ∏ _q ∈ Finset.univ.erase e, (1 : ℝ) by ext; simp]
    exact IsBigO.finsetProd (f := quotientFunc f) (g := fun _ ↦ (1 : ℍ → ℝ)) (fun i _ ↦ bdd i)
  have he : quotientFunc f e = (f : ℍ → ℂ) := by simp [e]
  rw [ModularForm.coe_norm, ← Finset.mul_prod_erase Finset.univ (quotientFunc f)
    (Finset.mem_univ e), he]
  have h := (isBigO_refl (f : ℍ → ℂ) atImInfty).norm_right.mul prodB
  simp only [Pi.one_apply, mul_one] at h
  exact h.of_norm_right

/-- The norm preserves at least the order of vanishing of the identity factor.
Therefore the level-one Sturm bound applies with the weight multiplied by the index. -/
private theorem finiteDetermination : ∀ N : ℕ, 0 < N → ∃ r : ℕ,
    ∀ f g : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2,
    (∀ i : Fin r, (qExpansion 1 f).coeff (i : ℕ) = (qExpansion 1 g).coeff (i : ℕ)) → f = g := by
  intro N hN
  let : NeZero N := ⟨hN.ne'⟩
  let Γ := (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
  let k : ℤ := 2 * (Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ) : ℤ)
  have per : (1 : ℝ) ∈ Γ.strictPeriods := by simp [Γ]
  refine ⟨k.toNat / 12 + 1, ?_⟩
  intro f g heq
  let u := f - g
  have hs : (↑(k.toNat / 12) : ℕ∞) < (qExpansion 1 u).order := by
    refine lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _))
      (PowerSeries.nat_le_order _ _ fun i hi ↦ ?_)
    change (qExpansion 1 ((f : ℍ → ℂ) - (g : ℍ → ℂ))).coeff i = 0
    rw [ModularForm.qExpansion_sub one_pos per f g, map_sub]
    exact sub_eq_zero.mpr (heq ⟨i, hi⟩)
  have hu := ModularFormClass.analyticAt_cuspFunction_zero u one_pos per
  have hv := ModularFormClass.analyticAt_cuspFunction_zero
    (ModularForm.norm 𝒮ℒ u) one_pos one_mem_strictPeriods_SL
  have hle : (qExpansion 1 u).order ≤ (qExpansion 1 (ModularForm.norm 𝒮ℒ u)).order := by
    rw [q_order_eq hu, q_order_eq hv]
    exact analytic_order_le_of_bigO hv hu (toCuspO (norm_le_form u))
  have hv0 := ModularForm.sturm_bound_levelOne (f := ModularForm.norm 𝒮ℒ u) (hs.trans_le hle)
  apply sub_eq_zero.mp
  apply DFunLike.coe_injective
  exact (ModularForm.norm_eq_zero_iff 𝒮ℒ u).mp hv0

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2 :=
  finiteDetermination
