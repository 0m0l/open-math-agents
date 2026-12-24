import OMAReductions.R_mo_510489_R1_H1_R1
import Mathlib

/-!
# Proof of `mo-510489.R1.H1.R1.H1`

We prove that for any two planar Jordan curves `C, D ⊆ Plane` and any homeomorphism `e : C ≃ₜ D`,
`e` extends to a homeomorphism `F : L C ≃ₜ L D` between their closed bounded sides
`L K = K ∪ {x | x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)}`.

The proof proceeds via:
1. Winding numbers (`HasWind`), arc non-separation (`arc_compl_isConnected`), boundary
   accessibility of complementary components (`frontier W = Γ`), connectedness of `Wᶜ`,
   and nonemptiness of the bounded interior via the box-gluing winding argument.
2. Dixon's (1971) homological Cauchy theorem on any open `W ⊆ ℂ` with connected unbounded
   complement, yielding holomorphic logarithms and square roots of nonvanishing holomorphic maps.
3. The Riemann Mapping Theorem (Montel via Cauchy derivative bounds and Arzela-Ascoli, Hurwitz
   via `HasWind`, and Koebe square-root maximization) giving a biholomorphism `f : 𝔻 → W`.
4. Caratheodory's boundary extension theorem (Wolff length-area lemma on circular crosscuts,
   Jordan arc oscillation bound, and Koebe no-constant-arc lemma) extending `f` to a
   homeomorphism `F : closedBall 0 1 ≃ₜ W ∪ Γ` mapping `S^1` onto `Γ`.
5. Uniqueness of the bounded component `W = Ω` by comparing winding numbers of two closed-disk
   homeomorphisms, followed by radial extension of `S^1 ≃ₜ S^1` over `closedBall 0 1`.
-/

namespace OMA.MO510489H1

open Set Metric Topology Filter
open OMA.S_mo_510489 (Plane)

private def Lset (K : Set Plane) : Set Plane :=
  K ∪ {x | x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)}

/-! ## Section 1: Complex identification of `Plane` and radial extension on the closed unit disk -/

private noncomputable def toC : Plane ≃L[ℝ] ℂ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    { toFun := fun v => (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
      invFun := fun z => ![z.re, z.im]
      map_add' := fun x y => by simp only [Pi.add_apply, Complex.ofReal_add]; ring
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul,
          RingHom.id_apply]
        ring
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun z => by simp [Complex.re_add_im]
      continuous_toFun :=
        (Complex.continuous_ofReal.comp (continuous_apply 0)).add
          ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)
      continuous_invFun := continuous_pi fun i => by
        fin_cases i
        · exact Complex.continuous_re
        · exact Complex.continuous_im }

private lemma norm_toC (p : Plane) : ‖toC p‖ = ‖p‖ := by
  have hsq : ‖toC p‖ ^ 2 = ‖p‖ ^ 2 := by
    have hval : toC p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := rfl
    rw [hval, Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    ring
  nlinarith [norm_nonneg (toC p), norm_nonneg p]

private lemma toC_isometry : Isometry toC := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_toC]

private lemma toC_sphere : toC '' sphere (0 : Plane) 1 = sphere (0 : ℂ) 1 := by
  ext z
  simp only [mem_image, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨p, hp, rfl⟩; rw [norm_toC, hp]
  · intro hz
    refine ⟨toC.symm z, ?_, toC.apply_symm_apply z⟩
    rw [← norm_toC, toC.apply_symm_apply, hz]

private noncomputable def circleEquivSphereC : Circle ≃ₜ sphere (0 : ℂ) 1 where
  toFun := fun s => ⟨(s : ℂ), by simpa [mem_sphere_zero_iff_norm] using Circle.norm_coe s⟩
  invFun := fun z => ⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp z.2)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_subtype_val.subtype_mk
    (fun s => by simpa [mem_sphere_zero_iff_norm] using Circle.norm_coe s)
  continuous_invFun := continuous_subtype_val.subtype_mk
    (fun z => mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp z.2))

private noncomputable def unitDir (z : ℂ) (hz : z ≠ 0) : sphere (0 : ℂ) 1 :=
  ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

private noncomputable def radialMap (h : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1)
    (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  if hz : (z : ℂ) = 0 then
    ⟨0, mem_closedBall_self zero_le_one⟩
  else
    ⟨(‖(z : ℂ)‖ : ℂ) * (h (unitDir (z : ℂ) hz) : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), mem_sphere_zero_iff_norm.mp (h (unitDir (z : ℂ) hz)).2,
        mul_one]
      exact mem_closedBall_zero_iff.mp z.2⟩

private lemma radialMap_val_zero (h : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1)
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = 0) : (radialMap h z : ℂ) = 0 := by
  unfold radialMap; rw [dif_pos hz]

private lemma radialMap_val_ne (h : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1)
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ≠ 0) :
    (radialMap h z : ℂ) = (‖(z : ℂ)‖ : ℂ) * (h (unitDir (z : ℂ) hz) : ℂ) := by
  unfold radialMap; rw [dif_neg hz]

private lemma radialMap_norm (h : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1)
    (z : closedBall (0 : ℂ) 1) : ‖(radialMap h z : ℂ)‖ = ‖(z : ℂ)‖ := by
  by_cases hz : (z : ℂ) = 0
  · rw [radialMap_val_zero h hz, hz]
  · rw [radialMap_val_ne h hz, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), mem_sphere_zero_iff_norm.mp (h (unitDir (z : ℂ) hz)).2,
      mul_one]

private lemma radialMap_continuous {h : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1}
    (hh : Continuous h) : Continuous (radialMap h) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : (z : ℂ) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun w hw => ?_⟩
    have hw_norm : ‖(w : ℂ)‖ < ε := by
      have hdist : dist (w : ℂ) (z : ℂ) < ε := hw
      simpa [hz, dist_zero_right] using hdist
    change dist (radialMap h w : ℂ) (radialMap h z : ℂ) < ε
    rw [radialMap_val_zero h hz, dist_zero_right, radialMap_norm]
    exact hw_norm
  · have hopen : IsOpen {w : closedBall (0 : ℂ) 1 | (w : ℂ) ≠ 0} :=
      isOpen_ne.preimage continuous_subtype_val
    have hmem : z ∈ {w : closedBall (0 : ℂ) 1 | (w : ℂ) ≠ 0} := hz
    let unitMap : {w : closedBall (0 : ℂ) 1 // (w : ℂ) ≠ 0} → sphere (0 : ℂ) 1 :=
      fun w => unitDir (w.1 : ℂ) w.2
    have hunit_cont : Continuous unitMap := by
      apply Continuous.subtype_mk
      have h1 : Continuous (fun w : {w : closedBall (0 : ℂ) 1 // (w : ℂ) ≠ 0} => ‖(w.1 : ℂ)‖) :=
        continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)
      have h2 : Continuous (fun w : {w : closedBall (0 : ℂ) 1 // (w : ℂ) ≠ 0} => (‖(w.1 : ℂ)‖⁻¹ : ℝ)) :=
        h1.inv₀ (fun w => norm_ne_zero_iff.mpr w.2)
      exact (Complex.continuous_ofReal.comp h2).mul
        (continuous_subtype_val.comp continuous_subtype_val)
    have hprod : Continuous (fun w : {w : closedBall (0 : ℂ) 1 // (w : ℂ) ≠ 0} =>
        (‖(w.1 : ℂ)‖ : ℂ) * (h (unitMap w) : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_norm.comp
        (continuous_subtype_val.comp continuous_subtype_val))).mul
        (continuous_subtype_val.comp (hh.comp hunit_cont))
    have hcont_on : ContinuousOn (fun w : closedBall (0 : ℂ) 1 => (radialMap h w : ℂ))
        {w : closedBall (0 : ℂ) 1 | (w : ℂ) ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hprod.congr fun w => (radialMap_val_ne h w.2).symm
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hcont_on.continuousAt (hopen.mem_nhds hmem))

private lemma radialMap_comp_inv (h₁ h₂ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1)
    (hinv : ∀ s, h₁ (h₂ s) = s) (z : closedBall (0 : ℂ) 1) :
    radialMap h₁ (radialMap h₂ z) = z := by
  apply Subtype.ext
  by_cases hz : (z : ℂ) = 0
  · rw [radialMap_val_zero h₁ (radialMap_val_zero h₂ hz), hz]
  · have hnorm : ‖(radialMap h₂ z : ℂ)‖ = ‖(z : ℂ)‖ := radialMap_norm h₂ z
    have hfz : (radialMap h₂ z : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      exact hz (norm_eq_zero.mp hnorm.symm)
    have hdir : unitDir (radialMap h₂ z : ℂ) hfz = h₂ (unitDir (z : ℂ) hz) := by
      apply Subtype.ext
      change ((‖(radialMap h₂ z : ℂ)‖⁻¹ : ℝ) : ℂ) * (radialMap h₂ z : ℂ) = (h₂ (unitDir (z : ℂ) hz) : ℂ)
      rw [hnorm, radialMap_val_ne h₂ hz, ← mul_assoc]
      have h1 : ((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) * (‖(z : ℂ)‖ : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
      rw [h1, one_mul]
    rw [radialMap_val_ne h₁ hfz, hdir, hinv, hnorm]
    change (‖(z : ℂ)‖ : ℂ) * (((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) * (z : ℂ)) = (z : ℂ)
    rw [← mul_assoc]
    have h1 : (‖(z : ℂ)‖ : ℂ) * ((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz)
    rw [h1, one_mul]

private noncomputable def radialExtend (h : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun := radialMap h
  invFun := radialMap h.symm
  left_inv := radialMap_comp_inv h.symm h h.symm_apply_apply
  right_inv := radialMap_comp_inv h h.symm h.apply_symm_apply
  continuous_toFun := radialMap_continuous h.continuous
  continuous_invFun := radialMap_continuous h.symm.continuous

private lemma radialExtend_on_sphere (h : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1)
    (s : sphere (0 : ℂ) 1) :
    (radialExtend h ⟨(s : ℂ), sphere_subset_closedBall s.2⟩ : ℂ) = (h s : ℂ) := by
  have hs_norm : ‖(s : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
  have hs_ne : (s : ℂ) ≠ 0 := by intro h0; rw [h0, norm_zero] at hs_norm; norm_num at hs_norm
  have hdir : unitDir (s : ℂ) hs_ne = s := by
    apply Subtype.ext
    change ((‖(s : ℂ)‖⁻¹ : ℝ) : ℂ) * (s : ℂ) = (s : ℂ)
    simp [hs_norm]
  change (radialMap h ⟨(s : ℂ), sphere_subset_closedBall s.2⟩ : ℂ) = (h s : ℂ)
  rw [radialMap_val_ne h hs_ne, hdir, hs_norm]
  simp

/-! ## Section 2: Continuous exponential lifts, winding numbers, and arc non-separation -/

private lemma re_pos_of_norm_sub_lt {z w : ℂ} (hw : w ≠ 0) (h : ‖z - w‖ < ‖w‖) :
    0 < (z / w).re := by
  have h1 : ‖z / w - 1‖ < 1 := by
    have hrew : z / w - 1 = (z - w) / w := by field_simp [hw]
    rw [hrew, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hw)).mpr h
  have hre : |(z / w - 1).re| ≤ ‖z / w - 1‖ := Complex.abs_re_le_norm _
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith [(abs_le.mp (hre.trans_lt h1).le).1, abs_lt.mp (hre.trans_lt h1)]

private lemma exists_exp_lift_small {f : ℝ → ℂ} {a b : ℝ} (_hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hfa : f a ≠ 0)
    (hsmall : ∀ t ∈ Icc a b, ‖f t - f a‖ < ‖f a‖) (w₀ : ℂ) (hw₀ : Complex.exp w₀ = f a) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc a b) ∧ g a = w₀ ∧
      ∀ t ∈ Icc a b, Complex.exp (g t) = f t := by
  let g : ℝ → ℂ := fun t => w₀ + Complex.log (f t / f a)
  refine ⟨g, ?_, ?_, ?_⟩
  · refine continuousOn_const.add ?_
    intro t ht
    have hre : 0 < (f t / f a).re := re_pos_of_norm_sub_lt hfa (hsmall t ht)
    have hlog : ContinuousAt Complex.log (f t / f a) := continuousAt_clog (Or.inl hre)
    have hdiv : ContinuousWithinAt (fun x => f x / f a) (Icc a b) t := (hf t ht).div_const (f a)
    exact ContinuousAt.comp_continuousWithinAt (f := fun x => f x / f a) hlog hdiv
  · dsimp only [g]
    rw [div_self hfa, Complex.log_one, add_zero]
  · intro t ht
    have hre : 0 < (f t / f a).re := re_pos_of_norm_sub_lt hfa (hsmall t ht)
    have hne : f t / f a ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    dsimp only [g]
    rw [Complex.exp_add, hw₀, Complex.exp_log hne, mul_div_cancel₀ _ hfa]

private lemma exists_exp_lift_Icc {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (g t) = f t := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hne01 : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn hne01 (continuous_norm.comp_continuousOn hf)
  set m : ℝ := ‖f t₀‖
  have hm : 0 < m := norm_pos_iff.mpr (hne t₀ ht₀)
  have huc : UniformContinuousOn f (Icc 0 1) := hcomp.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hdist⟩ := huc m hm
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    linarith [div_pos zero_lt_one hδ]
  have hstep : (1 : ℝ) / N < δ := by
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    rw [div_lt_iff₀ hNR]
    linarith [(div_lt_iff₀ hδ).mp hN]
  have hbuild : ∀ k : ℕ, k ≤ N →
      ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 ((k : ℝ) / N)) ∧
        ∀ t ∈ Icc 0 ((k : ℝ) / N), Complex.exp (g t) = f t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => Complex.log (f 0), continuousOn_const, ?_⟩
      intro t ht
      have ht0 : t = 0 := by simp only [Nat.cast_zero, zero_div, mem_Icc] at ht; linarith
      subst ht0
      exact Complex.exp_log (hne 0 (left_mem_Icc.mpr zero_le_one))
    | succ k ih =>
      intro hk
      obtain ⟨g1, hg1c, hg1e⟩ := ih (by omega)
      set a : ℝ := (k : ℝ) / N
      set b : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hNR.le
      have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNR.le
      have hb1 : b ≤ 1 := (div_le_one hNR).mpr (by exact_mod_cast hk)
      have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, hab.trans hb1⟩
      have hsub_ab : Icc a b ⊆ Icc 0 1 := fun t ht => ⟨ha0.trans ht.1, ht.2.trans hb1⟩
      have hsmall : ∀ t ∈ Icc a b, ‖f t - f a‖ < ‖f a‖ := by
        intro t ht
        have hdt : dist t a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have hba : b - a = 1 / (N : ℝ) := by dsimp only [a, b]; push_cast; ring
          linarith [ht.2]
        have hlt : ‖f t - f a‖ < m := by
          simpa only [dist_eq_norm] using hdist t (hsub_ab ht) a ha_mem hdt
        exact hlt.trans_le (hmin ha_mem)
      obtain ⟨g2, hg2c, hg2a, hg2e⟩ := exists_exp_lift_small hab (hf.mono hsub_ab)
        (hne a ha_mem) hsmall (g1 a) (hg1e a ⟨ha0, le_rfl⟩)
      let g : ℝ → ℂ := fun t => if t ≤ a then g1 t else g2 t
      have hagree : g1 a = g2 a := hg2a.symm
      have hg_on1 : EqOn g g1 (Icc 0 a) := fun t ht => by simp [g, ht.2]
      have hg_on2 : EqOn g g2 (Icc a b) := fun t ht => by
        dsimp only [g]
        by_cases hle : t ≤ a
        · have hta : t = a := le_antisymm hle ht.1
          rw [if_pos hle, hta, hagree]
        · rw [if_neg hle]
      have hunion : Icc (0 : ℝ) b = Icc 0 a ∪ Icc a b := by
        ext t; simp only [mem_Icc, mem_union]; constructor
        · intro ht; by_cases h : t ≤ a; exact Or.inl ⟨ht.1, h⟩; exact Or.inr ⟨le_of_not_ge h, ht.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      refine ⟨g, ?_, ?_⟩
      · rw [hunion]
        exact (hg1c.congr hg_on1).union_of_isClosed (hg2c.congr hg_on2) isClosed_Icc isClosed_Icc
      · intro t ht
        rw [hunion] at ht
        rcases ht with ht1 | ht2
        · rw [hg_on1 ht1]; exact hg1e t ht1
        · rw [hg_on2 ht2]; exact hg2e t ht2
  obtain ⟨g, hgc, hge⟩ := hbuild N le_rfl
  have hNN : ((N : ℕ) : ℝ) / N = 1 := div_self (Nat.cast_ne_zero.mpr hNpos.ne')
  rw [hNN] at hgc hge
  exact ⟨g, hgc, hge⟩

private lemma exp_eq_const_mul_two_pi_I {S : Set ℝ} (hS : IsConnected S)
    {g₁ g₂ : ℝ → ℂ} (h₁ : ContinuousOn g₁ S) (h₂ : ContinuousOn g₂ S)
    (heq : ∀ t ∈ S, Complex.exp (g₁ t) = Complex.exp (g₂ t)) :
    ∃ k : ℤ, ∀ t ∈ S, g₁ t - g₂ t = k * (2 * Real.pi * Complex.I) := by
  let q : ℝ → ℝ := fun t => ((g₁ t - g₂ t) / (2 * Real.pi * Complex.I)).re
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hq_int : ∀ t ∈ S, ∃ k : ℤ, g₁ t - g₂ t = k * (2 * Real.pi * Complex.I) ∧ q t = k := by
    intro t ht
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (heq t ht)
    have hdiff : g₁ t - g₂ t = k * (2 * Real.pi * Complex.I) := by linear_combination hk
    refine ⟨k, hdiff, ?_⟩
    dsimp only [q]
    rw [hdiff, mul_div_cancel_right₀ _ h2pi]
    simp
  have hqc : ContinuousOn q S :=
    Complex.continuous_re.comp_continuousOn ((h₁.sub h₂).div_const _)
  obtain ⟨t₀, ht₀⟩ := hS.nonempty
  obtain ⟨k₀, _, hk₀⟩ := hq_int t₀ ht₀
  have hconst : ∀ t ∈ S, q t = k₀ := by
    intro t ht
    by_contra hne
    have hconn : IsPreconnected (q '' S) := hS.isPreconnected.image q hqc
    have h0 : (k₀ : ℝ) ∈ q '' S := ⟨t₀, ht₀, hk₀⟩
    obtain ⟨k, _, hk⟩ := hq_int t ht
    have h1 : (k : ℝ) ∈ q '' S := ⟨t, ht, hk⟩
    have hkne : k ≠ k₀ := fun h => hne (by rw [hk, h])
    have hmid_val : ∃ m : ℝ, (m ∈ Icc (min (k₀ : ℝ) k) (max (k₀ : ℝ) k)) ∧ ∀ z : ℤ, m ≠ z := by
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · refine ⟨(k : ℝ) + 1 / 2, ?_, ?_⟩
        · rw [min_eq_right (by exact_mod_cast hlt.le), max_eq_left (by exact_mod_cast hlt.le)]
          have h1' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast hlt
          constructor <;> linarith
        · intro z hz
          have hkz1 : k < z := by exact_mod_cast (show (k : ℝ) < z by linarith)
          have hkz2 : z < k + 1 := by exact_mod_cast (show (z : ℝ) < (k : ℝ) + 1 by linarith)
          omega
      · refine ⟨(k₀ : ℝ) + 1 / 2, ?_, ?_⟩
        · rw [min_eq_left (by exact_mod_cast hgt.le), max_eq_right (by exact_mod_cast hgt.le)]
          have h1' : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast hgt
          constructor <;> linarith
        · intro z hz
          have hkz1 : k₀ < z := by exact_mod_cast (show (k₀ : ℝ) < z by linarith)
          have hkz2 : z < k₀ + 1 := by exact_mod_cast (show (z : ℝ) < (k₀ : ℝ) + 1 by linarith)
          omega
    obtain ⟨m, hm_mem, hm_nint⟩ := hmid_val
    have hm_in : m ∈ q '' S := by
      rcases le_total (k₀ : ℝ) k with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hm_mem
        exact hconn.Icc_subset h0 h1 hm_mem
      · rw [min_eq_right hle, max_eq_left hle] at hm_mem
        exact hconn.Icc_subset h1 h0 hm_mem
    obtain ⟨tm, htm, hqm⟩ := hm_in
    obtain ⟨km, _, hqkm⟩ := hq_int tm htm
    exact hm_nint km (hqm.symm.trans hqkm)
  refine ⟨k₀, fun t ht => ?_⟩
  obtain ⟨k, hdiff, hk⟩ := hq_int t ht
  have hk_eq : k = k₀ := by exact_mod_cast (hk.symm.trans (hconst t ht))
  rw [hk_eq] at hdiff
  exact hdiff

private def HasWind (f : ℝ → ℂ) (k : ℤ) : Prop :=
  ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (g t) = f t) ∧
    g 1 - g 0 = k * (2 * Real.pi * Complex.I)

private lemma hasWind_exists {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) (hloop : f 1 = f 0) :
    ∃ k : ℤ, HasWind f k := by
  obtain ⟨g, hgc, hge⟩ := exists_exp_lift_Icc hf hne
  have hexp : Complex.exp (g 1) = Complex.exp (g 0) := by
    rw [hge 1 (right_mem_Icc.mpr zero_le_one), hge 0 (left_mem_Icc.mpr zero_le_one), hloop]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  exact ⟨k, g, hgc, hge, by linear_combination hk⟩

private lemma hasWind_unique {f : ℝ → ℂ} {k₁ k₂ : ℤ}
    (h1 : HasWind f k₁) (h2 : HasWind f k₂) : k₁ = k₂ := by
  obtain ⟨g₁, hg1c, hg1e, hg1d⟩ := h1
  obtain ⟨g₂, hg2c, hg2e, hg2d⟩ := h2
  obtain ⟨c, hc⟩ := exp_eq_const_mul_two_pi_I (isConnected_Icc zero_le_one) hg1c hg2c
    (fun t ht => (hg1e t ht).trans (hg2e t ht).symm)
  have h0 := hc 0 (left_mem_Icc.mpr zero_le_one)
  have h1' := hc 1 (right_mem_Icc.mpr zero_le_one)
  have heq : (k₁ : ℂ) * (2 * Real.pi * Complex.I) = (k₂ : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination -hg1d + hg2d + h1' - h0
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast mul_right_cancel₀ h2pi heq

private lemma hasWind_mul {f₁ f₂ : ℝ → ℂ} {k₁ k₂ : ℤ}
    (h1 : HasWind f₁ k₁) (h2 : HasWind f₂ k₂) :
    HasWind (fun t => f₁ t * f₂ t) (k₁ + k₂) := by
  obtain ⟨g₁, hg1c, hg1e, hg1d⟩ := h1
  obtain ⟨g₂, hg2c, hg2e, hg2d⟩ := h2
  refine ⟨fun t => g₁ t + g₂ t, hg1c.add hg2c, fun t ht => ?_, ?_⟩
  · rw [Complex.exp_add, hg1e t ht, hg2e t ht]
  · push_cast; linear_combination hg1d + hg2d

private lemma hasWind_zero_of_re_pos {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hre : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (f t).re) (hloop : f 1 = f 0) :
    HasWind f 0 := by
  refine ⟨fun t => Complex.log (f t), ?_, ?_, ?_⟩
  · intro t ht
    exact (continuousAt_clog (Or.inl (hre t ht))).comp_continuousWithinAt (hf t ht)
  · intro t ht
    have hne : f t ≠ 0 := fun h0 => by
      have := hre t ht; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
    exact Complex.exp_log hne
  · simp [hloop]

private lemma hasWind_of_close {f₁ f₂ : ℝ → ℂ} {k : ℤ}
    (hf1 : ContinuousOn f₁ (Icc 0 1)) (hf2 : ContinuousOn f₂ (Icc 0 1))
    (hne1 : ∀ t ∈ Icc (0 : ℝ) 1, f₁ t ≠ 0) (hloop1 : f₁ 1 = f₁ 0) (hloop2 : f₂ 1 = f₂ 0)
    (hclose : ∀ t ∈ Icc (0 : ℝ) 1, ‖f₂ t - f₁ t‖ < ‖f₁ t‖)
    (hk : HasWind f₁ k) : HasWind f₂ k := by
  have hq : HasWind (fun t => f₂ t / f₁ t) 0 := by
    apply hasWind_zero_of_re_pos (hf2.div hf1 hne1)
    · intro t ht; exact re_pos_of_norm_sub_lt (hne1 t ht) (hclose t ht)
    · simp [hloop1, hloop2]
  have hmul := hasWind_mul hk hq
  rw [add_zero] at hmul
  obtain ⟨g, hgc, hge, hgd⟩ := hmul
  refine ⟨g, hgc, fun t ht => ?_, hgd⟩
  rw [hge t ht]
  dsimp only
  exact mul_div_cancel₀ _ (hne1 t ht)

private lemma hasWind_homotopy {H : ℝ × ℝ → ℂ}
    (hHc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hHne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) ≠ 0)
    (hHloop : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1) = H (s, 0))
    {k : ℤ} (h0 : HasWind (fun t => H (0, t)) k) :
    HasWind (fun t => H (1, t)) k := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hneS : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn hneS (continuous_norm.comp_continuousOn hHc)
  set m : ℝ := ‖H p₀‖
  have hm : 0 < m := norm_pos_iff.mpr (hHne p₀.1 hp₀.1 p₀.2 hp₀.2)
  have huc : UniformContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) := hcomp.uniformContinuousOn_of_continuous hHc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hdist⟩ := huc m hm
  have hslice : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t => H (s, t)) (Icc 0 1) := fun s hs =>
    hHc.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs, ht⟩)
  have hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s' - s| < δ →
      ∀ j : ℤ, HasWind (fun t => H (s, t)) j → HasWind (fun t => H (s', t)) j := by
    intro s hs s' hs' hds j hj
    apply hasWind_of_close (hslice s hs) (hslice s' hs') (hHne s hs) (hHloop s hs) (hHloop s' hs')
      _ hj
    intro t ht
    have hd : dist (s', t) (s, t) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
      exact hds
    have hlt : ‖H (s', t) - H (s, t)‖ < m := by
      simpa only [dist_eq_norm] using hdist (s', t) ⟨hs', ht⟩ (s, t) ⟨hs, ht⟩ hd
    exact hlt.trans_le (hmin ⟨hs, ht⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0'
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos zero_lt_one hδ]
  have hstep : (1 : ℝ) / N < δ := by
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    rw [div_lt_iff₀ hNR]; linarith [(div_lt_iff₀ hδ).mp hN]
  have hind : ∀ i : ℕ, i ≤ N → HasWind (fun t => H ((i : ℝ) / N, t)) k := by
    intro i
    induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi
      have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have hs : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hNR.le, (div_le_one hNR).mpr (by exact_mod_cast (by omega : i ≤ N))⟩
      have hs' : ((i + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hNR.le, (div_le_one hNR).mpr (by exact_mod_cast hi)⟩
      have hdiff : |((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N| < δ := by
        have heq : ((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N = 1 / (N : ℝ) := by push_cast; ring
        rw [heq, abs_of_pos (div_pos zero_lt_one hNR)]
        exact hstep
      exact hloc _ hs _ hs' hdiff k (ih (by omega))
  have hNN : ((N : ℕ) : ℝ) / N = 1 := div_self (Nat.cast_ne_zero.mpr hNpos.ne')
  simpa [hNN] using hind N le_rfl

private lemma hasWind_circle_one {r : ℝ} (hr : 0 < r) :
    HasWind (fun t => (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) 1 := by
  refine ⟨fun t => Complex.log r + (2 * Real.pi * t : ℝ) * Complex.I, ?_, ?_, ?_⟩
  · fun_prop
  · intro t _
    rw [Complex.exp_add, Complex.exp_log (Complex.ofReal_ne_zero.mpr hr.ne')]
  · push_cast; ring

private lemma isPathConnected_outer (R : ℝ) (hR : 0 < R) :
    IsPathConnected {z : ℂ | R ≤ ‖z‖} := by
  refine ⟨(R : ℂ), by change R ≤ ‖(R : ℂ)‖; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR], ?_⟩
  intro z hz
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le hR hz
  let θ : ℝ := Complex.arg z
  have harg : (‖z‖ : ℂ) * Complex.exp (θ * Complex.I) = z := Complex.norm_mul_exp_arg_mul_I z
  let γ : ℝ → ℂ := fun t =>
    if t ≤ (1 : ℝ) / 2 then
      (((1 - 2 * t) * R + 2 * t * ‖z‖ : ℝ) : ℂ) * Complex.exp ((2 * t * θ : ℝ) * Complex.I)
    else
      ((‖z‖ : ℂ) * Complex.exp (θ * Complex.I))
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
      ext t; simp only [mem_Icc, mem_union]; constructor
      · intro ht; by_cases h : t ≤ 1 / 2; exact Or.inl ⟨ht.1, h⟩; exact Or.inr ⟨le_of_not_ge h, ht.2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    rw [hunion]
    have hc1 : ContinuousOn γ (Icc 0 (1 / 2)) := by
      have heq : EqOn γ (fun t => (((1 - 2 * t) * R + 2 * t * ‖z‖ : ℝ) : ℂ) *
          Complex.exp ((2 * t * θ : ℝ) * Complex.I)) (Icc 0 (1 / 2)) := fun t ht => by
        dsimp only [γ]; rw [if_pos ht.2]
      exact (by fun_prop : ContinuousOn _ _).congr heq
    have hc2 : ContinuousOn γ (Icc (1 / 2) 1) := by
      have heq : EqOn γ (fun _ => (‖z‖ : ℂ) * Complex.exp (θ * Complex.I)) (Icc (1 / 2) 1) := by
        intro t ht
        dsimp only [γ]
        by_cases hle : t ≤ 1 / 2
        · have ht2 : t = 1 / 2 := le_antisymm hle ht.1
          rw [if_pos hle, ht2]; norm_num
        · rw [if_neg hle]
      exact continuousOn_const.congr heq
    exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  refine ⟨⟨⟨fun t => γ t.1, hγ_cont.comp_continuous continuous_subtype_val (fun t => t.2)⟩, ?_, ?_⟩, ?_⟩
  · change γ 0 = (R : ℂ); dsimp only [γ]; rw [if_pos (by norm_num)]; norm_num
  · change γ 1 = z; dsimp only [γ]; rw [if_neg (by norm_num)]; exact harg
  · intro t
    change R ≤ ‖γ t.1‖
    dsimp only [γ]
    split_ifs with hle
    · rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
      have hz' : R ≤ ‖z‖ := hz
      have hpos : R ≤ (1 - 2 * t.1) * R + 2 * t.1 * ‖z‖ := by nlinarith [t.2.1, hz']
      rw [abs_of_nonneg (hR.le.trans hpos)]
      exact hpos
    · rw [harg]; exact hz

private lemma arc_compl_isConnected {α : Icc (0 : ℝ) 1 → ℂ} (hαc : Continuous α)
    (hαi : Function.Injective α) : IsConnected (range α)ᶜ := by
  let A : Set ℂ := range α
  have hAcomp : IsCompact A := isCompact_range hαc
  have hAclosed : IsClosed A := hAcomp.isClosed
  obtain ⟨R0, hR0⟩ := hAcomp.isBounded.subset_ball (0 : ℂ)
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAball : ∀ z ∈ A, ‖z‖ < R := by
    intro z hz
    have h1 : ‖z‖ < R0 := by simpa [Metric.mem_ball, dist_zero_right] using hR0 hz
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  let E : Set ℂ := {z : ℂ | R ≤ ‖z‖}
  have hEsub : E ⊆ Aᶜ := fun z hz hmem => not_lt_of_ge hz (hAball z hmem)
  have hEconn : IsConnected E := (isPathConnected_outer R hRpos).isConnected
  have hRmemE : (R : ℂ) ∈ E := by
    change R ≤ ‖(R : ℂ)‖; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
  let Uinf : Set ℂ := connectedComponentIn Aᶜ (R : ℂ)
  have hEsubU : E ⊆ Uinf := hEconn.isPreconnected.subset_connectedComponentIn hRmemE hEsub
  refine ⟨⟨(R : ℂ), hEsub hRmemE⟩, ?_⟩
  have hall : Aᶜ ⊆ Uinf := by
    intro p hp
    by_contra hp_not
    let Up : Set ℂ := connectedComponentIn Aᶜ p
    have hUp_open : IsOpen Up := hAclosed.isOpen_compl.connectedComponentIn
    have hp_Up : p ∈ Up := mem_connectedComponentIn hp
    have hUp_disj : Disjoint Up Uinf := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have heq : Up = Uinf := (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm
      exact hp_not (heq ▸ hp_Up)
    have hUp_front : frontier Up ⊆ A := by
      intro z hz
      by_contra hz_compl
      have hUz_open : IsOpen (connectedComponentIn Aᶜ z) := hAclosed.isOpen_compl.connectedComponentIn
      have hz_mem : z ∈ connectedComponentIn Aᶜ z := mem_connectedComponentIn hz_compl
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hz.1 _ hUz_open hz_mem
      have heq : connectedComponentIn Aᶜ z = Up :=
        (connectedComponentIn_eq hw1).trans (connectedComponentIn_eq hw2).symm
      exact hz.2 (hUp_open.interior_eq.symm ▸ (heq ▸ hz_mem))
    let f₀ : ℝ → ℂ := fun t => if h : t ∈ Icc (0 : ℝ) 1 then α ⟨t, h⟩ - p else 1
    have hf₀_cont : ContinuousOn f₀ (Icc 0 1) := by
      have heq : EqOn (fun t : Icc (0 : ℝ) 1 => f₀ t.1) (fun t => α t - p) univ := by
        intro t _; dsimp only [f₀]; rw [dif_pos t.2]
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hαc.sub continuous_const).congr (fun t => (heq (mem_univ t)).symm)
    have hf₀_ne : ∀ t ∈ Icc (0 : ℝ) 1, f₀ t ≠ 0 := by
      intro t ht h0
      simp only [f₀, dif_pos ht, sub_eq_zero] at h0
      exact hp ⟨⟨t, ht⟩, h0⟩
    obtain ⟨g₀, hg₀c, hg₀e⟩ := exists_exp_lift_Icc hf₀_cont hf₀_ne
    have hα_closedEmb : IsClosedEmbedding α := hαc.isClosedEmbedding hαi
    let gr : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun t => (g₀ t.1).re, Complex.continuous_re.comp (continuousOn_iff_continuous_domRestrict.mp hg₀c)⟩
    let gi : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun t => (g₀ t.1).im, Complex.continuous_im.comp (continuousOn_iff_continuous_domRestrict.mp hg₀c)⟩
    obtain ⟨ur, _, hur⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding gr
      (t := univ) (fun _ => mem_univ _) univ_nonempty hα_closedEmb
    obtain ⟨ui, _, hui⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding gi
      (t := univ) (fun _ => mem_univ _) univ_nonempty hα_closedEmb
    let gtilde : ℂ → ℂ := fun z => (ur z : ℂ) + (ui z : ℂ) * Complex.I
    have hgtilde_cont : Continuous gtilde :=
      (Complex.continuous_ofReal.comp ur.continuous).add
        ((Complex.continuous_ofReal.comp ui.continuous).mul continuous_const)
    have hgtilde_A : ∀ z ∈ A, Complex.exp (gtilde z) = z - p := by
      rintro _ ⟨t, rfl⟩
      have hre : ur (α t) = (g₀ t.1).re := congr_fun hur t
      have him : ui (α t) = (g₀ t.1).im := congr_fun hui t
      have hgt : gtilde (α t) = g₀ t.1 := by apply Complex.ext <;> simp [gtilde, hre, him]
      rw [hgt, hg₀e t.1 t.2]; dsimp only [f₀]; rw [dif_pos t.2]
    classical
    let F : ℂ → ℂ := fun z => if z ∈ Up then z - p else Complex.exp (gtilde z)
    have hF_on_cl : EqOn F (fun z => z - p) (closure Up) := by
      intro z hz
      dsimp only [F]
      by_cases hzu : z ∈ Up
      · rw [if_pos hzu]
      · rw [if_neg hzu]
        exact hgtilde_A z (hUp_front ⟨hz, fun hi => hzu (interior_subset hi)⟩)
    have hF_on_compl : EqOn F (fun z => Complex.exp (gtilde z)) Upᶜ := fun z hz => by
      dsimp only [F]; rw [if_neg hz]
    have hF_cont : Continuous F := by
      rw [← continuousOn_univ]
      have huniv : (univ : Set ℂ) = closure Up ∪ Upᶜ := by
        ext z; simp only [mem_univ, mem_union, mem_compl_iff, true_iff]
        by_cases h : z ∈ Up; exact Or.inl (subset_closure h); exact Or.inr h
      rw [huniv]
      exact ((continuous_id.sub continuous_const).continuousOn.congr hF_on_cl).union_of_isClosed
        ((Complex.continuous_exp.comp hgtilde_cont).continuousOn.congr hF_on_compl)
        isClosed_closure hUp_open.isClosed_compl
    have hF_ne : ∀ z : ℂ, z ≠ p → F z ≠ 0 := by
      intro z hzp; dsimp only [F]; split_ifs
      · exact sub_ne_zero.mpr hzp
      · exact Complex.exp_ne_zero _
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUp_open p hp_Up
    set r₁ : ℝ := ε / 2
    set r₂ : ℝ := R + ‖p‖ + 1
    have hr₁ : 0 < r₁ := half_pos hε
    have hr₂_pos : 0 < r₂ := by linarith [norm_nonneg p]
    let H : ℝ × ℝ → ℂ := fun st =>
      F (p + (((1 - st.1) * r₁ + st.1 * r₂ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * st.2 : ℝ) * Complex.I))
    have hH_cont : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) := by apply Continuous.continuousOn; fun_prop
    have hH_ne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) ≠ 0 := by
      intro s hs t _
      apply hF_ne
      intro heq
      have hrad_pos : 0 < (1 - s) * r₁ + s * r₂ := by
        have h1 : 0 ≤ (1 - s) * r₁ := mul_nonneg (sub_nonneg.mpr hs.2) hr₁.le
        by_cases hs0 : s = 0
        · subst hs0; linarith
        · linarith [mul_pos (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hr₂_pos]
      have hnorm : ‖(((1 - s) * r₁ + s * r₂ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)‖ =
          (1 - s) * r₁ + s * r₂ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_eq_abs, abs_of_pos hrad_pos]
      have hz0 : (((1 - s) * r₁ + s * r₂ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = 0 := by
        linear_combination heq
      rw [hz0, norm_zero] at hnorm; linarith
    have hH_loop : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1) = H (s, 0) := by
      intro s _; dsimp only [H]
      have hexp1 : Complex.exp ((2 * Real.pi * 1 : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * 0 : ℝ) * Complex.I) := by simp [Complex.exp_two_pi_mul_I]
      rw [hexp1]
    have hH0 : HasWind (fun t => H (0, t)) 1 := by
      have heq : (fun t => H (0, t)) =
          (fun t => (r₁ : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) := by
        ext t; dsimp only [H]
        have hmem : p + (((1 - 0) * r₁ + 0 * r₂ : ℝ) : ℂ) *
            Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ∈ Up := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
          norm_num [r₁, abs_of_pos hr₁]; linarith
        dsimp only [F]; rw [if_pos hmem]; ring_nf
      rw [heq]; exact hasWind_circle_one hr₁
    have hH1_one : HasWind (fun t => H (1, t)) 1 := hasWind_homotopy hH_cont hH_ne hH_loop hH0
    have hH1_zero : HasWind (fun t => H (1, t)) 0 := by
      let γ₂ : ℝ → ℂ := fun t => p + (r₂ : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
      have hnotUp : ∀ t : ℝ, γ₂ t ∉ Up := by
        intro t hmem
        have hE : γ₂ t ∈ E := by
          change R ≤ ‖p + (r₂ : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)‖
          have h1 : ‖(r₂ : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)‖ = r₂ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
              Real.norm_eq_abs, abs_of_pos hr₂_pos]
          have htri := norm_sub_norm_le ((r₂ : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) (-p)
          rw [sub_neg_eq_add, norm_neg, add_comm, h1] at htri; linarith
        exact Set.disjoint_left.mp hUp_disj hmem (hEsubU hE)
      refine ⟨fun t => gtilde (γ₂ t), (hgtilde_cont.comp (by fun_prop : Continuous γ₂)).continuousOn,
        fun t _ => ?_, ?_⟩
      · dsimp only
        have heq : H (1, t) = F (γ₂ t) := by dsimp only [H, γ₂]; ring_nf
        rw [heq]; dsimp only [F]; rw [if_neg (hnotUp t)]
      · dsimp only
        have hγ10 : γ₂ 1 = γ₂ 0 := by dsimp only [γ₂]; simp [Complex.exp_two_pi_mul_I]
        rw [hγ10, sub_self, Int.cast_zero, zero_mul]
    have h10 : (1 : ℤ) = 0 := hasWind_unique hH1_one hH1_zero
    omega
  have heq : Aᶜ = Uinf := Set.Subset.antisymm hall (connectedComponentIn_subset Aᶜ (R : ℂ))
  rw [heq]
  exact isPreconnected_connectedComponentIn

private lemma circle_exp_surj (s : Circle) : ∃ θ : ℝ, Circle.exp θ = s := by
  refine ⟨Complex.arg (s : ℂ), ?_⟩
  apply Subtype.ext
  change Complex.exp (Complex.arg (s : ℂ) * Complex.I) = (s : ℂ)
  have hn : ‖(s : ℂ)‖ = 1 := Circle.norm_coe s
  simpa [hn] using Complex.norm_mul_exp_arg_mul_I (s : ℂ)

/-! ## Section 3: Frontier and complement of any component of a Jordan curve -/

private lemma frontier_component_eq {γ : Circle → ℂ} (hγ : Topology.IsEmbedding γ)
    {w₀ : ℂ} (hw₀ : w₀ ∉ range γ) :
    frontier (connectedComponentIn (range γ)ᶜ w₀) = range γ := by
  let Γ : Set ℂ := range γ
  let W : Set ℂ := connectedComponentIn Γᶜ w₀
  have hΓcomp : IsCompact Γ := isCompact_range hγ.continuous
  have hΓclosed : IsClosed Γ := hΓcomp.isClosed
  have hWopen : IsOpen W := hΓclosed.isOpen_compl.connectedComponentIn
  have hw₀W : w₀ ∈ W := mem_connectedComponentIn hw₀
  have hWsub : W ⊆ Γᶜ := connectedComponentIn_subset Γᶜ w₀
  have hfront_sub : frontier W ⊆ Γ := by
    intro z hz
    by_contra hzc
    have hUz_open : IsOpen (connectedComponentIn Γᶜ z) := hΓclosed.isOpen_compl.connectedComponentIn
    have hz_mem : z ∈ connectedComponentIn Γᶜ z := mem_connectedComponentIn hzc
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hz.1 _ hUz_open hz_mem
    have heq : connectedComponentIn Γᶜ z = W :=
      (connectedComponentIn_eq hw1).trans (connectedComponentIn_eq hw2).symm
    exact hz.2 (hWopen.interior_eq.symm ▸ (heq ▸ hz_mem))
  have hΓ_sub_front : Γ ⊆ frontier W := by
    rintro _ ⟨s₀, rfl⟩
    refine ⟨?_, fun hi => hWsub (interior_subset hi) (mem_range_self s₀)⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_contra hno
    push Not at hno
    have hdisj_ball : Disjoint (Metric.ball (γ s₀) ε) W := by
      rw [Set.disjoint_left]
      intro z hzb hzw
      exact not_lt.mpr (hno z hzw) (by simpa [Metric.mem_ball, dist_comm] using hzb)
    obtain ⟨θ₀, hθ₀⟩ := circle_exp_surj s₀
    have hcont0 : ContinuousAt (fun τ : ℝ => γ (Circle.exp (θ₀ + τ))) 0 :=
      (hγ.continuous.comp (Circle.exp.continuous.comp (continuous_const.add continuous_id))).continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := hcont0 ε hε
    set δ : ℝ := min (δ₀ / 2) (Real.pi / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
    have hδ_lt_pi : δ < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    have hδ_lt : ∀ τ : ℝ, |τ| ≤ δ → γ (Circle.exp (θ₀ + τ)) ∈ Metric.ball (γ s₀) ε := by
      intro τ hτ
      have hτ' : dist τ 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt hτ (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀))
      simpa [Metric.mem_ball, hθ₀] using hδ₀_ball hτ'
    let α : Icc (0 : ℝ) 1 → ℂ := fun t =>
      γ (Circle.exp (θ₀ + δ + t.1 * (2 * Real.pi - 2 * δ)))
    have hαc : Continuous α :=
      hγ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
    have hαi : Function.Injective α := by
      intro t₁ t₂ heq
      have hce : Circle.exp (θ₀ + δ + t₁.1 * (2 * Real.pi - 2 * δ)) =
          Circle.exp (θ₀ + δ + t₂.1 * (2 * Real.pi - 2 * δ)) := hγ.injective heq
      have hce' : Complex.exp ((θ₀ + δ + t₁.1 * (2 * Real.pi - 2 * δ) : ℝ) * Complex.I) =
          Complex.exp ((θ₀ + δ + t₂.1 * (2 * Real.pi - 2 * δ) : ℝ) * Complex.I) := by
        simpa only [Circle.coe_exp] using congrArg Subtype.val hce
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce'
      have hre : (t₁.1 - t₂.1) * (2 * Real.pi - 2 * δ) = k * (2 * Real.pi) := by
        push_cast at hk
        have hI : ((θ₀ + δ + t₁.1 * (2 * Real.pi - 2 * δ) -
            (θ₀ + δ + t₂.1 * (2 * Real.pi - 2 * δ))) : ℂ) * Complex.I =
            (k : ℂ) * (2 * Real.pi) * Complex.I := by linear_combination hk
        have hR : θ₀ + δ + t₁.1 * (2 * Real.pi - 2 * δ) -
            (θ₀ + δ + t₂.1 * (2 * Real.pi - 2 * δ)) = (k : ℝ) * (2 * Real.pi) := by
          exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
        linarith
      have hbd : |(t₁.1 - t₂.1) * (2 * Real.pi - 2 * δ)| < 2 * Real.pi := by
        have h1 : |t₁.1 - t₂.1| ≤ 1 :=
          abs_sub_le_iff.mpr ⟨by linarith [t₁.2.2, t₂.2.1], by linarith [t₂.2.2, t₁.2.1]⟩
        have h2 : 0 < 2 * Real.pi - 2 * δ := by linarith [Real.pi_pos]
        rw [abs_mul, abs_of_pos h2]; nlinarith
      rw [hre, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hbd
      have hk_abs : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have hk0 : k = 0 := by
        rcases abs_lt.mp hk_abs with ⟨h1, h2⟩
        have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
        have h2' : k < 1 := by exact_mod_cast h2
        omega
      rw [hk0, Int.cast_zero, zero_mul] at hre
      have h2pos : 2 * Real.pi - 2 * δ ≠ 0 := by linarith [Real.pi_pos]
      exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right h2pos))
    have hAc_conn : IsConnected (range α)ᶜ := arc_compl_isConnected hαc hαi
    have hmiss : ∀ z ∈ Γ, z ∉ range α → z ∈ Metric.ball (γ s₀) ε := by
      rintro _ ⟨s, rfl⟩ hnot
      let τ : ℝ := Complex.arg ((s / s₀ : Circle) : ℂ)
      have hτ_le : |τ| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
      have hτ_exp : Circle.exp (θ₀ + τ) = s := by
        rw [Circle.exp_add, hθ₀, Circle.exp_arg, mul_div_cancel]
      by_cases hsmall : |τ| ≤ δ
      · rw [← hτ_exp]; exact hδ_lt τ hsmall
      · exfalso; apply hnot
        have hgt : δ < |τ| := not_le.mp hsmall
        have h2pos : 0 < 2 * Real.pi - 2 * δ := by linarith [Real.pi_pos]
        rcases le_or_gt 0 τ with hτ0 | hτ0
        · rw [abs_of_nonneg hτ0] at hgt hτ_le
          let t : ℝ := (τ - δ) / (2 * Real.pi - 2 * δ)
          have ht : t ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) h2pos.le, (div_le_one h2pos).mpr (by linarith)⟩
          refine ⟨⟨t, ht⟩, ?_⟩
          dsimp only [α]
          have harg_eq : θ₀ + δ + t * (2 * Real.pi - 2 * δ) = θ₀ + τ := by
            dsimp only [t]; rw [div_mul_cancel₀ _ h2pos.ne']; ring
          rw [harg_eq, hτ_exp]
        · rw [abs_of_neg hτ0] at hgt hτ_le
          let t : ℝ := (τ + 2 * Real.pi - δ) / (2 * Real.pi - 2 * δ)
          have ht : t ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) h2pos.le, (div_le_one h2pos).mpr (by linarith)⟩
          refine ⟨⟨t, ht⟩, ?_⟩
          dsimp only [α]
          have harg_eq : θ₀ + δ + t * (2 * Real.pi - 2 * δ) = (θ₀ + τ) + 2 * Real.pi := by
            dsimp only [t]; rw [div_mul_cancel₀ _ h2pos.ne']; ring
          rw [harg_eq, Circle.exp_add, Circle.exp_two_pi, mul_one, hτ_exp]
    have hs0_not : γ s₀ ∉ range α := by
      rintro ⟨t, ht⟩
      have hce : Circle.exp (θ₀ + δ + t.1 * (2 * Real.pi - 2 * δ)) = Circle.exp θ₀ := by
        rw [hθ₀]; exact hγ.injective ht
      have hce' : Complex.exp ((θ₀ + δ + t.1 * (2 * Real.pi - 2 * δ) : ℝ) * Complex.I) =
          Complex.exp ((θ₀ : ℝ) * Complex.I) := by
        simpa only [Circle.coe_exp] using congrArg Subtype.val hce
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce'
      push_cast at hk
      have hI : ((δ + t.1 * (2 * Real.pi - 2 * δ) : ℝ) : ℂ) * Complex.I =
          (k : ℂ) * (2 * Real.pi) * Complex.I := by push_cast; linear_combination hk
      have hre : δ + t.1 * (2 * Real.pi - 2 * δ) = (k : ℝ) * (2 * Real.pi) := by
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
      have hpos1 : 0 < δ + t.1 * (2 * Real.pi - 2 * δ) := by nlinarith [t.2.1, Real.pi_pos]
      have hlt2 : δ + t.1 * (2 * Real.pi - 2 * δ) < 2 * Real.pi := by nlinarith [t.2.2, Real.pi_pos]
      have hk1' : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by nlinarith [Real.pi_pos])
      have hk2' : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos])
      omega
    let V₂ : Set ℂ := (Γᶜ \ W) ∪ Metric.ball (γ s₀) ε
    have hV₂_open : IsOpen V₂ := by
      refine IsOpen.union ?_ Metric.isOpen_ball
      rw [isOpen_iff_forall_mem_open]
      intro z ⟨hzc, hzw⟩
      refine ⟨connectedComponentIn Γᶜ z, ?_, hΓclosed.isOpen_compl.connectedComponentIn,
        mem_connectedComponentIn hzc⟩
      intro w hw
      refine ⟨connectedComponentIn_subset Γᶜ z hw, fun hww => hzw ?_⟩
      have heq : connectedComponentIn Γᶜ z = W :=
        (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hww).symm
      exact heq ▸ mem_connectedComponentIn hzc
    have hcover : (range α)ᶜ ⊆ W ∪ V₂ := by
      intro z hz
      by_cases hzΓ : z ∈ Γ
      · exact Or.inr (Or.inr (hmiss z hzΓ hz))
      · by_cases hzw : z ∈ W
        · exact Or.inl hzw
        · exact Or.inr (Or.inl ⟨hzΓ, hzw⟩)
    have hdisj_WV : (range α)ᶜ ∩ (W ∩ V₂) = ∅ := by
      ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ hzw hz2
      rcases hz2 with ⟨_, hnw⟩ | hzb
      · exact hnw hzw
      · exact Set.disjoint_left.mp hdisj_ball hzb hzw
    have hne1 : ((range α)ᶜ ∩ W).Nonempty :=
      ⟨w₀, fun h => hw₀ (by rcases h with ⟨t, ht⟩; exact ⟨_, ht⟩), hw₀W⟩
    have hne2 : ((range α)ᶜ ∩ V₂).Nonempty :=
      ⟨γ s₀, hs0_not, Or.inr (Metric.mem_ball_self hε)⟩
    obtain ⟨z, hz1, hz2⟩ := hAc_conn.isPreconnected W V₂ hWopen hV₂_open hcover hne1 hne2
    have hmem : z ∈ (range α)ᶜ ∩ (W ∩ V₂) := ⟨hz1, hz2⟩
    rw [hdisj_WV] at hmem; exact hmem
  exact Set.Subset.antisymm hfront_sub hΓ_sub_front

private lemma compl_component_isConnected {γ : Circle → ℂ} (hγ : Topology.IsEmbedding γ)
    {w₀ : ℂ} (_hw₀ : w₀ ∉ range γ) :
    IsConnected (connectedComponentIn (range γ)ᶜ w₀)ᶜ := by
  classical
  let Γ : Set ℂ := range γ
  let W : Set ℂ := connectedComponentIn Γᶜ w₀
  have hΓ_conn : IsConnected Γ := isConnected_range hγ.continuous
  have hΓ_sub : Γ ⊆ Wᶜ := fun z hz hzw => connectedComponentIn_subset Γᶜ w₀ hzw hz
  refine ⟨⟨γ 1, hΓ_sub (mem_range_self 1)⟩, ?_⟩
  have hdecom : Wᶜ = ⋃ z : {z : ℂ // z ∈ Wᶜ}, (Γ ∪ if hz : z.1 ∈ Γ then ∅ else connectedComponentIn Γᶜ z.1) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      refine ⟨⟨x, hx⟩, ?_⟩
      by_cases hxΓ : x ∈ Γ
      · exact Or.inl hxΓ
      · rw [dif_neg hxΓ]; exact Or.inr (mem_connectedComponentIn hxΓ)
    · rintro ⟨⟨z, hz⟩, hx⟩
      rcases hx with hxΓ | hxC
      · exact hΓ_sub hxΓ
      · by_cases hzΓ : z ∈ Γ
        · rw [dif_pos hzΓ] at hxC; exact hxC.elim
        · rw [dif_neg hzΓ] at hxC
          intro hxW
          have heq : connectedComponentIn Γᶜ z = W :=
            (connectedComponentIn_eq hxC).trans (connectedComponentIn_eq hxW).symm
          exact hz (heq ▸ mem_connectedComponentIn hzΓ)
  rw [hdecom]
  apply isPreconnected_iUnion ⟨γ 1, mem_iInter.mpr fun _ => Or.inl (mem_range_self 1)⟩
  intro ⟨z, hz⟩
  by_cases hzΓ : z ∈ Γ
  · rw [dif_pos hzΓ, union_empty]; exact hΓ_conn.isPreconnected
  · rw [dif_neg hzΓ]
    have hVz_conn : IsConnected (connectedComponentIn Γᶜ z) :=
      isConnected_connectedComponentIn_iff.mpr hzΓ
    have hVz_fr : frontier (connectedComponentIn Γᶜ z) = Γ := frontier_component_eq hγ hzΓ
    have hcl_conn : IsPreconnected (closure (connectedComponentIn Γᶜ z)) :=
      hVz_conn.isPreconnected.closure
    have hsub1 : Γ ⊆ closure (connectedComponentIn Γᶜ z) := by
      intro x hx
      rw [← hVz_fr] at hx
      exact frontier_subset_closure hx
    have hcl_eq : Γ ∪ connectedComponentIn Γᶜ z = closure (connectedComponentIn Γᶜ z) := by
      apply Subset.antisymm (union_subset hsub1 subset_closure)
      intro x hx
      by_cases hxV : x ∈ connectedComponentIn Γᶜ z
      · exact Or.inr hxV
      · left
        rw [← hVz_fr]
        exact ⟨hx, fun hi => hxV (interior_subset hi)⟩
    rw [hcl_eq]
    exact hcl_conn

/-! ## Section 4: Path exponential differences and nonemptiness of the Jordan interior -/

private def HasDiff (f : ℝ → ℂ) (Δ : ℂ) : Prop :=
  ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (g t) = f t) ∧
    g 1 - g 0 = Δ

private lemma hasDiff_exists {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) : ∃ Δ : ℂ, HasDiff f Δ := by
  obtain ⟨g, hgc, hge⟩ := exists_exp_lift_Icc hf hne
  exact ⟨g 1 - g 0, g, hgc, hge, rfl⟩

private lemma hasDiff_unique {f : ℝ → ℂ} {Δ₁ Δ₂ : ℂ}
    (h1 : HasDiff f Δ₁) (h2 : HasDiff f Δ₂) : Δ₁ = Δ₂ := by
  obtain ⟨g₁, hg1c, hg1e, hg1d⟩ := h1
  obtain ⟨g₂, hg2c, hg2e, hg2d⟩ := h2
  obtain ⟨c, hc⟩ := exp_eq_const_mul_two_pi_I (isConnected_Icc zero_le_one) hg1c hg2c
    (fun t ht => (hg1e t ht).trans (hg2e t ht).symm)
  have h0 := hc 0 (left_mem_Icc.mpr zero_le_one)
  have h1' := hc 1 (right_mem_Icc.mpr zero_le_one)
  linear_combination -hg1d + hg2d + h1' - h0

private lemma hasDiff_rev {f : ℝ → ℂ} {Δ : ℂ} (h : HasDiff f Δ) :
    HasDiff (fun t => f (1 - t)) (-Δ) := by
  obtain ⟨g, hgc, hge, hgd⟩ := h
  refine ⟨fun t => g (1 - t), ?_, ?_, ?_⟩
  · exact hgc.comp (continuousOn_const.sub continuousOn_id)
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  · intro t ht
    exact hge (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · norm_num; linear_combination -hgd

private lemma hasDiff_mul_const {f : ℝ → ℂ} {Δ c : ℂ} (hc : c ≠ 0) (h : HasDiff f Δ) :
    HasDiff (fun t => c * f t) Δ := by
  obtain ⟨g, hgc, hge, hgd⟩ := h
  refine ⟨fun t => Complex.log c + g t, continuousOn_const.add hgc, fun t ht => ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log hc, hge t ht]
  · linear_combination hgd

private lemma hasDiff_of_re_pos {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hre : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (f t).re) :
    HasDiff f (Complex.log (f 1) - Complex.log (f 0)) := by
  refine ⟨fun t => Complex.log (f t), ?_, ?_, rfl⟩
  · intro t ht
    exact (continuousAt_clog (Or.inl (hre t ht))).comp_continuousWithinAt (hf t ht)
  · intro t ht
    have hne : f t ≠ 0 := fun h0 => by
      have := hre t ht; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
    exact Complex.exp_log hne

private lemma hasDiff_concat {f₁ f₂ : ℝ → ℂ} {Δ₁ Δ₂ : ℂ}
    (h1 : HasDiff f₁ Δ₁) (h2 : HasDiff f₂ Δ₂) (hjoin : f₂ 0 = f₁ 1) :
    HasDiff (fun t => if t ≤ (1 : ℝ) / 2 then f₁ (2 * t) else f₂ (2 * t - 1)) (Δ₁ + Δ₂) := by
  obtain ⟨g₁, hg1c, hg1e, hg1d⟩ := h1
  obtain ⟨g₂, hg2c, hg2e, hg2d⟩ := h2
  have hexp0 : Complex.exp (g₁ 1) = Complex.exp (g₂ 0) := by
    rw [hg1e 1 (right_mem_Icc.mpr zero_le_one), hg2e 0 (left_mem_Icc.mpr zero_le_one), hjoin]
  obtain ⟨c, hc⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp0
  let g₂' : ℝ → ℂ := fun t => g₂ t + c * (2 * Real.pi * Complex.I)
  have hg2'0 : g₂' 0 = g₁ 1 := by dsimp only [g₂']; linear_combination -hc
  let g : ℝ → ℂ := fun t => if t ≤ (1 : ℝ) / 2 then g₁ (2 * t) else g₂' (2 * t - 1)
  have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
    ext t; simp only [mem_Icc, mem_union]; constructor
    · intro ht; by_cases h : t ≤ 1 / 2; exact Or.inl ⟨ht.1, h⟩; exact Or.inr ⟨le_of_not_ge h, ht.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  have hgc1 : ContinuousOn g (Icc 0 (1 / 2)) := by
    have heq : EqOn g (fun t => g₁ (2 * t)) (Icc 0 (1 / 2)) := fun t ht => by
      dsimp only [g]; rw [if_pos ht.2]
    refine (hg1c.comp (by fun_prop : ContinuousOn (fun t : ℝ => 2 * t) _) ?_).congr heq
    intro t ht; simp only [mem_Icc] at ht ⊢; constructor <;> linarith
  have hgc2 : ContinuousOn g (Icc (1 / 2) 1) := by
    have heq : EqOn g (fun t => g₂' (2 * t - 1)) (Icc (1 / 2) 1) := by
      intro t ht; dsimp only [g]
      by_cases hle : t ≤ 1 / 2
      · have ht2 : t = 1 / 2 := le_antisymm hle ht.1
        rw [if_pos hle, ht2]; norm_num [hg2'0]
      · rw [if_neg hle]
    refine ((hg2c.add continuousOn_const).comp
      (by fun_prop : ContinuousOn (fun t : ℝ => 2 * t - 1) _) ?_).congr heq
    intro t ht; simp only [mem_Icc] at ht ⊢; constructor <;> linarith
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [hunion]; exact hgc1.union_of_isClosed hgc2 isClosed_Icc isClosed_Icc
  · intro t ht; dsimp only [g]; split_ifs with hle
    · exact hg1e (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · dsimp only [g₂']; rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      exact hg2e (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  · have hg0 : g 0 = g₁ 0 := by dsimp only [g]; rw [if_pos (by norm_num)]; norm_num
    have hg1 : g 1 = g₂' 1 := by dsimp only [g]; rw [if_neg (by norm_num)]; norm_num
    rw [hg0, hg1]; dsimp only [g₂']; linear_combination hg1d + hg2d - hc

private lemma hasDiff_seg_of_re_pos {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    HasDiff (fun t => ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q) (Complex.log q - Complex.log p) := by
  have h := hasDiff_of_re_pos (f := fun t => ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q)
    (by fun_prop) (fun t ht => by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      by_cases ht0 : t = 0
      · subst ht0; linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        linarith [mul_nonneg (sub_nonneg.mpr ht.2) hp.le, mul_pos ht_pos hq])
  simpa using h

private lemma log_sub_log_mul_neg_I {a : ℂ} (hre : 0 < a.re) (him : 0 < a.im) :
    Complex.log a - Complex.log (-Complex.I * a) = (Real.pi / 2 : ℝ) * Complex.I := by
  have ha : a ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hb : -Complex.I * a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ha
  have hbre : 0 < (-Complex.I * a).re := by simp [him]
  have hexp : Complex.exp (Complex.log a - Complex.log (-Complex.I * a)) =
      Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) := by
    rw [Complex.exp_sub, Complex.exp_log ha, Complex.exp_log hb]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
    field_simp [ha, Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him_eq : Complex.arg a - Complex.arg (-Complex.I * a) =
      Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
    have h1 := congrArg Complex.im hk
    simp only [Complex.sub_im, Complex.log_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, zero_mul, add_zero, Complex.intCast_re,
      Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at h1
    linarith
  have ha_arg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hb_arg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hbre)
  have hka : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
    rw [abs_lt] at ha_arg hb_arg ⊢
    constructor <;> linarith [Real.pi_pos]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hka
  have hk_abs : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    rcases abs_lt.mp hk_abs with ⟨h1, h2⟩
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  exact hk

private lemma hasDiff_rect_sum {z : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < z.re) (hx₂ : z.re < x₂) (hy₁ : y₁ < z.im) (hy₂ : z.im < y₂) :
    let BR : ℂ := ⟨x₂, y₁⟩
    let TR : ℂ := ⟨x₂, y₂⟩
    let TL : ℂ := ⟨x₁, y₂⟩
    let BL : ℂ := ⟨x₁, y₁⟩
    ∃ ΔR ΔT ΔL ΔB : ℂ,
      HasDiff (fun t => ((1 - t : ℝ) : ℂ) * BR + (t : ℂ) * TR - z) ΔR ∧
      HasDiff (fun t => ((1 - t : ℝ) : ℂ) * TR + (t : ℂ) * TL - z) ΔT ∧
      HasDiff (fun t => ((1 - t : ℝ) : ℂ) * TL + (t : ℂ) * BL - z) ΔL ∧
      HasDiff (fun t => ((1 - t : ℝ) : ℂ) * BL + (t : ℂ) * BR - z) ΔB ∧
      ΔR + ΔT + ΔL + ΔB = 2 * Real.pi * Complex.I := by
  intro BR TR TL BL
  let u : ℂ := TR - z
  let v : ℂ := TL - z
  let w : ℂ := BL - z
  let q : ℂ := BR - z
  have hu_re : 0 < u.re := by dsimp [u, TR]; linarith
  have hu_im : 0 < u.im := by dsimp [u, TR]; linarith
  have hv_re : v.re < 0 := by dsimp [v, TL]; linarith
  have hv_im : 0 < v.im := by dsimp [v, TL]; linarith
  have hw_re : w.re < 0 := by dsimp [w, BL]; linarith
  have hw_im : w.im < 0 := by dsimp [w, BL]; linarith
  have hq_re : 0 < q.re := by dsimp [q, BR]; linarith
  have hq_im : q.im < 0 := by dsimp [q, BR]; linarith
  have hseg_sub : ∀ (p₁ p₂ : ℂ) (t : ℝ),
      ((1 - t : ℝ) : ℂ) * p₁ + (t : ℂ) * p₂ - z =
      ((1 - t : ℝ) : ℂ) * (p₁ - z) + (t : ℂ) * (p₂ - z) := fun p₁ p₂ t => by
    push_cast; ring
  have hR : HasDiff (fun t => ((1 - t : ℝ) : ℂ) * BR + (t : ℂ) * TR - z)
      (Complex.log u - Complex.log q) := by
    simp_rw [hseg_sub]; exact hasDiff_seg_of_re_pos hq_re hu_re
  have hT : HasDiff (fun t => ((1 - t : ℝ) : ℂ) * TR + (t : ℂ) * TL - z)
      (Complex.log (-Complex.I * v) - Complex.log (-Complex.I * u)) := by
    have h0 := hasDiff_seg_of_re_pos (p := -Complex.I * u) (q := -Complex.I * v)
      (by simp [hu_im]) (by simp [hv_im])
    have h1 := hasDiff_mul_const Complex.I_ne_zero h0
    have heq : (fun t : ℝ => Complex.I * (((1 - t : ℝ) : ℂ) * (-Complex.I * u) + (t : ℂ) * (-Complex.I * v))) =
        (fun t => ((1 - t : ℝ) : ℂ) * TR + (t : ℂ) * TL - z) := by
      ext t; rw [hseg_sub]; dsimp only [u, v]
      have hII : Complex.I * -Complex.I = 1 := by ring_nf; simp [Complex.I_sq]
      linear_combination (((1 - t : ℝ) : ℂ) * (TR - z) + (t : ℂ) * (TL - z)) * hII
    rwa [heq] at h1
  have hL : HasDiff (fun t => ((1 - t : ℝ) : ℂ) * TL + (t : ℂ) * BL - z)
      (Complex.log (-w) - Complex.log (-v)) := by
    have h0 := hasDiff_seg_of_re_pos (p := -v) (q := -w) (by simp [hv_re]) (by simp [hw_re])
    have h1 := hasDiff_mul_const (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0) h0
    have heq : (fun t : ℝ => (-1 : ℂ) * (((1 - t : ℝ) : ℂ) * (-v) + (t : ℂ) * (-w))) =
        (fun t => ((1 - t : ℝ) : ℂ) * TL + (t : ℂ) * BL - z) := by
      ext t; rw [hseg_sub]; dsimp only [v, w]; ring
    rwa [heq] at h1
  have hB : HasDiff (fun t => ((1 - t : ℝ) : ℂ) * BL + (t : ℂ) * BR - z)
      (Complex.log (Complex.I * q) - Complex.log (Complex.I * w)) := by
    have h0 := hasDiff_seg_of_re_pos (p := Complex.I * w) (q := Complex.I * q)
      (by simp [hw_im]) (by simp [hq_im])
    have h1 := hasDiff_mul_const (neg_ne_zero.mpr Complex.I_ne_zero) h0
    have heq : (fun t : ℝ => (-Complex.I) * (((1 - t : ℝ) : ℂ) * (Complex.I * w) + (t : ℂ) * (Complex.I * q))) =
        (fun t => ((1 - t : ℝ) : ℂ) * BL + (t : ℂ) * BR - z) := by
      ext t; rw [hseg_sub]; dsimp only [w, q]
      have hII : (-Complex.I) * Complex.I = 1 := by ring_nf; simp [Complex.I_sq]
      linear_combination (((1 - t : ℝ) : ℂ) * (BL - z) + (t : ℂ) * (BR - z)) * hII
    rwa [heq] at h1
  refine ⟨_, _, _, _, hR, hT, hL, hB, ?_⟩
  have hc1 := log_sub_log_mul_neg_I hu_re hu_im
  have hc2 : Complex.log (-Complex.I * v) - Complex.log (-v) = (Real.pi / 2 : ℝ) * Complex.I := by
    have h := log_sub_log_mul_neg_I (a := -Complex.I * v) (by simp [hv_im]) (by simp [hv_re])
    have heq : -Complex.I * (-Complex.I * v) = -v := by
      calc -Complex.I * (-Complex.I * v) = (Complex.I * Complex.I) * v := by ring
        _ = (-1) * v := by rw [Complex.I_mul_I]
        _ = -v := by ring
    rwa [heq] at h
  have hc3 : Complex.log (-w) - Complex.log (Complex.I * w) = (Real.pi / 2 : ℝ) * Complex.I := by
    have h := log_sub_log_mul_neg_I (a := -w) (by simp [hw_re]) (by simp [hw_im])
    have heq : -Complex.I * (-w) = Complex.I * w := by ring
    rwa [heq] at h
  have hc4 : Complex.log (Complex.I * q) - Complex.log q = (Real.pi / 2 : ℝ) * Complex.I := by
    have h := log_sub_log_mul_neg_I (a := Complex.I * q) (by simp [hq_im]) (by simp [hq_re])
    have heq : -Complex.I * (Complex.I * q) = q := by
      calc -Complex.I * (Complex.I * q) = -(Complex.I * Complex.I) * q := by ring
        _ = -(-1) * q := by rw [Complex.I_mul_I]
        _ = q := by ring
    rwa [heq] at h
  push_cast at hc1 hc2 hc3 hc4
  linear_combination hc1 + hc2 + hc3 + hc4

private def pseg (p q : ℂ) (t : ℝ) : ℂ := ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q

private noncomputable def pconcat (f₁ f₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ (1 : ℝ) / 2 then f₁ (2 * t) else f₂ (2 * t - 1)

private lemma pseg_cont (p q : ℂ) : ContinuousOn (pseg p q) (Icc 0 1) := by
  show ContinuousOn (fun t : ℝ => ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q) (Icc 0 1)
  fun_prop

private lemma pseg_rev (p q : ℂ) : (fun t => pseg p q (1 - t)) = pseg q p := by
  ext t; dsimp only [pseg]; push_cast; ring

private lemma pseg_re_mem (p q : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    min p.re q.re ≤ (pseg p q t).re ∧ (pseg p q t).re ≤ max p.re q.re := by
  dsimp only [pseg]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  constructor <;> nlinarith [ht.1, ht.2, min_le_left p.re q.re, min_le_right p.re q.re,
    le_max_left p.re q.re, le_max_right p.re q.re]

private lemma pseg_im_mem (p q : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    min p.im q.im ≤ (pseg p q t).im ∧ (pseg p q t).im ≤ max p.im q.im := by
  dsimp only [pseg]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  constructor <;> nlinarith [ht.1, ht.2, min_le_left p.im q.im, min_le_right p.im q.im,
    le_max_left p.im q.im, le_max_right p.im q.im]

private lemma pconcat_cont {f₁ f₂ : ℝ → ℂ} (h1 : ContinuousOn f₁ (Icc 0 1))
    (h2 : ContinuousOn f₂ (Icc 0 1)) (hj : f₂ 0 = f₁ 1) :
    ContinuousOn (pconcat f₁ f₂) (Icc 0 1) := by
  have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
    ext t; simp only [mem_Icc, mem_union]; constructor
    · intro ht; by_cases h : t ≤ 1 / 2; exact Or.inl ⟨ht.1, h⟩; exact Or.inr ⟨le_of_not_ge h, ht.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hunion]
  have hc1 : ContinuousOn (pconcat f₁ f₂) (Icc 0 (1 / 2)) :=
    (h1.comp (by fun_prop : ContinuousOn (fun t : ℝ => 2 * t) _)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).congr
      fun t ht => by change pconcat f₁ f₂ t = f₁ (2 * t); dsimp only [pconcat]; rw [if_pos ht.2]
  have hc2 : ContinuousOn (pconcat f₁ f₂) (Icc (1 / 2) 1) :=
    (h2.comp (by fun_prop : ContinuousOn (fun t : ℝ => 2 * t - 1) _)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).congr fun t ht => by
      change pconcat f₁ f₂ t = f₂ (2 * t - 1)
      dsimp only [pconcat]
      by_cases hle : t ≤ 1 / 2
      · have ht2 : t = 1 / 2 := le_antisymm hle ht.1
        rw [if_pos hle, ht2]; norm_num [hj]
      · rw [if_neg hle]
  exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc

private lemma pconcat_mem {f₁ f₂ : ℝ → ℂ} {P : ℂ → Prop}
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, P (f₁ t)) (h2 : ∀ t ∈ Icc (0 : ℝ) 1, P (f₂ t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, P (pconcat f₁ f₂ t) := by
  intro t ht
  dsimp only [pconcat]; split_ifs with hle
  · exact h1 (2 * t) ⟨by linarith [ht.1], by linarith⟩
  · exact h2 (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩

private lemma hasDiff_pconcat {f₁ f₂ : ℝ → ℂ} {Δ₁ Δ₂ : ℂ}
    (h1 : HasDiff f₁ Δ₁) (h2 : HasDiff f₂ Δ₂) (hjoin : f₂ 0 = f₁ 1) :
    HasDiff (pconcat f₁ f₂) (Δ₁ + Δ₂) :=
  hasDiff_concat h1 h2 hjoin

private lemma pconcat_sub (f₁ f₂ : ℝ → ℂ) (z : ℂ) :
    (fun t => pconcat f₁ f₂ t - z) = pconcat (fun t => f₁ t - z) (fun t => f₂ t - z) := by
  ext t; dsimp only [pconcat]; split_ifs <;> rfl

private noncomputable def boxCapTop (a b : ℂ) (R : ℝ) : ℝ → ℂ :=
  let pR : ℂ := ⟨b.re + 1, b.im⟩
  let pL : ℂ := ⟨a.re - 1, a.im⟩
  let TR : ℂ := ⟨b.re + 1, R⟩
  let TL : ℂ := ⟨a.re - 1, R⟩
  pconcat (pconcat (pseg b pR) (pseg pR TR))
    (pconcat (pseg TR TL) (pconcat (pseg TL pL) (pseg pL a)))

private noncomputable def boxCapBot (a b : ℂ) (R : ℝ) : ℝ → ℂ :=
  let pR : ℂ := ⟨b.re + 1, b.im⟩
  let pL : ℂ := ⟨a.re - 1, a.im⟩
  let BL : ℂ := ⟨a.re - 1, -R⟩
  let BR : ℂ := ⟨b.re + 1, -R⟩
  pconcat (pconcat (pseg a pL) (pseg pL BL))
    (pconcat (pseg BL BR) (pconcat (pseg BR pR) (pseg pR b)))

private lemma boxCapTop_cont (a b : ℂ) (R : ℝ) : ContinuousOn (boxCapTop a b R) (Icc 0 1) := by
  dsimp only [boxCapTop]
  apply pconcat_cont
  · exact pconcat_cont (pseg_cont _ _) (pseg_cont _ _) (by norm_num [pseg])
  · exact pconcat_cont (pseg_cont _ _) (pconcat_cont (pseg_cont _ _) (pseg_cont _ _) (by norm_num [pseg]))
      (by norm_num [pconcat, pseg])
  · norm_num [pconcat, pseg]

private lemma boxCapBot_cont (a b : ℂ) (R : ℝ) : ContinuousOn (boxCapBot a b R) (Icc 0 1) := by
  dsimp only [boxCapBot]
  apply pconcat_cont
  · exact pconcat_cont (pseg_cont _ _) (pseg_cont _ _) (by norm_num [pseg])
  · exact pconcat_cont (pseg_cont _ _) (pconcat_cont (pseg_cont _ _) (pseg_cont _ _) (by norm_num [pseg]))
      (by norm_num [pconcat, pseg])
  · norm_num [pconcat, pseg]

private lemma boxCapTop_0 (a b : ℂ) (R : ℝ) : boxCapTop a b R 0 = b := by
  norm_num [boxCapTop, pconcat, pseg]

private lemma boxCapTop_1 (a b : ℂ) (R : ℝ) : boxCapTop a b R 1 = a := by
  norm_num [boxCapTop, pconcat, pseg]

private lemma boxCapBot_0 (a b : ℂ) (R : ℝ) : boxCapBot a b R 0 = a := by
  norm_num [boxCapBot, pconcat, pseg]

private lemma boxCapBot_1 (a b : ℂ) (R : ℝ) : boxCapBot a b R 1 = b := by
  norm_num [boxCapBot, pconcat, pseg]

private lemma boxCapTop_notBox {a b : ℂ} {R : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ¬ (a.re < (boxCapTop a b R t).re ∧ (boxCapTop a b R t).re < b.re ∧
       -R < (boxCapTop a b R t).im ∧ (boxCapTop a b R t).im < R) := by
  let P : ℂ → Prop := fun x => ¬ (a.re < x.re ∧ x.re < b.re ∧ -R < x.im ∧ x.im < R)
  suffices h : ∀ t ∈ Icc (0 : ℝ) 1, P (boxCapTop a b R t) from h t ht
  dsimp only [boxCapTop]
  apply pconcat_mem (P := P)
  · apply pconcat_mem (P := P)
    · intro t ht hmem
      have h1 := (pseg_re_mem b ⟨b.re + 1, b.im⟩ ht).1
      have h2 : b.re ≤ (pseg b ⟨b.re + 1, b.im⟩ t).re :=
        le_trans (le_min le_rfl (by simp)) h1
      linarith [hmem.2.1]
    · intro t ht hmem
      have h1 := (pseg_re_mem ⟨b.re + 1, b.im⟩ ⟨b.re + 1, R⟩ ht).1
      have h2 : b.re + 1 ≤ (pseg ⟨b.re + 1, b.im⟩ ⟨b.re + 1, R⟩ t).re :=
        le_trans (le_min le_rfl le_rfl) h1
      linarith [hmem.2.1]
  · apply pconcat_mem (P := P)
    · intro t ht hmem
      have h1 := (pseg_im_mem ⟨b.re + 1, R⟩ ⟨a.re - 1, R⟩ ht).1
      have h2 : R ≤ (pseg ⟨b.re + 1, R⟩ ⟨a.re - 1, R⟩ t).im :=
        le_trans (le_min le_rfl le_rfl) h1
      linarith [hmem.2.2.2]
    · apply pconcat_mem (P := P)
      · intro t ht hmem
        have h1 := (pseg_re_mem ⟨a.re - 1, R⟩ ⟨a.re - 1, a.im⟩ ht).2
        have h2 : (pseg ⟨a.re - 1, R⟩ ⟨a.re - 1, a.im⟩ t).re ≤ a.re - 1 :=
          le_trans h1 (max_le le_rfl le_rfl)
        linarith [hmem.1]
      · intro t ht hmem
        have h1 := (pseg_re_mem ⟨a.re - 1, a.im⟩ a ht).2
        have h2 : (pseg ⟨a.re - 1, a.im⟩ a t).re ≤ a.re :=
          le_trans h1 (max_le (by simp) le_rfl)
        linarith [hmem.1]

private lemma boxCapBot_notBox {a b : ℂ} {R : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ¬ (a.re < (boxCapBot a b R t).re ∧ (boxCapBot a b R t).re < b.re ∧
       -R < (boxCapBot a b R t).im ∧ (boxCapBot a b R t).im < R) := by
  let P : ℂ → Prop := fun x => ¬ (a.re < x.re ∧ x.re < b.re ∧ -R < x.im ∧ x.im < R)
  suffices h : ∀ t ∈ Icc (0 : ℝ) 1, P (boxCapBot a b R t) from h t ht
  dsimp only [boxCapBot]
  apply pconcat_mem (P := P)
  · apply pconcat_mem (P := P)
    · intro t ht hmem
      have h1 := (pseg_re_mem a ⟨a.re - 1, a.im⟩ ht).2
      have h2 : (pseg a ⟨a.re - 1, a.im⟩ t).re ≤ a.re :=
        le_trans h1 (max_le le_rfl (by simp))
      linarith [hmem.1]
    · intro t ht hmem
      have h1 := (pseg_re_mem ⟨a.re - 1, a.im⟩ ⟨a.re - 1, -R⟩ ht).2
      have h2 : (pseg ⟨a.re - 1, a.im⟩ ⟨a.re - 1, -R⟩ t).re ≤ a.re - 1 :=
        le_trans h1 (max_le le_rfl le_rfl)
      linarith [hmem.1]
  · apply pconcat_mem (P := P)
    · intro t ht hmem
      have h1 := (pseg_im_mem ⟨a.re - 1, -R⟩ ⟨b.re + 1, -R⟩ ht).2
      have h2 : (pseg ⟨a.re - 1, -R⟩ ⟨b.re + 1, -R⟩ t).im ≤ -R :=
        le_trans h1 (max_le le_rfl le_rfl)
      linarith [hmem.2.2.1]
    · apply pconcat_mem (P := P)
      · intro t ht hmem
        have h1 := (pseg_re_mem ⟨b.re + 1, -R⟩ ⟨b.re + 1, b.im⟩ ht).1
        have h2 : b.re + 1 ≤ (pseg ⟨b.re + 1, -R⟩ ⟨b.re + 1, b.im⟩ t).re :=
          le_trans (le_min le_rfl le_rfl) h1
        linarith [hmem.2.1]
      · intro t ht hmem
        have h1 := (pseg_re_mem ⟨b.re + 1, b.im⟩ b ht).1
        have h2 : b.re ≤ (pseg ⟨b.re + 1, b.im⟩ b t).re :=
          le_trans (le_min (by simp) le_rfl) h1
        linarith [hmem.2.1]

private lemma boxCaps_diff_sum {a b z : ℂ} {R : ℝ}
    (hz1 : a.re < z.re) (hz2 : z.re < b.re) (hz3 : -R < z.im) (hz4 : z.im < R) :
    ∃ ΔT ΔB : ℂ,
      HasDiff (fun t => boxCapTop a b R t - z) ΔT ∧
      HasDiff (fun t => boxCapBot a b R t - z) ΔB ∧
      ΔT + ΔB = 2 * Real.pi * Complex.I := by
  let x₁ : ℝ := a.re - 1
  let x₂ : ℝ := b.re + 1
  let pR : ℂ := ⟨x₂, b.im⟩
  let pL : ℂ := ⟨x₁, a.im⟩
  let TR : ℂ := ⟨x₂, R⟩
  let TL : ℂ := ⟨x₁, R⟩
  let BL : ℂ := ⟨x₁, -R⟩
  let BR : ℂ := ⟨x₂, -R⟩
  have hne_seg : ∀ p q : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, pseg p q t ≠ z) →
      ∃ Δ, HasDiff (fun t => pseg p q t - z) Δ := fun p q hne =>
    hasDiff_exists ((pseg_cont p q).sub continuousOn_const : ContinuousOn (fun t => pseg p q t - z) _)
      (fun t ht => sub_ne_zero.mpr (hne t ht))
  obtain ⟨Δ_bR, h_bR⟩ := hne_seg b pR (fun t ht heq => by
    have h1 := (pseg_re_mem b pR ht).1
    have h2 : b.re ≤ (pseg b pR t).re := le_trans (le_min le_rfl (by dsimp [pR, x₂]; linarith)) h1
    rw [heq] at h2; linarith)
  have h_Rb : HasDiff (fun t => pseg pR b t - z) (-Δ_bR) := by
    have h := hasDiff_rev h_bR
    have heq : (fun t => pseg b pR (1 - t) - z) = (fun t => pseg pR b t - z) := by
      ext t; rw [congrFun (pseg_rev b pR) t]
    rwa [heq] at h
  obtain ⟨Δ_aL, h_aL⟩ := hne_seg a pL (fun t ht heq => by
    have h1 := (pseg_re_mem a pL ht).2
    have h2 : (pseg a pL t).re ≤ a.re := le_trans h1 (max_le le_rfl (by dsimp [pL, x₁]; linarith))
    rw [heq] at h2; linarith)
  have h_La : HasDiff (fun t => pseg pL a t - z) (-Δ_aL) := by
    have h := hasDiff_rev h_aL
    have heq : (fun t => pseg a pL (1 - t) - z) = (fun t => pseg pL a t - z) := by
      ext t; rw [congrFun (pseg_rev a pL) t]
    rwa [heq] at h
  have hBR_re : 0 < (BR - z).re := by dsimp [BR, x₂]; linarith
  have hpR_re : 0 < (pR - z).re := by dsimp [pR, x₂]; linarith
  have hTR_re : 0 < (TR - z).re := by dsimp [TR, x₂]; linarith
  have hTL_re : (TL - z).re < 0 := by dsimp [TL, x₁]; linarith
  have hpL_re : (pL - z).re < 0 := by dsimp [pL, x₁]; linarith
  have hBL_re : (BL - z).re < 0 := by dsimp [BL, x₁]; linarith
  have hseg_sub : ∀ (p₁ p₂ : ℂ) (t : ℝ),
      pseg p₁ p₂ t - z = ((1 - t : ℝ) : ℂ) * (p₁ - z) + (t : ℂ) * (p₂ - z) := fun p₁ p₂ t => by
    dsimp only [pseg]; push_cast; ring
  have h_R1 : HasDiff (fun t => pseg BR pR t - z) (Complex.log (pR - z) - Complex.log (BR - z)) := by
    simp_rw [hseg_sub]; exact hasDiff_seg_of_re_pos hBR_re hpR_re
  have h_R2 : HasDiff (fun t => pseg pR TR t - z) (Complex.log (TR - z) - Complex.log (pR - z)) := by
    simp_rw [hseg_sub]; exact hasDiff_seg_of_re_pos hpR_re hTR_re
  have h_L1 : HasDiff (fun t => pseg TL pL t - z) (Complex.log (-(pL - z)) - Complex.log (-(TL - z))) := by
    have h0 := hasDiff_seg_of_re_pos (p := -(TL - z)) (q := -(pL - z))
      (by rw [Complex.neg_re]; linarith) (by rw [Complex.neg_re]; linarith)
    have h1 := hasDiff_mul_const (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0) h0
    have heq : (fun t : ℝ => (-1 : ℂ) * (((1 - t : ℝ) : ℂ) * -(TL - z) + (t : ℂ) * -(pL - z))) =
        (fun t => pseg TL pL t - z) := by ext t; rw [hseg_sub]; ring
    rwa [heq] at h1
  have h_L2 : HasDiff (fun t => pseg pL BL t - z) (Complex.log (-(BL - z)) - Complex.log (-(pL - z))) := by
    have h0 := hasDiff_seg_of_re_pos (p := -(pL - z)) (q := -(BL - z))
      (by rw [Complex.neg_re]; linarith) (by rw [Complex.neg_re]; linarith)
    have h1 := hasDiff_mul_const (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0) h0
    have heq : (fun t : ℝ => (-1 : ℂ) * (((1 - t : ℝ) : ℂ) * -(pL - z) + (t : ℂ) * -(BL - z))) =
        (fun t => pseg pL BL t - z) := by ext t; rw [hseg_sub]; ring
    rwa [heq] at h1
  obtain ⟨ΔR, ΔT, ΔL, ΔB, hR, hT, hL, hB, hrect⟩ :=
    hasDiff_rect_sum (x₁ := x₁) (x₂ := x₂) (y₁ := -R) (y₂ := R)
      (by dsimp [x₁]; linarith) (by dsimp [x₂]; linarith) hz3 hz4
  have hR_eq : ΔR = Complex.log (TR - z) - Complex.log (BR - z) := by
    apply hasDiff_unique hR
    have h0 := hasDiff_seg_of_re_pos hBR_re hTR_re
    have heq : (fun t : ℝ => ((1 - t : ℝ) : ℂ) * (BR - z) + (t : ℂ) * (TR - z)) =
        (fun t => ((1 - t : ℝ) : ℂ) * BR + (t : ℂ) * TR - z) := by ext t; push_cast; ring
    rwa [heq] at h0
  have hL_eq : ΔL = Complex.log (-(BL - z)) - Complex.log (-(TL - z)) := by
    apply hasDiff_unique hL
    have h0 := hasDiff_seg_of_re_pos (p := -(TL - z)) (q := -(BL - z))
      (by rw [Complex.neg_re]; linarith) (by rw [Complex.neg_re]; linarith)
    have h1 := hasDiff_mul_const (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0) h0
    have heq : (fun t : ℝ => (-1 : ℂ) * (((1 - t : ℝ) : ℂ) * -(TL - z) + (t : ℂ) * -(BL - z))) =
        (fun t => ((1 - t : ℝ) : ℂ) * TL + (t : ℂ) * BL - z) := by ext t; push_cast; ring
    rwa [heq] at h1
  have hT' : HasDiff (fun t => pseg TR TL t - z) ΔT := hT
  have hB' : HasDiff (fun t => pseg BL BR t - z) ΔB := hB
  have h_top1 := hasDiff_pconcat h_bR h_R2 (by norm_num [pseg])
  have h_top2b := hasDiff_pconcat h_L1 h_La (by norm_num [pseg])
  have h_top2 := hasDiff_pconcat hT' h_top2b (by norm_num [pconcat, pseg])
  have h_top := hasDiff_pconcat h_top1 h_top2 (by norm_num [pconcat, pseg])
  have h_bot1 := hasDiff_pconcat h_aL h_L2 (by norm_num [pseg])
  have h_bot2b := hasDiff_pconcat h_R1 h_Rb (by norm_num [pseg])
  have h_bot2 := hasDiff_pconcat hB' h_bot2b (by norm_num [pconcat, pseg])
  have h_bot := hasDiff_pconcat h_bot1 h_bot2 (by norm_num [pconcat, pseg])
  let ΔT_val : ℂ := (Δ_bR + (Complex.log (TR - z) - Complex.log (pR - z))) +
    (ΔT + ((Complex.log (-(pL - z)) - Complex.log (-(TL - z))) + -Δ_aL))
  let ΔB_val : ℂ := (Δ_aL + (Complex.log (-(BL - z)) - Complex.log (-(pL - z)))) +
    (ΔB + ((Complex.log (pR - z) - Complex.log (BR - z)) + -Δ_bR))
  have h_top' : HasDiff (fun t => boxCapTop a b R t - z) ΔT_val := by
    dsimp only [boxCapTop, ΔT_val]; simp_rw [pconcat_sub]; exact h_top
  have h_bot' : HasDiff (fun t => boxCapBot a b R t - z) ΔB_val := by
    dsimp only [boxCapBot, ΔB_val]; simp_rw [pconcat_sub]; exact h_bot
  exact ⟨ΔT_val, ΔB_val, h_top', h_bot', by dsimp only [ΔT_val, ΔB_val]; linear_combination hrect - hR_eq - hL_eq⟩

private lemma boxCapTop_im_gt {a b : ℂ} {R y₀ : ℝ}
    (ha : y₀ < a.im) (hb : y₀ < b.im) (haR : a.im ≤ R) (hbR : b.im ≤ R) (_hR : y₀ < R) :
    ∀ t ∈ Icc (0 : ℝ) 1, y₀ < (boxCapTop a b R t).im := by
  let P : ℂ → Prop := fun x => y₀ < x.im
  change ∀ t ∈ Icc (0 : ℝ) 1, P (boxCapTop a b R t)
  dsimp only [boxCapTop]
  apply pconcat_mem (P := P)
  · apply pconcat_mem (P := P)
    · intro t ht; have h1 := (pseg_im_mem b ⟨b.re + 1, b.im⟩ ht).1
      have h2 : b.im ≤ (pseg b ⟨b.re + 1, b.im⟩ t).im := le_trans (le_min le_rfl le_rfl) h1
      linarith
    · intro t ht; have h1 := (pseg_im_mem ⟨b.re + 1, b.im⟩ ⟨b.re + 1, R⟩ ht).1
      have h2 : b.im ≤ (pseg ⟨b.re + 1, b.im⟩ ⟨b.re + 1, R⟩ t).im :=
        le_trans (le_min le_rfl hbR) h1
      linarith
  · apply pconcat_mem (P := P)
    · intro t ht; have h1 := (pseg_im_mem ⟨b.re + 1, R⟩ ⟨a.re - 1, R⟩ ht).1
      have h2 : R ≤ (pseg ⟨b.re + 1, R⟩ ⟨a.re - 1, R⟩ t).im := le_trans (le_min le_rfl le_rfl) h1
      linarith
    · apply pconcat_mem (P := P)
      · intro t ht; have h1 := (pseg_im_mem ⟨a.re - 1, R⟩ ⟨a.re - 1, a.im⟩ ht).1
        have h2 : a.im ≤ (pseg ⟨a.re - 1, R⟩ ⟨a.re - 1, a.im⟩ t).im :=
          le_trans (le_min haR le_rfl) h1
        linarith
      · intro t ht; have h1 := (pseg_im_mem ⟨a.re - 1, a.im⟩ a ht).1
        have h2 : a.im ≤ (pseg ⟨a.re - 1, a.im⟩ a t).im := le_trans (le_min le_rfl le_rfl) h1
        linarith

private lemma boxCapBot_im_lt {a b : ℂ} {R y₁ : ℝ}
    (ha : a.im < y₁) (hb : b.im < y₁) (haR : -R ≤ a.im) (hbR : -R ≤ b.im) (_hR : -R < y₁) :
    ∀ t ∈ Icc (0 : ℝ) 1, (boxCapBot a b R t).im < y₁ := by
  let P : ℂ → Prop := fun x => x.im < y₁
  change ∀ t ∈ Icc (0 : ℝ) 1, P (boxCapBot a b R t)
  dsimp only [boxCapBot]
  apply pconcat_mem (P := P)
  · apply pconcat_mem (P := P)
    · intro t ht; have h1 := (pseg_im_mem a ⟨a.re - 1, a.im⟩ ht).2
      have h2 : (pseg a ⟨a.re - 1, a.im⟩ t).im ≤ a.im := le_trans h1 (max_le le_rfl le_rfl)
      linarith
    · intro t ht; have h1 := (pseg_im_mem ⟨a.re - 1, a.im⟩ ⟨a.re - 1, -R⟩ ht).2
      have h2 : (pseg ⟨a.re - 1, a.im⟩ ⟨a.re - 1, -R⟩ t).im ≤ a.im :=
        le_trans h1 (max_le le_rfl haR)
      linarith
  · apply pconcat_mem (P := P)
    · intro t ht; have h1 := (pseg_im_mem ⟨a.re - 1, -R⟩ ⟨b.re + 1, -R⟩ ht).2
      have h2 : (pseg ⟨a.re - 1, -R⟩ ⟨b.re + 1, -R⟩ t).im ≤ -R := le_trans h1 (max_le le_rfl le_rfl)
      linarith
    · apply pconcat_mem (P := P)
      · intro t ht; have h1 := (pseg_im_mem ⟨b.re + 1, -R⟩ ⟨b.re + 1, b.im⟩ ht).2
        have h2 : (pseg ⟨b.re + 1, -R⟩ ⟨b.re + 1, b.im⟩ t).im ≤ b.im :=
          le_trans h1 (max_le hbR le_rfl)
        linarith
      · intro t ht; have h1 := (pseg_im_mem ⟨b.re + 1, b.im⟩ b ht).2
        have h2 : (pseg ⟨b.re + 1, b.im⟩ b t).im ≤ b.im := le_trans h1 (max_le le_rfl le_rfl)
        linarith

private lemma jordan_interior_nonempty_of_re_ne {γ : Circle → ℂ} (hγ : Topology.IsEmbedding γ)
    (hne_re : ∃ s₁ s₂ : Circle, (γ s₁).re ≠ (γ s₂).re) :
    ∃ z ∈ (range γ)ᶜ, Bornology.IsBounded (connectedComponentIn (range γ)ᶜ z) := by
  let Γ : Set ℂ := range γ
  have hΓcomp : IsCompact Γ := isCompact_range hγ.continuous
  have hΓclosed : IsClosed Γ := hΓcomp.isClosed
  obtain ⟨R0, hR0⟩ := hΓcomp.isBounded.subset_ball (0 : ℂ)
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΓball : ∀ z ∈ Γ, ‖z‖ < R := fun z hz =>
    lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hR0 hz) (le_max_left _ _)
  -- Minimum and maximum real parts on Circle
  obtain ⟨sL, _, hsL_min⟩ := isCompact_univ.exists_isMinOn (s := (univ : Set Circle))
    ⟨1, mem_univ 1⟩ (Complex.continuous_re.comp hγ.continuous).continuousOn
  obtain ⟨sR, _, hsR_max⟩ := isCompact_univ.exists_isMaxOn (s := (univ : Set Circle))
    ⟨1, mem_univ 1⟩ (Complex.continuous_re.comp hγ.continuous).continuousOn
  set a : ℂ := γ sL
  set b : ℂ := γ sR
  have hare_le : ∀ z ∈ Γ, a.re ≤ z.re := by
    rintro _ ⟨s, rfl⟩; exact hsL_min (mem_univ s)
  have hbre_ge : ∀ z ∈ Γ, z.re ≤ b.re := by
    rintro _ ⟨s, rfl⟩; exact hsR_max (mem_univ s)
  have hab_re : a.re < b.re := by
    obtain ⟨s₁, s₂, hne⟩ := hne_re
    have h1 : a.re ≤ (γ s₁).re := hsL_min (mem_univ s₁)
    have h2 : (γ s₁).re ≤ b.re := hsR_max (mem_univ s₁)
    have h3 : a.re ≤ (γ s₂).re := hsL_min (mem_univ s₂)
    have h4 : (γ s₂).re ≤ b.re := hsR_max (mem_univ s₂)
    rcases lt_or_gt_of_ne hne with h | h <;> linarith
  have hsLR_ne : sL ≠ sR := fun h => by
    have : a = b := congrArg γ h; rw [this] at hab_re; exact lt_irrefl _ hab_re
  -- Parameterize Circle from θL to θL + 2π with θR strictly in between
  obtain ⟨θL, hθL⟩ := circle_exp_surj sL
  let τ : ℝ := Complex.arg ((sR / sL : Circle) : ℂ)
  let δ : ℝ := if 0 < τ then τ else τ + 2 * Real.pi
  have hτ_ne0 : τ ≠ 0 := by
    intro h0
    have h1 : Circle.exp τ = sR / sL := Circle.exp_arg (sR / sL)
    rw [h0, Circle.exp_zero] at h1
    exact hsLR_ne (div_eq_one.mp h1.symm).symm
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg ((sR / sL : Circle) : ℂ), Real.pi_pos]
  have hδ_lt : δ < 2 * Real.pi := by
    dsimp only [δ]; split_ifs with h
    · linarith [Complex.arg_le_pi ((sR / sL : Circle) : ℂ), Real.pi_pos]
    · have hlt : τ < 0 := lt_of_le_of_ne (not_lt.mp h) hτ_ne0
      linarith [Real.pi_pos]
  have hθR : Circle.exp (θL + δ) = sR := by
    have hτe : Circle.exp τ = sR / sL := Circle.exp_arg (sR / sL)
    have hδe : Circle.exp δ = sR / sL := by
      dsimp only [δ]; split_ifs
      · exact hτe
      · rw [Circle.exp_add, hτe, Circle.exp_two_pi, mul_one]
    rw [Circle.exp_add, hθL, hδe, mul_div_cancel]
  -- Two arcs α₁ (a to b) and α₂ (b to a)
  let α₁ : ℝ → ℂ := fun t => γ (Circle.exp (θL + t * δ))
  let α₂ : ℝ → ℂ := fun t => γ (Circle.exp (θL + δ + t * (2 * Real.pi - δ)))
  have hα₁_cont : Continuous α₁ := hγ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  have hα₂_cont : Continuous α₂ := hγ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  have hα₁_0 : α₁ 0 = a := by dsimp only [α₁]; rw [zero_mul, add_zero, hθL]
  have hα₁_1 : α₁ 1 = b := by dsimp only [α₁]; rw [one_mul, hθR]
  have hα₂_0 : α₂ 0 = b := by dsimp only [α₂]; rw [zero_mul, add_zero, hθR]
  have hα₂_1 : α₂ 1 = a := by
    dsimp only [α₂]
    have heq : θL + δ + 1 * (2 * Real.pi - δ) = θL + 2 * Real.pi := by ring
    rw [heq, Circle.exp_add, Circle.exp_two_pi, mul_one, hθL]
  let A₁ : Set ℂ := α₁ '' Icc 0 1
  let A₂ : Set ℂ := α₂ '' Icc 0 1
  have hA₁_comp : IsCompact A₁ := isCompact_Icc.image hα₁_cont
  have hA₂_comp : IsCompact A₂ := isCompact_Icc.image hα₂_cont
  have hA₁_sub : A₁ ⊆ Γ := by rintro _ ⟨t, _, rfl⟩; exact mem_range_self _
  have hA₂_sub : A₂ ⊆ Γ := by rintro _ ⟨t, _, rfl⟩; exact mem_range_self _
  -- Open rectangle Box = (a.re, b.re) × (-R, R)
  let Box : Set ℂ := {z : ℂ | a.re < z.re ∧ z.re < b.re ∧ -R < z.im ∧ z.im < R}
  have hBox_open : IsOpen Box := by
    have h1 : IsOpen {z : ℂ | a.re < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < b.re} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | -R < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h4 : IsOpen {z : ℂ | z.im < R} := isOpen_lt Complex.continuous_im continuous_const
    have heq : Box = {z : ℂ | a.re < z.re} ∩ ({z : ℂ | z.re < b.re} ∩ ({z : ℂ | -R < z.im} ∩ {z : ℂ | z.im < R})) := by
      ext z; simp [Box]
    rw [heq]; exact h1.inter (h2.inter (h3.inter h4))
  have hBox_conv : Convex ℝ Box := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    have hx1 : a.re < x.re := hx.1
    have hx2 : x.re < b.re := hx.2.1
    have hx3 : -R < x.im := hx.2.2.1
    have hx4 : x.im < R := hx.2.2.2
    have hy1 : a.re < y.re := hy.1
    have hy2 : y.re < b.re := hy.2.1
    have hy3 : -R < y.im := hy.2.2.1
    have hy4 : y.im < R := hy.2.2.2
    have hre_eq : (c₁ • x + c₂ • y).re = c₁ * x.re + c₂ * y.re := by simp [Complex.real_smul]
    have him_eq : (c₁ • x + c₂ • y).im = c₁ * x.im + c₂ * y.im := by simp [Complex.real_smul]
    have hpos : 0 < c₁ ∨ 0 < c₂ := by
      rcases hc₁.eq_or_lt with rfl | h
      · exact Or.inr (by linarith)
      · exact Or.inl h
    have hcomb_gt : ∀ u v m : ℝ, m < u → m < v → m < c₁ * u + c₂ * v := fun u v m hu hv => by
      have hm : c₁ * m + c₂ * m = m := by linear_combination m * hsum
      rcases hpos with h | h
      · have h1 := mul_lt_mul_of_pos_left hu h
        have h2 := mul_le_mul_of_nonneg_left hv.le hc₂
        linarith
      · have h1 := mul_le_mul_of_nonneg_left hu.le hc₁
        have h2 := mul_lt_mul_of_pos_left hv h
        linarith
    have hcomb_lt : ∀ u v M : ℝ, u < M → v < M → c₁ * u + c₂ * v < M := fun u v M hu hv => by
      have hM : c₁ * M + c₂ * M = M := by linear_combination M * hsum
      rcases hpos with h | h
      · have h1 := mul_lt_mul_of_pos_left hu h
        have h2 := mul_le_mul_of_nonneg_left hv.le hc₂
        linarith
      · have h1 := mul_le_mul_of_nonneg_left hu.le hc₁
        have h2 := mul_lt_mul_of_pos_left hv h
        linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre_eq]; exact hcomb_gt x.re y.re a.re hx1 hy1
    · rw [hre_eq]; exact hcomb_lt x.re y.re b.re hx2 hy2
    · rw [him_eq]; exact hcomb_gt x.im y.im (-R) hx3 hy3
    · rw [him_eq]; exact hcomb_lt x.im y.im R hx4 hy4
  have hBox_disj : ∀ z ∈ Box, ¬ (z ∈ A₁ ∧ z ∈ A₂) := by
    intro z hz ⟨⟨t₁, ht₁, h1⟩, ⟨t₂, ht₂, h2⟩⟩
    have hce : Circle.exp (θL + t₁ * δ) = Circle.exp (θL + δ + t₂ * (2 * Real.pi - δ)) :=
      hγ.injective (h1.trans h2.symm)
    have hce' : Complex.exp ((θL + t₁ * δ : ℝ) * Complex.I) =
        Complex.exp ((θL + δ + t₂ * (2 * Real.pi - δ) : ℝ) * Complex.I) := by
      simpa only [Circle.coe_exp] using congrArg Subtype.val hce
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce'
    push_cast at hk
    have hI : ((t₁ * δ - (δ + t₂ * (2 * Real.pi - δ)) : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (2 * Real.pi) * Complex.I := by push_cast; linear_combination hk
    have hre : t₁ * δ - (δ + t₂ * (2 * Real.pi - δ)) = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
    have hhi : t₁ * δ - (δ + t₂ * (2 * Real.pi - δ)) ≤ 0 := by nlinarith [ht₁.2, ht₂.1]
    have hlo : -(2 * Real.pi) ≤ t₁ * δ - (δ + t₂ * (2 * Real.pi - δ)) := by nlinarith [ht₁.1, ht₂.2]
    have hk_le : k ≤ 0 := by
      have : (k : ℝ) ≤ 0 := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hk_ge : -1 ≤ k := by
      have : (-1 : ℝ) ≤ k := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    rcases (show k = 0 ∨ k = -1 by omega) with rfl | rfl
    · rw [Int.cast_zero, zero_mul] at hre
      have ht1_eq : t₁ = 1 := by nlinarith [ht₁.2, ht₂.1]
      rw [ht1_eq, hα₁_1] at h1
      have : z.re = b.re := congrArg Complex.re h1.symm
      linarith [hz.2.1]
    · rw [Int.cast_neg, Int.cast_one] at hre
      have ht1_eq : t₁ = 0 := by nlinarith [ht₁.1, ht₂.2]
      rw [ht1_eq, hα₁_0] at h1
      have : z.re = a.re := congrArg Complex.re h1.symm
      linarith [hz.1]
  -- Unbounded component U of Γᶜ
  let E : Set ℂ := {z : ℂ | R ≤ ‖z‖}
  have hEsub : E ⊆ Γᶜ := fun z hz hmem => not_lt_of_ge hz (hΓball z hmem)
  have hEconn : IsConnected E := (isPathConnected_outer R hRpos).isConnected
  have hRmemE : (R : ℂ) ∈ E := by
    change R ≤ ‖(R : ℂ)‖; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
  let U : Set ℂ := connectedComponentIn Γᶜ (R : ℂ)
  have hEsubU : E ⊆ U := hEconn.isPreconnected.subset_connectedComponentIn hRmemE hEsub
  have hU_bdd_iff : ∀ z ∈ Γᶜ, z ∉ U → Bornology.IsBounded (connectedComponentIn Γᶜ z) := by
    intro z hz hnotU
    apply (Metric.isBounded_ball (x := (0 : ℂ)) (r := R)).subset
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hge
    have hwU : w ∈ U := hEsubU (not_lt.mp hge)
    have heq : connectedComponentIn Γᶜ z = U :=
      (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwU).symm
    exact hnotU (heq ▸ mem_connectedComponentIn hz)
  -- Winding number of Γ_loop around any point of U is 0
  let Γ_loop : ℝ → ℂ := fun t => if t ≤ (1 : ℝ) / 2 then α₁ (2 * t) else α₂ (2 * t - 1)
  have hΓ_loop_cont : ContinuousOn Γ_loop (Icc 0 1) := by
    have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
      ext t; simp only [mem_Icc, mem_union]; constructor
      · intro ht; by_cases h : t ≤ 1 / 2; exact Or.inl ⟨ht.1, h⟩; exact Or.inr ⟨le_of_not_ge h, ht.2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    rw [hunion]
    have hc1 : ContinuousOn Γ_loop (Icc 0 (1 / 2)) :=
      ((hα₁_cont.comp (by fun_prop : Continuous fun t : ℝ => 2 * t)).continuousOn).congr
        fun t ht => by change Γ_loop t = α₁ (2 * t); dsimp only [Γ_loop]; rw [if_pos ht.2]
    have hc2 : ContinuousOn Γ_loop (Icc (1 / 2) 1) :=
      ((hα₂_cont.comp (by fun_prop : Continuous fun t : ℝ => 2 * t - 1)).continuousOn).congr fun t ht => by
        change Γ_loop t = α₂ (2 * t - 1)
        dsimp only [Γ_loop]
        by_cases hle : t ≤ 1 / 2
        · have ht2 : t = 1 / 2 := le_antisymm hle ht.1
          rw [if_pos hle, ht2]; norm_num [hα₁_1, hα₂_0]
        · rw [if_neg hle]
    exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  have hΓ_loop_mem : ∀ t ∈ Icc (0 : ℝ) 1, Γ_loop t ∈ Γ := fun t _ => by
    dsimp only [Γ_loop]; split_ifs <;> exact mem_range_self _
  have hΓ_loop_end : Γ_loop 1 = Γ_loop 0 := by
    dsimp only [Γ_loop]; rw [if_neg (by norm_num), if_pos (by norm_num)]; norm_num [hα₁_0, hα₂_1]
  have hΓ_sub_cont : ∀ z : ℂ, ContinuousOn (fun t => Γ_loop t - z) (Icc 0 1) :=
    fun z => hΓ_loop_cont.sub continuousOn_const
  have hU_wind0 : ∀ z ∈ U, HasWind (fun t => Γ_loop t - z) 0 := by
    have hwindR : HasWind (fun t => Γ_loop t - (R : ℂ)) 0 := by
      apply hasWind_of_close (f₁ := fun _ => -(R : ℂ)) (f₂ := fun t => Γ_loop t - (R : ℂ))
        continuousOn_const (hΓ_sub_cont (R : ℂ))
        (fun _ _ => neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hRpos.ne')) rfl
        (by simp [hΓ_loop_end])
      · intro t ht
        have hsub : Γ_loop t - (R : ℂ) - -(R : ℂ) = Γ_loop t := by ring
        rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
        exact hΓball _ (hΓ_loop_mem t ht)
      · refine ⟨fun _ => Complex.log (-(R : ℂ)), continuousOn_const, fun _ _ =>
          Complex.exp_log (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hRpos.ne')), by simp⟩
    have hUopen : IsOpen U := hΓclosed.isOpen_compl.connectedComponentIn
    have hUsubΓc : U ⊆ Γᶜ := connectedComponentIn_subset Γᶜ (R : ℂ)
    have hloc_wind : ∀ z ∈ U, ∃ ε > 0, ∀ w ∈ Metric.ball z ε, w ∈ U ∧
        ∀ k : ℤ, HasWind (fun t => Γ_loop t - z) k → HasWind (fun t => Γ_loop t - w) k := by
      intro z hz
      obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.isOpen_iff.mp hUopen z hz
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
        (continuous_norm.comp_continuousOn (hΓ_sub_cont z))
      set m : ℝ := ‖Γ_loop t₀ - z‖
      have hm : 0 < m := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hUsubΓc hz (h ▸ hΓ_loop_mem t₀ ht₀))
      refine ⟨min δ₁ m, lt_min hδ₁ hm, fun w hw => ?_⟩
      refine ⟨hballU (Metric.ball_subset_ball (min_le_left _ _) hw), fun k hk => ?_⟩
      apply hasWind_of_close (f₁ := fun t => Γ_loop t - z) (f₂ := fun t => Γ_loop t - w)
        (hΓ_sub_cont z) (hΓ_sub_cont w)
        (fun t ht => sub_ne_zero.mpr fun h => hUsubΓc hz (h ▸ hΓ_loop_mem t ht))
        (by simp [hΓ_loop_end]) (by simp [hΓ_loop_end]) _ hk
      intro t ht
      have hsub : Γ_loop t - w - (Γ_loop t - z) = z - w := by ring
      rw [hsub]
      have hzw : ‖z - w‖ < m := by
        rw [← dist_eq_norm, dist_comm]
        exact (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
      exact hzw.trans_le (hmin ht)
    let W0 : Set ℂ := {z ∈ U | HasWind (fun t => Γ_loop t - z) 0}
    let W1 : Set ℂ := {z ∈ U | ¬ HasWind (fun t => Γ_loop t - z) 0}
    have hW0_open : IsOpen W0 := Metric.isOpen_iff.mpr fun z ⟨hzU, hz0⟩ => by
      obtain ⟨ε, hε, hl⟩ := hloc_wind z hzU
      exact ⟨ε, hε, fun w hw => ⟨(hl w hw).1, (hl w hw).2 0 hz0⟩⟩
    have hW1_open : IsOpen W1 := Metric.isOpen_iff.mpr fun z ⟨hzU, hzn0⟩ => by
      obtain ⟨ε, hε, hl⟩ := hloc_wind z hzU
      obtain ⟨k, hk⟩ := hasWind_exists (hΓ_sub_cont z)
        (fun t ht => sub_ne_zero.mpr fun h => hUsubΓc hzU (h ▸ hΓ_loop_mem t ht))
        (by simp [hΓ_loop_end])
      have hk0 : k ≠ 0 := fun h => hzn0 (h ▸ hk)
      exact ⟨ε, hε, fun w hw => ⟨(hl w hw).1, fun hw0 => hk0 (hasWind_unique ((hl w hw).2 k hk) hw0)⟩⟩
    intro z hz
    by_contra hnot0
    obtain ⟨w, _, hw0, hw1⟩ := isPreconnected_connectedComponentIn W0 W1 hW0_open hW1_open
      (fun x hx => by by_cases h : HasWind (fun t => Γ_loop t - x) 0; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩)
      ⟨(R : ℂ), hEsubU hRmemE, hEsubU hRmemE, hwindR⟩ ⟨z, hz, hz, hnot0⟩
    exact hw1.2 hw0.2
  -- Now prove by contradiction that some z ∈ Box \ Γ does not have HasWind 0 (hence z ∉ U)!
  by_contra hno_bdd
  push Not at hno_bdd
  have hBox_wind0 : ∀ z ∈ Box, z ∉ Γ → HasWind (fun t => Γ_loop t - z) 0 := by
    intro z _ hzΓ
    by_contra hnot0
    have hnotU : z ∉ U := fun hzU => hnot0 (hU_wind0 z hzU)
    exact hno_bdd z hzΓ (hU_bdd_iff z hzΓ hnotU)
  -- Define loops Λ₁ = pconcat α₁ (boxCapTop a b R) and Λ₂ = pconcat α₂ (boxCapBot a b R)
  let Λ₁ : ℝ → ℂ := pconcat α₁ (boxCapTop a b R)
  let Λ₂ : ℝ → ℂ := pconcat α₂ (boxCapBot a b R)
  have hΛ₁_cont : ContinuousOn Λ₁ (Icc 0 1) :=
    pconcat_cont hα₁_cont.continuousOn (boxCapTop_cont a b R) (by rw [boxCapTop_0, hα₁_1])
  have hΛ₂_cont : ContinuousOn Λ₂ (Icc 0 1) :=
    pconcat_cont hα₂_cont.continuousOn (boxCapBot_cont a b R) (by rw [boxCapBot_0, hα₂_1])
  have hΛ₁_end : Λ₁ 1 = Λ₁ 0 := by
    have h1 : Λ₁ 1 = a := by
      dsimp only [Λ₁, pconcat]; rw [if_neg (by norm_num)]; norm_num [boxCapTop_1]
    have h0 : Λ₁ 0 = a := by
      dsimp only [Λ₁, pconcat]; rw [if_pos (by norm_num)]; norm_num [hα₁_0]
    exact h1.trans h0.symm
  have hΛ₂_end : Λ₂ 1 = Λ₂ 0 := by
    have h1 : Λ₂ 1 = b := by
      dsimp only [Λ₂, pconcat]; rw [if_neg (by norm_num)]; norm_num [boxCapBot_1]
    have h0 : Λ₂ 0 = b := by
      dsimp only [Λ₂, pconcat]; rw [if_pos (by norm_num)]; norm_num [hα₂_0]
    exact h1.trans h0.symm
  have hΛ₁_ne : ∀ z ∈ Box, z ∉ A₁ → ∀ t ∈ Icc (0 : ℝ) 1, Λ₁ t - z ≠ 0 := by
    intro z hz hzA1 t ht heq
    have htz : Λ₁ t = z := sub_eq_zero.mp heq
    dsimp only [Λ₁, pconcat] at htz
    split_ifs at htz with hle
    · exact hzA1 ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, htz⟩
    · exact boxCapTop_notBox (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩ (htz ▸ hz)
  have hΛ₂_ne : ∀ z ∈ Box, z ∉ A₂ → ∀ t ∈ Icc (0 : ℝ) 1, Λ₂ t - z ≠ 0 := by
    intro z hz hzA2 t ht heq
    have htz : Λ₂ t = z := sub_eq_zero.mp heq
    dsimp only [Λ₂, pconcat] at htz
    split_ifs at htz with hle
    · exact hzA2 ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, htz⟩
    · exact boxCapBot_notBox (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩ (htz ▸ hz)
  -- On Box \ Γ, wind(Λ₁, z) + wind(Λ₂, z) = 1!
  have hsum_one : ∀ z ∈ Box, z ∉ Γ → ∀ k₁ k₂ : ℤ,
      HasWind (fun t => Λ₁ t - z) k₁ → HasWind (fun t => Λ₂ t - z) k₂ → k₁ + k₂ = 1 := by
    intro z hz hzΓ k₁ k₂ hk₁ hk₂
    have hα₁_sub : ContinuousOn (fun t => α₁ t - z) (Icc 0 1) := hα₁_cont.continuousOn.sub continuousOn_const
    have hα₂_sub : ContinuousOn (fun t => α₂ t - z) (Icc 0 1) := hα₂_cont.continuousOn.sub continuousOn_const
    obtain ⟨Δ₁, hΔ₁⟩ := hasDiff_exists hα₁_sub
      (fun t _ => sub_ne_zero.mpr fun h => hzΓ (h ▸ mem_range_self _))
    obtain ⟨Δ₂, hΔ₂⟩ := hasDiff_exists hα₂_sub
      (fun t _ => sub_ne_zero.mpr fun h => hzΓ (h ▸ mem_range_self _))
    obtain ⟨ΔT, ΔB, hΔT, hΔB, hTB⟩ := boxCaps_diff_sum hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    have hΓd : HasDiff (fun t => Γ_loop t - z) (Δ₁ + Δ₂) := by
      have h := hasDiff_pconcat hΔ₁ hΔ₂ (by rw [hα₁_1, hα₂_0])
      have heq : pconcat (fun t => α₁ t - z) (fun t => α₂ t - z) = (fun t => Γ_loop t - z) := by
        ext t; dsimp only [pconcat, Γ_loop]; split_ifs <;> rfl
      rwa [heq] at h
    have hΓ0 : HasDiff (fun t => Γ_loop t - z) 0 := by
      obtain ⟨g, hgc, hge, hgd⟩ := hBox_wind0 z hz hzΓ
      exact ⟨g, hgc, hge, by simpa using hgd⟩
    have hΔ12 : Δ₁ + Δ₂ = 0 := hasDiff_unique hΓd hΓ0
    have hΛ₁d : HasDiff (fun t => Λ₁ t - z) (Δ₁ + ΔT) := by
      have h := hasDiff_pconcat hΔ₁ hΔT (by rw [boxCapTop_0, hα₁_1])
      rwa [← pconcat_sub] at h
    have hΛ₂d : HasDiff (fun t => Λ₂ t - z) (Δ₂ + ΔB) := by
      have h := hasDiff_pconcat hΔ₂ hΔB (by rw [boxCapBot_0, hα₂_1])
      rwa [← pconcat_sub] at h
    have heq1 : Δ₁ + ΔT = (k₁ : ℂ) * (2 * Real.pi * Complex.I) := hasDiff_unique hΛ₁d hk₁
    have heq2 : Δ₂ + ΔB = (k₂ : ℂ) * (2 * Real.pi * Complex.I) := hasDiff_unique hΛ₂d hk₂
    have htot : ((k₁ + k₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        (1 : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; linear_combination -heq1 - heq2 + hΔ12 + hTB
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact_mod_cast mul_right_cancel₀ h2pi htot
  -- Define F(z) = 0-open vs ≠0-open on Box: glue (z ∉ A₁ ↦ wind(Λ₁, z)) and (z ∉ A₂ ↦ 1 - wind(Λ₂, z))
  let S0 : Set ℂ :=
    {z ∈ Box | (z ∉ A₁ ∧ HasWind (fun t => Λ₁ t - z) 0) ∨
               (z ∉ A₂ ∧ HasWind (fun t => Λ₂ t - z) 1)}
  let S1 : Set ℂ :=
    {z ∈ Box | (z ∉ A₁ ∧ ¬ HasWind (fun t => Λ₁ t - z) 0) ∨
               (z ∉ A₂ ∧ ¬ HasWind (fun t => Λ₂ t - z) 1)}
  have hloc_loop : ∀ (L : ℝ → ℂ) (K : Set ℂ), ContinuousOn L (Icc 0 1) → L 1 = L 0 →
      IsCompact K → (∀ z ∈ Box, z ∉ K → ∀ t ∈ Icc (0 : ℝ) 1, L t - z ≠ 0) →
      ∀ (k : ℤ), IsOpen {z ∈ Box | z ∉ K ∧ HasWind (fun t => L t - z) k} ∧
                 IsOpen {z ∈ Box | z ∉ K ∧ ¬ HasWind (fun t => L t - z) k} := by
    intro L K hLc hLe hKcomp hLne k
    have hLsub : ∀ z : ℂ, ContinuousOn (fun t => L t - z) (Icc 0 1) :=
      fun z => hLc.sub continuousOn_const
    have hBK_open : IsOpen (Box \ K) := hBox_open.sdiff hKcomp.isClosed
    have hloc : ∀ z ∈ Box \ K, ∃ ε > 0, ∀ w ∈ Metric.ball z ε, w ∈ Box \ K ∧
        ∀ j : ℤ, HasWind (fun t => L t - z) j → HasWind (fun t => L t - w) j := by
      intro z hz
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hBK_open z hz
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
        (continuous_norm.comp_continuousOn (hLsub z))
      set m : ℝ := ‖L t₀ - z‖
      have hm : 0 < m := norm_pos_iff.mpr (hLne z hz.1 hz.2 t₀ ht₀)
      refine ⟨min δ₁ m, lt_min hδ₁ hm, fun w hw => ?_⟩
      refine ⟨hball (Metric.ball_subset_ball (min_le_left _ _) hw), fun j hj => ?_⟩
      apply hasWind_of_close (f₁ := fun t => L t - z) (f₂ := fun t => L t - w)
        (hLsub z) (hLsub w)
        (hLne z hz.1 hz.2) (by simp [hLe]) (by simp [hLe]) _ hj
      intro t ht
      have hsub : L t - w - (L t - z) = z - w := by ring
      rw [hsub]
      have hzw : ‖z - w‖ < m := by
        rw [← dist_eq_norm, dist_comm]
        exact (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
      exact hzw.trans_le (hmin ht)
    constructor
    · refine Metric.isOpen_iff.mpr fun z ⟨hzB, hzK, hzk⟩ => ?_
      obtain ⟨ε, hε, hl⟩ := hloc z ⟨hzB, hzK⟩
      exact ⟨ε, hε, fun w hw => ⟨(hl w hw).1.1, (hl w hw).1.2, (hl w hw).2 k hzk⟩⟩
    · refine Metric.isOpen_iff.mpr fun z ⟨hzB, hzK, hznk⟩ => ?_
      obtain ⟨ε, hε, hl⟩ := hloc z ⟨hzB, hzK⟩
      obtain ⟨j, hj⟩ := hasWind_exists (hLsub z) (hLne z hzB hzK) (by simp [hLe])
      have hjk : j ≠ k := fun h => hznk (h ▸ hj)
      exact ⟨ε, hε, fun w hw => ⟨(hl w hw).1.1, (hl w hw).1.2, fun hwk =>
        hjk (hasWind_unique ((hl w hw).2 j hj) hwk)⟩⟩
  have h1 := hloc_loop Λ₁ A₁ hΛ₁_cont hΛ₁_end hA₁_comp hΛ₁_ne 0
  have h2 := hloc_loop Λ₂ A₂ hΛ₂_cont hΛ₂_end hA₂_comp hΛ₂_ne 1
  have hS0_open : IsOpen S0 := by
    have heq : S0 = {z ∈ Box | z ∉ A₁ ∧ HasWind (fun t => Λ₁ t - z) 0} ∪
                    {z ∈ Box | z ∉ A₂ ∧ HasWind (fun t => Λ₂ t - z) 1} := by
      ext z; simp only [S0, mem_ofPred_eq, mem_union]; tauto
    rw [heq]; exact h1.1.union h2.1
  have hS1_open : IsOpen S1 := by
    have heq : S1 = {z ∈ Box | z ∉ A₁ ∧ ¬ HasWind (fun t => Λ₁ t - z) 0} ∪
                    {z ∈ Box | z ∉ A₂ ∧ ¬ HasWind (fun t => Λ₂ t - z) 1} := by
      ext z; simp only [S1, mem_ofPred_eq, mem_union]; tauto
    rw [heq]; exact h1.2.union h2.2
  have hcov : Box ⊆ S0 ∪ S1 := by
    intro z hz
    by_cases hzA1 : z ∉ A₁
    · by_cases hw : HasWind (fun t => Λ₁ t - z) 0
      · exact Or.inl ⟨hz, Or.inl ⟨hzA1, hw⟩⟩
      · exact Or.inr ⟨hz, Or.inl ⟨hzA1, hw⟩⟩
    · push Not at hzA1
      have hzA2 : z ∉ A₂ := fun h => hBox_disj z hz ⟨hzA1, h⟩
      by_cases hw : HasWind (fun t => Λ₂ t - z) 1
      · exact Or.inl ⟨hz, Or.inr ⟨hzA2, hw⟩⟩
      · exact Or.inr ⟨hz, Or.inr ⟨hzA2, hw⟩⟩
  have hdisj : Box ∩ (S0 ∩ S1) = ∅ := by
    ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hz ⟨_, h0⟩ ⟨_, h1'⟩
    have hnotΓ_of : z ∉ A₁ → z ∉ A₂ → z ∉ Γ := by
      intro hna1 hna2 ⟨s, hs⟩
      -- Every point of Γ lies in A₁ ∪ A₂
      let τs : ℝ := Complex.arg ((s / sL : Circle) : ℂ)
      let φs : ℝ := if 0 ≤ τs then τs else τs + 2 * Real.pi
      have hφ_nonneg : 0 ≤ φs := by
        dsimp only [φs]; split_ifs with h
        · exact h
        · linarith [Complex.neg_pi_lt_arg ((s / sL : Circle) : ℂ), Real.pi_pos]
      have hφ_le : φs ≤ 2 * Real.pi := by
        dsimp only [φs]; split_ifs with h
        · linarith [Complex.arg_le_pi ((s / sL : Circle) : ℂ), Real.pi_pos]
        · linarith [Real.pi_pos]
      have hφ_exp : Circle.exp (θL + φs) = s := by
        have hτe : Circle.exp τs = s / sL := Circle.exp_arg (s / sL)
        have hφe : Circle.exp φs = s / sL := by
          dsimp only [φs]; split_ifs
          · exact hτe
          · rw [Circle.exp_add, hτe, Circle.exp_two_pi, mul_one]
        rw [Circle.exp_add, hθL, hφe, mul_div_cancel]
      by_cases hle : φs ≤ δ
      · apply hna1
        refine ⟨φs / δ, ⟨div_nonneg hφ_nonneg hδ_pos.le, (div_le_one hδ_pos).mpr hle⟩, ?_⟩
        dsimp only [α₁]; rw [div_mul_cancel₀ _ hδ_pos.ne', hφ_exp, hs]
      · apply hna2
        have h2pos : 0 < 2 * Real.pi - δ := by linarith
        refine ⟨(φs - δ) / (2 * Real.pi - δ),
          ⟨div_nonneg (by linarith) h2pos.le, (div_le_one h2pos).mpr (by linarith)⟩, ?_⟩
        dsimp only [α₂]
        have heq : θL + δ + (φs - δ) / (2 * Real.pi - δ) * (2 * Real.pi - δ) = θL + φs := by
          rw [div_mul_cancel₀ _ h2pos.ne']; ring
        rw [heq, hφ_exp, hs]
    rcases h0 with ⟨hna1, hw1⟩ | ⟨hna2, hw2⟩
    · rcases h1' with ⟨_, hnw1⟩ | ⟨hna2, hnw2⟩
      · exact hnw1 hw1
      · obtain ⟨k₂, hk₂⟩ := hasWind_exists (hΛ₂_cont.sub continuousOn_const)
          (hΛ₂_ne z hz hna2) (by simp [hΛ₂_end])
        have h12 := hsum_one z hz (hnotΓ_of hna1 hna2) 0 k₂ hw1 hk₂
        have : k₂ = 1 := by omega
        exact hnw2 (this ▸ hk₂)
    · rcases h1' with ⟨hna1, hnw1⟩ | ⟨_, hnw2⟩
      · obtain ⟨k₁, hk₁⟩ := hasWind_exists (hΛ₁_cont.sub continuousOn_const)
          (hΛ₁_ne z hz hna1) (by simp [hΛ₁_end])
        have h12 := hsum_one z hz (hnotΓ_of hna1 hna2) k₁ 1 hk₁ hw2
        have : k₁ = 0 := by omega
        exact hnw1 (this ▸ hk₁)
      · exact hnw2 hw2
  -- Witness in S0: z_bot strictly below all of Γ (so Im(Λ₁ - z_bot) > 0, hence wind(Λ₁, z_bot) = 0!)
  obtain ⟨s_bot, _, hs_bot⟩ := isCompact_univ.exists_isMinOn (s := (univ : Set Circle))
    ⟨1, mem_univ 1⟩ (Complex.continuous_im.comp hγ.continuous).continuousOn
  obtain ⟨s_top, _, hs_top⟩ := isCompact_univ.exists_isMaxOn (s := (univ : Set Circle))
    ⟨1, mem_univ 1⟩ (Complex.continuous_im.comp hγ.continuous).continuousOn
  have hy_min_gt : -R < (γ s_bot).im := by
    have h := (Complex.abs_im_le_norm (γ s_bot)).trans_lt (hΓball _ (mem_range_self s_bot))
    exact (abs_lt.mp h).1
  have hy_max_lt : (γ s_top).im < R := by
    have h := (Complex.abs_im_le_norm (γ s_top)).trans_lt (hΓball _ (mem_range_self s_top))
    exact (abs_lt.mp h).2
  have hΓ_im_ge : ∀ z ∈ Γ, (γ s_bot).im ≤ z.im := by rintro _ ⟨s, rfl⟩; exact hs_bot (mem_univ s)
  have hΓ_im_le : ∀ z ∈ Γ, z.im ≤ (γ s_top).im := by rintro _ ⟨s, rfl⟩; exact hs_top (mem_univ s)
  let xmid : ℝ := (a.re + b.re) / 2
  let z_bot : ℂ := ⟨xmid, (-R + (γ s_bot).im) / 2⟩
  let z_top : ℂ := ⟨xmid, (R + (γ s_top).im) / 2⟩
  have hy_bot_le_top : (γ s_bot).im ≤ (γ s_top).im := hΓ_im_ge (γ s_top) (mem_range_self s_top)
  have hz_bot_Box : z_bot ∈ Box := by
    refine ⟨by dsimp [z_bot, xmid]; linarith, by dsimp [z_bot, xmid]; linarith,
      by dsimp [z_bot]; linarith, by dsimp [z_bot]; linarith⟩
  have hz_top_Box : z_top ∈ Box := by
    refine ⟨by dsimp [z_top, xmid]; linarith, by dsimp [z_top, xmid]; linarith,
      by dsimp [z_top]; linarith, by dsimp [z_top]; linarith⟩
  have hΛ₁_im_gt : ∀ t ∈ Icc (0 : ℝ) 1, z_bot.im < (Λ₁ t).im := by
    dsimp only [Λ₁]
    apply pconcat_mem (P := fun x => z_bot.im < x.im)
    · intro t _; have := hΓ_im_ge (α₁ t) (mem_range_self _); dsimp [z_bot]; linarith
    · exact boxCapTop_im_gt
        (by have := hΓ_im_ge a (mem_range_self sL); dsimp [z_bot]; linarith)
        (by have := hΓ_im_ge b (mem_range_self sR); dsimp [z_bot]; linarith)
        (by have := hΓ_im_le a (mem_range_self sL); linarith)
        (by have := hΓ_im_le b (mem_range_self sR); linarith)
        (by dsimp [z_bot]; linarith)
  have hΛ₂_im_lt : ∀ t ∈ Icc (0 : ℝ) 1, (Λ₂ t).im < z_top.im := by
    dsimp only [Λ₂]
    apply pconcat_mem (P := fun x => x.im < z_top.im)
    · intro t _; have := hΓ_im_le (α₂ t) (mem_range_self _); dsimp [z_top]; linarith
    · exact boxCapBot_im_lt
        (by have := hΓ_im_le a (mem_range_self sL); dsimp [z_top]; linarith)
        (by have := hΓ_im_le b (mem_range_self sR); dsimp [z_top]; linarith)
        (by have := hΓ_im_ge a (mem_range_self sL); linarith)
        (by have := hΓ_im_ge b (mem_range_self sR); linarith)
        (by dsimp [z_top]; linarith)
  have hz_bot_S0 : z_bot ∈ S0 := by
    refine ⟨hz_bot_Box, Or.inl ⟨fun ⟨t, ht, h⟩ => ?_, ?_⟩⟩
    · have := hΓ_im_ge (α₁ t) (mem_range_self _); rw [h] at this; dsimp [z_bot] at this; linarith
    · have h0 := hasWind_zero_of_re_pos (f := fun t => -Complex.I * (Λ₁ t - z_bot))
        (continuousOn_const.mul (hΛ₁_cont.sub continuousOn_const))
        (fun t ht => by simp [sub_pos.mpr (hΛ₁_im_gt t ht)]) (by simp [hΛ₁_end])
      have h0d : HasDiff (fun t => -Complex.I * (Λ₁ t - z_bot)) 0 := by
        obtain ⟨g, hgc, hge, hgd⟩ := h0; exact ⟨g, hgc, hge, by simpa using hgd⟩
      have h1 := hasDiff_mul_const Complex.I_ne_zero h0d
      have heq : (fun t => Complex.I * (-Complex.I * (Λ₁ t - z_bot))) = (fun t => Λ₁ t - z_bot) := by
        ext t; calc Complex.I * (-Complex.I * (Λ₁ t - z_bot)) = -(Complex.I * Complex.I) * (Λ₁ t - z_bot) := by ring
          _ = -(-1) * (Λ₁ t - z_bot) := by rw [Complex.I_mul_I]
          _ = Λ₁ t - z_bot := by ring
      rw [heq] at h1
      obtain ⟨g, hgc, hge, hgd⟩ := h1
      exact ⟨g, hgc, hge, by simpa using hgd⟩
  have hz_top_S1 : z_top ∈ S1 := by
    refine ⟨hz_top_Box, Or.inr ⟨fun ⟨t, ht, h⟩ => ?_, ?_⟩⟩
    · have := hΓ_im_le (α₂ t) (mem_range_self _); rw [h] at this; dsimp [z_top] at this; linarith
    · intro hw1
      have h0 := hasWind_zero_of_re_pos (f := fun t => Complex.I * (Λ₂ t - z_top))
        (continuousOn_const.mul (hΛ₂_cont.sub continuousOn_const))
        (fun t ht => by simp [sub_pos.mpr (hΛ₂_im_lt t ht)]) (by simp [hΛ₂_end])
      have h0d : HasDiff (fun t => Complex.I * (Λ₂ t - z_top)) 0 := by
        obtain ⟨g, hgc, hge, hgd⟩ := h0; exact ⟨g, hgc, hge, by simpa using hgd⟩
      have h1 := hasDiff_mul_const (neg_ne_zero.mpr Complex.I_ne_zero) h0d
      have heq : (fun t => -Complex.I * (Complex.I * (Λ₂ t - z_top))) = (fun t => Λ₂ t - z_top) := by
        ext t; calc -Complex.I * (Complex.I * (Λ₂ t - z_top)) = -(Complex.I * Complex.I) * (Λ₂ t - z_top) := by ring
          _ = -(-1) * (Λ₂ t - z_top) := by rw [Complex.I_mul_I]
          _ = Λ₂ t - z_top := by ring
      rw [heq] at h1
      have h1w : HasWind (fun t => Λ₂ t - z_top) 0 := by
        obtain ⟨g, hgc, hge, hgd⟩ := h1; exact ⟨g, hgc, hge, by simpa using hgd⟩
      have h01 : (0 : ℤ) = 1 := hasWind_unique h1w hw1
      omega
  obtain ⟨w, hwBox, hw0, hw1⟩ := hBox_conv.isPreconnected S0 S1 hS0_open hS1_open hcov
    ⟨z_bot, hz_bot_Box, hz_bot_S0⟩ ⟨z_top, hz_top_Box, hz_top_S1⟩
  have hmem : w ∈ Box ∩ (S0 ∩ S1) := ⟨hwBox, hw0, hw1⟩
  rw [hdisj] at hmem
  exact hmem

private lemma jordan_interior_nonempty {γ : Circle → ℂ} (hγ : Topology.IsEmbedding γ) :
    ∃ z ∈ (range γ)ᶜ, Bornology.IsBounded (connectedComponentIn (range γ)ᶜ z) := by
  have hne : γ 1 ≠ γ (-1) := fun h => by
    have h1 : (1 : Circle) = -1 := hγ.injective h
    have h2 : (1 : ℂ) = -1 := congrArg Subtype.val h1
    norm_num at h2
  by_cases hre : (γ 1).re ≠ (γ (-1)).re
  · exact jordan_interior_nonempty_of_re_ne hγ ⟨1, -1, hre⟩
  · push Not at hre
    have him : (γ 1).im ≠ (γ (-1)).im := fun h => hne (Complex.ext hre h)
    let rot : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)
    let γ' : Circle → ℂ := fun s => Complex.I * γ s
    have hγ' : Topology.IsEmbedding γ' := rot.isEmbedding.comp hγ
    have hre' : (γ' 1).re ≠ (γ' (-1)).re := by
      simp [γ']; intro h; exact him (by linarith)
    obtain ⟨w, hw_compl, hw_bdd⟩ := jordan_interior_nonempty_of_re_ne hγ' ⟨1, -1, hre'⟩
    refine ⟨rot.symm w, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      apply hw_compl
      exact ⟨s, by change rot (γ s) = w; rw [hs, rot.apply_symm_apply]⟩
    · have himg : rot '' (range γ)ᶜ = (range γ')ᶜ := by
        ext x; simp only [mem_image, mem_compl_iff, mem_range]
        constructor
        · rintro ⟨y, hy, rfl⟩ ⟨s, hs⟩; exact hy ⟨s, rot.injective hs⟩
        · intro hx; refine ⟨rot.symm x, fun ⟨s, hs⟩ => hx ⟨s, ?_⟩, rot.apply_symm_apply x⟩
          change rot (γ s) = x; rw [hs, rot.apply_symm_apply]
      have hcomp_eq : rot '' connectedComponentIn (range γ)ᶜ (rot.symm w) =
          connectedComponentIn (range γ')ᶜ w := by
        have hmem_rw : rot.symm w ∈ (range γ)ᶜ := by
          rintro ⟨s, hs⟩
          exact hw_compl ⟨s, by change rot (γ s) = w; rw [hs, rot.apply_symm_apply]⟩
        apply Subset.antisymm
        · exact (isPreconnected_connectedComponentIn.image rot rot.continuous.continuousOn).subset_connectedComponentIn
            ⟨rot.symm w, mem_connectedComponentIn hmem_rw, rot.apply_symm_apply w⟩
            (by rw [← himg]; exact image_mono (connectedComponentIn_subset _ _))
        · intro x hx
          have hsub' : rot.symm '' connectedComponentIn (range γ')ᶜ w ⊆
              connectedComponentIn (range γ)ᶜ (rot.symm w) :=
            (isPreconnected_connectedComponentIn.image rot.symm rot.symm.continuous.continuousOn).subset_connectedComponentIn
              ⟨w, mem_connectedComponentIn hw_compl, rfl⟩
              (by
                rintro _ ⟨y, hy, rfl⟩
                have hy' : y ∈ (range γ')ᶜ := connectedComponentIn_subset _ _ hy
                rw [← himg] at hy'
                rcases hy' with ⟨u, hu, rfl⟩
                simpa using hu)
          exact ⟨rot.symm x, hsub' ⟨x, hx, rfl⟩, rot.apply_symm_apply x⟩
      have hiso : Isometry rot.symm := by
        rw [isometry_iff_dist_eq]
        intro x y
        change dist (Complex.I⁻¹ * x) (Complex.I⁻¹ * y) = dist x y
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul]
      have hsub : connectedComponentIn (range γ)ᶜ (rot.symm w) =
          rot.symm '' connectedComponentIn (range γ')ᶜ w := by
        rw [← hcomp_eq, ← image_comp]
        simp
      rw [hsub]
      exact hiso.lipschitz.isBounded_image hw_bdd

/-! ## Section 5: Dixon's Homological Cauchy Theorem and holomorphic square roots -/

private def SegIn (W : Set ℂ) (u v : ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, pseg u v t ∈ W

private def PolyIn (W : Set ℂ) : List ℂ → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => SegIn W u v ∧ PolyIn W (v :: rest)

private def polyTrace : List ℂ → Set ℂ
  | [] => ∅
  | [_] => ∅
  | u :: v :: rest => (pseg u v '' Icc (0 : ℝ) 1) ∪ polyTrace (v :: rest)

private noncomputable def polyLen : List ℂ → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => ‖v - u‖ + polyLen (v :: rest)

private noncomputable def segInt (φ : ℂ → ℂ) (u v : ℂ) : ℂ :=
  (v - u) * ∫ t in (0 : ℝ)..1, φ (pseg u v t)

private noncomputable def polyInt (φ : ℂ → ℂ) : List ℂ → ℂ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => segInt φ u v + polyInt φ (v :: rest)

private lemma polyLen_nonneg (L : List ℂ) : 0 ≤ polyLen L := by
  induction L with
  | nil => simp [polyLen]
  | cons u rest ih =>
    cases rest with
    | nil => simp [polyLen]
    | cons v rest' => exact add_nonneg (norm_nonneg _) ih

private lemma polyTrace_isCompact (L : List ℂ) : IsCompact (polyTrace L) := by
  induction L with
  | nil => exact isCompact_empty
  | cons u rest ih =>
    cases rest with
    | nil => exact isCompact_empty
    | cons v rest' => exact (isCompact_Icc.image_of_continuousOn (pseg_cont u v)).union ih

private lemma polyTrace_subset_of_polyIn {W : Set ℂ} {L : List ℂ} (hL : PolyIn W L) :
    polyTrace L ⊆ W := by
  induction L with
  | nil => exact empty_subset _
  | cons u rest ih =>
    cases rest with
    | nil => exact empty_subset _
    | cons v rest' =>
      refine union_subset ?_ (ih hL.2)
      rintro _ ⟨t, ht, rfl⟩
      exact hL.1 t ht

private lemma segIn_symm {W : Set ℂ} {u v : ℂ} (h : SegIn W u v) : SegIn W v u := by
  intro t ht
  have heq := congrFun (pseg_rev u v) t
  rw [← heq]
  exact h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma segIn_of_ball {W : Set ℂ} {z₀ u v : ℂ} {r : ℝ}
    (hsub : Metric.ball z₀ r ⊆ W) (hu : u ∈ Metric.ball z₀ r) (hv : v ∈ Metric.ball z₀ r) :
    SegIn W u v := by
  intro t ht
  apply hsub
  have hconv := convex_ball z₀ r hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have heq : (1 - t) • u + t • v = pseg u v t := by simp [pseg, Complex.real_smul]
  rwa [← heq]

private lemma segInt_rev (φ : ℂ → ℂ) (u v : ℂ) : segInt φ v u = -segInt φ u v := by
  dsimp only [segInt]
  have hint : ∫ t in (0 : ℝ)..1, φ (pseg v u t) = ∫ t in (0 : ℝ)..1, φ (pseg u v t) := by
    have h1 : (fun t : ℝ => φ (pseg v u t)) = fun t => φ (pseg u v (1 - t)) := by
      ext t; rw [congrFun (pseg_rev u v) t]
    rw [h1, intervalIntegral.integral_comp_sub_left (fun t => φ (pseg u v t)) (1 : ℝ)]
    norm_num
  rw [hint]; ring

private lemma segInt_congr {φ ψ : ℂ → ℂ} {u v : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, φ (pseg u v t) = ψ (pseg u v t)) :
    segInt φ u v = segInt ψ u v := by
  dsimp only [segInt]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact h t ht

private lemma polyInt_congr {φ ψ : ℂ → ℂ} {L : List ℂ}
    (h : ∀ w ∈ polyTrace L, φ w = ψ w) : polyInt φ L = polyInt ψ L := by
  induction L with
  | nil => rfl
  | cons u rest ih =>
    cases rest with
    | nil => rfl
    | cons v rest' =>
      dsimp only [polyInt]
      rw [segInt_congr (fun t ht => h _ (Or.inl ⟨t, ht, rfl⟩)),
        ih (fun w hw => h w (Or.inr hw))]

private lemma polyInt_const_mul (c : ℂ) (φ : ℂ → ℂ) (L : List ℂ) :
    polyInt (fun w => c * φ w) L = c * polyInt φ L := by
  induction L with
  | nil => simp [polyInt]
  | cons u rest ih =>
    cases rest with
    | nil => simp [polyInt]
    | cons v rest' =>
      dsimp only [polyInt, segInt]
      rw [intervalIntegral.integral_const_mul, ih]
      ring

private lemma polyInt_add {φ ψ : ℂ → ℂ} {L : List ℂ}
    (hφ : ContinuousOn φ (polyTrace L)) (hψ : ContinuousOn ψ (polyTrace L)) :
    polyInt (fun w => φ w + ψ w) L = polyInt φ L + polyInt ψ L := by
  induction L with
  | nil => simp [polyInt]
  | cons u rest ih =>
    cases rest with
    | nil => simp [polyInt]
    | cons v rest' =>
      dsimp only [polyInt]
      have hφ1 : ContinuousOn (fun t => φ (pseg u v t)) (Icc 0 1) :=
        hφ.comp (pseg_cont u v) (fun t ht => Or.inl ⟨t, ht, rfl⟩)
      have hψ1 : ContinuousOn (fun t => ψ (pseg u v t)) (Icc 0 1) :=
        hψ.comp (pseg_cont u v) (fun t ht => Or.inl ⟨t, ht, rfl⟩)
      have hseg : segInt (fun w => φ w + ψ w) u v = segInt φ u v + segInt ψ u v := by
        dsimp only [segInt]
        rw [intervalIntegral.integral_add (hφ1.intervalIntegrable_of_Icc zero_le_one)
          (hψ1.intervalIntegrable_of_Icc zero_le_one)]
        ring
      rw [hseg, ih (hφ.mono subset_union_right) (hψ.mono subset_union_right)]
      ring

private lemma polyInt_norm_le {φ : ℂ → ℂ} {L : List ℂ} {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ w ∈ polyTrace L, ‖φ w‖ ≤ C) : ‖polyInt φ L‖ ≤ polyLen L * C := by
  induction L with
  | nil => simp [polyInt, polyLen]
  | cons u rest ih =>
    cases rest with
    | nil => simp [polyInt, polyLen]
    | cons v rest' =>
      dsimp only [polyInt, polyLen]
      have h1 : ‖segInt φ u v‖ ≤ ‖v - u‖ * C := by
        dsimp only [segInt]
        rw [norm_mul]
        have hint : ‖∫ t in (0 : ℝ)..1, φ (pseg u v t)‖ ≤ C * |(1 : ℝ) - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro t ht
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact h _ (Or.inl ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)
        have hint' : ‖∫ t in (0 : ℝ)..1, φ (pseg u v t)‖ ≤ C := by simpa using hint
        exact mul_le_mul_of_nonneg_left hint' (norm_nonneg _)
      have h2 := ih (fun w hw => h w (Or.inr hw))
      calc ‖segInt φ u v + polyInt φ (v :: rest')‖
          ≤ ‖segInt φ u v‖ + ‖polyInt φ (v :: rest')‖ := norm_add_le _ _
        _ ≤ ‖v - u‖ * C + polyLen (v :: rest') * C := add_le_add h1 h2
        _ = (‖v - u‖ + polyLen (v :: rest')) * C := by ring

private lemma polyIn_append_cons {W : Set ℂ} {L₁ L₂ : List ℂ} {x : ℂ}
    (h1 : PolyIn W (L₁ ++ [x])) (h2 : PolyIn W (x :: L₂)) :
    PolyIn W (L₁ ++ x :: L₂) := by
  induction L₁ with
  | nil => exact h2
  | cons u rest ih =>
    cases rest with
    | nil => exact ⟨h1.1, h2⟩
    | cons v rest' => exact ⟨h1.1, ih h1.2⟩

private lemma polyInt_append_cons (φ : ℂ → ℂ) (L₁ L₂ : List ℂ) (x : ℂ) :
    polyInt φ (L₁ ++ x :: L₂) = polyInt φ (L₁ ++ [x]) + polyInt φ (x :: L₂) := by
  induction L₁ with
  | nil => simp [polyInt]
  | cons u rest ih =>
    cases rest with
    | nil => simp [polyInt]
    | cons v rest' =>
      change segInt φ u v + polyInt φ ((v :: rest') ++ x :: L₂) =
        (segInt φ u v + polyInt φ ((v :: rest') ++ [x])) + polyInt φ (x :: L₂)
      rw [ih]; ring

private lemma polyIn_reverse {W : Set ℂ} {L : List ℂ} (hL : PolyIn W L) :
    PolyIn W L.reverse := by
  induction L with
  | nil => trivial
  | cons u rest ih =>
    cases rest with
    | nil => trivial
    | cons v rest' =>
      have hrev : (u :: v :: rest').reverse = (v :: rest').reverse ++ [u] := by simp
      rw [hrev]
      have hsub := ih hL.2
      have hne : (v :: rest').reverse ≠ [] := by simp
      obtain ⟨init, hinit⟩ : ∃ init, (v :: rest').reverse = init ++ [v] := by
        exact ⟨rest'.reverse, by simp⟩
      rw [hinit] at hsub ⊢
      have heq : init ++ [v] ++ [u] = init ++ v :: [u] := by simp
      rw [heq]
      exact polyIn_append_cons hsub ⟨segIn_symm hL.1, trivial⟩

private lemma polyInt_reverse (φ : ℂ → ℂ) (L : List ℂ) :
    polyInt φ L.reverse = -polyInt φ L := by
  induction L with
  | nil => simp [polyInt]
  | cons u rest ih =>
    cases rest with
    | nil => simp [polyInt]
    | cons v rest' =>
      have hrev : (u :: v :: rest').reverse = rest'.reverse ++ v :: [u] := by simp
      rw [hrev, polyInt_append_cons]
      have h1 : rest'.reverse ++ [v] = (v :: rest').reverse := by simp
      rw [h1, ih]
      dsimp only [polyInt]
      rw [segInt_rev]
      ring

private lemma exists_polyIn_of_isOpen_isConnected {W : Set ℂ} (hWopen : IsOpen W)
    (hWconn : IsPreconnected W) {z₀ : ℂ} (hz₀ : z₀ ∈ W) :
    ∀ z ∈ W, ∃ L : List ℂ, PolyIn W (z₀ :: L ++ [z]) := by
  let S : Set ℂ := {z ∈ W | ∃ L : List ℂ, PolyIn W (z₀ :: L ++ [z])}
  let T : Set ℂ := {z ∈ W | ¬ ∃ L : List ℂ, PolyIn W (z₀ :: L ++ [z])}
  have hstep : ∀ z ∈ W, ∃ r > 0, Metric.ball z r ⊆ W ∧ ∀ w ∈ Metric.ball z r, SegIn W z w := by
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWopen z hz
    exact ⟨r, hr, hball, fun w hw => segIn_of_ball hball (Metric.mem_ball_self hr) hw⟩
  have hSopen : IsOpen S := Metric.isOpen_iff.mpr fun z ⟨hzW, L, hL⟩ => by
    obtain ⟨r, hr, hball, hseg⟩ := hstep z hzW
    refine ⟨r, hr, fun w hw => ⟨hball hw, L ++ [z], ?_⟩⟩
    have heq : z₀ :: (L ++ [z]) ++ [w] = (z₀ :: L) ++ z :: [w] := by simp
    rw [heq]
    exact polyIn_append_cons (by simpa using hL) ⟨hseg w hw, trivial⟩
  have hTopen : IsOpen T := Metric.isOpen_iff.mpr fun z ⟨hzW, hzno⟩ => by
    obtain ⟨r, hr, hball, hseg⟩ := hstep z hzW
    refine ⟨r, hr, fun w hw => ⟨hball hw, fun ⟨L, hL⟩ => hzno ⟨L ++ [w], ?_⟩⟩⟩
    have heq : z₀ :: (L ++ [w]) ++ [z] = (z₀ :: L) ++ w :: [z] := by simp
    rw [heq]
    exact polyIn_append_cons (by simpa using hL) ⟨segIn_symm (hseg w hw), trivial⟩
  intro z hz
  by_contra hno
  have h0 : z₀ ∈ S := ⟨hz₀, [], ⟨fun t _ => by
    have : pseg z₀ z₀ t = z₀ := by dsimp only [pseg]; push_cast; ring
    rw [this]; exact hz₀, trivial⟩⟩
  obtain ⟨w, _, hwS, hwT⟩ := hWconn S T hSopen hTopen
    (fun x hx => by by_cases h : ∃ L : List ℂ, PolyIn W (z₀ :: L ++ [x]); exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩)
    ⟨z₀, hz₀, h0⟩ ⟨z, hz, ⟨hz, hno⟩⟩
  exact hwT.2 hwS.2

private lemma isConst_of_hasDerivAt_zero {W : Set ℂ} (hWopen : IsOpen W)
    (hWconn : IsPreconnected W) {f : ℂ → ℂ} (hf : ∀ z ∈ W, HasDerivAt f 0 z)
    {z₀ z : ℂ} (hz₀ : z₀ ∈ W) (hz : z ∈ W) : f z = f z₀ := by
  have hloc : ∀ x ∈ W, ∃ r > 0, Metric.ball x r ⊆ W ∧ ∀ y ∈ Metric.ball x r, f y = f x := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWopen x hx
    refine ⟨r, hr, hball, fun y hy => ?_⟩
    have hdiff : DifferentiableOn ℂ f (Metric.ball x r) :=
      fun w hw => (hf w (hball hw)).differentiableAt.differentiableWithinAt
    have hfderiv : ∀ w ∈ Metric.ball x r, fderivWithin ℂ f (Metric.ball x r) w = 0 := by
      intro w hw
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
      have hfd := (hf w (hball hw)).hasFDerivAt.fderiv
      rw [hfd]; ext; simp
    exact Convex.is_const_of_fderivWithin_eq_zero (convex_ball x r) hdiff hfderiv hy
      (Metric.mem_ball_self hr)
  let S : Set ℂ := {x ∈ W | f x = f z₀}
  let T : Set ℂ := {x ∈ W | f x ≠ f z₀}
  have hSopen : IsOpen S := Metric.isOpen_iff.mpr fun x ⟨hxW, hxeq⟩ => by
    obtain ⟨r, hr, hball, hconst⟩ := hloc x hxW
    exact ⟨r, hr, fun y hy => ⟨hball hy, (hconst y hy).trans hxeq⟩⟩
  have hTopen : IsOpen T := Metric.isOpen_iff.mpr fun x ⟨hxW, hxne⟩ => by
    obtain ⟨r, hr, hball, hconst⟩ := hloc x hxW
    exact ⟨r, hr, fun y hy => ⟨hball hy, fun hyeq => hxne ((hconst y hy).symm.trans hyeq)⟩⟩
  by_contra hne
  obtain ⟨w, _, hwS, hwT⟩ := hWconn S T hSopen hTopen
    (fun x hx => by by_cases h : f x = f z₀; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩)
    ⟨z₀, hz₀, ⟨hz₀, rfl⟩⟩ ⟨z, hz, ⟨hz, hne⟩⟩
  exact hwT.2 hwS.2

private lemma exp_segInt_inv {u v z : ℂ} (hne : ∀ t ∈ Icc (0 : ℝ) 1, pseg u v t ≠ z) :
    Complex.exp (segInt (fun w => (w - z)⁻¹) u v) = (v - z) / (u - z) := by
  -- Extend nonvanishing slightly beyond [0, 1]
  have hf_cont : Continuous (fun t : ℝ => pseg u v t - z) := by dsimp only [pseg]; fun_prop
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (continuous_norm.comp hf_cont).continuousOn
  set m : ℝ := ‖pseg u v t₀ - z‖
  have hm : 0 < m := norm_pos_iff.mpr (sub_ne_zero.mpr (hne t₀ ht₀))
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (-ε) (1 + ε), pseg u v t - z ≠ 0 := by
    by_cases huv : v = u
    · refine ⟨1, zero_lt_one, fun t _ => ?_⟩
      have heq : pseg u v t = u := by subst huv; dsimp only [pseg]; push_cast; ring
      rw [heq]
      have := hne 0 (left_mem_Icc.mpr zero_le_one)
      simpa [pseg, sub_ne_zero] using this
    · have hnorm_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
      refine ⟨m / (2 * ‖v - u‖), by positivity, fun t ht h0 => ?_⟩
      set s : ℝ := max 0 (min 1 t)
      have hs : s ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hts : |t - s| ≤ m / (2 * ‖v - u‖) := by
        dsimp only [s]
        rcases le_or_gt t 0 with hle0 | hgt0
        · rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0, sub_zero, abs_of_nonpos hle0]
          linarith [ht.1]
        · rcases le_or_gt t 1 with hle1 | hgt1
          · rw [min_eq_right hle1, max_eq_right hgt0.le, sub_self, abs_zero]; positivity
          · rw [min_eq_left hgt1.le, max_eq_right zero_le_one, abs_of_pos (sub_pos.mpr hgt1)]
            linarith [ht.2]
      have hdiff : pseg u v t - z - (pseg u v s - z) = ((t - s : ℝ) : ℂ) * (v - u) := by
        dsimp only [pseg]; push_cast; ring
      have hlt : ‖pseg u v s - z‖ < m := by
        have h1 : pseg u v s - z = -(((t - s : ℝ) : ℂ) * (v - u)) := by linear_combination -hdiff + h0
        rw [h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |t - s| * ‖v - u‖ ≤ m / (2 * ‖v - u‖) * ‖v - u‖ :=
              mul_le_mul_of_nonneg_right hts hnorm_pos.le
          _ = m / 2 := by field_simp [hnorm_pos.ne']
          _ < m := by linarith
      exact not_le_of_gt hlt (hmin hs)
  obtain ⟨ε, hε, hne_ext⟩ := hε_ex
  -- Pull back continuous exponential lift from Icc 0 1 to Icc (-ε) (1 + ε)
  let a : ℝ := 1 + 2 * ε
  have ha_pos : 0 < a := by linarith
  let f_res : ℝ → ℂ := fun s => pseg u v (a * s - ε) - z
  have hf_res_cont : ContinuousOn f_res (Icc 0 1) :=
    (hf_cont.comp (by fun_prop : Continuous fun s : ℝ => a * s - ε)).continuousOn
  have hf_res_ne : ∀ s ∈ Icc (0 : ℝ) 1, f_res s ≠ 0 := fun s hs =>
    hne_ext (a * s - ε) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  obtain ⟨g₀, hg₀c, hg₀e⟩ := exists_exp_lift_Icc hf_res_cont hf_res_ne
  let g : ℝ → ℂ := fun t => g₀ ((t + ε) / a)
  have hg_cont : ContinuousOn g (Icc (-ε) (1 + ε)) :=
    hg₀c.comp (by fun_prop : ContinuousOn (fun t : ℝ => (t + ε) / a) _)
      (fun t ht => ⟨div_nonneg (by linarith [ht.1]) ha_pos.le,
        (div_le_one ha_pos).mpr (by dsimp only [a]; linarith [ht.2])⟩)
  have hg_exp : ∀ t ∈ Icc (-ε) (1 + ε), Complex.exp (g t) = pseg u v t - z := by
    intro t ht
    have hs : (t + ε) / a ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) ha_pos.le,
       (div_le_one ha_pos).mpr (by dsimp only [a]; linarith [ht.2])⟩
    have h1 := hg₀e ((t + ε) / a) hs
    have harg : a * ((t + ε) / a) - ε = t := by field_simp [ha_pos.ne']; ring
    simpa only [g, f_res, harg] using h1
  -- Show HasDerivAt g ((v - u) * (pseg u v t - z)⁻¹) t on Icc 0 1
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g ((v - u) * (pseg u v t - z)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht_ext : t ∈ Ioo (-ε) (1 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hft_ne : pseg u v t - z ≠ 0 := hne_ext t ⟨ht_ext.1.le, ht_ext.2.le⟩
    let c : ℂ := (pseg u v t - z)⁻¹
    have hc_ne : c ≠ 0 := inv_ne_zero hft_ne
    have hre_open : IsOpen {s : ℝ | 0 < (c * (pseg u v s - z)).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul hf_cont))
    have ht_re : 0 < (c * (pseg u v t - z)).re := by
      dsimp only [c]; rw [inv_mul_cancel₀ hft_ne]; simp
    obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.isOpen_iff.mp (hre_open.inter isOpen_Ioo) t ⟨ht_re, ht_ext⟩
    have hball_sub : Metric.ball t δ₁ ⊆ Icc (-ε) (1 + ε) := fun s hs =>
      ⟨(hball1 hs).2.1.le, (hball1 hs).2.2.le⟩
    let hlog : ℝ → ℂ := fun s => Complex.log (c⁻¹) + Complex.log (c * (pseg u v s - z))
    have hhlog_cont : ContinuousOn hlog (Metric.ball t δ₁) := by
      refine continuousOn_const.add fun s hs => ?_
      have hc_mul : Continuous (fun x : ℝ => c * (pseg u v x - z)) := continuous_const.mul hf_cont
      exact ContinuousAt.comp_continuousWithinAt (f := fun x => c * (pseg u v x - z))
        (g := Complex.log) (continuousAt_clog (Or.inl (hball1 hs).1)) hc_mul.continuousWithinAt
    have hexp_eq : ∀ s ∈ Metric.ball t δ₁, Complex.exp (g s) = Complex.exp (hlog s) := by
      intro s hs
      rw [hg_exp s (hball_sub hs)]
      dsimp only [hlog]
      have hre_s : 0 < (c * (pseg u v s - z)).re := (hball1 hs).1
      have hcs_ne : c * (pseg u v s - z) ≠ 0 := fun h0 => by
        rw [h0, Complex.zero_re] at hre_s; exact lt_irrefl 0 hre_s
      rw [Complex.exp_add, Complex.exp_log (inv_ne_zero hc_ne), Complex.exp_log hcs_ne,
        inv_mul_cancel_left₀ hc_ne]
    obtain ⟨k, hk⟩ := exp_eq_const_mul_two_pi_I
      ⟨⟨t, Metric.mem_ball_self hδ₁⟩, (convex_ball t δ₁).isPreconnected⟩
      (hg_cont.mono hball_sub) hhlog_cont hexp_eq
    have hev : g =ᶠ[nhds t] (fun s => hlog s + (k : ℂ) * (2 * Real.pi * Complex.I)) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ₁) fun s hs => by linear_combination hk s hs
    have hseg_deriv : HasDerivAt (fun s : ℝ => pseg u v s - z) (v - u) t := by
      have heq : (fun s : ℝ => pseg u v s - z) = fun s : ℝ => (u - z) + (s : ℂ) * (v - u) := by
        ext s; dsimp only [pseg]; push_cast; ring
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 := (hasDerivAt_const t (u - z)).add (h1.mul_const (v - u))
      have hd : (0 : ℂ) + 1 * (v - u) = v - u := by ring
      rw [hd] at h2; exact h2
    have hcf_deriv : HasDerivAt (fun s : ℝ => c * (pseg u v s - z)) (c * (v - u)) t :=
      hseg_deriv.const_mul c
    have hlog_deriv : HasDerivAt (fun s : ℝ => Complex.log (c * (pseg u v s - z)))
        ((c * (pseg u v t - z))⁻¹ * (c * (v - u))) t := by
      have h1 := Complex.hasDerivAt_log (z := c * (pseg u v t - z)) (Or.inl ht_re)
      have h2 := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hcf_deriv
      have hd : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (c * (pseg u v t - z))⁻¹).restrictScalars ℝ (c * (v - u)) =
          (c * (pseg u v t - z))⁻¹ * (c * (v - u)) := by simp [mul_comm]
      rw [← hd]; exact h2
    have hval : (c * (pseg u v t - z))⁻¹ * (c * (v - u)) = (v - u) * (pseg u v t - z)⁻¹ := by
      dsimp only [c]; rw [inv_mul_cancel₀ hft_ne, inv_one, one_mul]; ring
    rw [hval] at hlog_deriv
    have hfull : HasDerivAt (fun s => hlog s + (k : ℂ) * (2 * Real.pi * Complex.I))
        ((v - u) * (pseg u v t - z)⁻¹) t := by
      have h1 := ((hasDerivAt_const t (Complex.log c⁻¹)).add hlog_deriv).add
        (hasDerivAt_const t ((k : ℂ) * (2 * Real.pi * Complex.I)))
      have hd : (0 : ℂ) + (v - u) * (pseg u v t - z)⁻¹ + 0 = (v - u) * (pseg u v t - z)⁻¹ := by ring
      rw [← hd]; exact h1
    exact hfull.congr_of_eventuallyEq hev
  have hint_cont : ContinuousOn (fun t : ℝ => (v - u) * (pseg u v t - z)⁻¹) (Icc 0 1) :=
    continuousOn_const.mul ((hf_cont.continuousOn).inv₀ fun t ht => sub_ne_zero.mpr (hne t ht))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    (hint_cont.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at hftc
  change segInt (fun w => (w - z)⁻¹) u v = g 1 - g 0 at hftc
  rw [hftc, Complex.exp_sub,
    hg_exp 1 ⟨by linarith, by linarith⟩, hg_exp 0 ⟨by linarith, by linarith⟩]
  have h1 : pseg u v 1 = v := by simp [pseg]
  have h0 : pseg u v 0 = u := by simp [pseg]
  rw [h1, h0]

private lemma exp_polyInt_inv {u v : ℂ} {rest : List ℂ} {z : ℂ}
    (hz : z ∉ polyTrace (u :: v :: rest)) :
    Complex.exp (polyInt (fun w => (w - z)⁻¹) (u :: v :: rest)) =
      ((u :: v :: rest).getLast (List.cons_ne_nil _ _) - z) / (u - z) := by
  induction rest generalizing u v with
  | nil =>
    have huv : ∀ t ∈ Icc (0 : ℝ) 1, pseg u v t ≠ z := fun t ht heq =>
      hz (Or.inl ⟨t, ht, heq⟩)
    simp only [polyInt, add_zero, List.getLast_cons_cons, List.getLast_singleton]
    exact exp_segInt_inv huv
  | cons w rest' ih =>
    have huv : ∀ t ∈ Icc (0 : ℝ) 1, pseg u v t ≠ z := fun t ht heq =>
      hz (Or.inl ⟨t, ht, heq⟩)
    have hvz : v - z ≠ 0 := sub_ne_zero.mpr (by
      have := huv 1 (right_mem_Icc.mpr zero_le_one)
      simpa [pseg] using this)
    have huz : u - z ≠ 0 := sub_ne_zero.mpr (by
      have := huv 0 (left_mem_Icc.mpr zero_le_one)
      simpa [pseg] using this)
    change Complex.exp (segInt (fun w => (w - z)⁻¹) u v + polyInt (fun w => (w - z)⁻¹) (v :: w :: rest')) = _
    rw [Complex.exp_add, exp_segInt_inv huv, ih (fun h => hz (Or.inr h))]
    simp only [List.getLast_cons_cons]
    field_simp [hvz, huz]

private lemma polyInt_inv_closed_eq_int {L : List ℂ} {z : ℂ}
    (hclosed : L.head? = L.getLast?) (hz : z ∉ polyTrace L) :
    ∃ k : ℤ, polyInt (fun w => (w - z)⁻¹) L = (k : ℂ) * (2 * Real.pi * Complex.I) := by
  cases L with
  | nil => exact ⟨0, by simp [polyInt]⟩
  | cons u rest =>
    cases rest with
    | nil => exact ⟨0, by simp [polyInt]⟩
    | cons v rest' =>
      have hne : u :: v :: rest' ≠ [] := List.cons_ne_nil _ _
      have huz : u - z ≠ 0 := sub_ne_zero.mpr fun h =>
        hz (Or.inl ⟨0, left_mem_Icc.mpr zero_le_one, by simpa [pseg] using h⟩)
      have hlast : (u :: v :: rest').getLast hne = u := by
        have h1 : some u = some ((u :: v :: rest').getLast hne) := by
          simpa [List.head?_cons, List.getLast?_eq_some_getLast hne] using hclosed
        exact (Option.some.inj h1).symm
      have hexp := exp_polyInt_inv hz
      rw [hlast, div_self huz] at hexp
      have hexp0 : Complex.exp (polyInt (fun w => (w - z)⁻¹) (u :: v :: rest')) = Complex.exp 0 := by
        rw [hexp, Complex.exp_zero]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp0
      exact ⟨k, by simpa using hk⟩

private lemma polyInt_inv_continuousOn (L : List ℂ) :
    ContinuousOn (fun z => polyInt (fun w => (w - z)⁻¹) L) (polyTrace L)ᶜ := by
  induction L with
  | nil => simpa [polyInt] using continuousOn_const
  | cons u rest ih =>
    cases rest with
    | nil => simpa [polyInt] using continuousOn_const
    | cons v rest' =>
      have hseg : ContinuousOn (fun z => segInt (fun w => (w - z)⁻¹) u v) (polyTrace (u :: v :: rest'))ᶜ := by
        rw [Metric.continuousOn_iff]
        intro z hz ε hε
        have hcomp : IsCompact (pseg u v '' Icc (0 : ℝ) 1) :=
          isCompact_Icc.image_of_continuousOn (pseg_cont u v)
        obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
          (continuous_norm.comp_continuousOn ((pseg_cont u v).sub continuousOn_const))
        set d : ℝ := ‖pseg u v t₀ - z‖
        have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hz (Or.inl ⟨t₀, ht₀, h⟩))
        let δ : ℝ := min (d / 2) (ε * (d ^ 2 / 2) / (‖v - u‖ + 1))
        have hδ : 0 < δ := lt_min (by positivity) (by positivity)
        refine ⟨δ, hδ, fun w _ hdw => ?_⟩
        rw [dist_eq_norm] at hdw ⊢
        have hdw_half : ‖w - z‖ < d / 2 := hdw.trans_le (min_le_left _ _)
        have hne_z : ∀ t ∈ Icc (0 : ℝ) 1, pseg u v t - z ≠ 0 := fun t ht h0 =>
          hz (Or.inl ⟨t, ht, sub_eq_zero.mp h0⟩)
        have hne_w : ∀ t ∈ Icc (0 : ℝ) 1, d / 2 ≤ ‖pseg u v t - w‖ := fun t ht => by
          have h1 : d ≤ ‖pseg u v t - z‖ := hmin ht
          have h2 : ‖pseg u v t - z‖ ≤ ‖pseg u v t - w‖ + ‖w - z‖ := by
            have heq : pseg u v t - z = (pseg u v t - w) + (w - z) := by ring
            rw [heq]; exact norm_add_le _ _
          linarith
        have hc1 : ContinuousOn (fun t => (pseg u v t - w)⁻¹) (Icc 0 1) :=
          ((pseg_cont u v).sub continuousOn_const).inv₀ fun t ht =>
            norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hne_w t ht))
        have hc2 : ContinuousOn (fun t => (pseg u v t - z)⁻¹) (Icc 0 1) :=
          ((pseg_cont u v).sub continuousOn_const).inv₀ hne_z
        have hsub : segInt (fun x => (x - w)⁻¹) u v - segInt (fun x => (x - z)⁻¹) u v =
            (v - u) * ∫ t in (0 : ℝ)..1, ((pseg u v t - w)⁻¹ - (pseg u v t - z)⁻¹) := by
          dsimp only [segInt]
          rw [intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc zero_le_one)
            (hc2.intervalIntegrable_of_Icc zero_le_one)]
          ring
        rw [hsub, norm_mul]
        have hint : ‖∫ t in (0 : ℝ)..1, ((pseg u v t - w)⁻¹ - (pseg u v t - z)⁻¹)‖ ≤
            (‖w - z‖ / (d ^ 2 / 2)) * |(1 : ℝ) - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro t ht
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
          have hw_ne : pseg u v t - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hne_w t ht'))
          have hz_ne : pseg u v t - z ≠ 0 := hne_z t ht'
          have hid : (pseg u v t - w)⁻¹ - (pseg u v t - z)⁻¹ =
              (w - z) / ((pseg u v t - w) * (pseg u v t - z)) := by
            field_simp [hw_ne, hz_ne]; ring
          rw [hid, norm_div, norm_mul]
          have hden : d ^ 2 / 2 ≤ ‖pseg u v t - w‖ * ‖pseg u v t - z‖ := by
            have h1 := hne_w t ht'
            have h2 : d ≤ ‖pseg u v t - z‖ := hmin ht'
            nlinarith
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
        have hint' : ‖∫ t in (0 : ℝ)..1, ((pseg u v t - w)⁻¹ - (pseg u v t - z)⁻¹)‖ ≤
            ‖w - z‖ / (d ^ 2 / 2) := by simpa using hint
        have hmul := mul_le_mul_of_nonneg_left hint' (norm_nonneg (v - u))
        have hlt2 : ‖w - z‖ < ε * (d ^ 2 / 2) / (‖v - u‖ + 1) := hdw.trans_le (min_le_right _ _)
        have h3 : ‖v - u‖ * (‖w - z‖ / (d ^ 2 / 2)) < ε := by
          have hpos1 : 0 < d ^ 2 / 2 := by positivity
          have hpos2 : 0 < ‖v - u‖ + 1 := by positivity
          have hstep : ‖w - z‖ / (d ^ 2 / 2) < ε / (‖v - u‖ + 1) := by
            rw [div_lt_div_iff₀ hpos1 hpos2]
            have := (lt_div_iff₀ hpos2).mp hlt2
            linarith
          calc ‖v - u‖ * (‖w - z‖ / (d ^ 2 / 2))
              ≤ ‖v - u‖ * (ε / (‖v - u‖ + 1)) := mul_le_mul_of_nonneg_left hstep.le (norm_nonneg _)
            _ < (‖v - u‖ + 1) * (ε / (‖v - u‖ + 1)) :=
                mul_lt_mul_of_pos_right (by linarith) (div_pos hε hpos2)
            _ = ε := mul_div_cancel₀ ε hpos2.ne'
        exact hmul.trans_lt h3
      exact hseg.add (ih.mono (compl_subset_compl.mpr subset_union_right))

private lemma polyInt_inv_eq_zero_on_compl {W : Set ℂ} (hWbdd : Bornology.IsBounded W)
    (hWc_conn : IsConnected Wᶜ) {L : List ℂ} (hL : PolyIn W L) (hclosed : L.head? = L.getLast?) :
    (∀ z ∈ Wᶜ, polyInt (fun w => (w - z)⁻¹) L = 0) ∧
    IsOpen {z ∈ (polyTrace L)ᶜ | polyInt (fun w => (w - z)⁻¹) L = 0} := by
  have hcont := polyInt_inv_continuousOn L
  have htr_comp : IsCompact (polyTrace L) := polyTrace_isCompact L
  have htr_open : IsOpen (polyTrace L)ᶜ := htr_comp.isClosed.isOpen_compl
  have hloc : ∀ z ∈ (polyTrace L)ᶜ, ∃ δ > 0, Metric.ball z δ ⊆ (polyTrace L)ᶜ ∧
      ∀ w ∈ Metric.ball z δ, polyInt (fun x => (x - w)⁻¹) L = polyInt (fun x => (x - z)⁻¹) L := by
    intro z hz
    obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.isOpen_iff.mp htr_open z hz
    obtain ⟨δ₂, hδ₂, hball2⟩ := Metric.continuousOn_iff.mp hcont z hz Real.pi Real.pi_pos
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Metric.ball_subset_ball (min_le_left _ _) |>.trans hball1,
      fun w hw => ?_⟩
    have hw_compl : w ∈ (polyTrace L)ᶜ := hball1 (Metric.ball_subset_ball (min_le_left _ _) hw)
    have hlt : ‖polyInt (fun x => (x - w)⁻¹) L - polyInt (fun x => (x - z)⁻¹) L‖ < Real.pi := by
      simpa only [dist_eq_norm] using hball2 w hw_compl (Metric.ball_subset_ball (min_le_right _ _) hw)
    obtain ⟨kw, hkw⟩ := polyInt_inv_closed_eq_int hclosed hw_compl
    obtain ⟨kz, hkz⟩ := polyInt_inv_closed_eq_int hclosed hz
    rw [hkw, hkz] at hlt ⊢
    have hdiff : (kw : ℂ) * (2 * Real.pi * Complex.I) - (kz : ℂ) * (2 * Real.pi * Complex.I) =
        ((kw - kz : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at hlt
    push_cast at hlt
    have hzero : |(kw - kz : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hkeq : kw = kz := by
      rcases abs_lt.mp hzero with ⟨h1, h2⟩
      have h1' : (-1 : ℤ) < kw - kz := by exact_mod_cast h1
      have h2' : kw - kz < 1 := by exact_mod_cast h2
      omega
    rw [hkeq]
  have hV_open : IsOpen {z ∈ (polyTrace L)ᶜ | polyInt (fun w => (w - z)⁻¹) L = 0} :=
    Metric.isOpen_iff.mpr fun z ⟨hz, hz0⟩ => by
      obtain ⟨δ, hδ, hsub, hconst⟩ := hloc z hz
      exact ⟨δ, hδ, fun w hw => ⟨hsub hw, (hconst w hw).trans hz0⟩⟩
  have hVne_open : IsOpen {z ∈ (polyTrace L)ᶜ | polyInt (fun w => (w - z)⁻¹) L ≠ 0} :=
    Metric.isOpen_iff.mpr fun z ⟨hz, hzne⟩ => by
      obtain ⟨δ, hδ, hsub, hconst⟩ := hloc z hz
      exact ⟨δ, hδ, fun w hw => ⟨hsub hw, by rw [hconst w hw]; exact hzne⟩⟩
  -- Pick a huge point z_big ∈ Wᶜ where norm < π ⇒ integral = 0
  obtain ⟨R0, hR0⟩ := hWbdd.subset_ball (0 : ℂ)
  set R : ℝ := max R0 1 + polyLen L + 1
  have hR_gt : R0 < R := by
    have := polyLen_nonneg L
    have := le_max_left R0 1
    linarith
  have hR_mem : (R : ℂ) ∈ Wᶜ := fun hmem => by
    have hlt : ‖(R : ℂ)‖ < R0 := by simpa [Metric.mem_ball, dist_zero_right] using hR0 hmem
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right R0 1, polyLen_nonneg L])] at hlt
    linarith
  have hsub_tr : Wᶜ ⊆ (polyTrace L)ᶜ := compl_subset_compl.mpr (polyTrace_subset_of_polyIn hL)
  have hR_zero : polyInt (fun w => (w - (R : ℂ))⁻¹) L = 0 := by
    obtain ⟨k, hk⟩ := polyInt_inv_closed_eq_int hclosed (hsub_tr hR_mem)
    have hnorm_le : ‖polyInt (fun w => (w - (R : ℂ))⁻¹) L‖ ≤ polyLen L * (1 / (polyLen L + 1)) := by
      have hpos_len : 0 < polyLen L + 1 := by linarith [polyLen_nonneg L]
      apply polyInt_norm_le (div_nonneg zero_le_one hpos_len.le)
      intro w hw
      have hwW : w ∈ W := polyTrace_subset_of_polyIn hL hw
      have hwlt : ‖w‖ < R0 := by simpa [Metric.mem_ball, dist_zero_right] using hR0 hwW
      have hRpos : 0 < R := by linarith [le_max_right R0 1, polyLen_nonneg L]
      have hdist : polyLen L + 1 ≤ ‖w - (R : ℂ)‖ := by
        have h1 : ‖(R : ℂ)‖ - ‖w‖ ≤ ‖(R : ℂ) - w‖ := norm_sub_norm_le _ _
        rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos] at h1
        have := le_max_left R0 1
        linarith
      rw [norm_inv, one_div]
      exact inv_anti₀ hpos_len hdist
    have hlt1 : ‖polyInt (fun w => (w - (R : ℂ))⁻¹) L‖ < 1 := by
      have hpos : 0 < polyLen L + 1 := by linarith [polyLen_nonneg L]
      have : polyLen L * (1 / (polyLen L + 1)) < 1 := by
        rw [mul_one_div, div_lt_one hpos]; linarith
      exact hnorm_le.trans_lt this
    rw [hk, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at hlt1
    have hk_abs : |(k : ℝ)| < 1 := by nlinarith [Real.pi_gt_three]
    have hk0 : k = 0 := by
      rcases abs_lt.mp hk_abs with ⟨h1, h2⟩
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    rw [hk, hk0, Int.cast_zero, zero_mul]
  refine ⟨fun z hz => ?_, hV_open⟩
  by_contra hne0
  obtain ⟨w, _, hw1, hw2⟩ := hWc_conn.isPreconnected _ _ hV_open hVne_open
    (fun x hx => by by_cases h : polyInt (fun y => (y - x)⁻¹) L = 0; exact Or.inl ⟨hsub_tr hx, h⟩; exact Or.inr ⟨hsub_tr hx, h⟩)
    ⟨(R : ℂ), hR_mem, hsub_tr hR_mem, hR_zero⟩ ⟨z, hz, hsub_tr hz, hne0⟩
  exact hw2.2 hw1.2

private lemma dixon_aux {W : Set ℂ} (hWopen : IsOpen W) (hWbdd : Bornology.IsBounded W)
    (hWc_conn : IsConnected Wᶜ) {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q W)
    {L : List ℂ} (hL : PolyIn W L) (hclosed : L.head? = L.getLast?) :
    ∀ z ∈ Wᶜ, polyInt (fun w => q w / (w - z)) L = 0 := by
  classical
  have htr_sub : polyTrace L ⊆ W := polyTrace_subset_of_polyIn hL
  have htr_comp : IsCompact (polyTrace L) := polyTrace_isCompact L
  obtain ⟨hinv0, hV_open⟩ := polyInt_inv_eq_zero_on_compl hWbdd hWc_conn hL hclosed
  let V : Set ℂ := {z ∈ (polyTrace L)ᶜ | polyInt (fun w => (w - z)⁻¹) L = 0}
  let G : ℂ → ℂ → ℂ := fun z w => if z = w then deriv q w else (q z - q w) / (z - w)
  let h : ℂ → ℂ := fun z => if z ∈ W then polyInt (G z) L else polyInt (fun w => q w / (w - z)) L
  -- Agreement of the two branches on W ∩ V
  have hagree : ∀ z ∈ V, h z = polyInt (fun w => q w / (w - z)) L := by
    intro z hzV
    dsimp only [h]
    split_ifs with hzW
    · have hcongr : ∀ w ∈ polyTrace L, G z w = q z * (z - w)⁻¹ + q w / (w - z) := by
        intro w hw
        have hne : z ≠ w := fun heq => hzV.1 (heq ▸ hw)
        dsimp only [G]; rw [if_neg hne]
        have hne1 : z - w ≠ 0 := sub_ne_zero.mpr hne
        have hne2 : w - z ≠ 0 := sub_ne_zero.mpr hne.symm
        field_simp [hne1, hne2]; ring
      rw [polyInt_congr hcongr]
      have hcont_inv : ContinuousOn (fun w => (z - w)⁻¹) (polyTrace L) :=
        ((continuousOn_const.sub continuousOn_id : ContinuousOn (fun w => z - w) (polyTrace L)).inv₀
          fun w hw => sub_ne_zero.mpr fun heq => by
            have hzw : z = w := heq
            exact hzV.1 (hzw.symm ▸ hw))
      have hcont_q : ContinuousOn q (polyTrace L) := hq.continuousOn.mono htr_sub
      have hcont_r : ContinuousOn (fun w => q w / (w - z)) (polyTrace L) :=
        hcont_q.div (continuousOn_id.sub continuousOn_const) fun w hw => sub_ne_zero.mpr fun heq => hzV.1 (heq ▸ hw)
      have hcont_c : ContinuousOn (fun w => q z * (z - w)⁻¹) (polyTrace L) :=
        continuousOn_const.mul hcont_inv
      rw [polyInt_add hcont_c hcont_r, polyInt_const_mul]
      have hneg : polyInt (fun w => (z - w)⁻¹) L = -polyInt (fun w => (w - z)⁻¹) L := by
        have h1 : ∀ w ∈ polyTrace L, (z - w)⁻¹ = (-1 : ℂ) * (w - z)⁻¹ := fun w _ => by
          rw [← neg_sub, inv_neg]; ring
        rw [polyInt_congr h1, polyInt_const_mul]; ring
      rw [hneg, hzV.2, neg_zero, mul_zero, zero_add]
    · rfl
  -- Differentiability on V
  have hdiff_V : ∀ z₀ ∈ V, DifferentiableAt ℂ h z₀ := by
    intro z₀ hz₀
    have hseg_diff : ∀ u v : ℂ, SegIn W u v → pseg u v '' Icc (0 : ℝ) 1 ⊆ polyTrace L →
        DifferentiableAt ℂ (fun z => segInt (fun w => q w / (w - z)) u v) z₀ := by
      intro u v huv hsub_tr
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
        (continuous_norm.comp_continuousOn ((pseg_cont u v).sub continuousOn_const))
      set d : ℝ := ‖pseg u v t₀ - z₀‖
      have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr fun h0 => hz₀.1 (hsub_tr ⟨t₀, ht₀, h0⟩))
      obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
        (continuous_norm.comp_continuousOn (hq.continuousOn.comp (pseg_cont u v) huv))).isBounded.subset_ball (0 : ℝ)
      set C : ℝ := max (|M| + 1) 1
      have hq_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖q (pseg u v t)‖ ≤ C := fun t ht => by
        have h1 : ‖q (pseg u v t)‖ ∈ Metric.ball (0 : ℝ) M := hM ⟨t, ht, rfl⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
        exact le_trans (h1.le.trans (le_abs_self M)) (by linarith [le_max_left (|M| + 1) 1])
      have hdist_lo : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.ball z₀ (d / 2), d / 2 ≤ ‖pseg u v t - z‖ := by
        intro t ht z hz
        have h1 : d ≤ ‖pseg u v t - z₀‖ := hmin ht
        have h2 : ‖pseg u v t - z₀‖ ≤ ‖pseg u v t - z‖ + ‖z - z₀‖ := by
          have heq : pseg u v t - z₀ = (pseg u v t - z) + (z - z₀) := by ring
          rw [heq]; exact norm_add_le _ _
        have h3 : ‖z - z₀‖ < d / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith
      have hF_cont : ∀ z ∈ Metric.ball z₀ (d / 2),
          ContinuousOn (fun t : ℝ => q (pseg u v t) / (pseg u v t - z)) (Icc 0 1) := fun z hz =>
        (hq.continuousOn.comp (pseg_cont u v) huv).div ((pseg_cont u v).sub continuousOn_const)
          fun t ht => norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hdist_lo t ht z hz))
      have hF'_cont : ContinuousOn (fun t : ℝ => q (pseg u v t) / (pseg u v t - z₀) ^ 2) (Icc 0 1) :=
        (hq.continuousOn.comp (pseg_cont u v) huv).div
          (((pseg_cont u v).sub continuousOn_const).pow 2)
          fun t ht => pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le (by positivity)
            (hdist_lo t ht z₀ (Metric.mem_ball_self (by positivity)))))
      have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := MeasureTheory.volume)
        (F := fun z t => q (pseg u v t) / (pseg u v t - z))
        (F' := fun z t => q (pseg u v t) / (pseg u v t - z) ^ 2)
        (bound := fun _ => C / (d / 2) ^ 2)
        (s := Metric.ball z₀ (d / 2))
        (Metric.ball_mem_nhds z₀ (by positivity))
        (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ (by positivity)) fun z hz =>
          (hF_cont z hz).mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
            |>.aestronglyMeasurable measurableSet_uIoc)
        ((hF_cont z₀ (Metric.mem_ball_self (by positivity))).intervalIntegrable_of_Icc zero_le_one)
        ((hF'_cont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
        (Filter.Eventually.of_forall fun t ht z hz => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
          rw [norm_div, norm_pow]
          have hden : (d / 2) ^ 2 ≤ ‖pseg u v t - z‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hdist_lo t ht' z hz) 2
          exact div_le_div₀ (by linarith [le_max_right (|M| + 1) 1]) (hq_le t ht') (by positivity) hden)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun t ht z hz => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
          have hne : pseg u v t - z ≠ 0 :=
            norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hdist_lo t ht' z hz))
          have hsub_d : HasDerivAt (fun x : ℂ => pseg u v t - x) (-1) z := by
            have h1 := (hasDerivAt_const z (pseg u v t)).sub (hasDerivAt_id z)
            have hd : (0 : ℂ) - 1 = -1 := by ring
            rw [← hd]; exact h1
          have hd1 := (hasDerivAt_const z (q (pseg u v t))).div hsub_d hne
          have hd : (0 * (pseg u v t - z) - q (pseg u v t) * -1) / (pseg u v t - z) ^ 2 =
              q (pseg u v t) / (pseg u v t - z) ^ 2 := by ring
          rw [← hd]; exact hd1)
      exact (hleib.2.const_mul (v - u)).differentiableAt
    have hpoly_diff : ∀ M : List ℂ, PolyIn W M → polyTrace M ⊆ polyTrace L →
        DifferentiableAt ℂ (fun z => polyInt (fun w => q w / (w - z)) M) z₀ := by
      intro M hM hMsub
      induction M with
      | nil => simp [polyInt, differentiableAt_const]
      | cons u rest ih =>
        cases rest with
        | nil => simp [polyInt, differentiableAt_const]
        | cons v rest' =>
          exact (hseg_diff u v hM.1 (subset_union_left.trans hMsub)).add
            (ih hM.2 (subset_union_right.trans hMsub))
    have hev : h =ᶠ[nhds z₀] fun z => polyInt (fun w => q w / (w - z)) L :=
      Filter.eventually_of_mem (hV_open.mem_nhds hz₀) hagree
    exact (hpoly_diff L hL Subset.rfl).congr_of_eventuallyEq hev
  -- Differentiability on W
  have hdiff_W : ∀ z₀ ∈ W, DifferentiableAt ℂ h z₀ := by
    intro z₀ hz₀
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hWopen z₀ hz₀
    set r : ℝ := r₂ / 4
    have hr : 0 < r := by positivity
    have hcb_sub : Metric.closedBall z₀ (2 * r) ⊆ W := fun x hx =>
      hball₂ (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by dsimp only [r]; linarith)))
    have hq' : DifferentiableOn ℂ (deriv q) W := hq.deriv hWopen
    have hq'' : DifferentiableOn ℂ (deriv (deriv q)) W := hq'.deriv hWopen
    have hG_int : ∀ z ∈ Metric.closedBall z₀ (2 * r), ∀ w ∈ Metric.closedBall z₀ (2 * r),
        G z w = ∫ s in (0 : ℝ)..1, deriv q (w + (s : ℂ) * (z - w)) := by
      intro z hz w hw
      by_cases hzw : z = w
      · subst hzw; dsimp only [G]; simp
      · dsimp only [G]; rw [if_neg hzw]
        have hseg_cb : ∀ s ∈ Icc (0 : ℝ) 1, w + (s : ℂ) * (z - w) ∈ Metric.closedBall z₀ (2 * r) := by
          intro s hs
          have hconv := convex_closedBall z₀ (2 * r) hw hz (sub_nonneg.mpr hs.2) hs.1 (by ring)
          have heq : (1 - s) • w + s • z = w + (s : ℂ) * (z - w) := by
            simp [Complex.real_smul]; ring
          rwa [← heq]
        have hderiv_s : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => q (w + (s : ℂ) * (z - w)))
              (deriv q (w + (s : ℂ) * (z - w)) * (z - w)) s := by
          intro s hs
          rw [Set.uIcc_of_le zero_le_one] at hs
          have hlin : HasDerivAt (fun s : ℝ => w + (s : ℂ) * (z - w)) (z - w) s := by
            have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
            have h2 := (hasDerivAt_const s w).add (h1.mul_const (z - w))
            have hd : (0 : ℂ) + 1 * (z - w) = z - w := by ring
            rw [hd] at h2; exact h2
          have hqd : HasDerivAt q (deriv q (w + (s : ℂ) * (z - w))) (w + (s : ℂ) * (z - w)) :=
            (hq.differentiableAt (hWopen.mem_nhds (hcb_sub (hseg_cb s hs)))).hasDerivAt
          have hcomp := (hqd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hlin
          have hd : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv q (w + (s : ℂ) * (z - w)))).restrictScalars ℝ (z - w) =
              deriv q (w + (s : ℂ) * (z - w)) * (z - w) := by simp [mul_comm]
          rw [← hd]; exact hcomp
        have hc_s : ContinuousOn (fun s : ℝ => deriv q (w + (s : ℂ) * (z - w)) * (z - w)) (Icc 0 1) :=
          (hq'.continuousOn.comp (by fun_prop) fun s hs => hcb_sub (hseg_cb s hs)).mul continuousOn_const
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s
          (hc_s.intervalIntegrable_of_Icc zero_le_one)
        have h1 : w + ((1 : ℝ) : ℂ) * (z - w) = z := by push_cast; ring
        have h0 : w + ((0 : ℝ) : ℂ) * (z - w) = w := by push_cast; ring
        rw [h1, h0, intervalIntegral.integral_mul_const] at hftc
        exact ((eq_div_iff (sub_ne_zero.mpr hzw)).mpr hftc).symm
    -- Uniform bounds on q, deriv q, deriv (deriv q)
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall z₀ (2 * r) |>.union htr_comp |>.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hq.continuousOn.mono (union_subset hcb_sub htr_sub)))).isBounded.subset_ball (0 : ℝ)
    obtain ⟨M1, hM1⟩ := (isCompact_closedBall z₀ (2 * r) |>.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hq'.continuousOn.mono hcb_sub))).isBounded.subset_ball (0 : ℝ)
    obtain ⟨M2, hM2⟩ := (isCompact_closedBall z₀ (2 * r) |>.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hq''.continuousOn.mono hcb_sub))).isBounded.subset_ball (0 : ℝ)
    obtain ⟨Mtr, hMtr⟩ := htr_comp.isBounded.subset_ball z₀
    set C0 : ℝ := max (|M0| + 1) 1
    set C1 : ℝ := max (|M1| + 1) 1
    set C2 : ℝ := max (|M2| + 1) 1
    set Ctr : ℝ := max (|Mtr| + 1) 1
    have hq_bd : ∀ w ∈ Metric.closedBall z₀ (2 * r) ∪ polyTrace L, ‖q w‖ ≤ C0 := fun w hw => by
      have h1 : ‖q w‖ ∈ Metric.ball (0 : ℝ) M0 := hM0 ⟨w, hw, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact le_trans (h1.le.trans (le_abs_self M0)) (by linarith [le_max_left (|M0| + 1) 1])
    have hq'_bd : ∀ w ∈ Metric.closedBall z₀ (2 * r), ‖deriv q w‖ ≤ C1 := fun w hw => by
      have h1 : ‖deriv q w‖ ∈ Metric.ball (0 : ℝ) M1 := hM1 ⟨w, hw, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact le_trans (h1.le.trans (le_abs_self M1)) (by linarith [le_max_left (|M1| + 1) 1])
    have hq''_bd : ∀ w ∈ Metric.closedBall z₀ (2 * r), ‖deriv (deriv q) w‖ ≤ C2 := fun w hw => by
      have h1 : ‖deriv (deriv q) w‖ ∈ Metric.ball (0 : ℝ) M2 := hM2 ⟨w, hw, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact le_trans (h1.le.trans (le_abs_self M2)) (by linarith [le_max_left (|M2| + 1) 1])
    have htr_bd : ∀ w ∈ polyTrace L, ‖w - z₀‖ ≤ Ctr := fun w hw => by
      have h1 : dist w z₀ < Mtr := Metric.mem_ball.mp (hMtr hw)
      rw [dist_eq_norm] at h1
      exact le_trans (h1.le.trans (le_abs_self Mtr)) (by linarith [le_max_left (|Mtr| + 1) 1])
    -- Derivative G' z w on ball z₀ r × polyTrace L
    let G' : ℂ → ℂ → ℂ := fun z w =>
      if w ∈ Metric.closedBall z₀ (2 * r) then
        ∫ s in (0 : ℝ)..1, (s : ℂ) * deriv (deriv q) (w + (s : ℂ) * (z - w))
      else
        (deriv q z * (z - w) - (q z - q w)) / (z - w) ^ 2
    have hG_hasDeriv : ∀ w ∈ polyTrace L, ∀ z ∈ Metric.ball z₀ r,
        HasDerivAt (fun x => G x w) (G' z w) z := by
      intro w hw z hz
      have hz_cb : z ∈ Metric.closedBall z₀ (2 * r) :=
        Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by linarith))
      by_cases hw_cb : w ∈ Metric.closedBall z₀ (2 * r)
      · dsimp only [G']; rw [if_pos hw_cb]
        have hball_sub : Metric.ball z₀ r ⊆ Metric.closedBall z₀ (2 * r) := fun x hx =>
          Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le.trans (by linarith))
        have hev : (fun x => G x w) =ᶠ[nhds z]
            fun x => ∫ s in (0 : ℝ)..1, deriv q (w + (s : ℂ) * (x - w)) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun x hx =>
            hG_int x (hball_sub hx) w hw_cb
        have hseg_cb : ∀ x ∈ Metric.ball z₀ r, ∀ s ∈ Icc (0 : ℝ) 1,
            w + (s : ℂ) * (x - w) ∈ Metric.closedBall z₀ (2 * r) := fun x hx s hs => by
          have hconv := convex_closedBall z₀ (2 * r) hw_cb (hball_sub hx) (sub_nonneg.mpr hs.2) hs.1 (by ring)
          have heq : (1 - s) • w + s • x = w + (s : ℂ) * (x - w) := by
            simp [Complex.real_smul]; ring
          rwa [← heq]
        have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := MeasureTheory.volume)
          (F := fun x s => deriv q (w + (s : ℂ) * (x - w)))
          (F' := fun x s => (s : ℂ) * deriv (deriv q) (w + (s : ℂ) * (x - w)))
          (bound := fun _ => C2)
          (s := Metric.ball z₀ r)
          (Metric.isOpen_ball.mem_nhds hz)
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun x hx =>
            ((hq'.continuousOn.comp (by fun_prop) fun s hs => hcb_sub (hseg_cb x hx s hs)).mono
              (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
          ((hq'.continuousOn.comp (by fun_prop) fun s hs => hcb_sub (hseg_cb z hz s hs)).intervalIntegrable_of_Icc zero_le_one)
          (((Complex.continuous_ofReal.continuousOn.mul (hq''.continuousOn.comp (by fun_prop) fun s hs => hcb_sub (hseg_cb z hz s hs))).mono
            (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
          (Filter.Eventually.of_forall fun s hs x hx => by
            rw [Set.uIoc_of_le zero_le_one] at hs
            have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs'.1]
            calc s * ‖deriv (deriv q) (w + (s : ℂ) * (x - w))‖
                ≤ 1 * C2 := mul_le_mul hs'.2 (hq''_bd _ (hseg_cb x hx s hs')) (norm_nonneg _) zero_le_one
              _ = C2 := one_mul C2)
          intervalIntegrable_const
          (Filter.Eventually.of_forall fun s hs x hx => by
            rw [Set.uIoc_of_le zero_le_one] at hs
            have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
            have hlin : HasDerivAt (fun x : ℂ => w + (s : ℂ) * (x - w)) (s : ℂ) x := by
              have h1 := (hasDerivAt_const x w).add
                (((hasDerivAt_id x).sub (hasDerivAt_const x w)).const_mul (s : ℂ))
              have hd : (0 : ℂ) + (s : ℂ) * (1 - 0) = (s : ℂ) := by ring
              rw [hd] at h1; exact h1
            have hq'd : HasDerivAt (deriv q) (deriv (deriv q) (w + (s : ℂ) * (x - w)))
                (w + (s : ℂ) * (x - w)) :=
              (hq'.differentiableAt (hWopen.mem_nhds (hcb_sub (hseg_cb x hx s hs')))).hasDerivAt
            have hcomp := hq'd.comp x hlin
            have hd : deriv (deriv q) (w + (s : ℂ) * (x - w)) * (s : ℂ) =
                (s : ℂ) * deriv (deriv q) (w + (s : ℂ) * (x - w)) := mul_comm _ _
            rw [← hd]; exact hcomp)
        exact hleib.2.congr_of_eventuallyEq hev
      · dsimp only [G']; rw [if_neg hw_cb]
        have hdist : ∀ x ∈ Metric.ball z₀ r, r < ‖x - w‖ := fun x hx => by
          have hw_gt : 2 * r < ‖w - z₀‖ := by
            rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb; exact lt_of_not_ge hw_cb
          have hx_lt : ‖x - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
          have htri : ‖w - z₀‖ ≤ ‖w - x‖ + ‖x - z₀‖ := by
            have heq : w - z₀ = (w - x) + (x - z₀) := by ring
            rw [heq]; exact norm_add_le _ _
          rw [norm_sub_rev w x] at htri; linarith
        have hev : (fun x => G x w) =ᶠ[nhds z] fun x => (q x - q w) / (x - w) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun x hx => by
            dsimp only [G]
            have hne : x ≠ w := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans (hdist x hx)))
            rw [if_neg hne]
        have hqd : HasDerivAt q (deriv q z) z :=
          (hq.differentiableAt (hWopen.mem_nhds (hcb_sub hz_cb))).hasDerivAt
        have hnum : HasDerivAt (fun x => q x - q w) (deriv q z) z := by
          have h1 := hqd.sub (hasDerivAt_const z (q w))
          have hd : deriv q z - 0 = deriv q z := sub_zero _
          rw [← hd]; exact h1
        have hden : HasDerivAt (fun x => x - w) 1 z := by
          have h1 := (hasDerivAt_id z).sub (hasDerivAt_const z w)
          have hd : (1 : ℂ) - 0 = 1 := sub_zero _
          rw [← hd]; exact h1
        have hdiv := hnum.div hden (norm_pos_iff.mp (hr.trans (hdist z hz)))
        have hdiv' : HasDerivAt (fun x => (q x - q w) / (x - w))
            ((deriv q z * (z - w) - (q z - q w)) / (z - w) ^ 2) z := by
          have hd : (deriv q z * (z - w) - (q z - q w) * 1) / (z - w) ^ 2 =
              (deriv q z * (z - w) - (q z - q w)) / (z - w) ^ 2 := by ring
          rw [← hd]; exact hdiv
        exact hdiv'.congr_of_eventuallyEq hev
    set B : ℝ := max C2 ((C1 * (r + Ctr) + 2 * C0) / r ^ 2)
    have hG'_bd : ∀ w ∈ polyTrace L, ∀ z ∈ Metric.ball z₀ r, ‖G' z w‖ ≤ B := by
      intro w hw z hz
      have hz_cb : z ∈ Metric.closedBall z₀ (2 * r) :=
        Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by linarith))
      dsimp only [G']
      split_ifs with hw_cb
      · refine le_trans ?_ (le_max_left _ _)
        have hint : ‖∫ s in (0 : ℝ)..1, (s : ℂ) * deriv (deriv q) (w + (s : ℂ) * (z - w))‖ ≤
            C2 * |(1 : ℝ) - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro s hs
          rw [Set.uIoc_of_le zero_le_one] at hs
          have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
          have hmem : w + (s : ℂ) * (z - w) ∈ Metric.closedBall z₀ (2 * r) := by
            have hconv := convex_closedBall z₀ (2 * r) hw_cb hz_cb (sub_nonneg.mpr hs'.2) hs'.1 (by ring)
            have heq : (1 - s) • w + s • z = w + (s : ℂ) * (z - w) := by
              simp [Complex.real_smul]; ring
            rwa [← heq]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs'.1]
          calc s * ‖deriv (deriv q) (w + (s : ℂ) * (z - w))‖
              ≤ 1 * C2 := mul_le_mul hs'.2 (hq''_bd _ hmem) (norm_nonneg _) zero_le_one
            _ = C2 := one_mul C2
        simpa using hint
      · refine le_trans ?_ (le_max_right _ _)
        have hw_gt : 2 * r < ‖w - z₀‖ := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb; exact lt_of_not_ge hw_cb
        have hz_lt : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hzw_lo : r < ‖z - w‖ := by
          have htri : ‖w - z₀‖ ≤ ‖w - z‖ + ‖z - z₀‖ := by
            have heq : w - z₀ = (w - z) + (z - z₀) := by ring
            rw [heq]; exact norm_add_le _ _
          rw [norm_sub_rev w z] at htri; linarith
        have hzw_hi : ‖z - w‖ ≤ r + Ctr := by
          have htri : ‖z - w‖ ≤ ‖z - z₀‖ + ‖z₀ - w‖ := by
            have heq : z - w = (z - z₀) + (z₀ - w) := by ring
            rw [heq]; exact norm_add_le _ _
          rw [norm_sub_rev z₀ w] at htri
          linarith [htr_bd w hw]
        rw [norm_div, norm_pow]
        have hnum : ‖deriv q z * (z - w) - (q z - q w)‖ ≤ C1 * (r + Ctr) + 2 * C0 := by
          have h1 : ‖deriv q z * (z - w)‖ ≤ C1 * (r + Ctr) := by
            rw [norm_mul]
            exact mul_le_mul (hq'_bd z hz_cb) hzw_hi (norm_nonneg _) (by positivity)
          have h2 : ‖q z - q w‖ ≤ 2 * C0 := by
            calc ‖q z - q w‖ ≤ ‖q z‖ + ‖q w‖ := norm_sub_le _ _
              _ ≤ C0 + C0 := add_le_add (hq_bd z (Or.inl hz_cb)) (hq_bd w (Or.inr hw))
              _ = 2 * C0 := by ring
          exact (norm_sub_le _ _).trans (add_le_add h1 h2)
        have hden : r ^ 2 ≤ ‖z - w‖ ^ 2 := pow_le_pow_left₀ hr.le hzw_lo.le 2
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
    -- Segment differentiability at z₀ via Leibniz rule
    have hseg_diff : ∀ u v : ℂ, SegIn W u v → pseg u v '' Icc (0 : ℝ) 1 ⊆ polyTrace L →
        DifferentiableAt ℂ (fun z => segInt (G z) u v) z₀ := by
      intro u v huv hsub_tr
      have hpseg_cont : Continuous (pseg u v) := by unfold pseg; fun_prop
      have hG_cont_w : ∀ z ∈ Metric.ball z₀ r, ContinuousOn (fun t => G z (pseg u v t)) (Icc 0 1) := by
        intro z hz
        have hz_cb : z ∈ Metric.closedBall z₀ (2 * r) :=
          Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by linarith))
        intro t ht
        by_cases hzt : pseg u v t ∈ Metric.ball z₀ (2 * r)
        · -- Continuous at t because near t, pseg u v s ∈ closedBall z₀ (2r) and G z w = ∫ deriv q
          have hopen_t : IsOpen {s : ℝ | pseg u v s ∈ Metric.ball z₀ (2 * r)} :=
            Metric.isOpen_ball.preimage hpseg_cont
          have hball_t : {s : ℝ | pseg u v s ∈ Metric.ball z₀ (2 * r)} ∈ nhds t :=
            hopen_t.mem_nhds hzt
          have hcont_int : ContinuousAt (fun s : ℝ => ∫ σ in (0 : ℝ)..1,
              deriv q (pseg u v s + (σ : ℂ) * (z - pseg u v s))) t := by
            rw [Metric.continuousAt_iff]
            intro ε hε
            have huc := (isCompact_closedBall z₀ (2 * r)).uniformContinuousOn_of_continuous
              (hq'.continuousOn.mono hcb_sub)
            rw [Metric.uniformContinuousOn_iff] at huc
            obtain ⟨δ₁, hδ₁, hdist1⟩ := huc (ε / 2) (by positivity)
            obtain ⟨δ₂, hδ₂, hball_s⟩ := Metric.isOpen_iff.mp hopen_t t hzt
            obtain ⟨δ₃, hδ₃, hcont_p⟩ := Metric.continuousAt_iff.mp hpseg_cont.continuousAt δ₁ hδ₁
            refine ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, fun s hs => ?_⟩
            have hs_cb : pseg u v s ∈ Metric.closedBall z₀ (2 * r) :=
              Metric.ball_subset_closedBall (hball_s (lt_of_lt_of_le hs (min_le_left _ _)))
            have ht_cb : pseg u v t ∈ Metric.closedBall z₀ (2 * r) :=
              Metric.ball_subset_closedBall hzt
            have hp_lt : ‖pseg u v s - pseg u v t‖ < δ₁ := by
              simpa only [dist_eq_norm] using hcont_p (lt_of_lt_of_le hs (min_le_right _ _))
            have hconv_mem : ∀ w ∈ Metric.closedBall z₀ (2 * r), ∀ σ ∈ Icc (0 : ℝ) 1,
                w + (σ : ℂ) * (z - w) ∈ Metric.closedBall z₀ (2 * r) := fun w hw σ hσ => by
              have hcv := convex_closedBall z₀ (2 * r) hw hz_cb (sub_nonneg.mpr hσ.2) hσ.1 (by ring)
              have heq : (1 - σ) • w + σ • z = w + (σ : ℂ) * (z - w) := by
                simp [Complex.real_smul]; ring
              rwa [← heq]
            have hsub_i : (∫ σ in (0 : ℝ)..1, deriv q (pseg u v s + (σ : ℂ) * (z - pseg u v s))) -
                (∫ σ in (0 : ℝ)..1, deriv q (pseg u v t + (σ : ℂ) * (z - pseg u v t))) =
                ∫ σ in (0 : ℝ)..1, (deriv q (pseg u v s + (σ : ℂ) * (z - pseg u v s)) -
                  deriv q (pseg u v t + (σ : ℂ) * (z - pseg u v t))) := by
              rw [intervalIntegral.integral_sub]
              · exact (hq'.continuousOn.comp (by fun_prop) fun σ hσ =>
                  hcb_sub (hconv_mem _ hs_cb σ hσ)).intervalIntegrable_of_Icc zero_le_one
              · exact (hq'.continuousOn.comp (by fun_prop) fun σ hσ =>
                  hcb_sub (hconv_mem _ ht_cb σ hσ)).intervalIntegrable_of_Icc zero_le_one
            rw [dist_eq_norm, hsub_i]
            have hle : ‖∫ σ in (0 : ℝ)..1, (deriv q (pseg u v s + (σ : ℂ) * (z - pseg u v s)) -
                deriv q (pseg u v t + (σ : ℂ) * (z - pseg u v t)))‖ ≤ (ε / 2) * |(1 : ℝ) - 0| := by
              apply intervalIntegral.norm_integral_le_of_norm_le_const
              intro σ hσ
              rw [Set.uIoc_of_le zero_le_one] at hσ
              have hσ' : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
              have hd_arg : dist (pseg u v s + (σ : ℂ) * (z - pseg u v s))
                  (pseg u v t + (σ : ℂ) * (z - pseg u v t)) < δ₁ := by
                rw [dist_eq_norm]
                have heq : (pseg u v s + (σ : ℂ) * (z - pseg u v s)) -
                    (pseg u v t + (σ : ℂ) * (z - pseg u v t)) =
                    ((1 - σ : ℝ) : ℂ) * (pseg u v s - pseg u v t) := by push_cast; ring
                rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hσ'.2)]
                calc (1 - σ) * ‖pseg u v s - pseg u v t‖ ≤ 1 * ‖pseg u v s - pseg u v t‖ :=
                      mul_le_mul_of_nonneg_right (by linarith [hσ'.1]) (norm_nonneg _)
                  _ < δ₁ := by linarith
              rw [← dist_eq_norm]
              exact (hdist1 _ (hconv_mem _ hs_cb σ hσ') _ (hconv_mem _ ht_cb σ hσ') hd_arg).le
            have hle' : ‖∫ σ in (0 : ℝ)..1, (deriv q (pseg u v s + (σ : ℂ) * (z - pseg u v s)) -
                deriv q (pseg u v t + (σ : ℂ) * (z - pseg u v t)))‖ ≤ ε / 2 := by simpa using hle
            linarith
          have hev_t : (fun s => G z (pseg u v s)) =ᶠ[nhds t]
              fun s => ∫ σ in (0 : ℝ)..1, deriv q (pseg u v s + (σ : ℂ) * (z - pseg u v s)) :=
            Filter.eventually_of_mem hball_t fun s hs => hG_int z hz_cb _ (Metric.ball_subset_closedBall hs)
          exact (hcont_int.congr hev_t.symm).continuousWithinAt
        · -- pseg u v t ∉ ball z₀ (2r), so ‖pseg u v t - z‖ > r > 0!
          have hne_t : z - pseg u v t ≠ 0 := by
            have h1 : 2 * r ≤ ‖pseg u v t - z₀‖ := by
              rw [Metric.mem_ball, dist_eq_norm] at hzt; exact le_of_not_gt hzt
            have h2 : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            have htri : ‖pseg u v t - z₀‖ ≤ ‖pseg u v t - z‖ + ‖z - z₀‖ := by
              have heq : pseg u v t - z₀ = (pseg u v t - z) + (z - z₀) := by ring
              rw [heq]; exact norm_add_le _ _
            rw [norm_sub_rev (pseg u v t) z] at htri
            exact norm_pos_iff.mp (by linarith)
          have hopen_ne : IsOpen {s : ℝ | z ≠ pseg u v s} := by
            have heq : {s : ℝ | z ≠ pseg u v s} = pseg u v ⁻¹' ({z}ᶜ : Set ℂ) := by
              ext s; simp [ne_comm]
            rw [heq]; exact isOpen_compl_singleton.preimage hpseg_cont
          have hev_t : (fun s => G z (pseg u v s)) =ᶠ[nhds t]
              fun s => (q z - q (pseg u v s)) / (z - pseg u v s) :=
            Filter.eventually_of_mem (hopen_ne.mem_nhds (sub_ne_zero.mp hne_t)) fun s hs => by
              dsimp only [G]; rw [if_neg hs]
          have hcont_rat : ContinuousWithinAt (fun s => (q z - q (pseg u v s)) / (z - pseg u v s)) (Icc 0 1) t :=
            (continuousWithinAt_const.sub ((hq.continuousOn.comp (pseg_cont u v) huv) t ht)).div
              (continuousWithinAt_const.sub ((pseg_cont u v) t ht)) hne_t
          exact hcont_rat.congr_of_eventuallyEq (hev_t.filter_mono nhdsWithin_le_nhds)
            (by dsimp only [G]; rw [if_neg (sub_ne_zero.mp hne_t)])
      -- AEStronglyMeasurable of t ↦ G' z₀ (pseg u v t) on Ioc 0 1 via piecewise on closed set K₁
      let K₁ : Set ℝ := {t : ℝ | pseg u v t ∈ Metric.closedBall z₀ (2 * r)}
      have hK₁_meas : MeasurableSet K₁ :=
        (Metric.isClosed_closedBall.preimage hpseg_cont).measurableSet
      have hpart1 : ContinuousOn (fun t : ℝ =>
          ∫ σ in (0 : ℝ)..1, (σ : ℂ) * deriv (deriv q) (pseg u v t + (σ : ℂ) * (z₀ - pseg u v t))) K₁ := by
        rw [Metric.continuousOn_iff]
        intro t ht ε hε
        have huc := (isCompact_closedBall z₀ (2 * r)).uniformContinuousOn_of_continuous
          (hq''.continuousOn.mono hcb_sub)
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δ₁, hδ₁, hdist1⟩ := huc (ε / 2) (by positivity)
        obtain ⟨δ₂, hδ₂, hcont_p⟩ := Metric.continuousAt_iff.mp hpseg_cont.continuousAt δ₁ hδ₁
        refine ⟨δ₂, hδ₂, fun s hs hts => ?_⟩
        have hp_lt : ‖pseg u v s - pseg u v t‖ < δ₁ := by
          simpa only [dist_eq_norm] using hcont_p hts
        have hconv_mem : ∀ w ∈ Metric.closedBall z₀ (2 * r), ∀ σ ∈ Icc (0 : ℝ) 1,
            w + (σ : ℂ) * (z₀ - w) ∈ Metric.closedBall z₀ (2 * r) := fun w hw σ hσ => by
          have hcv := convex_closedBall z₀ (2 * r) hw (Metric.mem_closedBall_self (by positivity))
            (sub_nonneg.mpr hσ.2) hσ.1 (by ring)
          have heq : (1 - σ) • w + σ • z₀ = w + (σ : ℂ) * (z₀ - w) := by
            simp [Complex.real_smul]; ring
          rwa [← heq]
        have hsub_i : (∫ σ in (0 : ℝ)..1, (σ : ℂ) * deriv (deriv q) (pseg u v s + (σ : ℂ) * (z₀ - pseg u v s))) -
            (∫ σ in (0 : ℝ)..1, (σ : ℂ) * deriv (deriv q) (pseg u v t + (σ : ℂ) * (z₀ - pseg u v t))) =
            ∫ σ in (0 : ℝ)..1, (σ : ℂ) * (deriv (deriv q) (pseg u v s + (σ : ℂ) * (z₀ - pseg u v s)) -
              deriv (deriv q) (pseg u v t + (σ : ℂ) * (z₀ - pseg u v t))) := by
          rw [← intervalIntegral.integral_sub]
          · congr 1; ext σ; ring
          · exact (Complex.continuous_ofReal.continuousOn.mul (hq''.continuousOn.comp (by fun_prop) fun σ hσ =>
              hcb_sub (hconv_mem _ hs σ hσ))).intervalIntegrable_of_Icc zero_le_one
          · exact (Complex.continuous_ofReal.continuousOn.mul (hq''.continuousOn.comp (by fun_prop) fun σ hσ =>
              hcb_sub (hconv_mem _ ht σ hσ))).intervalIntegrable_of_Icc zero_le_one
        rw [dist_eq_norm, hsub_i]
        have hle : ‖∫ σ in (0 : ℝ)..1, (σ : ℂ) * (deriv (deriv q) (pseg u v s + (σ : ℂ) * (z₀ - pseg u v s)) -
            deriv (deriv q) (pseg u v t + (σ : ℂ) * (z₀ - pseg u v t)))‖ ≤ (ε / 2) * |(1 : ℝ) - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro σ hσ
          rw [Set.uIoc_of_le zero_le_one] at hσ
          have hσ' : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
          have hd_arg : dist (pseg u v s + (σ : ℂ) * (z₀ - pseg u v s))
              (pseg u v t + (σ : ℂ) * (z₀ - pseg u v t)) < δ₁ := by
            rw [dist_eq_norm]
            have heq : (pseg u v s + (σ : ℂ) * (z₀ - pseg u v s)) -
                (pseg u v t + (σ : ℂ) * (z₀ - pseg u v t)) =
                ((1 - σ : ℝ) : ℂ) * (pseg u v s - pseg u v t) := by push_cast; ring
            rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hσ'.2)]
            calc (1 - σ) * ‖pseg u v s - pseg u v t‖ ≤ 1 * ‖pseg u v s - pseg u v t‖ :=
                  mul_le_mul_of_nonneg_right (by linarith [hσ'.1]) (norm_nonneg _)
              _ < δ₁ := by linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ'.1]
          have hnd : ‖deriv (deriv q) (pseg u v s + (σ : ℂ) * (z₀ - pseg u v s)) -
              deriv (deriv q) (pseg u v t + (σ : ℂ) * (z₀ - pseg u v t))‖ ≤ ε / 2 := by
            rw [← dist_eq_norm]
            exact (hdist1 _ (hconv_mem _ hs σ hσ') _ (hconv_mem _ ht σ hσ') hd_arg).le
          calc σ * ‖deriv (deriv q) _ - deriv (deriv q) _‖
              ≤ 1 * (ε / 2) := mul_le_mul hσ'.2 hnd (norm_nonneg _) zero_le_one
            _ = ε / 2 := one_mul _
        have hle' : ‖∫ σ in (0 : ℝ)..1, (σ : ℂ) * (deriv (deriv q) (pseg u v s + (σ : ℂ) * (z₀ - pseg u v s)) -
            deriv (deriv q) (pseg u v t + (σ : ℂ) * (z₀ - pseg u v t)))‖ ≤ ε / 2 := by simpa using hle
        linarith
      have hpart2 : ContinuousOn (fun t : ℝ =>
          (deriv q z₀ * (z₀ - pseg u v t) - (q z₀ - q (pseg u v t))) / (z₀ - pseg u v t) ^ 2)
          (Icc 0 1 ∩ K₁ᶜ) := by
        have hsub1 : Icc (0 : ℝ) 1 ∩ K₁ᶜ ⊆ Icc 0 1 := inter_subset_left
        have hq_c := (hq.continuousOn.comp (pseg_cont u v) huv).mono hsub1
        have hp_c := (pseg_cont u v).mono hsub1
        refine ((continuousOn_const.mul (continuousOn_const.sub hp_c)).sub
          (continuousOn_const.sub hq_c)).div ((continuousOn_const.sub hp_c).pow 2) fun t ht => ?_
        apply pow_ne_zero 2
        have hnot : ¬ ‖pseg u v t - z₀‖ ≤ 2 * r := by
          have := ht.2; simpa [K₁, Metric.mem_closedBall, dist_eq_norm] using this
        rw [← norm_ne_zero_iff, norm_sub_rev]; linarith
      have hG'_meas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => G' z₀ (pseg u v t))
          (MeasureTheory.volume.restrict (Set.uIoc 0 1)) := by
        have hpw : (fun t : ℝ => G' z₀ (pseg u v t)) =
            Set.piecewise K₁
              (fun t => ∫ σ in (0 : ℝ)..1, (σ : ℂ) * deriv (deriv q) (pseg u v t + (σ : ℂ) * (z₀ - pseg u v t)))
              (fun t => (deriv q z₀ * (z₀ - pseg u v t) - (q z₀ - q (pseg u v t))) / (z₀ - pseg u v t) ^ 2) := by
          ext t; simp only [G', Set.piecewise, K₁, mem_ofPred_eq]
        rw [hpw]
        apply MeasureTheory.AEStronglyMeasurable.piecewise hK₁_meas
        · rw [MeasureTheory.Measure.restrict_restrict hK₁_meas]
          exact (hpart1.aestronglyMeasurable hK₁_meas).mono_measure
            (MeasureTheory.Measure.restrict_mono inter_subset_left le_rfl)
        · rw [MeasureTheory.Measure.restrict_restrict hK₁_meas.compl]
          have hsub_m : K₁ᶜ ∩ Set.uIoc (0 : ℝ) 1 ⊆ Icc 0 1 ∩ K₁ᶜ := fun t ht =>
            ⟨by rw [Set.uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht.2, ht.1⟩
          exact (hpart2.aestronglyMeasurable (measurableSet_Icc.inter hK₁_meas.compl)).mono_measure
            (MeasureTheory.Measure.restrict_mono hsub_m le_rfl)
      have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := MeasureTheory.volume)
        (F := fun z t => G z (pseg u v t))
        (F' := fun z t => G' z (pseg u v t))
        (bound := fun _ => B)
        (s := Metric.ball z₀ r)
        (Metric.ball_mem_nhds z₀ hr)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr) fun z hz =>
          ((hG_cont_w z hz).mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
        ((hG_cont_w z₀ (Metric.mem_ball_self hr)).intervalIntegrable_of_Icc zero_le_one)
        hG'_meas
        (Filter.Eventually.of_forall fun t ht z hz => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact hG'_bd (pseg u v t) (hsub_tr ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩) z hz)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun t ht z hz => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact hG_hasDeriv (pseg u v t) (hsub_tr ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩) z hz)
      exact (hleib.2.const_mul (v - u)).differentiableAt
    have hpoly_diff : ∀ M : List ℂ, PolyIn W M → polyTrace M ⊆ polyTrace L →
        DifferentiableAt ℂ (fun z => polyInt (G z) M) z₀ := by
      intro M hM hMsub
      induction M with
      | nil => simp [polyInt, differentiableAt_const]
      | cons u rest ih =>
        cases rest with
        | nil => simp [polyInt, differentiableAt_const]
        | cons v rest' =>
          exact (hseg_diff u v hM.1 (subset_union_left.trans hMsub)).add
            (ih hM.2 (subset_union_right.trans hMsub))
    have hev : h =ᶠ[nhds z₀] fun z => polyInt (G z) L :=
      Filter.eventually_of_mem (hWopen.mem_nhds hz₀) fun z hz => by dsimp only [h]; rw [if_pos hz]
    exact (hpoly_diff L hL Subset.rfl).congr_of_eventuallyEq hev
  -- Entire function h is differentiable on all of ℂ
  have hdiff : Differentiable ℂ h := fun z => by
    by_cases hzW : z ∈ W
    · exact hdiff_W z hzW
    · exact hdiff_V z ⟨fun htr => hzW (htr_sub htr), hinv0 z hzW⟩
  -- Bound h on ℂ and show h(z) → 0 as ‖z‖ → ∞
  obtain ⟨R0, hR0⟩ := hWbdd.subset_ball (0 : ℂ)
  set R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Mq, hMq⟩ := (htr_comp.image_of_continuousOn
    (continuous_norm.comp_continuousOn (hq.continuousOn.mono htr_sub))).isBounded.subset_ball (0 : ℝ)
  set Cq : ℝ := max (|Mq| + 1) 1
  have hq_tr_le : ∀ w ∈ polyTrace L, ‖q w‖ ≤ Cq := fun w hw => by
    have h1 : ‖q w‖ ∈ Metric.ball (0 : ℝ) Mq := hMq ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    exact le_trans (h1.le.trans (le_abs_self Mq)) (by linarith [le_max_left (|Mq| + 1) 1])
  have hout_bd : ∀ z : ℂ, R + 1 ≤ ‖z‖ → ‖h z‖ ≤ polyLen L * (Cq / (‖z‖ - R)) := by
    intro z hz
    have hzW : z ∉ W := fun hmem => by
      have hlt : ‖z‖ < R0 := by simpa [Metric.mem_ball, dist_zero_right] using hR0 hmem
      linarith [le_max_left R0 1]
    have hhz : h z = polyInt (fun w => q w / (w - z)) L := by dsimp only [h]; rw [if_neg hzW]
    rw [hhz]
    apply polyInt_norm_le (div_nonneg (by positivity) (by linarith))
    intro w hw
    have hwlt : ‖w‖ < R := lt_of_lt_of_le
      (by simpa [Metric.mem_ball, dist_zero_right] using hR0 (htr_sub hw)) (le_max_left _ _)
    have hdist : ‖z‖ - R ≤ ‖w - z‖ := by
      have h1 : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
      rw [norm_sub_rev] at h1; linarith
    rw [norm_div]
    exact div_le_div₀ (by positivity) (hq_tr_le w hw) (by linarith) hdist
  have hbdd : Bornology.IsBounded (range h) := by
    obtain ⟨Mb, hMb⟩ := ((isCompact_closedBall (0 : ℂ) (R + 1)).image hdiff.continuous).isBounded.subset_ball (0 : ℂ)
    refine Metric.isBounded_iff_subset_ball (0 : ℂ) |>.mpr
      ⟨max Mb (polyLen L * Cq + 1), ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hle : ‖z‖ ≤ R + 1
    · have h1 : h z ∈ Metric.ball (0 : ℂ) Mb := hMb ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at h1
      exact h1.trans_le (le_max_left _ _)
    · have hge : R + 1 ≤ ‖z‖ := le_of_not_ge hle
      have h1 := hout_bd z hge
      have h2 : Cq / (‖z‖ - R) ≤ Cq := div_le_self (by positivity) (by linarith)
      have h3 : polyLen L * (Cq / (‖z‖ - R)) ≤ polyLen L * Cq :=
        mul_le_mul_of_nonneg_left h2 (polyLen_nonneg L)
      exact (h1.trans h3).trans_lt (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  -- Liouville + vanishing at infinity ⇒ h ≡ 0
  have hh0 : ∀ z : ℂ, h z = 0 := by
    intro z
    by_contra hne
    have hpos : 0 < ‖h z‖ := norm_pos_iff.mpr hne
    set N : ℝ := R + 1 + polyLen L * Cq / ‖h z‖ + 1
    have hN_ge : R + 1 ≤ N := by
      have : 0 ≤ polyLen L * Cq / ‖h z‖ := div_nonneg (mul_nonneg (polyLen_nonneg L) (by positivity)) hpos.le
      linarith
    have hN_norm : ‖(N : ℂ)‖ = N := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have heq := hdiff.apply_eq_apply_of_bounded hbdd z (N : ℂ)
    have hbd := hout_bd (N : ℂ) (by rwa [hN_norm])
    rw [← heq, hN_norm] at hbd
    have hden_pos : 0 < N - R := by linarith
    have hlt : polyLen L * (Cq / (N - R)) < ‖h z‖ := by
      rw [← mul_div_assoc, div_lt_iff₀ hden_pos]
      have hmul : (polyLen L * Cq / ‖h z‖) * ‖h z‖ = polyLen L * Cq := div_mul_cancel₀ _ hpos.ne'
      nlinarith
    linarith
  intro z hz
  have h1 := hh0 z
  dsimp only [h] at h1
  rwa [if_neg hz] at h1

private lemma dixon_polyInt_eq_zero {W : Set ℂ} (hWopen : IsOpen W) (hWbdd : Bornology.IsBounded W)
    (hWc_conn : IsConnected Wᶜ) {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q W)
    {L : List ℂ} (hL : PolyIn W L) (hclosed : L.head? = L.getLast?) :
    polyInt q L = 0 := by
  obtain ⟨z_out, hz_out⟩ := hWc_conn.nonempty
  have hq1 : DifferentiableOn ℂ (fun w => (w - z_out) * q w) W :=
    (differentiableOn_id.sub (differentiableOn_const z_out)).mul hq
  have h0 := dixon_aux hWopen hWbdd hWc_conn hq1 hL hclosed z_out hz_out
  have hcongr : ∀ w ∈ polyTrace L, (w - z_out) * q w / (w - z_out) = q w := fun w hw => by
    have hne : w - z_out ≠ 0 := sub_ne_zero.mpr fun h => hz_out (h ▸ polyTrace_subset_of_polyIn hL hw)
    exact mul_div_cancel_left₀ (q w) hne
  rwa [polyInt_congr hcongr] at h0

private lemma exists_holomorphic_primitive {W : Set ℂ} (hWopen : IsOpen W)
    (hWconn : IsConnected W) (hWbdd : Bornology.IsBounded W) (hWc_conn : IsConnected Wᶜ)
    {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q W) :
    ∃ Q : ℂ → ℂ, ∀ z ∈ W, HasDerivAt Q (q z) z := by
  classical
  obtain ⟨z₀, hz₀⟩ := hWconn.nonempty
  have hpath := exists_polyIn_of_isOpen_isConnected hWopen hWconn.isPreconnected hz₀
  let choosePath : ℂ → List ℂ := fun z =>
    if hz : z ∈ W then z₀ :: Classical.choose (hpath z hz) ++ [z] else []
  let Q : ℂ → ℂ := fun z => polyInt q (choosePath z)
  refine ⟨Q, fun z hz => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWopen z hz
  have hdiff_eq : ∀ w ∈ Metric.ball z r, Q w - Q z = segInt q z w := by
    intro w hw
    have hwW : w ∈ W := hball hw
    let Lz : List ℂ := Classical.choose (hpath z hz)
    let Lw : List ℂ := Classical.choose (hpath w hwW)
    have hPz : PolyIn W (z₀ :: Lz ++ [z]) := Classical.choose_spec (hpath z hz)
    have hPw : PolyIn W (z₀ :: Lw ++ [w]) := Classical.choose_spec (hpath w hwW)
    have hseg_zw : SegIn W z w := segIn_of_ball hball (Metric.mem_ball_self hr) hw
    -- Closed loop: z₀ → ... → z → w → ... → z₀
    have hP1 : PolyIn W ((z₀ :: Lz) ++ z :: [w]) :=
      polyIn_append_cons (by simpa using hPz) ⟨hseg_zw, trivial⟩
    have hPw_rev : PolyIn W (w :: Lw.reverse ++ [z₀]) := by
      have h1 := polyIn_reverse hPw
      have heq : (z₀ :: Lw ++ [w]).reverse = w :: Lw.reverse ++ [z₀] := by simp
      rwa [heq] at h1
    let loop : List ℂ := (z₀ :: Lz ++ [z]) ++ w :: (Lw.reverse ++ [z₀])
    have hPloop : PolyIn W loop := by
      have h1 : PolyIn W ((z₀ :: Lz ++ [z]) ++ [w]) := by simpa using hP1
      exact polyIn_append_cons h1 hPw_rev
    have hclosed : loop.head? = loop.getLast? := by
      have hhead : loop.head? = some z₀ := by
        have : loop = z₀ :: ((Lz ++ [z]) ++ w :: (Lw.reverse ++ [z₀])) := by simp [loop]
        rw [this, List.head?_cons]
      have hlast : loop.getLast? = some z₀ := by
        have : loop = ((z₀ :: Lz ++ [z]) ++ w :: Lw.reverse) ++ [z₀] := by simp [loop]
        rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
      exact hhead.trans hlast.symm
    have hzero := dixon_polyInt_eq_zero hWopen hWbdd hWc_conn hq hPloop hclosed
    have hcalc : polyInt q loop = polyInt q (z₀ :: Lz ++ [z]) + segInt q z w -
        polyInt q (z₀ :: Lw ++ [w]) := by
      dsimp only [loop]
      rw [polyInt_append_cons]
      have h1 : (z₀ :: Lz ++ [z]) ++ [w] = (z₀ :: Lz) ++ z :: [w] := by simp
      rw [h1, polyInt_append_cons]
      have h2 : w :: (Lw.reverse ++ [z₀]) = (z₀ :: Lw ++ [w]).reverse := by simp
      rw [h2, polyInt_reverse]
      simp only [List.cons_append, polyInt, add_zero]
      ring
    have hQz : Q z = polyInt q (z₀ :: Lz ++ [z]) := by dsimp only [Q, choosePath]; rw [dif_pos hz]
    have hQw : Q w = polyInt q (z₀ :: Lw ++ [w]) := by dsimp only [Q, choosePath]; rw [dif_pos hwW]
    rw [hQz, hQw]
    linear_combination -hzero + hcalc
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hqc : ContinuousAt q z := hq.continuousOn.continuousAt (hWopen.mem_nhds hz)
  obtain ⟨δ₁, hδ₁, hq_close⟩ := Metric.continuousAt_iff.mp hqc (ε / 2) (by positivity)
  refine Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (lt_min hr hδ₁)))
    self_mem_nhdsWithin) ?_
  intro t ⟨ht_ball, ht_ne⟩
  have htn : ‖t‖ < min r δ₁ := by simpa [Metric.mem_ball, dist_zero_right] using ht_ball
  have ht_r : z + t ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]; simpa using htn.trans_le (min_le_left _ _)
  have ht_ne0 : t ≠ 0 := ht_ne
  rw [dist_eq_norm, smul_eq_mul, hdiff_eq (z + t) ht_r]
  dsimp only [segInt]
  have hsimp : t⁻¹ * ((z + t - z) * ∫ s in (0 : ℝ)..1, q (pseg z (z + t) s)) - q z =
      ∫ s in (0 : ℝ)..1, (q (pseg z (z + t) s) - q z) := by
    have h1 : t⁻¹ * ((z + t - z) * ∫ s in (0 : ℝ)..1, q (pseg z (z + t) s)) =
        ∫ s in (0 : ℝ)..1, q (pseg z (z + t) s) := by
      have : z + t - z = t := by ring
      rw [this, ← mul_assoc, inv_mul_cancel₀ ht_ne0, one_mul]
    rw [h1, intervalIntegral.integral_sub]
    · simp
    · exact (hq.continuousOn.comp (pseg_cont z (z + t))
        (segIn_of_ball hball (Metric.mem_ball_self hr) ht_r)).intervalIntegrable_of_Icc zero_le_one
    · exact intervalIntegrable_const
  rw [hsimp]
  have hle : ‖∫ s in (0 : ℝ)..1, (q (pseg z (z + t) s) - q z)‖ ≤ (ε / 2) * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hd : dist (pseg z (z + t) s) z < δ₁ := by
      rw [dist_eq_norm]
      have heq : pseg z (z + t) s - z = (s : ℂ) * t := by dsimp only [pseg]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs'.1]
      calc s * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hs'.2 (norm_nonneg _)
        _ < δ₁ := by linarith [htn.trans_le (min_le_right _ _)]
    rw [← dist_eq_norm]
    exact (hq_close hd).le
  have hle' : ‖∫ s in (0 : ℝ)..1, (q (pseg z (z + t) s) - q z)‖ ≤ ε / 2 := by simpa using hle
  linarith

private lemma exists_holomorphic_sqrt {W : Set ℂ} (hWopen : IsOpen W)
    (hWconn : IsConnected W) (hWbdd : Bornology.IsBounded W) (hWc_conn : IsConnected Wᶜ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f W) (hne : ∀ z ∈ W, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g W ∧ ∀ z ∈ W, g z ^ 2 = f z := by
  have hq : DifferentiableOn ℂ (fun z => deriv f z / f z) W := (hf.deriv hWopen).div hf hne
  obtain ⟨Q, hQ⟩ := exists_holomorphic_primitive hWopen hWconn hWbdd hWc_conn hq
  obtain ⟨z₀, hz₀⟩ := hWconn.nonempty
  have hzero_deriv : ∀ z ∈ W, HasDerivAt (fun x => f x * Complex.exp (-Q x)) 0 z := by
    intro z hz
    have hfd : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hWopen.mem_nhds hz)).hasDerivAt
    have hQd : HasDerivAt (fun x => -Q x) (-(deriv f z / f z)) z := (hQ z hz).neg
    have hexp : HasDerivAt (fun x => Complex.exp (-Q x))
        (Complex.exp (-Q z) * -(deriv f z / f z)) z := hQd.cexp
    have hprod := hfd.mul hexp
    have h0 : deriv f z * Complex.exp (-Q z) + f z * (Complex.exp (-Q z) * -(deriv f z / f z)) = 0 := by
      have hfz : f z ≠ 0 := hne z hz
      field_simp [hfz]; ring
    rw [← h0]; exact hprod
  set c : ℂ := f z₀ * Complex.exp (-Q z₀)
  have hc_ne : c ≠ 0 := mul_ne_zero (hne z₀ hz₀) (Complex.exp_ne_zero _)
  let g : ℂ → ℂ := fun z => Complex.exp ((Q z + Complex.log c) / 2)
  refine ⟨g, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : HasDerivAt (fun x => (Q x + Complex.log c) / 2) ((deriv f z / f z) / 2) z := by
      have h0 : (deriv f z / f z + 0) / 2 = (deriv f z / f z) / 2 := by ring
      rw [← h0]; exact ((hQ z hz).add (hasDerivAt_const z _)).div_const 2
    exact h1.cexp.differentiableAt.differentiableWithinAt
  · dsimp only [g]
    rw [sq, ← Complex.exp_add]
    have hsum : (Q z + Complex.log c) / 2 + (Q z + Complex.log c) / 2 = Q z + Complex.log c := by ring
    rw [hsum, Complex.exp_add, Complex.exp_log hc_ne]
    have hconst := isConst_of_hasDerivAt_zero hWopen hWconn.isPreconnected hzero_deriv hz₀ hz
    change f z * Complex.exp (-Q z) = c at hconst
    calc Complex.exp (Q z) * c = Complex.exp (Q z) * (f z * Complex.exp (-Q z)) := by rw [hconst]
      _ = f z * (Complex.exp (Q z) * Complex.exp (-Q z)) := by ring
      _ = f z * Complex.exp (Q z + -Q z) := by rw [Complex.exp_add]
      _ = f z := by simp

/-! ## Section 6: The Riemann Mapping Theorem -/

private noncomputable def diskAut (a z : ℂ) : ℂ :=
  (z - a) / (1 - starRingEnd ℂ a * z)

private lemma diskAut_den_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - starRingEnd ℂ a * z ≠ 0 := by
  intro h0
  have h1 : starRingEnd ℂ a * z = 1 := (sub_eq_zero.mp h0).symm
  have h2 : ‖starRingEnd ℂ a * z‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, Complex.norm_conj] at h2
  have hlt : ‖a‖ * ‖z‖ < 1 := by
    calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz.le (norm_nonneg a)
      _ = ‖a‖ := mul_one _
      _ < 1 := ha
  linarith

private lemma diskAut_mapsTo {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskAut a z‖ < 1 := by
  have hden := diskAut_den_ne ha hz
  dsimp only [diskAut]
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have hsq : Complex.normSq (z - a) < Complex.normSq (1 - starRingEnd ℂ a * z) := by
    rw [Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul,
      Complex.normSq_conj, one_mul]
    have hre : (starRingEnd ℂ (starRingEnd ℂ a * z)).re = (z * starRingEnd ℂ a).re := by
      rw [map_mul, Complex.conj_conj, mul_comm, ← Complex.conj_re (z * starRingEnd ℂ a),
        map_mul, Complex.conj_conj, mul_comm]
    rw [hre]
    have ha1 : Complex.normSq a < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    have hz1 : Complex.normSq z < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    nlinarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - starRingEnd ℂ a * z)]

private lemma diskAut_inv {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    diskAut (-a) (diskAut a z) = z := by
  have hden1 := diskAut_den_ne ha hz
  have hden2 := diskAut_den_ne (a := -a) (by simpa using ha) (diskAut_mapsTo ha hz)
  have h1a : (1 : ℂ) - starRingEnd ℂ a * a ≠ 0 := by
    have : ‖starRingEnd ℂ a * a‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a]
    intro h0; have : ‖starRingEnd ℂ a * a‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    linarith
  dsimp only [diskAut] at hden2 ⊢
  rw [map_neg] at hden2 ⊢
  rw [div_eq_iff hden2]
  apply mul_right_cancel₀ hden1
  rw [sub_neg_eq_add, add_mul, div_mul_cancel₀ _ hden1, mul_assoc, sub_mul, one_mul,
    neg_mul, neg_mul, sub_neg_eq_add, mul_assoc, div_mul_cancel₀ _ hden1]
  ring

private lemma diskAut_self {a : ℂ} : diskAut a a = 0 := by
  simp [diskAut]

private lemma diskAut_zero {a : ℂ} : diskAut a 0 = -a := by
  simp [diskAut]

private lemma diskAut_injOn {a : ℂ} (ha : ‖a‖ < 1) :
    Set.InjOn (diskAut a) (Metric.ball 0 1) := by
  intro x hx y hy hxy
  have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hy' : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
  calc x = diskAut (-a) (diskAut a x) := (diskAut_inv ha hx').symm
    _ = diskAut (-a) (diskAut a y) := by rw [hxy]
    _ = y := diskAut_inv ha hy'

private lemma diskAut_hasDerivAt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (diskAut a) ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
  have hden := diskAut_den_ne ha hz
  have hnum : HasDerivAt (fun x : ℂ => x - a) 1 z := by
    have h1 := (hasDerivAt_id z).sub (hasDerivAt_const z a)
    have hd : (1 : ℂ) - 0 = 1 := sub_zero _
    rw [hd] at h1; exact h1
  have hden_d : HasDerivAt (fun x : ℂ => 1 - starRingEnd ℂ a * x) (-starRingEnd ℂ a) z := by
    have h1 := (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (starRingEnd ℂ a))
    have hd : (0 : ℂ) - starRingEnd ℂ a * 1 = -starRingEnd ℂ a := by ring
    rw [hd] at h1; exact h1
  have hdiv := hnum.div hden_d hden
  have hca : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hd : (1 * (1 - starRingEnd ℂ a * z) - (z - a) * -starRingEnd ℂ a) /
      (1 - starRingEnd ℂ a * z) ^ 2 =
      (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2 := by
    linear_combination -hca / (1 - starRingEnd ℂ a * z) ^ 2
  rw [hd] at hdiv
  exact hdiv

private lemma diskAut_differentiableOn {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (diskAut a) (Metric.ball 0 1) := fun z hz =>
  (diskAut_hasDerivAt ha (by simpa [Metric.mem_ball, dist_zero_right] using hz)).differentiableAt.differentiableWithinAt

private lemma hasWind_circle_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    HasWind (fun t => ((r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) ^ n) (n : ℤ) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, continuousOn_const, fun _ _ => by simp, by simp⟩
  | succ n ih =>
    have h1 := hasWind_mul ih (hasWind_circle_one hr)
    have heq : (fun t => ((r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) ^ (n + 1)) =
        fun t => ((r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) ^ n *
          ((r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) := by
      ext t; rw [pow_succ]
    rw [heq, Nat.cast_succ]; exact h1

private lemma hasWind_of_nonvanishing_closedBall {h : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn h (Metric.closedBall z₀ r))
    (hne : ∀ z ∈ Metric.closedBall z₀ r, h z ≠ 0) :
    HasWind (fun t => h (z₀ + (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))) 0 := by
  let H : ℝ × ℝ → ℂ := fun p =>
    h (z₀ + ((p.1 * r : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * p.2 : ℝ) * Complex.I))
  have hmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      z₀ + ((p.1 * r : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * p.2 : ℝ) * Complex.I) ∈
        Metric.closedBall z₀ r := by
    intro p hp
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hp.1.1 hr.le)]
    nlinarith [hp.1.2]
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) :=
    hc.comp (by fun_prop) hmem
  have hHne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) ≠ 0 := fun s hs t ht =>
    hne _ (hmem (s, t) ⟨hs, ht⟩)
  have hHloop : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1) = H (s, 0) := fun s _ => by
    dsimp only [H]
    have h1 : Complex.exp ((2 * Real.pi * (1 : ℝ) : ℝ) * Complex.I) = 1 := by
      simp [Complex.exp_two_pi_mul_I]
    have h0 : Complex.exp ((2 * Real.pi * (0 : ℝ) : ℝ) * Complex.I) = 1 := by simp
    rw [h1, h0]
  have h0 : HasWind (fun t => H (0, t)) 0 := by
    have hconst : (fun t : ℝ => H (0, t)) = fun _ => h z₀ := by
      ext t; dsimp only [H]; simp
    rw [hconst]
    exact ⟨fun _ => Complex.log (h z₀), continuousOn_const, fun _ _ =>
      Complex.exp_log (hne z₀ (Metric.mem_closedBall_self hr.le)), by simp⟩
  have h1 := hasWind_homotopy hHc hHne hHloop h0
  simpa only [H, one_mul] using h1

private lemma hasWind_analytic_zero {W : Set ℂ} (hWopen : IsOpen W) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f W) {z₀ : ℂ} (hz₀ : z₀ ∈ W)
    (hnot_const : ¬ ∀ᶠ z in nhds z₀, f z = f z₀) :
    ∃ m : ℕ, 1 ≤ m ∧ (deriv f z₀ = 0 → 2 ≤ m) ∧
      ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        Metric.closedBall z₀ r ⊆ W ∧
        (∀ z ∈ Metric.closedBall z₀ r, z ≠ z₀ → f z ≠ f z₀) ∧
        HasWind (fun t => f (z₀ + (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) - f z₀)
          (m : ℤ) := by
  have han : AnalyticAt ℂ (fun z => f z - f z₀) z₀ :=
    (hf.sub (differentiableOn_const (f z₀))).analyticAt (hWopen.mem_nhds hz₀)
  have hnot0 : ¬ ∀ᶠ z in nhds z₀, f z - f z₀ = 0 := fun h =>
    hnot_const (h.mono fun z hz => sub_eq_zero.mp hz)
  obtain ⟨m, g, hg_an, hg0, hev⟩ := (han.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot0
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hmeq : m = 0 := by omega
    have hself := hev.self_of_nhds
    simp [hmeq] at hself
    exact hg0 hself.symm
  have hm2 : deriv f z₀ = 0 → 2 ≤ m := by
    intro hdz
    by_contra hlt
    have hmeq : m = 1 := by omega
    have hfd : HasDerivAt (fun z => f z - f z₀) 0 z₀ := by
      have h1 := (hf.differentiableAt (hWopen.mem_nhds hz₀)).hasDerivAt.sub (hasDerivAt_const z₀ (f z₀))
      have hd : deriv f z₀ - 0 = 0 := by rw [hdz, sub_zero]
      rw [hd] at h1; exact h1
    have hgd : HasDerivAt (fun z => (z - z₀) * g z) (g z₀) z₀ := by
      have hlin : HasDerivAt (fun z : ℂ => z - z₀) 1 z₀ := by
        have h1 := (hasDerivAt_id z₀).sub (hasDerivAt_const z₀ z₀)
        have hd : (1 : ℂ) - 0 = 1 := sub_zero _
        rw [hd] at h1; exact h1
      have hmul := hlin.mul hg_an.differentiableAt.hasDerivAt
      have hd : 1 * g z₀ + (z₀ - z₀) * deriv g z₀ = g z₀ := by ring
      rw [hd] at hmul; exact hmul
    have hev' : (fun z => f z - f z₀) =ᶠ[nhds z₀] fun z => (z - z₀) * g z :=
      hev.mono fun z hz => by simpa [hmeq, pow_one, smul_eq_mul] using hz
    exact hg0 (hgd.unique (hfd.congr_of_eventuallyEq hev'.symm))
  have hopen_ne : {z : ℂ | g z ≠ 0} ∈ nhds z₀ :=
    (hg_an.continuousAt.eventually_ne hg0)
  have hopen_cont : ∀ᶠ z in nhds z₀, ContinuousAt g z :=
    hg_an.eventually_analyticAt.mono fun z hz => hz.continuousAt
  have hall_nhds : {z : ℂ | z ∈ W ∧ f z - f z₀ = (z - z₀) ^ m • g z ∧ g z ≠ 0 ∧ ContinuousAt g z} ∈ nhds z₀ :=
    Filter.inter_mem (hWopen.mem_nhds hz₀)
      (Filter.inter_mem hev (Filter.inter_mem hopen_ne hopen_cont))
  obtain ⟨r₁, hr₁, hball1⟩ := Metric.mem_nhds_iff.mp hall_nhds
  refine ⟨m, hm1, hm2, r₁ / 2, by positivity, fun r hr hrle => ?_⟩
  have hcb_ball : Metric.closedBall z₀ r ⊆ Metric.ball z₀ r₁ := fun z hz =>
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith))
  refine ⟨fun z hz => (hball1 (hcb_ball hz)).1, fun z hz hzne hfeq => ?_, ?_⟩
  · have h1 := (hball1 (hcb_ball hz)).2.1
    rw [hfeq, sub_self, smul_eq_mul] at h1
    rcases mul_eq_zero.mp h1.symm with hp | hg_z
    · exact sub_ne_zero.mpr hzne (eq_zero_of_pow_eq_zero hp)
    · exact (hball1 (hcb_ball hz)).2.2.1 hg_z
  · have hgc : ContinuousOn g (Metric.closedBall z₀ r) := fun z hz =>
      (hball1 (hcb_ball hz)).2.2.2.continuousWithinAt
    have hgw := hasWind_of_nonvanishing_closedBall hr hgc (fun z hz => (hball1 (hcb_ball hz)).2.2.1)
    have hmul := hasWind_mul (hasWind_circle_pow hr m) hgw
    rw [add_zero] at hmul
    obtain ⟨L, hLc, hLe, hLd⟩ := hmul
    refine ⟨L, hLc, fun t ht => ?_, hLd⟩
    rw [hLe t ht]
    have hmem : z₀ + (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ∈ Metric.closedBall z₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have h1 := (hball1 (hcb_ball hmem)).2.1
    simpa [smul_eq_mul] using h1.symm

private lemma holo_injOn_deriv_ne_zero {W : Set ℂ} (hWopen : IsOpen W) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f W) (hinj : Set.InjOn f W) :
    ∀ z₀ ∈ W, deriv f z₀ ≠ 0 := by
  intro z₀ hz₀ hdz
  have hnot_const : ¬ ∀ᶠ z in nhds z₀, f z = f z₀ := by
    intro h
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h (hWopen.mem_nhds hz₀))
    let z₁ : ℂ := z₀ + ((δ / 2 : ℝ) : ℂ)
    have hz₁_mem : z₁ ∈ Metric.ball z₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : z₁ - z₀ = ((δ / 2 : ℝ) : ℂ) := by dsimp only [z₁]; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    have heq := hinj (hball hz₁_mem).2 hz₀ (hball hz₁_mem).1
    have : ((δ / 2 : ℝ) : ℂ) = 0 := by dsimp only [z₁] at heq; linear_combination heq
    have : δ / 2 = 0 := Complex.ofReal_eq_zero.mp this
    linarith
  obtain ⟨m, _, hm2, r₀, hr₀, hprop⟩ := hasWind_analytic_zero hWopen hf hz₀ hnot_const
  have hm_ge2 : 2 ≤ m := hm2 hdz
  obtain ⟨hcbW, hne_cb, hwind0⟩ := hprop r₀ hr₀ le_rfl
  let circ : ℝ → ℂ := fun t => z₀ + (r₀ : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
  have hcirc_mem : ∀ t : ℝ, circ t ∈ Metric.closedBall z₀ r₀ := fun t => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp only [circ]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.norm_eq_abs, abs_of_pos hr₀]
  have hcirc_ne : ∀ t : ℝ, circ t ≠ z₀ := fun t h => by
    have : (r₀ : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = 0 := by
      dsimp only [circ] at h; linear_combination h
    rcases mul_eq_zero.mp this with hr0 | hexp
    · exact hr₀.ne' (Complex.ofReal_eq_zero.mp hr0)
    · exact Complex.exp_ne_zero _ hexp
  have hcirc_cont : Continuous circ := by dsimp only [circ]; fun_prop
  have hfc_circ : ContinuousOn (fun t => f (circ t) - f z₀) (Icc 0 1) :=
    (hf.continuousOn.comp hcirc_cont.continuousOn fun t _ => hcbW (hcirc_mem t)).sub continuousOn_const
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (continuous_norm.comp_continuousOn hfc_circ)
  set μ : ℝ := ‖f (circ t₀) - f z₀‖
  have hμ : 0 < μ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne_cb (circ t₀) (hcirc_mem t₀) (hcirc_ne t₀)))
  -- Pick z₁ ∈ ball z₀ (r₀/2) \ {z₀} with deriv f z₁ ≠ 0 and ‖f z₁ - f z₀‖ < μ
  have hderiv_not0 : ¬ ∀ᶠ z in nhds z₀, deriv f z = 0 := by
    intro h
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h (hWopen.mem_nhds hz₀))
    have hconst : ∀ z ∈ Metric.ball z₀ δ, f z = f z₀ := fun z hz =>
      isConst_of_hasDerivAt_zero Metric.isOpen_ball (convex_ball z₀ δ).isPreconnected
        (fun w hw => by
          have hd := (hf.differentiableAt (hWopen.mem_nhds (hball hw).2)).hasDerivAt
          rwa [(hball hw).1] at hd)
        (Metric.mem_ball_self hδ) hz
    exact hnot_const (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) hconst)
  have hderiv_an : AnalyticAt ℂ (deriv f) z₀ :=
    (hf.deriv hWopen).analyticAt (hWopen.mem_nhds hz₀)
  obtain ⟨k, g, hg_an, hg0, hev_d⟩ := (hderiv_an.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hderiv_not0
  have hfc_z0 : ContinuousAt f z₀ := hf.continuousOn.continuousAt (hWopen.mem_nhds hz₀)
  have hclose_nhds : {z : ℂ | ‖f z - f z₀‖ < μ} ∈ nhds z₀ := by
    have h1 := Metric.continuousAt_iff.mp hfc_z0 μ hμ
    obtain ⟨δ, hδ, hball⟩ := h1
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) fun z hz => by
      simpa only [dist_eq_norm] using hball hz
  have hgood_nhds : {z : ℂ | z ∈ Metric.ball z₀ (r₀ / 2) ∧ ‖f z - f z₀‖ < μ ∧
      deriv f z = (z - z₀) ^ k • g z ∧ g z ≠ 0} ∈ nhds z₀ :=
    Filter.inter_mem (Metric.ball_mem_nhds z₀ (by positivity))
      (Filter.inter_mem hclose_nhds (Filter.inter_mem hev_d (hg_an.continuousAt.eventually_ne hg0)))
  obtain ⟨δ, hδ, hball_good⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  let z₁ : ℂ := z₀ + ((δ / 2 : ℝ) : ℂ)
  have hz₁_ball : z₁ ∈ Metric.ball z₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : z₁ - z₀ = ((δ / 2 : ℝ) : ℂ) := by dsimp only [z₁]; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have hz₁_good := hball_good hz₁_ball
  have hz₁_ne0 : z₁ ≠ z₀ := fun h => by
    have : ((δ / 2 : ℝ) : ℂ) = 0 := by dsimp only [z₁] at h; linear_combination h
    have : δ / 2 = 0 := Complex.ofReal_eq_zero.mp this
    linarith
  have hz₁_cb : z₁ ∈ Metric.closedBall z₀ r₀ :=
    Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz₁_good.1).le.trans (by linarith))
  have hdz₁_ne : deriv f z₁ ≠ 0 := by
    rw [hz₁_good.2.2.1, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr hz₁_ne0)) hz₁_good.2.2.2
  -- Wind(f ∘ circ - f z₁) = m by closeness to f ∘ circ - f z₀
  have hcirc_end : circ 1 = circ 0 := by
    dsimp only [circ]
    have h1 : Complex.exp ((2 * Real.pi * (1 : ℝ) : ℝ) * Complex.I) = 1 := by
      simp [Complex.exp_two_pi_mul_I]
    have h0 : Complex.exp ((2 * Real.pi * (0 : ℝ) : ℝ) * Complex.I) = 1 := by simp
    rw [h1, h0]
  have hwind_m : HasWind (fun t => f (circ t) - f z₁) (m : ℤ) := by
    have hfc1 : ContinuousOn (fun t => f (circ t) - f z₁) (Icc 0 1) :=
      (hf.continuousOn.comp hcirc_cont.continuousOn fun t _ => hcbW (hcirc_mem t)).sub continuousOn_const
    apply hasWind_of_close hfc_circ hfc1
      (fun t _ => sub_ne_zero.mpr (hne_cb (circ t) (hcirc_mem t) (hcirc_ne t)))
      (by simp [hcirc_end]) (by simp [hcirc_end]) _ hwind0
    intro t ht
    have hsub : f (circ t) - f z₁ - (f (circ t) - f z₀) = -(f z₁ - f z₀) := by ring
    rw [hsub, norm_neg]
    exact hz₁_good.2.1.trans_le (hmin ht)
  -- Factor f z - f z₁ = (z - z₁) * u z where u is continuous & nonvanishing on closedBall z₀ r₀
  classical
  let u : ℂ → ℂ := fun z => if z = z₁ then deriv f z₁ else (f z - f z₁) / (z - z₁)
  have hu_cont : ContinuousOn u (Metric.closedBall z₀ r₀) := by
    intro z hz
    by_cases hzz1 : z = z₁
    · subst hzz1
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp
        (hf.differentiableAt (hWopen.mem_nhds (hcbW hz₁_cb))).hasDerivAt
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      rw [Metric.tendsto_nhds] at hslope
      obtain ⟨η, hη, hballη⟩ := Metric.mem_nhdsWithin_iff.mp (hslope ε hε)
      refine ⟨η, hη, fun w _ hdw => ?_⟩
      by_cases hwz1 : w = z₁
      · subst hwz1; simp [u, hε]
      · dsimp only [u]; rw [if_neg hwz1, if_pos rfl]
        have hmemη : w - z₁ ∈ Metric.ball (0 : ℂ) η ∩ ({0}ᶜ : Set ℂ) :=
          ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hdw, sub_ne_zero.mpr hwz1⟩
        have h1 : dist ((w - z₁)⁻¹ • (f (z₁ + (w - z₁)) - f z₁)) (deriv f z₁) < ε := hballη hmemη
        have harg : (w - z₁)⁻¹ • (f (z₁ + (w - z₁)) - f z₁) = (f w - f z₁) / (w - z₁) := by
          rw [smul_eq_mul, add_sub_cancel, div_eq_inv_mul]
        rwa [harg] at h1
    · have hopen_ne : IsOpen ({x : ℂ | x ≠ z₁}) := isOpen_compl_singleton
      have hev : u =ᶠ[nhds z] fun x => (f x - f z₁) / (x - z₁) :=
        Filter.eventually_of_mem (hopen_ne.mem_nhds hzz1) fun x hx => by dsimp only [u]; rw [if_neg hx]
      have hrat : ContinuousAt (fun x => (f x - f z₁) / (x - z₁)) z :=
        ((hf.continuousOn.continuousAt (hWopen.mem_nhds (hcbW hz))).sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hzz1)
      exact (hrat.congr hev.symm).continuousWithinAt
  have hu_ne : ∀ z ∈ Metric.closedBall z₀ r₀, u z ≠ 0 := by
    intro z hz
    dsimp only [u]; split_ifs with hzz1
    · exact hdz₁_ne
    · exact div_ne_zero (sub_ne_zero.mpr fun h => hzz1 (hinj (hcbW hz) (hcbW hz₁_cb) h))
        (sub_ne_zero.mpr hzz1)
  have hu_wind : HasWind (fun t => u (circ t)) 0 :=
    hasWind_of_nonvanishing_closedBall hr₀ hu_cont hu_ne
  have hlin_wind : HasWind (fun t => circ t - z₁) 1 := by
    let g₁ : ℝ → ℂ := fun t => (r₀ : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
    have hg₁_c : ContinuousOn g₁ (Icc 0 1) := by dsimp only [g₁]; fun_prop
    have hg₂_c : ContinuousOn (fun t => circ t - z₁) (Icc 0 1) :=
      (hcirc_cont.sub continuous_const).continuousOn
    apply hasWind_of_close hg₁_c hg₂_c
      (fun t _ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀.ne') (Complex.exp_ne_zero _))
      (by dsimp only [g₁]; rw [mul_one, mul_zero]; push_cast; rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero])
      (by simp [hcirc_end]) _ (hasWind_circle_one hr₀)
    intro t _
    have hsub : circ t - z₁ - g₁ t = z₀ - z₁ := by dsimp only [circ, g₁]; ring
    rw [hsub]
    have hgn : ‖g₁ t‖ = r₀ := by
      dsimp only [g₁]
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_eq_abs, abs_of_pos hr₀]
    rw [hgn, norm_sub_rev]
    have hlt : ‖z₁ - z₀‖ < r₀ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz₁_good.1
    linarith
  have hwind_1 : HasWind (fun t => f (circ t) - f z₁) 1 := by
    have hmul := hasWind_mul hlin_wind hu_wind
    rw [add_zero] at hmul
    obtain ⟨L, hLc, hLe, hLd⟩ := hmul
    refine ⟨L, hLc, fun t ht => ?_, hLd⟩
    rw [hLe t ht]
    have hne : circ t ≠ z₁ := fun h => by
      have h1 : ‖circ t - z₀‖ = r₀ := by
        dsimp only [circ]
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
          mul_one, Real.norm_eq_abs, abs_of_pos hr₀]
      rw [h] at h1
      have h2 : ‖z₁ - z₀‖ < r₀ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz₁_good.1
      linarith
    dsimp only [u]; rw [if_neg hne, mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
  have hm_eq1 : (m : ℤ) = 1 := hasWind_unique hwind_m hwind_1
  omega

private lemma holo_injOn_inv {W U : Set ℂ} (hWopen : IsOpen W) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g W) (hinj : Set.InjOn g W) (himg : g '' W = U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ Set.MapsTo f U W ∧
      (∀ w ∈ U, g (f w) = w) ∧ (∀ z ∈ W, f (g z) = z) := by
  classical
  have hex : ∀ w ∈ U, ∃ z ∈ W, g z = w := fun w hw => by rwa [← himg] at hw
  let f : ℂ → ℂ := fun w => if hw : w ∈ U then Classical.choose (hex w hw) else 0
  have hf_maps : Set.MapsTo f U W := fun w hw => by
    dsimp only [f]; rw [dif_pos hw]
    exact (Classical.choose_spec (hex w hw)).1
  have hgf : ∀ w ∈ U, g (f w) = w := fun w hw => by
    dsimp only [f]; rw [dif_pos hw]
    exact (Classical.choose_spec (hex w hw)).2
  have hfg : ∀ z ∈ W, f (g z) = z := fun z hz => by
    have hgz : g z ∈ U := himg ▸ ⟨z, hz, rfl⟩
    exact hinj (hf_maps hgz) hz (hgf (g z) hgz)
  refine ⟨f, fun w hw => ?_, hf_maps, hgf, hfg⟩
  set z : ℂ := f w
  have hzW : z ∈ W := hf_maps hw
  have hgz : g z = w := hgf w hw
  have hdz : deriv g z ≠ 0 := holo_injOn_deriv_ne_zero hWopen hg hinj z hzW
  have hstr : HasStrictDerivAt g (deriv g z) z :=
    (hg.analyticAt (hWopen.mem_nhds hzW)).hasStrictDerivAt
  let inv := hstr.localInverse g (deriv g z) z hdz
  have hinv_d : HasStrictDerivAt inv (deriv g z)⁻¹ w := hgz ▸ hstr.to_localInverse hdz
  have hinv_at_w : inv w = z := by
    have hleft := (hstr.eventually_left_inverse hdz).self_of_nhds
    rwa [hgz] at hleft
  have hinv_memW : ∀ᶠ x in nhds w, inv x ∈ W :=
    hinv_d.hasDerivAt.continuousAt.eventually (by rw [hinv_at_w]; exact hWopen.mem_nhds hzW)
  have hinv_right : ∀ᶠ x in nhds w, g (inv x) = x :=
    hgz ▸ hstr.eventually_right_inverse hdz
  have hev : f =ᶠ[nhds w] inv :=
    (hinv_memW.and hinv_right).mono fun x ⟨hxW, hgx⟩ => by
      have : f (g (inv x)) = inv x := hfg (inv x) hxW
      rwa [hgx] at this
  exact (hinv_d.hasDerivAt.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

private lemma exists_countable_dense_in_open {W : Set ℂ} (hWopen : IsOpen W) (hWne : W.Nonempty) :
    ∃ d : ℕ → ℂ, (∀ k, d k ∈ W) ∧ ∀ z ∈ W, ∀ ε > 0, ∃ k, dist (d k) z < ε := by
  classical
  let D : Set ℂ := {z ∈ W | ∃ p q : ℚ, z = ⟨(p : ℝ), (q : ℝ)⟩}
  have hD_dense : ∀ z ∈ W, ∀ ε > 0, ∃ w ∈ D, dist w z < ε := by
    intro z hz ε hε
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWopen z hz
    set δ : ℝ := min r ε / 2
    have hδ : 0 < δ := by positivity
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re - δ < z.re + δ by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show z.im - δ < z.im + δ by linarith)
    let w : ℂ := ⟨(p : ℝ), (q : ℝ)⟩
    have hdw : dist w z < min r ε := by
      rw [dist_eq_norm]
      have hre : |(w - z).re| < δ := by
        rw [Complex.sub_re, abs_lt]; constructor <;> dsimp only [w] <;> linarith
      have him : |(w - z).im| < δ := by
        rw [Complex.sub_im, abs_lt]; constructor <;> dsimp only [w] <;> linarith
      have hle : ‖w - z‖ ≤ |(w - z).re| + |(w - z).im| := Complex.norm_le_abs_re_add_abs_im (w - z)
      dsimp only [δ] at hre him
      linarith
    exact ⟨w, ⟨hball (Metric.mem_ball.mpr (hdw.trans_le (min_le_left _ _))), p, q, rfl⟩,
      hdw.trans_le (min_le_right _ _)⟩
  obtain ⟨z₀, hz₀⟩ := hWne
  obtain ⟨w₀, hw₀D, _⟩ := hD_dense z₀ hz₀ 1 zero_lt_one
  have hD_cnt : D.Countable := by
    have hsub : D ⊆ Set.range (fun pq : ℚ × ℚ => (⟨(pq.1 : ℝ), (pq.2 : ℝ)⟩ : ℂ)) := by
      rintro z ⟨_, p, q, rfl⟩; exact ⟨(p, q), rfl⟩
    exact (Set.countable_range _).mono hsub
  obtain ⟨e, he⟩ := hD_cnt.exists_eq_range ⟨w₀, hw₀D⟩
  refine ⟨e, fun k => ?_, fun z hz ε hε => ?_⟩
  · have hmem : e k ∈ D := by rw [he]; exact mem_range_self k
    exact hmem.1
  · obtain ⟨w, hwD, hdw⟩ := hD_dense z hz ε hε
    rw [he] at hwD
    obtain ⟨k, rfl⟩ := hwD
    exact ⟨k, hdw⟩

private lemma montel_compactness {W : Set ℂ} (hWopen : IsOpen W) (hWne : W.Nonempty)
    {f : ℕ → ℂ → ℂ} (hf_diff : ∀ n, DifferentiableOn ℂ (f n) W)
    (hf_bd : ∀ n, ∀ z ∈ W, ‖f n z‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (F : ℂ → ℂ),
      StrictMono φ ∧
      DifferentiableOn ℂ F W ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) F Filter.atTop W ∧
      (∀ z ∈ W, Filter.Tendsto (fun n => deriv (f (φ n)) z) Filter.atTop (nhds (deriv F z))) := by
  classical
  obtain ⟨d, hdW, hd_dense⟩ := exists_countable_dense_in_open hWopen hWne
  -- Local Lipschitz bound on closedBall z (2r) when closedBall z (3r) ⊆ W
  have hlip : ∀ z ∈ W, ∀ r > 0, Metric.closedBall z (3 * r) ⊆ W →
      ∀ n, ∀ w₁ ∈ Metric.closedBall z (2 * r), ∀ w₂ ∈ Metric.closedBall z (2 * r),
        ‖f n w₁ - f n w₂‖ ≤ (1 / r) * ‖w₁ - w₂‖ := by
    intro z _ r hr hcbW n w₁ hw₁ w₂ hw₂
    have hderiv_bd : ∀ w ∈ Metric.closedBall z (2 * r), ‖deriv (f n) w‖ ≤ 1 / r := by
      intro w hw
      have hcb_w : Metric.closedBall w r ⊆ W := fun x hx => by
        apply hcbW
        rw [Metric.mem_closedBall] at hw hx ⊢
        calc dist x z ≤ dist x w + dist w z := dist_triangle x w z
          _ ≤ r + 2 * r := add_le_add hx hw
          _ = 3 * r := by ring
      have hdcl : DiffContOnCl ℂ (f n) (Metric.ball w r) :=
        ⟨(hf_diff n).mono (Metric.ball_subset_closedBall.trans hcb_w),
          (hf_diff n).continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hcb_w)⟩
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdcl
        (fun x hx => hf_bd n x (hcb_w (Metric.sphere_subset_closedBall hx)))
    have hseg_cb : ∀ t ∈ Icc (0 : ℝ) 1, pseg w₂ w₁ t ∈ Metric.closedBall z (2 * r) := fun t ht => by
      have hcv := convex_closedBall z (2 * r) hw₂ hw₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have heq : (1 - t) • w₂ + t • w₁ = pseg w₂ w₁ t := by simp [pseg, Complex.real_smul]
      rwa [← heq]
    have hftc : f n w₁ - f n w₂ = (w₁ - w₂) * ∫ t in (0 : ℝ)..1, deriv (f n) (pseg w₂ w₁ t) := by
      have hderiv_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => f n (pseg w₂ w₁ t)) (deriv (f n) (pseg w₂ w₁ t) * (w₁ - w₂)) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hlin : HasDerivAt (fun t : ℝ => pseg w₂ w₁ t) (w₁ - w₂) t := by
          have heq : (fun t : ℝ => pseg w₂ w₁ t) = fun t : ℝ => w₂ + (t : ℂ) * (w₁ - w₂) := by
            ext s; dsimp only [pseg]; push_cast; ring
          rw [heq]
          have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
          have h1 := (hasDerivAt_const t w₂).add (h0.mul_const (w₁ - w₂))
          have hd : (0 : ℂ) + 1 * (w₁ - w₂) = w₁ - w₂ := by ring
          rw [hd] at h1; exact h1
        have hfn_d := ((hf_diff n).differentiableAt
          (hWopen.mem_nhds (hcbW (Metric.closedBall_subset_closedBall (by linarith) (hseg_cb t ht))))).hasDerivAt
        have hcomp := (hfn_d.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        have hd : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (f n) (pseg w₂ w₁ t))).restrictScalars ℝ (w₁ - w₂) =
            deriv (f n) (pseg w₂ w₁ t) * (w₁ - w₂) := by simp [mul_comm]
        rw [← hd]; exact hcomp
      have hc_t : ContinuousOn (fun t : ℝ => deriv (f n) (pseg w₂ w₁ t) * (w₁ - w₂)) (Icc 0 1) :=
        (((hf_diff n).deriv hWopen).continuousOn.comp (pseg_cont w₂ w₁)
          fun t ht => hcbW (Metric.closedBall_subset_closedBall (by linarith) (hseg_cb t ht))).mul continuousOn_const
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t
        (hc_t.intervalIntegrable_of_Icc zero_le_one)
      have hp1 : pseg w₂ w₁ 1 = w₁ := by simp [pseg]
      have hp0 : pseg w₂ w₁ 0 = w₂ := by simp [pseg]
      rw [hp1, hp0, intervalIntegral.integral_mul_const] at h1
      linear_combination -h1
    rw [hftc, norm_mul]
    have hint : ‖∫ t in (0 : ℝ)..1, deriv (f n) (pseg w₂ w₁ t)‖ ≤ (1 / r) * |(1 : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact hderiv_bd _ (hseg_cb t ⟨ht.1.le, ht.2⟩)
    have hint' : ‖∫ t in (0 : ℝ)..1, deriv (f n) (pseg w₂ w₁ t)‖ ≤ 1 / r := by simpa using hint
    calc ‖w₁ - w₂‖ * ‖∫ t in (0 : ℝ)..1, deriv (f n) (pseg w₂ w₁ t)‖
        ≤ ‖w₁ - w₂‖ * (1 / r) := mul_le_mul_of_nonneg_left hint' (norm_nonneg _)
      _ = (1 / r) * ‖w₁ - w₂‖ := mul_comm _ _
  -- Diagonal subsequence extraction converging at every d k
  have hstep_sub : ∀ (s : ℕ → ℕ) (k : ℕ), StrictMono s →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ a : ℂ, Filter.Tendsto (fun n => f (s (ψ n)) (d k)) Filter.atTop (nhds a) := by
    intro s k _
    have hmem : ∀ n, f (s n) (d k) ∈ Metric.closedBall (0 : ℂ) 1 := fun n => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hf_bd (s n) (d k) (hdW k)
    obtain ⟨a, _, ψ, hψ_mono, hψ_lim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
    exact ⟨ψ, hψ_mono, a, hψ_lim⟩
  let subSeq : ℕ → {s : ℕ → ℕ // StrictMono s} :=
    Nat.rec ⟨id, strictMono_id⟩ fun k cur =>
      let ψ := Classical.choose (hstep_sub cur.1 k cur.2)
      let hψ := (Classical.choose_spec (hstep_sub cur.1 k cur.2)).1
      ⟨cur.1 ∘ ψ, cur.2.comp hψ⟩
  have hsub_tendsto : ∀ k, ∃ a : ℂ,
      Filter.Tendsto (fun n => f ((subSeq (k + 1)).1 n) (d k)) Filter.atTop (nhds a) := fun k =>
    (Classical.choose_spec (hstep_sub (subSeq k).1 k (subSeq k).2)).2
  have hsub_tail : ∀ k m, k ≤ m → ∃ g : ℕ → ℕ, StrictMono g ∧ (subSeq m).1 = (subSeq k).1 ∘ g := by
    intro k m hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; exact ⟨id, strictMono_id, rfl⟩
    | succ m ih =>
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨g, hg_mono, hgeq⟩ := ih (by omega)
        let ψ := Classical.choose (hstep_sub (subSeq m).1 m (subSeq m).2)
        have hψ_mono : StrictMono ψ := (Classical.choose_spec (hstep_sub (subSeq m).1 m (subSeq m).2)).1
        refine ⟨g ∘ ψ, hg_mono.comp hψ_mono, ?_⟩
        change (subSeq m).1 ∘ ψ = (subSeq k).1 ∘ (g ∘ ψ)
        rw [hgeq]; rfl
  let φ : ℕ → ℕ := fun n => (subSeq (n + 1)).1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    let ψ := Classical.choose (hstep_sub (subSeq (n + 1)).1 (n + 1) (subSeq (n + 1)).2)
    have hψ_mono : StrictMono ψ :=
      (Classical.choose_spec (hstep_sub (subSeq (n + 1)).1 (n + 1) (subSeq (n + 1)).2)).1
    have hle : n + 1 ≤ ψ (n + 1) := hψ_mono.id_le (n + 1)
    have hlt : n < ψ (n + 1) := by omega
    exact (subSeq (n + 1)).2 hlt
  have hφ_dense_conv : ∀ k, ∃ a : ℂ, Filter.Tendsto (fun n => f (φ n) (d k)) Filter.atTop (nhds a) := by
    intro k
    obtain ⟨a, ha⟩ := hsub_tendsto k
    refine ⟨a, ?_⟩
    rw [Metric.tendsto_atTop] at ha ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ha ε hε
    refine ⟨max N k, fun n hn => ?_⟩
    obtain ⟨g, hg_mono, hgeq⟩ := hsub_tail (k + 1) (n + 1) (by omega)
    have hgn : n ≤ g n := hg_mono.id_le n
    have h1 : φ n = (subSeq (k + 1)).1 (g n) := by
      dsimp only [φ]; rw [hgeq]; rfl
    rw [h1]
    exact hN (g n) (by omega)
  -- Uniform Cauchy on every small closedBall z r (with closedBall z (3r) ⊆ W)
  have hball_cauchy : ∀ z ∈ W, ∀ r > 0, Metric.closedBall z (3 * r) ⊆ W →
      ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ w ∈ Metric.closedBall z r,
        dist (f (φ m) w) (f (φ n) w) < ε := by
    intro z hz r hr hcbW ε hε
    set δ : ℝ := min r (ε * r / 4)
    have hδ : 0 < δ := lt_min hr (by positivity)
    have hcov : Metric.closedBall z r ⊆ ⋃ k : ℕ, Metric.ball (d k) δ := by
      intro w hw
      have hwW : w ∈ W := hcbW (Metric.closedBall_subset_closedBall (by linarith) hw)
      obtain ⟨k, hk⟩ := hd_dense w hwW δ hδ
      exact mem_iUnion.mpr ⟨k, Metric.mem_ball.mpr (by rwa [dist_comm])⟩
    obtain ⟨S, hS_cov⟩ := (isCompact_closedBall z r).elim_finite_subcover
      (fun k => Metric.ball (d k) δ) (fun _ => Metric.isOpen_ball) hcov
    have hcauchy_k : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (f (φ m) (d k)) (f (φ n) (d k)) < ε / 3 := by
      intro k
      obtain ⟨a, ha⟩ := hφ_dense_conv k
      rw [Metric.tendsto_atTop] at ha
      obtain ⟨N, hN⟩ := ha (ε / 6) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      calc dist (f (φ m) (d k)) (f (φ n) (d k))
          ≤ dist (f (φ m) (d k)) a + dist a (f (φ n) (d k)) := dist_triangle _ _ _
        _ = dist (f (φ m) (d k)) a + dist (f (φ n) (d k)) a := by rw [dist_comm a]
        _ < ε / 6 + ε / 6 := add_lt_add (hN m hm) (hN n hn)
        _ = ε / 3 := by ring
    let N_of : ℕ → ℕ := fun k => Classical.choose (hcauchy_k k)
    let N : ℕ := S.sup N_of
    refine ⟨N, fun m hm n hn w hw => ?_⟩
    have hw_cov := hS_cov hw
    rw [mem_iUnion₂] at hw_cov
    obtain ⟨k, hkS, hk_ball⟩ := hw_cov
    have hk_cb : d k ∈ Metric.closedBall z (2 * r) := by
      rw [Metric.mem_closedBall]
      rw [Metric.mem_ball] at hk_ball
      calc dist (d k) z ≤ dist (d k) w + dist w z := dist_triangle _ _ _
        _ = dist w (d k) + dist w z := by rw [dist_comm]
        _ ≤ δ + r := add_le_add hk_ball.le (Metric.mem_closedBall.mp hw)
        _ ≤ 2 * r := by linarith [min_le_left r (ε * r / 4)]
    have hw_cb2 : w ∈ Metric.closedBall z (2 * r) :=
      Metric.closedBall_subset_closedBall (by linarith) hw
    have hwd : ‖w - d k‖ < ε * r / 4 := by
      have : dist w (d k) < δ := Metric.mem_ball.mp hk_ball
      rw [dist_eq_norm] at this
      exact this.trans_le (min_le_right _ _)
    have hterm : ∀ j, dist (f j w) (f j (d k)) < ε / 4 := fun j => by
      rw [dist_eq_norm]
      calc ‖f j w - f j (d k)‖ ≤ (1 / r) * ‖w - d k‖ := hlip z hz r hr hcbW j w hw_cb2 (d k) hk_cb
        _ < (1 / r) * (ε * r / 4) := mul_lt_mul_of_pos_left hwd (by positivity)
        _ = ε / 4 := by field_simp [hr.ne']
    have hmid : dist (f (φ m) (d k)) (f (φ n) (d k)) < ε / 3 := by
      have hNk : N_of k ≤ N := Finset.le_sup hkS
      exact Classical.choose_spec (hcauchy_k k) m (hNk.trans hm) n (hNk.trans hn)
    calc dist (f (φ m) w) (f (φ n) w)
        ≤ dist (f (φ m) w) (f (φ m) (d k)) + dist (f (φ m) (d k)) (f (φ n) w) := dist_triangle _ _ _
      _ ≤ dist (f (φ m) w) (f (φ m) (d k)) +
          (dist (f (φ m) (d k)) (f (φ n) (d k)) + dist (f (φ n) (d k)) (f (φ n) w)) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ = dist (f (φ m) w) (f (φ m) (d k)) + dist (f (φ m) (d k)) (f (φ n) (d k)) +
          dist (f (φ n) w) (f (φ n) (d k)) := by rw [dist_comm (f (φ n) (d k))]; ring
      _ < ε / 4 + ε / 3 + ε / 4 := by linarith [hterm (φ m), hterm (φ n), hmid]
      _ < ε := by linarith
  -- Pointwise convergence on all of W → define limit F
  have hpoint_conv : ∀ z ∈ W, ∃ a : ℂ, Filter.Tendsto (fun n => f (φ n) z) Filter.atTop (nhds a) := by
    intro z hz
    obtain ⟨r₀, hr₀, hball0⟩ := Metric.isOpen_iff.mp hWopen z hz
    set r : ℝ := r₀ / 4
    have hr : 0 < r := by positivity
    have hcbW : Metric.closedBall z (3 * r) ⊆ W := fun x hx =>
      hball0 (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by dsimp only [r]; linarith)))
    have hcauchy : CauchySeq (fun n => f (φ n) z) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hball_cauchy z hz r hr hcbW ε hε
      exact ⟨N, fun m hm n hn => hN m hm n hn z (Metric.mem_closedBall_self hr.le)⟩
    exact cauchySeq_tendsto_of_complete hcauchy
  let F : ℂ → ℂ := fun z => if hz : z ∈ W then Classical.choose (hpoint_conv z hz) else 0
  have hF_lim : ∀ z ∈ W, Filter.Tendsto (fun n => f (φ n) z) Filter.atTop (nhds (F z)) := fun z hz => by
    dsimp only [F]; rw [dif_pos hz]; exact Classical.choose_spec (hpoint_conv z hz)
  -- Uniform convergence on every closedBall z r (with closedBall z (3r) ⊆ W)
  have hball_unif : ∀ z ∈ W, ∀ r > 0, Metric.closedBall z (3 * r) ⊆ W →
      TendstoUniformlyOn (fun n => f (φ n)) F Filter.atTop (Metric.closedBall z r) := by
    intro z hz r hr hcbW
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hball_cauchy z hz r hr hcbW (ε / 2) (by positivity)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn w hw => ?_⟩
    have hwW : w ∈ W := hcbW (Metric.closedBall_subset_closedBall (by linarith) hw)
    have hlim : Filter.Tendsto (fun m => dist (f (φ m) w) (f (φ n) w)) Filter.atTop (nhds (dist (F w) (f (φ n) w))) :=
      (hF_lim w hwW).dist tendsto_const_nhds
    have hle : dist (F w) (f (φ n) w) ≤ ε / 2 :=
      le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, fun m hm => (hN m hm n hn w hw).le⟩)
    linarith
  have hloc_unif : TendstoLocallyUniformlyOn (fun n => f (φ n)) F Filter.atTop W := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hWopen]
    intro K hKW hKcomp
    have hrad : ∀ z ∈ K, ∃ r > 0, Metric.closedBall z (3 * r) ⊆ W := fun z hz => by
      obtain ⟨r₀, hr₀, hball0⟩ := Metric.isOpen_iff.mp hWopen z (hKW hz)
      exact ⟨r₀ / 4, by positivity, fun x hx =>
        hball0 (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith)))⟩
    let rad : ℂ → ℝ := fun z => if hz : z ∈ K then Classical.choose (hrad z hz) else 1
    have hrad_pos : ∀ z ∈ K, 0 < rad z := fun z hz => by
      dsimp only [rad]; rw [dif_pos hz]; exact (Classical.choose_spec (hrad z hz)).1
    have hrad_sub : ∀ z ∈ K, Metric.closedBall z (3 * rad z) ⊆ W := fun z hz => by
      dsimp only [rad]; rw [dif_pos hz]; exact (Classical.choose_spec (hrad z hz)).2
    have hcov : K ⊆ ⋃ z : K, Metric.ball z.1 (rad z.1) := fun z hz =>
      mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hrad_pos z hz)⟩
    obtain ⟨S, hS_cov⟩ := hKcomp.elim_finite_subcover
      (fun z : K => Metric.ball z.1 (rad z.1)) (fun _ => Metric.isOpen_ball) hcov
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hN_ex : ∀ z : K, ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ Metric.closedBall z.1 (rad z.1),
        dist (F w) (f (φ n) w) < ε := by
      intro z
      have hu := Metric.tendstoUniformlyOn_iff.mp
        (hball_unif z.1 (hKW z.2) (rad z.1) (hrad_pos z.1 z.2) (hrad_sub z.1 z.2)) ε hε
      exact Filter.eventually_atTop.mp hu
    let N : ℕ := S.sup (fun z => Classical.choose (hN_ex z))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn w hw => ?_⟩
    have hw_cov := hS_cov hw
    rw [mem_iUnion₂] at hw_cov
    obtain ⟨z, hzS, hw_ball⟩ := hw_cov
    have hNz : Classical.choose (hN_ex z) ≤ N :=
      Finset.le_sup (f := fun z => Classical.choose (hN_ex z)) hzS
    exact Classical.choose_spec (hN_ex z) n (hNz.trans hn) w (Metric.ball_subset_closedBall hw_ball)
  have hF_diff : DifferentiableOn ℂ F W :=
    hloc_unif.differentiableOn (Filter.Eventually.of_forall fun n => hf_diff (φ n)) hWopen
  -- Derivative convergence at z ∈ W via Cauchy derivative bound on f (φ n) - F
  have hderiv_lim : ∀ z ∈ W, Filter.Tendsto (fun n => deriv (f (φ n)) z) Filter.atTop (nhds (deriv F z)) := by
    intro z hz
    obtain ⟨r₀, hr₀, hball0⟩ := Metric.isOpen_iff.mp hWopen z hz
    set r : ℝ := r₀ / 4
    have hr : 0 < r := by positivity
    have hcbW : Metric.closedBall z (3 * r) ⊆ W := fun x hx =>
      hball0 (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by dsimp only [r]; linarith)))
    have hcb1W : Metric.closedBall z r ⊆ W :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hcbW
    have hunif := Metric.tendstoUniformlyOn_iff.mp (hball_unif z hz r hr hcbW)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif (ε * r / 2) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    have hdcl : DiffContOnCl ℂ (fun x => f (φ n) x - F x) (Metric.ball z r) := by
      have hdiff_sub : DifferentiableOn ℂ (fun x => f (φ n) x - F x) W := (hf_diff (φ n)).sub hF_diff
      exact ⟨hdiff_sub.mono (Metric.ball_subset_closedBall.trans hcb1W),
        hdiff_sub.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hcb1W)⟩
    have hbd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdcl
      (C := ε * r / 2) fun x hx => by
        have h1 := hN n hn x (Metric.sphere_subset_closedBall hx)
        rw [dist_comm, dist_eq_norm] at h1
        exact h1.le
    have hderiv_sub : deriv (fun x => f (φ n) x - F x) z = deriv (f (φ n)) z - deriv F z :=
      deriv_sub ((hf_diff (φ n)).differentiableAt (hWopen.mem_nhds hz))
        (hF_diff.differentiableAt (hWopen.mem_nhds hz))
    rw [hderiv_sub] at hbd
    rw [dist_eq_norm]
    have hlt : ε * r / 2 / r < ε := by
      have : ε * r / 2 / r = ε / 2 := by field_simp [hr.ne']
      linarith
    exact hbd.trans_lt hlt
  exact ⟨φ, F, hφ_mono, hF_diff, hloc_unif, hderiv_lim⟩

private lemma hurwitz_injOn {W : Set ℂ} (hWopen : IsOpen W) (hWconn : IsPreconnected W)
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hf_diff : ∀ n, DifferentiableOn ℂ (f n) W)
    (hf_inj : ∀ n, Set.InjOn (f n) W)
    (hlim : TendstoLocallyUniformlyOn f F Filter.atTop W)
    {z₀ : ℂ} (hz₀ : z₀ ∈ W) (hdz₀ : deriv F z₀ ≠ 0) :
    Set.InjOn F W := by
  have hF_diff : DifferentiableOn ℂ F W :=
    hlim.differentiableOn (Filter.Eventually.of_forall hf_diff) hWopen
  have hF_an : AnalyticOnNhd ℂ F W := hF_diff.analyticOnNhd hWopen
  intro z₁ hz₁ z₂ hz₂ hFeq
  by_contra hne
  set w₀ : ℂ := F z₁
  have hnot_const : ∀ z ∈ W, ¬ ∀ᶠ x in nhds z, F x = F z := by
    intro z hz hconst
    have heq_on : Set.EqOn F (fun _ => F z) W :=
      hF_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hWconn hz hconst
    have hev_z0 : F =ᶠ[nhds z₀] fun _ => F z :=
      Filter.eventually_of_mem (hWopen.mem_nhds hz₀) heq_on
    have hd0 : deriv F z₀ = 0 := by
      rw [hev_z0.deriv_eq]; simp
    exact hdz₀ hd0
  obtain ⟨m₁, hm₁, _, r₁, hr₁, hprop₁⟩ := hasWind_analytic_zero hWopen hF_diff hz₁ (hnot_const z₁ hz₁)
  obtain ⟨m₂, hm₂, _, r₂, hr₂, hprop₂⟩ := hasWind_analytic_zero hWopen hF_diff hz₂ (hnot_const z₂ hz₂)
  set r : ℝ := min (min r₁ r₂) (dist z₁ z₂ / 3)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (div_pos (dist_pos.mpr hne) (by norm_num))
  have hdisj : Disjoint (Metric.closedBall z₁ r) (Metric.closedBall z₂ r) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 := Metric.mem_closedBall.mp hx1
    have h2 := Metric.mem_closedBall.mp hx2
    have htri := dist_triangle z₁ x z₂
    rw [dist_comm z₁ x] at htri
    have hr3 : r ≤ dist z₁ z₂ / 3 := min_le_right _ _
    linarith [dist_pos.mpr hne]
  obtain ⟨hcb₁W, hne₁, hwind₁⟩ := hprop₁ r hr ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hcb₂W, hne₂, hwind₂⟩ := hprop₂ r hr ((min_le_left _ _).trans (min_le_right _ _))
  -- Wait: hprop₂ uses F z₂ which equals w₀ = F z₁!
  have hfind_zero : ∀ (c : ℂ) (m : ℕ), 1 ≤ m → Metric.closedBall c r ⊆ W →
      (∀ z ∈ Metric.closedBall c r, z ≠ c → F z ≠ w₀) →
      HasWind (fun t => F (c + (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) - w₀) (m : ℤ) →
      ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ Metric.closedBall c r, f n a = w₀ := by
    intro c m hm hcbW hne_c hwind_c
    let circ : ℝ → ℂ := fun t => c + (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
    have hcirc_mem : ∀ t : ℝ, circ t ∈ Metric.closedBall c r := fun t => by
      rw [Metric.mem_closedBall, dist_eq_norm]; dsimp only [circ]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
        mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have hcirc_ne : ∀ t : ℝ, circ t ≠ c := fun t h => by
      have : (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = 0 := by
        dsimp only [circ] at h; linear_combination h
      rcases mul_eq_zero.mp this with hr0 | hexp
      · exact hr.ne' (Complex.ofReal_eq_zero.mp hr0)
      · exact Complex.exp_ne_zero _ hexp
    have hcirc_cont : Continuous circ := by dsimp only [circ]; fun_prop
    have hcirc_end : circ 1 = circ 0 := by
      dsimp only [circ]
      have h1 : Complex.exp ((2 * Real.pi * (1 : ℝ) : ℝ) * Complex.I) = 1 := by
        simp [Complex.exp_two_pi_mul_I]
      have h0 : Complex.exp ((2 * Real.pi * (0 : ℝ) : ℝ) * Complex.I) = 1 := by simp
      rw [h1, h0]
    have hFc : ContinuousOn (fun t => F (circ t) - w₀) (Icc 0 1) :=
      (hF_diff.continuousOn.comp hcirc_cont.continuousOn fun t _ => hcbW (hcirc_mem t)).sub continuousOn_const
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (continuous_norm.comp_continuousOn hFc)
    set μ : ℝ := ‖F (circ t₀) - w₀‖
    have hμ : 0 < μ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne_c (circ t₀) (hcirc_mem t₀) (hcirc_ne t₀)))
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hWopen).mp hlim
      (Metric.closedBall c r) hcbW (isCompact_closedBall c r)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif μ hμ)
    refine ⟨N, fun n hn => ?_⟩
    by_contra hno
    push Not at hno
    have hfn_cont : ContinuousOn (fun t => f n (circ t) - w₀) (Icc 0 1) :=
      ((hf_diff n).continuousOn.comp hcirc_cont.continuousOn fun t _ => hcbW (hcirc_mem t)).sub continuousOn_const
    have hwind_m : HasWind (fun t => f n (circ t) - w₀) (m : ℤ) := by
      apply hasWind_of_close hFc hfn_cont
        (fun t _ => sub_ne_zero.mpr (hne_c (circ t) (hcirc_mem t) (hcirc_ne t)))
        (by simp [hcirc_end]) (by simp [hcirc_end]) _ hwind_c
      intro t ht
      have hsub : f n (circ t) - w₀ - (F (circ t) - w₀) = f n (circ t) - F (circ t) := by ring
      rw [hsub]
      have h1 := hN n hn (circ t) (hcirc_mem t)
      rw [dist_comm, dist_eq_norm] at h1
      exact h1.trans_le (hmin ht)
    have hwind_0 : HasWind (fun t => f n (circ t) - w₀) 0 :=
      hasWind_of_nonvanishing_closedBall hr
        (((hf_diff n).continuousOn.mono hcbW).sub continuousOn_const)
        (fun z hz => sub_ne_zero.mpr (hno z hz))
    have hm0 : (m : ℤ) = 0 := hasWind_unique hwind_m hwind_0
    omega
  obtain ⟨N₁, hN₁⟩ := hfind_zero z₁ m₁ hm₁ hcb₁W hne₁ hwind₁
  obtain ⟨N₂, hN₂⟩ := hfind_zero z₂ m₂ hm₂ hcb₂W
    (fun z hz hzc => by rw [hFeq]; exact hne₂ z hz hzc)
    (by simpa [w₀, hFeq] using hwind₂)
  set N : ℕ := max N₁ N₂
  obtain ⟨a₁, ha₁_cb, ha₁_eq⟩ := hN₁ N (le_max_left _ _)
  obtain ⟨a₂, ha₂_cb, ha₂_eq⟩ := hN₂ N (le_max_right _ _)
  have ha_eq : a₁ = a₂ := hf_inj N (hcb₁W ha₁_cb) (hcb₂W ha₂_cb) (ha₁_eq.trans ha₂_eq.symm)
  exact Set.disjoint_left.mp hdisj ha₁_cb (ha_eq ▸ ha₂_cb)

private lemma exists_biholomorphism_ball {W : Set ℂ} (hWopen : IsOpen W)
    (hWconn : IsConnected W) (hWbdd : Bornology.IsBounded W) (hWc_conn : IsConnected Wᶜ) :
    ∃ (f g : ℂ → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      DifferentiableOn ℂ g W ∧
      Set.MapsTo f (Metric.ball 0 1) W ∧
      Set.MapsTo g W (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, g (f w) = w) ∧
      (∀ z ∈ W, f (g z) = z) := by
  obtain ⟨z₀, hz₀⟩ := hWconn.nonempty
  let ℱ : Set (ℂ → ℂ) :=
    {g | DifferentiableOn ℂ g W ∧ Set.InjOn g W ∧ Set.MapsTo g W (Metric.ball 0 1) ∧ g z₀ = 0}
  -- ℱ is nonempty via affine rescaling
  obtain ⟨R0, hR0⟩ := hWbdd.subset_ball z₀
  set R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let g₀ : ℂ → ℂ := fun z => (z - z₀) / (R : ℂ)
  have hg₀_mem : g₀ ∈ ℱ := by
    refine ⟨(differentiableOn_id.sub (differentiableOn_const z₀)).div_const (R : ℂ), ?_, ?_, ?_⟩
    · intro x _ y _ hxy
      have h1 := mul_right_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne'))
        (by simpa only [g₀, div_eq_mul_inv] using hxy)
      linear_combination h1
    · intro z hz
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [g₀]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, div_lt_one hR_pos]
      have h1 : dist z z₀ < R0 := Metric.mem_ball.mp (hR0 hz)
      rw [dist_eq_norm] at h1
      exact h1.trans_le (le_max_left _ _)
    · simp [g₀]
  have hg₀_deriv : ‖deriv g₀ z₀‖ = 1 / R := by
    have hd : HasDerivAt g₀ ((R : ℂ)⁻¹) z₀ := by
      have h1 := ((hasDerivAt_id z₀).sub (hasDerivAt_const z₀ z₀)).div_const (R : ℂ)
      have heq : ((1 : ℂ) - 0) / (R : ℂ) = (R : ℂ)⁻¹ := by ring
      rw [heq] at h1; exact h1
    rw [hd.deriv, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, one_div]
  -- ‖deriv g z₀‖ is bounded above on ℱ
  obtain ⟨r₀, hr₀, hball0⟩ := Metric.isOpen_iff.mp hWopen z₀ hz₀
  set r : ℝ := r₀ / 2
  have hr : 0 < r := by positivity
  have hcb_r : Metric.closedBall z₀ r ⊆ W := fun x hx =>
    hball0 (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by dsimp only [r]; linarith)))
  let D : Set ℝ := (fun g => ‖deriv g z₀‖) '' ℱ
  have hD_ne : D.Nonempty := ⟨‖deriv g₀ z₀‖, g₀, hg₀_mem, rfl⟩
  have hD_bdd : BddAbove D := by
    refine ⟨1 / r, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have hdcl : DiffContOnCl ℂ g (Metric.ball z₀ r) :=
      ⟨hg.1.mono (Metric.ball_subset_closedBall.trans hcb_r),
        hg.1.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hcb_r)⟩
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdcl
      fun x hx => by
        have h1 : ‖g x‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using hg.2.2.1 (hcb_r (Metric.sphere_subset_closedBall hx))
        exact h1.le
  set M : ℝ := sSup D
  have hM_pos : 0 < M := by
    have hle : ‖deriv g₀ z₀‖ ≤ M := le_csSup hD_bdd ⟨g₀, hg₀_mem, rfl⟩
    rw [hg₀_deriv] at hle
    exact (by positivity : 0 < 1 / R).trans_le hle
  -- Choose maximizing sequence gSeq n ∈ ℱ with ‖deriv (gSeq n) z₀‖ > M - 1 / (n + 1)
  have hex_seq : ∀ n : ℕ, ∃ g, g ∈ ℱ ∧ M - 1 / ((n : ℝ) + 1) < ‖deriv g z₀‖ := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < M := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨v, ⟨g, hg, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hD_ne hlt
    exact ⟨g, hg, hv⟩
  let gSeq : ℕ → ℂ → ℂ := fun n => Classical.choose (hex_seq n)
  have hgSeq_mem : ∀ n, gSeq n ∈ ℱ := fun n => (Classical.choose_spec (hex_seq n)).1
  have hgSeq_gt : ∀ n : ℕ, M - 1 / ((n : ℝ) + 1) < ‖deriv (gSeq n) z₀‖ := fun n =>
    (Classical.choose_spec (hex_seq n)).2
  -- Extract convergent subsequence via Montel
  obtain ⟨φ, g, hφ_mono, hg_diff, hloc_unif, hderiv_lim⟩ :=
    montel_compactness hWopen hWconn.nonempty (fun n => (hgSeq_mem n).1)
      (fun n z hz => by
        have : ‖gSeq n z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using (hgSeq_mem n).2.2.1 hz
        exact this.le)
  have hdg_norm : ‖deriv g z₀‖ = M := by
    have hlim_norm : Filter.Tendsto (fun n => ‖deriv (gSeq (φ n)) z₀‖) Filter.atTop (nhds ‖deriv g z₀‖) :=
      (hderiv_lim z₀ hz₀).norm
    have hle : ‖deriv g z₀‖ ≤ M :=
      le_of_tendsto hlim_norm (Filter.Eventually.of_forall fun n =>
        le_csSup hD_bdd ⟨gSeq (φ n), hgSeq_mem (φ n), rfl⟩)
    have hge : M ≤ ‖deriv g z₀‖ := by
      have hlo_lim : Filter.Tendsto (fun n : ℕ => M - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds M) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub h1
      refine le_of_tendsto_of_tendsto hlo_lim hlim_norm (Filter.Eventually.of_forall fun n => ?_)
      have hφn : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ_mono.id_le n
      have hinv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [hgSeq_gt (φ n)]
    exact le_antisymm hle hge
  have hdg_ne : deriv g z₀ ≠ 0 := norm_pos_iff.mp (hdg_norm ▸ hM_pos)
  have hg_z0 : g z₀ = 0 := by
    have hlim0 : Filter.Tendsto (fun n => gSeq (φ n) z₀) Filter.atTop (nhds (g z₀)) :=
      hloc_unif.tendsto_at hz₀
    have hconst0 : (fun n => gSeq (φ n) z₀) = fun _ => (0 : ℂ) := by
      ext n; exact (hgSeq_mem (φ n)).2.2.2
    rw [hconst0] at hlim0
    exact tendsto_nhds_unique hlim0 tendsto_const_nhds
  have hg_inj : Set.InjOn g W :=
    hurwitz_injOn hWopen hWconn.isPreconnected (fun n => (hgSeq_mem (φ n)).1)
      (fun n => (hgSeq_mem (φ n)).2.1) hloc_unif hz₀ hdg_ne
  have hg_maps : Set.MapsTo g W (Metric.ball 0 1) := by
    have hle1 : ∀ z ∈ W, ‖g z‖ ≤ 1 := fun z hz => by
      have hlimz := (hloc_unif.tendsto_at hz).norm
      exact le_of_tendsto hlimz (Filter.Eventually.of_forall fun n => by
        have : ‖gSeq (φ n) z‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using (hgSeq_mem (φ n)).2.2.1 hz
        exact this.le)
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    rcases (hle1 z hz).lt_or_eq with hlt | heq1
    · exact hlt
    · exfalso
      have hmax : IsMaxOn (norm ∘ g) W z := fun w hw => by
        change ‖g w‖ ≤ ‖g z‖; rw [heq1]; exact hle1 w hw
      have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hWconn.isPreconnected hWopen
        hg_diff hz hmax
      have hev : g =ᶠ[nhds z₀] fun _ => g z := Filter.eventually_of_mem (hWopen.mem_nhds hz₀) hconst
      have : deriv g z₀ = 0 := by rw [hev.deriv_eq]; simp
      exact hdg_ne this
  -- Prove surjectivity g '' W = Metric.ball 0 1 via Koebe square-root trick
  have hg_surj : g '' W = Metric.ball 0 1 := by
    apply Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hg_maps hz)
    intro a ha
    by_contra ha_not
    have ha_norm : ‖a‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ha
    have ha_ne0 : a ≠ 0 := fun h0 => ha_not ⟨z₀, hz₀, hg_z0.trans h0.symm⟩
    let h : ℂ → ℂ := fun z => diskAut a (g z)
    have hh_diff : DifferentiableOn ℂ h W := (diskAut_differentiableOn ha_norm).comp hg_diff hg_maps
    have hh_ne : ∀ z ∈ W, h z ≠ 0 := fun z hz h0 => by
      have hgz : ‖g z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hg_maps hz
      have hden := diskAut_den_ne ha_norm hgz
      dsimp only [h, diskAut] at h0
      have : g z - a = 0 := (div_eq_zero_iff.mp h0).resolve_right hden
      exact ha_not ⟨z, hz, sub_eq_zero.mp this⟩
    obtain ⟨s, hs_diff, hs_sq⟩ := exists_holomorphic_sqrt hWopen hWconn hWbdd hWc_conn hh_diff hh_ne
    have hs_maps : Set.MapsTo s W (Metric.ball 0 1) := fun z hz => by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖s z‖ ^ 2 = ‖h z‖ := by rw [← norm_pow, hs_sq z hz]
      have h2 : ‖h z‖ < 1 := diskAut_mapsTo ha_norm (by simpa [Metric.mem_ball, dist_zero_right] using hg_maps hz)
      nlinarith [norm_nonneg (s z)]
    have hs_inj : Set.InjOn s W := fun x hx y hy hxy => by
      have hhxy : h x = h y := by rw [← hs_sq x hx, ← hs_sq y hy, hxy]
      exact hg_inj hx hy (diskAut_injOn ha_norm (hg_maps hx) (hg_maps hy) hhxy)
    set b : ℂ := s z₀
    have hb_norm : ‖b‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hs_maps hz₀
    have hb_sq : b ^ 2 = -a := by
      calc b ^ 2 = h z₀ := hs_sq z₀ hz₀
        _ = diskAut a 0 := by dsimp only [h]; rw [hg_z0]
        _ = -a := diskAut_zero
    have hb_norm_sq : ‖b‖ ^ 2 = ‖a‖ := by
      rw [← norm_pow, hb_sq, norm_neg]
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr fun h0 => by
      rw [h0, zero_pow two_ne_zero] at hb_sq; exact ha_ne0 (neg_eq_zero.mp hb_sq.symm)
    let G : ℂ → ℂ := fun z => diskAut b (s z)
    have hG_mem : G ∈ ℱ := by
      refine ⟨(diskAut_differentiableOn hb_norm).comp hs_diff hs_maps, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        exact hs_inj hx hy (diskAut_injOn hb_norm (hs_maps hx) (hs_maps hy) hxy)
      · intro z hz
        rw [Metric.mem_ball, dist_zero_right]
        exact diskAut_mapsTo hb_norm (by simpa [Metric.mem_ball, dist_zero_right] using hs_maps hz)
      · dsimp only [G]; exact diskAut_self
    -- Compute ‖deriv G z₀‖ = (1 + ‖b‖^2) / (2 * ‖b‖) * M > M!
    have hdh : HasDerivAt h ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) * deriv g z₀) z₀ := by
      have h1 := diskAut_hasDerivAt (a := a) (z := 0) ha_norm (by simp)
      have h1' : HasDerivAt (diskAut a) (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) (g z₀) := by
        rw [hg_z0]; simpa using h1
      exact h1'.comp z₀ (hg_diff.differentiableAt (hWopen.mem_nhds hz₀)).hasDerivAt
    have hds_rel : 2 * b * deriv s z₀ = (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) * deriv g z₀ := by
      have hs_d := (hs_diff.differentiableAt (hWopen.mem_nhds hz₀)).hasDerivAt
      have hsq_d : HasDerivAt (fun z => s z ^ 2) (2 * b * deriv s z₀) z₀ := by
        have h1 := hs_d.pow 2
        have hd : ((2 : ℕ) : ℂ) * s z₀ ^ (2 - 1) * deriv s z₀ = 2 * b * deriv s z₀ := by
          dsimp only [b]; norm_num
        rw [hd] at h1; exact h1
      have hev : (fun z => s z ^ 2) =ᶠ[nhds z₀] h :=
        Filter.eventually_of_mem (hWopen.mem_nhds hz₀) hs_sq
      exact (hsq_d.congr_of_eventuallyEq hev.symm).unique hdh
    have hdG : HasDerivAt G ((1 - ((‖b‖ ^ 2 : ℝ) : ℂ))⁻¹ * deriv s z₀) z₀ := by
      have h1 := diskAut_hasDerivAt (a := b) (z := b) hb_norm hb_norm
      have hcb : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1b_ne : (1 : ℂ) - ((‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        intro h0
        have : ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) = 0 := by push_cast at h0 ⊢; exact h0
        have : 1 - ‖b‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp this
        nlinarith [norm_nonneg b]
      have hval : (1 - ((‖b‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ b * b) ^ 2 =
          (1 - ((‖b‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
        rw [hcb]; field_simp [h1b_ne]
      rw [hval] at h1
      exact h1.comp z₀ (hs_diff.differentiableAt (hWopen.mem_nhds hz₀)).hasDerivAt
    have hdG_norm : ‖deriv G z₀‖ = (1 + ‖b‖ ^ 2) / (2 * ‖b‖) * M := by
      rw [hdG.deriv, norm_mul, norm_inv]
      have h1b_pos : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
      have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      have h1b_n : ‖(1 : ℂ) - ((‖b‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖b‖ ^ 2 := by
        have heq : (1 : ℂ) - ((‖b‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1b_pos]
      have h1a_n : ‖(1 : ℂ) - ((‖a‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖a‖ ^ 2 := by
        have heq : (1 : ℂ) - ((‖a‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1a_pos]
      have hds_n : 2 * ‖b‖ * ‖deriv s z₀‖ = (1 - ‖a‖ ^ 2) * M := by
        have h1 := congrArg norm hds_rel
        rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_mul, h1a_n, hdg_norm] at h1
        exact h1
      have hds_eq : ‖deriv s z₀‖ = (1 - ‖a‖ ^ 2) * M / (2 * ‖b‖) := by
        rw [eq_div_iff (by positivity)]; linarith
      rw [h1b_n, hds_eq, ← hb_norm_sq]
      field_simp [h1b_pos.ne', hb_pos.ne']
      ring
    have hgt_M : M < ‖deriv G z₀‖ := by
      rw [hdG_norm]
      have hfrac : 1 < (1 + ‖b‖ ^ 2) / (2 * ‖b‖) := by
        rw [one_lt_div (by positivity)]
        nlinarith [hb_norm]
      nlinarith
    exact not_lt_of_ge (le_csSup hD_bdd ⟨G, hG_mem, rfl⟩) hgt_M
  obtain ⟨f, hf_diff, hf_maps, hgf, hfg⟩ := holo_injOn_inv hWopen hg_diff hg_inj hg_surj
  exact ⟨f, g, hf_diff, hg_diff, hf_maps, hg_maps, hgf, hfg⟩

/-! ## Section 7: Carathéodory boundary homeomorphism, uniqueness, and assembly -/

private lemma det_realProd (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun v => (v 0, v 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun ⟨a, b⟩ ⟨c, d⟩ => by ext i; fin_cases i <;> simp
      map_smul' := fun r ⟨a, b⟩ => by ext i; fin_cases i <;> simp }
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun e
  have hb0 : b 0 = (1, 0) := by
    apply e.injective
    ext i; fin_cases i <;> simp [b, e]
  have hb1 : b 1 = (0, 1) := by
    apply e.injective
    ext i; fin_cases i <;> simp [b, e]
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix b L.toLinearMap, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b L.toLinearMap 0 0 = (L (1, 0)).1 := by
    rw [LinearMap.toMatrix_apply, hb0]; simp [b, e]
  have h10 : LinearMap.toMatrix b b L.toLinearMap 1 0 = (L (1, 0)).2 := by
    rw [LinearMap.toMatrix_apply, hb0]; simp [b, e]
  have h01 : LinearMap.toMatrix b b L.toLinearMap 0 1 = (L (0, 1)).1 := by
    rw [LinearMap.toMatrix_apply, hb1]; simp [b, e]
  have h11 : LinearMap.toMatrix b b L.toLinearMap 1 1 = (L (0, 1)).2 := by
    rw [LinearMap.toMatrix_apply, hb1]; simp [b, e]
  rw [h00, h11, h01, h10]

private lemma sq_integral_le_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc a b)) :
    (∫ x in a..b, h x) ^ 2 ≤ (b - a) * ∫ x in a..b, (h x) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · set I₁ : ℝ := ∫ x in a..b, h x
    set I₂ : ℝ := ∫ x in a..b, (h x) ^ 2
    set t : ℝ := I₁ / (b - a)
    have hint1 : IntervalIntegrable h MeasureTheory.volume a b := hc.intervalIntegrable_of_Icc hab
    have hint2 : IntervalIntegrable (fun x => (h x) ^ 2) MeasureTheory.volume a b :=
      (hc.pow 2).intervalIntegrable_of_Icc hab
    have hnonneg : 0 ≤ ∫ x in a..b, (h x - t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
    have hexpand : ∫ x in a..b, (h x - t) ^ 2 = I₂ - 2 * t * I₁ + t ^ 2 * (b - a) := by
      have heq : (fun x => (h x - t) ^ 2) = fun x => ((h x) ^ 2 - (2 * t) * h x) + t ^ 2 := by
        ext x; ring
      rw [heq, intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * t))) intervalIntegrable_const,
        intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [I₁, I₂]; ring
    rw [hexpand] at hnonneg
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hmul : 0 ≤ (b - a) * (I₂ - 2 * t * I₁ + t ^ 2 * (b - a)) := mul_nonneg hba.le hnonneg
    have hsimp : (b - a) * (I₂ - 2 * t * I₁ + t ^ 2 * (b - a)) = (b - a) * I₂ - I₁ ^ 2 := by
      dsimp only [t]; field_simp [hba.ne']; ring
    linarith

private noncomputable def arcPt (ζ : ℂ) (r ψ : ℝ) : ℂ :=
  ζ * (1 - (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))

private lemma arcPt_dist_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr : 0 ≤ r) (ψ : ℝ) :
    dist (arcPt ζ r ψ) ζ = r := by
  rw [dist_eq_norm]
  have hsub : arcPt ζ r ψ - ζ = -(ζ * (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by
    dsimp only [arcPt]; ring
  rw [hsub, norm_neg, norm_mul, norm_mul, hζ, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma arcPt_norm_sq {ζ : ℂ} (hζ : ‖ζ‖ = 1) (r ψ : ℝ) :
    ‖arcPt ζ r ψ‖ ^ 2 = 1 - 2 * r * Real.cos ψ + r ^ 2 := by
  dsimp only [arcPt]
  rw [norm_mul, hζ, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, one_mul]
  have hre : (starRingEnd ℂ ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))).re = r * Real.cos ψ := by
    rw [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  rw [hre]; ring

private lemma arcPt_mem_ball_of_lt_arccos {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r ψ : ℝ}
    (hr0 : 0 < r) (hr2 : r < 2) (hψ : |ψ| < Real.arccos (r / 2)) :
    arcPt ζ r ψ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hcos : r / 2 < Real.cos ψ := by
    have harc_le : Real.arccos (r / 2) ≤ Real.pi := Real.arccos_le_pi _
    have h1 : Real.cos (Real.arccos (r / 2)) < Real.cos |ψ| :=
      Real.strictAntiOn_cos ⟨abs_nonneg ψ, hψ.le.trans harc_le⟩
        ⟨Real.arccos_nonneg _, harc_le⟩ hψ
    rw [Real.cos_arccos (by linarith) (by linarith), Real.cos_abs] at h1
    exact h1
  have hsq : ‖arcPt ζ r ψ‖ ^ 2 < 1 := by
    rw [arcPt_norm_sq hζ r ψ]; nlinarith
  nlinarith [norm_nonneg (arcPt ζ r ψ)]

private lemma arcPt_norm_at_arccos {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    ‖arcPt ζ r (Real.arccos (r / 2))‖ = 1 ∧ ‖arcPt ζ r (-Real.arccos (r / 2))‖ = 1 := by
  have h1 : ‖arcPt ζ r (Real.arccos (r / 2))‖ ^ 2 = 1 := by
    rw [arcPt_norm_sq hζ, Real.cos_arccos (by linarith) (by linarith)]; ring
  have h2 : ‖arcPt ζ r (-Real.arccos (r / 2))‖ ^ 2 = 1 := by
    rw [arcPt_norm_sq hζ, Real.cos_neg, Real.cos_arccos (by linarith) (by linarith)]; ring
  constructor <;> nlinarith [norm_nonneg (arcPt ζ r (Real.arccos (r / 2))),
    norm_nonneg (arcPt ζ r (-Real.arccos (r / 2)))]

private lemma wolff_good_radius {W : Set ℂ} (hWbdd : Bornology.IsBounded W)
    {f g : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) W)
    (hgf : ∀ w ∈ Metric.ball (0 : ℂ) 1, g (f w) = w)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) (1 / 2), ∃ C : ℝ, 0 < C ∧ Real.sqrt (Real.pi * C) < ε / 2 ∧
      (∫⁻ ψ in Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)),
        ENNReal.ofReal (r * ‖deriv f (arcPt ζ r ψ)‖ ^ 2) ∂MeasureTheory.volume) ≤
      ENNReal.ofReal (C / r) := by
  classical
  obtain ⟨R0, hR0⟩ := hWbdd.subset_ball (0 : ℂ)
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hW_ball : ∀ w ∈ W, ‖w‖ < R := fun w hw =>
    lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hR0 hw) (le_max_left _ _)
  have hvol_lt_top : MeasureTheory.volume (Metric.ball (0 : ℝ × ℝ) R) < ⊤ :=
    MeasureTheory.measure_ball_lt_top
  set A : ℝ := (MeasureTheory.volume (Metric.ball (0 : ℝ × ℝ) R)).toReal
  have hA_nonneg : 0 ≤ A := ENNReal.toReal_nonneg
  have hA_ofReal : ENNReal.ofReal A = MeasureTheory.volume (Metric.ball (0 : ℝ × ℝ) R) :=
    ENNReal.ofReal_toReal hvol_lt_top.ne
  -- Choose δ ∈ (0, 1/4) so small that √(π * (2A + 1) / log(1/δ)) < ε
  set K : ℝ := max 2 (Real.pi * (2 * A + 1) / (ε / 2) ^ 2 + 1)
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  have hK_gt : Real.pi * (2 * A + 1) / (ε / 2) ^ 2 < K := by
    have := le_max_right 2 (Real.pi * (2 * A + 1) / (ε / 2) ^ 2 + 1); linarith
  set δ : ℝ := Real.exp (-K)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt_quarter : δ < 1 / 4 := by
    have h1 : Real.exp (-2 : ℝ) < 1 / 4 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (4 : ℝ) < Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [this]; nlinarith
      rw [Real.exp_neg]
      rw [inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      norm_num; exact hsq
    have h2 : Real.exp (-K) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    exact lt_of_le_of_lt h2 h1
  have hsqrt_lt_half : Real.sqrt δ < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hδ_lt_sqrt : δ < Real.sqrt δ := by
    have h1 : δ < 1 := by linarith
    have h2 : δ ^ 2 < δ := by nlinarith
    have h3 : Real.sqrt (δ ^ 2) < Real.sqrt δ := Real.sqrt_lt_sqrt (sq_nonneg δ) h2
    rwa [Real.sqrt_sq hδ_pos.le] at h3
  have hlog_inv : Real.log (1 / δ) = K := by
    dsimp only [δ]; rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  -- Define open set S ⊆ ℝ × ℝ and map Ψ : ℝ × ℝ → ℝ × ℝ
  let S : Set (ℝ × ℝ) :=
    {p | δ < p.1 ∧ p.1 < Real.sqrt δ ∧ -Real.arccos (p.1 / 2) < p.2 ∧ p.2 < Real.arccos (p.1 / 2)}
  have hS_open : IsOpen S := by
    have h1 : IsOpen {p : ℝ × ℝ | δ < p.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {p : ℝ × ℝ | p.1 < Real.sqrt δ} := isOpen_lt continuous_fst continuous_const
    have h3 : IsOpen {p : ℝ × ℝ | -Real.arccos (p.1 / 2) < p.2} :=
      isOpen_lt ((Real.continuous_arccos.comp (continuous_fst.div_const 2)).neg) continuous_snd
    have h4 : IsOpen {p : ℝ × ℝ | p.2 < Real.arccos (p.1 / 2)} :=
      isOpen_lt continuous_snd (Real.continuous_arccos.comp (continuous_fst.div_const 2))
    have heq : S = {p : ℝ × ℝ | δ < p.1} ∩ ({p : ℝ × ℝ | p.1 < Real.sqrt δ} ∩
        ({p : ℝ × ℝ | -Real.arccos (p.1 / 2) < p.2} ∩ {p : ℝ × ℝ | p.2 < Real.arccos (p.1 / 2)})) := by
      ext p; simp [S]
    rw [heq]; exact h1.inter (h2.inter (h3.inter h4))
  have hS_ball : ∀ p ∈ S, arcPt ζ p.1 p.2 ∈ Metric.ball (0 : ℂ) 1 := fun p hp =>
    arcPt_mem_ball_of_lt_arccos hζ (hδ_pos.trans hp.1) (by linarith [hp.2.1])
      (abs_lt.mpr ⟨hp.2.2.1, hp.2.2.2⟩)
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => Complex.equivRealProdCLM (f (arcPt ζ p.1 p.2))
  have hΨ_inj : Set.InjOn Ψ S := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hf_eq : f (arcPt ζ p₁.1 p₁.2) = f (arcPt ζ p₂.1 p₂.2) :=
      Complex.equivRealProdCLM.injective heq
    have harc_eq : arcPt ζ p₁.1 p₁.2 = arcPt ζ p₂.1 p₂.2 := by
      have h1 := hgf _ (hS_ball p₁ hp₁)
      have h2 := hgf _ (hS_ball p₂ hp₂)
      rw [← h1, ← h2, hf_eq]
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ]; exact zero_lt_one)
    have hmul_eq : (p₁.1 : ℂ) * Complex.exp ((p₁.2 : ℂ) * Complex.I) =
        (p₂.1 : ℂ) * Complex.exp ((p₂.2 : ℂ) * Complex.I) := by
      dsimp only [arcPt] at harc_eq
      have h1 := mul_left_cancel₀ hζ_ne harc_eq
      linear_combination -h1
    have hr_eq : p₁.1 = p₂.1 := by
      have hn := congrArg norm hmul_eq
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (hδ_pos.trans hp₁.1), abs_of_pos (hδ_pos.trans hp₂.1)] at hn
      exact hn
    have hexp_eq : Complex.exp ((p₁.2 : ℂ) * Complex.I) = Complex.exp ((p₂.2 : ℂ) * Complex.I) := by
      rw [hr_eq] at hmul_eq
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hδ_pos.trans hp₂.1).ne') hmul_eq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hI : ((p₁.2 - p₂.2 : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi) * Complex.I := by
      push_cast at hk ⊢; linear_combination hk
    have hsub : p₁.2 - p₂.2 = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
    have harc_lt1 : Real.arccos (p₁.1 / 2) < Real.pi / 2 := by
      have hpos : 0 < p₁.1 / 2 := by linarith [hδ_pos.trans hp₁.1]
      rw [← Real.arccos_zero]
      exact Real.strictAntiOn_arccos ⟨by norm_num, zero_le_one⟩ ⟨by linarith, by linarith [hp₁.2.1]⟩ hpos
    have harc_lt2 : Real.arccos (p₂.1 / 2) < Real.pi / 2 := by
      rw [← hr_eq]; exact harc_lt1
    have hdiff_lt : |p₁.2 - p₂.2| < Real.pi := by
      rw [abs_lt]; constructor <;> linarith [hp₁.2.2.1, hp₁.2.2.2, hp₂.2.2.1, hp₂.2.2.2]
    have hk_abs : |(k : ℝ)| < 1 := by
      rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdiff_lt
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      rcases abs_lt.mp hk_abs with ⟨h1, h2⟩
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    have hψ_eq : p₁.2 = p₂.2 := by rw [hk0, Int.cast_zero, zero_mul] at hsub; linarith
    exact Prod.ext hr_eq hψ_eq
  -- Compute real Fréchet derivative Ψ' of Ψ on S and its determinant = p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2
  let Darc : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ := fun p =>
    (-ζ * Complex.exp ((p.2 : ℂ) * Complex.I)) •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    (-ζ * (p.1 : ℂ) * Complex.I * Complex.exp ((p.2 : ℂ) * Complex.I)) •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  let Ψ' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
    Complex.equivRealProdCLM.toContinuousLinearMap.comp
      (((ContinuousLinearMap.toSpanSingleton ℂ (deriv f (arcPt ζ p.1 p.2))).restrictScalars ℝ).comp
        (Darc p))
  have hΨ_deriv : ∀ p ∈ S, HasFDerivWithinAt Ψ (Ψ' p) S p := by
    intro p hp
    have harc_d : HasFDerivAt (fun q : ℝ × ℝ => arcPt ζ q.1 q.2) (Darc p) p := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 : ℂ))
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
        Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => (q.2 : ℂ))
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
        Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_snd
      have hexp_c : HasDerivAt (fun z : ℂ => Complex.exp (z * Complex.I))
          (Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I) (p.2 : ℂ) := by
        have hlin : HasDerivAt (fun z : ℂ => z * Complex.I) Complex.I (p.2 : ℂ) := by
          have h := (hasDerivAt_id (p.2 : ℂ)).mul_const Complex.I
          have hd : (1 : ℂ) * Complex.I = Complex.I := one_mul _
          rw [hd] at h; exact h
        exact hlin.cexp
      have hexp_f : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp ((q.2 : ℂ) * Complex.I))
          ((Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
        have hc := (hexp_c.hasFDerivAt.restrictScalars ℝ).comp p h2
        have hdeq : ((ContinuousLinearMap.toSpanSingleton ℂ
            (Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I)).restrictScalars ℝ).comp
            (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) =
            (Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
          apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
          simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
        rw [hdeq] at hc; exact hc
      have hprod := h1.mul hexp_f
      have hsub := (hasFDerivAt_const (1 : ℂ) p).sub hprod
      have hmul := hsub.const_mul ζ
      have hdeq : ζ • (0 - ((p.1 : ℂ) • ((Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) +
          Complex.exp ((p.2 : ℂ) * Complex.I) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))) = Darc p := by
        apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
        simp [Darc]; ring
      rw [hdeq] at hmul; exact hmul
    have hf_d : HasFDerivAt f
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f (arcPt ζ p.1 p.2))).restrictScalars ℝ)
        (arcPt ζ p.1 p.2) :=
      ((hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hS_ball p hp))).hasDerivAt.hasFDerivAt).restrictScalars ℝ
    have hfull : HasFDerivAt Ψ (Ψ' p) p :=
      Complex.equivRealProdCLM.hasFDerivAt.comp p (hf_d.comp p harc_d)
    exact hfull.hasFDerivWithinAt
  have hΨ'_det : ∀ p ∈ S, |(Ψ' p).det| = p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2 := by
    intro p hp
    rw [det_realProd]
    set v : ℂ := deriv f (arcPt ζ p.1 p.2) * (-ζ * Complex.exp ((p.2 : ℂ) * Complex.I))
    have h10 : Ψ' p (1, 0) = (v.re, v.im) := by
      have hd10 : Darc p (1, 0) = -ζ * Complex.exp ((p.2 : ℂ) * Complex.I) := by
        simp [Darc]
      have hmul10 : ((ContinuousLinearMap.toSpanSingleton ℂ
          (deriv f (arcPt ζ p.1 p.2))).restrictScalars ℝ) (Darc p (1, 0)) = v := by
        rw [hd10]; simp [ContinuousLinearMap.toSpanSingleton_apply, v, mul_comm]
      change Complex.equivRealProdCLM (((ContinuousLinearMap.toSpanSingleton ℂ
          (deriv f (arcPt ζ p.1 p.2))).restrictScalars ℝ) (Darc p (1, 0))) = (v.re, v.im)
      rw [hmul10]; rfl
    have h01 : Ψ' p (0, 1) = (-(p.1 * v.im), p.1 * v.re) := by
      have hd01 : Darc p (0, 1) = -ζ * (p.1 : ℂ) * Complex.I * Complex.exp ((p.2 : ℂ) * Complex.I) := by
        simp [Darc]
      have hmul01 : ((ContinuousLinearMap.toSpanSingleton ℂ
          (deriv f (arcPt ζ p.1 p.2))).restrictScalars ℝ) (Darc p (0, 1)) =
          (p.1 : ℂ) * Complex.I * v := by
        rw [hd01]; simp [ContinuousLinearMap.toSpanSingleton_apply, v]; ring
      change Complex.equivRealProdCLM (((ContinuousLinearMap.toSpanSingleton ℂ
          (deriv f (arcPt ζ p.1 p.2))).restrictScalars ℝ) (Darc p (0, 1))) = (-(p.1 * v.im), p.1 * v.re)
      rw [hmul01]
      ext
      · change ((p.1 : ℂ) * Complex.I * v).re = -(p.1 * v.im)
        simp [Complex.mul_re, Complex.mul_im]
      · change ((p.1 : ℂ) * Complex.I * v).im = p.1 * v.re
        simp [Complex.mul_re, Complex.mul_im]
    rw [h10, h01]
    have hnorm_v : ‖v‖ = ‖deriv f (arcPt ζ p.1 p.2)‖ := by
      dsimp only [v]
      rw [norm_mul, norm_mul, norm_neg, hζ, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    have hval : v.re * (p.1 * v.re) - -(p.1 * v.im) * v.im = p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2 := by
      have hsq : v.re * v.re + v.im * v.im = ‖v‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [← hnorm_v]; linear_combination p.1 * hsq
    rw [hval, abs_of_nonneg (mul_nonneg (hδ_pos.trans hp.1).le (sq_nonneg _))]
  -- Change of variables on S ⊆ ℝ × ℝ
  have hΨ_sub : Ψ '' S ⊆ Metric.ball (0 : ℝ × ℝ) R := by
    rintro _ ⟨p, hp, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hw : ‖f (arcPt ζ p.1 p.2)‖ < R := hW_ball _ (hf_maps (hS_ball p hp))
    have hnorm : ‖Complex.equivRealProdCLM (f (arcPt ζ p.1 p.2))‖ ≤ ‖f (arcPt ζ p.1 p.2)‖ := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨Complex.abs_re_le_norm _, Complex.abs_im_le_norm _⟩
    exact hnorm.trans_lt hw
  have hcov_eq := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) hS_open.measurableSet hΨ_deriv hΨ_inj
    (fun _ => (1 : ENNReal))
  have hvol_bd : ∫⁻ p in S, ENNReal.ofReal (p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2) ∂MeasureTheory.volume ≤
      ENNReal.ofReal A := by
    have h1 : ∫⁻ p in S, ENNReal.ofReal (p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2) ∂MeasureTheory.volume =
        ∫⁻ p in S, ENNReal.ofReal |(Ψ' p).det| * 1 ∂MeasureTheory.volume := by
      apply MeasureTheory.setLIntegral_congr_fun hS_open.measurableSet
      intro p hp; dsimp only; rw [hΨ'_det p hp, mul_one]
    rw [h1, ← hcov_eq, MeasureTheory.setLIntegral_const, one_mul, hA_ofReal]
    exact MeasureTheory.measure_mono hΨ_sub
  -- Tonelli on ℝ × ℝ → double lintegral bound
  have hint_meas : Measurable (S.indicator fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2)) := by
    have hcont_S : ContinuousOn (fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2)) S := by
      have harc_c : Continuous (fun p : ℝ × ℝ => arcPt ζ p.1 p.2) := by unfold arcPt; fun_prop
      have hderiv_c : ContinuousOn (fun p : ℝ × ℝ => ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2) S :=
        (continuous_norm.comp_continuousOn
          (((hf_diff.deriv Metric.isOpen_ball).continuousOn).comp harc_c.continuousOn hS_ball)).pow 2
      exact ENNReal.continuous_ofReal.comp_continuousOn (continuous_fst.continuousOn.mul hderiv_c)
    refine measurable_of_isOpen fun U hU => ?_
    have hopen_inter : IsOpen (S ∩ (fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2)) ⁻¹' U) := by
      rw [isOpen_iff_mem_nhds]
      rintro p ⟨hpS, hpU⟩
      have h1 := hcont_S p hpS
      rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (hS_open.mem_nhds hpS)] at h1
      exact Filter.inter_mem (hS_open.mem_nhds hpS) (h1 (hU.mem_nhds hpU))
    by_cases h0 : (0 : ENNReal) ∈ U
    · have heq : (S.indicator fun p : ℝ × ℝ =>
          ENNReal.ofReal (p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2)) ⁻¹' U =
          Sᶜ ∪ (S ∩ (fun p : ℝ × ℝ =>
            ENNReal.ofReal (p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2)) ⁻¹' U) := by
        ext p; by_cases hp : p ∈ S <;> simp [hp, h0]
      rw [heq]; exact hS_open.measurableSet.compl.union hopen_inter.measurableSet
    · have heq : (S.indicator fun p : ℝ × ℝ =>
          ENNReal.ofReal (p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2)) ⁻¹' U =
          S ∩ (fun p : ℝ × ℝ =>
            ENNReal.ofReal (p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2)) ⁻¹' U := by
        ext p; by_cases hp : p ∈ S <;> simp [hp, h0]
      rw [heq]; exact hopen_inter.measurableSet
  have htonelli : ∫⁻ r in Ioo δ (Real.sqrt δ),
      (∫⁻ ψ in Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)),
        ENNReal.ofReal (r * ‖deriv f (arcPt ζ r ψ)‖ ^ 2) ∂MeasureTheory.volume) ∂MeasureTheory.volume ≤
      ENNReal.ofReal A := by
    have h1 : ∫⁻ p in S, ENNReal.ofReal (p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2) ∂MeasureTheory.volume =
        ∫⁻ r, ∫⁻ ψ, S.indicator (fun p : ℝ × ℝ =>
          ENNReal.ofReal (p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2)) (r, ψ) ∂MeasureTheory.volume ∂MeasureTheory.volume := by
      rw [← MeasureTheory.lintegral_indicator hS_open.measurableSet,
        MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
        MeasureTheory.lintegral_prod _ hint_meas.aemeasurable]
    rw [h1] at hvol_bd
    have h2 : ∫⁻ r in Ioo δ (Real.sqrt δ),
        (∫⁻ ψ in Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)),
          ENNReal.ofReal (r * ‖deriv f (arcPt ζ r ψ)‖ ^ 2) ∂MeasureTheory.volume) ∂MeasureTheory.volume =
        ∫⁻ r, ∫⁻ ψ, S.indicator (fun p : ℝ × ℝ =>
          ENNReal.ofReal (p.1 * ‖deriv f (arcPt ζ p.1 p.2)‖ ^ 2)) (r, ψ) ∂MeasureTheory.volume ∂MeasureTheory.volume := by
      rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo]
      congr 1; ext r
      by_cases hr : r ∈ Ioo δ (Real.sqrt δ)
      · rw [Set.indicator_of_mem hr, ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
        congr 1; ext ψ
        by_cases hψ : ψ ∈ Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2))
        · rw [Set.indicator_of_mem hψ, Set.indicator_of_mem (show (r, ψ) ∈ S from ⟨hr.1, hr.2, hψ.1, hψ.2⟩)]
        · rw [Set.indicator_of_notMem hψ, Set.indicator_of_notMem fun h => hψ ⟨h.2.2.1, h.2.2.2⟩]
      · rw [Set.indicator_of_notMem hr]
        symm; apply MeasureTheory.lintegral_eq_zero_iff' (by fun_prop) |>.mpr
        exact Filter.Eventually.of_forall fun ψ =>
          Set.indicator_of_notMem (fun h => hr ⟨h.1, h.2.1⟩) _
    rwa [h2]
  -- Extract a good radius r ∈ Ioo δ (√δ) with E(r) ≤ ENNReal.ofReal (C / r)
  set C : ℝ := (2 * A + 1) / K
  have hC_pos : 0 < C := by positivity
  have hex_r : ∃ r ∈ Ioo δ (Real.sqrt δ),
      (∫⁻ ψ in Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)),
        ENNReal.ofReal (r * ‖deriv f (arcPt ζ r ψ)‖ ^ 2) ∂MeasureTheory.volume) ≤
      ENNReal.ofReal (C / r) := by
    by_contra hno
    push Not at hno
    have hlog_int : ∫ r in δ..(Real.sqrt δ), C / r = A + 1 / 2 := by
      have hderiv : ∀ r ∈ Set.uIcc δ (Real.sqrt δ),
          HasDerivAt (fun x => C * Real.log x) (C / r) r := by
        intro r hr
        rw [Set.uIcc_of_le hδ_lt_sqrt.le] at hr
        have h1 := (Real.hasDerivAt_log (hδ_pos.trans_le hr.1).ne').const_mul C
        have hd : C * r⁻¹ = C / r := by rw [div_eq_mul_inv]
        rw [hd] at h1; exact h1
      have hc : ContinuousOn (fun r => C / r) (Icc δ (Real.sqrt δ)) :=
        continuousOn_const.div continuousOn_id fun r hr => (hδ_pos.trans_le hr.1).ne'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hc.intervalIntegrable_of_Icc hδ_lt_sqrt.le)
      rw [hftc, Real.log_sqrt hδ_pos.le]
      have hlogδ : Real.log δ = -K := by dsimp only [δ]; rw [Real.log_exp]
      rw [hlogδ]; dsimp only [C]
      have hK_ne : K ≠ 0 := by linarith
      field_simp [hK_ne]; ring
    have hlint_C : ∫⁻ r in Ioo δ (Real.sqrt δ), ENNReal.ofReal (C / r) ∂MeasureTheory.volume =
        ENNReal.ofReal (A + 1 / 2) := by
      have hc : ContinuousOn (fun r => C / r) (Icc δ (Real.sqrt δ)) :=
        continuousOn_const.div continuousOn_id fun r hr => (hδ_pos.trans_le hr.1).ne'
      have hint : MeasureTheory.IntegrableOn (fun r => C / r) (Ioc δ (Real.sqrt δ)) MeasureTheory.volume :=
        (hc.intervalIntegrable_of_Icc hδ_lt_sqrt.le).1
      have hIoo_ae : MeasureTheory.volume.restrict (Ioo δ (Real.sqrt δ)) =
          MeasureTheory.volume.restrict (Ioc δ (Real.sqrt δ)) :=
        MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc
      rw [hIoo_ae, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Filter.eventually_of_mem (MeasureTheory.ae_restrict_mem measurableSet_Ioc) fun r hr =>
          div_nonneg hC_pos.le (hδ_pos.trans hr.1).le)]
      rw [← intervalIntegral.integral_of_le hδ_lt_sqrt.le, hlog_int]
    have hmono : ∫⁻ r in Ioo δ (Real.sqrt δ), ENNReal.ofReal (C / r) ∂MeasureTheory.volume ≤
        ∫⁻ r in Ioo δ (Real.sqrt δ),
          (∫⁻ ψ in Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)),
            ENNReal.ofReal (r * ‖deriv f (arcPt ζ r ψ)‖ ^ 2) ∂MeasureTheory.volume) ∂MeasureTheory.volume := by
      apply MeasureTheory.setLIntegral_mono' measurableSet_Ioo
      intro r hr; exact (hno r hr).le
    have hle : ENNReal.ofReal (A + 1 / 2) ≤ ENNReal.ofReal A := by
      rw [← hlint_C]; exact hmono.trans htonelli
    have hle' : A + 1 / 2 ≤ A := (ENNReal.ofReal_le_ofReal_iff hA_nonneg).mp hle
    linarith
  obtain ⟨r, hr, hEr⟩ := hex_r
  have hsqrt_bd : Real.sqrt (Real.pi * C) < ε / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    dsimp only [C]
    have hK_pos : 0 < K := by linarith
    rw [← mul_div_assoc, div_lt_iff₀ hK_pos]
    have h1 := (div_lt_iff₀ (sq_pos_of_pos (by positivity : 0 < ε / 2))).mp hK_gt
    linarith
  exact ⟨r, ⟨hδ_pos.trans hr.1, hr.2.trans hsqrt_lt_half⟩, C, hC_pos, hsqrt_bd, hEr⟩

private lemma holder_endpoint_limit_right {h : ℝ → ℂ} {β C : ℝ} (hβ_pos : 0 < β) (hC_pos : 0 < C)
    (hholder : ∀ a b : ℝ, -β < a → a ≤ b → b < β → ‖h b - h a‖ ≤ Real.sqrt ((b - a) * C)) :
    ∃ p : ℂ, Filter.Tendsto h (nhdsWithin β (Ioo (-β) β)) (nhds p) := by
  have hseq : CauchySeq (fun n : ℕ => h (β - β / ((n : ℝ) + 2))) := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (β * C / η ^ 2)
    refine ⟨N, fun m hm n hn => ?_⟩
    set am : ℝ := β - β / ((m : ℝ) + 2)
    set an : ℝ := β - β / ((n : ℝ) + 2)
    have ham_lo : -β < am := by
      have : β / ((m : ℝ) + 2) < β := div_lt_self hβ_pos (by linarith)
      dsimp only [am]; linarith
    have han_lo : -β < an := by
      have : β / ((n : ℝ) + 2) < β := div_lt_self hβ_pos (by linarith)
      dsimp only [an]; linarith
    have ham_hi : am < β := by dsimp only [am]; linarith [div_pos hβ_pos (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
    have han_hi : an < β := by dsimp only [an]; linarith [div_pos hβ_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hdiff_lt : |an - am| < η ^ 2 / C := by
      have h1 : β / ((m : ℝ) + 2) < η ^ 2 / C := by
        have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hposm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        rw [div_lt_div_iff₀ hposm hC_pos]
        have h2 : β * C / η ^ 2 < (m : ℝ) + 2 := by linarith
        have h3 := (div_lt_iff₀ (sq_pos_of_pos hη)).mp h2
        linarith
      have h2 : β / ((n : ℝ) + 2) < η ^ 2 / C := by
        have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hposn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [div_lt_div_iff₀ hposn hC_pos]
        have h2' : β * C / η ^ 2 < (n : ℝ) + 2 := by linarith
        have h3 := (div_lt_iff₀ (sq_pos_of_pos hη)).mp h2'
        linarith
      have hpm : 0 < β / ((m : ℝ) + 2) := div_pos hβ_pos (by positivity)
      have hpn : 0 < β / ((n : ℝ) + 2) := div_pos hβ_pos (by positivity)
      rw [abs_lt]; dsimp only [am, an]; constructor <;> linarith
    rcases le_total am an with hle | hle
    · rw [dist_comm, dist_eq_norm]
      refine (hholder am an ham_lo hle han_hi).trans_lt ?_
      rw [Real.sqrt_lt' hη]
      have h1 : an - am < η ^ 2 / C := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdiff_lt
      have h2 := mul_lt_mul_of_pos_right h1 hC_pos
      rwa [div_mul_cancel₀ _ hC_pos.ne'] at h2
    · rw [dist_eq_norm]
      refine (hholder an am han_lo hle ham_hi).trans_lt ?_
      rw [Real.sqrt_lt' hη]
      have h1 : am - an < η ^ 2 / C := by
        have : |an - am| = am - an := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        rwa [this] at hdiff_lt
      have h2 := mul_lt_mul_of_pos_right h1 hC_pos
      rwa [div_mul_cancel₀ _ hC_pos.ne'] at h2
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hseq
  refine ⟨p, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  rw [Metric.tendsto_atTop] at hp
  obtain ⟨N, hN⟩ := hp (η / 2) (by positivity)
  set δ₁ : ℝ := min (β / ((N : ℝ) + 2)) ((η / 2) ^ 2 / C)
  refine ⟨δ₁, lt_min (by positivity) (by positivity), fun ψ hψ hdist => ?_⟩
  have hdist' : β - ψ < δ₁ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hψ.2)] at hdist; exact hdist
  obtain ⟨M, hM⟩ := exists_nat_gt (β / (β - ψ))
  set n : ℕ := max N M
  set an : ℝ := β - β / ((n : ℝ) + 2)
  have hψ_lt_an : ψ < an := by
    dsimp only [an]
    have h1 : β / ((n : ℝ) + 2) < β - ψ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have hMle : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N M
      have h2 := (div_lt_iff₀ (sub_pos.mpr hψ.2)).mp hM
      nlinarith [sub_pos.mpr hψ.2]
    linarith
  have han_lt : an < β := by dsimp only [an]; linarith [div_pos hβ_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have h1 : dist (h ψ) (h an) < η / 2 := by
    rw [dist_comm, dist_eq_norm]
    refine (hholder ψ an hψ.1 hψ_lt_an.le han_lt).trans_lt ?_
    rw [Real.sqrt_lt' (by positivity)]
    have h2 : an - ψ < (η / 2) ^ 2 / C := lt_trans (by linarith) (hdist'.trans_le (min_le_right _ _))
    have h3 := mul_lt_mul_of_pos_right h2 hC_pos
    rwa [div_mul_cancel₀ _ hC_pos.ne'] at h3
  have h2 : dist (h an) p < η / 2 := hN n (le_max_left N M)
  calc dist (h ψ) p
      ≤ dist (h ψ) (h an) + dist (h an) p := dist_triangle _ _ _
    _ < η / 2 + η / 2 := add_lt_add h1 h2
    _ = η := add_halves η

private lemma wolff_crosscut {W Γ : Set ℂ} (hWopen : IsOpen W) (hWbdd : Bornology.IsBounded W)
    (hWfr : frontier W = Γ) {f g : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg_diff : DifferentiableOn ℂ g W)
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) W)
    (hg_maps : Set.MapsTo g W (Metric.ball 0 1))
    (hgf : ∀ w ∈ Metric.ball (0 : ℂ) 1, g (f w) = w)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) (1 / 2), ∃ c : ℝ → ℂ,
      ContinuousOn c (Icc (-Real.arccos (r / 2)) (Real.arccos (r / 2))) ∧
      (∀ ψ ∈ Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)), c ψ = f (arcPt ζ r ψ)) ∧
      c (-Real.arccos (r / 2)) ∈ Γ ∧
      c (Real.arccos (r / 2)) ∈ Γ ∧
      (∀ ψ₁ ∈ Icc (-Real.arccos (r / 2)) (Real.arccos (r / 2)),
        ∀ ψ₂ ∈ Icc (-Real.arccos (r / 2)) (Real.arccos (r / 2)), ‖c ψ₁ - c ψ₂‖ < ε) := by
  classical
  obtain ⟨r, ⟨hr_pos, hr_half⟩, C, hC_pos, hsqrt_bd, hEr⟩ :=
    wolff_good_radius hWbdd hf_diff hf_maps hgf hζ hε
  set β : ℝ := Real.arccos (r / 2)
  have hβ_pos : 0 < β := Real.arccos_pos.mpr (by linarith)
  have hβ_le : β ≤ Real.pi / 2 := by
    have : 0 ≤ r / 2 := by linarith
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos this
  -- Hölder-1/2 bound on every interior subinterval [a, b] ⊆ (-β, β)
  have hholder : ∀ a b : ℝ, -β < a → a ≤ b → b < β →
      ‖f (arcPt ζ r b) - f (arcPt ζ r a)‖ ≤ Real.sqrt ((b - a) * C) := by
    intro a b ha hab hb
    have hsub_Ioo : Icc a b ⊆ Ioo (-β) β := fun ψ hψ => ⟨ha.trans_le hψ.1, hψ.2.trans_lt hb⟩
    have hsub_ball : ∀ ψ ∈ Icc a b, arcPt ζ r ψ ∈ Metric.ball (0 : ℂ) 1 := fun ψ hψ =>
      arcPt_mem_ball_of_lt_arccos hζ hr_pos (by linarith) (abs_lt.mpr (hsub_Ioo hψ))
    have hderiv_arc : ∀ ψ ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => f (arcPt ζ r t))
          (deriv f (arcPt ζ r ψ) * (-ζ * (r : ℂ) * Complex.I * Complex.exp ((ψ : ℂ) * Complex.I))) ψ := by
      intro ψ hψ
      rw [Set.uIcc_of_le hab] at hψ
      have hlin : HasDerivAt (fun t : ℝ => arcPt ζ r t)
          (-ζ * (r : ℂ) * Complex.I * Complex.exp ((ψ : ℂ) * Complex.I)) ψ := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ψ := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I ψ := by
          have h := h1.mul_const Complex.I
          have hd : (1 : ℂ) * Complex.I = Complex.I := one_mul _
          rw [hd] at h; exact h
        have h3 := ((hasDerivAt_const ψ (1 : ℂ)).sub (h2.cexp.const_mul (r : ℂ))).const_mul ζ
        have hd : ζ * (0 - (r : ℂ) * (Complex.exp ((ψ : ℂ) * Complex.I) * Complex.I)) =
            -ζ * (r : ℂ) * Complex.I * Complex.exp ((ψ : ℂ) * Complex.I) := by ring
        rw [hd] at h3; exact h3
      have hfd := (hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub_ball ψ hψ))).hasDerivAt
      have hcomp := (hfd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ψ hlin
      have hd : (ContinuousLinearMap.toSpanSingleton ℂ (deriv f (arcPt ζ r ψ))).restrictScalars ℝ
          (-ζ * (r : ℂ) * Complex.I * Complex.exp ((ψ : ℂ) * Complex.I)) =
          deriv f (arcPt ζ r ψ) * (-ζ * (r : ℂ) * Complex.I * Complex.exp ((ψ : ℂ) * Complex.I)) := by
        simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
      rw [← hd]; exact hcomp
    have harc_c : Continuous (fun t : ℝ => arcPt ζ r t) := by unfold arcPt; fun_prop
    have hc_df : ContinuousOn (fun t : ℝ => deriv f (arcPt ζ r t)) (Icc a b) :=
      ((hf_diff.deriv Metric.isOpen_ball).continuousOn).comp harc_c.continuousOn hsub_ball
    have hc_integrand : ContinuousOn
        (fun t : ℝ => deriv f (arcPt ζ r t) * (-ζ * (r : ℂ) * Complex.I * Complex.exp ((t : ℂ) * Complex.I)))
        (Icc a b) :=
      hc_df.mul (by fun_prop)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_arc
      (hc_integrand.intervalIntegrable_of_Icc hab)
    have hnorm_deriv : ∀ t : ℝ,
        ‖deriv f (arcPt ζ r t) * (-ζ * (r : ℂ) * Complex.I * Complex.exp ((t : ℂ) * Complex.I))‖ =
        r * ‖deriv f (arcPt ζ r t)‖ := fun t => by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, hζ, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr_pos, Complex.norm_I, Complex.norm_exp_ofReal_mul_I]
      ring
    have hnorm_le : ‖f (arcPt ζ r b) - f (arcPt ζ r a)‖ ≤ ∫ t in a..b, r * ‖deriv f (arcPt ζ r t)‖ := by
      rw [← hftc]
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
        (f := fun t : ℝ => deriv f (arcPt ζ r t) * (-ζ * (r : ℂ) * Complex.I * Complex.exp ((t : ℂ) * Complex.I))) hab
      simpa only [hnorm_deriv] using h1
    have hsq_int : ∫ t in a..b, r * ‖deriv f (arcPt ζ r t)‖ ^ 2 ≤ C / r := by
      have hc2 : ContinuousOn (fun t : ℝ => r * ‖deriv f (arcPt ζ r t)‖ ^ 2) (Icc a b) :=
        continuousOn_const.mul ((continuous_norm.comp_continuousOn hc_df).pow 2)
      have hint2 : MeasureTheory.IntegrableOn (fun t : ℝ => r * ‖deriv f (arcPt ζ r t)‖ ^ 2) (Ioc a b) MeasureTheory.volume :=
        (hc2.intervalIntegrable_of_Icc hab).1
      have hof : ENNReal.ofReal (∫ t in a..b, r * ‖deriv f (arcPt ζ r t)‖ ^ 2) ≤ ENNReal.ofReal (C / r) := by
        rw [intervalIntegral.integral_of_le hab,
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint2
            (Filter.Eventually.of_forall fun t => mul_nonneg hr_pos.le (sq_nonneg _))]
        exact (MeasureTheory.lintegral_mono_set (Ioc_subset_Icc_self.trans hsub_Ioo)).trans hEr
      exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hC_pos.le hr_pos.le)).mp hof
    have hsq_scaled : ∫ t in a..b, (r * ‖deriv f (arcPt ζ r t)‖) ^ 2 ≤ C := by
      have heq : (fun t : ℝ => (r * ‖deriv f (arcPt ζ r t)‖) ^ 2) =
          fun t => r * (r * ‖deriv f (arcPt ζ r t)‖ ^ 2) := by ext t; ring
      rw [heq, intervalIntegral.integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hsq_int hr_pos.le
      rwa [mul_div_cancel₀ C hr_pos.ne'] at h1
    have hcs := sq_integral_le_mul_integral_sq (h := fun t => r * ‖deriv f (arcPt ζ r t)‖) hab
      (continuousOn_const.mul (continuous_norm.comp_continuousOn hc_df))
    have hsq_bd : (∫ t in a..b, r * ‖deriv f (arcPt ζ r t)‖) ^ 2 ≤ (b - a) * C :=
      hcs.trans (mul_le_mul_of_nonneg_left hsq_scaled (sub_nonneg.mpr hab))
    have hbd2 : ∫ t in a..b, r * ‖deriv f (arcPt ζ r t)‖ ≤ Real.sqrt ((b - a) * C) := by
      rw [← Real.sqrt_sq (intervalIntegral.integral_nonneg hab fun t _ => mul_nonneg hr_pos.le (norm_nonneg _))]
      exact Real.sqrt_le_sqrt hsq_bd
    exact hnorm_le.trans hbd2
  obtain ⟨pP, hpP⟩ := holder_endpoint_limit_right hβ_pos hC_pos hholder
  obtain ⟨pM, hpM_neg⟩ := holder_endpoint_limit_right (h := fun ψ => f (arcPt ζ r (-ψ))) hβ_pos hC_pos
    (fun a b ha hab hb => by
      rw [norm_sub_rev]
      have h1 := hholder (-b) (-a) (by linarith) (by linarith) (by linarith)
      have h2 : -a - -b = b - a := by ring
      rwa [h2] at h1)
  have hpM : Filter.Tendsto (fun ψ => f (arcPt ζ r ψ)) (nhdsWithin (-β) (Ioo (-β) β)) (nhds pM) := by
    have hneg : Filter.Tendsto (fun ψ : ℝ => -ψ) (nhdsWithin (-β) (Ioo (-β) β)) (nhdsWithin β (Ioo (-β) β)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_neg.continuousAt (x := -β)).tendsto.mono_left nhdsWithin_le_nhds
      · exact Filter.eventually_of_mem self_mem_nhdsWithin fun ψ hψ => ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
    have hcomp := hpM_neg.comp hneg
    simpa [Function.comp_def] using hcomp
  let c : ℝ → ℂ := fun ψ => if ψ ≤ -β then pM else if β ≤ ψ then pP else f (arcPt ζ r ψ)
  have hc_Ioo : ∀ ψ ∈ Ioo (-β) β, c ψ = f (arcPt ζ r ψ) := fun ψ hψ => by
    dsimp only [c]; rw [if_neg (not_le.mpr hψ.1), if_neg (not_le.mpr hψ.2)]
  have hc_neg : c (-β) = pM := by dsimp only [c]; rw [if_pos le_rfl]
  have hc_pos : c β = pP := by dsimp only [c]; rw [if_neg (by linarith), if_pos le_rfl]
  have hc_cont : ContinuousOn c (Icc (-β) β) := by
    intro ψ hψ
    by_cases h1 : ψ = -β
    · subst h1
      rw [ContinuousWithinAt, hc_neg, Metric.tendsto_nhdsWithin_nhds]
      intro η hη
      obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hpM η hη
      refine ⟨min δ₁ (2 * β), lt_min hδ₁ (by positivity), fun t ht hdt => ?_⟩
      by_cases ht0 : t = -β
      · subst ht0; rw [hc_neg, dist_self]; exact hη
      · have ht_Ioo : t ∈ Ioo (-β) β :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), by
            have : t - (-β) < 2 * β := by
              have hdt' : |t - (-β)| < 2 * β := by simpa only [Real.dist_eq] using hdt.trans_le (min_le_right _ _)
              exact (abs_lt.mp hdt').2
            linarith⟩
        rw [hc_Ioo t ht_Ioo]
        exact hball1 ht_Ioo (hdt.trans_le (min_le_left _ _))
    · by_cases h2 : ψ = β
      · subst h2
        rw [ContinuousWithinAt, hc_pos, Metric.tendsto_nhdsWithin_nhds]
        intro η hη
        obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hpP η hη
        refine ⟨min δ₁ (2 * β), lt_min hδ₁ (by positivity), fun t ht hdt => ?_⟩
        by_cases ht0 : t = β
        · subst ht0; rw [hc_pos, dist_self]; exact hη
        · have ht_Ioo : t ∈ Ioo (-β) β :=
            ⟨by
              have hdt' : |t - β| < 2 * β := by simpa only [Real.dist_eq] using hdt.trans_le (min_le_right _ _)
              linarith [(abs_lt.mp hdt').1],
             lt_of_le_of_ne ht.2 ht0⟩
          rw [hc_Ioo t ht_Ioo]
          exact hball1 ht_Ioo (hdt.trans_le (min_le_left _ _))
      · have hψ_Ioo : ψ ∈ Ioo (-β) β := ⟨lt_of_le_of_ne hψ.1 (Ne.symm h1), lt_of_le_of_ne hψ.2 h2⟩
        have harc_c : Continuous (fun t : ℝ => arcPt ζ r t) := by unfold arcPt; fun_prop
        have hfc : ContinuousAt (fun t : ℝ => f (arcPt ζ r t)) ψ :=
          (hf_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds
            (arcPt_mem_ball_of_lt_arccos hζ hr_pos (by linarith) (abs_lt.mpr hψ_Ioo)))).comp harc_c.continuousAt
        have hev : c =ᶠ[nhds ψ] fun t => f (arcPt ζ r t) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hψ_Ioo) hc_Ioo
        exact (hfc.congr hev.symm).continuousWithinAt
  -- Endpoints pM, pP lie in Γ = frontier W
  have hend_mem : ∀ (e : ℝ) (p : ℂ), (e = β ∨ e = -β) →
      Filter.Tendsto (fun ψ => f (arcPt ζ r ψ)) (nhdsWithin e (Ioo (-β) β)) (nhds p) → p ∈ Γ := by
    intro e p he hlim
    have hne_nhds : (nhdsWithin e (Ioo (-β) β)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by linarith)]
      rcases he with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hp_cl : p ∈ closure W := by
      refine mem_closure_of_tendsto hlim ?_
      exact Filter.eventually_of_mem self_mem_nhdsWithin fun ψ hψ =>
        hf_maps (arcPt_mem_ball_of_lt_arccos hζ hr_pos (by linarith) (abs_lt.mpr hψ))
    have hp_notW : p ∉ W := by
      intro hpW
      have hgc : ContinuousAt g p := hg_diff.continuousOn.continuousAt (hWopen.mem_nhds hpW)
      have hglim : Filter.Tendsto (fun ψ => g (f (arcPt ζ r ψ))) (nhdsWithin e (Ioo (-β) β)) (nhds (g p)) :=
        hgc.tendsto.comp hlim
      have harc_lim : Filter.Tendsto (fun ψ => arcPt ζ r ψ) (nhdsWithin e (Ioo (-β) β)) (nhds (arcPt ζ r e)) :=
        ((by unfold arcPt; fun_prop : Continuous (fun ψ => arcPt ζ r ψ)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have hev : (fun ψ => g (f (arcPt ζ r ψ))) =ᶠ[nhdsWithin e (Ioo (-β) β)] fun ψ => arcPt ζ r ψ :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun ψ hψ =>
          hgf _ (arcPt_mem_ball_of_lt_arccos hζ hr_pos (by linarith) (abs_lt.mpr hψ))
      have heq_gp : g p = arcPt ζ r e := tendsto_nhds_unique (hglim.congr' hev) harc_lim
      have hnorm1 : ‖arcPt ζ r e‖ = 1 := by
        rcases he with rfl | rfl
        · exact (arcPt_norm_at_arccos hζ hr_pos.le (by linarith)).1
        · exact (arcPt_norm_at_arccos hζ hr_pos.le (by linarith)).2
      have hlt1 : ‖g p‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hg_maps hpW
      rw [heq_gp, hnorm1] at hlt1
      exact lt_irrefl 1 hlt1
    rw [← hWfr]
    exact ⟨hp_cl, fun hi => hp_notW (interior_subset hi)⟩
  have hdiam_le : ∀ ψ₁ ∈ Icc (-β) β, ∀ ψ₂ ∈ Icc (-β) β, ‖c ψ₁ - c ψ₂‖ < ε := by
    have hIoo_bd : ∀ a b : ℝ, -β < a → a < β → -β < b → b < β → ‖c a - c b‖ ≤ Real.sqrt (Real.pi * C) := by
      intro a b ha1 ha2 hb1 hb2
      rw [hc_Ioo a ⟨ha1, ha2⟩, hc_Ioo b ⟨hb1, hb2⟩]
      rcases le_total a b with hle | hle
      · rw [norm_sub_rev]
        exact (hholder a b ha1 hle hb2).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hC_pos.le))
      · exact (hholder b a hb1 hle ha2).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hC_pos.le))
    have hIcc_bd : ∀ ψ₁ ∈ Icc (-β) β, ∀ ψ₂ ∈ Icc (-β) β, ‖c ψ₁ - c ψ₂‖ ≤ Real.sqrt (Real.pi * C) := by
      intro ψ₁ hψ₁ ψ₂ hψ₂
      have h1_lim : Filter.Tendsto (fun t : ℝ => c ((1 - t) * ψ₁)) (nhdsWithin 0 (Ioo 0 1)) (nhds (c ψ₁)) := by
        have hlin : Filter.Tendsto (fun t : ℝ => (1 - t) * ψ₁) (nhdsWithin 0 (Ioo 0 1)) (nhdsWithin ψ₁ (Icc (-β) β)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hct : Continuous fun t : ℝ => (1 - t) * ψ₁ := by fun_prop
            simpa using (hct.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
              ⟨by nlinarith [hψ₁.1, hψ₁.2, ht.1, ht.2], by nlinarith [hψ₁.1, hψ₁.2, ht.1, ht.2]⟩
        exact (hc_cont ψ₁ hψ₁).tendsto.comp hlin
      have h2_lim : Filter.Tendsto (fun t : ℝ => c ((1 - t) * ψ₂)) (nhdsWithin 0 (Ioo 0 1)) (nhds (c ψ₂)) := by
        have hlin : Filter.Tendsto (fun t : ℝ => (1 - t) * ψ₂) (nhdsWithin 0 (Ioo 0 1)) (nhdsWithin ψ₂ (Icc (-β) β)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hct : Continuous fun t : ℝ => (1 - t) * ψ₂ := by fun_prop
            simpa using (hct.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
              ⟨by nlinarith [hψ₂.1, hψ₂.2, ht.1, ht.2], by nlinarith [hψ₂.1, hψ₂.2, ht.1, ht.2]⟩
        exact (hc_cont ψ₂ hψ₂).tendsto.comp hlin
      have hne0 : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
        exact left_mem_Icc.mpr zero_le_one
      exact le_of_tendsto (h1_lim.sub h2_lim).norm
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
          hIoo_bd ((1 - t) * ψ₁) ((1 - t) * ψ₂)
            (by nlinarith [hψ₁.1, hψ₁.2, ht.1, ht.2]) (by nlinarith [hψ₁.1, hψ₁.2, ht.1, ht.2])
            (by nlinarith [hψ₂.1, hψ₂.2, ht.1, ht.2]) (by nlinarith [hψ₂.1, hψ₂.2, ht.1, ht.2]))
    intro ψ₁ hψ₁ ψ₂ hψ₂
    exact (hIcc_bd ψ₁ hψ₁ ψ₂ hψ₂).trans_lt (by linarith)
  exact ⟨r, ⟨hr_pos, hr_half⟩, c, hc_cont, hc_Ioo,
    by rw [hc_neg]; exact hend_mem (-β) pM (Or.inr rfl) hpM,
    by rw [hc_pos]; exact hend_mem β pP (Or.inl rfl) hpP, hdiam_le⟩

private lemma glue_loop_to_jordan {c : ℝ → ℂ} (hc_cont : ContinuousOn c (Icc 0 1))
    (hc_end : c 1 = c 0)
    (hc_inj : ∀ t₁ ∈ Ico (0 : ℝ) 1, ∀ t₂ ∈ Ico (0 : ℝ) 1, c t₁ = c t₂ → t₁ = t₂) :
    ∃ γ : Circle → ℂ, Topology.IsEmbedding γ ∧ range γ = c '' Icc (0 : ℝ) 1 := by
  let param : Circle → ℝ := fun s =>
    let τ := Complex.arg (s : ℂ)
    (if 0 ≤ τ then τ else τ + 2 * Real.pi) / (2 * Real.pi)
  have hparam_mem : ∀ s : Circle, param s ∈ Ico (0 : ℝ) 1 := fun s => by
    dsimp only [param]
    split_ifs with h
    · exact ⟨div_nonneg h (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith [Complex.arg_le_pi (s : ℂ), Real.pi_pos])⟩
    · exact ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg (s : ℂ), Real.pi_pos]) (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith [not_le.mp h, Real.pi_pos])⟩
  have hparam_exp : ∀ s : Circle, Circle.exp (2 * Real.pi * param s) = s := fun s => by
    dsimp only [param]
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    split_ifs
    · exact Circle.exp_arg s
    · rw [Circle.exp_add, Circle.exp_arg s, Circle.exp_two_pi, mul_one]
  have hparam_inj : Function.Injective param := fun s₁ s₂ h => by
    rw [← hparam_exp s₁, ← hparam_exp s₂, h]
  have hparam_surj : ∀ t ∈ Ico (0 : ℝ) 1, param (Circle.exp (2 * Real.pi * t)) = t := by
    intro t ht
    set s : Circle := Circle.exp (2 * Real.pi * t)
    have hexp : Circle.exp (2 * Real.pi * param s) = Circle.exp (2 * Real.pi * t) := hparam_exp s
    have hce : Complex.exp ((2 * Real.pi * param s : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
      simpa only [Circle.coe_exp] using congrArg Subtype.val hexp
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce
    have hI : ((2 * Real.pi * (param s - t) : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (2 * Real.pi) * Complex.I := by push_cast at hk ⊢; linear_combination hk
    have hsub : 2 * Real.pi * (param s - t) = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
    have hps := hparam_mem s
    have hlt : |param s - t| < 1 := by rw [abs_lt]; constructor <;> linarith [hps.1, hps.2, ht.1, ht.2]
    have hk_abs : |(k : ℝ)| < 1 := by
      have : param s - t = (k : ℝ) := by nlinarith [Real.pi_pos]
      rwa [← this]
    have hk0 : k = 0 := by
      rcases abs_lt.mp hk_abs with ⟨h1, h2⟩
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hsub
    nlinarith [Real.pi_pos]
  let γ : Circle → ℂ := fun s => c (param s)
  have hγ_inj : Function.Injective γ := fun s₁ s₂ h =>
    hparam_inj (hc_inj _ (hparam_mem s₁) _ (hparam_mem s₂) h)
  have hγ_range : range γ = c '' Icc (0 : ℝ) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨s, rfl⟩; exact ⟨param s, ⟨(hparam_mem s).1, (hparam_mem s).2.le⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with rfl | hlt
      · refine ⟨1, ?_⟩
        dsimp only [γ, param]
        have : Complex.arg ((1 : Circle) : ℂ) = 0 := by simp
        rw [this, if_pos le_rfl, zero_div, hc_end]
      · refine ⟨Circle.exp (2 * Real.pi * t), ?_⟩
        dsimp only [γ]; rw [hparam_surj t ⟨ht.1, hlt⟩]
  -- Continuity of γ via quotient from Icc 0 1 (Circle.exp (2π t) is a closed surjective map!)
  have hγ_cont : Continuous γ := by
    have hmap_eq : ∀ t ∈ Icc (0 : ℝ) 1, γ (Circle.exp (2 * Real.pi * t)) = c t := fun t ht => by
      rcases ht.2.eq_or_lt with rfl | hlt
      · have h1 : Circle.exp (2 * Real.pi * (1 : ℝ)) = 1 := by rw [mul_one, Circle.exp_two_pi]
        rw [h1]; dsimp only [γ, param]
        have : Complex.arg ((1 : Circle) : ℂ) = 0 := by simp
        rw [this, if_pos le_rfl, zero_div, hc_end]
      · dsimp only [γ]; rw [hparam_surj t ⟨ht.1, hlt⟩]
    rw [continuous_iff_isClosed]
    intro F hF
    let q : Icc (0 : ℝ) 1 → Circle := fun t => Circle.exp (2 * Real.pi * t.1)
    have hq_cont : Continuous q := Circle.exp.continuous.comp (by fun_prop)
    have hq_surj : Function.Surjective q := fun s =>
      ⟨⟨param s, ⟨(hparam_mem s).1, (hparam_mem s).2.le⟩⟩, hparam_exp s⟩
    have hpre : q ⁻¹' (γ ⁻¹' F) = (fun t : Icc (0 : ℝ) 1 => c t.1) ⁻¹' F := by
      ext ⟨t, ht⟩; simp only [mem_preimage]; rw [hmap_eq t ht]
    have hclosed_pre : IsClosed (q ⁻¹' (γ ⁻¹' F)) := by
      rw [hpre]
      exact hF.preimage (continuousOn_iff_continuous_domRestrict.mp hc_cont)
    have himg_eq : q '' (q ⁻¹' (γ ⁻¹' F)) = γ ⁻¹' F := hq_surj.image_preimage _
    rw [← himg_eq]
    exact (hclosed_pre.isCompact.image hq_cont).isClosed
  exact ⟨γ, (hγ_cont.isClosedEmbedding hγ_inj).isEmbedding, hγ_range⟩

private lemma disk_sdiff_closedBall_isConnected {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ}
    (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    IsConnected (Metric.ball (0 : ℂ) 1 \ Metric.closedBall ζ r) := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall ζ r := by
    refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_left, hζ]; linarith
  refine IsPathConnected.isConnected ⟨(0 : ℂ), h0_mem, fun z hz => ?_⟩
  have hz_ball : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
  have hz_out : r < ‖z - ζ‖ := by
    have h2 := hz.2
    rw [Metric.mem_closedBall, dist_eq_norm] at h2; exact lt_of_not_ge h2
  by_cases hz0 : z = 0
  · subst hz0; exact JoinedIn.refl h0_mem
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set θ : ℝ := Complex.arg (z / ζ)
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ]; exact zero_lt_one)
    have hz_polar : (‖z‖ : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I) = z := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (z / ζ)
      rw [norm_div, hζ, div_one] at h1
      calc (‖z‖ : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I)
          = ζ * ((‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
        _ = ζ * (z / ζ) := by rw [h1]
        _ = z := mul_div_cancel₀ z hζ_ne
    set target : ℝ := if 0 ≤ θ then Real.pi else -Real.pi
    -- Step 1: rotate z to -‖z‖ * ζ along circle of radius ‖z‖ (moving away from ζ!)
    let γ₁ : ℝ → ℂ := fun t =>
      (‖z‖ : ℂ) * ζ * Complex.exp ((((1 - t) * θ + t * target : ℝ) : ℂ) * Complex.I)
    -- Step 2: move radially from -‖z‖ * ζ to 0
    let γ₂ : ℝ → ℂ := fun t => (-((1 - t) * ‖z‖ : ℝ) : ℂ) * ζ
    have hγ₁_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall ζ r := by
      intro t ht
      constructor
      · rw [Metric.mem_ball, dist_zero_right]; dsimp only [γ₁]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzn,
          hζ, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz_ball
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le]
        set α : ℝ := (1 - t) * θ + t * target
        have hcos_le : Real.cos α ≤ Real.cos θ := by
          dsimp only [α, target]
          split_ifs with hθ
          · apply Real.antitoneOn_cos ⟨hθ, Complex.arg_le_pi _⟩
              ⟨by nlinarith [ht.1, ht.2, Real.pi_pos], by nlinarith [ht.1, ht.2, Complex.arg_le_pi (z / ζ)]⟩
            nlinarith [ht.1, Complex.arg_le_pi (z / ζ)]
          · have hθ_neg : θ < 0 := not_le.mp hθ
            have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg _
            rw [← Real.cos_neg ((1 - t) * θ + t * -Real.pi), ← Real.cos_neg θ]
            apply Real.antitoneOn_cos ⟨by linarith, by linarith⟩
              ⟨by nlinarith [ht.1, ht.2, Real.pi_pos], by nlinarith [ht.1, ht.2, hθ_gt]⟩
            nlinarith [ht.1, hθ_gt]
        have hsq_eq : ∀ ψ : ℝ, ‖(‖z‖ : ℂ) * ζ * Complex.exp ((ψ : ℂ) * Complex.I) - ζ‖ ^ 2 =
            ‖z‖ ^ 2 - 2 * ‖z‖ * Real.cos ψ + 1 := fun ψ => by
          have hfac : (‖z‖ : ℂ) * ζ * Complex.exp ((ψ : ℂ) * Complex.I) - ζ =
              -ζ * (1 - (‖z‖ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by ring
          rw [hfac, norm_mul, norm_neg, hζ, one_mul]
          have h1 := arcPt_norm_sq hζ ‖z‖ ψ
          dsimp only [arcPt] at h1
          rw [norm_mul, hζ, one_mul] at h1
          linarith
        have hz_sq : ‖z - ζ‖ ^ 2 = ‖z‖ ^ 2 - 2 * ‖z‖ * Real.cos θ + 1 := by
          calc ‖z - ζ‖ ^ 2 = ‖(‖z‖ : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I) - ζ‖ ^ 2 := by rw [hz_polar]
            _ = ‖z‖ ^ 2 - 2 * ‖z‖ * Real.cos θ + 1 := hsq_eq θ
        have hγ_sq : ‖γ₁ t - ζ‖ ^ 2 = ‖z‖ ^ 2 - 2 * ‖z‖ * Real.cos α + 1 := hsq_eq α
        have hsq_gt : r ^ 2 < ‖γ₁ t - ζ‖ ^ 2 := by nlinarith [hz_out, hr0]
        nlinarith [norm_nonneg (γ₁ t - ζ), hr0]
    have hγ₂_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ₂ t ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall ζ r := by
      intro t ht
      constructor
      · rw [Metric.mem_ball, dist_zero_right]; dsimp only [γ₂]
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hzn.le), hζ, mul_one]
        nlinarith [ht.1, hz_ball]
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le]
        have hsub : γ₂ t - ζ = -((((1 - t) * ‖z‖ + 1 : ℝ) : ℂ) * ζ) := by
          dsimp only [γ₂]; push_cast; ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by nlinarith [ht.2, hzn]), hζ, mul_one]
        nlinarith [ht.2, hzn]
    have hγ₁_end : γ₁ 1 = (-‖z‖ : ℂ) * ζ := by
      dsimp only [γ₁, target]
      split_ifs
      · simp [Complex.exp_pi_mul_I]
      · simp [Complex.exp_neg_pi_mul_I]
    have hγ₂_0 : γ₂ 0 = (-‖z‖ : ℂ) * ζ := by dsimp only [γ₂]; simp
    have hγ₂_1 : γ₂ 1 = 0 := by dsimp only [γ₂]; simp
    have hγ₁_0 : γ₁ 0 = z := by dsimp only [γ₁]; simpa using hz_polar
    have hpath_c : ContinuousOn (pconcat (fun t => γ₂ (1 - t)) (fun t => γ₁ (1 - t))) (Icc 0 1) := by
      have hc2 : Continuous γ₂ := by dsimp only [γ₂]; fun_prop
      have hc1 : Continuous γ₁ := by dsimp only [γ₁]; fun_prop
      apply pconcat_cont
      · exact (hc2.comp (continuous_const.sub continuous_id)).continuousOn
      · exact (hc1.comp (continuous_const.sub continuous_id)).continuousOn
      · simp [hγ₁_end, hγ₂_0]
    refine ⟨⟨⟨fun t => pconcat (fun s => γ₂ (1 - s)) (fun s => γ₁ (1 - s)) t.1,
        hpath_c.comp_continuous continuous_subtype_val (fun t => t.2)⟩, ?_, ?_⟩, ?_⟩
    · change pconcat (fun s => γ₂ (1 - s)) (fun s => γ₁ (1 - s)) 0 = 0
      dsimp only [pconcat]; rw [if_pos (by norm_num)]; norm_num [hγ₂_1]
    · change pconcat (fun s => γ₂ (1 - s)) (fun s => γ₁ (1 - s)) 1 = z
      dsimp only [pconcat]; rw [if_neg (by norm_num)]; norm_num [hγ₁_0]
    · intro t
      apply pconcat_mem (P := fun x => x ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall ζ r)
        (fun s hs => hγ₂_mem (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        (fun s hs => hγ₁_mem (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        t.1 t.2

private lemma crosscut_jordan_same_end {γ : Circle → ℂ} (hγ : Topology.IsEmbedding γ)
    {c₀ : ℝ → ℂ} (hc₀_cont : ContinuousOn c₀ (Icc 0 1))
    (hc₀_Ioo_compl : ∀ t ∈ Ioo (0 : ℝ) 1, c₀ t ∉ range γ)
    (hc₀_inj_Ioo : ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1, c₀ t₁ = c₀ t₂ → t₁ = t₂)
    (hc₀_0Γ : c₀ 0 ∈ range γ) (hpeq : c₀ 1 = c₀ 0)
    {ρ₀ : ℝ} (hc₀_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖c₀ t - c₀ 0‖ ≤ ρ₀) :
    ∃ γJ : Circle → ℂ, Topology.IsEmbedding γJ ∧
      range γJ = c₀ '' Icc 0 1 ∧
      c₀ '' Ioo 0 1 ⊆ range γJ ∧ range γJ ⊆ c₀ '' Ioo 0 1 ∪ range γ ∧
      (∀ z ∈ range γJ, ‖z - c₀ 0‖ ≤ ρ₀) ∧ IsConnected (range γ \ range γJ) := by
  let Γ : Set ℂ := range γ
  set pM : ℂ := c₀ 0
  obtain ⟨γJ, hγJ, hrJ⟩ := glue_loop_to_jordan hc₀_cont hpeq
    (fun t₁ ht₁ t₂ ht₂ heq => by
      by_cases h10 : t₁ = 0
      · subst h10
        by_contra h20
        have h2mem : t₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht₂.1 h20, ht₂.2⟩
        have hmemΓ : c₀ t₂ ∈ Γ := by rw [← heq]; exact hc₀_0Γ
        exact hc₀_Ioo_compl t₂ h2mem hmemΓ
      · by_cases h20 : t₂ = 0
        · subst h20; exfalso
          have h1mem : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h10), ht₁.2⟩
          have hmemΓ : c₀ t₁ ∈ Γ := by rw [heq]; exact hc₀_0Γ
          exact hc₀_Ioo_compl t₁ h1mem hmemΓ
        · exact hc₀_inj_Ioo t₁ ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h10), ht₁.2⟩
            t₂ ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h20), ht₂.2⟩ heq)
  refine ⟨γJ, hγJ, hrJ, ?_, ?_, ?_, ?_⟩
  · rw [hrJ]; exact Set.image_mono Ioo_subset_Icc_self
  · rw [hrJ]
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | hgt0
    · exact Or.inr hc₀_0Γ
    · rcases ht.2.eq_or_lt with rfl | hlt1
      · exact Or.inr (by rw [hpeq]; exact hc₀_0Γ)
      · exact Or.inl ⟨t, ⟨hgt0, hlt1⟩, rfl⟩
  · rw [hrJ]; rintro _ ⟨t, ht, rfl⟩; exact hc₀_bd t ht
  · have hdiff_eq : Γ \ range γJ = Γ \ {pM} := by
      ext x; constructor
      · rintro ⟨hxΓ, hxJ⟩; refine ⟨hxΓ, fun heq => hxJ ?_⟩
        rw [hrJ, heq]; exact ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
      · rintro ⟨hxΓ, hxne⟩; refine ⟨hxΓ, fun hxJ => ?_⟩
        rw [hrJ] at hxJ
        obtain ⟨t, ht, rfl⟩ := hxJ
        rcases ht.1.eq_or_lt with rfl | hgt0
        · exact hxne rfl
        · rcases ht.2.eq_or_lt with rfl | hlt1
          · exact hxne hpeq
          · exact hc₀_Ioo_compl t ⟨hgt0, hlt1⟩ hxΓ
    rw [hdiff_eq]
    obtain ⟨sM, hsM⟩ := hc₀_0Γ
    obtain ⟨θM, hθM⟩ := circle_exp_surj sM
    have himg_eq : Γ \ {pM} = (fun t : ℝ => γ (Circle.exp (θM + t))) '' Ioo (0 : ℝ) (2 * Real.pi) := by
      ext x; constructor
      · rintro ⟨⟨s, rfl⟩, hxne⟩
        have hs_ne : s ≠ sM := fun h => hxne (Set.mem_singleton_iff.mpr (by rw [h]; exact hsM))
        set τ := Complex.arg ((s / sM : Circle) : ℂ)
        set δs := if 0 < τ then τ else τ + 2 * Real.pi
        have hτ0 : τ ≠ 0 := fun h0 => by
          have h1 : Circle.exp τ = s / sM := Circle.exp_arg (s / sM)
          rw [h0, Circle.exp_zero] at h1
          exact hs_ne (div_eq_one.mp h1.symm)
        have hδs_mem : δs ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
          dsimp only [δs]; split_ifs with h
          · exact ⟨h, by linarith [Complex.arg_le_pi ((s / sM : Circle) : ℂ), Real.pi_pos]⟩
          · exact ⟨by linarith [Complex.neg_pi_lt_arg ((s / sM : Circle) : ℂ), Real.pi_pos],
              by linarith [lt_of_le_of_ne (not_lt.mp h) hτ0]⟩
        refine ⟨δs, hδs_mem, ?_⟩
        have hexp : Circle.exp (θM + δs) = s := by
          rw [Circle.exp_add, hθM]
          have hδe : Circle.exp δs = s / sM := by
            dsimp only [δs]; split_ifs
            · exact Circle.exp_arg _
            · rw [Circle.exp_add, Circle.exp_arg, Circle.exp_two_pi, mul_one]
          rw [hδe, mul_comm, div_mul_cancel]
        dsimp only; rw [hexp]
      · rintro ⟨t, ht, rfl⟩
        refine ⟨mem_range_self _, fun heq => ?_⟩
        have hce : Circle.exp (θM + t) = Circle.exp θM := by
          rw [hθM]; exact hγ.injective (heq.trans hsM.symm)
        have hce' : Complex.exp ((θM + t : ℝ) * Complex.I) = Complex.exp ((θM : ℝ) * Complex.I) := by
          simpa only [Circle.coe_exp] using congrArg Subtype.val hce
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce'
        have hI : ((t : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi) * Complex.I := by
          push_cast at hk ⊢; linear_combination hk
        have ht_eq : t = (k : ℝ) * (2 * Real.pi) := by
          exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
        have hk_pos : (0 : ℤ) < k := by
          have : (0 : ℝ) < k := by nlinarith [ht.1, Real.pi_pos]
          exact_mod_cast this
        have hk_lt : k < 1 := by
          have : (k : ℝ) < 1 := by nlinarith [ht.2, Real.pi_pos]
          exact_mod_cast this
        omega
    rw [himg_eq]
    exact (isConnected_Ioo (by positivity)).image _
      (hγ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))).continuousOn

private lemma crosscut_jordan_diff_end {γ : Circle → ℂ} (hγ : Topology.IsEmbedding γ)
    {c₀ : ℝ → ℂ} (hc₀_cont : ContinuousOn c₀ (Icc 0 1))
    (hc₀_Ioo_compl : ∀ t ∈ Ioo (0 : ℝ) 1, c₀ t ∉ range γ)
    (hc₀_inj_Ioo : ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1, c₀ t₁ = c₀ t₂ → t₁ = t₂)
    {sM sP : Circle} (hγsM : γ sM = c₀ 0) (hγsP : γ sP = c₀ 1) (hpeq : c₀ 1 ≠ c₀ 0)
    {ρ₀ δ_arc : ℝ} (hρ₀_pos : 0 < ρ₀)
    (hδ_arc : ∀ s₁ s₂ : Circle, dist s₁ s₂ < δ_arc → dist (γ s₁) (γ s₂) < ρ₀ / 2)
    (hs_dist : dist sP sM < min δ_arc 1)
    (hc₀_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖c₀ t - c₀ 0‖ ≤ ρ₀) :
    ∃ γJ : Circle → ℂ, Topology.IsEmbedding γJ ∧
      c₀ '' Ioo 0 1 ⊆ range γJ ∧ range γJ ⊆ c₀ '' Ioo 0 1 ∪ range γ ∧
      (∀ z ∈ range γJ, ‖z - c₀ 0‖ ≤ ρ₀) ∧ IsConnected (range γ \ range γJ) := by
  let Γ : Set ℂ := range γ
  set pM : ℂ := c₀ 0
  set pP : ℂ := c₀ 1
  have hc₀_0Γ : pM ∈ Γ := ⟨sM, hγsM⟩
  have hc₀_1Γ : pP ∈ Γ := ⟨sP, hγsP⟩
  have hs_ne : sP ≠ sM := fun h => hpeq (by rw [← hγsP, h, hγsM])
  obtain ⟨θM, hθM⟩ := circle_exp_surj sM
  set τ : ℝ := Complex.arg ((sP / sM : Circle) : ℂ)
  have hτ_ne0 : τ ≠ 0 := fun h0 => by
    have h1 : Circle.exp τ = sP / sM := Circle.exp_arg (sP / sM)
    rw [h0, Circle.exp_zero] at h1
    exact hs_ne (div_eq_one.mp h1.symm)
  have hθP : Circle.exp (θM + τ) = sP := by
    rw [Circle.exp_add, hθM, Circle.exp_arg, mul_comm, div_mul_cancel]
  have hτ_small : ∀ t ∈ Icc (0 : ℝ) 1, dist (Circle.exp (θM + (1 - t) * τ)) sM < δ_arc := by
    intro t ht
    have hdist_chord : dist (Circle.exp (θM + (1 - t) * τ)) sM ≤ dist sP sM := by
      have hnorm_eq : ∀ φ : ℝ, dist (Circle.exp (θM + φ)) sM = ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ := fun φ => by
        change dist (Circle.exp (θM + φ) : ℂ) (sM : ℂ) = _
        rw [dist_eq_norm, ← hθM, Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp]
        have hfac : Complex.exp ((θM : ℝ) * Complex.I) * Complex.exp ((φ : ℝ) * Complex.I) -
            Complex.exp ((θM : ℝ) * Complex.I) =
            Complex.exp ((θM : ℝ) * Complex.I) * (Complex.exp ((φ : ℝ) * Complex.I) - 1) := by ring
        rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [hnorm_eq ((1 - t) * τ), ← hθP, hnorm_eq τ]
      have hsq : ∀ φ : ℝ, ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos φ := fun φ => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
          Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow,
          map_one, mul_one, Complex.exp_ofReal_mul_I_re]; ring
      have hcos_ge : Real.cos τ ≤ Real.cos ((1 - t) * τ) := by
        rw [← Real.cos_abs τ, ← Real.cos_abs ((1 - t) * τ)]
        have habs_le : |(1 - t) * τ| ≤ |τ| := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
          nlinarith [ht.1, abs_nonneg τ]
        exact Real.antitoneOn_cos ⟨abs_nonneg _, habs_le.trans (Complex.abs_arg_le_pi _)⟩
          ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ habs_le
      have hsq1 := hsq ((1 - t) * τ)
      have hsq2 := hsq τ
      nlinarith [norm_nonneg (Complex.exp ((((1 - t) * τ : ℝ) : ℂ) * Complex.I) - 1),
        norm_nonneg (Complex.exp ((τ : ℂ) * Complex.I) - 1)]
    exact hdist_chord.trans_lt (hs_dist.trans_le (min_le_left _ _))
  have hτ_lt_pi : |τ| < Real.pi := by
    by_contra hge
    have heq_pi : |τ| = Real.pi := le_antisymm (Complex.abs_arg_le_pi _) (not_lt.mp hge)
    have hdist2 : dist sP sM = 2 := by
      change dist (sP : ℂ) (sM : ℂ) = 2
      rw [dist_eq_norm, ← hθP, ← hθM, Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp]
      have hfac : Complex.exp ((θM : ℝ) * Complex.I) * Complex.exp ((τ : ℝ) * Complex.I) -
          Complex.exp ((θM : ℝ) * Complex.I) =
          Complex.exp ((θM : ℝ) * Complex.I) * (Complex.exp ((τ : ℝ) * Complex.I) - 1) := by ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rcases abs_eq Real.pi_pos.le |>.mp heq_pi with hpi | hnpi
      · rw [hpi, Complex.exp_pi_mul_I]; norm_num
      · rw [hnpi, Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I]; norm_num
    linarith [hs_dist.trans_le (min_le_right _ _)]
  let s_arc : ℝ → ℂ := fun t => γ (Circle.exp (θM + (1 - t) * τ))
  have hs_arc_cont : Continuous s_arc := hγ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  have hs_arc_0 : s_arc 0 = c₀ 1 := by dsimp only [s_arc]; rw [sub_zero, one_mul, hθP, hγsP]
  have hs_arc_1 : s_arc 1 = c₀ 0 := by dsimp only [s_arc]; rw [sub_self, zero_mul, add_zero, hθM, hγsM]
  have hs_arc_inj : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, s_arc t₁ = s_arc t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hce : Circle.exp (θM + (1 - t₁) * τ) = Circle.exp (θM + (1 - t₂) * τ) := hγ.injective heq
    have hce' : Complex.exp ((θM + (1 - t₁) * τ : ℝ) * Complex.I) =
        Complex.exp ((θM + (1 - t₂) * τ : ℝ) * Complex.I) := by
      simpa only [Circle.coe_exp] using congrArg Subtype.val hce
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce'
    have hI : (((t₂ - t₁) * τ : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi) * Complex.I := by
      push_cast at hk ⊢; linear_combination hk
    have hsub : (t₂ - t₁) * τ = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
    have hk_abs : |(k : ℝ)| < 1 := by
      have h1 : |(t₂ - t₁) * τ| < 2 * Real.pi := by
        rw [abs_mul]
        have h2 : |t₂ - t₁| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
        nlinarith [abs_nonneg (t₂ - t₁), Real.pi_pos]
      rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      rcases abs_lt.mp hk_abs with ⟨h1, h2⟩
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hsub
    have : t₂ - t₁ = 0 := (mul_eq_zero.mp hsub).resolve_right hτ_ne0
    linarith
  let loop : ℝ → ℂ := pconcat c₀ s_arc
  have hloop_cont : ContinuousOn loop (Icc 0 1) :=
    pconcat_cont hc₀_cont hs_arc_cont.continuousOn (by rw [hs_arc_0])
  have hloop_end : loop 1 = loop 0 := by
    dsimp only [loop, pconcat]
    rw [if_neg (by norm_num), if_pos (by norm_num)]
    have h21 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [h21, mul_zero, hs_arc_1]
  have hloop_inj : ∀ t₁ ∈ Ico (0 : ℝ) 1, ∀ t₂ ∈ Ico (0 : ℝ) 1, loop t₁ = loop t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only [loop, pconcat] at heq
    split_ifs at heq with h1 h2 h2
    · rcases ht₁.1.eq_or_lt with h10 | h1gt
      · subst h10
        rcases ht₂.1.eq_or_lt with h20 | h2gt
        · exact h20
        · rcases h2.eq_or_lt with h2half | h2lt
          · exfalso; rw [mul_zero, h2half] at heq; norm_num at heq; exact hpeq heq.symm
          · exfalso; rw [mul_zero] at heq
            have hmemΓ : c₀ (2 * t₂) ∈ Γ := by rw [← heq]; exact hc₀_0Γ
            exact hc₀_Ioo_compl (2 * t₂) ⟨by linarith, by linarith⟩ hmemΓ
      · rcases h1.eq_or_lt with h1half | h1lt
        · rcases ht₂.1.eq_or_lt with h20 | h2gt
          · exfalso; rw [h1half, ← h20, mul_zero] at heq; norm_num at heq; exact hpeq heq
          · rcases h2.eq_or_lt with h2half | h2lt
            · linarith
            · exfalso; rw [h1half] at heq; norm_num at heq
              have hmemΓ : c₀ (2 * t₂) ∈ Γ := by rw [← heq]; exact hc₀_1Γ
              exact hc₀_Ioo_compl (2 * t₂) ⟨by linarith, by linarith⟩ hmemΓ
        · rcases ht₂.1.eq_or_lt with h20 | h2gt
          · exfalso; rw [← h20, mul_zero] at heq
            have hmemΓ : c₀ (2 * t₁) ∈ Γ := by rw [heq]; exact hc₀_0Γ
            exact hc₀_Ioo_compl (2 * t₁) ⟨by linarith, by linarith⟩ hmemΓ
          · rcases h2.eq_or_lt with h2half | h2lt
            · exfalso; rw [h2half] at heq; norm_num at heq
              have hmemΓ : c₀ (2 * t₁) ∈ Γ := by rw [heq]; exact hc₀_1Γ
              exact hc₀_Ioo_compl (2 * t₁) ⟨by linarith, by linarith⟩ hmemΓ
            · have := hc₀_inj_Ioo (2 * t₁) ⟨by linarith, by linarith⟩ (2 * t₂) ⟨by linarith, by linarith⟩ heq
              linarith
    · exfalso
      have h2_mem : 2 * t₂ - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [not_le.mp h2], by linarith [ht₂.2]⟩
      have hs2_memΓ : s_arc (2 * t₂ - 1) ∈ Γ := mem_range_self _
      rcases ht₁.1.eq_or_lt with h10 | h1gt
      · rw [← h10, mul_zero, ← hs_arc_1] at heq
        have := hs_arc_inj 1 (right_mem_Icc.mpr zero_le_one) (2 * t₂ - 1) ⟨h2_mem.1.le, h2_mem.2.le⟩ heq
        linarith [h2_mem.2]
      · rcases h1.eq_or_lt with h1half | h1lt
        · rw [h1half] at heq
          have h21 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
          rw [h21, ← hs_arc_0] at heq
          have := hs_arc_inj 0 (left_mem_Icc.mpr zero_le_one) (2 * t₂ - 1) ⟨h2_mem.1.le, h2_mem.2.le⟩ heq
          linarith [h2_mem.1]
        · have hmemΓ : c₀ (2 * t₁) ∈ Γ := by rw [heq]; exact hs2_memΓ
          exact hc₀_Ioo_compl (2 * t₁) ⟨by linarith, by linarith⟩ hmemΓ
    · exfalso
      have h1_mem : 2 * t₁ - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [not_le.mp h1], by linarith [ht₁.2]⟩
      have hs1_memΓ : s_arc (2 * t₁ - 1) ∈ Γ := mem_range_self _
      rcases ht₂.1.eq_or_lt with h20 | h2gt
      · rw [← h20, mul_zero, ← hs_arc_1] at heq
        have := hs_arc_inj (2 * t₁ - 1) ⟨h1_mem.1.le, h1_mem.2.le⟩ 1 (right_mem_Icc.mpr zero_le_one) heq
        linarith [h1_mem.2]
      · rcases h2.eq_or_lt with h2half | h2lt
        · rw [h2half] at heq
          have h21 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
          rw [h21, ← hs_arc_0] at heq
          have := hs_arc_inj (2 * t₁ - 1) ⟨h1_mem.1.le, h1_mem.2.le⟩ 0 (left_mem_Icc.mpr zero_le_one) heq
          linarith [h1_mem.1]
        · have hmemΓ : c₀ (2 * t₂) ∈ Γ := by rw [← heq]; exact hs1_memΓ
          exact hc₀_Ioo_compl (2 * t₂) ⟨by linarith, by linarith⟩ hmemΓ
    · have := hs_arc_inj (2 * t₁ - 1) ⟨by linarith [not_le.mp h1], by linarith [ht₁.2]⟩
        (2 * t₂ - 1) ⟨by linarith [not_le.mp h2], by linarith [ht₂.2]⟩ heq
      linarith
  obtain ⟨γJ, hγJ, hrJ⟩ := glue_loop_to_jordan hloop_cont hloop_end hloop_inj
  refine ⟨γJ, hγJ, ?_, ?_, ?_, ?_⟩
  · rw [hrJ]
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    dsimp only [loop, pconcat]; rw [if_pos (by linarith [hu.2])]
    congr 1; ring
  · rw [hrJ]
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [loop, pconcat]
    split_ifs with hle
    · rcases ht.1.eq_or_lt with h0 | hgt0
      · rw [← h0, mul_zero]; exact Or.inr hc₀_0Γ
      · rcases hle.eq_or_lt with hhalf | hlt
        · rw [hhalf]; norm_num; exact Or.inr hc₀_1Γ
        · exact Or.inl ⟨2 * t, ⟨by linarith, by linarith⟩, rfl⟩
    · exact Or.inr (mem_range_self _)
  · rw [hrJ]
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [loop, pconcat]
    split_ifs with hle
    · exact hc₀_bd (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · have h1 := hδ_arc _ _ (hτ_small (2 * t - 1) ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩)
      rw [hγsM, dist_eq_norm] at h1
      exact h1.le.trans (by linarith)
  · have hdiff_eq : Γ \ range γJ = Γ \ (s_arc '' Icc (0 : ℝ) 1) := by
      ext x; constructor
      · rintro ⟨hxΓ, hxJ⟩; refine ⟨hxΓ, fun ⟨u, hu, hux⟩ => hxJ ?_⟩
        rw [hrJ]
        rcases hu.1.eq_or_lt with rfl | hgt0
        · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
          dsimp only [loop, pconcat]; rw [if_pos le_rfl]
          have h21 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
          rw [h21, ← hs_arc_0, hux]
        · refine ⟨(u + 1) / 2, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
          dsimp only [loop, pconcat]; rw [if_neg (by linarith)]
          have : 2 * ((u + 1) / 2) - 1 = u := by ring
          rw [this, hux]
      · rintro ⟨hxΓ, hxnot⟩; refine ⟨hxΓ, fun hxJ => ?_⟩
        rw [hrJ] at hxJ
        obtain ⟨t, ht, rfl⟩ := hxJ
        dsimp only [loop, pconcat] at hxΓ hxnot ⊢
        split_ifs at hxΓ hxnot ⊢ with hle
        · rcases ht.1.eq_or_lt with rfl | hgt0
          · exact hxnot ⟨1, right_mem_Icc.mpr zero_le_one, by rw [hs_arc_1, mul_zero]⟩
          · rcases hle.eq_or_lt with rfl | hlt
            · exact hxnot ⟨0, left_mem_Icc.mpr zero_le_one, by
                have h21 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
                rw [hs_arc_0, h21]⟩
            · exact hc₀_Ioo_compl (2 * t) ⟨by linarith, by linarith⟩ hxΓ
        · exact hxnot ⟨2 * t - 1, ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩, rfl⟩
    rw [hdiff_eq]
    by_cases hτ_pos : 0 < τ
    · have himg : Γ \ (s_arc '' Icc (0 : ℝ) 1) =
          (fun φ : ℝ => γ (Circle.exp (θM + φ))) '' Ioo τ (2 * Real.pi) := by
        ext x; constructor
        · rintro ⟨⟨s, rfl⟩, hxnot⟩
          set τs := Complex.arg ((s / sM : Circle) : ℂ)
          set φs := if 0 ≤ τs then τs else τs + 2 * Real.pi
          have hφ_mem : φs ∈ Ico (0 : ℝ) (2 * Real.pi) := by
            dsimp only [φs]; split_ifs with h
            · exact ⟨h, by linarith [Complex.arg_le_pi ((s / sM : Circle) : ℂ), Real.pi_pos]⟩
            · exact ⟨by linarith [Complex.neg_pi_lt_arg ((s / sM : Circle) : ℂ), Real.pi_pos],
                by linarith [not_le.mp h]⟩
          have hφ_exp : Circle.exp (θM + φs) = s := by
            rw [Circle.exp_add, hθM]
            have : Circle.exp φs = s / sM := by
              dsimp only [φs]; split_ifs
              · exact Circle.exp_arg _
              · rw [Circle.exp_add, Circle.exp_arg, Circle.exp_two_pi, mul_one]
            rw [this, mul_comm, div_mul_cancel]
          have hφ_gt : τ < φs := by
            by_contra hle; push Not at hle
            apply hxnot
            refine ⟨1 - φs / τ, ⟨by rw [sub_nonneg]; exact (div_le_one hτ_pos).mpr hle,
              by linarith [div_nonneg hφ_mem.1 hτ_pos.le]⟩, ?_⟩
            dsimp only [s_arc]
            have heq : 1 - (1 - φs / τ) = φs / τ := by ring
            rw [heq, div_mul_cancel₀ _ hτ_pos.ne', hφ_exp]
          exact ⟨φs, ⟨hφ_gt, hφ_mem.2⟩, by dsimp only; rw [hφ_exp]⟩
        · rintro ⟨φ, hφ, rfl⟩
          refine ⟨mem_range_self _, fun ⟨u, hu, heq⟩ => ?_⟩
          have hce := hγ.injective heq
          have hce' : Complex.exp ((θM + (1 - u) * τ : ℝ) * Complex.I) =
              Complex.exp ((θM + φ : ℝ) * Complex.I) := by
            simpa only [Circle.coe_exp] using congrArg Subtype.val hce
          obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce'
          have hI : (((1 - u) * τ - φ : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi) * Complex.I := by
            push_cast at hk ⊢; linear_combination hk
          have hsub : (1 - u) * τ - φ = (k : ℝ) * (2 * Real.pi) := by
            exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
          have hlt0 : (1 - u) * τ - φ < 0 := by nlinarith [hu.1, hφ.1]
          have hgt_neg : -(2 * Real.pi) < (1 - u) * τ - φ := by nlinarith [hu.2, hφ.2]
          have hk_lt : k < 0 := by
            have : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
            exact_mod_cast this
          have hk_gt : -1 < k := by
            have : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
            exact_mod_cast this
          omega
      rw [himg]
      exact (isConnected_Ioo (by linarith [Complex.arg_le_pi ((sP / sM : Circle) : ℂ), Real.pi_pos])).image _
        (hγ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))).continuousOn
    · have hτ_neg : τ < 0 := lt_of_le_of_ne (not_lt.mp hτ_pos) hτ_ne0
      have himg : Γ \ (s_arc '' Icc (0 : ℝ) 1) =
          (fun φ : ℝ => γ (Circle.exp (θM + φ))) '' Ioo (-(2 * Real.pi)) τ := by
        ext x; constructor
        · rintro ⟨⟨s, rfl⟩, hxnot⟩
          set τs := Complex.arg ((s / sM : Circle) : ℂ)
          set φs := if τs ≤ 0 then τs else τs - 2 * Real.pi
          have hφ_mem : φs ∈ Ioc (-(2 * Real.pi)) (0 : ℝ) := by
            dsimp only [φs]; split_ifs with h
            · exact ⟨by linarith [Complex.neg_pi_lt_arg ((s / sM : Circle) : ℂ), Real.pi_pos], h⟩
            · exact ⟨by linarith [not_le.mp h],
                by linarith [Complex.arg_le_pi ((s / sM : Circle) : ℂ), Real.pi_pos]⟩
          have hφ_exp : Circle.exp (θM + φs) = s := by
            rw [Circle.exp_add, hθM]
            have : Circle.exp φs = s / sM := by
              dsimp only [φs]; split_ifs
              · exact Circle.exp_arg _
              · rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.exp_arg, Circle.exp_two_pi, inv_one, mul_one]
            rw [this, mul_comm, div_mul_cancel]
          have hφ_lt : φs < τ := by
            by_contra hge; push Not at hge
            apply hxnot
            refine ⟨1 - φs / τ, ⟨by rw [sub_nonneg, div_le_iff_of_neg hτ_neg]; linarith,
              by linarith [div_nonneg_of_nonpos hφ_mem.2 hτ_neg.le]⟩, ?_⟩
            dsimp only [s_arc]
            have heq : 1 - (1 - φs / τ) = φs / τ := by ring
            rw [heq, div_mul_cancel₀ _ hτ_neg.ne, hφ_exp]
          exact ⟨φs, ⟨hφ_mem.1, hφ_lt⟩, by dsimp only; rw [hφ_exp]⟩
        · rintro ⟨φ, hφ, rfl⟩
          refine ⟨mem_range_self _, fun ⟨u, hu, heq⟩ => ?_⟩
          have hce := hγ.injective heq
          have hce' : Complex.exp ((θM + (1 - u) * τ : ℝ) * Complex.I) =
              Complex.exp ((θM + φ : ℝ) * Complex.I) := by
            simpa only [Circle.coe_exp] using congrArg Subtype.val hce
          obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce'
          have hI : (((1 - u) * τ - φ : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi) * Complex.I := by
            push_cast at hk ⊢; linear_combination hk
          have hsub : (1 - u) * τ - φ = (k : ℝ) * (2 * Real.pi) := by
            exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
          have hgt0 : 0 < (1 - u) * τ - φ := by nlinarith [hu.1, hφ.2]
          have hlt2pi : (1 - u) * τ - φ < 2 * Real.pi := by nlinarith [hu.2, hφ.1]
          have hk_gt : (0 : ℤ) < k := by
            have : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
            exact_mod_cast this
          have hk_lt : k < 1 := by
            have : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
            exact_mod_cast this
          omega
      rw [himg]
      exact (isConnected_Ioo (by linarith [Complex.neg_pi_lt_arg ((sP / sM : Circle) : ℂ), Real.pi_pos])).image _
        (hγ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))).continuousOn

private lemma caratheodory_oscillation {γ : Circle → ℂ} (hγ : Topology.IsEmbedding γ)
    {w₀ : ℂ} (hw₀ : w₀ ∉ range γ) (hWbdd : Bornology.IsBounded (connectedComponentIn (range γ)ᶜ w₀))
    {f g : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg_diff : DifferentiableOn ℂ g (connectedComponentIn (range γ)ᶜ w₀))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (connectedComponentIn (range γ)ᶜ w₀))
    (hg_maps : Set.MapsTo g (connectedComponentIn (range γ)ᶜ w₀) (Metric.ball 0 1))
    (hgf : ∀ w ∈ Metric.ball (0 : ℂ) 1, g (f w) = w)
    (hfg : ∀ z ∈ connectedComponentIn (range γ)ᶜ w₀, f (g z) = z)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ z₁ ∈ Metric.ball ζ r ∩ Metric.ball 0 1,
      ∀ z₂ ∈ Metric.ball ζ r ∩ Metric.ball 0 1, ‖f z₁ - f z₂‖ < ε := by
  let Γ : Set ℂ := range γ
  let W : Set ℂ := connectedComponentIn Γᶜ w₀
  have hΓcomp : IsCompact Γ := isCompact_range hγ.continuous
  have hΓclosed : IsClosed Γ := hΓcomp.isClosed
  have hWopen : IsOpen W := hΓclosed.isOpen_compl.connectedComponentIn
  have hWfr : frontier W = Γ := frontier_component_eq hγ hw₀
  have hWsubΓc : W ⊆ Γᶜ := connectedComponentIn_subset Γᶜ w₀
  let hγ_homeo : Circle ≃ₜ Γ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective γ hγ.injective) (hγ.continuous.subtype_mk _)
  -- Positive distance from f 0 to Γ and positive spread on Γ
  have hf0W : f 0 ∈ W := hf_maps (Metric.mem_ball_self zero_lt_one)
  obtain ⟨d₀, hd₀, hball_f0⟩ := Metric.isOpen_iff.mp hΓclosed.isOpen_compl (f 0) (hWsubΓc hf0W)
  have hdist_f0 : ∀ p ∈ Γ, d₀ ≤ ‖f 0 - p‖ := fun p hp => by
    by_contra hlt; push Not at hlt
    exact hball_f0 (Metric.mem_ball.mpr (by rw [dist_comm, dist_eq_norm]; exact hlt)) hp
  have hγ1_ne : γ 1 ≠ γ (-1) := fun h => by
    have : (1 : Circle) = -1 := hγ.injective h
    have : (1 : ℂ) = -1 := congrArg Subtype.val this
    norm_num at this
  set cΓ : ℝ := ‖γ 1 - γ (-1)‖ / 2
  have hcΓ_pos : 0 < cΓ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hγ1_ne)) (by norm_num)
  have hex_far : ∀ p ∈ Γ, ∃ q ∈ Γ, cΓ ≤ ‖q - p‖ := fun p _ => by
    by_cases h1 : cΓ ≤ ‖γ 1 - p‖
    · exact ⟨γ 1, mem_range_self 1, h1⟩
    · refine ⟨γ (-1), mem_range_self (-1), ?_⟩
      have htri : ‖γ 1 - γ (-1)‖ ≤ ‖γ 1 - p‖ + ‖p - γ (-1)‖ := by
        have heq : γ 1 - γ (-1) = (γ 1 - p) + (p - γ (-1)) := by ring
        rw [heq]; exact norm_add_le _ _
      rw [norm_sub_rev p (γ (-1))] at htri
      dsimp only [cΓ] at h1 ⊢; linarith
  -- Choose target ρ₀ < min (min d₀ cΓ) (ε / 2)
  set ρ₀ : ℝ := min (min d₀ cΓ) (ε / 2) / 2
  have hρ₀_pos : 0 < ρ₀ := by positivity
  -- Uniform continuity of γ and γ⁻¹ gives η > 0 so that ‖γ s₁ - γ s₂‖ < η ⇒ short arc between s₁, s₂ has diam < ρ₀ / 2
  have hγ_uc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous hγ.continuous
  obtain ⟨δ_arc, hδ_arc_pos, hδ_arc⟩ := Metric.uniformContinuous_iff.mp hγ_uc (ρ₀ / 2) (by positivity)
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓcomp
  have hinv_uc : UniformContinuous hγ_homeo.symm :=
    CompactSpace.uniformContinuous_of_continuous hγ_homeo.symm.continuous
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp hinv_uc (min δ_arc 1) (lt_min hδ_arc_pos zero_lt_one)
  -- Apply Wolff crosscut with target width min η (ρ₀ / 2)
  obtain ⟨r, ⟨hr_pos, hr_half⟩, c, hc_cont, hc_Ioo, hc_neg_Γ, hc_pos_Γ, hc_diam⟩ :=
    wolff_crosscut hWopen hWbdd hWfr hf_diff hg_diff hf_maps hg_maps hgf hζ (lt_min hη_pos (by positivity : 0 < ρ₀ / 2))
  set β : ℝ := Real.arccos (r / 2)
  have hβ_pos : 0 < β := Real.arccos_pos.mpr (by linarith)
  set pM : ℂ := c (-β)
  set pP : ℂ := c β
  have hp_close : ‖pP - pM‖ < min η (ρ₀ / 2) :=
    hc_diam β (right_mem_Icc.mpr (by linarith)) (-β) (left_mem_Icc.mpr (by linarith))
  -- Build Jordan curve J ⊆ closedBall pM ρ₀ separating W₁ = f '' (ball ζ r ∩ ball 0 1) from W₂ = f '' (ball 0 1 \ closedBall ζ r)
  let C_open : Set ℂ := f '' (Metric.sphere ζ r ∩ Metric.ball 0 1)
  have hC_eq : C_open = c '' Ioo (-β) β := by
    ext w; constructor
    · rintro ⟨z, ⟨hzs, hzb⟩, rfl⟩
      have hdz : ‖z - ζ‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hzs
      have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ]; exact zero_lt_one)
      set u : ℂ := (ζ - z) / ((r : ℂ) * ζ)
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr_pos, hζ, mul_one, norm_sub_rev, hdz, div_self hr_pos.ne']
      set ψ : ℝ := Complex.arg u
      have hu_exp : Complex.exp ((ψ : ℂ) * Complex.I) = u := by
        have h1 := Complex.norm_mul_exp_arg_mul_I u
        rwa [hu_norm, Complex.ofReal_one, one_mul] at h1
      have hz_eq : arcPt ζ r ψ = z := by
        dsimp only [arcPt]; rw [hu_exp]; dsimp only [u]
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        field_simp [hr_ne, hζ_ne]; ring
      have hψ_Ioo : ψ ∈ Ioo (-β) β := by
        have hlt1 : ‖arcPt ζ r ψ‖ < 1 := by rw [hz_eq]; simpa [Metric.mem_ball, dist_zero_right] using hzb
        have hsq : 1 - 2 * r * Real.cos ψ + r ^ 2 < 1 := by
          rw [← arcPt_norm_sq hζ r ψ]; nlinarith [norm_nonneg (arcPt ζ r ψ)]
        have hcos_gt : r / 2 < Real.cos ψ := by nlinarith
        have habs : |ψ| < β := by
          have h1 : Real.arccos (Real.cos |ψ|) < Real.arccos (r / 2) :=
            Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
              (by rwa [Real.cos_abs])
          rwa [Real.arccos_cos (abs_nonneg ψ) (Complex.abs_arg_le_pi u)] at h1
        exact abs_lt.mp habs
      exact ⟨ψ, hψ_Ioo, by rw [hc_Ioo ψ hψ_Ioo, hz_eq]⟩
    · rintro ⟨ψ, hψ, rfl⟩
      rw [hc_Ioo ψ hψ]
      refine ⟨arcPt ζ r ψ, ⟨?_, arcPt_mem_ball_of_lt_arccos hζ hr_pos (by linarith) (abs_lt.mpr hψ)⟩, rfl⟩
      rw [Metric.mem_sphere]; exact arcPt_dist_eq hζ hr_pos.le ψ
  -- Reparameterize c on [0, 1]: c₀ t = c ((2t - 1) β)
  let c₀ : ℝ → ℂ := fun t => c ((2 * t - 1) * β)
  have hc₀_cont : ContinuousOn c₀ (Icc 0 1) :=
    hc_cont.comp (by fun_prop) fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hc₀_0 : c₀ 0 = pM := by dsimp only [c₀, pM]; ring_nf
  have hc₀_1 : c₀ 1 = pP := by dsimp only [c₀, pP]; ring_nf
  have hc₀_Ioo_memW : ∀ t ∈ Ioo (0 : ℝ) 1, c₀ t ∈ W := fun t ht => by
    have hψ : (2 * t - 1) * β ∈ Ioo (-β) β := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    dsimp only [c₀]; rw [hc_Ioo _ hψ]
    exact hf_maps (arcPt_mem_ball_of_lt_arccos hζ hr_pos (by linarith) (abs_lt.mpr hψ))
  have hc₀_inj_Ioo : ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1, c₀ t₁ = c₀ t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hψ₁ : (2 * t₁ - 1) * β ∈ Ioo (-β) β := ⟨by nlinarith [ht₁.1], by nlinarith [ht₁.2]⟩
    have hψ₂ : (2 * t₂ - 1) * β ∈ Ioo (-β) β := ⟨by nlinarith [ht₂.1], by nlinarith [ht₂.2]⟩
    dsimp only [c₀] at heq
    rw [hc_Ioo _ hψ₁, hc_Ioo _ hψ₂] at heq
    have harc : arcPt ζ r ((2 * t₁ - 1) * β) = arcPt ζ r ((2 * t₂ - 1) * β) := by
      have h1 := hgf _ (arcPt_mem_ball_of_lt_arccos hζ hr_pos (by linarith) (abs_lt.mpr hψ₁))
      have h2 := hgf _ (arcPt_mem_ball_of_lt_arccos hζ hr_pos (by linarith) (abs_lt.mpr hψ₂))
      rw [← h1, ← h2, heq]
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ]; exact zero_lt_one)
    have hexp : Complex.exp ((((2 * t₁ - 1) * β : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((2 * t₂ - 1) * β : ℝ) : ℂ) * Complex.I) := by
      dsimp only [arcPt] at harc
      have h1 := mul_left_cancel₀ hζ_ne harc
      have h2 : (r : ℂ) * Complex.exp ((((2 * t₁ - 1) * β : ℝ) : ℂ) * Complex.I) =
          (r : ℂ) * Complex.exp ((((2 * t₂ - 1) * β : ℝ) : ℂ) * Complex.I) := by linear_combination -h1
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') h2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hI : (((2 * t₁ - 1) * β - (2 * t₂ - 1) * β : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (2 * Real.pi) * Complex.I := by push_cast at hk ⊢; linear_combination hk
    have hsub : (2 * t₁ - 1) * β - (2 * t₂ - 1) * β = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
    have hβ_lt : β < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.strictAntiOn_arccos ⟨by norm_num, zero_le_one⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hk_abs : |(k : ℝ)| < 1 := by
      have h1 : |(2 * t₁ - 1) * β - (2 * t₂ - 1) * β| < Real.pi := by
        rw [abs_lt]; constructor <;> nlinarith [hψ₁.1, hψ₁.2, hψ₂.1, hψ₂.2]
      rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      rcases abs_lt.mp hk_abs with ⟨h1, h2⟩
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hsub
    nlinarith
  have hC_eq₀ : C_open = c₀ '' Ioo 0 1 := by
    rw [hC_eq]; ext w; constructor
    · rintro ⟨ψ, hψ, rfl⟩
      have hlo : -1 < ψ / β := (lt_div_iff₀ hβ_pos).mpr (by linarith [hψ.1])
      have hhi : ψ / β < 1 := (div_lt_one hβ_pos).mpr hψ.2
      refine ⟨(ψ / β + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp only [c₀]; congr 1; field_simp [hβ_pos.ne']; ring
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(2 * t - 1) * β, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
  have hc₀_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖c₀ t - c₀ 0‖ ≤ ρ₀ := fun t ht => by
    rw [hc₀_0]
    have hlt := hc_diam ((2 * t - 1) * β) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      (-β) (left_mem_Icc.mpr (by linarith))
    exact (hlt.trans_le (min_le_right _ _)).le.trans (by linarith)
  have hex_J : ∃ γJ : Circle → ℂ, Topology.IsEmbedding γJ ∧
      C_open ⊆ range γJ ∧ range γJ ⊆ C_open ∪ Γ ∧
      (∀ z ∈ range γJ, ‖z - pM‖ ≤ ρ₀) ∧ IsConnected (Γ \ range γJ) := by
    rw [hC_eq₀, ← hc₀_0]
    by_cases hpeq : c₀ 1 = c₀ 0
    · obtain ⟨γJ, hγJ, _, h1, h2, h3, h4⟩ := crosscut_jordan_same_end hγ hc₀_cont
        (fun t ht => hWsubΓc (hc₀_Ioo_memW t ht)) hc₀_inj_Ioo (hc₀_0.symm ▸ hc_neg_Γ) hpeq hc₀_bd
      exact ⟨γJ, hγJ, h1, h2, h3, h4⟩
    · set sM : Circle := hγ_homeo.symm ⟨pM, hc_neg_Γ⟩
      set sP : Circle := hγ_homeo.symm ⟨pP, hc_pos_Γ⟩
      have hγsM : γ sM = c₀ 0 := by
        rw [hc₀_0]; exact congrArg Subtype.val (hγ_homeo.apply_symm_apply (⟨pM, hc_neg_Γ⟩ : Γ))
      have hγsP : γ sP = c₀ 1 := by
        rw [hc₀_1]; exact congrArg Subtype.val (hγ_homeo.apply_symm_apply (⟨pP, hc_pos_Γ⟩ : Γ))
      have hs_dist : dist sP sM < min δ_arc 1 := by
        have h1 : dist (⟨pP, hc_pos_Γ⟩ : Γ) ⟨pM, hc_neg_Γ⟩ < η := by
          change dist pP pM < η
          rw [dist_eq_norm]; exact hp_close.trans_le (min_le_left _ _)
        exact hη h1
      exact crosscut_jordan_diff_end hγ hc₀_cont
        (fun t ht => hWsubΓc (hc₀_Ioo_memW t ht)) hc₀_inj_Ioo hγsM hγsP hpeq hρ₀_pos
        (fun _ _ h => hδ_arc h) hs_dist hc₀_bd
  -- Now apply Sections 3 & 4 (frontier_component_eq + jordan_interior_nonempty) to γJ!
  obtain ⟨γJ, hγJ, hC_subJ, hJ_sub, hJ_ball, hΓdiff_conn⟩ := hex_J
  let J : Set ℂ := range γJ
  -- Outer connected set E_J = {z | ρ₀ < ‖z - pM‖} ⊆ Jᶜ
  let E_J : Set ℂ := {z : ℂ | ρ₀ < ‖z - pM‖}
  have hEJ_sub : E_J ⊆ Jᶜ := fun z hz hmem => not_le_of_gt hz (hJ_ball z hmem)
  have hEJ_conn : IsConnected E_J := by
    have heq : E_J = (fun w => w + pM) '' {w : ℂ | ρ₀ < ‖w‖} := by
      ext z; constructor
      · intro hz; exact ⟨z - pM, hz, sub_add_cancel z pM⟩
      · rintro ⟨w, hw, rfl⟩; simpa [E_J] using hw
    have houter : IsConnected {w : ℂ | ρ₀ < ‖w‖} := by
      have hunion : {w : ℂ | ρ₀ < ‖w‖} = ⋃ n : ℕ, {w : ℂ | ρ₀ + 1 / ((n : ℝ) + 1) ≤ ‖w‖} := by
        ext w; simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro hw
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (‖w‖ - ρ₀))
          refine ⟨n, ?_⟩
          have h1 : 1 / ((n : ℝ) + 1) < ‖w‖ - ρ₀ := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
            have h2 := (div_lt_iff₀ (sub_pos.mpr hw)).mp hn
            nlinarith [sub_pos.mpr hw]
          linarith
        · rintro ⟨n, hn⟩; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      rw [hunion]
      refine ⟨⟨((ρ₀ + 2 : ℝ) : ℂ), mem_iUnion.mpr ⟨0, by
        simp only [mem_ofPred_eq, Nat.cast_zero, zero_add, div_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < ρ₀ + 2)]; linarith⟩⟩, ?_⟩
      apply isPreconnected_iUnion ⟨((ρ₀ + 2 : ℝ) : ℂ), mem_iInter.mpr fun n => by
        change ρ₀ + 1 / ((n : ℝ) + 1) ≤ ‖((ρ₀ + 2 : ℝ) : ℂ)‖
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith⟩
      intro n
      exact (isPathConnected_outer (ρ₀ + 1 / ((n : ℝ) + 1)) (by positivity)).isConnected.isPreconnected
    rw [heq]; exact houter.image _ (continuous_id.add continuous_const).continuousOn
  have hf0_EJ : f 0 ∈ E_J := by
    change ρ₀ < ‖f 0 - pM‖
    have h1 := hdist_f0 pM hc_neg_Γ
    have h2 : ρ₀ ≤ d₀ / 2 := by
      dsimp only [ρ₀]
      have : min (min d₀ cΓ) (ε / 2) ≤ d₀ := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    linarith
  let U_J : Set ℂ := connectedComponentIn Jᶜ (f 0)
  have hEJ_subUJ : E_J ⊆ U_J := hEJ_conn.isPreconnected.subset_connectedComponentIn hf0_EJ hEJ_sub
  -- W₂ = f '' (ball 0 1 \ closedBall ζ r) ⊆ U_J
  let D₁ : Set ℂ := Metric.ball ζ r ∩ Metric.ball 0 1
  let D₂ : Set ℂ := Metric.ball 0 1 \ Metric.closedBall ζ r
  let W₁ : Set ℂ := f '' D₁
  let W₂ : Set ℂ := f '' D₂
  have hD₁_conn : IsConnected D₁ := by
    refine ⟨⟨arcPt ζ (r / 2) 0, ?_, ?_⟩, ((convex_ball ζ r).inter (convex_ball 0 1)).isPreconnected⟩
    · rw [Metric.mem_ball, arcPt_dist_eq hζ (by positivity)]; linarith
    · exact arcPt_mem_ball_of_lt_arccos hζ (by positivity) (by linarith)
        (by rw [abs_zero]; exact Real.arccos_pos.mpr (by linarith))
  have hD₂_conn : IsConnected D₂ := disk_sdiff_closedBall_isConnected hζ hr_pos hr_half
  have hW₁_conn : IsConnected W₁ := hD₁_conn.image f (hf_diff.continuousOn.mono inter_subset_right)
  have hW₂_conn : IsConnected W₂ := hD₂_conn.image f (hf_diff.continuousOn.mono sdiff_subset)
  have hW₁_disjJ : W₁ ⊆ Jᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hmem
    rcases hJ_sub hmem with hC | hΓ
    · obtain ⟨w, ⟨hws, hwb⟩, hfw⟩ := hC
      have hzw : z = w := by rw [← hgf z hz.2, ← hgf w hwb, hfw]
      rw [hzw] at hz
      exact ne_of_lt (Metric.mem_ball.mp hz.1) (Metric.mem_sphere.mp hws)
    · exact hWsubΓc (hf_maps hz.2) hΓ
  have hW₂_disjJ : W₂ ⊆ Jᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hmem
    rcases hJ_sub hmem with hC | hΓ
    · obtain ⟨w, ⟨hws, hwb⟩, hfw⟩ := hC
      have hzw : z = w := by rw [← hgf z hz.1, ← hgf w hwb, hfw]
      rw [hzw] at hz
      exact hz.2 (Metric.sphere_subset_closedBall hws)
    · exact hWsubΓc (hf_maps hz.1) hΓ
  have hf0_W₂ : f 0 ∈ W₂ := ⟨0, ⟨Metric.mem_ball_self zero_lt_one, by
    rw [Metric.mem_closedBall, dist_zero_left, hζ]; linarith⟩, rfl⟩
  have hW₂_subUJ : W₂ ⊆ U_J := hW₂_conn.isPreconnected.subset_connectedComponentIn hf0_W₂ hW₂_disjJ
  -- Γ \ J ⊆ U_J via q_far
  have hΓdiff_subUJ : Γ \ J ⊆ U_J := by
    obtain ⟨q_far, hq_Γ, hq_dist⟩ := hex_far pM hc_neg_Γ
    have hq_EJ : q_far ∈ E_J := by
      change ρ₀ < ‖q_far - pM‖
      have h1 : ρ₀ ≤ cΓ / 2 := by
        dsimp only [ρ₀]
        have : min (min d₀ cΓ) (ε / 2) ≤ cΓ := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      linarith
    have hq_mem : q_far ∈ Γ \ J := ⟨hq_Γ, hEJ_sub hq_EJ⟩
    have h1 := hΓdiff_conn.isPreconnected.subset_connectedComponentIn hq_mem
      (show Γ \ J ⊆ Jᶜ from fun _ h => h.2)
    have heq : connectedComponentIn Jᶜ q_far = U_J :=
      (connectedComponentIn_eq (hEJ_subUJ hq_EJ)).symm
    rwa [heq] at h1
  -- Bounded component V_J of Jᶜ from jordan_interior_nonempty!
  obtain ⟨v₀, hv₀_compl, hVJ_bdd⟩ := jordan_interior_nonempty hγJ
  let V_J : Set ℂ := connectedComponentIn Jᶜ v₀
  have hVJ_disjUJ : Disjoint V_J U_J := by
    rw [Set.disjoint_left]
    intro x hxV hxU
    have heq : V_J = U_J := (connectedComponentIn_eq hxV).trans (connectedComponentIn_eq hxU).symm
    have hUJ_bdd : Bornology.IsBounded U_J := heq ▸ hVJ_bdd
    obtain ⟨M, hM⟩ := hUJ_bdd.subset_ball pM
    set big : ℂ := pM + ((max M ρ₀ + 1 : ℝ) : ℂ)
    have hbig_EJ : big ∈ E_J := by
      change ρ₀ < ‖big - pM‖
      have : big - pM = ((max M ρ₀ + 1 : ℝ) : ℂ) := by dsimp only [big]; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right M ρ₀])]
      linarith [le_max_right M ρ₀]
    have hlt := Metric.mem_ball.mp (hM (hEJ_subUJ hbig_EJ))
    rw [dist_eq_norm] at hlt
    have : big - pM = ((max M ρ₀ + 1 : ℝ) : ℂ) := by dsimp only [big]; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right M ρ₀])] at hlt
    linarith [le_max_left M ρ₀]
  have hVJ_sub_ball : ∀ z ∈ V_J, ‖z - pM‖ ≤ ρ₀ := fun z hz => by
    by_contra hgt; push Not at hgt
    exact Set.disjoint_left.mp hVJ_disjUJ hz (hEJ_subUJ hgt)
  have hVJ_subΓc : V_J ⊆ Γᶜ := fun z hz hzΓ => by
    by_cases hzJ : z ∈ J
    · exact connectedComponentIn_subset Jᶜ v₀ hz hzJ
    · exact Set.disjoint_left.mp hVJ_disjUJ hz (hΓdiff_subUJ ⟨hzΓ, hzJ⟩)
  -- frontier V_J = J intersects W (at f (arcPt ζ r 0) ∈ C_open ⊆ J ∩ W!), so V_J ⊆ W!
  have hVJ_fr : frontier V_J = J := frontier_component_eq hγJ hv₀_compl
  have hmid_C : f (arcPt ζ r 0) ∈ C_open :=
    ⟨arcPt ζ r 0, ⟨by rw [Metric.mem_sphere]; exact arcPt_dist_eq hζ hr_pos.le 0,
      arcPt_mem_ball_of_lt_arccos hζ hr_pos (by linarith) (by rw [abs_zero]; exact hβ_pos)⟩, rfl⟩
  have hmid_W : f (arcPt ζ r 0) ∈ W :=
    hf_maps (arcPt_mem_ball_of_lt_arccos hζ hr_pos (by linarith) (by rw [abs_zero]; exact hβ_pos))
  have hmid_cl : f (arcPt ζ r 0) ∈ closure V_J := by
    have : f (arcPt ζ r 0) ∈ frontier V_J := hVJ_fr.symm ▸ hC_subJ hmid_C
    exact frontier_subset_closure this
  obtain ⟨y, hyW, hyVJ⟩ := mem_closure_iff.mp hmid_cl W hWopen hmid_W
  have hVJ_subW : V_J ⊆ W := by
    have h1 := isPreconnected_connectedComponentIn.subset_connectedComponentIn hyVJ hVJ_subΓc
    have heq : connectedComponentIn Γᶜ y = W := (connectedComponentIn_eq hyW).symm
    rwa [heq] at h1
  -- Since y ∈ V_J ⊆ W \ (C_open ∪ W₂) = W₁, we get y ∈ W₁, hence W₁ ⊆ V_J ⊆ closedBall pM ρ₀!
  have hy_W₁ : y ∈ W₁ := by
    have hgy_ball : g y ∈ Metric.ball (0 : ℂ) 1 := hg_maps (hVJ_subW hyVJ)
    have hfy : f (g y) = y := hfg y (hVJ_subW hyVJ)
    refine ⟨g y, ⟨?_, hgy_ball⟩, hfy⟩
    by_contra hge
    rw [Metric.mem_ball, not_lt] at hge
    rcases hge.eq_or_lt with heq_r | hgt_r
    · have hyC : y ∈ C_open := ⟨g y, ⟨Metric.mem_sphere.mpr heq_r.symm, hgy_ball⟩, hfy⟩
      exact connectedComponentIn_subset Jᶜ v₀ hyVJ (hC_subJ hyC)
    · have hyW₂ : y ∈ W₂ := ⟨g y, ⟨hgy_ball, by rw [Metric.mem_closedBall]; exact not_le_of_gt hgt_r⟩, hfy⟩
      exact Set.disjoint_left.mp hVJ_disjUJ hyVJ (hW₂_subUJ hyW₂)
  have hW₁_subVJ : W₁ ⊆ V_J := by
    have h1 := hW₁_conn.isPreconnected.subset_connectedComponentIn hy_W₁ hW₁_disjJ
    have heq : connectedComponentIn Jᶜ y = V_J := (connectedComponentIn_eq hyVJ).symm
    rwa [heq] at h1
  refine ⟨r, hr_pos, fun z₁ hz₁ z₂ hz₂ => ?_⟩
  have h1 : ‖f z₁ - pM‖ ≤ ρ₀ := hVJ_sub_ball (f z₁) (hW₁_subVJ ⟨z₁, hz₁, rfl⟩)
  have h2 : ‖f z₂ - pM‖ ≤ ρ₀ := hVJ_sub_ball (f z₂) (hW₁_subVJ ⟨z₂, hz₂, rfl⟩)
  have htri : ‖f z₁ - f z₂‖ ≤ ‖f z₁ - pM‖ + ‖pM - f z₂‖ := by
    have heq : f z₁ - f z₂ = (f z₁ - pM) + (pM - f z₂) := by ring
    rw [heq]; exact norm_add_le _ _
  rw [norm_sub_rev pM (f z₂)] at htri
  have hρ_lt : 2 * ρ₀ < ε := by
    dsimp only [ρ₀]
    have : min (min d₀ cΓ) (ε / 2) ≤ ε / 2 := min_le_right _ _
    linarith
  linarith

private lemma caratheodory_continuous_extension {γ : Circle → ℂ} (hγ : Topology.IsEmbedding γ)
    {w₀ : ℂ} (hw₀ : w₀ ∉ range γ) (hWbdd : Bornology.IsBounded (connectedComponentIn (range γ)ᶜ w₀))
    {f g : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg_diff : DifferentiableOn ℂ g (connectedComponentIn (range γ)ᶜ w₀))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (connectedComponentIn (range γ)ᶜ w₀))
    (hg_maps : Set.MapsTo g (connectedComponentIn (range γ)ᶜ w₀) (Metric.ball 0 1))
    (hgf : ∀ w ∈ Metric.ball (0 : ℂ) 1, g (f w) = w)
    (hfg : ∀ z ∈ connectedComponentIn (range γ)ᶜ w₀, f (g z) = z) :
    ∃ F : ℂ → ℂ,
      ContinuousOn F (Metric.closedBall 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, F z = f z) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, F z ∈ range γ) ∧
      F '' Metric.sphere (0 : ℂ) 1 = range γ := by
  classical
  let Γ : Set ℂ := range γ
  let W : Set ℂ := connectedComponentIn Γᶜ w₀
  have hWopen : IsOpen W := (isCompact_range hγ.continuous).isClosed.isOpen_compl.connectedComponentIn
  have hWfr : frontier W = Γ := frontier_component_eq hγ hw₀
  have hWsubΓc : W ⊆ Γᶜ := connectedComponentIn_subset Γᶜ w₀
  have hosc : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ∀ ε > 0, ∃ r > 0,
      ∀ z₁ ∈ Metric.ball ζ r ∩ Metric.ball 0 1,
        ∀ z₂ ∈ Metric.ball ζ r ∩ Metric.ball 0 1, ‖f z₁ - f z₂‖ < ε :=
    fun ζ hζ ε hε => caratheodory_oscillation hγ hw₀ hWbdd hf_diff hg_diff hf_maps hg_maps hgf hfg
      (by simpa [Metric.mem_sphere, dist_zero_right] using hζ) hε
  -- For each ζ ∈ sphere 0 1, f((1 - 1/(n+2)) ζ) converges!
  have hlim_ex : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ∃ p : ℂ,
      Filter.Tendsto f (nhdsWithin ζ (Metric.ball 0 1)) (nhds p) := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hcauchy : CauchySeq (fun n : ℕ => f (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ζ)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨r, hr, hball⟩ := hosc ζ hζ ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hmem : ∀ k : ℕ, N ≤ k → (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * ζ) ∈ Metric.ball ζ r ∩ Metric.ball 0 1 := by
        intro k hk
        have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hinv_lt : 1 / ((k : ℝ) + 2) < r := by
          rw [div_lt_iff₀ hpos]
          have h1 := (div_lt_iff₀ hr).mp hN
          nlinarith
        constructor
        · rw [Metric.mem_ball, dist_eq_norm]
          have hsub : ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * ζ - ζ = ((-1 / ((k : ℝ) + 2) : ℝ) : ℂ) * ζ := by
            push_cast; ring
          rw [hsub, norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_eq_abs,
            neg_div, abs_neg, abs_of_pos (by positivity)]
          exact hinv_lt
        · rw [Metric.mem_ball, dist_zero_right, norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hlt1 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
          rw [abs_of_pos (sub_pos.mpr hlt1)]; linarith [div_pos zero_lt_one hpos]
      rw [dist_eq_norm]
      exact hball _ (hmem m hm) _ (hmem n hn)
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨p, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨r, hr, hball⟩ := hosc ζ hζ (ε / 2) (by positivity)
    rw [Metric.tendsto_atTop] at hp
    obtain ⟨N₁, hN₁⟩ := hp (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / r)
    set n : ℕ := max N₁ N₂
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv_lt : 1 / ((n : ℝ) + 2) < r := by
      rw [div_lt_iff₀ hn_pos]
      have h1 := (div_lt_iff₀ hr).mp hN₂
      have hle : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N₁ N₂
      nlinarith
    have hzn_mem : (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ζ) ∈ Metric.ball ζ r ∩ Metric.ball 0 1 := by
      constructor
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ζ - ζ = ((-1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ζ := by
          push_cast; ring
        rw [hsub, norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_eq_abs,
          neg_div, abs_neg, abs_of_pos (by positivity)]
        exact hinv_lt
      · rw [Metric.mem_ball, dist_zero_right, norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hn_pos).mpr (by linarith)
        rw [abs_of_pos (sub_pos.mpr hlt1)]; linarith [div_pos zero_lt_one hn_pos]
    refine ⟨r, hr, fun z hz hdz => ?_⟩
    have h1 : dist (f z) (f (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ζ)) < ε / 2 := by
      rw [dist_eq_norm]; exact hball z ⟨Metric.mem_ball.mpr hdz, hz⟩ _ hzn_mem
    have h2 : dist (f (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ζ)) p < ε / 2 := hN₁ n (le_max_left N₁ N₂)
    calc dist (f z) p ≤ dist (f z) (f (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ζ)) +
          dist (f (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ζ)) p := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  let F : ℂ → ℂ := fun z =>
    if hz : z ∈ Metric.ball (0 : ℂ) 1 then f z
    else if hzs : z ∈ Metric.sphere (0 : ℂ) 1 then Classical.choose (hlim_ex z hzs)
    else 0
  have hF_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = f z := fun z hz => by dsimp only [F]; rw [dif_pos hz]
  have hF_sphere_lim : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      Filter.Tendsto f (nhdsWithin ζ (Metric.ball 0 1)) (nhds (F ζ)) := fun ζ hζ => by
    have hnot : ζ ∉ Metric.ball (0 : ℂ) 1 := fun h => by
      have h1 : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using h
      have h2 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      linarith
    dsimp only [F]; rw [dif_neg hnot, dif_pos hζ]
    exact Classical.choose_spec (hlim_ex ζ hζ)
  have hF_cont : ContinuousOn F (Metric.closedBall 0 1) := by
    intro z hz
    by_cases hzb : z ∈ Metric.ball (0 : ℂ) 1
    · have hev : F =ᶠ[nhds z] f := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzb) hF_ball
      exact ((hf_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hzb)).congr hev.symm).continuousWithinAt
    · have hzs : z ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball, not_lt] at hzb
        exact le_antisymm hz hzb
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hlim_z⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hF_sphere_lim z hzs) (ε / 2) (by positivity)
      refine ⟨δ, hδ, fun w hw hdw => ?_⟩
      by_cases hwb : w ∈ Metric.ball (0 : ℂ) 1
      · rw [hF_ball w hwb]; exact (hlim_z hwb hdw).trans (by linarith)
      · have hws : w ∈ Metric.sphere (0 : ℂ) 1 := by
          rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hw; rw [Metric.mem_ball, not_lt] at hwb
          exact le_antisymm hw hwb
        obtain ⟨δ₂, hδ₂, hlim_w⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hF_sphere_lim w hws) (ε / 2) (by positivity)
        -- Pick x ∈ ball w (min δ₂ (δ - dist w z)) ∩ ball 0 1
        set η : ℝ := min δ₂ (δ - dist w z)
        have hη : 0 < η := lt_min hδ₂ (sub_pos.mpr hdw)
        have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hws
        set t : ℝ := min (η / 2) (1 / 2)
        have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
        let x : ℂ := ((1 - t : ℝ) : ℂ) * w
        have hx_ball : x ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right]; dsimp only [x]
          rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith [min_le_right (η / 2) (1 / 2)])]; linarith
        have hx_w : dist x w < δ₂ := by
          rw [dist_eq_norm]
          have : x - w = ((-t : ℝ) : ℂ) * w := by dsimp only [x]; push_cast; ring
          rw [this, norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
          have h1 : t ≤ η / 2 := min_le_left _ _
          have h2 : η ≤ δ₂ := min_le_left _ _
          linarith
        have hx_z : dist x z < δ := by
          have hxw' : dist x w < δ - dist w z := by
            rw [dist_eq_norm]
            have : x - w = ((-t : ℝ) : ℂ) * w := by dsimp only [x]; push_cast; ring
            rw [this, norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
            have h1 : t ≤ η / 2 := min_le_left _ _
            have h2 : η ≤ δ - dist w z := min_le_right _ _
            linarith
          calc dist x z ≤ dist x w + dist w z := dist_triangle x w z
            _ < (δ - dist w z) + dist w z := add_lt_add_of_lt_of_le hxw' le_rfl
            _ = δ := sub_add_cancel _ _
        have h1 : dist (f x) (F w) < ε / 2 := hlim_w hx_ball hx_w
        have h2 : dist (f x) (F z) < ε / 2 := hlim_z hx_ball hx_z
        calc dist (F w) (F z) ≤ dist (F w) (f x) + dist (f x) (F z) := dist_triangle _ _ _
          _ = dist (f x) (F w) + dist (f x) (F z) := by rw [dist_comm]
          _ < ε / 2 + ε / 2 := add_lt_add h1 h2
          _ = ε := add_halves ε
  have hF_sphere_Γ : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, F ζ ∈ Γ := by
    intro ζ hζ
    have hlim := hF_sphere_lim ζ hζ
    have hne_nhds : (nhdsWithin ζ (Metric.ball (0 : ℂ) 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro ε hε
      have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      set t : ℝ := min (ε / 2) (1 / 2)
      have ht : 0 < t := lt_min (by positivity) (by norm_num)
      refine ⟨((1 - t : ℝ) : ℂ) * ζ, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_mul, hζ1, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by linarith [min_le_right (ε / 2) (1 / 2)])]; linarith
      · rw [dist_comm, dist_eq_norm]
        have : ((1 - t : ℝ) : ℂ) * ζ - ζ = ((-t : ℝ) : ℂ) * ζ := by push_cast; ring
        rw [this, norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
        linarith [min_le_left (ε / 2) (1 / 2)]
    have hcl : F ζ ∈ closure W :=
      mem_closure_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun w hw => hf_maps hw)
    have hnotW : F ζ ∉ W := by
      intro hmem
      have hgc := hg_diff.continuousOn.continuousAt (hWopen.mem_nhds hmem)
      have hglim := hgc.tendsto.comp hlim
      have hev : (fun w => g (f w)) =ᶠ[nhdsWithin ζ (Metric.ball 0 1)] id :=
        Filter.eventually_of_mem self_mem_nhdsWithin hgf
      have hid_lim : Filter.Tendsto id (nhdsWithin ζ (Metric.ball 0 1)) (nhds ζ) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have heq : g (F ζ) = ζ := tendsto_nhds_unique (hglim.congr' hev) hid_lim
      have hlt : ‖g (F ζ)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hg_maps hmem
      have h1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      rw [heq, h1] at hlt; exact lt_irrefl 1 hlt
    rw [← hWfr]; exact ⟨hcl, fun hi => hnotW (interior_subset hi)⟩
  have hF_sphere_surj : F '' Metric.sphere (0 : ℂ) 1 = Γ := by
    apply Subset.antisymm (by rintro _ ⟨ζ, hζ, rfl⟩; exact hF_sphere_Γ ζ hζ)
    intro p hp
    have hp_cl : p ∈ closure W := frontier_subset_closure (hWfr.symm ▸ hp)
    have hW_sub : W ⊆ F '' Metric.closedBall 0 1 := by
      intro w hw
      exact ⟨g w, Metric.ball_subset_closedBall (hg_maps hw), by rw [hF_ball _ (hg_maps hw), hfg w hw]⟩
    have himg_closed : IsClosed (F '' Metric.closedBall 0 1) :=
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hF_cont).isClosed
    have hp_img : p ∈ F '' Metric.closedBall 0 1 :=
      (closure_minimal hW_sub himg_closed) hp_cl
    obtain ⟨z, hz_cb, rfl⟩ := hp_img
    by_cases hzb : z ∈ Metric.ball (0 : ℂ) 1
    · exfalso; rw [hF_ball z hzb] at hp; exact hWsubΓc (hf_maps hzb) hp
    · refine ⟨z, ?_, rfl⟩
      rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hz_cb; rw [Metric.mem_ball, not_lt] at hzb
      exact le_antisymm hz_cb hzb
  exact ⟨F, hF_cont, hF_ball, hF_sphere_Γ, hF_sphere_surj⟩

private lemma no_constant_boundary_arc {F : ℂ → ℂ} {p : ℂ} {θ₁ a b : ℝ}
    (hF_cont : ContinuousOn F (Metric.closedBall 0 1))
    (hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hab : a < b)
    (hconst : ∀ φ ∈ Ioo a b, F (Circle.exp (θ₁ + φ) : ℂ) = p) :
    F 0 = p := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * Real.pi / (b - a))
  set N : ℕ := max N0 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hN_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set step : ℝ := 2 * Real.pi / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (by positivity) hN_R
  have hstep_lt : step < b - a := by
    dsimp only [step]
    rw [div_lt_iff₀ hN_R]
    have hle : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 1
    have h1 := (div_lt_iff₀ (sub_pos.mpr hab)).mp hN0
    nlinarith [sub_pos.mpr hab]
  let ω : ℕ → ℂ := fun k => Complex.exp (((k : ℝ) * step : ℝ) * Complex.I)
  have hω_norm : ∀ k : ℕ, ‖ω k‖ = 1 := fun k => Complex.norm_exp_ofReal_mul_I _
  let P : ℂ → ℂ := fun z => ∏ k ∈ Finset.range N, (F (ω k * z) - p)
  have hP_cont : ContinuousOn P (Metric.closedBall 0 1) := by
    apply continuousOn_finsetProd
    intro k _
    refine (hF_cont.comp (continuousOn_const.mul continuousOn_id) fun z hz => ?_).sub continuousOn_const
    change ω k * z ∈ Metric.closedBall (0 : ℂ) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hω_norm, one_mul]
    exact mem_closedBall_zero_iff.mp hz
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) := by
    have heq : P = ∏ k ∈ Finset.range N, (fun z => F (ω k * z) - p) := by
      ext z; simp [P]
    rw [heq]
    apply DifferentiableOn.finsetProd
    intro k _
    refine (hF_diff.comp ((differentiableOn_const (ω k)).mul differentiableOn_id) fun z hz => ?_).sub
      (differentiableOn_const p)
    change ω k * z ∈ Metric.ball (0 : ℂ) 1
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hω_norm, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hP_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, P z = 0 := by
    intro z hz
    set s : Circle := ⟨z, hz⟩
    obtain ⟨θ, hθ⟩ := circle_exp_surj s
    set ψ : ℝ := θ - θ₁
    set j : ℤ := ⌊(a - ψ) / step⌋ + 1
    have hj_lo : a - ψ < (j : ℝ) * step := by
      have h1 : (a - ψ) / step < (j : ℝ) := by
        dsimp only [j]; push_cast; exact Int.lt_floor_add_one _
      exact (div_lt_iff₀ hstep_pos).mp h1
    have hj_hi : (j : ℝ) * step ≤ a - ψ + step := by
      have h1 : ((⌊(a - ψ) / step⌋ : ℤ) : ℝ) ≤ (a - ψ) / step := Int.floor_le _
      have h2 : ((⌊(a - ψ) / step⌋ : ℤ) : ℝ) * step ≤ a - ψ := (le_div_iff₀ hstep_pos).mp h1
      dsimp only [j]; push_cast; linarith
    have hφ_mem : ψ + (j : ℝ) * step ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hex_div : ∃ q : ℤ, ∃ k : ℕ, k < N ∧ j = (N : ℤ) * q + (k : ℤ) := by
      obtain ⟨m, hjm | hjm⟩ := Int.eq_nat_or_neg j
      · refine ⟨(m / N : ℕ), m % N, Nat.mod_lt m hN_pos, ?_⟩
        rw [hjm]
        have hdm : N * (m / N) + m % N = m := Nat.div_add_mod m N
        exact_mod_cast hdm.symm
      · by_cases h0 : m % N = 0
        · refine ⟨-((m / N : ℕ) : ℤ), 0, hN_pos, ?_⟩
          rw [hjm]
          have hdm : N * (m / N) + m % N = m := Nat.div_add_mod m N
          rw [h0, add_zero] at hdm
          have hdmZ : (N : ℤ) * ((m / N : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hdm
          linear_combination hdmZ
        · have hmod_pos : 0 < m % N := Nat.pos_of_ne_zero h0
          have hmod_lt : m % N < N := Nat.mod_lt m hN_pos
          refine ⟨-((m / N : ℕ) : ℤ) - 1, N - m % N, by omega, ?_⟩
          rw [hjm]
          have hdm : N * (m / N) + m % N = m := Nat.div_add_mod m N
          have hdmZ : (N : ℤ) * ((m / N : ℕ) : ℤ) + ((m % N : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hdm
          have hsubZ : ((N - m % N : ℕ) : ℤ) = (N : ℤ) - ((m % N : ℕ) : ℤ) :=
            Nat.cast_sub hmod_lt.le
          linear_combination hdmZ - hsubZ
    obtain ⟨q, k, hk_lt, hj_eq⟩ := hex_div
    have hωz_eq : ω k * z = (Circle.exp (θ₁ + (ψ + (j : ℝ) * step)) : ℂ) := by
      have hz_eq : z = Complex.exp ((θ : ℝ) * Complex.I) := by
        have := congrArg Subtype.val hθ
        simpa only [Circle.coe_exp] using this.symm
      rw [hz_eq, Circle.coe_exp]
      dsimp only [ω]
      have hj_div : (j : ℝ) = (N : ℝ) * (q : ℝ) + (k : ℝ) := by exact_mod_cast hj_eq
      have hdiff_exp : ((θ₁ + (ψ + (j : ℝ) * step) : ℝ) : ℂ) * Complex.I =
          (((k : ℝ) * step : ℝ) : ℂ) * Complex.I + ((θ : ℝ) : ℂ) * Complex.I +
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have hNstep : (N : ℝ) * step = 2 * Real.pi := mul_div_cancel₀ _ hN_R.ne'
        have hr : θ₁ + (ψ + (j : ℝ) * step) = (k : ℝ) * step + θ + (q : ℝ) * (2 * Real.pi) := by
          rw [hj_div]; dsimp only [ψ]; linear_combination (q : ℝ) * hNstep
        push_cast [hr]; ring
      rw [hdiff_exp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hk_lt)
    rw [hωz_eq, hconst _ hφ_mem, sub_self]
  -- Maximum Modulus Principle on closedBall 0 1 forces P 0 = 0
  have hP0 : P 0 = 0 := by
    have hne : (Metric.closedBall (0 : ℂ) 1).Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn hne
      (continuous_norm.comp_continuousOn hP_cont)
    by_cases hzb : z₀ ∈ Metric.ball (0 : ℂ) 1
    · have hmax_ball : IsMaxOn (norm ∘ P) (Metric.ball 0 1) z₀ := fun w hw =>
        hmax (Metric.ball_subset_closedBall hw)
      have hconst_ball := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hP_diff hzb hmax_ball
      have hP1 : P 1 = 0 := hP_sphere 1 (by simp)
      have hlim : Filter.Tendsto (fun t : ℝ => P ((t : ℝ) : ℂ)) (nhdsWithin 1 (Ioo 0 1)) (nhds (P 1)) := by
        have hlin : Filter.Tendsto (fun t : ℝ => ((t : ℝ) : ℂ)) (nhdsWithin 1 (Ioo 0 1))
            (nhdsWithin (1 : ℂ) (Metric.closedBall 0 1)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
              rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos ht.1]; exact ht.2.le
        exact (hP_cont 1 (Metric.mem_closedBall.mpr (by simp))).tendsto.comp hlin
      have hne_nhds : (nhdsWithin (1 : ℝ) (Ioo 0 1)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
        exact right_mem_Icc.mpr zero_le_one
      have hev : (fun t : ℝ => P ((t : ℝ) : ℂ)) =ᶠ[nhdsWithin 1 (Ioo 0 1)] fun _ => P z₀ :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
          hconst_ball (by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
            exact ht.2)
      have hPz0 : P z₀ = P 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim
      exact (hconst_ball (Metric.mem_ball_self zero_lt_one)).trans (hPz0.trans hP1)
    · have hz₀_sph : z₀ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hz₀; rw [Metric.mem_ball, not_lt] at hzb
        exact le_antisymm hz₀ hzb
      have hle : ‖P 0‖ ≤ ‖P z₀‖ := hmax (Metric.mem_closedBall_self zero_le_one)
      rw [hP_sphere z₀ hz₀_sph, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hpow : (F 0 - p) ^ N = 0 := by
    have : P 0 = (F 0 - p) ^ N := by simp [P]
    rw [← this, hP0]
  by_contra hne
  exact pow_ne_zero N (sub_ne_zero.mpr hne) hpow

private lemma caratheodory_boundary_inj {γ : Circle → ℂ} (hγ : Topology.IsEmbedding γ)
    {w₀ : ℂ}
    {f g F : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (connectedComponentIn (range γ)ᶜ w₀))
    (hg_maps : Set.MapsTo g (connectedComponentIn (range γ)ᶜ w₀) (Metric.ball 0 1))
    (hgf : ∀ w ∈ Metric.ball (0 : ℂ) 1, g (f w) = w)
    (hfg : ∀ z ∈ connectedComponentIn (range γ)ᶜ w₀, f (g z) = z)
    (hF_cont : ContinuousOn F (Metric.closedBall 0 1))
    (hF_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = f z)
    (hF_sphere_Γ : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, F ζ ∈ range γ) :
    Set.InjOn F (Metric.sphere (0 : ℂ) 1) := by
  let Γ : Set ℂ := range γ
  let W : Set ℂ := connectedComponentIn Γᶜ w₀
  have hΓclosed : IsClosed Γ := (isCompact_range hγ.continuous).isClosed
  have hWopen : IsOpen W := hΓclosed.isOpen_compl.connectedComponentIn
  have hWsubΓc : W ⊆ Γᶜ := connectedComponentIn_subset Γᶜ w₀
  intro ζ₁ hζ₁ ζ₂ hζ₂ hFeq
  by_contra hne
  set p : ℂ := F ζ₁
  have hpΓ : p ∈ Γ := hF_sphere_Γ ζ₁ hζ₁
  have hζ₁_norm : ‖ζ₁‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₁
  have hζ₂_norm : ‖ζ₂‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₂
  set s₁ : Circle := ⟨ζ₁, hζ₁⟩
  set s₂ : Circle := ⟨ζ₂, hζ₂⟩
  have hs_ne : s₂ ≠ s₁ := fun h => hne (congrArg Subtype.val h).symm
  obtain ⟨θ₁, hθ₁⟩ := circle_exp_surj s₁
  set τ := Complex.arg ((s₂ / s₁ : Circle) : ℂ)
  set δ := if 0 < τ then τ else τ + 2 * Real.pi
  have hτ0 : τ ≠ 0 := fun h0 => by
    have h1 : Circle.exp τ = s₂ / s₁ := Circle.exp_arg (s₂ / s₁)
    rw [h0, Circle.exp_zero] at h1
    exact hs_ne (div_eq_one.mp h1.symm)
  have hδ_mem : δ ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
    dsimp only [δ]; split_ifs with h
    · exact ⟨h, by linarith [Complex.arg_le_pi ((s₂ / s₁ : Circle) : ℂ), Real.pi_pos]⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg ((s₂ / s₁ : Circle) : ℂ), Real.pi_pos],
        by linarith [lt_of_le_of_ne (not_lt.mp h) hτ0]⟩
  have hθ₂ : Circle.exp (θ₁ + δ) = s₂ := by
    rw [Circle.exp_add, hθ₁]
    have hδe : Circle.exp δ = s₂ / s₁ := by
      dsimp only [δ]; split_ifs
      · exact Circle.exp_arg _
      · rw [Circle.exp_add, Circle.exp_arg, Circle.exp_two_pi, mul_one]
    rw [hδe, mul_comm, div_mul_cancel]
  -- Radial bent curve rpath : [0, 1] → closedBall 0 1 from ζ₁ through 0 to ζ₂
  let rpath : ℝ → ℂ := fun t =>
    if t ≤ 1 / 2 then ((1 - 2 * t : ℝ) : ℂ) * ζ₁ else ((2 * t - 1 : ℝ) : ℂ) * ζ₂
  have hrpath_cont : Continuous rpath := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht => ?_
    simp [ht]
  have hrpath_0 : rpath 0 = ζ₁ := by dsimp only [rpath]; rw [if_pos (by norm_num)]; norm_num
  have hrpath_half : rpath (1 / 2) = 0 := by dsimp only [rpath]; rw [if_pos le_rfl]; norm_num
  have hrpath_1 : rpath 1 = ζ₂ := by dsimp only [rpath]; rw [if_neg (by norm_num)]; norm_num
  have hrpath_cb : ∀ t ∈ Icc (0 : ℝ) 1, rpath t ∈ Metric.closedBall (0 : ℂ) 1 := fun t ht => by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [rpath]; split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), hζ₁_norm, mul_one]
      linarith [ht.1]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), hζ₂_norm, mul_one]
      linarith [ht.2]
  have hrpath_ball : ∀ t ∈ Ioo (0 : ℝ) 1, rpath t ∈ Metric.ball (0 : ℂ) 1 := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [rpath]; split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), hζ₁_norm, mul_one]
      linarith [ht.1]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), hζ₂_norm, mul_one]
      linarith [ht.2]
  have hrpath_inj : ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1, rpath t₁ = rpath t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hζ₁_ne : ζ₁ ≠ 0 := norm_pos_iff.mp (by rw [hζ₁_norm]; exact zero_lt_one)
    have hζ₂_ne : ζ₂ ≠ 0 := norm_pos_iff.mp (by rw [hζ₂_norm]; exact zero_lt_one)
    dsimp only [rpath] at heq
    split_ifs at heq with h1 h2 h2
    · have hmul := mul_right_cancel₀ hζ₁_ne heq
      have hreal : 1 - 2 * t₁ = 1 - 2 * t₂ := Complex.ofReal_injective hmul
      linarith
    · exfalso
      have hn := congrArg norm heq
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_pos (by linarith [not_le.mp h2]), hζ₁_norm, hζ₂_norm,
        mul_one, mul_one] at hn
      have hpos : 0 < 1 - 2 * t₁ := by linarith [not_le.mp h2]
      rw [hn] at heq
      exact hne (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith [not_le.mp h2])) heq)
    · exfalso
      have hn := congrArg norm heq
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith [not_le.mp h1]), abs_of_nonneg (by linarith), hζ₂_norm, hζ₁_norm,
        mul_one, mul_one] at hn
      rw [hn] at heq
      exact hne (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith [not_le.mp h1])) heq).symm
    · have hmul := mul_right_cancel₀ hζ₂_ne heq
      have hreal : 2 * t₁ - 1 = 2 * t₂ - 1 := Complex.ofReal_injective hmul
      linarith
  let c₀ : ℝ → ℂ := fun t => F (rpath t)
  have hc₀_cont : ContinuousOn c₀ (Icc 0 1) := hF_cont.comp hrpath_cont.continuousOn hrpath_cb
  have hc₀_0 : c₀ 0 = p := by dsimp only [c₀, p]; rw [hrpath_0]
  have hc₀_1 : c₀ 1 = c₀ 0 := by dsimp only [c₀]; rw [hrpath_1, hrpath_0, hFeq.symm]
  have hc₀_Ioo_W : ∀ t ∈ Ioo (0 : ℝ) 1, c₀ t ∈ W := fun t ht => by
    dsimp only [c₀]; rw [hF_ball _ (hrpath_ball t ht)]; exact hf_maps (hrpath_ball t ht)
  have hc₀_inj_Ioo : ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1, c₀ t₁ = c₀ t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only [c₀] at heq
    rw [hF_ball _ (hrpath_ball t₁ ht₁), hF_ball _ (hrpath_ball t₂ ht₂)] at heq
    have h1 := hgf _ (hrpath_ball t₁ ht₁)
    have h2 := hgf _ (hrpath_ball t₂ ht₂)
    exact hrpath_inj t₁ ht₁ t₂ ht₂ (by rw [← h1, ← h2, heq])
  obtain ⟨Rc, hRc⟩ := (isCompact_Icc.image_of_continuousOn hc₀_cont).isBounded.subset_ball p
  set R_J : ℝ := max Rc 1
  have hR_J_pos : 0 < R_J := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc₀_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖c₀ t - c₀ 0‖ ≤ R_J := fun t ht => by
    rw [hc₀_0]
    have h1 := Metric.mem_ball.mp (hRc ⟨t, ht, rfl⟩)
    rw [dist_eq_norm] at h1
    exact h1.le.trans (le_max_left _ _)
  -- Glue c₀ into a Jordan curve γJ via crosscut_jordan_same_end!
  obtain ⟨γJ, hγJ, hrJ, hJ_has, _, hJ_bd, hΓdiff_conn⟩ :=
    crosscut_jordan_same_end hγ hc₀_cont (fun t ht => hWsubΓc (hc₀_Ioo_W t ht))
      hc₀_inj_Ioo (hc₀_0.symm ▸ hpΓ) hc₀_1 hc₀_bd
  let J : Set ℂ := range γJ
  have hJ_inter_Γ : ∀ z ∈ J, z ∈ Γ → z = p := by
    intro z hzJ hzΓ
    rw [show J = c₀ '' Icc 0 1 from hrJ] at hzJ
    obtain ⟨t, ht, rfl⟩ := hzJ
    rcases ht.1.eq_or_lt with rfl | hgt0
    · exact hc₀_0
    · rcases ht.2.eq_or_lt with rfl | hlt1
      · exact hc₀_1.trans hc₀_0
      · exact (hWsubΓc (hc₀_Ioo_W t ⟨hgt0, hlt1⟩) hzΓ).elim
  -- Produce a component V₀ of Jᶜ that is disjoint from Γ
  have hex_V0 : ∃ v₁ ∈ Jᶜ, connectedComponentIn Jᶜ v₁ ⊆ Γᶜ := by
    obtain ⟨v₀, hv₀, hVJ_bdd⟩ := jordan_interior_nonempty hγJ
    let V_J : Set ℂ := connectedComponentIn Jᶜ v₀
    let E_J : Set ℂ := {z : ℂ | R_J < ‖z - p‖}
    have hEJ_sub : E_J ⊆ Jᶜ := fun z hz hmem => by
      change R_J < ‖z - p‖ at hz
      have := hJ_bd z hmem; rw [hc₀_0] at this; linarith
    have hEJ_conn : IsConnected E_J := by
      have heq : E_J = (fun w => w + p) '' {w : ℂ | R_J < ‖w‖} := by
        ext z; constructor
        · intro hz; exact ⟨z - p, hz, sub_add_cancel z p⟩
        · rintro ⟨w, hw, rfl⟩; simpa [E_J] using hw
      have houter : IsConnected {w : ℂ | R_J < ‖w‖} := by
        have hunion : {w : ℂ | R_J < ‖w‖} = ⋃ n : ℕ, {w : ℂ | R_J + 1 / ((n : ℝ) + 1) ≤ ‖w‖} := by
          ext w; simp only [mem_ofPred_eq, mem_iUnion]
          constructor
          · intro hw
            obtain ⟨n, hn⟩ := exists_nat_gt (1 / (‖w‖ - R_J))
            refine ⟨n, ?_⟩
            have h1 : 1 / ((n : ℝ) + 1) < ‖w‖ - R_J := by
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
              have h2 := (div_lt_iff₀ (sub_pos.mpr hw)).mp hn
              nlinarith [sub_pos.mpr hw]
            linarith
          · rintro ⟨n, hn⟩; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        rw [hunion]
        refine ⟨⟨((R_J + 2 : ℝ) : ℂ), mem_iUnion.mpr ⟨0, by
          simp only [mem_ofPred_eq, Nat.cast_zero, zero_add, div_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith : 0 < R_J + 2)]; linarith⟩⟩, ?_⟩
        apply isPreconnected_iUnion ⟨((R_J + 2 : ℝ) : ℂ), mem_iInter.mpr fun n => by
          change R_J + 1 / ((n : ℝ) + 1) ≤ ‖((R_J + 2 : ℝ) : ℂ)‖
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith⟩
        intro n
        exact (isPathConnected_outer (R_J + 1 / ((n : ℝ) + 1)) (by positivity)).isConnected.isPreconnected
      rw [heq]; exact houter.image _ (continuous_id.add continuous_const).continuousOn
    set u₀ : ℂ := p + ((R_J + 1 : ℝ) : ℂ)
    have hu₀_EJ : u₀ ∈ E_J := by
      change R_J < ‖u₀ - p‖
      have : u₀ - p = ((R_J + 1 : ℝ) : ℂ) := by dsimp only [u₀]; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    let U_J : Set ℂ := connectedComponentIn Jᶜ u₀
    have hEJ_subUJ : E_J ⊆ U_J := hEJ_conn.isPreconnected.subset_connectedComponentIn hu₀_EJ hEJ_sub
    have hVJ_disjUJ : Disjoint V_J U_J := by
      rw [Set.disjoint_left]
      intro x hxV hxU
      have heq : V_J = U_J := (connectedComponentIn_eq hxV).trans (connectedComponentIn_eq hxU).symm
      have hUJ_bdd : Bornology.IsBounded U_J := heq ▸ hVJ_bdd
      obtain ⟨M, hM⟩ := hUJ_bdd.subset_ball p
      set big : ℂ := p + ((max M R_J + 1 : ℝ) : ℂ)
      have hbig_EJ : big ∈ E_J := by
        change R_J < ‖big - p‖
        have : big - p = ((max M R_J + 1 : ℝ) : ℂ) := by dsimp only [big]; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right M R_J])]
        linarith [le_max_right M R_J]
      have hlt := Metric.mem_ball.mp (hM (hEJ_subUJ hbig_EJ))
      rw [dist_eq_norm] at hlt
      have : big - p = ((max M R_J + 1 : ℝ) : ℂ) := by dsimp only [big]; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right M R_J])] at hlt
      linarith [le_max_left M R_J]
    by_cases hmeet : ∃ q ∈ Γ \ J, q ∈ V_J
    · obtain ⟨q, hq_diff, hq_V⟩ := hmeet
      have hsubV : Γ \ J ⊆ V_J := by
        have h1 := hΓdiff_conn.isPreconnected.subset_connectedComponentIn hq_diff
          (show Γ \ J ⊆ Jᶜ from fun _ h => h.2)
        have heq : connectedComponentIn Jᶜ q = V_J := (connectedComponentIn_eq hq_V).symm
        rwa [heq] at h1
      refine ⟨u₀, hEJ_sub hu₀_EJ, fun z hz hzΓ => ?_⟩
      by_cases hzJ : z ∈ J
      · exact connectedComponentIn_subset Jᶜ u₀ hz hzJ
      · exact Set.disjoint_left.mp hVJ_disjUJ (hsubV ⟨hzΓ, hzJ⟩) hz
    · push Not at hmeet
      refine ⟨v₀, hv₀, fun z hz hzΓ => ?_⟩
      by_cases hzJ : z ∈ J
      · exact connectedComponentIn_subset Jᶜ v₀ hz hzJ
      · exact hmeet z ⟨hzΓ, hzJ⟩ hz
  obtain ⟨v₁, hv₁, hV0_subΓc⟩ := hex_V0
  let V₀ : Set ℂ := connectedComponentIn Jᶜ v₁
  have hV0_fr : frontier V₀ = J := frontier_component_eq hγJ hv₁
  have hf0_J : f 0 ∈ J := hJ_has ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
    dsimp only [c₀]; rw [hrpath_half, hF_ball 0 (Metric.mem_ball_self zero_lt_one)]⟩
  have hf0_W : f 0 ∈ W := hf_maps (Metric.mem_ball_self zero_lt_one)
  have hf0_clV0 : f 0 ∈ closure V₀ := frontier_subset_closure (hV0_fr.symm ▸ hf0_J)
  obtain ⟨y, hyW, hyV0⟩ := mem_closure_iff.mp hf0_clV0 W hWopen hf0_W
  have hV0_subW : V₀ ⊆ W := by
    have h1 := isPreconnected_connectedComponentIn.subset_connectedComponentIn hyV0 hV0_subΓc
    have heq : connectedComponentIn Γᶜ y = W := (connectedComponentIn_eq hyW).symm
    rwa [heq] at h1
  -- Sector decomposition of ball 0 1 \ rpath '' Ioo 0 1
  let sector (a b : ℝ) : Set ℂ :=
    (fun q : ℝ × ℝ => (q.1 : ℂ) * (Circle.exp (θ₁ + q.2) : ℂ)) '' (Ioo (0 : ℝ) 1 ×ˢ Ioo a b)
  have hsec_conn : ∀ a b : ℝ, a < b → IsConnected (sector a b) := fun a b hab =>
    ((isConnected_Ioo zero_lt_one).prod (isConnected_Ioo hab)).image _
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (continuous_subtype_val.comp (Circle.exp.continuous.comp
          (continuous_const.add continuous_snd)))).continuousOn
  have hsec_ball : ∀ a b : ℝ, sector a b ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro a b _ ⟨⟨r, φ⟩, ⟨⟨hr0, hr1⟩, _⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, Circle.norm_coe, mul_one]; exact hr1
  have hsec_disjJ : ∀ a b : ℝ, 0 ≤ a → b ≤ 2 * Real.pi → δ ∉ Ioo a b →
      f '' sector a b ⊆ Jᶜ := by
    rintro a b ha hb hδnot _ ⟨z, ⟨⟨r, φ⟩, ⟨hr, hφ⟩, rfl⟩, rfl⟩ hzJ
    rw [show J = c₀ '' Icc 0 1 from hrJ] at hzJ
    obtain ⟨t, ht, hct⟩ := hzJ
    have hz_ball : (r : ℂ) * (Circle.exp (θ₁ + φ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      hsec_ball a b ⟨(r, φ), ⟨hr, hφ⟩, rfl⟩
    have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht.1 (fun h0 => ?_), lt_of_le_of_ne ht.2 (fun h1 => ?_)⟩
      · rw [← h0, hc₀_0] at hct; exact hWsubΓc (hf_maps hz_ball) (hct ▸ hpΓ)
      · rw [h1, hc₀_1, hc₀_0] at hct; exact hWsubΓc (hf_maps hz_ball) (hct ▸ hpΓ)
    have heq_r : rpath t = (r : ℂ) * (Circle.exp (θ₁ + φ) : ℂ) := by
      have h1 : f (rpath t) = f ((r : ℂ) * (Circle.exp (θ₁ + φ) : ℂ)) := by
        rw [← hF_ball _ (hrpath_ball t ht_Ioo)]; exact hct
      rw [← hgf _ (hrpath_ball t ht_Ioo), ← hgf _ hz_ball, h1]
    dsimp only [rpath] at heq_r
    split_ifs at heq_r with ht_le
    · have hn := congrArg norm heq_r
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_pos hr.1, hζ₁_norm, Circle.norm_coe, mul_one, mul_one] at hn
      rw [hn] at heq_r
      have hce_val : ζ₁ = (Circle.exp (θ₁ + φ) : ℂ) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.1.ne') heq_r
      have hce : Complex.exp ((θ₁ : ℝ) * Complex.I) = Complex.exp ((θ₁ + φ : ℝ) * Complex.I) := by
        have h1 : (s₁ : ℂ) = (Circle.exp θ₁ : ℂ) := congrArg Subtype.val hθ₁.symm
        simpa only [Circle.coe_exp] using h1.symm.trans hce_val
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce
      have hI : ((-φ : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi) * Complex.I := by
        push_cast at hk ⊢; linear_combination hk
      have hsub : -φ = (k : ℝ) * (2 * Real.pi) := by
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
      have hφ_pos : 0 < φ := lt_of_le_of_lt ha hφ.1
      have hφ_lt : φ < 2 * Real.pi := lt_of_lt_of_le hφ.2 hb
      have hk_lt : k < 0 := by
        have : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
        exact_mod_cast this
      have hk_gt : -1 < k := by
        have : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
        exact_mod_cast this
      omega
    · have hn := congrArg norm heq_r
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith [not_le.mp ht_le]), abs_of_pos hr.1, hζ₂_norm, Circle.norm_coe,
        mul_one, mul_one] at hn
      rw [hn] at heq_r
      have hce_val : ζ₂ = (Circle.exp (θ₁ + φ) : ℂ) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.1.ne') heq_r
      have hce : Complex.exp ((θ₁ + δ : ℝ) * Complex.I) = Complex.exp ((θ₁ + φ : ℝ) * Complex.I) := by
        have h1 : (s₂ : ℂ) = (Circle.exp (θ₁ + δ) : ℂ) := congrArg Subtype.val hθ₂.symm
        simpa only [Circle.coe_exp] using h1.symm.trans hce_val
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce
      have hI : ((δ - φ : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi) * Complex.I := by
        push_cast at hk ⊢; linear_combination hk
      have hsub : δ - φ = (k : ℝ) * (2 * Real.pi) := by
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
      have hφ_pos : 0 < φ := lt_of_le_of_lt ha hφ.1
      have hφ_lt : φ < 2 * Real.pi := lt_of_lt_of_le hφ.2 hb
      have hdiff_lt : |δ - φ| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> linarith [hδ_mem.1, hδ_mem.2]
      have hk_abs : |(k : ℝ)| < 1 := by
        rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdiff_lt
        nlinarith [Real.pi_pos]
      have hk0 : k = 0 := by
        rcases abs_lt.mp hk_abs with ⟨h1, h2⟩
        have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
        have h2' : k < 1 := by exact_mod_cast h2
        omega
      rw [hk0, Int.cast_zero, zero_mul] at hsub
      have : δ = φ := by linarith
      exact hδnot (this ▸ hφ)
  -- Show g y lies in either sector 0 δ or sector δ (2π)
  have hgy_ball : g y ∈ Metric.ball (0 : ℂ) 1 := hg_maps hyW
  have hgy_notr : g y ∉ rpath '' Ioo (0 : ℝ) 1 := by
    rintro ⟨t, ht, hteq⟩
    have hyJ : y ∈ J := hJ_has ⟨t, ht, by dsimp only [c₀]; rw [hF_ball _ (hrpath_ball t ht), hteq, hfg y hyW]⟩
    exact connectedComponentIn_subset Jᶜ v₁ hyV0 hyJ
  have hgy_ne0 : g y ≠ 0 := fun h0 => hgy_notr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by rw [hrpath_half, h0]⟩
  set ry : ℝ := ‖g y‖
  have hry_Ioo : ry ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hgy_ne0, mem_ball_zero_iff.mp hgy_ball⟩
  set sy : Circle := ⟨((ry⁻¹ : ℝ) : ℂ) * g y, by
    change ((ry⁻¹ : ℝ) : ℂ) * g y ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hry_Ioo.1), inv_mul_cancel₀ hry_Ioo.1.ne']⟩
  set τy : ℝ := Complex.arg ((sy / s₁ : Circle) : ℂ)
  set φy : ℝ := if 0 ≤ τy then τy else τy + 2 * Real.pi
  have hφy_mem : φy ∈ Ico (0 : ℝ) (2 * Real.pi) := by
    dsimp only [φy]; split_ifs with h
    · exact ⟨h, by linarith [Complex.arg_le_pi ((sy / s₁ : Circle) : ℂ), Real.pi_pos]⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg ((sy / s₁ : Circle) : ℂ), Real.pi_pos],
        by linarith [not_le.mp h]⟩
  have hφy_exp : Circle.exp (θ₁ + φy) = sy := by
    rw [Circle.exp_add, hθ₁]
    have : Circle.exp φy = sy / s₁ := by
      dsimp only [φy]; split_ifs
      · exact Circle.exp_arg _
      · rw [Circle.exp_add, Circle.exp_arg, Circle.exp_two_pi, mul_one]
    rw [this, mul_comm, div_mul_cancel]
  have hgy_polar : (ry : ℂ) * (Circle.exp (θ₁ + φy) : ℂ) = g y := by
    rw [hφy_exp]
    change (ry : ℂ) * (((ry⁻¹ : ℝ) : ℂ) * g y) = g y
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hry_Ioo.1.ne', Complex.ofReal_one, one_mul]
  have hφy_ne0 : φy ≠ 0 := fun h0 => by
    apply hgy_notr
    refine ⟨(1 - ry) / 2, ⟨by linarith [hry_Ioo.2], by linarith [hry_Ioo.1]⟩, ?_⟩
    dsimp only [rpath]; rw [if_pos (by linarith [hry_Ioo.1])]
    have : 1 - 2 * ((1 - ry) / 2) = ry := by ring
    rw [this, ← hgy_polar, h0, add_zero, hθ₁]
  have hφy_neδ : φy ≠ δ := fun hδeq => by
    apply hgy_notr
    refine ⟨(1 + ry) / 2, ⟨by linarith [hry_Ioo.1], by linarith [hry_Ioo.2]⟩, ?_⟩
    dsimp only [rpath]; rw [if_neg (by linarith [hry_Ioo.1])]
    have : 2 * ((1 + ry) / 2) - 1 = ry := by ring
    rw [this, ← hgy_polar, hδeq, hθ₂]
  -- Therefore F is constant equal to p on an open boundary arc (θ₁ + a, θ₁ + b)!
  have hex_arc : ∃ a b : ℝ, a < b ∧ ∀ φ ∈ Ioo a b, F (Circle.exp (θ₁ + φ) : ℂ) = p := by
    have hfinish : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 2 * Real.pi → δ ∉ Ioo a b →
        g y ∈ sector a b → ∀ φ ∈ Ioo a b, F (Circle.exp (θ₁ + φ) : ℂ) = p := by
      intro a b ha hab hb hδnot hgy_sec φ hφ
      have hfsec_conn : IsConnected (f '' sector a b) :=
        (hsec_conn a b hab).image f (hf_diff.continuousOn.mono (hsec_ball a b))
      have hy_fsec : y ∈ f '' sector a b := ⟨g y, hgy_sec, hfg y hyW⟩
      have hfsec_subV0 : f '' sector a b ⊆ V₀ := by
        have h1 := hfsec_conn.isPreconnected.subset_connectedComponentIn hy_fsec
          (hsec_disjJ a b ha hb hδnot)
        have heq : connectedComponentIn Jᶜ y = V₀ := (connectedComponentIn_eq hyV0).symm
        rwa [heq] at h1
      have hlim : Filter.Tendsto (fun t : ℝ => F ((t : ℂ) * (Circle.exp (θ₁ + φ) : ℂ)))
          (nhdsWithin 1 (Ioo 0 1)) (nhds (F (Circle.exp (θ₁ + φ) : ℂ))) := by
        have hlin : Filter.Tendsto (fun t : ℝ => (t : ℂ) * (Circle.exp (θ₁ + φ) : ℂ))
            (nhdsWithin 1 (Ioo 0 1))
            (nhdsWithin (Circle.exp (θ₁ + φ) : ℂ) (Metric.closedBall 0 1)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : Continuous fun t : ℝ => (t : ℂ) * (Circle.exp (θ₁ + φ) : ℂ) := by fun_prop
            simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos ht.1, Circle.norm_coe, mul_one]; exact ht.2.le
        exact (hF_cont _ (Metric.sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)))).tendsto.comp hlin
      have hne_nhds : (nhdsWithin (1 : ℝ) (Ioo 0 1)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
        exact right_mem_Icc.mpr zero_le_one
      have hcl : F (Circle.exp (θ₁ + φ) : ℂ) ∈ closure V₀ := by
        refine mem_closure_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
        have hmem_sec : (t : ℂ) * (Circle.exp (θ₁ + φ) : ℂ) ∈ sector a b := ⟨(t, φ), ⟨ht, hφ⟩, rfl⟩
        rw [hF_ball _ (hsec_ball a b hmem_sec)]
        exact hfsec_subV0 ⟨_, hmem_sec, rfl⟩
      have hΓmem : F (Circle.exp (θ₁ + φ) : ℂ) ∈ Γ :=
        hF_sphere_Γ _ (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))
      have hJmem : F (Circle.exp (θ₁ + φ) : ℂ) ∈ J := by
        rw [← hV0_fr]
        exact ⟨hcl, fun hi => hV0_subΓc (interior_subset hi) hΓmem⟩
      exact hJ_inter_Γ _ hJmem hΓmem
    rcases lt_or_gt_of_ne hφy_neδ with hlt | hgt
    · exact ⟨0, δ, hδ_mem.1, hfinish 0 δ le_rfl hδ_mem.1 hδ_mem.2.le (fun h => lt_irrefl δ h.2)
        ⟨(ry, φy), ⟨hry_Ioo, ⟨lt_of_le_of_ne hφy_mem.1 (Ne.symm hφy_ne0), hlt⟩⟩, hgy_polar⟩⟩
    · exact ⟨δ, 2 * Real.pi, hδ_mem.2, hfinish δ (2 * Real.pi) hδ_mem.1.le hδ_mem.2 le_rfl
        (fun h => lt_irrefl δ h.1) ⟨(ry, φy), ⟨hry_Ioo, ⟨hgt, hφy_mem.2⟩⟩, hgy_polar⟩⟩
  obtain ⟨a, b, hab, hconst⟩ := hex_arc
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    hf_diff.congr (fun z hz => hF_ball z hz)
  have hF0_eq : F 0 = p := no_constant_boundary_arc hF_cont hF_diff hab hconst
  rw [hF_ball 0 (Metric.mem_ball_self zero_lt_one)] at hF0_eq
  exact hWsubΓc hf0_W (hF0_eq ▸ hpΓ)

private lemma loop_to_circle_map {L : ℝ → ℂ} (hL_cont : ContinuousOn L (Icc 0 1))
    (hL_end : L 1 = L 0) :
    ∃ Lc : Circle → ℂ, Continuous Lc ∧ ∀ t ∈ Icc (0 : ℝ) 1, Lc (Circle.exp (2 * Real.pi * t)) = L t := by
  let param : Circle → ℝ := fun s =>
    let a := Complex.arg (s : ℂ)
    if 0 ≤ a then a / (2 * Real.pi) else (a + 2 * Real.pi) / (2 * Real.pi)
  have hparam_mem : ∀ s : Circle, param s ∈ Ico (0 : ℝ) 1 := fun s => by
    dsimp only [param]; split_ifs with h
    · exact ⟨div_nonneg h (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith [Complex.arg_le_pi (s : ℂ), Real.pi_pos])⟩
    · exact ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg (s : ℂ), Real.pi_pos]) (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith [not_le.mp h])⟩
  have hparam_exp : ∀ s : Circle, Circle.exp (2 * Real.pi * param s) = s := fun s => by
    dsimp only [param]; split_ifs with h
    · rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]; exact Circle.exp_arg s
    · rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Circle.exp_add,
        Circle.exp_arg, Circle.exp_two_pi, mul_one]
  have hparam_surj : ∀ t ∈ Ico (0 : ℝ) 1, param (Circle.exp (2 * Real.pi * t)) = t := by
    intro t ht
    set s : Circle := Circle.exp (2 * Real.pi * t)
    have hexp : Circle.exp (2 * Real.pi * param s) = Circle.exp (2 * Real.pi * t) := hparam_exp s
    have hce : Complex.exp ((2 * Real.pi * param s : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
      simpa only [Circle.coe_exp] using congrArg Subtype.val hexp
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce
    have hI : ((2 * Real.pi * (param s - t) : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (2 * Real.pi) * Complex.I := by push_cast at hk ⊢; linear_combination hk
    have hsub : 2 * Real.pi * (param s - t) = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
    have hps := hparam_mem s
    have hlt : |param s - t| < 1 := by rw [abs_lt]; constructor <;> linarith [hps.1, hps.2, ht.1, ht.2]
    have hk_abs : |(k : ℝ)| < 1 := by
      have : param s - t = (k : ℝ) := by nlinarith [Real.pi_pos]
      rwa [← this]
    have hk0 : k = 0 := by
      rcases abs_lt.mp hk_abs with ⟨h1, h2⟩
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hsub
    nlinarith [Real.pi_pos]
  let Lc : Circle → ℂ := fun s => L (param s)
  have hmap_eq : ∀ t ∈ Icc (0 : ℝ) 1, Lc (Circle.exp (2 * Real.pi * t)) = L t := fun t ht => by
    rcases ht.2.eq_or_lt with rfl | hlt
    · have h1 : Circle.exp (2 * Real.pi * (1 : ℝ)) = 1 := by rw [mul_one, Circle.exp_two_pi]
      rw [h1]; dsimp only [Lc, param]
      have : Complex.arg ((1 : Circle) : ℂ) = 0 := by simp
      rw [this, if_pos le_rfl, zero_div, hL_end]
    · dsimp only [Lc]; rw [hparam_surj t ⟨ht.1, hlt⟩]
  have hLc_cont : Continuous Lc := by
    rw [continuous_iff_isClosed]
    intro S hS
    let q : Icc (0 : ℝ) 1 → Circle := fun t => Circle.exp (2 * Real.pi * t.1)
    have hq_cont : Continuous q := Circle.exp.continuous.comp (by fun_prop)
    have hq_surj : Function.Surjective q := fun s =>
      ⟨⟨param s, ⟨(hparam_mem s).1, (hparam_mem s).2.le⟩⟩, hparam_exp s⟩
    have hpre : q ⁻¹' (Lc ⁻¹' S) = (fun t : Icc (0 : ℝ) 1 => L t.1) ⁻¹' S := by
      ext ⟨t, ht⟩; simp only [mem_preimage]; rw [hmap_eq t ht]
    have hclosed_pre : IsClosed (q ⁻¹' (Lc ⁻¹' S)) := by
      rw [hpre]
      exact hS.preimage (continuousOn_iff_continuous_domRestrict.mp hL_cont)
    have himg_eq : q '' (q ⁻¹' (Lc ⁻¹' S)) = Lc ⁻¹' S := hq_surj.image_preimage _
    rw [← himg_eq]
    exact (hclosed_pre.isCompact.image hq_cont).isClosed
  exact ⟨Lc, hLc_cont, hmap_eq⟩

private lemma closed_disk_schoenflies {γ : Circle → ℂ} (hγ : Topology.IsEmbedding γ)
    {w₀ : ℂ} (hw₀ : w₀ ∉ range γ) (hWbdd : Bornology.IsBounded (connectedComponentIn (range γ)ᶜ w₀)) :
    let Γ := range γ
    let W := connectedComponentIn Γᶜ w₀
    ∃ Φ : Metric.closedBall (0 : ℂ) 1 ≃ₜ (W ∪ Γ : Set ℂ),
      (∀ z : Metric.sphere (0 : ℂ) 1, (Φ ⟨(z : ℂ), sphere_subset_closedBall z.2⟩ : ℂ) ∈ Γ) ∧
      (∀ p ∈ Γ, ∃ z : Metric.sphere (0 : ℂ) 1, (Φ ⟨(z : ℂ), sphere_subset_closedBall z.2⟩ : ℂ) = p) ∧
      ((Φ ⟨0, Metric.mem_closedBall_self zero_le_one⟩ : ℂ) ∈ W) ∧
      ∃ m : ℕ, 1 ≤ m ∧
        HasWind (fun t =>
          (Φ ⟨Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I),
            Metric.mem_closedBall.mpr (by rw [dist_zero_right, Complex.norm_exp_ofReal_mul_I])⟩ : ℂ) -
          (Φ ⟨0, Metric.mem_closedBall_self zero_le_one⟩ : ℂ)) (m : ℤ) := by
  intro Γ W
  have hΓclosed : IsClosed Γ := (isCompact_range hγ.continuous).isClosed
  have hWopen : IsOpen W := hΓclosed.isOpen_compl.connectedComponentIn
  have hWconn : IsConnected W := isConnected_connectedComponentIn_iff.mpr hw₀
  have hWc_conn : IsConnected Wᶜ := compl_component_isConnected hγ hw₀
  have hWsubΓc : W ⊆ Γᶜ := connectedComponentIn_subset Γᶜ w₀
  obtain ⟨f, g, hf_diff, hg_diff, hf_maps, hg_maps, hgf, hfg⟩ :=
    exists_biholomorphism_ball hWopen hWconn hWbdd hWc_conn
  obtain ⟨F, hF_cont, hF_ball, hF_sphere_Γ, hF_sphere_surj⟩ :=
    caratheodory_continuous_extension hγ hw₀ hWbdd hf_diff hg_diff hf_maps hg_maps hgf hfg
  have hF_sph_inj : Set.InjOn F (Metric.sphere (0 : ℂ) 1) :=
    caratheodory_boundary_inj hγ hf_diff hf_maps hg_maps hgf hfg hF_cont hF_ball hF_sphere_Γ
  have hF_cb_maps : Set.MapsTo F (Metric.closedBall (0 : ℂ) 1) (W ∪ Γ) := fun z hz => by
    by_cases hzb : z ∈ Metric.ball (0 : ℂ) 1
    · rw [hF_ball z hzb]; exact Or.inl (hf_maps hzb)
    · have hzs : z ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball, not_lt] at hzb
        exact le_antisymm hz hzb
      exact Or.inr (hF_sphere_Γ z hzs)
  have hF_cb_inj : Set.InjOn F (Metric.closedBall (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_cases h1 : z₁ ∈ Metric.ball (0 : ℂ) 1 <;> by_cases h2 : z₂ ∈ Metric.ball (0 : ℂ) 1
    · rw [hF_ball z₁ h1, hF_ball z₂ h2] at heq
      rw [← hgf z₁ h1, ← hgf z₂ h2, heq]
    · exfalso
      have h2s : z₂ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hz₂; rw [Metric.mem_ball, not_lt] at h2
        exact le_antisymm hz₂ h2
      rw [hF_ball z₁ h1] at heq
      exact hWsubΓc (hf_maps h1) (heq ▸ hF_sphere_Γ z₂ h2s)
    · exfalso
      have h1s : z₁ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hz₁; rw [Metric.mem_ball, not_lt] at h1
        exact le_antisymm hz₁ h1
      rw [hF_ball z₂ h2] at heq
      exact hWsubΓc (hf_maps h2) (heq.symm ▸ hF_sphere_Γ z₁ h1s)
    · have h1s : z₁ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hz₁; rw [Metric.mem_ball, not_lt] at h1
        exact le_antisymm hz₁ h1
      have h2s : z₂ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hz₂; rw [Metric.mem_ball, not_lt] at h2
        exact le_antisymm hz₂ h2
      exact hF_sph_inj h1s h2s heq
  have hF_cb_surj : Set.SurjOn F (Metric.closedBall (0 : ℂ) 1) (W ∪ Γ) := by
    rintro w (hw | hp)
    · exact ⟨g w, Metric.ball_subset_closedBall (hg_maps hw), by rw [hF_ball _ (hg_maps hw), hfg w hw]⟩
    · change w ∈ range γ at hp
      rw [← hF_sphere_surj] at hp
      obtain ⟨ζ, hζ, rfl⟩ := hp
      exact ⟨ζ, Metric.sphere_subset_closedBall hζ, rfl⟩
  let eF : Metric.closedBall (0 : ℂ) 1 ≃ (W ∪ Γ : Set ℂ) :=
    Equiv.ofBijective (fun z => ⟨F z.1, hF_cb_maps z.2⟩)
      ⟨fun z₁ z₂ h => Subtype.ext (hF_cb_inj z₁.2 z₂.2 (congrArg Subtype.val h)),
       fun w => by
        obtain ⟨z, hz, hFz⟩ := hF_cb_surj w.2
        exact ⟨⟨z, hz⟩, Subtype.ext hFz⟩⟩
  have heF_cont : Continuous eF :=
    (continuousOn_iff_continuous_domRestrict.mp hF_cont).subtype_mk (fun z => hF_cb_maps z.2)
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let Φ : Metric.closedBall (0 : ℂ) 1 ≃ₜ (W ∪ Γ : Set ℂ) :=
    Continuous.homeoOfEquivCompactToT2 (f := eF) heF_cont
  have hΦ_val : ∀ z : Metric.closedBall (0 : ℂ) 1, (Φ z : ℂ) = F z.1 := fun _ => rfl
  -- Winding number of F|_{S^1} around F 0 = f 0 is m ≥ 1!
  have hnot_const : ¬ ∀ᶠ z in nhds (0 : ℂ), f z = f 0 := by
    intro hev
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set r : ℝ := min (ρ / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
    have hr_ball : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact (min_le_right _ _).trans_lt (by norm_num)
    have heq : f ((r : ℝ) : ℂ) = f 0 := hball (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      linarith [min_le_left (ρ / 2) (1 / 2)])
    have h0 : ((r : ℝ) : ℂ) = 0 := by
      rw [← hgf _ hr_ball, ← hgf 0 (Metric.mem_ball_self zero_lt_one), heq]
    have : r = 0 := Complex.ofReal_eq_zero.mp h0
    linarith
  obtain ⟨m, hm1, _, r₀, hr₀, hwind_small⟩ :=
    hasWind_analytic_zero Metric.isOpen_ball hf_diff (Metric.mem_ball_self zero_lt_one) hnot_const
  set r : ℝ := min r₀ (1 / 2)
  have hr_pos : 0 < r := lt_min hr₀ (by norm_num)
  have hwind_r := (hwind_small r hr_pos (min_le_left _ _)).2.2
  have hwind_1 : HasWind (fun t => F (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) - F 0) (m : ℤ) := by
    let H : ℝ × ℝ → ℂ := fun p =>
      F ((((1 - p.1) * r + p.1 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * p.2 : ℝ) * Complex.I)) - F 0
    have hrad_mem : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * r + s ∈ Ioc (0 : ℝ) 1 := fun s hs => by
      have hr1 : r ≤ 1 := (min_le_right r₀ (1 / 2)).trans (by norm_num)
      exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have harg_cb : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (((1 - p.1) * r + p.1 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * p.2 : ℝ) * Complex.I) ∈
          Metric.closedBall (0 : ℂ) 1 := fun p hp => by
      have hrad := hrad_mem p.1 hp.1
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hrad.1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrad.2
    have hHc : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) :=
      (hF_cont.comp (by fun_prop) harg_cb).sub continuousOn_const
    have hHne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) ≠ 0 := fun s hs t ht h0 => by
      have hrad := hrad_mem s hs
      have harg_ne0 : (((1 - s) * r + s : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hrad.1.ne') (Complex.exp_ne_zero _)
      exact harg_ne0 (hF_cb_inj (harg_cb (s, t) ⟨hs, ht⟩) (Metric.mem_closedBall_self zero_le_one)
        (sub_eq_zero.mp h0))
    have hHloop : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1) = H (s, 0) := fun s _ => by
      dsimp only [H]
      have h1 : Complex.exp ((2 * Real.pi * (1 : ℝ) : ℝ) * Complex.I) = 1 := by
        simp [Complex.exp_two_pi_mul_I]
      have h0 : Complex.exp ((2 * Real.pi * (0 : ℝ) : ℝ) * Complex.I) = 1 := by simp
      rw [h1, h0]
    have h0 : HasWind (fun t => H (0, t)) (m : ℤ) := by
      have heq : (fun t : ℝ => H (0, t)) =
          fun t => f (0 + (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) - f 0 := by
        ext t; dsimp only [H]
        have hlt1 : r < 1 := (min_le_right r₀ (1 / 2)).trans_lt (by norm_num)
        have hmb : (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr_pos, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hlt1
        simp only [sub_zero, one_mul, add_zero, zero_add]
        rw [hF_ball _ hmb, hF_ball 0 (Metric.mem_ball_self zero_lt_one)]
      rw [heq]; exact hwind_r
    have h1 := hasWind_homotopy hHc hHne hHloop h0
    simpa [H] using h1
  refine ⟨Φ, fun z => hF_sphere_Γ z.1 z.2, fun p hp => ?_, ?_, m, hm1, hwind_1⟩
  · change p ∈ range γ at hp
    rw [← hF_sphere_surj] at hp
    obtain ⟨ζ, hζ, rfl⟩ := hp
    exact ⟨⟨ζ, hζ⟩, rfl⟩
  · rw [hΦ_val, hF_ball 0 (Metric.mem_ball_self zero_lt_one)]
    exact hf_maps (Metric.mem_ball_self zero_lt_one)

private lemma jordan_interior_unique {γ : Circle → ℂ} (hγ : Topology.IsEmbedding γ)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∉ range γ) (hw₂ : w₂ ∉ range γ)
    (hW₁_bdd : Bornology.IsBounded (connectedComponentIn (range γ)ᶜ w₁))
    (hW₂_bdd : Bornology.IsBounded (connectedComponentIn (range γ)ᶜ w₂)) :
    connectedComponentIn (range γ)ᶜ w₁ = connectedComponentIn (range γ)ᶜ w₂ := by
  classical
  let Γ : Set ℂ := range γ
  let W₁ : Set ℂ := connectedComponentIn Γᶜ w₁
  let W₂ : Set ℂ := connectedComponentIn Γᶜ w₂
  by_contra hne
  have hdisj : Disjoint W₁ W₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hne ((connectedComponentIn_eq hx1).trans (connectedComponentIn_eq hx2).symm)
  obtain ⟨Φ₁, hΦ₁_Γ, hΦ₁_surj, _, _⟩ := closed_disk_schoenflies hγ hw₁ hW₁_bdd
  obtain ⟨Φ₂, hΦ₂_Γ, _, hΦ₂_0W, m, hm1, hwind₂⟩ := closed_disk_schoenflies hγ hw₂ hW₂_bdd
  set z₂ : ℂ := (Φ₂ ⟨0, Metric.mem_closedBall_self zero_le_one⟩ : ℂ)
  have hz₂_not : z₂ ∉ W₁ ∪ Γ := by
    rintro (hW1 | hΓ)
    · exact Set.disjoint_left.mp hdisj hW1 hΦ₂_0W
    · exact connectedComponentIn_subset Γᶜ w₂ hΦ₂_0W hΓ
  -- Φ₁(z) - z₂ is nonvanishing on closedBall 0 1, so HasWind (Φ₁(e^{2πit}) - z₂) 0!
  let h₁ : ℂ → ℂ := fun z =>
    if hz : z ∈ Metric.closedBall (0 : ℂ) 1 then (Φ₁ ⟨z, hz⟩ : ℂ) - z₂ else 1
  have hh₁_cont : ContinuousOn h₁ (Metric.closedBall 0 1) := by
    have hc : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (Φ₁ z : ℂ) - z₂ :=
      (continuous_subtype_val.comp Φ₁.continuous).sub continuous_const
    rw [continuousOn_iff_continuous_domRestrict]
    refine hc.congr fun z => ?_
    change (Φ₁ z : ℂ) - z₂ = h₁ z.1
    dsimp only [h₁]; rw [dif_pos z.2]
  have hh₁_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, h₁ z ≠ 0 := fun z hz h0 => by
    dsimp only [h₁] at h0; rw [dif_pos hz] at h0
    exact hz₂_not (sub_eq_zero.mp h0 ▸ (Φ₁ ⟨z, hz⟩).2)
  have hwind₁ := hasWind_of_nonvanishing_closedBall zero_lt_one hh₁_cont hh₁_ne
  obtain ⟨L, hL_cont, hL_exp, hL_end⟩ := hwind₁
  have hL_end' : L 1 = L 0 := sub_eq_zero.mp (by simpa using hL_end)
  obtain ⟨Lc, hLc_cont, hLc_eq⟩ := loop_to_circle_map hL_cont hL_end'
  have hLc_exp : ∀ s : Circle, Complex.exp (Lc s) =
      (Φ₁ ⟨(s : ℂ), Metric.sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe s))⟩ : ℂ) - z₂ := by
    intro s
    obtain ⟨θ, hθ⟩ := circle_exp_surj s
    set a := Complex.arg (s : ℂ)
    set t : ℝ := if 0 ≤ a then a / (2 * Real.pi) else (a + 2 * Real.pi) / (2 * Real.pi)
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := by
      dsimp only [t]; split_ifs with h
      · exact ⟨div_nonneg h (by positivity),
          (div_le_one (by positivity)).mpr (by linarith [Complex.arg_le_pi (s : ℂ), Real.pi_pos])⟩
      · exact ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg (s : ℂ), Real.pi_pos]) (by positivity),
          (div_le_one (by positivity)).mpr (by linarith [not_le.mp h])⟩
    have hst : Circle.exp (2 * Real.pi * t) = s := by
      dsimp only [t]; split_ifs with h
      · rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]; exact Circle.exp_arg s
      · rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Circle.exp_add,
          Circle.exp_arg, Circle.exp_two_pi, mul_one]
    rw [← hst, hLc_eq t ht_Icc, hL_exp t ht_Icc]
    have hcb : (0 : ℂ) + ((1 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, zero_add, Complex.ofReal_one, one_mul,
        Complex.norm_exp_ofReal_mul_I]
    dsimp only [h₁]; rw [dif_pos hcb]
    congr 2; apply Subtype.ext; simp [Circle.coe_exp]
  -- Pull Lc back along Circle → Circle given by s ↦ Φ₁⁻¹(Φ₂(s)) to get HasWind (Φ₂|_{S^1} - z₂) 0!
  let pull : Circle → Circle := fun s =>
    let p : ℂ := (Φ₂ ⟨(s : ℂ), Metric.sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe s))⟩ : ℂ)
    let hp : p ∈ W₁ ∪ Γ := Or.inr (hΦ₂_Γ ⟨(s : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe s)⟩)
    let z : Metric.closedBall (0 : ℂ) 1 := Φ₁.symm ⟨p, hp⟩
    ⟨(z : ℂ), by
      obtain ⟨ζ, hζ⟩ := hΦ₁_surj p (hΦ₂_Γ ⟨(s : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe s)⟩)
      have hz_eq : z = ⟨(ζ : ℂ), Metric.sphere_subset_closedBall ζ.2⟩ := by
        dsimp only [z]
        rw [Homeomorph.symm_apply_eq]
        exact Subtype.ext hζ.symm
      rw [hz_eq]; exact ζ.2⟩
  have hpull_cont : Continuous pull := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp (Φ₁.symm.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp (Φ₂.continuous.comp
        (continuous_subtype_val.subtype_mk _))) _))
  have hpull_Φ₁ : ∀ s : Circle,
      (Φ₁ ⟨(pull s : ℂ), Metric.sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe (pull s)))⟩ : ℂ) =
      (Φ₂ ⟨(s : ℂ), Metric.sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe s))⟩ : ℂ) := by
    intro s
    have h1 := Φ₁.apply_symm_apply
      ⟨(Φ₂ ⟨(s : ℂ), Metric.sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe s))⟩ : ℂ),
       Or.inr (hΦ₂_Γ ⟨(s : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe s)⟩)⟩
    exact congrArg Subtype.val h1
  have hwind₂_zero : HasWind (fun t =>
      (Φ₂ ⟨Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I),
        Metric.mem_closedBall.mpr (by rw [dist_zero_right, Complex.norm_exp_ofReal_mul_I])⟩ : ℂ) - z₂) 0 := by
    refine ⟨fun t => Lc (pull (Circle.exp (2 * Real.pi * t))), ?_, ?_, ?_⟩
    · exact (hLc_cont.comp (hpull_cont.comp (Circle.exp.continuous.comp (by fun_prop)))).continuousOn
    · intro t _
      rw [hLc_exp, hpull_Φ₁]
      congr 2
    · simp only [mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero, sub_self, Int.cast_zero, zero_mul]
  have hm0 : (m : ℤ) = 0 := hasWind_unique hwind₂ hwind₂_zero
  omega

private lemma toC_image_connectedComponentIn (K : Set Plane) (x : Plane) :
    toC '' connectedComponentIn Kᶜ x = connectedComponentIn (toC '' K)ᶜ (toC x) := by
  have hcompl : toC '' Kᶜ = (toC '' K)ᶜ := toC.toEquiv.image_compl K
  by_cases hx : x ∈ Kᶜ
  · apply Subset.antisymm
    · have hpre := (isPreconnected_connectedComponentIn (F := Kᶜ) (x := x)).image toC toC.continuous.continuousOn
      have hmem : toC x ∈ toC '' connectedComponentIn Kᶜ x := mem_image_of_mem toC (mem_connectedComponentIn hx)
      have hsub : toC '' connectedComponentIn Kᶜ x ⊆ (toC '' K)ᶜ := by
        rw [← hcompl]; exact image_mono (connectedComponentIn_subset Kᶜ x)
      exact hpre.subset_connectedComponentIn hmem hsub
    · have hpre := (isPreconnected_connectedComponentIn (F := (toC '' K)ᶜ) (x := toC x)).image
        toC.symm toC.symm.continuous.continuousOn
      have hmem : x ∈ toC.symm '' connectedComponentIn (toC '' K)ᶜ (toC x) :=
        ⟨toC x, mem_connectedComponentIn (by rw [← hcompl]; exact mem_image_of_mem toC hx),
          toC.symm_apply_apply x⟩
      have hsub : toC.symm '' connectedComponentIn (toC '' K)ᶜ (toC x) ⊆ Kᶜ := by
        rintro p ⟨z, hz, rfl⟩
        have hz' : z ∈ toC '' Kᶜ := by rw [hcompl]; exact connectedComponentIn_subset _ _ hz
        obtain ⟨q, hq, rfl⟩ := hz'
        rwa [toC.symm_apply_apply]
      have h1 := hpre.subset_connectedComponentIn hmem hsub
      intro z hz
      exact ⟨toC.symm z, h1 (mem_image_of_mem toC.symm hz), toC.apply_symm_apply z⟩
  · have h1 : connectedComponentIn Kᶜ x = ∅ := by unfold connectedComponentIn; rw [dif_neg hx]
    have h2 : connectedComponentIn (toC '' K)ᶜ (toC x) = ∅ := by
      unfold connectedComponentIn
      rw [dif_neg (fun h => hx (by
        rw [← hcompl] at h; obtain ⟨q, hq, hqe⟩ := h; exact (toC.injective hqe) ▸ hq))]
    rw [h1, h2, image_empty]

private lemma toC_isBounded_iff (S : Set Plane) :
    Bornology.IsBounded S ↔ Bornology.IsBounded (toC '' S) := by
  constructor
  · intro hS
    obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : Plane)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨R, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_toC]
    exact mem_closedBall_zero_iff.mp (hR hp)
  · intro hS
    obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : ℂ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : Plane)]
    refine ⟨R, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← norm_toC]
    exact mem_closedBall_zero_iff.mp (hR (mem_image_of_mem toC hp))

private lemma jordan_closed_disk_homeo {K : Set Plane} (eK : Metric.sphere (0 : Plane) 1 ≃ₜ K) :
    ∃ (Φ : Metric.closedBall (0 : ℂ) 1 ≃ₜ Lset K) (φ : Metric.sphere (0 : ℂ) 1 ≃ₜ K),
      ∀ s : Metric.sphere (0 : ℂ) 1, (Φ ⟨(s : ℂ), Metric.sphere_subset_closedBall s.2⟩ : Plane) = (φ s : Plane) := by
  let Γ : Set ℂ := toC '' K
  let γ : Circle → ℂ := fun s =>
    toC (eK ⟨toC.symm (s : ℂ), by
      rw [mem_sphere_zero_iff_norm, ← norm_toC, toC.apply_symm_apply]; exact Circle.norm_coe s⟩).1
  have hγ_cont : Continuous γ :=
    toC.continuous.comp (continuous_subtype_val.comp (eK.continuous.comp
      ((toC.symm.continuous.comp continuous_subtype_val).subtype_mk _)))
  have hγ_inj : Function.Injective γ := fun s₁ s₂ heq => by
    have h1 := Subtype.ext (toC.injective heq)
    have h2 := congrArg Subtype.val (eK.injective h1)
    exact Subtype.ext (toC.symm.injective h2)
  have hγ : Topology.IsEmbedding γ := (hγ_cont.isClosedEmbedding hγ_inj).isEmbedding
  have hγ_range : range γ = Γ := by
    ext z; constructor
    · rintro ⟨s, rfl⟩; exact mem_image_of_mem toC (eK _).2
    · rintro ⟨p, hp, rfl⟩
      set q : Metric.sphere (0 : Plane) 1 := eK.symm ⟨p, hp⟩
      set s : Circle := ⟨toC q.1, by
        change toC q.1 ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_toC]; exact mem_sphere_zero_iff_norm.mp q.2⟩
      refine ⟨s, ?_⟩
      dsimp only [γ]
      have hqs : (⟨toC.symm (s : ℂ), by
          rw [mem_sphere_zero_iff_norm, ← norm_toC, toC.apply_symm_apply]; exact Circle.norm_coe s⟩ :
          Metric.sphere (0 : Plane) 1) = q := Subtype.ext (toC.symm_apply_apply q.1)
      rw [hqs]
      exact congrArg (fun x : K => toC x.1) (eK.apply_symm_apply ⟨p, hp⟩)
  obtain ⟨w₀, hw₀, hWbdd⟩ := jordan_interior_nonempty hγ
  let W : Set ℂ := connectedComponentIn (range γ)ᶜ w₀
  have hL_image : toC '' Lset K = W ∪ range γ := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with hxK | ⟨hxnotK, hxbdd⟩
      · exact Or.inr (hγ_range.symm ▸ mem_image_of_mem toC hxK)
      · left
        have hzx_not : toC x ∉ range γ := by
          rw [hγ_range]; rintro ⟨q, hq, hqe⟩; exact hxnotK ((toC.injective hqe) ▸ hq)
        have hzbdd : Bornology.IsBounded (connectedComponentIn (range γ)ᶜ (toC x)) := by
          rw [hγ_range, ← toC_image_connectedComponentIn]
          exact (toC_isBounded_iff _).mp hxbdd
        have heq := jordan_interior_unique hγ hzx_not hw₀ hzbdd hWbdd
        change toC x ∈ connectedComponentIn (range γ)ᶜ w₀
        rw [← heq]
        exact mem_connectedComponentIn hzx_not
    · rintro (hzW | hzΓ)
      · refine ⟨toC.symm z, Or.inr ⟨?_, ?_⟩, toC.apply_symm_apply z⟩
        · intro hmem
          have : z ∈ range γ := hγ_range.symm ▸ ⟨toC.symm z, hmem, toC.apply_symm_apply z⟩
          exact connectedComponentIn_subset (range γ)ᶜ w₀ hzW this
        · rw [toC_isBounded_iff, toC_image_connectedComponentIn, toC.apply_symm_apply]
          change Bornology.IsBounded (connectedComponentIn Γᶜ z)
          rw [← hγ_range]
          have heq : connectedComponentIn (range γ)ᶜ z = W := (connectedComponentIn_eq hzW).symm
          rw [heq]; exact hWbdd
      · rw [hγ_range] at hzΓ
        obtain ⟨x, hxK, rfl⟩ := hzΓ
        exact ⟨x, Or.inl hxK, rfl⟩
  obtain ⟨Ψ, hΨ_Γ, hΨ_surj, _, _⟩ := closed_disk_schoenflies hγ hw₀ hWbdd
  have heL_mem : ∀ z : (W ∪ range γ : Set ℂ), toC.symm z.1 ∈ Lset K := fun z => by
    have hz : z.1 ∈ toC '' Lset K := hL_image.symm ▸ z.2
    obtain ⟨x, hx, hxz⟩ := hz
    simpa [← hxz] using hx
  let eL : (W ∪ range γ : Set ℂ) ≃ₜ Lset K :=
    { toFun := fun z => ⟨toC.symm z.1, heL_mem z⟩
      invFun := fun x => ⟨toC x.1, hL_image ▸ mem_image_of_mem toC x.2⟩
      left_inv := fun z => Subtype.ext (toC.apply_symm_apply z.1)
      right_inv := fun x => Subtype.ext (toC.symm_apply_apply x.1)
      continuous_toFun := (toC.symm.continuous.comp continuous_subtype_val).subtype_mk heL_mem
      continuous_invFun := (toC.continuous.comp continuous_subtype_val).subtype_mk
        (fun x => hL_image ▸ mem_image_of_mem toC x.2) }
  let Φ : Metric.closedBall (0 : ℂ) 1 ≃ₜ Lset K := Ψ.trans eL
  have hΦ_sph_mem : ∀ s : Metric.sphere (0 : ℂ) 1,
      (Φ ⟨(s : ℂ), Metric.sphere_subset_closedBall s.2⟩ : Plane) ∈ K := fun s => by
    have h1 : (Ψ ⟨(s : ℂ), Metric.sphere_subset_closedBall s.2⟩ : ℂ) ∈ Γ := hγ_range ▸ hΨ_Γ s
    obtain ⟨x, hxK, hx⟩ := h1
    change toC.symm (Ψ ⟨(s : ℂ), Metric.sphere_subset_closedBall s.2⟩ : ℂ) ∈ K
    rw [← hx, toC.symm_apply_apply]; exact hxK
  let eφ : Metric.sphere (0 : ℂ) 1 ≃ K :=
    Equiv.ofBijective (fun s => ⟨(Φ ⟨(s : ℂ), Metric.sphere_subset_closedBall s.2⟩ : Plane), hΦ_sph_mem s⟩)
      ⟨fun s₁ s₂ heq => by
        have hval : (Φ ⟨(s₁ : ℂ), Metric.sphere_subset_closedBall s₁.2⟩ : Plane) =
            (Φ ⟨(s₂ : ℂ), Metric.sphere_subset_closedBall s₂.2⟩ : Plane) :=
          congrArg (fun x : K => x.1) heq
        have h1 := Φ.injective (Subtype.ext hval)
        exact Subtype.ext (congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => z.1) h1),
       fun x => by
        have hxΓ : toC x.1 ∈ range γ := hγ_range.symm ▸ mem_image_of_mem toC x.2
        obtain ⟨s, hs⟩ := hΨ_surj (toC x.1) hxΓ
        refine ⟨s, Subtype.ext ?_⟩
        change toC.symm (Ψ ⟨(s : ℂ), Metric.sphere_subset_closedBall s.2⟩ : ℂ) = x.1
        rw [hs, toC.symm_apply_apply]⟩
  have heφ_cont : Continuous eφ :=
    (continuous_subtype_val.comp (Φ.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have : CompactSpace (Metric.sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let φ : Metric.sphere (0 : ℂ) 1 ≃ₜ K := Continuous.homeoOfEquivCompactToT2 (f := eφ) heφ_cont
  exact ⟨Φ, φ, fun _ => rfl⟩

end OMA.MO510489H1

theorem OMA.solution : OMA.R_mo_510489_R1_H1_R1.H1 := by
  intro C D ⟨eC⟩ ⟨eD⟩ e
  obtain ⟨ΦC, φC, hΦC⟩ := OMA.MO510489H1.jordan_closed_disk_homeo eC
  obtain ⟨ΦD, φD, hΦD⟩ := OMA.MO510489H1.jordan_closed_disk_homeo eD
  let h : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : ℂ) 1 := (φC.trans e).trans φD.symm
  let F : OMA.MO510489H1.Lset C ≃ₜ OMA.MO510489H1.Lset D :=
    (ΦC.symm.trans (OMA.MO510489H1.radialExtend h)).trans ΦD
  refine ⟨F, fun x => ?_⟩
  set s : Metric.sphere (0 : ℂ) 1 := φC.symm x
  have hΦC_s : ΦC ⟨(s : ℂ), Metric.sphere_subset_closedBall s.2⟩ = ⟨x.1, Or.inl x.2⟩ := by
    apply Subtype.ext
    rw [hΦC s]
    exact congrArg Subtype.val (φC.apply_symm_apply x)
  have hsymm : ΦC.symm ⟨x.1, Or.inl x.2⟩ = ⟨(s : ℂ), Metric.sphere_subset_closedBall s.2⟩ := by
    rw [Homeomorph.symm_apply_eq]; exact hΦC_s.symm
  have hrad : OMA.MO510489H1.radialExtend h ⟨(s : ℂ), Metric.sphere_subset_closedBall s.2⟩ =
      ⟨(h s : ℂ), Metric.sphere_subset_closedBall (h s).2⟩ :=
    Subtype.ext (OMA.MO510489H1.radialExtend_on_sphere h s)
  change (ΦD (OMA.MO510489H1.radialExtend h (ΦC.symm ⟨x.1, Or.inl x.2⟩)) : OMA.S_mo_510489.Plane) = (e x : OMA.S_mo_510489.Plane)
  rw [hsymm, hrad, hΦD (h s)]
  dsimp only [h, Homeomorph.trans_apply]
  rw [φD.apply_symm_apply, φC.apply_symm_apply]
