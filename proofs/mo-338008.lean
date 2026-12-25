import OMAStatements.S_mo_338008
import Mathlib

namespace OMA.P_mo_338008

open OMA.S_mo_338008

private lemma exists_unique_scale (r₁ r₂ : ℝ) (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) (hpos : 0 < r₁ + r₂) :
    ∃! t : ℝ, 0 < t ∧ t ^ 4 * r₁ + t ^ 6 * r₂ = 1 := by
  let g : ℝ → ℝ := fun t => t ^ 4 * r₁ + t ^ 6 * r₂
  have hcont : Continuous g := by fun_prop
  have hmono : ∀ s t : ℝ, 0 < s → s < t → g s < g t := by
    intro s t hs hst
    have h4 : s ^ 4 < t ^ 4 := pow_lt_pow_left₀ hst hs.le (by norm_num)
    have h6 : s ^ 6 < t ^ 6 := pow_lt_pow_left₀ hst hs.le (by norm_num)
    dsimp only [g]
    rcases eq_or_lt_of_le h1 with rfl | hr1
    · have hr2 : 0 < r₂ := by linarith
      nlinarith
    · nlinarith
  have hg0 : g 0 = 0 := by simp [g]
  let M : ℝ := max 1 (1 / (r₁ + r₂) + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  have hM4 : M ≤ M ^ 4 := by nlinarith [sq_nonneg M, sq_nonneg (M - 1)]
  have hM6 : M ≤ M ^ 6 := le_trans hM4 (pow_le_pow_right₀ hM1 (by norm_num))
  have hgM : 1 ≤ g M := by
    have : M * (r₁ + r₂) ≤ g M := by dsimp only [g]; nlinarith
    have h2' : 1 / (r₁ + r₂) < M := by
      have : 1 / (r₁ + r₂) + 1 ≤ M := le_max_right _ _
      linarith
    have h3 : 1 < M * (r₁ + r₂) := (div_lt_iff₀ hpos).mp h2'
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (g 0) (g M) := ⟨by linarith, hgM⟩
  obtain ⟨t, htIcc, hgt⟩ := intermediate_value_Icc hMpos.le hcont.continuousOn hmem
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le htIcc.1 with rfl | h
    · linarith
    · exact h
  refine ⟨t, ⟨htpos, hgt⟩, fun s ⟨hspos, hgs⟩ => ?_⟩
  rcases lt_trichotomy s t with hlt | heq | hgt'
  · linarith [hmono s t hspos hlt]
  · exact heq
  · linarith [hmono t s htpos hgt']

private lemma exists_unique_a : ∃! a : ℝ, 0 < a ∧ a ^ 4 + a ^ 6 = 1 := by
  simpa [mul_one] using exists_unique_scale 1 1 (by norm_num) (by norm_num) (by norm_num)

private lemma cone_retraction :
    (∀ (t : ℝ) (p : ℂ × ℂ), 0 < t → (wScale t p ∈ cuspSet ↔ p ∈ cuspSet)) ∧
    ∃ f : {p : ℂ × ℂ // p ∉ cuspSet} → {p : ℂ × ℂ // p ∈ sphere3 ∧ p ∉ cuspSet} × {t : ℝ // 0 < t},
      Function.Bijective f ∧ ∀ p, wScale (f p).2.1 (f p).1.1 = p.1 := by
  have hinv : ∀ (t : ℝ) (p : ℂ × ℂ), 0 < t → (wScale t p ∈ cuspSet ↔ p ∈ cuspSet) := by
    intro t p ht
    simp only [wScale, cuspSet, Set.mem_ofPred_eq]
    have ht6 : ((t : ℂ) ^ 6) ≠ 0 := pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr ht.ne')
    constructor
    · intro h
      have : (t : ℂ) ^ 6 * p.2 ^ 2 = (t : ℂ) ^ 6 * p.1 ^ 3 := by linear_combination h
      exact mul_left_cancel₀ ht6 this
    · intro h; linear_combination (t : ℂ) ^ 6 * h
  have hscale : ∀ p : ℂ × ℂ, p ∉ cuspSet →
      ∃! t : ℝ, 0 < t ∧ wScale t p ∈ sphere3 := by
    intro p hp
    have hne : 0 < ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      by_contra hle; push Not at hle
      have h1 : ‖p.1‖ = 0 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
      have h2 : ‖p.2‖ = 0 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
      apply hp; simp [cuspSet, norm_eq_zero.mp h1, norm_eq_zero.mp h2]
    have heq : ∀ t : ℝ, 0 < t →
        (wScale t p ∈ sphere3 ↔ t ^ 4 * ‖p.1‖ ^ 2 + t ^ 6 * ‖p.2‖ ^ 2 = 1) := by
      intro t ht
      simp only [wScale, sphere3, Set.mem_ofPred_eq, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
      constructor <;> intro h <;> linarith
    obtain ⟨t, ⟨ht, hval⟩, huniq⟩ := exists_unique_scale (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)
      (sq_nonneg _) (sq_nonneg _) hne
    exact ⟨t, ⟨ht, (heq t ht).mpr hval⟩, fun s ⟨hs, hs'⟩ => huniq s ⟨hs, (heq s hs).mp hs'⟩⟩
  choose sfun hspos hsval using fun p : {p : ℂ × ℂ // p ∉ cuspSet} =>
    (hscale p.1 p.2).exists
  have hsuniq : ∀ (p : {p : ℂ × ℂ // p ∉ cuspSet}) (t : ℝ),
      0 < t → wScale t p.1 ∈ sphere3 → t = sfun p :=
    fun p t ht hs => (hscale p.1 p.2).unique ⟨ht, hs⟩ ⟨hspos p, hsval p⟩
  have hwcomp : ∀ (a b : ℝ) (p : ℂ × ℂ), wScale a (wScale b p) = wScale (a * b) p := by
    intro a b p; apply Prod.ext <;> simp [wScale] <;> ring
  have hwone : ∀ p : ℂ × ℂ, wScale 1 p = p := by
    intro p; apply Prod.ext <;> simp [wScale]
  let f : {p : ℂ × ℂ // p ∉ cuspSet} →
      {p : ℂ × ℂ // p ∈ sphere3 ∧ p ∉ cuspSet} × {t : ℝ // 0 < t} :=
    fun p =>
      (⟨wScale (sfun p) p.1, hsval p, fun h => p.2 ((hinv (sfun p) p.1 (hspos p)).mp h)⟩,
       ⟨(sfun p)⁻¹, inv_pos.mpr (hspos p)⟩)
  refine ⟨hinv, f, ⟨?_, ?_⟩, fun p => ?_⟩
  · intro p q hpq
    have hq : (f p).1.1 = (f q).1.1 := congrArg (fun x => x.1.1) hpq
    have ht : (f p).2.1 = (f q).2.1 := congrArg (fun x => x.2.1) hpq
    have hp1 : wScale (f p).2.1 (f p).1.1 = p.1 := by
      dsimp only [f]; rw [hwcomp, inv_mul_cancel₀ (hspos p).ne', hwone]
    have hq1 : wScale (f q).2.1 (f q).1.1 = q.1 := by
      dsimp only [f]; rw [hwcomp, inv_mul_cancel₀ (hspos q).ne', hwone]
    exact Subtype.ext (by rw [← hp1, ← hq1, hq, ht])
  · rintro ⟨⟨q, hqs, hqnc⟩, ⟨t, ht⟩⟩
    let p : {p : ℂ × ℂ // p ∉ cuspSet} :=
      ⟨wScale t q, fun h => hqnc ((hinv t q ht).mp h)⟩
    refine ⟨p, ?_⟩
    have htin : wScale t⁻¹ p.1 = q := by
      dsimp only [p]; rw [hwcomp, inv_mul_cancel₀ ht.ne', hwone]
    have hs_eq : t⁻¹ = sfun p := hsuniq p t⁻¹ (inv_pos.mpr ht) (htin.symm ▸ hqs)
    apply Prod.ext
    · apply Subtype.ext; change wScale (sfun p) p.1 = q; rw [← hs_eq, htin]
    · apply Subtype.ext; change (sfun p)⁻¹ = t; rw [← hs_eq, inv_inv]
  · dsimp only [f]; rw [hwcomp, inv_mul_cancel₀ (hspos p).ne', hwone]

end OMA.P_mo_338008

open OMA.P_mo_338008 OMA.S_mo_338008 in
theorem OMA.solution : type_of% @OMA.S_mo_338008.main := by
  refine ⟨cone_retraction, ⟨exists_unique_a, ?_, ?_⟩, ⟨?_, ?_, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
  · intro a ha hsum
    dsimp only
    refine ⟨fun u => ?_, fun u v huv => ?_, fun p hp => ?_⟩
    · have hu : ‖u.1‖ = 1 := u.2
      refine ⟨by simp only [cuspSet, Set.mem_ofPred_eq]; ring, ?_⟩
      simp only [sphere3, Set.mem_ofPred_eq, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ha.le, hu, one_pow, mul_one]
      linarith
    · have h1 : (a : ℂ) ^ 2 * u.1 ^ 2 = (a : ℂ) ^ 2 * v.1 ^ 2 := congrArg Prod.fst huv
      have h2 : (a : ℂ) ^ 3 * u.1 ^ 3 = (a : ℂ) ^ 3 * v.1 ^ 3 := congrArg Prod.snd huv
      have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have hu2 : u.1 ^ 2 = v.1 ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 ha_c) h1
      have hu3 : u.1 ^ 3 = v.1 ^ 3 := mul_left_cancel₀ (pow_ne_zero 3 ha_c) h2
      have hu_ne : u.1 ≠ 0 := fun h => by have := u.2; simp [h] at this
      apply Subtype.ext
      have hmul : u.1 * v.1 ^ 2 = v.1 * v.1 ^ 2 := by
        calc u.1 * v.1 ^ 2 = u.1 * u.1 ^ 2 := by rw [← hu2]
          _ = u.1 ^ 3 := by ring
          _ = v.1 ^ 3 := hu3
          _ = v.1 * v.1 ^ 2 := by ring
      have hv_ne : v.1 ≠ 0 := fun h => by have := v.2; simp [h] at this
      exact mul_right_cancel₀ (pow_ne_zero 2 hv_ne) hmul
    · rcases hp with ⟨hcusp, hsph⟩
      simp only [cuspSet, Set.mem_ofPred_eq] at hcusp
      simp only [sphere3, Set.mem_ofPred_eq] at hsph
      have hnx : ‖p.1‖ ≠ 0 := by
        intro h0
        have hx0 : p.1 = 0 := norm_eq_zero.mp h0
        have hy0 : p.2 = 0 := sq_eq_zero_iff.mp (by rw [hcusp, hx0]; norm_num)
        simp [hx0, hy0] at hsph
      have hny2 : ‖p.2‖ ^ 2 = ‖p.1‖ ^ 3 := by
        have := congrArg norm hcusp; simpa [norm_pow] using this
      set s := Real.sqrt ‖p.1‖
      have hspos : 0 < s := Real.sqrt_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnx))
      have hssq : s ^ 2 = ‖p.1‖ := Real.sq_sqrt (norm_nonneg _)
      have hseq : s ^ 4 + s ^ 6 = 1 := by
        have h4 : s ^ 4 = ‖p.1‖ ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hssq]
        have h6 : s ^ 6 = ‖p.1‖ ^ 3 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hssq]
        linarith
      have hsa : s = a := exists_unique_a.unique ⟨hspos, hseq⟩ ⟨ha, hsum⟩
      have hnorm1 : ‖p.1‖ = a ^ 2 := by rw [← hssq, hsa]
      have hnorm2 : ‖p.2‖ = a ^ 3 := by
        have hsq : ‖p.2‖ ^ 2 = (a ^ 3) ^ 2 := by rw [hny2, hnorm1]; ring
        nlinarith [norm_nonneg p.2, pow_nonneg ha.le 3]
      have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have hx_ne : p.1 ≠ 0 := fun h => hnx (by simp [h])
      have hy_ne : p.2 ≠ 0 := fun h => by have := hnorm2; simp [h] at this; linarith [pow_pos ha 3]
      let u : ℂ := p.2 / ((a : ℂ) * p.1)
      have hun : ‖u‖ = 1 := by
        simp only [u, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
          hnorm1, hnorm2]
        field_simp [ha.ne']
      refine ⟨⟨u, hun⟩, Prod.ext ?_ ?_⟩
      · dsimp only [u]; field_simp [ha_c, hx_ne]; linear_combination hcusp
      · dsimp only [u]; field_simp [ha_c, hx_ne]; exact hcusp
  · intro p _
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext (sq_eq_zero_iff.mp (by linear_combination -h1 / 3))
        (by linear_combination h2 / 2)
    · rintro rfl; simp
  · refine ⟨by rw [sig1, Matrix.det_fin_two]; simp,
            by rw [sig2, Matrix.det_fin_two]; simp, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [sig1, sig2, Matrix.mul_apply, Fin.sum_univ_two]
    · dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [sig1, sig2, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_two])
  · intro G _ u v
    dsimp only
    constructor
    · intro h
      refine ⟨?_, by rw [sq]; group, by rw [sq]; group⟩
      calc (v⁻¹ * u) * (u⁻¹ * v ^ 2) * (v⁻¹ * u) = u := by rw [sq]; group
        _ = u⁻¹ * u ^ 2 := by rw [sq]; group
        _ = u⁻¹ * v ^ 3 := by rw [h]
        _ = (u⁻¹ * v ^ 2) * (v⁻¹ * u) * (u⁻¹ * v ^ 2) := by
            rw [show v ^ 2 = v * v from sq v, show v ^ 3 = v * v * v by rw [pow_succ, sq]]; group
    · rintro ⟨hbr, _, _⟩
      have hu' : (v⁻¹ * u) * (u⁻¹ * v ^ 2) * (v⁻¹ * u) = u := by rw [sq]; group
      have hsub : (u⁻¹ * v ^ 2) * (v⁻¹ * u) * (u⁻¹ * v ^ 2) = u⁻¹ * v ^ 3 := by
        rw [show v ^ 2 = v * v from sq v, show v ^ 3 = v * v * v by rw [pow_succ, sq]]; group
      have heq : u = u⁻¹ * v ^ 3 := calc
        u = (v⁻¹ * u) * (u⁻¹ * v ^ 2) * (v⁻¹ * u) := hu'.symm
        _ = (u⁻¹ * v ^ 2) * (v⁻¹ * u) * (u⁻¹ * v ^ 2) := hbr
        _ = u⁻¹ * v ^ 3 := hsub
      calc u ^ 2 = u * u := sq u
        _ = u * (u⁻¹ * v ^ 3) := by nth_rw 2 [heq]
        _ = v ^ 3 := by group
  · have hsq : omegaShape ^ 2 - omegaShape + 1 = 0 := by
      apply Complex.ext <;> simp [omegaShape, pow_two, Complex.mul_re, Complex.mul_im] <;>
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    have hprod : omegaShape * (1 - omegaShape) = 1 := by linear_combination -hsq
    have hnorm1 : ‖omegaShape‖ = 1 := by
      have hsqn : ‖omegaShape‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [omegaShape]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      nlinarith [norm_nonneg omegaShape]
    have hnorm2 : ‖1 - omegaShape‖ = 1 := by
      have h1 : ‖omegaShape‖ * ‖1 - omegaShape‖ = 1 := by
        rw [← norm_mul, hprod, norm_one]
      rw [hnorm1, one_mul] at h1; exact h1
    have hinv : (1 - omegaShape)⁻¹ = omegaShape :=
      inv_eq_of_mul_eq_one_left hprod
    have hcube : omegaShape ^ 3 = -1 := by
      linear_combination (omegaShape + 1) * hsq
    have hsix : omegaShape ^ 6 = 1 := by
      calc omegaShape ^ 6 = (omegaShape ^ 3) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hcube]
        _ = 1 := by norm_num
    refine ⟨hsq, hprod, hnorm1, hnorm2, ?_, hcube, hsix, ?_⟩
    · simp [omegaShape]
    · rw [hinv]
      calc omegaShape ^ 2 * omegaShape * omegaShape ^ 2 * omegaShape = omegaShape ^ 6 := by ring
        _ = 1 := hsix
