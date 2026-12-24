import OMAStatements.S_mo_226490
import Mathlib

namespace OMA.P_mo_226490

open OMA.S_mo_226490

private lemma rpow_inv_pow_complex {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    ((t ^ ((k : ℝ)⁻¹) : ℝ) : ℂ) ^ k = (t : ℂ) := by
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [inv_mul_cancel₀ hkR]

private lemma norm_sq_rpow_mul {t : ℝ} (ht : 0 < t) {k : ℕ} (z : ℂ) :
    ‖((t ^ ((k : ℝ)⁻¹) : ℝ) : ℂ) * z‖ ^ 2 = t ^ ((2 : ℝ) * (k : ℝ)⁻¹) * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg ht.le _), mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 2; push_cast; ring

private lemma rpow_strict_mono_pos {e : ℝ} (he : 0 < e) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    s ^ e < t ^ e :=
  Real.rpow_lt_rpow hs hst he

private lemma exists_unique_weighted_radius {n : ℕ} (e : Fin n → ℝ) (c : Fin n → ℝ)
    (he : ∀ i, 0 < e i) (hc : ∀ i, 0 ≤ c i) (hpos : ∃ i, 0 < c i)
    (d : ℝ) (ed : ℝ) (hd : 0 ≤ d) (hed : 0 < ed) :
    ∃! t : ℝ, 0 < t ∧ t ^ ed * d + ∑ i : Fin n, t ^ (e i) * c i = 1 := by
  let F : ℝ → ℝ := fun t => t ^ ed * d + ∑ i : Fin n, t ^ (e i) * c i
  have hF_mono : ∀ s t : ℝ, 0 ≤ s → s < t → F s < F t := by
    intro s t hs hst
    dsimp only [F]
    have h1 : s ^ ed * d ≤ t ^ ed * d :=
      mul_le_mul_of_nonneg_right (rpow_strict_mono_pos hed hs hst).le hd
    obtain ⟨i0, hi0⟩ := hpos
    have h2 : ∑ i : Fin n, s ^ (e i) * c i < ∑ i : Fin n, t ^ (e i) * c i :=
      Finset.sum_lt_sum
        (fun i _ => mul_le_mul_of_nonneg_right (rpow_strict_mono_pos (he i) hs hst).le (hc i))
        ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_right (rpow_strict_mono_pos (he i0) hs hst) hi0⟩
    linarith
  have hF_cont : Continuous F := by
    refine (Continuous.mul (Real.continuous_rpow_const hed.le) continuous_const).add ?_
    exact continuous_finset_sum _ fun i _ =>
      (Real.continuous_rpow_const (he i).le).mul continuous_const
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    simp [Real.zero_rpow hed.ne', fun i => Real.zero_rpow (he i).ne']
  obtain ⟨i0, hi0⟩ := hpos
  let M : ℝ := max 1 ((1 / c i0) ^ ((e i0)⁻¹))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hFM : 1 ≤ F M := by
    dsimp only [F]
    have h0 : 0 ≤ M ^ ed * d := mul_nonneg (Real.rpow_nonneg hM_pos.le _) hd
    have hterm : 1 ≤ M ^ (e i0) * c i0 := by
      have hge : (1 / c i0) ^ ((e i0)⁻¹) ≤ M := le_max_right _ _
      have hrp : 1 / c i0 ≤ M ^ (e i0) := by
        calc 1 / c i0 = ((1 / c i0) ^ ((e i0)⁻¹)) ^ (e i0) := by
              rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (he i0).ne', Real.rpow_one]
          _ ≤ M ^ (e i0) := Real.rpow_le_rpow (by positivity) hge (he i0).le
      calc (1 : ℝ) = (1 / c i0) * c i0 := by field_simp [hi0.ne']
        _ ≤ M ^ (e i0) * c i0 := mul_le_mul_of_nonneg_right hrp hi0.le
    have hsum : M ^ (e i0) * c i0 ≤ ∑ i : Fin n, M ^ (e i) * c i :=
      Finset.single_le_sum (fun i _ => mul_nonneg (Real.rpow_nonneg hM_pos.le _) (hc i))
        (Finset.mem_univ i0)
    linarith
  have hmem := intermediate_value_Icc hM_pos.le hF_cont.continuousOn ⟨by linarith [hF0], hFM⟩
  obtain ⟨t, ⟨ht0, _⟩, ht1⟩ := hmem
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h0 => by rw [← h0, hF0] at ht1; norm_num at ht1
  refine ⟨t, ⟨ht_pos, ht1⟩, fun s ⟨hs_pos, hs1⟩ => ?_⟩
  rcases lt_trichotomy s t with hlt | heq | hgt
  · have := hF_mono s t hs_pos.le hlt; linarith
  · exact heq
  · have := hF_mono t s ht_pos.le hgt; linarith

private lemma exists_nat_root_complex (c : ℂ) {k : ℕ} (hk : 0 < k) :
    ∃ z : ℂ, z ^ k = c := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc, hk.ne']⟩
  · refine ⟨Complex.exp (Complex.log c / (k : ℂ)), ?_⟩
    rw [← Complex.exp_nat_mul]
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [show (k : ℂ) * (Complex.log c / (k : ℂ)) = Complex.log c by field_simp [hkC],
      Complex.exp_log hc]

private lemma eq_mul_root_of_pow_eq {z1 z2 : ℂ} {k : ℕ} (hz2 : z2 ≠ 0) (h : z1 ^ k = z2 ^ k) :
    ∃ ζ : ℂ, ζ ^ k = 1 ∧ z1 = ζ * z2 := by
  refine ⟨z1 / z2, ?_, by field_simp [hz2]⟩
  rw [div_pow, h, div_self (pow_ne_zero k hz2)]

private lemma norm_eq_of_pow_eq {z1 z2 : ℂ} {k : ℕ} (hk : 0 < k) (h : z1 ^ k = z2 ^ k) :
    ‖z1‖ = ‖z2‖ := by
  have hn : ‖z1‖ ^ k = ‖z2‖ ^ k := by simpa only [norm_pow] using congrArg norm h
  have h1 : 0 ≤ ‖z1‖ := norm_nonneg _
  have h2 : 0 ≤ ‖z2‖ := norm_nonneg _
  rcases lt_trichotomy ‖z1‖ ‖z2‖ with hlt | heq | hgt
  · have := pow_lt_pow_left₀ hlt h1 hk.ne'; linarith
  · exact heq
  · have := pow_lt_pow_left₀ hgt h2 hk.ne'; linarith

end OMA.P_mo_226490

open OMA.S_mo_226490 OMA.P_mo_226490 in
/-- Solution to `OMA.S_mo_226490.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_226490.main := by
  have hgen : ∀ (n : ℕ) (a : Fin (n + 1) → ℕ), 1 ≤ n → (∀ i, 0 < a i) →
      (∀ z : Fin (n + 1) → ℂ, inLink a z → tail z ≠ 0 ∧ ∃! w : Fin n → ℂ, onUnitSphere w ∧ isWeightedProj a z w) ∧
      (∀ ζ : ℂ, ∀ z : Fin (n + 1) → ℂ, ∀ w : Fin n → ℂ, ζ ^ a 0 = 1 → ‖ζ‖ = 1 →
        (inLink a z → inLink a (deckAct ζ z)) ∧ (isWeightedProj a z w → isWeightedProj a (deckAct ζ z) w)) ∧
      (∀ w : Fin n → ℂ, onUnitSphere w →
        (∃ z : Fin (n + 1) → ℂ, inLink a z ∧ isWeightedProj a z w) ∧
        (brieskornZero (tailExp a) w → ∀ z1 z2 : Fin (n + 1) → ℂ,
          inLink a z1 → isWeightedProj a z1 w → inLink a z2 → isWeightedProj a z2 w → z1 = z2) ∧
        (¬brieskornZero (tailExp a) w → ∃ z0 : Fin (n + 1) → ℂ,
          inLink a z0 ∧ isWeightedProj a z0 w ∧ z0 0 ≠ 0 ∧
          ∀ z : Fin (n + 1) → ℂ, inLink a z → isWeightedProj a z w →
            ∃ ζ : ℂ, ζ ^ a 0 = 1 ∧ z = deckAct ζ z0)) ∧
      (∀ z : Fin (n + 1) → ℂ, onUnitSphere z →
        0 < contactForm z (fun i => Complex.I * ((a i : ℝ)⁻¹ : ℂ) * z i)) ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ z v : Fin (n + 1) → ℂ,
        contactForm (deckAct ζ z) (deckAct ζ v) = contactForm z v) := by
    intro n a _ ha
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 1. tail z ≠ 0 and unique weighted projection w ∈ S^{2n-1}
      intro z ⟨hbz, hs⟩
      have htail_ne : tail z ≠ 0 := by
        intro ht0
        have hsucc0 : ∀ i : Fin n, z i.succ = 0 := fun i => congrFun ht0 i
        unfold brieskornZero at hbz
        rw [Fin.sum_univ_succ] at hbz
        have hzsum : ∑ i : Fin n, z i.succ ^ a i.succ = 0 := Finset.sum_eq_zero fun i _ => by simp [hsucc0 i, zero_pow (ha i.succ).ne']
        rw [hzsum, add_zero] at hbz
        have hz0 : z 0 = 0 := eq_zero_of_pow_eq_zero hbz
        unfold onUnitSphere at hs
        rw [Fin.sum_univ_succ] at hs
        simp [hz0, hsucc0] at hs
      refine ⟨htail_ne, ?_⟩
      have hpos : ∃ i : Fin n, 0 < ‖z i.succ‖ ^ 2 := by
        by_contra hall; push Not at hall
        apply htail_ne; funext i
        have h0 : ‖z i.succ‖ ^ 2 = 0 := le_antisymm (hall i) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      obtain ⟨s, ⟨hs_pos, hs_eq⟩, hs_uniq⟩ := exists_unique_weighted_radius
        (fun i : Fin n => (2 : ℝ) * (a i.succ : ℝ)⁻¹)
        (fun i : Fin n => ‖z i.succ‖ ^ 2)
        (fun i => mul_pos two_pos (inv_pos.mpr (by exact_mod_cast ha i.succ)))
        (fun i => sq_nonneg _) hpos 0 1 (le_refl 0) zero_lt_one
      simp only [mul_zero, zero_add] at hs_eq
      let w : Fin n → ℂ := fun i => ((s ^ ((a i.succ : ℝ)⁻¹) : ℝ) : ℂ) * z i.succ
      have hw_sph : onUnitSphere w := by
        unfold onUnitSphere; dsimp only [w]
        simp_rw [norm_sq_rpow_mul hs_pos]
        exact hs_eq
      have hw_proj : isWeightedProj a z w := by
        refine ⟨s⁻¹, inv_pos.mpr hs_pos, fun i => ?_⟩
        dsimp only [w]
        rw [← mul_assoc, ← Complex.ofReal_mul, Real.inv_rpow hs_pos.le,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hs_pos _).ne',
          Complex.ofReal_one, one_mul]
      refine ⟨w, ⟨hw_sph, hw_proj⟩, fun w' ⟨hw'_sph, t, ht_pos, ht_eq⟩ => ?_⟩
      have hts_eq : t⁻¹ ^ (1 : ℝ) * 0 + ∑ i : Fin n, t⁻¹ ^ ((2 : ℝ) * (a i.succ : ℝ)⁻¹) * ‖z i.succ‖ ^ 2 = 1 := by
        simp only [mul_zero, zero_add]
        have hwi : ∀ i : Fin n, ‖z i.succ‖ ^ 2 = t ^ ((2 : ℝ) * (a i.succ : ℝ)⁻¹) * ‖w' i‖ ^ 2 := by
          intro i; rw [ht_eq i, norm_sq_rpow_mul ht_pos]
        calc ∑ i : Fin n, t⁻¹ ^ ((2 : ℝ) * (a i.succ : ℝ)⁻¹) * ‖z i.succ‖ ^ 2
            = ∑ i : Fin n, ‖w' i‖ ^ 2 := by
              apply Finset.sum_congr rfl; intro i _
              rw [hwi i, ← mul_assoc, Real.inv_rpow ht_pos.le,
                inv_mul_cancel₀ (Real.rpow_pos_of_pos ht_pos _).ne', one_mul]
          _ = 1 := hw'_sph
      have hinv_eq : t⁻¹ = s := hs_uniq t⁻¹ ⟨inv_pos.mpr ht_pos, hts_eq⟩
      funext i; dsimp only [w]
      rw [← hinv_eq, ht_eq i, ← mul_assoc, ← Complex.ofReal_mul, Real.inv_rpow ht_pos.le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos ht_pos _).ne', Complex.ofReal_one, one_mul]
    · -- 2. deckAct invariance
      intro ζ z w hζp hζn
      refine ⟨fun ⟨hbz, hs⟩ => ⟨?_, ?_⟩, fun ⟨t, ht, heq⟩ => ⟨t, ht, fun i => ?_⟩⟩
      · unfold brieskornZero at hbz ⊢
        rw [Fin.sum_univ_succ] at hbz ⊢
        simp [deckAct, tail, mul_pow, hζp, hbz]
      · unfold onUnitSphere at hs ⊢
        rw [Fin.sum_univ_succ] at hs ⊢
        simp [deckAct, tail, norm_mul, hζn, hs]
      · simpa [deckAct, tail] using heq i
    · -- 3. surjectivity, branch locus, and free μ_{a₀}-orbit fibers
      intro w hw
      have hpos : ∃ i : Fin n, 0 < ‖w i‖ ^ 2 := by
        by_contra hall; push Not at hall
        have : ∑ i : Fin n, ‖w i‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (sq_nonneg _)
        rw [hw] at this; norm_num at this
      let S : ℂ := ∑ i : Fin n, w i ^ a i.succ
      let d : ℝ := ‖S‖ ^ ((2 : ℝ) * (a 0 : ℝ)⁻¹)
      have ha0_pos : (0 : ℝ) < a 0 := by exact_mod_cast ha 0
      obtain ⟨t0, ⟨ht0_pos, ht0_eq⟩, ht0_uniq⟩ := exists_unique_weighted_radius
        (fun i : Fin n => (2 : ℝ) * (a i.succ : ℝ)⁻¹)
        (fun i : Fin n => ‖w i‖ ^ 2)
        (fun i => mul_pos two_pos (inv_pos.mpr (by exact_mod_cast ha i.succ)))
        (fun i => sq_nonneg _) hpos d ((2 : ℝ) * (a 0 : ℝ)⁻¹)
        (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
      have hrad_iff : ∀ z : Fin (n + 1) → ℂ, inLink a z → isWeightedProj a z w →
          (∀ i : Fin n, z i.succ = ((t0 ^ ((a i.succ : ℝ)⁻¹) : ℝ) : ℂ) * w i) ∧
          z 0 ^ a 0 = -(t0 : ℂ) * S := by
        rintro z ⟨hbz, hs⟩ ⟨t, ht_pos, ht_eq⟩
        have hsum_pow : ∑ i : Fin n, z i.succ ^ a i.succ = (t : ℂ) * S := by
          dsimp only [S]; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [ht_eq i, mul_pow, rpow_inv_pow_complex ht_pos (ha i.succ)]
        have hz0_pow : z 0 ^ a 0 = -(t : ℂ) * S := by
          unfold brieskornZero at hbz; rw [Fin.sum_univ_succ, hsum_pow] at hbz
          linear_combination hbz
        have hz0_ns : ‖z 0‖ ^ 2 = t ^ ((2 : ℝ) * (a 0 : ℝ)⁻¹) * d := by
          have hn : ‖z 0‖ ^ a 0 = t * ‖S‖ := by
            have := congrArg norm hz0_pow
            rw [norm_pow, norm_mul, norm_neg, Complex.norm_of_nonneg ht_pos.le] at this
            exact this
          have h1 : ‖z 0‖ = (t * ‖S‖) ^ ((a 0 : ℝ)⁻¹) := by
            calc ‖z 0‖ = (‖z 0‖ ^ (a 0 : ℝ)) ^ ((a 0 : ℝ)⁻¹) := by
                  rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ ha0_pos.ne', Real.rpow_one]
              _ = (t * ‖S‖) ^ ((a 0 : ℝ)⁻¹) := by rw [Real.rpow_natCast, hn]
          rw [h1, Real.mul_rpow ht_pos.le (norm_nonneg _), mul_pow,
            ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le,
            ← Real.rpow_natCast (‖S‖ ^ _), ← Real.rpow_mul (norm_nonneg _)]
          dsimp only [d]; congr 2 <;> (push_cast; ring)
        have hteq_sph : t ^ ((2 : ℝ) * (a 0 : ℝ)⁻¹) * d +
            ∑ i : Fin n, t ^ ((2 : ℝ) * (a i.succ : ℝ)⁻¹) * ‖w i‖ ^ 2 = 1 := by
          unfold onUnitSphere at hs; rw [Fin.sum_univ_succ, hz0_ns] at hs
          convert hs using 2
          apply Finset.sum_congr rfl; intro i _
          rw [ht_eq i, norm_sq_rpow_mul ht_pos]
        have htt0 : t = t0 := ht0_uniq t ⟨ht_pos, hteq_sph⟩
        subst htt0
        exact ⟨ht_eq, hz0_pow⟩
      obtain ⟨z0_head, hz0_pow⟩ := exists_nat_root_complex (-(t0 : ℂ) * S) (ha 0)
      let z0 : Fin (n + 1) → ℂ := Fin.cons z0_head (fun i => ((t0 ^ ((a i.succ : ℝ)⁻¹) : ℝ) : ℂ) * w i)
      have hz0_in : inLink a z0 := by
        refine ⟨?_, ?_⟩
        · unfold brieskornZero; rw [Fin.sum_univ_succ]
          simp only [z0, Fin.cons_zero, Fin.cons_succ]
          rw [hz0_pow]
          have hsum_pow : ∑ i : Fin n, (((t0 ^ ((a i.succ : ℝ)⁻¹) : ℝ) : ℂ) * w i) ^ a i.succ = (t0 : ℂ) * S := by
            dsimp only [S]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
            rw [mul_pow, rpow_inv_pow_complex ht0_pos (ha i.succ)]
          rw [hsum_pow]; ring
        · unfold onUnitSphere; rw [Fin.sum_univ_succ]
          simp only [z0, Fin.cons_zero, Fin.cons_succ]
          have hhead : ‖z0_head‖ ^ 2 = t0 ^ ((2 : ℝ) * (a 0 : ℝ)⁻¹) * d := by
            have hn : ‖z0_head‖ ^ a 0 = t0 * ‖S‖ := by
              have := congrArg norm hz0_pow
              rw [norm_pow, norm_mul, norm_neg, Complex.norm_of_nonneg ht0_pos.le] at this
              exact this
            have h1 : ‖z0_head‖ = (t0 * ‖S‖) ^ ((a 0 : ℝ)⁻¹) := by
              calc ‖z0_head‖ = (‖z0_head‖ ^ (a 0 : ℝ)) ^ ((a 0 : ℝ)⁻¹) := by
                    rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ ha0_pos.ne', Real.rpow_one]
                _ = (t0 * ‖S‖) ^ ((a 0 : ℝ)⁻¹) := by rw [Real.rpow_natCast, hn]
            rw [h1, Real.mul_rpow ht0_pos.le (norm_nonneg _), mul_pow,
              ← Real.rpow_natCast (t0 ^ _), ← Real.rpow_mul ht0_pos.le,
              ← Real.rpow_natCast (‖S‖ ^ _), ← Real.rpow_mul (norm_nonneg _)]
            dsimp only [d]; congr 2 <;> (push_cast; ring)
          rw [hhead]
          convert ht0_eq using 2
          apply Finset.sum_congr rfl; intro i _
          rw [norm_sq_rpow_mul ht0_pos]
      have hz0_proj : isWeightedProj a z0 w :=
        ⟨t0, ht0_pos, fun i => by simp [z0]⟩
      refine ⟨⟨z0, hz0_in, hz0_proj⟩, ?_, ?_⟩
      · intro hbr z1 z2 hz1 hp1 hz2 hp2
        have hS0 : S = 0 := hbr
        obtain ⟨h1s, h10⟩ := hrad_iff z1 hz1 hp1
        obtain ⟨h2s, h20⟩ := hrad_iff z2 hz2 hp2
        rw [hS0, mul_zero] at h10 h20
        have h1z : z1 0 = 0 := eq_zero_of_pow_eq_zero h10
        have h2z : z2 0 = 0 := eq_zero_of_pow_eq_zero h20
        funext i; refine Fin.cases ?_ ?_ i
        · exact h1z.trans h2z.symm
        · intro j; exact (h1s j).trans (h2s j).symm
      · intro hnbr
        have hS_ne : S ≠ 0 := hnbr
        have ht0C_ne : (t0 : ℂ) ≠ 0 := by exact_mod_cast ht0_pos.ne'
        have hz0_ne : z0 0 ≠ 0 := by
          intro h0; simp only [z0, Fin.cons_zero] at h0
          rw [h0, zero_pow (ha 0).ne'] at hz0_pow
          exact mul_ne_zero (neg_ne_zero.mpr ht0C_ne) hS_ne hz0_pow.symm
        refine ⟨z0, hz0_in, hz0_proj, hz0_ne, fun z hz hp => ?_⟩
        obtain ⟨hzs, hz0p⟩ := hrad_iff z hz hp
        have hpeq : z 0 ^ a 0 = z0 0 ^ a 0 := by
          simp only [z0, Fin.cons_zero]; rw [hz0p, hz0_pow]
        obtain ⟨ζ, hζp, hζeq⟩ := eq_mul_root_of_pow_eq hz0_ne hpeq
        refine ⟨ζ, hζp, ?_⟩
        funext i; refine Fin.cases ?_ ?_ i
        · simpa [deckAct] using hζeq
        · intro j; simpa [deckAct, tail, z0] using hzs j
    · -- 4. contact form positivity on weighted Reeb vector field
      intro z hs
      unfold contactForm
      have hterm : ∀ i : Fin (n + 1),
          (Complex.I * ((a i : ℝ)⁻¹ : ℂ) * z i * star (z i)).im = (a i : ℝ)⁻¹ * ‖z i‖ ^ 2 := by
        intro i
        have hzs : z i * star (z i) = ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        rw [show Complex.I * ((a i : ℝ)⁻¹ : ℂ) * z i * star (z i) =
          Complex.I * ((((a i : ℝ)⁻¹ * ‖z i‖ ^ 2 : ℝ) : ℂ)) by
            rw [mul_assoc, mul_assoc, hzs, ← Complex.ofReal_inv, ← Complex.ofReal_mul]]
        simp [Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_re]
      simp_rw [hterm]
      have hpos : ∃ i : Fin (n + 1), 0 < ‖z i‖ ^ 2 := by
        by_contra hall; push Not at hall
        have : ∑ i : Fin (n + 1), ‖z i‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (sq_nonneg _)
        rw [hs] at this; norm_num at this
      obtain ⟨i0, hi0⟩ := hpos
      have hai0 : (0 : ℝ) < (a i0 : ℝ)⁻¹ := by
        have : (0 : ℝ) < a i0 := by exact_mod_cast ha i0
        positivity
      exact Finset.sum_pos'
        (fun i _ => mul_nonneg (by positivity) (sq_nonneg _))
        ⟨i0, Finset.mem_univ i0, mul_pos hai0 hi0⟩
    · -- 5. deckAct invariance of contact form
      intro ζ hζ z v
      unfold contactForm
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [deckAct, Fin.cons_zero, Fin.cons_succ, tail]
      congr 1
      have hzs : ζ * star ζ = 1 := by
        rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hζ]
        norm_num
      rw [star_mul, show ζ * v 0 * (star (z 0) * star ζ) = (ζ * star ζ) * (v 0 * star (z 0)) by ring,
        hzs, one_mul]
  refine ⟨hgen, ?_⟩
  -- Special case n = 2, a = ![2, q, r]: double branched cover Σ(2, q, r) → S³
  intro q r hq hr w hw
  have h2 := hgen 2 ![2, q, r] (by omega) (fun i => by fin_cases i <;> simp [hq, hr])
  have htail_exp : tailExp ![2, q, r] = ![q, r] := by
    funext i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · intro hbr z1 z2 hz1 hp1 hz2 hp2
    exact (h2.2.2.1 w hw).2.1 (by rwa [htail_exp]) z1 z2 hz1 hp1 hz2 hp2
  · intro hnbr
    obtain ⟨z0, hz0_in, hz0_proj, hz0_ne, hfib⟩ := (h2.2.2.1 w hw).2.2 (by rwa [htail_exp])
    refine ⟨z0, hz0_in, hz0_proj, ?_, fun z hz hp => ?_⟩
    · intro hfix
      have h0 := congrFun hfix 0
      simp only [deckAct, Fin.cons_zero, neg_one_mul] at h0
      exact hz0_ne (by linear_combination -h0 / 2)
    · obtain ⟨ζ, hζp, hζeq⟩ := hfib z hz hp
      have hζsq : ζ ^ 2 = 1 := by simpa using hζp
      have hpm : ζ = 1 ∨ ζ = -1 := sq_eq_one_iff.mp hζsq
      rcases hpm with rfl | rfl
      · left; funext i; refine Fin.cases ?_ ?_ i
        · simpa [deckAct] using congrFun hζeq 0
        · intro j; simpa [deckAct, tail] using congrFun hζeq j.succ
      · right; exact hζeq
