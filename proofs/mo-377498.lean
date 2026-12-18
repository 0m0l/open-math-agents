import OMAStatements.S_mo_377498

open OMA.S_mo_377498
open MeasureTheory Set

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377498.main) := by
  rintro ⟨Ω, m, P, hP, d, B, T, hd, hs, hi, hh, hD⟩
  letI : MeasurableSpace Ω := m
  let j : Fin d := ⟨0, hd⟩
  obtain ⟨C, hC, hbound⟩ := hD j
  let X (a : ℝ) (ω : Ω) := rot B.W B.Z a (T a ω) ω j
  let D (a b : ℝ) := ∫ ω, |T b ω - T a ω| ∂P
  have hDI (a b : ℝ) : Integrable (fun ω => |T b ω - T a ω|) P :=
    ((hi b).sub (hi a)).abs
  have htri (a b c : ℝ) : D a c ≤ D a b + D b c := by
    dsimp [D]
    rw [← integral_add (hDI a b) (hDI b c)]
    apply integral_mono (hDI a c) ((hDI a b).add (hDI b c))
    intro ω
    change |T c ω - T a ω| ≤ |T b ω - T a ω| + |T c ω - T b ω|
    calc
      |T c ω - T a ω| = |(T b ω - T a ω) + (T c ω - T b ω)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hstep (a h : ℝ) (hp : 0 < h) (hl : h ≤ 1) : D a (a+h) ≤ C*h^2 := by
    let b := a+h
    have ha := B.isometry a a (T a) (T a) (hs a) (hs a) (hi a) (hi a) j
    have hb := B.isometry b b (T b) (T b) (hs b) (hs b) (hi b) (hi b) j
    have hab := B.isometry b a (T b) (T a) (hs b) (hs a) (hi b) (hi a) j
    change Integrable (fun ω => X a ω * X a ω) P ∧ _ at ha
    change Integrable (fun ω => X b ω * X b ω) P ∧ _ at hb
    change Integrable (fun ω => X b ω * X a ω) P ∧ _ at hab
    have ha' : (∫ ω, X a ω * X a ω ∂P) = ∫ ω, T a ω ∂P := by
      simpa [X] using ha.2
    have hb' : (∫ ω, X b ω * X b ω ∂P) = ∫ ω, T b ω ∂P := by
      simpa [X] using hb.2
    have hab' : (∫ ω, X b ω * X a ω ∂P) =
        Real.cos (b-a) * ∫ ω, min (T b ω) (T a ω) ∂P := hab.2
    have hmI : Integrable (fun ω => min (T b ω) (T a ω)) P :=
      (hi b).inf (hi a)
    have hm : 0 ≤ ∫ ω, min (T b ω) (T a ω) ∂P :=
      integral_nonneg (fun ω => le_min ((hs b).1 ω) ((hs a).1 ω))
    have hcalc : D a b = (∫ ω, T b ω ∂P) + (∫ ω, T a ω ∂P) -
        2 * ∫ ω, min (T b ω) (T a ω) ∂P := by
      dsimp [D]
      calc
        (∫ ω, |T b ω - T a ω| ∂P) =
            ∫ ω, (T b ω + T a ω) - 2 * min (T b ω) (T a ω) ∂P := by
              apply integral_congr_ae
              filter_upwards [] with ω
              rcases le_total (T b ω) (T a ω) with hle | hle
              · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left hle]; ring
              · rw [abs_of_nonneg (sub_nonneg.mpr hle), min_eq_right hle]; ring
        _ = _ := by
          have hsum : Integrable (fun ω => T b ω + T a ω) P := (hi b).add (hi a)
          rw [integral_sub hsum (hmI.const_mul 2)]
          have hadd : (∫ ω, T b ω + T a ω ∂P) =
              (∫ ω, T b ω ∂P) + ∫ ω, T a ω ∂P :=
            integral_add (hi b) (hi a)
          rw [hadd, integral_const_mul]
    have hvar : (∫ ω, (X b ω - X a ω)^2 ∂P) =
        (∫ ω, T b ω ∂P) + (∫ ω, T a ω ∂P) -
        2 * (Real.cos (b-a) * ∫ ω, min (T b ω) (T a ω) ∂P) := by
      calc
        (∫ ω, (X b ω - X a ω)^2 ∂P) =
            ∫ ω, (X b ω * X b ω + X a ω * X a ω) - 2 * (X b ω * X a ω) ∂P := by
              apply integral_congr_ae
              filter_upwards [] with ω
              ring
        _ = _ := by
          have hsum : Integrable (fun ω => X b ω * X b ω + X a ω * X a ω) P :=
            hb.1.add ha.1
          rw [integral_sub hsum (hab.1.const_mul 2)]
          have hadd : (∫ ω, X b ω * X b ω + X a ω * X a ω ∂P) =
              (∫ ω, X b ω * X b ω ∂P) + ∫ ω, X a ω * X a ω ∂P :=
            integral_add hb.1 ha.1
          rw [hadd, integral_const_mul, ha', hb', hab']
    have hc := mul_le_mul_of_nonneg_right (Real.cos_le_one (b-a)) hm
    have hv := hbound a h hp hl
    change (∫ ω, (X b ω - X a ω)^2 ∂P) ≤ C*h^2 at hv
    change D a b ≤ C*h^2
    linarith
  have hn (h : ℝ) (hp : 0 < h) (hl : h ≤ 1) (n : ℕ) :
      D 0 ((n : ℝ)*h) ≤ (n : ℝ)*(C*h^2) := by
    induction n with
    | zero => simp [D]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have ht := htri 0 ((n : ℝ)*h) ((n : ℝ)*h+h)
      have hb := hstep ((n : ℝ)*h) h hp hl
      linarith
  let L := Real.pi / 2
  have hL : 0 < L := Real.pi_div_two_pos
  have hzero : D 0 L = 0 := by
    apply le_antisymm _ (integral_nonneg (fun ω => abs_nonneg _))
    by_contra! hpos
    obtain ⟨n, hn'⟩ := exists_nat_gt (max L (C*L^2 / D 0 L))
    have hnL : L < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn'
    have hnpos : 0 < (n : ℝ) := hL.trans hnL
    have hsmall : C*L^2 / D 0 L < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hn'
    have hpart := hn (L/(n : ℝ)) (div_pos hL hnpos)
      ((div_le_iff₀ hnpos).mpr (by linarith)) n
    have he : (n : ℝ) * (L/(n : ℝ)) = L := by field_simp
    rw [he] at hpart
    have he' : (n : ℝ) * (C*(L/(n : ℝ))^2) = C*L^2/(n : ℝ) := by
      field_simp
    rw [he'] at hpart
    have hlt := (div_lt_iff₀ hpos).mp hsmall
    have hle := (le_div_iff₀ hnpos).mp hpart
    nlinarith
  have heq : ∀ᵐ ω ∂P, T L ω = T 0 ω := by
    have hz := (integral_eq_zero_iff_of_nonneg
      (fun ω => abs_nonneg (T L ω - T 0 ω)) (hDI 0 L)).mp hzero
    filter_upwards [hz] with ω hw
    change |T L ω - T 0 ω| = 0 at hw
    exact sub_eq_zero.mp (abs_eq_zero.mp hw)
  apply B.supportEvent
  have haux : ∀ᵐ ω ∂P, ¬ (1 < ‖B.W 1 ω‖ ∧ ∀ t ∈ Icc 0 1, ‖B.Z t ω‖ < 1) := by
    filter_upwards [heq, hh 0, hh L, B.starts, B.paths] with ω he hw hz hstart hc
    rintro ⟨hout, hin⟩
    have hW : ∃ t ∈ Icc (0 : ℝ) 1, ‖B.W t ω‖ = 1 := by
      apply intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc.norm
      exact ⟨by simp [hstart], hout.le⟩
    obtain ⟨t, ht, hwt⟩ := hW
    have hT : T 0 ω ≤ t := hw.2 (show t ∈ _ from ⟨ht.1, by simpa [rot] using hwt⟩)
    have hmem : T L ω ∈ Icc (0 : ℝ) 1 := ⟨(hs L).1 ω, by rw [he]; exact hT.trans ht.2⟩
    have hz' := hz.1.2
    have hZ : ‖B.Z (T L ω) ω‖ = 1 := by simpa [rot, L] using hz'
    linarith [hin (T L ω) hmem]
  simpa only [not_not] using ae_iff.mp haux
