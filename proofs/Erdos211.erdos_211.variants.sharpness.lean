import FormalConjectures.ErdosProblems.«211»

namespace OMA.E211

open EuclideanGeometry Filter Erdos211 Finset
open scoped Classical

private noncomputable def X (t : ℝ) : ℝ := t / (1 + t ^ 2)
private noncomputable def pt (t : ℝ) : ℝ² := WithLp.toLp 2 ![X t, t - X t]

private lemma pt_inj {a b : ℝ} (h : pt a = pt b) : a = b := by
  have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
  change X a = X b at h0; change a - X a = b - X b at h1; linarith

private lemma mem_line_iff {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pt c ∈ line[ℝ, pt a, pt b] ↔ a + b + c = a * b * c := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hca : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  have hcb : c - b ≠ 0 := sub_ne_zero.2 hbc.symm
  have hden : (1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2) ≠ 0 := by positivity
  have key : (X b - X a) * (c - a) - (X c - X a) * (b - a) =
      (b - a) * (c - a) * (c - b) * (a + b + c - a * b * c) / ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) := by
    have : 1 + a ^ 2 ≠ 0 := by positivity
    have : 1 + b ^ 2 ≠ 0 := by positivity
    have : 1 + c ^ 2 ≠ 0 := by positivity
    unfold X; field_simp; ring
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := congrArg (· 0) hr; have h1 := congrArg (· 1) hr
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
    change (1 - r) * X a + r * X b = X c at h0
    change (1 - r) * (a - X a) + r * (b - X b) = c - X c at h1
    have hD : (X b - X a) * (c - a) - (X c - X a) * (b - a) = 0 := by
      rw [show c - a = r * (b - a) by linarith, ← h0]; ring
    rw [key, div_eq_zero_iff] at hD
    linarith [(mul_eq_zero.1 (hD.resolve_right hden)).resolve_left (mul_ne_zero (mul_ne_zero hba hca) hcb)]
  · intro h
    set r := (c - a) / (b - a)
    have hr : r * (b - a) = c - a := div_mul_cancel₀ _ hba
    have hD : (X b - X a) * (c - a) - (X c - X a) * (b - a) = 0 := by rw [key, show a + b + c - a * b * c = 0 by linarith]; simp
    have e0 : (1 - r) * X a + r * X b = X c := by
      have := mul_right_cancel₀ hba (show r * (X b - X a) * (b - a) = (X c - X a) * (b - a) by rw [mul_right_comm, hr]; linarith)
      linarith
    refine ⟨r, ?_⟩; ext i
    fin_cases i <;> simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
    · exact e0
    · change (1 - r) * (a - X a) + r * (b - X b) = c - X c; linarith

private noncomputable def θ (m : ℕ) (k : ℤ) : ℝ := (k : ℝ) * Real.pi / (2 * m + 1)
private noncomputable def P (m : ℕ) (k : ℤ) : ℝ² := pt (Real.tan (θ m k))
private def I (m : ℕ) : Finset ℤ := Icc (-(m : ℤ)) m
private noncomputable def S (m : ℕ) : Finset ℝ² := (I m).image (P m)

private lemma θ_mem {m : ℕ} {k : ℤ} (hk : k ∈ I m) : θ m k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hk
  have : (-(m : ℝ)) ≤ k := by exact_mod_cast h1
  have : (k : ℝ) ≤ m := by exact_mod_cast h2
  have hpi := Real.pi_pos; have hn : (0 : ℝ) < 2 * m + 1 := by positivity
  exact ⟨(lt_div_iff₀ hn).2 (by nlinarith), (div_lt_iff₀ hn).2 (by nlinarith)⟩

private lemma tan_inj {m : ℕ} {k l : ℤ} (hk : k ∈ I m) (hl : l ∈ I m)
    (h : Real.tan (θ m k) = Real.tan (θ m l)) : k = l := by
  have := Real.injOn_tan (θ_mem hk) (θ_mem hl) h
  unfold θ at this
  rw [div_left_inj' (by positivity : (2 * (m : ℝ) + 1) ≠ 0)] at this
  exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne' this

private lemma P_inj {m : ℕ} {k l : ℤ} (hk : k ∈ I m) (hl : l ∈ I m) (h : P m k = P m l) : k = l :=
  tan_inj hk hl (pt_inj h)

private lemma uniq {m : ℕ} {a b : ℤ} (ha : a ∈ I m) (hb : b ∈ I m) (h : (2 * (m : ℤ) + 1) ∣ a - b) : a = b := by
  simp only [I, mem_Icc] at ha hb; obtain ⟨u, hu⟩ := h
  rcases lt_trichotomy u 0 with h | rfl | h <;> nlinarith

private lemma idx_line {m : ℕ} {i j l : ℤ} (hi : i ∈ I m) (hj : j ∈ I m) (hl : l ∈ I m)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    P m l ∈ line[ℝ, P m i, P m j] ↔ (2 * (m : ℤ) + 1) ∣ i + j + l := by
  have ci := (Real.cos_pos_of_mem_Ioo (θ_mem hi)).ne'
  have cj := (Real.cos_pos_of_mem_Ioo (θ_mem hj)).ne'
  have cl := (Real.cos_pos_of_mem_Ioo (θ_mem hl)).ne'
  have e : Real.tan (θ m i) + Real.tan (θ m j) + Real.tan (θ m l) -
      Real.tan (θ m i) * Real.tan (θ m j) * Real.tan (θ m l) =
      Real.sin (θ m i + θ m j + θ m l) / (Real.cos (θ m i) * Real.cos (θ m j) * Real.cos (θ m l)) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_add, Real.sin_add, Real.cos_add]
    field_simp; ring
  have hsin : Real.sin (θ m i + θ m j + θ m l) = 0 ↔ (2 * (m : ℤ) + 1) ∣ i + j + l := by
    have hn : (0 : ℝ) < 2 * m + 1 := by positivity
    rw [show θ m i + θ m j + θ m l = ((i + j + l : ℤ) : ℝ) * Real.pi / (2 * m + 1) by unfold θ; push_cast; ring, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨u, hu⟩; rw [eq_div_iff hn.ne'] at hu
      have := mul_right_cancel₀ Real.pi_pos.ne' (show ((u : ℝ) * (2 * m + 1)) * Real.pi = ((i + j + l : ℤ) : ℝ) * Real.pi by linarith)
      exact ⟨u, by exact_mod_cast (show ((i + j + l : ℤ) : ℝ) = ((2 * (m : ℤ) + 1) * u : ℤ) by push_cast at this ⊢; linarith)⟩
    · rintro ⟨u, hu⟩; exact ⟨u, by rw [hu, eq_div_iff hn.ne']; push_cast; ring⟩
  unfold P
  rw [mem_line_iff (fun h => hij (tan_inj hi hj h)) (fun h => hil (tan_inj hi hl h)) (fun h => hjl (tan_inj hj hl h)), ← hsin]
  have hc : Real.cos (θ m i) * Real.cos (θ m j) * Real.cos (θ m l) ≠ 0 := by positivity
  exact ⟨fun h => (div_eq_zero_iff.1 (by rw [← e]; linarith)).resolve_right hc,
    fun h => by linarith [show Real.tan (θ m i) + Real.tan (θ m j) + Real.tan (θ m l) - Real.tan (θ m i) * Real.tan (θ m j) * Real.tan (θ m l) = 0 by rw [e, h]; simp]⟩

private def w (m : ℕ) (z : ℤ) : ℤ := (z + m) % (2 * (m : ℤ) + 1) - m

private lemma w_mem (m : ℕ) (z : ℤ) : w m z ∈ I m := by
  have hn : (0 : ℤ) < 2 * m + 1 := by positivity
  have := Int.emod_nonneg (z + m) hn.ne'; have := Int.emod_lt_of_pos (z + m) hn
  simp only [I, mem_Icc, w]; constructor <;> omega

private lemma w_dvd (m : ℕ) (z : ℤ) : (2 * (m : ℤ) + 1) ∣ z - w m z := by
  unfold w; rw [Int.emod_def]; exact ⟨(z + m) / (2 * (m : ℤ) + 1), by ring⟩

private lemma fcard (m : ℕ) (L : AffineSubspace ℝ ℝ²) :
    ((S m).filter (· ∈ L)).card = ((I m).filter (P m · ∈ L)).card := by
  rw [S, filter_image]; exact card_image_of_injOn fun a ha b hb => P_inj (mem_filter.1 ha).1 (mem_filter.1 hb).1

private lemma card_S (m : ℕ) : (S m).card = 2 * m + 1 := by
  rw [S, card_image_of_injOn fun a ha b hb => P_inj ha hb]; simp only [I, Int.card_Icc]; omega

private lemma le_three (m : ℕ) (L : AffineSubspace ℝ ℝ²) (hL : IsLine L) : ((S m).filter (· ∈ L)).card ≤ 3 := by
  rw [fcard]; by_contra! hc
  set J := (I m).filter (P m · ∈ L)
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < J.card)
  have hc2 : 1 < ((J.erase i).erase j).card := by
    have := card_erase_of_mem hi; have := card_erase_of_mem (mem_erase.2 ⟨hij.symm, hj⟩); omega
  obtain ⟨l, hl, q, hq, hlq⟩ := one_lt_card.1 hc2
  simp only [mem_erase] at hl hq
  have hiJ := mem_filter.1 hi; have hjJ := mem_filter.1 hj
  have hlJ := mem_filter.1 hl.2.2; have hqJ := mem_filter.1 hq.2.2
  have hLeq : line[ℝ, P m i, P m j] = L := line_pair_eq hL hiJ.2 hjJ.2 (fun h => hij (P_inj hiJ.1 hjJ.1 h))
  have d1 := (idx_line hiJ.1 hjJ.1 hlJ.1 hij hl.2.1.symm hl.1.symm).1 (hLeq ▸ hlJ.2)
  have d2 := (idx_line hiJ.1 hjJ.1 hqJ.1 hij hq.2.1.symm hq.1.symm).1 (hLeq ▸ hqJ.2)
  exact hlq (uniq hlJ.1 hqJ.1 (by simpa [show i + j + l - (i + j + q) = l - q by ring] using dvd_sub d1 d2))

private lemma ge_two (m : ℕ) {L : AffineSubspace ℝ ℝ²} (hL : L ∈ determinedLines (S m)) :
    2 ≤ ((S m).filter (· ∈ L)).card := by
  have h := (determinedLines_eq.1 hL).2
  rwa [show (((S m) : Set ℝ²) ∩ L).ncard = ((S m).filter (· ∈ L)).card by rw [← Set.ncard_coe_finset]; congr 1; ext; simp] at h

private lemma D2_le (m : ℕ) :
    ((determinedLines (S m)).filter fun L => ¬ ((S m).filter (· ∈ L)).card = 3).card ≤ 2 * m + 1 := by
  let g (L : AffineSubspace ℝ ℝ²) := (I m).filter (P m · ∈ L)
  have g2 {L} (hL : L ∈ determinedLines (S m)) (h3 : ((S m).filter (· ∈ L)).card ≠ 3) : ∃ i j, i ≠ j ∧ g L = {i, j} := by
    have h2 := ge_two m hL; have h3' := le_three m L (isLine_of_mem_determinedLines hL)
    rw [fcard] at h2 h3 h3'; exact card_eq_two.1 (by dsimp [g]; omega)
  let T : Finset (Finset ℤ) := (I m).image fun i => ({i, w m (-2 * i)} : Finset ℤ)
  have hTc : T.card ≤ 2 * m + 1 := card_image_le.trans (by simp only [I, Int.card_Icc]; omega)
  refine (card_le_card_of_injOn g (fun L hL => ?_) (fun L hL L' hL' hgg => ?_)).trans hTc
  · obtain ⟨hL1, hL2⟩ := mem_filter.1 hL; obtain ⟨i, j, hij, hg⟩ := g2 hL1 hL2
    have hiJ := mem_filter.1 (show i ∈ g L by rw [hg]; simp)
    have hjJ := mem_filter.1 (show j ∈ g L by rw [hg]; simp)
    have hLeq := line_pair_eq (isLine_of_mem_determinedLines hL1) hiJ.2 hjJ.2 (fun h => hij (P_inj hiJ.1 hjJ.1 h))
    set l := w m (-(i + j))
    have hdl : (2 * (m : ℤ) + 1) ∣ i + j + l := by
      rw [show i + j + l = -(-(i + j) - w m (-(i + j))) by ring]; exact dvd_neg.2 (w_dvd m _)
    have hlij : l = i ∨ l = j := by
      by_contra! hne
      have hmem : l ∈ g L := mem_filter.2 ⟨w_mem m _, hLeq ▸ (idx_line hiJ.1 hjJ.1 (w_mem m _) hij hne.1.symm hne.2.symm).2 hdl⟩
      rw [hg] at hmem; simp at hmem; tauto
    have key a b (hb : b ∈ I m) (h : l = a) (hs : a + b = i + j) : b = w m (-2 * a) :=
      uniq hb (w_mem m _) (by rw [show b - w m (-2 * a) = (i + j + l) + (-2 * a - w m (-2 * a)) by rw [h, ← hs]; ring]; exact dvd_add hdl (w_dvd m _))
    rw [mem_coe, mem_image]
    rcases hlij with h | h
    · exact ⟨i, hiJ.1, by rw [hg, key i j hjJ.1 h rfl]⟩
    · exact ⟨j, hjJ.1, by rw [hg, key j i hiJ.1 h (add_comm _ _), pair_comm]⟩
  · obtain ⟨hL1, hL2⟩ := mem_filter.1 hL; obtain ⟨hL1', _⟩ := mem_filter.1 hL'
    obtain ⟨i, j, hij, hg⟩ := g2 hL1 hL2
    have hi : i ∈ g L := by rw [hg]; simp
    have hj : j ∈ g L := by rw [hg]; simp
    have hiJ := mem_filter.1 hi; have hjJ := mem_filter.1 hj
    have hiJ' := mem_filter.1 (hgg ▸ hi); have hjJ' := mem_filter.1 (hgg ▸ hj)
    have hne : P m i ≠ P m j := fun h => hij (P_inj hiJ.1 hjJ.1 h)
    rw [← line_pair_eq (isLine_of_mem_determinedLines hL1) hiJ.2 hjJ.2 hne,
      ← line_pair_eq (isLine_of_mem_determinedLines hL1') hiJ'.2 hjJ'.2 hne]

private lemma count (m : ℕ) :
    6 * ((determinedLines (S m)).filter fun L => ((S m).filter (· ∈ L)).card = 3).card +
      2 * ((determinedLines (S m)).filter fun L => ¬ ((S m).filter (· ∈ L)).card = 3).card = (2 * m + 1) * (2 * m) := by
  have h := ordered_pair_count (S m)
  rw [card_S, ← sum_filter_add_sum_filter_not _ (fun L => ((S m).filter (· ∈ L)).card = 3)] at h
  have e1 : ∑ L ∈ (determinedLines (S m)).filter (fun L => ((S m).filter (· ∈ L)).card = 3),
      ((S m).filter (· ∈ L)).card * (((S m).filter (· ∈ L)).card - 1) =
      ∑ _ ∈ (determinedLines (S m)).filter (fun L => ((S m).filter (· ∈ L)).card = 3), 6 :=
    sum_congr rfl fun L hL => by rw [(mem_filter.1 hL).2]
  have e2 : ∑ L ∈ (determinedLines (S m)).filter (fun L => ¬ ((S m).filter (· ∈ L)).card = 3),
      ((S m).filter (· ∈ L)).card * (((S m).filter (· ∈ L)).card - 1) =
      ∑ _ ∈ (determinedLines (S m)).filter (fun L => ¬ ((S m).filter (· ∈ L)).card = 3), 2 :=
    sum_congr rfl fun L hL => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hL
      have := ge_two m h1; have := le_three m L (isLine_of_mem_determinedLines h1)
      rw [show ((S m).filter (· ∈ L)).card = 2 by omega]
  rw [e1, e2, sum_const, sum_const, smul_eq_mul, smul_eq_mul, show 2 * m + 1 - 1 = 2 * m by omega] at h; linarith

end OMA.E211

open Filter Erdos211 OMA.E211 in
theorem OMA.solution : type_of% @Erdos211.erdos_211.variants.sharpness := by
  classical
  refine ⟨S, by simp only [card_S]; exact tendsto_atTop_mono (fun m => by show m ≤ 2 * m + 1; omega) tendsto_id, le_three, ?_⟩
  simp only [card_S]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun m : ℕ => 1 / 6 - 1 / ((m : ℝ) + 1)) (h := fun _ => 1 / 6)
    (by simpa using (tendsto_const_nhds (x := (1 / 6 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    tendsto_const_nhds ?_ ?_
  all_goals
    intro m
    set A := ((determinedLines (S m)).filter fun L => ((S m).filter (· ∈ L)).card = 3).card
    set B := ((determinedLines (S m)).filter fun L => ¬ ((S m).filter (· ∈ L)).card = 3).card
    have hcR : 6 * (A : ℝ) + 2 * B = (2 * m + 1) * (2 * m) := by exact_mod_cast count m
    have hdR : (B : ℝ) ≤ 2 * m + 1 := by exact_mod_cast D2_le m
  · show 1 / 6 - 1 / ((m : ℝ) + 1) ≤ (A : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2
    rw [le_div_iff₀ (by positivity)]; push_cast
    have hq : 1 / ((m : ℝ) + 1) * (2 * m + 1) ^ 2 = 4 * m + 1 / ((m : ℝ) + 1) := by field_simp; ring
    have hqm : 1 / ((m : ℝ) + 1) * ((m : ℝ) + 1) = 1 := by field_simp
    nlinarith [show (0 : ℝ) ≤ m by positivity, show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  · show (A : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 6
    rw [div_le_iff₀ (by positivity)]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) B, Nat.cast_nonneg (α := ℝ) m]
