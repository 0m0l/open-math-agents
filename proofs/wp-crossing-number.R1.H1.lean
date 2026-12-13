import OMAReductions.R_wp_crossing_number_R1

-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

namespace WpCrossingNumberH1

open OMA.S_wp_crossing_number

private lemma side_self_left (p r : P) : side p p r = 0 := by
  unfold side; ring

private lemma side_self_mid (p q : P) : side p q p = 0 := by
  unfold side; ring

private lemma side_self_right (p q : P) : side p q q = 0 := by
  unfold side; ring

private lemma side_swap_12 (p q r : P) : side q p r = -side p q r := by
  unfold side; ring

private lemma side_swap_23 (p q r : P) : side p r q = -side p q r := by
  unfold side; ring

private lemma side_swap_13 (p q r : P) : side r q p = -side p q r := by
  unfold side; ring

private lemma side_cyc (p q r : P) : side q r p = side p q r := by
  unfold side; ring

private lemma side_bary_sum (a b c d : P) :
    side d b c + side a d c + side a b d = side a b c := by
  unfold side; ring

private lemma side_ne_zero_of_gp {A : Finset P} (hGP : GeneralPosition A)
    {p q r : P} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : side p q r ≠ 0 := by
  intro h0
  have hsub : ({p, q, r} : Finset P) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({p, q, r} : Finset P).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hqr]
    · simp [hpq, hpr]
  apply hGP {p, q, r} hsub hcard
  rw [collinear_iff_of_mem (p₀ := p) (by simp)]
  refine ⟨q - p, fun x hx => ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · by_cases h0x : q 0 - p 0 ≠ 0
    · refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        field_simp [h0x]; ring
      · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        unfold side at h0
        field_simp [h0x]
        linear_combination h0
    · push Not at h0x
      by_cases h1x : q 1 - p 1 ≠ 0
      · refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul]
          unfold side at h0
          field_simp [h1x]
          linear_combination -h0
        · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul]
          field_simp [h1x]; ring
      · push Not at h1x
        exfalso
        apply hpq
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue]; linarith
        · simp only [Fin.mk_one, Fin.isValue]; linarith

private def sameSign4 (x y z w : ℝ) : Prop :=
  (0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w) ∨ (x < 0 ∧ y < 0 ∧ z < 0 ∧ w < 0)

private lemma mem_convexHull_triple_iff {a b c d : P}
    (hd : side a b c ≠ 0) (ha : side d b c ≠ 0) (hb : side a d c ≠ 0) (hc : side a b d ≠ 0) :
    d ∈ convexHull ℝ ({a, b, c} : Set P) ↔
      sameSign4 (side a b c) (side d b c) (side a d c) (side a b d) := by
  let S : Set P := {x : P | ∃ w0 w1 w2 : ℝ,
    0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ w0 + w1 + w2 = 1 ∧ w0 • a + w1 • b + w2 • c = x}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy u v hu hv huv
    rcases hx with ⟨x0, x1, x2, hx0, hx1, hx2, hxsum, rfl⟩
    rcases hy with ⟨y0, y1, y2, hy0, hy1, hy2, hysum, rfl⟩
    refine ⟨u * x0 + v * y0, u * x1 + v * y1, u * x2 + v * y2,
      by positivity, by positivity, by positivity, by nlinarith, ?_⟩
    simp only [smul_add, smul_smul, add_smul]
    abel
  have hS_sub : ({a, b, c} : Set P) ⊆ S := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  have hS_eq : convexHull ℝ ({a, b, c} : Set P) ⊆ S := convexHull_min hS_sub hS_conv
  constructor
  · intro hmem
    rcases hS_eq hmem with ⟨w0, w1, w2, hw0, hw1, hw2, hsum, hcomb⟩
    have hdx : d 0 = w0 * a 0 + w1 * b 0 + w2 * c 0 := by
      have := congrArg (fun p : P => p 0) hcomb
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this.symm
    have hdy : d 1 = w0 * a 1 + w1 * b 1 + w2 * c 1 := by
      have := congrArg (fun p : P => p 1) hcomb
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this.symm
    have hw2_eq : w2 = 1 - w0 - w1 := by linarith
    have heq0 : w0 * side a b c = side d b c := by
      unfold side; rw [hdx, hdy, hw2_eq]; ring
    have heq1 : w1 * side a b c = side a d c := by
      unfold side; rw [hdx, hdy, hw2_eq]; ring
    have heq2 : w2 * side a b c = side a b d := by
      unfold side; rw [hdx, hdy, hw2_eq]; ring
    have hw0_pos : 0 < w0 := lt_of_le_of_ne hw0 (fun h => ha (by rw [← heq0, ← h, zero_mul]))
    have hw1_pos : 0 < w1 := lt_of_le_of_ne hw1 (fun h => hb (by rw [← heq1, ← h, zero_mul]))
    have hw2_pos : 0 < w2 := lt_of_le_of_ne hw2 (fun h => hc (by rw [← heq2, ← h, zero_mul]))
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · right
      exact ⟨hneg, by rw [← heq0]; nlinarith, by rw [← heq1]; nlinarith, by rw [← heq2]; nlinarith⟩
    · left
      exact ⟨hpos, by rw [← heq0]; nlinarith, by rw [← heq1]; nlinarith, by rw [← heq2]; nlinarith⟩
  · intro hss
    let w0 := side d b c / side a b c
    let w1 := side a d c / side a b c
    let w2 := side a b d / side a b c
    have hw0_pos : 0 < w0 := by
      rcases hss with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
      · exact div_pos h2 h1
      · exact div_pos_of_neg_of_neg h2 h1
    have hw1_pos : 0 < w1 := by
      rcases hss with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
      · exact div_pos h3 h1
      · exact div_pos_of_neg_of_neg h3 h1
    have hw2_pos : 0 < w2 := by
      rcases hss with ⟨h1, _, _, h4⟩ | ⟨h1, _, _, h4⟩
      · exact div_pos h4 h1
      · exact div_pos_of_neg_of_neg h4 h1
    have hw_sum : w0 + w1 + w2 = 1 := by
      dsimp [w0, w1, w2]
      rw [← add_div, ← add_div, side_bary_sum, div_self hd]
    have hcomb : w0 • a + w1 • b + w2 • c = d := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [w0, w1, w2]; unfold side at hd ⊢; field_simp [hd]; ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [w0, w1, w2]; unfold side at hd ⊢; field_simp [hd]; ring
    have ha_mem : a ∈ convexHull ℝ ({a, b, c} : Set P) := subset_convexHull ℝ _ (by simp)
    have hb_mem : b ∈ convexHull ℝ ({a, b, c} : Set P) := subset_convexHull ℝ _ (by simp)
    have hc_mem : c ∈ convexHull ℝ ({a, b, c} : Set P) := subset_convexHull ℝ _ (by simp)
    have h01_pos : 0 < w0 + w1 := by linarith
    have hab_mem : (w0 / (w0 + w1)) • a + (w1 / (w0 + w1)) • b ∈ convexHull ℝ ({a, b, c} : Set P) :=
      convex_convexHull ℝ _ ha_mem hb_mem (div_nonneg hw0_pos.le h01_pos.le)
        (div_nonneg hw1_pos.le h01_pos.le) (by rw [← add_div, div_self h01_pos.ne'])
    have hd_mem : (w0 + w1) • ((w0 / (w0 + w1)) • a + (w1 / (w0 + w1)) • b) + w2 • c ∈
        convexHull ℝ ({a, b, c} : Set P) :=
      convex_convexHull ℝ _ hab_mem hc_mem h01_pos.le hw2_pos.le (by linarith)
    have hd_eq : (w0 + w1) • ((w0 / (w0 + w1)) • a + (w1 / (w0 + w1)) • b) + w2 • c = d := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h01_pos.ne',
        mul_div_cancel₀ _ h01_pos.ne', hcomb]
    rwa [hd_eq] at hd_mem

private def sameSign4B (a b c d : Bool) : Bool :=
  (a && b && c && d) || (!a && !b && !c && !d)

private def sepB (a b : Bool) : ℕ :=
  if a != b then 1 else 0

private lemma four_sign_bool : ∀ (a b c d : Bool),
    !(a == !d && b == !d && c == !d) →
    2 * (if !sameSign4B d a b c && !sameSign4B a d (!b) (!c) &&
            !sameSign4B b (!a) d (!c) && !sameSign4B c (!a) (!b) d then 1 else 0) +
    2 * (sepB d c + sepB d a + sepB d b + sepB c (!b) + sepB a (!c) + sepB b (!a)) = 6 := by
  decide

private noncomputable def sep (x y : ℝ) : ℕ :=
  open Classical in
  if (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y) then 1 else 0

private lemma sep_eq_sepB {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sep x y = sepB (by classical exact decide (0 < x)) (by classical exact decide (0 < y)) := by
  classical
  unfold sep sepB
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · simp [hx'.not_gt, hy'.not_gt]
  · simp [hx'.not_gt, hx', hy']
  · simp [hx', hy', hy'.not_gt]
  · simp [hx', hy', hx'.asymm, hy'.asymm]

private lemma sameSign4_iff_bool {x y z w : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    sameSign4 x y z w ↔
      sameSign4B (by classical exact decide (0 < x)) (by classical exact decide (0 < y))
        (by classical exact decide (0 < z)) (by classical exact decide (0 < w)) = true := by
  classical
  unfold sameSign4 sameSign4B
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy' <;>
  rcases lt_or_gt_of_ne hz with hz' | hz' <;> rcases lt_or_gt_of_ne hw with hw' | hw' <;>
    simp [hx', hy', hz', hw', hx'.asymm, hy'.asymm, hz'.asymm, hw'.asymm]

private lemma decide_pos_neg {x : ℝ} (hx : x ≠ 0) :
    (by classical exact decide (0 < -x)) = !(by classical exact decide (0 < x)) := by
  classical
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · have h1 : 0 < -x := by linarith
    simp [hx'.not_gt, h1]
  · have h1 : ¬ (0 < -x) := by linarith
    simp [hx', h1]

private lemma four_sign_identity {sa sb sc sd : ℝ}
    (hsa : sa ≠ 0) (hsb : sb ≠ 0) (hsc : sc ≠ 0) (hsd : sd ≠ 0)
    (hsum : sa + sb + sc = sd) :
    2 * (open Classical in
      if ¬ sameSign4 sd sa sb sc ∧ ¬ sameSign4 sa sd (-sb) (-sc) ∧
         ¬ sameSign4 sb (-sa) sd (-sc) ∧ ¬ sameSign4 sc (-sa) (-sb) sd then 1 else 0) +
    2 * (sep sd sc + sep sd sa + sep sd sb + sep sc (-sb) + sep sa (-sc) + sep sb (-sa)) = 6 := by
  classical
  let ba : Bool := decide (0 < sa)
  let bb : Bool := decide (0 < sb)
  let bc : Bool := decide (0 < sc)
  let bd : Bool := decide (0 < sd)
  have hna : decide (0 < -sa) = !ba := decide_pos_neg hsa
  have hnb : decide (0 < -sb) = !bb := decide_pos_neg hsb
  have hnc : decide (0 < -sc) = !bc := decide_pos_neg hsc
  have hnot : (!(ba == !bd && bb == !bd && bc == !bd)) = true := by
    rcases lt_or_gt_of_ne hsa with h1 | h1 <;> rcases lt_or_gt_of_ne hsb with h2 | h2 <;>
    rcases lt_or_gt_of_ne hsc with h3 | h3 <;> rcases lt_or_gt_of_ne hsd with h4 | h4
    all_goals
      first
      | linarith
      | (dsimp [ba, bb, bc, bd]; simp [h1, h2, h3, h4, h1.asymm, h2.asymm, h3.asymm, h4.asymm])
  have hbool := four_sign_bool ba bb bc bd hnot
  have hsep1 : sep sd sc = sepB bd bc := sep_eq_sepB hsd hsc
  have hsep2 : sep sd sa = sepB bd ba := sep_eq_sepB hsd hsa
  have hsep3 : sep sd sb = sepB bd bb := sep_eq_sepB hsd hsb
  have hsep4 : sep sc (-sb) = sepB bc (!bb) := by rw [sep_eq_sepB hsc (neg_ne_zero.mpr hsb), hnb]
  have hsep5 : sep sa (-sc) = sepB ba (!bc) := by rw [sep_eq_sepB hsa (neg_ne_zero.mpr hsc), hnc]
  have hsep6 : sep sb (-sa) = sepB bb (!ba) := by rw [sep_eq_sepB hsb (neg_ne_zero.mpr hsa), hna]
  have hs1 : sameSign4 sd sa sb sc ↔ sameSign4B bd ba bb bc = true :=
    sameSign4_iff_bool hsd hsa hsb hsc
  have hs2 : sameSign4 sa sd (-sb) (-sc) ↔ sameSign4B ba bd (!bb) (!bc) = true := by
    rw [sameSign4_iff_bool hsa hsd (neg_ne_zero.mpr hsb) (neg_ne_zero.mpr hsc), hnb, hnc]
  have hs3 : sameSign4 sb (-sa) sd (-sc) ↔ sameSign4B bb (!ba) bd (!bc) = true := by
    rw [sameSign4_iff_bool hsb (neg_ne_zero.mpr hsa) hsd (neg_ne_zero.mpr hsc), hna, hnc]
  have hs4 : sameSign4 sc (-sa) (-sb) sd ↔ sameSign4B bc (!ba) (!bb) bd = true := by
    rw [sameSign4_iff_bool hsc (neg_ne_zero.mpr hsa) (neg_ne_zero.mpr hsb) hsd, hna, hnb]
  have hcond : (¬ sameSign4 sd sa sb sc ∧ ¬ sameSign4 sa sd (-sb) (-sc) ∧
      ¬ sameSign4 sb (-sa) sd (-sc) ∧ ¬ sameSign4 sc (-sa) (-sb) sd) ↔
      (!sameSign4B bd ba bb bc && !sameSign4B ba bd (!bb) (!bc) &&
       !sameSign4B bb (!ba) bd (!bc) && !sameSign4B bc (!ba) (!bb) bd) = true := by
    rw [hs1, hs2, hs3, hs4]
    cases sameSign4B bd ba bb bc <;> cases sameSign4B ba bd (!bb) (!bc) <;>
      cases sameSign4B bb (!ba) bd (!bc) <;> cases sameSign4B bc (!ba) (!bb) bd <;> simp
  rw [hsep1, hsep2, hsep3, hsep4, hsep5, hsep6]
  have hite : (if ¬ sameSign4 sd sa sb sc ∧ ¬ sameSign4 sa sd (-sb) (-sc) ∧
      ¬ sameSign4 sb (-sa) sd (-sc) ∧ ¬ sameSign4 sc (-sa) (-sb) sd then (1 : ℕ) else 0) =
      (if (!sameSign4B bd ba bb bc && !sameSign4B ba bd (!bb) (!bc) &&
       !sameSign4B bb (!ba) bd (!bc) && !sameSign4B bc (!ba) (!bb) bd) = true then 1 else 0) :=
    if_congr hcond rfl rfl
  simpa only [hite] using hbool

private lemma sep_symm (x y : ℝ) : sep x y = sep y x := by
  classical
  unfold sep
  exact if_congr (by tauto) rfl rfl

private lemma sep_neg_neg (x y : ℝ) : sep (-x) (-y) = sep x y := by
  classical
  unfold sep
  exact if_congr (by constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [right; left; right; left] <;>
    exact ⟨by linarith, by linarith⟩) rfl rfl

private lemma pair_filter_prod_eq_sep {p q u v : P} (huv : u ≠ v)
    (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v) (hpq : p ≠ q) :
    let T : Finset P := {p, q, u, v}
    (T.filter (fun r => 0 < side p q r)).card *
      (T.filter (fun r => side p q r < 0)).card = sep (side p q u) (side p q v) := by
  classical
  intro T
  have hpos_eq : T.filter (fun r => 0 < side p q r) =
      ({u, v} : Finset P).filter (fun r => 0 < side p q r) := by
    ext r
    simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩
      · rw [side_self_mid] at h; linarith
      · rw [side_self_right] at h; linarith
      · exact ⟨Or.inl rfl, h⟩
      · exact ⟨Or.inr rfl, h⟩
    · rintro ⟨rfl | rfl, h⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h⟩
  have hneg_eq : T.filter (fun r => side p q r < 0) =
      ({u, v} : Finset P).filter (fun r => side p q r < 0) := by
    ext r
    simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩
      · rw [side_self_mid] at h; linarith
      · rw [side_self_right] at h; linarith
      · exact ⟨Or.inl rfl, h⟩
      · exact ⟨Or.inr rfl, h⟩
    · rintro ⟨rfl | rfl, h⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h⟩
  rw [hpos_eq, hneg_eq]
  unfold sep
  have hcard2 : ∀ (P1 : P → Prop) [DecidablePred P1],
      (({u, v} : Finset P).filter P1).card = (if P1 u then 1 else 0) + (if P1 v then 1 else 0) := by
    intro P1 _
    rw [Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp [huv]
  rw [hcard2 (fun r => 0 < side p q r), hcard2 (fun r => side p q r < 0)]
  split_ifs <;> first | omega | tauto | linarith

private lemma exists_four_of_card_eq_four {α : Type*} [DecidableEq α] {T : Finset α}
    (hT : T.card = 4) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ T = {a, b, c, d} := by
  obtain ⟨a, T3, ha, rfl, h3⟩ := Finset.card_eq_succ.mp hT
  obtain ⟨b, T2, hb, rfl, h2⟩ := Finset.card_eq_succ.mp h3
  obtain ⟨c, T1, hc, rfl, h1⟩ := Finset.card_eq_succ.mp h2
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp h1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hc
  exact ⟨a, b, c, d, ha.1, ha.2.1, ha.2.2, hb.1, hb.2, hc, rfl⟩

private noncomputable def localScore (T : Finset P) : ℕ :=
  open Classical in
  ∑ p ∈ T, ∑ q ∈ T,
    (T.filter (fun r => 0 < side p q r)).card *
      (T.filter (fun r => side p q r < 0)).card

private lemma local_identity {A T : Finset P} (hGP : GeneralPosition A)
    (hTsub : T ⊆ A) (hT4 : T.card = 4) :
    2 * (open Classical in
      if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 1 else 0) +
    localScore T = 6 := by
  classical
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := exists_four_of_card_eq_four hT4
  have haA : a ∈ A := hTsub (by simp)
  have hbA : b ∈ A := hTsub (by simp)
  have hcA : c ∈ A := hTsub (by simp)
  have hdA : d ∈ A := hTsub (by simp)
  set sd := side a b c
  set sa := side d b c
  set sb := side a d c
  set sc := side a b d
  have hsd : sd ≠ 0 := side_ne_zero_of_gp hGP haA hbA hcA hab hac hbc
  have hsa : sa ≠ 0 := side_ne_zero_of_gp hGP hdA hbA hcA hbd.symm hcd.symm hbc
  have hsb : sb ≠ 0 := side_ne_zero_of_gp hGP haA hdA hcA had hac hcd.symm
  have hsc : sc ≠ 0 := side_ne_zero_of_gp hGP haA hbA hdA hab had hbd
  have hsum : sa + sb + sc = sd := side_bary_sum a b c d
  -- Identify the convex-position predicate on {a, b, c, d}
  have he_d : ({a, b, c, d} : Finset P).erase d = {a, b, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxd, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hxd
    · rintro (rfl | rfl | rfl)
      · exact ⟨had, Or.inl rfl⟩
      · exact ⟨hbd, Or.inr (Or.inl rfl)⟩
      · exact ⟨hcd, Or.inr (Or.inr (Or.inl rfl))⟩
  have he_a : ({a, b, c, d} : Finset P).erase a = {d, b, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxa, rfl | rfl | rfl | rfl⟩
      · exact absurd rfl hxa
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨had.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hac.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  have he_b : ({a, b, c, d} : Finset P).erase b = {a, d, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxb, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hxb
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hab, Or.inl rfl⟩
      · exact ⟨hbd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨hbc.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  have he_c : ({a, b, c, d} : Finset P).erase c = {a, b, d} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxc, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hxc
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hac, Or.inl rfl⟩
      · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
      · exact ⟨hcd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have hm_d : d ∈ convexHull ℝ ((({a, b, c, d} : Finset P).erase d : Finset P) : Set P) ↔
      sameSign4 sd sa sb sc := by
    rw [he_d, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    exact mem_convexHull_triple_iff hsd hsa hsb hsc
  have hm_a : a ∈ convexHull ℝ ((({a, b, c, d} : Finset P).erase a : Finset P) : Set P) ↔
      sameSign4 sa sd (-sb) (-sc) := by
    rw [he_a, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    have h1 : side d a c = -sb := side_swap_12 a d c
    have h2 : side d b a = -sc := side_swap_13 a b d
    rw [← h1, ← h2]
    exact mem_convexHull_triple_iff hsa hsd (by rw [h1]; exact neg_ne_zero.mpr hsb)
      (by rw [h2]; exact neg_ne_zero.mpr hsc)
  have hm_b : b ∈ convexHull ℝ ((({a, b, c, d} : Finset P).erase b : Finset P) : Set P) ↔
      sameSign4 sb (-sa) sd (-sc) := by
    rw [he_b, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    have h1 : side b d c = -sa := side_swap_12 d b c
    have h2 : side a d b = -sc := side_swap_23 a b d
    rw [← h1, ← h2]
    exact mem_convexHull_triple_iff hsb (by rw [h1]; exact neg_ne_zero.mpr hsa) hsd
      (by rw [h2]; exact neg_ne_zero.mpr hsc)
  have hm_c : c ∈ convexHull ℝ ((({a, b, c, d} : Finset P).erase c : Finset P) : Set P) ↔
      sameSign4 sc (-sa) (-sb) sd := by
    rw [he_c, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    have h1 : side c b d = -sa := side_swap_13 d b c
    have h2 : side a c d = -sb := side_swap_23 a d c
    rw [← h1, ← h2]
    exact mem_convexHull_triple_iff hsc (by rw [h1]; exact neg_ne_zero.mpr hsa)
      (by rw [h2]; exact neg_ne_zero.mpr hsb) hsd
  have hconv_iff : (∀ x ∈ ({a, b, c, d} : Finset P),
      x ∉ convexHull ℝ ((({a, b, c, d} : Finset P).erase x : Finset P) : Set P)) ↔
      (¬ sameSign4 sd sa sb sc ∧ ¬ sameSign4 sa sd (-sb) (-sc) ∧
       ¬ sameSign4 sb (-sa) sd (-sc) ∧ ¬ sameSign4 sc (-sa) (-sb) sd) := by
    rw [← hm_d, ← hm_a, ← hm_b, ← hm_c]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      exact ⟨h d (by simp), h a (by simp), h b (by simp), h c (by simp)⟩
    · rintro ⟨hd', ha', hb', hc'⟩ x (rfl | rfl | rfl | rfl) <;> assumption
  -- Expand localScore {a, b, c, d}
  have hdiag : ∀ x : P, (({a, b, c, d} : Finset P).filter (fun r => 0 < side x x r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side x x r < 0)).card = 0 := fun x => by
    simp [side_self_left]
  have hperm : ∀ (p q u v : P), ({a, b, c, d} : Finset P) = {p, q, u, v} →
      u ≠ v → p ≠ u → p ≠ v → q ≠ u → q ≠ v → p ≠ q →
      (({a, b, c, d} : Finset P).filter (fun r => 0 < side p q r)).card *
        (({a, b, c, d} : Finset P).filter (fun r => side p q r < 0)).card =
        sep (side p q u) (side p q v) := by
    intro p q u v heq huv hpu hpv hqu hqv hpq
    rw [heq]
    exact pair_filter_prod_eq_sep huv hpu hpv hqu hqv hpq
  have hterm_ab : (({a, b, c, d} : Finset P).filter (fun r => 0 < side a b r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side a b r < 0)).card = sep sd sc :=
    hperm a b c d rfl hcd hac had hbc hbd hab
  have hterm_ba : (({a, b, c, d} : Finset P).filter (fun r => 0 < side b a r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side b a r < 0)).card = sep sd sc := by
    rw [hperm b a c d (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp) hcd hbc hbd hac had hab.symm,
      side_swap_12 a b c, side_swap_12 a b d, sep_neg_neg]
  have hterm_bc : (({a, b, c, d} : Finset P).filter (fun r => 0 < side b c r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side b c r < 0)).card = sep sd sa := by
    rw [hperm b c a d (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp) had hab.symm hbd hac.symm hcd hbc,
      side_cyc a b c, side_cyc d b c]
  have hterm_cb : (({a, b, c, d} : Finset P).filter (fun r => 0 < side c b r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side c b r < 0)).card = sep sd sa := by
    rw [hperm c b a d (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp) had hac.symm hcd hab.symm hbd hbc.symm,
      side_swap_12 b c a, side_swap_12 b c d, sep_neg_neg, side_cyc a b c, side_cyc d b c]
  have hterm_ca : (({a, b, c, d} : Finset P).filter (fun r => 0 < side c a r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side c a r < 0)).card = sep sd sb := by
    rw [hperm c a b d (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp) hbd hbc.symm hcd hab had hac.symm,
      show side c a b = sd from by unfold sd side; ring,
      show side c a d = sb from by unfold sb side; ring]
  have hterm_ac : (({a, b, c, d} : Finset P).filter (fun r => 0 < side a c r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side a c r < 0)).card = sep sd sb := by
    rw [hperm a c b d (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp) hbd hab had hbc.symm hcd hac,
      side_swap_12 c a b, side_swap_12 c a d, sep_neg_neg,
      show side c a b = sd from by unfold sd side; ring,
      show side c a d = sb from by unfold sb side; ring]
  have hterm_ad : (({a, b, c, d} : Finset P).filter (fun r => 0 < side a d r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side a d r < 0)).card = sep sc (-sb) := by
    rw [hperm a d b c (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp) hbc hab hac hbd.symm hcd.symm had,
      side_swap_23 a b d, show side a d c = sb from rfl, ← sep_neg_neg, neg_neg]
  have hterm_da : (({a, b, c, d} : Finset P).filter (fun r => 0 < side d a r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side d a r < 0)).card = sep sc (-sb) := by
    rw [hperm d a b c (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp) hbc hbd.symm hcd.symm hab hac had.symm,
      side_swap_12 a d b, side_swap_12 a d c, side_swap_23 a b d, neg_neg]
  have hterm_bd : (({a, b, c, d} : Finset P).filter (fun r => 0 < side b d r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side b d r < 0)).card = sep sa (-sc) := by
    rw [hperm b d a c (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp) hac hab.symm hbc had.symm hcd.symm hbd,
      show side b d a = sc from by unfold sc side; ring,
      show side b d c = -sa from side_swap_12 d b c, sep_symm, ← sep_neg_neg, neg_neg]
  have hterm_db : (({a, b, c, d} : Finset P).filter (fun r => 0 < side d b r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side d b r < 0)).card = sep sa (-sc) := by
    rw [hperm d b a c (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp) hac had.symm hcd.symm hab.symm hbc hbd.symm,
      side_swap_12 b d a, side_swap_12 b d c,
      show side b d a = sc from by unfold sc side; ring,
      show side b d c = -sa from side_swap_12 d b c, neg_neg, sep_symm]
  have hterm_cd : (({a, b, c, d} : Finset P).filter (fun r => 0 < side c d r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side c d r < 0)).card = sep sb (-sa) := by
    rw [hperm c d a b (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp) hab hac.symm hbc.symm had.symm hbd.symm hcd,
      show side c d a = -sb from by unfold sb side; ring,
      show side c d b = sa from by unfold sa side; ring, ← sep_neg_neg, neg_neg]
  have hterm_dc : (({a, b, c, d} : Finset P).filter (fun r => 0 < side d c r)).card *
      (({a, b, c, d} : Finset P).filter (fun r => side d c r < 0)).card = sep sb (-sa) := by
    rw [hperm d c a b (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp) hab had.symm hbd.symm hac.symm hbc.symm hcd.symm,
      side_swap_12 c d a, side_swap_12 c d b,
      show side c d a = -sb from by unfold sb side; ring,
      show side c d b = sa from by unfold sa side; ring, neg_neg]
  have hscore_eq : localScore {a, b, c, d} =
      2 * (sep sd sc + sep sd sa + sep sd sb + sep sc (-sb) + sep sa (-sc) + sep sb (-sa)) := by
    unfold localScore
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
      Finset.sum_singleton, hab, hac, had, hbc, hbd, hcd, not_false_eq_true, and_self]
    rw [hdiag a, hdiag b, hdiag c, hdiag d, hterm_ab, hterm_ba, hterm_bc, hterm_cb,
      hterm_ca, hterm_ac, hterm_ad, hterm_da, hterm_bd, hterm_db, hterm_cd, hterm_dc]
    ring
  rw [hscore_eq, if_congr hconv_iff rfl rfl]
  exact four_sign_identity hsa hsb hsc hsd hsum

private noncomputable def quadSet (B : Finset P) : Finset ((P × P) × (P × P)) :=
  open Classical in
  ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun q =>
    0 < side q.1.1 q.1.2 q.2.1 ∧ side q.1.1 q.1.2 q.2.2 < 0

private lemma card_quadSet (B : Finset P) :
    (quadSet B).card = localScore B := by
  classical
  unfold quadSet localScore
  have hfib := Finset.card_eq_sum_card_fiberwise (s := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
      (fun q : (P × P) × (P × P) => 0 < side q.1.1 q.1.2 q.2.1 ∧ side q.1.1 q.1.2 q.2.2 < 0))
      (t := B ×ˢ B) (f := Prod.fst) (fun q hq => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact hq.1.1)
  rw [hfib, Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    obtain ⟨⟨⟨_, ⟨hr, hs⟩⟩, ⟨hpos, hneg⟩⟩, hfst⟩ := hx
    rw [hfst] at hpos hneg
    exact ⟨⟨hr, hpos⟩, ⟨hs, hneg⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter] at hx₁ hx₂
    exact Prod.ext (hx₁.2.trans hx₂.2.symm) heq
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_filter] at hy
    refine ⟨((p, q), y), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨⟨hp, hq⟩, ⟨hy.1.1, hy.2.1⟩⟩, ⟨hy.1.2, hy.2.2⟩⟩, trivial⟩

private lemma solve_H1 : OMA.R_wp_crossing_number_R1.H1 := by
  classical
  intro A hGP
  have hquad_A :
      (∑ p ∈ A, ∑ q ∈ A,
        (A.filter (fun r => 0 < side p q r)).card *
          (A.filter (fun r => side p q r < 0)).card) =
      ∑ T ∈ A.powersetCard 4, localScore T := by
    have h1 : (∑ p ∈ A, ∑ q ∈ A,
        (A.filter (fun r => 0 < side p q r)).card *
          (A.filter (fun r => side p q r < 0)).card) = (quadSet A).card :=
      (card_quadSet A).symm
    rw [h1]
    have hmaps : ∀ q ∈ quadSet A,
        ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset P) ∈ A.powersetCard 4 := by
      intro q hq
      unfold quadSet at hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨⟨hpA, hqA⟩, ⟨hrA, hsA⟩⟩, ⟨hpos, hneg⟩⟩ := hq
      have hpq : q.1.1 ≠ q.1.2 := fun h => by rw [h, side_self_left] at hpos; linarith
      have hpr : q.1.1 ≠ q.2.1 := fun h => by rw [← h, side_self_mid] at hpos; linarith
      have hqr : q.1.2 ≠ q.2.1 := fun h => by rw [← h, side_self_right] at hpos; linarith
      have hps : q.1.1 ≠ q.2.2 := fun h => by rw [← h, side_self_mid] at hneg; linarith
      have hqs : q.1.2 ≠ q.2.2 := fun h => by rw [← h, side_self_right] at hneg; linarith
      have hrs : q.2.1 ≠ q.2.2 := fun h => by rw [h] at hpos; linarith
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hrs]
        · simp [hqr, hqs]
        · simp [hpq, hpr, hps]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_powersetCard] at hT
    rw [← card_quadSet T]
    congr 1
    ext q
    unfold quadSet
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨_, hside⟩, hTeq⟩
      have hmem : ∀ x ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset P), x ∈ T := by
        rw [hTeq]; exact fun _ hx => hx
      exact ⟨⟨⟨hmem _ (by simp), hmem _ (by simp)⟩, ⟨hmem _ (by simp), hmem _ (by simp)⟩⟩, hside⟩
    · rintro ⟨⟨⟨hpT, hqT⟩, ⟨hrT, hsT⟩⟩, ⟨hpos, hneg⟩⟩
      have hpq : q.1.1 ≠ q.1.2 := fun h => by rw [h, side_self_left] at hpos; linarith
      have hpr : q.1.1 ≠ q.2.1 := fun h => by rw [← h, side_self_mid] at hpos; linarith
      have hqr : q.1.2 ≠ q.2.1 := fun h => by rw [← h, side_self_right] at hpos; linarith
      have hps : q.1.1 ≠ q.2.2 := fun h => by rw [← h, side_self_mid] at hneg; linarith
      have hqs : q.1.2 ≠ q.2.2 := fun h => by rw [← h, side_self_right] at hneg; linarith
      have hrs : q.2.1 ≠ q.2.2 := fun h => by rw [h] at hpos; linarith
      have hsubT : ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset P) ⊆ T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard4 : ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset P).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hrs]
        · simp [hqr, hqs]
        · simp [hpq, hpr, hps]
      refine ⟨⟨⟨⟨hT.1 hpT, hT.1 hqT⟩, ⟨hT.1 hrT, hT.1 hsT⟩⟩, ⟨hpos, hneg⟩⟩, ?_⟩
      exact Finset.eq_of_subset_of_card_le hsubT (by rw [hcard4, hT.2])
  have hrect : 2 * rectCross A =
      ∑ T ∈ A.powersetCard 4,
        2 * (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 1 else 0) := by
    unfold rectCross
    rw [Finset.card_filter, Finset.mul_sum]
  rw [hrect, hquad_A, ← Finset.sum_add_distrib]
  have hsum6 : ∑ T ∈ A.powersetCard 4,
      (2 * (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 1 else 0) +
        localScore T) = ∑ _T ∈ A.powersetCard 4, 6 := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_powersetCard] at hT
    exact local_identity hGP hT.1 hT.2
  rw [hsum6, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]

end WpCrossingNumberH1

theorem OMA.solution : OMA.R_wp_crossing_number_R1.H1 := WpCrossingNumberH1.solve_H1
