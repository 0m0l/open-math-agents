import OMAReductions.R_oeis_a058914_R1_H2_R1

/-!
Confinement of fixed points by monotonicity,
rational evaluations, and a compactness argument.
-/

open Set

private theorem oma058_inv_left
    (f : ℝ → ℝ)
    (left : ∀ x ∈ Icc (0 : ℝ) 1,
      f (x / (x + 1)) = f x / 2)
    (x : ℝ)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    x / (1 - x) ∈ Icc (0 : ℝ) 1 ∧
      f x = f (x / (1 - x)) / 2 := by
  have hp : 0 < 1 - x := by
    linarith [hx.2]
  have hm : x / (1 - x) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 hp.le,
      (div_le_iff₀ hp).2 (by linarith [hx.2])⟩
  refine ⟨hm, ?_⟩
  have hd : 0 < x / (1 - x) + 1 := by
    linarith [hm.1]
  have he :
      (x / (1 - x)) / (x / (1 - x) + 1) = x := by
    apply (div_eq_iff hd.ne').2
    field_simp [hp.ne'] <;> ring
  simpa only [he] using left _ hm

private theorem oma058_range
    (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (left : ∀ x ∈ Icc (0 : ℝ) 1,
      f (x / (x + 1)) = f x / 2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1,
      f (1 - x) = 1 - f x) :
    ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ 1 := by
  obtain ⟨m, hm, hmax⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_isMaxOn
      ⟨0, by norm_num⟩ hf
  have hupper : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ f m :=
    hmax
  have hlower : ∀ t ∈ Icc (0 : ℝ) 1, 1 - f m ≤ f t := by
    intro t ht
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith only [hupper (1 - t) ht', refl t ht]
  have hmle : f m ≤ 1 := by
    by_contra! hbad
    by_cases h : m ≤ (1 / 2 : ℝ)
    · obtain ⟨hu, he⟩ :=
        oma058_inv_left f left m ⟨hm.1, h⟩
      linarith only [he, hupper _ hu, hbad]
    · have hm' : 1 - m ∈ Icc (0 : ℝ) (1 / 2) :=
        ⟨by linarith [hm.2], by linarith⟩
      obtain ⟨hu, he⟩ :=
        oma058_inv_left f left (1 - m) hm'
      linarith only [he, hlower _ hu, refl m hm, hbad]
  intro x hx
  exact ⟨by linarith only [hlower x hx, hmle],
    le_trans (hupper x hx) hmle⟩

private theorem oma058_mono
    (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (left : ∀ x ∈ Icc (0 : ℝ) 1,
      f (x / (x + 1)) = f x / 2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1,
      f (1 - x) = 1 - f x) :
    ∀ a ∈ Icc (0 : ℝ) 1,
      ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → f a ≤ f b := by
  have hrange := oma058_range f hf left refl
  have approx (n : ℕ) :
      ∀ a ∈ Icc (0 : ℝ) 1,
        ∀ b ∈ Icc (0 : ℝ) 1,
          a ≤ b → f a ≤ f b + (1 / 2 : ℝ)^n := by
    induction n with
    | zero =>
      intro a ha b hb hab
      rw [pow_zero]
      linarith only [(hrange a ha).2, (hrange b hb).1]
    | succ n ih =>
      have hleft :
          ∀ a ∈ Icc (0 : ℝ) (1 / 2),
            ∀ b ∈ Icc (0 : ℝ) (1 / 2),
              a ≤ b → f a ≤ f b + (1 / 2 : ℝ)^(n + 1) := by
        intro a ha b hb hab
        obtain ⟨ha', hea⟩ := oma058_inv_left f left a ha
        obtain ⟨hb', heb⟩ := oma058_inv_left f left b hb
        have hpa : 0 < 1 - a := by linarith [ha.2]
        have hpb : 0 < 1 - b := by linarith [hb.2]
        have huv : a / (1 - a) ≤ b / (1 - b) := by
          apply (div_le_div_iff₀ hpa hpb).2
          nlinarith only [hab]
        have hh := ih _ ha' _ hb' huv
        rw [pow_succ]
        linarith only [hea, heb, hh]
      intro a ha b hb hab
      by_cases hbhalf : b ≤ (1 / 2 : ℝ)
      · exact hleft a ⟨ha.1, hab.trans hbhalf⟩
          b ⟨hb.1, hbhalf⟩ hab
      · by_cases hahalf : a ≤ (1 / 2 : ℝ)
        · obtain ⟨hu, hea⟩ :=
            oma058_inv_left f left a ⟨ha.1, hahalf⟩
          have hbr : 1 - b ∈ Icc (0 : ℝ) (1 / 2) :=
            ⟨by linarith [hb.2], by linarith⟩
          obtain ⟨hv, heb⟩ :=
            oma058_inv_left f left (1 - b) hbr
          have hp : 0 ≤ (1 / 2 : ℝ)^(n + 1) := by
            positivity
          linarith only [hea, heb, refl b hb,
            (hrange _ hu).2, (hrange _ hv).2, hp]
        · have har : 1 - a ∈ Icc (0 : ℝ) (1 / 2) :=
            ⟨by linarith [ha.2], by linarith⟩
          have hbr : 1 - b ∈ Icc (0 : ℝ) (1 / 2) :=
            ⟨by linarith [hb.2], by linarith⟩
          have hh := hleft (1 - b) hbr (1 - a) har
            (by linarith only [hab])
          linarith only [hh, refl a ha, refl b hb]
  intro a ha b hb hab
  by_contra! h
  obtain ⟨n, hn⟩ :=
    exists_pow_lt_of_lt_one
      (show 0 < f a - f b by linarith)
      (show (1 / 2 : ℝ) < 1 by norm_num)
  linarith only [approx n a ha b hb hab, hn]

private theorem oma058_quarter_preimage
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 5)) :
    t / (1 - t) ∈ Icc (0 : ℝ) (1 / 4) := by
  have hp : 0 < 1 - t := by linarith [ht.2]
  exact ⟨div_nonneg ht.1 hp.le,
    (div_le_iff₀ hp).2 (by linarith [ht.2])⟩

private theorem oma058_barrier_step
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 5)) :
    t / (1 - t) / (2 - t / (1 - t)) / 2 ≤ t / (2 - t) ∧
      (0 < t →
        t / (1 - t) / (2 - t / (1 - t)) / 2 < t / (2 - t)) := by
  have hu := oma058_quarter_preimage t ht
  have hd₁ : 1 - t ≠ 0 := by linarith [ht.2]
  have hd₂ : 2 - t / (1 - t) ≠ 0 := by
    linarith [hu.2]
  have hd₃ : 2 - 3 * t ≠ 0 := by
    linarith [ht.2]
  have he :
      t / (1 - t) / (2 - t / (1 - t)) / 2 =
        t / (2 * (2 - 3 * t)) := by
    field_simp [hd₁, hd₂, hd₃] <;> ring
  have hp : 0 < 2 * (2 - 3 * t) := by linarith [ht.2]
  have hq : 0 < 2 - t := by linarith [ht.2]
  constructor
  · rw [he]
    apply (div_le_div_iff₀ hp hq).2
    have hh := mul_nonneg ht.1
      (show 0 ≤ 2 - 5 * t by linarith [ht.2])
    nlinarith only [hh]
  · intro hpos
    rw [he]
    apply (div_lt_div_iff₀ hp hq).2
    have hh := mul_pos hpos
      (show 0 < 2 - 5 * t by linarith [ht.2])
    nlinarith only [hh]

private theorem oma058_small_barrier
    (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (left : ∀ x ∈ Icc (0 : ℝ) 1,
      f (x / (x + 1)) = f x / 2)
    (hmono : ∀ a ∈ Icc (0 : ℝ) 1,
      ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → f a ≤ f b)
    (v14 : f (1 / 4) = 1 / 8)
    (v29 : f (2 / 9) = 3 / 32) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4),
      0 < t → f t < t / (2 - t) := by
  have hbase :
      ∀ t ∈ Icc (1 / 5 : ℝ) (1 / 4),
        f t < t / (2 - t) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hp : 0 < 2 - t := by linarith [ht.2]
    by_cases h : t ≤ (2 / 9 : ℝ)
    · have hh := hmono t ht' (2 / 9) (by norm_num) h
      have hl : (1 / 9 : ℝ) ≤ t / (2 - t) :=
        (le_div_iff₀ hp).2 (by linarith [ht.1])
      linarith only [hh, hl, v29]
    · have hh := hmono t ht' (1 / 4) (by norm_num) ht.2
      have hl : (1 / 8 : ℝ) < t / (2 - t) :=
        (lt_div_iff₀ hp).2 (by linarith)
      linarith only [hh, hl, v14]
  have hfc : ContinuousOn f (Icc (0 : ℝ) (1 / 4)) := by
    apply hf.mono
    intro t ht
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hgc : ContinuousOn (fun t : ℝ => t / (2 - t))
      (Icc (0 : ℝ) (1 / 4)) := by
    apply continuousOn_id.div
      (continuousOn_const.sub continuousOn_id)
    intro t ht
    change 2 - t ≠ 0
    linarith [ht.2]
  obtain ⟨m, hm, hmax⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (1 / 4))).exists_isMaxOn
      ⟨0, by norm_num⟩ (hfc.sub hgc)
  have hmax' :
      ∀ t ∈ Icc (0 : ℝ) (1 / 4),
        f t - t / (2 - t) ≤ f m - m / (2 - m) :=
    hmax
  have hmle : f m - m / (2 - m) ≤ 0 := by
    by_contra! hbad
    by_cases h : (1 / 5 : ℝ) ≤ m
    · linarith only [hbase m ⟨h, hm.2⟩, hbad]
    · have hm5 : m ∈ Icc (0 : ℝ) (1 / 5) :=
        ⟨hm.1, le_of_lt (lt_of_not_ge h)⟩
      have hu := oma058_quarter_preimage m hm5
      have he := (oma058_inv_left f left m
        ⟨hm.1, by linarith [hm.2]⟩).2
      have hg := (oma058_barrier_step m hm5).1
      have hh := hmax' _ hu
      linarith only [he, hg, hh, hbad]
  have hsmall :
      ∀ t ∈ Icc (0 : ℝ) (1 / 4), f t ≤ t / (2 - t) := by
    intro t ht
    linarith only [hmax' t ht, hmle]
  intro t ht htpos
  by_cases h : (1 / 5 : ℝ) ≤ t
  · exact hbase t ⟨h, ht.2⟩
  · have ht5 : t ∈ Icc (0 : ℝ) (1 / 5) :=
      ⟨ht.1, le_of_lt (lt_of_not_ge h)⟩
    have hu := oma058_quarter_preimage t ht5
    have he := (oma058_inv_left f left t
      ⟨ht.1, by linarith [ht.2]⟩).2
    have hg := (oma058_barrier_step t ht5).2 htpos
    linarith only [he, hg, hsmall _ hu]

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a058914_R1_H2_R1.H1 := by
  intro f hf left refl x hx hirr hfix
  have hmono := oma058_mono f hf left refl
  have Lval (a b c : ℝ)
      (ha : a ∈ Icc (0 : ℝ) 1)
      (hab : a / (a + 1) = b)
      (hc : f a = c) :
      f b = c / 2 := by
    simpa only [hab, hc] using left a ha
  have Rval (a b c : ℝ)
      (ha : a ∈ Icc (0 : ℝ) 1)
      (hab : 1 - a = b)
      (hc : f a = c) :
      f b = 1 - c := by
    simpa only [hab, hc] using refl a ha
  have vhalf : f (1 / 2) = 1 / 2 := by
    have hh := refl (1 / 2) (by norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hh
    linarith only [hh]
  have v13 : f (1 / 3) = 1 / 4 := by
    have hh := Lval (1 / 2) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) vhalf
    linarith only [hh]
  have v14 : f (1 / 4) = 1 / 8 := by
    have hh := Lval (1 / 3) (1 / 4) (1 / 4)
      (by norm_num) (by norm_num) v13
    linarith only [hh]
  have v23 : f (2 / 3) = 3 / 4 := by
    have hh := Rval (1 / 3) (2 / 3) (1 / 4)
      (by norm_num) (by norm_num) v13
    linarith only [hh]
  have v25 : f (2 / 5) = 3 / 8 := by
    have hh := Lval (2 / 3) (2 / 5) (3 / 4)
      (by norm_num) (by norm_num) v23
    linarith only [hh]
  have v35 : f (3 / 5) = 5 / 8 := by
    have hh := Rval (2 / 5) (3 / 5) (3 / 8)
      (by norm_num) (by norm_num) v25
    linarith only [hh]
  have v38 : f (3 / 8) = 5 / 16 := by
    have hh := Lval (3 / 5) (3 / 8) (5 / 8)
      (by norm_num) (by norm_num) v35
    linarith only [hh]
  have v34 : f (3 / 4) = 7 / 8 := by
    have hh := Rval (1 / 4) (3 / 4) (1 / 8)
      (by norm_num) (by norm_num) v14
    linarith only [hh]
  have v37 : f (3 / 7) = 7 / 16 := by
    have hh := Lval (3 / 4) (3 / 7) (7 / 8)
      (by norm_num) (by norm_num) v34
    linarith only [hh]
  have v310 : f (3 / 10) = 7 / 32 := by
    have hh := Lval (3 / 7) (3 / 10) (7 / 16)
      (by norm_num) (by norm_num) v37
    linarith only [hh]
  have v710 : f (7 / 10) = 25 / 32 := by
    have hh := Rval (3 / 10) (7 / 10) (7 / 32)
      (by norm_num) (by norm_num) v310
    linarith only [hh]
  have v717 : f (7 / 17) = 25 / 64 := by
    have hh := Lval (7 / 10) (7 / 17) (25 / 32)
      (by norm_num) (by norm_num) v710
    linarith only [hh]
  have v27 : f (2 / 7) = 3 / 16 := by
    have hh := Lval (2 / 5) (2 / 7) (3 / 8)
      (by norm_num) (by norm_num) v25
    linarith only [hh]
  have v57 : f (5 / 7) = 13 / 16 := by
    have hh := Rval (2 / 7) (5 / 7) (3 / 16)
      (by norm_num) (by norm_num) v27
    linarith only [hh]
  have v512 : f (5 / 12) = 13 / 32 := by
    have hh := Lval (5 / 7) (5 / 12) (13 / 16)
      (by norm_num) (by norm_num) v57
    linarith only [hh]
  have v29 : f (2 / 9) = 3 / 32 := by
    have hh := Lval (2 / 7) (2 / 9) (3 / 16)
      (by norm_num) (by norm_num) v27
    linarith only [hh]
  have hsmall := oma058_small_barrier f hf left hmono v14 v29
  have hx01 : x ∈ Icc (0 : ℝ) 1 :=
    ⟨hx.1.le, by linarith [hx.2]⟩
  have hlower : (5 / 12 : ℝ) ≤ x := by
    by_contra! hbad
    by_cases h₁ : x ≤ (1 / 4 : ℝ)
    · have hh := hsmall x ⟨hx.1.le, h₁⟩ hx.1
      have hp : 0 < 2 - x := by linarith [hx.2]
      have hg : x / (2 - x) < x := by
        apply (div_lt_iff₀ hp).2
        have hp' := mul_pos hx.1
          (show 0 < 1 - x by linarith [hx.2])
        nlinarith only [hp']
      linarith only [hh, hg, hfix]
    by_cases h₂ : x ≤ (1 / 3 : ℝ)
    · have hh := hmono x hx01 (1 / 3) (by norm_num) h₂
      linarith only [hh, v13, hfix, lt_of_not_ge h₁]
    by_cases h₃ : x ≤ (3 / 8 : ℝ)
    · have hh := hmono x hx01 (3 / 8) (by norm_num) h₃
      linarith only [hh, v38, hfix, lt_of_not_ge h₂]
    by_cases h₄ : x ≤ (2 / 5 : ℝ)
    · have hh := hmono x hx01 (2 / 5) (by norm_num) h₄
      linarith only [hh, v25, hfix, lt_of_not_ge h₃]
    by_cases h₅ : x ≤ (7 / 17 : ℝ)
    · have hh := hmono x hx01 (7 / 17) (by norm_num) h₅
      linarith only [hh, v717, hfix, lt_of_not_ge h₄]
    have hh := hmono x hx01 (5 / 12) (by norm_num) hbad.le
    linarith only [hh, v512, hfix, lt_of_not_ge h₅]
  have hupper : x ≤ (3 / 7 : ℝ) := by
    by_contra! hbad
    let y : ℝ := x / (1 - x)
    let z : ℝ := 1 - y
    have hp : 0 < 1 - x := by linarith [hx.2]
    obtain ⟨hy, hfy⟩ :=
      oma058_inv_left f left x ⟨hx.1.le, hx.2.le⟩
    have hy' : y ∈ Icc (0 : ℝ) 1 := hy
    have hfy' : f x = f y / 2 := hfy
    have hylt : y < 1 := by
      dsimp [y]
      exact (div_lt_iff₀ hp).2 (by linarith [hx.2])
    have hyle : (3 / 4 : ℝ) ≤ y := by
      dsimp [y]
      exact (le_div_iff₀ hp).2 (by linarith only [hbad])
    have hzpos : 0 < z := by
      dsimp [z]
      linarith only [hylt]
    have hzle : z ≤ (1 / 4 : ℝ) := by
      dsimp [z]
      linarith only [hyle]
    have hsz := hsmall z ⟨hzpos.le, hzle⟩ hzpos
    have hsym : f z = 1 - f y := refl y hy'
    have hymul : y * (1 - x) = x := by
      dsimp [y]
      exact div_mul_cancel₀ _ hp.ne'
    have hg : z / (2 - z) = 1 - 2 * x := by
      apply (div_eq_iff
        (show 2 - z ≠ 0 by linarith only [hzle])).2
      dsimp [z]
      nlinarith only [hymul]
    rw [hg] at hsz
    linarith only [hsz, hsym, hfy', hfix]
  exact ⟨hlower, hupper⟩
