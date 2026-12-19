import OMAStatements.S_mo_472428

open OMA.S_mo_472428

theorem OMA.solution : type_of% @OMA.S_mo_472428.main := by
  classical
  intro n lo hi o d hbox hd
  let dot := fun v : Vertex n => ∑ i, (point lo hi v i - o i) * d i
  let f := fun (v : Vertex n) (t : ℝ) => normSq (fun i => point lo hi v i - ray o d t i)
  have expand (v : Vertex n) (t : ℝ) :
      f v t = normSq (fun i => point lo hi v i - o i) - 2*t*dot v + t^2 := by
    unfold f normSq dot
    simp only [ray]
    calc
      _ = ∑ i, ((point lo hi v i - o i)^2 - (2*t)*((point lo hi v i-o i)*d i) + t^2*(d i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        unfold normSq at hd
        rw [hd]
        ring
  have atmin (v : Vertex n) : f v (max 0 (dot v)) = distanceSq lo hi o d v := by
    rw [expand]
    change _ = normSq (fun i => point lo hi v i - o i) - (max 0 (dot v))^2
    rcases le_total (dot v) 0 with h|h
    · rw [max_eq_left h]; ring
    · rw [max_eq_right h]; ring
  have lower (v : Vertex n) (t : ℝ) (ht : 0 ≤ t) : distanceSq lo hi o d v ≤ f v t := by
    rw [← atmin, expand, expand]
    rcases le_total (dot v) 0 with h|h
    · rw [max_eq_left h]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht h, sq_nonneg t]
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (t-dot v)]
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact ⟨⟨max 0 (dot v), le_max_left _ _, (atmin v).symm⟩, by
      rintro r ⟨t, ht, rfl⟩
      exact lower v t ht⟩
  · intro k p hk
    let cuts := breakpointTimes lo hi o d k
    let time := fun i : Fin n => ((lo i + hi i)/2 - o i)/d i
    have count : cuts.card ≤ n-k := by
      unfold cuts breakpointTimes
      apply Finset.card_image_le.trans
      calc
        _ ≤ (Finset.range (n-k)).card := by
          apply Finset.card_le_card_of_injOn (fun i : Fin n => i.val-k)
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_coe, Finset.mem_range]
            have := i.isLt
            omega
          · intro i hi j hj eq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            apply Fin.ext
            change i.val-k = j.val-k at eq
            omega
        _ = _ := Finset.card_range _
    have pref (t : ℝ) : agreesOnPrefix k p (choiceAt lo hi o d k p t) := by
      intro i hi
      simp [choiceAt, hi]
    have sample (t : ℝ) (ht : 0 ≤ t) : ∃ s ∈ samples cuts, 0 < s ∧
        ∀ b ∈ cuts, (b ≤ t ∧ b < s) ∨ (t < b ∧ s < b) := by
      let L := (insert 0 cuts).filter (· ≤ t)
      have hL : L.Nonempty := ⟨0, by simp [L, ht]⟩
      let a := L.max' hL
      have ha := Finset.mem_filter.mp (Finset.max'_mem L hL)
      have ha0 : 0 ≤ a := Finset.le_max' L 0 (by simp [L, ht])
      have late (b : ℝ) (hb : b ∈ cuts) (hab : a < b) : t < b := by
        by_contra! h
        exact (not_lt_of_ge (Finset.le_max' L b (by simp [L, hb, h]))) hab
      let R := cuts.filter (a < ·)
      by_cases hR : R.Nonempty
      · let b := R.min' hR
        have hb := Finset.mem_filter.mp (Finset.min'_mem R hR)
        refine ⟨(a+b)/2, ?_, by linarith [hb.2], ?_⟩
        · unfold samples
          exact Finset.mem_image.mpr ⟨a, ha.1, dif_pos hR⟩
        · intro c hc
          by_cases hac : a < c
          · have hbc : b ≤ c := Finset.min'_le R c (by simp [R, hc, hac])
            exact Or.inr ⟨late c hc hac, by linarith [hb.2]⟩
          · exact Or.inl ⟨le_trans (le_of_not_gt hac) ha.2, by linarith [hb.2]⟩
      · refine ⟨a+1, ?_, by linarith, ?_⟩
        · unfold samples
          exact Finset.mem_image.mpr ⟨a, ha.1, dif_neg hR⟩
        · intro c hc
          have hac : c ≤ a := le_of_not_gt (fun h => hR ⟨c, by simp [R, hc, h]⟩)
          exact Or.inl ⟨hac.trans ha.2, by linarith⟩
    have dominates (w : Vertex n) (hw : agreesOnPrefix k p w) :
        ∃ v ∈ shortlist lo hi o d k p, distanceSq lo hi o d v ≤ distanceSq lo hi o d w := by
      let t := max 0 (dot w)
      have ht : 0 ≤ t := le_max_left _ _
      obtain ⟨s, hs, hs0, hcross⟩ := sample t ht
      let v := choiceAt lo hi o d k p s
      refine ⟨v, Finset.mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
      calc
        _ ≤ f v t := lower v t ht
        _ ≤ f w t := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hik : i.val < k
          · have hvw : v i = w i := (pref s i hik).trans (hw i hik).symm
            simp [point, hvw]
          · let m := (lo i + hi i)/2
            have signs : (m ≤ ray o d s i → m ≤ ray o d t i) ∧
                (ray o d s i < m → ray o d t i ≤ m) := by
              by_cases hdi : d i = 0
              · simp [ray, hdi]
                exact fun h => h.le
              have he : time i * d i = m - o i := by
                dsimp [time, m]; field_simp
              have side : (time i ≤ t ∧ time i < s) ∨ (t < time i ∧ s < time i) := by
                by_cases hp : 0 < time i
                · exact hcross _ (Finset.mem_image.mpr ⟨i, by simp [hik, Nat.le_of_not_gt hik, hdi, hp, time], rfl⟩)
                · exact Or.inl ⟨(le_of_not_gt hp).trans ht, lt_of_le_of_lt (le_of_not_gt hp) hs0⟩
              rcases lt_or_gt_of_ne hdi with hn|hp
              · rcases side with ⟨ht',hs'⟩|⟨ht',hs'⟩
                · have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') hn.le
                  have h2 := mul_neg_of_pos_of_neg (sub_pos.mpr hs') hn
                  unfold ray
                  constructor <;> intro h <;> nlinarith
                · have h1 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht'.le) hn.le
                  have h2 := mul_pos_of_neg_of_neg (sub_neg.mpr hs') hn
                  unfold ray
                  constructor <;> intro h <;> nlinarith
              · rcases side with ⟨ht',hs'⟩|⟨ht',hs'⟩
                · have h1 := mul_nonneg (sub_nonneg.mpr ht') hp.le
                  have h2 := mul_pos (sub_pos.mpr hs') hp
                  unfold ray
                  constructor <;> intro h <;> nlinarith
                · have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht'.le) hp.le
                  have h2 := mul_neg_of_neg_of_pos (sub_neg.mpr hs') hp
                  unfold ray
                  constructor <;> intro h <;> nlinarith
            by_cases h : m ≤ ray o d s i
            · have hh := signs.1 h
              have hv : v i = true := by simp [v, choiceAt, hik, show (lo i + hi i)/2 ≤ ray o d s i from h]
              cases hwv : w i <;> simp [point, hv, hwv]
              nlinarith [mul_nonneg (sub_nonneg.mpr (hbox i).1.le) (show 0 ≤ 2*ray o d t i-lo i-hi i by dsimp [m] at hh; linarith)]
            · have hh := signs.2 (lt_of_not_ge h)
              have hv : v i = false := by simp [v, choiceAt, hik, show ¬ (lo i + hi i)/2 ≤ ray o d s i from h]
              cases hwv : w i <;> simp [point, hv, hwv]
              nlinarith [mul_nonneg (sub_nonneg.mpr (hbox i).1.le) (show 0 ≤ lo i+hi i-2*ray o d t i by dsimp [m] at hh; linarith)]
        _ = _ := atmin w
    refine ⟨?_, ?_, ?_⟩
    · unfold shortlist samples
      apply Finset.card_image_le.trans
      apply Finset.card_image_le.trans
      exact (Finset.card_insert_le 0 cuts).trans (by omega)
    · intro v hv
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
      exact pref t
    · obtain ⟨v, hv, _⟩ := dominates p (fun _ _ => rfl)
      obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (shortlist lo hi o d k p) (distanceSq lo hi o d) ⟨v,hv⟩
      exact ⟨u, hu, fun w hw => by
        obtain ⟨z,hz,hle⟩ := dominates w hw
        exact (hmin z hz).trans hle⟩
  · intro k p v hv w
    have split (i : Fin n) : agreesOnPrefix (i.val+1) (nextPrefix v i) w ↔
        w i ≠ v i ∧ ∀ j : Fin n, j < i → w j = v j := by
      constructor
      · intro h
        have he := h i (by omega)
        simp [nextPrefix] at he
        refine ⟨by cases hv : v i <;> simp_all, ?_⟩
        intro j hj
        have hh := h j (by exact Nat.lt_succ_of_lt hj)
        simpa [nextPrefix, Function.update_of_ne (ne_of_lt hj)] using hh
      · rintro ⟨h, hh⟩ j hj
        by_cases e : j = i
        · subst j
          cases hv : v i <;> cases hw : w i <;> simp_all [nextPrefix]
        · have hlt : j < i := by
            change j.val < i.val
            have hn : j.val ≠ i.val := fun h => e (Fin.ext h)
            omega
          simp [nextPrefix, Function.update_of_ne e, hh j hlt]
    constructor
    · rintro ⟨hw, hne⟩
      let S := Finset.univ.filter (fun i : Fin n => w i ≠ v i)
      have hS : S.Nonempty := by
        by_contra! h
        apply hne
        funext i
        by_contra hi
        have hm : i ∈ S := by simp [S, hi]
        simpa [h] using hm
      let i := S.min' hS
      have hi : w i ≠ v i := by simpa [S] using Finset.min'_mem S hS
      have hik : k ≤ i.val := by
        by_contra! h
        exact hi ((hw i h).trans (hv i h).symm)
      have he (j : Fin n) (hj : j < i) : w j = v j := by
        by_contra hn
        exact (not_lt_of_ge (Finset.min'_le S j (by simp [S, hn]))) hj
      refine ⟨i, ⟨hik, (split i).2 ⟨hi,he⟩⟩, ?_⟩
      intro j hj
      obtain ⟨hn, hj'⟩ := (split j).1 hj.2
      rcases lt_trichotomy j i with h|h|h
      · exact (hn (he j h)).elim
      · exact h
      · exact (hi (hj' i h)).elim
    · rintro ⟨i, ⟨hik, hs⟩, _⟩
      obtain ⟨hn, he⟩ := (split i).1 hs
      refine ⟨?_, fun h => hn (congrFun h i)⟩
      intro j hj
      exact (he j (by change j.val < i.val; omega)).trans (hv j hj)
