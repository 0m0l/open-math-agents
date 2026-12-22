import OMAStatements.S_mo_470198

namespace OMA.S_mo_470198

private theorem paint_congr_at (l : ℕ) (t f x y : Tape) (ps : List Stamp) (i : ℕ)
    (h : x i = y i) : paint l t f x ps i = paint l t f y ps i := by
  induction ps with
  | nil => exact h
  | cons a ps ih => simp [paint, ih]

private theorem paint_append (l : ℕ) (t f x : Tape) (as bs : List Stamp) (i : ℕ) :
    paint l t f x (as ++ bs) i = paint l t f (paint l t f x bs) as i := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [paint, ih]

private theorem paint_miss (l : ℕ) (t f x : Tape) (ps : List Stamp) (i : ℕ)
    (h : ∀ a ∈ ps, ¬ covers l a i) : paint l t f x ps i = x i := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have ha := h a (by simp)
    simp only [covers] at ha
    simp only [paint, if_neg ha]
    exact ih (fun b hb => h b (by simp [hb]))

private def shift (n : ℕ) (a : Stamp) : Stamp := (n + a.1, a.2)

private theorem paint_shift (n l : ℕ) (t f x : Tape) (ps : List Stamp) (i : ℕ) :
    paint l t f x (ps.map (shift n)) (n + i) =
      paint l t f (fun j => x (n + j)) ps i := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [List.map_cons, paint, shift]
    have hc : (n + a.1 ≤ n + i ∧ n + i < n + a.1 + l) ↔
        (a.1 ≤ i ∧ i < a.1 + l) := by omega
    have hs : n + i - (n + a.1) = i - a.1 := by omega
    simp only [hc, hs, ih]

private theorem works_join {a b : Instance} {l : ℕ} {t f : Tape}
    (ha : Works a l t f) (hb : Works b l t f) : Works (join a b) l t f := by
  obtain ⟨as, haFits, haPaint⟩ := ha
  obtain ⟨bs, hbFits, hbPaint⟩ := hb
  refine ⟨as ++ bs.map (shift a.len), ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · have := haFits p hp
      simp only [join]
      omega
    · have := hbFits q hq
      simp only [shift, join]
      omega
  · intro i hi
    rw [paint_append]
    by_cases h : i < a.len
    · calc
        _ = paint l t f a.initial as i := by
          apply paint_congr_at
          rw [paint_miss]
          · simp [join, h]
          · intro p hp
            obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
            simp only [covers, shift]
            omega
        _ = _ := by simpa [join, h] using haPaint i h
    · let j := i - a.len
      have hij : i = a.len + j := by dsimp [j]; omega
      have hj : j < b.len := by simp only [join] at hi; omega
      rw [paint_miss]
      · rw [hij, paint_shift]
        calc
          _ = paint l t f b.initial bs j := by
            apply paint_congr_at
            have hn : ¬ a.len + j < a.len := by omega
            simp [join, hn]
          _ = _ := by
            have hn : ¬ a.len + j < a.len := by omega
            simpa [join, hn] using hbPaint j hj
      · intro p hp
        have := haFits p hp
        unfold covers
        omega

private theorem works_concat {ps : List Instance} {l : ℕ} {t f : Tape}
    (h : ∀ p ∈ ps, Works p l t f) : Works (concat ps) l t f := by
  induction ps with
  | nil =>
    refine ⟨[], by simp, ?_⟩
    simp [concat, block]
  | cons p ps ih =>
    exact works_join (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

private theorem works_guard (l : ℕ) (t f : Tape) (m : Letter) : Works (guard l m) l t f :=
  ⟨[], by simp, fun _ _ => rfl⟩

private theorem works_pad (l : ℕ) (t : Tape) : Works (pad l) l t (fun _ => 2) := by
  refine ⟨[(0, false)], ?_, ?_⟩
  · simp [pad, block]
  · intro i hi
    change i < l at hi
    simp [paint, choose, pad, block, hi]

private theorem works_ends (l : ℕ) (t : Tape) (hl : 0 < l)
    (h0 : t 0 = 3) (h1 : t (l - 1) = 3) : Works (ends l) l t (fun _ => 2) := by
  refine ⟨[(1, false), (l + 1, false), (0, true), (l + 2, true)], ?_, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp only [ends, block] <;> omega
  · intro i hi
    change i < 2 * l + 2 at hi
    change _ = (if i = 0 ∨ i = 2 * l + 1 then 3 else 2)
    by_cases hleft : i = 0
    · subst i
      simp [paint, choose, hl, h0]
    by_cases hright : i = 2 * l + 1
    · have hn1 : ¬ (1 ≤ i ∧ i < 1 + l) := by omega
      have hn2 : ¬ (l + 1 ≤ i ∧ i < l + 1 + l) := by omega
      have hn3 : ¬ (0 ≤ i ∧ i < 0 + l) := by omega
      have hy : l + 2 ≤ i ∧ i < l + 2 + l := by omega
      have hs : i - (l + 2) = l - 1 := by omega
      have ht : (if i = 0 ∨ i = 2 * l + 1 then (3 : Letter) else 2) = 3 := by
        simp [hright]
      rw [ht]
      simp only [paint, if_neg hn1, if_neg hn2, if_neg hn3, if_pos hy, hs, choose, if_true, h1]
    have hr : ¬ (i = 0 ∨ i = 2 * l + 1) := by omega
    by_cases hi1 : i < l + 1
    · have hy : 1 ≤ i ∧ i < 1 + l := by omega
      simp only [paint, if_pos hy, if_neg hr, choose, Bool.false_eq_true, if_false]
    · have hn : ¬ (1 ≤ i ∧ i < 1 + l) := by omega
      have hy : l + 1 ≤ i ∧ i < l + 1 + l := by omega
      simp only [paint, if_neg hn, if_pos hy, if_neg hr, choose, Bool.false_eq_true, if_false]

private def marked (L : ℕ) (w : ℕ → Bool) : Tape :=
  fun i => if i = 0 ∨ i = L + 1 then 3 else bit (w (i - 1))

private theorem works_data (L : ℕ) (w : ℕ → Bool) (s : List Bool) (j : ℕ)
    (hj : j + s.length ≤ L)
    (hw : ∀ i < s.length, w (j + i) = s.getD i false) :
    Works (data (L + 2) s) (L + 2) (marked L w) (fun _ => 2) := by
  let l := L + 2
  change Works (data l s) l (marked L w) (fun _ => 2)
  refine ⟨[(0, false), (l + s.length, false), (l - (j + 1), true)], ?_, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp only [data, join, pad, block] <;> omega
  · intro i hi
    have hlen : i < l + (s.length + l) := hi
    by_cases hleft : i < l
    · have hy : 0 ≤ i ∧ i < 0 + l := by omega
      simp [paint, hy, choose, data, join, pad, block, hleft]
    have hn : ¬ (0 ≤ i ∧ i < 0 + l) := by omega
    by_cases hright : l + s.length ≤ i
    · have hy : l + s.length ≤ i ∧ i < l + s.length + l := by omega
      have hk : ¬ i - l < s.length := by omega
      simp [paint, hy, choose, data, join, pad, block, hleft, hk]
    have hn' : ¬ (l + s.length ≤ i ∧ i < l + s.length + l) := by omega
    let k := i - l
    have hk : k < s.length := by omega
    have hy : l - (j + 1) ≤ i ∧ i < l - (j + 1) + l := by dsimp [l] at *; omega
    have hsub : i - (l - (j + 1)) = j + k + 1 := by dsimp [k, l] at *; omega
    have hmid : ¬ (j + k + 1 = 0 ∨ j + k + 1 = L + 1) := by omega
    have hpred : j + k + 1 - 1 = j + k := by omega
    simp only [paint, if_neg hn, if_neg hn', if_pos hy, choose, if_true, hsub,
      marked, if_neg hmid, hpred, hw k hk, data, join, pad, block]
    simp [k, hleft, hk]

private theorem forward (L : ℕ) (ss : List (List Bool)) (h : Superstring L ss) :
    Transformable (reduction L ss) (L + 2) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨marked L w, (fun _ => 2), works_concat ?_⟩
  intro p hp
  obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  apply works_join (works_guard _ _ _ _)
  apply works_join _ (works_guard _ _ _ _)
  simp only [gadgets, List.mem_cons, List.mem_map] at hq
  rcases hq with rfl | rfl | ⟨s, hs, rfl⟩
  · exact works_pad _ _
  · apply works_ends
    · omega
    · simp [marked]
    · have he : L + 2 - 1 = L + 1 := by omega
      simp [marked, he]
  · obtain ⟨j, hj, he⟩ := hw s hs
    exact works_data L w s j hj he


private theorem latest {l : ℕ} {t f x : Tape} {ps : List Stamp} {lo hi : ℕ}
    (hit : ∃ a ∈ ps, ∃ i, lo ≤ i ∧ i < hi ∧ covers l a i) :
    ∃ a ∈ ps, (∃ i, lo ≤ i ∧ i < hi ∧ covers l a i) ∧
      ∀ i, lo ≤ i → i < hi → covers l a i →
        paint l t f x ps i = choose t f a.2 (i - a.1) := by
  induction ps with
  | nil => simp at hit
  | cons a ps ih =>
    by_cases ha : ∃ i, lo ≤ i ∧ i < hi ∧ covers l a i
    · exact ⟨a, by simp, ha, fun i _ _ hk => by simp only [covers] at hk; simp only [paint, if_pos hk]⟩
    have hit' : ∃ b ∈ ps, ∃ i, lo ≤ i ∧ i < hi ∧ covers l b i := by
      obtain ⟨b, hb, h⟩ := hit
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (ha h).elim
      · exact ⟨b, hb, h⟩
    obtain ⟨b, hb, hh, he⟩ := ih hit'
    refine ⟨b, by simp [hb], hh, fun i hl hu hc => ?_⟩
    have hn : ¬ covers l a i := fun hy => ha ⟨i, hl, hu, hy⟩
    simp only [covers] at hn
    simpa only [paint, if_neg hn] using he i hl hu hc

private theorem hit_of_change {p : Instance} {l : ℕ} {t f : Tape} {ps : List Stamp} {i : ℕ}
    (hp : paint l t f p.initial ps i = p.target i) (hne : p.initial i ≠ p.target i) :
    ∃ a ∈ ps, covers l a i := by
  by_contra! h
  exact hne ((paint_miss l t f p.initial ps i h).symm.trans hp)

private def FitsAt (p q : Instance) (o : ℕ) : Prop :=
  o + p.len ≤ q.len ∧ ∀ i < p.len,
    q.initial (o + i) = p.initial i ∧ q.target (o + i) = p.target i

private theorem occurs_concat {p : Instance} {xs : List Instance} (hp : p ∈ xs) :
    ∃ o, FitsAt p (concat xs) o := by
  induction xs with
  | nil => simp at hp
  | cons q xs ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨0, ?_, fun i hi => ?_⟩
      · simp [concat, join]
      · simp [concat, join, hi]
    · obtain ⟨o, ho, h⟩ := ih hp
      refine ⟨q.len + o, ?_, fun i hi => ?_⟩
      · change q.len + o + p.len ≤ q.len + (concat xs).len
        omega
      · change
          (join q (concat xs)).initial (q.len + o + i) = p.initial i ∧
          (join q (concat xs)).target (q.len + o + i) = p.target i
        have hnot : ¬ q.len + o + i < q.len := by omega
        have he : q.len + o + i - q.len = o + i := by omega
        simpa [join, hnot, he] using h i hi

private theorem guard_untouched {p : Instance} {l o : ℕ} {m : Letter} {t f : Tape}
    {ps : List Stamp} (hl : 0 < l) (hb : o + l ≤ p.len)
    (hconst : ∀ i, o ≤ i → i < o + l → p.target i = m)
    (hp : ∀ i < p.len, paint l t f p.initial ps i = p.target i)
    (h0 : ∀ b, choose t f b 0 ≠ m) (h1 : ∀ b, choose t f b (l - 1) ≠ m) :
    ∀ a ∈ ps, ∀ i, o ≤ i → i < o + l → ¬ covers l a i := by
  intro a ha i hlo hhi hc
  obtain ⟨b, _, ⟨j, hj0, hj1, hbj⟩, hlast⟩ :=
    latest (l := l) (t := t) (f := f) (x := p.initial) ⟨a, ha, i, hlo, hhi, hc⟩
  unfold covers at hbj
  by_cases hstart : o ≤ b.1
  · have hhi' : b.1 < o + l := by omega
    have hcov : covers l b b.1 := ⟨le_rfl, by omega⟩
    have he := (hlast b.1 hstart hhi' hcov).symm.trans
      ((hp _ (by omega)).trans (hconst _ hstart hhi'))
    exact h0 b.2 (by simpa using he)
  · let e := b.1 + l - 1
    have he0 : o ≤ e := by dsimp [e]; omega
    have he1 : e < o + l := by dsimp [e]; omega
    have hcov : covers l b e := by unfold covers; dsimp [e]; omega
    have hdist : e - b.1 = l - 1 := by dsimp [e]; omega
    have he := (hlast e he0 he1 hcov).symm.trans
      ((hp _ (by omega)).trans (hconst _ he0 he1))
    exact h1 b.2 (by rwa [hdist] at he)

private def restrict (l o n : ℕ) (ps : List Stamp) : List Stamp :=
  (ps.filter (fun a => decide (o ≤ a.1 ∧ a.1 + l ≤ o + n))).map
    fun a => (a.1 - o, a.2)

private theorem paint_restrict {l o n i : ℕ} {t f x : Tape} {ps : List Stamp}
    (h : ∀ a ∈ ps, covers l a (o + i) → o ≤ a.1 ∧ a.1 + l ≤ o + n) :
    paint l t f x ps (o + i) =
      paint l t f (fun k => x (o + k)) (restrict l o n ps) i := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have hr := ih (fun b hb => h b (by simp [hb]))
    by_cases ha : o ≤ a.1 ∧ a.1 + l ≤ o + n
    · have hc : (a.1 ≤ o + i ∧ o + i < a.1 + l) ↔
          (a.1 - o ≤ i ∧ i < a.1 - o + l) := by omega
      have he : o + i - a.1 = i - (a.1 - o) := by omega
      have hrestrict : restrict l o n (a :: ps) = (a.1 - o, a.2) :: restrict l o n ps := by
        simp [restrict, ha]
      rw [hrestrict]
      change (if a.1 ≤ o + i ∧ o + i < a.1 + l then choose t f a.2 (o + i - a.1)
        else paint l t f x ps (o + i)) =
        (if a.1 - o ≤ i ∧ i < a.1 - o + l then choose t f a.2 (i - (a.1 - o))
        else paint l t f (fun k => x (o + k)) (restrict l o n ps) i)
      simp only [hc, he, hr]
    · have hc : ¬ covers l a (o + i) := fun hh => ha (h a (by simp) hh)
      simp only [covers] at hc
      have hrestrict : restrict l o n (a :: ps) = restrict l o n ps := by
        simp [restrict, ha]
      simp only [hrestrict, paint, if_neg hc]
      exact hr

private theorem works_inside {p q : Instance} {l o : ℕ} {t f : Tape} {ps : List Stamp}
    (ho : FitsAt p q o)
    (hpaint : ∀ i < q.len, paint l t f q.initial ps i = q.target i)
    (h : ∀ a ∈ ps, ∀ i < p.len, covers l a (o + i) → o ≤ a.1 ∧ a.1 + l ≤ o + p.len) :
    Works p l t f := by
  refine ⟨restrict l o p.len ps, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hfit := (List.mem_filter.mp hb).2
    simp only [decide_eq_true_eq] at hfit
    change b.1 - o + l ≤ p.len
    omega
  · intro i hi
    have hpq := ho.1
    have hp := hpaint (o + i) (by omega)
    obtain ⟨hx, hy⟩ := ho.2 i hi
    rw [paint_restrict (fun a ha => h a ha i hi), hy] at hp
    exact (paint_congr_at l t f _ _ _ i hx.symm).trans hp

private theorem works_surrounded {p q : Instance} {l o : ℕ} {m : Letter} {t f : Tape}
    (hl : 0 < l) (ho : FitsAt (surrounded l m p) q o) (hw : Works q l t f)
    (h0 : ∀ b, choose t f b 0 ≠ m) (h1 : ∀ b, choose t f b (l - 1) ≠ m) :
    Works p l t f := by
  obtain ⟨ps, _, hp⟩ := hw
  have ht : o + (l + (p.len + l)) ≤ q.len := ho.1
  have first : ∀ i, o ≤ i → i < o + l → q.target i = m := by
    intro i hi hj
    have hsub : i - o < l := by omega
    have he : o + (i - o) = i := by omega
    have h := (ho.2 (i - o) (by change i - o < l + (p.len + l); omega)).2
    simpa [surrounded, join, guard, block, hsub, he] using h
  have last : ∀ i, o + l + p.len ≤ i → i < o + l + p.len + l → q.target i = m := by
    intro i hi hj
    have hsub : i - o < l + (p.len + l) := by omega
    have he : o + (i - o) = i := by omega
    have hn : ¬ i - o < l := by omega
    have hn' : ¬ i - o - l < p.len := by omega
    have h := (ho.2 (i - o) hsub).2
    simpa [surrounded, join, guard, block, he, hn, hn'] using h
  have hfirst := guard_untouched hl (by omega) first hp h0 h1
  have hlast := guard_untouched hl (by omega) last hp h0 h1
  have hmid : FitsAt p q (o + l) := by
    refine ⟨by omega, fun i hi => ?_⟩
    have hn : ¬ l + i < l := by omega
    simpa [surrounded, join, guard, block, hn, hi, Nat.add_assoc] using
      (ho.2 (l + i) (by change l + i < l + (p.len + l); omega))
  apply works_inside hmid hp
  intro a ha i hi hc
  unfold covers at hc
  constructor
  · by_contra! hleft
    have hh := hfirst a ha (o + l - 1) (by omega) (by omega)
    exact hh ⟨by omega, by omega⟩
  · by_contra! hright
    have hh := hlast a ha (o + l + p.len) (by omega) (by omega)
    exact hh ⟨by omega, by omega⟩

private theorem fresh_marker (l : ℕ) (t f : Tape) :
    ∃ m ∈ markers, (∀ b, choose t f b 0 ≠ m) ∧ (∀ b, choose t f b (l - 1) ≠ m) := by
  let endsSeen : Finset Letter := {t 0, f 0, t (l - 1), f (l - 1)}
  let options : Finset Letter := {5, 6, 7, 8, 9}
  have he : endsSeen.card ≤ 4 := Finset.card_le_four
  have ho : options.card = 5 := by decide
  obtain ⟨m, hm, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := endsSeen) (t := options) (by omega)
  simp only [options, Finset.mem_insert, Finset.mem_singleton] at hm
  simp only [endsSeen, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  refine ⟨m, by simpa [markers] using hm, ?_, ?_⟩
  · intro b
    cases b
    · exact Ne.symm hn.2.1
    · exact Ne.symm hn.1
  · intro b
    cases b
    · exact Ne.symm hn.2.2.2
    · exact Ne.symm hn.2.2.1

private theorem works_gadget {L : ℕ} {ss : List (List Bool)} {t f : Tape}
    (h : Works (reduction L ss) (L + 2) t f) :
    ∀ p ∈ gadgets (L + 2) ss, Works p (L + 2) t f := by
  obtain ⟨m, hm, h0, h1⟩ := fresh_marker (L + 2) t f
  intro p hp
  have hm' : surrounded (L + 2) m p ∈ pieces (L + 2) ss :=
    List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
  obtain ⟨o, ho⟩ := occurs_concat hm'
  exact works_surrounded (by omega) ho h h0 h1


private theorem constant_forced {l : ℕ} {t f : Tape} (hl : 0 < l)
    (hw : Works (pad l) l t f) :
    ∃ b, ∀ i < l, choose t f b i = 2 := by
  obtain ⟨ps, hfit, hp⟩ := hw
  have hp0 := hp 0 hl
  obtain ⟨a, ha, hc⟩ := hit_of_change hp0 (show (4 : Letter) ≠ 2 by decide)
  obtain ⟨q, hq, _, hlast⟩ :=
    latest (l := l) (t := t) (f := f) (x := (pad l).initial) (lo := 0) (hi := l)
      ⟨a, ha, 0, le_rfl, hl, hc⟩
  have hf : q.1 + l ≤ l := hfit q hq
  have hz : q.1 = 0 := by omega
  refine ⟨q.2, fun i hi => ?_⟩
  have he := (hlast i (Nat.zero_le _) hi (by simp [covers, hz, hi])).symm.trans (hp i hi)
  simpa [pad, block, hz] using he

private theorem opposite_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem ends_forced {l : ℕ} {t f : Tape} {b : Bool} (hl : 0 < l)
    (hf : ∀ i < l, choose t f b i = 2) (hw : Works (ends l) l t f) :
    choose t f (!b) 0 = 3 ∧ choose t f (!b) (l - 1) = 3 := by
  obtain ⟨ps, hfit, hp⟩ := hw
  have point (i : ℕ) (hi : i < 2 * l + 2) (hm : i = 0 ∨ i = 2 * l + 1) :
      ∃ a ∈ ps, covers l a i ∧ choose t f (!b) (i - a.1) = 3 := by
    have hv : (ends l).target i = 3 := by simp [ends, block, hm]
    obtain ⟨a, ha, hc⟩ := hit_of_change (hp i hi) (by rw [hv]; exact (show (4 : Letter) ≠ 3 by decide))
    obtain ⟨q, hq, ⟨j, h0, h1, hqc⟩, hlast⟩ :=
      latest (l := l) (t := t) (f := f) (x := (ends l).initial) (lo := i) (hi := i + 1)
        ⟨a, ha, i, le_rfl, by omega, hc⟩
    have he : j = i := by omega
    subst j
    have hcolor := (hlast i le_rfl (by omega) hqc).symm.trans ((hp i hi).trans hv)
    have hdist : i - q.1 < l := by unfold covers at hqc; omega
    have hb : q.2 ≠ b := by
      intro hb
      rw [hb, hf _ hdist] at hcolor
      exact (show (2 : Letter) ≠ 3 by decide) hcolor
    exact ⟨q, hq, hqc, by simpa only [opposite_of_ne hb] using hcolor⟩
  obtain ⟨a, _, _, ha⟩ := point 0 (by omega) (Or.inl rfl)
  obtain ⟨q, hq, hcov, he⟩ := point (2 * l + 1) (by omega) (Or.inr rfl)
  have hqf : q.1 + l ≤ 2 * l + 2 := hfit q hq
  have hsub : 2 * l + 1 - q.1 = l - 1 := by unfold covers at hcov; omega
  exact ⟨by simpa using ha, by simpa only [hsub] using he⟩

private theorem bit_ne_pad (b : Bool) : bit b ≠ 2 := by cases b <;> decide
private theorem bit_ne_end (b : Bool) : bit b ≠ 3 := by cases b <;> decide
private theorem blank_ne_bit (b : Bool) : (4 : Letter) ≠ bit b := by cases b <;> decide

private theorem data_forces {L : ℕ} {s : List Bool} {t f : Tape} {b : Bool}
    (hf : ∀ i < L + 2, choose t f b i = 2)
    (h0 : choose t f (!b) 0 = 3) (h1 : choose t f (!b) (L + 2 - 1) = 3)
    (h : Works (data (L + 2) s) (L + 2) t f) :
    ∃ j, j + s.length ≤ L ∧ ∀ i < s.length,
      decide (choose t f (!b) (j + i + 1) = 1) = s.getD i false := by
  let l := L + 2
  change Works (data l s) l t f at h
  by_cases hn : s.length = 0
  · refine ⟨0, by omega, fun i hi => ?_⟩
    omega
  obtain ⟨ps, _, hp⟩ := h
  have hmid (i : ℕ) (hi : i < s.length) :
      (data l s).initial (l + i) = 4 ∧ (data l s).target (l + i) = bit (s.getD i false) := by
    have hnot : ¬ l + i < l := by omega
    simp [data, join, pad, block, hnot, hi]
  have hlen (i : ℕ) (hi : i < s.length) : l + i < (data l s).len := by
    simp only [data, join, pad, block]
    omega
  obtain ⟨a, ha, hac⟩ := hit_of_change (hp l (by simpa using hlen 0 (by omega)))
    (by
      have hmid0 := hmid 0 (by omega)
      simp only [Nat.add_zero] at hmid0
      rw [hmid0.1, hmid0.2]
      exact blank_ne_bit (s.getD 0 false))
  obtain ⟨q, _, ⟨j, hj0, hj1, hjc⟩, hlast⟩ :=
    latest (l := l) (t := t) (f := f) (x := (data l s).initial) (lo := l)
      (hi := l + s.length) ⟨a, ha, l, le_rfl, by omega, hac⟩
  have color (i : ℕ) (hi0 : l ≤ i) (hi1 : i < l + s.length) (hc : covers l q i) :
      choose t f q.2 (i - q.1) = bit (s.getD (i - l) false) := by
    have he : l + (i - l) = i := by omega
    have hh := (hmid (i - l) (by omega)).2
    have hp' := hp i (by simpa only [he] using hlen (i - l) (by omega))
    exact (hlast i hi0 hi1 hc).symm.trans (hp'.trans (by simpa only [he] using hh))
  have qtype : q.2 = !b := by
    apply opposite_of_ne
    intro hq
    have hh := color j hj0 hj1 hjc
    have hdist : j - q.1 < l := by unfold covers at hjc; omega
    rw [hq, hf _ hdist] at hh
    exact bit_ne_pad _ hh.symm
  have hqleft : q.1 < l := by
    by_contra! hh
    have hjc' := hjc
    unfold covers at hjc'
    have hcolor := color q.1 hh (by omega) ⟨le_rfl, by dsimp [l]; omega⟩
    rw [qtype, Nat.sub_self, h0] at hcolor
    exact bit_ne_end _ hcolor.symm
  have hqright : l + s.length < q.1 + l := by
    by_contra! hh
    let e := q.1 + l - 1
    unfold covers at hjc
    have he0 : l ≤ e := by dsimp [e]; omega
    have he1 : e < l + s.length := by dsimp [e]; omega
    have hec : covers l q e := by unfold covers; dsimp [e, l]; omega
    have he' : e - q.1 = L + 2 - 1 := by dsimp [e, l]; omega
    have hcolor := color e he0 he1 hec
    rw [qtype, he', h1] at hcolor
    exact bit_ne_end _ hcolor.symm
  refine ⟨l - q.1 - 1, by dsimp [l] at *; omega, fun i hi => ?_⟩
  have hc : covers l q (l + i) := by unfold covers; omega
  have he := color (l + i) (by omega) (by omega) hc
  have he' : l + i - q.1 = l - q.1 - 1 + i + 1 := by omega
  rw [qtype, he', Nat.add_sub_cancel_left] at he
  rw [he]
  cases s.getD i false <;> decide

private theorem backward (L : ℕ) (ss : List (List Bool))
    (h : Transformable (reduction L ss) (L + 2)) : Superstring L ss := by
  obtain ⟨t, f, hw⟩ := h
  have hg := works_gadget hw
  obtain ⟨b, hb⟩ := constant_forced (by omega) (hg (pad (L + 2)) (by simp [gadgets]))
  obtain ⟨h0, h1⟩ := ends_forced (by omega) hb (hg (ends (L + 2)) (by simp [gadgets]))
  refine ⟨fun i => decide (choose t f (!b) (i + 1) = 1), fun s hs => ?_⟩
  have hdata : data (L + 2) s ∈ gadgets (L + 2) ss := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
  exact data_forces hb h0 h1 (hg _ hdata)

private theorem concat_len (ps : List Instance) : (concat ps).len = (ps.map Instance.len).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p.len + (concat ps).len = p.len + (ps.map Instance.len).sum
    rw [ih]

private theorem surrounded_data_len (l : ℕ) (m : Letter) (ss : List (List Bool)) :
    ((ss.map fun s => (surrounded l m (data l s)).len)).sum =
      (ss.map fun s => 4 * l + s.length).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [surrounded, data, join, guard, block, pad]
    omega

private theorem copy_len (l : ℕ) (m : Letter) (ss : List (List Bool)) :
    (concat ((gadgets l ss).map (surrounded l m))).len =
      7 * l + 2 + (ss.map fun s => 4 * l + s.length).sum := by
  rw [concat_len]
  simp only [gadgets, List.map_cons, List.sum_cons, List.map_map]
  change (surrounded l m (pad l)).len +
      ((surrounded l m (ends l)).len + (ss.map fun s => (surrounded l m (data l s)).len).sum) = _
  rw [surrounded_data_len]
  simp only [surrounded, join, guard, block, pad, ends]
  omega

private theorem all_copies_len (l : ℕ) (ss : List (List Bool)) (ms : List Letter) :
    (concat (ms.flatMap fun m => (gadgets l ss).map (surrounded l m))).len =
      ms.length * (7 * l + 2 + (ss.map fun s => 4 * l + s.length).sum) := by
  induction ms with
  | nil => simp [concat, block]
  | cons m ms ih =>
    simp only [List.flatMap_cons, List.length_cons]
    have happ (xs ys : List Instance) : (concat (xs ++ ys)).len = (concat xs).len + (concat ys).len := by
      simp only [concat_len, List.map_append, List.sum_append]
    rw [happ, copy_len, ih, Nat.succ_mul ms.length, Nat.add_comm]

end OMA.S_mo_470198

open OMA.S_mo_470198

theorem OMA.solution : type_of% @OMA.S_mo_470198.main := by
  intro L ss
  exact ⟨all_copies_len (L + 2) ss markers, forward L ss, backward L ss⟩
