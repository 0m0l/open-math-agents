import OMAStatements.S_mo_306926

namespace OMA.S_mo_306926

private theorem neighbor_spec {n : ℕ} {d : Bool} {p q : Cell n} :
    neighbor d p = some q ↔ (if d then q.val = p.val + 1 else p.val = q.val + 1) := by
  cases d <;> simp only [neighbor, Bool.false_eq_true, ↓reduceIte]
  · split
    · simp_all
    · simp only [Option.some.injEq, Fin.ext_iff]
      omega
  · split
    · simp only [Option.some.injEq, Fin.ext_iff]
      omega
    · have := q.isLt
      simp_all
      omega

private theorem next_bounds {n : ℕ} {d : Bool} {p q : Cell n}
    (h : neighbor d p = some q) :
    Ahead d p q ∧ ∀ r, Ahead d p r → r = q ∨ Ahead d q r := by
  rw [neighbor_spec] at h
  cases d <;> simp only [Ahead, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at *
  all_goals
    refine ⟨by omega, fun r hr => ?_⟩
    rw [Fin.ext_iff]
    omega

private theorem next_exists {n : ℕ} {d : Bool} {p r : Cell n}
    (h : Ahead d p r) : ∃ q, neighbor d p = some q := by
  cases d <;> simp only [neighbor, Ahead, Bool.false_eq_true, ↓reduceIte,
    Fin.lt_def] at *
  · have hp : p.val ≠ 0 := by omega
    simp [hp]
  · have hlt := r.isLt
    have hp : p.val + 1 < n + 1 := by omega
    simp [hp]

private theorem flip_ahead {n : ℕ} {d : Bool} {p q : Cell n} :
    Ahead (!d) q p ↔ Ahead d p q := by
  cases d <;> rfl

private theorem local_room {n : ℕ} {a : Equiv.Perm (Cell n)} {d : Bool} {i : Cell n}
    (large : ∀ j, i < j → endpoint a j) :
    room a d i ↔ ∃ q, neighbor d (a.symm i) = some q ∧ a q < i := by
  constructor
  · rintro ⟨j, hji, hj⟩
    obtain ⟨q, hq⟩ := next_exists hj
    obtain ⟨hiq, hnext⟩ := next_bounds hq
    have hne : a q ≠ i := by
      intro he
      have h := congrArg a.symm he
      simp at h
      rw [h] at hiq
      cases d <;> simp [Ahead] at hiq
    refine ⟨q, hq, ?_⟩
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact hl
    · exfalso
      rcases hnext _ hj with he | ha
      · have h := congrArg a he
        simp at h
        exact (lt_asymm hji (h.symm ▸ hl))
      · have hr : room a d (a q) := ⟨j, hji.trans hl, by simpa using ha⟩
        have hb : room a (!d) (a q) :=
          ⟨i, hl, by simpa using flip_ahead.mpr hiq⟩
        rcases large (a q) hl with h | h
        · cases d
          · exact h hb
          · exact h hr
        · cases d
          · exact h hr
          · exact h hb
  · rintro ⟨q, hq, hqi⟩
    exact ⟨a q, hqi, by simpa using (next_bounds hq).1⟩

private theorem swap_order {n : ℕ} {p q x y : Cell n}
    (h : p.val + 1 = q.val ∨ q.val + 1 = p.val)
    (hxy : ¬ (x = p ∧ y = q)) (hyx : ¬ (x = q ∧ y = p)) :
    Equiv.swap p q x < Equiv.swap p q y ↔ x < y := by
  by_cases hxp : x = p <;> by_cases hxq : x = q <;>
    by_cases hyp : y = p <;> by_cases hyq : y = q <;>
    simp only [Equiv.swap_apply_def, hxp, hxq, hyp, hyq, if_true, if_false,
      Fin.lt_def] <;>
    simp only [Fin.ext_iff] at hxy hyx hxp hxq hyp hyq ⊢ <;>
    (try split_ifs) <;> omega

private theorem exchange_order {n : ℕ} {a : Equiv.Perm (Cell n)}
    {p q x y : Cell n} {d : Bool} (adj : neighbor d p = some q)
    (hxy : ¬ (x = a p ∧ y = a q)) (hyx : ¬ (x = a q ∧ y = a p)) (b : Bool) :
    Ahead b ((exchange a p q).symm x) ((exchange a p q).symm y) ↔
      Ahead b (a.symm x) (a.symm y) := by
  have hd := neighbor_spec.mp adj
  have ha : p.val + 1 = q.val ∨ q.val + 1 = p.val := by cases d <;> simp_all
  have hp : ¬ (a.symm x = p ∧ a.symm y = q) := by
    rintro ⟨h, k⟩
    exact hxy ⟨by rw [← h, a.apply_symm_apply], by rw [← k, a.apply_symm_apply]⟩
  have hq : ¬ (a.symm x = q ∧ a.symm y = p) := by
    rintro ⟨h, k⟩
    exact hyx ⟨by rw [← h, a.apply_symm_apply], by rw [← k, a.apply_symm_apply]⟩
  have hp' : ¬ (a.symm y = p ∧ a.symm x = q) := by
    exact fun ⟨h₁, h₂⟩ => hq ⟨h₂, h₁⟩
  have hq' : ¬ (a.symm y = q ∧ a.symm x = p) := by
    exact fun ⟨h₁, h₂⟩ => hp ⟨h₂, h₁⟩
  cases b
  · simpa [Ahead, exchange] using swap_order ha hp' hq'
  · simpa [Ahead, exchange] using swap_order ha hp hq

private theorem room_unchanged {n : ℕ} {a : Equiv.Perm (Cell n)}
    {p q x : Cell n} {d : Bool} (adj : neighbor d p = some q)
    (lower : a q < a p) (hx : x ≠ a p) (b : Bool) :
    room (exchange a p q) b x ↔ room a b x := by
  constructor <;> rintro ⟨y, hy, hh⟩
  · exact ⟨y, hy, (exchange_order adj (fun h => hx h.1)
      (fun ⟨he, hf⟩ => (lt_asymm lower (he ▸ hf ▸ hy))) b).mp hh⟩
  · exact ⟨y, hy, (exchange_order adj (fun h => hx h.1)
      (fun ⟨he, hf⟩ => (lt_asymm lower (he ▸ hf ▸ hy))) b).mpr hh⟩

private theorem zero_inversions {n : ℕ} (a : Equiv.Perm (Cell n)) (i : Cell n) :
    inversions a i = 0 ↔ ¬ room a true i := by
  simp [inversions, room, Ahead, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]

private theorem full_inversions {n : ℕ} (a : Equiv.Perm (Cell n)) (i : Cell n) :
    inversions a i = i.val ↔ ¬ room a false i := by
  have hc : (Finset.Iio i).card = i.val := by simp
  let r := Finset.univ.filter fun j => j < i ∧ a.symm i < a.symm j
  have hs : r ⊆ Finset.Iio i := by
    intro j hj
    exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2.1
  change r.card = _ ↔ _
  rw [←hc]
  constructor
  · intro he
    have heq : r = Finset.Iio i := Finset.eq_of_subset_of_card_le hs he.ge
    rintro ⟨j, hj, hlt⟩
    have hm : j ∈ r := heq.symm ▸ Finset.mem_Iio.mpr hj
    exact lt_asymm (Finset.mem_filter.mp hm).2.2 (by simpa [Ahead] using hlt)
  · intro hr
    congr 1
    apply Finset.Subset.antisymm hs
    intro j hj
    have hj' := Finset.mem_Iio.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj', ?_⟩
    rcases lt_trichotomy (a.symm i) (a.symm j) with h | h | h
    · exact h
    · exact (hj'.ne (a.symm.injective h).symm).elim
    · exact (hr ⟨j, hj', by simpa [Ahead] using h⟩).elim


private def Link {n : ℕ} (s : State n) (u : Cell n) : Prop :=
  s.focus u ≤ u ∧
    (∀ v, s.focus u < v → v ≤ u → endpoint s.a v) ∧
    (∀ v, s.focus u ≤ v → v < u → s.focus v = v)

private def Valid {n : ℕ} (s : State n) : Prop :=
  (∀ i, i ≠ 0 → room s.a (s.right i) i) ∧ ∀ u, Link s u

private theorem start_valid (n : ℕ) : Valid (start n) := by
  constructor
  · intro i hi
    refine ⟨0, pos_iff_ne_zero.mpr hi, ?_⟩
    simpa [start, Ahead] using (pos_iff_ne_zero.mpr hi : 0 < i)
  · intro u
    exact ⟨le_rfl, fun _ h₁ h₂ => (not_lt_of_ge h₂ h₁).elim, fun _ _ _ => rfl⟩

private theorem prev_next {n : ℕ} {i : Cell n} (hi : i ≠ 0) :
    (prev i).val + 1 = i.val := by
  have hp : (0 : Cell n) < i := pos_iff_ne_zero.mpr hi
  simp only [prev, Fin.lt_def, Fin.val_zero] at *
  omega

private theorem le_top {n : ℕ} (v : Cell n) : v ≤ top n := by
  have := v.isLt
  simp only [Fin.le_def, top]
  omega

private theorem endpoint_unchanged {n : ℕ} {a : Equiv.Perm (Cell n)}
    {p q x : Cell n} {d : Bool} (adj : neighbor d p = some q)
    (lower : a q < a p) (hx : x ≠ a p) :
    endpoint (exchange a p q) x ↔ endpoint a x := by
  simp only [endpoint, room_unchanged adj lower hx]

private theorem finish_links {n : ℕ} {s : State n} {i p q : Cell n} {turn : Bool}
    (old : ∀ u, Link s u) (hi : i = s.focus (top n)) (h0 : i ≠ 0)
    (hkeep : ∀ v, v ≠ i → endpoint s.a v → endpoint (exchange s.a p q) v)
    (hend : turn = true → endpoint (exchange s.a p q) i) :
    ∀ u, Link (finish s i p q turn) u := by
  let t := finish s i p q turn
  have hprev := prev_next h0
  have hp : prev i < i := by simp only [Fin.lt_def]; omega
  have hpt : prev i ≠ top n := (hp.trans_le (le_top _)).ne
  have oldSelf : ∀ v, i ≤ v → v < top n → s.focus v = v := fun v h₁ h₂ =>
    (old (top n)).2.2 v (hi ▸ h₁) h₂
  have keepBelow : ∀ u, u < prev i → t.focus u = s.focus u := by
    intro u hu
    have hn : u ≠ i := (hu.trans hp).ne
    have ht : u ≠ top n := (hu.trans (hp.trans_le (le_top _))).ne
    cases turn <;> simp [t, finish, ht, hn, hu.ne]
  intro u
  change Link t u
  by_cases below : u < prev i
  · have hfu := keepBelow u below
    refine ⟨hfu.symm ▸ (old u).1, ?_, ?_⟩
    · intro v hv hvu
      exact hkeep v ((hvu.trans_lt (below.trans hp)).ne)
        ((old u).2.1 v (hfu ▸ hv) hvu)
    · intro v hv hvu
      exact (keepBelow v (hvu.trans below)).trans ((old u).2.2 v (hfu ▸ hv) hvu)
  · have hcases : u = prev i ∨ i ≤ u := by
      simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
      omega
    have self_link : t.focus u = u → Link t u := by
      intro hu
      exact ⟨hu.symm ▸ le_rfl, fun _ h₁ h₂ => (not_lt_of_ge h₂ (hu ▸ h₁)).elim,
        fun _ h₁ h₂ => (not_lt_of_ge (hu ▸ h₁) h₂).elim⟩
    rcases hcases with rfl | hiu
    · cases turn
      · have hfu : t.focus (prev i) = s.focus (prev i) := by
          simp [t, finish, hpt]
        refine ⟨hfu.symm ▸ (old (prev i)).1, ?_, ?_⟩
        · intro v hv hvu
          exact hkeep v (hvu.trans_lt hp).ne ((old (prev i)).2.1 v (hfu ▸ hv) hvu)
        · intro v hv hvu
          exact (keepBelow v hvu).trans ((old (prev i)).2.2 v (hfu ▸ hv) hvu)
      · apply self_link
        simp [t, finish]
    · by_cases he : u = i
      · subst u
        cases turn
        · apply self_link
          by_cases ht : i = top n
          · simp [t, finish, ht]
          · simp [t, finish, ht, oldSelf i le_rfl
              (lt_of_le_of_ne (le_top _) ht)]
        · have hfu : t.focus i = s.focus (prev i) := by
            simp [t, finish, hp.ne.symm]
          refine ⟨hfu.symm ▸ ((old (prev i)).1.trans hp.le), ?_, ?_⟩
          · intro v hv hvu
            by_cases hvi : v = i
            · exact hvi.symm ▸ hend rfl
            · have hvp : v ≤ prev i := by
                have := lt_of_le_of_ne hvu hvi
                simp only [Fin.lt_def, Fin.le_def] at *
                omega
              exact hkeep v hvi ((old (prev i)).2.1 v (hfu ▸ hv) hvp)
          · intro v hv hvi
            by_cases hvp : v = prev i
            · subst v
              simp [t, finish]
            · have hlt : v < prev i := by
                simp only [Fin.lt_def, Fin.ext_iff] at *
                omega
              exact (keepBelow v hlt).trans ((old (prev i)).2.2 v (hfu ▸ hv) hlt)
      · apply self_link
        have hip : u ≠ prev i := (hp.trans_le hiu).ne.symm
        by_cases ht : u = top n
        · subst u
          cases turn <;> simp [t, finish, he, hpt.symm]
        · cases turn <;> simp [t, finish, he, hip, ht,
            oldSelf u hiu (lt_of_le_of_ne (le_top _) ht)]

private theorem look_spec {n : ℕ} {s : State n} {i p q : Cell n}
    (hp : p = s.a.symm i) (adj : neighbor (s.right i) p = some q)
    (large : ∀ j, i < j → endpoint (exchange s.a p q) j) :
    lookAhead s i q = true ↔ ¬ room (exchange s.a p q) (s.right i) i := by
  have ha : (exchange s.a p q).symm i = q := by simp [exchange, hp]
  have loc := local_room (d := s.right i) large
  rw [ha] at loc
  rw [loc]
  cases h : neighbor (s.right i) q with
  | none => simp [lookAhead, h]
  | some r =>
    have h₁ := (next_bounds adj).1
    have h₂ := (next_bounds h).1
    have hrp : r ≠ p := by
      intro he
      subst r
      cases hd : s.right i <;> simp [Ahead, hd] at h₁ h₂ <;> exact lt_asymm h₁ h₂
    have hrq : r ≠ q := by
      intro he
      subst r
      cases hd : s.right i <;> simp [Ahead, hd] at h₂
    have hr : (exchange s.a p q) r = s.a r := by
      simp [exchange, Equiv.swap_apply_def, hrp, hrq]
    have hn : s.a r ≠ i := by
      intro he
      apply hrp
      rw [hp, ← he, s.a.symm_apply_apply]
    simp [lookAhead, h, hr, lt_iff_le_and_ne, hn, hn.symm]

private def withCounts {n : ℕ} (s : State n) : CountedState n :=
  ⟨s, inversions s.a⟩

private theorem start_counts (n : ℕ) : withCounts (start n) = countedStart n := by
  have h : inversions (start n).a = fun _ => 0 := by
    funext i
    rw [zero_inversions]
    rintro ⟨j, hj, hl⟩
    exact lt_asymm hj (by simpa [start, Ahead] using hl)
  simp [withCounts, countedStart, h]

private theorem exchange_counts {n : ℕ} {a : Equiv.Perm (Cell n)}
    {p q : Cell n} {d : Bool} (adj : neighbor d p = some q) (lower : a q < a p) :
    inversions (exchange a p q) =
      Function.update (inversions a) (a p)
        (if d then inversions a (a p) - 1 else inversions a (a p) + 1) := by
  let b := exchange a p q
  let i := a p
  let j := a q
  have hp : a.symm i = p := a.symm_apply_apply p
  have hq : a.symm j = q := a.symm_apply_apply q
  have bp : b.symm i = q := by simp [b, exchange, i]
  have bq : b.symm j = p := by simp [b, exchange, j]
  have hn : j ≠ i := lower.ne
  let inv : Equiv.Perm (Cell n) → Cell n → Finset (Cell n) :=
    fun e x => Finset.univ.filter fun y => y < x ∧ e.symm x < e.symm y
  have mem_inv (e : Equiv.Perm (Cell n)) (x y : Cell n) :
      y ∈ inv e x ↔ y < x ∧ e.symm x < e.symm y := by simp [inv]
  have other (x y : Cell n) (hy : y < x) (h : x ≠ i ∨ y ≠ j) :
      y ∈ inv b x ↔ y ∈ inv a x := by
    rw [mem_inv, mem_inv]
    have h₁ : ¬ (x = a p ∧ y = a q) := by
      rintro ⟨hx, hy'⟩
      exact h.elim (fun hh => hh hx) (fun hh => hh hy')
    have h₂ : ¬ (x = a q ∧ y = a p) := by
      rintro ⟨hx, hy'⟩
      rw [hx, hy'] at hy
      exact lt_asymm lower hy
    exact and_congr_right fun _ => exchange_order adj h₁ h₂ true
  funext x
  by_cases hx : x = i
  · subst x
    rw [Function.update_self]
    change (inv b i).card = if d then (inv a i).card - 1 else (inv a i).card + 1
    have both : ∀ y, y ≠ j → (y ∈ inv b i ↔ y ∈ inv a i) := by
      intro y hy
      by_cases hy' : y < i
      · exact other i y hy' (Or.inr hy)
      · simp [mem_inv, hy']
    have hpos := (next_bounds adj).1
    cases d
    · have hj₁ : j ∈ inv b i := by
        rw [mem_inv, bp, bq]
        exact ⟨lower, hpos⟩
      have hj₂ : j ∉ inv a i := by
        rw [mem_inv, hp, hq]
        exact fun h => lt_asymm hpos h.2
      have he : inv b i = insert j (inv a i) := by
        ext y
        by_cases hy : y = j
        · simp [hy, hj₁]
        · simpa [Finset.mem_insert, hy] using both y hy
      simp [he, Finset.card_insert_of_notMem hj₂]
    · have hj₁ : j ∈ inv a i := by
        rw [mem_inv, hp, hq]
        exact ⟨lower, hpos⟩
      have hj₂ : j ∉ inv b i := by
        rw [mem_inv, bp, bq]
        exact fun h => lt_asymm hpos h.2
      have he : inv a i = insert j (inv b i) := by
        ext y
        by_cases hy : y = j
        · simp [hy, hj₁]
        · simpa [Finset.mem_insert, hy] using (both y hy).symm
      simp [he, Finset.card_insert_of_notMem hj₂]
  · rw [Function.update_of_ne hx]
    change (inv b x).card = (inv a x).card
    congr 1
    ext y
    by_cases hy : y < x
    · exact other x y hy (Or.inl hx)
    · simp [mem_inv, hy]

private theorem advance_valid {n : ℕ} {s : State n} (hs : Valid s) :
    referenceStep (withCounts s) = (step s).map withCounts ∧
      ∀ t, step s = some t → Valid t := by
  let i := s.focus (top n)
  have hi : i = s.focus (top n) := rfl
  by_cases h0 : i = 0
  · simp [step, referenceStep, withCounts, ← hi, h0]
  let p := s.a.symm i
  have hp : p = s.a.symm i := rfl
  have hpi : s.a p = i := s.a.apply_symm_apply i
  have large : ∀ v, i < v → endpoint s.a v :=
    fun v hv => (hs.2 (top n)).2.1 v (hi ▸ hv) (le_top v)
  obtain ⟨q, hq, hl⟩ := (local_room large).mp (hs.1 i h0)
  change neighbor (s.right i) p = some q at hq
  have hl' : s.a q < s.a p := hpi.symm ▸ hl
  have keep : ∀ v, v ≠ i → endpoint s.a v → endpoint (exchange s.a p q) v :=
    fun v hv => (endpoint_unchanged hq hl' (hpi.symm ▸ hv)).mpr
  have large' : ∀ v, i < v → endpoint (exchange s.a p q) v :=
    fun v hv => keep v (ne_of_gt hv) (large v hv)
  let turn := lookAhead s i q
  have hsTurn : turn = true ↔ ¬ room (exchange s.a p q) (s.right i) i :=
    look_spec hp hq large'
  have backwards : room (exchange s.a p q) (!s.right i) i := by
    refine ⟨s.a q, hl, ?_⟩
    have ha : (exchange s.a p q).symm i = q := by simp [exchange, hp]
    have hb : (exchange s.a p q).symm (s.a q) = p := by
      simp [exchange]
    rw [ha, hb]
    exact flip_ahead.mpr (next_bounds hq).1
  have endpoint_test : endpoint (exchange s.a p q) i ↔ turn = true := by
    rw [hsTurn]
    cases hd : s.right i <;> simp [hd] at backwards ⊢ <;> simp [endpoint, backwards]
  have htest :
      decide (inversions (exchange s.a p q) i = 0 ∨
        inversions (exchange s.a p q) i = i.val) = turn := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, zero_inversions, full_inversions]
    exact endpoint_test
  have step_eq : step s = some (finish s i p q turn) := by
    simp [step, ← hi, h0, ← hp, hq, turn]
  constructor
  · rw [step_eq]
    have hcount := exchange_counts hq hl'
    rw [hpi] at hcount
    have hc : (if s.right i then inversions s.a i - 1 else inversions s.a i + 1) =
        inversions (exchange s.a p q) i := by
      rw [hcount, Function.update_self]
    simp only [referenceStep, withCounts, ← hi, h0, if_false, ← hp, hq,
      Option.map_some, finish]
    change some (CountedState.mk (finish s i p q _) _) =
      some (CountedState.mk (finish s i p q turn) _)
    have ht : decide
        ((if s.right i then inversions s.a i - 1 else inversions s.a i + 1) = 0 ∨
        (if s.right i then inversions s.a i - 1 else inversions s.a i + 1) = i.val) = turn := by
      rw [hc, htest]
    rw [ht, hcount]
  · intro t ht
    rw [step_eq, Option.some.injEq] at ht
    subst t
    refine ⟨?_, finish_links hs.2 hi h0 keep (fun h => endpoint_test.mpr h)⟩
    intro v hv
    by_cases he : v = i
    · subst v
      cases ht : turn
      · have hh : room (exchange s.a p q) (s.right i) i := by
          by_contra h
          have := hsTurn.mpr h
          simp [ht] at this
        simpa [finish, ht] using hh
      · simpa [finish, ht] using backwards
    · have hh := (room_unchanged hq hl' (hpi.symm ▸ he) (s.right v)).mpr (hs.1 v hv)
      cases ht : turn <;> simpa [finish, ht, Function.update_apply, he] using hh

private def finishStore {n : ℕ} (w : Arrays n) (i p q j : Cell n)
    (d turn : Bool) : Arrays n :=
  let reset := setCell w.focus (top n) (top n)
  ⟨setCell (setCell w.perm p j) q i,
    setCell (setCell w.pos i q) j p,
    if turn then setCell w.right i (!d) else w.right,
    if turn then
      let k := prev i
      setCell (setCell reset i (readCell w .focus k)) k k
    else reset⟩

private def arrayLookAhead {n : ℕ} (w : Arrays n) (i q : Cell n) (d : Bool) : Bool :=
  match neighbor d q with
  | none => true
  | some r => decide (i < readCell w .perm r)

private def arrayStepSpec {n : ℕ} (w : Arrays n) : Option (Arrays n) := do
  let i : Cell n := readCell w .focus (top n)
  if i = 0 then none
  else
    let p : Cell n := readCell w .pos i
    let d : Bool := readCell w .right i
    let q ← neighbor d p
    return finishStore w i p q (readCell w .perm q) d (arrayLookAhead w i q d)

private theorem arrayFinish_run {n : ℕ} (w : Arrays n) (i p q j : Cell n) (d turn : Bool) :
    (arrayFinish i p q j d turn).run w =
      ⟨finishStore w i p q j d turn, true, if turn then ⟨1, 8, 4⟩ else ⟨0, 5, 2⟩⟩ := by
  cases turn <;> simp [arrayFinish, Code.run, WordOp.eval, readCell, writeCell,
    Run.charge, finishStore]

private theorem move_run {n : ℕ} (w : Arrays n) (d : Bool) (p : Cell n)
    (inside : Cell n → Code n) (outside : Code n) :
    (Code.move d p inside outside).run w =
      match neighbor d p with
      | none => (outside.run w).charge 0 0 3
      | some q => ((inside q).run w).charge 0 0 4 := by
  cases d
  · by_cases h : p.val = 0
    · have hp : ¬ (0 : Cell n) < p := by simp [Fin.lt_def, h]
      simp [Code.move, Code.run, neighbor, h, hp, Run.charge, ← Nat.add_assoc]
    · have hp : (0 : Cell n) < p :=
        pos_iff_ne_zero.mpr (fun he => h (congrArg Fin.val he))
      simp [Code.move, Code.run, WordOp.eval, neighbor, h, hp, prev, Run.charge, ← Nat.add_assoc]
  · by_cases h : p.val + 1 < n + 1
    · have hp : p < top n := by simpa [Fin.lt_def, top] using h
      simp [Code.move, Code.run, WordOp.eval, neighbor, h, hp, Run.charge, ← Nat.add_assoc]
    · have hp : ¬ p < top n := by simpa [Fin.lt_def, top] using h
      simp [Code.move, Code.run, neighbor, h, hp, Run.charge, ← Nat.add_assoc]

private theorem arrayRun_spec {n : ℕ} (w : Arrays n) :
    arrayStep w = arrayStepSpec w ∧
      (arrayRun w).cost.reads ≤ 6 ∧
      (arrayRun w).cost.writes ≤ 8 ∧
      (arrayRun w).cost.scalar ≤ 15 ∧
      (arrayRun w).cost.total ≤ 29 := by
  let i : Cell n := readCell w .focus (top n)
  let p : Cell n := readCell w .pos i
  let d : Bool := readCell w .right i
  simp only [arrayStep, arrayRun, arrayCode, Code.run, WordOp.eval, move_run, arrayStepSpec,
    ← show i = readCell w .focus (top n) from rfl,
    ← show p = readCell w .pos i from rfl,
    ← show d = readCell w .right i from rfl]
  by_cases h0 : i = 0
  · simp [h0, Run.charge, Run.output, Cost.total]
  simp only [h0, decide_false, Bool.false_eq_true, if_false]
  cases neighbor d p with
  | none => simp [Run.charge, Run.output, Cost.total]
  | some q =>
    cases hr : neighbor d q with
    | none =>
      simp [hr, arrayLookAhead, arrayFinish_run, Run.charge, Run.output, Cost.total]
    | some r =>
      by_cases hturn : i < readCell w .perm r <;>
        simp [hr, hturn, arrayLookAhead, arrayFinish_run, Run.charge, Run.output, Cost.total]

private theorem setCell_encode {n : ℕ} {α : Type} (f : Cell n → α)
    (i : Cell n) (x : α) :
    setCell (Vector.ofFn f) i x = Vector.ofFn (Function.update f i x) := by
  apply Vector.ext
  intro k hk
  simp [setCell, Vector.getElem_set, Function.update_apply, Fin.ext_iff, eq_comm]

private theorem arrayFinish_encode {n : ℕ} (s : State n) {i p q : Cell n}
    (hp : p = s.a.symm i) (hne : p ≠ q) (turn : Bool) :
    finishStore (encode s) i p q (readCell (encode s) .perm q) (s.right i) turn =
      encode (finish s i p q turn) := by
  have hi : s.a p = i := by rw [hp, s.a.apply_symm_apply]
  have hn : i ≠ s.a q := by
    rw [← hi]
    exact fun h => hne (s.a.injective h)
  have forward :
      Function.update (Function.update (⇑s.a) p (s.a q)) q i =
        ⇑(exchange s.a p q) := by
    funext x
    by_cases hx : x = q
    · subst x
      simp [exchange, hi]
    · by_cases hx' : x = p
      · subst x
        simp [exchange, hne]
      · simp [exchange, Equiv.swap_apply_def, hx, hx']
  have inverse :
      Function.update (Function.update (⇑s.a.symm) i q) (s.a q) p =
        ⇑(exchange s.a p q).symm := by
    funext x
    by_cases hx : x = s.a q
    · subst x
      simp [exchange]
    · by_cases hx' : x = i
      · subst x
        simp [exchange, hn, hp]
      · have hx₁ : s.a.symm x ≠ p := fun h => hx' (s.a.symm.injective (h.trans hp))
        have hx₂ : s.a.symm x ≠ q := fun h => hx ((s.a.symm_apply_eq).mp h)
        simp [exchange, Equiv.swap_apply_def, hx, hx', hx₁, hx₂]
  cases turn <;> simp [finishStore, readCell, encode, finish, setCell_encode, forward, inverse]

private theorem array_refines {n : ℕ} (s : State n) :
    arrayStep (encode s) = (step s).map encode := by
  rw [(arrayRun_spec (encode s)).1]
  let i := s.focus (top n)
  have hi : readCell (encode s) .focus (top n) = i := by simp [readCell, encode, i]
  have hf : s.focus (top n) = i := rfl
  let p := s.a.symm i
  have hp : p = s.a.symm i := rfl
  have hpRead : readCell (encode s) .pos i = p := by simp [readCell, encode, p]
  have hdRead : readCell (encode s) .right i = s.right i := by simp [readCell, encode]
  simp only [arrayStepSpec, step, hi, hf, hpRead, hdRead, ← hp]
  by_cases h0 : i = 0
  · simp [h0]
  simp only [h0, if_false]
  cases hq : neighbor (s.right i) p with
  | none => rfl
  | some q =>
    have hne : p ≠ q := by
      have h := (next_bounds hq).1
      intro he
      rw [he] at h
      cases hd : s.right i <;> simp [Ahead, hd] at h
    have hturn : arrayLookAhead (encode s) i q (s.right i) = lookAhead s i q := by
      cases h : neighbor (s.right i) q <;> simp [arrayLookAhead, lookAhead, h, readCell, encode]
    change some (finishStore (encode s) i p q (readCell (encode s) .perm q)
      (s.right i) (arrayLookAhead (encode s) i q (s.right i))) =
        some (encode (finish s i p q (lookAhead s i q)))
    rw [hturn, arrayFinish_encode s hp hne]

private theorem array_trace {n : ℕ} (k : ℕ) :
    atStep arrayStep (encode (start n)) k = (atStep step (start n) k).map encode := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [atStep, atStep, ih]
    cases h : atStep step (start n) k with
    | none => rfl
    | some s => exact array_refines s

private theorem agrees_with_reference (n k : ℕ) :
    atStep arrayStep (encode (start n)) k =
      (atStep referenceStep (countedStart n) k).map (fun s => encode s.state) := by
  have stronger : atStep referenceStep (countedStart n) k =
      (atStep step (start n) k).map withCounts ∧
      (∀ s, atStep step (start n) k = some s → Valid s) := by
    induction k with
    | zero => simpa [atStep, start_counts] using start_valid n
    | succ k ih =>
      have ⟨he, hv⟩ := ih
      cases h : atStep step (start n) k with
      | none => simp [atStep, he, h]
      | some s =>
        obtain ⟨hstep, hvalid⟩ := advance_valid (hv s h)
        simpa [atStep, he, h] using And.intro hstep hvalid
  rw [array_trace, stronger.1]
  cases atStep step (start n) k <;> rfl

end OMA.S_mo_306926

open OMA.S_mo_306926 in
theorem OMA.solution : type_of% @OMA.S_mo_306926.main := by
  exact ⟨fun n _ k => agrees_with_reference n k, fun _ w => (arrayRun_spec w).2⟩
