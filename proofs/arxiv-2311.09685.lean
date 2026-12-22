import OMAStatements.S_arxiv_2311_09685

namespace OMA.S_arxiv_2311_09685

open Finset
open Relation

variable {n : ℕ}
variable {D : Fin n → Fin n → Bool}

private def Step (D : Fin n → Fin n → Bool) (s : Finset (Fin n)) (x y : Fin n) : Prop :=
  x ∈ s ∧ y ∈ s ∧ D x y = true

private noncomputable def upper (D : Fin n → Fin n → Bool) (s : Finset (Fin n)) (x : Fin n) :
    Finset (Fin n) := by
  classical
  exact s.filter fun y => ReflTransGen (Step D s) x y

private theorem mem_upper {s : Finset (Fin n)} {x y : Fin n} :
    y ∈ upper D s x ↔ y ∈ s ∧ ReflTransGen (Step D s) x y := by
  classical
  exact mem_filter

private theorem rank_mono {r : Fin n → ℕ} (hr : ∀ x y, D x y = true → r x < r y)
    {s : Finset (Fin n)} {x y : Fin n} (h : ReflTransGen (Step D s) x y) : r x ≤ r y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (hr _ _ hstep.2.2).le

private theorem source_upper {r : Fin n → ℕ} (hr : ∀ x y, D x y = true → r x < r y)
    {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) :
    IsSource D (upper D s x) x := by
  refine ⟨mem_upper.mpr ⟨hx, .refl⟩, ?_⟩
  intro y hy
  cases hd : D y x with
  | false => rfl
  | true => exact False.elim ((not_lt_of_ge (rank_mono hr (mem_upper.mp hy).2)) (hr _ _ hd))

private def PointedUpper (D : Fin n → Fin n → Bool) (s t : Finset (Fin n)) : Prop :=
  (∀ x ∈ t, ∀ y ∈ s, D x y = true → y ∈ t) ∧ ∃! x, IsSource D t x

private theorem lastBlock_upper {r : Fin n → ℕ} (hr : ∀ x y, D x y = true → r x < r y)
    {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) :
    PointedUpper D s (upper D s x) := by
  constructor
  · intro y hy z hz hd
    obtain ⟨hys, hy⟩ := mem_upper.mp hy
    exact mem_upper.mpr ⟨hz, hy.tail ⟨hys, hz, hd⟩⟩
  · refine ⟨x, source_upper hr hx, ?_⟩
    intro y hy
    obtain ⟨_, hp⟩ := mem_upper.mp hy.1
    cases hp with
    | refl => rfl
    | tail hp hs =>
      have hw := mem_upper.mpr ⟨hs.1, hp⟩
      exact Bool.noConfusion ((hy.2 _ hw).symm.trans hs.2.2)

private theorem exists_reachable_source {r : Fin n → ℕ}
    (hr : ∀ x y, D x y = true → r x < r y) {t : Finset (Fin n)} {y : Fin n} (hy : y ∈ t) :
    ∃ x, IsSource D t x ∧ ReflTransGen (Step D t) x y := by
  classical
  induction h : r y using Nat.strong_induction_on generalizing y with
  | h m ih =>
    by_cases hs : IsSource D t y
    · exact ⟨y, hs, .refl⟩
    · have hex : ∃ w ∈ t, D w y = true := by
        by_contra he
        apply hs
        refine ⟨hy, fun w hw => ?_⟩
        cases hd : D w y with
        | false => rfl
        | true => exact False.elim (he ⟨w, hw, hd⟩)
      obtain ⟨w, hw, hd⟩ := hex
      obtain ⟨x, hx, hp⟩ := ih (r w) (h ▸ hr w y hd) hw rfl
      exact ⟨x, hx, hp.tail ⟨hw, hy, hd⟩⟩

private theorem lastBlock_eq_upper {r : Fin n → ℕ} (hr : ∀ x y, D x y = true → r x < r y)
    {s t : Finset (Fin n)} (ht : t ⊆ s) (hb : PointedUpper D s t) :
    ∃ x ∈ s, upper D s x = t := by
  obtain ⟨x, hx, hu⟩ := hb.2
  refine ⟨x, ht hx.1, Finset.Subset.antisymm ?_ ?_⟩
  · intro y hy
    have hp := (mem_upper.mp hy).2
    clear hy
    induction hp with
    | refl => exact hx.1
    | tail hp hs ih => exact hb.1 _ ih _ hs.2.1 hs.2.2
  · intro y hy
    obtain ⟨w, hw, hp⟩ := exists_reachable_source hr hy
    rw [hu w hw] at hp
    refine mem_upper.mpr ⟨ht hy, ?_⟩
    clear hy
    induction hp with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail ⟨ht hs.1, ht hs.2.1, hs.2.2⟩

open scoped Classical in
private theorem lastBlock_card {r : Fin n → ℕ} (hr : ∀ x y, D x y = true → r x < r y)
    (s : Finset (Fin n)) :
    (s.powerset.filter (PointedUpper D s)).card = s.card := by
  classical
  apply Finset.card_bij (fun t ht => (lastBlock_eq_upper hr (mem_powerset.mp (mem_filter.mp ht).1)
    (mem_filter.mp ht).2).choose)
  · intro t ht
    exact (lastBlock_eq_upper hr (mem_powerset.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2).choose_spec.1
  · intro t ht u hu h
    have h₁ := (lastBlock_eq_upper hr (mem_powerset.mp (mem_filter.mp ht).1)
      (mem_filter.mp ht).2).choose_spec.2
    have h₂ := (lastBlock_eq_upper hr (mem_powerset.mp (mem_filter.mp hu).1)
      (mem_filter.mp hu).2).choose_spec.2
    rw [← h₁, ← h₂, h]
  · intro x hx
    have hm : upper D s x ∈ s.powerset.filter (PointedUpper D s) :=
      mem_filter.mpr ⟨mem_powerset.mpr fun y hy => (mem_upper.mp hy).1, lastBlock_upper hr hx⟩
    refine ⟨upper D s x, hm, ?_⟩
    let w := (lastBlock_eq_upper hr (mem_powerset.mp (mem_filter.mp hm).1) (mem_filter.mp hm).2).choose
    change w = x
    have hw := (lastBlock_eq_upper hr (mem_powerset.mp (mem_filter.mp hm).1)
      (mem_filter.mp hm).2).choose_spec
    exact (lastBlock_upper hr hx).2.unique
      (hw.2 ▸ source_upper hr hw.1) (source_upper hr hx)


variable {G : SimpleGraph (Fin n)}
variable {r : Equiv.Perm (Fin n)}

private theorem mem_words {s : Finset (Fin n)} {w : List (Fin n)} :
    w ∈ BlockWords G D s ↔
      w.toFinset = s ∧ w.Nodup ∧ Respects D w ∧ NoDescents G w := by
  classical
  rw [BlockWords, mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, hres, hdesc⟩
    refine ⟨?_, hp.nodup_iff.mpr (s.sort_nodup _), hres, hdesc⟩
    ext x
    simpa using hp.mem_iff (a := x)
  · rintro ⟨heq, hnod, hres, hdesc⟩
    exact ⟨List.perm_of_nodup_nodup_toFinset_eq hnod (s.sort_nodup _)
      (heq.trans (s.sort_toFinset _).symm), hres, hdesc⟩

private theorem arc_self (hr : ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y))
    (x : Fin n) : D x x = false := by
  cases h : D x x with
  | false => rfl
  | true => exact False.elim (lt_irrefl _ ((hr x x).mp h).2)

private theorem no_adj_of_arcs_false
    (hr : ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y))
    {x y : Fin n} (hxy : D x y = false) (hyx : D y x = false) : ¬ G.Adj x y := by
  intro h
  rcases lt_or_gt_of_ne (fun he => G.ne_of_adj h (r.injective he)) with hl | hl
  · exact Bool.noConfusion (hxy.symm.trans ((hr x y).2 ⟨h, hl⟩))
  · exact Bool.noConfusion (hyx.symm.trans ((hr y x).2 ⟨h.symm, hl⟩))

private theorem head_source
    (hr : ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y))
    {x : Fin n} {w : List (Fin n)} (h : Respects D (x :: w)) :
    IsSource D (x :: w).toFinset x := by
  refine ⟨by simp, ?_⟩
  intro y hy
  rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | hy
  · exact arc_self hr _
  · exact (List.pairwise_cons.mp h).1 y hy

private theorem no_adj_before_source
    (hr : ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y))
    {l t : List (Fin n)} {x : Fin n} (hc : Respects D (l ++ x :: t))
    (hx : IsSource D (l ++ x :: t).toFinset x)
    {y : Fin n} (hy : y ∈ l) : ¬ G.Adj y x := by
  refine no_adj_of_arcs_false hr (hx.2 _ (List.mem_toFinset.mpr (List.mem_append_left _ hy))) ?_
  exact (List.pairwise_append.mp hc).2.2 y hy x (by simp)

private theorem prefix_lt (hI : IsInterval G) {x : Fin n} {l : List (Fin n)}
    (hnot : x ∉ l) (hd : NoDescents G (l ++ [x])) (ha : ∀ y ∈ l, ¬ G.Adj y x) :
    ∀ y ∈ l, y < x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have htail : ∀ y ∈ l, y < x :=
      ih (fun h => hnot (List.mem_cons_of_mem _ h)) (List.isChain_cons.mp hd).2
        (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    have hhead : a < x := by
      by_contra hn
      have hxa : x < a := lt_of_le_of_ne (le_of_not_gt hn) (fun he => hnot (by simp [he]))
      cases l with
      | nil =>
        have hstep := (List.isChain_cons_cons.mp hd).1
        exact ha a (by simp) (hstep.resolve_left (not_le_of_gt hxa))
      | cons b tail =>
        have hbx := htail b (by simp)
        have hstep := (List.isChain_cons_cons.mp hd).1
        have hab : G.Adj a b := hstep.resolve_left (not_le_of_gt (hbx.trans hxa))
        exact ha b (by simp) (hI hbx hxa hab.symm)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hhead
    · exact htail y hy

private theorem before_source_lt (hI : IsInterval G)
    (hr : ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y))
    {x : Fin n} {l t : List (Fin n)} (hn : (l ++ x :: t).Nodup)
    (hc : Respects D (l ++ x :: t)) (hd : NoDescents G (l ++ x :: t))
    (hx : IsSource D (l ++ x :: t).toFinset x) : ∀ y ∈ l, y < x := by
  apply prefix_lt hI
  · intro h
    exact (List.nodup_append.mp hn).2.2 x h x (List.mem_cons_self) rfl
  · have h : NoDescents G ((l ++ [x]) ++ t) := by simpa using hd
    exact (List.isChain_append.mp h).1
  · exact fun _ hy => no_adj_before_source hr hc hx hy

private theorem head_min_source (hI : IsInterval G)
    (hr : ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y))
    {a x : Fin n} {w : List (Fin n)} (hn : (a :: w).Nodup)
    (hc : Respects D (a :: w)) (hd : NoDescents G (a :: w))
    (hx : IsSource D (a :: w).toFinset x) : a ≤ x := by
  rcases eq_or_ne a x with rfl | hne
  · exact le_rfl
  have hxw : x ∈ w := (List.mem_cons.mp (List.mem_toFinset.mp hx.1)).resolve_left hne.symm
  obtain ⟨l, t, ht⟩ := List.mem_iff_append.mp hxw
  subst w
  change (a :: l ++ x :: t).Nodup at hn
  have h := before_source_lt hI hr (l := a :: l) (t := t) hn hc hd hx a (by simp)
  exact h.le

private theorem same_block_word (hI : IsInterval G)
    (hr : ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y))
    (u v : List (Fin n)) (heq : u.toFinset = v.toFinset)
    (hu : u.Nodup ∧ Respects D u ∧ NoDescents G u)
    (hv : v.Nodup ∧ Respects D v ∧ NoDescents G v) : u = v := by
  induction u generalizing v with
  | nil =>
    simpa using heq.symm
  | cons a u ih =>
    cases v with
    | nil => simp at heq
    | cons b v =>
      have ha := head_source hr hu.2.1
      have hb := head_source hr hv.2.1
      have hab := head_min_source hI hr hu.1 hu.2.1 hu.2.2 (heq.symm ▸ hb)
      have hba := head_min_source hI hr hv.1 hv.2.1 hv.2.2 (heq ▸ ha)
      have h := le_antisymm hab hba
      subst b
      congr 1
      apply ih
      · have he := congrArg (fun s : Finset (Fin n) => s.erase a) heq
        rw [List.toFinset_cons, List.toFinset_cons,
          Finset.erase_insert (by simpa using hu.1.notMem),
          Finset.erase_insert (by simpa using hv.1.notMem)] at he
        exact he
      · exact ⟨hu.1.of_cons, (List.pairwise_cons.mp hu.2.1).2, (List.isChain_cons.mp hu.2.2).2⟩
      · exact ⟨hv.1.of_cons, (List.pairwise_cons.mp hv.2.1).2, (List.isChain_cons.mp hv.2.2).2⟩

private theorem exists_block_word
    (hr : ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y))
    (s : Finset (Fin n)) : ∃ w, w ∈ BlockWords G D s := by
  classical
  induction h : s.card using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases he : s = ∅
    · subst s
      exact ⟨[], mem_words.mpr (by simp [NoDescents, Respects])⟩
    · obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr he
      obtain ⟨x, hx, _⟩ := exists_reachable_source (r := fun x => (r x).val)
        (fun a b h => ((hr a b).1 h).2) hp
      let roots := s.filter (IsSource D s)
      have hn : roots.Nonempty := ⟨x, mem_filter.mpr ⟨hx.1, hx⟩⟩
      let a := roots.min' hn
      have ha : IsSource D s a := (mem_filter.mp (roots.min'_mem hn)).2
      obtain ⟨w, hw⟩ := ih (s.erase a).card (h ▸ card_erase_lt_of_mem ha.1) _ rfl
      obtain ⟨hset, hnod, hc, hd⟩ := mem_words.mp hw
      have hin : ∀ y ∈ w, y ∈ s.erase a := fun y hy => hset ▸ List.mem_toFinset.mpr hy
      have hnot : a ∉ w := fun ha' => (mem_erase.mp (hin _ ha')).1 rfl
      refine ⟨a :: w, mem_words.mpr ⟨?_, List.nodup_cons.mpr ⟨hnot, hnod⟩, ?_, ?_⟩⟩
      · rw [List.toFinset_cons, hset, insert_erase ha.1]
      · exact List.pairwise_cons.mpr ⟨fun y hy => ha.2 _ (erase_subset _ _ (hin _ hy)), hc⟩
      · apply List.isChain_cons.mpr
        refine ⟨?_, hd⟩
        intro b hb
        rcases w with _ | ⟨b', w⟩
        · simp at hb
        · have hbb : b' = b := by simpa using hb
          subst b'
          by_cases hab : a ≤ b
          · exact Or.inl hab
          · right
            have hbs := (mem_erase.mp (hin b (by simp))).2
            have hrb := head_source hr hc
            cases hdb : D a b with
            | true => exact ((hr a b).1 hdb).1
            | false =>
              have hbsource : IsSource D s b := by
                refine ⟨hbs, fun y hy => ?_⟩
                rcases eq_or_ne y a with rfl | hyne
                · exact hdb
                · exact hrb.2 _ (hset.symm ▸ mem_erase.mpr ⟨hyne, hy⟩)
              have hbroot : b ∈ roots := mem_filter.mpr ⟨hbs, hbsource⟩
              exact False.elim (hab (roots.min'_le b hbroot))

private theorem block_card (hI : IsInterval G)
    (hr : ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y))
    (s : Finset (Fin n)) : (BlockWords G D s).card = 1 := by
  obtain ⟨w, hw⟩ := exists_block_word hr s
  refine card_eq_one.mpr ⟨w, eq_singleton_iff_unique_mem.mpr ⟨hw, ?_⟩⟩
  intro v hv
  obtain ⟨hvs, hvg⟩ := mem_words.mp hv
  obtain ⟨hws, hwg⟩ := mem_words.mp hw
  exact same_block_word hI hr v w (hvs.trans hws.symm) hvg hwg

private theorem no_records_iff (hI : IsInterval G)
    (hr : ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y))
    {s : Finset (Fin n)} (hs : s.Nonempty)
    {w : List (Fin n)} (hw : w ∈ BlockWords G D s) :
    NoRecords G w ↔ ∃! x, IsSource D s x := by
  obtain ⟨he, hn, hc, hd⟩ := mem_words.mp hw
  rcases w with _ | ⟨a, w⟩
  · simp at he
    exact False.elim (hs.ne_empty he.symm)
  have ha : IsSource D s a := he ▸ head_source hr hc
  constructor
  · intro h
    refine ⟨a, ha, ?_⟩
    intro x hx
    rcases eq_or_ne x a with hxa | hxa
    · exact hxa
    have hx' : IsSource D (a :: w).toFinset x := he.symm ▸ hx
    have hmem : x ∈ w := (List.mem_cons.mp (List.mem_toFinset.mp hx'.1)).resolve_left hxa
    obtain ⟨l, t, hl⟩ := List.mem_iff_append.mp hmem
    subst w
    exact False.elim (h (a :: l) t x rfl (by simp) fun y hy =>
      ⟨before_source_lt hI hr (l := a :: l) hn hc hd hx' y hy,
        no_adj_before_source hr (l := a :: l) hc hx' hy⟩)
  · rintro ⟨root, _, huniq⟩ l t x hw' hln hrec
    have hx : IsSource D (a :: w).toFinset x := by
      rw [hw']
      refine ⟨by simp, ?_⟩
      intro y hy
      rw [List.mem_toFinset, List.mem_append, List.mem_cons] at hy
      rcases hy with hy | (rfl | hy)
      · cases hxy : D y x with
        | false => rfl
        | true => exact False.elim ((hrec y hy).2 ((hr y x).1 hxy).1)
      · exact arc_self hr _
      · have hcr : Respects D (l ++ x :: t) := hw' ▸ hc
        exact (List.pairwise_cons.mp (List.pairwise_append.mp hcr).2.1).1 _ hy
    have hax : x = a := (huniq x (he ▸ hx)).trans (huniq a ha).symm
    subst x
    cases l with
    | nil => contradiction
    | cons b l =>
      have hab : a = b := (List.cons.inj hw').1
      subst b
      exact (hrec a (by simp)).1.false


private theorem lastBlock_iff (hI : IsInterval G)
    (hr : ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y))
    (s t : Finset (Fin n)) :
    IsLastBlock G D s t ↔ PointedUpper D s t := by
  constructor
  · rintro ⟨ht, hup, w, hw, hno⟩
    exact ⟨hup, (no_records_iff hI hr ht hw).mp hno⟩
  · intro hb
    have ht : t.Nonempty := ⟨hb.2.exists.choose, hb.2.exists.choose_spec.1⟩
    obtain ⟨w, hw⟩ := exists_block_word hr t
    exact ⟨ht, hb.1, w, hw, (no_records_iff hI hr ht hw).mpr hb.2⟩

private theorem refinementWeight_eq_one (hI : IsInterval G)
    (hr : ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y))
    (fuel : ℕ) (s : Finset (Fin n)) (hs : s.card ≤ fuel) :
    RefinementWeight G D fuel s = 1 := by
  classical
  induction fuel generalizing s with
  | zero =>
    have he : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [RefinementWeight, he]
  | succ fuel ih =>
    by_cases he : s = ∅
    · simp [RefinementWeight, he]
    · rw [RefinementWeight, if_neg he]
      have hf : (s.powerset.filter (IsLastBlock G D s)).card = s.card := by
        have heq : s.powerset.filter (IsLastBlock G D s) = s.powerset.filter (PointedUpper D s) := by
          ext t
          simp only [mem_filter, lastBlock_iff hI hr]
        rw [heq, lastBlock_card (r := fun x => (r x).val) fun x y h => ((hr x y).1 h).2]
      calc
        _ = ∑ _t ∈ s.powerset.filter (IsLastBlock G D s), (1 : ℚ) / s.card := by
          apply Finset.sum_congr rfl
          intro t ht
          obtain ⟨hsub, hb⟩ := mem_filter.mp ht
          have hsub := mem_powerset.mp hsub
          obtain ⟨x, hx⟩ := hb.1
          have hlt : (s \ t).card < s.card := by
            apply card_lt_card
            refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
            intro heq
            exact (mem_sdiff.mp (heq.symm ▸ hsub hx)).2 hx
          rw [ih _ (by omega)]
        _ = 1 := by
          simp [hf, div_eq_mul_inv, show (s.card : ℚ) ≠ 0 by
            exact_mod_cast (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he))]

private theorem coeff_eq {k : ℕ} {β : Fin k → ℕ}
    (hI : IsInterval G) (hD : IsOrientation G D) : LeftCoeff G D β = RightCoeff G D β := by
  obtain ⟨r, hr⟩ := hD
  unfold LeftCoeff RightCoeff
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.prod_congr rfl
  intro i _
  rw [block_card hI hr, Nat.cast_one, refinementWeight_eq_one hI hr]
  exact (card_le_univ _).trans (by simp)

end OMA.S_arxiv_2311_09685

open OMA.S_arxiv_2311_09685

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_09685.main := by
  classical
  intro n G hG k β _
  refine ⟨fun _ hD => coeff_eq hG hD, ?_⟩
  intro e
  apply Finset.sum_congr rfl
  intro D hD
  apply coeff_eq hG
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).2
