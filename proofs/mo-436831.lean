import OMAStatements.S_mo_436831
import Mathlib

theorem Ylen {N : ℕ} (E : Fin N → Fin N → Prop) (h : ∀ x y, E x y → x < y) (p : List (Fin N))
    (hp : OMA.S_mo_436831.Path E p) : p.length ≤ N := by
  have h1 : p.IsChain (· < ·) := hp.2.imp (fun x y hxy => h x y hxy)
  have h2 : p.Pairwise (· < ·) := h1.pairwise
  have h3 : p.Nodup := h2.imp (fun hxy => ne_of_lt hxy)
  simpa using h3.length_le_card

theorem Yp1 (N k b : ℕ) (E : Fin N → Fin N → Prop) (h : ∀ x y, E x y → x < y) (c : Fin N → Fin k) :
    OMA.S_mo_436831.Covers E c b ↔ ∃ ps : List (List (Fin N)), ps.length ≤ min b k ∧
      (∀ p ∈ ps, OMA.S_mo_436831.Path E p ∧ p.length ≤ N) ∧ ∀ i, ∃ p ∈ ps, ∃ v ∈ p, c v = i := by
  constructor
  · rintro ⟨ps, hl, hp, hc⟩
    by_cases hbk : b ≤ k
    · exact ⟨ps, by omega, fun p hm => ⟨hp p hm, Ylen E h p (hp p hm)⟩, hc⟩
    · choose g hg1 hg2 using hc
      refine ⟨(List.finRange k).map g, by simp; omega,
        fun p hm => ?_, fun i => ⟨g i, by simp, hg2 i⟩⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hm
      exact ⟨hp _ (hg1 i), Ylen E h _ (hp _ (hg1 i))⟩
  · rintro ⟨ps, hl, hp, hc⟩
    exact ⟨ps, le_trans hl (min_le_left _ _), fun p hm => (hp p hm).1, hc⟩

def Yrow {m n : ℕ} (a : Fin m → Fin n → Bool) (i : Fin m) : List (OMA.S_mo_436831.Inc a) :=
  (List.finRange n).filterMap (fun j => if hj : a i j = true then some ⟨(i, j), hj⟩ else none)

theorem Yrow_mem {m n : ℕ} (a : Fin m → Fin n → Bool) (i : Fin m) (v : OMA.S_mo_436831.Inc a) :
    v ∈ Yrow a i ↔ v.val.1 = i := by
  obtain ⟨⟨i', j⟩, hv⟩ := v
  simp only [Yrow, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j', hj'⟩
    split_ifs at hj' with h
    simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hj'
    exact hj'.1.symm
  · intro he
    change i' = i at he
    subst he
    exact ⟨j, by simp [hv]⟩

theorem Yrow_chain {m n : ℕ} (a : Fin m → Fin n → Bool) (i : Fin m) :
    (Yrow a i).IsChain (@OMA.S_mo_436831.edge m n a) := by
  apply List.Pairwise.isChain
  apply List.Pairwise.filterMap _ _ (List.pairwise_lt_finRange n)
  intro j j' hjj' x hx x' hx'
  split_ifs at hx hx' with h1 h2
  simp only [Option.mem_def, Option.some.injEq] at hx hx'
  subst hx; subst hx'
  exact ⟨rfl, hjj'⟩

theorem Ychain_row {m n : ℕ} (a : Fin m → Fin n → Bool) (x : OMA.S_mo_436831.Inc a)
    (l : List (OMA.S_mo_436831.Inc a)) (hc : (x :: l).IsChain (@OMA.S_mo_436831.edge m n a)) :
    ∀ v ∈ x :: l, v.val.1 = x.val.1 := by
  haveI : Trans (@OMA.S_mo_436831.edge m n a) (@OMA.S_mo_436831.edge m n a)
      (@OMA.S_mo_436831.edge m n a) := ⟨fun h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩
  have hp := hc.pairwise
  intro v hv
  rcases List.mem_cons.1 hv with rfl | hv
  · rfl
  · exact ((List.pairwise_cons.1 hp).1 v hv).1.symm

theorem Yp2 (m n b : ℕ) (a : Fin m → Fin n → Bool) :
    (∃ s : Finset (Fin m), s.card ≤ b ∧ ∀ j, ∃ i ∈ s, a i j = true) ↔
      OMA.S_mo_436831.Covers (@OMA.S_mo_436831.edge m n a) (fun v => v.val.2) b := by
  classical
  constructor
  · rintro ⟨s, hs, hcov⟩
    refine ⟨s.toList.filterMap (fun i => if Yrow a i = [] then none else some (Yrow a i)), ?_, ?_, ?_⟩
    · exact (List.length_filterMap_le _ _).trans (by simpa using hs)
    · intro p hp
      obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hp
      split_ifs at hi with h0
      cases hi
      exact ⟨h0, Yrow_chain a i⟩
    · intro j
      obtain ⟨i, his, hij⟩ := hcov j
      have hmem : (⟨(i, j), hij⟩ : OMA.S_mo_436831.Inc a) ∈ Yrow a i := (Yrow_mem a i _).2 rfl
      have hne : Yrow a i ≠ [] := List.ne_nil_of_mem hmem
      refine ⟨Yrow a i, List.mem_filterMap.2 ⟨i, by simpa using his, by simp [hne]⟩, _, hmem, rfl⟩
  · rintro ⟨ps, hl, hp, hc⟩
    refine ⟨(ps.filterMap (fun p => p.head?.map (fun v => v.val.1))).toFinset, ?_, ?_⟩
    · exact (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans hl)
    · intro j
      obtain ⟨p, hp1, v, hv, hvj⟩ := hc j
      obtain ⟨hne, hch⟩ := hp p hp1
      obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hrow := Ychain_row a x l hch v hv
      refine ⟨v.val.1, ?_, ?_⟩
      · rw [List.mem_toFinset, List.mem_filterMap]
        exact ⟨x :: l, hp1, by simp [hrow]⟩
      · have := v.property; simp only at hvj; rw [← hvj]; exact this

theorem OMA.solution : type_of% @OMA.S_mo_436831.main :=
  ⟨Yp1, fun m n b a _ => Yp2 m n b a⟩
