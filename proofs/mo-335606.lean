import OMAStatements.S_mo_335606

open OMA.S_mo_335606

lemma mo335606_first_eq_two {a b c : ZMod 2} (hab : a ≠ b) (hbc : b ≠ c) :
    a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | rfl | exact (hab rfl).elim | exact (hbc rfl).elim

lemma mo335606_avoid_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : ZMod n) :
    ∃ c : ZMod n, c ≠ a ∧ c ≠ b := by
  classical
  have hc : ({a, b} : Finset (ZMod n)).card ≤ 2 := by
    calc
      _ ≤ ({b} : Finset (ZMod n)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  have hlt : ({a, b} : Finset (ZMod n)).card < (Finset.univ : Finset (ZMod n)).card := by
    rw [Finset.card_univ, ZMod.card]
    omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨c, by simpa using hc⟩

theorem OMA.solution : type_of% @OMA.S_mo_335606.main := by
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  classical
  constructor
  · intro S hS hcard
    obtain ⟨x, hx⟩ := hS
    by_cases h : ∃ t ∈ S, t.1 ≠ x.1
    · obtain ⟨t, ht, htx⟩ := h
      have hb : boundary S = Sᶜ := by
        ext v
        change (v ∉ S ∧ ∃ q ∈ S, q.1 ≠ v.1) ↔ v ∉ S
        refine ⟨And.left, fun hv => ⟨hv, ?_⟩⟩
        by_cases hvx : x.1 = v.1
        · exact ⟨t, ht, fun htv => htx (htv.trans hvx.symm)⟩
        · exact ⟨x, hx, hvx⟩
      have hsum : S.ncard + (Sᶜ).ncard = 2 * n := by
        rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_prod,
          ZMod.card, ZMod.card]
      rw [hb]
      omega
    · obtain ⟨a, ha⟩ := exists_ne x.1
      let f : ZMod n → Vertex n := fun j => (a, j)
      have hsub : Set.range f ⊆ boundary S := by
        rintro _ ⟨j, rfl⟩
        refine ⟨?_, x, hx, Ne.symm ha⟩
        intro hj
        exact h ⟨f j, hj, ha⟩
      have hf : Function.Injective f := fun _ _ he => congrArg Prod.snd he
      have hfcard : (Set.range f).ncard = n := by
        rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, ZMod.card]
      have hle := Set.ncard_le_ncard hsub
      rw [hfcard] at hle
      exact hcard.trans hle
  · intro x y z hxy hyz _
    have hxz : x.1 = z.1 := mo335606_first_eq_two hxy hyz
    obtain ⟨c, hcy, hcd⟩ := mo335606_avoid_two hn y.2 ((z - y) + x).2
    let w : Vertex n := (y.1, c)
    refine ⟨w, ?_, hxy, ?_, ?_, ?_, ?_⟩
    · intro he
      exact hcy (congrArg Prod.snd he)
    · exact fun he => hxy (hxz.trans he.symm)
    · abel
    · intro he
      exact hcy (congrArg Prod.snd (sub_left_inj.mp he : w = y))
    · intro he
      have hw : w = (z - y) + x := by
        rw [← he, sub_add_cancel]
      exact hcd (congrArg Prod.snd hw)
