import OMAStatements.S_mo_377606

open OMA.S_mo_377606

theorem OMA.solution : type_of% @OMA.S_mo_377606.main := by
  classical
  intro n l hb hi
  have hp : ∀ i j : Fin l.length, j < i → l.get j ∈ l.take i := by
    intro i j hj
    have hlt : j.val < (l.take i).length := by
      simp only [List.length_take]
      exact lt_min (show j.val < i.val from hj) j.isLt
    apply List.mem_iff_getElem.mpr
    refine ⟨j.val, hlt, ?_⟩
    simp
  have hnd : l.Nodup := by
    apply List.nodup_iff_injective_get.mpr
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨g, hg, hn⟩ := hi j
      exact False.elim (hn (hg _ (he ▸ hp j i h)))
    · exact h
    · obtain ⟨g, hg, hn⟩ := hi i
      exact False.elim (hn (hg _ (he.symm ▸ hp i j h)))
  let s : Finset (Fin n) := l.toFinsetᶜ
  have hc : s.card = n - l.length := by
    simp [s, Finset.card_compl, List.toFinset_card_of_nodup hnd]
  have hle : s.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb'
    have ha' : a ∉ l := by simpa [s] using ha
    have hb'' : b ∉ l := by simpa [s] using hb'
    have hfix := hb (Equiv.swap a b) (fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (fun h => ha' (h ▸ hx)) (fun h => hb'' (h ▸ hx)))
    have hval := congrArg (fun g : Equiv.Perm (Fin n) => g a) hfix
    simpa [eq_comm] using hval
  have hlower : n - 1 ≤ l.length := by omega
  apply Nat.le_antisymm _ hlower
  by_cases hz : l.length = 0
  · omega
  let i : Fin l.length := ⟨l.length - 1, by omega⟩
  obtain ⟨g, hg, hn⟩ := hi i
  have hm : g (l.get i) ∉ l := by
    intro hmem
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    have hjne : j ≠ i := by
      intro h
      subst j
      exact hn hj.symm
    have hjlt : j < i := by
      have hh : j.val ≠ i.val := fun h => hjne (Fin.ext h)
      change j.val < l.length - 1
      have := j.isLt
      change j.val ≠ l.length - 1 at hh
      omega
    have hgj := hg _ (hp i j hjlt)
    have hsame : l.get i = l.get j := g.injective (hj.symm.trans hgj.symm)
    exact hn (hj.symm.trans hsame.symm)
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨_, by simpa [s] using hm⟩
  omega
