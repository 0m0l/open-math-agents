import OMAReductions.R_oeis_a255833_R2

-- Credit: @Deldor14

open Finset

theorem OMA.solution : OMA.R_oeis_a255833_R2.H1 := by
  intro m L hm hL hlen
  let P (j : ℕ) := (L.take j).prod
  have pos (j : ℕ) : 0 < P j := by
    apply List.prod_pos
    intro x hx
    exact lt_of_lt_of_le (by decide : 0 < 2) (hL x (List.mem_of_mem_take hx)).1
  have step (i : ℕ) (hi : i < L.length) : P i < P (i+1) := by
    have h := (hL L[i] (List.getElem_mem hi)).1
    unfold P
    rw [List.take_succ_eq_append_getElem hi, List.prod_append, List.prod_singleton]
    exact lt_mul_of_one_lt_right (pos i) h
  have grow {i j : ℕ} (h : i < j) (hj : j ≤ L.length) : P i < P j := by
    induction j, h using Nat.le_induction with
    | base => exact step i (by omega)
    | succ j h ih => exact (ih (by omega)).trans (step j (by omega))
  -- Take m+4 prefix lengths in increasing order with a common product residue.
  obtain ⟨r, _, hr⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := range L.length) (t := range m) (n := m + 4) (f := fun i => P i % m)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ hm)) (nonempty_range_iff.mpr hm.ne')
    (by simpa using hlen)
  let S := (range L.length).filter fun i => P i % m = r
  let a : Fin (m+4) ↪o ℕ := S.orderEmbOfCardLe hr
  have ha (i : Fin (m+4)) : a i < L.length ∧ P (a i) % m = r := by
    have hi : a i ∈ S := S.orderEmbOfCardLe_mem hr i
    exact ⟨mem_range.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  let W (i : Fin (m+4)) := ((L.take (a i)).drop (a 0)).prod
  have splitP (i : Fin (m+4)) : P (a 0) * W i = P (a i) := by
    have hle : a 0 ≤ a i := a.monotone (Fin.zero_le i)
    have h := congrArg List.prod (List.take_append_drop (a 0) (L.take (a i)))
    rw [List.prod_append, List.take_take, min_eq_left hle] at h
    exact h
  have strict : StrictMono W := by
    intro i j hij
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (P (a 0)))
    rw [splitP, splitP]
    exact grow (a.strictMono hij) (ha j).1.le
  have unit : m.Coprime (P (a 0)) := by
    apply Nat.coprime_list_prod_right_iff.mpr
    intro x hx
    exact (hL x (List.mem_of_mem_take hx)).2.symm
  -- The first quotient is one. Discard it and the next to guarantee a lower bound of three.
  have h0 : W 0 = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (pos (a 0))
    rw [splitP, mul_one]
  let e (i : Fin (m+2)) : Fin (m+4) := ⟨i.val + 2, by omega⟩
  have he : StrictMono e := by
    intro i j hij
    exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 2)
  refine ⟨fun i => W (e i), (strict.comp he).injective, ?_⟩
  intro i
  refine ⟨?_, ?_, ?_⟩
  · have h1 := strict (show (0 : Fin (m+4)) < 1 by change (0 : ℕ) < 1; exact Nat.zero_lt_one)
    have h2 := strict (show (1 : Fin (m+4)) < e i by
      change 1 < i.val + 2
      omega)
    change 3 ≤ W (e i)
    omega
  · refine dvd_trans (show W (e i) ∣ P (a (e i)) from ⟨P (a 0), by rw [mul_comm, splitP]⟩) ?_
    refine ⟨(L.drop (a (e i))).prod, ?_⟩
    unfold P
    rw [← List.prod_append, List.take_append_drop]
  · apply Nat.ModEq.cancel_left_of_coprime unit
    rw [splitP, mul_one]
    exact (ha (e i)).2.trans (ha 0).2.symm
