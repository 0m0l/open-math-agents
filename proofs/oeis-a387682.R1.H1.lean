import OMAReductions.R_oeis_a387682_R1

-- Credit: @qwe75983

/-!
# Positivity for A387682

For either choice of rule there is a candidate above the entire history.
Keeping 1 in the history ensures that every new term exceeds 1, which is
needed when the next rule asks for a common factor with both leading terms.
-/

open OMA.S_oeis_a387682

namespace A387682

private theorem coprime_succ {x m : ℕ} (hd : x ∣ m) : Nat.gcd (1 + m) x = 1 := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.gcd_add_mul_left_left, Nat.gcd_one_left]

private theorem valid (l : List ℕ) (hx : 1 < l.getD 0 0) (hy : 1 < l.getD 1 0) :
    0 < OMA.S_oeis_a387682.next l ∧ OMA.S_oeis_a387682.next l ∉ l := by
  let x := l.getD 0 0
  let y := l.getD 1 0
  let m := x * y * (l.sum + 1)
  have dx : x ∣ m := dvd_mul_of_dvd_left (dvd_mul_right x y) _
  have dy : y ∣ m := dvd_mul_of_dvd_left (dvd_mul_left y x) _
  have hm : l.sum < m := Nat.lt_of_succ_le
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega : 0 < x) (by omega : 0 < y)))
  have fresh (k : ℕ) (hk : l.sum < k) : k ∉ l :=
    fun h => (Nat.not_le_of_lt hk) (List.le_sum_of_mem h)
  unfold OMA.S_oeis_a387682.next
  split
  · have h : {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k x ∧ 1 < Nat.gcd k y}.Nonempty :=
      ⟨m, by omega, fresh m hm, by rw [Nat.gcd_eq_right dx]; exact hx,
        by rw [Nat.gcd_eq_right dy]; exact hy⟩
    exact ⟨(Nat.sInf_mem h).1, (Nat.sInf_mem h).2.1⟩
  · have h : {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.gcd k x = 1 ∧ Nat.gcd k y = 1}.Nonempty :=
      ⟨1 + m, by omega, fresh _ (by omega), coprime_succ dx, coprime_succ dy⟩
    exact ⟨(Nat.sInf_mem h).1, (Nat.sInf_mem h).2.1⟩

private theorem history (n : ℕ) :
    1 ∈ terms n ∧ 1 < (terms n).getD 0 0 ∧ 1 < (terms n).getD 1 0 ∧
    (∀ m ∈ terms n, 0 < m) ∧ (terms n).length = n + 3 := by
  induction n with
  | zero => simp [terms, List.getD]
  | succ n ih =>
    obtain ⟨one, hx, hy, pos, len⟩ := ih
    obtain ⟨hp, hf⟩ := valid _ hx hy
    have hne : OMA.S_oeis_a387682.next (terms n) ≠ 1 := fun e => hf (e.symm ▸ one)
    rw [terms]
    refine ⟨List.mem_cons_of_mem _ one, ?_, ?_, ?_, ?_⟩
    · change 1 < OMA.S_oeis_a387682.next (terms n)
      omega
    · exact hx
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | h
      · exact hp
      · exact pos m h
    · rw [List.length_cons, len]

end A387682

theorem OMA.solution : OMA.R_oeis_a387682_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  obtain ⟨_, _, _, pos, len⟩ := A387682.history n
  have bound : n - 1 < (terms n).reverse.length := by rw [List.length_reverse, len]; omega
  change 0 < a n
  rw [a, if_neg (by omega), List.getD_eq_getElem _ 0 bound]
  exact pos _ (List.mem_reverse.mp (List.getElem_mem bound))
