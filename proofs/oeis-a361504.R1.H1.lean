import OMAReductions.R_oeis_a361504_R1

-- The least prime not dividing a positive product exists, so p * (sum + 1) shows each
-- candidate set is nonempty: terms stay positive and duplicate free, and the list only grows.

namespace OMAHelp_a361504
open OMA.S_oeis_a361504

theorem lndp_pos (x : ℕ) (hx : 0 < x) : 0 < leastNonDivPrime x := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (x + 1)
  have hmem : p ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ x} :=
    ⟨hp2, fun hd => absurd (Nat.le_of_dvd hx hd) (by omega)⟩
  exact (Nat.sInf_mem ⟨p, hmem⟩).1.pos

theorem fresh (l : List ℕ) (hl : ∀ y ∈ l, 0 < y) (h0 : l.getD 0 0 ≠ 0) (h1 : l.getD 1 0 ≠ 0) :
    0 < next l ∧ next l ∉ l := by
  have hp := lndp_pos (l.getD 1 0 * l.getD 0 0) (by positivity)
  set p := leastNonDivPrime (l.getD 1 0 * l.getD 0 0)
  have hne : p * (l.sum + 1) ∈ {m : ℕ | 0 < m ∧ p ∣ m ∧ m ∉ l} := by
    refine ⟨by positivity, Dvd.intro _ rfl, fun hm => ?_⟩
    have h1 := List.le_sum_of_mem hm
    have h2 : l.sum + 1 ≤ p * (l.sum + 1) := Nat.le_mul_of_pos_left _ hp
    omega
  have := Nat.sInf_mem ⟨_, hne⟩
  exact ⟨this.1, this.2.2⟩

theorem inv (k : ℕ) : (∀ y ∈ terms k, 0 < y) ∧ 2 ≤ (terms k).length ∧ (terms k).Nodup := by
  induction k with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨hpos, hlen, hnd⟩ := ih
    have h0 : (terms k).getD 0 0 ≠ 0 := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact (hpos _ (List.getElem_mem _)).ne'
    have h1 : (terms k).getD 1 0 ≠ 0 := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact (hpos _ (List.getElem_mem _)).ne'
    obtain ⟨f1, f2⟩ := fresh _ hpos h0 h1
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rw [terms, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact f1
      · exact hpos y hy
    · simp only [terms, List.length_cons]; omega
    · rw [terms]; exact List.nodup_cons.2 ⟨f2, hnd⟩

theorem len (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

theorem stable (N d i : ℕ) (hi : i < N + 2) :
    (terms (N + d)).reverse.getD i 0 = (terms N).reverse.getD i 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, terms, List.reverse_cons,
      List.getD_append _ _ _ _ (by rw [List.length_reverse, len]; omega), ih]
end OMAHelp_a361504

open OMA.S_oeis_a361504 OMAHelp_a361504 in
theorem OMA.solution : OMA.R_oeis_a361504_R1.H1 := by
  have key : ∀ n N, 1 ≤ n → n ≤ N → A359804 n = (terms N).reverse.getD (n - 1) 0 := by
    intro n N hn hN
    unfold A359804
    rw [if_neg (by omega), show N = n + (N - n) by omega, stable n (N - n) (n - 1) (by omega)]
  refine ⟨fun k hk => ?_, fun i j hi hj he => ?_⟩
  · rw [key k k hk le_rfl, List.getD_eq_getElem _ _ (by rw [List.length_reverse, len]; omega)]
    exact (inv k).1 _ (List.mem_reverse.1 (List.getElem_mem _))
  · set N := max i j
    rw [key i N hi (le_max_left _ _), key j N hj (le_max_right _ _)] at he
    have hl : (terms N).reverse.length = N + 2 := by rw [List.length_reverse, len]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
    have := (List.nodup_reverse.2 (inv N).2.2).getElem_inj_iff.1 he
    omega
