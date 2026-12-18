import OMAReductions.R_oeis_a354255_R1

open OMA.S_oeis_a354255

namespace EvenWindow

private theorem len (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem last (k : ℕ) : b (k+1) = next (terms k) := by
  simp [b, terms, List.getD_eq_getElem?_getD, List.getElem?_append_right, len]

private theorem entry {k i : ℕ} (h : i < k) :
    (terms k)[i]'(by simpa [len] using h) = b (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : i < k
    · have hl : i < (terms k).length := by simpa [len] using hk
      simp only [terms, List.getElem_append_left hl]
      exact ih hk
    · obtain rfl : i = k := by omega
      simp [terms, List.getElem_append_right, len, last]

private theorem chosen (L : List ℕ) (pos : ∀ x ∈ L, 0 < x) :
    0 < next L ∧ next L ∉ L ∧
    ∀ x ∈ L.drop (L.length - (L.length + 1)/2), Nat.Coprime (next L) x := by
  classical
  let M := L.toFinset.sup id
  obtain ⟨p, hM, hp⟩ := Nat.exists_infinite_primes (M+1)
  have bound {x : ℕ} (hx : x ∈ L) : x < p := by
    have le : x ≤ M := Finset.le_sup (f := id) (List.mem_toFinset.mpr hx)
    omega
  unfold next
  apply Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ t ∉ L ∧
    ∀ x ∈ L.drop (L.length - (L.length + 1)/2), Nat.Coprime t x})
  refine ⟨p, hp.pos, fun h => (bound h).false, ?_⟩
  intro x h
  have hx : x ∈ L := List.mem_of_mem_drop h
  exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (pos x hx) (bound hx))

private theorem positive (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ih x h
    · have eq : x = next (terms k) := by simpa using h
      exact eq ▸ (chosen (terms k) ih).1

end EvenWindow

theorem OMA.solution : OMA.R_oeis_a354255_R1.H1 := by
  intro n m hn he hnm hmn hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  let d := (terms k).length - ((terms k).length+1)/2
  have hd : d ≤ n-1 := by dsimp [d]; rw [EvenWindow.len]; omega
  let j := n-1-d
  have hj : j < ((terms k).drop d).length := by
    simp only [List.length_drop, EvenWindow.len]
    dsimp [j]
    omega
  have eq : d+j = n-1 := by dsimp [j]; omega
  have member := List.getElem_mem (l := (terms k).drop d) (n := j) hj
  rw [List.getElem_drop, EvenWindow.entry (by omega : d+j < k), eq, Nat.sub_add_cancel hn] at member
  have cop := (EvenWindow.chosen (terms k) (EvenWindow.positive k)).2.2 (b n) member
  rw [← EvenWindow.last] at cop
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp hm) (even_iff_two_dvd.mp he) cop
