import OMAReductions.R_oeis_a358175_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace A358175Proof
open OMA.S_oeis_a358175

private theorem length_terms (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (next (terms n) :: terms n).length = (n+1)+3
    rw [List.length_cons, ih]

private theorem sum_bound (n : ℕ) : 2 ≤ ((terms n).map aliquot).sum := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    simp only [terms, List.map_cons, List.sum_cons]
    omega

private theorem next_spec (l : List ℕ) (hs : 2 ≤ (l.map aliquot).sum) :
    0 < next l ∧ next l ∉ l := by
  classical
  let s := (l.map aliquot).sum
  let m := s * (l.sum + 1)
  have hm : l.sum < m := by
    have hs' : 2 ≤ s := hs
    change l.sum < s * (l.sum + 1)
    calc
      l.sum < l.sum + 1 := by omega
      _ = 1 * (l.sum + 1) := by simp
      _ ≤ s * (l.sum + 1) := Nat.mul_le_mul_right _ (by omega)
  have hm' : m ∉ l := by
    intro h
    have := List.le_sum_of_mem h
    omega
  have hd : s ∣ m := ⟨_, rfl⟩
  have hg : 1 < Nat.gcd m s := by
    rw [Nat.gcd_comm, Nat.gcd_eq_left_iff_dvd.mpr hd]
    exact hs
  have hn : {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k s}.Nonempty :=
    ⟨m, by omega, hm', hg⟩
  exact ⟨(Nat.sInf_mem hn).1, (Nat.sInf_mem hn).2.1⟩

private theorem fresh (n : ℕ) : next (terms n) ∉ terms n :=
  (next_spec _ (sum_bound n)).2

private theorem positive (n : ℕ) : ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (next_spec _ (sum_bound n)).1
    · exact ih _ hx

private theorem mem_mono {i j : ℕ} (h : i ≤ j) {x : ℕ} :
    x ∈ terms i → x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact id
  | succ j h ih =>
    intro hx
    exact List.mem_cons_of_mem _ (ih hx)

private theorem head_mem (n : ℕ) : (terms n).headD 0 ∈ terms n := by
  cases n with
  | zero => decide
  | succ n => simp [terms]

private theorem head_ne {i j : ℕ} (h : i < j) :
    (terms i).headD 0 ≠ (terms j).headD 0 := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    have hm := mem_mono (show i ≤ j by omega) (head_mem i)
    rw [he, terms] at hm
    exact fresh j hm

private theorem a_shift (n : ℕ) : a (n + 3) = (terms n).headD 0 := by
  unfold a
  have hl : n + 3 - 1 < (terms (n + 3 - 1)).length := by rw [length_terms]; omega
  rw [List.getD_reverse _ hl, length_terms]
  have hi : n + 3 - 1 + 3 - 1 - (n + 3 - 1) = 2 := by omega
  rw [hi]
  rw [show n + 3 - 1 = ((n + 1) + 1) by omega, terms, terms]
  change (terms n).getD 0 0 = (terms n).headD 0
  cases terms n <;> rfl

private theorem a_one : a 1 = 1 := rfl
private theorem a_two : a 2 = 2 := rfl

private theorem head_ne_small (n : ℕ) : (terms n).headD 0 ≠ 1 ∧ (terms n).headD 0 ≠ 2 := by
  have hm1 : 1 ∈ terms n := mem_mono (Nat.zero_le n) (by decide)
  have hm2 : 2 ∈ terms n := mem_mono (Nat.zero_le n) (by decide)
  cases n with
  | zero => decide
  | succ n =>
    change next (terms n) ≠ 1 ∧ next (terms n) ≠ 2
    constructor
    · intro h
      exact fresh n (h.symm ▸ (mem_mono (Nat.zero_le n) (by decide : 1 ∈ terms 0)))
    · intro h
      exact fresh n (h.symm ▸ (mem_mono (Nat.zero_le n) (by decide : 2 ∈ terms 0)))

end A358175Proof

open OMA.S_oeis_a358175

theorem OMA.solution : OMA.R_oeis_a358175_R1.H2 := by
  intro x hx y hy he
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  have small (z : ℕ) (hz : 3 ≤ z) : a z ≠ 1 ∧ a z ≠ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, z = k + 3 := ⟨z - 3, by omega⟩
    rw [A358175Proof.a_shift]
    exact A358175Proof.head_ne_small k
  have forward (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
    intro eq
    by_cases h1 : i = 1
    · subst i
      rw [A358175Proof.a_one] at eq
      by_cases h2 : j = 2
      · subst j
        rw [A358175Proof.a_two] at eq
        omega
      · exact (small j (by omega)).1 eq.symm
    · by_cases h2 : i = 2
      · subst i
        rw [A358175Proof.a_two] at eq
        exact (small j (by omega)).2 eq.symm
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
        obtain ⟨l, rfl⟩ : ∃ l, j = l + 3 := ⟨j - 3, by omega⟩
        rw [A358175Proof.a_shift, A358175Proof.a_shift] at eq
        exact A358175Proof.head_ne (show k < l by omega) eq
  rcases lt_trichotomy x y with h | h | h
  · exact (forward x y hx h he).elim
  · exact h
  · exact (forward y x hy h he.symm).elim

