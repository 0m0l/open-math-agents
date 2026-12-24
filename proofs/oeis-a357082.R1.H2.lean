import OMAReductions.R_oeis_a357082_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a357082_R1.H2 := by
  have hsum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
    intro l
    induction l with
    | nil => intro x hx; simp at hx
    | cons y t ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with h | h
      · omega
      · have := ih x h
        omega
  have hne : ∀ l : List ℕ, ({m | 0 < m ∧ m ∉ l ∧
      ¬ (OMA.S_oeis_a357082.bin (l.getLastD 0 + m)).IsInfix (l.flatMap OMA.S_oeis_a357082.bin)} :
      Set ℕ).Nonempty := by
    intro l
    obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (l.flatMap OMA.S_oeis_a357082.bin).length := ⟨_, rfl⟩
    refine ⟨P + l.sum + 1, ?_⟩
    simp only [Set.mem_setOf_eq]
    refine ⟨by omega, ?_, ?_⟩
    · intro hm
      have := hsum l _ hm
      omega
    · intro hinf
      have hlen := hinf.length_le
      have hpos : l.getLastD 0 + (P + l.sum + 1) ≠ 0 := by omega
      rw [OMA.S_oeis_a357082.bin, if_neg hpos, List.length_reverse] at hlen
      have hlt := Nat.lt_base_pow_length_digits (b := 2)
        (m := l.getLastD 0 + (P + l.sum + 1)) (by norm_num)
      have hpow := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hlen
      rw [← hP] at hpow
      have hfin := lt_of_lt_of_le hlt hpow
      omega
  have hnext : ∀ l : List ℕ, l ≠ [] → OMA.S_oeis_a357082.next l ∉ l := by
    intro l hl
    have hm := Nat.sInf_mem (hne l)
    unfold OMA.S_oeis_a357082.next
    rw [if_neg hl]
    exact hm.2.1
  have hpre : ∀ k i : ℕ, i < k → OMA.S_oeis_a357082.a i ∈ OMA.S_oeis_a357082.pre k := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      show OMA.S_oeis_a357082.a i ∈
        OMA.S_oeis_a357082.pre k ++ [OMA.S_oeis_a357082.next (OMA.S_oeis_a357082.pre k)]
      by_cases h : i < k
      · exact List.mem_append_left _ (ih i h)
      · have hik : i = k := by omega
        subst hik
        exact List.mem_append_right _ (List.mem_singleton_self _)
  have hnot : ∀ n : ℕ, OMA.S_oeis_a357082.a (n + 1) ∉ OMA.S_oeis_a357082.pre (n + 1) := by
    intro n
    have hl : OMA.S_oeis_a357082.pre (n + 1) ≠ [] := by
      show OMA.S_oeis_a357082.pre n ++ [OMA.S_oeis_a357082.next (OMA.S_oeis_a357082.pre n)] ≠ []
      simp
    exact hnext _ hl
  intro i j hij
  have hij' : OMA.S_oeis_a357082.a (i + 1) = OMA.S_oeis_a357082.a (j + 1) := hij
  rcases lt_trichotomy i j with h | h | h
  · have h1 := hpre (j + 1) (i + 1) (by omega)
    rw [hij'] at h1
    exact absurd h1 (hnot j)
  · exact h
  · have h1 := hpre (i + 1) (j + 1) (by omega)
    rw [← hij'] at h1
    exact absurd h1 (hnot i)
