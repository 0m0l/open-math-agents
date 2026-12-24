import OMAReductions.R_oeis_a268630_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a268630_R1.H1 := by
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
  have hne : ∀ p : List ℕ,
      ({m : ℕ | m ∉ p ∧ (p.getLastD 0 ^ 2 + m).Prime} : Set ℕ).Nonempty := by
    intro p
    generalize p.getLastD 0 ^ 2 = L2
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (L2 + p.sum + 1)
    refine ⟨q - L2, ?_⟩
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hm
      have := hsum p _ hm
      omega
    · have hq : L2 + (q - L2) = q := by omega
      rw [hq]
      exact hq2
  have hcat : ∀ (p : List ℕ) (x : ℕ), (p ++ [x]).getLastD 0 = x := by
    intro p x
    first
      | simp
      | simp [List.getLastD_eq_getLast?]
      | simp [List.getLastD_eq_getLast?, List.getLast?_append]
  have hS : ∀ n : ℕ, OMA.S_oeis_a268630.a (n + 1) =
      sInf {m : ℕ | m ∉ OMA.S_oeis_a268630.pre n ∧
        ((OMA.S_oeis_a268630.pre n).getLastD 0 ^ 2 + m).Prime} := by
    intro n
    show (OMA.S_oeis_a268630.pre n ++ [sInf {m : ℕ | m ∉ OMA.S_oeis_a268630.pre n ∧
        ((OMA.S_oeis_a268630.pre n).getLastD 0 ^ 2 + m).Prime}]).getLastD 0 = _
    exact hcat _ _
  have hmem : ∀ k i : ℕ, i ≤ k → OMA.S_oeis_a268630.a i ∈ OMA.S_oeis_a268630.pre k := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      show ([0] : List ℕ).getLastD 0 ∈ ([0] : List ℕ)
      first | simp | decide | rfl
    | succ k ih =>
      intro i hi
      show OMA.S_oeis_a268630.a i ∈ OMA.S_oeis_a268630.pre k ++
        [sInf {m : ℕ | m ∉ OMA.S_oeis_a268630.pre k ∧
          ((OMA.S_oeis_a268630.pre k).getLastD 0 ^ 2 + m).Prime}]
      by_cases h : i ≤ k
      · exact List.mem_append_left _ (ih i h)
      · have hik : i = k + 1 := by omega
        subst hik
        rw [hS k]
        exact List.mem_append_right _ (List.mem_singleton_self _)
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h1 := hmem j' i (by omega)
    rw [hij, hS j'] at h1
    exact absurd h1 (Nat.sInf_mem (hne (OMA.S_oeis_a268630.pre j'))).1
  · exact h
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have h1 := hmem i' j (by omega)
    rw [← hij, hS i'] at h1
    exact absurd h1 (Nat.sInf_mem (hne (OMA.S_oeis_a268630.pre i'))).1
