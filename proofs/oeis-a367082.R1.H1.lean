import OMAReductions.R_oeis_a367082_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a367082_R1.H1 := by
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
  have hq : ∀ x y : ℕ, 0 < x → 0 < y → 0 < OMA.S_oeis_a367082.q x y := by
    intro x y hx hy
    unfold OMA.S_oeis_a367082.q
    split_ifs with h
    · have hbdd : BddAbove {p : ℕ | p.Prime ∧ (p ∣ x ↔ ¬ p ∣ y)} := by
        refine ⟨x + y, ?_⟩
        intro p hp
        have hp' : p.Prime ∧ (p ∣ x ↔ ¬ p ∣ y) := hp
        by_cases hpx : p ∣ x
        · have := Nat.le_of_dvd hx hpx
          omega
        · have hpy : p ∣ y := by
            by_contra hc
            exact hpx (hp'.2.mpr hc)
          have := Nat.le_of_dvd hy hpy
          omega
      have hmem := Nat.sSup_mem h hbdd
      exact hmem.1.pos
    · obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (x + y + 1)
      have hne : ({p : ℕ | p.Prime ∧ ¬ p ∣ x ∧ ¬ p ∣ y} : Set ℕ).Nonempty := by
        refine ⟨p, ?_⟩
        show p.Prime ∧ ¬ p ∣ x ∧ ¬ p ∣ y
        refine ⟨hp2, ?_, ?_⟩
        · intro hd
          have := Nat.le_of_dvd hx hd
          omega
        · intro hd
          have := Nat.le_of_dvd hy hd
          omega
      exact (Nat.sInf_mem hne).1.pos
  have hnext : ∀ L : List ℕ, 0 < L.getLastD 0 → 0 < L.dropLast.getLastD 0 →
      0 < OMA.S_oeis_a367082.next L := by
    intro L h1 h2
    have hqpos := hq _ _ h1 h2
    show 0 < sInf {m : ℕ | 0 < m ∧ m ∉ L ∧
      OMA.S_oeis_a367082.q (L.getLastD 0) (L.dropLast.getLastD 0) ∣ m}
    revert hqpos
    generalize OMA.S_oeis_a367082.q (L.getLastD 0) (L.dropLast.getLastD 0) = Q
    intro hqpos
    have hne : ({m : ℕ | 0 < m ∧ m ∉ L ∧ Q ∣ m} : Set ℕ).Nonempty := by
      refine ⟨Q * (L.sum + 1), ?_⟩
      show 0 < Q * (L.sum + 1) ∧ Q * (L.sum + 1) ∉ L ∧ Q ∣ Q * (L.sum + 1)
      refine ⟨Nat.mul_pos hqpos (Nat.succ_pos _), ?_, dvd_mul_right Q (L.sum + 1)⟩
      intro hm
      have h3 := hsum L _ hm
      have h4 : L.sum + 1 ≤ Q * (L.sum + 1) := by
        first
          | exact Nat.le_mul_of_pos_left _ hqpos
          | exact Nat.le_mul_of_pos_left hqpos
          | nlinarith
      revert h3 h4
      generalize Q * (L.sum + 1) = X
      intro h3 h4
      omega
    exact (Nat.sInf_mem hne).1
  have hs : ∀ k : ℕ, OMA.S_oeis_a367082.terms (k + 1) =
      OMA.S_oeis_a367082.terms k ++ [OMA.S_oeis_a367082.next (OMA.S_oeis_a367082.terms k)] :=
    fun k => rfl
  have hinv : ∀ k : ℕ, (∀ x ∈ OMA.S_oeis_a367082.terms k, 0 < x) ∧
      0 < (OMA.S_oeis_a367082.terms k).getLastD 0 ∧
      0 < (OMA.S_oeis_a367082.terms k).dropLast.getLastD 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ ([1, 2] : List ℕ) := hx
        simp at hx'
        omega
      · show 0 < ([1, 2] : List ℕ).getLastD 0
        decide
      · show 0 < ([1, 2] : List ℕ).dropLast.getLastD 0
        decide
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hn := hnext _ h2 h3
      rw [hs, List.getLastD_concat, List.dropLast_concat]
      refine ⟨?_, hn, h2⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h1 x hx
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact hn
  have hlen : ∀ k : ℕ, (OMA.S_oeis_a367082.terms k).length = k + 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hs, List.length_append, ih, List.length_singleton]
  have hgetD : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → ∀ i, i < l.length → 0 < l.getD i 0 := by
    intro l
    induction l with
    | nil => intro _ i hi; simp at hi
    | cons y t ih =>
      intro hpos i hi
      cases i with
      | zero =>
        rw [List.getD_cons_zero]
        exact hpos y (by simp)
      | succ i =>
        rw [List.getD_cons_succ]
        exact ih (fun x hx => hpos x (by simp [hx])) i (by simp at hi; omega)
  intro n hn
  have hn' : 1 ≤ n := hn
  show 1 ≤ (OMA.S_oeis_a367082.terms n).getD (n - 1) 0
  exact hgetD _ (hinv n).1 _ (by rw [hlen]; omega)
