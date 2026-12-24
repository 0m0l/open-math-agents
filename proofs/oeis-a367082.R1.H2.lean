import OMAReductions.R_oeis_a367082_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a367082_R1.H2 := by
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
  have hneS : ∀ L : List ℕ, 0 < L.getLastD 0 → 0 < L.dropLast.getLastD 0 →
      ({m : ℕ | 0 < m ∧ m ∉ L ∧
        OMA.S_oeis_a367082.q (L.getLastD 0) (L.dropLast.getLastD 0) ∣ m} : Set ℕ).Nonempty := by
    intro L h1 h2
    have hqpos := hq _ _ h1 h2
    revert hqpos
    generalize OMA.S_oeis_a367082.q (L.getLastD 0) (L.dropLast.getLastD 0) = Q
    intro hqpos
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
  have hmemS : ∀ L : List ℕ, 0 < L.getLastD 0 → 0 < L.dropLast.getLastD 0 →
      OMA.S_oeis_a367082.next L ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧
        OMA.S_oeis_a367082.q (L.getLastD 0) (L.dropLast.getLastD 0) ∣ m} :=
    fun L h1 h2 => Nat.sInf_mem (hneS L h1 h2)
  have hnext : ∀ L : List ℕ, 0 < L.getLastD 0 → 0 < L.dropLast.getLastD 0 →
      0 < OMA.S_oeis_a367082.next L := fun L h1 h2 => (hmemS L h1 h2).1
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
  have hgetmem : ∀ (l : List ℕ) (i : ℕ), i < l.length → l.getD i 0 ∈ l := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons y t ih =>
      intro i hi
      cases i with
      | zero =>
        rw [List.getD_cons_zero]
        simp
      | succ i =>
        rw [List.getD_cons_succ]
        exact List.mem_cons_of_mem _ (ih i (by simp at hi; omega))
  have hstab1 : ∀ k j : ℕ, j < k + 2 → (OMA.S_oeis_a367082.terms (k + 1)).getD j 0 = (OMA.S_oeis_a367082.terms k).getD j 0 := by
    intro k j hj
    have hjl : j < (OMA.S_oeis_a367082.terms k).length := by rw [hlen]; omega
    rw [hs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hjl]
  have hnew : ∀ k : ℕ, (OMA.S_oeis_a367082.terms (k + 1)).getD (k + 2) 0 = OMA.S_oeis_a367082.next (OMA.S_oeis_a367082.terms k) := by
    intro k
    rw [hs, List.getD_eq_getElem?_getD, ← hlen k, List.getElem?_concat_length, Option.getD_some]
  have hstab : ∀ j d : ℕ, (OMA.S_oeis_a367082.terms (j + d)).getD j 0 = (OMA.S_oeis_a367082.terms j).getD j 0 := by
    intro j d
    induction d with
    | zero => rfl
    | succ d ih =>
      show (OMA.S_oeis_a367082.terms (j + d + 1)).getD j 0 = _
      rw [hstab1 (j + d) j (by omega), ih]
  have hc : ∀ k j : ℕ, j < k + 2 → (OMA.S_oeis_a367082.terms j).getD j 0 = (OMA.S_oeis_a367082.terms k).getD j 0 := by
    intro k j hj
    by_cases hjk : j ≤ k
    · obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
      exact (hstab j d).symm
    · have hj1 : j = k + 1 := by omega
      subst hj1
      exact hstab1 k (k + 1) (by omega)
  have hc0 : (OMA.S_oeis_a367082.terms 0).getD 0 0 = 1 := rfl
  have hc1 : (OMA.S_oeis_a367082.terms 1).getD 1 0 = 2 := by
    exact (hstab1 0 1 (by omega)).trans rfl
  have hc2 : ∀ k : ℕ, (OMA.S_oeis_a367082.terms (k + 2)).getD (k + 2) 0 = OMA.S_oeis_a367082.next (OMA.S_oeis_a367082.terms k) := by
    intro k
    show (OMA.S_oeis_a367082.terms (k + 1 + 1)).getD (k + 2) 0 = _
    rw [hstab1 (k + 1) (k + 2) (by omega), hnew k]
  have hdist : ∀ i j : ℕ, j < i → (OMA.S_oeis_a367082.terms i).getD i 0 ≠ (OMA.S_oeis_a367082.terms j).getD j 0 := by
    intro i j hji
    by_cases hi2 : i < 2
    · have hi1 : i = 1 := by omega
      have hj0 : j = 0 := by omega
      subst hi1
      subst hj0
      rw [hc1, hc0]
      decide
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
      rw [hc2 k, hc k j hji]
      intro heq
      have hmem := hgetmem (OMA.S_oeis_a367082.terms k) j (by rw [hlen]; omega)
      rw [← heq] at hmem
      exact (hmemS (OMA.S_oeis_a367082.terms k) (hinv k).2.1 (hinv k).2.2).2.1 hmem
  have ha : ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a367082.a n = (OMA.S_oeis_a367082.terms (n - 1)).getD (n - 1) 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show (OMA.S_oeis_a367082.terms (k + 1)).getD (k + 1 - 1) 0 = (OMA.S_oeis_a367082.terms (k + 1 - 1)).getD (k + 1 - 1) 0
    rw [Nat.add_sub_cancel]
    exact hstab1 k k (by omega)
  intro i hi j hj hij
  have hi' : 1 ≤ i := hi
  have hj' : 1 ≤ j := hj
  rw [ha i hi', ha j hj'] at hij
  rcases lt_trichotomy (i - 1) (j - 1) with h | h | h
  · exact absurd hij.symm (hdist _ _ h)
  · omega
  · exact absurd hij (hdist _ _ h)
