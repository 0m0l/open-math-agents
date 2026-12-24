import OMAStatements.S_mo_157145
import Mathlib.Tactic

namespace RestrictionBounds

private lemma length_bound {r t : ℕ} (k : Fin r → ℤ)
    (h : ∀ i j, i < j → 1 ≤ k j - k i ∧ k j - k i ≤ (t : ℤ)) :
    r ≤ t + 1 := by
  cases r with
  | zero => omega
  | succ s =>
    have step (m : ℕ) (hm : m ≤ s) : (m : ℤ) ≤ k ⟨m, by omega⟩ - k 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        have e := (h ⟨m, by omega⟩ ⟨m+1, by omega⟩ (by simp)).1
        specialize ih (by omega)
        omega
    by_cases hs : s = 0
    · omega
    have e := (h 0 ⟨s, by omega⟩ (by change 0 < s; omega)).2
    have := step s le_rfl
    omega

private lemma unit_gap {a : ℕ} (ha : 1 ≤ a) {x y : ℤ}
    (h : (a : ℤ) * x - a * y = -1) : a = 1 ∧ y - x = 1 := by
  rw [← mul_sub] at h
  have hp : (0 : ℤ) < a := by omega
  have hx : x - y < 0 := by
    by_contra! e
    have := mul_nonneg hp.le e
    omega
  have := mul_le_mul_of_nonneg_left (show x - y ≤ -1 by omega) hp.le
  have ea : a = 1 := by omega
  subst a
  simp at h
  omega

end RestrictionBounds

open RestrictionBounds

theorem OMA.solution : type_of% @OMA.S_mo_157145.main := by
  intro P Q
  have vanish (n : ℕ) (hn : 1 ≤ n) (a b : ℤ) :
      (∀ p, P n p (a - b) = 0) ↔ 1 ≤ b - a ∧ b - a ≤ (n : ℤ) := by
    constructor
    · intro h
      constructor
      · by_contra! e
        have z := h 0
        simp only [P, if_pos, show 0 ≤ a - b by omega] at z
        apply (Nat.choose_pos _).ne' z
        omega
      · by_contra! e
        have z := h n
        simp only [P, if_pos, show n ≠ 0 by omega, show a - b ≤ -(n : ℤ) - 1 by omega] at z
        apply (Nat.choose_pos _).ne' z
        omega
    · intro h p
      dsimp [P]
      split_ifs <;> omega
  have dual (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (m : ℤ) (hp : p ≤ n) :
      P n p m = P n (n - p) (-m - (n : ℤ) - 1) := by
    dsimp [P]
    split_ifs <;> first | rfl | omega | congr 1 <;> omega
  have chi (u : ℤ) : (P 1 0 u : ℤ) - P 1 1 u = u + 1 := by
    simp [P, Nat.choose_one_right]
    split_ifs <;> omega
  have euler (u v : ℤ) :
      (Q 0 u v : ℤ) - Q 1 u v + Q 2 u v = (u + 1) * (v + 1) := by
    rw [← chi u, ← chi v]
    simp [Q]
    ring
  have qzero (u v : ℤ) : (∀ p, Q p u v = 0) ↔ u = -1 ∨ v = -1 := by
    constructor
    · intro h
      have e := euler u v
      simp only [h, Nat.cast_zero, sub_zero, add_zero] at e
      rcases mul_eq_zero.mp e.symm with h' | h' <;> omega
    · have z (p : ℕ) : P 1 p (-1) = 0 := by
        simpa using (vanish 1 le_rfl (-1) 0).mpr (by norm_num) p
      rintro (rfl | rfl) p <;> simp [Q, z]
  refine ⟨fun n hn => ⟨vanish n hn, dual n hn⟩, ?_, ?_, ⟨qzero, ?_, euler, ?_⟩, ?_⟩
  · intro n hn
    constructor
    · intro i
      rw [sub_self]
      constructor
      · simp [P]
      · intro p hp
        dsimp [P]
        split_ifs <;> omega
    · intro i j hij
      exact (vanish n hn _ _).mpr (by omega)
  · intro n d hn hd
    have dp : (0 : ℤ) < d := by omega
    constructor
    · intro r k h
      have bound : r ≤ n / d + 1 := by
        apply length_bound k
        intro i j hij
        have e := (vanish n hn _ _).mp (h i j hij)
        rw [← mul_sub] at e
        have pos : 1 ≤ k j - k i := by
          by_contra! hle
          have := mul_nonpos_of_nonneg_of_nonpos dp.le (show k j - k i ≤ 0 by omega)
          omega
        refine ⟨pos, ?_⟩
        have l : (k j - k i).toNat ≤ n / d := by
          apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
          rw [mul_comm]
          exact_mod_cast (show (d : ℤ) * ((k j - k i).toNat : ℤ) ≤ n by
            rw [Int.toNat_of_nonneg (by omega)]
            exact e.2)
        omega
      have lt := Nat.div_lt_self hn hd
      refine ⟨bound, by omega, fun hnd => ?_⟩
      rw [Nat.div_eq_of_lt hnd] at bound
      exact bound
    · refine ⟨fun i => (i.val : ℤ), ?_⟩
      intro i j hij
      apply (vanish n hn _ _).mpr
      dsimp only
      rw [← mul_sub]
      constructor
      · exact mul_pos dp (by omega)
      · have e : (d : ℤ) * (↑(n / d) : ℤ) ≤ n := by exact_mod_cast Nat.mul_div_le n d
        exact le_trans (mul_le_mul_of_nonneg_left (by omega) dp.le) e
  · intro p u v hp
    have d0 (x : ℤ) : P 1 1 (-x - 2) = P 1 0 x := by
      rw [show -x - 2 = -x - (↑(1 : ℕ) : ℤ) - 1 by omega]
      exact (dual 1 le_rfl 0 x (by decide)).symm
    have d1 (x : ℤ) : P 1 0 (-x - 2) = P 1 1 x := by
      rw [show -x - 2 = -x - (↑(1 : ℕ) : ℤ) - 1 by omega]
      exact (dual 1 le_rfl 1 x le_rfl).symm
    interval_cases p <;> simp [Q, d0, d1, add_comm]
  · intro col
    constructor
    · intro i
      simp [Q, P]
    · intro i j hij
      apply (qzero _ _).mpr
      revert hij
      fin_cases i <;> fin_cases j <;> decide
  · intro a b ha hb
    constructor
    · intro r k h
      have gap (i j : Fin r) (hij : i < j) : (a = 1 ∨ b = 1) ∧ k j - k i = 1 := by
        rcases (qzero _ _).mp (h i j hij) with e | e
        · obtain ⟨f, g⟩ := unit_gap ha e
          exact ⟨Or.inl f, g⟩
        · obtain ⟨f, g⟩ := unit_gap hb e
          exact ⟨Or.inr f, g⟩
      have l : r ≤ 1 + 1 := length_bound k (by
        intro i j hij
        have := gap i j hij
        omega)
      refine ⟨l, by omega, fun h1 h2 => ?_⟩
      apply length_bound (t := 0) k
      intro i j hij
      have := gap i j hij
      omega
    · intro h
      refine ⟨fun i => (i.val : ℤ), ?_⟩
      intro i j hij
      apply (qzero _ _).mpr
      rcases h with rfl | rfl
      · left
        simp only [Nat.cast_one, one_mul]
        omega
      · right
        simp only [Nat.cast_one, one_mul]
        omega
