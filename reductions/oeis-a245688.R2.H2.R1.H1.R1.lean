import OMAReductions.R_oeis_a245688_R2_H2_R1

-- Reduction oeis-a245688.R2.H2.R1.H1.R1 of step oeis-a245688.R2.H2.R1.H1
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a245688_R2_H2_R1_H1_R1

open OMA.S_oeis_a245688 OMA.R_oeis_a245688_R2_H2_R1

private lemma lucas_eq_fib_add : ∀ k : ℕ, lucas (k + 1) = Nat.fib k + Nat.fib (k + 2)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have ih1 := lucas_eq_fib_add k
    have ih2 := lucas_eq_fib_add (k + 1)
    change lucas (k + 2) + lucas (k + 1) = Nat.fib (k + 2) + Nat.fib (k + 4)
    rw [ih2, ih1, show k + 1 + 2 = k + 3 by omega, show k + 2 + 1 = k + 3 by omega,
        Nat.fib_add_two (n := k + 2), Nat.fib_add_two (n := k + 1), Nat.fib_add_two (n := k)]
    omega

private lemma cassini_int : ∀ m : ℕ,
    (Nat.fib (m + 1) : ℤ) ^ 2 - (Nat.fib m : ℤ) * (Nat.fib (m + 2) : ℤ) = (-1 : ℤ) ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := cassini_int m
    have h1 : (Nat.fib (m + 2) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := m)
    have h2 : (Nat.fib (m + 3) : ℤ) = (Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 2) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := m + 1)
    rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega, h2, h1]
    calc ((Nat.fib m : ℤ) + Nat.fib (m + 1)) ^ 2 -
          Nat.fib (m + 1) * (Nat.fib (m + 1) + (Nat.fib m + Nat.fib (m + 1)))
        = -((Nat.fib (m + 1) : ℤ) ^ 2 - Nat.fib m * (Nat.fib m + Nat.fib (m + 1))) := by ring
      _ = -((-1 : ℤ) ^ m) := by rw [← h1, ih]
      _ = (-1 : ℤ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma odd_consecutive_is_lucas {n j k : ℕ} (hj_gt : 5 < Nat.fib j)
    (hj_odd : j % 2 = 1) (hk : k = j + 2)
    (hprod : n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k) :
    ∃ m : ℕ, n = lucas (2 * m) := by
  have hj_ge1 : 1 ≤ j := by
    by_contra h
    have : j = 0 := by omega
    subst this; simp at hj_gt
  let m : ℕ := (j + 1) / 2
  have hj_eq : j = 2 * m - 1 := by dsimp [m]; omega
  have hk_eq : k = 2 * m + 1 := by dsimp [m]; omega
  have hL_eq : lucas (2 * m) = Nat.fib (2 * m - 1) + Nat.fib (2 * m + 1) := by
    have h := lucas_eq_fib_add (2 * m - 1)
    rwa [show 2 * m - 1 + 1 = 2 * m by omega,
         show 2 * m - 1 + 2 = 2 * m + 1 by omega] at h
  have hcas := cassini_int (2 * m - 1)
  rw [show 2 * m - 1 + 1 = 2 * m by omega,
      show 2 * m - 1 + 2 = 2 * m + 1 by omega] at hcas
  have hpow : (-1 : ℤ) ^ (2 * m - 1) = -1 := by
    have : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
    exact Odd.neg_one_pow this
  rw [hpow] at hcas
  have hfib_step : Nat.fib (2 * m + 1) = Nat.fib (2 * m - 1) + Nat.fib (2 * m) := by
    have h := Nat.fib_add_two (n := 2 * m - 1)
    rwa [show 2 * m - 1 + 1 = 2 * m by omega,
         show 2 * m - 1 + 2 = 2 * m + 1 by omega] at h
  have hL_sq : (lucas (2 * m) : ℤ) ^ 2 + 1 =
      5 * (Nat.fib (2 * m - 1) : ℤ) * (Nat.fib (2 * m + 1) : ℤ) := by
    rw [hL_eq]; push_cast
    have hfs : (Nat.fib (2 * m + 1) : ℤ) = Nat.fib (2 * m - 1) + Nat.fib (2 * m) := by
      exact_mod_cast hfib_step
    rw [hfs] at hcas ⊢
    ring_nf at hcas ⊢
    linarith [hcas]
  have hprod_z : (n : ℤ) ^ 2 + 1 =
      5 * (Nat.fib (2 * m - 1) : ℤ) * (Nat.fib (2 * m + 1) : ℤ) := by
    rw [hj_eq, hk_eq] at hprod
    exact_mod_cast hprod
  have hsq : (n : ℤ) ^ 2 = (lucas (2 * m) : ℤ) ^ 2 := by linarith
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hL0 : (0 : ℤ) ≤ lucas (2 * m) := Int.natCast_nonneg (lucas (2 * m))
  have heq_z : (n : ℤ) = (lucas (2 * m) : ℤ) := by nlinarith
  exact ⟨m, by exact_mod_cast heq_z⟩

private lemma fib_mod8_shift : ∀ r : ℕ,
    Nat.fib (r + 12) % 8 = Nat.fib r % 8 ∧ Nat.fib (r + 13) % 8 = Nat.fib (r + 1) % 8
  | 0 => by decide
  | r + 1 => by
    have ih := fib_mod8_shift r
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih.2, ?_⟩
    have h1 := Nat.fib_add_two (n := r + 12)
    have h2 := Nat.fib_add_two (n := r)
    rw [show r + 1 + 13 = r + 12 + 2 by omega, show r + 1 + 1 = r + 2 by omega, h1, h2,
        show r + 12 + 1 = r + 13 by omega]
    omega

private lemma fib_mod8_eq (i : ℕ) : Nat.fib i % 8 = Nat.fib (i % 12) % 8 := by
  have hadd : ∀ q r : ℕ, Nat.fib (r + 12 * q) % 8 = Nat.fib r % 8 := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      calc Nat.fib (r + 12 * (q + 1)) % 8
          = Nat.fib ((r + 12 * q) + 12) % 8 := by
              rw [show r + 12 * (q + 1) = (r + 12 * q) + 12 by omega]
        _ = Nat.fib (r + 12 * q) % 8 := (fib_mod8_shift _).1
        _ = Nat.fib r % 8 := ih r
  conv_lhs => rw [show i = i % 12 + 12 * (i / 12) by omega]
  exact hadd (i / 12) (i % 12)

private def fib8Tbl : List ℕ := [0, 1, 1, 2, 3, 5, 0, 5, 5, 2, 7, 1]

private lemma fib_mod8_small {r : ℕ} (hr : r < 12) : Nat.fib r % 8 = fib8Tbl.getD r 0 := by
  interval_cases r <;> norm_num [fib8Tbl, Nat.fib_add_two]

private lemma fib_mod8_class {r : ℕ} (hr : r < 12) (h4 : r % 4 ≠ 0) (h6 : r % 6 ≠ 0) :
    ((r = 1 ∨ r = 2 ∨ r = 5 ∨ r = 7 ∨ r = 11) ∧ (Nat.fib r % 8 = 1 ∨ Nat.fib r % 8 = 5)) ∨
    (r % 3 = 0 ∧ r ≠ 10 ∧ Nat.fib r % 8 = 2) ∨
    (r = 10 ∧ Nat.fib r % 8 = 7) := by
  have hf := fib_mod8_small hr
  interval_cases r
  · omega
  · left; exact ⟨Or.inl rfl, Or.inl (by simp only [fib8Tbl, List.getD_cons_succ, List.getD_cons_zero] at hf; exact hf)⟩
  · left; exact ⟨Or.inr (Or.inl rfl), Or.inl (by simp only [fib8Tbl, List.getD_cons_succ, List.getD_cons_zero] at hf; exact hf)⟩
  · right; left; exact ⟨by omega, by omega, by simp only [fib8Tbl, List.getD_cons_succ, List.getD_cons_zero] at hf; exact hf⟩
  · omega
  · left; exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (by simp only [fib8Tbl, List.getD_cons_succ, List.getD_cons_zero] at hf; exact hf)⟩
  · omega
  · left; exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (by simp only [fib8Tbl, List.getD_cons_succ, List.getD_cons_zero] at hf; exact hf)⟩
  · omega
  · right; left; exact ⟨by omega, by omega, by simp only [fib8Tbl, List.getD_cons_succ, List.getD_cons_zero] at hf; exact hf⟩
  · right; right; exact ⟨rfl, by simp only [fib8Tbl, List.getD_cons_succ, List.getD_cons_zero] at hf; exact hf⟩
  · left; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), Or.inl (by simp only [fib8Tbl, List.getD_cons_succ, List.getD_cons_zero] at hf; exact hf)⟩

private lemma sq_add_one_mod8 {rn : ℕ} (hr : rn < 8) :
    (rn % 2 = 0 ∧ ((rn ^ 2 + 1) % 8 = 1 ∨ (rn ^ 2 + 1) % 8 = 5)) ∨
    (rn % 2 = 1 ∧ (rn ^ 2 + 1) % 8 = 2) := by
  interval_cases rn <;> norm_num

private lemma mod8_table : ∀ (rj rk : Fin 12) (rn : Fin 8),
    rj.val % 4 ≠ 0 → rk.val % 4 ≠ 0 → rj.val % 6 ≠ 0 → rk.val % 6 ≠ 0 →
    (rn.val ^ 2 + 1) % 8 = (5 * (Nat.fib rj.val % 8) * (Nat.fib rk.val % 8)) % 8 →
    ((rj.val % 3 = 0 ∨ rk.val % 3 = 0) ∧ ¬ (rj.val % 3 = 0 ∧ rk.val % 3 = 0) ∧
      rn.val % 2 = 1 ∧ rj.val ≠ 10 ∧ rk.val ≠ 10) ∨
    (rj.val = 10 ∧ rk.val = 10 ∧ rn.val % 4 = 2) ∨
    ((rj.val = 1 ∨ rj.val = 2 ∨ rj.val = 5 ∨ rj.val = 7 ∨ rj.val = 11) ∧
      (rk.val = 1 ∨ rk.val = 2 ∨ rk.val = 5 ∨ rk.val = 7 ∨ rk.val = 11) ∧
      rn.val % 2 = 0) := by
  intro rj rk rn h4j h4k h6j h6k heq
  have hj := fib_mod8_class rj.isLt h4j h6j
  have hk := fib_mod8_class rk.isLt h4k h6k
  have hn := sq_add_one_mod8 rn.isLt
  have h10 : ∀ r, (r = 1 ∨ r = 2 ∨ r = 5 ∨ r = 7 ∨ r = 11) → r % 3 ≠ 0 ∧ r ≠ 10 := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hj with ⟨hjr, hfj⟩ | ⟨hj3, hj10, hfj⟩ | ⟨hj10, hfj⟩ <;>
  rcases hk with ⟨hkr, hfk⟩ | ⟨hk3, hk10, hfk⟩ | ⟨hk10, hfk⟩
  · rcases hfj with hfj | hfj <;> rcases hfk with hfk | hfk <;> rw [hfj, hfk] at heq <;>
      rcases hn with ⟨hn2, _⟩ | ⟨_, hmod⟩
    · exact Or.inr (Or.inr ⟨hjr, hkr, hn2⟩)
    · rw [hmod] at heq; norm_num at heq
    · exact Or.inr (Or.inr ⟨hjr, hkr, hn2⟩)
    · rw [hmod] at heq; norm_num at heq
    · exact Or.inr (Or.inr ⟨hjr, hkr, hn2⟩)
    · rw [hmod] at heq; norm_num at heq
    · exact Or.inr (Or.inr ⟨hjr, hkr, hn2⟩)
    · rw [hmod] at heq; norm_num at heq
  · have := h10 _ hjr; rcases hfj with hfj | hfj <;> rw [hfj, hfk] at heq <;>
      rcases hn with ⟨_, hmod⟩ | ⟨hn2, _⟩
    · rcases hmod with hmod | hmod <;> (rw [hmod] at heq; norm_num at heq)
    · exact Or.inl ⟨Or.inr hk3, by omega, hn2, this.2, hk10⟩
    · rcases hmod with hmod | hmod <;> (rw [hmod] at heq; norm_num at heq)
    · exact Or.inl ⟨Or.inr hk3, by omega, hn2, this.2, hk10⟩
  · rcases hfj with hfj | hfj <;> rw [hfj, hfk] at heq <;>
      rcases hn with ⟨_, hmod⟩ | ⟨_, hmod⟩
    · rcases hmod with hmod | hmod <;> (rw [hmod] at heq; norm_num at heq)
    · rw [hmod] at heq; norm_num at heq
    · rcases hmod with hmod | hmod <;> (rw [hmod] at heq; norm_num at heq)
    · rw [hmod] at heq; norm_num at heq
  · have := h10 _ hkr; rcases hfk with hfk | hfk <;> rw [hfj, hfk] at heq <;>
      rcases hn with ⟨_, hmod⟩ | ⟨hn2, _⟩
    · rcases hmod with hmod | hmod <;> (rw [hmod] at heq; norm_num at heq)
    · exact Or.inl ⟨Or.inl hj3, by omega, hn2, hj10, this.2⟩
    · rcases hmod with hmod | hmod <;> (rw [hmod] at heq; norm_num at heq)
    · exact Or.inl ⟨Or.inl hj3, by omega, hn2, hj10, this.2⟩
  · rw [hfj, hfk] at heq; rcases hn with ⟨_, hmod⟩ | ⟨_, hmod⟩
    · rcases hmod with hmod | hmod <;> (rw [hmod] at heq; norm_num at heq)
    · rw [hmod] at heq; norm_num at heq
  · rw [hfj, hfk] at heq; rcases hn with ⟨_, hmod⟩ | ⟨_, hmod⟩
    · rcases hmod with hmod | hmod <;> (rw [hmod] at heq; norm_num at heq)
    · rw [hmod] at heq; norm_num at heq
  · rcases hfk with hfk | hfk <;> rw [hfj, hfk] at heq <;>
      rcases hn with ⟨_, hmod⟩ | ⟨_, hmod⟩
    · rcases hmod with hmod | hmod <;> (rw [hmod] at heq; norm_num at heq)
    · rw [hmod] at heq; norm_num at heq
    · rcases hmod with hmod | hmod <;> (rw [hmod] at heq; norm_num at heq)
    · rw [hmod] at heq; norm_num at heq
  · rw [hfj, hfk] at heq; rcases hn with ⟨_, hmod⟩ | ⟨_, hmod⟩
    · rcases hmod with hmod | hmod <;> (rw [hmod] at heq; norm_num at heq)
    · rw [hmod] at heq; norm_num at heq
  · rw [hfj, hfk] at heq
    have h5 : (rn.val ^ 2 + 1) % 8 = 5 := by omega
    have h2 : rn.val % 4 = 2 := by
      rcases rn with ⟨v, hv⟩
      dsimp only at h5 ⊢
      interval_cases v
      · exfalso; norm_num at h5
      · exfalso; norm_num at h5
      · rfl
      · exfalso; norm_num at h5
      · exfalso; norm_num at h5
      · exfalso; norm_num at h5
      · rfl
      · exfalso; norm_num at h5
    exact Or.inr (Or.inl ⟨hj10, hk10, h2⟩)

private lemma mod8_class {n j k : ℕ}
    (hprod : n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k)
    (hno46 : ∀ d ∈ ({4, 6, 10, 18, 22, 42, 46, 58, 78} : Finset ℕ), ¬ d ∣ j ∧ ¬ d ∣ k) :
    ((3 ∣ j ∨ 3 ∣ k) ∧ ¬ (3 ∣ j ∧ 3 ∣ k) ∧ n % 2 = 1 ∧
      j % 12 ≠ 10 ∧ k % 12 ≠ 10) ∨
    (j % 12 = 10 ∧ k % 12 = 10 ∧ n % 4 = 2) ∨
    ((j % 12 = 1 ∨ j % 12 = 2 ∨ j % 12 = 5 ∨ j % 12 = 7 ∨ j % 12 = 11) ∧
      (k % 12 = 1 ∨ k % 12 = 2 ∨ k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11) ∧
      n % 2 = 0) := by
  have h4j : j % 4 ≠ 0 := fun h => (hno46 4 (by simp)).1 (Nat.dvd_of_mod_eq_zero h)
  have h4k : k % 4 ≠ 0 := fun h => (hno46 4 (by simp)).2 (Nat.dvd_of_mod_eq_zero h)
  have h6j : j % 6 ≠ 0 := fun h => (hno46 6 (by simp)).1 (Nat.dvd_of_mod_eq_zero h)
  have h6k : k % 6 ≠ 0 := fun h => (hno46 6 (by simp)).2 (Nat.dvd_of_mod_eq_zero h)
  have hval_j : Nat.fib j % 8 = Nat.fib (j % 12) % 8 := fib_mod8_eq j
  have hval_k : Nat.fib k % 8 = Nat.fib (k % 12) % 8 := fib_mod8_eq k
  have hmod_n : ((n % 8) ^ 2 + 1) % 8 =
      (5 * (Nat.fib (j % 12) % 8) * (Nat.fib (k % 12) % 8)) % 8 := by
    have h1 : ((n % 8) ^ 2 + 1) % 8 = (n ^ 2 + 1) % 8 := by
      calc ((n % 8) ^ 2 + 1) % 8
          = ((n % 8) ^ 2 % 8 + 1 % 8) % 8 := Nat.add_mod _ _ _
        _ = (n ^ 2 % 8 + 1 % 8) % 8 := by rw [← Nat.pow_mod]
        _ = (n ^ 2 + 1) % 8 := (Nat.add_mod _ _ _).symm
    rw [h1, hprod, ← hval_j, ← hval_k]
    simp only [Nat.mul_mod, Nat.mod_mod]
  have ht := mod8_table
    ⟨j % 12, Nat.mod_lt j (by decide)⟩
    ⟨k % 12, Nat.mod_lt k (by decide)⟩
    ⟨n % 8, Nat.mod_lt n (by decide)⟩
    (show j % 12 % 4 ≠ 0 by omega) (show k % 12 % 4 ≠ 0 by omega)
    (show j % 12 % 6 ≠ 0 by omega) (show k % 12 % 6 ≠ 0 by omega) hmod_n
  dsimp only at ht
  rcases ht with ⟨h3, hn3, hn2, hj10, hk10⟩ | ⟨hj10, hk10, hn4⟩ | ⟨hjr, hkr, hn2⟩
  · refine Or.inl ⟨?_, ?_, by omega, hj10, hk10⟩
    · rcases h3 with h3j | h3k
      · exact Or.inl (Nat.dvd_of_mod_eq_zero (by omega))
      · exact Or.inr (Nat.dvd_of_mod_eq_zero (by omega))
    · rintro ⟨h3j, h3k⟩
      exact hn3 ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨hj10, hk10, by omega⟩)
  · exact Or.inr (Or.inr ⟨hjr, hkr, by omega⟩)

/-- Branch with `¬ 5 ∣ j`, `¬ 5 ∣ k`, exactly one of `j, k` divisible by `3`, `n` odd,
and `j` even or `k ≠ j + 2`. -/
def H1 : Prop :=
  ∀ n j k : ℕ, 1000 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → n ≠ 99 → n ≠ 15075 →
    (∀ d ∈ ({4, 6, 10, 18, 22, 42, 46, 58, 78} : Finset ℕ), ¬ d ∣ j ∧ ¬ d ∣ k) →
    (n % 5 = 2 ∨ n % 5 = 3) → ¬ 5 ∣ j → ¬ 5 ∣ k →
    (3 ∣ j ∨ 3 ∣ k) → ¬ (3 ∣ j ∧ 3 ∣ k) → n % 2 = 1 →
    j % 12 ≠ 10 → k % 12 ≠ 10 → (j % 2 = 0 ∨ k ≠ j + 2) →
    ∃ m : ℕ, n = lucas (2 * m)

/-- Branch with `¬ 5 ∣ j`, `¬ 5 ∣ k`, both `j, k ≡ 10 (mod 12)`, `n ≡ 2 (mod 4)`. -/
def H2 : Prop :=
  ∀ n j k : ℕ, 1000 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → n ≠ 99 → n ≠ 15075 →
    (∀ d ∈ ({4, 6, 10, 18, 22, 42, 46, 58, 78} : Finset ℕ), ¬ d ∣ j ∧ ¬ d ∣ k) →
    (n % 5 = 2 ∨ n % 5 = 3) → ¬ 5 ∣ j → ¬ 5 ∣ k →
    j % 12 = 10 → k % 12 = 10 → n % 4 = 2 →
    ∃ m : ℕ, n = lucas (2 * m)

/-- Branch with `¬ 5 ∣ j`, `¬ 5 ∣ k`, both `j, k % 12 ∈ {1, 2, 5, 7, 11}`, `n` even,
and `j` even or `k ≠ j + 2`. -/
def H3 : Prop :=
  ∀ n j k : ℕ, 1000 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → n ≠ 99 → n ≠ 15075 →
    (∀ d ∈ ({4, 6, 10, 18, 22, 42, 46, 58, 78} : Finset ℕ), ¬ d ∣ j ∧ ¬ d ∣ k) →
    (n % 5 = 2 ∨ n % 5 = 3) → ¬ 5 ∣ j → ¬ 5 ∣ k →
    (j % 12 = 1 ∨ j % 12 = 2 ∨ j % 12 = 5 ∨ j % 12 = 7 ∨ j % 12 = 11) →
    (k % 12 = 1 ∨ k % 12 = 2 ∨ k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11) →
    n % 2 = 0 → (j % 2 = 0 ∨ k ≠ j + 2) →
    ∃ m : ℕ, n = lucas (2 * m)

/-- Close the odd consecutive family `k = j + 2` unconditionally via `L_{2m}^2 + 1 = 5 F_{2m-1} F_{2m+1}`,
then classify `(j, k)` modulo `12` via the Pisano period `12` of `Nat.fib mod 8`. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a245688_R2_H2_R1.H1 := by
  intro h1 h2 h3 n j k hn hj_gt hjk hprod h99 h15075 hexcl h5 hnj5 hnk5
  by_cases hconsec : j % 2 = 1 ∧ k = j + 2
  · exact odd_consecutive_is_lucas hj_gt hconsec.1 hconsec.2 hprod
  · have hgap : j % 2 = 0 ∨ k ≠ j + 2 := by
      by_cases hj_even : j % 2 = 0
      · exact Or.inl hj_even
      · exact Or.inr (fun hk => hconsec ⟨by omega, hk⟩)
    rcases mod8_class hprod hexcl with
      ⟨h3, hn3, hnodd, hj10, hk10⟩ |
      ⟨hj10, hk10, hn4⟩ |
      ⟨hjr, hkr, hnev⟩
    · exact h1 n j k hn hj_gt hjk hprod h99 h15075 hexcl h5 hnj5 hnk5 h3 hn3 hnodd hj10 hk10 hgap
    · exact h2 n j k hn hj_gt hjk hprod h99 h15075 hexcl h5 hnj5 hnk5 hj10 hk10 hn4
    · exact h3 n j k hn hj_gt hjk hprod h99 h15075 hexcl h5 hnj5 hnk5 hjr hkr hnev hgap

end OMA.R_oeis_a245688_R2_H2_R1_H1_R1
