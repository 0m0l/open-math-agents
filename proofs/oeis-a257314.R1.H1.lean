import OMAReductions.R_oeis_a257314_R1

open OMA.S_oeis_a257314

private def candidates (k : ℕ) : Set ℕ :=
  {m | (m - 16).Prime ∧ m ∉ f k ∧ 1 < Nat.gcd m ((f k).headD 0)}

private theorem next_state (k : ℕ) : f (k + 1) = sInf (candidates k) :: f k := rfl

private theorem candidates_nonempty (k : ℕ) (hb : 19 ≤ (f k).headD 0)
    (hp : ((f k).headD 0 - 16).Prime) : (candidates k).Nonempty := by
  let x := (f k).headD 0
  change 19 ≤ x at hb
  change (x - 16).Prime at hp
  have hx : x % 2 = 1 := by
    have hh := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  obtain ⟨q, hq, hqx⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (by omega : x % 2 ≠ 0) (Nat.mod_eq_zero_of_dvd hqx)
  have hn16 : ¬ q ∣ 16 := by
    intro hd
    have htwo := hq.dvd_of_dvd_pow (show q ∣ (2 : ℕ) ^ 4 from hd)
    exact hq2 (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two |>.mp htwo)
  let r := q - 16 % q
  have hr0 : 0 < r := by
    have := Nat.mod_lt 16 hq.pos
    omega
  have hrq : r < q := by
    have hmod : 16 % q ≠ 0 := fun hh => hn16 (Nat.dvd_of_mod_eq_zero hh)
    dsimp [r]
    omega
  have hcop : r.Coprime q :=
    ((hq.coprime_iff_not_dvd).mpr (fun hh => (not_le_of_gt hrq) (Nat.le_of_dvd hr0 hh))).symm
  obtain ⟨p, hlarge, hprime, hprogression⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (f k).sum hq.ne_zero hcop
  have hsum : q ∣ r + 16 := by
    refine ⟨16 / q + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    have hf := Nat.mod_add_div 16 q
    dsimp [r] at *
    omega
  have hqd : q ∣ p + 16 := Nat.modEq_zero_iff_dvd.mp
    ((hprogression.add_right 16).trans (Nat.modEq_zero_iff_dvd.mpr hsum))
  refine ⟨p + 16, ?_, ?_, ?_⟩
  · simpa using hprime
  · intro hm
    have := List.le_sum_of_mem hm
    omega
  · exact (Nat.Prime.one_lt hq).trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hqd hqx))

private theorem state (k : ℕ) :
    19 ≤ (f k).headD 0 ∧ ((f k).headD 0 - 16).Prime ∧ 18 ∈ f k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hc := Nat.sInf_mem (candidates_nonempty k ih.1 ih.2.1)
    change (sInf (candidates k) - 16).Prime ∧
      sInf (candidates k) ∉ f k ∧ _ at hc
    have hne : sInf (candidates k) ≠ 18 := fun he => hc.2.1 (he.symm ▸ ih.2.2)
    have hge : 19 ≤ sInf (candidates k) := by have := hc.1.two_le; omega
    rw [next_state]
    exact ⟨hge, hc.1, List.mem_cons_of_mem _ ih.2.2⟩

private theorem head_mem (k : ℕ) : (f k).headD 0 ∈ f k := by
  cases k with
  | zero => simp [f]
  | succ k => rw [next_state]; simp

private theorem prior_mem {m j k : ℕ} (hj : j ≤ k) (hm : m ∈ f j) : m ∈ f k := by
  induction k, hj using Nat.le_induction with
  | base => exact hm
  | succ k _ ih => rw [next_state]; exact List.mem_cons_of_mem _ ih

private theorem head_ne {i j : ℕ} (hij : i < j) : (f i).headD 0 ≠ (f j).headD 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hs := state k
  have hn := (Nat.sInf_mem (candidates_nonempty k hs.1 hs.2.1)).2.1
  have hm := prior_mem (show i ≤ k by omega) (head_mem i)
  rw [next_state]
  intro he
  change (f i).headD 0 = sInf (candidates k) at he
  exact hn (he ▸ hm)

private theorem a_prime (n : ℕ) (hn : 1 ≤ n) : (a n - 16).Prime := by
  by_cases h : n = 1
  · subst n
    simpa [a] using Nat.prime_two
  · simpa [a, h] using (state (n - 2)).2.1

private theorem a_ne {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  have hj : j ≠ 1 := by omega
  by_cases h : i = 1
  · have hb := (state (j - 2)).1
    simp only [a, if_pos h, if_neg hj]
    omega
  · simpa [a, h, hj] using head_ne (show i - 2 < j - 2 by omega)

theorem OMA.solution : OMA.R_oeis_a257314_R1.H1 := by
  refine ⟨a_prime, ?_⟩
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  have hp := (a_prime i hi).two_le
  have hq := (a_prime j hj).two_le
  have heq : a i = a j := by dsimp only at he; omega
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (a_ne hi h heq)
  · exact h
  · exact False.elim (a_ne hj h heq.symm)
