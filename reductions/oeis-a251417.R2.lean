import OMAStatements.S_oeis_a251417

-- Problem: oeis-a251417 (Reduction R2)
-- Proves monotonicity and jump characterization of `missing` (A251416), infinite prime
-- occurrences in A098550, and the exact alignment `runStart n = primeIndex (n - 4)` for all
-- `n ≥ 12` under Klee's prime-only conjecture (`H1`), Applegate et al.'s permutation and
-- increasing-primes property (`H2`), and absence of late consecutive primes (`H3`).

namespace OMA.R_oeis_a251417_R2

open OMA.S_oeis_a251417

private lemma missing_set_nonempty (n : ℕ) :
    {m : ℕ | 0 < m ∧ ∀ i ∈ Finset.Icc 1 n, yellowstone i ≠ m}.Nonempty := by
  set S := (Finset.Icc 1 n).image yellowstone
  refine ⟨S.sup id + 1, by omega, ?_⟩
  intro i hi heq
  have hle : yellowstone i ≤ S.sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem yellowstone hi)
  omega

private lemma missing_spec (n : ℕ) :
    0 < missing n ∧ ∀ i ∈ Finset.Icc 1 n, yellowstone i ≠ missing n :=
  Nat.sInf_mem (missing_set_nonempty n)

private lemma missing_le_of_not_mem {n m : ℕ} (hm : 0 < m)
    (hnot : ∀ i ∈ Finset.Icc 1 n, yellowstone i ≠ m) : missing n ≤ m :=
  Nat.sInf_le ⟨hm, hnot⟩

private lemma missing_mono {a b : ℕ} (hab : a ≤ b) : missing a ≤ missing b := by
  apply missing_le_of_not_mem (missing_spec b).1
  intro i hi
  exact (missing_spec b).2 i
    (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1, le_trans (Finset.mem_Icc.1 hi).2 hab⟩)

private lemma missing_jump_iff {i : ℕ} (hi : 1 ≤ i) :
    missing i ≠ missing (i - 1) ↔ yellowstone i = missing (i - 1) := by
  constructor
  · intro hne
    by_contra hy
    have hnot : ∀ j ∈ Finset.Icc 1 i, yellowstone j ≠ missing (i - 1) := by
      intro j hj
      have hj1 := (Finset.mem_Icc.1 hj).1
      have hji := (Finset.mem_Icc.1 hj).2
      by_cases hjeq : j = i
      · subst hjeq; exact hy
      · exact (missing_spec (i - 1)).2 j (Finset.mem_Icc.2 ⟨hj1, by omega⟩)
    have hle1 : missing i ≤ missing (i - 1) :=
      missing_le_of_not_mem (missing_spec (i - 1)).1 hnot
    have hle2 : missing (i - 1) ≤ missing i := missing_mono (by omega)
    exact hne (le_antisymm hle1 hle2)
  · intro hy heq
    have hne := (missing_spec i).2 i (Finset.mem_Icc.2 ⟨hi, le_refl i⟩)
    rw [heq] at hne
    exact hne hy

private lemma jump_iff_prime (h1 : ∀ n : ℕ, 30 < n → (missing n).Prime)
    (hsurj : ∀ m : ℕ, 0 < m → ∃ i : ℕ, 0 < i ∧ yellowstone i = m)
    (hinc : ∀ i j : ℕ, 0 < i → i < j → (yellowstone i).Prime → (yellowstone j).Prime →
      yellowstone i < yellowstone j)
    {i : ℕ} (hi : 31 < i) :
    missing i ≠ missing (i - 1) ↔ (yellowstone i).Prime := by
  rw [missing_jump_iff (by omega)]
  constructor
  · intro hy
    rw [hy]
    exact h1 (i - 1) (by omega)
  · intro hyp
    set p := missing (i - 1)
    have hp_prime : p.Prime := h1 (i - 1) (by omega)
    have hp_spec := missing_spec (i - 1)
    obtain ⟨j, hj_pos, hj_eq⟩ := hsurj p hp_spec.1
    have hji : i ≤ j := by
      by_contra hlt
      exact hp_spec.2 j (Finset.mem_Icc.2 ⟨hj_pos, by omega⟩) hj_eq
    by_cases hjeq : j = i
    · subst hjeq; exact hj_eq
    · exfalso
      have hij : i < j := by omega
      have hlt_p : yellowstone i < p := by
        rw [← hj_eq]
        exact hinc i j (by omega) hij hyp (hj_eq.symm ▸ hp_prime)
      have hy_pos : 0 < yellowstone i := hyp.pos
      have hy_not_prev : ∀ k ∈ Finset.Icc 1 (i - 1), yellowstone k ≠ yellowstone i := by
        intro k hk heq
        have hk1 := (Finset.mem_Icc.1 hk).1
        have hki := (Finset.mem_Icc.1 hk).2
        have hlt_self := hinc k i (by omega) (by omega) (heq.symm ▸ hyp) hyp
        omega
      have hp_le : p ≤ yellowstone i := missing_le_of_not_mem hy_pos hy_not_prev
      omega

private lemma infinite_prime_indices
    (hsurj : ∀ m : ℕ, 0 < m → ∃ i : ℕ, 0 < i ∧ yellowstone i = m) :
    Set.Infinite {i : ℕ | 0 < i ∧ (yellowstone i).Prime} := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  set S := hfin.toFinset.image yellowstone
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  obtain ⟨i, hi_pos, hi_eq⟩ := hsurj p hp_prime.pos
  have hi_mem : i ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨hi_pos, hi_eq.symm ▸ hp_prime⟩
  have hle : p ≤ S.sup id := by
    rw [← hi_eq]
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem yellowstone hi_mem)
  omega

private lemma runStart_eq_primeIndex
    (hmissing : ∀ n : ℕ, 30 < n → (missing n).Prime)
    (hstart : runStart 12 = 43) (hprime : primeIndex 8 = 43)
    (hsurj : ∀ m : ℕ, 0 < m → ∃ i : ℕ, 0 < i ∧ yellowstone i = m)
    (hinc : ∀ i j : ℕ, 0 < i → i < j → (yellowstone i).Prime → (yellowstone j).Prime →
      yellowstone i < yellowstone j) :
    ∀ n : ℕ, 12 ≤ n → runStart n = primeIndex (n - 4) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [hstart, hprime]
  | succ k hk ih =>
    have hinf := infinite_prime_indices hsurj
    set P : ℕ → Prop := fun i => 0 < i ∧ (yellowstone i).Prime
    have hpi_ge : 43 ≤ primeIndex (k - 4) := by
      have hmono : primeIndex 8 ≤ primeIndex (k - 4) := by
        unfold primeIndex
        exact (Nat.nth_strictMono hinf).monotone (by omega)
      rw [hprime] at hmono
      exact hmono
    have ha_lt_b : runStart k < primeIndex (k + 1 - 4) := by
      rw [ih]
      unfold primeIndex
      exact Nat.nth_strictMono hinf (by omega)
    have hb_mem_P : P (primeIndex (k + 1 - 4)) := by
      unfold primeIndex
      exact Nat.nth_mem_of_infinite hinf ((k + 1 - 4) - 1)
    have hb_jump : missing (primeIndex (k + 1 - 4)) ≠ missing (primeIndex (k + 1 - 4) - 1) :=
      (jump_iff_prime hmissing hsurj hinc (by omega)).2 hb_mem_P.2
    have hb_ne : missing (primeIndex (k + 1 - 4)) ≠ missing (runStart k) := by
      have hle1 : missing (runStart k) ≤ missing (primeIndex (k + 1 - 4) - 1) :=
        missing_mono (by omega)
      have hle2 : missing (primeIndex (k + 1 - 4) - 1) ≤ missing (primeIndex (k + 1 - 4)) :=
        missing_mono (by omega)
      omega
    set S : Set ℕ := {i : ℕ | runStart k < i ∧ missing i ≠ missing (runStart k)}
    have hb_in_S : primeIndex (k + 1 - 4) ∈ S := ⟨ha_lt_b, hb_ne⟩
    have hS_ne : S.Nonempty := ⟨primeIndex (k + 1 - 4), hb_in_S⟩
    have hle_dir : runStart (k + 1) ≤ primeIndex (k + 1 - 4) := Nat.sInf_le hb_in_S
    have hm_in_S : runStart (k + 1) ∈ S := Nat.sInf_mem hS_ne
    have hm_gt : runStart k < runStart (k + 1) := hm_in_S.1
    have hm_prev_eq : missing (runStart (k + 1) - 1) = missing (runStart k) := by
      by_cases heq : runStart (k + 1) - 1 = runStart k
      · rw [heq]
      · by_contra hne
        have hmem_prev : runStart (k + 1) - 1 ∈ S := ⟨by omega, hne⟩
        have hle_prev : runStart (k + 1) ≤ runStart (k + 1) - 1 := Nat.sInf_le hmem_prev
        omega
    have hm_jump : missing (runStart (k + 1)) ≠ missing (runStart (k + 1) - 1) := by
      rw [hm_prev_eq]
      exact hm_in_S.2
    have hm_prime : (yellowstone (runStart (k + 1))).Prime :=
      (jump_iff_prime hmissing hsurj hinc (by omega)).1 hm_jump
    have hm_P : P (runStart (k + 1)) := ⟨by omega, hm_prime⟩
    have hge_dir : primeIndex (k + 1 - 4) ≤ runStart (k + 1) := by
      classical
      have hnth_cnt : Nat.nth P (Nat.count P (runStart (k + 1))) = runStart (k + 1) :=
        Nat.nth_count hm_P
      have hcnt_gt : k - 4 - 1 < Nat.count P (runStart (k + 1)) := by
        have hlt_nth : Nat.nth P (k - 4 - 1) < Nat.nth P (Nat.count P (runStart (k + 1))) := by
          rw [hnth_cnt]
          have : Nat.nth P (k - 4 - 1) = runStart k := ih.symm
          rw [this]
          exact hm_in_S.1
        exact (Nat.nth_strictMono hinf).lt_iff_lt.1 hlt_nth
      have hle_cnt : (k + 1 - 4) - 1 ≤ Nat.count P (runStart (k + 1)) := by omega
      rw [← hnth_cnt]
      unfold primeIndex
      exact (Nat.nth_strictMono hinf).monotone hle_cnt
    exact le_antisymm hle_dir hge_dir

/-- Klee's conjecture on A251416 (after `missing 30 = 18`, every least missing value is prime),
    together with the finite base alignment `runStart 12 = primeIndex 8 = 43` and
    `runStart 18 = 88`. -/
def H1 : Prop :=
  (∀ n : ℕ, 30 < n → (missing n).Prime) ∧
  runStart 12 = 43 ∧ primeIndex 8 = 43 ∧ runStart 18 = 88

/-- Applegate–Havermann–Selcoe–Shevelev–Sloane–Zumkeller permutation property of A098550
    together with the open conjecture that primes enter A098550 in strictly increasing order. -/
def H2 : Prop :=
  (∀ m : ℕ, 0 < m → ∃ i : ℕ, 0 < i ∧ yellowstone i = m) ∧
  (∀ i j : ℕ, 0 < i → i < j → (yellowstone i).Prime → (yellowstone j).Prime →
    yellowstone i < yellowstone j)

/-- After `(yellowstone 87, yellowstone 88) = (41, 43)`, no two consecutive Yellowstone terms
    are both prime. -/
def H3 : Prop :=
  ∀ i : ℕ, 87 < i → ¬ ((yellowstone i).Prime ∧ (yellowstone (i + 1)).Prime)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a251417.main := by
  intro h1 h2 h3
  have halign := runStart_eq_primeIndex h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2
  have hinf := infinite_prime_indices h2.1
  constructor
  · intro n hn
    have h18 : runStart 18 ≤ runStart (n - 1) := by
      rw [halign 18 (by omega), halign (n - 1) (by omega)]
      unfold primeIndex
      exact (Nat.nth_strictMono hinf).monotone (by omega)
    have hgt87 : 87 < runStart (n - 1) := by
      rw [h1.2.2.2] at h18
      omega
    have hlt_run : runStart (n - 1) < runStart n := by
      rw [halign (n - 1) (by omega), halign n (by omega)]
      unfold primeIndex
      exact Nat.nth_strictMono hinf (by omega)
    have hp1 : (yellowstone (runStart (n - 1))).Prime := by
      rw [halign (n - 1) (by omega)]
      exact (Nat.nth_mem_of_infinite hinf ((n - 1 - 4) - 1)).2
    have hp2 : (yellowstone (runStart n)).Prime := by
      rw [halign n (by omega)]
      exact (Nat.nth_mem_of_infinite hinf ((n - 4) - 1)).2
    unfold a
    by_contra hle1
    have hsucc : runStart n = runStart (n - 1) + 1 := by omega
    rw [hsucc] at hp2
    exact h3 (runStart (n - 1)) hgt87 ⟨hp1, hp2⟩
  · intro n hn
    unfold a a247253
    rw [halign n (by omega), halign (n - 1) (by omega)]
    have h1eq : n - 4 = n - 5 + 1 := by omega
    have h2eq : n - 1 - 4 = n - 5 := by omega
    rw [h1eq, h2eq]

end OMA.R_oeis_a251417_R2
