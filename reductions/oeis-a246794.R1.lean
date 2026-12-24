import OMAStatements.S_oeis_a246794

namespace OMA.R_oeis_a246794_R1

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ OMA.S_oeis_a246794.a005669 n - 1 ∧
      OMA.S_oeis_a246794.a182134 (OMA.S_oeis_a246794.a005669 n - m) = m

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ OMA.S_oeis_a246794.a005669 n - 1 ∧
      OMA.S_oeis_a246794.a182134 (OMA.S_oeis_a246794.a005669 n - m) = m

section Helpers

private theorem a246785_pos_of_witness {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N - 1)
    (heq : OMA.S_oeis_a246794.a182134 (N - m) = m) :
    0 < OMA.S_oeis_a246794.a246785 N := by
  unfold OMA.S_oeis_a246794.a246785
  let S := (Finset.Icc 1 (N - 1)).filter (fun m => OMA.S_oeis_a246794.a182134 (N - m) = m)
  have hne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, heq⟩⟩
  rw [dif_pos hne]
  have hmin : 1 ≤ S.min' hne :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem S hne)).1).1
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one hmin

private theorem p_zero : OMA.S_oeis_a246794.p 0 = 2 :=
  Nat.nth_prime_zero_eq_two

private theorem p_one : OMA.S_oeis_a246794.p 1 = 3 := by
  unfold OMA.S_oeis_a246794.p
  have hcnt : Nat.count Nat.Prime 3 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range 3).filter Nat.Prime = {2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hx, hp⟩; interval_cases x <;> first | omega | (norm_num at hp)
      · intro hx; subst hx; exact ⟨by omega, Nat.prime_two⟩
    rw [hset, Finset.card_singleton]
  rw [← hcnt]
  exact Nat.nth_count (by norm_num)

private theorem p_two : OMA.S_oeis_a246794.p 2 = 5 := by
  unfold OMA.S_oeis_a246794.p
  have hcnt : Nat.count Nat.Prime 5 = 2 := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range 5).filter Nat.Prime = {2, 3} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hx, hp⟩; interval_cases x <;> first | omega | (norm_num at hp)
      · rintro (rfl | rfl) <;> exact ⟨by omega, by norm_num⟩
    rw [hset]
    decide
  rw [← hcnt]
  exact Nat.nth_count (by norm_num)

private theorem gap_zero : OMA.S_oeis_a246794.gap 0 = 1 := by
  unfold OMA.S_oeis_a246794.gap
  rw [p_one, p_zero]

private theorem gap_one : OMA.S_oeis_a246794.gap 1 = 2 := by
  unfold OMA.S_oeis_a246794.gap
  rw [p_two, p_one]

private theorem isRecordGap_zero : OMA.S_oeis_a246794.IsRecordGap 0 := by
  intro i hi
  omega

private theorem isRecordGap_one : OMA.S_oeis_a246794.IsRecordGap 1 := by
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  rw [gap_zero, gap_one]
  omega

private theorem isRecordGap_infinite :
    Set.Infinite {k : ℕ | OMA.S_oeis_a246794.IsRecordGap k} := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro N
  let M : ℕ := (Finset.range (N + 1)).sup OMA.S_oeis_a246794.gap
  let B : ℕ := (M + 2).factorial
  have hB_ge : 2 ≤ B := by
    have hfact := Nat.factorial_le (by omega : 2 ≤ M + 2)
    simpa using hfact
  have hcomp : ∀ r : ℕ, B + 2 ≤ r → r ≤ B + M + 2 → ¬ r.Prime := by
    intro r hr1 hr2 hprime
    let d : ℕ := r - B
    have hd_pos : 0 < d := by dsimp [d]; omega
    have hd_le : d ≤ M + 2 := by dsimp [d]; omega
    have hd_dvd_B : d ∣ B := Nat.dvd_factorial hd_pos hd_le
    have hd_dvd_r : d ∣ r := by
      have : r = B + d := by dsimp [d]; omega
      rw [this]
      exact dvd_add hd_dvd_B (dvd_refl d)
    rcases hprime.eq_one_or_self_of_dvd d hd_dvd_r with h | h <;> (dsimp [d] at h; omega)
  let c : ℕ := Nat.count Nat.Prime (B + 2)
  have hc_pos : 1 ≤ c := by
    change 1 ≤ Nat.count Nat.Prime (B + 2)
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  let k : ℕ := c - 1
  have hpk_lt : OMA.S_oeis_a246794.p k < B + 2 := by
    unfold OMA.S_oeis_a246794.p
    by_contra hge
    have hle : B + 2 ≤ Nat.nth Nat.Prime k := Nat.le_of_not_lt hge
    have hcnt_le : Nat.count Nat.Prime (B + 2) ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime k) :=
      Nat.count_monotone Nat.Prime hle
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k] at hcnt_le
    omega
  have hpc_ge : B + 2 ≤ OMA.S_oeis_a246794.p (k + 1) := by
    unfold OMA.S_oeis_a246794.p
    have hk1 : k + 1 = c := by omega
    rw [hk1]
    by_contra hlt
    have hlt' : Nat.nth Nat.Prime c < B + 2 := Nat.lt_of_not_ge hlt
    have hsucc_le : Nat.nth Nat.Prime c + 1 ≤ B + 2 := by omega
    have hcnt_le := Nat.count_monotone Nat.Prime hsucc_le
    rw [Nat.count_succ, if_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime c),
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime c] at hcnt_le
    change c + 1 ≤ c at hcnt_le
    omega
  have hpc_gt : B + M + 2 < OMA.S_oeis_a246794.p (k + 1) := by
    by_contra hle
    have hle' : OMA.S_oeis_a246794.p (k + 1) ≤ B + M + 2 := Nat.le_of_not_lt hle
    exact hcomp _ hpc_ge hle' (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1))
  have hex : ∃ j : ℕ, M < OMA.S_oeis_a246794.gap j := by
    refine ⟨k, ?_⟩
    unfold OMA.S_oeis_a246794.gap
    omega
  let k0 : ℕ := Nat.find hex
  have hk0_gt : M < OMA.S_oeis_a246794.gap k0 := Nat.find_spec hex
  have hk0_rec : OMA.S_oeis_a246794.IsRecordGap k0 := by
    intro i hi
    have hnot : ¬ (M < OMA.S_oeis_a246794.gap i) := Nat.find_min hex hi
    omega
  have hN_lt_k0 : N < k0 := by
    by_contra hle
    have hmem : k0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hsup : OMA.S_oeis_a246794.gap k0 ≤ M := Finset.le_sup (f := OMA.S_oeis_a246794.gap) hmem
    omega
  exact ⟨k0, hk0_rec, hN_lt_k0⟩

private theorem a005669_two : OMA.S_oeis_a246794.a005669 2 = 2 := by
  classical
  unfold OMA.S_oeis_a246794.a005669
  have hcnt : Nat.count OMA.S_oeis_a246794.IsRecordGap 1 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range 1).filter OMA.S_oeis_a246794.IsRecordGap = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hx, _⟩; omega
      · intro hx; subst hx; exact ⟨by omega, isRecordGap_zero⟩
    rw [hset, Finset.card_singleton]
  have hnth : Nat.nth OMA.S_oeis_a246794.IsRecordGap 1 = 1 := by
    have h := Nat.nth_count isRecordGap_one
    rwa [hcnt] at h
  change Nat.nth OMA.S_oeis_a246794.IsRecordGap 1 + 1 = 2
  rw [hnth]

private theorem a182134_one : OMA.S_oeis_a246794.a182134 1 = 1 := by
  unfold OMA.S_oeis_a246794.a182134 OMA.S_oeis_a246794.prime
  change ((Finset.range (OMA.S_oeis_a246794.p 0 ^ 2 + 1)).filter
    (fun q => OMA.S_oeis_a246794.p 0 < q ∧ q ^ 1 < OMA.S_oeis_a246794.p 0 ^ 2 ∧ q.Prime)).card = 1
  rw [p_zero]
  have hset : (Finset.range (2 ^ 2 + 1)).filter
      (fun q => 2 < q ∧ q ^ 1 < 2 ^ 2 ∧ q.Prime) = {3} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · intro ⟨hq, h1, h2, _⟩; rw [pow_one] at h2; omega
    · intro hq; subst hq; exact ⟨by omega, by omega, by omega, by norm_num⟩
  rw [hset, Finset.card_singleton]

private theorem case_n_2 : 0 < OMA.S_oeis_a246794.a 2 := by
  unfold OMA.S_oeis_a246794.a
  rw [a005669_two]
  exact a246785_pos_of_witness (m := 1) (by omega) (by omega) a182134_one

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246794.main := by
  intro h1 h2 n hn
  by_cases h2eq : n = 2
  · subst h2eq
    exact case_n_2
  · rcases Nat.even_or_odd n with hev | hodd
    · rcases hev with ⟨t, ht⟩
      rcases h1 n (by omega) ⟨t, ht⟩ with ⟨m, hm1, hmN, heq⟩
      exact a246785_pos_of_witness hm1 hmN heq
    · rcases hodd with ⟨t, ht⟩
      rcases h2 n (by omega) ⟨t, ht⟩ with ⟨m, hm1, hmN, heq⟩
      exact a246785_pos_of_witness hm1 hmN heq

end OMA.R_oeis_a246794_R1
