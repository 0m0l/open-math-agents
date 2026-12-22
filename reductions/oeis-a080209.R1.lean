import OMAStatements.S_oeis_a080209

-- Reduction oeis-a080209.R1 of A080209: the leading differences of the Sophie Germain primes
-- Credit: @RoaringRagnar
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a080209_R1


open OMA.S_oeis_a080209

/-! Dyadic parity forces infinitude from the leading-column conjecture. Once the
primes are enumerated, the mod-six constraints make that conjecture equivalent
to the bound on column two. -/

private theorem nth_zero_sophie : Nat.nth IsSophieGermain 0 = 2 := by
  rw [Nat.nth_zero]
  apply IsLeast.csInf_eq
  refine ⟨?_, fun _ h => h.1.two_le⟩
  change IsSophieGermain 2
  unfold IsSophieGermain
  decide

private theorem small_initial (hi : (Set.ofPred IsSophieGermain).Infinite) :
    Nat.nth IsSophieGermain 1 = 3 ∧ Nat.nth IsSophieGermain 2 = 5 := by
  have hl₁ := Nat.isLeast_nth_of_infinite hi 1
  have h₁ : Nat.nth IsSophieGermain 1 = 3 := by
    apply le_antisymm
    · apply hl₁.2
      refine ⟨by unfold IsSophieGermain; decide, fun j hj => ?_⟩
      have : j = 0 := by omega
      subst j
      simp [nth_zero_sophie]
    · have hlt := hl₁.1.2 0 (by decide)
      rw [nth_zero_sophie] at hlt
      omega
  have hl₂ := Nat.isLeast_nth_of_infinite hi 2
  refine ⟨h₁, le_antisymm ?_ ?_⟩
  · apply hl₂.2
    refine ⟨by unfold IsSophieGermain; decide, fun j hj => ?_⟩
    have hc : j = 0 ∨ j = 1 := by omega
    rcases hc with rfl | rfl <;> simp [nth_zero_sophie, h₁]
  · have hlt := hl₂.1.2 1 (by decide)
    rw [h₁] at hlt
    have hp : (Nat.nth IsSophieGermain 2).Prime := hl₂.1.1.1
    have hn : Nat.nth IsSophieGermain 2 ≠ 4 := by
      intro he
      rw [he] at hp
      exact (by decide : ¬ Nat.Prime 4) hp
    omega

private theorem parity_shift (r : ℕ) : ∀ k j : ℕ,
    T (k + 2 ^ r) j % 2 = (T k j + T k (j + 2 ^ r)) % 2 := by
  induction r with
  | zero =>
    intro k j
    simp only [pow_zero, T, Nat.dist]
    omega
  | succ r ih =>
    intro k j
    rw [pow_succ, Nat.mul_two, ← Nat.add_assoc, ih (k + 2 ^ r) j]
    have h₁ := ih k j
    have h₂ := ih k (j + 2 ^ r)
    rw [Nat.add_assoc] at h₂
    omega

private theorem target_implies_infinite (h : ∀ k : ℕ, 1 ≤ k → T k 0 = 1 ∨ T k 0 = 3) :
    (Set.ofPred IsSophieGermain).Infinite := by
  intro hf
  let r := hf.toFinset.card
  have hr : r ≤ 2 ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hpos : 0 < (2 : ℕ) ^ r := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
  have hn := Nat.nth_of_card_le hf hr
  have he := parity_shift r 0 0
  simp only [Nat.zero_add, T, nth_zero_sophie, hn] at he
  have hpos : 1 ≤ (2 : ℕ) ^ r := Nat.pow_pos (by decide)
  have hk := h (2 ^ r) hpos
  omega

private theorem prime_mod_six {p : ℕ} (h : IsSophieGermain p) (hp : 3 < p) : p % 6 = 5 := by
  have hodd := h.1.odd_of_ne_two (by omega)
  obtain ⟨u, hu⟩ := hodd
  have h₀ : p % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have he := (Nat.dvd_prime_two_le h.1 (by decide : 2 ≤ 3)).mp hd
    omega
  have h₁ : p % 3 ≠ 1 := by
    intro hz
    have hd : 3 ∣ 2 * p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have he := (Nat.dvd_prime_two_le h.2 (by decide : 2 ≤ 3)).mp hd
    omega
  omega

private theorem column_residues (hi : (Set.ofPred IsSophieGermain).Infinite) : ∀ k : ℕ,
    T (k + 1) 1 % 6 ∈ ({2, 4} : Set ℕ) ∧ ∀ j : ℕ, 2 ≤ j → T (k + 1) j % 6 = 0 := by
  have hbase (j : ℕ) (hj : 2 ≤ j) : T 0 j % 6 = 5 := by
    have hlt := Nat.nth_strictMono hi (show 1 < j by omega)
    rw [(small_initial hi).1] at hlt
    exact prime_mod_six (Nat.nth_mem_of_infinite hi j) hlt
  intro k
  induction k with
  | zero =>
    refine ⟨?_, fun j hj => ?_⟩
    · have h₁ := (small_initial hi).1
      have h₂ := hbase 2 (by decide)
      change Nat.dist (T 0 2) (T 0 1) % 6 ∈ ({2, 4} : Set ℕ)
      change T 0 1 = 3 at h₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.dist]
      omega
    · have h₁ := hbase j hj
      have h₂ := hbase (j + 1) (by omega)
      change Nat.dist (T 0 (j + 1)) (T 0 j) % 6 = 0
      unfold Nat.dist
      omega
  | succ k ih =>
    refine ⟨?_, fun j hj => ?_⟩
    · have h₁ := ih.1
      have h₂ := ih.2 2 (by decide)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁
      change Nat.dist (T (k + 1) 2) (T (k + 1) 1) % 6 ∈ ({2, 4} : Set ℕ)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.dist]
      omega
    · have h₁ := ih.2 j hj
      have h₂ := ih.2 (j + 1) (by omega)
      change Nat.dist (T (k + 1) (j + 1)) (T (k + 1) j) % 6 = 0
      unfold Nat.dist
      omega

theorem exact_reduction :
    (∀ k : ℕ, 1 ≤ k → T k 0 = 1 ∨ T k 0 = 3) ↔
      (Set.ofPred IsSophieGermain).Infinite ∧ (∀ k : ℕ, 1 ≤ k → T k 2 ≤ 6) := by
  constructor
  · intro h
    have hi := target_implies_infinite h
    have hsecond (k : ℕ) : T (k + 1) 1 = 2 ∨ T (k + 1) 1 = 4 := by
      have h₁ := h (k + 1) (by omega)
      have h₂ := h (k + 2) (by omega)
      have hmod := (column_residues hi k).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmod
      change Nat.dist (T (k + 1) 1) (T (k + 1) 0) = 1 ∨
        Nat.dist (T (k + 1) 1) (T (k + 1) 0) = 3 at h₂
      unfold Nat.dist at h₂
      omega
    refine ⟨hi, fun k hk => ?_⟩
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    have h₁ := hsecond q
    have h₂ := hsecond (q + 1)
    have hmod := (column_residues hi q).2 2 (by decide)
    change Nat.dist (T (q + 1) 2) (T (q + 1) 1) = 2 ∨
      Nat.dist (T (q + 1) 2) (T (q + 1) 1) = 4 at h₂
    unfold Nat.dist at h₂
    omega
  · rintro ⟨hi, hb⟩ k hk
    have hpair (q : ℕ) : (T (q + 1) 0 = 1 ∨ T (q + 1) 0 = 3) ∧
        (T (q + 1) 1 = 2 ∨ T (q + 1) 1 = 4) := by
      induction q with
      | zero =>
        obtain ⟨h₁, h₂⟩ := small_initial hi
        simp only [Nat.zero_add, T, nth_zero_sophie, h₁, h₂]
        decide
      | succ q ih =>
        have hmod := (column_residues hi q).2 2 (by decide)
        have hbound := hb (q + 1) (by omega)
        obtain ⟨h₁, h₂⟩ := ih
        change (Nat.dist (T (q + 1) 1) (T (q + 1) 0) = 1 ∨
          Nat.dist (T (q + 1) 1) (T (q + 1) 0) = 3) ∧
          (Nat.dist (T (q + 1) 2) (T (q + 1) 1) = 2 ∨
          Nat.dist (T (q + 1) 2) (T (q + 1) 1) = 4)
        unfold Nat.dist
        omega
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    exact (hpair q).1

/-- There are infinitely many Sophie Germain primes. -/
def H1 : Prop := (Set.ofPred IsSophieGermain).Infinite

/-- Every noninitial entry in column two is at most six. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → T k 2 ≤ 6

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080209.main := by
  intro h₁ h₂
  exact exact_reduction.mpr ⟨h₁, h₂⟩

end OMA.R_oeis_a080209_R1
