import OMAStatements.S_oeis_a067681

namespace OMA.R_oeis_a067681_R1

def H1 : Prop :=
  Set.Infinite {m : ℕ | 1 ≤ m ∧ Odd (OMA.S_oeis_a067681.nthComposite m) ∧
    (∀ k : ℕ, 1 ≤ k → k < m →
      ¬ (Nat.nth Nat.Prime k ∣ OMA.S_oeis_a067681.nthComposite (m + k))) ∧
    (∀ j ∈ Finset.Icc 2 m,
      ¬ (Nat.nth Nat.Prime (j - 1) ∣ OMA.S_oeis_a067681.nthComposite (m - j + 1)))}

def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 4 * k + 2 < Nat.nth Nat.Prime k

section Helpers

private theorem composite_infinite : Set.Infinite {n : ℕ | 4 ≤ n ∧ ¬ Nat.Prime n} := by
  apply Set.infinite_of_injective_forall_mem (f := fun i : ℕ => 2 * i + 4)
  · intro a b hab
    dsimp only at hab
    omega
  · intro i
    refine ⟨by omega, ?_⟩
    intro hprime
    rcases hprime.eq_one_or_self_of_dvd 2 ⟨i + 2, by omega⟩ with h | h <;> omega

private theorem nth_le_of_strictMono_mem {P : ℕ → Prop} (hinf : Set.Infinite {n | P n})
    {f : ℕ → ℕ} (hf_mono : StrictMono f) (hf_mem : ∀ i, P (f i)) (i : ℕ) :
    Nat.nth P i ≤ f i := by
  classical
  have hsub : (Finset.range i).image f ⊆ (Finset.range (f i)).filter P := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨j, hj, rfl⟩
    exact ⟨hf_mono hj, hf_mem j⟩
  have hcard : i ≤ Nat.count P (f i) := by
    rw [Nat.count_eq_card_filter_range]
    calc i = (Finset.range i).card := (Finset.card_range i).symm
      _ = ((Finset.range i).image f).card :=
          (Finset.card_image_of_injective _ hf_mono.injective).symm
      _ ≤ ((Finset.range (f i)).filter P).card := Finset.card_le_card hsub
  calc Nat.nth P i ≤ Nat.nth P (Nat.count P (f i)) := Nat.nth_monotone hinf hcard
    _ = f i := Nat.nth_count (hf_mem i)

private theorem nthComposite_pos (m : ℕ) : 0 < OMA.S_oeis_a067681.nthComposite m := by
  have hmem := Nat.nth_mem_of_infinite composite_infinite (m - 1)
  unfold OMA.S_oeis_a067681.nthComposite
  omega

private theorem nthComposite_le {m : ℕ} (hm : 1 ≤ m) :
    OMA.S_oeis_a067681.nthComposite m ≤ 2 * m + 2 := by
  unfold OMA.S_oeis_a067681.nthComposite
  have hmono : StrictMono (fun i : ℕ => 2 * i + 4) := fun a b hab => by
    dsimp only
    omega
  have hmem : ∀ i : ℕ, 4 ≤ 2 * i + 4 ∧ ¬ Nat.Prime (2 * i + 4) := fun i => by
    refine ⟨by omega, ?_⟩
    intro hprime
    rcases hprime.eq_one_or_self_of_dvd 2 ⟨i + 2, by omega⟩ with h | h <;> omega
  have hle := nth_le_of_strictMono_mem composite_infinite hmono hmem (m - 1)
  omega

private theorem not_two_dvd_of_odd {a : ℕ} (h : Odd a) : ¬ (2 ∣ a) := by
  rcases h with ⟨t, rfl⟩
  omega

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a067681.main := by
  intro h1 h2
  rcases h2 with ⟨K, hK⟩
  have hdiff :
      ({m : ℕ | 1 ≤ m ∧ Odd (OMA.S_oeis_a067681.nthComposite m) ∧
        (∀ k : ℕ, 1 ≤ k → k < m →
          ¬ (Nat.nth Nat.Prime k ∣ OMA.S_oeis_a067681.nthComposite (m + k))) ∧
        (∀ j ∈ Finset.Icc 2 m,
          ¬ (Nat.nth Nat.Prime (j - 1) ∣ OMA.S_oeis_a067681.nthComposite (m - j + 1)))} \
        {m : ℕ | m < max K 1}).Infinite :=
    h1.sdiff (Set.finite_lt_nat (max K 1))
  apply hdiff.mono
  intro m hm
  rcases hm with ⟨⟨hm1, hodd, hdiag, hanti⟩, hmge⟩
  have hm_ge_max : max K 1 ≤ m := Nat.le_of_not_lt hmge
  have hmK : K ≤ m := le_trans (le_max_left K 1) hm_ge_max
  constructor
  · intro k
    by_cases hk0 : k = 0
    · subst hk0
      rw [Nat.nth_prime_zero_eq_two, add_zero]
      exact not_two_dvd_of_odd hodd
    · by_cases hkm : k < m
      · exact hdiag k (by omega) hkm
      · have hmk : m ≤ k := Nat.le_of_not_lt hkm
        have hpos : 0 < OMA.S_oeis_a067681.nthComposite (m + k) := nthComposite_pos (m + k)
        have hle : OMA.S_oeis_a067681.nthComposite (m + k) ≤ 2 * (m + k) + 2 :=
          nthComposite_le (by omega)
        have hlt : OMA.S_oeis_a067681.nthComposite (m + k) < Nat.nth Nat.Prime k := by
          have hp := hK k (le_trans hmK hmk)
          omega
        exact Nat.not_dvd_of_pos_of_lt hpos hlt
  · intro j hj
    have hj_bounds := Finset.mem_Icc.mp hj
    by_cases hj1 : j = 1
    · subst hj1
      have hidx : m - 1 + 1 = m := by omega
      simp only [Nat.sub_self, hidx, Nat.nth_prime_zero_eq_two]
      exact not_two_dvd_of_odd hodd
    · exact hanti j (Finset.mem_Icc.mpr ⟨by omega, hj_bounds.2⟩)

end OMA.R_oeis_a067681_R1
