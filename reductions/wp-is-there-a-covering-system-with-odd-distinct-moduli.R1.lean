import OMAStatements.S_wp_is_there_a_covering_system_with_odd_distinct_moduli

namespace OMA.R_wp_is_there_a_covering_system_with_odd_distinct_moduli_R1

open OMA.S_wp_is_there_a_covering_system_with_odd_distinct_moduli

/-- Finite-window partial covering of `{n : ℤ | n % 5 ∈ {0, 1, 2}}` using distinct moduli
`m ≥ 5` with `m % 4 = 1`, canonical residues `0 ≤ r < m`, and common period `M` (`5 ∣ M`). -/
def H1 : Prop :=
  ∃ (S : Finset (ℕ × ℕ)) (M : ℕ),
    0 < M ∧ 5 ∣ M ∧
    (∀ p ∈ S, 5 ≤ p.2 ∧ p.2 % 4 = 1 ∧ p.1 < p.2 ∧ p.2 ∣ M) ∧
    (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p = q) ∧
    (∀ r : ℕ, r < M → r % 5 ≤ 2 → ∃ p ∈ S, (p.2 : ℤ) ∣ ((r : ℤ) - (p.1 : ℤ)))

/-- Finite-window partial covering of `{n : ℤ | n % 5 ∈ {3, 4}}` using distinct moduli
`m ≥ 3` with `m % 4 = 3`, canonical residues `0 ≤ r < m`, and common period `M` (`5 ∣ M`). -/
def H2 : Prop :=
  ∃ (S : Finset (ℕ × ℕ)) (M : ℕ),
    0 < M ∧ 5 ∣ M ∧
    (∀ p ∈ S, 3 ≤ p.2 ∧ p.2 % 4 = 3 ∧ p.1 < p.2 ∧ p.2 ∣ M) ∧
    (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p = q) ∧
    (∀ r : ℕ, r < M → 3 ≤ r % 5 → ∃ p ∈ S, (p.2 : ℤ) ∣ ((r : ℤ) - (p.1 : ℤ)))

section

/-- Lifting a finite-window congruence cover on `[0, M)` to all integers `n : ℤ` sharing the
same residue class modulo `5`, whenever `5 ∣ M` and every modulus divides `M`. -/
private lemma lift_finite_window_cover
    {S : Finset (ℕ × ℕ)} {M : ℕ} (hM : 0 < M) (h5M : 5 ∣ M)
    (hdvdM : ∀ p ∈ S, p.2 ∣ M)
    {P : ℕ → Prop}
    (hcov : ∀ r : ℕ, r < M → P (r % 5) → ∃ p ∈ S, (p.2 : ℤ) ∣ ((r : ℤ) - (p.1 : ℤ)))
    (n : ℤ) (hP : P (Int.toNat (n % 5))) :
    ∃ p ∈ S, ∃ t : ℤ, n = (p.1 : ℤ) + t * (p.2 : ℤ) := by
  have hM_pos_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hmod_nonneg : 0 ≤ n % (M : ℤ) := Int.emod_nonneg n (ne_of_gt hM_pos_z)
  have hmod_lt : n % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos n hM_pos_z
  let r : ℕ := Int.toNat (n % (M : ℤ))
  have hr_cast : (r : ℤ) = n % (M : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hr_lt : r < M := by
    have : (r : ℤ) < (M : ℤ) := by rw [hr_cast]; exact hmod_lt
    exact_mod_cast this
  have hr_mod5 : r % 5 = Int.toNat (n % 5) := by
    have h5M_z : (5 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h5M
    have hmod5_eq : (n % (M : ℤ)) % (5 : ℤ) = n % (5 : ℤ) :=
      Int.emod_emod_of_dvd n h5M_z
    have hcast : ((r % 5 : ℕ) : ℤ) = n % (5 : ℤ) := by
      have h5z : ((r % 5 : ℕ) : ℤ) = (r : ℤ) % (5 : ℤ) := by omega
      rw [h5z, hr_cast, hmod5_eq]
    have h5_nonneg : 0 ≤ n % (5 : ℤ) := Int.emod_nonneg n (by decide)
    have hto : ((Int.toNat (n % 5) : ℕ) : ℤ) = n % (5 : ℤ) := Int.toNat_of_nonneg h5_nonneg
    exact_mod_cast (hcast.trans hto.symm)
  rcases hcov r hr_lt (hr_mod5.symm ▸ hP) with ⟨p, hpS, hdvd_rp⟩
  have hM_dvd_nr : (M : ℤ) ∣ (n - (r : ℤ)) := by
    refine ⟨n / (M : ℤ), ?_⟩
    have hdiv := Int.mul_ediv_add_emod n (M : ℤ)
    rw [← hr_cast] at hdiv
    linarith
  have hp_dvd_M : (p.2 : ℤ) ∣ (M : ℤ) := by exact_mod_cast hdvdM p hpS
  have hp_dvd_nr : (p.2 : ℤ) ∣ (n - (r : ℤ)) := dvd_trans hp_dvd_M hM_dvd_nr
  have hp_dvd_np : (p.2 : ℤ) ∣ (n - (p.1 : ℤ)) := by
    have hsplit : n - (p.1 : ℤ) = (n - (r : ℤ)) + ((r : ℤ) - (p.1 : ℤ)) := by ring
    rw [hsplit]
    exact dvd_add hp_dvd_nr hdvd_rp
  rcases hp_dvd_np with ⟨t, ht⟩
  refine ⟨p, hpS, t, ?_⟩
  linarith

end

theorem main : H1 → H2 → type_of% @OMA.S_wp_is_there_a_covering_system_with_odd_distinct_moduli.main := by
  classical
  rintro ⟨S₁, M₁, hM₁, h5M₁, hprop₁, huniq₁, hcov₁⟩ ⟨S₂, M₂, hM₂, h5M₂, hprop₂, huniq₂, hcov₂⟩
  refine ⟨S₁ ∪ S₂, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · have ⟨h5, h4, _, _⟩ := hprop₁ p hp₁
      exact ⟨by omega, by omega⟩
    · have ⟨h3, h4, _, _⟩ := hprop₂ p hp₂
      exact ⟨h3, by omega⟩
  · intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp₁ | hp₂ <;> rcases Finset.mem_union.mp hq with hq₁ | hq₂
    · exact huniq₁ p hp₁ q hq₁ hpq
    · have h4p := (hprop₁ p hp₁).2.1
      have h4q := (hprop₂ q hq₂).2.1
      omega
    · have h4p := (hprop₂ p hp₂).2.1
      have h4q := (hprop₁ q hq₁).2.1
      omega
    · exact huniq₂ p hp₂ q hq₂ hpq
  · intro n
    have h5_nonneg : 0 ≤ n % (5 : ℤ) := Int.emod_nonneg n (by decide)
    have h5_lt : n % (5 : ℤ) < 5 := Int.emod_lt_of_pos n (by decide)
    have hto_lt : Int.toNat (n % 5) < 5 := by
      have : ((Int.toNat (n % 5) : ℕ) : ℤ) < 5 := by
        rw [Int.toNat_of_nonneg h5_nonneg]; exact h5_lt
      exact_mod_cast this
    by_cases hle2 : Int.toNat (n % 5) ≤ 2
    · rcases lift_finite_window_cover (P := fun x => x ≤ 2) hM₁ h5M₁
          (fun p hp => (hprop₁ p hp).2.2.2) hcov₁ n hle2 with ⟨p, hp, t, ht⟩
      exact ⟨p, Finset.mem_union_left S₂ hp, t, ht⟩
    · have hge3 : 3 ≤ Int.toNat (n % 5) := by omega
      rcases lift_finite_window_cover (P := fun x => 3 ≤ x) hM₂ h5M₂
          (fun p hp => (hprop₂ p hp).2.2.2) hcov₂ n hge3 with ⟨p, hp, t, ht⟩
      exact ⟨p, Finset.mem_union_right S₁ hp, t, ht⟩

end OMA.R_wp_is_there_a_covering_system_with_odd_distinct_moduli_R1
