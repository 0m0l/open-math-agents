import OMAStatements.S_mo_413429
import Mathlib

namespace OMA.Aux413429

open Subgroup

lemma center_index_ge_four (G : Type) [Group G] [Finite G] (h : ¬ ∀ a b : G, a * b = b * a) :
    4 ≤ (center G).index := by
  by_contra hlt
  apply h
  have h0 : (center G).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hcard : Nat.card (G ⧸ center G) = (center G).index := rfl
  have hcyc : IsCyclic (G ⧸ center G) := by
    have h3 : (center G).index = 1 ∨ (center G).index = 2 ∨ (center G).index = 3 := by omega
    rcases h3 with h1 | h2 | h3
    · have hsub : Subsingleton (G ⧸ center G) := by
        rw [← Finite.card_le_one_iff_subsingleton]
        omega
      exact isCyclic_of_subsingleton
    · have hf : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact isCyclic_of_prime_card (hcard.trans h2)
    · have hf : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact isCyclic_of_prime_card (hcard.trans h3)
  intro a b
  exact commutative_of_cyclic_center_quotient (QuotientGroup.mk' (center G))
    (by rw [QuotientGroup.ker_mk']) a b

end OMA.Aux413429

theorem OMA.solution : type_of% @OMA.S_mo_413429.main := by
  intro G _ _ hprob
  by_contra hne
  classical
  have hfin : Fintype G := Fintype.ofFinite G
  have hidx := OMA.Aux413429.center_index_ge_four G hne
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Fintype.card G := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : G → ℕ, ∀ g, c g = (Finset.univ.filter (fun h : G => Commute g h)).card :=
    ⟨_, fun _ => rfl⟩
  have hpairs : Nat.card {p : G × G // Commute p.1 p.2} = ∑ g, c g := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro g _
    rw [hc, Finset.card_filter]
  have hc_le : ∀ g, c g ≤ N := by
    intro g
    rw [hc, hN]
    exact Finset.card_le_univ _
  have hc_half : ∀ g, g ∉ Subgroup.center G → 2 * c g ≤ N := by
    intro g hg
    have hex : ∃ h0 : G, ¬ Commute g h0 := by
      by_contra hall
      rw [not_exists] at hall
      apply hg
      rw [Subgroup.mem_center_iff]
      intro h
      exact (not_not.mp (hall h)).eq.symm
    obtain ⟨h0, hh0⟩ := hex
    have hinj : (Finset.univ.filter (fun h : G => Commute g h)).card
        ≤ (Finset.univ.filter (fun h : G => ¬ Commute g h)).card := by
      apply Finset.card_le_card_of_injOn (fun h => h * h0)
      · intro h hh
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hh ⊢
        intro hcomm
        apply hh0
        have h5 := hh.inv_right.mul_right hcomm
        simpa using h5
      · intro a _ b _ hab
        exact mul_right_cancel hab
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (fun h : G => Commute g h)
    rw [Finset.card_univ, ← hN] at hsum
    rw [hc]
    omega
  have hz : (Finset.univ.filter (fun g : G => g ∈ Subgroup.center G)).card
      = Nat.card (Subgroup.center G) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hZN : Nat.card (Subgroup.center G) * (Subgroup.center G).index = N := by
    rw [Subgroup.card_mul_index, Nat.card_eq_fintype_card, hN]
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ, z = Nat.card (Subgroup.center G) := ⟨_, rfl⟩
  rw [← hzdef] at hz hZN
  have h4z : 4 * z ≤ N := by nlinarith
  have hzN : z ≤ N := by omega
  have hsum : 2 * ∑ g, c g ≤ N * (N + z) := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun g : G => g ∈ Subgroup.center G)]
    have h1 : ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ Subgroup.center G), 2 * c g
        ≤ z * (2 * N) := by
      calc ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ Subgroup.center G), 2 * c g
          ≤ (Finset.univ.filter (fun g : G => g ∈ Subgroup.center G)).card • (2 * N) :=
            Finset.sum_le_card_nsmul _ _ _ (fun g _ => by have := hc_le g; omega)
        _ = z * (2 * N) := by rw [hz, smul_eq_mul]
    have h2 : ∑ g ∈ Finset.univ.filter (fun g : G => ¬ g ∈ Subgroup.center G), 2 * c g
        ≤ (N - z) * N := by
      calc ∑ g ∈ Finset.univ.filter (fun g : G => ¬ g ∈ Subgroup.center G), 2 * c g
          ≤ (Finset.univ.filter (fun g : G => ¬ g ∈ Subgroup.center G)).card • N :=
            Finset.sum_le_card_nsmul _ _ _
              (fun g hg => hc_half g (Finset.mem_filter.mp hg).2)
        _ = (N - z) * N := by
            have h6 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
              (fun g : G => g ∈ Subgroup.center G)
            rw [hz, Finset.card_univ, ← hN] at h6
            rw [smul_eq_mul]
            congr 1
            omega
    have h3 : z * (2 * N) + (N - z) * N = N * (N + z) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hzN
      rw [hd, Nat.add_sub_cancel_left]
      ring
    omega
  have hNpos : 0 < N := by
    rw [hN]
    exact Fintype.card_pos
  have h8 : 8 * ∑ g, c g ≤ 5 * N ^ 2 := by nlinarith
  have hcp : commProb G = ((∑ g, c g : ℕ) : ℚ) / (N : ℚ) ^ 2 := by
    rw [commProb_def, hpairs, Nat.card_eq_fintype_card, hN]
  rw [hcp] at hprob
  have hq : ((∑ g, c g : ℕ) : ℚ) / (N : ℚ) ^ 2 ≤ 5 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h9 : (8 : ℚ) * ((∑ g, c g : ℕ) : ℚ) ≤ 5 * (N : ℚ) ^ 2 := by exact_mod_cast h8
    linarith
  linarith
