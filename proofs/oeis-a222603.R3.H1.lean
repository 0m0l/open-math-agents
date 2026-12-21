import OMAReductions.R_oeis_a222603_R3

-- Problem: oeis-a222603.R3.H1 (Step-bound regularity of h on practical numbers)
-- Proves: ∀ p : ℕ, IsPractical p → p < h p ∧ IsPractical (h p) ∧ h p ≤ 2 * p
-- No sorry, no axiom, no native_decide.

open OMA.S_oeis_a222603

private lemma image_two_mul_subset_divisors {n : ℕ} (hn_pos : 0 < n) {s : Finset ℕ}
    (hs : s ⊆ n.divisors) :
    s.image (fun d => 2 * d) ⊆ (2 * n).divisors := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
  have hd_div : d ∣ n := (Nat.mem_divisors.mp (hs hd)).1
  exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_left 2 hd_div, by omega⟩

private lemma sum_image_two_mul (s : Finset ℕ) :
    (s.image (fun d => 2 * d)).sum id = 2 * s.sum id := by
  rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  simpa [id_eq] using (Finset.mul_sum s id 2).symm

private lemma isPractical_two_mul {n : ℕ} (hn : IsPractical n) : IsPractical (2 * n) := by
  rcases hn with ⟨hn_pos, hn_rep⟩
  refine ⟨by omega, ?_⟩
  intro m hm
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  · by_cases heven : m % 2 = 0
    · obtain ⟨s, hs_sub, hs_sum⟩ := hn_rep (m / 2) (by omega)
      refine ⟨s.image (fun d => 2 * d), image_two_mul_subset_divisors hn_pos hs_sub, ?_⟩
      rw [sum_image_two_mul, hs_sum]
      omega
    · obtain ⟨s, hs_sub, hs_sum⟩ := hn_rep ((m - 1) / 2) (by omega)
      refine ⟨insert 1 (s.image (fun d => 2 * d)), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_img
        · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
        · exact image_two_mul_subset_divisors hn_pos hs_sub hx_img
      · have hnotmem : (1 : ℕ) ∉ s.image (fun d => 2 * d) := by
          intro h1
          rcases Finset.mem_image.mp h1 with ⟨d, _, hd⟩
          omega
        rw [Finset.sum_insert hnotmem, id_eq, sum_image_two_mul, hs_sum]
        omega

private lemma isPractical_one : IsPractical 1 := by
  refine ⟨by omega, ?_⟩
  intro m hm
  have hcases : m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · refine ⟨{1}, ?_, by simp⟩
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact Nat.mem_divisors.mpr ⟨one_dvd 1, by omega⟩

private lemma isPractical_two : IsPractical 2 := by
  simpa using isPractical_two_mul isPractical_one

theorem OMA.solution : OMA.R_oeis_a222603_R3.H1 := by
  intro p hp
  have hp_pos : 0 < p := hp.1
  have hmem_2p : 2 * p ∈ {q | p < q ∧ IsPractical q ∧ ∃ r, IsPractical r ∧ q + r = 2 * (p + 1)} := by
    refine ⟨by omega, isPractical_two_mul hp, 2, isPractical_two, ?_⟩
    omega
  have hne : {q | p < q ∧ IsPractical q ∧ ∃ r, IsPractical r ∧ q + r = 2 * (p + 1)}.Nonempty :=
    ⟨2 * p, hmem_2p⟩
  have hsInf : h p ∈ {q | p < q ∧ IsPractical q ∧ ∃ r, IsPractical r ∧ q + r = 2 * (p + 1)} :=
    Nat.sInf_mem hne
  have hle : h p ≤ 2 * p := Nat.sInf_le hmem_2p
  exact ⟨hsInf.1, hsInf.2.1, hle⟩
