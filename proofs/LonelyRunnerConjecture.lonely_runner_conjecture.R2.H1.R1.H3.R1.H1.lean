import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H1: hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1
-- Credit: @danwahl

open Finset

private lemma unitAddCircle_dist_ge_of_mod_k (k a q w : ℕ) (hq : 0 < q)
    (hlo : q ≤ (k + 1) * ((a * w) % q)) (hhi : (k + 1) * ((a * w) % q) ≤ k * q) :
    dist ((((a : ℝ) / (q : ℝ)) * (w : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  set m : ℕ := (a * w) / q
  set r : ℕ := (a * w) % q
  have hdiv : q * m + r = a * w := Nat.div_add_mod (a * w) q
  have hreal : ((a : ℝ) / (q : ℝ)) * (w : ℝ) = (m : ℝ) + (r : ℝ) / (q : ℝ) := by
    field_simp [hq0]
    have hdivR : (q : ℝ) * (m : ℝ) + (r : ℝ) = (a : ℝ) * (w : ℝ) := by exact_mod_cast hdiv
    linarith
  have hloR : (q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast hlo
  have hhiR : ((k + 1 : ℕ) : ℝ) * (r : ℝ) ≤ (k : ℝ) * (q : ℝ) := by exact_mod_cast hhi
  have hr_ge : 1 / ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ hkpos hqpos]; linarith
  have hr_le : (r : ℝ) / (q : ℝ) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hqpos hkpos]; linarith
  have h1sub : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hkpos
    field_simp [hk0]; push_cast; ring
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
  set z : ℤ := round (((a : ℝ) / (q : ℝ)) * (w : ℝ))
  rcases le_or_gt z (m : ℤ) with hz | hz
  · have hzR : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hz
    have hge : 1 / ((k + 1 : ℕ) : ℝ) ≤ ((a : ℝ) / (q : ℝ)) * (w : ℝ) - (z : ℝ) := by linarith
    exact le_trans hge (le_abs_self _)
  · have hz1 : (m : ℤ) + 1 ≤ z := by omega
    have hzR : (m : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz1
    have hge : 1 / ((k + 1 : ℕ) : ℝ) ≤ -(((a : ℝ) / (q : ℝ)) * (w : ℝ) - (z : ℝ)) := by linarith
    exact le_trans hge (neg_le_abs _)

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k w a q hq hmod
    refine ⟨(a : ℝ) / (q : ℝ), by positivity, fun i => ?_⟩
    exact unitAddCircle_dist_ge_of_mod_k k a q (w i) hq (hmod i).1 (hmod i).2
  · intro k hk w herase
    by_contra hlt
    set F := Finset.univ.filter fun i : Fin k => 2 ∣ w i
    have hge : k - 1 ≤ F.card := by omega
    have hcompl : Fᶜ.card ≤ 1 := by
      have := Finset.card_compl F
      simp only [Fintype.card_fin] at this
      omega
    have hex : ∃ i₀ : Fin k, Finset.univ.erase i₀ ⊆ F := by
      by_cases h0 : Fᶜ = ∅
      · refine ⟨⟨0, by omega⟩, fun i _ => ?_⟩
        by_contra hi
        have : i ∈ Fᶜ := Finset.mem_compl.mpr hi
        rw [h0] at this
        exact Finset.notMem_empty i this
      · have h1 : Fᶜ.card = 1 := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          omega
        obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
        refine ⟨i₀, fun i hi => ?_⟩
        by_contra hni
        have hmem : i ∈ Fᶜ := Finset.mem_compl.mpr hni
        rw [hi₀, Finset.mem_singleton] at hmem
        exact (Finset.mem_erase.mp hi).1 hmem
    obtain ⟨i₀, hi₀⟩ := hex
    have h2dvd : 2 ∣ (Finset.univ.erase i₀).gcd w :=
      Finset.dvd_gcd fun i hi => (Finset.mem_filter.mp (hi₀ hi)).2
    rw [herase i₀] at h2dvd
    omega
  · intro k hk w hpos
    let P := (Finset.univ : Finset (Fin k)).powerset.erase ∅
    let P1 := (Finset.univ : Finset (Fin k)).image (fun i => ({i} : Finset (Fin k)))
    have hsub : P1 ⊆ P := by
      intro S hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
    have hsplit : ∑ S ∈ P, S.gcd w = (∑ S ∈ P1, S.gcd w) + (∑ S ∈ P \ P1, S.gcd w) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    have hsum1 : ∑ S ∈ P1, S.gcd w = ∑ i : Fin k, w i := by
      rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
      refine Finset.sum_congr rfl fun i _ => by simp
    have hcardP : P.card = 2 ^ k - 1 := by
      have hempty : (∅ : Finset (Fin k)) ∈ (Finset.univ : Finset (Fin k)).powerset :=
        Finset.mem_powerset.mpr (Finset.empty_subset _)
      rw [Finset.card_erase_of_mem hempty, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    have hcardP1 : P1.card = k := by
      rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, Fintype.card_fin]
    have hcardP2 : (P \ P1).card = 2 ^ k - 1 - k := by
      rw [Finset.card_sdiff_of_subset hsub, hcardP, hcardP1]
    have hsum2 : (P \ P1).card ≤ ∑ S ∈ P \ P1, S.gcd w := by
      calc (P \ P1).card = ∑ _S ∈ P \ P1, 1 := by simp
        _ ≤ ∑ S ∈ P \ P1, S.gcd w := Finset.sum_le_sum fun S hS => by
          have hne : S ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hS).1).1
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hne0 : S.gcd w ≠ 0 := by
            intro h0
            have := (Finset.gcd_eq_zero_iff.mp h0) i hi
            have := hpos i
            omega
          omega
    rw [hsplit, hsum1]
    omega
