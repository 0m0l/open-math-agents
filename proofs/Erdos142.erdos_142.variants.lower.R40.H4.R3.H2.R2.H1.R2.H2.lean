import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2
import Mathlib

/-!
# Greedy translate covering of an interval by a progression-free set

We prove `OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2.H2`:
any nonempty `k`-AP-free subset `S` of `[1, 4^j]` (`j ≥ 1`, `k ≥ 6`) covers `[1, 4^j]`
by at most `8 * j * 4^j / |S|` translates, yielding a coloring whose color classes are `k`-AP-free.
-/

namespace OMA.P_Erdos142_R40_H4_R3_H2_R2_H1_R2_H2

open Finset Real

private lemma isAPOfLengthFree_of_shift_sub {u S : Set ℕ} {k N t₀ : ℕ} (hk : 2 ≤ k)
    (hshift : ∀ x ∈ u, N ≤ x + t₀ ∧ x + t₀ - N ∈ S) (hS : S.IsAPOfLengthFree k) :
    u.IsAPOfLengthFree k := by
  intro v hv hAP
  rcases hAP with ⟨a, d, hcard, hveq⟩
  have ha_mem : a ∈ v := by
    rw [hveq]
    exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
  have haN : N ≤ a + t₀ := (hshift a (hv ha_mem)).1
  let f : ℕ → ℕ := fun x => x + t₀ - N
  let v' : Set ℕ := f '' v
  have hf_inj : Set.InjOn f v := by
    intro x hx y hy hxy
    have hxN := (hshift x (hv hx)).1
    have hyN := (hshift y (hv hy)).1
    dsimp [f] at hxy
    omega
  have hv'_sub : v' ⊆ S := by
    rintro y ⟨x, hx, rfl⟩
    exact (hshift x (hv hx)).2
  have hv'_card : ENat.card v' = (k : ℕ∞) :=
    (ENat.card_congr (Equiv.Set.imageOfInjOn f v hf_inj)).symm.trans hcard
  have hv'_eq : v' = {a + t₀ - N + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext y
    simp only [v', Set.mem_image, hveq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by dsimp [f]; omega⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n • d, ⟨n, hn, rfl⟩, by dsimp [f]; omega⟩
  exact hS v' hv'_sub ⟨a + t₀ - N, d, hv'_card, hv'_eq⟩

private lemma exists_good_shift {N : ℕ} {S U : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) (hN : 0 < N) :
    ∃ t ∈ Finset.Ico 1 (2 * N),
      U.card * S.card ≤ (2 * N) * (U.filter (fun x => N ≤ x + t ∧ x + t - N ∈ S)).card := by
  classical
  let T := Finset.Ico 1 (2 * N)
  have hTne : T.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hsum : ∑ t ∈ T, (U.filter (fun x => N ≤ x + t ∧ x + t - N ∈ S)).card = U.card * S.card := by
    calc ∑ t ∈ T, (U.filter (fun x => N ≤ x + t ∧ x + t - N ∈ S)).card
        = ∑ t ∈ T, ∑ x ∈ U, if N ≤ x + t ∧ x + t - N ∈ S then 1 else 0 := by
            refine Finset.sum_congr rfl fun t _ => by rw [Finset.card_filter]
      _ = ∑ x ∈ U, ∑ t ∈ T, if N ≤ x + t ∧ x + t - N ∈ S then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ U, S.card := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [← Finset.card_filter]
            have hxI := Finset.mem_Icc.mp (hU hx)
            refine Finset.card_bij (fun t _ => x + t - N) ?_ ?_ ?_
            · intro t ht; exact (Finset.mem_filter.mp ht).2.2
            · intro t₁ ht₁ t₂ ht₂ heq
              have h1 := (Finset.mem_filter.mp ht₁).2.1
              have h2 := (Finset.mem_filter.mp ht₂).2.1
              omega
            · intro y hy
              have hyI := Finset.mem_Icc.mp (hS hy)
              refine ⟨y + N - x, Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, ?_⟩, by omega⟩
              simpa [show x + (y + N - x) - N = y by omega] using hy
      _ = U.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
  obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_max_image T
    (fun t => (U.filter (fun x => N ≤ x + t ∧ x + t - N ∈ S)).card) hTne
  refine ⟨t₀, ht₀, ?_⟩
  have hle : ∑ t ∈ T, (U.filter (fun x => N ≤ x + t ∧ x + t - N ∈ S)).card ≤
      T.card * (U.filter (fun x => N ≤ x + t₀ ∧ x + t₀ - N ∈ S)).card := by
    calc ∑ t ∈ T, (U.filter (fun x => N ≤ x + t ∧ x + t - N ∈ S)).card
        ≤ ∑ _t ∈ T, (U.filter (fun x => N ≤ x + t₀ ∧ x + t₀ - N ∈ S)).card :=
            Finset.sum_le_sum fun t ht => hmax t ht
      _ = T.card * (U.filter (fun x => N ≤ x + t₀ ∧ x + t₀ - N ∈ S)).card := by
            rw [Finset.sum_const, smul_eq_mul]
  have hTcard : T.card ≤ 2 * N := by simp [T]
  rw [hsum] at hle
  exact hle.trans (Nat.mul_le_mul_right _ hTcard)

private lemma greedy_cover {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hN : 0 < N) :
    ∀ r : ℕ, ∃ (ts : Fin r → ℕ) (U : Finset ℕ),
      U ⊆ Finset.Icc 1 N ∧
      (∀ x ∈ Finset.Icc 1 N, x ∉ U → ∃ c : Fin r, N ≤ x + ts c ∧ x + ts c - N ∈ S) ∧
      (U.card : ℝ) ≤ (N : ℝ) * Real.exp (-((r : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)))) := by
  classical
  intro r
  induction r with
  | zero =>
    refine ⟨Fin.elim0, Finset.Icc 1 N, Subset.rfl, fun _ hx hnot => absurd hx hnot, ?_⟩
    simp
  | succ r ih =>
    obtain ⟨ts, U, hUsub, hUcov, hUcard⟩ := ih
    obtain ⟨t₀, -, hgood⟩ := exists_good_shift hS hUsub hN
    let hit := U.filter (fun x => N ≤ x + t₀ ∧ x + t₀ - N ∈ S)
    let U' := U.filter (fun x => ¬ (N ≤ x + t₀ ∧ x + t₀ - N ∈ S))
    have hcard_add : hit.card + U'.card = U.card := by
      simp only [hit, U', Finset.card_filter, ← Finset.sum_add_distrib]
      trans ∑ _x ∈ U, 1
      · refine Finset.sum_congr rfl fun x _ => by split_ifs <;> omega
      · simp
    have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hstep : (U'.card : ℝ) ≤ (U.card : ℝ) * Real.exp (-((S.card : ℝ) / (2 * (N : ℝ)))) := by
      have hgoodR : (U.card : ℝ) * (S.card : ℝ) ≤ (2 * (N : ℝ)) * (hit.card : ℝ) := by
        exact_mod_cast hgood
      have hhitR : (U.card : ℝ) * ((S.card : ℝ) / (2 * (N : ℝ))) ≤ (hit.card : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ h2Npos]; linarith
      have hU'eq : (U'.card : ℝ) = (U.card : ℝ) - (hit.card : ℝ) := by
        have : (hit.card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hcard_add
        linarith
      have h1 : (U'.card : ℝ) ≤ (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) := by linarith
      have h2 : 1 - (S.card : ℝ) / (2 * (N : ℝ)) ≤
          Real.exp (-((S.card : ℝ) / (2 * (N : ℝ)))) := by
        linarith [Real.add_one_le_exp (-((S.card : ℝ) / (2 * (N : ℝ))))]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    refine ⟨Fin.snoc ts t₀, U', (Finset.filter_subset _ U).trans hUsub, ?_, ?_⟩
    · intro x hx hnotU'
      by_cases hxU : x ∈ U
      · have hxt : N ≤ x + t₀ ∧ x + t₀ - N ∈ S := by
          by_contra hnt
          exact hnotU' (Finset.mem_filter.mpr ⟨hxU, hnt⟩)
        exact ⟨Fin.last r, by simpa using hxt⟩
      · obtain ⟨c, hc⟩ := hUcov x hx hxU
        exact ⟨c.castSucc, by simpa using hc⟩
    · calc (U'.card : ℝ)
          ≤ (U.card : ℝ) * Real.exp (-((S.card : ℝ) / (2 * (N : ℝ)))) := hstep
        _ ≤ ((N : ℝ) * Real.exp (-((r : ℝ) * (S.card : ℝ) / (2 * (N : ℝ))))) *
              Real.exp (-((S.card : ℝ) / (2 * (N : ℝ)))) :=
            mul_le_mul_of_nonneg_right hUcard (Real.exp_pos _).le
        _ = (N : ℝ) * Real.exp (-(((r + 1 : ℕ) : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)))) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2; push_cast; ring

end OMA.P_Erdos142_R40_H4_R3_H2_R2_H1_R2_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2.H2 := by
  classical
  intro k j hk hj S hS hSne hfree
  set N : ℕ := 4 ^ j
  have hNpos : 0 < N := pow_pos (by norm_num) j
  have hSpos : 0 < S.card := Finset.Nonempty.card_pos hSne
  have hSleN : S.card ≤ N := by
    calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
      _ = N := by simp
  let r : ℕ := (4 * j * N + S.card - 1) / S.card
  have hrS_ge : 4 * j * N ≤ r * S.card := by
    dsimp [r]
    have hdiv := Nat.div_add_mod (4 * j * N + S.card - 1) S.card
    have hmod := Nat.mod_lt (4 * j * N + S.card - 1) hSpos
    rw [Nat.mul_comm] at hdiv
    omega
  have hrS_le : r * S.card ≤ 8 * j * N := by
    dsimp [r]
    have h1 : (4 * j * N + S.card - 1) / S.card * S.card ≤ 4 * j * N + S.card - 1 :=
      Nat.div_mul_le_self _ _
    have hNle : N ≤ j * N := Nat.le_mul_of_pos_left N hj
    have h4 : 4 * j * N = 4 * (j * N) := by ring
    have h8 : 8 * j * N = 8 * (j * N) := by ring
    omega
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
    rw [hr0, zero_mul] at hrS_ge
    have : 0 < 4 * j * N := by positivity
    omega
  obtain ⟨ts, U, -, hUcov, hUcard⟩ :=
    OMA.P_Erdos142_R40_H4_R3_H2_R2_H1_R2_H2.greedy_cover hS hNpos r
  have hUempty : U = ∅ := by
    apply Finset.card_eq_zero.mp
    by_contra hne
    have hU1 : (1 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hexp_ge : 2 * (j : ℝ) ≤ (r : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
      have hrSR : 4 * (j : ℝ) * (N : ℝ) ≤ (r : ℝ) * (S.card : ℝ) := by
        exact_mod_cast hrS_ge
      linarith
    have hlt1 : (N : ℝ) * Real.exp (-(2 * (j : ℝ))) < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have h4e2 : (4 : ℝ) < Real.exp 2 := by
        have hsq : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
        rw [← Real.exp_nat_mul] at hsq
        norm_num at hsq
        exact hsq
      have hpow : (4 : ℝ) ^ j < (Real.exp 2) ^ j :=
        pow_lt_pow_left₀ h4e2 (by norm_num) (by omega : j ≠ 0)
      rw [← Real.exp_nat_mul] at hpow
      have hlt : (N : ℝ) < Real.exp (2 * (j : ℝ)) := by
        have hN_eq : (N : ℝ) = (4 : ℝ) ^ j := by dsimp [N]; norm_cast
        rw [hN_eq]
        simpa [mul_comm] using hpow
      rw [Real.exp_neg]
      have hepos : 0 < Real.exp (2 * (j : ℝ)) := Real.exp_pos _
      calc (N : ℝ) * (Real.exp (2 * (j : ℝ)))⁻¹
          < Real.exp (2 * (j : ℝ)) * (Real.exp (2 * (j : ℝ)))⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hepos.ne'
    have hle : (U.card : ℝ) ≤ (N : ℝ) * Real.exp (-(2 * (j : ℝ))) :=
      hUcard.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _))
    linarith
  have hcov_all : ∀ x ∈ Finset.Icc 1 N, ∃ c : Fin r, N ≤ x + ts c ∧ x + ts c - N ∈ S :=
    fun x hx => hUcov x hx (by rw [hUempty]; simp)
  let t : ℕ → ℕ := fun x =>
    if hx : x ∈ Finset.Icc 1 N then (Classical.choose (hcov_all x hx)).val else 0
  refine ⟨t, ?_, ?_⟩
  · have himg_sub : (Finset.Icc 1 N).image t ⊆ Finset.range r := by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      simp only [t, dif_pos hx, Finset.mem_range]
      exact (Classical.choose (hcov_all x hx)).isLt
    have himg_le : ((Finset.Icc 1 N).image t).card ≤ r :=
      (Finset.card_le_card himg_sub).trans (by simp)
    have hmul : (((Finset.Icc 1 N).image t).card : ℝ) * (S.card : ℝ) ≤
        (r : ℝ) * (S.card : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right S.card himg_le
    have hrSR : (r : ℝ) * (S.card : ℝ) ≤ 8 * (j : ℝ) * (N : ℝ) := by
      exact_mod_cast hrS_le
    have hN_eq : (N : ℝ) = (4 : ℝ) ^ j := by dsimp [N]; norm_cast
    rw [hN_eq] at hrSR
    exact hmul.trans hrSR
  · intro c
    by_cases hc : c < r
    · refine OMA.P_Erdos142_R40_H4_R3_H2_R2_H1_R2_H2.isAPOfLengthFree_of_shift_sub
        (N := N) (t₀ := ts ⟨c, hc⟩) (by omega) ?_ hfree
      intro x hx
      obtain ⟨hxI, htx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      dsimp only [t] at htx
      rw [dif_pos hxI] at htx
      have hfin : Classical.choose (hcov_all x hxI) = ⟨c, hc⟩ := Fin.ext htx
      have hspec := Classical.choose_spec (hcov_all x hxI)
      rw [hfin] at hspec
      exact ⟨hspec.1, Finset.mem_coe.mpr hspec.2⟩
    · refine OMA.P_Erdos142_R40_H4_R3_H2_R2_H1_R2_H2.isAPOfLengthFree_of_shift_sub
        (N := N) (t₀ := 0) (by omega) ?_ hfree
      intro x hx
      obtain ⟨hxI, htx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      dsimp only [t] at htx
      rw [dif_pos hxI] at htx
      have hlt := (Classical.choose (hcov_all x hxI)).isLt
      omega
