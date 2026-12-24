import OMAStatements.S_arxiv_2507_02588
import Mathlib

open OMA.S_arxiv_2507_02588
open scoped BigOperators
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_02588.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ A _ _ tate w haddL haddR huu hrr hrw u r u' r'
    refine ⟨?_, hrw r u'⟩
    have hsplitL : tate (u, r) (u', r') = tate (u, 1) (u', r') + tate (1, r) (u', r') := by
      simpa using haddL (u, 1) (1, r) (u', r')
    have hsplitR1 : tate (u, 1) (u', r') = tate (u, 1) (u', 1) + tate (u, 1) (1, r') := by
      simpa using haddR (u, 1) (u', 1) (1, r')
    have hsplitR2 : tate (1, r) (u', r') = tate (1, r) (u', 1) + tate (1, r) (1, r') := by
      simpa using haddR (1, r) (u', 1) (1, r')
    rw [hsplitL, hsplitR1, hsplitR2, huu u u', hrr r r', zero_add, add_zero]
  · intro Γ _ _ _ pair halt hnondeg
    have hsum_eq : ∀ a b : Γ,
        ∑ ν : Γ, (pair a ν : ℂ) * (pair ν b : ℂ) =
          if a = b then (Fintype.card Γ : ℂ) else 0 := by
      intro a b
      have hterm : ∀ ν : Γ, (pair a ν : ℂ) * (pair ν b : ℂ) = (pair (a * b⁻¹) ν : ℂ) := by
        intro ν
        have hinv : (pair b⁻¹ ν : ℂ) = (pair ν b : ℂ) := by
          have h1 : (pair b⁻¹ ν : ℂ) * (pair b ν : ℂ) = 1 := by
            have := congrArg (fun u : ℂˣ => (u : ℂ)) (congrArg (fun f : Γ →* ℂˣ => f ν) (map_mul pair b⁻¹ b))
            simpa [mul_comm] using this
          have h2 : (pair ν b : ℂ) * (pair b ν : ℂ) = 1 := by
            rw [mul_comm]; exact halt b ν
          have hne : (pair b ν : ℂ) ≠ 0 := Units.ne_zero _
          exact mul_right_cancel₀ hne (h1.trans h2.symm)
        rw [← hinv, map_mul]
        simp
      simp_rw [hterm]
      by_cases hab : a = b
      · subst hab
        simp [Finset.sum_const, Finset.card_univ]
      · rw [if_neg hab]
        have hne : a * b⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h)
        obtain ⟨τ, hτ⟩ := hnondeg (a * b⁻¹) hne
        have hshift : (pair (a * b⁻¹) τ : ℂ) * ∑ ν : Γ, (pair (a * b⁻¹) ν : ℂ) =
            ∑ ν : Γ, (pair (a * b⁻¹) ν : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_equiv (Equiv.mulLeft τ) (fun _ => by simp) (fun ν _ => ?_)
          change (pair (a * b⁻¹) τ : ℂ) * (pair (a * b⁻¹) ν : ℂ) =
            (pair (a * b⁻¹) (τ * ν) : ℂ)
          exact (Units.val_mul _ _).symm.trans (congrArg Units.val (map_mul (pair (a * b⁻¹)) τ ν).symm)
        have hsub : ((pair (a * b⁻¹) τ : ℂ) - 1) * ∑ ν : Γ, (pair (a * b⁻¹) ν : ℂ) = 0 := by
          rw [sub_mul, one_mul, hshift, sub_self]
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hτ)
    refine ⟨hsum_eq, ?_⟩
    intro X _ _ _ μ s g I hs hg hI γ
    have hnorm : ∀ a ν : Γ, ‖(pair a ν : ℂ)‖ = 1 := by
      intro a ν
      let n : ℕ := Fintype.card Γ
      have hpow1 : (pair a ν : ℂ) ^ n = 1 := by
        have h1 : a ^ n = 1 := pow_card_eq_one
        have h2 := congrArg (fun x : Γ => (pair x ν : ℂ)) h1
        rw [map_pow] at h2
        simpa using h2
      have hnorm_pow : ‖(pair a ν : ℂ)‖ ^ n = 1 := by
        rw [← norm_pow, hpow1, norm_one]
      have hn : 0 < n := Fintype.card_pos
      have hnn : 0 ≤ ‖(pair a ν : ℂ)‖ := norm_nonneg _
      exact (pow_eq_one_iff_of_nonneg hnn hn.ne').mp hnorm_pow
    have hint : ∀ ν : Γ, Integrable (fun x => g x * (pair (s x) ν : ℂ) * (pair ν γ : ℂ)) μ := by
      intro ν
      have hmeas : AEStronglyMeasurable (fun x => g x * (pair (s x) ν : ℂ) * (pair ν γ : ℂ)) μ := by
        have h1 : Measurable (fun x => (pair (s x) ν : ℂ)) :=
          (measurable_of_countable (fun a : Γ => (pair a ν : ℂ))).comp hs
        exact (hg.aestronglyMeasurable.mul h1.aestronglyMeasurable).mul aestronglyMeasurable_const
      refine Integrable.mono' hg.norm hmeas ?_
      filter_upwards with x
      simp [hnorm]
    have hpull : ∀ ν : Γ, I ν * (pair ν γ : ℂ) =
        ∫ x, g x * (pair (s x) ν : ℂ) * (pair ν γ : ℂ) ∂μ := by
      intro ν
      rw [hI ν, ← integral_mul_const]
    have hsum_int : ∑ ν : Γ, I ν * (pair ν γ : ℂ) =
        ∫ x, ∑ ν : Γ, g x * (pair (s x) ν : ℂ) * (pair ν γ : ℂ) ∂μ := by
      simp_rw [hpull]
      exact (integral_finsetSum Finset.univ (fun ν _ => hint ν)).symm
    have hcard_ne : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hsum_int]
    have hpoint : ∀ x : X,
        ∑ ν : Γ, g x * (pair (s x) ν : ℂ) * (pair ν γ : ℂ) =
          (Fintype.card Γ : ℂ) * (s ⁻¹' {γ}).indicator g x := by
      intro x
      calc ∑ ν : Γ, g x * (pair (s x) ν : ℂ) * (pair ν γ : ℂ)
          = g x * ∑ ν : Γ, (pair (s x) ν : ℂ) * (pair ν γ : ℂ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by ring
        _ = g x * (if s x = γ then (Fintype.card Γ : ℂ) else 0) := by rw [hsum_eq (s x) γ]
        _ = (Fintype.card Γ : ℂ) * (s ⁻¹' {γ}).indicator g x := by
            by_cases hx : s x = γ
            · simp [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hx, mul_comm]
            · simp [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hx]
    simp_rw [hpoint]
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
    rw [integral_indicator (hs (measurableSet_singleton γ))]
  · intro n d degD
    have h2 : (2 : ℤ) ∣ n * (n - 1) := by
      rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n - 1), by subst hk; ring⟩
      · exact ⟨n * k, by subst hk; ring⟩
    have hmul : 2 * (d - shift d degD n) = degD * n * (n - 1) := by
      obtain ⟨m, hm⟩ := h2
      unfold shift
      have hdiv : n * (n - 1) / 2 = m := by rw [hm]; omega
      rw [hdiv, mul_assoc, hm]; ring
    have heven : (2 : ℤ) ∣ degD → shift d degD n ≡ d [ZMOD n] := by
      rintro ⟨k, hk⟩
      refine Int.modEq_iff_dvd.mpr ?_
      obtain ⟨m, hm⟩ := h2
      have hdiv : n * (n - 1) / 2 = m := by rw [hm]; omega
      unfold shift
      rw [hdiv, hk]
      exact ⟨k * (n - 1), by
        have hkm : 2 * m = n * (n - 1) := by omega
        calc d - (d - 2 * k * m) = k * (2 * m) := by ring
          _ = k * (n * (n - 1)) := by rw [hkm]
          _ = n * (k * (n - 1)) := by ring⟩
    refine ⟨h2, hmul, heven, ?_⟩
    intro hcop
    obtain ⟨q, t, hqt⟩ := hcop
    refine ⟨q, ?_, ?_, ?_⟩
    · refine Int.modEq_iff_dvd.mpr ?_
      exact ⟨t, by linarith⟩
    · refine Int.modEq_iff_dvd.mpr ?_
      refine ⟨-t, ?_⟩
      unfold shift
      linarith
    · intro hd
      have hshift_mod : shift d degD n ≡ d [ZMOD n] := heven hd
      have h1 : -q * shift d degD n ≡ -q * d [ZMOD n] := hshift_mod.mul_left (-q)
      have h2' : -q * d ≡ -(1 : ℤ) [ZMOD n] := by
        have hqd : q * d ≡ 1 [ZMOD n] := Int.modEq_iff_dvd.mpr ⟨t, by linarith⟩
        simpa using hqd.neg
      exact h1.trans h2'
