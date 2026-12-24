import OMAStatements.S_oeis_a341684

-- Reduction oeis-a341684.R1 of A341684: Expansion of the 2-adic integer Sum_{k>=0} k!.
-- Splits the transcendence + base-2 normality conjunction into:
--   H1: non-vanishing of c on irreducible integer polynomials of degree >= 1 with positive leading coeff;
--   H2: asymptotic lower density >= 1 / 2^k for every binary block of length k.

namespace OMA.R_oeis_a341684_R1

open OMA.S_oeis_a341684

private lemma irreducible_neg_poly {p : Polynomial ℤ} (hp : Irreducible p) :
    Irreducible (-p) := by
  refine ⟨fun hu => hp.not_isUnit ?_, fun a b hab => ?_⟩
  · simpa using hu.neg
  · have hmul : p = (-a) * b := by
      have := congrArg Neg.neg hab
      simpa [neg_mul] using this
    rcases hp.isUnit_or_isUnit hmul with ha | hb
    · exact Or.inl (by simpa using ha.neg)
    · exact Or.inr hb

private lemma natDegree_pos_of_aeval_eq_zero {p : Polynomial ℤ} (hp : p ≠ 0)
    (h0 : Polynomial.aeval c p = 0) : 1 ≤ p.natDegree := by
  by_contra hlt
  have hdeg : p.natDegree = 0 := by omega
  have hC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hcoeff : p.coeff 0 ≠ 0 := by
    intro hc
    apply hp
    rw [hC, hc, map_zero]
  rw [hC, Polynomial.aeval_C] at h0
  have hint : ((p.coeff 0 : ℤ) : ℤ_[2]) = 0 := by simpa using h0
  exact hcoeff (Int.cast_eq_zero.mp hint)

private lemma digit_lt_two (i : ℕ) : digit i < 2 := by
  unfold digit
  exact Nat.mod_lt _ (by norm_num)

private lemma occurrences_eq_filter_card {k n : ℕ} (hkn : k ≤ n) (s : Fin k → ℕ) :
    occurrences k s n =
      ((Finset.range (n + 1 - k)).filter (fun i => ∀ j : Fin k, digit (i + j) = s j)).card := by
  unfold occurrences
  have hset :
      {i : ℕ | i + k ≤ n ∧ ∀ j : Fin k, digit (i + j) = s j} =
        (((Finset.range (n + 1 - k)).filter (fun i => ∀ j : Fin k, digit (i + j) = s j) :
          Finset ℕ) : Set ℕ) := by
    ext i
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hj⟩
      exact ⟨by omega, hj⟩
    · rintro ⟨hi, hj⟩
      exact ⟨by omega, hj⟩
  rw [hset, Set.ncard_coe_finset]

private lemma sum_occurrences_eq {k n : ℕ} (hkn : k ≤ n) :
    ∑ t : Fin k → Fin 2, occurrences k (fun j => (t j).val) n = n + 1 - k := by
  let block : ℕ → (Fin k → Fin 2) := fun i j => ⟨digit (i + j), digit_lt_two _⟩
  have hterm : ∀ t : Fin k → Fin 2,
      occurrences k (fun j => (t j).val) n =
        ((Finset.range (n + 1 - k)).filter (fun i => block i = t)).card := by
    intro t
    rw [occurrences_eq_filter_card hkn]
    congr 1
    ext i
    simp only [Finset.mem_filter, block, funext_iff, Fin.ext_iff]
  simp_rw [hterm]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := block) (s := Finset.range (n + 1 - k)) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [← hfib, Finset.card_range]

/-- No irreducible integer polynomial of degree at least 1 with positive leading coefficient
vanishes at the 2-adic integer c. -/
def H1 : Prop :=
  ∀ q : Polynomial ℤ, Irreducible q → 1 ≤ q.natDegree → 0 < q.leadingCoeff →
    Polynomial.aeval c q ≠ 0

/-- Every binary block of length k >= 1 has asymptotic lower density at least 1 / 2^k in the
2-adic binary expansion of c. -/
def H2 : Prop :=
  ∀ (k : ℕ) (s : Fin k → ℕ), 0 < k → (∀ j, s j < 2) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      1 / (2 : ℝ) ^ k - ε ≤ (occurrences k s n : ℝ) / (n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341684.main := by
  intro h1 h2
  constructor
  · -- Part 1: Transcendence from H1 via double strong induction on degree and |leadingCoeff|.
    have hTrans : ∀ d : ℕ, ∀ m : ℕ, ∀ p : Polynomial ℤ,
        p.natDegree = d → p.leadingCoeff.natAbs = m → p ≠ 0 → Polynomial.aeval c p ≠ 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ihd =>
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          intro p hd hm hp h0
          have hdeg : 1 ≤ p.natDegree := natDegree_pos_of_aeval_eq_zero hp h0
          have hnu : ¬ IsUnit p := by
            intro hu
            have := Polynomial.natDegree_eq_zero_of_isUnit hu
            omega
          by_cases hirr : Irreducible p
          · have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
            rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
            · have hirr' : Irreducible (-p) := irreducible_neg_poly hirr
              have hdeg' : 1 ≤ (-p).natDegree := by simpa [Polynomial.natDegree_neg] using hdeg
              have hlc' : 0 < (-p).leadingCoeff := by
                rw [Polynomial.leadingCoeff_neg]
                omega
              have h0' : Polynomial.aeval c (-p) = 0 := by simp [h0]
              exact h1 (-p) hirr' hdeg' hlc' h0'
            · exact h1 p hirr hdeg hpos h0
          · have hfac : ∃ a b : Polynomial ℤ, p = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
              by_contra hno
              push_neg at hno
              exact hirr ⟨hnu, fun a b hab => by
                by_contra hboth
                push_neg at hboth
                exact hboth.2 (hno a b hab hboth.1)⟩
            rcases hfac with ⟨a, b, hab, hna, hnb⟩
            have ha0 : a ≠ 0 := by
              intro h
              apply hp
              rw [hab, h, zero_mul]
            have hb0 : b ≠ 0 := by
              intro h
              apply hp
              rw [hab, h, mul_zero]
            have hmul0 : Polynomial.aeval c a * Polynomial.aeval c b = 0 := by
              rw [← map_mul, ← hab, h0]
            have hdeg_add : a.natDegree + b.natDegree = p.natDegree := by
              rw [hab, Polynomial.natDegree_mul ha0 hb0]
            have hlc_mul : a.leadingCoeff.natAbs * b.leadingCoeff.natAbs = p.leadingCoeff.natAbs := by
              rw [← Int.natAbs_mul, ← Polynomial.leadingCoeff_mul, ← hab]
            have hstep : ∀ x y : Polynomial ℤ,
                x ≠ 0 → y ≠ 0 → ¬ IsUnit y →
                x.natDegree + y.natDegree = p.natDegree →
                x.leadingCoeff.natAbs * y.leadingCoeff.natAbs = p.leadingCoeff.natAbs →
                Polynomial.aeval c x = 0 → False := by
              intro x y hx0 hy0 hny hxy_deg hxy_lc hx_ev
              by_cases hydeg : 0 < y.natDegree
              · exact ihd x.natDegree (by omega) x.leadingCoeff.natAbs x rfl rfl hx0 hx_ev
              · have hydeg0 : y.natDegree = 0 := by omega
                have hyC : y = Polynomial.C y.leadingCoeff := by
                  rw [Polynomial.leadingCoeff, hydeg0]
                  exact Polynomial.eq_C_of_natDegree_eq_zero hydeg0
                have hylc_ne : y.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hy0
                have hylc_ge : 2 ≤ y.leadingCoeff.natAbs := by
                  by_contra hlt2
                  have hylc1 : y.leadingCoeff.natAbs = 1 := by omega
                  have hpm : y.leadingCoeff = 1 ∨ y.leadingCoeff = -1 := Int.natAbs_eq_iff.mp hylc1
                  apply hny
                  rw [hyC]
                  rcases hpm with h1y | hm1y
                  · rw [h1y, map_one]; exact isUnit_one
                  · rw [hm1y, map_neg, map_one]; exact isUnit_one.neg
                have hxlc_pos : 1 ≤ x.leadingCoeff.natAbs := by
                  have hne := Polynomial.leadingCoeff_ne_zero.mpr hx0
                  omega
                have hxm : x.leadingCoeff.natAbs < m := by
                  rw [← hm, ← hxy_lc]
                  nlinarith
                have hxd : x.natDegree = d := by omega
                exact ihm x.leadingCoeff.natAbs hxm x hxd rfl hx0 hx_ev
            rcases mul_eq_zero.mp hmul0 with ha_ev | hb_ev
            · exact hstep a b ha0 hb0 hnb hdeg_add hlc_mul ha_ev
            · exact hstep b a hb0 ha0 hna (by omega) (by rw [mul_comm]; exact hlc_mul) hb_ev
    intro p hp
    exact hTrans p.natDegree p.leadingCoeff.natAbs p rfl rfl hp
  · -- Part 2: Base-2 normality from H2 via block-sum upper bound.
    intro k s hk hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (2 * (2 : ℝ) ^ k)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hδ : 0 < δ := by positivity
    have hall : ∀ᶠ n : ℕ in Filter.atTop,
        ∀ t : Fin k → Fin 2,
          1 / (2 : ℝ) ^ k - δ ≤ (occurrences k (fun j => (t j).val) n : ℝ) / (n : ℝ) :=
      Filter.eventually_all.mpr (fun t => h2 k (fun j => (t j).val) hk (fun j => (t j).isLt) δ hδ)
    have hcomb := hall.and (Filter.eventually_ge_atTop k)
    rcases Filter.eventually_atTop.mp hcomb with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rcases hN n hn with ⟨hlow, hkn⟩
    let t₀ : Fin k → Fin 2 := fun j => ⟨s j, hs j⟩
    have ht₀_eq : (fun j => (t₀ j).val) = s := rfl
    have hlow₀ : 1 / (2 : ℝ) ^ k - δ ≤ (occurrences k s n : ℝ) / (n : ℝ) := by
      simpa [ht₀_eq] using hlow t₀
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hsum_nat := sum_occurrences_eq hkn
    have hsum_real :
        ∑ t : Fin k → Fin 2, (occurrences k (fun j => (t j).val) n : ℝ) / (n : ℝ) =
          ((n + 1 - k : ℕ) : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_div]
      congr 1
      exact_mod_cast hsum_nat
    have hsum_le_one :
        ∑ t : Fin k → Fin 2, (occurrences k (fun j => (t j).val) n : ℝ) / (n : ℝ) ≤ 1 := by
      rw [hsum_real, div_le_one hn_pos]
      have hle : n + 1 - k ≤ n := by omega
      exact_mod_cast hle
    have hsplit :
        (occurrences k s n : ℝ) / (n : ℝ) +
          ∑ t ∈ Finset.univ.erase t₀, (occurrences k (fun j => (t j).val) n : ℝ) / (n : ℝ) =
        ∑ t : Fin k → Fin 2, (occurrences k (fun j => (t j).val) n : ℝ) / (n : ℝ) := by
      simpa [ht₀_eq] using Finset.add_sum_erase Finset.univ
        (fun t : Fin k → Fin 2 => (occurrences k (fun j => (t j).val) n : ℝ) / (n : ℝ))
        (Finset.mem_univ t₀)
    have herase_low :
        ∑ t ∈ Finset.univ.erase t₀, (1 / (2 : ℝ) ^ k - δ) ≤
          ∑ t ∈ Finset.univ.erase t₀, (occurrences k (fun j => (t j).val) n : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum (fun t _ => hlow t)
    have hcard_erase : ((Finset.univ.erase t₀).card : ℝ) = (2 : ℝ) ^ k - 1 := by
      have hcard_nat : (Finset.univ.erase t₀).card = 2 ^ k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ t₀)]
        simp
      rw [hcard_nat]
      have h1le : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.cast_sub h1le]
      simp
    have herase_val :
        ∑ _t ∈ Finset.univ.erase t₀, (1 / (2 : ℝ) ^ k - δ) =
          1 - 1 / (2 : ℝ) ^ k - ((2 : ℝ) ^ k - 1) * δ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
      field_simp
    have hup₀ : (occurrences k s n : ℝ) / (n : ℝ) ≤
        1 / (2 : ℝ) ^ k + ((2 : ℝ) ^ k - 1) * δ := by
      linarith
    have hδ_lt : δ < ε := by
      have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.one_le_two_pow (n := k)
      have hden : (1 : ℝ) < 2 * (2 : ℝ) ^ k := by linarith
      dsimp only [δ]
      exact div_lt_self hε hden
    have hmul_lt : ((2 : ℝ) ^ k - 1) * δ < ε := by
      dsimp only [δ]
      have h1 : ((2 : ℝ) ^ k - 1) * (ε / (2 * (2 : ℝ) ^ k)) =
          ε * (((2 : ℝ) ^ k - 1) / (2 * (2 : ℝ) ^ k)) := by ring
      rw [h1]
      have hfrac : ((2 : ℝ) ^ k - 1) / (2 * (2 : ℝ) ^ k) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      nlinarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

end OMA.R_oeis_a341684_R1
