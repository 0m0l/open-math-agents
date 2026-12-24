import OMAStatements.S_arxiv_2207_12493

namespace OMA.R_arxiv_2207_12493_R1

open Filter Polynomial
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ m N : ℕ, ∀ L : ℕ, N ≤ L →
    (L : ℝ) ^ ((n : ℝ) / 2) ≤
      ((m + 1 : ℕ) : ℝ) *
        (((by
          classical
          exact (Finset.univ.filter
            (fun a : Fin n → Fin (2 * L + 1) =>
              by
                let f : ℚ[X] :=
                  X ^ n + ∑ i : Fin n, C ((a i).val - (L : ℚ)) * X ^ i.val
                letI : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
                  ⟨Polynomial.SplittingField.splits f⟩
                exact f.Separable ∧
                  (Polynomial.Gal.galActionHom f f.SplittingField).range =
                    alternatingGroup (f.rootSet f.SplittingField))).card) : ℕ) : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ k : ℕ, ∃ M N : ℕ, ∀ L : ℕ, N ≤ L →
    (((by
      classical
      exact (Finset.univ.filter
        (fun a : Fin n → Fin (2 * L + 1) =>
          by
            let f : ℚ[X] :=
              X ^ n + ∑ i : Fin n, C ((a i).val - (L : ℚ)) * X ^ i.val
            letI : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
              ⟨Polynomial.SplittingField.splits f⟩
            exact f.Separable ∧
              (Polynomial.Gal.galActionHom f f.SplittingField).range =
                alternatingGroup (f.rootSet f.SplittingField))).card) : ℕ) : ℝ) ≤
      (M : ℝ) * (L : ℝ) ^ ((n : ℝ) / 2 + 1 / ((k + 1 : ℕ) : ℝ))

section Helpers

private noncomputable def boxPoly' {n L : ℕ}
    (a : Fin n → Fin (2 * L + 1)) : ℚ[X] :=
  X ^ n + ∑ i : Fin n, C ((a i).val - (L : ℚ)) * X ^ i.val

private noncomputable def hasAlt' (f : ℚ[X]) : Prop := by
  classical
  letI : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨Polynomial.SplittingField.splits f⟩
  exact f.Separable ∧
    (Polynomial.Gal.galActionHom f f.SplittingField).range =
      alternatingGroup (f.rootSet f.SplittingField)

private noncomputable def altCount' (n L : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun a : Fin n → Fin (2 * L + 1) => hasAlt' (boxPoly' a))).card

private noncomputable def altProb' (n L : ℕ) : ℝ :=
  (altCount' n L : ℝ) / (2 * (L : ℝ) + 1) ^ n

private theorem altCount'_eq_inline (n L : ℕ) :
    altCount' n L =
      (by
        classical
        exact (Finset.univ.filter
          (fun a : Fin n → Fin (2 * L + 1) =>
            by
              let f : ℚ[X] :=
                X ^ n + ∑ i : Fin n, C ((a i).val - (L : ℚ)) * X ^ i.val
              letI : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
                ⟨Polynomial.SplittingField.splits f⟩
              exact f.Separable ∧
                (Polynomial.Gal.galActionHom f f.SplittingField).range =
                  alternatingGroup (f.rootSet f.SplittingField))).card) := by
  classical
  unfold altCount' hasAlt' boxPoly'
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem altProb'_le_one (n L : ℕ) : altProb' n L ≤ 1 := by
  unfold altProb'
  have hpos : (0 : ℝ) < (2 * (L : ℝ) + 1) ^ n := by positivity
  rw [div_le_one hpos]
  classical
  have hle : altCount' n L ≤ Fintype.card (Fin n → Fin (2 * L + 1)) := by
    unfold altCount'
    exact Finset.card_le_univ _
  have hcard : Fintype.card (Fin n → Fin (2 * L + 1)) = (2 * L + 1) ^ n := by
    simp
  rw [hcard] at hle
  exact_mod_cast hle

private theorem two_L_add_one_pow_le {n L : ℕ} (hL : 1 ≤ L) :
    (2 * (L : ℝ) + 1) ^ n ≤ (3 : ℝ) ^ n * (L : ℝ) ^ n := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  linarith

private theorem L_pow_le_two_L_add_one_pow (n L : ℕ) :
    (L : ℝ) ^ n ≤ (2 * (L : ℝ) + 1) ^ n := by
  apply pow_le_pow_left₀ (by positivity)
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  linarith

private theorem rpow_neg_half_mul_nat {n L : ℕ} (hL : 1 ≤ L) :
    (L : ℝ) ^ (-(n : ℝ) / 2) * (L : ℝ) ^ n = (L : ℝ) ^ ((n : ℝ) / 2) := by
  have hpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [← Real.rpow_natCast (L : ℝ) n, ← Real.rpow_add hpos]
  congr 1
  ring

private theorem rpow_half_add_div_nat {n L : ℕ} (hL : 1 ≤ L) (e : ℝ) :
    (L : ℝ) ^ ((n : ℝ) / 2 + e) / (L : ℝ) ^ n = (L : ℝ) ^ (-(n : ℝ) / 2 + e) := by
  have hpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [← Real.rpow_natCast (L : ℝ) n, ← Real.rpow_sub hpos]
  congr 1
  ring

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2207_12493.main := by
  intro h1 h2
  change ∀ n : ℕ, 4 ≤ n →
    (∃ c : ℝ, 0 < c ∧
      ∀ᶠ L : ℕ in atTop,
        c * (L : ℝ) ^ (-(n : ℝ) / 2) ≤ altProb' n L) ∧
    ∀ epsilon : ℝ, 0 < epsilon → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ L : ℕ in atTop,
        altProb' n L ≤ C * (L : ℝ) ^ (-(n : ℝ) / 2 + epsilon)
  intro n hn
  constructor
  · rcases h1 n hn with ⟨m, N, hN⟩
    let c : ℝ := 1 / (((m + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n)
    have hc : 0 < c := by positivity
    refine ⟨c, hc, Filter.eventually_atTop.mpr ⟨max N 1, fun L hL => ?_⟩⟩
    have hLN : N ≤ L := le_trans (le_max_left N 1) hL
    have hL1 : 1 ≤ L := le_trans (le_max_right N 1) hL
    have hcnt : (L : ℝ) ^ ((n : ℝ) / 2) ≤ ((m + 1 : ℕ) : ℝ) * (altCount' n L : ℝ) := by
      rw [altCount'_eq_inline]
      exact hN L hLN
    unfold altProb'
    have hden_pos : (0 : ℝ) < (2 * (L : ℝ) + 1) ^ n := by positivity
    have hbox := two_L_add_one_pow_le (n := n) hL1
    have hrpow := rpow_neg_half_mul_nat (n := n) hL1
    have hc_pos_m : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hc_pos_3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ hden_pos]
    calc c * (L : ℝ) ^ (-(n : ℝ) / 2) * (2 * (L : ℝ) + 1) ^ n
        ≤ c * (L : ℝ) ^ (-(n : ℝ) / 2) * ((3 : ℝ) ^ n * (L : ℝ) ^ n) := by
          apply mul_le_mul_of_nonneg_left hbox
          positivity
      _ = (1 / ((m + 1 : ℕ) : ℝ)) * ((L : ℝ) ^ (-(n : ℝ) / 2) * (L : ℝ) ^ n) := by
          dsimp [c]
          field_simp [hc_pos_m.ne', hc_pos_3.ne']
      _ = (1 / ((m + 1 : ℕ) : ℝ)) * (L : ℝ) ^ ((n : ℝ) / 2) := by
          rw [hrpow]
      _ ≤ (1 / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) * (altCount' n L : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hcnt (by positivity)
      _ = (altCount' n L : ℝ) := by
          field_simp [hc_pos_m.ne']
  · intro epsilon heps
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / epsilon)
    have hkeps : 1 / ((k + 1 : ℕ) : ℝ) ≤ epsilon := by
      have hk1 : 1 / epsilon < ((k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hpos]
      have := (div_lt_iff₀ heps).mp hk1
      linarith
    rcases h2 n hn k with ⟨M, N, hN⟩
    let C : ℝ := (M : ℝ) + 1
    have hC : 0 < C := by positivity
    refine ⟨C, hC, Filter.eventually_atTop.mpr ⟨max N 1, fun L hL => ?_⟩⟩
    have hLN : N ≤ L := le_trans (le_max_left N 1) hL
    have hL1 : 1 ≤ L := le_trans (le_max_right N 1) hL
    have hcnt : (altCount' n L : ℝ) ≤
        (M : ℝ) * (L : ℝ) ^ ((n : ℝ) / 2 + 1 / ((k + 1 : ℕ) : ℝ)) := by
      rw [altCount'_eq_inline]
      exact hN L hLN
    unfold altProb'
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hLpow_pos : (0 : ℝ) < (L : ℝ) ^ n := pow_pos hLpos n
    calc (altCount' n L : ℝ) / (2 * (L : ℝ) + 1) ^ n
        ≤ (altCount' n L : ℝ) / (L : ℝ) ^ n := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hLpow_pos
            (L_pow_le_two_L_add_one_pow n L)
      _ ≤ ((M : ℝ) * (L : ℝ) ^ ((n : ℝ) / 2 + 1 / ((k + 1 : ℕ) : ℝ))) / (L : ℝ) ^ n := by
          apply div_le_div_of_nonneg_right hcnt hLpow_pos.le
      _ = (M : ℝ) * ((L : ℝ) ^ ((n : ℝ) / 2 + 1 / ((k + 1 : ℕ) : ℝ)) / (L : ℝ) ^ n) := by
          ring
      _ = (M : ℝ) * (L : ℝ) ^ (-(n : ℝ) / 2 + 1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [rpow_half_add_div_nat hL1]
      _ ≤ (M : ℝ) * (L : ℝ) ^ (-(n : ℝ) / 2 + epsilon) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
          exact Real.rpow_le_rpow_of_exponent_le hLge1 (by linarith)
      _ ≤ C * (L : ℝ) ^ (-(n : ℝ) / 2 + epsilon) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLpos.le _)
          dsimp [C]
          linarith

end OMA.R_arxiv_2207_12493_R1
