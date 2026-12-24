import OMAStatements.S_arxiv_2009_08622
import Mathlib

/-!
Credit: @bigdegenenergy

Sub-reduction of the average rank conjecture for the family `y² = x³ + A x + B`.
Finiteness of the family (Northcott for the Mahler measure) and nonemptiness
(the model `(X^m, X^n)`) are proved here.  The three hypotheses are:
H1: Lang–Néron finite rank over `ℚ(T)`;
H2: the proportion of curves with positive rank tends to zero;
H3: uniform integrability of the rank (large ranks contribute little to the average).
H2 and H3 together give average rank zero.
-/

namespace OMA.R_arxiv_2009_08622_R1

open Filter Polynomial
open scoped BigOperators Topology
open OMA.S_arxiv_2009_08622

/-- Lang–Néron (Mordell–Weil over the function field `ℚ(T)`): every curve of the
form `y² = x³ + A x + B` with nonzero discriminant has finite rank. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 → genericRank P < Cardinal.aleph0

/-- Density zero: the proportion of curves in the family with positive rank tends to `0`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    Tendsto (fun M : ℕ =>
      ((family m n M ∩ {P | (genericRank P).toNat ≠ 0}).ncard : ℝ) / (family m n M).ncard)
      atTop (𝓝 0)

/-- Uniform integrability: curves of rank above a large cutoff `K` contribute
at most `ε` to the average rank, uniformly in `M`. -/
def H3 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ M : ℕ, 2 ≤ M →
    (∑ᶠ P ∈ family m n M,
        (if K < (genericRank P).toNat then ((genericRank P).toNat : ℝ) else 0)) /
      (family m n M).ncard ≤ ε

lemma family_finite (m n M : ℕ) : (family m n M).Finite := by
  have h1 := Polynomial.finite_mahlerMeasure_le m ((M : NNReal) ^ 2)
  have h2 := Polynomial.finite_mahlerMeasure_le n ((M : NNReal) ^ 3)
  refine (h1.prod h2).subset ?_
  rintro ⟨A, B⟩ ⟨hA, hB, hmA, hmB, -⟩
  refine ⟨⟨hA.le, ?_⟩, ⟨hB.le, ?_⟩⟩
  · have : A.mapMahlerMeasure (Int.castRingHom ℂ) = (A.map (Int.castRingHom ℂ)).mahlerMeasure :=
      rfl
    rw [← this]; push_cast; exact hmA.le
  · have : B.mapMahlerMeasure (Int.castRingHom ℂ) = (B.map (Int.castRingHom ℂ)).mahlerMeasure :=
      rfl
    rw [← this]; push_cast; exact hmB.le

lemma mm_X_pow (k : ℕ) : ((X : ℤ[X]) ^ k).mapMahlerMeasure (Int.castRingHom ℂ) = 1 := by
  rw [Polynomial.mapMahlerMeasure_eq, Polynomial.map_pow, Polynomial.map_X]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Polynomial.mahlerMeasure_mul, ih, one_mul]
    have := Polynomial.mahlerMeasure_X_sub_C (0 : ℂ)
    simpa using this

lemma delta_ne (m n : ℕ) : (genericCurve ((X : ℤ[X]) ^ m, (X : ℤ[X]) ^ n)).Δ ≠ 0 := by
  have key : (genericCurve ((X : ℤ[X]) ^ m, (X : ℤ[X]) ^ n)).Δ =
      algebraMap ℚ[X] (RatFunc ℚ) (-(64 : ℚ[X]) * (X ^ m) ^ 3 - 432 * (X ^ n) ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, genericCurve, Polynomial.map_pow,
      Polynomial.map_X, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    ring
  rw [key]
  intro h
  have h0 := RatFunc.algebraMap_injective ℚ (h.trans (map_zero _).symm)
  have := congrArg (Polynomial.eval 1) h0
  norm_num at this

lemma family_nonempty (m n M : ℕ) (hM : 2 ≤ M) :
    ((X : ℤ[X]) ^ m, (X : ℤ[X]) ^ n) ∈ family m n M := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨natDegree_X_pow m, natDegree_X_pow n, ?_, ?_, delta_ne m n⟩
  · rw [mm_X_pow]; exact one_lt_pow₀ (by linarith) (by norm_num)
  · rw [mm_X_pow]; exact one_lt_pow₀ (by linarith) (by norm_num)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2009_08622.main := by
  intro h1 h2 h3 m n hm hn
  refine ⟨fun M hM => ⟨family_finite m n M, ⟨_, family_nonempty m n M hM⟩,
    fun P hP => h1 P hP.2.2.2.2⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := h3 m n hm hn (ε / 2) (by linarith)
  have hd := h2 m n hm hn
  rw [Metric.tendsto_atTop] at hd
  obtain ⟨N, hN⟩ := hd (ε / (2 * (K + 1))) (by positivity)
  refine ⟨max N 2, fun M hM => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  have hMN : N ≤ M := le_trans (le_max_left _ _) hM
  have hdens := hN M hMN
  have hK' := hK M hM2
  set F := family m n M with hF
  have hfin : F.Finite := family_finite m n M
  set s := hfin.toFinset with hs
  set r : Model → ℝ := fun P => ((genericRank P).toNat : ℝ) with hr
  have hsF : ∀ P, P ∈ s ↔ P ∈ F := fun P => hfin.mem_toFinset
  have hcard : (F.ncard : ℝ) = s.card := by
    rw [Set.ncard_eq_toFinset_card F hfin]
  have hpos : (0 : ℝ) < s.card := by
    have : s.Nonempty := ⟨_, (hsF _).2 (family_nonempty m n M hM2)⟩
    exact_mod_cast this.card_pos
  have hinter : F ∩ {P | (genericRank P).toNat ≠ 0} =
      ↑(s.filter (fun P => (genericRank P).toNat ≠ 0)) := by
    ext P
    rw [Finset.coe_filter]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hsF]
  have hdcard : ((F ∩ {P | (genericRank P).toNat ≠ 0}).ncard : ℝ) =
      (s.filter (fun P => (genericRank P).toNat ≠ 0)).card := by
    rw [hinter, Set.ncard_coe_finset]
  have havg : averageRank m n M = (∑ P ∈ s, r P) / s.card := by
    simp only [averageRank, ← hF, hcard]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have htail : (∑ᶠ P ∈ F, (if K < (genericRank P).toNat then r P else 0)) =
      ∑ P ∈ s, (if K < (genericRank P).toNat then r P else 0) :=
    finsum_mem_eq_finite_toFinset_sum _ hfin
  rw [htail, hcard] at hK'
  rw [hdcard, hcard] at hdens
  have hpt : ∑ P ∈ s, r P ≤
      (K : ℝ) * (s.filter (fun P => (genericRank P).toNat ≠ 0)).card +
        ∑ P ∈ s, (if K < (genericRank P).toNat then r P else 0) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro P _
    simp only [hr]
    by_cases h0 : (genericRank P).toNat = 0
    · simp [h0]
    · by_cases hk : K < (genericRank P).toNat
      · simp [h0, hk]
      · rw [if_neg hk, if_pos h0, Nat.cast_one, mul_one, add_zero]
        exact_mod_cast not_lt.mp hk
  have hr0 : 0 ≤ ∑ P ∈ s, r P := Finset.sum_nonneg (fun P _ => by positivity)
  rw [Real.dist_eq, sub_zero, havg, abs_of_nonneg (by positivity)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdens
  set c := ((s.filter (fun P => (genericRank P).toNat ≠ 0)).card : ℝ)
  set T := ∑ P ∈ s, (if K < (genericRank P).toNat then r P else 0)
  rw [div_le_iff₀ hpos] at hK'
  rw [div_lt_iff₀ hpos] at hdens
  rw [div_lt_iff₀ hpos]
  have hKc : (K : ℝ) * c ≤ (K + 1) * c := by
    have : 0 ≤ c := by positivity
    nlinarith
  have hKd : ((K : ℝ) + 1) * c < (K + 1) * (ε / (2 * (K + 1)) * s.card) := by
    have : (0 : ℝ) < K + 1 := by positivity
    exact mul_lt_mul_of_pos_left hdens this
  have heq : ((K : ℝ) + 1) * (ε / (2 * (K + 1)) * s.card) = ε / 2 * s.card := by
    field_simp
  linarith

end OMA.R_arxiv_2009_08622_R1
