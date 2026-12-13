import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1
import Mathlib

/-!
# Splitting the overlap-count estimate of Minzer, Sah and Sawhney, Lemma 3.3

The second-moment estimate for the number of `c * sqrt m`-friendly bisections of `G(2m,1/2)`
(arXiv:2305.03543, Lemma 3.3 and equation (7.2)) bounds the overlap sum

`sum over k of C(m,k)^2 * J k`,

where `J k` counts the graphs in which two bisections with overlap `k` are both friendly. The
paper splits it into two terms, and so does this reduction, at the fixed margin `c = 1/100`:

* `H1` (middle overlaps, the paper's `16^{-n} C(2n,n)^2 exp(n sup F_2)` term): the middle range
  `m/100 <= k <= m - m/100` contributes at the independence scale `F^2 / 2^C(2m,2)`.
* `H2` (near-boundary overlaps): the total binomial weight of the near range
  `k < m/100` or `k > m - m/100` is at most `C` times the first moment
  `E X = C(2m,m) * F / 2^C(2m,2)`. This is an elementary concentration statement: the binomial
  weight of that range is subexponential in `m`, while `E X` grows exponentially for a fixed small
  margin. It is what makes the near range harmless, and it is the only place the first moment is
  used.

`main` proves the glue: the two ranges partition the overlaps and their two bounds add up to the
parent's inequality with constant `K + C + 1`. Nothing here is specific to the critical constant,
so the fixed margin `1/100` is enough: the parent only asks for some positive `c`.

`H1` is a consequence of MSS24 Lemma 3.3 (their final bound `E X^2 <~ 2 (E X)^2` bounds the whole
overlap sum, hence its middle part); `H2` is not in the paper and has to be proved from the
hypergeometric concentration of the overlap plus the first moment `E X -> infinity`.

Reference: https://arxiv.org/abs/2305.03543 (Lemmas 3.2 and 3.3, equation (7.2)).
-/

namespace OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1

open Green91 Finset Filter
open scoped Classical

/-- MSS24 Lemma 3.3, middle overlaps: at the fixed margin `sqrt m / 100`, the overlap sum over
`m/100 <= k <= m - m/100` is at the independence scale. -/
def H1 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (s : Finset (Fin (2 * m))) (t : ℕ → Finset (Fin (2 * m))), s.card = m →
    (∀ k ≤ m, (t k).card = m ∧ (t k ∩ s).card = k) →
    (∑ k ∈ (range (m + 1)).filter (fun k : ℕ => m / 100 ≤ k ∧ k ≤ m - m / 100),
        (m.choose k : ℝ) ^ 2 *
          ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
            (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G (t k) v : ℝ)) ∧
            (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ))).card : ℝ)) ≤
      K * ((2 * m).choose m : ℝ) *
        ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          ∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)).card : ℝ) ^ 2 /
        (2 : ℝ) ^ ((2 * m).choose 2)

/-- MSS24 Lemma 3.3, near-boundary overlaps: the binomial weight of the overlaps outside
`[m/100, m - m/100]` is at most a constant multiple of the first moment
`C(2m,m) * F / 2^C(2m,2)`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ s : Finset (Fin (2 * m)), s.card = m →
      (∑ k ∈ (range (m + 1)).filter (fun k : ℕ => k < m / 100 ∨ m - m / 100 < k),
        (m.choose k : ℝ) ^ 2) ≤
      C * ((2 * m).choose m : ℝ) *
        ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          ∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)).card : ℝ) /
        (2 : ℝ) ^ ((2 * m).choose 2)

/-- The two ranges partition the overlaps. -/
theorem near_union_middle (m : ℕ) :
    (range (m + 1)).filter (fun k : ℕ => m / 100 ≤ k ∧ k ≤ m - m / 100) ∪
        (range (m + 1)).filter (fun k : ℕ => k < m / 100 ∨ m - m / 100 < k) =
      range (m + 1) := by
  ext k
  simp only [mem_union, mem_filter, mem_range]
  omega

/-- The two ranges are disjoint. -/
theorem near_disjoint_middle (m : ℕ) :
    Disjoint ((range (m + 1)).filter (fun k : ℕ => m / 100 ≤ k ∧ k ≤ m - m / 100))
      ((range (m + 1)).filter (fun k : ℕ => k < m / 100 ∨ m - m / 100 < k)) := by
  rw [Finset.disjoint_filter]
  intro k _ h1 h2
  omega

theorem main : H1 → H2 → OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1.H2 := by
  rintro ⟨K, hK, hEv₁⟩ ⟨C₂, hC₂, hEv₂⟩
  refine ⟨1 / 100, by norm_num, K + C₂ + 1, by positivity, ?_⟩
  filter_upwards [hEv₁, hEv₂, eventually_ge_atTop 100] with m h1 h2 hm
  intro s t hs ht
  dsimp only
  set F : ℝ := ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
    ∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)).card : ℝ) with hF
  set J : ℕ → ℝ := fun k => ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
    (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G (t k) v : ℝ)) ∧
    (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ))).card : ℝ) with hJ
  set mid := (range (m + 1)).filter (fun k : ℕ => m / 100 ≤ k ∧ k ≤ m - m / 100) with hmid
  set near := (range (m + 1)).filter (fun k : ℕ => k < m / 100 ∨ m - m / 100 < k) with hnear
  have hpart : mid ∪ near = range (m + 1) := by
    rw [hmid, hnear]
    exact near_union_middle m
  have hdisj : Disjoint mid near := by
    rw [hmid, hnear]
    exact near_disjoint_middle m
  have hFnn : 0 ≤ F := by
    rw [hF]
    positivity
  have hJle : ∀ k : ℕ, J k ≤ F := by
    intro k
    have hsub : (univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          ((∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G (t k) v : ℝ)) ∧
            (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)))) ⊆
        (univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          ∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)) := by
      intro G hG
      simp only [mem_filter, mem_univ, true_and] at hG ⊢
      exact hG.2
    have hcard : ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          ((∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G (t k) v : ℝ)) ∧
            (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)))).card : ℝ) ≤
        ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          ∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    simpa only [hJ, hF] using hcard
  have hmidb : (∑ k ∈ mid, (m.choose k : ℝ) ^ 2 * J k) ≤
      K * ((2 * m).choose m : ℝ) * F ^ 2 / (2 : ℝ) ^ ((2 * m).choose 2) := by
    have h := h1 s t hs ht
    simpa only [hmid, hJ, hF] using h
  have hnearb : (∑ k ∈ near, (m.choose k : ℝ) ^ 2 * J k) ≤
      C₂ * ((2 * m).choose m : ℝ) * F ^ 2 / (2 : ℝ) ^ ((2 * m).choose 2) := by
    have h := h2 s hs
    have h' : (∑ k ∈ near, (m.choose k : ℝ) ^ 2) ≤
        C₂ * ((2 * m).choose m : ℝ) * F / (2 : ℝ) ^ ((2 * m).choose 2) := by
      simpa only [hnear, hF] using h
    have h1' : (∑ k ∈ near, (m.choose k : ℝ) ^ 2 * J k) ≤
        ∑ k ∈ near, (m.choose k : ℝ) ^ 2 * F := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul_of_nonneg_left (hJle k) (sq_nonneg _)
    have h2' : (∑ k ∈ near, (m.choose k : ℝ) ^ 2 * F) =
        F * ∑ k ∈ near, (m.choose k : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have h3' : F * (∑ k ∈ near, (m.choose k : ℝ) ^ 2) ≤
        F * (C₂ * ((2 * m).choose m : ℝ) * F / (2 : ℝ) ^ ((2 * m).choose 2)) :=
      mul_le_mul_of_nonneg_left h' hFnn
    have h4' : F * (C₂ * ((2 * m).choose m : ℝ) * F / (2 : ℝ) ^ ((2 * m).choose 2)) =
        C₂ * ((2 * m).choose m : ℝ) * F ^ 2 / (2 : ℝ) ^ ((2 * m).choose 2) := by
      ring
    linarith only [h1', h2', h3', h4']
  have h2N : (0 : ℝ) < (2 : ℝ) ^ ((2 * m).choose 2) := by positivity
  have hchoose : (0 : ℝ) < ((2 * m).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
  have hFpos : 0 < F := by
    by_contra hle
    have hle' : F ≤ 0 := le_of_not_gt hle
    have h := h2 s hs
    have hzero : (∑ k ∈ near, (m.choose k : ℝ) ^ 2) ≤ 0 := by
      have hC : C₂ * ((2 * m).choose m : ℝ) * F / (2 : ℝ) ^ ((2 * m).choose 2) ≤ 0 := by
        have h1' : (0 : ℝ) < C₂ * ((2 * m).choose m : ℝ) := mul_pos hC₂ hchoose
        have h2' := mul_le_mul_of_nonneg_left hle' (le_of_lt h1')
        simp only [mul_zero] at h2'
        exact div_nonpos_of_nonpos_of_nonneg h2' (le_of_lt h2N)
      have h3' : (∑ k ∈ near, (m.choose k : ℝ) ^ 2) ≤
          C₂ * ((2 * m).choose m : ℝ) * F / (2 : ℝ) ^ ((2 * m).choose 2) := by
        simpa only [hnear, hF] using h
      linarith only [h3', hC]
    have hmem : 0 ∈ near := by
      rw [hnear]
      simp only [mem_filter, mem_range]
      omega
    have hge : (1 : ℝ) ≤ ∑ k ∈ near, (m.choose k : ℝ) ^ 2 := by
      have hsingle : (m.choose 0 : ℝ) ^ 2 ≤ ∑ k ∈ near, (m.choose k : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun k => (m.choose k : ℝ) ^ 2)
          (fun k _ => sq_nonneg _) hmem
      simpa using hsingle
    linarith only [hzero, hge]
  have hKnn : 0 ≤ K + C₂ + 1 := by linarith only [le_of_lt hK, le_of_lt hC₂]
  have hsum : (∑ k ∈ range (m + 1), (m.choose k : ℝ) ^ 2 * J k) =
      (∑ k ∈ mid, (m.choose k : ℝ) ^ 2 * J k) +
        ∑ k ∈ near, (m.choose k : ℝ) ^ 2 * J k := by
    rw [← Finset.sum_union hdisj, hpart]
  have hpos : (0 : ℝ) < ((2 * m).choose m : ℝ) * F ^ 2 :=
    mul_pos hchoose (pow_pos hFpos 2)
  have hstrict : (K + C₂) * ((2 * m).choose m : ℝ) * F ^ 2 <
      (K + C₂ + 1) * ((2 * m).choose m : ℝ) * F ^ 2 := by
    nlinarith only [hpos]
  have htot : (2 : ℝ) ^ ((2 * m).choose 2) *
      ((∑ k ∈ mid, (m.choose k : ℝ) ^ 2 * J k) +
        ∑ k ∈ near, (m.choose k : ℝ) ^ 2 * J k) ≤
      (K + C₂) * ((2 * m).choose m : ℝ) * F ^ 2 := by
    have e1 : (2 : ℝ) ^ ((2 * m).choose 2) *
        (∑ k ∈ mid, (m.choose k : ℝ) ^ 2 * J k) ≤
        K * ((2 * m).choose m : ℝ) * F ^ 2 := by
      calc (2 : ℝ) ^ ((2 * m).choose 2) * (∑ k ∈ mid, (m.choose k : ℝ) ^ 2 * J k)
          ≤ (2 : ℝ) ^ ((2 * m).choose 2) *
              (K * ((2 * m).choose m : ℝ) * F ^ 2 / (2 : ℝ) ^ ((2 * m).choose 2)) :=
            mul_le_mul_of_nonneg_left hmidb (le_of_lt h2N)
        _ = K * ((2 * m).choose m : ℝ) * F ^ 2 := by field_simp
    have e2 : (2 : ℝ) ^ ((2 * m).choose 2) *
        (∑ k ∈ near, (m.choose k : ℝ) ^ 2 * J k) ≤
        C₂ * ((2 * m).choose m : ℝ) * F ^ 2 := by
      calc (2 : ℝ) ^ ((2 * m).choose 2) * (∑ k ∈ near, (m.choose k : ℝ) ^ 2 * J k)
          ≤ (2 : ℝ) ^ ((2 * m).choose 2) *
              (C₂ * ((2 * m).choose m : ℝ) * F ^ 2 / (2 : ℝ) ^ ((2 * m).choose 2)) :=
            mul_le_mul_of_nonneg_left hnearb (le_of_lt h2N)
        _ = C₂ * ((2 * m).choose m : ℝ) * F ^ 2 := by field_simp
    calc (2 : ℝ) ^ ((2 * m).choose 2) *
          ((∑ k ∈ mid, (m.choose k : ℝ) ^ 2 * J k) +
            ∑ k ∈ near, (m.choose k : ℝ) ^ 2 * J k)
        = (2 : ℝ) ^ ((2 * m).choose 2) * (∑ k ∈ mid, (m.choose k : ℝ) ^ 2 * J k) +
            (2 : ℝ) ^ ((2 * m).choose 2) * (∑ k ∈ near, (m.choose k : ℝ) ^ 2 * J k) := by
          ring
      _ ≤ K * ((2 * m).choose m : ℝ) * F ^ 2 + C₂ * ((2 * m).choose m : ℝ) * F ^ 2 :=
          add_le_add e1 e2
      _ = (K + C₂) * ((2 * m).choose m : ℝ) * F ^ 2 := by ring
  rw [hsum]
  linarith only [htot, hstrict]

end OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1
