import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H1_R2
import Mathlib

/-!
# Spectral extraction and additive energy for the Gowers cube sum

The Fourier and additive-energy argument follows the proof of H3 in
`proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R2.H2.R1.H3.lean`.
-/

namespace Erdos142Spectral

open Finset

variable {p : ℕ} [NeZero p]

private def q0 (g : ZMod p → ℝ) (h x : ZMod p) : ℝ := g x * g (x + h)

private noncomputable def q1 (g : ZMod p → ℝ) (r : ZMod p) : ℂ :=
  ∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * r)

private noncomputable def q2 (g : ZMod p → ℝ) (r : ZMod p) : ℝ := ‖q1 g r‖ ^ 2

omit [NeZero p] in
private lemma q3 (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) (h x : ZMod p) :
    |q0 g h x| ≤ 1 := by
  rw [q0, abs_mul]
  exact mul_le_one₀ (hg x) (abs_nonneg _) (hg (x + h))

private lemma q4 (x : ZMod p) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    (ZMod.toCircle (N := p)).map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.star_def]

private lemma q5 (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma q6 {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    ((‖∑ x, g x‖ ^ 2 : ℝ) : ℂ) = ∑ x, ∑ y, g x * star (g y) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    ← Complex.star_def, star_sum, sum_mul]
  simp_rw [mul_sum]

private lemma q7 (g : ZMod p → ℝ) (r : ZMod p) :
    (q2 g r : ℂ) =
      ∑ x : ZMod p, ∑ u : ZMod p, (q0 g u x : ℂ) * ZMod.stdAddChar (-(u * r)) := by
  rw [q2, q1, q6]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y ↦
    (g x : ℂ) * ZMod.stdAddChar (x * r) * star ((g y : ℂ) * ZMod.stdAddChar (y * r)))]
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [Equiv.coe_addLeft, star_mul', q5, q4, q0,
    Complex.ofReal_mul]
  rw [show -(u * r) = x * r + -((x + u) * r) by ring, AddChar.map_add_eq_mul]
  ring

private lemma q8 (u : ZMod p) :
    (∑ r : ZMod p, ZMod.stdAddChar (-(u * r))) = if u = 0 then (p : ℂ) else 0 := by
  simpa only [mul_neg, mul_comm _ u, neg_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift (-u) (ZMod.isPrimitive_stdAddChar p)

private lemma q9 (g : ZMod p → ℝ) :
    (∑ r, q2 g r) = (p : ℝ) * ∑ x, g x ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [q7]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  simp_rw [← mul_sum, q8]
  simp [mul_ite, q0, pow_two, mul_comm]

private lemma q10 (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ r, q2 g r) ≤ (p : ℝ) ^ 2 := by
  rw [q9, pow_two]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc
    (∑ x, g x ^ 2) ≤ ∑ _x : ZMod p, (1 : ℝ) := by
      refine sum_le_sum fun x _ ↦ ?_
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
    _ = (p : ℝ) := by simp [ZMod.card]

private lemma q11 (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1)
    {m : ℝ} (hm : ∀ r, q2 g r ≤ m) (hm₀ : 0 ≤ m) :
    (∑ r, q2 g r ^ 2) ≤ m * (p : ℝ) ^ 2 := by
  calc
    (∑ r, q2 g r ^ 2) ≤ ∑ r, m * q2 g r := by
      refine sum_le_sum fun r _ ↦ ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hm r) (sq_nonneg _)
    _ = m * ∑ r, q2 g r := by rw [mul_sum]
    _ ≤ m * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (q10 g hg) hm₀

/-- The Fourier transform of the autocorrelation is the squared Fourier modulus. -/
private lemma q12 (g : ZMod p → ℝ) :
    (p : ℝ) * (∑ u : ZMod p, (∑ x : ZMod p, q0 g u x) ^ 2) =
      ∑ r : ZMod p, q2 g r ^ 2 := by
  let c (u : ZMod p) : ℝ := ∑ x : ZMod p, q0 g u x
  have hc (r : ZMod p) : q1 c (-r) = (q2 g r : ℂ) := by
    rw [q1, q7, sum_comm]
    simp_rw [c, Complex.ofReal_sum, sum_mul, mul_neg]
  change (p : ℝ) * (∑ u, c u ^ 2) = _
  rw [← q9, ← Equiv.sum_comp (Equiv.neg (ZMod p)) (q2 c)]
  refine sum_congr rfl fun r _ ↦ ?_
  change ‖q1 c (-r)‖ ^ 2 = _
  have hnonneg : 0 ≤ q2 g r := sq_nonneg _
  rw [hc, Complex.norm_real, Real.norm_of_nonneg hnonneg]

private lemma q13 (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r : ZMod p,
      (∑ x : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p, q0 g u x * q0 g u (x + v)) ≤
        (p : ℝ) * q2 g r := by
  obtain ⟨r, _, hr⟩ := exists_max_image univ (q2 g) univ_nonempty
  refine ⟨r, ?_⟩
  have hsum : (∑ x : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p, q0 g u x * q0 g u (x + v)) =
      ∑ u : ZMod p, (∑ x : ZMod p, q0 g u x) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [sq, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    exact Equiv.sum_comp (Equiv.addLeft x) (fun y ↦ q0 g u x * q0 g u y)
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  apply le_of_mul_le_mul_left _ hpos
  rw [hsum, q12]
  calc
    (∑ k, q2 g k ^ 2) ≤ q2 g r * (p : ℝ) ^ 2 :=
      q11 g hg (fun k ↦ hr k (mem_univ k)) (sq_nonneg _)
    _ = (p : ℝ) * ((p : ℝ) * q2 g r) := by ring
private lemma q14 (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ ξ : ZMod p → ZMod p,
      (∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) ≤
      (p : ℝ) * ∑ h : ZMod p, q2 (q0 f h) (ξ h) := by
  choose ξ hξ using fun h ↦ q13 (q0 f h) (q3 f hf h)
  refine ⟨ξ, ?_⟩
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun h _ ↦ ?_
  simpa only [q0, add_assoc, add_left_comm, add_comm, mul_assoc] using hξ h

/-- Cauchy–Schwarz bounds the selected Fourier mass by a sum over frequency differences. -/
private lemma q15 (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) :
    (∑ h : ZMod p, q2 (q0 f h) (ξ h)) ^ 2 ≤
      (p : ℝ) ^ 2 * ∑ j : ZMod p × ZMod p, q2 (q0 f (j.2 - j.1)) (ξ j.1 - ξ j.2) := by
  let S : ℝ := ∑ h : ZMod p, q2 (q0 f h) (ξ h)
  let A (i : ZMod p × ZMod p) : ℂ :=
    ∑ h : ZMod p, (q0 f i.2 (i.1 + h) : ℂ) * ZMod.stdAddChar (-(i.2 * ξ h))
  have hweight (h : ZMod p) : (q2 (q0 f h) (ξ h) : ℂ) =
      ∑ i : ZMod p × ZMod p,
        (q0 f i.2 i.1 : ℂ) *
          ((q0 f i.2 (i.1 + h) : ℂ) * ZMod.stdAddChar (-(i.2 * ξ h))) := by
    rw [q7, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun u _ ↦ ?_
    simp only [q0, Complex.ofReal_mul]
    rw [show x + u + h = x + h + u by abel]
    ring
  have hS_eq : (S : ℂ) = ∑ i : ZMod p × ZMod p, (q0 f i.2 i.1 : ℂ) * A i := by
    simp only [S, Complex.ofReal_sum, hweight]
    rw [sum_comm]
    simp only [A, mul_sum]
  have hS₀ : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_le : S ≤ ∑ i : ZMod p × ZMod p, ‖A i‖ := by
    rw [← Real.norm_of_nonneg hS₀, ← Complex.norm_real, hS_eq]
    calc
      _ ≤ ∑ i : ZMod p × ZMod p, ‖(q0 f i.2 i.1 : ℂ) * A i‖ := norm_sum_le _ _
      _ ≤ _ := sum_le_sum fun i _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (q3 f hf i.2 i.1)
  have hCS : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ i : ZMod p × ZMod p, ‖A i‖ ^ 2 := by
    refine (pow_le_pow_left₀ hS₀ hS_le 2).trans ?_
    simpa [Fintype.card_prod, ZMod.card, nsmul_eq_mul, pow_two] using
      sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p × ZMod p)) (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖A i‖)
  -- Expanding the square pairs shifts h and k and leaves the derivative at k - h.
  let K (i j : ZMod p × ZMod p) : ℂ :=
    (q0 f (j.2 - j.1) (i.1 + j.1) : ℂ) *
      (q0 f (j.2 - j.1) (i.1 + j.1 + i.2) : ℂ) * ZMod.stdAddChar (-(i.2 * (ξ j.1 - ξ j.2)))
  have hA_sq : (∑ i : ZMod p × ZMod p, ‖A i‖ ^ 2) =
      ∑ j : ZMod p × ZMod p, q2 (q0 f (j.2 - j.1)) (ξ j.1 - ξ j.2) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum]
    trans ∑ i : ZMod p × ZMod p, ∑ j : ZMod p × ZMod p, K i j
    · refine sum_congr rfl fun i _ ↦ ?_
      dsimp only [A]
      rw [q6, Fintype.sum_prod_type]
      refine sum_congr rfl fun h _ ↦ sum_congr rfl fun k _ ↦ ?_
      simp only [K, q0, Complex.ofReal_mul, star_mul', q5, q4]
      rw [show i.1 + h + (k - h) = i.1 + k by abel,
          show i.1 + h + i.2 = i.1 + i.2 + h by abel,
          show i.1 + i.2 + h + (k - h) = i.1 + i.2 + k by abel,
          show -(i.2 * (ξ h - ξ k)) = -(i.2 * ξ h) + -(-(i.2 * ξ k)) by ring,
          AddChar.map_add_eq_mul]
      ring_nf
    · rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_prod_type, q7]
      simpa only [K, Equiv.coe_addRight, q0, Complex.ofReal_mul] using
        Equiv.sum_comp (Equiv.addRight j.1) (fun x ↦
          ∑ u : ZMod p, (q0 (q0 f (j.2 - j.1)) u x : ℂ) *
            ZMod.stdAddChar (-(u * (ξ j.1 - ξ j.2))))
  rw [← hA_sq]
  exact hCS

private def q16 (ξ : ZMod p → ZMod p) : ℕ :=
  ((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
    (fun r ↦ r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
      ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card

private lemma q17 (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) :
    (∑ h : ZMod p, q2 (q0 f h) (ξ h)) ^ 4 ≤
      (p : ℝ) ^ 9 * (q16 ξ : ℝ) := by
  let S : ℝ := ∑ h : ZMod p, q2 (q0 f h) (ξ h)
  let d (j : ZMod p × ZMod p) : ZMod p × ZMod p := (j.2 - j.1, ξ j.1 - ξ j.2)
  let B (z : ZMod p × ZMod p) : ℝ := q2 (q0 f z.1) z.2
  let N (z : ZMod p × ZMod p) : ℕ := (univ.filter (fun j ↦ d j = z)).card
  have hgroup : (∑ j, B (d j)) = ∑ z, (N z : ℝ) * B z := by
    calc
      _ = ∑ z : ZMod p × ZMod p, ∑ j ∈ univ.filter (fun j ↦ d j = z), B (d j) :=
        (sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _).symm
      _ = _ := by
        refine sum_congr rfl fun z _ ↦ ?_
        simp only [N, ← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun j hj ↦ congrArg B (mem_filter.mp hj).2
  -- Equal values of the difference map are equivalent to equal sums on the graph.
  have hN_sq : (∑ z, (N z : ℝ) ^ 2) = (q16 ξ : ℝ) := by
    let T : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) := univ.filter (fun j ↦ d j.1 = d j.2)
    have hT : (∑ z, N z ^ 2) = T.card := by
      rw [card_eq_sum_card_fiberwise (f := fun j ↦ d j.1)
        (t := (univ : Finset (ZMod p × ZMod p))) (fun _ _ ↦ mem_univ _)]
      refine sum_congr rfl fun z _ ↦ ?_
      let F : Finset (ZMod p × ZMod p) := univ.filter (fun j ↦ d j = z)
      have hF : T.filter (fun j ↦ d j.1 = z) = F ×ˢ F := by
        ext j
        simp only [T, F, mem_filter, mem_univ, true_and, mem_product]
        exact ⟨fun ⟨heq, h⟩ ↦ ⟨h, heq ▸ h⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁.trans h₂.symm, h₁⟩⟩
      rw [hF, card_product, pow_two]
    have hcard : T.card = q16 ξ := by
      let e : (ZMod p × ZMod p) × (ZMod p × ZMod p) ≃ ZMod p × ZMod p × ZMod p × ZMod p :=
        ⟨fun ⟨⟨a, b⟩, c, d⟩ ↦ (a, d, c, b),
         fun ⟨a, b, c, d⟩ ↦ ((a, d), (c, b)), fun _ ↦ rfl, fun _ ↦ rfl⟩
      refine card_equiv e fun ⟨⟨a, b⟩, c, k⟩ ↦ ?_
      simp only [T, mem_filter, mem_univ, true_and]
      change (b - a, ξ a - ξ b) = (k - c, ξ c - ξ k) ↔
        a + k = c + b ∧ ξ a + ξ k = ξ c + ξ b
      rw [Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨by linear_combination -h.1, by linear_combination h.2⟩,
        fun h ↦ ⟨by linear_combination -h.1, by linear_combination h.2⟩⟩
    exact_mod_cast hT.trans hcard
  have hB : (∑ z, B z ^ 2) ≤ (p : ℝ) ^ 5 := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _h : ZMod p, (p : ℝ) ^ 4 := by
        refine sum_le_sum fun h _ ↦ ?_
        let g := q0 f h
        have hg := q3 f hf h
        have hmax (r : ZMod p) : q2 g r ≤ (p : ℝ) ^ 2 :=
          (single_le_sum (f := q2 g) (fun _ _ ↦ sq_nonneg _) (mem_univ r)).trans
            (q10 g hg)
        simpa only [B, ← pow_add] using q11 g hg hmax (sq_nonneg _)
      _ = _ := by simp [ZMod.card, nsmul_eq_mul, pow_succ']
  have h₁ : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ z, (N z : ℝ) * B z := by
    rw [← hgroup]
    exact q15 f hf ξ
  have h₂ := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p × ZMod p)) (fun z ↦ (N z : ℝ)) B
  rw [hN_sq] at h₂
  calc
    S ^ 4 = (S ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 2 * ∑ z, (N z : ℝ) * B z) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = (p : ℝ) ^ 4 * (∑ z, (N z : ℝ) * B z) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 4 * ((q16 ξ : ℝ) * ∑ z, B z ^ 2) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ (p : ℝ) ^ 4 * ((q16 ξ : ℝ) * (p : ℝ) ^ 5) := by gcongr
    _ = (p : ℝ) ^ 9 * (q16 ξ : ℝ) := by ring

end Erdos142Spectral

open Erdos142Spectral in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H1_R2.H3 := by
  intro p hp f hf
  obtain ⟨ξ, hcube⟩ := q14 f hf
  refine ⟨ξ, ?_, ?_⟩
  · simpa only [q2, q1, q0, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      using hcube
  · simpa only [q2, q1, q0, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
      q16] using q17 f hf ξ
