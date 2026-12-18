import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R1
import Mathlib

/-!
# From prime cyclic progression bounds to doubly exponential scales

The four-term case uses both the balanced cube count and a large Fourier
coefficient of each multiplicative derivative. For longer progressions the
cyclic cardinality bound applies directly to the same embedded extremizer.
-/

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R1_H2_R1

open Erdos142 Filter Real Finset
open scoped Topology

/-- A shortage of nonconstant four-term progressions forces a large balanced cube count. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (p : ℝ) →
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

/-- Above the density threshold, a large derivative spectrum forces a four-term progression. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod p → ZMod p,
        (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
          ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E

/-- The prime cyclic extremal bound for each fixed longer progression. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop,
    p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

lemma conj_stdAddChar {p : ℕ} [NeZero p] (t : ZMod p) :
    starRingEnd ℂ (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

/-- Orthogonality in counting measure, including the zero frequency. -/
lemma sum_eChar_mul {p : ℕ} [NeZero p] (y : ZMod p) :
    ∑ ξ : ZMod p, ZMod.stdAddChar (y * ξ) = if y = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h, AddChar.map_zero_eq_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

lemma fourier_norm_sq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (ξ : ZMod p) :
    (‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ : ℂ) ^ 2 =
    ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ZMod.stdAddChar ((x - y) * ξ) := by
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_stdAddChar]
  have hmul : ZMod.stdAddChar (x * ξ) * ZMod.stdAddChar (-(y * ξ)) = ZMod.stdAddChar ((x - y) * ξ) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  calc
    (g x : ℂ) * ZMod.stdAddChar (x * ξ) * ((g y : ℂ) * ZMod.stdAddChar (-(y * ξ)))
        = (g x : ℂ) * (g y : ℂ) * (ZMod.stdAddChar (x * ξ) * ZMod.stdAddChar (-(y * ξ))) := by ring
    _ = (g x : ℂ) * (g y : ℂ) * ZMod.stdAddChar ((x - y) * ξ) := by rw [hmul]

lemma parseval_sq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, g x ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [fourier_norm_sq]
    rw [Finset.sum_comm]
    have hswap : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ZMod.stdAddChar ((x - y) * ξ) =
        ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ∑ ξ : ZMod p, ZMod.stdAddChar ((x - y) * ξ) := by
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hswap, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hyx
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hyx)), mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  exact_mod_cast hC

lemma parseval_fourth {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 4 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    push_cast
    have hnorm4 : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ : ℂ) ^ 4 =
        ∑ x : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ZMod.stdAddChar ((x - y + u - v) * ξ) := by
      intro ξ
      have h4 : (‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ : ℂ) ^ 4 =
          ((‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ : ℂ) ^ 2) := by ring
      rw [h4, fourier_norm_sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmul : ZMod.stdAddChar ((x - y) * ξ) * ZMod.stdAddChar ((u - v) * ξ) = ZMod.stdAddChar ((x - y + u - v) * ξ) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      calc
        (g x : ℂ) * (g y : ℂ) * ZMod.stdAddChar ((x - y) * ξ) * ((g u : ℂ) * (g v : ℂ) * ZMod.stdAddChar ((u - v) * ξ))
            = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
                (ZMod.stdAddChar ((x - y) * ξ) * ZMod.stdAddChar ((u - v) * ξ)) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ZMod.stdAddChar ((x - y + u - v) * ξ) := by rw [hmul]
    simp_rw [hnorm4]
    rw [Finset.sum_comm]
    have hpull : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ZMod.stdAddChar ((x - y + u - v) * ξ) =
        ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ∑ ξ : ZMod p, ZMod.stdAddChar ((x - y + u - v) * ξ) := by
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hpull, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft x)
      (fun h₁ => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun y => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - y + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft (x + h₁))
      (fun h₂ => ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₁ + h₂) : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + (x + h₁ + h₂) - v = 0 then (p : ℂ) else 0)
      (fun u => ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_eq_single (x + h₂)]
    · have hz : x - (x + h₁) + (x + h₁ + h₂) - (x + h₂) = 0 := by ring
      rw [hz, if_pos rfl]; ring
    · intro v _ hv
      have hne : x - (x + h₁) + (x + h₁ + h₂) - v ≠ 0 := fun h0 => hv (by linear_combination -h0)
      rw [if_neg hne, mul_zero]
    · intro hv; exact (hv (Finset.mem_univ _)).elim
  exact_mod_cast hC

lemma u2_le_fourier_max {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hne : (Finset.univ : Finset (ZMod p)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨ξ₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) hne
  refine ⟨ξ₀, ?_⟩
  have h4 := parseval_fourth g
  have h2 := parseval_sq g
  have hsum_g2 : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by nlinarith [hg x, sq_abs (g x), abs_nonneg (g x)]
      _ = (p : ℝ) := by simp
  have hle : (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ₀)‖ ^ 2) := by
    calc
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
          = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 4 := h4.symm
      _ = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ₀)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 :=
            Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right (hmax ξ (Finset.mem_univ ξ)) (sq_nonneg _)
      _ = ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ₀)‖ ^ 2 *
            ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ₀)‖ ^ 2 * ((p : ℝ) * ∑ x : ZMod p, g x ^ 2) := by rw [h2]
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ₀)‖ ^ 2 * ((p : ℝ) * (p : ℝ)) := by gcongr
      _ = (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ₀)‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hle hp_pos

lemma u3_le_deriv_spectrum {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ ξ : ZMod p → ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
      (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  simp only [← ZMod.toCircle_apply, ← ZMod.stdAddChar_apply]
  have hper : ∀ h : ZMod p, ∃ ξ₀ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ₀)‖ ^ 2 := by
    intro h
    apply u2_le_fourier_max (fun x => f x * f (x + h))
    intro x; rw [abs_mul]; exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + h))
  choose ξ hξ using hper
  refine ⟨ξ, ?_⟩
  have hswap :
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
      ∑ h : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) := by
    have h1 : ∀ x : ZMod p,
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
        ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
      intro x
      calc
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
            f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
            = ∑ h₁ : ZMod p, ∑ h₃ : ZMod p, ∑ h₂ : ZMod p,
                f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
                f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
              f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
              f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
              Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₁ _ =>
                Finset.sum_congr rfl fun h₂ _ => by ring
    simp_rw [h1]; exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  exact Finset.sum_le_sum fun h _ => hξ h

lemma nat_eq_of_zmod_eq {p x y : ℕ} [NeZero p] (hx : x < p) (hy : y < p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv

lemma step_inc_of_midpoints {x : ℕ → ℕ} {k : ℕ}
    (hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1))
    (h01 : x 0 ≤ x 1) :
    ∀ i < k, x i = x 0 + i * (x 1 - x 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hik
    rcases i with _ | _ | j
    · simp
    · simp; omega
    · show x (j + 2) = x 0 + (j + 2) * (x 1 - x 0)
      have hj0 := ih j (by omega) (by omega)
      have hj1 := ih (j + 1) (by omega) (by omega)
      have hm := hmid j hik
      have hmul1 : (j + 1) * (x 1 - x 0) = j * (x 1 - x 0) + (x 1 - x 0) := by ring
      have hmul2 : (j + 2) * (x 1 - x 0) = j * (x 1 - x 0) + 2 * (x 1 - x 0) := by ring
      omega

lemma step_dec_of_midpoints {x : ℕ → ℕ} {k : ℕ}
    (hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1))
    (h10 : x 1 ≤ x 0) :
    ∀ i < k, x 0 = x i + i * (x 0 - x 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hik
    rcases i with _ | _ | j
    · simp
    · simp; omega
    · show x 0 = x (j + 2) + (j + 2) * (x 0 - x 1)
      have hj0 := ih j (by omega) (by omega)
      have hj1 := ih (j + 1) (by omega) (by omega)
      have hm := hmid j hik
      have hmul1 : (j + 1) * (x 0 - x 1) = j * (x 0 - x 1) + (x 0 - x 1) := by ring
      have hmul2 : (j + 2) * (x 0 - x 1) = j * (x 0 - x 1) + 2 * (x 0 - x 1) := by ring
      omega

/-- Exact Freiman `k`-AP preservation under `ℕ ∩ [1, N] → ZMod p` whenever `2 * N < p`. -/
theorem freiman_zmod_embed {N k p : ℕ} (hk3 : 3 ≤ k) (hp : 2 * N < p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
    E.card = S.card ∧ ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ E := by
  have : NeZero p := ⟨by omega⟩
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) S := by
    intro x hx y hy hxy
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hS hx)).2
    have hyN : y ≤ N := (Finset.mem_Icc.mp (hS hy)).2
    exact nat_eq_of_zmod_eq (by omega) (by omega) hxy
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hprog⟩
  have lift (i : ℕ) (hi : i < k) :
      ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := Finset.mem_image.mp (hprog i hi)
  let x (i : ℕ) := if hi : i < k then (lift i hi).choose else 0
  have hx (i : ℕ) (hi : i < k) : x i ∈ S ∧ (x i : ZMod p) = a + (i : ZMod p) * d := by
    simpa only [x, dif_pos hi] using (lift i hi).choose_spec
  have hx0 := hx 0 (by omega)
  have hx1 := hx 1 (by omega)
  have hne01 : x 0 ≠ x 1 := by
    intro heq
    have h0 : (x 0 : ZMod p) = a := by simpa using hx0.2
    have h1 : (x 1 : ZMod p) = a + d := by simpa using hx1.2
    rw [heq, h1] at h0
    exact hd (by linear_combination h0)
  have hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1) := by
    intro i hik
    have hxi := hx i (by omega)
    have hxi1 := hx (i + 1) (by omega)
    have hxi2 := hx (i + 2) hik
    have hle_i : x i ≤ N := (Finset.mem_Icc.mp (hS hxi.1)).2
    have hle_i1 : x (i + 1) ≤ N := (Finset.mem_Icc.mp (hS hxi1.1)).2
    have hle_i2 : x (i + 2) ≤ N := (Finset.mem_Icc.mp (hS hxi2.1)).2
    apply nat_eq_of_zmod_eq (p := p) (by omega) (by omega)
    push_cast
    rw [hxi.2, hxi1.2, hxi2.2]
    push_cast
    ring
  rw [OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R1.apFree_iff (by omega : 1 < k)] at hfree
  rcases lt_or_gt_of_ne hne01 with hlt | hgt
  · have hstep := step_inc_of_midpoints hmid hlt.le
    refine hfree ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
    rw [← hstep i hi]
    exact (hx i hi).1
  · have hstep := step_dec_of_midpoints hmid hgt.le
    refine hfree ⟨x (k - 1), x 0 - x 1, by omega, fun j hj => ?_⟩
    have hlast := hstep (k - 1) (by omega)
    have hj_rev := hstep (k - 1 - j) (by omega)
    have hadd : (k - 1 - j) * (x 0 - x 1) + j * (x 0 - x 1) = (k - 1) * (x 0 - x 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : j ≤ k - 1)]
    have heq : x (k - 1) + j * (x 0 - x 1) = x (k - 1 - j) := by omega
    rw [heq]
    exact (hx (k - 1 - j) (by omega)).1

/-- The conditional density bound needed for an embedded extremizer.
Only the four-term case needs the lower bound on the balanced density. -/
lemma cyclic_card_bound (h₁ : H1) (h₂ : H2) (h₃ : H3) {k : ℕ} (hk : 4 ≤ k) :
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ E) →
      (k = 4 → 2 ≤ ((E.card : ℝ) / p) ^ 4 * p) →
      (E.card : ℝ) ≤ p * exp (-c * log (log (p : ℝ)) ^ A) := by
  rcases eq_or_lt_of_le hk with rfl | hlong
  · obtain ⟨A, c, hA, hc, hexists⟩ := h₂
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [hexists, eventually_ge_atTop 5] with p hp₂ hp₅
    intro hprime E hfree hdense
    have : Fact p.Prime := ⟨hprime⟩
    have hp : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    let α := (E.card : ℝ) / p
    let f (x : ZMod p) := (if x ∈ E then (1 : ℝ) else 0) - α
    have hα₀ : 0 ≤ α := by positivity
    have hα₁ : α ≤ 1 := by
      apply (div_le_one hp).2
      exact_mod_cast (show E.card ≤ p by simpa using card_le_univ E)
    have hf (x : ZMod p) : |f x| ≤ 1 := by
      dsimp [f]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    obtain ⟨ξ, hξ⟩ := u3_le_deriv_spectrum f hf
    by_contra! hsize
    apply hfree (hp₂ E hsize ⟨ξ, ?_⟩)
    apply le_of_mul_le_mul_left _ hp
    calc (p : ℝ) * (p ^ 3 * (α ^ 4 / 8) ^ 8) = (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 := by ring
      _ ≤ _ := (h₁ p hp₅ E hfree (hdense rfl)).trans hξ
  · obtain ⟨A, c, hA, hc, hbound⟩ := h₃ k hlong
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [hbound] with p hp
    exact fun hprime E hfree _ => hp hprime E hfree

lemma tendsto_bertrand_scale {p : ℕ → ℕ} (hlo : ∀ m, 2 * 2 ^ (2 ^ m) < p m) :
    Tendsto p atTop atTop := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  apply tendsto_atTop_mono (f := fun m : ℕ => 2 ^ (2 ^ m)) _ (hpow.comp hpow)
  intro m
  have := hlo m
  omega

/-- After taking two logs, the factor to absorb is at most exp(t) / log 2.
Eventually c * t^(A-1) exceeds two, leaving exponential decay in t. -/
lemma doubly_exp_decay {A c : ℝ} (hA : 1 < A) (hc : 0 < c) {p : ℕ → ℕ}
    (hlo : ∀ m, 2 * 2 ^ (2 ^ m) < p m) :
    Tendsto (fun m : ℕ => (2 : ℝ) ^ m * exp (-c * log (log (p m : ℝ)) ^ A)) atTop (𝓝 0) := by
  let t (m : ℕ) := log (log (p m : ℝ))
  have ht : Tendsto t atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_bertrand_scale hlo)))
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hA)).comp ht
  have hzero : Tendsto (fun m => exp (-(t m)) / log 2) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).div_const (log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (.of_forall (fun m => by positivity)) ?_
  filter_upwards [ht.eventually_ge_atTop 1, hpow.eventually_ge_atTop (2 / c)] with m ht₁ ht₂
  have htpos : 0 < t m := by linarith
  have hlog₂ : 0 < log 2 := log_pos (by norm_num)
  have hp : (2 : ℝ) ^ (2 ^ m) ≤ p m := by
    exact_mod_cast (show 2 ^ (2 ^ m) ≤ p m by have := hlo m; omega)
  have hlogs := log_le_log (by positivity) hp
  rw [log_pow] at hlogs
  push_cast at hlogs
  have hlogp : 0 < log (p m : ℝ) := lt_of_lt_of_le (by positivity) hlogs
  have hbase : (2 : ℝ) ^ m * log 2 ≤ exp (t m) := by
    simpa [t, exp_log hlogp] using hlogs
  have hgrow : 2 * t m ≤ c * (t m) ^ A := by
    have hcoef : 2 ≤ (t m) ^ (A - 1) * c := (div_le_iff₀ hc).mp ht₂
    have hid : (t m) ^ A = (t m) ^ (A - 1) * t m := by
      rw [← Real.rpow_add_one htpos.ne', sub_add_cancel]
    rw [hid]
    calc 2 * t m ≤ ((t m) ^ (A - 1) * c) * t m :=
          mul_le_mul_of_nonneg_right hcoef htpos.le
      _ = _ := by ring
  apply (le_div_iff₀ hlog₂).2
  calc (2 : ℝ) ^ m * exp (-c * (t m) ^ A) * log 2
      = ((2 : ℝ) ^ m * log 2) * exp (-c * (t m) ^ A) := by ring
    _ ≤ exp (t m) * exp (-c * (t m) ^ A) := by gcongr
    _ ≤ exp (-(t m)) := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)

/-- If the normalized extremal size is at least ε, its density in the
Bertrand modulus is at least ε/(4n), where n is the inner exponent. -/
lemma dense_threshold {n N p B ε : ℝ} (hn : 0 < n) (hN : 0 < N) (hp : 0 < p)
    (hε : 0 < ε) (hlo : N ≤ p) (hhi : p ≤ 4 * N) (hlarge : ε ≤ n * (B / N))
    (hsmall : n ^ 4 / N < (ε / 4) ^ 4 / 2) :
    2 ≤ (B / p) ^ 4 * p := by
  have hB : ε * N ≤ n * B := by
    rw [← mul_div_assoc] at hlarge
    exact (le_div_iff₀ hN).mp hlarge
  have hα : (ε / 4) / n ≤ B / p := by
    rw [div_le_div_iff₀ hn hp]
    nlinarith [mul_le_mul_of_nonneg_left hhi hε.le]
  have hscale := (div_lt_iff₀ hN).mp hsmall
  have htwo : 2 ≤ ((ε / 4) / n) ^ 4 * N := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hn 4)]
    linarith
  exact htwo.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hα 4) hlo hN.le (by positivity))

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R1.H2 := by
  intro h₁ h₂ h₃ k hk
  obtain ⟨A, c, hA, hc, hbound⟩ := cyclic_card_bound h₁ h₂ h₃ hk
  let N (m : ℕ) := (2 : ℕ) ^ (2 ^ m)
  have bertrand (m : ℕ) := Nat.exists_prime_lt_and_le_two_mul (2 * N m) (by positivity)
  choose p hprime hlo hhi using bertrand
  have hpTop := tendsto_bertrand_scale hlo
  have hdec := doubly_exp_decay hA hc hlo
  have hratio := (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hpTop.eventually hbound, hdec.eventually_lt_const (by linarith : 0 < ε / 4),
    hratio.eventually_lt_const (by positivity : 0 < (ε / 4) ^ 4 / 2)] with m hcyc hdecay hratioₘ
  let n : ℝ := (2 : ℝ) ^ m
  have hn : 0 < n := by positivity
  have hN : 0 < (N m : ℝ) := by dsimp [N]; positivity
  have hp : 0 < (p m : ℝ) := by exact_mod_cast (hprime m).pos
  have hlow : (N m : ℝ) ≤ p m := by exact_mod_cast (show N m ≤ p m by have := hlo m; omega)
  have hhigh : (p m : ℝ) ≤ 4 * N m := by exact_mod_cast (show p m ≤ 4 * N m by have := hhi m; omega)
  obtain ⟨S, hS, hfree, hcard⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R1.exists_maximizer (by omega : 1 < k) (N m)
  let E := S.image (fun x : ℕ => (x : ZMod (p m)))
  obtain ⟨hEcard, hEfree⟩ := freiman_zmod_embed (by omega : 3 ≤ k) (hlo m) hS hfree
  have heq : r k (N m) = E.card := hcard.trans hEcard.symm
  have hNr : (N m : ℝ) = (2 : ℝ) ^ (2 ^ m) := by simp [N]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), ← hNr]
  change n * ((r k (N m) : ℝ) / (N m : ℝ)) < ε
  rw [heq]
  by_contra! hlarge
  have hE := hcyc (hprime m) E hEfree (fun _ =>
    dense_threshold hn hN hp hε hlow hhigh hlarge (by simpa [n, hNr, Function.comp_def] using hratioₘ))
  let D := exp (-c * log (log (p m : ℝ)) ^ A)
  have hfour : (E.card : ℝ) / (N m : ℝ) ≤ 4 * D := by
    apply (div_le_iff₀ hN).2
    calc (E.card : ℝ) ≤ p m * D := hE
      _ ≤ (4 * N m) * D := mul_le_mul_of_nonneg_right hhigh (exp_pos _).le
      _ = _ := by ring
  have hlast := mul_le_mul_of_nonneg_left hfour hn.le
  change n * D < ε / 4 at hdecay
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R1_H2_R1

