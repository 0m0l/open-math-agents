import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2_H1_R1
import Mathlib

/-!
# A popular derivative-spectrum slice for the cyclic 5-AP density bound

For a dense progression-free set, the balanced function has a large fourth Gowers norm.
Fourier inversion on its two-fold derivatives selects a spectrum. Averaging the additive
quadruple counts for this same spectrum supplies the slice required by the progression
hypothesis. The Fourier and threshold proofs follow the sibling reduction ending in
`H3.R2.H1.R2`. The averaged energy statement follows the reduction ending in
`H3.R1.H1.R1.H1.R1.H3.R1` (credited there to @LordMike).
-/

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2_H1_R1_H1_R1

open Filter Real Finset

/-- Gowers `U^4` non-uniformity of 5-AP-free subsets of `ZMod p` above the `2 ≤ α^4 p` threshold. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (p : ℝ) →
    (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))

/-- Averaged Gowers Cauchy-Schwarz: a large 2-fold derivative spectrum forces large average
additive energy of the slices `ξ h₁`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (θ : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ θ →
    ∀ ξ : ZMod p → ZMod p → ZMod p,
      (p : ℝ) ^ 4 * θ ≤
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
      θ ^ 4 * (p : ℝ) ^ 4 ≤
        ∑ h₁ : ZMod p,
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)

/-- Dense sets with a correlated spectrum and a popular additive-quadruple slice contain a 5-AP. -/
def H3 : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) < (E.card : ℝ) →
      (∃ ξ : ZMod p → ZMod p → ZMod p,
        (p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
        ∃ h₁ : ZMod p, ((α ^ 5 / 10) ^ 16) ^ 4 * (p : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E

lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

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

lemma u2_le_max_fourier {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ)
    (hg : ∀ x : ZMod p, |g x| ≤ 1) :
    ∃ ξ₀ : ZMod p,
      ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ₀)‖ ^ 2 := by
  obtain ⟨ξ₀, hξ₀⟩ := u2_le_fourier_max g hg
  refine ⟨ξ₀, ?_⟩
  have hsum_comm : ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) =
      ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) := by
    calc ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
            g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)
        = ∑ h₃ : ZMod p, ∑ x : ZMod p, ∑ h₄ : ZMod p,
            g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
            g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) := Finset.sum_comm
  rw [hsum_comm]
  exact hξ₀

lemma u4_le_deriv2_spectrum {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (hf : ∀ x : ZMod p, |f x| ≤ 1) :
    ∃ ξ : ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  simp only [← ZMod.toCircle_apply, ← ZMod.stdAddChar_apply]
  have hex : ∀ h₁ h₂ : ZMod p, ∃ ξ₀ : ZMod p,
      ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
        ZMod.stdAddChar (x * ξ₀)‖ ^ 2 := by
    intro h₁ h₂
    let g : ZMod p → ℝ := fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)
    have hg : ∀ x, |g x| ≤ 1 := by
      intro x; dsimp only [g]; simp only [abs_mul]
      have h12 : |f x| * |f (x + h₁)| ≤ 1 := by
        calc |f x| * |f (x + h₁)| ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have h34 : |f (x + h₂)| * |f (x + h₁ + h₂)| ≤ 1 := by
        calc |f (x + h₂)| * |f (x + h₁ + h₂)| ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc |f x| * |f (x + h₁)| * |f (x + h₂)| * |f (x + h₁ + h₂)|
          = (|f x| * |f (x + h₁)|) * (|f (x + h₂)| * |f (x + h₁ + h₂)|) := by ring
        _ ≤ 1 * 1 := mul_le_mul h12 h34 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    obtain ⟨ξ₀, hξ₀⟩ := u2_le_max_fourier g hg
    refine ⟨ξ₀, ?_⟩
    have heq : ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) =
        ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) := by
      refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ =>
        Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]
      have e1 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
      have e2 : x + h₃ + h₂ = x + h₂ + h₃ := by ring
      have e3 : x + h₁ + h₃ + h₂ = x + h₁ + h₂ + h₃ := by ring
      have e4 : x + h₄ + h₁ = x + h₁ + h₄ := by ring
      have e5 : x + h₄ + h₂ = x + h₂ + h₄ := by ring
      have e6 : x + h₁ + h₄ + h₂ = x + h₁ + h₂ + h₄ := by ring
      have e7 : x + h₃ + h₄ + h₁ = x + h₁ + h₃ + h₄ := by ring
      have e8 : x + h₃ + h₄ + h₂ = x + h₂ + h₃ + h₄ := by ring
      have e9 : x + h₁ + h₃ + h₄ + h₂ = x + h₁ + h₂ + h₃ + h₄ := by ring
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
      ring
    rw [heq]
    exact hξ₀
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun h₂ _ => hξ h₁ h₂

lemma u4_to_corr_of_vn {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hvn : H1)
    (hEfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E)
    (hdense : 2 ≤ ((E.card : ℝ) / (p : ℝ)) ^ 4 * (p : ℝ)) :
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    ∃ ξ : ZMod p → ZMod p → ZMod p,
      (p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  intro α f
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hU4 := hvn p E hEfree hdense
  obtain ⟨ξ, hξ⟩ := u4_le_deriv2_spectrum f (balanced_abs_le_one E)
  refine ⟨ξ, ?_⟩
  have hmul_le : (p : ℝ) * ((p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    have hpow : (p : ℝ) * ((p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) = (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 := by ring
    rw [hpow]; exact hU4.trans hξ
  exact le_of_mul_le_mul_left hmul_le hppos

/-- Across the p slices, some quadruple count reaches the lower bound on their mean. -/
lemma popular_slice_quadruples {p : ℕ} [Fact p.Prime] {θ : ℝ} {Q : ZMod p → ℝ}
    (h : θ ^ 4 * (p : ℝ) ^ 4 ≤ ∑ h₁, Q h₁) :
    ∃ h₁, θ ^ 4 * (p : ℝ) ^ 3 ≤ Q h₁ := by
  by_contra! hsmall
  have hlt : (∑ h₁, Q h₁) < ∑ _ : ZMod p, θ ^ 4 * (p : ℝ) ^ 3 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun h₁ _ => hsmall h₁
  have heq : (∑ _ : ZMod p, θ ^ 4 * (p : ℝ) ^ 3) = θ ^ 4 * (p : ℝ) ^ 4 := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  exact (not_lt_of_ge h) (hlt.trans_eq heq)

lemma dense_of_stretched {p m : ℕ} {c ε α : ℝ} (hp : 2 ≤ p)
    (hα : Real.exp (-c * Real.log (p : ℝ) ^ ε) < α)
    (hlog : (m : ℝ) * c * Real.log (p : ℝ) ^ ε + Real.log 2 ≤ Real.log (p : ℝ)) :
    2 ≤ α ^ m * (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h1 : Real.exp ((m : ℝ) * c * Real.log (p : ℝ) ^ ε + Real.log 2) ≤ (p : ℝ) :=
    (Real.le_log_iff_exp_le hp_pos).mp hlog
  have h2 : Real.exp ((m : ℝ) * c * Real.log (p : ℝ) ^ ε + Real.log 2) =
      2 * Real.exp ((m : ℝ) * c * Real.log (p : ℝ) ^ ε) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2] at h1
  have hpow : Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m ≤ α ^ m :=
    pow_le_pow_left₀ (Real.exp_pos _).le hα.le m
  have hprod : Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m *
      Real.exp ((m : ℝ) * c * Real.log (p : ℝ) ^ ε) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : (m : ℝ) * (-c * Real.log (p : ℝ) ^ ε) + (m : ℝ) * c * Real.log (p : ℝ) ^ ε = 0 := by ring
    rw [this, Real.exp_zero]
  calc (2 : ℝ) = Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m *
          (2 * Real.exp ((m : ℝ) * c * Real.log (p : ℝ) ^ ε)) := by
        have : Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m *
            (2 * Real.exp ((m : ℝ) * c * Real.log (p : ℝ) ^ ε)) =
            2 * (Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m *
              Real.exp ((m : ℝ) * c * Real.log (p : ℝ) ^ ε)) := by ring
        rw [this, hprod, mul_one]
    _ ≤ α ^ m * (2 * Real.exp ((m : ℝ) * c * Real.log (p : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ α ^ m * (p : ℝ) := mul_le_mul_of_nonneg_left h1 (pow_nonneg (lt_trans (Real.exp_pos _) hα).le m)

lemma stretched_eventually_small {c ε : ℝ} (m : ℕ) (hc : 0 < c) (hε1 : ε < 1) :
    ∀ᶠ p : ℕ in atTop, (m : ℝ) * c * Real.log (p : ℝ) ^ ε + Real.log 2 ≤ Real.log (p : ℝ) := by
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff : 0 < 1 - ε := by linarith
  have h1 : ∀ᶠ t : ℝ in atTop, 2 * ((m : ℝ) * c + 1) ≤ t ^ (1 - ε) :=
    (tendsto_rpow_atTop hdiff).eventually_ge_atTop (2 * ((m : ℝ) * c + 1))
  filter_upwards [hlog.eventually h1, hlog.eventually_ge_atTop (max 2 (2 * Real.log 2))] with p hp1 hp2
  set t : ℝ := Real.log (p : ℝ)
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) hp2
  have ht_pos : 0 < t := by linarith
  have hlog2 : Real.log 2 ≤ (1 / 2) * t := by
    have := le_trans (le_max_right _ _) hp2; linarith
  have ht_eq : t = t ^ ε * t ^ (1 - ε) := by
    rw [← Real.rpow_add ht_pos, show ε + (1 - ε) = 1 by ring, Real.rpow_one]
  have hm_le : (m : ℝ) * c * t ^ ε ≤ (1 / 2) * t := by
    have hmc : 0 ≤ (m : ℝ) * c := by positivity
    have hmc_lt : 2 * ((m : ℝ) * c) ≤ t ^ (1 - ε) := by linarith
    have hte : 0 ≤ t ^ ε := Real.rpow_nonneg ht_pos.le ε
    have hmul := mul_le_mul_of_nonneg_left hmc_lt hte
    rw [← ht_eq] at hmul
    linarith
  linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2_H1_R1.H1 := by
  intro hvn henergy hexists
  obtain ⟨c, ε, hc, hε, hε1, hAP⟩ := hexists
  refine ⟨1, c, ε, zero_lt_one, hc, hε, ?_⟩
  filter_upwards [hAP, stretched_eventually_small 4 hc hε1] with p hap hlog
  intro hp E hfree
  let : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [one_mul]
  by_contra! hα
  have hdense := dense_of_stretched hp.two_le hα hlog
  obtain ⟨ξ, hcorr⟩ := u4_to_corr_of_vn E hvn hfree hdense
  have havg := henergy p _ _ (balanced_abs_le_one E) (Even.pow_nonneg (by decide) _) ξ hcorr
  have hcard : (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) < (E.card : ℝ) := by
    simpa only [mul_comm] using (lt_div_iff₀ hp_pos).mp hα
  exact hfree (hap E hcard ⟨ξ, hcorr, popular_slice_quadruples havg⟩)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2_H1_R1_H1_R1
