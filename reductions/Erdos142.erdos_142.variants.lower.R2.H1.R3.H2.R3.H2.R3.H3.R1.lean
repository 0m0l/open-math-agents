import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R3

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3.H2.R3.H3.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3.H2.R3.H3
-- Credit: @agentcarlosian

/-!
# Gowers U^4 + 2-fold Parseval derivative-spectrum + cyclic-to-integer lift reduction

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R3.H3` to three milestones:
1. `H1`: Gowers `U^4` non-uniformity of 5-AP-free subsets of `ZMod p` above `2 <= α ^ 4 * p`.
2. `H2`: Super-polylogarithmic 5-AP existence in `ZMod q` from 2-fold derivative-spectrum
   Fourier correlation.
3. `H3`: Super-polylogarithmic 6-AP existence from 3-fold derivative-spectrum correlation together
   with the integer `r k N` super-polylogarithmic bound for `k = 4 ∨ 7 <= k`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R3_H3_R1

open Filter Real Finset

/-- Gowers `U^4` non-uniformity of 5-AP-free subsets of `ZMod p` above the `2 ≤ α^4 p` threshold. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    2 ≤ α ^ 4 * (p : ℝ) →
    (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)

/-- Super-polylogarithmic 5-AP existence in `ZMod q` from 2-fold derivative-spectrum Fourier correlation. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in Filter.atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ‖∑ x : ZMod q, ((g2 h₁ h₂ x : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E

/-- Super-polylogarithmic 6-AP from 3-fold derivative spectrum and integer `k = 4 ∨ 7 ≤ k` bound. -/
def H3 : Prop :=
  (∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in Filter.atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
            ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) ∧
  (∀ k : ℕ, (k = 4 ∨ 7 ≤ k) → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η)))

lemma eChar_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← Complex.exp_add]
  have hval : ((a + b).val : ℕ) + p * ((a.val + b.val) / p) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) p
  set q : ℕ := (a.val + b.val) / p
  have hdiff :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) =
      (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hvalC : (((a + b).val : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
      exact_mod_cast hval
    have hsub : (((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ) = -((p : ℂ) * (q : ℂ)) := by
      linear_combination hvalC
    calc
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ))
          = (2 * Real.pi * Complex.I / (p : ℂ)) *
              ((((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ)) := by ring
      _ = (2 * Real.pi * Complex.I / (p : ℂ)) * (-((p : ℂ) * (q : ℂ))) := by rw [hsub]
      _ = (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hp]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(q : ℤ), by push_cast; linear_combination hdiff⟩

lemma eChar_zero (p : ℕ) [NeZero p] :
    Complex.exp (2 * Real.pi * Complex.I * (((0 : ZMod p).val : ℕ) : ℂ) / (p : ℂ)) = 1 := by
  simp

lemma eChar_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (p : ℂ)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let ep : ZMod p → ℂ := fun t =>
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))
  change starRingEnd ℂ (ep a) = ep (-a)
  have hconj : starRingEnd ℂ (ep a) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) := by
    dsimp only [ep]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    ring
  rw [hconj]
  have hprod : ep (-a) * ep a = 1 := by
    dsimp only [ep]
    rw [← eChar_add, neg_add_cancel, eChar_zero]
  have hprod2 : Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) * ep a = 1 := by
    dsimp only [ep]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hprod2.trans hprod.symm)

lemma sum_eChar_mul {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((y * ξ).val : ℕ) : ℂ) / (p : ℂ)) =
      if y = 0 then (p : ℂ) else 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let ep : ZMod p → ℂ := fun t =>
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))
  change ∑ ξ : ZMod p, ep (y * ξ) = if y = 0 then (p : ℂ) else 0
  split_ifs with hy
  · subst hy
    simp [ep, ZMod.card]
  · have hshift : ep y * ∑ ξ : ZMod p, ep (y * ξ) = ∑ ξ : ZMod p, ep (y * ξ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun ξ => ?_
      dsimp only [ep]
      rw [← eChar_add]
      have : y + y * ξ = y * (Equiv.addLeft (1 : ZMod p) ξ) := by
        change y + y * ξ = y * (1 + ξ)
        ring
      rw [this]
    have hne : ep y ≠ 1 := by
      intro h1
      dsimp only [ep] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((y.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have : 2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ) =
            2 * Real.pi * Complex.I * (((y.val : ℕ) : ℂ) / (p : ℂ)) := by ring
        rw [← this, hn]
        ring
      have hmul : ((y.val : ℕ) : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hdiv
      have hmulR : (y.val : ℝ) = (n : ℝ) * (p : ℝ) := by exact_mod_cast hmul
      have hy0 : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy ((ZMod.val_eq_zero y).mp h))
      have hylt : y.val < p := ZMod.val_lt y
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        nlinarith [show (0 : ℝ) < (y.val : ℝ) by exact_mod_cast hy0]
      have hn_lt : (n : ℝ) < 1 := by
        nlinarith [show (y.val : ℝ) < (p : ℝ) by exact_mod_cast hylt]
      have hn_pos_z : (0 : ℤ) < n := by exact_mod_cast hn_pos
      have hn0 : n < 1 := by exact_mod_cast hn_lt
      omega
    have hzero : (ep y - 1) * ∑ ξ : ZMod p, ep (y * ξ) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

lemma parseval_sq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p,
      ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := by
  let ep : ZMod p → ℂ := fun t =>
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))
  change ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 =
    (p : ℝ) * ∑ x : ZMod p, g x ^ 2
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, g x ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ : ℂ) ^ 2 =
        ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ep ((x - y) * ξ) := by
      intro ξ
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      have hneg : starRingEnd ℂ (ep (y * ξ)) = ep (-(y * ξ)) := eChar_neg (y * ξ)
      rw [hneg]
      have hmul : ep (x * ξ) * ep (-(y * ξ)) = ep ((x - y) * ξ) := by
        dsimp only [ep]
        rw [← eChar_add]
        have : x * ξ + -(y * ξ) = (x - y) * ξ := by ring
        rw [this]
      calc
        (g x : ℂ) * ep (x * ξ) * ((g y : ℂ) * ep (-(y * ξ)))
            = (g x : ℂ) * (g y : ℂ) * (ep (x * ξ) * ep (-(y * ξ))) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * ep ((x - y) * ξ) := by rw [hmul]
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hswap : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ep ((x - y) * ξ) =
        ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ∑ ξ : ZMod p, ep ((x - y) * ξ) := by
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hsum : ∀ d : ZMod p, ∑ ξ : ZMod p, ep (d * ξ) = if d = 0 then (p : ℂ) else 0 :=
      fun d => sum_eChar_mul d
    simp_rw [hswap, hsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hyx
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hyx)), mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  exact_mod_cast hC

lemma parseval_fourth {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p,
      ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  let ep : ZMod p → ℂ := fun t =>
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))
  change ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 4 =
    (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
      g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 4 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    push_cast
    have hnorm4 : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ : ℂ) ^ 4 =
        ∑ x : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ep ((x - y + u - v) * ξ) := by
      intro ξ
      have hsq : (‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ : ℂ) ^ 2 =
          ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ep ((x - y) * ξ) := by
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        have hneg : starRingEnd ℂ (ep (y * ξ)) = ep (-(y * ξ)) := eChar_neg (y * ξ)
        rw [hneg]
        have hmul : ep (x * ξ) * ep (-(y * ξ)) = ep ((x - y) * ξ) := by
          dsimp only [ep]
          rw [← eChar_add]
          have : x * ξ + -(y * ξ) = (x - y) * ξ := by ring
          rw [this]
        calc
          (g x : ℂ) * ep (x * ξ) * ((g y : ℂ) * ep (-(y * ξ)))
              = (g x : ℂ) * (g y : ℂ) * (ep (x * ξ) * ep (-(y * ξ))) := by ring
          _ = (g x : ℂ) * (g y : ℂ) * ep ((x - y) * ξ) := by rw [hmul]
      have h4 : (‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ : ℂ) ^ 4 =
          ((‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ : ℂ) ^ 2) := by ring
      rw [h4, hsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmul : ep ((x - y) * ξ) * ep ((u - v) * ξ) = ep ((x - y + u - v) * ξ) := by
        dsimp only [ep]
        rw [← eChar_add]
        have : (x - y) * ξ + (u - v) * ξ = (x - y + u - v) * ξ := by ring
        rw [this]
      calc
        (g x : ℂ) * (g y : ℂ) * ep ((x - y) * ξ) * ((g u : ℂ) * (g v : ℂ) * ep ((u - v) * ξ))
            = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
                (ep ((x - y) * ξ) * ep ((u - v) * ξ)) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ep ((x - y + u - v) * ξ) := by rw [hmul]
    simp_rw [hnorm4]
    rw [Finset.sum_comm]
    have hpull : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ep ((x - y + u - v) * ξ) =
        ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ∑ ξ : ZMod p, ep ((x - y + u - v) * ξ) := by
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    have hsum : ∀ d : ZMod p, ∑ ξ : ZMod p, ep (d * ξ) = if d = 0 then (p : ℂ) else 0 :=
      fun d => sum_eChar_mul d
    simp_rw [hpull, hsum]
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
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let ep : ZMod p → ℂ := fun t =>
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))
  have hne : (Finset.univ : Finset (ZMod p)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨ξ₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2) hne
  refine ⟨ξ₀, ?_⟩
  have h4 : ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := parseval_fourth g
  have h2 : ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := parseval_sq g
  have hsum_g2 : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by nlinarith [hg x, sq_abs (g x), abs_nonneg (g x)]
      _ = (p : ℝ) := by simp [ZMod.card]
  have hle : (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ₀)‖ ^ 2) := by
    calc
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
          = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 4 := h4.symm
      _ = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ₀)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 :=
            Finset.sum_le_sum fun ξ _ =>
              mul_le_mul_of_nonneg_right (hmax ξ (Finset.mem_univ ξ)) (sq_nonneg _)
      _ = ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ₀)‖ ^ 2 *
            ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ₀)‖ ^ 2 * ((p : ℝ) * ∑ x : ZMod p, g x ^ 2) := by
            rw [h2]
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ₀)‖ ^ 2 * ((p : ℝ) * (p : ℝ)) := by gcongr
      _ = (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ₀)‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hle hp_pos

lemma u2_le_max_fourier {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ)
    (hg : ∀ x : ZMod p, |g x| ≤ 1) :
    ∃ ξ₀ : ZMod p,
      ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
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
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    ∃ ξ : ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((g2 h₁ h₂ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
  let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
  let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
  have hg1 : ∀ h₁ x, |g1 h₁ x| ≤ 1 := fun h₁ x => by
    dsimp only [g1]; rw [abs_mul]; exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)
  have hg2 : ∀ h₁ h₂ x, |g2 h₁ h₂ x| ≤ 1 := fun h₁ h₂ x => by
    dsimp only [g2]; rw [abs_mul]; exact mul_le_one₀ (hg1 _ _) (abs_nonneg _) (hg1 _ _)
  have hex : ∀ h₁ h₂ : ZMod p, ∃ ξ₀ : ZMod p,
      ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((g2 h₁ h₂ x : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    intro h₁ h₂
    obtain ⟨ξ₀, hξ₀⟩ := u2_le_max_fourier (g2 h₁ h₂) (hg2 h₁ h₂)
    refine ⟨ξ₀, ?_⟩
    have heq : ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄) =
        ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃) * g2 h₁ h₂ (x + h₄) * g2 h₁ h₂ (x + h₃ + h₄) := by
      refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ =>
        Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g3]
      have e1 : x + h₄ + h₃ = x + h₃ + h₄ := by ring
      rw [e1]
      ring
    rw [heq]
    exact hξ₀
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun h₂ _ => hξ h₁ h₂

lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma exp_superpolylog_dense {A c : ℝ} (_hA : 1 < A) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop,
      2 < (p : ℝ) ∧
      2 ≤ (Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)) ^ m * (p : ℝ) := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  let n : ℕ := ⌈A⌉₊ + 1
  have hn_pos : 1 ≤ n := by omega
  have hA_le : A ≤ ((n - 1 : ℕ) : ℝ) := by
    have : n - 1 = ⌈A⌉₊ := by omega
    rw [this]; exact Nat.le_ceil A
  let K : ℝ := (m : ℝ) * c
  have hK_nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hc.le
  let T₀ : ℝ := max 2 (2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2)
  filter_upwards [hloglog_top.eventually_ge_atTop T₀, eventually_gt_atTop 16] with p ht hp16
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  refine ⟨hp_gt2, ?_⟩
  set t : ℝ := Real.log (Real.log (p : ℝ))
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hT_le : 2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2 ≤ t := le_trans (le_max_right _ _) ht
  have hpow_le : t ^ A ≤ t ^ (n - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hA_le
  have htn : t ^ (n - 1) * t = t ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn_pos]
  have hfac : t ^ n / (Nat.factorial n : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t htpos.le n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have htn_le : t ^ n ≤ (Nat.factorial n : ℝ) * Real.exp t := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
  have h1_le : K * t ^ A ≤ (1 / 2) * Real.exp t := by
    have hKt : K * t ^ A * t ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := by
      calc K * t ^ A * t ≤ K * t ^ (n - 1) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK_nn) htpos.le
        _ = K * (t ^ (n - 1) * t) := by ring
        _ = K * t ^ n := by rw [htn]
        _ ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := mul_le_mul_of_nonneg_left htn_le hK_nn
    have h2Kt : 2 * K * (Nat.factorial n : ℝ) ≤ t := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have : (2 * K * (Nat.factorial n : ℝ)) * Real.exp t ≤ t * Real.exp t :=
      mul_le_mul_of_nonneg_right h2Kt hexp_pos.le
    nlinarith
  have h2_le : Real.log 2 ≤ (1 / 2) * Real.exp t := by
    have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have hKfac : 0 ≤ 2 * K * (Nat.factorial n : ℝ) := by positivity
    linarith
  have hlogp_eq : Real.exp t = Real.log (p : ℝ) := Real.exp_log hlogp_pos
  have hsum : K * t ^ A + Real.log 2 ≤ Real.log (p : ℝ) := by linarith
  have hexp_le_p : Real.exp (K * t ^ A + Real.log 2) ≤ (p : ℝ) :=
    (Real.le_log_iff_exp_le hp_pos).mp hsum
  have h2mul : Real.exp (K * t ^ A + Real.log 2) = 2 * Real.exp (K * t ^ A) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2mul] at hexp_le_p
  have hprod : Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : (m : ℝ) * (-c * t ^ A) + K * t ^ A = 0 := by dsimp only [K]; ring
    rw [this, Real.exp_zero]
  calc (2 : ℝ) = Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) := by
        have : Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) =
            2 * (Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A)) := by ring
        rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * t ^ A) ^ m * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le_p (pow_nonneg (Real.exp_pos _).le m)

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma zmod_card_le_r {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (E : Finset (ZMod m))
    (hE : ¬ ∃ a d : ZMod m, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ E) :
    E.card ≤ Erdos142.r k m := by
  have : NeZero m := ⟨by omega⟩
  let sh : ZMod m → ℕ := fun z => z.val + 1
  have hs : E.image sh ⊆ Finset.Icc 1 m := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr ⟨by dsimp [sh]; omega, by dsimp [sh]; have := ZMod.val_lt z; omega⟩
  have hinj : Function.Injective sh := fun x y h => ZMod.val_injective m (by dsimp [sh] at h; omega)
  rw [← Finset.card_image_of_injective E hinj]
  refine le_csSup ⟨m, by rintro _ ⟨T, hT, -, rfl⟩; simpa using Finset.card_le_card hT⟩
    ⟨E.image sh, hs, (apFree_iff (by omega)).mpr ?_, rfl⟩
  rintro ⟨a, d, hd, h⟩
  have p0 := Finset.mem_Icc.mp (hs (h 0 (by omega)))
  have p1 := Finset.mem_Icc.mp (hs (h 1 (by omega)))
  refine hE ⟨(a : ZMod m) - 1, (d : ZMod m), fun e => ?_, fun i hi => ?_⟩
  · have hdvd : m ∣ d := (ZMod.natCast_eq_zero_iff d m).mp e
    have hle := Nat.le_of_dvd hd hdvd
    omega
  · obtain ⟨z, hz, e⟩ := Finset.mem_image.mp (h i hi)
    dsimp [sh] at e
    have eC : ((z.val + 1 : ℕ) : ZMod m) = ((a + i * d : ℕ) : ZMod m) :=
      congrArg (Nat.cast : ℕ → ZMod m) e
    have hzEq : ((z.val : ℕ) : ZMod m) = z := ZMod.natCast_zmod_val z
    push_cast at eC
    rw [hzEq] at eC
    have htarget : z = ((a : ZMod m) - 1) + (i : ZMod m) * (d : ZMod m) := by
      linear_combination eC
    rwa [← htarget]

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R3.H3 := by
  intro hvn4 hinv5 ⟨h6, hrest⟩
  refine ⟨h6, fun k hk => ?_⟩
  rcases hk with rfl | rfl | hk7
  · obtain ⟨C, c, η, hC, hc, hη, hN⟩ := hrest 4 (Or.inl rfl)
    refine ⟨C, c, η, hC, hc, hη, ?_⟩
    filter_upwards [hN] with p hp_bound hp_prime E hfree
    have hle : E.card ≤ Erdos142.r 4 p := zmod_card_le_r (by decide) hp_prime.pos E hfree
    have hleR : (E.card : ℝ) ≤ (Erdos142.r 4 p : ℝ) := by exact_mod_cast hle
    exact hleR.trans hp_bound
  · obtain ⟨A, c, hA1, hc, hP⟩ := hinv5
    refine ⟨1, c, A - 1, one_pos, hc, by linarith, ?_⟩
    filter_upwards [hP, exp_superpolylog_dense hA1 hc 4] with p hp_inv ⟨hp2, hdens⟩ hp_prime E hfree
    have : Fact p.Prime := ⟨hp_prime⟩
    by_contra hgt
    push Not at hgt
    have h1A : 1 + (A - 1) = A := by ring
    rw [one_mul, h1A] at hgt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set α : ℝ := (E.card : ℝ) / (p : ℝ)
    have hα_gt : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < α := by
      dsimp only [α]; rw [lt_div_iff₀ hp_pos, mul_comm]; exact hgt
    have hα4 : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ^ 4 ≤ α ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hα_gt.le 4
    have hdense : 2 ≤ α ^ 4 * (p : ℝ) :=
      hdens.trans (mul_le_mul_of_nonneg_right hα4 hp_pos.le)
    have hu4 := hvn4 p E hfree hdense
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    obtain ⟨ξ, hξ⟩ := u4_le_deriv2_spectrum f (balanced_abs_le_one E)
    have hmul : (p : ℝ) * ((p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) ≤
        (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ‖∑ x : ZMod p, ((g2 h₁ h₂ x : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
      have hpow : (p : ℝ) * ((p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) = (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 := by ring
      rw [hpow]; exact hu4.trans hξ
    exact hfree (hp_inv E hgt ⟨ξ, le_of_mul_le_mul_left hmul hp_pos⟩)
  · obtain ⟨C, c, η, hC, hc, hη, hN⟩ := hrest k (Or.inr hk7)
    refine ⟨C, c, η, hC, hc, hη, ?_⟩
    filter_upwards [hN] with p hp_bound hp_prime E hfree
    have hle : E.card ≤ Erdos142.r k p := zmod_card_le_r (by omega) hp_prime.pos E hfree
    have hleR : (E.card : ℝ) ≤ (Erdos142.r k p : ℝ) := by exact_mod_cast hle
    exact hleR.trans hp_bound

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R3_H3_R1
