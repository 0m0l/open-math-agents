-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_wp_zauner_s_conjecture_R1
import Mathlib
/-! Translation of the Hermitian sum gives covariance, and an explicit vector handles dimension two. -/

open Complex OMA.S_wp_zauner_s_conjecture
open scoped ComplexConjugate

private lemma disp {d : ℕ} [NeZero d] (p q : ZMod d) (φ : ZMod d → ℂ) (x : ZMod d) :
    displace d p q φ x = ZMod.stdAddChar (p * (x - q)) * φ (x - q) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

private lemma conjChar {d : ℕ} [NeZero d] (x : ZMod d) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private lemma covariance {d : ℕ} [NeZero d] (φ : ZMod d → ℂ) (p q r s : ZMod d) :
    ‖herm d (displace d p q φ) (displace d r s φ)‖ =
      ‖herm d φ (displace d (r - p) (s - q) φ)‖ := by
  let t := -(p * (s - q))
  have he : herm d (displace d p q φ) (displace d r s φ) =
      ZMod.stdAddChar t * herm d φ (displace d (r - p) (s - q) φ) := by
    unfold herm
    rw [Finset.mul_sum]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight q)]
    apply Finset.sum_congr rfl
    intro x _
    simp only [show (Equiv.addRight q) x = x + q by rfl, disp, add_sub_cancel_right, map_mul, conjChar]
    rw [show x + q - s = x - (s - q) by abel]
    have hphase : ZMod.stdAddChar (-(p * x)) * ZMod.stdAddChar (r * (x - (s - q))) =
        ZMod.stdAddChar t * ZMod.stdAddChar ((r - p) * (x - (s - q))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      dsimp [t]
      ring
    linear_combination hphase * conj (φ x) * φ (x - (s - q))
  rw [he, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

private lemma twoVector :
    ∃ φ : ZMod 2 → ℂ, herm 2 φ φ = 1 ∧ ∀ c : ZMod 2 × ZMod 2, c ≠ (0, 0) →
      ‖herm 2 φ (displace 2 c.1 c.2 φ)‖ ^ 2 = 1 / (2 + 1 : ℝ) := by
  let t := Real.sqrt (1 / 3)
  let u := Real.sqrt ((1 + t) / 2)
  let v := Real.sqrt ((1 - t) / 4)
  have ht : t ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hu : u ^ 2 = (1 + t) / 2 := Real.sq_sqrt (by dsimp [t]; positivity)
  have hv : v ^ 2 = (1 - t) / 4 := Real.sq_sqrt (by nlinarith [sq_nonneg (t - 1)])
  let φ : ZMod 2 → ℂ := fun i ↦ if i = 0 then ⟨u, 0⟩ else ⟨v, v⟩
  have sum₂ (f : ZMod 2 → ℂ) : ∑ i, f i = f 0 + f 1 := by
    change ∑ i : Fin 2, f i = _
    exact Fin.sum_univ_two _
  have phase : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    rw [show (1 : ZMod 2).val = 1 by rfl]
    push_cast
    convert Complex.exp_pi_mul_I using 2
    ring
  have sub₂ : (0 - 1 : ZMod 2) = 1 := by decide
  refine ⟨φ, ?_, ?_⟩
  · apply Complex.ext <;>
      norm_num [herm, sum₂, φ, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
    nlinarith
  · rintro ⟨j, k⟩ h
    have classify (i : ZMod 2) : i = 0 ∨ i = 1 := by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases classify j with rfl | rfl <;> rcases classify k with rfl | rfl
    all_goals first | exact (h rfl).elim | skip
    all_goals
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num [herm, sum₂, disp, φ, sub₂, show (-1 : ZMod 2) = 1 by decide, phase, AddChar.map_zero_eq_one, Complex.add_re,
        Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      try rw [show ZMod.stdAddChar (-1 : ZMod 2) = (-1 : ℂ) by
        rw [show (-1 : ZMod 2) = 1 by decide, phase]]
      try norm_num
      ring_nf
      simp only [show u ^ 4 = (u ^ 2) ^ 2 by ring, show v ^ 4 = (v ^ 2) ^ 2 by ring, hu, hv]
      nlinarith

theorem OMA.solution : OMA.R_wp_zauner_s_conjecture_R1.H1 := by
  intro h d hd inst
  have core : ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧ ∀ c : ZMod d × ZMod d, c ≠ (0, 0) →
      ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1) := by
    rcases eq_or_lt_of_le hd with he | hl
    · subst d
      exact_mod_cast twoVector
    · exact h d hl
  obtain ⟨φ, hφ, hc⟩ := core
  refine ⟨φ, hφ, ?_⟩
  rintro ⟨p, q⟩ ⟨r, s⟩ hne
  rw [covariance]
  apply hc (r - p, s - q)
  intro he
  apply hne
  exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst he)).symm
    (sub_eq_zero.mp (congrArg Prod.snd he)).symm
