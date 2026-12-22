import OMAStatements.S_mo_456658
import Mathlib.Data.Finset.Sort

open OMA.S_mo_456658

namespace OMA.P_mo_456658

/-! ### Part 1 helpers: `h1Inner` and `psCocycle` -/

lemma h1Inner_eq_sum (s : Finset ℕ) (f g : ℕ →₀ ℂ) (hf : f.support ⊆ s) :
    h1Inner f g = ∑ n ∈ s, ((n + 1 : ℕ) : ℂ) * star (f n) * g n := by
  unfold h1Inner
  rw [Finsupp.sum]
  apply Finset.sum_subset hf
  intro n _ hn
  simp [Finsupp.notMem_support_iff.mp hn]

lemma h1Inner_conj (f g : ℕ →₀ ℂ) : star (h1Inner f g) = h1Inner g f := by
  rw [h1Inner_eq_sum (f.support ∪ g.support) f g Finset.subset_union_left]
  rw [h1Inner_eq_sum (f.support ∪ g.support) g f Finset.subset_union_right]
  rw [star_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [star_mul, star_star, star_natCast]
  ring

lemma h1Inner_add_left (f₁ f₂ g : ℕ →₀ ℂ) :
    h1Inner (f₁ + f₂) g = h1Inner f₁ g + h1Inner f₂ g := by
  have hs : (f₁ + f₂).support ⊆ f₁.support ∪ f₂.support := Finsupp.support_add
  rw [h1Inner_eq_sum (f₁.support ∪ f₂.support) (f₁ + f₂) g hs]
  rw [h1Inner_eq_sum (f₁.support ∪ f₂.support) f₁ g Finset.subset_union_left]
  rw [h1Inner_eq_sum (f₁.support ∪ f₂.support) f₂ g Finset.subset_union_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Finsupp.add_apply, star_add]
  ring

lemma h1Inner_add_right (f g₁ g₂ : ℕ →₀ ℂ) :
    h1Inner f (g₁ + g₂) = h1Inner f g₁ + h1Inner f g₂ := by
  apply star_injective
  rw [star_add, h1Inner_conj, h1Inner_conj, h1Inner_conj, h1Inner_add_left]

lemma h1Inner_zero_left (g : ℕ →₀ ℂ) : h1Inner 0 g = 0 := by
  simp [h1Inner]

lemma h1Inner_zero_right (f : ℕ →₀ ℂ) : h1Inner f 0 = 0 := by
  simp [h1Inner]

lemma part1_norm (g₁ g₂ : LU1) : ‖psCocycle g₁ g₂‖ = 1 := by
  unfold psCocycle
  rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
  set z : ℂ := (1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2)
  have hstar : star z = -z := by
    simp only [z, star_mul, star_sub, h1Inner_conj]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [hhalf]
    ring
  have hre : z.re = 0 := by
    have h1 : (star z).re = z.re := Complex.conj_re z
    have h2 : (-z).re = -z.re := Complex.neg_re z
    rw [hstar, h2] at h1
    linarith
  rw [Complex.norm_exp, hre, Real.exp_zero]

lemma part1_one (g : LU1) : psCocycle lu1One g = 1 ∧ psCocycle g lu1One = 1 := by
  constructor
  · simp [psCocycle, lu1One, h1Inner_zero_left, h1Inner_zero_right]
  · simp [psCocycle, lu1One, h1Inner_zero_left, h1Inner_zero_right]

lemma part1_cocycle (g₁ g₂ g₃ : LU1) :
    psCocycle g₁ g₂ * psCocycle (lu1Mul g₁ g₂) g₃ =
      psCocycle g₁ (lu1Mul g₂ g₃) * psCocycle g₂ g₃ := by
  simp only [psCocycle, lu1Mul, Circle.coe_mul]
  have hc :
      ((g₁.1 : ℂ) ^ g₂.2.1) * (((g₁.1 : ℂ) * (g₂.1 : ℂ)) ^ g₃.2.1) =
        ((g₁.1 : ℂ) ^ (g₂.2.1 + g₃.2.1)) * ((g₂.1 : ℂ) ^ g₃.2.1) := by
    rw [mul_zpow, zpow_add₀ (Circle.coe_ne_zero g₁.1)]
    ring
  have he :
      Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2)) *
          Complex.exp ((1 / 2 : ℂ) * (h1Inner g₃.2.2 (g₁.2.2 + g₂.2.2) - h1Inner (g₁.2.2 + g₂.2.2) g₃.2.2)) =
        Complex.exp ((1 / 2 : ℂ) * (h1Inner (g₂.2.2 + g₃.2.2) g₁.2.2 - h1Inner g₁.2.2 (g₂.2.2 + g₃.2.2))) *
          Complex.exp ((1 / 2 : ℂ) * (h1Inner g₃.2.2 g₂.2.2 - h1Inner g₂.2.2 g₃.2.2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [h1Inner_add_left, h1Inner_add_right, h1Inner_add_left, h1Inner_add_right]
    ring
  calc
    ((g₁.1 : ℂ) ^ g₂.2.1 * Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2))) *
        (((g₁.1 : ℂ) * (g₂.1 : ℂ)) ^ g₃.2.1 *
          Complex.exp ((1 / 2 : ℂ) * (h1Inner g₃.2.2 (g₁.2.2 + g₂.2.2) - h1Inner (g₁.2.2 + g₂.2.2) g₃.2.2)))
      = ((g₁.1 : ℂ) ^ g₂.2.1 * ((g₁.1 : ℂ) * (g₂.1 : ℂ)) ^ g₃.2.1) *
          (Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2)) *
            Complex.exp ((1 / 2 : ℂ) * (h1Inner g₃.2.2 (g₁.2.2 + g₂.2.2) - h1Inner (g₁.2.2 + g₂.2.2) g₃.2.2))) := by ring
    _ = ((g₁.1 : ℂ) ^ (g₂.2.1 + g₃.2.1) * (g₂.1 : ℂ) ^ g₃.2.1) *
          (Complex.exp ((1 / 2 : ℂ) * (h1Inner (g₂.2.2 + g₃.2.2) g₁.2.2 - h1Inner g₁.2.2 (g₂.2.2 + g₃.2.2))) *
            Complex.exp ((1 / 2 : ℂ) * (h1Inner g₃.2.2 g₂.2.2 - h1Inner g₂.2.2 g₃.2.2))) := by rw [hc, he]
    _ = ((g₁.1 : ℂ) ^ (g₂.2.1 + g₃.2.1) *
            Complex.exp ((1 / 2 : ℂ) * (h1Inner (g₂.2.2 + g₃.2.2) g₁.2.2 - h1Inner g₁.2.2 (g₂.2.2 + g₃.2.2)))) *
          ((g₂.1 : ℂ) ^ g₃.2.1 *
            Complex.exp ((1 / 2 : ℂ) * (h1Inner g₃.2.2 g₂.2.2 - h1Inner g₂.2.2 g₃.2.2))) := by ring

lemma part1_nontrivial :
    ¬ ∃ b : LU1 → ℂ, (∀ g, b g ≠ 0) ∧ ∀ g₁ g₂, psCocycle g₁ g₂ * b (lu1Mul g₁ g₂) = b g₁ * b g₂ := by
  rintro ⟨b, hb0, hbc⟩
  let g₁ : LU1 := (-1, 0, 0)
  let g₂ : LU1 := (1, 1, 0)
  have hmul : lu1Mul g₁ g₂ = lu1Mul g₂ g₁ := by
    simp [lu1Mul, g₁, g₂, mul_comm, add_comm]
  have h1 := hbc g₁ g₂
  have h2 := hbc g₂ g₁
  rw [hmul] at h1
  have heq : psCocycle g₁ g₂ * b (lu1Mul g₂ g₁) = psCocycle g₂ g₁ * b (lu1Mul g₂ g₁) := by
    rw [h1, h2, mul_comm (b g₁) (b g₂)]
  have hps : psCocycle g₁ g₂ = psCocycle g₂ g₁ := mul_right_cancel₀ (hb0 (lu1Mul g₂ g₁)) heq
  have hleft : psCocycle g₁ g₂ = -1 := by
    simp [psCocycle, g₁, g₂, h1Inner_zero_left]
  have hright : psCocycle g₂ g₁ = 1 := by
    simp [psCocycle, g₁, g₂, h1Inner_zero_left]
  rw [hleft, hright] at hps
  norm_num at hps

/-! ### Part 2 helpers: `basicAction` and `bargmannForm` -/

lemma basicAction_single (g : LU1) (p : ℤ × (ℕ →₀ ℂ)) (a : ℂ) :
    basicAction g (Finsupp.single p a) =
      (a * ((g.1 : ℂ) ^ p.1) *
        Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 p.2)) •
        Finsupp.single (p.1 + g.2.1, p.2 + g.2.2) (1 : ℂ) := by
  unfold basicAction
  rw [Finsupp.lsum_single]
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply, smul_eq_mul, smul_smul, mul_assoc]

lemma part2_one : basicAction lu1One = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro p a
  rw [basicAction_single]
  simp [lu1One, h1Inner_zero_left, Finsupp.smul_single]

lemma part2_mul (g₁ g₂ : LU1) :
    (basicAction g₁).comp (basicAction g₂) = psCocycle g₁ g₂ • basicAction (lu1Mul g₁ g₂) := by
  apply Finsupp.lhom_ext
  intro p a
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, basicAction_single, map_smul, smul_smul,
    one_mul]
  congr 1
  · simp only [psCocycle, lu1Mul, Circle.coe_mul]
    have hc :
        ((g₂.1 : ℂ) ^ p.1) * ((g₁.1 : ℂ) ^ (p.1 + g₂.2.1)) =
          ((g₁.1 : ℂ) ^ g₂.2.1) * (((g₁.1 : ℂ) * (g₂.1 : ℂ)) ^ p.1) := by
      rw [zpow_add₀ (Circle.coe_ne_zero g₁.1), mul_zpow]
      ring
    have he :
        Complex.exp (-(1 / 2 : ℂ) * h1Inner g₂.2.2 g₂.2.2 - h1Inner g₂.2.2 p.2) *
            Complex.exp (-(1 / 2 : ℂ) * h1Inner g₁.2.2 g₁.2.2 - h1Inner g₁.2.2 (p.2 + g₂.2.2)) =
          Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2)) *
            Complex.exp (-(1 / 2 : ℂ) * h1Inner (g₁.2.2 + g₂.2.2) (g₁.2.2 + g₂.2.2) -
              h1Inner (g₁.2.2 + g₂.2.2) p.2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [h1Inner_add_left, h1Inner_add_right]
      ring
    calc
      a * ((g₂.1 : ℂ) ^ p.1) *
          Complex.exp (-(1 / 2 : ℂ) * h1Inner g₂.2.2 g₂.2.2 - h1Inner g₂.2.2 p.2) *
          (((g₁.1 : ℂ) ^ (p.1 + g₂.2.1)) *
            Complex.exp (-(1 / 2 : ℂ) * h1Inner g₁.2.2 g₁.2.2 - h1Inner g₁.2.2 (p.2 + g₂.2.2)))
        = a * (((g₂.1 : ℂ) ^ p.1) * ((g₁.1 : ℂ) ^ (p.1 + g₂.2.1))) *
            (Complex.exp (-(1 / 2 : ℂ) * h1Inner g₂.2.2 g₂.2.2 - h1Inner g₂.2.2 p.2) *
              Complex.exp (-(1 / 2 : ℂ) * h1Inner g₁.2.2 g₁.2.2 - h1Inner g₁.2.2 (p.2 + g₂.2.2))) := by ring
      _ = a * (((g₁.1 : ℂ) ^ g₂.2.1) * (((g₁.1 : ℂ) * (g₂.1 : ℂ)) ^ p.1)) *
            (Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2)) *
              Complex.exp (-(1 / 2 : ℂ) * h1Inner (g₁.2.2 + g₂.2.2) (g₁.2.2 + g₂.2.2) -
                h1Inner (g₁.2.2 + g₂.2.2) p.2)) := by rw [hc, he]
      _ = ((g₁.1 : ℂ) ^ g₂.2.1 *
            Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2))) *
            (a * (((g₁.1 : ℂ) * (g₂.1 : ℂ)) ^ p.1) *
              Complex.exp (-(1 / 2 : ℂ) * h1Inner (g₁.2.2 + g₂.2.2) (g₁.2.2 + g₂.2.2) -
                h1Inner (g₁.2.2 + g₂.2.2) p.2)) := by ring
  · simp only [lu1Mul]
    congr 2 <;> abel

lemma bargmannForm_zero_left (y : CohFock) : bargmannForm 0 y = 0 := by
  simp [bargmannForm]

lemma bargmannForm_zero_right (x : CohFock) : bargmannForm x 0 = 0 := by
  simp [bargmannForm]

lemma bargmannForm_add_left (x₁ x₂ y : CohFock) :
    bargmannForm (x₁ + x₂) y = bargmannForm x₁ y + bargmannForm x₂ y := by
  unfold bargmannForm
  rw [Finsupp.sum_add_index']
  · intro p
    simp
  · intro p a₁ a₂
    simp only [Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp [star_add, add_mul]

lemma bargmannForm_add_right (x y₁ y₂ : CohFock) :
    bargmannForm x (y₁ + y₂) = bargmannForm x y₁ + bargmannForm x y₂ := by
  have hinner : ∀ (p : ℤ × (ℕ →₀ ℂ)) (a : ℂ),
      ((y₁ + y₂).sum fun q b => if p.1 = q.1 then star a * b * Complex.exp (h1Inner p.2 q.2) else 0) =
        (y₁.sum fun q b => if p.1 = q.1 then star a * b * Complex.exp (h1Inner p.2 q.2) else 0) +
          (y₂.sum fun q b => if p.1 = q.1 then star a * b * Complex.exp (h1Inner p.2 q.2) else 0) := by
    intro p a
    rw [Finsupp.sum_add_index']
    · intro q; simp
    · intro q b₁ b₂; split_ifs <;> simp [mul_add, add_mul]
  unfold bargmannForm
  simp_rw [hinner, Finsupp.sum]
  rw [Finset.sum_add_distrib]

lemma bargmannForm_single (p q : ℤ × (ℕ →₀ ℂ)) (a b : ℂ) :
    bargmannForm (Finsupp.single p a) (Finsupp.single q b) =
      if p.1 = q.1 then star a * b * Complex.exp (h1Inner p.2 q.2) else 0 := by
  unfold bargmannForm
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by split_ifs <;> simp)]

lemma bargmannForm_smul_single (p q : ℤ × (ℕ →₀ ℂ)) (c d a b : ℂ) :
    bargmannForm (c • Finsupp.single p a) (d • Finsupp.single q b) =
      star c * d * bargmannForm (Finsupp.single p a) (Finsupp.single q b) := by
  rw [Finsupp.smul_single, Finsupp.smul_single, bargmannForm_single, bargmannForm_single]
  split_ifs with h
  · simp only [smul_eq_mul, star_mul]
    ring
  · simp

lemma part2_unitary_single (g : LU1) (p q : ℤ × (ℕ →₀ ℂ)) (a b : ℂ) :
    bargmannForm (basicAction g (Finsupp.single p a)) (basicAction g (Finsupp.single q b)) =
      bargmannForm (Finsupp.single p a) (Finsupp.single q b) := by
  rw [basicAction_single, basicAction_single, bargmannForm_smul_single, bargmannForm_single,
    bargmannForm_single]
  simp only [add_left_inj]
  split_ifs with hpq
  · rw [hpq]
    have hcirc : star ((g.1 : ℂ) ^ q.1) * ((g.1 : ℂ) ^ q.1) = 1 := by
      have h1 : star (g.1 : ℂ) = (g.1 : ℂ)⁻¹ := (Circle.coe_inv_eq_conj g.1).symm
      rw [star_zpow₀, h1, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero q.1 (Circle.coe_ne_zero g.1))]
    have hexp :
        star (Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 p.2)) *
            Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 q.2) *
            Complex.exp (h1Inner (p.2 + g.2.2) (q.2 + g.2.2)) =
          Complex.exp (h1Inner p.2 q.2) := by
      have hconj :
          star (Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 p.2)) =
            Complex.exp (star (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 p.2)) :=
        (Complex.exp_conj _).symm
      rw [hconj, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
      simp only [star_sub, star_mul, star_neg, hhalf, h1Inner_conj]
      rw [h1Inner_add_left, h1Inner_add_right, h1Inner_add_right]
      ring
    calc
      star (a * (g.1 : ℂ) ^ q.1 *
          Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 p.2)) *
          (b * (g.1 : ℂ) ^ q.1 *
            Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 q.2)) *
          (star (1 : ℂ) * 1 * Complex.exp (h1Inner (p.2 + g.2.2) (q.2 + g.2.2)))
        = star a * b * (star ((g.1 : ℂ) ^ q.1) * (g.1 : ℂ) ^ q.1) *
            (star (Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 p.2)) *
              Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 q.2) *
              Complex.exp (h1Inner (p.2 + g.2.2) (q.2 + g.2.2))) := by
          simp only [star_mul, star_one]
          ring
      _ = star a * b * 1 * Complex.exp (h1Inner p.2 q.2) := by rw [hcirc, hexp]
      _ = star a * b * Complex.exp (h1Inner p.2 q.2) := by ring
  · simp

lemma part2_unitary_left (g : LU1) (x : CohFock) (q : ℤ × (ℕ →₀ ℂ)) (b : ℂ) :
    bargmannForm (basicAction g x) (basicAction g (Finsupp.single q b)) =
      bargmannForm x (Finsupp.single q b) := by
  induction x using Finsupp.induction with
  | zero => simp [bargmannForm_zero_left]
  | single_add p a x _ _ hx =>
    rw [map_add, bargmannForm_add_left, bargmannForm_add_left, hx, part2_unitary_single]

lemma part2_unitary (g : LU1) (x y : CohFock) :
    bargmannForm (basicAction g x) (basicAction g y) = bargmannForm x y := by
  induction y using Finsupp.induction with
  | zero => simp [bargmannForm_zero_right]
  | single_add q b y _ _ hy =>
    rw [map_add, bargmannForm_add_right, bargmannForm_add_right, hy, part2_unitary_left]

lemma part2_cyclic (k : ℤ) (α : ℕ →₀ ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧
      basicAction (1, k, α) (Finsupp.single (0, 0) 1) = c • Finsupp.single (k, α) 1 := by
  refine ⟨Complex.exp (-(1 / 2 : ℂ) * h1Inner α α), Complex.exp_ne_zero _, ?_⟩
  rw [basicAction_single]
  simp [h1Inner_zero_right]

/-! ### Part 3 helpers: Heisenberg algebra and irreducibility of `AlgFock` -/

lemma opJ0_single (k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opJ0 (Finsupp.single k P) = Finsupp.single k ((k : ℂ) • P) := by
  simp [opJ0]

lemma opJNeg_single (n : ℕ) (k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opJNeg n (Finsupp.single k P) = Finsupp.single k (MvPolynomial.X n * P) := by
  simp [opJNeg]

lemma opJPos_single (n : ℕ) (k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opJPos n (Finsupp.single k P) =
      Finsupp.single k (((n + 1 : ℕ) : ℂ) • MvPolynomial.pderiv n P) := by
  simp [opJPos]

lemma opShift_single (w k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opShift w (Finsupp.single k P) = Finsupp.single (k + w) P := by
  simp [opShift]

lemma opJ0_apply (x : AlgFock) (k : ℤ) : (opJ0 x) k = (k : ℂ) • x k := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add k₀ P x _ _ hx =>
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, opJ0_single, hx, smul_add]
    by_cases hk : k₀ = k
    · subst hk; simp
    · simp [hk]

lemma part3_ccr (m n : ℕ) :
    (opJPos m).comp (opJNeg n) - (opJNeg n).comp (opJPos m) =
      (if m = n then ((m + 1 : ℕ) : ℂ) else 0) • LinearMap.id := by
  apply Finsupp.lhom_ext
  intro k P
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    opJNeg_single, opJPos_single]
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
  by_cases hmn : m = n
  · subst hmn
    simp only [Pi.single_eq_same, one_mul, ↓reduceIte]
    rw [smul_add, Algebra.mul_smul_comm, ← Finsupp.single_sub, add_sub_cancel_right,
      ← Finsupp.smul_single]
  · simp only [Pi.single_apply, if_neg (Ne.symm hmn), zero_mul, zero_add, if_neg hmn, zero_smul]
    rw [Algebra.mul_smul_comm, sub_self]

lemma pderiv_comm (m n : ℕ) (P : MvPolynomial ℕ ℂ) :
    MvPolynomial.pderiv m (MvPolynomial.pderiv n P) =
      MvPolynomial.pderiv n (MvPolynomial.pderiv m P) := by
  ext d
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv]
  rw [add_right_comm d (Finsupp.single n 1) (Finsupp.single m 1)]
  by_cases hmn : m = n
  · subst hmn; rfl
  · simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hmn, if_neg (Ne.symm hmn), add_zero]
    ring

lemma part3_pos_comm (m n : ℕ) :
    (opJPos m).comp (opJPos n) = (opJPos n).comp (opJPos m) := by
  apply Finsupp.lhom_ext
  intro k P
  simp only [LinearMap.comp_apply, opJPos_single]
  rw [Derivation.map_smul, Derivation.map_smul, smul_smul, smul_smul, pderiv_comm, mul_comm]

lemma part3_neg_comm (m n : ℕ) :
    (opJNeg m).comp (opJNeg n) = (opJNeg n).comp (opJNeg m) := by
  apply Finsupp.lhom_ext
  intro k P
  simp only [LinearMap.comp_apply, opJNeg_single]
  rw [mul_left_comm]

lemma part3_j0_shift (w : ℤ) :
    opJ0.comp (opShift w) - (opShift w).comp opJ0 = (w : ℂ) • opShift w := by
  apply Finsupp.lhom_ext
  intro k P
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, opShift_single,
    opJ0_single, map_smul]
  rw [← Finsupp.single_sub, Finsupp.smul_single]
  congr 1
  push_cast
  rw [add_smul]
  abel

lemma totalDegree_pderiv_lt (n : ℕ) {P : MvPolynomial ℕ ℂ} (hP : 0 < P.totalDegree) :
    (MvPolynomial.pderiv n P).totalDegree < P.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hP]
  intro d hd
  have hdn : MvPolynomial.coeff d (MvPolynomial.pderiv n P) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_pderiv] at hdn
  have hsupp : d + Finsupp.single n 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro hc
    simp [hc] at hdn
  have hle : (d + Finsupp.single n 1).sum (fun _ e => e) ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree hsupp
  have hsum : (d + Finsupp.single n 1).sum (fun _ e => e) = (d.sum fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp
  omega

lemma exists_single_mem_of_mem {W : Submodule ℂ AlgFock}
    (hJ0 : ∀ x ∈ W, opJ0 x ∈ W) :
    ∀ n : ℕ, ∀ x : AlgFock, x.support.card = n → x ≠ 0 → x ∈ W →
      ∃ (k : ℤ) (P : MvPolynomial ℕ ℂ), P ≠ 0 ∧ Finsupp.single k P ∈ W := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hcard hx hxW
    obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hx
    by_cases huniq : ∀ k₁ ∈ x.support, k₁ = k₀
    · refine ⟨k₀, x k₀, Finsupp.mem_support_iff.mp hk₀, ?_⟩
      have hx_eq : x = Finsupp.single k₀ (x k₀) := by
        refine Finsupp.ext fun k => ?_
        by_cases hk : k = k₀
        · subst hk; simp
        · simp only [Finsupp.single_apply, if_neg (Ne.symm hk)]
          by_contra hne
          exact hk (huniq k (Finsupp.mem_support_iff.mpr hne))
      rwa [← hx_eq]
    · push_neg at huniq
      obtain ⟨k₁, hk₁, hk10⟩ := huniq
      let y : AlgFock := opJ0 x - (k₁ : ℂ) • x
      have hyW : y ∈ W := W.sub_mem (hJ0 x hxW) (W.smul_mem _ hxW)
      have hy_apply : ∀ k, y k = ((k : ℂ) - (k₁ : ℂ)) • x k := fun k => by
        simp only [y, Finsupp.sub_apply, Finsupp.smul_apply, opJ0_apply]
        rw [sub_smul]
      have hy0 : y ≠ 0 := by
        intro hzero
        have hyk0 : y k₀ = 0 := by rw [hzero]; rfl
        rw [hy_apply] at hyk0
        have hsub : ((k₀ : ℂ) - (k₁ : ℂ)) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast hk10.symm)
        rcases smul_eq_zero.mp hyk0 with hc | hxk0
        · exact hsub hc
        · exact Finsupp.mem_support_iff.mp hk₀ hxk0
      have hysupp : y.support ⊆ x.support.erase k₁ := by
        intro k hk
        rw [Finsupp.mem_support_iff, hy_apply] at hk
        rw [Finset.mem_erase, Finsupp.mem_support_iff]
        refine ⟨?_, ?_⟩
        · intro hkk1
          subst hkk1
          simp at hk
        · intro hxk
          simp [hxk] at hk
      have hcard_lt : y.support.card < n := by
        have h1 : y.support.card ≤ (x.support.erase k₁).card := Finset.card_le_card hysupp
        have h2 : (x.support.erase k₁).card = x.support.card - 1 := Finset.card_erase_of_mem hk₁
        have hpos : 0 < x.support.card := Finset.card_pos.mpr ⟨k₁, hk₁⟩
        omega
      exact ih y.support.card hcard_lt y rfl hy0 hyW

lemma single_zero_one_mem {W : Submodule ℂ AlgFock}
    (hPos : ∀ n : ℕ, ∀ x ∈ W, opJPos n x ∈ W) :
    ∀ d : ℕ, ∀ P : MvPolynomial ℕ ℂ, P.totalDegree = d → P ≠ 0 →
      Finsupp.single 0 P ∈ W → Finsupp.single 0 (1 : MvPolynomial ℕ ℂ) ∈ W := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hd hP hPW
    by_cases hdz : d = 0
    · rw [hdz] at hd
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
      have hc0 : P.coeff 0 ≠ 0 := by
        intro hzero
        apply hP
        rw [hC, hzero, map_zero]
      have hsmul : (P.coeff 0)⁻¹ • Finsupp.single (0 : ℤ) P = Finsupp.single 0 1 := by
        rw [Finsupp.smul_single]
        congr 1
        calc (P.coeff 0)⁻¹ • P
            = (P.coeff 0)⁻¹ • MvPolynomial.C (P.coeff 0) := by nth_rw 2 [hC]
          _ = (P.coeff 0)⁻¹ • (P.coeff 0 • 1) := by rw [MvPolynomial.C_eq_smul_one]
          _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [← hsmul]
      exact W.smul_mem _ hPW
    · have hpos : 0 < P.totalDegree := by omega
      have hex : ∃ m ∈ P.support, m ≠ 0 := by
        by_contra hall
        push_neg at hall
        have htz : P.totalDegree = 0 := by
          rw [MvPolynomial.totalDegree]
          refine Finset.sup_eq_zero.mpr fun m hm => ?_
          simp [hall m hm]
        omega
      obtain ⟨m, hm_supp, hm_ne⟩ := hex
      have hexn : ∃ n : ℕ, m n ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hm_ne (Finsupp.ext hall)
      obtain ⟨n, hn⟩ := hexn
      let m' : ℕ →₀ ℕ := m - Finsupp.single n 1
      have hm_eq : m' + Finsupp.single n 1 = m := by
        ext i
        by_cases hi : i = n
        · subst hi
          simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [m', hi]
      have hp_ne : MvPolynomial.pderiv n P ≠ 0 := by
        intro hzero
        have hc : MvPolynomial.coeff m' (MvPolynomial.pderiv n P) = 0 := by rw [hzero]; rfl
        rw [MvPolynomial.coeff_pderiv, hm_eq] at hc
        have hmP : MvPolynomial.coeff m P ≠ 0 := MvPolynomial.mem_support_iff.mp hm_supp
        have hcast : ((m' n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m' n))
        exact mul_ne_zero hmP hcast hc
      have hpW : Finsupp.single 0 (MvPolynomial.pderiv n P) ∈ W := by
        have hstep := hPos n (Finsupp.single 0 P) hPW
        rw [opJPos_single] at hstep
        have hcast : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
        have heq : (((n + 1 : ℕ) : ℂ)⁻¹) • Finsupp.single (0 : ℤ) (((n + 1 : ℕ) : ℂ) • MvPolynomial.pderiv n P) =
            Finsupp.single 0 (MvPolynomial.pderiv n P) := by
          rw [Finsupp.smul_single, smul_smul, inv_mul_cancel₀ hcast, one_smul]
        rw [← heq]
        exact W.smul_mem _ hstep
      have hlt : (MvPolynomial.pderiv n P).totalDegree < d := by
        rw [← hd]
        exact totalDegree_pderiv_lt n hpos
      exact ih (MvPolynomial.pderiv n P).totalDegree hlt (MvPolynomial.pderiv n P) rfl hp_ne hpW

lemma part3_irred (W : Submodule ℂ AlgFock)
    (hne : W ≠ ⊥)
    (hJ0 : ∀ x ∈ W, opJ0 x ∈ W)
    (hNeg : ∀ n : ℕ, ∀ x ∈ W, opJNeg n x ∈ W)
    (hPos : ∀ n : ℕ, ∀ x ∈ W, opJPos n x ∈ W)
    (hShift : ∀ w : ℤ, ∀ x ∈ W, opShift w x ∈ W) :
    W = ⊤ := by
  have hbot : ∃ x ∈ W, x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => by rw [hx]; exact W.zero_mem⟩
  obtain ⟨x, hxW, hx0⟩ := hbot
  obtain ⟨k₀, P₀, hP₀, hkP⟩ := exists_single_mem_of_mem hJ0 x.support.card x rfl hx0 hxW
  have h0P : Finsupp.single 0 P₀ ∈ W := by
    have hs := hShift (-k₀) (Finsupp.single k₀ P₀) hkP
    rw [opShift_single, add_neg_cancel] at hs
    exact hs
  have h01 : Finsupp.single (0 : ℤ) (1 : MvPolynomial ℕ ℂ) ∈ W :=
    single_zero_one_mem hPos P₀.totalDegree P₀ rfl hP₀ h0P
  have hmon : ∀ m : ℕ →₀ ℕ, Finsupp.single (0 : ℤ) (MvPolynomial.monomial m (1 : ℂ)) ∈ W := by
    intro m
    induction m using Finsupp.induction with
    | zero => simpa using h01
    | single_add n c m hmn hc hmW =>
      clear h0P hkP hP₀
      induction c with
      | zero => contradiction
      | succ c ihc =>
        have hstep : Finsupp.single (0 : ℤ) (MvPolynomial.X n * MvPolynomial.monomial (Finsupp.single n c + m) 1) ∈ W := by
          have := hNeg n (Finsupp.single 0 (MvPolynomial.monomial (Finsupp.single n c + m) 1))
          rw [opJNeg_single] at this
          apply this
          by_cases hc0 : c = 0
          · subst hc0; simpa using hmW
          · exact ihc hc0
        have heq : MvPolynomial.X n * MvPolynomial.monomial (Finsupp.single n c + m) (1 : ℂ) =
            MvPolynomial.monomial (Finsupp.single n (c + 1) + m) 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          congr 1
          rw [Finsupp.single_add]
          abel
        rwa [heq] at hstep
  have hpoly : ∀ P : MvPolynomial ℕ ℂ, Finsupp.single (0 : ℤ) P ∈ W := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | add p q hp hq =>
      rw [Finsupp.single_add]
      exact W.add_mem hp hq
    | monomial m a =>
      have hsm : a • Finsupp.single (0 : ℤ) (MvPolynomial.monomial m (1 : ℂ)) =
          Finsupp.single (0 : ℤ) (MvPolynomial.monomial m a) := by
        rw [Finsupp.smul_single, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [← hsm]
      exact W.smul_mem a (hmon m)
  have hsingle : ∀ (k : ℤ) (P : MvPolynomial ℕ ℂ), Finsupp.single k P ∈ W := by
    intro k P
    have hs := hShift k (Finsupp.single 0 P) (hpoly P)
    rwa [opShift_single, zero_add] at hs
  rw [eq_top_iff]
  intro y _
  rw [← Finsupp.sum_single y]
  exact Submodule.sum_mem W fun k _ => hsingle k (y k)

/-! ### Part 4 helpers: Boson–Fermion correspondence via Maya diagrams -/

def triInt (x : ℤ) : ℤ := x * (x - 1) / 2

lemma triInt_succ (x : ℤ) : triInt (x + 1) - triInt x = x := by
  unfold triInt
  have h1 : (x + 1) * ((x + 1) - 1) = x * (x - 1) + 2 * x := by ring
  have h2 : (x * (x - 1) + 2 * x) / 2 = x * (x - 1) / 2 + x := by omega
  rw [h1, h2]
  ring

lemma sum_Ico_int (a b : ℤ) (hab : a ≤ b) :
    (∑ z ∈ Finset.Ico a b, z) = triInt b - triInt a := by
  have h := Int.le.dest hab
  obtain ⟨n, hn⟩ := h
  subst hn
  clear hab
  induction n with
  | zero => simp
  | succ n ihn =>
    have h1 : a + ↑(n + 1) = (a + ↑n) + 1 := by push_cast; ring
    have hIco : Finset.Ico a (a + ↑(n + 1)) = insert (a + ↑n) (Finset.Ico a (a + ↑n)) := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp), ihn, h1]
    have hs := triInt_succ (a + ↑n)
    linarith

def seqOfBoson (k : ℤ) (μ : ℕ →₀ ℕ) (i : ℕ) : ℤ :=
  k - 1 - (i : ℤ) + (μ.sum fun n m => if i ≤ n then (m : ℤ) else 0)

lemma seqOfBoson_step (k : ℤ) (μ : ℕ →₀ ℕ) (i : ℕ) :
    seqOfBoson k μ i - seqOfBoson k μ (i + 1) = 1 + (μ i : ℤ) := by
  unfold seqOfBoson
  have hsum :
      (μ.sum fun n m => if i ≤ n then (m : ℤ) else 0) -
          (μ.sum fun n m => if i + 1 ≤ n then (m : ℤ) else 0) =
        (μ i : ℤ) := by
    let S := μ.support ∪ {i}
    have hs1 : (μ.sum fun n m => if i ≤ n then (m : ℤ) else 0) =
        ∑ n ∈ S, if i ≤ n then (μ n : ℤ) else 0 := by
      rw [Finsupp.sum]
      dsimp only [S]
      apply Finset.sum_subset Finset.subset_union_left
      intro n _ hn
      simp [Finsupp.notMem_support_iff.mp hn]
    have hs2 : (μ.sum fun n m => if i + 1 ≤ n then (m : ℤ) else 0) =
        ∑ n ∈ S, if i + 1 ≤ n then (μ n : ℤ) else 0 := by
      rw [Finsupp.sum]
      dsimp only [S]
      apply Finset.sum_subset Finset.subset_union_left
      intro n _ hn
      simp [Finsupp.notMem_support_iff.mp hn]
    rw [hs1, hs2, ← Finset.sum_sub_distrib]
    have hiS : i ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self i)
    rw [← Finset.add_sum_erase S _ hiS]
    have h0 : (∑ n ∈ S.erase i, ((if i ≤ n then (μ n : ℤ) else 0) -
        if i + 1 ≤ n then (μ n : ℤ) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hne : n ≠ i := (Finset.mem_erase.mp hn).1
      split_ifs with h1 h2
      · ring
      · omega
      · omega
      · ring
    rw [h0, add_zero]
    simp
  have hcast : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
  rw [hcast]
  linarith

lemma seqOfBoson_strictAnti (k : ℤ) (μ : ℕ →₀ ℕ) : StrictAnti (seqOfBoson k μ) := by
  apply strictAnti_nat_of_succ_lt
  intro i
  have h := seqOfBoson_step k μ i
  omega

lemma seqOfBoson_tail (k : ℤ) (μ : ℕ →₀ ℕ) {i : ℕ} (hi : ∀ n ∈ μ.support, n < i) :
    seqOfBoson k μ i = k - 1 - (i : ℤ) := by
  unfold seqOfBoson
  have h0 : (μ.sum fun n m => if i ≤ n then (m : ℤ) else 0) = 0 := by
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro n hn
    have hlt := hi n hn
    rw [if_neg (by omega)]
  rw [h0, add_zero]

lemma strictAnti_eq_of_range_eq {s₁ s₂ : ℕ → ℤ}
    (h1 : StrictAnti s₁) (h2 : StrictAnti s₂) (hr : Set.range s₁ = Set.range s₂) :
    s₁ = s₂ := by
  funext i
  by_contra hne
  have hex : ∃ j, s₁ j ≠ s₂ j := ⟨i, hne⟩
  classical
  let m := Nat.find hex
  have hm : s₁ m ≠ s₂ m := Nat.find_spec hex
  have hlt : ∀ j < m, s₁ j = s₂ j := fun j hj => not_not.mp (Nat.find_min hex hj)
  rcases lt_or_gt_of_ne hm with hltm | hgtm
  · have hmem : s₂ m ∈ Set.range s₁ := by rw [hr]; exact ⟨m, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    have hjm : j < m := by
      by_contra hmj
      have hmle : m ≤ j := le_of_not_gt hmj
      have hsle : s₁ j ≤ s₁ m := h1.antitone hmle
      rw [hj] at hsle
      omega
    have heq : s₂ j = s₂ m := by rw [← hlt j hjm, hj]
    exact (Nat.ne_of_lt hjm) (h2.injective heq)
  · have hmem : s₁ m ∈ Set.range s₂ := by rw [← hr]; exact ⟨m, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    have hjm : j < m := by
      by_contra hmj
      have hmle : m ≤ j := le_of_not_gt hmj
      have hsle : s₂ j ≤ s₂ m := h2.antitone hmle
      rw [hj] at hsle
      omega
    have heq : s₁ j = s₁ m := by rw [hlt j hjm, hj]
    exact (Nat.ne_of_lt hjm) (h1.injective heq)

def occSet (p : Finset ℕ × Finset ℕ) (z : ℤ) : Prop :=
  (0 ≤ z ∧ z.toNat ∈ p.1) ∨ (z < 0 ∧ (-z - 1).toNat ∉ p.2)

def occBool (p : Finset ℕ × Finset ℕ) (z : ℤ) : Bool :=
  if 0 ≤ z then decide (z.toNat ∈ p.1) else decide ((-z - 1).toNat ∉ p.2)

lemma occBool_eq_true (p : Finset ℕ × Finset ℕ) (z : ℤ) :
    occBool p z = true ↔ occSet p z := by
  unfold occBool occSet
  split_ifs with hz
  · simp only [decide_eq_true_eq]
    exact ⟨fun h => Or.inl ⟨hz, h⟩, by rintro (⟨_, h⟩ | ⟨hneg, _⟩); exact h; omega⟩
  · simp only [decide_eq_true_eq]
    exact ⟨fun h => Or.inr ⟨by omega, h⟩, by rintro (⟨hnn, _⟩ | ⟨_, h⟩); omega; exact h⟩

lemma occSet_iff_nonneg (p : Finset ℕ × Finset ℕ) (a : ℕ) :
    occSet p (a : ℤ) ↔ a ∈ p.1 := by
  unfold occSet
  constructor
  · rintro (⟨_, ha⟩ | ⟨hneg, _⟩)
    · simpa using ha
    · omega
  · intro ha
    left
    exact ⟨Int.natCast_nonneg a, by simpa using ha⟩

lemma occSet_iff_neg (p : Finset ℕ × Finset ℕ) (b : ℕ) :
    occSet p (-(b + 1 : ℤ)) ↔ b ∉ p.2 := by
  unfold occSet
  constructor
  · rintro (⟨hnn, _⟩ | ⟨_, hb⟩)
    · omega
    · simpa using hb
  · intro hb
    right
    refine ⟨by omega, ?_⟩
    simpa using hb

def bosonBound (k : ℤ) (μ : ℕ →₀ ℕ) : ℕ :=
  (μ.support.sup id + 1) + k.natAbs + 1

lemma bosonBound_spec (k : ℤ) (μ : ℕ →₀ ℕ) :
    (∀ n ∈ μ.support, n < bosonBound k μ) ∧
      k - 1 - (bosonBound k μ : ℤ) < 0 ∧
      0 ≤ (bosonBound k μ : ℤ) - k := by
  unfold bosonBound
  refine ⟨fun n hn => ?_, ?_, ?_⟩
  · have hle : n ≤ μ.support.sup id := Finset.le_sup (f := id) hn
    omega
  · omega
  · omega

noncomputable def fermionOfBoson (k : ℤ) (μ : ℕ →₀ ℕ) : Finset ℕ × Finset ℕ :=
  let M : ℕ := bosonBound k μ
  let img : Finset ℤ := (Finset.range M).image (seqOfBoson k μ)
  let p1 : Finset ℕ := (img.filter (0 ≤ ·)).image Int.toNat
  let p2 : Finset ℕ :=
    Finset.filter (fun b : ℕ => -((b : ℤ) + 1) ∉ img) (Finset.range ((M : ℤ) - k).toNat)
  (p1, p2)

lemma fermionOfBoson_mem_iff (k : ℤ) (μ : ℕ →₀ ℕ) :
    ∀ z : ℤ, occSet (fermionOfBoson k μ) z ↔ z ∈ Set.range (seqOfBoson k μ) := by
  let M := bosonBound k μ
  have hspec := bosonBound_spec k μ
  have hMsup : ∀ n ∈ μ.support, n < M := hspec.1
  have hMneg : k - 1 - (M : ℤ) < 0 := hspec.2.1
  have hMk : 0 ≤ (M : ℤ) - k := hspec.2.2
  let img := (Finset.range M).image (seqOfBoson k μ)
  have hsM : seqOfBoson k μ M = k - 1 - (M : ℤ) := seqOfBoson_tail k μ hMsup
  intro z
  rcases le_or_gt 0 z with hz0 | hz0
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
    rw [occSet_iff_nonneg]
    simp only [fermionOfBoson, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Set.mem_range]
    constructor
    · rintro ⟨w, ⟨⟨⟨i, _, rfl⟩, _⟩, hwa⟩⟩
      refine ⟨i, ?_⟩
      omega
    · rintro ⟨i, hi⟩
      have hiM : i < M := by
        by_contra hMi
        have hle : seqOfBoson k μ i ≤ seqOfBoson k μ M :=
          (seqOfBoson_strictAnti k μ).antitone (le_of_not_gt hMi)
        rw [hi, hsM] at hle
        omega
      refine ⟨(a : ℤ), ⟨⟨⟨i, hiM, hi⟩, hz0⟩, Int.toNat_natCast a⟩⟩
  · have hbz : ∃ b : ℕ, z = -(b + 1 : ℤ) := ⟨(-z - 1).toNat, by omega⟩
    obtain ⟨b, rfl⟩ := hbz
    rw [occSet_iff_neg]
    simp only [fermionOfBoson, Finset.mem_filter, Finset.mem_range, not_and, not_not,
      Set.mem_range]
    constructor
    · intro hb
      by_cases hbB : b < ((M : ℤ) - k).toNat
      · obtain ⟨i, _, hsi⟩ := Finset.mem_image.mp (hb hbB)
        exact ⟨i, hsi⟩
      · let i : ℕ := (k - 1 - -(b + 1 : ℤ)).toNat
        have hiM : M ≤ i := by omega
        have hi_eq : seqOfBoson k μ i = -(b + 1 : ℤ) := by
          rw [seqOfBoson_tail k μ (fun n hn => lt_of_lt_of_le (hMsup n hn) hiM)]
          omega
        exact ⟨i, hi_eq⟩
    · rintro ⟨i, hi⟩ _
      have hiM : i < M := by
        by_contra hMi
        have hle : seqOfBoson k μ i ≤ seqOfBoson k μ M :=
          (seqOfBoson_strictAnti k μ).antitone (le_of_not_gt hMi)
        rw [hi, hsM] at hle
        omega
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hiM, hi⟩

lemma fermionOfBoson_charge_and_energy (k : ℤ) (μ : ℕ →₀ ℕ) :
    ((fermionOfBoson k μ).1.card : ℤ) - ((fermionOfBoson k μ).2.card : ℤ) = k ∧
      ((∑ a ∈ (fermionOfBoson k μ).1, a : ℕ) : ℤ) +
          ((∑ b ∈ (fermionOfBoson k μ).2, (b + 1) : ℕ) : ℤ) =
        ((μ.sum fun n m => (n + 1) * m : ℕ) : ℤ) + k * (k - 1) / 2 := by
  let M := bosonBound k μ
  have hspec := bosonBound_spec k μ
  have hMsup : ∀ n ∈ μ.support, n < M := hspec.1
  have hMneg : k - 1 - (M : ℤ) < 0 := hspec.2.1
  have hMk : 0 ≤ (M : ℤ) - k := hspec.2.2
  let img := (Finset.range M).image (seqOfBoson k μ)
  have hsM : seqOfBoson k μ M = k - 1 - (M : ℤ) := seqOfBoson_tail k μ hMsup
  have himg_gt : ∀ z ∈ img, k - (M : ℤ) ≤ z := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    rw [Finset.mem_range] at hi
    have hlt := (seqOfBoson_strictAnti k μ) hi
    rw [hsM] at hlt
    omega
  let imgNonneg := img.filter (0 ≤ ·)
  let imgNeg := img.filter (· < 0)
  have hdisj : Disjoint imgNonneg imgNeg := by
    rw [Finset.disjoint_filter]
    intro z _ h1 h2
    omega
  have hunion : imgNonneg ∪ imgNeg = img := by
    ext z
    simp only [imgNonneg, imgNeg, Finset.mem_union, Finset.mem_filter]
    have hz : 0 ≤ z ∨ z < 0 := le_or_gt 0 z
    tauto
  have hcard_img : img.card = M := by
    rw [Finset.card_image_of_injective _ (seqOfBoson_strictAnti k μ).injective, Finset.card_range]
  have hp1_eq : (fermionOfBoson k μ).1 = imgNonneg.image Int.toNat := rfl
  have hcard_p1 : (fermionOfBoson k μ).1.card = imgNonneg.card := by
    rw [hp1_eq, Finset.card_image_of_injOn]
    intro x hx y hy hxy
    simp only [imgNonneg, Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    omega
  have hsum_p1 : (∑ a ∈ (fermionOfBoson k μ).1, (a : ℤ)) = ∑ z ∈ imgNonneg, z := by
    rw [hp1_eq, Finset.sum_image]
    · refine Finset.sum_congr rfl fun z hz => ?_
      simp only [imgNonneg, Finset.mem_filter] at hz
      omega
    · intro x hx y hy hxy
      simp only [imgNonneg, Finset.coe_filter, Set.mem_setOf_eq] at hx hy
      omega
  let negRange := Finset.Ico (k - (M : ℤ)) 0
  have himgNeg_sub : imgNeg ⊆ negRange := by
    intro z hz
    simp only [imgNeg, Finset.mem_filter] at hz
    rw [Finset.mem_Ico]
    exact ⟨himg_gt z hz.1, hz.2⟩
  have hp2_bij : (fermionOfBoson k μ).2.image (fun b : ℕ => -(b + 1 : ℤ)) = negRange \ imgNeg := by
    ext z
    simp only [fermionOfBoson, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Finset.mem_sdiff, negRange, Finset.mem_Ico]
    constructor
    · rintro ⟨b, ⟨_, hbimg⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro hmem
      obtain ⟨a, ha, hsa⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hmem).1
      exact hbimg ⟨a, Finset.mem_range.mp ha, hsa⟩
    · rintro ⟨⟨hz1, hz2⟩, hznot⟩
      refine ⟨(-z - 1).toNat, ⟨by omega, ?_⟩, by omega⟩
      intro hmem
      obtain ⟨i, hi, hsi⟩ := hmem
      apply hznot
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by omega⟩, hz2⟩
  have hp2_inj : Set.InjOn (fun b : ℕ => -(b + 1 : ℤ)) (fermionOfBoson k μ).2 := by
    intro x _ y _ hxy
    exact Nat.cast_injective (by linarith : (x : ℤ) = (y : ℤ))
  have hcard_p2 : (fermionOfBoson k μ).2.card = negRange.card - imgNeg.card := by
    rw [← Finset.card_image_of_injOn hp2_inj, hp2_bij, Finset.card_sdiff_of_subset himgNeg_sub]
  have hcard_negRange : (negRange.card : ℤ) = (M : ℤ) - k := by
    simp only [negRange, Int.card_Ico]
    omega
  have hcharge : ((fermionOfBoson k μ).1.card : ℤ) - ((fermionOfBoson k μ).2.card : ℤ) = k := by
    have h1 : imgNonneg.card + imgNeg.card = M := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_img]
    have hle : imgNeg.card ≤ negRange.card := Finset.card_le_card himgNeg_sub
    omega
  have hsum_neg : (∑ z ∈ imgNeg, z) =
      (∑ z ∈ negRange, z) + ∑ b ∈ (fermionOfBoson k μ).2, ((b + 1 : ℕ) : ℤ) := by
    have h1 : (∑ b ∈ (fermionOfBoson k μ).2, ((b + 1 : ℕ) : ℤ)) =
        - ∑ z ∈ (fermionOfBoson k μ).2.image (fun b : ℕ => -(b + 1 : ℤ)), z := by
      rw [Finset.sum_image hp2_inj, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => by push_cast; ring
    rw [h1, hp2_bij, Finset.sum_sdiff_eq_sub himgNeg_sub]
    ring
  have hsum_img_fermion : (∑ z ∈ img, z) =
      ((∑ a ∈ (fermionOfBoson k μ).1, (a : ℤ)) +
        ∑ b ∈ (fermionOfBoson k μ).2, ((b + 1 : ℕ) : ℤ)) + ∑ z ∈ negRange, z := by
    rw [← hunion, Finset.sum_union hdisj, hsum_p1, hsum_neg]
    ring
  have hsum_negRange : (∑ z ∈ negRange, z) = triInt 0 - triInt (k - (M : ℤ)) :=
    sum_Ico_int (k - (M : ℤ)) 0 (by omega)
  have hsum_img_boson : (∑ z ∈ img, z) =
      (triInt k - triInt (k - (M : ℤ))) + ((μ.sum fun n m => (n + 1) * m : ℕ) : ℤ) := by
    rw [Finset.sum_image (fun x _ y _ hxy => (seqOfBoson_strictAnti k μ).injective hxy)]
    simp only [seqOfBoson]
    rw [Finset.sum_add_distrib]
    have htri : (∑ i ∈ Finset.range M, (k - 1 - (i : ℤ))) = triInt k - triInt (k - (M : ℤ)) := by
      have hbij : (Finset.range M).image (fun i : ℕ => k - 1 - (i : ℤ)) = Finset.Ico (k - (M : ℤ)) k := by
        ext z
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨i, hi, rfl⟩; omega
        · intro ⟨h1, h2⟩
          refine ⟨(k - 1 - z).toNat, by omega, by omega⟩
      have hinj : Set.InjOn (fun i : ℕ => k - 1 - (i : ℤ)) (Finset.range M) := by
        intro x _ y _ hxy
        exact Nat.cast_injective (by linarith : (x : ℤ) = (y : ℤ))
      have hsum_bij : (∑ x ∈ Finset.Ico (k - (M : ℤ)) k, x) =
          ∑ i ∈ Finset.range M, (k - 1 - (i : ℤ)) := by
        rw [← hbij, Finset.sum_image hinj]
      rw [← hsum_bij, sum_Ico_int (k - (M : ℤ)) k (by omega)]
    have hbos : (∑ i ∈ Finset.range M, (μ.sum fun n m => if i ≤ n then (m : ℤ) else 0)) =
        ((μ.sum fun n m => (n + 1) * m : ℕ) : ℤ) := by
      simp_rw [Finsupp.sum]
      rw [Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnM : n < M := hMsup n hn
      have hfilt : (Finset.range M).filter (· ≤ n) = Finset.range (n + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [← Finset.sum_filter (p := fun i => i ≤ n), hfilt, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [htri, hbos]
  have htri0 : triInt 0 = 0 := by simp [triInt]
  have htrik : triInt k = k * (k - 1) / 2 := rfl
  refine ⟨hcharge, ?_⟩
  rw [Nat.cast_sum, Nat.cast_sum]
  linarith

def fermionBound (k : ℤ) (p : Finset ℕ × Finset ℕ) : ℕ :=
  (p.1.sup id + 1) + (p.2.sup id + 1) + k.natAbs + 1

noncomputable def fermionFinset (k : ℤ) (p : Finset ℕ × Finset ℕ) : Finset ℤ :=
  let M₀ := fermionBound k p
  (Finset.Ico (-(M₀ : ℤ)) (M₀ : ℤ)).filter (fun z => occBool p z = true)

lemma fermionFinset_card (k : ℤ) (p : Finset ℕ × Finset ℕ)
    (hp : (p.1.card : ℤ) - (p.2.card : ℤ) = k) :
    ((fermionFinset k p).card : ℤ) = (fermionBound k p : ℤ) + k := by
  let M₀ := fermionBound k p
  let Fnonneg := (fermionFinset k p).filter (0 ≤ ·)
  let Fneg := (fermionFinset k p).filter (· < 0)
  have hdisj : Disjoint Fnonneg Fneg := by
    rw [Finset.disjoint_filter]
    intro z _ h1 h2
    omega
  have hunion : Fnonneg ∪ Fneg = fermionFinset k p := by
    ext z
    simp only [Fnonneg, Fneg, Finset.mem_union, Finset.mem_filter]
    have hz : 0 ≤ z ∨ z < 0 := le_or_gt 0 z
    tauto
  have hFnonneg : p.1.image (Nat.cast : ℕ → ℤ) = Fnonneg := by
    ext z
    simp only [Fnonneg, fermionFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico,
      occBool_eq_true]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have haM : a < M₀ := by
        have hle := Finset.le_sup (f := id) ha
        dsimp only [id] at hle
        unfold M₀ fermionBound
        omega
      refine ⟨⟨⟨by omega, by omega⟩, (occSet_iff_nonneg p a).mpr ha⟩, by omega⟩
    · rintro ⟨⟨⟨_, _⟩, hocc⟩, hz0⟩
      obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
      exact ⟨a, (occSet_iff_nonneg p a).mp hocc, rfl⟩
  have hcard1 : Fnonneg.card = p.1.card := by
    rw [← hFnonneg, Finset.card_image_of_injective _ Nat.cast_injective]
  let negIco := Finset.Ico (-(M₀ : ℤ)) 0
  have hFneg_sub : Fneg ⊆ negIco := by
    intro z hz
    simp only [Fneg, fermionFinset, Finset.mem_filter, Finset.mem_Ico] at hz
    exact Finset.mem_Ico.mpr ⟨hz.1.1.1, hz.2⟩
  have hp2_bij : p.2.image (fun b : ℕ => -(b + 1 : ℤ)) = negIco \ Fneg := by
    ext z
    simp only [Fneg, fermionFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_sdiff, negIco, occBool_eq_true]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hbM : b < M₀ := by
        have hle := Finset.le_sup (f := id) hb
        dsimp only [id] at hle
        unfold M₀ fermionBound
        omega
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rintro ⟨⟨_, hocc⟩, _⟩
      exact (occSet_iff_neg p b).mp hocc hb
    · rintro ⟨⟨hz1, hz2⟩, hnot⟩
      refine ⟨(-z - 1).toNat, ?_, by omega⟩
      by_contra hnb
      apply hnot
      refine ⟨⟨⟨hz1, by omega⟩, ?_⟩, hz2⟩
      rw [show z = -((-z - 1).toNat + 1 : ℤ) by omega]
      exact (occSet_iff_neg p (-z - 1).toNat).mpr hnb
  have hp2_inj : Set.InjOn (fun b : ℕ => -(b + 1 : ℤ)) p.2 := by
    intro x _ y _ hxy
    exact Nat.cast_injective (by linarith : (x : ℤ) = (y : ℤ))
  have hcard2 : p.2.card = negIco.card - Fneg.card := by
    rw [← Finset.card_image_of_injOn hp2_inj, hp2_bij, Finset.card_sdiff_of_subset hFneg_sub]
  have hcard_negIco : (negIco.card : ℤ) = (M₀ : ℤ) := by
    simp only [negIco, Int.card_Ico]
    omega
  have hle : Fneg.card ≤ negIco.card := Finset.card_le_card hFneg_sub
  have hsum : Fnonneg.card + Fneg.card = (fermionFinset k p).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  dsimp only [M₀] at hcard_negIco
  omega

noncomputable def seqOfFermion (k : ℤ) (p : Finset ℕ × Finset ℕ) (i : ℕ) : ℤ :=
  if h : i < (fermionFinset k p).card then
    ((fermionFinset k p).sort (· ≥ ·))[i]'(by rw [Finset.length_sort]; exact h)
  else
    k - 1 - (i : ℤ)

lemma seqOfFermion_strictAnti (k : ℤ) (p : Finset ℕ × Finset ℕ)
    (hp : (p.1.card : ℤ) - (p.2.card : ℤ) = k) :
    StrictAnti (seqOfFermion k p) := by
  apply strictAnti_nat_of_succ_lt
  intro i
  have hlen : ((fermionFinset k p).sort (· ≥ ·)).length = (fermionFinset k p).card :=
    Finset.length_sort (· ≥ ·)
  have hcard : ((fermionFinset k p).card : ℤ) = (fermionBound k p : ℤ) + k :=
    fermionFinset_card k p hp
  by_cases hi1 : i + 1 < (fermionFinset k p).card
  · have hi : i < (fermionFinset k p).card := Nat.lt_of_succ_lt hi1
    simp only [seqOfFermion, dif_pos hi, dif_pos hi1]
    have hsorted : ((fermionFinset k p).sort (· ≥ ·)).SortedGT :=
      Finset.sortedGT_sort (fermionFinset k p)
    have hpw : ((fermionFinset k p).sort (· ≥ ·)).Pairwise (· > ·) := hsorted.pairwise
    exact (List.pairwise_iff_getElem.mp hpw) i (i + 1) (by omega) (by omega) (Nat.lt_succ_self i)
  · by_cases hi : i < (fermionFinset k p).card
    · simp only [seqOfFermion, dif_pos hi, dif_neg hi1]
      have hmem : ((fermionFinset k p).sort (· ≥ ·))[i]'(by rw [hlen]; exact hi) ∈
          fermionFinset k p :=
        (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
      have hge : -(fermionBound k p : ℤ) ≤
          ((fermionFinset k p).sort (· ≥ ·))[i]'(by rw [hlen]; exact hi) := by
        simp only [fermionFinset, Finset.mem_filter, Finset.mem_Ico] at hmem
        exact hmem.1.1
      have hieq : (i + 1 : ℤ) = ((fermionFinset k p).card : ℤ) := by
        exact_mod_cast (by omega : i + 1 = (fermionFinset k p).card)
      have hcalc : k - 1 - ((i + 1 : ℕ) : ℤ) = -(fermionBound k p : ℤ) - 1 := by
        push_cast
        linarith
      rw [hcalc]
      omega
    · simp only [seqOfFermion, dif_neg hi, dif_neg hi1]
      omega

lemma seqOfFermion_range (k : ℤ) (p : Finset ℕ × Finset ℕ)
    (hp : (p.1.card : ℤ) - (p.2.card : ℤ) = k) :
    Set.range (seqOfFermion k p) = {z : ℤ | occSet p z} := by
  have hlen : ((fermionFinset k p).sort (· ≥ ·)).length = (fermionFinset k p).card :=
    Finset.length_sort (· ≥ ·)
  have hcard : ((fermionFinset k p).card : ℤ) = (fermionBound k p : ℤ) + k :=
    fermionFinset_card k p hp
  ext z
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i < (fermionFinset k p).card
    · simp only [seqOfFermion, dif_pos hi]
      have hmem : ((fermionFinset k p).sort (· ≥ ·))[i]'(by rw [hlen]; exact hi) ∈
          fermionFinset k p :=
        (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
      simp only [fermionFinset, Finset.mem_filter, occBool_eq_true] at hmem
      exact hmem.2
    · simp only [seqOfFermion, dif_neg hi]
      have hlt : k - 1 - (i : ℤ) < -(fermionBound k p : ℤ) := by omega
      right
      refine ⟨by unfold fermionBound at hlt; omega, ?_⟩
      intro hmem
      have hle : id ((-(k - 1 - (i : ℤ)) - 1).toNat) ≤ p.1.sup id + p.2.sup id := by
        have h1 : (-(k - 1 - (i : ℤ)) - 1).toNat ≤ p.2.sup id := Finset.le_sup (f := id) hmem
        dsimp only [id] at h1 ⊢
        omega
      dsimp only [id] at hle
      unfold fermionBound at hlt
      omega
  · intro hocc
    by_cases hz : z ∈ fermionFinset k p
    · have hzL : z ∈ (fermionFinset k p).sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hz
      obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hzL
      refine ⟨i, ?_⟩
      have hiF : i < (fermionFinset k p).card := by rwa [← hlen]
      simp only [seqOfFermion, dif_pos hiF]
      exact hzi
    · have hz_neg : z < -(fermionBound k p : ℤ) := by
        by_contra hge
        have hge' : -(fermionBound k p : ℤ) ≤ z := le_of_not_gt hge
        have hltM : z < (fermionBound k p : ℤ) := by
          rcases hocc with ⟨hz0, ha⟩ | ⟨hz0, _⟩
          · have hle := Finset.le_sup (f := id) ha
            dsimp only [id] at hle
            unfold fermionBound
            omega
          · unfold fermionBound
            omega
        apply hz
        simp only [fermionFinset, Finset.mem_filter, Finset.mem_Ico, occBool_eq_true]
        exact ⟨⟨hge', hltM⟩, hocc⟩
      let i : ℕ := (k - 1 - z).toNat
      have hiF : ¬ i < (fermionFinset k p).card := by
        dsimp only [i]
        unfold fermionBound at hz_neg hcard
        omega
      refine ⟨i, ?_⟩
      simp only [seqOfFermion, dif_neg hiF]
      dsimp only [i]
      omega

noncomputable def bosonOfFermion (k : ℤ) (p : Finset ℕ × Finset ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range (fermionFinset k p).card)
    (fun i => (seqOfFermion k p i - seqOfFermion k p (i + 1) - 1).toNat)
    (fun i hi => by
      rw [Finset.mem_range]
      by_contra hge
      have h1 : ¬ i < (fermionFinset k p).card := hge
      have h2 : ¬ i + 1 < (fermionFinset k p).card := by omega
      simp only [seqOfFermion, dif_neg h1, dif_neg h2] at hi
      have h0 : (k - 1 - (i : ℤ) - (k - 1 - ((i + 1 : ℕ) : ℤ)) - 1).toNat = 0 := by
        have : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
        rw [this]
        norm_num
      exact hi h0)

lemma bosonOfFermion_apply (k : ℤ) (p : Finset ℕ × Finset ℕ) (i : ℕ) :
    bosonOfFermion k p i = (seqOfFermion k p i - seqOfFermion k p (i + 1) - 1).toNat :=
  rfl

lemma bosonOfFermion_left_inv (k : ℤ) (μ : ℕ →₀ ℕ) :
    bosonOfFermion k (fermionOfBoson k μ) = μ := by
  have hp := (fermionOfBoson_charge_and_energy k μ).1
  have hr : Set.range (seqOfFermion k (fermionOfBoson k μ)) = Set.range (seqOfBoson k μ) := by
    rw [seqOfFermion_range k (fermionOfBoson k μ) hp]
    ext z
    exact fermionOfBoson_mem_iff k μ z
  have hseq : seqOfFermion k (fermionOfBoson k μ) = seqOfBoson k μ :=
    strictAnti_eq_of_range_eq (seqOfFermion_strictAnti k _ hp) (seqOfBoson_strictAnti k μ) hr
  ext i
  rw [bosonOfFermion_apply, hseq, seqOfBoson_step]
  omega

lemma fermionOfBoson_right_inv (k : ℤ) (p : Finset ℕ × Finset ℕ)
    (hp : (p.1.card : ℤ) - (p.2.card : ℤ) = k) :
    fermionOfBoson k (bosonOfFermion k p) = p := by
  let μ := bosonOfFermion k p
  let t := seqOfFermion k p
  let N := max (fermionFinset k p).card (bosonBound k μ)
  have htail : ∀ i ≥ N, seqOfBoson k μ i = t i := by
    intro i hi
    have h1 : ∀ n ∈ μ.support, n < i := by
      intro n hn
      exact lt_of_lt_of_le ((bosonBound_spec k μ).1 n hn) (le_trans (le_max_right _ _) hi)
    have h2 : ¬ i < (fermionFinset k p).card := by
      have : (fermionFinset k p).card ≤ N := le_max_left _ _
      omega
    rw [seqOfBoson_tail k μ h1]
    simp only [t, seqOfFermion, dif_neg h2]
  have hseq : ∀ d : ℕ, ∀ i : ℕ, i + d = N → seqOfBoson k μ i = t i := by
    intro d
    induction d with
    | zero =>
      intro i hi
      exact htail i (by omega)
    | succ d ih =>
      intro i hi
      have hsucc : seqOfBoson k μ (i + 1) = t (i + 1) := ih (i + 1) (by omega)
      have hstep : seqOfBoson k μ i - seqOfBoson k μ (i + 1) = 1 + (μ i : ℤ) :=
        seqOfBoson_step k μ i
      have ht_anti : t (i + 1) < t i := seqOfFermion_strictAnti k p hp (Nat.lt_succ_self i)
      have hmu : (μ i : ℤ) = t i - t (i + 1) - 1 := by
        rw [show μ i = (t i - t (i + 1) - 1).toNat from rfl]
        omega
      omega
  have hall : seqOfBoson k μ = t := by
    funext i
    by_cases hi : i ≤ N
    · exact hseq (N - i) i (by omega)
    · exact htail i (by omega)
  have hocc : ∀ z : ℤ, occSet (fermionOfBoson k μ) z ↔ occSet p z := by
    intro z
    rw [fermionOfBoson_mem_iff k μ z, hall]
    exact Set.ext_iff.mp (seqOfFermion_range k p hp) z
  ext1
  · ext a
    have ha := hocc (a : ℤ)
    rwa [occSet_iff_nonneg, occSet_iff_nonneg] at ha
  · ext b
    have hb := hocc (-(b + 1 : ℤ))
    rw [occSet_iff_neg, occSet_iff_neg] at hb
    tauto

lemma part4 (k : ℤ) (E : ℕ) :
    Nonempty
      ({p : Finset ℕ × Finset ℕ //
        (p.1.card : ℤ) - (p.2.card : ℤ) = k ∧
        (∑ a ∈ p.1, a) + (∑ b ∈ p.2, (b + 1)) = E} ≃
       {μ : ℕ →₀ ℕ //
        ((μ.sum fun n m => (n + 1) * m : ℕ) : ℤ) + k * (k - 1) / 2 = (E : ℤ)}) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨p, hp_c, hp_e⟩
    refine ⟨bosonOfFermion k p, ?_⟩
    have hce := fermionOfBoson_charge_and_energy k (bosonOfFermion k p)
    rw [fermionOfBoson_right_inv k p hp_c] at hce
    have hp_e' : ((∑ a ∈ p.1, a : ℕ) : ℤ) + ((∑ b ∈ p.2, (b + 1) : ℕ) : ℤ) = (E : ℤ) := by
      exact_mod_cast hp_e
    linarith [hce.2, hp_e']
  · rintro ⟨μ, hμ_e⟩
    have hce := fermionOfBoson_charge_and_energy k μ
    refine ⟨fermionOfBoson k μ, hce.1, ?_⟩
    have hint : ((∑ a ∈ (fermionOfBoson k μ).1, a : ℕ) : ℤ) +
        ((∑ b ∈ (fermionOfBoson k μ).2, (b + 1) : ℕ) : ℤ) = (E : ℤ) := by
      linarith [hce.2, hμ_e]
    exact_mod_cast hint
  · rintro ⟨p, hp_c, hp_e⟩
    ext1
    exact fermionOfBoson_right_inv k p hp_c
  · rintro ⟨μ, hμ_e⟩
    ext1
    exact bosonOfFermion_left_inv k μ

/-! ### Part 5 helpers: Laurent loop multiplication preserves polarization iff constant -/

lemma laurentMul_single_right (γ : ℤ →₀ ℂ) (k n : ℤ) :
    laurentMul γ (Finsupp.single k 1) n = γ (n - k) := by
  unfold laurentMul
  have hinner : ∀ (m : ℤ) (a : ℂ),
      ((Finsupp.single k (1 : ℂ)).sum fun j b => Finsupp.single (m + j) (a * b)) =
        Finsupp.single (m + k) a := by
    intro m a
    rw [Finsupp.sum_single_index (by simp)]
    simp
  simp_rw [hinner, Finsupp.sum, Finsupp.finset_sum_apply, Finsupp.single_apply]
  by_cases hmem : n - k ∈ γ.support
  · rw [Finset.sum_eq_single (n - k)]
    · simp
    · intro m _ hm
      rw [if_neg]
      omega
    · intro habs
      contradiction
  · have hzero : γ (n - k) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hzero]
    apply Finset.sum_eq_zero
    intro m hm
    rw [if_neg]
    intro heq
    apply hmem
    rwa [show n - k = m by omega]

lemma laurentMul_const (γ v : ℤ →₀ ℂ) (hγ : ∀ m : ℤ, m ≠ 0 → γ m = 0) (n : ℤ) :
    laurentMul γ v n = γ 0 * v n := by
  unfold laurentMul
  have hsupp : γ.support ⊆ {0} := by
    intro m hm
    rw [Finset.mem_singleton]
    by_contra hm0
    exact Finsupp.mem_support_iff.mp hm (hγ m hm0)
  have hsum_zero : (γ.sum fun m a => v.sum fun k b => Finsupp.single (m + k) (a * b)) =
      v.sum fun k b => Finsupp.single k (γ 0 * b) := by
    rw [Finsupp.sum]
    have h0 : (∑ m ∈ γ.support, v.sum fun k b => Finsupp.single (m + k) (γ m * b)) =
        ∑ m ∈ {0}, v.sum fun k b => Finsupp.single (m + k) (γ m * b) := by
      apply Finset.sum_subset hsupp
      intro m _ hm
      have hgm : γ m = 0 := Finsupp.notMem_support_iff.mp hm
      simp [hgm]
    rw [h0, Finset.sum_singleton]
    simp_rw [zero_add]
  rw [hsum_zero, Finsupp.sum, Finsupp.finset_sum_apply]
  simp_rw [Finsupp.single_apply]
  by_cases hmem : n ∈ v.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hk
      exact if_neg hk
    · intro habs
      contradiction
  · have hv0 : v n = 0 := Finsupp.notMem_support_iff.mp hmem
    simp [hv0, hmem]

lemma part5 (γ : ℤ →₀ ℂ) :
    ((∀ v : ℤ →₀ ℂ, (∀ m < 0, v m = 0) → ∀ m < 0, laurentMul γ v m = 0) ∧
     (∀ v : ℤ →₀ ℂ, (∀ m ≥ 0, v m = 0) → ∀ m ≥ 0, laurentMul γ v m = 0)) ↔
    (∀ m : ℤ, m ≠ 0 → γ m = 0) := by
  constructor
  · rintro ⟨hpos, hneg⟩ m hm
    rcases lt_or_gt_of_ne hm with hm_lt | hm_gt
    · have hv : ∀ n < 0, (Finsupp.single (0 : ℤ) (1 : ℂ)) n = 0 := by
        intro n hn
        simp [ne_of_lt hn]
      have hres := hpos (Finsupp.single 0 1) hv m hm_lt
      rw [laurentMul_single_right, sub_zero] at hres
      exact hres
    · have hv : ∀ n ≥ 0, (Finsupp.single (-1 : ℤ) (1 : ℂ)) n = 0 := by
        intro n hn
        rw [Finsupp.single_apply, if_neg (by omega)]
      have hres := hneg (Finsupp.single (-1) 1) hv (m - 1) (by omega)
      rw [laurentMul_single_right, show m - 1 - (-1) = m by ring] at hres
      exact hres
  · intro hγ
    refine ⟨fun v hv m hm => ?_, fun v hv m hm => ?_⟩
    · rw [laurentMul_const γ v hγ m, hv m hm, mul_zero]
    · rw [laurentMul_const γ v hγ m, hv m hm, mul_zero]

end OMA.P_mo_456658

theorem OMA.solution : type_of% @OMA.S_mo_456658.main := by
  refine ⟨⟨OMA.P_mo_456658.part1_norm, OMA.P_mo_456658.part1_one,
      OMA.P_mo_456658.part1_cocycle, OMA.P_mo_456658.part1_nontrivial⟩,
    ⟨OMA.P_mo_456658.part2_one, OMA.P_mo_456658.part2_mul,
      OMA.P_mo_456658.part2_unitary, OMA.P_mo_456658.part2_cyclic⟩,
    ⟨OMA.P_mo_456658.part3_ccr, OMA.P_mo_456658.part3_pos_comm,
      OMA.P_mo_456658.part3_neg_comm, OMA.P_mo_456658.part3_j0_shift,
      OMA.P_mo_456658.part3_irred⟩,
    OMA.P_mo_456658.part4,
    OMA.P_mo_456658.part5⟩
