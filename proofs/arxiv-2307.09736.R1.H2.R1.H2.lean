import OMAReductions.R_arxiv_2307_09736_R1_H2_R1

-- Step H2 of reduction arxiv-2307.09736.R1.H2.R1: symmetric conference matrix plus identity of
-- order p + 1, p ≡ 1 (mod 4) (written with `χ(i + j)`, which is the same up to a column permutation).
-- Credit: @SkanderHelali

/-- `χ(a)` off zero and `+1` at zero, where `χ` is the quadratic character of `ZMod p`. -/
private noncomputable def hh (p : ℕ) [Fact p.Prime] (a : ZMod p) : ℤ :=
  quadraticChar (ZMod p) a + if a = 0 then 1 else 0

/-- The bordered matrix: `+1` on the border, `hh (i + j)` inside. -/
private noncomputable def PM (p : ℕ) [Fact p.Prime] : Option (ZMod p) → Option (ZMod p) → ℤ
  | some i, some j => hh p (i + j)
  | _, _ => 1

private lemma char_ne_two {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  intro h
  rw [h] at h4
  norm_num at h4

private lemma chi_neg_one {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) :
    quadraticChar (ZMod p) (-1) = 1 := by
  rw [quadraticChar_neg_one (char_ne_two h4), ZMod.card]
  exact ZMod.χ₄_nat_one_mod_four h4

private lemma jac {p : ℕ} [Fact p.Prime] (h2 : ringChar (ZMod p) ≠ 2) :
    ∑ x : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) (1 - x) =
      -quadraticChar (ZMod p) (-1) := by
  have h := jacobiSum_nontrivial_inv (quadraticChar_ne_one h2)
  rw [(quadraticChar_isQuadratic (ZMod p)).inv] at h
  simpa [jacobiSum] using h

private lemma corr {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) (i j : ZMod p) (hij : i ≠ j) :
    ∑ k : ZMod p, quadraticChar (ZMod p) (i + k) * quadraticChar (ZMod p) (j + k) = -1 := by
  have h2 := char_ne_two h4
  have hm1 := chi_neg_one h4
  have hd : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
  have hsq := quadraticChar_sq_one hd
  let e : ZMod p ≃ ZMod p :=
    (Equiv.mulLeft₀ (-(j - i)) (neg_ne_zero.mpr hd)).trans (Equiv.subRight i)
  have key : ∀ x : ZMod p,
      quadraticChar (ZMod p) (i + e x) * quadraticChar (ZMod p) (j + e x) =
        quadraticChar (ZMod p) x * quadraticChar (ZMod p) (1 - x) := by
    intro x
    have e0 : e x = -(j - i) * x - i := rfl
    have e1 : i + e x = (-1) * ((j - i) * x) := by rw [e0]; ring
    have e2 : j + e x = (j - i) * (1 - x) := by rw [e0]; ring
    rw [e1, e2, map_mul, map_mul, map_mul, hm1]
    linear_combination (quadraticChar (ZMod p) x * quadraticChar (ZMod p) (1 - x)) * hsq
  calc ∑ k : ZMod p, quadraticChar (ZMod p) (i + k) * quadraticChar (ZMod p) (j + k)
      = ∑ x : ZMod p, quadraticChar (ZMod p) (i + e x) * quadraticChar (ZMod p) (j + e x) :=
        (Equiv.sum_comp e
          (fun k => quadraticChar (ZMod p) (i + k) * quadraticChar (ZMod p) (j + k))).symm
    _ = ∑ x : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) (1 - x) :=
        Finset.sum_congr rfl (fun x _ => key x)
    _ = -1 := by
        rw [jac h2, hm1]

private lemma delta_sum {p : ℕ} [Fact p.Prime] (f : ZMod p → ℤ) (j : ZMod p) :
    ∑ k : ZMod p, f k * (if j + k = 0 then (1 : ℤ) else 0) = f (-j) := by
  rw [Finset.sum_eq_single (-j)]
  · simp
  · intro k _ hk
    have : j + k ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_right h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma hh_pm {p : ℕ} [Fact p.Prime] (a : ZMod p) : hh p a = 1 ∨ hh p a = -1 := by
  by_cases ha : a = 0
  · left
    simp [hh, ha]
  · rcases quadraticChar_dichotomy ha with h | h
    · left
      simp [hh, ha, h]
    · right
      simp [hh, ha, h]

private lemma hh_sum {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) : ∑ a : ZMod p, hh p a = 1 := by
  simp only [hh]
  rw [Finset.sum_add_distrib, quadraticChar_sum_zero (char_ne_two h4)]
  simp

private lemma hh_corr {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) (i j : ZMod p) (hij : i ≠ j) :
    ∑ k : ZMod p, hh p (i + k) * hh p (j + k) = -1 + 2 * quadraticChar (ZMod p) (i + -j) := by
  have hm1 := chi_neg_one h4
  have hC : ∑ k : ZMod p,
      (if i + k = 0 then (1 : ℤ) else 0) * (if j + k = 0 then (1 : ℤ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : i + k = 0
    · have : j + k ≠ 0 := fun h => hij (add_right_cancel (h1.trans h.symm))
      simp [this]
    · simp [h1]
  have hA : ∑ k : ZMod p, quadraticChar (ZMod p) (i + k) * (if j + k = 0 then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (i + -j) :=
    delta_sum (fun k => quadraticChar (ZMod p) (i + k)) j
  have hB : ∑ k : ZMod p, quadraticChar (ZMod p) (j + k) * (if i + k = 0 then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (j + -i) :=
    delta_sum (fun k => quadraticChar (ZMod p) (j + k)) i
  have hneg : quadraticChar (ZMod p) (j + -i) = quadraticChar (ZMod p) (i + -j) := by
    have : j + -i = (-1) * (i + -j) := by ring
    rw [this, map_mul, hm1]
    ring
  calc ∑ k : ZMod p, hh p (i + k) * hh p (j + k)
      = ∑ k : ZMod p, (quadraticChar (ZMod p) (i + k) * quadraticChar (ZMod p) (j + k)
          + quadraticChar (ZMod p) (i + k) * (if j + k = 0 then (1 : ℤ) else 0)
          + quadraticChar (ZMod p) (j + k) * (if i + k = 0 then (1 : ℤ) else 0)
          + (if i + k = 0 then (1 : ℤ) else 0) * (if j + k = 0 then (1 : ℤ) else 0)) :=
        Finset.sum_congr rfl (fun k _ => by simp only [hh]; ring)
    _ = -1 + 2 * quadraticChar (ZMod p) (i + -j) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          corr h4 i j hij, hA, hB, hC, hneg]
        ring

private lemma PM_pm {p : ℕ} [Fact p.Prime] (a b : Option (ZMod p)) :
    PM p a b = 1 ∨ PM p a b = -1 := by
  rcases a with _ | i <;> rcases b with _ | j
  · left; rfl
  · left; rfl
  · left; rfl
  · exact hh_pm (i + j)

private lemma PM_symm {p : ℕ} [Fact p.Prime] (a b : Option (ZMod p)) : PM p a b = PM p b a := by
  rcases a with _ | i <;> rcases b with _ | j
  · rfl
  · rfl
  · rfl
  · show hh p (i + j) = hh p (j + i)
    rw [add_comm]

private lemma PM_orth {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) (a b : Option (ZMod p))
    (hab : a ≠ b) : |∑ k, PM p a k * PM p b k| ≤ (2 : ℤ) := by
  rw [Fintype.sum_option]
  rcases a with _ | i <;> rcases b with _ | j
  · exact absurd rfl hab
  · show |(1 : ℤ) * 1 + ∑ k : ZMod p, 1 * hh p (j + k)| ≤ 2
    have hs : ∑ k : ZMod p, hh p (j + k) = ∑ k : ZMod p, hh p k :=
      Equiv.sum_comp (Equiv.addLeft j) (hh p)
    simp only [one_mul]
    rw [hs, hh_sum h4, abs_le]
    constructor <;> norm_num
  · show |(1 : ℤ) * 1 + ∑ k : ZMod p, hh p (i + k) * 1| ≤ 2
    have hs : ∑ k : ZMod p, hh p (i + k) = ∑ k : ZMod p, hh p k :=
      Equiv.sum_comp (Equiv.addLeft i) (hh p)
    simp only [mul_one]
    rw [hs, hh_sum h4, abs_le]
    constructor <;> norm_num
  · show |(1 : ℤ) * 1 + ∑ k : ZMod p, hh p (i + k) * hh p (j + k)| ≤ 2
    have hij : i ≠ j := fun h => hab (by rw [h])
    have hne : i + -j ≠ 0 := fun h => hij (by rw [← sub_eq_add_neg] at h; exact sub_eq_zero.mp h)
    rw [hh_corr h4 i j hij, abs_le]
    rcases quadraticChar_dichotomy hne with h | h <;> rw [h] <;> constructor <;> norm_num

theorem OMA.solution : OMA.R_arxiv_2307_09736_R1_H2_R1.H2 := by
  intro p hp h4
  haveI : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (Fin (p + 1)) = Fintype.card (Option (ZMod p)) := by
    rw [Fintype.card_fin, Fintype.card_option, ZMod.card]
  let e : Fin (p + 1) ≃ Option (ZMod p) := Fintype.equivOfCardEq hcard
  refine ⟨Matrix.of fun a b => PM p (e a) (e b), ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun a b => by
      simp only [Matrix.of_apply]
      exact PM_symm _ _
  · intro a b
    simp only [Matrix.of_apply]
    exact PM_pm _ _
  · intro a b hab
    simp only [Matrix.of_apply]
    rw [Equiv.sum_comp e (fun k => PM p (e a) k * PM p (e b) k)]
    exact PM_orth h4 _ _ (e.injective.ne hab)
