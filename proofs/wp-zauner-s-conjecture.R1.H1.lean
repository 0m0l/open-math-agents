import OMAReductions.R_wp_zauner_s_conjecture_R1

open Complex OMA.S_wp_zauner_s_conjecture

private lemma chi_conj {d : ℕ} [NeZero d] (x : ZMod d) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]
  rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]

private lemma displace_chi {d : ℕ} [NeZero d] (j k : ZMod d) (φ : ZMod d → ℂ) (n : ZMod d) :
    displace d j k φ n = ZMod.stdAddChar (j * (n - k)) * φ (n - k) := by
  rw [displace, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

private lemma covar {d : ℕ} [NeZero d] (a b : ZMod d × ZMod d) (φ : ZMod d → ℂ) :
    ‖herm d (displace d a.1 a.2 φ) (displace d b.1 b.2 φ)‖ =
    ‖herm d φ (displace d (b.1 - a.1) (b.2 - a.2) φ)‖ := by
  let k := b.2 - a.2
  have h : herm d (displace d a.1 a.2 φ) (displace d b.1 b.2 φ) =
      ZMod.stdAddChar (-(a.1 * k)) * herm d φ (displace d (b.1 - a.1) k φ) := by
    unfold herm
    rw [Finset.mul_sum]
    calc
      _ = ∑ n : ZMod d, starRingEnd ℂ (displace d a.1 a.2 φ (n + a.2)) *
          displace d b.1 b.2 φ (n + a.2) := by
        symm
        exact Equiv.sum_comp (Equiv.addRight a.2) (fun n : ZMod d => starRingEnd ℂ (displace d a.1 a.2 φ n) * displace d b.1 b.2 φ n)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro n hn
        have ha : n + a.2 - a.2 = n := by abel
        have hb : n + a.2 - b.2 = n - k := by dsimp [k]; abel
        simp only [displace_chi, ha, hb, map_mul, chi_conj]
        have hindex : -(a.1 * n) + b.1 * (n - k) =
            -(a.1 * k) + (b.1 - a.1) * (n - k) := by ring
        have he := congrArg (ZMod.stdAddChar (N := d)) hindex
        simp only [AddChar.map_add_eq_mul] at he
        linear_combination (starRingEnd ℂ (φ n) * φ (n - k)) * he
  rw [h, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
private lemma four_char2 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  norm_num [show (1 : ZMod 2).val = 1 by decide]
  convert Complex.exp_pi_mul_I using 1 <;> ring

private lemma sum_two (f : ZMod 2 → ℂ) : ∑ n, f n = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp [show (0 : ZMod 2) ≠ 1 by decide]

private lemma qubit (a t : ℝ) (hn : a^2 + 2*t^2 = 1)
    (hz : (a^2 - 2*t^2)^2 = 1/3) (hx : (2*a*t)^2 = 1/3) :
    ∃ φ : ZMod 2 → ℂ, herm 2 φ φ = 1 ∧
      ∀ c : ZMod 2 × ZMod 2, c ≠ (0, 0) →
        ‖herm 2 φ (displace 2 c.1 c.2 φ)‖ ^ 2 = 1 / ((2 : ℝ) + 1) := by
  let φ : ZMod 2 → ℂ := fun n => if n = 0 then (a : ℂ) else ⟨t,t⟩
  have h0 : φ 0 = (a : ℂ) := by simp [φ]
  have h1 : φ 1 = ⟨t,t⟩ := by simp [φ, show (1 : ZMod 2) ≠ 0 by decide]
  have h01 : (0 : ZMod 2) - 1 = 1 := by decide
  have calc01 : herm 2 φ (displace 2 0 1 φ) = ⟨2*a*t,0⟩ := by
    rw [herm, sum_two]
    simp only [displace_chi, h0, h1, h01, sub_self, zero_mul, AddChar.map_zero_eq_one, one_mul]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring
  have calc10 : herm 2 φ (displace 2 1 0 φ) = ⟨a^2-2*t^2,0⟩ := by
    rw [herm, sum_two]
    simp only [displace_chi, h0, h1, sub_zero, mul_zero, mul_one, AddChar.map_zero_eq_one, one_mul, four_char2]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring
  have calc11 : herm 2 φ (displace 2 1 1 φ) = ⟨0,-2*a*t⟩ := by
    rw [herm, sum_two]
    simp only [displace_chi, h0, h1, h01, sub_self, mul_zero, mul_one, AddChar.map_zero_eq_one, one_mul, four_char2]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring
  have choices : ∀ c : ZMod 2 × ZMod 2,
      c = (0,0) ∨ c = (0,1) ∨ c = (1,0) ∨ c = (1,1) := by decide
  refine ⟨φ, ?_, ?_⟩
  · rw [herm, sum_two, h0, h1]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> first | linear_combination hn | ring
  · intro c hc
    rcases choices c with h | h | h | h
    · exact (hc h).elim
    · rw [h, calc01, ← Complex.normSq_eq_norm_sq]
      norm_num [Complex.normSq_apply]
      nlinarith only [hx]
    · rw [h, calc10, ← Complex.normSq_eq_norm_sq]
      norm_num [Complex.normSq_apply]
      nlinarith only [hz]
    · rw [h, calc11, ← Complex.normSq_eq_norm_sq]
      norm_num [Complex.normSq_apply]
      nlinarith only [hx]

private lemma qubit_exists : ∃ φ : ZMod 2 → ℂ, herm 2 φ φ = 1 ∧
      ∀ c : ZMod 2 × ZMod 2, c ≠ (0, 0) →
        ‖herm 2 φ (displace 2 c.1 c.2 φ)‖ ^ 2 = 1 / ((2 : ℝ) + 1) := by
  let s : ℝ := 1 / √3
  have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : s^2 = 1/3 := by dsimp [s]; rw [div_pow, h3, one_pow]
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := by nlinarith [sq_nonneg (s - 1)]
  let a := √((1+s)/2)
  let t := √((1-s)/4)
  have ha : a^2 = (1+s)/2 := Real.sq_sqrt (by linarith)
  have ht : t^2 = (1-s)/4 := Real.sq_sqrt (by linarith)
  apply qubit a t
  · rw [ha, ht]; ring
  · rw [ha, ht]
    linear_combination hs
  · calc
      (2*a*t)^2 = 4*a^2*t^2 := by ring
      _ = 1/3 := by rw [ha, ht]; linear_combination -hs/2
theorem OMA.solution : OMA.R_wp_zauner_s_conjecture_R1.H1 := by
  intro h d hd hd0
  have transfer (φ : ZMod d → ℂ) (hφ : herm d φ φ = 1)
      (hc : ∀ c : ZMod d × ZMod d, c ≠ (0,0) →
        ‖herm d φ (displace d c.1 c.2 φ)‖^2 = 1 / ((d : ℝ) + 1)) :
      ∃ ψ : ZMod d → ℂ, herm d ψ ψ = 1 ∧
        ∀ a b : ZMod d × ZMod d, a ≠ b →
          ‖herm d (displace d a.1 a.2 ψ) (displace d b.1 b.2 ψ)‖^2 = 1 / ((d : ℝ) + 1) := by
    refine ⟨φ, hφ, ?_⟩
    intro a b hab
    rw [covar a b φ]
    apply hc (b.1 - a.1, b.2 - a.2)
    intro he
    apply hab
    refine Prod.ext ?_ ?_
    · exact (sub_eq_zero.mp (congrArg Prod.fst he)).symm
    · exact (sub_eq_zero.mp (congrArg Prod.snd he)).symm
  by_cases h3 : 3 ≤ d
  · obtain ⟨φ, hn, hh⟩ := h d h3
    exact transfer φ hn hh
  · have h2 : d = 2 := by omega
    subst d
    obtain ⟨φ, hn, hh⟩ := qubit_exists
    exact transfer φ hn hh
