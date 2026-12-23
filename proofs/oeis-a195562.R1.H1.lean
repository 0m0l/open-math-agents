import OMAReductions.R_oeis_a195562_R1

open OMA.S_oeis_a195562

theorem a195_s17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
theorem a195_lo : 4 < Real.sqrt 17 := by
  rw [show (4:ℝ) = Real.sqrt 16 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
theorem a195_hi : Real.sqrt 17 < 5 := by
  rw [show (5:ℝ) = Real.sqrt 25 by rw [show (25:ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem a195_c0 (n : ℕ) : conv ((1 + Real.sqrt 17) / 4) (n+1) =
    ((conv ((3 + Real.sqrt 17) / 2) n).1 + (conv ((3 + Real.sqrt 17) / 2) n).2,
      (conv ((3 + Real.sqrt 17) / 2) n).1) := by
  rw [conv]
  have hf : ⌊(1 + Real.sqrt 17) / 4⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith [a195_lo])]
    constructor <;> push_cast <;> linarith [a195_lo, a195_hi]
  have hi : ((1 + Real.sqrt 17) / 4 - ((1:ℕ):ℝ))⁻¹ = (3 + Real.sqrt 17) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    push_cast
    nlinarith [a195_s17]
  simp only [hf, hi, one_mul]

theorem a195_c1 (n : ℕ) : conv ((3 + Real.sqrt 17) / 2) (n+1) =
    (3 * (conv ((3 + Real.sqrt 17) / 4) n).1 + (conv ((3 + Real.sqrt 17) / 4) n).2,
      (conv ((3 + Real.sqrt 17) / 4) n).1) := by
  rw [conv]
  have hf : ⌊(3 + Real.sqrt 17) / 2⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by linarith [a195_lo])]
    constructor <;> push_cast <;> linarith [a195_lo, a195_hi]
  have hi : ((3 + Real.sqrt 17) / 2 - ((3:ℕ):ℝ))⁻¹ = (3 + Real.sqrt 17) / 4 := by
    apply inv_eq_of_mul_eq_one_right
    push_cast
    nlinarith [a195_s17]
  simp only [hf, hi]

theorem a195_c2 (n : ℕ) : conv ((3 + Real.sqrt 17) / 4) (n+1) =
    ((conv ((1 + Real.sqrt 17) / 4) n).1 + (conv ((1 + Real.sqrt 17) / 4) n).2,
      (conv ((1 + Real.sqrt 17) / 4) n).1) := by
  rw [conv]
  have hf : ⌊(3 + Real.sqrt 17) / 4⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith [a195_lo])]
    constructor <;> push_cast <;> linarith [a195_lo, a195_hi]
  have hi : ((3 + Real.sqrt 17) / 4 - ((1:ℕ):ℝ))⁻¹ = (1 + Real.sqrt 17) / 4 := by
    apply inv_eq_of_mul_eq_one_right
    push_cast
    nlinarith [a195_s17]
  simp only [hf, hi, one_mul]

def a195_step (p : ℕ × ℕ) : ℕ × ℕ := (5 * p.1 + 4 * p.2, 4 * p.1 + 3 * p.2)

theorem a195_pair_step (n : ℕ) : pair (n + 3) = a195_step (pair n) := by
  unfold pair
  rw [a195_c0, a195_c1, a195_c2]
  simp only [a195_step, Prod.mk.injEq]
  constructor <;> ring

theorem a195_pair0 : pair 0 = (1, 0) := by unfold pair; rw [conv] <;> norm_num
theorem a195_pair1 : pair 1 = (1, 1) := by unfold pair; rw [a195_c0, conv] <;> norm_num
theorem a195_pair2 : pair 2 = (4, 3) := by unfold pair; rw [a195_c0, a195_c1, conv] <;> norm_num

def a195_Inv (p : ℕ × ℕ) : Prop :=
  Nat.Coprime p.1 p.2 ∧ p.2 ≤ p.1 ∧ ((p.1 + p.2) % 2 = 1 ∨ (p.1 % 2 = 1 ∧ p.2 % 2 = 1))

theorem a195_cop_step (u v : ℕ) (h : Nat.Coprime u v) : Nat.Coprime (5*u+4*v) (4*u+3*v) := by
  set g := Nat.gcd (5*u+4*v) (4*u+3*v)
  have h1 : g ∣ 5*u+4*v := Nat.gcd_dvd_left _ _
  have h2 : g ∣ 4*u+3*v := Nat.gcd_dvd_right _ _
  have hu : g ∣ u := by
    have e : 4*(4*u+3*v) = 3*(5*u+4*v) + u := by ring
    have := Dvd.dvd.mul_left h2 4
    rw [e] at this
    exact (Nat.dvd_add_right (Dvd.dvd.mul_left h1 3)).1 this
  have hv : g ∣ v := by
    have e : 4*(5*u+4*v) = 5*(4*u+3*v) + v := by ring
    have := Dvd.dvd.mul_left h1 4
    rw [e] at this
    exact (Nat.dvd_add_right (Dvd.dvd.mul_left h2 5)).1 this
  have := Nat.dvd_gcd hu hv
  rw [h] at this
  exact Nat.dvd_one.1 this

theorem a195_inv_step (p : ℕ × ℕ) (h : a195_Inv p) : a195_Inv (a195_step p) := by
  obtain ⟨hc, hle, hpar⟩ := h
  refine ⟨a195_cop_step _ _ hc, by simp [a195_step]; omega, ?_⟩
  simp only [a195_step]; omega

theorem a195_inv_all (n : ℕ) : a195_Inv (pair n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | h
    · rw [a195_pair0]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    · rw [a195_pair1]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    · rw [a195_pair2]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [a195_pair_step]
      exact a195_inv_step _ (ih m (by omega))

theorem a195_cop_diff (u v : ℕ) (hc : Nat.Coprime u v) (hle : v ≤ u) :
    Nat.Coprime (u * v) (u^2 - v^2) := by
  have hle2 : v^2 ≤ u^2 := Nat.pow_le_pow_left hle 2
  have h1 : Nat.Coprime (u^2) (u^2 - v^2) := (Nat.coprime_self_sub_right hle2).2 (Nat.Coprime.pow 2 2 hc)
  have h2 : Nat.Coprime (v^2) (u^2 - v^2) := (Nat.coprime_sub_self_right hle2).2 (Nat.Coprime.pow 2 2 hc.symm)
  apply Nat.Coprime.mul_left
  · exact Nat.Coprime.coprime_dvd_left (dvd_pow_self u (by norm_num)) h1
  · exact Nat.Coprime.coprime_dvd_left (dvd_pow_self v (by norm_num)) h2

theorem a195_red_mixed (u v : ℕ) (hc : Nat.Coprime u v) (hle : v ≤ u) (hp : (u + v) % 2 = 1) :
    reduced (u, v) = 2 * (u * v) := by
  have hle2 : v^2 ≤ u^2 := Nat.pow_le_pow_left hle 2
  have hodd : ¬ 2 ∣ u^2 - v^2 := by
    intro h
    rw [← even_iff_two_dvd, Nat.even_sub hle2, Nat.even_pow, Nat.even_pow, Nat.even_iff, Nat.even_iff] at h
    simp at h
    omega
  have h2 : Nat.Coprime 2 (u^2 - v^2) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd
  have hg : Nat.Coprime (2 * (u * v)) (u^2 - v^2) := Nat.Coprime.mul_left h2 (a195_cop_diff u v hc hle)
  simp only [reduced]
  rw [hg, Nat.div_one]

theorem a195_red_odd (u v : ℕ) (hc : Nat.Coprime u v) (hle : v ≤ u) (hu : u % 2 = 1) (hv : v % 2 = 1) :
    reduced (u, v) = u * v := by
  have hle2 : v^2 ≤ u^2 := Nat.pow_le_pow_left hle 2
  obtain ⟨a, rfl⟩ : ∃ a, u = 2*a+1 := ⟨u/2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = 2*b+1 := ⟨v/2, by omega⟩
  have hX : (2*a+1)^2 - (2*b+1)^2 = 2 * (2*(a^2+a) - 2*(b^2+b)) := by
    have : 2*(b^2 + b) ≤ 2*(a^2 + a) := by nlinarith
    zify [this, hle2]; push_cast; ring
  have hcop := a195_cop_diff _ _ hc hle
  rw [hX] at hcop
  have hc2 : Nat.Coprime ((2*a+1)*(2*b+1)) (2*(a^2+a) - 2*(b^2+b)) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hcop
  simp only [reduced]
  rw [hX, Nat.gcd_mul_left, hc2, mul_one]
  omega

theorem OMA.solution : OMA.R_oeis_a195562_R1.H1 := by
  intro n hn
  have hp3 : pair (n+3) = a195_step (pair n) := a195_pair_step n
  have hp6 : pair (n+6) = a195_step (a195_step (pair n)) := by
    rw [show n + 6 = (n+3)+3 by ring, a195_pair_step, hp3]
  have hp9 : pair (n+9) = a195_step (a195_step (a195_step (pair n))) := by
    rw [show n + 9 = (n+6)+3 by ring, a195_pair_step, hp6]
  have ha : ∀ k, k ≠ 0 → a k = reduced (pair k) := fun k hk => by simp [a, hk]
  rw [ha n (by omega), ha (n+3) (by omega), ha (n+6) (by omega), ha (n+9) (by omega), hp3, hp6, hp9]
  obtain ⟨hc, hle, hpar⟩ := a195_inv_all n
  set u := (pair n).1
  set v := (pair n).2
  have e : pair n = (u, v) := rfl
  rw [e]
  have i1 := a195_inv_step (u, v) ⟨hc, hle, hpar⟩
  have i2 := a195_inv_step _ i1
  have i3 := a195_inv_step _ i2
  simp only [a195_step, a195_Inv] at i1 i2 i3 ⊢
  rcases hpar with hm | ⟨hu, hv⟩
  · rw [a195_red_mixed _ _ hc hle hm, a195_red_mixed _ _ i1.1 i1.2.1 (by omega),
      a195_red_mixed _ _ i2.1 i2.2.1 (by omega), a195_red_mixed _ _ i3.1 i3.2.1 (by omega)]
    ring
  · rw [a195_red_odd _ _ hc hle hu hv, a195_red_odd _ _ i1.1 i1.2.1 (by omega) (by omega),
      a195_red_odd _ _ i2.1 i2.2.1 (by omega) (by omega), a195_red_odd _ _ i3.1 i3.2.1 (by omega) (by omega)]
    ring
