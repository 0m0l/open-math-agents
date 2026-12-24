import OMAStatements.S_oeis_a358978

-- Problem: oeis-a358978 (statement written in this run, statements/oeis-a358978.lean)
-- Credit: @julianibarz

-- Zeckendorf length on Fibonacci intervals
section

open Finset

namespace A358978

def z4 (n : ℕ) : ℕ := (Nat.zeckendorf n).length

theorem z50 : z4 0 = 0 := by simp [z4]

theorem z18 {k x : ℕ} (hk : 2 ≤ k) (hx : x < Nat.fib (k - 1)) :
    z4 (Nat.fib k + x) = z4 x + 1 := by
  have hpos : 0 < Nat.fib k + x := by
    exact Nat.add_pos_left (Nat.fib_pos.mpr (by omega)) _
  have hupper : Nat.fib k + x < Nat.fib (k + 1) := by
    rw [Nat.fib_add_one (by omega : k ≠ 0)]
    omega
  have hg : Nat.greatestFib (Nat.fib k + x) = k := by
    apply Nat.le_antisymm
    · simpa using Nat.greatestFib_lt.mpr hupper
    · exact Nat.le_greatestFib.mpr (Nat.le_add_right _ _)
  simp only [z4, Nat.zeckendorf_of_pos hpos, hg, Nat.add_sub_cancel_left,
    List.length_cons]

theorem z40 {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R) (k : ℕ) :
    (∑ x ∈ range (Nat.fib (k + 2)), f x (z4 x)) =
      (∑ x ∈ range (Nat.fib (k + 1)), f x (z4 x)) +
      (∑ x ∈ range (Nat.fib k), f (Nat.fib (k + 1) + x) (z4 x + 1)) := by
  rw [Nat.fib_add_two, add_comm (Nat.fib k) (Nat.fib (k + 1)), sum_range_add]
  congr 1
  apply sum_congr rfl
  intro x hx
  by_cases hk : k = 0
  · subst k
    simp at hx
  have hd := z18 (k := k + 1) (by omega) (by simpa using hx)
  rw [hd]

theorem z8 {k x : ℕ} (hx : x < Nat.fib k) : z4 x ≤ k := by
  induction k using Nat.twoStepInduction generalizing x with
  | zero => simp at hx
  | one => have : x = 0 := by simpa using hx
           simp [this, z50]
  | more k ih₁ ih₂ =>
    by_cases h : x < Nat.fib (k + 1)
    · exact (ih₂ h).trans (by omega)
    have h' : Nat.fib (k + 1) ≤ x := by omega
    let y := x - Nat.fib (k + 1)
    have hy : y < Nat.fib k := by
      rw [Nat.fib_add_two] at hx
      dsimp [y]
      omega
    have hxy : Nat.fib (k + 1) + y = x := by dsimp [y]; omega
    have hk : 2 ≤ k + 1 := by
      by_contra! hh
      have : k = 0 := by omega
      simp [this] at hy
    rw [← hxy, z18 hk (by simpa using hy)]
    have := ih₁ hy
    omega

end A358978

end

-- The weighted Fibonacci recurrence and geometric contraction
section

open Finset Filter

namespace A358978

noncomputable def z0 (d : ℕ) [NeZero d] (a b : ZMod d) (k : ℕ) : ℂ :=
  ∑ x ∈ range (Nat.fib k), ZMod.stdAddChar (a * (x : ZMod d) + b * (z4 x : ZMod d))

noncomputable def phase (d : ℕ) [NeZero d] (a b : ZMod d) (k : ℕ) : ℂ :=
  ZMod.stdAddChar (a * (Nat.fib k : ZMod d) + b)

theorem z17 {d : ℕ} [NeZero d] (a : ZMod d) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem z63 {d : ℕ} [NeZero d] (a b : ZMod d) : z0 d a b 0 = 0 := by
  simp [z0]

theorem z65 {d : ℕ} [NeZero d] (a b : ZMod d) : z0 d a b 1 = 1 := by
  simp [z0, z50]

theorem z19 {d : ℕ} [NeZero d] (a b : ZMod d) (k : ℕ) :
    z0 d a b (k + 2) =
      z0 d a b (k + 1) + phase d a b (k + 1) * z0 d a b k := by
  simp only [z0]
  rw [z40 (fun x y => ZMod.stdAddChar (a * (x : ZMod d) + b * (y : ZMod d))),
    phase, mul_sum]
  congr 1
  apply sum_congr rfl
  intro x hx
  push_cast
  rw [← ZMod.stdAddChar.map_add_eq_mul]
  congr 1
  ring

theorem z45 {d : ℕ} [NeZero d] (a b : ZMod d) (k : ℕ) :
    z0 d a b (k + 3) =
      (1 + phase d a b (k + 2)) * z0 d a b (k + 1) +
        phase d a b (k + 1) * z0 d a b k := by
  rw [show k + 3 = (k + 1) + 2 by omega, z19, z19 a b k]
  ring

theorem z32 {d : ℕ} [NeZero d] (a b : ZMod d) (k : ℕ)
    {M : ℝ} (hk : ‖z0 d a b k‖ ≤ M * Nat.fib k)
    (hk' : ‖z0 d a b (k + 1)‖ ≤ M * Nat.fib (k + 1)) :
    ‖z0 d a b (k + 2)‖ ≤ M * Nat.fib (k + 2) := by
  rw [z19, Nat.fib_add_two, add_comm (Nat.fib k) (Nat.fib (k + 1)), Nat.cast_add, mul_add]
  refine (norm_add_le _ _).trans (add_le_add hk' ?_)
  simpa [norm_mul, phase, z17] using hk

theorem z10 {d : ℕ} [NeZero d] (a b : ZMod d) (k l : ℕ)
    {M : ℝ} (hk : ‖z0 d a b k‖ ≤ M * Nat.fib k)
    (hk' : ‖z0 d a b (k + 1)‖ ≤ M * Nat.fib (k + 1)) :
    ‖z0 d a b (k + l)‖ ≤ M * Nat.fib (k + l) ∧
    ‖z0 d a b (k + l + 1)‖ ≤ M * Nat.fib (k + l + 1) := by
  induction l with
  | zero => simpa using And.intro hk hk'
  | succ l ih => exact ⟨ih.2, z32 a b (k+l) ih.1 ih.2⟩

theorem z35 {d : ℕ} [NeZero d] (a b : ZMod d) (k : ℕ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hk : ‖z0 d a b k‖ ≤ M * Nat.fib k)
    (hk' : ‖z0 d a b (k + 1)‖ ≤ M * Nat.fib (k + 1))
    (hgood : ‖1 + phase d a b (k + 2)‖ ≤ 2 - δ) :
    ‖z0 d a b (k + 3)‖ ≤ (1 - δ / 3) * M * Nat.fib (k + 3) := by
  have hc : 0 ≤ 2 - δ := (norm_nonneg _).trans hgood
  have hf : (Nat.fib (k + 3) : ℝ) =
      Nat.fib k + 2 * Nat.fib (k + 1) := by
    rw [show k + 3 = (k + 1) + 2 by omega, Nat.fib_add_two, Nat.fib_add_two (n := k)]
    push_cast
    ring
  have hle : (Nat.fib k : ℝ) ≤ Nat.fib (k+1) := by exact_mod_cast Nat.fib_le_fib_succ
  rw [z45, hf]
  refine (norm_add_le _ _).trans ?_
  have hp (i : ℕ) : ‖phase d a b i‖ = 1 := z17 _
  simp only [norm_mul, hp, one_mul]
  have hterm := mul_le_mul hgood hk' (norm_nonneg _) hc
  have hgap := mul_nonneg (mul_nonneg hM hδ) (sub_nonneg.mpr hle)
  nlinarith only [hterm, hk, hgap]

theorem z36 {d : ℕ} [NeZero d] (a b : ZMod d) (k : ℕ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hk : ‖z0 d a b k‖ ≤ M * Nat.fib k)
    (hk' : ‖z0 d a b (k + 1)‖ ≤ M * Nat.fib (k + 1))
    (hgood : ‖1 + phase d a b (k + 2)‖ ≤ 2 - δ) :
    ‖z0 d a b (k + 3)‖ ≤ (1 - δ / 6) * M * Nat.fib (k + 3) ∧
    ‖z0 d a b (k + 4)‖ ≤ (1 - δ / 6) * M * Nat.fib (k + 4) := by
  have h3 := z35 a b k hM hδ hk hk' hgood
  constructor
  · refine h3.trans ?_
    gcongr; linarith
  · have hle : (Nat.fib (k+2) : ℝ) ≤ Nat.fib (k+3) := by
      exact_mod_cast (Nat.fib_le_fib_succ (n := k+2))
    rw [show k + 4 = (k + 2) + 2 by omega, z19, Nat.fib_add_two]
    push_cast
    refine (norm_add_le _ _).trans ?_
    have h2 := z32 a b k hk hk'
    simp only [norm_mul, phase, z17, one_mul]
    have hgap := mul_nonneg (mul_nonneg hM hδ) (sub_nonneg.mpr hle)
    nlinarith only [h3, h2, hgap]

theorem z44 {d : ℕ} [NeZero d] (a b : ZMod d) (k : ℕ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hk : ‖z0 d a b k‖ ≤ M * Nat.fib k)
    (hk' : ‖z0 d a b (k + 1)‖ ≤ M * Nat.fib (k + 1))
    (hgood : ∃ j < 3, ‖1 + phase d a b (k + j + 2)‖ ≤ 2 - δ) :
    ‖z0 d a b (k + 6)‖ ≤ (1 - δ / 6) * M * Nat.fib (k + 6) ∧
    ‖z0 d a b (k + 7)‖ ≤ (1 - δ / 6) * M * Nat.fib (k + 7) := by
  obtain ⟨j, hj, hgood⟩ := hgood
  have h := z10 a b k j hk hk'
  have hpair := z36 a b (k+j) hM hδ h.1 h.2 hgood
  have hrest := z10 a b (k+j+3) (3-j) hpair.1 hpair.2
  rwa [show k+j+3+(3-j) = k+6 by omega] at hrest

theorem z13 {d : ℕ} [NeZero d] (a b : ZMod d)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 2)
    (hgood : ∀ k : ℕ, ∃ j < 3, ‖1 + phase d a b (k+j+2)‖ ≤ 2-δ) (k : ℕ) :
    ‖z0 d a b k‖ ≤ (1-δ/6)^(k/6) * Nat.fib k := by
  have hρ : 0 ≤ 1-δ/6 := by linarith
  have hblock (t : ℕ) :
      ‖z0 d a b (6*t)‖ ≤ (1-δ/6)^t * Nat.fib (6*t) ∧
      ‖z0 d a b (6*t+1)‖ ≤ (1-δ/6)^t * Nat.fib (6*t+1) := by
    induction t with
    | zero => simp [z63, z65]
    | succ t ih =>
      have h := z44 a b (6*t) (pow_nonneg hρ t) hδ ih.1 ih.2 (hgood _)
      simpa only [pow_succ', Nat.mul_succ, Nat.add_assoc] using h
  have h := hblock (k/6)
  have h' := (z10 a b (6*(k/6)) (k%6) h.1 h.2).1
  rwa [Nat.div_add_mod] at h'

end A358978

end

-- Bounds on the character weights
section

namespace A358978

theorem z20 {d : ℕ} [NeZero d] (x : ZMod d) :
    ‖1 + ZMod.stdAddChar x‖ ≤ 2 - 4 * ((x.valMinAbs : ℝ) / d)^2 := by
  let t : ℝ := Real.pi * x.valMinAbs / d
  have hd : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have ht : |t| ≤ Real.pi / 2 := by
    have h0 := x.valMinAbs_mem_Ioc
    have hl : -(d : ℝ) < (x.valMinAbs : ℝ) * 2 := by exact_mod_cast h0.1
    have hr : (x.valMinAbs : ℝ) * 2 ≤ (d : ℝ) := by exact_mod_cast h0.2
    have h : |(x.valMinAbs : ℝ)| ≤ d / 2 := by rw [abs_le]; constructor <;> linarith
    dsimp [t]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hd]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hchar : ZMod.stdAddChar x = Complex.exp (2 * ((t : ℂ) * Complex.I)) := by
    rw [← ZMod.coe_valMinAbs x, ZMod.stdAddChar_coe]
    congr 1
    simp only [t, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_natCast]
    ring
  have hcos : (2 : ℂ) * (Real.cos t : ℂ) =
      Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.cos]
    ring
  have hfac :
      1 + ZMod.stdAddChar x =
        Complex.exp ((t : ℂ) * Complex.I) * (2 * (Real.cos t : ℂ)) := by
    rw [hchar, hcos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    rw [show (t : ℂ) * Complex.I + (t : ℂ) * Complex.I = 2 * ((t : ℂ) * Complex.I) by ring,
      show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, add_comm]
  have hn : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
  have hcn := Real.cos_nonneg_of_mem_Icc (abs_le.mp ht)
  rw [hfac, norm_mul, hn, one_mul, norm_mul, Complex.norm_two,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcn]
  have hbound := Real.cos_le_one_sub_mul_cos_sq (ht.trans (by linarith [Real.pi_pos]))
  calc
    2 * Real.cos t ≤ 2 * (1 - 2 / Real.pi^2 * t^2) := by linarith
    _ = _ := by dsimp [t]; field_simp [Real.pi_ne_zero]; ring

theorem z16 {d : ℕ} (a : ZMod d) (k : ℕ)
    (h : a * (Nat.fib k : ZMod d) = 0)
    (h' : a * (Nat.fib (k+1) : ZMod d) = 0) : a = 0 := by
  induction k with
  | zero => simpa using h'
  | succ k ih =>
    apply ih _ h
    rw [show k + 1 + 1 = k + 2 by omega, Nat.fib_add_two, Nat.cast_add, mul_add, h, add_zero] at h'
    exact h'

theorem z31 {d : ℕ} (a b : ZMod d) (hn : a ≠ 0 ∨ b ≠ 0) (k : ℕ) :
    ∃ j < 3, a * (Nat.fib (k+j+2) : ZMod d) + b ≠ 0 := by
  by_contra! h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  rw [add_zero] at h0
  rw [show k+2+2 = (k+2)+2 by rfl, Nat.fib_add_two, Nat.cast_add, mul_add] at h2
  rw [show k+1+2 = k+2+1 by omega] at h1
  have hb : b = 0 := by linear_combination h0 + h1 - h2
  rw [hb, add_zero] at h0 h1
  exact hn.elim (fun ha => ha (z16 a (k+2) h0 h1)) (fun hnb => hnb hb)

theorem z33 {d : ℕ} [NeZero d] (a b : ZMod d)
    (hn : a ≠ 0 ∨ b ≠ 0) (k : ℕ) :
    ‖z0 d a b k‖ ≤ (1 - 1 / (6 * (d : ℝ)^2))^(k/6) * Nat.fib k := by
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hd0 : 0 < (d : ℝ) := by linarith
  have hd2 : 1 ≤ (d : ℝ)^2 := by nlinarith
  have ht : 0 ≤ 1 / (d : ℝ)^2 := by positivity
  have ht' : 1 / (d : ℝ)^2 ≤ 2 := (div_le_one (by positivity)).2 hd2 |>.trans (by norm_num)
  convert z13 a b ht ht' (fun i => ?_) k using 2
  · ring
  · obtain ⟨j, hj, hx⟩ := z31 a b hn i
    refine ⟨j, hj, (z20 _).trans ?_⟩
    have hh : 1 ≤ |((a * (Nat.fib (i+j+2) : ZMod d) + b).valMinAbs : ℝ)| := by
      have hi : (a * (Nat.fib (i+j+2) : ZMod d) + b).valMinAbs ≠ 0 :=
        mt (ZMod.valMinAbs_eq_zero _).mp hx
      exact_mod_cast (show (1 : ℤ) ≤ |(a * (Nat.fib (i+j+2) : ZMod d) + b).valMinAbs| from Int.add_one_le_iff.mpr (abs_pos.mpr hi))
    have hh' : 1 ≤ ((a * (Nat.fib (i+j+2) : ZMod d) + b).valMinAbs : ℝ)^2 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hh 2
    rw [div_pow]
    apply sub_le_sub_left
    rw [← mul_div_assoc]
    gcongr
    nlinarith

end A358978

end

-- Fourier formulas for the one- and two-coordinate residue counts
section

open Finset AddChar

namespace A358978

noncomputable def z6 {d : ℕ} (r : ZMod d) (k : ℕ) : ℝ :=
  ∑ x ∈ range (Nat.fib k), if (z4 x : ZMod d) = r then 1 else 0

noncomputable def z12 {d : ℕ} (r s : ZMod d) (k : ℕ) : ℝ :=
  ∑ x ∈ range (Nat.fib k), if (x : ZMod d) = r ∧ (z4 x : ZMod d) = s then 1 else 0

theorem z64 {d : ℕ} [NeZero d] (t : ZMod d) :
    (∑ j : ZMod d, ZMod.stdAddChar (j * t)) = if t = 0 then (d : ℂ) else 0 := by
  simp_rw [mul_comm _ t]
  split_ifs with h
  · simp only [h, zero_mul, map_zero_eq_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d h)

theorem z30 {d : ℕ} [NeZero d] (x r : ZMod d) :
    (if x = r then (1 : ℂ) else 0) =
      (d : ℂ)⁻¹ * ∑ j : ZMod d, ZMod.stdAddChar (-(j * r)) * ZMod.stdAddChar (j * x) := by
  simp_rw [← map_add_eq_mul, ← sub_eq_neg_add, ← mul_sub, z64, sub_eq_zero]
  split_ifs
  · exact (inv_mul_cancel₀ (by exact_mod_cast NeZero.ne d)).symm
  · rw [mul_zero]

theorem z27 {d : ℕ} [NeZero d] (s : ZMod d) (k : ℕ) :
    (z6 s k : ℂ) = (d : ℂ)⁻¹ *
      ∑ b : ZMod d, ZMod.stdAddChar (-(b*s)) * z0 d 0 b k := by
  simp only [z6, z0, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, zero_mul, zero_add, z30, ← mul_sum]
  rw [sum_comm]
  simp_rw [mul_sum]

theorem z28 {d : ℕ} [NeZero d] (r s : ZMod d) (k : ℕ) :
    (z12 r s k : ℂ) = ((d : ℂ)⁻¹)^2 *
      ∑ a : ZMod d, ∑ b : ZMod d, ZMod.stdAddChar (-(a*r + b*s)) * z0 d a b k := by
  simp only [z12, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero]
  simp_rw [show ∀ P Q : Prop, ∀ [Decidable P] [Decidable Q],
      (if P ∧ Q then (1 : ℂ) else 0) = (if P then (1 : ℂ) else 0) * (if Q then (1 : ℂ) else 0)
    from fun P Q _ _ => by by_cases h : P <;> by_cases h' : Q <;> simp [h, h']]
  simp_rw [z30, mul_mul_mul_comm ((d : ℂ)⁻¹) _ ((d : ℂ)⁻¹),
    ← sq, ← mul_sum]
  congr 1
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  simp_rw [z0, mul_sum, ← map_add_eq_mul]
  apply sum_congr rfl
  intro x hx
  congr 1
  ring

theorem z46 {d : ℕ} [NeZero d] (k : ℕ) :
    z0 d 0 0 k = Nat.fib k := by simp [z0]

theorem z34 {d : ℕ} [NeZero d] (r s : ZMod d) (k : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ a b : ZMod d, a ≠ 0 ∨ b ≠ 0 →
      ‖z0 d a b k‖ ≤ δ * Nat.fib k) :
    ‖z12 r s k - (Nat.fib k : ℝ) / d^2‖ ≤ δ * Nat.fib k := by
  classical
  have hzero :
      ((d : ℂ)⁻¹)^2 * (∑ a : ZMod d, ∑ b : ZMod d,
        if a = 0 ∧ b = 0 then (Nat.fib k : ℂ) else 0) = (Nat.fib k : ℂ) / d^2 := by
    simp_rw [ite_and, sum_ite_irrel, sum_ite_eq', mem_univ, if_true, sum_const_zero]
    simp
    ring
  rw [← Complex.norm_real]
  push_cast
  rw [z28, ← hzero, ← mul_sub]
  simp only [← sum_sub_distrib, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have h : ∀ a b : ZMod d, ‖ZMod.stdAddChar (-(a*r + b*s)) * z0 d a b k -
      (if a = 0 ∧ b = 0 then (Nat.fib k : ℂ) else 0)‖ ≤ δ * Nat.fib k := by
    intro a b
    split_ifs with hz
    · obtain ⟨rfl, rfl⟩ := hz
      simp [z46]
      positivity
    · rw [sub_zero, norm_mul, z17, one_mul]
      exact hbound _ _ (not_and_or.mp hz)
  have hsum : ‖∑ a : ZMod d, ∑ b : ZMod d, (ZMod.stdAddChar (-(a*r + b*s)) * z0 d a b k -
        (if a = 0 ∧ b = 0 then (Nat.fib k : ℂ) else 0))‖ ≤
        ∑ _a : ZMod d, ∑ _b : ZMod d, δ * Nat.fib k :=
    (norm_sum_le _ _).trans (sum_le_sum fun a _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun b _ => h a b))
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

end A358978

end

-- A low-digit decomposition for simultaneous divisibility
section

open Finset

namespace A358978

noncomputable def z1 (P : ℕ → ℕ → Prop) [DecidableRel P] (a b k : ℕ) : ℝ :=
  ∑ x ∈ range (Nat.fib k), if P (a+x) (b+z4 x) then 1 else 0

theorem z39 (P : ℕ → ℕ → Prop) [DecidableRel P] (a b k : ℕ) :
    z1 P a b (k+2) =
      z1 P a b (k+1) + z1 P (a+Nat.fib (k+1)) (b+1) k := by
  unfold z1
  rw [z40 (fun x y => if P (a+x) (b+y) then (1 : ℝ) else 0)]
  simp_rw [← add_assoc, add_right_comm b _ 1]

noncomputable def z7 (d r : ℕ) : Finset (ZMod d) :=
  (Icc (-(r : ℤ)) (r : ℤ)).image fun z : ℤ => (z : ZMod d)

theorem z47 (d r : ℕ) : (z7 d r).card ≤ 2*r+1 := by
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

theorem z57 {d n a : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    (∑ x ∈ range n, if d ∣ a+x then (1 : ℝ) else 0) ≤ 2 / d * n := by
  let : NeZero d := ⟨hd.ne'⟩
  let r := (- (a : ZMod d)).val
  have hconv (x : ℕ) : d ∣ a+x ↔ x ≡ r [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_eq_zero_iff_eq_neg']
  simp_rw [hconv]
  rw [sum_boole, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd]
  have hdiv : (↑(n / d) : ℝ) ≤ n / d := Nat.cast_div_le
  have hnd : (1 : ℝ) ≤ n / d := (le_div_iff₀ (by positivity)).2 (by rw [one_mul]; exact_mod_cast hn)
  rw [Nat.cast_add]
  have he : (↑(if r % d < n % d then 1 else 0 : ℕ) : ℝ) ≤ 1 := by split_ifs <;> norm_num
  calc
    _ ≤ (n : ℝ) / d + 1 := add_le_add hdiv he
    _ ≤ (n : ℝ) / d + (n : ℝ) / d := by linarith
    _ = _ := by ring

theorem z54 {d a b r k : ℕ} (hd : 0 < d) (hk : k ≤ r)
    (hsize : d ≤ Nat.fib k) :
    z1 (fun x y => d ∣ x ∧ d ∣ y) a b k ≤ 2 / d *
      z1 (fun _ y => (y : ZMod d) ∈ z7 d r) a b k := by
  change (∑ x ∈ range (Nat.fib k), if d ∣ a+x ∧ d ∣ b+z4 x then (1 : ℝ) else 0) ≤
    (2 / d) * ∑ x ∈ range (Nat.fib k),
      if ((b + z4 x : ℕ) : ZMod d) ∈ z7 d r then (1 : ℝ) else 0
  have hnon : 0 ≤ (2 / d : ℝ) := by positivity
  by_cases h : ∃ x ∈ range (Nat.fib k), d ∣ b + z4 x
  · obtain ⟨x₀, hx₀, h₀⟩ := h
    have hall : ∀ x ∈ range (Nat.fib k), ((b + z4 x : ℕ) : ZMod d) ∈ z7 d r := by
      intro x hx
      have hx' := (z8 (mem_range.mp hx)).trans hk
      have hx₀' := (z8 (mem_range.mp hx₀)).trans hk
      refine mem_image.mpr ⟨(z4 x : ℤ) - z4 x₀, ?_, ?_⟩
      · simp only [mem_Icc]
        omega
      · have h₀' := (ZMod.natCast_eq_zero_iff (b+z4 x₀) d).mpr h₀
        push_cast at h₀' ⊢
        linear_combination -h₀'
    rw [sum_congr rfl (fun x hx => if_pos (hall x hx)), sum_const, card_range, nsmul_eq_mul,
      mul_one]
    refine (sum_le_sum (g := fun x => if d ∣ a+x then (1 : ℝ) else 0) ?_).trans
      (z57 hd hsize)
    intro x hx
    split_ifs <;> simp_all
  · push Not at h
    rw [sum_congr rfl (fun x hx => if_neg fun hp => h x hx hp.2), sum_const_zero]
    exact mul_nonneg hnon (sum_nonneg fun x _ => by split_ifs <;> norm_num)

theorem z68 {d r k : ℕ} (hd : 0 < d) (hsize : d ≤ Nat.fib (r-1))
    (hk : r-1 ≤ k) (a b : ℕ) :
    z1 (fun x y => d ∣ x ∧ d ∣ y) a b k ≤ (2 / d) *
      z1 (fun _ y => (y : ZMod d) ∈ z7 d r) a b k := by
  induction k using Nat.strong_induction_on generalizing a b with
  | h k ih =>
    by_cases hkr : k ≤ r
    · exact z54 hd hkr (hsize.trans (Nat.fib_mono hk))
    have hkr' : r-1 ≤ k-2 := by omega
    have hkl : r-1 ≤ k-2+1 := by omega
    have h2 : 2 ≤ k := by
      by_contra! hsmall
      have hzero : r-1 = 0 := by omega
      simp [hzero] at hsize
      omega
    have h1 := ih (k-2+1) (by omega) hkl a b
    have h0 := ih (k-2) (by omega) hkr' (a+Nat.fib (k-2+1)) (b+1)
    rw [← show k-2+2 = k by omega, z39, z39, mul_add]
    exact add_le_add h1 h0

end A358978

end

-- A digit-length residue bound uniform in the modulus
section

open Finset

namespace A358978

theorem z67 {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    (1-x)^n ≤ (1+n*x)⁻¹ := by
  have hpos : 0 < 1+n*x := by positivity
  rw [← one_div, le_div_iff₀ hpos]
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ, mul_assoc]
    have hstep : (1-x) * (1 + (n+1)*x) ≤ 1+n*x := by
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)+1 by positivity) (sq_nonneg x)]
    exact (mul_le_mul_of_nonneg_left hstep (pow_nonneg (by linarith) _)).trans (ih (by positivity))

theorem z52 {d : ℕ} [NeZero d] (a b : ZMod d) (k : ℕ) :
    ‖z0 d a b k‖ ≤ Nat.fib k := by
  unfold z0
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [z17, sum_const, card_range, nsmul_eq_mul, mul_one]

theorem z51 {d : ℕ} [NeZero d] (b : ZMod d) (k : ℕ) (t : ℝ)
    (ht : 1 ≤ t) (hk : t^4 ≤ (k/6 : ℕ)) (hb : (d : ℝ) / t ≤ |(b.valMinAbs : ℝ)|) :
    ‖z0 d 0 b k‖ ≤ (6/t) * Nat.fib k := by
  let η : ℝ := ((b.valMinAbs : ℝ) / d)^2
  have hη : 0 ≤ η := sq_nonneg _
  have hphase : ‖1 + ZMod.stdAddChar b‖ ≤ 2 - 4*η := z20 b
  have hη' : η ≤ 2 := by linarith [norm_nonneg (1 + ZMod.stdAddChar b)]
  have hd : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have ht0 : 0 < t := by linarith
  have hsize : 1/t^2 ≤ η := by
    have h1 : 1/t ≤ |(b.valMinAbs : ℝ)| / d := by
      apply (le_div_iff₀ hd).2
      simpa [div_eq_mul_inv, mul_comm] using hb
    simpa only [η, div_pow, one_pow, sq_abs] using
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1/t) h1 2
  have hpow : t^2 ≤ (k/6 : ℕ) * η := calc
    t^2 = t^4 * (1/t^2) := by field_simp
    _ ≤ (k/6 : ℕ) * η := mul_le_mul hk hsize (by positivity) (by positivity)
  have hden : (0 : ℝ) < 1 + (k/6 : ℕ) * (η/6) := by positivity
  have hcontract : (1-η/6)^(k/6) ≤ 6/t := by
    refine (z67 (by positivity) (by linarith) _).trans ?_
    rw [← one_div, div_le_div_iff₀ hden ht0]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) ht0.le]
  refine (z13 (0 : ZMod d) b hη hη' (fun i => ⟨0, by decide, ?_⟩) k).trans ?_
  · simpa only [phase, zero_mul, zero_add] using hphase.trans (show 2-4*η ≤ 2-η by linarith)
  · exact mul_le_mul_of_nonneg_right hcontract (by positivity)

theorem z26 {d : ℕ} [NeZero d] (r : ℝ) (hr : 0 ≤ r) :
    ((univ.filter fun b : ZMod d => |(b.valMinAbs : ℝ)| < r).card : ℝ) ≤ 2*r+1 := by
  let S := univ.filter fun b : ZMod d => |(b.valMinAbs : ℝ)| < r
  have hsubset : S.card ≤ (Icc (-⌊r⌋) ⌊r⌋).card := by
    refine card_le_card_of_injOn (fun b => b.valMinAbs) ?_ ?_
    · intro b hb
      have hb' : |(b.valMinAbs : ℝ)| < r := (mem_filter.mp hb).2
      change b.valMinAbs ∈ Icc (-⌊r⌋) ⌊r⌋
      rw [mem_Icc, neg_le]
      exact ⟨Int.le_floor.mpr (by push_cast; linarith [(abs_lt.mp hb').1]),
        Int.le_floor.mpr (abs_lt.mp hb').2.le⟩
    · exact fun b _ b' _ h => ZMod.injective_valMinAbs h
  have hnon : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr
  have hf : ((Icc (-⌊r⌋) ⌊r⌋).card : ℝ) = 2 * (⌊r⌋ : ℤ) + 1 := by
    have hcast : ((Icc (-⌊r⌋) ⌊r⌋).card : ℤ) = 2 * ⌊r⌋ + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      omega
    exact_mod_cast hcast
  calc
    _ ≤ ((Icc (-⌊r⌋) ⌊r⌋).card : ℝ) := by
      have hh : (S.card : ℝ) ≤ ((Icc (-⌊r⌋) ⌊r⌋).card : ℝ) := by exact_mod_cast hsubset
      exact hh
    _ = 2 * (⌊r⌋ : ℤ) + 1 := hf
    _ ≤ _ := by linarith [Int.floor_le r]

theorem z42 {d : ℕ} [NeZero d] (s : ZMod d) (k : ℕ) (t : ℝ)
    (ht : 1 ≤ t) (hk : t^4 ≤ (k/6 : ℕ)) :
    z6 s k ≤ (1 / d + 8/t) * Nat.fib k := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hnon : 0 ≤ z6 s k := by
    unfold z6
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hnorm : z6 s k = ‖(z6 s k : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hnon]
  have hterm (b : ZMod d) :
      ‖ZMod.stdAddChar (-(b*s)) * z0 d 0 b k‖ ≤
        (if |(b.valMinAbs : ℝ)| < d/t then (Nat.fib k : ℝ) else (6/t) * Nat.fib k) := by
    rw [norm_mul, z17, one_mul]
    split_ifs with hb
    · exact z52 _ _ _
    · exact z51 b k t ht hk (le_of_not_gt hb)
  have hnears := z26 (d := d) (d/t) (by positivity)
  have hsum : (∑ b : ZMod d, if |(b.valMinAbs : ℝ)| < d/t then (Nat.fib k : ℝ) else (6/t) * Nat.fib k) ≤
      (2 * (d/t) + 1) * Nat.fib k + (d : ℝ) * ((6/t) * Nat.fib k) := by
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hnears (by positivity)
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (card_filter_le (s := (univ : Finset (ZMod d))) (fun b => ¬ |(b.valMinAbs : ℝ)| < d/t)).trans_eq
        (Fintype.card_eq_nat_card.trans (Nat.card_zmod d))
  have hmain := (norm_sum_le _ _).trans ((sum_le_sum fun b _ => hterm b).trans hsum)
  rw [hnorm, z27, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hmain (by positivity)).trans_eq ?_
  field_simp
  ring

end A358978

end

-- Möbius inversion and the limit at each fixed modulus
section

open Finset Filter ArithmeticFunction
open scoped Topology

namespace A358978

theorem z58 {x : ℕ} (hx : x ≠ 0) : 0 < z4 x := by
  unfold z4
  rw [Nat.zeckendorf_of_pos (Nat.pos_of_ne_zero hx)]
  simp

noncomputable def z2 (P : ℕ → ℕ → Prop) [DecidableRel P] (a b k : ℕ) : ℝ :=
  ∑ x ∈ range (Nat.fib k), if x ≠ 0 ∧ P (a+x) (b+z4 x) then 1 else 0

theorem z38 (P : ℕ → ℕ → Prop) [DecidableRel P] (a b k : ℕ) :
    0 ≤ z2 P a b k := by
  unfold z2
  exact sum_nonneg fun x _ => by split_ifs <;> norm_num

theorem z11 (P : ℕ → ℕ → Prop) [DecidableRel P] (a b k : ℕ) :
    z2 P a b k ≤ z1 P a b k := by
  exact sum_le_sum fun x _ => by by_cases hx : x = 0 <;> by_cases hp : P (a+x) (b+z4 x) <;>
    simp_all

theorem z14 (P : ℕ → ℕ → Prop) [DecidableRel P] (a b k : ℕ) :
    z1 P a b k - z2 P a b k ≤ 1 := by
  unfold z2 z1
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ range (Nat.fib k), if x = 0 then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro x hx
      by_cases hz : x = 0 <;> by_cases hp : P (a+x) (b+z4 x) <;> simp_all
    _ ≤ _ := by
      rw [sum_ite_eq']
      split_ifs <;> norm_num

theorem z37 (P : ℕ → ℕ → Prop) [DecidableRel P] (a b k : ℕ) :
    z2 P a b k ≤ Nat.fib k := by
  refine (z11 P a b k).trans ?_
  unfold z1
  exact (sum_le_sum (g := fun _ => (1:ℝ)) fun _ _ => by split_ifs <;> norm_num).trans_eq (by simp)

theorem z9 {d a b k : ℕ} (hd : b+k < d) :
    z2 (fun x y => d ∣ x ∧ d ∣ y) a b k = 0 := by
  unfold z2
  apply sum_eq_zero
  intro x hx
  refine if_neg fun h => ?_
  have hsmall := (z8 (mem_range.mp hx))
  have hle := Nat.le_of_dvd (by have := z58 h.1; omega : 0 < b + z4 x) h.2.2
  omega

theorem z56 {a b : ℕ} (hb : 0 < b) (K : ℕ) (hK : b < K) :
    (if Nat.Coprime a b then (1:ℝ) else 0) =
      ∑ d ∈ range K, if d ∣ a ∧ d ∣ b then (moebius d : ℝ) else 0 := by
  have hg : Nat.gcd a b ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ hb)
  have hsub : (a.gcd b).divisors ⊆ range K := by
    intro d hd
    exact mem_range.mpr ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hb)
      (Nat.dvd_of_mem_divisors hd)).trans_lt ((Nat.gcd_le_right _ hb).trans_lt hK))
  rw [← sum_filter]
  have heq : ((range K).filter fun d => d ∣ a ∧ d ∣ b) = (a.gcd b).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun hh => ⟨hh.2, hg⟩, fun hh =>
      ⟨hsub (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hh.1.1 hh.1.2, hg⟩), hh.1⟩⟩
  rw [heq, ← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  split_ifs <;> simp_all [Nat.Coprime]

theorem z21 (a b k : ℕ) :
    z2 Nat.Coprime a b k =
      ∑' d, (moebius d : ℝ) * z2 (fun x y => d ∣ x ∧ d ∣ y) a b k := by
  rw [tsum_eq_sum (s := range (b+k+1))]
  · simp only [z2]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · simp only [hx0, ne_eq, not_false_eq_true, true_and]
      rw [z56 (by have := z58 hx0; omega) (b+k+1)
          (by have := z8 (mem_range.mp hx); omega)]
      exact sum_congr rfl (fun d _ => by split_ifs <;> ring)
  · intro d hd
    rw [z9 (by simp only [mem_range, not_lt] at hd; omega), mul_zero]

theorem z43 :
    (∑' d : ℕ, (moebius d : ℝ) * (1/(d : ℝ)^2)) = 6 / Real.pi^2 := by
  have htwo : 1 < (2 : ℂ).re := by norm_num
  have h := LSeries_one_mul_Lseries_moebius htwo
  rw [LSeries_one_eq_riemannZeta htwo, riemannZeta_two, LSeries_def₀ (by simp)] at h
  simp only [Complex.cpow_two] at h
  rw [← Complex.ofReal_inj, Complex.ofReal_tsum]
  push_cast
  simp_rw [mul_one_div]
  apply (eq_div_iff (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero) : (Real.pi : ℂ)^2 ≠ 0)).2
  linear_combination 6 * h

theorem tendsto_fib_atTop : Tendsto Nat.fib atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (max 5 m)] with n hn
  exact (le_max_right 5 m).trans (hn.trans (Nat.le_fib_self ((le_max_left 5 m).trans hn)))

theorem z15 {α : Type*} {l : Filter α} (k : α → ℕ)
    (hk : Tendsto k l atTop) :
    Tendsto (fun i => (Nat.fib (k i) : ℝ)⁻¹) l (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_fib_atTop.comp hk)

theorem z41 {d : ℕ} (a b k : ℕ) :
    z1 (fun x y => d ∣ x ∧ d ∣ y) a b k =
      z12 (- (a : ZMod d)) (- (b : ZMod d)) k := by
  unfold z1 z12
  apply sum_congr rfl
  intro x hx
  have h (u v : ℕ) : d ∣ u+v ↔ (v : ZMod d) = -(u : ZMod d) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_eq_zero_iff_eq_neg']
  simp only [h]

theorem z29 {α : Type*} {l : Filter α} (k a b : α → ℕ)
    (hk : Tendsto k l atTop) (d : ℕ) [NeZero d] :
    Tendsto (fun i => z2 (fun x y => d ∣ x ∧ d ∣ y) (a i) (b i) (k i) /
      Nat.fib (k i)) l (𝓝 (1/(d : ℝ)^2)) := by
  let ρ : ℝ := 1 - 1 / (6*(d:ℝ)^2)
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hρ : 0 ≤ ρ := by
    have haux : (1 : ℝ) ≤ 6*(d:ℝ)^2 := by nlinarith
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr haux)
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith [show 0 < 1/(6*(d:ℝ)^2) by positivity]
  have hdiv : Tendsto (fun i => k i / 6) l atTop := tendsto_atTop.2 fun n =>
    (hk.eventually (eventually_ge_atTop (n*6))).mono fun i hi => (Nat.le_div_iff_mul_le (by decide)).mpr hi
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ').comp hdiv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun i => ρ^(k i/6) + (Nat.fib (k i) : ℝ)⁻¹) l (𝓝 0) by
      simpa only [zero_add, Function.comp_apply] using hlim.add (z15 k hk))
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with i hi
  let j := k i
  let P := fun x y => d ∣ x ∧ d ∣ y
  let B := z1 P (a i) (b i) j
  let E := z2 P (a i) (b i) j
  let F : ℝ := Nat.fib j
  have hf : 0 < F := by dsimp [F, j]; exact_mod_cast Nat.fib_pos.mpr hi
  have hdiff : ‖E-B‖ ≤ 1 := by
    rw [← norm_neg, neg_sub, Real.norm_of_nonneg (sub_nonneg.mpr (z11 P _ _ _))]
    exact z14 P _ _ _
  have hB : ‖B - F / d^2‖ ≤ ρ^(j/6) * F := by
    dsimp [B, P, F, ρ]
    rw [z41]
    exact z34 _ _ _ (pow_nonneg hρ _) (fun x y h => z33 x y h j)
  have hE : ‖E - F / d^2‖ ≤ ρ^(j/6) * F + 1 := by
    rw [← sub_add_sub_cancel E B (F / d^2)]
    exact (norm_add_le _ _).trans (by linarith)
  have hstep : ‖E / F - 1 / (d:ℝ)^2‖ ≤ ρ^(j/6) + F⁻¹ := by
    rw [show E/F - 1/(d:ℝ)^2 = (E-F/d^2)/F by field_simp, norm_div,
      Real.norm_of_nonneg hf.le]
    exact (div_le_iff₀ hf).2 (by simpa [add_mul, inv_mul_cancel₀ hf.ne'] using hE)
  exact hstep

end A358978

end

-- A summable bound for the divisor contributions
section

open Finset Filter ArithmeticFunction
open scoped Topology

namespace A358978

theorem z66 {d : ℕ} (a b r k : ℕ) :
    z1 (fun _ y => (y : ZMod d) ∈ z7 d r) a b k =
      ∑ s ∈ z7 d r, z6 (s-(b:ZMod d)) k := by
  unfold z1 z6
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have he (s : ZMod d) : (z4 x : ZMod d) = s - b ↔
      ((b + z4 x : ℕ) : ZMod d) = s := by
    rw [eq_sub_iff_add_eq, add_comm (z4 x : ZMod d), Nat.cast_add]
  simp_rw [he, sum_ite_eq]

def z5 (d : ℕ) : ℕ := 2 * (Nat.log 2 d + 2) + 1

theorem z60 (n : ℕ) : 2^n ≤ Nat.fib (2*n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)+2 = (2*n+2)+2 by omega, Nat.fib_add_two, pow_succ]
    have h := Nat.fib_le_fib_succ (n := 2*n+2)
    omega

theorem z61 (d : ℕ) : d ≤ Nat.fib (z5 d-1) := by
  have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le.trans
    (z60 ((Nat.log 2 d).succ))
  rw [show z5 d - 1 = 2*((Nat.log 2 d).succ)+2 by unfold z5; omega]
  exact h

theorem z55 :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, 81 ≤ D ∧
      ∀ d : ℕ, D ≤ d →
        (2 * (z5 d : ℝ) + 1 ≤ C * (d : ℝ)^(1/8 : ℝ)) ∧
        (3 * (z5 d : ℝ) ≤ d) := by
  let C := 4 / Real.log 2 + 11
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := ht.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).bound
    (by norm_num : (0:ℝ) < 1))
  have he' := ht.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/8)).eventually
    (eventually_ge_atTop (3*C)))
  have hev : ∀ᶠ d : ℕ in atTop, 81 ≤ d ∧
      (2 * (z5 d : ℝ) + 1 ≤ C * (d : ℝ)^(1/8 : ℝ)) ∧
      (3 * (z5 d : ℝ) ≤ d) := by
    filter_upwards [eventually_ge_atTop 81, he, he'] with d hd h₁ h₂
    have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hd0 : 0 < (d : ℝ) := by linarith
    have hpow : 1 ≤ (d : ℝ)^(1/8 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
    have hln : Real.log d ≤ (d : ℝ)^(1/8 : ℝ) := by
      simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hd1),
        Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _), one_mul] using h₁
    have hnat : (Nat.log 2 d : ℝ) ≤ (d : ℝ)^(1/8 : ℝ) / Real.log 2 :=
      (Real.natLog_le_logb d 2).trans (div_le_div_of_nonneg_right hln hlog.le)
    have ha : 2 * (z5 d : ℝ) + 1 ≤ C * (d : ℝ)^(1/8 : ℝ) := calc
      _ = 4*(Nat.log 2 d : ℝ)+11 := by dsimp [z5]; push_cast; ring
      _ ≤ 4*((d:ℝ)^(1/8:ℝ)/Real.log 2)+11*(d:ℝ)^(1/8:ℝ) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hnat (by norm_num))
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 11))
      _ = _ := by dsimp [C]; ring
    refine ⟨hd, ha, ?_⟩
    have hm : (d : ℝ)^(1/8 : ℝ) * (d : ℝ)^(7/8 : ℝ) = d := by
      rw [← Real.rpow_add hd0, show (1/8:ℝ) + 7/8 = 1 by norm_num, Real.rpow_one]
    have hb : (3*C) * (d : ℝ)^(1/8 : ℝ) ≤ d := calc
      _ ≤ (d : ℝ)^(7/8 : ℝ) * (d : ℝ)^(1/8 : ℝ) :=
        mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = _ := (mul_comm _ _).trans hm
    linarith
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  exact ⟨K, (hK K le_rfl).1, fun d hd => (hK d hd).2⟩

theorem z23 :
    ∃ bound : ℕ → ℝ, Summable bound ∧
      ∀ d a b k : ℕ, b ≤ 2*k →
        ‖(moebius d : ℝ) * (z2 (fun x y => d ∣ x ∧ d ∣ y) a b k / Nat.fib k)‖ ≤ bound d := by
  obtain ⟨C, hC, D, hD, hCD⟩ := z55
  let bound : ℕ → ℝ := fun d => if d < D then 1 else 50*C*(d : ℝ)^(-9/8 : ℝ)
  have hs : Summable bound := by
    refine Summable.congr_atTop (((Real.summable_nat_rpow (p := (-9/8 : ℝ))).2
      (by norm_num)).mul_left (50*C)) ?_
    exact (eventually_ge_atTop D).mono (fun _ hd => by simp [bound, not_lt.mpr hd])
  refine ⟨bound, hs, ?_⟩
  intro d a b k hbk
  let E := z2 (fun x y => d ∣ x ∧ d ∣ y) a b k
  have hE0 : 0 ≤ E := z38 _ _ _ _
  have hμ : ‖(moebius d : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact_mod_cast abs_moebius_le_one (n := d)
  rw [norm_mul, Real.norm_of_nonneg (div_nonneg hE0 (by positivity))]
  refine (mul_le_mul_of_nonneg_right hμ (div_nonneg hE0 (by positivity))).trans ?_
  rw [one_mul]
  by_cases hd : d < D
  · simp only [bound, if_pos hd]
    exact div_le_one_of_le₀ (z37 _ _ _ _) (by positivity)
  simp only [bound, if_neg hd]
  have hdD : D ≤ d := le_of_not_gt hd
  obtain ⟨hCbound, hw⟩ := hCD d hdD
  have hd81 : 81 ≤ d := hD.trans hdD
  have hd0 : 0 < (d : ℝ) := by positivity
  have hcomp : 0 ≤ 50*C*(d : ℝ)^(-9/8 : ℝ) := by positivity
  by_cases hdbk : b+k < d
  · simp only [show E = 0 by exact z9 hdbk, zero_div]
    exact hcomp
  have hd3 : d ≤ 3*k := by omega
  have hkr : z5 d - 1 ≤ k := by
    have h' : 3 * (z5 d : ℝ) ≤ 3 * (k:ℝ) := hw.trans (by exact_mod_cast hd3)
    have : z5 d ≤ k := by exact_mod_cast (show (z5 d : ℝ) ≤ k by linarith)
    omega
  let : NeZero d := ⟨by omega⟩
  let t : ℝ := (d : ℝ)^(1/4 : ℝ) / 3
  have htd : 0 ≤ t := by dsimp [t]; positivity
  have ht4 : t^4 = (d : ℝ)/81 := by
    dsimp [t]
    rw [div_pow]
    have hp : ((d : ℝ)^(1/4:ℝ))^4 = d := by
      simpa using Real.rpow_inv_natCast_pow (n := 4) hd0.le (by decide)
    rw [hp]
    norm_num
  have ht : 1 ≤ t := by
    by_contra! h
    have hc := pow_lt_pow_left₀ h htd (by decide : (4:ℕ) ≠ 0)
    have hd81' : (81 : ℝ) ≤ d := by exact_mod_cast hd81
    norm_num [ht4] at hc
    linarith
  have hflo : (k : ℝ) ≤ 6*((k/6 : ℕ) : ℝ) + 5 := by
    exact_mod_cast (show k ≤ 6*(k/6)+5 by omega)
  have htk : t^4 ≤ (k/6 : ℕ) := by
    rw [ht4]
    have hd3' : (d:ℝ) ≤ 3*(k:ℝ) := by exact_mod_cast hd3
    have hd81' : (81 : ℝ) ≤ d := by exact_mod_cast hd81
    linarith
  have hunif : z1 (fun _ y => (y : ZMod d) ∈ z7 d (z5 d)) a b k ≤
      (2*(z5 d : ℝ)+1)*((1/d+8/t)*Nat.fib k) := by
    rw [z66]
    refine (sum_le_sum (fun s _ => z42 _ k t ht htk)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast z47 d (z5 d)) (by positivity)
  have hbnd : E ≤ 2 / d * ((2*(z5 d : ℝ)+1)*((1/d+8/t)*Nat.fib k)) :=
    (z11 _ _ _ _).trans ((z68 (NeZero.pos d) (z61 d) hkr a b).trans
      (mul_le_mul_of_nonneg_left hunif (by positivity)))
  have hf : 0 < (Nat.fib k : ℝ) := by exact_mod_cast (Nat.fib_pos.mpr (show 0 < k by omega))
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hsmall : 1/(d:ℝ)+8/t ≤ 25*(d:ℝ)^(-1/4 : ℝ) := by
    have hdiv : 1/(d:ℝ) ≤ (d:ℝ)^(-1/4 : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    have htr : 8/t = 24*(d:ℝ)^(-1/4 : ℝ) := by
      dsimp [t]
      rw [show (-1/4:ℝ) = -(1/4:ℝ) by ring, Real.rpow_neg hd0.le]
      field_simp
      norm_num
    linarith
  calc
    E / (Nat.fib k : ℝ) ≤ (2 / d) * ((2*(z5 d : ℝ)+1)*(1/d+8/t)) := by
      apply (div_le_iff₀ hf).2
      simpa only [mul_assoc] using hbnd
    _ ≤ (2 / d) * ((C*(d:ℝ)^(1/8 : ℝ))*(25*(d:ℝ)^(-1/4 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hCbound hsmall (by positivity) (by positivity))
        (by positivity)
    _ = _ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      calc
        _ = 50*C * ((d:ℝ)^(-1:ℝ) * (d:ℝ)^(1/8:ℝ) * (d:ℝ)^(-1/4:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hd0, ← Real.rpow_add hd0]; norm_num

end A358978

end

-- Transfer from Fibonacci intervals to arbitrary cutoffs
section

open Finset Filter
open scoped Topology

namespace A358978

noncomputable def z3 (P : ℕ → ℕ → Prop) [DecidableRel P] (a b n : ℕ) : ℝ :=
  ∑ x ∈ range n, if P (a+x) (b+z4 x) then 1 else 0

theorem z48 (P : ℕ → ℕ → Prop) [DecidableRel P] (a b n : ℕ) :
    0 ≤ z3 P a b n := by
  unfold z3
  exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem z62 (P : ℕ → ℕ → Prop) [DecidableRel P] (a b n : ℕ) :
    z3 P a b n ≤ n := by
  unfold z3
  exact (sum_le_sum (g := fun _ => (1:ℝ)) fun _ _ => by split_ifs <;> norm_num).trans_eq (by simp)

theorem z59 (P : ℕ → ℕ → Prop) [DecidableRel P] (a b k m : ℕ)
    (hm : m ≤ Nat.fib k) :
    z3 P a b (Nat.fib (k+1) + m) =
      z1 P a b (k+1) + z3 P (a + Nat.fib (k+1)) (b+1) m := by
  unfold z3 z1
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro x hx
  have hx' : x < Nat.fib k := (mem_range.mp hx).trans_le hm
  have hk : 2 ≤ k+1 := by
    by_contra! he
    have hzero : k = 0 := by omega
    simp [hzero] at hx'
  have h := z18 hk (by simpa using hx')
  rw [h, ← add_assoc, ← add_assoc, add_right_comm b _ 1]

theorem z49 (P : ℕ → ℕ → Prop) [DecidableRel P]
    {c ε : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hε : 0 ≤ ε) {K L : ℕ}
    (hL : 1 ≤ L) (hKL : K ≤ 2*L)
    (hgood : ∀ j ≥ L, ∀ a b : ℕ, b ≤ 2*j →
      ‖z1 P a b j - c*Nat.fib j‖ ≤ ε*Nat.fib j)
    (k a b n : ℕ) (hbk : b+k ≤ K) (hn : n ≤ Nat.fib k) :
    ‖z3 P a b n - c*n‖ ≤ ε*n + Nat.fib L := by
  induction k using Nat.strong_induction_on generalizing a b n with
  | h k ih =>
    by_cases hsmall : k ≤ L
    · have hm : ‖z3 P a b n - c*n‖ ≤ n := by
        rw [Real.norm_eq_abs, abs_le]
        have hcn : c*(n:ℝ) ≤ n := by nlinarith only [mul_nonneg (sub_nonneg.mpr hc') (Nat.cast_nonneg n)]
        constructor
        · linarith only [z48 P a b n, hcn]
        · linarith only [z62 P a b n, mul_nonneg hc (Nat.cast_nonneg n)]
      have hn' : (n:ℝ) ≤ Nat.fib L := by exact_mod_cast hn.trans (Nat.fib_mono hsmall)
      linarith [mul_nonneg hε (Nat.cast_nonneg n)]
    have hk2 : k-2+2 = k := by omega
    let j := k-2
    have hj : j+2 = k := hk2
    have hj' : L ≤ j+1 := by omega
    by_cases hleft : n ≤ Nat.fib (j+1)
    · exact ih (j+1) (by omega) a b n (by omega) hleft
    let m := n - Nat.fib (j+1)
    have hm : m ≤ Nat.fib j := by
      rw [← hj, Nat.fib_add_two] at hn
      dsimp [m]
      omega
    have he : n = Nat.fib (j+1)+m := by dsimp [m]; omega
    have hfull := hgood (j+1) hj' a b (by omega)
    have hrest := ih j (by omega) (a+Nat.fib (j+1)) (b+1) m (by omega) hm
    rw [he, z59 P a b j m hm, Nat.cast_add, mul_add,
      add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    linarith

theorem z22 (P : ℕ → ℕ → Prop) [DecidableRel P]
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hblock : ∀ ε > (0 : ℝ), ∃ L : ℕ, ∀ k ≥ L, ∀ a b : ℕ, b ≤ 2*k →
      ‖z1 P a b k - c*Nat.fib k‖ ≤ ε*Nat.fib k) :
    Tendsto (fun n : ℕ => z3 P 0 0 n / n) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := hblock (ε/2) (by positivity)
  obtain ⟨M₀, hM⟩ := eventually_atTop.mp
    ((z15 id tendsto_id).eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))
  let M := max M₀ 1
  let J := max (2*L₀) (2*M+6)
  filter_upwards [eventually_ge_atTop (Nat.fib J+1)] with n hn
  have hn1 : 1 ≤ n := by omega
  let K := Nat.greatestFib (n-1)+1
  have hJ : J ≤ K-1 := by
    apply Nat.le_greatestFib.mpr
    omega
  have hSize : n ≤ Nat.fib K := by
    have h := Nat.lt_fib_greatestFib_add_one (n-1)
    dsimp [K]
    omega
  have hSize' : Nat.fib (K-1) ≤ n := by
    simpa [K] using (Nat.fib_greatestFib_le (n-1)).trans (Nat.sub_le n 1)
  let L := K/2+1
  have hKL : K ≤ 2*L := by dsimp [L]; omega
  have hL0 : L₀ ≤ L := by have := le_max_left (2*L₀) (2*M+6); dsimp [L]; omega
  have hLM : L+M+1 ≤ K-1 := by
    have := le_max_right (2*L₀) (2*M+6)
    dsimp [L]
    omega
  have hMass := z49 P hc hc' (show 0 ≤ ε/2 by positivity)
    (show 1 ≤ L by dsimp [L]; omega) hKL
    (fun k hk => hL₀ k (hL0.trans hk)) K 0 0 n (by simp) hSize
  have hProd : (Nat.fib L : ℝ) * Nat.fib M ≤ n := by
    exact_mod_cast (calc
      Nat.fib L * Nat.fib M ≤ Nat.fib (L+M+1) := by rw [Nat.fib_add]; omega
      _ ≤ Nat.fib (K-1) := Nat.fib_mono hLM
      _ ≤ n := hSize')
  have hMpos : 0 < (Nat.fib M : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (le_max_right M₀ 1)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hRat : (Nat.fib L : ℝ)/n ≤ (Nat.fib M : ℝ)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hnpos hMpos, one_mul]
    exact hProd
  rw [dist_eq_norm, show z3 P 0 0 n / n - c =
      (z3 P 0 0 n - c*n) / n by field_simp, norm_div, Real.norm_of_nonneg hnpos.le]
  have hErr : ‖z3 P 0 0 n - c*n‖ / n ≤ ε/2 + (Nat.fib L : ℝ)/n := by
    apply (div_le_iff₀ hnpos).2
    rw [add_mul, div_mul_cancel₀ _ hnpos.ne']
    exact hMass
  have hM' : (Nat.fib M : ℝ)⁻¹ < ε/2 := hM M (le_max_left M₀ 1)
  linarith

end A358978

end

-- The coprimality density and the OEIS counting function
section

open Finset Filter ArithmeticFunction
open scoped Topology

namespace A358978

theorem z24 (k a b : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hb : ∀ i, b i ≤ 2*k i) :
    Tendsto (fun i => z1 Nat.Coprime (a i) (b i) (k i) / Nat.fib (k i))
      atTop (𝓝 (6 / Real.pi^2)) := by
  let term (i d : ℕ) : ℝ :=
    (moebius d : ℝ) * (z2 (fun x y => d ∣ x ∧ d ∣ y) (a i) (b i) (k i) /
      Nat.fib (k i))
  obtain ⟨bound, hsum, hbound⟩ := z23
  have hterms (d : ℕ) : Tendsto (fun i => term i d) atTop (𝓝 ((moebius d : ℝ) * (1/(d:ℝ)^2))) := by
    by_cases hd : d = 0
    · subst d
      simp [term]
    · let : NeZero d := ⟨hd⟩
      exact (z29 k a b hk d).const_mul _
  have ht := tendsto_tsum_of_dominated_convergence hsum hterms
    (Eventually.of_forall fun i d => hbound d (a i) (b i) (k i) (hb i))
  rw [z43] at ht
  have he (i : ℕ) : (∑' d, term i d) =
      z2 Nat.Coprime (a i) (b i) (k i) / Nat.fib (k i) := by
    rw [z21, ← tsum_div_const]
    exact tsum_congr fun d => by dsimp [term]; ring
  have hpos := ht.congr he
  have hdiff : Tendsto (fun i =>
      (z1 Nat.Coprime (a i) (b i) (k i) - z2 Nat.Coprime (a i) (b i) (k i)) /
        Nat.fib (k i)) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => div_nonneg (sub_nonneg.mpr (z11 _ _ _ _)) (by positivity))
      (fun i => ?_) (z15 k hk)
    rw [← one_div]
    exact div_le_div_of_nonneg_right (z14 _ _ _ _) (by positivity)
  have h := hpos.add hdiff
  rw [add_zero] at h
  refine h.congr fun i => ?_
  simp only [← add_div, add_sub_cancel]

theorem z25 :
    ∀ ε > (0 : ℝ), ∃ L : ℕ, ∀ k ≥ L, ∀ a b : ℕ, b ≤ 2*k →
      ‖z1 Nat.Coprime a b k - (6/Real.pi^2)*Nat.fib k‖ ≤ ε*Nat.fib k := by
  intro ε hε
  by_contra! h
  choose k hk a b hb herr using h
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have ht := z24 k a b hkt hb
  have hεv := (Metric.tendsto_nhds.mp ht) ε hε
  have hk1 : ∀ᶠ i in atTop, 1 ≤ k i := hkt.eventually (eventually_ge_atTop 1)
  obtain ⟨i, hi, hi1⟩ := (hεv.and hk1).exists
  have hf : 0 < (Nat.fib (k i) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hi1
  have hineq := mul_lt_mul_of_pos_right hi hf
  rw [dist_eq_norm, show z1 Nat.Coprime (a i) (b i) (k i) / Nat.fib (k i) -
      6 / Real.pi^2 = (z1 Nat.Coprime (a i) (b i) (k i) -
        (6/Real.pi^2)*Nat.fib (k i)) / Nat.fib (k i) by field_simp,
      norm_div, Real.norm_of_nonneg hf.le, div_mul_cancel₀ _ hf.ne'] at hineq
  exact (not_lt_of_ge (herr i).le) hineq

theorem z53 (n : ℕ) :
    (OMA.S_oeis_a358978.count n : ℝ) = z3 Nat.Coprime 0 0 (n+1) := by
  unfold OMA.S_oeis_a358978.count z3
  simp only [zero_add, sum_boole, z4]
  congr 1
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, mem_Icc, mem_range, Nat.lt_succ_iff]
  cases x with
  | zero => simp [Nat.Coprime]
  | succ x => simp

theorem final_density :
    Tendsto (fun N : ℕ => (OMA.S_oeis_a358978.count N : ℝ) / N) atTop (𝓝 (6 / Real.pi^2)) := by
  have hc : 0 ≤ 6 / Real.pi^2 := by positivity
  have hc' : 6 / Real.pi^2 ≤ 1 := by
    apply (div_le_one (by positivity)).2
    nlinarith [Real.pi_gt_three]
  have hm := (z22 Nat.Coprime hc hc' z25).comp
    (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
  have hratio : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    push_cast
    field_simp
  have ht := hm.mul hratio
  rw [mul_one] at ht
  refine ht.congr fun n => ?_
  change z3 Nat.Coprime 0 0 (n+1) / ((n+1 : ℕ) : ℝ) *
      (((n+1 : ℕ) : ℝ) / n) = (OMA.S_oeis_a358978.count n : ℝ) / n
  rw [z53]
  have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_cancel₀ hn]

end A358978

theorem OMA.solution : type_of% @OMA.S_oeis_a358978.main := by
  exact A358978.final_density

end
