import OMAStatements.S_arxiv_1805_05736
import Mathlib

namespace ARXIV1805_05736

open Finset

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The finite abelian group `V = (ℤ/5ℤ)^3`. -/
abbrev V : Type := Fin 3 → ZMod 5

/-- The primitive 5th root of unity `ζ = exp(2πi/5)`. -/
noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

/-- `e5 k = exp(2πi k / 5)` for `k : ZMod 5`. -/
noncomputable def e5 (k : ZMod 5) : ℂ := ζ ^ k.val

/-- `e25 m = exp(2πi m / 25)` for `m : ℤ`. -/
noncomputable def e25 (m : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / 25)

lemma ζ_pow_five : ζ ^ 5 = 1 := by
  unfold ζ
  rw [← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma ζ_ne_zero : ζ ≠ 0 := Complex.exp_ne_zero _

lemma ζ_im : ζ.im = Real.sin (2 * Real.pi / 5) := by
  unfold ζ
  have harg : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_im]

lemma sin_two_pi_div_five_pos : 0 < Real.sin (2 * Real.pi / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

lemma ζ_ne_one : ζ ≠ 1 := by
  intro h
  have him : ζ.im = (1 : ℂ).im := congrArg Complex.im h
  rw [ζ_im, Complex.one_im] at him
  linarith [sin_two_pi_div_five_pos]

lemma e5_zero : e5 0 = 1 := by simp [e5]
lemma e5_one : e5 1 = ζ := by simp [e5, ZMod.val_one]
lemma e5_ne_zero (k : ZMod 5) : e5 k ≠ 0 := pow_ne_zero _ ζ_ne_zero

lemma ζ_pow_mod (n : ℕ) : ζ ^ (n % 5) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, ζ_pow_five, one_pow, one_mul]

lemma e5_natCast (n : ℕ) : e5 (n : ZMod 5) = ζ ^ n := by
  unfold e5
  rw [ZMod.val_natCast, ζ_pow_mod]

lemma e5_add (a b : ZMod 5) : e5 (a + b) = e5 a * e5 b := by
  unfold e5
  rw [ZMod.val_add, ζ_pow_mod, pow_add]

lemma e5_neg (a : ZMod 5) : e5 (-a) = (e5 a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← e5_add, neg_add_cancel, e5_zero]

lemma e5_sub (a b : ZMod 5) : e5 (a - b) = e5 a / e5 b := by
  rw [sub_eq_add_neg, e5_add, e5_neg, div_eq_mul_inv]

lemma e5_mul_inv (a : ZMod 5) : e5 a * (e5 a)⁻¹ = 1 :=
  mul_inv_cancel₀ (e5_ne_zero a)

lemma e5_pow_nat (a : ZMod 5) (n : ℕ) : (e5 a) ^ n = e5 ((n : ZMod 5) * a) := by
  induction n with
  | zero => simp [e5_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← e5_add]
    congr 1; push_cast; ring

lemma star_ζ : star ζ = ζ⁻¹ := by
  unfold ζ
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_neg]
  congr 1; ring

lemma star_e5 (a : ZMod 5) : star (e5 a) = e5 (-a) := by
  rw [e5_neg]
  unfold e5
  rw [star_pow, star_ζ, inv_pow]

lemma e5_eq_exp (a : ZMod 5) :
    e5 a = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / 5) := by
  unfold e5 ζ
  rw [← Complex.exp_nat_mul]
  congr 1; ring

lemma e25_zero : e25 0 = 1 := by simp [e25]
lemma e25_ne_zero (m : ℤ) : e25 m ≠ 0 := Complex.exp_ne_zero _

lemma e25_add (m n : ℤ) : e25 (m + n) = e25 m * e25 n := by
  unfold e25
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e25_neg (m : ℤ) : e25 (-m) = (e25 m)⁻¹ := by
  unfold e25
  rw [← Complex.exp_neg]
  congr 1; push_cast; ring

lemma e25_sub (m n : ℤ) : e25 (m - n) = e25 m / e25 n := by
  rw [sub_eq_add_neg, e25_add, e25_neg, div_eq_mul_inv]

lemma star_e25 (m : ℤ) : star (e25 m) = e25 (-m) := by
  unfold e25
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  congr 1; push_cast; ring

lemma e25_five_mul (m : ℤ) : e25 (5 * m) = e5 (m : ZMod 5) := by
  have hval : (((m : ZMod 5).val : ℕ) : ℤ) = m % 5 := by
    simpa using (ZMod.val_intCast m : (((m : ZMod 5).val : ℕ) : ℤ) = m % 5)
  have hmod : (m : ℤ) = 5 * (m / 5) + (((m : ZMod 5).val : ℕ) : ℤ) := by
    rw [hval]
    exact (Int.mul_ediv_add_emod m 5).symm
  rw [e5_eq_exp]
  unfold e25
  have hdiff :
      2 * (Real.pi : ℂ) * Complex.I * ((5 * m : ℤ) : ℂ) / 25
      = 2 * (Real.pi : ℂ) * Complex.I * (((m : ZMod 5).val : ℕ) : ℂ) / 5
        + ((m / 5 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hm : (m : ℂ) = 5 * ((m / 5 : ℤ) : ℂ) + (((m : ZMod 5).val : ℕ) : ℂ) := by
      exact_mod_cast hmod
    push_cast
    rw [hm]
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma e25_pow_five (m : ℤ) : (e25 m) ^ 5 = e5 (m : ZMod 5) := by
  rw [← e25_five_mul]
  unfold e25
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma sum_e5 : ∑ k : ZMod 5, e5 k = 0 := by
  have h : (∑ k : ZMod 5, e5 k) * (ζ - 1) = 0 := by
    have hsum : ∑ k : ZMod 5, e5 k = ∑ j ∈ range 5, ζ ^ j := by
      change ∑ k : Fin 5, ζ ^ k.val = ∑ j ∈ range 5, ζ ^ j
      exact Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) 5
    rw [hsum, geom_sum_mul ζ 5, ζ_pow_five, sub_self]
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ζ_ne_one)

lemma sum_e5_mul (c : ZMod 5) : ∑ k : ZMod 5, e5 (c * k) = if c = 0 then 5 else 0 := by
  split_ifs with hc
  · subst hc; simp [e5_zero]
  · have hbij : ∑ k : ZMod 5, e5 (c * k) = ∑ k : ZMod 5, e5 k :=
      Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ (fun _ => rfl)
    rw [hbij, sum_e5]

/-! ### Carry function, determinant, dot product, and quadratic form -/

/-- Dot product on `V = (ZMod 5)^3`. -/
def dotV (a b : V) : ZMod 5 := ∑ i : Fin 3, a i * b i

/-- Quadratic form `Q(a) = a₀² + a₁² + a₂²` on `V`. -/
def QV (a : V) : ZMod 5 := dotV a a

lemma dotV_comm (a b : V) : dotV a b = dotV b a :=
  Finset.sum_congr rfl fun i _ => mul_comm (a i) (b i)

lemma dotV_zero_left (b : V) : dotV 0 b = 0 := by simp [dotV]
lemma dotV_zero_right (a : V) : dotV a 0 = 0 := by simp [dotV]
lemma dotV_add_left (a₁ a₂ b : V) : dotV (a₁ + a₂) b = dotV a₁ b + dotV a₂ b := by
  simp only [dotV, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma dotV_add_right (a b₁ b₂ : V) : dotV a (b₁ + b₂) = dotV a b₁ + dotV a b₂ := by
  simp only [dotV, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma dotV_smul_left (r : ZMod 5) (a b : V) : dotV (r • a) b = r * dotV a b := by
  simp only [dotV, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
lemma dotV_smul_right (r : ZMod 5) (a b : V) : dotV a (r • b) = r * dotV a b := by
  rw [dotV_comm, dotV_smul_left, dotV_comm]

lemma sum_e5_dotV (a : V) : ∑ x : V, e5 (dotV a x) = if a = 0 then 125 else 0 := by
  have hprod : ∑ x : V, e5 (dotV a x) = ∏ i : Fin 3, ∑ t : ZMod 5, e5 (a i * t) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [dotV, Fin.sum_univ_three, Fin.prod_univ_three, e5_add]
  rw [hprod]
  simp only [sum_e5_mul]
  by_cases ha : a = 0
  · subst ha; norm_num
  · rw [if_neg ha]
    have hex : ∃ i : Fin 3, a i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Carry `C_5(r, s) = ([r] + [s] - [r + s]) / 5 ∈ {0, 1}` cast to `ZMod 5`. -/
def carry5 (r s : ZMod 5) : ZMod 5 := ((r.val + s.val) / 5 : ℕ)

/-- Integer carry `([r] + [s] - [r + s]) / 5 ∈ ℤ`. -/
def carry5Int (r s : ZMod 5) : ℤ := ((r.val + s.val) / 5 : ℕ)

lemma carry5Int_eq (r s : ZMod 5) :
    ((r.val : ℤ) + (s.val : ℤ) - ((r + s).val : ℤ)) = 5 * carry5Int r s := by
  unfold carry5Int
  rw [ZMod.val_add]
  have h := Nat.div_add_mod (r.val + s.val) 5
  omega

lemma carry5_comm (r s : ZMod 5) : carry5 r s = carry5 s r := by
  unfold carry5; rw [add_comm]

lemma carry5_zero_left (s : ZMod 5) : carry5 0 s = 0 := by
  fin_cases s <;> decide

lemma carry5_zero_right (r : ZMod 5) : carry5 r 0 = 0 := by
  fin_cases r <;> decide

lemma carry5_cocycle_1d (a b c d : ZMod 5) :
    b * carry5 c d + a * carry5 (b + c) d + a * carry5 b c
    = (a + b) * carry5 c d + a * carry5 b (c + d) := by
  decide +revert

lemma carry5_neg_sym (a : ZMod 5) :
    a * carry5 (-a) a + (-a) * carry5 a (-a) = 0 := by
  decide +revert

lemma carry5_beta_sym (x a : ZMod 5) :
    a * carry5 x (-a) - x * carry5 a (-a) - a * carry5 (-a) x
    = (-a) * carry5 x a - x * carry5 (-a) a - (-a) * carry5 a x := by
  decide +revert

lemma carry5_twist_dual_1d (a : ZMod 5) :
    (-a) * carry5 (-a) a + (-a) * carry5 (-a) a = 0 → True := fun _ => trivial

lemma carry5_dual_twist_id (a : ZMod 5) :
    (-(-a) * carry5 (-a) a) + (-a * carry5 (-a) a) = 0 := by
  ring

lemma carry5_trace_id (a : ZMod 5) :
    (-a) * carry5 a (-a) - (-a * carry5 (-a) a) = 0 := by
  decide +revert

/-- Determinant of three vectors in `V = (ZMod 5)^3`. -/
def det3 (a b c : V) : ZMod 5 :=
  a 0 * (b 1 * c 2 - b 2 * c 1)
  - a 1 * (b 0 * c 2 - b 2 * c 0)
  + a 2 * (b 0 * c 1 - b 1 * c 0)

lemma det3_zero_1 (b c : V) : det3 0 b c = 0 := by simp [det3]
lemma det3_zero_2 (a c : V) : det3 a 0 c = 0 := by simp [det3]
lemma det3_zero_3 (a b : V) : det3 a b 0 = 0 := by simp [det3]

lemma det3_add_1 (a₁ a₂ b c : V) : det3 (a₁ + a₂) b c = det3 a₁ b c + det3 a₂ b c := by
  simp only [det3, Pi.add_apply]; ring
lemma det3_add_2 (a b₁ b₂ c : V) : det3 a (b₁ + b₂) c = det3 a b₁ c + det3 a b₂ c := by
  simp only [det3, Pi.add_apply]; ring
lemma det3_add_3 (a b c₁ c₂ : V) : det3 a b (c₁ + c₂) = det3 a b c₁ + det3 a b c₂ := by
  simp only [det3, Pi.add_apply]; ring

lemma det3_smul_1 (r : ZMod 5) (a b c : V) : det3 (r • a) b c = r * det3 a b c := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring
lemma det3_smul_2 (r : ZMod 5) (a b c : V) : det3 a (r • b) c = r * det3 a b c := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring
lemma det3_smul_3 (r : ZMod 5) (a b c : V) : det3 a b (r • c) = r * det3 a b c := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring

lemma det3_swap12 (a b c : V) : det3 b a c = -det3 a b c := by simp only [det3]; ring
lemma det3_swap23 (a b c : V) : det3 a c b = -det3 a b c := by simp only [det3]; ring
lemma det3_swap13 (a b c : V) : det3 c b a = -det3 a b c := by simp only [det3]; ring
lemma det3_cyc (a b c : V) : det3 b c a = det3 a b c := by simp only [det3]; ring

lemma det3_self12 (a c : V) : det3 a a c = 0 := by simp only [det3]; ring
lemma det3_self13 (a b : V) : det3 a b a = 0 := by simp only [det3]; ring
lemma det3_self23 (a b : V) : det3 a b b = 0 := by simp only [det3]; ring
lemma det3_neg1 (a b c : V) : det3 (-a) b c = -det3 a b c := by simp only [det3, Pi.neg_apply]; ring
lemma det3_neg2 (a b c : V) : det3 a (-b) c = -det3 a b c := by simp only [det3, Pi.neg_apply]; ring
lemma det3_neg3 (a b c : V) : det3 a b (-c) = -det3 a b c := by simp only [det3, Pi.neg_apply]; ring

/-! ### Cocycles `ω`, `γ`, `g_a`, and all categorical scalar identities -/

/-- Quadratic 3-cocycle exponent `κExp(a, b, c) = ∑_i a_i C_5(b_i, c_i) ∈ ZMod 5`. -/
def κExp (a b c : V) : ZMod 5 := ∑ i : Fin 3, a i * carry5 (b i) (c i)

/-- Full 3-cocycle exponent `ωExp u (a, b, c) = κExp(a, b, c) + u * det3(a, b, c)` (`6⁻¹ = 1` in `ZMod 5`). -/
def ωExp (u : ZMod 5) (a b c : V) : ZMod 5 := κExp a b c + u * det3 a b c

/-- Slant 2-cocycle exponent `γExp u a x y = ωExp u x a y - ωExp u a x y - ωExp u x y a`.
Note that the tensor-product action cocycle `β_x(a, b)` is identical to `γ_x(a, b)`. -/
def γExp (u : ZMod 5) (a x y : V) : ZMod 5 := ωExp u x a y - ωExp u a x y - ωExp u x y a

/-- Normalized 3-cocycle `ω u : V → V → V → ℂ`. -/
noncomputable def ω (u : ZMod 5) (a b c : V) : ℂ := e5 (ωExp u a b c)

/-- Projective multiplier / tensor-action 2-cocycle `γ u a x y : ℂ`. -/
noncomputable def γ (u : ZMod 5) (a x y : V) : ℂ := e5 (γExp u a x y)

/-- Integer phase `g_a(x) = η^{-∑_i [a_i][x_i]}`. -/
noncomputable def ga (a x : V) : ℂ :=
  e25 (- ∑ i : Fin 3, ((a i).val : ℤ) * ((x i).val : ℤ))

/-- Alternating bicharacter `b_a^u(x, y) = ζ^{-(u/2) det(a, x, y)} = ζ^{-3 u det(a, x, y)}`. -/
noncomputable def bu (u : ZMod 5) (a x y : V) : ℂ := e5 (-(3 * u * det3 a x y))

lemma ω_ne_zero (u : ZMod 5) (a b c : V) : ω u a b c ≠ 0 := e5_ne_zero _
lemma γ_ne_zero (u : ZMod 5) (a x y : V) : γ u a x y ≠ 0 := e5_ne_zero _
lemma ga_ne_zero (a x : V) : ga a x ≠ 0 := e25_ne_zero _
lemma bu_ne_zero (u : ZMod 5) (a x y : V) : bu u a x y ≠ 0 := e5_ne_zero _

lemma ga_zero_left (x : V) : ga 0 x = 1 := by simp [ga, e25_zero]
lemma ga_zero_right (a : V) : ga a 0 = 1 := by simp [ga, e25_zero]

lemma ga_pow_five (a : V) : (ga a a) ^ 5 = e5 (-QV a) := by
  unfold ga
  rw [e25_pow_five]
  congr 1
  simp only [QV, dotV, Int.cast_neg, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val]

lemma ga_mul_ga_div (a x y : V) :
    ga a x * ga a y / ga a (x + y) = e5 (-κExp a x y) := by
  unfold ga
  rw [← e25_add, ← e25_sub]
  have hexp :
      (-(∑ i : Fin 3, ((a i).val : ℤ) * ((x i).val : ℤ))
        + -(∑ i : Fin 3, ((a i).val : ℤ) * ((y i).val : ℤ)))
        - -(∑ i : Fin 3, ((a i).val : ℤ) * (((x + y) i).val : ℤ))
      = 5 * (- ∑ i : Fin 3, ((a i).val : ℤ) * carry5Int (x i) (y i)) := by
    rw [mul_neg, Finset.mul_sum]
    have h1 : ∀ i : Fin 3,
        -(((a i).val : ℤ) * ((x i).val : ℤ)) + -(((a i).val : ℤ) * ((y i).val : ℤ))
          - -(((a i).val : ℤ) * (((x + y) i).val : ℤ))
        = -(5 * (((a i).val : ℤ) * carry5Int (x i) (y i))) := by
      intro i
      have hc := carry5Int_eq (x i) (y i)
      simp only [Pi.add_apply]
      linear_combination -((a i).val : ℤ) * hc
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact h1 i
  rw [hexp, e25_five_mul]
  congr 1
  simp only [κExp, carry5, carry5Int, Int.cast_neg, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val]

lemma ωExp_zero_1 (u : ZMod 5) (b c : V) : ωExp u 0 b c = 0 := by
  simp [ωExp, κExp, det3_zero_1]
lemma ωExp_zero_2 (u : ZMod 5) (a c : V) : ωExp u a 0 c = 0 := by
  simp [ωExp, κExp, carry5_zero_left, det3_zero_2]
lemma ωExp_zero_3 (u : ZMod 5) (a b : V) : ωExp u a b 0 = 0 := by
  simp [ωExp, κExp, carry5_zero_right, det3_zero_3]

lemma ω_zero_1 (u : ZMod 5) (b c : V) : ω u 0 b c = 1 := by simp [ω, ωExp_zero_1, e5_zero]
lemma ω_zero_2 (u : ZMod 5) (a c : V) : ω u a 0 c = 1 := by simp [ω, ωExp_zero_2, e5_zero]
lemma ω_zero_3 (u : ZMod 5) (a b : V) : ω u a b 0 = 1 := by simp [ω, ωExp_zero_3, e5_zero]

lemma γExp_zero_1 (u : ZMod 5) (x y : V) : γExp u 0 x y = 0 := by
  simp [γExp, ωExp_zero_1, ωExp_zero_2, ωExp_zero_3]
lemma γExp_zero_2 (u : ZMod 5) (a y : V) : γExp u a 0 y = 0 := by
  simp [γExp, ωExp_zero_1, ωExp_zero_2]
lemma γExp_zero_3 (u : ZMod 5) (a x : V) : γExp u a x 0 = 0 := by
  simp [γExp, ωExp_zero_2, ωExp_zero_3]

lemma γ_zero_1 (u : ZMod 5) (x y : V) : γ u 0 x y = 1 := by simp [γ, γExp_zero_1, e5_zero]
lemma γ_zero_2 (u : ZMod 5) (a y : V) : γ u a 0 y = 1 := by simp [γ, γExp_zero_2, e5_zero]
lemma γ_zero_3 (u : ZMod 5) (a x : V) : γ u a x 0 = 1 := by simp [γ, γExp_zero_3, e5_zero]

lemma ωExp_cocycle (u : ZMod 5) (a b c d : V) :
    ωExp u b c d + ωExp u a (b + c) d + ωExp u a b c
    = ωExp u (a + b) c d + ωExp u a b (c + d) := by
  have hκ : κExp b c d + κExp a (b + c) d + κExp a b c
      = κExp (a + b) c d + κExp a b (c + d) := by
    simp only [κExp, ← Finset.sum_add_distrib, Pi.add_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact carry5_cocycle_1d (a i) (b i) (c i) (d i)
  have hdet : det3 b c d + det3 a (b + c) d + det3 a b c
      = det3 (a + b) c d + det3 a b (c + d) := by
    rw [det3_add_2, det3_add_1, det3_add_3]; ring
  unfold ωExp
  linear_combination hκ + u * hdet

lemma ω_cocycle (u : ZMod 5) (a b c d : V) :
    ω u b c d * ω u a (b + c) d * ω u a b c
    = ω u (a + b) c d * ω u a b (c + d) := by
  simp only [ω, ← e5_add]
  congr 1
  exact ωExp_cocycle u a b c d

lemma γExp_eq (u : ZMod 5) (a x y : V) :
    γExp u a x y = -κExp a x y - 3 * u * det3 a x y := by
  unfold γExp ωExp κExp
  have h1 : ∑ i : Fin 3, x i * carry5 (a i) (y i)
      = ∑ i : Fin 3, x i * carry5 (y i) (a i) :=
    Finset.sum_congr rfl fun i _ => by rw [carry5_comm]
  have hd1 : det3 x a y = -det3 a x y := det3_swap12 a x y
  have hd2 : det3 x y a = det3 a x y := det3_cyc a x y
  linear_combination h1 + u * hd1 - u * hd2

lemma γ_eq_ga_bu (u : ZMod 5) (a x y : V) :
    γ u a x y = (ga a x * ga a y / ga a (x + y)) * bu u a x y := by
  rw [ga_mul_ga_div]
  unfold γ bu
  rw [← e5_add, γExp_eq]
  congr 1; ring

lemma γExp_cocycle (u : ZMod 5) (a x y z : V) :
    γExp u a x y + γExp u a (x + y) z = γExp u a y z + γExp u a x (y + z) := by
  have h1 := ωExp_cocycle u a x y z
  have h2 := ωExp_cocycle u x a y z
  have h3 := ωExp_cocycle u x y a z
  have h4 := ωExp_cocycle u x y z a
  unfold γExp
  rw [add_comm a x, add_comm a y, add_comm a z] at *
  linear_combination -h1 + h2 - h3 + h4

lemma γ_cocycle (u : ZMod 5) (a x y z : V) :
    γ u a x y * γ u a (x + y) z = γ u a y z * γ u a x (y + z) := by
  simp only [γ, ← e5_add]
  congr 1
  exact γExp_cocycle u a x y z

lemma γExp_bicharacter (u : ZMod 5) (a x y : V) :
    γExp u a x y - γExp u a y x = -u * det3 a x y := by
  rw [γExp_eq, γExp_eq]
  have hκ : κExp a x y = κExp a y x :=
    Finset.sum_congr rfl fun i _ => by rw [carry5_comm]
  have hd : det3 a y x = -det3 a x y := det3_swap23 a x y
  have h5 : (6 : ZMod 5) = 1 := by decide
  linear_combination -hκ + 3 * u * hd - u * det3 a x y * h5

lemma γExp_comm_self (u : ZMod 5) (a x : V) :
    γExp u a a x = γExp u a x a := by
  have h := γExp_bicharacter u a a x
  rw [det3_self12, mul_zero] at h
  exact sub_eq_zero.mp h

lemma γ_comm_self (u : ZMod 5) (a x : V) : γ u a a x = γ u a x a := by
  unfold γ; rw [γExp_comm_self]

/-- Tensor-product action compatibility: `ρ_{X⊗Y}(x) ρ_{X⊗Y}(y) = γ_{a+b}(x, y) ρ_{X⊗Y}(x+y)`. -/
lemma γExp_tensor_compat (u : ZMod 5) (a b x y : V) :
    γExp u x a b + γExp u y a b + γExp u a x y + γExp u b x y
    = γExp u (a + b) x y + γExp u (x + y) a b := by
  rw [γExp_eq, γExp_eq, γExp_eq, γExp_eq, γExp_eq, γExp_eq]
  have hκ1 : κExp (a + b) x y = κExp a x y + κExp b x y := by
    simp only [κExp, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hκ2 : κExp (x + y) a b = κExp x a b + κExp y a b := by
    simp only [κExp, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hd1 : det3 x a b = det3 a b x := (det3_cyc x a b).symm
  have hd2 : det3 y a b = det3 a b y := (det3_cyc y a b).symm
  have hd3 : det3 (a + b) x y = det3 a x y + det3 b x y := det3_add_1 a b x y
  have hd4 : det3 (x + y) a b = det3 x a b + det3 y a b := det3_add_1 x y a b
  linear_combination hκ1 + hκ2 + 3 * u * hd3 + 3 * u * hd4

lemma γ_tensor_compat (u : ZMod 5) (a b x y : V) :
    γ u x a b * γ u y a b * γ u a x y * γ u b x y
    = γ u (a + b) x y * γ u (x + y) a b := by
  simp only [γ, ← e5_add]
  congr 1
  exact γExp_tensor_compat u a b x y

/-- Braiding intertwines `ρ(c)`. -/
lemma γExp_braid_intertwine (u : ZMod 5) (a b c : V) :
    γExp u c b a + γExp u b c a = γExp u c a b + γExp u b a c := by
  rw [γExp_eq, γExp_eq, γExp_eq, γExp_eq]
  have hκ1 : κExp c b a = κExp c a b :=
    Finset.sum_congr rfl fun i _ => by rw [carry5_comm]
  have hκ2 : κExp b c a = κExp b a c :=
    Finset.sum_congr rfl fun i _ => by rw [carry5_comm]
  have hd1 : det3 c b a = -det3 c a b := det3_swap23 c a b
  have hd2 : det3 b c a = det3 c a b := by rw [det3_cyc, det3_cyc]
  have hd3 : det3 b a c = -det3 c a b := by rw [det3_swap12, det3_cyc, det3_cyc]
  linear_combination -hκ1 - hκ2 - 3 * u * hd1 - 3 * u * hd2 + 3 * u * hd3

lemma γ_braid_intertwine (u : ZMod 5) (a b c : V) :
    γ u c b a * γ u b c a = γ u c a b * γ u b a c := by
  simp only [γ, ← e5_add]
  congr 1
  exact γExp_braid_intertwine u a b c

/-- Hexagon 1 identity: `ω(a,b,c) * γ(a,b,c) * ω(b,c,a) = ω(b,a,c)`. -/
lemma ωExp_hexagon_fwd (u : ZMod 5) (a b c : V) :
    ωExp u a b c + γExp u a b c + ωExp u b c a = ωExp u b a c := by
  unfold γExp; ring

lemma ω_hexagon_fwd (u : ZMod 5) (a b c : V) :
    ω u a b c * γ u a b c * ω u b c a = ω u b a c := by
  simp only [ω, γ, ← e5_add]
  congr 1
  exact ωExp_hexagon_fwd u a b c

/-- Hexagon 2 identity: `-ω(a,b,c) - ω(c,a,b) = γ(c,a,b) - ω(a,c,b)`. -/
lemma ωExp_hexagon_rev (u : ZMod 5) (a b c : V) :
    -ωExp u a b c - ωExp u c a b = γExp u c a b - ωExp u a c b := by
  unfold γExp; ring

lemma ω_hexagon_rev (u : ZMod 5) (a b c : V) :
    (ω u a b c)⁻¹ * (ω u c a b)⁻¹ = γ u c a b * (ω u a c b)⁻¹ := by
  simp only [ω, γ, ← e5_neg, ← e5_add]
  congr 1
  have h := ωExp_hexagon_rev u a b c
  linear_combination h

/-- Zigzag dual compatibility: `ω(a,-a,a) + ω(-a,a,-a) = 0`. -/
lemma ωExp_neg_sym (u : ZMod 5) (a : V) :
    ωExp u a (-a) a + ωExp u (-a) a (-a) = 0 := by
  unfold ωExp κExp
  rw [det3_self13, det3_self13, mul_zero, add_zero, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  simpa [Pi.neg_apply] using carry5_neg_sym (a i)

lemma ω_neg_sym (u : ZMod 5) (a : V) : ω u a (-a) a * ω u (-a) a (-a) = 1 := by
  simp only [ω, ← e5_add, ωExp_neg_sym, e5_zero]

/-- Symmetry `γ(x, a, -a) = γ(x, -a, a)`. -/
lemma γExp_neg_sym (u : ZMod 5) (x a : V) :
    γExp u x a (-a) = γExp u x (-a) a := by
  rw [γExp_eq, γExp_eq]
  have hκ : κExp x a (-a) = κExp x (-a) a :=
    Finset.sum_congr rfl fun i _ => by rw [carry5_comm]
  have hd1 : det3 x a (-a) = 0 := by rw [det3_neg3, det3_self23, neg_zero]
  have hd2 : det3 x (-a) a = 0 := by rw [det3_neg2, det3_self23, neg_zero]
  rw [hκ, hd1, hd2]

lemma γ_neg_sym (u : ZMod 5) (x a : V) : γ u x a (-a) = γ u x (-a) a := by
  unfold γ; rw [γExp_neg_sym]

/-- Dual projective representation cocycle identity. -/
lemma γExp_dual_compat (u : ZMod 5) (a x y : V) :
    -γExp u x (-a) a - γExp u y (-a) a - γExp u a x y
    = γExp u (-a) x y - γExp u (x + y) (-a) a := by
  have h := γExp_tensor_compat u (-a) a x y
  rw [neg_add_cancel, γExp_zero_1, zero_add] at h
  linear_combination -h

lemma γ_dual_compat (u : ZMod 5) (a x y : V) :
    (γ u x (-a) a)⁻¹ * (γ u y (-a) a)⁻¹ * (γ u a x y)⁻¹
    = γ u (-a) x y * (γ u (x + y) (-a) a)⁻¹ := by
  simp only [γ, ← e5_neg, ← e5_add]
  congr 1
  have h := γExp_dual_compat u a x y
  linear_combination h

/-- Helper relating `γ(a, -x, -y)` to `γ(a, x, y)` and `γ(a, x, -x)`. -/
lemma γExp_inv_mul (u : ZMod 5) (a x y : V) :
    -γExp u a x (-x) - γExp u a y (-y) + γExp u a (-y) (-x)
    = -γExp u a x y - γExp u a (x + y) (-(x + y)) := by
  have h4 := γExp_cocycle u a (-y) (-x) (x + y)
  have h7 : (-x) + (x + y) = y := by abel
  have h8 : (-y) + (-x) = -(x + y) := by abel
  rw [h7, h8] at h4
  have h12 : γExp u a (-y) y = γExp u a y (-y) := by
    have := γExp_bicharacter u a (-y) y
    rw [det3_neg2, det3_self23, neg_zero, mul_zero] at this
    exact sub_eq_zero.mp this
  have h13 : γExp u a (-(x + y)) (x + y) = γExp u a (x + y) (-(x + y)) := by
    have := γExp_bicharacter u a (-(x + y)) (x + y)
    rw [det3_neg2, det3_self23, neg_zero, mul_zero] at this
    exact sub_eq_zero.mp this
  have h15 := γExp_cocycle u a x (-x) (x + y)
  rw [add_neg_cancel, γExp_zero_2, add_zero, h7] at h15
  linear_combination h4 - h15 + h12 - h13

/-- Ribbon twist tensor identity: `γ(a + b, a, b) = γ(a, b, a) + γ(b, a, b)`. -/
lemma γExp_twist_tensor (u : ZMod 5) (a b : V) :
    γExp u (a + b) a b = γExp u a b a + γExp u b a b := by
  rw [γExp_eq, γExp_eq, γExp_eq]
  have hκ : κExp (a + b) a b = κExp a b a + κExp b a b := by
    simp only [κExp, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [carry5_comm]
  have hd1 : det3 (a + b) a b = 0 := by rw [det3_add_1, det3_self12, det3_self13, add_zero]
  have hd2 : det3 a b a = 0 := det3_self13 a b
  have hd3 : det3 b a b = 0 := det3_self13 b a
  rw [hκ, hd1, hd2, hd3]; ring

lemma γ_twist_tensor (u : ZMod 5) (a b : V) :
    γ u (a + b) a b = γ u a b a * γ u b a b := by
  simp only [γ, ← e5_add]
  congr 1
  exact γExp_twist_tensor u a b

/-- Ribbon twist rightDual identity: `γ(-a, -a, a) + γ(a, -a, a) = 0`. -/
lemma γExp_twist_rightDual (u : ZMod 5) (a : V) :
    γExp u (-a) (-a) a + γExp u a (-a) a = 0 := by
  rw [γExp_eq, γExp_eq]
  have hκ : κExp (-a) (-a) a + κExp a (-a) a = 0 := by
    simp only [κExp, Pi.neg_apply, neg_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  have hd1 : det3 (-a) (-a) a = 0 := det3_self12 (-a) a
  have hd2 : det3 a (-a) a = 0 := det3_self13 a (-a)
  rw [hd1, hd2]; linear_combination -hκ

lemma γ_twist_rightDual (u : ZMod 5) (a : V) :
    γ u (-a) (-a) a * γ u a (-a) a = 1 := by
  simp only [γ, ← e5_add, γExp_twist_rightDual, e5_zero]

/-- Ribbon trace factor identity: `ω(-a, a, -a) = γ(a, -a, a)`. -/
lemma ωExp_eq_γExp_trace (u : ZMod 5) (a : V) :
    ωExp u (-a) a (-a) = γExp u a (-a) a := by
  rw [γExp_eq]
  unfold ωExp κExp
  have hd1 : det3 (-a) a (-a) = 0 := det3_self13 (-a) a
  have hd2 : det3 a (-a) a = 0 := det3_self13 a (-a)
  rw [hd1, hd2, mul_zero, mul_zero, add_zero, sub_zero]
  rw [← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := carry5_trace_id (a i)
  simpa [Pi.neg_apply, sub_neg_eq_add] using h

lemma ω_eq_γ_trace (u : ZMod 5) (a : V) :
    ω u (-a) a (-a) = γ u a (-a) a := by
  unfold ω γ; rw [ωExp_eq_γExp_trace]

/-- Borromean alternating cocycle scalar identity:
`ω(b,a,c) + ω(c,b,a) + ω(a,c,b) - ω(b,c,a) - ω(c,a,b) - ω(a,b,c) = -u * det3(a,b,c)`. -/
lemma ωExp_borromean (u : ZMod 5) (a b c : V) :
    ωExp u b a c + ωExp u c b a + ωExp u a c b
    - ωExp u b c a - ωExp u c a b - ωExp u a b c
    = -u * det3 a b c := by
  unfold ωExp κExp
  have h1 : ∑ i : Fin 3, b i * carry5 (a i) (c i) = ∑ i : Fin 3, b i * carry5 (c i) (a i) :=
    Finset.sum_congr rfl fun i _ => by rw [carry5_comm]
  have h2 : ∑ i : Fin 3, c i * carry5 (b i) (a i) = ∑ i : Fin 3, c i * carry5 (a i) (b i) :=
    Finset.sum_congr rfl fun i _ => by rw [carry5_comm]
  have h3 : ∑ i : Fin 3, a i * carry5 (c i) (b i) = ∑ i : Fin 3, a i * carry5 (b i) (c i) :=
    Finset.sum_congr rfl fun i _ => by rw [carry5_comm]
  have hd1 : det3 b a c = -det3 a b c := det3_swap12 a b c
  have hd2 : det3 c b a = -det3 a b c := det3_swap13 a b c
  have hd3 : det3 a c b = -det3 a b c := det3_swap23 a b c
  have hd4 : det3 b c a = det3 a b c := det3_cyc a b c
  have hd5 : det3 c a b = det3 a b c := by rw [det3_cyc, det3_cyc]
  have h5 : (6 : ZMod 5) = 1 := by decide
  linear_combination h1 + h2 + h3 + u * hd1 + u * hd2 + u * hd3 - u * hd4 - u * hd5
    - u * det3 a b c * h5

lemma ω_borromean (u : ZMod 5) (a b c : V) :
    ω u b a c * (ω u b c a)⁻¹ * ω u c b a * (ω u c a b)⁻¹ * ω u a c b * (ω u a b c)⁻¹
    = e5 (-u * det3 a b c) := by
  simp only [ω, ← e5_neg, ← e5_add]
  congr 1
  have h := ωExp_borromean u a b c
  linear_combination h

end ARXIV1805_05736

namespace ARXIV1805_05736

open CategoryTheory CategoryTheory.Limits Finset

/-- Objects of the small Drinfeld center `C u = Z(Vec_V^{ω_u})`:
a `V`-graded coordinate space `Fin (dim a) → ℂ` with a `γ u a`-projective `V`-action. -/
structure Obj (u : ZMod 5) : Type where
  dim : V → ℕ
  ρ : ∀ a : V, V → Matrix (Fin (dim a)) (Fin (dim a)) ℂ
  ρ_zero : ∀ a, ρ a 0 = 1
  ρ_mul : ∀ a x y, ρ a x * ρ a y = γ u a x y • ρ a (x + y)

/-- Morphisms in `C u`: graded linear intertwiners. -/
structure Hom {u : ZMod 5} (X Y : Obj u) : Type where
  toFun : ∀ a : V, Matrix (Fin (Y.dim a)) (Fin (X.dim a)) ℂ
  comm : ∀ a x, toFun a * X.ρ a x = Y.ρ a x * toFun a

lemma Hom.ext {u : ZMod 5} {X Y : Obj u} {f g : Hom X Y} (h : ∀ a, f.toFun a = g.toFun a) :
    f = g := by
  cases f; cases g; congr; funext a; exact h a

/-- Explicit inverse of `X.ρ a x`. -/
lemma Obj.ρ_mul_neg {u : ZMod 5} (X : Obj u) (a x : V) :
    X.ρ a x * ((γ u a x (-x))⁻¹ • X.ρ a (-x)) = 1 := by
  rw [Matrix.mul_smul, X.ρ_mul, add_neg_cancel, X.ρ_zero, smul_smul,
    inv_mul_cancel₀ (γ_ne_zero u a x (-x)), one_smul]

lemma Obj.neg_mul_ρ {u : ZMod 5} (X : Obj u) (a x : V) :
    ((γ u a x (-x))⁻¹ • X.ρ a (-x)) * X.ρ a x = 1 := by
  rw [Matrix.smul_mul, X.ρ_mul, neg_add_cancel, X.ρ_zero, smul_smul]
  have hsym : γ u a (-x) x = γ u a x (-x) := by
    unfold γ; congr 1
    have h := γExp_bicharacter u a (-x) x
    rw [det3_neg2, det3_self23, neg_zero, mul_zero] at h
    exact sub_eq_zero.mp h
  rw [hsym, inv_mul_cancel₀ (γ_ne_zero u a x (-x)), one_smul]

instance instCategoryObj (u : ZMod 5) : Category.{0} (Obj u) where
  Hom X Y := Hom X Y
  id X := ⟨fun _ => 1, fun _ _ => by simp⟩
  comp f g := ⟨fun a => g.toFun a * f.toFun a, fun a x => by
    rw [Matrix.mul_assoc, f.comm, ← Matrix.mul_assoc, g.comm, Matrix.mul_assoc]⟩
  id_comp _ := Hom.ext fun _ => Matrix.mul_one _
  comp_id _ := Hom.ext fun _ => Matrix.one_mul _
  assoc _ _ _ := Hom.ext fun _ => (Matrix.mul_assoc _ _ _).symm

lemma id_toFun {u : ZMod 5} (X : Obj u) (a : V) : (𝟙 X : X ⟶ X).toFun a = 1 := rfl
lemma comp_toFun {u : ZMod 5} {X Y Z : Obj u} (f : X ⟶ Y) (g : Y ⟶ Z) (a : V) :
    (f ≫ g).toFun a = g.toFun a * f.toFun a := rfl

instance instAddCommGroupHom {u : ZMod 5} (X Y : Obj u) : AddCommGroup (X ⟶ Y) where
  zero := ⟨fun _ => 0, fun _ _ => by simp⟩
  add f g := ⟨fun a => f.toFun a + g.toFun a, fun a x => by
    rw [Matrix.add_mul, Matrix.mul_add, f.comm, g.comm]⟩
  neg f := ⟨fun a => -f.toFun a, fun a x => by
    rw [Matrix.neg_mul, Matrix.mul_neg, f.comm]⟩
  sub f g := ⟨fun a => f.toFun a - g.toFun a, fun a x => by
    rw [Matrix.sub_mul, Matrix.mul_sub, f.comm, g.comm]⟩
  nsmul n f := ⟨fun a => n • f.toFun a, fun a x => by
    rw [Matrix.smul_mul, Matrix.mul_smul, f.comm]⟩
  zsmul n f := ⟨fun a => n • f.toFun a, fun a x => by
    rw [Matrix.smul_mul, Matrix.mul_smul, f.comm]⟩
  add_assoc _ _ _ := Hom.ext fun _ => add_assoc _ _ _
  zero_add _ := Hom.ext fun _ => zero_add _
  add_zero _ := Hom.ext fun _ => add_zero _
  add_comm _ _ := Hom.ext fun _ => add_comm _ _
  neg_add_cancel _ := Hom.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := Hom.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := Hom.ext fun _ => zero_nsmul _
  nsmul_succ _ _ := Hom.ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := Hom.ext fun _ => zero_zsmul _
  zsmul_succ' n f := Hom.ext fun a => by
    change ((n.succ : ℤ) • f.toFun a) = (n : ℤ) • f.toFun a + f.toFun a
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n f := Hom.ext fun a => by
    change (Int.negSucc n • f.toFun a) = -(((n.succ : ℤ)) • f.toFun a)
    rw [Int.negSucc_eq, neg_zsmul]; rfl

lemma zero_toFun {u : ZMod 5} {X Y : Obj u} (a : V) : (0 : X ⟶ Y).toFun a = 0 := rfl
lemma add_toFun {u : ZMod 5} {X Y : Obj u} (f g : X ⟶ Y) (a : V) :
    (f + g).toFun a = f.toFun a + g.toFun a := rfl
lemma neg_toFun {u : ZMod 5} {X Y : Obj u} (f : X ⟶ Y) (a : V) :
    (-f).toFun a = -f.toFun a := rfl
lemma sub_toFun {u : ZMod 5} {X Y : Obj u} (f g : X ⟶ Y) (a : V) :
    (f - g).toFun a = f.toFun a - g.toFun a := rfl

lemma sum_toFun {u : ZMod 5} {X Y : Obj u} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (a : V) :
    (∑ i ∈ s, f i).toFun a = ∑ i ∈ s, (f i).toFun a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_toFun]
  | insert i s hi ih => rw [Finset.sum_insert hi, add_toFun, ih, Finset.sum_insert hi]

instance instPreadditiveObj (u : ZMod 5) : Preadditive (Obj u) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ _ _ _ := Hom.ext fun _ => Matrix.mul_add _ _ _
  comp_add _ _ _ _ _ _ := Hom.ext fun _ => Matrix.add_mul _ _ _

instance instModuleHom {u : ZMod 5} (X Y : Obj u) : Module ℂ (X ⟶ Y) where
  smul c f := ⟨fun a => c • f.toFun a, fun a x => by
    rw [Matrix.smul_mul, Matrix.mul_smul, f.comm]⟩
  one_smul _ := Hom.ext fun _ => one_smul ℂ _
  mul_smul c₁ c₂ _ := Hom.ext fun _ => mul_smul c₁ c₂ _
  smul_zero c := Hom.ext fun _ => smul_zero c
  smul_add c _ _ := Hom.ext fun _ => smul_add c _ _
  add_smul c₁ c₂ _ := Hom.ext fun _ => add_smul c₁ c₂ _
  zero_smul _ := Hom.ext fun _ => zero_smul ℂ _

lemma smul_toFun {u : ZMod 5} {X Y : Obj u} (c : ℂ) (f : X ⟶ Y) (a : V) :
    (c • f).toFun a = c • f.toFun a := rfl

instance instLinearObj (u : ZMod 5) : Linear ℂ (Obj u) where
  homModule := instModuleHom
  smul_comp _ _ _ c _ _ := Hom.ext fun _ => Matrix.mul_smul _ c _
  comp_smul _ _ _ _ c _ := Hom.ext fun _ => Matrix.smul_mul c _ _

/-- Hom-spaces are finite-dimensional over `ℂ`. -/
lemma hom_finiteDimensional {u : ZMod 5} (X Y : Obj u) : FiniteDimensional ℂ (X ⟶ Y) := by
  let emb : (X ⟶ Y) →ₗ[ℂ] (∀ a : V, Matrix (Fin (Y.dim a)) (Fin (X.dim a)) ℂ) :=
    { toFun := fun f => f.toFun
      map_add' := fun f g => funext fun a => add_toFun f g a
      map_smul' := fun c f => funext fun a => smul_toFun c f a }
  have hinj : Function.Injective emb := fun _ _ h => Hom.ext fun a => congrFun h a
  exact FiniteDimensional.of_injective emb hinj

/-! ### Non-square matrix sum helpers -/

lemma mat_sum_mul {ι : Type*} {m n k : ℕ} (s : Finset ι)
    (A : ι → Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin k) ℂ) :
    (∑ i ∈ s, A i) * B = ∑ i ∈ s, (A i * B) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma mat_mul_sum {ι : Type*} {m n k : ℕ} (s : Finset ι)
    (A : Matrix (Fin m) (Fin n) ℂ) (B : ι → Matrix (Fin n) (Fin k) ℂ) :
    A * (∑ i ∈ s, B i) = ∑ i ∈ s, (A * B i) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-! ### Finite biproducts -/

section Biproducts

variable {u : ZMod 5}

private noncomputable def biprodEquiv {J : Type} [Fintype J] (F : J → Obj u) (a : V) :
    Fin (∑ j : J, (F j).dim a) ≃ Σ j : J, Fin ((F j).dim a) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private noncomputable def ιMat {J : Type} [Fintype J] [DecidableEq J] (F : J → Obj u)
    (j : J) (a : V) : Matrix (Fin (∑ i : J, (F i).dim a)) (Fin ((F j).dim a)) ℂ :=
  Matrix.of fun p k =>
    if biprodEquiv F a p = ⟨j, k⟩ then 1 else 0

private noncomputable def πMat {J : Type} [Fintype J] [DecidableEq J] (F : J → Obj u)
    (j : J) (a : V) : Matrix (Fin ((F j).dim a)) (Fin (∑ i : J, (F i).dim a)) ℂ :=
  Matrix.of fun k q =>
    if biprodEquiv F a q = ⟨j, k⟩ then 1 else 0

private lemma πMat_mul_ιMat_self {J : Type} [Fintype J] [DecidableEq J] (F : J → Obj u)
    (j : J) (a : V) : πMat F j a * ιMat F j a = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, Matrix.one_apply]
  let p₀ := (biprodEquiv F a).symm ⟨j, k⟩
  rw [Finset.sum_eq_single p₀]
  · simp [πMat, ιMat, p₀]
  · intro p _ hp
    have hne : biprodEquiv F a p ≠ ⟨j, k⟩ := fun h =>
      hp ((biprodEquiv F a).injective (by simpa [p₀] using h))
    simp [πMat, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma πMat_mul_ιMat_ne {J : Type} [Fintype J] [DecidableEq J] (F : J → Obj u)
    {i j : J} (hij : i ≠ j) (a : V) : πMat F j a * ιMat F i a = 0 := by
  ext k k'
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [πMat, ιMat, Matrix.of_apply]
  split_ifs with h1 h2
  · have h3 : (⟨j, k⟩ : Σ r : J, Fin ((F r).dim a)) = ⟨i, k'⟩ := h1.symm.trans h2
    exact absurd (congrArg Sigma.fst h3).symm hij
  · simp
  · simp
  · simp

private lemma sum_ιMat_mul_πMat {J : Type} [Fintype J] [DecidableEq J] (F : J → Obj u) (a : V) :
    ∑ j : J, ιMat F j a * πMat F j a = 1 := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]
  let j₀ := (biprodEquiv F a p).1
  let k₀ := (biprodEquiv F a p).2
  have hp₀ : biprodEquiv F a p = ⟨j₀, k₀⟩ := rfl
  rw [Finset.sum_eq_single j₀]
  · rw [Finset.sum_eq_single k₀]
    · simp only [ιMat, πMat, Matrix.of_apply, hp₀, ite_true, one_mul]
      by_cases h : p = q
      · subst h; simp [hp₀]
      · have hne : biprodEquiv F a q ≠ ⟨j₀, k₀⟩ := fun heq =>
          h ((biprodEquiv F a).injective (hp₀.trans heq.symm))
        simp [h, hne]
    · intro k _ hk
      have hne : biprodEquiv F a p ≠ ⟨j₀, k⟩ := by
        rw [hp₀]; intro heq; exact hk (eq_of_heq (Sigma.mk.inj heq).2).symm
      simp [ιMat, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : biprodEquiv F a p ≠ ⟨j, k⟩ := by
      rw [hp₀]; intro heq; exact hj (congrArg Sigma.fst heq).symm
    simp [ιMat, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete biproduct object of a finite family `F : J → Obj u`. -/
noncomputable def biprodObj {J : Type} [Fintype J] [DecidableEq J] (F : J → Obj u) : Obj u where
  dim a := ∑ j : J, (F j).dim a
  ρ a x := ∑ j : J, ιMat F j a * (F j).ρ a x * πMat F j a
  ρ_zero a := by
    simp only [Obj.ρ_zero, Matrix.mul_one]
    exact sum_ιMat_mul_πMat F a
  ρ_mul a x y := by
    rw [mat_sum_mul]
    have hterm : ∀ i : J,
        (ιMat F i a * (F i).ρ a x * πMat F i a) *
          (∑ j : J, ιMat F j a * (F j).ρ a y * πMat F j a)
        = ιMat F i a * ((F i).ρ a x * (F i).ρ a y) * πMat F i a := by
      intro i
      rw [mat_mul_sum]
      refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_).trans ?_
      · intro j _ hji
        calc ιMat F i a * (F i).ρ a x * πMat F i a * (ιMat F j a * (F j).ρ a y * πMat F j a)
            = ιMat F i a * (F i).ρ a x * (πMat F i a * ιMat F j a) * (F j).ρ a y * πMat F j a := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [πMat_mul_ιMat_ne F hji, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      · calc ιMat F i a * (F i).ρ a x * πMat F i a * (ιMat F i a * (F i).ρ a y * πMat F i a)
            = ιMat F i a * (F i).ρ a x * (πMat F i a * ιMat F i a) * (F i).ρ a y * πMat F i a := by
              simp only [Matrix.mul_assoc]
          _ = ιMat F i a * ((F i).ρ a x * (F i).ρ a y) * πMat F i a := by
              rw [πMat_mul_ιMat_self, Matrix.mul_one, Matrix.mul_assoc (ιMat F i a)]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(F i).ρ_mul, Matrix.mul_smul, Matrix.smul_mul]

noncomputable def biprodι {J : Type} [Fintype J] [DecidableEq J] (F : J → Obj u) (j : J) :
    F j ⟶ biprodObj F where
  toFun := ιMat F j
  comm a x := by
    change ιMat F j a * (F j).ρ a x =
      (∑ i : J, ιMat F i a * (F i).ρ a x * πMat F i a) * ιMat F j a
    rw [mat_sum_mul]
    symm
    refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) ?_).trans ?_
    · intro i _ hij
      rw [Matrix.mul_assoc, πMat_mul_ιMat_ne F (Ne.symm hij), Matrix.mul_zero]
    · rw [Matrix.mul_assoc, πMat_mul_ιMat_self, Matrix.mul_one]

noncomputable def biprodπ {J : Type} [Fintype J] [DecidableEq J] (F : J → Obj u) (j : J) :
    biprodObj F ⟶ F j where
  toFun := πMat F j
  comm a x := by
    change πMat F j a * (∑ i : J, ιMat F i a * (F i).ρ a x * πMat F i a) =
      (F j).ρ a x * πMat F j a
    rw [mat_mul_sum]
    refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) ?_).trans ?_
    · intro i _ hij
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, πMat_mul_ιMat_ne F hij,
        Matrix.zero_mul, Matrix.zero_mul]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, πMat_mul_ιMat_self, Matrix.one_mul]

lemma biprodι_comp_biprodπ_self {J : Type} [Fintype J] [DecidableEq J] (F : J → Obj u) (j : J) :
    biprodι F j ≫ biprodπ F j = 𝟙 (F j) :=
  Hom.ext fun a => πMat_mul_ιMat_self F j a

lemma biprodι_comp_biprodπ_ne {J : Type} [Fintype J] [DecidableEq J] (F : J → Obj u)
    {i j : J} (hij : i ≠ j) : biprodι F i ≫ biprodπ F j = 0 :=
  Hom.ext fun a => πMat_mul_ιMat_ne F hij a

lemma sum_biprodπ_comp_biprodι {J : Type} [Fintype J] [DecidableEq J] (F : J → Obj u) :
    ∑ j : J, biprodπ F j ≫ biprodι F j = 𝟙 (biprodObj F) :=
  Hom.ext fun a => by rw [sum_toFun]; exact sum_ιMat_mul_πMat F a

instance instHasBiproduct (u : ZMod 5) {J : Type} [Fintype J] (F : J → Obj u) :
    HasBiproduct F := by
  classical
  refine ⟨⟨{
    pt := biprodObj F
    π := biprodπ F
    ι := biprodι F
    ι_π := fun i j => by
      by_cases h : i = j
      · subst h; simpa using biprodι_comp_biprodπ_self F i
      · rw [dif_neg h]; exact biprodι_comp_biprodπ_ne F h
  }, {
    isLimit := {
      lift := fun c => ∑ j : J, c.π.app ⟨j⟩ ≫ biprodι F j
      fac := fun c ⟨j⟩ => by
        change (∑ i : J, c.π.app ⟨i⟩ ≫ biprodι F i) ≫ biprodπ F j = c.π.app ⟨j⟩
        rw [Preadditive.sum_comp, Finset.sum_eq_single j]
        · rw [Category.assoc, biprodι_comp_biprodπ_self]
          exact Category.comp_id (c.π.app ⟨j⟩)
        · intro i _ hij
          rw [Category.assoc, biprodι_comp_biprodπ_ne F hij, comp_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      uniq := fun c m hm => by
        let m' : c.pt ⟶ biprodObj F := m
        change m' = ∑ j : J, c.π.app ⟨j⟩ ≫ biprodι F j
        refine Hom.ext fun a => ?_
        rw [sum_toFun]
        let M : Matrix (Fin (∑ i : J, (F i).dim a)) (Fin (c.pt.dim a)) ℂ := m'.toFun a
        change M = ∑ j : J, (c.π.app ⟨j⟩ ≫ biprodι F j).toFun a
        have h1 : M = (∑ j : J, ιMat F j a * πMat F j a) * M := by
          rw [sum_ιMat_mul_πMat, Matrix.one_mul]
        rw [h1, mat_sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [comp_toFun, Matrix.mul_assoc]
        have hmj : πMat F j a * M = (c.π.app ⟨j⟩).toFun a :=
          congrArg (fun h : c.pt ⟶ F j => h.toFun a) (hm ⟨j⟩)
        exact congrArg (ιMat F j a * ·) hmj
    }
    isColimit := {
      desc := fun c => ∑ j : J, biprodπ F j ≫ c.ι.app ⟨j⟩
      fac := fun c ⟨j⟩ => by
        change biprodι F j ≫ (∑ i : J, biprodπ F i ≫ c.ι.app ⟨i⟩) = c.ι.app ⟨j⟩
        rw [Preadditive.comp_sum, Finset.sum_eq_single j]
        · rw [← Category.assoc, biprodι_comp_biprodπ_self]
          exact Category.id_comp (c.ι.app ⟨j⟩)
        · intro i _ hij
          rw [← Category.assoc, biprodι_comp_biprodπ_ne F (Ne.symm hij), zero_comp]
        · intro h; exact absurd (Finset.mem_univ _) h
      uniq := fun c m hm => by
        let m' : biprodObj F ⟶ c.pt := m
        change m' = ∑ j : J, biprodπ F j ≫ c.ι.app ⟨j⟩
        refine Hom.ext fun a => ?_
        rw [sum_toFun]
        let M : Matrix (Fin (c.pt.dim a)) (Fin (∑ i : J, (F i).dim a)) ℂ := m'.toFun a
        change M = ∑ j : J, (biprodπ F j ≫ c.ι.app ⟨j⟩).toFun a
        have h1 : M = M * (∑ j : J, ιMat F j a * πMat F j a) := by
          rw [sum_ιMat_mul_πMat, Matrix.mul_one]
        rw [h1, mat_mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [comp_toFun, ← Matrix.mul_assoc]
        have hmj : M * ιMat F j a = (c.ι.app ⟨j⟩).toFun a :=
          congrArg (fun h : F j ⟶ c.pt => h.toFun a) (hm ⟨j⟩)
        exact congrArg (· * πMat F j a) hmj
    }
  }⟩⟩

instance instHasFiniteBiproducts (u : ZMod 5) : HasFiniteBiproducts (Obj u) where
  out _ := { has_biproduct := fun F => instHasBiproduct u F }

end Biproducts

/-! ### Subobjects, quotients, kernels, cokernels, and `Abelian` -/

section AbelianStructure

variable {u : ZMod 5}

/-- Matrix of a linear map between standard coordinate spaces `Fin n → ℂ`. -/
noncomputable def matOfLin {m n : ℕ} (L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    Matrix (Fin m) (Fin n) ℂ :=
  LinearMap.toMatrix' L

lemma mulVecLin_matOfLin {m n : ℕ} (L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    (matOfLin L).mulVecLin = L :=
  LinearMap.toMatrix'.symm_apply_apply L

lemma matOfLin_mulVecLin_apply {m n : ℕ} (L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (v : Fin n → ℂ) :
    (matOfLin L).mulVecLin v = L v :=
  congrArg (fun f => f v) (mulVecLin_matOfLin L)

lemma matOfLin_mulVecLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    matOfLin M.mulVecLin = M :=
  LinearMap.toMatrix'.apply_symm_apply M

lemma matOfLin_comp {m n k : ℕ} (L₁ : (Fin k → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (L₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    matOfLin (L₂.comp L₁) = matOfLin L₂ * matOfLin L₁ :=
  LinearMap.toMatrix'_comp L₂ L₁

lemma matOfLin_id (n : ℕ) : matOfLin (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = 1 :=
  LinearMap.toMatrix'_id

lemma matOfLin_zero (m n : ℕ) : matOfLin (0 : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) = 0 :=
  map_zero LinearMap.toMatrix'

lemma matOfLin_smul {m n : ℕ} (c : ℂ) (L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    matOfLin (c • L) = c • matOfLin L :=
  map_smul LinearMap.toMatrix' c L

lemma matrix_ext_mulVec {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ}
    (h : ∀ v : Fin n → ℂ, A.mulVecLin v = B.mulVecLin v) : A = B := by
  rw [← matOfLin_mulVecLin A, ← matOfLin_mulVecLin B]
  congr 1
  exact LinearMap.ext h

private noncomputable def subObjEquiv {X : Obj u}
    (S : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ)) (a : V) :
    S a ≃ₗ[ℂ] (Fin (Module.finrank ℂ (S a)) → ℂ) :=
  (Module.finBasis ℂ (S a)).equivFun

private def subObjAct (X : Obj u)
    (S : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ))
    (hS : ∀ a x v, v ∈ S a → (X.ρ a x).mulVec v ∈ S a) (a x : V) :
    S a →ₗ[ℂ] S a where
  toFun v := ⟨(X.ρ a x).mulVec v.1, hS a x v.1 v.2⟩
  map_add' v w := Subtype.ext (by
    change (X.ρ a x).mulVec (v.1 + w.1) = (X.ρ a x).mulVec v.1 + (X.ρ a x).mulVec w.1
    exact Matrix.mulVec_add _ _ _)
  map_smul' c v := Subtype.ext (by
    change (X.ρ a x).mulVec (c • v.1) = c • (X.ρ a x).mulVec v.1
    exact Matrix.mulVec_smul _ _ _)

/-- Given a family of `ρ`-invariant subspaces `S a ≤ (Fin (X.dim a) → ℂ)`, construct the
coordinate subobject `subObj X S : Obj u` together with its monomorphic inclusion. -/
noncomputable def subObj (X : Obj u)
    (S : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ))
    (hS : ∀ a x v, v ∈ S a → (X.ρ a x).mulVec v ∈ S a) : Obj u where
  dim a := Module.finrank ℂ (S a)
  ρ a x := matOfLin ((subObjEquiv S a).toLinearMap.comp
    ((subObjAct X S hS a x).comp (subObjEquiv S a).symm.toLinearMap))
  ρ_zero a := by
    have h0 : subObjAct X S hS a 0 = LinearMap.id := by
      apply LinearMap.ext; intro ⟨v, hv⟩
      apply Subtype.ext
      simp [subObjAct, X.ρ_zero]
    rw [h0, LinearMap.id_comp]
    have hid : (subObjEquiv S a).toLinearMap.comp (subObjEquiv S a).symm.toLinearMap =
        LinearMap.id := by
      apply LinearMap.ext; intro v; simp
    rw [hid, matOfLin_id]
  ρ_mul a x y := by
    rw [← matOfLin_comp]
    have hcomp :
        (((subObjEquiv S a).toLinearMap.comp
            ((subObjAct X S hS a x).comp (subObjEquiv S a).symm.toLinearMap)).comp
          ((subObjEquiv S a).toLinearMap.comp
            ((subObjAct X S hS a y).comp (subObjEquiv S a).symm.toLinearMap)))
        = γ u a x y • ((subObjEquiv S a).toLinearMap.comp
            ((subObjAct X S hS a (x + y)).comp (subObjEquiv S a).symm.toLinearMap)) := by
      apply LinearMap.ext; intro v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
      have hact : subObjAct X S hS a x (subObjAct X S hS a y ((subObjEquiv S a).symm v)) =
          γ u a x y • subObjAct X S hS a (x + y) ((subObjEquiv S a).symm v) := by
        apply Subtype.ext
        change (X.ρ a x).mulVec ((X.ρ a y).mulVec ((subObjEquiv S a).symm v).1) =
          γ u a x y • (X.ρ a (x + y)).mulVec ((subObjEquiv S a).symm v).1
        rw [Matrix.mulVec_mulVec, X.ρ_mul, Matrix.smul_mulVec]
      rw [hact, map_smul]
    rw [hcomp, matOfLin_smul]

noncomputable def subObjIncl (X : Obj u)
    (S : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ))
    (hS : ∀ a x v, v ∈ S a → (X.ρ a x).mulVec v ∈ S a) :
    subObj X S hS ⟶ X where
  toFun a := matOfLin ((S a).subtype.comp (subObjEquiv S a).symm.toLinearMap)
  comm a x := by
    change matOfLin ((S a).subtype.comp (subObjEquiv S a).symm.toLinearMap) *
        matOfLin ((subObjEquiv S a).toLinearMap.comp
          ((subObjAct X S hS a x).comp (subObjEquiv S a).symm.toLinearMap)) =
      X.ρ a x * matOfLin ((S a).subtype.comp (subObjEquiv S a).symm.toLinearMap)
    apply matrix_ext_mulVec; intro v
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.comp_apply,
      mulVecLin_matOfLin, mulVecLin_matOfLin]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      Submodule.coe_subtype]
    rfl

lemma subObjIncl_mulVecLin (X : Obj u)
    (S : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ))
    (hS : ∀ a x v, v ∈ S a → (X.ρ a x).mulVec v ∈ S a) (a : V) :
    ((subObjIncl X S hS).toFun a).mulVecLin =
      (S a).subtype.comp (subObjEquiv S a).symm.toLinearMap :=
  mulVecLin_matOfLin _

lemma subObjIncl_injective (X : Obj u)
    (S : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ))
    (hS : ∀ a x v, v ∈ S a → (X.ρ a x).mulVec v ∈ S a) (a : V) :
    Function.Injective ((subObjIncl X S hS).toFun a).mulVecLin := by
  rw [subObjIncl_mulVecLin]
  exact Subtype.val_injective.comp (subObjEquiv S a).symm.injective

lemma subObjIncl_range (X : Obj u)
    (S : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ))
    (hS : ∀ a x v, v ∈ S a → (X.ρ a x).mulVec v ∈ S a) (a : V) :
    LinearMap.range ((subObjIncl X S hS).toFun a).mulVecLin = S a := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    rw [subObjIncl_mulVecLin]
    exact ((subObjEquiv S a).symm w).2
  · intro hv
    refine ⟨subObjEquiv S a ⟨v, hv⟩, ?_⟩
    rw [subObjIncl_mulVecLin]
    change ((subObjEquiv S a).symm ((subObjEquiv S a) ⟨v, hv⟩)).1 = v
    rw [LinearEquiv.symm_apply_apply]

private noncomputable def quotObjEquiv {Y : Obj u}
    (R : ∀ a : V, Submodule ℂ (Fin (Y.dim a) → ℂ)) (a : V) :
    ((Fin (Y.dim a) → ℂ) ⧸ R a) ≃ₗ[ℂ]
      (Fin (Module.finrank ℂ ((Fin (Y.dim a) → ℂ) ⧸ R a)) → ℂ) :=
  (Module.finBasis ℂ ((Fin (Y.dim a) → ℂ) ⧸ R a)).equivFun

private def quotObjAct (Y : Obj u)
    (R : ∀ a : V, Submodule ℂ (Fin (Y.dim a) → ℂ))
    (hR : ∀ a x v, v ∈ R a → (Y.ρ a x).mulVec v ∈ R a) (a x : V) :
    ((Fin (Y.dim a) → ℂ) ⧸ R a) →ₗ[ℂ] ((Fin (Y.dim a) → ℂ) ⧸ R a) :=
  Submodule.mapQ (R a) (R a) (Y.ρ a x).mulVecLin (fun v hv => hR a x v hv)

/-- Given a family of `ρ`-invariant subspaces `R a ≤ (Fin (Y.dim a) → ℂ)`, construct the
coordinate quotient object `quotObj Y R : Obj u` together with its epimorphic projection. -/
noncomputable def quotObj (Y : Obj u)
    (R : ∀ a : V, Submodule ℂ (Fin (Y.dim a) → ℂ))
    (hR : ∀ a x v, v ∈ R a → (Y.ρ a x).mulVec v ∈ R a) : Obj u where
  dim a := Module.finrank ℂ ((Fin (Y.dim a) → ℂ) ⧸ R a)
  ρ a x := matOfLin ((quotObjEquiv R a).toLinearMap.comp
    ((quotObjAct Y R hR a x).comp (quotObjEquiv R a).symm.toLinearMap))
  ρ_zero a := by
    have h0 : quotObjAct Y R hR a 0 = LinearMap.id := by
      apply Submodule.linearMap_qext (R a)
      apply LinearMap.ext; intro v
      simp [quotObjAct, Y.ρ_zero]
    rw [h0, LinearMap.id_comp]
    have hid : (quotObjEquiv R a).toLinearMap.comp (quotObjEquiv R a).symm.toLinearMap =
        LinearMap.id := by
      apply LinearMap.ext; intro v; simp
    rw [hid, matOfLin_id]
  ρ_mul a x y := by
    rw [← matOfLin_comp]
    have hcomp :
        (((quotObjEquiv R a).toLinearMap.comp
            ((quotObjAct Y R hR a x).comp (quotObjEquiv R a).symm.toLinearMap)).comp
          ((quotObjEquiv R a).toLinearMap.comp
            ((quotObjAct Y R hR a y).comp (quotObjEquiv R a).symm.toLinearMap)))
        = γ u a x y • ((quotObjEquiv R a).toLinearMap.comp
            ((quotObjAct Y R hR a (x + y)).comp (quotObjEquiv R a).symm.toLinearMap)) := by
      have hact : (quotObjAct Y R hR a x).comp (quotObjAct Y R hR a y) =
          γ u a x y • quotObjAct Y R hR a (x + y) := by
        apply Submodule.linearMap_qext (R a)
        apply LinearMap.ext; intro v
        change (R a).mkQ ((Y.ρ a x).mulVec ((Y.ρ a y).mulVec v)) =
          γ u a x y • (R a).mkQ ((Y.ρ a (x + y)).mulVec v)
        rw [Matrix.mulVec_mulVec, Y.ρ_mul, Matrix.smul_mulVec, map_smul]
      apply LinearMap.ext; intro v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
      have hv := congrArg (fun L => L ((quotObjEquiv R a).symm v)) hact
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hv
      rw [hv, map_smul]
    rw [hcomp, matOfLin_smul]

noncomputable def quotObjProj (Y : Obj u)
    (R : ∀ a : V, Submodule ℂ (Fin (Y.dim a) → ℂ))
    (hR : ∀ a x v, v ∈ R a → (Y.ρ a x).mulVec v ∈ R a) :
    Y ⟶ quotObj Y R hR where
  toFun a := matOfLin ((quotObjEquiv R a).toLinearMap.comp (R a).mkQ)
  comm a x := by
    change matOfLin ((quotObjEquiv R a).toLinearMap.comp (R a).mkQ) * Y.ρ a x =
      matOfLin ((quotObjEquiv R a).toLinearMap.comp
        ((quotObjAct Y R hR a x).comp (quotObjEquiv R a).symm.toLinearMap)) *
      matOfLin ((quotObjEquiv R a).toLinearMap.comp (R a).mkQ)
    apply matrix_ext_mulVec; intro v
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.comp_apply,
      mulVecLin_matOfLin, mulVecLin_matOfLin]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    rfl

lemma quotObjProj_mulVecLin (Y : Obj u)
    (R : ∀ a : V, Submodule ℂ (Fin (Y.dim a) → ℂ))
    (hR : ∀ a x v, v ∈ R a → (Y.ρ a x).mulVec v ∈ R a) (a : V) :
    ((quotObjProj Y R hR).toFun a).mulVecLin =
      (quotObjEquiv R a).toLinearMap.comp (R a).mkQ :=
  mulVecLin_matOfLin _

lemma quotObjProj_surjective (Y : Obj u)
    (R : ∀ a : V, Submodule ℂ (Fin (Y.dim a) → ℂ))
    (hR : ∀ a x v, v ∈ R a → (Y.ρ a x).mulVec v ∈ R a) (a : V) :
    Function.Surjective ((quotObjProj Y R hR).toFun a).mulVecLin := by
  rw [quotObjProj_mulVecLin]
  exact (quotObjEquiv R a).surjective.comp (Submodule.mkQ_surjective (R a))

lemma quotObjProj_mulVecLin_apply (Y : Obj u)
    (R : ∀ a : V, Submodule ℂ (Fin (Y.dim a) → ℂ))
    (hR : ∀ a x v, v ∈ R a → (Y.ρ a x).mulVec v ∈ R a) (a : V) (v : Fin (Y.dim a) → ℂ) :
    ((quotObjProj Y R hR).toFun a).mulVecLin v = quotObjEquiv R a ((R a).mkQ v) :=
  matOfLin_mulVecLin_apply _ v

lemma quotObjProj_ker (Y : Obj u)
    (R : ∀ a : V, Submodule ℂ (Fin (Y.dim a) → ℂ))
    (hR : ∀ a x v, v ∈ R a → (Y.ρ a x).mulVec v ∈ R a) (a : V) :
    LinearMap.ker ((quotObjProj Y R hR).toFun a).mulVecLin = R a := by
  ext v
  rw [LinearMap.mem_ker, quotObjProj_mulVecLin_apply]
  change (quotObjEquiv R a) ((R a).mkQ v) = 0 ↔ v ∈ R a
  rw [map_eq_zero_iff _ (quotObjEquiv R a).injective, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

private lemma ker_invariant {X Y : Obj u} (f : X ⟶ Y) (a x : V) (v : Fin (X.dim a) → ℂ)
    (hv : v ∈ LinearMap.ker (f.toFun a).mulVecLin) :
    (X.ρ a x).mulVec v ∈ LinearMap.ker (f.toFun a).mulVecLin := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at hv ⊢
  rw [f.comm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

private lemma range_invariant {X Y : Obj u} (f : X ⟶ Y) (a x : V) (v : Fin (Y.dim a) → ℂ)
    (hv : v ∈ LinearMap.range (f.toFun a).mulVecLin) :
    (Y.ρ a x).mulVec v ∈ LinearMap.range (f.toFun a).mulVecLin := by
  rcases hv with ⟨w, rfl⟩
  refine ⟨(X.ρ a x).mulVec w, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  rw [f.comm]

/-- Kernel of `f` realized as `subObj`. -/
lemma subObj_isKernel {X Y : Obj u} (f : X ⟶ Y) :
    let S := fun a => LinearMap.ker (f.toFun a).mulVecLin
    let hS := ker_invariant f
    ∃ (hf : subObjIncl X S hS ≫ f = 0),
      Nonempty (IsLimit (KernelFork.ofι (subObjIncl X S hS) hf)) := by
  intro S hS
  have hf : subObjIncl X S hS ≫ f = 0 := Hom.ext fun a => by
    apply matrix_ext_mulVec; intro v
    simp only [comp_toFun, zero_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply,
      Matrix.mulVecLin_zero, LinearMap.zero_apply]
    have hmem : ((subObjIncl X S hS).toFun a).mulVecLin v ∈ S a := by
      rw [← subObjIncl_range X S hS a]; exact ⟨v, rfl⟩
    exact hmem
  refine ⟨hf, ⟨KernelFork.IsLimit.ofι _ hf
    (fun {W} g hg =>
      let L : ∀ a, (Fin (W.dim a) → ℂ) →ₗ[ℂ] S a := fun a =>
        { toFun := fun v => ⟨(g.toFun a).mulVec v, by
            have hcomp := congrArg (fun m : W ⟶ Y => (m.toFun a).mulVec v) hg
            simpa [comp_toFun, zero_toFun, S, Matrix.mulVec_mulVec] using hcomp⟩
          map_add' := fun v w => Subtype.ext (by
            change (g.toFun a).mulVec (v + w) = (g.toFun a).mulVec v + (g.toFun a).mulVec w
            exact Matrix.mulVec_add _ _ _)
          map_smul' := fun c v => Subtype.ext (by
            change (g.toFun a).mulVec (c • v) = c • (g.toFun a).mulVec v
            exact Matrix.mulVec_smul _ _ _) }
      { toFun := fun a => matOfLin ((subObjEquiv S a).toLinearMap.comp (L a))
        comm := fun a x => by
          change matOfLin ((subObjEquiv S a).toLinearMap.comp (L a)) * W.ρ a x =
            matOfLin ((subObjEquiv S a).toLinearMap.comp
              ((subObjAct X S hS a x).comp (subObjEquiv S a).symm.toLinearMap)) *
            matOfLin ((subObjEquiv S a).toLinearMap.comp (L a))
          apply matrix_ext_mulVec; intro v
          rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.comp_apply,
            mulVecLin_matOfLin, mulVecLin_matOfLin]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
          congr 1; apply Subtype.ext
          change (g.toFun a).mulVec ((W.ρ a x).mulVec v) = (X.ρ a x).mulVec ((g.toFun a).mulVec v)
          rw [Matrix.mulVec_mulVec, g.comm, ← Matrix.mulVec_mulVec] })
    (fun {W} g hg => Hom.ext fun a => by
      apply matrix_ext_mulVec; intro v
      rw [comp_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply, subObjIncl_mulVecLin]
      change ((S a).subtype.comp (subObjEquiv S a).symm.toLinearMap)
        ((matOfLin _).mulVecLin v) = (g.toFun a).mulVecLin v
      rw [mulVecLin_matOfLin]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
        LinearEquiv.symm_apply_apply]
      rfl)
    (fun {W} g hg m hm => Hom.ext fun a => by
      apply matrix_ext_mulVec; intro v
      apply subObjIncl_injective X S hS a
      have hm' := congrArg (fun h : W ⟶ X => (h.toFun a).mulVecLin v) hm
      simp only [comp_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply] at hm'
      rw [hm', subObjIncl_mulVecLin]
      change (g.toFun a).mulVecLin v =
        ((S a).subtype.comp (subObjEquiv S a).symm.toLinearMap) ((matOfLin _).mulVecLin v)
      rw [mulVecLin_matOfLin]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
        LinearEquiv.symm_apply_apply]
      rfl)⟩⟩

/-- Cokernel of `f` realized as `quotObj`. -/
lemma quotObj_isCokernel {X Y : Obj u} (f : X ⟶ Y) :
    let R := fun a => LinearMap.range (f.toFun a).mulVecLin
    let hR := range_invariant f
    ∃ (hf : f ≫ quotObjProj Y R hR = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ (quotObjProj Y R hR) hf)) := by
  intro R hR
  have hf : f ≫ quotObjProj Y R hR = 0 := Hom.ext fun a => by
    apply matrix_ext_mulVec; intro v
    simp only [comp_toFun, zero_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply,
      Matrix.mulVecLin_zero, LinearMap.zero_apply]
    have hmem : (f.toFun a).mulVecLin v ∈ LinearMap.ker ((quotObjProj Y R hR).toFun a).mulVecLin := by
      rw [quotObjProj_ker]; exact ⟨v, rfl⟩
    exact hmem
  refine ⟨hf, ⟨CokernelCofork.IsColimit.ofπ _ hf
    (fun {W} g hg =>
      have hker : ∀ a, R a ≤ LinearMap.ker (g.toFun a).mulVecLin := by
        rintro a _ ⟨w, rfl⟩
        have hcomp := congrArg (fun m : X ⟶ W => (m.toFun a).mulVec w) hg
        simpa [comp_toFun, zero_toFun, Matrix.mulVec_mulVec] using hcomp
      { toFun := fun a =>
          matOfLin ((Submodule.liftQ (R a) (g.toFun a).mulVecLin (hker a)).comp
            (quotObjEquiv R a).symm.toLinearMap)
        comm := fun a x => by
          change matOfLin ((Submodule.liftQ (R a) (g.toFun a).mulVecLin (hker a)).comp
                (quotObjEquiv R a).symm.toLinearMap) *
              matOfLin ((quotObjEquiv R a).toLinearMap.comp
                ((quotObjAct Y R hR a x).comp (quotObjEquiv R a).symm.toLinearMap)) =
            W.ρ a x * matOfLin ((Submodule.liftQ (R a) (g.toFun a).mulVecLin (hker a)).comp
                (quotObjEquiv R a).symm.toLinearMap)
          apply matrix_ext_mulVec; intro v
          obtain ⟨y, hy⟩ := quotObjProj_surjective Y R hR a v
          rw [quotObjProj_mulVecLin_apply] at hy
          rw [← hy, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul,
            LinearMap.comp_apply, LinearMap.comp_apply,
            matOfLin_mulVecLin_apply, matOfLin_mulVecLin_apply, matOfLin_mulVecLin_apply]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.symm_apply_apply]
          change (g.toFun a).mulVec ((Y.ρ a x).mulVec y) =
            (W.ρ a x).mulVec ((g.toFun a).mulVec y)
          rw [Matrix.mulVec_mulVec, g.comm, ← Matrix.mulVec_mulVec] })
    (fun {W} g hg => Hom.ext fun a => by
      apply matrix_ext_mulVec; intro v
      rw [comp_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply, quotObjProj_mulVecLin_apply]
      change (matOfLin ((Submodule.liftQ (R a) (g.toFun a).mulVecLin _).comp
        (quotObjEquiv R a).symm.toLinearMap)).mulVecLin ((quotObjEquiv R a) ((R a).mkQ v))
        = (g.toFun a).mulVecLin v
      rw [matOfLin_mulVecLin_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
      rfl)
    (fun {W} g hg m hm => Hom.ext fun a => by
      apply matrix_ext_mulVec; intro v
      obtain ⟨y, hy⟩ := quotObjProj_surjective Y R hR a v
      have hm' := congrArg (fun h : Y ⟶ W => (h.toFun a).mulVecLin y) hm
      simp only [comp_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply, hy] at hm'
      rw [hm', ← hy, quotObjProj_mulVecLin_apply]
      change (g.toFun a).mulVecLin y =
        (matOfLin ((Submodule.liftQ (R a) (g.toFun a).mulVecLin _).comp
          (quotObjEquiv R a).symm.toLinearMap)).mulVecLin ((quotObjEquiv R a) ((R a).mkQ y))
      rw [matOfLin_mulVecLin_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
      rfl)⟩⟩

instance instHasKernel (u : ZMod 5) {X Y : Obj u} (f : X ⟶ Y) : HasKernel f := by
  obtain ⟨hf, ⟨hlim⟩⟩ := subObj_isKernel f
  exact ⟨⟨KernelFork.ofι _ hf, hlim⟩⟩

instance instHasCokernel (u : ZMod 5) {X Y : Obj u} (f : X ⟶ Y) : HasCokernel f := by
  obtain ⟨hf, ⟨hcolim⟩⟩ := quotObj_isCokernel f
  exact ⟨⟨CokernelCofork.ofπ _ hf, hcolim⟩⟩

instance instHasKernels (u : ZMod 5) : HasKernels (Obj u) :=
  ⟨fun f => instHasKernel u f⟩

instance instHasCokernels (u : ZMod 5) : HasCokernels (Obj u) :=
  ⟨fun f => instHasCokernel u f⟩

lemma mono_iff_injective {X Y : Obj u} (f : X ⟶ Y) :
    Mono f ↔ ∀ a : V, Function.Injective (f.toFun a).mulVecLin := by
  constructor
  · intro hmono a
    rw [← LinearMap.ker_eq_bot]
    let S := fun b => LinearMap.ker (f.toFun b).mulVecLin
    let hS := ker_invariant f
    have hcomp : subObjIncl X S hS ≫ f = 0 ≫ f := by
      rw [zero_comp]
      exact (subObj_isKernel f).choose
    have hzero : subObjIncl X S hS = 0 := hmono.right_cancellation _ _ hcomp
    have hrange : LinearMap.range ((subObjIncl X S hS).toFun a).mulVecLin = ⊥ := by
      rw [hzero, zero_toFun, Matrix.mulVecLin_zero, LinearMap.range_zero]
    rw [subObjIncl_range] at hrange
    exact hrange
  · intro hinj
    refine ⟨fun {Z} g₁ g₂ h => Hom.ext fun a => matrix_ext_mulVec fun v => ?_⟩
    have hv := congrArg (fun m : Z ⟶ Y => (m.toFun a).mulVecLin v) h
    simp only [comp_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply] at hv
    exact hinj a hv

lemma epi_iff_surjective {X Y : Obj u} (f : X ⟶ Y) :
    Epi f ↔ ∀ a : V, Function.Surjective (f.toFun a).mulVecLin := by
  constructor
  · intro hepi a
    rw [← LinearMap.range_eq_top]
    let R := fun b => LinearMap.range (f.toFun b).mulVecLin
    let hR := range_invariant f
    have hcomp : f ≫ quotObjProj Y R hR = f ≫ 0 := by
      rw [comp_zero]
      exact (quotObj_isCokernel f).choose
    have hzero : quotObjProj Y R hR = 0 := hepi.left_cancellation _ _ hcomp
    have hker : LinearMap.ker ((quotObjProj Y R hR).toFun a).mulVecLin = ⊤ := by
      rw [hzero, zero_toFun, Matrix.mulVecLin_zero, LinearMap.ker_zero]
    rw [quotObjProj_ker] at hker
    exact hker
  · intro hsurj
    refine ⟨fun {Z} g₁ g₂ h => Hom.ext fun a => matrix_ext_mulVec fun v => ?_⟩
    obtain ⟨w, rfl⟩ := hsurj a v
    have hw := congrArg (fun m : X ⟶ Z => (m.toFun a).mulVecLin w) h
    simp only [comp_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply] at hw
    exact hw

lemma isIso_iff_bijective {X Y : Obj u} (f : X ⟶ Y) :
    IsIso f ↔ ∀ a : V, Function.Bijective (f.toFun a).mulVecLin := by
  constructor
  · intro h a
    refine ⟨(mono_iff_injective f).mp inferInstance a,
      (epi_iff_surjective f).mp inferInstance a⟩
  · intro hbij
    let e : ∀ a, (Fin (X.dim a) → ℂ) ≃ₗ[ℂ] (Fin (Y.dim a) → ℂ) :=
      fun a => LinearEquiv.ofBijective (f.toFun a).mulVecLin (hbij a)
    let g : Y ⟶ X :=
      { toFun := fun a => matOfLin (e a).symm.toLinearMap
        comm := fun a x => matrix_ext_mulVec fun v => (hbij a).1 <| by
          simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, mulVecLin_matOfLin,
            LinearEquiv.coe_toLinearMap]
          have hfe : ∀ w, (f.toFun a).mulVecLin ((e a).symm w) = w := fun w => (e a).apply_symm_apply w
          have hfcomm : (f.toFun a).mulVecLin ((X.ρ a x).mulVecLin ((e a).symm v))
              = (Y.ρ a x).mulVecLin ((f.toFun a).mulVecLin ((e a).symm v)) := by
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, f.comm]
          rw [hfe, hfcomm, hfe] }
    refine ⟨⟨g, Hom.ext fun a => matrix_ext_mulVec fun v => ?_,
      Hom.ext fun a => matrix_ext_mulVec fun v => ?_⟩⟩
    · rw [comp_toFun, id_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_one,
        LinearMap.id_apply]
      change (matOfLin (e a).symm.toLinearMap).mulVecLin ((f.toFun a).mulVecLin v) = v
      rw [mulVecLin_matOfLin]
      exact (e a).symm_apply_apply v
    · rw [comp_toFun, id_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_one,
        LinearMap.id_apply]
      change (f.toFun a).mulVecLin ((matOfLin (e a).symm.toLinearMap).mulVecLin v) = v
      rw [mulVecLin_matOfLin]
      exact (e a).apply_symm_apply v

instance instIsNormalMonoCategory (u : ZMod 5) : IsNormalMonoCategory (Obj u) where
  normalMonoOfMono {X Y} f hmono := by
    have hinj := (mono_iff_injective f).mp hmono
    let R := fun a => LinearMap.range (f.toFun a).mulVecLin
    let hR := range_invariant f
    let g := quotObjProj Y R hR
    have hfg : f ≫ g = 0 := (quotObj_isCokernel f).choose
    let e : ∀ a, (Fin (X.dim a) → ℂ) ≃ₗ[ℂ] R a :=
      fun a => LinearEquiv.ofInjective (f.toFun a).mulVecLin (hinj a)
    refine ⟨{
      Z := quotObj Y R hR
      g := g
      w := hfg
      isLimit := KernelFork.IsLimit.ofι f hfg
        (fun {W} k hk =>
          have hmem : ∀ a v, (k.toFun a).mulVec v ∈ R a := fun a v => by
            have hv := congrArg (fun m : W ⟶ quotObj Y R hR => (m.toFun a).mulVec v) hk
            have hm : (k.toFun a).mulVec v ∈ LinearMap.ker (g.toFun a).mulVecLin := by
              simpa [comp_toFun, zero_toFun, Matrix.mulVec_mulVec] using hv
            rwa [quotObjProj_ker] at hm
          { toFun := fun a =>
              let L : (Fin (W.dim a) → ℂ) →ₗ[ℂ] R a :=
                { toFun := fun v => ⟨(k.toFun a).mulVec v, hmem a v⟩
                  map_add' := fun v w => Subtype.ext (by
                    change (k.toFun a).mulVec (v + w) = (k.toFun a).mulVec v + (k.toFun a).mulVec w
                    exact Matrix.mulVec_add _ _ _)
                  map_smul' := fun c v => Subtype.ext (by
                    change (k.toFun a).mulVec (c • v) = c • (k.toFun a).mulVec v
                    exact Matrix.mulVec_smul _ _ _) }
              matOfLin ((e a).symm.toLinearMap.comp L)
            comm := fun a x => matrix_ext_mulVec fun v => hinj a <| by
              simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, mulVecLin_matOfLin,
                LinearEquiv.coe_toLinearMap]
              have hfe : ∀ z : R a, (f.toFun a).mulVecLin ((e a).symm z) = z.1 :=
                fun z => congrArg Subtype.val ((e a).apply_symm_apply z)
              have hfcomm : ∀ w, (f.toFun a).mulVecLin ((X.ρ a x).mulVecLin w)
                  = (Y.ρ a x).mulVecLin ((f.toFun a).mulVecLin w) := fun w => by
                simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, f.comm]
              rw [hfe, hfcomm, hfe]
              simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
                Matrix.mulVec_mulVec, k.comm] })
        (fun {W} k hk => Hom.ext fun a => matrix_ext_mulVec fun v => by
          simp only [comp_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply, mulVecLin_matOfLin,
            LinearEquiv.coe_toLinearMap]
          exact congrArg Subtype.val ((e a).apply_symm_apply ⟨(k.toFun a).mulVec v, _⟩))
        (fun {W} k hk m hm => Hom.ext fun a => matrix_ext_mulVec fun v => hinj a <| by
          have hm' := congrArg (fun h : W ⟶ Y => (h.toFun a).mulVecLin v) hm
          simp only [comp_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply] at hm'
          rw [hm', mulVecLin_matOfLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          exact (congrArg Subtype.val ((e a).apply_symm_apply ⟨(k.toFun a).mulVec v, _⟩)).symm)
    }⟩

instance instIsNormalEpiCategory (u : ZMod 5) : IsNormalEpiCategory (Obj u) where
  normalEpiOfEpi {X Y} f hepi := by
    have hsurj := (epi_iff_surjective f).mp hepi
    let S := fun a => LinearMap.ker (f.toFun a).mulVecLin
    let hS := ker_invariant f
    let g := subObjIncl X S hS
    have hgf : g ≫ f = 0 := (subObj_isKernel f).choose
    let e : ∀ a, ((Fin (X.dim a) → ℂ) ⧸ S a) ≃ₗ[ℂ] (Fin (Y.dim a) → ℂ) :=
      fun a => LinearMap.quotKerEquivOfSurjective (f.toFun a).mulVecLin (hsurj a)
    refine ⟨{
      W := subObj X S hS
      g := g
      w := hgf
      isColimit := CokernelCofork.IsColimit.ofπ f hgf
        (fun {Z} k hk =>
          let hker : ∀ a, S a ≤ LinearMap.ker (k.toFun a).mulVecLin := by
            intro a v hv
            rw [← subObjIncl_range X S hS a] at hv
            rcases hv with ⟨w, rfl⟩
            have hcomp := congrArg (fun m : subObj X S hS ⟶ Z => (m.toFun a).mulVecLin w) hk
            simpa [comp_toFun, zero_toFun, Matrix.mulVecLin_mul] using hcomp
          { toFun := fun a =>
              matOfLin ((Submodule.liftQ (S a) (k.toFun a).mulVecLin (hker a)).comp
                (e a).symm.toLinearMap)
            comm := fun a x => matrix_ext_mulVec fun y => by
              obtain ⟨v, rfl⟩ := hsurj a y
              simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, mulVecLin_matOfLin,
                LinearEquiv.coe_toLinearMap]
              have hev : ∀ w, (e a).symm ((f.toFun a).mulVecLin w) = (S a).mkQ w := fun w =>
                (e a).symm_apply_apply ((S a).mkQ w)
              have hfx : (Y.ρ a x).mulVecLin ((f.toFun a).mulVecLin v)
                  = (f.toFun a).mulVecLin ((X.ρ a x).mulVecLin v) := by
                simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, f.comm]
              rw [hfx, hev, hev]
              simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, Matrix.mulVecLin_apply,
                Matrix.mulVec_mulVec, k.comm] })
        (fun {Z} k hk => Hom.ext fun a => matrix_ext_mulVec fun v => by
          simp only [comp_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply, mulVecLin_matOfLin,
            LinearEquiv.coe_toLinearMap]
          have hev : (e a).symm ((f.toFun a).mulVecLin v) = (S a).mkQ v :=
            (e a).symm_apply_apply ((S a).mkQ v)
          rw [hev]; rfl)
        (fun {Z} k hk m hm => Hom.ext fun a => matrix_ext_mulVec fun y => by
          obtain ⟨v, rfl⟩ := hsurj a y
          have hm' := congrArg (fun h : X ⟶ Z => (h.toFun a).mulVecLin v) hm
          simp only [comp_toFun, Matrix.mulVecLin_mul, LinearMap.comp_apply] at hm'
          rw [hm', mulVecLin_matOfLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          have hev : (e a).symm ((f.toFun a).mulVecLin v) = (S a).mkQ v :=
            (e a).symm_apply_apply ((S a).mkQ v)
          rw [hev]; rfl)
    }⟩

instance instAbelianObj (u : ZMod 5) : Abelian (Obj u) where
  has_finite_products := inferInstance
  has_kernels := instHasKernels u
  has_cokernels := instHasCokernels u

end AbelianStructure

end ARXIV1805_05736

namespace ARXIV1805_05736

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory Finset

/-! ### Tensor product coordinates and `tenObj` -/

/-- Pairs `(fst, snd)` in `V × V` with `fst + snd = c`. -/
structure PairSum (c : V) : Type where
  fst : V
  snd : V
  sum_eq : fst + snd = c

lemma PairSum.ext {c : V} {p q : PairSum c} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; simp only [PairSum.mk.injEq]; exact ⟨h1, h2⟩

instance instDecidableEqPairSum (c : V) : DecidableEq (PairSum c) := fun p q =>
  if h1 : p.fst = q.fst then
    if h2 : p.snd = q.snd then isTrue (PairSum.ext h1 h2)
    else isFalse fun h => h2 (congrArg PairSum.snd h)
  else isFalse fun h => h1 (congrArg PairSum.fst h)

/-- Canonical equivalence `V ≃ PairSum c`. -/
def pairSumEquiv (c : V) : V ≃ PairSum c where
  toFun a := ⟨a, c - a, add_sub_cancel a c⟩
  invFun p := p.fst
  left_inv _ := rfl
  right_inv p := PairSum.ext rfl (eq_sub_of_add_eq' p.sum_eq).symm

/-- Noncomputable `Fintype` instance via `Fintype.ofFinite` so `whnf` never expands the 125-term sum. -/
noncomputable instance instFintypePairSum (c : V) : Fintype (PairSum c) :=
  @Fintype.ofFinite (PairSum c) (Finite.of_equiv V (pairSumEquiv c))

lemma mulVec_single_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (j : Fin n) :
    M.mulVec (Pi.single j 1) = fun i => M i j := by
  funext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Helper for evaluating `mulVec` on a matrix product without transparency friction. -/
lemma mulVec_mul_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin k) ℂ) (v : Fin k → ℂ) :
    (A * B).mulVec v = A.mulVec (B.mulVec v) :=
  (Matrix.mulVec_mulVec v A B).symm

/-- Helper for evaluating `mulVec` on a morphism composition `f ≫ g`. -/
lemma comp_mulVec {u : ZMod 5} {X Y Z : Obj u} (f : X ⟶ Y) (g : Y ⟶ Z) (a : V)
    (v : Fin (X.dim a) → ℂ) :
    ((f ≫ g).toFun a).mulVec v = (g.toFun a).mulVec ((f.toFun a).mulVec v) :=
  mulVec_mul_eq (g.toFun a) (f.toFun a) v

lemma id_mulVec {u : ZMod 5} (X : Obj u) (a : V) (v : Fin (X.dim a) → ℂ) :
    ((𝟙 X : X ⟶ X).toFun a).mulVec v = v :=
  Matrix.one_mulVec v

/-- Index type of basis pairs of `X ⊗ Y` in degree `c`. -/
abbrev TenIdx {u : ZMod 5} (X Y : Obj u) (c : V) : Type :=
  Σ p : PairSum c, Fin (X.dim p.fst) × Fin (Y.dim p.snd)

private noncomputable def tenEquivRaw {u : ZMod 5} (X Y : Obj u) (c : V) :
    Fin (∑ p : PairSum c, X.dim p.fst * Y.dim p.snd) ≃ TenIdx X Y c :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Raw matrix entry of `(X ⊗ Y).ρ c x` on `TenIdx X Y c`. -/
private noncomputable def tenρEntry {u : ZMod 5} (X Y : Obj u) (c x : V)
    (sp sq : TenIdx X Y c) : ℂ :=
  if h : sp.1 = sq.1 then
    γ u x sp.1.fst sp.1.snd *
      X.ρ sp.1.fst x sp.2.1 (Fin.cast (congrArg (fun r : PairSum c => X.dim r.fst) h.symm) sq.2.1) *
      Y.ρ sp.1.snd x sp.2.2 (Fin.cast (congrArg (fun r : PairSum c => Y.dim r.snd) h.symm) sq.2.2)
  else 0

private lemma tenρEntry_same {u : ZMod 5} (X Y : Obj u) (c x : V)
    (p : PairSum c) (i₁ i₂ : Fin (X.dim p.fst)) (j₁ j₂ : Fin (Y.dim p.snd)) :
    tenρEntry X Y c x ⟨p, i₁, j₁⟩ ⟨p, i₂, j₂⟩
    = γ u x p.fst p.snd * X.ρ p.fst x i₁ i₂ * Y.ρ p.snd x j₁ j₂ := by
  simp [tenρEntry]

private lemma tenρEntry_ne {u : ZMod 5} (X Y : Obj u) (c x : V)
    {sp sq : TenIdx X Y c} (hne : sp.1 ≠ sq.1) :
    tenρEntry X Y c x sp sq = 0 := by
  simp [tenρEntry, hne]

/-- Tensor product of objects in `C u`. -/
noncomputable def tenObj {u : ZMod 5} (X Y : Obj u) : Obj u where
  dim c := ∑ p : PairSum c, X.dim p.fst * Y.dim p.snd
  ρ c x := Matrix.of fun p q => tenρEntry X Y c x (tenEquivRaw X Y c p) (tenEquivRaw X Y c q)
  ρ_zero c := by
    ext p q
    simp only [Matrix.of_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      rcases hp : tenEquivRaw X Y c p with ⟨p₁, i₁, j₁⟩
      rw [tenρEntry_same, γ_zero_1, X.ρ_zero, Y.ρ_zero, Matrix.one_apply_eq, Matrix.one_apply_eq]
      simp
    · rw [if_neg hpq]
      rcases hp : tenEquivRaw X Y c p with ⟨p₁, i₁, j₁⟩
      rcases hq : tenEquivRaw X Y c q with ⟨p₂, i₂, j₂⟩
      by_cases h12 : p₁ = p₂
      · subst h12
        rw [tenρEntry_same, γ_zero_1, X.ρ_zero, Y.ρ_zero, one_mul]
        have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h => by
          apply hpq; apply (tenEquivRaw X Y c).injective
          rw [hp, hq, h]
        by_cases hi : i₁ = i₂
        · subst hi
          have hj : j₁ ≠ j₂ := fun hj => hne (by rw [hj])
          rw [Matrix.one_apply_ne hj, mul_zero]
        · rw [Matrix.one_apply_ne hi, zero_mul]
      · exact tenρEntry_ne X Y c 0 h12
  ρ_mul c x y := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rcases hp : tenEquivRaw X Y c p with ⟨p₁, i₁, j₁⟩
    rcases hq : tenEquivRaw X Y c q with ⟨p₂, i₂, j₂⟩
    rw [← Equiv.sum_comp (tenEquivRaw X Y c).symm]
    simp only [Equiv.apply_symm_apply]
    by_cases h12 : p₁ = p₂
    · subst h12
      rw [tenρEntry_same, Fintype.sum_sigma, Finset.sum_eq_single p₁]
      · simp only [Fintype.sum_prod_type]
        have hterm : ∀ (i : Fin (X.dim p₁.fst)) (j : Fin (Y.dim p₁.snd)),
            tenρEntry X Y c x ⟨p₁, i₁, j₁⟩ ⟨p₁, i, j⟩ *
              tenρEntry X Y c y ⟨p₁, i, j⟩ ⟨p₁, i₂, j₂⟩
            = (γ u x p₁.fst p₁.snd * γ u y p₁.fst p₁.snd) *
                (X.ρ p₁.fst x i₁ i * X.ρ p₁.fst y i i₂) *
                (Y.ρ p₁.snd x j₁ j * Y.ρ p₁.snd y j j₂) := fun i j => by
          rw [tenρEntry_same, tenρEntry_same]; ring
        simp_rw [hterm]
        have hfact :
            (∑ i : Fin (X.dim p₁.fst), ∑ j : Fin (Y.dim p₁.snd),
              (γ u x p₁.fst p₁.snd * γ u y p₁.fst p₁.snd) *
                (X.ρ p₁.fst x i₁ i * X.ρ p₁.fst y i i₂) *
                (Y.ρ p₁.snd x j₁ j * Y.ρ p₁.snd y j j₂))
            = (γ u x p₁.fst p₁.snd * γ u y p₁.fst p₁.snd) *
                ((X.ρ p₁.fst x * X.ρ p₁.fst y) i₁ i₂) *
                ((Y.ρ p₁.snd x * Y.ρ p₁.snd y) j₁ j₂) := by
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hfact, X.ρ_mul, Y.ρ_mul]
        simp only [Matrix.smul_apply, smul_eq_mul]
        have hcompat := γ_tensor_compat u p₁.fst p₁.snd x y
        rw [p₁.sum_eq] at hcompat
        linear_combination (X.ρ p₁.fst (x + y) i₁ i₂ * Y.ρ p₁.snd (x + y) j₁ j₂) * hcompat
      · intro r _ hr
        refine Finset.sum_eq_zero fun ij _ => ?_
        rw [tenρEntry_ne X Y c x (Ne.symm hr), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [tenρEntry_ne X Y c (x + y) h12, mul_zero]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : p₁ = s.1
      · have h2 : s.1 ≠ p₂ := fun h => h12 (h1.trans h)
        rw [tenρEntry_ne X Y c y h2, mul_zero]
      · rw [tenρEntry_ne X Y c x h1, zero_mul]

/-- Canonical equivalence for `(tenObj X Y).dim c`. -/
noncomputable def tenEquiv {u : ZMod 5} (X Y : Obj u) (c : V) :
    Fin ((tenObj X Y).dim c) ≃ TenIdx X Y c :=
  tenEquivRaw X Y c

/-- Entry of `tvec` evaluated directly on `TenIdx X Y c`. -/
private def tvecRaw {u : ZMod 5} (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (s : TenIdx X Y c) : ℂ :=
  if h : s.1 = ⟨a, b, hab⟩ then
    v (Fin.cast (congrArg (fun p : PairSum c => X.dim p.fst) h) s.2.1) *
    w (Fin.cast (congrArg (fun p : PairSum c => Y.dim p.snd) h) s.2.2)
  else 0

/-- Elementary tensor vector `v ⊗ w` in degree `c = a + b`. -/
noncomputable def tvec {u : ZMod 5} (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) : Fin ((tenObj X Y).dim c) → ℂ :=
  fun q => tvecRaw X Y c a b hab v w (tenEquiv X Y c q)

lemma tvec_single {u : ZMod 5} (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (i : Fin (X.dim a)) (j : Fin (Y.dim b)) :
    tvec X Y c a b hab (Pi.single i 1) (Pi.single j 1)
    = Pi.single ((tenEquiv X Y c).symm ⟨⟨a, b, hab⟩, i, j⟩) 1 := by
  funext q
  unfold tvec
  rcases hq : tenEquiv X Y c q with ⟨p, i', j'⟩
  have hq' : q = (tenEquiv X Y c).symm ⟨p, i', j'⟩ := by
    rw [← hq, Equiv.symm_apply_apply]
  rw [hq']
  simp only [Pi.single_apply, (tenEquiv X Y c).symm.injective.eq_iff]
  unfold tvecRaw
  dsimp only
  by_cases hp : p = ⟨a, b, hab⟩
  · subst hp
    simp only [dite_true, Fin.cast_refl, Pi.single_apply, Sigma.mk.inj_iff, heq_eq_eq,
      true_and, Prod.mk.injEq]
    by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]
  · rw [dif_neg hp]
    have hne : (⟨p, i', j'⟩ : TenIdx X Y c) ≠ ⟨⟨a, b, hab⟩, i, j⟩ :=
      fun h => hp (congrArg Sigma.fst h)
    rw [if_neg hne]

lemma tvec_smul_left {u : ZMod 5} (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (r : ℂ) (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) :
    tvec X Y c a b hab (r • v) w = r • tvec X Y c a b hab v w := by
  funext q; simp only [tvec, tvecRaw, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma tvec_smul_right {u : ZMod 5} (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (r : ℂ) (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) :
    tvec X Y c a b hab v (r • w) = r • tvec X Y c a b hab v w := by
  funext q; simp only [tvec, tvecRaw, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma tvec_add_left {u : ZMod 5} (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (v₁ v₂ : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) :
    tvec X Y c a b hab (v₁ + v₂) w = tvec X Y c a b hab v₁ w + tvec X Y c a b hab v₂ w := by
  funext q; simp only [tvec, tvecRaw, Pi.add_apply]
  split_ifs <;> ring

lemma tvec_add_right {u : ZMod 5} (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (v : Fin (X.dim a) → ℂ) (w₁ w₂ : Fin (Y.dim b) → ℂ) :
    tvec X Y c a b hab v (w₁ + w₂) = tvec X Y c a b hab v w₁ + tvec X Y c a b hab v w₂ := by
  funext q; simp only [tvec, tvecRaw, Pi.add_apply]
  split_ifs <;> ring

lemma tvec_zero_left {u : ZMod 5} (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (w : Fin (Y.dim b) → ℂ) :
    tvec X Y c a b hab 0 w = 0 := by
  funext q; simp [tvec, tvecRaw]

lemma tvec_zero_right {u : ZMod 5} (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (v : Fin (X.dim a) → ℂ) :
    tvec X Y c a b hab v 0 = 0 := by
  funext q; simp [tvec, tvecRaw]

lemma tvec_sum_left {u : ZMod 5} {ι : Type*} (s : Finset ι) (X Y : Obj u)
    (c a b : V) (hab : a + b = c)
    (v : ι → Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) :
    tvec X Y c a b hab (∑ i ∈ s, v i) w = ∑ i ∈ s, tvec X Y c a b hab (v i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tvec_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, tvec_add_left, ih, Finset.sum_insert hi]

lemma tvec_sum_right {u : ZMod 5} {ι : Type*} (s : Finset ι) (X Y : Obj u)
    (c a b : V) (hab : a + b = c)
    (v : Fin (X.dim a) → ℂ) (w : ι → Fin (Y.dim b) → ℂ) :
    tvec X Y c a b hab v (∑ i ∈ s, w i) = ∑ i ∈ s, tvec X Y c a b hab v (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tvec_zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, tvec_add_right, ih, Finset.sum_insert hi]

lemma vec_eq_sum_single {n : ℕ} (v : Fin n → ℂ) :
    v = ∑ i : Fin n, v i • Pi.single i (1 : ℂ) := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

lemma tvec_expand {u : ZMod 5} (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) :
    tvec X Y c a b hab v w =
      ∑ i : Fin (X.dim a), ∑ j : Fin (Y.dim b),
        (v i * w j) • Pi.single ((tenEquiv X Y c).symm ⟨⟨a, b, hab⟩, i, j⟩) 1 := by
  conv_lhs => rw [vec_eq_sum_single v, vec_eq_sum_single w]
  rw [tvec_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tvec_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tvec_smul_left, tvec_smul_right, smul_smul, tvec_single]

/-- Extensionality for matrices whose domain is `(tenObj X Y).dim c`. -/
lemma ten_ext {u : ZMod 5} {X Y : Obj u} {c : V} {m : ℕ}
    {A B : Matrix (Fin m) (Fin ((tenObj X Y).dim c)) ℂ}
    (h : ∀ (a b : V) (hab : a + b = c) (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ),
      A.mulVec (tvec X Y c a b hab v w) = B.mulVec (tvec X Y c a b hab v w)) :
    A = B := by
  ext r q
  let s := tenEquiv X Y c q
  have hq : (tenEquiv X Y c).symm s = q := (tenEquiv X Y c).symm_apply_apply q
  have h1 := congrFun (h s.1.fst s.1.snd s.1.sum_eq (Pi.single s.2.1 1) (Pi.single s.2.2 1)) r
  rw [tvec_single, hq, mulVec_single_one, mulVec_single_one] at h1
  exact h1

/-- Pack a function of `(a, b, hab, i, j)` into a function on `TenIdx X Y c`. -/
private def packTen {u : ZMod 5} {X Y : Obj u} {c : V} {m : ℕ}
    (f : ∀ (a b : V) (_ : a + b = c), Fin (X.dim a) → Fin (Y.dim b) → (Fin m → ℂ))
    (s : TenIdx X Y c) : Fin m → ℂ :=
  f s.1.fst s.1.snd s.1.sum_eq s.2.1 s.2.2

/-- Build a matrix out of `tenObj X Y` from its action on elementary basis pairs. -/
noncomputable def tenMkMat {u : ZMod 5} (X Y : Obj u) (c : V) {m : ℕ}
    (f : ∀ (a b : V) (_ : a + b = c), Fin (X.dim a) → Fin (Y.dim b) → (Fin m → ℂ)) :
    Matrix (Fin m) (Fin ((tenObj X Y).dim c)) ℂ :=
  Matrix.of fun r q => packTen f (tenEquiv X Y c q) r

lemma tenMkMat_mulVec_single {u : ZMod 5} (X Y : Obj u) (c : V) {m : ℕ}
    (f : ∀ (a b : V) (_ : a + b = c), Fin (X.dim a) → Fin (Y.dim b) → (Fin m → ℂ))
    (a b : V) (hab : a + b = c) (i : Fin (X.dim a)) (j : Fin (Y.dim b)) :
    (tenMkMat X Y c f).mulVec (Pi.single ((tenEquiv X Y c).symm ⟨⟨a, b, hab⟩, i, j⟩) 1)
    = f a b hab i j := by
  rw [mulVec_single_one]
  funext r
  unfold tenMkMat
  simp only [Matrix.of_apply]
  rw [Equiv.apply_symm_apply]
  rfl

/-- Action of `tenMkMat` built from a bilinear map `F` on any `tvec`. -/
lemma tenMkMat_mulVec_tvec {u : ZMod 5} (X Y : Obj u) (c : V) {m : ℕ}
    (F : ∀ (a b : V) (_ : a + b = c),
      (Fin (X.dim a) → ℂ) →ₗ[ℂ] (Fin (Y.dim b) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (a b : V) (hab : a + b = c) (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) :
    (tenMkMat X Y c fun a' b' h' i j => F a' b' h' (Pi.single i 1) (Pi.single j 1)).mulVec
      (tvec X Y c a b hab v w)
    = F a b hab v w := by
  rw [tvec_expand]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  conv_rhs => rw [vec_eq_sum_single v, vec_eq_sum_single w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tenMkMat_mulVec_single, smul_smul, mul_comm]

/-- Bilinear constructor helper for `tvec`. -/
noncomputable def tvecBilin {u : ZMod 5} (X Y : Obj u) (c a b : V) (hab : a + b = c) :
    (Fin (X.dim a) → ℂ) →ₗ[ℂ] (Fin (Y.dim b) → ℂ) →ₗ[ℂ] (Fin ((tenObj X Y).dim c) → ℂ) where
  toFun v :=
    { toFun := fun w => tvec X Y c a b hab v w
      map_add' := fun w₁ w₂ => tvec_add_right X Y c a b hab v w₁ w₂
      map_smul' := fun r w => tvec_smul_right X Y c a b hab r v w }
  map_add' v₁ v₂ := LinearMap.ext fun w => tvec_add_left X Y c a b hab v₁ v₂ w
  map_smul' r v := LinearMap.ext fun w => tvec_smul_left X Y c a b hab r v w

lemma tenObj_ρ_tvec {u : ZMod 5} (X Y : Obj u) (c x a b : V) (hab : a + b = c)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) :
    ((tenObj X Y).ρ c x).mulVec (tvec X Y c a b hab v w)
    = γ u x a b • tvec X Y c a b hab ((X.ρ a x).mulVec v) ((Y.ρ b x).mulVec w) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  change ∑ q : Fin ((tenObj X Y).dim c),
      tenρEntry X Y c x (tenEquiv X Y c p) (tenEquiv X Y c q) *
        tvecRaw X Y c a b hab v w (tenEquiv X Y c q)
    = γ u x a b * tvecRaw X Y c a b hab ((X.ρ a x).mulVec v) ((Y.ρ b x).mulVec w) (tenEquiv X Y c p)
  rw [← Equiv.sum_comp (tenEquiv X Y c).symm]
  simp only [Equiv.apply_symm_apply]
  rcases hp : tenEquiv X Y c p with ⟨p₁, i₁, j₁⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨a, b, hab⟩]
  · simp only [Fintype.sum_prod_type]
    by_cases hp1 : p₁ = ⟨a, b, hab⟩
    · subst hp1
      have hterm : ∀ (i : Fin (X.dim a)) (j : Fin (Y.dim b)),
          tenρEntry X Y c x ⟨⟨a, b, hab⟩, i₁, j₁⟩ ⟨⟨a, b, hab⟩, i, j⟩ *
            tvecRaw X Y c a b hab v w ⟨⟨a, b, hab⟩, i, j⟩
          = γ u x a b * (X.ρ a x i₁ i * v i) * (Y.ρ b x j₁ j * w j) := fun i j => by
        rw [tenρEntry_same]; simp only [tvecRaw, dite_true, Fin.cast_refl, id_eq]; ring
      simp_rw [hterm]
      simp only [tvecRaw, dite_true, Fin.cast_refl, id_eq, Matrix.mulVec, dotProduct, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    · simp only [tvecRaw, dif_neg hp1, mul_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [tenρEntry_ne X Y c x hp1, zero_mul]
  · intro r _ hr
    refine Finset.sum_eq_zero fun ij _ => ?_
    simp only [tvecRaw, dif_neg hr, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Tensor morphisms, unit object, associator, unitors, and braiding -/

section MonoidalDefs

variable {u : ZMod 5}

/-- Tensor product of morphisms in `C u`. -/
noncomputable def tenHom {X₁ Y₁ X₂ Y₂ : Obj u} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tenObj X₁ X₂ ⟶ tenObj Y₁ Y₂ where
  toFun c := tenMkMat X₁ X₂ c fun a b hab i j =>
    tvec Y₁ Y₂ c a b hab ((f.toFun a).mulVec (Pi.single i 1))
      ((g.toFun b).mulVec (Pi.single j 1))
  comm c x := ten_ext fun a b hab v w => by
    let F : ∀ (a' b' : V) (_ : a' + b' = c),
        (Fin (X₁.dim a') → ℂ) →ₗ[ℂ] (Fin (X₂.dim b') → ℂ) →ₗ[ℂ] (Fin ((tenObj Y₁ Y₂).dim c) → ℂ) :=
      fun a' b' h' =>
        ((tvecBilin Y₁ Y₂ c a' b' h').compl₂ (g.toFun b').mulVecLin).comp
          (f.toFun a').mulVecLin
    have hfg : ∀ v' w', (tenMkMat X₁ X₂ c fun a' b' h' i j =>
        tvec Y₁ Y₂ c a' b' h' ((f.toFun a').mulVec (Pi.single i 1))
          ((g.toFun b').mulVec (Pi.single j 1))).mulVec (tvec X₁ X₂ c a b hab v' w')
      = tvec Y₁ Y₂ c a b hab ((f.toFun a).mulVec v') ((g.toFun b).mulVec w') :=
      fun v' w' => tenMkMat_mulVec_tvec X₁ X₂ c F a b hab v' w'
    rw [mulVec_mul_eq, mulVec_mul_eq, tenObj_ρ_tvec, Matrix.mulVec_smul,
      hfg, hfg, tenObj_ρ_tvec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f.comm, g.comm,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

lemma tenHom_tvec {X₁ Y₁ X₂ Y₂ : Obj u} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (c a b : V) (hab : a + b = c) (v : Fin (X₁.dim a) → ℂ) (w : Fin (X₂.dim b) → ℂ) :
    ((tenHom f g).toFun c).mulVec (tvec X₁ X₂ c a b hab v w)
    = tvec Y₁ Y₂ c a b hab ((f.toFun a).mulVec v) ((g.toFun b).mulVec w) := by
  let F : ∀ (a' b' : V) (_ : a' + b' = c),
      (Fin (X₁.dim a') → ℂ) →ₗ[ℂ] (Fin (X₂.dim b') → ℂ) →ₗ[ℂ] (Fin ((tenObj Y₁ Y₂).dim c) → ℂ) :=
    fun a' b' h' =>
      ((tvecBilin Y₁ Y₂ c a' b' h').compl₂ (g.toFun b').mulVecLin).comp
        (f.toFun a').mulVecLin
  exact tenMkMat_mulVec_tvec X₁ X₂ c F a b hab v w

/-- Tensor unit object `𝟙_` supported in degree `0` with dimension `1` and trivial action. -/
def unitObj (u : ZMod 5) : Obj u where
  dim a := if a = 0 then 1 else 0
  ρ _ _ := 1
  ρ_zero _ := rfl
  ρ_mul a x y := by
    by_cases ha : a = 0
    · subst ha; rw [γ_zero_1, Matrix.one_mul, one_smul]
    · ext i; simp [ha] at i; exact i.elim0

/-- Unique index in `Fin ((unitObj u).dim 0)`. -/
def unitIdx (u : ZMod 5) : Fin ((unitObj u).dim 0) := ⟨0, by simp [unitObj]⟩

lemma unitIdx_eq {u : ZMod 5} (i : Fin ((unitObj u).dim 0)) : i = unitIdx u := by
  apply Fin.ext
  have hi : i.val < 1 := by simpa [unitObj] using i.isLt
  change i.val = 0
  omega

/-- Canonical basis vector of `(unitObj u)` in degree `0`. -/
def unitVec (u : ZMod 5) : Fin ((unitObj u).dim 0) → ℂ := fun _ => 1

lemma unitVec_eq {u : ZMod 5} (v : Fin ((unitObj u).dim 0) → ℂ) :
    v = v (unitIdx u) • unitVec u := by
  funext i
  rw [unitIdx_eq i]; simp [unitVec]

lemma unitObj_ρ (u : ZMod 5) (a x : V) :
    (unitObj u).ρ a x = (1 : Matrix (Fin ((unitObj u).dim a)) (Fin ((unitObj u).dim a)) ℂ) := rfl

/-- Explicit isomorphism `(unitObj u ⟶ unitObj u) ≃ₗ[ℂ] ℂ`. -/
def unitEndEquiv (u : ZMod 5) : (unitObj u ⟶ unitObj u) ≃ₗ[ℂ] ℂ where
  toFun f := f.toFun 0 (unitIdx u) (unitIdx u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c :=
    { toFun := fun _ => c • 1
      comm := fun a x => by rw [unitObj_ρ, Matrix.mul_one, Matrix.one_mul] }
  left_inv f := Hom.ext fun a => by
    by_cases ha : a = 0
    · subst ha
      ext i j
      rw [unitIdx_eq i, unitIdx_eq j]; simp
    · ext i; simp [unitObj, ha] at i; exact i.elim0
  right_inv c := by simp

lemma unitEndEquiv_id (u : ZMod 5) : unitEndEquiv u (𝟙 (unitObj u)) = 1 := rfl

/-! ### Triple- and quadruple-tensor extensionality, associator, and unitors -/

lemma ten3L_ext {X Y Z : Obj u} {d : V} {m : ℕ}
    {A B : Matrix (Fin m) (Fin ((tenObj (tenObj X Y) Z).dim d)) ℂ}
    (h : ∀ (a b c : V) (h1 : a + b + c = d)
      (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (z : Fin (Z.dim c) → ℂ),
      A.mulVec (tvec (tenObj X Y) Z d (a + b) c h1 (tvec X Y (a + b) a b rfl v w) z) =
      B.mulVec (tvec (tenObj X Y) Z d (a + b) c h1 (tvec X Y (a + b) a b rfl v w) z)) :
    A = B := by
  refine ten_ext fun ab c habc vw z => ?_
  rw [vec_eq_sum_single vw, tvec_sum_left, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tvec_smul_left, Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  rcases hs : tenEquiv X Y ab q with ⟨⟨a, b, hab⟩, i, j⟩
  have hq : (tenEquiv X Y ab).symm ⟨⟨a, b, hab⟩, i, j⟩ = q := by
    rw [← hs, Equiv.symm_apply_apply]
  clear hs
  rw [← hq, ← tvec_single X Y ab a b hab i j]
  subst hab
  exact h a b c habc (Pi.single i 1) (Pi.single j 1) z

lemma ten3R_ext {X Y Z : Obj u} {d : V} {m : ℕ}
    {A B : Matrix (Fin m) (Fin ((tenObj X (tenObj Y Z)).dim d)) ℂ}
    (h : ∀ (a b c : V) (h1 : a + (b + c) = d)
      (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (z : Fin (Z.dim c) → ℂ),
      A.mulVec (tvec X (tenObj Y Z) d a (b + c) h1 v (tvec Y Z (b + c) b c rfl w z)) =
      B.mulVec (tvec X (tenObj Y Z) d a (b + c) h1 v (tvec Y Z (b + c) b c rfl w z))) :
    A = B := by
  refine ten_ext fun a bc habc v wz => ?_
  rw [vec_eq_sum_single wz, tvec_sum_right, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tvec_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  rcases hs : tenEquiv Y Z bc q with ⟨⟨b, c, hbc⟩, j, k⟩
  have hq : (tenEquiv Y Z bc).symm ⟨⟨b, c, hbc⟩, j, k⟩ = q := by
    rw [← hs, Equiv.symm_apply_apply]
  clear hs
  rw [← hq, ← tvec_single Y Z bc b c hbc j k]
  subst hbc
  exact h a b c habc v (Pi.single j 1) (Pi.single k 1)

lemma ten4LL_ext {W X Y Z : Obj u} {e : V} {m : ℕ}
    {A B : Matrix (Fin m) (Fin ((tenObj (tenObj (tenObj W X) Y) Z).dim e)) ℂ}
    (h : ∀ (a b c d : V) (h1 : a + b + c + d = e)
      (w₀ : Fin (W.dim a) → ℂ) (x₀ : Fin (X.dim b) → ℂ)
      (y₀ : Fin (Y.dim c) → ℂ) (z₀ : Fin (Z.dim d) → ℂ),
      A.mulVec (tvec (tenObj (tenObj W X) Y) Z e (a + b + c) d h1
        (tvec (tenObj W X) Y (a + b + c) (a + b) c rfl
          (tvec W X (a + b) a b rfl w₀ x₀) y₀) z₀) =
      B.mulVec (tvec (tenObj (tenObj W X) Y) Z e (a + b + c) d h1
        (tvec (tenObj W X) Y (a + b + c) (a + b) c rfl
          (tvec W X (a + b) a b rfl w₀ x₀) y₀) z₀)) :
    A = B := by
  refine ten3L_ext fun ab c d h1 wx y₀ z₀ => ?_
  rw [vec_eq_sum_single wx, tvec_sum_left, tvec_sum_left, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tvec_smul_left, tvec_smul_left, Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  rcases hs : tenEquiv W X ab q with ⟨⟨a, b, hab⟩, i, j⟩
  have hq : (tenEquiv W X ab).symm ⟨⟨a, b, hab⟩, i, j⟩ = q := by
    rw [← hs, Equiv.symm_apply_apply]
  clear hs
  rw [← hq, ← tvec_single W X ab a b hab i j]
  subst hab
  exact h a b c d h1 (Pi.single i 1) (Pi.single j 1) y₀ z₀

/-- Raw packed action of the associator on `TenIdx X Y ab` and `k : Fin (Z.dim c)`. -/
private noncomputable def assocHomPack (X Y Z : Obj u) (d ab c : V) (habc : ab + c = d)
    (s : TenIdx X Y ab) (k : Fin (Z.dim c)) : Fin ((tenObj X (tenObj Y Z)).dim d) → ℂ :=
  ω u s.1.fst s.1.snd c •
    tvec X (tenObj Y Z) d s.1.fst (s.1.snd + c) (by rw [← add_assoc, s.1.sum_eq, habc])
      (Pi.single s.2.1 1) (tvec Y Z (s.1.snd + c) s.1.snd c rfl (Pi.single s.2.2 1) (Pi.single k 1))

/-- Associator matrix `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`. -/
noncomputable def assocHomMat (X Y Z : Obj u) (d : V) :
    Matrix (Fin ((tenObj X (tenObj Y Z)).dim d)) (Fin ((tenObj (tenObj X Y) Z).dim d)) ℂ :=
  tenMkMat (tenObj X Y) Z d fun ab c habc q k => assocHomPack X Y Z d ab c habc (tenEquiv X Y ab q) k

lemma assocHomMat_tvec (X Y Z : Obj u) (d a b c : V) (h1 : a + b + c = d)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (z : Fin (Z.dim c) → ℂ) :
    (assocHomMat X Y Z d).mulVec
      (tvec (tenObj X Y) Z d (a + b) c h1 (tvec X Y (a + b) a b rfl v w) z)
    = ω u a b c • tvec X (tenObj Y Z) d a (b + c) (by rw [← add_assoc, h1]) v
        (tvec Y Z (b + c) b c rfl w z) := by
  rw [tvec_expand X Y (a + b) a b rfl v w, tvec_sum_left, Matrix.mulVec_sum]
  conv_rhs => rw [vec_eq_sum_single v, vec_eq_sum_single w]
  rw [tvec_sum_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tvec_sum_left, Matrix.mulVec_sum, tvec_sum_left, tvec_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tvec_smul_left, Matrix.mulVec_smul, tvec_smul_left, tvec_smul_left, tvec_smul_right,
    smul_smul, smul_smul]
  conv_rhs => rw [mul_assoc (ω u a b c), mul_comm (ω u a b c), ← smul_smul]
  congr 1
  rw [vec_eq_sum_single z, tvec_sum_right, Matrix.mulVec_sum, tvec_sum_right, tvec_sum_right,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tvec_smul_right, Matrix.mulVec_smul, tvec_smul_right, tvec_smul_right, smul_smul]
  conv_rhs => rw [mul_comm (ω u a b c) (z k), ← smul_smul]
  congr 1
  rw [tvec_single]
  unfold assocHomMat
  rw [tenMkMat_mulVec_single]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- Raw packed action of the inverse associator on `i : Fin (X.dim a)` and `TenIdx Y Z bc`. -/
private noncomputable def assocInvPack (X Y Z : Obj u) (d a bc : V) (habc : a + bc = d)
    (i : Fin (X.dim a)) (s : TenIdx Y Z bc) : Fin ((tenObj (tenObj X Y) Z).dim d) → ℂ :=
  (ω u a s.1.fst s.1.snd)⁻¹ •
    tvec (tenObj X Y) Z d (a + s.1.fst) s.1.snd (by rw [add_assoc, s.1.sum_eq, habc])
      (tvec X Y (a + s.1.fst) a s.1.fst rfl (Pi.single i 1) (Pi.single s.2.1 1)) (Pi.single s.2.2 1)

/-- Inverse associator matrix `X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z`. -/
noncomputable def assocInvMat (X Y Z : Obj u) (d : V) :
    Matrix (Fin ((tenObj (tenObj X Y) Z).dim d)) (Fin ((tenObj X (tenObj Y Z)).dim d)) ℂ :=
  tenMkMat X (tenObj Y Z) d fun a bc habc i q => assocInvPack X Y Z d a bc habc i (tenEquiv Y Z bc q)

lemma assocInvMat_tvec (X Y Z : Obj u) (d a b c : V) (h1 : a + (b + c) = d)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (z : Fin (Z.dim c) → ℂ) :
    (assocInvMat X Y Z d).mulVec
      (tvec X (tenObj Y Z) d a (b + c) h1 v (tvec Y Z (b + c) b c rfl w z))
    = (ω u a b c)⁻¹ • tvec (tenObj X Y) Z d (a + b) c (by rw [add_assoc, h1])
        (tvec X Y (a + b) a b rfl v w) z := by
  rw [tvec_expand Y Z (b + c) b c rfl w z, tvec_sum_right, Matrix.mulVec_sum]
  conv_rhs => rw [vec_eq_sum_single w, vec_eq_sum_single z]
  rw [tvec_sum_right Finset.univ X Y (a + b), tvec_sum_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tvec_sum_right, Matrix.mulVec_sum, tvec_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tvec_smul_right, Matrix.mulVec_smul, tvec_smul_right, tvec_smul_right, tvec_smul_left,
    smul_smul, smul_smul]
  have hsc1 : (ω u a b c)⁻¹ * z k * w j = (w j * z k) * (ω u a b c)⁻¹ := by ring
  conv_rhs => rw [hsc1, ← smul_smul]
  congr 1
  rw [vec_eq_sum_single v, tvec_sum_left, Matrix.mulVec_sum, tvec_sum_left, tvec_sum_left,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tvec_smul_left, Matrix.mulVec_smul, tvec_smul_left, tvec_smul_left, smul_smul]
  conv_rhs => rw [mul_comm (ω u a b c)⁻¹ (v i), ← smul_smul]
  congr 1
  rw [tvec_single]
  unfold assocInvMat
  rw [tenMkMat_mulVec_single]
  simp only [Equiv.apply_symm_apply]
  rfl

noncomputable def assocHom (X Y Z : Obj u) :
    tenObj (tenObj X Y) Z ⟶ tenObj X (tenObj Y Z) where
  toFun := assocHomMat X Y Z
  comm d x := ten3L_ext fun a b c h1 v w z => by
    rw [mulVec_mul_eq, mulVec_mul_eq,
      tenObj_ρ_tvec, tenObj_ρ_tvec, tvec_smul_left, Matrix.mulVec_smul, Matrix.mulVec_smul,
      assocHomMat_tvec, assocHomMat_tvec, Matrix.mulVec_smul, tenObj_ρ_tvec, tenObj_ρ_tvec,
      tvec_smul_right, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    have hcoc := γ_cocycle u x a b c
    linear_combination ω u a b c * hcoc

noncomputable def assocInv (X Y Z : Obj u) :
    tenObj X (tenObj Y Z) ⟶ tenObj (tenObj X Y) Z where
  toFun := assocInvMat X Y Z
  comm d x := ten3R_ext fun a b c h1 v w z => by
    rw [mulVec_mul_eq, mulVec_mul_eq,
      tenObj_ρ_tvec, tenObj_ρ_tvec, tvec_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul,
      assocInvMat_tvec, assocInvMat_tvec, Matrix.mulVec_smul, tenObj_ρ_tvec, tenObj_ρ_tvec,
      tvec_smul_left, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    have hcoc := γ_cocycle u x a b c
    linear_combination -(ω u a b c)⁻¹ * hcoc

lemma assocHom_tvec (X Y Z : Obj u) (d a b c : V) (h1 : a + b + c = d)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (z : Fin (Z.dim c) → ℂ) :
    ((assocHom X Y Z).toFun d).mulVec
      (tvec (tenObj X Y) Z d (a + b) c h1 (tvec X Y (a + b) a b rfl v w) z)
    = ω u a b c • tvec X (tenObj Y Z) d a (b + c) (by rw [← add_assoc, h1]) v
        (tvec Y Z (b + c) b c rfl w z) :=
  assocHomMat_tvec X Y Z d a b c h1 v w z

lemma assocHom_tvec' (X Y Z : Obj u) (d ab a b c : V) (hab : a + b = ab) (h1 : ab + c = d)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (z : Fin (Z.dim c) → ℂ) :
    ((assocHom X Y Z).toFun d).mulVec
      (tvec (tenObj X Y) Z d ab c h1 (tvec X Y ab a b hab v w) z)
    = ω u a b c • tvec X (tenObj Y Z) d a (b + c) (by rw [← add_assoc, hab, h1]) v
        (tvec Y Z (b + c) b c rfl w z) := by
  subst hab; exact assocHom_tvec X Y Z d a b c h1 v w z

lemma assocInv_tvec (X Y Z : Obj u) (d a b c : V) (h1 : a + (b + c) = d)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (z : Fin (Z.dim c) → ℂ) :
    ((assocInv X Y Z).toFun d).mulVec
      (tvec X (tenObj Y Z) d a (b + c) h1 v (tvec Y Z (b + c) b c rfl w z))
    = (ω u a b c)⁻¹ • tvec (tenObj X Y) Z d (a + b) c (by rw [add_assoc, h1])
        (tvec X Y (a + b) a b rfl v w) z :=
  assocInvMat_tvec X Y Z d a b c h1 v w z

lemma assocInv_tvec' (X Y Z : Obj u) (d bc a b c : V) (hbc : b + c = bc) (h1 : a + bc = d)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (z : Fin (Z.dim c) → ℂ) :
    ((assocInv X Y Z).toFun d).mulVec
      (tvec X (tenObj Y Z) d a bc h1 v (tvec Y Z bc b c hbc w z))
    = (ω u a b c)⁻¹ • tvec (tenObj X Y) Z d (a + b) c (by rw [add_assoc, hbc, h1])
        (tvec X Y (a + b) a b rfl v w) z := by
  subst hbc; exact assocInv_tvec X Y Z d a b c h1 v w z

noncomputable def assocIso (X Y Z : Obj u) :
    tenObj (tenObj X Y) Z ≅ tenObj X (tenObj Y Z) where
  hom := assocHom X Y Z
  inv := assocInv X Y Z
  hom_inv_id := Hom.ext fun d => ten3L_ext fun a b c h1 v w z => by
    rw [comp_mulVec, id_mulVec, assocHom_tvec, Matrix.mulVec_smul, assocInv_tvec, smul_smul,
      mul_inv_cancel₀ (ω_ne_zero u a b c), one_smul]
  inv_hom_id := Hom.ext fun d => ten3R_ext fun a b c h1 v w z => by
    rw [comp_mulVec, id_mulVec, assocInv_tvec, Matrix.mulVec_smul, assocHom_tvec, smul_smul,
      inv_mul_cancel₀ (ω_ne_zero u a b c), one_smul]

private lemma unitObj_dim_eq_zero {a : V} (ha : a ≠ 0) : (unitObj u).dim a = 0 :=
  if_neg ha

private noncomputable def leftUnitorMat (X : Obj u) (c : V) :
    Matrix (Fin (X.dim c)) (Fin ((tenObj (unitObj u) X).dim c)) ℂ :=
  tenMkMat (unitObj u) X c fun a b hab i j =>
    if h : a = 0 then
      Pi.single (Fin.cast (congrArg X.dim (by rw [h, zero_add] at hab; exact hab)) j) 1
    else
      (Fin.cast (unitObj_dim_eq_zero h) i).elim0

private lemma leftUnitorMat_tvec (X : Obj u) (b : V) (v : Fin ((unitObj u).dim 0) → ℂ)
    (w : Fin (X.dim b) → ℂ) :
    (leftUnitorMat X b).mulVec (tvec (unitObj u) X b 0 b (zero_add b) v w)
    = v (unitIdx u) • w := by
  rw [tvec_expand, Matrix.mulVec_sum, Finset.sum_eq_single (unitIdx u)]
  · rw [Matrix.mulVec_sum]
    conv_rhs => rw [vec_eq_sum_single w, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul]
    unfold leftUnitorMat
    rw [tenMkMat_mulVec_single, dif_pos rfl, Fin.cast_refl, id_eq, smul_smul]
  · intro i _ hi; exact absurd (unitIdx_eq i) hi
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Left unitor `𝟙_ ⊗ X ≅ X`. -/
noncomputable def leftUnitorHom (X : Obj u) : tenObj (unitObj u) X ⟶ X where
  toFun := leftUnitorMat X
  comm c x := ten_ext fun a b hab v w => by
    by_cases ha : a = 0
    · subst ha
      have hbc : b = c := by simpa using hab
      subst hbc
      rw [mulVec_mul_eq, mulVec_mul_eq, tenObj_ρ_tvec, γ_zero_2, one_smul,
        leftUnitorMat_tvec, leftUnitorMat_tvec, Matrix.mulVec_smul]
      change (Matrix.mulVec (1 : Matrix _ _ ℂ) v) (unitIdx u) • _ = _
      rw [Matrix.one_mulVec]
    · have hv : v = 0 := funext fun i => (Fin.cast (unitObj_dim_eq_zero ha) i).elim0
      subst hv; simp [tvec_zero_left]

lemma leftUnitorHom_tvec (X : Obj u) (b : V) (v : Fin ((unitObj u).dim 0) → ℂ)
    (w : Fin (X.dim b) → ℂ) :
    ((leftUnitorHom X).toFun b).mulVec (tvec (unitObj u) X b 0 b (zero_add b) v w)
    = v (unitIdx u) • w :=
  leftUnitorMat_tvec X b v w

noncomputable def leftUnitorInv (X : Obj u) : X ⟶ tenObj (unitObj u) X where
  toFun b := matOfLin (tvecBilin (unitObj u) X b 0 b (zero_add b) (unitVec u))
  comm b x := matrix_ext_mulVec fun w => by
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.comp_apply,
      matOfLin_mulVecLin_apply, matOfLin_mulVecLin_apply]
    change tvec (unitObj u) X b 0 b (zero_add b) (unitVec u) ((X.ρ b x).mulVec w) =
      ((tenObj (unitObj u) X).ρ b x).mulVec (tvec (unitObj u) X b 0 b (zero_add b) (unitVec u) w)
    rw [tenObj_ρ_tvec, γ_zero_2, one_smul]
    change _ = tvec (unitObj u) X b 0 b (zero_add b) (Matrix.mulVec (1 : Matrix _ _ ℂ) (unitVec u)) _
    rw [Matrix.one_mulVec]

lemma leftUnitorInv_apply (X : Obj u) (b : V) (w : Fin (X.dim b) → ℂ) :
    ((leftUnitorInv X).toFun b).mulVec w = tvec (unitObj u) X b 0 b (zero_add b) (unitVec u) w :=
  matOfLin_mulVecLin_apply _ w

noncomputable def leftUnitorIso (X : Obj u) : tenObj (unitObj u) X ≅ X where
  hom := leftUnitorHom X
  inv := leftUnitorInv X
  hom_inv_id := Hom.ext fun c => ten_ext fun a b hab v w => by
    by_cases ha : a = 0
    · subst ha
      have hbc : b = c := by simpa using hab
      subst hbc
      rw [comp_mulVec, id_mulVec, leftUnitorHom_tvec, Matrix.mulVec_smul, leftUnitorInv_apply,
        ← tvec_smul_left, ← unitVec_eq v]
    · have hv : v = 0 := funext fun i => by simp [unitObj, ha] at i; exact i.elim0
      subst hv; simp [tvec_zero_left]
  inv_hom_id := Hom.ext fun b => matrix_ext_mulVec fun w => by
    change ((leftUnitorInv X ≫ leftUnitorHom X).toFun b).mulVec w =
      ((𝟙 X : X ⟶ X).toFun b).mulVec w
    rw [comp_mulVec, id_mulVec, leftUnitorInv_apply, leftUnitorHom_tvec]
    simp [unitVec]

private noncomputable def rightUnitorMat (X : Obj u) (c : V) :
    Matrix (Fin (X.dim c)) (Fin ((tenObj X (unitObj u)).dim c)) ℂ :=
  tenMkMat X (unitObj u) c fun a b hab i j =>
    if h : b = 0 then
      Pi.single (Fin.cast (congrArg X.dim (by rw [h, add_zero] at hab; exact hab)) i) 1
    else
      (Fin.cast (unitObj_dim_eq_zero h) j).elim0

private lemma rightUnitorMat_tvec (X : Obj u) (a : V) (v : Fin (X.dim a) → ℂ)
    (w : Fin ((unitObj u).dim 0) → ℂ) :
    (rightUnitorMat X a).mulVec (tvec X (unitObj u) a a 0 (add_zero a) v w)
    = w (unitIdx u) • v := by
  rw [tvec_expand, Matrix.mulVec_sum]
  conv_rhs => rw [vec_eq_sum_single v, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_sum, Finset.sum_eq_single (unitIdx u)]
  · rw [Matrix.mulVec_smul]
    unfold rightUnitorMat
    rw [tenMkMat_mulVec_single, dif_pos rfl, Fin.cast_refl, id_eq, smul_smul, mul_comm]
  · intro j _ hj; exact absurd (unitIdx_eq j) hj
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right unitor `X ⊗ 𝟙_ ≅ X`. -/
noncomputable def rightUnitorHom (X : Obj u) : tenObj X (unitObj u) ⟶ X where
  toFun := rightUnitorMat X
  comm c x := ten_ext fun a b hab v w => by
    by_cases hb : b = 0
    · subst hb
      have hac : a = c := by simpa using hab
      subst hac
      rw [mulVec_mul_eq, mulVec_mul_eq, tenObj_ρ_tvec, γ_zero_3, one_smul,
        rightUnitorMat_tvec, rightUnitorMat_tvec, Matrix.mulVec_smul]
      change (Matrix.mulVec (1 : Matrix _ _ ℂ) w) (unitIdx u) • _ = _
      rw [Matrix.one_mulVec]
    · have hw : w = 0 := funext fun j => (Fin.cast (unitObj_dim_eq_zero hb) j).elim0
      subst hw; simp [tvec_zero_right]

lemma rightUnitorHom_tvec (X : Obj u) (a : V) (v : Fin (X.dim a) → ℂ)
    (w : Fin ((unitObj u).dim 0) → ℂ) :
    ((rightUnitorHom X).toFun a).mulVec (tvec X (unitObj u) a a 0 (add_zero a) v w)
    = w (unitIdx u) • v :=
  rightUnitorMat_tvec X a v w

noncomputable def rightUnitorInv (X : Obj u) : X ⟶ tenObj X (unitObj u) where
  toFun a := matOfLin ((tvecBilin X (unitObj u) a a 0 (add_zero a)).flip (unitVec u))
  comm a x := matrix_ext_mulVec fun v => by
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.comp_apply,
      matOfLin_mulVecLin_apply, matOfLin_mulVecLin_apply]
    change tvec X (unitObj u) a a 0 (add_zero a) ((X.ρ a x).mulVec v) (unitVec u) =
      ((tenObj X (unitObj u)).ρ a x).mulVec (tvec X (unitObj u) a a 0 (add_zero a) v (unitVec u))
    rw [tenObj_ρ_tvec, γ_zero_3, one_smul]
    change _ = tvec X (unitObj u) a a 0 (add_zero a) _ (Matrix.mulVec (1 : Matrix _ _ ℂ) (unitVec u))
    rw [Matrix.one_mulVec]

lemma rightUnitorInv_apply (X : Obj u) (a : V) (v : Fin (X.dim a) → ℂ) :
    ((rightUnitorInv X).toFun a).mulVec v = tvec X (unitObj u) a a 0 (add_zero a) v (unitVec u) :=
  matOfLin_mulVecLin_apply _ v

noncomputable def rightUnitorIso (X : Obj u) : tenObj X (unitObj u) ≅ X where
  hom := rightUnitorHom X
  inv := rightUnitorInv X
  hom_inv_id := Hom.ext fun c => ten_ext fun a b hab v w => by
    by_cases hb : b = 0
    · subst hb
      have hac : a = c := by simpa using hab
      subst hac
      rw [comp_mulVec, id_mulVec, rightUnitorHom_tvec, Matrix.mulVec_smul, rightUnitorInv_apply,
        ← tvec_smul_right, ← unitVec_eq w]
    · have hw : w = 0 := funext fun j => by simp [unitObj, hb] at j; exact j.elim0
      subst hw; simp [tvec_zero_right]
  inv_hom_id := Hom.ext fun a => matrix_ext_mulVec fun v => by
    change ((rightUnitorInv X ≫ rightUnitorHom X).toFun a).mulVec v =
      ((𝟙 X : X ⟶ X).toFun a).mulVec v
    rw [comp_mulVec, id_mulVec, rightUnitorInv_apply, rightUnitorHom_tvec]
    simp [unitVec]

/-! ### `MonoidalCategory`, `MonoidalPreadditive`, `MonoidalLinear` -/

noncomputable instance instMonoidalCategoryStruct (u : ZMod 5) :
    MonoidalCategoryStruct (Obj u) where
  tensorObj := tenObj
  whiskerLeft X _ _ g := tenHom (𝟙 X) g
  whiskerRight f Y := tenHom f (𝟙 Y)
  tensorHom f g := tenHom f g
  tensorUnit := unitObj u
  associator := assocIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

lemma whiskerLeft_tvec (X : Obj u) {Y Z : Obj u} (g : Y ⟶ Z)
    (c a b : V) (hab : a + b = c) (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) :
    ((X ◁ g).toFun c).mulVec (tvec X Y c a b hab v w)
    = tvec X Z c a b hab v ((g.toFun b).mulVec w) := by
  change ((tenHom (𝟙 X) g).toFun c).mulVec _ = _
  rw [tenHom_tvec, id_mulVec]

lemma whiskerRight_tvec {X Y : Obj u} (f : X ⟶ Y) (Z : Obj u)
    (c a b : V) (hab : a + b = c) (v : Fin (X.dim a) → ℂ) (w : Fin (Z.dim b) → ℂ) :
    ((f ▷ Z).toFun c).mulVec (tvec X Z c a b hab v w)
    = tvec Y Z c a b hab ((f.toFun a).mulVec v) w := by
  change ((tenHom f (𝟙 Z)).toFun c).mulVec _ = _
  rw [tenHom_tvec, id_mulVec]

lemma tensorHom_tvec {X₁ Y₁ X₂ Y₂ : Obj u} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (c a b : V) (hab : a + b = c) (v : Fin (X₁.dim a) → ℂ) (w : Fin (X₂.dim b) → ℂ) :
    ((f ⊗ₘ g).toFun c).mulVec (tvec X₁ X₂ c a b hab v w)
    = tvec Y₁ Y₂ c a b hab ((f.toFun a).mulVec v) ((g.toFun b).mulVec w) :=
  tenHom_tvec f g c a b hab v w

lemma associator_hom_tvec (X Y Z : Obj u) (d a b c : V) (h1 : a + b + c = d)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (z : Fin (Z.dim c) → ℂ) :
    ((α_ X Y Z).hom.toFun d).mulVec
      (tvec (tenObj X Y) Z d (a + b) c h1 (tvec X Y (a + b) a b rfl v w) z)
    = ω u a b c • tvec X (tenObj Y Z) d a (b + c) (by rw [← add_assoc, h1]) v
        (tvec Y Z (b + c) b c rfl w z) :=
  assocHom_tvec X Y Z d a b c h1 v w z

lemma associator_inv_tvec (X Y Z : Obj u) (d a b c : V) (h1 : a + (b + c) = d)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (z : Fin (Z.dim c) → ℂ) :
    ((α_ X Y Z).inv.toFun d).mulVec
      (tvec X (tenObj Y Z) d a (b + c) h1 v (tvec Y Z (b + c) b c rfl w z))
    = (ω u a b c)⁻¹ • tvec (tenObj X Y) Z d (a + b) c (by rw [add_assoc, h1])
        (tvec X Y (a + b) a b rfl v w) z :=
  assocInv_tvec X Y Z d a b c h1 v w z

private lemma tvec_right_deg_congr (X Y Z : Obj u) (d a b c bc₁ bc₂ : V)
    (hbc : bc₁ = bc₂) (h1 : a + bc₁ = d) (h2 : b + c = bc₁)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (z : Fin (Z.dim c) → ℂ) :
    tvec X (tenObj Y Z) d a bc₁ h1 v (tvec Y Z bc₁ b c h2 w z) =
    tvec X (tenObj Y Z) d a bc₂ (hbc ▸ h1) v (tvec Y Z bc₂ b c (hbc ▸ h2) w z) := by
  subst hbc; rfl

private lemma tvec_left_deg_congr (X Y Z : Obj u) (d a b c ab₁ ab₂ : V)
    (hab : ab₁ = ab₂) (h1 : ab₁ + c = d) (h2 : a + b = ab₁)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) (z : Fin (Z.dim c) → ℂ) :
    tvec (tenObj X Y) Z d ab₁ c h1 (tvec X Y ab₁ a b h2 v w) z =
    tvec (tenObj X Y) Z d ab₂ c (hab ▸ h1) (tvec X Y ab₂ a b (hab ▸ h2) v w) z := by
  subst hab; rfl

private lemma triangle_tvec_eq (X Y : Obj u) (c a d d' a' : V)
    (hd : d = d') (ha : a = a') (h1 : a + d' = c) (h2 : a' + d = c)
    (v : Fin (X.dim a) → ℂ) (w : Fin ((unitObj u).dim 0) → ℂ) (z : Fin (Y.dim d) → ℂ) :
    tvec X Y c a d' h1 v
      (((leftUnitorHom Y).toFun d').mulVec (tvec (unitObj u) Y d' 0 d (by rw [zero_add, hd]) w z))
    = tvec X Y c a' d h2
      (((rightUnitorHom X).toFun a').mulVec (tvec X (unitObj u) a' a 0 (by rw [add_zero, ha]) v w)) z := by
  subst hd; subst ha
  rw [leftUnitorHom_tvec, rightUnitorHom_tvec, tvec_smul_left, tvec_smul_right]

noncomputable instance instMonoidalCategory (u : ZMod 5) : MonoidalCategory (Obj u) where
  tensorHom_def f g := Hom.ext fun c => ten_ext fun a b hab v w => by
    rw [comp_mulVec, tensorHom_tvec, whiskerRight_tvec, whiskerLeft_tvec]
  id_tensorHom_id X₁ X₂ := Hom.ext fun c => ten_ext fun a b hab v w => by
    rw [tensorHom_tvec, id_mulVec, id_mulVec, id_mulVec]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Hom.ext fun c => ten_ext fun a b hab v w => by
    rw [comp_mulVec, tensorHom_tvec, tensorHom_tvec, tensorHom_tvec, comp_mulVec, comp_mulVec]
  whiskerLeft_id X Y := Hom.ext fun c => ten_ext fun a b hab v w => by
    rw [whiskerLeft_tvec, id_mulVec, id_mulVec]
  id_whiskerRight X Y := Hom.ext fun c => ten_ext fun a b hab v w => by
    rw [whiskerRight_tvec, id_mulVec, id_mulVec]
  associator_naturality f₁ f₂ f₃ := Hom.ext fun d => ten3L_ext fun a b c h1 v w z => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorHom,
      MonoidalCategoryStruct.associator, assocIso]
    rw [comp_mulVec, comp_mulVec, tenHom_tvec, tenHom_tvec, assocHom_tvec,
      assocHom_tvec, Matrix.mulVec_smul, tenHom_tvec, tenHom_tvec]
  leftUnitor_naturality f := Hom.ext fun c => ten_ext fun a b hab v w => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
      MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.leftUnitor, leftUnitorIso]
    by_cases ha : a = 0
    · subst ha
      have hbc : b = c := by simpa using hab
      subst hbc
      rw [comp_mulVec, comp_mulVec, tenHom_tvec, id_mulVec, leftUnitorHom_tvec,
        leftUnitorHom_tvec, Matrix.mulVec_smul]
    · have hv : v = 0 := funext fun i => (Fin.cast (unitObj_dim_eq_zero ha) i).elim0
      subst hv; simp [tvec_zero_left]
  rightUnitor_naturality f := Hom.ext fun c => ten_ext fun a b hab v w => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
      MonoidalCategoryStruct.whiskerRight, MonoidalCategoryStruct.rightUnitor, rightUnitorIso]
    by_cases hb : b = 0
    · subst hb
      have hac : a = c := by simpa using hab
      subst hac
      rw [comp_mulVec, comp_mulVec, tenHom_tvec, id_mulVec, rightUnitorHom_tvec,
        rightUnitorHom_tvec, Matrix.mulVec_smul]
    · have hw : w = 0 := funext fun j => (Fin.cast (unitObj_dim_eq_zero hb) j).elim0
      subst hw; simp [tvec_zero_right]
  pentagon W X Y Z := Hom.ext fun e => ten4LL_ext fun a b c d h1 w₀ x₀ y₀ z₀ => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.associator,
      MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.whiskerRight, assocIso]
    rw [comp_mulVec, comp_mulVec, comp_mulVec, tenHom_tvec, id_mulVec,
      assocHom_tvec W X Y (a + b + c) a b c rfl w₀ x₀ y₀,
      tvec_smul_left, Matrix.mulVec_smul, Matrix.mulVec_smul,
      assocHom_tvec' W (tenObj X Y) Z e (a + b + c) a (b + c) d (add_assoc a b c).symm h1 w₀
        (tvec X Y (b + c) b c rfl x₀ y₀) z₀,
      Matrix.mulVec_smul, tenHom_tvec, id_mulVec,
      assocHom_tvec X Y Z (b + c + d) b c d rfl x₀ y₀ z₀,
      tvec_smul_right, smul_smul, smul_smul,
      assocHom_tvec (tenObj W X) Y Z e (a + b) c d h1 (tvec W X (a + b) a b rfl w₀ x₀) y₀ z₀,
      Matrix.mulVec_smul,
      assocHom_tvec W X (tenObj Y Z) e a b (c + d) (by rw [← add_assoc]; exact h1) w₀ x₀
        (tvec Y Z (c + d) c d rfl y₀ z₀),
      smul_smul]
    congr 1
    · have hcoc := ω_cocycle u a b c d
      linear_combination hcoc
    · exact tvec_right_deg_congr W X (tenObj Y Z) e a b (c + d) (b + c + d) (b + (c + d))
        (add_assoc b c d) _ _ w₀ x₀ (tvec Y Z (c + d) c d rfl y₀ z₀)
  triangle X Y := Hom.ext fun c => ten3L_ext fun a b d h1 v w z => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
      MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
      MonoidalCategoryStruct.rightUnitor, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight, assocIso, leftUnitorIso, rightUnitorIso]
    by_cases hb : b = 0
    · subst hb
      rw [comp_mulVec, assocHom_tvec, ω_zero_2, one_smul, tenHom_tvec, id_mulVec,
        tenHom_tvec, id_mulVec]
      exact triangle_tvec_eq X Y c a d (0 + d) (a + 0) (zero_add d).symm (add_zero a).symm _ _ v w z
    · have hw : w = 0 := funext fun j => (Fin.cast (unitObj_dim_eq_zero hb) j).elim0
      subst hw; simp [tvec_zero_right, tvec_zero_left]

instance instMonoidalPreadditive (u : ZMod 5) : MonoidalPreadditive (Obj u) where
  whiskerLeft_zero := by
    intro X Y Z; refine Hom.ext fun c => ten_ext fun a b hab v w => ?_
    rw [whiskerLeft_tvec, zero_toFun, zero_toFun, Matrix.zero_mulVec, Matrix.zero_mulVec,
      tvec_zero_right]
  zero_whiskerRight := by
    intro X Y Z; refine Hom.ext fun c => ten_ext fun a b hab v w => ?_
    rw [whiskerRight_tvec, zero_toFun, zero_toFun, Matrix.zero_mulVec, Matrix.zero_mulVec,
      tvec_zero_left]
  whiskerLeft_add := by
    intro X Y Z f g; refine Hom.ext fun c => ten_ext fun a b hab v w => ?_
    rw [add_toFun, Matrix.add_mulVec, whiskerLeft_tvec, whiskerLeft_tvec, whiskerLeft_tvec,
      add_toFun, Matrix.add_mulVec, tvec_add_right]
  add_whiskerRight := by
    intro X Y f g Z; refine Hom.ext fun c => ten_ext fun a b hab v w => ?_
    rw [add_toFun, Matrix.add_mulVec, whiskerRight_tvec, whiskerRight_tvec, whiskerRight_tvec,
      add_toFun, Matrix.add_mulVec, tvec_add_left]

instance instMonoidalLinear (u : ZMod 5) : MonoidalLinear ℂ (Obj u) where
  whiskerLeft_smul := by
    intro X Y Z r f; refine Hom.ext fun c => ten_ext fun a b hab v w => ?_
    rw [smul_toFun, Matrix.smul_mulVec, whiskerLeft_tvec, whiskerLeft_tvec, smul_toFun,
      Matrix.smul_mulVec, tvec_smul_right]
  smul_whiskerRight := by
    intro r X Y f Z; refine Hom.ext fun c => ten_ext fun a b hab v w => ?_
    rw [smul_toFun, Matrix.smul_mulVec, whiskerRight_tvec, whiskerRight_tvec, smul_toFun,
      Matrix.smul_mulVec, tvec_smul_left]

/-! ### Braiding and `BraidedCategory` -/

noncomputable def braidHom (X Y : Obj u) : tenObj X Y ⟶ tenObj Y X where
  toFun c := tenMkMat X Y c fun a b hab i j =>
    tvec Y X c b a (by rw [add_comm, hab]) ((Y.ρ b a).mulVec (Pi.single j 1)) (Pi.single i 1)
  comm c x := ten_ext fun a b hab v w => by
    let F : ∀ (a' b' : V) (_ : a' + b' = c),
        (Fin (X.dim a') → ℂ) →ₗ[ℂ] (Fin (Y.dim b') → ℂ) →ₗ[ℂ] (Fin ((tenObj Y X).dim c) → ℂ) :=
      fun a' b' h' =>
        ((tvecBilin Y X c b' a' (by rw [add_comm, h'])).flip).compl₂ (Y.ρ b' a').mulVecLin
    have hact : ∀ v' w', (tenMkMat X Y c fun a' b' h' i j =>
        tvec Y X c b' a' (by rw [add_comm, h']) ((Y.ρ b' a').mulVec (Pi.single j 1))
          (Pi.single i 1)).mulVec (tvec X Y c a b hab v' w')
      = tvec Y X c b a (by rw [add_comm, hab]) ((Y.ρ b a).mulVec w') v' :=
      fun v' w' => tenMkMat_mulVec_tvec X Y c F a b hab v' w'
    rw [mulVec_mul_eq, mulVec_mul_eq, tenObj_ρ_tvec, Matrix.mulVec_smul,
      hact, hact, tenObj_ρ_tvec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Y.ρ_mul, Y.ρ_mul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, tvec_smul_left, tvec_smul_left, smul_smul, smul_smul,
      add_comm a x]
    congr 1
    exact (γ_braid_intertwine u a b x).symm

lemma braidHom_tvec (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) :
    ((braidHom X Y).toFun c).mulVec (tvec X Y c a b hab v w)
    = tvec Y X c b a (by rw [add_comm, hab]) ((Y.ρ b a).mulVec w) v := by
  let F : ∀ (a' b' : V) (_ : a' + b' = c),
      (Fin (X.dim a') → ℂ) →ₗ[ℂ] (Fin (Y.dim b') → ℂ) →ₗ[ℂ] (Fin ((tenObj Y X).dim c) → ℂ) :=
    fun a' b' h' =>
      ((tvecBilin Y X c b' a' (by rw [add_comm, h'])).flip).compl₂ (Y.ρ b' a').mulVecLin
  exact tenMkMat_mulVec_tvec X Y c F a b hab v w

noncomputable def braidInvMat (X Y : Obj u) (c : V) :
    Matrix (Fin ((tenObj X Y).dim c)) (Fin ((tenObj Y X).dim c)) ℂ :=
  tenMkMat Y X c fun b a hba j i =>
    tvec X Y c a b (by rw [add_comm, hba]) (Pi.single i 1)
      (((γ u b a (-a))⁻¹ • Y.ρ b (-a)).mulVec (Pi.single j 1))

lemma braidInvMat_tvec (X Y : Obj u) (c b a : V) (hba : b + a = c)
    (w : Fin (Y.dim b) → ℂ) (v : Fin (X.dim a) → ℂ) :
    (braidInvMat X Y c).mulVec (tvec Y X c b a hba w v)
    = tvec X Y c a b (by rw [add_comm, hba]) v (((γ u b a (-a))⁻¹ • Y.ρ b (-a)).mulVec w) := by
  let F : ∀ (b' a' : V) (_ : b' + a' = c),
      (Fin (Y.dim b') → ℂ) →ₗ[ℂ] (Fin (X.dim a') → ℂ) →ₗ[ℂ] (Fin ((tenObj X Y).dim c) → ℂ) :=
    fun b' a' h' =>
      ((tvecBilin X Y c a' b' (by rw [add_comm, h'])).flip).comp
        ((γ u b' a' (-a'))⁻¹ • Y.ρ b' (-a')).mulVecLin
  exact tenMkMat_mulVec_tvec Y X c F b a hba w v

lemma braidHom_mul_braidInvMat (X Y : Obj u) (c : V) :
    (braidHom X Y).toFun c * braidInvMat X Y c = 1 :=
  ten_ext fun b a hba w v => by
    rw [mulVec_mul_eq, Matrix.one_mulVec, braidInvMat_tvec, braidHom_tvec, Matrix.mulVec_mulVec,
      Y.ρ_mul_neg, Matrix.one_mulVec]

lemma braidInvMat_mul_braidHom (X Y : Obj u) (c : V) :
    braidInvMat X Y c * (braidHom X Y).toFun c = 1 :=
  ten_ext fun a b hab v w => by
    rw [mulVec_mul_eq, Matrix.one_mulVec, braidHom_tvec, braidInvMat_tvec, Matrix.mulVec_mulVec,
      Y.neg_mul_ρ, Matrix.one_mulVec]

noncomputable def braidInv (X Y : Obj u) : tenObj Y X ⟶ tenObj X Y where
  toFun := braidInvMat X Y
  comm c x := by
    calc braidInvMat X Y c * (tenObj Y X).ρ c x
        = braidInvMat X Y c * ((tenObj Y X).ρ c x * ((braidHom X Y).toFun c * braidInvMat X Y c)) := by
          rw [braidHom_mul_braidInvMat, Matrix.mul_one]
      _ = braidInvMat X Y c * (((tenObj Y X).ρ c x * (braidHom X Y).toFun c) * braidInvMat X Y c) := by
          rw [Matrix.mul_assoc]
      _ = braidInvMat X Y c * (((braidHom X Y).toFun c * (tenObj X Y).ρ c x) * braidInvMat X Y c) := by
          rw [← (braidHom X Y).comm]
      _ = (braidInvMat X Y c * (braidHom X Y).toFun c) * (tenObj X Y).ρ c x * braidInvMat X Y c := by
          simp only [Matrix.mul_assoc]
      _ = (tenObj X Y).ρ c x * braidInvMat X Y c := by
          rw [braidInvMat_mul_braidHom, Matrix.one_mul]

lemma braidInv_tvec (X Y : Obj u) (c b a : V) (hba : b + a = c)
    (w : Fin (Y.dim b) → ℂ) (v : Fin (X.dim a) → ℂ) :
    ((braidInv X Y).toFun c).mulVec (tvec Y X c b a hba w v)
    = tvec X Y c a b (by rw [add_comm, hba]) v (((γ u b a (-a))⁻¹ • Y.ρ b (-a)).mulVec w) :=
  braidInvMat_tvec X Y c b a hba w v

noncomputable def braidIso (X Y : Obj u) : tenObj X Y ≅ tenObj Y X where
  hom := braidHom X Y
  inv := braidInv X Y
  hom_inv_id := Hom.ext fun c => braidInvMat_mul_braidHom X Y c
  inv_hom_id := Hom.ext fun c => braidHom_mul_braidInvMat X Y c

noncomputable instance instBraidedCategory (u : ZMod 5) : BraidedCategory (Obj u) where
  braiding := braidIso
  braiding_naturality_right X Y Z f := Hom.ext fun c => ten_ext fun a b hab v w => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight, braidIso]
    rw [comp_mulVec, comp_mulVec, tenHom_tvec, id_mulVec, braidHom_tvec, braidHom_tvec,
      tenHom_tvec, id_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f.comm]
  braiding_naturality_left f Z := Hom.ext fun c => ten_ext fun a b hab v w => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight, braidIso]
    rw [comp_mulVec, comp_mulVec, tenHom_tvec, id_mulVec, braidHom_tvec, braidHom_tvec,
      tenHom_tvec, id_mulVec]
  hexagon_forward X Y Z := Hom.ext fun d => ten3L_ext fun a b c h1 v w z => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.associator,
      MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.whiskerRight, braidIso, assocIso]
    rw [comp_mulVec, comp_mulVec, comp_mulVec, comp_mulVec,
      assocHom_tvec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      braidHom_tvec, tenObj_ρ_tvec, tvec_smul_left, Matrix.mulVec_smul,
      assocHom_tvec, smul_smul, smul_smul,
      tenHom_tvec, id_mulVec, braidHom_tvec, assocHom_tvec', Matrix.mulVec_smul,
      tenHom_tvec, id_mulVec, braidHom_tvec]
    congr 1
    · have hhex := ω_hexagon_fwd u a b c
      linear_combination hhex
    · exact tvec_right_deg_congr Y Z X d b c a (c + a) (a + c) (add_comm c a) _ _ _ _ _
  hexagon_reverse X Y Z := Hom.ext fun d => ten3R_ext fun a b c h1 v w z => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.associator,
      MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.whiskerRight, braidIso, assocIso]
    rw [comp_mulVec, comp_mulVec, comp_mulVec, comp_mulVec,
      assocInv_tvec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      braidHom_tvec, assocInv_tvec, smul_smul,
      tenHom_tvec, id_mulVec, braidHom_tvec, assocInv_tvec', Matrix.mulVec_smul,
      tenHom_tvec, id_mulVec, braidHom_tvec, Matrix.mulVec_mulVec, Z.ρ_mul,
      Matrix.smul_mulVec, tvec_smul_left, tvec_smul_left, smul_smul]
    congr 1
    · have hhex := ω_hexagon_rev u a b c
      linear_combination hhex
    · exact tvec_left_deg_congr Z X Y d c a b (c + a) (a + c) (add_comm c a) _ _ _ _ _

lemma braiding_hom_tvec (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) :
    ((β_ X Y).hom.toFun c).mulVec (tvec X Y c a b hab v w)
    = tvec Y X c b a (by rw [add_comm, hab]) ((Y.ρ b a).mulVec w) v :=
  braidHom_tvec X Y c a b hab v w

lemma braiding_inv_tvec (X Y : Obj u) (c b a : V) (hba : b + a = c)
    (w : Fin (Y.dim b) → ℂ) (v : Fin (X.dim a) → ℂ) :
    ((β_ X Y).inv.toFun c).mulVec (tvec Y X c b a hba w v)
    = tvec X Y c a b (by rw [add_comm, hba]) v (((γ u b a (-a))⁻¹ • Y.ρ b (-a)).mulVec w) :=
  braidInv_tvec X Y c b a hba w v

end MonoidalDefs

end ARXIV1805_05736

namespace ARXIV1805_05736

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory Finset
open scoped Matrix

/-! ### Dual objects and `RigidCategory` -/

section DualAndRibbon

variable {u : ZMod 5}

private lemma unitObj_dim_zero {a : V} (ha : a ≠ 0) : (unitObj u).dim a = 0 :=
  if_neg ha

/-- Dual object `Xᘁ` (also left dual `ᘁX`) in `C u`. -/
noncomputable def dualObj (X : Obj u) : Obj u where
  dim a := X.dim (-a)
  ρ a x := (γ u x a (-a) * γ u (-a) x (-x))⁻¹ • (X.ρ (-a) (-x))ᵀ
  ρ_zero a := by
    simp only [neg_zero, γ_zero_1, γ_zero_2, mul_one, inv_one, one_smul, X.ρ_zero,
      Matrix.transpose_one]
  ρ_mul a x y := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.transpose_mul, X.ρ_mul,
      Matrix.transpose_smul, smul_smul, smul_smul]
    have hneg : (-y) + (-x) = -(x + y) := by abel
    rw [hneg]
    congr 1
    have h1 := γExp_dual_compat u (-a) x y
    rw [neg_neg] at h1
    have h2 := γExp_inv_mul u (-a) x y
    have hsum :
        (-γExp u x a (-a) - γExp u (-a) x (-x)) + (-γExp u y a (-a) - γExp u (-a) y (-y)) +
          γExp u (-a) (-y) (-x)
        = γExp u a x y + (-γExp u (x + y) a (-a) - γExp u (-a) (x + y) (-(x + y))) := by
      linear_combination h1 + h2
    have he : e5 ((-γExp u x a (-a) - γExp u (-a) x (-x)) +
        (-γExp u y a (-a) - γExp u (-a) y (-y)) + γExp u (-a) (-y) (-x))
      = e5 (γExp u a x y + (-γExp u (x + y) a (-a) - γExp u (-a) (x + y) (-(x + y)))) :=
      congrArg e5 hsum
    simp only [e5_add, e5_sub, e5_neg, div_eq_mul_inv] at he
    unfold γ
    simp only [mul_inv]
    linear_combination he

/-- Transport a vector `v : Fin (X.dim a) → ℂ` to degree `-a` of `dualObj X`. -/
noncomputable def dualVec (X : Obj u) (a : V) (v : Fin (X.dim a) → ℂ) :
    Fin ((dualObj X).dim (-a)) → ℂ :=
  fun i => v (Fin.cast (congrArg X.dim (neg_neg a)) i)

/-- Transport a vector `φ : Fin ((dualObj X).dim (-a)) → ℂ` back to `Fin (X.dim a) → ℂ`. -/
noncomputable def undualVec (X : Obj u) (a : V) (φ : Fin ((dualObj X).dim (-a)) → ℂ) :
    Fin (X.dim a) → ℂ :=
  fun i => φ (Fin.cast (congrArg X.dim (neg_neg a)).symm i)

lemma dualVec_undualVec (X : Obj u) (a : V) (φ : Fin ((dualObj X).dim (-a)) → ℂ) :
    dualVec X a (undualVec X a φ) = φ := by
  funext i; unfold dualVec undualVec; congr 1

lemma undualVec_dualVec (X : Obj u) (a : V) (v : Fin (X.dim a) → ℂ) :
    undualVec X a (dualVec X a v) = v := by
  funext i; unfold dualVec undualVec; congr 1

lemma dualVec_smul (X : Obj u) (a : V) (r : ℂ) (v : Fin (X.dim a) → ℂ) :
    dualVec X a (r • v) = r • dualVec X a v := rfl

lemma dualVec_add (X : Obj u) (a : V) (v w : Fin (X.dim a) → ℂ) :
    dualVec X a (v + w) = dualVec X a v + dualVec X a w := rfl

lemma dualVec_zero (X : Obj u) (a : V) : dualVec X a 0 = 0 := rfl

lemma dualVec_sum {ι : Type*} (s : Finset ι) (X : Obj u) (a : V) (v : ι → Fin (X.dim a) → ℂ) :
    dualVec X a (∑ i ∈ s, v i) = ∑ i ∈ s, dualVec X a (v i) := by
  funext k; simp [dualVec, Finset.sum_apply]

lemma undualVec_smul (X : Obj u) (a : V) (r : ℂ) (φ : Fin ((dualObj X).dim (-a)) → ℂ) :
    undualVec X a (r • φ) = r • undualVec X a φ := rfl

lemma undualVec_add (X : Obj u) (a : V) (φ ψ : Fin ((dualObj X).dim (-a)) → ℂ) :
    undualVec X a (φ + ψ) = undualVec X a φ + undualVec X a ψ := rfl

lemma dualObj_ρ_mulVec (X : Obj u) (a x : V) (φ : Fin ((dualObj X).dim (-a)) → ℂ) :
    undualVec X a (((dualObj X).ρ (-a) x).mulVec φ)
    = (γ u x (-a) a * γ u a x (-x))⁻¹ • (X.ρ a (-x))ᵀ.mulVec (undualVec X a φ) := by
  funext i
  simp only [undualVec, dualObj, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.transpose_apply]
  have hneg : -(-a) = a := neg_neg a
  have hsc : γ u x (-a) (-(-a)) * γ u (-(-a)) x (-x) = γ u x (-a) a * γ u a x (-x) := by
    rw [hneg]
  rw [hsc]
  have hsum : ∀ (b : V) (hb : b = a) (ψ : Fin (X.dim b) → ℂ) (k : Fin (X.dim a)),
      ∑ j : Fin (X.dim b), X.ρ b (-x) j (Fin.cast (congrArg X.dim hb).symm k) * ψ j
      = ∑ j : Fin (X.dim a), X.ρ a (-x) j k * ψ (Fin.cast (congrArg X.dim hb).symm j) := by
    intro b hb ψ k; subst hb; rfl
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  exact congrArg ((γ u x (-a) a * γ u a x (-x))⁻¹ * ·) (hsum (-(-a)) hneg φ i)

lemma dualObj_ρ_mulVec_dualVec (X : Obj u) (a x : V) (v : Fin (X.dim a) → ℂ) :
    ((dualObj X).ρ (-a) x).mulVec (dualVec X a v)
    = (γ u x (-a) a * γ u a x (-x))⁻¹ • dualVec X a ((X.ρ a (-x))ᵀ.mulVec v) := by
  rw [← dualVec_undualVec X a (((dualObj X).ρ (-a) x).mulVec (dualVec X a v)),
    dualObj_ρ_mulVec, undualVec_dualVec, dualVec_smul]

/-- Bilinear matrix-transpose cancellation identity on `tvec`. -/
lemma sum_tvec_mulVec_transpose {X Y : Obj u} (c a b : V) (hab : a + b = c)
    (e : (Fin (X.dim a) → ℂ) →ₗ[ℂ] (Fin (Y.dim b) → ℂ))
    (A B : Matrix (Fin (X.dim a)) (Fin (X.dim a)) ℂ) :
    ∑ i : Fin (X.dim a), tvec X Y c a b hab (A.mulVec (Pi.single i 1))
        (e (Bᵀ.mulVec (Pi.single i 1)))
    = ∑ j : Fin (X.dim a), tvec X Y c a b hab ((A * B).mulVec (Pi.single j 1))
        (e (Pi.single j 1)) := by
  have hL : ∀ i : Fin (X.dim a),
      tvec X Y c a b hab (A.mulVec (Pi.single i 1)) (e (Bᵀ.mulVec (Pi.single i 1)))
      = ∑ k : Fin (X.dim a), ∑ l : Fin (X.dim a),
          (A k i * B i l) • tvec X Y c a b hab (Pi.single k 1) (e (Pi.single l 1)) := by
    intro i
    rw [vec_eq_sum_single (A.mulVec (Pi.single i 1)),
      vec_eq_sum_single (Bᵀ.mulVec (Pi.single i 1)), map_sum, tvec_sum_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tvec_sum_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, tvec_smul_left, tvec_smul_right, smul_smul, mulVec_single_one, mulVec_single_one]
    dsimp only
    rw [Matrix.transpose_apply]
  have hR : ∀ l : Fin (X.dim a),
      tvec X Y c a b hab ((A * B).mulVec (Pi.single l 1)) (e (Pi.single l 1))
      = ∑ k : Fin (X.dim a), ((A * B) k l) • tvec X Y c a b hab (Pi.single k 1) (e (Pi.single l 1)) := by
    intro l
    rw [vec_eq_sum_single ((A * B).mulVec (Pi.single l 1)), tvec_sum_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tvec_smul_left, mulVec_single_one]
  rw [Finset.sum_congr rfl fun i _ => hL i, Finset.sum_congr rfl fun l _ => hR l]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, Matrix.mul_apply]

lemma dotProduct_transpose_mulVec {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (v w : Fin n → ℂ) :
    ∑ i : Fin n, (Bᵀ.mulVec v) i * (A.mulVec w) i
    = ∑ i : Fin n, v i * ((B * A).mulVec w) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun i _ => by ring

/-- Right-dual coevaluation `𝟙_ ⟶ X ⊗ Xᘁ`. -/
noncomputable def coevVec (X : Obj u) : Fin ((tenObj X (dualObj X)).dim 0) → ℂ :=
  ∑ a : V, ∑ i : Fin (X.dim a),
    tvec X (dualObj X) 0 a (-a) (add_neg_cancel a) (Pi.single i 1) (dualVec X a (Pi.single i 1))

private noncomputable def coevMat (X : Obj u) (c : V) :
    Matrix (Fin ((tenObj X (dualObj X)).dim c)) (Fin ((unitObj u).dim c)) ℂ :=
  if h : c = 0 then
    Matrix.of fun r _ => (h.symm ▸ coevVec X) r
  else
    Matrix.of fun _ j => (Fin.cast (unitObj_dim_zero h) j).elim0

private lemma coevMat_apply_zero (X : Obj u) (v : Fin ((unitObj u).dim 0) → ℂ) :
    (coevMat X 0).mulVec v = v (unitIdx u) • coevVec X := by
  funext r
  simp only [coevMat, dite_true, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (unitIdx u)]
  · ring
  · intro j _ hj; exact absurd (unitIdx_eq j) hj
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def coevHom (X : Obj u) : unitObj u ⟶ tenObj X (dualObj X) where
  toFun := coevMat X
  comm c x := by
    by_cases hc : c = 0
    · subst hc
      apply matrix_ext_mulVec; intro v
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.comp_apply]
      change (coevMat X 0).mulVec (((unitObj u).ρ 0 x).mulVec v) =
        ((tenObj X (dualObj X)).ρ 0 x).mulVec ((coevMat X 0).mulVec v)
      rw [unitObj_ρ, Matrix.one_mulVec, coevMat_apply_zero, Matrix.mulVec_smul]
      congr 1
      unfold coevVec
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_sum]
      let e : (Fin (X.dim a) → ℂ) →ₗ[ℂ] (Fin ((dualObj X).dim (-a)) → ℂ) :=
        { toFun := dualVec X a
          map_add' := dualVec_add X a
          map_smul' := dualVec_smul X a }
      have hterm : ∀ i : Fin (X.dim a),
          ((tenObj X (dualObj X)).ρ 0 x).mulVec
            (tvec X (dualObj X) 0 a (-a) (add_neg_cancel a) (Pi.single i 1)
              (dualVec X a (Pi.single i 1)))
          = tvec X (dualObj X) 0 a (-a) (add_neg_cancel a) ((X.ρ a x).mulVec (Pi.single i 1))
              (e (((γ u a x (-x))⁻¹ • X.ρ a (-x))ᵀ.mulVec (Pi.single i 1))) := by
        intro i
        rw [tenObj_ρ_tvec, dualObj_ρ_mulVec_dualVec, tvec_smul_right, smul_smul,
          Matrix.transpose_smul, Matrix.smul_mulVec, map_smul, tvec_smul_right,
          mul_inv, γ_neg_sym u x a, mul_inv_cancel_left₀ (γ_ne_zero u x (-a) a)]
        rfl
      rw [Finset.sum_congr rfl fun i _ => hterm i,
        sum_tvec_mulVec_transpose 0 a (-a) (add_neg_cancel a) e, X.ρ_mul_neg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.one_mulVec]; rfl
    · ext r j; exact (Fin.cast (unitObj_dim_zero hc) j).elim0

lemma coevHom_apply_zero (X : Obj u) (v : Fin ((unitObj u).dim 0) → ℂ) :
    ((coevHom X).toFun 0).mulVec v = v (unitIdx u) • coevVec X :=
  coevMat_apply_zero X v

/-- Right-dual evaluation `Xᘁ ⊗ X ⟶ 𝟙_`. -/
private noncomputable def evBilin (X : Obj u) (b a : V) (hba : b + a = 0) :
    (Fin ((dualObj X).dim b) → ℂ) →ₗ[ℂ] (Fin (X.dim a) → ℂ) →ₗ[ℂ]
      (Fin ((unitObj u).dim 0) → ℂ) :=
  have hb : b = -a := eq_neg_of_add_eq_zero_left hba
  { toFun := fun ψ =>
      { toFun := fun w =>
          (ω u (-a) a (-a) * ∑ i : Fin (X.dim a), undualVec X a (hb ▸ ψ) i * w i) • unitVec u
        map_add' := fun w₁ w₂ => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
        map_smul' := fun r w => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring }
    map_add' := fun ψ₁ ψ₂ => LinearMap.ext fun w => by
      subst hb
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, undualVec_add,
        Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add, add_smul]
    map_smul' := fun r ψ => LinearMap.ext fun w => by
      subst hb
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, undualVec_smul,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring }

private noncomputable def evMat0 (X : Obj u) :
    Matrix (Fin ((unitObj u).dim 0)) (Fin ((tenObj (dualObj X) X).dim 0)) ℂ :=
  tenMkMat (dualObj X) X 0 fun b a hba i j => evBilin X b a hba (Pi.single i 1) (Pi.single j 1)

private lemma evMat0_tvec (X : Obj u) (a : V)
    (φ : Fin ((dualObj X).dim (-a)) → ℂ) (v : Fin (X.dim a) → ℂ) :
    (evMat0 X).mulVec (tvec (dualObj X) X 0 (-a) a (neg_add_cancel a) φ v)
    = (ω u (-a) a (-a) * ∑ i : Fin (X.dim a), undualVec X a φ i * v i) • unitVec u :=
  tenMkMat_mulVec_tvec (dualObj X) X 0 (evBilin X) (-a) a (neg_add_cancel a) φ v

noncomputable def evHom (X : Obj u) : tenObj (dualObj X) X ⟶ unitObj u where
  toFun c :=
    if h : c = 0 then
      h.symm ▸ evMat0 X
    else
      Matrix.of fun r _ => (Fin.cast (unitObj_dim_zero h) r).elim0
  comm c x := by
    by_cases hc : c = 0
    · subst hc
      refine ten_ext fun b a hba φ v => ?_
      have hb : b = -a := eq_neg_of_add_eq_zero_left hba
      subst hb
      rw [dif_pos rfl, mulVec_mul_eq, mulVec_mul_eq, tenObj_ρ_tvec, Matrix.mulVec_smul,
        evMat0_tvec, evMat0_tvec, unitObj_ρ, Matrix.one_mulVec, dualObj_ρ_mulVec, smul_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hdot := dotProduct_transpose_mulVec (X.ρ a x) ((γ u a x (-x))⁻¹ • X.ρ a (-x))
        (undualVec X a φ) v
      rw [X.neg_mul_ρ] at hdot
      simp only [Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        Matrix.one_mulVec] at hdot
      have hsum :
          ∑ i : Fin (X.dim a),
            (γ u x (-a) a * γ u a x (-x))⁻¹ * ((X.ρ a (-x))ᵀ.mulVec (undualVec X a φ)) i *
              ((X.ρ a x).mulVec v) i
          = (γ u x (-a) a)⁻¹ * ∑ i : Fin (X.dim a), undualVec X a φ i * v i := by
        rw [← hdot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_inv]; ring
      rw [hsum]
      congr 1
      have hinv : γ u x (-a) a * (γ u x (-a) a)⁻¹ = 1 := mul_inv_cancel₀ (γ_ne_zero u x (-a) a)
      linear_combination (ω u (-a) a (-a) * ∑ i : Fin (X.dim a), undualVec X a φ i * v i) * hinv
    · ext r q; exact (Fin.cast (unitObj_dim_zero hc) r).elim0

lemma evHom_tvec_zero (X : Obj u) (a : V)
    (φ : Fin ((dualObj X).dim (-a)) → ℂ) (v : Fin (X.dim a) → ℂ) :
    ((evHom X).toFun 0).mulVec (tvec (dualObj X) X 0 (-a) a (neg_add_cancel a) φ v)
    = (ω u (-a) a (-a) * ∑ i : Fin (X.dim a), undualVec X a φ i * v i) • unitVec u := by
  unfold evHom
  dsimp only
  rw [dif_pos rfl]
  exact evMat0_tvec X a φ v

lemma evHom_tvec_ne {X : Obj u} {c : V} (hc : c ≠ 0) (v : Fin ((tenObj (dualObj X) X).dim c) → ℂ) :
    ((evHom X).toFun c).mulVec v = 0 := by
  funext r; exact (Fin.cast (unitObj_dim_zero hc) r).elim0

/-- Exact right-dual pairing `ExactPairing X (dualObj X)`. -/
noncomputable instance instExactPairingRight (X : Obj u) : ExactPairing X (dualObj X) where
  coevaluation' := coevHom X
  evaluation' := evHom X
  coevaluation_evaluation' := Hom.ext fun d => ten_ext fun b e hbe φ w => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
      MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
      MonoidalCategoryStruct.rightUnitor, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight, assocIso, leftUnitorIso, rightUnitorIso]
    by_cases he : e = 0
    · subst he
      have hbd : b = d := by simpa using hbe
      subst hbd
      obtain ⟨a, rfl⟩ : ∃ a : V, b = -a := ⟨-b, (neg_neg b).symm⟩
      rw [comp_mulVec, comp_mulVec, comp_mulVec, tenHom_tvec, id_mulVec, coevHom_apply_zero,
        tvec_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul, rightUnitorHom_tvec,
        Matrix.mulVec_smul, leftUnitorInv_apply]
      congr 1
      unfold coevVec
      rw [tvec_sum_right, Matrix.mulVec_sum, Matrix.mulVec_sum]
      rw [Finset.sum_eq_single a]
      · rw [tvec_sum_right, Matrix.mulVec_sum, Matrix.mulVec_sum]
        have hterm : ∀ i : Fin (X.dim a),
            ((tenHom (evHom X) (𝟙 (dualObj X))).toFun (-a)).mulVec
              (((assocInv (dualObj X) X (dualObj X)).toFun (-a)).mulVec
                (tvec (dualObj X) (tenObj X (dualObj X)) (-a) (-a) 0 (add_zero (-a)) φ
                  (tvec X (dualObj X) 0 a (-a) (add_neg_cancel a) (Pi.single i 1)
                    (dualVec X a (Pi.single i 1)))))
            = (undualVec X a φ i) • tvec (unitObj u) (dualObj X) (-a) 0 (-a) (zero_add (-a))
                (unitVec u) (dualVec X a (Pi.single i 1)) := by
          intro i
          rw [assocInv_tvec' (dualObj X) X (dualObj X) (-a) 0 (-a) a (-a) (add_neg_cancel a)
              (add_zero (-a)) φ (Pi.single i 1) (dualVec X a (Pi.single i 1)),
            Matrix.mulVec_smul, tenHom_tvec, id_mulVec]
          have h0 : ∀ (z : V) (hz : z = 0) (hz1 : (-a) + a = z) (hz2 : z + (-a) = -a),
              tvec (unitObj u) (dualObj X) (-a) z (-a) hz2
                (((evHom X).toFun z).mulVec (tvec (dualObj X) X z (-a) a hz1 φ (Pi.single i 1)))
                (dualVec X a (Pi.single i 1))
              = tvec (unitObj u) (dualObj X) (-a) 0 (-a) (zero_add (-a))
                  (((evHom X).toFun 0).mulVec
                    (tvec (dualObj X) X 0 (-a) a (neg_add_cancel a) φ (Pi.single i 1)))
                  (dualVec X a (Pi.single i 1)) := by
            intro z hz _ _; subst hz; rfl
          rw [h0 ((-a) + a) (neg_add_cancel a) rfl _, evHom_tvec_zero, tvec_smul_left, smul_smul]
          have hsumi : ∑ k : Fin (X.dim a),
              undualVec X a φ k * (Pi.single i (1 : ℂ) : Fin (X.dim a) → ℂ) k =
              undualVec X a φ i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsumi, ← mul_assoc, inv_mul_cancel₀ (ω_ne_zero u (-a) a (-a)), one_mul]
        rw [Finset.sum_congr rfl fun i _ => hterm i]
        conv_rhs => rw [← dualVec_undualVec X a φ, vec_eq_sum_single (undualVec X a φ),
          dualVec_sum, tvec_sum_right]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dualVec_smul, tvec_smul_right]
      · intro c _ hca
        rw [tvec_sum_right, Matrix.mulVec_sum, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [assocInv_tvec' (dualObj X) X (dualObj X) (-a) 0 (-a) c (-c) (add_neg_cancel c)
            (add_zero (-a)) φ (Pi.single i 1) (dualVec X c (Pi.single i 1)),
          Matrix.mulVec_smul, tenHom_tvec]
        have hne : (-a) + c ≠ 0 := fun h0 => hca (by
          have := eq_neg_of_add_eq_zero_right h0; rwa [neg_neg] at this)
        rw [evHom_tvec_ne hne, tvec_zero_left, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hw : w = 0 := funext fun j => (Fin.cast (unitObj_dim_zero he) j).elim0
      subst hw; simp [tvec_zero_right]
  evaluation_coevaluation' := Hom.ext fun d => ten_ext fun e a hea w v => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
      MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
      MonoidalCategoryStruct.rightUnitor, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight, assocIso, leftUnitorIso, rightUnitorIso]
    by_cases he : e = 0
    · subst he
      have had : a = d := by simpa using hea
      subst had
      rw [comp_mulVec, comp_mulVec, comp_mulVec, tenHom_tvec, id_mulVec, coevHom_apply_zero,
        tvec_smul_left, Matrix.mulVec_smul, Matrix.mulVec_smul, leftUnitorHom_tvec,
        Matrix.mulVec_smul, rightUnitorInv_apply]
      congr 1
      unfold coevVec
      rw [tvec_sum_left, Matrix.mulVec_sum, Matrix.mulVec_sum]
      rw [Finset.sum_eq_single a]
      · rw [tvec_sum_left, Matrix.mulVec_sum, Matrix.mulVec_sum]
        have hterm : ∀ i : Fin (X.dim a),
            ((tenHom (𝟙 X) (evHom X)).toFun a).mulVec
              (((assocHom X (dualObj X) X).toFun a).mulVec
                (tvec (tenObj X (dualObj X)) X a 0 a (zero_add a)
                  (tvec X (dualObj X) 0 a (-a) (add_neg_cancel a) (Pi.single i 1)
                    (dualVec X a (Pi.single i 1))) v))
            = v i • tvec X (unitObj u) a a 0 (add_zero a) (Pi.single i 1) (unitVec u) := by
          intro i
          rw [assocHom_tvec' X (dualObj X) X a 0 a (-a) a (add_neg_cancel a) (zero_add a)
              (Pi.single i 1) (dualVec X a (Pi.single i 1)) v,
            Matrix.mulVec_smul, tenHom_tvec, id_mulVec]
          have h0 : ∀ (z : V) (hz : z = 0) (hz1 : (-a) + a = z) (hz2 : a + z = a),
              tvec X (unitObj u) a a z hz2 (Pi.single i 1)
                (((evHom X).toFun z).mulVec
                  (tvec (dualObj X) X z (-a) a hz1 (dualVec X a (Pi.single i 1)) v))
              = tvec X (unitObj u) a a 0 (add_zero a) (Pi.single i 1)
                  (((evHom X).toFun 0).mulVec
                    (tvec (dualObj X) X 0 (-a) a (neg_add_cancel a)
                      (dualVec X a (Pi.single i 1)) v)) := by
            intro z hz _ _; subst hz; rfl
          rw [h0 ((-a) + a) (neg_add_cancel a) rfl _, evHom_tvec_zero, undualVec_dualVec,
            tvec_smul_right, smul_smul]
          have hsumi : ∑ k : Fin (X.dim a),
              (Pi.single i (1 : ℂ) : Fin (X.dim a) → ℂ) k * v k = v i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsumi, ← mul_assoc, ω_neg_sym, one_mul]
        rw [Finset.sum_congr rfl fun i _ => hterm i]
        conv_rhs => rw [vec_eq_sum_single v, tvec_sum_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tvec_smul_left]
      · intro c _ hca
        rw [tvec_sum_left, Matrix.mulVec_sum, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [assocHom_tvec' X (dualObj X) X a 0 c (-c) a (add_neg_cancel c) (zero_add a)
            (Pi.single i 1) (dualVec X c (Pi.single i 1)) v,
          Matrix.mulVec_smul, tenHom_tvec]
        have hne : (-c) + a ≠ 0 := fun h0 => hca (neg_inj.mp (eq_neg_of_add_eq_zero_left h0))
        rw [evHom_tvec_ne hne, tvec_zero_right, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hw : w = 0 := funext fun j => (Fin.cast (unitObj_dim_zero he) j).elim0
      subst hw; simp [tvec_zero_left]

/-- Left-dual coevaluation `𝟙_ ⟶ Xᘁ ⊗ X` and evaluation `X ⊗ Xᘁ ⟶ 𝟙_`. -/
noncomputable def coevLVec (X : Obj u) : Fin ((tenObj (dualObj X) X).dim 0) → ℂ :=
  ∑ a : V, ∑ i : Fin (X.dim a),
    tvec (dualObj X) X 0 (-a) a (neg_add_cancel a) (dualVec X a (Pi.single i 1)) (Pi.single i 1)

private noncomputable def coevLMat (X : Obj u) (c : V) :
    Matrix (Fin ((tenObj (dualObj X) X).dim c)) (Fin ((unitObj u).dim c)) ℂ :=
  if h : c = 0 then
    Matrix.of fun r _ => (h.symm ▸ coevLVec X) r
  else
    Matrix.of fun _ j => (Fin.cast (unitObj_dim_zero h) j).elim0

private lemma coevLMat_apply_zero (X : Obj u) (v : Fin ((unitObj u).dim 0) → ℂ) :
    (coevLMat X 0).mulVec v = v (unitIdx u) • coevLVec X := by
  funext r
  simp only [coevLMat, dite_true, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (unitIdx u)]
  · ring
  · intro j _ hj; exact absurd (unitIdx_eq j) hj
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def coevLHom (X : Obj u) : unitObj u ⟶ tenObj (dualObj X) X where
  toFun := coevLMat X
  comm c x := by
    by_cases hc : c = 0
    · subst hc
      apply matrix_ext_mulVec; intro v
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.comp_apply]
      change (coevLMat X 0).mulVec (((unitObj u).ρ 0 x).mulVec v) =
        ((tenObj (dualObj X) X).ρ 0 x).mulVec ((coevLMat X 0).mulVec v)
      rw [unitObj_ρ, Matrix.one_mulVec, coevLMat_apply_zero, Matrix.mulVec_smul]
      congr 1
      have hcoevL : coevLVec X =
          ∑ a : V, ∑ i : Fin (X.dim a),
            tvec (dualObj X) X 0 (-a) a (neg_add_cancel a) (dualVec X a (Pi.single i 1))
              (Pi.single i 1) := rfl
      rw [hcoevL, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_sum]
      have hterm : ∀ i : Fin (X.dim a),
          ((tenObj (dualObj X) X).ρ 0 x).mulVec
            (tvec (dualObj X) X 0 (-a) a (neg_add_cancel a) (dualVec X a (Pi.single i 1))
              (Pi.single i 1))
          = ∑ k : Fin (X.dim a), ∑ l : Fin (X.dim a),
              (((γ u a x (-x))⁻¹ • X.ρ a (-x)) i k * X.ρ a x l i) •
                tvec (dualObj X) X 0 (-a) a (neg_add_cancel a) (dualVec X a (Pi.single k 1))
                  (Pi.single l 1) := by
        intro i
        rw [tenObj_ρ_tvec, dualObj_ρ_mulVec_dualVec, tvec_smul_left, smul_smul,
          mul_inv, mul_inv_cancel_left₀ (γ_ne_zero u x (-a) a)]
        rw [vec_eq_sum_single ((X.ρ a (-x))ᵀ.mulVec (Pi.single i 1)),
          vec_eq_sum_single ((X.ρ a x).mulVec (Pi.single i 1)),
          dualVec_sum, tvec_sum_left, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [tvec_sum_right, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [dualVec_smul, tvec_smul_left, tvec_smul_right, smul_smul, smul_smul,
          mulVec_single_one, mulVec_single_one]
        dsimp only
        rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      rw [Finset.sum_comm]
      conv_rhs =>
        arg 2; ext k
        rw [Finset.sum_comm]
      have hmid : ∀ k : Fin (X.dim a),
          (∑ l : Fin (X.dim a), ∑ i : Fin (X.dim a),
            (((γ u a x (-x))⁻¹ • X.ρ a (-x)) i k * X.ρ a x l i) •
              tvec (dualObj X) X 0 (-a) a (neg_add_cancel a) (dualVec X a (Pi.single k 1))
                (Pi.single l 1))
          = tvec (dualObj X) X 0 (-a) a (neg_add_cancel a) (dualVec X a (Pi.single k 1))
              (Pi.single k 1) := by
        intro k
        rw [Finset.sum_eq_single k]
        · rw [← Finset.sum_smul]
          have h1 : (∑ i : Fin (X.dim a), ((γ u a x (-x))⁻¹ • X.ρ a (-x)) i k * X.ρ a x k i) = 1 := by
            have hmul := congrFun (congrFun (X.ρ_mul_neg a x) k) k
            simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
            rw [← hmul]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [h1, one_smul]
        · intro l _ hlk
          rw [← Finset.sum_smul]
          have h0 : (∑ i : Fin (X.dim a), ((γ u a x (-x))⁻¹ • X.ρ a (-x)) i k * X.ρ a x l i) = 0 := by
            have hmul := congrFun (congrFun (X.ρ_mul_neg a x) l) k
            simp only [Matrix.mul_apply, Matrix.one_apply_ne hlk] at hmul
            rw [← hmul]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [h0, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact Finset.sum_congr rfl fun k _ => (hmid k).symm
    · ext r j; exact (Fin.cast (unitObj_dim_zero hc) j).elim0

lemma coevLHom_apply_zero (X : Obj u) (v : Fin ((unitObj u).dim 0) → ℂ) :
    ((coevLHom X).toFun 0).mulVec v = v (unitIdx u) • coevLVec X :=
  coevLMat_apply_zero X v

private noncomputable def evLBilin (X : Obj u) (a b : V) (hab : a + b = 0) :
    (Fin (X.dim a) → ℂ) →ₗ[ℂ] (Fin ((dualObj X).dim b) → ℂ) →ₗ[ℂ]
      (Fin ((unitObj u).dim 0) → ℂ) :=
  have hb : b = -a := eq_neg_of_add_eq_zero_right hab
  { toFun := fun w =>
      { toFun := fun ψ =>
          (ω u a (-a) a * ∑ i : Fin (X.dim a), w i * undualVec X a (hb ▸ ψ) i) • unitVec u
        map_add' := fun ψ₁ ψ₂ => by
          subst hb
          simp only [undualVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
        map_smul' := fun r ψ => by
          subst hb
          simp only [undualVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring }
    map_add' := fun w₁ w₂ => LinearMap.ext fun ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
        add_mul, Finset.sum_add_distrib, mul_add, add_smul]
    map_smul' := fun r w => LinearMap.ext fun ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, smul_smul]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring }

private noncomputable def evLMat0 (X : Obj u) :
    Matrix (Fin ((unitObj u).dim 0)) (Fin ((tenObj X (dualObj X)).dim 0)) ℂ :=
  tenMkMat X (dualObj X) 0 fun a b hab i j => evLBilin X a b hab (Pi.single i 1) (Pi.single j 1)

private lemma evLMat0_tvec (X : Obj u) (a : V)
    (v : Fin (X.dim a) → ℂ) (φ : Fin ((dualObj X).dim (-a)) → ℂ) :
    (evLMat0 X).mulVec (tvec X (dualObj X) 0 a (-a) (add_neg_cancel a) v φ)
    = (ω u a (-a) a * ∑ i : Fin (X.dim a), v i * undualVec X a φ i) • unitVec u :=
  tenMkMat_mulVec_tvec X (dualObj X) 0 (evLBilin X) a (-a) (add_neg_cancel a) v φ

noncomputable def evLHom (X : Obj u) : tenObj X (dualObj X) ⟶ unitObj u where
  toFun c :=
    if h : c = 0 then
      h.symm ▸ evLMat0 X
    else
      Matrix.of fun r _ => (Fin.cast (unitObj_dim_zero h) r).elim0
  comm c x := by
    by_cases hc : c = 0
    · subst hc
      refine ten_ext fun a b hab v φ => ?_
      have hb : b = -a := eq_neg_of_add_eq_zero_right hab
      subst hb
      rw [dif_pos rfl, mulVec_mul_eq, mulVec_mul_eq, tenObj_ρ_tvec, Matrix.mulVec_smul,
        evLMat0_tvec, evLMat0_tvec, unitObj_ρ, Matrix.one_mulVec, dualObj_ρ_mulVec, smul_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hdot := dotProduct_transpose_mulVec (X.ρ a x) ((γ u a x (-x))⁻¹ • X.ρ a (-x))
        (undualVec X a φ) v
      rw [X.neg_mul_ρ] at hdot
      simp only [Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        Matrix.one_mulVec] at hdot
      have hsum :
          ∑ i : Fin (X.dim a),
            ((X.ρ a x).mulVec v) i *
              ((γ u x (-a) a * γ u a x (-x))⁻¹ * ((X.ρ a (-x))ᵀ.mulVec (undualVec X a φ)) i)
          = (γ u x (-a) a)⁻¹ * ∑ i : Fin (X.dim a), v i * undualVec X a φ i := by
        have hdot' : ∑ i : Fin (X.dim a),
            ((γ u a x (-x))⁻¹ * ((X.ρ a (-x))ᵀ.mulVec (undualVec X a φ)) i) * ((X.ρ a x).mulVec v) i
            = ∑ i : Fin (X.dim a), v i * undualVec X a φ i := by
          rw [hdot]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [← hdot', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_inv]; ring
      rw [hsum, γ_neg_sym u x a]
      congr 1
      have hinv : γ u x (-a) a * (γ u x (-a) a)⁻¹ = 1 := mul_inv_cancel₀ (γ_ne_zero u x (-a) a)
      linear_combination (ω u a (-a) a * ∑ i : Fin (X.dim a), v i * undualVec X a φ i) * hinv
    · ext r q; exact (Fin.cast (unitObj_dim_zero hc) r).elim0

lemma evLHom_tvec_zero (X : Obj u) (a : V)
    (v : Fin (X.dim a) → ℂ) (φ : Fin ((dualObj X).dim (-a)) → ℂ) :
    ((evLHom X).toFun 0).mulVec (tvec X (dualObj X) 0 a (-a) (add_neg_cancel a) v φ)
    = (ω u a (-a) a * ∑ i : Fin (X.dim a), v i * undualVec X a φ i) • unitVec u := by
  unfold evLHom
  dsimp only
  rw [dif_pos rfl]
  exact evLMat0_tvec X a v φ

lemma evLHom_tvec_ne {X : Obj u} {c : V} (hc : c ≠ 0) (v : Fin ((tenObj X (dualObj X)).dim c) → ℂ) :
    ((evLHom X).toFun c).mulVec v = 0 := by
  funext r; exact (Fin.cast (unitObj_dim_zero hc) r).elim0

/-- Exact left-dual pairing `ExactPairing (dualObj X) X`. -/
noncomputable instance instExactPairingLeft (X : Obj u) : ExactPairing (dualObj X) X where
  coevaluation' := coevLHom X
  evaluation' := evLHom X
  coevaluation_evaluation' := Hom.ext fun d => ten_ext fun a e hae v w => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
      MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
      MonoidalCategoryStruct.rightUnitor, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight, assocIso, leftUnitorIso, rightUnitorIso]
    by_cases he : e = 0
    · subst he
      have had : a = d := by simpa using hae
      subst had
      rw [comp_mulVec, comp_mulVec, comp_mulVec, tenHom_tvec, id_mulVec, coevLHom_apply_zero,
        tvec_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul, rightUnitorHom_tvec,
        Matrix.mulVec_smul, leftUnitorInv_apply]
      congr 1
      unfold coevLVec
      rw [tvec_sum_right, Matrix.mulVec_sum, Matrix.mulVec_sum]
      rw [Finset.sum_eq_single a]
      · rw [tvec_sum_right, Matrix.mulVec_sum, Matrix.mulVec_sum]
        have hterm : ∀ i : Fin (X.dim a),
            ((tenHom (evLHom X) (𝟙 X)).toFun a).mulVec
              (((assocInv X (dualObj X) X).toFun a).mulVec
                (tvec X (tenObj (dualObj X) X) a a 0 (add_zero a) v
                  (tvec (dualObj X) X 0 (-a) a (neg_add_cancel a) (dualVec X a (Pi.single i 1))
                    (Pi.single i 1))))
            = v i • tvec (unitObj u) X a 0 a (zero_add a) (unitVec u) (Pi.single i 1) := by
          intro i
          rw [assocInv_tvec' X (dualObj X) X a 0 a (-a) a (neg_add_cancel a) (add_zero a)
              v (dualVec X a (Pi.single i 1)) (Pi.single i 1),
            Matrix.mulVec_smul, tenHom_tvec, id_mulVec]
          have h0 : ∀ (z : V) (hz : z = 0) (hz1 : a + (-a) = z) (hz2 : z + a = a),
              tvec (unitObj u) X a z a hz2
                (((evLHom X).toFun z).mulVec
                  (tvec X (dualObj X) z a (-a) hz1 v (dualVec X a (Pi.single i 1))))
                (Pi.single i 1)
              = tvec (unitObj u) X a 0 a (zero_add a)
                  (((evLHom X).toFun 0).mulVec
                    (tvec X (dualObj X) 0 a (-a) (add_neg_cancel a) v
                      (dualVec X a (Pi.single i 1))))
                  (Pi.single i 1) := by
            intro z hz _ _; subst hz; rfl
          rw [h0 (a + (-a)) (add_neg_cancel a) rfl _, evLHom_tvec_zero, undualVec_dualVec,
            tvec_smul_left, smul_smul]
          have hsumi : ∑ k : Fin (X.dim a),
              v k * (Pi.single i (1 : ℂ) : Fin (X.dim a) → ℂ) k = v i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsumi, ← mul_assoc, inv_mul_cancel₀ (ω_ne_zero u a (-a) a), one_mul]
        rw [Finset.sum_congr rfl fun i _ => hterm i]
        conv_rhs => rw [vec_eq_sum_single v, tvec_sum_right]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tvec_smul_right]
      · intro c _ hca
        rw [tvec_sum_right, Matrix.mulVec_sum, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [assocInv_tvec' X (dualObj X) X a 0 a (-c) c (neg_add_cancel c) (add_zero a)
            v (dualVec X c (Pi.single i 1)) (Pi.single i 1),
          Matrix.mulVec_smul, tenHom_tvec]
        have hne : a + (-c) ≠ 0 := fun h0 => hca (neg_inj.mp (eq_neg_of_add_eq_zero_right h0))
        rw [evLHom_tvec_ne hne, tvec_zero_left, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hw : w = 0 := funext fun j => (Fin.cast (unitObj_dim_zero he) j).elim0
      subst hw; simp [tvec_zero_right]
  evaluation_coevaluation' := Hom.ext fun d => ten_ext fun e b heb w φ => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
      MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
      MonoidalCategoryStruct.rightUnitor, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight, assocIso, leftUnitorIso, rightUnitorIso]
    by_cases he : e = 0
    · subst he
      have hbd : b = d := by simpa using heb
      subst hbd
      obtain ⟨a, rfl⟩ : ∃ a : V, b = -a := ⟨-b, (neg_neg b).symm⟩
      rw [comp_mulVec, comp_mulVec, comp_mulVec, tenHom_tvec, id_mulVec, coevLHom_apply_zero,
        tvec_smul_left, Matrix.mulVec_smul, Matrix.mulVec_smul, leftUnitorHom_tvec,
        Matrix.mulVec_smul, rightUnitorInv_apply]
      congr 1
      unfold coevLVec
      rw [tvec_sum_left, Matrix.mulVec_sum, Matrix.mulVec_sum]
      rw [Finset.sum_eq_single a]
      · rw [tvec_sum_left, Matrix.mulVec_sum, Matrix.mulVec_sum]
        have hterm : ∀ i : Fin (X.dim a),
            ((tenHom (𝟙 (dualObj X)) (evLHom X)).toFun (-a)).mulVec
              (((assocHom (dualObj X) X (dualObj X)).toFun (-a)).mulVec
                (tvec (tenObj (dualObj X) X) (dualObj X) (-a) 0 (-a) (zero_add (-a))
                  (tvec (dualObj X) X 0 (-a) a (neg_add_cancel a) (dualVec X a (Pi.single i 1))
                    (Pi.single i 1)) φ))
            = (undualVec X a φ i) • tvec (dualObj X) (unitObj u) (-a) (-a) 0 (add_zero (-a))
                (dualVec X a (Pi.single i 1)) (unitVec u) := by
          intro i
          rw [assocHom_tvec' (dualObj X) X (dualObj X) (-a) 0 (-a) a (-a) (neg_add_cancel a)
              (zero_add (-a)) (dualVec X a (Pi.single i 1)) (Pi.single i 1) φ,
            Matrix.mulVec_smul, tenHom_tvec, id_mulVec]
          have h0 : ∀ (z : V) (hz : z = 0) (hz1 : a + (-a) = z) (hz2 : (-a) + z = -a),
              tvec (dualObj X) (unitObj u) (-a) (-a) z hz2 (dualVec X a (Pi.single i 1))
                (((evLHom X).toFun z).mulVec (tvec X (dualObj X) z a (-a) hz1 (Pi.single i 1) φ))
              = tvec (dualObj X) (unitObj u) (-a) (-a) 0 (add_zero (-a))
                  (dualVec X a (Pi.single i 1))
                  (((evLHom X).toFun 0).mulVec
                    (tvec X (dualObj X) 0 a (-a) (add_neg_cancel a) (Pi.single i 1) φ)) := by
            intro z hz _ _; subst hz; rfl
          rw [h0 (a + (-a)) (add_neg_cancel a) rfl _, evLHom_tvec_zero, tvec_smul_right, smul_smul]
          have hsumi : ∑ k : Fin (X.dim a),
              (Pi.single i (1 : ℂ) : Fin (X.dim a) → ℂ) k * undualVec X a φ k =
              undualVec X a φ i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsumi, ← mul_assoc, mul_comm (ω u (-a) a (-a)), ω_neg_sym, one_mul]
        rw [Finset.sum_congr rfl fun i _ => hterm i]
        conv_rhs => rw [← dualVec_undualVec X a φ, vec_eq_sum_single (undualVec X a φ),
          dualVec_sum, tvec_sum_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dualVec_smul, tvec_smul_left]
      · intro c _ hca
        rw [tvec_sum_left, Matrix.mulVec_sum, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [assocHom_tvec' (dualObj X) X (dualObj X) (-a) 0 (-c) c (-a) (neg_add_cancel c)
            (zero_add (-a)) (dualVec X c (Pi.single i 1)) (Pi.single i 1) φ,
          Matrix.mulVec_smul, tenHom_tvec]
        have hne : c + (-a) ≠ 0 := fun h0 => hca (by
          have := eq_neg_of_add_eq_zero_left h0; rwa [neg_neg] at this)
        rw [evLHom_tvec_ne hne, tvec_zero_right, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hw : w = 0 := funext fun j => (Fin.cast (unitObj_dim_zero he) j).elim0
      subst hw; simp [tvec_zero_left]

noncomputable instance instHasRightDual (X : Obj u) : HasRightDual X where
  rightDual := dualObj X
  exact := instExactPairingRight X

noncomputable instance instHasLeftDual (X : Obj u) : HasLeftDual X where
  leftDual := dualObj X
  exact := instExactPairingLeft X

noncomputable instance instRightRigidCategory (u : ZMod 5) : RightRigidCategory (Obj u) where
  rightDual := instHasRightDual

noncomputable instance instLeftRigidCategory (u : ZMod 5) : LeftRigidCategory (Obj u) where
  leftDual := instHasLeftDual

noncomputable instance instRigidCategory (u : ZMod 5) : RigidCategory (Obj u) where

/-! ### `rightAdjointMate`, `RibbonCategory`, and exact `ribbonEndTrace` formula -/

/-- Explicit action of `rightAdjointMate f` on `dualVec Y a w`: it is literally `(f.toFun a)ᵀ`. -/
lemma rightAdjointMate_apply {X Y : Obj u} (f : X ⟶ Y) (a : V) (w : Fin (Y.dim a) → ℂ) :
    ((rightAdjointMate f).toFun (-a)).mulVec (dualVec Y a w)
    = dualVec X a ((f.toFun a)ᵀ.mulVec w) := by
  unfold rightAdjointMate
  dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
    MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
    MonoidalCategoryStruct.rightUnitor, MonoidalCategoryStruct.tensorHom,
    MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.whiskerRight,
    assocIso, leftUnitorIso, rightUnitorIso, ExactPairing.coevaluation, ExactPairing.evaluation,
    ExactPairing.coevaluation', ExactPairing.evaluation',
    HasRightDual.rightDual, instHasRightDual, instExactPairingRight]
  rw [comp_mulVec, comp_mulVec, comp_mulVec, comp_mulVec, comp_mulVec,
    rightUnitorInv_apply, tenHom_tvec, id_mulVec, coevHom_apply_zero]
  simp only [unitVec, one_smul]
  unfold coevVec
  rw [tvec_sum_right, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
  rw [Finset.sum_eq_single a]
  · rw [tvec_sum_right, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    have hterm : ∀ i : Fin (X.dim a),
        ((leftUnitorHom (dualObj X)).toFun (-a)).mulVec
          (((tenHom (evHom Y) (𝟙 (dualObj X))).toFun (-a)).mulVec
            (((assocInv (dualObj Y) Y (dualObj X)).toFun (-a)).mulVec
              (((tenHom (𝟙 (dualObj Y)) (tenHom f (𝟙 (dualObj X)))).toFun (-a)).mulVec
                (tvec (dualObj Y) (tenObj X (dualObj X)) (-a) (-a) 0 (add_zero (-a))
                  (dualVec Y a w)
                  (tvec X (dualObj X) 0 a (-a) (add_neg_cancel a) (Pi.single i 1)
                    (dualVec X a (Pi.single i 1)))))))
        = ((f.toFun a)ᵀ.mulVec w) i • dualVec X a (Pi.single i 1) := by
      intro i
      rw [tenHom_tvec, id_mulVec, tenHom_tvec, id_mulVec,
        assocInv_tvec' (dualObj Y) Y (dualObj X) (-a) 0 (-a) a (-a) (add_neg_cancel a)
          (add_zero (-a)) (dualVec Y a w) ((f.toFun a).mulVec (Pi.single i 1))
          (dualVec X a (Pi.single i 1)),
        Matrix.mulVec_smul, Matrix.mulVec_smul, tenHom_tvec, id_mulVec]
      have h0 : ∀ (z : V) (hz : z = 0) (hz1 : (-a) + a = z) (hz2 : z + (-a) = -a),
          tvec (unitObj u) (dualObj X) (-a) z (-a) hz2
            (((evHom Y).toFun z).mulVec
              (tvec (dualObj Y) Y z (-a) a hz1 (dualVec Y a w) ((f.toFun a).mulVec (Pi.single i 1))))
            (dualVec X a (Pi.single i 1))
          = tvec (unitObj u) (dualObj X) (-a) 0 (-a) (zero_add (-a))
              (((evHom Y).toFun 0).mulVec
                (tvec (dualObj Y) Y 0 (-a) a (neg_add_cancel a) (dualVec Y a w)
                  ((f.toFun a).mulVec (Pi.single i 1))))
              (dualVec X a (Pi.single i 1)) := by
        intro z hz _ _; subst hz; rfl
      rw [h0 ((-a) + a) (neg_add_cancel a) rfl _, evHom_tvec_zero, undualVec_dualVec,
        tvec_smul_left, Matrix.mulVec_smul, leftUnitorHom_tvec, smul_smul, smul_smul]
      simp only [unitVec, mul_one]
      have hdot : ∑ k : Fin (Y.dim a), w k * ((f.toFun a).mulVec (Pi.single i 1)) k =
          ((f.toFun a)ᵀ.mulVec w) i := by
        rw [mulVec_single_one]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hdot, ← mul_assoc, inv_mul_cancel₀ (ω_ne_zero u (-a) a (-a)), one_mul]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    conv_rhs => rw [vec_eq_sum_single ((f.toFun a)ᵀ.mulVec w), dualVec_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [dualVec_smul]
  · intro c _ hca
    rw [tvec_sum_right, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [tenHom_tvec, id_mulVec, tenHom_tvec, id_mulVec,
      assocInv_tvec' (dualObj Y) Y (dualObj X) (-a) 0 (-a) c (-c) (add_neg_cancel c)
        (add_zero (-a)) (dualVec Y a w) ((f.toFun c).mulVec (Pi.single i 1))
        (dualVec X c (Pi.single i 1)),
      Matrix.mulVec_smul, Matrix.mulVec_smul, tenHom_tvec]
    have hne : (-a) + c ≠ 0 := fun h0 => hca (by
      have := eq_neg_of_add_eq_zero_right h0; rwa [neg_neg] at this)
    rw [evHom_tvec_ne hne, tvec_zero_left, Matrix.mulVec_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Ribbon twist isomorphism `θ_X : X ≅ X` given by `θ_X|_{X_a} = ρ_X(a)`. -/
noncomputable def twistIso (X : Obj u) : X ≅ X where
  hom :=
    { toFun := fun a => X.ρ a a
      comm := fun a x => by
        rw [X.ρ_mul, X.ρ_mul, add_comm a x, γ_comm_self] }
  inv :=
    { toFun := fun a => (γ u a a (-a))⁻¹ • X.ρ a (-a)
      comm := fun a x => by
        rw [Matrix.smul_mul, Matrix.mul_smul, X.ρ_mul, X.ρ_mul, add_comm (-a) x]
        congr 2
        unfold γ; congr 1
        have h := γExp_bicharacter u a (-a) x
        rw [det3_neg2, det3_self12, neg_zero, mul_zero] at h
        exact sub_eq_zero.mp h }
  hom_inv_id := Hom.ext fun a => X.neg_mul_ρ a a
  inv_hom_id := Hom.ext fun a => X.ρ_mul_neg a a

noncomputable instance instRibbonCategory (u : ZMod 5) :
    OMA.S_arxiv_1805_05736.RibbonCategory (Obj u) where
  twist := twistIso
  twist_natural f := Hom.ext fun a => f.comm a a
  twist_tensor X Y := Hom.ext fun c => ten_ext fun a b hab v w => by
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorHom,
      braiding, instBraidedCategory, braidIso]
    rw [comp_mulVec, comp_mulVec, tenHom_tvec, braidHom_tvec, braidHom_tvec]
    change ((tenObj X Y).ρ c c).mulVec (tvec X Y c a b hab v w) =
      tvec X Y c a b _ ((X.ρ a b).mulVec ((X.ρ a a).mulVec v))
        ((Y.ρ b a).mulVec ((Y.ρ b b).mulVec w))
    rw [tenObj_ρ_tvec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, X.ρ_mul, Y.ρ_mul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, tvec_smul_left, tvec_smul_right, smul_smul]
    subst hab
    rw [show X.ρ a (b + a) = X.ρ a (a + b) by rw [add_comm]]
    congr 1
    exact γ_twist_tensor u a b
  twist_rightDual X := Hom.ext fun b => matrix_ext_mulVec fun φ => by
    obtain ⟨a, rfl⟩ : ∃ a : V, b = -a := ⟨-b, (neg_neg b).symm⟩
    rw [← dualVec_undualVec X a φ]
    change ((dualObj X).ρ (-a) (-a)).mulVec (dualVec X a (undualVec X a φ)) =
      ((rightAdjointMate (twistIso X).hom).toFun (-a)).mulVec (dualVec X a (undualVec X a φ))
    rw [dualObj_ρ_mulVec_dualVec, rightAdjointMate_apply, neg_neg, γ_twist_rightDual, inv_one,
      one_smul]
    rfl

/-- Key evaluation theorem: in `C u`, `unitEndEquiv (ribbonEndTrace f)` is the exact linear trace
`∑ a : V, Matrix.trace (f.toFun a)`. -/
theorem unitEndEquiv_ribbonEndTrace {X : Obj u} (f : X ⟶ X) :
    unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace f)
    = ∑ a : V, Matrix.trace (f.toFun a) := by
  have hvec :
      ((OMA.S_arxiv_1805_05736.ribbonEndTrace f).toFun 0).mulVec (unitVec u)
      = (∑ a : V, Matrix.trace (f.toFun a)) • unitVec u := by
    unfold OMA.S_arxiv_1805_05736.ribbonEndTrace
    dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
      MonoidalCategoryStruct.whiskerRight, braiding, instBraidedCategory, braidIso,
      ExactPairing.coevaluation, ExactPairing.evaluation,
      ExactPairing.coevaluation', ExactPairing.evaluation', HasRightDual.rightDual,
      instHasRightDual, instExactPairingRight, OMA.S_arxiv_1805_05736.RibbonCategory.twist,
      instRibbonCategory]
    rw [comp_mulVec, comp_mulVec, comp_mulVec, coevHom_apply_zero]
    simp only [unitVec, one_smul]
    unfold coevVec
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    have hterm : ∀ i : Fin (X.dim a),
        ((evHom X).toFun 0).mulVec
          (((braidHom X (dualObj X)).toFun 0).mulVec
            (((tenHom (f ≫ (twistIso X).hom) (𝟙 (dualObj X))).toFun 0).mulVec
              (tvec X (dualObj X) 0 a (-a) (add_neg_cancel a) (Pi.single i 1)
                (dualVec X a (Pi.single i 1)))))
        = (f.toFun a i i) • unitVec u := by
      intro i
      rw [tenHom_tvec, id_mulVec, braidHom_tvec, dualObj_ρ_mulVec_dualVec,
        tvec_smul_left, Matrix.mulVec_smul, evHom_tvec_zero, undualVec_dualVec, smul_smul]
      have hdot := dotProduct_transpose_mulVec ((f ≫ (twistIso X).hom).toFun a)
        ((γ u a a (-a))⁻¹ • X.ρ a (-a)) (Pi.single i 1) (Pi.single i 1)
      have hprod : ((γ u a a (-a))⁻¹ • X.ρ a (-a)) * (f ≫ (twistIso X).hom).toFun a = f.toFun a := by
        rw [comp_toFun]
        change ((γ u a a (-a))⁻¹ • X.ρ a (-a)) * (X.ρ a a * f.toFun a) = f.toFun a
        rw [← Matrix.mul_assoc, X.neg_mul_ρ, Matrix.one_mul]
      rw [hprod] at hdot
      simp only [Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hdot
      have hsum :
          ∑ k : Fin (X.dim a),
            ((X.ρ a (-a))ᵀ.mulVec (Pi.single i 1)) k *
              (((f ≫ (twistIso X).hom).toFun a).mulVec (Pi.single i 1)) k
          = γ u a a (-a) * f.toFun a i i := by
        have hrhs : ∑ k : Fin (X.dim a),
            (Pi.single i (1 : ℂ) : Fin (X.dim a) → ℂ) k * ((f.toFun a).mulVec (Pi.single i 1)) k
            = f.toFun a i i := by
          rw [Finset.sum_eq_single i]
          · rw [mulVec_single_one]; simp
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hrhs] at hdot
        have hmul := congrArg (γ u a a (-a) * ·) hdot
        rw [Finset.mul_sum] at hmul
        rw [← hmul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (γ_ne_zero u a a (-a)), one_mul]
      rw [hsum, mul_inv, ω_eq_γ_trace u a]
      congr 1
      have h1 : (γ u a (-a) a)⁻¹ * γ u a (-a) a = 1 := inv_mul_cancel₀ (γ_ne_zero u a (-a) a)
      have h2 : (γ u a a (-a))⁻¹ * γ u a a (-a) = 1 := inv_mul_cancel₀ (γ_ne_zero u a a (-a))
      calc (γ u a (-a) a)⁻¹ * (γ u a a (-a))⁻¹ * (γ u a (-a) a * (γ u a a (-a) * f.toFun a i i))
          = ((γ u a (-a) a)⁻¹ * γ u a (-a) a) * ((γ u a a (-a))⁻¹ * γ u a a (-a)) * f.toFun a i i := by
            ring
        _ = f.toFun a i i := by rw [h1, h2, one_mul, one_mul]
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_smul]
    rfl
  have h0 : ((OMA.S_arxiv_1805_05736.ribbonEndTrace f).toFun 0).mulVec (unitVec u) (unitIdx u) =
      ((∑ a : V, Matrix.trace (f.toFun a)) • unitVec u) (unitIdx u) := congrFun hvec (unitIdx u)
  dsimp only [MonoidalCategoryStruct.tensorUnit] at h0
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, unitVec, mul_one] at h0
  rw [Finset.sum_eq_single (unitIdx u)] at h0
  · exact h0
  · intro j _ hj; exact absurd (unitIdx_eq j) hj
  · intro h; exact absurd (Finset.mem_univ _) h

end DualAndRibbon

end ARXIV1805_05736

namespace ARXIV1805_05736

open CategoryTheory CategoryTheory.Limits Finset
open scoped Matrix

/-! ### Auxiliary lemmas on `e5`, `ZMod 5`, and explicit basis for `V` -/

lemma e5_im (c : ZMod 5) : (e5 c).im = Real.sin (2 * Real.pi * (c.val : ℝ) / 5) := by
  rw [e5_eq_exp]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (c.val : ℂ) / 5
      = ↑(2 * Real.pi * (c.val : ℝ) / 5 : ℝ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_im]

lemma e5_eq_one_iff (c : ZMod 5) : e5 c = 1 ↔ c = 0 := by
  have h2ne : e5 (2 : ZMod 5) ≠ 1 := by
    intro h2
    have him := congrArg Complex.im h2
    rw [e5_im, Complex.one_im] at him
    have hv : (2 : ZMod 5).val = 2 := by decide
    rw [hv] at him
    have hpos : 0 < Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) / 5) := by
      push_cast
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  constructor
  · intro h
    fin_cases c
    · rfl
    · exfalso; change e5 1 = 1 at h; rw [e5_one] at h; exact ζ_ne_one h
    · exfalso; change e5 2 = 1 at h; exact h2ne h
    · exfalso; change e5 3 = 1 at h
      have hneg : (-(3 : ZMod 5)) = 2 := by decide
      apply h2ne; rw [← hneg, e5_neg, h, inv_one]
    · exfalso; change e5 4 = 1 at h
      have hneg : (-(4 : ZMod 5)) = 1 := by decide
      apply ζ_ne_one; rw [← e5_one, ← hneg, e5_neg, h, inv_one]
  · intro h; subst h; exact e5_zero

lemma e5_inj {a b : ZMod 5} (h : e5 a = e5 b) : a = b := by
  have h1 : e5 (a - b) = 1 := by rw [e5_sub, h, div_self (e5_ne_zero b)]
  exact sub_eq_zero.mp ((e5_eq_one_iff (a - b)).mp h1)

def finToZ (i : Fin 5) : ZMod 5 := (i.val : ZMod 5)
def zToFin (z : ZMod 5) : Fin 5 := ⟨z.val, z.val_lt⟩

lemma finToZ_zToFin (z : ZMod 5) : finToZ (zToFin z) = z := by
  simp [finToZ, zToFin]

lemma zToFin_finToZ (i : Fin 5) : zToFin (finToZ i) = i := by
  apply Fin.ext
  change ((i.val : ZMod 5).val) = i.val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

lemma finToZ_inj {i j : Fin 5} (h : finToZ i = finToZ j) : i = j := by
  have h1 := congrArg zToFin h
  rwa [zToFin_finToZ, zToFin_finToZ] at h1

lemma finToZ_equiv_sum {α : Type*} [AddCommMonoid α] (f : ZMod 5 → α) :
    ∑ i : Fin 5, f (finToZ i) = ∑ z : ZMod 5, f z := by
  let e : Fin 5 ≃ ZMod 5 := ⟨finToZ, zToFin, zToFin_finToZ, finToZ_zToFin⟩
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Explicit complementary basis vectors `(basisR a, basisS a)` for nonzero `a : V`. -/
def basisR (a : V) : V :=
  if a 0 ≠ 0 then fun i => if i = 1 then (a 0)⁻¹ else 0
  else if a 1 ≠ 0 then fun i => if i = 2 then (a 1)⁻¹ else 0
  else fun i => if i = 0 then (a 2)⁻¹ else 0

def basisS (a : V) : V :=
  if a 0 ≠ 0 then fun i => if i = 2 then 1 else 0
  else if a 1 ≠ 0 then fun i => if i = 0 then 1 else 0
  else fun i => if i = 1 then 1 else 0

def coordA (a x : V) : ZMod 5 := det3 x (basisR a) (basisS a)
def coordR (a x : V) : ZMod 5 := det3 a x (basisS a)
def coordS (a x : V) : ZMod 5 := det3 a (basisR a) x

lemma coordA_zero (a : V) : coordA a 0 = 0 := det3_zero_1 _ _
lemma coordR_zero (a : V) : coordR a 0 = 0 := det3_zero_2 _ _
lemma coordS_zero (a : V) : coordS a 0 = 0 := det3_zero_3 _ _

lemma coordA_add (a x y : V) : coordA a (x + y) = coordA a x + coordA a y := det3_add_1 _ _ _ _
lemma coordR_add (a x y : V) : coordR a (x + y) = coordR a x + coordR a y := det3_add_2 _ _ _ _
lemma coordS_add (a x y : V) : coordS a (x + y) = coordS a x + coordS a y := det3_add_3 _ _ _ _

lemma coordA_smul (a : V) (t : ZMod 5) (x : V) : coordA a (t • x) = t * coordA a x := det3_smul_1 _ _ _ _
lemma coordR_smul (a : V) (t : ZMod 5) (x : V) : coordR a (t • x) = t * coordR a x := det3_smul_2 _ _ _ _
lemma coordS_smul (a : V) (t : ZMod 5) (x : V) : coordS a (t • x) = t * coordS a x := det3_smul_3 _ _ _ _

lemma det3_basis (a : V) (ha : a ≠ 0) : det3 a (basisR a) (basisS a) = 1 := by
  by_cases h0 : a 0 ≠ 0
  · simp [det3, basisR, basisS, h0]
  · push Not at h0
    by_cases h1 : a 1 ≠ 0
    · simp [det3, basisR, basisS, h0, h1]
    · push Not at h1
      have h2 : a 2 ≠ 0 := by
        intro h2; apply ha; funext i; fin_cases i <;> assumption
      simp [det3, basisR, basisS, h0, h1, mul_inv_cancel₀ h2]

lemma coordA_self (a : V) (ha : a ≠ 0) : coordA a a = 1 := det3_basis a ha
lemma coordR_self (a : V) : coordR a a = 0 := det3_self12 a _
lemma coordS_self (a : V) : coordS a a = 0 := det3_self13 a _

lemma coordA_basisR (a : V) : coordA a (basisR a) = 0 := det3_self12 _ _
lemma coordR_basisR (a : V) (ha : a ≠ 0) : coordR a (basisR a) = 1 := det3_basis a ha
lemma coordS_basisR (a : V) : coordS a (basisR a) = 0 := det3_self23 _ _

lemma coordA_basisS (a : V) : coordA a (basisS a) = 0 := det3_self13 _ _
lemma coordR_basisS (a : V) : coordR a (basisS a) = 0 := det3_self23 _ _
lemma coordS_basisS (a : V) (ha : a ≠ 0) : coordS a (basisS a) = 1 := det3_basis a ha

lemma basis_expand (a : V) (ha : a ≠ 0) (x : V) :
    x = coordA a x • a + coordR a x • basisR a + coordS a x • basisS a := by
  by_cases h0 : a 0 ≠ 0
  · funext i; fin_cases i
    · simp [coordA, coordR, coordS, det3, basisR, basisS, h0]
    · simp [coordA, coordR, coordS, det3, basisR, basisS, h0]; field_simp; ring
    · simp [coordA, coordR, coordS, det3, basisR, basisS, h0]; field_simp; ring
  · push Not at h0
    by_cases h1 : a 1 ≠ 0
    · funext i; fin_cases i
      · simp [coordA, coordR, coordS, det3, basisR, basisS, h0, h1]
      · simp [coordA, coordR, coordS, det3, basisR, basisS, h0, h1]
      · simp [coordA, coordR, coordS, det3, basisR, basisS, h0, h1]; field_simp; ring
    · push Not at h1
      have h2 : a 2 ≠ 0 := by
        intro h2; apply ha; funext i; fin_cases i <;> assumption
      funext i; fin_cases i
      · simp [coordA, coordR, coordS, det3, basisR, basisS, h0, h1]; field_simp
      · simp [coordA, coordR, coordS, det3, basisR, basisS, h0, h1]; field_simp
      · simp [coordA, coordR, coordS, det3, basisR, basisS, h0, h1]; field_simp

lemma det3_coords (a : V) (ha : a ≠ 0) (x y : V) :
    det3 a x y = coordR a x * coordS a y - coordS a x * coordR a y := by
  conv_lhs => rw [basis_expand a ha x, basis_expand a ha y]
  simp only [det3_add_2, det3_add_3, det3_smul_2, det3_smul_3, det3_self12, det3_self13,
    det3_self23, mul_zero, add_zero, zero_add]
  rw [det3_swap23 a (basisR a) (basisS a), det3_basis a ha]
  ring

lemma proportional_iff_coords_zero (a : V) (ha : a ≠ 0) (x : V) :
    (∃ t : ZMod 5, x = t • a) ↔ coordR a x = 0 ∧ coordS a x = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨by rw [coordR_smul, coordR_self, mul_zero], by rw [coordS_smul, coordS_self, mul_zero]⟩
  · rintro ⟨hr, hs⟩
    refine ⟨coordA a x, ?_⟩
    conv_lhs => rw [basis_expand a ha x]
    rw [hr, hs, zero_smul, zero_smul, add_zero, add_zero]

/-! ### Explicit Weyl matrices and the 745 simple objects -/

/-- The 5×5 Weyl projective representation for `bu u a`. -/
noncomputable def weylMat (u : ZMod 5) (a : V) (k : ZMod 5) (x : V) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    if finToZ i = finToZ j + coordR a x then
      e5 (k * coordA a x + u * (3 * coordR a x * coordS a x + coordS a x * finToZ j))
    else 0

lemma weylMat_zero (u : ZMod 5) (a : V) (k : ZMod 5) : weylMat u a k 0 = 1 := by
  ext i j
  simp only [weylMat, Matrix.of_apply, Matrix.one_apply, coordA_zero, coordR_zero, coordS_zero,
    add_zero, mul_zero, zero_mul, add_zero, e5_zero]
  by_cases h : i = j
  · subst h; simp
  · have hne : finToZ i ≠ finToZ j := fun heq => h (finToZ_inj heq)
    simp [h, hne]

lemma weylMat_mul (u : ZMod 5) (a : V) (ha : a ≠ 0) (k : ZMod 5) (x y : V) :
    weylMat u a k x * weylMat u a k y = bu u a x y • weylMat u a k (x + y) := by
  ext i l
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, weylMat, Matrix.of_apply]
  let m₀ : Fin 5 := zToFin (finToZ l + coordR a y)
  have hm₀ : finToZ m₀ = finToZ l + coordR a y := finToZ_zToFin _
  rw [Finset.sum_eq_single m₀]
  · rw [hm₀, if_pos rfl, coordR_add, coordA_add, coordS_add]
    have hcond : (finToZ i = finToZ l + coordR a y + coordR a x) ↔
        (finToZ i = finToZ l + (coordR a x + coordR a y)) := by
      constructor <;> intro h <;> linear_combination h
    by_cases hi : finToZ i = finToZ l + (coordR a x + coordR a y)
    · rw [if_pos (hcond.mpr hi), if_pos hi]
      unfold bu
      rw [← e5_add, ← e5_add, det3_coords a ha x y]
      congr 1
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination -(u * coordS a x * coordR a y) * h5
    · rw [if_neg (mt hcond.mp hi), if_neg hi, zero_mul, mul_zero]
  · intro m _ hm
    have hne : finToZ m ≠ finToZ l + coordR a y := fun h =>
      hm (finToZ_inj (h.trans hm₀.symm))
    rw [if_neg hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma weylMat_self (u : ZMod 5) (a : V) (ha : a ≠ 0) (k : ZMod 5) :
    weylMat u a k a = e5 k • 1 := by
  ext i j
  simp only [weylMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    coordA_self a ha, coordR_self, coordS_self, mul_one, mul_zero, zero_mul, add_zero]
  by_cases h : i = j
  · subst h; simp
  · have hne : finToZ i ≠ finToZ j := fun heq => h (finToZ_inj heq)
    simp [h, hne]

lemma weylMat_trace (u : ZMod 5) (hu : u ≠ 0) (a : V) (k : ZMod 5) (x : V) :
    Matrix.trace (weylMat u a k x) =
      if coordR a x = 0 ∧ coordS a x = 0 then 5 * e5 (k * coordA a x) else 0 := by
  simp only [Matrix.trace, Matrix.diag, weylMat, Matrix.of_apply]
  by_cases hr : coordR a x = 0
  · simp only [hr, add_zero, ite_true, mul_zero, zero_mul, zero_add]
    have hsum : ∑ i : Fin 5, e5 (k * coordA a x + u * (coordS a x * finToZ i))
        = e5 (k * coordA a x) * ∑ z : ZMod 5, e5 ((u * coordS a x) * z) := by
      rw [← finToZ_equiv_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e5_add, mul_assoc]
    rw [hsum, sum_e5_mul]
    by_cases hs : coordS a x = 0
    · simp [hs]; ring
    · have hus : u * coordS a x ≠ 0 := mul_ne_zero hu hs
      simp [hs, hus]
  · rw [if_neg (fun h => hr h.1)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : finToZ i ≠ finToZ i + coordR a x := fun h =>
      hr (by linear_combination -h)
    rw [if_neg hne]

/-- Electric simple object `E(ξ)` of dimension 1 supported in degree `0`. -/
noncomputable def electricObj (u : ZMod 5) (ξ : V) : Obj u where
  dim a := if a = 0 then 1 else 0
  ρ _ x := e5 (dotV ξ x) • 1
  ρ_zero _ := by simp [dotV_zero_right, e5_zero]
  ρ_mul a x y := by
    by_cases ha : a = 0
    · subst ha
      rw [γ_zero_1, one_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        ← e5_add, dotV_add_right]
    · ext i; exact (Fin.cast (if_neg ha) i).elim0

/-- Magnetic simple object `X_u(a, k)` of dimension 5 supported in degree `a ≠ 0`. -/
noncomputable def magneticObj (u : ZMod 5) (a : V) (ha : a ≠ 0) (k : ZMod 5) : Obj u where
  dim b := if b = a then 5 else 0
  ρ b x :=
    if h : b = a then
      Matrix.of fun i j =>
        ga a x * weylMat u a k x (Fin.cast (if_pos h) i) (Fin.cast (if_pos h) j)
    else 0
  ρ_zero b := by
    by_cases h : b = a
    · subst b
      ext i j
      simp only [dite_true, Matrix.of_apply, ga_zero_right, one_mul, weylMat_zero,
        Matrix.one_apply, Fin.cast_inj]
    · ext i; exact (Fin.cast (if_neg h) i).elim0
  ρ_mul b x y := by
    by_cases h : b = a
    · subst b
      ext i j
      simp only [dite_true, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have heq : ∑ m : Fin (if a = a then 5 else 0),
          ga a x * weylMat u a k x (Fin.cast (if_pos rfl) i) (Fin.cast (if_pos rfl) m) *
            (ga a y * weylMat u a k y (Fin.cast (if_pos rfl) m) (Fin.cast (if_pos rfl) j))
          = (ga a x * ga a y) *
            ((weylMat u a k x * weylMat u a k y) (Fin.cast (if_pos rfl) i) (Fin.cast (if_pos rfl) j)) := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        let e : Fin (if a = a then 5 else 0) ≃ Fin 5 :=
          ⟨Fin.cast (if_pos rfl), Fin.cast (if_pos rfl).symm,
            fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hm : Fin.cast (if_pos rfl) (e.symm m) = m := Fin.ext rfl
        rw [hm]; ring
      rw [heq, weylMat_mul u a ha k x y, Matrix.smul_apply, smul_eq_mul, γ_eq_ga_bu]
      have hga : ga a x * ga a y / ga a (x + y) * ga a (x + y) = ga a x * ga a y :=
        div_mul_cancel₀ _ (ga_ne_zero a (x + y))
      linear_combination (bu u a x y * weylMat u a k (x + y) (Fin.cast (if_pos rfl) i)
        (Fin.cast (if_pos rfl) j)) * hga.symm
    · ext i; exact (Fin.cast (if_neg h) i).elim0

/-- Index type of the 745 isomorphism classes of simple objects. -/
abbrev SimpleIdx : Type := V ⊕ ({a : V // a ≠ 0} × ZMod 5)

lemma card_V : Fintype.card V = 125 := by
  simp [V, ZMod.card]

lemma card_SimpleIdx : Fintype.card SimpleIdx = 745 := by
  simp only [SimpleIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, card_V, ZMod.card]

noncomputable def simpleIdxEquiv : Fin 745 ≃ SimpleIdx :=
  (Fintype.equivFinOfCardEq card_SimpleIdx).symm

/-- Flux degree of a simple index. -/
def fluxOfIdx : SimpleIdx → V
  | Sum.inl _ => 0
  | Sum.inr ⟨a, _⟩ => a.1

/-- Representative simple object indexed by `SimpleIdx`. -/
noncomputable def simpleObjOfIdx (u : ZMod 5) : SimpleIdx → Obj u
  | Sum.inl ξ => electricObj u ξ
  | Sum.inr ⟨a, k⟩ => magneticObj u a.1 a.2 k

/-- Representative simple object indexed by `Fin 745`. -/
noncomputable def simpleObj (u : ZMod 5) (i : Fin 745) : Obj u :=
  simpleObjOfIdx u (simpleIdxEquiv i)

/-! ### Simplicity of all 745 representatives -/

private lemma electricObj_dim_zero (u : ZMod 5) (ξ : V) : (electricObj u ξ).dim 0 = 1 := rfl
private lemma electricObj_dim_ne (u : ZMod 5) (ξ : V) {a : V} (ha : a ≠ 0) :
    (electricObj u ξ).dim a = 0 := if_neg ha
private lemma electricObj_ρ (u : ZMod 5) (ξ : V) (a x : V) :
    (electricObj u ξ).ρ a x = e5 (dotV ξ x) •
      (1 : Matrix (Fin ((electricObj u ξ).dim a)) (Fin ((electricObj u ξ).dim a)) ℂ) := rfl

private lemma magneticObj_dim_self (u : ZMod 5) (a : V) (ha : a ≠ 0) (k : ZMod 5) :
    (magneticObj u a ha k).dim a = 5 := if_pos rfl
private lemma magneticObj_dim_ne (u : ZMod 5) (a : V) (ha : a ≠ 0) (k : ZMod 5)
    {b : V} (hb : b ≠ a) : (magneticObj u a ha k).dim b = 0 := if_neg hb

lemma electricObj_simple (u : ZMod 5) (ξ : V) : Simple (electricObj u ξ) := by
  refine Simple.mk fun {Y} f hf => ?_
  have hinj := (mono_iff_injective f).mp hf
  constructor
  · intro hiso h0
    have hbij := (isIso_iff_bijective f).mp hiso 0
    have hne : (Pi.single ⟨0, by simp [electricObj]⟩ (1 : ℂ) : Fin ((electricObj u ξ).dim 0) → ℂ) ≠ 0 := by
      intro h; have := congrFun h ⟨0, by simp [electricObj]⟩; simp at this
    obtain ⟨v, hv⟩ := hbij.2 (Pi.single ⟨0, by simp [electricObj]⟩ 1)
    rw [h0, zero_toFun, Matrix.mulVecLin_zero, LinearMap.zero_apply] at hv
    exact hne hv.symm
  · intro hne
    rw [isIso_iff_bijective]
    intro a
    by_cases ha : a = 0
    · subst ha
      have hpos : 0 < Y.dim 0 := by
        by_contra h0
        have hY0 : Y.dim 0 = 0 := by omega
        apply hne; refine Hom.ext fun b => ?_
        by_cases hb : b = 0
        · subst hb; ext r c; exact (Fin.cast hY0 c).elim0
        · ext r c; exact (Fin.cast (electricObj_dim_ne u ξ hb) r).elim0
      have hle : Y.dim 0 ≤ (electricObj u ξ).dim 0 := by
        have hfr := LinearMap.finrank_le_finrank_of_injective (hinj 0)
        simpa [Module.finrank_pi] using hfr
      have heq : Y.dim 0 = (electricObj u ξ).dim 0 := by
        rw [electricObj_dim_zero] at hle ⊢; omega
      have hfr : Module.finrank ℂ (Fin (Y.dim 0) → ℂ) =
          Module.finrank ℂ (Fin ((electricObj u ξ).dim 0) → ℂ) := by
        simp [heq]
      exact ⟨hinj 0, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp (hinj 0)⟩
    · have hdim : (electricObj u ξ).dim a = 0 := electricObj_dim_ne u ξ ha
      have hY : Y.dim a = 0 := by
        have hfr := LinearMap.finrank_le_finrank_of_injective (hinj a)
        simp [hdim] at hfr
        exact hfr
      exact ⟨hinj a, fun v => ⟨0, funext fun r => (Fin.cast hdim r).elim0⟩⟩

/-- Key irreducibility lemma: any nonzero subspace of `ℂ^5` invariant under `weylMat u a k` is `⊤`. -/
lemma weylMat_irred (u : ZMod 5) (hu : u ≠ 0) (a : V) (ha : a ≠ 0) (k : ZMod 5)
    (W : Submodule ℂ (Fin 5 → ℂ)) (hWne : W ≠ ⊥)
    (hWinv : ∀ x : V, ∀ w ∈ W, (weylMat u a k x).mulVec w ∈ W) :
    W = ⊤ := by
  have hmem_ne : ∃ w ∈ W, w ≠ 0 := by
    by_contra hall; push Not at hall
    apply hWne; rw [eq_bot_iff]; intro w hw; exact hall w hw
  rcases hmem_ne with ⟨w, hwW, hw0⟩
  have hj0 : ∃ j₀ : Fin 5, w j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hw0 (funext hall)
  rcases hj0 with ⟨j₀, hj₀⟩
  -- Apply Fourier projection along `m • basisS a` to isolate `Pi.single j₀ 1`!
  let v : Fin 5 → ℂ :=
    ∑ m : ZMod 5, e5 (-(u * m * finToZ j₀)) • (weylMat u a k (m • basisS a)).mulVec w
  have hvW : v ∈ W :=
    Submodule.sum_mem W fun m _ => Submodule.smul_mem W _ (hWinv (m • basisS a) w hwW)
  have hv_apply : ∀ j : Fin 5, v j = (if j = j₀ then 5 * w j₀ else 0) := by
    intro j
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : ∀ m : ZMod 5,
        (weylMat u a k (m • basisS a)).mulVec w j = e5 (u * m * finToZ j) * w j := by
      intro m
      simp only [Matrix.mulVec, dotProduct, weylMat, Matrix.of_apply, coordA_smul, coordR_smul,
        coordS_smul, coordA_basisS, coordR_basisS, coordS_basisS a ha, mul_zero, mul_one,
        add_zero, zero_mul, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]; congr 2; ring
      · intro i _ hij; rw [if_neg (fun h => hij (finToZ_inj h).symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hmul, ← mul_assoc, ← e5_add]
    rw [← Finset.sum_mul]
    have hsum : ∑ m : ZMod 5, e5 (-(u * m * finToZ j₀) + u * m * finToZ j)
        = if j = j₀ then 5 else 0 := by
      have hre : ∑ m : ZMod 5, e5 (-(u * m * finToZ j₀) + u * m * finToZ j)
          = ∑ m : ZMod 5, e5 ((u * (finToZ j - finToZ j₀)) * m) :=
        Finset.sum_congr rfl fun m _ => by congr 1; ring
      rw [hre, sum_e5_mul]
      by_cases hjj : j = j₀
      · subst hjj; simp
      · have hne : u * (finToZ j - finToZ j₀) ≠ 0 :=
          mul_ne_zero hu (sub_ne_zero.mpr (fun h => hjj (finToZ_inj h)))
        simp [hjj, hne]
    rw [hsum]
    split_ifs with hjj
    · subst hjj; ring
    · ring
  have hsingle0 : (Pi.single j₀ (1 : ℂ) : Fin 5 → ℂ) ∈ W := by
    have hveq : v = (5 * w j₀) • Pi.single j₀ (1 : ℂ) := by
      funext j; rw [hv_apply j, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> ring
    have h5ne : (5 * w j₀ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hj₀
    have hsm : (5 * w j₀)⁻¹ • v ∈ W := Submodule.smul_mem W _ hvW
    rwa [hveq, smul_smul, inv_mul_cancel₀ h5ne, one_smul] at hsm
  have hsingle : ∀ i : Fin 5, (Pi.single i (1 : ℂ) : Fin 5 → ℂ) ∈ W := by
    intro i
    let d : ZMod 5 := finToZ i - finToZ j₀
    have hact : (weylMat u a k (d • basisR a)).mulVec (Pi.single j₀ 1) = Pi.single i 1 := by
      rw [mulVec_single_one]
      funext r
      simp only [weylMat, Matrix.of_apply, coordA_smul, coordR_smul, coordS_smul, coordA_basisR,
        coordR_basisR a ha, coordS_basisR, mul_zero, mul_one, zero_mul, add_zero, e5_zero,
        Pi.single_apply]
      have hcond : (finToZ r = finToZ j₀ + d) ↔ r = i := by
        have hd : finToZ j₀ + d = finToZ i := by dsimp [d]; ring
        rw [hd]
        exact ⟨finToZ_inj, fun h => by rw [h]⟩
      by_cases hri : r = i
      · rw [if_pos (hcond.mpr hri), if_pos hri]
      · rw [if_neg (mt hcond.mp hri), if_neg hri]
    rw [← hact]
    exact hWinv (d • basisR a) _ hsingle0
  rw [eq_top_iff]
  intro y _
  rw [vec_eq_sum_single y]
  exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (hsingle i)

lemma magneticObj_simple (u : ZMod 5) (hu : u ≠ 0) (a : V) (ha : a ≠ 0) (k : ZMod 5) :
    Simple (magneticObj u a ha k) := by
  refine Simple.mk fun {Y} f hf => ?_
  have hinj := (mono_iff_injective f).mp hf
  constructor
  · intro hiso h0
    have hbij := (isIso_iff_bijective f).mp hiso a
    let e0 : Fin ((magneticObj u a ha k).dim a) := Fin.cast (magneticObj_dim_self u a ha k).symm 0
    have hne : (Pi.single e0 (1 : ℂ) : Fin ((magneticObj u a ha k).dim a) → ℂ) ≠ 0 := by
      intro h; have := congrFun h e0; simp at this
    obtain ⟨v, hv⟩ := hbij.2 (Pi.single e0 1)
    rw [h0, zero_toFun, Matrix.mulVecLin_zero, LinearMap.zero_apply] at hv
    exact hne hv.symm
  · intro hne
    rw [isIso_iff_bijective]
    intro b
    by_cases hb : b = a
    · subst b
      let castE : (Fin ((magneticObj u a ha k).dim a) → ℂ) ≃ₗ[ℂ] (Fin 5 → ℂ) :=
        LinearEquiv.funCongrLeft ℂ ℂ
          ⟨Fin.cast (magneticObj_dim_self u a ha k).symm, Fin.cast (magneticObj_dim_self u a ha k),
            fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
      let W : Submodule ℂ (Fin 5 → ℂ) :=
        (LinearMap.range (f.toFun a).mulVecLin).map castE.toLinearMap
      have hWne : W ≠ ⊥ := by
        intro hbot
        apply hne; refine Hom.ext fun c => ?_
        by_cases hc : c = a
        · subst c
          apply matrix_ext_mulVec; intro v
          have hmem : castE ((f.toFun a).mulVecLin v) ∈ W := ⟨_, ⟨v, rfl⟩, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          have hf0 : (f.toFun a).mulVecLin v = 0 := castE.injective (by simpa using hmem)
          simpa [zero_toFun] using hf0
        · ext r col; exact (Fin.cast (magneticObj_dim_ne u a ha k hc) r).elim0
      have hWinv : ∀ x : V, ∀ w ∈ W, (weylMat u a k x).mulVec w ∈ W := by
        intro x w hw
        rcases hw with ⟨y, ⟨v, rfl⟩, rfl⟩
        refine ⟨(ga a x)⁻¹ • ((magneticObj u a ha k).ρ a x).mulVec ((f.toFun a).mulVec v), ?_, ?_⟩
        · refine ⟨(ga a x)⁻¹ • (Y.ρ a x).mulVec v, ?_⟩
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, f.comm]
        · funext i
          have h1 : (castE.toLinearMap ((ga a x)⁻¹ • ((magneticObj u a ha k).ρ a x).mulVec ((f.toFun a).mulVec v))) i
              = (ga a x)⁻¹ * (((magneticObj u a ha k).ρ a x).mulVec ((f.toFun a).mulVec v))
                  (Fin.cast (magneticObj_dim_self u a ha k).symm i) := rfl
          rw [h1, Matrix.mulVecLin_apply]
          generalize (f.toFun a).mulVec v = z
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          let e5eq : Fin ((magneticObj u a ha k).dim a) ≃ Fin 5 :=
            ⟨Fin.cast (magneticObj_dim_self u a ha k), Fin.cast (magneticObj_dim_self u a ha k).symm,
              fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
          rw [← Equiv.sum_comp e5eq.symm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hentry : (magneticObj u a ha k).ρ a x (Fin.cast (magneticObj_dim_self u a ha k).symm i)
              (e5eq.symm j) = ga a x * weylMat u a k x i j := by
            simp only [magneticObj, dite_true, Matrix.of_apply]
            congr 1
          rw [hentry, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (ga_ne_zero a x), one_mul]
          rfl
      have hWtop : W = ⊤ := weylMat_irred u hu a ha k W hWne hWinv
      refine ⟨hinj a, fun y => ?_⟩
      have hyW : castE y ∈ W := by rw [hWtop]; trivial
      rcases hyW with ⟨y', ⟨v, hv⟩, hce⟩
      exact ⟨v, hv.trans (castE.injective hce)⟩
    · have hdim : (magneticObj u a ha k).dim b = 0 := magneticObj_dim_ne u a ha k hb
      exact ⟨hinj b, fun v => ⟨0, funext fun r => (Fin.cast hdim r).elim0⟩⟩

lemma simpleObj_simple (u : ZMod 5) (hu : u ≠ 0) (i : Fin 745) : Simple (simpleObj u i) := by
  unfold simpleObj
  cases h : simpleIdxEquiv i with
  | inl ξ => exact electricObj_simple u ξ
  | inr ak => exact magneticObj_simple u hu ak.1.1 ak.1.2 ak.2

/-! ### Pairwise non-isomorphism (`simpleObj_inj`) -/

private lemma iso_dim_eq {u : ZMod 5} {X Y : Obj u} (e : X ≅ Y) (a : V) : X.dim a = Y.dim a := by
  have hbij := (isIso_iff_bijective e.hom).mp inferInstance a
  have hfr := LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hbij)
  simpa [Module.finrank_pi] using hfr

private lemma iso_trace_ρ_eq {u : ZMod 5} {X Y : Obj u} (e : X ≅ Y) (a x : V) :
    Matrix.trace (X.ρ a x) = Matrix.trace (Y.ρ a x) := by
  have h1 : e.inv.toFun a * (Y.ρ a x * e.hom.toFun a) = X.ρ a x := by
    rw [← e.hom.comm, ← Matrix.mul_assoc, ← comp_toFun, e.hom_inv_id, id_toFun, Matrix.one_mul]
  calc Matrix.trace (X.ρ a x)
      = Matrix.trace (e.inv.toFun a * (Y.ρ a x * e.hom.toFun a)) := by rw [h1]
    _ = Matrix.trace ((Y.ρ a x * e.hom.toFun a) * e.inv.toFun a) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Y.ρ a x * (e.hom.toFun a * e.inv.toFun a)) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (Y.ρ a x) := by
      rw [← comp_toFun, e.inv_hom_id, id_toFun, Matrix.mul_one]

lemma simpleObj_inj (u : ZMod 5) (_hu : u ≠ 0) (i j : Fin 745)
    (h : Nonempty (simpleObj u i ≅ simpleObj u j)) : i = j := by
  rcases h with ⟨e⟩
  apply simpleIdxEquiv.injective
  unfold simpleObj at e
  rcases hi : simpleIdxEquiv i with ξ₁ | ⟨⟨a₁, ha₁⟩, k₁⟩ <;>
  rcases hj : simpleIdxEquiv j with ξ₂ | ⟨⟨a₂, ha₂⟩, k₂⟩ <;>
  rw [hi, hj] at e <;>
  dsimp only [simpleObjOfIdx] at e
  · congr 1
    funext r
    have htr := iso_trace_ρ_eq e 0 (Pi.single r 1)
    have htrE : ∀ (ξ : V), Matrix.trace ((electricObj u ξ).ρ 0 (Pi.single r 1)) = e5 (ξ r) := by
      intro ξ
      simp only [Matrix.trace, Matrix.diag]
      rw [Finset.sum_eq_single (⟨0, by simp [electricObj]⟩ : Fin ((electricObj u ξ).dim 0))]
      · simp only [electricObj_ρ, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
        congr 1
        unfold dotV
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro idx _ hidx
        exfalso; apply hidx; apply Fin.ext
        have hlt : idx.val < 1 := idx.isLt
        change idx.val = 0
        omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htrE ξ₁, htrE ξ₂] at htr
    exact e5_inj htr
  · exfalso
    have hd := iso_dim_eq e 0
    simp [electricObj, magneticObj, ha₂.symm] at hd
  · exfalso
    have hd := iso_dim_eq e 0
    simp [electricObj, magneticObj, ha₁.symm] at hd
  · have haeq : a₁ = a₂ := by
      by_contra hne
      have hd := iso_dim_eq e a₁
      simp [magneticObj, hne] at hd
    subst haeq
    have htr := iso_trace_ρ_eq e a₁ a₁
    have htrMag : ∀ (ha : a₁ ≠ 0) (k : ZMod 5),
        Matrix.trace ((magneticObj u a₁ ha k).ρ a₁ a₁) = 5 * (ga a₁ a₁ * e5 k) := by
      intro ha k
      let e5eq : Fin ((magneticObj u a₁ ha k).dim a₁) ≃ Fin 5 :=
        ⟨Fin.cast (magneticObj_dim_self u a₁ ha k), Fin.cast (magneticObj_dim_self u a₁ ha k).symm,
          fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
      simp only [Matrix.trace, Matrix.diag]
      rw [← Equiv.sum_comp e5eq.symm]
      have hterm : ∀ j : Fin 5,
          (magneticObj u a₁ ha k).ρ a₁ a₁ (e5eq.symm j) (e5eq.symm j) = ga a₁ a₁ * e5 k := by
        intro j
        simp only [magneticObj, dite_true, Matrix.of_apply, weylMat_self u a₁ ha k,
          Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [htrMag ha₁ k₁, htrMag ha₂ k₂] at htr
    have h5ne : (5 * ga a₁ a₁ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (ga_ne_zero a₁ a₁)
    have hek : e5 k₁ = e5 k₂ := mul_left_cancel₀ h5ne (by linear_combination htr)
    have hkeq : k₁ = k₂ := e5_inj hek
    subst hkeq; rfl

/-! ### Completeness of the 745 simples (`simpleObj_complete`) -/

/-- Rescaled projective action `π x = (ga a x)⁻¹ • X.ρ a x` satisfying `π x * π y = bu u a x y • π (x + y)`. -/
private noncomputable def projPi {u : ZMod 5} (X : Obj u) (a x : V) :
    Matrix (Fin (X.dim a)) (Fin (X.dim a)) ℂ :=
  (ga a x)⁻¹ • X.ρ a x

private lemma projPi_zero {u : ZMod 5} (X : Obj u) (a : V) : projPi X a 0 = 1 := by
  simp [projPi, ga_zero_right, X.ρ_zero]

private lemma projPi_mul {u : ZMod 5} (X : Obj u) (a x y : V) :
    projPi X a x * projPi X a y = bu u a x y • projPi X a (x + y) := by
  unfold projPi
  rw [Matrix.smul_mul, Matrix.mul_smul, X.ρ_mul, smul_smul, smul_smul, smul_smul, γ_eq_ga_bu]
  congr 1
  have h1 := ga_ne_zero a x
  have h2 := ga_ne_zero a y
  have h3 := ga_ne_zero a (x + y)
  field_simp

private lemma projPi_pow {u : ZMod 5} (X : Obj u) (a x : V) (n : ℕ) :
    (projPi X a x) ^ n = projPi X a ((n : ZMod 5) • x) := by
  induction n with
  | zero => simp [projPi_zero]
  | succ n ih =>
    rw [pow_succ, ih, projPi_mul]
    have hbu : bu u a ((n : ZMod 5) • x) x = 1 := by
      simp [bu, det3_smul_2, det3_self23, e5_zero]
    rw [hbu, one_smul]
    congr 1
    rw [Nat.cast_succ, add_smul, one_smul]

private lemma projPi_pow_five {u : ZMod 5} (X : Obj u) (a x : V) :
    (projPi X a x) ^ 5 = 1 := by
  rw [projPi_pow]
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
  rw [h5, zero_smul, projPi_zero]

private lemma projPi_pow_zmod_add {u : ZMod 5} (X : Obj u) (a x : V) (m n : ZMod 5) :
    (projPi X a x) ^ m.val * (projPi X a x) ^ n.val = (projPi X a x) ^ (m + n).val := by
  rw [projPi_pow, projPi_pow, projPi_pow, projPi_mul]
  have hbu : bu u a ((m.val : ZMod 5) • x) ((n.val : ZMod 5) • x) = 1 := by
    simp [bu, det3_smul_2, det3_smul_3, det3_self23, e5_zero]
  rw [hbu, one_smul]
  congr 1
  simp only [ZMod.natCast_zmod_val, add_smul]

private lemma projPi_comm_of_det_zero {u : ZMod 5} (X : Obj u) (a x y : V)
    (hdet : det3 a x y = 0) : projPi X a x * projPi X a y = projPi X a y * projPi X a x := by
  rw [projPi_mul, projPi_mul, add_comm x y]
  have h1 : bu u a x y = 1 := by simp [bu, hdet, e5_zero]
  have h2 : bu u a y x = 1 := by simp [bu, det3_swap23 a x y, hdet, e5_zero]
  rw [h1, h2]

/-- A simple object `X : Obj u` is supported in a single degree `a : V` with `0 < X.dim a`. -/
lemma simple_supported_single_degree {u : ZMod 5} (X : Obj u) [Simple X] :
    ∃ a : V, 0 < X.dim a ∧ ∀ b : V, b ≠ a → X.dim b = 0 := by
  have hex : ∃ a : V, 0 < X.dim a := by
    by_contra hall; push Not at hall
    have h0 : ∀ b : V, X.dim b = 0 := fun b => Nat.eq_zero_of_le_zero (hall b)
    apply Simple.not_isZero X
    refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => Hom.ext fun b => ?_⟩⟩,
      fun Y => ⟨⟨⟨0⟩, fun f => Hom.ext fun b => ?_⟩⟩⟩
    · ext r c; exact (Fin.cast (h0 b) c).elim0
    · ext r c; exact (Fin.cast (h0 b) r).elim0
  rcases hex with ⟨a, ha⟩
  refine ⟨a, ha, fun b hba => ?_⟩
  let S : ∀ c : V, Submodule ℂ (Fin (X.dim c) → ℂ) := fun c => if c = a then ⊤ else ⊥
  have hS : ∀ c x v, v ∈ S c → (X.ρ c x).mulVec v ∈ S c := by
    intro c x v hv
    by_cases hc : c = a
    · simp [S, hc]
    · simp only [S, if_neg hc, Submodule.mem_bot] at hv ⊢
      rw [hv, Matrix.mulVec_zero]
  let f : subObj X S hS ⟶ X := subObjIncl X S hS
  have hmono : Mono f := (mono_iff_injective f).mpr fun c => subObjIncl_injective X S hS c
  have hfne : f ≠ 0 := by
    intro hf0
    have hrg := subObjIncl_range X S hS a
    rw [show subObjIncl X S hS = f from rfl, hf0, zero_toFun, Matrix.mulVecLin_zero,
      LinearMap.range_zero] at hrg
    have htop : S a = ⊤ := if_pos rfl
    rw [htop] at hrg
    have hne : (Pi.single ⟨0, ha⟩ (1 : ℂ) : Fin (X.dim a) → ℂ) ≠ 0 := by
      intro h; have := congrFun h ⟨0, ha⟩; simp at this
    have hmem : (Pi.single ⟨0, ha⟩ (1 : ℂ) : Fin (X.dim a) → ℂ) ∈ (⊥ : Submodule ℂ _) := by
      rw [hrg]; trivial
    exact hne (by simp at hmem)
  have hiso : IsIso f := (Simple.mono_isIso_iff_nonzero f).mpr hfne
  have hbij := (isIso_iff_bijective f).mp hiso b
  have hrg := subObjIncl_range X S hS b
  have htop : LinearMap.range (f.toFun b).mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hbij.2
  rw [hrg] at htop
  have hbot : S b = ⊥ := if_neg hba
  rw [hbot] at htop
  by_contra hbpos
  have hpos : 0 < X.dim b := Nat.pos_of_ne_zero hbpos
  have hne : (Pi.single ⟨0, hpos⟩ (1 : ℂ) : Fin (X.dim b) → ℂ) ≠ 0 := by
    intro h; have := congrFun h ⟨0, hpos⟩; simp at this
  have hmem : (Pi.single ⟨0, hpos⟩ (1 : ℂ) : Fin (X.dim b) → ℂ) ∈ (⊥ : Submodule ℂ _) := by
    rw [htop]; trivial
  exact hne (by simp at hmem)

lemma simpleObj_complete (u : ZMod 5) (hu : u ≠ 0) (X : Obj u) [Simple X] :
    ∃ i : Fin 745, Nonempty (X ≅ simpleObj u i) := by
  obtain ⟨a, hapos, hane⟩ := simple_supported_single_degree X
  let v₀ : Fin (X.dim a) → ℂ := Pi.single ⟨0, hapos⟩ 1
  have hv₀ : v₀ ≠ 0 := by
    intro h; have := congrFun h ⟨0, hapos⟩; simp [v₀] at this
  by_cases ha0 : a = 0
  · subst ha0
    -- Electric case `a = 0`: Fourier average over `ξ : V`
    let P : V → Matrix (Fin (X.dim 0)) (Fin (X.dim 0)) ℂ :=
      fun ξ => ∑ x : V, e5 (-dotV ξ x) • X.ρ 0 x
    have hsumP : ∑ ξ : V, P ξ = (125 : ℂ) • 1 := by
      simp only [P]
      rw [Finset.sum_comm]
      have hterm : ∀ x : V, ∑ ξ : V, e5 (-dotV ξ x) • X.ρ 0 x
          = (if x = 0 then (125 : ℂ) else 0) • X.ρ 0 x := by
        intro x
        rw [← Finset.sum_smul]
        congr 1
        have hre : ∑ ξ : V, e5 (-dotV ξ x) = ∑ ξ : V, e5 (dotV (-x) ξ) :=
          Finset.sum_congr rfl fun ξ _ => by
            congr 1; rw [dotV_comm, ← neg_one_smul (ZMod 5) x, dotV_smul_left]; ring
        rw [hre, sum_e5_dotV]
        by_cases hx : x = 0
        · subst hx; simp
        · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
          simp [hx, hnx]
      rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_eq_single (0 : V)]
      · simp [X.ρ_zero]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hexξ : ∃ ξ : V, (P ξ).mulVec v₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (∑ ξ : V, P ξ).mulVec v₀ = 0 := by
        rw [Matrix.sum_mulVec]; exact Finset.sum_eq_zero fun ξ _ => hall ξ
      rw [hsumP, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      have h125 : (125 : ℂ) ≠ 0 := by norm_num
      exact hv₀ ((smul_eq_zero.mp h0).resolve_left h125)
    rcases hexξ with ⟨ξ, hξ⟩
    let w : Fin (X.dim 0) → ℂ := (P ξ).mulVec v₀
    have hw_act : ∀ y : V, (X.ρ 0 y).mulVec w = e5 (dotV ξ y) • w := by
      intro y
      change (X.ρ 0 y).mulVec ((P ξ).mulVec v₀) = e5 (dotV ξ y) • (P ξ).mulVec v₀
      rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec]
      congr 1
      simp only [P, mat_mul_sum, Finset.smul_sum]
      let e : V ≃ V := Equiv.addLeft y
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hsym : y + e.symm z = z := Equiv.apply_symm_apply e z
      rw [Matrix.mul_smul, X.ρ_mul, γ_zero_1, one_smul, hsym, smul_smul, ← e5_add]
      congr 2
      have hez : e.symm z = z - y := by dsimp [e]; abel
      rw [hez, sub_eq_add_neg, dotV_add_right, ← neg_one_smul (ZMod 5) y, dotV_smul_right]
      ring
    -- Build nonzero morphism `electricObj u ξ ⟶ X`
    let f : electricObj u ξ ⟶ X :=
      { toFun := fun b =>
          if hb : b = 0 then Matrix.of fun r _ => (hb.symm ▸ w) r
          else Matrix.of fun _ c => (Fin.cast (electricObj_dim_ne u ξ hb) c).elim0
        comm := fun b y => by
          by_cases hb : b = 0
          · subst hb
            rw [dif_pos rfl, electricObj_ρ, Matrix.mul_smul, Matrix.mul_one]
            ext r c
            simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
            have hwr := congrFun (hw_act y) r
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hwr
            exact hwr.symm
          · ext r c; exact (Fin.cast (electricObj_dim_ne u ξ hb) c).elim0 }
    have hfne : f ≠ 0 := by
      intro hf0
      apply hξ; funext r
      have h0 := congrFun (congrFun (congrArg (fun m : electricObj u ξ ⟶ X => m.toFun 0) hf0) r)
        ⟨0, by simp [electricObj]⟩
      simpa [f, zero_toFun] using h0
    have : Simple (electricObj u ξ) := electricObj_simple u ξ
    have : IsIso f := isIso_of_hom_simple hfne
    exact ⟨simpleIdxEquiv.symm (Sum.inl ξ), ⟨(asIso f).symm.trans (eqToIso (by simp [simpleObj, simpleObjOfIdx]))⟩⟩
  · -- Magnetic case `a ≠ 0`: joint eigenspace of `A = projPi X a a` and `S = projPi X a (basisS a)`
    let rV : V := basisR a
    let sV : V := basisS a
    let A : Matrix (Fin (X.dim a)) (Fin (X.dim a)) ℂ := projPi X a a
    let R : Matrix (Fin (X.dim a)) (Fin (X.dim a)) ℂ := projPi X a rV
    let S : Matrix (Fin (X.dim a)) (Fin (X.dim a)) ℂ := projPi X a sV
    have hAR : A * R = R * A := projPi_comm_of_det_zero X a a rV (det3_self12 a rV)
    have hAS : A * S = S * A := projPi_comm_of_det_zero X a a sV (det3_self12 a sV)
    have hSR : S * R = e5 u • (R * S) := by
      simp only [R, S, projPi_mul, add_comm sV rV]
      rw [smul_smul]
      congr 1
      unfold bu
      rw [← e5_add, det3_swap23 a rV sV, det3_basis a ha0]
      congr 1
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination u * h5
    have hSR_pow : ∀ n : ℕ, S * R ^ n = e5 ((n : ZMod 5) * u) • (R ^ n * S) := by
      intro n
      induction n with
      | zero => simp [e5_zero]
      | succ n ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, hSR,
          Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← e5_add]
        congr 2; push_cast; ring
    have hAR_pow : ∀ n : ℕ, A * R ^ n = R ^ n * A := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hAR, ← Matrix.mul_assoc]
    -- Joint Fourier projector for `(k, l) : ZMod 5 × ZMod 5`
    let P : ZMod 5 → ZMod 5 → Matrix (Fin (X.dim a)) (Fin (X.dim a)) ℂ :=
      fun k l => ∑ m : ZMod 5, ∑ n : ZMod 5, e5 (-(k * m + l * n)) • (A ^ m.val * S ^ n.val)
    have hsumP : ∑ k : ZMod 5, ∑ l : ZMod 5, P k l = (25 : ℂ) • 1 := by
      have hinner : ∀ k : ZMod 5, ∑ l : ZMod 5, P k l
          = ∑ m : ZMod 5, (5 * e5 (-(k * m))) • A ^ m.val := by
        intro k
        simp only [P]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm, Finset.sum_eq_single (0 : ZMod 5)]
        · rw [← Finset.sum_smul]
          simp only [mul_zero, add_zero, ZMod.val_zero, pow_zero, Matrix.mul_one, Finset.sum_const,
            Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
        · intro n _ hn
          rw [← Finset.sum_smul]
          have h0 : ∑ l : ZMod 5, e5 (-(k * m + l * n)) = 0 := by
            have hre : ∑ l : ZMod 5, e5 (-(k * m + l * n))
                = e5 (-(k * m)) * ∑ l : ZMod 5, e5 ((-n) * l) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by rw [← e5_add]; congr 1; ring
            rw [hre, sum_e5_mul, if_neg (neg_ne_zero.mpr hn), mul_zero]
          rw [h0, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun k _ => hinner k, Finset.sum_comm, Finset.sum_eq_single (0 : ZMod 5)]
      · simp only [mul_zero, neg_zero, e5_zero, mul_one, ZMod.val_zero, pow_zero, Finset.sum_const,
          Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        norm_num
      · intro m _ hm
        rw [← Finset.sum_smul]
        have h0 : ∑ k : ZMod 5, (5 : ℂ) * e5 (-(k * m)) = 0 := by
          rw [← Finset.mul_sum]
          have hre : ∑ k : ZMod 5, e5 (-(k * m)) = ∑ k : ZMod 5, e5 ((-m) * k) :=
            Finset.sum_congr rfl fun k _ => by congr 1; ring
          rw [hre, sum_e5_mul, if_neg (neg_ne_zero.mpr hm), mul_zero]
        rw [h0, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hexkl : ∃ k l : ZMod 5, (P k l).mulVec v₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (∑ k : ZMod 5, ∑ l : ZMod 5, P k l).mulVec v₀ = 0 := by
        rw [Matrix.sum_mulVec]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Matrix.sum_mulVec]
        exact Finset.sum_eq_zero fun l _ => hall k l
      rw [hsumP, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      exact hv₀ ((smul_eq_zero.mp h0).resolve_left (by norm_num))
    rcases hexkl with ⟨k, l, hkl⟩
    let w : Fin (X.dim a) → ℂ := (P k l).mulVec v₀
    have hAP : A * P k l = e5 k • P k l := by
      simp only [P, mat_mul_sum, Finset.smul_sum]
      let e1 : ZMod 5 ≃ ZMod 5 := Equiv.addLeft 1
      rw [← Equiv.sum_comp e1.symm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [Matrix.mul_smul, ← Matrix.mul_assoc]
      have hpow : A * A ^ (e1.symm m).val = A ^ m.val := by
        have h1 : A = A ^ (1 : ZMod 5).val := by simp [ZMod.val_one]
        conv_lhs => arg 1; rw [h1]
        rw [projPi_pow_zmod_add X a a 1 (e1.symm m)]
        have heq : (1 : ZMod 5) + e1.symm m = m := Equiv.apply_symm_apply e1 m
        rw [heq]
      rw [hpow, smul_smul, ← e5_add]
      congr 2
      have hm1 : e1.symm m = m - 1 := by dsimp [e1]; ring
      rw [hm1]; ring
    have hSApow : ∀ d : ℕ, S * A ^ d = A ^ d * S := by
      intro d
      induction d with
      | zero => simp
      | succ d ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← hAS, ← Matrix.mul_assoc]
    have hSP : S * P k l = e5 l • P k l := by
      simp only [P, mat_mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      let e1 : ZMod 5 ≃ ZMod 5 := Equiv.addLeft 1
      rw [← Equiv.sum_comp e1.symm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hSApow m.val, Matrix.mul_assoc]
      have hpow : S * S ^ (e1.symm n).val = S ^ n.val := by
        have h1 : S = S ^ (1 : ZMod 5).val := by simp [ZMod.val_one]
        conv_lhs => arg 1; rw [h1]
        rw [projPi_pow_zmod_add X a sV 1 (e1.symm n)]
        have heq : (1 : ZMod 5) + e1.symm n = n := Equiv.apply_symm_apply e1 n
        rw [heq]
      rw [hpow, smul_smul, ← e5_add]
      congr 2
      have hn1 : e1.symm n = n - 1 := by dsimp [e1]; ring
      rw [hn1]; ring
    have hwA : A.mulVec w = e5 k • w := by
      change A.mulVec ((P k l).mulVec v₀) = e5 k • (P k l).mulVec v₀
      rw [Matrix.mulVec_mulVec, hAP, Matrix.smul_mulVec]
    have hwS : S.mulVec w = e5 l • w := by
      change S.mulVec ((P k l).mulVec v₀) = e5 l • (P k l).mulVec v₀
      rw [Matrix.mulVec_mulVec, hSP, Matrix.smul_mulVec]
    -- Shift `w` by `R^t` to get `S.mulVec w₀ = w₀`!
    let t : ZMod 5 := -(u⁻¹ * l)
    let w₀ : Fin (X.dim a) → ℂ := (R ^ t.val).mulVec w
    have hw₀ne : w₀ ≠ 0 := by
      intro h0
      have hback : (R ^ (-t).val).mulVec w₀ = w := by
        change (R ^ (-t).val).mulVec ((R ^ t.val).mulVec w) = w
        rw [Matrix.mulVec_mulVec, projPi_pow_zmod_add X a rV (-t) t, neg_add_cancel,
          ZMod.val_zero, pow_zero, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at hback
      exact hkl hback.symm
    have hw₀A : A.mulVec w₀ = e5 k • w₀ := by
      change A.mulVec ((R ^ t.val).mulVec w) = _
      rw [Matrix.mulVec_mulVec, hAR_pow, ← Matrix.mulVec_mulVec, hwA, Matrix.mulVec_smul]
    have hw₀S : S.mulVec w₀ = w₀ := by
      change S.mulVec ((R ^ t.val).mulVec w) = _
      rw [Matrix.mulVec_mulVec, hSR_pow, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hwS,
        Matrix.mulVec_smul, smul_smul, ← e5_add, ZMod.natCast_zmod_val]
      have h0 : t * u + l = 0 := by
        dsimp [t]; field_simp [hu]; ring
      rw [h0, e5_zero, one_smul]
    -- Define the 5 basis vectors `eVec j = R^j w₀`
    let eVec : Fin 5 → Fin (X.dim a) → ℂ := fun j => (R ^ j.val).mulVec w₀
    have heVec_A : ∀ j : Fin 5, A.mulVec (eVec j) = e5 k • eVec j := fun j => by
      change A.mulVec ((R ^ j.val).mulVec w₀) = _
      rw [Matrix.mulVec_mulVec, hAR_pow, ← Matrix.mulVec_mulVec, hw₀A, Matrix.mulVec_smul]
    have heVec_S : ∀ j : Fin 5, S.mulVec (eVec j) = e5 (u * finToZ j) • eVec j := fun j => by
      change S.mulVec ((R ^ j.val).mulVec w₀) = _
      rw [Matrix.mulVec_mulVec, hSR_pow, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hw₀S]
      congr 2; dsimp [finToZ]; ring
    have heVec_Apow : ∀ (n : ℕ) (j : Fin 5), (A ^ n).mulVec (eVec j) = e5 ((n : ZMod 5) * k) • eVec j := by
      intro n j
      induction n with
      | zero => simp [e5_zero]
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heVec_A, smul_smul, ← e5_add]
        congr 2; push_cast; ring
    have heVec_Spow : ∀ (n : ℕ) (j : Fin 5),
        (S ^ n).mulVec (eVec j) = e5 ((n : ZMod 5) * u * finToZ j) • eVec j := by
      intro n j
      induction n with
      | zero => simp [e5_zero]
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heVec_S, smul_smul, ← e5_add]
        congr 2; push_cast; ring
    have heVec_Rpow : ∀ (β : ZMod 5) (j : Fin 5),
        (R ^ β.val).mulVec (eVec j) = eVec (zToFin (finToZ j + β)) := by
      intro β j
      change (R ^ β.val).mulVec ((R ^ j.val).mulVec w₀) = (R ^ (zToFin (finToZ j + β)).val).mulVec w₀
      rw [Matrix.mulVec_mulVec]
      have hjv : j.val = (finToZ j).val := by
        dsimp [finToZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
      rw [hjv, projPi_pow_zmod_add X a rV β (finToZ j), add_comm β (finToZ j)]
      rfl
    -- Action of `projPi X a x` on `eVec j` matches `weylMat u a k x`!
    have hpi_factor : ∀ x : V,
        projPi X a x =
          e5 (3 * u * coordR a x * coordS a x) •
            (A ^ (coordA a x).val * (R ^ (coordR a x).val * S ^ (coordS a x).val)) := by
      intro x
      have hRS : R ^ (coordR a x).val * S ^ (coordS a x).val
          = e5 (-(3 * u * coordR a x * coordS a x)) •
              projPi X a (coordR a x • rV + coordS a x • sV) := by
        rw [projPi_pow, projPi_pow, projPi_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        congr 1
        unfold bu
        rw [det3_smul_2, det3_smul_3, det3_basis a ha0]
        congr 1; ring
      have hARS : A ^ (coordA a x).val * projPi X a (coordR a x • rV + coordS a x • sV)
          = projPi X a x := by
        rw [projPi_pow, projPi_mul, ZMod.natCast_zmod_val]
        have hbu : bu u a (coordA a x • a) (coordR a x • rV + coordS a x • sV) = 1 := by
          simp [bu, det3_smul_2, det3_self12, e5_zero]
        rw [hbu, one_smul]
        congr 1
        conv_rhs => rw [basis_expand a ha0 x]
        abel
      rw [hRS, Matrix.mul_smul, hARS, smul_smul, ← e5_add, add_neg_cancel, e5_zero, one_smul]
    have hρ_eVec : ∀ (x : V) (j : Fin 5),
        (X.ρ a x).mulVec (eVec j) =
          (ga a x * e5 (k * coordA a x + u * (3 * coordR a x * coordS a x + coordS a x * finToZ j))) •
            eVec (zToFin (finToZ j + coordR a x)) := by
      intro x j
      have hρeq : X.ρ a x = ga a x • projPi X a x := by
        unfold projPi; rw [smul_smul, mul_inv_cancel₀ (ga_ne_zero a x), one_smul]
      rw [hρeq, hpi_factor x, Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, heVec_Spow, Matrix.mulVec_smul, Matrix.mulVec_smul,
        heVec_Rpow, heVec_Apow, smul_smul, smul_smul, smul_smul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      congr 1
      rw [mul_assoc (ga a x), mul_assoc (ga a x), ← e5_add, ← e5_add]
      congr 2; ring
    -- Build nonzero morphism `f : magneticObj u a ha0 k ⟶ X`
    let fMat : Matrix (Fin (X.dim a)) (Fin ((magneticObj u a ha0 k).dim a)) ℂ :=
      Matrix.of fun r c => eVec (Fin.cast (magneticObj_dim_self u a ha0 k) c) r
    let f : magneticObj u a ha0 k ⟶ X :=
      { toFun := fun b =>
          if hb : b = a then hb.symm ▸ fMat
          else Matrix.of fun _ c => (Fin.cast (magneticObj_dim_ne u a ha0 k hb) c).elim0
        comm := fun b x => by
          by_cases hb : b = a
          · subst b
            rw [dif_pos rfl]
            apply matrix_ext_mulVec; intro v
            rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply,
              LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
              Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
            have hact : ∀ w' : Fin ((magneticObj u a ha0 k).dim a) → ℂ,
                fMat.mulVec w'
                = ∑ j : Fin 5, w' (Fin.cast (magneticObj_dim_self u a ha0 k).symm j) • eVec j := by
              intro w'; funext r
              simp only [fMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul]
              let e5eq : Fin ((magneticObj u a ha0 k).dim a) ≃ Fin 5 :=
                ⟨Fin.cast (magneticObj_dim_self u a ha0 k),
                 Fin.cast (magneticObj_dim_self u a ha0 k).symm,
                  fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
              rw [← Equiv.sum_comp e5eq.symm]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj : Fin.cast (magneticObj_dim_self u a ha0 k) (e5eq.symm j) = j := Fin.ext rfl
              rw [hj]; exact mul_comm _ _
            rw [hact, hact, Matrix.mulVec_sum]
            have hL : ∑ j : Fin 5, (((magneticObj u a ha0 k).ρ a x).mulVec v)
                    (Fin.cast (magneticObj_dim_self u a ha0 k).symm j) • eVec j
                = ∑ i : Fin 5, v (Fin.cast (magneticObj_dim_self u a ha0 k).symm i) •
                    ((ga a x * e5 (k * coordA a x + u * (3 * coordR a x * coordS a x + coordS a x * finToZ i))) •
                      eVec (zToFin (finToZ i + coordR a x))) := by
              let sh : Fin 5 ≃ Fin 5 :=
                ⟨fun i => zToFin (finToZ i + coordR a x),
                 fun j => zToFin (finToZ j - coordR a x),
                 fun i => by apply finToZ_inj; simp [finToZ_zToFin],
                 fun j => by apply finToZ_inj; simp [finToZ_zToFin]⟩
              rw [← Equiv.sum_comp sh]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_smul]
              congr 1
              simp only [Matrix.mulVec, dotProduct]
              let e5eq : Fin ((magneticObj u a ha0 k).dim a) ≃ Fin 5 :=
                ⟨Fin.cast (magneticObj_dim_self u a ha0 k),
                 Fin.cast (magneticObj_dim_self u a ha0 k).symm,
                  fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
              rw [← Equiv.sum_comp e5eq.symm, Finset.sum_eq_single i]
              · have hentry : (magneticObj u a ha0 k).ρ a x
                    (Fin.cast (magneticObj_dim_self u a ha0 k).symm (sh i)) (e5eq.symm i)
                    = ga a x * weylMat u a k x (sh i) i := by
                  simp only [magneticObj, dite_true, Matrix.of_apply]
                  congr 1
                rw [hentry]
                simp only [weylMat, Matrix.of_apply, sh, Equiv.coe_fn_mk, finToZ_zToFin, ite_true]
                exact mul_comm _ _
              · intro j _ hji
                have hentry : (magneticObj u a ha0 k).ρ a x
                    (Fin.cast (magneticObj_dim_self u a ha0 k).symm (sh i)) (e5eq.symm j)
                    = ga a x * weylMat u a k x (sh i) j := by
                  simp only [magneticObj, dite_true, Matrix.of_apply]
                  congr 1
                rw [hentry]
                have hne : finToZ i + coordR a x ≠ finToZ j + coordR a x := fun h =>
                  hji (finToZ_inj (by linear_combination h)).symm
                simp only [weylMat, Matrix.of_apply, sh, Equiv.coe_fn_mk, finToZ_zToFin,
                  if_neg hne, mul_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hL]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.mulVec_smul, hρ_eVec]
          · ext r c; exact (Fin.cast (magneticObj_dim_ne u a ha0 k hb) c).elim0 }
    have hfne : f ≠ 0 := by
      intro hf0
      apply hw₀ne; funext r
      have h0 := congrFun (congrFun (congrArg (fun m : magneticObj u a ha0 k ⟶ X => m.toFun a) hf0) r)
        (Fin.cast (magneticObj_dim_self u a ha0 k).symm 0)
      have he0 : eVec 0 = w₀ := by simp [eVec]
      simp only [f, dite_true, fMat, zero_toFun, Matrix.of_apply, Matrix.zero_apply] at h0
      have hc0 : Fin.cast (magneticObj_dim_self u a ha0 k)
          (Fin.cast (magneticObj_dim_self u a ha0 k).symm (0 : Fin 5)) = 0 := Fin.ext rfl
      rw [hc0, he0] at h0
      exact h0
    have : Simple (magneticObj u a ha0 k) := magneticObj_simple u hu a ha0 k
    have : IsIso f := isIso_of_hom_simple hfne
    exact ⟨simpleIdxEquiv.symm (Sum.inr ⟨⟨a, ha0⟩, k⟩),
      ⟨(asIso f).symm.trans (eqToIso (by simp [simpleObj, simpleObjOfIdx]))⟩⟩

/-! ### Maschke complement and finite semisimplicity -/

private lemma splitIsoOfIsCompl {u : ZMod 5} (X : Obj u)
    (S T : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ))
    (hS : ∀ a x v, v ∈ S a → (X.ρ a x).mulVec v ∈ S a)
    (hT : ∀ a x v, v ∈ T a → (X.ρ a x).mulVec v ∈ T a)
    (hdisj : ∀ a, Disjoint (S a) (T a))
    (hdim : ∀ a, Module.finrank ℂ (S a) + Module.finrank ℂ (T a) = X.dim a) :
    Nonempty (X ≅ biprodObj ![subObj X S hS, subObj X T hT]) := by
  let F : Fin 2 → Obj u := ![subObj X S hS, subObj X T hT]
  let f0 : F 0 ≅ subObj X S hS := eqToIso rfl
  let f1 : F 1 ≅ subObj X T hT := eqToIso rfl
  let g : biprodObj F ⟶ X :=
    biprodπ F 0 ≫ f0.hom ≫ subObjIncl X S hS + biprodπ F 1 ≫ f1.hom ≫ subObjIncl X T hT
  have hbij : ∀ a : V, Function.Bijective (g.toFun a).mulVecLin := by
    intro a
    have hdimF : (biprodObj F).dim a = X.dim a := by
      change ∑ j : Fin 2, (F j).dim a = X.dim a
      rw [Fin.sum_univ_two]
      exact hdim a
    have hfr : Module.finrank ℂ (Fin ((biprodObj F).dim a) → ℂ) = Module.finrank ℂ (Fin (X.dim a) → ℂ) := by
      rw [hdimF]
    suffices hinj : Function.Injective (g.toFun a).mulVecLin by
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    let v0 : Fin ((subObj X S hS).dim a) → ℂ := ((biprodπ F 0 ≫ f0.hom).toFun a).mulVec v
    let v1 : Fin ((subObj X T hT).dim a) → ℂ := ((biprodπ F 1 ≫ f1.hom).toFun a).mulVec v
    have hv' : ((subObjIncl X S hS).toFun a).mulVec v0 + ((subObjIncl X T hT).toFun a).mulVec v1 = 0 := by
      rw [Matrix.mulVecLin_apply] at hv
      have hsplit : g.toFun a =
          (subObjIncl X S hS).toFun a * (biprodπ F 0 ≫ f0.hom).toFun a +
          (subObjIncl X T hT).toFun a * (biprodπ F 1 ≫ f1.hom).toFun a := by
        dsimp only [g]
        rw [add_toFun, ← Category.assoc (biprodπ F 0), ← Category.assoc (biprodπ F 1),
          comp_toFun, comp_toFun, comp_toFun, comp_toFun]
      rw [hsplit, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv
      exact hv
    have hmemS : ((subObjIncl X S hS).toFun a).mulVec v0 ∈ S a := by
      rw [← subObjIncl_range X S hS a]; exact ⟨v0, rfl⟩
    have hmemT : ((subObjIncl X T hT).toFun a).mulVec v1 ∈ T a := by
      rw [← subObjIncl_range X T hT a]; exact ⟨v1, rfl⟩
    have hS0 : ((subObjIncl X S hS).toFun a).mulVec v0 = 0 := by
      have hnegT : -((subObjIncl X T hT).toFun a).mulVec v1 ∈ T a := Submodule.neg_mem _ hmemT
      have heq : ((subObjIncl X S hS).toFun a).mulVec v0 = -((subObjIncl X T hT).toFun a).mulVec v1 :=
        eq_neg_of_add_eq_zero_left hv'
      rw [heq] at hmemS
      have h0 : -((subObjIncl X T hT).toFun a).mulVec v1 = 0 :=
        Submodule.disjoint_def.mp (hdisj a) _ hmemS hnegT
      rw [heq, h0]
    have hT0 : ((subObjIncl X T hT).toFun a).mulVec v1 = 0 := by
      rw [hS0, zero_add] at hv'; exact hv'
    have hv0 : v0 = 0 := (subObjIncl_injective X S hS a) (by simpa [map_zero] using hS0)
    have hv1 : v1 = 0 := (subObjIncl_injective X T hT a) (by simpa [map_zero] using hT0)
    have hp0v : ((biprodπ F 0).toFun a).mulVec v = 0 := by
      have h1 : (f0.inv.toFun a).mulVec v0 = 0 := by rw [hv0, Matrix.mulVec_zero]
      dsimp only [v0] at h1
      rw [Matrix.mulVec_mulVec, ← comp_toFun, Category.assoc, f0.hom_inv_id, Category.comp_id] at h1
      exact h1
    have hp1v : ((biprodπ F 1).toFun a).mulVec v = 0 := by
      have h1 : (f1.inv.toFun a).mulVec v1 = 0 := by rw [hv1, Matrix.mulVec_zero]
      dsimp only [v1] at h1
      rw [Matrix.mulVec_mulVec, ← comp_toFun, Category.assoc, f1.hom_inv_id, Category.comp_id] at h1
      exact h1
    have hid : v = ((∑ j : Fin 2, biprodπ F j ≫ biprodι F j).toFun a).mulVec v := by
      rw [sum_biprodπ_comp_biprodι, id_toFun, Matrix.one_mulVec]
    rw [hid, sum_toFun, Fin.sum_univ_two, Matrix.add_mulVec, comp_toFun, comp_toFun,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hp0v, hp1v, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero]
  have : IsIso g := (isIso_iff_bijective g).mpr hbij
  exact ⟨(asIso g).symm⟩

/-- Projective Maschke complement: every invariant family of subspaces has an invariant complement
and splits `X` as a direct sum. -/
lemma maschke_split {u : ZMod 5} (X : Obj u)
    (S : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ))
    (hS : ∀ a x v, v ∈ S a → (X.ρ a x).mulVec v ∈ S a) :
    ∃ (T : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ))
      (hT : ∀ a x v, v ∈ T a → (X.ρ a x).mulVec v ∈ T a),
      (∀ a, Module.finrank ℂ (S a) + Module.finrank ℂ (T a) = X.dim a) ∧
      Nonempty (X ≅ biprodObj ![subObj X S hS, subObj X T hT]) := by
  classical
  -- Choose an arbitrary linear projection `p0 a` onto `S a`
  have hexP : ∀ a : V, ∃ p0 : (Fin (X.dim a) → ℂ) →ₗ[ℂ] (Fin (X.dim a) → ℂ),
      (∀ v, p0 v ∈ S a) ∧ (∀ v ∈ S a, p0 v = v) := by
    intro a
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl (S a)
    let p0 : (Fin (X.dim a) → ℂ) →ₗ[ℂ] (Fin (X.dim a) → ℂ) :=
      (S a).subtype.comp (Submodule.projectionOnto (S a) U hU)
    refine ⟨p0, fun v => (Submodule.projectionOnto (S a) U hU v).2, fun v hv => ?_⟩
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hU ⟨v, hv⟩)
  choose p0 hp0_mem hp0_id using hexP
  -- Projective Maschke average `P : X ⟶ X`
  let Pmat : ∀ a : V, Matrix (Fin (X.dim a)) (Fin (X.dim a)) ℂ := fun a =>
    (125 : ℂ)⁻¹ • ∑ x : V, ((γ u a x (-x))⁻¹ • X.ρ a (-x)) * matOfLin (p0 a) * X.ρ a x
  have hPcomm : ∀ a y, Pmat a * X.ρ a y = X.ρ a y * Pmat a := by
    intro a y
    simp only [Pmat, Matrix.smul_mul, Matrix.mul_smul, mat_sum_mul, mat_mul_sum]
    congr 1
    let sh : V ≃ V := Equiv.addRight y
    rw [← Equiv.sum_comp sh.symm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hz : sh.symm z + y = z := Equiv.apply_symm_apply sh z
    let x := sh.symm z
    have hneg : y + (-z) = -x := by
      have : z = x + y := hz.symm
      rw [this]; abel
    calc (γ u a x (-x))⁻¹ • (X.ρ a (-x) * matOfLin (p0 a) * X.ρ a x * X.ρ a y)
        = ((γ u a x (-x))⁻¹ * γ u a x y) • (X.ρ a (-x) * matOfLin (p0 a) * X.ρ a z) := by
          rw [Matrix.mul_assoc _ (X.ρ a x), X.ρ_mul, hz, Matrix.mul_smul, smul_smul]
      _ = ((γ u a z (-z))⁻¹ * γ u a y (-z)) • (X.ρ a (-x) * matOfLin (p0 a) * X.ρ a z) := by
          congr 1
          have hcoc := γExp_cocycle u a x y (-z)
          rw [hz, hneg] at hcoc
          have hsub : -γExp u a x (-x) + γExp u a x y = -γExp u a z (-z) + γExp u a y (-z) := by
            linear_combination hcoc
          have he := congrArg e5 hsub
          simpa only [γ, e5_add, e5_neg] using he
      _ = (γ u a z (-z))⁻¹ • (X.ρ a y * (X.ρ a (-z) * matOfLin (p0 a) * X.ρ a z)) := by
          rw [← Matrix.mul_assoc (X.ρ a y), ← Matrix.mul_assoc (X.ρ a y), X.ρ_mul, hneg,
            Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  let P : X ⟶ X := ⟨Pmat, hPcomm⟩
  have hP_mem : ∀ a v, (P.toFun a).mulVec v ∈ S a := by
    intro a v
    change (Pmat a).mulVec v ∈ S a
    simp only [Pmat, Matrix.smul_mulVec, Matrix.sum_mulVec]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => ?_)
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    refine Submodule.smul_mem _ _ ?_
    have hv1 : (matOfLin (p0 a) * X.ρ a x).mulVec v ∈ S a := by
      rw [← Matrix.mulVec_mulVec]
      change (matOfLin (p0 a)).mulVecLin ((X.ρ a x).mulVec v) ∈ S a
      rw [mulVecLin_matOfLin]; exact hp0_mem a _
    exact hS a (-x) _ hv1
  have hP_id : ∀ a v, v ∈ S a → (P.toFun a).mulVec v = v := by
    intro a v hv
    change (Pmat a).mulVec v = v
    simp only [Pmat, Matrix.smul_mulVec, Matrix.sum_mulVec]
    have hterm : ∀ x : V, (((γ u a x (-x))⁻¹ • X.ρ a (-x)) * matOfLin (p0 a) * X.ρ a x).mulVec v = v := by
      intro x
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hvx : (X.ρ a x).mulVec v ∈ S a := hS a x v hv
      have hp : (matOfLin (p0 a)).mulVec ((X.ρ a x).mulVec v) = (X.ρ a x).mulVec v := by
        change (matOfLin (p0 a)).mulVecLin _ = _
        rw [mulVecLin_matOfLin]; exact hp0_id a _ hvx
      rw [hp, Matrix.mulVec_mulVec, X.neg_mul_ρ, Matrix.one_mulVec]
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_const, Finset.card_univ, card_V,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  let T : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ) := fun a => LinearMap.ker (P.toFun a).mulVecLin
  have hT : ∀ a x v, v ∈ T a → (X.ρ a x).mulVec v ∈ T a := by
    intro a x v hv
    change (P.toFun a).mulVec ((X.ρ a x).mulVec v) = 0
    have hv0 : (P.toFun a).mulVec v = 0 := hv
    rw [Matrix.mulVec_mulVec, P.comm, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
  have hdisj : ∀ a, Disjoint (S a) (T a) := by
    intro a
    rw [Submodule.disjoint_def]
    intro v hvS hvT
    have h1 := hP_id a v hvS
    have h2 : (P.toFun a).mulVec v = 0 := hvT
    rw [h2] at h1; exact h1.symm
  have hcodisj : ∀ a, S a ⊔ T a = ⊤ := by
    intro a
    rw [eq_top_iff]; intro v _
    have hde : v = (P.toFun a).mulVec v + (v - (P.toFun a).mulVec v) := by abel
    rw [hde]
    refine Submodule.add_mem_sup (hP_mem a v) ?_
    change (P.toFun a).mulVec (v - (P.toFun a).mulVec v) = 0
    rw [Matrix.mulVec_sub, hP_id a _ (hP_mem a v), sub_self]
  have hdim : ∀ a, Module.finrank ℂ (S a) + Module.finrank ℂ (T a) = X.dim a := by
    intro a
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (S a) (T a)
    rw [hcodisj a, (hdisj a).eq_bot, finrank_bot, add_zero, finrank_top, Module.finrank_pi,
      Fintype.card_fin] at h1
    exact h1.symm
  exact ⟨T, hT, hdim, splitIsoOfIsCompl X S T hS hT hdisj hdim⟩

/-- Canonical isomorphism `biprodObj F ≅ ⨁ F` for any finite family `F : J → Obj u`. -/
noncomputable def biprodObjIsoBiproduct {u : ZMod 5} {J : Type} [Fintype J] [DecidableEq J]
    (F : J → Obj u) : biprodObj F ≅ ⨁ F where
  hom := ∑ j : J, biprodπ F j ≫ biproduct.ι F j
  inv := ∑ j : J, biproduct.π F j ≫ biprodι F j
  hom_inv_id := by
    rw [Preadditive.sum_comp]
    have hterm : ∀ i : J,
        (biprodπ F i ≫ biproduct.ι F i) ≫ (∑ j : J, biproduct.π F j ≫ biprodι F j)
        = biprodπ F i ≫ biprodι F i := by
      intro i
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · rw [Category.assoc, ← Category.assoc (biproduct.ι F i), biproduct.ι_π_self, Category.id_comp]
      · intro j _ hji
        rw [Category.assoc, ← Category.assoc (biproduct.ι F i), biproduct.ι_π_ne _ (Ne.symm hji),
          zero_comp, comp_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun i _ => hterm i, sum_biprodπ_comp_biprodι]
  inv_hom_id := by
    rw [Preadditive.sum_comp]
    have hterm : ∀ i : J,
        (biproduct.π F i ≫ biprodι F i) ≫ (∑ j : J, biprodπ F j ≫ biproduct.ι F j)
        = biproduct.π F i ≫ biproduct.ι F i := by
      intro i
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · rw [Category.assoc, ← Category.assoc (biprodι F i), biprodι_comp_biprodπ_self, Category.id_comp]
      · intro j _ hji
        rw [Category.assoc, ← Category.assoc (biprodι F i), biprodι_comp_biprodπ_ne F (Ne.symm hji),
          zero_comp, comp_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun i _ => hterm i, biproduct.total]

/-- Combining a pair biproduct `![A, B]` with `A ≅ A₀` and `B ≅ biprodObj Gk` into `biprodObj (Fin.cons A₀ Gk)`. -/
private noncomputable def biprodJoinIso {u : ZMod 5} {A B A₀ : Obj u} {k : ℕ} {Gk : Fin k → Obj u}
    (eA : A ≅ A₀) (eB : B ≅ biprodObj Gk) :
    biprodObj ![A, B] ≅ biprodObj (Fin.cons A₀ Gk) := by
  let F2 : Fin 2 → Obj u := ![A, B]
  let G : Fin (k + 1) → Obj u := Fin.cons A₀ Gk
  let f0 : F2 0 ≅ A := eqToIso rfl
  let f1 : F2 1 ≅ B := eqToIso rfl
  let e0 : G 0 ≅ A₀ := eqToIso rfl
  let es : ∀ m : Fin k, G m.succ ≅ Gk m := fun m => eqToIso rfl
  let h1 : biprodObj F2 ⟶ biprodObj G :=
    biprodπ F2 0 ≫ f0.hom ≫ eA.hom ≫ e0.inv ≫ biprodι G 0 +
    biprodπ F2 1 ≫ f1.hom ≫ eB.hom ≫ (∑ m : Fin k, biprodπ Gk m ≫ (es m).inv ≫ biprodι G m.succ)
  let h2 : biprodObj G ⟶ biprodObj F2 :=
    biprodπ G 0 ≫ e0.hom ≫ eA.inv ≫ f0.inv ≫ biprodι F2 0 +
    (∑ m : Fin k, biprodπ G m.succ ≫ (es m).hom ≫ biprodι Gk m) ≫ eB.inv ≫ f1.inv ≫ biprodι F2 1
  refine ⟨h1, h2, ?_, ?_⟩
  · dsimp only [h1, h2]
    rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
    have h00 : (biprodπ F2 0 ≫ f0.hom ≫ eA.hom ≫ e0.inv ≫ biprodι G 0) ≫
        (biprodπ G 0 ≫ e0.hom ≫ eA.inv ≫ f0.inv ≫ biprodι F2 0) = biprodπ F2 0 ≫ biprodι F2 0 := by
      simp only [Category.assoc]
      rw [← Category.assoc (biprodι G 0), biprodι_comp_biprodπ_self, Category.id_comp,
        ← Category.assoc e0.inv, e0.inv_hom_id, Category.id_comp,
        ← Category.assoc eA.hom, eA.hom_inv_id, Category.id_comp,
        ← Category.assoc f0.hom, f0.hom_inv_id, Category.id_comp]
    have h01 : (biprodπ F2 0 ≫ f0.hom ≫ eA.hom ≫ e0.inv ≫ biprodι G 0) ≫
        ((∑ m : Fin k, biprodπ G m.succ ≫ (es m).hom ≫ biprodι Gk m) ≫ eB.inv ≫ f1.inv ≫ biprodι F2 1) = 0 := by
      have hz : biprodι G 0 ≫ (∑ m : Fin k, biprodπ G m.succ ≫ (es m).hom ≫ biprodι Gk m) = 0 := by
        rw [Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [← Category.assoc, biprodι_comp_biprodπ_ne G (Fin.succ_ne_zero m).symm, zero_comp]
      simp only [Category.assoc]
      rw [← Category.assoc (biprodι G 0), hz, zero_comp, comp_zero, comp_zero, comp_zero, comp_zero]
    have h10 : (biprodπ F2 1 ≫ f1.hom ≫ eB.hom ≫ (∑ m : Fin k, biprodπ Gk m ≫ (es m).inv ≫ biprodι G m.succ)) ≫
        (biprodπ G 0 ≫ e0.hom ≫ eA.inv ≫ f0.inv ≫ biprodι F2 0) = 0 := by
      have hz : (∑ m : Fin k, biprodπ Gk m ≫ (es m).inv ≫ biprodι G m.succ) ≫ biprodπ G 0 = 0 := by
        rw [Preadditive.sum_comp]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [Category.assoc, Category.assoc, biprodι_comp_biprodπ_ne G (Fin.succ_ne_zero m),
          comp_zero, comp_zero]
      simp only [Category.assoc]
      rw [← Category.assoc (∑ m : Fin k, _), hz, zero_comp, comp_zero, comp_zero, comp_zero]
    have h11 : (biprodπ F2 1 ≫ f1.hom ≫ eB.hom ≫ (∑ m : Fin k, biprodπ Gk m ≫ (es m).inv ≫ biprodι G m.succ)) ≫
        ((∑ m : Fin k, biprodπ G m.succ ≫ (es m).hom ≫ biprodι Gk m) ≫ eB.inv ≫ f1.inv ≫ biprodι F2 1)
        = biprodπ F2 1 ≫ biprodι F2 1 := by
      have hmid : (∑ m : Fin k, biprodπ Gk m ≫ (es m).inv ≫ biprodι G m.succ) ≫
          (∑ r : Fin k, biprodπ G r.succ ≫ (es r).hom ≫ biprodι Gk r) = 𝟙 (biprodObj Gk) := by
        rw [Preadditive.sum_comp]
        have ht : ∀ m : Fin k, (biprodπ Gk m ≫ (es m).inv ≫ biprodι G m.succ) ≫
            (∑ r : Fin k, biprodπ G r.succ ≫ (es r).hom ≫ biprodι Gk r)
            = biprodπ Gk m ≫ biprodι Gk m := by
          intro m
          rw [Preadditive.comp_sum, Finset.sum_eq_single m]
          · simp only [Category.assoc]
            rw [← Category.assoc (biprodι G m.succ), biprodι_comp_biprodπ_self, Category.id_comp,
              ← Category.assoc (es m).inv, (es m).inv_hom_id, Category.id_comp]
          · intro r _ hrm
            simp only [Category.assoc]
            rw [← Category.assoc (biprodι G m.succ),
              biprodι_comp_biprodπ_ne G (fun h => hrm (Fin.succ_injective _ h).symm),
              zero_comp, comp_zero, comp_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl fun m _ => ht m, sum_biprodπ_comp_biprodι]
      simp only [Category.assoc]
      rw [← Category.assoc (∑ m : Fin k, _), hmid, Category.id_comp,
        ← Category.assoc eB.hom, eB.hom_inv_id, Category.id_comp,
        ← Category.assoc f1.hom, f1.hom_inv_id, Category.id_comp]
    rw [h00, h01, h10, h11, add_zero, zero_add]
    have hsum2 := sum_biprodπ_comp_biprodι F2
    simpa [Fin.sum_univ_two] using hsum2
  · dsimp only [h1, h2]
    rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
    have h00 : (biprodπ G 0 ≫ e0.hom ≫ eA.inv ≫ f0.inv ≫ biprodι F2 0) ≫
        (biprodπ F2 0 ≫ f0.hom ≫ eA.hom ≫ e0.inv ≫ biprodι G 0) = biprodπ G 0 ≫ biprodι G 0 := by
      simp only [Category.assoc]
      rw [← Category.assoc (biprodι F2 0), biprodι_comp_biprodπ_self, Category.id_comp,
        ← Category.assoc f0.inv, f0.inv_hom_id, Category.id_comp,
        ← Category.assoc eA.inv, eA.inv_hom_id, Category.id_comp,
        ← Category.assoc e0.hom, e0.hom_inv_id, Category.id_comp]
    have h01 : (biprodπ G 0 ≫ e0.hom ≫ eA.inv ≫ f0.inv ≫ biprodι F2 0) ≫
        (biprodπ F2 1 ≫ f1.hom ≫ eB.hom ≫ (∑ m : Fin k, biprodπ Gk m ≫ (es m).inv ≫ biprodι G m.succ)) = 0 := by
      simp only [Category.assoc]
      rw [← Category.assoc (biprodι F2 0), biprodι_comp_biprodπ_ne F2 (by decide),
        zero_comp, comp_zero, comp_zero, comp_zero, comp_zero]
    have h10 : ((∑ m : Fin k, biprodπ G m.succ ≫ (es m).hom ≫ biprodι Gk m) ≫ eB.inv ≫ f1.inv ≫ biprodι F2 1) ≫
        (biprodπ F2 0 ≫ f0.hom ≫ eA.hom ≫ e0.inv ≫ biprodι G 0) = 0 := by
      simp only [Category.assoc]
      rw [← Category.assoc (biprodι F2 1), biprodι_comp_biprodπ_ne F2 (by decide),
        zero_comp, comp_zero, comp_zero, comp_zero]
    have h11 : ((∑ m : Fin k, biprodπ G m.succ ≫ (es m).hom ≫ biprodι Gk m) ≫ eB.inv ≫ f1.inv ≫ biprodι F2 1) ≫
        (biprodπ F2 1 ≫ f1.hom ≫ eB.hom ≫ (∑ r : Fin k, biprodπ Gk r ≫ (es r).inv ≫ biprodι G r.succ))
        = ∑ m : Fin k, biprodπ G m.succ ≫ biprodι G m.succ := by
      simp only [Category.assoc]
      rw [← Category.assoc (biprodι F2 1), biprodι_comp_biprodπ_self, Category.id_comp,
        ← Category.assoc f1.inv, f1.inv_hom_id, Category.id_comp,
        ← Category.assoc eB.inv, eB.inv_hom_id, Category.id_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Preadditive.comp_sum, Finset.sum_eq_single m]
      · simp only [Category.assoc]
        rw [← Category.assoc (biprodι Gk m), biprodι_comp_biprodπ_self, Category.id_comp,
          ← Category.assoc (es m).hom, (es m).hom_inv_id, Category.id_comp]
      · intro r _ hrm
        simp only [Category.assoc]
        rw [← Category.assoc (biprodι Gk m), biprodι_comp_biprodπ_ne Gk hrm.symm,
          zero_comp, comp_zero, comp_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h00, h01, h10, h11, add_zero, zero_add]
    have hsumG := sum_biprodπ_comp_biprodι G
    rw [Fin.sum_univ_succ] at hsumG
    exact hsumG

/-- Total dimension of an object in `Obj u`. -/
def totalDim {u : ZMod 5} (X : Obj u) : ℕ := ∑ a : V, X.dim a

lemma semisimple_aux (u : ZMod 5) (hu : u ≠ 0) :
    ∀ n : ℕ, ∀ X : Obj u, totalDim X = n →
      ∃ (k : ℕ) (idx : Fin k → Fin 745),
        Nonempty (X ≅ biprodObj fun m => simpleObj u (idx m)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro X hX
    by_cases hn0 : n = 0
    · subst hn0
      have hX0 : ∀ a : V, X.dim a = 0 := fun a =>
        Finset.sum_eq_zero_iff.mp hX a (Finset.mem_univ a)
      refine ⟨0, Fin.elim0, ⟨{
        hom := ⟨fun a => Matrix.of fun r c => (Fin.cast (hX0 a) c).elim0,
          fun a x => by ext r c; exact (Fin.cast (hX0 a) c).elim0⟩
        inv := ⟨fun a => Matrix.of fun r c => (Fin.cast (hX0 a) r).elim0,
          fun a x => by ext r c; exact (Fin.cast (hX0 a) r).elim0⟩
        hom_inv_id := Hom.ext fun a => by ext r c; exact (Fin.cast (hX0 a) c).elim0
        inv_hom_id := Hom.ext fun a => by ext r c; exact (Fin.cast (by simp [biprodObj]) c).elim0
      }⟩⟩
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      -- Find an invariant family `S` of minimal positive total dimension
      let Pdim : ℕ → Prop := fun d => 0 < d ∧
        ∃ (S : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ)),
          (∀ a x v, v ∈ S a → (X.ρ a x).mulVec v ∈ S a) ∧
          (∑ a : V, Module.finrank ℂ (S a)) = d
      have hexP : ∃ d, Pdim d := by
        refine ⟨n, hnpos, fun _ => ⊤, fun _ _ _ _ => trivial, ?_⟩
        simpa [finrank_top, Module.finrank_pi, totalDim] using hX
      classical
      let dmin := Nat.find hexP
      have hdmin : Pdim dmin := Nat.find_spec hexP
      have hmin : ∀ d, d < dmin → ¬ Pdim d := fun d hd => Nat.find_min hexP hd
      rcases hdmin with ⟨hdpos, S, hS, hSdim⟩
      -- `subObj X S hS` is simple by minimality of `dmin`!
      have hSsimple : Simple (subObj X S hS) := by
        refine Simple.mk fun {Y} f hf => ?_
        have hinj := (mono_iff_injective f).mp hf
        constructor
        · intro hiso hf0
          have hbij := (isIso_iff_bijective f).mp hiso
          have hY0 : ∀ a, (subObj X S hS).dim a = 0 := fun a => by
            by_contra hne
            have hp : 0 < (subObj X S hS).dim a := Nat.pos_of_ne_zero hne
            obtain ⟨v, hv⟩ := (hbij a).2 (Pi.single ⟨0, hp⟩ 1)
            rw [hf0, zero_toFun, Matrix.mulVecLin_zero, LinearMap.zero_apply] at hv
            have := congrFun hv ⟨0, hp⟩; simp at this
          have hsum0 : ∑ a : V, Module.finrank ℂ (S a) = 0 :=
            Finset.sum_eq_zero fun a _ => hY0 a
          omega
        · intro hfne
          -- Push `range f` into `X` via `subObjIncl X S hS`
          let g : Y ⟶ X := f ≫ subObjIncl X S hS
          let R : ∀ a : V, Submodule ℂ (Fin (X.dim a) → ℂ) :=
            fun a => LinearMap.range (g.toFun a).mulVecLin
          have hRinv : ∀ a x v, v ∈ R a → (X.ρ a x).mulVec v ∈ R a := by
            intro a x v hv
            rcases hv with ⟨w, rfl⟩
            refine ⟨(Y.ρ a x).mulVec w, ?_⟩
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, g.comm]
          have hRle : ∀ a, R a ≤ S a := fun a v hv => by
            rcases hv with ⟨w, rfl⟩
            have hmem : ((subObjIncl X S hS).toFun a).mulVec ((f.toFun a).mulVec w) ∈ S a := by
              rw [← subObjIncl_range X S hS a]; exact ⟨_, rfl⟩
            simpa [g, comp_toFun, Matrix.mulVec_mulVec] using hmem
          have hRdim_eq : ∀ a, Module.finrank ℂ (R a) = Y.dim a := fun a => by
            have hginj : Function.Injective (g.toFun a).mulVecLin := by
              have hcomp : (g.toFun a).mulVecLin =
                  ((subObjIncl X S hS).toFun a).mulVecLin.comp (f.toFun a).mulVecLin := by
                ext v; simp [g, comp_toFun, Matrix.mulVecLin_mul]
              rw [hcomp]
              exact (subObjIncl_injective X S hS a).comp (hinj a)
            have h1 := LinearMap.finrank_range_of_inj hginj
            simpa [R, Module.finrank_pi] using h1
          have hRpos : 0 < ∑ a : V, Module.finrank ℂ (R a) := by
            by_contra h0
            have h0' : ∑ a : V, Module.finrank ℂ (R a) = 0 := by omega
            apply hfne; refine Hom.ext fun a => ?_
            have hYa : Y.dim a = 0 := by
              rw [← hRdim_eq a]
              exact Finset.sum_eq_zero_iff.mp h0' a (Finset.mem_univ a)
            ext r c; exact (Fin.cast hYa c).elim0
          have hRle_sum : ∑ a : V, Module.finrank ℂ (R a) ≤ dmin := by
            rw [← hSdim]
            exact Finset.sum_le_sum fun a _ => Submodule.finrank_mono (hRle a)
          have hReq_sum : ∑ a : V, Module.finrank ℂ (R a) = dmin := by
            by_contra hne
            have hlt : ∑ a : V, Module.finrank ℂ (R a) < dmin := Nat.lt_of_le_of_ne hRle_sum hne
            exact hmin _ hlt ⟨hRpos, R, hRinv, rfl⟩
          have hdim_eq : ∀ a : V, Y.dim a = (subObj X S hS).dim a := by
            intro a
            rw [← hRdim_eq a]
            have hle : ∀ b ∈ (Finset.univ : Finset V), Module.finrank ℂ (R b) ≤ Module.finrank ℂ (S b) :=
              fun b _ => Submodule.finrank_mono (hRle b)
            have hsum_eq : ∑ b : V, Module.finrank ℂ (R b) = ∑ b : V, Module.finrank ℂ (S b) :=
              hReq_sum.trans hSdim.symm
            exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq a (Finset.mem_univ a)
          rw [isIso_iff_bijective]
          intro a
          have hfr : Module.finrank ℂ (Fin (Y.dim a) → ℂ) =
              Module.finrank ℂ (Fin ((subObj X S hS).dim a) → ℂ) := by
            simp [hdim_eq a]
          exact ⟨hinj a, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp (hinj a)⟩
      -- Identify `subObj X S hS ≅ simpleObj u i₀` and split via Maschke
      obtain ⟨i₀, ⟨eS⟩⟩ := simpleObj_complete u hu (subObj X S hS)
      obtain ⟨T, hT, hSTdim, ⟨eSplit⟩⟩ := maschke_split X S hS
      have hTtotal : totalDim (subObj X T hT) < n := by
        have hsum : dmin + totalDim (subObj X T hT) = n := by
          rw [← hSdim, ← hX]
          unfold totalDim subObj
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => hSTdim a
        omega
      obtain ⟨k, idx, ⟨eT⟩⟩ := ih (totalDim (subObj X T hT)) hTtotal (subObj X T hT) rfl
      let idx' : Fin (k + 1) → Fin 745 := Fin.cons i₀ idx
      have hcons : (fun m : Fin (k + 1) => simpleObj u (idx' m)) =
          Fin.cons (simpleObj u i₀) (fun m => simpleObj u (idx m)) := by
        funext m; refine Fin.cases rfl (fun _ => rfl) m
      exact ⟨k + 1, idx',
        ⟨eSplit.trans ((biprodJoinIso eS eT).trans (eqToIso (congrArg biprodObj hcons.symm)))⟩⟩

lemma semisimple (u : ZMod 5) (hu : u ≠ 0) (X : Obj u) :
    ∃ (k : ℕ) (idx : Fin k → Fin 745), Nonempty (X ≅ ⨁ fun m => simpleObj u (idx m)) := by
  obtain ⟨k, idx, ⟨e⟩⟩ := semisimple_aux u hu (totalDim X) X rfl
  exact ⟨k, idx, ⟨e.trans (biprodObjIsoBiproduct fun m => simpleObj u (idx m))⟩⟩

end ARXIV1805_05736

namespace ARXIV1805_05736

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.Limits Finset
open scoped Matrix

/-! ### Homogeneous trace formulas for double braiding and Whitehead braid -/

private lemma tvec_at_symm {u : ZMod 5} (X Y : Obj u) (c a b : V) (hab : a + b = c)
    (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ)
    (i : Fin (X.dim a)) (j : Fin (Y.dim b)) :
    tvec X Y c a b hab v w ((tenEquiv X Y c).symm ⟨⟨a, b, hab⟩, i, j⟩) = v i * w j := by
  have h1 : tvec X Y c a b hab v w =
      ∑ i' : Fin (X.dim a), ∑ j' : Fin (Y.dim b),
        (v i' * w j') • Pi.single ((tenEquiv X Y c).symm ⟨⟨a, b, hab⟩, i', j'⟩) 1 :=
    tvec_expand X Y c a b hab v w
  rw [h1]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    (tenEquiv X Y c).symm.injective.eq_iff, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ => ?_
    simp [hi'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Trace of any endomorphism of `tenObj X Y` when `X` is supported at `a` and `Y` at `b`. -/
lemma ribbonEndTrace_ten_homog {u : ZMod 5} (X Y : Obj u) (a b : V)
    (hX : ∀ c, c ≠ a → X.dim c = 0) (hY : ∀ c, c ≠ b → Y.dim c = 0)
    (f : tenObj X Y ⟶ tenObj X Y) :
    unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace f) =
      ∑ i : Fin (X.dim a), ∑ j : Fin (Y.dim b),
        ((f.toFun (a + b)).mulVec (tvec X Y (a + b) a b rfl (Pi.single i 1) (Pi.single j 1)))
          ((tenEquiv X Y (a + b)).symm ⟨⟨a, b, rfl⟩, i, j⟩) := by
  rw [unitEndEquiv_ribbonEndTrace]
  have hzero : ∀ c : V, c ≠ a + b → Matrix.trace (f.toFun c) = 0 := by
    intro c hc
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_eq_zero fun q _ => ?_
    rcases hq : tenEquiv X Y c q with ⟨p, i, j⟩
    by_cases hpa : p.fst = a
    · have hpb : p.snd ≠ b := fun h => hc (by rw [← p.sum_eq, hpa, h])
      exact (Fin.cast (hY p.snd hpb) j).elim0
    · exact (Fin.cast (hX p.fst hpa) i).elim0
  rw [Finset.sum_eq_single (a + b)]
  · simp only [Matrix.trace, Matrix.diag]
    rw [← Equiv.sum_comp (tenEquiv X Y (a + b)).symm, Fintype.sum_sigma]
    rw [Finset.sum_eq_single (⟨a, b, rfl⟩ : PairSum (a + b))]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [tvec_single, mulVec_single_one]
    · intro p _ hp
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hpa : p.fst = a
      · have hpb : p.snd ≠ b := fun h => hp (PairSum.ext hpa h)
        exact (Fin.cast (hY p.snd hpb) j).elim0
      · exact (Fin.cast (hX p.fst hpa) i).elim0
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc; exact hzero c hc
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Double braiding trace on homogeneous objects `X` (flux `a`) and `Y` (flux `b`). -/
lemma ribbonEndTrace_doubleBraid_homog {u : ZMod 5} (X Y : Obj u) (a b : V)
    (hX : ∀ c, c ≠ a → X.dim c = 0) (hY : ∀ c, c ≠ b → Y.dim c = 0) :
    unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace ((β_ X Y).hom ≫ (β_ Y X).hom)) =
      Matrix.trace (X.ρ a b) * Matrix.trace (Y.ρ b a) := by
  change unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace (braidHom X Y ≫ braidHom Y X)) = _
  rw [ribbonEndTrace_ten_homog X Y a b hX hY]
  have hterm : ∀ (i : Fin (X.dim a)) (j : Fin (Y.dim b)),
      (((braidHom X Y ≫ braidHom Y X).toFun (a + b)).mulVec
          (tvec X Y (a + b) a b rfl (Pi.single i 1) (Pi.single j 1)))
        ((tenEquiv X Y (a + b)).symm ⟨⟨a, b, rfl⟩, i, j⟩)
      = X.ρ a b i i * Y.ρ b a j j := by
    intro i j
    rw [comp_mulVec, braidHom_tvec, braidHom_tvec, tvec_at_symm, mulVec_single_one, mulVec_single_one]
  simp_rw [hterm]
  simp only [Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Trace of any endomorphism of `tenObj X (tenObj Y Z)` when `X, Y, Z` are homogeneous at `a, b, c`. -/
lemma ribbonEndTrace_ten3R_homog {u : ZMod 5} (X Y Z : Obj u) (a b c : V)
    (hX : ∀ d, d ≠ a → X.dim d = 0) (hY : ∀ d, d ≠ b → Y.dim d = 0) (hZ : ∀ d, d ≠ c → Z.dim d = 0)
    (f : tenObj X (tenObj Y Z) ⟶ tenObj X (tenObj Y Z)) :
    unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace f) =
      ∑ i : Fin (X.dim a), ∑ j : Fin (Y.dim b), ∑ k : Fin (Z.dim c),
        ((f.toFun (a + (b + c))).mulVec
          (tvec X (tenObj Y Z) (a + (b + c)) a (b + c) rfl (Pi.single i 1)
            (tvec Y Z (b + c) b c rfl (Pi.single j 1) (Pi.single k 1))))
          ((tenEquiv X (tenObj Y Z) (a + (b + c))).symm
            ⟨⟨a, b + c, rfl⟩, i, (tenEquiv Y Z (b + c)).symm ⟨⟨b, c, rfl⟩, j, k⟩⟩) := by
  have hYZ : ∀ d, d ≠ b + c → (tenObj Y Z).dim d = 0 := by
    intro d hd
    by_contra hne
    have hpos : 0 < (tenObj Y Z).dim d := Nat.pos_of_ne_zero hne
    rcases tenEquiv Y Z d ⟨0, hpos⟩ with ⟨p, j, k⟩
    by_cases hpb : p.fst = b
    · have hpc : p.snd ≠ c := fun h => hd (by rw [← p.sum_eq, hpb, h])
      exact (Fin.cast (hZ p.snd hpc) k).elim0
    · exact (Fin.cast (hY p.fst hpb) j).elim0
  rw [ribbonEndTrace_ten_homog X (tenObj Y Z) a (b + c) hX hYZ f]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (tenEquiv Y Z (b + c)).symm, Fintype.sum_sigma,
    Finset.sum_eq_single (⟨b, c, rfl⟩ : PairSum (b + c))]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [tvec_single Y Z, tvec_single X (tenObj Y Z)]
  · intro p _ hp
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hpb : p.fst = b
    · have hpc : p.snd ≠ c := fun h => hp (PairSum.ext hpb h)
      exact (Fin.cast (hZ p.snd hpc) k).elim0
    · exact (Fin.cast (hY p.fst hpb) j).elim0
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `whiteheadBraid X Y` on `tvec` when `X` has scalar twist `X.ρ a a = θX • 1`. -/
lemma whiteheadBraid_tvec {u : ZMod 5} (X Y : Obj u) (a b : V) (θX : ℂ) (hθX : θX ≠ 0)
    (hXtw : X.ρ a a = θX • 1)
    (v v' : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ) :
    ((OMA.S_arxiv_1805_05736.whiteheadBraid X Y).toFun (a + (b + a))).mulVec
      (tvec X (tenObj Y X) (a + (b + a)) a (b + a) rfl v (tvec Y X (b + a) b a rfl w v'))
    = θX⁻¹ • tvec X (tenObj Y X) (a + (b + a)) a (b + a) rfl ((X.ρ a b).mulVec v')
        (tvec Y X (b + a) b a rfl w (((γ u a b (-b))⁻¹ • X.ρ a (-b)).mulVec v)) := by
  have hXinv : (γ u a a (-a))⁻¹ • X.ρ a (-a) = θX⁻¹ • 1 := by
    have hmul := X.neg_mul_ρ a a
    rw [hXtw, Matrix.mul_smul, Matrix.mul_one] at hmul
    have h1 := congrArg (θX⁻¹ • ·) hmul
    rwa [smul_smul, inv_mul_cancel₀ hθX, one_smul] at h1
  unfold OMA.S_arxiv_1805_05736.whiteheadBraid
  dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.associator,
    MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.whiskerRight,
    braiding, instBraidedCategory, assocIso, braidIso]
  rw [comp_mulVec, comp_mulVec, comp_mulVec, comp_mulVec, comp_mulVec, comp_mulVec, comp_mulVec,
    comp_mulVec]
  -- Step 1: assocInv X Y X
  rw [assocInv_tvec]
  simp only [Matrix.mulVec_smul]
  -- Step 2: braidHom X Y ▷ X
  rw [tenHom_tvec, id_mulVec, braidHom_tvec]
  -- Step 3: assocHom Y X X
  rw [assocHom_tvec' Y X X (a + (b + a)) (a + b) b a a (add_comm b a) (by abel)]
  simp only [Matrix.mulVec_smul]
  -- Step 4: Y ◁ braidInv X X
  rw [tenHom_tvec, id_mulVec, braidInv_tvec, hXinv, Matrix.smul_mulVec, Matrix.one_mulVec,
    tvec_smul_right, tvec_smul_right]
  simp only [Matrix.mulVec_smul]
  -- Step 5: assocInv Y X X
  rw [assocInv_tvec' Y X X (a + (b + a)) (a + a) b a a rfl (by abel)]
  simp only [Matrix.mulVec_smul]
  -- Step 6: braidHom Y X ▷ X
  rw [tenHom_tvec, id_mulVec, braidHom_tvec]
  -- Step 7: assocHom X Y X
  rw [assocHom_tvec' X Y X (a + (b + a)) (b + a) a b a (add_comm a b) (by abel)]
  simp only [Matrix.mulVec_smul]
  -- Step 8: X ◁ braidInv X Y
  rw [tenHom_tvec, id_mulVec, braidInv_tvec, Matrix.mulVec_mulVec, Y.neg_mul_ρ, Matrix.one_mulVec]
  -- Step 9: X ◁ braidInv Y X
  have hcomm : b + a = a + b := add_comm b a
  have hstep9 :
      ((tenHom (𝟙 X) (braidInv Y X)).toFun (a + (b + a))).mulVec
        (tvec X (tenObj X Y) (a + (b + a)) a (b + a) rfl ((X.ρ a b).mulVec v')
          (tvec X Y (b + a) a b hcomm.symm v w))
      = tvec X (tenObj Y X) (a + (b + a)) a (b + a) rfl ((X.ρ a b).mulVec v')
          (tvec Y X (b + a) b a rfl w (((γ u a b (-b))⁻¹ • X.ρ a (-b)).mulVec v)) := by
    rw [tenHom_tvec, id_mulVec, braidInv_tvec]
  rw [hstep9]
  simp only [smul_smul]
  congr 1
  have h1 : ω u a b a * (ω u a b a)⁻¹ = 1 := mul_inv_cancel₀ (ω_ne_zero u a b a)
  have h2 : (ω u b a a)⁻¹ * ω u b a a = 1 := inv_mul_cancel₀ (ω_ne_zero u b a a)
  calc (ω u a b a)⁻¹ * (ω u b a a * (θX⁻¹ * ((ω u b a a)⁻¹ * ω u a b a)))
      = (ω u a b a * (ω u a b a)⁻¹) * ((ω u b a a)⁻¹ * ω u b a a) * θX⁻¹ := by ring
    _ = θX⁻¹ := by rw [h1, h2, one_mul, one_mul]

/-- Exact Whitehead braid trace on homogeneous objects `X` (flux `a`, scalar twist `θX`) and `Y` (flux `b`). -/
lemma ribbonEndTrace_whiteheadBraid_homog {u : ZMod 5} (X Y : Obj u) (a b : V) (θX : ℂ) (hθX : θX ≠ 0)
    (hX : ∀ c, c ≠ a → X.dim c = 0) (hY : ∀ c, c ≠ b → Y.dim c = 0)
    (hXtw : X.ρ a a = θX • 1) :
    unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace (OMA.S_arxiv_1805_05736.whiteheadBraid X Y))
    = (X.dim a : ℂ) * (Y.dim b : ℂ) * θX⁻¹ := by
  rw [ribbonEndTrace_ten3R_homog X Y X a b a hX hY hX]
  have hterm : ∀ (i : Fin (X.dim a)) (j : Fin (Y.dim b)) (k : Fin (X.dim a)),
      (((OMA.S_arxiv_1805_05736.whiteheadBraid X Y).toFun (a + (b + a))).mulVec
        (tvec X (tenObj Y X) (a + (b + a)) a (b + a) rfl (Pi.single i 1)
          (tvec Y X (b + a) b a rfl (Pi.single j 1) (Pi.single k 1))))
        ((tenEquiv X (tenObj Y X) (a + (b + a))).symm
          ⟨⟨a, b + a, rfl⟩, i, (tenEquiv Y X (b + a)).symm ⟨⟨b, a, rfl⟩, j, k⟩⟩)
      = θX⁻¹ * (X.ρ a b i k * ((γ u a b (-b))⁻¹ • X.ρ a (-b)) k i) := by
    intro i j k
    rw [whiteheadBraid_tvec X Y a b θX hθX hXtw, Pi.smul_apply, smul_eq_mul,
      tvec_at_symm, tvec_at_symm, mulVec_single_one, mulVec_single_one]
    simp only [Pi.single_apply, ite_true, one_mul]
  simp_rw [hterm]
  have hsum :
      ∑ i : Fin (X.dim a), ∑ j : Fin (Y.dim b), ∑ k : Fin (X.dim a),
        θX⁻¹ * (X.ρ a b i k * ((γ u a b (-b))⁻¹ • X.ρ a (-b)) k i)
      = θX⁻¹ * (Y.dim b : ℂ) * Matrix.trace (X.ρ a b * ((γ u a b (-b))⁻¹ • X.ρ a (-b))) := by
    have h1 : ∀ i : Fin (X.dim a),
        ∑ j : Fin (Y.dim b), ∑ k : Fin (X.dim a),
          θX⁻¹ * (X.ρ a b i k * ((γ u a b (-b))⁻¹ • X.ρ a (-b)) k i)
        = (Y.dim b : ℂ) * (θX⁻¹ * (X.ρ a b * ((γ u a b (-b))⁻¹ • X.ρ a (-b))) i i) := by
      intro i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, X.ρ_mul_neg]
  simp only [Matrix.trace, Matrix.diag, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-! ### Exact `S`-matrix, modularity (`S * Sᴴ = 125² • 1`), and `ModularCategory` -/

/-- `u`-independent character `Tr(ρ_i(x))` on each simple index `i : SimpleIdx`. -/
noncomputable def simpleChar : SimpleIdx → V → ℂ
  | Sum.inl ξ => fun x => e5 (dotV ξ x)
  | Sum.inr ⟨a, k⟩ => fun x =>
      if coordR a.1 x = 0 ∧ coordS a.1 x = 0 then 5 * ga a.1 x * e5 (k * coordA a.1 x) else 0

/-- `u`-independent dimension of each simple index. -/
def simpleDimOfIdx : SimpleIdx → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 5

/-- `u`-independent twist eigenvalue of each simple index. -/
noncomputable def twistValOfIdx : SimpleIdx → ℂ
  | Sum.inl _ => 1
  | Sum.inr ⟨a, k⟩ => ga a.1 a.1 * e5 k

noncomputable def twistVal (i : Fin 745) : ℂ := twistValOfIdx (simpleIdxEquiv i)

lemma twistValOfIdx_ne_zero (idx : SimpleIdx) : twistValOfIdx idx ≠ 0 := by
  cases idx with
  | inl ξ => simp [twistValOfIdx]
  | inr ak => exact mul_ne_zero (ga_ne_zero _ _) (e5_ne_zero _)

lemma twistVal_ne_zero (i : Fin 745) : twistVal i ≠ 0 :=
  twistValOfIdx_ne_zero (simpleIdxEquiv i)

lemma simpleObjOfIdx_dim_self (u : ZMod 5) (idx : SimpleIdx) :
    (simpleObjOfIdx u idx).dim (fluxOfIdx idx) = simpleDimOfIdx idx := by
  cases idx with
  | inl ξ => rfl
  | inr ak => exact if_pos rfl

lemma simpleObjOfIdx_dim_ne (u : ZMod 5) (idx : SimpleIdx) {c : V} (hc : c ≠ fluxOfIdx idx) :
    (simpleObjOfIdx u idx).dim c = 0 := by
  cases idx with
  | inl ξ => exact if_neg hc
  | inr ak => exact if_neg hc

private lemma mag_dim_self (u : ZMod 5) (a : V) (ha : a ≠ 0) (k : ZMod 5) :
    (magneticObj u a ha k).dim a = 5 := if_pos rfl

lemma simpleObjOfIdx_ρ_self (u : ZMod 5) (idx : SimpleIdx) :
    (simpleObjOfIdx u idx).ρ (fluxOfIdx idx) (fluxOfIdx idx) = twistValOfIdx idx • 1 := by
  cases idx with
  | inl ξ =>
    change (electricObj u ξ).ρ 0 0 = (1 : ℂ) • (1 : Matrix (Fin ((electricObj u ξ).dim 0)) _ ℂ)
    have hρ : (electricObj u ξ).ρ 0 0 = e5 (dotV ξ 0) • (1 : Matrix (Fin ((electricObj u ξ).dim 0)) _ ℂ) := rfl
    rw [hρ, dotV_zero_right, e5_zero]
  | inr ak =>
    rcases ak with ⟨⟨a, ha⟩, k⟩
    change (magneticObj u a ha k).ρ a a =
      (ga a a * e5 k) • (1 : Matrix (Fin ((magneticObj u a ha k).dim a)) _ ℂ)
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hentry : (magneticObj u a ha k).ρ a a i j =
        ga a a * weylMat u a k a (Fin.cast (mag_dim_self u a ha k) i)
          (Fin.cast (mag_dim_self u a ha k) j) := by
      simp only [magneticObj, dite_true]; rfl
    rw [hentry, weylMat_self u a ha k, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    simp only [Fin.cast_inj]
    split_ifs <;> ring

lemma twist_simpleObj (u : ZMod 5) (i : Fin 745) :
    (OMA.S_arxiv_1805_05736.RibbonCategory.twist (simpleObj u i)).hom =
      twistVal i • 𝟙 (simpleObj u i) := by
  refine Hom.ext fun c => ?_
  change (simpleObj u i).ρ c c = twistVal i • 1
  unfold simpleObj twistVal
  by_cases hc : c = fluxOfIdx (simpleIdxEquiv i)
  · subst hc; exact simpleObjOfIdx_ρ_self u (simpleIdxEquiv i)
  · ext r col; exact (Fin.cast (simpleObjOfIdx_dim_ne u (simpleIdxEquiv i) hc) r).elim0

lemma trace_simpleObjOfIdx_ρ (u : ZMod 5) (hu : u ≠ 0) (idx : SimpleIdx) (x : V) :
    Matrix.trace ((simpleObjOfIdx u idx).ρ (fluxOfIdx idx) x) = simpleChar idx x := by
  cases idx with
  | inl ξ =>
    change Matrix.trace ((electricObj u ξ).ρ 0 x) = e5 (dotV ξ x)
    simp only [Matrix.trace, Matrix.diag]
    rw [Finset.sum_eq_single (⟨0, by simp [electricObj]⟩ : Fin ((electricObj u ξ).dim 0))]
    · have hρ : (electricObj u ξ).ρ 0 x =
          e5 (dotV ξ x) • (1 : Matrix (Fin ((electricObj u ξ).dim 0)) _ ℂ) := rfl
      rw [hρ, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
    · intro k _ hk
      exfalso; apply hk; apply Fin.ext
      have hlt : k.val < 1 := k.isLt
      change k.val = 0; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  | inr ak =>
    rcases ak with ⟨⟨a, ha⟩, k⟩
    change Matrix.trace ((magneticObj u a ha k).ρ a x) =
      if coordR a x = 0 ∧ coordS a x = 0 then 5 * ga a x * e5 (k * coordA a x) else 0
    simp only [Matrix.trace, Matrix.diag]
    let e5eq : Fin ((magneticObj u a ha k).dim a) ≃ Fin 5 :=
      ⟨Fin.cast (mag_dim_self u a ha k), Fin.cast (mag_dim_self u a ha k).symm,
        fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
    rw [← Equiv.sum_comp e5eq.symm]
    have hfact : ∑ j : Fin 5, (magneticObj u a ha k).ρ a x (e5eq.symm j) (e5eq.symm j)
        = ga a x * Matrix.trace (weylMat u a k x) := by
      rw [Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hentry : (magneticObj u a ha k).ρ a x (e5eq.symm j) (e5eq.symm j)
          = ga a x * weylMat u a k x j j := by
        simp only [magneticObj, dite_true, Matrix.of_apply]
        congr 1
      exact hentry
    rw [hfact, weylMat_trace u hu a k x]
    split_ifs <;> ring

/-- `u`-independent un-normalized `S`-matrix entry on `SimpleIdx`. -/
noncomputable def sEntry (idx₁ idx₂ : SimpleIdx) : ℂ :=
  simpleChar idx₁ (fluxOfIdx idx₂) * simpleChar idx₂ (fluxOfIdx idx₁)

lemma unnormS_entry_eq (u : ZMod 5) (hu : u ≠ 0) (i j : Fin 745) :
    unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace
      ((β_ (simpleObj u i) (simpleObj u j)).hom ≫ (β_ (simpleObj u j) (simpleObj u i)).hom))
    = sEntry (simpleIdxEquiv i) (simpleIdxEquiv j) := by
  unfold simpleObj sEntry
  rw [ribbonEndTrace_doubleBraid_homog (simpleObjOfIdx u (simpleIdxEquiv i))
      (simpleObjOfIdx u (simpleIdxEquiv j))
      (fluxOfIdx (simpleIdxEquiv i)) (fluxOfIdx (simpleIdxEquiv j))
      (fun _ h => simpleObjOfIdx_dim_ne u _ h) (fun _ h => simpleObjOfIdx_dim_ne u _ h),
    trace_simpleObjOfIdx_ρ u hu, trace_simpleObjOfIdx_ρ u hu]

private lemma ga_mul_star (a x : V) : ga a x * star (ga a x) = 1 := by
  unfold ga
  rw [star_e25, ← e25_add, add_neg_cancel, e25_zero]

private lemma sum_split_zero {α : Type*} [Fintype α] [DecidableEq α] [Zero α] (f : α → ℂ) :
    ∑ x : α, f x = f 0 + ∑ x : {x : α // x ≠ 0}, f x.1 := by
  have h1 : ∑ x : α, f x = f 0 + ∑ x ∈ Finset.univ.erase (0 : α), f x :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
  rw [h1]
  congr 1
  symm
  refine Finset.sum_bij (fun (x : {x : α // x ≠ 0}) _ => x.1) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
  · intro x₁ _ x₂ _ h; exact Subtype.ext h
  · intro y hy; exact ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma sum_e5_mul_nonzero (c : ZMod 5) :
    ∑ t : {t : ZMod 5 // t ≠ 0}, e5 (c * t.1) = (if c = 0 then 4 else -1) := by
  have hsplit := sum_split_zero (fun t : ZMod 5 => e5 (c * t))
  rw [sum_e5_mul, mul_zero, e5_zero] at hsplit
  split_ifs at hsplit ⊢ <;> linear_combination hsplit.symm

private lemma sum_sEntry_EE (ξ₁ ξ₂ : V) :
    ∑ j : SimpleIdx, sEntry (Sum.inl ξ₁) j * star (sEntry (Sum.inl ξ₂) j) =
      if ξ₁ = ξ₂ then 15625 else 0 := by
  rw [Fintype.sum_sum_type]
  have hE : ∑ ξ' : V, sEntry (Sum.inl ξ₁) (Sum.inl ξ') * star (sEntry (Sum.inl ξ₂) (Sum.inl ξ'))
      = 125 := by
    simp [sEntry, simpleChar, fluxOfIdx, dotV_zero_right, e5_zero]
  have hM : ∑ bk : {a : V // a ≠ 0} × ZMod 5,
        sEntry (Sum.inl ξ₁) (Sum.inr bk) * star (sEntry (Sum.inl ξ₂) (Sum.inr bk))
      = 125 * ∑ b : {a : V // a ≠ 0}, e5 (dotV (ξ₁ - ξ₂) b.1) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hterm : ∀ l : ZMod 5,
        sEntry (Sum.inl ξ₁) (Sum.inr (b, l)) * star (sEntry (Sum.inl ξ₂) (Sum.inr (b, l)))
        = 25 * e5 (dotV (ξ₁ - ξ₂) b.1) := by
      intro l
      simp only [sEntry, simpleChar, fluxOfIdx, coordA_zero, coordR_zero, coordS_zero,
        and_self, ite_true, ga_zero_right, mul_one, mul_zero, e5_zero, star_mul', star_e5,
        star_ofNat]
      have hsub : dotV ξ₁ b.1 + -dotV ξ₂ b.1 = dotV (ξ₁ - ξ₂) b.1 := by
        rw [sub_eq_add_neg, dotV_add_left, ← neg_one_smul (ZMod 5) ξ₂, dotV_smul_left]; ring
      calc e5 (dotV ξ₁ b.1) * 5 * (e5 (-dotV ξ₂ b.1) * 5)
          = 25 * (e5 (dotV ξ₁ b.1) * e5 (-dotV ξ₂ b.1)) := by ring
        _ = 25 * e5 (dotV (ξ₁ - ξ₂) b.1) := by rw [← e5_add, hsub]
    rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    push_cast; ring
  have hsumV : ∑ b : {a : V // a ≠ 0}, e5 (dotV (ξ₁ - ξ₂) b.1)
      = (if ξ₁ = ξ₂ then 124 else -1) := by
    have hsplit := sum_split_zero (fun b : V => e5 (dotV (ξ₁ - ξ₂) b))
    rw [sum_e5_dotV, dotV_zero_right, e5_zero] at hsplit
    by_cases hξ : ξ₁ = ξ₂
    · subst hξ; simp only [sub_self, ite_true] at hsplit ⊢; linear_combination hsplit.symm
    · have hne : ξ₁ - ξ₂ ≠ 0 := sub_ne_zero.mpr hξ
      simp only [hne, ite_false, hξ] at hsplit ⊢; linear_combination hsplit.symm
  rw [hE, hM, hsumV]
  by_cases hξ : ξ₁ = ξ₂
  · subst hξ; simp; norm_num
  · simp [hξ]

private lemma sum_sEntry_EM (ξ₁ : V) (a₂ : V) (ha₂ : a₂ ≠ 0) (k₂ : ZMod 5) :
    ∑ j : SimpleIdx, sEntry (Sum.inl ξ₁) j * star (sEntry (Sum.inr (⟨a₂, ha₂⟩, k₂)) j) = 0 := by
  rw [Fintype.sum_sum_type]
  have hE : ∑ ξ' : V, sEntry (Sum.inl ξ₁) (Sum.inl ξ') *
        star (sEntry (Sum.inr (⟨a₂, ha₂⟩, k₂)) (Sum.inl ξ')) = 0 := by
    have hterm : ∀ ξ' : V,
        sEntry (Sum.inl ξ₁) (Sum.inl ξ') * star (sEntry (Sum.inr (⟨a₂, ha₂⟩, k₂)) (Sum.inl ξ'))
        = 5 * e5 (dotV (-a₂) ξ') := by
      intro ξ'
      simp only [sEntry, simpleChar, fluxOfIdx, dotV_zero_right, e5_zero, one_mul,
        coordA_zero, coordR_zero, coordS_zero, and_self, ite_true, ga_zero_right, mul_one,
        mul_zero, star_mul', star_ofNat, star_e5]
      have hneg : -dotV ξ' a₂ = dotV (-a₂) ξ' := by
        rw [dotV_comm, ← neg_one_smul (ZMod 5) a₂, dotV_smul_left]; ring
      rw [hneg]
    rw [Finset.sum_congr rfl fun ξ' _ => hterm ξ', ← Finset.mul_sum, sum_e5_dotV,
      if_neg (neg_ne_zero.mpr ha₂), mul_zero]
  have hM : ∑ bk : {a : V // a ≠ 0} × ZMod 5,
        sEntry (Sum.inl ξ₁) (Sum.inr bk) * star (sEntry (Sum.inr (⟨a₂, ha₂⟩, k₂)) (Sum.inr bk))
      = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hprop : coordR a₂ b.1 = 0 ∧ coordS a₂ b.1 = 0
    · have hb_eq : b.1 = coordA a₂ b.1 • a₂ := by
        conv_lhs => rw [basis_expand a₂ ha₂ b.1]
        rw [hprop.1, hprop.2, zero_smul, zero_smul, add_zero, add_zero]
      have htne : coordA a₂ b.1 ≠ 0 := by
        intro h0; apply b.2; rw [hb_eq, h0, zero_smul]
      have hba : coordR b.1 a₂ = 0 ∧ coordS b.1 a₂ = 0 := by
        rw [← proportional_iff_coords_zero b.1 b.2 a₂]
        refine ⟨(coordA a₂ b.1)⁻¹, ?_⟩
        exact (by rw [smul_smul, inv_mul_cancel₀ htne, one_smul] :
          a₂ = (coordA a₂ b.1)⁻¹ • (coordA a₂ b.1 • a₂)).trans (congrArg _ hb_eq.symm)
      have hcA_inv : coordA b.1 a₂ ≠ 0 := by
        intro h0
        have ha2_eq : a₂ = coordA b.1 a₂ • b.1 := by
          conv_lhs => rw [basis_expand b.1 b.2 a₂]
          rw [hba.1, hba.2, zero_smul, zero_smul, add_zero, add_zero]
        rw [h0, zero_smul] at ha2_eq; exact ha₂ ha2_eq
      have hfac : ∀ l : ZMod 5,
          sEntry (Sum.inl ξ₁) (Sum.inr (b, l)) *
            star (sEntry (Sum.inr (⟨a₂, ha₂⟩, k₂)) (Sum.inr (b, l)))
          = (sEntry (Sum.inl ξ₁) (Sum.inr (b, 0)) *
              star (simpleChar (Sum.inr (⟨a₂, ha₂⟩, k₂)) b.1 * (5 * ga b.1 a₂))) *
            e5 ((-coordA b.1 a₂) * l) := by
        intro l
        simp only [sEntry, simpleChar, fluxOfIdx, coordA_zero, coordR_zero, coordS_zero,
          and_self, ite_true, ga_zero_right, mul_one, mul_zero, e5_zero, hprop, hba,
          star_mul', star_e5, star_ofNat]
        have hneg : -(l * coordA b.1 a₂) = (-coordA b.1 a₂) * l := by ring
        rw [hneg]; ring
      rw [Finset.sum_congr rfl fun l _ => hfac l, ← Finset.mul_sum, sum_e5_mul,
        if_neg (neg_ne_zero.mpr hcA_inv), mul_zero]
    · refine Finset.sum_eq_zero fun l _ => ?_
      simp [sEntry, simpleChar, fluxOfIdx, hprop]
  rw [hE, hM, add_zero]

private lemma sum_sEntry_ME (a₁ : V) (ha₁ : a₁ ≠ 0) (k₁ : ZMod 5) (ξ₂ : V) :
    ∑ j : SimpleIdx, sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) j * star (sEntry (Sum.inl ξ₂) j) = 0 := by
  have h0 := congrArg star (sum_sEntry_EM ξ₂ a₁ ha₁ k₁)
  rw [star_sum, star_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', star_star, mul_comm]

private lemma sEntry_inr_inr (a b : {x : V // x ≠ 0}) (k l : ZMod 5)
    (h1 : coordR a.1 b.1 = 0 ∧ coordS a.1 b.1 = 0)
    (h2 : coordR b.1 a.1 = 0 ∧ coordS b.1 a.1 = 0) :
    sEntry (Sum.inr (a, k)) (Sum.inr (b, l)) =
      (5 * ga a.1 b.1 * e5 (k * coordA a.1 b.1) * (5 * ga b.1 a.1)) * e5 (l * coordA b.1 a.1) := by
  simp only [sEntry, simpleChar, fluxOfIdx, h1, h2, and_self, ite_true]
  ring

private lemma sum_sEntry_MM_same (a₁ : V) (ha₁ ha₂ : a₁ ≠ 0) (k₁ k₂ : ZMod 5) :
    ∑ j : SimpleIdx,
      sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) j * star (sEntry (Sum.inr (⟨a₁, ha₂⟩, k₂)) j)
    = if k₁ = k₂ then 15625 else 0 := by
  rw [Fintype.sum_sum_type]
  have hE : ∑ ξ' : V,
        sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) (Sum.inl ξ') *
          star (sEntry (Sum.inr (⟨a₁, ha₂⟩, k₂)) (Sum.inl ξ')) = 3125 := by
    have hterm : ∀ ξ' : V,
        sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) (Sum.inl ξ') *
          star (sEntry (Sum.inr (⟨a₁, ha₂⟩, k₂)) (Sum.inl ξ')) = 25 := by
      intro ξ'
      simp only [sEntry, simpleChar, fluxOfIdx, coordA_zero, coordR_zero, coordS_zero,
        and_self, ite_true, ga_zero_right, mul_one, mul_zero, e5_zero, star_mul', star_ofNat,
        star_e5]
      have hinv : e5 (dotV ξ' a₁) * e5 (-dotV ξ' a₁) = 1 := by
        rw [← e5_add, add_neg_cancel, e5_zero]
      calc 5 * e5 (dotV ξ' a₁) * (5 * e5 (-dotV ξ' a₁))
          = 25 * (e5 (dotV ξ' a₁) * e5 (-dotV ξ' a₁)) := by ring
        _ = 25 := by rw [hinv, mul_one]
    rw [Finset.sum_congr rfl fun ξ' _ => hterm ξ', Finset.sum_const, Finset.card_univ, card_V,
      nsmul_eq_mul]
    norm_num
  have hM : ∑ bk : {a : V // a ≠ 0} × ZMod 5,
        sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) (Sum.inr bk) *
          star (sEntry (Sum.inr (⟨a₁, ha₂⟩, k₂)) (Sum.inr bk))
      = 3125 * ∑ t : {t : ZMod 5 // t ≠ 0}, e5 ((k₁ - k₂) * t.1) := by
    rw [Fintype.sum_prod_type]
    let Sline : Finset {a : V // a ≠ 0} :=
      Finset.univ.filter fun b => coordR a₁ b.1 = 0 ∧ coordS a₁ b.1 = 0
    have hsub : ∑ b : {a : V // a ≠ 0}, ∑ l : ZMod 5,
          sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) (Sum.inr (b, l)) *
            star (sEntry (Sum.inr (⟨a₁, ha₂⟩, k₂)) (Sum.inr (b, l)))
        = ∑ b ∈ Sline, ∑ l : ZMod 5,
          sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) (Sum.inr (b, l)) *
            star (sEntry (Sum.inr (⟨a₁, ha₂⟩, k₂)) (Sum.inr (b, l))) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      have hnot : ¬ (coordR a₁ b.1 = 0 ∧ coordS a₁ b.1 = 0) := by simpa [Sline] using hb
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [sEntry, simpleChar, fluxOfIdx, hnot]
    rw [hsub]
    have hbij : ∑ t : {t : ZMod 5 // t ≠ 0}, ∑ l : ZMod 5,
          sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) (Sum.inr (⟨t.1 • a₁, smul_ne_zero t.2 ha₁⟩, l)) *
            star (sEntry (Sum.inr (⟨a₁, ha₂⟩, k₂)) (Sum.inr (⟨t.1 • a₁, smul_ne_zero t.2 ha₁⟩, l)))
        = ∑ b ∈ Sline, ∑ l : ZMod 5,
          sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) (Sum.inr (b, l)) *
            star (sEntry (Sum.inr (⟨a₁, ha₂⟩, k₂)) (Sum.inr (b, l))) := by
      refine Finset.sum_bij (fun t _ => ⟨t.1 • a₁, smul_ne_zero t.2 ha₁⟩) ?_ ?_ ?_ ?_
      · intro t _
        simp only [Sline, Finset.mem_filter, Finset.mem_univ,
          coordR_smul, coordR_self, coordS_smul, coordS_self, mul_zero, and_self]
      · intro t₁ _ t₂ _ heq
        have hv : t₁.1 • a₁ = t₂.1 • a₁ := congrArg Subtype.val heq
        have h1 : coordA a₁ (t₁.1 • a₁) = coordA a₁ (t₂.1 • a₁) := congrArg (coordA a₁) hv
        rw [coordA_smul, coordA_smul, coordA_self a₁ ha₁, mul_one, mul_one] at h1
        exact Subtype.ext h1
      · intro b hb
        have hprop : coordR a₁ b.1 = 0 ∧ coordS a₁ b.1 = 0 := by simpa [Sline] using hb
        have hbeq : b.1 = coordA a₁ b.1 • a₁ := by
          conv_lhs => rw [basis_expand a₁ ha₁ b.1]
          rw [hprop.1, hprop.2, zero_smul, zero_smul, add_zero, add_zero]
        have htne : coordA a₁ b.1 ≠ 0 := by
          intro h0; apply b.2; rw [hbeq, h0, zero_smul]
        exact ⟨⟨coordA a₁ b.1, htne⟩, Finset.mem_univ _, Subtype.ext hbeq.symm⟩
      · intro t _; rfl
    rw [← hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    let b : {a : V // a ≠ 0} := ⟨t.1 • a₁, smul_ne_zero t.2 ha₁⟩
    have hprop1 : coordR a₁ b.1 = 0 ∧ coordS a₁ b.1 = 0 :=
      ⟨by simp [b, coordR_smul, coordR_self], by simp [b, coordS_smul, coordS_self]⟩
    have hprop2 : coordR b.1 a₁ = 0 ∧ coordS b.1 a₁ = 0 := by
      rw [← proportional_iff_coords_zero b.1 b.2 a₁]
      exact ⟨t.1⁻¹, by simp [b, smul_smul, inv_mul_cancel₀ t.2]⟩
    have hcA1 : coordA a₁ b.1 = t.1 := by simp [b, coordA_smul, coordA_self a₁ ha₁]
    have hterm : ∀ l : ZMod 5,
        sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) (Sum.inr (b, l)) *
          star (sEntry (Sum.inr (⟨a₁, ha₂⟩, k₂)) (Sum.inr (b, l)))
        = 625 * e5 ((k₁ - k₂) * t.1) := by
      intro l
      rw [sEntry_inr_inr ⟨a₁, ha₁⟩ b k₁ l hprop1 hprop2,
        sEntry_inr_inr ⟨a₁, ha₂⟩ b k₂ l hprop1 hprop2]
      dsimp only
      rw [hcA1, star_mul', star_mul', star_mul', star_mul', star_mul', star_ofNat, star_e5, star_e5]
      have hga1 : ga a₁ b.1 * star (ga a₁ b.1) = 1 := ga_mul_star a₁ b.1
      have hga2 : ga b.1 a₁ * star (ga b.1 a₁) = 1 := ga_mul_star b.1 a₁
      have hl : e5 (l * coordA b.1 a₁) * e5 (-(l * coordA b.1 a₁)) = 1 := by
        rw [← e5_add, add_neg_cancel, e5_zero]
      have hk : e5 (k₁ * t.1) * e5 (-(k₂ * t.1)) = e5 ((k₁ - k₂) * t.1) := by
        rw [← e5_add]; congr 1; ring
      have hre : ∀ g1 g1s g2 g2s el els ek1 ek2 : ℂ,
          5 * g1 * ek1 * (5 * g2) * el * (5 * g1s * ek2 * (5 * g2s) * els) =
            625 * (g1 * g1s) * (g2 * g2s) * (el * els) * (ek1 * ek2) := by
        intros; ring
      rw [hre, hga1, hga2, hl, hk]; ring
    rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    push_cast; ring
  rw [hE, hM, sum_e5_mul_nonzero]
  by_cases hk : k₁ = k₂
  · subst hk; simp; norm_num
  · rw [if_neg (sub_ne_zero.mpr hk), if_neg hk]; ring

private lemma sum_sEntry_MM_ne (a₁ a₂ : V) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hne : a₁ ≠ a₂)
    (k₁ k₂ : ZMod 5) :
    ∑ j : SimpleIdx,
      sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) j * star (sEntry (Sum.inr (⟨a₂, ha₂⟩, k₂)) j) = 0 := by
  rw [Fintype.sum_sum_type]
  have hE : ∑ ξ' : V,
        sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) (Sum.inl ξ') *
          star (sEntry (Sum.inr (⟨a₂, ha₂⟩, k₂)) (Sum.inl ξ')) = 0 := by
    have hterm : ∀ ξ' : V,
        sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) (Sum.inl ξ') *
          star (sEntry (Sum.inr (⟨a₂, ha₂⟩, k₂)) (Sum.inl ξ'))
        = 25 * e5 (dotV (a₁ - a₂) ξ') := by
      intro ξ'
      simp only [sEntry, simpleChar, fluxOfIdx, coordA_zero, coordR_zero, coordS_zero,
        and_self, ite_true, ga_zero_right, mul_one, mul_zero, e5_zero, star_mul', star_ofNat,
        star_e5]
      have hsub : dotV ξ' a₁ + -dotV ξ' a₂ = dotV (a₁ - a₂) ξ' := by
        rw [dotV_comm ξ' a₁, dotV_comm ξ' a₂, sub_eq_add_neg, dotV_add_left,
          ← neg_one_smul (ZMod 5) a₂, dotV_smul_left]; ring
      calc 5 * e5 (dotV ξ' a₁) * (5 * e5 (-dotV ξ' a₂))
          = 25 * (e5 (dotV ξ' a₁) * e5 (-dotV ξ' a₂)) := by ring
        _ = 25 * e5 (dotV (a₁ - a₂) ξ') := by rw [← e5_add, hsub]
    rw [Finset.sum_congr rfl fun ξ' _ => hterm ξ', ← Finset.mul_sum, sum_e5_dotV,
      if_neg (sub_ne_zero.mpr hne), mul_zero]
  have hM : ∑ bk : {a : V // a ≠ 0} × ZMod 5,
        sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) (Sum.inr bk) *
          star (sEntry (Sum.inr (⟨a₂, ha₂⟩, k₂)) (Sum.inr bk)) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hprop1 : coordR a₁ b.1 = 0 ∧ coordS a₁ b.1 = 0
    · by_cases hprop2 : coordR a₂ b.1 = 0 ∧ coordS a₂ b.1 = 0
      · have hb1 : b.1 = coordA a₁ b.1 • a₁ := by
          conv_lhs => rw [basis_expand a₁ ha₁ b.1]
          rw [hprop1.1, hprop1.2, zero_smul, zero_smul, add_zero, add_zero]
        have hb2 : b.1 = coordA a₂ b.1 • a₂ := by
          conv_lhs => rw [basis_expand a₂ ha₂ b.1]
          rw [hprop2.1, hprop2.2, zero_smul, zero_smul, add_zero, add_zero]
        have ht1 : coordA a₁ b.1 ≠ 0 := fun h0 => b.2 (by rw [hb1, h0, zero_smul])
        have ht2 : coordA a₂ b.1 ≠ 0 := fun h0 => b.2 (by rw [hb2, h0, zero_smul])
        have hba1 : coordR b.1 a₁ = 0 ∧ coordS b.1 a₁ = 0 := by
          rw [← proportional_iff_coords_zero b.1 b.2 a₁]
          refine ⟨(coordA a₁ b.1)⁻¹, ?_⟩
          exact (by rw [smul_smul, inv_mul_cancel₀ ht1, one_smul] :
            a₁ = (coordA a₁ b.1)⁻¹ • (coordA a₁ b.1 • a₁)).trans (congrArg _ hb1.symm)
        have hba2 : coordR b.1 a₂ = 0 ∧ coordS b.1 a₂ = 0 := by
          rw [← proportional_iff_coords_zero b.1 b.2 a₂]
          refine ⟨(coordA a₂ b.1)⁻¹, ?_⟩
          exact (by rw [smul_smul, inv_mul_cancel₀ ht2, one_smul] :
            a₂ = (coordA a₂ b.1)⁻¹ • (coordA a₂ b.1 • a₂)).trans (congrArg _ hb2.symm)
        have hdiff : coordA b.1 a₁ - coordA b.1 a₂ ≠ 0 := by
          intro h0
          have heq : coordA b.1 a₁ = coordA b.1 a₂ := sub_eq_zero.mp h0
          have ha1_eq : a₁ = coordA b.1 a₁ • b.1 := by
            conv_lhs => rw [basis_expand b.1 b.2 a₁]
            rw [hba1.1, hba1.2, zero_smul, zero_smul, add_zero, add_zero]
          have ha2_eq : a₂ = coordA b.1 a₂ • b.1 := by
            conv_lhs => rw [basis_expand b.1 b.2 a₂]
            rw [hba2.1, hba2.2, zero_smul, zero_smul, add_zero, add_zero]
          exact hne (by rw [ha1_eq, ha2_eq, heq])
        let C : ℂ :=
          5 * ga a₁ b.1 * e5 (k₁ * coordA a₁ b.1) * (5 * ga b.1 a₁) *
            star (5 * ga a₂ b.1 * e5 (k₂ * coordA a₂ b.1) * (5 * ga b.1 a₂))
        have hfac : ∀ l : ZMod 5,
            sEntry (Sum.inr (⟨a₁, ha₁⟩, k₁)) (Sum.inr (b, l)) *
              star (sEntry (Sum.inr (⟨a₂, ha₂⟩, k₂)) (Sum.inr (b, l)))
            = C * e5 ((coordA b.1 a₁ - coordA b.1 a₂) * l) := by
          intro l
          rw [sEntry_inr_inr ⟨a₁, ha₁⟩ b k₁ l hprop1 hba1,
            sEntry_inr_inr ⟨a₂, ha₂⟩ b k₂ l hprop2 hba2]
          dsimp only
          rw [star_mul', star_e5]
          have he : e5 (l * coordA b.1 a₁) * e5 (-(l * coordA b.1 a₂))
              = e5 ((coordA b.1 a₁ - coordA b.1 a₂) * l) := by
            rw [← e5_add]; congr 1; ring
          have hre : ∀ A₁ A₂ E₁ E₂ : ℂ, (A₁ * E₁) * (A₂ * E₂) = (A₁ * A₂) * (E₁ * E₂) := by
            intros; ring
          rw [hre, he]
        rw [Finset.sum_congr rfl fun l _ => hfac l, ← Finset.mul_sum, sum_e5_mul,
          if_neg hdiff, mul_zero]
      · refine Finset.sum_eq_zero fun l _ => ?_
        simp [sEntry, simpleChar, fluxOfIdx, hprop2]
    · refine Finset.sum_eq_zero fun l _ => ?_
      simp [sEntry, simpleChar, fluxOfIdx, hprop1]
  rw [hE, hM, add_zero]

private lemma sum_sEntry_mul_star (idx₁ idx₂ : SimpleIdx) :
    ∑ j : SimpleIdx, sEntry idx₁ j * star (sEntry idx₂ j) =
      if idx₁ = idx₂ then 15625 else 0 := by
  cases idx₁ with
  | inl ξ₁ =>
    cases idx₂ with
    | inl ξ₂ =>
      rw [sum_sEntry_EE]; by_cases h : ξ₁ = ξ₂ <;> simp [h]
    | inr ak₂ =>
      rcases ak₂ with ⟨⟨a₂, ha₂⟩, k₂⟩
      rw [sum_sEntry_EM]; simp
  | inr ak₁ =>
    rcases ak₁ with ⟨⟨a₁, ha₁⟩, k₁⟩
    cases idx₂ with
    | inl ξ₂ =>
      rw [sum_sEntry_ME]; simp
    | inr ak₂ =>
      rcases ak₂ with ⟨⟨a₂, ha₂⟩, k₂⟩
      by_cases ha : a₁ = a₂
      · subst ha
        rw [sum_sEntry_MM_same]
        by_cases hk : k₁ = k₂ <;> simp [hk]
      · rw [sum_sEntry_MM_ne a₁ a₂ ha₁ ha₂ ha k₁ k₂]
        have hne : (Sum.inr (⟨a₁, ha₁⟩, k₁) : SimpleIdx) ≠ Sum.inr (⟨a₂, ha₂⟩, k₂) := by
          intro h; exact ha (congrArg (fun x => match x with | Sum.inl _ => 0 | Sum.inr p => p.1.1) h)
        rw [if_neg hne]

lemma sMatrix_isUnit_det (u : ZMod 5) (hu : u ≠ 0) :
    IsUnit (Matrix.of fun i j : Fin 745 =>
      unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace
        ((β_ (simpleObj u i) (simpleObj u j)).hom ≫
          (β_ (simpleObj u j) (simpleObj u i)).hom))).det := by
  let S : Matrix (Fin 745) (Fin 745) ℂ :=
    Matrix.of fun i j =>
      unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace
        ((β_ (simpleObj u i) (simpleObj u j)).hom ≫
          (β_ (simpleObj u j) (simpleObj u i)).hom))
  have hmul : S * Sᴴ = (15625 : ℂ) • 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, S, Matrix.of_apply]
    simp_rw [unnormS_entry_eq u hu]
    rw [Equiv.sum_comp simpleIdxEquiv
      (fun y => sEntry (simpleIdxEquiv i) y * star (sEntry (simpleIdxEquiv j) y)),
      sum_sEntry_mul_star]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : simpleIdxEquiv i ≠ simpleIdxEquiv j := fun h => hij (simpleIdxEquiv.injective h)
      simp [hij, hne]
  have hdet : S.det * Sᴴ.det = (15625 : ℂ) ^ 745 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hne : S.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet
    have hpow : ((15625 : ℂ) ^ 745) ≠ 0 := pow_ne_zero 745 (by norm_num)
    exact hpow hdet.symm
  exact isUnit_iff_ne_zero.mpr hne

/-- The concrete small modular tensor category `B u = Z(Vec_V^{ω_u})` for any nonzero `u : ZMod 5`. -/
noncomputable def modularCat (u : ZMod 5) (hu : u ≠ 0) :
    OMA.S_arxiv_1805_05736.ModularCategory where
  C := Obj u
  hom_finDim := hom_finiteDimensional
  unitEndEquiv := unitEndEquiv u
  unitEndEquiv_id := unitEndEquiv_id u
  rank := 745
  simpleObj := simpleObj u
  simpleObj_simple := simpleObj_simple u hu
  simpleObj_inj := simpleObj_inj u hu
  simpleObj_complete := fun X hX => @simpleObj_complete u hu X hX
  semisimple := semisimple u hu
  twistVal := twistVal
  twist_simpleObj := twist_simpleObj u
  sMatrix_invertible := sMatrix_isUnit_det u hu

/-! ### Exact equality of `(unnormS, twistVal, WMatrix)` across all nonzero `u : ZMod 5` -/

lemma unnormS_modularCat (u : ZMod 5) (hu : u ≠ 0) (i j : Fin 745) :
    OMA.S_arxiv_1805_05736.unnormS (modularCat u hu) i j =
      sEntry (simpleIdxEquiv i) (simpleIdxEquiv j) :=
  unnormS_entry_eq u hu i j

lemma unnormS_modularCat_eq (u₁ u₂ : ZMod 5) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (i j : Fin 745) :
    OMA.S_arxiv_1805_05736.unnormS (modularCat u₂ hu₂) i j =
      OMA.S_arxiv_1805_05736.unnormS (modularCat u₁ hu₁) i j := by
  rw [unnormS_modularCat, unnormS_modularCat]

lemma twistVal_modularCat_eq (u₁ u₂ : ZMod 5) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (i : Fin 745) :
    (modularCat u₂ hu₂).twistVal i = (modularCat u₁ hu₁).twistVal i := rfl

lemma WMatrix_modularCat (u : ZMod 5) (hu : u ≠ 0) (i j : Fin 745) :
    OMA.S_arxiv_1805_05736.WMatrix (modularCat u hu) i j =
      (simpleDimOfIdx (simpleIdxEquiv i) : ℂ) * (simpleDimOfIdx (simpleIdxEquiv j) : ℂ) *
        (twistVal i / twistVal j) := by
  change (twistVal i / twistVal j) *
      (twistVal i * unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace
        (OMA.S_arxiv_1805_05736.whiteheadBraid (simpleObj u i) (simpleObj u j)))) = _
  have hwb := ribbonEndTrace_whiteheadBraid_homog (simpleObj u i) (simpleObj u j)
    (fluxOfIdx (simpleIdxEquiv i)) (fluxOfIdx (simpleIdxEquiv j))
    (twistVal i) (twistVal_ne_zero i)
    (fun _ h => simpleObjOfIdx_dim_ne u (simpleIdxEquiv i) h)
    (fun _ h => simpleObjOfIdx_dim_ne u (simpleIdxEquiv j) h)
    (simpleObjOfIdx_ρ_self u (simpleIdxEquiv i))
  rw [hwb]
  have hdi : (simpleObj u i).dim (fluxOfIdx (simpleIdxEquiv i)) = simpleDimOfIdx (simpleIdxEquiv i) :=
    simpleObjOfIdx_dim_self u (simpleIdxEquiv i)
  have hdj : (simpleObj u j).dim (fluxOfIdx (simpleIdxEquiv j)) = simpleDimOfIdx (simpleIdxEquiv j) :=
    simpleObjOfIdx_dim_self u (simpleIdxEquiv j)
  rw [hdi, hdj]
  have hti := twistVal_ne_zero i
  field_simp

lemma WMatrix_modularCat_eq (u₁ u₂ : ZMod 5) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (i j : Fin 745) :
    OMA.S_arxiv_1805_05736.WMatrix (modularCat u₂ hu₂) i j =
      OMA.S_arxiv_1805_05736.WMatrix (modularCat u₁ hu₁) i j := by
  rw [WMatrix_modularCat, WMatrix_modularCat]

end ARXIV1805_05736

namespace ARXIV1805_05736

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.Limits Finset
open scoped Matrix

/-! ### Part 1: Categorical Borromean 3-strand braid and modular-equivalence invariant -/

section CategoricalBorromean

/-- One cyclic step `(X ⊗ Y) ⊗ Z ⟶ (Y ⊗ Z) ⊗ X` of the 3-strand Borromean braid:
over-braid `X` and `Y`, then under-braid `X` past `Z`. -/
def borroStep {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ (Y ⊗ Z) ⊗ X :=
  ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (β_ Z X).inv) ≫ (α_ Y Z X).inv

/-- The 3-strand Borromean braid endomorphism on `(X ⊗ Y) ⊗ Z`, obtained by repeating
`borroStep` three times cyclically. -/
def borromeanBraid {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z :=
  borroStep X Y Z ≫ borroStep Y Z X ≫ borroStep Z X Y

/-- Quantum dimension `d_i = tr(id_{X_i})` of the `i`-th simple object in a modular category. -/
noncomputable def qdim (B : OMA.S_arxiv_1805_05736.ModularCategory) (i : Fin B.rank) : ℂ :=
  B.unitEndEquiv (OMA.S_arxiv_1805_05736.ribbonEndTrace (𝟙 (B.simpleObj i)))

/-- Basis-independent Borromean invariant of a modular category `B`:
`∑_{i,j,k} d_i d_j d_k θ_i^5 θ_j^5 θ_k^5 tr(borromeanBraid X_i X_j X_k)`. -/
noncomputable def borromeanSum (B : OMA.S_arxiv_1805_05736.ModularCategory) : ℂ :=
  ∑ i : Fin B.rank, ∑ j : Fin B.rank, ∑ k : Fin B.rank,
    qdim B i * qdim B j * qdim B k *
      (B.twistVal i) ^ 5 * (B.twistVal j) ^ 5 * (B.twistVal k) ^ 5 *
      B.unitEndEquiv (OMA.S_arxiv_1805_05736.ribbonEndTrace
        (borromeanBraid (B.simpleObj i) (B.simpleObj j) (B.simpleObj k)))

private lemma ribbonEndTrace_conj {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [OMA.S_arxiv_1805_05736.RibbonCategory C]
    {X Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    OMA.S_arxiv_1805_05736.ribbonEndTrace (e.inv ≫ f ≫ e.hom) =
      OMA.S_arxiv_1805_05736.ribbonEndTrace f := by
  unfold OMA.S_arxiv_1805_05736.ribbonEndTrace
  have htw : (e.inv ≫ f ≫ e.hom) ≫ (OMA.S_arxiv_1805_05736.RibbonCategory.twist Y).hom =
      e.inv ≫ (f ≫ (OMA.S_arxiv_1805_05736.RibbonCategory.twist X).hom) ≫ e.hom := by
    simp only [Category.assoc]
    rw [← OMA.S_arxiv_1805_05736.RibbonCategory.twist_natural e.hom]
  rw [htw, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [← Category.assoc (η_ Y Yᘁ) (e.inv ▷ Yᘁ), ← coevaluation_comp_rightAdjointMate e.inv]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc]
  rw [braiding_naturality_right_assoc]
  rw [rightAdjointMate_comp_evaluation e.inv]
  rw [braiding_naturality_left_assoc e.hom Xᘁ,
    ← whiskerLeft_comp_assoc, e.hom_inv_id, whiskerLeft_id, Category.id_comp]

private lemma pairing_zigzag_from_functor {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (X Y : C) [ExactPairing X Y] :
    let η' : 𝟙_ D ⟶ F.obj X ⊗ F.obj Y :=
      Functor.LaxMonoidal.ε F ≫ F.map (η_ X Y) ≫ Functor.OplaxMonoidal.δ F X Y
    let ε' : F.obj Y ⊗ F.obj X ⟶ 𝟙_ D :=
      Functor.LaxMonoidal.μ F Y X ≫ F.map (ε_ X Y) ≫ Functor.OplaxMonoidal.η F
    (η' ▷ F.obj X) ≫ (α_ (F.obj X) (F.obj Y) (F.obj X)).hom ≫ (F.obj X ◁ ε') =
      (λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv := by
  intro η' ε'
  dsimp only [η', ε']
  have h1 : (Functor.LaxMonoidal.ε F ≫ F.map (η_ X Y) ≫ Functor.OplaxMonoidal.δ F X Y) ▷ F.obj X =
      Functor.LaxMonoidal.ε F ▷ F.obj X ≫
        F.map (η_ X Y) ▷ F.obj X ≫
        Functor.OplaxMonoidal.δ F X Y ▷ F.obj X := by
    simp only [comp_whiskerRight]
  have h2 : F.obj X ◁ (Functor.LaxMonoidal.μ F Y X ≫ F.map (ε_ X Y) ≫ Functor.OplaxMonoidal.η F) =
      F.obj X ◁ Functor.LaxMonoidal.μ F Y X ≫
        F.obj X ◁ F.map (ε_ X Y) ≫
        F.obj X ◁ Functor.OplaxMonoidal.η F := by
    simp only [whiskerLeft_comp]
  rw [h1, h2]
  have hpushL : F.map (η_ X Y) ▷ F.obj X =
      Functor.LaxMonoidal.μ F (𝟙_ C) X ≫ F.map (η_ X Y ▷ X) ≫
        Functor.OplaxMonoidal.δ F (X ⊗ Y) X := by
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have hpushR : F.obj X ◁ F.map (ε_ X Y) =
      Functor.LaxMonoidal.μ F X (Y ⊗ X) ≫ F.map (X ◁ ε_ X Y) ≫
        Functor.OplaxMonoidal.δ F X (𝟙_ C) := by
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have hassoc :
      Functor.OplaxMonoidal.δ F (X ⊗ Y) X ≫
        Functor.OplaxMonoidal.δ F X Y ▷ F.obj X ≫
        (α_ (F.obj X) (F.obj Y) (F.obj X)).hom ≫
        F.obj X ◁ Functor.LaxMonoidal.μ F Y X ≫
        Functor.LaxMonoidal.μ F X (Y ⊗ X) =
      F.map (α_ X Y X).hom := by
    have hop := Functor.OplaxMonoidal.oplax_associativity F X Y X
    calc _ = (Functor.OplaxMonoidal.δ F (X ⊗ Y) X ≫
              Functor.OplaxMonoidal.δ F X Y ▷ F.obj X ≫
              (α_ (F.obj X) (F.obj Y) (F.obj X)).hom) ≫
              F.obj X ◁ Functor.LaxMonoidal.μ F Y X ≫
              Functor.LaxMonoidal.μ F X (Y ⊗ X) := by simp only [Category.assoc]
      _ = F.map (α_ X Y X).hom ≫ Functor.OplaxMonoidal.δ F X (Y ⊗ X) ≫
            F.obj X ◁ Functor.OplaxMonoidal.δ F Y X ≫
            F.obj X ◁ Functor.LaxMonoidal.μ F Y X ≫
            Functor.LaxMonoidal.μ F X (Y ⊗ X) := by rw [hop]; simp only [Category.assoc]
      _ = F.map (α_ X Y X).hom := by
          rw [← whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ, whiskerLeft_id, Category.id_comp,
            Functor.Monoidal.δ_μ, Category.comp_id]
  rw [hpushL, hpushR]
  simp only [Category.assoc]
  have hmid :
      Functor.OplaxMonoidal.δ F (X ⊗ Y) X ≫
        Functor.OplaxMonoidal.δ F X Y ▷ F.obj X ≫
        (α_ (F.obj X) (F.obj Y) (F.obj X)).hom ≫
        F.obj X ◁ Functor.LaxMonoidal.μ F Y X ≫
        Functor.LaxMonoidal.μ F X (Y ⊗ X) ≫
        F.map (X ◁ ε_ X Y) ≫
        Functor.OplaxMonoidal.δ F X (𝟙_ C) ≫
        F.obj X ◁ Functor.OplaxMonoidal.η F =
      F.map (α_ X Y X).hom ≫ F.map (X ◁ ε_ X Y) ≫
        Functor.OplaxMonoidal.δ F X (𝟙_ C) ≫ F.obj X ◁ Functor.OplaxMonoidal.η F := by
    calc _ = (Functor.OplaxMonoidal.δ F (X ⊗ Y) X ≫
              Functor.OplaxMonoidal.δ F X Y ▷ F.obj X ≫
              (α_ (F.obj X) (F.obj Y) (F.obj X)).hom ≫
              F.obj X ◁ Functor.LaxMonoidal.μ F Y X ≫
              Functor.LaxMonoidal.μ F X (Y ⊗ X)) ≫
              F.map (X ◁ ε_ X Y) ≫
              Functor.OplaxMonoidal.δ F X (𝟙_ C) ≫
              F.obj X ◁ Functor.OplaxMonoidal.η F := by simp only [Category.assoc]
      _ = _ := by rw [hassoc]
  rw [hmid, ← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc (η_ X Y ▷ X)]
  rw [ExactPairing.evaluation_coevaluation X Y, F.map_comp]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.oplax_right_unitality F X]
  rw [← Category.assoc (Functor.LaxMonoidal.ε F ▷ F.obj X),
    ← Category.assoc _ (F.map (λ_ X).hom),
    Category.assoc (Functor.LaxMonoidal.ε F ▷ F.obj X),
    ← Functor.LaxMonoidal.left_unitality F X]

private lemma ribbonEndTrace_eq_of_pairing {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C]
    {A B' : C} (η' : 𝟙_ C ⟶ A ⊗ B') (ε' : B' ⊗ A ⟶ 𝟙_ C)
    (hzz' : (η' ▷ A) ≫ (α_ A B' A).hom ≫ (A ◁ ε') = (λ_ A).hom ≫ (ρ_ A).inv)
    (g : A ⟶ A) :
    η' ≫ (g ▷ B') ≫ (β_ A B').hom ≫ ε' =
      η_ A Aᘁ ≫ (g ▷ Aᘁ) ≫ (β_ A Aᘁ).hom ≫ ε_ A Aᘁ := by
  let B : C := Aᘁ
  let φ : B ⟶ B' :=
    (ρ_ B).inv ≫ (B ◁ η') ≫ (α_ B A B').inv ≫ (ε_ A B ▷ B') ≫ (λ_ B').hom
  have hη : η_ A B ≫ (A ◁ φ) = η' := by
    dsimp only [φ]
    simp only [whiskerLeft_comp]
    have hc1 : A ◁ (ρ_ B).inv = (ρ_ (A ⊗ B)).inv ≫ (α_ A B (𝟙_ C)).hom :=
      whiskerLeft_rightUnitor_inv A B
    have hpent : (α_ A B (A ⊗ B')).hom ≫ A ◁ (α_ B A B').inv =
        (α_ (A ⊗ B) A B').inv ≫ ((α_ A B A).hom ▷ B') ≫ (α_ A (B ⊗ A) B').hom := by
      have hp := pentagon A B A B'
      have h1 := congrArg (fun k => (α_ (A ⊗ B) A B').inv ≫ k ≫ A ◁ (α_ B A B').inv) hp
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp,
        Iso.hom_inv_id, whiskerLeft_id, Category.comp_id] at h1
      exact h1.symm
    have htri : ((ρ_ A).inv ▷ B') ≫ (α_ A (𝟙_ C) B').hom ≫ A ◁ (λ_ B').hom = 𝟙 (A ⊗ B') := by
      rw [triangle, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
    have hlu : (λ_ (A ⊗ B')).inv ≫ (α_ (𝟙_ C) A B').inv ≫ ((λ_ A).hom ▷ B') = 𝟙 (A ⊗ B') := by
      rw [← leftUnitor_tensor_hom, Iso.inv_hom_id]
    calc η_ A B ≫ A ◁ (ρ_ B).inv ≫ A ◁ (B ◁ η') ≫ A ◁ (α_ B A B').inv ≫
          A ◁ (ε_ A B ▷ B') ≫ A ◁ (λ_ B').hom
        = η_ A B ≫ (ρ_ (A ⊗ B)).inv ≫ ((α_ A B (𝟙_ C)).hom ≫ A ◁ (B ◁ η')) ≫
            A ◁ (α_ B A B').inv ≫ A ◁ (ε_ A B ▷ B') ≫ A ◁ (λ_ B').hom := by
          rw [hc1]; simp only [Category.assoc]
      _ = (ρ_ (𝟙_ C)).inv ≫ ((η_ A B ▷ 𝟙_ C) ≫ ((A ⊗ B) ◁ η')) ≫
            ((α_ A B (A ⊗ B')).hom ≫ A ◁ (α_ B A B').inv) ≫
            A ◁ (ε_ A B ▷ B') ≫ A ◁ (λ_ B').hom := by
          rw [rightUnitor_inv_naturality_assoc, ← associator_naturality_right]
          simp only [Category.assoc]
      _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η') ≫ ((η_ A B ▷ (A ⊗ B')) ≫ (α_ (A ⊗ B) A B').inv) ≫
            ((α_ A B A).hom ▷ B') ≫ ((α_ A (B ⊗ A) B').hom ≫ A ◁ (ε_ A B ▷ B')) ≫
            A ◁ (λ_ B').hom := by
          rw [← unitors_inv_equal, ← whisker_exchange, hpent]
          simp only [Category.assoc]
      _ = η' ≫ (λ_ (A ⊗ B')).inv ≫ (α_ (𝟙_ C) A B').inv ≫
            (((η_ A B ▷ A) ≫ (α_ A B A).hom ≫ (A ◁ ε_ A B)) ▷ B') ≫
            (α_ A (𝟙_ C) B').hom ≫ A ◁ (λ_ B').hom := by
          rw [← leftUnitor_inv_naturality_assoc, associator_inv_naturality_left,
            ← associator_naturality_middle]
          simp only [comp_whiskerRight, Category.assoc]
      _ = η' ≫ ((λ_ (A ⊗ B')).inv ≫ (α_ (𝟙_ C) A B').inv ≫ ((λ_ A).hom ▷ B')) ≫
            (((ρ_ A).inv ▷ B') ≫ (α_ A (𝟙_ C) B').hom ≫ A ◁ (λ_ B').hom) := by
          rw [ExactPairing.evaluation_coevaluation A B, comp_whiskerRight]
          simp only [Category.assoc]
      _ = η' := by rw [hlu, htri, Category.comp_id, Category.comp_id]
  have hε : (φ ▷ A) ≫ ε' = ε_ A B := by
    dsimp only [φ]
    simp only [comp_whiskerRight, Category.assoc]
    have hpent : ((α_ B A B').inv ▷ A) ≫ (α_ (B ⊗ A) B' A).hom =
        (α_ B (A ⊗ B') A).hom ≫ (B ◁ (α_ A B' A).hom) ≫ (α_ B A (B' ⊗ A)).inv := by
      have hp := pentagon B A B' A
      have h1 := congrArg (fun k => ((α_ B A B').inv ▷ A) ≫ k ≫ (α_ B A (B' ⊗ A)).inv) hp
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← comp_whiskerRight_assoc,
        Iso.inv_hom_id, id_whiskerRight, Category.id_comp] at h1
      exact h1.symm
    have hlu : (λ_ B').hom ▷ A = (α_ (𝟙_ C) B' A).hom ≫ (λ_ (B' ⊗ A)).hom := by
      rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
    have htri : ((ρ_ B).inv ▷ A) ≫ (α_ B (𝟙_ C) A).hom ≫ B ◁ (λ_ A).hom = 𝟙 (B ⊗ A) := by
      rw [triangle, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
    have hru : B ◁ (ρ_ A).inv ≫ (α_ B A (𝟙_ C)).inv ≫ (ρ_ (B ⊗ A)).hom = 𝟙 (B ⊗ A) := by
      rw [← rightUnitor_tensor_inv_assoc, Iso.inv_hom_id]
    calc ((ρ_ B).inv ▷ A) ≫ ((B ◁ η') ▷ A) ≫ ((α_ B A B').inv ▷ A) ≫
          ((ε_ A B ▷ B') ▷ A) ≫ ((λ_ B').hom ▷ A) ≫ ε'
        = ((ρ_ B).inv ▷ A) ≫ ((B ◁ η') ▷ A) ≫ ((α_ B A B').inv ▷ A) ≫
            (((ε_ A B ▷ B') ▷ A) ≫ (α_ (𝟙_ C) B' A).hom) ≫
            ((λ_ (B' ⊗ A)).hom ≫ ε') := by
          rw [hlu]; simp only [Category.assoc]
      _ = ((ρ_ B).inv ▷ A) ≫ ((B ◁ η') ▷ A) ≫
            (((α_ B A B').inv ▷ A) ≫ (α_ (B ⊗ A) B' A).hom) ≫
            ((ε_ A B ▷ (B' ⊗ A)) ≫ (𝟙_ C ◁ ε')) ≫ (λ_ (𝟙_ C)).hom := by
          rw [associator_naturality_left, ← leftUnitor_naturality]
          simp only [Category.assoc]
      _ = ((ρ_ B).inv ▷ A) ≫ (((B ◁ η') ▷ A) ≫ (α_ B (A ⊗ B') A).hom) ≫
            (B ◁ (α_ A B' A).hom) ≫ ((α_ B A (B' ⊗ A)).inv ≫ ((B ⊗ A) ◁ ε')) ≫
            ((ε_ A B ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom) := by
          rw [hpent, ← whisker_exchange, unitors_equal]
          simp only [Category.assoc]
      _ = ((ρ_ B).inv ▷ A) ≫ (α_ B (𝟙_ C) A).hom ≫
            (B ◁ ((η' ▷ A) ≫ (α_ A B' A).hom ≫ (A ◁ ε'))) ≫
            (α_ B A (𝟙_ C)).inv ≫ (ρ_ (B ⊗ A)).hom ≫ ε_ A B := by
          rw [associator_naturality_middle, ← associator_inv_naturality_right,
            rightUnitor_naturality]
          simp only [whiskerLeft_comp, Category.assoc]
      _ = (((ρ_ B).inv ▷ A) ≫ (α_ B (𝟙_ C) A).hom ≫ B ◁ (λ_ A).hom) ≫
            (B ◁ (ρ_ A).inv ≫ (α_ B A (𝟙_ C)).inv ≫ (ρ_ (B ⊗ A)).hom) ≫ ε_ A B := by
          rw [hzz', whiskerLeft_comp]; simp only [Category.assoc]
      _ = ε_ A B := by rw [htri, hru, Category.id_comp, Category.id_comp]
  calc η' ≫ (g ▷ B') ≫ (β_ A B').hom ≫ ε'
      = η_ A B ≫ (A ◁ φ) ≫ (g ▷ B') ≫ (β_ A B').hom ≫ ε' := by rw [← hη, Category.assoc]
    _ = η_ A B ≫ (g ▷ B) ≫ (A ◁ φ) ≫ (β_ A B').hom ≫ ε' := by rw [← whisker_exchange_assoc]
    _ = η_ A B ≫ (g ▷ B) ≫ (β_ A B).hom ≫ (φ ▷ A) ≫ ε' := by
        rw [← braiding_naturality_right_assoc]
    _ = η_ A B ≫ (g ▷ B) ≫ (β_ A B).hom ≫ ε_ A B := by rw [hε]

private lemma ribbonEndTrace_map {B₁ B₂ : OMA.S_arxiv_1805_05736.ModularCategory}
    (E : OMA.S_arxiv_1805_05736.ModularEquiv B₁ B₂) {X : B₁.C} (f : X ⟶ X) :
    letI := E.braided
    Functor.LaxMonoidal.ε E.equiv.functor ≫
      E.equiv.functor.map (OMA.S_arxiv_1805_05736.ribbonEndTrace f) ≫
      Functor.OplaxMonoidal.η E.equiv.functor =
      OMA.S_arxiv_1805_05736.ribbonEndTrace (E.equiv.functor.map f) := by
  let _ := E.braided
  let F := E.equiv.functor
  let η' : 𝟙_ B₂.C ⟶ F.obj X ⊗ F.obj (Xᘁ) :=
    Functor.LaxMonoidal.ε F ≫ F.map (η_ X Xᘁ) ≫ Functor.OplaxMonoidal.δ F X Xᘁ
  let ε' : F.obj (Xᘁ) ⊗ F.obj X ⟶ 𝟙_ B₂.C :=
    Functor.LaxMonoidal.μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ Functor.OplaxMonoidal.η F
  have h1 : Functor.LaxMonoidal.ε F ≫ F.map (OMA.S_arxiv_1805_05736.ribbonEndTrace f) ≫
      Functor.OplaxMonoidal.η F =
      η' ≫ ((F.map f ≫ (OMA.S_arxiv_1805_05736.RibbonCategory.twist (F.obj X)).hom) ▷ F.obj Xᘁ) ≫
        (β_ (F.obj X) (F.obj Xᘁ)).hom ≫ ε' := by
    unfold OMA.S_arxiv_1805_05736.ribbonEndTrace
    dsimp only [η', ε']
    simp only [F.map_comp, Category.assoc]
    have hbr : F.map (β_ X Xᘁ).hom =
        Functor.OplaxMonoidal.δ F X Xᘁ ≫ (β_ (F.obj X) (F.obj Xᘁ)).hom ≫
          Functor.LaxMonoidal.μ F Xᘁ X := by
      have hb := congrArg (Functor.OplaxMonoidal.δ F X Xᘁ ≫ ·)
        (Functor.Braided.braided (F := F) X Xᘁ)
      simpa only [Functor.Monoidal.δ_μ_assoc, Category.assoc] using hb
    rw [← E.preserves_twist X, ← F.map_comp]
    rw [Functor.OplaxMonoidal.δ_natural_left_assoc F
      (f ≫ (OMA.S_arxiv_1805_05736.RibbonCategory.twist X).hom) Xᘁ]
    rw [hbr]
    simp only [Category.assoc]
  rw [h1]
  exact ribbonEndTrace_eq_of_pairing η' ε' (pairing_zigzag_from_functor F X Xᘁ)
    (F.map f ≫ (OMA.S_arxiv_1805_05736.RibbonCategory.twist (F.obj X)).hom)

private lemma unitEndEquiv_map_conj {B₁ B₂ : OMA.S_arxiv_1805_05736.ModularCategory}
    (E : OMA.S_arxiv_1805_05736.ModularEquiv B₁ B₂) (g : 𝟙_ B₁.C ⟶ 𝟙_ B₁.C) :
    letI := E.braided
    B₂.unitEndEquiv (Functor.LaxMonoidal.ε E.equiv.functor ≫ E.equiv.functor.map g ≫
      Functor.OplaxMonoidal.η E.equiv.functor) = B₁.unitEndEquiv g := by
  let _ := E.braided
  let _ := E.linear
  set c : ℂ := B₁.unitEndEquiv g
  have hg : g = c • 𝟙 (𝟙_ B₁.C) := B₁.unitEndEquiv.injective (by
    rw [map_smul, B₁.unitEndEquiv_id, smul_eq_mul, mul_one])
  rw [hg, Functor.Linear.map_smul, E.equiv.functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Functor.Monoidal.ε_η, map_smul, B₂.unitEndEquiv_id, smul_eq_mul, mul_one]

private lemma unitEndEquiv_ribbonEndTrace_map {B₁ B₂ : OMA.S_arxiv_1805_05736.ModularCategory}
    (E : OMA.S_arxiv_1805_05736.ModularEquiv B₁ B₂) {X : B₁.C} (f : X ⟶ X) :
    B₂.unitEndEquiv (OMA.S_arxiv_1805_05736.ribbonEndTrace (E.equiv.functor.map f)) =
      B₁.unitEndEquiv (OMA.S_arxiv_1805_05736.ribbonEndTrace f) := by
  let _ := E.braided
  rw [← ribbonEndTrace_map E f, unitEndEquiv_map_conj E]

private lemma simple_of_equiv {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (e : C ≌ D)
    (hmap0 : ∀ {A B : C}, e.functor.map (0 : A ⟶ B) = 0)
    {X : C} [Simple X] : Simple (e.functor.obj X) := by
  have hinv0 : ∀ {A B : D}, e.inverse.map (0 : A ⟶ B) = 0 := by
    intro A B
    apply e.functor.map_injective
    have hnat : e.functor.map (e.inverse.map (0 : A ⟶ B)) ≫ e.counit.app B =
        e.counit.app A ≫ (0 : A ⟶ B) := by
      have h := e.counit.naturality (0 : A ⟶ B)
      simp only [Functor.comp_map, Functor.id_map] at h
      exact h
    have h1 : e.functor.map (e.inverse.map (0 : A ⟶ B)) =
        e.counit.app A ≫ (0 : A ⟶ B) ≫ e.counitInv.app B := by
      have h2 := congrArg (· ≫ e.counitInv.app B) hnat
      simp only [Category.assoc, e.counitIso.hom_inv_id_app] at h2
      simpa only [Functor.comp_obj, Category.comp_id] using h2
    rw [h1, Limits.zero_comp, Limits.comp_zero, hmap0]
  refine ⟨fun {Z} f _ => ?_⟩
  let g : e.inverse.obj Z ⟶ X := e.inverse.map f ≫ e.unitInv.app X
  have hg_mono : Mono g := by
    have hmf : Mono (e.inverse.map f) := inferInstance
    exact mono_comp _ _
  have hiff : IsIso g ↔ g ≠ 0 := Simple.mono_isIso_iff_nonzero g
  have hcomp_eq : e.inverse.map f = g ≫ e.unit.app X := by
    dsimp only [g]
    rw [Category.assoc, e.unitIso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  have hiso : IsIso f ↔ IsIso g := by
    constructor
    · intro hf; exact inferInstance
    · intro hg
      have h1 : IsIso (e.inverse.map f) := by rw [hcomp_eq]; exact inferInstance
      exact isIso_of_reflects_iso f e.inverse
  have hnz : f ≠ 0 ↔ g ≠ 0 := by
    constructor
    · intro hfnz hg0
      apply hfnz
      have hgf0 : e.inverse.map f = 0 := by rw [hcomp_eq, hg0, Limits.zero_comp]
      exact e.inverse.map_injective (hgf0.trans hinv0.symm)
    · intro hgnz hf0
      apply hgnz
      dsimp only [g]
      rw [hf0, hinv0, Limits.zero_comp]
  exact hiso.trans (hiff.trans hnz.symm)

private lemma borroStep_natural {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eZ : Z₁ ≅ Z₂) :
    ((eX ⊗ᵢ eY) ⊗ᵢ eZ).hom ≫ borroStep X₂ Y₂ Z₂ =
      borroStep X₁ Y₁ Z₁ ≫ ((eY ⊗ᵢ eZ) ⊗ᵢ eX).hom := by
  unfold borroStep
  simp only [tensorIso_hom, MonoidalCategory.tensorHom_def]
  have h1 : ((eX.hom ▷ Y₁ ≫ X₂ ◁ eY.hom) ▷ Z₁ ≫ (X₂ ⊗ Y₂) ◁ eZ.hom) ≫ ((β_ X₂ Y₂).hom ▷ Z₂) =
      ((β_ X₁ Y₁).hom ▷ Z₁) ≫ ((eY.hom ▷ X₁ ≫ Y₂ ◁ eX.hom) ▷ Z₁ ≫ (Y₂ ⊗ X₂) ◁ eZ.hom) := by
    rw [Category.assoc, whisker_exchange (β_ X₂ Y₂).hom eZ.hom, ← comp_whiskerRight_assoc]
    have hb : (eX.hom ▷ Y₁ ≫ X₂ ◁ eY.hom) ≫ (β_ X₂ Y₂).hom =
        (β_ X₁ Y₁).hom ≫ (eY.hom ▷ X₁ ≫ Y₂ ◁ eX.hom) := by
      rw [Category.assoc, braiding_naturality_right, braiding_naturality_left_assoc,
        whisker_exchange]
    rw [hb, comp_whiskerRight_assoc]
  have h2 : ((eY.hom ▷ X₁ ≫ Y₂ ◁ eX.hom) ▷ Z₁ ≫ (Y₂ ⊗ X₂) ◁ eZ.hom) ≫ (α_ Y₂ X₂ Z₂).hom =
      (α_ Y₁ X₁ Z₁).hom ≫ (eY.hom ▷ (X₁ ⊗ Z₁) ≫ Y₂ ◁ (eX.hom ▷ Z₁ ≫ X₂ ◁ eZ.hom)) := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_right, associator_naturality_middle_assoc,
      associator_naturality_left_assoc]
  have hb_inv : (eX.hom ▷ Z₁ ≫ X₂ ◁ eZ.hom) ≫ (β_ Z₂ X₂).inv =
      (β_ Z₁ X₁).inv ≫ (eZ.hom ▷ X₁ ≫ Z₂ ◁ eX.hom) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    rw [Category.assoc, braiding_naturality_right, braiding_naturality_left_assoc, whisker_exchange]
  have h3 : (eY.hom ▷ (X₁ ⊗ Z₁) ≫ Y₂ ◁ (eX.hom ▷ Z₁ ≫ X₂ ◁ eZ.hom)) ≫ (Y₂ ◁ (β_ Z₂ X₂).inv) =
      (Y₁ ◁ (β_ Z₁ X₁).inv) ≫ (eY.hom ▷ (Z₁ ⊗ X₁) ≫ Y₂ ◁ (eZ.hom ▷ X₁ ≫ Z₂ ◁ eX.hom)) := by
    rw [Category.assoc, ← whiskerLeft_comp, hb_inv, whiskerLeft_comp, whisker_exchange_assoc]
  have h4 : (eY.hom ▷ (Z₁ ⊗ X₁) ≫ Y₂ ◁ (eZ.hom ▷ X₁ ≫ Z₂ ◁ eX.hom)) ≫ (α_ Y₂ Z₂ X₂).inv =
      (α_ Y₁ Z₁ X₁).inv ≫ ((eY.hom ▷ Z₁ ≫ Y₂ ◁ eZ.hom) ▷ X₁ ≫ (Y₂ ⊗ Z₂) ◁ eX.hom) := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right, associator_inv_naturality_middle_assoc,
      associator_inv_naturality_left_assoc]
  calc ((eX.hom ▷ Y₁ ≫ X₂ ◁ eY.hom) ▷ Z₁ ≫ (X₂ ⊗ Y₂) ◁ eZ.hom) ≫
        ((β_ X₂ Y₂).hom ▷ Z₂) ≫ (α_ Y₂ X₂ Z₂).hom ≫ (Y₂ ◁ (β_ Z₂ X₂).inv) ≫ (α_ Y₂ Z₂ X₂).inv
      = ((β_ X₁ Y₁).hom ▷ Z₁) ≫ ((eY.hom ▷ X₁ ≫ Y₂ ◁ eX.hom) ▷ Z₁ ≫ (Y₂ ⊗ X₂) ◁ eZ.hom) ≫
          (α_ Y₂ X₂ Z₂).hom ≫ (Y₂ ◁ (β_ Z₂ X₂).inv) ≫ (α_ Y₂ Z₂ X₂).inv := by
        rw [← Category.assoc _ ((β_ X₂ Y₂).hom ▷ Z₂), h1, Category.assoc]
    _ = ((β_ X₁ Y₁).hom ▷ Z₁) ≫ (α_ Y₁ X₁ Z₁).hom ≫
          (eY.hom ▷ (X₁ ⊗ Z₁) ≫ Y₂ ◁ (eX.hom ▷ Z₁ ≫ X₂ ◁ eZ.hom)) ≫
          (Y₂ ◁ (β_ Z₂ X₂).inv) ≫ (α_ Y₂ Z₂ X₂).inv := by
        rw [← Category.assoc _ (α_ Y₂ X₂ Z₂).hom, h2]; simp only [Category.assoc]
    _ = ((β_ X₁ Y₁).hom ▷ Z₁) ≫ (α_ Y₁ X₁ Z₁).hom ≫ (Y₁ ◁ (β_ Z₁ X₁).inv) ≫
          (eY.hom ▷ (Z₁ ⊗ X₁) ≫ Y₂ ◁ (eZ.hom ▷ X₁ ≫ Z₂ ◁ eX.hom)) ≫ (α_ Y₂ Z₂ X₂).inv := by
        rw [← Category.assoc _ (Y₂ ◁ (β_ Z₂ X₂).inv), h3]; simp only [Category.assoc]
    _ = ((β_ X₁ Y₁).hom ▷ Z₁) ≫ (α_ Y₁ X₁ Z₁).hom ≫ (Y₁ ◁ (β_ Z₁ X₁).inv) ≫ (α_ Y₁ Z₁ X₁).inv ≫
          ((eY.hom ▷ Z₁ ≫ Y₂ ◁ eZ.hom) ▷ X₁ ≫ (Y₂ ⊗ Z₂) ◁ eX.hom) := by
        rw [h4]
    _ = (((β_ X₁ Y₁).hom ▷ Z₁) ≫ (α_ Y₁ X₁ Z₁).hom ≫ (Y₁ ◁ (β_ Z₁ X₁).inv) ≫ (α_ Y₁ Z₁ X₁).inv) ≫
          ((eY.hom ▷ Z₁ ≫ Y₂ ◁ eZ.hom) ▷ X₁ ≫ (Y₂ ⊗ Z₂) ◁ eX.hom) := by
        simp only [Category.assoc]

private lemma borromeanBraid_natural {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eZ : Z₁ ≅ Z₂) :
    ((eX ⊗ᵢ eY) ⊗ᵢ eZ).inv ≫ borromeanBraid X₁ Y₁ Z₁ ≫ ((eX ⊗ᵢ eY) ⊗ᵢ eZ).hom =
      borromeanBraid X₂ Y₂ Z₂ := by
  have h : ((eX ⊗ᵢ eY) ⊗ᵢ eZ).hom ≫ borromeanBraid X₂ Y₂ Z₂ =
      borromeanBraid X₁ Y₁ Z₁ ≫ ((eX ⊗ᵢ eY) ⊗ᵢ eZ).hom := by
    unfold borromeanBraid
    rw [← Category.assoc, borroStep_natural eX eY eZ, Category.assoc,
      ← Category.assoc _ (borroStep Y₂ Z₂ X₂), borroStep_natural eY eZ eX, Category.assoc,
      borroStep_natural eZ eX eY]
    simp only [Category.assoc]
  rw [← h, Iso.inv_hom_id_assoc]

private noncomputable def μ3 {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (X Y Z : C) :
    (F.obj X ⊗ F.obj Y) ⊗ F.obj Z ≅ F.obj ((X ⊗ Y) ⊗ Z) :=
  (Functor.Monoidal.μIso F X Y ⊗ᵢ Iso.refl (F.obj Z)) ≪≫ Functor.Monoidal.μIso F (X ⊗ Y) Z

private lemma borroStep_map {C D : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [Category D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided]
    (X Y Z : C) :
    (μ3 F X Y Z).hom ≫ F.map (borroStep X Y Z) =
      borroStep (F.obj X) (F.obj Y) (F.obj Z) ≫ (μ3 F Y Z X).hom := by
  have hμ3 : ∀ A B E : C, (μ3 F A B E).hom =
      (Functor.LaxMonoidal.μ F A B ▷ F.obj E) ≫ Functor.LaxMonoidal.μ F (A ⊗ B) E := by
    intro A B E
    simp [μ3, MonoidalCategory.tensorHom_def, Functor.Monoidal.μIso]
  rw [hμ3 X Y Z, hμ3 Y Z X]
  unfold borroStep
  simp only [F.map_comp, Category.assoc]
  have h1 : (Functor.LaxMonoidal.μ F X Y ▷ F.obj Z) ≫
      Functor.LaxMonoidal.μ F (X ⊗ Y) Z ≫ F.map ((β_ X Y).hom ▷ Z) =
      ((β_ (F.obj X) (F.obj Y)).hom ▷ F.obj Z) ≫
        (Functor.LaxMonoidal.μ F Y X ▷ F.obj Z) ≫ Functor.LaxMonoidal.μ F (Y ⊗ X) Z := by
    rw [← Functor.LaxMonoidal.μ_natural_left, ← comp_whiskerRight_assoc,
      Functor.Braided.braided (F := F) X Y, comp_whiskerRight_assoc]
  have h2 : (Functor.LaxMonoidal.μ F Y X ▷ F.obj Z) ≫
      Functor.LaxMonoidal.μ F (Y ⊗ X) Z ≫ F.map (α_ Y X Z).hom =
      (α_ (F.obj Y) (F.obj X) (F.obj Z)).hom ≫
        (F.obj Y ◁ Functor.LaxMonoidal.μ F X Z) ≫ Functor.LaxMonoidal.μ F Y (X ⊗ Z) :=
    Functor.LaxMonoidal.associativity F Y X Z
  have hbi : Functor.LaxMonoidal.μ F X Z ≫ F.map (β_ Z X).inv =
      (β_ (F.obj Z) (F.obj X)).inv ≫ Functor.LaxMonoidal.μ F Z X := by
    rw [Iso.eq_inv_comp]
    have hb := Functor.Braided.braided (F := F) Z X
    have hcomp := congrArg (fun k => k ≫ F.map (β_ Z X).inv) hb
    simp only [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id] at hcomp
    exact hcomp.symm
  have h3 : (F.obj Y ◁ Functor.LaxMonoidal.μ F X Z) ≫
      Functor.LaxMonoidal.μ F Y (X ⊗ Z) ≫ F.map (Y ◁ (β_ Z X).inv) =
      (F.obj Y ◁ (β_ (F.obj Z) (F.obj X)).inv) ≫
        (F.obj Y ◁ Functor.LaxMonoidal.μ F Z X) ≫ Functor.LaxMonoidal.μ F Y (Z ⊗ X) := by
    rw [← Functor.LaxMonoidal.μ_natural_right, ← whiskerLeft_comp_assoc, hbi,
      whiskerLeft_comp_assoc]
  have h4 : (F.obj Y ◁ Functor.LaxMonoidal.μ F Z X) ≫
      Functor.LaxMonoidal.μ F Y (Z ⊗ X) ≫ F.map (α_ Y Z X).inv =
      (α_ (F.obj Y) (F.obj Z) (F.obj X)).inv ≫
        (Functor.LaxMonoidal.μ F Y Z ▷ F.obj X) ≫ Functor.LaxMonoidal.μ F (Y ⊗ Z) X := by
    have ha := Functor.LaxMonoidal.associativity F Y Z X
    have hc := congrArg (fun k => (α_ (F.obj Y) (F.obj Z) (F.obj X)).inv ≫ k ≫ F.map (α_ Y Z X).inv) ha
    simp only [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id,
      Iso.inv_hom_id_assoc] at hc
    exact hc.symm
  calc (Functor.LaxMonoidal.μ F X Y ▷ F.obj Z) ≫ Functor.LaxMonoidal.μ F (X ⊗ Y) Z ≫
        F.map ((β_ X Y).hom ▷ Z) ≫ F.map (α_ Y X Z).hom ≫
        F.map (Y ◁ (β_ Z X).inv) ≫ F.map (α_ Y Z X).inv
      = ((Functor.LaxMonoidal.μ F X Y ▷ F.obj Z) ≫ Functor.LaxMonoidal.μ F (X ⊗ Y) Z ≫
          F.map ((β_ X Y).hom ▷ Z)) ≫ F.map (α_ Y X Z).hom ≫
          F.map (Y ◁ (β_ Z X).inv) ≫ F.map (α_ Y Z X).inv := by simp only [Category.assoc]
    _ = ((β_ (F.obj X) (F.obj Y)).hom ▷ F.obj Z) ≫
          ((Functor.LaxMonoidal.μ F Y X ▷ F.obj Z) ≫ Functor.LaxMonoidal.μ F (Y ⊗ X) Z ≫
            F.map (α_ Y X Z).hom) ≫
          F.map (Y ◁ (β_ Z X).inv) ≫ F.map (α_ Y Z X).inv := by
        rw [h1]; simp only [Category.assoc]
    _ = ((β_ (F.obj X) (F.obj Y)).hom ▷ F.obj Z) ≫ (α_ (F.obj Y) (F.obj X) (F.obj Z)).hom ≫
          ((F.obj Y ◁ Functor.LaxMonoidal.μ F X Z) ≫ Functor.LaxMonoidal.μ F Y (X ⊗ Z) ≫
            F.map (Y ◁ (β_ Z X).inv)) ≫ F.map (α_ Y Z X).inv := by
        rw [h2]; simp only [Category.assoc]
    _ = ((β_ (F.obj X) (F.obj Y)).hom ▷ F.obj Z) ≫ (α_ (F.obj Y) (F.obj X) (F.obj Z)).hom ≫
          (F.obj Y ◁ (β_ (F.obj Z) (F.obj X)).inv) ≫
          ((F.obj Y ◁ Functor.LaxMonoidal.μ F Z X) ≫ Functor.LaxMonoidal.μ F Y (Z ⊗ X) ≫
            F.map (α_ Y Z X).inv) := by
        rw [h3]; simp only [Category.assoc]
    _ = ((β_ (F.obj X) (F.obj Y)).hom ▷ F.obj Z) ≫ (α_ (F.obj Y) (F.obj X) (F.obj Z)).hom ≫
          (F.obj Y ◁ (β_ (F.obj Z) (F.obj X)).inv) ≫ (α_ (F.obj Y) (F.obj Z) (F.obj X)).inv ≫
          (Functor.LaxMonoidal.μ F Y Z ▷ F.obj X) ≫ Functor.LaxMonoidal.μ F (Y ⊗ Z) X := by
        rw [h4]

private lemma borromeanBraid_map {C D : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [Category D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (X Y Z : C) :
    (μ3 F X Y Z).hom ≫ F.map (borromeanBraid X Y Z) ≫ (μ3 F X Y Z).inv =
      borromeanBraid (F.obj X) (F.obj Y) (F.obj Z) := by
  have h : (μ3 F X Y Z).hom ≫ F.map (borromeanBraid X Y Z) =
      borromeanBraid (F.obj X) (F.obj Y) (F.obj Z) ≫ (μ3 F X Y Z).hom := by
    unfold borromeanBraid
    simp only [F.map_comp]
    rw [← Category.assoc, borroStep_map F X Y Z, Category.assoc,
      ← Category.assoc _ (F.map (borroStep Y Z X)), borroStep_map F Y Z X, Category.assoc,
      borroStep_map F Z X Y]
    simp only [Category.assoc]
  rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Any `ModularEquiv B₁ B₂` preserves `borromeanSum`. -/
lemma borromeanSum_eq_of_modularEquiv {B₁ B₂ : OMA.S_arxiv_1805_05736.ModularCategory}
    (E : OMA.S_arxiv_1805_05736.ModularEquiv B₁ B₂) :
    borromeanSum B₁ = borromeanSum B₂ := by
  let _ := E.braided
  let _ := E.linear
  let F := E.equiv.functor
  have hF0 : ∀ {A B : B₁.C}, F.map (0 : A ⟶ B) = 0 := fun {A B} => by
    have h := Functor.Linear.map_smul (F := F) (R := ℂ) (0 : A ⟶ B) (0 : ℂ)
    simp only [zero_smul] at h
    exact h
  have hG0 : ∀ {A B : B₂.C}, E.equiv.inverse.map (0 : A ⟶ B) = 0 := fun {A B} => by
    apply F.map_injective
    have hnat : F.map (E.equiv.inverse.map (0 : A ⟶ B)) ≫ E.equiv.counit.app B =
        E.equiv.counit.app A ≫ (0 : A ⟶ B) := by
      have h := E.equiv.counit.naturality (0 : A ⟶ B)
      simp only [Functor.comp_map, Functor.id_map] at h
      exact h
    have h1 : F.map (E.equiv.inverse.map (0 : A ⟶ B)) =
        E.equiv.counit.app A ≫ (0 : A ⟶ B) ≫ E.equiv.counitInv.app B := by
      have h2 := congrArg (· ≫ E.equiv.counitInv.app B) hnat
      simp only [Category.assoc, E.equiv.counitIso.hom_inv_id_app] at h2
      simpa only [F, Functor.comp_obj, Category.comp_id] using h2
    rw [h1, Limits.zero_comp, Limits.comp_zero, hF0]
  have hFsimple : ∀ i : Fin B₁.rank, Simple (F.obj (B₁.simpleObj i)) := fun i => by
    have _ := B₁.simpleObj_simple i
    exact simple_of_equiv E.equiv hF0
  let πFun : Fin B₁.rank → Fin B₂.rank := fun i =>
    Classical.choose (B₂.simpleObj_complete (F.obj (B₁.simpleObj i)) (hFsimple i))
  let isoSimple0 : ∀ i : Fin B₁.rank, F.obj (B₁.simpleObj i) ≅ B₂.simpleObj (πFun i) := fun i =>
    Classical.choice (Classical.choose_spec
      (B₂.simpleObj_complete (F.obj (B₁.simpleObj i)) (hFsimple i)))
  have hπ_inj : Function.Injective πFun := by
    intro i₁ i₂ hEq
    have hFiso : F.obj (B₁.simpleObj i₁) ≅ F.obj (B₁.simpleObj i₂) :=
      (isoSimple0 i₁) ≪≫ (eqToIso (congrArg B₂.simpleObj hEq)) ≪≫ (isoSimple0 i₂).symm
    have h12 : B₁.simpleObj i₁ ≅ B₁.simpleObj i₂ :=
      (E.equiv.unitIso.app (B₁.simpleObj i₁)) ≪≫
        E.equiv.inverse.mapIso hFiso ≪≫
        (E.equiv.unitIso.app (B₁.simpleObj i₂)).symm
    exact B₁.simpleObj_inj i₁ i₂ ⟨h12⟩
  have hπ_surj : Function.Surjective πFun := by
    intro j
    have _ := B₂.simpleObj_simple j
    have hGs : Simple (E.equiv.inverse.obj (B₂.simpleObj j)) :=
      simple_of_equiv E.equiv.symm hG0
    rcases B₁.simpleObj_complete (E.equiv.inverse.obj (B₂.simpleObj j)) hGs with ⟨i, ⟨e⟩⟩
    have hFj : F.obj (B₁.simpleObj i) ≅ B₂.simpleObj j :=
      (F.mapIso e.symm) ≪≫ E.equiv.counitIso.app (B₂.simpleObj j)
    have hEq : πFun i = j :=
      B₂.simpleObj_inj (πFun i) j ⟨(isoSimple0 i).symm ≪≫ hFj⟩
    exact ⟨i, hEq⟩
  let π : Fin B₁.rank ≃ Fin B₂.rank := Equiv.ofBijective πFun ⟨hπ_inj, hπ_surj⟩
  let isoSimple : ∀ i : Fin B₁.rank, F.obj (B₁.simpleObj i) ≅ B₂.simpleObj (π i) := fun i =>
    isoSimple0 i ≪≫ eqToIso (congrArg B₂.simpleObj rfl)
  have htw : ∀ i : Fin B₁.rank, B₂.twistVal (π i) = B₁.twistVal i := by
    intro i
    let e := isoSimple i
    have h1 : (OMA.S_arxiv_1805_05736.RibbonCategory.twist (B₂.simpleObj (π i))).hom =
        B₁.twistVal i • 𝟙 (B₂.simpleObj (π i)) := by
      have hnat := OMA.S_arxiv_1805_05736.RibbonCategory.twist_natural e.hom
      calc (OMA.S_arxiv_1805_05736.RibbonCategory.twist (B₂.simpleObj (π i))).hom
          = e.inv ≫ e.hom ≫ (OMA.S_arxiv_1805_05736.RibbonCategory.twist (B₂.simpleObj (π i))).hom := by
            rw [Iso.inv_hom_id_assoc]
        _ = e.inv ≫ (OMA.S_arxiv_1805_05736.RibbonCategory.twist (F.obj (B₁.simpleObj i))).hom ≫ e.hom := by
            rw [← hnat]
        _ = e.inv ≫ F.map (OMA.S_arxiv_1805_05736.RibbonCategory.twist (B₁.simpleObj i)).hom ≫ e.hom := by
            rw [E.preserves_twist]
        _ = e.inv ≫ F.map (B₁.twistVal i • 𝟙 (B₁.simpleObj i)) ≫ e.hom := by
            rw [B₁.twist_simpleObj]
        _ = B₁.twistVal i • 𝟙 (B₂.simpleObj (π i)) := by
            rw [Functor.Linear.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul,
              Category.id_comp, e.inv_hom_id]
    have h2 : B₂.twistVal (π i) • 𝟙 (B₂.simpleObj (π i)) =
        B₁.twistVal i • 𝟙 (B₂.simpleObj (π i)) := by
      rw [← B₂.twist_simpleObj (π i), h1]
    have hsub : (B₂.twistVal (π i) - B₁.twistVal i) • 𝟙 (B₂.simpleObj (π i)) = 0 := by
      rw [sub_smul, h2, sub_self]
    have _ := B₂.simpleObj_simple (π i)
    have hid : 𝟙 (B₂.simpleObj (π i)) ≠ 0 := by
      intro h0
      have hnz := (Simple.mono_isIso_iff_nonzero (𝟙 (B₂.simpleObj (π i)))).mp inferInstance
      exact hnz h0
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hid)
  have hqdim : ∀ i : Fin B₁.rank, qdim B₂ (π i) = qdim B₁ i := by
    intro i
    unfold qdim
    have hid : 𝟙 (B₂.simpleObj (π i)) =
        (isoSimple i).inv ≫ F.map (𝟙 (B₁.simpleObj i)) ≫ (isoSimple i).hom := by
      rw [F.map_id, Category.id_comp, Iso.inv_hom_id]
    rw [hid, ribbonEndTrace_conj (isoSimple i), unitEndEquiv_ribbonEndTrace_map E]
  have hbor : ∀ i j k : Fin B₁.rank,
      B₂.unitEndEquiv (OMA.S_arxiv_1805_05736.ribbonEndTrace
        (borromeanBraid (B₂.simpleObj (π i)) (B₂.simpleObj (π j)) (B₂.simpleObj (π k)))) =
      B₁.unitEndEquiv (OMA.S_arxiv_1805_05736.ribbonEndTrace
        (borromeanBraid (B₁.simpleObj i) (B₁.simpleObj j) (B₁.simpleObj k))) := by
    intro i j k
    let eT := ((isoSimple i ⊗ᵢ isoSimple j) ⊗ᵢ isoSimple k)
    have h1 : borromeanBraid (B₂.simpleObj (π i)) (B₂.simpleObj (π j)) (B₂.simpleObj (π k)) =
        eT.inv ≫ borromeanBraid (F.obj (B₁.simpleObj i)) (F.obj (B₁.simpleObj j))
          (F.obj (B₁.simpleObj k)) ≫ eT.hom :=
      (borromeanBraid_natural (isoSimple i) (isoSimple j) (isoSimple k)).symm
    rw [h1, ribbonEndTrace_conj eT]
    rw [← borromeanBraid_map F (B₁.simpleObj i) (B₁.simpleObj j) (B₁.simpleObj k)]
    have hμ := ribbonEndTrace_conj
      (μ3 F (B₁.simpleObj i) (B₁.simpleObj j) (B₁.simpleObj k)).symm
      (F.map (borromeanBraid (B₁.simpleObj i) (B₁.simpleObj j) (B₁.simpleObj k)))
    dsimp only [Iso.symm_inv, Iso.symm_hom] at hμ
    rw [hμ]
    exact unitEndEquiv_ribbonEndTrace_map E _
  unfold borromeanSum
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hqdim i, hqdim j, hqdim k, htw i, htw j, htw k, hbor i j k]

end CategoricalBorromean

/-! ### Part 2: Exact evaluation of `borromeanBraid` and `borromeanSum` on `modularCat u hu` -/

section ConcreteBorromean

private lemma borroStep_tvec {u : ZMod 5} (X Y Z : Obj u) (d a b c : V)
    (h1 : a + b + c = d) (v : Fin (X.dim a) → ℂ) (w : Fin (Y.dim b) → ℂ)
    (z : Fin (Z.dim c) → ℂ) :
    ((borroStep X Y Z).toFun d).mulVec
      (tvec (tenObj X Y) Z d (a + b) c h1 (tvec X Y (a + b) a b rfl v w) z) =
      (ω u b a c * (ω u b c a)⁻¹) •
        tvec (tenObj Y Z) X d (b + c) a (by rw [← h1]; abel)
          (tvec Y Z (b + c) b c rfl ((Y.ρ b a).mulVec w) z)
          (((γ u a c (-c))⁻¹ • X.ρ a (-c)).mulVec v) := by
  unfold borroStep
  dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.associator,
    MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.whiskerRight,
    braiding, instBraidedCategory, assocIso, braidIso]
  rw [comp_mulVec, comp_mulVec, comp_mulVec]
  rw [tenHom_tvec, id_mulVec, braidHom_tvec]
  rw [assocHom_tvec' Y X Z d (a + b) b a c (add_comm b a) h1]
  simp only [Matrix.mulVec_smul]
  rw [tenHom_tvec, id_mulVec, braidInv_tvec]
  rw [assocInv_tvec' Y Z X d (a + c) b c a (add_comm c a) (by rw [← h1]; abel)]
  simp only [smul_smul]

private lemma borromeanBraid_homog {u : ZMod 5} (X Y Z : Obj u) (a b c : V)
    (hX : ∀ d, d ≠ a → X.dim d = 0) (hY : ∀ d, d ≠ b → Y.dim d = 0)
    (hZ : ∀ d, d ≠ c → Z.dim d = 0) :
    borromeanBraid X Y Z = e5 (-u * det3 a b c) • 𝟙 ((X ⊗ Y) ⊗ Z) := by
  refine Hom.ext fun d => ten3L_ext fun a' b' c' h1 v w z => ?_
  by_cases ha : a' = a
  · subst a'
    by_cases hb : b' = b
    · subst b'
      by_cases hc : c' = c
      · subst c'
        have hcomp :
            ((borromeanBraid X Y Z).toFun d).mulVec
              (tvec (tenObj X Y) Z d (a + b) c h1 (tvec X Y (a + b) a b rfl v w) z) =
            (ω u b a c * (ω u b c a)⁻¹ * ω u c b a * (ω u c a b)⁻¹ * ω u a c b *
                (ω u a b c)⁻¹) •
              tvec (tenObj X Y) Z d (a + b) c h1 (tvec X Y (a + b) a b rfl v w) z := by
          unfold borromeanBraid
          rw [comp_mulVec, comp_mulVec]
          rw [borroStep_tvec X Y Z d a b c h1 v w z]
          simp only [Matrix.mulVec_smul]
          rw [borroStep_tvec Y Z X d b c a (by rw [← h1]; abel)]
          simp only [Matrix.mulVec_smul]
          rw [borroStep_tvec Z X Y d c a b (by rw [← h1]; abel)]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          rw [Y.neg_mul_ρ b a, X.ρ_mul_neg a c, Z.neg_mul_ρ c b,
            Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
          simp only [smul_smul]
          congr 1; ring
        rw [hcomp, ω_borromean u a b c]
        change _ = (e5 (-u * det3 a b c) • (1 : Matrix _ _ ℂ)).mulVec _
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      · have hz : z = 0 := funext fun i => (Fin.cast (hZ c' hc) i).elim0
        rw [hz, tvec_zero_right, Matrix.mulVec_zero, Matrix.mulVec_zero]
    · have hw : w = 0 := funext fun i => (Fin.cast (hY b' hb) i).elim0
      rw [hw, tvec_zero_right, tvec_zero_left, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · have hv : v = 0 := funext fun i => (Fin.cast (hX a' ha) i).elim0
    rw [hv, tvec_zero_left, tvec_zero_left, Matrix.mulVec_zero, Matrix.mulVec_zero]

private lemma sum_dim_tenObj {u : ZMod 5} (X Y : Obj u) :
    ∑ c : V, ((tenObj X Y).dim c : ℂ) =
      (∑ a : V, (X.dim a : ℂ)) * (∑ b : V, (Y.dim b : ℂ)) := by
  have hcard : ∀ c : V, ((tenObj X Y).dim c : ℂ) =
      ∑ p : PairSum c, (X.dim p.fst : ℂ) * (Y.dim p.snd : ℂ) := by
    intro c
    have hnat : (tenObj X Y).dim c = ∑ p : PairSum c, X.dim p.fst * Y.dim p.snd := by
      have h1 := Fintype.card_congr (tenEquiv X Y c)
      simpa only [Fintype.card_fin, Fintype.card_sigma, Fintype.card_prod] using h1
    rw [hnat]; push_cast; rfl
  simp_rw [hcard]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_sigma']
  refine Fintype.sum_equiv
    { toFun := fun s => (s.2.fst, s.2.snd)
      invFun := fun ab => ⟨ab.1 + ab.2, ⟨ab.1, ab.2, rfl⟩⟩
      left_inv := fun ⟨c, ⟨a, b, hab⟩⟩ => by subst hab; rfl
      right_inv := fun ⟨a, b⟩ => rfl } _ _ (fun _ => rfl)

private lemma unitEndEquiv_ribbonEndTrace_smul_id {u : ZMod 5} (W : Obj u) (s : ℂ) :
    unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace (s • 𝟙 W)) =
      s * ∑ d : V, (W.dim d : ℂ) := by
  rw [unitEndEquiv_ribbonEndTrace]
  have htr : ∀ d : V, Matrix.trace ((s • 𝟙 W).toFun d) = s * (W.dim d : ℂ) := by
    intro d
    change Matrix.trace (s • (1 : Matrix (Fin (W.dim d)) (Fin (W.dim d)) ℂ)) = s * (W.dim d : ℂ)
    simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  simp_rw [htr, ← Finset.mul_sum]

private lemma sum_dim_simpleObj {u : ZMod 5} (i : Fin 745) :
    ∑ d : V, ((simpleObj u i).dim d : ℂ) = (simpleDimOfIdx (simpleIdxEquiv i) : ℂ) := by
  rw [Finset.sum_eq_single (fluxOfIdx (simpleIdxEquiv i))]
  · exact congrArg Nat.cast (simpleObjOfIdx_dim_self u (simpleIdxEquiv i))
  · intro d _ hd
    have h0 := simpleObjOfIdx_dim_ne u (simpleIdxEquiv i) hd
    change ((simpleObjOfIdx u (simpleIdxEquiv i)).dim d : ℂ) = 0
    rw [h0]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma qdim_modularCat (u : ZMod 5) (hu : u ≠ 0) (i : Fin 745) :
    qdim (modularCat u hu) i = (simpleDimOfIdx (simpleIdxEquiv i) : ℂ) := by
  change unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace (𝟙 (simpleObj u i))) = _
  have h1 : (𝟙 (simpleObj u i) : simpleObj u i ⟶ simpleObj u i) = (1 : ℂ) • 𝟙 (simpleObj u i) :=
    (one_smul ℂ _).symm
  rw [h1, unitEndEquiv_ribbonEndTrace_smul_id, one_mul, sum_dim_simpleObj]

private lemma twistVal_pow_five (i : Fin 745) :
    (twistVal i) ^ 5 = e5 (-QV (fluxOfIdx (simpleIdxEquiv i))) := by
  unfold twistVal
  cases h : simpleIdxEquiv i with
  | inl ξ =>
    simp [twistValOfIdx, fluxOfIdx, QV, dotV, e5_zero]
  | inr ak =>
    rcases ak with ⟨⟨a, ha⟩, k⟩
    simp only [twistValOfIdx, fluxOfIdx, mul_pow, e5_pow_nat]
    have hk : ((5 : ℕ) : ZMod 5) * k = 0 := by
      have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
      rw [h5, zero_mul]
    rw [hk, e5_zero, mul_one]
    unfold ga
    rw [e25_pow_five]
    congr 1
    simp only [Int.cast_neg, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      QV, dotV]

private lemma sum_simpleIdx_dim_sq (f : V → ℂ) :
    ∑ idx : SimpleIdx, (simpleDimOfIdx idx : ℂ) ^ 2 * f (fluxOfIdx idx) =
      125 * ∑ a : V, f a := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hE : ∑ ξ : V, (simpleDimOfIdx (Sum.inl ξ) : ℂ) ^ 2 * f (fluxOfIdx (Sum.inl ξ)) =
      125 * f 0 := by
    simp only [simpleDimOfIdx, fluxOfIdx, Nat.cast_one, one_pow, one_mul, Finset.sum_const,
      Finset.card_univ, card_V, nsmul_eq_mul]
    norm_num
  have hM : ∑ a : {x : V // x ≠ 0}, ∑ k : ZMod 5,
      (simpleDimOfIdx (Sum.inr (a, k)) : ℂ) ^ 2 * f (fluxOfIdx (Sum.inr (a, k))) =
      125 * ∑ a : {x : V // x ≠ 0}, f a.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [simpleDimOfIdx, fluxOfIdx, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    push_cast; ring
  rw [hE, hM, ← mul_add]
  have hsplit : ∑ a : V, f a = f 0 + ∑ a ∈ Finset.univ.erase (0 : V), f a :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
  have hrest : ∑ a : {x : V // x ≠ 0}, f a.1 = ∑ a ∈ Finset.univ.erase (0 : V), f a := by
    refine Finset.sum_bij (fun (a : {x : V // x ≠ 0}) _ => a.1) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩
    · intro a₁ _ a₂ _ h; exact Subtype.ext h
    · intro a ha; exact ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsplit, hrest]

/-- The pure `ZMod 5` Borromean cubic exponential sum
`Z(u) = ∑_{a,b,c ∈ V} e5(-Q(a) - Q(b) - Q(c) - u * det(a,b,c))`. -/
noncomputable def borroZ (u : ZMod 5) : ℂ :=
  ∑ a : V, ∑ b : V, ∑ c : V, e5 (-QV a - QV b - QV c - u * det3 a b c)

lemma borromeanSum_modularCat (u : ZMod 5) (hu : u ≠ 0) :
    borromeanSum (modularCat u hu) = (125 : ℂ) ^ 3 * borroZ u := by
  unfold borromeanSum
  change ∑ i : Fin 745, ∑ j : Fin 745, ∑ k : Fin 745,
      qdim (modularCat u hu) i * qdim (modularCat u hu) j * qdim (modularCat u hu) k *
        ((modularCat u hu).twistVal i) ^ 5 * ((modularCat u hu).twistVal j) ^ 5 *
        ((modularCat u hu).twistVal k) ^ 5 *
        (modularCat u hu).unitEndEquiv (OMA.S_arxiv_1805_05736.ribbonEndTrace
          (borromeanBraid ((modularCat u hu).simpleObj i) ((modularCat u hu).simpleObj j)
            ((modularCat u hu).simpleObj k))) = _
  have hterm : ∀ i j k : Fin 745,
      qdim (modularCat u hu) i * qdim (modularCat u hu) j * qdim (modularCat u hu) k *
        ((modularCat u hu).twistVal i) ^ 5 * ((modularCat u hu).twistVal j) ^ 5 *
        ((modularCat u hu).twistVal k) ^ 5 *
        (modularCat u hu).unitEndEquiv (OMA.S_arxiv_1805_05736.ribbonEndTrace
          (borromeanBraid ((modularCat u hu).simpleObj i) ((modularCat u hu).simpleObj j)
            ((modularCat u hu).simpleObj k))) =
      (simpleDimOfIdx (simpleIdxEquiv i) : ℂ) ^ 2 *
        ((simpleDimOfIdx (simpleIdxEquiv j) : ℂ) ^ 2 *
          ((simpleDimOfIdx (simpleIdxEquiv k) : ℂ) ^ 2 *
            e5 (-QV (fluxOfIdx (simpleIdxEquiv i)) - QV (fluxOfIdx (simpleIdxEquiv j)) -
                QV (fluxOfIdx (simpleIdxEquiv k)) -
                u * det3 (fluxOfIdx (simpleIdxEquiv i)) (fluxOfIdx (simpleIdxEquiv j))
                  (fluxOfIdx (simpleIdxEquiv k))))) := by
    intro i j k
    rw [qdim_modularCat, qdim_modularCat, qdim_modularCat]
    change _ * (twistVal i) ^ 5 * (twistVal j) ^ 5 * (twistVal k) ^ 5 *
      unitEndEquiv u (OMA.S_arxiv_1805_05736.ribbonEndTrace
        (borromeanBraid (simpleObj u i) (simpleObj u j) (simpleObj u k))) = _
    rw [twistVal_pow_five i, twistVal_pow_five j, twistVal_pow_five k]
    rw [borromeanBraid_homog (simpleObj u i) (simpleObj u j) (simpleObj u k)
      (fluxOfIdx (simpleIdxEquiv i)) (fluxOfIdx (simpleIdxEquiv j)) (fluxOfIdx (simpleIdxEquiv k))
      (fun _ h => simpleObjOfIdx_dim_ne u (simpleIdxEquiv i) h)
      (fun _ h => simpleObjOfIdx_dim_ne u (simpleIdxEquiv j) h)
      (fun _ h => simpleObjOfIdx_dim_ne u (simpleIdxEquiv k) h)]
    rw [unitEndEquiv_ribbonEndTrace_smul_id]
    dsimp only [MonoidalCategoryStruct.tensorObj]
    rw [sum_dim_tenObj, sum_dim_tenObj,
      sum_dim_simpleObj, sum_dim_simpleObj, sum_dim_simpleObj]
    have he : e5 (-QV (fluxOfIdx (simpleIdxEquiv i))) *
        e5 (-QV (fluxOfIdx (simpleIdxEquiv j))) *
        e5 (-QV (fluxOfIdx (simpleIdxEquiv k))) *
        e5 (-u * det3 (fluxOfIdx (simpleIdxEquiv i)) (fluxOfIdx (simpleIdxEquiv j))
          (fluxOfIdx (simpleIdxEquiv k))) =
        e5 (-QV (fluxOfIdx (simpleIdxEquiv i)) - QV (fluxOfIdx (simpleIdxEquiv j)) -
            QV (fluxOfIdx (simpleIdxEquiv k)) -
            u * det3 (fluxOfIdx (simpleIdxEquiv i)) (fluxOfIdx (simpleIdxEquiv j))
              (fluxOfIdx (simpleIdxEquiv k))) := by
      rw [← e5_add, ← e5_add, ← e5_add]; congr 1; ring
    calc _ = (simpleDimOfIdx (simpleIdxEquiv i) : ℂ) ^ 2 *
          ((simpleDimOfIdx (simpleIdxEquiv j) : ℂ) ^ 2 *
            ((simpleDimOfIdx (simpleIdxEquiv k) : ℂ) ^ 2 *
              (e5 (-QV (fluxOfIdx (simpleIdxEquiv i))) *
                e5 (-QV (fluxOfIdx (simpleIdxEquiv j))) *
                e5 (-QV (fluxOfIdx (simpleIdxEquiv k))) *
                e5 (-u * det3 (fluxOfIdx (simpleIdxEquiv i)) (fluxOfIdx (simpleIdxEquiv j))
                  (fluxOfIdx (simpleIdxEquiv k)))))) := by ring
      _ = _ := by rw [he]
  simp_rw [hterm]
  rw [Equiv.sum_comp simpleIdxEquiv (fun idx₁ => ∑ j : Fin 745, ∑ k : Fin 745,
    (simpleDimOfIdx idx₁ : ℂ) ^ 2 *
      ((simpleDimOfIdx (simpleIdxEquiv j) : ℂ) ^ 2 *
        ((simpleDimOfIdx (simpleIdxEquiv k) : ℂ) ^ 2 *
          e5 (-QV (fluxOfIdx idx₁) - QV (fluxOfIdx (simpleIdxEquiv j)) -
              QV (fluxOfIdx (simpleIdxEquiv k)) -
              u * det3 (fluxOfIdx idx₁) (fluxOfIdx (simpleIdxEquiv j))
                (fluxOfIdx (simpleIdxEquiv k))))))]
  have h1 : ∀ idx₁ : SimpleIdx,
      ∑ j : Fin 745, ∑ k : Fin 745,
        (simpleDimOfIdx idx₁ : ℂ) ^ 2 *
          ((simpleDimOfIdx (simpleIdxEquiv j) : ℂ) ^ 2 *
            ((simpleDimOfIdx (simpleIdxEquiv k) : ℂ) ^ 2 *
              e5 (-QV (fluxOfIdx idx₁) - QV (fluxOfIdx (simpleIdxEquiv j)) -
                  QV (fluxOfIdx (simpleIdxEquiv k)) -
                  u * det3 (fluxOfIdx idx₁) (fluxOfIdx (simpleIdxEquiv j))
                    (fluxOfIdx (simpleIdxEquiv k))))) =
      (simpleDimOfIdx idx₁ : ℂ) ^ 2 *
        (125 * (125 * ∑ b : V, ∑ c : V,
          e5 (-QV (fluxOfIdx idx₁) - QV b - QV c - u * det3 (fluxOfIdx idx₁) b c))) := by
    intro idx₁
    have hpull :
        ∑ j : Fin 745, ∑ k : Fin 745,
          (simpleDimOfIdx idx₁ : ℂ) ^ 2 *
            ((simpleDimOfIdx (simpleIdxEquiv j) : ℂ) ^ 2 *
              ((simpleDimOfIdx (simpleIdxEquiv k) : ℂ) ^ 2 *
                e5 (-QV (fluxOfIdx idx₁) - QV (fluxOfIdx (simpleIdxEquiv j)) -
                    QV (fluxOfIdx (simpleIdxEquiv k)) -
                    u * det3 (fluxOfIdx idx₁) (fluxOfIdx (simpleIdxEquiv j))
                      (fluxOfIdx (simpleIdxEquiv k))))) =
        (simpleDimOfIdx idx₁ : ℂ) ^ 2 *
          ∑ j : Fin 745, ∑ k : Fin 745,
            (simpleDimOfIdx (simpleIdxEquiv j) : ℂ) ^ 2 *
              ((simpleDimOfIdx (simpleIdxEquiv k) : ℂ) ^ 2 *
                e5 (-QV (fluxOfIdx idx₁) - QV (fluxOfIdx (simpleIdxEquiv j)) -
                    QV (fluxOfIdx (simpleIdxEquiv k)) -
                    u * det3 (fluxOfIdx idx₁) (fluxOfIdx (simpleIdxEquiv j))
                      (fluxOfIdx (simpleIdxEquiv k)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [hpull]
    refine congrArg ((simpleDimOfIdx idx₁ : ℂ) ^ 2 * ·) ?_
    rw [Equiv.sum_comp simpleIdxEquiv (fun idx₂ => ∑ k : Fin 745,
      (simpleDimOfIdx idx₂ : ℂ) ^ 2 *
        ((simpleDimOfIdx (simpleIdxEquiv k) : ℂ) ^ 2 *
          e5 (-QV (fluxOfIdx idx₁) - QV (fluxOfIdx idx₂) -
              QV (fluxOfIdx (simpleIdxEquiv k)) -
              u * det3 (fluxOfIdx idx₁) (fluxOfIdx idx₂)
                (fluxOfIdx (simpleIdxEquiv k)))))]
    have h2 : ∀ idx₂ : SimpleIdx,
        ∑ k : Fin 745,
          (simpleDimOfIdx idx₂ : ℂ) ^ 2 *
            ((simpleDimOfIdx (simpleIdxEquiv k) : ℂ) ^ 2 *
              e5 (-QV (fluxOfIdx idx₁) - QV (fluxOfIdx idx₂) -
                  QV (fluxOfIdx (simpleIdxEquiv k)) -
                  u * det3 (fluxOfIdx idx₁) (fluxOfIdx idx₂)
                    (fluxOfIdx (simpleIdxEquiv k)))) =
        (simpleDimOfIdx idx₂ : ℂ) ^ 2 *
          (125 * ∑ c : V,
            e5 (-QV (fluxOfIdx idx₁) - QV (fluxOfIdx idx₂) - QV c -
                u * det3 (fluxOfIdx idx₁) (fluxOfIdx idx₂) c)) := by
      intro idx₂
      rw [← Finset.mul_sum]
      refine congrArg ((simpleDimOfIdx idx₂ : ℂ) ^ 2 * ·) ?_
      rw [Equiv.sum_comp simpleIdxEquiv (fun idx₃ =>
        (simpleDimOfIdx idx₃ : ℂ) ^ 2 *
          e5 (-QV (fluxOfIdx idx₁) - QV (fluxOfIdx idx₂) -
              QV (fluxOfIdx idx₃) -
              u * det3 (fluxOfIdx idx₁) (fluxOfIdx idx₂)
                (fluxOfIdx idx₃)))]
      exact sum_simpleIdx_dim_sq (fun c =>
        e5 (-QV (fluxOfIdx idx₁) - QV (fluxOfIdx idx₂) - QV c -
            u * det3 (fluxOfIdx idx₁) (fluxOfIdx idx₂) c))
    simp_rw [h2]
    rw [sum_simpleIdx_dim_sq (fun b => 125 * ∑ c : V,
      e5 (-QV (fluxOfIdx idx₁) - QV b - QV c - u * det3 (fluxOfIdx idx₁) b c))]
    rw [← Finset.mul_sum]
  simp_rw [h1]
  rw [sum_simpleIdx_dim_sq (fun a =>
    125 * (125 * ∑ b : V, ∑ c : V, e5 (-QV a - QV b - QV c - u * det3 a b c)))]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  unfold borroZ
  ring

end ConcreteBorromean

/-! ### Part 3: Hubbard–Stratonovich evaluation of `borroZ 1` vs `borroZ 2` -/

section GaussEvaluation

/-- Quadratic Gauss sum `G(c) = ∑_{t : ZMod 5} e5(c * t^2)`. -/
private noncomputable def gauss5 (c : ZMod 5) : ℂ := ∑ t : ZMod 5, e5 (c * t ^ 2)

private noncomputable def g5 : ℂ := gauss5 1

private lemma gauss5_zero : gauss5 0 = 5 := by
  simp [gauss5, e5_zero]

private lemma gauss5_four : gauss5 4 = g5 := by
  unfold g5 gauss5
  refine Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod 5) (by decide)) _ _ fun t => ?_
  congr 1
  change 4 * t ^ 2 = 1 * (2 * t) ^ 2
  ring

private lemma gauss5_three : gauss5 3 = gauss5 2 := by
  unfold gauss5
  refine Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod 5) (by decide)) _ _ fun t => ?_
  congr 1
  change 3 * t ^ 2 = 2 * (2 * t) ^ 2
  have h8 : (8 : ZMod 5) = 3 := by decide
  linear_combination -t ^ 2 * h8

private lemma e5_sum_explicit : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
  have h := sum_e5
  change ∑ k : Fin 5, ζ ^ k.val = 0 at h
  rw [Fin.sum_univ_five] at h
  simpa using h

private lemma zmod5_inv_1 : (1 : ZMod 5)⁻¹ = 1 := inv_one
private lemma zmod5_inv_2 : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
private lemma zmod5_inv_3 : (3 : ZMod 5)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
private lemma zmod5_inv_4 : (4 : ZMod 5)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
private lemma zmod5_inv_neg1 : (-1 : ZMod 5)⁻¹ = -1 := by rw [inv_neg, inv_one]

private lemma sum_zmod5_eq (f : ZMod 5 → ℂ) :
    ∑ t : ZMod 5, f t = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

private lemma g5_eq : g5 = 1 + 2 * ζ + 2 * ζ ^ 4 := by
  unfold g5 gauss5
  rw [sum_zmod5_eq]
  have h0 : e5 (1 * (0 : ZMod 5) ^ 2) = 1 := by simp [e5_zero]
  have h1 : e5 (1 * (1 : ZMod 5) ^ 2) = ζ := by simp [e5_one]
  have h2 : e5 (1 * (2 : ZMod 5) ^ 2) = ζ ^ 4 := by
    have : (1 : ZMod 5) * (2 : ZMod 5) ^ 2 = (4 : ℕ) := by decide
    rw [this, e5_natCast]
  have h3 : e5 (1 * (3 : ZMod 5) ^ 2) = ζ ^ 4 := by
    have : (1 : ZMod 5) * (3 : ZMod 5) ^ 2 = (4 : ℕ) := by decide
    rw [this, e5_natCast]
  have h4 : e5 (1 * (4 : ZMod 5) ^ 2) = ζ := by
    have : (1 : ZMod 5) * (4 : ZMod 5) ^ 2 = 1 := by decide
    rw [this, e5_one]
  rw [h0, h1, h2, h3, h4]; ring

private lemma gauss5_two_eq : gauss5 2 = 1 + 2 * ζ ^ 2 + 2 * ζ ^ 3 := by
  unfold gauss5
  rw [sum_zmod5_eq]
  have h0 : e5 (2 * (0 : ZMod 5) ^ 2) = 1 := by simp [e5_zero]
  have h1 : e5 (2 * (1 : ZMod 5) ^ 2) = ζ ^ 2 := by
    have : (2 : ZMod 5) * (1 : ZMod 5) ^ 2 = (2 : ℕ) := by decide
    rw [this, e5_natCast]
  have h2 : e5 (2 * (2 : ZMod 5) ^ 2) = ζ ^ 3 := by
    have : (2 : ZMod 5) * (2 : ZMod 5) ^ 2 = (3 : ℕ) := by decide
    rw [this, e5_natCast]
  have h3 : e5 (2 * (3 : ZMod 5) ^ 2) = ζ ^ 3 := by
    have : (2 : ZMod 5) * (3 : ZMod 5) ^ 2 = (3 : ℕ) := by decide
    rw [this, e5_natCast]
  have h4 : e5 (2 * (4 : ZMod 5) ^ 2) = ζ ^ 2 := by
    have : (2 : ZMod 5) * (4 : ZMod 5) ^ 2 = (2 : ℕ) := by decide
    rw [this, e5_natCast]
  rw [h0, h1, h2, h3, h4]; ring

private lemma gauss5_two : gauss5 2 = -g5 := by
  rw [gauss5_two_eq, g5_eq]
  linear_combination 2 * e5_sum_explicit

private lemma g5_sq : g5 ^ 2 = 5 := by
  rw [g5_eq]
  have h5 := ζ_pow_five
  have hs := e5_sum_explicit
  linear_combination (4 * ζ ^ 3 + 8) * h5 + 4 * hs

private lemma g5_ne_zero : g5 ≠ 0 := by
  intro h0
  have h := g5_sq
  rw [h0, zero_pow (by norm_num)] at h
  norm_num at h

private lemma g5_im : g5.im = 0 := by
  have hstar : star g5 = g5 := by
    rw [g5_eq]
    have h4 : star (ζ ^ 4) = ζ := by
      rw [← e5_natCast 4, star_e5]
      have : -((4 : ℕ) : ZMod 5) = 1 := by decide
      rw [this, e5_one]
    have h1 : star ζ = ζ ^ 4 := by
      rw [star_ζ]
      exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', ζ_pow_five])
    simp only [star_add, star_one, star_mul', star_ofNat, h1, h4]
    ring
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar)

private lemma sum_e5_quad (c w : ZMod 5) (hc : c ≠ 0) :
    ∑ t : ZMod 5, e5 (c * t ^ 2 + w * t) = e5 (c⁻¹ * w ^ 2) * gauss5 c := by
  unfold gauss5
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (3 * c⁻¹ * w)) _ _ fun t => ?_
  rw [← e5_add]
  congr 1
  have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  have h6 : (6 : ZMod 5) = 1 := by decide
  have h9 : (9 : ZMod 5) = -1 := by decide
  change c * t ^ 2 + w * t = c⁻¹ * w ^ 2 + c * (t + 3 * c⁻¹ * w) ^ 2
  linear_combination -(w * t) * h6 - (c⁻¹ * w ^ 2) * h9 - (6 * w * t + 9 * c⁻¹ * w ^ 2) * hci

private lemma sum_V_quad (c : ZMod 5) (hc : c ≠ 0) (v : V) :
    ∑ x : V, e5 (c * QV x + dotV v x) = e5 (c⁻¹ * QV v) * (gauss5 c) ^ 3 := by
  have hprod : ∑ x : V, e5 (c * QV x + dotV v x) =
      ∏ i : Fin 3, ∑ t : ZMod 5, e5 (c * t ^ 2 + v i * t) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [QV, dotV, Fin.sum_univ_three, Fin.prod_univ_three, ← e5_add]
    congr 1; ring
  rw [hprod]
  simp_rw [sum_e5_quad c _ hc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simp only [QV, dotV, Fin.prod_univ_three, Fin.sum_univ_three, ← e5_add]
  congr 1; ring

private def crossV (a b : V) : V :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma det3_eq_dotV_crossV (a b c : V) : det3 a b c = dotV (crossV a b) c := by
  simp [det3, dotV, crossV, Fin.sum_univ_three]
  ring

private lemma QV_crossV (a b : V) : QV (crossV a b) = QV a * QV b - (dotV a b) ^ 2 := by
  simp [QV, dotV, crossV, Fin.sum_univ_three]
  ring

private lemma QV_smul (r : ZMod 5) (a : V) : QV (r • a) = r ^ 2 * QV a := by
  simp only [QV, dotV_smul_left, dotV_smul_right]; ring

private lemma card_QV_eq_thirty (q : ZMod 5) (hq : q = 1 ∨ q = 4) :
    ((Finset.univ.filter fun a : V => QV a = q).card : ℂ) = 30 := by
  have h5 : (5 : ℂ) * ((Finset.univ.filter fun a : V => QV a = q).card : ℂ) =
      ∑ a : V, ∑ r : ZMod 5, e5 (r * (QV a - q)) := by
    have hinner : ∀ a : V, ∑ r : ZMod 5, e5 (r * (QV a - q)) = if QV a = q then 5 else 0 := by
      intro a
      rw [Finset.sum_congr rfl fun r _ => by rw [mul_comm r (QV a - q)], sum_e5_mul]
      by_cases h : QV a = q
      · rw [if_pos (sub_eq_zero.mpr h), if_pos h]
      · rw [if_neg (sub_ne_zero.mpr h), if_neg h]
    simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hswap : ∑ a : V, ∑ r : ZMod 5, e5 (r * (QV a - q)) =
      ∑ r : ZMod 5, e5 (-r * q) * (gauss5 r) ^ 3 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfact : ∀ a : V, e5 (r * (QV a - q)) = e5 (-r * q) * e5 (r * QV a) := fun a => by
      rw [← e5_add]; congr 1; ring
    simp_rw [hfact, ← Finset.mul_sum]
    congr 1
    by_cases hr : r = 0
    · subst hr; simp [gauss5_zero, e5_zero]; norm_num
    · have hq0 := sum_V_quad r hr 0
      simp only [dotV_zero_left, add_zero, QV, dotV_zero_right, mul_zero, e5_zero, one_mul] at hq0
      exact hq0
  have heval : ∑ r : ZMod 5, e5 (-r * q) * (gauss5 r) ^ 3 = 150 := by
    rw [sum_zmod5_eq]
    have hg0 : gauss5 (0 : ZMod 5) = 5 := gauss5_zero
    have hg1 : gauss5 (1 : ZMod 5) = g5 := rfl
    have hg2 : gauss5 (2 : ZMod 5) = -g5 := gauss5_two
    have hg3 : gauss5 (3 : ZMod 5) = -g5 := gauss5_three.trans gauss5_two
    have hg4 : gauss5 (4 : ZMod 5) = g5 := gauss5_four
    have he0 : e5 (-(0 : ZMod 5) * q) = 1 := by simp [e5_zero]
    have hdiff : e5 (-(1 : ZMod 5) * q) + e5 (-(4 : ZMod 5) * q) -
        (e5 (-(2 : ZMod 5) * q) + e5 (-(3 : ZMod 5) * q)) = g5 := by
      rcases hq with rfl | rfl
      · have a1 : -(1 : ZMod 5) * 1 = (4 : ℕ) := by decide
        have a2 : -(2 : ZMod 5) * 1 = (3 : ℕ) := by decide
        have a3 : -(3 : ZMod 5) * 1 = (2 : ℕ) := by decide
        have a4 : -(4 : ZMod 5) * 1 = 1 := by decide
        rw [a1, a2, a3, a4, e5_natCast, e5_natCast, e5_natCast, e5_one, g5_eq]
        linear_combination -e5_sum_explicit
      · have a1 : -(1 : ZMod 5) * 4 = 1 := by decide
        have a2 : -(2 : ZMod 5) * 4 = (2 : ℕ) := by decide
        have a3 : -(3 : ZMod 5) * 4 = (3 : ℕ) := by decide
        have a4 : -(4 : ZMod 5) * 4 = (4 : ℕ) := by decide
        rw [a1, a2, a3, a4, e5_one, e5_natCast, e5_natCast, e5_natCast, g5_eq]
        linear_combination -e5_sum_explicit
    rw [he0, hg0, hg1, hg2, hg3, hg4]
    linear_combination g5 ^ 3 * hdiff + (g5 ^ 2 + 5) * g5_sq
  rw [hswap, heval] at h5
  linear_combination (1 / 5 : ℂ) * h5

private lemma gauss5_cube_mul_gauss5_inv (c lam : ZMod 5) (hc : c ≠ 0) (hlam : lam = 1 ∨ lam = 4) :
    (gauss5 c) ^ 3 * gauss5 (-c⁻¹ * lam) = 25 := by
  have hsq : g5 ^ 4 = 25 := by linear_combination (g5 ^ 2 + 5) * g5_sq
  have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
    fin_cases c
    · exact absurd rfl hc
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; rfl
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [zmod5_inv_1]
    rcases hlam with rfl | rfl
    · have h : -(1 : ZMod 5) * 1 = 4 := by decide
      rw [h, gauss5_four]; exact hsq
    · have h : -(1 : ZMod 5) * 4 = 1 := by decide
      rw [h]; exact hsq
  · rw [zmod5_inv_2]
    rcases hlam with rfl | rfl
    · have h : -(3 : ZMod 5) * 1 = 2 := by decide
      rw [h, gauss5_two]; linear_combination hsq
    · have h : -(3 : ZMod 5) * 4 = 3 := by decide
      rw [h, gauss5_three, gauss5_two]; linear_combination hsq
  · rw [zmod5_inv_3]
    rcases hlam with rfl | rfl
    · have h : -(2 : ZMod 5) * 1 = 3 := by decide
      rw [h, gauss5_three, gauss5_two]; linear_combination hsq
    · have h : -(2 : ZMod 5) * 4 = 2 := by decide
      rw [h, gauss5_three, gauss5_two]; linear_combination hsq
  · rw [zmod5_inv_4]
    rcases hlam with rfl | rfl
    · have h : -(4 : ZMod 5) * 1 = 1 := by decide
      rw [h, gauss5_four]; exact hsq
    · have h : -(4 : ZMod 5) * 4 = 4 := by decide
      rw [h, gauss5_four]; exact hsq

private lemma borroZ_eval (u : ZMod 5) (hu : u = 1 ∨ u = 2) :
    borroZ u = 625 * g5 + 15000 * e5 (-(-u ^ 2)⁻¹) := by
  let lam : ZMod 5 := -u ^ 2
  have hlam_cases : lam = 1 ∨ lam = 4 := by
    rcases hu with rfl | rfl
    · right; decide
    · left; decide
  have hlam_ne : lam ≠ 0 := by rcases hlam_cases with h | h <;> rw [h] <;> decide
  have hG_lam : gauss5 lam = g5 := by
    rcases hlam_cases with h | h
    · rw [h]; rfl
    · rw [h]; exact gauss5_four
  have hlam_inv_cases : lam⁻¹ = 1 ∨ lam⁻¹ = 4 := by
    rcases hlam_cases with h | h <;> rw [h]
    · left; exact zmod5_inv_1
    · right; exact zmod5_inv_4
  -- Step 1: evaluate the inner sum over c : V
  have hstep1 : borroZ u =
      g5 ^ 3 * ∑ a : V, e5 (-QV a) *
        ∑ b : V, e5 ((lam * QV a - 1) * QV b - lam * (dotV a b) ^ 2) := by
    unfold borroZ
    have hc_sum : ∀ a b : V,
        ∑ c : V, e5 (-QV a - QV b - QV c - u * det3 a b c) =
        g5 ^ 3 * (e5 (-QV a) * e5 ((lam * QV a - 1) * QV b - lam * (dotV a b) ^ 2)) := by
      intro a b
      have hfac : ∀ c : V,
          e5 (-QV a - QV b - QV c - u * det3 a b c) =
          e5 (-QV a - QV b) * e5 ((-1 : ZMod 5) * QV c + dotV ((-u) • crossV a b) c) := by
        intro c
        rw [← e5_add, dotV_smul_left, ← det3_eq_dotV_crossV]
        congr 1; ring
      simp_rw [hfac, ← Finset.mul_sum]
      rw [sum_V_quad (-1) (by decide) ((-u) • crossV a b)]
      have hgm1 : gauss5 (-1 : ZMod 5) = g5 := by
        change gauss5 4 = g5; exact gauss5_four
      rw [hgm1, zmod5_inv_neg1, QV_smul, QV_crossV]
      rw [mul_comm _ (g5 ^ 3), ← mul_assoc, mul_comm (e5 (-QV a - QV b)), mul_assoc]
      congr 1
      rw [← e5_add, ← e5_add]
      congr 1
      dsimp only [lam]
      ring
    simp_rw [hc_sum, ← Finset.mul_sum]
  -- Step 2: Hubbard–Stratonovich over s : ZMod 5
  have hstep2 : g5 * borroZ u =
      g5 ^ 3 * ∑ a : V, e5 (-QV a) *
        (if QV a = lam⁻¹ then (125 : ℂ) else 25) := by
    rw [hstep1, ← mul_assoc, mul_comm g5 (g5 ^ 3), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm g5, mul_assoc]
    congr 1
    rw [← hG_lam, mul_comm _ (gauss5 lam), Finset.mul_sum]
    have hHS : ∀ b : V,
        gauss5 lam * e5 ((lam * QV a - 1) * QV b - lam * (dotV a b) ^ 2) =
        ∑ s : ZMod 5, e5 (lam * s ^ 2) *
          e5 ((lam * QV a - 1) * QV b + dotV ((2 * lam * s) • a) b) := by
      intro b
      have hq := sum_e5_quad lam (2 * lam * dotV a b) hlam_ne
      have hexp : lam⁻¹ * (2 * lam * dotV a b) ^ 2 = -lam * (dotV a b) ^ 2 := by
        have hli : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam_ne
        have h4 : (4 : ZMod 5) = -1 := by decide
        linear_combination (4 * lam * (dotV a b) ^ 2) * hli + (lam * (dotV a b) ^ 2) * h4
      rw [hexp] at hq
      calc gauss5 lam * e5 ((lam * QV a - 1) * QV b - lam * (dotV a b) ^ 2)
          = e5 ((lam * QV a - 1) * QV b) * (e5 (-lam * (dotV a b) ^ 2) * gauss5 lam) := by
            rw [sub_eq_add_neg, e5_add]; ring
        _ = e5 ((lam * QV a - 1) * QV b) * ∑ s : ZMod 5, e5 (lam * s ^ 2 + 2 * lam * dotV a b * s) := by
            rw [hq]
        _ = ∑ s : ZMod 5, e5 (lam * s ^ 2) *
              e5 ((lam * QV a - 1) * QV b + dotV ((2 * lam * s) • a) b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← e5_add, ← e5_add, dotV_smul_left]
            congr 1; ring
    simp_rw [hHS]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    by_cases hqa : QV a = lam⁻¹
    · rw [if_pos hqa]
      have hc0 : lam * QV a - 1 = 0 := by rw [hqa, mul_inv_cancel₀ hlam_ne, sub_self]
      have ha_ne : a ≠ 0 := by
        intro h0; rw [h0] at hqa
        have hq0 : QV (0 : V) = 0 := by simp [QV, dotV]
        rw [hq0] at hqa
        exact inv_ne_zero hlam_ne hqa.symm
      rw [Finset.sum_eq_single (0 : ZMod 5)]
      · simp [hc0, e5_zero, dotV_zero_left]
      · intro s _ hs
        simp_rw [hc0, zero_mul, zero_add]
        rw [sum_e5_dotV]
        have hne : (2 * lam * s) • a ≠ 0 := by
          have h2 : (2 : ZMod 5) ≠ 0 := by decide
          exact smul_ne_zero (mul_ne_zero (mul_ne_zero h2 hlam_ne) hs) ha_ne
        rw [if_neg hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hqa]
      set c : ZMod 5 := lam * QV a - 1
      have hc_ne : c ≠ 0 := by
        intro hc0
        apply hqa
        have h1 : lam * QV a = 1 := sub_eq_zero.mp hc0
        calc QV a = lam⁻¹ * (lam * QV a) := by rw [← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]
          _ = lam⁻¹ := by rw [h1, mul_one]
      have hs_term : ∀ s : ZMod 5,
          e5 (lam * s ^ 2) * ∑ b : V, e5 (c * QV b + dotV ((2 * lam * s) • a) b) =
          (gauss5 c) ^ 3 * e5 ((-c⁻¹ * lam) * s ^ 2) := by
        intro s
        rw [sum_V_quad c hc_ne ((2 * lam * s) • a), QV_smul]
        rw [mul_comm _ ((gauss5 c) ^ 3), ← mul_assoc, mul_comm (e5 (lam * s ^ 2)), mul_assoc]
        congr 1
        rw [← e5_add]
        congr 1
        have h4 : (4 : ZMod 5) = -1 := by decide
        have hci : c⁻¹ * c = 1 := inv_mul_cancel₀ hc_ne
        have hcdef : lam * QV a = c + 1 := by dsimp only [c]; ring
        linear_combination (c⁻¹ * lam ^ 2 * QV a * s ^ 2) * h4 - (lam * s ^ 2) * hci -
          (c⁻¹ * lam * s ^ 2) * hcdef
      simp_rw [hs_term, ← Finset.mul_sum]
      exact gauss5_cube_mul_gauss5_inv c lam hc_ne hlam_cases
  -- Step 3: collapse the a-sum using `sum_V_quad` and `card_QV_eq_thirty`
  have hstep3 : ∑ a : V, e5 (-QV a) * (if QV a = lam⁻¹ then (125 : ℂ) else 25) =
      25 * g5 ^ 3 + 3000 * e5 (-lam⁻¹) := by
    have hsplit : ∀ a : V,
        e5 (-QV a) * (if QV a = lam⁻¹ then (125 : ℂ) else 25) =
        25 * e5 (-QV a) + (if QV a = lam⁻¹ then 100 * e5 (-lam⁻¹) else 0) := by
      intro a
      split_ifs with h
      · rw [h]; ring
      · ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hq_all : ∑ a : V, e5 (-QV a) = g5 ^ 3 := by
      have h := sum_V_quad (-1) (by decide) 0
      simp only [neg_mul, one_mul, dotV_zero_left, add_zero, QV, dotV_zero_right, mul_zero,
        e5_zero, one_mul] at h
      have hgm1 : gauss5 (-1 : ZMod 5) = g5 := by change gauss5 4 = g5; exact gauss5_four
      rw [hgm1] at h
      exact h
    rw [hq_all, card_QV_eq_thirty lam⁻¹ hlam_inv_cases]
    ring
  rw [hstep3] at hstep2
  have hmul : g5 * borroZ u = g5 * (625 * g5 + 15000 * e5 (-lam⁻¹)) := by
    rw [hstep2]
    linear_combination (25 * g5 ^ 4 + 125 * g5 ^ 2) * g5_sq +
      (3000 * g5 * e5 (-lam⁻¹)) * g5_sq
  exact mul_left_cancel₀ g5_ne_zero hmul

end GaussEvaluation

/-! ### Part 4: Separation of `modularCat 1` and `modularCat 2`, and main disproof -/

theorem borromeanSum_ne :
    borromeanSum (modularCat 1 (by decide)) ≠ borromeanSum (modularCat 2 (by decide)) := by
  intro heq
  have h1 : borromeanSum (modularCat 1 (by decide)) =
      (125 : ℂ) ^ 3 * (625 * g5 + 15000 * ζ) := by
    rw [borromeanSum_modularCat 1 (by decide), borroZ_eval 1 (Or.inl rfl)]
    have he1 : -(-(1 : ZMod 5) ^ 2)⁻¹ = 1 := by
      rw [one_pow, zmod5_inv_neg1, neg_neg]
    rw [he1, e5_one]
  have h2 : borromeanSum (modularCat 2 (by decide)) =
      (125 : ℂ) ^ 3 * (625 * g5 + 15000 * ζ⁻¹) := by
    rw [borromeanSum_modularCat 2 (by decide), borroZ_eval 2 (Or.inr rfl)]
    have he2 : -(-(2 : ZMod 5) ^ 2)⁻¹ = -1 := by
      have h : -(2 : ZMod 5) ^ 2 = 1 := by decide
      rw [h, zmod5_inv_1]
    rw [he2, e5_neg, e5_one]
  rw [h1, h2] at heq
  have hζinv_im : (ζ⁻¹).im = -Real.sin (2 * Real.pi / 5) := by
    rw [← star_ζ, Complex.star_def, Complex.conj_im, ζ_im]
  have him1 : ((125 : ℂ) ^ 3 * (625 * g5 + 15000 * ζ)).im =
      (125 : ℝ) ^ 3 * (15000 * Real.sin (2 * Real.pi / 5)) := by
    have hc1 : ((125 : ℂ) ^ 3) = (((125 : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
    have hc2 : (625 : ℂ) = ((625 : ℝ) : ℂ) := by push_cast; rfl
    have hc3 : (15000 : ℂ) = ((15000 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc1, hc2, hc3, Complex.im_ofReal_mul, Complex.add_im,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, g5_im, ζ_im]
    ring
  have him2 : ((125 : ℂ) ^ 3 * (625 * g5 + 15000 * ζ⁻¹)).im =
      -((125 : ℝ) ^ 3 * (15000 * Real.sin (2 * Real.pi / 5))) := by
    have hc1 : ((125 : ℂ) ^ 3) = (((125 : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
    have hc2 : (625 : ℂ) = ((625 : ℝ) : ℂ) := by push_cast; rfl
    have hc3 : (15000 : ℂ) = ((15000 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc1, hc2, hc3, Complex.im_ofReal_mul, Complex.add_im,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, g5_im, hζinv_im]
    ring
  have heq_im : ((125 : ℂ) ^ 3 * (625 * g5 + 15000 * ζ)).im =
      ((125 : ℂ) ^ 3 * (625 * g5 + 15000 * ζ⁻¹)).im := congrArg Complex.im heq
  rw [him1, him2] at heq_im
  linarith [sin_two_pi_div_five_pos]

end ARXIV1805_05736

/-- Disproof of the conjecture that `(S, T, W)` is a complete invariant of modular categories. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1805_05736.main) := by
  intro hmain
  have hEq : Nonempty (OMA.S_arxiv_1805_05736.ModularEquiv
      (ARXIV1805_05736.modularCat 1 (by decide)) (ARXIV1805_05736.modularCat 2 (by decide))) :=
    hmain (ARXIV1805_05736.modularCat 1 (by decide)) (ARXIV1805_05736.modularCat 2 (by decide))
      ⟨Equiv.refl _,
        ARXIV1805_05736.unnormS_modularCat_eq 1 2 (by decide) (by decide),
        ARXIV1805_05736.twistVal_modularCat_eq 1 2 (by decide) (by decide),
        ARXIV1805_05736.WMatrix_modularCat_eq 1 2 (by decide) (by decide)⟩
  rcases hEq with ⟨E⟩
  exact ARXIV1805_05736.borromeanSum_ne (ARXIV1805_05736.borromeanSum_eq_of_modularEquiv E)
