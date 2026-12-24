import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H1.R1.H2`

Credit: @ordinarybob, extending @justusklocke-cloud's verified EM4 continuation from `|t| ≤ 40` to `|t| ≤ 60` (`M = 24`).

Constructs the four mod-8 Dirichlet `L`-functions and regularised `g_0(s) = ((s - 1)/(s + 1)) L_0(s)`
via Euler-Maclaurin-4 analytic continuation, establishes all smoothness, symmetry, right-edge,
second-derivative, coarse-pole, and four-zone remainder bounds, and proves the log-derivative
Dirichlet series identity for `n ≡ 5 (mod 8)`.
-/


open scoped Real ComplexConjugate
open MeasureTheory Complex

namespace B5Step4B

-- ## 1. The four real Dirichlet characters mod 8

def chiVal (k : Fin 4) (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0
  else match k with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => if n % 8 = 1 ∨ n % 8 = 5 then 1 else -1
    | ⟨2, _⟩ => if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1
    | ⟨3, _⟩ => if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1

lemma chiVal_mod8 (k : Fin 4) (n : ℕ) : chiVal k n = chiVal k (n % 8) := by
  unfold chiVal
  have h2 : (n % 8) % 2 = n % 2 := by omega
  have h8 : (n % 8) % 8 = n % 8 := Nat.mod_mod _ _
  rw [h2, h8]

lemma chiVal_one (k : Fin 4) : chiVal k 1 = 1 := by fin_cases k <;> decide
lemma chiVal_zero (k : Fin 4) : chiVal k 0 = 0 := by fin_cases k <;> decide

lemma chiVal_mul (k : Fin 4) (a b : ℕ) : chiVal k (a * b) = chiVal k a * chiVal k b := by
  rw [chiVal_mod8 k (a * b), Nat.mul_mod, chiVal_mod8 k a, chiVal_mod8 k b]
  have ha : a % 8 < 8 := Nat.mod_lt a (by omega)
  have hb : b % 8 < 8 := Nat.mod_lt b (by omega)
  generalize a % 8 = r at ha ⊢
  generalize b % 8 = s at hb ⊢
  fin_cases k <;> interval_cases r <;> interval_cases s <;> decide

lemma chiVal_sq_of_odd (k : Fin 4) {n : ℕ} (hn : n % 2 = 1) : chiVal k n * chiVal k n = 1 := by
  rw [chiVal_mod8]
  have h : n % 8 < 8 := Nat.mod_lt n (by omega)
  have h2 : (n % 8) % 2 = 1 := by omega
  generalize n % 8 = r at h h2 ⊢
  fin_cases k <;> interval_cases r <;> first | omega | decide

lemma chiVal_abs_le_one (k : Fin 4) (n : ℕ) : |chiVal k n| ≤ 1 := by
  rw [chiVal_mod8]
  have h : n % 8 < 8 := Nat.mod_lt n (by omega)
  generalize n % 8 = r at h ⊢
  fin_cases k <;> interval_cases r <;> decide

lemma chiVal_norm_le_one (k : Fin 4) (n : ℕ) : ‖(chiVal k n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast chiVal_abs_le_one k n

lemma chiVal_ortho (n : ℕ) :
    chiVal 0 n + chiVal 1 n - chiVal 2 n - chiVal 3 n = if n % 8 = 5 then 4 else 0 := by
  rw [chiVal_mod8 0 n, chiVal_mod8 1 n, chiVal_mod8 2 n, chiVal_mod8 3 n]
  have h : n % 8 < 8 := Nat.mod_lt n (by omega)
  generalize n % 8 = r at h ⊢
  interval_cases r <;> decide

lemma chiVal_sum_odd_eq_zero {k : Fin 4} (hk : k ≠ 0) :
    chiVal k 1 + chiVal k 3 + chiVal k 5 + chiVal k 7 = 0 := by
  fin_cases k
  · exact absurd rfl hk
  · decide
  · decide
  · decide

lemma zmod8_unit_val_odd (u : (ZMod 8)ˣ) : u.val.val % 2 = 1 := by
  have hcop : Nat.Coprime u.val.val 8 := (ZMod.isUnit_iff_coprime u.val.val 8).mp (by simp)
  have hlt : u.val.val < 8 := u.val.val_lt
  generalize u.val.val = r at hcop hlt ⊢
  interval_cases r <;> first | rfl | (exfalso; revert hcop; decide)

noncomputable def dirChar (k : Fin 4) : DirichletCharacter ℂ 8 :=
  MulChar.ofUnitHom
    { toFun := fun u =>
        Units.mk (chiVal k u.val.val : ℂ) (chiVal k u.val.val : ℂ)
          (by exact_mod_cast chiVal_sq_of_odd k (zmod8_unit_val_odd u))
          (by exact_mod_cast chiVal_sq_of_odd k (zmod8_unit_val_odd u))
      map_one' := by
        ext
        change (chiVal k ((1 : ZMod 8).val) : ℂ) = 1
        rw [show (1 : ZMod 8).val = 1 by decide, chiVal_one]; norm_num
      map_mul' := fun u v => by
        ext
        change (chiVal k ((u.val * v.val).val) : ℂ) =
          (chiVal k u.val.val : ℂ) * (chiVal k v.val.val : ℂ)
        rw [ZMod.val_mul, ← chiVal_mod8, chiVal_mul]; push_cast; rfl }

lemma dirChar_apply_nat (k : Fin 4) (n : ℕ) : dirChar k (n : ZMod 8) = (chiVal k n : ℂ) := by
  by_cases hu : IsUnit (n : ZMod 8)
  · obtain ⟨u, hu_eq⟩ := hu
    rw [← hu_eq]
    unfold dirChar
    rw [MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe]
    change (chiVal k u.val.val : ℂ) = (chiVal k n : ℂ)
    rw [hu_eq, ZMod.val_natCast, ← chiVal_mod8]
  · rw [MulChar.map_nonunit _ hu]
    have hgcd : ¬ Nat.Coprime n 8 := by
      intro hc; exact hu ((ZMod.isUnit_iff_coprime n 8).mpr hc)
    have heven : n % 2 = 0 := by
      have hlt : n % 8 < 8 := Nat.mod_lt n (by omega)
      have hcop : Nat.Coprime (n % 8) 8 ↔ Nat.Coprime n 8 := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
          Nat.gcd_comm n 8, Nat.gcd_rec 8 n]
      by_contra ho
      have hmod : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
      rcases hmod with h | h | h | h <;>
        exact hgcd (hcop.mp (by rw [h]; decide))
    unfold chiVal; simp [heven]

-- ## 2. Bernoulli polynomials B1..B4 and Order-4 Euler-Maclaurin for `(8k + r)^{-s}`

noncomputable def B1 (u : ℝ) : ℝ := u - 1 / 2
noncomputable def B2 (u : ℝ) : ℝ := u ^ 2 - u + 1 / 6
noncomputable def B3 (u : ℝ) : ℝ := u ^ 3 - (3 / 2) * u ^ 2 + (1 / 2) * u
noncomputable def B4 (u : ℝ) : ℝ := u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30

lemma hasDerivAt_B1 (u : ℝ) : HasDerivAt B1 1 u := by
  have h := (hasDerivAt_id u).sub_const (1 / 2 : ℝ)
  exact h

lemma hasDerivAt_B2 (u : ℝ) : HasDerivAt B2 (2 * B1 u) u := by
  have h := ((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).add_const (1 / 6 : ℝ)
  push_cast at h
  have heq : (2 : ℝ) * u ^ (2 - 1) - 1 = 2 * B1 u := by unfold B1; ring
  rw [heq] at h; exact h

lemma hasDerivAt_B3 (u : ℝ) : HasDerivAt B3 (3 * B2 u) u := by
  have h := ((hasDerivAt_pow 3 u).sub ((hasDerivAt_pow 2 u).const_mul (3 / 2 : ℝ))).add
    ((hasDerivAt_id u).const_mul (1 / 2 : ℝ))
  push_cast at h
  have heq : (3 : ℝ) * u ^ (3 - 1) - (3 / 2) * ((2 : ℝ) * u ^ (2 - 1)) + (1 / 2) * 1 =
      3 * B2 u := by unfold B2; ring
  rw [heq] at h; exact h

lemma hasDerivAt_B4 (u : ℝ) : HasDerivAt B4 (4 * B3 u) u := by
  have h := (((hasDerivAt_pow 4 u).sub ((hasDerivAt_pow 3 u).const_mul (2 : ℝ))).add
    (hasDerivAt_pow 2 u)).sub_const (1 / 30 : ℝ)
  push_cast at h
  have heq : (4 : ℝ) * u ^ (4 - 1) - 2 * ((3 : ℝ) * u ^ (3 - 1)) + (2 : ℝ) * u ^ (2 - 1) =
      4 * B3 u := by unfold B3; ring
  rw [heq] at h; exact h

lemma abs_B4_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |B4 u| ≤ 1 / 30 := by
  unfold B4
  have hfac : u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30 = (u * (1 - u)) ^ 2 - 1 / 30 := by ring
  rw [hfac, abs_le]
  have hp : 0 ≤ u * (1 - u) := mul_nonneg h0 (by linarith)
  have hle : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hsq1 : 0 ≤ (u * (1 - u)) ^ 2 := sq_nonneg _
  have hsq2 : (u * (1 - u)) ^ 2 ≤ 1 / 16 := by nlinarith
  constructor <;> linarith

lemma ofReal_cpow_eq_cexp {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x : ℂ) ^ w) = Complex.exp (w * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le, mul_comm]

lemma norm_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖((x : ℂ) ^ w)‖ = x ^ w.re := by
  rw [ofReal_cpow_eq_cexp hx, Complex.norm_exp, Real.rpow_def_of_pos hx]
  congr 1; simp [mul_comm]

lemma hasDerivAt_ofReal_cpow_x (r : ℕ) (hr : 0 < r) (w : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x : ℝ => (((8 * x + r : ℝ) : ℂ) ^ w))
      ((8 * w) * (((8 * u + r : ℝ) : ℂ) ^ (w - 1))) u := by
  have hpos : 0 < 8 * u + (r : ℝ) := by positivity
  have hlog : HasDerivAt (fun x : ℝ => Real.log (8 * x + (r : ℝ))) (8 / (8 * u + (r : ℝ))) u := by
    have h1 : HasDerivAt (fun x : ℝ => 8 * x + (r : ℝ)) 8 u := by
      simpa using ((hasDerivAt_id u).const_mul (8 : ℝ)).add_const (r : ℝ)
    have h2 := h1.log hpos.ne'
    exact h2
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (w * (Real.log (8 * x + (r : ℝ)) : ℂ)))
      (Complex.exp (w * (Real.log (8 * u + (r : ℝ)) : ℂ)) * (w * ((8 / (8 * u + (r : ℝ)) : ℝ) : ℂ))) u := by
    have h3 : HasDerivAt (fun x : ℝ => w * (Real.log (8 * x + (r : ℝ)) : ℂ))
        (w * ((8 / (8 * u + (r : ℝ)) : ℝ) : ℂ)) u :=
      (hlog.ofReal_comp).const_mul w
    exact h3.cexp
  have hev : (fun x : ℝ => (((8 * x + r : ℝ) : ℂ) ^ w)) =ᶠ[nhds u]
      (fun x : ℝ => Complex.exp (w * (Real.log (8 * x + (r : ℝ)) : ℂ))) := by
    have hopen : IsOpen {x : ℝ | 0 < 8 * x + (r : ℝ)} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hopen.mem_nhds hpos] with x hx
    exact ofReal_cpow_eq_cexp hx w
  have hd := hexp.congr_of_eventuallyEq hev
  have hval : Complex.exp (w * (Real.log (8 * u + (r : ℝ)) : ℂ)) *
        (w * ((8 / (8 * u + (r : ℝ)) : ℝ) : ℂ)) =
      (8 * w) * (((8 * u + r : ℝ) : ℂ) ^ (w - 1)) := by
    rw [← ofReal_cpow_eq_cexp hpos, ofReal_cpow_eq_cexp hpos w, ofReal_cpow_eq_cexp hpos (w - 1),
      sub_mul, one_mul, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hpos]
    push_cast
    have hne : ((8 * u + (r : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp [hne]
  rwa [hval] at hd

lemma continuousOn_ofReal_cpow_x (r : ℕ) (hr : 0 < r) (w : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun x : ℝ => (((8 * x + r : ℝ) : ℂ) ^ w)) (Set.uIcc a b) := by
  intro u hu
  rw [Set.uIcc_of_le hab] at hu
  exact (hasDerivAt_ofReal_cpow_x r hr w (le_trans ha hu.1)).continuousAt.continuousWithinAt

lemma em4_unit_step (r : ℕ) (hr : 0 < r) (k : ℕ) (s : ℂ) :
    (((8 * k + r : ℕ) : ℂ) ^ (-s)) =
      (∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (((8 * u + r : ℝ) : ℂ) ^ (-s))) +
      (1 / 2 : ℂ) * ((((8 * k + r : ℕ) : ℂ) ^ (-s)) - (((8 * (k + 1) + r : ℕ) : ℂ) ^ (-s))) +
      ((8 : ℂ) * s / 12) * ((((8 * k + r : ℕ) : ℂ) ^ (-s - 1)) - (((8 * (k + 1) + r : ℕ) : ℂ) ^ (-s - 1))) -
      ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) *
        ((((8 * k + r : ℕ) : ℂ) ^ (-s - 3)) - (((8 * (k + 1) + r : ℕ) : ℂ) ^ (-s - 3))) -
      ((4096 : ℂ) * s * (s + 1) * (s + 2) * (s + 3) / 24) *
        ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (B4 (u - (k : ℝ)) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) := by
  set a : ℝ := (k : ℝ)
  set b : ℝ := ((k + 1 : ℕ) : ℝ)
  have ha0 : 0 ≤ a := Nat.cast_nonneg k
  have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
  have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
  have h0_nn : ∀ u ∈ Set.uIcc a b, 0 ≤ u := by
    intro u hu; rw [Set.uIcc_of_le hab] at hu; exact le_trans ha0 hu.1
  let f0 : ℝ → ℂ := fun u => (((8 * u + r : ℝ) : ℂ) ^ (-s))
  let f1 : ℝ → ℂ := fun u => (-8 * s) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 1))
  let f2 : ℝ → ℂ := fun u => (64 * s * (s + 1)) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 2))
  let f3 : ℝ → ℂ := fun u => (-512 * s * (s + 1) * (s + 2)) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 3))
  let f4 : ℝ → ℂ := fun u => (4096 * s * (s + 1) * (s + 2) * (s + 3)) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))
  have hf0 : ∀ u ∈ Set.uIcc a b, HasDerivAt f0 (f1 u) u := fun u hu => by
    have h := hasDerivAt_ofReal_cpow_x r hr (-s) (h0_nn u hu)
    have heq : 8 * (-s) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 1)) = f1 u := by dsimp [f1]; ring
    rwa [heq] at h
  have hf1 : ∀ u ∈ Set.uIcc a b, HasDerivAt f1 (f2 u) u := fun u hu => by
    have h := (hasDerivAt_ofReal_cpow_x r hr (-s - 1) (h0_nn u hu)).const_mul (-8 * s)
    have heq : (-8 * s) * ((8 * (-s - 1)) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 1 - 1))) = f2 u := by
      dsimp [f2]; rw [show (-s - 1 - 1 : ℂ) = -s - 2 by ring]; ring
    rwa [heq] at h
  have hf2 : ∀ u ∈ Set.uIcc a b, HasDerivAt f2 (f3 u) u := fun u hu => by
    have h := (hasDerivAt_ofReal_cpow_x r hr (-s - 2) (h0_nn u hu)).const_mul (64 * s * (s + 1))
    have heq : (64 * s * (s + 1)) * ((8 * (-s - 2)) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 2 - 1))) = f3 u := by
      dsimp [f3]; rw [show (-s - 2 - 1 : ℂ) = -s - 3 by ring]; ring
    rwa [heq] at h
  have hf3 : ∀ u ∈ Set.uIcc a b, HasDerivAt f3 (f4 u) u := fun u hu => by
    have h := (hasDerivAt_ofReal_cpow_x r hr (-s - 3) (h0_nn u hu)).const_mul (-512 * s * (s + 1) * (s + 2))
    have heq : (-512 * s * (s + 1) * (s + 2)) * ((8 * (-s - 3)) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 3 - 1))) = f4 u := by
      dsimp [f4]; rw [show (-s - 3 - 1 : ℂ) = -s - 4 by ring]; ring
    rwa [heq] at h
  have hint_f1 : IntervalIntegrable f1 volume a b :=
    ((continuousOn_ofReal_cpow_x r hr (-s - 1) ha0 hab).const_mul _).intervalIntegrable
  have hint_f2 : IntervalIntegrable f2 volume a b :=
    ((continuousOn_ofReal_cpow_x r hr (-s - 2) ha0 hab).const_mul _).intervalIntegrable
  have hint_f3 : IntervalIntegrable f3 volume a b :=
    ((continuousOn_ofReal_cpow_x r hr (-s - 3) ha0 hab).const_mul _).intervalIntegrable
  have hint_f4 : IntervalIntegrable f4 volume a b :=
    ((continuousOn_ofReal_cpow_x r hr (-s - 4) ha0 hab).const_mul _).intervalIntegrable
  have hB1 : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => (B1 (x - a) : ℂ)) (1 : ℂ) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => B1 (x - a)) 1 u := by
      have h := (hasDerivAt_B1 (u - a)).comp u ((hasDerivAt_id u).sub_const a)
      simpa [Function.comp_def] using h
    simpa using h1.ofReal_comp
  have hB2 : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => ((B2 (x - a) / 2 : ℝ) : ℂ)) (B1 (u - a) : ℂ) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => B2 (x - a) / 2) (B1 (u - a)) u := by
      have h := ((hasDerivAt_B2 (u - a)).comp u ((hasDerivAt_id u).sub_const a)).div_const 2
      have heq : (2 * B1 (u - a) * 1) / 2 = B1 (u - a) := by ring
      rw [heq] at h; exact h
    exact h1.ofReal_comp
  have hB3 : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => ((B3 (x - a) / 6 : ℝ) : ℂ)) ((B2 (u - a) / 2 : ℝ) : ℂ) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => B3 (x - a) / 6) (B2 (u - a) / 2) u := by
      have h := ((hasDerivAt_B3 (u - a)).comp u ((hasDerivAt_id u).sub_const a)).div_const 6
      have heq : (3 * B2 (u - a) * 1) / 6 = B2 (u - a) / 2 := by ring
      rw [heq] at h; exact h
    exact h1.ofReal_comp
  have hB4 : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => ((B4 (x - a) / 24 : ℝ) : ℂ)) ((B3 (u - a) / 6 : ℝ) : ℂ) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => B4 (x - a) / 24) (B3 (u - a) / 6) u := by
      have h := ((hasDerivAt_B4 (u - a)).comp u ((hasDerivAt_id u).sub_const a)).div_const 24
      have heq : (4 * B3 (u - a) * 1) / 24 = B3 (u - a) / 6 := by ring
      rw [heq] at h; exact h
    exact h1.ofReal_comp
  have hstep1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf0 hB1 hint_f1 intervalIntegrable_const
  have hstep2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf1 hB2 hint_f2
    (Continuous.intervalIntegrable (by unfold B1; fun_prop) a b)
  have hstep3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf2 hB3 hint_f3
    (Continuous.intervalIntegrable (by unfold B2; fun_prop) a b)
  have hstep4 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf3 hB4 hint_f4
    (Continuous.intervalIntegrable (by unfold B3; fun_prop) a b)
  simp only [mul_one, sub_self, hba] at hstep1 hstep2 hstep3 hstep4
  have hB1_0 : (B1 0 : ℂ) = -(1 / 2 : ℂ) := by unfold B1; push_cast; ring
  have hB1_1 : (B1 1 : ℂ) = (1 / 2 : ℂ) := by unfold B1; push_cast; ring
  have hB2_0 : ((B2 0 / 2 : ℝ) : ℂ) = (1 / 12 : ℂ) := by unfold B2; push_cast; ring
  have hB2_1 : ((B2 1 / 2 : ℝ) : ℂ) = (1 / 12 : ℂ) := by unfold B2; push_cast; ring
  have hB3_0 : ((B3 0 / 6 : ℝ) : ℂ) = 0 := by unfold B3; push_cast; ring
  have hB3_1 : ((B3 1 / 6 : ℝ) : ℂ) = 0 := by unfold B3; push_cast; ring
  have hB4_0 : ((B4 0 / 24 : ℝ) : ℂ) = -(1 / 720 : ℂ) := by unfold B4; push_cast; ring
  have hB4_1 : ((B4 1 / 24 : ℝ) : ℂ) = -(1 / 720 : ℂ) := by unfold B4; push_cast; ring
  rw [hB1_0, hB1_1] at hstep1
  rw [hB2_0, hB2_1] at hstep2
  rw [hB3_0, hB3_1] at hstep3
  rw [hB4_0, hB4_1] at hstep4
  have hmul_comm4 : (∫ x in a..b, f4 x * ((B4 (x - a) / 24 : ℝ) : ℂ)) =
      ((4096 : ℂ) * s * (s + 1) * (s + 2) * (s + 3) / 24) *
        ∫ u in a..b, (B4 (u - a) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp [f4]; push_cast; ring
  rw [hstep2] at hstep1
  rw [hstep3] at hstep1
  rw [hstep4] at hstep1
  rw [hmul_comm4] at hstep1
  have hfa : f0 a = (((8 * k + r : ℕ) : ℂ) ^ (-s)) := by dsimp [f0, a]; push_cast; rfl
  have hfb : f0 b = (((8 * (k + 1) + r : ℕ) : ℂ) ^ (-s)) := by dsimp [f0, b]; push_cast; rfl
  have hf1a : f1 a = (-8 * s) * (((8 * k + r : ℕ) : ℂ) ^ (-s - 1)) := by dsimp [f1, a]; push_cast; rfl
  have hf1b : f1 b = (-8 * s) * (((8 * (k + 1) + r : ℕ) : ℂ) ^ (-s - 1)) := by dsimp [f1, b]; push_cast; rfl
  have hf3a : f3 a = (-512 * s * (s + 1) * (s + 2)) * (((8 * k + r : ℕ) : ℂ) ^ (-s - 3)) := by
    dsimp [f3, a]; push_cast; rfl
  have hf3b : f3 b = (-512 * s * (s + 1) * (s + 2)) * (((8 * (k + 1) + r : ℕ) : ℂ) ^ (-s - 3)) := by
    dsimp [f3, b]; push_cast; rfl
  rw [hfa, hfb, hf1a, hf1b, hf3a, hf3b] at hstep1
  dsimp only [f0] at hstep1
  linear_combination -hstep1

lemma em4_sum_Ico (r : ℕ) (hr : 0 < r) (M K : ℕ) (hMK : M ≤ K) {s : ℂ} (hs1 : s ≠ 1) :
    (∑ k ∈ Finset.Ico M K, (((8 * k + r : ℕ) : ℂ) ^ (-s))) =
      ((((8 * M + r : ℕ) : ℂ) ^ (1 - s) - ((8 * K + r : ℕ) : ℂ) ^ (1 - s)) / (8 * (s - 1))) +
      (1 / 2 : ℂ) * ((((8 * M + r : ℕ) : ℂ) ^ (-s)) - (((8 * K + r : ℕ) : ℂ) ^ (-s))) +
      ((8 : ℂ) * s / 12) * ((((8 * M + r : ℕ) : ℂ) ^ (-s - 1)) - (((8 * K + r : ℕ) : ℂ) ^ (-s - 1))) -
      ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) *
        ((((8 * M + r : ℕ) : ℂ) ^ (-s - 3)) - (((8 * K + r : ℕ) : ℂ) ^ (-s - 3))) -
      ((4096 : ℂ) * s * (s + 1) * (s + 2) * (s + 3) / 24) *
        ∫ u in Set.Ioc (M : ℝ) (K : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) := by
  induction K, hMK using Nat.le_induction with
  | base =>
    simp
  | succ k hMk ih =>
    rw [Finset.sum_Ico_succ_top hMk, em4_unit_step r hr k s, ih]
    -- Evaluate ∫_k^{k+1} (8u+r)^{-s} du = ((8k+r)^{1-s} - (8(k+1)+r)^{1-s}) / (8(s-1))
    have h1s : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hs1' : (s - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hs1
    have hpow_int : ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (((8 * u + r : ℝ) : ℂ) ^ (-s)) =
        ((((8 * k + r : ℕ) : ℂ) ^ (1 - s) - ((8 * (k + 1) + r : ℕ) : ℂ) ^ (1 - s)) / (8 * (s - 1))) := by
      have hd : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ => (((8 * x + r : ℝ) : ℂ) ^ (1 - s)) / (8 * (1 - s)))
            (((8 * u + r : ℝ) : ℂ) ^ (-s)) u := by
        intro u hu
        have hab : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [Set.uIcc_of_le hab] at hu
        have h := (hasDerivAt_ofReal_cpow_x r hr (1 - s) (le_trans (Nat.cast_nonneg k) hu.1)).div_const (8 * (1 - s))
        have heq : (8 * (1 - s) * (((8 * u + r : ℝ) : ℂ) ^ (1 - s - 1))) / (8 * (1 - s)) =
            (((8 * u + r : ℝ) : ℂ) ^ (-s)) := by
          rw [show (1 - s - 1 : ℂ) = -s by ring]
          field_simp [h1s]
        rwa [heq] at h
      have hint : IntervalIntegrable (fun u : ℝ => (((8 * u + r : ℝ) : ℂ) ^ (-s)))
          volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        (continuousOn_ofReal_cpow_x r hr (-s) (Nat.cast_nonneg k) (by push_cast; linarith)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      push_cast; field_simp [h1s, hs1']; ring
    -- Relate ∫_k^{k+1} B4(u-k) f = ∫_{Ioc k (k+1)} B4(fract u) f
    have hfract_eq : ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          (B4 (u - (k : ℝ)) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) =
        ∫ u in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) := by
      have hab : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [intervalIntegral.integral_of_le hab]
      have hae : Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ) =ᵐ[volume] Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        MeasureTheory.Ioo_ae_eq_Ioc
      rw [← MeasureTheory.setIntegral_congr_set hae, ← MeasureTheory.setIntegral_congr_set hae]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hfl : ⌊u⌋ = (k : ℤ) := by
        refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
        · have h1 := hu.1; push_cast at h1 ⊢; linarith
        · have h2 := hu.2; push_cast at h2 ⊢; linarith
      rw [Int.fract, hfl]; push_cast; rfl
    -- Split ∫_{Ioc M (k+1)} = ∫_{Ioc M k} + ∫_{Ioc k (k+1)}
    have hint_B4 : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntegrableOn (fun u : ℝ => (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)))
          (Set.Ioc a b) volume := by
      intro a b ha0 hab
      have hcont : ContinuousOn (fun u : ℝ => (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) (Set.Icc a b) := by
        simpa [Set.uIcc_of_le hab] using continuousOn_ofReal_cpow_x r hr (-s - 4) ha0 hab
      have hpow_int : IntegrableOn (fun u : ℝ => (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) (Set.Ioc a b) volume :=
        (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      refine (hpow_int.norm.const_mul (1 / 30 : ℝ)).mono' ?_ ?_
      · have hm1 : Measurable (fun u : ℝ => (B4 (Int.fract u) : ℂ)) := by
          have : Measurable B4 := by unfold B4; fun_prop
          exact Complex.continuous_ofReal.measurable.comp (this.comp measurable_fract)
        exact (hm1.aestronglyMeasurable.mul hpow_int.aestronglyMeasurable)
      · refine Filter.Eventually.of_forall fun u => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hfr := abs_B4_le (Int.fract_nonneg u) (Int.fract_lt_one u).le
        exact mul_le_mul_of_nonneg_right hfr (norm_nonneg _)
    have hsplit : ∫ u in Set.Ioc (M : ℝ) ((k + 1 : ℕ) : ℝ),
          (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) =
        (∫ u in Set.Ioc (M : ℝ) (k : ℝ),
          (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) +
        (∫ u in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) := by
      have hunion : Set.Ioc (M : ℝ) ((k + 1 : ℕ) : ℝ) =
          Set.Ioc (M : ℝ) (k : ℝ) ∪ Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        (Set.Ioc_union_Ioc_eq_Ioc (by exact_mod_cast hMk) (by push_cast; linarith)).symm
      rw [hunion, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_B4 (M : ℝ) (k : ℝ) (Nat.cast_nonneg M) (by exact_mod_cast hMk))
        (hint_B4 (k : ℝ) ((k + 1 : ℕ) : ℝ) (Nat.cast_nonneg k) (by push_cast; linarith))]
    rw [hpow_int, hfract_eq, hsplit]
    ring

-- ## 3. Analytic continuation `H_em4`, `L_func`, `g0_func`, and `LSeries` bridge

noncomputable def H_em4_main (r M : ℕ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range M, (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
  (((8 * M + r : ℕ) : ℂ) ^ (1 - s)) / (8 * (s - 1)) +
  (1 / 2 : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-s)) +
  ((8 : ℂ) * s / 12) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1)) -
  ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 3))

noncomputable def H_em4_rem (r M : ℕ) (s : ℂ) : ℂ :=
  -((4096 : ℂ) * s * (s + 1) * (s + 2) * (s + 3) / 24) *
    ∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))

noncomputable def H_em4 (r M : ℕ) (s : ℂ) : ℂ :=
  H_em4_main r M s + H_em4_rem r M s

lemma integrableOn_B4_cpow_Ioi (r M : ℕ) (hr : 0 < r) {s : ℂ} (hs : -3 < s.re) :
    IntegrableOn (fun u : ℝ => (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)))
      (Set.Ioi (M : ℝ)) volume := by
  have h1 : IntegrableOn (fun u : ℝ => (8 * u + (r : ℝ)) ^ (-s.re - 4)) (Set.Ioi (M : ℝ)) volume := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := -s.re - 4) (c := (8 * (M : ℝ) + (r : ℝ)))
      (by linarith) (by positivity)
    have hsc : IntegrableOn (fun u : ℝ => (8 * u + (r : ℝ)) ^ (-s.re - 4)) (Set.Ioi (M : ℝ)) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi] at hpow ⊢
      have hind : (Set.Ioi (M : ℝ)).indicator (fun x => (8 * x + (r : ℝ)) ^ (-s.re - 4)) =
          (fun u : ℝ => (Set.Ioi (8 * (M : ℝ) + (r : ℝ))).indicator (fun y => y ^ (-s.re - 4)) (8 * u + (r : ℝ))) := by
        ext u
        by_cases hu : (M : ℝ) < u
        · have hu' : 8 * (M : ℝ) + (r : ℝ) < 8 * u + (r : ℝ) := by linarith
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Ioi.mpr hu')]
        · have hu' : ¬ 8 * (M : ℝ) + (r : ℝ) < 8 * u + (r : ℝ) := by linarith
          rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hu), Set.indicator_of_notMem (mt Set.mem_Ioi.mp hu')]
      rw [hind]
      exact (hpow.comp_add_right (r : ℝ)).comp_mul_left' (by norm_num : (8 : ℝ) ≠ 0)
    exact hsc
  refine (h1.const_mul (1 / 30 : ℝ)).mono' ?_ ?_
  · have hm1 : Measurable (fun u : ℝ => (B4 (Int.fract u) : ℂ)) := by
      have : Measurable B4 := by unfold B4; fun_prop
      exact Complex.continuous_ofReal.measurable.comp (this.comp measurable_fract)
    have hm2 : Measurable (fun u : ℝ => (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) := by
      have hc : Measurable (fun u : ℝ => ((8 * u + (r : ℝ) : ℝ) : ℂ)) := by fun_prop
      exact hc.pow_const (-s - 4)
    exact (hm1.mul hm2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hpos : 0 < 8 * u + (r : ℝ) := by
      have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have huM : (M : ℝ) < u := hu
      have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow hpos]
    have hre : (-s - 4 : ℂ).re = -s.re - 4 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (abs_B4_le (Int.fract_nonneg u) (Int.fract_lt_one u).le)
      (Real.rpow_nonneg hpos.le _)

lemma norm_H_em4_rem_le (r M : ℕ) (hr : 0 < r) {s : ℂ} (hs : -3 < s.re) :
    ‖H_em4_rem r M s‖ ≤
      ((512 : ℝ) / 720) * ‖s * (s + 1) * (s + 2) * (s + 3)‖ *
        ((8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := by
  unfold H_em4_rem
  rw [norm_mul, norm_neg]
  have hint_pos : IntegrableOn (fun u : ℝ => (8 * u + (r : ℝ)) ^ (-s.re - 4)) (Set.Ioi (M : ℝ)) volume := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := -s.re - 4) (c := (8 * (M : ℝ) + (r : ℝ)))
      (by linarith) (by positivity)
    rw [← integrable_indicator_iff measurableSet_Ioi] at hpow ⊢
    have hind : (Set.Ioi (M : ℝ)).indicator (fun x => (8 * x + (r : ℝ)) ^ (-s.re - 4)) =
        (fun u : ℝ => (Set.Ioi (8 * (M : ℝ) + (r : ℝ))).indicator (fun y => y ^ (-s.re - 4)) (8 * u + (r : ℝ))) := by
      ext u
      by_cases hu : (M : ℝ) < u
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith))]
      · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hu), Set.indicator_of_notMem (mt Set.mem_Ioi.mp (by linarith))]
    rw [hind]
    exact (hpow.comp_add_right (r : ℝ)).comp_mul_left' (by norm_num : (8 : ℝ) ≠ 0)
  have hint_val : ∫ u in Set.Ioi (M : ℝ), (8 * u + (r : ℝ)) ^ (-s.re - 4) =
      (8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (8 * (s.re + 3)) := by
    have hne : -s.re - 3 ≠ 0 := by linarith
    have hd : ∀ u ∈ Set.Ici (M : ℝ),
        HasDerivAt (fun x : ℝ => (8 * x + (r : ℝ)) ^ (-s.re - 3) / (8 * (-s.re - 3)))
          ((8 * u + (r : ℝ)) ^ (-s.re - 4)) u := by
      intro u hu
      have hpos : 0 < 8 * u + (r : ℝ) := by
        have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have huM : (M : ℝ) ≤ u := hu
        have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        linarith
      have hlin : HasDerivAt (fun x : ℝ => 8 * x + (r : ℝ)) 8 u := by
        simpa using ((hasDerivAt_id u).const_mul (8 : ℝ)).add_const (r : ℝ)
      have h1 := ((hlin.rpow_const (Or.inl hpos.ne') (p := -s.re - 3))).div_const (8 * (-s.re - 3))
      have heq : 8 * (-s.re - 3) * (8 * u + (r : ℝ)) ^ (-s.re - 3 - 1) / (8 * (-s.re - 3)) =
          (8 * u + (r : ℝ)) ^ (-s.re - 4) := by
        rw [show (-s.re - 3 - 1 : ℝ) = -s.re - 4 by ring]
        field_simp [hne]
      rwa [heq] at h1
    have htend : Filter.Tendsto (fun x : ℝ => (8 * x + (r : ℝ)) ^ (-s.re - 3) / (8 * (-s.re - 3)))
        Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun x : ℝ => 8 * x + (r : ℝ)) Filter.atTop Filter.atTop :=
        (Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id).atTop_add tendsto_const_nhds
      have h0 : Filter.Tendsto (fun x : ℝ => (8 * x + (r : ℝ)) ^ (-s.re - 3)) Filter.atTop (nhds 0) :=
        ((tendsto_rpow_neg_atTop (show 0 < s.re + 3 by linarith)).comp hlin).congr fun x => by
          dsimp; congr 1; ring
      simpa using h0.div_const (8 * (-s.re - 3))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_pos htend]
    field_simp [hne, show s.re + 3 ≠ 0 by linarith]; ring
  have hnorm_int : ‖∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))‖ ≤
      (1 / 30 : ℝ) * ((8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (8 * (s.re + 3))) := by
    calc ‖∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))‖
        ≤ ∫ u in Set.Ioi (M : ℝ), ‖(B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (M : ℝ), (1 / 30 : ℝ) * (8 * u + (r : ℝ)) ^ (-s.re - 4) := by
          refine setIntegral_mono_on (integrableOn_B4_cpow_Ioi r M hr hs).norm
            (hint_pos.const_mul _) measurableSet_Ioi fun u hu => ?_
          have hpos : 0 < 8 * u + (r : ℝ) := by
            have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
            have huM : (M : ℝ) < u := hu
            have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow hpos]
          have hre : (-s - 4 : ℂ).re = -s.re - 4 := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (abs_B4_le (Int.fract_nonneg u) (Int.fract_lt_one u).le)
            (Real.rpow_nonneg hpos.le _)
      _ = (1 / 30 : ℝ) * ((8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (8 * (s.re + 3))) := by
          rw [integral_const_mul, hint_val]
  have hpref : ‖(4096 : ℂ) * s * (s + 1) * (s + 2) * (s + 3) / 24‖ =
      (4096 / 24 : ℝ) * ‖s * (s + 1) * (s + 2) * (s + 3)‖ := by
    rw [show (4096 : ℂ) * s * (s + 1) * (s + 2) * (s + 3) / 24 =
      ((4096 / 24 : ℝ) : ℂ) * (s * (s + 1) * (s + 2) * (s + 3)) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [hpref]
  have h1 := mul_le_mul_of_nonneg_left hnorm_int (by positivity : 0 ≤ (4096 / 24 : ℝ) * ‖s * (s + 1) * (s + 2) * (s + 3)‖)
  refine le_trans h1 (le_of_eq ?_)
  field_simp [show s.re + 3 ≠ 0 by linarith]
  ring

lemma H_em4_eq_tsum (r M : ℕ) (hr : 0 < r) {s : ℂ} (hs : 1 < s.re) :
    H_em4 r M s = ∑' k : ℕ, (((8 * k + r : ℕ) : ℂ) ^ (-s)) := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  -- Show partial sums ∑_{k < K} tend to H_em4 r M s as K → ∞
  have hsum : Summable (fun k : ℕ => (((8 * k + r : ℕ) : ℂ) ^ (-s))) := by
    have hcmp : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ (-s.re))) := by
      have := Real.summable_nat_rpow_inv.mpr hs
      rw [← summable_nat_add_iff 1] at this
      exact this.congr fun k => by push_cast; rw [Real.rpow_neg (by positivity)]
    refine Summable.of_norm_bounded hcmp fun k => ?_
    have hpos : (0 : ℝ) < (8 * k + r : ℕ) := by exact_mod_cast (show 0 < 8 * k + r by omega)
    have hcast : (((8 * k + r : ℕ) : ℂ) ^ (-s)) = (((((8 * k + r : ℕ) : ℝ) : ℂ)) ^ (-s)) := by
      push_cast; rfl
    rw [hcast, norm_ofReal_cpow hpos]
    simp only [neg_re]
    have hle : (k + 1 : ℝ) ≤ ((8 * k + r : ℕ) : ℝ) := by exact_mod_cast (show k + 1 ≤ 8 * k + r by omega)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
  have htend_tsum : Filter.Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, (((8 * k + r : ℕ) : ℂ) ^ (-s)))
      Filter.atTop (nhds (∑' k : ℕ, (((8 * k + r : ℕ) : ℂ) ^ (-s)))) :=
    hsum.hasSum.tendsto_sum_nat
  have htend_em : Filter.Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, (((8 * k + r : ℕ) : ℂ) ^ (-s)))
      Filter.atTop (nhds (H_em4 r M s)) := by
    have hev : (fun K : ℕ => ∑ k ∈ Finset.range K, (((8 * k + r : ℕ) : ℂ) ^ (-s))) =ᶠ[Filter.atTop]
        fun K : ℕ =>
          H_em4_main r M s
          - (((8 * K + r : ℕ) : ℂ) ^ (1 - s)) / (8 * (s - 1))
          - (1 / 2 : ℂ) * (((8 * K + r : ℕ) : ℂ) ^ (-s))
          - ((8 : ℂ) * s / 12) * (((8 * K + r : ℕ) : ℂ) ^ (-s - 1))
          + ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * K + r : ℕ) : ℂ) ^ (-s - 3))
          - ((4096 : ℂ) * s * (s + 1) * (s + 2) * (s + 3) / 24) *
              ∫ u in Set.Ioc (M : ℝ) (K : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) := by
      filter_upwards [Filter.eventually_ge_atTop M] with K hMK
      rw [← Finset.sum_range_add_sum_Ico _ hMK, em4_sum_Ico r hr M K hMK hs1]
      unfold H_em4_main; ring
    rw [Filter.tendsto_congr' hev]
    have hpow_zero : ∀ w : ℂ, w.re < 0 →
        Filter.Tendsto (fun K : ℕ => (((8 * K + r : ℕ) : ℂ) ^ w)) Filter.atTop (nhds 0) := by
      intro w hw
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrew : (fun K : ℕ => ‖(((8 * K + r : ℕ) : ℂ) ^ w)‖) =
          fun K : ℕ => ((8 * (K : ℝ) + (r : ℝ)) ^ w.re) := by
        ext K
        have hpos : (0 : ℝ) < 8 * (K : ℝ) + (r : ℝ) := by positivity
        have hcast : (((8 * K + r : ℕ) : ℂ) ^ w) = (((8 * (K : ℝ) + (r : ℝ) : ℝ) : ℂ) ^ w) := by
          push_cast; rfl
        rw [hcast, norm_ofReal_cpow hpos]
      rw [hrew]
      have hlin : Filter.Tendsto (fun K : ℕ => 8 * (K : ℝ) + (r : ℝ)) Filter.atTop Filter.atTop :=
        ((Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
      exact ((tendsto_rpow_neg_atTop (show 0 < -w.re by linarith)).comp hlin).congr fun K => by
        dsimp; rw [neg_neg]
    have ht1 := (hpow_zero (1 - s) (by simp; linarith)).div_const (8 * (s - 1))
    have ht2 := (hpow_zero (-s) (by simp; linarith)).const_mul (1 / 2 : ℂ)
    have ht3 := (hpow_zero (-s - 1) (by simp; linarith)).const_mul ((8 : ℂ) * s / 12)
    have ht4 := (hpow_zero (-s - 3) (by simp; linarith)).const_mul ((512 : ℂ) * s * (s + 1) * (s + 2) / 720)
    have hint_full := integrableOn_B4_cpow_Ioi r M hr (by linarith)
    have ht_int : Filter.Tendsto (fun K : ℕ =>
          ∫ u in Set.Ioc (M : ℝ) (K : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)))
        Filter.atTop
        (nhds (∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)))) := by
      have hconv : Filter.Tendsto (fun K : ℕ =>
            ∫ u in Set.Ioi (M : ℝ), (Set.Iic (K : ℝ)).indicator
              (fun x => (B4 (Int.fract x) : ℂ) * (((8 * x + r : ℝ) : ℂ) ^ (-s - 4))) u)
          Filter.atTop
          (nhds (∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x => ‖(B4 (Int.fract x) : ℂ) * (((8 * x + r : ℝ) : ℂ) ^ (-s - 4))‖) ?_ ?_ hint_full.norm ?_
        · exact Filter.Eventually.of_forall fun K =>
            hint_full.aestronglyMeasurable.indicator measurableSet_Iic
        · exact Filter.Eventually.of_forall fun K => Filter.Eventually.of_forall fun x => by
            by_cases hx : x ≤ (K : ℝ)
            · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx)]
            · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hx), norm_zero]; exact norm_nonneg _
        · refine Filter.Eventually.of_forall fun x => ?_
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop ⌈x⌉₊] with K hK
          have hxK : x ≤ (K : ℝ) := le_trans (Nat.le_ceil x) (by exact_mod_cast hK)
          exact (Set.indicator_of_mem (Set.mem_Iic.mpr hxK)
            (fun y => (B4 (Int.fract y) : ℂ) * (((8 * y + r : ℝ) : ℂ) ^ (-s - 4)))).symm
      refine hconv.congr fun K => ?_
      rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
    have hcomb := ((((tendsto_const_nhds (x := H_em4_main r M s)).sub ht1).sub ht2).sub ht3).add ht4
    have hcomb2 := hcomb.sub (ht_int.const_mul ((4096 : ℂ) * s * (s + 1) * (s + 2) * (s + 3) / 24))
    have hlim_eq : H_em4_main r M s - 0 / (8 * (s - 1)) - 1 / 2 * 0 - 8 * s / 12 * 0 +
        512 * s * (s + 1) * (s + 2) / 720 * 0 -
        4096 * s * (s + 1) * (s + 2) * (s + 3) / 24 *
          ∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) =
        H_em4 r M s := by
      unfold H_em4 H_em4_rem; ring
    rwa [hlim_eq] at hcomb2
  exact tendsto_nhds_unique htend_em htend_tsum

-- ## 4. Differentiation under the integral sign for `H_em4_rem` and `poleFree`

lemma integrableOn_logpow_rpow_Ioi (r M m : ℕ) (hr : 0 < r) {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun u : ℝ => |Real.log (8 * u + (r : ℝ))| ^ m * (8 * u + (r : ℝ)) ^ (-α))
      (Set.Ioi (M : ℝ)) volume := by
  -- Use log y ≤ y^ε / ε for ε = (α - 1) / (2 * (m + 1)) > 0
  set ε : ℝ := (α - 1) / (2 * ((m : ℝ) + 1))
  have hε : 0 < ε := by positivity
  have hpow : IntegrableOn (fun u : ℝ => (8 * u + (r : ℝ)) ^ (-(α - (m : ℝ) * ε))) (Set.Ioi (M : ℝ)) volume := by
    have hlt : -(α - (m : ℝ) * ε) < -1 := by
      have hm_le : (m : ℝ) * ε ≤ (α - 1) / 2 := by
        dsimp [ε]
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have h2 : (m : ℝ) * ((α - 1) / (2 * ((m : ℝ) + 1))) =
            ((m : ℝ) / ((m : ℝ) + 1)) * ((α - 1) / 2) := by field_simp [hpos.ne']
        rw [h2]; nlinarith
      linarith
    have h0 := integrableOn_Ioi_rpow_of_lt (a := -(α - (m : ℝ) * ε)) (c := (8 * (M : ℝ) + (r : ℝ)))
      hlt (by positivity)
    rw [← integrable_indicator_iff measurableSet_Ioi] at h0 ⊢
    have hind : (Set.Ioi (M : ℝ)).indicator (fun x => (8 * x + (r : ℝ)) ^ (-(α - (m : ℝ) * ε))) =
        (fun u : ℝ => (Set.Ioi (8 * (M : ℝ) + (r : ℝ))).indicator (fun y => y ^ (-(α - (m : ℝ) * ε)))
          (8 * u + (r : ℝ))) := by
      ext u
      by_cases hu : (M : ℝ) < u
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith))]
      · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hu), Set.indicator_of_notMem (mt Set.mem_Ioi.mp (by linarith))]
    rw [hind]
    exact (h0.comp_add_right (r : ℝ)).comp_mul_left' (by norm_num : (8 : ℝ) ≠ 0)
  refine (hpow.const_mul ((1 / ε) ^ m)).mono' ?_ ?_
  · have hm : Measurable (fun u : ℝ => |Real.log (8 * u + (r : ℝ))| ^ m * (8 * u + (r : ℝ)) ^ (-α)) := by
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have huM : (M : ℝ) < u := hu
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hy1 : 1 ≤ 8 * u + (r : ℝ) := by linarith
    have hy0 : 0 < 8 * u + (r : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (8 * u + (r : ℝ)) := Real.log_nonneg hy1
    have hlog_le : Real.log (8 * u + (r : ℝ)) ≤ (1 / ε) * (8 * u + (r : ℝ)) ^ ε := by
      have h1 : ε * Real.log (8 * u + (r : ℝ)) ≤ Real.exp (ε * Real.log (8 * u + (r : ℝ))) :=
        le_trans (by linarith) (Real.add_one_le_exp _)
      rw [mul_comm, ← Real.rpow_def_of_pos hy0] at h1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]
      linarith
    have hpow_le : |Real.log (8 * u + (r : ℝ))| ^ m ≤ (1 / ε) ^ m * (8 * u + (r : ℝ)) ^ ((m : ℝ) * ε) := by
      rw [abs_of_nonneg hlog_nn]
      calc (Real.log (8 * u + (r : ℝ))) ^ m
          ≤ ((1 / ε) * (8 * u + (r : ℝ)) ^ ε) ^ m := pow_le_pow_left₀ hlog_nn hlog_le m
        _ = (1 / ε) ^ m * ((8 * u + (r : ℝ)) ^ ε) ^ m := mul_pow _ _ _
        _ = (1 / ε) ^ m * (8 * u + (r : ℝ)) ^ ((m : ℝ) * ε) := by
            rw [← Real.rpow_natCast ((8 * u + (r : ℝ)) ^ ε) m, ← Real.rpow_mul hy0.le, mul_comm ε]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hy0.le _))]
    calc |Real.log (8 * u + (r : ℝ))| ^ m * (8 * u + (r : ℝ)) ^ (-α)
        ≤ ((1 / ε) ^ m * (8 * u + (r : ℝ)) ^ ((m : ℝ) * ε)) * (8 * u + (r : ℝ)) ^ (-α) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hy0.le _)
      _ = (1 / ε) ^ m * (8 * u + (r : ℝ)) ^ (-(α - (m : ℝ) * ε)) := by
          rw [mul_assoc, ← Real.rpow_add hy0]; congr 2; ring

lemma hasDerivAt_B4_logpow_integral (r M m : ℕ) (hr : 0 < r) {s0 : ℂ} (hs0 : -3 < s0.re) :
    HasDerivAt
      (fun s : ℂ => ∫ u in Set.Ioi (M : ℝ),
        (B4 (Int.fract u) : ℂ) * ((Real.log (8 * u + (r : ℝ)) : ℂ) ^ m) *
          (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)))
      (∫ u in Set.Ioi (M : ℝ),
        -(B4 (Int.fract u) : ℂ) * ((Real.log (8 * u + (r : ℝ)) : ℂ) ^ (m + 1)) *
          (((8 * u + r : ℝ) : ℂ) ^ (-s0 - 4))) s0 := by
  set δ : ℝ := (s0.re + 3) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set σb : ℝ := s0.re - δ
  have hσb : -3 < σb := by dsimp [σb, δ]; linarith
  have hball : Metric.ball s0 δ ∈ nhds s0 := Metric.ball_mem_nhds s0 hδ
  have hbound_int : IntegrableOn (fun u : ℝ =>
      (1 / 30 : ℝ) * (|Real.log (8 * u + (r : ℝ))| ^ (m + 1) * (8 * u + (r : ℝ)) ^ (-(σb + 4))))
      (Set.Ioi (M : ℝ)) volume :=
    (integrableOn_logpow_rpow_Ioi r M (m + 1) hr (by linarith)).const_mul _
  have hmeas : ∀ (k : ℕ) (s : ℂ), AEStronglyMeasurable (fun u : ℝ =>
      (B4 (Int.fract u) : ℂ) * ((Real.log (8 * u + (r : ℝ)) : ℂ) ^ k) *
        (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) (volume.restrict (Set.Ioi (M : ℝ))) := by
    intro k s
    have hm1 : Measurable (fun u : ℝ => (B4 (Int.fract u) : ℂ)) := by
      have : Measurable B4 := by unfold B4; fun_prop
      exact Complex.continuous_ofReal.measurable.comp (this.comp measurable_fract)
    have hm2 : Measurable (fun u : ℝ => ((Real.log (8 * u + (r : ℝ)) : ℂ) ^ k)) := by fun_prop
    have hm3 : Measurable (fun u : ℝ => (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) :=
      (show Measurable fun u : ℝ => ((8 * u + (r : ℝ) : ℝ) : ℂ) by fun_prop).pow_const _
    exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
  have hF_int : IntegrableOn (fun u : ℝ =>
      (B4 (Int.fract u) : ℂ) * ((Real.log (8 * u + (r : ℝ)) : ℂ) ^ m) *
        (((8 * u + r : ℝ) : ℂ) ^ (-s0 - 4))) (Set.Ioi (M : ℝ)) volume := by
    refine ((integrableOn_logpow_rpow_Ioi r M m hr (by linarith : 1 < s0.re + 4)).const_mul (1 / 30 : ℝ)).mono'
      (hmeas m s0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have huM : (M : ℝ) < u := hu
    have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hpos : 0 < 8 * u + (r : ℝ) := by linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, norm_ofReal_cpow hpos]
    have hre : (-s0 - 4 : ℂ).re = -(s0.re + 4) := by simp; ring
    rw [hre, mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_B4_le (Int.fract_nonneg u) (Int.fract_lt_one u).le)
      (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hpos.le _))
  let F' : ℂ → ℝ → ℂ := fun s u =>
    -(B4 (Int.fract u) : ℂ) * ((Real.log (8 * u + (r : ℝ)) : ℂ) ^ (m + 1)) *
      (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s0 δ) (F' := F')
    hball (Filter.Eventually.of_forall fun s => hmeas m s) hF_int
    ((hmeas (m + 1) s0).neg.congr (Filter.Eventually.of_forall fun u => by dsimp [F']; simp))
    ?_ hbound_int ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro s hs
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have huM : (M : ℝ) < u := hu
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hy1 : 1 ≤ 8 * u + (r : ℝ) := by linarith
    have hpos : 0 < 8 * u + (r : ℝ) := by linarith
    have hsre : σb ≤ s.re := by
      have hd : ‖s - s0‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
      have hre_le : |s.re - s0.re| ≤ ‖s - s0‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s0)
      rw [abs_le] at hre_le; dsimp [σb]; linarith
    dsimp [F']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow hpos]
    have hre : (-s - 4 : ℂ).re = -(s.re + 4) := by simp; ring
    rw [hre, mul_assoc]
    have hrpow_le : (8 * u + (r : ℝ)) ^ (-(s.re + 4)) ≤ (8 * u + (r : ℝ)) ^ (-(σb + 4)) :=
      Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
    exact mul_le_mul (abs_B4_le (Int.fract_nonneg u) (Int.fract_lt_one u).le)
      (mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg (abs_nonneg _) _))
      (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hpos.le _))
      (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro s _
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have huM : (M : ℝ) < u := hu
    have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hpos : 0 < 8 * u + (r : ℝ) := by linarith
    have hd_pow : HasDerivAt (fun z : ℂ => (((8 * u + r : ℝ) : ℂ) ^ (-z - 4)))
        (-(Real.log (8 * u + (r : ℝ)) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) s := by
      have h1 : HasDerivAt (fun z : ℂ => (-z - 4) * (Real.log (8 * u + (r : ℝ)) : ℂ))
          (-(Real.log (8 * u + (r : ℝ)) : ℂ)) s := by
        have := (((hasDerivAt_id s).neg).sub_const (4 : ℂ)).mul_const (Real.log (8 * u + (r : ℝ)) : ℂ)
        simpa using this
      have h2 := h1.cexp
      have heq : (fun z : ℂ => Complex.exp ((-z - 4) * (Real.log (8 * u + (r : ℝ)) : ℂ))) =
          (fun z : ℂ => (((8 * u + r : ℝ) : ℂ) ^ (-z - 4))) := by
        ext z; exact (ofReal_cpow_eq_cexp hpos (-z - 4)).symm
      rw [heq] at h2
      have hval : Complex.exp ((-s - 4) * (Real.log (8 * u + (r : ℝ)) : ℂ)) * -(Real.log (8 * u + (r : ℝ)) : ℂ) =
          -(Real.log (8 * u + (r : ℝ)) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) := by
        rw [← ofReal_cpow_eq_cexp hpos]; ring
      rwa [hval] at h2
    have h3 := hd_pow.const_mul ((B4 (Int.fract u) : ℂ) * ((Real.log (8 * u + (r : ℝ)) : ℂ) ^ m))
    have hval : ((B4 (Int.fract u) : ℂ) * ((Real.log (8 * u + (r : ℝ)) : ℂ) ^ m)) *
          (-(Real.log (8 * u + (r : ℝ)) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) =
        -(B4 (Int.fract u) : ℂ) * ((Real.log (8 * u + (r : ℝ)) : ℂ) ^ (m + 1)) *
          (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) := by
      rw [pow_succ]; ring
    rwa [hval] at h3

lemma hasDerivAt_const_cpow_neg (n : ℕ) (hn : 0 < n) (a : ℂ) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((n : ℂ) ^ (-z + a)))
      (-(Real.log (n : ℝ) : ℂ) * ((n : ℂ) ^ (-s + a))) s := by
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : HasDerivAt (fun z : ℂ => (-z + a) * (Real.log (n : ℝ) : ℂ))
      (-(Real.log (n : ℝ) : ℂ)) s := by
    simpa using (((hasDerivAt_id s).neg).add_const a).mul_const (Real.log (n : ℝ) : ℂ)
  have h2 := h1.cexp
  have heq : (fun z : ℂ => Complex.exp ((-z + a) * (Real.log (n : ℝ) : ℂ))) =
      (fun z : ℂ => ((n : ℂ) ^ (-z + a))) := by
    ext z
    have h := ofReal_cpow_eq_cexp hpos (-z + a)
    simpa only [Complex.ofReal_natCast] using h.symm
  rw [heq] at h2
  have hval : Complex.exp ((-s + a) * (Real.log (n : ℝ) : ℂ)) * -(Real.log (n : ℝ) : ℂ) =
      -(Real.log (n : ℝ) : ℂ) * ((n : ℂ) ^ (-s + a)) := by
    have hc : ((n : ℂ) ^ (-s + a)) = Complex.exp ((-s + a) * (Real.log (n : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_natCast] using ofReal_cpow_eq_cexp hpos (-s + a)
    rw [hc]; ring
  rwa [hval] at h2

noncomputable def poleFree (r M : ℕ) (s : ℂ) : ℂ :=
  -(1 / 8 : ℂ) * ∫ t in (0 : ℝ)..(r : ℝ), (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s))

lemma poleFree_eq (r M : ℕ) (hM : 0 < M) {s : ℂ} (hs1 : s ≠ 1) :
    poleFree r M s =
      ((((8 * M + r : ℕ) : ℂ) ^ (1 - s)) - (((8 * M : ℕ) : ℂ) ^ (1 - s))) / (8 * (s - 1)) := by
  unfold poleFree
  have h1s : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1' : (s - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hs1
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (r : ℝ),
      HasDerivAt (fun x : ℝ => (((8 * (M : ℝ) + x : ℝ) : ℂ) ^ (1 - s)) / (1 - s))
        (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s)) t := by
    intro t ht
    rw [Set.uIcc_of_le hr0] at ht
    have hpos : 0 < 8 * (M : ℝ) + t := by linarith [ht.1]
    have hlog : HasDerivAt (fun x : ℝ => Real.log (8 * (M : ℝ) + x)) (1 / (8 * (M : ℝ) + t)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 8 * (M : ℝ) + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add (8 * (M : ℝ))
      exact h1.log hpos.ne'
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((1 - s) * (Real.log (8 * (M : ℝ) + x) : ℂ)))
        (Complex.exp ((1 - s) * (Real.log (8 * (M : ℝ) + t) : ℂ)) *
          ((1 - s) * ((1 / (8 * (M : ℝ) + t) : ℝ) : ℂ))) t :=
      ((hlog.ofReal_comp).const_mul (1 - s)).cexp
    have hev : (fun x : ℝ => (((8 * (M : ℝ) + x : ℝ) : ℂ) ^ (1 - s))) =ᶠ[nhds t]
        (fun x : ℝ => Complex.exp ((1 - s) * (Real.log (8 * (M : ℝ) + x) : ℂ))) := by
      have hopen : IsOpen {x : ℝ | 0 < 8 * (M : ℝ) + x} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hpos] with x hx
      exact ofReal_cpow_eq_cexp hx (1 - s)
    have h2 := (hexp.congr_of_eventuallyEq hev).div_const (1 - s)
    have hval : Complex.exp ((1 - s) * (Real.log (8 * (M : ℝ) + t) : ℂ)) *
          ((1 - s) * ((1 / (8 * (M : ℝ) + t) : ℝ) : ℂ)) / (1 - s) =
        (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s)) := by
      rw [ofReal_cpow_eq_cexp hpos (-s), sub_mul, one_mul, Complex.exp_sub,
        ← Complex.ofReal_exp, Real.exp_log hpos]
      push_cast
      have hne : ((8 * (M : ℝ) + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hexp0 : Complex.exp (s * (Real.log (8 * (M : ℝ) + t) : ℂ)) *
          Complex.exp (-(s * (Real.log (8 * (M : ℝ) + t) : ℂ))) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      field_simp [hne, h1s]
      push_cast at hne
      rw [div_self hne, hexp0]
    rwa [hval] at h2
  have hint : IntervalIntegrable (fun t : ℝ => (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s)))
      volume (0 : ℝ) (r : ℝ) := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le hr0] at ht
    have hpos : 0 < 8 * (M : ℝ) + t := by linarith [ht.1]
    have hev : (fun x : ℝ => (((8 * (M : ℝ) + x : ℝ) : ℂ) ^ (-s))) =ᶠ[nhds t]
        (fun x : ℝ => Complex.exp (-s * (Real.log (8 * (M : ℝ) + x) : ℂ))) := by
      have hopen : IsOpen {x : ℝ | 0 < 8 * (M : ℝ) + x} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hpos] with x hx
      exact ofReal_cpow_eq_cexp hx (-s)
    refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ hev.symm)
    have hc : ContinuousAt (fun x : ℝ => Real.log (8 * (M : ℝ) + x)) t :=
      (Real.continuousAt_log hpos.ne').comp (by fun_prop)
    exact (Complex.continuous_exp.continuousAt).comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hc))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  push_cast; simp only [add_zero]
  field_simp [h1s, hs1']; ring

lemma poleFree_differentiable (r M : ℕ) (hM : 0 < M) : Differentiable ℂ (poleFree r M) := by
  intro s0
  unfold poleFree
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hball : Metric.ball s0 1 ∈ nhds s0 := Metric.ball_mem_nhds s0 zero_lt_one
  have hint_eq : ∀ s : ℂ, ∫ t in (0 : ℝ)..(r : ℝ), (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s)) =
      ∫ t in Set.Ioc (0 : ℝ) (r : ℝ), (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s)) := fun s =>
    intervalIntegral.integral_of_le hr0
  simp_rw [hint_eq]
  have hC : ∃ C : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) (r : ℝ), ∀ s ∈ Metric.ball s0 1,
      ‖-(Real.log (8 * (M : ℝ) + t) : ℂ) * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s))‖ ≤ C := by
    refine ⟨|Real.log (8 * (M : ℝ) + (r : ℝ))| * ((8 * (M : ℝ) + (r : ℝ)) ^ (|s0.re| + 1) + 1), ?_⟩
    intro t ht s hs
    have hpos : 0 < 8 * (M : ℝ) + t := by linarith [ht.1]
    have hge1 : 1 ≤ 8 * (M : ℝ) + t := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith [ht.1]
    have hleR : 8 * (M : ℝ) + t ≤ 8 * (M : ℝ) + (r : ℝ) := by linarith [ht.2]
    have hlog_le : |Real.log (8 * (M : ℝ) + t)| ≤ |Real.log (8 * (M : ℝ) + (r : ℝ))| := by
      rw [abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonneg (Real.log_nonneg (le_trans hge1 hleR))]
      exact Real.log_le_log hpos hleR
    have hsre : -s.re ≤ |s0.re| + 1 := by
      have hd : ‖s - s0‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
      have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s0)
      rw [abs_le] at hre
      have := neg_abs_le s0.re
      linarith
    have hpow_le : (8 * (M : ℝ) + t) ^ (-s.re) ≤ (8 * (M : ℝ) + (r : ℝ)) ^ (|s0.re| + 1) + 1 := by
      calc (8 * (M : ℝ) + t) ^ (-s.re)
          ≤ (8 * (M : ℝ) + t) ^ (|s0.re| + 1) := Real.rpow_le_rpow_of_exponent_le hge1 hsre
        _ ≤ (8 * (M : ℝ) + (r : ℝ)) ^ (|s0.re| + 1) :=
            Real.rpow_le_rpow hpos.le hleR (by positivity)
        _ ≤ (8 * (M : ℝ) + (r : ℝ)) ^ (|s0.re| + 1) + 1 := by linarith
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow hpos]
    simp only [neg_re]
    exact mul_le_mul hlog_le hpow_le (Real.rpow_nonneg hpos.le _) (abs_nonneg _)
  obtain ⟨C, hC⟩ := hC
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun t : ℝ => (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s)))
      (volume.restrict (Set.Ioc (0 : ℝ) (r : ℝ))) := fun s =>
    ((show Measurable fun t : ℝ => ((8 * (M : ℝ) + t : ℝ) : ℂ) by fun_prop).pow_const (-s)).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun t : ℝ =>
      -(Real.log (8 * (M : ℝ) + t) : ℂ) * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s0)))
      (volume.restrict (Set.Ioc (0 : ℝ) (r : ℝ))) := by
    have hm1 : Measurable fun t : ℝ => -(Real.log (8 * (M : ℝ) + t) : ℂ) := by fun_prop
    exact (hm1.aestronglyMeasurable).mul (hmeas s0)
  have hF0 : IntegrableOn (fun t : ℝ => (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s0)))
      (Set.Ioc (0 : ℝ) (r : ℝ)) volume := by
    refine (integrableOn_const (C := (8 * (M : ℝ) + (r : ℝ)) ^ (|s0.re| + 1) + 1) (hs := measure_Ioc_lt_top.ne)).mono'
      (hmeas s0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hge1 : 1 ≤ 8 * (M : ℝ) + t := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith [ht.1]
    have hpos : 0 < 8 * (M : ℝ) + t := by linarith
    have hleR : 8 * (M : ℝ) + t ≤ 8 * (M : ℝ) + (r : ℝ) := by linarith [ht.2]
    rw [norm_ofReal_cpow hpos]; simp only [neg_re]
    calc (8 * (M : ℝ) + t) ^ (-s0.re)
        ≤ (8 * (M : ℝ) + t) ^ (|s0.re| + 1) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [neg_abs_le s0.re])
      _ ≤ (8 * (M : ℝ) + (r : ℝ)) ^ (|s0.re| + 1) + 1 := by
          have := Real.rpow_le_rpow hpos.le hleR (by positivity : (0 : ℝ) ≤ |s0.re| + 1); linarith
  have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s0 1)
    hball (Filter.Eventually.of_forall hmeas) hF0 hmeas'
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; intro s hs; exact hC t ht s hs)
    (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro s _
      have hpos : 0 < 8 * (M : ℝ) + t := by linarith [ht.1]
      have h1 : HasDerivAt (fun z : ℂ => -z * (Real.log (8 * (M : ℝ) + t) : ℂ))
          (-(Real.log (8 * (M : ℝ) + t) : ℂ)) s := by
        simpa using ((hasDerivAt_id s).neg).mul_const (Real.log (8 * (M : ℝ) + t) : ℂ)
      have h2 := h1.cexp
      have heq : (fun z : ℂ => Complex.exp (-z * (Real.log (8 * (M : ℝ) + t) : ℂ))) =
          (fun z : ℂ => (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-z))) := by
        ext z; exact (ofReal_cpow_eq_cexp hpos (-z)).symm
      rw [heq] at h2
      have hval : Complex.exp (-s * (Real.log (8 * (M : ℝ) + t) : ℂ)) * -(Real.log (8 * (M : ℝ) + t) : ℂ) =
          -(Real.log (8 * (M : ℝ) + t) : ℂ) * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s)) := by
        rw [← ofReal_cpow_eq_cexp hpos]; ring
      rwa [hval] at h2)).2
  exact (hhd.const_mul (-(1 / 8 : ℂ))).differentiableAt

-- ## 5. The four L-functions `L_func k`, `g0_func`, holomorphy, and `LSeries` bridge

noncomputable def H_em4_reg (r M : ℕ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range M, (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
  poleFree r M s +
  (1 / 2 : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-s)) +
  ((8 : ℂ) * s / 12) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1)) -
  ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 3)) +
  H_em4_rem r M s

lemma H_em4_reg_eq (r M : ℕ) (hM : 0 < M) {s : ℂ} (hs1 : s ≠ 1) :
    H_em4_reg r M s = H_em4 r M s - (((8 * M : ℕ) : ℂ) ^ (1 - s)) / (8 * (s - 1)) := by
  unfold H_em4_reg H_em4 H_em4_main
  rw [poleFree_eq r M hM hs1]; ring

lemma H_em4_reg_differentiableAt (r M : ℕ) (hr : 0 < r) (hM : 0 < M) {s : ℂ} (hs : -3 < s.re) :
    DifferentiableAt ℂ (H_em4_reg r M) s := by
  unfold H_em4_reg H_em4_rem
  have hsum : DifferentiableAt ℂ (fun z : ℂ => ∑ k ∈ Finset.range M, (((8 * k + r : ℕ) : ℂ) ^ (-z))) s := by
    refine DifferentiableAt.fun_sum fun k _ => ?_
    have h := hasDerivAt_const_cpow_neg (8 * k + r) (by omega) 0 s
    simpa only [add_zero] using h.differentiableAt
  have hp0 : DifferentiableAt ℂ (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z))) s := by
    simpa only [add_zero] using (hasDerivAt_const_cpow_neg (8 * M + r) (by omega) 0 s).differentiableAt
  have hp1 : DifferentiableAt ℂ (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 1))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * M + r) (by omega) (-1) s
    have heq : (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z + -1))) =
        (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 1))) := by ext z; congr 1
    rw [heq] at h; exact h.differentiableAt
  have hp3 : DifferentiableAt ℂ (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 3))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * M + r) (by omega) (-3) s
    have heq : (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z + -3))) =
        (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 3))) := by ext z; congr 1
    rw [heq] at h; exact h.differentiableAt
  have hrem_int : DifferentiableAt ℂ (fun z : ℂ =>
      ∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-z - 4))) s := by
    have h := hasDerivAt_B4_logpow_integral r M 0 hr hs
    simpa only [pow_zero, mul_one] using h.differentiableAt
  have hpf := poleFree_differentiable r M hM s
  have hpoly1 : DifferentiableAt ℂ (fun z : ℂ => (8 : ℂ) * z / 12) s := by fun_prop
  have hpoly3 : DifferentiableAt ℂ (fun z : ℂ => (512 : ℂ) * z * (z + 1) * (z + 2) / 720) s := by fun_prop
  have hpoly4 : DifferentiableAt ℂ (fun z : ℂ => -((4096 : ℂ) * z * (z + 1) * (z + 2) * (z + 3) / 24)) s := by fun_prop
  exact ((((hsum.add hpf).add (hp0.const_mul _)).add (hpoly1.mul hp1)).sub (hpoly3.mul hp3)).add
    (hpoly4.mul hrem_int)

noncomputable def L_func (k : Fin 4) (s : ℂ) : ℂ :=
  if k = 0 then
    H_em4 1 24 s + H_em4 3 24 s + H_em4 5 24 s + H_em4 7 24 s
  else
    (chiVal k 1 : ℂ) * H_em4_reg 1 24 s + (chiVal k 3 : ℂ) * H_em4_reg 3 24 s +
    (chiVal k 5 : ℂ) * H_em4_reg 5 24 s + (chiVal k 7 : ℂ) * H_em4_reg 7 24 s

noncomputable def g0_func (s : ℂ) : ℂ :=
  (((((8 * 24 : ℕ) : ℂ) ^ (1 - s)) / (2 : ℂ)) +
    (s - 1) * (H_em4_reg 1 24 s + H_em4_reg 3 24 s + H_em4_reg 5 24 s + H_em4_reg 7 24 s)) / (s + 1)

lemma L_func_eq_H_em4 (k : Fin 4) {s : ℂ} (hs1 : s ≠ 1) :
    L_func k s =
      (chiVal k 1 : ℂ) * H_em4 1 24 s + (chiVal k 3 : ℂ) * H_em4 3 24 s +
      (chiVal k 5 : ℂ) * H_em4 5 24 s + (chiVal k 7 : ℂ) * H_em4 7 24 s := by
  unfold L_func
  by_cases hk : k = 0
  · subst hk; simp [chiVal]
  · rw [if_neg hk, H_em4_reg_eq 1 24 (by omega) hs1, H_em4_reg_eq 3 24 (by omega) hs1,
      H_em4_reg_eq 5 24 (by omega) hs1, H_em4_reg_eq 7 24 (by omega) hs1]
    have hsum0 : (chiVal k 1 : ℂ) + (chiVal k 3 : ℂ) + (chiVal k 5 : ℂ) + (chiVal k 7 : ℂ) = 0 := by
      exact_mod_cast chiVal_sum_odd_eq_zero hk
    linear_combination -((((8 * 24 : ℕ) : ℂ) ^ (1 - s)) / (8 * (s - 1))) * hsum0

lemma g0_func_eq {s : ℂ} (hs1 : s ≠ 1) (hsm1 : s ≠ -1) :
    g0_func s = ((s - 1) / (s + 1)) * L_func 0 s := by
  unfold g0_func L_func
  simp only [ite_true]
  rw [H_em4_reg_eq 1 24 (by omega) hs1, H_em4_reg_eq 3 24 (by omega) hs1,
      H_em4_reg_eq 5 24 (by omega) hs1, H_em4_reg_eq 7 24 (by omega) hs1]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsp1 : s + 1 ≠ 0 := by intro h; apply hsm1; linear_combination h
  field_simp [hs1', hsp1]; ring

lemma L_func_differentiableAt {k : Fin 4} (hk : k ≠ 0) {s : ℂ} (hs : -3 < s.re) :
    DifferentiableAt ℂ (L_func k) s := by
  have heq : L_func k = fun z =>
      (chiVal k 1 : ℂ) * H_em4_reg 1 24 z + (chiVal k 3 : ℂ) * H_em4_reg 3 24 z +
      (chiVal k 5 : ℂ) * H_em4_reg 5 24 z + (chiVal k 7 : ℂ) * H_em4_reg 7 24 z := by
    ext z; unfold L_func; rw [if_neg hk]
  rw [heq]
  have h1 := (H_em4_reg_differentiableAt 1 24 (by omega) (by omega) hs).const_mul (chiVal k 1 : ℂ)
  have h3 := (H_em4_reg_differentiableAt 3 24 (by omega) (by omega) hs).const_mul (chiVal k 3 : ℂ)
  have h5 := (H_em4_reg_differentiableAt 5 24 (by omega) (by omega) hs).const_mul (chiVal k 5 : ℂ)
  have h7 := (H_em4_reg_differentiableAt 7 24 (by omega) (by omega) hs).const_mul (chiVal k 7 : ℂ)
  exact ((h1.add h3).add h5).add h7

lemma g0_func_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ g0_func s := by
  unfold g0_func
  have hsp1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (((8 * 24 : ℕ) : ℂ) ^ (1 - z))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * 24) (by omega) 1 s
    have heq : (fun z : ℂ => (((8 * 24 : ℕ) : ℂ) ^ (-z + 1))) =
        (fun z : ℂ => (((8 * 24 : ℕ) : ℂ) ^ (1 - z))) := by ext z; congr 1; ring
    rw [heq] at h; exact h.differentiableAt
  have hsum : DifferentiableAt ℂ (fun z : ℂ =>
      H_em4_reg 1 24 z + H_em4_reg 3 24 z + H_em4_reg 5 24 z + H_em4_reg 7 24 z) s :=
    (((H_em4_reg_differentiableAt 1 24 (by omega) (by omega) (by linarith)).add
      (H_em4_reg_differentiableAt 3 24 (by omega) (by omega) (by linarith))).add
      (H_em4_reg_differentiableAt 5 24 (by omega) (by omega) (by linarith))).add
      (H_em4_reg_differentiableAt 7 24 (by omega) (by omega) (by linarith))
  have hnum : DifferentiableAt ℂ (fun z : ℂ =>
      (((8 * 24 : ℕ) : ℂ) ^ (1 - z)) / 2 +
      (z - 1) * (H_em4_reg 1 24 z + H_em4_reg 3 24 z + H_em4_reg 5 24 z + H_em4_reg 7 24 z)) s :=
    (hpow.div_const 2).add (((differentiableAt_id.sub (differentiableAt_const 1))).mul hsum)
  exact hnum.div (differentiableAt_id.add (differentiableAt_const 1)) hsp1

lemma L_func0_differentiableAt {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (L_func 0) s := by
  have hev : L_func 0 =ᶠ[nhds s] fun z : ℂ => ((z + 1) / (z - 1)) * g0_func z := by
    have hopen : IsOpen {z : ℂ | z ≠ 1 ∧ z ≠ -1} :=
      (isOpen_ne (x := (1 : ℂ))).inter (isOpen_ne (x := (-1 : ℂ)))
    have hmem : s ∈ {z : ℂ | z ≠ 1 ∧ z ≠ -1} := ⟨hs1, by
      intro h; rw [h] at hs; simp at hs; linarith⟩
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [g0_func_eq hz.1 hz.2]
    have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.1
    have h2 : z + 1 ≠ 0 := by intro h; apply hz.2; linear_combination h
    field_simp [h1, h2]
  have hd : DifferentiableAt ℂ (fun z : ℂ => ((z + 1) / (z - 1)) * g0_func z) s :=
    (((differentiableAt_id.add (differentiableAt_const (1 : ℂ))).div
      (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))) (sub_ne_zero.mpr hs1))).mul
      (g0_func_differentiableAt hs)
  exact hd.congr_of_eventuallyEq hev

lemma LSeriesSummable_chiVal (k : Fin 4) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (chiVal k n : ℂ)) s := by
  have h1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  refine Summable.of_norm_bounded h1.norm fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_one]
    exact div_le_div_of_nonneg_right (chiVal_norm_le_one k n) (norm_nonneg _)

lemma L_func_eq_LSeries (k : Fin 4) {s : ℂ} (hs : 1 < s.re) :
    L_func k s = LSeries (fun n => (chiVal k n : ℂ)) s := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  rw [L_func_eq_H_em4 k hs1, H_em4_eq_tsum 1 24 (by omega) hs, H_em4_eq_tsum 3 24 (by omega) hs,
    H_em4_eq_tsum 5 24 (by omega) hs, H_em4_eq_tsum 7 24 (by omega) hs]
  have hsumm : LSeriesSummable (fun n => (chiVal k n : ℂ)) s := LSeriesSummable_chiVal k hs
  have ht_L : Filter.Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (8 * K), LSeries.term (fun n => (chiVal k n : ℂ)) s n)
      Filter.atTop (nhds (LSeries (fun n => (chiVal k n : ℂ)) s)) := by
    have h1 := hsumm.hasSum.tendsto_sum_nat
    exact h1.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hsum_r : ∀ r : ℕ, 0 < r → Summable (fun m : ℕ => (((8 * m + r : ℕ) : ℂ) ^ (-s))) := by
    intro r hr
    have hcmp : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ (-s.re))) := by
      have := Real.summable_nat_rpow_inv.mpr hs
      rw [← summable_nat_add_iff 1] at this
      exact this.congr fun m => by push_cast; rw [Real.rpow_neg (by positivity)]
    refine Summable.of_norm_bounded hcmp fun m => ?_
    have hpos : (0 : ℝ) < (8 * m + r : ℕ) := by exact_mod_cast (show 0 < 8 * m + r by omega)
    have hcast : (((8 * m + r : ℕ) : ℂ) ^ (-s)) = (((((8 * m + r : ℕ) : ℝ) : ℂ)) ^ (-s)) := by push_cast; rfl
    rw [hcast, norm_ofReal_cpow hpos]; simp only [neg_re]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast (show m + 1 ≤ 8 * m + r by omega)) (by linarith)
  have ht_R : Filter.Tendsto (fun K : ℕ =>
      (chiVal k 1 : ℂ) * (∑ m ∈ Finset.range K, (((8 * m + 1 : ℕ) : ℂ) ^ (-s))) +
      (chiVal k 3 : ℂ) * (∑ m ∈ Finset.range K, (((8 * m + 3 : ℕ) : ℂ) ^ (-s))) +
      (chiVal k 5 : ℂ) * (∑ m ∈ Finset.range K, (((8 * m + 5 : ℕ) : ℂ) ^ (-s))) +
      (chiVal k 7 : ℂ) * (∑ m ∈ Finset.range K, (((8 * m + 7 : ℕ) : ℂ) ^ (-s))))
      Filter.atTop (nhds (
      (chiVal k 1 : ℂ) * (∑' m : ℕ, (((8 * m + 1 : ℕ) : ℂ) ^ (-s))) +
      (chiVal k 3 : ℂ) * (∑' m : ℕ, (((8 * m + 3 : ℕ) : ℂ) ^ (-s))) +
      (chiVal k 5 : ℂ) * (∑' m : ℕ, (((8 * m + 5 : ℕ) : ℂ) ^ (-s))) +
      (chiVal k 7 : ℂ) * (∑' m : ℕ, (((8 * m + 7 : ℕ) : ℂ) ^ (-s))))) :=
    ((((hsum_r 1 (by omega)).hasSum.tendsto_sum_nat.const_mul _).add
      ((hsum_r 3 (by omega)).hasSum.tendsto_sum_nat.const_mul _)).add
      ((hsum_r 5 (by omega)).hasSum.tendsto_sum_nat.const_mul _)).add
      ((hsum_r 7 (by omega)).hasSum.tendsto_sum_nat.const_mul _)
  have heq_K : ∀ K : ℕ,
      (∑ n ∈ Finset.range (8 * K), LSeries.term (fun n => (chiVal k n : ℂ)) s n) =
      (chiVal k 1 : ℂ) * (∑ m ∈ Finset.range K, (((8 * m + 1 : ℕ) : ℂ) ^ (-s))) +
      (chiVal k 3 : ℂ) * (∑ m ∈ Finset.range K, (((8 * m + 3 : ℕ) : ℂ) ^ (-s))) +
      (chiVal k 5 : ℂ) * (∑ m ∈ Finset.range K, (((8 * m + 5 : ℕ) : ℂ) ^ (-s))) +
      (chiVal k 7 : ℂ) * (∑ m ∈ Finset.range K, (((8 * m + 7 : ℕ) : ℂ) ^ (-s))) := by
    intro K
    induction K with
    | zero => simp
    | succ m ih =>
      rw [show 8 * (m + 1) = 8 * m + 8 by omega]
      simp only [Finset.sum_range_succ, ih]
      have hterm : ∀ r : ℕ, r < 8 →
          LSeries.term (fun n => (chiVal k n : ℂ)) s (8 * m + r) =
            if r % 2 = 0 then 0 else (chiVal k r : ℂ) * (((8 * m + r : ℕ) : ℂ) ^ (-s)) := by
        intro r hr
        by_cases h0 : 8 * m + r = 0
        · have hr0 : r = 0 := by omega
          have hm0 : m = 0 := by omega
          subst hr0; subst hm0; simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero h0, chiVal_mod8, show (8 * m + r) % 8 = r by omega]
          by_cases he : r % 2 = 0
          · have hc0 : chiVal k r = 0 := by unfold chiVal; simp [he]
            simp [he, hc0]
          · rw [if_neg he, div_eq_mul_inv, Complex.cpow_neg]
      have h0 : LSeries.term (fun n => (chiVal k n : ℂ)) s (8 * m) = 0 := by
        simpa using hterm 0 (by omega)
      simp only [h0, hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
        hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega)]
      norm_num; ring
  have ht_L' : Filter.Tendsto (fun K : ℕ =>
      (chiVal k 1 : ℂ) * (∑ m ∈ Finset.range K, (((8 * m + 1 : ℕ) : ℂ) ^ (-s))) +
      (chiVal k 3 : ℂ) * (∑ m ∈ Finset.range K, (((8 * m + 3 : ℕ) : ℂ) ^ (-s))) +
      (chiVal k 5 : ℂ) * (∑ m ∈ Finset.range K, (((8 * m + 5 : ℕ) : ℂ) ^ (-s))) +
      (chiVal k 7 : ℂ) * (∑ m ∈ Finset.range K, (((8 * m + 7 : ℕ) : ℂ) ^ (-s))))
      Filter.atTop (nhds (LSeries (fun n => (chiVal k n : ℂ)) s)) :=
    ht_L.congr heq_K
  exact tendsto_nhds_unique ht_R ht_L'

lemma neg_deriv_L_func_div_eq_LSeries (k : Fin 4) {s : ℂ} (hs : 1 < s.re) :
    -deriv (L_func k) s / L_func k s =
      LSeries (fun n => (chiVal k n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have hev : L_func k =ᶠ[nhds s] LSeries (fun n => (chiVal k n : ℂ)) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact L_func_eq_LSeries k hz
  rw [hev.deriv_eq, L_func_eq_LSeries k hs]
  have habs_chi : LSeries.abscissaOfAbsConv (fun n => (chiVal k n : ℂ)) < (s.re : EReal) := by
    have hle : LSeries.abscissaOfAbsConv (fun n => (chiVal k n : ℂ)) ≤ 1 :=
      LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun σ hσ =>
        LSeriesSummable_chiVal k (by simpa using hσ)
    exact lt_of_le_of_lt hle (by exact_mod_cast hs)
  have habs_vm : LSeries.abscissaOfAbsConv
      (fun n => (chiVal k n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) < (s.re : EReal) := by
    have hle : LSeries.abscissaOfAbsConv
        (fun n => (chiVal k n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) ≤ 1 := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun σ hσ => ?_
      have hvm := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
      refine Summable.of_norm_bounded hvm.norm fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul]
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
        simpa using mul_le_mul_of_nonneg_right (chiVal_norm_le_one k n)
          (norm_nonneg (ArithmeticFunction.vonMangoldt n : ℂ))
    exact lt_of_le_of_lt hle (by exact_mod_cast hs)
  have hconv := LSeries_convolution habs_vm habs_chi
  have hconv_eq : LSeries.convolution
      (fun n => (chiVal k n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ))
      (fun n => (chiVal k n : ℂ)) =
      LSeries.logMul (fun n => (chiVal k n : ℂ)) := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.convolution, LSeries.logMul]
    · simp only [LSeries.convolution_def, LSeries.logMul]
      have h1 : ∑ p ∈ Nat.divisorsAntidiagonal n,
          ((chiVal k p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.1 : ℂ)) * (chiVal k p.2 : ℂ) =
          (chiVal k n : ℂ) * ∑ p ∈ Nat.divisorsAntidiagonal n, (ArithmeticFunction.vonMangoldt p.1 : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hchi : (chiVal k p.1 : ℂ) * (chiVal k p.2 : ℂ) = (chiVal k n : ℂ) := by
          rw [← hmul, chiVal_mul]; push_cast; rfl
        rw [← hchi]; ring
      rw [h1]
      have hsum_d : ∑ p ∈ Nat.divisorsAntidiagonal n, (ArithmeticFunction.vonMangoldt p.1 : ℂ) =
          (Real.log (n : ℝ) : ℂ) := by
        have hreal : ∑ p ∈ Nat.divisorsAntidiagonal n, ArithmeticFunction.vonMangoldt p.1 = Real.log (n : ℝ) := by
          rw [← ArithmeticFunction.vonMangoldt_sum (n := n)]
          refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro p hp; exact Nat.mem_divisors.mpr ⟨⟨p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩, hn⟩
          · intro p1 hp1 p2 hp2 hEq
            have h1 := (Nat.mem_divisorsAntidiagonal.mp hp1).1
            have h2 := (Nat.mem_divisorsAntidiagonal.mp hp2).1
            have hp1_pos : 0 < p1.1 := Nat.pos_of_ne_zero fun h0 => hn (by rw [← h1, h0, zero_mul])
            ext
            · exact hEq
            · exact Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [h1, ← h2, hEq])
          · intro d hd
            obtain ⟨⟨q, hq⟩, _⟩ := Nat.mem_divisors.mp hd
            exact ⟨(d, q), Nat.mem_divisorsAntidiagonal.mpr ⟨hq.symm, hn⟩, rfl⟩
          · intro _ _; rfl
        rw [← hreal, Complex.ofReal_sum]
      rw [hsum_d, Complex.ofReal_log (Nat.cast_nonneg n)]; simp [mul_comm]
  rw [hconv_eq] at hconv
  have hderiv := LSeries_deriv habs_chi
  have hne : LSeries (fun n => (chiVal k n : ℂ)) s ≠ 0 := by
    have heq : (fun n : ℕ => (chiVal k n : ℂ)) = fun n : ℕ => dirChar k (n : ZMod 8) := by
      ext n; exact (dirChar_apply_nat k n).symm
    rw [heq]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re (dirChar k) hs
  rw [hderiv, neg_neg, hconv, mul_div_cancel_right₀ _ hne]

lemma ofReal_cpow_conj {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x : ℂ) ^ (starRingEnd ℂ w)) = starRingEnd ℂ (((x : ℂ) ^ w)) := by
  rw [ofReal_cpow_eq_cexp hx, ofReal_cpow_eq_cexp hx, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal]

lemma H_em4_conj (r M : ℕ) (hr : 0 < r) (s : ℂ) :
    H_em4 r M (starRingEnd ℂ s) = starRingEnd ℂ (H_em4 r M s) := by
  have hnat_cpow : ∀ (n : ℕ) (w : ℂ), 0 < n →
      ((n : ℂ) ^ (starRingEnd ℂ w)) = starRingEnd ℂ ((n : ℂ) ^ w) := by
    intro n w hn
    have h := ofReal_cpow_conj (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn) w
    simpa only [Complex.ofReal_natCast] using h
  unfold H_em4 H_em4_main H_em4_rem
  have hconj_int : ∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-(starRingEnd ℂ s) - 4)) =
      starRingEnd ℂ (∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) := by
    change _ = Complex.conjCLE (∫ u in Set.Ioi (M : ℝ),
      (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)))
    rw [← Complex.conjCLE.integral_comp_comm]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have huM : (M : ℝ) < u := hu
    have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hpos : 0 < 8 * u + (r : ℝ) := by linarith
    change _ = starRingEnd ℂ ((B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)))
    rw [map_mul, Complex.conj_ofReal, ← ofReal_cpow_conj hpos]
    congr 2; simp only [map_sub, map_neg, map_ofNat]
  rw [hconj_int]
  simp only [map_add, map_sub, map_mul, map_div₀, map_neg, map_sum, map_ofNat, map_one]
  have hsum : ∑ k ∈ Finset.range M, (((8 * k + r : ℕ) : ℂ) ^ (-(starRingEnd ℂ s))) =
      ∑ k ∈ Finset.range M, starRingEnd ℂ (((8 * k + r : ℕ) : ℂ) ^ (-s)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simpa only [map_neg] using hnat_cpow (8 * k + r) (-s) (by omega)
  rw [hsum]
  have hp1 := hnat_cpow (8 * M + r) (1 - s) (by omega)
  have hp0 := hnat_cpow (8 * M + r) (-s) (by omega)
  have hpm1 := hnat_cpow (8 * M + r) (-s - 1) (by omega)
  have hpm3 := hnat_cpow (8 * M + r) (-s - 3) (by omega)
  simp only [map_sub, map_neg, map_one, map_ofNat] at hp1 hp0 hpm1 hpm3
  rw [hp1, hp0, hpm1, hpm3]

lemma L_func_conj (k : Fin 4) {s : ℂ} (hs1 : s ≠ 1) :
    L_func k (starRingEnd ℂ s) = starRingEnd ℂ (L_func k s) := by
  have hs1' : starRingEnd ℂ s ≠ 1 := by
    intro h; apply hs1
    have := congrArg (starRingEnd ℂ) h; simpa using this
  rw [L_func_eq_H_em4 k hs1', L_func_eq_H_em4 k hs1,
    H_em4_conj 1 24 (by omega), H_em4_conj 3 24 (by omega),
    H_em4_conj 5 24 (by omega), H_em4_conj 7 24 (by omega)]
  simp only [map_add, map_mul, map_intCast]

lemma g0_func_conj {s : ℂ} (hs1 : s ≠ 1) (hsm1 : s ≠ -1) :
    g0_func (starRingEnd ℂ s) = starRingEnd ℂ (g0_func s) := by
  have hs1' : starRingEnd ℂ s ≠ 1 := by
    intro h; apply hs1; have := congrArg (starRingEnd ℂ) h; simpa using this
  have hsm1' : starRingEnd ℂ s ≠ -1 := by
    intro h; apply hsm1; have := congrArg (starRingEnd ℂ) h; simpa using this
  rw [g0_func_eq hs1' hsm1', g0_func_eq hs1 hsm1, L_func_conj 0 hs1]
  simp only [map_mul, map_div₀, map_sub, map_add, map_one]

lemma deriv_L_func_conj (k : Fin 4) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    deriv (L_func k) (starRingEnd ℂ s) = starRingEnd ℂ (deriv (L_func k) s) := by
  have hd : DifferentiableAt ℂ (L_func k) s := by
    by_cases hk : k = 0
    · subst hk; exact L_func0_differentiableAt hs hs1
    · exact L_func_differentiableAt hk (by linarith)
  have h1 : HasDerivAt (L_func k) (deriv (L_func k) s) s := hd.hasDerivAt
  -- Compose with conj twice: f(conj z) = conj(f(z)) on {z ≠ 1}
  have hopen : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne (x := (1 : ℂ))
  have hs1' : starRingEnd ℂ s ≠ 1 := by
    intro h; apply hs1; have := congrArg (starRingEnd ℂ) h; simpa using this
  have hlim : Filter.Tendsto (fun h : ℂ => (L_func k (starRingEnd ℂ s + h) - L_func k (starRingEnd ℂ s)) / h)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (starRingEnd ℂ (deriv (L_func k) s))) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp h1)
    have hconj_t : Filter.Tendsto (fun h : ℂ => starRingEnd ℂ h) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (Complex.continuous_conj.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh ⊢
        intro hc; apply hh; have := congrArg (starRingEnd ℂ) hc; simpa using this
    have hcomp := (Complex.continuous_conj.continuousAt.tendsto.comp (h0.comp hconj_t))
    refine hcomp.congr' ?_
    have hnhds : {h : ℂ | starRingEnd ℂ s + h ≠ 1} ∈ nhds (0 : ℂ) :=
      (isOpen_ne (x := (1 : ℂ)).preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hs1')
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with h hh hne
    have hh' : s + starRingEnd ℂ h ≠ 1 := by
      intro heq; apply hh; have := congrArg (starRingEnd ℂ) heq; simpa using this
    dsimp [Function.comp_def]
    rw [show starRingEnd ℂ s + h = starRingEnd ℂ (s + starRingEnd ℂ h) by simp,
      L_func_conj k hh', L_func_conj k hs1]
    simp [div_eq_inv_mul]
  exact (hasDerivAt_iff_tendsto_slope_zero.mpr (by
    simpa [smul_eq_mul, div_eq_inv_mul] using hlim)).deriv

end B5Step4B


-- ## Step 4d Part 1: Analytic continuation M-invariance, 1st/2nd derivatives, M2 bounds, right edge, and linear Taylor

namespace B5Step4D1

open Complex MeasureTheory Filter B5Step4B

private lemma norm_add3_le (a b c : ℂ) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  le_trans (norm_add_le (a + b) c) (add_le_add (norm_add_le a b) le_rfl)

private lemma norm_add4_le (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  le_trans (norm_add_le (a + b + c) d) (add_le_add (norm_add3_le a b c) le_rfl)

private lemma setIntegral_Ioi_shift (f : ℝ → ℝ) (M : ℝ) :
    ∫ u in Set.Ioi M, f u = ∫ u in Set.Ioi (0 : ℝ), f (u + M) := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_right_eq_self _ M]
  congr 1; ext u
  by_cases h : (0 : ℝ) < u
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith)), Set.indicator_of_mem (Set.mem_Ioi.mpr h)]
  · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp (by linarith)), Set.indicator_of_notMem (mt Set.mem_Ioi.mp h)]

private lemma mul30_div8_eq (a b : ℝ) : (1 / 30 : ℝ) * (a / (8 * b)) = (1 / 240 : ℝ) * (a / b) := by
  rw [div_mul_eq_div_div]; ring

-- ### 1. Independence of `H_em4`, `L_func`, `g0_func` from cutoff `M`

lemma H_em4_eq_of_le (r M1 M2 : ℕ) (hr : 0 < r) (hM : M1 ≤ M2) {s : ℂ} (hs : -3 < s.re) (hs1 : s ≠ 1) :
    H_em4 r M1 s = H_em4 r M2 s := by
  unfold H_em4 H_em4_main H_em4_rem
  have hsum : (∑ k ∈ Finset.range M2, (((8 * k + r : ℕ) : ℂ) ^ (-s))) =
      (∑ k ∈ Finset.range M1, (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      (∑ k ∈ Finset.Ico M1 M2, (((8 * k + r : ℕ) : ℂ) ^ (-s))) :=
    (Finset.sum_range_add_sum_Ico _ hM).symm
  have hint_full : IntegrableOn (fun u : ℝ => (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)))
      (Set.Ioi (M1 : ℝ)) volume := integrableOn_B4_cpow_Ioi r M1 hr hs
  have hint_split : ∫ u in Set.Ioi (M1 : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) =
      (∫ u in Set.Ioc (M1 : ℝ) (M2 : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) +
      (∫ u in Set.Ioi (M2 : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) := by
    have hunion : Set.Ioi (M1 : ℝ) = Set.Ioc (M1 : ℝ) (M2 : ℝ) ∪ Set.Ioi (M2 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by exact_mod_cast hM)).symm
    have hdisj : Disjoint (Set.Ioc (M1 : ℝ) (M2 : ℝ)) (Set.Ioi (M2 : ℝ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1.2 hx2
    have h1 : IntegrableOn (fun u : ℝ => (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)))
        (Set.Ioc (M1 : ℝ) (M2 : ℝ)) volume :=
      hint_full.mono_set (Set.Ioc_subset_Ioi_self)
    have h2 : IntegrableOn (fun u : ℝ => (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)))
        (Set.Ioi (M2 : ℝ)) volume := integrableOn_B4_cpow_Ioi r M2 hr hs
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi h1 h2]
  rw [hsum, em4_sum_Ico r hr M1 M2 hM hs1, hint_split]
  ring

lemma L_func_eq_reg_M {k : Fin 4} (hk : k ≠ 0) (M : ℕ) (hM1 : 0 < M) (hM2 : M ≤ 24)
    {s : ℂ} (hs : -3 < s.re) (hs1 : s ≠ 1) :
    L_func k s =
      (chiVal k 1 : ℂ) * H_em4_reg 1 M s + (chiVal k 3 : ℂ) * H_em4_reg 3 M s +
      (chiVal k 5 : ℂ) * H_em4_reg 5 M s + (chiVal k 7 : ℂ) * H_em4_reg 7 M s := by
  rw [L_func_eq_H_em4 k hs1,
    ← H_em4_eq_of_le 1 M 24 (by omega) hM2 hs hs1,
    ← H_em4_eq_of_le 3 M 24 (by omega) hM2 hs hs1,
    ← H_em4_eq_of_le 5 M 24 (by omega) hM2 hs hs1,
    ← H_em4_eq_of_le 7 M 24 (by omega) hM2 hs hs1,
    H_em4_reg_eq 1 M hM1 hs1, H_em4_reg_eq 3 M hM1 hs1,
    H_em4_reg_eq 5 M hM1 hs1, H_em4_reg_eq 7 M hM1 hs1]
  have hsum0 : (chiVal k 1 : ℂ) + (chiVal k 3 : ℂ) + (chiVal k 5 : ℂ) + (chiVal k 7 : ℂ) = 0 := by
    exact_mod_cast chiVal_sum_odd_eq_zero hk
  linear_combination ((((8 * M : ℕ) : ℂ) ^ (1 - s)) / (8 * (s - 1))) * hsum0

lemma g0_func_eq_reg_M (M : ℕ) (hM1 : 0 < M) (hM2 : M ≤ 24)
    {s : ℂ} (hs : -3 < s.re) (hs1 : s ≠ 1) (hsm1 : s ≠ -1) :
    g0_func s =
      (((((8 * M : ℕ) : ℂ) ^ (1 - s)) / 2) +
        (s - 1) * (H_em4_reg 1 M s + H_em4_reg 3 M s + H_em4_reg 5 M s + H_em4_reg 7 M s)) / (s + 1) := by
  rw [g0_func_eq hs1 hsm1, L_func_eq_H_em4 0 hs1]
  simp only [chiVal]
  norm_num
  rw [← H_em4_eq_of_le 1 M 24 (by omega) hM2 hs hs1,
    ← H_em4_eq_of_le 3 M 24 (by omega) hM2 hs hs1,
    ← H_em4_eq_of_le 5 M 24 (by omega) hM2 hs hs1,
    ← H_em4_eq_of_le 7 M 24 (by omega) hM2 hs hs1,
    H_em4_reg_eq 1 M hM1 hs1, H_em4_reg_eq 3 M hM1 hs1,
    H_em4_reg_eq 5 M hM1 hs1, H_em4_reg_eq 7 M hM1 hs1]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsp1 : s + 1 ≠ 0 := by intro h; apply hsm1; linear_combination h
  field_simp [hs1', hsp1]; push_cast; ring

-- ### 2. `poleFree` derivatives (`m = 0, 1, 2`) and `B4` integral exact bounds (`m = 0, 1, 2`)

noncomputable def poleFreeLogPow (r M m : ℕ) (s : ℂ) : ℂ :=
  -(1 / 8 : ℂ) * ∫ t in (0 : ℝ)..(r : ℝ),
    (-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ m * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s))

lemma poleFreeLogPow_zero (r M : ℕ) : poleFreeLogPow r M 0 = poleFree r M := by
  ext s; simp [poleFreeLogPow, poleFree]

lemma hasDerivAt_poleFreeLogPow (r M m : ℕ) (hM : 0 < M) (s0 : ℂ) :
    HasDerivAt (poleFreeLogPow r M m) (poleFreeLogPow r M (m + 1) s0) s0 := by
  unfold poleFreeLogPow
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hball : Metric.ball s0 1 ∈ nhds s0 := Metric.ball_mem_nhds s0 zero_lt_one
  have hint_eq : ∀ (k : ℕ) (s : ℂ),
      ∫ t in (0 : ℝ)..(r : ℝ), (-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ k * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s)) =
      ∫ t in Set.Ioc (0 : ℝ) (r : ℝ), (-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ k * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s)) :=
    fun k s => intervalIntegral.integral_of_le hr0
  simp_rw [hint_eq]
  have hlog_bd : ∀ t ∈ Set.Ioc (0 : ℝ) (r : ℝ),
      |Real.log (8 * (M : ℝ) + t)| ≤ |Real.log (8 * (M : ℝ) + (r : ℝ))| := by
    intro t ht
    have hge1 : 1 ≤ 8 * (M : ℝ) + t := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith [ht.1]
    have hleR : 8 * (M : ℝ) + t ≤ 8 * (M : ℝ) + (r : ℝ) := by linarith [ht.2]
    rw [abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonneg (Real.log_nonneg (le_trans hge1 hleR))]
    exact Real.log_le_log (by linarith) hleR
  set Lmax := |Real.log (8 * (M : ℝ) + (r : ℝ))|
  set Pmax := (8 * (M : ℝ) + (r : ℝ)) ^ (|s0.re| + 1) + 1
  have hpow_bd : ∀ t ∈ Set.Ioc (0 : ℝ) (r : ℝ), ∀ s ∈ Metric.ball s0 1,
      ‖(((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s))‖ ≤ Pmax := by
    intro t ht s hs
    have hge1 : 1 ≤ 8 * (M : ℝ) + t := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith [ht.1]
    have hpos : 0 < 8 * (M : ℝ) + t := by linarith
    have hleR : 8 * (M : ℝ) + t ≤ 8 * (M : ℝ) + (r : ℝ) := by linarith [ht.2]
    have hsre : -s.re ≤ |s0.re| + 1 := by
      have hd : ‖s - s0‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
      have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s0)
      rw [abs_le] at hre
      linarith [neg_abs_le s0.re]
    rw [norm_ofReal_cpow hpos]; simp only [neg_re]
    calc (8 * (M : ℝ) + t) ^ (-s.re)
        ≤ (8 * (M : ℝ) + t) ^ (|s0.re| + 1) := Real.rpow_le_rpow_of_exponent_le hge1 hsre
      _ ≤ (8 * (M : ℝ) + (r : ℝ)) ^ (|s0.re| + 1) := Real.rpow_le_rpow hpos.le hleR (by positivity)
      _ ≤ Pmax := by dsimp [Pmax]; linarith
  have hmeas : ∀ (k : ℕ) (s : ℂ),
      AEStronglyMeasurable (fun t : ℝ => (-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ k * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s)))
        (volume.restrict (Set.Ioc (0 : ℝ) (r : ℝ))) := fun k s => by
    have hm1 : Measurable fun t : ℝ => (-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ k := by fun_prop
    have hm2 : Measurable fun t : ℝ => (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s)) :=
      (show Measurable fun t : ℝ => ((8 * (M : ℝ) + t : ℝ) : ℂ) by fun_prop).pow_const (-s)
    exact (hm1.mul hm2).aestronglyMeasurable
  have hF0 : IntegrableOn (fun t : ℝ => (-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ m * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s0)))
      (Set.Ioc (0 : ℝ) (r : ℝ)) volume := by
    refine (integrableOn_const (C := Lmax ^ m * Pmax) (hs := measure_Ioc_lt_top.ne)).mono' (hmeas m s0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hlog_bd t ht) m)
      (hpow_bd t ht s0 (Metric.mem_ball_self zero_lt_one)) (norm_nonneg _) (by positivity)
  let F' : ℂ → ℝ → ℂ := fun s t =>
    (-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ (m + 1) * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s))
  have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s0 1) (F' := F')
    hball (Filter.Eventually.of_forall (hmeas m)) hF0 (hmeas (m + 1) s0)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro s hs
      dsimp [F']
      rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hlog_bd t ht) (m + 1))
        (hpow_bd t ht s hs) (norm_nonneg _) (by positivity))
    (integrableOn_const (C := Lmax ^ (m + 1) * Pmax) (hs := measure_Ioc_lt_top.ne))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro s _
      dsimp [F']
      have hpos : 0 < 8 * (M : ℝ) + t := by linarith [ht.1]
      have h1 : HasDerivAt (fun z : ℂ => -z * (Real.log (8 * (M : ℝ) + t) : ℂ))
          (-(Real.log (8 * (M : ℝ) + t) : ℂ)) s := by
        simpa using ((hasDerivAt_id s).neg).mul_const (Real.log (8 * (M : ℝ) + t) : ℂ)
      have h2 := h1.cexp
      have heq : (fun z : ℂ => Complex.exp (-z * (Real.log (8 * (M : ℝ) + t) : ℂ))) =
          (fun z : ℂ => (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-z))) := by
        ext z; exact (ofReal_cpow_eq_cexp hpos (-z)).symm
      rw [heq] at h2
      have h3 := h2.const_mul ((-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ m)
      have hval : (-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ m *
            (Complex.exp (-s * (Real.log (8 * (M : ℝ) + t) : ℂ)) * -(Real.log (8 * (M : ℝ) + t) : ℂ)) =
          (-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ (m + 1) * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s)) := by
        rw [← ofReal_cpow_eq_cexp hpos, pow_succ]; ring
      rwa [hval] at h3)).2
  exact hhd.const_mul (-(1 / 8 : ℂ))

lemma norm_poleFreeLogPow_le (r M m : ℕ) (hM : 0 < M) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖poleFreeLogPow r M m s‖ ≤
      ((r : ℝ) / 8) * (Real.log (8 * (M : ℝ) + (r : ℝ))) ^ m * (8 * (M : ℝ)) ^ (-s.re) := by
  unfold poleFreeLogPow
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h8M1 : (1 : ℝ) ≤ 8 * (M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  rw [norm_mul, norm_neg]
  have hpref : ‖(1 / 8 : ℂ)‖ = (1 / 8 : ℝ) := by
    rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [hpref]
  set C := (Real.log (8 * (M : ℝ) + (r : ℝ))) ^ m * (8 * (M : ℝ)) ^ (-s.re)
  have hint_le : ‖∫ t in (0 : ℝ)..(r : ℝ),
        (-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ m * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s))‖ ≤
      (r : ℝ) * C := by
    have h1 : ‖∫ t in (0 : ℝ)..(r : ℝ),
        (-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ m * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s))‖ ≤
        C * |(r : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le hr0] at ht
      have hpos : 0 < 8 * (M : ℝ) + t := by linarith [ht.1]
      have hge1 : 1 ≤ 8 * (M : ℝ) + t := by linarith [ht.1]
      have hleR : 8 * (M : ℝ) + t ≤ 8 * (M : ℝ) + (r : ℝ) := by linarith [ht.2]
      rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hge1), norm_ofReal_cpow hpos]
      simp only [neg_re]
      refine mul_le_mul (pow_le_pow_left₀ (Real.log_nonneg hge1) (Real.log_le_log hpos hleR) m)
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.1]) (by linarith))
        (Real.rpow_nonneg hpos.le _) (pow_nonneg (Real.log_nonneg (by linarith)) m)
    rw [sub_zero, abs_of_nonneg hr0, mul_comm C (r : ℝ)] at h1
    exact h1
  calc (1 / 8 : ℝ) * ‖∫ t in (0 : ℝ)..(r : ℝ),
        (-(Real.log (8 * (M : ℝ) + t) : ℂ)) ^ m * (((8 * (M : ℝ) + t : ℝ) : ℂ) ^ (-s))‖
      ≤ (1 / 8 : ℝ) * ((r : ℝ) * C) := mul_le_mul_of_nonneg_left hint_le (by norm_num)
    _ = ((r : ℝ) / 8) * (Real.log (8 * (M : ℝ) + (r : ℝ))) ^ m * (8 * (M : ℝ)) ^ (-s.re) := by
        dsimp [C]; ring

-- Exact real integral of (log(8u+r))^m * (8u+r)^{-σ-4} over Ioi M for m = 0, 1, 2!
lemma integral_logpow_rpow_Ioi_1 {B σ : ℝ} (hB : 1 ≤ B) (hσ : -3 < σ) :
    ∫ u in Set.Ioi (0 : ℝ), Real.log (8 * u + B) * (8 * u + B) ^ (-σ - 4) =
      (B ^ (-σ - 3) / (8 * (σ + 3))) * (Real.log B + 1 / (σ + 3)) := by
  have hBpos : 0 < B := by linarith
  have ha : 0 < σ + 3 := by linarith
  have hne : σ + 3 ≠ 0 := ha.ne'
  let F : ℝ → ℝ := fun x => -((8 * x + B) ^ (-σ - 3) / (8 * (σ + 3))) * (Real.log (8 * x + B) + 1 / (σ + 3))
  have hd : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.log (8 * u + B) * (8 * u + B) ^ (-σ - 4)) u := by
    intro u hu
    have hpos : 0 < 8 * u + B := by linarith [Set.mem_Ici.mp hu]
    have hlin : HasDerivAt (fun x : ℝ => 8 * x + B) 8 u := by
      simpa using ((hasDerivAt_id u).const_mul (8 : ℝ)).add_const B
    have hpow := hlin.rpow_const (Or.inl hpos.ne') (p := -σ - 3)
    have hlog := hlin.log hpos.ne'
    have h1 : HasDerivAt (fun x : ℝ => -((8 * x + B) ^ (-σ - 3) / (8 * (σ + 3))))
        ((8 * u + B) ^ (-σ - 4)) u := by
      have h := (hpow.div_const (8 * (σ + 3))).neg
      have heq : -(8 * (-σ - 3) * (8 * u + B) ^ (-σ - 3 - 1) / (8 * (σ + 3))) = (8 * u + B) ^ (-σ - 4) := by
        rw [show (-σ - 3 - 1 : ℝ) = -σ - 4 by ring]; field_simp [hne]; ring
      rwa [heq] at h
    have h2 : HasDerivAt (fun x : ℝ => Real.log (8 * x + B) + 1 / (σ + 3)) (8 / (8 * u + B)) u := by
      simpa using hlog.add_const (1 / (σ + 3))
    have hprod := h1.mul h2
    have hpow_div : (8 * u + B) ^ (-σ - 3) / (8 * u + B) = (8 * u + B) ^ (-σ - 4) := by
      rw [← Real.rpow_sub_one hpos.ne', show (-σ - 3 - 1 : ℝ) = -σ - 4 by ring]
    have heq : (8 * u + B) ^ (-σ - 4) * (Real.log (8 * u + B) + 1 / (σ + 3)) +
        -((8 * u + B) ^ (-σ - 3) / (8 * (σ + 3))) * (8 / (8 * u + B)) =
        Real.log (8 * u + B) * (8 * u + B) ^ (-σ - 4) := by
      have hsimp : ((8 * u + B) ^ (-σ - 3) / (8 * (σ + 3))) * (8 / (8 * u + B)) =
          ((8 * u + B) ^ (-σ - 3) / (8 * u + B)) / (σ + 3) := by
        field_simp [hne, hpos.ne']
      rw [neg_mul, hsimp, hpow_div]; ring
    rwa [heq] at hprod
  have hint : IntegrableOn (fun u : ℝ => Real.log (8 * u + B) * (8 * u + B) ^ (-σ - 4)) (Set.Ioi (0 : ℝ)) volume := by
    set δ := (σ + 3) / 2
    have hδ : 0 < δ := by positivity
    have hpow := integrableOn_Ioi_rpow_of_lt (a := -σ - 4 + δ) (c := B) (by dsimp [δ]; linarith) hBpos
    have hsc : IntegrableOn (fun u : ℝ => (8 * u + B) ^ (-σ - 4 + δ)) (Set.Ioi (0 : ℝ)) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi] at hpow ⊢
      have hind : (Set.Ioi (0 : ℝ)).indicator (fun x => (8 * x + B) ^ (-σ - 4 + δ)) =
          (fun u : ℝ => (Set.Ioi B).indicator (fun y => y ^ (-σ - 4 + δ)) (8 * u + B)) := by
        ext u; by_cases hu : (0 : ℝ) < u
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith))]
        · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hu), Set.indicator_of_notMem (mt Set.mem_Ioi.mp (by linarith))]
      rw [hind]
      exact (hpow.comp_add_right B).comp_mul_left' (by norm_num : (8 : ℝ) ≠ 0)
    refine (hsc.const_mul (1 / δ)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hge1 : 1 ≤ 8 * u + B := by linarith [Set.mem_Ioi.mp hu]
    have hpos : 0 < 8 * u + B := by linarith
    have hlog_le : Real.log (8 * u + B) ≤ (1 / δ) * (8 * u + B) ^ δ := by
      have h1 := Real.add_one_le_exp (Real.log (8 * u + B) * δ)
      rw [← Real.rpow_def_of_pos hpos] at h1
      have h2 : δ * Real.log (8 * u + B) ≤ (8 * u + B) ^ δ := by linarith
      exact (le_div_iff₀' hδ).mpr (by linarith) |>.trans_eq (by ring)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hge1) (Real.rpow_nonneg hpos.le _))]
    calc Real.log (8 * u + B) * (8 * u + B) ^ (-σ - 4)
        ≤ ((1 / δ) * (8 * u + B) ^ δ) * (8 * u + B) ^ (-σ - 4) :=
          mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hpos.le _)
      _ = (1 / δ) * (8 * u + B) ^ (-σ - 4 + δ) := by
          rw [mul_assoc, ← Real.rpow_add hpos]; congr 2; ring
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun x : ℝ => 8 * x + B) Filter.atTop Filter.atTop :=
      (Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id).atTop_add tendsto_const_nhds
    have h1 : Filter.Tendsto (fun y : ℝ => Real.log y * y ^ (-σ - 3)) Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun y : ℝ => Real.log y / y ^ (σ + 3)) Filter.atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
      exact h2.congr' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
        rw [div_eq_mul_inv, ← Real.rpow_neg hy.le, show -(σ + 3) = -σ - 3 by ring])
    have h2 : Filter.Tendsto (fun y : ℝ => y ^ (-σ - 3)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop ha).congr fun y => by congr 1; ring
    have h3 : Filter.Tendsto (fun y : ℝ => -(y ^ (-σ - 3) / (8 * (σ + 3))) * (Real.log y + 1 / (σ + 3)))
        Filter.atTop (nhds 0) := by
      have heq : (fun y : ℝ => -(y ^ (-σ - 3) / (8 * (σ + 3))) * (Real.log y + 1 / (σ + 3))) =
          fun y : ℝ => -(1 / (8 * (σ + 3))) * (Real.log y * y ^ (-σ - 3)) +
            -(1 / (8 * (σ + 3) * (σ + 3))) * y ^ (-σ - 3) := by
        ext y; field_simp [hne]; ring
      rw [heq]
      have hsum := (h1.const_mul (-(1 / (8 * (σ + 3))))).add (h2.const_mul (-(1 / (8 * (σ + 3) * (σ + 3)))))
      have h00 : -(1 / (8 * (σ + 3))) * 0 + -(1 / (8 * (σ + 3) * (σ + 3))) * 0 = (0 : ℝ) := by ring
      rwa [h00] at hsum
    exact h3.comp hlin
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend]
  dsimp [F]; simp only [mul_zero, zero_add]; ring

lemma integral_logpow_rpow_Ioi_2 {B σ : ℝ} (hB : 1 ≤ B) (hσ : -3 < σ) :
    ∫ u in Set.Ioi (0 : ℝ), (Real.log (8 * u + B)) ^ 2 * (8 * u + B) ^ (-σ - 4) =
      (B ^ (-σ - 3) / (8 * (σ + 3))) * ((Real.log B) ^ 2 + 2 * Real.log B / (σ + 3) + 2 / (σ + 3) ^ 2) := by
  have hBpos : 0 < B := by linarith
  have ha : 0 < σ + 3 := by linarith
  have hne : σ + 3 ≠ 0 := ha.ne'
  let F : ℝ → ℝ := fun x =>
    -((8 * x + B) ^ (-σ - 3) / (8 * (σ + 3))) *
      ((Real.log (8 * x + B)) ^ 2 + 2 * Real.log (8 * x + B) / (σ + 3) + 2 / (σ + 3) ^ 2)
  have hd : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F ((Real.log (8 * u + B)) ^ 2 * (8 * u + B) ^ (-σ - 4)) u := by
    intro u hu
    have hpos : 0 < 8 * u + B := by linarith [Set.mem_Ici.mp hu]
    have hlin : HasDerivAt (fun x : ℝ => 8 * x + B) 8 u := by
      simpa using ((hasDerivAt_id u).const_mul (8 : ℝ)).add_const B
    have hpow := hlin.rpow_const (Or.inl hpos.ne') (p := -σ - 3)
    have hlog := hlin.log hpos.ne'
    have h1 : HasDerivAt (fun x : ℝ => -((8 * x + B) ^ (-σ - 3) / (8 * (σ + 3))))
        ((8 * u + B) ^ (-σ - 4)) u := by
      have h := (hpow.div_const (8 * (σ + 3))).neg
      have heq : -(8 * (-σ - 3) * (8 * u + B) ^ (-σ - 3 - 1) / (8 * (σ + 3))) = (8 * u + B) ^ (-σ - 4) := by
        rw [show (-σ - 3 - 1 : ℝ) = -σ - 4 by ring]; field_simp [hne]; ring
      rwa [heq] at h
    have hlog2 : HasDerivAt (fun x : ℝ => (Real.log (8 * x + B)) ^ 2)
        (2 * Real.log (8 * u + B) * (8 / (8 * u + B))) u := by
      have h := hlog.pow 2
      exact h.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => (Real.log (8 * x + B)) ^ 2 + 2 * Real.log (8 * x + B) / (σ + 3) + 2 / (σ + 3) ^ 2)
        ((2 * Real.log (8 * u + B) + 2 / (σ + 3)) * (8 / (8 * u + B))) u := by
      have h := (hlog2.add ((hlog.const_mul 2).div_const (σ + 3))).add_const (2 / (σ + 3) ^ 2)
      have heq : 2 * Real.log (8 * u + B) * (8 / (8 * u + B)) + 2 * (8 / (8 * u + B)) / (σ + 3) =
          (2 * Real.log (8 * u + B) + 2 / (σ + 3)) * (8 / (8 * u + B)) := by ring
      rwa [heq] at h
    have hprod := h1.mul h2
    have hpow_div : (8 * u + B) ^ (-σ - 3) / (8 * u + B) = (8 * u + B) ^ (-σ - 4) := by
      rw [← Real.rpow_sub_one hpos.ne', show (-σ - 3 - 1 : ℝ) = -σ - 4 by ring]
    have heq : (8 * u + B) ^ (-σ - 4) *
          ((Real.log (8 * u + B)) ^ 2 + 2 * Real.log (8 * u + B) / (σ + 3) + 2 / (σ + 3) ^ 2) +
        -((8 * u + B) ^ (-σ - 3) / (8 * (σ + 3))) *
          ((2 * Real.log (8 * u + B) + 2 / (σ + 3)) * (8 / (8 * u + B))) =
        (Real.log (8 * u + B)) ^ 2 * (8 * u + B) ^ (-σ - 4) := by
      have hsimp : ((8 * u + B) ^ (-σ - 3) / (8 * (σ + 3))) *
            ((2 * Real.log (8 * u + B) + 2 / (σ + 3)) * (8 / (8 * u + B))) =
          ((8 * u + B) ^ (-σ - 3) / (8 * u + B)) * (2 * Real.log (8 * u + B) / (σ + 3) + 2 / (σ + 3) ^ 2) := by
        field_simp [hne, hpos.ne']
      rw [neg_mul, hsimp, hpow_div]; ring
    rwa [heq] at hprod
  have hint : IntegrableOn (fun u : ℝ => (Real.log (8 * u + B)) ^ 2 * (8 * u + B) ^ (-σ - 4)) (Set.Ioi (0 : ℝ)) volume := by
    set δ := (σ + 3) / 4
    have hδ : 0 < δ := by positivity
    have hpow := integrableOn_Ioi_rpow_of_lt (a := -σ - 4 + 2 * δ) (c := B) (by dsimp [δ]; linarith) hBpos
    have hsc : IntegrableOn (fun u : ℝ => (8 * u + B) ^ (-σ - 4 + 2 * δ)) (Set.Ioi (0 : ℝ)) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi] at hpow ⊢
      have hind : (Set.Ioi (0 : ℝ)).indicator (fun x => (8 * x + B) ^ (-σ - 4 + 2 * δ)) =
          (fun u : ℝ => (Set.Ioi B).indicator (fun y => y ^ (-σ - 4 + 2 * δ)) (8 * u + B)) := by
        ext u; by_cases hu : (0 : ℝ) < u
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith))]
        · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hu), Set.indicator_of_notMem (mt Set.mem_Ioi.mp (by linarith))]
      rw [hind]
      exact (hpow.comp_add_right B).comp_mul_left' (by norm_num : (8 : ℝ) ≠ 0)
    refine (hsc.const_mul ((1 / δ) ^ 2)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hge1 : 1 ≤ 8 * u + B := by linarith [Set.mem_Ioi.mp hu]
    have hpos : 0 < 8 * u + B := by linarith
    have hlog_le : Real.log (8 * u + B) ≤ (1 / δ) * (8 * u + B) ^ δ := by
      have h1 := Real.add_one_le_exp (Real.log (8 * u + B) * δ)
      rw [← Real.rpow_def_of_pos hpos] at h1
      have h2 : δ * Real.log (8 * u + B) ≤ (8 * u + B) ^ δ := by linarith
      exact (le_div_iff₀' hδ).mpr (by linarith) |>.trans_eq (by ring)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hpos.le _))]
    have hsq : (Real.log (8 * u + B)) ^ 2 ≤ ((1 / δ) * (8 * u + B) ^ δ) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hge1) hlog_le 2
    calc (Real.log (8 * u + B)) ^ 2 * (8 * u + B) ^ (-σ - 4)
        ≤ ((1 / δ) * (8 * u + B) ^ δ) ^ 2 * (8 * u + B) ^ (-σ - 4) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hpos.le _)
      _ = (1 / δ) ^ 2 * (8 * u + B) ^ (-σ - 4 + 2 * δ) := by
          rw [mul_pow, mul_assoc, ← Real.rpow_natCast ((8 * u + B) ^ δ) 2,
            ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
          congr 2; push_cast; ring
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun x : ℝ => 8 * x + B) Filter.atTop Filter.atTop :=
      (Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id).atTop_add tendsto_const_nhds
    have h0 : Filter.Tendsto (fun y : ℝ => y ^ (-σ - 3)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop ha).congr fun y => by congr 1; ring
    have h1 : Filter.Tendsto (fun y : ℝ => Real.log y * y ^ (-σ - 3)) Filter.atTop (nhds 0) := by
      have h := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
      exact h.congr' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
        rw [div_eq_mul_inv, ← Real.rpow_neg hy.le, show -(σ + 3) = -σ - 3 by ring])
    have h2 : Filter.Tendsto (fun y : ℝ => (Real.log y) ^ 2 * y ^ (-σ - 3)) Filter.atTop (nhds 0) := by
      have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (σ + 3) / 2 by positivity)).tendsto_div_nhds_zero
      have hsq : Filter.Tendsto (fun y : ℝ => (Real.log y / y ^ ((σ + 3) / 2)) ^ 2) Filter.atTop (nhds 0) := by
        simpa using h.pow 2
      exact hsq.congr' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast (y ^ ((σ + 3) / 2)) 2,
          ← Real.rpow_mul hy.le, ← Real.rpow_neg hy.le]
        congr 2; push_cast; ring)
    have h3 : Filter.Tendsto (fun y : ℝ => -(y ^ (-σ - 3) / (8 * (σ + 3))) *
          ((Real.log y) ^ 2 + 2 * Real.log y / (σ + 3) + 2 / (σ + 3) ^ 2))
        Filter.atTop (nhds 0) := by
      have heq : (fun y : ℝ => -(y ^ (-σ - 3) / (8 * (σ + 3))) *
            ((Real.log y) ^ 2 + 2 * Real.log y / (σ + 3) + 2 / (σ + 3) ^ 2)) =
          fun y : ℝ => -(1 / (8 * (σ + 3))) * ((Real.log y) ^ 2 * y ^ (-σ - 3)) +
            -(2 / (8 * (σ + 3) ^ 2)) * (Real.log y * y ^ (-σ - 3)) +
            -(2 / (8 * (σ + 3) ^ 3)) * y ^ (-σ - 3) := by
        ext y; field_simp [hne]; ring
      rw [heq]
      have hsum := ((h2.const_mul (-(1 / (8 * (σ + 3))))).add (h1.const_mul (-(2 / (8 * (σ + 3) ^ 2))))).add
        (h0.const_mul (-(2 / (8 * (σ + 3) ^ 3))))
      have h00 : -(1 / (8 * (σ + 3))) * 0 + -(2 / (8 * (σ + 3) ^ 2)) * 0 + -(2 / (8 * (σ + 3) ^ 3)) * 0 = (0 : ℝ) := by ring
      rwa [h00] at hsum
    exact h3.comp hlin
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend]
  dsimp [F]; simp only [mul_zero, zero_add]; ring

noncomputable def B4_int (r M m : ℕ) (s : ℂ) : ℂ :=
  ∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (-(Real.log (8 * u + r) : ℂ)) ^ m *
    (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))

lemma norm_B4_int_le_0 (r M : ℕ) (hr : 0 < r) {s : ℂ} (hs : -3 < s.re) :
    ‖B4_int r M 0 s‖ ≤ (1 / 30 : ℝ) * ((8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (8 * (s.re + 3))) := by
  have h := norm_H_em4_rem_le r M hr hs
  -- Direct calculation via integral bound (matches norm_H_em4_rem_le!)
  unfold B4_int
  simp only [pow_zero, mul_one]
  have hint_pos : IntegrableOn (fun u : ℝ => (8 * u + (r : ℝ)) ^ (-s.re - 4)) (Set.Ioi (M : ℝ)) volume := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := -s.re - 4) (c := (8 * (M : ℝ) + (r : ℝ)))
      (by linarith) (by positivity)
    rw [← integrable_indicator_iff measurableSet_Ioi] at hpow ⊢
    have hind : (Set.Ioi (M : ℝ)).indicator (fun x => (8 * x + (r : ℝ)) ^ (-s.re - 4)) =
        (fun u : ℝ => (Set.Ioi (8 * (M : ℝ) + (r : ℝ))).indicator (fun y => y ^ (-s.re - 4)) (8 * u + (r : ℝ))) := by
      ext u; by_cases hu : (M : ℝ) < u
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith))]
      · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hu), Set.indicator_of_notMem (mt Set.mem_Ioi.mp (by linarith))]
    rw [hind]
    exact (hpow.comp_add_right (r : ℝ)).comp_mul_left' (by norm_num : (8 : ℝ) ≠ 0)
  have hint_val : ∫ u in Set.Ioi (M : ℝ), (8 * u + (r : ℝ)) ^ (-s.re - 4) =
      (8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (8 * (s.re + 3)) := by
    have hne : -s.re - 3 ≠ 0 := by linarith
    have hd : ∀ u ∈ Set.Ici (M : ℝ),
        HasDerivAt (fun x : ℝ => (8 * x + (r : ℝ)) ^ (-s.re - 3) / (8 * (-s.re - 3)))
          ((8 * u + (r : ℝ)) ^ (-s.re - 4)) u := by
      intro u hu
      have hpos : 0 < 8 * u + (r : ℝ) := by
        have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have huM : (M : ℝ) ≤ u := hu
        have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        linarith
      have hlin : HasDerivAt (fun x : ℝ => 8 * x + (r : ℝ)) 8 u := by
        simpa using ((hasDerivAt_id u).const_mul (8 : ℝ)).add_const (r : ℝ)
      have h1 := ((hlin.rpow_const (Or.inl hpos.ne') (p := -s.re - 3))).div_const (8 * (-s.re - 3))
      have heq : 8 * (-s.re - 3) * (8 * u + (r : ℝ)) ^ (-s.re - 3 - 1) / (8 * (-s.re - 3)) =
          (8 * u + (r : ℝ)) ^ (-s.re - 4) := by
        rw [show (-s.re - 3 - 1 : ℝ) = -s.re - 4 by ring]; field_simp [hne]
      rwa [heq] at h1
    have htend : Filter.Tendsto (fun x : ℝ => (8 * x + (r : ℝ)) ^ (-s.re - 3) / (8 * (-s.re - 3)))
        Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun x : ℝ => 8 * x + (r : ℝ)) Filter.atTop Filter.atTop :=
        (Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id).atTop_add tendsto_const_nhds
      have h0 : Filter.Tendsto (fun x : ℝ => (8 * x + (r : ℝ)) ^ (-s.re - 3)) Filter.atTop (nhds 0) :=
        ((tendsto_rpow_neg_atTop (show 0 < s.re + 3 by linarith)).comp hlin).congr fun x => by dsimp; congr 1; ring
      simpa using h0.div_const (8 * (-s.re - 3))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_pos htend]
    field_simp [hne, show s.re + 3 ≠ 0 by linarith]; ring
  calc ‖∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))‖
      ≤ ∫ u in Set.Ioi (M : ℝ), ‖(B4 (Int.fract u) : ℂ) * (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Ioi (M : ℝ), (1 / 30 : ℝ) * (8 * u + (r : ℝ)) ^ (-s.re - 4) := by
        refine setIntegral_mono_on (integrableOn_B4_cpow_Ioi r M hr hs).norm
          (hint_pos.const_mul _) measurableSet_Ioi fun u hu => ?_
        have hpos : 0 < 8 * u + (r : ℝ) := by
          have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
          linarith [Set.mem_Ioi.mp hu]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow hpos]
        have hre : (-s - 4 : ℂ).re = -s.re - 4 := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (abs_B4_le (Int.fract_nonneg u) (Int.fract_lt_one u).le)
          (Real.rpow_nonneg hpos.le _)
    _ = (1 / 30 : ℝ) * ((8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (8 * (s.re + 3))) := by
        rw [integral_const_mul, hint_val]

lemma norm_B4_int_le_1 (r M : ℕ) (hr : 0 < r) {s : ℂ} (hs : -3 < s.re) :
    ‖B4_int r M 1 s‖ ≤
      (1 / 30 : ℝ) * ((8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (8 * (s.re + 3))) *
        (Real.log (8 * (M : ℝ) + (r : ℝ)) + 1 / (s.re + 3)) := by
  unfold B4_int
  set B := 8 * (M : ℝ) + (r : ℝ)
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    dsimp [B]; linarith
  have hshift : ∫ u in Set.Ioi (M : ℝ), Real.log (8 * u + (r : ℝ)) * (8 * u + (r : ℝ)) ^ (-s.re - 4) =
      ∫ u in Set.Ioi (0 : ℝ), Real.log (8 * u + B) * (8 * u + B) ^ (-s.re - 4) := by
    rw [setIntegral_Ioi_shift]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have heq : 8 * (u + (M : ℝ)) + (r : ℝ) = 8 * u + B := by dsimp [B]; ring
    rw [heq]
  have hint_pos : IntegrableOn (fun u : ℝ => Real.log (8 * u + (r : ℝ)) * (8 * u + (r : ℝ)) ^ (-s.re - 4))
      (Set.Ioi (M : ℝ)) volume := by
    set δ := (s.re + 3) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hpow := integrableOn_Ioi_rpow_of_lt (a := -s.re - 4 + δ) (c := B) (by dsimp [δ]; linarith) (by linarith)
    have hsc : IntegrableOn (fun u : ℝ => (8 * u + (r : ℝ)) ^ (-s.re - 4 + δ)) (Set.Ioi (M : ℝ)) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi] at hpow ⊢
      have hind : (Set.Ioi (M : ℝ)).indicator (fun x => (8 * x + (r : ℝ)) ^ (-s.re - 4 + δ)) =
          (fun u : ℝ => (Set.Ioi B).indicator (fun y => y ^ (-s.re - 4 + δ)) (8 * u + (r : ℝ))) := by
        ext u; by_cases hu : (M : ℝ) < u
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Ioi.mpr (by dsimp [B]; linarith))]
        · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hu), Set.indicator_of_notMem (mt Set.mem_Ioi.mp (by dsimp [B]; linarith))]
      rw [hind]
      exact (hpow.comp_add_right (r : ℝ)).comp_mul_left' (by norm_num : (8 : ℝ) ≠ 0)
    refine (hsc.const_mul (1 / δ)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hge1 : 1 ≤ 8 * u + (r : ℝ) := by dsimp [B] at hB1; linarith [Set.mem_Ioi.mp hu]
    have hpos : 0 < 8 * u + (r : ℝ) := by linarith
    have hlog_le : Real.log (8 * u + (r : ℝ)) ≤ (1 / δ) * (8 * u + (r : ℝ)) ^ δ := by
      have h1 := Real.add_one_le_exp (Real.log (8 * u + (r : ℝ)) * δ)
      rw [← Real.rpow_def_of_pos hpos] at h1
      exact (le_div_iff₀' hδ).mpr (by linarith) |>.trans_eq (by ring)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hge1) (Real.rpow_nonneg hpos.le _))]
    calc Real.log (8 * u + (r : ℝ)) * (8 * u + (r : ℝ)) ^ (-s.re - 4)
        ≤ ((1 / δ) * (8 * u + (r : ℝ)) ^ δ) * (8 * u + (r : ℝ)) ^ (-s.re - 4) :=
          mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hpos.le _)
      _ = (1 / δ) * (8 * u + (r : ℝ)) ^ (-s.re - 4 + δ) := by
          rw [mul_assoc, ← Real.rpow_add hpos]; congr 2; ring
  have hint_B4 : IntegrableOn (fun u : ℝ => (B4 (Int.fract u) : ℂ) * (-(Real.log (8 * u + r) : ℂ)) ^ 1 *
        (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) (Set.Ioi (M : ℝ)) volume := by
    refine (hint_pos.const_mul (1 / 30 : ℝ)).mono' ?_ ?_
    · have hm1 : Measurable fun u : ℝ => (B4 (Int.fract u) : ℂ) :=
        Complex.continuous_ofReal.measurable.comp ((show Measurable B4 by unfold B4; fun_prop).comp measurable_fract)
      have hm2 : Measurable fun u : ℝ => (-(Real.log (8 * u + r) : ℂ)) ^ 1 := by fun_prop
      have hm3 : Measurable fun u : ℝ => (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) :=
        (show Measurable fun u : ℝ => ((8 * u + (r : ℝ) : ℝ) : ℂ) by fun_prop).pow_const (-s - 4)
      exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hge1 : 1 ≤ 8 * u + (r : ℝ) := by dsimp [B] at hB1; linarith [Set.mem_Ioi.mp hu]
      have hpos : 0 < 8 * u + (r : ℝ) := by linarith
      rw [norm_mul, norm_mul, pow_one, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1), norm_ofReal_cpow hpos]
      have hre : (-s - 4 : ℂ).re = -s.re - 4 := by simp
      rw [hre, mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_B4_le (Int.fract_nonneg u) (Int.fract_lt_one u).le)
        (mul_nonneg (Real.log_nonneg hge1) (Real.rpow_nonneg hpos.le _))
  calc ‖∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (-(Real.log (8 * u + r) : ℂ)) ^ 1 *
          (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))‖
      ≤ ∫ u in Set.Ioi (M : ℝ), ‖(B4 (Int.fract u) : ℂ) * (-(Real.log (8 * u + r) : ℂ)) ^ 1 *
          (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Ioi (M : ℝ), (1 / 30 : ℝ) * (Real.log (8 * u + (r : ℝ)) * (8 * u + (r : ℝ)) ^ (-s.re - 4)) := by
        refine setIntegral_mono_on hint_B4.norm (hint_pos.const_mul _) measurableSet_Ioi fun u hu => ?_
        have hge1 : 1 ≤ 8 * u + (r : ℝ) := by dsimp [B] at hB1; linarith [Set.mem_Ioi.mp hu]
        have hpos : 0 < 8 * u + (r : ℝ) := by linarith
        rw [norm_mul, norm_mul, pow_one, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1), norm_ofReal_cpow hpos]
        have hre : (-s - 4 : ℂ).re = -s.re - 4 := by simp
        rw [hre, mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_B4_le (Int.fract_nonneg u) (Int.fract_lt_one u).le)
          (mul_nonneg (Real.log_nonneg hge1) (Real.rpow_nonneg hpos.le _))
    _ = (1 / 30 : ℝ) * ((B ^ (-s.re - 3) / (8 * (s.re + 3))) * (Real.log B + 1 / (s.re + 3))) := by
        rw [integral_const_mul, hshift, integral_logpow_rpow_Ioi_1 hB1 hs]
    _ = (1 / 30 : ℝ) * ((8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (8 * (s.re + 3))) *
          (Real.log (8 * (M : ℝ) + (r : ℝ)) + 1 / (s.re + 3)) := by dsimp [B]; ring

lemma norm_B4_int_le_2 (r M : ℕ) (hr : 0 < r) {s : ℂ} (hs : -3 < s.re) :
    ‖B4_int r M 2 s‖ ≤
      (1 / 30 : ℝ) * ((8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (8 * (s.re + 3))) *
        ((Real.log (8 * (M : ℝ) + (r : ℝ))) ^ 2 + 2 * Real.log (8 * (M : ℝ) + (r : ℝ)) / (s.re + 3) +
          2 / (s.re + 3) ^ 2) := by
  unfold B4_int
  set B := 8 * (M : ℝ) + (r : ℝ)
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    dsimp [B]; linarith
  have hshift : ∫ u in Set.Ioi (M : ℝ), (Real.log (8 * u + (r : ℝ))) ^ 2 * (8 * u + (r : ℝ)) ^ (-s.re - 4) =
      ∫ u in Set.Ioi (0 : ℝ), (Real.log (8 * u + B)) ^ 2 * (8 * u + B) ^ (-s.re - 4) := by
    rw [setIntegral_Ioi_shift]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have heq : 8 * (u + (M : ℝ)) + (r : ℝ) = 8 * u + B := by dsimp [B]; ring
    rw [heq]
  have hint_pos : IntegrableOn (fun u : ℝ => (Real.log (8 * u + (r : ℝ))) ^ 2 * (8 * u + (r : ℝ)) ^ (-s.re - 4))
      (Set.Ioi (M : ℝ)) volume := by
    set δ := (s.re + 3) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hpow := integrableOn_Ioi_rpow_of_lt (a := -s.re - 4 + 2 * δ) (c := B) (by dsimp [δ]; linarith) (by linarith)
    have hsc : IntegrableOn (fun u : ℝ => (8 * u + (r : ℝ)) ^ (-s.re - 4 + 2 * δ)) (Set.Ioi (M : ℝ)) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi] at hpow ⊢
      have hind : (Set.Ioi (M : ℝ)).indicator (fun x => (8 * x + (r : ℝ)) ^ (-s.re - 4 + 2 * δ)) =
          (fun u : ℝ => (Set.Ioi B).indicator (fun y => y ^ (-s.re - 4 + 2 * δ)) (8 * u + (r : ℝ))) := by
        ext u; by_cases hu : (M : ℝ) < u
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Ioi.mpr (by dsimp [B]; linarith))]
        · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hu), Set.indicator_of_notMem (mt Set.mem_Ioi.mp (by dsimp [B]; linarith))]
      rw [hind]
      exact (hpow.comp_add_right (r : ℝ)).comp_mul_left' (by norm_num : (8 : ℝ) ≠ 0)
    refine (hsc.const_mul ((1 / δ) ^ 2)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hge1 : 1 ≤ 8 * u + (r : ℝ) := by dsimp [B] at hB1; linarith [Set.mem_Ioi.mp hu]
    have hpos : 0 < 8 * u + (r : ℝ) := by linarith
    have hlog_le : Real.log (8 * u + (r : ℝ)) ≤ (1 / δ) * (8 * u + (r : ℝ)) ^ δ := by
      have h1 := Real.add_one_le_exp (Real.log (8 * u + (r : ℝ)) * δ)
      rw [← Real.rpow_def_of_pos hpos] at h1
      exact (le_div_iff₀' hδ).mpr (by linarith) |>.trans_eq (by ring)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hpos.le _))]
    have hsq : (Real.log (8 * u + (r : ℝ))) ^ 2 ≤ ((1 / δ) * (8 * u + (r : ℝ)) ^ δ) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hge1) hlog_le 2
    calc (Real.log (8 * u + (r : ℝ))) ^ 2 * (8 * u + (r : ℝ)) ^ (-s.re - 4)
        ≤ ((1 / δ) * (8 * u + (r : ℝ)) ^ δ) ^ 2 * (8 * u + (r : ℝ)) ^ (-s.re - 4) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hpos.le _)
      _ = (1 / δ) ^ 2 * (8 * u + (r : ℝ)) ^ (-s.re - 4 + 2 * δ) := by
          rw [mul_pow, mul_assoc, ← Real.rpow_natCast ((8 * u + (r : ℝ)) ^ δ) 2,
            ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
          congr 2; push_cast; ring
  have hint_B4 : IntegrableOn (fun u : ℝ => (B4 (Int.fract u) : ℂ) * (-(Real.log (8 * u + r) : ℂ)) ^ 2 *
        (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))) (Set.Ioi (M : ℝ)) volume := by
    refine (hint_pos.const_mul (1 / 30 : ℝ)).mono' ?_ ?_
    · have hm1 : Measurable fun u : ℝ => (B4 (Int.fract u) : ℂ) :=
        Complex.continuous_ofReal.measurable.comp ((show Measurable B4 by unfold B4; fun_prop).comp measurable_fract)
      have hm2 : Measurable fun u : ℝ => (-(Real.log (8 * u + r) : ℂ)) ^ 2 := by fun_prop
      have hm3 : Measurable fun u : ℝ => (((8 * u + r : ℝ) : ℂ) ^ (-s - 4)) :=
        (show Measurable fun u : ℝ => ((8 * u + (r : ℝ) : ℝ) : ℂ) by fun_prop).pow_const (-s - 4)
      exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hge1 : 1 ≤ 8 * u + (r : ℝ) := by dsimp [B] at hB1; linarith [Set.mem_Ioi.mp hu]
      have hpos : 0 < 8 * u + (r : ℝ) := by linarith
      rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1), norm_ofReal_cpow hpos]
      have hre : (-s - 4 : ℂ).re = -s.re - 4 := by simp
      rw [hre, mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_B4_le (Int.fract_nonneg u) (Int.fract_lt_one u).le)
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hpos.le _))
  calc ‖∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * (-(Real.log (8 * u + r) : ℂ)) ^ 2 *
          (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))‖
      ≤ ∫ u in Set.Ioi (M : ℝ), ‖(B4 (Int.fract u) : ℂ) * (-(Real.log (8 * u + r) : ℂ)) ^ 2 *
          (((8 * u + r : ℝ) : ℂ) ^ (-s - 4))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Ioi (M : ℝ), (1 / 30 : ℝ) * ((Real.log (8 * u + (r : ℝ))) ^ 2 * (8 * u + (r : ℝ)) ^ (-s.re - 4)) := by
        refine setIntegral_mono_on hint_B4.norm (hint_pos.const_mul _) measurableSet_Ioi fun u hu => ?_
        have hge1 : 1 ≤ 8 * u + (r : ℝ) := by dsimp [B] at hB1; linarith [Set.mem_Ioi.mp hu]
        have hpos : 0 < 8 * u + (r : ℝ) := by linarith
        rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1), norm_ofReal_cpow hpos]
        have hre : (-s - 4 : ℂ).re = -s.re - 4 := by simp
        rw [hre, mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_B4_le (Int.fract_nonneg u) (Int.fract_lt_one u).le)
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hpos.le _))
    _ = (1 / 30 : ℝ) * ((B ^ (-s.re - 3) / (8 * (s.re + 3))) *
          ((Real.log B) ^ 2 + 2 * Real.log B / (s.re + 3) + 2 / (s.re + 3) ^ 2)) := by
        rw [integral_const_mul, hshift, integral_logpow_rpow_Ioi_2 hB1 hs]
    _ = (1 / 30 : ℝ) * ((8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (8 * (s.re + 3))) *
          ((Real.log (8 * (M : ℝ) + (r : ℝ))) ^ 2 + 2 * Real.log (8 * (M : ℝ) + (r : ℝ)) / (s.re + 3) +
            2 / (s.re + 3) ^ 2) := by dsimp [B]; ring

-- ### 3. Explicit 1st and 2nd derivatives of `H_em4_main`, `H_em4_rem`, `H_em4_reg`

noncomputable def P4 (s : ℂ) : ℂ := s * (s + 1) * (s + 2) * (s + 3)
noncomputable def P4_d1 (s : ℂ) : ℂ :=
  (s + 1) * (s + 2) * (s + 3) + s * (s + 2) * (s + 3) + s * (s + 1) * (s + 3) + s * (s + 1) * (s + 2)
noncomputable def P4_d2 (s : ℂ) : ℂ :=
  2 * ((s + 2) * (s + 3) + (s + 1) * (s + 3) + (s + 1) * (s + 2) + s * (s + 3) + s * (s + 2) + s * (s + 1))

lemma hasDerivAt_B4_int (r M m : ℕ) (hr : 0 < r) {s : ℂ} (hs : -3 < s.re) :
    HasDerivAt (B4_int r M m) (B4_int r M (m + 1) s) s := by
  have heq : ∀ k : ℕ, B4_int r M k = fun z : ℂ => (-1 : ℂ) ^ k *
      ∫ u in Set.Ioi (M : ℝ), (B4 (Int.fract u) : ℂ) * ((Real.log (8 * u + (r : ℝ)) : ℂ) ^ k) *
        (((8 * u + r : ℝ) : ℂ) ^ (-z - 4)) := fun k => by
    ext z; unfold B4_int
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [show (-(Real.log (8 * u + (r : ℝ)) : ℂ)) ^ k = (-1 : ℂ) ^ k * (Real.log (8 * u + (r : ℝ)) : ℂ) ^ k by
      rw [← mul_pow]; congr 1; ring]
    ring
  rw [heq m, heq (m + 1)]
  have h := (hasDerivAt_B4_logpow_integral r M m hr hs).const_mul ((-1 : ℂ) ^ m)
  refine h.congr_deriv ?_
  dsimp only
  rw [pow_succ, mul_assoc ((-1 : ℂ) ^ m), ← MeasureTheory.integral_const_mul (-1 : ℂ)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  ring

lemma hasDerivAt_P4 (s : ℂ) : HasDerivAt P4 (P4_d1 s) s := by
  unfold P4 P4_d1
  have h := (((hasDerivAt_id s).mul ((hasDerivAt_id s).add_const 1)).mul
    ((hasDerivAt_id s).add_const 2)).mul ((hasDerivAt_id s).add_const 3)
  exact h.congr_deriv (by dsimp; ring)

lemma hasDerivAt_P4_d1 (s : ℂ) : HasDerivAt P4_d1 (P4_d2 s) s := by
  have heq : P4_d1 = fun z : ℂ => 4 * z ^ 3 + 18 * z ^ 2 + 22 * z + 6 := by
    ext z; unfold P4_d1; ring
  have hd : P4_d2 s = 12 * s ^ 2 + 36 * s + 22 := by unfold P4_d2; ring
  rw [heq, hd]
  have h := ((((hasDerivAt_id s).pow 3).const_mul 4).add (((hasDerivAt_id s).pow 2).const_mul 18)).add
    ((hasDerivAt_id s).const_mul 22) |>.add_const 6
  exact h.congr_deriv (by dsimp; ring)

noncomputable def H_em4_rem_d1 (r M : ℕ) (s : ℂ) : ℂ :=
  -((4096 : ℂ) / 24) * (P4_d1 s * B4_int r M 0 s + P4 s * B4_int r M 1 s)

noncomputable def H_em4_rem_d2 (r M : ℕ) (s : ℂ) : ℂ :=
  -((4096 : ℂ) / 24) * (P4_d2 s * B4_int r M 0 s + 2 * P4_d1 s * B4_int r M 1 s + P4 s * B4_int r M 2 s)

lemma hasDerivAt_H_em4_rem (r M : ℕ) (hr : 0 < r) {s : ℂ} (hs : -3 < s.re) :
    HasDerivAt (H_em4_rem r M) (H_em4_rem_d1 r M s) s := by
  have heq : H_em4_rem r M = fun z : ℂ => -((4096 : ℂ) / 24) * (P4 z * B4_int r M 0 z) := by
    ext z; unfold H_em4_rem P4 B4_int; simp only [pow_zero, mul_one]; ring
  rw [heq]
  have hB := hasDerivAt_B4_int r M 0 hr hs
  exact ((hasDerivAt_P4 s).mul hB).const_mul (-((4096 : ℂ) / 24))

lemma hasDerivAt_H_em4_rem_d1 (r M : ℕ) (hr : 0 < r) {s : ℂ} (hs : -3 < s.re) :
    HasDerivAt (H_em4_rem_d1 r M) (H_em4_rem_d2 r M s) s := by
  unfold H_em4_rem_d1 H_em4_rem_d2
  have hB0 := hasDerivAt_B4_int r M 0 hr hs
  have hB1 := hasDerivAt_B4_int r M 1 hr hs
  have h := (((hasDerivAt_P4_d1 s).mul hB0).add ((hasDerivAt_P4 s).mul hB1)).const_mul (-((4096 : ℂ) / 24))
  exact h.congr_deriv (by ring)

lemma deriv_H_em4_rem_eq (r M : ℕ) (hr : 0 < r) {s : ℂ} (hs : -3 < s.re) :
    deriv (H_em4_rem r M) s = H_em4_rem_d1 r M s :=
  (hasDerivAt_H_em4_rem r M hr hs).deriv

lemma deriv2_H_em4_rem_eq (r M : ℕ) (hr : 0 < r) {s : ℂ} (hs : -3 < s.re) :
    deriv (deriv (H_em4_rem r M)) s = H_em4_rem_d2 r M s := by
  have hev : deriv (H_em4_rem r M) =ᶠ[nhds s] H_em4_rem_d1 r M := by
    have hopen : IsOpen {z : ℂ | -3 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact deriv_H_em4_rem_eq r M hr hz
  rw [hev.deriv_eq]
  exact (hasDerivAt_H_em4_rem_d1 r M hr hs).deriv

-- Explicit 1st derivative of H_em4_main (matching fixed-point evaluator bit-for-bit!)
noncomputable def H_em4_main_d1 (r M : ℕ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range M, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
  ((((8 * M + r : ℕ) : ℂ) ^ (1 - s)) / 8) *
    (-(Real.log (8 * M + r : ℕ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2) +
  (1 / 2 : ℂ) * (-(Real.log (8 * M + r : ℕ) : ℂ)) * (((8 * M + r : ℕ) : ℂ) ^ (-s)) +
  ((2 / 3 : ℂ) * (1 - s * (Real.log (8 * M + r : ℕ) : ℂ))) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1)) -
  ((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * M + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
    (((8 * M + r : ℕ) : ℂ) ^ (-s - 3))

lemma hasDerivAt_H_em4_main (r M : ℕ) (hr : 0 < r) {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt (H_em4_main r M) (H_em4_main_d1 r M s) s := by
  unfold H_em4_main H_em4_main_d1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsum : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.range M, (((8 * k + r : ℕ) : ℂ) ^ (-z)))
      (∑ k ∈ Finset.range M, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))) s := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    simpa only [add_zero] using hasDerivAt_const_cpow_neg (8 * k + r) (by omega) 0 s
  have hB1 : HasDerivAt (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (1 - z)))
      (-(Real.log (8 * M + r : ℕ) : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (1 - s))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * M + r) (by omega) 1 s
    have heq : (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z + 1))) =
        (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (1 - z))) := by ext z; congr 1; ring
    rw [heq] at h
    exact h.congr_deriv (by rw [show -s + 1 = 1 - s by ring])
  have ht1 : HasDerivAt (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (1 - z)) / (8 * (z - 1)))
      (((((8 * M + r : ℕ) : ℂ) ^ (1 - s)) / 8) *
        (-(Real.log (8 * M + r : ℕ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2)) s := by
    have hden : HasDerivAt (fun z : ℂ => 8 * (z - 1)) 8 s := by
      simpa using ((hasDerivAt_id s).sub_const 1).const_mul (8 : ℂ)
    exact (hB1.div hden (mul_ne_zero (by norm_num) hs1')).congr_deriv (by field_simp [hs1'])
  have ht2 : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-z)))
      ((1 / 2 : ℂ) * (-(Real.log (8 * M + r : ℕ) : ℂ)) * (((8 * M + r : ℕ) : ℂ) ^ (-s))) s := by
    have h := (hasDerivAt_const_cpow_neg (8 * M + r) (by omega) 0 s).const_mul (1 / 2 : ℂ)
    simp only [add_zero] at h
    exact h.congr_deriv (by ring)
  have hBm1 : HasDerivAt (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 1)))
      (-(Real.log (8 * M + r : ℕ) : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * M + r) (by omega) (-1) s
    have heq : (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z + -1))) =
        (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 1))) := by ext z; congr 1
    rw [heq] at h; exact h
  have ht3 : HasDerivAt (fun z : ℂ => ((8 : ℂ) * z / 12) * (((8 * M + r : ℕ) : ℂ) ^ (-z - 1)))
      (((2 / 3 : ℂ) * (1 - s * (Real.log (8 * M + r : ℕ) : ℂ))) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1))) s := by
    have hp : HasDerivAt (fun z : ℂ => (8 : ℂ) * z / 12) (2 / 3 : ℂ) s :=
      (((hasDerivAt_id s).const_mul (8 : ℂ)).div_const (12 : ℂ)).congr_deriv (by norm_num)
    exact (hp.mul hBm1).congr_deriv (by ring)
  have hBm3 : HasDerivAt (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 3)))
      (-(Real.log (8 * M + r : ℕ) : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 3))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * M + r) (by omega) (-3) s
    have heq : (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z + -3))) =
        (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 3))) := by ext z; congr 1
    rw [heq] at h; exact h
  have ht4 : HasDerivAt (fun z : ℂ => ((512 : ℂ) * z * (z + 1) * (z + 2) / 720) * (((8 * M + r : ℕ) : ℂ) ^ (-z - 3)))
      (((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * M + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        (((8 * M + r : ℕ) : ℂ) ^ (-s - 3))) s := by
    have hp : HasDerivAt (fun z : ℂ => (512 : ℂ) * z * (z + 1) * (z + 2) / 720)
        ((32 / 45 : ℂ) * (3 * s ^ 2 + 6 * s + 2)) s := by
      have heq : (fun z : ℂ => (512 : ℂ) * z * (z + 1) * (z + 2) / 720) =
          fun z : ℂ => (32 / 45 : ℂ) * (z ^ 3 + 3 * z ^ 2 + 2 * z) := by ext z; ring
      rw [heq]
      exact (((((hasDerivAt_id s).pow 3).add (((hasDerivAt_id s).pow 2).const_mul 3)).add
        ((hasDerivAt_id s).const_mul 2)).const_mul (32 / 45 : ℂ)).congr_deriv (by dsimp; ring)
    exact (hp.mul hBm3).congr_deriv (by ring)
  exact (((hsum.add ht1).add ht2).add ht3).sub ht4

-- Explicit 1st and 2nd derivatives of H_em4_reg!
noncomputable def H_em4_reg_d1 (r M : ℕ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range M, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
  poleFreeLogPow r M 1 s +
  (1 / 2 : ℂ) * (-(Real.log (8 * M + r : ℕ) : ℂ)) * (((8 * M + r : ℕ) : ℂ) ^ (-s)) +
  ((2 / 3 : ℂ) * (1 - s * (Real.log (8 * M + r : ℕ) : ℂ))) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1)) -
  ((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * M + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
    (((8 * M + r : ℕ) : ℂ) ^ (-s - 3)) +
  H_em4_rem_d1 r M s

noncomputable def H_em4_reg_d2 (r M : ℕ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range M, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
  poleFreeLogPow r M 2 s +
  (1 / 2 : ℂ) * (-(Real.log (8 * M + r : ℕ) : ℂ)) ^ 2 * (((8 * M + r : ℕ) : ℂ) ^ (-s)) +
  ((2 / 3 : ℂ) * (-2 * (Real.log (8 * M + r : ℕ) : ℂ) + s * (Real.log (8 * M + r : ℕ) : ℂ) ^ 2)) *
    (((8 * M + r : ℕ) : ℂ) ^ (-s - 1)) -
  ((32 / 45 : ℂ) * ((6 * s + 6) - 2 * (Real.log (8 * M + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
      (Real.log (8 * M + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2)))) *
    (((8 * M + r : ℕ) : ℂ) ^ (-s - 3)) +
  H_em4_rem_d2 r M s

lemma hasDerivAt_H_em4_reg (r M : ℕ) (hr : 0 < r) (hM : 0 < M) {s : ℂ} (hs : -3 < s.re) :
    HasDerivAt (H_em4_reg r M) (H_em4_reg_d1 r M s) s := by
  unfold H_em4_reg H_em4_reg_d1
  have hsum : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.range M, (((8 * k + r : ℕ) : ℂ) ^ (-z)))
      (∑ k ∈ Finset.range M, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))) s := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    simpa only [add_zero] using hasDerivAt_const_cpow_neg (8 * k + r) (by omega) 0 s
  have hpf : HasDerivAt (poleFree r M) (poleFreeLogPow r M 1 s) s := by
    rw [← poleFreeLogPow_zero]; exact hasDerivAt_poleFreeLogPow r M 0 hM s
  have ht2 : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-z)))
      ((1 / 2 : ℂ) * (-(Real.log (8 * M + r : ℕ) : ℂ)) * (((8 * M + r : ℕ) : ℂ) ^ (-s))) s := by
    have h := (hasDerivAt_const_cpow_neg (8 * M + r) (by omega) 0 s).const_mul (1 / 2 : ℂ)
    simp only [add_zero] at h; exact h.congr_deriv (by ring)
  have hBm1 : HasDerivAt (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 1)))
      (-(Real.log (8 * M + r : ℕ) : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * M + r) (by omega) (-1) s
    have heq : (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z + -1))) =
        (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 1))) := by ext z; congr 1
    rw [heq] at h; exact h
  have ht3 : HasDerivAt (fun z : ℂ => ((8 : ℂ) * z / 12) * (((8 * M + r : ℕ) : ℂ) ^ (-z - 1)))
      (((2 / 3 : ℂ) * (1 - s * (Real.log (8 * M + r : ℕ) : ℂ))) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1))) s := by
    have hp : HasDerivAt (fun z : ℂ => (8 : ℂ) * z / 12) (2 / 3 : ℂ) s :=
      (((hasDerivAt_id s).const_mul (8 : ℂ)).div_const (12 : ℂ)).congr_deriv (by norm_num)
    exact (hp.mul hBm1).congr_deriv (by ring)
  have hBm3 : HasDerivAt (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 3)))
      (-(Real.log (8 * M + r : ℕ) : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 3))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * M + r) (by omega) (-3) s
    have heq : (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z + -3))) =
        (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 3))) := by ext z; congr 1
    rw [heq] at h; exact h
  have ht4 : HasDerivAt (fun z : ℂ => ((512 : ℂ) * z * (z + 1) * (z + 2) / 720) * (((8 * M + r : ℕ) : ℂ) ^ (-z - 3)))
      (((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * M + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        (((8 * M + r : ℕ) : ℂ) ^ (-s - 3))) s := by
    have hp : HasDerivAt (fun z : ℂ => (512 : ℂ) * z * (z + 1) * (z + 2) / 720)
        ((32 / 45 : ℂ) * (3 * s ^ 2 + 6 * s + 2)) s := by
      have heq : (fun z : ℂ => (512 : ℂ) * z * (z + 1) * (z + 2) / 720) =
          fun z : ℂ => (32 / 45 : ℂ) * (z ^ 3 + 3 * z ^ 2 + 2 * z) := by ext z; ring
      rw [heq]
      exact (((((hasDerivAt_id s).pow 3).add (((hasDerivAt_id s).pow 2).const_mul 3)).add
        ((hasDerivAt_id s).const_mul 2)).const_mul (32 / 45 : ℂ)).congr_deriv (by dsimp; ring)
    exact (hp.mul hBm3).congr_deriv (by ring)
  exact ((((hsum.add hpf).add ht2).add ht3).sub ht4).add (hasDerivAt_H_em4_rem r M hr hs)

lemma hasDerivAt_H_em4_reg_d1 (r M : ℕ) (hr : 0 < r) (hM : 0 < M) {s : ℂ} (hs : -3 < s.re) :
    HasDerivAt (H_em4_reg_d1 r M) (H_em4_reg_d2 r M s) s := by
  unfold H_em4_reg_d1 H_em4_reg_d2
  have hsum : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.range M, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-z)))
      (∑ k ∈ Finset.range M, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))) s := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h := (hasDerivAt_const_cpow_neg (8 * k + r) (by omega) 0 s).const_mul (-(Real.log (8 * k + r : ℕ) : ℂ))
    simp only [add_zero] at h; exact h.congr_deriv (by ring)
  have hpf := hasDerivAt_poleFreeLogPow r M 1 hM s
  have ht2 : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) * (-(Real.log (8 * M + r : ℕ) : ℂ)) * (((8 * M + r : ℕ) : ℂ) ^ (-z)))
      ((1 / 2 : ℂ) * (-(Real.log (8 * M + r : ℕ) : ℂ)) ^ 2 * (((8 * M + r : ℕ) : ℂ) ^ (-s))) s := by
    have h := (hasDerivAt_const_cpow_neg (8 * M + r) (by omega) 0 s).const_mul
      ((1 / 2 : ℂ) * (-(Real.log (8 * M + r : ℕ) : ℂ)))
    simp only [add_zero] at h; exact h.congr_deriv (by ring)
  have hBm1 : HasDerivAt (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 1)))
      (-(Real.log (8 * M + r : ℕ) : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * M + r) (by omega) (-1) s
    have heq : (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z + -1))) =
        (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 1))) := by ext z; congr 1
    rw [heq] at h; exact h
  have ht3 : HasDerivAt (fun z : ℂ => ((2 / 3 : ℂ) * (1 - z * (Real.log (8 * M + r : ℕ) : ℂ))) * (((8 * M + r : ℕ) : ℂ) ^ (-z - 1)))
      (((2 / 3 : ℂ) * (-2 * (Real.log (8 * M + r : ℕ) : ℂ) + s * (Real.log (8 * M + r : ℕ) : ℂ) ^ 2)) *
        (((8 * M + r : ℕ) : ℂ) ^ (-s - 1))) s := by
    have hp : HasDerivAt (fun z : ℂ => (2 / 3 : ℂ) * (1 - z * (Real.log (8 * M + r : ℕ) : ℂ)))
        ((2 / 3 : ℂ) * (-(Real.log (8 * M + r : ℕ) : ℂ))) s :=
      ((((hasDerivAt_id s).mul_const (Real.log (8 * M + r : ℕ) : ℂ)).const_sub 1).const_mul (2 / 3 : ℂ)).congr_deriv (by ring)
    exact (hp.mul hBm1).congr_deriv (by ring)
  have hBm3 : HasDerivAt (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 3)))
      (-(Real.log (8 * M + r : ℕ) : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 3))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * M + r) (by omega) (-3) s
    have heq : (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z + -3))) =
        (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 3))) := by ext z; congr 1
    rw [heq] at h; exact h
  have ht4 : HasDerivAt (fun z : ℂ =>
        ((32 / 45 : ℂ) * ((3 * z ^ 2 + 6 * z + 2) - (Real.log (8 * M + r : ℕ) : ℂ) * (z * (z + 1) * (z + 2)))) *
          (((8 * M + r : ℕ) : ℂ) ^ (-z - 3)))
      (((32 / 45 : ℂ) * ((6 * s + 6) - 2 * (Real.log (8 * M + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
          (Real.log (8 * M + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2)))) *
        (((8 * M + r : ℕ) : ℂ) ^ (-s - 3))) s := by
    set lB : ℂ := (Real.log (8 * M + r : ℕ) : ℂ)
    have hp : HasDerivAt (fun z : ℂ => (32 / 45 : ℂ) * ((3 * z ^ 2 + 6 * z + 2) - lB * (z * (z + 1) * (z + 2))))
        ((32 / 45 : ℂ) * ((6 * s + 6) - lB * (3 * s ^ 2 + 6 * s + 2))) s := by
      have heq : (fun z : ℂ => (32 / 45 : ℂ) * ((3 * z ^ 2 + 6 * z + 2) - lB * (z * (z + 1) * (z + 2)))) =
          fun z : ℂ => (32 / 45 : ℂ) * ((3 * z ^ 2 + 6 * z + 2) - lB * (z ^ 3 + 3 * z ^ 2 + 2 * z)) := by
        ext z; ring
      rw [heq]
      have ha : HasDerivAt (fun z : ℂ => 3 * z ^ 2 + 6 * z + 2) (6 * s + 6) s :=
        (((((hasDerivAt_id s).pow 2).const_mul 3).add ((hasDerivAt_id s).const_mul 6)).add_const 2).congr_deriv (by dsimp; ring)
      have hb : HasDerivAt (fun z : ℂ => lB * (z ^ 3 + 3 * z ^ 2 + 2 * z)) (lB * (3 * s ^ 2 + 6 * s + 2)) s :=
        (((((hasDerivAt_id s).pow 3).add (((hasDerivAt_id s).pow 2).const_mul 3)).add
          ((hasDerivAt_id s).const_mul 2)).const_mul lB).congr_deriv (by dsimp; ring)
      exact (ha.sub hb).const_mul (32 / 45 : ℂ)
    exact (hp.mul hBm3).congr_deriv (by ring)
  exact ((((hsum.add hpf).add ht2).add ht3).sub ht4).add (hasDerivAt_H_em4_rem_d1 r M hr hs)

-- ### 4. Elementary Log & Uniform `log^m * x^{-13/20}` Bounds and `M2` Bounds

lemma exp_one_gt : (271 / 100 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 6
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_two_gt : (735 / 100 : ℝ) < Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 7
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_two_lt_bound : Real.log 2 < 6932 / 10000 := by
  linarith [Real.log_two_lt_d9]

lemma log_three_lt_bound : Real.log 3 < 1103 / 1000 := by
  have h1 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    linarith
  have h2 : Real.log (9 / 8 : ℝ) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  linarith [log_two_lt_bound]

lemma log_five_lt_bound : Real.log 5 < 1618 / 1000 := by
  have h1 : Real.log (125 : ℝ) < Real.log (128 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log (125 : ℝ) = 3 * Real.log 5 := by
    rw [show (125 : ℝ) = 5 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have h3 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  linarith [log_two_lt_bound]

lemma log_le_23 : Real.log 23 < 319 / 100 := by
  have h1 : Real.log 23 < Real.log 24 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log (24 : ℝ) = 3 * Real.log 2 + Real.log 3 := by
    rw [show (24 : ℝ) = 2 ^ (3 : ℕ) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  linarith [log_two_lt_bound, log_three_lt_bound]

lemma log_le_71 : Real.log 71 < 429 / 100 := by
  have h1 : Real.log 71 < Real.log 72 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log (72 : ℝ) = 3 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (72 : ℝ) = 2 ^ (3 : ℕ) * 3 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  linarith [log_two_lt_bound, log_three_lt_bound]

lemma log_le_199 : Real.log 199 < 532 / 100 := by
  have h1 : Real.log 199 < Real.log 200 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log (200 : ℝ) = 3 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (200 : ℝ) = 2 ^ (3 : ℕ) * 5 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  linarith [log_two_lt_bound, log_five_lt_bound]

lemma log_mul_rpow_sig0_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log x * x ^ (-(13 / 20 : ℝ)) ≤ 57 / 100 := by
  have hpos : 0 < x := by linarith
  have h1 := Real.add_one_le_exp ((13 / 20 : ℝ) * Real.log x - 1)
  have hexp : Real.exp ((13 / 20 : ℝ) * Real.log x - 1) = x ^ (13 / 20 : ℝ) / Real.exp 1 := by
    rw [Real.exp_sub, mul_comm, ← Real.rpow_def_of_pos hpos]
  rw [hexp] at h1
  have h2 : (13 / 20 : ℝ) * Real.log x ≤ x ^ (13 / 20 : ℝ) / Real.exp 1 := by linarith
  have hxp : 0 < x ^ (13 / 20 : ℝ) := Real.rpow_pos_of_pos hpos _
  have h3 : Real.log x * x ^ (-(13 / 20 : ℝ)) ≤ (20 / 13 : ℝ) / Real.exp 1 := by
    rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, div_le_iff₀ hxp]
    have h4 : Real.log x ≤ (20 / 13 : ℝ) * (x ^ (13 / 20 : ℝ) / Real.exp 1) := by linarith
    linarith [show (20 / 13 : ℝ) * (x ^ (13 / 20 : ℝ) / Real.exp 1) = (20 / 13 : ℝ) / Real.exp 1 * x ^ (13 / 20 : ℝ) by ring]
  have h4 : (20 / 13 : ℝ) / Real.exp 1 ≤ 57 / 100 := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [exp_one_gt]
  exact le_trans h3 h4

lemma log_sq_mul_rpow_sig0_le {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 * x ^ (-(13 / 20 : ℝ)) ≤ 129 / 100 := by
  have hpos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := Real.add_one_le_exp ((13 / 40 : ℝ) * Real.log x - 1)
  have h2 : (13 / 40 : ℝ) * Real.log x ≤ Real.exp ((13 / 40 : ℝ) * Real.log x - 1) := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) h2 2
  have hexp2 : (Real.exp ((13 / 40 : ℝ) * Real.log x - 1)) ^ 2 = x ^ (13 / 20 : ℝ) / Real.exp 2 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * ((13 / 40 : ℝ) * Real.log x - 1) = (13 / 20 : ℝ) * Real.log x - 2 by push_cast; ring,
      Real.exp_sub, mul_comm (13 / 20 : ℝ), ← Real.rpow_def_of_pos hpos]
  rw [hexp2] at hsq
  have hxp : 0 < x ^ (13 / 20 : ℝ) := Real.rpow_pos_of_pos hpos _
  have h3 : (Real.log x) ^ 2 * x ^ (-(13 / 20 : ℝ)) ≤ (40 / 13 : ℝ) ^ 2 / Real.exp 2 := by
    rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, div_le_iff₀ hxp]
    have h4 : (Real.log x) ^ 2 ≤ (40 / 13 : ℝ) ^ 2 * (x ^ (13 / 20 : ℝ) / Real.exp 2) := by
      have : (13 / 40 : ℝ) ^ 2 * (Real.log x) ^ 2 ≤ x ^ (13 / 20 : ℝ) / Real.exp 2 := by
        simpa [mul_pow] using hsq
      nlinarith
    linarith [show (40 / 13 : ℝ) ^ 2 * (x ^ (13 / 20 : ℝ) / Real.exp 2) =
      ((40 / 13 : ℝ) ^ 2 / Real.exp 2) * x ^ (13 / 20 : ℝ) by ring]
  have h4 : (40 / 13 : ℝ) ^ 2 / Real.exp 2 ≤ 129 / 100 := by
    rw [div_le_iff₀ (Real.exp_pos 2)]
    nlinarith [exp_two_gt]
  exact le_trans h3 h4

lemma rpow_neg_le_of_pow_ge {B a : ℝ} {p q : ℕ} (hB : 0 < B) (ha : 0 < a) (hq : 0 < q)
    (hpow : (1 : ℝ) ≤ B ^ p * a ^ q) :
    B ^ (-(p : ℝ) / (q : ℝ)) ≤ a := by
  have h1 : (B ^ (-(p : ℝ) / (q : ℝ))) ^ q = B ^ (-(p : ℝ)) := by
    rw [← Real.rpow_natCast (B ^ (-(p : ℝ) / (q : ℝ))) q, ← Real.rpow_mul hB.le]
    congr 1; field_simp [(show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne')]
  have h2 : (B ^ (-(p : ℝ) / (q : ℝ))) ^ q ≤ a ^ q := by
    rw [h1, Real.rpow_neg hB.le, Real.rpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hB p)]
    linarith
  exact le_of_pow_le_pow_left₀ hq.ne' ha.le h2

-- Helper: bound ‖s + a‖ when s.re ∈ [0, 2] and |s.im| ≤ T
lemma norm_add_nat_le {s : ℂ} {a T : ℝ} (hre0 : 0 ≤ s.re) (hre2 : s.re ≤ 2) (ha : 0 ≤ a)
    (him : |s.im| ≤ T) (hT : 0 ≤ T) {U : ℝ} (hU : 0 ≤ U) (hsq : (2 + a) ^ 2 + T ^ 2 ≤ U ^ 2) :
    ‖s + (a : ℂ)‖ ≤ U := by
  have h1 : ‖s + (a : ℂ)‖ ^ 2 ≤ U ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    have hre_sq : (s.re + a) ^ 2 ≤ (2 + a) ^ 2 := by nlinarith
    have him_sq : s.im ^ 2 ≤ T ^ 2 := by nlinarith [sq_abs s.im, abs_nonneg s.im]
    nlinarith
  nlinarith [norm_nonneg (s + (a : ℂ))]

-- Explicit EM4 remainder bounds at M = 24 for t <= 12 and t <= 40!
lemma sum_norm_H_em4_rem_24_z1 {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 12) :
    ‖H_em4_rem 1 24 s‖ + ‖H_em4_rem 3 24 s‖ + ‖H_em4_rem 5 24 s‖ + ‖H_em4_rem 7 24 s‖ ≤ 1 / 10000 ∧
    ‖H_em4_rem_d1 1 24 s‖ + ‖H_em4_rem_d1 3 24 s‖ + ‖H_em4_rem_d1 5 24 s‖ + ‖H_em4_rem_d1 7 24 s‖ ≤ 6 / 10000 := by
  have hs3 : -3 < s.re := by linarith
  have hn0 : ‖s‖ ≤ 122 / 10 := by
    simpa using norm_add_nat_le (a := 0) (by linarith) hre2 le_rfl him (by norm_num) (by norm_num) (by norm_num)
  have hn1 : ‖s + 1‖ ≤ 124 / 10 := by
    simpa using norm_add_nat_le (a := 1) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hn2 : ‖s + 2‖ ≤ 127 / 10 := by
    simpa using norm_add_nat_le (a := 2) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hn3 : ‖s + 3‖ ≤ 131 / 10 := by
    simpa using norm_add_nat_le (a := 3) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hP4 : ‖P4 s‖ ≤ 25200 := by
    unfold P4; simp only [norm_mul]
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖
        ≤ (122 / 10) * (124 / 10) * (127 / 10) * (131 / 10) := by gcongr
      _ ≤ 25200 := by norm_num
  have hP4d1 : ‖P4_d1 s‖ ≤ 8200 := by
    unfold P4_d1
    have htri := norm_add4_le ((s + 1) * (s + 2) * (s + 3)) (s * (s + 2) * (s + 3))
      (s * (s + 1) * (s + 3)) (s * (s + 1) * (s + 2))
    simp only [norm_mul] at htri
    have h1 : ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (124/10)*(127/10)*(131/10) := by gcongr
    have h2 : ‖s‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (122/10)*(127/10)*(131/10) := by gcongr
    have h3 : ‖s‖ * ‖s + 1‖ * ‖s + 3‖ ≤ (122/10)*(124/10)*(131/10) := by gcongr
    have h4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ (122/10)*(124/10)*(127/10) := by gcongr
    linarith
  have hBpow : (193 : ℝ) ^ (-(73 : ℝ) / 20) ≤ 47 / 10000000000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbase : ∀ r : ℕ, 1 ≤ r → r ≤ 7 →
      (8 * (24 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3) ≤ (47 / 10000000000) / (73 / 20) := by
    intro r hr1 hr7
    have hBge : (193 : ℝ) ≤ 8 * (24 : ℝ) + (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    have hpow_le : (8 * (24 : ℝ) + (r : ℝ)) ^ (-s.re - 3) ≤ (193 : ℝ) ^ (-(73 : ℝ) / 20) := by
      calc (8 * (24 : ℝ) + (r : ℝ)) ^ (-s.re - 3)
          ≤ (193 : ℝ) ^ (-s.re - 3) := Real.rpow_le_rpow_of_nonpos (by norm_num) hBge (by linarith)
        _ ≤ (193 : ℝ) ^ (-(73 : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact div_le_div₀ (by positivity) (le_trans hpow_le hBpow) (by norm_num) (by linarith)
  have hr0 : ∀ r : ℕ, 1 ≤ r → r ≤ 7 → ‖H_em4_rem r 24 s‖ ≤ 25 / 1000000 := by
    intro r hr1 hr7
    have h := norm_H_em4_rem_le r 24 (by omega) hs3
    simp only [Nat.cast_ofNat] at h
    have hP : ‖s * (s + 1) * (s + 2) * (s + 3)‖ ≤ 25200 := hP4
    have hb := hbase r hr1 hr7
    calc ‖H_em4_rem r 24 s‖
        ≤ ((512 : ℝ) / 720) * ‖s * (s + 1) * (s + 2) * (s + 3)‖ *
            ((8 * (24 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := h
      _ ≤ ((512 : ℝ) / 720) * 25200 * ((47 / 10000000000) / (73 / 20)) := by gcongr
      _ ≤ 25 / 1000000 := by norm_num
  have hr1 : ∀ r : ℕ, 1 ≤ r → r ≤ 7 → ‖H_em4_rem_d1 r 24 s‖ ≤ 15 / 100000 := by
    intro r hr1 hr7
    unfold H_em4_rem_d1
    rw [norm_mul, norm_neg]
    have hpref : ‖(4096 : ℂ) / 24‖ = (4096 / 24 : ℝ) := by
      rw [show (4096 : ℂ) / 24 = ((4096 / 24 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [hpref]
    have hb := hbase r hr1 hr7
    have hlogB : Real.log (8 * (24 : ℝ) + (r : ℝ)) ≤ 532 / 100 := by
      have hr_le : (r : ℝ) ≤ 7 := by exact_mod_cast hr7
      have hle199 : 8 * (24 : ℝ) + (r : ℝ) ≤ 199 := by linarith
      exact le_trans (Real.log_le_log (by positivity) hle199) log_le_199.le
    have hinv : 1 / (s.re + 3) ≤ 20 / 73 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hB0 : ‖B4_int r 24 0 s‖ ≤ (1 / 240 : ℝ) * ((47 / 10000000000) / (73 / 20)) := by
      refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_0 r 24 (by omega) hs3) ?_
      rw [mul30_div8_eq]
      exact mul_le_mul_of_nonneg_left hb (by norm_num)
    have hB1 : ‖B4_int r 24 1 s‖ ≤ (1 / 240 : ℝ) * ((47 / 10000000000) / (73 / 20)) * (532 / 100 + 20 / 73) := by
      refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_1 r 24 (by omega) hs3) ?_
      rw [mul30_div8_eq]
      have hnn1 : 0 ≤ Real.log (8 * (24 : ℝ) + (r : ℝ)) + 1 / (s.re + 3) := by
        have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have h1 : (1 : ℝ) ≤ 8 * (24 : ℝ) + (r : ℝ) := by linarith
        exact add_nonneg (Real.log_nonneg h1) (div_nonneg zero_le_one (by linarith))
      have hnn2 : 0 ≤ (1 / 240 : ℝ) * ((8 * (24 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := by positivity
      gcongr
    have htri : ‖P4_d1 s * B4_int r 24 0 s + P4 s * B4_int r 24 1 s‖ ≤
        8200 * ((1 / 240 : ℝ) * ((47 / 10000000000) / (73 / 20))) +
        25200 * ((1 / 240 : ℝ) * ((47 / 10000000000) / (73 / 20)) * (532 / 100 + 20 / 73)) := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul]
      gcongr
    calc (4096 / 24 : ℝ) * ‖P4_d1 s * B4_int r 24 0 s + P4 s * B4_int r 24 1 s‖
        ≤ (4096 / 24 : ℝ) * (8200 * ((1 / 240 : ℝ) * ((47 / 10000000000) / (73 / 20))) +
            25200 * ((1 / 240 : ℝ) * ((47 / 10000000000) / (73 / 20)) * (532 / 100 + 20 / 73))) := by gcongr
      _ ≤ 15 / 100000 := by norm_num
  constructor
  · linarith [hr0 1 (by omega) (by omega), hr0 3 (by omega) (by omega),
      hr0 5 (by omega) (by omega), hr0 7 (by omega) (by omega)]
  · linarith [hr1 1 (by omega) (by omega), hr1 3 (by omega) (by omega),
      hr1 5 (by omega) (by omega), hr1 7 (by omega) (by omega)]

lemma sum_norm_H_em4_rem_24_z2 {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 40) :
    ‖H_em4_rem 1 24 s‖ + ‖H_em4_rem 3 24 s‖ + ‖H_em4_rem 5 24 s‖ + ‖H_em4_rem 7 24 s‖ ≤ 94 / 10000 ∧
    ‖H_em4_rem_d1 1 24 s‖ + ‖H_em4_rem_d1 3 24 s‖ + ‖H_em4_rem_d1 5 24 s‖ + ‖H_em4_rem_d1 7 24 s‖ ≤ 532 / 10000 := by
  have hs3 : -3 < s.re := by linarith
  have hn0 : ‖s‖ ≤ 401 / 10 := by
    simpa using norm_add_nat_le (a := 0) (by linarith) hre2 le_rfl him (by norm_num) (by norm_num) (by norm_num)
  have hn1 : ‖s + 1‖ ≤ 402 / 10 := by
    simpa using norm_add_nat_le (a := 1) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hn2 : ‖s + 2‖ ≤ 403 / 10 := by
    simpa using norm_add_nat_le (a := 2) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hn3 : ‖s + 3‖ ≤ 404 / 10 := by
    simpa using norm_add_nat_le (a := 3) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hP4 : ‖P4 s‖ ≤ 2630000 := by
    unfold P4; simp only [norm_mul]
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖
        ≤ (401 / 10) * (402 / 10) * (403 / 10) * (404 / 10) := by gcongr
      _ ≤ 2630000 := by norm_num
  have hP4d1 : ‖P4_d1 s‖ ≤ 262000 := by
    unfold P4_d1
    have htri := norm_add4_le ((s + 1) * (s + 2) * (s + 3)) (s * (s + 2) * (s + 3))
      (s * (s + 1) * (s + 3)) (s * (s + 1) * (s + 2))
    simp only [norm_mul] at htri
    have h1 : ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (402/10)*(403/10)*(404/10) := by gcongr
    have h2 : ‖s‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (401/10)*(403/10)*(404/10) := by gcongr
    have h3 : ‖s‖ * ‖s + 1‖ * ‖s + 3‖ ≤ (401/10)*(402/10)*(404/10) := by gcongr
    have h4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ (401/10)*(402/10)*(403/10) := by gcongr
    linarith
  have hBpow : (193 : ℝ) ^ (-(73 : ℝ) / 20) ≤ 455 / 100000000000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbase : ∀ r : ℕ, 1 ≤ r → r ≤ 7 →
      (8 * (24 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3) ≤ (455 / 100000000000) / (73 / 20) := by
    intro r hr1 hr7
    have hBge : (193 : ℝ) ≤ 8 * (24 : ℝ) + (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    have hpow_le : (8 * (24 : ℝ) + (r : ℝ)) ^ (-s.re - 3) ≤ (193 : ℝ) ^ (-(73 : ℝ) / 20) := by
      calc (8 * (24 : ℝ) + (r : ℝ)) ^ (-s.re - 3)
          ≤ (193 : ℝ) ^ (-s.re - 3) := Real.rpow_le_rpow_of_nonpos (by norm_num) hBge (by linarith)
        _ ≤ (193 : ℝ) ^ (-(73 : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact div_le_div₀ (by positivity) (le_trans hpow_le hBpow) (by norm_num) (by linarith)
  have hr0 : ∀ r : ℕ, 1 ≤ r → r ≤ 7 → ‖H_em4_rem r 24 s‖ ≤ 235 / 100000 := by
    intro r hr1 hr7
    have h := norm_H_em4_rem_le r 24 (by omega) hs3
    simp only [Nat.cast_ofNat] at h
    have hP : ‖s * (s + 1) * (s + 2) * (s + 3)‖ ≤ 2630000 := hP4
    have hb := hbase r hr1 hr7
    calc ‖H_em4_rem r 24 s‖
        ≤ ((512 : ℝ) / 720) * ‖s * (s + 1) * (s + 2) * (s + 3)‖ *
            ((8 * (24 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := h
      _ ≤ ((512 : ℝ) / 720) * 2630000 * ((455 / 100000000000) / (73 / 20)) := by gcongr
      _ ≤ 235 / 100000 := by norm_num
  have hr1 : ∀ r : ℕ, 1 ≤ r → r ≤ 7 → ‖H_em4_rem_d1 r 24 s‖ ≤ 133 / 10000 := by
    intro r hr1 hr7
    unfold H_em4_rem_d1
    rw [norm_mul, norm_neg]
    have hpref : ‖(4096 : ℂ) / 24‖ = (4096 / 24 : ℝ) := by
      rw [show (4096 : ℂ) / 24 = ((4096 / 24 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [hpref]
    have hb := hbase r hr1 hr7
    have hlogB : Real.log (8 * (24 : ℝ) + (r : ℝ)) ≤ 532 / 100 := by
      have hr_le : (r : ℝ) ≤ 7 := by exact_mod_cast hr7
      have hle199 : 8 * (24 : ℝ) + (r : ℝ) ≤ 199 := by linarith
      exact le_trans (Real.log_le_log (by positivity) hle199) log_le_199.le
    have hinv : 1 / (s.re + 3) ≤ 20 / 73 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hB0 : ‖B4_int r 24 0 s‖ ≤ (1 / 240 : ℝ) * ((455 / 100000000000) / (73 / 20)) := by
      refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_0 r 24 (by omega) hs3) ?_
      rw [mul30_div8_eq]
      exact mul_le_mul_of_nonneg_left hb (by norm_num)
    have hB1 : ‖B4_int r 24 1 s‖ ≤ (1 / 240 : ℝ) * ((455 / 100000000000) / (73 / 20)) * (532 / 100 + 20 / 73) := by
      refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_1 r 24 (by omega) hs3) ?_
      rw [mul30_div8_eq]
      have hnn1 : 0 ≤ Real.log (8 * (24 : ℝ) + (r : ℝ)) + 1 / (s.re + 3) := by
        have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have h1 : (1 : ℝ) ≤ 8 * (24 : ℝ) + (r : ℝ) := by linarith
        exact add_nonneg (Real.log_nonneg h1) (div_nonneg zero_le_one (by linarith))
      have hnn2 : 0 ≤ (1 / 240 : ℝ) * ((8 * (24 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := by positivity
      gcongr
    have htri : ‖P4_d1 s * B4_int r 24 0 s + P4 s * B4_int r 24 1 s‖ ≤
        262000 * ((1 / 240 : ℝ) * ((455 / 100000000000) / (73 / 20))) +
        2630000 * ((1 / 240 : ℝ) * ((455 / 100000000000) / (73 / 20)) * (532 / 100 + 20 / 73)) := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul]
      gcongr
    calc (4096 / 24 : ℝ) * ‖P4_d1 s * B4_int r 24 0 s + P4 s * B4_int r 24 1 s‖
        ≤ (4096 / 24 : ℝ) * (262000 * ((1 / 240 : ℝ) * ((455 / 100000000000) / (73 / 20))) +
            2630000 * ((1 / 240 : ℝ) * ((455 / 100000000000) / (73 / 20)) * (532 / 100 + 20 / 73))) := by gcongr
      _ ≤ 133 / 10000 := by norm_num
  constructor
  · linarith [hr0 1 (by omega) (by omega), hr0 3 (by omega) (by omega),
      hr0 5 (by omega) (by omega), hr0 7 (by omega) (by omega)]
  · linarith [hr1 1 (by omega) (by omega), hr1 3 (by omega) (by omega),
      hr1 5 (by omega) (by omega), hr1 7 (by omega) (by omega)]

-- ### 5. Right-Edge Analytic Nonvanishing (`Re(s) = 2`)

lemma sum_odd_inv_sq_tail_le : ∑' m : ℕ, (1 / ((2 * (m + 1) + 1 : ℝ) ^ 2)) ≤ 5 / 18 := by
  have hterm : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) / ((2 * (m + 1) + 1 : ℝ) ^ 2) ≤
      (1 / 2 : ℝ) * (1 / (2 * (m : ℝ) + 1) - 1 / (2 * (m : ℝ) + 3)) := by
    intro m hm
    have hk1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
    have h1 : (1 / 2 : ℝ) * (1 / (2 * (m : ℝ) + 1) - 1 / (2 * (m : ℝ) + 3)) =
        1 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) := by
      field_simp [hk1.ne', hk2.ne']; ring
    rw [h1]
    refine one_div_le_one_div_of_le (mul_pos hk1 hk2) ?_
    nlinarith
  have hsum_lhs : Summable (fun m : ℕ => (1 : ℝ) / ((2 * (m + 1) + 1 : ℝ) ^ 2)) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num)
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h.comp_injective Nat.succ_injective)
    simp only [Function.comp_apply, Real.rpow_two, one_div]
    refine inv_anti₀ (by positivity) ?_
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast; nlinarith
  have hpartial : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 : ℝ) / ((2 * (m + 1) + 1 : ℝ) ^ 2) ≤ 5 / 18 := by
    intro N
    cases N with
    | zero => norm_num
    | succ K =>
      have htel : ∀ M : ℕ, ∑ m ∈ Finset.Ico 1 (M + 1),
            (1 / 2 : ℝ) * (1 / (2 * (m : ℝ) + 1) - 1 / (2 * (m : ℝ) + 3)) =
          (1 / 2 : ℝ) * (1 / 3 - 1 / (2 * (M : ℝ) + 3)) := by
        intro M
        induction M with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_Ico_succ_top (by omega), ih]
          push_cast; ring
      have hsplit : ∑ m ∈ Finset.range (K + 1), (1 : ℝ) / ((2 * (m + 1) + 1 : ℝ) ^ 2) =
          (1 / 9 : ℝ) + ∑ m ∈ Finset.Ico 1 (K + 1), (1 : ℝ) / ((2 * (m + 1) + 1 : ℝ) ^ 2) := by
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (Nat.zero_le K)), Finset.sum_range_one]
        norm_num
      rw [hsplit]
      have hle_ico : ∑ m ∈ Finset.Ico 1 (K + 1), (1 : ℝ) / ((2 * (m + 1) + 1 : ℝ) ^ 2) ≤
          ∑ m ∈ Finset.Ico 1 (K + 1), (1 / 2 : ℝ) * (1 / (2 * (m : ℝ) + 1) - 1 / (2 * (m : ℝ) + 3)) :=
        Finset.sum_le_sum fun m hm => hterm m (Finset.mem_Ico.mp hm).1
      rw [htel K] at hle_ico
      have hpos_last : (0 : ℝ) ≤ 1 / (2 * (K : ℝ) + 3) := by positivity
      linarith
  exact le_of_tendsto hsum_lhs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpartial)

lemma norm_L_func_two_sub_one_le (k : Fin 4) (t : ℝ) :
    ‖L_func k ((2 : ℂ) + (t : ℂ) * I) - 1‖ ≤ 5 / 18 := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 2 := by simp [s]
  have hs1 : 1 < s.re := by linarith
  rw [L_func_eq_LSeries k hs1]
  have hsumm := LSeriesSummable_chiVal k hs1
  have hsub : LSeries (fun n => (chiVal k n : ℂ)) s - 1 =
      ∑' n : ℕ, LSeries.term (fun j => (chiVal k j : ℂ)) s (n + 2) := by
    unfold LSeries
    have h1 := hsumm.sum_add_tsum_nat_add 2
    have h01 : ∑ i ∈ Finset.range 2, LSeries.term (fun j => (chiVal k j : ℂ)) s i = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hc1 : chiVal k 1 = 1 := by fin_cases k <;> rfl
      simp [LSeries.term, hc1]
    rw [h01] at h1
    linear_combination -h1
  rw [hsub]
  have hsum_tail : Summable (fun n : ℕ => LSeries.term (fun j => (chiVal k j : ℂ)) s (n + 2)) :=
    (summable_nat_add_iff 2).mpr hsumm
  have hsum_odd : Summable (fun m : ℕ => (1 : ℝ) / ((2 * (m + 1) + 1 : ℝ) ^ 2)) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num)
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h.comp_injective Nat.succ_injective)
    simp only [Function.comp_apply, Real.rpow_two, one_div]
    refine inv_anti₀ (by positivity) ?_
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast; nlinarith
  have hle_part : ∀ N : ℕ, ‖∑ n ∈ Finset.range (2 * N), LSeries.term (fun j => (chiVal k j : ℂ)) s (n + 2)‖ ≤
      ∑ m ∈ Finset.range N, (1 : ℝ) / ((2 * (m + 1) + 1 : ℝ) ^ 2) := by
    intro N
    induction N with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have heven : LSeries.term (fun j => (chiVal k j : ℂ)) s (2 * M + 2) = 0 := by
        rw [LSeries.term_of_ne_zero (by omega)]
        have hc : chiVal k (2 * M + 2) = 0 := by
          unfold chiVal; simp
        rw [hc]; simp
      have hodd : ‖LSeries.term (fun j => (chiVal k j : ℂ)) s (2 * M + 1 + 2)‖ ≤
          (1 : ℝ) / ((2 * (M + 1) + 1 : ℝ) ^ 2) := by
        rw [LSeries.term_of_ne_zero (by omega), norm_div]
        have hpos : (0 : ℝ) < ((2 * M + 1 + 2 : ℕ) : ℝ) := by positivity
        have hcast : ((2 * M + 1 + 2 : ℕ) : ℂ) ^ s = (((2 * M + 1 + 2 : ℕ) : ℝ) : ℂ) ^ s := by push_cast; rfl
        rw [hcast, norm_ofReal_cpow hpos, hs_re, Real.rpow_two]
        have h1 : ‖(chiVal k (2 * M + 1 + 2) : ℂ)‖ ≤ 1 := chiVal_norm_le_one k _
        have heq_n : ((2 * M + 1 + 2 : ℕ) : ℝ) = 2 * ((M : ℝ) + 1) + 1 := by push_cast; ring
        rw [heq_n]
        exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
      rw [heven, add_zero]
      exact le_trans (norm_add_le _ _) (add_le_add ih hodd)
  have ht1 : Filter.Tendsto (fun N : ℕ => ‖∑ n ∈ Finset.range (2 * N), LSeries.term (fun j => (chiVal k j : ℂ)) s (n + 2)‖)
      Filter.atTop (nhds ‖∑' n : ℕ, LSeries.term (fun j => (chiVal k j : ℂ)) s (n + 2)‖) :=
    (hsum_tail.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)).norm
  have ht2 : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, (1 : ℝ) / ((2 * (m + 1) + 1 : ℝ) ^ 2))
      Filter.atTop (nhds (∑' m : ℕ, (1 : ℝ) / ((2 * (m + 1) + 1 : ℝ) ^ 2))) :=
    hsum_odd.hasSum.tendsto_sum_nat
  exact le_trans (le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall hle_part)) sum_odd_inv_sq_tail_le

lemma L_func_two_re_pos (k : Fin 4) (t : ℝ) : 0 < (L_func k ((2 : ℂ) + (t : ℂ) * I)).re := by
  have h := norm_L_func_two_sub_one_le k t
  have hre : |(L_func k ((2 : ℂ) + (t : ℂ) * I) - 1).re| ≤ ‖L_func k ((2 : ℂ) + (t : ℂ) * I) - 1‖ :=
    Complex.abs_re_le_norm _
  simp only [Complex.sub_re, Complex.one_re] at hre
  rw [abs_le] at hre
  linarith

lemma g0_func_two_re_pos (t : ℝ) : 0 < (g0_func ((2 : ℂ) + (t : ℂ) * I)).re := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s] at this
  have hsm1 : s ≠ -1 := by intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
  rw [g0_func_eq hs1 hsm1]
  set q : ℂ := (s - 1) / (s + 1)
  set δ : ℂ := L_func 0 s - 1
  have hL : L_func 0 s = 1 + δ := by dsimp [δ]; ring
  rw [hL, mul_add, mul_one, Complex.add_re]
  have hδ : ‖δ‖ ≤ 5 / 18 := norm_L_func_two_sub_one_le 0 t
  have hden : (0 : ℝ) < 9 + t ^ 2 := by positivity
  have hq_re : q.re = (3 + t ^ 2) / (9 + t ^ 2) := by
    have hsp : s + 1 = (3 : ℂ) + (t : ℂ) * I := by dsimp [s]; ring
    have hsm : s - 1 = (1 : ℂ) + (t : ℂ) * I := by dsimp [s]; ring
    dsimp [q]; rw [hsp, hsm, Complex.div_re]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im]
    ring
  have hq_norm_sq : ‖q‖ ^ 2 = (1 + t ^ 2) / (9 + t ^ 2) := by
    have hsp : s + 1 = (3 : ℂ) + (t : ℂ) * I := by dsimp [s]; ring
    have hsm : s - 1 = (1 : ℂ) + (t : ℂ) * I := by dsimp [s]; ring
    dsimp [q]; rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, hsp, hsm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im]
    ring
  have hqδ : |(q * δ).re| ≤ ‖q‖ * (5 / 18) := by
    calc |(q * δ).re| ≤ ‖q * δ‖ := Complex.abs_re_le_norm _
      _ = ‖q‖ * ‖δ‖ := norm_mul q δ
      _ ≤ ‖q‖ * (5 / 18) := mul_le_mul_of_nonneg_left hδ (norm_nonneg q)
  have hlt : ‖q‖ * (5 / 18) < q.re := by
    have hq_re_pos : 0 < q.re := by rw [hq_re]; positivity
    have hsq_lt : (‖q‖ * (5 / 18)) ^ 2 < q.re ^ 2 := by
      rw [mul_pow, hq_norm_sq, hq_re, div_pow (3 + t ^ 2)]
      have h1 : (1 + t ^ 2) / (9 + t ^ 2) * (5 / 18 : ℝ) ^ 2 = ((1 + t ^ 2) * (9 + t ^ 2) * (25 / 324)) / (9 + t ^ 2) ^ 2 := by
        field_simp [hden.ne']; ring
      rw [h1]
      refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hden)
      nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    nlinarith [norm_nonneg q]
  linarith [(abs_le.mp hqδ).1]

-- ### 6. Second-Derivative `M2` Bounds (`M = 2` for `|t| ≤ 12`, `M = 8` for `|t| ≤ 40`)

lemma log_le_31 : Real.log 31 < 347 / 100 := by
  have h1 : Real.log 31 < Real.log 32 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  linarith [log_two_lt_bound]

private lemma norm_H_em4_reg_M3_prep {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 12) :
    Real.log ((8 * 3 + r : ℕ) : ℝ) ≤ 347 / 100 ∧
    ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 124 / 1000 ∧
    ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 50 / 10000 ∧
    ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 80 / 10000000 ∧
    (8 * (3 : ℝ)) ^ (-s.re) ≤ 127 / 1000 ∧
    ‖s‖ ≤ 122 / 10 ∧ ‖s + 1‖ ≤ 124 / 10 ∧
    ‖P4 s‖ ≤ 25200 ∧ ‖P4_d1 s‖ ≤ 8200 ∧ ‖P4_d2 s‖ ≤ 1950 ∧
    ‖s * (s + 1) * (s + 2)‖ ≤ 1925 ∧ ‖3 * s ^ 2 + 6 * s + 2‖ ≤ 525 ∧
    (8 * (3 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3) ≤ (80 / 10000000) / (73 / 20) ∧
    ‖B4_int r 3 0 s‖ ≤ (1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20)) ∧
    ‖B4_int r 3 1 s‖ ≤ (1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20)) * (347 / 100 + 20 / 73) ∧
    ‖B4_int r 3 2 s‖ ≤ (1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20)) *
      ((347 / 100) ^ 2 + 2 * (347 / 100) * (20 / 73) + 2 * (20 / 73) ^ 2) := by
  have hs3 : -3 < s.re := by linarith
  have h24pow : (24 : ℝ) ^ (-(13 : ℝ) / 20) ≤ 127 / 1000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25pow0 : (25 : ℝ) ^ (-(13 : ℝ) / 20) ≤ 124 / 1000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25pow1 : (25 : ℝ) ^ (-(33 : ℝ) / 20) ≤ 50 / 10000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25pow3 : (25 : ℝ) ^ (-(73 : ℝ) / 20) ≤ 80 / 10000000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hBge : (25 : ℝ) ≤ (8 * 3 + r : ℕ) := by exact_mod_cast (show 25 ≤ 8 * 3 + r by omega)
  have hBle : ((8 * 3 + r : ℕ) : ℝ) ≤ 31 := by exact_mod_cast (show 8 * 3 + r ≤ 31 by omega)
  have hlogB : Real.log ((8 * 3 + r : ℕ) : ℝ) ≤ 347 / 100 :=
    le_trans (Real.log_le_log (by linarith) hBle) log_le_31.le
  have hlogB_nn : 0 ≤ Real.log ((8 * 3 + r : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_eq : Real.log (8 * (3 : ℝ) + (r : ℝ)) = Real.log ((8 * 3 + r : ℕ) : ℝ) := by congr 1; push_cast; ring
  have hBpow0 : ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 124 / 1000 := by
    have hcast : (((8 * 3 + r : ℕ) : ℂ) ^ (-s)) = ((((8 * 3 + r : ℕ) : ℝ) : ℂ) ^ (-s)) := by push_cast; rfl
    rw [hcast, norm_ofReal_cpow (by linarith)]; simp only [neg_re]
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hBge (by linarith))
      (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h25pow0)
  have hBpow1 : ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 50 / 10000 := by
    have hcast : (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1)) = ((((8 * 3 + r : ℕ) : ℝ) : ℂ) ^ (-s - 1)) := by push_cast; rfl
    rw [hcast, norm_ofReal_cpow (by linarith)]
    have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
    rw [hre]
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hBge (by linarith))
      (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h25pow1)
  have hBpow3 : ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 80 / 10000000 := by
    have hcast : (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3)) = ((((8 * 3 + r : ℕ) : ℝ) : ℂ) ^ (-s - 3)) := by push_cast; rfl
    rw [hcast, norm_ofReal_cpow (by linarith)]
    have hre : (-s - 3 : ℂ).re = -s.re - 3 := by simp
    rw [hre]
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hBge (by linarith))
      (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h25pow3)
  have hpow24 : (8 * (3 : ℝ)) ^ (-s.re) ≤ 127 / 1000 := by
    rw [show (8 * (3 : ℝ)) = 24 by norm_num]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h24pow
  have hn0 : ‖s‖ ≤ 122 / 10 := by
    simpa using norm_add_nat_le (a := 0) (by linarith) hre2 le_rfl him (by norm_num) (by norm_num) (by norm_num)
  have hn1 : ‖s + 1‖ ≤ 124 / 10 := by
    simpa using norm_add_nat_le (a := 1) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hn2 : ‖s + 2‖ ≤ 127 / 10 := by
    simpa using norm_add_nat_le (a := 2) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hn3 : ‖s + 3‖ ≤ 131 / 10 := by
    simpa using norm_add_nat_le (a := 3) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hP0 : ‖P4 s‖ ≤ 25200 := by
    unfold P4; simp only [norm_mul]
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (122/10)*(124/10)*(127/10)*(131/10) := by gcongr
      _ ≤ 25200 := by norm_num
  have hP1 : ‖P4_d1 s‖ ≤ 8200 := by
    unfold P4_d1
    have htri := norm_add4_le ((s + 1) * (s + 2) * (s + 3)) (s * (s + 2) * (s + 3))
      (s * (s + 1) * (s + 3)) (s * (s + 1) * (s + 2))
    simp only [norm_mul] at htri
    have x1 : ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (124/10)*(127/10)*(131/10) := by gcongr
    have x2 : ‖s‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (122/10)*(127/10)*(131/10) := by gcongr
    have x3 : ‖s‖ * ‖s + 1‖ * ‖s + 3‖ ≤ (122/10)*(124/10)*(131/10) := by gcongr
    have x4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ (122/10)*(124/10)*(127/10) := by gcongr
    linarith [htri, x1, x2, x3, x4]
  have hP2 : ‖P4_d2 s‖ ≤ 1950 := by
    unfold P4_d2; rw [norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have htri : ‖(s + 2) * (s + 3) + (s + 1) * (s + 3) + (s + 1) * (s + 2) + s * (s + 3) + s * (s + 2) + s * (s + 1)‖ ≤
        ‖s + 2‖ * ‖s + 3‖ + ‖s + 1‖ * ‖s + 3‖ + ‖s + 1‖ * ‖s + 2‖ + ‖s‖ * ‖s + 3‖ + ‖s‖ * ‖s + 2‖ + ‖s‖ * ‖s + 1‖ := by
      simp only [← norm_mul]
      exact le_trans (norm_add_le _ _) (add_le_add
        (le_trans (norm_add_le _ _) (add_le_add
          (le_trans (norm_add_le _ _) (add_le_add
            (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    have x1 : ‖s + 2‖ * ‖s + 3‖ ≤ (127/10)*(131/10) := by gcongr
    have x2 : ‖s + 1‖ * ‖s + 3‖ ≤ (124/10)*(131/10) := by gcongr
    have x3 : ‖s + 1‖ * ‖s + 2‖ ≤ (124/10)*(127/10) := by gcongr
    have x4 : ‖s‖ * ‖s + 3‖ ≤ (122/10)*(131/10) := by gcongr
    have x5 : ‖s‖ * ‖s + 2‖ ≤ (122/10)*(127/10) := by gcongr
    have x6 : ‖s‖ * ‖s + 1‖ ≤ (122/10)*(124/10) := by gcongr
    linarith [htri, x1, x2, x3, x4, x5, x6]
  have hP3 : ‖s * (s + 1) * (s + 2)‖ ≤ 1925 := by
    simp only [norm_mul]
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ (122/10)*(124/10)*(127/10) := by gcongr
      _ ≤ 1925 := by norm_num
  have hP3' : ‖3 * s ^ 2 + 6 * s + 2‖ ≤ 525 := by
    have h1 : 3 * s ^ 2 + 6 * s + 2 = (s + 1) * (s + 2) + s * (s + 2) + s * (s + 1) := by ring
    rw [h1]
    have htri := norm_add3_le ((s + 1) * (s + 2)) (s * (s + 2)) (s * (s + 1))
    simp only [norm_mul] at htri
    have x1 : ‖s + 1‖ * ‖s + 2‖ ≤ (124/10)*(127/10) := by gcongr
    have x2 : ‖s‖ * ‖s + 2‖ ≤ (122/10)*(127/10) := by gcongr
    have x3 : ‖s‖ * ‖s + 1‖ ≤ (122/10)*(124/10) := by gcongr
    linarith [htri, x1, x2, x3]
  have hb25 : (8 * (3 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3) ≤ (80 / 10000000) / (73 / 20) := by
    have hge : (25 : ℝ) ≤ 8 * (3 : ℝ) + (r : ℝ) := by exact_mod_cast (show 25 ≤ 8 * 3 + r by omega)
    have hpow : (8 * (3 : ℝ) + (r : ℝ)) ^ (-s.re - 3) ≤ (25 : ℝ) ^ (-(73 : ℝ) / 20) :=
      le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by linarith))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    exact div_le_div₀ (by positivity) (le_trans hpow h25pow3) (by norm_num) (by linarith)
  have hinv : 1 / (s.re + 3) ≤ 20 / 73 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hB0 : ‖B4_int r 3 0 s‖ ≤ (1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20)) := by
    refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_0 r 3 (by omega) hs3) ?_
    rw [mul30_div8_eq]
    exact mul_le_mul_of_nonneg_left hb25 (by norm_num)
  have hB1 : ‖B4_int r 3 1 s‖ ≤ (1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20)) * (347 / 100 + 20 / 73) := by
    refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_1 r 3 (by omega) hs3) ?_
    rw [hlog_eq, mul30_div8_eq]
    have hnn1 : 0 ≤ Real.log ((8 * 3 + r : ℕ) : ℝ) + 1 / (s.re + 3) := add_nonneg hlogB_nn (by positivity)
    have hnn2 : 0 ≤ (1 / 240 : ℝ) * ((8 * (3 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := by positivity
    gcongr
  have hB2 : ‖B4_int r 3 2 s‖ ≤ (1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20)) *
      ((347 / 100) ^ 2 + 2 * (347 / 100) * (20 / 73) + 2 * (20 / 73) ^ 2) := by
    refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_2 r 3 (by omega) hs3) ?_
    rw [hlog_eq, mul30_div8_eq,
      show 2 * Real.log ((8 * 3 + r : ℕ) : ℝ) / (s.re + 3) = 2 * Real.log ((8 * 3 + r : ℕ) : ℝ) * (1 / (s.re + 3)) by ring,
      show (2 : ℝ) / (s.re + 3) ^ 2 = 2 * (1 / (s.re + 3)) ^ 2 by rw [one_div_pow]; ring]
    have hnn1 : 0 ≤ (Real.log ((8 * 3 + r : ℕ) : ℝ)) ^ 2 + 2 * Real.log ((8 * 3 + r : ℕ) : ℝ) * (1 / (s.re + 3)) + 2 * (1 / (s.re + 3)) ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 / 240 : ℝ) * ((8 * (3 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := by positivity
    gcongr
  exact ⟨hlogB, hBpow0, hBpow1, hBpow3, hpow24, hn0, hn1, hP0, hP1, hP2, hP3, hP3', hb25, hB0, hB1, hB2⟩

private lemma norm_H_em4_reg_M3_d0 {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 12) :
    ‖H_em4_reg r 3 s‖ ≤ 3 + (r : ℝ) / 60 + 2 / 10 := by
  obtain ⟨_, hBpow0, hBpow1, hBpow3, hpow24, hn0, _, hP0, _, _, hP3, _, hb25, _, _, _⟩ :=
    norm_H_em4_reg_M3_prep hr1 hr7 hre1 hre2 him
  have hs3 : -3 < s.re := by linarith
  have hs0 : 0 ≤ s.re := by linarith
  have hc32 : ‖(32 / 45 : ℂ)‖ = 32 / 45 := by
    rw [show (32 / 45 : ℂ) = ((32 / 45 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  unfold H_em4_reg
  have hfin : ‖∑ k ∈ Finset.range 3, (((8 * k + r : ℕ) : ℂ) ^ (-s))‖ ≤ 3 := by
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ k ∈ Finset.range 3, ‖(((8 * k + r : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ _k ∈ Finset.range 3, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hn1 : (1 : ℝ) ≤ (8 * k + r : ℕ) := by exact_mod_cast (show 1 ≤ 8 * k + r by omega)
          have hcast : (((8 * k + r : ℕ) : ℂ) ^ (-s)) = ((((8 * k + r : ℕ) : ℝ) : ℂ) ^ (-s)) := by push_cast; rfl
          rw [hcast, norm_ofReal_cpow (by linarith)]; simp only [neg_re]
          exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      _ = 3 := by simp
  have hpf : ‖poleFree r 3 s‖ ≤ (r : ℝ) / 60 := by
    rw [← poleFreeLogPow_zero]
    have h := norm_poleFreeLogPow_le r 3 0 (by omega) hs0
    simp only [pow_zero, mul_one, Nat.cast_ofNat] at h
    calc ‖poleFreeLogPow r 3 0 s‖ ≤ ((r : ℝ) / 8) * (8 * (3 : ℝ)) ^ (-s.re) := h
      _ ≤ ((r : ℝ) / 8) * (127 / 1000) := by gcongr
      _ ≤ (r : ℝ) / 60 := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
  have ht2 : ‖(1 / 2 : ℂ) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 65 / 1000 := by
    rw [norm_mul, hc12]; linarith
  have ht3 : ‖((8 : ℂ) * s / 12) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 45 / 1000 := by
    rw [show ((8 : ℂ) * s / 12) = (2 / 3 : ℂ) * s by ring, norm_mul, norm_mul, hc23]
    calc (2 / 3 : ℝ) * ‖s‖ * ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1))‖
        ≤ (2 / 3) * (122 / 10) * (50 / 10000) := by gcongr
      _ ≤ 45 / 1000 := by norm_num
  have ht4 : ‖((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 15 / 1000 := by
    rw [show ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) = (32 / 45 : ℂ) * (s * (s + 1) * (s + 2)) by ring,
      norm_mul, norm_mul, hc32]
    calc (32 / 45 : ℝ) * ‖s * (s + 1) * (s + 2)‖ * ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3))‖
        ≤ (32 / 45) * 1925 * (80 / 10000000) := by gcongr
      _ ≤ 15 / 1000 := by norm_num
  have hrem : ‖H_em4_rem r 3 s‖ ≤ 45 / 1000 := by
    have h := norm_H_em4_rem_le r 3 (by omega) hs3
    simp only [Nat.cast_ofNat] at h
    have hP : ‖s * (s + 1) * (s + 2) * (s + 3)‖ ≤ 25200 := hP0
    calc ‖H_em4_rem r 3 s‖
        ≤ ((512 : ℝ) / 720) * ‖s * (s + 1) * (s + 2) * (s + 3)‖ *
            ((8 * (3 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := h
      _ ≤ ((512 : ℝ) / 720) * 25200 * ((80 / 10000000) / (73 / 20)) := by gcongr
      _ ≤ 45 / 1000 := by norm_num
  have htri := norm_add_le
    ((∑ k ∈ Finset.range 3, (((8 * k + r : ℕ) : ℂ) ^ (-s))) + poleFree r 3 s +
      (1 / 2 : ℂ) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s)) +
      ((8 : ℂ) * s / 12) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1)) -
      ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3)))
    (H_em4_rem r 3 s)
  have htri2 := norm_sub_le
    ((∑ k ∈ Finset.range 3, (((8 * k + r : ℕ) : ℂ) ^ (-s))) + poleFree r 3 s +
      (1 / 2 : ℂ) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s)) +
      ((8 : ℂ) * s / 12) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1)))
    (((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3)))
  have htri3 := norm_add4_le
    (∑ k ∈ Finset.range 3, (((8 * k + r : ℕ) : ℂ) ^ (-s))) (poleFree r 3 s)
    ((1 / 2 : ℂ) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s)))
    (((8 : ℂ) * s / 12) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1)))
  linarith [htri, htri2, htri3, hfin, hpf, ht2, ht3, ht4, hrem]

private lemma norm_H_em4_reg_M3_d1 {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 12) :
    ‖H_em4_reg_d1 r 3 s‖ ≤ (if r = 1 then 2 * (57 / 100) else 3 * (57 / 100)) + (r : ℝ) / 18 + 6 / 10 := by
  obtain ⟨hlogB, hBpow0, hBpow1, hBpow3, hpow24, hn0, _, hP0, hP1, _, hP3, hP3', _, hB0, hB1, _⟩ :=
    norm_H_em4_reg_M3_prep hr1 hr7 hre1 hre2 him
  have hs0 : 0 ≤ s.re := by linarith
  have hBge : (25 : ℝ) ≤ (8 * 3 + r : ℕ) := by exact_mod_cast (show 25 ≤ 8 * 3 + r by omega)
  have hlogB_nn : 0 ≤ Real.log ((8 * 3 + r : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_eq : Real.log (8 * (3 : ℝ) + (r : ℝ)) = Real.log ((8 * 3 + r : ℕ) : ℝ) := by congr 1; push_cast; ring
  have hc4096 : ‖(4096 : ℂ) / 24‖ = 4096 / 24 := by
    rw [show (4096 : ℂ) / 24 = ((4096 / 24 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc32 : ‖(32 / 45 : ℂ)‖ = 32 / 45 := by
    rw [show (32 / 45 : ℂ) = ((32 / 45 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  unfold H_em4_reg_d1
  have hterm1 : ∀ n : ℕ, 1 ≤ n → ‖(-(Real.log (n : ℕ) : ℂ)) * (((n : ℕ) : ℂ) ^ (-s))‖ ≤ 57 / 100 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcast : ((n : ℕ) : ℂ) ^ (-s) = (((n : ℝ) : ℂ) ^ (-s)) := by push_cast; rfl
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hn1), hcast, norm_ofReal_cpow (by linarith)]
    simp only [neg_re]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (Real.log_nonneg hn1))
      (log_mul_rpow_sig0_le hn1)
  have hfin : ‖∑ k ∈ Finset.range 3, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))‖ ≤
      if r = 1 then 2 * (57 / 100) else 3 * (57 / 100) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    split_ifs with h1
    · subst h1
      simp only [mul_zero, zero_add, Nat.cast_one, Real.log_one, Complex.ofReal_zero, neg_zero, zero_mul, zero_add]
      exact le_trans (norm_add_le _ _) (by
        have ha := hterm1 (8 * 1 + 1) (by omega)
        have hb := hterm1 (8 * 2 + 1) (by omega)
        linarith)
    · exact le_trans (norm_add3_le _ _ _) (by
        have ha := hterm1 (8 * 0 + r) (by omega)
        have hb := hterm1 (8 * 1 + r) (by omega)
        have hc := hterm1 (8 * 2 + r) (by omega)
        linarith)
  have hpf : ‖poleFreeLogPow r 3 1 s‖ ≤ (r : ℝ) / 18 := by
    have h := norm_poleFreeLogPow_le r 3 1 (by omega) hs0
    simp only [pow_one, Nat.cast_ofNat] at h
    rw [hlog_eq] at h
    calc ‖poleFreeLogPow r 3 1 s‖
        ≤ ((r : ℝ) / 8) * Real.log ((8 * 3 + r : ℕ) : ℝ) * (8 * (3 : ℝ)) ^ (-s.re) := h
      _ ≤ ((r : ℝ) / 8) * (347 / 100) * (127 / 1000) := by gcongr
      _ ≤ (r : ℝ) / 18 := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
  have ht2 : ‖(1 / 2 : ℂ) * (-(Real.log (8 * 3 + r : ℕ) : ℂ)) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 22 / 100 := by
    rw [norm_mul, norm_mul, hc12, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
    calc (1 / 2 : ℝ) * Real.log ((8 * 3 + r : ℕ) : ℝ) * ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s))‖
        ≤ (1 / 2) * (347 / 100) * (124 / 1000) := by gcongr
      _ ≤ 22 / 100 := by norm_num
  have ht3 : ‖((2 / 3 : ℂ) * (1 - s * (Real.log (8 * 3 + r : ℕ) : ℂ))) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 15 / 100 := by
    rw [norm_mul, norm_mul, hc23]
    have hmid : ‖(1 : ℂ) - s * (Real.log (8 * 3 + r : ℕ) : ℂ)‖ ≤ 44 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      calc 1 + ‖s‖ * Real.log ((8 * 3 + r : ℕ) : ℝ) ≤ 1 + (122 / 10) * (347 / 100) := by gcongr
        _ ≤ 44 := by norm_num
    calc (2 / 3 : ℝ) * ‖(1 : ℂ) - s * (Real.log (8 * 3 + r : ℕ) : ℂ)‖ * ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1))‖
        ≤ (2 / 3) * 44 * (50 / 10000) := by gcongr
      _ ≤ 15 / 100 := by norm_num
  have ht4 : ‖((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 3 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 5 / 100 := by
    rw [norm_mul, norm_mul, hc32]
    have hmid : ‖(3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 3 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2))‖ ≤ 7300 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      calc ‖3 * s ^ 2 + 6 * s + 2‖ + Real.log ((8 * 3 + r : ℕ) : ℝ) * ‖s * (s + 1) * (s + 2)‖
          ≤ 525 + (347 / 100) * 1925 := by gcongr
        _ ≤ 7300 := by norm_num
    calc (32 / 45 : ℝ) * ‖(3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 3 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2))‖ *
          ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3))‖
        ≤ (32 / 45) * 7300 * (80 / 10000000) := by gcongr
      _ ≤ 5 / 100 := by norm_num
  have hrem1 : ‖H_em4_rem_d1 r 3 s‖ ≤ 18 / 100 := by
    unfold H_em4_rem_d1; rw [norm_mul, norm_neg, hc4096]
    have htri : ‖P4_d1 s * B4_int r 3 0 s + P4 s * B4_int r 3 1 s‖ ≤
        8200 * ((1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20))) +
        25200 * ((1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20)) * (347 / 100 + 20 / 73)) := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul]; gcongr
    calc (4096 / 24 : ℝ) * ‖P4_d1 s * B4_int r 3 0 s + P4 s * B4_int r 3 1 s‖
        ≤ (4096 / 24 : ℝ) * (8200 * ((1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20))) +
            25200 * ((1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20)) * (347 / 100 + 20 / 73))) := by gcongr
      _ ≤ 18 / 100 := by norm_num
  have htri := norm_add_le
    ((∑ k ∈ Finset.range 3, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      poleFreeLogPow r 3 1 s +
      (1 / 2 : ℂ) * (-(Real.log (8 * 3 + r : ℕ) : ℂ)) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (1 - s * (Real.log (8 * 3 + r : ℕ) : ℂ))) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1)) -
      ((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 3 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3)))
    (H_em4_rem_d1 r 3 s)
  have htri2 := norm_sub_le
    ((∑ k ∈ Finset.range 3, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      poleFreeLogPow r 3 1 s +
      (1 / 2 : ℂ) * (-(Real.log (8 * 3 + r : ℕ) : ℂ)) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (1 - s * (Real.log (8 * 3 + r : ℕ) : ℂ))) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1)))
    (((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 3 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3)))
  have htri3 := norm_add4_le
    (∑ k ∈ Finset.range 3, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s)))
    (poleFreeLogPow r 3 1 s)
    ((1 / 2 : ℂ) * (-(Real.log (8 * 3 + r : ℕ) : ℂ)) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s)))
    (((2 / 3 : ℂ) * (1 - s * (Real.log (8 * 3 + r : ℕ) : ℂ))) * (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1)))
  linarith [htri, htri2, htri3, hfin, hpf, ht2, ht3, ht4, hrem1]

private lemma norm_H_em4_reg_M3_d2 {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 12) :
    ‖H_em4_reg_d2 r 3 s‖ ≤ (if r = 1 then 2 * (129 / 100) else 3 * (129 / 100)) + (r : ℝ) * (192 / 1000) + 208 / 100 := by
  obtain ⟨hlogB, hBpow0, hBpow1, hBpow3, hpow24, hn0, hn1, hP0, hP1, hP2, hP3, hP3', _, hB0, hB1, hB2⟩ :=
    norm_H_em4_reg_M3_prep hr1 hr7 hre1 hre2 him
  have hs0 : 0 ≤ s.re := by linarith
  have hBge : (25 : ℝ) ≤ (8 * 3 + r : ℕ) := by exact_mod_cast (show 25 ≤ 8 * 3 + r by omega)
  have hlogB_nn : 0 ≤ Real.log ((8 * 3 + r : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_eq : Real.log (8 * (3 : ℝ) + (r : ℝ)) = Real.log ((8 * 3 + r : ℕ) : ℝ) := by congr 1; push_cast; ring
  have hc4096 : ‖(4096 : ℂ) / 24‖ = 4096 / 24 := by
    rw [show (4096 : ℂ) / 24 = ((4096 / 24 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc32 : ‖(32 / 45 : ℂ)‖ = 32 / 45 := by
    rw [show (32 / 45 : ℂ) = ((32 / 45 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  unfold H_em4_reg_d2
  have hterm2 : ∀ n : ℕ, 1 ≤ n → ‖(-(Real.log (n : ℕ) : ℂ)) ^ 2 * (((n : ℕ) : ℂ) ^ (-s))‖ ≤ 129 / 100 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcast : ((n : ℕ) : ℂ) ^ (-s) = (((n : ℝ) : ℂ) ^ (-s)) := by push_cast; rfl
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hn1), hcast, norm_ofReal_cpow (by linarith)]
    simp only [neg_re]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (sq_nonneg _))
      (log_sq_mul_rpow_sig0_le hn1)
  have hfin : ‖∑ k ∈ Finset.range 3, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))‖ ≤
      if r = 1 then 2 * (129 / 100) else 3 * (129 / 100) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    split_ifs with h1
    · subst h1
      simp only [mul_zero, zero_add, Nat.cast_one, Real.log_one, Complex.ofReal_zero, neg_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
      exact le_trans (norm_add_le _ _) (by
        have ha := hterm2 (8 * 1 + 1) (by omega)
        have hb := hterm2 (8 * 2 + 1) (by omega)
        linarith)
    · exact le_trans (norm_add3_le _ _ _) (by
        have ha := hterm2 (8 * 0 + r) (by omega)
        have hb := hterm2 (8 * 1 + r) (by omega)
        have hc := hterm2 (8 * 2 + r) (by omega)
        linarith)
  have hpf : ‖poleFreeLogPow r 3 2 s‖ ≤ (r : ℝ) * (192 / 1000) := by
    have h := norm_poleFreeLogPow_le r 3 2 (by omega) hs0
    simp only [Nat.cast_ofNat] at h
    rw [hlog_eq] at h
    calc ‖poleFreeLogPow r 3 2 s‖
        ≤ ((r : ℝ) / 8) * (Real.log ((8 * 3 + r : ℕ) : ℝ)) ^ 2 * (8 * (3 : ℝ)) ^ (-s.re) := h
      _ ≤ ((r : ℝ) / 8) * (347 / 100) ^ 2 * (127 / 1000) := by gcongr
      _ ≤ (r : ℝ) * (192 / 1000) := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
  have ht2 : ‖(1 / 2 : ℂ) * (-(Real.log (8 * 3 + r : ℕ) : ℂ)) ^ 2 * (((8 * 3 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 747 / 1000 := by
    rw [norm_mul, norm_mul, hc12, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
    calc (1 / 2 : ℝ) * (Real.log ((8 * 3 + r : ℕ) : ℝ)) ^ 2 * ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s))‖
        ≤ (1 / 2) * (347 / 100) ^ 2 * (124 / 1000) := by gcongr
      _ ≤ 747 / 1000 := by norm_num
  have ht3 : ‖((2 / 3 : ℂ) * (-2 * (Real.log (8 * 3 + r : ℕ) : ℂ) + s * (Real.log (8 * 3 + r : ℕ) : ℂ) ^ 2)) *
        (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 514 / 1000 := by
    rw [norm_mul, norm_mul, hc23]
    have hmid : ‖-2 * (Real.log (8 * 3 + r : ℕ) : ℂ) + s * (Real.log (8 * 3 + r : ℕ) : ℂ) ^ 2‖ ≤ 154 := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      calc 2 * Real.log ((8 * 3 + r : ℕ) : ℝ) + ‖s‖ * (Real.log ((8 * 3 + r : ℕ) : ℝ)) ^ 2
          ≤ 2 * (347 / 100) + (122 / 10) * (347 / 100) ^ 2 := by gcongr
        _ ≤ 154 := by norm_num
    calc (2 / 3 : ℝ) * ‖-2 * (Real.log (8 * 3 + r : ℕ) : ℂ) + s * (Real.log (8 * 3 + r : ℕ) : ℂ) ^ 2‖ *
          ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1))‖
        ≤ (2 / 3) * 154 * (50 / 10000) := by gcongr
      _ ≤ 514 / 1000 := by norm_num
  have ht4 : ‖((32 / 45 : ℂ) * ((6 * s + 6) - 2 * (Real.log (8 * 3 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
        (Real.log (8 * 3 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2)))) *
        (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 154 / 1000 := by
    rw [norm_mul, norm_mul, hc32]
    have ha : ‖6 * s + 6‖ ≤ 80 := by
      rw [show (6 * s + 6 : ℂ) = 6 * (s + 1) by ring, norm_mul]; norm_num; linarith
    have hmid : ‖(6 * s + 6) - 2 * (Real.log (8 * 3 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
          (Real.log (8 * 3 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2))‖ ≤ 27000 := by
      refine le_trans (norm_add_le _ _) ?_
      refine le_trans (add_le_add (norm_sub_le _ _) le_rfl) ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      calc ‖6 * s + 6‖ + 2 * Real.log ((8 * 3 + r : ℕ) : ℝ) * ‖3 * s ^ 2 + 6 * s + 2‖ +
            (Real.log ((8 * 3 + r : ℕ) : ℝ)) ^ 2 * ‖s * (s + 1) * (s + 2)‖
          ≤ 80 + 2 * (347 / 100) * 525 + (347 / 100) ^ 2 * 1925 := by gcongr
        _ ≤ 27000 := by norm_num
    calc (32 / 45 : ℝ) * ‖(6 * s + 6) - 2 * (Real.log (8 * 3 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
          (Real.log (8 * 3 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2))‖ * ‖(((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3))‖
        ≤ (32 / 45) * 27000 * (80 / 10000000) := by gcongr
      _ ≤ 154 / 1000 := by norm_num
  have hrem2 : ‖H_em4_rem_d2 r 3 s‖ ≤ 660 / 1000 := by
    unfold H_em4_rem_d2; rw [norm_mul, norm_neg, hc4096]
    have htri : ‖P4_d2 s * B4_int r 3 0 s + 2 * P4_d1 s * B4_int r 3 1 s + P4 s * B4_int r 3 2 s‖ ≤
        1950 * ((1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20))) +
        2 * 8200 * ((1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20)) * (347 / 100 + 20 / 73)) +
        25200 * ((1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20)) * ((347 / 100) ^ 2 + 2 * (347 / 100) * (20 / 73) + 2 * (20 / 73) ^ 2)) := by
      refine le_trans (norm_add3_le _ _ _) ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]; gcongr
    calc (4096 / 24 : ℝ) * ‖P4_d2 s * B4_int r 3 0 s + 2 * P4_d1 s * B4_int r 3 1 s + P4 s * B4_int r 3 2 s‖
        ≤ (4096 / 24 : ℝ) * (1950 * ((1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20))) +
            2 * 8200 * ((1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20)) * (347 / 100 + 20 / 73)) +
            25200 * ((1 / 240 : ℝ) * ((80 / 10000000) / (73 / 20)) * ((347 / 100) ^ 2 + 2 * (347 / 100) * (20 / 73) + 2 * (20 / 73) ^ 2))) := by gcongr
      _ ≤ 660 / 1000 := by norm_num
  have htri := norm_add_le
    ((∑ k ∈ Finset.range 3, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      poleFreeLogPow r 3 2 s +
      (1 / 2 : ℂ) * (-(Real.log (8 * 3 + r : ℕ) : ℂ)) ^ 2 * (((8 * 3 + r : ℕ) : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (-2 * (Real.log (8 * 3 + r : ℕ) : ℂ) + s * (Real.log (8 * 3 + r : ℕ) : ℂ) ^ 2)) *
        (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1)) -
      ((32 / 45 : ℂ) * ((6 * s + 6) - 2 * (Real.log (8 * 3 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
          (Real.log (8 * 3 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2)))) *
        (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3)))
    (H_em4_rem_d2 r 3 s)
  have htri2 := norm_sub_le
    ((∑ k ∈ Finset.range 3, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      poleFreeLogPow r 3 2 s +
      (1 / 2 : ℂ) * (-(Real.log (8 * 3 + r : ℕ) : ℂ)) ^ 2 * (((8 * 3 + r : ℕ) : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (-2 * (Real.log (8 * 3 + r : ℕ) : ℂ) + s * (Real.log (8 * 3 + r : ℕ) : ℂ) ^ 2)) *
        (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1)))
    (((32 / 45 : ℂ) * ((6 * s + 6) - 2 * (Real.log (8 * 3 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
        (Real.log (8 * 3 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2)))) *
        (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 3)))
  have htri3 := norm_add4_le
    (∑ k ∈ Finset.range 3, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s)))
    (poleFreeLogPow r 3 2 s)
    ((1 / 2 : ℂ) * (-(Real.log (8 * 3 + r : ℕ) : ℂ)) ^ 2 * (((8 * 3 + r : ℕ) : ℂ) ^ (-s)))
    (((2 / 3 : ℂ) * (-2 * (Real.log (8 * 3 + r : ℕ) : ℂ) + s * (Real.log (8 * 3 + r : ℕ) : ℂ) ^ 2)) *
      (((8 * 3 + r : ℕ) : ℂ) ^ (-s - 1)))
  linarith [htri, htri2, htri3, hfin, hpf, ht2, ht3, ht4, hrem2]

lemma norm_H_em4_reg_bounds_M3 {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 12) :
    ‖H_em4_reg r 3 s‖ ≤ 3 + (r : ℝ) / 60 + 2 / 10 ∧
    ‖H_em4_reg_d1 r 3 s‖ ≤ (if r = 1 then 2 * (57 / 100) else 3 * (57 / 100)) + (r : ℝ) / 18 + 6 / 10 ∧
    ‖H_em4_reg_d2 r 3 s‖ ≤ (if r = 1 then 2 * (129 / 100) else 3 * (129 / 100)) + (r : ℝ) * (192 / 1000) + 208 / 100 :=
  ⟨norm_H_em4_reg_M3_d0 hr1 hr7 hre1 hre2 him,
   norm_H_em4_reg_M3_d1 hr1 hr7 hre1 hre2 him,
   norm_H_em4_reg_M3_d2 hr1 hr7 hre1 hre2 him⟩

private lemma norm_H_em4_reg_M8_prep {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 40) :
    Real.log ((8 * 8 + r : ℕ) : ℝ) ≤ 429 / 100 ∧
    ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 665 / 10000 ∧
    ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 103 / 100000 ∧
    ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 245 / 1000000000 ∧
    (8 * (8 : ℝ)) ^ (-s.re) ≤ 672 / 10000 ∧
    ‖s‖ ≤ 401 / 10 ∧ ‖s + 1‖ ≤ 402 / 10 ∧
    ‖P4 s‖ ≤ 2630000 ∧ ‖P4_d1 s‖ ≤ 262000 ∧ ‖P4_d2 s‖ ≤ 19600 ∧
    ‖s * (s + 1) * (s + 2)‖ ≤ 65000 ∧ ‖3 * s ^ 2 + 6 * s + 2‖ ≤ 4900 ∧
    (8 * (8 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3) ≤ (245 / 1000000000) / (73 / 20) ∧
    ‖B4_int r 8 0 s‖ ≤ (1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) ∧
    ‖B4_int r 8 1 s‖ ≤ (1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * (429 / 100 + 20 / 73) ∧
    ‖B4_int r 8 2 s‖ ≤ (1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) *
      ((429 / 100) ^ 2 + 2 * (429 / 100) * (20 / 73) + 2 * (20 / 73) ^ 2) := by
  have hs3 : -3 < s.re := by linarith
  have h64pow : (64 : ℝ) ^ (-(13 : ℝ) / 20) ≤ 672 / 10000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65pow0 : (65 : ℝ) ^ (-(13 : ℝ) / 20) ≤ 665 / 10000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65pow1 : (65 : ℝ) ^ (-(33 : ℝ) / 20) ≤ 103 / 100000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65pow3 : (65 : ℝ) ^ (-(73 : ℝ) / 20) ≤ 245 / 1000000000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hBge : (65 : ℝ) ≤ (8 * 8 + r : ℕ) := by exact_mod_cast (show 65 ≤ 8 * 8 + r by omega)
  have hBle : ((8 * 8 + r : ℕ) : ℝ) ≤ 71 := by exact_mod_cast (show 8 * 8 + r ≤ 71 by omega)
  have hlogB : Real.log ((8 * 8 + r : ℕ) : ℝ) ≤ 429 / 100 :=
    le_trans (Real.log_le_log (by linarith) hBle) log_le_71.le
  have hlogB_nn : 0 ≤ Real.log ((8 * 8 + r : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_eq : Real.log (8 * (8 : ℝ) + (r : ℝ)) = Real.log ((8 * 8 + r : ℕ) : ℝ) := by congr 1; push_cast; ring
  have hBpow0 : ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 665 / 10000 := by
    have hcast : (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) = ((((8 * 8 + r : ℕ) : ℝ) : ℂ) ^ (-s)) := by push_cast; rfl
    rw [hcast, norm_ofReal_cpow (by linarith)]; simp only [neg_re]
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hBge (by linarith))
      (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h65pow0)
  have hBpow1 : ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 103 / 100000 := by
    have hcast : (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)) = ((((8 * 8 + r : ℕ) : ℝ) : ℂ) ^ (-s - 1)) := by push_cast; rfl
    rw [hcast, norm_ofReal_cpow (by linarith)]
    have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
    rw [hre]
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hBge (by linarith))
      (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h65pow1)
  have hBpow3 : ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 245 / 1000000000 := by
    have hcast : (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)) = ((((8 * 8 + r : ℕ) : ℝ) : ℂ) ^ (-s - 3)) := by push_cast; rfl
    rw [hcast, norm_ofReal_cpow (by linarith)]
    have hre : (-s - 3 : ℂ).re = -s.re - 3 := by simp
    rw [hre]
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hBge (by linarith))
      (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h65pow3)
  have hpow64 : (8 * (8 : ℝ)) ^ (-s.re) ≤ 672 / 10000 := by
    rw [show (8 * (8 : ℝ)) = 64 by norm_num]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h64pow
  have hn0 : ‖s‖ ≤ 401 / 10 := by
    simpa using norm_add_nat_le (a := 0) (by linarith) hre2 le_rfl him (by norm_num) (by norm_num) (by norm_num)
  have hn1 : ‖s + 1‖ ≤ 402 / 10 := by
    simpa using norm_add_nat_le (a := 1) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hn2 : ‖s + 2‖ ≤ 403 / 10 := by
    simpa using norm_add_nat_le (a := 2) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hn3 : ‖s + 3‖ ≤ 404 / 10 := by
    simpa using norm_add_nat_le (a := 3) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hP0 : ‖P4 s‖ ≤ 2630000 := by
    unfold P4; simp only [norm_mul]
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (401/10)*(402/10)*(403/10)*(404/10) := by gcongr
      _ ≤ 2630000 := by norm_num
  have hP1 : ‖P4_d1 s‖ ≤ 262000 := by
    unfold P4_d1
    have htri := norm_add4_le ((s + 1) * (s + 2) * (s + 3)) (s * (s + 2) * (s + 3))
      (s * (s + 1) * (s + 3)) (s * (s + 1) * (s + 2))
    simp only [norm_mul] at htri
    have x1 : ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (402/10)*(403/10)*(404/10) := by gcongr
    have x2 : ‖s‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (401/10)*(403/10)*(404/10) := by gcongr
    have x3 : ‖s‖ * ‖s + 1‖ * ‖s + 3‖ ≤ (401/10)*(402/10)*(404/10) := by gcongr
    have x4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ (401/10)*(402/10)*(403/10) := by gcongr
    linarith [htri, x1, x2, x3, x4]
  have hP2 : ‖P4_d2 s‖ ≤ 19600 := by
    unfold P4_d2; rw [norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have htri : ‖(s + 2) * (s + 3) + (s + 1) * (s + 3) + (s + 1) * (s + 2) + s * (s + 3) + s * (s + 2) + s * (s + 1)‖ ≤
        ‖s + 2‖ * ‖s + 3‖ + ‖s + 1‖ * ‖s + 3‖ + ‖s + 1‖ * ‖s + 2‖ + ‖s‖ * ‖s + 3‖ + ‖s‖ * ‖s + 2‖ + ‖s‖ * ‖s + 1‖ := by
      simp only [← norm_mul]
      exact le_trans (norm_add_le _ _) (add_le_add
        (le_trans (norm_add_le _ _) (add_le_add
          (le_trans (norm_add_le _ _) (add_le_add
            (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    have x1 : ‖s + 2‖ * ‖s + 3‖ ≤ (403/10)*(404/10) := by gcongr
    have x2 : ‖s + 1‖ * ‖s + 3‖ ≤ (402/10)*(404/10) := by gcongr
    have x3 : ‖s + 1‖ * ‖s + 2‖ ≤ (402/10)*(403/10) := by gcongr
    have x4 : ‖s‖ * ‖s + 3‖ ≤ (401/10)*(404/10) := by gcongr
    have x5 : ‖s‖ * ‖s + 2‖ ≤ (401/10)*(403/10) := by gcongr
    have x6 : ‖s‖ * ‖s + 1‖ ≤ (401/10)*(402/10) := by gcongr
    linarith [htri, x1, x2, x3, x4, x5, x6]
  have hP3 : ‖s * (s + 1) * (s + 2)‖ ≤ 65000 := by
    simp only [norm_mul]
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ (401/10)*(402/10)*(403/10) := by gcongr
      _ ≤ 65000 := by norm_num
  have hP3' : ‖3 * s ^ 2 + 6 * s + 2‖ ≤ 4900 := by
    have h1 : 3 * s ^ 2 + 6 * s + 2 = (s + 1) * (s + 2) + s * (s + 2) + s * (s + 1) := by ring
    rw [h1]
    have htri := norm_add3_le ((s + 1) * (s + 2)) (s * (s + 2)) (s * (s + 1))
    simp only [norm_mul] at htri
    have x1 : ‖s + 1‖ * ‖s + 2‖ ≤ (402/10)*(403/10) := by gcongr
    have x2 : ‖s‖ * ‖s + 2‖ ≤ (401/10)*(403/10) := by gcongr
    have x3 : ‖s‖ * ‖s + 1‖ ≤ (401/10)*(402/10) := by gcongr
    linarith [htri, x1, x2, x3]
  have hb65 : (8 * (8 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3) ≤ (245 / 1000000000) / (73 / 20) := by
    have hge : (65 : ℝ) ≤ 8 * (8 : ℝ) + (r : ℝ) := by exact_mod_cast (show 65 ≤ 8 * 8 + r by omega)
    have hpow : (8 * (8 : ℝ) + (r : ℝ)) ^ (-s.re - 3) ≤ (65 : ℝ) ^ (-(73 : ℝ) / 20) :=
      le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by linarith))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    exact div_le_div₀ (by positivity) (le_trans hpow h65pow3) (by norm_num) (by linarith)
  have hinv : 1 / (s.re + 3) ≤ 20 / 73 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hB0 : ‖B4_int r 8 0 s‖ ≤ (1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) := by
    refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_0 r 8 (by omega) hs3) ?_
    rw [mul30_div8_eq]
    exact mul_le_mul_of_nonneg_left hb65 (by norm_num)
  have hB1 : ‖B4_int r 8 1 s‖ ≤ (1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * (429 / 100 + 20 / 73) := by
    refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_1 r 8 (by omega) hs3) ?_
    rw [hlog_eq, mul30_div8_eq]
    have hnn1 : 0 ≤ Real.log ((8 * 8 + r : ℕ) : ℝ) + 1 / (s.re + 3) := add_nonneg hlogB_nn (by positivity)
    have hnn2 : 0 ≤ (1 / 240 : ℝ) * ((8 * (8 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := by positivity
    gcongr
  have hB2 : ‖B4_int r 8 2 s‖ ≤ (1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) *
      ((429 / 100) ^ 2 + 2 * (429 / 100) * (20 / 73) + 2 * (20 / 73) ^ 2) := by
    refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_2 r 8 (by omega) hs3) ?_
    rw [hlog_eq, mul30_div8_eq,
      show 2 * Real.log ((8 * 8 + r : ℕ) : ℝ) / (s.re + 3) = 2 * Real.log ((8 * 8 + r : ℕ) : ℝ) * (1 / (s.re + 3)) by ring,
      show (2 : ℝ) / (s.re + 3) ^ 2 = 2 * (1 / (s.re + 3)) ^ 2 by rw [one_div_pow]; ring]
    have hnn1 : 0 ≤ (Real.log ((8 * 8 + r : ℕ) : ℝ)) ^ 2 + 2 * Real.log ((8 * 8 + r : ℕ) : ℝ) * (1 / (s.re + 3)) + 2 * (1 / (s.re + 3)) ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 / 240 : ℝ) * ((8 * (8 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := by positivity
    gcongr
  exact ⟨hlogB, hBpow0, hBpow1, hBpow3, hpow64, hn0, hn1, hP0, hP1, hP2, hP3, hP3', hb65, hB0, hB1, hB2⟩

private lemma norm_H_em4_reg_M8_d0 {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 40) :
    ‖H_em4_reg r 8 s‖ ≤ 8 + (r : ℝ) / 100 + 4 / 10 := by
  obtain ⟨_, hBpow0, hBpow1, hBpow3, hpow64, hn0, _, hP0, _, _, hP3, _, hb65, _, _, _⟩ :=
    norm_H_em4_reg_M8_prep hr1 hr7 hre1 hre2 him
  have hs3 : -3 < s.re := by linarith
  have hs0 : 0 ≤ s.re := by linarith
  have hc32 : ‖(32 / 45 : ℂ)‖ = 32 / 45 := by
    rw [show (32 / 45 : ℂ) = ((32 / 45 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  unfold H_em4_reg
  have hfin : ‖∑ k ∈ Finset.range 8, (((8 * k + r : ℕ) : ℂ) ^ (-s))‖ ≤ 8 := by
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ k ∈ Finset.range 8, ‖(((8 * k + r : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ _k ∈ Finset.range 8, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hn1 : (1 : ℝ) ≤ (8 * k + r : ℕ) := by exact_mod_cast (show 1 ≤ 8 * k + r by omega)
          have hcast : (((8 * k + r : ℕ) : ℂ) ^ (-s)) = ((((8 * k + r : ℕ) : ℝ) : ℂ) ^ (-s)) := by push_cast; rfl
          rw [hcast, norm_ofReal_cpow (by linarith)]; simp only [neg_re]
          exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      _ = 8 := by simp
  have hpf : ‖poleFree r 8 s‖ ≤ (r : ℝ) / 100 := by
    rw [← poleFreeLogPow_zero]
    have h := norm_poleFreeLogPow_le r 8 0 (by omega) hs0
    simp only [pow_zero, mul_one, Nat.cast_ofNat] at h
    calc ‖poleFreeLogPow r 8 0 s‖ ≤ ((r : ℝ) / 8) * (8 * (8 : ℝ)) ^ (-s.re) := h
      _ ≤ ((r : ℝ) / 8) * (672 / 10000) := by gcongr
      _ ≤ (r : ℝ) / 100 := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
  have ht2 : ‖(1 / 2 : ℂ) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 4 / 100 := by
    rw [norm_mul, hc12]; linarith
  have ht3 : ‖((8 : ℂ) * s / 12) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 3 / 100 := by
    rw [show ((8 : ℂ) * s / 12) = (2 / 3 : ℂ) * s by ring, norm_mul, norm_mul, hc23]
    calc (2 / 3 : ℝ) * ‖s‖ * ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖
        ≤ (2 / 3) * (401 / 10) * (103 / 100000) := by gcongr
      _ ≤ 3 / 100 := by norm_num
  have ht4 : ‖((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 2 / 100 := by
    rw [show ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) = (32 / 45 : ℂ) * (s * (s + 1) * (s + 2)) by ring,
      norm_mul, norm_mul, hc32]
    calc (32 / 45 : ℝ) * ‖s * (s + 1) * (s + 2)‖ * ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖
        ≤ (32 / 45) * 65000 * (245 / 1000000000) := by gcongr
      _ ≤ 2 / 100 := by norm_num
  have hrem : ‖H_em4_rem r 8 s‖ ≤ 13 / 100 := by
    have h := norm_H_em4_rem_le r 8 (by omega) hs3
    simp only [Nat.cast_ofNat] at h
    have hP : ‖s * (s + 1) * (s + 2) * (s + 3)‖ ≤ 2630000 := hP0
    calc ‖H_em4_rem r 8 s‖
        ≤ ((512 : ℝ) / 720) * ‖s * (s + 1) * (s + 2) * (s + 3)‖ *
            ((8 * (8 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := h
      _ ≤ ((512 : ℝ) / 720) * 2630000 * ((245 / 1000000000) / (73 / 20)) := by gcongr
      _ ≤ 13 / 100 := by norm_num
  have htri := norm_add_le
    ((∑ k ∈ Finset.range 8, (((8 * k + r : ℕ) : ℂ) ^ (-s))) + poleFree r 8 s +
      (1 / 2 : ℂ) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) +
      ((8 : ℂ) * s / 12) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)) -
      ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)))
    (H_em4_rem r 8 s)
  have htri2 := norm_sub_le
    ((∑ k ∈ Finset.range 8, (((8 * k + r : ℕ) : ℂ) ^ (-s))) + poleFree r 8 s +
      (1 / 2 : ℂ) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) +
      ((8 : ℂ) * s / 12) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)))
    (((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)))
  have htri3 := norm_add4_le
    (∑ k ∈ Finset.range 8, (((8 * k + r : ℕ) : ℂ) ^ (-s))) (poleFree r 8 s)
    ((1 / 2 : ℂ) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)))
    (((8 : ℂ) * s / 12) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)))
  linarith [htri, htri2, htri3, hfin, hpf, ht2, ht3, ht4, hrem]

private lemma norm_H_em4_reg_M8_d1 {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 40) :
    ‖H_em4_reg_d1 r 8 s‖ ≤ (if r = 1 then 7 * (57 / 100) else 8 * (57 / 100)) + (r : ℝ) / 25 + 15 / 10 := by
  obtain ⟨hlogB, hBpow0, hBpow1, hBpow3, hpow64, hn0, _, hP0, hP1, _, hP3, hP3', _, hB0, hB1, _⟩ :=
    norm_H_em4_reg_M8_prep hr1 hr7 hre1 hre2 him
  have hs0 : 0 ≤ s.re := by linarith
  have hBge : (65 : ℝ) ≤ (8 * 8 + r : ℕ) := by exact_mod_cast (show 65 ≤ 8 * 8 + r by omega)
  have hlogB_nn : 0 ≤ Real.log ((8 * 8 + r : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_eq : Real.log (8 * (8 : ℝ) + (r : ℝ)) = Real.log ((8 * 8 + r : ℕ) : ℝ) := by congr 1; push_cast; ring
  have hc4096 : ‖(4096 : ℂ) / 24‖ = 4096 / 24 := by
    rw [show (4096 : ℂ) / 24 = ((4096 / 24 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc32 : ‖(32 / 45 : ℂ)‖ = 32 / 45 := by
    rw [show (32 / 45 : ℂ) = ((32 / 45 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  unfold H_em4_reg_d1
  have hterm1 : ∀ n : ℕ, 1 ≤ n → ‖(-(Real.log (n : ℕ) : ℂ)) * (((n : ℕ) : ℂ) ^ (-s))‖ ≤ 57 / 100 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcast : ((n : ℕ) : ℂ) ^ (-s) = (((n : ℝ) : ℂ) ^ (-s)) := by push_cast; rfl
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hn1), hcast, norm_ofReal_cpow (by linarith)]
    simp only [neg_re]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (Real.log_nonneg hn1))
      (log_mul_rpow_sig0_le hn1)
  have hfin : ‖∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))‖ ≤
      if r = 1 then 7 * (57 / 100) else 8 * (57 / 100) := by
    refine le_trans (norm_sum_le _ _) ?_
    split_ifs with h1
    · subst h1
      rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ 8 by omega), Finset.sum_range_one]
      simp only [mul_zero, zero_add, Nat.cast_one, Real.log_one, Complex.ofReal_zero, neg_zero, zero_mul, norm_zero, zero_add]
      calc ∑ k ∈ Finset.Ico 1 8, ‖(-(Real.log (8 * k + 1 : ℕ) : ℂ)) * (((8 * k + 1 : ℕ) : ℂ) ^ (-s))‖
          ≤ ∑ _k ∈ Finset.Ico 1 8, (57 / 100 : ℝ) := Finset.sum_le_sum fun k _ => hterm1 (8 * k + 1) (by omega)
        _ = 7 * (57 / 100) := by simp
    · calc ∑ k ∈ Finset.range 8, ‖(-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))‖
          ≤ ∑ _k ∈ Finset.range 8, (57 / 100 : ℝ) := Finset.sum_le_sum fun k _ => hterm1 (8 * k + r) (by omega)
        _ = 8 * (57 / 100) := by simp
  have hpf : ‖poleFreeLogPow r 8 1 s‖ ≤ (r : ℝ) / 25 := by
    have h := norm_poleFreeLogPow_le r 8 1 (by omega) hs0
    simp only [pow_one, Nat.cast_ofNat] at h
    rw [hlog_eq] at h
    calc ‖poleFreeLogPow r 8 1 s‖
        ≤ ((r : ℝ) / 8) * Real.log ((8 * 8 + r : ℕ) : ℝ) * (8 * (8 : ℝ)) ^ (-s.re) := h
      _ ≤ ((r : ℝ) / 8) * (429 / 100) * (672 / 10000) := by gcongr
      _ ≤ (r : ℝ) / 25 := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
  have ht2 : ‖(1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 15 / 100 := by
    rw [norm_mul, norm_mul, hc12, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
    calc (1 / 2 : ℝ) * Real.log ((8 * 8 + r : ℕ) : ℝ) * ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖
        ≤ (1 / 2) * (429 / 100) * (665 / 10000) := by gcongr
      _ ≤ 15 / 100 := by norm_num
  have ht3 : ‖((2 / 3 : ℂ) * (1 - s * (Real.log (8 * 8 + r : ℕ) : ℂ))) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 13 / 100 := by
    rw [norm_mul, norm_mul, hc23]
    have hmid : ‖(1 : ℂ) - s * (Real.log (8 * 8 + r : ℕ) : ℂ)‖ ≤ 174 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      calc 1 + ‖s‖ * Real.log ((8 * 8 + r : ℕ) : ℝ) ≤ 1 + (401 / 10) * (429 / 100) := by gcongr
        _ ≤ 174 := by norm_num
    calc (2 / 3 : ℝ) * ‖(1 : ℂ) - s * (Real.log (8 * 8 + r : ℕ) : ℂ)‖ * ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖
        ≤ (2 / 3) * 174 * (103 / 100000) := by gcongr
      _ ≤ 13 / 100 := by norm_num
  have ht4 : ‖((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 8 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 6 / 100 := by
    rw [norm_mul, norm_mul, hc32]
    have hmid : ‖(3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 8 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2))‖ ≤ 284000 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      calc ‖3 * s ^ 2 + 6 * s + 2‖ + Real.log ((8 * 8 + r : ℕ) : ℝ) * ‖s * (s + 1) * (s + 2)‖
          ≤ 4900 + (429 / 100) * 65000 := by gcongr
        _ ≤ 284000 := by norm_num
    calc (32 / 45 : ℝ) * ‖(3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 8 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2))‖ *
          ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖
        ≤ (32 / 45) * 284000 * (245 / 1000000000) := by gcongr
      _ ≤ 6 / 100 := by norm_num
  have hrem1 : ‖H_em4_rem_d1 r 8 s‖ ≤ 62 / 100 := by
    unfold H_em4_rem_d1; rw [norm_mul, norm_neg, hc4096]
    have htri : ‖P4_d1 s * B4_int r 8 0 s + P4 s * B4_int r 8 1 s‖ ≤
        262000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20))) +
        2630000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * (429 / 100 + 20 / 73)) := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul]; gcongr
    calc (4096 / 24 : ℝ) * ‖P4_d1 s * B4_int r 8 0 s + P4 s * B4_int r 8 1 s‖
        ≤ (4096 / 24 : ℝ) * (262000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20))) +
            2630000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * (429 / 100 + 20 / 73))) := by gcongr
      _ ≤ 62 / 100 := by norm_num
  have htri := norm_add_le
    ((∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      poleFreeLogPow r 8 1 s +
      (1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (1 - s * (Real.log (8 * 8 + r : ℕ) : ℂ))) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)) -
      ((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 8 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)))
    (H_em4_rem_d1 r 8 s)
  have htri2 := norm_sub_le
    ((∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      poleFreeLogPow r 8 1 s +
      (1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (1 - s * (Real.log (8 * 8 + r : ℕ) : ℂ))) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)))
    (((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 8 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)))
  have htri3 := norm_add4_le
    (∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s)))
    (poleFreeLogPow r 8 1 s)
    ((1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)))
    (((2 / 3 : ℂ) * (1 - s * (Real.log (8 * 8 + r : ℕ) : ℂ))) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)))
  linarith [htri, htri2, htri3, hfin, hpf, ht2, ht3, ht4, hrem1]

private lemma norm_H_em4_reg_M8_d2 {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 40) :
    ‖H_em4_reg_d2 r 8 s‖ ≤ (if r = 1 then 7 * (129 / 100) else 8 * (129 / 100)) + (r : ℝ) * (16 / 100) + 42 / 10 := by
  obtain ⟨hlogB, hBpow0, hBpow1, hBpow3, hpow64, hn0, hn1, hP0, hP1, hP2, hP3, hP3', _, hB0, hB1, hB2⟩ :=
    norm_H_em4_reg_M8_prep hr1 hr7 hre1 hre2 him
  have hs0 : 0 ≤ s.re := by linarith
  have hBge : (65 : ℝ) ≤ (8 * 8 + r : ℕ) := by exact_mod_cast (show 65 ≤ 8 * 8 + r by omega)
  have hlogB_nn : 0 ≤ Real.log ((8 * 8 + r : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_eq : Real.log (8 * (8 : ℝ) + (r : ℝ)) = Real.log ((8 * 8 + r : ℕ) : ℝ) := by congr 1; push_cast; ring
  have hc4096 : ‖(4096 : ℂ) / 24‖ = 4096 / 24 := by
    rw [show (4096 : ℂ) / 24 = ((4096 / 24 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc32 : ‖(32 / 45 : ℂ)‖ = 32 / 45 := by
    rw [show (32 / 45 : ℂ) = ((32 / 45 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  unfold H_em4_reg_d2
  have hterm2 : ∀ n : ℕ, 1 ≤ n → ‖(-(Real.log (n : ℕ) : ℂ)) ^ 2 * (((n : ℕ) : ℂ) ^ (-s))‖ ≤ 129 / 100 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcast : ((n : ℕ) : ℂ) ^ (-s) = (((n : ℝ) : ℂ) ^ (-s)) := by push_cast; rfl
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hn1), hcast, norm_ofReal_cpow (by linarith)]
    simp only [neg_re]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (sq_nonneg _))
      (log_sq_mul_rpow_sig0_le hn1)
  have hfin : ‖∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))‖ ≤
      if r = 1 then 7 * (129 / 100) else 8 * (129 / 100) := by
    refine le_trans (norm_sum_le _ _) ?_
    split_ifs with h1
    · subst h1
      rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ 8 by omega), Finset.sum_range_one]
      simp only [mul_zero, zero_add, Nat.cast_one, Real.log_one, Complex.ofReal_zero, neg_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, norm_zero, zero_add]
      calc ∑ k ∈ Finset.Ico 1 8, ‖(-(Real.log (8 * k + 1 : ℕ) : ℂ)) ^ 2 * (((8 * k + 1 : ℕ) : ℂ) ^ (-s))‖
          ≤ ∑ _k ∈ Finset.Ico 1 8, (129 / 100 : ℝ) := Finset.sum_le_sum fun k _ => hterm2 (8 * k + 1) (by omega)
        _ = 7 * (129 / 100) := by simp
    · calc ∑ k ∈ Finset.range 8, ‖(-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))‖
          ≤ ∑ _k ∈ Finset.range 8, (129 / 100 : ℝ) := Finset.sum_le_sum fun k _ => hterm2 (8 * k + r) (by omega)
        _ = 8 * (129 / 100) := by simp
  have hpf : ‖poleFreeLogPow r 8 2 s‖ ≤ (r : ℝ) * (16 / 100) := by
    have h := norm_poleFreeLogPow_le r 8 2 (by omega) hs0
    simp only [Nat.cast_ofNat] at h
    rw [hlog_eq] at h
    calc ‖poleFreeLogPow r 8 2 s‖
        ≤ ((r : ℝ) / 8) * (Real.log ((8 * 8 + r : ℕ) : ℝ)) ^ 2 * (8 * (8 : ℝ)) ^ (-s.re) := h
      _ ≤ ((r : ℝ) / 8) * (429 / 100) ^ 2 * (672 / 10000) := by gcongr
      _ ≤ (r : ℝ) * (16 / 100) := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
  have ht2 : ‖(1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) ^ 2 * (((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 62 / 100 := by
    rw [norm_mul, norm_mul, hc12, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
    calc (1 / 2 : ℝ) * (Real.log ((8 * 8 + r : ℕ) : ℝ)) ^ 2 * ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖
        ≤ (1 / 2) * (429 / 100) ^ 2 * (665 / 10000) := by gcongr
      _ ≤ 62 / 100 := by norm_num
  have ht3 : ‖((2 / 3 : ℂ) * (-2 * (Real.log (8 * 8 + r : ℕ) : ℂ) + s * (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2)) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 52 / 100 := by
    rw [norm_mul, norm_mul, hc23]
    have hmid : ‖-2 * (Real.log (8 * 8 + r : ℕ) : ℂ) + s * (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2‖ ≤ 750 := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      calc 2 * Real.log ((8 * 8 + r : ℕ) : ℝ) + ‖s‖ * (Real.log ((8 * 8 + r : ℕ) : ℝ)) ^ 2
          ≤ 2 * (429 / 100) + (401 / 10) * (429 / 100) ^ 2 := by gcongr
        _ ≤ 750 := by norm_num
    calc (2 / 3 : ℝ) * ‖-2 * (Real.log (8 * 8 + r : ℕ) : ℂ) + s * (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2‖ *
          ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖
        ≤ (2 / 3) * 750 * (103 / 100000) := by gcongr
      _ ≤ 52 / 100 := by norm_num
  have ht4 : ‖((32 / 45 : ℂ) * ((6 * s + 6) - 2 * (Real.log (8 * 8 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
        (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2)))) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 22 / 100 := by
    rw [norm_mul, norm_mul, hc32]
    have ha : ‖6 * s + 6‖ ≤ 250 := by
      rw [show (6 * s + 6 : ℂ) = 6 * (s + 1) by ring, norm_mul]; norm_num; linarith
    have hmid : ‖(6 * s + 6) - 2 * (Real.log (8 * 8 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
          (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2))‖ ≤ 1240000 := by
      refine le_trans (norm_add_le _ _) ?_
      refine le_trans (add_le_add (norm_sub_le _ _) le_rfl) ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      calc ‖6 * s + 6‖ + 2 * Real.log ((8 * 8 + r : ℕ) : ℝ) * ‖3 * s ^ 2 + 6 * s + 2‖ +
            (Real.log ((8 * 8 + r : ℕ) : ℝ)) ^ 2 * ‖s * (s + 1) * (s + 2)‖
          ≤ 250 + 2 * (429 / 100) * 4900 + (429 / 100) ^ 2 * 65000 := by gcongr
        _ ≤ 1240000 := by norm_num
    calc (32 / 45 : ℝ) * ‖(6 * s + 6) - 2 * (Real.log (8 * 8 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
          (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2))‖ * ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖
        ≤ (32 / 45) * 1240000 * (245 / 1000000000) := by gcongr
      _ ≤ 22 / 100 := by norm_num
  have hrem2 : ‖H_em4_rem_d2 r 8 s‖ ≤ 282 / 100 := by
    unfold H_em4_rem_d2; rw [norm_mul, norm_neg, hc4096]
    have htri : ‖P4_d2 s * B4_int r 8 0 s + 2 * P4_d1 s * B4_int r 8 1 s + P4 s * B4_int r 8 2 s‖ ≤
        19600 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20))) +
        2 * 262000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * (429 / 100 + 20 / 73)) +
        2630000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * ((429 / 100) ^ 2 + 2 * (429 / 100) * (20 / 73) + 2 * (20 / 73) ^ 2)) := by
      refine le_trans (norm_add3_le _ _ _) ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]; gcongr
    calc (4096 / 24 : ℝ) * ‖P4_d2 s * B4_int r 8 0 s + 2 * P4_d1 s * B4_int r 8 1 s + P4 s * B4_int r 8 2 s‖
        ≤ (4096 / 24 : ℝ) * (19600 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20))) +
            2 * 262000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * (429 / 100 + 20 / 73)) +
            2630000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * ((429 / 100) ^ 2 + 2 * (429 / 100) * (20 / 73) + 2 * (20 / 73) ^ 2))) := by gcongr
      _ ≤ 282 / 100 := by norm_num
  have htri := norm_add_le
    ((∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      poleFreeLogPow r 8 2 s +
      (1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) ^ 2 * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (-2 * (Real.log (8 * 8 + r : ℕ) : ℂ) + s * (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2)) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)) -
      ((32 / 45 : ℂ) * ((6 * s + 6) - 2 * (Real.log (8 * 8 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
          (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2)))) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)))
    (H_em4_rem_d2 r 8 s)
  have htri2 := norm_sub_le
    ((∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      poleFreeLogPow r 8 2 s +
      (1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) ^ 2 * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (-2 * (Real.log (8 * 8 + r : ℕ) : ℂ) + s * (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2)) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)))
    (((32 / 45 : ℂ) * ((6 * s + 6) - 2 * (Real.log (8 * 8 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
        (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2)))) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)))
  have htri3 := norm_add4_le
    (∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s)))
    (poleFreeLogPow r 8 2 s)
    ((1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) ^ 2 * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)))
    (((2 / 3 : ℂ) * (-2 * (Real.log (8 * 8 + r : ℕ) : ℂ) + s * (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2)) *
      (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)))
  linarith [htri, htri2, htri3, hfin, hpf, ht2, ht3, ht4, hrem2]

lemma norm_H_em4_reg_bounds_M8 {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 40) :
    ‖H_em4_reg r 8 s‖ ≤ 8 + (r : ℝ) / 100 + 4 / 10 ∧
    ‖H_em4_reg_d1 r 8 s‖ ≤ (if r = 1 then 7 * (57 / 100) else 8 * (57 / 100)) + (r : ℝ) / 25 + 15 / 10 ∧
    ‖H_em4_reg_d2 r 8 s‖ ≤ (if r = 1 then 7 * (129 / 100) else 8 * (129 / 100)) + (r : ℝ) * (16 / 100) + 42 / 10 :=
  ⟨norm_H_em4_reg_M8_d0 hr1 hr7 hre1 hre2 him,
   norm_H_em4_reg_M8_d1 hr1 hr7 hre1 hre2 him,
   norm_H_em4_reg_M8_d2 hr1 hr7 hre1 hre2 him⟩

-- Clean M2 bounds for L_func k (k ≠ 0) and g0_func!
lemma deriv2_L_func_eq_M {k : Fin 4} (hk : k ≠ 0) (M : ℕ) (hM1 : 0 < M) (hM2 : M ≤ 24)
    {s : ℂ} (hs : -3 < s.re) (hs1 : s ≠ 1) :
    deriv (deriv (L_func k)) s =
      (chiVal k 1 : ℂ) * H_em4_reg_d2 1 M s + (chiVal k 3 : ℂ) * H_em4_reg_d2 3 M s +
      (chiVal k 5 : ℂ) * H_em4_reg_d2 5 M s + (chiVal k 7 : ℂ) * H_em4_reg_d2 7 M s := by
  have hopen : IsOpen {z : ℂ | -3 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
  have hmem : s ∈ {z : ℂ | -3 < z.re ∧ z ≠ 1} := ⟨hs, hs1⟩
  have hev0 : L_func k =ᶠ[nhds s] fun z =>
      (chiVal k 1 : ℂ) * H_em4_reg 1 M z + (chiVal k 3 : ℂ) * H_em4_reg 3 M z +
      (chiVal k 5 : ℂ) * H_em4_reg 5 M z + (chiVal k 7 : ℂ) * H_em4_reg 7 M z := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact L_func_eq_reg_M hk M hM1 hM2 hz.1 hz.2
  have hev1 : deriv (L_func k) =ᶠ[nhds s] fun z =>
      (chiVal k 1 : ℂ) * H_em4_reg_d1 1 M z + (chiVal k 3 : ℂ) * H_em4_reg_d1 3 M z +
      (chiVal k 5 : ℂ) * H_em4_reg_d1 5 M z + (chiVal k 7 : ℂ) * H_em4_reg_d1 7 M z := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hev_z : L_func k =ᶠ[nhds z] fun w =>
        (chiVal k 1 : ℂ) * H_em4_reg 1 M w + (chiVal k 3 : ℂ) * H_em4_reg 3 M w +
        (chiVal k 5 : ℂ) * H_em4_reg 5 M w + (chiVal k 7 : ℂ) * H_em4_reg 7 M w := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact L_func_eq_reg_M hk M hM1 hM2 hw.1 hw.2
    rw [hev_z.deriv_eq]
    have hd1 := (hasDerivAt_H_em4_reg 1 M (by omega) hM1 hz.1).const_mul (chiVal k 1 : ℂ)
    have hd3 := (hasDerivAt_H_em4_reg 3 M (by omega) hM1 hz.1).const_mul (chiVal k 3 : ℂ)
    have hd5 := (hasDerivAt_H_em4_reg 5 M (by omega) hM1 hz.1).const_mul (chiVal k 5 : ℂ)
    have hd7 := (hasDerivAt_H_em4_reg 7 M (by omega) hM1 hz.1).const_mul (chiVal k 7 : ℂ)
    exact (((hd1.add hd3).add hd5).add hd7).deriv
  rw [hev1.deriv_eq]
  have hd1 := (hasDerivAt_H_em4_reg_d1 1 M (by omega) hM1 hs).const_mul (chiVal k 1 : ℂ)
  have hd3 := (hasDerivAt_H_em4_reg_d1 3 M (by omega) hM1 hs).const_mul (chiVal k 3 : ℂ)
  have hd5 := (hasDerivAt_H_em4_reg_d1 5 M (by omega) hM1 hs).const_mul (chiVal k 5 : ℂ)
  have hd7 := (hasDerivAt_H_em4_reg_d1 7 M (by omega) hM1 hs).const_mul (chiVal k 7 : ℂ)
  exact (((hd1.add hd3).add hd5).add hd7).deriv

lemma norm_deriv2_L_le_z1 {k : Fin 4} (hk : k ≠ 0) {s : ℂ}
    (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 12) (hs1 : s ≠ 1) :
    ‖deriv (deriv (L_func k)) s‖ ≤ 26 := by
  rw [deriv2_L_func_eq_M hk 3 (by omega) (by omega) (by linarith) hs1]
  have htri := norm_add4_le ((chiVal k 1 : ℂ) * H_em4_reg_d2 1 3 s) ((chiVal k 3 : ℂ) * H_em4_reg_d2 3 3 s)
    ((chiVal k 5 : ℂ) * H_em4_reg_d2 5 3 s) ((chiVal k 7 : ℂ) * H_em4_reg_d2 7 3 s)
  have h1 := (norm_H_em4_reg_bounds_M3 (r := 1) (by omega) (by omega) hre1 hre2 him).2.2
  have h3 := (norm_H_em4_reg_bounds_M3 (r := 3) (by omega) (by omega) hre1 hre2 him).2.2
  have h5 := (norm_H_em4_reg_bounds_M3 (r := 5) (by omega) (by omega) hre1 hre2 him).2.2
  have h7 := (norm_H_em4_reg_bounds_M3 (r := 7) (by omega) (by omega) hre1 hre2 him).2.2
  norm_num at h1 h3 h5 h7
  have hm : ∀ r : ℕ, ‖(chiVal k r : ℂ) * H_em4_reg_d2 r 3 s‖ ≤ ‖H_em4_reg_d2 r 3 s‖ := fun r => by
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_right (chiVal_norm_le_one k r) (norm_nonneg _)
  linarith [hm 1, hm 3, hm 5, hm 7]

lemma norm_deriv2_L_le_z2 {k : Fin 4} (hk : k ≠ 0) {s : ℂ}
    (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 40) (hs1 : s ≠ 1) :
    ‖deriv (deriv (L_func k)) s‖ ≤ 60 := by
  rw [deriv2_L_func_eq_M hk 8 (by omega) (by omega) (by linarith) hs1]
  have htri := norm_add4_le ((chiVal k 1 : ℂ) * H_em4_reg_d2 1 8 s) ((chiVal k 3 : ℂ) * H_em4_reg_d2 3 8 s)
    ((chiVal k 5 : ℂ) * H_em4_reg_d2 5 8 s) ((chiVal k 7 : ℂ) * H_em4_reg_d2 7 8 s)
  have h1 := (norm_H_em4_reg_bounds_M8 (r := 1) (by omega) (by omega) hre1 hre2 him).2.2
  have h3 := (norm_H_em4_reg_bounds_M8 (r := 3) (by omega) (by omega) hre1 hre2 him).2.2
  have h5 := (norm_H_em4_reg_bounds_M8 (r := 5) (by omega) (by omega) hre1 hre2 him).2.2
  have h7 := (norm_H_em4_reg_bounds_M8 (r := 7) (by omega) (by omega) hre1 hre2 him).2.2
  norm_num at h1 h3 h5 h7
  have hm : ∀ r : ℕ, ‖(chiVal k r : ℂ) * H_em4_reg_d2 r 8 s‖ ≤ ‖H_em4_reg_d2 r 8 s‖ := fun r => by
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_right (chiVal_norm_le_one k r) (norm_nonneg _)
  linarith [hm 1, hm 3, hm 5, hm 7]

lemma deriv2_g0_func_eq_M (M : ℕ) (hM1 : 0 < M) (hM2 : M ≤ 24)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    let R0 := H_em4_reg 1 M s + H_em4_reg 3 M s + H_em4_reg 5 M s + H_em4_reg 7 M s
    let R1 := H_em4_reg_d1 1 M s + H_em4_reg_d1 3 M s + H_em4_reg_d1 5 M s + H_em4_reg_d1 7 M s
    let R2 := H_em4_reg_d2 1 M s + H_em4_reg_d2 3 M s + H_em4_reg_d2 5 M s + H_em4_reg_d2 7 M s
    let C0 := (((8 * M : ℕ) : ℂ) ^ (1 - s)) / 2
    let lC := (Real.log (8 * M : ℕ) : ℂ)
    deriv (deriv g0_func) s =
      (-(4 : ℂ) / (s + 1) ^ 3) * R0 + ((4 : ℂ) / (s + 1) ^ 2) * R1 + ((s - 1) / (s + 1)) * R2 +
      ((2 : ℂ) / (s + 1) ^ 3) * C0 + ((2 : ℂ) / (s + 1) ^ 2) * (lC * C0) + ((1 : ℂ) / (s + 1)) * (lC ^ 2 * C0) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
  have hmem : s ∈ {z : ℂ | 0 < z.re ∧ z ≠ 1} := ⟨hs, hs1⟩
  let Rfn : ℂ → ℂ := fun z => H_em4_reg 1 M z + H_em4_reg 3 M z + H_em4_reg 5 M z + H_em4_reg 7 M z
  let R1fn : ℂ → ℂ := fun z => H_em4_reg_d1 1 M z + H_em4_reg_d1 3 M z + H_em4_reg_d1 5 M z + H_em4_reg_d1 7 M z
  let R2fn : ℂ → ℂ := fun z => H_em4_reg_d2 1 M z + H_em4_reg_d2 3 M z + H_em4_reg_d2 5 M z + H_em4_reg_d2 7 M z
  let Cfn : ℂ → ℂ := fun z => (((8 * M : ℕ) : ℂ) ^ (1 - z)) / 2
  let lC : ℂ := (Real.log (8 * M : ℕ) : ℂ)
  have hC_hd : ∀ z : ℂ, HasDerivAt Cfn (-lC * Cfn z) z := fun z => by
    have h := hasDerivAt_const_cpow_neg (8 * M) (by omega) 1 z
    have heq : (fun w : ℂ => (((8 * M : ℕ) : ℂ) ^ (-w + 1))) = fun w : ℂ => (((8 * M : ℕ) : ℂ) ^ (1 - w)) := by
      ext w; congr 1; ring
    rw [heq] at h
    exact (h.div_const (2 : ℂ)).congr_deriv (by dsimp [Cfn, lC]; rw [show -z + 1 = 1 - z by ring]; ring)
  have hR_hd : ∀ z : ℂ, 0 < z.re → HasDerivAt Rfn (R1fn z) z := fun z hz =>
    (((hasDerivAt_H_em4_reg 1 M (by omega) hM1 (by linarith)).add
      (hasDerivAt_H_em4_reg 3 M (by omega) hM1 (by linarith))).add
      (hasDerivAt_H_em4_reg 5 M (by omega) hM1 (by linarith))).add
      (hasDerivAt_H_em4_reg 7 M (by omega) hM1 (by linarith))
  have hR1_hd : ∀ z : ℂ, 0 < z.re → HasDerivAt R1fn (R2fn z) z := fun z hz =>
    (((hasDerivAt_H_em4_reg_d1 1 M (by omega) hM1 (by linarith)).add
      (hasDerivAt_H_em4_reg_d1 3 M (by omega) hM1 (by linarith))).add
      (hasDerivAt_H_em4_reg_d1 5 M (by omega) hM1 (by linarith))).add
      (hasDerivAt_H_em4_reg_d1 7 M (by omega) hM1 (by linarith))
  have hsp1_ne : ∀ z : ℂ, 0 < z.re → z + 1 ≠ 0 := fun z hz h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  have hev1 : deriv g0_func =ᶠ[nhds s] fun z =>
      ((2 : ℂ) / (z + 1) ^ 2) * Rfn z + ((z - 1) / (z + 1)) * R1fn z +
      (-(1 : ℂ) / (z + 1) ^ 2) * Cfn z + ((1 : ℂ) / (z + 1)) * (-lC * Cfn z) := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hev_z : g0_func =ᶠ[nhds z] fun w => ((1 : ℂ) / (w + 1)) * Cfn w + ((w - 1) / (w + 1)) * Rfn w := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      have hne := hsp1_ne w hw.1
      rw [g0_func_eq_reg_M M hM1 hM2 (by linarith [hw.1]) hw.2 (by intro h; apply hne; linear_combination h)]
      dsimp [Cfn, Rfn]; field_simp [hne]
    rw [hev_z.deriv_eq]
    have hne := hsp1_ne z hz.1
    have hp : HasDerivAt (fun w : ℂ => (1 : ℂ) / (w + 1)) (-(1 : ℂ) / (z + 1) ^ 2) z := by
      have h := ((hasDerivAt_id z).add_const (1 : ℂ)).inv hne
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [one_div])).congr_deriv (by dsimp only [id_eq])
    have hq : HasDerivAt (fun w : ℂ => (w - 1) / (w + 1)) ((2 : ℂ) / (z + 1) ^ 2) z :=
      (((hasDerivAt_id z).sub_const (1 : ℂ)).div ((hasDerivAt_id z).add_const (1 : ℂ)) hne).congr_deriv
        (by dsimp only [id_eq]; field_simp [hne]; ring)
    have hd := (hp.fun_mul (hC_hd z)).fun_add (hq.fun_mul (hR_hd z hz.1))
    rw [hd.deriv]; ring
  rw [hev1.deriv_eq]
  have hne := hsp1_ne s hs
  have hp1 : HasDerivAt (fun w : ℂ => (1 : ℂ) / (w + 1)) (-(1 : ℂ) / (s + 1) ^ 2) s := by
    have h := ((hasDerivAt_id s).add_const (1 : ℂ)).inv hne
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [one_div])).congr_deriv (by dsimp only [id_eq])
  have hp2 : HasDerivAt (fun w : ℂ => (1 : ℂ) / (w + 1) ^ 2) (-(2 : ℂ) / (s + 1) ^ 3) s := by
    have h := (((hasDerivAt_id s).add_const (1 : ℂ)).pow 2).inv (pow_ne_zero 2 hne)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [one_div])).congr_deriv
      (by dsimp only [id_eq, Pi.pow_apply]; field_simp [hne]; ring)
  have hq : HasDerivAt (fun w : ℂ => (w - 1) / (w + 1)) ((2 : ℂ) / (s + 1) ^ 2) s :=
    (((hasDerivAt_id s).sub_const (1 : ℂ)).div ((hasDerivAt_id s).add_const (1 : ℂ)) hne).congr_deriv
      (by dsimp only [id_eq]; field_simp [hne]; ring)
  have h1 : HasDerivAt (fun w : ℂ => ((2 : ℂ) / (w + 1) ^ 2) * Rfn w)
      ((-(4 : ℂ) / (s + 1) ^ 3) * Rfn s + ((2 : ℂ) / (s + 1) ^ 2) * R1fn s) s := by
    have ha : HasDerivAt (fun w : ℂ => (2 : ℂ) / (w + 1) ^ 2) (-(4 : ℂ) / (s + 1) ^ 3) s :=
      ((hp2.const_mul (2 : ℂ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by ring)).congr_deriv (by ring)
    exact ha.fun_mul (hR_hd s hs)
  have h2 : HasDerivAt (fun w : ℂ => ((w - 1) / (w + 1)) * R1fn w)
      (((2 : ℂ) / (s + 1) ^ 2) * R1fn s + ((s - 1) / (s + 1)) * R2fn s) s :=
    hq.fun_mul (hR1_hd s hs)
  have h3 : HasDerivAt (fun w : ℂ => (-(1 : ℂ) / (w + 1) ^ 2) * Cfn w)
      (((2 : ℂ) / (s + 1) ^ 3) * Cfn s + (-(1 : ℂ) / (s + 1) ^ 2) * (-lC * Cfn s)) s := by
    have ha : HasDerivAt (fun w : ℂ => -(1 : ℂ) / (w + 1) ^ 2) ((2 : ℂ) / (s + 1) ^ 3) s :=
      (hp2.fun_neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by ring)).congr_deriv (by ring)
    exact ha.fun_mul (hC_hd s)
  have h4 : HasDerivAt (fun w : ℂ => ((1 : ℂ) / (w + 1)) * (-lC * Cfn w))
      ((-(1 : ℂ) / (s + 1) ^ 2) * (-lC * Cfn s) + ((1 : ℂ) / (s + 1)) * (-lC * (-lC * Cfn s))) s :=
    hp1.fun_mul ((hC_hd s).const_mul (-lC))
  rw [(((h1.fun_add h2).fun_add h3).fun_add h4).deriv]
  dsimp [Rfn, R1fn, R2fn, Cfn, lC]; ring

lemma norm_sub_one_div_add_one_le_one {s : ℂ} (hs : 0 ≤ s.re) : ‖(s - 1) / (s + 1)‖ ≤ 1 := by
  have hsp : 0 < ‖s + 1‖ := norm_pos_iff.mpr fun h => by have := congrArg Complex.re h; simp at this; linarith
  rw [norm_div, div_le_one hsp]
  have hsq : ‖s - 1‖ ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.add_re, Complex.add_im, add_zero]
    nlinarith
  nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]

lemma norm_deriv2_g0_le_z1 {s : ℂ}
    (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 12) (hs1 : s ≠ 1) :
    ‖deriv (deriv g0_func) s‖ ≤ 65 := by
  rw [deriv2_g0_func_eq_M 3 (by omega) (by omega) (by linarith) hs1]
  have h1 := norm_H_em4_reg_bounds_M3 (r := 1) (by omega) (by omega) hre1 hre2 him
  have h3 := norm_H_em4_reg_bounds_M3 (r := 3) (by omega) (by omega) hre1 hre2 him
  have h5 := norm_H_em4_reg_bounds_M3 (r := 5) (by omega) (by omega) hre1 hre2 him
  have h7 := norm_H_em4_reg_bounds_M3 (r := 7) (by omega) (by omega) hre1 hre2 him
  norm_num at h1 h3 h5 h7
  have hR0 : ‖H_em4_reg 1 3 s + H_em4_reg 3 3 s + H_em4_reg 5 3 s + H_em4_reg 7 3 s‖ ≤ 1307 / 100 := by
    have htri := norm_add4_le (H_em4_reg 1 3 s) (H_em4_reg 3 3 s) (H_em4_reg 5 3 s) (H_em4_reg 7 3 s)
    linarith [h1.1, h3.1, h5.1, h7.1]
  have hR1 : ‖H_em4_reg_d1 1 3 s + H_em4_reg_d1 3 3 s + H_em4_reg_d1 5 3 s + H_em4_reg_d1 7 3 s‖ ≤ 956 / 100 := by
    have htri := norm_add4_le (H_em4_reg_d1 1 3 s) (H_em4_reg_d1 3 3 s) (H_em4_reg_d1 5 3 s) (H_em4_reg_d1 7 3 s)
    linarith [h1.2.1, h3.2.1, h5.2.1, h7.2.1]
  have hR2 : ‖H_em4_reg_d2 1 3 s + H_em4_reg_d2 3 3 s + H_em4_reg_d2 5 3 s + H_em4_reg_d2 7 3 s‖ ≤ 2559 / 100 := by
    have htri := norm_add4_le (H_em4_reg_d2 1 3 s) (H_em4_reg_d2 3 3 s) (H_em4_reg_d2 5 3 s) (H_em4_reg_d2 7 3 s)
    linarith [h1.2.2, h3.2.2, h5.2.2, h7.2.2]
  have hsp1 : (33 / 20 : ℝ) ≤ ‖s + 1‖ := by
    have h := Complex.abs_re_le_norm (s + 1)
    simp only [Complex.add_re, Complex.one_re] at h
    rw [abs_of_pos (by linarith)] at h; linarith
  have hinv1 : 1 / ‖s + 1‖ ≤ 20 / 33 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hinv2 : 1 / ‖s + 1‖ ^ 2 ≤ (20 / 33) ^ 2 := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hinv1 2
  have hinv3 : 1 / ‖s + 1‖ ^ 3 ≤ (20 / 33) ^ 3 := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hinv1 3
  have h24p : (24 : ℝ) ^ (7 / 20 : ℝ) ≤ 3044 / 1000 := by
    have h : ((24 : ℝ) ^ (7 / 20 : ℝ)) ^ (20 : ℕ) ≤ (3044 / 1000 : ℝ) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast ((24 : ℝ) ^ (7 / 20 : ℝ)) 20, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
  have hC0 : ‖(((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2‖ ≤ 1522 / 1000 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hcast : (((8 * 3 : ℕ) : ℂ) ^ (1 - s)) = ((24 : ℝ) : ℂ) ^ (1 - s) := by push_cast; norm_num
    rw [hcast, norm_ofReal_cpow (by norm_num)]
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    rw [hre]
    have hle : (24 : ℝ) ^ (1 - s.re) ≤ (24 : ℝ) ^ (7 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hlC : ‖(Real.log (8 * 3 : ℕ) : ℂ)‖ ≤ 319 / 100 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have h24 : ((8 * 3 : ℕ) : ℝ) = 2 ^ (3 : ℕ) * 3 := by norm_num
    rw [h24, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lt_bound, log_three_lt_bound]
  have hq := norm_sub_one_div_add_one_le_one (show 0 ≤ s.re by linarith)
  have htri : ‖(-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 3 s + H_em4_reg 3 3 s + H_em4_reg 5 3 s + H_em4_reg 7 3 s) +
      ((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 3 s + H_em4_reg_d1 3 3 s + H_em4_reg_d1 5 3 s + H_em4_reg_d1 7 3 s) +
      ((s - 1) / (s + 1)) * (H_em4_reg_d2 1 3 s + H_em4_reg_d2 3 3 s + H_em4_reg_d2 5 3 s + H_em4_reg_d2 7 3 s) +
      ((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2) +
      ((2 : ℂ) / (s + 1) ^ 2) * ((Real.log (8 * 3 : ℕ) : ℂ) * ((((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2)) +
      ((1 : ℂ) / (s + 1)) * ((Real.log (8 * 3 : ℕ) : ℂ) ^ 2 * ((((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2))‖ ≤
      (4 * (20 / 33) ^ 3) * (1307 / 100) + (4 * (20 / 33) ^ 2) * (956 / 100) + 1 * (2559 / 100) +
      (2 * (20 / 33) ^ 3) * (1522 / 1000) + (2 * (20 / 33) ^ 2) * ((319 / 100) * (1522 / 1000)) +
      (20 / 33) * ((319 / 100) ^ 2 * (1522 / 1000)) := by
    have h6 := norm_add_le
      ((-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 3 s + H_em4_reg 3 3 s + H_em4_reg 5 3 s + H_em4_reg 7 3 s) +
        ((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 3 s + H_em4_reg_d1 3 3 s + H_em4_reg_d1 5 3 s + H_em4_reg_d1 7 3 s) +
        ((s - 1) / (s + 1)) * (H_em4_reg_d2 1 3 s + H_em4_reg_d2 3 3 s + H_em4_reg_d2 5 3 s + H_em4_reg_d2 7 3 s) +
        ((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2) +
        ((2 : ℂ) / (s + 1) ^ 2) * ((Real.log (8 * 3 : ℕ) : ℂ) * ((((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2)))
      (((1 : ℂ) / (s + 1)) * ((Real.log (8 * 3 : ℕ) : ℂ) ^ 2 * ((((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2)))
    have h5a := norm_add_le
      ((-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 3 s + H_em4_reg 3 3 s + H_em4_reg 5 3 s + H_em4_reg 7 3 s) +
        ((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 3 s + H_em4_reg_d1 3 3 s + H_em4_reg_d1 5 3 s + H_em4_reg_d1 7 3 s) +
        ((s - 1) / (s + 1)) * (H_em4_reg_d2 1 3 s + H_em4_reg_d2 3 3 s + H_em4_reg_d2 5 3 s + H_em4_reg_d2 7 3 s) +
        ((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2))
      (((2 : ℂ) / (s + 1) ^ 2) * ((Real.log (8 * 3 : ℕ) : ℂ) * ((((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2)))
    have h4a := norm_add4_le
      ((-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 3 s + H_em4_reg 3 3 s + H_em4_reg 5 3 s + H_em4_reg 7 3 s))
      (((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 3 s + H_em4_reg_d1 3 3 s + H_em4_reg_d1 5 3 s + H_em4_reg_d1 7 3 s))
      (((s - 1) / (s + 1)) * (H_em4_reg_d2 1 3 s + H_em4_reg_d2 3 3 s + H_em4_reg_d2 5 3 s + H_em4_reg_d2 7 3 s))
      (((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2))
    have ht1 : ‖(-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 3 s + H_em4_reg 3 3 s + H_em4_reg 5 3 s + H_em4_reg 7 3 s)‖ ≤
        (4 * (20 / 33) ^ 3) * (1307 / 100) := by
      rw [norm_mul, norm_div, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, div_eq_mul_one_div]
      gcongr
    have ht2 : ‖((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 3 s + H_em4_reg_d1 3 3 s + H_em4_reg_d1 5 3 s + H_em4_reg_d1 7 3 s)‖ ≤
        (4 * (20 / 33) ^ 2) * (956 / 100) := by
      rw [norm_mul, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, div_eq_mul_one_div]
      gcongr
    have ht3 : ‖((s - 1) / (s + 1)) * (H_em4_reg_d2 1 3 s + H_em4_reg_d2 3 3 s + H_em4_reg_d2 5 3 s + H_em4_reg_d2 7 3 s)‖ ≤
        1 * (2559 / 100) := by
      rw [norm_mul]; gcongr
    have ht4 : ‖((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2)‖ ≤
        (2 * (20 / 33) ^ 3) * (1522 / 1000) := by
      rw [norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow, div_eq_mul_one_div]
      gcongr
    have ht5 : ‖((2 : ℂ) / (s + 1) ^ 2) * ((Real.log (8 * 3 : ℕ) : ℂ) * ((((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2))‖ ≤
        (2 * (20 / 33) ^ 2) * ((319 / 100) * (1522 / 1000)) := by
      rw [norm_mul, norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow, div_eq_mul_one_div]
      gcongr
    have ht6 : ‖((1 : ℂ) / (s + 1)) * ((Real.log (8 * 3 : ℕ) : ℂ) ^ 2 * ((((8 * 3 : ℕ) : ℂ) ^ (1 - s)) / 2))‖ ≤
        (20 / 33) * ((319 / 100) ^ 2 * (1522 / 1000)) := by
      rw [norm_mul, norm_mul, norm_pow, norm_div, norm_one]
      gcongr
    linarith [h6, h5a, h4a, ht1, ht2, ht3, ht4, ht5, ht6]
  linarith [htri, show (4 * (20 / 33 : ℝ) ^ 3) * (1307 / 100) + (4 * (20 / 33) ^ 2) * (956 / 100) + 1 * (2559 / 100) +
      (2 * (20 / 33) ^ 3) * (1522 / 1000) + (2 * (20 / 33) ^ 2) * ((319 / 100) * (1522 / 1000)) +
      (20 / 33) * ((319 / 100) ^ 2 * (1522 / 1000)) ≤ 65 by norm_num]

lemma norm_deriv2_g0_le_z2 {s : ℂ}
    (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him1 : 12 ≤ |s.im|) (him2 : |s.im| ≤ 40) :
    ‖deriv (deriv g0_func) s‖ ≤ 66 := by
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at him1; simp at him1; linarith
  rw [deriv2_g0_func_eq_M 8 (by omega) (by omega) (by linarith) hs1]
  have h1 := norm_H_em4_reg_bounds_M8 (r := 1) (by omega) (by omega) hre1 hre2 him2
  have h3 := norm_H_em4_reg_bounds_M8 (r := 3) (by omega) (by omega) hre1 hre2 him2
  have h5 := norm_H_em4_reg_bounds_M8 (r := 5) (by omega) (by omega) hre1 hre2 him2
  have h7 := norm_H_em4_reg_bounds_M8 (r := 7) (by omega) (by omega) hre1 hre2 him2
  norm_num at h1 h3 h5 h7
  have hR0 : ‖H_em4_reg 1 8 s + H_em4_reg 3 8 s + H_em4_reg 5 8 s + H_em4_reg 7 8 s‖ ≤ 34 := by
    have htri := norm_add4_le (H_em4_reg 1 8 s) (H_em4_reg 3 8 s) (H_em4_reg 5 8 s) (H_em4_reg 7 8 s)
    linarith [h1.1, h3.1, h5.1, h7.1]
  have hR1 : ‖H_em4_reg_d1 1 8 s + H_em4_reg_d1 3 8 s + H_em4_reg_d1 5 8 s + H_em4_reg_d1 7 8 s‖ ≤ 25 := by
    have htri := norm_add4_le (H_em4_reg_d1 1 8 s) (H_em4_reg_d1 3 8 s) (H_em4_reg_d1 5 8 s) (H_em4_reg_d1 7 8 s)
    linarith [h1.2.1, h3.2.1, h5.2.1, h7.2.1]
  have hR2 : ‖H_em4_reg_d2 1 8 s + H_em4_reg_d2 3 8 s + H_em4_reg_d2 5 8 s + H_em4_reg_d2 7 8 s‖ ≤ 60 := by
    have htri := norm_add4_le (H_em4_reg_d2 1 8 s) (H_em4_reg_d2 3 8 s) (H_em4_reg_d2 5 8 s) (H_em4_reg_d2 7 8 s)
    linarith [h1.2.2, h3.2.2, h5.2.2, h7.2.2]
  have hsp1 : (12 : ℝ) ≤ ‖s + 1‖ := by
    have h := Complex.abs_im_le_norm (s + 1)
    simp only [Complex.add_im, Complex.one_im, add_zero] at h
    linarith
  have hinv1 : 1 / ‖s + 1‖ ≤ 1 / 12 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hinv2 : 1 / ‖s + 1‖ ^ 2 ≤ (1 / 12) ^ 2 := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hinv1 2
  have hinv3 : 1 / ‖s + 1‖ ^ 3 ≤ (1 / 12) ^ 3 := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hinv1 3
  have h64p : (64 : ℝ) ^ (7 / 20 : ℝ) ≤ 430 / 100 := by
    have h : ((64 : ℝ) ^ (7 / 20 : ℝ)) ^ (20 : ℕ) ≤ (430 / 100 : ℝ) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast ((64 : ℝ) ^ (7 / 20 : ℝ)) 20, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
  have hC0 : ‖(((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2‖ ≤ 215 / 100 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hcast : (((8 * 8 : ℕ) : ℂ) ^ (1 - s)) = ((64 : ℝ) : ℂ) ^ (1 - s) := by push_cast; norm_num
    rw [hcast, norm_ofReal_cpow (by norm_num)]
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    rw [hre]
    have hle : (64 : ℝ) ^ (1 - s.re) ≤ (64 : ℝ) ^ (7 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hlC : ‖(Real.log (8 * 8 : ℕ) : ℂ)‖ ≤ 416 / 100 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have h64 : ((8 * 8 : ℕ) : ℝ) = 2 ^ (6 : ℕ) := by norm_num
    rw [h64, Real.log_pow]
    push_cast; linarith [log_two_lt_bound]
  have hq := norm_sub_one_div_add_one_le_one (show 0 ≤ s.re by linarith)
  have h6 := norm_add_le
    ((-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 8 s + H_em4_reg 3 8 s + H_em4_reg 5 8 s + H_em4_reg 7 8 s) +
      ((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 8 s + H_em4_reg_d1 3 8 s + H_em4_reg_d1 5 8 s + H_em4_reg_d1 7 8 s) +
      ((s - 1) / (s + 1)) * (H_em4_reg_d2 1 8 s + H_em4_reg_d2 3 8 s + H_em4_reg_d2 5 8 s + H_em4_reg_d2 7 8 s) +
      ((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2) +
      ((2 : ℂ) / (s + 1) ^ 2) * ((Real.log (8 * 8 : ℕ) : ℂ) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2)))
    (((1 : ℂ) / (s + 1)) * ((Real.log (8 * 8 : ℕ) : ℂ) ^ 2 * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2)))
  have h5a := norm_add_le
    ((-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 8 s + H_em4_reg 3 8 s + H_em4_reg 5 8 s + H_em4_reg 7 8 s) +
      ((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 8 s + H_em4_reg_d1 3 8 s + H_em4_reg_d1 5 8 s + H_em4_reg_d1 7 8 s) +
      ((s - 1) / (s + 1)) * (H_em4_reg_d2 1 8 s + H_em4_reg_d2 3 8 s + H_em4_reg_d2 5 8 s + H_em4_reg_d2 7 8 s) +
      ((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2))
    (((2 : ℂ) / (s + 1) ^ 2) * ((Real.log (8 * 8 : ℕ) : ℂ) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2)))
  have h4a := norm_add4_le
    ((-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 8 s + H_em4_reg 3 8 s + H_em4_reg 5 8 s + H_em4_reg 7 8 s))
    (((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 8 s + H_em4_reg_d1 3 8 s + H_em4_reg_d1 5 8 s + H_em4_reg_d1 7 8 s))
    (((s - 1) / (s + 1)) * (H_em4_reg_d2 1 8 s + H_em4_reg_d2 3 8 s + H_em4_reg_d2 5 8 s + H_em4_reg_d2 7 8 s))
    (((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2))
  have ht1 : ‖(-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 8 s + H_em4_reg 3 8 s + H_em4_reg 5 8 s + H_em4_reg 7 8 s)‖ ≤
      (4 * (1 / 12) ^ 3) * 34 := by
    rw [norm_mul, norm_div, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, div_eq_mul_one_div]; gcongr
  have ht2 : ‖((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 8 s + H_em4_reg_d1 3 8 s + H_em4_reg_d1 5 8 s + H_em4_reg_d1 7 8 s)‖ ≤
      (4 * (1 / 12) ^ 2) * 25 := by
    rw [norm_mul, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, div_eq_mul_one_div]; gcongr
  have ht3 : ‖((s - 1) / (s + 1)) * (H_em4_reg_d2 1 8 s + H_em4_reg_d2 3 8 s + H_em4_reg_d2 5 8 s + H_em4_reg_d2 7 8 s)‖ ≤
      1 * 60 := by
    rw [norm_mul]; gcongr
  have ht4 : ‖((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2)‖ ≤
      (2 * (1 / 12) ^ 3) * (215 / 100) := by
    rw [norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow, div_eq_mul_one_div]; gcongr
  have ht5 : ‖((2 : ℂ) / (s + 1) ^ 2) * ((Real.log (8 * 8 : ℕ) : ℂ) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2))‖ ≤
      (2 * (1 / 12) ^ 2) * ((416 / 100) * (215 / 100)) := by
    rw [norm_mul, norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow, div_eq_mul_one_div]; gcongr
  have ht6 : ‖((1 : ℂ) / (s + 1)) * ((Real.log (8 * 8 : ℕ) : ℂ) ^ 2 * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2))‖ ≤
      (1 / 12) * ((416 / 100) ^ 2 * (215 / 100)) := by
    rw [norm_mul, norm_mul, norm_pow, norm_div, norm_one]; gcongr
  linarith [h6, h5a, h4a, ht1, ht2, ht3, ht4, ht5, ht6, show (4 * (1 / 12 : ℝ) ^ 3) * 34 + (4 * (1 / 12) ^ 2) * 25 + 1 * 60 +
      (2 * (1 / 12) ^ 3) * (215 / 100) + (2 * (1 / 12) ^ 2) * ((416 / 100) * (215 / 100)) +
      (1 / 12) * ((416 / 100) ^ 2 * (215 / 100)) ≤ 66 by norm_num]


private lemma norm_H_em4_reg_M8_T60_prep {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 60) :
    Real.log ((8 * 8 + r : ℕ) : ℝ) ≤ 429 / 100 ∧
    ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 665 / 10000 ∧
    ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 103 / 100000 ∧
    ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 245 / 1000000000 ∧
    (8 * (8 : ℝ)) ^ (-s.re) ≤ 672 / 10000 ∧
    ‖s‖ ≤ 601 / 10 ∧ ‖s + 1‖ ≤ 601 / 10 ∧
    ‖P4 s‖ ≤ 13120000 ∧ ‖P4_d1 s‖ ≤ 872000 ∧ ‖P4_d2 s‖ ≤ 43500 ∧
    ‖s * (s + 1) * (s + 2)‖ ≤ 218000 ∧ ‖3 * s ^ 2 + 6 * s + 2‖ ≤ 10900 ∧
    (8 * (8 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3) ≤ (245 / 1000000000) / (73 / 20) ∧
    ‖B4_int r 8 0 s‖ ≤ (1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) ∧
    ‖B4_int r 8 1 s‖ ≤ (1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * (429 / 100 + 20 / 73) ∧
    ‖B4_int r 8 2 s‖ ≤ (1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) *
      ((429 / 100) ^ 2 + 2 * (429 / 100) * (20 / 73) + 2 * (20 / 73) ^ 2) := by
  have hs3 : -3 < s.re := by linarith
  have h64pow : (64 : ℝ) ^ (-(13 : ℝ) / 20) ≤ 672 / 10000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65pow0 : (65 : ℝ) ^ (-(13 : ℝ) / 20) ≤ 665 / 10000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65pow1 : (65 : ℝ) ^ (-(33 : ℝ) / 20) ≤ 103 / 100000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65pow3 : (65 : ℝ) ^ (-(73 : ℝ) / 20) ≤ 245 / 1000000000 :=
    rpow_neg_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hBge : (65 : ℝ) ≤ (8 * 8 + r : ℕ) := by exact_mod_cast (show 65 ≤ 8 * 8 + r by omega)
  have hBle : ((8 * 8 + r : ℕ) : ℝ) ≤ 71 := by exact_mod_cast (show 8 * 8 + r ≤ 71 by omega)
  have hlogB : Real.log ((8 * 8 + r : ℕ) : ℝ) ≤ 429 / 100 :=
    le_trans (Real.log_le_log (by linarith) hBle) log_le_71.le
  have hlogB_nn : 0 ≤ Real.log ((8 * 8 + r : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_eq : Real.log (8 * (8 : ℝ) + (r : ℝ)) = Real.log ((8 * 8 + r : ℕ) : ℝ) := by congr 1; push_cast; ring
  have hBpow0 : ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 665 / 10000 := by
    have hcast : (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) = ((((8 * 8 + r : ℕ) : ℝ) : ℂ) ^ (-s)) := by push_cast; rfl
    rw [hcast, norm_ofReal_cpow (by linarith)]; simp only [neg_re]
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hBge (by linarith))
      (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h65pow0)
  have hBpow1 : ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 103 / 100000 := by
    have hcast : (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)) = ((((8 * 8 + r : ℕ) : ℝ) : ℂ) ^ (-s - 1)) := by push_cast; rfl
    rw [hcast, norm_ofReal_cpow (by linarith)]
    have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
    rw [hre]
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hBge (by linarith))
      (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h65pow1)
  have hBpow3 : ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 245 / 1000000000 := by
    have hcast : (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)) = ((((8 * 8 + r : ℕ) : ℝ) : ℂ) ^ (-s - 3)) := by push_cast; rfl
    rw [hcast, norm_ofReal_cpow (by linarith)]
    have hre : (-s - 3 : ℂ).re = -s.re - 3 := by simp
    rw [hre]
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hBge (by linarith))
      (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h65pow3)
  have hpow64 : (8 * (8 : ℝ)) ^ (-s.re) ≤ 672 / 10000 := by
    rw [show (8 * (8 : ℝ)) = 64 by norm_num]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h64pow
  have hn0 : ‖s‖ ≤ 601 / 10 := by
    simpa using norm_add_nat_le (a := 0) (by linarith) hre2 le_rfl him (by norm_num) (by norm_num) (by norm_num)
  have hn1 : ‖s + 1‖ ≤ 601 / 10 := by
    simpa using norm_add_nat_le (a := 1) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hn2 : ‖s + 2‖ ≤ 602 / 10 := by
    simpa using norm_add_nat_le (a := 2) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hn3 : ‖s + 3‖ ≤ 603 / 10 := by
    simpa using norm_add_nat_le (a := 3) (by linarith) hre2 (by norm_num) him (by norm_num) (by norm_num) (by norm_num)
  have hP0 : ‖P4 s‖ ≤ 13120000 := by
    unfold P4; simp only [norm_mul]
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (601/10)*(601/10)*(602/10)*(603/10) := by gcongr
      _ ≤ 13120000 := by norm_num
  have hP1 : ‖P4_d1 s‖ ≤ 872000 := by
    unfold P4_d1
    have htri := norm_add4_le ((s + 1) * (s + 2) * (s + 3)) (s * (s + 2) * (s + 3))
      (s * (s + 1) * (s + 3)) (s * (s + 1) * (s + 2))
    simp only [norm_mul] at htri
    have x1 : ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (601/10)*(602/10)*(603/10) := by gcongr
    have x2 : ‖s‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (601/10)*(602/10)*(603/10) := by gcongr
    have x3 : ‖s‖ * ‖s + 1‖ * ‖s + 3‖ ≤ (601/10)*(601/10)*(603/10) := by gcongr
    have x4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ (601/10)*(601/10)*(602/10) := by gcongr
    linarith [htri, x1, x2, x3, x4]
  have hP2 : ‖P4_d2 s‖ ≤ 43500 := by
    unfold P4_d2; rw [norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have htri : ‖(s + 2) * (s + 3) + (s + 1) * (s + 3) + (s + 1) * (s + 2) + s * (s + 3) + s * (s + 2) + s * (s + 1)‖ ≤
        ‖s + 2‖ * ‖s + 3‖ + ‖s + 1‖ * ‖s + 3‖ + ‖s + 1‖ * ‖s + 2‖ + ‖s‖ * ‖s + 3‖ + ‖s‖ * ‖s + 2‖ + ‖s‖ * ‖s + 1‖ := by
      simp only [← norm_mul]
      exact le_trans (norm_add_le _ _) (add_le_add
        (le_trans (norm_add_le _ _) (add_le_add
          (le_trans (norm_add_le _ _) (add_le_add
            (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    have x1 : ‖s + 2‖ * ‖s + 3‖ ≤ (602/10)*(603/10) := by gcongr
    have x2 : ‖s + 1‖ * ‖s + 3‖ ≤ (601/10)*(603/10) := by gcongr
    have x3 : ‖s + 1‖ * ‖s + 2‖ ≤ (601/10)*(602/10) := by gcongr
    have x4 : ‖s‖ * ‖s + 3‖ ≤ (601/10)*(603/10) := by gcongr
    have x5 : ‖s‖ * ‖s + 2‖ ≤ (601/10)*(602/10) := by gcongr
    have x6 : ‖s‖ * ‖s + 1‖ ≤ (601/10)*(601/10) := by gcongr
    linarith [htri, x1, x2, x3, x4, x5, x6]
  have hP3 : ‖s * (s + 1) * (s + 2)‖ ≤ 218000 := by
    simp only [norm_mul]
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ (601/10)*(601/10)*(602/10) := by gcongr
      _ ≤ 218000 := by norm_num
  have hP3' : ‖3 * s ^ 2 + 6 * s + 2‖ ≤ 10900 := by
    have h1 : 3 * s ^ 2 + 6 * s + 2 = (s + 1) * (s + 2) + s * (s + 2) + s * (s + 1) := by ring
    rw [h1]
    have htri := norm_add3_le ((s + 1) * (s + 2)) (s * (s + 2)) (s * (s + 1))
    simp only [norm_mul] at htri
    have x1 : ‖s + 1‖ * ‖s + 2‖ ≤ (601/10)*(602/10) := by gcongr
    have x2 : ‖s‖ * ‖s + 2‖ ≤ (601/10)*(602/10) := by gcongr
    have x3 : ‖s‖ * ‖s + 1‖ ≤ (601/10)*(601/10) := by gcongr
    linarith [htri, x1, x2, x3]
  have hb65 : (8 * (8 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3) ≤ (245 / 1000000000) / (73 / 20) := by
    have hge : (65 : ℝ) ≤ 8 * (8 : ℝ) + (r : ℝ) := by exact_mod_cast (show 65 ≤ 8 * 8 + r by omega)
    have hpow : (8 * (8 : ℝ) + (r : ℝ)) ^ (-s.re - 3) ≤ (65 : ℝ) ^ (-(73 : ℝ) / 20) :=
      le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by linarith))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    exact div_le_div₀ (by positivity) (le_trans hpow h65pow3) (by norm_num) (by linarith)
  have hinv : 1 / (s.re + 3) ≤ 20 / 73 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hB0 : ‖B4_int r 8 0 s‖ ≤ (1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) := by
    refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_0 r 8 (by omega) hs3) ?_
    rw [mul30_div8_eq]
    exact mul_le_mul_of_nonneg_left hb65 (by norm_num)
  have hB1 : ‖B4_int r 8 1 s‖ ≤ (1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * (429 / 100 + 20 / 73) := by
    refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_1 r 8 (by omega) hs3) ?_
    rw [hlog_eq, mul30_div8_eq]
    have hnn1 : 0 ≤ Real.log ((8 * 8 + r : ℕ) : ℝ) + 1 / (s.re + 3) := add_nonneg hlogB_nn (by positivity)
    have hnn2 : 0 ≤ (1 / 240 : ℝ) * ((8 * (8 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := by positivity
    gcongr
  have hB2 : ‖B4_int r 8 2 s‖ ≤ (1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) *
      ((429 / 100) ^ 2 + 2 * (429 / 100) * (20 / 73) + 2 * (20 / 73) ^ 2) := by
    refine le_trans (by simpa only [Nat.cast_ofNat] using norm_B4_int_le_2 r 8 (by omega) hs3) ?_
    rw [hlog_eq, mul30_div8_eq,
      show 2 * Real.log ((8 * 8 + r : ℕ) : ℝ) / (s.re + 3) = 2 * Real.log ((8 * 8 + r : ℕ) : ℝ) * (1 / (s.re + 3)) by ring,
      show (2 : ℝ) / (s.re + 3) ^ 2 = 2 * (1 / (s.re + 3)) ^ 2 by rw [one_div_pow]; ring]
    have hnn1 : 0 ≤ (Real.log ((8 * 8 + r : ℕ) : ℝ)) ^ 2 + 2 * Real.log ((8 * 8 + r : ℕ) : ℝ) * (1 / (s.re + 3)) + 2 * (1 / (s.re + 3)) ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 / 240 : ℝ) * ((8 * (8 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := by positivity
    gcongr
  exact ⟨hlogB, hBpow0, hBpow1, hBpow3, hpow64, hn0, hn1, hP0, hP1, hP2, hP3, hP3', hb65, hB0, hB1, hB2⟩

private lemma norm_H_em4_reg_M8_T60_d0 {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 60) :
    ‖H_em4_reg r 8 s‖ ≤ 8 + (r : ℝ) / 100 + 8 / 10 := by
  obtain ⟨_, hBpow0, hBpow1, hBpow3, hpow64, hn0, _, hP0, _, _, hP3, _, hb65, _, _, _⟩ :=
    norm_H_em4_reg_M8_T60_prep hr1 hr7 hre1 hre2 him
  have hs3 : -3 < s.re := by linarith
  have hs0 : 0 ≤ s.re := by linarith
  have hc32 : ‖(32 / 45 : ℂ)‖ = 32 / 45 := by
    rw [show (32 / 45 : ℂ) = ((32 / 45 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  unfold H_em4_reg
  have hfin : ‖∑ k ∈ Finset.range 8, (((8 * k + r : ℕ) : ℂ) ^ (-s))‖ ≤ 8 := by
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ k ∈ Finset.range 8, ‖(((8 * k + r : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ _k ∈ Finset.range 8, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hn1 : (1 : ℝ) ≤ (8 * k + r : ℕ) := by exact_mod_cast (show 1 ≤ 8 * k + r by omega)
          have hcast : (((8 * k + r : ℕ) : ℂ) ^ (-s)) = ((((8 * k + r : ℕ) : ℝ) : ℂ) ^ (-s)) := by push_cast; rfl
          rw [hcast, norm_ofReal_cpow (by linarith)]; simp only [neg_re]
          exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      _ = 8 := by simp
  have hpf : ‖poleFree r 8 s‖ ≤ (r : ℝ) / 100 := by
    rw [← poleFreeLogPow_zero]
    have h := norm_poleFreeLogPow_le r 8 0 (by omega) hs0
    simp only [pow_zero, mul_one, Nat.cast_ofNat] at h
    calc ‖poleFreeLogPow r 8 0 s‖ ≤ ((r : ℝ) / 8) * (8 * (8 : ℝ)) ^ (-s.re) := h
      _ ≤ ((r : ℝ) / 8) * (672 / 10000) := by gcongr
      _ ≤ (r : ℝ) / 100 := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
  have ht2 : ‖(1 / 2 : ℂ) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 4 / 100 := by
    rw [norm_mul, hc12]; linarith
  have ht3 : ‖((8 : ℂ) * s / 12) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 5 / 100 := by
    rw [show ((8 : ℂ) * s / 12) = (2 / 3 : ℂ) * s by ring, norm_mul, norm_mul, hc23]
    calc (2 / 3 : ℝ) * ‖s‖ * ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖
        ≤ (2 / 3) * (601 / 10) * (103 / 100000) := by gcongr
      _ ≤ 5 / 100 := by norm_num
  have ht4 : ‖((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 4 / 100 := by
    rw [show ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) = (32 / 45 : ℂ) * (s * (s + 1) * (s + 2)) by ring,
      norm_mul, norm_mul, hc32]
    calc (32 / 45 : ℝ) * ‖s * (s + 1) * (s + 2)‖ * ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖
        ≤ (32 / 45) * 218000 * (245 / 1000000000) := by gcongr
      _ ≤ 4 / 100 := by norm_num
  have hrem : ‖H_em4_rem r 8 s‖ ≤ 63 / 100 := by
    have h := norm_H_em4_rem_le r 8 (by omega) hs3
    simp only [Nat.cast_ofNat] at h
    have hP : ‖s * (s + 1) * (s + 2) * (s + 3)‖ ≤ 13120000 := hP0
    calc ‖H_em4_rem r 8 s‖
        ≤ ((512 : ℝ) / 720) * ‖s * (s + 1) * (s + 2) * (s + 3)‖ *
            ((8 * (8 : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := h
      _ ≤ ((512 : ℝ) / 720) * 13120000 * ((245 / 1000000000) / (73 / 20)) := by gcongr
      _ ≤ 63 / 100 := by norm_num
  have htri := norm_add_le
    ((∑ k ∈ Finset.range 8, (((8 * k + r : ℕ) : ℂ) ^ (-s))) + poleFree r 8 s +
      (1 / 2 : ℂ) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) +
      ((8 : ℂ) * s / 12) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)) -
      ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)))
    (H_em4_rem r 8 s)
  have htri2 := norm_sub_le
    ((∑ k ∈ Finset.range 8, (((8 * k + r : ℕ) : ℂ) ^ (-s))) + poleFree r 8 s +
      (1 / 2 : ℂ) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) +
      ((8 : ℂ) * s / 12) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)))
    (((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)))
  have htri3 := norm_add4_le
    (∑ k ∈ Finset.range 8, (((8 * k + r : ℕ) : ℂ) ^ (-s))) (poleFree r 8 s)
    ((1 / 2 : ℂ) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)))
    (((8 : ℂ) * s / 12) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)))
  linarith [htri, htri2, htri3, hfin, hpf, ht2, ht3, ht4, hrem]

private lemma norm_H_em4_reg_M8_T60_d1 {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 60) :
    ‖H_em4_reg_d1 r 8 s‖ ≤ (if r = 1 then 7 * (57 / 100) else 8 * (57 / 100)) + (r : ℝ) / 25 + 35 / 10 := by
  obtain ⟨hlogB, hBpow0, hBpow1, hBpow3, hpow64, hn0, _, hP0, hP1, _, hP3, hP3', _, hB0, hB1, _⟩ :=
    norm_H_em4_reg_M8_T60_prep hr1 hr7 hre1 hre2 him
  have hs0 : 0 ≤ s.re := by linarith
  have hBge : (65 : ℝ) ≤ (8 * 8 + r : ℕ) := by exact_mod_cast (show 65 ≤ 8 * 8 + r by omega)
  have hlogB_nn : 0 ≤ Real.log ((8 * 8 + r : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_eq : Real.log (8 * (8 : ℝ) + (r : ℝ)) = Real.log ((8 * 8 + r : ℕ) : ℝ) := by congr 1; push_cast; ring
  have hc4096 : ‖(4096 : ℂ) / 24‖ = 4096 / 24 := by
    rw [show (4096 : ℂ) / 24 = ((4096 / 24 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc32 : ‖(32 / 45 : ℂ)‖ = 32 / 45 := by
    rw [show (32 / 45 : ℂ) = ((32 / 45 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  unfold H_em4_reg_d1
  have hterm1 : ∀ n : ℕ, 1 ≤ n → ‖(-(Real.log (n : ℕ) : ℂ)) * (((n : ℕ) : ℂ) ^ (-s))‖ ≤ 57 / 100 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcast : ((n : ℕ) : ℂ) ^ (-s) = (((n : ℝ) : ℂ) ^ (-s)) := by push_cast; rfl
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hn1), hcast, norm_ofReal_cpow (by linarith)]
    simp only [neg_re]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (Real.log_nonneg hn1))
      (log_mul_rpow_sig0_le hn1)
  have hfin : ‖∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))‖ ≤
      if r = 1 then 7 * (57 / 100) else 8 * (57 / 100) := by
    refine le_trans (norm_sum_le _ _) ?_
    split_ifs with h1
    · subst h1
      rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ 8 by omega), Finset.sum_range_one]
      simp only [mul_zero, zero_add, Nat.cast_one, Real.log_one, Complex.ofReal_zero, neg_zero, zero_mul, norm_zero, zero_add]
      calc ∑ k ∈ Finset.Ico 1 8, ‖(-(Real.log (8 * k + 1 : ℕ) : ℂ)) * (((8 * k + 1 : ℕ) : ℂ) ^ (-s))‖
          ≤ ∑ _k ∈ Finset.Ico 1 8, (57 / 100 : ℝ) := Finset.sum_le_sum fun k _ => hterm1 (8 * k + 1) (by omega)
        _ = 7 * (57 / 100) := by simp
    · calc ∑ k ∈ Finset.range 8, ‖(-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))‖
          ≤ ∑ _k ∈ Finset.range 8, (57 / 100 : ℝ) := Finset.sum_le_sum fun k _ => hterm1 (8 * k + r) (by omega)
        _ = 8 * (57 / 100) := by simp
  have hpf : ‖poleFreeLogPow r 8 1 s‖ ≤ (r : ℝ) / 25 := by
    have h := norm_poleFreeLogPow_le r 8 1 (by omega) hs0
    simp only [pow_one, Nat.cast_ofNat] at h
    rw [hlog_eq] at h
    calc ‖poleFreeLogPow r 8 1 s‖
        ≤ ((r : ℝ) / 8) * Real.log ((8 * 8 + r : ℕ) : ℝ) * (8 * (8 : ℝ)) ^ (-s.re) := h
      _ ≤ ((r : ℝ) / 8) * (429 / 100) * (672 / 10000) := by gcongr
      _ ≤ (r : ℝ) / 25 := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
  have ht2 : ‖(1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 15 / 100 := by
    rw [norm_mul, norm_mul, hc12, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
    calc (1 / 2 : ℝ) * Real.log ((8 * 8 + r : ℕ) : ℝ) * ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖
        ≤ (1 / 2) * (429 / 100) * (665 / 10000) := by gcongr
      _ ≤ 15 / 100 := by norm_num
  have ht3 : ‖((2 / 3 : ℂ) * (1 - s * (Real.log (8 * 8 + r : ℕ) : ℂ))) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 18 / 100 := by
    rw [norm_mul, norm_mul, hc23]
    have hmid : ‖(1 : ℂ) - s * (Real.log (8 * 8 + r : ℕ) : ℂ)‖ ≤ 260 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      calc 1 + ‖s‖ * Real.log ((8 * 8 + r : ℕ) : ℝ) ≤ 1 + (601 / 10) * (429 / 100) := by gcongr
        _ ≤ 260 := by norm_num
    calc (2 / 3 : ℝ) * ‖(1 : ℂ) - s * (Real.log (8 * 8 + r : ℕ) : ℂ)‖ * ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖
        ≤ (2 / 3) * 260 * (103 / 100000) := by gcongr
      _ ≤ 18 / 100 := by norm_num
  have ht4 : ‖((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 8 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 17 / 100 := by
    rw [norm_mul, norm_mul, hc32]
    have hmid : ‖(3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 8 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2))‖ ≤ 950000 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      calc ‖3 * s ^ 2 + 6 * s + 2‖ + Real.log ((8 * 8 + r : ℕ) : ℝ) * ‖s * (s + 1) * (s + 2)‖
          ≤ 10900 + (429 / 100) * 218000 := by gcongr
        _ ≤ 950000 := by norm_num
    calc (32 / 45 : ℝ) * ‖(3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 8 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2))‖ *
          ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖
        ≤ (32 / 45) * 950000 * (245 / 1000000000) := by gcongr
      _ ≤ 17 / 100 := by norm_num
  have hrem1 : ‖H_em4_rem_d1 r 8 s‖ ≤ 300 / 100 := by
    unfold H_em4_rem_d1; rw [norm_mul, norm_neg, hc4096]
    have htri : ‖P4_d1 s * B4_int r 8 0 s + P4 s * B4_int r 8 1 s‖ ≤
        872000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20))) +
        13120000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * (429 / 100 + 20 / 73)) := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul]; gcongr
    calc (4096 / 24 : ℝ) * ‖P4_d1 s * B4_int r 8 0 s + P4 s * B4_int r 8 1 s‖
        ≤ (4096 / 24 : ℝ) * (872000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20))) +
            13120000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * (429 / 100 + 20 / 73))) := by gcongr
      _ ≤ 300 / 100 := by norm_num
  have htri := norm_add_le
    ((∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      poleFreeLogPow r 8 1 s +
      (1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (1 - s * (Real.log (8 * 8 + r : ℕ) : ℂ))) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)) -
      ((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 8 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)))
    (H_em4_rem_d1 r 8 s)
  have htri2 := norm_sub_le
    ((∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      poleFreeLogPow r 8 1 s +
      (1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (1 - s * (Real.log (8 * 8 + r : ℕ) : ℂ))) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)))
    (((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * 8 + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)))
  have htri3 := norm_add4_le
    (∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s)))
    (poleFreeLogPow r 8 1 s)
    ((1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)))
    (((2 / 3 : ℂ) * (1 - s * (Real.log (8 * 8 + r : ℕ) : ℂ))) * (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)))
  linarith [htri, htri2, htri3, hfin, hpf, ht2, ht3, ht4, hrem1]

private lemma norm_H_em4_reg_M8_T60_d2 {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 60) :
    ‖H_em4_reg_d2 r 8 s‖ ≤ (if r = 1 then 7 * (129 / 100) else 8 * (129 / 100)) + (r : ℝ) * (16 / 100) + 1566 / 100 := by
  obtain ⟨hlogB, hBpow0, hBpow1, hBpow3, hpow64, hn0, hn1, hP0, hP1, hP2, hP3, hP3', _, hB0, hB1, hB2⟩ :=
    norm_H_em4_reg_M8_T60_prep hr1 hr7 hre1 hre2 him
  have hs0 : 0 ≤ s.re := by linarith
  have hBge : (65 : ℝ) ≤ (8 * 8 + r : ℕ) := by exact_mod_cast (show 65 ≤ 8 * 8 + r by omega)
  have hlogB_nn : 0 ≤ Real.log ((8 * 8 + r : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_eq : Real.log (8 * (8 : ℝ) + (r : ℝ)) = Real.log ((8 * 8 + r : ℕ) : ℝ) := by congr 1; push_cast; ring
  have hc4096 : ‖(4096 : ℂ) / 24‖ = 4096 / 24 := by
    rw [show (4096 : ℂ) / 24 = ((4096 / 24 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc32 : ‖(32 / 45 : ℂ)‖ = 32 / 45 := by
    rw [show (32 / 45 : ℂ) = ((32 / 45 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hc12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  unfold H_em4_reg_d2
  have hterm2 : ∀ n : ℕ, 1 ≤ n → ‖(-(Real.log (n : ℕ) : ℂ)) ^ 2 * (((n : ℕ) : ℂ) ^ (-s))‖ ≤ 129 / 100 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcast : ((n : ℕ) : ℂ) ^ (-s) = (((n : ℝ) : ℂ) ^ (-s)) := by push_cast; rfl
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hn1), hcast, norm_ofReal_cpow (by linarith)]
    simp only [neg_re]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (sq_nonneg _))
      (log_sq_mul_rpow_sig0_le hn1)
  have hfin : ‖∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))‖ ≤
      if r = 1 then 7 * (129 / 100) else 8 * (129 / 100) := by
    refine le_trans (norm_sum_le _ _) ?_
    split_ifs with h1
    · subst h1
      rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ 8 by omega), Finset.sum_range_one]
      simp only [mul_zero, zero_add, Nat.cast_one, Real.log_one, Complex.ofReal_zero, neg_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, norm_zero, zero_add]
      calc ∑ k ∈ Finset.Ico 1 8, ‖(-(Real.log (8 * k + 1 : ℕ) : ℂ)) ^ 2 * (((8 * k + 1 : ℕ) : ℂ) ^ (-s))‖
          ≤ ∑ _k ∈ Finset.Ico 1 8, (129 / 100 : ℝ) := Finset.sum_le_sum fun k _ => hterm2 (8 * k + 1) (by omega)
        _ = 7 * (129 / 100) := by simp
    · calc ∑ k ∈ Finset.range 8, ‖(-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))‖
          ≤ ∑ _k ∈ Finset.range 8, (129 / 100 : ℝ) := Finset.sum_le_sum fun k _ => hterm2 (8 * k + r) (by omega)
        _ = 8 * (129 / 100) := by simp
  have hpf : ‖poleFreeLogPow r 8 2 s‖ ≤ (r : ℝ) * (16 / 100) := by
    have h := norm_poleFreeLogPow_le r 8 2 (by omega) hs0
    simp only [Nat.cast_ofNat] at h
    rw [hlog_eq] at h
    calc ‖poleFreeLogPow r 8 2 s‖
        ≤ ((r : ℝ) / 8) * (Real.log ((8 * 8 + r : ℕ) : ℝ)) ^ 2 * (8 * (8 : ℝ)) ^ (-s.re) := h
      _ ≤ ((r : ℝ) / 8) * (429 / 100) ^ 2 * (672 / 10000) := by gcongr
      _ ≤ (r : ℝ) * (16 / 100) := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
  have ht2 : ‖(1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) ^ 2 * (((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖ ≤ 62 / 100 := by
    rw [norm_mul, norm_mul, hc12, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
    calc (1 / 2 : ℝ) * (Real.log ((8 * 8 + r : ℕ) : ℝ)) ^ 2 * ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s))‖
        ≤ (1 / 2) * (429 / 100) ^ 2 * (665 / 10000) := by gcongr
      _ ≤ 62 / 100 := by norm_num
  have ht3 : ‖((2 / 3 : ℂ) * (-2 * (Real.log (8 * 8 + r : ℕ) : ℂ) + s * (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2)) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 77 / 100 := by
    rw [norm_mul, norm_mul, hc23]
    have hmid : ‖-2 * (Real.log (8 * 8 + r : ℕ) : ℂ) + s * (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2‖ ≤ 1120 := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      calc 2 * Real.log ((8 * 8 + r : ℕ) : ℝ) + ‖s‖ * (Real.log ((8 * 8 + r : ℕ) : ℝ)) ^ 2
          ≤ 2 * (429 / 100) + (601 / 10) * (429 / 100) ^ 2 := by gcongr
        _ ≤ 1120 := by norm_num
    calc (2 / 3 : ℝ) * ‖-2 * (Real.log (8 * 8 + r : ℕ) : ℂ) + s * (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2‖ *
          ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1))‖
        ≤ (2 / 3) * 1120 * (103 / 100000) := by gcongr
      _ ≤ 77 / 100 := by norm_num
  have ht4 : ‖((32 / 45 : ℂ) * ((6 * s + 6) - 2 * (Real.log (8 * 8 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
        (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2)))) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖ ≤ 72 / 100 := by
    rw [norm_mul, norm_mul, hc32]
    have ha : ‖6 * s + 6‖ ≤ 370 := by
      rw [show (6 * s + 6 : ℂ) = 6 * (s + 1) by ring, norm_mul]; norm_num; linarith
    have hmid : ‖(6 * s + 6) - 2 * (Real.log (8 * 8 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
          (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2))‖ ≤ 4120000 := by
      refine le_trans (norm_add_le _ _) ?_
      refine le_trans (add_le_add (norm_sub_le _ _) le_rfl) ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      calc ‖6 * s + 6‖ + 2 * Real.log ((8 * 8 + r : ℕ) : ℝ) * ‖3 * s ^ 2 + 6 * s + 2‖ +
            (Real.log ((8 * 8 + r : ℕ) : ℝ)) ^ 2 * ‖s * (s + 1) * (s + 2)‖
          ≤ 370 + 2 * (429 / 100) * 10900 + (429 / 100) ^ 2 * 218000 := by gcongr
        _ ≤ 4120000 := by norm_num
    calc (32 / 45 : ℝ) * ‖(6 * s + 6) - 2 * (Real.log (8 * 8 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
          (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2))‖ * ‖(((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3))‖
        ≤ (32 / 45) * 4120000 * (245 / 1000000000) := by gcongr
      _ ≤ 72 / 100 := by norm_num
  have hrem2 : ‖H_em4_rem_d2 r 8 s‖ ≤ 1355 / 100 := by
    unfold H_em4_rem_d2; rw [norm_mul, norm_neg, hc4096]
    have htri : ‖P4_d2 s * B4_int r 8 0 s + 2 * P4_d1 s * B4_int r 8 1 s + P4 s * B4_int r 8 2 s‖ ≤
        43500 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20))) +
        2 * 872000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * (429 / 100 + 20 / 73)) +
        13120000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * ((429 / 100) ^ 2 + 2 * (429 / 100) * (20 / 73) + 2 * (20 / 73) ^ 2)) := by
      refine le_trans (norm_add3_le _ _ _) ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]; gcongr
    calc (4096 / 24 : ℝ) * ‖P4_d2 s * B4_int r 8 0 s + 2 * P4_d1 s * B4_int r 8 1 s + P4 s * B4_int r 8 2 s‖
        ≤ (4096 / 24 : ℝ) * (43500 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20))) +
            2 * 872000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * (429 / 100 + 20 / 73)) +
            13120000 * ((1 / 240 : ℝ) * ((245 / 1000000000) / (73 / 20)) * ((429 / 100) ^ 2 + 2 * (429 / 100) * (20 / 73) + 2 * (20 / 73) ^ 2))) := by gcongr
      _ ≤ 1355 / 100 := by norm_num
  have htri := norm_add_le
    ((∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      poleFreeLogPow r 8 2 s +
      (1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) ^ 2 * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (-2 * (Real.log (8 * 8 + r : ℕ) : ℂ) + s * (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2)) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)) -
      ((32 / 45 : ℂ) * ((6 * s + 6) - 2 * (Real.log (8 * 8 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
          (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2)))) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)))
    (H_em4_rem_d2 r 8 s)
  have htri2 := norm_sub_le
    ((∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
      poleFreeLogPow r 8 2 s +
      (1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) ^ 2 * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (-2 * (Real.log (8 * 8 + r : ℕ) : ℂ) + s * (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2)) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)))
    (((32 / 45 : ℂ) * ((6 * s + 6) - 2 * (Real.log (8 * 8 + r : ℕ) : ℂ) * (3 * s ^ 2 + 6 * s + 2) +
        (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2 * (s * (s + 1) * (s + 2)))) *
        (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 3)))
  have htri3 := norm_add4_le
    (∑ k ∈ Finset.range 8, (-(Real.log (8 * k + r : ℕ) : ℂ)) ^ 2 * (((8 * k + r : ℕ) : ℂ) ^ (-s)))
    (poleFreeLogPow r 8 2 s)
    ((1 / 2 : ℂ) * (-(Real.log (8 * 8 + r : ℕ) : ℂ)) ^ 2 * (((8 * 8 + r : ℕ) : ℂ) ^ (-s)))
    (((2 / 3 : ℂ) * (-2 * (Real.log (8 * 8 + r : ℕ) : ℂ) + s * (Real.log (8 * 8 + r : ℕ) : ℂ) ^ 2)) *
      (((8 * 8 + r : ℕ) : ℂ) ^ (-s - 1)))
  linarith [htri, htri2, htri3, hfin, hpf, ht2, ht3, ht4, hrem2]

lemma norm_H_em4_reg_bounds_M8_T60 {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 60) :
    ‖H_em4_reg r 8 s‖ ≤ 8 + (r : ℝ) / 100 + 8 / 10 ∧
    ‖H_em4_reg_d1 r 8 s‖ ≤ (if r = 1 then 7 * (57 / 100) else 8 * (57 / 100)) + (r : ℝ) / 25 + 35 / 10 ∧
    ‖H_em4_reg_d2 r 8 s‖ ≤ (if r = 1 then 7 * (129 / 100) else 8 * (129 / 100)) + (r : ℝ) * (16 / 100) + 1566 / 100 :=
  ⟨norm_H_em4_reg_M8_T60_d0 hr1 hr7 hre1 hre2 him,
   norm_H_em4_reg_M8_T60_d1 hr1 hr7 hre1 hre2 him,
   norm_H_em4_reg_M8_T60_d2 hr1 hr7 hre1 hre2 him⟩

lemma norm_deriv2_L_le_z3 {k : Fin 4} (hk : k ≠ 0) {s : ℂ}
    (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 60) (hs1 : s ≠ 1) :
    ‖deriv (deriv (L_func k)) s‖ ≤ 106 := by
  rw [deriv2_L_func_eq_M hk 8 (by omega) (by omega) (by linarith) hs1]
  have htri := norm_add4_le ((chiVal k 1 : ℂ) * H_em4_reg_d2 1 8 s) ((chiVal k 3 : ℂ) * H_em4_reg_d2 3 8 s)
    ((chiVal k 5 : ℂ) * H_em4_reg_d2 5 8 s) ((chiVal k 7 : ℂ) * H_em4_reg_d2 7 8 s)
  have h1 := (norm_H_em4_reg_bounds_M8_T60 (r := 1) (by omega) (by omega) hre1 hre2 him).2.2
  have h3 := (norm_H_em4_reg_bounds_M8_T60 (r := 3) (by omega) (by omega) hre1 hre2 him).2.2
  have h5 := (norm_H_em4_reg_bounds_M8_T60 (r := 5) (by omega) (by omega) hre1 hre2 him).2.2
  have h7 := (norm_H_em4_reg_bounds_M8_T60 (r := 7) (by omega) (by omega) hre1 hre2 him).2.2
  norm_num at h1 h3 h5 h7
  have hm : ∀ r : ℕ, ‖(chiVal k r : ℂ) * H_em4_reg_d2 r 8 s‖ ≤ ‖H_em4_reg_d2 r 8 s‖ := fun r => by
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_right (chiVal_norm_le_one k r) (norm_nonneg _)
  linarith [hm 1, hm 3, hm 5, hm 7]

lemma norm_deriv2_g0_le_z3 {s : ℂ}
    (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him1 : 12 ≤ |s.im|) (him2 : |s.im| ≤ 60) :
    ‖deriv (deriv g0_func) s‖ ≤ 112 := by
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at him1; simp at him1; linarith
  rw [deriv2_g0_func_eq_M 8 (by omega) (by omega) (by linarith) hs1]
  have h1 := norm_H_em4_reg_bounds_M8_T60 (r := 1) (by omega) (by omega) hre1 hre2 him2
  have h3 := norm_H_em4_reg_bounds_M8_T60 (r := 3) (by omega) (by omega) hre1 hre2 him2
  have h5 := norm_H_em4_reg_bounds_M8_T60 (r := 5) (by omega) (by omega) hre1 hre2 him2
  have h7 := norm_H_em4_reg_bounds_M8_T60 (r := 7) (by omega) (by omega) hre1 hre2 him2
  norm_num at h1 h3 h5 h7
  have hR0 : ‖H_em4_reg 1 8 s + H_em4_reg 3 8 s + H_em4_reg 5 8 s + H_em4_reg 7 8 s‖ ≤ 36 := by
    have htri := norm_add4_le (H_em4_reg 1 8 s) (H_em4_reg 3 8 s) (H_em4_reg 5 8 s) (H_em4_reg 7 8 s)
    linarith [h1.1, h3.1, h5.1, h7.1]
  have hR1 : ‖H_em4_reg_d1 1 8 s + H_em4_reg_d1 3 8 s + H_em4_reg_d1 5 8 s + H_em4_reg_d1 7 8 s‖ ≤ 33 := by
    have htri := norm_add4_le (H_em4_reg_d1 1 8 s) (H_em4_reg_d1 3 8 s) (H_em4_reg_d1 5 8 s) (H_em4_reg_d1 7 8 s)
    linarith [h1.2.1, h3.2.1, h5.2.1, h7.2.1]
  have hR2 : ‖H_em4_reg_d2 1 8 s + H_em4_reg_d2 3 8 s + H_em4_reg_d2 5 8 s + H_em4_reg_d2 7 8 s‖ ≤ 106 := by
    have htri := norm_add4_le (H_em4_reg_d2 1 8 s) (H_em4_reg_d2 3 8 s) (H_em4_reg_d2 5 8 s) (H_em4_reg_d2 7 8 s)
    linarith [h1.2.2, h3.2.2, h5.2.2, h7.2.2]
  have hsp1 : (12 : ℝ) ≤ ‖s + 1‖ := by
    have h := Complex.abs_im_le_norm (s + 1)
    simp only [Complex.add_im, Complex.one_im, add_zero] at h
    linarith
  have hinv1 : 1 / ‖s + 1‖ ≤ 1 / 12 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hinv2 : 1 / ‖s + 1‖ ^ 2 ≤ (1 / 12) ^ 2 := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hinv1 2
  have hinv3 : 1 / ‖s + 1‖ ^ 3 ≤ (1 / 12) ^ 3 := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hinv1 3
  have h64p : (64 : ℝ) ^ (7 / 20 : ℝ) ≤ 430 / 100 := by
    have h : ((64 : ℝ) ^ (7 / 20 : ℝ)) ^ (20 : ℕ) ≤ (430 / 100 : ℝ) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast ((64 : ℝ) ^ (7 / 20 : ℝ)) 20, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
  have hC0 : ‖(((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2‖ ≤ 215 / 100 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hcast : (((8 * 8 : ℕ) : ℂ) ^ (1 - s)) = ((64 : ℝ) : ℂ) ^ (1 - s) := by push_cast; norm_num
    rw [hcast, norm_ofReal_cpow (by norm_num)]
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    rw [hre]
    have hle : (64 : ℝ) ^ (1 - s.re) ≤ (64 : ℝ) ^ (7 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hlC : ‖(Real.log (8 * 8 : ℕ) : ℂ)‖ ≤ 416 / 100 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have h64 : ((8 * 8 : ℕ) : ℝ) = 2 ^ (6 : ℕ) := by norm_num
    rw [h64, Real.log_pow]
    push_cast; linarith [log_two_lt_bound]
  have hq := norm_sub_one_div_add_one_le_one (show 0 ≤ s.re by linarith)
  have h6 := norm_add_le
    ((-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 8 s + H_em4_reg 3 8 s + H_em4_reg 5 8 s + H_em4_reg 7 8 s) +
      ((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 8 s + H_em4_reg_d1 3 8 s + H_em4_reg_d1 5 8 s + H_em4_reg_d1 7 8 s) +
      ((s - 1) / (s + 1)) * (H_em4_reg_d2 1 8 s + H_em4_reg_d2 3 8 s + H_em4_reg_d2 5 8 s + H_em4_reg_d2 7 8 s) +
      ((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2) +
      ((2 : ℂ) / (s + 1) ^ 2) * ((Real.log (8 * 8 : ℕ) : ℂ) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2)))
    (((1 : ℂ) / (s + 1)) * ((Real.log (8 * 8 : ℕ) : ℂ) ^ 2 * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2)))
  have h5a := norm_add_le
    ((-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 8 s + H_em4_reg 3 8 s + H_em4_reg 5 8 s + H_em4_reg 7 8 s) +
      ((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 8 s + H_em4_reg_d1 3 8 s + H_em4_reg_d1 5 8 s + H_em4_reg_d1 7 8 s) +
      ((s - 1) / (s + 1)) * (H_em4_reg_d2 1 8 s + H_em4_reg_d2 3 8 s + H_em4_reg_d2 5 8 s + H_em4_reg_d2 7 8 s) +
      ((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2))
    (((2 : ℂ) / (s + 1) ^ 2) * ((Real.log (8 * 8 : ℕ) : ℂ) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2)))
  have h4a := norm_add4_le
    ((-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 8 s + H_em4_reg 3 8 s + H_em4_reg 5 8 s + H_em4_reg 7 8 s))
    (((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 8 s + H_em4_reg_d1 3 8 s + H_em4_reg_d1 5 8 s + H_em4_reg_d1 7 8 s))
    (((s - 1) / (s + 1)) * (H_em4_reg_d2 1 8 s + H_em4_reg_d2 3 8 s + H_em4_reg_d2 5 8 s + H_em4_reg_d2 7 8 s))
    (((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2))
  have ht1 : ‖(-(4 : ℂ) / (s + 1) ^ 3) * (H_em4_reg 1 8 s + H_em4_reg 3 8 s + H_em4_reg 5 8 s + H_em4_reg 7 8 s)‖ ≤
      (4 * (1 / 12) ^ 3) * 36 := by
    rw [norm_mul, norm_div, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, div_eq_mul_one_div]; gcongr
  have ht2 : ‖((4 : ℂ) / (s + 1) ^ 2) * (H_em4_reg_d1 1 8 s + H_em4_reg_d1 3 8 s + H_em4_reg_d1 5 8 s + H_em4_reg_d1 7 8 s)‖ ≤
      (4 * (1 / 12) ^ 2) * 33 := by
    rw [norm_mul, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, div_eq_mul_one_div]; gcongr
  have ht3 : ‖((s - 1) / (s + 1)) * (H_em4_reg_d2 1 8 s + H_em4_reg_d2 3 8 s + H_em4_reg_d2 5 8 s + H_em4_reg_d2 7 8 s)‖ ≤
      1 * 106 := by
    rw [norm_mul]; gcongr
  have ht4 : ‖((2 : ℂ) / (s + 1) ^ 3) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2)‖ ≤
      (2 * (1 / 12) ^ 3) * (215 / 100) := by
    rw [norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow, div_eq_mul_one_div]; gcongr
  have ht5 : ‖((2 : ℂ) / (s + 1) ^ 2) * ((Real.log (8 * 8 : ℕ) : ℂ) * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2))‖ ≤
      (2 * (1 / 12) ^ 2) * ((416 / 100) * (215 / 100)) := by
    rw [norm_mul, norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow, div_eq_mul_one_div]; gcongr
  have ht6 : ‖((1 : ℂ) / (s + 1)) * ((Real.log (8 * 8 : ℕ) : ℂ) ^ 2 * ((((8 * 8 : ℕ) : ℂ) ^ (1 - s)) / 2))‖ ≤
      (1 / 12) * ((416 / 100) ^ 2 * (215 / 100)) := by
    rw [norm_mul, norm_mul, norm_pow, norm_div, norm_one]; gcongr
  linarith [h6, h5a, h4a, ht1, ht2, ht3, ht4, ht5, ht6,
    show (4 * (1 / 12 : ℝ) ^ 3) * 36 + (4 * (1 / 12) ^ 2) * 33 + 1 * 106 +
      (2 * (1 / 12) ^ 3) * (215 / 100) + (2 * (1 / 12) ^ 2) * ((416 / 100) * (215 / 100)) +
      (1 / 12) * ((416 / 100) ^ 2 * (215 / 100)) ≤ 112 by norm_num]

-- ### 7. Linear Taylor Remainder, Derivative Lipschitz, Integral Bound, and `L_0'/L_0` Identity

lemma deriv_L_func0_div_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hg0 : g0_func s ≠ 0) :
    deriv (L_func 0) s / L_func 0 s = deriv g0_func s / g0_func s - 2 / (s ^ 2 - 1) := by
  have hsp1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
  have hev : L_func 0 =ᶠ[nhds s] fun z : ℂ => ((z + 1) / (z - 1)) * g0_func z := by
    filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
    have hzp : z + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [hz.1]
    rw [g0_func_eq hz.2 (by intro h; apply hzp; linear_combination h)]
    field_simp [hz1, hzp]
  have hL0 : L_func 0 s = ((s + 1) / (s - 1)) * g0_func s := hev.self_of_nhds
  have hq : HasDerivAt (fun z : ℂ => (z + 1) / (z - 1)) (-(2 : ℂ) / (s - 1) ^ 2) s :=
    (((hasDerivAt_id s).add_const (1 : ℂ)).div ((hasDerivAt_id s).sub_const (1 : ℂ)) hsm1).congr_deriv
      (by dsimp only [id_eq]; field_simp [hsm1]; ring)
  have hd : HasDerivAt (L_func 0)
      ((-(2 : ℂ) / (s - 1) ^ 2) * g0_func s + ((s + 1) / (s - 1)) * deriv g0_func s) s :=
    (hq.mul (g0_func_differentiableAt hs).hasDerivAt).congr_of_eventuallyEq hev
  rw [hd.deriv, hL0]
  have hsq : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
  rw [hsq]
  field_simp [hsm1, hsp1, hg0]; ring

lemma taylor1_bounds {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {p v : ℂ} {tm h M2 : ℝ} (_hh : 0 ≤ h) (_hM2 : 0 ≤ M2)
    (hmem : ∀ τ ∈ Set.Icc (tm - h) (tm + h), p + (τ : ℂ) * v ∈ U)
    (hbd : ∀ τ ∈ Set.Icc (tm - h) (tm + h), ‖deriv (deriv f) (p + (τ : ℂ) * v)‖ ≤ M2) :
    (∀ τ ∈ Set.Icc (tm - h) (tm + h),
      ‖deriv f (p + (τ : ℂ) * v) - deriv f (p + (tm : ℂ) * v)‖ ≤ ‖v‖ * M2 * |τ - tm|) ∧
    (∀ τ ∈ Set.Icc (tm - h) (tm + h),
      ‖f (p + (τ : ℂ) * v) - f (p + (tm : ℂ) * v) - ((τ - tm : ℝ) : ℂ) * v * deriv f (p + (tm : ℂ) * v)‖ ≤
        ‖v‖ ^ 2 * M2 * (τ - tm) ^ 2 / 2) := by
  have hf1 : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hf2 : ContinuousOn (deriv (deriv f)) U := (hf1.deriv hU).continuousOn
  have hd1 : ∀ τ ∈ Set.Icc (tm - h) (tm + h),
      ‖deriv f (p + (τ : ℂ) * v) - deriv f (p + (tm : ℂ) * v)‖ ≤ ‖v‖ * M2 * |τ - tm| := by
    intro τ hτ
    have hsub : Set.uIcc tm τ ⊆ Set.Icc (tm - h) (tm + h) := by
      intro x hx
      rcases le_total tm τ with hle | hle
      · rw [Set.uIcc_of_le hle] at hx; exact ⟨by linarith [hτ.1, hx.1], by linarith [hτ.2, hx.2]⟩
      · rw [Set.uIcc_of_ge hle] at hx; exact ⟨by linarith [hτ.1, hx.1], by linarith [hτ.2, hx.2]⟩
    have hder : ∀ u ∈ Set.uIcc tm τ,
        HasDerivAt (fun x : ℝ => deriv f (p + (x : ℂ) * v)) (deriv (deriv f) (p + (u : ℂ) * v) * v) u := by
      intro u hu
      have hγ : HasDerivAt (fun x : ℝ => p + (x : ℂ) * v) v u := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const v).const_add p
      exact ((hf1.differentiableAt (hU.mem_nhds (hmem u (hsub hu)))).hasDerivAt).comp u hγ
    have hcont : ContinuousOn (fun u : ℝ => deriv (deriv f) (p + (u : ℂ) * v) * v) (Set.uIcc tm τ) := by
      intro u hu
      have h1 : ContinuousAt (fun x : ℝ => p + (x : ℂ) * v) u := by fun_prop
      have h2 := hf2.continuousAt (hU.mem_nhds (hmem u (hsub hu)))
      exact ((h2.comp (f := fun x : ℝ => p + (x : ℂ) * v) h1).mul continuousAt_const).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
    rw [← hftc]
    have hbound : ∀ u ∈ Set.uIoc tm τ, ‖deriv (deriv f) (p + (u : ℂ) * v) * v‖ ≤ ‖v‖ * M2 := by
      intro u hu
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hbd u (hsub (Set.uIoc_subset_uIcc hu))) (norm_nonneg v)
    exact intervalIntegral.norm_integral_le_of_norm_le_const hbound
  refine ⟨hd1, ?_⟩
  intro τ hτ
  have hsub : Set.uIcc tm τ ⊆ Set.Icc (tm - h) (tm + h) := by
    intro x hx
    rcases le_total tm τ with hle | hle
    · rw [Set.uIcc_of_le hle] at hx; exact ⟨by linarith [hτ.1, hx.1], by linarith [hτ.2, hx.2]⟩
    · rw [Set.uIcc_of_ge hle] at hx; exact ⟨by linarith [hτ.1, hx.1], by linarith [hτ.2, hx.2]⟩
  have hder : ∀ u ∈ Set.uIcc tm τ,
      HasDerivAt (fun x : ℝ => f (p + (x : ℂ) * v) - ((x - tm : ℝ) : ℂ) * v * deriv f (p + (tm : ℂ) * v))
        (v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v))) u := by
    intro u hu
    have hγ : HasDerivAt (fun x : ℝ => p + (x : ℂ) * v) v u := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const v).const_add p
    have h1 := ((hf.differentiableAt (hU.mem_nhds (hmem u (hsub hu)))).hasDerivAt).comp u hγ
    have h2 : HasDerivAt (fun x : ℝ => ((x - tm : ℝ) : ℂ) * v * deriv f (p + (tm : ℂ) * v))
        (v * deriv f (p + (tm : ℂ) * v)) u := by
      have ha : HasDerivAt (fun x : ℝ => ((x - tm : ℝ) : ℂ)) 1 u := by
        simpa using ((hasDerivAt_id u).sub_const tm).ofReal_comp
      simpa [one_mul, mul_assoc] using (ha.mul_const v).mul_const (deriv f (p + (tm : ℂ) * v))
    exact (h1.sub h2).congr_deriv (by ring)
  have hcont : ContinuousOn (fun u : ℝ => v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v)))
      (Set.uIcc tm τ) := by
    intro u hu
    have h1 : ContinuousAt (fun x : ℝ => p + (x : ℂ) * v) u := by fun_prop
    have h2 := hf1.continuousOn.continuousAt (hU.mem_nhds (hmem u (hsub hu)))
    exact (continuousAt_const.mul ((h2.comp (f := fun x : ℝ => p + (x : ℂ) * v) h1).sub continuousAt_const)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero] at hftc
  have heq_lhs : f (p + (τ : ℂ) * v) - f (p + (tm : ℂ) * v) - ((τ - tm : ℝ) : ℂ) * v * deriv f (p + (tm : ℂ) * v) =
      ∫ u in tm..τ, v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v)) := by
    rw [hftc]; ring
  rw [heq_lhs]
  rcases le_total tm τ with hle | hle
  · have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun u : ℝ => v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v))) hle
    have hmono : ∫ u in tm..τ, ‖v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v))‖ ≤
        ∫ u in tm..τ, ‖v‖ ^ 2 * M2 * (u - tm) := by
      refine intervalIntegral.integral_mono_on hle hcont.norm.intervalIntegrable
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
      rw [norm_mul]
      have h1 := hd1 u (hsub (by rwa [Set.uIcc_of_le hle]))
      rw [abs_of_nonneg (by linarith [hu.1])] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg v)
      linarith [show ‖v‖ * (‖v‖ * M2 * (u - tm)) = ‖v‖ ^ 2 * M2 * (u - tm) by ring]
    have heval : ∫ u in tm..τ, ‖v‖ ^ 2 * M2 * (u - tm) = ‖v‖ ^ 2 * M2 * (τ - tm) ^ 2 / 2 := by
      have hd : ∀ u ∈ Set.uIcc tm τ, HasDerivAt (fun x : ℝ => ‖v‖ ^ 2 * M2 * (x - tm) ^ 2 / 2)
          (‖v‖ ^ 2 * M2 * (u - tm)) u := fun u _ =>
        (((((hasDerivAt_id u).sub_const tm).pow 2).const_mul (‖v‖ ^ 2 * M2)).div_const 2).congr_deriv (by dsimp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    linarith
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun u : ℝ => v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v))) hle
    have hmono : ∫ u in τ..tm, ‖v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v))‖ ≤
        ∫ u in τ..tm, ‖v‖ ^ 2 * M2 * (tm - u) := by
      refine intervalIntegral.integral_mono_on hle (by
        have hc2 : ContinuousOn (fun u : ℝ => v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v))) (Set.uIcc τ tm) := by
          rwa [Set.uIcc_comm]
        exact hc2.norm.intervalIntegrable) (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
      rw [norm_mul]
      have h1 := hd1 u (hsub (by rwa [Set.uIcc_of_ge hle]))
      rw [abs_of_nonpos (by linarith [hu.2])] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg v)
      linarith [show ‖v‖ * (‖v‖ * M2 * -(u - tm)) = ‖v‖ ^ 2 * M2 * (tm - u) by ring]
    have heval : ∫ u in τ..tm, ‖v‖ ^ 2 * M2 * (tm - u) = ‖v‖ ^ 2 * M2 * (τ - tm) ^ 2 / 2 := by
      have hd : ∀ u ∈ Set.uIcc τ tm, HasDerivAt (fun x : ℝ => -(‖v‖ ^ 2 * M2 * (tm - x) ^ 2 / 2))
          (‖v‖ ^ 2 * M2 * (tm - u)) u := fun u _ =>
        ((((((hasDerivAt_id u).const_sub tm).pow 2).const_mul (‖v‖ ^ 2 * M2)).div_const 2).neg).congr_deriv (by dsimp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    linarith

lemma taylor1_logderiv_integral_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {p v : ℂ} {tm h M2 lb : ℝ} (hh : 0 ≤ h) (hM2 : 0 ≤ M2) (hlb : 0 < lb)
    (hmem : ∀ τ ∈ Set.Icc (tm - h) (tm + h), p + (τ : ℂ) * v ∈ U)
    (hbd : ∀ τ ∈ Set.Icc (tm - h) (tm + h), ‖deriv (deriv f) (p + (τ : ℂ) * v)‖ ≤ M2)
    (hflb : ∀ τ ∈ Set.Icc (tm - h) (tm + h), lb ≤ ‖f (p + (τ : ℂ) * v)‖) :
    ∫ τ in (tm - h)..(tm + h), ‖deriv f (p + (τ : ℂ) * v) / f (p + (τ : ℂ) * v)‖ ≤
      (2 * h) * (‖deriv f (p + (tm : ℂ) * v)‖ + (h / 2) * ‖v‖ * M2) / lb := by
  have hd1 := (taylor1_bounds hU hf hh hM2 hmem hbd).1
  have hf1 : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hle_end : tm - h ≤ tm + h := by linarith
  have hcont_lhs : ContinuousOn (fun τ : ℝ => ‖deriv f (p + (τ : ℂ) * v) / f (p + (τ : ℂ) * v)‖)
      (Set.uIcc (tm - h) (tm + h)) := by
    intro τ hτ
    rw [Set.uIcc_of_le hle_end] at hτ
    have h1 : ContinuousAt (fun x : ℝ => p + (x : ℂ) * v) τ := by fun_prop
    have h2 := hf1.continuousOn.continuousAt (hU.mem_nhds (hmem τ hτ))
    have h3 := hf.continuousOn.continuousAt (hU.mem_nhds (hmem τ hτ))
    have hne : f (p + (τ : ℂ) * v) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hlb (hflb τ hτ))
    exact (((h2.comp (f := fun x : ℝ => p + (x : ℂ) * v) h1).div
      (h3.comp (f := fun x : ℝ => p + (x : ℂ) * v) h1) hne).norm).continuousWithinAt
  have hmono : ∫ τ in (tm - h)..(tm + h), ‖deriv f (p + (τ : ℂ) * v) / f (p + (τ : ℂ) * v)‖ ≤
      ∫ τ in (tm - h)..(tm + h), (‖deriv f (p + (tm : ℂ) * v)‖ + ‖v‖ * M2 * |τ - tm|) / lb := by
    refine intervalIntegral.integral_mono_on hle_end hcont_lhs.intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun τ hτ => ?_
    rw [norm_div]
    have hnum : ‖deriv f (p + (τ : ℂ) * v)‖ ≤ ‖deriv f (p + (tm : ℂ) * v)‖ + ‖v‖ * M2 * |τ - tm| := by
      have h1 := hd1 τ hτ
      have h2 := norm_sub_norm_le (deriv f (p + (τ : ℂ) * v)) (deriv f (p + (tm : ℂ) * v))
      linarith
    exact div_le_div₀ (by positivity) hnum hlb (hflb τ hτ)
  have heval : ∫ τ in (tm - h)..(tm + h), (‖deriv f (p + (tm : ℂ) * v)‖ + ‖v‖ * M2 * |τ - tm|) / lb =
      (2 * h) * (‖deriv f (p + (tm : ℂ) * v)‖ + (h / 2) * ‖v‖ * M2) / lb := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    have habs : ∫ τ in (tm - h)..(tm + h), |τ - tm| = h ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := tm)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hL : ∫ τ in (tm - h)..tm, |τ - tm| = h ^ 2 / 2 := by
        have hc : ∫ τ in (tm - h)..tm, |τ - tm| = ∫ τ in (tm - h)..tm, (tm - τ) := by
          refine intervalIntegral.integral_congr fun τ hτ => ?_
          rw [Set.uIcc_of_le (by linarith)] at hτ
          rw [abs_of_nonpos (by linarith [hτ.2])]; ring
        rw [hc]
        have hd : ∀ u ∈ Set.uIcc (tm - h) tm, HasDerivAt (fun x : ℝ => -((tm - x) ^ 2 / 2)) (tm - u) u := fun u _ =>
          (((((hasDerivAt_id u).const_sub tm).pow 2).div_const 2).neg).congr_deriv (by dsimp only [id_eq]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
      have hR : ∫ τ in tm..(tm + h), |τ - tm| = h ^ 2 / 2 := by
        have hc : ∫ τ in tm..(tm + h), |τ - tm| = ∫ τ in tm..(tm + h), (τ - tm) := by
          refine intervalIntegral.integral_congr fun τ hτ => ?_
          rw [Set.uIcc_of_le (by linarith)] at hτ
          exact abs_of_nonneg (by linarith [hτ.1])
        rw [hc]
        have hd : ∀ u ∈ Set.uIcc tm (tm + h), HasDerivAt (fun x : ℝ => (x - tm) ^ 2 / 2) (u - tm) u := fun u _ =>
          ((((hasDerivAt_id u).sub_const tm).pow 2).div_const 2).congr_deriv (by dsimp only [id_eq]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
      linarith
    rw [habs]; ring
  linarith

end B5Step4D1

namespace B5H2Bridge

open scoped Real ComplexConjugate
open Complex MeasureTheory Filter B5Step4B B5Step4D1

-- ### 1. Parameterized EM4 Remainder Bounds for `M = 4, 8, 12, 16`

private lemma norm_add4_le' (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  le_trans (norm_add_le (a + b + c) d)
    (add_le_add (le_trans (norm_add_le (a + b) c) (add_le_add (norm_add_le a b) le_rfl)) le_rfl)

private lemma norm_add3_le' (a b c : ℂ) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  le_trans (norm_add_le (a + b) c) (add_le_add (norm_add_le a b) le_rfl)

private lemma norm_sub3_le' (a b c : ℂ) : ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  le_trans (norm_sub_le (a - b) c) (add_le_add (norm_sub_le a b) le_rfl)

private lemma norm_sub4_le' (a b c d : ℂ) : ‖a - b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  le_trans (norm_sub_le (a - b - c) d) (add_le_add (norm_sub3_le' a b c) le_rfl)

private lemma mul30_div8_eq' (a b : ℝ) : (1 / 30 : ℝ) * (a / (8 * b)) = (1 / 240 : ℝ) * (a / b) := by
  rw [div_mul_eq_div_div]; ring

private lemma rpow_neg73_20_le {B : ℝ} {num den : ℝ} (hB : 0 < B) (hnum : 0 ≤ num) (hden : 0 < den)
    (hpow : den ^ (20 : ℕ) ≤ num ^ (20 : ℕ) * B ^ (73 : ℕ)) :
    B ^ (-(73 : ℝ) / 20) ≤ num / den := by
  have h1 : (B ^ (-(73 : ℝ) / 20)) ^ (20 : ℕ) ≤ (num / den) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB.le,
      show (-(73 : ℝ) / 20) * (20 : ℕ) = -((73 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hB.le, Real.rpow_natCast, div_pow, inv_eq_one_div,
      div_le_div_iff₀ (pow_pos hB 73) (pow_pos hden 20), one_mul]
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (div_nonneg hnum hden.le) h1

private lemma log_le_of_mul_pow2 {x y : ℝ} {k : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hle : x ≤ (2 : ℝ) ^ k * y) {b : ℝ}
    (hb : (k : ℝ) * (693148 / 1000000 : ℝ) + (y - 1) ≤ b) :
    Real.log x ≤ b := by
  have h1 := Real.log_le_log hx hle
  rw [Real.log_mul (by positivity) hy.ne', Real.log_pow] at h1
  have hlog2 : Real.log 2 < 693148 / 1000000 := by have := Real.log_two_lt_d9; linarith
  have hlogy := Real.log_le_sub_one_of_pos hy
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

private lemma sum_norm_H_em4_rem_generic (M : ℕ) {s : ℂ} (hre1 : 13 / 20 ≤ s.re)
    {P4_hi P4d1_hi Bpow logB_hi e0 e1 : ℝ}
    (hP4 : ‖P4 s‖ ≤ P4_hi) (hP4d1 : ‖P4_d1 s‖ ≤ P4d1_hi)
    (hBpow : ((8 * (M : ℝ) + 1)) ^ (-(73 : ℝ) / 20) ≤ Bpow)
    (hlogB : Real.log (8 * (M : ℝ) + 7) ≤ logB_hi)
    (hBpow_nn : 0 ≤ Bpow) (hP4_nn : 0 ≤ P4_hi) (hP4d1_nn : 0 ≤ P4d1_hi)
    (he0 : 4 * (((512 : ℝ) / 720) * P4_hi * (Bpow / (73 / 20))) ≤ e0)
    (he1 : 4 * ((4096 / 24 : ℝ) * (P4d1_hi * ((1 / 240 : ℝ) * (Bpow / (73 / 20))) +
      P4_hi * ((1 / 240 : ℝ) * (Bpow / (73 / 20)) * (logB_hi + 20 / 73)))) ≤ e1) :
    (‖H_em4_rem 1 M s‖ + ‖H_em4_rem 3 M s‖ + ‖H_em4_rem 5 M s‖ + ‖H_em4_rem 7 M s‖ ≤ e0) ∧
    (‖H_em4_rem_d1 1 M s‖ + ‖H_em4_rem_d1 3 M s‖ + ‖H_em4_rem_d1 5 M s‖ + ‖H_em4_rem_d1 7 M s‖ ≤ e1) := by
  have hs3 : -3 < s.re := by linarith
  have hB1_pos : (0 : ℝ) < 8 * (M : ℝ) + 1 := by positivity
  have hB1_ge1 : (1 : ℝ) ≤ 8 * (M : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  have hbase : ∀ r : ℕ, 1 ≤ r → r ≤ 7 →
      (8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3) ≤ Bpow / (73 / 20) := by
    intro r hr1 _
    have hBge : 8 * (M : ℝ) + 1 ≤ 8 * (M : ℝ) + (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    have hpow_le : (8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) ≤ (8 * (M : ℝ) + 1) ^ (-(73 : ℝ) / 20) := by
      calc (8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3)
          ≤ (8 * (M : ℝ) + 1) ^ (-s.re - 3) := Real.rpow_le_rpow_of_nonpos hB1_pos hBge (by linarith)
        _ ≤ (8 * (M : ℝ) + 1) ^ (-(73 : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le hB1_ge1 (by linarith)
    exact div_le_div₀ hBpow_nn (le_trans hpow_le hBpow) (by norm_num) (by linarith)
  have hr0 : ∀ r : ℕ, 1 ≤ r → r ≤ 7 →
      ‖H_em4_rem r M s‖ ≤ ((512 : ℝ) / 720) * P4_hi * (Bpow / (73 / 20)) := by
    intro r hr1 hr7
    have h := norm_H_em4_rem_le r M (by omega) hs3
    have hb := hbase r hr1 hr7
    have hP : ‖s * (s + 1) * (s + 2) * (s + 3)‖ ≤ P4_hi := hP4
    calc ‖H_em4_rem r M s‖
        ≤ ((512 : ℝ) / 720) * ‖s * (s + 1) * (s + 2) * (s + 3)‖ *
            ((8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := h
      _ ≤ ((512 : ℝ) / 720) * P4_hi * (Bpow / (73 / 20)) := by gcongr
  have hr1 : ∀ r : ℕ, 1 ≤ r → r ≤ 7 →
      ‖H_em4_rem_d1 r M s‖ ≤ (4096 / 24 : ℝ) * (P4d1_hi * ((1 / 240 : ℝ) * (Bpow / (73 / 20))) +
        P4_hi * ((1 / 240 : ℝ) * (Bpow / (73 / 20)) * (logB_hi + 20 / 73))) := by
    intro r hr1 hr7
    unfold H_em4_rem_d1
    rw [norm_mul, norm_neg]
    have hpref : ‖(4096 : ℂ) / 24‖ = (4096 / 24 : ℝ) := by
      rw [show (4096 : ℂ) / 24 = ((4096 / 24 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [hpref]
    have hb := hbase r hr1 hr7
    have hlogr : Real.log (8 * (M : ℝ) + (r : ℝ)) ≤ logB_hi := by
      have hr_le : (r : ℝ) ≤ 7 := by exact_mod_cast hr7
      exact le_trans (Real.log_le_log (by positivity) (by linarith)) hlogB
    have hinv : 1 / (s.re + 3) ≤ 20 / 73 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hB0 : ‖B4_int r M 0 s‖ ≤ (1 / 240 : ℝ) * (Bpow / (73 / 20)) := by
      refine le_trans (norm_B4_int_le_0 r M (by omega) hs3) ?_
      rw [mul30_div8_eq']
      exact mul_le_mul_of_nonneg_left hb (by norm_num)
    have hB1 : ‖B4_int r M 1 s‖ ≤ (1 / 240 : ℝ) * (Bpow / (73 / 20)) * (logB_hi + 20 / 73) := by
      refine le_trans (norm_B4_int_le_1 r M (by omega) hs3) ?_
      rw [mul30_div8_eq']
      have hnn1 : 0 ≤ Real.log (8 * (M : ℝ) + (r : ℝ)) + 1 / (s.re + 3) := by
        have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        exact add_nonneg (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]))
          (div_nonneg zero_le_one (by linarith))
      have hnn2 : 0 ≤ (1 / 240 : ℝ) * ((8 * (M : ℝ) + (r : ℝ)) ^ (-s.re - 3) / (s.re + 3)) := by positivity
      gcongr
    have htri : ‖P4_d1 s * B4_int r M 0 s + P4 s * B4_int r M 1 s‖ ≤
        P4d1_hi * ((1 / 240 : ℝ) * (Bpow / (73 / 20))) +
        P4_hi * ((1 / 240 : ℝ) * (Bpow / (73 / 20)) * (logB_hi + 20 / 73)) := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul]; gcongr
    exact mul_le_mul_of_nonneg_left htri (by norm_num)
  constructor
  · linarith [hr0 1 (by omega) (by omega), hr0 3 (by omega) (by omega),
      hr0 5 (by omega) (by omega), hr0 7 (by omega) (by omega)]
  · linarith [hr1 1 (by omega) (by omega), hr1 3 (by omega) (by omega),
      hr1 5 (by omega) (by omega), hr1 7 (by omega) (by omega)]

private lemma P4_bounds_box {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) {T a0 a1 a2 a3 P4_hi P4d1_hi : ℝ}
    (him : |s.im| ≤ T)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (h0 : 2 ^ 2 + T ^ 2 ≤ a0 ^ 2) (h1 : 3 ^ 2 + T ^ 2 ≤ a1 ^ 2)
    (h2 : 4 ^ 2 + T ^ 2 ≤ a2 ^ 2) (h3 : 5 ^ 2 + T ^ 2 ≤ a3 ^ 2)
    (hP : a0 * a1 * a2 * a3 ≤ P4_hi)
    (hPd : a1 * a2 * a3 + a0 * a2 * a3 + a0 * a1 * a3 + a0 * a1 * a2 ≤ P4d1_hi) :
    ‖P4 s‖ ≤ P4_hi ∧ ‖P4_d1 s‖ ≤ P4d1_hi := by
  have hn : ∀ (k : ℕ) (a : ℝ), 0 ≤ a → ((k + 2 : ℝ) ^ 2 + T ^ 2 ≤ a ^ 2) → ‖s + (k : ℂ)‖ ≤ a := by
    intro k a ha hsq
    have hsq1 : ‖s + (k : ℂ)‖ ^ 2 ≤ a ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre_eq : (s + (k : ℂ)).re = s.re + (k : ℝ) := by simp
      have him_eq : (s + (k : ℂ)).im = s.im := by simp
      rw [hre_eq, him_eq]
      have hre_sq : (s.re + (k : ℝ)) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have him_sq : s.im ^ 2 ≤ T ^ 2 := by
        rw [← sq_abs]
        have hT0 : 0 ≤ T := le_trans (abs_nonneg _) him
        nlinarith [abs_nonneg s.im]
      nlinarith
    nlinarith [norm_nonneg (s + (k : ℂ))]
  have hn0 : ‖s‖ ≤ a0 := by simpa using hn 0 a0 ha0 (by simpa using h0)
  have hn1 : ‖s + 1‖ ≤ a1 := by simpa using hn 1 a1 ha1 (by norm_num at h1 ⊢; linarith)
  have hn2 : ‖s + 2‖ ≤ a2 := by simpa using hn 2 a2 ha2 (by norm_num at h2 ⊢; linarith)
  have hn3 : ‖s + 3‖ ≤ a3 := by simpa using hn 3 a3 ha3 (by norm_num at h3 ⊢; linarith)
  constructor
  · unfold P4; simp only [norm_mul]
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ a0 * a1 * a2 * a3 := by gcongr
      _ ≤ P4_hi := hP
  · unfold P4_d1
    have htri := norm_add4_le' ((s + 1) * (s + 2) * (s + 3)) (s * (s + 2) * (s + 3))
      (s * (s + 1) * (s + 3)) (s * (s + 1) * (s + 2))
    simp only [norm_mul] at htri
    have c1 : ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ a1 * a2 * a3 := by gcongr
    have c2 : ‖s‖ * ‖s + 2‖ * ‖s + 3‖ ≤ a0 * a2 * a3 := by gcongr
    have c3 : ‖s‖ * ‖s + 1‖ * ‖s + 3‖ ≤ a0 * a1 * a3 := by gcongr
    have c4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ a0 * a1 * a2 := by gcongr
    linarith

lemma sum_norm_H_em4_rem_4 {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 4) :
    (‖H_em4_rem 1 4 s‖ + ‖H_em4_rem 3 4 s‖ + ‖H_em4_rem 5 4 s‖ + ‖H_em4_rem 7 4 s‖ ≤ 19 / 10000) ∧
    (‖H_em4_rem_d1 1 4 s‖ + ‖H_em4_rem_d1 3 4 s‖ + ‖H_em4_rem_d1 5 4 s‖ + ‖H_em4_rem_d1 7 4 s‖ ≤ 90 / 10000) := by
  have ⟨hP, hPd⟩ := P4_bounds_box hre1 hre2 him (a0 := 45 / 10) (a1 := 5) (a2 := 57 / 10) (a3 := 65 / 10)
    (P4_hi := 834) (P4d1_hi := 627) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact sum_norm_H_em4_rem_generic 4 hre1 hP hPd
    (Bpow := 287 / 100000000) (logB_hi := 37 / 10)
    (by rw [show (8 * ((4 : ℕ) : ℝ) + 1) = 33 by norm_num]
        exact rpow_neg73_20_le (B := 33) (num := 287) (den := 100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by rw [show (8 * ((4 : ℕ) : ℝ) + 7) = 39 by norm_num]
        exact log_le_of_mul_pow2 (k := 5) (y := 39 / 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma sum_norm_H_em4_rem_8 {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 12) :
    (‖H_em4_rem 1 8 s‖ + ‖H_em4_rem 3 8 s‖ + ‖H_em4_rem 5 8 s‖ + ‖H_em4_rem 7 8 s‖ ≤ 48 / 10000) ∧
    (‖H_em4_rem_d1 1 8 s‖ + ‖H_em4_rem_d1 3 8 s‖ + ‖H_em4_rem_d1 5 8 s‖ + ‖H_em4_rem_d1 7 8 s‖ ≤ 231 / 10000) := by
  have ⟨hP, hPd⟩ := P4_bounds_box hre1 hre2 him (a0 := 122 / 10) (a1 := 124 / 10) (a2 := 127 / 10) (a3 := 13)
    (P4_hi := 24977) (P4d1_hi := 7950) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact sum_norm_H_em4_rem_generic 8 hre1 hP hPd
    (Bpow := 242 / 1000000000) (logB_hi := 43 / 10)
    (by rw [show (8 * ((8 : ℕ) : ℝ) + 1) = 65 by norm_num]
        exact rpow_neg73_20_le (B := 65) (num := 242) (den := 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by rw [show (8 * ((8 : ℕ) : ℝ) + 7) = 71 by norm_num]
        exact log_le_of_mul_pow2 (k := 6) (y := 71 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma sum_norm_H_em4_rem_12 {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 20) :
    (‖H_em4_rem 1 12 s‖ + ‖H_em4_rem 3 12 s‖ + ‖H_em4_rem 5 12 s‖ + ‖H_em4_rem 7 12 s‖ ≤ 76 / 10000) ∧
    (‖H_em4_rem_d1 1 12 s‖ + ‖H_em4_rem_d1 3 12 s‖ + ‖H_em4_rem_d1 5 12 s‖ + ‖H_em4_rem_d1 7 12 s‖ ≤ 390 / 10000) := by
  have ⟨hP, hPd⟩ := P4_bounds_box hre1 hre2 him (a0 := 201 / 10) (a1 := 203 / 10) (a2 := 204 / 10) (a3 := 207 / 10)
    (P4_hi := 172303) (P4d1_hi := 33831) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact sum_norm_H_em4_rem_generic 12 hre1 hP hPd
    (Bpow := 561 / 10000000000) (logB_hi := 47 / 10)
    (by rw [show (8 * ((12 : ℕ) : ℝ) + 1) = 97 by norm_num]
        exact rpow_neg73_20_le (B := 97) (num := 561) (den := 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by rw [show (8 * ((12 : ℕ) : ℝ) + 7) = 103 by norm_num]
        exact log_le_of_mul_pow2 (k := 7) (y := 103 / 128) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma sum_norm_H_em4_rem_16 {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 40) :
    (‖H_em4_rem 1 16 s‖ + ‖H_em4_rem 3 16 s‖ + ‖H_em4_rem 5 16 s‖ + ‖H_em4_rem 7 16 s‖ ≤ 405 / 10000) ∧
    (‖H_em4_rem_d1 1 16 s‖ + ‖H_em4_rem_d1 3 16 s‖ + ‖H_em4_rem_d1 5 16 s‖ + ‖H_em4_rem_d1 7 16 s‖ ≤ 2155 / 10000) := by
  have ⟨hP, hPd⟩ := P4_bounds_box hre1 hre2 him (a0 := 401 / 10) (a1 := 402 / 10) (a2 := 402 / 10) (a3 := 404 / 10)
    (P4_hi := 2618050) (P4d1_hi := 260343) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact sum_norm_H_em4_rem_generic 16 hre1 hP hPd
    (Bpow := 198 / 10000000000) (logB_hi := 495 / 100)
    (by rw [show (8 * ((16 : ℕ) : ℝ) + 1) = 129 by norm_num]
        exact rpow_neg73_20_le (B := 129) (num := 198) (den := 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by rw [show (8 * ((16 : ℕ) : ℝ) + 7) = 135 by norm_num]
        exact log_le_of_mul_pow2 (k := 7) (y := 135 / 128) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)




lemma sum_norm_H_em4_rem_24 {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ 60) :
    (‖H_em4_rem 1 24 s‖ + ‖H_em4_rem 3 24 s‖ + ‖H_em4_rem 5 24 s‖ + ‖H_em4_rem 7 24 s‖ ≤ 470 / 10000) ∧
    (‖H_em4_rem_d1 1 24 s‖ + ‖H_em4_rem_d1 3 24 s‖ + ‖H_em4_rem_d1 5 24 s‖ + ‖H_em4_rem_d1 7 24 s‖ ≤ 2665 / 10000) := by
  have ⟨hP, hPd⟩ := P4_bounds_box hre1 hre2 him (a0 := 601 / 10) (a1 := 601 / 10) (a2 := 602 / 10) (a3 := 603 / 10)
    (P4_hi := 13112000) (P4d1_hi := 871600) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact sum_norm_H_em4_rem_generic 24 hre1 hP hPd
    (Bpow := 459 / 100000000000) (logB_hi := 533 / 100)
    (by rw [show (8 * ((24 : ℕ) : ℝ) + 1) = 193 by norm_num]
        exact rpow_neg73_20_le (B := 193) (num := 459) (den := 100000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by rw [show (8 * ((24 : ℕ) : ℝ) + 7) = 199 by norm_num]
        exact log_le_of_mul_pow2 (k := 8) (y := 199 / 256) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


lemma L_func0_coarse_bounds {s : ℂ} (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2)
    (him : |s.im| ≤ 60) (hs1 : s ≠ 1) (hq : ‖(s - 1)⁻¹‖ ≤ 3) :
    ‖L_func 0 s‖ ≤ 200 ∧ ‖deriv (L_func 0) s‖ ≤ 2000 := by
  have hL0_eq : ∀ z : ℂ, -3 < z.re → z ≠ 1 →
      L_func 0 z = ((((64 : ℕ) : ℂ) ^ (1 - z)) / (2 * (z - 1))) +
        (H_em4_reg 1 8 z + H_em4_reg 3 8 z + H_em4_reg 5 8 z + H_em4_reg 7 8 z) := by
    intro z hz hz1
    rw [L_func_eq_H_em4 0 hz1]
    simp only [chiVal]
    norm_num
    rw [← H_em4_eq_of_le 1 8 24 (by omega) (by omega) hz hz1,
      ← H_em4_eq_of_le 3 8 24 (by omega) (by omega) hz hz1,
      ← H_em4_eq_of_le 5 8 24 (by omega) (by omega) hz hz1,
      ← H_em4_eq_of_le 7 8 24 (by omega) (by omega) hz hz1,
      H_em4_reg_eq 1 8 (by omega) hz1, H_em4_reg_eq 3 8 (by omega) hz1,
      H_em4_reg_eq 5 8 (by omega) hz1, H_em4_reg_eq 7 8 (by omega) hz1]
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have h64 : (((8 * 8 : ℕ) : ℂ)) = ((64 : ℕ) : ℂ) := by norm_num
    rw [h64]; field_simp [hz1']; ring
  have h64_norm : ‖((64 : ℕ) : ℂ) ^ (1 - s)‖ ≤ 5 := by
    have hcast : ((64 : ℕ) : ℂ) = ((64 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, norm_ofReal_cpow (by norm_num : (0 : ℝ) < 64)]
    have hre_eq : (1 - s).re = 1 - s.re := by simp
    rw [hre_eq]
    have h1 : (64 : ℝ) ^ (1 - s.re) ≤ (64 : ℝ) ^ (7 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine le_trans h1 ?_
    have hpow : ((64 : ℝ) ^ (7 / 20 : ℝ)) ^ (20 : ℕ) ≤ (5 : ℝ) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast ((64 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show (7 / 20 : ℝ) * (20 : ℕ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  have hinv_norm : ‖(s - 1)⁻¹‖ ≤ 3 := hq
  have hreg1 := norm_H_em4_reg_bounds_M8_T60 (r := 1) (by omega) (by omega) hre1 hre2 him
  have hreg3 := norm_H_em4_reg_bounds_M8_T60 (r := 3) (by omega) (by omega) hre1 hre2 him
  have hreg5 := norm_H_em4_reg_bounds_M8_T60 (r := 5) (by omega) (by omega) hre1 hre2 him
  have hreg7 := norm_H_em4_reg_bounds_M8_T60 (r := 7) (by omega) (by omega) hre1 hre2 him
  constructor
  · rw [hL0_eq s (by linarith) hs1]
    have htri := norm_add_le ((((64 : ℕ) : ℂ) ^ (1 - s)) / (2 * (s - 1)))
      (H_em4_reg 1 8 s + H_em4_reg 3 8 s + H_em4_reg 5 8 s + H_em4_reg 7 8 s)
    have htri4 := norm_add4_le' (H_em4_reg 1 8 s) (H_em4_reg 3 8 s) (H_em4_reg 5 8 s) (H_em4_reg 7 8 s)
    have hpole : ‖(((64 : ℕ) : ℂ) ^ (1 - s)) / (2 * (s - 1))‖ ≤ 15 / 2 := by
      rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have : ‖((64 : ℕ) : ℂ) ^ (1 - s)‖ * (2⁻¹ * ‖(s - 1)⁻¹‖) ≤ 5 * (2⁻¹ * 3) := by
        have hnn : 0 ≤ (2 : ℝ)⁻¹ * ‖(s - 1)⁻¹‖ := by positivity
        have h2 : (2 : ℝ)⁻¹ * ‖(s - 1)⁻¹‖ ≤ (2 : ℝ)⁻¹ * 3 := by gcongr
        exact mul_le_mul h64_norm h2 hnn (by norm_num)
      linarith
    have hr1 := hreg1.1; have hr3 := hreg3.1; have hr5 := hreg5.1; have hr7 := hreg7.1
    norm_num at hr1 hr3 hr5 hr7
    linarith
  · have hopen : IsOpen {z : ℂ | -3 < z.re ∧ z ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
    have hev : L_func 0 =ᶠ[nhds s] fun z =>
        ((((64 : ℕ) : ℂ) ^ (1 - z)) / (2 * (z - 1))) +
          (H_em4_reg 1 8 z + H_em4_reg 3 8 z + H_em4_reg 5 8 z + H_em4_reg 7 8 z) := by
      filter_upwards [hopen.mem_nhds ⟨by linarith, hs1⟩] with z hz
      exact hL0_eq z hz.1 hz.2
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have h64d : HasDerivAt (fun z : ℂ => ((64 : ℕ) : ℂ) ^ (1 - z))
        (-(Real.log (64 : ℕ) : ℂ) * (((64 : ℕ) : ℂ) ^ (1 - s))) s := by
      have h := hasDerivAt_const_cpow_neg 64 (by omega) 1 s
      have heq : (fun z : ℂ => ((64 : ℕ) : ℂ) ^ (-z + 1)) = fun z => ((64 : ℕ) : ℂ) ^ (1 - z) := by
        ext z; congr 1; ring
      rw [heq] at h
      exact h.congr_deriv (by rw [show -s + 1 = 1 - s by ring])
    have hpole_d : HasDerivAt (fun z : ℂ => (((64 : ℕ) : ℂ) ^ (1 - z)) / (2 * (z - 1)))
        ((((64 : ℕ) : ℂ) ^ (1 - s) / 2) * (-(Real.log (64 : ℕ) : ℂ) * (s - 1)⁻¹ - ((s - 1)⁻¹) ^ 2)) s := by
      have hden : HasDerivAt (fun z : ℂ => 2 * (z - 1)) 2 s := by
        simpa using ((hasDerivAt_id s).sub_const 1).const_mul (2 : ℂ)
      exact (h64d.div hden (mul_ne_zero (by norm_num) hsm1)).congr_deriv (by field_simp [hsm1])
    have hreg_d : HasDerivAt (fun z => H_em4_reg 1 8 z + H_em4_reg 3 8 z + H_em4_reg 5 8 z + H_em4_reg 7 8 z)
        (H_em4_reg_d1 1 8 s + H_em4_reg_d1 3 8 s + H_em4_reg_d1 5 8 s + H_em4_reg_d1 7 8 s) s :=
      (((hasDerivAt_H_em4_reg 1 8 (by omega) (by omega) (by linarith)).add
        (hasDerivAt_H_em4_reg 3 8 (by omega) (by omega) (by linarith))).add
        (hasDerivAt_H_em4_reg 5 8 (by omega) (by omega) (by linarith))).add
        (hasDerivAt_H_em4_reg 7 8 (by omega) (by omega) (by linarith))
    have hsum_d : HasDerivAt (fun z => (((64 : ℕ) : ℂ) ^ (1 - z)) / (2 * (z - 1)) +
        (H_em4_reg 1 8 z + H_em4_reg 3 8 z + H_em4_reg 5 8 z + H_em4_reg 7 8 z))
        (((((64 : ℕ) : ℂ) ^ (1 - s) / 2) * (-(Real.log (64 : ℕ) : ℂ) * (s - 1)⁻¹ - ((s - 1)⁻¹) ^ 2)) +
          (H_em4_reg_d1 1 8 s + H_em4_reg_d1 3 8 s + H_em4_reg_d1 5 8 s + H_em4_reg_d1 7 8 s)) s :=
      hpole_d.add hreg_d
    rw [hev.deriv_eq, hsum_d.deriv]
    have hlog64 : Real.log ((64 : ℕ) : ℝ) ≤ 5 := by
      have h : ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [h, Real.log_pow]; push_cast; have := Real.log_two_lt_d9; linarith
    have hlog64_nn : 0 ≤ Real.log ((64 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
    have hbrack : ‖-(Real.log (64 : ℕ) : ℂ) * (s - 1)⁻¹ - ((s - 1)⁻¹) ^ 2‖ ≤ 24 := by
      have htri := norm_sub_le (-(Real.log (64 : ℕ) : ℂ) * (s - 1)⁻¹) (((s - 1)⁻¹) ^ 2)
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlog64_nn, norm_pow] at htri
      have h1 : Real.log ((64 : ℕ) : ℝ) * ‖(s - 1)⁻¹‖ ≤ 5 * 3 := mul_le_mul hlog64 hinv_norm (norm_nonneg _) (by norm_num)
      have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 3 ^ 2 := by nlinarith [norm_nonneg (s - 1)⁻¹]
      linarith
    have hpole_bd : ‖(((64 : ℕ) : ℂ) ^ (1 - s) / 2) * (-(Real.log (64 : ℕ) : ℂ) * (s - 1)⁻¹ - ((s - 1)⁻¹) ^ 2)‖ ≤ 60 := by
      rw [norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have h1 : ‖((64 : ℕ) : ℂ) ^ (1 - s)‖ / 2 ≤ 5 / 2 := div_le_div_of_nonneg_right h64_norm (by norm_num)
      have h2 := mul_le_mul h1 hbrack (norm_nonneg _) (by norm_num)
      linarith
    refine le_trans (norm_add_le _ _) ?_
    have htri4 := norm_add4_le' (H_em4_reg_d1 1 8 s) (H_em4_reg_d1 3 8 s) (H_em4_reg_d1 5 8 s) (H_em4_reg_d1 7 8 s)
    have hr1 := hreg1.2.1; have hr3 := hreg3.2.1; have hr5 := hreg5.2.1; have hr7 := hreg7.2.1
    norm_num at hr1 hr3 hr5 hr7
    linarith

lemma L_func_eq_em4_M (k : Fin 4) (M : ℕ) (hM24 : M ≤ 24) {s : ℂ} (hs : -3 < s.re) (hs1 : s ≠ 1) :
    L_func k s =
      (chiVal k 1 : ℂ) * (H_em4_main 1 M s + H_em4_rem 1 M s) +
      (chiVal k 3 : ℂ) * (H_em4_main 3 M s + H_em4_rem 3 M s) +
      (chiVal k 5 : ℂ) * (H_em4_main 5 M s + H_em4_rem 5 M s) +
      (chiVal k 7 : ℂ) * (H_em4_main 7 M s + H_em4_rem 7 M s) := by
  rw [L_func_eq_H_em4 k hs1,
    ← H_em4_eq_of_le 1 M 24 (by omega) hM24 hs hs1,
    ← H_em4_eq_of_le 3 M 24 (by omega) hM24 hs hs1,
    ← H_em4_eq_of_le 5 M 24 (by omega) hM24 hs hs1,
    ← H_em4_eq_of_le 7 M 24 (by omega) hM24 hs hs1]
  rfl

lemma deriv_L_func_eq_em4_M (k : Fin 4) (M : ℕ) (hM24 : M ≤ 24) {s : ℂ} (hs : -3 < s.re) (hs1 : s ≠ 1) :
    deriv (L_func k) s =
      (chiVal k 1 : ℂ) * (H_em4_main_d1 1 M s + H_em4_rem_d1 1 M s) +
      (chiVal k 3 : ℂ) * (H_em4_main_d1 3 M s + H_em4_rem_d1 3 M s) +
      (chiVal k 5 : ℂ) * (H_em4_main_d1 5 M s + H_em4_rem_d1 5 M s) +
      (chiVal k 7 : ℂ) * (H_em4_main_d1 7 M s + H_em4_rem_d1 7 M s) := by
  have hopen : IsOpen {z : ℂ | -3 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
  have hev : L_func k =ᶠ[nhds s] fun z =>
      (chiVal k 1 : ℂ) * (H_em4_main 1 M z + H_em4_rem 1 M z) +
      (chiVal k 3 : ℂ) * (H_em4_main 3 M z + H_em4_rem 3 M z) +
      (chiVal k 5 : ℂ) * (H_em4_main 5 M z + H_em4_rem 5 M z) +
      (chiVal k 7 : ℂ) * (H_em4_main 7 M z + H_em4_rem 7 M z) := by
    filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with z hz
    exact L_func_eq_em4_M k M hM24 hz.1 hz.2
  rw [hev.deriv_eq]
  have hd : ∀ r : ℕ, 0 < r → HasDerivAt (fun z => (chiVal k r : ℂ) * (H_em4_main r M z + H_em4_rem r M z))
      ((chiVal k r : ℂ) * (H_em4_main_d1 r M s + H_em4_rem_d1 r M s)) s := fun r hr =>
    ((hasDerivAt_H_em4_main r M hr hs1).add (hasDerivAt_H_em4_rem r M hr hs)).const_mul _
  exact (((hd 1 (by omega)).add (hd 3 (by omega))).add (hd 5 (by omega))).add (hd 7 (by omega)) |>.deriv

lemma F_logderiv_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    (-(deriv (L_func 0) s / L_func 0 s) - (deriv (L_func 1) s / L_func 1 s) + (deriv (L_func 2) s / L_func 2 s) + (deriv (L_func 3) s / L_func 3 s)) =
      ∑' n : ℕ, if n % 8 = 5 then (4 : ℂ) * LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n else 0 := by
  have hL : ∀ k : Fin 4, -(deriv (L_func k) s / L_func k s) =
      LSeries (fun n => (chiVal k n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) s := fun k => by
    rw [← neg_div]; exact neg_deriv_L_func_div_eq_LSeries k hs
  have hrew : -(deriv (L_func 0) s / L_func 0 s) - (deriv (L_func 1) s / L_func 1 s) +
      (deriv (L_func 2) s / L_func 2 s) + (deriv (L_func 3) s / L_func 3 s) =
      (-(deriv (L_func 0) s / L_func 0 s)) + (-(deriv (L_func 1) s / L_func 1 s)) -
      (-(deriv (L_func 2) s / L_func 2 s)) - (-(deriv (L_func 3) s / L_func 3 s)) := by ring
  rw [hrew, hL 0, hL 1, hL 2, hL 3]
  have hs_vm : ∀ k : Fin 4,
      LSeriesSummable (fun n => (chiVal k n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) s := fun k => by
    have hvm := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s) hs
    refine Summable.of_norm_bounded hvm.norm fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul]
      exact div_le_div_of_nonneg_right
        (le_trans (mul_le_mul_of_nonneg_right (chiVal_norm_le_one k n) (norm_nonneg _)) (by simp))
        (norm_nonneg _)
  unfold LSeries
  have hs0 : Summable (LSeries.term (fun n => (chiVal 0 n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) s) := hs_vm 0
  have hs1 : Summable (LSeries.term (fun n => (chiVal 1 n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) s) := hs_vm 1
  have hs2 : Summable (LSeries.term (fun n => (chiVal 2 n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) s) := hs_vm 2
  have hs3 : Summable (LSeries.term (fun n => (chiVal 3 n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) s) := hs_vm 3
  rw [← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_sub hs2, ← ((hs0.add hs1).sub hs2).tsum_sub hs3]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn]
    have hortho := chiVal_ortho n
    have hC : ((chiVal 0 n + chiVal 1 n - chiVal 2 n - chiVal 3 n : ℤ) : ℂ) =
        if n % 8 = 5 then 4 else 0 := by
      rw [hortho]; split_ifs <;> norm_num
    push_cast at hC
    split_ifs with h5
    · rw [if_pos h5] at hC
      calc (chiVal 0 n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s +
            (chiVal 1 n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s -
            (chiVal 2 n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s -
            (chiVal 3 n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s
          = ((chiVal 0 n : ℂ) + (chiVal 1 n : ℂ) - (chiVal 2 n : ℂ) - (chiVal 3 n : ℂ)) *
              ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s) := by ring
        _ = (4 : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s) := by rw [hC]
    · rw [if_neg h5] at hC
      calc (chiVal 0 n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s +
            (chiVal 1 n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s -
            (chiVal 2 n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s -
            (chiVal 3 n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s
          = ((chiVal 0 n : ℂ) + (chiVal 1 n : ℂ) - (chiVal 2 n : ℂ) - (chiVal 3 n : ℂ)) *
              ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s) := by ring
        _ = 0 := by rw [hC, zero_mul]


lemma conj_eq_at_one {f : ℂ → ℂ} (hcont : ContinuousAt f 1)
    (hconj : ∀ z : ℂ, 0 < z.re → z ≠ 1 → f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    f (starRingEnd ℂ 1) = starRingEnd ℂ (f 1) := by
  have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h0.const_add (1 : ℂ)
  have h1 : Filter.Tendsto (fun n : ℕ => f (starRingEnd ℂ ((1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)))) Filter.atTop (nhds (f (starRingEnd ℂ 1))) := by
    rw [map_one]
    exact (hcont.tendsto.comp hseq).congr (fun n => by simp)
  have h2 : Filter.Tendsto (fun n : ℕ => starRingEnd ℂ (f ((1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)))) Filter.atTop (nhds (starRingEnd ℂ (f 1))) :=
    (Complex.conjCLE.continuous.tendsto (f 1)).comp (hcont.tendsto.comp hseq)
  refine tendsto_nhds_unique h1 (h2.congr fun n => (hconj _ ?_ ?_).symm)
  · simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · intro hc
    have hre := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

end B5H2Bridge

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1.H2]
  refine ⟨B5Step4B.L_func, B5Step4B.g0_func, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k z hz
    fin_cases k
    · refine ⟨B5Step4B.g0_func_differentiableAt hz, ?_⟩
      by_cases h1 : z = 1
      · subst h1
        exact B5H2Bridge.conj_eq_at_one (B5Step4B.g0_func_differentiableAt (by simp)).continuousAt
          (fun w hw hw1 => B5Step4B.g0_func_conj hw1 (fun hc => by rw [hc] at hw; simp at hw; linarith))
      · exact B5Step4B.g0_func_conj h1 (fun hc => by rw [hc] at hz; simp at hz; linarith)
    · refine ⟨B5Step4B.L_func_differentiableAt (by decide) (by linarith), ?_⟩
      by_cases h1 : z = 1
      · subst h1
        exact B5H2Bridge.conj_eq_at_one (B5Step4B.L_func_differentiableAt (by decide) (by norm_num)).continuousAt
          (fun w _ hw1 => B5Step4B.L_func_conj 1 hw1)
      · exact B5Step4B.L_func_conj 1 h1
    · refine ⟨B5Step4B.L_func_differentiableAt (by decide) (by linarith), ?_⟩
      by_cases h1 : z = 1
      · subst h1
        exact B5H2Bridge.conj_eq_at_one (B5Step4B.L_func_differentiableAt (by decide) (by norm_num)).continuousAt
          (fun w _ hw1 => B5Step4B.L_func_conj 2 hw1)
      · exact B5Step4B.L_func_conj 2 h1
    · refine ⟨B5Step4B.L_func_differentiableAt (by decide) (by linarith), ?_⟩
      by_cases h1 : z = 1
      · subst h1
        exact B5H2Bridge.conj_eq_at_one (B5Step4B.L_func_differentiableAt (by decide) (by norm_num)).continuousAt
          (fun w _ hw1 => B5Step4B.L_func_conj 3 hw1)
      · exact B5Step4B.L_func_conj 3 h1
  · intro z hz hz1
    exact B5Step4B.g0_func_eq hz1 (fun hc => by rw [hc] at hz; simp at hz; linarith)
  · intro k y
    fin_cases k
    · simpa using B5Step4D1.g0_func_two_re_pos y
    · simpa using B5Step4D1.L_func_two_re_pos 1 y
    · simpa using B5Step4D1.L_func_two_re_pos 2 y
    · simpa using B5Step4D1.L_func_two_re_pos 3 y
  · intro k z hre1 hre2 hz1
    fin_cases k
    · refine ⟨fun him => B5Step4D1.norm_deriv2_g0_le_z1 hre1 hre2 him hz1, fun him => ?_, fun him => ?_⟩
      · by_cases h12 : |z.im| ≤ 12
        · exact le_trans (B5Step4D1.norm_deriv2_g0_le_z1 hre1 hre2 h12 hz1) (by norm_num)
        · exact B5Step4D1.norm_deriv2_g0_le_z2 hre1 hre2 (by linarith) him
      · by_cases h12 : |z.im| ≤ 12
        · exact le_trans (B5Step4D1.norm_deriv2_g0_le_z1 hre1 hre2 h12 hz1) (by norm_num)
        · exact B5Step4D1.norm_deriv2_g0_le_z3 hre1 hre2 (by linarith) him
    · exact ⟨fun him => B5Step4D1.norm_deriv2_L_le_z1 (by decide) hre1 hre2 him hz1,
             fun him => B5Step4D1.norm_deriv2_L_le_z2 (by decide) hre1 hre2 him hz1,
             fun him => B5Step4D1.norm_deriv2_L_le_z3 (by decide) hre1 hre2 him hz1⟩
    · exact ⟨fun him => B5Step4D1.norm_deriv2_L_le_z1 (by decide) hre1 hre2 him hz1,
             fun him => B5Step4D1.norm_deriv2_L_le_z2 (by decide) hre1 hre2 him hz1,
             fun him => B5Step4D1.norm_deriv2_L_le_z3 (by decide) hre1 hre2 him hz1⟩
    · exact ⟨fun him => B5Step4D1.norm_deriv2_L_le_z1 (by decide) hre1 hre2 him hz1,
             fun him => B5Step4D1.norm_deriv2_L_le_z2 (by decide) hre1 hre2 him hz1,
             fun him => B5Step4D1.norm_deriv2_L_le_z3 (by decide) hre1 hre2 him hz1⟩
  · intro z hre1 hre2 him hz1 hq
    exact B5H2Bridge.L_func0_coarse_bounds hre1 hre2 him hz1 hq
  · have hstep : ∀ (M : ℕ) (hM24 : M ≤ 24) (e0 e1 : ℝ) (k : Fin 4) (z : ℂ),
        (13 / 20 : ℝ) ≤ z.re → z.re ≤ 2 → z ≠ 1 →
        (‖B5Step4B.H_em4_rem 1 M z‖ + ‖B5Step4B.H_em4_rem 3 M z‖ + ‖B5Step4B.H_em4_rem 5 M z‖ + ‖B5Step4B.H_em4_rem 7 M z‖ ≤ e0) →
        (‖B5Step4D1.H_em4_rem_d1 1 M z‖ + ‖B5Step4D1.H_em4_rem_d1 3 M z‖ + ‖B5Step4D1.H_em4_rem_d1 5 M z‖ + ‖B5Step4D1.H_em4_rem_d1 7 M z‖ ≤ e1) →
        let h (r M : ℕ) (s : ℂ) : ℂ := (∑ j ∈ Finset.range M, ((8 * j + r : ℕ) : ℂ) ^ (-s)) +
          let B : ℂ := ((8 * M + r : ℕ) : ℂ)
          B ^ (1 - s) / (8 * (s - 1)) + B ^ (-s) / 2 + (8 * s / 12) * B ^ (-s - 1) -
            (512 * s * (s + 1) * (s + 2) / 720) * B ^ (-s - 3)
        let m (k : Fin 4) (M : ℕ) (s : ℂ) : ℂ := match k with
          | 0 => h 1 M s + h 3 M s + h 5 M s + h 7 M s
          | 1 => h 1 M s - h 3 M s + h 5 M s - h 7 M s
          | 2 => h 1 M s - h 3 M s - h 5 M s + h 7 M s
          | 3 => h 1 M s + h 3 M s - h 5 M s - h 7 M s
        ‖B5Step4B.L_func k z - m k M z‖ ≤ e0 ∧ ‖deriv (B5Step4B.L_func k) z - deriv (m k M) z‖ ≤ e1 := by
      intro M hM24 e0 e1 k z hre1 _ hz1 hr0 hr1 h m
      have hh_eq : ∀ r : ℕ, h r M = B5Step4B.H_em4_main r M := fun r => by
        ext s; dsimp only [h, B5Step4B.H_em4_main]; ring
      have hm_eq : m k M = fun s =>
          (B5Step4B.chiVal k 1 : ℂ) * B5Step4B.H_em4_main 1 M s +
          (B5Step4B.chiVal k 3 : ℂ) * B5Step4B.H_em4_main 3 M s +
          (B5Step4B.chiVal k 5 : ℂ) * B5Step4B.H_em4_main 5 M s +
          (B5Step4B.chiVal k 7 : ℂ) * B5Step4B.H_em4_main 7 M s := by
        ext s; fin_cases k <;> simp [m, hh_eq, B5Step4B.chiVal] <;> ring
      have hdm : deriv (m k M) z =
          (B5Step4B.chiVal k 1 : ℂ) * B5Step4D1.H_em4_main_d1 1 M z +
          (B5Step4B.chiVal k 3 : ℂ) * B5Step4D1.H_em4_main_d1 3 M z +
          (B5Step4B.chiVal k 5 : ℂ) * B5Step4D1.H_em4_main_d1 5 M z +
          (B5Step4B.chiVal k 7 : ℂ) * B5Step4D1.H_em4_main_d1 7 M z := by
        rw [hm_eq]
        have hd : ∀ r : ℕ, 0 < r → HasDerivAt (fun s => (B5Step4B.chiVal k r : ℂ) * B5Step4B.H_em4_main r M s)
            ((B5Step4B.chiVal k r : ℂ) * B5Step4D1.H_em4_main_d1 r M z) z := fun r hr =>
          (B5Step4D1.hasDerivAt_H_em4_main r M hr hz1).const_mul _
        exact ((((hd 1 (by omega)).add (hd 3 (by omega))).add (hd 5 (by omega))).add (hd 7 (by omega))).deriv
      have hchi : ∀ r : ℕ, ‖(B5Step4B.chiVal k r : ℂ)‖ ≤ 1 := fun r => B5Step4B.chiVal_norm_le_one k r
      constructor
      · rw [B5H2Bridge.L_func_eq_em4_M k M hM24 (by linarith) hz1, hm_eq]
        have hsub : ((B5Step4B.chiVal k 1 : ℂ) * (B5Step4B.H_em4_main 1 M z + B5Step4B.H_em4_rem 1 M z) +
            (B5Step4B.chiVal k 3 : ℂ) * (B5Step4B.H_em4_main 3 M z + B5Step4B.H_em4_rem 3 M z) +
            (B5Step4B.chiVal k 5 : ℂ) * (B5Step4B.H_em4_main 5 M z + B5Step4B.H_em4_rem 5 M z) +
            (B5Step4B.chiVal k 7 : ℂ) * (B5Step4B.H_em4_main 7 M z + B5Step4B.H_em4_rem 7 M z)) -
            ((B5Step4B.chiVal k 1 : ℂ) * B5Step4B.H_em4_main 1 M z +
             (B5Step4B.chiVal k 3 : ℂ) * B5Step4B.H_em4_main 3 M z +
             (B5Step4B.chiVal k 5 : ℂ) * B5Step4B.H_em4_main 5 M z +
             (B5Step4B.chiVal k 7 : ℂ) * B5Step4B.H_em4_main 7 M z) =
            (B5Step4B.chiVal k 1 : ℂ) * B5Step4B.H_em4_rem 1 M z +
            (B5Step4B.chiVal k 3 : ℂ) * B5Step4B.H_em4_rem 3 M z +
            (B5Step4B.chiVal k 5 : ℂ) * B5Step4B.H_em4_rem 5 M z +
            (B5Step4B.chiVal k 7 : ℂ) * B5Step4B.H_em4_rem 7 M z := by ring
        rw [hsub]
        refine le_trans (B5H2Bridge.norm_add4_le' _ _ _ _) ?_
        simp only [norm_mul]
        have h1 : ‖(B5Step4B.chiVal k 1 : ℂ)‖ * ‖B5Step4B.H_em4_rem 1 M z‖ ≤ ‖B5Step4B.H_em4_rem 1 M z‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hchi 1)
        have h3 : ‖(B5Step4B.chiVal k 3 : ℂ)‖ * ‖B5Step4B.H_em4_rem 3 M z‖ ≤ ‖B5Step4B.H_em4_rem 3 M z‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hchi 3)
        have h5 : ‖(B5Step4B.chiVal k 5 : ℂ)‖ * ‖B5Step4B.H_em4_rem 5 M z‖ ≤ ‖B5Step4B.H_em4_rem 5 M z‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hchi 5)
        have h7 : ‖(B5Step4B.chiVal k 7 : ℂ)‖ * ‖B5Step4B.H_em4_rem 7 M z‖ ≤ ‖B5Step4B.H_em4_rem 7 M z‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hchi 7)
        linarith
      · rw [B5H2Bridge.deriv_L_func_eq_em4_M k M hM24 (by linarith) hz1, hdm]
        have hsub : ((B5Step4B.chiVal k 1 : ℂ) * (B5Step4D1.H_em4_main_d1 1 M z + B5Step4D1.H_em4_rem_d1 1 M z) +
            (B5Step4B.chiVal k 3 : ℂ) * (B5Step4D1.H_em4_main_d1 3 M z + B5Step4D1.H_em4_rem_d1 3 M z) +
            (B5Step4B.chiVal k 5 : ℂ) * (B5Step4D1.H_em4_main_d1 5 M z + B5Step4D1.H_em4_rem_d1 5 M z) +
            (B5Step4B.chiVal k 7 : ℂ) * (B5Step4D1.H_em4_main_d1 7 M z + B5Step4D1.H_em4_rem_d1 7 M z)) -
            ((B5Step4B.chiVal k 1 : ℂ) * B5Step4D1.H_em4_main_d1 1 M z +
             (B5Step4B.chiVal k 3 : ℂ) * B5Step4D1.H_em4_main_d1 3 M z +
             (B5Step4B.chiVal k 5 : ℂ) * B5Step4D1.H_em4_main_d1 5 M z +
             (B5Step4B.chiVal k 7 : ℂ) * B5Step4D1.H_em4_main_d1 7 M z) =
            (B5Step4B.chiVal k 1 : ℂ) * B5Step4D1.H_em4_rem_d1 1 M z +
            (B5Step4B.chiVal k 3 : ℂ) * B5Step4D1.H_em4_rem_d1 3 M z +
            (B5Step4B.chiVal k 5 : ℂ) * B5Step4D1.H_em4_rem_d1 5 M z +
            (B5Step4B.chiVal k 7 : ℂ) * B5Step4D1.H_em4_rem_d1 7 M z := by ring
        rw [hsub]
        refine le_trans (B5H2Bridge.norm_add4_le' _ _ _ _) ?_
        simp only [norm_mul]
        have h1 : ‖(B5Step4B.chiVal k 1 : ℂ)‖ * ‖B5Step4D1.H_em4_rem_d1 1 M z‖ ≤ ‖B5Step4D1.H_em4_rem_d1 1 M z‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hchi 1)
        have h3 : ‖(B5Step4B.chiVal k 3 : ℂ)‖ * ‖B5Step4D1.H_em4_rem_d1 3 M z‖ ≤ ‖B5Step4D1.H_em4_rem_d1 3 M z‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hchi 3)
        have h5 : ‖(B5Step4B.chiVal k 5 : ℂ)‖ * ‖B5Step4D1.H_em4_rem_d1 5 M z‖ ≤ ‖B5Step4D1.H_em4_rem_d1 5 M z‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hchi 5)
        have h7 : ‖(B5Step4B.chiVal k 7 : ℂ)‖ * ‖B5Step4D1.H_em4_rem_d1 7 M z‖ ≤ ‖B5Step4D1.H_em4_rem_d1 7 M z‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hchi 7)
        linarith
    intro x hx k z hre1 hre2 him hz1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hr := B5H2Bridge.sum_norm_H_em4_rem_4 hre1 hre2 him
      exact hstep 4 (by omega) (19 / 10000) (90 / 10000) k z hre1 hre2 hz1 hr.1 hr.2
    · have hr := B5H2Bridge.sum_norm_H_em4_rem_8 hre1 hre2 him
      exact hstep 8 (by omega) (48 / 10000) (231 / 10000) k z hre1 hre2 hz1 hr.1 hr.2
    · have hr := B5H2Bridge.sum_norm_H_em4_rem_12 hre1 hre2 him
      exact hstep 12 (by omega) (76 / 10000) (390 / 10000) k z hre1 hre2 hz1 hr.1 hr.2
    · have hr := B5H2Bridge.sum_norm_H_em4_rem_16 hre1 hre2 him
      exact hstep 16 (by omega) (405 / 10000) (2155 / 10000) k z hre1 hre2 hz1 hr.1 hr.2
    · have hr := B5H2Bridge.sum_norm_H_em4_rem_24 hre1 hre2 him
      exact hstep 24 (by omega) (470 / 10000) (2665 / 10000) k z hre1 hre2 hz1 hr.1 hr.2
  · intro s hs
    exact B5H2Bridge.F_logderiv_eq_tsum hs
