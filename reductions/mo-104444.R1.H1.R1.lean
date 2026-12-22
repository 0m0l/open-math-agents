import OMAReductions.R_mo_104444_R1
import Mathlib

/-!
# Balanced-divisor reduction for short five-term modular geometric progressions

-- Credit: @Qwert-ly

Unconditionally establishes the uniform `O(N^(2/3))` bound for three new infinite
families inside `OMA.R_mo_104444_R1.H1` (in addition to `MO104444.bounded_factors 12`):
1. Quadratic-CRT construction: coprime splits `N = d * e` with `N^(1/3)/2 <= d <= 2 N^(1/3)`
   where a nonzero rational nonsquare `|A| <= 64` has a square root modulo `e`, via
   `a = ![e + d*x, d*y, d*A*x, d*A*y, d*A^2*x]` with `det = e * d^2 * A^2 * (A*x^2 - y^2) != 0`
   and uniform constant `C = 12000` (covering unbounded-`omega(N)` squarefree families).
2. Cube-truncation binomial construction: `N | b^3` with `b <= 4 N^(1/3)`, via
   `a = ![1, 1+b, 1+2b+b^2, 1+3b+3b^2, 1+4b+6b^2]` with `det = -b^6 != 0` and `C = 113`.
3. Square-Jordan CRT construction: coprime `N = u * v` with `u | b^2`, `u <= 4 N^(2/3)`,
   and `v * b <= 4 N^(2/3)`, via `a = ![u+v, v+v*b, v+2*v*b, v+3*v*b, v+4*v*b]` with
   `det = -u * v^2 * b^2 != 0` and `C = 24`.

The remaining uncovered high-prime-count moduli are split into squarefree (`H1`) and
non-squarefree (`H2`) residual hypotheses.
-/

namespace OMA.R_mo_104444_R1_H1_R1

open OMA.S_mo_104444

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ¬ N.Prime → 12 < N.primeFactors.card →
    Squarefree N →
    (∃ d : ℕ, d ∣ N ∧ N ≤ d^3 ∧ d^3 ≤ N^2) →
    (∀ m : ℕ, (m:ℤ) < |(m:ℤ)^3-N|) →
    (∀ u v w : ℕ, N = u*v*w → u.Coprime v → u.Coprime w → v.Coprime w →
      4*(N:ℝ)^((2:ℝ)/3) < (u:ℝ)*v+u*w+v*w) →
    (¬ ∃ d e : ℕ, N = d * e ∧ d.Coprime e ∧ N ≤ 8 * d ^ 3 ∧ d ^ 3 ≤ 8 * N ∧
      ∃ A : ℤ, A ≠ 0 ∧ |A| ≤ 64 ∧ (∀ x y : ℤ, y ≠ 0 → x ^ 2 ≠ A * y ^ 2) ∧
        ∃ s : ZMod e, s ^ 2 = (A : ZMod e)) →
    (¬ ∃ b : ℕ, 0 < b ∧ N ∣ b ^ 3 ∧ b ^ 3 ≤ 64 * N) →
    (¬ ∃ u v b : ℕ, N = u * v ∧ u.Coprime v ∧ 0 < b ∧ u ∣ b ^ 2 ∧
      u ^ 3 ≤ 64 * N ^ 2 ∧ (v * b) ^ 3 ≤ 64 * N ^ 2) →
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ¬ N.Prime → 12 < N.primeFactors.card →
    ¬ Squarefree N →
    (∃ d : ℕ, d ∣ N ∧ N ≤ d^3 ∧ d^3 ≤ N^2) →
    (∀ m : ℕ, (m:ℤ) < |(m:ℤ)^3-N|) →
    (∀ u v w : ℕ, N = u*v*w → u.Coprime v → u.Coprime w → v.Coprime w →
      4*(N:ℝ)^((2:ℝ)/3) < (u:ℝ)*v+u*w+v*w) →
    (¬ ∃ d e : ℕ, N = d * e ∧ d.Coprime e ∧ N ≤ 8 * d ^ 3 ∧ d ^ 3 ≤ 8 * N ∧
      ∃ A : ℤ, A ≠ 0 ∧ |A| ≤ 64 ∧ (∀ x y : ℤ, y ≠ 0 → x ^ 2 ≠ A * y ^ 2) ∧
        ∃ s : ZMod e, s ^ 2 = (A : ZMod e)) →
    (¬ ∃ b : ℕ, 0 < b ∧ N ∣ b ^ 3 ∧ b ^ 3 ≤ 64 * N) →
    (¬ ∃ u v b : ℕ, N = u * v ∧ u.Coprime v ∧ 0 < b ∧ u ∣ b ^ 2 ∧
      u ^ 3 ≤ 64 * N ^ 2 ∧ (v * b) ^ 3 ≤ 64 * N ^ 2) →
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0

section Helpers

private lemma le_of_pow_three_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra! hlt
  have h1 : b ^ 3 < a ^ 3 := pow_lt_pow_left₀ hlt hb (by decide : 3 ≠ 0)
  linarith

private lemma cbrt_props (N : ℕ) (hn : 0 < N) :
    let X : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
    1 ≤ X ∧ X ^ 3 = (N : ℝ) ∧ X ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
  intro X
  have npos : 0 < (N : ℝ) := by exact_mod_cast hn
  have n1 : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have x1 : 1 ≤ X := Real.one_le_rpow n1 (by norm_num)
  have power (j : ℕ) : X ^ j = (N : ℝ) ^ (((1 : ℝ) / 3) * j) :=
    (Real.rpow_mul_natCast npos.le _ j).symm
  refine ⟨x1, ?_, ?_⟩
  · rw [power]; norm_num
  · rw [power]; norm_num

private lemma pigeonhole_linear (e : ℕ) (he : 0 < e) (s : ZMod e) :
    ∃ x y : ℤ, x ≠ 0 ∧ |x| ≤ (Nat.sqrt e : ℤ) ∧ |y| ≤ (Nat.sqrt e : ℤ) + 1 ∧
      (y : ZMod e) = (x : ZMod e) * s := by
  haveI : NeZero e := ⟨he.ne'⟩
  let h := Nat.sqrt e
  have hpos : 0 < h := Nat.sqrt_pos.mpr he
  have hlt : e < (h + 1) * (h + 1) := Nat.lt_succ_sqrt e
  have hbound : e ≤ h * (h + 2) := by nlinarith
  let step := h + 2
  have steppos : 0 < step := by omega
  let slot (i : Fin (h + 1)) : Fin h :=
    ⟨((i : ℕ) * s).val / step, (Nat.div_lt_iff_lt_mul steppos).2 (by
      calc ((i : ℕ) * s).val < e := ZMod.val_lt _
        _ ≤ h * step := hbound)⟩
  have collision : ¬ Function.Injective slot := by
    intro inj
    have hc := Fintype.card_le_of_injective slot inj
    simp at hc
  obtain ⟨i, j, same, diff⟩ := Function.not_injective_iff.mp collision
  let x : ℤ := (i.val : ℤ) - j.val
  let y : ℤ := (((i : ℕ) * s).val : ℤ) - ((j : ℕ) * s).val
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · intro eq
    apply diff
    apply Fin.ext
    dsimp [x] at eq
    omega
  · have hi := i.isLt
    have hj := j.isLt
    dsimp [x]
    rw [abs_le]
    omega
  · have hdiv : ((i : ℕ) * s).val / step = ((j : ℕ) * s).val / step := congrArg Fin.val same
    have hxi := Nat.mod_add_div ((i : ℕ) * s).val step
    have hxj := Nat.mod_add_div ((j : ℕ) * s).val step
    rw [hdiv] at hxi
    have xm := Nat.mod_lt ((i : ℕ) * s).val steppos
    have ym := Nat.mod_lt ((j : ℕ) * s).val steppos
    dsimp [y, step] at *
    rw [abs_le]
    omega
  · dsimp [y, x]
    push_cast
    simp [sub_mul]

private theorem quadratic_crt {N d e : ℕ} (hn : 0 < N) (hde : N = d * e)
    (hcop : d.Coprime e) (hdlo : N ≤ 8 * d ^ 3) (hdhi : d ^ 3 ≤ 8 * N)
    {A : ℤ} (hA0 : A ≠ 0) (hA64 : |A| ≤ 64)
    (hnsq : ∀ x y : ℤ, y ≠ 0 → x ^ 2 ≠ A * y ^ 2)
    {s : ZMod e} (hs : s ^ 2 = (A : ZMod e)) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c * r ^ (i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ 12000 * (N : ℝ) ^ ((2 : ℝ) / 3)) ∧ hankelDet a ≠ 0 := by
  subst hde
  have hdpos : 0 < d := Nat.pos_of_mul_pos_right hn
  have hepos : 0 < e := Nat.pos_of_mul_pos_left hn
  obtain ⟨x, y, hx0, hxb, hyb, hys⟩ := pigeonhole_linear e hepos s
  let crt := ZMod.chineseRemainder hcop
  let r : ZMod (d * e) := crt.symm (0, s)
  let a : Fin 5 → ℤ := ![(e : ℤ) + d * x, d * y, d * A * x, d * A * y, d * A ^ 2 * x]
  let t0 : ZMod (d * e) →+* ZMod d := (RingHom.fst _ _).comp crt.toRingHom
  let t1 : ZMod (d * e) →+* ZMod e := (RingHom.snd _ _).comp crt.toRingHom
  have hr0 : t0 r = 0 := by simp [t0, r]
  have hr1 : t1 r = s := by simp [t1, r]
  refine ⟨a, ⟨(a 0 : ZMod (d * e)), r, ?_⟩, ?_, ?_⟩
  · intro i
    apply crt.injective
    apply Prod.ext
    · change t0 (a i : ZMod (d * e)) = t0 (_ * _)
      rw [map_mul, map_pow, hr0, map_intCast, map_intCast]
      fin_cases i <;> simp [a, Matrix.cons_val, Fin.isValue, ZMod.natCast_self]
    · change t1 (a i : ZMod (d * e)) = t1 (_ * _)
      rw [map_mul, map_pow, hr1, map_intCast, map_intCast]
      fin_cases i
      · simp [a, Matrix.cons_val, Fin.isValue, ZMod.natCast_self]
      · simp [a, Matrix.cons_val, Fin.isValue, ZMod.natCast_self, hys]; ring
      · simp [a, Matrix.cons_val, Fin.isValue, ZMod.natCast_self, hs]; ring
      · simp [a, Matrix.cons_val, Fin.isValue, ZMod.natCast_self, hys]
        rw [show s ^ 3 = s ^ 2 * s by ring, hs]; ring
      · simp [a, Matrix.cons_val, Fin.isValue, ZMod.natCast_self]
        rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]; ring
  · obtain ⟨x1, hx3, hx2⟩ := cbrt_props (d * e) hn
    set X : ℝ := ((d * e : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    have x0 : 0 < X := by linarith
    have hdr : 0 < (d : ℝ) := by exact_mod_cast hdpos
    have her : 0 < (e : ℝ) := by exact_mod_cast hepos
    have hde_r : (d : ℝ) * (e : ℝ) = X ^ 3 := by
      have hcast : ((d * e : ℕ) : ℝ) = (d : ℝ) * (e : ℝ) := by push_cast; rfl
      linarith
    have hd_le : (d : ℝ) ≤ 2 * X := by
      apply le_of_pow_three_le (by positivity)
      have h1 : (d : ℝ) ^ 3 ≤ 8 * ((d * e : ℕ) : ℝ) := by exact_mod_cast hdhi
      nlinarith [hx3]
    have hx_le : X ≤ 2 * (d : ℝ) := by
      apply le_of_pow_three_le (by positivity)
      have h1 : ((d * e : ℕ) : ℝ) ≤ 8 * (d : ℝ) ^ 3 := by exact_mod_cast hdlo
      nlinarith [hx3]
    have he_le : (e : ℝ) ≤ 2 * X ^ 2 := by
      nlinarith [hde_r, hx_le, hdr, pow_pos x0 2]
    let h := Nat.sqrt e
    have hpos : 1 ≤ (h : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hepos
    have hsq_r : (h : ℝ) ^ 2 ≤ (e : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le e
    have hdh_le : (d : ℝ) * (h : ℝ) ≤ 2 * X ^ 2 := by
      have hsq1 : ((d : ℝ) * (h : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 * (e : ℝ) := by
        calc ((d : ℝ) * (h : ℝ)) ^ 2 = (d : ℝ) ^ 2 * (h : ℝ) ^ 2 := by ring
          _ ≤ (d : ℝ) ^ 2 * (e : ℝ) := by gcongr
      have hsq2 : (d : ℝ) ^ 2 * (e : ℝ) ≤ (2 * X ^ 2) ^ 2 := by
        have h1 : (d : ℝ) ^ 2 * (e : ℝ) = (d : ℝ) * X ^ 3 := by nlinarith [hde_r]
        have h2 : (d : ℝ) * X ^ 3 ≤ (2 * X) * X ^ 3 := by gcongr
        nlinarith [pow_pos x0 4]
      nlinarith [show 0 ≤ (d : ℝ) * (h : ℝ) by positivity, show 0 ≤ 2 * X ^ 2 by positivity]
    have hxr : |(x : ℝ)| ≤ (h : ℝ) := by exact_mod_cast hxb
    have hyr : |(y : ℝ)| ≤ 2 * (h : ℝ) := by
      have h1 : |(y : ℝ)| ≤ (h : ℝ) + 1 := by exact_mod_cast hyb
      linarith
    have hAr : |(A : ℝ)| ≤ 64 := by exact_mod_cast hA64
    have hdx : |(d : ℝ) * (x : ℝ)| ≤ 2 * X ^ 2 := by
      rw [abs_mul, abs_of_pos hdr]
      calc (d : ℝ) * |(x : ℝ)| ≤ (d : ℝ) * (h : ℝ) := by gcongr
        _ ≤ 2 * X ^ 2 := hdh_le
    have hdy : |(d : ℝ) * (y : ℝ)| ≤ 4 * X ^ 2 := by
      rw [abs_mul, abs_of_pos hdr]
      calc (d : ℝ) * |(y : ℝ)| ≤ (d : ℝ) * (2 * (h : ℝ)) := by gcongr
        _ = 2 * ((d : ℝ) * (h : ℝ)) := by ring
        _ ≤ 4 * X ^ 2 := by linarith
    intro i
    rw [← hx2]
    fin_cases i <;> simp only [a, Matrix.cons_val, Fin.isValue] <;> push_cast
    · calc |(e : ℝ) + (d : ℝ) * (x : ℝ)| ≤ |(e : ℝ)| + |(d : ℝ) * (x : ℝ)| := abs_add_le _ _
        _ = (e : ℝ) + |(d : ℝ) * (x : ℝ)| := by rw [abs_of_pos her]
        _ ≤ 2 * X ^ 2 + 2 * X ^ 2 := by linarith
        _ ≤ 12000 * X ^ 2 := by nlinarith [pow_pos x0 2]
    · linarith [pow_pos x0 2]
    · calc |(d : ℝ) * (A : ℝ) * (x : ℝ)| = |(A : ℝ)| * |(d : ℝ) * (x : ℝ)| := by
            rw [show (d : ℝ) * (A : ℝ) * (x : ℝ) = (A : ℝ) * ((d : ℝ) * (x : ℝ)) by ring, abs_mul]
        _ ≤ 64 * (2 * X ^ 2) := by gcongr
        _ ≤ 12000 * X ^ 2 := by nlinarith [pow_pos x0 2]
    · calc |(d : ℝ) * (A : ℝ) * (y : ℝ)| = |(A : ℝ)| * |(d : ℝ) * (y : ℝ)| := by
            rw [show (d : ℝ) * (A : ℝ) * (y : ℝ) = (A : ℝ) * ((d : ℝ) * (y : ℝ)) by ring, abs_mul]
        _ ≤ 64 * (4 * X ^ 2) := by gcongr
        _ ≤ 12000 * X ^ 2 := by nlinarith [pow_pos x0 2]
    · calc |(d : ℝ) * (A : ℝ) ^ 2 * (x : ℝ)| = |(A : ℝ)| ^ 2 * |(d : ℝ) * (x : ℝ)| := by
            rw [show (d : ℝ) * (A : ℝ) ^ 2 * (x : ℝ) = (A : ℝ) ^ 2 * ((d : ℝ) * (x : ℝ)) by ring,
              abs_mul, abs_pow]
        _ ≤ 64 ^ 2 * (2 * X ^ 2) := by gcongr
        _ ≤ 12000 * X ^ 2 := by nlinarith [pow_pos x0 2]
  · have hdet : hankelDet a = (e : ℤ) * (d : ℤ) ^ 2 * A ^ 2 * (A * x ^ 2 - y ^ 2) := by
      simp [a, hankelDet, Matrix.det_fin_three, Matrix.cons_val, Fin.isValue]
      ring
    rw [hdet]
    have hez : (e : ℤ) ≠ 0 := by exact_mod_cast hepos.ne'
    have hdz : (d : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have hsub : A * x ^ 2 - y ^ 2 ≠ 0 := sub_ne_zero.mpr (hnsq y x hx0).symm
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hez (pow_ne_zero 2 hdz)) (pow_ne_zero 2 hA0)) hsub

private theorem cube_truncation {N b : ℕ} (hn : 0 < N) (hb : 0 < b)
    (hdvd : N ∣ b ^ 3) (hble : b ^ 3 ≤ 64 * N) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c * r ^ (i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ 113 * (N : ℝ) ^ ((2 : ℝ) / 3)) ∧ hankelDet a ≠ 0 := by
  let a : Fin 5 → ℤ :=
    ![1, 1 + (b : ℤ), 1 + 2 * (b : ℤ) + (b : ℤ) ^ 2,
      1 + 3 * (b : ℤ) + 3 * (b : ℤ) ^ 2, 1 + 4 * (b : ℤ) + 6 * (b : ℤ) ^ 2]
  have hb3 : ((b : ZMod N) ^ 3) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hdvd
  refine ⟨a, ⟨1, 1 + (b : ZMod N), ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp only [a, Matrix.cons_val, Fin.isValue] <;> push_cast
    · ring
    · ring
    · ring
    · linear_combination -hb3
    · linear_combination -(4 + (b : ZMod N)) * hb3
  · obtain ⟨x1, hx3, hx2⟩ := cbrt_props N hn
    set X : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
    have hbr : (b : ℝ) ≤ 4 * X := by
      apply le_of_pow_three_le (by positivity)
      have h1 : (b : ℝ) ^ 3 ≤ 64 * (N : ℝ) := by exact_mod_cast hble
      nlinarith [hx3]
    have hb0 : 0 ≤ (b : ℝ) := by positivity
    have hX2 : 1 ≤ X ^ 2 := by nlinarith
    intro i
    rw [← hx2]
    fin_cases i <;> simp only [a, Matrix.cons_val, Fin.isValue] <;> push_cast <;>
      rw [abs_of_nonneg (by positivity)] <;> nlinarith
  · have hdet : hankelDet a = -(b : ℤ) ^ 6 := by
      simp [a, hankelDet, Matrix.det_fin_three, Matrix.cons_val, Fin.isValue]
      ring
    rw [hdet]
    exact neg_ne_zero.mpr (pow_ne_zero 6 (by exact_mod_cast hb.ne'))

private theorem square_jordan_crt {N u v b : ℕ} (hn : 0 < N) (huv : N = u * v)
    (hcop : u.Coprime v) (hb : 0 < b) (hdvd : u ∣ b ^ 2)
    (hule : u ^ 3 ≤ 64 * N ^ 2) (hvble : (v * b) ^ 3 ≤ 64 * N ^ 2) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c * r ^ (i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ 24 * (N : ℝ) ^ ((2 : ℝ) / 3)) ∧ hankelDet a ≠ 0 := by
  subst huv
  have hupos : 0 < u := Nat.pos_of_mul_pos_right hn
  have hvpos : 0 < v := Nat.pos_of_mul_pos_left hn
  let crt := ZMod.chineseRemainder hcop
  let r : ZMod (u * v) := crt.symm (1 + (b : ZMod u), 0)
  let a : Fin 5 → ℤ :=
    ![(u : ℤ) + (v : ℤ), (v : ℤ) + (v : ℤ) * b, (v : ℤ) + 2 * (v : ℤ) * b,
      (v : ℤ) + 3 * (v : ℤ) * b, (v : ℤ) + 4 * (v : ℤ) * b]
  let t0 : ZMod (u * v) →+* ZMod u := (RingHom.fst _ _).comp crt.toRingHom
  let t1 : ZMod (u * v) →+* ZMod v := (RingHom.snd _ _).comp crt.toRingHom
  have hr0 : t0 r = 1 + (b : ZMod u) := by simp [t0, r]
  have hr1 : t1 r = 0 := by simp [t1, r]
  have hb2 : ((b : ZMod u) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hdvd
  refine ⟨a, ⟨(a 0 : ZMod (u * v)), r, ?_⟩, ?_, ?_⟩
  · intro i
    apply crt.injective
    apply Prod.ext
    · change t0 (a i : ZMod (u * v)) = t0 (_ * _)
      rw [map_mul, map_pow, hr0, map_intCast, map_intCast]
      fin_cases i <;> simp only [a, Matrix.cons_val, Fin.isValue] <;> push_cast <;>
        rw [ZMod.natCast_self, zero_add]
      · ring
      · ring
      · linear_combination -(v : ZMod u) * hb2
      · linear_combination -(v : ZMod u) * (3 + (b : ZMod u)) * hb2
      · linear_combination -(v : ZMod u) * (6 + 4 * (b : ZMod u) + (b : ZMod u) ^ 2) * hb2
    · change t1 (a i : ZMod (u * v)) = t1 (_ * _)
      rw [map_mul, map_pow, hr1, map_intCast, map_intCast]
      fin_cases i <;> simp [a, Matrix.cons_val, Fin.isValue, ZMod.natCast_self]
  · obtain ⟨x1, hx3, hx2⟩ := cbrt_props (u * v) hn
    set X : ℝ := ((u * v : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    have hu_le : (u : ℝ) ≤ 4 * X ^ 2 := by
      apply le_of_pow_three_le (by positivity)
      have h1 : (u : ℝ) ^ 3 ≤ 64 * ((u * v : ℕ) : ℝ) ^ 2 := by exact_mod_cast hule
      have h2 : (4 * X ^ 2) ^ 3 = 64 * (X ^ 3) ^ 2 := by ring
      rw [h2, hx3]
      exact h1
    have hvb_le : (v : ℝ) * (b : ℝ) ≤ 4 * X ^ 2 := by
      apply le_of_pow_three_le (by positivity)
      have h1 : ((v : ℝ) * (b : ℝ)) ^ 3 ≤ 64 * ((u * v : ℕ) : ℝ) ^ 2 := by exact_mod_cast hvble
      have h2 : (4 * X ^ 2) ^ 3 = 64 * (X ^ 3) ^ 2 := by ring
      rw [h2, hx3]
      exact h1
    have hb1 : 1 ≤ (b : ℝ) := by exact_mod_cast hb
    have hv_le : (v : ℝ) ≤ 4 * X ^ 2 := by nlinarith [show 0 ≤ (v : ℝ) by positivity]
    intro i
    rw [← hx2]
    fin_cases i <;> simp only [a, Matrix.cons_val, Fin.isValue] <;> push_cast <;>
      rw [abs_of_nonneg (by positivity)] <;> nlinarith
  · have hdet : hankelDet a = -(u : ℤ) * (v : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
      simp [a, hankelDet, Matrix.det_fin_three, Matrix.cons_val, Fin.isValue]
      ring
    rw [hdet]
    have huz : (u : ℤ) ≠ 0 := by exact_mod_cast hupos.ne'
    have hvz : (v : ℤ) ≠ 0 := by exact_mod_cast hvpos.ne'
    have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr huz) (pow_ne_zero 2 hvz)) (pow_ne_zero 2 hbz)

end Helpers

theorem main : H1 → H2 → OMA.R_mo_104444_R1.H1 := by
  rintro ⟨C1, hC1, h1⟩ ⟨C2, hC2, h2⟩
  obtain ⟨E, hE, hsmall⟩ := MO104444.bounded_factors 12
  let K := max (max 12000 E) (max C1 C2)
  have h12k : (12000 : ℝ) ≤ K := (le_max_left 12000 E).trans (le_max_left _ _)
  have hEK : E ≤ K := (le_max_right 12000 E).trans (le_max_left _ _)
  have hC1K : C1 ≤ K := (le_max_left C1 C2).trans (le_max_right _ _)
  have hC2K : C2 ≤ K := (le_max_right C1 C2).trans (le_max_right _ _)
  refine ⟨K, by linarith, ?_⟩
  intro N hn hp h3 hbal hnear htrip
  have hn0 : 0 < N := by omega
  have widen {B : ℝ} (hB : B ≤ K) (h : ∃ a : Fin 5 → ℤ,
      (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c * r ^ (i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ B * (N : ℝ) ^ ((2 : ℝ) / 3)) ∧ hankelDet a ≠ 0) :
      ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c * r ^ (i : ℕ)) ∧
        (∀ i : Fin 5, (|a i| : ℝ) ≤ K * (N : ℝ) ^ ((2 : ℝ) / 3)) ∧ hankelDet a ≠ 0 := by
    obtain ⟨a, gp, hb, nz⟩ := h
    exact ⟨a, gp, fun i => (hb i).trans (mul_le_mul_of_nonneg_right hB (by positivity)), nz⟩
  by_cases hfew : N.primeFactors.card ≤ 12
  · exact widen hEK (hsmall N hn0 hfew)
  have hmany : 12 < N.primeFactors.card := by omega
  by_cases hQ : ∃ d e : ℕ, N = d * e ∧ d.Coprime e ∧ N ≤ 8 * d ^ 3 ∧ d ^ 3 ≤ 8 * N ∧
      ∃ A : ℤ, A ≠ 0 ∧ |A| ≤ 64 ∧ (∀ x y : ℤ, y ≠ 0 → x ^ 2 ≠ A * y ^ 2) ∧
        ∃ s : ZMod e, s ^ 2 = (A : ZMod e)
  · obtain ⟨d, e, hde, hcop, hdlo, hdhi, A, hA0, hA64, hnsq, s, hs⟩ := hQ
    exact widen h12k (quadratic_crt hn0 hde hcop hdlo hdhi hA0 hA64 hnsq hs)
  by_cases hJ1 : ∃ b : ℕ, 0 < b ∧ N ∣ b ^ 3 ∧ b ^ 3 ≤ 64 * N
  · obtain ⟨b, hb, hdvd, hble⟩ := hJ1
    exact widen (by linarith : (113 : ℝ) ≤ K) (cube_truncation hn0 hb hdvd hble)
  by_cases hJ2 : ∃ u v b : ℕ, N = u * v ∧ u.Coprime v ∧ 0 < b ∧ u ∣ b ^ 2 ∧
      u ^ 3 ≤ 64 * N ^ 2 ∧ (v * b) ^ 3 ≤ 64 * N ^ 2
  · obtain ⟨u, v, b, huv, hcop, hb, hdvd, hule, hvble⟩ := hJ2
    exact widen (by linarith : (24 : ℝ) ≤ K) (square_jordan_crt hn0 huv hcop hb hdvd hule hvble)
  by_cases hsq : Squarefree N
  · exact widen hC1K (h1 N hn hp hmany hsq hbal hnear htrip hQ hJ1 hJ2)
  · exact widen hC2K (h2 N hn hp hmany hsq hbal hnear htrip hQ hJ1 hJ2)

end OMA.R_mo_104444_R1_H1_R1
