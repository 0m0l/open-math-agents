import OMAStatements.S_mo_354675

open OMA.S_mo_354675

namespace OMA.P_mo_354675

noncomputable def w : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

lemma w_sq : w ^ 2 = -w - 1 := by
  rw [show w = (-1 + Complex.I * Real.sqrt 3) / 2 from rfl]
  apply Complex.ext <;> simp [sq] <;> ring_nf
  simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

lemma w_cube : w ^ 3 = 1 := by
  calc w ^ 3 = w * w ^ 2 := by ring
    _ = w * (-w - 1) := by rw [w_sq]
    _ = -w ^ 2 - w := by ring
    _ = -(-w - 1) - w := by rw [w_sq]
    _ = 1 := by ring

lemma w_ne_one : w ≠ 1 := by
  intro h
  have him := congr_arg Complex.im h
  simp [w] at him

instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable def psi3 : AddChar (ZMod 3) ℂ where
  toFun x := w ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (x.val + y.val) 3, pow_add, pow_mul, w_cube, one_pow, one_mul]

structure Z3W where
  a : ℤ
  b : ℤ
  deriving DecidableEq

def Z3W.add (x y : Z3W) : Z3W := ⟨x.a + y.a, x.b + y.b⟩
def Z3W.mul (x y : Z3W) : Z3W := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def Z3W.wPow (x : ZMod 3) : Z3W :=
  match x.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨-1, -1⟩

noncomputable def Z3W.toC (z : Z3W) : ℂ := (z.a : ℂ) + (z.b : ℂ) * w

lemma toC_zero : Z3W.toC ⟨0, 0⟩ = 0 := by simp [Z3W.toC]

lemma toC_add (x y : Z3W) : Z3W.toC (Z3W.add x y) = x.toC + y.toC := by
  simp [Z3W.toC, Z3W.add]; ring

lemma toC_mul (x y : Z3W) : Z3W.toC (Z3W.mul x y) = x.toC * y.toC := by
  simp only [Z3W.toC, Z3W.mul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination -((x.b : ℂ) * (y.b : ℂ)) * w_sq

lemma toC_wPow (x : ZMod 3) : Z3W.toC (Z3W.wPow x) = psi3 x := by
  have hval : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by have := ZMod.val_lt x; omega
  rcases hval with h | h | h <;> simp [Z3W.wPow, Z3W.toC, psi3, h]
  rw [w_sq]; ring

def B3mat (a b c d : ZMod 3) : Z3W :=
  if c == 0 then
    if a == 1 && d == 2 then Z3W.mul (Z3W.wPow (2 * b)) ⟨3, 3⟩
    else if a == 2 && d == 1 then Z3W.mul (Z3W.wPow b) ⟨3, 0⟩
    else ⟨0, 0⟩
  else
    Z3W.mul (Z3W.wPow ((a - d) * c)) (if c == 1 then ⟨-2, -1⟩ else ⟨2, 1⟩)

def B3ext (a b c d : ZMod 3) : Z3W :=
  if a * d - b * c == 0 then ⟨0, 0⟩ else B3mat a b c d

noncomputable def B3 (g : GL (Fin 2) (ZMod 3)) : ℂ :=
  (B3mat ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1)
    ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 0) ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 1)).toC

lemma extendZero_B3 (a b c d : ZMod 3) :
    extendZero B3 !![a, b; c, d] = (B3ext a b c d).toC := by
  classical
  dsimp [extendZero, B3ext]
  by_cases hdet : a * d - b * c = 0
  · have hnot : ¬ IsUnit !![a, b; c, d] := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, hdet]
      simp
    simp [hnot, hdet, toC_zero]
  · have his : IsUnit !![a, b; c, d] := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
      exact Ne.isUnit hdet
    simp [his, hdet, B3]

def sum3 (f : ZMod 3 → Z3W) : Z3W := Z3W.add (f 0) (Z3W.add (f 1) (f 2))

lemma sum3_toC (f : ZMod 3 → Z3W) (g : ZMod 3 → ℂ) (hfg : ∀ x, (f x).toC = g x) :
    (sum3 f).toC = ∑ x : ZMod 3, g x := by
  have hl : (Finset.univ : Finset (ZMod 3)).val = Multiset.ofList [0, 1, 2] := by decide
  change _ = (Finset.univ : Finset (ZMod 3)).sum g
  rw [Finset.sum, hl]
  simp [sum3, toC_add, hfg]

lemma b3_equiv_check : ∀ (x y a b c d : ZMod 3), a * d - b * c ≠ 0 →
    B3mat (a + c * x) (a * y + b + c * x * y + d * x) c (c * y + d) =
      Z3W.mul (Z3W.mul (Z3W.wPow x) (Z3W.wPow (-y))) (B3mat a b c d) := by
  decide

def fTermZ (x11 x12 x21 x22 s1 s2 r1 r2 : ZMod 3) : Z3W :=
  Z3W.mul (Z3W.wPow (x22 * r1 + x21 * r2 + s1))
    (B3ext (x11 * (1 - s2 * r1) + x12 * (s1 * r1))
      (x11 * (s2 * r2) + x12 * (1 - s1 * r2))
      (x21 * (1 - s2 * r1) + x22 * (s1 * r1))
      (x21 * (s2 * r2) + x22 * (1 - s1 * r2)))

def fSumZ (x11 x12 x21 x22 : ZMod 3) : Z3W :=
  sum3 fun s1 => sum3 fun s2 => sum3 fun r1 => sum3 fun r2 =>
    fTermZ x11 x12 x21 x22 s1 s2 r1 r2

lemma fSumZ_zero : ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 → fSumZ a b c d = ⟨0, 0⟩ := by
  decide

lemma b3_isBessel : IsBessel (ZMod 3) psi3 B3 := by
  intro x y g
  let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := g
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]
    exact (Matrix.isUnit_iff_isUnit_det M).mp g.isUnit |>.ne_zero
  have hmul : (↑(upperUnip x * g * upperUnip y) : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
      !![M 0 0 + M 1 0 * x, M 0 0 * y + M 0 1 + M 1 0 * x * y + M 1 1 * x;
         M 1 0, M 1 0 * y + M 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperUnip, M, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  have hB : B3 (upperUnip x * g * upperUnip y) =
      (B3mat (M 0 0 + M 1 0 * x) (M 0 0 * y + M 0 1 + M 1 0 * x * y + M 1 1 * x)
        (M 1 0) (M 1 0 * y + M 1 1)).toC := by
    simp [B3, hmul]
  rw [hB, b3_equiv_check x y (M 0 0) (M 0 1) (M 1 0) (M 1 1) hdet, toC_mul, toC_mul,
    toC_wPow, toC_wPow]
  rfl

lemma fourier_b3_zero : fourierBessel (ZMod 3) psi3 B3 = 0 := by
  ext g
  let X : Matrix (Fin 2) (Fin 2) (ZMod 3) := g
  have hdet : X 0 0 * X 1 1 - X 0 1 * X 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]
    exact (Matrix.isUnit_iff_isUnit_det X).mp g.isUnit |>.ne_zero
  have hmat : ∀ s1 s2 r1 r2 : ZMod 3,
      X * !![1 - s2 * r1, s2 * r2; s1 * r1, 1 - s1 * r2] =
        !![X 0 0 * (1 - s2 * r1) + X 0 1 * (s1 * r1), X 0 0 * (s2 * r2) + X 0 1 * (1 - s1 * r2);
           X 1 0 * (1 - s2 * r1) + X 1 1 * (s1 * r1), X 1 0 * (s2 * r2) + X 1 1 * (1 - s1 * r2)] := by
    intro s1 s2 r1 r2
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hsum : fourierBessel (ZMod 3) psi3 B3 g = (fSumZ (X 0 0) (X 0 1) (X 1 0) (X 1 1)).toC := by
    dsimp [fourierBessel, fSumZ]
    symm
    refine sum3_toC _ _ fun s1 => ?_
    refine sum3_toC _ _ fun s2 => ?_
    refine sum3_toC _ _ fun r1 => ?_
    refine sum3_toC _ _ fun r2 => ?_
    simp only [fTermZ, toC_mul, toC_wPow]
    rw [show (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) = X from rfl, hmat, extendZero_B3]
  rw [hsum, fSumZ_zero (X 0 0) (X 0 1) (X 1 0) (X 1 1) hdet, toC_zero]; rfl

lemma fourierBessel_zero : fourierBessel (ZMod 3) psi3 0 = 0 := by
  ext g; simp [fourierBessel, extendZero]

lemma b3_ne_zero : B3 ≠ 0 := by
  intro h
  let g21 : GL (Fin 2) (ZMod 3) := Units.mk !![2, 0; 0, 1] !![2, 0; 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> (simp; try decide))
    (by ext i j; fin_cases i <;> fin_cases j <;> (simp; try decide))
  have h0 : B3 g21 = 0 := congr_fun h g21
  have hval : B3 g21 = 3 := by
    have hb : B3mat 2 0 0 1 = ⟨3, 0⟩ := by decide
    simp [B3, g21, hb, Z3W.toC]
  rw [hval] at h0
  norm_num at h0

end OMA.P_mo_354675

open OMA.P_mo_354675 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354675.main) := by
  intro hmain
  have h1 := (hmain (ZMod 3) psi3 ⟨1, by simp [psi3, show (1 : ZMod 3).val = 1 by decide, w_ne_one]⟩).2.1
  exact b3_ne_zero (h1 B3 0 b3_isBessel (fun _ _ _ => by simp) (by rw [fourier_b3_zero, fourierBessel_zero]))
