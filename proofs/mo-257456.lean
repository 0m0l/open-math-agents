import OMAStatements.S_mo_257456
import Mathlib

namespace OMA.P_mo_257456

open OMA.S_mo_257456

noncomputable section

/-! ### Part 1: Group structure on `Gamma A`, normal form `NormalGamma A`, and Bar Leibniz rule -/

lemma gl_zpow_val_mul (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (m n : ℤ) :
    ((A ^ (m + n)).val : Matrix (Fin 3) (Fin 3) ℤ) = (A ^ m).val * (A ^ n).val := by
  rw [zpow_add]
  rfl

lemma gl_zpow_zero_val (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
    ((A ^ (0 : ℤ)).val : Matrix (Fin 3) (Fin 3) ℤ) = 1 := by
  rw [zpow_zero]
  rfl

instance instGroupGamma (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Group (Gamma A) where
  mul := gammaMul
  one := gammaOne A
  inv := gammaInv
  mul_assoc x y z := by
    cases x; cases y; cases z
    change gammaMul (gammaMul _ _) _ = gammaMul _ (gammaMul _ _)
    simp only [gammaMul, Gamma.mk.injEq]
    refine ⟨?_, add_assoc _ _ _⟩
    rw [gl_zpow_val_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  one_mul x := by
    cases x
    change gammaMul (gammaOne A) _ = _
    simp only [gammaMul, gammaOne, gl_zpow_zero_val, Matrix.one_mulVec, zero_add]
  mul_one x := by
    cases x
    change gammaMul _ (gammaOne A) = _
    simp only [gammaMul, gammaOne, Matrix.mulVec_zero, add_zero]
  inv_mul_cancel x := by
    cases x
    change gammaMul (gammaInv _) _ = gammaOne A
    simp only [gammaMul, gammaInv, gammaOne, Gamma.mk.injEq]
    refine ⟨?_, neg_add_cancel _⟩
    rw [neg_add_cancel]

/-- Normal-form model `t^n x^m` of `Γ_A`: `(n₁, m₁) * (n₂, m₂) = (n₁ + n₂, A^{-n₂} m₁ + m₂)`. -/
structure NormalGamma (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) where
  turn : ℤ
  vec : Fin 3 → ℤ
  deriving DecidableEq

def ngMul {A : Matrix.GeneralLinearGroup (Fin 3) ℤ} (x y : NormalGamma A) : NormalGamma A :=
  ⟨x.turn + y.turn, (A ^ (-y.turn)).val.mulVec x.vec + y.vec⟩

def ngOne (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) : NormalGamma A := ⟨0, 0⟩

def ngInv {A : Matrix.GeneralLinearGroup (Fin 3) ℤ} (x : NormalGamma A) : NormalGamma A :=
  ⟨-x.turn, -((A ^ x.turn).val.mulVec x.vec)⟩

instance instGroupNormalGamma (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
    Group (NormalGamma A) where
  mul := ngMul
  one := ngOne A
  inv := ngInv
  mul_assoc x y z := by
    cases x; cases y; cases z
    change ngMul (ngMul _ _) _ = ngMul _ (ngMul _ _)
    simp only [ngMul, NormalGamma.mk.injEq]
    refine ⟨add_assoc _ _ _, ?_⟩
    rw [neg_add, add_comm (-_) (-_), gl_zpow_val_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      add_assoc]
  one_mul x := by
    cases x
    change ngMul (ngOne A) _ = _
    simp only [ngMul, ngOne, Matrix.mulVec_zero, zero_add]
  mul_one x := by
    cases x
    change ngMul _ (ngOne A) = _
    simp only [ngMul, ngOne, neg_zero, gl_zpow_zero_val, Matrix.one_mulVec, add_zero]
  inv_mul_cancel x := by
    cases x
    change ngMul (ngInv _) _ = ngOne A
    simp only [ngMul, ngInv, ngOne, NormalGamma.mk.injEq]
    refine ⟨neg_add_cancel _, ?_⟩
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← gl_zpow_val_mul, neg_add_cancel,
      gl_zpow_zero_val, Matrix.one_mulVec, neg_add_cancel]

/-- Explicit isomorphism `Gamma A ≃* NormalGamma A` sending `x^v t^n = t^n x^{A^{-n} v}`. -/
def gammaEquivNormal (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
    Gamma A ≃* NormalGamma A where
  toFun x := ⟨x.turn, (A ^ (-x.turn)).val.mulVec x.vec⟩
  invFun y := ⟨(A ^ y.turn).val.mulVec y.vec, y.turn⟩
  left_inv x := by
    cases x
    simp only [Gamma.mk.injEq, and_true]
    rw [Matrix.mulVec_mulVec, ← gl_zpow_val_mul, add_neg_cancel, gl_zpow_zero_val,
      Matrix.one_mulVec]
  right_inv y := by
    cases y
    simp only [NormalGamma.mk.injEq, true_and]
    rw [Matrix.mulVec_mulVec, ← gl_zpow_val_mul, neg_add_cancel, gl_zpow_zero_val,
      Matrix.one_mulVec]
  map_mul' x y := by
    cases x with | mk vx tx =>
    cases y with | mk vy ty =>
    change (⟨(gammaMul ⟨vx, tx⟩ ⟨vy, ty⟩).turn,
      (A ^ (-(gammaMul ⟨vx, tx⟩ ⟨vy, ty⟩).turn)).val.mulVec
        (gammaMul ⟨vx, tx⟩ ⟨vy, ty⟩).vec⟩ : NormalGamma A) = ngMul _ _
    simp only [gammaMul, ngMul, NormalGamma.mk.injEq, true_and]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← gl_zpow_val_mul, ← gl_zpow_val_mul]
    have he1 : -(tx + ty) = -ty + -tx := by omega
    have he2 : -ty + -tx + tx = -ty := by omega
    rw [he1, he2]

lemma barDiff_barOne (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] :
    barDiff A R 0 (barOne A R) = 0 := by
  ext xs
  simp [barDiff, barOne, Fin.sum_univ_two]

lemma extDiff_torus3OneRaw (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] :
    extDiff A R 0 (torus3OneRaw R).1 = 0 := by
  ext ⟨c, hc⟩
  cases c <;> simp [KIdx.deg] at hc
  simp [extDiff, torus3OneRaw, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (⟨.e0, rfl⟩ : KIdxDeg 0)]
  · simp [extMatEntry]
  · rintro ⟨r, hr⟩ _ hne
    cases r <;> simp [KIdx.deg] at hr
    exact absurd rfl hne
  · intro h; exact absurd (Finset.mem_univ _) h

lemma barDiff_barCup_apply (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R]
    (p q : ℕ) (x : BarCochain A R p) (y : BarCochain A R q) (xs : Fin (p + q + 1) → Gamma A) :
    barDiff A R (p + q) (barCup A R p q x y) xs =
      barDiff A R p x (fun a => xs (Fin.castLE (by omega) a)) *
        y (fun b => xs ⟨p + 1 + b.val, by omega⟩) +
      (-1 : R) ^ p * (x (fun a => xs (Fin.castLE (by omega) a)) *
        barDiff A R q y (fun b => xs ⟨p + b.val, by omega⟩)) := by
  simp only [barDiff, barCup, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  have hL : (∑ i : Fin (p + q + 2), (-1 : R) ^ i.val *
      (x (fun a => barFace i xs (Fin.castAdd q a)) *
        y (fun b => barFace i xs (Fin.natAdd p b)))) =
      (∑ i : Fin (p + 1), (-1 : R) ^ i.val *
        (x (fun a => barFace (Fin.castLE (by omega) i) xs (Fin.castAdd q a)) *
          y (fun b => barFace (Fin.castLE (by omega) i) xs (Fin.natAdd p b)))) +
      (∑ j : Fin (q + 1), (-1 : R) ^ (p + 1 + j.val) *
        (x (fun a => barFace ⟨p + 1 + j.val, by omega⟩ xs (Fin.castAdd q a)) *
          y (fun b => barFace ⟨p + 1 + j.val, by omega⟩ xs (Fin.natAdd p b)))) := by
    have heq : p + q + 2 = (p + 1) + (q + 1) := by omega
    rw [← Equiv.sum_comp (finCongr heq.symm), Fin.sum_univ_add]
    congr 1
  have hR1 : (∑ i : Fin (p + 2),
      (-1 : R) ^ i.val * x (barFace i (fun a => xs (Fin.castLE (by omega) a))) *
        y (fun b => xs ⟨p + 1 + b.val, by omega⟩)) =
      (∑ i : Fin (p + 1),
        (-1 : R) ^ i.val * x (barFace i.castSucc (fun a => xs (Fin.castLE (by omega) a))) *
          y (fun b => xs ⟨p + 1 + b.val, by omega⟩)) +
      (-1 : R) ^ (p + 1) * x (barFace (Fin.last (p + 1)) (fun a => xs (Fin.castLE (by omega) a))) *
        y (fun b => xs ⟨p + 1 + b.val, by omega⟩) := by
    simpa [Fin.val_last, Fin.val_castSucc] using
      (Fin.sum_univ_castSucc (n := p + 1) (f := fun i : Fin (p + 2) =>
        (-1 : R) ^ i.val * x (barFace i (fun a => xs (Fin.castLE (by omega) a))) *
          y (fun b => xs ⟨p + 1 + b.val, by omega⟩)))
  have hR2 : (∑ j : Fin (q + 2),
      (-1 : R) ^ p * (x (fun a => xs (Fin.castLE (by omega) a)) *
        ((-1 : R) ^ j.val * y (barFace j (fun b => xs ⟨p + b.val, by omega⟩))))) =
      (-1 : R) ^ p * (x (fun a => xs (Fin.castLE (by omega) a)) *
        ((-1 : R) ^ (0 : ℕ) * y (barFace 0 (fun b => xs ⟨p + b.val, by omega⟩)))) +
      (∑ j : Fin (q + 1),
        (-1 : R) ^ p * (x (fun a => xs (Fin.castLE (by omega) a)) *
          ((-1 : R) ^ (j.val + 1) * y (barFace j.succ (fun b => xs ⟨p + b.val, by omega⟩))))) := by
    simpa [Fin.val_zero, Fin.val_succ] using
      (Fin.sum_univ_succ (n := q + 1) (f := fun j : Fin (q + 2) =>
        (-1 : R) ^ p * (x (fun a => xs (Fin.castLE (by omega) a)) *
          ((-1 : R) ^ j.val * y (barFace j (fun b => xs ⟨p + b.val, by omega⟩))))))
  have h1 : ∀ i : Fin (p + 1),
      (-1 : R) ^ i.val *
        (x (fun a => barFace (Fin.castLE (by omega) i) xs (Fin.castAdd q a)) *
          y (fun b => barFace (Fin.castLE (by omega) i) xs (Fin.natAdd p b))) =
      (-1 : R) ^ i.val * x (barFace i.castSucc (fun a => xs (Fin.castLE (by omega) a))) *
        y (fun b => xs ⟨p + 1 + b.val, by omega⟩) := by
    intro i
    rw [← mul_assoc]
    have hx : (fun a => barFace (Fin.castLE (by omega) i) xs (Fin.castAdd q a)) =
        barFace i.castSucc (fun a => xs (Fin.castLE (by omega) a)) := by
      funext a; rfl
    have hy : (fun b => barFace (Fin.castLE (by omega) i) xs (Fin.natAdd p b)) =
        (fun b => xs ⟨p + 1 + b.val, by omega⟩) := by
      funext b
      simp only [barFace, Fin.val_castLE, Fin.val_natAdd]
      have hgt : ¬ (p + b.val + 1 < i.val) := by omega
      have hne : ¬ (p + b.val + 1 = i.val) := by omega
      simp only [if_neg hgt, if_neg hne]
      exact congrArg xs (Fin.ext (by simp; omega))
    rw [hx, hy]
  have h2 : ∀ j : Fin (q + 1),
      (-1 : R) ^ (p + 1 + j.val) *
        (x (fun a => barFace ⟨p + 1 + j.val, by omega⟩ xs (Fin.castAdd q a)) *
          y (fun b => barFace ⟨p + 1 + j.val, by omega⟩ xs (Fin.natAdd p b))) =
      (-1 : R) ^ p * (x (fun a => xs (Fin.castLE (by omega) a)) *
        ((-1 : R) ^ (j.val + 1) * y (barFace j.succ (fun b => xs ⟨p + b.val, by omega⟩)))) := by
    intro j
    have hpow : (-1 : R) ^ (p + 1 + j.val) = (-1 : R) ^ p * (-1 : R) ^ (j.val + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hx : (fun a => barFace ⟨p + 1 + j.val, by omega⟩ xs (Fin.castAdd q a)) =
        (fun a => xs (Fin.castLE (by omega) a)) := by
      funext a
      simp only [barFace, Fin.val_castAdd]
      have hlt : a.val + 1 < p + 1 + j.val := by omega
      simp only [if_pos hlt]; rfl
    have hy : (fun b => barFace ⟨p + 1 + j.val, by omega⟩ xs (Fin.natAdd p b)) =
        barFace j.succ (fun b => xs ⟨p + b.val, by omega⟩) := by
      funext b
      simp only [barFace, Fin.val_natAdd, Fin.val_succ]
      have h1' : (p + b.val + 1 < p + 1 + j.val) ↔ (b.val + 1 < j.val + 1) := by omega
      have h2' : (p + b.val + 1 = p + 1 + j.val) ↔ (b.val + 1 = j.val + 1) := by omega
      simp only [h1', h2']
      split_ifs
      · rfl
      · exact congrArg (gammaMul _) (congrArg xs (Fin.ext (by simp; omega)))
      · exact congrArg xs (Fin.ext (by simp; omega))
    rw [hx, hy]; ring
  have hcancel :
      (-1 : R) ^ (p + 1) * x (barFace (Fin.last (p + 1)) (fun a => xs (Fin.castLE (by omega) a))) *
        y (fun b => xs ⟨p + 1 + b.val, by omega⟩) +
      (-1 : R) ^ p * (x (fun a => xs (Fin.castLE (by omega) a)) *
        ((-1 : R) ^ (0 : ℕ) * y (barFace 0 (fun b => xs ⟨p + b.val, by omega⟩)))) = 0 := by
    have hx : barFace (Fin.last (p + 1)) (fun a => xs (Fin.castLE (by omega) a)) =
        (fun a => xs (Fin.castLE (by omega) a)) := by
      funext a
      simp only [barFace, Fin.val_last]
      have hlt : a.val + 1 < p + 1 := by omega
      simp only [if_pos hlt]; rfl
    have hy : barFace (0 : Fin (q + 2)) (fun b => xs ⟨p + b.val, by omega⟩) =
        (fun b => xs ⟨p + 1 + b.val, by omega⟩) := by
      funext b
      change (if b.val + 1 < 0 then _ else if b.val + 1 = 0 then _ else _) = _
      have h1' : ¬ (b.val + 1 < 0) := by omega
      have h2' : ¬ (b.val + 1 = 0) := by omega
      rw [if_neg h1', if_neg h2']
      exact congrArg xs (Fin.ext (by simp; omega))
    rw [hx, hy, pow_succ, pow_zero, one_mul]; ring
  rw [hL, hR1, hR2]
  simp_rw [h1, h2]
  linear_combination -hcancel

lemma barDiff_barCup_zero (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R]
    (p q : ℕ) (x : BarCochain A R p) (y : BarCochain A R q)
    (hx : barDiff A R p x = 0) (hy : barDiff A R q y = 0) :
    barDiff A R (p + q) (barCup A R p q x y) = 0 := by
  funext xs
  rw [barDiff_barCup_apply, hx, hy]
  simp

/-! ### Part 2: `Z3Poly` algebra, Fox identity, Koszul `dK`/`sK`/`deltaK`/`sKK`, and `extMat` -/

lemma z3Mul_single (m₁ m₂ : Fin 3 → ℤ) (c₁ c₂ : ℤ) :
    z3Mul (Finsupp.single m₁ c₁) (Finsupp.single m₂ c₂) =
      Finsupp.single (m₁ + m₂) (c₁ * c₂) := by
  simp [z3Mul, Finsupp.sum_single_index]

lemma z3Mul_zero (p : Z3Poly) : z3Mul p 0 = 0 := by
  simp [z3Mul]

lemma zero_z3Mul (q : Z3Poly) : z3Mul 0 q = 0 := by
  simp [z3Mul]

lemma z3Mul_add (p q r : Z3Poly) : z3Mul p (q + r) = z3Mul p q + z3Mul p r := by
  simp only [z3Mul]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m₁ _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ _ _ => by simp [mul_add, Finsupp.single_add])]

lemma add_z3Mul (p q r : Z3Poly) : z3Mul (p + q) r = z3Mul p r + z3Mul q r := by
  simp only [z3Mul]
  rw [Finsupp.sum_add_index' (fun _ => by simp)]
  intro m₁ c₁ c₂
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m₂ _ => ?_
  simp [add_mul, Finsupp.single_add]

lemma z3Mul_neg (p q : Z3Poly) : z3Mul p (-q) = -z3Mul p q := by
  have h := z3Mul_add p q (-q)
  rw [add_neg_cancel, z3Mul_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma neg_z3Mul (p q : Z3Poly) : z3Mul (-p) q = -z3Mul p q := by
  have h := add_z3Mul p (-p) q
  rw [add_neg_cancel, zero_z3Mul] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma z3Mul_sub (p q r : Z3Poly) : z3Mul p (q - r) = z3Mul p q - z3Mul p r := by
  rw [sub_eq_add_neg, z3Mul_add, z3Mul_neg, sub_eq_add_neg]

lemma sub_z3Mul (p q r : Z3Poly) : z3Mul (p - q) r = z3Mul p r - z3Mul q r := by
  rw [sub_eq_add_neg, add_z3Mul, neg_z3Mul, sub_eq_add_neg]

lemma z3Mul_smul (c : ℤ) (p q : Z3Poly) : z3Mul p (c • q) = c • z3Mul p q := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [zero_z3Mul, smul_zero]
  | add p₁ p₂ h₁ h₂ => simp only [add_z3Mul, h₁, h₂, smul_add]
  | single m₁ c₁ =>
    induction q using Finsupp.induction_linear with
    | zero => simp only [smul_zero, z3Mul_zero]
    | add q₁ q₂ h₁ h₂ => simp only [smul_add, z3Mul_add, h₁, h₂]
    | single m₂ c₂ =>
      simp only [Finsupp.smul_single, z3Mul_single, smul_eq_mul]
      ring_nf

lemma smul_z3Mul (c : ℤ) (p q : Z3Poly) : z3Mul (c • p) q = c • z3Mul p q := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [smul_zero, zero_z3Mul]
  | add p₁ p₂ h₁ h₂ => simp only [smul_add, add_z3Mul, h₁, h₂]
  | single m₁ c₁ =>
    induction q using Finsupp.induction_linear with
    | zero => simp only [z3Mul_zero, smul_zero]
    | add q₁ q₂ h₁ h₂ => simp only [z3Mul_add, h₁, h₂, smul_add]
    | single m₂ c₂ =>
      simp only [Finsupp.smul_single, z3Mul_single, smul_eq_mul]
      ring_nf

lemma z3Mul_comm (p q : Z3Poly) : z3Mul p q = z3Mul q p := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [zero_z3Mul, z3Mul_zero]
  | add p₁ p₂ h₁ h₂ => simp only [add_z3Mul, z3Mul_add, h₁, h₂]
  | single m₁ c₁ =>
    induction q using Finsupp.induction_linear with
    | zero => simp only [zero_z3Mul, z3Mul_zero]
    | add q₁ q₂ h₁ h₂ => simp only [add_z3Mul, z3Mul_add, h₁, h₂]
    | single m₂ c₂ => simp only [z3Mul_single, add_comm, mul_comm]

lemma z3Mul_assoc (p q r : Z3Poly) : z3Mul (z3Mul p q) r = z3Mul p (z3Mul q r) := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [zero_z3Mul]
  | add p₁ p₂ h₁ h₂ => simp only [add_z3Mul, h₁, h₂]
  | single m₁ c₁ =>
    induction q using Finsupp.induction_linear with
    | zero => simp only [zero_z3Mul, z3Mul_zero]
    | add q₁ q₂ h₁ h₂ => simp only [add_z3Mul, z3Mul_add, h₁, h₂]
    | single m₂ c₂ =>
      induction r using Finsupp.induction_linear with
      | zero => simp only [z3Mul_zero]
      | add r₁ r₂ h₁ h₂ => simp only [z3Mul_add, h₁, h₂]
      | single m₃ c₃ => simp only [z3Mul_single, add_assoc, mul_assoc]

lemma z3Mul_one (p : Z3Poly) : z3Mul p z3One = p := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [zero_z3Mul]
  | add p₁ p₂ h₁ h₂ => simp only [add_z3Mul, h₁, h₂]
  | single m c => simp only [z3One, z3Mul_single, add_zero, mul_one]

lemma one_z3Mul (p : Z3Poly) : z3Mul z3One p = p := by
  rw [z3Mul_comm, z3Mul_one]

lemma z3Mul_sum_right {ι : Type*} (s : Finset ι) (p : Z3Poly) (f : ι → Z3Poly) :
    z3Mul p (∑ i ∈ s, f i) = ∑ i ∈ s, z3Mul p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, z3Mul_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, z3Mul_add, ih]

lemma z3Mul_sum_left {ι : Type*} (s : Finset ι) (f : ι → Z3Poly) (q : Z3Poly) :
    z3Mul (∑ i ∈ s, f i) q = ∑ i ∈ s, z3Mul (f i) q := by
  rw [z3Mul_comm, z3Mul_sum_right]
  exact Finset.sum_congr rfl fun i _ => z3Mul_comm _ _

def epsPoly (p : Z3Poly) : ℤ := p.sum fun _ c => c

lemma epsPoly_zero : epsPoly 0 = 0 := by simp [epsPoly]
lemma epsPoly_single (m : Fin 3 → ℤ) (c : ℤ) : epsPoly (Finsupp.single m c) = c := by
  simp [epsPoly]
lemma epsPoly_add (p q : Z3Poly) : epsPoly (p + q) = epsPoly p + epsPoly q := by
  simp only [epsPoly]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
lemma epsPoly_neg (p : Z3Poly) : epsPoly (-p) = -epsPoly p := by
  have h := epsPoly_add p (-p); rw [add_neg_cancel, epsPoly_zero] at h; omega
lemma epsPoly_sub (p q : Z3Poly) : epsPoly (p - q) = epsPoly p - epsPoly q := by
  rw [sub_eq_add_neg, epsPoly_add, epsPoly_neg, sub_eq_add_neg]
lemma epsPoly_smul (c : ℤ) (p : Z3Poly) : epsPoly (c • p) = c * epsPoly p := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [smul_zero, epsPoly_zero, mul_zero]
  | add p₁ p₂ h₁ h₂ => simp only [smul_add, epsPoly_add, h₁, h₂, mul_add]
  | single m d => simp only [Finsupp.smul_single, smul_eq_mul, epsPoly_single]
lemma epsPoly_z3Mul (p q : Z3Poly) : epsPoly (z3Mul p q) = epsPoly p * epsPoly q := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [zero_z3Mul, epsPoly_zero, zero_mul]
  | add p₁ p₂ h₁ h₂ => simp only [add_z3Mul, epsPoly_add, h₁, h₂, add_mul]
  | single m₁ c₁ =>
    induction q using Finsupp.induction_linear with
    | zero => simp only [z3Mul_zero, epsPoly_zero, mul_zero]
    | add q₁ q₂ h₁ h₂ => simp only [z3Mul_add, epsPoly_add, h₁, h₂, mul_add]
    | single m₂ c₂ => simp only [z3Mul_single, epsPoly_single]
lemma epsPoly_sum {ι : Type*} (s : Finset ι) (f : ι → Z3Poly) :
    epsPoly (∑ i ∈ s, f i) = ∑ i ∈ s, epsPoly (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, epsPoly_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, epsPoly_add, ih]

lemma mapAPoly_zero (A : Matrix (Fin 3) (Fin 3) ℤ) : mapAPoly A 0 = 0 := by simp [mapAPoly]
lemma mapAPoly_single (A : Matrix (Fin 3) (Fin 3) ℤ) (m : Fin 3 → ℤ) (c : ℤ) :
    mapAPoly A (Finsupp.single m c) = Finsupp.single (A.mulVec m) c := by
  simp [mapAPoly]
lemma mapAPoly_add (A : Matrix (Fin 3) (Fin 3) ℤ) (p q : Z3Poly) :
    mapAPoly A (p + q) = mapAPoly A p + mapAPoly A q := by
  simp only [mapAPoly]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add])
lemma mapAPoly_neg (A : Matrix (Fin 3) (Fin 3) ℤ) (p : Z3Poly) :
    mapAPoly A (-p) = -mapAPoly A p := by
  have h := mapAPoly_add A p (-p); rw [add_neg_cancel, mapAPoly_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm
lemma mapAPoly_sub (A : Matrix (Fin 3) (Fin 3) ℤ) (p q : Z3Poly) :
    mapAPoly A (p - q) = mapAPoly A p - mapAPoly A q := by
  rw [sub_eq_add_neg, mapAPoly_add, mapAPoly_neg, sub_eq_add_neg]
lemma mapAPoly_z3Mul (A : Matrix (Fin 3) (Fin 3) ℤ) (p q : Z3Poly) :
    mapAPoly A (z3Mul p q) = z3Mul (mapAPoly A p) (mapAPoly A q) := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [zero_z3Mul, mapAPoly_zero]
  | add p₁ p₂ h₁ h₂ => simp only [add_z3Mul, mapAPoly_add, h₁, h₂]
  | single m₁ c₁ =>
    induction q using Finsupp.induction_linear with
    | zero => simp only [z3Mul_zero, mapAPoly_zero]
    | add q₁ q₂ h₁ h₂ => simp only [z3Mul_add, mapAPoly_add, h₁, h₂]
    | single m₂ c₂ => simp only [z3Mul_single, mapAPoly_single, Matrix.mulVec_add]
lemma epsPoly_mapAPoly (A : Matrix (Fin 3) (Fin 3) ℤ) (p : Z3Poly) :
    epsPoly (mapAPoly A p) = epsPoly p := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [mapAPoly_zero, epsPoly_zero]
  | add p₁ p₂ h₁ h₂ => simp only [mapAPoly_add, epsPoly_add, h₁, h₂]
  | single m c => simp only [mapAPoly_single, epsPoly_single]

/-- Fundamental Fox derivative identity: `(x_i - 1) * Q(x_i, n) = x_i^n - 1`. -/
lemma z3Mul_sub_one_foxQ (i : Fin 3) (n : ℤ) :
    z3Mul (z3Mono (stdVec i) - z3One) (foxQ i n) = z3Mono (n • stdVec i) - z3One := by
  by_cases hn : 0 ≤ n
  · simp only [foxQ, if_pos hn, z3Mul_sum_right]
    have hnat : ∀ N : ℕ,
        ∑ k ∈ Finset.range N,
          z3Mul (z3Mono (stdVec i) - z3One) (Finsupp.single ((k : ℤ) • stdVec i) (1 : ℤ)) =
        z3Mono ((N : ℤ) • stdVec i) - z3One := by
      intro N
      induction N with
      | zero => simp [z3Mono, z3One]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [sub_z3Mul, z3Mono, z3One, z3Mul_single, one_mul, zero_add]
        have hstep : stdVec i + (N : ℤ) • stdVec i = ((N + 1 : ℕ) : ℤ) • stdVec i := by
          push_cast; rw [add_smul, one_smul, add_comm]
        rw [hstep]; abel
    rw [hnat n.toNat, Int.toNat_of_nonneg hn]
  · simp only [foxQ, if_neg hn, z3Mul_neg, z3Mul_sum_right]
    have hneg : 0 ≤ -n := by omega
    have hnat : ∀ N : ℕ,
        - ∑ k ∈ Finset.range N,
          z3Mul (z3Mono (stdVec i) - z3One)
            (Finsupp.single (-((k + 1 : ℤ) • stdVec i)) (1 : ℤ)) =
        z3Mono ((-(N : ℤ)) • stdVec i) - z3One := by
      intro N
      induction N with
      | zero => simp [z3Mono, z3One]
      | succ N ih =>
        rw [Finset.sum_range_succ, neg_add, ih]
        simp only [sub_z3Mul, z3Mono, z3One, z3Mul_single, one_mul, zero_add]
        have h1 : stdVec i + -(((N : ℤ) + 1) • stdVec i) = (-(N : ℤ)) • stdVec i := by
          rw [add_smul, one_smul, neg_add, neg_smul]; abel
        have h2 : -(((N : ℤ) + 1) • stdVec i) = (-((N + 1 : ℕ) : ℤ)) • stdVec i := by
          push_cast; rw [neg_smul]
        rw [h1, h2]; abel
    rw [hnat (-n).toNat, Int.toNat_of_nonneg hneg, neg_neg]

lemma epsPoly_foxQ (i : Fin 3) (n : ℤ) : epsPoly (foxQ i n) = n := by
  by_cases hn : 0 ≤ n
  · simp only [foxQ, if_pos hn, epsPoly_sum, epsPoly_single, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg hn]
  · have hneg : 0 ≤ -n := by omega
    simp only [foxQ, if_neg hn, epsPoly_neg, epsPoly_sum, epsPoly_single, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg hneg, neg_neg]

lemma vec_decomp (m : Fin 3 → ℤ) :
    m 0 • stdVec 0 + (m 1 • stdVec 1 + m 2 • stdVec 2) = m := by
  ext i; fin_cases i <;> simp [stdVec]

lemma dK_add (u v : KChain) : dK (u + v) = dK u + dK v := by
  funext t; simp only [dK, Pi.add_apply, add_z3Mul, Finset.sum_add_distrib]

lemma dK_zero : dK 0 = 0 := by
  funext t; simp only [dK, Pi.zero_apply, zero_z3Mul, Finset.sum_const_zero]

lemma dK_neg (u : KChain) : dK (-u) = -dK u := by
  funext t; simp only [dK, Pi.neg_apply, neg_z3Mul, Finset.sum_neg_distrib]

lemma dK_sub (u v : KChain) : dK (u - v) = dK u - dK v := by
  rw [sub_eq_add_neg, dK_add, dK_neg, sub_eq_add_neg]

lemma dK_z3Mul (p : Z3Poly) (u : KChain) :
    dK (fun s => z3Mul p (u s)) = fun t => z3Mul p (dK u t) := by
  funext t; simp only [dK, z3Mul_sum_right, z3Mul_assoc]

lemma sum_kIdx {M : Type*} [AddCommMonoid M] (f : KIdx → M) :
    ∑ s : KIdx, f s = f .e0 + f .e1 + f .e2 + f .e3 + f .e12 + f .e13 + f .e23 + f .e123 := by
  change Finset.sum {.e0, .e1, .e2, .e3, .e12, .e13, .e23, .e123} f = _
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton]
  abel

lemma dK_dK (u : KChain) : dK (dK u) = 0 := by
  funext t
  simp only [dK, Pi.zero_apply, z3Mul_sum_left, z3Mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [← z3Mul_sum_right]
  suffices h : ∑ r : KIdx, z3Mul (dKBasis s r) (dKBasis r t) = 0 by rw [h, z3Mul_zero]
  rw [sum_kIdx]
  cases s <;> cases t <;>
    simp only [dKBasis, Pi.zero_apply, ite_true, ite_false, reduceCtorEq, z3Mul_zero,
      z3Mul_neg, add_zero, zero_add, neg_neg, z3Mul_comm] <;> abel

lemma epsPoly_dK_e0 (u : KChain) : epsPoly (dK u .e0) = 0 := by
  simp only [dK, epsPoly_sum, epsPoly_z3Mul]
  refine Finset.sum_eq_zero fun s _ => ?_
  cases s <;> simp [dKBasis, epsPoly_sub, z3Mono, z3One, epsPoly_single, epsPoly_zero]

lemma sK_add (u v : KChain) : sK (u + v) = sK u + sK v := by
  funext t
  simp only [sK, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finsupp.sum_add_index' (fun m => ?_) (fun m c₁ c₂ => ?_)
  · cases s <;> simp [sKMono]
  · cases s <;> simp only [sKMono, Pi.zero_apply, add_zero] <;> split_ifs <;> simp [add_smul]

lemma sK_zero : sK 0 = 0 := by
  funext t; simp [sK]

lemma sK_neg (u : KChain) : sK (-u) = -sK u := by
  have h := sK_add u (-u); rw [add_neg_cancel, sK_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma sK_sub (u v : KChain) : sK (u - v) = sK u - sK v := by
  rw [sub_eq_add_neg, sK_add, sK_neg, sub_eq_add_neg]

/-- Single-basis Koszul chain `p • e_s`. -/
def kSingle (s : KIdx) (p : Z3Poly) : KChain := fun t => if t = s then p else 0

lemma kChain_eq_sum (u : KChain) : u = ∑ s : KIdx, kSingle s (u s) := by
  funext t; simp [kSingle]

lemma dK_kSingle (s : KIdx) (p : Z3Poly) :
    dK (kSingle s p) = fun t => z3Mul p (dKBasis s t) := by
  funext t
  simp only [dK, kSingle]
  rw [Finset.sum_eq_single s]
  · simp
  · intro r _ hr; simp [hr, zero_z3Mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sK_kSingle_single (s : KIdx) (m : Fin 3 → ℤ) (c : ℤ) :
    sK (kSingle s (Finsupp.single m c)) = sKMono m c s := by
  funext t
  simp only [sK, kSingle]
  rw [Finset.sum_eq_single s]
  · simp only [ite_true]
    exact Finsupp.sum_single_index (by cases s <;> simp [sKMono])
  · intro r _ hrs; simp [hrs]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sK_sKMono (m : Fin 3 → ℤ) (c : ℤ) (s : KIdx) :
    sK (sKMono m c s) = 0 := by
  -- Every monomial produced by sKMono on e_1/e_12/e_13/e_123 is killed by sKMono;
  -- on e_2/e_23 it has m_0 = 0 (so foxQ 0 0 = 0); on e_3 it has m_0 = m_1 = 0!
  have hfox0 : ∀ i, foxQ i 0 = 0 := fun i => by simp [foxQ]
  have hsK_e2 : ∀ p : Z3Poly, (∀ v ∈ p.support, v 0 = 0) →
      sK (kSingle .e2 p) = 0 := by
    intro p hp
    funext t
    simp only [sK, kSingle, Pi.zero_apply]
    rw [Finset.sum_eq_single .e2]
    · simp only [ite_true, Finsupp.sum]
      refine Finset.sum_eq_zero fun v hv => ?_
      simp [sKMono, hp v hv, hfox0, zero_z3Mul]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsK_e3 : ∀ p : Z3Poly, (∀ v ∈ p.support, v 0 = 0 ∧ v 1 = 0) →
      sK (kSingle .e3 p) = 0 := by
    intro p hp
    funext t
    simp only [sK, kSingle, Pi.zero_apply]
    rw [Finset.sum_eq_single .e3]
    · simp only [ite_true, Finsupp.sum]
      refine Finset.sum_eq_zero fun v hv => ?_
      simp [sKMono, (hp v hv).1, (hp v hv).2, hfox0, zero_z3Mul]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsK_e23 : ∀ p : Z3Poly, (∀ v ∈ p.support, v 0 = 0) →
      sK (kSingle .e23 p) = 0 := by
    intro p hp
    funext t
    simp only [sK, kSingle, Pi.zero_apply]
    rw [Finset.sum_eq_single .e23]
    · simp only [ite_true, Finsupp.sum]
      refine Finset.sum_eq_zero fun v hv => ?_
      simp [sKMono, hp v hv, hfox0, zero_z3Mul]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsupp_fox : ∀ (i j : Fin 3) (n : ℤ), i ≠ j → ∀ v ∈ (foxQ i n).support, v j = 0 := by
    intro i j n hij v hv
    by_cases hn : 0 ≤ n
    · simp only [foxQ, if_pos hn] at hv
      have := Finsupp.support_finsetSum hv
      rcases Finset.mem_biUnion.mp this with ⟨k, _, hvk⟩
      have hveq := Finsupp.support_single_subset hvk
      rw [Finset.mem_singleton] at hveq
      subst hveq; simp [stdVec, Pi.single_eq_of_ne hij.symm]
    · simp only [foxQ, if_neg hn, Finsupp.support_neg] at hv
      have := Finsupp.support_finsetSum hv
      rcases Finset.mem_biUnion.mp this with ⟨k, _, hvk⟩
      have hveq := Finsupp.support_single_subset hvk
      rw [Finset.mem_singleton] at hveq
      subst hveq; simp [stdVec, Pi.single_eq_of_ne hij.symm]
  have hsupp_mul : ∀ (p q : Z3Poly) (j : Fin 3),
      (∀ v ∈ p.support, v j = 0) → (∀ v ∈ q.support, v j = 0) →
      ∀ v ∈ (z3Mul p q).support, v j = 0 := by
    intro p q j hp hq v hv
    simp only [z3Mul, Finsupp.sum] at hv
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hv) with ⟨m₁, hm₁, hv₁⟩
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hv₁) with ⟨m₂, hm₂, hv₂⟩
    have hveq := Finsupp.support_single_subset hv₂
    rw [Finset.mem_singleton] at hveq; subst hveq
    simp [hp m₁ hm₁, hq m₂ hm₂]
  have hsupp_smul : ∀ (d : ℤ) (p : Z3Poly) (j : Fin 3),
      (∀ v ∈ p.support, v j = 0) → ∀ v ∈ (d • p).support, v j = 0 := fun d p j hp v hv =>
    hp v (Finsupp.support_smul hv)
  have hsK_zero_idx : ∀ r : KIdx, (r = .e1 ∨ r = .e12 ∨ r = .e13 ∨ r = .e123) →
      ∀ p : Z3Poly, sK (kSingle r p) = 0 := by
    intro r hr p; funext t; simp only [sK, kSingle, Pi.zero_apply]
    rw [Finset.sum_eq_single r]
    · rcases hr with rfl | rfl | rfl | rfl <;> simp [sKMono]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  cases s with
  | e1 | e12 | e13 | e123 => simp [sKMono, sK_zero]
  | e2 =>
    have heq : sKMono m c .e2 = kSingle .e12
        (c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2))) := by
      funext t; simp [sKMono, kSingle]
    rw [heq]; exact hsK_zero_idx .e12 (Or.inr (Or.inl rfl)) _
  | e23 =>
    have heq : sKMono m c .e23 = kSingle .e123
        (c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2))) := by
      funext t; simp [sKMono, kSingle]
    rw [heq]; exact hsK_zero_idx .e123 (Or.inr (Or.inr (Or.inr rfl))) _
  | e3 =>
    have heq : sKMono m c .e3 =
        kSingle .e13 (c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2))) +
        kSingle .e23 (c • z3Mul (foxQ 1 (m 1)) (z3Mono (m 2 • stdVec 2))) := by
      funext t; cases t <;> simp [sKMono, kSingle]
    rw [heq, sK_add, hsK_zero_idx .e13 (Or.inr (Or.inr (Or.inl rfl))), zero_add]
    refine hsK_e23 _ (hsupp_smul _ _ 0 (hsupp_mul _ _ 0 (hsupp_fox 1 0 _ (by decide)) ?_))
    intro v hv; rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]
    simp [stdVec]
  | e0 =>
    have heq : sKMono m c .e0 =
        kSingle .e1 (c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2))) +
        kSingle .e2 (c • z3Mul (foxQ 1 (m 1)) (z3Mono (m 2 • stdVec 2))) +
        kSingle .e3 (c • foxQ 2 (m 2)) := by
      funext t; cases t <;> simp [sKMono, kSingle]
    rw [heq, sK_add, sK_add, hsK_zero_idx .e1 (Or.inl rfl), zero_add]
    rw [hsK_e2, zero_add]
    · exact hsK_e3 _ fun v hv => ⟨hsupp_smul _ _ 0 (hsupp_fox 2 0 _ (by decide)) v hv,
        hsupp_smul _ _ 1 (hsupp_fox 2 1 _ (by decide)) v hv⟩
    · refine hsupp_smul _ _ 0 (hsupp_mul _ _ 0 (hsupp_fox 1 0 _ (by decide)) ?_)
      intro v hv; rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]
      simp [stdVec]

lemma sK_sK (u : KChain) : sK (sK u) = 0 := by
  have h1 : ∀ s p, sK (sK (kSingle s p)) = 0 := by
    intro s p
    induction p using Finsupp.induction_linear with
    | zero =>
      have : kSingle s 0 = 0 := by funext t; simp [kSingle]
      rw [this, sK_zero, sK_zero]
    | add p₁ p₂ h₁ h₂ =>
      have : kSingle s (p₁ + p₂) = kSingle s p₁ + kSingle s p₂ := by
        funext t; simp [kSingle]; split_ifs <;> simp
      rw [this, sK_add, sK_add, h₁, h₂, add_zero]
    | single m c => rw [sK_kSingle_single, sK_sKMono]
  rw [kChain_eq_sum u]
  have hsK_sum : ∀ (S : Finset KIdx) (f : KIdx → KChain),
      sK (∑ s ∈ S, f s) = ∑ s ∈ S, sK (f s) := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => simp [sK_zero]
    | insert a S ha ih => simp [Finset.sum_insert ha, sK_add, ih]
  rw [hsK_sum, hsK_sum]
  exact Finset.sum_eq_zero fun s _ => h1 s (u s)

/-- Exact contracting homotopy identity for the Koszul complex `K_*(ℤ³)`. -/
lemma dK_sK_add_sK_dK (u : KChain) :
    dK (sK u) + sK (dK u) = u - kSingle .e0 (Finsupp.single 0 (epsPoly (u .e0))) := by
  have hfox_succ : ∀ (i : Fin 3) (n : ℤ),
      foxQ i (n + 1) - foxQ i n = z3Mono (n • stdVec i) := by
    intro i n
    by_cases hn : 0 ≤ n
    · have hn1 : 0 ≤ n + 1 := by omega
      have hto : (n + 1).toNat = n.toNat + 1 := by omega
      simp only [foxQ, if_pos hn, if_pos hn1, hto, Finset.sum_range_succ, add_sub_cancel_left]
      rw [Int.toNat_of_nonneg hn]; rfl
    · by_cases hn1 : 0 ≤ n + 1
      · have hne : n = -1 := by omega
        subst hne; simp [foxQ, z3Mono]
      · have hto : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
        simp only [foxQ, if_neg hn, if_neg hn1, hto, Finset.sum_range_succ]
        have hval : (-(((-(n + 1)).toNat : ℤ) + 1)) = n := by omega
        rw [sub_neg_eq_add, ← add_assoc, neg_add_cancel, zero_add, ← neg_smul, hval]; rfl
  have hmul_sub : ∀ (i : Fin 3) (m : Fin 3 → ℤ) (c : ℤ),
      z3Mul (Finsupp.single m c) (z3Mono (stdVec i) - z3One) =
        Finsupp.single (m + stdVec i) c - Finsupp.single m c := by
    intro i m c
    rw [z3Mul_sub, z3Mono, z3One, z3Mul_single, z3Mul_single, mul_one, add_zero]
  have hmono_add : ∀ a b : Fin 3 → ℤ, z3Mul (z3Mono a) (z3Mono b) = z3Mono (a + b) := by
    intro a b; simp [z3Mono, z3Mul_single]
  have hsingle_eq : ∀ (c : ℤ) (a : Fin 3 → ℤ), c • z3Mono a = Finsupp.single a c := by
    intro c a; simp [z3Mono, Finsupp.smul_single]
  have h_t1 : ∀ (m : Fin 3 → ℤ) (c : ℤ),
      z3Mul (c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2)))
        (z3Mono (stdVec 0) - z3One) =
        c • (z3Mono m - z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2)) := by
    intro m c
    rw [smul_z3Mul, z3Mul_comm (foxQ 0 (m 0)), z3Mul_assoc, z3Mul_comm (foxQ 0 (m 0)),
      z3Mul_sub_one_foxQ, z3Mul_sub, z3Mul_one, hmono_add, add_comm, vec_decomp]
  have h_t2 : ∀ (m : Fin 3 → ℤ) (c : ℤ),
      z3Mul (c • z3Mul (foxQ 1 (m 1)) (z3Mono (m 2 • stdVec 2)))
        (z3Mono (stdVec 1) - z3One) =
        c • (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2) - z3Mono (m 2 • stdVec 2)) := by
    intro m c
    rw [smul_z3Mul, z3Mul_comm (foxQ 1 (m 1)), z3Mul_assoc, z3Mul_comm (foxQ 1 (m 1)),
      z3Mul_sub_one_foxQ, z3Mul_sub, z3Mul_one, hmono_add, add_comm]
  have h_t3 : ∀ (m : Fin 3 → ℤ) (c : ℤ),
      z3Mul (c • foxQ 2 (m 2)) (z3Mono (stdVec 2) - z3One) =
        c • (z3Mono (m 2 • stdVec 2) - z3One) := by
    intro m c
    rw [smul_z3Mul, z3Mul_comm, z3Mul_sub_one_foxQ]
  have hsK_diff : ∀ (s : KIdx) (i : Fin 3) (m : Fin 3 → ℤ) (c : ℤ),
      sK (kSingle s (z3Mul (Finsupp.single m c) (z3Mono (stdVec i) - z3One))) =
        sKMono (m + stdVec i) c s - sKMono m c s := by
    intro s i m c
    rw [hmul_sub]
    have : kSingle s (Finsupp.single (m + stdVec i) c - Finsupp.single m c) =
        kSingle s (Finsupp.single (m + stdVec i) c) - kSingle s (Finsupp.single m c) := by
      funext t; simp [kSingle]; split_ifs <;> simp
    rw [this, sK_sub, sK_kSingle_single, sK_kSingle_single]
  have hstep0 : ∀ (m : Fin 3 → ℤ) (c : ℤ),
      c • z3Mul (foxQ 0 ((m + stdVec 0) 0))
          (z3Mono ((m + stdVec 0) 1 • stdVec 1 + (m + stdVec 0) 2 • stdVec 2)) -
      c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2)) =
      Finsupp.single m c := by
    intro m c
    have h0 : (m + stdVec 0) 0 = m 0 + 1 := by simp [stdVec]
    have h1 : (m + stdVec 0) 1 = m 1 := by simp [stdVec]
    have h2 : (m + stdVec 0) 2 = m 2 := by simp [stdVec]
    rw [h0, h1, h2, ← smul_sub, ← sub_z3Mul, hfox_succ, hmono_add, vec_decomp, hsingle_eq]
  have hstep1_0 : ∀ (m : Fin 3 → ℤ) (c : ℤ),
      c • z3Mul (foxQ 0 ((m + stdVec 1) 0))
          (z3Mono ((m + stdVec 1) 1 • stdVec 1 + (m + stdVec 1) 2 • stdVec 2)) -
      c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2)) =
      z3Mul (c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2)))
        (z3Mono (stdVec 1) - z3One) := by
    intro m c
    have h0 : (m + stdVec 1) 0 = m 0 := by simp [stdVec]
    have h1 : (m + stdVec 1) 1 = m 1 + 1 := by simp [stdVec]
    have h2 : (m + stdVec 1) 2 = m 2 := by simp [stdVec]
    have hv : (m 1 + 1) • stdVec 1 + m 2 • stdVec 2 =
        m 1 • stdVec 1 + m 2 • stdVec 2 + stdVec 1 := by
      rw [add_smul, one_smul]; abel
    rw [h0, h1, h2, hv, smul_z3Mul, z3Mul_sub, z3Mul_one, z3Mul_assoc, hmono_add, smul_sub]
  have hstep2_0 : ∀ (m : Fin 3 → ℤ) (c : ℤ),
      c • z3Mul (foxQ 0 ((m + stdVec 2) 0))
          (z3Mono ((m + stdVec 2) 1 • stdVec 1 + (m + stdVec 2) 2 • stdVec 2)) -
      c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2)) =
      z3Mul (c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2)))
        (z3Mono (stdVec 2) - z3One) := by
    intro m c
    have h0 : (m + stdVec 2) 0 = m 0 := by simp [stdVec]
    have h1 : (m + stdVec 2) 1 = m 1 := by simp [stdVec]
    have h2 : (m + stdVec 2) 2 = m 2 + 1 := by simp [stdVec]
    have hv : m 1 • stdVec 1 + (m 2 + 1) • stdVec 2 =
        m 1 • stdVec 1 + m 2 • stdVec 2 + stdVec 2 := by
      rw [add_smul, one_smul]; abel
    rw [h0, h1, h2, hv, smul_z3Mul, z3Mul_sub, z3Mul_one, z3Mul_assoc, hmono_add, smul_sub]
  have hstep1_1 : ∀ (m : Fin 3 → ℤ) (c : ℤ),
      c • z3Mul (foxQ 1 ((m + stdVec 1) 1)) (z3Mono ((m + stdVec 1) 2 • stdVec 2)) -
      c • z3Mul (foxQ 1 (m 1)) (z3Mono (m 2 • stdVec 2)) =
      c • z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2) := by
    intro m c
    have h1 : (m + stdVec 1) 1 = m 1 + 1 := by simp [stdVec]
    have h2 : (m + stdVec 1) 2 = m 2 := by simp [stdVec]
    rw [h1, h2, ← smul_sub, ← sub_z3Mul, hfox_succ, hmono_add]
  have hstep2_1 : ∀ (m : Fin 3 → ℤ) (c : ℤ),
      c • z3Mul (foxQ 1 ((m + stdVec 2) 1)) (z3Mono ((m + stdVec 2) 2 • stdVec 2)) -
      c • z3Mul (foxQ 1 (m 1)) (z3Mono (m 2 • stdVec 2)) =
      z3Mul (c • z3Mul (foxQ 1 (m 1)) (z3Mono (m 2 • stdVec 2)))
        (z3Mono (stdVec 2) - z3One) := by
    intro m c
    have h1 : (m + stdVec 2) 1 = m 1 := by simp [stdVec]
    have h2 : (m + stdVec 2) 2 = m 2 + 1 := by simp [stdVec]
    rw [h1, h2, smul_z3Mul, z3Mul_sub, z3Mul_one, z3Mul_assoc, hmono_add, smul_sub]
    congr 2; congr 2
    rw [add_smul, one_smul]
  have hstep2_2 : ∀ (m : Fin 3 → ℤ) (c : ℤ),
      c • foxQ 2 ((m + stdVec 2) 2) - c • foxQ 2 (m 2) = c • z3Mono (m 2 • stdVec 2) := by
    intro m c
    have h2 : (m + stdVec 2) 2 = m 2 + 1 := by simp [stdVec]
    rw [h2, ← smul_sub, hfox_succ]
  have hlin : ∀ (s : KIdx) (m : Fin 3 → ℤ) (c : ℤ),
      dK (sK (kSingle s (Finsupp.single m c))) + sK (dK (kSingle s (Finsupp.single m c))) =
        kSingle s (Finsupp.single m c) -
          kSingle .e0 (Finsupp.single 0 (epsPoly (kSingle s (Finsupp.single m c) .e0))) := by
    intro s m c
    rw [sK_kSingle_single]
    cases s with
    | e0 =>
      have hd0 : dK (kSingle .e0 (Finsupp.single m c)) = 0 := by
        funext t; simp [dK_kSingle, dKBasis, z3Mul_zero]
      rw [hd0, sK_zero, add_zero]
      funext t
      simp only [dK, sum_kIdx, Pi.sub_apply, kSingle]
      cases t
      · simp only [sKMono, dKBasis, ite_true, ite_false, reduceCtorEq, z3Mul_zero, zero_z3Mul,
          add_zero, zero_add, h_t1, h_t2, h_t3, epsPoly_single]
        simp only [smul_sub, hsingle_eq, z3One, Finsupp.smul_single, smul_eq_mul, mul_one]
        abel
      all_goals
        simp only [sKMono, dKBasis, ite_true, ite_false, reduceCtorEq, z3Mul_zero, zero_z3Mul,
          add_zero, sub_zero]
    | e1 =>
      have hd : dK (kSingle .e1 (Finsupp.single m c)) =
          kSingle .e0 (z3Mul (Finsupp.single m c) (z3Mono (stdVec 0) - z3One)) := by
        funext t; cases t <;> simp only [dK_kSingle, dKBasis, kSingle, ite_true, ite_false,
          reduceCtorEq, z3Mul_zero]
      have h0 : dK (sKMono m c .e1) = 0 := by rw [sKMono, dK_zero]
      rw [hd, hsK_diff, h0, zero_add]
      funext t; cases t
      · simp [sKMono, kSingle, epsPoly_zero]
      · simp only [Pi.sub_apply, sKMono, kSingle, ite_true, ite_false, reduceCtorEq, sub_zero,
          hstep0]
      · have h1 : (m + stdVec 0) 1 = m 1 := by simp [stdVec]
        have h2 : (m + stdVec 0) 2 = m 2 := by simp [stdVec]
        simp [sKMono, kSingle, h1, h2]
      · have h2 : (m + stdVec 0) 2 = m 2 := by simp [stdVec]
        simp [sKMono, kSingle, h2]
      · simp [sKMono, kSingle]
      · simp [sKMono, kSingle]
      · simp [sKMono, kSingle]
      · simp [sKMono, kSingle]
    | e2 =>
      have hd : dK (kSingle .e2 (Finsupp.single m c)) =
          kSingle .e0 (z3Mul (Finsupp.single m c) (z3Mono (stdVec 1) - z3One)) := by
        funext t; cases t <;> simp only [dK_kSingle, dKBasis, kSingle, ite_true, ite_false,
          reduceCtorEq, z3Mul_zero]
      rw [hd, hsK_diff]
      funext t; simp only [dK, sum_kIdx, Pi.add_apply, Pi.sub_apply, kSingle]
      cases t
      · simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul, epsPoly_zero]
      · simp only [sKMono, dKBasis, ite_true, ite_false, reduceCtorEq, z3Mul_zero, zero_z3Mul,
          z3Mul_neg, add_zero, zero_add, sub_zero, hstep1_0]
        abel
      · simp only [sKMono, dKBasis, ite_true, ite_false, reduceCtorEq, z3Mul_zero, zero_z3Mul,
          add_zero, zero_add, sub_zero, h_t1, hstep1_1, smul_sub, hsingle_eq]
        abel
      · have h2 : (m + stdVec 1) 2 = m 2 := by simp [stdVec]
        simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul, h2]
      · simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul]
      · simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul]
      · simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul]
      · simp [sKMono, dKBasis, z3Mul_zero]
    | e3 =>
      have hd : dK (kSingle .e3 (Finsupp.single m c)) =
          kSingle .e0 (z3Mul (Finsupp.single m c) (z3Mono (stdVec 2) - z3One)) := by
        funext t; cases t <;> simp only [dK_kSingle, dKBasis, kSingle, ite_true, ite_false,
          reduceCtorEq, z3Mul_zero]
      rw [hd, hsK_diff]
      funext t; simp only [dK, sum_kIdx, Pi.add_apply, Pi.sub_apply, kSingle]
      cases t
      · simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul, epsPoly_zero]
      · simp only [sKMono, dKBasis, ite_true, ite_false, reduceCtorEq, z3Mul_zero, zero_z3Mul,
          z3Mul_neg, add_zero, zero_add, sub_zero, hstep2_0]
        abel
      · simp only [sKMono, dKBasis, ite_true, ite_false, reduceCtorEq, z3Mul_zero, zero_z3Mul,
          z3Mul_neg, add_zero, zero_add, sub_zero, hstep2_1]
        abel
      · simp only [sKMono, dKBasis, ite_true, ite_false, reduceCtorEq, z3Mul_zero, zero_z3Mul,
          add_zero, zero_add, sub_zero, h_t1, h_t2, hstep2_2, smul_sub, hsingle_eq]
        abel
      · simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul]
      · simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul]
      · simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul]
      · simp [sKMono, dKBasis, z3Mul_zero]
    | e12 =>
      have hd : dK (kSingle .e12 (Finsupp.single m c)) =
          kSingle .e2 (z3Mul (Finsupp.single m c) (z3Mono (stdVec 0) - z3One)) -
          kSingle .e1 (z3Mul (Finsupp.single m c) (z3Mono (stdVec 1) - z3One)) := by
        funext t; cases t <;> simp only [dK_kSingle, dKBasis, kSingle, Pi.sub_apply, ite_true,
          ite_false, reduceCtorEq, z3Mul_zero, z3Mul_neg, sub_zero, zero_sub]
      have h0 : dK (sKMono m c .e12) = 0 := by rw [sKMono, dK_zero]
      rw [hd, sK_sub, hsK_diff, hsK_diff, h0, zero_add]
      funext t; cases t <;>
        simp only [Pi.sub_apply, Pi.zero_apply, sKMono, kSingle, ite_true, ite_false, reduceCtorEq,
          epsPoly_zero, Finsupp.single_zero, sub_zero, hstep0]
    | e13 =>
      have hd : dK (kSingle .e13 (Finsupp.single m c)) =
          kSingle .e3 (z3Mul (Finsupp.single m c) (z3Mono (stdVec 0) - z3One)) -
          kSingle .e1 (z3Mul (Finsupp.single m c) (z3Mono (stdVec 2) - z3One)) := by
        funext t; cases t <;> simp only [dK_kSingle, dKBasis, kSingle, Pi.sub_apply, ite_true,
          ite_false, reduceCtorEq, z3Mul_zero, z3Mul_neg, sub_zero, zero_sub]
      have h0 : dK (sKMono m c .e13) = 0 := by rw [sKMono, dK_zero]
      rw [hd, sK_sub, hsK_diff, hsK_diff, h0, zero_add]
      funext t; cases t
      · simp [sKMono, kSingle, epsPoly_zero]
      · simp [sKMono, kSingle]
      · simp [sKMono, kSingle]
      · simp [sKMono, kSingle]
      · simp [sKMono, kSingle]
      · simp only [Pi.sub_apply, Pi.zero_apply, sKMono, kSingle, ite_true, ite_false, reduceCtorEq,
          sub_zero, hstep0]
      · have h1 : (m + stdVec 0) 1 = m 1 := by simp [stdVec]
        have h2 : (m + stdVec 0) 2 = m 2 := by simp [stdVec]
        simp [sKMono, kSingle, h1, h2]
      · simp [sKMono, kSingle]
    | e23 =>
      have hd : dK (kSingle .e23 (Finsupp.single m c)) =
          kSingle .e3 (z3Mul (Finsupp.single m c) (z3Mono (stdVec 1) - z3One)) -
          kSingle .e2 (z3Mul (Finsupp.single m c) (z3Mono (stdVec 2) - z3One)) := by
        funext t; cases t <;> simp only [dK_kSingle, dKBasis, kSingle, Pi.sub_apply, ite_true,
          ite_false, reduceCtorEq, z3Mul_zero, z3Mul_neg, sub_zero, zero_sub]
      rw [hd, sK_sub, hsK_diff, hsK_diff]
      funext t; simp only [dK, sum_kIdx, Pi.add_apply, Pi.sub_apply, kSingle]
      cases t
      · simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul, epsPoly_zero]
      · simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul]
      · simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul]
      · simp [sKMono, dKBasis, z3Mul_zero, zero_z3Mul]
      · simp only [sKMono, dKBasis, ite_true, ite_false, reduceCtorEq, z3Mul_zero, zero_z3Mul,
          add_zero, zero_add, sub_zero, hstep2_0]
        abel
      · simp only [sKMono, dKBasis, ite_true, ite_false, reduceCtorEq, z3Mul_zero, zero_z3Mul,
          z3Mul_neg, add_zero, zero_add, sub_zero, hstep1_0]
        abel
      · simp only [sKMono, dKBasis, ite_true, ite_false, reduceCtorEq, z3Mul_zero, zero_z3Mul,
          add_zero, zero_add, sub_zero, h_t1, hstep1_1, smul_sub, hsingle_eq]
        abel
      · simp [sKMono, dKBasis, z3Mul_zero]
    | e123 =>
      have hd : dK (kSingle .e123 (Finsupp.single m c)) =
          kSingle .e23 (z3Mul (Finsupp.single m c) (z3Mono (stdVec 0) - z3One)) -
          kSingle .e13 (z3Mul (Finsupp.single m c) (z3Mono (stdVec 1) - z3One)) +
          kSingle .e12 (z3Mul (Finsupp.single m c) (z3Mono (stdVec 2) - z3One)) := by
        funext t; cases t <;> simp only [dK_kSingle, dKBasis, kSingle, Pi.add_apply, Pi.sub_apply,
          ite_true, ite_false, reduceCtorEq, z3Mul_zero, z3Mul_neg, sub_zero, zero_sub, add_zero,
          zero_add]
      have h0 : dK (sKMono m c .e123) = 0 := by rw [sKMono, dK_zero]
      rw [hd, sK_add, sK_sub, hsK_diff, hsK_diff, hsK_diff, h0, zero_add]
      have hstep0' := hstep0 m c
      simp only [Pi.add_apply] at hstep0'
      funext t; cases t
      · simp [sKMono, kSingle, epsPoly_zero]
      · simp [sKMono, kSingle]
      · simp [sKMono, kSingle]
      · simp [sKMono, kSingle]
      · simp [sKMono, kSingle]
      · simp [sKMono, kSingle]
      · simp [sKMono, kSingle]
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, sKMono, kSingle, ite_true, ite_false,
          reduceCtorEq, sub_zero, add_zero, hstep0']
  -- Lift hlin from kSingle s (single m c) to arbitrary u : KChain
  have hsingle_poly : ∀ (s : KIdx) (p : Z3Poly),
      dK (sK (kSingle s p)) + sK (dK (kSingle s p)) =
        kSingle s p - kSingle .e0 (Finsupp.single 0 (epsPoly (kSingle s p .e0))) := by
    intro s p
    induction p using Finsupp.induction_linear with
    | zero =>
      have : kSingle s 0 = 0 := by funext t; simp [kSingle]
      rw [this, sK_zero, dK_zero, sK_zero]; funext t; simp [kSingle, epsPoly_zero]
    | add p₁ p₂ h₁ h₂ =>
      have hk : kSingle s (p₁ + p₂) = kSingle s p₁ + kSingle s p₂ := by
        funext t; simp [kSingle]; split_ifs <;> simp
      rw [hk, sK_add, dK_add, dK_add, sK_add]
      calc dK (sK (kSingle s p₁)) + dK (sK (kSingle s p₂)) +
            (sK (dK (kSingle s p₁)) + sK (dK (kSingle s p₂)))
          = (dK (sK (kSingle s p₁)) + sK (dK (kSingle s p₁))) +
            (dK (sK (kSingle s p₂)) + sK (dK (kSingle s p₂))) := by abel
        _ = (kSingle s p₁ - kSingle .e0 (Finsupp.single 0 (epsPoly (kSingle s p₁ .e0)))) +
            (kSingle s p₂ - kSingle .e0 (Finsupp.single 0 (epsPoly (kSingle s p₂ .e0)))) := by
          rw [h₁, h₂]
        _ = _ := by
          funext t; simp only [Pi.add_apply, Pi.sub_apply, kSingle, epsPoly_add, Finsupp.single_add]
          split_ifs <;> abel
    | single m c => exact hlin s m c
  rw [kChain_eq_sum u]
  have hsum : ∀ (S : Finset KIdx) (f : KIdx → KChain),
      (∀ s ∈ S, dK (sK (f s)) + sK (dK (f s)) =
        f s - kSingle .e0 (Finsupp.single 0 (epsPoly (f s .e0)))) →
      dK (sK (∑ s ∈ S, f s)) + sK (dK (∑ s ∈ S, f s)) =
        (∑ s ∈ S, f s) - kSingle .e0 (Finsupp.single 0 (epsPoly ((∑ s ∈ S, f s) .e0))) := by
    intro S f hf; classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, sK_zero, dK_zero, add_zero, Pi.zero_apply, epsPoly_zero,
        Finsupp.single_zero, zero_sub]
      funext t; simp [kSingle]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, sK_add, dK_add, dK_add, sK_add]
      have h1 := hf a (Finset.mem_insert_self a S)
      have h2 := ih (fun s hs => hf s (Finset.mem_insert_of_mem hs))
      calc dK (sK (f a)) + dK (sK (∑ s ∈ S, f s)) +
            (sK (dK (f a)) + sK (dK (∑ s ∈ S, f s)))
          = (dK (sK (f a)) + sK (dK (f a))) +
            (dK (sK (∑ s ∈ S, f s)) + sK (dK (∑ s ∈ S, f s))) := by abel
        _ = (f a - kSingle .e0 (Finsupp.single 0 (epsPoly (f a .e0)))) +
            ((∑ s ∈ S, f s) -
              kSingle .e0 (Finsupp.single 0 (epsPoly ((∑ s ∈ S, f s) .e0)))) := by rw [h1, h2]
        _ = _ := by
          funext t; simp only [Pi.add_apply, Pi.sub_apply, kSingle, epsPoly_add, Finsupp.single_add]
          split_ifs <;> abel
  exact hsum Finset.univ (fun s => kSingle s (u s)) (fun s _ => hsingle_poly s (u s))

/-! ### Part 2b: `koszulLift`, `eps_koszulLift`, `extDiff_extWedge_zero`, `dKK`, `koszulHom` -/

lemma mapAPoly_sum {ι : Type*} (A : Matrix (Fin 3) (Fin 3) ℤ) (s : Finset ι) (f : ι → Z3Poly) :
    mapAPoly A (∑ i ∈ s, f i) = ∑ i ∈ s, mapAPoly A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mapAPoly_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, mapAPoly_add, ih]

lemma dKBasis_deg (s t : KIdx) (h : dKBasis s t ≠ 0) : t.deg + 1 = s.deg := by
  cases s <;> cases t <;> simp [dKBasis, KIdx.deg] at h ⊢

lemma sKMono_deg (m : Fin 3 → ℤ) (c : ℤ) (s t : KIdx) (h : sKMono m c s t ≠ 0) :
    t.deg = s.deg + 1 := by
  cases s <;> cases t <;> simp [sKMono, KIdx.deg] at h ⊢

lemma dK_deg (u : KChain) (k : ℕ) (hu : ∀ s, s.deg ≠ k → u s = 0)
    (t : KIdx) (ht : t.deg + 1 ≠ k) : dK u t = 0 := by
  simp only [dK]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s.deg = k
  · have hd : dKBasis s t = 0 := by
      by_contra h
      exact ht (by rw [dKBasis_deg s t h, hs])
    rw [hd, z3Mul_zero]
  · rw [hu s hs, zero_z3Mul]

lemma finsupp_sum_eq_zero {α β M : Type*} [Zero β] [AddCommMonoid M]
    (p : α →₀ β) (f : α → β → M) (hf : ∀ a b, f a b = 0) : p.sum f = 0 :=
  Finset.sum_eq_zero fun a _ => hf a (p a)

lemma sKMono_zero (m : Fin 3 → ℤ) (s t : KIdx) : sKMono m 0 s t = 0 := by
  cases s <;> cases t <;> simp [sKMono]

lemma sKMono_add (m : Fin 3 → ℤ) (c₁ c₂ : ℤ) (s t : KIdx) :
    sKMono m (c₁ + c₂) s t = sKMono m c₁ s t + sKMono m c₂ s t := by
  cases s <;> cases t <;> simp [sKMono, add_smul]

lemma sKMono_mul (m : Fin 3 → ℤ) (c₁ c₂ : ℤ) (s t : KIdx) :
    sKMono m (c₁ * c₂) s t = c₁ • sKMono m c₂ s t := by
  cases s <;> cases t <;> simp [sKMono, mul_smul]

lemma sK_deg (u : KChain) (k : ℕ) (hu : ∀ s, s.deg ≠ k → u s = 0)
    (t : KIdx) (ht : t.deg ≠ k + 1) : sK u t = 0 := by
  simp only [sK]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s.deg = k
  · refine finsupp_sum_eq_zero _ _ fun m c => ?_
    by_contra h
    exact ht (by rw [sKMono_deg m c s t h, hs])
  · rw [hu s hs, Finsupp.sum_zero_index]

lemma evalSemiK_zero (A : Matrix (Fin 3) (Fin 3) ℤ) (f : KIdx → KChain) :
    evalSemiK A f 0 = 0 := by
  funext t; simp [evalSemiK, mapAPoly_zero, zero_z3Mul]

lemma evalSemiK_add (A : Matrix (Fin 3) (Fin 3) ℤ) (f : KIdx → KChain) (u v : KChain) :
    evalSemiK A f (u + v) = evalSemiK A f u + evalSemiK A f v := by
  funext t
  simp only [evalSemiK, Pi.add_apply, mapAPoly_add, add_z3Mul, Finset.sum_add_distrib]

lemma evalSemiK_congr (A : Matrix (Fin 3) (Fin 3) ℤ) (f g : KIdx → KChain) (u : KChain)
    (h : ∀ s, u s ≠ 0 → f s = g s) : evalSemiK A f u = evalSemiK A g u := by
  funext t
  simp only [evalSemiK]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hu : u s = 0
  · simp [hu, mapAPoly_zero, zero_z3Mul]
  · rw [h s hu]

lemma evalSemiK_deg (A : Matrix (Fin 3) (Fin 3) ℤ) (f : KIdx → KChain) (u : KChain) (k : ℕ)
    (hf : ∀ s t, t.deg ≠ s.deg → f s t = 0) (hu : ∀ s, s.deg ≠ k → u s = 0)
    (t : KIdx) (ht : t.deg ≠ k) : evalSemiK A f u t = 0 := by
  simp only [evalSemiK]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s.deg = k
  · rw [hf s t (by omega), z3Mul_zero]
  · rw [hu s hs, mapAPoly_zero, zero_z3Mul]

lemma koszulLift1_deg (A : Matrix (Fin 3) (Fin 3) ℤ) (s t : KIdx) (h : t.deg ≠ s.deg) :
    koszulLift1 A s t = 0 := by
  cases s
  · simp only [koszulLift1]; split_ifs with ht
    · subst ht; exact absurd rfl h
    · rfl
  · exact sK_deg _ 0 (fun r hr => by
      simp only [evalSemiK]
      refine Finset.sum_eq_zero fun s' _ => ?_
      have hr0 : r ≠ .e0 := by intro he; subst he; exact hr rfl
      simp [hr0, z3Mul_zero]) t h
  · exact sK_deg _ 0 (fun r hr => by
      simp only [evalSemiK]
      refine Finset.sum_eq_zero fun s' _ => ?_
      have hr0 : r ≠ .e0 := by intro he; subst he; exact hr rfl
      simp [hr0, z3Mul_zero]) t h
  · exact sK_deg _ 0 (fun r hr => by
      simp only [evalSemiK]
      refine Finset.sum_eq_zero fun s' _ => ?_
      have hr0 : r ≠ .e0 := by intro he; subst he; exact hr rfl
      simp [hr0, z3Mul_zero]) t h
  all_goals simp [koszulLift1]

lemma koszulLift2_deg (A : Matrix (Fin 3) (Fin 3) ℤ) (s t : KIdx) (h : t.deg ≠ s.deg) :
    koszulLift2 A s t = 0 := by
  cases s
  case e12 | e13 | e23 =>
    simp only [KIdx.deg] at h
    exact sK_deg _ 1 (evalSemiK_deg A (koszulLift1 A) _ 1 (koszulLift1_deg A)
      (fun r hr => by
        by_contra hd
        have := dKBasis_deg _ r hd
        change r.deg + 1 = 2 at this
        exact hr (by omega))) t h
  all_goals exact koszulLift1_deg A _ t h

lemma koszulLift_deg (A : Matrix (Fin 3) (Fin 3) ℤ) (s t : KIdx) (h : t.deg ≠ s.deg) :
    koszulLift A s t = 0 := by
  cases s
  case e123 =>
    simp only [KIdx.deg] at h
    exact sK_deg _ 2 (evalSemiK_deg A (koszulLift2 A) _ 2 (koszulLift2_deg A)
      (fun r hr => by
        by_contra hd
        have := dKBasis_deg .e123 r hd
        change r.deg + 1 = 3 at this
        exact hr (by omega))) t h
  all_goals exact koszulLift2_deg A _ t h

lemma koszulLift_eq_sK (A : Matrix (Fin 3) (Fin 3) ℤ) (s : KIdx) (hs : s ≠ .e0) :
    koszulLift A s = sK (evalSemiK A (koszulLift A) (dKBasis s)) := by
  have he0 : koszulLift A .e0 = fun t => if t = .e0 then z3One else 0 := rfl
  have h1eq : ∀ r : KIdx, r.deg = 1 → koszulLift A r = koszulLift1 A r := by
    intro r hr; cases r <;> simp [KIdx.deg] at hr <;> rfl
  have h2eq : ∀ r : KIdx, r.deg = 2 → koszulLift A r = koszulLift2 A r := by
    intro r hr; cases r <;> simp [KIdx.deg] at hr <;> rfl
  have h1 : ∀ s' : KIdx, s'.deg = 1 →
      sK (evalSemiK A (fun _ t => if t = .e0 then z3One else 0) (dKBasis s')) =
        sK (evalSemiK A (koszulLift A) (dKBasis s')) := by
    intro s' hs'
    refine congrArg sK (evalSemiK_congr A _ _ _ fun r hr => ?_)
    have hr0 : r = .e0 := by
      have := dKBasis_deg s' r hr; cases r <;> simp [KIdx.deg] at this hs' ⊢ <;> omega
    subst hr0; exact he0.symm
  have h2 : ∀ s' : KIdx, s'.deg = 2 →
      sK (evalSemiK A (koszulLift1 A) (dKBasis s')) =
        sK (evalSemiK A (koszulLift A) (dKBasis s')) := by
    intro s' hs'
    refine congrArg sK (evalSemiK_congr A _ _ _ fun r hr => ?_)
    have hrd : r.deg = 1 := by have := dKBasis_deg s' r hr; omega
    exact (h1eq r hrd).symm
  cases s
  · exact absurd rfl hs
  · exact h1 .e1 rfl
  · exact h1 .e2 rfl
  · exact h1 .e3 rfl
  · exact h2 .e12 rfl
  · exact h2 .e13 rfl
  · exact h2 .e23 rfl
  · refine congrArg sK (evalSemiK_congr A (koszulLift2 A) (koszulLift A) (dKBasis .e123) ?_)
    intro r hr
    have hrd : r.deg = 2 := by
      have := dKBasis_deg .e123 r hr; change r.deg + 1 = 3 at this; omega
    exact (h2eq r hrd).symm

lemma dK_sK_of_cycle (v : KChain) (hd : dK v = 0) (he : epsPoly (v .e0) = 0) :
    dK (sK v) = v := by
  have h := dK_sK_add_sK_dK v
  rw [hd, sK_zero, add_zero, he, Finsupp.single_zero] at h
  have hk0 : kSingle .e0 (0 : Z3Poly) = 0 := by funext t; simp [kSingle]
  rw [hk0, sub_zero] at h
  exact h

lemma dK_dKBasis (s : KIdx) : dK (dKBasis s) = 0 := by
  have h := dK_dK (kSingle s z3One)
  have h1 : dK (kSingle s z3One) = dKBasis s := by
    funext t; simp [dK_kSingle, one_z3Mul]
  rwa [h1] at h

lemma dK_evalSemiK_local (A : Matrix (Fin 3) (Fin 3) ℤ) (f : KIdx → KChain) (u : KChain)
    (hf : ∀ s, u s ≠ 0 → dK (f s) = evalSemiK A f (dKBasis s)) :
    dK (evalSemiK A f u) = evalSemiK A f (dK u) := by
  funext t
  simp only [dK, evalSemiK, z3Mul_sum_left, z3Mul_assoc]
  rw [Finset.sum_comm]
  have hL : ∀ s : KIdx, ∑ r : KIdx, z3Mul (mapAPoly A (u s)) (z3Mul (f s r) (dKBasis r t)) =
      ∑ r : KIdx, z3Mul (mapAPoly A (u s)) (z3Mul (mapAPoly A (dKBasis s r)) (f r t)) := by
    intro s
    by_cases hu : u s = 0
    · simp [hu, mapAPoly_zero, zero_z3Mul]
    · rw [← z3Mul_sum_right, ← z3Mul_sum_right]
      congr 1
      exact congrFun (hf s hu) t
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mapAPoly_sum, z3Mul_sum_left]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mapAPoly_z3Mul, z3Mul_assoc]

lemma dK_koszulLift (A : Matrix (Fin 3) (Fin 3) ℤ) (s : KIdx) :
    dK (koszulLift A s) = evalSemiK A (koszulLift A) (dKBasis s) := by
  have h0 : dK (koszulLift A .e0) = evalSemiK A (koszulLift A) (dKBasis .e0) := by
    have hL : dK (koszulLift A .e0) = 0 := by
      funext t
      simp [dK, sum_kIdx, koszulLift, koszulLift2, koszulLift1, dKBasis, z3Mul_zero, zero_z3Mul]
    rw [hL, dKBasis, evalSemiK_zero]
  have h1 : ∀ s : KIdx, s.deg = 1 →
      dK (koszulLift A s) = evalSemiK A (koszulLift A) (dKBasis s) := by
    intro s hs
    have hne : s ≠ .e0 := by intro he; subst he; simp [KIdx.deg] at hs
    rw [koszulLift_eq_sK A s hne]
    refine dK_sK_of_cycle _ ?_ ?_
    · rw [dK_evalSemiK_local A (koszulLift A) (dKBasis s)]
      · rw [dK_dKBasis, evalSemiK_zero]
      · intro r hr
        have hr0 : r = .e0 := by
          have := dKBasis_deg s r hr; cases r <;> simp [KIdx.deg] at this hs ⊢ <;> omega
        subst hr0; exact h0
    · simp only [evalSemiK, epsPoly_sum, epsPoly_z3Mul, epsPoly_mapAPoly]
      rw [sum_kIdx]
      cases s <;> simp [KIdx.deg] at hs <;>
        simp [dKBasis, epsPoly_sub, z3Mono, z3One, epsPoly_single, epsPoly_zero]
  have h2 : ∀ s : KIdx, s.deg = 2 →
      dK (koszulLift A s) = evalSemiK A (koszulLift A) (dKBasis s) := by
    intro s hs
    have hne : s ≠ .e0 := by intro he; subst he; simp [KIdx.deg] at hs
    rw [koszulLift_eq_sK A s hne]
    refine dK_sK_of_cycle _ ?_ ?_
    · rw [dK_evalSemiK_local A (koszulLift A) (dKBasis s)]
      · rw [dK_dKBasis, evalSemiK_zero]
      · intro r hr
        have hrd : r.deg = 1 := by have := dKBasis_deg s r hr; omega
        exact h1 r hrd
    · have hv0 : evalSemiK A (koszulLift A) (dKBasis s) .e0 = 0 :=
        evalSemiK_deg A (koszulLift A) (dKBasis s) 1 (koszulLift_deg A)
          (fun r hr => by by_contra hd; exact hr (by have := dKBasis_deg s r hd; omega))
          .e0 (by simp [KIdx.deg])
      rw [hv0, epsPoly_zero]
  cases s
  · exact h0
  case e1 | e2 | e3 => exact h1 _ rfl
  case e12 | e13 | e23 => exact h2 _ rfl
  case e123 =>
    rw [koszulLift_eq_sK A .e123 (by decide)]
    refine dK_sK_of_cycle _ ?_ ?_
    · rw [dK_evalSemiK_local A (koszulLift A) (dKBasis .e123)]
      · rw [dK_dKBasis, evalSemiK_zero]
      · intro r hr
        have hrd : r.deg = 2 := by
          have := dKBasis_deg .e123 r hr; change r.deg + 1 = 3 at this; omega
        exact h2 r hrd
    · have hv0 : evalSemiK A (koszulLift A) (dKBasis .e123) .e0 = 0 :=
        evalSemiK_deg A (koszulLift A) (dKBasis .e123) 2 (koszulLift_deg A)
          (fun r hr => by
            by_contra hd
            have := dKBasis_deg .e123 r hd; change r.deg + 1 = 3 at this
            exact hr (by omega))
          .e0 (by simp [KIdx.deg])
      rw [hv0, epsPoly_zero]

lemma dK_evalSemiK_koszulLift (A : Matrix (Fin 3) (Fin 3) ℤ) (u : KChain) :
    dK (evalSemiK A (koszulLift A) u) = evalSemiK A (koszulLift A) (dK u) :=
  dK_evalSemiK_local A (koszulLift A) u (fun s _ => dK_koszulLift A s)

/-- First moment functional `p ↦ ∑ c · m_i` on `Z3Poly`. -/
def momPoly (i : Fin 3) (p : Z3Poly) : ℤ :=
  p.sum fun m c => c * m i

lemma momPoly_zero (i : Fin 3) : momPoly i 0 = 0 := by simp [momPoly]
lemma momPoly_single (i : Fin 3) (m : Fin 3 → ℤ) (c : ℤ) :
    momPoly i (Finsupp.single m c) = c * m i := by simp [momPoly]
lemma momPoly_add (i : Fin 3) (p q : Z3Poly) :
    momPoly i (p + q) = momPoly i p + momPoly i q := by
  simp only [momPoly]
  exact Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)
lemma momPoly_neg (i : Fin 3) (p : Z3Poly) : momPoly i (-p) = -momPoly i p := by
  have h := momPoly_add i p (-p); rw [add_neg_cancel, momPoly_zero] at h; omega
lemma momPoly_sub (i : Fin 3) (p q : Z3Poly) :
    momPoly i (p - q) = momPoly i p - momPoly i q := by
  rw [sub_eq_add_neg, momPoly_add, momPoly_neg, sub_eq_add_neg]
lemma momPoly_sum {ι : Type*} (i : Fin 3) (s : Finset ι) (f : ι → Z3Poly) :
    momPoly i (∑ a ∈ s, f a) = ∑ a ∈ s, momPoly i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, momPoly_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, momPoly_add, ih]

lemma momPoly_z3Mul (i : Fin 3) (p q : Z3Poly) :
    momPoly i (z3Mul p q) = momPoly i p * epsPoly q + epsPoly p * momPoly i q := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [zero_z3Mul, momPoly_zero, epsPoly_zero, zero_mul, add_zero]
  | add p₁ p₂ h₁ h₂ => simp only [add_z3Mul, momPoly_add, epsPoly_add, h₁, h₂]; ring
  | single m₁ c₁ =>
    induction q using Finsupp.induction_linear with
    | zero => simp only [z3Mul_zero, momPoly_zero, epsPoly_zero, mul_zero, add_zero]
    | add q₁ q₂ h₁ h₂ => simp only [z3Mul_add, momPoly_add, epsPoly_add, h₁, h₂]; ring
    | single m₂ c₂ =>
      simp only [z3Mul_single, momPoly_single, epsPoly_single, Pi.add_apply]; ring

lemma momPoly_mul_sub_one (i : Fin 3) (v : Fin 3 → ℤ) (q : Z3Poly) :
    momPoly i (z3Mul (z3Mono v - z3One) q) = v i * epsPoly q := by
  rw [momPoly_z3Mul, momPoly_sub, epsPoly_sub]
  simp [z3Mono, z3One, momPoly_single, epsPoly_single]

lemma epsPoly_sK_eq (u : KChain) (t : KIdx) :
    epsPoly (sK u t) =
      match t with
      | .e0 => 0
      | .e1 => momPoly 0 (u .e0)
      | .e2 => momPoly 1 (u .e0)
      | .e3 => momPoly 2 (u .e0)
      | .e12 => momPoly 0 (u .e2)
      | .e13 => momPoly 0 (u .e3)
      | .e23 => momPoly 1 (u .e3)
      | .e123 => momPoly 0 (u .e23) := by
  have hsingle : ∀ (s : KIdx) (p : Z3Poly),
      epsPoly (p.sum fun m c => sKMono m c s t) =
        p.sum fun m c => epsPoly (sKMono m c s t) := by
    intro s p
    induction p using Finsupp.induction_linear with
    | zero => simp [epsPoly_zero]
    | add p₁ p₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun m => sKMono_zero m s t)
        (fun m c₁ c₂ => sKMono_add m c₁ c₂ s t)]
      rw [Finsupp.sum_add_index' (fun m => by rw [sKMono_zero, epsPoly_zero])
        (fun m c₁ c₂ => by rw [sKMono_add, epsPoly_add])]
      rw [epsPoly_add, h₁, h₂]
    | single m c =>
      rw [Finsupp.sum_single_index (sKMono_zero m s t),
        Finsupp.sum_single_index (by rw [sKMono_zero, epsPoly_zero])]
  simp only [sK, epsPoly_sum, hsingle]
  rw [sum_kIdx]
  have hmono : ∀ (s : KIdx) (p : Z3Poly),
      (p.sum fun m c => epsPoly (sKMono m c s t)) =
        match s, t with
        | .e0, .e1 => momPoly 0 p
        | .e0, .e2 => momPoly 1 p
        | .e0, .e3 => momPoly 2 p
        | .e2, .e12 => momPoly 0 p
        | .e3, .e13 => momPoly 0 p
        | .e3, .e23 => momPoly 1 p
        | .e23, .e123 => momPoly 0 p
        | _, _ => 0 := by
    intro s p
    cases s <;> cases t <;>
      simp [sKMono, momPoly, epsPoly_zero, epsPoly_smul, epsPoly_z3Mul, epsPoly_foxQ, z3Mono,
        epsPoly_single]
  simp_rw [hmono]
  cases t <;> simp

lemma mapAPoly_stdVec_sub_one (A : Matrix (Fin 3) (Fin 3) ℤ) (j : Fin 3) :
    mapAPoly A (z3Mono (stdVec j) - z3One) = z3Mono (A.mulVec (stdVec j)) - z3One := by
  simp [mapAPoly_sub, z3Mono, z3One, mapAPoly_single]

lemma mapAPoly_one_sub_stdVec (A : Matrix (Fin 3) (Fin 3) ℤ) (j : Fin 3) :
    mapAPoly A (z3One - z3Mono (stdVec j)) = z3One - z3Mono (A.mulVec (stdVec j)) := by
  simp [mapAPoly_sub, z3Mono, z3One, mapAPoly_single]

lemma momPoly_mul_one_sub (i : Fin 3) (v : Fin 3 → ℤ) (q : Z3Poly) :
    momPoly i (z3Mul (z3One - z3Mono v) q) = -(v i * epsPoly q) := by
  rw [← neg_sub, neg_z3Mul, momPoly_neg, momPoly_mul_sub_one]

lemma mulVec_stdVec (A : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) :
    A.mulVec (stdVec j) i = A i j := by
  simp [Matrix.mulVec, dotProduct, stdVec, Pi.single_apply]

lemma eps_koszulLift (A : Matrix (Fin 3) (Fin 3) ℤ) (s t : KIdx) :
    epsPoly (koszulLift A s t) = extMatEntry A t s := by
  have he0 : ∀ t, epsPoly (koszulLift A .e0 t) = extMatEntry A t .e0 := by
    intro t; cases t <;> simp [koszulLift, koszulLift2, koszulLift1, z3One, epsPoly_single,
      epsPoly_zero, extMatEntry]
  have h1 : ∀ s : KIdx, s.deg = 1 → ∀ t, epsPoly (koszulLift A s t) = extMatEntry A t s := by
    intro s hs t
    have hne : s ≠ .e0 := by intro h; subst h; simp [KIdx.deg] at hs
    rw [koszulLift_eq_sK A s hne, epsPoly_sK_eq]
    cases s <;> simp [KIdx.deg] at hs
    all_goals
      cases t <;>
        simp [evalSemiK, sum_kIdx, dKBasis, mapAPoly_zero, zero_z3Mul,
          mapAPoly_stdVec_sub_one, momPoly_mul_sub_one, he0, mulVec_stdVec, extMatEntry]
  have h2 : ∀ s : KIdx, s.deg = 2 → ∀ t, epsPoly (koszulLift A s t) = extMatEntry A t s := by
    intro s hs t
    have hne : s ≠ .e0 := by intro h; subst h; simp [KIdx.deg] at hs
    rw [koszulLift_eq_sK A s hne, epsPoly_sK_eq]
    cases s <;> simp [KIdx.deg] at hs
    all_goals
      cases t <;>
        simp [evalSemiK, sum_kIdx, dKBasis, mapAPoly_zero, mapAPoly_one_sub_stdVec,
          zero_z3Mul, momPoly_add, mapAPoly_stdVec_sub_one, momPoly_mul_sub_one,
          momPoly_mul_one_sub, h1 .e1 rfl, h1 .e2 rfl, h1 .e3 rfl, mulVec_stdVec, extMatEntry] <;>
        ring
  cases s
  · exact he0 t
  case e1 | e2 | e3 => exact h1 _ rfl t
  case e12 | e13 | e23 => exact h2 _ rfl t
  case e123 =>
    rw [koszulLift_eq_sK A .e123 (by decide), epsPoly_sK_eq]
    cases t
    case e123 =>
      simp [evalSemiK, sum_kIdx, dKBasis, mapAPoly_zero, mapAPoly_one_sub_stdVec,
        zero_z3Mul, momPoly_add, mapAPoly_stdVec_sub_one, momPoly_mul_sub_one,
        momPoly_mul_one_sub, h2 .e12 rfl, h2 .e13 rfl, h2 .e23 rfl, mulVec_stdVec, extMatEntry]
      ring
    all_goals
      simp [evalSemiK, sum_kIdx, dKBasis, mapAPoly_zero, mapAPoly_one_sub_stdVec,
        zero_z3Mul, momPoly_add, mapAPoly_stdVec_sub_one, momPoly_mul_sub_one,
        momPoly_mul_one_sub, h2 .e12 rfl, h2 .e13 rfl, h2 .e23 rfl, mulVec_stdVec, extMatEntry]

lemma shuffleCoeff_deg (s s₁ s₂ : KIdx) (h : shuffleCoeff s s₁ s₂ ≠ 0) :
    s₁.deg + s₂.deg = s.deg := by
  cases s <;> cases s₁ <;> cases s₂ <;> simp [shuffleCoeff, KIdx.deg] at h ⊢

lemma extMatEntry_deg (A : Matrix (Fin 3) (Fin 3) ℤ) (r c : KIdx) (h : extMatEntry A r c ≠ 0) :
    r.deg = c.deg := by
  cases r <;> cases c <;> simp [extMatEntry, KIdx.deg] at h ⊢

lemma extMatEntry_shuffle (A : Matrix (Fin 3) (Fin 3) ℤ) (s t₁ t₂ : KIdx) :
    ∑ r : KIdx, extMatEntry A r s * shuffleCoeff r t₁ t₂ =
      ∑ s₁ : KIdx, ∑ s₂ : KIdx,
        shuffleCoeff s s₁ s₂ * extMatEntry A t₁ s₁ * extMatEntry A t₂ s₂ := by
  by_cases hdeg : t₁.deg + t₂.deg = s.deg
  · simp only [sum_kIdx]
    cases s <;> cases t₁ <;> cases t₂ <;> simp [KIdx.deg] at hdeg <;>
      simp only [extMatEntry, shuffleCoeff, zero_mul, mul_zero, one_mul, mul_one,
        add_zero, zero_add] <;> ring
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro s₁ _
      refine Finset.sum_eq_zero fun s₂ _ => ?_
      by_cases hs : shuffleCoeff s s₁ s₂ = 0
      · simp [hs]
      · by_cases h1 : extMatEntry A t₁ s₁ = 0
        · simp [h1]
        · by_cases h2 : extMatEntry A t₂ s₂ = 0
          · simp [h2]
          · exfalso
            have hd := shuffleCoeff_deg s s₁ s₂ hs
            have hd1 := extMatEntry_deg A t₁ s₁ h1
            have hd2 := extMatEntry_deg A t₂ s₂ h2
            omega
    · intro r _
      by_cases h1 : extMatEntry A r s = 0
      · simp [h1]
      · by_cases h2 : shuffleCoeff r t₁ t₂ = 0
        · simp [h2]
        · exfalso
          have hd1 := extMatEntry_deg A r s h1
          have hd2 := shuffleCoeff_deg r t₁ t₂ h2
          omega

lemma extDiff_eq_zero_iff (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R]
    (k : ℕ) (α : KIdxDeg k → R) :
    extDiff A R k α = 0 ↔
      ∀ c : KIdxDeg k, ∑ r : KIdxDeg k, ((extMatEntry A.val r.1 c.1 : ℤ) : R) * α r = α c := by
  constructor
  · intro h c
    have hc := congrFun h c
    simp only [extDiff, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hc
    exact sub_eq_zero.mp hc
  · intro h
    funext c
    simp only [extDiff, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact sub_eq_zero.mpr (h c)

lemma sum_kIdxDeg_eq_sum_kIdx {R : Type} [CommRing R] (k : ℕ) (f : KIdx → R)
    (hf : ∀ s : KIdx, s.deg ≠ k → f s = 0) :
    ∑ s : KIdxDeg k, f s.1 = ∑ s : KIdx, f s := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun s : KIdx => s.deg = k))
    (fun s => by simp)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rfl
  · exact (hf s h).symm

lemma extDiff_extWedge_zero (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R]
    (p q : ℕ) (α : KIdxDeg p → R) (β : KIdxDeg q → R)
    (hα : extDiff A R p α = 0) (hβ : extDiff A R q β = 0) :
    extDiff A R (p + q) (extWedge R α β) = 0 := by
  rw [extDiff_eq_zero_iff] at hα hβ ⊢
  intro c
  simp only [extWedge, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : (∑ i : KIdxDeg p, ∑ r : KIdxDeg (p + q), ∑ j : KIdxDeg q,
      ((extMatEntry A.val r.1 c.1 : ℤ) : R) *
        (((shuffleCoeff r.1 i.1 j.1 : ℤ) : R) * α i * β j)) =
      ∑ i : KIdxDeg p, ∑ j : KIdxDeg q,
        (∑ r : KIdx, ((extMatEntry A.val r c.1 : ℤ) : R) * ((shuffleCoeff r i.1 j.1 : ℤ) : R)) *
          α i * β j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    rw [← sum_kIdxDeg_eq_sum_kIdx (p + q)
      (fun r => ((extMatEntry A.val r c.1 : ℤ) : R) * ((shuffleCoeff r i.1 j.1 : ℤ) : R) *
        α i * β j)
      (fun r hr => by
        have : extMatEntry A.val r c.1 = 0 := by
          by_contra h; exact hr (by rw [extMatEntry_deg _ r c.1 h, c.2])
        simp [this])]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h1]
  have hshuf : ∀ (i : KIdxDeg p) (j : KIdxDeg q),
      (∑ r : KIdx, ((extMatEntry A.val r c.1 : ℤ) : R) * ((shuffleCoeff r i.1 j.1 : ℤ) : R)) =
        ∑ s₁ : KIdxDeg p, ∑ s₂ : KIdxDeg q,
          ((shuffleCoeff c.1 s₁.1 s₂.1 : ℤ) : R) *
            ((extMatEntry A.val i.1 s₁.1 : ℤ) : R) * ((extMatEntry A.val j.1 s₂.1 : ℤ) : R) := by
    intro i j
    have hZ := congrArg (fun z : ℤ => (z : R)) (extMatEntry_shuffle A.val c.1 i.1 j.1)
    push_cast at hZ
    rw [hZ]
    rw [← sum_kIdxDeg_eq_sum_kIdx p _ (fun s₁ hs₁ => by
      refine Finset.sum_eq_zero fun s₂ _ => ?_
      have : extMatEntry A.val i.1 s₁ = 0 := by
        by_contra h; exact hs₁ (by rw [← extMatEntry_deg _ i.1 s₁ h, i.2])
      simp [this])]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [← sum_kIdxDeg_eq_sum_kIdx q _ (fun s₂ hs₂ => by
      have : extMatEntry A.val j.1 s₂ = 0 := by
        by_contra h; exact hs₂ (by rw [← extMatEntry_deg _ j.1 s₂ h, j.2])
      simp [this])]
  simp_rw [hshuf, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : (∑ j : KIdxDeg q, ∑ i : KIdxDeg p, ∑ s₁ : KIdxDeg p, ∑ s₂ : KIdxDeg q,
      ((shuffleCoeff c.1 s₁.1 s₂.1 : ℤ) : R) * ((extMatEntry A.val i.1 s₁.1 : ℤ) : R) *
        ((extMatEntry A.val j.1 s₂.1 : ℤ) : R) * α i * β j) =
      ∑ s₁ : KIdxDeg p, ∑ s₂ : KIdxDeg q, ((shuffleCoeff c.1 s₁.1 s₂.1 : ℤ) : R) *
        (∑ i : KIdxDeg p, ((extMatEntry A.val i.1 s₁.1 : ℤ) : R) * α i) *
        (∑ j : KIdxDeg q, ((extMatEntry A.val j.1 s₂.1 : ℤ) : R) * β j) := by
    calc _ = ∑ s₁ : KIdxDeg p, ∑ j : KIdxDeg q, ∑ i : KIdxDeg p, ∑ s₂ : KIdxDeg q,
          ((shuffleCoeff c.1 s₁.1 s₂.1 : ℤ) : R) * ((extMatEntry A.val i.1 s₁.1 : ℤ) : R) *
            ((extMatEntry A.val j.1 s₂.1 : ℤ) : R) * α i * β j := by
          calc _ = ∑ j : KIdxDeg q, ∑ s₁ : KIdxDeg p, ∑ i : KIdxDeg p, ∑ s₂ : KIdxDeg q,
                ((shuffleCoeff c.1 s₁.1 s₂.1 : ℤ) : R) * ((extMatEntry A.val i.1 s₁.1 : ℤ) : R) *
                  ((extMatEntry A.val j.1 s₂.1 : ℤ) : R) * α i * β j :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
        _ = ∑ s₁ : KIdxDeg p, ∑ s₂ : KIdxDeg q, ∑ j : KIdxDeg q, ∑ i : KIdxDeg p,
          ((shuffleCoeff c.1 s₁.1 s₂.1 : ℤ) : R) * ((extMatEntry A.val i.1 s₁.1 : ℤ) : R) *
            ((extMatEntry A.val j.1 s₂.1 : ℤ) : R) * α i * β j := by
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          calc _ = ∑ j : KIdxDeg q, ∑ s₂ : KIdxDeg q, ∑ i : KIdxDeg p,
                ((shuffleCoeff c.1 s₁.1 s₂.1 : ℤ) : R) * ((extMatEntry A.val i.1 s₁.1 : ℤ) : R) *
                  ((extMatEntry A.val j.1 s₂.1 : ℤ) : R) * α i * β j :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
  rw [hα s₁, hβ s₂]

/-! ### Tensor Koszul Complex `KKChain`: `dKK`, `sKK`, `deltaK`, `evalLiftTensor`, `koszulHom` -/

abbrev Z3Poly2 : Type := (Fin 3 → ℤ) × (Fin 3 → ℤ) →₀ ℤ

def z3Tensor (p q : Z3Poly) : Z3Poly2 :=
  p.sum fun m₁ c₁ => q.sum fun m₂ c₂ => Finsupp.single (m₁, m₂) (c₁ * c₂)

def kkTensor (u v : KChain) : KKChain :=
  fun ⟨t₁, t₂⟩ => z3Tensor (u t₁) (v t₂)

def kSign (u : KChain) : KChain :=
  fun s => ((-1 : ℤ) ^ s.deg) • u s

def kAug (u : KChain) : KChain :=
  kSingle .e0 (Finsupp.single 0 (epsPoly (u .e0)))

def dKK (w : KKChain) : KKChain :=
  fun ⟨t₁, t₂⟩ =>
    (∑ s₁ : KIdx, (w (s₁, t₂)).sum fun ⟨m₁, m₂⟩ c =>
      (dKBasis s₁ t₁).sum fun dm dc => Finsupp.single (m₁ + dm, m₂) (c * dc)) +
    (∑ s₂ : KIdx, (w (t₁, s₂)).sum fun ⟨m₁, m₂⟩ c =>
      (dKBasis s₂ t₂).sum fun dm dc =>
        Finsupp.single (m₁, m₂ + dm) (((-1 : ℤ) ^ t₁.deg) * c * dc))

def eps2 (p : Z3Poly2) : ℤ := p.sum fun _ c => c

lemma z3Tensor_zero_left (q : Z3Poly) : z3Tensor 0 q = 0 := by simp [z3Tensor]
lemma z3Tensor_zero_right (p : Z3Poly) : z3Tensor p 0 = 0 := by simp [z3Tensor]
lemma z3Tensor_single (m₁ m₂ : Fin 3 → ℤ) (c₁ c₂ : ℤ) :
    z3Tensor (Finsupp.single m₁ c₁) (Finsupp.single m₂ c₂) =
      Finsupp.single (m₁, m₂) (c₁ * c₂) := by
  simp [z3Tensor, Finsupp.sum_single_index]
lemma z3Tensor_add_left (p₁ p₂ q : Z3Poly) :
    z3Tensor (p₁ + p₂) q = z3Tensor p₁ q + z3Tensor p₂ q := by
  simp only [z3Tensor]
  rw [Finsupp.sum_add_index' (fun _ => by simp)]
  intro m₁ c₁ c₂
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m₂ _ => by simp [add_mul, Finsupp.single_add]
lemma z3Tensor_add_right (p q₁ q₂ : Z3Poly) :
    z3Tensor p (q₁ + q₂) = z3Tensor p q₁ + z3Tensor p q₂ := by
  simp only [z3Tensor]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m₁ _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ _ _ => by simp [mul_add, Finsupp.single_add])]
lemma z3Tensor_smul_left (c : ℤ) (p q : Z3Poly) : z3Tensor (c • p) q = c • z3Tensor p q := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [smul_zero, z3Tensor_zero_left]
  | add p₁ p₂ h₁ h₂ => simp only [smul_add, z3Tensor_add_left, h₁, h₂]
  | single m₁ c₁ =>
    induction q using Finsupp.induction_linear with
    | zero => simp only [z3Tensor_zero_right, smul_zero]
    | add q₁ q₂ h₁ h₂ => simp only [z3Tensor_add_right, smul_add, h₁, h₂]
    | single m₂ c₂ =>
      simp only [Finsupp.smul_single, smul_eq_mul, z3Tensor_single]
      congr 1; ring
lemma z3Tensor_smul_right (c : ℤ) (p q : Z3Poly) : z3Tensor p (c • q) = c • z3Tensor p q := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [z3Tensor_zero_left, smul_zero]
  | add p₁ p₂ h₁ h₂ => simp only [z3Tensor_add_left, smul_add, h₁, h₂]
  | single m₁ c₁ =>
    induction q using Finsupp.induction_linear with
    | zero => simp only [smul_zero, z3Tensor_zero_right]
    | add q₁ q₂ h₁ h₂ => simp only [smul_add, z3Tensor_add_right, h₁, h₂]
    | single m₂ c₂ =>
      simp only [Finsupp.smul_single, smul_eq_mul, z3Tensor_single]
      congr 1; ring
lemma z3Tensor_sub_left (p₁ p₂ q : Z3Poly) :
    z3Tensor (p₁ - p₂) q = z3Tensor p₁ q - z3Tensor p₂ q := by
  have h := z3Tensor_add_left (p₁ - p₂) p₂ q; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm
lemma z3Tensor_sub_right (p q₁ q₂ : Z3Poly) :
    z3Tensor p (q₁ - q₂) = z3Tensor p q₁ - z3Tensor p q₂ := by
  have h := z3Tensor_add_right p (q₁ - q₂) q₂; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma kkTensor_zero_left (v : KChain) : kkTensor 0 v = 0 := by
  funext ⟨_, _⟩; simp [kkTensor, z3Tensor_zero_left]
lemma kkTensor_zero_right (u : KChain) : kkTensor u 0 = 0 := by
  funext ⟨_, _⟩; simp [kkTensor, z3Tensor_zero_right]
lemma kkTensor_add_left (u₁ u₂ v : KChain) :
    kkTensor (u₁ + u₂) v = kkTensor u₁ v + kkTensor u₂ v := by
  funext ⟨_, _⟩; simp [kkTensor, z3Tensor_add_left]
lemma kkTensor_add_right (u v₁ v₂ : KChain) :
    kkTensor u (v₁ + v₂) = kkTensor u v₁ + kkTensor u v₂ := by
  funext ⟨_, _⟩; simp [kkTensor, z3Tensor_add_right]
lemma kkTensor_sub_left (u₁ u₂ v : KChain) :
    kkTensor (u₁ - u₂) v = kkTensor u₁ v - kkTensor u₂ v := by
  funext ⟨_, _⟩; simp [kkTensor, z3Tensor_sub_left]
lemma kkTensor_sub_right (u v₁ v₂ : KChain) :
    kkTensor u (v₁ - v₂) = kkTensor u v₁ - kkTensor u v₂ := by
  funext ⟨_, _⟩; simp [kkTensor, z3Tensor_sub_right]

lemma kkChain_induction (P : KKChain → Prop)
    (h0 : P 0) (hadd : ∀ w₁ w₂, P w₁ → P w₂ → P (w₁ + w₂))
    (hbasis : ∀ (s₁ s₂ : KIdx) (m₁ m₂ : Fin 3 → ℤ) (c : ℤ),
      P (kkTensor (kSingle s₁ (Finsupp.single m₁ c)) (kSingle s₂ (z3Mono m₂)))) :
    ∀ w : KKChain, P w := by
  intro w
  have hsum : w = ∑ p : KIdx × KIdx,
      (fun q => if q = p then w p else 0) := by
    funext q; simp
  rw [hsum]
  have hfin : ∀ (S : Finset (KIdx × KIdx)),
      P (∑ p ∈ S, fun q => if q = p then w p else 0) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simpa using h0
    | insert p S hp ih =>
      rw [Finset.sum_insert hp]
      refine hadd _ _ ?_ ih
      cases p with | mk s₁ s₂ =>
      have hp_ind : ∀ q : Z3Poly2, P (fun x => if x = (s₁, s₂) then q else 0) := by
        intro q
        induction q using Finsupp.induction_linear with
        | zero =>
          have : (fun x : KIdx × KIdx => if x = (s₁, s₂) then (0 : Z3Poly2) else 0) = 0 := by
            funext x; simp
          rw [this]; exact h0
        | add q₁ q₂ h₁ h₂ =>
          have : (fun x : KIdx × KIdx => if x = (s₁, s₂) then q₁ + q₂ else 0) =
              (fun x => if x = (s₁, s₂) then q₁ else 0) +
              (fun x => if x = (s₁, s₂) then q₂ else 0) := by
            funext x; simp; split_ifs <;> simp
          rw [this]; exact hadd _ _ h₁ h₂
        | single mm c =>
          cases mm with | mk m₁ m₂ =>
          have heq :
              (fun x : KIdx × KIdx => if x = (s₁, s₂) then Finsupp.single (m₁, m₂) c else 0) =
              kkTensor (kSingle s₁ (Finsupp.single m₁ c)) (kSingle s₂ (z3Mono m₂)) := by
            funext ⟨t₁, t₂⟩
            simp only [kkTensor, kSingle, z3Mono, Prod.mk.injEq]
            by_cases h1 : t₁ = s₁ <;> by_cases h2 : t₂ = s₂ <;>
              simp [h1, h2, z3Tensor_single, z3Tensor_zero_left, z3Tensor_zero_right]
          rw [heq]; exact hbasis s₁ s₂ m₁ m₂ c
      exact hp_ind (w (s₁, s₂))
  exact hfin Finset.univ

lemma dKK_zero : dKK 0 = 0 := by funext ⟨_, _⟩; simp [dKK]
lemma dKK_add (w₁ w₂ : KKChain) : dKK (w₁ + w₂) = dKK w₁ + dKK w₂ := by
  funext ⟨t₁, t₂⟩
  simp only [dKK, Pi.add_apply]
  have h1 : ∀ s₁ : KIdx,
      ((w₁ (s₁, t₂) + w₂ (s₁, t₂)).sum fun ⟨m₁, m₂⟩ c =>
        (dKBasis s₁ t₁).sum fun dm dc => Finsupp.single (m₁ + dm, m₂) (c * dc)) =
      ((w₁ (s₁, t₂)).sum fun ⟨m₁, m₂⟩ c =>
        (dKBasis s₁ t₁).sum fun dm dc => Finsupp.single (m₁ + dm, m₂) (c * dc)) +
      ((w₂ (s₁, t₂)).sum fun ⟨m₁, m₂⟩ c =>
        (dKBasis s₁ t₁).sum fun dm dc => Finsupp.single (m₁ + dm, m₂) (c * dc)) := by
    intro s₁
    rw [Finsupp.sum_add_index' (fun _ => by simp)]
    rintro ⟨m₁, m₂⟩ c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun dm _ => by simp [add_mul, Finsupp.single_add]
  have h2 : ∀ s₂ : KIdx,
      ((w₁ (t₁, s₂) + w₂ (t₁, s₂)).sum fun ⟨m₁, m₂⟩ c =>
        (dKBasis s₂ t₂).sum fun dm dc =>
          Finsupp.single (m₁, m₂ + dm) (((-1 : ℤ) ^ t₁.deg) * c * dc)) =
      ((w₁ (t₁, s₂)).sum fun ⟨m₁, m₂⟩ c =>
        (dKBasis s₂ t₂).sum fun dm dc =>
          Finsupp.single (m₁, m₂ + dm) (((-1 : ℤ) ^ t₁.deg) * c * dc)) +
      ((w₂ (t₁, s₂)).sum fun ⟨m₁, m₂⟩ c =>
        (dKBasis s₂ t₂).sum fun dm dc =>
          Finsupp.single (m₁, m₂ + dm) (((-1 : ℤ) ^ t₁.deg) * c * dc)) := by
    intro s₂
    rw [Finsupp.sum_add_index' (fun _ => by simp)]
    rintro ⟨m₁, m₂⟩ c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun dm _ => by
      have : (-1 : ℤ) ^ t₁.deg * (c₁ + c₂) * dKBasis s₂ t₂ dm =
          (-1 : ℤ) ^ t₁.deg * c₁ * dKBasis s₂ t₂ dm +
          (-1 : ℤ) ^ t₁.deg * c₂ * dKBasis s₂ t₂ dm := by ring
      rw [this, Finsupp.single_add]
  simp_rw [h1, h2, Finset.sum_add_distrib]
  abel

lemma dKK_sub (w₁ w₂ : KKChain) : dKK (w₁ - w₂) = dKK w₁ - dKK w₂ := by
  have h := dKK_add (w₁ - w₂) w₂; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma sKK_zero : sKK 0 = 0 := by funext ⟨_, _⟩; simp [sKK]
lemma sKK_add (w₁ w₂ : KKChain) : sKK (w₁ + w₂) = sKK w₁ + sKK w₂ := by
  funext ⟨t₁, t₂⟩
  simp only [sKK, Pi.add_apply]
  have h1 : ∀ s₁ : KIdx,
      ((w₁ (s₁, t₂) + w₂ (s₁, t₂)).sum fun ⟨m₁, m₂⟩ c =>
        (sKMono m₁ c s₁ t₁).sum fun nm₁ nc => Finsupp.single (nm₁, m₂) nc) =
      ((w₁ (s₁, t₂)).sum fun ⟨m₁, m₂⟩ c =>
        (sKMono m₁ c s₁ t₁).sum fun nm₁ nc => Finsupp.single (nm₁, m₂) nc) +
      ((w₂ (s₁, t₂)).sum fun ⟨m₁, m₂⟩ c =>
        (sKMono m₁ c s₁ t₁).sum fun nm₁ nc => Finsupp.single (nm₁, m₂) nc) := by
    intro s₁
    rw [Finsupp.sum_add_index' (fun ⟨m₁, _⟩ => by
      dsimp only; rw [sKMono_zero, Finsupp.sum_zero_index])]
    rintro ⟨m₁, m₂⟩ c₁ c₂
    dsimp only
    rw [sKMono_add, Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ _ _ => by simp [Finsupp.single_add])]
  have h2 : ∀ s₂ : KIdx,
      ((w₁ (.e0, s₂) + w₂ (.e0, s₂)).sum fun ⟨_, m₂⟩ c =>
        (sKMono m₂ c s₂ t₂).sum fun nm₂ nc => Finsupp.single ((0 : Fin 3 → ℤ), nm₂) nc) =
      ((w₁ (.e0, s₂)).sum fun ⟨_, m₂⟩ c =>
        (sKMono m₂ c s₂ t₂).sum fun nm₂ nc => Finsupp.single ((0 : Fin 3 → ℤ), nm₂) nc) +
      ((w₂ (.e0, s₂)).sum fun ⟨_, m₂⟩ c =>
        (sKMono m₂ c s₂ t₂).sum fun nm₂ nc => Finsupp.single ((0 : Fin 3 → ℤ), nm₂) nc) := by
    intro s₂
    rw [Finsupp.sum_add_index' (fun ⟨_, m₂⟩ => by
      dsimp only; rw [sKMono_zero, Finsupp.sum_zero_index])]
    rintro ⟨m₁, m₂⟩ c₁ c₂
    dsimp only
    rw [sKMono_add, Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ _ _ => by simp [Finsupp.single_add])]
  simp_rw [h1, h2, Finset.sum_add_distrib]
  split_ifs <;> abel

lemma dKK_kkTensor (u v : KChain) :
    dKK (kkTensor u v) = kkTensor (dK u) v + kkTensor (kSign u) (dK v) := by
  have hsingle : ∀ (s₁ s₂ : KIdx) (m₁ m₂ : Fin 3 → ℤ) (c₁ c₂ : ℤ),
      dKK (kkTensor (kSingle s₁ (Finsupp.single m₁ c₁)) (kSingle s₂ (Finsupp.single m₂ c₂))) =
        kkTensor (dK (kSingle s₁ (Finsupp.single m₁ c₁))) (kSingle s₂ (Finsupp.single m₂ c₂)) +
        kkTensor (kSign (kSingle s₁ (Finsupp.single m₁ c₁)))
          (dK (kSingle s₂ (Finsupp.single m₂ c₂))) := by
    intro s₁ s₂ m₁ m₂ c₁ c₂
    funext ⟨t₁, t₂⟩
    simp only [dKK, kkTensor, kSign, Pi.add_apply, dK_kSingle]
    have hL1 : (∑ r₁ : KIdx,
        (z3Tensor (kSingle s₁ (Finsupp.single m₁ c₁) r₁)
          (kSingle s₂ (Finsupp.single m₂ c₂) t₂)).sum fun ⟨a, b⟩ c =>
        (dKBasis r₁ t₁).sum fun dm dc => Finsupp.single (a + dm, b) (c * dc)) =
        z3Tensor (z3Mul (Finsupp.single m₁ c₁) (dKBasis s₁ t₁))
          (kSingle s₂ (Finsupp.single m₂ c₂) t₂) := by
      rw [Finset.sum_eq_single s₁]
      · simp only [kSingle, ite_true]
        split_ifs with ht2
        · rw [z3Tensor_single, Finsupp.sum_single_index (by simp)]
          simp only [z3Mul, z3Tensor]
          rw [Finsupp.sum_single_index (by simp)]
          have haux : ∀ p : Z3Poly,
              (p.sum fun dm dc => Finsupp.single (m₁ + dm, m₂) (c₁ * c₂ * dc)) =
              (p.sum fun dm dc => Finsupp.single (m₁ + dm) (c₁ * dc)).sum fun a ca =>
                Finsupp.single (a, m₂) (ca * c₂) := by
            intro p
            induction p using Finsupp.induction_linear with
            | zero => simp
            | add p₁ p₂ h₁ h₂ =>
              rw [Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [mul_add, Finsupp.single_add])]
              rw [Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [mul_add, Finsupp.single_add])]
              rw [Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [add_mul, Finsupp.single_add])]
              rw [h₁, h₂]
            | single dm dc =>
              rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp)]
              congr 1; ring
          rw [haux]
          refine Finsupp.sum_congr fun a _ => ?_
          rw [Finsupp.sum_single_index (by simp)]
        · simp [z3Tensor_zero_right]
      · intro r₁ _ hr1; simp [kSingle, hr1, z3Tensor_zero_left]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hL2 : (∑ r₂ : KIdx,
        (z3Tensor (kSingle s₁ (Finsupp.single m₁ c₁) t₁)
          (kSingle s₂ (Finsupp.single m₂ c₂) r₂)).sum fun ⟨a, b⟩ c =>
        (dKBasis r₂ t₂).sum fun dm dc =>
          Finsupp.single (a, b + dm) (((-1 : ℤ) ^ t₁.deg) * c * dc)) =
        z3Tensor (((-1 : ℤ) ^ t₁.deg) • kSingle s₁ (Finsupp.single m₁ c₁) t₁)
          (z3Mul (Finsupp.single m₂ c₂) (dKBasis s₂ t₂)) := by
      rw [Finset.sum_eq_single s₂]
      · simp only [kSingle, ite_true]
        split_ifs with ht1
        · rw [z3Tensor_single, Finsupp.sum_single_index (by simp)]
          simp only [Finsupp.smul_single, smul_eq_mul, z3Mul, z3Tensor]
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
          have haux : ∀ p : Z3Poly,
              (p.sum fun dm dc =>
                Finsupp.single (m₁, m₂ + dm) (((-1 : ℤ) ^ t₁.deg) * (c₁ * c₂) * dc)) =
              (p.sum fun dm dc => Finsupp.single (m₂ + dm) (c₂ * dc)).sum fun b cb =>
                Finsupp.single (m₁, b) (((-1 : ℤ) ^ t₁.deg * c₁) * cb) := by
            intro p
            induction p using Finsupp.induction_linear with
            | zero => simp
            | add p₁ p₂ h₁ h₂ =>
              rw [Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [mul_add, Finsupp.single_add])]
              rw [Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [mul_add, Finsupp.single_add])]
              rw [Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [mul_add, Finsupp.single_add])]
              rw [h₁, h₂]
            | single dm dc =>
              rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp)]
              congr 1; ring
          rw [haux]
        · simp [z3Tensor_zero_left]
      · intro r₂ _ hr2; simp [kSingle, hr2, z3Tensor_zero_right]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL1, hL2]
  have hlin_u : ∀ (u' : KChain) (s₂ : KIdx) (m₂ : Fin 3 → ℤ) (c₂ : ℤ),
      dKK (kkTensor u' (kSingle s₂ (Finsupp.single m₂ c₂))) =
        kkTensor (dK u') (kSingle s₂ (Finsupp.single m₂ c₂)) +
        kkTensor (kSign u') (dK (kSingle s₂ (Finsupp.single m₂ c₂))) := by
    intro u' s₂ m₂ c₂
    rw [kChain_eq_sum u']
    have hfin : ∀ (S : Finset KIdx),
        dKK (kkTensor (∑ s ∈ S, kSingle s (u' s)) (kSingle s₂ (Finsupp.single m₂ c₂))) =
          kkTensor (dK (∑ s ∈ S, kSingle s (u' s))) (kSingle s₂ (Finsupp.single m₂ c₂)) +
          kkTensor (kSign (∑ s ∈ S, kSingle s (u' s)))
            (dK (kSingle s₂ (Finsupp.single m₂ c₂))) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty =>
        have hk : kSign 0 = 0 := by funext s; simp [kSign]
        simp [kkTensor_zero_left, dKK_zero, dK_zero, hk]
      | insert s₁ S hs ih =>
        have hks : kSign (kSingle s₁ (u' s₁) + ∑ s ∈ S, kSingle s (u' s)) =
            kSign (kSingle s₁ (u' s₁)) + kSign (∑ s ∈ S, kSingle s (u' s)) := by
          funext s; simp [kSign, smul_add]
        rw [Finset.sum_insert hs, kkTensor_add_left, dKK_add, dK_add, hks,
          kkTensor_add_left, kkTensor_add_left, ih]
        suffices hs1 : dKK (kkTensor (kSingle s₁ (u' s₁)) (kSingle s₂ (Finsupp.single m₂ c₂))) =
            kkTensor (dK (kSingle s₁ (u' s₁))) (kSingle s₂ (Finsupp.single m₂ c₂)) +
            kkTensor (kSign (kSingle s₁ (u' s₁))) (dK (kSingle s₂ (Finsupp.single m₂ c₂))) by
          rw [hs1]; abel
        induction u' s₁ using Finsupp.induction_linear with
        | zero =>
          have h0 : kSingle s₁ 0 = 0 := by funext t; simp [kSingle]
          have hk : kSign 0 = 0 := by funext s; simp [kSign]
          rw [h0, kkTensor_zero_left, dKK_zero, dK_zero, hk, kkTensor_zero_left,
            kkTensor_zero_left, add_zero]
        | add p₁ p₂ hp₁ hp₂ =>
          have hka : kSingle s₁ (p₁ + p₂) = kSingle s₁ p₁ + kSingle s₁ p₂ := by
            funext t; simp [kSingle]; split_ifs <;> simp
          have hksa : kSign (kSingle s₁ p₁ + kSingle s₁ p₂) =
              kSign (kSingle s₁ p₁) + kSign (kSingle s₁ p₂) := by
            funext s; simp [kSign, smul_add]
          rw [hka, kkTensor_add_left, dKK_add, dK_add, hksa, kkTensor_add_left,
            kkTensor_add_left, hp₁, hp₂]; abel
        | single m₁ c₁ => exact hsingle s₁ s₂ m₁ m₂ c₁ c₂
    exact hfin Finset.univ
  rw [kChain_eq_sum v]
  have hfin : ∀ (S : Finset KIdx),
      dKK (kkTensor u (∑ s ∈ S, kSingle s (v s))) =
        kkTensor (dK u) (∑ s ∈ S, kSingle s (v s)) +
        kkTensor (kSign u) (dK (∑ s ∈ S, kSingle s (v s))) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp [kkTensor_zero_right, dKK_zero, dK_zero]
    | insert s₂ S hs ih =>
      rw [Finset.sum_insert hs, kkTensor_add_right, dKK_add, dK_add,
        kkTensor_add_right, kkTensor_add_right, ih]
      suffices hs2 : dKK (kkTensor u (kSingle s₂ (v s₂))) =
          kkTensor (dK u) (kSingle s₂ (v s₂)) +
          kkTensor (kSign u) (dK (kSingle s₂ (v s₂))) by
        rw [hs2]; abel
      induction v s₂ using Finsupp.induction_linear with
      | zero =>
        have h0 : kSingle s₂ 0 = 0 := by funext t; simp [kSingle]
        rw [h0, kkTensor_zero_right, dKK_zero, dK_zero, kkTensor_zero_right,
          kkTensor_zero_right, add_zero]
      | add p₁ p₂ hp₁ hp₂ =>
        have hka : kSingle s₂ (p₁ + p₂) = kSingle s₂ p₁ + kSingle s₂ p₂ := by
          funext t; simp [kSingle]; split_ifs <;> simp
        rw [hka, kkTensor_add_right, dKK_add, dK_add, kkTensor_add_right,
          kkTensor_add_right, hp₁, hp₂]; abel
      | single m₂ c₂ => exact hlin_u u s₂ m₂ c₂
  exact hfin Finset.univ

lemma sKK_kkTensor (u v : KChain) :
    sKK (kkTensor u v) = kkTensor (sK u) v + kkTensor (kAug u) (sK v) := by
  have hsingle : ∀ (s₁ s₂ : KIdx) (m₁ m₂ : Fin 3 → ℤ) (c₁ c₂ : ℤ),
      sKK (kkTensor (kSingle s₁ (Finsupp.single m₁ c₁)) (kSingle s₂ (Finsupp.single m₂ c₂))) =
        kkTensor (sK (kSingle s₁ (Finsupp.single m₁ c₁))) (kSingle s₂ (Finsupp.single m₂ c₂)) +
        kkTensor (kAug (kSingle s₁ (Finsupp.single m₁ c₁)))
          (sK (kSingle s₂ (Finsupp.single m₂ c₂))) := by
    intro s₁ s₂ m₁ m₂ c₁ c₂
    funext ⟨t₁, t₂⟩
    simp only [sKK, kkTensor, kAug, Pi.add_apply, sK_kSingle_single]
    have hL1 : (∑ r₁ : KIdx,
        (z3Tensor (kSingle s₁ (Finsupp.single m₁ c₁) r₁)
          (kSingle s₂ (Finsupp.single m₂ c₂) t₂)).sum fun ⟨a, b⟩ c =>
        (sKMono a c r₁ t₁).sum fun nm₁ nc => Finsupp.single (nm₁, b) nc) =
        z3Tensor (sKMono m₁ c₁ s₁ t₁) (kSingle s₂ (Finsupp.single m₂ c₂) t₂) := by
      rw [Finset.sum_eq_single s₁]
      · simp only [kSingle, ite_true]
        split_ifs with ht2
        · rw [z3Tensor_single,
            Finsupp.sum_single_index (by dsimp only; rw [sKMono_zero, Finsupp.sum_zero_index])]
          have hsm : sKMono m₁ (c₁ * c₂) s₁ t₁ = c₂ • sKMono m₁ c₁ s₁ t₁ := by
            rw [mul_comm, sKMono_mul]
          rw [hsm, z3Tensor]
          have haux : ∀ p : Z3Poly,
              ((c₂ • p).sum fun nm₁ nc => Finsupp.single (nm₁, m₂) nc) =
              p.sum fun nm₁ nc => Finsupp.single (nm₁, m₂) (nc * c₂) := by
            intro p
            induction p using Finsupp.induction_linear with
            | zero => simp
            | add p₁ p₂ h₁ h₂ =>
              rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [add_mul, Finsupp.single_add]), h₁, h₂]
            | single nm₁ nc =>
              rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp), mul_comm]
          rw [haux]
          refine Finsupp.sum_congr fun nm₁ _ => ?_
          rw [Finsupp.sum_single_index (by simp)]
        · simp [z3Tensor_zero_right]
      · intro r₁ _ hr1; simp [kSingle, hr1, z3Tensor_zero_left]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hL2 : (if t₁ = .e0 then
        ∑ r₂ : KIdx,
          (z3Tensor (kSingle s₁ (Finsupp.single m₁ c₁) .e0)
            (kSingle s₂ (Finsupp.single m₂ c₂) r₂)).sum fun ⟨_, b⟩ c =>
          (sKMono b c r₂ t₂).sum fun nm₂ nc => Finsupp.single (0, nm₂) nc
        else 0) =
        z3Tensor
          (kSingle .e0 (Finsupp.single 0 (epsPoly (kSingle s₁ (Finsupp.single m₁ c₁) .e0))) t₁)
          (sKMono m₂ c₂ s₂ t₂) := by
      split_ifs with ht1
      · rw [Finset.sum_eq_single s₂]
        · simp only [kSingle, ht1, ite_true]
          split_ifs with hs1
          · rw [z3Tensor_single,
              Finsupp.sum_single_index (by dsimp only; rw [sKMono_zero, Finsupp.sum_zero_index]),
              epsPoly_single, sKMono_mul, z3Tensor, Finsupp.sum_single_index (by simp)]
            have haux : ∀ p : Z3Poly,
                ((c₁ • p).sum fun nm₂ nc => Finsupp.single ((0 : Fin 3 → ℤ), nm₂) nc) =
                p.sum fun nm₂ nc => Finsupp.single ((0 : Fin 3 → ℤ), nm₂) (c₁ * nc) := by
              intro p
              induction p using Finsupp.induction_linear with
              | zero => simp
              | add p₁ p₂ h₁ h₂ =>
                rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp [Finsupp.single_add]),
                  Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), h₁, h₂]
              | single nm₂ nc =>
                rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
                  Finsupp.sum_single_index (by simp)]
            exact haux _
          · simp [z3Tensor_zero_left, epsPoly_zero]
        · intro r₂ _ hr2; simp [kSingle, hr2, z3Tensor_zero_right]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [kSingle, ht1, z3Tensor_zero_left]
    rw [hL1, hL2]
  have hAug_add : ∀ u₁ u₂ : KChain, kAug (u₁ + u₂) = kAug u₁ + kAug u₂ := by
    intro u₁ u₂; funext t
    simp only [kAug, kSingle, Pi.add_apply, epsPoly_add, Finsupp.single_add]
    split_ifs <;> simp
  have hAug_zero : kAug 0 = 0 := by funext t; simp [kAug, kSingle, epsPoly_zero]
  have hlin_u : ∀ (u' : KChain) (s₂ : KIdx) (m₂ : Fin 3 → ℤ) (c₂ : ℤ),
      sKK (kkTensor u' (kSingle s₂ (Finsupp.single m₂ c₂))) =
        kkTensor (sK u') (kSingle s₂ (Finsupp.single m₂ c₂)) +
        kkTensor (kAug u') (sK (kSingle s₂ (Finsupp.single m₂ c₂))) := by
    intro u' s₂ m₂ c₂
    rw [kChain_eq_sum u']
    have hfin : ∀ (S : Finset KIdx),
        sKK (kkTensor (∑ s ∈ S, kSingle s (u' s)) (kSingle s₂ (Finsupp.single m₂ c₂))) =
          kkTensor (sK (∑ s ∈ S, kSingle s (u' s))) (kSingle s₂ (Finsupp.single m₂ c₂)) +
          kkTensor (kAug (∑ s ∈ S, kSingle s (u' s)))
            (sK (kSingle s₂ (Finsupp.single m₂ c₂))) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simp [kkTensor_zero_left, sKK_zero, sK_zero, hAug_zero]
      | insert s₁ S hs ih =>
        rw [Finset.sum_insert hs, kkTensor_add_left, sKK_add, sK_add, hAug_add,
          kkTensor_add_left, kkTensor_add_left, ih]
        suffices hs1 : sKK (kkTensor (kSingle s₁ (u' s₁)) (kSingle s₂ (Finsupp.single m₂ c₂))) =
            kkTensor (sK (kSingle s₁ (u' s₁))) (kSingle s₂ (Finsupp.single m₂ c₂)) +
            kkTensor (kAug (kSingle s₁ (u' s₁))) (sK (kSingle s₂ (Finsupp.single m₂ c₂))) by
          rw [hs1]; abel
        induction u' s₁ using Finsupp.induction_linear with
        | zero =>
          have h0 : kSingle s₁ 0 = 0 := by funext t; simp [kSingle]
          rw [h0, kkTensor_zero_left, sKK_zero, sK_zero, hAug_zero, kkTensor_zero_left,
            kkTensor_zero_left, add_zero]
        | add p₁ p₂ hp₁ hp₂ =>
          have hka : kSingle s₁ (p₁ + p₂) = kSingle s₁ p₁ + kSingle s₁ p₂ := by
            funext t; simp [kSingle]; split_ifs <;> simp
          rw [hka, kkTensor_add_left, sKK_add, sK_add, hAug_add, kkTensor_add_left,
            kkTensor_add_left, hp₁, hp₂]; abel
        | single m₁ c₁ => exact hsingle s₁ s₂ m₁ m₂ c₁ c₂
    exact hfin Finset.univ
  rw [kChain_eq_sum v]
  have hfin : ∀ (S : Finset KIdx),
      sKK (kkTensor u (∑ s ∈ S, kSingle s (v s))) =
        kkTensor (sK u) (∑ s ∈ S, kSingle s (v s)) +
        kkTensor (kAug u) (sK (∑ s ∈ S, kSingle s (v s))) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp [kkTensor_zero_right, sKK_zero, sK_zero]
    | insert s₂ S hs ih =>
      rw [Finset.sum_insert hs, kkTensor_add_right, sKK_add, sK_add,
        kkTensor_add_right, kkTensor_add_right, ih]
      suffices hs2 : sKK (kkTensor u (kSingle s₂ (v s₂))) =
          kkTensor (sK u) (kSingle s₂ (v s₂)) +
          kkTensor (kAug u) (sK (kSingle s₂ (v s₂))) by
        rw [hs2]; abel
      induction v s₂ using Finsupp.induction_linear with
      | zero =>
        have h0 : kSingle s₂ 0 = 0 := by funext t; simp [kSingle]
        rw [h0, kkTensor_zero_right, sKK_zero, sK_zero, kkTensor_zero_right,
          kkTensor_zero_right, add_zero]
      | add p₁ p₂ hp₁ hp₂ =>
        have hka : kSingle s₂ (p₁ + p₂) = kSingle s₂ p₁ + kSingle s₂ p₂ := by
          funext t; simp [kSingle]; split_ifs <;> simp
        rw [hka, kkTensor_add_right, sKK_add, sK_add, kkTensor_add_right,
          kkTensor_add_right, hp₁, hp₂]; abel
      | single m₂ c₂ => exact hlin_u u s₂ m₂ c₂
  exact hfin Finset.univ

lemma dK_kSign (u : KChain) : dK (kSign u) = -kSign (dK u) := by
  funext t
  simp only [dK, kSign, Pi.neg_apply, smul_z3Mul]
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hd : dKBasis s t = 0
  · simp [hd, z3Mul_zero]
  · have hdeg := dKBasis_deg s t hd
    rw [← hdeg, pow_succ, mul_neg, mul_one, neg_smul]

lemma sK_kSign (u : KChain) : sK (kSign u) = -kSign (sK u) := by
  funext t
  simp only [sK, kSign, Pi.neg_apply]
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have haux : ∀ (p : Z3Poly) (a : ℤ),
      ((a • p).sum fun m c => sKMono m c s t) = a • (p.sum fun m c => sKMono m c s t) := by
    intro p a
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p₁ p₂ h₁ h₂ =>
      rw [smul_add,
        Finsupp.sum_add_index' (fun m => sKMono_zero m s t) (fun m c₁ c₂ => sKMono_add m c₁ c₂ s t),
        Finsupp.sum_add_index' (fun m => sKMono_zero m s t) (fun m c₁ c₂ => sKMono_add m c₁ c₂ s t),
        smul_add, h₁, h₂]
    | single m c =>
      rw [Finsupp.smul_single, smul_eq_mul,
        Finsupp.sum_single_index (sKMono_zero m s t),
        Finsupp.sum_single_index (sKMono_zero m s t), sKMono_mul]
  rw [haux]
  by_cases hzero : (u s).sum (fun m c => sKMono m c s t) = 0
  · simp [hzero]
  · have hdeg : t.deg = s.deg + 1 := by
      by_contra hne
      apply hzero
      refine finsupp_sum_eq_zero _ _ fun m c => ?_
      by_contra hm
      exact hne (sKMono_deg m c s t hm)
    rw [hdeg, pow_succ, mul_neg, mul_one, neg_smul, neg_neg]

lemma kAug_dK (u : KChain) : kAug (dK u) = 0 := by
  funext t; simp [kAug, kSingle, epsPoly_dK_e0]

lemma dK_kAug (u : KChain) : dK (kAug u) = 0 := by
  funext t; simp [kAug, dK_kSingle, dKBasis, z3Mul_zero]

lemma kSign_kAug (u : KChain) : kSign (kAug u) = kAug u := by
  funext t; cases t <;> simp [kSign, kAug, kSingle, KIdx.deg]

lemma dKK_dKK (w : KKChain) : dKK (dKK w) = 0 := by
  refine kkChain_induction (fun w => dKK (dKK w) = 0) (by simp [dKK_zero])
    (fun w₁ w₂ h₁ h₂ => by rw [dKK_add, dKK_add, h₁, h₂, add_zero]) ?_ w
  intro s₁ s₂ m₁ m₂ c
  rw [dKK_kkTensor, dKK_add, dKK_kkTensor, dKK_kkTensor, dK_dK, dK_dK, dK_kSign,
    kkTensor_zero_left, kkTensor_zero_right, zero_add, add_zero]
  funext ⟨t₁, t₂⟩
  simp only [kkTensor, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  have : z3Tensor (-kSign (dK (kSingle s₁ (Finsupp.single m₁ c))) t₁)
      (dK (kSingle s₂ (z3Mono m₂)) t₂) =
      -z3Tensor (kSign (dK (kSingle s₁ (Finsupp.single m₁ c))) t₁)
        (dK (kSingle s₂ (z3Mono m₂)) t₂) := by
    have := z3Tensor_smul_left (-1) (kSign (dK (kSingle s₁ (Finsupp.single m₁ c))) t₁)
      (dK (kSingle s₂ (z3Mono m₂)) t₂)
    simpa using this
  rw [this, add_neg_cancel]

lemma dKK_sKK_add_sKK_dKK (w : KKChain) :
    dKK (sKK w) + sKK (dKK w) =
      w - fun p => if p = (.e0, .e0) then Finsupp.single (0, 0) (eps2 (w (.e0, .e0))) else 0 := by
  have haug_add : ∀ w₁ w₂ : KKChain,
      (fun p : KIdx × KIdx =>
        if p = (.e0, .e0) then
          Finsupp.single ((0 : Fin 3 → ℤ), (0 : Fin 3 → ℤ)) (eps2 ((w₁ + w₂) (.e0, .e0)))
        else 0) =
      (fun p : KIdx × KIdx =>
        if p = (.e0, .e0) then
          Finsupp.single ((0 : Fin 3 → ℤ), (0 : Fin 3 → ℤ)) (eps2 (w₁ (.e0, .e0)))
        else 0) +
      (fun p : KIdx × KIdx =>
        if p = (.e0, .e0) then
          Finsupp.single ((0 : Fin 3 → ℤ), (0 : Fin 3 → ℤ)) (eps2 (w₂ (.e0, .e0)))
        else 0) := by
    intro w₁ w₂; funext p
    have he : eps2 ((w₁ + w₂) (.e0, .e0)) = eps2 (w₁ (.e0, .e0)) + eps2 (w₂ (.e0, .e0)) :=
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    rw [he, Finsupp.single_add]
    simp only [Pi.add_apply]; split_ifs <;> simp
  refine kkChain_induction (fun w =>
    dKK (sKK w) + sKK (dKK w) =
      w - fun p => if p = (.e0, .e0) then
        Finsupp.single ((0 : Fin 3 → ℤ), (0 : Fin 3 → ℤ)) (eps2 (w (.e0, .e0))) else 0)
    ?_ ?_ ?_ w
  · simp only [sKK_zero, dKK_zero, add_zero, zero_sub]
    funext p; simp [eps2]
  · intro w₁ w₂ h₁ h₂
    rw [sKK_add, dKK_add, dKK_add, sKK_add, haug_add]
    calc dKK (sKK w₁) + dKK (sKK w₂) + (sKK (dKK w₁) + sKK (dKK w₂))
        = (dKK (sKK w₁) + sKK (dKK w₁)) + (dKK (sKK w₂) + sKK (dKK w₂)) := by abel
      _ = _ := by rw [h₁, h₂]; abel
  · intro s₁ s₂ m₁ m₂ c
    set u := kSingle s₁ (Finsupp.single m₁ c)
    set v := kSingle s₂ (z3Mono m₂)
    rw [sKK_kkTensor, dKK_kkTensor, dKK_add, sKK_add, dKK_kkTensor, dKK_kkTensor,
      sKK_kkTensor, sKK_kkTensor, dK_kAug, kAug_dK, kSign_kAug, sK_kSign]
    simp only [kkTensor_zero_left, zero_add, add_zero]
    have hneg : kkTensor (-kSign (sK u)) (dK v) = -kkTensor (kSign (sK u)) (dK v) := by
      funext ⟨t₁, t₂⟩
      change z3Tensor (-kSign (sK u) t₁) (dK v t₂) = -z3Tensor (kSign (sK u) t₁) (dK v t₂)
      simpa using z3Tensor_smul_left (-1) (kSign (sK u) t₁) (dK v t₂)
    have hAug_sign : kAug (kSign u) = kAug u := by
      funext t; cases t <;> simp [kAug, kSign, kSingle, KIdx.deg]
    rw [hneg, hAug_sign]
    have h1 := dK_sK_add_sK_dK u
    have h2 := dK_sK_add_sK_dK v
    change dK (sK u) + sK (dK u) = u - kAug u at h1
    change dK (sK v) + sK (dK v) = v - kAug v at h2
    calc kkTensor (dK (sK u)) v + kkTensor (kSign (sK u)) (dK v) +
          kkTensor (kAug u) (dK (sK v)) +
          (kkTensor (sK (dK u)) v + (-kkTensor (kSign (sK u)) (dK v) +
            kkTensor (kAug u) (sK (dK v))))
        = kkTensor (dK (sK u) + sK (dK u)) v +
          kkTensor (kAug u) (dK (sK v) + sK (dK v)) := by
            rw [kkTensor_add_left, kkTensor_add_right]; abel
      _ = kkTensor (u - kAug u) v + kkTensor (kAug u) (v - kAug v) := by rw [h1, h2]
      _ = kkTensor u v - kkTensor (kAug u) (kAug v) := by
            rw [kkTensor_sub_left, kkTensor_sub_right]; abel
      _ = _ := by
            congr 1; funext ⟨t₁, t₂⟩
            simp only [kkTensor, kAug, kSingle, Prod.mk.injEq]
            by_cases ht1 : t₁ = .e0 <;> by_cases ht2 : t₂ = .e0
            · subst ht1; subst ht2
              simp only [ite_true, and_self, z3Tensor_single]
              by_cases hs1 : s₁ = .e0 <;> by_cases hs2 : s₂ = .e0
              · subst hs1; subst hs2
                simp only [u, v, kSingle, z3Mono, ite_true, epsPoly_single, z3Tensor_single,
                  mul_one, eps2]
                rw [Finsupp.sum_single_index (by simp)]
              · subst hs1
                simp only [u, v, kSingle, z3Mono, Ne.symm hs2, ite_true, ite_false, epsPoly_single,
                  epsPoly_zero, z3Tensor_zero_right, mul_zero, Finsupp.single_zero, eps2,
                  Finsupp.sum_zero_index]
              · subst hs2
                simp only [u, v, kSingle, z3Mono, Ne.symm hs1, ite_true, ite_false, epsPoly_single,
                  epsPoly_zero, z3Tensor_zero_left, zero_mul, Finsupp.single_zero, eps2,
                  Finsupp.sum_zero_index]
              · simp only [u, v, kSingle, z3Mono, Ne.symm hs1, Ne.symm hs2, ite_false, epsPoly_zero,
                  z3Tensor_zero_left, zero_mul, Finsupp.single_zero, eps2, Finsupp.sum_zero_index]
            · simp [ht1, ht2, z3Tensor_zero_right]
            · simp [ht1, ht2, z3Tensor_zero_left]
            · simp [ht1, ht2, z3Tensor_zero_left]

lemma deltaK_zero : deltaK 0 = 0 := by funext ⟨_, _⟩; simp [deltaK]
lemma deltaK_add (u v : KChain) : deltaK (u + v) = deltaK u + deltaK v := by
  funext ⟨s₁, s₂⟩
  simp only [deltaK, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · simp
  · exact Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ _ _ => by simp [add_mul, Finsupp.single_add])
lemma deltaK_sub (u v : KChain) : deltaK (u - v) = deltaK u - deltaK v := by
  have h := deltaK_add (u - v) v; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

lemma deltaK_kSingle_single (s : KIdx) (m : Fin 3 → ℤ) (c : ℤ) :
    deltaK (kSingle s (Finsupp.single m c)) =
      fun ⟨s₁, s₂⟩ =>
        if shuffleCoeff s s₁ s₂ = 0 then 0
        else Finsupp.single (m, m + idxVec s₁) (c * shuffleCoeff s s₁ s₂) := by
  funext ⟨s₁, s₂⟩
  simp only [deltaK]
  rw [Finset.sum_eq_single s]
  · simp only [kSingle, ite_true]
    split_ifs
    · rfl
    · exact Finsupp.sum_single_index (by simp)
  · intro r _ hr; simp [kSingle, hr]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma dKK_deltaK (u : KChain) : dKK (deltaK u) = deltaK (dK u) := by
  have hsingle : ∀ (s : KIdx) (m : Fin 3 → ℤ) (c : ℤ),
      dKK (deltaK (kSingle s (Finsupp.single m c))) =
        deltaK (dK (kSingle s (Finsupp.single m c))) := by
    intro s m c
    have hcoeff : ∀ (t₁ t₂ : KIdx),
        (dKK (deltaK (kSingle s (Finsupp.single m c)))) (t₁, t₂) =
        (∑ r₁ : KIdx,
          if shuffleCoeff s r₁ t₂ = 0 then 0
          else (dKBasis r₁ t₁).sum fun dm dc =>
            Finsupp.single (m + dm, m + idxVec r₁) (c * shuffleCoeff s r₁ t₂ * dc)) +
        (∑ r₂ : KIdx,
          if shuffleCoeff s t₁ r₂ = 0 then 0
          else (dKBasis r₂ t₂).sum fun dm dc =>
            Finsupp.single (m, m + idxVec t₁ + dm)
              (((-1 : ℤ) ^ t₁.deg) * (c * shuffleCoeff s t₁ r₂) * dc)) := by
      intro t₁ t₂
      simp only [dKK, deltaK_kSingle_single]
      congr 1 <;> refine Finset.sum_congr rfl fun r _ => ?_
      · split_ifs
        · simp
        · exact Finsupp.sum_single_index (by simp)
      · split_ifs
        · simp
        · exact Finsupp.sum_single_index (by simp)
    have hrhs : ∀ (t₁ t₂ : KIdx),
        (deltaK (dK (kSingle s (Finsupp.single m c)))) (t₁, t₂) =
        ∑ r : KIdx,
          if shuffleCoeff r t₁ t₂ = 0 then 0
          else (dKBasis s r).sum fun dm dc =>
            Finsupp.single (m + dm, m + dm + idxVec t₁) (c * dc * shuffleCoeff r t₁ t₂) := by
      intro t₁ t₂
      simp only [deltaK, dK_kSingle]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · rfl
      · simp only [z3Mul]
        rw [Finsupp.sum_single_index (by simp)]
        have haux : ∀ p : Z3Poly,
            ((p.sum fun dm dc => Finsupp.single (m + dm) (c * dc)).sum fun nm nc =>
              Finsupp.single (nm, nm + idxVec t₁) (nc * shuffleCoeff r t₁ t₂)) =
            p.sum fun dm dc =>
              Finsupp.single (m + dm, m + dm + idxVec t₁) (c * dc * shuffleCoeff r t₁ t₂) := by
          intro p
          induction p using Finsupp.induction_linear with
          | zero => simp
          | add p₁ p₂ h₁ h₂ =>
            rw [Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
              Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [add_mul, Finsupp.single_add]),
              Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [mul_add, add_mul, Finsupp.single_add]), h₁, h₂]
          | single dm dc =>
            rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp)]
        exact haux _
    have hsubL : ∀ (i : Fin 3) (m₁ m₂ : Fin 3 → ℤ) (a : ℤ),
        ((z3Mono (stdVec i) - z3One).sum fun dm dc => Finsupp.single (m₁ + dm, m₂) (a * dc)) =
          Finsupp.single (m₁ + stdVec i, m₂) a - Finsupp.single (m₁, m₂) a := by
      intro i m₁ m₂ a
      rw [sub_eq_add_neg, z3Mono, z3One, ← Finsupp.single_neg,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp only [add_zero, mul_one, mul_neg, Finsupp.single_neg, sub_eq_add_neg]
    have hnsubL : ∀ (i : Fin 3) (m₁ m₂ : Fin 3 → ℤ) (a : ℤ),
        ((-(z3Mono (stdVec i) - z3One)).sum fun dm dc => Finsupp.single (m₁ + dm, m₂) (a * dc)) =
          Finsupp.single (m₁, m₂) a - Finsupp.single (m₁ + stdVec i, m₂) a := by
      intro i m₁ m₂ a
      rw [neg_sub, sub_eq_add_neg, z3Mono, z3One, ← Finsupp.single_neg,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp only [add_zero, mul_one, mul_neg, Finsupp.single_neg, sub_eq_add_neg]
    have hsubR : ∀ (i : Fin 3) (m₁ m₂ : Fin 3 → ℤ) (a : ℤ),
        ((z3Mono (stdVec i) - z3One).sum fun dm dc => Finsupp.single (m₁, m₂ + dm) (a * dc)) =
          Finsupp.single (m₁, m₂ + stdVec i) a - Finsupp.single (m₁, m₂) a := by
      intro i m₁ m₂ a
      rw [sub_eq_add_neg, z3Mono, z3One, ← Finsupp.single_neg,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp only [add_zero, mul_one, mul_neg, Finsupp.single_neg, sub_eq_add_neg]
    have hnsubR : ∀ (i : Fin 3) (m₁ m₂ : Fin 3 → ℤ) (a : ℤ),
        ((-(z3Mono (stdVec i) - z3One)).sum fun dm dc => Finsupp.single (m₁, m₂ + dm) (a * dc)) =
          Finsupp.single (m₁, m₂) a - Finsupp.single (m₁, m₂ + stdVec i) a := by
      intro i m₁ m₂ a
      rw [neg_sub, sub_eq_add_neg, z3Mono, z3One, ← Finsupp.single_neg,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp only [add_zero, mul_one, mul_neg, Finsupp.single_neg, sub_eq_add_neg]
    have hsubD : ∀ (i : Fin 3) (v : Fin 3 → ℤ) (sh : ℤ),
        ((z3Mono (stdVec i) - z3One).sum fun dm dc =>
          Finsupp.single (m + dm, m + dm + v) (c * dc * sh)) =
          Finsupp.single (m + stdVec i, m + stdVec i + v) (c * sh) -
            Finsupp.single (m, m + v) (c * sh) := by
      intro i v sh
      rw [sub_eq_add_neg, z3Mono, z3One, ← Finsupp.single_neg,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, add_mul, Finsupp.single_add]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp only [add_zero, mul_one, mul_neg, neg_mul, Finsupp.single_neg, sub_eq_add_neg]
    have hnsubD : ∀ (i : Fin 3) (v : Fin 3 → ℤ) (sh : ℤ),
        ((-(z3Mono (stdVec i) - z3One)).sum fun dm dc =>
          Finsupp.single (m + dm, m + dm + v) (c * dc * sh)) =
          Finsupp.single (m, m + v) (c * sh) -
            Finsupp.single (m + stdVec i, m + stdVec i + v) (c * sh) := by
      intro i v sh
      rw [neg_sub, sub_eq_add_neg, z3Mono, z3One, ← Finsupp.single_neg,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, add_mul, Finsupp.single_add]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp only [add_zero, mul_one, mul_neg, neg_mul, Finsupp.single_neg, sub_eq_add_neg]
    funext ⟨t₁, t₂⟩
    rw [hcoeff, hrhs]
    by_cases hdeg : t₁.deg + t₂.deg + 1 = s.deg
    · have hm10 : m + stdVec 1 + stdVec 0 = m + stdVec 0 + stdVec 1 := by abel
      have hm20 : m + stdVec 2 + stdVec 0 = m + stdVec 0 + stdVec 2 := by abel
      have hm21 : m + stdVec 2 + stdVec 1 = m + stdVec 1 + stdVec 2 := by abel
      have h01a : m + (stdVec 0 + stdVec 1) = m + stdVec 0 + stdVec 1 := by abel
      have h02a : m + (stdVec 0 + stdVec 2) = m + stdVec 0 + stdVec 2 := by abel
      have h12a : m + (stdVec 1 + stdVec 2) = m + stdVec 1 + stdVec 2 := by abel
      have h012a : m + stdVec 0 + (stdVec 1 + stdVec 2) =
          m + stdVec 0 + stdVec 1 + stdVec 2 := by abel
      have h012b : m + stdVec 1 + (stdVec 0 + stdVec 2) =
          m + stdVec 0 + stdVec 1 + stdVec 2 := by abel
      have h012c : m + stdVec 2 + (stdVec 0 + stdVec 1) =
          m + stdVec 0 + stdVec 1 + stdVec 2 := by abel
      have h012g : m + (stdVec 0 + stdVec 1 + stdVec 2) =
          m + stdVec 0 + stdVec 1 + stdVec 2 := by abel
      have hm021 : m + stdVec 0 + stdVec 2 + stdVec 1 =
          m + stdVec 0 + stdVec 1 + stdVec 2 := by abel
      have hm120 : m + stdVec 1 + stdVec 2 + stdVec 0 =
          m + stdVec 0 + stdVec 1 + stdVec 2 := by abel
      simp only [sum_kIdx]
      cases s
      · simp [KIdx.deg] at hdeg
      · cases t₁ <;> cases t₂ <;> simp [KIdx.deg] at hdeg
        simp only [shuffleCoeff, dKBasis, KIdx.deg, ite_true, ite_false, reduceCtorEq,
          one_ne_zero, Finsupp.sum_zero_index, add_zero, zero_add, hsubL, hsubR, hsubD]
        simp only [idxVec, pow_zero, mul_one, one_mul, add_zero]; abel
      · cases t₁ <;> cases t₂ <;> simp [KIdx.deg] at hdeg
        simp only [shuffleCoeff, dKBasis, KIdx.deg, ite_true, ite_false, reduceCtorEq,
          one_ne_zero, Finsupp.sum_zero_index, add_zero, zero_add, hsubL, hsubR, hsubD]
        simp only [idxVec, pow_zero, mul_one, one_mul, add_zero]; abel
      · cases t₁ <;> cases t₂ <;> simp [KIdx.deg] at hdeg
        simp only [shuffleCoeff, dKBasis, KIdx.deg, ite_true, ite_false, reduceCtorEq,
          one_ne_zero, Finsupp.sum_zero_index, add_zero, zero_add, hsubL, hsubR, hsubD]
        simp only [idxVec, pow_zero, mul_one, one_mul, add_zero]; abel
      · cases t₁ <;> cases t₂ <;> simp [KIdx.deg] at hdeg <;>
          (simp only [shuffleCoeff, dKBasis, KIdx.deg, ite_true, ite_false, reduceCtorEq,
            neg_eq_zero, one_ne_zero, Finsupp.sum_zero_index, add_zero, zero_add,
            hsubL, hnsubL, hsubR, hnsubR, hsubD, hnsubD] <;>
           simp only [idxVec, pow_zero, pow_one, mul_one, one_mul, mul_neg, neg_mul, neg_neg,
            add_zero, hm10, h01a, Finsupp.single_neg] <;> abel)
      · cases t₁ <;> cases t₂ <;> simp [KIdx.deg] at hdeg <;>
          (simp only [shuffleCoeff, dKBasis, KIdx.deg, ite_true, ite_false, reduceCtorEq,
            neg_eq_zero, one_ne_zero, Finsupp.sum_zero_index, add_zero, zero_add,
            hsubL, hnsubL, hsubR, hnsubR, hsubD, hnsubD] <;>
           simp only [idxVec, pow_zero, pow_one, mul_one, one_mul, mul_neg, neg_mul, neg_neg,
            add_zero, hm20, h02a, Finsupp.single_neg] <;> abel)
      · cases t₁ <;> cases t₂ <;> simp [KIdx.deg] at hdeg <;>
          (simp only [shuffleCoeff, dKBasis, KIdx.deg, ite_true, ite_false, reduceCtorEq,
            neg_eq_zero, one_ne_zero, Finsupp.sum_zero_index, add_zero, zero_add,
            hsubL, hnsubL, hsubR, hnsubR, hsubD, hnsubD] <;>
           simp only [idxVec, pow_zero, pow_one, mul_one, one_mul, mul_neg, neg_mul, neg_neg,
            add_zero, hm21, h12a, Finsupp.single_neg] <;> abel)
      · cases t₁ <;> cases t₂ <;> simp [KIdx.deg] at hdeg <;>
          (simp only [shuffleCoeff, dKBasis, KIdx.deg, ite_true, ite_false, reduceCtorEq,
            neg_eq_zero, one_ne_zero, Finsupp.sum_zero_index, add_zero, zero_add,
            hsubL, hnsubL, hsubR, hnsubR, hsubD, hnsubD] <;>
           simp only [idxVec, pow_zero, pow_one, pow_two, mul_one, one_mul, mul_neg, neg_mul,
            neg_neg, add_zero, hm10, hm20, hm21, h01a, h02a, h12a, h012a, h012b, h012c, h012g,
            hm021, hm120, Finsupp.single_neg] <;> abel)
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro r _
        split_ifs with hsh
        · rfl
        · have hd0 : dKBasis s r = 0 := by
            by_contra hd
            have := dKBasis_deg s r hd
            have := shuffleCoeff_deg r t₁ t₂ hsh
            omega
          simp [hd0]
      · intro r₂ _
        split_ifs with hsh
        · rfl
        · have hd0 : dKBasis r₂ t₂ = 0 := by
            by_contra hd
            have := dKBasis_deg r₂ t₂ hd
            have := shuffleCoeff_deg s t₁ r₂ hsh
            omega
          simp [hd0]
      · intro r₁ _
        split_ifs with hsh
        · rfl
        · have hd0 : dKBasis r₁ t₁ = 0 := by
            by_contra hd
            have := dKBasis_deg r₁ t₁ hd
            have := shuffleCoeff_deg s r₁ t₂ hsh
            omega
          simp [hd0]
  rw [kChain_eq_sum u]
  have hfin : ∀ (S : Finset KIdx),
      dKK (deltaK (∑ s ∈ S, kSingle s (u s))) = deltaK (dK (∑ s ∈ S, kSingle s (u s))) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp [deltaK_zero, dKK_zero, dK_zero]
    | insert s S hs ih =>
      rw [Finset.sum_insert hs, deltaK_add, dKK_add, dK_add, deltaK_add, ih]
      refine congrArg (· + _) ?_
      induction u s using Finsupp.induction_linear with
      | zero =>
        have h0 : kSingle s 0 = 0 := by funext t; simp [kSingle]
        rw [h0, deltaK_zero, dKK_zero, dK_zero, deltaK_zero]
      | add p₁ p₂ h₁ h₂ =>
        have hka : kSingle s (p₁ + p₂) = kSingle s p₁ + kSingle s p₂ := by
          funext t; simp [kSingle]; split_ifs <;> simp
        rw [hka, deltaK_add, dKK_add, dK_add, deltaK_add, h₁, h₂]
      | single m c => exact hsingle s m c
  exact hfin Finset.univ

lemma evalLiftTensor_zero (A : Matrix (Fin 3) (Fin 3) ℤ) :
    evalLiftTensor A 0 = 0 := by funext ⟨_, _⟩; simp [evalLiftTensor]

lemma evalLiftTensor_add (A : Matrix (Fin 3) (Fin 3) ℤ) (w₁ w₂ : KKChain) :
    evalLiftTensor A (w₁ + w₂) = evalLiftTensor A w₁ + evalLiftTensor A w₂ := by
  funext ⟨t₁, t₂⟩
  simp only [evalLiftTensor, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by simp)]
  rintro ⟨m₁, m₂⟩ c₁ c₂
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun nm₁ _ => ?_
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun nm₂ _ => by
    have : (c₁ + c₂) * (z3Mul (mapAPoly A (z3Mono m₁)) (koszulLift A p.1 t₁) nm₁) *
        (z3Mul (mapAPoly A (z3Mono m₂)) (koszulLift A p.2 t₂) nm₂) =
        c₁ * (z3Mul (mapAPoly A (z3Mono m₁)) (koszulLift A p.1 t₁) nm₁) *
          (z3Mul (mapAPoly A (z3Mono m₂)) (koszulLift A p.2 t₂) nm₂) +
        c₂ * (z3Mul (mapAPoly A (z3Mono m₁)) (koszulLift A p.1 t₁) nm₁) *
          (z3Mul (mapAPoly A (z3Mono m₂)) (koszulLift A p.2 t₂) nm₂) := by ring
    rw [this, Finsupp.single_add]

lemma evalLiftTensor_kkTensor (A : Matrix (Fin 3) (Fin 3) ℤ) (u v : KChain) :
    evalLiftTensor A (kkTensor u v) =
      kkTensor (evalSemiK A (koszulLift A) u) (evalSemiK A (koszulLift A) v) := by
  have hsingle : ∀ (s₁ s₂ : KIdx) (m₁ m₂ : Fin 3 → ℤ) (c₁ c₂ : ℤ),
      evalLiftTensor A (kkTensor (kSingle s₁ (Finsupp.single m₁ c₁))
        (kSingle s₂ (Finsupp.single m₂ c₂))) =
      kkTensor (evalSemiK A (koszulLift A) (kSingle s₁ (Finsupp.single m₁ c₁)))
        (evalSemiK A (koszulLift A) (kSingle s₂ (Finsupp.single m₂ c₂))) := by
    intro s₁ s₂ m₁ m₂ c₁ c₂
    funext ⟨t₁, t₂⟩
    simp only [evalLiftTensor, kkTensor, evalSemiK]
    rw [Finset.sum_eq_single (s₁, s₂)]
    · rw [Finset.sum_eq_single s₁, Finset.sum_eq_single s₂]
      · simp only [kSingle, ite_true, z3Tensor_single, mapAPoly_single, z3Mono]
        rw [Finsupp.sum_single_index (by simp)]
        have h1 : z3Mul (Finsupp.single (A.mulVec m₁) c₁) (koszulLift A s₁ t₁) =
            c₁ • z3Mul (Finsupp.single (A.mulVec m₁) 1) (koszulLift A s₁ t₁) := by
          rw [← smul_z3Mul, Finsupp.smul_single, smul_eq_mul, mul_one]
        have h2 : z3Mul (Finsupp.single (A.mulVec m₂) c₂) (koszulLift A s₂ t₂) =
            c₂ • z3Mul (Finsupp.single (A.mulVec m₂) 1) (koszulLift A s₂ t₂) := by
          rw [← smul_z3Mul, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [h1, h2, z3Tensor_smul_left, z3Tensor_smul_right, z3Tensor]
        set p₁ := z3Mul (Finsupp.single (A.mulVec m₁) 1) (koszulLift A s₁ t₁)
        set p₂ := z3Mul (Finsupp.single (A.mulVec m₂) 1) (koszulLift A s₂ t₂)
        have haux : ∀ (a b : Z3Poly),
            (a.sum fun nm₁ d₁ => b.sum fun nm₂ d₂ =>
              Finsupp.single (nm₁, nm₂) (c₁ * c₂ * d₁ * d₂)) =
            c₁ • c₂ • (a.sum fun nm₁ d₁ => b.sum fun nm₂ d₂ =>
              Finsupp.single (nm₁, nm₂) (d₁ * d₂)) := by
          intro a b
          induction a using Finsupp.induction_linear with
          | zero => simp
          | add a₁ a₂ ha₁ ha₂ =>
            rw [Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by rw [← Finsupp.sum_add]; exact Finsupp.sum_congr (fun _ _ => by
                simp [mul_add, add_mul, Finsupp.single_add])),
              Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by rw [← Finsupp.sum_add]; exact Finsupp.sum_congr (fun _ _ => by
                simp [add_mul, Finsupp.single_add])), smul_add, smul_add, ha₁, ha₂]
          | single nm₁ d₁ =>
            induction b using Finsupp.induction_linear with
            | zero => simp
            | add b₁ b₂ hb₁ hb₂ =>
              rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), smul_add, smul_add]
              simpa [Finsupp.sum_single_index] using congrArg₂ (· + ·) hb₁ hb₂
            | single nm₂ d₂ =>
              rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
              congr 1; ring
        exact haux p₁ p₂
      · intro r _ hr; simp [kSingle, hr, mapAPoly_zero, zero_z3Mul]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr; simp [kSingle, hr, mapAPoly_zero, zero_z3Mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨r₁, r₂⟩ _ hne
      simp only [ne_eq, Prod.mk.injEq, not_and_or] at hne
      rcases hne with h1 | h2
      · simp [kSingle, h1, z3Tensor_zero_left]
      · simp [kSingle, h2, z3Tensor_zero_right]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlin_u : ∀ (u' : KChain) (s₂ : KIdx) (m₂ : Fin 3 → ℤ) (c₂ : ℤ),
      evalLiftTensor A (kkTensor u' (kSingle s₂ (Finsupp.single m₂ c₂))) =
        kkTensor (evalSemiK A (koszulLift A) u')
          (evalSemiK A (koszulLift A) (kSingle s₂ (Finsupp.single m₂ c₂))) := by
    intro u' s₂ m₂ c₂
    rw [kChain_eq_sum u']
    have hfin : ∀ S : Finset KIdx,
        evalLiftTensor A (kkTensor (∑ s ∈ S, kSingle s (u' s))
          (kSingle s₂ (Finsupp.single m₂ c₂))) =
        kkTensor (evalSemiK A (koszulLift A) (∑ s ∈ S, kSingle s (u' s)))
          (evalSemiK A (koszulLift A) (kSingle s₂ (Finsupp.single m₂ c₂))) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simp [kkTensor_zero_left, evalLiftTensor_zero, evalSemiK_zero]
      | insert s₁ S hs ih =>
        rw [Finset.sum_insert hs, kkTensor_add_left, evalLiftTensor_add, evalSemiK_add,
          kkTensor_add_left, ih]
        refine congrArg (· + _) ?_
        induction u' s₁ using Finsupp.induction_linear with
        | zero =>
          have h0 : kSingle s₁ 0 = 0 := by funext t; simp [kSingle]
          rw [h0, kkTensor_zero_left, evalLiftTensor_zero, evalSemiK_zero, kkTensor_zero_left]
        | add p₁ p₂ h₁ h₂ =>
          have hka : kSingle s₁ (p₁ + p₂) = kSingle s₁ p₁ + kSingle s₁ p₂ := by
            funext t; simp [kSingle]; split_ifs <;> simp
          rw [hka, kkTensor_add_left, evalLiftTensor_add, evalSemiK_add, kkTensor_add_left, h₁, h₂]
        | single m₁ c₁ => exact hsingle s₁ s₂ m₁ m₂ c₁ c₂
    exact hfin Finset.univ
  rw [kChain_eq_sum v]
  have hfin : ∀ S : Finset KIdx,
      evalLiftTensor A (kkTensor u (∑ s ∈ S, kSingle s (v s))) =
        kkTensor (evalSemiK A (koszulLift A) u)
          (evalSemiK A (koszulLift A) (∑ s ∈ S, kSingle s (v s))) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp [kkTensor_zero_right, evalLiftTensor_zero, evalSemiK_zero]
    | insert s₂ S hs ih =>
      rw [Finset.sum_insert hs, kkTensor_add_right, evalLiftTensor_add, evalSemiK_add,
        kkTensor_add_right, ih]
      refine congrArg (· + _) ?_
      induction v s₂ using Finsupp.induction_linear with
      | zero =>
        have h0 : kSingle s₂ 0 = 0 := by funext t; simp [kSingle]
        rw [h0, kkTensor_zero_right, evalLiftTensor_zero, evalSemiK_zero, kkTensor_zero_right]
      | add p₁ p₂ h₁ h₂ =>
        have hka : kSingle s₂ (p₁ + p₂) = kSingle s₂ p₁ + kSingle s₂ p₂ := by
          funext t; simp [kSingle]; split_ifs <;> simp
        rw [hka, kkTensor_add_right, evalLiftTensor_add, evalSemiK_add, kkTensor_add_right, h₁, h₂]
      | single m₂ c₂ => exact hlin_u u s₂ m₂ c₂
  exact hfin Finset.univ

lemma kSign_evalSemiK_koszulLift (A : Matrix (Fin 3) (Fin 3) ℤ) (u : KChain) :
    kSign (evalSemiK A (koszulLift A) u) = evalSemiK A (koszulLift A) (kSign u) := by
  funext t
  simp only [kSign, evalSemiK, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hd : t.deg = s.deg
  · rw [hd, ← smul_z3Mul]
    congr 1
    have hsm : ∀ (c : ℤ) (p : Z3Poly), mapAPoly A (c • p) = c • mapAPoly A p := by
      intro c p
      induction p using Finsupp.induction_linear with
      | zero => simp [mapAPoly_zero]
      | add p₁ p₂ h₁ h₂ => simp [smul_add, mapAPoly_add, h₁, h₂]
      | single m d => simp only [Finsupp.smul_single, smul_eq_mul, mapAPoly_single]
    exact (hsm _ _).symm
  · rw [koszulLift_deg A s t hd, z3Mul_zero, z3Mul_zero, smul_zero]

lemma dKK_evalLiftTensor (A : Matrix (Fin 3) (Fin 3) ℤ) (w : KKChain) :
    dKK (evalLiftTensor A w) = evalLiftTensor A (dKK w) := by
  refine kkChain_induction (fun w => dKK (evalLiftTensor A w) = evalLiftTensor A (dKK w))
    (by simp [evalLiftTensor_zero, dKK_zero])
    (fun w₁ w₂ h₁ h₂ => by rw [evalLiftTensor_add, dKK_add, dKK_add, evalLiftTensor_add, h₁, h₂])
    ?_ w
  intro s₁ s₂ m₁ m₂ c
  rw [evalLiftTensor_kkTensor, dKK_kkTensor, dKK_kkTensor, evalLiftTensor_add,
    evalLiftTensor_kkTensor, evalLiftTensor_kkTensor, dK_evalSemiK_koszulLift,
    dK_evalSemiK_koszulLift, kSign_evalSemiK_koszulLift]

lemma evalSemiKK_zero (A : Matrix (Fin 3) (Fin 3) ℤ) (h : KIdx → KKChain) :
    evalSemiKK A h 0 = 0 := by funext _; simp [evalSemiKK]

lemma evalSemiKK_add (A : Matrix (Fin 3) (Fin 3) ℤ) (h : KIdx → KKChain) (u v : KChain) :
    evalSemiKK A h (u + v) = evalSemiKK A h u + evalSemiKK A h v := by
  funext p
  simp only [evalSemiKK, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by simp)]
  intro m c₁ c₂
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun ⟨m₁, m₂⟩ _ => by simp [add_mul, Finsupp.single_add]

lemma evalSemiKK_congr (A : Matrix (Fin 3) (Fin 3) ℤ) (h₁ h₂ : KIdx → KKChain) (u : KChain)
    (hc : ∀ s, u s ≠ 0 → h₁ s = h₂ s) : evalSemiKK A h₁ u = evalSemiKK A h₂ u := by
  funext p; simp only [evalSemiKK]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hu : u s = 0
  · simp [hu]
  · rw [hc s hu]

lemma evalSemiKK_sub_fn (A : Matrix (Fin 3) (Fin 3) ℤ) (h₁ h₂ : KIdx → KKChain) (u : KChain) :
    evalSemiKK A (fun s => h₁ s - h₂ s) u = evalSemiKK A h₁ u - evalSemiKK A h₂ u := by
  have hadd : ∀ f g : KIdx → KKChain,
      evalSemiKK A (fun s => f s + g s) u = evalSemiKK A f u + evalSemiKK A g u := by
    intro f g; funext p
    simp only [evalSemiKK, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun m _ => ?_
    rw [Finsupp.sum_add_index' (fun _ => by simp)]
    rintro ⟨m₁, m₂⟩ c₁ c₂
    simp [mul_add, Finsupp.single_add]
  have h := hadd (fun s => h₁ s - h₂ s) h₂
  have heq : (fun s => h₁ s - h₂ s + h₂ s) = h₁ := by funext s; abel
  rw [heq] at h
  exact eq_sub_of_add_eq h.symm

lemma dKK_evalSemiKK (A : Matrix (Fin 3) (Fin 3) ℤ) (h : KIdx → KKChain) (u : KChain) :
    dKK (evalSemiKK A h u) = evalSemiKK A (fun s => dKK (h s)) u := by
  have hshift : ∀ (v : Fin 3 → ℤ) (c : ℤ) (w : KKChain),
      dKK (fun p => (w p).sum fun ⟨m₁, m₂⟩ hc => Finsupp.single (v + m₁, v + m₂) (c * hc)) =
      fun p => (dKK w p).sum fun ⟨m₁, m₂⟩ hc => Finsupp.single (v + m₁, v + m₂) (c * hc) := by
    intro v c w
    funext ⟨t₁, t₂⟩
    simp only [dKK]
    have hsum_shift : ∀ (p q : Z3Poly2),
        ((p + q).sum fun ⟨m₁, m₂⟩ hc => Finsupp.single (v + m₁, v + m₂) (c * hc)) =
        (p.sum fun ⟨m₁, m₂⟩ hc => Finsupp.single (v + m₁, v + m₂) (c * hc)) +
        (q.sum fun ⟨m₁, m₂⟩ hc => Finsupp.single (v + m₁, v + m₂) (c * hc)) := by
      intro p q
      exact Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp [mul_add, Finsupp.single_add])
    have hfin_shift : ∀ (f : KIdx → Z3Poly2),
        ((∑ s : KIdx, f s).sum fun ⟨m₁, m₂⟩ hc => Finsupp.single (v + m₁, v + m₂) (c * hc)) =
        ∑ s : KIdx, (f s).sum fun ⟨m₁, m₂⟩ hc => Finsupp.single (v + m₁, v + m₂) (c * hc) := by
      intro f
      have : ∀ S : Finset KIdx,
          ((∑ s ∈ S, f s).sum fun ⟨m₁, m₂⟩ hc => Finsupp.single (v + m₁, v + m₂) (c * hc)) =
          ∑ s ∈ S, (f s).sum fun ⟨m₁, m₂⟩ hc => Finsupp.single (v + m₁, v + m₂) (c * hc) := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => rw [Finset.sum_insert ha, hsum_shift, ih, Finset.sum_insert ha]
      exact this Finset.univ
    rw [hsum_shift, hfin_shift, hfin_shift]
    congr 1
    · refine Finset.sum_congr rfl fun s₁ _ => ?_
      induction w (s₁, t₂) using Finsupp.induction_linear with
      | zero => simp
      | add p₁ p₂ hp₁ hp₂ =>
        rw [hsum_shift,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by rw [← Finsupp.sum_add]; exact Finsupp.sum_congr (fun _ _ => by
              simp [add_mul, Finsupp.single_add])),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by rw [← Finsupp.sum_add]; exact Finsupp.sum_congr (fun _ _ => by
              simp [add_mul, Finsupp.single_add])),
          hsum_shift, hp₁, hp₂]
      | single mm hc =>
        cases mm with | mk m₁ m₂ =>
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        induction dKBasis s₁ t₁ using Finsupp.induction_linear with
        | zero => simp
        | add q₁ q₂ hq₁ hq₂ =>
          rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
            Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
            hsum_shift, hq₁, hq₂]
        | single dm dc =>
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
            Finsupp.sum_single_index (by simp)]
          simp only [add_assoc, mul_assoc]
    · refine Finset.sum_congr rfl fun s₂ _ => ?_
      induction w (t₁, s₂) using Finsupp.induction_linear with
      | zero => simp
      | add p₁ p₂ hp₁ hp₂ =>
        rw [hsum_shift,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun mm c₁ c₂ => by
              rw [← Finsupp.sum_add]
              exact Finsupp.sum_congr fun dm _ => by
                have hring : (-1 : ℤ) ^ t₁.deg * (c₁ + c₂) * dKBasis s₂ t₂ dm =
                    (-1 : ℤ) ^ t₁.deg * c₁ * dKBasis s₂ t₂ dm +
                    (-1 : ℤ) ^ t₁.deg * c₂ * dKBasis s₂ t₂ dm := by ring
                rw [hring, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun mm c₁ c₂ => by
              rw [← Finsupp.sum_add]
              exact Finsupp.sum_congr fun dm _ => by
                have hring : (-1 : ℤ) ^ t₁.deg * (c₁ + c₂) * dKBasis s₂ t₂ dm =
                    (-1 : ℤ) ^ t₁.deg * c₁ * dKBasis s₂ t₂ dm +
                    (-1 : ℤ) ^ t₁.deg * c₂ * dKBasis s₂ t₂ dm := by ring
                rw [hring, Finsupp.single_add]),
          hsum_shift, hp₁, hp₂]
      | single mm hc =>
        cases mm with | mk m₁ m₂ =>
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        induction dKBasis s₂ t₂ using Finsupp.induction_linear with
        | zero => simp
        | add q₁ q₂ hq₁ hq₂ =>
          rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
            Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
            hsum_shift, hq₁, hq₂]
        | single dm dc =>
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
            Finsupp.sum_single_index (by simp)]
          simp only [add_assoc]
          congr 1; ring
  rw [kChain_eq_sum u]
  have hfin : ∀ S : Finset KIdx,
      dKK (evalSemiKK A h (∑ s ∈ S, kSingle s (u s))) =
        evalSemiKK A (fun s => dKK (h s)) (∑ s ∈ S, kSingle s (u s)) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp [evalSemiKK_zero, dKK_zero]
    | insert s S hs ih =>
      rw [Finset.sum_insert hs, evalSemiKK_add, dKK_add, evalSemiKK_add, ih]
      refine congrArg (· + _) ?_
      induction u s using Finsupp.induction_linear with
      | zero =>
        have h0 : kSingle s 0 = 0 := by funext t; simp [kSingle]
        rw [h0, evalSemiKK_zero, dKK_zero, evalSemiKK_zero]
      | add p₁ p₂ h₁ h₂ =>
        have hka : kSingle s (p₁ + p₂) = kSingle s p₁ + kSingle s p₂ := by
          funext t; simp [kSingle]; split_ifs <;> simp
        rw [hka, evalSemiKK_add, dKK_add, evalSemiKK_add, h₁, h₂]
      | single m c =>
        have heq : ∀ f : KIdx → KKChain,
            evalSemiKK A f (kSingle s (Finsupp.single m c)) =
            fun p => (f s p).sum fun ⟨m₁, m₂⟩ hc =>
              Finsupp.single (A.mulVec m + m₁, A.mulVec m + m₂) (c * hc) := by
          intro f; funext p; simp only [evalSemiKK]
          rw [Finset.sum_eq_single s]
          · simp [kSingle]
          · intro r _ hr; simp [kSingle, hr]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        rw [heq h, heq (fun s => dKK (h s)), hshift]
  exact hfin Finset.univ

lemma evalSemiKK_deltaK_koszulLift (A : Matrix (Fin 3) (Fin 3) ℤ) (u : KChain) :
    evalSemiKK A (fun r => deltaK (koszulLift A r)) u =
      deltaK (evalSemiK A (koszulLift A) u) := by
  have hsingle : ∀ (s : KIdx) (m : Fin 3 → ℤ) (c : ℤ),
      evalSemiKK A (fun r => deltaK (koszulLift A r)) (kSingle s (Finsupp.single m c)) =
        deltaK (evalSemiK A (koszulLift A) (kSingle s (Finsupp.single m c))) := by
    intro s m c
    funext ⟨t₁, t₂⟩
    simp only [evalSemiKK, deltaK, evalSemiK]
    rw [Finset.sum_eq_single s]
    · simp only [kSingle, ite_true]
      rw [Finsupp.sum_single_index (by simp)]
      have hfin_sum : ∀ (S : Finset KIdx) (f : KIdx → Z3Poly2),
          ((∑ r ∈ S, f r).sum fun ⟨m₁, m₂⟩ hc =>
            Finsupp.single (A.mulVec m + m₁, A.mulVec m + m₂) (c * hc)) =
          ∑ r ∈ S, (f r).sum fun ⟨m₁, m₂⟩ hc =>
            Finsupp.single (A.mulVec m + m₁, A.mulVec m + m₂) (c * hc) := by
        intro S f; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha,
            Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
            ih, Finset.sum_insert ha]
      rw [hfin_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single s]
      · simp only [ite_true, mapAPoly_single]
        split_ifs
        · simp
        · simp only [z3Mul]
          rw [Finsupp.sum_single_index (by simp)]
          induction koszulLift A s r using Finsupp.induction_linear with
          | zero => simp
          | add p₁ p₂ h₁ h₂ =>
            rw [Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [add_mul, Finsupp.single_add]),
              Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
              Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
              Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [add_mul, Finsupp.single_add]), h₁, h₂]
          | single m' c' =>
            rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
            simp only [add_assoc, mul_assoc]
      · intro r' _ hr'; simp [hr', mapAPoly_zero, zero_z3Mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr; simp [kSingle, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [kChain_eq_sum u]
  have hfin : ∀ S : Finset KIdx,
      evalSemiKK A (fun r => deltaK (koszulLift A r)) (∑ s ∈ S, kSingle s (u s)) =
        deltaK (evalSemiK A (koszulLift A) (∑ s ∈ S, kSingle s (u s))) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp [evalSemiKK_zero, evalSemiK_zero, deltaK_zero]
    | insert s S hs ih =>
      rw [Finset.sum_insert hs, evalSemiKK_add, evalSemiK_add, deltaK_add, ih]
      congr 1
      induction u s using Finsupp.induction_linear with
      | zero =>
        have h0 : kSingle s 0 = 0 := by funext t; simp [kSingle]
        rw [h0, evalSemiKK_zero, evalSemiK_zero, deltaK_zero]
      | add p₁ p₂ h₁ h₂ =>
        have hka : kSingle s (p₁ + p₂) = kSingle s p₁ + kSingle s p₂ := by
          funext t; simp [kSingle]; split_ifs <;> simp
        rw [hka, evalSemiKK_add, evalSemiK_add, deltaK_add, h₁, h₂]
      | single m c => exact hsingle s m c
  exact hfin Finset.univ

lemma evalSemiKK_evalLiftTensor_deltaK (A : Matrix (Fin 3) (Fin 3) ℤ) (u : KChain) :
    evalSemiKK A (fun r => evalLiftTensor A (deltaK (kSingle r z3One))) u =
      evalLiftTensor A (deltaK u) := by
  have hsingle : ∀ (s : KIdx) (m : Fin 3 → ℤ) (c : ℤ),
      evalSemiKK A (fun r => evalLiftTensor A (deltaK (kSingle r z3One)))
        (kSingle s (Finsupp.single m c)) =
      evalLiftTensor A (deltaK (kSingle s (Finsupp.single m c))) := by
    intro s m c
    funext ⟨t₁, t₂⟩
    simp only [evalSemiKK, evalLiftTensor, deltaK_kSingle_single, z3One]
    rw [Finset.sum_eq_single s]
    · simp only [kSingle, ite_true]
      rw [Finsupp.sum_single_index (by simp)]
      have hfin_sum : ∀ (S : Finset (KIdx × KIdx)) (f : KIdx × KIdx → Z3Poly2),
          ((∑ p ∈ S, f p).sum fun ⟨m₁, m₂⟩ hc =>
            Finsupp.single (A.mulVec m + m₁, A.mulVec m + m₂) (c * hc)) =
          ∑ p ∈ S, (f p).sum fun ⟨m₁, m₂⟩ hc =>
            Finsupp.single (A.mulVec m + m₁, A.mulVec m + m₂) (c * hc) := by
        intro S f; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha,
            Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
            ih, Finset.sum_insert ha]
      rw [hfin_sum]
      refine Finset.sum_congr rfl fun ⟨p₁, p₂⟩ _ => ?_
      split_ifs
      · simp
      · rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp only [zero_add, one_mul, z3Mono, mapAPoly_single]
        have hmul1 : z3Mul (Finsupp.single (A.mulVec m) 1) (koszulLift A p₁ t₁) =
            (koszulLift A p₁ t₁).sum fun nm₁ c₁ =>
              Finsupp.single (A.mulVec m + nm₁) c₁ := by
          simp only [z3Mul]
          rw [Finsupp.sum_single_index (by simp)]
          refine Finsupp.sum_congr fun nm₁ _ => by simp
        have hmul0 : z3Mul (Finsupp.single (A.mulVec 0) 1) (koszulLift A p₁ t₁) =
            koszulLift A p₁ t₁ := by
          simpa [z3One] using one_z3Mul (koszulLift A p₁ t₁)
        have hmul2 : z3Mul (Finsupp.single (A.mulVec (m + idxVec p₁)) 1) (koszulLift A p₂ t₂) =
            (z3Mul (Finsupp.single (A.mulVec (idxVec p₁)) 1) (koszulLift A p₂ t₂)).sum
              fun nm₂ c₂ => Finsupp.single (A.mulVec m + nm₂) c₂ := by
          have h11 : Finsupp.single (A.mulVec m + A.mulVec (idxVec p₁)) (1 : ℤ) =
              z3Mul (Finsupp.single (A.mulVec m) 1) (Finsupp.single (A.mulVec (idxVec p₁)) 1) := by
            rw [z3Mul_single, one_mul]
          rw [Matrix.mulVec_add, h11, z3Mul_assoc]
          simp only [z3Mul]
          rw [Finsupp.sum_single_index (by simp)]
          refine Finsupp.sum_congr fun nm₂ _ => by simp
        rw [hmul0, hmul1, hmul2]
        set q₁ := koszulLift A p₁ t₁
        set q₂ := z3Mul (Finsupp.single (A.mulVec (idxVec p₁)) 1) (koszulLift A p₂ t₂)
        have haux : ∀ (a b : Z3Poly),
            ((a.sum fun nm₁ c₁ => b.sum fun nm₂ c₂ =>
              Finsupp.single (nm₁, nm₂) (shuffleCoeff s p₁ p₂ * c₁ * c₂)).sum fun ⟨m₁, m₂⟩ hc =>
              Finsupp.single (A.mulVec m + m₁, A.mulVec m + m₂) (c * hc)) =
            (a.sum fun nm₁ c₁ => Finsupp.single (A.mulVec m + nm₁) c₁).sum fun nm₁ c₁ =>
              (b.sum fun nm₂ c₂ => Finsupp.single (A.mulVec m + nm₂) c₂).sum fun nm₂ c₂ =>
                Finsupp.single (nm₁, nm₂) (c * shuffleCoeff s p₁ p₂ * c₁ * c₂) := by
          intro a b
          induction a using Finsupp.induction_linear with
          | zero => simp
          | add a₁ a₂ ha₁ ha₂ =>
            rw [Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by rw [← Finsupp.sum_add]; exact Finsupp.sum_congr (fun _ _ => by
                simp [mul_add, add_mul, Finsupp.single_add])),
              Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
              Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [Finsupp.single_add]),
              Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by rw [← Finsupp.sum_add]; exact Finsupp.sum_congr (fun _ _ => by
                  simp [mul_add, add_mul, Finsupp.single_add])), ha₁, ha₂]
          | single nm₁ c₁ =>
            induction b using Finsupp.induction_linear with
            | zero => simp
            | add b₁ b₂ hb₁ hb₂ =>
              rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp),
                Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp [Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp [mul_add, Finsupp.single_add])]
              simpa [Finsupp.sum_single_index] using congrArg₂ (· + ·) hb₁ hb₂
            | single nm₂ c₂ =>
              rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp)]
              simp only [mul_assoc]
        exact haux q₁ q₂
    · intro r _ hr; simp [kSingle, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [kChain_eq_sum u]
  have hfin : ∀ S : Finset KIdx,
      evalSemiKK A (fun r => evalLiftTensor A (deltaK (kSingle r z3One)))
        (∑ s ∈ S, kSingle s (u s)) =
      evalLiftTensor A (deltaK (∑ s ∈ S, kSingle s (u s))) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp [evalSemiKK_zero, deltaK_zero, evalLiftTensor_zero]
    | insert s S hs ih =>
      rw [Finset.sum_insert hs, evalSemiKK_add, deltaK_add, evalLiftTensor_add, ih]
      congr 1
      induction u s using Finsupp.induction_linear with
      | zero =>
        have h0 : kSingle s 0 = 0 := by funext t; simp [kSingle]
        rw [h0, evalSemiKK_zero, deltaK_zero, evalLiftTensor_zero]
      | add p₁ p₂ h₁ h₂ =>
        have hka : kSingle s (p₁ + p₂) = kSingle s p₁ + kSingle s p₂ := by
          funext t; simp [kSingle]; split_ifs <;> simp
        rw [hka, evalSemiKK_add, deltaK_add, evalLiftTensor_add, h₁, h₂]
      | single m c => exact hsingle s m c
  exact hfin Finset.univ

lemma evalSemiKK_evalSemiKK_dKBasis (A : Matrix (Fin 3) (Fin 3) ℤ) (h : KIdx → KKChain)
    (u : KChain) :
    evalSemiKK A (fun r => evalSemiKK A h (dKBasis r)) u = evalSemiKK A h (dK u) := by
  have hsingle : ∀ (s : KIdx) (m : Fin 3 → ℤ) (c : ℤ),
      evalSemiKK A (fun r => evalSemiKK A h (dKBasis r)) (kSingle s (Finsupp.single m c)) =
        evalSemiKK A h (dK (kSingle s (Finsupp.single m c))) := by
    intro s m c
    funext p
    simp only [evalSemiKK, dK_kSingle]
    rw [Finset.sum_eq_single s]
    · simp only [kSingle, ite_true]
      rw [Finsupp.sum_single_index (by simp)]
      have hfin_sum : ∀ (S : Finset KIdx) (f : KIdx → Z3Poly2),
          ((∑ r ∈ S, f r).sum fun ⟨m₁, m₂⟩ hc =>
            Finsupp.single (A.mulVec m + m₁, A.mulVec m + m₂) (c * hc)) =
          ∑ r ∈ S, (f r).sum fun ⟨m₁, m₂⟩ hc =>
            Finsupp.single (A.mulVec m + m₁, A.mulVec m + m₂) (c * hc) := by
        intro S f; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha,
            Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
            ih, Finset.sum_insert ha]
      rw [hfin_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [z3Mul]
      rw [Finsupp.sum_single_index (by simp)]
      induction dKBasis s r using Finsupp.induction_linear with
      | zero => simp
      | add q₁ q₂ hq₁ hq₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by rw [← Finsupp.sum_add]; exact Finsupp.sum_congr (fun _ _ => by
            simp [add_mul, Finsupp.single_add])),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by rw [← Finsupp.sum_add]; exact Finsupp.sum_congr (fun _ _ => by
              simp [add_mul, Finsupp.single_add])), hq₁, hq₂]
      | single dm dc =>
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        induction h r p using Finsupp.induction_linear with
        | zero => simp
        | add w₁ w₂ hw₁ hw₂ =>
          rw [Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
            Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
            Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), hw₁, hw₂]
        | single mm hc =>
          cases mm with | mk m₁ m₂ =>
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
            Finsupp.sum_single_index (by simp)]
          simp only [Matrix.mulVec_add, add_assoc, mul_assoc]
    · intro r _ hr; simp [kSingle, hr]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [kChain_eq_sum u]
  have hfin : ∀ S : Finset KIdx,
      evalSemiKK A (fun r => evalSemiKK A h (dKBasis r)) (∑ s ∈ S, kSingle s (u s)) =
        evalSemiKK A h (dK (∑ s ∈ S, kSingle s (u s))) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp [evalSemiKK_zero, dK_zero]
    | insert s S hs ih =>
      rw [Finset.sum_insert hs, evalSemiKK_add, dK_add, evalSemiKK_add, ih]
      congr 1
      induction u s using Finsupp.induction_linear with
      | zero =>
        have h0 : kSingle s 0 = 0 := by funext t; simp [kSingle]
        rw [h0, evalSemiKK_zero, dK_zero, evalSemiKK_zero]
      | add p₁ p₂ h₁ h₂ =>
        have hka : kSingle s (p₁ + p₂) = kSingle s p₁ + kSingle s p₂ := by
          funext t; simp [kSingle]; split_ifs <;> simp
        rw [hka, evalSemiKK_add, dK_add, evalSemiKK_add, h₁, h₂]
      | single m c => exact hsingle s m c
  exact hfin Finset.univ

lemma sKK_deg (w : KKChain) (k : ℕ)
    (hw : ∀ s₁ s₂ : KIdx, s₁.deg + s₂.deg ≠ k → w (s₁, s₂) = 0)
    (t₁ t₂ : KIdx) (ht : t₁.deg + t₂.deg ≠ k + 1) : sKK w (t₁, t₂) = 0 := by
  simp only [sKK]
  rw [Finset.sum_eq_zero, zero_add]
  · split_ifs with ht1
    · refine Finset.sum_eq_zero fun s₂ _ => ?_
      by_cases hs : KIdx.e0.deg + s₂.deg = k
      · refine finsupp_sum_eq_zero _ _ fun ⟨_, m₂⟩ c => ?_
        have h0 : sKMono m₂ c s₂ t₂ = 0 := by
          by_contra hne
          have hdeg := sKMono_deg m₂ c s₂ t₂ hne
          subst ht1
          change 0 + s₂.deg = k at hs
          change 0 + t₂.deg ≠ k + 1 at ht
          omega
        simp [h0]
      · rw [hw .e0 s₂ hs, Finsupp.sum_zero_index]
    · rfl
  · intro s₁ _
    by_cases hs : s₁.deg + t₂.deg = k
    · refine finsupp_sum_eq_zero _ _ fun ⟨m₁, m₂⟩ c => ?_
      have h0 : sKMono m₁ c s₁ t₁ = 0 := by
        by_contra hne
        have := sKMono_deg m₁ c s₁ t₁ hne
        omega
      simp [h0]
    · rw [hw s₁ t₂ hs, Finsupp.sum_zero_index]

lemma deltaK_deg (u : KChain) (k : ℕ) (hu : ∀ s, s.deg ≠ k → u s = 0)
    (t₁ t₂ : KIdx) (ht : t₁.deg + t₂.deg ≠ k) : deltaK u (t₁, t₂) = 0 := by
  simp only [deltaK]
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs with hsh
  · rfl
  · have hdeg := shuffleCoeff_deg s t₁ t₂ hsh
    rw [hu s (by omega), Finsupp.sum_zero_index]

lemma evalLiftTensor_deg (A : Matrix (Fin 3) (Fin 3) ℤ) (w : KKChain) (k : ℕ)
    (hw : ∀ s₁ s₂ : KIdx, s₁.deg + s₂.deg ≠ k → w (s₁, s₂) = 0)
    (t₁ t₂ : KIdx) (ht : t₁.deg + t₂.deg ≠ k) : evalLiftTensor A w (t₁, t₂) = 0 := by
  simp only [evalLiftTensor]
  refine Finset.sum_eq_zero fun ⟨p₁, p₂⟩ _ => ?_
  by_cases hp : p₁.deg + p₂.deg = k
  · refine finsupp_sum_eq_zero _ _ fun ⟨m₁, m₂⟩ c => ?_
    by_cases h1 : t₁.deg = p₁.deg
    · have h2 : t₂.deg ≠ p₂.deg := by omega
      simp [koszulLift_deg A p₂ t₂ h2, z3Mul_zero]
    · simp [koszulLift_deg A p₁ t₁ h1, z3Mul_zero]
  · rw [hw p₁ p₂ hp, Finsupp.sum_zero_index]

lemma evalSemiKK_deg (A : Matrix (Fin 3) (Fin 3) ℤ) (h : KIdx → KKChain) (u : KChain) (k : ℕ)
    (hh : ∀ s t₁ t₂, t₁.deg + t₂.deg ≠ s.deg + 1 → h s (t₁, t₂) = 0)
    (hu : ∀ s, s.deg ≠ k → u s = 0)
    (t₁ t₂ : KIdx) (ht : t₁.deg + t₂.deg ≠ k + 1) : evalSemiKK A h u (t₁, t₂) = 0 := by
  simp only [evalSemiKK]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s.deg = k
  · rw [hh s t₁ t₂ (by omega)]; simp
  · rw [hu s hs, Finsupp.sum_zero_index]

lemma koszulHom1_deg (A : Matrix (Fin 3) (Fin 3) ℤ) (s t₁ t₂ : KIdx)
    (ht : t₁.deg + t₂.deg ≠ s.deg + 1) : koszulHom1 A s (t₁, t₂) = 0 := by
  have h1 : ∀ (s' : KIdx), s'.deg = 1 → t₁.deg + t₂.deg ≠ 2 →
      sKK (deltaK (koszulLift A s') -
        evalLiftTensor A (deltaK (fun t => if t = s' then z3One else 0))) (t₁, t₂) = 0 := by
    intro s' hs' ht'
    refine sKK_deg _ 1 (fun r₁ r₂ hr => ?_) t₁ t₂ ht'
    simp only [Pi.sub_apply]
    rw [deltaK_deg _ 1 (fun r hr' => koszulLift_deg A s' r (by omega)) r₁ r₂ hr,
      evalLiftTensor_deg A _ 1 (deltaK_deg _ 1 (fun r hr' =>
        if he : r = s' then absurd (he ▸ hs') hr' else if_neg he)) r₁ r₂ hr,
      sub_self]
  cases s
  · simp [koszulHom1]
  · exact h1 .e1 rfl ht
  · exact h1 .e2 rfl ht
  · exact h1 .e3 rfl ht
  all_goals simp [koszulHom1]

lemma koszulHom2_deg (A : Matrix (Fin 3) (Fin 3) ℤ) (s t₁ t₂ : KIdx)
    (ht : t₁.deg + t₂.deg ≠ s.deg + 1) : koszulHom2 A s (t₁, t₂) = 0 := by
  have h2 : ∀ (s' : KIdx), s'.deg = 2 → t₁.deg + t₂.deg ≠ 3 →
      sKK (deltaK (koszulLift A s') -
        evalLiftTensor A (deltaK (fun t => if t = s' then z3One else 0)) -
        evalSemiKK A (koszulHom1 A) (dKBasis s')) (t₁, t₂) = 0 := by
    intro s' hs' ht'
    refine sKK_deg _ 2 (fun r₁ r₂ hr => ?_) t₁ t₂ ht'
    simp only [Pi.sub_apply]
    rw [deltaK_deg _ 2 (fun r hr' => koszulLift_deg A s' r (by omega)) r₁ r₂ hr,
      evalLiftTensor_deg A _ 2 (deltaK_deg _ 2 (fun r hr' =>
        if he : r = s' then absurd (he ▸ hs') hr' else if_neg he)) r₁ r₂ hr,
      evalSemiKK_deg A (koszulHom1 A) _ 1 (koszulHom1_deg A)
        (fun r hr' => by by_contra hd; have := dKBasis_deg s' r hd; omega)
        r₁ r₂ hr, sub_self, sub_zero]
  cases s
  · exact koszulHom1_deg A .e0 t₁ t₂ ht
  · exact koszulHom1_deg A .e1 t₁ t₂ ht
  · exact koszulHom1_deg A .e2 t₁ t₂ ht
  · exact koszulHom1_deg A .e3 t₁ t₂ ht
  · exact h2 .e12 rfl ht
  · exact h2 .e13 rfl ht
  · exact h2 .e23 rfl ht
  · exact koszulHom1_deg A .e123 t₁ t₂ ht

lemma koszulHom_deg (A : Matrix (Fin 3) (Fin 3) ℤ) (s t₁ t₂ : KIdx)
    (ht : t₁.deg + t₂.deg ≠ s.deg + 1) : koszulHom A s (t₁, t₂) = 0 := by
  cases s
  case e123 =>
    simp only [KIdx.deg] at ht
    refine sKK_deg _ 3 (fun r₁ r₂ hr => ?_) t₁ t₂ ht
    simp only [Pi.sub_apply]
    rw [deltaK_deg _ 3 (koszulLift_deg A .e123) r₁ r₂ hr,
      evalLiftTensor_deg A _ 3 (deltaK_deg _ 3 (fun r hr' =>
        if he : r = .e123 then absurd (he ▸ rfl) hr' else if_neg he)) r₁ r₂ hr,
      evalSemiKK_deg A (koszulHom2 A) _ 2 (koszulHom2_deg A)
        (fun r hr' => by
          by_contra hd; have := dKBasis_deg .e123 r hd; change r.deg + 1 = 3 at this; omega)
        r₁ r₂ hr, sub_self, sub_zero]
  all_goals exact koszulHom2_deg A _ t₁ t₂ ht

lemma koszulHom_eq_sKK (A : Matrix (Fin 3) (Fin 3) ℤ) (s : KIdx) (hs : s ≠ .e0) :
    koszulHom A s =
      sKK (deltaK (koszulLift A s) - evalLiftTensor A (deltaK (kSingle s z3One)) -
        evalSemiKK A (koszulHom A) (dKBasis s)) := by
  have he0 : koszulHom A .e0 = 0 := rfl
  have h1eq : ∀ r : KIdx, r.deg = 1 → koszulHom A r = koszulHom1 A r := by
    intro r hr; cases r <;> simp [KIdx.deg] at hr <;> rfl
  have h2eq : ∀ r : KIdx, r.deg = 2 → koszulHom A r = koszulHom2 A r := by
    intro r hr; cases r <;> simp [KIdx.deg] at hr <;> rfl
  have h1 : ∀ s' : KIdx, s'.deg = 1 →
      sKK (deltaK (koszulLift A s') -
        evalLiftTensor A (deltaK (fun t => if t = s' then z3One else 0))) =
      sKK (deltaK (koszulLift A s') - evalLiftTensor A (deltaK (kSingle s' z3One)) -
        evalSemiKK A (koszulHom A) (dKBasis s')) := by
    intro s' hs'
    have h0 : evalSemiKK A (koszulHom A) (dKBasis s') = 0 := by
      rw [evalSemiKK_congr A (koszulHom A) (fun _ => 0) _ (fun r hr => by
        have hr0 : r = .e0 := by
          have := dKBasis_deg s' r hr; cases r <;> simp [KIdx.deg] at this hs' ⊢ <;> omega
        subst hr0; exact he0)]
      funext p; simp [evalSemiKK]
    rw [h0, sub_zero]; rfl
  have h2 : ∀ s' : KIdx, s'.deg = 2 →
      sKK (deltaK (koszulLift A s') -
        evalLiftTensor A (deltaK (fun t => if t = s' then z3One else 0)) -
        evalSemiKK A (koszulHom1 A) (dKBasis s')) =
      sKK (deltaK (koszulLift A s') - evalLiftTensor A (deltaK (kSingle s' z3One)) -
        evalSemiKK A (koszulHom A) (dKBasis s')) := by
    intro s' hs'
    have hcongr : evalSemiKK A (koszulHom1 A) (dKBasis s') =
        evalSemiKK A (koszulHom A) (dKBasis s') :=
      evalSemiKK_congr A _ _ _ fun r hr =>
        (h1eq r (by have := dKBasis_deg s' r hr; omega)).symm
    rw [hcongr]; rfl
  cases s
  · exact absurd rfl hs
  · exact h1 .e1 rfl
  · exact h1 .e2 rfl
  · exact h1 .e3 rfl
  · exact h2 .e12 rfl
  · exact h2 .e13 rfl
  · exact h2 .e23 rfl
  · have hcongr : evalSemiKK A (koszulHom2 A) (dKBasis .e123) =
        evalSemiKK A (koszulHom A) (dKBasis .e123) :=
      evalSemiKK_congr A _ _ _ fun r hr =>
        (h2eq r (by have := dKBasis_deg .e123 r hr; change r.deg + 1 = 3 at this; omega)).symm
    change sKK (deltaK (koszulLift A .e123) -
      evalLiftTensor A (deltaK (fun t => if t = .e123 then z3One else 0)) -
      evalSemiKK A (koszulHom2 A) (dKBasis .e123)) = _
    rw [hcongr]; rfl

lemma dKK_sKK_of_cycle (w : KKChain) (hd : dKK w = 0) (he : w (.e0, .e0) = 0) :
    dKK (sKK w) = w := by
  have h := dKK_sKK_add_sKK_dKK w
  have he0 : eps2 (0 : Z3Poly2) = 0 := by simp [eps2]
  rw [hd, sKK_zero, add_zero, he, he0, Finsupp.single_zero] at h
  have h0 : (fun p : KIdx × KIdx => if p = (.e0, .e0) then (0 : Z3Poly2) else 0) = 0 := by
    funext p; simp
  rw [h0, sub_zero] at h
  exact h

lemma dKK_koszulHom (A : Matrix (Fin 3) (Fin 3) ℤ) (s : KIdx) :
    dKK (koszulHom A s) =
      deltaK (koszulLift A s) - evalLiftTensor A (deltaK (kSingle s z3One)) -
        evalSemiKK A (koszulHom A) (dKBasis s) := by
  have h0 : dKK (koszulHom A .e0) =
      deltaK (koszulLift A .e0) - evalLiftTensor A (deltaK (kSingle .e0 z3One)) -
        evalSemiKK A (koszulHom A) (dKBasis .e0) := by
    have hL : dKK (koszulHom A .e0) = 0 := dKK_zero
    have hR1 : koszulLift A .e0 = kSingle .e0 z3One := rfl
    have hR2 : evalLiftTensor A (deltaK (kSingle .e0 z3One)) = deltaK (kSingle .e0 z3One) := by
      funext ⟨t₁, t₂⟩
      simp only [evalLiftTensor, deltaK_kSingle_single, z3One]
      rw [Finset.sum_eq_single (.e0, .e0)]
      · simp only [shuffleCoeff, idxVec, add_zero, one_mul, one_ne_zero, ite_false]
        rw [Finsupp.sum_single_index (by simp)]
        simp only [z3Mono, mapAPoly_single, Matrix.mulVec_zero]
        have h1 : z3Mul (Finsupp.single 0 1) (koszulLift A .e0 t₁) = koszulLift A .e0 t₁ :=
          one_z3Mul _
        have h2 : z3Mul (Finsupp.single 0 1) (koszulLift A .e0 t₂) = koszulLift A .e0 t₂ :=
          one_z3Mul _
        rw [h1, h2]
        cases t₁ <;> cases t₂
        · simp only [koszulLift, koszulLift2, koszulLift1, z3One, ite_true, one_ne_zero, ite_false,
            add_zero, one_mul]
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
          simp only [one_mul]
        all_goals
          simp [koszulLift, koszulLift2, koszulLift1, z3One]
      · rintro ⟨p₁, p₂⟩ _ hne
        have : shuffleCoeff .e0 p₁ p₂ = 0 := by
          cases p₁ <;> cases p₂ <;> simp_all [shuffleCoeff]
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR1, hR2, sub_self, dKBasis, evalSemiKK_zero, sub_zero]
  have hstep : ∀ (k : ℕ) (hk : 1 ≤ k),
      (∀ r : KIdx, r.deg + 1 = k →
        dKK (koszulHom A r) =
          deltaK (koszulLift A r) - evalLiftTensor A (deltaK (kSingle r z3One)) -
            evalSemiKK A (koszulHom A) (dKBasis r)) →
      ∀ s : KIdx, s.deg = k →
        dKK (koszulHom A s) =
          deltaK (koszulLift A s) - evalLiftTensor A (deltaK (kSingle s z3One)) -
            evalSemiKK A (koszulHom A) (dKBasis s) := by
    intro k hk hprev s hs
    have hne : s ≠ .e0 := by intro h; subst h; simp [KIdx.deg] at hs; omega
    rw [koszulHom_eq_sKK A s hne]
    refine dKK_sKK_of_cycle _ ?_ ?_
    · rw [dKK_sub, dKK_sub, dKK_deltaK, dK_koszulLift, dKK_evalLiftTensor, dKK_deltaK,
        dKK_evalSemiKK]
      have hd1 : dK (kSingle s z3One) = dKBasis s := by
        funext t; simp [dK_kSingle, one_z3Mul]
      rw [hd1]
      rw [evalSemiKK_congr A (fun r => dKK (koszulHom A r))
        (fun r => deltaK (koszulLift A r) - evalLiftTensor A (deltaK (kSingle r z3One)) -
          evalSemiKK A (koszulHom A) (dKBasis r))
        (dKBasis s) (fun r hr => hprev r (by have := dKBasis_deg s r hr; omega))]
      rw [evalSemiKK_sub_fn, evalSemiKK_sub_fn, evalSemiKK_deltaK_koszulLift,
        evalSemiKK_evalLiftTensor_deltaK, evalSemiKK_evalSemiKK_dKBasis, dK_dKBasis,
        evalSemiKK_zero, sub_zero, sub_self]
    · simp only [Pi.sub_apply]
      have hk : ∀ r : KIdx, r.deg ≠ k → kSingle s z3One r = 0 := fun r hr =>
        if he : r = s then absurd (he ▸ hs) hr else if_neg he
      rw [deltaK_deg _ k (fun r hr => koszulLift_deg A s r (by omega)) .e0 .e0
          (by simp [KIdx.deg]; omega),
        evalLiftTensor_deg A _ k (deltaK_deg _ k hk) .e0 .e0
          (by simp [KIdx.deg]; omega),
        evalSemiKK_deg A (koszulHom A) _ (k - 1) (koszulHom_deg A)
          (fun r hr => by by_contra hd; exact hr (by have := dKBasis_deg s r hd; omega)) .e0 .e0
          (by simp [KIdx.deg]),
        sub_self, sub_zero]
  have h1 := hstep 1 (by omega) (fun r hr => by
    cases r <;> simp [KIdx.deg] at hr; exact h0)
  have h2 := hstep 2 (by omega) (fun r hr => h1 r (by omega))
  have h3 := hstep 3 (by omega) (fun r hr => h2 r (by omega))
  cases s
  · exact h0
  case e1 | e2 | e3 => exact h1 _ rfl
  case e12 | e13 | e23 => exact h2 _ rfl
  case e123 => exact h3 .e123 rfl



/-! ### Generic Free Left `ℤ[G]`-Resolutions, Cohomology Comparison, and Cup-Product Invariance -/

abbrev FreeMod (G B : Type) : Type := (G × B) →₀ ℤ
abbrev FreeMod2 (G B₁ B₂ : Type) : Type := ((G × B₁) × (G × B₂)) →₀ ℤ

def liftG {G B₁ B₂ : Type} [Group G] (f : B₁ → FreeMod G B₂) (x : FreeMod G B₁) :
    FreeMod G B₂ :=
  x.sum fun ⟨g, b⟩ c => (f b).sum fun ⟨h, b'⟩ d => Finsupp.single (g * h, b') (c * d)

def liftG2 {G B B₁ B₂ : Type} [Group G] (f : B → FreeMod2 G B₁ B₂) (x : FreeMod G B) :
    FreeMod2 G B₁ B₂ :=
  x.sum fun ⟨g, b⟩ c => (f b).sum fun ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩ d =>
    Finsupp.single ((g * g₁, b₁), (g * g₂, b₂)) (c * d)

lemma liftG_zero {G B₁ B₂ : Type} [Group G] (f : B₁ → FreeMod G B₂) :
    liftG f 0 = 0 := by simp [liftG]

lemma liftG_single {G B₁ B₂ : Type} [Group G] (f : B₁ → FreeMod G B₂) (g : G) (b : B₁) (c : ℤ) :
    liftG f (Finsupp.single (g, b) c) =
      (f b).sum fun ⟨h, b'⟩ d => Finsupp.single (g * h, b') (c * d) := by
  simp only [liftG]; rw [Finsupp.sum_single_index (by simp)]

lemma liftG_single_one {G B₁ B₂ : Type} [Group G] (f : B₁ → FreeMod G B₂) (b : B₁) :
    liftG f (Finsupp.single (1, b) 1) = f b := by
  rw [liftG_single]
  induction f b using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), h₁, h₂]
  | single p d =>
    cases p with | mk h b' =>
    rw [Finsupp.sum_single_index (by simp)]
    dsimp only
    rw [one_mul, one_mul]

lemma liftG_add {G B₁ B₂ : Type} [Group G] (f : B₁ → FreeMod G B₂) (x y : FreeMod G B₁) :
    liftG f (x + y) = liftG f x + liftG f y := by
  simp only [liftG]
  rw [Finsupp.sum_add_index' (fun _ => by simp)]
  rintro ⟨g, b⟩ c₁ c₂
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun ⟨h, b'⟩ _ => by simp [add_mul, Finsupp.single_add]

lemma liftG_smul {G B₁ B₂ : Type} [Group G] (f : B₁ → FreeMod G B₂) (a : ℤ) (x : FreeMod G B₁) :
    liftG f (a • x) = a • liftG f x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG_zero]
  | add x₁ x₂ h₁ h₂ => simp [smul_add, liftG_add, h₁, h₂]
  | single p c =>
    cases p with | mk g b =>
    rw [Finsupp.smul_single, smul_eq_mul, liftG_single, liftG_single]
    induction f b using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), smul_add, h₁, h₂]
    | single q d =>
      cases q with | mk h b' =>
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.smul_single, smul_eq_mul, mul_assoc]

def liftGLin {G B₁ B₂ : Type} [Group G] (f : B₁ → FreeMod G B₂) :
    FreeMod G B₁ →ₗ[ℤ] FreeMod G B₂ where
  toFun := liftG f
  map_add' := liftG_add f
  map_smul' := liftG_smul f

lemma liftG_comp {G B₁ B₂ B₃ : Type} [Group G]
    (f : B₂ → FreeMod G B₃) (g : B₁ → FreeMod G B₂) (x : FreeMod G B₁) :
    liftG f (liftG g x) = liftG (fun b => liftG f (g b)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG_zero]
  | add x₁ x₂ h₁ h₂ => simp [liftG_add, h₁, h₂]
  | single p c =>
    cases p with | mk g₁ b₁ =>
    rw [liftG_single, liftG_single]
    induction g b₁ using Finsupp.induction_linear with
    | zero => simp [liftG_zero]
    | add q₁ q₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        liftG_add, liftG_add,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), h₁, h₂]
    | single q d =>
      cases q with | mk g₂ b₂ =>
      rw [Finsupp.sum_single_index (by simp), liftG_single, liftG_single]
      induction f b₂ using Finsupp.induction_linear with
      | zero => simp
      | add r₁ r₂ h₁ h₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), h₁, h₂]
      | single r e =>
        cases r with | mk g₃ b₃ =>
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        dsimp only
        rw [mul_assoc, mul_assoc]

lemma liftG_id {G B : Type} [Group G] (x : FreeMod G B) :
    liftG (fun b => Finsupp.single ((1 : G), b) 1) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG_zero]
  | add x₁ x₂ h₁ h₂ => simp [liftG_add, h₁, h₂]
  | single p c =>
    cases p with | mk g b =>
    rw [liftG_single, Finsupp.sum_single_index (by simp)]
    dsimp only
    rw [mul_one, mul_one]

lemma liftG_eq_zero {G B₁ B₂ : Type} [Group G] (f : B₁ → FreeMod G B₂)
    (hf : ∀ b, f b = 0) (x : FreeMod G B₁) : liftG f x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact liftG_zero f
  | add x₁ x₂ h₁ h₂ => rw [liftG_add, h₁, h₂, add_zero]
  | single p c =>
    cases p with | mk g b =>
    rw [liftG_single, hf b, Finsupp.sum_zero_index]

lemma liftG_sub_fn {G B₁ B₂ : Type} [Group G] (f g : B₁ → FreeMod G B₂) (x : FreeMod G B₁) :
    liftG (fun b => f b - g b) x = liftG f x - liftG g x := by
  have hadd : ∀ u v : B₁ → FreeMod G B₂, liftG (fun b => u b + v b) x = liftG u x + liftG v x := by
    intro u v
    induction x using Finsupp.induction_linear with
    | zero => simp [liftG_zero]
    | add x₁ x₂ h₁ h₂ => rw [liftG_add, liftG_add, liftG_add, h₁, h₂]; abel
    | single p c =>
      cases p with | mk g₁ b =>
      rw [liftG_single, liftG_single, liftG_single,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add])]
  have h := hadd (fun b => f b - g b) g
  have heq : (fun b => f b - g b + g b) = f := by funext b; abel
  rw [heq] at h
  exact eq_sub_of_add_eq h.symm

lemma liftG2_zero {G B B₁ B₂ : Type} [Group G] (f : B → FreeMod2 G B₁ B₂) :
    liftG2 f 0 = 0 := by simp [liftG2]

lemma liftG2_single {G B B₁ B₂ : Type} [Group G] (f : B → FreeMod2 G B₁ B₂)
    (g : G) (b : B) (c : ℤ) :
    liftG2 f (Finsupp.single (g, b) c) =
      (f b).sum fun ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩ d =>
        Finsupp.single ((g * g₁, b₁), (g * g₂, b₂)) (c * d) := by
  simp only [liftG2]; rw [Finsupp.sum_single_index (by simp)]

lemma liftG2_add {G B B₁ B₂ : Type} [Group G] (f : B → FreeMod2 G B₁ B₂)
    (x y : FreeMod G B) : liftG2 f (x + y) = liftG2 f x + liftG2 f y := by
  simp only [liftG2]
  rw [Finsupp.sum_add_index' (fun _ => by simp)]
  rintro ⟨g, b⟩ c₁ c₂
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩ _ => by simp [add_mul, Finsupp.single_add]

lemma liftG2_sub {G B B₁ B₂ : Type} [Group G] (f : B → FreeMod2 G B₁ B₂)
    (x y : FreeMod G B) : liftG2 f (x - y) = liftG2 f x - liftG2 f y := by
  have h := liftG2_add f (x - y) y; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma liftG2_comp {G B₁ B₂ C₁ C₂ : Type} [Group G]
    (f : B₂ → FreeMod2 G C₁ C₂) (g : B₁ → FreeMod G B₂) (x : FreeMod G B₁) :
    liftG2 f (liftG g x) = liftG2 (fun b => liftG2 f (g b)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG_zero, liftG2_zero]
  | add x₁ x₂ h₁ h₂ => simp [liftG_add, liftG2_add, h₁, h₂]
  | single p c =>
    cases p with | mk g₁ b₁ =>
    rw [liftG_single, liftG2_single]
    induction g b₁ using Finsupp.induction_linear with
    | zero => simp [liftG2_zero]
    | add q₁ q₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        liftG2_add, liftG2_add,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), h₁, h₂]
    | single q d =>
      cases q with | mk g₂ b₂ =>
      rw [Finsupp.sum_single_index (by simp), liftG2_single, liftG2_single]
      induction f b₂ using Finsupp.induction_linear with
      | zero => simp
      | add r₁ r₂ h₁ h₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), h₁, h₂]
      | single r e =>
        rcases r with ⟨⟨h₁, c₁⟩, ⟨h₂, c₂⟩⟩
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        dsimp only
        rw [mul_assoc, mul_assoc, mul_assoc]

lemma liftG2_add_fn {G B B₁ B₂ : Type} [Group G] (f g : B → FreeMod2 G B₁ B₂)
    (x : FreeMod G B) : liftG2 (fun b => f b + g b) x = liftG2 f x + liftG2 g x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG2_zero]
  | add x₁ x₂ h₁ h₂ => rw [liftG2_add, liftG2_add, liftG2_add, h₁, h₂]; abel
  | single p c =>
    cases p with | mk g₁ b =>
    rw [liftG2_single, liftG2_single, liftG2_single,
      Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp [mul_add, Finsupp.single_add])]

lemma liftG2_sub_fn {G B B₁ B₂ : Type} [Group G] (f g : B → FreeMod2 G B₁ B₂)
    (x : FreeMod G B) : liftG2 (fun b => f b - g b) x = liftG2 f x - liftG2 g x := by
  have h := liftG2_add_fn (fun b => f b - g b) g x
  have heq : (fun b => f b - g b + g b) = f := by funext b; abel
  rw [heq] at h; exact eq_sub_of_add_eq h.symm

lemma liftG2_smul_fn {G B B₁ B₂ : Type} [Group G] (a : ℤ) (f : B → FreeMod2 G B₁ B₂)
    (x : FreeMod G B) : liftG2 (fun b => a • f b) x = a • liftG2 f x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG2_zero]
  | add x₁ x₂ h₁ h₂ => simp [liftG2_add, smul_add, h₁, h₂]
  | single p c =>
    cases p with | mk g b =>
    rw [liftG2_single, liftG2_single]
    induction f b using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ h₁ h₂ =>
      rw [smul_add,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), smul_add, h₁, h₂]
    | single q d =>
      rcases q with ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩
      rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul]
      dsimp only
      congr 1; ring

lemma liftG2_eq_zero {G B B₁ B₂ : Type} [Group G] (f : B → FreeMod2 G B₁ B₂)
    (hf : ∀ b, f b = 0) (x : FreeMod G B) : liftG2 f x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact liftG2_zero f
  | add x₁ x₂ h₁ h₂ => rw [liftG2_add, h₁, h₂, add_zero]
  | single p c =>
    cases p with | mk g b => rw [liftG2_single, hf b, Finsupp.sum_zero_index]

def mapLeft2 {G B₁ B₁' B₂ : Type} (f : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₁')
    (w : FreeMod2 G B₁ B₂) : FreeMod2 G B₁' B₂ :=
  w.sum fun ⟨p₁, p₂⟩ c => (f (Finsupp.single p₁ c)).sum fun q₁ d => Finsupp.single (q₁, p₂) d

def mapRight2 {G B₁ B₂ B₂' : Type} (f : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₂')
    (w : FreeMod2 G B₁ B₂) : FreeMod2 G B₁ B₂' :=
  w.sum fun ⟨p₁, p₂⟩ c => (f (Finsupp.single p₂ c)).sum fun q₂ d => Finsupp.single (p₁, q₂) d

lemma mapLeft2_zero {G B₁ B₁' B₂ : Type} (f : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₁') :
    mapLeft2 (B₂ := B₂) f 0 = 0 := by simp [mapLeft2]

lemma mapRight2_zero {G B₁ B₂ B₂' : Type} (f : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₂') :
    mapRight2 (B₁ := B₁) f 0 = 0 := by simp [mapRight2]

lemma mapLeft2_single {G B₁ B₁' B₂ : Type} (f : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₁')
    (p₁ : G × B₁) (p₂ : G × B₂) (c : ℤ) :
    mapLeft2 f (Finsupp.single (p₁, p₂) c) =
      (f (Finsupp.single p₁ c)).sum fun q₁ d => Finsupp.single (q₁, p₂) d := by
  simp only [mapLeft2]; rw [Finsupp.sum_single_index (by simp)]

lemma mapRight2_single {G B₁ B₂ B₂' : Type} (f : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₂')
    (p₁ : G × B₁) (p₂ : G × B₂) (c : ℤ) :
    mapRight2 f (Finsupp.single (p₁, p₂) c) =
      (f (Finsupp.single p₂ c)).sum fun q₂ d => Finsupp.single (p₁, q₂) d := by
  simp only [mapRight2]; rw [Finsupp.sum_single_index (by simp)]

lemma mapLeft2_add {G B₁ B₁' B₂ : Type} (f : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₁')
    (w₁ w₂ : FreeMod2 G B₁ B₂) : mapLeft2 f (w₁ + w₂) = mapLeft2 f w₁ + mapLeft2 f w₂ := by
  simp only [mapLeft2]
  rw [Finsupp.sum_add_index' (fun _ => by simp)]
  rintro ⟨p₁, p₂⟩ c₁ c₂
  dsimp only
  rw [Finsupp.single_add, map_add,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add])]

lemma mapRight2_add {G B₁ B₂ B₂' : Type} (f : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₂')
    (w₁ w₂ : FreeMod2 G B₁ B₂) : mapRight2 f (w₁ + w₂) = mapRight2 f w₁ + mapRight2 f w₂ := by
  simp only [mapRight2]
  rw [Finsupp.sum_add_index' (fun _ => by simp)]
  rintro ⟨p₁, p₂⟩ c₁ c₂
  dsimp only
  rw [Finsupp.single_add, map_add,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add])]

lemma mapLeft2_sub {G B₁ B₁' B₂ : Type} (f : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₁')
    (w₁ w₂ : FreeMod2 G B₁ B₂) : mapLeft2 f (w₁ - w₂) = mapLeft2 f w₁ - mapLeft2 f w₂ := by
  have h := mapLeft2_add f (w₁ - w₂) w₂; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma mapRight2_sub {G B₁ B₂ B₂' : Type} (f : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₂')
    (w₁ w₂ : FreeMod2 G B₁ B₂) : mapRight2 f (w₁ - w₂) = mapRight2 f w₁ - mapRight2 f w₂ := by
  have h := mapRight2_add f (w₁ - w₂) w₂; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma mapLeft2_smul {G B₁ B₁' B₂ : Type} (f : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₁')
    (a : ℤ) (w : FreeMod2 G B₁ B₂) : mapLeft2 f (a • w) = a • mapLeft2 f w := by
  induction w using Finsupp.induction_linear with
  | zero => simp [mapLeft2_zero]
  | add w₁ w₂ h₁ h₂ => simp [smul_add, mapLeft2_add, h₁, h₂]
  | single p c =>
    cases p with | mk p₁ p₂ =>
    rw [Finsupp.smul_single, smul_eq_mul, mapLeft2_single, mapLeft2_single]
    have hsm : Finsupp.single p₁ (a * c) = a • Finsupp.single p₁ c := by
      rw [Finsupp.smul_single, smul_eq_mul]
    rw [hsm, map_smul]
    induction f (Finsupp.single p₁ c) using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ h₁ h₂ =>
      rw [smul_add,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
        smul_add, h₁, h₂]
    | single q d =>
      rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul]

lemma mapRight2_smul {G B₁ B₂ B₂' : Type} (f : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₂')
    (a : ℤ) (w : FreeMod2 G B₁ B₂) : mapRight2 f (a • w) = a • mapRight2 f w := by
  induction w using Finsupp.induction_linear with
  | zero => simp [mapRight2_zero]
  | add w₁ w₂ h₁ h₂ => simp [smul_add, mapRight2_add, h₁, h₂]
  | single p c =>
    cases p with | mk p₁ p₂ =>
    rw [Finsupp.smul_single, smul_eq_mul, mapRight2_single, mapRight2_single]
    have hsm : Finsupp.single p₂ (a * c) = a • Finsupp.single p₂ c := by
      rw [Finsupp.smul_single, smul_eq_mul]
    rw [hsm, map_smul]
    induction f (Finsupp.single p₂ c) using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ h₁ h₂ =>
      rw [smul_add,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
        smul_add, h₁, h₂]
    | single q d =>
      rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul]

lemma mapLeft2_id {G B₁ B₂ : Type} (w : FreeMod2 G B₁ B₂) :
    mapLeft2 (LinearMap.id : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₁) w = w := by
  induction w using Finsupp.induction_linear with
  | zero => exact mapLeft2_zero _
  | add w₁ w₂ h₁ h₂ => rw [mapLeft2_add, h₁, h₂]
  | single p c =>
    cases p with | mk p₁ p₂ =>
    rw [mapLeft2_single, LinearMap.id_apply, Finsupp.sum_single_index (by simp)]

lemma mapRight2_id {G B₁ B₂ : Type} (w : FreeMod2 G B₁ B₂) :
    mapRight2 (LinearMap.id : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₂) w = w := by
  induction w using Finsupp.induction_linear with
  | zero => exact mapRight2_zero _
  | add w₁ w₂ h₁ h₂ => rw [mapRight2_add, h₁, h₂]
  | single p c =>
    cases p with | mk p₁ p₂ =>
    rw [mapRight2_single, LinearMap.id_apply, Finsupp.sum_single_index (by simp)]

lemma mapLeft2_comp {G B₁ B₂ B₃ C : Type}
    (f : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₃) (g : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₂)
    (w : FreeMod2 G B₁ C) : mapLeft2 f (mapLeft2 g w) = mapLeft2 (f.comp g) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp [mapLeft2_zero]
  | add w₁ w₂ h₁ h₂ => simp [mapLeft2_add, h₁, h₂]
  | single p c =>
    cases p with | mk p₁ p₂ =>
    rw [mapLeft2_single, mapLeft2_single, LinearMap.comp_apply]
    induction g (Finsupp.single p₁ c) using Finsupp.induction_linear with
    | zero => simp [mapLeft2_zero]
    | add q₁ q₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
        mapLeft2_add, map_add,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
        h₁, h₂]
    | single q d => rw [Finsupp.sum_single_index (by simp), mapLeft2_single]

lemma mapRight2_comp {G C B₁ B₂ B₃ : Type}
    (f : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₃) (g : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₂)
    (w : FreeMod2 G C B₁) : mapRight2 f (mapRight2 g w) = mapRight2 (f.comp g) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp [mapRight2_zero]
  | add w₁ w₂ h₁ h₂ => simp [mapRight2_add, h₁, h₂]
  | single p c =>
    cases p with | mk p₁ p₂ =>
    rw [mapRight2_single, mapRight2_single, LinearMap.comp_apply]
    induction g (Finsupp.single p₂ c) using Finsupp.induction_linear with
    | zero => simp [mapRight2_zero]
    | add q₁ q₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
        mapRight2_add, map_add,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
        h₁, h₂]
    | single q d => rw [Finsupp.sum_single_index (by simp), mapRight2_single]

lemma mapLeft2_mapRight2_comm {G B₁ B₁' B₂ B₂' : Type}
    (f : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₁') (g : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₂')
    (w : FreeMod2 G B₁ B₂) : mapLeft2 f (mapRight2 g w) = mapRight2 g (mapLeft2 f w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp [mapLeft2_zero, mapRight2_zero]
  | add w₁ w₂ h₁ h₂ => simp [mapLeft2_add, mapRight2_add, h₁, h₂]
  | single p c =>
    cases p with | mk p₁ p₂ =>
    rw [mapRight2_single, mapLeft2_single]
    have hsc1 : Finsupp.single p₁ c = c • Finsupp.single p₁ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsc2 : Finsupp.single p₂ c = c • Finsupp.single p₂ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have haux : ∀ (u : FreeMod G B₁') (v : FreeMod G B₂'),
        (v.sum fun q₂ d₂ => (d₂ • u).sum fun q₁ d₁ => Finsupp.single (q₁, q₂) d₁) =
        (u.sum fun q₁ d₁ => (d₁ • v).sum fun q₂ d₂ => Finsupp.single (q₁, q₂) d₂) := by
      intro u v
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u₁ u₂ hu₁ hu₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by rw [add_smul, Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [Finsupp.single_add])]), ← hu₁, ← hu₂, ← Finsupp.sum_add]
        refine Finsupp.sum_congr fun q₂ _ => by
          rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [Finsupp.single_add])]
      | single q₁ d₁ =>
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add v₁ v₂ hv₁ hv₂ =>
          rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by rw [add_smul, Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [Finsupp.single_add])]), hv₁, hv₂,
            Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
            Finsupp.sum_single_index (by simp), smul_add,
            Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add])]
        | single q₂ d₂ =>
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
            Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
            Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), mul_comm]
    have hL : ∀ v : FreeMod G B₂',
        mapLeft2 f (v.sum fun q₂ d₂ => Finsupp.single (p₁, q₂) d₂) =
          v.sum fun q₂ d₂ => (d₂ • f (Finsupp.single p₁ 1)).sum fun q₁ d₁ =>
            Finsupp.single (q₁, q₂) d₁ := by
      intro v
      induction v using Finsupp.induction_linear with
      | zero => simp [mapLeft2_zero]
      | add v₁ v₂ hv₁ hv₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
          mapLeft2_add, hv₁, hv₂,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by rw [add_smul, Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [Finsupp.single_add])])]
      | single q₂ d₂ =>
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          mapLeft2_single]
        have : Finsupp.single p₁ d₂ = d₂ • Finsupp.single p₁ 1 := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [this, map_smul]
    have hR : ∀ u : FreeMod G B₁',
        mapRight2 g (u.sum fun q₁ d₁ => Finsupp.single (q₁, p₂) d₁) =
          u.sum fun q₁ d₁ => (d₁ • g (Finsupp.single p₂ 1)).sum fun q₂ d₂ =>
            Finsupp.single (q₁, q₂) d₂ := by
      intro u
      induction u using Finsupp.induction_linear with
      | zero => simp [mapRight2_zero]
      | add u₁ u₂ hu₁ hu₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
          mapRight2_add, hu₁, hu₂,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by rw [add_smul, Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [Finsupp.single_add])])]
      | single q₁ d₁ =>
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          mapRight2_single]
        have : Finsupp.single p₂ d₁ = d₁ • Finsupp.single p₂ 1 := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [this, map_smul]
    rw [hL, hR, hsc1, hsc2, map_smul, map_smul]
    have hsm : ∀ (u : FreeMod G B₁') (v : FreeMod G B₂'),
        ((c • v).sum fun q₂ d₂ => (d₂ • u).sum fun q₁ d₁ => Finsupp.single (q₁, q₂) d₁) =
        ((c • u).sum fun q₁ d₁ => (d₁ • v).sum fun q₂ d₂ => Finsupp.single (q₁, q₂) d₂) := by
      intro u v
      have h1 : ((c • v).sum fun q₂ d₂ => (d₂ • u).sum fun q₁ d₁ => Finsupp.single (q₁, q₂) d₁) =
          c • (v.sum fun q₂ d₂ => (d₂ • u).sum fun q₁ d₁ => Finsupp.single (q₁, q₂) d₁) := by
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add v₁ v₂ hv₁ hv₂ =>
          rw [smul_add,
            Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by rw [add_smul, Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [Finsupp.single_add])]),
            Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by rw [add_smul, Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [Finsupp.single_add])]), smul_add, hv₁, hv₂]
        | single q₂ d₂ =>
          rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
            Finsupp.sum_single_index (by simp), mul_smul]
          induction d₂ • u using Finsupp.induction_linear with
          | zero => simp
          | add a₁ a₂ ha₁ ha₂ =>
            rw [smul_add,
              Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
              Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
              smul_add, ha₁, ha₂]
          | single q₁ d₁ =>
            rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul]
      have h2 : ((c • u).sum fun q₁ d₁ => (d₁ • v).sum fun q₂ d₂ => Finsupp.single (q₁, q₂) d₂) =
          c • (u.sum fun q₁ d₁ => (d₁ • v).sum fun q₂ d₂ => Finsupp.single (q₁, q₂) d₂) := by
        clear h1
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add u₁ u₂ hu₁ hu₂ =>
          rw [smul_add,
            Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by rw [add_smul, Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [Finsupp.single_add])]),
            Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by rw [add_smul, Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [Finsupp.single_add])]), smul_add, hu₁, hu₂]
        | single q₁ d₁ =>
          rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
            Finsupp.sum_single_index (by simp), mul_smul]
          induction d₁ • v using Finsupp.induction_linear with
          | zero => simp
          | add a₁ a₂ ha₁ ha₂ =>
            rw [smul_add,
              Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
              Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
              smul_add, ha₁, ha₂]
          | single q₂ d₂ =>
            rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul]
      rw [h1, h2, haux]
    exact hsm _ _

lemma mapLeft2_add_fn {G B₁ B₁' B₂ : Type}
    (f g : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₁') (w : FreeMod2 G B₁ B₂) :
    mapLeft2 (f + g) w = mapLeft2 f w + mapLeft2 g w := by
  induction w using Finsupp.induction_linear with
  | zero => simp [mapLeft2_zero]
  | add w₁ w₂ h₁ h₂ => rw [mapLeft2_add, mapLeft2_add, mapLeft2_add, h₁, h₂]; abel
  | single p c =>
    cases p with | mk p₁ p₂ =>
    rw [mapLeft2_single, mapLeft2_single, mapLeft2_single, LinearMap.add_apply,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add])]

lemma mapLeft2_sub_fn {G B₁ B₁' B₂ : Type}
    (f g : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₁') (w : FreeMod2 G B₁ B₂) :
    mapLeft2 (f - g) w = mapLeft2 f w - mapLeft2 g w := by
  have h := mapLeft2_add_fn (f - g) g w; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma mapRight2_add_fn {G B₁ B₂ B₂' : Type}
    (f g : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₂') (w : FreeMod2 G B₁ B₂) :
    mapRight2 (f + g) w = mapRight2 f w + mapRight2 g w := by
  induction w using Finsupp.induction_linear with
  | zero => simp [mapRight2_zero]
  | add w₁ w₂ h₁ h₂ => rw [mapRight2_add, mapRight2_add, mapRight2_add, h₁, h₂]; abel
  | single p c =>
    cases p with | mk p₁ p₂ =>
    rw [mapRight2_single, mapRight2_single, mapRight2_single, LinearMap.add_apply,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add])]

lemma mapRight2_sub_fn {G B₁ B₂ B₂' : Type}
    (f g : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₂') (w : FreeMod2 G B₁ B₂) :
    mapRight2 (f - g) w = mapRight2 f w - mapRight2 g w := by
  have h := mapRight2_add_fn (f - g) g w; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma mapLeft2_zero_fn {G B₁ B₁' B₂ : Type} (w : FreeMod2 G B₁ B₂) :
    mapLeft2 (0 : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₁') w = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => exact mapLeft2_zero _
  | add w₁ w₂ h₁ h₂ => rw [mapLeft2_add, h₁, h₂, add_zero]
  | single p c => cases p with | mk p₁ p₂ => simp [mapLeft2_single]

lemma mapRight2_zero_fn {G B₁ B₂ B₂' : Type} (w : FreeMod2 G B₁ B₂) :
    mapRight2 (0 : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₂') w = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => exact mapRight2_zero _
  | add w₁ w₂ h₁ h₂ => rw [mapRight2_add, h₁, h₂, add_zero]
  | single p c => cases p with | mk p₁ p₂ => simp [mapRight2_single]

lemma mapLeft2_liftG_liftG2 {G B B₁ B₁' B₂ : Type} [Group G]
    (f : B₁ → FreeMod G B₁') (h : B → FreeMod2 G B₁ B₂) (x : FreeMod G B) :
    mapLeft2 (liftGLin f) (liftG2 h x) = liftG2 (fun b => mapLeft2 (liftGLin f) (h b)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG2_zero, mapLeft2_zero]
  | add x₁ x₂ h₁ h₂ => simp [liftG2_add, mapLeft2_add, h₁, h₂]
  | single p c =>
    cases p with | mk g b =>
    rw [liftG2_single, liftG2_single]
    induction h b using Finsupp.induction_linear with
    | zero => simp [mapLeft2_zero]
    | add w₁ w₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        mapLeft2_add, mapLeft2_add,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), h₁, h₂]
    | single w d =>
      rcases w with ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩
      rw [Finsupp.sum_single_index (by simp), mapLeft2_single, mapLeft2_single]
      simp only [liftGLin, LinearMap.coe_mk, AddHom.coe_mk, liftG_single]
      induction f b₁ using Finsupp.induction_linear with
      | zero => simp
      | add r₁ r₂ h₁ h₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]), h₁, h₂]
      | single r e =>
        cases r with | mk h₁ b₁' =>
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        dsimp only
        rw [mul_assoc, mul_assoc]

lemma mapRight2_liftG_liftG2 {G B B₁ B₂ B₂' : Type} [Group G]
    (f : B₂ → FreeMod G B₂') (h : B → FreeMod2 G B₁ B₂) (x : FreeMod G B) :
    mapRight2 (liftGLin f) (liftG2 h x) = liftG2 (fun b => mapRight2 (liftGLin f) (h b)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG2_zero, mapRight2_zero]
  | add x₁ x₂ h₁ h₂ => simp [liftG2_add, mapRight2_add, h₁, h₂]
  | single p c =>
    cases p with | mk g b =>
    rw [liftG2_single, liftG2_single]
    induction h b using Finsupp.induction_linear with
    | zero => simp [mapRight2_zero]
    | add w₁ w₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        mapRight2_add, mapRight2_add,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), h₁, h₂]
    | single w d =>
      rcases w with ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩
      rw [Finsupp.sum_single_index (by simp), mapRight2_single, mapRight2_single]
      simp only [liftGLin, LinearMap.coe_mk, AddHom.coe_mk, liftG_single]
      induction f b₂ using Finsupp.induction_linear with
      | zero => simp
      | add r₁ r₂ h₁ h₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]), h₁, h₂]
      | single r e =>
        cases r with | mk h₂ b₂' =>
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        dsimp only
        rw [mul_assoc, mul_assoc]

/-! ### Cochain evaluation and `FreeRes G` -/

def evalC {G B R : Type} [CommRing R] (φ : B → R) (x : FreeMod G B) : R :=
  x.sum fun ⟨_, b⟩ c => (c : R) * φ b

def evalC2 {G B₁ B₂ R : Type} [CommRing R] (φ₁ : B₁ → R) (φ₂ : B₂ → R)
    (w : FreeMod2 G B₁ B₂) : R :=
  w.sum fun ⟨⟨_, b₁⟩, ⟨_, b₂⟩⟩ c => (c : R) * φ₁ b₁ * φ₂ b₂

lemma evalC_zero {G B R : Type} [CommRing R] (φ : B → R) : evalC (G := G) φ 0 = 0 := by
  simp [evalC]

lemma evalC_single {G B R : Type} [CommRing R] (φ : B → R) (g : G) (b : B) (c : ℤ) :
    evalC φ (Finsupp.single (g, b) c) = (c : R) * φ b := by
  simp only [evalC]; rw [Finsupp.sum_single_index (by simp)]

lemma evalC_add {G B R : Type} [CommRing R] (φ : B → R) (x y : FreeMod G B) :
    evalC φ (x + y) = evalC φ x + evalC φ y := by
  simp only [evalC]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

lemma evalC_sub {G B R : Type} [CommRing R] (φ : B → R) (x y : FreeMod G B) :
    evalC φ (x - y) = evalC φ x - evalC φ y := by
  have h := evalC_add φ (x - y) y; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma evalC_smul_int {G B R : Type} [CommRing R] (φ : B → R) (a : ℤ) (x : FreeMod G B) :
    evalC φ (a • x) = (a : R) * evalC φ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [evalC_zero]
  | add x₁ x₂ h₁ h₂ => simp [smul_add, evalC_add, h₁, h₂, mul_add]
  | single p c =>
    cases p with | mk g b =>
    rw [Finsupp.smul_single, smul_eq_mul, evalC_single, evalC_single]; push_cast; ring

lemma evalC_liftG {G B₁ B₂ R : Type} [Group G] [CommRing R]
    (f : B₁ → FreeMod G B₂) (φ : B₂ → R) (x : FreeMod G B₁) :
    evalC φ (liftG f x) = evalC (fun b => evalC φ (f b)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG_zero, evalC_zero]
  | add x₁ x₂ h₁ h₂ => simp [liftG_add, evalC_add, h₁, h₂]
  | single p c =>
    cases p with | mk g b =>
    rw [liftG_single, evalC_single]
    induction f b using Finsupp.induction_linear with
    | zero => simp [evalC_zero]
    | add q₁ q₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        evalC_add, evalC_add, mul_add, h₁, h₂]
    | single q d =>
      cases q with | mk h b' =>
      rw [Finsupp.sum_single_index (by simp), evalC_single, evalC_single]; push_cast; ring

lemma evalC2_zero {G B₁ B₂ R : Type} [CommRing R] (φ₁ : B₁ → R) (φ₂ : B₂ → R) :
    evalC2 (G := G) φ₁ φ₂ 0 = 0 := by simp [evalC2]

lemma evalC2_single {G B₁ B₂ R : Type} [CommRing R] (φ₁ : B₁ → R) (φ₂ : B₂ → R)
    (g₁ g₂ : G) (b₁ : B₁) (b₂ : B₂) (c : ℤ) :
    evalC2 φ₁ φ₂ (Finsupp.single ((g₁, b₁), (g₂, b₂)) c) = (c : R) * φ₁ b₁ * φ₂ b₂ := by
  simp only [evalC2]; rw [Finsupp.sum_single_index (by simp)]

lemma evalC2_add {G B₁ B₂ R : Type} [CommRing R] (φ₁ : B₁ → R) (φ₂ : B₂ → R)
    (w₁ w₂ : FreeMod2 G B₁ B₂) :
    evalC2 φ₁ φ₂ (w₁ + w₂) = evalC2 φ₁ φ₂ w₁ + evalC2 φ₁ φ₂ w₂ := by
  simp only [evalC2]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

lemma evalC2_sub {G B₁ B₂ R : Type} [CommRing R] (φ₁ : B₁ → R) (φ₂ : B₂ → R)
    (w₁ w₂ : FreeMod2 G B₁ B₂) :
    evalC2 φ₁ φ₂ (w₁ - w₂) = evalC2 φ₁ φ₂ w₁ - evalC2 φ₁ φ₂ w₂ := by
  have h := evalC2_add φ₁ φ₂ (w₁ - w₂) w₂; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma evalC2_smul_int {G B₁ B₂ R : Type} [CommRing R] (φ₁ : B₁ → R) (φ₂ : B₂ → R)
    (a : ℤ) (w : FreeMod2 G B₁ B₂) :
    evalC2 φ₁ φ₂ (a • w) = (a : R) * evalC2 φ₁ φ₂ w := by
  induction w using Finsupp.induction_linear with
  | zero => simp [evalC2_zero]
  | add w₁ w₂ h₁ h₂ => simp [smul_add, evalC2_add, h₁, h₂, mul_add]
  | single p c =>
    rcases p with ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩
    rw [Finsupp.smul_single, smul_eq_mul, evalC2_single, evalC2_single]; push_cast; ring

lemma evalC2_liftG2 {G B B₁ B₂ R : Type} [Group G] [CommRing R]
    (f : B → FreeMod2 G B₁ B₂) (φ₁ : B₁ → R) (φ₂ : B₂ → R) (x : FreeMod G B) :
    evalC2 φ₁ φ₂ (liftG2 f x) = evalC (fun b => evalC2 φ₁ φ₂ (f b)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG2_zero, evalC2_zero, evalC_zero]
  | add x₁ x₂ h₁ h₂ => simp [liftG2_add, evalC2_add, evalC_add, h₁, h₂]
  | single p c =>
    cases p with | mk g b =>
    rw [liftG2_single, evalC_single]
    induction f b using Finsupp.induction_linear with
    | zero => simp [evalC2_zero]
    | add w₁ w₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        evalC2_add, evalC2_add, mul_add, h₁, h₂]
    | single w d =>
      rcases w with ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩
      rw [Finsupp.sum_single_index (by simp), evalC2_single, evalC2_single]; push_cast; ring

lemma evalC2_mapLeft2 {G B₁ B₁' B₂ R : Type} [Group G] [CommRing R]
    (f : B₁ → FreeMod G B₁') (φ₁ : B₁' → R) (φ₂ : B₂ → R) (w : FreeMod2 G B₁ B₂) :
    evalC2 φ₁ φ₂ (mapLeft2 (liftGLin f) w) = evalC2 (fun b => evalC φ₁ (f b)) φ₂ w := by
  induction w using Finsupp.induction_linear with
  | zero => simp [mapLeft2_zero, evalC2_zero]
  | add w₁ w₂ h₁ h₂ => simp [mapLeft2_add, evalC2_add, h₁, h₂]
  | single p c =>
    rcases p with ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩
    rw [mapLeft2_single, evalC2_single]
    simp only [liftGLin, LinearMap.coe_mk, AddHom.coe_mk, liftG_single]
    induction f b₁ using Finsupp.induction_linear with
    | zero => simp [evalC_zero, evalC2_zero]
    | add q₁ q₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
        evalC2_add, evalC_add, h₁, h₂]; ring
    | single q d =>
      cases q with | mk h₁ b₁' =>
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        evalC2_single, evalC_single]; push_cast; ring

lemma evalC2_mapRight2 {G B₁ B₂ B₂' R : Type} [Group G] [CommRing R]
    (f : B₂ → FreeMod G B₂') (φ₁ : B₁ → R) (φ₂ : B₂' → R) (w : FreeMod2 G B₁ B₂) :
    evalC2 φ₁ φ₂ (mapRight2 (liftGLin f) w) = evalC2 φ₁ (fun b => evalC φ₂ (f b)) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp [mapRight2_zero, evalC2_zero]
  | add w₁ w₂ h₁ h₂ => simp [mapRight2_add, evalC2_add, h₁, h₂]
  | single p c =>
    rcases p with ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩
    rw [mapRight2_single, evalC2_single]
    simp only [liftGLin, LinearMap.coe_mk, AddHom.coe_mk, liftG_single]
    induction f b₂ using Finsupp.induction_linear with
    | zero => simp [evalC_zero, evalC2_zero]
    | add q₁ q₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
        evalC2_add, evalC_add, h₁, h₂]; ring
    | single q d =>
      cases q with | mk h₂ b₂' =>
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        evalC2_single, evalC_single]; push_cast; ring

/-- Abstract free left `ℤ[G]`-resolution of `ℤ` with contracting homotopy and diagonal approx. -/
structure FreeRes (G : Type) [Group G] where
  B : ℕ → Type
  dB : ∀ k, B (k + 1) → FreeMod G (B k)
  epsB : B 0 → ℤ
  eta0 : FreeMod G (B 0)
  s : ∀ k, FreeMod G (B k) →ₗ[ℤ] FreeMod G (B (k + 1))
  deltaB : ∀ p q, B (p + q) → FreeMod2 G (B p) (B q)
  eps_eta0 : evalC epsB eta0 = 1
  eps_d0 : ∀ b, evalC epsB (dB 0 b) = 0
  d_d : ∀ k b, liftG (dB k) (dB (k + 1) b) = 0
  s0_hom : ∀ x, liftG (dB 0) (s 0 x) = x - (evalC epsB x) • eta0
  s_hom : ∀ k x, liftG (dB (k + 1)) (s (k + 1) x) + s k (liftG (dB k) x) = x
  eps_delta00 : ∀ b, evalC2 epsB epsB (deltaB 0 0 b) = epsB b
  d_delta : ∀ (p q : ℕ) (b : B (p + q + 1)),
    mapLeft2 (liftGLin (dB p)) (deltaB (p + 1) q ((show p + q + 1 = p + 1 + q by omega) ▸ b)) +
      ((-1 : ℤ) ^ p) • mapRight2 (liftGLin (dB q)) (deltaB p (q + 1) b) =
    liftG2 (deltaB p q) (dB (p + q) b)

namespace FreeRes

variable {G : Type} [Group G]

def castB (F : FreeRes G) {n m : ℕ} (h : n = m) (b : F.B n) : F.B m := h ▸ b

def eps (F : FreeRes G) (x : FreeMod G (F.B 0)) : ℤ := evalC F.epsB x

def dLin (F : FreeRes G) (k : ℕ) : FreeMod G (F.B (k + 1)) →ₗ[ℤ] FreeMod G (F.B k) :=
  liftGLin (F.dB k)

def augProj (F : FreeRes G) : FreeMod G (F.B 0) →ₗ[ℤ] FreeMod G (F.B 0) where
  toFun x := (F.eps x) • F.eta0
  map_add' x y := by simp [eps, evalC_add, add_smul]
  map_smul' a x := by simp [eps, evalC_smul_int, mul_smul]

lemma eps_dLin0 (F : FreeRes G) (x : FreeMod G (F.B 1)) : F.eps (F.dLin 0 x) = 0 := by
  simp only [eps, dLin, liftGLin, LinearMap.coe_mk, AddHom.coe_mk, evalC_liftG]
  have h : (fun b => evalC F.epsB (F.dB 0 b)) = 0 := funext F.eps_d0
  rw [h]
  induction x using Finsupp.induction_linear with
  | zero => exact evalC_zero _
  | add x₁ x₂ h₁ h₂ => rw [evalC_add, h₁, h₂, add_zero]
  | single p c => cases p with | mk g b => simp [evalC_single]

lemma augProj_comp_dLin0 (F : FreeRes G) : F.augProj.comp (F.dLin 0) = 0 := by
  apply LinearMap.ext; intro x
  change F.eps (F.dLin 0 x) • F.eta0 = 0
  rw [eps_dLin0, zero_smul]

lemma dLin_comp_dLin (F : FreeRes G) (k : ℕ) : (F.dLin k).comp (F.dLin (k + 1)) = 0 := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dLin, liftGLin,
    LinearMap.coe_mk, AddHom.coe_mk, liftG_comp]
  exact liftG_eq_zero _ (F.d_d k) x

lemma dLin0_comp_s0 (F : FreeRes G) : (F.dLin 0).comp (F.s 0) = LinearMap.id - F.augProj := by
  apply LinearMap.ext; intro x
  exact F.s0_hom x

lemma dLin_comp_s_add_s_comp_dLin (F : FreeRes G) (k : ℕ) :
    (F.dLin (k + 1)).comp (F.s (k + 1)) + (F.s k).comp (F.dLin k) = LinearMap.id := by
  apply LinearMap.ext; intro x
  exact F.s_hom k x

lemma mapLeft2_augProj_mapRight2_augProj (F : FreeRes G) (w : FreeMod2 G (F.B 0) (F.B 0))
    (hw : evalC2 F.epsB F.epsB w = 0) :
    mapLeft2 F.augProj (mapRight2 F.augProj w) = 0 := by
  have hsingle : ∀ (w' : FreeMod2 G (F.B 0) (F.B 0)),
      mapLeft2 F.augProj (mapRight2 F.augProj w') =
        (evalC2 F.epsB F.epsB w') •
          ((F.eta0).sum fun q₁ d₁ => (F.eta0).sum fun q₂ d₂ =>
            Finsupp.single (q₁, q₂) (d₁ * d₂)) := by
    intro w'
    induction w' using Finsupp.induction_linear with
    | zero => simp [mapLeft2_zero, mapRight2_zero, evalC2_zero]
    | add w₁ w₂ h₁ h₂ => simp [mapRight2_add, mapLeft2_add, evalC2_add, add_smul, h₁, h₂]
    | single p c =>
      rcases p with ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩
      rw [mapRight2_single, evalC2_single]
      have haug_s : F.augProj (Finsupp.single (g₂, b₂) c) = (c * F.epsB b₂) • F.eta0 := by
        simp [augProj, eps, evalC_single]
      rw [haug_s]
      have hL : ∀ (v : FreeMod G (F.B 0)),
          mapLeft2 F.augProj (v.sum fun q₂ d₂ => Finsupp.single ((g₁, b₁), q₂) d₂) =
            v.sum fun q₂ d₂ =>
              ((d₂ * F.epsB b₁) • F.eta0).sum fun q₁ d₁ => Finsupp.single (q₁, q₂) d₁ := by
        intro v
        induction v using Finsupp.induction_linear with
        | zero => simp [mapLeft2_zero]
        | add v₁ v₂ hv₁ hv₂ =>
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
            mapLeft2_add, hv₁, hv₂,
            Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by rw [add_mul, add_smul, Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [Finsupp.single_add])])]
        | single q₂ d₂ =>
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
            mapLeft2_single]
          simp [augProj, eps, evalC_single]
      rw [hL]
      have hcomm : ∀ (u v : FreeMod G (F.B 0)) (a : ℤ),
          ((a • v).sum fun q₂ d₂ =>
            ((d₂ * F.epsB b₁) • u).sum fun q₁ d₁ => Finsupp.single (q₁, q₂) d₁) =
          (a * F.epsB b₁) • (u.sum fun q₁ d₁ => v.sum fun q₂ d₂ =>
            Finsupp.single (q₁, q₂) (d₁ * d₂)) := by
        intro u v a
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add u₁ u₂ hu₁ hu₂ =>
          rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by
              rw [← Finsupp.sum_add]
              exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
            smul_add, ← hu₁, ← hu₂, ← Finsupp.sum_add]
          refine Finsupp.sum_congr (fun q₂ _ => by
            rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp only [Finsupp.single_add])])
        | single q₁ d₁ =>
          induction v using Finsupp.induction_linear with
          | zero => simp
          | add v₁ v₂ hv₁ hv₂ =>
            rw [smul_add,
              Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by rw [add_mul, add_smul, Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp [Finsupp.single_add])]), hv₁, hv₂,
              Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp),
              Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), smul_add]
          | single q₂ d₂ =>
            rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
              Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
              Finsupp.smul_single, smul_eq_mul]
            congr 1; ring
      rw [hcomm]; congr 1; simp only [Int.cast_id]; ring
  rw [hsingle, hw, zero_smul]

/-! ### Cochains, Coboundary, Cohomology, and Cup Product for `FreeRes G` -/

def diff (F : FreeRes G) (R : Type) [CommRing R] (k : ℕ) :
    (F.B k → R) →ₗ[R] (F.B (k + 1) → R) where
  toFun φ b := evalC φ (F.dB k b)
  map_add' φ₁ φ₂ := funext fun b => by
    simp only [evalC, Pi.add_apply, mul_add]
    exact Finsupp.sum_add
  map_smul' r φ := funext fun b => by
    simp only [evalC, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def coboundaries (F : FreeRes G) (R : Type) [CommRing R] :
    ∀ k : ℕ, Submodule R (F.B k → R)
  | 0 => ⊥
  | k + 1 => LinearMap.range (F.diff R k)

abbrev Cohom (F : FreeRes G) (R : Type) [CommRing R] (k : ℕ) : Type :=
  LinearMap.ker (F.diff R k) ⧸
    Submodule.comap (LinearMap.ker (F.diff R k)).subtype (F.coboundaries R k)

def cupRaw (F : FreeRes G) (R : Type) [CommRing R] (p q : ℕ)
    (φ₁ : F.B p → R) (φ₂ : F.B q → R) : F.B (p + q) → R :=
  fun b => evalC2 φ₁ φ₂ (F.deltaB p q b)

def oneRaw (F : FreeRes G) (R : Type) [CommRing R] : F.B 0 → R :=
  fun b => (F.epsB b : R)

lemma diff_oneRaw (F : FreeRes G) (R : Type) [CommRing R] :
    F.diff R 0 (F.oneRaw R) = 0 := by
  funext b
  change evalC (fun b' => (F.epsB b' : R)) (F.dB 0 b) = 0
  have hcast : ∀ x : FreeMod G (F.B 0),
      evalC (fun b' => (F.epsB b' : R)) x = ((evalC F.epsB x : ℤ) : R) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp [evalC_zero]
    | add x₁ x₂ h₁ h₂ => simp [evalC_add, h₁, h₂]
    | single p c => cases p with | mk g b' => simp [evalC_single]
  rw [hcast, F.eps_d0 b, Int.cast_zero]

/-! ### Comparison maps `Φ`, homotopies `h`, and diagonal homotopy `H_Δ` -/

def cmpMap (F₁ F₂ : FreeRes G) : ∀ k : ℕ, F₁.B k → FreeMod G (F₂.B k)
  | 0, b => (F₁.epsB b) • F₂.eta0
  | k + 1, b => F₂.s k (liftG (cmpMap F₁ F₂ k) (F₁.dB k b))

lemma cmpMap_eps (F₁ F₂ : FreeRes G) (b : F₁.B 0) :
    F₂.eps (cmpMap F₁ F₂ 0 b) = F₁.epsB b := by
  simp [cmpMap, eps, evalC_smul_int, F₂.eps_eta0]

lemma cmpMap_comm (F₁ F₂ : FreeRes G) : ∀ (k : ℕ) (b : F₁.B (k + 1)),
    liftG (F₂.dB k) (cmpMap F₁ F₂ (k + 1) b) = liftG (cmpMap F₁ F₂ k) (F₁.dB k b)
  | 0, b => by
    change liftG (F₂.dB 0) (F₂.s 0 (liftG (cmpMap F₁ F₂ 0) (F₁.dB 0 b))) =
      liftG (cmpMap F₁ F₂ 0) (F₁.dB 0 b)
    rw [F₂.s0_hom]
    have h0 : evalC F₂.epsB (liftG (cmpMap F₁ F₂ 0) (F₁.dB 0 b)) = 0 := by
      rw [evalC_liftG]
      have : (fun b' => evalC F₂.epsB (cmpMap F₁ F₂ 0 b')) = F₁.epsB :=
        funext (cmpMap_eps F₁ F₂)
      rw [this, F₁.eps_d0 b]
    rw [h0, zero_smul, sub_zero]
  | k + 1, b => by
    change liftG (F₂.dB (k + 1)) (F₂.s (k + 1) (liftG (cmpMap F₁ F₂ (k + 1)) (F₁.dB (k + 1) b))) = _
    have hs := F₂.s_hom k (liftG (cmpMap F₁ F₂ (k + 1)) (F₁.dB (k + 1) b))
    have hkill : liftG (F₂.dB k) (liftG (cmpMap F₁ F₂ (k + 1)) (F₁.dB (k + 1) b)) = 0 := by
      rw [liftG_comp]
      have hcomm : (fun b' => liftG (F₂.dB k) (cmpMap F₁ F₂ (k + 1) b')) =
          (fun b' => liftG (cmpMap F₁ F₂ k) (F₁.dB k b')) :=
        funext (cmpMap_comm F₁ F₂ k)
      rw [hcomm, ← liftG_comp, F₁.d_d k b, liftG_zero]
    rw [hkill, map_zero, add_zero] at hs
    exact hs

def chainHom (F₁ F₂ : FreeRes G)
    (f g : ∀ k, F₁.B k → FreeMod G (F₂.B k)) :
    ∀ k : ℕ, F₁.B k → FreeMod G (F₂.B (k + 1))
  | 0, b => F₂.s 0 (f 0 b - g 0 b)
  | k + 1, b => F₂.s (k + 1) (f (k + 1) b - g (k + 1) b - liftG (chainHom F₁ F₂ f g k) (F₁.dB k b))

lemma chainHom_spec (F₁ F₂ : FreeRes G)
    (f g : ∀ k, F₁.B k → FreeMod G (F₂.B k))
    (hf0 : ∀ b, F₂.eps (f 0 b) = F₂.eps (g 0 b))
    (hf : ∀ k b, liftG (F₂.dB k) (f (k + 1) b) = liftG (f k) (F₁.dB k b))
    (hg : ∀ k b, liftG (F₂.dB k) (g (k + 1) b) = liftG (g k) (F₁.dB k b)) :
    (∀ b, liftG (F₂.dB 0) (chainHom F₁ F₂ f g 0 b) = f 0 b - g 0 b) ∧
    (∀ k b, liftG (F₂.dB (k + 1)) (chainHom F₁ F₂ f g (k + 1) b) +
      liftG (chainHom F₁ F₂ f g k) (F₁.dB k b) = f (k + 1) b - g (k + 1) b) := by
  have h0 : ∀ b, liftG (F₂.dB 0) (chainHom F₁ F₂ f g 0 b) = f 0 b - g 0 b := by
    intro b
    simp only [chainHom, F₂.s0_hom, evalC_sub]
    have : evalC F₂.epsB (f 0 b) - evalC F₂.epsB (g 0 b) = 0 := sub_eq_zero.mpr (hf0 b)
    rw [this, zero_smul, sub_zero]
  refine ⟨h0, ?_⟩
  intro k
  induction k with
  | zero =>
    intro b
    change liftG (F₂.dB 1) (F₂.s 1 (f 1 b - g 1 b - liftG (chainHom F₁ F₂ f g 0) (F₁.dB 0 b))) +
      liftG (chainHom F₁ F₂ f g 0) (F₁.dB 0 b) = f 1 b - g 1 b
    have hs := F₂.s_hom 0 (f 1 b - g 1 b - liftG (chainHom F₁ F₂ f g 0) (F₁.dB 0 b))
    have hkill :
        liftG (F₂.dB 0) (f 1 b - g 1 b - liftG (chainHom F₁ F₂ f g 0) (F₁.dB 0 b)) = 0 := by
      change F₂.dLin 0 (f 1 b - g 1 b - liftG (chainHom F₁ F₂ f g 0) (F₁.dB 0 b)) = 0
      rw [map_sub, map_sub]
      change liftG (F₂.dB 0) (f 1 b) - liftG (F₂.dB 0) (g 1 b) -
        liftG (F₂.dB 0) (liftG (chainHom F₁ F₂ f g 0) (F₁.dB 0 b)) = 0
      rw [hf 0 b, hg 0 b, liftG_comp]
      have : (fun b' => liftG (F₂.dB 0) (chainHom F₁ F₂ f g 0 b')) = fun b' => f 0 b' - g 0 b' :=
        funext h0
      rw [this, liftG_sub_fn, sub_self]
    rw [hkill, map_zero, add_zero] at hs
    rw [hs, sub_add_cancel]
  | succ k ih =>
    intro b
    change liftG (F₂.dB (k + 2)) (F₂.s (k + 2)
        (f (k + 2) b - g (k + 2) b - liftG (chainHom F₁ F₂ f g (k + 1)) (F₁.dB (k + 1) b))) +
      liftG (chainHom F₁ F₂ f g (k + 1)) (F₁.dB (k + 1) b) = f (k + 2) b - g (k + 2) b
    have hs := F₂.s_hom (k + 1)
      (f (k + 2) b - g (k + 2) b - liftG (chainHom F₁ F₂ f g (k + 1)) (F₁.dB (k + 1) b))
    have hkill : liftG (F₂.dB (k + 1))
        (f (k + 2) b - g (k + 2) b - liftG (chainHom F₁ F₂ f g (k + 1)) (F₁.dB (k + 1) b)) = 0 := by
      change F₂.dLin (k + 1) _ = 0
      rw [map_sub, map_sub]
      change liftG (F₂.dB (k + 1)) (f (k + 2) b) - liftG (F₂.dB (k + 1)) (g (k + 2) b) -
        liftG (F₂.dB (k + 1)) (liftG (chainHom F₁ F₂ f g (k + 1)) (F₁.dB (k + 1) b)) = 0
      rw [hf (k + 1) b, hg (k + 1) b, liftG_comp]
      have hih : (fun b' => liftG (F₂.dB (k + 1)) (chainHom F₁ F₂ f g (k + 1) b')) =
          fun b' => (f (k + 1) b' - g (k + 1) b') - liftG (chainHom F₁ F₂ f g k) (F₁.dB k b') :=
        funext fun b' => eq_sub_of_add_eq (ih b')
      rw [hih, liftG_sub_fn, liftG_sub_fn, ← liftG_comp, F₁.d_d k b, liftG_zero, sub_zero, sub_self]
    rw [hkill, map_zero, add_zero] at hs
    rw [hs, sub_add_cancel]

/-! ### Pullback on Cohomology and Equivalence `cohomEquiv` -/

def pullLin {F₁ F₂ : FreeRes G} (R : Type) [CommRing R]
    (f : ∀ k, F₁.B k → FreeMod G (F₂.B k)) (k : ℕ) : (F₂.B k → R) →ₗ[R] (F₁.B k → R) where
  toFun φ b := evalC φ (f k b)
  map_add' φ₁ φ₂ := funext fun b => by
    simp only [evalC, Pi.add_apply, mul_add]; exact Finsupp.sum_add
  map_smul' r φ := funext fun b => by
    simp only [evalC, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma pullLin_comm_diff {F₁ F₂ : FreeRes G} (R : Type) [CommRing R]
    (f : ∀ k, F₁.B k → FreeMod G (F₂.B k))
    (hf : ∀ k b, liftG (F₂.dB k) (f (k + 1) b) = liftG (f k) (F₁.dB k b))
    (k : ℕ) (φ : F₂.B k → R) :
    F₁.diff R k (pullLin R f k φ) = pullLin R f (k + 1) (F₂.diff R k φ) := by
  funext b
  simp only [diff, pullLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← evalC_liftG, ← evalC_liftG, hf k b]

def pullCohom {F₁ F₂ : FreeRes G} (R : Type) [CommRing R]
    (f : ∀ k, F₁.B k → FreeMod G (F₂.B k))
    (hf : ∀ k b, liftG (F₂.dB k) (f (k + 1) b) = liftG (f k) (F₁.dB k b))
    (k : ℕ) : F₂.Cohom R k →ₗ[R] F₁.Cohom R k :=
  Submodule.mapQ _ _
    { toFun := fun x => ⟨pullLin R f k x.1, by
        rw [LinearMap.mem_ker, pullLin_comm_diff R f hf, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (pullLin R f k) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (pullLin R f k) r x.1) }
    (by
      intro x hx
      rw [Submodule.mem_comap] at hx ⊢
      cases k with
      | zero =>
        simp only [coboundaries, Submodule.mem_bot] at hx ⊢
        change x.1 = 0 at hx
        change pullLin R f 0 x.1 = 0
        rw [hx, map_zero]
      | succ k =>
        simp only [coboundaries, LinearMap.mem_range] at hx ⊢
        rcases hx with ⟨ψ, hψ⟩
        change F₂.diff R k ψ = x.1 at hψ
        refine ⟨pullLin R f k ψ, ?_⟩
        change F₁.diff R k (pullLin R f k ψ) = pullLin R f (k + 1) x.1
        rw [pullLin_comm_diff R f hf, hψ])

lemma pullCohom_eq_of_hom {F₁ F₂ : FreeRes G} (R : Type) [CommRing R]
    (f g : ∀ k, F₁.B k → FreeMod G (F₂.B k))
    (hf0 : ∀ b, F₂.eps (f 0 b) = F₂.eps (g 0 b))
    (hf : ∀ k b, liftG (F₂.dB k) (f (k + 1) b) = liftG (f k) (F₁.dB k b))
    (hg : ∀ k b, liftG (F₂.dB k) (g (k + 1) b) = liftG (g k) (F₁.dB k b))
    (k : ℕ) : pullCohom R f hf k = pullCohom R g hg k := by
  have hspec := chainHom_spec F₁ F₂ f g hf0 hf hg
  apply LinearMap.ext
  intro q
  refine Quotient.inductionOn' q fun x => ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq, Submodule.mem_comap]
  cases k with
  | zero =>
    simp only [coboundaries, Submodule.mem_bot]
    change pullLin R f 0 x.1 - pullLin R g 0 x.1 = 0
    funext b
    simp only [Pi.sub_apply, Pi.zero_apply, pullLin, LinearMap.coe_mk, AddHom.coe_mk,
      ← evalC_sub, ← hspec.1 b, evalC_liftG]
    have hx : (fun b' => evalC x.1 (F₂.dB 0 b')) = 0 := LinearMap.mem_ker.mp x.2
    rw [hx]
    induction chainHom F₁ F₂ f g 0 b using Finsupp.induction_linear with
    | zero => exact evalC_zero _
    | add u₁ u₂ h₁ h₂ => rw [evalC_add, h₁, h₂, add_zero]
    | single p c => cases p with | mk g' b' => simp [evalC_single]
  | succ k =>
    simp only [coboundaries, LinearMap.mem_range]
    refine ⟨fun b' => evalC x.1 (chainHom F₁ F₂ f g k b'), ?_⟩
    change F₁.diff R k (fun b' => evalC x.1 (chainHom F₁ F₂ f g k b')) =
      pullLin R f (k + 1) x.1 - pullLin R g (k + 1) x.1
    funext b
    simp only [diff, pullLin, Pi.sub_apply, LinearMap.coe_mk, AddHom.coe_mk, ← evalC_sub,
      ← evalC_liftG]
    have h := hspec.2 k b
    have hdiff : evalC x.1 (liftG (F₂.dB (k + 1)) (chainHom F₁ F₂ f g (k + 1) b)) = 0 := by
      rw [evalC_liftG]
      have hx : (fun b' => evalC x.1 (F₂.dB (k + 1) b')) = 0 := LinearMap.mem_ker.mp x.2
      rw [hx]
      induction chainHom F₁ F₂ f g (k + 1) b using Finsupp.induction_linear with
      | zero => exact evalC_zero _
      | add u₁ u₂ h₁ h₂ => rw [evalC_add, h₁, h₂, add_zero]
      | single p c => cases p with | mk g' b' => simp [evalC_single]
    rw [← h, evalC_add, hdiff, zero_add]

def cohomEquiv (F₁ F₂ : FreeRes G) (R : Type) [CommRing R] (k : ℕ) :
    F₂.Cohom R k ≃ₗ[R] F₁.Cohom R k :=
  LinearEquiv.ofLinearMap
    (pullCohom R (cmpMap F₁ F₂) (cmpMap_comm F₁ F₂) k)
    (pullCohom R (cmpMap F₂ F₁) (cmpMap_comm F₂ F₁) k)
    (by
      have hcomp :
          (pullCohom R (cmpMap F₁ F₂) (cmpMap_comm F₁ F₂) k).comp
            (pullCohom R (cmpMap F₂ F₁) (cmpMap_comm F₂ F₁) k) =
          pullCohom R (fun m b => liftG (cmpMap F₂ F₁ m) (cmpMap F₁ F₂ m b))
            (fun m b => by
              rw [liftG_comp]
              have : (fun b' => liftG (F₁.dB m) (cmpMap F₂ F₁ (m + 1) b')) =
                  (fun b' => liftG (cmpMap F₂ F₁ m) (F₂.dB m b')) :=
                funext (cmpMap_comm F₂ F₁ m)
              rw [this, ← liftG_comp, cmpMap_comm F₁ F₂ m b, liftG_comp]) k := by
        apply LinearMap.ext; intro q
        refine Quotient.inductionOn' q fun x => ?_
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext; funext b
        simp [pullLin, evalC_liftG]
      have hid : (LinearMap.id : F₁.Cohom R k →ₗ[R] F₁.Cohom R k) =
          pullCohom (F₁ := F₁) (F₂ := F₁) R (fun m b => Finsupp.single ((1 : G), b) 1)
            (fun m b => by rw [liftG_single_one, liftG_id]) k := by
        apply LinearMap.ext; intro q
        refine Quotient.inductionOn' q fun x => ?_
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext; funext b
        simp [pullLin, evalC_single]
      rw [hcomp, hid]
      refine pullCohom_eq_of_hom R _ _ (fun b => ?_) _ _ k
      simp only [eps, evalC_liftG]
      have : (fun b' => evalC F₁.epsB (cmpMap F₂ F₁ 0 b')) = F₂.epsB :=
        funext (cmpMap_eps F₂ F₁)
      rw [this]
      change F₂.eps (cmpMap F₁ F₂ 0 b) = _
      rw [cmpMap_eps F₁ F₂ b, evalC_single, Int.cast_one, one_mul])
    (by
      have hcomp :
          (pullCohom R (cmpMap F₂ F₁) (cmpMap_comm F₂ F₁) k).comp
            (pullCohom R (cmpMap F₁ F₂) (cmpMap_comm F₁ F₂) k) =
          pullCohom R (fun m b => liftG (cmpMap F₁ F₂ m) (cmpMap F₂ F₁ m b))
            (fun m b => by
              rw [liftG_comp]
              have : (fun b' => liftG (F₂.dB m) (cmpMap F₁ F₂ (m + 1) b')) =
                  (fun b' => liftG (cmpMap F₁ F₂ m) (F₁.dB m b')) :=
                funext (cmpMap_comm F₁ F₂ m)
              rw [this, ← liftG_comp, cmpMap_comm F₂ F₁ m b, liftG_comp]) k := by
        apply LinearMap.ext; intro q
        refine Quotient.inductionOn' q fun x => ?_
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext; funext b
        simp [pullLin, evalC_liftG]
      have hid : (LinearMap.id : F₂.Cohom R k →ₗ[R] F₂.Cohom R k) =
          pullCohom (F₁ := F₂) (F₂ := F₂) R (fun m b => Finsupp.single ((1 : G), b) 1)
            (fun m b => by rw [liftG_single_one, liftG_id]) k := by
        apply LinearMap.ext; intro q
        refine Quotient.inductionOn' q fun x => ?_
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext; funext b
        simp [pullLin, evalC_single]
      rw [hcomp, hid]
      refine pullCohom_eq_of_hom R _ _ (fun b => ?_) _ _ k
      simp only [eps, evalC_liftG]
      have : (fun b' => evalC F₂.epsB (cmpMap F₁ F₂ 0 b')) = F₁.epsB :=
        funext (cmpMap_eps F₁ F₂)
      rw [this]
      change F₁.eps (cmpMap F₂ F₁ 0 b) = _
      rw [cmpMap_eps F₂ F₁ b, evalC_single, Int.cast_one, one_mul])

lemma cohomEquiv_one (F₁ F₂ : FreeRes G) (R : Type) [CommRing R]
    (h1 : F₂.diff R 0 (F₂.oneRaw R) = 0) (h1' : F₁.diff R 0 (F₁.oneRaw R) = 0) :
    cohomEquiv F₁ F₂ R 0 (Submodule.Quotient.mk ⟨F₂.oneRaw R, h1⟩) =
      Submodule.Quotient.mk ⟨F₁.oneRaw R, h1'⟩ := by
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext; funext b
  simp only [pullLin, LinearMap.coe_mk, AddHom.coe_mk, oneRaw, cmpMap, evalC_smul_int]
  change ((F₁.epsB b : ℤ) : R) * evalC (fun b' => (F₂.epsB b' : R)) F₂.eta0 = ((F₁.epsB b : ℤ) : R)
  have hcast : ∀ x : FreeMod G (F₂.B 0),
      evalC (fun b' => (F₂.epsB b' : R)) x = ((evalC F₂.epsB x : ℤ) : R) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp [evalC_zero]
    | add x₁ x₂ h₁ h₂ => simp [evalC_add, h₁, h₂]
    | single p c => cases p with | mk g b' => simp [evalC_single]
  rw [hcast, F₂.eps_eta0, Int.cast_one, mul_one]

/-! ### Diagonal homotopy `diagHom` and Cup-Product Invariance -/

def tensorCmp (F₁ F₂ : FreeRes G) (p q : ℕ) (w : FreeMod2 G (F₁.B p) (F₁.B q)) :
    FreeMod2 G (F₂.B p) (F₂.B q) :=
  mapLeft2 (liftGLin (cmpMap F₁ F₂ p)) (mapRight2 (liftGLin (cmpMap F₁ F₂ q)) w)

lemma tensorCmp_sub (F₁ F₂ : FreeRes G) (p q : ℕ) (w₁ w₂ : FreeMod2 G (F₁.B p) (F₁.B q)) :
    tensorCmp F₁ F₂ p q (w₁ - w₂) = tensorCmp F₁ F₂ p q w₁ - tensorCmp F₁ F₂ p q w₂ := by
  simp [tensorCmp, mapRight2_sub, mapLeft2_sub]

lemma d_left_tensorCmp (F₁ F₂ : FreeRes G) (p q : ℕ) (w : FreeMod2 G (F₁.B (p + 1)) (F₁.B q)) :
    mapLeft2 (F₂.dLin p) (tensorCmp F₁ F₂ (p + 1) q w) =
      tensorCmp F₁ F₂ p q (mapLeft2 (F₁.dLin p) w) := by
  simp only [tensorCmp, mapLeft2_comp]
  have hcomp : (F₂.dLin p).comp (liftGLin (cmpMap F₁ F₂ (p + 1))) =
      (liftGLin (cmpMap F₁ F₂ p)).comp (F₁.dLin p) := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, dLin, liftGLin, LinearMap.coe_mk, AddHom.coe_mk, liftG_comp]
    congr 1; exact funext (cmpMap_comm F₁ F₂ p)
  rw [hcomp, ← mapLeft2_comp, mapLeft2_mapRight2_comm]

lemma d_right_tensorCmp (F₁ F₂ : FreeRes G) (p q : ℕ) (w : FreeMod2 G (F₁.B p) (F₁.B (q + 1))) :
    mapRight2 (F₂.dLin q) (tensorCmp F₁ F₂ p (q + 1) w) =
      tensorCmp F₁ F₂ p q (mapRight2 (F₁.dLin q) w) := by
  simp only [tensorCmp, ← mapLeft2_mapRight2_comm, mapRight2_comp]
  have hcomp : (F₂.dLin q).comp (liftGLin (cmpMap F₁ F₂ (q + 1))) =
      (liftGLin (cmpMap F₁ F₂ q)).comp (F₁.dLin q) := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, dLin, liftGLin, LinearMap.coe_mk, AddHom.coe_mk, liftG_comp]
    congr 1; exact funext (cmpMap_comm F₁ F₂ q)
  rw [hcomp, ← mapRight2_comp]

/-- Error `D_{p,q}(b) = (Φ ⊗ Φ)(Δ₁ b) - Δ₂(Φ b)` for `b : F₁.B (p + q)`. -/
def diagErr (F₁ F₂ : FreeRes G) (p q : ℕ) (b : F₁.B (p + q)) :
    FreeMod2 G (F₂.B p) (F₂.B q) :=
  tensorCmp F₁ F₂ p q (F₁.deltaB p q b) - liftG2 (F₂.deltaB p q) (cmpMap F₁ F₂ (p + q) b)

lemma d_diagErr (F₁ F₂ : FreeRes G) (p q : ℕ) (b : F₁.B (p + q + 1)) :
    mapLeft2 (F₂.dLin p) (diagErr F₁ F₂ (p + 1) q (F₁.castB (by omega) b)) +
      ((-1 : ℤ) ^ p) • mapRight2 (F₂.dLin q) (diagErr F₁ F₂ p (q + 1) b) =
    liftG2 (diagErr F₁ F₂ p q) (F₁.dB (p + q) b) := by
  have h1 : tensorCmp F₁ F₂ p q
      (mapLeft2 (F₁.dLin p) (F₁.deltaB (p + 1) q (F₁.castB (by omega) b))) +
      ((-1 : ℤ) ^ p) • tensorCmp F₁ F₂ p q (mapRight2 (F₁.dLin q) (F₁.deltaB p (q + 1) b)) =
      liftG2 (fun b' => tensorCmp F₁ F₂ p q (F₁.deltaB p q b')) (F₁.dB (p + q) b) := by
    have hsm :
        ((-1 : ℤ) ^ p) • tensorCmp F₁ F₂ p q (mapRight2 (F₁.dLin q) (F₁.deltaB p (q + 1) b)) =
        tensorCmp F₁ F₂ p q (((-1 : ℤ) ^ p) • mapRight2 (F₁.dLin q) (F₁.deltaB p (q + 1) b)) := by
      simp [tensorCmp, mapLeft2_smul, mapRight2_smul]
    rw [hsm]
    have hadd : ∀ u v : FreeMod2 G (F₁.B p) (F₁.B q),
        tensorCmp F₁ F₂ p q u + tensorCmp F₁ F₂ p q v = tensorCmp F₁ F₂ p q (u + v) := by
      intro u v; simp [tensorCmp, mapRight2_add, mapLeft2_add]
    rw [hadd]
    have hdd := F₁.d_delta p q b
    change mapLeft2 (F₁.dLin p) (F₁.deltaB (p + 1) q (F₁.castB (by omega) b)) +
      ((-1 : ℤ) ^ p) • mapRight2 (F₁.dLin q) (F₁.deltaB p (q + 1) b) =
      liftG2 (F₁.deltaB p q) (F₁.dB (p + q) b) at hdd
    rw [hdd]
    simp only [tensorCmp, mapRight2_liftG_liftG2, mapLeft2_liftG_liftG2]
  have h2 :
      liftG2 (fun b' => mapLeft2 (liftGLin (F₂.dB p)) (F₂.deltaB (p + 1) q b'))
        (cmpMap F₁ F₂ (p + 1 + q) (F₁.castB (by omega) b)) +
      ((-1 : ℤ) ^ p) • liftG2 (fun b' => mapRight2 (liftGLin (F₂.dB q)) (F₂.deltaB p (q + 1) b'))
        (cmpMap F₁ F₂ (p + (q + 1)) b) =
      liftG2 (fun b' => liftG2 (F₂.deltaB p q) (cmpMap F₁ F₂ (p + q) b')) (F₁.dB (p + q) b) := by
    have hcast_cmp : ∀ {n m : ℕ} (h : n = m) (f : F₂.B m → FreeMod2 G (F₂.B p) (F₂.B q))
        (b' : F₁.B n),
        liftG2 f (cmpMap F₁ F₂ m (F₁.castB h b')) =
        liftG2 (fun x => f (F₂.castB h x)) (cmpMap F₁ F₂ n b') := by
      intro n m h f b'; subst h; rfl
    rw [hcast_cmp (by omega), ← liftG2_smul_fn]
    have heq_add :
        liftG2 (fun x =>
            mapLeft2 (liftGLin (F₂.dB p)) (F₂.deltaB (p + 1) q (F₂.castB (by omega) x)))
          (cmpMap F₁ F₂ (p + q + 1) b) +
        liftG2 (fun x => ((-1 : ℤ) ^ p) • mapRight2 (liftGLin (F₂.dB q)) (F₂.deltaB p (q + 1) x))
          (cmpMap F₁ F₂ (p + q + 1) b) =
        liftG2 (fun x =>
          mapLeft2 (liftGLin (F₂.dB p)) (F₂.deltaB (p + 1) q (F₂.castB (by omega) x)) +
          ((-1 : ℤ) ^ p) • mapRight2 (liftGLin (F₂.dB q)) (F₂.deltaB p (q + 1) x))
          (cmpMap F₁ F₂ (p + q + 1) b) := (liftG2_add_fn _ _ _).symm
    change liftG2 (fun x =>
        mapLeft2 (liftGLin (F₂.dB p)) (F₂.deltaB (p + 1) q (F₂.castB (by omega) x)))
        (cmpMap F₁ F₂ (p + q + 1) b) +
      liftG2 (fun x => ((-1 : ℤ) ^ p) • mapRight2 (liftGLin (F₂.dB q)) (F₂.deltaB p (q + 1) x))
        (cmpMap F₁ F₂ (p + q + 1) b) = _
    rw [heq_add]
    have hd : (fun b' =>
        mapLeft2 (liftGLin (F₂.dB p)) (F₂.deltaB (p + 1) q (F₂.castB (by omega) b')) +
        ((-1 : ℤ) ^ p) • mapRight2 (liftGLin (F₂.dB q)) (F₂.deltaB p (q + 1) b')) =
        fun b' => liftG2 (F₂.deltaB p q) (F₂.dB (p + q) b') := funext (F₂.d_delta p q)
    rw [hd, ← liftG2_comp (F₂.deltaB p q) (F₂.dB (p + q)),
      cmpMap_comm F₁ F₂ (p + q) b, liftG2_comp]
  simp only [diagErr, mapLeft2_sub, mapRight2_sub, d_left_tensorCmp, d_right_tensorCmp, smul_sub]
  simp only [dLin, mapLeft2_liftG_liftG2, mapRight2_liftG_liftG2] at *
  have hL :
      (tensorCmp F₁ F₂ p q
          (mapLeft2 (liftGLin (F₁.dB p)) (F₁.deltaB (p + 1) q (F₁.castB (by omega) b))) -
        liftG2 (fun b' => mapLeft2 (liftGLin (F₂.dB p)) (F₂.deltaB (p + 1) q b'))
          (cmpMap F₁ F₂ (p + 1 + q) (F₁.castB (by omega) b))) +
      (((-1 : ℤ) ^ p) •
          tensorCmp F₁ F₂ p q (mapRight2 (liftGLin (F₁.dB q)) (F₁.deltaB p (q + 1) b)) -
        ((-1 : ℤ) ^ p) • liftG2 (fun b' => mapRight2 (liftGLin (F₂.dB q)) (F₂.deltaB p (q + 1) b'))
          (cmpMap F₁ F₂ (p + (q + 1)) b)) =
      (tensorCmp F₁ F₂ p q
          (mapLeft2 (liftGLin (F₁.dB p)) (F₁.deltaB (p + 1) q (F₁.castB (by omega) b))) +
        ((-1 : ℤ) ^ p) •
          tensorCmp F₁ F₂ p q (mapRight2 (liftGLin (F₁.dB q)) (F₁.deltaB p (q + 1) b))) -
      (liftG2 (fun b' => mapLeft2 (liftGLin (F₂.dB p)) (F₂.deltaB (p + 1) q b'))
          (cmpMap F₁ F₂ (p + 1 + q) (F₁.castB (by omega) b)) +
        ((-1 : ℤ) ^ p) • liftG2 (fun b' => mapRight2 (liftGLin (F₂.dB q)) (F₂.deltaB p (q + 1) b'))
          (cmpMap F₁ F₂ (p + (q + 1)) b)) := by abel
  rw [hL, h1, h2, ← liftG2_sub_fn]; rfl

lemma eps_diagErr00 (F₁ F₂ : FreeRes G) (b : F₁.B 0) :
    evalC2 F₂.epsB F₂.epsB (diagErr F₁ F₂ 0 0 b) = 0 := by
  simp only [diagErr, evalC2_sub, tensorCmp, evalC2_mapLeft2, evalC2_mapRight2, evalC2_liftG2]
  have heps : (fun b' => evalC F₂.epsB (cmpMap F₁ F₂ 0 b')) = F₁.epsB :=
    funext (cmpMap_eps F₁ F₂)
  have hd00 : (fun b' => evalC2 F₂.epsB F₂.epsB (F₂.deltaB 0 0 b')) = F₂.epsB :=
    funext F₂.eps_delta00
  rw [heps, hd00, F₁.eps_delta00 b]
  exact sub_eq_zero.mpr (cmpMap_eps F₁ F₂ b).symm

/-- Total contracting homotopy on `F₂ ⊗ F₂` applied to a total cycle family `w`. -/
def tensorS (F₂ : FreeRes G) (n : ℕ)
    (w : ∀ p q, p + q = n → FreeMod2 G (F₂.B p) (F₂.B q))
    (p q : ℕ) (hpq : p + q = n + 1) : FreeMod2 G (F₂.B p) (F₂.B q) :=
  match p, q, hpq with
  | a + 1, q, hpq => mapLeft2 (F₂.s a) (w a q (by omega))
  | 0, b + 1, hpq => mapLeft2 F₂.augProj (mapRight2 (F₂.s b) (w 0 b (by omega)))
  | 0, 0, hpq => by omega

lemma d_tensorS (F₂ : FreeRes G) (n : ℕ)
    (w : ∀ p q, p + q = n → FreeMod2 G (F₂.B p) (F₂.B q))
    (h0 : ∀ hn : n = 0, evalC2 F₂.epsB F₂.epsB (w 0 0 (by omega)) = 0)
    (hcyc : ∀ p q (h : p + q + 1 = n),
      mapLeft2 (F₂.dLin p) (w (p + 1) q (by omega)) +
        ((-1 : ℤ) ^ p) • mapRight2 (F₂.dLin q) (w p (q + 1) (by omega)) = 0)
    (p q : ℕ) (hpq : p + q = n) :
    mapLeft2 (F₂.dLin p) (tensorS F₂ n w (p + 1) q (by omega)) +
      ((-1 : ℤ) ^ p) • mapRight2 (F₂.dLin q) (tensorS F₂ n w p (q + 1) (by omega)) =
    w p q hpq := by
  cases p with
  | zero =>
    simp only [tensorS, pow_zero, one_smul, mapLeft2_comp, F₂.dLin0_comp_s0, mapLeft2_sub_fn,
      mapLeft2_id, mapLeft2_mapRight2_comm, mapRight2_comp]
    cases q with
    | zero =>
      rw [F₂.dLin0_comp_s0, mapRight2_sub_fn, mapRight2_id]
      have hzero : mapRight2 F₂.augProj (mapLeft2 F₂.augProj (w 0 0 hpq)) = 0 := by
        rw [← mapLeft2_mapRight2_comm]
        exact F₂.mapLeft2_augProj_mapRight2_augProj _ (h0 (by omega))
      rw [hzero, sub_zero, sub_add_cancel]
    | succ q' =>
      have hs : (F₂.dLin (q' + 1)).comp (F₂.s (q' + 1)) =
          LinearMap.id - (F₂.s q').comp (F₂.dLin q') :=
        eq_sub_of_add_eq (F₂.dLin_comp_s_add_s_comp_dLin q')
      rw [hs, mapRight2_sub_fn, mapRight2_id, ← mapRight2_comp, ← mapLeft2_mapRight2_comm]
      have hkill : mapLeft2 F₂.augProj (mapRight2 (F₂.dLin q') (w 0 (q' + 1) hpq)) = 0 := by
        have hc := hcyc 0 q' (by omega)
        simp only [pow_zero, one_smul] at hc
        have heq : mapRight2 (F₂.dLin q') (w 0 (q' + 1) hpq) =
            -mapLeft2 (F₂.dLin 0) (w 1 q' (by omega)) := eq_neg_of_add_eq_zero_right hc
        rw [heq]
        have hneg : mapLeft2 F₂.augProj (-mapLeft2 (F₂.dLin 0) (w 1 q' (by omega))) =
            (-1 : ℤ) • mapLeft2 F₂.augProj (mapLeft2 (F₂.dLin 0) (w 1 q' (by omega))) := by
          simpa using mapLeft2_smul F₂.augProj (-1) (mapLeft2 (F₂.dLin 0) (w 1 q' (by omega)))
        rw [hneg, mapLeft2_comp, F₂.augProj_comp_dLin0, mapLeft2_zero_fn, smul_zero]
      rw [hkill, mapRight2_zero, sub_zero, sub_add_cancel]
  | succ p' =>
    simp only [tensorS, mapLeft2_comp]
    have hs : (F₂.dLin (p' + 1)).comp (F₂.s (p' + 1)) =
        LinearMap.id - (F₂.s p').comp (F₂.dLin p') :=
      eq_sub_of_add_eq (F₂.dLin_comp_s_add_s_comp_dLin p')
    rw [hs, mapLeft2_sub_fn, mapLeft2_id, ← mapLeft2_comp, ← mapLeft2_mapRight2_comm,
      ← mapLeft2_smul]
    have hc := hcyc p' q (by omega)
    have heq : ((-1 : ℤ) ^ (p' + 1)) • mapRight2 (F₂.dLin q) (w p' (q + 1) (by omega)) =
        mapLeft2 (F₂.dLin p') (w (p' + 1) q hpq) := by
      rw [pow_succ, mul_neg, mul_one, neg_smul]
      exact (eq_neg_of_add_eq_zero_left hc).symm
    rw [heq, sub_add_cancel]

/-- Recursive diagonal homotopy `H_Δ` between `(Φ ⊗ Φ) ∘ Δ₁` and `Δ₂ ∘ Φ`. -/
def diagHom (F₁ F₂ : FreeRes G) :
    ∀ (n : ℕ), F₁.B n → ∀ (p q : ℕ), p + q = n + 1 → FreeMod2 G (F₂.B p) (F₂.B q)
  | 0, b =>
      tensorS F₂ 0 (fun p q hpq => diagErr F₁ F₂ p q (F₁.castB (by omega) b))
  | n + 1, b =>
      tensorS F₂ (n + 1)
        (fun p q hpq =>
          diagErr F₁ F₂ p q (F₁.castB (by omega) b) -
            liftG2 (fun b' => diagHom F₁ F₂ n b' p q hpq) (F₁.dB n b))

lemma diagHom_spec (F₁ F₂ : FreeRes G) :
    (∀ (b : F₁.B 0),
      mapLeft2 (F₂.dLin 0) (diagHom F₁ F₂ 0 b 1 0 rfl) +
        mapRight2 (F₂.dLin 0) (diagHom F₁ F₂ 0 b 0 1 rfl) =
      diagErr F₁ F₂ 0 0 b) ∧
    (∀ (n : ℕ) (b : F₁.B (n + 1)) (p q : ℕ) (hpq : p + q = n + 1),
      mapLeft2 (F₂.dLin p) (diagHom F₁ F₂ (n + 1) b (p + 1) q (by omega)) +
        ((-1 : ℤ) ^ p) • mapRight2 (F₂.dLin q) (diagHom F₁ F₂ (n + 1) b p (q + 1) (by omega)) +
        liftG2 (fun b' => diagHom F₁ F₂ n b' p q hpq) (F₁.dB n b) =
      diagErr F₁ F₂ p q (F₁.castB (by omega) b)) := by
  have h0 : ∀ (b : F₁.B 0),
      mapLeft2 (F₂.dLin 0) (diagHom F₁ F₂ 0 b 1 0 rfl) +
        mapRight2 (F₂.dLin 0) (diagHom F₁ F₂ 0 b 0 1 rfl) =
      diagErr F₁ F₂ 0 0 b := by
    intro b
    have hs := d_tensorS F₂ 0
      (fun p q hpq => diagErr F₁ F₂ p q (F₁.castB (by omega) b))
      (fun _ => eps_diagErr00 F₁ F₂ b)
      (fun _ _ h => by omega) 0 0 rfl
    simpa [diagHom, castB] using hs
  refine ⟨h0, ?_⟩
  intro n
  induction n with
  | zero =>
    intro b p q hpq
    have hs := d_tensorS F₂ 1
      (fun p' q' hpq' =>
        diagErr F₁ F₂ p' q' (F₁.castB (by omega) b) -
          liftG2 (fun b' => diagHom F₁ F₂ 0 b' p' q' hpq') (F₁.dB 0 b))
      (fun h => by omega)
      (fun p' q' h => by
        have hp0 : p' = 0 := by omega
        have hq0 : q' = 0 := by omega
        subst hp0; subst hq0
        simp only [pow_zero, one_smul, mapLeft2_sub, mapRight2_sub, dLin,
          mapLeft2_liftG_liftG2, mapRight2_liftG_liftG2]
        have hd := d_diagErr F₁ F₂ 0 0 b
        simp only [pow_zero, one_smul, dLin] at hd
        have hcomb :
            (mapLeft2 (liftGLin (F₂.dB 0)) (diagErr F₁ F₂ 1 0 (F₁.castB (by omega) b)) -
              liftG2 (fun b' => mapLeft2 (liftGLin (F₂.dB 0)) (diagHom F₁ F₂ 0 b' 1 0 rfl))
                (F₁.dB 0 b)) +
            (mapRight2 (liftGLin (F₂.dB 0)) (diagErr F₁ F₂ 0 1 b) -
              liftG2 (fun b' => mapRight2 (liftGLin (F₂.dB 0)) (diagHom F₁ F₂ 0 b' 0 1 rfl))
                (F₁.dB 0 b)) =
            (mapLeft2 (liftGLin (F₂.dB 0)) (diagErr F₁ F₂ 1 0 (F₁.castB (by omega) b)) +
              mapRight2 (liftGLin (F₂.dB 0)) (diagErr F₁ F₂ 0 1 b)) -
            liftG2 (fun b' => mapLeft2 (liftGLin (F₂.dB 0)) (diagHom F₁ F₂ 0 b' 1 0 rfl) +
              mapRight2 (liftGLin (F₂.dB 0)) (diagHom F₁ F₂ 0 b' 0 1 rfl)) (F₁.dB 0 b) := by
          rw [liftG2_add_fn]; abel
        change (mapLeft2 (liftGLin (F₂.dB 0)) (diagErr F₁ F₂ 1 0 (F₁.castB (by omega) b)) -
              liftG2 (fun b' => mapLeft2 (liftGLin (F₂.dB 0)) (diagHom F₁ F₂ 0 b' 1 0 rfl))
                (F₁.dB 0 b)) +
            (mapRight2 (liftGLin (F₂.dB 0)) (diagErr F₁ F₂ 0 1 b) -
              liftG2 (fun b' => mapRight2 (liftGLin (F₂.dB 0)) (diagHom F₁ F₂ 0 b' 0 1 rfl))
                (F₁.dB 0 b)) = 0
        rw [hcomb, hd]
        have hh0 : (fun b' => mapLeft2 (liftGLin (F₂.dB 0)) (diagHom F₁ F₂ 0 b' 1 0 rfl) +
            mapRight2 (liftGLin (F₂.dB 0)) (diagHom F₁ F₂ 0 b' 0 1 rfl)) = diagErr F₁ F₂ 0 0 :=
          funext h0
        rw [hh0, sub_self]) p q hpq
    change mapLeft2 (F₂.dLin p) (diagHom F₁ F₂ 1 b (p + 1) q (by omega)) +
      ((-1 : ℤ) ^ p) • mapRight2 (F₂.dLin q) (diagHom F₁ F₂ 1 b p (q + 1) (by omega)) =
      diagErr F₁ F₂ p q (F₁.castB (by omega) b) -
        liftG2 (fun b' => diagHom F₁ F₂ 0 b' p q hpq) (F₁.dB 0 b) at hs
    rw [hs, sub_add_cancel]
  | succ n ih =>
    intro b p q hpq
    have hs := d_tensorS F₂ (n + 2)
      (fun p' q' hpq' =>
        diagErr F₁ F₂ p' q' (F₁.castB (by omega) b) -
          liftG2 (fun b' => diagHom F₁ F₂ (n + 1) b' p' q' hpq') (F₁.dB (n + 1) b))
      (fun h => by omega)
      (fun p' q' h => by
        simp only [mapLeft2_sub, mapRight2_sub, smul_sub, dLin,
          mapLeft2_liftG_liftG2, mapRight2_liftG_liftG2]
        have hcomb :
            (mapLeft2 (liftGLin (F₂.dB p'))
                (diagErr F₁ F₂ (p' + 1) q' (F₁.castB (by omega) b)) -
              liftG2 (fun b' => mapLeft2 (liftGLin (F₂.dB p'))
                (diagHom F₁ F₂ (n + 1) b' (p' + 1) q' (by omega))) (F₁.dB (n + 1) b)) +
            (((-1 : ℤ) ^ p') • mapRight2 (liftGLin (F₂.dB q'))
                (diagErr F₁ F₂ p' (q' + 1) (F₁.castB (by omega) b)) -
              ((-1 : ℤ) ^ p') • liftG2 (fun b' => mapRight2 (liftGLin (F₂.dB q'))
                (diagHom F₁ F₂ (n + 1) b' p' (q' + 1) (by omega))) (F₁.dB (n + 1) b)) =
            (mapLeft2 (liftGLin (F₂.dB p'))
                (diagErr F₁ F₂ (p' + 1) q' (F₁.castB (by omega) b)) +
              ((-1 : ℤ) ^ p') • mapRight2 (liftGLin (F₂.dB q'))
                (diagErr F₁ F₂ p' (q' + 1) (F₁.castB (by omega) b))) -
            liftG2 (fun b' =>
              mapLeft2 (liftGLin (F₂.dB p')) (diagHom F₁ F₂ (n + 1) b' (p' + 1) q' (by omega)) +
              ((-1 : ℤ) ^ p') • mapRight2 (liftGLin (F₂.dB q'))
                (diagHom F₁ F₂ (n + 1) b' p' (q' + 1) (by omega))) (F₁.dB (n + 1) b) := by
          rw [liftG2_add_fn, liftG2_smul_fn]; abel
        rw [hcomb]
        have hih : (fun b' =>
            mapLeft2 (liftGLin (F₂.dB p')) (diagHom F₁ F₂ (n + 1) b' (p' + 1) q' (by omega)) +
            ((-1 : ℤ) ^ p') • mapRight2 (liftGLin (F₂.dB q'))
              (diagHom F₁ F₂ (n + 1) b' p' (q' + 1) (by omega))) =
            fun b' => diagErr F₁ F₂ p' q' (F₁.castB (by omega) b') -
              liftG2 (fun b'' => diagHom F₁ F₂ n b'' p' q' (by omega)) (F₁.dB n b') :=
          funext fun b' => eq_sub_of_add_eq (ih b' p' q' (by omega))
        rw [hih, liftG2_sub_fn, ← liftG2_comp, F₁.d_d n b, liftG2_zero, sub_zero]
        have hcast_d : ∀ {m : ℕ} (hm : p' + q' = m) (x : F₁.B (m + 1)),
            mapLeft2 (liftGLin (F₂.dB p')) (diagErr F₁ F₂ (p' + 1) q' (F₁.castB (by omega) x)) +
              ((-1 : ℤ) ^ p') • mapRight2 (liftGLin (F₂.dB q'))
                (diagErr F₁ F₂ p' (q' + 1) (F₁.castB (by omega) x)) -
              liftG2 (fun b' => diagErr F₁ F₂ p' q' (F₁.castB hm.symm b')) (F₁.dB m x) = 0 := by
          intro m hm x
          subst hm
          exact sub_eq_zero.mpr (d_diagErr F₁ F₂ p' q' x)
        exact hcast_d (m := n + 1) (by omega) b) p q hpq
    change mapLeft2 (F₂.dLin p) (diagHom F₁ F₂ (n + 2) b (p + 1) q (by omega)) +
      ((-1 : ℤ) ^ p) • mapRight2 (F₂.dLin q) (diagHom F₁ F₂ (n + 2) b p (q + 1) (by omega)) =
      diagErr F₁ F₂ p q (F₁.castB (by omega) b) -
        liftG2 (fun b' => diagHom F₁ F₂ (n + 1) b' p q hpq) (F₁.dB (n + 1) b) at hs
    rw [hs, sub_add_cancel]

lemma cohomEquiv_cup (F₁ F₂ : FreeRes G) (R : Type) [CommRing R]
    (p q : ℕ) (x : F₂.B p → R) (y : F₂.B q → R)
    (hx : F₂.diff R p x = 0) (hy : F₂.diff R q y = 0)
    (hxy2 : F₂.diff R (p + q) (F₂.cupRaw R p q x y) = 0)
    (hxy1 : F₁.diff R (p + q) (F₁.cupRaw R p q (pullLin R (cmpMap F₁ F₂) p x)
      (pullLin R (cmpMap F₁ F₂) q y)) = 0) :
    cohomEquiv F₁ F₂ R (p + q) (Submodule.Quotient.mk ⟨F₂.cupRaw R p q x y, hxy2⟩) =
      Submodule.Quotient.mk ⟨F₁.cupRaw R p q (pullLin R (cmpMap F₁ F₂) p x)
        (pullLin R (cmpMap F₁ F₂) q y), hxy1⟩ := by
  have hspec := diagHom_spec F₁ F₂
  have hkillL : ∀ w : FreeMod2 G (F₂.B (p + 1)) (F₂.B q),
      evalC2 x y (mapLeft2 (F₂.dLin p) w) = 0 := by
    intro w
    rw [dLin, evalC2_mapLeft2]
    have hx' : (fun b' => evalC x (F₂.dB p b')) = 0 := hx
    rw [hx']
    induction w using Finsupp.induction_linear with
    | zero => exact evalC2_zero _ _
    | add w₁ w₂ h₁ h₂ => rw [evalC2_add, h₁, h₂, add_zero]
    | single p' c => rcases p' with ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [evalC2_single]
  have hkillR : ∀ w : FreeMod2 G (F₂.B p) (F₂.B (q + 1)),
      evalC2 x y (mapRight2 (F₂.dLin q) w) = 0 := by
    intro w
    rw [dLin, evalC2_mapRight2]
    have hy' : (fun b' => evalC y (F₂.dB q b')) = 0 := hy
    rw [hy']
    induction w using Finsupp.induction_linear with
    | zero => exact evalC2_zero _ _
    | add w₁ w₂ h₁ h₂ => rw [evalC2_add, h₁, h₂, add_zero]
    | single p' c => rcases p' with ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [evalC2_single]
  have herr : ∀ b : F₁.B (p + q),
      F₁.cupRaw R p q (pullLin R (cmpMap F₁ F₂) p x) (pullLin R (cmpMap F₁ F₂) q y) b -
        pullLin R (cmpMap F₁ F₂) (p + q) (F₂.cupRaw R p q x y) b =
      evalC2 x y (diagErr F₁ F₂ p q b) := by
    intro b
    simp only [diagErr, evalC2_sub, tensorCmp, evalC2_mapLeft2, evalC2_mapRight2,
      evalC2_liftG2, cupRaw, pullLin, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq, Submodule.mem_comap]
  have hgen : ∀ (n : ℕ) (hn : p + q = n) (u : F₁.B n → R),
      (∀ b : F₁.B n, u b = -evalC2 x y (diagErr F₁ F₂ p q (F₁.castB hn.symm b))) →
      u ∈ F₁.coboundaries R n := by
    intro n hn u hu
    cases n with
    | zero =>
      have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst hp0; subst hq0
      simp only [coboundaries, Submodule.mem_bot]
      funext b
      rw [hu b]; dsimp only [FreeRes.castB]
      rw [← hspec.1 b, evalC2_add, hkillL, hkillR, add_zero, neg_zero]; rfl
    | succ m =>
      simp only [coboundaries, LinearMap.mem_range]
      refine ⟨fun b' => -evalC2 x y (diagHom F₁ F₂ m b' p q hn), ?_⟩
      funext b
      rw [hu b]
      change evalC (fun b' => -evalC2 x y (diagHom F₁ F₂ m b' p q hn)) (F₁.dB m b) = _
      have hneg : evalC (fun b' => -evalC2 x y (diagHom F₁ F₂ m b' p q hn)) (F₁.dB m b) =
          -evalC (fun b' => evalC2 x y (diagHom F₁ F₂ m b' p q hn)) (F₁.dB m b) := by
        have : (fun b' => -evalC2 x y (diagHom F₁ F₂ m b' p q hn)) =
            (-1 : R) • (fun b' => evalC2 x y (diagHom F₁ F₂ m b' p q hn)) := by
          funext b'; simp
        rw [this]
        change F₁.diff R m ((-1 : R) • _) b = _
        rw [map_smul]; simp [diff]
      rw [hneg, ← evalC2_liftG2]
      have hs := congrArg (evalC2 x y) (hspec.2 m b p q hn)
      rw [evalC2_add, evalC2_add, evalC2_smul_int, hkillL, hkillR, mul_zero, add_zero, zero_add]
        at hs
      rw [hs]
  exact hgen (p + q) rfl _ (fun b => by
    change pullLin R (cmpMap F₁ F₂) (p + q) (F₂.cupRaw R p q x y) b -
      F₁.cupRaw R p q (pullLin R (cmpMap F₁ F₂) p x) (pullLin R (cmpMap F₁ F₂) q y) b = _
    dsimp only [FreeRes.castB]
    rw [← herr b]; ring)

end FreeRes

/-! ### Standard Inhomogeneous Bar Resolution `BarRes G` -/

def barFaceG {G : Type} [Group G] {k : ℕ} (i : Fin (k + 2)) (xs : Fin (k + 1) → G) : Fin k → G :=
  fun j =>
    if j.val + 1 < i.val then xs j.castSucc
    else if j.val + 1 = i.val then xs j.castSucc * xs j.succ
    else xs j.succ

def prodPrefix {G : Type} [Group G] : ∀ (p : ℕ) {q : ℕ}, (Fin (p + q) → G) → G
  | 0, _, _ => 1
  | p + 1, q, xs => xs 0 * prodPrefix p (q := q) (fun i => xs (Fin.cast (by omega) i.succ))

lemma prodPrefix_castAdd {G : Type} [Group G] : ∀ (p q : ℕ) (xs : Fin (p + q) → G),
    prodPrefix p (q := q) xs = prodPrefix p (q := 0) (fun i => xs (Fin.castAdd q i))
  | 0, _, _ => rfl
  | p + 1, q, xs => by
    simp only [prodPrefix]
    congr 1
    exact prodPrefix_castAdd p q (fun i => xs (Fin.cast (by omega) i.succ))

lemma prodPrefix_succ {G : Type} [Group G] : ∀ (p q : ℕ) (xs : Fin (p + 1 + q) → G),
    prodPrefix (p + 1) (q := q) xs =
      prodPrefix p (q := q + 1) (fun i => xs (Fin.cast (by omega) i)) * xs ⟨p, by omega⟩
  | 0, q, xs => by
    simp only [prodPrefix, mul_one, one_mul]; rfl
  | p + 1, q, xs => by
    change xs 0 * prodPrefix (p + 1) (q := q) (fun i => xs (Fin.cast (by omega) i.succ)) =
      (xs 0 * prodPrefix p (q := q + 1)
        (fun i => xs (Fin.cast (by omega) (Fin.cast (by omega) i.succ)))) * xs ⟨p + 1, by omega⟩
    rw [prodPrefix_succ p q (fun i => xs (Fin.cast (by omega) i.succ)), mul_assoc]
    rfl

lemma prodPrefix_barFaceG {G : Type} [Group G] :
    ∀ (p q : ℕ) (i : Fin (p + 1)) (xs : Fin (p + q + 1) → G),
      i.val ≥ 1 →
      prodPrefix p (q := q) (barFaceG (Fin.castLE (by omega) i) xs) =
        prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j))
  | 0, _, i, _, hi => by omega
  | p + 1, q, i, xs, hi => by
    change barFaceG (Fin.castLE (by omega) i) xs 0 *
        prodPrefix p (q := q) (fun a => barFaceG (Fin.castLE (by omega) i) xs
          (Fin.cast (by omega) a.succ)) =
      xs 0 * prodPrefix (p + 1) (q := q)
        (fun a => xs (Fin.cast (by omega) (Fin.cast (by omega) a.succ)))
    by_cases h1 : i.val = 1
    · have h0 : barFaceG (Fin.castLE (by omega) i) xs 0 = xs 0 * xs ⟨1, by omega⟩ := by
        simp only [barFaceG, Fin.val_zero, Fin.val_castLE, h1, zero_add, lt_self_iff_false,
          ite_false, ite_true]; rfl
      have htail : (fun a : Fin (p + q) =>
          barFaceG (Fin.castLE (by omega) i) xs (Fin.cast (by omega) a.succ)) =
          fun a => xs ⟨a.val + 2, by omega⟩ := by
        funext a
        simp only [barFaceG, Fin.val_cast, Fin.val_succ, Fin.val_castLE, h1]
        have hlt : ¬ (a.val + 1 + 1 < 1) := by omega
        have heq : ¬ (a.val + 1 + 1 = 1) := by omega
        simp only [if_neg hlt, if_neg heq]
        exact congrArg xs (Fin.ext (by simp))
      rw [h0, htail, mul_assoc]
      rfl
    · have hgt : 0 + 1 < i.val := by omega
      have h0 : barFaceG (Fin.castLE (by omega) i) xs 0 = xs 0 := by
        change (if 0 + 1 < i.val then _ else _) = _
        rw [if_pos hgt]; rfl
      rw [h0]
      congr 1
      have ih := prodPrefix_barFaceG p q (⟨i.val - 1, by omega⟩ : Fin (p + 1))
        (fun a => xs (Fin.cast (by omega) a.succ)) (by dsimp only; omega)
      have htail : (fun a : Fin (p + q) =>
          barFaceG (Fin.castLE (by omega) i) xs (Fin.cast (by omega) a.succ)) =
          barFaceG (Fin.castLE (by omega) (⟨i.val - 1, by omega⟩ : Fin (p + 1)))
            (fun a => xs (Fin.cast (by omega) a.succ)) := by
        funext a
        simp only [barFaceG, Fin.val_cast, Fin.val_succ, Fin.val_castLE]
        have h1' : (a.val + 1 + 1 < i.val) ↔ (a.val + 1 < i.val - 1) := by omega
        have h2' : (a.val + 1 + 1 = i.val) ↔ (a.val + 1 = i.val - 1) := by omega
        simp only [h1', h2']
        split_ifs
        · exact congrArg xs (Fin.ext (by simp))
        · exact congrArg (xs _ * ·) (congrArg xs (Fin.ext (by simp)))
        · exact congrArg xs (Fin.ext (by simp))
      rw [htail, ih]; rfl

def barDB {G : Type} [Group G] (k : ℕ) (xs : Fin (k + 1) → G) : FreeMod G (Fin k → G) :=
  Finsupp.single (xs 0, fun j => xs j.succ) 1 +
    ∑ i : Fin (k + 1), Finsupp.single (1, barFaceG i.succ xs) ((-1 : ℤ) ^ (i.val + 1))

def barS {G : Type} [Group G] (k : ℕ) :
    FreeMod G (Fin k → G) →ₗ[ℤ] FreeMod G (Fin (k + 1) → G) where
  toFun x := x.sum fun ⟨g, xs⟩ c => Finsupp.single (1, Fin.cons g xs) c
  map_add' x y := Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ _ _ => by simp [Finsupp.single_add])
  map_smul' a x := by
    simp only [RingHom.id_apply]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ =>
      rw [smul_add,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
        smul_add, h₁, h₂]
    | single p c =>
      cases p with | mk g xs =>
      rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul]

lemma barFaceG_cons_one {G : Type} [Group G] {k : ℕ} (g : G) (xs : Fin (k + 1) → G) :
    barFaceG (1 : Fin (k + 3)) (Fin.cons g xs) = Fin.cons (g * xs 0) (fun j => xs j.succ) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    simp only [barFaceG, Fin.val_zero, Fin.val_one, zero_add, lt_self_iff_false, ite_false,
      ite_true, Fin.cons_zero]
    rfl
  | succ j =>
    simp only [barFaceG, Fin.val_succ, Fin.val_one]
    have h1 : ¬ (j.val + 1 + 1 < 1) := by omega
    have h2 : ¬ (j.val + 1 + 1 = 1) := by omega
    simp only [if_neg h1, if_neg h2, Fin.cons_succ]

lemma barFaceG_cons_succ_succ {G : Type} [Group G] {k : ℕ} (g : G) (xs : Fin (k + 1) → G)
    (i : Fin (k + 1)) :
    barFaceG i.succ.succ (Fin.cons g xs) = Fin.cons g (barFaceG i.succ xs) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    change (if 0 + 1 < i.val + 1 + 1 then _ else _) = _
    have hlt : 0 + 1 < i.val + 1 + 1 := by omega
    rw [if_pos hlt]; rfl
  | succ j =>
    simp only [barFaceG, Fin.val_succ, Fin.cons_succ]
    have h1 : (j.val + 1 + 1 < i.val + 1 + 1) ↔ (j.val + 1 < i.val + 1) := by omega
    have h2 : (j.val + 1 + 1 = i.val + 1 + 1) ↔ (j.val + 1 = i.val + 1) := by omega
    simp only [h1, h2]
    split_ifs <;> rfl

lemma barS_hom {G : Type} [Group G] (k : ℕ) (x : FreeMod G (Fin (k + 1) → G)) :
    liftG (barDB (k + 1)) (barS (k + 1) x) + barS k (liftG (barDB k) x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG_zero]
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, liftG_add, liftG_add, map_add]
    calc _ = (liftG (barDB (k + 1)) (barS (k + 1) x₁) + barS k (liftG (barDB k) x₁)) +
            (liftG (barDB (k + 1)) (barS (k + 1) x₂) + barS k (liftG (barDB k) x₂)) := by abel
      _ = x₁ + x₂ := by rw [h₁, h₂]
  | single p c =>
    cases p with | mk g xs =>
    have hs1 : barS (k + 1) (Finsupp.single (g, xs) c) = Finsupp.single (1, Fin.cons g xs) c := by
      simp only [barS, LinearMap.coe_mk, AddHom.coe_mk]; rw [Finsupp.sum_single_index (by simp)]
    rw [hs1, liftG_single, liftG_single]
    have hsum1 : ∀ (m : ℕ) (f : Fin m → FreeMod G (Fin (k + 1) → G)),
        ((∑ i : Fin m, f i).sum fun ⟨h, ys⟩ d => Finsupp.single ((1 : G) * h, ys) (c * d)) =
        ∑ i : Fin m, (f i).sum fun ⟨h, ys⟩ d => Finsupp.single ((1 : G) * h, ys) (c * d) := by
      intro m f
      have : ∀ S : Finset (Fin m),
          ((∑ i ∈ S, f i).sum fun ⟨h, ys⟩ d => Finsupp.single ((1 : G) * h, ys) (c * d)) =
          ∑ i ∈ S, (f i).sum fun ⟨h, ys⟩ d => Finsupp.single ((1 : G) * h, ys) (c * d) := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha,
            Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
            ih, Finset.sum_insert ha]
      exact this Finset.univ
    have hsum2 : ∀ (m : ℕ) (f : Fin m → FreeMod G (Fin k → G)),
        ((∑ i : Fin m, f i).sum fun ⟨h, ys⟩ d => Finsupp.single (g * h, ys) (c * d)) =
        ∑ i : Fin m, (f i).sum fun ⟨h, ys⟩ d => Finsupp.single (g * h, ys) (c * d) := by
      intro m f
      have : ∀ S : Finset (Fin m),
          ((∑ i ∈ S, f i).sum fun ⟨h, ys⟩ d => Finsupp.single (g * h, ys) (c * d)) =
          ∑ i ∈ S, (f i).sum fun ⟨h, ys⟩ d => Finsupp.single (g * h, ys) (c * d) := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha,
            Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
            ih, Finset.sum_insert ha]
      exact this Finset.univ
    simp only [barDB]
    rw [Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
      hsum1, hsum2, map_add, map_sum]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    dsimp only
    rw [one_mul, mul_one, Fin.cons_zero]
    have hcons_tail : (fun j : Fin (k + 1) => (Fin.cons g xs : Fin (k + 2) → G) j.succ) = xs := by
      funext j; simp
    rw [hcons_tail]
    have hterm1 : ∀ i : Fin (k + 2),
        ((Finsupp.single ((1 : G), barFaceG i.succ (Fin.cons g xs)) ((-1 : ℤ) ^ (i.val + 1))).sum
          fun ⟨h, ys⟩ d => Finsupp.single (1 * h, ys) (c * d)) =
        Finsupp.single ((1 : G), barFaceG i.succ (Fin.cons g xs)) (c * (-1 : ℤ) ^ (i.val + 1)) := by
      intro i; rw [Finsupp.sum_single_index (by simp)]; dsimp only; rw [one_mul]
    have hterm2 : ∀ i : Fin (k + 1),
        barS k ((Finsupp.single ((1 : G), barFaceG i.succ xs) ((-1 : ℤ) ^ (i.val + 1))).sum
          fun ⟨h, ys⟩ d => Finsupp.single (g * h, ys) (c * d)) =
        Finsupp.single ((1 : G), Fin.cons g (barFaceG i.succ xs)) (c * (-1 : ℤ) ^ (i.val + 1)) := by
      intro i
      rw [Finsupp.sum_single_index (by simp)]; dsimp only; rw [mul_one]
      simp only [barS, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum_single_index (by simp)]
    have hterm0 : barS k (Finsupp.single (g * xs 0, fun j => xs j.succ) c) =
        Finsupp.single ((1 : G), Fin.cons (g * xs 0) (fun j => xs j.succ)) c := by
      simp only [barS, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum_single_index (by simp)]
    simp_rw [hterm1, hterm2, hterm0]
    rw [Fin.sum_univ_succ]
    have h0_eq : barFaceG (0 : Fin (k + 2)).succ (Fin.cons g xs) =
        Fin.cons (g * xs 0) (fun j => xs j.succ) := barFaceG_cons_one g xs
    simp only [Fin.val_zero, zero_add, pow_one, mul_neg, mul_one, h0_eq, Fin.val_succ,
      barFaceG_cons_succ_succ, Finsupp.single_neg]
    have hsum_neg : (∑ x : Fin (k + 1),
        Finsupp.single ((1 : G), (Fin.cons g (barFaceG x.succ xs) : Fin (k + 1) → G))
          (c * (-1 : ℤ) ^ (x.val + 1 + 1))) =
        - ∑ x : Fin (k + 1),
          Finsupp.single ((1 : G), (Fin.cons g (barFaceG x.succ xs) : Fin (k + 1) → G))
            (c * (-1 : ℤ) ^ (x.val + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ, mul_neg, mul_one, mul_neg, Finsupp.single_neg]
    rw [hsum_neg]
    abel

lemma barS0_hom {G : Type} [Group G] (x : FreeMod G (Fin 0 → G)) :
    liftG (barDB 0) (barS 0 x) =
      x - (evalC (fun _ => (1 : ℤ)) x) • Finsupp.single ((1 : G), Fin.elim0) 1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG_zero, evalC_zero]
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, liftG_add, evalC_add, add_smul, h₁, h₂]; abel
  | single p c =>
    cases p with | mk g xs =>
    have hxs : xs = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hxs
    have hs0 : barS 0 (Finsupp.single (g, Fin.elim0) c) =
        Finsupp.single (1, Fin.cons g Fin.elim0) c := by
      simp only [barS, LinearMap.coe_mk, AddHom.coe_mk]; rw [Finsupp.sum_single_index (by simp)]
    rw [hs0, liftG_single, evalC_single, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [barDB]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, pow_one, Fin.cons_zero]
    rw [Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp [mul_add, Finsupp.single_add]),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    dsimp only
    rw [one_mul, one_mul, mul_one, mul_neg, mul_one, Finsupp.single_neg, sub_eq_add_neg]
    have h1 : (fun j : Fin 0 => (Fin.cons g (Fin.elim0 : Fin 0 → G) : Fin 1 → G) j.succ) =
        (Fin.elim0 : Fin 0 → G) :=
      funext fun i => i.elim0
    have h2 : barFaceG (0 : Fin 1).succ (Fin.cons g (Fin.elim0 : Fin 0 → G)) =
        (Fin.elim0 : Fin 0 → G) :=
      funext fun i => i.elim0
    rw [h1, h2]
    simp only [Int.cast_id]

lemma barDB_d_d {G : Type} [Group G] (k : ℕ) (xs : Fin (k + 2) → G) :
    liftG (barDB k) (barDB (k + 1) xs) = 0 := by
  have hface' : ∀ (i : Fin (k + 2)) (j : Fin (k + 3)), i.val < j.val →
      barFaceG i (barFaceG j xs) = barFaceG ⟨j.val - 1, by omega⟩ (barFaceG i.castSucc xs) := by
    intro i j hij
    funext a
    simp only [barFaceG, Fin.val_castSucc]
    by_cases h1 : a.val + 1 < i.val
    · have h2 : a.val + 1 < j.val - 1 := by omega
      have h3 : a.val + 1 < j.val := by omega
      simp only [if_pos h1, if_pos h2, if_pos h3]
    · by_cases h2 : a.val + 1 = i.val
      · by_cases hji : j.val = i.val + 1
        · have h3 : ¬ (a.val + 1 < j.val - 1) := by omega
          have h4 : a.val + 1 = j.val - 1 := by omega
          have h5 : a.val + 1 < j.val := by omega
          have h6 : ¬ (a.val + 1 + 1 < j.val) := by omega
          have h7 : a.val + 1 + 1 = j.val := by omega
          have h8 : ¬ (a.val + 1 + 1 < i.val) := by omega
          have h9 : ¬ (a.val + 1 + 1 = i.val) := by omega
          simp only [if_neg h1, if_pos h2, if_neg h3, if_pos h4, Fin.val_succ,
            if_pos h5, if_neg h6, if_pos h7, if_neg h8, if_neg h9, mul_assoc]
          rfl
        · have h3 : a.val + 1 < j.val - 1 := by omega
          have h4 : a.val + 1 < j.val := by omega
          have h5 : a.val + 1 + 1 < j.val := by omega
          simp only [if_neg h1, if_pos h2, if_pos h3, Fin.val_succ, if_pos h4, if_pos h5]
          rfl
      · by_cases h3 : a.val + 1 < j.val - 1
        · have h4 : a.val + 1 + 1 < j.val := by omega
          simp only [if_neg h1, if_neg h2, if_pos h3, Fin.val_succ, if_pos h4]
          rfl
        · by_cases h4 : a.val + 1 = j.val - 1
          · have h5 : ¬ (a.val + 1 + 1 < j.val) := by omega
            have h6 : a.val + 1 + 1 = j.val := by omega
            have h7 : ¬ (a.val + 1 + 1 < i.val) := by omega
            have h8 : ¬ (a.val + 1 + 1 = i.val) := by omega
            simp only [if_neg h1, if_neg h2, if_neg h3, if_pos h4, Fin.val_succ,
              if_neg h5, if_pos h6, if_neg h7, if_neg h8]
            rfl
          · have h5 : ¬ (a.val + 1 + 1 < j.val) := by omega
            have h6 : ¬ (a.val + 1 + 1 = j.val) := by omega
            have h7 : ¬ (a.val + 1 + 1 < i.val) := by omega
            have h8 : ¬ (a.val + 1 + 1 = i.val) := by omega
            simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4, Fin.val_succ,
              if_neg h5, if_neg h6, if_neg h7, if_neg h8]
  have hbarDB_eq : ∀ (m : ℕ) (ys : Fin (m + 1) → G),
      barDB m ys = ∑ i : Fin (m + 2),
        Finsupp.single (if i.val = 0 then ys 0 else 1, barFaceG i ys) ((-1 : ℤ) ^ i.val) := by
    intro m ys
    rw [Fin.sum_univ_succ]
    simp only [barDB, Fin.val_zero, ite_true, pow_zero, Fin.val_succ, Nat.succ_ne_zero, ite_false]
    have h0 : barFaceG (0 : Fin (m + 2)) ys = fun j => ys j.succ := by
      funext j
      change (if j.val + 1 < 0 then _ else if j.val + 1 = 0 then _ else _) = _
      have h1 : ¬ (j.val + 1 < 0) := by omega
      have h2 : ¬ (j.val + 1 = 0) := by omega
      rw [if_neg h1, if_neg h2]
    rw [h0]
  rw [hbarDB_eq (k + 1) xs]
  have hlift_sum : ∀ (S : Finset (Fin (k + 3))) (f : Fin (k + 3) → FreeMod G (Fin (k + 1) → G)),
      liftG (barDB k) (∑ j ∈ S, f j) = ∑ j ∈ S, liftG (barDB k) (f j) := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => simp [liftG_zero]
    | insert a S ha ih => rw [Finset.sum_insert ha, liftG_add, ih, Finset.sum_insert ha]
  rw [hlift_sum]
  have hterm : ∀ j : Fin (k + 3),
      liftG (barDB k) (Finsupp.single (if j.val = 0 then xs 0 else 1, barFaceG j xs)
        ((-1 : ℤ) ^ j.val)) =
      ∑ i : Fin (k + 2),
        Finsupp.single ((if j.val = 0 then xs 0 else 1) *
          (if i.val = 0 then barFaceG j xs 0 else 1), barFaceG i (barFaceG j xs))
          ((-1 : ℤ) ^ j.val * (-1 : ℤ) ^ i.val) := by
    intro j
    rw [liftG_single, hbarDB_eq k (barFaceG j xs)]
    have : ∀ (S : Finset (Fin (k + 2))) (f : Fin (k + 2) → FreeMod G (Fin k → G)),
        ((∑ i ∈ S, f i).sum fun ⟨h, b'⟩ d =>
          Finsupp.single ((if j.val = 0 then xs 0 else 1) * h, b') ((-1 : ℤ) ^ j.val * d)) =
        ∑ i ∈ S, (f i).sum fun ⟨h, b'⟩ d =>
          Finsupp.single ((if j.val = 0 then xs 0 else 1) * h, b') ((-1 : ℤ) ^ j.val * d) := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), ih, Finset.sum_insert ha]
    rw [this]
    refine Finset.sum_congr rfl fun i _ => by rw [Finsupp.sum_single_index (by simp)]
  simp_rw [hterm]
  set T : Fin (k + 3) → Fin (k + 2) → FreeMod G (Fin k → G) := fun j i =>
    Finsupp.single ((if j.val = 0 then xs 0 else 1) *
      (if i.val = 0 then barFaceG j xs 0 else 1), barFaceG i (barFaceG j xs))
      ((-1 : ℤ) ^ j.val * (-1 : ℤ) ^ i.val)
  have hpair : ∀ (i : Fin (k + 2)) (j : Fin (k + 3)), i.val < j.val →
      T j i + T i.castSucc ⟨j.val - 1, by omega⟩ = 0 := by
    intro i j hij
    simp only [T]
    have hg : (if j.val = 0 then xs 0 else 1) * (if i.val = 0 then barFaceG j xs 0 else 1) =
        (if i.castSucc.val = 0 then xs 0 else 1) *
          (if (⟨j.val - 1, by omega⟩ : Fin (k + 2)).val = 0 then
            barFaceG i.castSucc xs 0 else 1) := by
      have hj0 : j.val ≠ 0 := by omega
      simp only [hj0, ite_false, one_mul, Fin.val_castSucc]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ite_true]
        by_cases hj1 : j.val = 1
        · simp only [hj1, Nat.sub_self, ite_true]
          have hL : barFaceG j xs 0 = xs 0 * xs ⟨1, by omega⟩ := by
            change (if 0 + 1 < j.val then _ else if 0 + 1 = j.val then _ else _) = _
            simp only [hj1, zero_add, lt_self_iff_false, ite_false, ite_true]; rfl
          have hR : barFaceG i.castSucc xs 0 = xs ⟨1, by omega⟩ := by
            change (if 0 + 1 < i.val then _ else if 0 + 1 = i.val then _ else _) = _
            simp only [hi0]; rfl
          rw [hL, hR]
        · have hsub : j.val - 1 ≠ 0 := by omega
          have hlt : 0 + 1 < j.val := by omega
          simp only [hsub, ite_false, mul_one]
          change (if 0 + 1 < j.val then _ else _) = _
          rw [if_pos hlt]; rfl
      · have hsub : j.val - 1 ≠ 0 := by omega
        simp only [hi0, hsub, ite_false, mul_one]
    have hf : barFaceG i (barFaceG j xs) =
        barFaceG ⟨j.val - 1, by omega⟩ (barFaceG i.castSucc xs) := hface' i j hij
    have hsign : (-1 : ℤ) ^ j.val * (-1 : ℤ) ^ i.val +
        (-1 : ℤ) ^ i.castSucc.val * (-1 : ℤ) ^ (j.val - 1) = 0 := by
      have hj : (-1 : ℤ) ^ j.val = -(-1 : ℤ) ^ (j.val - 1) := by
        have hjeq : j.val = (j.val - 1) + 1 := by omega
        conv_lhs => rw [hjeq, pow_succ]
        ring
      rw [hj, Fin.val_castSucc]; ring
    rw [hg, hf, ← Finsupp.single_add, hsign, Finsupp.single_zero]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2)))
    (fun p => p.2.val < p.1.val)]
  have hbij : ∑ x ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.2.val < p.1.val),
      T x.1 x.2 =
      ∑ x ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.2.val < p.1.val),
        T x.2.castSucc ⟨x.1.val - 1, by omega⟩ := by
    refine (Finset.sum_bij
      (fun x _ => (x.2.castSucc, ⟨x.1.val - 1, by have := x.1.isLt; omega⟩))
      ?_ ?_ ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      have hv1 : x.2.val = y.2.val := by simpa [Fin.ext_iff, Fin.val_castSucc] using h1
      have hv2 : x.1.val - 1 = y.1.val - 1 := by simpa [Fin.ext_iff] using h2
      ext
      · omega
      · exact hv1
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(⟨y.2.val + 1, by have := y.2.isLt; omega⟩,
        ⟨y.1.val, by have := y.2.isLt; omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext
        · simp only [Fin.val_castSucc]
        · simp only; omega
    · intro x _; rfl
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hpair x.2 x.1 hx

def barDeltaB {G : Type} [Group G] (p q : ℕ) (xs : Fin (p + q) → G) :
    FreeMod2 G (Fin p → G) (Fin q → G) :=
  Finsupp.single ((1, fun i => xs (Fin.castAdd q i)),
    (prodPrefix p xs, fun j => xs (Fin.natAdd p j))) 1

lemma bar_d_delta {G : Type} [Group G] (p q : ℕ) (xs : Fin (p + q + 1) → G) :
    mapLeft2 (liftGLin (barDB p))
      (barDeltaB (p + 1) q ((show p + q + 1 = p + 1 + q by omega) ▸ xs)) +
      ((-1 : ℤ) ^ p) • mapRight2 (liftGLin (barDB q)) (barDeltaB p (q + 1) xs) =
    liftG2 (barDeltaB p q) (barDB (p + q) xs) := by
  have hcast_xs : ∀ j : Fin (p + 1 + q),
      (((show p + q + 1 = p + 1 + q by omega) ▸ xs : Fin (p + 1 + q) → G)) j =
        xs (Fin.cast (by omega) j) := by
    intro j
    have : ∀ {n m : ℕ} (h : n = m) (f : Fin n → G) (j : Fin m),
        (h ▸ f : Fin m → G) j = f (Fin.cast h.symm j) := by
      intro n m h f j; subst h; rfl
    exact this (by omega) xs j
  set xs' : Fin (p + 1 + q) → G := (show p + q + 1 = p + 1 + q by omega) ▸ xs
  have hL1 : mapLeft2 (liftGLin (barDB p)) (barDeltaB (p + 1) q xs') =
      Finsupp.single ((xs 0, fun j : Fin p => xs ⟨j.val + 1, by omega⟩),
        (prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)),
          fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩)) 1 +
      (∑ i : Fin p,
        Finsupp.single
          ((1, barFaceG i.succ.castSucc (fun a : Fin (p + 1) => xs (Fin.castLE (by omega) a))),
          (prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)),
            fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩)) ((-1 : ℤ) ^ (i.val + 1))) +
      Finsupp.single ((1, fun a : Fin p => xs (Fin.castLE (by omega) a)),
        (prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)),
          fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩)) ((-1 : ℤ) ^ (p + 1)) := by
    simp only [barDeltaB, mapLeft2_single, liftGLin, LinearMap.coe_mk, AddHom.coe_mk,
      liftG_single_one]
    have hp1 : prodPrefix (p + 1) (q := q) xs' =
        prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)) := by
      congr 1; funext j; exact hcast_xs j
    have hnat : (fun j : Fin q => xs' (Fin.natAdd (p + 1) j)) =
        fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩ := by
      funext j; rw [hcast_xs]; rfl
    have hca : (fun i : Fin (p + 1) => xs' (Fin.castAdd q i)) =
        fun i : Fin (p + 1) => xs (Fin.castLE (by omega) i) := by
      funext i; rw [hcast_xs]; rfl
    rw [hp1, hnat, hca]
    simp only [barDB]
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_single_index (by simp)]
    have hsum : ∀ (S : Finset (Fin (p + 1))) (f : Fin (p + 1) → FreeMod G (Fin p → G)),
        ((∑ i ∈ S, f i).sum fun q₁ d =>
          Finsupp.single (q₁, (prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)),
            fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩)) d) =
        ∑ i ∈ S, (f i).sum fun q₁ d =>
          Finsupp.single (q₁, (prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)),
            fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩)) d := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [Finsupp.single_add]),
          ih, Finset.sum_insert ha]
    rw [hsum, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlast : barFaceG (Fin.last p).succ (fun i : Fin (p + 1) => xs (Fin.castLE (by omega) i)) =
        fun a : Fin p => xs (Fin.castLE (by omega) a) := by
      funext a; simp only [barFaceG, Fin.val_succ, Fin.val_last]
      have hlt : a.val + 1 < p + 1 := by omega
      simp only [if_pos hlt]; rfl
    rw [Finsupp.sum_single_index (by simp), hlast]
    have hsum_single : (∑ i : Fin p,
        ((Finsupp.single ((1 : G), barFaceG i.castSucc.succ
            (fun a : Fin (p + 1) => xs (Fin.castLE (by omega) a))) ((-1 : ℤ) ^ (i.val + 1))).sum
          fun q₁ d => Finsupp.single
            (q₁, (prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)),
            fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩)) d)) =
        ∑ i : Fin p,
          Finsupp.single ((1, barFaceG i.succ.castSucc
              (fun a : Fin (p + 1) => xs (Fin.castLE (by omega) a))),
            (prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)),
              fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩)) ((-1 : ℤ) ^ (i.val + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_single_index (by simp)]
      rfl
    rw [hsum_single, ← add_assoc]
    rfl
  have hL2 : ((-1 : ℤ) ^ p) • mapRight2 (liftGLin (barDB q)) (barDeltaB p (q + 1) xs) =
      Finsupp.single ((1, fun a : Fin p => xs (Fin.castLE (by omega) a)),
        (prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)),
          fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩)) ((-1 : ℤ) ^ p) +
      ∑ j : Fin (q + 1),
        Finsupp.single ((1, fun a : Fin p => xs (Fin.castLE (by omega) a)),
          (prodPrefix p (q := q + 1) xs,
            barFaceG j.succ (fun b : Fin (q + 1) => xs (Fin.natAdd p b))))
          ((-1 : ℤ) ^ (p + 1 + j.val)) := by
    simp only [barDeltaB, mapRight2_single, liftGLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [liftG_single]
    simp only [barDB]
    have hsum : ∀ (S : Finset (Fin (q + 1))) (f : Fin (q + 1) → FreeMod G (Fin q → G)),
        ((∑ j ∈ S, f j).sum fun ⟨h, b'⟩ d =>
          Finsupp.single (prodPrefix p (q := q + 1) xs * h, b') (1 * d)) =
        ∑ j ∈ S, (f j).sum fun ⟨h, b'⟩ d =>
          Finsupp.single (prodPrefix p (q := q + 1) xs * h, b') (1 * d) := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [mul_add, Finsupp.single_add]), ih, Finset.sum_insert ha]
    have hsum' : ∀ (S : Finset (Fin (q + 1))) (f : Fin (q + 1) → FreeMod G (Fin q → G)),
        ((∑ j ∈ S, f j).sum fun q₂ d =>
          Finsupp.single (((1 : G), fun i => xs (Fin.castAdd (q + 1) i)), q₂) d) =
        ∑ j ∈ S, (f j).sum fun q₂ d =>
          Finsupp.single (((1 : G), fun i => xs (Fin.castAdd (q + 1) i)), q₂) d := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add]),
          ih, Finset.sum_insert ha]
    rw [Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
      Finsupp.sum_single_index (by simp), hsum,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_single_index (by simp), hsum' Finset.univ, smul_add, Finsupp.smul_single,
      smul_eq_mul, mul_one, mul_one, Finset.smul_sum]
    congr 1
    · refine congrArg (fun k => Finsupp.single k _) (Prod.ext rfl (Prod.ext ?_ ?_))
      · dsimp only; rw [prodPrefix_succ p q (fun j => xs (Fin.cast (by omega) j))]; rfl
      · funext j; exact congrArg xs (Fin.ext (by simp; omega))
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.smul_single, smul_eq_mul, mul_one, one_mul]
      congr 1
      rw [← pow_add]; congr 1; omega
  -- Now expand RHS: `liftG2 (barDeltaB p q) (barDB (p + q) xs)`
  have hR : liftG2 (barDeltaB p q) (barDB (p + q) xs) =
      Finsupp.single ((xs 0, fun j : Fin p => xs ⟨j.val + 1, by omega⟩),
        (prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)),
          fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩)) 1 +
      (∑ i : Fin p,
        Finsupp.single
          ((1, barFaceG i.succ.castSucc (fun a : Fin (p + 1) => xs (Fin.castLE (by omega) a))),
          (prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)),
            fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩)) ((-1 : ℤ) ^ (i.val + 1))) +
      ∑ j : Fin (q + 1),
        Finsupp.single ((1, fun a : Fin p => xs (Fin.castLE (by omega) a)),
          (prodPrefix p (q := q + 1) xs,
            barFaceG j.succ (fun b : Fin (q + 1) => xs (Fin.natAdd p b))))
          ((-1 : ℤ) ^ (p + 1 + j.val)) := by
    simp only [barDB, liftG2_add]
    have hsum : ∀ (S : Finset (Fin (p + q + 1)))
        (f : Fin (p + q + 1) → FreeMod G (Fin (p + q) → G)),
        liftG2 (barDeltaB p q) (∑ i ∈ S, f i) = ∑ i ∈ S, liftG2 (barDeltaB p q) (f i) := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp [liftG2_zero]
      | insert a S ha ih => rw [Finset.sum_insert ha, liftG2_add, ih, Finset.sum_insert ha]
    rw [hsum, liftG2_single, barDeltaB, Finsupp.sum_single_index (by simp)]
    dsimp only
    rw [mul_one, mul_one]
    have hsplit : (∑ i : Fin (p + q + 1),
        liftG2 (barDeltaB p q) (Finsupp.single (1, barFaceG i.succ xs) ((-1 : ℤ) ^ (i.val + 1)))) =
        (∑ i : Fin p,
          liftG2 (barDeltaB p q) (Finsupp.single (1, barFaceG (Fin.castLE (by omega) i.succ) xs)
            ((-1 : ℤ) ^ (i.val + 1)))) +
        (∑ j : Fin (q + 1),
          liftG2 (barDeltaB p q) (Finsupp.single (1, barFaceG ⟨p + 1 + j.val, by omega⟩ xs)
            ((-1 : ℤ) ^ (p + 1 + j.val)))) := by
      have heq : p + q + 1 = p + (q + 1) := by omega
      rw [← Equiv.sum_comp (finCongr heq.symm), Fin.sum_univ_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv : (finCongr heq.symm (Fin.natAdd p j)).val + 1 = p + 1 + j.val := by simp; omega
      have hi : (finCongr heq.symm (Fin.natAdd p j)).succ =
          (⟨p + 1 + j.val, by omega⟩ : Fin (p + q + 2)) := Fin.ext hv
      rw [hi, hv]
    rw [hsplit, ← add_assoc]
    congr 1
    · congr 1
      · refine congrArg (fun k => Finsupp.single k (1 : ℤ)) (Prod.ext rfl (Prod.ext ?_ ?_))
        · simp only [prodPrefix]; rfl
        · funext j; exact congrArg xs (Fin.ext (by simp; omega))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [liftG2_single, barDeltaB, Finsupp.sum_single_index (by simp)]
        dsimp only
        rw [one_mul, one_mul, mul_one]
        refine congrArg (fun k => Finsupp.single k _) (Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_))
        · funext a
          simp only [barFaceG, Fin.val_castAdd, Fin.val_castLE, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> rfl
        · exact prodPrefix_barFaceG p q i.succ xs (by simp)
        · funext j
          simp only [barFaceG, Fin.val_natAdd, Fin.val_castLE, Fin.val_succ]
          have h1 : ¬ (p + j.val + 1 < i.val + 1) := by omega
          have h2 : ¬ (p + j.val + 1 = i.val + 1) := by omega
          simp only [if_neg h1, if_neg h2]
          exact congrArg xs (Fin.ext (by simp; omega))
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [liftG2_single, barDeltaB, Finsupp.sum_single_index (by simp)]
      dsimp only
      rw [one_mul, one_mul, mul_one]
      refine congrArg (fun k => Finsupp.single k _) (Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_))
      · funext a
        simp only [barFaceG, Fin.val_castAdd]
        have hlt : a.val + 1 < p + 1 + j.val := by omega
        simp only [if_pos hlt]; rfl
      · dsimp only
        rw [prodPrefix_castAdd p q, prodPrefix_castAdd p (q + 1)]
        refine congrArg (prodPrefix p (q := 0)) (funext fun a => ?_)
        simp only [barFaceG, Fin.val_castAdd]
        have hlt : a.val + 1 < p + 1 + j.val := by omega
        simp only [if_pos hlt]; rfl
      · funext b
        simp only [barFaceG, Fin.val_natAdd, Fin.val_succ]
        have h1 : (p + b.val + 1 < p + 1 + j.val) ↔ (b.val + 1 < j.val + 1) := by omega
        have h2 : (p + b.val + 1 = p + 1 + j.val) ↔ (b.val + 1 = j.val + 1) := by omega
        simp only [h1, h2]
        split_ifs
        · rfl
        · rfl
        · exact congrArg xs (Fin.ext (by simp; omega))
  rw [hL1, hL2, hR]
  have hcancel :
      (Finsupp.single (((1 : G), fun a : Fin p => xs (Fin.castLE (by omega) a)),
        (prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)),
          fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩)) ((-1 : ℤ) ^ (p + 1)) :
        FreeMod2 G (Fin p → G) (Fin q → G)) +
      Finsupp.single (((1 : G), fun a : Fin p => xs (Fin.castLE (by omega) a)),
        (prodPrefix (p + 1) (q := q) (fun j => xs (Fin.cast (by omega) j)),
          fun j : Fin q => xs ⟨p + 1 + j.val, by omega⟩)) ((-1 : ℤ) ^ p) = 0 := by
    rw [← Finsupp.single_add, pow_succ]; simp
  have hrearr : ∀ (a b c d : FreeMod2 G (Fin p → G) (Fin q → G)),
      (a + b) + (c + d) = (a + d) + (b + c) := fun a b c d => by abel
  rw [hrearr, hcancel, add_zero]

def BarRes (G : Type) [Group G] : FreeRes G where
  B k := Fin k → G
  dB := barDB
  epsB _ := 1
  eta0 := Finsupp.single (1, Fin.elim0) 1
  s := barS
  deltaB := barDeltaB
  eps_eta0 := by simp [evalC_single]
  eps_d0 xs := by
    simp [barDB, evalC_add, evalC_single]
    rw [← Finsupp.single_neg, evalC_single]; ring
  d_d := barDB_d_d
  s0_hom := barS0_hom
  s_hom := barS_hom
  eps_delta00 _ := by simp [barDeltaB, evalC2_single]
  d_delta := bar_d_delta


/-! ### Part 3: Concrete Resolution `PRes A`, Cohomology Identification, and `OMA.solution` -/

lemma liftG_sub {G B₁ B₂ : Type} [Group G] (f : B₁ → FreeMod G B₂) (x y : FreeMod G B₁) :
    liftG f (x - y) = liftG f x - liftG f y := by
  have h := liftG_add f (x - y) y; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma ngMul_zero_turn (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (n : ℤ) (m dm : Fin 3 → ℤ) :
    (⟨n, m⟩ : NormalGamma A) * ⟨0, dm⟩ = ⟨n, m + dm⟩ := by
  change ngMul ⟨n, m⟩ ⟨0, dm⟩ = ⟨n, m + dm⟩
  simp only [ngMul, add_zero, neg_zero, gl_zpow_zero_val, Matrix.one_mulVec]

lemma ngMul_neg_one_turn (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (n : ℤ) (m dm : Fin 3 → ℤ) :
    (⟨n, m⟩ : NormalGamma A) * ⟨-1, dm⟩ = ⟨n - 1, A.val.mulVec m + dm⟩ := by
  change ngMul ⟨n, m⟩ ⟨-1, dm⟩ = ⟨n - 1, A.val.mulVec m + dm⟩
  simp only [ngMul, neg_neg, zpow_one, sub_eq_add_neg]

abbrev PBasis (k : ℕ) : Type := KIdxDeg k ⊕ TauIdx k

def tauToKIdx : ∀ {k : ℕ}, TauIdx k → KIdx
  | 0, e => e.elim
  | _ + 1, s => s.1

def inlK (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) (u : KChain) :
    FreeMod (NormalGamma A) (PBasis k) :=
  ∑ s : KIdxDeg k, (u s.1).sum fun m c => Finsupp.single (⟨n, m⟩, Sum.inl s) c

def inrK (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) (u : KChain) :
    FreeMod (NormalGamma A) (PBasis (k + 1)) :=
  ∑ s : KIdxDeg k, (u s.1).sum fun m c => Finsupp.single (⟨n, m⟩, Sum.inr s) c

lemma inlK_zero (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) :
    inlK A k n 0 = 0 := by simp [inlK]

lemma inlK_add (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) (u v : KChain) :
    inlK A k n (u + v) = inlK A k n u + inlK A k n v := by
  simp only [inlK, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])

lemma inlK_sub (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) (u v : KChain) :
    inlK A k n (u - v) = inlK A k n u - inlK A k n v := by
  have h := inlK_add A k n (u - v) v; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma inlK_neg (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) (u : KChain) :
    inlK A k n (-u) = -inlK A k n u := by
  have h := inlK_add A k n (-u) u; rw [neg_add_cancel, inlK_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma inlK_kSingle (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ)
    (s : KIdx) (hs : s.deg = k) (p : Z3Poly) :
    inlK A k n (kSingle s p) =
      p.sum fun m c => Finsupp.single (⟨n, m⟩, Sum.inl ⟨s, hs⟩) c := by
  simp only [inlK]
  rw [Finset.sum_eq_single (⟨s, hs⟩ : KIdxDeg k)]
  · simp only [kSingle, ite_true]
  · intro t _ hne
    have h1 : t.1 ≠ s := fun he => hne (Subtype.ext he)
    simp only [kSingle, if_neg h1, Finsupp.sum_zero_index]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma inlK_kSingle_single (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ)
    (m : Fin 3 → ℤ) (c : ℤ) (s : KIdx) (hs : s.deg = k) :
    inlK A k n (kSingle s (Finsupp.single m c)) =
      Finsupp.single (⟨n, m⟩, Sum.inl ⟨s, hs⟩) c := by
  rw [inlK_kSingle A k n s hs, Finsupp.sum_single_index (by simp)]

lemma inrK_zero (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) :
    inrK A k n 0 = 0 := by simp [inrK]

lemma inrK_add (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) (u v : KChain) :
    inrK A k n (u + v) = inrK A k n u + inrK A k n v := by
  simp only [inrK, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])

lemma inrK_sub (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) (u v : KChain) :
    inrK A k n (u - v) = inrK A k n u - inrK A k n v := by
  have h := inrK_add A k n (u - v) v; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma inrK_kSingle (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ)
    (s : KIdx) (hs : s.deg = k) (p : Z3Poly) :
    inrK A k n (kSingle s p) =
      p.sum fun m c => Finsupp.single (⟨n, m⟩, Sum.inr ⟨s, hs⟩) c := by
  simp only [inrK]
  rw [Finset.sum_eq_single (⟨s, hs⟩ : KIdxDeg k)]
  · simp only [kSingle, ite_true]
  · intro t _ hne
    have h1 : t.1 ≠ s := fun he => hne (Subtype.ext he)
    simp only [kSingle, if_neg h1, Finsupp.sum_zero_index]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma inrK_kSingle_single (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ)
    (m : Fin 3 → ℤ) (c : ℤ) (s : KIdx) (hs : s.deg = k) :
    inrK A k n (kSingle s (Finsupp.single m c)) =
      Finsupp.single (⟨n, m⟩, Sum.inr ⟨s, hs⟩) c := by
  rw [inrK_kSingle A k n s hs, Finsupp.sum_single_index (by simp)]

lemma evalC_inlK {R : Type} [CommRing R] (A : Matrix.GeneralLinearGroup (Fin 3) ℤ)
    (k : ℕ) (n : ℤ) (u : KChain) (φ : PBasis k → R) :
    evalC φ (inlK A k n u) =
      ∑ s : KIdxDeg k, ((epsPoly (u s.1) : ℤ) : R) * φ (Sum.inl s) := by
  simp only [inlK]
  have hsum : ∀ (S : Finset (KIdxDeg k)) (f : KIdxDeg k → FreeMod (NormalGamma A) (PBasis k)),
      evalC φ (∑ s ∈ S, f s) = ∑ s ∈ S, evalC φ (f s) := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => exact evalC_zero φ
    | insert a S ha ih => rw [Finset.sum_insert ha, evalC_add, ih, Finset.sum_insert ha]
  rw [hsum]
  refine Finset.sum_congr rfl fun s _ => ?_
  induction u s.1 using Finsupp.induction_linear with
  | zero => simp [evalC_zero, epsPoly_zero]
  | add p₁ p₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      evalC_add, h₁, h₂, epsPoly_add, Int.cast_add, add_mul]
  | single m c =>
    rw [Finsupp.sum_single_index (by simp), evalC_single, epsPoly_single]

lemma evalC_inrK {R : Type} [CommRing R] (A : Matrix.GeneralLinearGroup (Fin 3) ℤ)
    (k : ℕ) (n : ℤ) (u : KChain) (φ : PBasis (k + 1) → R) :
    evalC φ (inrK A k n u) =
      ∑ s : KIdxDeg k, ((epsPoly (u s.1) : ℤ) : R) * φ (Sum.inr s) := by
  simp only [inrK]
  have hsum : ∀ (S : Finset (KIdxDeg k))
      (f : KIdxDeg k → FreeMod (NormalGamma A) (PBasis (k + 1))),
      evalC φ (∑ s ∈ S, f s) = ∑ s ∈ S, evalC φ (f s) := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => exact evalC_zero φ
    | insert a S ha ih => rw [Finset.sum_insert ha, evalC_add, ih, Finset.sum_insert ha]
  rw [hsum]
  refine Finset.sum_congr rfl fun s _ => ?_
  induction u s.1 using Finsupp.induction_linear with
  | zero => simp [evalC_zero, epsPoly_zero]
  | add p₁ p₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      evalC_add, h₁, h₂, epsPoly_add, Int.cast_add, add_mul]
  | single m c =>
    rw [Finsupp.sum_single_index (by simp), evalC_single, epsPoly_single]

def pDB (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
    ∀ k : ℕ, PBasis (k + 1) → FreeMod (NormalGamma A) (PBasis k)
  | 0, Sum.inl s => inlK A 0 0 (dKBasis s.1)
  | 0, Sum.inr s =>
      inlK A 0 (-1) (koszulLift A.val s.1) - inlK A 0 0 (kSingle s.1 z3One)
  | r + 1, Sum.inl s => inlK A (r + 1) 0 (dKBasis s.1)
  | r + 1, Sum.inr s =>
      inlK A (r + 1) (-1) (koszulLift A.val s.1) - inlK A (r + 1) 0 (kSingle s.1 z3One) -
        inrK A r 0 (dKBasis s.1)

lemma pDB_inl (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (s : KIdxDeg (k + 1)) :
    pDB A k (Sum.inl s) = inlK A k 0 (dKBasis s.1) := by
  cases k <;> rfl

lemma liftG_mul_inlK (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ)
    (n : ℤ) (m : Fin 3 → ℤ) (c : ℤ) (u : KChain) :
    ((inlK A k 0 u).sum fun ⟨h, b⟩ d => Finsupp.single (⟨n, m⟩ * h, b) (c * d)) =
      inlK A k n (fun t => z3Mul (Finsupp.single m c) (u t)) := by
  simp only [inlK]
  have hfin : ∀ (S : Finset (KIdxDeg k)) (f : KIdxDeg k → FreeMod (NormalGamma A) (PBasis k)),
      ((∑ s ∈ S, f s).sum fun ⟨h, b⟩ d =>
        Finsupp.single ((⟨n, m⟩ : NormalGamma A) * h, b) (c * d)) =
      ∑ s ∈ S, (f s).sum fun ⟨h, b⟩ d =>
        Finsupp.single ((⟨n, m⟩ : NormalGamma A) * h, b) (c * d) := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
        ih, Finset.sum_insert ha]
  rw [hfin]
  refine Finset.sum_congr rfl fun t _ => ?_
  induction u t.1 using Finsupp.induction_linear with
  | zero => simp [z3Mul_zero]
  | add p₁ p₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
      h₁, h₂, z3Mul_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])]
  | single dm dc =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    dsimp only
    rw [ngMul_zero_turn, z3Mul_single, Finsupp.sum_single_index (by simp)]

lemma liftG_mul_inlK_neg1 (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ)
    (n : ℤ) (m : Fin 3 → ℤ) (c : ℤ) (u : KChain) :
    ((inlK A k (-1) u).sum fun ⟨h, b⟩ d => Finsupp.single (⟨n, m⟩ * h, b) (c * d)) =
      inlK A k (n - 1) (fun t => z3Mul (mapAPoly A.val (Finsupp.single m c)) (u t)) := by
  simp only [inlK]
  have hfin : ∀ (S : Finset (KIdxDeg k)) (f : KIdxDeg k → FreeMod (NormalGamma A) (PBasis k)),
      ((∑ s ∈ S, f s).sum fun ⟨h, b⟩ d =>
        Finsupp.single ((⟨n, m⟩ : NormalGamma A) * h, b) (c * d)) =
      ∑ s ∈ S, (f s).sum fun ⟨h, b⟩ d =>
        Finsupp.single ((⟨n, m⟩ : NormalGamma A) * h, b) (c * d) := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
        ih, Finset.sum_insert ha]
  rw [hfin]
  refine Finset.sum_congr rfl fun t _ => ?_
  induction u t.1 using Finsupp.induction_linear with
  | zero => simp [z3Mul_zero]
  | add p₁ p₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
      h₁, h₂, z3Mul_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])]
  | single dm dc =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    dsimp only
    rw [ngMul_neg_one_turn, mapAPoly_single, z3Mul_single, Finsupp.sum_single_index (by simp)]

lemma liftG_mul_inrK (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ)
    (n : ℤ) (m : Fin 3 → ℤ) (c : ℤ) (u : KChain) :
    ((inrK A k 0 u).sum fun ⟨h, b⟩ d => Finsupp.single (⟨n, m⟩ * h, b) (c * d)) =
      inrK A k n (fun t => z3Mul (Finsupp.single m c) (u t)) := by
  simp only [inrK]
  have hfin : ∀ (S : Finset (KIdxDeg k))
      (f : KIdxDeg k → FreeMod (NormalGamma A) (PBasis (k + 1))),
      ((∑ s ∈ S, f s).sum fun ⟨h, b⟩ d =>
        Finsupp.single ((⟨n, m⟩ : NormalGamma A) * h, b) (c * d)) =
      ∑ s ∈ S, (f s).sum fun ⟨h, b⟩ d =>
        Finsupp.single ((⟨n, m⟩ : NormalGamma A) * h, b) (c * d) := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
        ih, Finset.sum_insert ha]
  rw [hfin]
  refine Finset.sum_congr rfl fun t _ => ?_
  induction u t.1 using Finsupp.induction_linear with
  | zero => simp [z3Mul_zero]
  | add p₁ p₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
      h₁, h₂, z3Mul_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])]
  | single dm dc =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    dsimp only
    rw [ngMul_zero_turn, z3Mul_single, Finsupp.sum_single_index (by simp)]

lemma liftG_pDB_inlK (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ)
    (u : KChain) (hu : ∀ s : KIdx, s.deg ≠ k + 1 → u s = 0) :
    liftG (pDB A k) (inlK A (k + 1) n u) = inlK A k n (dK u) := by
  have hsingle : ∀ (s : KIdx) (hs : s.deg = k + 1) (p : Z3Poly),
      liftG (pDB A k) (inlK A (k + 1) n (kSingle s p)) = inlK A k n (dK (kSingle s p)) := by
    intro s hs p
    induction p using Finsupp.induction_linear with
    | zero =>
      have hk0 : kSingle s 0 = 0 := by funext t; simp [kSingle]
      rw [hk0, inlK_zero, liftG_zero, dK_zero, inlK_zero]
    | add p₁ p₂ h₁ h₂ =>
      have hka : kSingle s (p₁ + p₂) = kSingle s p₁ + kSingle s p₂ := by
        funext t; by_cases ht : t = s <;> simp [kSingle, ht]
      rw [hka, inlK_add, liftG_add, dK_add, inlK_add, h₁, h₂]
    | single m c =>
      rw [inlK_kSingle_single A (k + 1) n m c s hs, liftG_single, pDB_inl, liftG_mul_inlK,
        dK_kSingle]
  have hfin : ∀ S : Finset KIdx,
      (∀ s ∈ S, s.deg = k + 1) →
      liftG (pDB A k) (inlK A (k + 1) n (∑ s ∈ S, kSingle s (u s))) =
        inlK A k n (dK (∑ s ∈ S, kSingle s (u s))) := by
    intro S hS; classical
    induction S using Finset.induction_on with
    | empty => simp [inlK_zero, liftG_zero, dK_zero]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, inlK_add, liftG_add, dK_add, inlK_add,
        hsingle a (hS a (Finset.mem_insert_self a S)) (u a),
        ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))]
  have hu_eq : u = ∑ s ∈ Finset.univ.filter (fun s : KIdx => s.deg = k + 1), kSingle s (u s) := by
    funext t
    rw [Finset.sum_apply]
    by_cases ht : t.deg = k + 1
    · rw [Finset.sum_eq_single t]
      · simp [kSingle]
      · intro s _ hne; simp [kSingle, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩) h
    · rw [hu t ht, Finset.sum_eq_zero]
      intro s hs
      have hsd := (Finset.mem_filter.mp hs).2
      have hne : t ≠ s := fun he => ht (he ▸ hsd)
      simp [kSingle, hne]
  conv_lhs => rw [hu_eq]
  conv_rhs => rw [hu_eq]
  exact hfin _ (fun s hs => (Finset.mem_filter.mp hs).2)

lemma evalSemiK_kSingle (A : Matrix (Fin 3) (Fin 3) ℤ) (f : KIdx → KChain) (s : KIdx) (p : Z3Poly) :
    evalSemiK A f (kSingle s p) = fun t => z3Mul (mapAPoly A p) (f s t) := by
  funext t
  simp only [evalSemiK]
  rw [Finset.sum_eq_single s]
  · simp [kSingle]
  · intro r _ hne; simp [kSingle, hne, mapAPoly_zero, zero_z3Mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma liftG_pDB_inrK_zero (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (n : ℤ)
    (u : KChain) (hu : ∀ s : KIdx, s.deg ≠ 0 → u s = 0) :
    liftG (pDB A 0) (inrK A 0 n u) =
      inlK A 0 (n - 1) (evalSemiK A.val (koszulLift A.val) u) - inlK A 0 n u := by
  have hu_eq : u = kSingle .e0 (u .e0) := by
    funext t; cases t <;> simp [kSingle]
    all_goals exact hu _ (by decide)
  rw [hu_eq]
  induction u .e0 using Finsupp.induction_linear with
  | zero =>
    have hk0 : kSingle .e0 0 = 0 := by funext t; simp [kSingle]
    rw [hk0, inrK_zero, liftG_zero, evalSemiK_zero, inlK_zero, inlK_zero, sub_self]
  | add p₁ p₂ h₁ h₂ =>
    have hka : kSingle .e0 (p₁ + p₂) = kSingle .e0 p₁ + kSingle .e0 p₂ := by
      funext t; by_cases ht : t = .e0 <;> simp [kSingle, ht]
    rw [hka, inrK_add, liftG_add, evalSemiK_add, inlK_add, inlK_add, h₁, h₂]; abel
  | single m c =>
    rw [inrK_kSingle_single A 0 n m c .e0 rfl, liftG_single]
    simp only [pDB]
    rw [sub_eq_add_neg, Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp only [mul_add, Finsupp.single_add])]
    have hneg : ((-inlK A 0 0 (kSingle .e0 z3One)).sum
        fun ⟨(h : NormalGamma A), b⟩ d =>
          (Finsupp.single ((⟨n, m⟩ : NormalGamma A) * h, b) (c * d) :
            FreeMod (NormalGamma A) (PBasis 0))) =
        - ((inlK A 0 0 (kSingle .e0 z3One)).sum fun ⟨(h : NormalGamma A), b⟩ d =>
          (Finsupp.single ((⟨n, m⟩ : NormalGamma A) * h, b) (c * d) :
            FreeMod (NormalGamma A) (PBasis 0))) := by
      rw [← inlK_neg, liftG_mul_inlK, liftG_mul_inlK, ← inlK_neg]
      congr 1; funext t; simp [z3Mul_neg]
    rw [hneg, liftG_mul_inlK_neg1, liftG_mul_inlK, evalSemiK_kSingle, ← sub_eq_add_neg]
    congr 1
    congr 1; funext t; by_cases ht : t = .e0 <;> simp [kSingle, ht, z3Mul_one, z3Mul_zero]

lemma liftG_pDB_inrK_succ (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (r : ℕ) (n : ℤ)
    (u : KChain) (hu : ∀ s : KIdx, s.deg ≠ r + 1 → u s = 0) :
    liftG (pDB A (r + 1)) (inrK A (r + 1) n u) =
      inlK A (r + 1) (n - 1) (evalSemiK A.val (koszulLift A.val) u) -
        inlK A (r + 1) n u - inrK A r n (dK u) := by
  have hsingle : ∀ (s : KIdx) (hs : s.deg = r + 1) (p : Z3Poly),
      liftG (pDB A (r + 1)) (inrK A (r + 1) n (kSingle s p)) =
        inlK A (r + 1) (n - 1) (evalSemiK A.val (koszulLift A.val) (kSingle s p)) -
          inlK A (r + 1) n (kSingle s p) - inrK A r n (dK (kSingle s p)) := by
    intro s hs p
    induction p using Finsupp.induction_linear with
    | zero =>
      have hk0 : kSingle s 0 = 0 := by funext t; simp [kSingle]
      rw [hk0, inrK_zero, liftG_zero, evalSemiK_zero, dK_zero, inlK_zero, inlK_zero, inrK_zero]
      simp
    | add p₁ p₂ h₁ h₂ =>
      have hka : kSingle s (p₁ + p₂) = kSingle s p₁ + kSingle s p₂ := by
        funext t; by_cases ht : t = s <;> simp [kSingle, ht]
      rw [hka, inrK_add, liftG_add, evalSemiK_add, dK_add, inlK_add, inlK_add, inrK_add, h₁, h₂]
      abel
    | single m c =>
      rw [inrK_kSingle_single A (r + 1) n m c s hs, liftG_single]
      simp only [pDB]
      have hsub_sum : ∀ (x y : FreeMod (NormalGamma A) (PBasis (r + 1))),
          ((x - y).sum fun ⟨h, b⟩ d =>
            Finsupp.single ((⟨n, m⟩ : NormalGamma A) * h, b) (c * d)) =
          (x.sum fun ⟨h, b⟩ d => Finsupp.single ((⟨n, m⟩ : NormalGamma A) * h, b) (c * d)) -
          (y.sum fun ⟨h, b⟩ d => Finsupp.single ((⟨n, m⟩ : NormalGamma A) * h, b) (c * d)) := by
        intro x y
        have hadd := Finsupp.sum_add_index' (f := x - y) (g := y)
          (h := fun (⟨h, b⟩ : NormalGamma A × PBasis (r + 1)) (d : ℤ) =>
            Finsupp.single ((⟨n, m⟩ : NormalGamma A) * h, b) (c * d))
          (fun _ => by simp) (fun _ _ _ => by simp only [mul_add, Finsupp.single_add])
        rw [sub_add_cancel] at hadd
        exact eq_sub_of_add_eq hadd.symm
      rw [hsub_sum, hsub_sum, liftG_mul_inlK_neg1, liftG_mul_inlK, liftG_mul_inrK,
        evalSemiK_kSingle, dK_kSingle]
      congr 1; congr 1; congr 1
      funext t; by_cases ht : t = s <;> simp [kSingle, ht, z3Mul_one, z3Mul_zero]
  have hfin : ∀ S : Finset KIdx,
      (∀ s ∈ S, s.deg = r + 1) →
      liftG (pDB A (r + 1)) (inrK A (r + 1) n (∑ s ∈ S, kSingle s (u s))) =
        inlK A (r + 1) (n - 1) (evalSemiK A.val (koszulLift A.val) (∑ s ∈ S, kSingle s (u s))) -
          inlK A (r + 1) n (∑ s ∈ S, kSingle s (u s)) -
          inrK A r n (dK (∑ s ∈ S, kSingle s (u s))) := by
    intro S hS; classical
    induction S using Finset.induction_on with
    | empty => simp [inrK_zero, liftG_zero, evalSemiK_zero, dK_zero, inlK_zero]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, inrK_add, liftG_add, evalSemiK_add, dK_add, inlK_add, inlK_add,
        inrK_add, hsingle a (hS a (Finset.mem_insert_self a S)) (u a),
        ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))]
      abel
  have hu_eq : u = ∑ s ∈ Finset.univ.filter (fun s : KIdx => s.deg = r + 1), kSingle s (u s) := by
    funext t
    rw [Finset.sum_apply]
    by_cases ht : t.deg = r + 1
    · rw [Finset.sum_eq_single t]
      · simp [kSingle]
      · intro s _ hne; simp [kSingle, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩) h
    · rw [hu t ht, Finset.sum_eq_zero]
      intro s hs
      have hsd := (Finset.mem_filter.mp hs).2
      have hne : t ≠ s := fun he => ht (he ▸ hsd)
      simp [kSingle, hne]
  conv_lhs => rw [hu_eq]
  conv_rhs => rw [hu_eq]
  exact hfin _ (fun s hs => (Finset.mem_filter.mp hs).2)

lemma dK_kSingle_one (s : KIdx) : dK (kSingle s z3One) = dKBasis s := by
  rw [dK_kSingle]; funext t; exact one_z3Mul _

lemma pDB_d_d (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (b : PBasis (k + 2)) :
    liftG (pDB A k) (pDB A (k + 1) b) = 0 := by
  cases b with
  | inl s =>
    rw [pDB_inl, liftG_pDB_inlK A k 0 (dKBasis s.1)
      (fun t ht => by by_contra h; exact ht (by have := dKBasis_deg s.1 t h; omega)),
      dK_dKBasis, inlK_zero]
  | inr s =>
    change KIdxDeg (k + 1) at s
    simp only [pDB, liftG_sub]
    rw [liftG_pDB_inlK A k (-1) (koszulLift A.val s.1)
        (fun t ht => koszulLift_deg A.val s.1 t (by have := s.2; omega)),
      liftG_pDB_inlK A k 0 (kSingle s.1 z3One)
        (fun t ht => if he : t = s.1 then absurd (he ▸ s.2) ht else if_neg he),
      dK_koszulLift, dK_kSingle_one]
    cases k with
    | zero =>
      rw [liftG_pDB_inrK_zero A 0 (dKBasis s.1)
        (fun t ht => by
          by_contra h; exact ht (by have := dKBasis_deg s.1 t h; have := s.2; omega))]
      simp only [zero_sub]
      abel
    | succ r =>
      rw [liftG_pDB_inrK_succ A r 0 (dKBasis s.1)
        (fun t ht => by
          by_contra h; exact ht (by have := dKBasis_deg s.1 t h; have := s.2; omega)),
        dK_dKBasis, inrK_zero]
      simp only [zero_sub]
      abel

def pEpsB : PBasis 0 → ℤ
  | Sum.inl _ => 1
  | Sum.inr e => e.elim

def pEta0 (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) : FreeMod (NormalGamma A) (PBasis 0) :=
  Finsupp.single (1, Sum.inl ⟨.e0, rfl⟩) 1

lemma pEps_eta0 (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) : evalC pEpsB (pEta0 A) = 1 := by
  simp [pEta0, evalC_single, pEpsB]

lemma pEps_d0 (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (b : PBasis 1) :
    evalC pEpsB (pDB A 0 b) = 0 := by
  cases b with
  | inl s =>
    simp only [pDB, evalC_inlK]
    rw [Finset.sum_eq_single (⟨.e0, rfl⟩ : KIdxDeg 0)]
    · simp only [pEpsB, mul_one, Int.cast_id]
      have h : dKBasis s.1 .e0 = dK (kSingle s.1 z3One) .e0 := by rw [dK_kSingle_one]
      rw [h, epsPoly_dK_e0]
    · rintro ⟨t, ht⟩ _ hne; cases t <;> simp [KIdx.deg] at ht; exact absurd rfl hne
    · intro h; exact absurd (Finset.mem_univ _) h
  | inr s =>
    rcases s with ⟨s, hs⟩
    cases s <;> simp [KIdx.deg] at hs
    simp only [pDB, evalC_sub, evalC_inlK]
    rw [Finset.sum_eq_single (⟨.e0, rfl⟩ : KIdxDeg 0),
      Finset.sum_eq_single (⟨.e0, rfl⟩ : KIdxDeg 0)]
    · simp [pEpsB, eps_koszulLift, extMatEntry, kSingle, z3One, epsPoly_single]
    · rintro ⟨t, ht⟩ _ hne; cases t <;> simp [KIdx.deg] at ht; exact absurd rfl hne
    · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨t, ht⟩ _ hne; cases t <;> simp [KIdx.deg] at ht; exact absurd rfl hne
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Contracting homotopy `pS` on `PRes A` -/

def tauTele (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (n : ℤ) (c : ℤ) :
    FreeMod (NormalGamma A) (PBasis 1) :=
  if 0 ≤ n then
    - ∑ j ∈ Finset.range n.toNat,
        Finsupp.single (⟨(j : ℤ) + 1, 0⟩, Sum.inr ⟨.e0, rfl⟩) c
  else
    ∑ j ∈ Finset.range (-n).toNat,
      Finsupp.single (⟨n + (j : ℤ) + 1, 0⟩, Sum.inr ⟨.e0, rfl⟩) c

lemma tauTele_zero_coeff (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (n : ℤ) :
    tauTele A n 0 = 0 := by
  simp [tauTele]

lemma tauTele_add_coeff (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (n c₁ c₂ : ℤ) :
    tauTele A n (c₁ + c₂) = tauTele A n c₁ + tauTele A n c₂ := by
  simp only [tauTele]
  split_ifs
  · rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun _ _ => Finsupp.single_add _ _ _
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finsupp.single_add _ _ _

lemma tauTele_smul_coeff (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (n a c : ℤ) :
    tauTele A n (a * c) = a • tauTele A n c := by
  simp only [tauTele]
  split_ifs
  · rw [smul_neg, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ => by rw [Finsupp.smul_single, smul_eq_mul]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ => by rw [Finsupp.smul_single, smul_eq_mul]

lemma liftG_pDB_zero_inr_e0 (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (j c : ℤ) :
    liftG (pDB A 0) (Finsupp.single (⟨j, 0⟩, Sum.inr ⟨.e0, rfl⟩) c) =
      Finsupp.single (⟨j - 1, 0⟩, Sum.inl ⟨.e0, rfl⟩) c -
        Finsupp.single (⟨j, 0⟩, Sum.inl ⟨.e0, rfl⟩) c := by
  have he0 : KIdx.e0.deg = 0 := rfl
  rw [← inrK_kSingle_single A 0 j 0 c .e0 he0, liftG_pDB_inrK_zero A j
    (kSingle .e0 (Finsupp.single 0 c))
    (fun t ht => if he : t = .e0 then absurd (he ▸ he0) ht else if_neg he)]
  rw [evalSemiK_kSingle, mapAPoly_single, Matrix.mulVec_zero]
  have h1 : (fun t => z3Mul (Finsupp.single (0 : Fin 3 → ℤ) c) (koszulLift A.val .e0 t)) =
      kSingle .e0 (Finsupp.single 0 c) := by
    funext t
    cases t <;>
      simp [koszulLift, koszulLift2, koszulLift1, kSingle, z3Mul_one, z3Mul_zero]
  rw [h1, inlK_kSingle_single A 0 (j - 1) 0 c .e0 he0, inlK_kSingle_single A 0 j 0 c .e0 he0]

lemma liftG_pDB_tauTele (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (n c : ℤ) :
    liftG (pDB A 0) (tauTele A n c) =
      Finsupp.single (⟨n, 0⟩, Sum.inl ⟨.e0, rfl⟩) c -
        Finsupp.single (⟨0, 0⟩, Sum.inl ⟨.e0, rfl⟩) c := by
  have hsum : ∀ (S : Finset ℕ) (f : ℕ → FreeMod (NormalGamma A) (PBasis 1)),
      liftG (pDB A 0) (∑ j ∈ S, f j) = ∑ j ∈ S, liftG (pDB A 0) (f j) := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => simp [liftG_zero]
    | insert a S ha ih => rw [Finset.sum_insert ha, liftG_add, ih, Finset.sum_insert ha]
  simp only [tauTele]
  split_ifs with hn
  · have hneg : liftG (pDB A 0) (- ∑ j ∈ Finset.range n.toNat,
        Finsupp.single (⟨(j : ℤ) + 1, 0⟩, Sum.inr ⟨.e0, rfl⟩) c) =
        - ∑ j ∈ Finset.range n.toNat,
          (Finsupp.single (⟨(j : ℤ), 0⟩, Sum.inl ⟨.e0, rfl⟩) c -
            Finsupp.single (⟨(j : ℤ) + 1, 0⟩, Sum.inl ⟨.e0, rfl⟩) c) := by
      have hsub := liftG_sub (pDB A 0) 0 (∑ j ∈ Finset.range n.toNat,
        Finsupp.single (⟨(j : ℤ) + 1, 0⟩, Sum.inr ⟨.e0, rfl⟩) c)
      rw [zero_sub, liftG_zero, zero_sub] at hsub
      rw [hsub, hsum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [liftG_pDB_zero_inr_e0, add_sub_cancel_right]
    rw [hneg]
    have htele : ∀ m : ℕ,
        - ∑ j ∈ Finset.range m,
          (Finsupp.single ((⟨(j : ℤ), 0⟩ : NormalGamma A), (Sum.inl ⟨.e0, rfl⟩ : PBasis 0)) c -
            Finsupp.single ((⟨(j : ℤ) + 1, 0⟩ : NormalGamma A),
              (Sum.inl ⟨.e0, rfl⟩ : PBasis 0)) c) =
        Finsupp.single ((⟨(m : ℤ), 0⟩ : NormalGamma A), (Sum.inl ⟨.e0, rfl⟩ : PBasis 0)) c -
          Finsupp.single ((⟨0, 0⟩ : NormalGamma A), (Sum.inl ⟨.e0, rfl⟩ : PBasis 0)) c := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, neg_add, ih]; push_cast; abel
    rw [htele, Int.toNat_of_nonneg hn]
  · rw [hsum]
    have hterm : ∑ j ∈ Finset.range (-n).toNat,
        liftG (pDB A 0) (Finsupp.single (⟨n + (j : ℤ) + 1, 0⟩, Sum.inr ⟨.e0, rfl⟩) c) =
        ∑ j ∈ Finset.range (-n).toNat,
          (Finsupp.single (⟨n + (j : ℤ), 0⟩, Sum.inl ⟨.e0, rfl⟩) c -
            Finsupp.single (⟨n + (j : ℤ) + 1, 0⟩, Sum.inl ⟨.e0, rfl⟩) c) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [liftG_pDB_zero_inr_e0, add_sub_cancel_right]
    rw [hterm]
    have htele : ∀ m : ℕ,
        ∑ j ∈ Finset.range m,
          (Finsupp.single ((⟨n + (j : ℤ), 0⟩ : NormalGamma A), (Sum.inl ⟨.e0, rfl⟩ : PBasis 0)) c -
            Finsupp.single ((⟨n + (j : ℤ) + 1, 0⟩ : NormalGamma A),
              (Sum.inl ⟨.e0, rfl⟩ : PBasis 0)) c) =
        Finsupp.single ((⟨n, 0⟩ : NormalGamma A), (Sum.inl ⟨.e0, rfl⟩ : PBasis 0)) c -
          Finsupp.single ((⟨n + (m : ℤ), 0⟩ : NormalGamma A),
            (Sum.inl ⟨.e0, rfl⟩ : PBasis 0)) c := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]; push_cast; abel
    rw [htele, Int.toNat_of_nonneg (by omega), add_neg_cancel]

lemma tauTele_sub (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (n c : ℤ) :
    tauTele A (n - 1) c - tauTele A n c =
      Finsupp.single (⟨n, 0⟩, Sum.inr ⟨.e0, rfl⟩) c := by
  simp only [tauTele]
  by_cases h1 : 0 ≤ n - 1
  · have h2 : 0 ≤ n := by omega
    rw [if_pos h1, if_pos h2]
    have hm : n.toNat = (n - 1).toNat + 1 := by omega
    rw [hm, Finset.sum_range_succ]
    have hv : (((n - 1).toNat : ℤ) + 1) = n := by omega
    rw [hv]; abel
  · by_cases h2 : 0 ≤ n
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
    · rw [if_neg h1, if_neg h2]
      have hm : (-(n - 1)).toNat = (-n).toNat + 1 := by omega
      rw [hm, Finset.sum_range_succ']
      have h0 : n - 1 + (0 : ℕ) + 1 = n := by omega
      rw [h0]
      have hshift : ∑ k ∈ Finset.range (-n).toNat,
          Finsupp.single ((⟨n - 1 + ((k + 1 : ℕ) : ℤ) + 1, 0⟩ : NormalGamma A),
            (Sum.inr ⟨.e0, rfl⟩ : PBasis 1)) c =
          ∑ k ∈ Finset.range (-n).toNat,
            Finsupp.single ((⟨n + (k : ℤ) + 1, 0⟩ : NormalGamma A),
              (Sum.inr ⟨.e0, rfl⟩ : PBasis 1)) c := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : n - 1 + ((k + 1 : ℕ) : ℤ) + 1 = n + (k : ℤ) + 1 := by push_cast; omega
        rw [hk]
      rw [hshift]; abel

def pSMono (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
    ∀ (k : ℕ), NormalGamma A → PBasis k → ℤ → FreeMod (NormalGamma A) (PBasis (k + 1))
  | 0, g, Sum.inl s, c =>
      inlK A 1 g.turn (sKMono g.vec c s.1) + tauTele A g.turn c
  | 0, _, Sum.inr e, _ => e.elim
  | r + 1, g, Sum.inl s, c =>
      inlK A (r + 2) g.turn (sKMono g.vec c s.1)
  | r + 1, g, Sum.inr s, c =>
      inlK A (r + 2) (g.turn - 1)
          (sK (evalSemiK A.val (koszulLift A.val) (sKMono g.vec c s.1))) -
        inrK A (r + 1) g.turn (sKMono g.vec c s.1)

lemma pSMono_zero (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ)
    (g : NormalGamma A) (b : PBasis k) : pSMono A k g b 0 = 0 := by
  cases k with
  | zero =>
    cases b with
    | inl s =>
      have hs0 : sKMono g.vec 0 s.1 = 0 := funext fun t => sKMono_zero g.vec s.1 t
      simp [pSMono, hs0, inlK_zero, tauTele_zero_coeff]
    | inr e => exact e.elim
  | succ r =>
    cases b with
    | inl s =>
      have hs0 : sKMono g.vec 0 s.1 = 0 := funext fun t => sKMono_zero g.vec s.1 t
      simp [pSMono, hs0, inlK_zero]
    | inr s =>
      have hs0 : sKMono g.vec 0 s.1 = 0 := funext fun t => sKMono_zero g.vec s.1 t
      simp [pSMono, hs0, evalSemiK_zero, sK_zero, inlK_zero, inrK_zero]

lemma pSMono_add (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ)
    (g : NormalGamma A) (b : PBasis k) (c₁ c₂ : ℤ) :
    pSMono A k g b (c₁ + c₂) = pSMono A k g b c₁ + pSMono A k g b c₂ := by
  cases k with
  | zero =>
    cases b with
    | inl s =>
      have hsa : sKMono g.vec (c₁ + c₂) s.1 = sKMono g.vec c₁ s.1 + sKMono g.vec c₂ s.1 :=
        funext fun t => sKMono_add g.vec c₁ c₂ s.1 t
      simp only [pSMono, hsa, inlK_add, tauTele_add_coeff]; abel
    | inr e => exact e.elim
  | succ r =>
    cases b with
    | inl s =>
      have hsa : sKMono g.vec (c₁ + c₂) s.1 = sKMono g.vec c₁ s.1 + sKMono g.vec c₂ s.1 :=
        funext fun t => sKMono_add g.vec c₁ c₂ s.1 t
      simp only [pSMono, hsa, inlK_add]
    | inr s =>
      have hsa : sKMono g.vec (c₁ + c₂) s.1 = sKMono g.vec c₁ s.1 + sKMono g.vec c₂ s.1 :=
        funext fun t => sKMono_add g.vec c₁ c₂ s.1 t
      simp only [pSMono, hsa, evalSemiK_add, sK_add, inlK_add, inrK_add]; abel

lemma inlK_smul_poly (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n a : ℤ) (u : KChain) :
    inlK A k n (fun t => a • u t) = a • inlK A k n u := by
  simp only [inlK, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  induction u s.1 using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ =>
    rw [smul_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      smul_add, h₁, h₂]
  | single m c =>
    rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul]

lemma inrK_smul_poly (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n a : ℤ) (u : KChain) :
    inrK A k n (fun t => a • u t) = a • inrK A k n u := by
  simp only [inrK, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  induction u s.1 using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ =>
    rw [smul_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      smul_add, h₁, h₂]
  | single m c =>
    rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul]

lemma evalSemiK_smul (A : Matrix (Fin 3) (Fin 3) ℤ) (f : KIdx → KChain) (a : ℤ) (u : KChain) :
    evalSemiK A f (fun t => a • u t) = fun t => a • evalSemiK A f u t := by
  funext t
  simp only [evalSemiK, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hm : mapAPoly A (a • u s) = a • mapAPoly A (u s) := by
    induction u s using Finsupp.induction_linear with
    | zero => simp [mapAPoly_zero]
    | add p₁ p₂ h₁ h₂ => rw [smul_add, mapAPoly_add, mapAPoly_add, smul_add, h₁, h₂]
    | single m c =>
      rw [Finsupp.smul_single, smul_eq_mul, mapAPoly_single, mapAPoly_single,
        Finsupp.smul_single, smul_eq_mul]
  rw [hm, smul_z3Mul]

lemma sK_smul (a : ℤ) (u : KChain) : sK (fun t => a • u t) = fun t => a • sK u t := by
  funext t
  simp only [sK, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  induction u s using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ =>
    rw [smul_add,
      Finsupp.sum_add_index' (fun m => sKMono_zero m s t) (fun m c₁ c₂ => sKMono_add m c₁ c₂ s t),
      Finsupp.sum_add_index' (fun m => sKMono_zero m s t) (fun m c₁ c₂ => sKMono_add m c₁ c₂ s t),
      smul_add, h₁, h₂]
  | single m c =>
    rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (sKMono_zero m s t),
      Finsupp.sum_single_index (sKMono_zero m s t), sKMono_mul]

lemma pSMono_mul (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ)
    (g : NormalGamma A) (b : PBasis k) (a c : ℤ) :
    pSMono A k g b (a * c) = a • pSMono A k g b c := by
  cases k with
  | zero =>
    cases b with
    | inl s =>
      have hsm : sKMono g.vec (a * c) s.1 = fun t => a • sKMono g.vec c s.1 t :=
        funext fun t => sKMono_mul g.vec a c s.1 t
      simp only [pSMono, hsm, inlK_smul_poly, tauTele_smul_coeff, smul_add]
    | inr e => exact e.elim
  | succ r =>
    cases b with
    | inl s =>
      have hsm : sKMono g.vec (a * c) s.1 = fun t => a • sKMono g.vec c s.1 t :=
        funext fun t => sKMono_mul g.vec a c s.1 t
      simp only [pSMono, hsm, inlK_smul_poly]
    | inr s =>
      have hsm : sKMono g.vec (a * c) s.1 = fun t => a • sKMono g.vec c s.1 t :=
        funext fun t => sKMono_mul g.vec a c s.1 t
      simp only [pSMono, hsm, evalSemiK_smul, sK_smul, inlK_smul_poly, inrK_smul_poly, smul_sub]

def pS (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) :
    FreeMod (NormalGamma A) (PBasis k) →ₗ[ℤ] FreeMod (NormalGamma A) (PBasis (k + 1)) where
  toFun x := x.sum fun ⟨g, b⟩ c => pSMono A k g b c
  map_add' x y := Finsupp.sum_add_index' (fun ⟨g, b⟩ => pSMono_zero A k g b)
    (fun ⟨g, b⟩ c₁ c₂ => pSMono_add A k g b c₁ c₂)
  map_smul' a x := by
    simp only [RingHom.id_apply]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ =>
      rw [smul_add,
        Finsupp.sum_add_index' (fun ⟨g, b⟩ => pSMono_zero A k g b)
          (fun ⟨g, b⟩ c₁ c₂ => pSMono_add A k g b c₁ c₂),
        Finsupp.sum_add_index' (fun ⟨g, b⟩ => pSMono_zero A k g b)
          (fun ⟨g, b⟩ c₁ c₂ => pSMono_add A k g b c₁ c₂),
        smul_add, h₁, h₂]
    | single p c =>
      cases p with | mk g b =>
      rw [Finsupp.smul_single, smul_eq_mul,
        Finsupp.sum_single_index (by dsimp only; exact pSMono_zero A k g b),
        Finsupp.sum_single_index (by dsimp only; exact pSMono_zero A k g b), pSMono_mul]

lemma pS_single (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ)
    (g : NormalGamma A) (b : PBasis k) (c : ℤ) :
    pS A k (Finsupp.single (g, b) c) = pSMono A k g b c := by
  simp only [pS, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum_single_index (by dsimp only; exact pSMono_zero A k g b)]

lemma pS_inlK_zero (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (n : ℤ)
    (u : KChain) (hu : ∀ s : KIdx, s.deg ≠ 0 → u s = 0) :
    pS A 0 (inlK A 0 n u) = inlK A 1 n (sK u) + tauTele A n (epsPoly (u .e0)) := by
  have hu_eq : u = kSingle .e0 (u .e0) := by
    funext t; cases t <;> simp [kSingle]
    all_goals exact hu _ (by decide)
  rw [hu_eq]
  induction u .e0 using Finsupp.induction_linear with
  | zero =>
    have hk0 : kSingle .e0 0 = 0 := by funext t; simp [kSingle]
    rw [hk0, inlK_zero, map_zero, sK_zero, inlK_zero]
    simp only [Pi.zero_apply, epsPoly_zero, tauTele_zero_coeff, add_zero]
  | add p₁ p₂ h₁ h₂ =>
    have hka : kSingle .e0 (p₁ + p₂) = kSingle .e0 p₁ + kSingle .e0 p₂ := by
      funext t; by_cases ht : t = .e0 <;> simp [kSingle, ht]
    rw [hka, inlK_add, map_add, sK_add, inlK_add, h₁, h₂]
    simp only [kSingle, ite_true, Pi.add_apply, epsPoly_add, tauTele_add_coeff]
    abel
  | single m c =>
    rw [inlK_kSingle_single A 0 n m c .e0 rfl, pS_single, pSMono, sK_kSingle_single]
    simp only [kSingle, ite_true, epsPoly_single]

lemma pS_inlK_succ (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (r : ℕ) (n : ℤ)
    (u : KChain) (hu : ∀ s : KIdx, s.deg ≠ r + 1 → u s = 0) :
    pS A (r + 1) (inlK A (r + 1) n u) = inlK A (r + 2) n (sK u) := by
  have hsingle : ∀ (s : KIdx) (hs : s.deg = r + 1) (p : Z3Poly),
      pS A (r + 1) (inlK A (r + 1) n (kSingle s p)) = inlK A (r + 2) n (sK (kSingle s p)) := by
    intro s hs p
    induction p using Finsupp.induction_linear with
    | zero =>
      have hk0 : kSingle s 0 = 0 := by funext t; simp [kSingle]
      rw [hk0, inlK_zero, map_zero, sK_zero, inlK_zero]
    | add p₁ p₂ h₁ h₂ =>
      have hka : kSingle s (p₁ + p₂) = kSingle s p₁ + kSingle s p₂ := by
        funext t; by_cases ht : t = s <;> simp [kSingle, ht]
      rw [hka, inlK_add, map_add, sK_add, inlK_add, h₁, h₂]
    | single m c =>
      rw [inlK_kSingle_single A (r + 1) n m c s hs, pS_single, pSMono, sK_kSingle_single]
  have hfin : ∀ S : Finset KIdx, (∀ s ∈ S, s.deg = r + 1) →
      pS A (r + 1) (inlK A (r + 1) n (∑ s ∈ S, kSingle s (u s))) =
        inlK A (r + 2) n (sK (∑ s ∈ S, kSingle s (u s))) := by
    intro S hS; classical
    induction S using Finset.induction_on with
    | empty => simp [inlK_zero, sK_zero]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, inlK_add, map_add, sK_add, inlK_add,
        hsingle a (hS a (Finset.mem_insert_self a S)) (u a),
        ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))]
  have hu_eq : u = ∑ s ∈ Finset.univ.filter (fun s : KIdx => s.deg = r + 1), kSingle s (u s) := by
    funext t; rw [Finset.sum_apply]
    by_cases ht : t.deg = r + 1
    · rw [Finset.sum_eq_single t]
      · simp [kSingle]
      · intro s _ hne; simp [kSingle, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩) h
    · rw [hu t ht, Finset.sum_eq_zero]
      intro s hs; have hsd := (Finset.mem_filter.mp hs).2
      simp [kSingle, show t ≠ s from fun he => ht (he ▸ hsd)]
  conv_lhs => rw [hu_eq]
  conv_rhs => rw [hu_eq]
  exact hfin _ (fun s hs => (Finset.mem_filter.mp hs).2)

lemma pS_inrK (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (r : ℕ) (n : ℤ)
    (u : KChain) (hu : ∀ s : KIdx, s.deg ≠ r → u s = 0) :
    pS A (r + 1) (inrK A r n u) =
      inlK A (r + 2) (n - 1) (sK (evalSemiK A.val (koszulLift A.val) (sK u))) -
        inrK A (r + 1) n (sK u) := by
  have hsingle : ∀ (s : KIdx) (hs : s.deg = r) (p : Z3Poly),
      pS A (r + 1) (inrK A r n (kSingle s p)) =
        inlK A (r + 2) (n - 1) (sK (evalSemiK A.val (koszulLift A.val) (sK (kSingle s p)))) -
          inrK A (r + 1) n (sK (kSingle s p)) := by
    intro s hs p
    induction p using Finsupp.induction_linear with
    | zero =>
      have hk0 : kSingle s 0 = 0 := by funext t; simp [kSingle]
      rw [hk0, inrK_zero, map_zero, sK_zero, evalSemiK_zero, sK_zero, inlK_zero, inrK_zero,
        sub_self]
    | add p₁ p₂ h₁ h₂ =>
      have hka : kSingle s (p₁ + p₂) = kSingle s p₁ + kSingle s p₂ := by
        funext t; by_cases ht : t = s <;> simp [kSingle, ht]
      rw [hka, inrK_add, map_add, sK_add, evalSemiK_add, sK_add, inlK_add, inrK_add, h₁, h₂]; abel
    | single m c =>
      rw [inrK_kSingle_single A r n m c s hs, pS_single, sK_kSingle_single]
      rfl
  have hfin : ∀ S : Finset KIdx, (∀ s ∈ S, s.deg = r) →
      pS A (r + 1) (inrK A r n (∑ s ∈ S, kSingle s (u s))) =
        inlK A (r + 2) (n - 1)
            (sK (evalSemiK A.val (koszulLift A.val) (sK (∑ s ∈ S, kSingle s (u s))))) -
          inrK A (r + 1) n (sK (∑ s ∈ S, kSingle s (u s))) := by
    intro S hS; classical
    induction S using Finset.induction_on with
    | empty => simp [inrK_zero, sK_zero, evalSemiK_zero, inlK_zero]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, inrK_add, map_add, sK_add, evalSemiK_add, sK_add, inlK_add,
        inrK_add, hsingle a (hS a (Finset.mem_insert_self a S)) (u a),
        ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))]
      abel
  have hu_eq : u = ∑ s ∈ Finset.univ.filter (fun s : KIdx => s.deg = r), kSingle s (u s) := by
    funext t; rw [Finset.sum_apply]
    by_cases ht : t.deg = r
    · rw [Finset.sum_eq_single t]
      · simp [kSingle]
      · intro s _ hne; simp [kSingle, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩) h
    · rw [hu t ht, Finset.sum_eq_zero]
      intro s hs; have hsd := (Finset.mem_filter.mp hs).2
      simp [kSingle, show t ≠ s from fun he => ht (he ▸ hsd)]
  conv_lhs => rw [hu_eq]
  conv_rhs => rw [hu_eq]
  exact hfin _ (fun s hs => (Finset.mem_filter.mp hs).2)

lemma pS0_hom (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (x : FreeMod (NormalGamma A) (PBasis 0)) :
    liftG (pDB A 0) (pS A 0 x) = x - (evalC pEpsB x) • pEta0 A := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG_zero, evalC_zero]
  | add x₁ x₂ h₁ h₂ => rw [map_add, liftG_add, evalC_add, add_smul, h₁, h₂]; abel
  | single p c =>
    rcases p with ⟨⟨n, m⟩, b⟩
    cases b with
    | inr e => exact e.elim
    | inl s =>
      rcases s with ⟨s, hs⟩
      cases s <;> simp [KIdx.deg] at hs
      have he0 : KIdx.e0.deg = 0 := rfl
      rw [pS_single, pSMono, liftG_add, liftG_pDB_tauTele,
        liftG_pDB_inlK A 0 n _ (fun t ht => by
          by_contra h
          exact ht (by have := sKMono_deg m c .e0 t h; change t.deg = 0 + 1 at this; omega))]
      have hdks : dK (sKMono m c .e0) =
          kSingle .e0 (Finsupp.single m c) - kSingle .e0 (Finsupp.single 0 c) := by
        have h := dK_sK_add_sK_dK (kSingle .e0 (Finsupp.single m c))
        have hd0 : dK (kSingle .e0 (Finsupp.single m c)) = 0 := by
          rw [dK_kSingle]; funext t; simp [dKBasis, z3Mul_zero]
        rw [hd0, sK_zero, add_zero, sK_kSingle_single] at h
        rw [h]; funext t; cases t <;> simp [kSingle, epsPoly_single]
      rw [hdks, inlK_sub, inlK_kSingle_single A 0 n m c .e0 he0,
        inlK_kSingle_single A 0 n 0 c .e0 he0, evalC_single, pEpsB,
        mul_one, pEta0, Finsupp.smul_single, smul_eq_mul, mul_one]
      have h1 : (1 : NormalGamma A) = ⟨0, 0⟩ := rfl
      rw [h1]
      simp only [Int.cast_id]
      abel

lemma sK_kSingle_e0_zero (c : ℤ) : sK (kSingle .e0 (Finsupp.single (0 : Fin 3 → ℤ) c)) = 0 := by
  rw [sK_kSingle_single]
  funext t
  cases t <;> simp [sKMono, foxQ, zero_z3Mul]

lemma pS_hom (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ)
    (x : FreeMod (NormalGamma A) (PBasis (k + 1))) :
    liftG (pDB A (k + 1)) (pS A (k + 1) x) + pS A k (liftG (pDB A k) x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [liftG_zero]
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, liftG_add, liftG_add, map_add]
    calc (liftG (pDB A (k + 1)) (pS A (k + 1) x₁) + liftG (pDB A (k + 1)) (pS A (k + 1) x₂)) +
          (pS A k (liftG (pDB A k) x₁) + pS A k (liftG (pDB A k) x₂))
        = (liftG (pDB A (k + 1)) (pS A (k + 1) x₁) + pS A k (liftG (pDB A k) x₁)) +
          (liftG (pDB A (k + 1)) (pS A (k + 1) x₂) + pS A k (liftG (pDB A k) x₂)) := by abel
      _ = x₁ + x₂ := by rw [h₁, h₂]
  | single p c =>
    rcases p with ⟨⟨n, m⟩, b⟩
    cases b with
    | inl s =>
      let u : KChain := kSingle s.1 (Finsupp.single m c)
      have hu_deg : ∀ t : KIdx, t.deg ≠ k + 1 → u t = 0 := fun t ht =>
        if he : t = s.1 then absurd (he ▸ s.2) ht else if_neg he
      have hu_e0 : u .e0 = 0 := hu_deg .e0 (by simp [KIdx.deg])
      have hdk_deg : ∀ t : KIdx, t.deg ≠ k → dK u t = 0 := fun t ht =>
        dK_deg u (k + 1) hu_deg t (by omega)
      have hsk_deg : ∀ t : KIdx, t.deg ≠ k + 2 → sK u t = 0 := fun t ht =>
        sK_deg u (k + 1) hu_deg t ht
      have hsingle_eq : Finsupp.single ((⟨n, m⟩ : NormalGamma A), Sum.inl s) c =
          inlK A (k + 1) n u := (inlK_kSingle_single A (k + 1) n m c s.1 s.2).symm
      rw [hsingle_eq, pS_inlK_succ A k n u hu_deg, liftG_pDB_inlK A (k + 1) n (sK u) hsk_deg,
        liftG_pDB_inlK A k n u hu_deg]
      have hdk_hom : dK (sK u) + sK (dK u) = u := by
        have h := dK_sK_add_sK_dK u
        rw [hu_e0, epsPoly_zero, Finsupp.single_zero] at h
        have hz : kSingle .e0 (0 : Z3Poly) = 0 := by funext t; simp [kSingle]
        rw [hz, sub_zero] at h; exact h
      cases k with
      | zero =>
        rw [pS_inlK_zero A n (dK u) hdk_deg, epsPoly_dK_e0, tauTele_zero_coeff, add_zero,
          ← inlK_add, hdk_hom]
      | succ r =>
        rw [pS_inlK_succ A r n (dK u) hdk_deg, ← inlK_add, hdk_hom]
    | inr s =>
      let u : KChain := kSingle s.1 (Finsupp.single m c)
      have hu_deg : ∀ t : KIdx, t.deg ≠ k → u t = 0 := fun t ht =>
        if he : t = s.1 then absurd (he ▸ s.2) ht else if_neg he
      have hsk_deg : ∀ t : KIdx, t.deg ≠ k + 1 → sK u t = 0 := fun t ht =>
        sK_deg u k hu_deg t ht
      have hlift_sk_deg : ∀ t : KIdx, t.deg ≠ k + 1 →
          evalSemiK A.val (koszulLift A.val) (sK u) t = 0 :=
        evalSemiK_deg A.val (koszulLift A.val) (sK u) (k + 1) (koszulLift_deg A.val) hsk_deg
      have hsk_lift_sk_deg : ∀ t : KIdx, t.deg ≠ k + 2 →
          sK (evalSemiK A.val (koszulLift A.val) (sK u)) t = 0 :=
        sK_deg _ (k + 1) hlift_sk_deg
      have hlift_u_deg : ∀ t : KIdx, t.deg ≠ k →
          evalSemiK A.val (koszulLift A.val) u t = 0 :=
        evalSemiK_deg A.val (koszulLift A.val) u k (koszulLift_deg A.val) hu_deg
      have hsingle_eq : Finsupp.single ((⟨n, m⟩ : NormalGamma A), Sum.inr s) c =
          inrK A k n u := (inrK_kSingle_single A k n m c s.1 s.2).symm
      rw [hsingle_eq, pS_inrK A k n u hu_deg, liftG_sub,
        liftG_pDB_inlK A (k + 1) (n - 1) _ hsk_lift_sk_deg,
        liftG_pDB_inrK_succ A k n (sK u) hsk_deg]
      have hdks_lift : dK (sK (evalSemiK A.val (koszulLift A.val) (sK u))) -
          evalSemiK A.val (koszulLift A.val) (sK u) =
          - sK (evalSemiK A.val (koszulLift A.val) (dK (sK u))) := by
        have h := dK_sK_add_sK_dK (evalSemiK A.val (koszulLift A.val) (sK u))
        have he0 : evalSemiK A.val (koszulLift A.val) (sK u) .e0 = 0 :=
          hlift_sk_deg .e0 (by simp [KIdx.deg])
        rw [he0, epsPoly_zero, Finsupp.single_zero] at h
        have hz : kSingle .e0 (0 : Z3Poly) = 0 := by funext t; simp [kSingle]
        rw [hz, sub_zero, dK_evalSemiK_koszulLift] at h
        have hsub_neg : ∀ (x y z : KChain), x + y = z → x - z = -y :=
          fun x y z hxy => by rw [← hxy]; abel
        exact hsub_neg _ _ _ h
      cases k with
      | zero =>
        rw [liftG_pDB_inrK_zero A n u hu_deg, map_sub,
          pS_inlK_zero A (n - 1) _ hlift_u_deg, pS_inlK_zero A n u hu_deg]
        rcases s with ⟨s, hs⟩
        cases s <;> simp [KIdx.deg] at hs
        have heps_u : epsPoly (u .e0) = c := by simp [u, kSingle, epsPoly_single]
        have heps_lu : epsPoly (evalSemiK A.val (koszulLift A.val) u .e0) = c := by
          simp only [u, evalSemiK_kSingle, mapAPoly_single]
          have : koszulLift A.val .e0 .e0 = z3One := rfl
          rw [this, z3Mul_one, epsPoly_single]
        rw [heps_u, heps_lu]
        have hdks_u : dK (sK u) = u - kSingle .e0 (Finsupp.single 0 c) := by
          have h := dK_sK_add_sK_dK u
          have hd0 : dK u = 0 := by
            simp only [u, dK_kSingle]; funext t; simp [dKBasis, z3Mul_zero]
          rw [hd0, sK_zero, add_zero, heps_u] at h
          exact h
        have hlift_sub : sK (evalSemiK A.val (koszulLift A.val) (dK (sK u))) =
            sK (evalSemiK A.val (koszulLift A.val) u) := by
          have hsub : evalSemiK A.val (koszulLift A.val) (dK (sK u)) =
              evalSemiK A.val (koszulLift A.val) u - kSingle .e0 (Finsupp.single 0 c) := by
            rw [hdks_u]
            have hadd := evalSemiK_add A.val (koszulLift A.val)
              (u - kSingle .e0 (Finsupp.single 0 c)) (kSingle .e0 (Finsupp.single 0 c))
            rw [sub_add_cancel] at hadd
            have h0 : evalSemiK A.val (koszulLift A.val) (kSingle .e0 (Finsupp.single 0 c)) =
                kSingle .e0 (Finsupp.single 0 c) := by
              rw [evalSemiK_kSingle, mapAPoly_single, Matrix.mulVec_zero]
              funext t
              cases t <;>
                simp [koszulLift, koszulLift2, koszulLift1, kSingle, z3Mul_one, z3Mul_zero]
            rw [h0] at hadd
            exact eq_sub_of_add_eq hadd.symm
          rw [hsub, sK_sub, sK_kSingle_e0_zero, sub_zero]
        have hcancel_inl :
            inlK A 1 (n - 1) (dK (sK (evalSemiK A.val (koszulLift A.val) (sK u)))) -
              inlK A 1 (n - 1) (evalSemiK A.val (koszulLift A.val) (sK u)) +
              inlK A 1 (n - 1) (sK (evalSemiK A.val (koszulLift A.val) u)) = 0 := by
          rw [← inlK_sub, hdks_lift, hlift_sub, inlK_neg, neg_add_cancel]
        have hcancel_inr :
            inrK A 0 n (dK (sK u)) + (tauTele A (n - 1) c - tauTele A n c) = inrK A 0 n u := by
          have he0 : KIdx.e0.deg = 0 := rfl
          rw [hdks_u, inrK_sub, tauTele_sub, inrK_kSingle_single A 0 n 0 c .e0 he0, sub_add_cancel]
        have hrearr : ∀ (a b c1 d e f g : FreeMod (NormalGamma A) (PBasis 1)),
            (a - (b - c1 - d)) + ((e + f) - (c1 + g)) = (a - b + e) + (d + (f - g)) :=
          fun _ _ _ _ _ _ _ => by abel
        rw [hrearr, hcancel_inl, hcancel_inr]; exact zero_add _
      | succ r =>
        have hdk_deg : ∀ t : KIdx, t.deg ≠ r → dK u t = 0 := fun t ht =>
          dK_deg u (r + 1) hu_deg t (by omega)
        rw [liftG_pDB_inrK_succ A r n u hu_deg, map_sub, map_sub,
          pS_inlK_succ A r (n - 1) _ hlift_u_deg, pS_inlK_succ A r n u hu_deg,
          pS_inrK A r n (dK u) hdk_deg]
        have hu_hom : dK (sK u) + sK (dK u) = u := by
          have h := dK_sK_add_sK_dK u
          have he0 : u .e0 = 0 := hu_deg .e0 (by simp [KIdx.deg])
          rw [he0, epsPoly_zero, Finsupp.single_zero] at h
          have hz : kSingle .e0 (0 : Z3Poly) = 0 := by funext t; simp [kSingle]
          rw [hz, sub_zero] at h; exact h
        have hcancel_inl :
            inlK A (r + 2) (n - 1) (dK (sK (evalSemiK A.val (koszulLift A.val) (sK u)))) -
              inlK A (r + 2) (n - 1) (evalSemiK A.val (koszulLift A.val) (sK u)) +
              (inlK A (r + 2) (n - 1) (sK (evalSemiK A.val (koszulLift A.val) u)) -
                inlK A (r + 2) (n - 1) (sK (evalSemiK A.val (koszulLift A.val) (sK (dK u))))) =
            0 := by
          rw [← inlK_sub, hdks_lift, ← inlK_sub, ← sK_sub]
          have hsub : evalSemiK A.val (koszulLift A.val) u -
              evalSemiK A.val (koszulLift A.val) (sK (dK u)) =
              evalSemiK A.val (koszulLift A.val) (dK (sK u)) := by
            have h := evalSemiK_add A.val (koszulLift A.val) (dK (sK u)) (sK (dK u))
            rw [hu_hom] at h
            exact (eq_sub_of_add_eq h.symm).symm
          rw [hsub, inlK_neg, neg_add_cancel]
        have hcancel_inr : inrK A (r + 1) n (dK (sK u)) + inrK A (r + 1) n (sK (dK u)) =
            inrK A (r + 1) n u := by rw [← inrK_add, hu_hom]
        have hrearr : ∀ (a b c1 d e f g : FreeMod (NormalGamma A) (PBasis (r + 2))),
            (a - (b - c1 - d)) + (e - c1 - (f - g)) = (a - b + (e - f)) + (d + g) :=
          fun _ _ _ _ _ _ _ => by abel
        rw [hrearr, hcancel_inl, hcancel_inr]; exact zero_add _

/-! ### Diagonal approximation `pDeltaB` on `PRes A` and `p_d_delta` -/

def dKKL (w : KKChain) : KKChain :=
  fun ⟨t₁, t₂⟩ =>
    ∑ s₁ : KIdx, (w (s₁, t₂)).sum fun ⟨m₁, m₂⟩ c =>
      (dKBasis s₁ t₁).sum fun dm dc => Finsupp.single (m₁ + dm, m₂) (c * dc)

def dKKR (w : KKChain) : KKChain :=
  fun ⟨t₁, t₂⟩ =>
    ∑ s₂ : KIdx, (w (t₁, s₂)).sum fun ⟨m₁, m₂⟩ c =>
      (dKBasis s₂ t₂).sum fun dm dc => Finsupp.single (m₁, m₂ + dm) (c * dc)

lemma dKK_eq_dKKL_add_dKKR (w : KKChain) (t₁ t₂ : KIdx) :
    dKK w (t₁, t₂) = dKKL w (t₁, t₂) + ((-1 : ℤ) ^ t₁.deg) • dKKR w (t₁, t₂) := by
  simp only [dKK, dKKL, dKKR, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  induction w (t₁, s₂) using Finsupp.induction_linear with
  | zero => simp
  | add q₁ q₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by rw [← Finsupp.sum_add]; exact Finsupp.sum_congr (fun _ _ => by
          simp only [mul_add, add_mul, Finsupp.single_add])),
      Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by rw [← Finsupp.sum_add]; exact Finsupp.sum_congr (fun _ _ => by
          simp only [add_mul, Finsupp.single_add])),
      smul_add, h₁, h₂]
  | single mm c =>
    cases mm with | mk m₁ m₂ =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    induction dKBasis s₂ t₂ using Finsupp.induction_linear with
    | zero => simp
    | add r₁ r₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
        smul_add, h₁, h₂]
    | single dm dc =>
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.smul_single, smul_eq_mul]
      congr 1; ring

def evalLiftLeft (A : Matrix (Fin 3) (Fin 3) ℤ) (w : KKChain) : KKChain :=
  fun ⟨t₁, t₂⟩ =>
    ∑ p₁ : KIdx, (w (p₁, t₂)).sum fun ⟨m₁, m₂⟩ c =>
      (z3Mul (mapAPoly A (z3Mono m₁)) (koszulLift A p₁ t₁)).sum fun nm₁ c₁ =>
        Finsupp.single (nm₁, m₂) (c * c₁)

def evalLiftRight (A : Matrix (Fin 3) (Fin 3) ℤ) (w : KKChain) : KKChain :=
  fun ⟨t₁, t₂⟩ =>
    ∑ p₂ : KIdx, (w (t₁, p₂)).sum fun ⟨m₁, m₂⟩ c =>
      (z3Mul (mapAPoly A (z3Mono m₂)) (koszulLift A p₂ t₂)).sum fun nm₂ c₂ =>
        Finsupp.single (m₁, nm₂) (c * c₂)

lemma evalLiftLeft_zero (A : Matrix (Fin 3) (Fin 3) ℤ) : evalLiftLeft A 0 = 0 := by
  funext ⟨_, _⟩; simp [evalLiftLeft]

lemma evalLiftLeft_add (A : Matrix (Fin 3) (Fin 3) ℤ) (w₁ w₂ : KKChain) :
    evalLiftLeft A (w₁ + w₂) = evalLiftLeft A w₁ + evalLiftLeft A w₂ := by
  funext ⟨t₁, t₂⟩
  simp only [evalLiftLeft, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₁ _ =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add]))

lemma evalLiftRight_zero (A : Matrix (Fin 3) (Fin 3) ℤ) : evalLiftRight A 0 = 0 := by
  funext ⟨_, _⟩; simp [evalLiftRight]

lemma evalLiftRight_add (A : Matrix (Fin 3) (Fin 3) ℤ) (w₁ w₂ : KKChain) :
    evalLiftRight A (w₁ + w₂) = evalLiftRight A w₁ + evalLiftRight A w₂ := by
  funext ⟨t₁, t₂⟩
  simp only [evalLiftRight, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₂ _ =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add]))

lemma dKKL_zero : dKKL 0 = 0 := by funext ⟨_, _⟩; simp [dKKL]
lemma dKKL_add (w₁ w₂ : KKChain) : dKKL (w₁ + w₂) = dKKL w₁ + dKKL w₂ := by
  funext ⟨t₁, t₂⟩
  simp only [dKKL, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s₁ _ =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add]))

lemma dKKR_zero : dKKR 0 = 0 := by funext ⟨_, _⟩; simp [dKKR]
lemma dKKR_add (w₁ w₂ : KKChain) : dKKR (w₁ + w₂) = dKKR w₁ + dKKR w₂ := by
  funext ⟨t₁, t₂⟩
  simp only [dKKR, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s₂ _ =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add]))

lemma z3Tensor_sum_left {ι : Type} (S : Finset ι) (f : ι → Z3Poly) (q : Z3Poly) :
    z3Tensor (∑ i ∈ S, f i) q = ∑ i ∈ S, z3Tensor (f i) q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [z3Tensor_zero_left]
  | insert a S ha ih => rw [Finset.sum_insert ha, z3Tensor_add_left, ih, Finset.sum_insert ha]

lemma z3Tensor_sum_right {ι : Type} (S : Finset ι) (p : Z3Poly) (f : ι → Z3Poly) :
    z3Tensor p (∑ i ∈ S, f i) = ∑ i ∈ S, z3Tensor p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [z3Tensor_zero_right]
  | insert a S ha ih => rw [Finset.sum_insert ha, z3Tensor_add_right, ih, Finset.sum_insert ha]

lemma evalLiftLeft_kkTensor (A : Matrix (Fin 3) (Fin 3) ℤ) (u v : KChain) :
    evalLiftLeft A (kkTensor u v) = kkTensor (evalSemiK A (koszulLift A) u) v := by
  funext ⟨t₁, t₂⟩
  simp only [evalLiftLeft, kkTensor, evalSemiK, z3Tensor_sum_left]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  induction u p₁ using Finsupp.induction_linear with
  | zero => simp [z3Tensor_zero_left, mapAPoly_zero, zero_z3Mul]
  | add a₁ a₂ ha₁ ha₂ =>
    rw [z3Tensor_add_left, mapAPoly_add, add_z3Mul, z3Tensor_add_left,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])), ha₁, ha₂]
  | single m₁ c₁ =>
    induction v t₂ using Finsupp.induction_linear with
    | zero => simp [z3Tensor_zero_right]
    | add b₁ b₂ hb₁ hb₂ =>
      rw [z3Tensor_add_right, z3Tensor_add_right,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
          rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
        hb₁, hb₂]
    | single m₂ c₂ =>
      rw [z3Tensor_single, Finsupp.sum_single_index (by simp), mapAPoly_single, z3Mono,
        mapAPoly_single]
      induction koszulLift A p₁ t₁ using Finsupp.induction_linear with
      | zero => simp [z3Mul_zero, z3Tensor_zero_left]
      | add q₁ q₂ hq₁ hq₂ =>
        rw [z3Mul_add, z3Mul_add, z3Tensor_add_left,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]), hq₁, hq₂]
      | single dm dc =>
        rw [z3Mul_single, z3Mul_single, Finsupp.sum_single_index (by simp), z3Tensor_single]
        congr 1; ring

lemma evalLiftRight_kkTensor (A : Matrix (Fin 3) (Fin 3) ℤ) (u v : KChain) :
    evalLiftRight A (kkTensor u v) = kkTensor u (evalSemiK A (koszulLift A) v) := by
  funext ⟨t₁, t₂⟩
  simp only [evalLiftRight, kkTensor, evalSemiK, z3Tensor_sum_right]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  induction u t₁ using Finsupp.induction_linear with
  | zero => simp [z3Tensor_zero_left]
  | add a₁ a₂ ha₁ ha₂ =>
    rw [z3Tensor_add_left, z3Tensor_add_left,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])), ha₁, ha₂]
  | single m₁ c₁ =>
    induction v p₂ using Finsupp.induction_linear with
    | zero => simp [z3Tensor_zero_right, mapAPoly_zero, zero_z3Mul]
    | add b₁ b₂ hb₁ hb₂ =>
      rw [z3Tensor_add_right, mapAPoly_add, add_z3Mul, z3Tensor_add_right,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
          rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
        hb₁, hb₂]
    | single m₂ c₂ =>
      rw [z3Tensor_single, Finsupp.sum_single_index (by simp), mapAPoly_single, z3Mono,
        mapAPoly_single]
      induction koszulLift A p₂ t₂ using Finsupp.induction_linear with
      | zero => simp [z3Mul_zero, z3Tensor_zero_right]
      | add q₁ q₂ hq₁ hq₂ =>
        rw [z3Mul_add, z3Mul_add, z3Tensor_add_right,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]), hq₁, hq₂]
      | single dm dc =>
        rw [z3Mul_single, z3Mul_single, Finsupp.sum_single_index (by simp), z3Tensor_single]
        congr 1; ring

lemma evalLiftRight_evalLiftLeft (A : Matrix (Fin 3) (Fin 3) ℤ) (w : KKChain) :
    evalLiftRight A (evalLiftLeft A w) = evalLiftTensor A w := by
  refine kkChain_induction (fun w => evalLiftRight A (evalLiftLeft A w) = evalLiftTensor A w)
    (by simp [evalLiftLeft_zero, evalLiftRight_zero, evalLiftTensor_zero])
    (fun w₁ w₂ h₁ h₂ => by
      rw [evalLiftLeft_add, evalLiftRight_add, evalLiftTensor_add, h₁, h₂])
    (fun _ _ _ _ _ => by
      rw [evalLiftLeft_kkTensor, evalLiftRight_kkTensor, evalLiftTensor_kkTensor]) w

lemma dKKL_kkTensor (u v : KChain) : dKKL (kkTensor u v) = kkTensor (dK u) v := by
  funext ⟨t₁, t₂⟩
  simp only [dKKL, kkTensor, dK, z3Tensor_sum_left]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  induction u s₁ using Finsupp.induction_linear with
  | zero => simp [z3Tensor_zero_left, zero_z3Mul]
  | add a₁ a₂ ha₁ ha₂ =>
    rw [z3Tensor_add_left, add_z3Mul, z3Tensor_add_left,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])), ha₁, ha₂]
  | single m₁ c₁ =>
    induction v t₂ using Finsupp.induction_linear with
    | zero => simp [z3Tensor_zero_right]
    | add b₁ b₂ hb₁ hb₂ =>
      rw [z3Tensor_add_right, z3Tensor_add_right,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
          rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
        hb₁, hb₂]
    | single m₂ c₂ =>
      rw [z3Tensor_single, Finsupp.sum_single_index (by simp)]
      induction dKBasis s₁ t₁ using Finsupp.induction_linear with
      | zero => simp [z3Mul_zero, z3Tensor_zero_left]
      | add q₁ q₂ hq₁ hq₂ =>
        rw [z3Mul_add, z3Tensor_add_left,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]), hq₁, hq₂]
      | single dm dc =>
        rw [z3Mul_single, Finsupp.sum_single_index (by simp), z3Tensor_single]
        congr 1; ring

lemma dKKR_kkTensor (u v : KChain) : dKKR (kkTensor u v) = kkTensor u (dK v) := by
  funext ⟨t₁, t₂⟩
  simp only [dKKR, kkTensor, dK, z3Tensor_sum_right]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  induction u t₁ using Finsupp.induction_linear with
  | zero => simp [z3Tensor_zero_left]
  | add a₁ a₂ ha₁ ha₂ =>
    rw [z3Tensor_add_left, z3Tensor_add_left,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])), ha₁, ha₂]
  | single m₁ c₁ =>
    induction v s₂ using Finsupp.induction_linear with
    | zero => simp [z3Tensor_zero_right, zero_z3Mul]
    | add b₁ b₂ hb₁ hb₂ =>
      rw [z3Tensor_add_right, add_z3Mul, z3Tensor_add_right,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
          rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
        hb₁, hb₂]
    | single m₂ c₂ =>
      rw [z3Tensor_single, Finsupp.sum_single_index (by simp)]
      induction dKBasis s₂ t₂ using Finsupp.induction_linear with
      | zero => simp [z3Mul_zero, z3Tensor_zero_right]
      | add q₁ q₂ hq₁ hq₂ =>
        rw [z3Mul_add, z3Tensor_add_right,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]), hq₁, hq₂]
      | single dm dc =>
        rw [z3Mul_single, Finsupp.sum_single_index (by simp), z3Tensor_single]
        congr 1; ring

lemma dKK_evalLiftLeft (A : Matrix (Fin 3) (Fin 3) ℤ) (w : KKChain) :
    dKK (evalLiftLeft A w) = evalLiftLeft A (dKK w) := by
  refine kkChain_induction (fun w => dKK (evalLiftLeft A w) = evalLiftLeft A (dKK w))
    (by simp [evalLiftLeft_zero, dKK_zero])
    (fun w₁ w₂ h₁ h₂ => by rw [evalLiftLeft_add, dKK_add, dKK_add, evalLiftLeft_add, h₁, h₂])
    (fun _ _ _ _ _ => by
      rw [evalLiftLeft_kkTensor, dKK_kkTensor, dKK_kkTensor, evalLiftLeft_add,
        evalLiftLeft_kkTensor, evalLiftLeft_kkTensor, dK_evalSemiK_koszulLift,
        kSign_evalSemiK_koszulLift]) w

lemma dKKL_evalLiftLeft (A : Matrix (Fin 3) (Fin 3) ℤ) (w : KKChain) :
    dKKL (evalLiftLeft A w) = evalLiftLeft A (dKKL w) := by
  refine kkChain_induction (fun w => dKKL (evalLiftLeft A w) = evalLiftLeft A (dKKL w))
    (by simp [evalLiftLeft_zero, dKKL_zero])
    (fun w₁ w₂ h₁ h₂ => by rw [evalLiftLeft_add, dKKL_add, dKKL_add, evalLiftLeft_add, h₁, h₂])
    (fun _ _ _ _ _ => by
      rw [evalLiftLeft_kkTensor, dKKL_kkTensor, dKKL_kkTensor, evalLiftLeft_kkTensor,
        dK_evalSemiK_koszulLift]) w

lemma dKKR_evalLiftLeft (A : Matrix (Fin 3) (Fin 3) ℤ) (w : KKChain) :
    dKKR (evalLiftLeft A w) = evalLiftLeft A (dKKR w) := by
  refine kkChain_induction (fun w => dKKR (evalLiftLeft A w) = evalLiftLeft A (dKKR w))
    (by simp [evalLiftLeft_zero, dKKR_zero])
    (fun w₁ w₂ h₁ h₂ => by rw [evalLiftLeft_add, dKKR_add, dKKR_add, evalLiftLeft_add, h₁, h₂])
    (fun _ _ _ _ _ => by
      rw [evalLiftLeft_kkTensor, dKKR_kkTensor, dKKR_kkTensor, evalLiftLeft_kkTensor]) w

def kkLL (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ) (w : KKChain) :
    FreeMod2 (NormalGamma A) (PBasis p) (PBasis q) :=
  ∑ t₁ : KIdxDeg p, ∑ t₂ : KIdxDeg q,
    (w (t₁.1, t₂.1)).sum fun ⟨m₁, m₂⟩ c =>
      Finsupp.single ((⟨n₁, m₁⟩, Sum.inl t₁), (⟨n₂, m₂⟩, Sum.inl t₂)) c

def kkRL (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ) (w : KKChain) :
    FreeMod2 (NormalGamma A) (PBasis (p + 1)) (PBasis q) :=
  ∑ t₁ : KIdxDeg p, ∑ t₂ : KIdxDeg q,
    (w (t₁.1, t₂.1)).sum fun ⟨m₁, m₂⟩ c =>
      Finsupp.single ((⟨n₁, m₁⟩, Sum.inr t₁), (⟨n₂, m₂⟩, Sum.inl t₂)) c

def kkLR (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ) (w : KKChain) :
    FreeMod2 (NormalGamma A) (PBasis p) (PBasis (q + 1)) :=
  ∑ t₁ : KIdxDeg p, ∑ t₂ : KIdxDeg q,
    (w (t₁.1, t₂.1)).sum fun ⟨m₁, m₂⟩ c =>
      Finsupp.single ((⟨n₁, m₁⟩, Sum.inl t₁), (⟨n₂, m₂⟩, Sum.inr t₂)) c

lemma kkLL_zero (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ) :
    kkLL A p q n₁ n₂ 0 = 0 := by simp [kkLL]

lemma kkLL_add (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ)
    (w₁ w₂ : KKChain) :
    kkLL A p q n₁ n₂ (w₁ + w₂) = kkLL A p q n₁ n₂ w₁ + kkLL A p q n₁ n₂ w₂ := by
  simp only [kkLL, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])

lemma kkLL_sub (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ)
    (w₁ w₂ : KKChain) :
    kkLL A p q n₁ n₂ (w₁ - w₂) = kkLL A p q n₁ n₂ w₁ - kkLL A p q n₁ n₂ w₂ := by
  have h := kkLL_add A p q n₁ n₂ (w₁ - w₂) w₂; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma kkRL_zero (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ) :
    kkRL A p q n₁ n₂ 0 = 0 := by simp [kkRL]

lemma kkRL_add (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ)
    (w₁ w₂ : KKChain) :
    kkRL A p q n₁ n₂ (w₁ + w₂) = kkRL A p q n₁ n₂ w₁ + kkRL A p q n₁ n₂ w₂ := by
  simp only [kkRL, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])

lemma kkLR_zero (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ) :
    kkLR A p q n₁ n₂ 0 = 0 := by simp [kkLR]

lemma kkLR_add (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ)
    (w₁ w₂ : KKChain) :
    kkLR A p q n₁ n₂ (w₁ + w₂) = kkLR A p q n₁ n₂ w₁ + kkLR A p q n₁ n₂ w₂ := by
  simp only [kkLR, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])

lemma kkLL_dKK_eq (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ) (w : KKChain) :
    kkLL A p q n₁ n₂ (dKK w) =
      kkLL A p q n₁ n₂ (dKKL w) + ((-1 : ℤ) ^ p) • kkLL A p q n₁ n₂ (dKKR w) := by
  simp only [kkLL, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
  rw [dKK_eq_dKKL_add_dKKR, t₁.2,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])]
  congr 1
  induction dKKR w (t₁.1, t₂.1) using Finsupp.induction_linear with
  | zero => simp
  | add q₁ q₂ h₁ h₂ =>
    rw [smul_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      smul_add, h₁, h₂]
  | single mm c =>
    cases mm with | mk m₁ m₂ =>
    rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul]

lemma kkRL_dKK_eq (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ) (w : KKChain) :
    kkRL A p q n₁ n₂ (dKK w) =
      kkRL A p q n₁ n₂ (dKKL w) + ((-1 : ℤ) ^ p) • kkRL A p q n₁ n₂ (dKKR w) := by
  simp only [kkRL, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
  rw [dKK_eq_dKKL_add_dKKR, t₁.2,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])]
  congr 1
  induction dKKR w (t₁.1, t₂.1) using Finsupp.induction_linear with
  | zero => simp
  | add q₁ q₂ h₁ h₂ =>
    rw [smul_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      smul_add, h₁, h₂]
  | single mm c =>
    cases mm with | mk m₁ m₂ =>
    rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul]

lemma kkLR_dKK_eq (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ) (w : KKChain) :
    kkLR A p q n₁ n₂ (dKK w) =
      kkLR A p q n₁ n₂ (dKKL w) + ((-1 : ℤ) ^ p) • kkLR A p q n₁ n₂ (dKKR w) := by
  simp only [kkLR, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
  rw [dKK_eq_dKKL_add_dKKR, t₁.2,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])]
  congr 1
  induction dKKR w (t₁.1, t₂.1) using Finsupp.induction_linear with
  | zero => simp
  | add q₁ q₂ h₁ h₂ =>
    rw [smul_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      smul_add, h₁, h₂]
  | single mm c =>
    cases mm with | mk m₁ m₂ =>
    rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul]

lemma kkLL_kkTensor (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ)
    (u v : KChain) :
    kkLL A p q n₁ n₂ (kkTensor u v) =
      (inlK A p n₁ u).sum fun q₁ d₁ => (inlK A q n₂ v).sum fun q₂ d₂ =>
        Finsupp.single (q₁, q₂) (d₁ * d₂) := by
  simp only [kkLL, inlK]
  have hL : ∀ (S : Finset (KIdxDeg p)) (f : KIdxDeg p → FreeMod (NormalGamma A) (PBasis p)),
      ((∑ s ∈ S, f s).sum fun q₁ d₁ =>
        (∑ t₂ : KIdxDeg q, (v t₂.1).sum fun m₂ c₂ =>
          Finsupp.single ((⟨n₂, m₂⟩ : NormalGamma A), (Sum.inl t₂ : PBasis q)) c₂).sum fun q₂ d₂ =>
          Finsupp.single (q₁, q₂) (d₁ * d₂)) =
      ∑ s ∈ S, (f s).sum fun q₁ d₁ =>
        (∑ t₂ : KIdxDeg q, (v t₂.1).sum fun m₂ c₂ =>
          Finsupp.single ((⟨n₂, m₂⟩ : NormalGamma A), (Sum.inl t₂ : PBasis q)) c₂).sum fun q₂ d₂ =>
          Finsupp.single (q₁, q₂) (d₁ * d₂) := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
          rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
        ih, Finset.sum_insert ha]
  rw [hL]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  simp only [kkTensor]
  induction u t₁.1 using Finsupp.induction_linear with
  | zero => simp [z3Tensor_zero_left]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
      ← hp₁, ← hp₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t₂ _ => by
      rw [z3Tensor_add_left,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])]
  | single m₁ c₁ =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have hR : ∀ (S : Finset (KIdxDeg q)) (f : KIdxDeg q → FreeMod (NormalGamma A) (PBasis q)),
        ((∑ s ∈ S, f s).sum fun q₂ d₂ =>
          Finsupp.single (((⟨n₁, m₁⟩ : NormalGamma A), (Sum.inl t₁ : PBasis p)), q₂) (c₁ * d₂)) =
        ∑ s ∈ S, (f s).sum fun q₂ d₂ =>
          Finsupp.single (((⟨n₁, m₁⟩ : NormalGamma A), (Sum.inl t₁ : PBasis p)), q₂) (c₁ * d₂) := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          ih, Finset.sum_insert ha]
    rw [hR]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    induction v t₂.1 using Finsupp.induction_linear with
    | zero => simp [z3Tensor_zero_right]
    | add q₁ q₂ hq₁ hq₂ =>
      rw [z3Tensor_add_right,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]), hq₁, hq₂]
    | single m₂ c₂ =>
      simp only [z3Tensor_single]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]

lemma kkRL_kkTensor (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ)
    (u v : KChain) :
    kkRL A p q n₁ n₂ (kkTensor u v) =
      (inrK A p n₁ u).sum fun q₁ d₁ => (inlK A q n₂ v).sum fun q₂ d₂ =>
        Finsupp.single (q₁, q₂) (d₁ * d₂) := by
  simp only [kkRL, inrK, inlK]
  have hL : ∀ (S : Finset (KIdxDeg p))
      (f : KIdxDeg p → FreeMod (NormalGamma A) (PBasis (p + 1))),
      ((∑ s ∈ S, f s).sum fun q₁ d₁ =>
        (∑ t₂ : KIdxDeg q, (v t₂.1).sum fun m₂ c₂ =>
          Finsupp.single ((⟨n₂, m₂⟩ : NormalGamma A), (Sum.inl t₂ : PBasis q)) c₂).sum fun q₂ d₂ =>
          Finsupp.single (q₁, q₂) (d₁ * d₂)) =
      ∑ s ∈ S, (f s).sum fun q₁ d₁ =>
        (∑ t₂ : KIdxDeg q, (v t₂.1).sum fun m₂ c₂ =>
          Finsupp.single ((⟨n₂, m₂⟩ : NormalGamma A), (Sum.inl t₂ : PBasis q)) c₂).sum fun q₂ d₂ =>
          Finsupp.single (q₁, q₂) (d₁ * d₂) := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
          rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
        ih, Finset.sum_insert ha]
  rw [hL]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  simp only [kkTensor]
  induction u t₁.1 using Finsupp.induction_linear with
  | zero => simp [z3Tensor_zero_left]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
      ← hp₁, ← hp₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t₂ _ => by
      rw [z3Tensor_add_left,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])]
  | single m₁ c₁ =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have hR : ∀ (S : Finset (KIdxDeg q)) (f : KIdxDeg q → FreeMod (NormalGamma A) (PBasis q)),
        ((∑ s ∈ S, f s).sum fun q₂ d₂ =>
          Finsupp.single (((⟨n₁, m₁⟩ : NormalGamma A),
            (Sum.inr t₁ : PBasis (p + 1))), q₂) (c₁ * d₂)) =
        ∑ s ∈ S, (f s).sum fun q₂ d₂ =>
          Finsupp.single (((⟨n₁, m₁⟩ : NormalGamma A),
            (Sum.inr t₁ : PBasis (p + 1))), q₂) (c₁ * d₂) := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          ih, Finset.sum_insert ha]
    rw [hR]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    induction v t₂.1 using Finsupp.induction_linear with
    | zero => simp [z3Tensor_zero_right]
    | add q₁ q₂ hq₁ hq₂ =>
      rw [z3Tensor_add_right,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]), hq₁, hq₂]
    | single m₂ c₂ =>
      simp only [z3Tensor_single]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]

lemma kkLR_kkTensor (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ)
    (u v : KChain) :
    kkLR A p q n₁ n₂ (kkTensor u v) =
      (inlK A p n₁ u).sum fun q₁ d₁ => (inrK A q n₂ v).sum fun q₂ d₂ =>
        Finsupp.single (q₁, q₂) (d₁ * d₂) := by
  simp only [kkLR, inlK, inrK]
  have hL : ∀ (S : Finset (KIdxDeg p)) (f : KIdxDeg p → FreeMod (NormalGamma A) (PBasis p)),
      ((∑ s ∈ S, f s).sum fun q₁ d₁ =>
        (∑ t₂ : KIdxDeg q, (v t₂.1).sum fun m₂ c₂ =>
          Finsupp.single ((⟨n₂, m₂⟩ : NormalGamma A),
            (Sum.inr t₂ : PBasis (q + 1))) c₂).sum fun q₂ d₂ =>
          Finsupp.single (q₁, q₂) (d₁ * d₂)) =
      ∑ s ∈ S, (f s).sum fun q₁ d₁ =>
        (∑ t₂ : KIdxDeg q, (v t₂.1).sum fun m₂ c₂ =>
          Finsupp.single ((⟨n₂, m₂⟩ : NormalGamma A),
            (Sum.inr t₂ : PBasis (q + 1))) c₂).sum fun q₂ d₂ =>
          Finsupp.single (q₁, q₂) (d₁ * d₂) := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
          rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
        ih, Finset.sum_insert ha]
  rw [hL]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  simp only [kkTensor]
  induction u t₁.1 using Finsupp.induction_linear with
  | zero => simp [z3Tensor_zero_left]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
      ← hp₁, ← hp₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t₂ _ => by
      rw [z3Tensor_add_left,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add])]
  | single m₁ c₁ =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have hR : ∀ (S : Finset (KIdxDeg q))
        (f : KIdxDeg q → FreeMod (NormalGamma A) (PBasis (q + 1))),
        ((∑ s ∈ S, f s).sum fun q₂ d₂ =>
          Finsupp.single (((⟨n₁, m₁⟩ : NormalGamma A), (Sum.inl t₁ : PBasis p)), q₂) (c₁ * d₂)) =
        ∑ s ∈ S, (f s).sum fun q₂ d₂ =>
          Finsupp.single (((⟨n₁, m₁⟩ : NormalGamma A), (Sum.inl t₁ : PBasis p)), q₂) (c₁ * d₂) := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          ih, Finset.sum_insert ha]
    rw [hR]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    induction v t₂.1 using Finsupp.induction_linear with
    | zero => simp [z3Tensor_zero_right]
    | add q₁ q₂ hq₁ hq₂ =>
      rw [z3Tensor_add_right,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]), hq₁, hq₂]
    | single m₂ c₂ =>
      simp only [z3Tensor_single]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]

lemma mapLeft2_tensor {G B₁ B₁' B₂ : Type} [Group G] (f : FreeMod G B₁ →ₗ[ℤ] FreeMod G B₁')
    (x : FreeMod G B₁) (y : FreeMod G B₂) :
    mapLeft2 f (x.sum fun q₁ d₁ => y.sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂)) =
      (f x).sum fun q₁ d₁ => y.sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [mapLeft2_zero]
  | add x₁ x₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
      mapLeft2_add, h₁, h₂, map_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add]))]
  | single q₁ d₁ =>
    rw [Finsupp.sum_single_index (by simp)]
    induction y using Finsupp.induction_linear with
    | zero => simp [mapLeft2_zero]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
        mapLeft2_add, hy₁, hy₂, ← Finsupp.sum_add]
      refine Finsupp.sum_congr fun q₁' _ =>
        (Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp only [mul_add, Finsupp.single_add])).symm
    | single q₂ d₂ =>
      rw [Finsupp.sum_single_index (by simp), mapLeft2_single]
      have hsm : Finsupp.single q₁ (d₁ * d₂) = d₂ • Finsupp.single q₁ d₁ := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_comm]
      rw [hsm, map_smul]
      induction f (Finsupp.single q₁ d₁) using Finsupp.induction_linear with
      | zero => simp
      | add r₁ r₂ hr₁ hr₂ =>
        rw [smul_add,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
            rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp), add_mul, Finsupp.single_add]),
          hr₁, hr₂]
      | single q₁' e =>
        rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), mul_comm]

lemma mapRight2_tensor {G B₁ B₂ B₂' : Type} [Group G] (f : FreeMod G B₂ →ₗ[ℤ] FreeMod G B₂')
    (x : FreeMod G B₁) (y : FreeMod G B₂) :
    mapRight2 f (x.sum fun q₁ d₁ => y.sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂)) =
      x.sum fun q₁ d₁ => (f y).sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [mapRight2_zero]
  | add x₁ x₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add])),
      mapRight2_add, h₁, h₂,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add]))]
  | single q₁ d₁ =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    induction y using Finsupp.induction_linear with
    | zero => simp [mapRight2_zero]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
        mapRight2_add, hy₁, hy₂, map_add,
        Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp only [mul_add, Finsupp.single_add])]
    | single q₂ d₂ =>
      rw [Finsupp.sum_single_index (by simp), mapRight2_single]
      have hsm : Finsupp.single q₂ (d₁ * d₂) = d₁ • Finsupp.single q₂ d₂ := by
        rw [Finsupp.smul_single, smul_eq_mul]
      rw [hsm, map_smul]
      induction f (Finsupp.single q₂ d₂) using Finsupp.induction_linear with
      | zero => simp
      | add r₁ r₂ hr₁ hr₂ =>
        rw [smul_add,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          hr₁, hr₂]
      | single q₂' e =>
        rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]

lemma sub_tensor_left {G B₁ B₂ : Type} [Group G] (x₁ x₂ : FreeMod G B₁) (y : FreeMod G B₂) :
    ((x₁ - x₂).sum fun q₁ d₁ => y.sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂)) =
      (x₁.sum fun q₁ d₁ => y.sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂)) -
        (x₂.sum fun q₁ d₁ => y.sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂)) := by
  have h := Finsupp.sum_add_index' (f := x₁ - x₂) (g := x₂)
    (h := fun q₁ d₁ => y.sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂))
    (fun _ => by simp) (fun _ _ _ => by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr (fun _ _ => by simp only [add_mul, Finsupp.single_add]))
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma sub_tensor_right {G B₁ B₂ : Type} [Group G] (x : FreeMod G B₁) (y₁ y₂ : FreeMod G B₂) :
    (x.sum fun q₁ d₁ => (y₁ - y₂).sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂)) =
      (x.sum fun q₁ d₁ => y₁.sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂)) -
        (x.sum fun q₁ d₁ => y₂.sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂)) := by
  have h : (x.sum fun q₁ d₁ => ((y₁ - y₂) + y₂).sum fun q₂ d₂ =>
      Finsupp.single (q₁, q₂) (d₁ * d₂)) =
      (x.sum fun q₁ d₁ => (y₁ - y₂).sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂)) +
        (x.sum fun q₁ d₁ => y₂.sum fun q₂ d₂ => Finsupp.single (q₁, q₂) (d₁ * d₂)) := by
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun _ _ =>
      Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp only [mul_add, Finsupp.single_add])
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

def pDeltaRL (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
    ∀ (p q : ℕ), KKChain → FreeMod2 (NormalGamma A) (PBasis p) (PBasis q)
  | 0, _, _ => 0
  | p' + 1, q, w => kkRL A p' q 0 0 w

def pDeltaLR (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
    ∀ (p q : ℕ), KKChain → FreeMod2 (NormalGamma A) (PBasis p) (PBasis q)
  | _, 0, _ => 0
  | p, q' + 1, w => ((-1 : ℤ) ^ p) • kkLR A p q' (-1) 0 w

lemma pDeltaRL_zero (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) :
    pDeltaRL A p q 0 = 0 := by cases p <;> simp [pDeltaRL, kkRL_zero]

lemma pDeltaRL_add (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (w₁ w₂ : KKChain) :
    pDeltaRL A p q (w₁ + w₂) = pDeltaRL A p q w₁ + pDeltaRL A p q w₂ := by
  cases p <;> simp [pDeltaRL, kkRL_add]

lemma pDeltaLR_zero (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) :
    pDeltaLR A p q 0 = 0 := by cases q <;> simp [pDeltaLR, kkLR_zero]

lemma pDeltaLR_add (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (w₁ w₂ : KKChain) :
    pDeltaLR A p q (w₁ + w₂) = pDeltaLR A p q w₁ + pDeltaLR A p q w₂ := by
  cases q <;> simp [pDeltaLR, kkLR_add, smul_add]

def kRestrict (k : ℕ) (u : KChain) : KChain := fun s => if s.deg = k then u s else 0

lemma inlK_kRestrict (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) (u : KChain) :
    inlK A k n (kRestrict k u) = inlK A k n u := by
  simp only [inlK]
  refine Finset.sum_congr rfl fun s _ => by simp [kRestrict, s.2]

lemma inrK_kRestrict (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) (u : KChain) :
    inrK A k n (kRestrict k u) = inrK A k n u := by
  simp only [inrK]
  refine Finset.sum_congr rfl fun s _ => by simp [kRestrict, s.2]

lemma dK_kRestrict_eq (k : ℕ) (u : KChain) (t : KIdx) (ht : t.deg = k) :
    dK (kRestrict (k + 1) u) t = dK u t := by
  simp only [dK]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s.deg = k + 1
  · simp [kRestrict, hs]
  · have hd0 : dKBasis s t = 0 := by
      by_contra h; exact hs (by have := dKBasis_deg s t h; omega)
    simp [kRestrict, hs, hd0, z3Mul_zero]

lemma evalSemiK_koszulLift_kRestrict_eq (A : Matrix (Fin 3) (Fin 3) ℤ) (k : ℕ)
    (u : KChain) (t : KIdx) (ht : t.deg = k) :
    evalSemiK A (koszulLift A) (kRestrict k u) t = evalSemiK A (koszulLift A) u t := by
  simp only [evalSemiK]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s.deg = k
  · simp [kRestrict, hs]
  · have hl0 : koszulLift A s t = 0 := koszulLift_deg A s t (by omega)
    simp [kRestrict, hs, hl0, z3Mul_zero, mapAPoly_zero]

lemma inlK_dK_kRestrict (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) (u : KChain) :
    inlK A k n (dK (kRestrict (k + 1) u)) = inlK A k n (dK u) := by
  simp only [inlK]
  refine Finset.sum_congr rfl fun s _ => by rw [dK_kRestrict_eq k u s.1 s.2]

lemma inrK_dK_kRestrict (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) (u : KChain) :
    inrK A k n (dK (kRestrict (k + 1) u)) = inrK A k n (dK u) := by
  simp only [inrK]
  refine Finset.sum_congr rfl fun s _ => by rw [dK_kRestrict_eq k u s.1 s.2]

lemma inlK_evalSemiK_kRestrict (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ)
    (u : KChain) :
    inlK A k n (evalSemiK A.val (koszulLift A.val) (kRestrict k u)) =
      inlK A k n (evalSemiK A.val (koszulLift A.val) u) := by
  simp only [inlK]
  refine Finset.sum_congr rfl fun s _ => by
    rw [evalSemiK_koszulLift_kRestrict_eq A.val k u s.1 s.2]

lemma liftG_pDB_inlK_any (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (n : ℤ) (u : KChain) :
    liftG (pDB A k) (inlK A (k + 1) n u) = inlK A k n (dK u) := by
  rw [← inlK_kRestrict A (k + 1) n u,
    liftG_pDB_inlK A k n (kRestrict (k + 1) u) (fun s hs => by simp [kRestrict, hs]),
    inlK_dK_kRestrict]

lemma liftG_pDB_inrK_zero_any (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (n : ℤ) (u : KChain) :
    liftG (pDB A 0) (inrK A 0 n u) =
      inlK A 0 (n - 1) (evalSemiK A.val (koszulLift A.val) u) - inlK A 0 n u := by
  rw [← inrK_kRestrict A 0 n u,
    liftG_pDB_inrK_zero A n (kRestrict 0 u) (fun s hs => by simp [kRestrict, hs]),
    inlK_evalSemiK_kRestrict, inlK_kRestrict]

lemma liftG_pDB_inrK_succ_any (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (r : ℕ) (n : ℤ)
    (u : KChain) :
    liftG (pDB A (r + 1)) (inrK A (r + 1) n u) =
      inlK A (r + 1) (n - 1) (evalSemiK A.val (koszulLift A.val) u) -
        inlK A (r + 1) n u - inrK A r n (dK u) := by
  rw [← inrK_kRestrict A (r + 1) n u,
    liftG_pDB_inrK_succ A r n (kRestrict (r + 1) u) (fun s hs => by simp [kRestrict, hs]),
    inlK_evalSemiK_kRestrict, inlK_kRestrict, inrK_dK_kRestrict]

lemma mapLeft2_pDB_kkLL (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ)
    (w : KKChain) :
    mapLeft2 (liftGLin (pDB A p)) (kkLL A (p + 1) q n₁ n₂ w) = kkLL A p q n₁ n₂ (dKKL w) := by
  refine kkChain_induction
    (fun w => mapLeft2 (liftGLin (pDB A p)) (kkLL A (p + 1) q n₁ n₂ w) = kkLL A p q n₁ n₂ (dKKL w))
    (by simp [kkLL_zero, mapLeft2_zero, dKKL_zero])
    (fun w₁ w₂ h₁ h₂ => by rw [kkLL_add, mapLeft2_add, dKKL_add, kkLL_add, h₁, h₂])
    (fun s₁ s₂ m₁ m₂ c => by
      rw [kkLL_kkTensor, mapLeft2_tensor, dKKL_kkTensor, kkLL_kkTensor]
      change (liftG (pDB A p) (inlK A (p + 1) n₁ _)).sum _ = _
      rw [liftG_pDB_inlK_any]) w

lemma mapRight2_pDB_kkLL (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n₁ n₂ : ℤ)
    (w : KKChain) :
    mapRight2 (liftGLin (pDB A q)) (kkLL A p (q + 1) n₁ n₂ w) = kkLL A p q n₁ n₂ (dKKR w) := by
  refine kkChain_induction
    (fun w => mapRight2 (liftGLin (pDB A q)) (kkLL A p (q + 1) n₁ n₂ w) = kkLL A p q n₁ n₂ (dKKR w))
    (by simp [kkLL_zero, mapRight2_zero, dKKR_zero])
    (fun w₁ w₂ h₁ h₂ => by rw [kkLL_add, mapRight2_add, dKKR_add, kkLL_add, h₁, h₂])
    (fun s₁ s₂ m₁ m₂ c => by
      rw [kkLL_kkTensor, mapRight2_tensor, dKKR_kkTensor, kkLL_kkTensor]
      refine Finsupp.sum_congr fun q₁ _ => ?_
      change (liftG (pDB A q) (inlK A (q + 1) n₂ _)).sum _ = _
      rw [liftG_pDB_inlK_any]) w

lemma mapLeft2_pDB_pDeltaRL (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (w : KKChain) :
    mapLeft2 (liftGLin (pDB A p)) (pDeltaRL A (p + 1) q w) =
      kkLL A p q (-1) 0 (evalLiftLeft A.val w) - kkLL A p q 0 0 w - pDeltaRL A p q (dKKL w) := by
  refine kkChain_induction
    (fun w => mapLeft2 (liftGLin (pDB A p)) (pDeltaRL A (p + 1) q w) =
      kkLL A p q (-1) 0 (evalLiftLeft A.val w) - kkLL A p q 0 0 w - pDeltaRL A p q (dKKL w))
    (by simp [pDeltaRL_zero, mapLeft2_zero, evalLiftLeft_zero, kkLL_zero, dKKL_zero])
    (fun w₁ w₂ h₁ h₂ => by
      rw [pDeltaRL_add, mapLeft2_add, evalLiftLeft_add, kkLL_add, kkLL_add, dKKL_add,
        pDeltaRL_add, h₁, h₂]; abel)
    (fun s₁ s₂ m₁ m₂ c => by
      simp only [pDeltaRL, kkRL_kkTensor, mapLeft2_tensor, evalLiftLeft_kkTensor, dKKL_kkTensor,
        kkLL_kkTensor]
      cases p with
      | zero =>
        change (liftG (pDB A 0) (inrK A 0 0 _)).sum _ = _
        rw [liftG_pDB_inrK_zero_any, sub_tensor_left, zero_sub, sub_zero]
      | succ r =>
        change (liftG (pDB A (r + 1)) (inrK A (r + 1) 0 _)).sum _ = _
        rw [liftG_pDB_inrK_succ_any, sub_tensor_left, sub_tensor_left, zero_sub]
        simp only [kkRL_kkTensor]) w

lemma mapRight2_pDB_pDeltaRL (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (w : KKChain) :
    mapRight2 (liftGLin (pDB A q)) (pDeltaRL A p (q + 1) w) = pDeltaRL A p q (dKKR w) := by
  cases p with
  | zero => simp [pDeltaRL, mapRight2_zero]
  | succ r =>
    simp only [pDeltaRL]
    refine kkChain_induction
      (fun w => mapRight2 (liftGLin (pDB A q)) (kkRL A r (q + 1) 0 0 w) = kkRL A r q 0 0 (dKKR w))
      (by simp [kkRL_zero, mapRight2_zero, dKKR_zero])
      (fun w₁ w₂ h₁ h₂ => by rw [kkRL_add, mapRight2_add, dKKR_add, kkRL_add, h₁, h₂])
      (fun s₁ s₂ m₁ m₂ c => by
        rw [kkRL_kkTensor, mapRight2_tensor, dKKR_kkTensor, kkRL_kkTensor]
        refine Finsupp.sum_congr fun q₁ _ => ?_
        change (liftG (pDB A q) (inlK A (q + 1) 0 _)).sum _ = _
        rw [liftG_pDB_inlK_any]) w

lemma mapLeft2_pDB_pDeltaLR (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (w : KKChain) :
    mapLeft2 (liftGLin (pDB A p)) (pDeltaLR A (p + 1) q w) = - pDeltaLR A p q (dKKL w) := by
  cases q with
  | zero => simp [pDeltaLR, mapLeft2_zero]
  | succ r =>
    simp only [pDeltaLR]
    rw [mapLeft2_smul, pow_succ, mul_neg, mul_one, neg_smul]
    congr 2
    refine kkChain_induction
      (fun w => mapLeft2 (liftGLin (pDB A p)) (kkLR A (p + 1) r (-1) 0 w) =
        kkLR A p r (-1) 0 (dKKL w))
      (by simp [kkLR_zero, mapLeft2_zero, dKKL_zero])
      (fun w₁ w₂ h₁ h₂ => by rw [kkLR_add, mapLeft2_add, dKKL_add, kkLR_add, h₁, h₂])
      (fun s₁ s₂ m₁ m₂ c => by
        rw [kkLR_kkTensor, mapLeft2_tensor, dKKL_kkTensor, kkLR_kkTensor]
        change (liftG (pDB A p) (inlK A (p + 1) (-1) _)).sum _ = _
        rw [liftG_pDB_inlK_any]) w

lemma mapRight2_pDB_pDeltaLR (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (w : KKChain) :
    ((-1 : ℤ) ^ p) • mapRight2 (liftGLin (pDB A q)) (pDeltaLR A p (q + 1) w) =
      kkLL A p q (-1) (-1) (evalLiftRight A.val w) - kkLL A p q (-1) 0 w -
        ((-1 : ℤ) ^ p) • pDeltaLR A p q (dKKR w) := by
  have hsq : ((-1 : ℤ) ^ p) * ((-1 : ℤ) ^ p) = 1 := by rw [← mul_pow]; simp
  simp only [pDeltaLR, mapRight2_smul, smul_smul, hsq, one_smul]
  refine kkChain_induction
    (fun w => mapRight2 (liftGLin (pDB A q)) (kkLR A p q (-1) 0 w) =
      kkLL A p q (-1) (-1) (evalLiftRight A.val w) - kkLL A p q (-1) 0 w -
        ((-1 : ℤ) ^ p) • pDeltaLR A p q (dKKR w))
    (by simp [kkLR_zero, mapRight2_zero, evalLiftRight_zero, kkLL_zero, dKKR_zero, pDeltaLR_zero])
    (fun w₁ w₂ h₁ h₂ => by
      rw [kkLR_add, mapRight2_add, evalLiftRight_add, kkLL_add, kkLL_add, dKKR_add,
        pDeltaLR_add, smul_add, h₁, h₂]; abel)
    (fun s₁ s₂ m₁ m₂ c => by
      rw [kkLR_kkTensor, mapRight2_tensor, evalLiftRight_kkTensor, dKKR_kkTensor,
        kkLL_kkTensor, kkLL_kkTensor]
      cases q with
      | zero =>
        simp only [pDeltaLR, smul_zero, sub_zero]
        rw [← sub_tensor_right]
        refine Finsupp.sum_congr fun q₁ _ => ?_
        change (liftG (pDB A 0) (inrK A 0 0 _)).sum _ = _
        rw [liftG_pDB_inrK_zero_any, zero_sub]
      | succ r =>
        simp only [pDeltaLR, smul_smul, hsq, one_smul, kkLR_kkTensor]
        rw [← sub_tensor_right, ← sub_tensor_right]
        refine Finsupp.sum_congr fun q₁ _ => ?_
        change (liftG (pDB A (r + 1)) (inrK A (r + 1) 0 _)).sum _ = _
        rw [liftG_pDB_inrK_succ_any, zero_sub]) w

def pDeltaB (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) :
    PBasis (p + q) → FreeMod2 (NormalGamma A) (PBasis p) (PBasis q)
  | Sum.inl s => kkLL A p q 0 0 (deltaK (kSingle s.1 z3One))
  | Sum.inr s =>
      pDeltaRL A p q (deltaK (kSingle (tauToKIdx s) z3One)) +
      pDeltaLR A p q (evalLiftLeft A.val (deltaK (kSingle (tauToKIdx s) z3One))) +
      kkLL A p q (-1) (-1) (koszulHom A.val (tauToKIdx s))

lemma liftG2_pDeltaB_inlK (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (n : ℤ)
    (u : KChain) (hu : ∀ s : KIdx, s.deg ≠ p + q → u s = 0) :
    liftG2 (pDeltaB A p q) (inlK A (p + q) n u) = kkLL A p q n n (deltaK u) := by
  have hsingle : ∀ (s : KIdx) (hs : s.deg = p + q) (m : Fin 3 → ℤ) (c : ℤ),
      liftG2 (pDeltaB A p q) (Finsupp.single (⟨n, m⟩, Sum.inl ⟨s, hs⟩) c) =
        kkLL A p q n n (deltaK (kSingle s (Finsupp.single m c))) := by
    intro s hs m c
    rw [liftG2_single]
    simp only [pDeltaB, kkLL]
    have hsum1 : ∀ (S : Finset (KIdxDeg p))
        (f : KIdxDeg p → FreeMod2 (NormalGamma A) (PBasis p) (PBasis q)),
        ((∑ i ∈ S, f i).sum fun ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩ d =>
          Finsupp.single (((⟨n, m⟩ : NormalGamma A) * g₁, b₁),
            ((⟨n, m⟩ : NormalGamma A) * g₂, b₂)) (c * d)) =
        ∑ i ∈ S, (f i).sum fun ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩ d =>
          Finsupp.single (((⟨n, m⟩ : NormalGamma A) * g₁, b₁),
            ((⟨n, m⟩ : NormalGamma A) * g₂, b₂)) (c * d) := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          ih, Finset.sum_insert ha]
    have hsum2 : ∀ (S : Finset (KIdxDeg q))
        (f : KIdxDeg q → FreeMod2 (NormalGamma A) (PBasis p) (PBasis q)),
        ((∑ i ∈ S, f i).sum fun ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩ d =>
          Finsupp.single (((⟨n, m⟩ : NormalGamma A) * g₁, b₁),
            ((⟨n, m⟩ : NormalGamma A) * g₂, b₂)) (c * d)) =
        ∑ i ∈ S, (f i).sum fun ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩ d =>
          Finsupp.single (((⟨n, m⟩ : NormalGamma A) * g₁, b₁),
            ((⟨n, m⟩ : NormalGamma A) * g₂, b₂)) (c * d) := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          ih, Finset.sum_insert ha]
    rw [hsum1]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [hsum2]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [deltaK_kSingle_single, z3One, deltaK_kSingle_single]
    dsimp only
    split_ifs
    · simp
    · rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]
      dsimp only
      rw [ngMul_zero_turn, ngMul_zero_turn, add_zero, zero_add, one_mul]
  have hfin : ∀ S : Finset KIdx, (∀ s ∈ S, s.deg = p + q) →
      liftG2 (pDeltaB A p q) (inlK A (p + q) n (∑ s ∈ S, kSingle s (u s))) =
        kkLL A p q n n (deltaK (∑ s ∈ S, kSingle s (u s))) := by
    intro S hS; classical
    induction S using Finset.induction_on with
    | empty => simp [inlK_zero, liftG2_zero, deltaK_zero, kkLL_zero]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, inlK_add, liftG2_add, deltaK_add, kkLL_add,
        ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))]
      congr 1
      have ha' := hS a (Finset.mem_insert_self a S)
      induction u a using Finsupp.induction_linear with
      | zero =>
        have hk0 : kSingle a 0 = 0 := by funext t; simp [kSingle]
        rw [hk0, inlK_zero, liftG2_zero, deltaK_zero, kkLL_zero]
      | add p₁ p₂ hp₁ hp₂ =>
        have hka : kSingle a (p₁ + p₂) = kSingle a p₁ + kSingle a p₂ := by
          funext t; by_cases ht : t = a <;> simp [kSingle, ht]
        rw [hka, inlK_add, liftG2_add, deltaK_add, kkLL_add, hp₁, hp₂]
      | single m c =>
        rw [inlK_kSingle_single A (p + q) n m c a ha']
        exact hsingle a ha' m c
  have hu_eq : u = ∑ s ∈ Finset.univ.filter (fun s : KIdx => s.deg = p + q), kSingle s (u s) := by
    funext t; rw [Finset.sum_apply]
    by_cases ht : t.deg = p + q
    · rw [Finset.sum_eq_single t]
      · simp [kSingle]
      · intro s _ hne; simp [kSingle, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩) h
    · rw [hu t ht, Finset.sum_eq_zero]
      intro s hs; have hsd := (Finset.mem_filter.mp hs).2
      simp [kSingle, show t ≠ s from fun he => ht (he ▸ hsd)]
  conv_lhs => rw [hu_eq]
  conv_rhs => rw [hu_eq]
  exact hfin _ (fun s hs => (Finset.mem_filter.mp hs).2)

lemma liftG2_pDeltaB_inrK (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q r : ℕ)
    (h : p + q = r + 1) (u : KChain) (hu : ∀ s : KIdx, s.deg ≠ r → u s = 0) :
    liftG2 (pDeltaB A p q) ((h.symm ▸ inrK A r 0 u : FreeMod (NormalGamma A) (PBasis (p + q)))) =
      pDeltaRL A p q (deltaK u) + pDeltaLR A p q (evalLiftLeft A.val (deltaK u)) +
        kkLL A p q (-1) (-1) (evalSemiKK A.val (koszulHom A.val) u) := by
  have hsingle : ∀ (s : KIdx) (hs : s.deg = r) (m : Fin 3 → ℤ) (c : ℤ),
      liftG2 (pDeltaB A p q)
          (Finsupp.single (⟨0, m⟩, (h.symm ▸ (Sum.inr ⟨s, hs⟩ : PBasis (r + 1)))) c) =
        pDeltaRL A p q (deltaK (kSingle s (Finsupp.single m c))) +
          pDeltaLR A p q (evalLiftLeft A.val (deltaK (kSingle s (Finsupp.single m c)))) +
          kkLL A p q (-1) (-1)
            (evalSemiKK A.val (koszulHom A.val) (kSingle s (Finsupp.single m c))) := by
    intro s hs m c
    have hpb : (h.symm ▸ (Sum.inr ⟨s, hs⟩ : PBasis (r + 1)) : PBasis (p + q)) =
        Sum.inr (h.symm ▸ (⟨s, hs⟩ : TauIdx (r + 1))) := by
      have : ∀ {a b : ℕ} (hab : a = b) (x : TauIdx a),
          (hab ▸ (Sum.inr x : PBasis a) : PBasis b) = Sum.inr (hab ▸ x) := by
        intro a b hab x; subst hab; rfl
      exact this h.symm ⟨s, hs⟩
    have htau : tauToKIdx (h.symm ▸ (⟨s, hs⟩ : TauIdx (r + 1)) : TauIdx (p + q)) = s := by
      have : ∀ {a b : ℕ} (hab : a = b) (x : TauIdx a), tauToKIdx (hab ▸ x) = tauToKIdx x := by
        intro a b hab x; subst hab; rfl
      rw [this h.symm ⟨s, hs⟩]; rfl
    rw [hpb, liftG2_single]
    simp only [pDeltaB, htau]
    rw [Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp only [mul_add, Finsupp.single_add])]
    have hsum_gen : ∀ {ι : Type} (S : Finset ι)
        (f : ι → FreeMod2 (NormalGamma A) (PBasis p) (PBasis q)),
        ((∑ i ∈ S, f i).sum fun ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩ d =>
          Finsupp.single (((⟨0, m⟩ : NormalGamma A) * g₁, b₁),
            ((⟨0, m⟩ : NormalGamma A) * g₂, b₂)) (c * d)) =
        ∑ i ∈ S, (f i).sum fun ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩ d =>
          Finsupp.single (((⟨0, m⟩ : NormalGamma A) * g₁, b₁),
            ((⟨0, m⟩ : NormalGamma A) * g₂, b₂)) (c * d) := by
      intro ι S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          ih, Finset.sum_insert ha]
    congr 1
    · congr 1
      · -- Term 1: pDeltaRL
        cases p with
        | zero => simp [pDeltaRL]
        | succ p' =>
          simp only [pDeltaRL, kkRL]
          rw [hsum_gen]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [hsum_gen]
          refine Finset.sum_congr rfl fun t₂ _ => ?_
          rw [z3One, deltaK_kSingle_single, deltaK_kSingle_single]
          dsimp only
          split_ifs
          · simp
          · rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp)]
            dsimp only
            rw [ngMul_zero_turn, ngMul_zero_turn, add_zero, zero_add, one_mul]
      · -- Term 2: pDeltaLR
        cases q with
        | zero => simp [pDeltaLR]
        | succ q' =>
          simp only [pDeltaLR]
          have hsmul_sum : ∀ (w : FreeMod2 (NormalGamma A) (PBasis p) (PBasis (q' + 1))),
              ((((-1 : ℤ) ^ p) • w).sum fun ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩ d =>
                Finsupp.single (((⟨0, m⟩ : NormalGamma A) * g₁, b₁),
                  ((⟨0, m⟩ : NormalGamma A) * g₂, b₂)) (c * d)) =
              ((-1 : ℤ) ^ p) • (w.sum fun ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩ d =>
                Finsupp.single (((⟨0, m⟩ : NormalGamma A) * g₁, b₁),
                  ((⟨0, m⟩ : NormalGamma A) * g₂, b₂)) (c * d)) := by
            intro w
            induction w using Finsupp.induction_linear with
            | zero => simp
            | add w₁ w₂ hw₁ hw₂ =>
              rw [smul_add,
                Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
                smul_add, hw₁, hw₂]
            | single z d =>
              rcases z with ⟨⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩
              rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul]
              dsimp only; congr 1; ring
          rw [hsmul_sum]
          congr 1
          simp only [kkLR]
          rw [hsum_gen]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [hsum_gen]
          refine Finset.sum_congr rfl fun t₂ _ => ?_
          simp only [evalLiftLeft]
          rw [z3One]
          have hfin_k : ∀ (S : Finset KIdx) (f : KIdx → Z3Poly2),
              ((∑ i ∈ S, f i).sum fun ⟨m₁, m₂⟩ d =>
                Finsupp.single (((⟨-1, m₁⟩ : NormalGamma A), (Sum.inl t₁ : PBasis p)),
                  ((⟨0, m₂⟩ : NormalGamma A), (Sum.inr t₂ : PBasis (q' + 1)))) d) =
              ∑ i ∈ S, (f i).sum fun ⟨m₁, m₂⟩ d =>
                Finsupp.single (((⟨-1, m₁⟩ : NormalGamma A), (Sum.inl t₁ : PBasis p)),
                  ((⟨0, m₂⟩ : NormalGamma A), (Sum.inr t₂ : PBasis (q' + 1)))) d := by
            intro S f; classical
            induction S using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              rw [Finset.sum_insert ha,
                Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp only [Finsupp.single_add]),
                ih, Finset.sum_insert ha]
          rw [hfin_k, hfin_k, hsum_gen]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [deltaK_kSingle_single, deltaK_kSingle_single]
          dsimp only
          split_ifs
          · simp
          · rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
            simp only [z3Mono, mapAPoly_single, Matrix.mulVec_zero, zero_add, one_mul]
            induction koszulLift A.val p₁ t₁.1 using Finsupp.induction_linear with
            | zero => simp [z3Mul_zero]
            | add q₁ q₂ hq₁ hq₂ =>
              rw [z3Mul_add, z3Mul_add,
                Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp only [Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ => by simp)
                  (fun _ _ _ => by simp only [Finsupp.single_add]), hq₁, hq₂]
            | single dm dc =>
              rw [z3Mul_single, z3Mul_single, Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
              dsimp only
              rw [ngMul_neg_one_turn, ngMul_zero_turn, zero_sub, zero_add]
              exact congrArg (Finsupp.single _) (by ring)
    · -- Term 3: kkLL (-1) (-1) (evalSemiKK)
      simp only [kkLL]
      rw [hsum_gen]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [hsum_gen]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      have heval : evalSemiKK A.val (koszulHom A.val) (kSingle s (Finsupp.single m c))
          (t₁.1, t₂.1) =
          (koszulHom A.val s (t₁.1, t₂.1)).sum fun ⟨m₁, m₂⟩ hc =>
            Finsupp.single (A.val.mulVec m + m₁, A.val.mulVec m + m₂) (c * hc) := by
        simp only [evalSemiKK]
        rw [Finset.sum_eq_single s]
        · simp only [kSingle, ite_true]
          rw [Finsupp.sum_single_index (by simp)]
        · intro r' _ hne; simp [kSingle, hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [heval]
      induction koszulHom A.val s (t₁.1, t₂.1) using Finsupp.induction_linear with
      | zero => simp
      | add w₁ w₂ hw₁ hw₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [Finsupp.single_add]), hw₁, hw₂]
      | single mm hc =>
        cases mm with | mk m₁ m₂ =>
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        dsimp only
        rw [ngMul_neg_one_turn, ngMul_neg_one_turn, zero_sub]
  have hcast_add : ∀ (x y : FreeMod (NormalGamma A) (PBasis (r + 1))),
      (h.symm ▸ (x + y) : FreeMod (NormalGamma A) (PBasis (p + q))) =
        (h.symm ▸ x) + (h.symm ▸ y) := by
    have : ∀ {a b : ℕ} (hab : a = b) (x y : FreeMod (NormalGamma A) (PBasis a)),
        (hab ▸ (x + y) : FreeMod (NormalGamma A) (PBasis b)) = (hab ▸ x) + (hab ▸ y) := by
      intro a b hab x y; subst hab; rfl
    exact this h.symm
  have hcast_zero : (h.symm ▸ (0 : FreeMod (NormalGamma A) (PBasis (r + 1))) :
      FreeMod (NormalGamma A) (PBasis (p + q))) = 0 := by
    have : ∀ {a b : ℕ} (hab : a = b),
        (hab ▸ (0 : FreeMod (NormalGamma A) (PBasis a)) :
          FreeMod (NormalGamma A) (PBasis b)) = 0 := by
      intro a b hab; subst hab; rfl
    exact this h.symm
  have hcast_single : ∀ (g : NormalGamma A) (b : PBasis (r + 1)) (c : ℤ),
      (h.symm ▸ (Finsupp.single (g, b) c) : FreeMod (NormalGamma A) (PBasis (p + q))) =
        Finsupp.single (g, h.symm ▸ b) c := by
    have : ∀ {a b : ℕ} (hab : a = b) (g : NormalGamma A) (x : PBasis a) (c : ℤ),
        (hab ▸ (Finsupp.single (g, x) c) : FreeMod (NormalGamma A) (PBasis b)) =
          Finsupp.single (g, hab ▸ x) c := by
      intro a b hab g x c; subst hab; rfl
    exact this h.symm
  have hfin : ∀ S : Finset KIdx, (∀ s ∈ S, s.deg = r) →
      liftG2 (pDeltaB A p q)
          (h.symm ▸ inrK A r 0 (∑ s ∈ S, kSingle s (u s))) =
        pDeltaRL A p q (deltaK (∑ s ∈ S, kSingle s (u s))) +
          pDeltaLR A p q (evalLiftLeft A.val (deltaK (∑ s ∈ S, kSingle s (u s)))) +
          kkLL A p q (-1) (-1)
            (evalSemiKK A.val (koszulHom A.val) (∑ s ∈ S, kSingle s (u s))) := by
    intro S hS; classical
    induction S using Finset.induction_on with
    | empty =>
      simp [inrK_zero, hcast_zero, liftG2_zero, deltaK_zero, evalLiftLeft_zero, evalSemiKK_zero,
        pDeltaRL_zero, pDeltaLR_zero, kkLL_zero]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, inrK_add, hcast_add, liftG2_add, deltaK_add, evalLiftLeft_add,
        evalSemiKK_add, pDeltaRL_add, pDeltaLR_add, kkLL_add,
        ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))]
      have ha' := hS a (Finset.mem_insert_self a S)
      have hterm : liftG2 (pDeltaB A p q) (h.symm ▸ inrK A r 0 (kSingle a (u a))) =
          pDeltaRL A p q (deltaK (kSingle a (u a))) +
            pDeltaLR A p q (evalLiftLeft A.val (deltaK (kSingle a (u a)))) +
            kkLL A p q (-1) (-1) (evalSemiKK A.val (koszulHom A.val) (kSingle a (u a))) := by
        induction u a using Finsupp.induction_linear with
        | zero =>
          have hk0 : kSingle a 0 = 0 := by funext t; simp [kSingle]
          rw [hk0, inrK_zero, hcast_zero, liftG2_zero, deltaK_zero, evalLiftLeft_zero,
            evalSemiKK_zero, pDeltaRL_zero, pDeltaLR_zero, kkLL_zero, add_zero, add_zero]
        | add p₁ p₂ hp₁ hp₂ =>
          have hka : kSingle a (p₁ + p₂) = kSingle a p₁ + kSingle a p₂ := by
            funext t; by_cases ht : t = a <;> simp [kSingle, ht]
          rw [hka, inrK_add, hcast_add, liftG2_add, deltaK_add, evalLiftLeft_add, evalSemiKK_add,
            pDeltaRL_add, pDeltaLR_add, kkLL_add, hp₁, hp₂]; abel
        | single m c =>
          rw [inrK_kSingle_single A r 0 m c a ha', hcast_single]
          exact hsingle a ha' m c
      rw [hterm]; abel
  have hu_eq : u = ∑ s ∈ Finset.univ.filter (fun s : KIdx => s.deg = r), kSingle s (u s) := by
    funext t; rw [Finset.sum_apply]
    by_cases ht : t.deg = r
    · rw [Finset.sum_eq_single t]
      · simp [kSingle]
      · intro s _ hne; simp [kSingle, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩) h
    · rw [hu t ht, Finset.sum_eq_zero]
      intro s hs; have hsd := (Finset.mem_filter.mp hs).2
      simp [kSingle, show t ≠ s from fun he => ht (he ▸ hsd)]
  conv_lhs => rw [hu_eq]
  conv_rhs => rw [hu_eq]
  exact hfin _ (fun s hs => (Finset.mem_filter.mp hs).2)

lemma p_d_delta (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (p q : ℕ) (b : PBasis (p + q + 1)) :
    mapLeft2 (liftGLin (pDB A p))
        (pDeltaB A (p + 1) q ((show p + q + 1 = p + 1 + q by omega) ▸ b)) +
      ((-1 : ℤ) ^ p) • mapRight2 (liftGLin (pDB A q)) (pDeltaB A p (q + 1) b) =
    liftG2 (pDeltaB A p q) (pDB A (p + q) b) := by
  have hcast_inl : ∀ {n m : ℕ} (h : n = m) (s : KIdxDeg n),
      (h ▸ (Sum.inl s : PBasis n) : PBasis m) = Sum.inl ⟨s.1, h ▸ s.2⟩ := by
    intro n m h s; subst h; rfl
  have hcast_inr_tau : ∀ {a b : ℕ} (hab : a = b) (x : TauIdx a),
      (hab ▸ (Sum.inr x : PBasis a) : PBasis b) = Sum.inr (hab ▸ x) := by
    intro a b hab x; subst hab; rfl
  have htau_cast : ∀ {a b : ℕ} (hab : a = b) (x : TauIdx a),
      tauToKIdx (hab ▸ x) = tauToKIdx x := by
    intro a b hab x; subst hab; rfl
  cases b with
  | inl s =>
    rw [hcast_inl (show p + q + 1 = p + 1 + q by omega) s, pDB_inl]
    simp only [pDeltaB]
    rw [mapLeft2_pDB_kkLL, mapRight2_pDB_kkLL, ← kkLL_dKK_eq, dKK_deltaK, dK_kSingle_one,
      liftG2_pDeltaB_inlK A p q 0 (dKBasis s.1)
        (fun t ht => by by_contra h; exact ht (by have := dKBasis_deg s.1 t h; omega))]
  | inr s =>
    rw [hcast_inr_tau (show p + q + 1 = p + 1 + q by omega) s]
    simp only [pDeltaB]
    rw [htau_cast]
    change KIdxDeg (p + q) at s
    simp only [tauToKIdx, mapLeft2_add, mapRight2_add, smul_add]
    rw [mapLeft2_pDB_pDeltaRL, mapLeft2_pDB_pDeltaLR, mapLeft2_pDB_kkLL,
      mapRight2_pDB_pDeltaRL, mapRight2_pDB_pDeltaLR, mapRight2_pDB_kkLL,
      evalLiftRight_evalLiftLeft]
    -- Combine dKKL + (-1)^p dKKR into dKK on all 3 terms
    have hLL_hom : kkLL A p q (-1) (-1) (dKKL (koszulHom A.val s.1)) +
        ((-1 : ℤ) ^ p) • kkLL A p q (-1) (-1) (dKKR (koszulHom A.val s.1)) =
        kkLL A p q (-1) (-1) (dKK (koszulHom A.val s.1)) := (kkLL_dKK_eq _ _ _ _ _ _).symm
    have hRL_del : - pDeltaRL A p q (dKKL (deltaK (kSingle s.1 z3One))) +
        ((-1 : ℤ) ^ p) • pDeltaRL A p q (dKKR (deltaK (kSingle s.1 z3One))) =
        - pDeltaRL A p q (dKK (deltaK (kSingle s.1 z3One))) := by
      cases p with
      | zero => simp [pDeltaRL]
      | succ p' =>
        simp only [pDeltaRL, kkRL_dKK_eq, pow_succ, mul_neg, mul_one, neg_smul]
        have halg : ∀ (a b : FreeMod2 (NormalGamma A) (PBasis (p' + 1)) (PBasis q)),
            -a + -((-1 : ℤ) ^ p' • b) = -(a + (-1 : ℤ) ^ p' • b) := fun _ _ => by abel
        exact halg _ _
    have hLR_del : - pDeltaLR A p q (dKKL (evalLiftLeft A.val (deltaK (kSingle s.1 z3One)))) -
        ((-1 : ℤ) ^ p) • pDeltaLR A p q (dKKR (evalLiftLeft A.val (deltaK (kSingle s.1 z3One)))) =
        - pDeltaLR A p q (dKK (evalLiftLeft A.val (deltaK (kSingle s.1 z3One)))) := by
      cases q with
      | zero => simp [pDeltaLR]
      | succ q' =>
        simp only [pDeltaLR, kkLR_dKK_eq, smul_add, smul_smul]
        have halg : ∀ (a b : FreeMod2 (NormalGamma A) (PBasis p) (PBasis (q' + 1))),
            -a - b = -(a + b) := fun _ _ => by abel
        exact halg _ _
    -- Rearrange LHS before applying `dKK_koszulHom`, `dKK_deltaK`, `dKK_evalLiftLeft`
    have hLHS_alg : ∀ (a b c d e f g h1 i : FreeMod2 (NormalGamma A) (PBasis p) (PBasis q)),
        (a - b - c + -d + e) + (f + (g - a - h1) + i) =
          (e + i + g) - b + (-c + f) + (-d - h1) := fun _ _ _ _ _ _ _ _ _ => by abel
    rw [hLHS_alg, hLL_hom, hRL_del, hLR_del, dKK_koszulHom, dKK_evalLiftLeft, dKK_deltaK,
      dK_kSingle_one, kkLL_sub, kkLL_sub]
    have hLL_simp : ∀ (a b c : FreeMod2 (NormalGamma A) (PBasis p) (PBasis q)),
        a - b - c + b = a - c := fun _ _ _ => by abel
    rw [hLL_simp]
    -- Now expand RHS: `liftG2 (pDeltaB A p q) (pDB A (p + q) (Sum.inr s))`
    by_cases hpq : p + q = 0
    · have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst hp0; subst hq0
      rcases s with ⟨s, hs⟩
      cases s <;> simp [KIdx.deg] at hs
      have hd0 : dKBasis .e0 = 0 := by funext t; simp [dKBasis]
      rw [hd0]
      simp only [pDB, liftG2_sub, pDeltaRL, pDeltaLR, evalSemiKK_zero, kkLL_zero,
        sub_zero, neg_zero, add_zero]
      rw [liftG2_pDeltaB_inlK A 0 0 (-1) (koszulLift A.val .e0) (koszulLift_deg A.val .e0),
        liftG2_pDeltaB_inlK A 0 0 0 (kSingle .e0 z3One)
          (fun t ht => if he : t = .e0 then absurd (he ▸ rfl) ht else if_neg he)]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpq
      have hdb_eq : pDB A (p + q) (Sum.inr s) =
          inlK A (p + q) (-1) (koszulLift A.val s.1) -
            inlK A (p + q) 0 (kSingle s.1 z3One) -
            (hr.symm ▸ inrK A r 0 (dKBasis s.1) : FreeMod (NormalGamma A) (PBasis (p + q))) := by
        have : ∀ (k : ℕ) (hk : k = r + 1) (s' : KIdxDeg k),
            pDB A k (Sum.inr s') =
              inlK A k (-1) (koszulLift A.val s'.1) - inlK A k 0 (kSingle s'.1 z3One) -
                (hk.symm ▸ inrK A r 0 (dKBasis s'.1)) := by
          intro k hk s'; subst hk; rfl
        exact this (p + q) hr s
      rw [hdb_eq, liftG2_sub, liftG2_sub,
        liftG2_pDeltaB_inlK A p q (-1) (koszulLift A.val s.1)
          (fun t ht => koszulLift_deg A.val s.1 t (by have := s.2; omega)),
        liftG2_pDeltaB_inlK A p q 0 (kSingle s.1 z3One)
          (fun t ht => if he : t = s.1 then absurd (he ▸ s.2) ht else if_neg he),
        liftG2_pDeltaB_inrK A p q r hr (dKBasis s.1)
          (fun t ht => by
            by_contra hd; exact ht (by have := dKBasis_deg s.1 t hd; have := s.2; omega))]
      have hfin_alg : ∀ (a b c d e : FreeMod2 (NormalGamma A) (PBasis p) (PBasis q)),
          (a - b) - c + (-d) + (-e) = a - c - (d + e + b) := fun _ _ _ _ _ => by abel
      exact hfin_alg _ _ _ _ _

def PRes (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) : FreeRes (NormalGamma A) where
  B := PBasis
  dB := pDB A
  epsB := pEpsB
  eta0 := pEta0 A
  s := pS A
  deltaB := pDeltaB A
  eps_eta0 := pEps_eta0 A
  eps_d0 := pEps_d0 A
  d_d := pDB_d_d A
  s0_hom := pS0_hom A
  s_hom := pS_hom A
  eps_delta00 b := by
    cases b with
    | inr e => exact e.elim
    | inl s =>
      rcases s with ⟨s, hs⟩
      cases s <;> simp [KIdx.deg] at hs
      simp only [pDeltaB, kkLL]
      rw [Finset.sum_eq_single (⟨.e0, rfl⟩ : KIdxDeg 0),
        Finset.sum_eq_single (⟨.e0, rfl⟩ : KIdxDeg 0)]
      · rw [z3One, deltaK_kSingle_single]
        simp [shuffleCoeff, evalC2_single, pEpsB]
      · rintro ⟨t, ht⟩ _ hne; cases t <;> simp [KIdx.deg] at ht; exact absurd rfl hne
      · intro h; exact absurd (Finset.mem_univ _) h
      · rintro ⟨t, ht⟩ _ hne; cases t <;> simp [KIdx.deg] at ht; exact absurd rfl hne
      · intro h; exact absurd (Finset.mem_univ _) h
  d_delta := p_d_delta A

/-! ### Step 3C: `GroupCohomology A R k ≃ₗ[R] (BarRes (NormalGamma A)).Cohom R k` -/

lemma barRes_diff_eq (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ)
    (φ : (BarRes (NormalGamma A)).B k → R) (xs : (BarRes (NormalGamma A)).B (k + 1)) :
    (BarRes (NormalGamma A)).diff R k φ xs =
      ∑ i : Fin (k + 2), ((-1 : R) ^ i.val) * φ (barFaceG i xs) := by
  change (Fin k → NormalGamma A) → R at φ
  change Fin (k + 1) → NormalGamma A at xs
  change evalC φ (barDB k xs) = _
  simp only [barDB, evalC_add, evalC_single, Int.cast_one, one_mul]
  have hsum : ∀ (S : Finset (Fin (k + 1)))
      (f : Fin (k + 1) → FreeMod (NormalGamma A) (Fin k → NormalGamma A)),
      evalC φ (∑ i ∈ S, f i) = ∑ i ∈ S, evalC φ (f i) := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => exact evalC_zero φ
    | insert a S ha ih => rw [Finset.sum_insert ha, evalC_add, ih, Finset.sum_insert ha]
  rw [hsum]
  symm
  rw [Fin.sum_univ_succ]
  symm
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  refine congrArg₂ (· + ·) rfl ?_
  exact Finset.sum_congr rfl fun i _ => by rw [evalC_single]; push_cast; rfl

lemma barFaceG_gammaEquiv (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) {k : ℕ}
    (i : Fin (k + 2)) (xs : Fin (k + 1) → Gamma A) :
    barFaceG i (fun j => gammaEquivNormal A (xs j)) =
      fun j => gammaEquivNormal A (barFace i xs j) := by
  funext j
  simp only [barFaceG, barFace]
  split_ifs
  · rfl
  · exact (map_mul (gammaEquivNormal A) _ _).symm
  · rfl

lemma barFace_gammaEquiv_symm (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) {k : ℕ}
    (i : Fin (k + 2)) (ys : Fin (k + 1) → NormalGamma A) :
    barFace i (fun j => (gammaEquivNormal A).symm (ys j)) =
      fun j => (gammaEquivNormal A).symm (barFaceG i ys j) := by
  funext j
  simp only [barFace, barFaceG]
  split_ifs
  · rfl
  · exact (map_mul (gammaEquivNormal A).symm _ _).symm
  · rfl

def barToNormalLin (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ) :
    BarCochain A R k →ₗ[R] ((BarRes (NormalGamma A)).B k → R) where
  toFun f ys := f (fun j => (gammaEquivNormal A).symm (ys j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def normalToBarLin (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ) :
    ((BarRes (NormalGamma A)).B k → R) →ₗ[R] BarCochain A R k where
  toFun g xs := g (fun j => gammaEquivNormal A (xs j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma barToNormalLin_comm (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R]
    (k : ℕ) (f : BarCochain A R k) :
    (BarRes (NormalGamma A)).diff R k (barToNormalLin A R k f) =
      barToNormalLin A R (k + 1) (barDiff A R k f) := by
  funext ys
  rw [barRes_diff_eq A R k (barToNormalLin A R k f) ys]
  simp only [barToNormalLin, barDiff, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (((-1 : R) ^ i.val) * ·) (congrArg f (barFace_gammaEquiv_symm A i ys).symm)

lemma normalToBarLin_comm (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R]
    (k : ℕ) (g : (BarRes (NormalGamma A)).B k → R) :
    barDiff A R k (normalToBarLin A R k g) =
      normalToBarLin A R (k + 1) ((BarRes (NormalGamma A)).diff R k g) := by
  funext xs
  simp only [normalToBarLin, barDiff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [barRes_diff_eq A R k g (fun j => gammaEquivNormal A (xs j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (((-1 : R) ^ i.val) * ·) (congrArg g (barFaceG_gammaEquiv A i xs).symm)

def barToNormalCohom (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ) :
    GroupCohomology A R k ≃ₗ[R] (BarRes (NormalGamma A)).Cohom R k :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _
      (LinearMap.codRestrict (LinearMap.ker ((BarRes (NormalGamma A)).diff R k))
        ((barToNormalLin A R k).comp (LinearMap.ker (barDiff A R k)).subtype)
        (fun ⟨f, hf⟩ => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, barToNormalLin_comm,
            hf, map_zero]))
      (by
        rintro ⟨f, hf⟩ hmem
        rw [Submodule.mem_comap] at hmem ⊢
        cases k with
        | zero =>
          simp only [barCoboundaries, Submodule.mem_bot, Submodule.coe_subtype] at hmem
          rw [Submodule.mem_comap]
          simp only [FreeRes.coboundaries, Submodule.mem_bot, LinearMap.codRestrict_apply,
            LinearMap.comp_apply, Submodule.coe_subtype]
          rw [hmem, map_zero]
        | succ m =>
          rcases hmem with ⟨u, hu⟩
          change barDiff A R m u = f at hu
          refine ⟨barToNormalLin A R m u, ?_⟩
          simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype]
          rw [barToNormalLin_comm, hu]))
    (Submodule.mapQ _ _
      (LinearMap.codRestrict (LinearMap.ker (barDiff A R k))
        ((normalToBarLin A R k).comp
          (LinearMap.ker ((BarRes (NormalGamma A)).diff R k)).subtype)
        (fun ⟨g, hg⟩ => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, normalToBarLin_comm,
            hg, map_zero]))
      (by
        rintro ⟨g, hg⟩ hmem
        rw [Submodule.mem_comap] at hmem ⊢
        cases k with
        | zero =>
          simp only [FreeRes.coboundaries, Submodule.mem_bot, Submodule.coe_subtype] at hmem
          rw [Submodule.mem_comap]
          simp only [barCoboundaries, Submodule.mem_bot, LinearMap.codRestrict_apply,
            LinearMap.comp_apply, Submodule.coe_subtype]
          rw [hmem, map_zero]
        | succ m =>
          rcases hmem with ⟨v, hv⟩
          change (BarRes (NormalGamma A)).diff R m v = g at hv
          refine ⟨normalToBarLin A R m v, ?_⟩
          simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype]
          rw [normalToBarLin_comm, hv]))
    (by
      apply LinearMap.ext; intro q
      refine Quotient.inductionOn' q fun ⟨g, hg⟩ => ?_
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext; funext ys
      simp [barToNormalLin, normalToBarLin])
    (by
      apply LinearMap.ext; intro q
      refine Quotient.inductionOn' q fun ⟨f, hf⟩ => ?_
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext; funext xs
      simp [barToNormalLin, normalToBarLin])

lemma barToNormalCohom_one (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R]
    (h1 : barDiff A R 0 (barOne A R) = 0)
    (h1' : (BarRes (NormalGamma A)).diff R 0 ((BarRes (NormalGamma A)).oneRaw R) = 0) :
    barToNormalCohom A R 0 (Submodule.Quotient.mk ⟨barOne A R, h1⟩) =
      Submodule.Quotient.mk ⟨(BarRes (NormalGamma A)).oneRaw R, h1'⟩ := by
  change (Submodule.Quotient.mk
    (⟨barToNormalLin A R 0 (barOne A R), _⟩ :
      LinearMap.ker ((BarRes (NormalGamma A)).diff R 0)) :
    (BarRes (NormalGamma A)).Cohom R 0) = _
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext; funext ys
  exact Int.cast_one.symm

lemma barToNormalCohom_cup (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R]
    (p q : ℕ) (x : BarCochain A R p) (y : BarCochain A R q)
    (_hx : barDiff A R p x = 0) (_hy : barDiff A R q y = 0)
    (hxy : barDiff A R (p + q) (barCup A R p q x y) = 0)
    (_hx' : (BarRes (NormalGamma A)).diff R p (barToNormalLin A R p x) = 0)
    (_hy' : (BarRes (NormalGamma A)).diff R q (barToNormalLin A R q y) = 0)
    (hxy' : (BarRes (NormalGamma A)).diff R (p + q)
      ((BarRes (NormalGamma A)).cupRaw R p q
        (barToNormalLin A R p x) (barToNormalLin A R q y)) = 0) :
    barToNormalCohom A R (p + q) (Submodule.Quotient.mk ⟨barCup A R p q x y, hxy⟩) =
      Submodule.Quotient.mk
        ⟨(BarRes (NormalGamma A)).cupRaw R p q
          (barToNormalLin A R p x) (barToNormalLin A R q y), hxy'⟩ := by
  change (Submodule.Quotient.mk
    (⟨barToNormalLin A R (p + q) (barCup A R p q x y), _⟩ :
      LinearMap.ker ((BarRes (NormalGamma A)).diff R (p + q))) :
    (BarRes (NormalGamma A)).Cohom R (p + q)) = _
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext; funext ys
  dsimp only [FreeRes.cupRaw, BarRes, barDeltaB]
  rw [evalC2_single, Int.cast_one, one_mul]
  rfl

/-! ### Step 3D: `(PRes A).Cohom R k ≃ₗ[R] Torus3Cohomology A R k` and Cup Product Match -/

lemma epsPoly_dKBasis (s t : KIdx) : epsPoly (dKBasis s t) = 0 := by
  cases s <;> cases t <;>
    simp [dKBasis, z3Mono, z3One, epsPoly_zero, epsPoly_sub, epsPoly_single]

lemma pRes_diff_eq (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R]
    (k : ℕ) (φ : PBasis k → R) :
    (PRes A).diff R k φ =
      Sum.elim (0 : KIdxDeg (k + 1) → R)
        (extDiff A R k (fun s => φ (Sum.inl s)) : TauIdx (k + 1) → R) := by
  funext b
  change evalC φ (pDB A k b) = _
  cases b with
  | inl s =>
    rw [pDB_inl, evalC_inlK]
    change ∑ t : KIdxDeg k, ((epsPoly (dKBasis s.1 t.1) : ℤ) : R) * φ (Sum.inl t) = 0
    refine Finset.sum_eq_zero fun t _ => by simp [epsPoly_dKBasis]
  | inr s =>
    change KIdxDeg k at s
    have hcore : evalC φ (inlK A k (-1) (koszulLift A.val s.1) - inlK A k 0 (kSingle s.1 z3One)) =
        extDiff A R k (fun r => φ (Sum.inl r)) s := by
      simp only [extDiff, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [evalC_sub, evalC_inlK, evalC_inlK, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [eps_koszulLift, sub_mul]
      congr 1
      by_cases hsr : s = r
      · subst hsr; simp [kSingle, z3One, epsPoly_single]
      · have hne : r.1 ≠ s.1 := fun he => hsr (Subtype.ext he).symm
        simp [kSingle, hsr, hne, epsPoly_zero]
    cases k with
    | zero => exact hcore
    | succ r =>
      change evalC φ (inlK A (r + 1) (-1) (koszulLift A.val s.1) -
        inlK A (r + 1) 0 (kSingle s.1 z3One) - inrK A r 0 (dKBasis s.1)) =
        extDiff A R (r + 1) (fun t => φ (Sum.inl t)) s
      rw [evalC_sub, evalC_inrK, hcore]
      have hz : ∑ t : KIdxDeg r, ((epsPoly (dKBasis s.1 t.1) : ℤ) : R) * φ (Sum.inr t) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [epsPoly_dKBasis]
      rw [hz, sub_zero]

lemma pRes_diff_eq_zero_iff (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R]
    (k : ℕ) (φ : PBasis k → R) :
    (PRes A).diff R k φ = 0 ↔ extDiff A R k (fun s => φ (Sum.inl s)) = 0 := by
  rw [pRes_diff_eq]
  constructor
  · intro h; funext s
    have hs := congrFun h (Sum.inr s)
    exact hs
  · intro h; funext b; cases b with
    | inl _ => rfl
    | inr s => exact congrFun h s

def pCohomToTorus3Fwd (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ) :
    (PRes A).Cohom R k →ₗ[R] Torus3Cohomology A R k :=
  Submodule.liftQ _
    { toFun := fun ⟨φ, hφ⟩ =>
        (⟨fun s => φ (Sum.inl s), (pRes_diff_eq_zero_iff A R k φ).mp hφ⟩,
          Submodule.Quotient.mk (fun t => φ (Sum.inr t)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      rintro ⟨φ, hφ⟩ hmem
      rw [Submodule.mem_comap] at hmem
      rw [LinearMap.mem_ker]
      change ((⟨fun s => φ (Sum.inl s), _⟩ : LinearMap.ker (extDiff A R k)),
        (Submodule.Quotient.mk (fun t => φ (Sum.inr t)) :
          (TauIdx k → R) ⧸ LinearMap.range (tauDiff A R k))) = 0
      cases k with
      | zero =>
        simp only [FreeRes.coboundaries, Submodule.mem_bot, Submodule.coe_subtype] at hmem
        apply Prod.ext
        · apply Subtype.ext; funext s; change φ (Sum.inl s) = 0; rw [hmem]; rfl
        · apply (Submodule.Quotient.mk_eq_zero _).mpr
          have : (fun t : TauIdx 0 => φ (Sum.inr t)) = 0 := funext fun e => e.elim
          rw [this]; exact Submodule.zero_mem _
      | succ m =>
        rcases hmem with ⟨ψ, hψ⟩
        have hψ' : φ = Sum.elim (0 : KIdxDeg (m + 1) → R)
            (extDiff A R m (fun s => ψ (Sum.inl s)) : TauIdx (m + 1) → R) :=
          hψ.symm.trans (pRes_diff_eq A R m ψ)
        apply Prod.ext
        · apply Subtype.ext; funext s
          change φ (Sum.inl s) = 0
          exact congrFun hψ' (Sum.inl s)
        · apply (Submodule.Quotient.mk_eq_zero _).mpr
          refine ⟨fun s => ψ (Sum.inl s), ?_⟩
          funext t
          exact (congrFun hψ' (Sum.inr t)).symm)

def torus3TauToPCohom (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ) :
    ((TauIdx k → R) ⧸ LinearMap.range (tauDiff A R k)) →ₗ[R] (PRes A).Cohom R k :=
  Submodule.liftQ (LinearMap.range (tauDiff A R k))
    { toFun := fun β =>
        Submodule.Quotient.mk ⟨(Sum.elim 0 β : PBasis k → R),
          (pRes_diff_eq_zero_iff A R k (Sum.elim 0 β)).mpr (map_zero _)⟩
      map_add' := fun β₁ β₂ => by
        rw [← Submodule.Quotient.mk_add]
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext; funext b; cases b with
        | inl _ => change (0 : R) = 0 + 0; rw [add_zero]
        | inr _ => rfl
      map_smul' := fun r β => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext; funext b; cases b with
        | inl _ => change (0 : R) = r * 0; rw [mul_zero]
        | inr _ => rfl }
    (by
      intro β hβ
      rw [LinearMap.mem_ker]
      change (Submodule.Quotient.mk
        (⟨(Sum.elim 0 β : PBasis k → R), _⟩ : LinearMap.ker ((PRes A).diff R k)) :
        (PRes A).Cohom R k) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      change (Sum.elim 0 β : PBasis k → R) ∈ (PRes A).coboundaries R k
      cases k with
      | zero =>
        change (Sum.elim 0 β : PBasis 0 → R) = 0
        funext b; cases b with
        | inl _ => rfl
        | inr e => exact e.elim
      | succ m =>
        rcases hβ with ⟨γ, hγ⟩
        refine ⟨(Sum.elim γ 0 : PBasis m → R), ?_⟩
        rw [pRes_diff_eq]
        funext b; cases b with
        | inl _ => rfl
        | inr t => exact congrFun hγ t)

def torus3ToPCohom (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ) :
    Torus3Cohomology A R k →ₗ[R] (PRes A).Cohom R k where
  toFun p :=
    Submodule.Quotient.mk ⟨(Sum.elim p.1.1 0 : PBasis k → R),
      (pRes_diff_eq_zero_iff A R k (Sum.elim p.1.1 0)).mpr p.1.2⟩ +
      torus3TauToPCohom A R k p.2
  map_add' p₁ p₂ := by
    rw [Prod.snd_add, map_add]
    have h1 : (Submodule.Quotient.mk ⟨(Sum.elim (p₁ + p₂).1.1 0 : PBasis k → R),
          (pRes_diff_eq_zero_iff A R k _).mpr (p₁ + p₂).1.2⟩ : (PRes A).Cohom R k) =
        Submodule.Quotient.mk ⟨(Sum.elim p₁.1.1 0 : PBasis k → R),
          (pRes_diff_eq_zero_iff A R k _).mpr p₁.1.2⟩ +
        Submodule.Quotient.mk ⟨(Sum.elim p₂.1.1 0 : PBasis k → R),
          (pRes_diff_eq_zero_iff A R k _).mpr p₂.1.2⟩ := by
      rw [← Submodule.Quotient.mk_add]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext; funext b; cases b with
      | inl _ => rfl
      | inr _ => change (0 : R) = 0 + 0; rw [add_zero]
    rw [h1]; abel
  map_smul' r p := by
    simp only [RingHom.id_apply, Prod.smul_snd, map_smul, smul_add]
    congr 1
    rw [← Submodule.Quotient.mk_smul]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext; funext b; cases b with
    | inl _ => rfl
    | inr _ => change (0 : R) = r * 0; rw [mul_zero]

def pCohomToTorus3 (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ) :
    (PRes A).Cohom R k ≃ₗ[R] Torus3Cohomology A R k :=
  LinearEquiv.ofLinearMap (pCohomToTorus3Fwd A R k) (torus3ToPCohom A R k)
    (by
      apply LinearMap.ext; rintro ⟨⟨α, hα⟩, q⟩
      refine Quotient.inductionOn' q fun β => ?_
      change pCohomToTorus3Fwd A R k
        (Submodule.Quotient.mk ⟨(Sum.elim α 0 : PBasis k → R), _⟩ +
          Submodule.Quotient.mk ⟨(Sum.elim 0 β : PBasis k → R), _⟩) =
        (⟨α, hα⟩, Submodule.Quotient.mk β)
      rw [map_add]
      apply Prod.ext
      · apply Subtype.ext; funext s; change α s + 0 = α s; rw [add_zero]
      · change Submodule.Quotient.mk (0 : TauIdx k → R) + Submodule.Quotient.mk β =
          Submodule.Quotient.mk β
        rw [Submodule.Quotient.mk_zero, zero_add])
    (by
      apply LinearMap.ext; intro q
      refine Quotient.inductionOn' q fun ⟨φ, hφ⟩ => ?_
      change (Submodule.Quotient.mk
          (⟨(Sum.elim (fun s => φ (Sum.inl s)) 0 : PBasis k → R), _⟩ :
            LinearMap.ker ((PRes A).diff R k)) : (PRes A).Cohom R k) +
        Submodule.Quotient.mk
          (⟨(Sum.elim 0 (fun t => φ (Sum.inr t)) : PBasis k → R), _⟩ :
            LinearMap.ker ((PRes A).diff R k)) =
        Submodule.Quotient.mk ⟨φ, hφ⟩
      rw [← Submodule.Quotient.mk_add]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext; funext b; cases b with
      | inl s => change φ (Sum.inl s) + 0 = φ (Sum.inl s); rw [add_zero]
      | inr t => change 0 + φ (Sum.inr t) = φ (Sum.inr t); rw [zero_add])

lemma pCohomToTorus3_mk (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ)
    (u : Torus3Cochain R k) (hu : extDiff A R k u.1 = 0)
    (hφ : (PRes A).diff R k (Sum.elim u.1 u.2) = 0) :
    pCohomToTorus3 A R k (Submodule.Quotient.mk ⟨Sum.elim u.1 u.2, hφ⟩) =
      torus3Class A R k u hu := rfl

lemma pCohomToTorus3_one (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R]
    (h1 : (PRes A).diff R 0 ((PRes A).oneRaw R) = 0)
    (h1' : extDiff A R 0 (torus3OneRaw R).1 = 0) :
    pCohomToTorus3 A R 0 (Submodule.Quotient.mk ⟨(PRes A).oneRaw R, h1⟩) =
      torus3Class A R 0 (torus3OneRaw R) h1' := by
  apply Prod.ext
  · apply Subtype.ext; funext s
    change ((pEpsB (Sum.inl s) : ℤ) : R) = 1
    simp [pEpsB]
  · change Submodule.Quotient.mk (fun t : TauIdx 0 => ((pEpsB (Sum.inr t) : ℤ) : R)) =
      Submodule.Quotient.mk (torus3OneRaw R).2
    congr 1; funext e; exact e.elim

lemma eps2_add (p q : Z3Poly2) : eps2 (p + q) = eps2 p + eps2 q :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma evalC2_kkLL {R : Type} [CommRing R] (A : Matrix.GeneralLinearGroup (Fin 3) ℤ)
    (p q : ℕ) (n₁ n₂ : ℤ) (w : KKChain) (φ₁ : PBasis p → R) (φ₂ : PBasis q → R) :
    evalC2 φ₁ φ₂ (kkLL A p q n₁ n₂ w) =
      ∑ t₁ : KIdxDeg p, ∑ t₂ : KIdxDeg q,
        ((eps2 (w (t₁.1, t₂.1)) : ℤ) : R) * (φ₁ (Sum.inl t₁) * φ₂ (Sum.inl t₂)) := by
  have hsum : ∀ {ι : Type} (S : Finset ι)
      (f : ι → FreeMod2 (NormalGamma A) (PBasis p) (PBasis q)),
      evalC2 φ₁ φ₂ (∑ i ∈ S, f i) = ∑ i ∈ S, evalC2 φ₁ φ₂ (f i) := by
    intro ι S f; classical
    induction S using Finset.induction_on with
    | empty => exact evalC2_zero φ₁ φ₂
    | insert a S ha ih => rw [Finset.sum_insert ha, evalC2_add, ih, Finset.sum_insert ha]
  simp only [kkLL]
  rw [hsum]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  induction w (t₁.1, t₂.1) using Finsupp.induction_linear with
  | zero => simp [evalC2_zero, eps2]
  | add q₁ q₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      evalC2_add, h₁, h₂, eps2_add, Int.cast_add, add_mul]
  | single mm c =>
    cases mm with | mk m₁ m₂ =>
    rw [Finsupp.sum_single_index (by simp), evalC2_single]
    rw [eps2, Finsupp.sum_single_index rfl, mul_assoc]

lemma evalC2_kkRL {R : Type} [CommRing R] (A : Matrix.GeneralLinearGroup (Fin 3) ℤ)
    (p q : ℕ) (n₁ n₂ : ℤ) (w : KKChain) (φ₁ : PBasis (p + 1) → R) (φ₂ : PBasis q → R) :
    evalC2 φ₁ φ₂ (kkRL A p q n₁ n₂ w) =
      ∑ t₁ : KIdxDeg p, ∑ t₂ : KIdxDeg q,
        ((eps2 (w (t₁.1, t₂.1)) : ℤ) : R) * (φ₁ (Sum.inr t₁) * φ₂ (Sum.inl t₂)) := by
  have hsum : ∀ {ι : Type} (S : Finset ι)
      (f : ι → FreeMod2 (NormalGamma A) (PBasis (p + 1)) (PBasis q)),
      evalC2 φ₁ φ₂ (∑ i ∈ S, f i) = ∑ i ∈ S, evalC2 φ₁ φ₂ (f i) := by
    intro ι S f; classical
    induction S using Finset.induction_on with
    | empty => exact evalC2_zero φ₁ φ₂
    | insert a S ha ih => rw [Finset.sum_insert ha, evalC2_add, ih, Finset.sum_insert ha]
  simp only [kkRL]
  rw [hsum]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  induction w (t₁.1, t₂.1) using Finsupp.induction_linear with
  | zero => simp [evalC2_zero, eps2]
  | add q₁ q₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      evalC2_add, h₁, h₂, eps2_add, Int.cast_add, add_mul]
  | single mm c =>
    cases mm with | mk m₁ m₂ =>
    rw [Finsupp.sum_single_index (by simp), evalC2_single]
    rw [eps2, Finsupp.sum_single_index rfl, mul_assoc]

lemma evalC2_kkLR {R : Type} [CommRing R] (A : Matrix.GeneralLinearGroup (Fin 3) ℤ)
    (p q : ℕ) (n₁ n₂ : ℤ) (w : KKChain) (φ₁ : PBasis p → R) (φ₂ : PBasis (q + 1) → R) :
    evalC2 φ₁ φ₂ (kkLR A p q n₁ n₂ w) =
      ∑ t₁ : KIdxDeg p, ∑ t₂ : KIdxDeg q,
        ((eps2 (w (t₁.1, t₂.1)) : ℤ) : R) * (φ₁ (Sum.inl t₁) * φ₂ (Sum.inr t₂)) := by
  have hsum : ∀ {ι : Type} (S : Finset ι)
      (f : ι → FreeMod2 (NormalGamma A) (PBasis p) (PBasis (q + 1))),
      evalC2 φ₁ φ₂ (∑ i ∈ S, f i) = ∑ i ∈ S, evalC2 φ₁ φ₂ (f i) := by
    intro ι S f; classical
    induction S using Finset.induction_on with
    | empty => exact evalC2_zero φ₁ φ₂
    | insert a S ha ih => rw [Finset.sum_insert ha, evalC2_add, ih, Finset.sum_insert ha]
  simp only [kkLR]
  rw [hsum]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  induction w (t₁.1, t₂.1) using Finsupp.induction_linear with
  | zero => simp [evalC2_zero, eps2]
  | add q₁ q₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [Finsupp.single_add]),
      evalC2_add, h₁, h₂, eps2_add, Int.cast_add, add_mul]
  | single mm c =>
    cases mm with | mk m₁ m₂ =>
    rw [Finsupp.sum_single_index (by simp), evalC2_single]
    rw [eps2, Finsupp.sum_single_index rfl, mul_assoc]

lemma eps2_deltaK_kSingle_one (s t₁ t₂ : KIdx) :
    eps2 (deltaK (kSingle s z3One) (t₁, t₂)) = shuffleCoeff s t₁ t₂ := by
  rw [z3One, deltaK_kSingle_single]
  dsimp only
  split_ifs with h
  · simp [eps2, h]
  · simp [eps2]

lemma eps2_evalLiftLeft_deltaK_kSingle_one (A : Matrix (Fin 3) (Fin 3) ℤ) (s t₁ t₂ : KIdx) :
    eps2 (evalLiftLeft A (deltaK (kSingle s z3One)) (t₁, t₂)) =
      ∑ p₁ : KIdx, shuffleCoeff s p₁ t₂ * extMatEntry A t₁ p₁ := by
  simp only [evalLiftLeft, eps2]
  have hsum : ∀ (S : Finset KIdx) (f : KIdx → Z3Poly2),
      ((∑ p₁ ∈ S, f p₁).sum fun _ c => c) = ∑ p₁ ∈ S, (f p₁).sum fun _ c => c := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        ih, Finset.sum_insert ha]
  rw [hsum]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [z3One, deltaK_kSingle_single]
  dsimp only
  split_ifs with hsh
  · simp [hsh]
  · rw [Finsupp.sum_single_index (by simp)]
    simp only [z3Mono, mapAPoly_single, Matrix.mulVec_zero, one_mul]
    rw [← z3One, one_z3Mul]
    have hpoly : ∀ (q : Z3Poly) (m₂ : Fin 3 → ℤ) (a : ℤ),
        ((q.sum fun nm₁ c₁ => Finsupp.single (nm₁, m₂) (a * c₁)).sum fun _ c => c) =
          a * epsPoly q := by
      intro q m₂ a
      induction q using Finsupp.induction_linear with
      | zero => simp [epsPoly_zero]
      | add q₁ q₂ h₁ h₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp only [mul_add, Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          h₁, h₂, epsPoly_add, mul_add]
      | single nm₁ c₁ =>
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), epsPoly_single]
    rw [hpoly, eps_koszulLift]

lemma extDiff_eq_zero_sum {R : Type} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (k : ℕ) (α : KIdxDeg k → R)
    (hα : extDiff A R k α = 0) (c : KIdxDeg k) :
    ∑ r : KIdxDeg k, ((extMatEntry A.val r.1 c.1 : ℤ) : R) * α r = α c := by
  have hc := congrFun hα c
  simp only [extDiff, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.zero_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hc
  exact sub_eq_zero.mp hc

lemma pRes_cupRaw_eq_torus3CupRaw (A : Matrix.GeneralLinearGroup (Fin 3) ℤ)
    (R : Type) [CommRing R] (p q : ℕ) (u : Torus3Cochain R p) (v : Torus3Cochain R q)
    (hu : extDiff A R p u.1 = 0) :
    (PRes A).cupRaw R p q (Sum.elim u.1 u.2) (Sum.elim v.1 v.2) =
      Sum.elim (torus3CupRaw A R p q u v).1 (torus3CupRaw A R p q u v).2 := by
  funext b
  change evalC2 (Sum.elim u.1 u.2) (Sum.elim v.1 v.2) (pDeltaB A p q b) = _
  cases b with
  | inl s =>
    simp only [pDeltaB, evalC2_kkLL, Sum.elim_inl, torus3CupRaw, extWedge]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    rw [eps2_deltaK_kSingle_one]; ring
  | inr s =>
    simp only [pDeltaB, evalC2_add, evalC2_kkLL, Sum.elim_inl]
    have htorus_rhs : (torus3CupRaw A R p q u v).2 s =
        (∑ i : KIdx, ∑ j : KIdx,
          ((shuffleCoeff (tauToKIdx s) i j : ℤ) : R) *
            (tauEval R p u.2 i * degEval R q v.1 j +
              ((-1 : R) ^ p) * degEval R p u.1 i * tauEval R q v.2 j)) +
        ∑ i : KIdxDeg p, ∑ j : KIdxDeg q,
          ((cupCorrection A.val (tauToKIdx s) i.1 j.1 : ℤ) : R) * u.1 i * v.1 j := by
      dsimp only [torus3CupRaw]
      revert s
      generalize p + q = k
      intro s
      cases k with
      | zero => exact s.elim
      | succ m => rfl
    simp only [Sum.elim_inr]
    rw [htorus_rhs]
    have hterm3 : ∑ t₁ : KIdxDeg p, ∑ t₂ : KIdxDeg q,
        ((eps2 (koszulHom A.val (tauToKIdx s) (t₁.1, t₂.1)) : ℤ) : R) * (u.1 t₁ * v.1 t₂) =
        ∑ i : KIdxDeg p, ∑ j : KIdxDeg q,
          ((cupCorrection A.val (tauToKIdx s) i.1 j.1 : ℤ) : R) * u.1 i * v.1 j := by
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      change ((cupCorrection A.val (tauToKIdx s) t₁.1 t₂.1 : ℤ) : R) * (u.1 t₁ * v.1 t₂) = _
      ring
    have hterm1 : evalC2 (Sum.elim u.1 u.2) (Sum.elim v.1 v.2)
          (pDeltaRL A p q (deltaK (kSingle (tauToKIdx s) z3One))) =
        ∑ i : KIdx, ∑ j : KIdx,
          ((shuffleCoeff (tauToKIdx s) i j : ℤ) : R) *
            (tauEval R p u.2 i * degEval R q v.1 j) := by
      cases p with
      | zero => simp [pDeltaRL, evalC2_zero, tauEval]
      | succ p' =>
        let u2 : KIdxDeg p' → R := u.2
        have hu2 : ∀ t₁ : KIdxDeg p', Sum.elim u.1 u.2 (Sum.inr t₁) = u2 t₁ := fun _ => rfl
        have htu2 : ∀ t₁ : KIdxDeg p', tauEval R (p' + 1) u.2 t₁.1 = u2 t₁ := fun t₁ => by
          simp only [tauEval, dif_pos t₁.2]; rfl
        simp only [pDeltaRL, evalC2_kkRL, Sum.elim_inl]
        simp_rw [hu2]
        have hinner : ∀ t₁ : KIdxDeg p',
            ∑ t₂ : KIdxDeg q,
              ((eps2 (deltaK (kSingle (tauToKIdx s) z3One) (t₁.1, t₂.1)) : ℤ) : R) *
                (u2 t₁ * v.1 t₂) =
            ∑ j : KIdx,
              ((shuffleCoeff (tauToKIdx s) t₁.1 j : ℤ) : R) *
                (tauEval R (p' + 1) u.2 t₁.1 * degEval R q v.1 j) := by
          intro t₁
          rw [← sum_kIdxDeg_eq_sum_kIdx q
            (fun j => ((shuffleCoeff (tauToKIdx s) t₁.1 j : ℤ) : R) *
              (tauEval R (p' + 1) u.2 t₁.1 * degEval R q v.1 j))
            (fun j hj => by simp [degEval, hj])]
          refine Finset.sum_congr rfl fun t₂ _ => ?_
          rw [eps2_deltaK_kSingle_one, htu2]
          simp [degEval, t₂.2]
        simp_rw [hinner]
        exact sum_kIdxDeg_eq_sum_kIdx p'
          (fun i => ∑ j : KIdx, ((shuffleCoeff (tauToKIdx s) i j : ℤ) : R) *
            (tauEval R (p' + 1) u.2 i * degEval R q v.1 j))
          (fun i hi => Finset.sum_eq_zero fun j _ => by simp [tauEval, hi])
    have hterm2 : evalC2 (Sum.elim u.1 u.2) (Sum.elim v.1 v.2)
          (pDeltaLR A p q (evalLiftLeft A.val (deltaK (kSingle (tauToKIdx s) z3One)))) =
        ∑ i : KIdx, ∑ j : KIdx,
          ((shuffleCoeff (tauToKIdx s) i j : ℤ) : R) *
            (((-1 : R) ^ p) * degEval R p u.1 i * tauEval R q v.2 j) := by
      cases q with
      | zero => simp [pDeltaLR, evalC2_zero, tauEval]
      | succ q' =>
        let v2 : KIdxDeg q' → R := v.2
        have hv2 : ∀ t₂ : KIdxDeg q', Sum.elim v.1 v.2 (Sum.inr t₂) = v2 t₂ := fun _ => rfl
        have htv2 : ∀ t₂ : KIdxDeg q', tauEval R (q' + 1) v.2 t₂.1 = v2 t₂ := fun t₂ => by
          simp only [tauEval, dif_pos t₂.2]; rfl
        simp only [pDeltaLR, evalC2_smul_int, evalC2_kkLR, Sum.elim_inl]
        simp_rw [hv2]
        rw [Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.mul_sum]
        have hstep1 : (∑ t₁ : KIdxDeg p, (-1 : R) ^ p * ∑ t₂ : KIdxDeg q',
            ((eps2 (evalLiftLeft A.val (deltaK (kSingle (tauToKIdx s) z3One))
              (t₁.1, t₂.1)) : ℤ) : R) * (u.1 t₁ * v2 t₂)) =
            ∑ p₁ : KIdxDeg p, ∑ t₂ : KIdxDeg q',
              ((shuffleCoeff (tauToKIdx s) p₁.1 t₂.1 : ℤ) : R) *
                ((-1 : R) ^ p * u.1 p₁ * v2 t₂) := by
          simp_rw [eps2_evalLiftLeft_deltaK_kSingle_one, Int.cast_sum, Int.cast_mul,
            Finset.mul_sum]
          have hswap1 : ∀ t₁ : KIdxDeg p,
              (∑ t₂ : KIdxDeg q', (-1 : R) ^ p *
                ((∑ p₁ : KIdx, ((shuffleCoeff (tauToKIdx s) p₁ t₂.1 : ℤ) : R) *
                    ((extMatEntry A.val t₁.1 p₁ : ℤ) : R)) * (u.1 t₁ * v2 t₂))) =
              ∑ t₂ : KIdxDeg q', ∑ p₁ : KIdxDeg p,
                ((shuffleCoeff (tauToKIdx s) p₁.1 t₂.1 : ℤ) : R) *
                  ((-1 : R) ^ p * (((extMatEntry A.val t₁.1 p₁.1 : ℤ) : R) * u.1 t₁) *
                    v2 t₂) := by
            intro t₁
            refine Finset.sum_congr rfl fun t₂ _ => ?_
            rw [← sum_kIdxDeg_eq_sum_kIdx p
              (fun p₁ => ((shuffleCoeff (tauToKIdx s) p₁ t₂.1 : ℤ) : R) *
                ((extMatEntry A.val t₁.1 p₁ : ℤ) : R))
              (fun p₁ hp₁ => by
                have h0 : extMatEntry A.val t₁.1 p₁ = 0 := by
                  by_contra hne; exact hp₁ (by have := extMatEntry_deg A.val t₁.1 p₁ hne; omega)
                simp [h0])]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p₁ _ => by ring
          simp_rw [hswap1]
          rw [Finset.sum_comm]
          have hswap2 : (∑ t₂ : KIdxDeg q', ∑ t₁ : KIdxDeg p, ∑ p₁ : KIdxDeg p,
              ((shuffleCoeff (tauToKIdx s) p₁.1 t₂.1 : ℤ) : R) *
                ((-1 : R) ^ p * (((extMatEntry A.val t₁.1 p₁.1 : ℤ) : R) * u.1 t₁) * v2 t₂)) =
              ∑ t₂ : KIdxDeg q', ∑ p₁ : KIdxDeg p,
                ((shuffleCoeff (tauToKIdx s) p₁.1 t₂.1 : ℤ) : R) *
                  ((-1 : R) ^ p * u.1 p₁ * v2 t₂) := by
            refine Finset.sum_congr rfl fun t₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p₁ _ => ?_
            have hpull : (∑ t₁ : KIdxDeg p,
                ((shuffleCoeff (tauToKIdx s) p₁.1 t₂.1 : ℤ) : R) *
                  ((-1 : R) ^ p * (((extMatEntry A.val t₁.1 p₁.1 : ℤ) : R) * u.1 t₁) *
                    v2 t₂)) =
                ((shuffleCoeff (tauToKIdx s) p₁.1 t₂.1 : ℤ) : R) *
                  ((-1 : R) ^ p *
                    (∑ t₁ : KIdxDeg p, ((extMatEntry A.val t₁.1 p₁.1 : ℤ) : R) * u.1 t₁) *
                    v2 t₂) := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            rw [hpull, extDiff_eq_zero_sum A p u.1 hu p₁]
          rw [hswap2, Finset.sum_comm]
        rw [hstep1]
        have hinner : ∀ p₁ : KIdxDeg p,
            ∑ t₂ : KIdxDeg q',
              ((shuffleCoeff (tauToKIdx s) p₁.1 t₂.1 : ℤ) : R) *
                ((-1 : R) ^ p * u.1 p₁ * v2 t₂) =
            ∑ j : KIdx,
              ((shuffleCoeff (tauToKIdx s) p₁.1 j : ℤ) : R) *
                ((-1 : R) ^ p * degEval R p u.1 p₁.1 * tauEval R (q' + 1) v.2 j) := by
          intro p₁
          rw [← sum_kIdxDeg_eq_sum_kIdx q'
            (fun j => ((shuffleCoeff (tauToKIdx s) p₁.1 j : ℤ) : R) *
              ((-1 : R) ^ p * degEval R p u.1 p₁.1 * tauEval R (q' + 1) v.2 j))
            (fun j hj => by simp [tauEval, hj])]
          refine Finset.sum_congr rfl fun t₂ _ => by rw [htv2]; simp [degEval, p₁.2]
        simp_rw [hinner]
        exact sum_kIdxDeg_eq_sum_kIdx p
          (fun i => ∑ j : KIdx, ((shuffleCoeff (tauToKIdx s) i j : ℤ) : R) *
            ((-1 : R) ^ p * degEval R p u.1 i * tauEval R (q' + 1) v.2 j))
          (fun i hi => Finset.sum_eq_zero fun j _ => by simp [degEval, hi])
    rw [hterm3, hterm1, hterm2]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring

/-! ### Leibniz rule and well-definedness of `FreeRes.cupRaw` on cohomology -/

lemma freeRes_diff_cupRaw {G : Type} [Group G] (F : FreeRes G) (R : Type) [CommRing R]
    (p q : ℕ) (x : F.B p → R) (y : F.B q → R) (b : F.B (p + q + 1)) :
    F.diff R (p + q) (F.cupRaw R p q x y) b =
      F.cupRaw R (p + 1) q (F.diff R p x) y (F.castB (by omega) b) +
        (-1 : R) ^ p * F.cupRaw R p (q + 1) x (F.diff R q y) b := by
  change evalC (fun b' => evalC2 x y (F.deltaB p q b')) (F.dB (p + q) b) = _
  rw [← evalC2_liftG2, ← F.d_delta p q b, evalC2_add, evalC2_smul_int,
    evalC2_mapLeft2, evalC2_mapRight2]
  simp only [FreeRes.cupRaw, FreeRes.diff, LinearMap.coe_mk, AddHom.coe_mk,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

lemma freeRes_diff_cupRaw_zero {G : Type} [Group G] (F : FreeRes G) (R : Type) [CommRing R]
    (p q : ℕ) (x : F.B p → R) (y : F.B q → R)
    (hx : F.diff R p x = 0) (hy : F.diff R q y = 0) :
    F.diff R (p + q) (F.cupRaw R p q x y) = 0 := by
  funext b
  rw [freeRes_diff_cupRaw, hx, hy]
  simp only [FreeRes.cupRaw]
  have hz1 : evalC2 (0 : F.B (p + 1) → R) y (F.deltaB (p + 1) q (F.castB (by omega) b)) = 0 := by
    simp [evalC2]
  have hz2 : evalC2 x (0 : F.B (q + 1) → R) (F.deltaB p (q + 1) b) = 0 := by
    simp [evalC2]
  rw [hz1, hz2, mul_zero, add_zero]; rfl

lemma freeRes_cupRaw_sub {G : Type} [Group G] (F : FreeRes G) (R : Type) [CommRing R]
    (p q : ℕ) (x x' : F.B p → R) (y y' : F.B q → R) :
    F.cupRaw R p q x y - F.cupRaw R p q x' y' =
      F.cupRaw R p q (x - x') y + F.cupRaw R p q x' (y - y') := by
  funext b
  simp only [Pi.sub_apply, Pi.add_apply, FreeRes.cupRaw, evalC2]
  rw [← Finsupp.sum_add]
  have hsub : ((F.deltaB p q b).sum fun z c => (c : R) * x z.1.2 * y z.2.2) -
      ((F.deltaB p q b).sum fun z c => (c : R) * x' z.1.2 * y' z.2.2) =
      (F.deltaB p q b).sum fun z c =>
        (c : R) * x z.1.2 * y z.2.2 - (c : R) * x' z.1.2 * y' z.2.2 := by
    have h := Finsupp.sum_add (f := F.deltaB p q b)
      (h₁ := fun (z : (G × F.B p) × (G × F.B q)) (c : ℤ) =>
        (c : R) * x z.1.2 * y z.2.2 - (c : R) * x' z.1.2 * y' z.2.2)
      (h₂ := fun (z : (G × F.B p) × (G × F.B q)) (c : ℤ) =>
        (c : R) * x' z.1.2 * y' z.2.2)
    have heq : (F.deltaB p q b).sum (fun z c => (c : R) * x z.1.2 * y z.2.2) =
        (F.deltaB p q b).sum (fun z c =>
          (c : R) * x z.1.2 * y z.2.2 - (c : R) * x' z.1.2 * y' z.2.2) +
        (F.deltaB p q b).sum (fun z c => (c : R) * x' z.1.2 * y' z.2.2) := by
      rw [← h]; refine Finsupp.sum_congr fun z _ => by ring
    exact (eq_sub_of_add_eq heq.symm).symm
  rw [hsub]
  refine Finsupp.sum_congr fun z _ => by ring

lemma freeRes_cupRaw_mk_eq {G : Type} [Group G] (F : FreeRes G) (R : Type) [CommRing R]
    (p q : ℕ) (x x' : F.B p → R) (y y' : F.B q → R)
    (hx : F.diff R p x = 0) (hx' : F.diff R p x' = 0)
    (hy : F.diff R q y = 0) (hy' : F.diff R q y' = 0)
    (hxy : F.diff R (p + q) (F.cupRaw R p q x y) = 0)
    (hxy' : F.diff R (p + q) (F.cupRaw R p q x' y') = 0)
    (heqx : (Submodule.Quotient.mk ⟨x, hx⟩ : F.Cohom R p) = Submodule.Quotient.mk ⟨x', hx'⟩)
    (heqy : (Submodule.Quotient.mk ⟨y, hy⟩ : F.Cohom R q) = Submodule.Quotient.mk ⟨y', hy'⟩) :
    (Submodule.Quotient.mk ⟨F.cupRaw R p q x y, hxy⟩ : F.Cohom R (p + q)) =
      Submodule.Quotient.mk ⟨F.cupRaw R p q x' y', hxy'⟩ := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap] at heqx heqy ⊢
  change F.cupRaw R p q x y - F.cupRaw R p q x' y' ∈ F.coboundaries R (p + q)
  rw [freeRes_cupRaw_sub]
  refine Submodule.add_mem _ ?_ ?_
  · cases p with
    | zero =>
      simp only [FreeRes.coboundaries, Submodule.mem_bot] at heqx
      have hx0 : x - x' = 0 := heqx
      rw [hx0]
      have hz : F.cupRaw R 0 q 0 y = 0 := by funext b; simp [FreeRes.cupRaw, evalC2]
      rw [hz]; exact Submodule.zero_mem _
    | succ p' =>
      rcases heqx with ⟨z, hz⟩
      change F.diff R p' z = x - x' at hz
      rw [← hz]
      have hcob_cast : ∀ {n m : ℕ} (h : n = m) (u : F.B n → R),
          u ∈ F.coboundaries R n → (fun b => u (F.castB h.symm b)) ∈ F.coboundaries R m := by
        intro n m h u hu; subst h; exact hu
      have hmem : F.diff R (p' + q) (F.cupRaw R p' q z y) ∈ F.coboundaries R (p' + q + 1) :=
        ⟨F.cupRaw R p' q z y, rfl⟩
      have heq_fn : F.cupRaw R (p' + 1) q (F.diff R p' z) y =
          fun b => F.diff R (p' + q) (F.cupRaw R p' q z y) (F.castB (by omega) b) := by
        funext b
        rw [freeRes_diff_cupRaw, hy]
        have hzero : F.cupRaw R p' (q + 1) z 0 (F.castB (by omega) b) = 0 := by
          simp [FreeRes.cupRaw, evalC2]
        have hcast_id : F.castB (show p' + q + 1 = p' + 1 + q by omega)
            (F.castB (show p' + 1 + q = p' + q + 1 by omega) b) = b := by
          have : ∀ {a c : ℕ} (h1 : a = c) (h2 : c = a) (x : F.B c),
              F.castB h1 (F.castB h2 x) = x := by
            intro a c h1 h2 x; subst h1; rfl
          exact this _ _ b
        rw [hzero, mul_zero, add_zero, hcast_id]
      rw [heq_fn]
      exact hcob_cast (show p' + q + 1 = p' + 1 + q by omega) _ hmem
  · cases q with
    | zero =>
      simp only [FreeRes.coboundaries, Submodule.mem_bot] at heqy
      have hy0 : y - y' = 0 := heqy
      rw [hy0]
      have hz : F.cupRaw R p 0 x' 0 = 0 := by funext b; simp [FreeRes.cupRaw, evalC2]
      rw [hz]; exact Submodule.zero_mem _
    | succ q' =>
      rcases heqy with ⟨w, hw⟩
      change F.diff R q' w = y - y' at hw
      rw [← hw]
      refine ⟨((-1 : R) ^ p) • F.cupRaw R p q' x' w, ?_⟩
      rw [map_smul]
      funext b
      change F.B (p + q' + 1) at b
      simp only [Pi.smul_apply, smul_eq_mul]
      change (-1 : R) ^ p * F.diff R (p + q') (F.cupRaw R p q' x' w) b = _
      rw [freeRes_diff_cupRaw, hx']
      have hzero : F.cupRaw R (p + 1) q' 0 w (F.castB (by omega) b) = 0 := by
        simp [FreeRes.cupRaw, evalC2]
      have hsq : (-1 : R) ^ p * (-1 : R) ^ p = 1 := by rw [← mul_pow]; simp
      rw [hzero, zero_add, ← mul_assoc, hsq, one_mul]

end

end OMA.P_mo_257456

open OMA.S_mo_257456 OMA.P_mo_257456

theorem OMA.solution : type_of% @OMA.S_mo_257456.main := by
  intro A R _
  refine ⟨barDiff_barOne A R, extDiff_torus3OneRaw A R, barDiff_barCup_zero A R,
    fun p q u v hu hv => extDiff_extWedge_zero A R p q u.1 v.1 hu hv, ?_⟩
  let e : ∀ k : ℕ, GroupCohomology A R k ≃ₗ[R] Torus3Cohomology A R k := fun k =>
    (barToNormalCohom A R k).trans
      ((FreeRes.cohomEquiv (PRes A) (BarRes (NormalGamma A)) R k).trans
        (pCohomToTorus3 A R k))
  refine ⟨e, ?_, ?_⟩
  · intro h1 h1'
    have h1N : (BarRes (NormalGamma A)).diff R 0 ((BarRes (NormalGamma A)).oneRaw R) = 0 :=
      FreeRes.diff_oneRaw (BarRes (NormalGamma A)) R
    have h1P : (PRes A).diff R 0 ((PRes A).oneRaw R) = 0 :=
      FreeRes.diff_oneRaw (PRes A) R
    dsimp only [e, LinearEquiv.trans_apply]
    rw [barToNormalCohom_one A R h1 h1N,
      FreeRes.cohomEquiv_one (PRes A) (BarRes (NormalGamma A)) R h1N h1P,
      pCohomToTorus3_one A R h1P h1']
  · intro p q x y hx hy hxy u v hu hv huv hex hey
    let xN := barToNormalLin A R p x
    let yN := barToNormalLin A R q y
    have hxN : (BarRes (NormalGamma A)).diff R p xN = 0 := by
      rw [barToNormalLin_comm, hx, map_zero]
    have hyN : (BarRes (NormalGamma A)).diff R q yN = 0 := by
      rw [barToNormalLin_comm, hy, map_zero]
    have hxyN : (BarRes (NormalGamma A)).diff R (p + q)
        ((BarRes (NormalGamma A)).cupRaw R p q xN yN) = 0 :=
      freeRes_diff_cupRaw_zero (BarRes (NormalGamma A)) R p q xN yN hxN hyN
    let xP := FreeRes.pullLin R (FreeRes.cmpMap (PRes A) (BarRes (NormalGamma A))) p xN
    let yP := FreeRes.pullLin R (FreeRes.cmpMap (PRes A) (BarRes (NormalGamma A))) q yN
    have hxP : (PRes A).diff R p xP = 0 := by
      change (PRes A).diff R p (FreeRes.pullLin R _ p xN) = 0
      rw [FreeRes.pullLin_comm_diff (F₁ := PRes A) (F₂ := BarRes (NormalGamma A)) R
        (FreeRes.cmpMap (PRes A) (BarRes (NormalGamma A)))
        (FreeRes.cmpMap_comm (PRes A) (BarRes (NormalGamma A))) p xN, hxN, map_zero]
    have hyP : (PRes A).diff R q yP = 0 := by
      change (PRes A).diff R q (FreeRes.pullLin R _ q yN) = 0
      rw [FreeRes.pullLin_comm_diff (F₁ := PRes A) (F₂ := BarRes (NormalGamma A)) R
        (FreeRes.cmpMap (PRes A) (BarRes (NormalGamma A)))
        (FreeRes.cmpMap_comm (PRes A) (BarRes (NormalGamma A))) q yN, hyN, map_zero]
    have hxyP : (PRes A).diff R (p + q) ((PRes A).cupRaw R p q xP yP) = 0 :=
      freeRes_diff_cupRaw_zero (PRes A) R p q xP yP hxP hyP
    have huP : (PRes A).diff R p (Sum.elim u.1 u.2) = 0 :=
      (pRes_diff_eq_zero_iff A R p _).mpr hu
    have hvP : (PRes A).diff R q (Sum.elim v.1 v.2) = 0 :=
      (pRes_diff_eq_zero_iff A R q _).mpr hv
    have huvP : (PRes A).diff R (p + q)
        ((PRes A).cupRaw R p q (Sum.elim u.1 u.2) (Sum.elim v.1 v.2)) = 0 :=
      freeRes_diff_cupRaw_zero (PRes A) R p q _ _ huP hvP
    have hmkx : (Submodule.Quotient.mk ⟨xP, hxP⟩ : (PRes A).Cohom R p) =
        Submodule.Quotient.mk ⟨Sum.elim u.1 u.2, huP⟩ := by
      apply (pCohomToTorus3 A R p).injective
      rw [pCohomToTorus3_mk A R p u hu huP]
      exact hex
    have hmky : (Submodule.Quotient.mk ⟨yP, hyP⟩ : (PRes A).Cohom R q) =
        Submodule.Quotient.mk ⟨Sum.elim v.1 v.2, hvP⟩ := by
      apply (pCohomToTorus3 A R q).injective
      rw [pCohomToTorus3_mk A R q v hv hvP]
      exact hey
    dsimp only [e, LinearEquiv.trans_apply]
    rw [barToNormalCohom_cup A R p q x y hx hy hxy hxN hyN hxyN,
      FreeRes.cohomEquiv_cup (PRes A) (BarRes (NormalGamma A)) R p q xN yN hxN hyN hxyN hxyP,
      freeRes_cupRaw_mk_eq (PRes A) R p q xP (Sum.elim u.1 u.2) yP (Sum.elim v.1 v.2)
        hxP huP hyP hvP hxyP huvP hmkx hmky]
    have hcup_eq : (⟨(PRes A).cupRaw R p q (Sum.elim u.1 u.2) (Sum.elim v.1 v.2), huvP⟩ :
        LinearMap.ker ((PRes A).diff R (p + q))) =
        ⟨Sum.elim (torus3CupRaw A R p q u v).1 (torus3CupRaw A R p q u v).2,
          (pRes_diff_eq_zero_iff A R (p + q) _).mpr huv⟩ := by
      apply Subtype.ext
      exact pRes_cupRaw_eq_torus3CupRaw A R p q u v hu
    rw [hcup_eq]
    exact pCohomToTorus3_mk A R (p + q) (torus3CupRaw A R p q u v) huv _
