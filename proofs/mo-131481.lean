import OMAStatements.S_mo_131481
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/- Solve (A+B)x=y given Cholesky decompositions of A and B, MO 131481.
   Apache-2.0. Based on @alireza-karimi #173187 and @science-prince #269948
   in lefttosolve2/open-math-agents. Modified by @science-prince.
   Keep hybrid Strassen and symmetric Schur inversion. For the final product
   only the first column is needed. Recurse on four block products and fan
   the two sums out for free. This lowers the uniform constant from 15 to 11. -/

open Matrix
open scoped Matrix

namespace OMA.S_mo_131481

private abbrev Idx : ℕ → Type
  | 0 => Unit
  | k + 1 => Idx k ⊕ Idx k

private instance finC (k : ℕ) : Fintype (Idx k) :=
  match k with
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 =>
    letI := finC k
    inferInstanceAs (Fintype (Idx k ⊕ Idx k))

private instance eqC (k : ℕ) : DecidableEq (Idx k) :=
  match k with
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    letI := eqC k
    inferInstanceAs (DecidableEq (Idx k ⊕ Idx k))

private def first : (k : ℕ) → Idx k
  | 0 => ()
  | k + 1 => Sum.inl (first k)

private theorem size_eq (k : ℕ) : Fintype.card (Idx k) = 2 ^ k := by
  induction k with
  | zero => exact Fintype.card_unit
  | succ k ih =>
    change Fintype.card (Idx k ⊕ Idx k) = 2 ^ (k + 1)
    rw [Fintype.card_sum, ih, pow_succ]
    omega

private theorem card_sq (k : ℕ) : Fintype.card (Idx k) ^ 2 = 4 ^ k := by
  rw [size_eq, ← pow_mul, mul_comm k, pow_mul]
  rfl

private abbrev Sq (k : ℕ) := Matrix (Idx k) (Idx k) ℝ

private theorem Circuit.append {X Y Z : Type} {f : X → Y} {g : X × Y → Z} {c d : ℕ}
    (hf : Circuit f c) (hg : Circuit g d) :
    Circuit (fun x => g (x, f x)) (c + d) := by
  simpa only [zero_add] using Circuit.comp (pair Circuit.id hf) hg

private theorem Circuit.count_eq {X Y : Type} {f : X → Y} {c d : ℕ}
    (h : Circuit f c) (hc : c = d) : Circuit f d :=
  hc ▸ h

open Circuit

private def mc : ℕ → ℕ
  | 0 => 1
  | k + 1 => if k < 3 then 8 * mc k + 4 * 4 ^ k
             else 7 * mc k + 18 * 4 ^ k

-- Three classical levels, then Strassen. The quadratic correction provides
-- slack to pay for the last matrix-vector product at every dimension.
private theorem mul_bound (k : ℕ) : 49 * (mc k + 4 ^ k) ≤ 192 * 7 ^ k ∧
    (3 ≤ k → 49 * (mc k + 6 * 4 ^ k) = 192 * 7 ^ k) := by
  match k with
  | 0 | 1 | 2 => decide
  | n+3 =>
    have h : 49 * (mc (n+3) + 6 * 4 ^ (n+3)) = 192 * 7 ^ (n+3) := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [show n+1+3 = n+3+1 by rfl, mc, if_neg (by omega), pow_succ 4 (n+3), pow_succ 7 (n+3)]
        omega
    exact ⟨by omega, fun _ => h⟩

set_option maxHeartbeats 800000 in
private theorem mulCircuit (k : ℕ) :
    Circuit (fun p : Sq k × Sq k => p.1 * p.2) (mc k) := by
  induction k with
  | zero => exact scalarMul
  | succ k ih =>
    let Input := Sq (k + 1) × Sq (k + 1)
    have mult {f g : Input → Sq k} {c d : ℕ} (hf : Circuit f c) (hg : Circuit g d) :
        Circuit (fun x => f x * g x) (c + d + mc k) :=
      comp (pair hf hg) ih
    have ha := fst (Circuit.id (X := Input))
    have hb := snd (Circuit.id (X := Input))
    have a₁₁ := block₁₁ ha
    have a₁₂ := block₁₂ ha
    have a₂₁ := block₂₁ ha
    have a₂₂ := block₂₂ ha
    have b₁₁ := block₁₁ hb
    have b₁₂ := block₁₂ hb
    have b₂₁ := block₂₁ hb
    have b₂₂ := block₂₂ hb
    by_cases h : k < 3
    · have prod := blocks
        (add (mult a₁₁ b₁₁) (mult a₁₂ b₂₁))
        (add (mult a₁₁ b₁₂) (mult a₁₂ b₂₂))
        (add (mult a₂₁ b₁₁) (mult a₂₂ b₂₁))
        (add (mult a₂₁ b₁₂) (mult a₂₂ b₂₂))
      rw [mc, if_pos h]
      convert prod using 1
      · funext p
        conv_lhs =>
          rw [← fromBlocks_toBlocks p.1, ← fromBlocks_toBlocks p.2, fromBlocks_multiply]
      · simp only [card_sq, zero_add, add_zero]
        ring
    have products :=
      pair (mult (add a₁₁ a₂₂) (add b₁₁ b₂₂))
        (pair (mult (add a₂₁ a₂₂) b₁₁)
        (pair (mult a₁₁ (sub b₁₂ b₂₂))
        (pair (mult a₂₂ (sub b₂₁ b₁₁))
        (pair (mult (add a₁₁ a₁₂) b₂₂)
        (pair (mult (sub a₂₁ a₁₁) (add b₁₁ b₁₂))
          (mult (sub a₁₂ a₂₂) (add b₂₁ b₂₂)))))))
    have wires := Circuit.id (X := Sq k × Sq k × Sq k × Sq k × Sq k × Sq k × Sq k)
    have p₁ := fst wires
    have p₂ := fst (snd wires)
    have p₃ := fst (snd (snd wires))
    have p₄ := fst (snd (snd (snd wires)))
    have p₅ := fst (snd (snd (snd (snd wires))))
    have p₆ := fst (snd (snd (snd (snd (snd wires)))))
    have p₇ := snd (snd (snd (snd (snd (snd wires)))))
    have assemble := blocks (add (sub (add p₁ p₄) p₅) p₇)
      (add p₃ p₅) (add p₂ p₄)
      (add (add (sub p₁ p₂) p₃) p₆)
    convert comp products assemble using 1
    · funext p
      conv_lhs => rw [← fromBlocks_toBlocks p.1, ← fromBlocks_toBlocks p.2, fromBlocks_multiply]
      rw [fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring
    · simp only [mc, if_neg h, card_sq, zero_add, add_zero]
      ring


private theorem Circuit.mm {X : Type} {k : ℕ} {f g : X → Sq k} {c d : ℕ}
    (hf : Circuit f c) (hg : Circuit g d) :
    Circuit (fun x => f x * g x) (c + d + mc k) :=
  comp (pair hf hg) (mulCircuit k)

private noncomputable def stepInv (k : ℕ) (inv : Sq k → Sq k)
    (P : Sq (k + 1)) : Sq (k + 1) :=
  let E := inv P.toBlocks₁₁
  let U := E * P.toBlocks₁₂
  let W := inv (P.toBlocks₂₂ - P.toBlocks₂₁ * U)
  let Q := U * W
  fromBlocks (E + Q * Uᵀ) (-Q) (-Qᵀ) W

private noncomputable def invert : (k : ℕ) → Sq k → Sq k
  | 0 => fun P => Matrix.of fun _ _ => (P () ())⁻¹
  | k + 1 => stepInv k (invert k)

private def ic : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * ic k + 4 * mc k + 4 * 4 ^ k

private theorem ic_bound (k : ℕ) : 245 * ic k ≤ 768 * 7 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have := (mul_bound k).1
    simp only [ic, pow_succ]
    omega

set_option maxHeartbeats 800000 in
private theorem invCircuit (k : ℕ) : Circuit (invert k) (ic k) := by
  induction k with
  | zero => exact scalarInv
  | succ k ih =>
    let Initial := Sq (k + 1)
    let WithE := Initial × Sq k
    let WithU := WithE × Sq k
    let WithW := WithU × Sq k
    let WithQ := WithW × Sq k
    have computeE := comp (block₁₁ (Circuit.id (X := Initial))) ih
    have inputE := Circuit.id (X := WithE)
    have computeU := mm (snd inputE) (block₁₂ (fst inputE))
    have inputU := Circuit.id (X := WithU)
    have original := fst (fst inputU)
    have schur := sub (block₂₂ original)
      (mm (block₂₁ original) (snd inputU))
    have computeW := comp schur ih
    have inputW := Circuit.id (X := WithW)
    have computeQ := mm (snd (fst inputW))
      (snd inputW)
    have inputQ := Circuit.id (X := WithQ)
    have e := snd (fst (fst (fst inputQ)))
    have v := transpose (snd (fst (fst inputQ)))
    have w := snd (fst inputQ)
    have q := snd inputQ
    have assemble := blocks (add e (mm q v))
      (neg q) (neg (transpose q)) w
    refine count_eq (append computeE
      (append computeU (append computeW (append computeQ assemble)))) ?_
    simp only [ic, card_sq, zero_add, add_zero]
    ring

-- Use the same Schur criterion for positive definiteness in both directions.
private theorem schur {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    {A : Matrix i i ℝ} (h : A.PosDef) (B : Matrix i j ℝ) (D : Matrix j j ℝ) :
    (fromBlocks A B Bᴴ D).PosDef ↔ (D - Bᴴ * A⁻¹ * B).PosDef := by
  let := h.isUnit.invertible
  have crit {α : Type} [Fintype α] [DecidableEq α] (X : Matrix α α ℝ) :
      X.PosDef ↔ X.PosSemidef ∧ IsUnit X :=
    ⟨fun p => ⟨p.posSemidef, p.isUnit⟩, fun p => p.1.posDef_iff_isUnit.mpr p.2⟩
  rw [crit, crit, PosDef.fromBlocks₁₁ _ _ h, isUnit_fromBlocks_iff_of_invertible₁₁,
    invOf_eq_nonsing_inv]

private theorem stepInv_correct (k : ℕ) {inv : Sq k → Sq k}
    (ih : ∀ P, P.PosDef → inv P = P⁻¹)
    (P : Sq (k + 1)) (h : P.PosDef) : stepInv k inv P = P⁻¹ := by
  let A := P.toBlocks₁₁
  let B := P.toBlocks₁₂
  let C := P.toBlocks₂₁
  let D := P.toBlocks₂₂
  have hP : fromBlocks A B C D = P := fromBlocks_toBlocks P
  have hA : A.PosDef := h.submatrix Sum.inl_injective
  have hC : C = Bᴴ := by
    ext i j
    exact congrFun (congrFun h.isHermitian.eq (Sum.inr i)) (Sum.inl j) |>.symm
  have hS : (D - C * A⁻¹ * B).PosDef := by
    rw [hC]
    apply (schur hA B D).mp
    rwa [← hC, hP]
  let := hA.isUnit.invertible
  let : Invertible (D - C * ⅟A * B) := by
    rw [invOf_eq_nonsing_inv]
    exact hS.isUnit.invertible
  let : Invertible (fromBlocks A B C D) := by
    rw [hP]
    exact h.isUnit.invertible
  have hinv := invOf_fromBlocks₁₁_eq A B C D
  simp only [invOf_eq_nonsing_inv] at hinv
  rw [hP] at hinv
  unfold stepInv
  dsimp only
  rw [ih A hA, ← mul_assoc C, ih _ hS, hinv]
  simp only [← conjTranspose_eq_transpose_of_trivial, conjTranspose_mul,
    hA.inv.isHermitian.eq, hS.inv.isHermitian.eq, show P.toBlocks₁₂ᴴ = C from hC.symm]
  simp only [mul_assoc, B]

private theorem invert_correct (k : ℕ) (P : Sq k) (h : P.PosDef) :
    invert k P = P⁻¹ := by
  induction k with
  | zero =>
    have hmul : P * invert 0 P = 1 := by
      change (P * Matrix.of (fun (_ _ : Unit) => (P () ())⁻¹) : Matrix Unit Unit ℝ) = 1
      ext i j
      cases i
      cases j
      simp [mul_apply, ne_of_gt (h.diag_pos (i := ()))]
    exact (inv_eq_right_inv hmul).symm
  | succ k ih => exact stepInv_correct k ih P h

private theorem pad_gram {i t j : Type} [Fintype i] [Fintype t] [Fintype j]
    [DecidableEq t] (e : i ⊕ t ≃ j) (L M : Matrix i i ℝ) :
    (padMatrix e 1 L)ᵀ * padMatrix e 1 L + (padMatrix e 0 M)ᵀ * padMatrix e 0 M =
      padMatrix e 1 (Lᵀ * L + Mᵀ * M) := by
  simp only [padMatrix, diagonal_one, diagonal_zero,
    transpose_submatrix, submatrix_mul_equiv,
    fromBlocks_transpose, transpose_zero, transpose_one,
    fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
    add_zero, zero_add]
  change ((fromBlocks (Lᵀ * L) 0 0 (1 : Matrix t t ℝ) +
    fromBlocks (Mᵀ * M) 0 0 0).submatrix e.symm e.symm) = _
  rw [fromBlocks_add, add_zero, add_zero, add_zero]

-- All columns carry the product of the left matrix with the first column
-- of the right matrix. Sharing the two output blocks costs no operations.
private def vc : ℕ → ℕ
  | 0 => 1
  | k+1 => 4 * vc k + 2 * 4 ^ k

private theorem column (k : ℕ) : Circuit (fun p : Sq k × Sq k =>
    (Matrix.of fun i (_ : Idx k) => (p.1 * p.2) i (first k))) (vc k) := by
  induction k with
  | zero => exact scalarMul
  | succ k ih =>
    let X := Sq (k+1) × Sq (k+1)
    have mul {a b : X → Sq k} (ha : Circuit a 0) (hb : Circuit b 0) := comp (pair ha hb) ih
    have a := fst (Circuit.id (X := X))
    have b := snd (Circuit.id (X := X))
    have top := add (mul (block₁₁ a) (block₁₁ b)) (mul (block₁₂ a) (block₂₁ b))
    have bot := add (mul (block₂₁ a) (block₁₁ b)) (mul (block₂₂ a) (block₂₁ b))
    have w := Circuit.id (X := Sq k × Sq k)
    convert comp (pair top bot) (blocks (fst w) (fst w) (snd w) (snd w)) using 1
    · funext p
      conv_lhs => rw [← fromBlocks_toBlocks p.1, ← fromBlocks_toBlocks p.2, fromBlocks_multiply]
      ext i j
      cases i <;> cases j <;> rfl
    · simp only [vc, card_sq, zero_add, add_zero]
      ring

-- At k = 6 the cost of this specific circuit exceeds 10 * 7^6.
-- The integer bound 11 is thus sharp for these recurrences.
private theorem cost_witness : 10 * 7 ^ 6 < 2 * mc 6 + 4 ^ 6 + ic 6 + vc 6 := by decide

private theorem total (k : ℕ) :
    2 * mc k + 4 ^ k + ic k + vc k ≤ 11 * 7 ^ k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | n+6 =>
    -- 2·192/49 + 768/245 = 384/35. The spare 1/35 of 7^k
    -- together with 11·4^k covers the cost of producing the column.
    have h : 35 * vc (n+6) ≤ 7 ^ (n+6) + 385 * 4 ^ (n+6) ∧
        70 * 4 ^ (n+6) ≤ 3 * 7 ^ (n+6) := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [show n+1+6 = n+6+1 by rfl, vc, pow_succ 4 (n+6), pow_succ 7 (n+6)]
        omega
    have := (mul_bound (n+6)).2 (by omega)
    have := ic_bound (n+6)
    omega

end OMA.S_mo_131481

open OMA.S_mo_131481 OMA.S_mo_131481.Circuit in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_131481.main := by
  refine ⟨11, fun n => ?_⟩
  let k := Nat.clog 2 n
  have hn : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  let e : Fin n ⊕ Fin (2 ^ k - n) ≃ Idx k :=
    finSumFinEquiv.trans ((finCongr (by omega)).trans
      (Fintype.equivFinOfCardEq (size_eq k)).symm)
  let X := Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)
  have w := Circuit.id (X := X)
  have l := padMat e true (fst w)
  have m := padMat e false (fst (snd w))
  have g := add (mm (transpose l) l) (mm (transpose m) m)
  have p := pair (comp g (invCircuit k)) (repeatCol (padVec e (snd (snd w))))
  have c := unpadVec e (takeCol (first k) (comp p (column k)))
  refine ⟨_, ⟨_, ?_, c⟩, ?_⟩
  · simp only [card_sq, zero_add, add_zero]
    change _ ≤ 11 * 7 ^ k
    have := total k
    omega
  rintro _ _ L M y _ _ rfl rfl h
  let G := Lᵀ * L + Mᵀ * M
  let P := padMatrix e 1 G
  have hP : P.PosDef := by
    simp only [P, padMatrix, diagonal_one]
    apply PosDef.submatrix _ e.symm.injective
    simpa using (schur h 0 (1 : Matrix (Fin (2 ^ k - n)) _ ℝ)).mpr (by simp [PosDef.one])
  change G *ᵥ (fun a => (invert k ((padMatrix e 1 L)ᵀ * padMatrix e 1 L +
    (padMatrix e 0 M)ᵀ * padMatrix e 0 M) *ᵥ padVector e y) (e (.inl a))) = y
  rw [pad_gram, invert_correct k P hP]
  have hs : P *ᵥ (P⁻¹ *ᵥ padVector e y) = padVector e y := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP.isUnit), one_mulVec]
  funext a
  have ha := congrFun hs (e (Sum.inl a))
  conv_lhs at ha => unfold P padMatrix
  rw [submatrix_mulVec_equiv, fromBlocks_mulVec] at ha
  simpa [Function.comp_def, padVector, P, padMatrix] using ha
