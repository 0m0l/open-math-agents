import OMAStatements.S_mo_222859

namespace OMA.S_mo_222859.LiftQ
open Finset
variable {R : Type} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  {n : ℕ} {q : ℝ} {A B : Fin n → R}

structure Rows (q : ℝ) (A B : Fin n → R) : Prop where
  aa : ∀ i j, i < j → A i * A j = q • (A j * A i)
  bb : ∀ i j, i < j → B i * B j = q • (B j * B i)
  ab : ∀ i j, i < j → A i * B j - B j * A i = (q - q⁻¹) • (A j * B i)
  ba : ∀ i j, i < j → B i * A j = A j * B i
  ua : ∑ k, A k * star (A k) = 1
  ub : ∑ k, B k * star (B k) = 1
  uab : ∑ k, A k * star (B k) = 0
  uba : ∑ k, B k * star (A k) = 0
  ma : ∀ i j, q • (star (A j) * A i) = rhs q A A i j
  mab : ∀ i j, star (A j) * B i = rhs q B A i j
  mba : ∀ i j, star (B j) * A i = rhs q A B i j
  mb : ∀ i j, star (B j) * B i = q • rhs q B B i j -
    (q^2 - 1) • (if i = j then (1 : R) else 0)

omit [StarModule ℝ R] in
lemma rows {m : ℕ} {t : Fin (m+2) → Fin (m+2) → R}
    (h : QuantumMatrix q t) (hq : q ≠ 0) : Rows q (t 0) (t (Fin.last (m+1))) := by
  let l : Fin (m+2) := Fin.last (m+1)
  have hl : 0 < l := by change 0 < m+1; omega
  refine ⟨h.row 0, h.row l, h.cross 0 l hl, h.commute 0 l hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.unitRow 0 0
  · simpa using h.unitRow l l
  · simpa [hl.ne] using h.unitRow 0 l
  · simpa [hl.ne'] using h.unitRow l 0
  · intro i j
    have emp : Iio (0 : Fin (m+2)) = ∅ := by ext x; simp
    simpa [emp] using h.mixed 0 0 i j
  · intro i j
    simpa [hl.ne] using h.mixed 0 l i j
  · intro i j
    simpa [hl.ne'] using h.mixed l 0 i j
  · intro i j
    have er : Iio l = univ.erase l := by
      ext x
      simp only [mem_Iio, mem_erase, mem_univ, and_true]
      exact lt_iff_le_and_ne.trans (and_iff_right (Fin.le_last x))
    have u := h.unitCol j i
    rw [← sum_erase_add _ _ (mem_univ l)] at u
    simp only [@eq_comm _ j i] at u
    have v := h.mixed l l i j
    simp only [ite_true, er] at v
    change star (t l j) * t l i = q • rhs q (t l) (t l) i j - _
    rw [← v, ← u, smul_add, smul_smul, smul_smul,
      show q * (q - q⁻¹) = q^2 - 1 by rw [mul_sub, mul_inv_cancel₀ hq, sq]]
    module

omit [StarModule ℝ R] in
lemma zz (h : Rows q A B) (hq : q ≠ 0) (a : ℝ) (i j : Fin n) (hij : i < j) :
    X A B (q * a) i * X A B a j = q • (X A B (q * a) j * X A B a i) := by
  have coeff : q * a * (q - q⁻¹) = q * (q * a) - a := by
    rw [mul_sub, mul_comm q a, mul_assoc a q q⁻¹, mul_inv_cancel₀ hq]
    ring
  simp only [X, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    h.aa i j hij, h.bb i j hij, h.ba i j hij, sub_eq_iff_eq_add.mp (h.ab i j hij),
    smul_add, smul_smul, coeff]
  module

lemma ww (h : Rows q A B) (hq : q ≠ 0) (a : ℝ) (i j : Fin n) (hij : i < j) :
    q • (star (X A B a i) * star (X A B (q * a) j)) =
      star (X A B a j) * star (X A B (q * a) i) := by
  simpa only [star_mul, star_smul, star_trivial] using
    (congrArg star (zz h hq a i j hij)).symm

lemma radius (h : Rows q A B) (b : ℝ) :
    ∑ i, X A B b i * star (X A B b i) = 1 + b^2 • (1 : R) := by
  simp only [X, star_add, star_smul, star_trivial, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, sum_add_distrib, ← Finset.smul_sum,
    h.ua, h.ub, h.uab, h.uba, smul_zero, add_zero, zero_add, smul_smul, sq]
  exact add_comm _ _

set_option maxHeartbeats 1200000 in
lemma expandRhs (q b : ℝ) (A B : Fin n → R) (i j : Fin n) :
    rhs q (X A B b) (X A B b) i j =
    b^2 • rhs q A A i j + b • rhs q A B i j + b • rhs q B A i j + rhs q B B i j := by
  by_cases e : i = j <;>
    simp only [rhs, e, ite_true, ite_false, X, star_add, star_smul, star_trivial,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sum_add_distrib, ← Finset.smul_sum] <;>
    module

set_option maxHeartbeats 1200000 in
lemma mixedX (h : Rows q A B) (b : ℝ) (i j : Fin n) :
    star (X A B (q*b) j) * X A B (q*b) i =
    q • rhs q (X A B b) (X A B b) i j - (q^2 - 1) • (if i = j then (1 : R) else 0) := by
  rw [expandRhs, ← h.ma, ← h.mba, ← h.mab]
  simp only [X, star_add, star_smul, star_trivial, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, h.mb]
  module

omit [StarRing R] [Algebra ℝ R] [StarModule ℝ R] in
lemma splitSum (f : Fin n → R) (j : Fin n) :
    (∑ i ∈ Iio j, f i) + f j + (∑ i ∈ Ioi j, f i) = ∑ i, f i := by
  have part : Iio j ∪ Ioi j = univ.erase j := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_erase, mem_univ, and_true, ne_iff_lt_or_gt]
  have dis : Disjoint (Iio j) (Ioi j) := by
    simp only [disjoint_left, mem_Iio, mem_Ioi]
    exact fun _ h => not_lt_of_ge h.le
  rw [add_right_comm, ← sum_union dis, part, sum_erase_add _ _ (mem_univ _)]

set_option maxHeartbeats 1200000 in
lemma diagonal (h : Rows q A B) (hq : q ≠ 0) (b : ℝ) (j : Fin n) :
    star (X A B (q*b) j) * X A B (q*b) j =
      X A B b j * star (X A B b j) +
      (1 - q^2) • (∑ i ∈ Iio j, X A B b i * star (X A B b i)) -
      ((1 - q^2) * (q⁻¹)^2) • ((q*b)^2 • (1 : R)) := by
  have total := (splitSum (fun i => X A B b i * star (X A B b i)) j).trans (radius h b)
  rw [mixedX h, rhs, if_pos rfl, if_pos rfl, if_pos rfl, smul_add,
    smul_smul, smul_smul, smul_smul,
    show q * (q - q⁻¹) = q^2 - 1 by rw [mul_sub, mul_inv_cancel₀ hq, sq],
    show (1 - q^2) * (q⁻¹)^2 * (q*b)^2 = (1 - q^2)*b^2 by field_simp]
  linear_combination (norm := module) (q^2 - 1) • total

lemma liftOfRec (h : Rows q A B) (hq : q ≠ 0) (a : ℤ → ℝ)
    (recA : ∀ k, a k = q * a (k+1)) : Lift q A B a := by
  have prev (k : ℤ) : a (k-1) = q * a k := by simpa using recA (k-1)
  refine ⟨fun _ _ => rfl, fun _ => star_one _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp
  · intro k i j hij
    rw [prev]
    exact zz h hq _ i j hij
  · intro k i j hij
    rw [recA (k+1)]
    exact ww h hq _ i j hij
  · intro k i j hij
    rw [sub_add_cancel, recA k]
    simpa [rhs, hij] using mixedX h (a (k+1)) i j
  · intro k j
    rw [sub_add_cancel, recA k]
    exact diagonal h hq _ j
  · intro k
    rw [radius h, recA k, smul_smul, ← mul_pow, inv_mul_cancel_left₀ hq]

end OMA.S_mo_222859.LiftQ
open OMA.S_mo_222859 OMA.S_mo_222859.LiftQ

theorem OMA.solution : type_of% @OMA.S_mo_222859.main := by
  intro m q hq _ H _ _ _ t ht
  have h := rows ht hq.ne'
  refine ⟨liftOfRec h hq.ne' _ (by simp), fun r => liftOfRec h hq.ne' _ ?_⟩
  intro k
  have e := zpow_add₀ hq.ne' (1 : ℤ) (-(k+1))
  rw [zpow_one, show (1 : ℤ) + -(k+1) = -k by omega] at e
  rw [mul_left_comm q r, ← e]
