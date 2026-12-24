import OMAStatements.S_oeis_a351984
import Mathlib

-- Reduction oeis-a351984.R1 (Stefano Spezia's factorial question for symmetric binary matrices,
-- OEIS A351984).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps:
-- * `score_eq`: the score of a matrix is `S / D²`, where `D` is the determinant and `S` the sum of
--   the squared entries of the adjugate of the same matrix over `ℤ`;
-- * `maximizer_iff`: if every admissible matrix has `S ≤ c D²` and one attains it, the maximizers are
--   exactly the admissible matrices with `S = c D²`; `card_of_param` turns this into a count over
--   the upper triangles of symmetric matrices;
-- * `card1`, `card2`, `card3`, `card4`: the target for `n = 1, 2, 3, 4` (largest scores 1, 3, 7, 16,
--   attained by 1, 2, 6, 24 matrices), by writing a symmetric matrix through its upper triangle and
--   checking all `2, 8, 64, 1024` cases with `decide`.
-- What is left: H1 (the finite cases `5 ≤ n ≤ 9`; exact enumerations outside this file report
-- `n!` maximizers for each) and H2 (every `n ≥ 10`, the open core of the question).

namespace OMA.R_oeis_a351984_R1

open OMA.S_oeis_a351984

/-- The cases `5 ≤ n ≤ 9`, a finite check (exact enumerations, outside this file, report the
counts `120, 720, 5040, 40320, 362880`). -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 9 → Nat.card {A : BinaryMatrix n // Maximizer A} = Nat.factorial n

/-- The cases `n ≥ 10`, the open core of the question. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → Nat.card {A : BinaryMatrix n // Maximizer A} = Nat.factorial n

theorem realMatrix_eq {n : ℕ} (A : BinaryMatrix n) :
    realMatrix A = (Int.castRingHom ℝ).mapMatrix (A.map Bool.toInt) := by
  ext i j
  simp only [realMatrix, RingHom.mapMatrix_apply, Matrix.map_apply]
  cases A i j <;> simp

theorem det_eq {n : ℕ} (A : BinaryMatrix n) :
    (realMatrix A).det = (((A.map Bool.toInt).det : ℤ) : ℝ) := by
  rw [realMatrix_eq, ← RingHom.map_det]; rfl

/-- The score is `S / D²`, with `D` the determinant and `S` the sum of the squared entries of the
adjugate, both over `ℤ`. -/
theorem score_eq {n : ℕ} (A : BinaryMatrix n) :
    score A = ((∑ i, ∑ j, ((A.map Bool.toInt).adjugate i j) ^ 2 : ℤ) : ℝ) /
      (((A.map Bool.toInt).det : ℤ) : ℝ) ^ 2 := by
  unfold score
  rw [Matrix.inv_def, det_eq, realMatrix_eq, ← RingHom.map_adjugate, Ring.inverse_eq_inv']
  simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, eq_intCast]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem admissible_iff {n : ℕ} (A : BinaryMatrix n) :
    Admissible A ↔ (∀ i j, A i j = A j i) ∧ (A.map Bool.toInt).det ≠ 0 := by
  simp [Admissible, det_eq]

/-- If every admissible matrix has `S ≤ c D²` and one attains it, the maximizers are exactly the
admissible matrices with `S = c D²`. -/
theorem maximizer_iff {n : ℕ} (c : ℤ)
    (hb : ∀ B : BinaryMatrix n, Admissible B →
      ∑ i, ∑ j, ((B.map Bool.toInt).adjugate i j) ^ 2 ≤ c * (B.map Bool.toInt).det ^ 2)
    (hw : ∃ W : BinaryMatrix n, Admissible W ∧
      ∑ i, ∑ j, ((W.map Bool.toInt).adjugate i j) ^ 2 = c * (W.map Bool.toInt).det ^ 2)
    (A : BinaryMatrix n) :
    Maximizer A ↔ Admissible A ∧
      ∑ i, ∑ j, ((A.map Bool.toInt).adjugate i j) ^ 2 = c * (A.map Bool.toInt).det ^ 2 := by
  have hpos : ∀ B : BinaryMatrix n, Admissible B →
      (0 : ℝ) < (((B.map Bool.toInt).det : ℤ) : ℝ) ^ 2 := by
    intro B hB
    have := ((admissible_iff B).1 hB).2
    positivity
  have hle : ∀ B : BinaryMatrix n, Admissible B → score B ≤ c := by
    intro B hB
    rw [score_eq, div_le_iff₀ (hpos B hB)]
    exact_mod_cast hb B hB
  have heq : ∀ B : BinaryMatrix n, Admissible B → (score B = c ↔
      ∑ i, ∑ j, ((B.map Bool.toInt).adjugate i j) ^ 2 = c * (B.map Bool.toInt).det ^ 2) := by
    intro B hB
    rw [score_eq, div_eq_iff (hpos B hB).ne']
    exact_mod_cast Iff.rfl
  obtain ⟨W, hW, hWc⟩ := hw
  constructor
  · rintro ⟨hA, hmax⟩
    refine ⟨hA, (heq A hA).1 (le_antisymm (hle A hA) ?_)⟩
    rw [← (heq W hW).2 hWc]
    exact hmax W hW
  · rintro ⟨hA, hAc⟩
    refine ⟨hA, fun B hB => ?_⟩
    rw [(heq A hA).2 hAc]
    exact hle B hB

/-- Counting the maximizers through a parametrisation `f` of the symmetric matrices (with inverse
`g`), given formulas `P`, `Q` for `D` and `S`, a bound `S ≤ c D²` and one matrix attaining it. -/
theorem card_of_param {n : ℕ} {T : Type} [Fintype T] (c : ℤ) (f : T → BinaryMatrix n)
    (g : BinaryMatrix n → T) (P Q : T → ℤ)
    (hsym : ∀ t i j, f t i j = f t j i)
    (hfg : ∀ A : BinaryMatrix n, (∀ i j, A i j = A j i) → f (g A) = A)
    (hgf : ∀ t, g (f t) = t)
    (hP : ∀ t, ((f t).map Bool.toInt).det = P t)
    (hQ : ∀ t, ∑ i, ∑ j, (((f t).map Bool.toInt).adjugate i j) ^ 2 = Q t)
    (hb : ∀ t, P t ≠ 0 → Q t ≤ c * P t ^ 2)
    (hw : ∃ t, P t ≠ 0 ∧ Q t = c * P t ^ 2)
    [DecidablePred fun t => P t ≠ 0 ∧ Q t = c * P t ^ 2] :
    Nat.card {A : BinaryMatrix n // Maximizer A} =
      (Finset.univ.filter fun t => P t ≠ 0 ∧ Q t = c * P t ^ 2).card := by
  have hb' : ∀ B : BinaryMatrix n, Admissible B →
      ∑ i, ∑ j, ((B.map Bool.toInt).adjugate i j) ^ 2 ≤ c * (B.map Bool.toInt).det ^ 2 := by
    intro B hB
    obtain ⟨hs, hd⟩ := (admissible_iff B).1 hB
    rw [← hfg B hs, hP, hQ] at *
    exact hb _ hd
  have hw' : ∃ W : BinaryMatrix n, Admissible W ∧
      ∑ i, ∑ j, ((W.map Bool.toInt).adjugate i j) ^ 2 = c * (W.map Bool.toInt).det ^ 2 := by
    obtain ⟨t, ht1, ht2⟩ := hw
    exact ⟨f t, (admissible_iff _).2 ⟨hsym t, by rw [hP]; exact ht1⟩, by rw [hP, hQ]; exact ht2⟩
  have hiff : ∀ t, Maximizer (f t) ↔ P t ≠ 0 ∧ Q t = c * P t ^ 2 := by
    intro t
    rw [maximizer_iff c hb' hw', admissible_iff, hP, hQ]
    simp only [hsym t, implies_true, true_and]
  have e : {A : BinaryMatrix n // Maximizer A} ≃ {t : T // P t ≠ 0 ∧ Q t = c * P t ^ 2} :=
    { toFun := fun A => ⟨g A.1, by
        have h := A.2
        rw [← hfg A.1 ((admissible_iff _).1 h.1).1] at h
        exact (hiff _).1 h⟩
      invFun := fun t => ⟨f t.1, (hiff t.1).2 t.2⟩
      left_inv := by
        rintro ⟨A, hA⟩
        exact Subtype.ext (hfg A ((admissible_iff _).1 hA.1).1)
      right_inv := by
        rintro ⟨t, h⟩
        exact Subtype.ext (hgf t) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ### `n = 1` -/

theorem card1 : Nat.card {A : BinaryMatrix 1 // Maximizer A} = Nat.factorial 1 := by
  rw [card_of_param (T := Bool) 1 (fun a => Matrix.of ![![a]]) (fun A => A 0 0)
    (fun a => a.toInt) (fun _ => 1)]
  · decide
  · intro t i j; fin_cases i; fin_cases j; rfl
  · intro A _; ext i j; fin_cases i; fin_cases j; rfl
  · intro t; rfl
  · intro t; simp
  · intro t; simp [Matrix.adjugate_fin_one]
  · decide
  · exact ⟨true, by decide⟩

/-! ### `n = 2` -/

theorem card2 : Nat.card {A : BinaryMatrix 2 // Maximizer A} = Nat.factorial 2 := by
  rw [card_of_param (T := Bool × Bool × Bool) 3
    (fun t => Matrix.of ![![t.1, t.2.1], ![t.2.1, t.2.2]]) (fun A => (A 0 0, A 0 1, A 1 1))
    (fun t => t.1.toInt * t.2.2.toInt - t.2.1.toInt * t.2.1.toInt)
    (fun t => t.2.2.toInt ^ 2 + t.2.1.toInt ^ 2 + t.2.1.toInt ^ 2 + t.1.toInt ^ 2)]
  · decide
  · intro t i j; fin_cases i <;> fin_cases j <;> rfl
  · intro A h; ext i j; fin_cases i <;> fin_cases j <;> simp [h 1 0]
  · intro t; rfl
  · intro t; simp [Matrix.det_fin_two]
  · intro t; simp [Matrix.adjugate_fin_two, Fin.sum_univ_two]; ring
  · decide
  · exact ⟨(true, true, false), by decide⟩

/-! ### `n = 3` -/

theorem card3 : Nat.card {A : BinaryMatrix 3 // Maximizer A} = Nat.factorial 3 := by
  rw [card_of_param (T := Bool × Bool × Bool × Bool × Bool × Bool) 7
    (fun t => Matrix.of ![![t.1, t.2.1, t.2.2.1], ![t.2.1, t.2.2.2.1, t.2.2.2.2.1],
      ![t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2]])
    (fun A => (A 0 0, A 0 1, A 0 2, A 1 1, A 1 2, A 2 2))
    (fun t => t.1.toInt * t.2.2.2.1.toInt * t.2.2.2.2.2.toInt -
      t.1.toInt * t.2.2.2.2.1.toInt * t.2.2.2.2.1.toInt -
      t.2.1.toInt * t.2.1.toInt * t.2.2.2.2.2.toInt +
      t.2.1.toInt * t.2.2.2.2.1.toInt * t.2.2.1.toInt +
      t.2.2.1.toInt * t.2.1.toInt * t.2.2.2.2.1.toInt -
      t.2.2.1.toInt * t.2.2.2.1.toInt * t.2.2.1.toInt)
    (fun t =>
      (t.2.2.2.1.toInt * t.2.2.2.2.2.toInt - t.2.2.2.2.1.toInt * t.2.2.2.2.1.toInt) ^ 2 +
      (-(t.2.1.toInt * t.2.2.2.2.2.toInt) + t.2.2.1.toInt * t.2.2.2.2.1.toInt) ^ 2 +
      (t.2.1.toInt * t.2.2.2.2.1.toInt - t.2.2.1.toInt * t.2.2.2.1.toInt) ^ 2 +
      ((-(t.2.1.toInt * t.2.2.2.2.2.toInt) + t.2.2.2.2.1.toInt * t.2.2.1.toInt) ^ 2 +
      (t.1.toInt * t.2.2.2.2.2.toInt - t.2.2.1.toInt * t.2.2.1.toInt) ^ 2 +
      (-(t.1.toInt * t.2.2.2.2.1.toInt) + t.2.2.1.toInt * t.2.1.toInt) ^ 2) +
      ((t.2.1.toInt * t.2.2.2.2.1.toInt - t.2.2.2.1.toInt * t.2.2.1.toInt) ^ 2 +
      (-(t.1.toInt * t.2.2.2.2.1.toInt) + t.2.1.toInt * t.2.2.1.toInt) ^ 2 +
      (t.1.toInt * t.2.2.2.1.toInt - t.2.1.toInt * t.2.1.toInt) ^ 2))]
  · decide
  · intro t i j; fin_cases i <;> fin_cases j <;> rfl
  · intro A h; ext i j; fin_cases i <;> fin_cases j <;> simp [h 1 0, h 2 0, h 2 1]
  · intro t; rfl
  · intro t; simp [Matrix.det_fin_three]
  · intro t; simp [Matrix.adjugate_fin_three, Fin.sum_univ_three]
  · decide
  · exact ⟨(true, true, true, false, true, false), by decide⟩

/-! ### `n = 4` -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem card4 : Nat.card {A : BinaryMatrix 4 // Maximizer A} = Nat.factorial 4 := by
  rw [card_of_param (T := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) 16
    (fun t => Matrix.of ![![t.1, t.2.1, t.2.2.1, t.2.2.2.1],
      ![t.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1],
      ![t.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1],
      ![t.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2]])
    (fun A => (A 0 0, A 0 1, A 0 2, A 0 3, A 1 1, A 1 2, A 1 3, A 2 2, A 2 3, A 3 3))
    (fun t => (t.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt - (t.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt + (t.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt + (t.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt + (t.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt + (t.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt - (t.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt - (t.2.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt + (t.2.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt + (t.2.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt - (t.2.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.2.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt + (t.2.2.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt + (t.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt - (t.2.2.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt + (t.2.2.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt + (t.2.2.2.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.2.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt - (t.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt + (t.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt)
    (fun t => ((t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt - (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt + (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt + (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt) ^ 2 +
        ((t.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt - (t.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt + (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt + (t.2.2.2.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt) ^ 2 +
        ((t.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt - (t.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt + (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt + (t.2.2.2.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt) ^ 2 +
        ((t.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt + (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt + (t.2.2.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt) ^ 2 +
        ((t.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt - (t.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt + (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt + (t.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt) ^ 2 +
        ((t.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt - (t.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt + (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt + (t.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt) ^ 2 +
        ((t.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt - (t.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt + (t.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt + (t.2.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt) ^ 2 +
        ((t.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt + (t.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt + (t.2.2.1).toInt * (t.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt) ^ 2 +
        ((t.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt - (t.2.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt + (t.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt + (t.2.2.2.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt) ^ 2 +
        ((t.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt - (t.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt + (t.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt + (t.2.2.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt) ^ 2 +
        ((t.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt - (t.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.2.2.2).toInt + (t.2.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt + (t.2.2.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.2.2.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.1).toInt) ^ 2 +
        ((t.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt + (t.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.1).toInt + (t.2.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.1).toInt - (t.2.2.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.1).toInt) ^ 2 +
        ((t.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.2.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt - (t.2.2.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt + (t.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt + (t.2.2.2.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt - (t.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt) ^ 2 +
        ((t.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt - (t.2.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt + (t.2.2.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.1).toInt + (t.2.2.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt - (t.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.1).toInt) ^ 2 +
        ((t.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt - (t.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt - (t.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.2.2.1).toInt + (t.2.1).toInt * (t.2.2.2.2.2.2.1).toInt * (t.2.2.1).toInt + (t.2.2.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.1).toInt - (t.2.2.2.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.1).toInt) ^ 2 +
        ((t.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt - (t.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.2.2.2.1).toInt - (t.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.2.2.1).toInt + (t.2.1).toInt * (t.2.2.2.2.2.1).toInt * (t.2.2.1).toInt + (t.2.2.1).toInt * (t.2.1).toInt * (t.2.2.2.2.2.1).toInt - (t.2.2.1).toInt * (t.2.2.2.2.1).toInt * (t.2.2.1).toInt) ^ 2)]
  · decide
  · intro t i j; fin_cases i <;> fin_cases j <;> rfl
  · intro A h; ext i j; fin_cases i <;> fin_cases j <;> simp [h 1 0, h 2 0, h 3 0, h 2 1, h 3 1, h 3 2]
  · intro t; rfl
  · rintro ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
    ring
  · rintro ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩
    simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
    simp [Fin.sum_univ_succ, Fin.succAbove]
    ring
  · decide
  · exact ⟨(false, false, true, true, true, false, true, true, false, true), by decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351984.main := by
  intro h1 h2 n hn
  rcases (show n ≤ 4 ∨ (5 ≤ n ∧ n ≤ 9) ∨ 10 ≤ n by omega) with h | h | h
  · interval_cases n
    · exact card1
    · exact card2
    · exact card3
    · exact card4
  · exact h1 n h.1 h.2
  · exact h2 n h

end OMA.R_oeis_a351984_R1
