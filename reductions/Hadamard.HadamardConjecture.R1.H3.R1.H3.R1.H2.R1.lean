import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1

/-!
# Spence towers inside the remaining symmetric-design problem

Spence's skew-conference construction supplies orders q^t(q+1) for prime
powers q congruent to three modulo four. In particular q=3 gives orders
4·3^t. For t=11+1260j the multipliers 3^t are odd and outside the two Paley
tests and the single Scarpis step. The reduction turns these matrices into
designs by normalizing a row and column and taking positive entries as blocks.
Reference: https://doi.org/10.1017/S1446788700020255
-/

open scoped BigOperators

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1

/-- The full tower over a skew Paley conference matrix. -/
def H1 : Prop :=
  ∀ q : ℕ, IsPrimePow q → q % 4 = 3 → ∀ t : ℕ,
    ∃ M, Hadamard.IsHadamard' (n := q^t * (q+1)) M

/-- Direct block-design existence outside the tower orders. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → k ≠ 23 → k ≠ 29 →
    ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k = q^t*(q+1)) →
    ∃ B : Fin (4*k-1) → Finset (Fin (4*k-1)),
      (∀ i, (B i).card = 2*k-1) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k-1)

/-- Normalize a sign matrix on a pointed index type and delete its distinguished
row and column. The remaining rows all sum to −1 and pair to −1 off the diagonal. -/
theorem exists_normalized_core {F : Type*} [Fintype F] [DecidableEq F]
    (A : Option F → Option F → ℝ) (entries : ∀ i j, A i j = 1 ∨ A i j = -1)
    (orth : ∀ i j, ∑ x, A i x * A j x =
      if i = j then (Fintype.card F : ℝ) + 1 else 0) :
    ∃ C : F → F → ℝ, (∀ i j, C i j = 1 ∨ C i j = -1) ∧
      (∀ i, ∑ j, C i j = -1) ∧ (∀ i j, ∑ x, C i x * C j x =
        if i = j then (Fintype.card F : ℝ) else -1) := by
  let r (i : Option F) := A i none * A none none
  let N (i j : Option F) := r i * (A i j * A none j)
  have square (i j) : A i j * A i j = 1 := by
    rcases entries i j with h | h <;> simp [h]
  have rsquare i : r i * r i = 1 := by
    calc
      _ = (A i none * A i none) * (A none none * A none none) := by dsimp [r]; ring
      _ = 1 := by rw [square, square, one_mul]
  have ncol i : N i none = 1 := rsquare i
  have nrow j : N none j = 1 := by simp [N, r, square]
  have dot i j : ∑ x, N i x * N j x = if i = j then (Fintype.card F : ℝ) + 1 else 0 := by
    calc
      _ = ∑ x, (r i * r j) * (A i x * A j x) := by
        apply Finset.sum_congr rfl
        intro x _
        calc
          _ = (r i * r j) * (A i x * A j x) * (A none x * A none x) := by dsimp [N]; ring
          _ = _ := by rw [square, mul_one]
      _ = _ := by
        rw [← Finset.mul_sum, orth]
        by_cases he : i = j
        · subst j; simp [rsquare]
        · simp [he]
  refine ⟨fun i j => N (some i) (some j), ?_, ?_, ?_⟩
  · intro i j
    dsimp [N, r]
    rcases entries (some i) none with h | h <;>
      rcases entries none none with g | g <;>
      rcases entries (some i) (some j) with s | s <;>
      rcases entries none (some j) with t | t <;> simp [h, g, s, t]
  · intro i
    have h := dot (some i) none
    rw [Fintype.sum_option] at h
    simp [ncol, nrow] at h
    linarith
  · intro i j
    have h := dot (some i) (some j)
    rw [Fintype.sum_option] at h
    by_cases he : i = j <;> simp [ncol, he] at h ⊢ <;> linarith

/-- A normalized Hadamard core gives the blocks of a symmetric Hadamard design. -/
theorem hadamard_design_of_core (k : ℕ) (hk : 0 < k)
    (C : Fin (4 * k - 1) → Fin (4 * k - 1) → ℝ)
    (hsign : ∀ i j, C i j = 1 ∨ C i j = -1)
    (hsum : ∀ i, ∑ j, C i j = -1)
    (hdot : ∀ i j, (∑ x, C i x * C j x) =
      if i = j then ((4 * k - 1 : ℕ) : ℝ) else -1) :
    ∃ B : Fin (4 * k - 1) → Finset (Fin (4 * k - 1)),
      (∀ i, (B i).card = 2 * k - 1) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k - 1) := by
  classical
  let B (i : Fin (4 * k - 1)) := Finset.univ.filter (fun j => C i j = 1)
  let t (i j : Fin (4 * k - 1)) : ℝ := if C i j = 1 then 1 else 0
  have hC i j : C i j = 2 * t i j - 1 := by
    rcases hsign i j with h | h <;> simp [t, h] <;> norm_num
  have ht i : (∑ j, t i j) = ((B i).card : ℝ) := by
    simp [t, B]
  have htt i j : (∑ x, t i x * t j x) = (((B i) ∩ (B j)).card : ℝ) := by
    calc
      _ = ∑ x : Fin (4 * k - 1), (if x ∈ (B i ∩ B j) then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, t]
        by_cases hi : C i x = 1 <;> by_cases hj : C j x = 1 <;> simp [hi, hj]
      _ = _ := by
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_one]
        congr 2
        ext x
        simp

  have hcard : ((4 * k - 1 : ℕ) : ℝ) = 4 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * k)]
    push_cast
    ring
  have hsizeR i : ((B i).card : ℝ) = 2 * (k : ℝ) - 1 := by
    have h := hsum i
    simp_rw [hC] at h
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ht, hcard] at h
    linarith
  have hsize i : (B i).card = 2 * k - 1 := by
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
      push_cast
      ring
    exact_mod_cast (hsizeR i).trans hcast.symm
  refine ⟨B, hsize, ?_⟩
  intro i j hij
  have h := hdot i j
  rw [if_neg hij] at h
  simp_rw [hC] at h
  have he : ∀ x, (2 * t i x - 1) * (2 * t j x - 1) =
      1 - 2 * t i x - 2 * t j x + 4 * (t i x * t j x) := by
    intro x; ring
  simp_rw [he] at h
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
    ht, htt, hcard, hsizeR] at h
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    ring
  have hh : ((((B i) ∩ (B j)).card : ℕ) : ℝ) = (k : ℝ) - 1 := by linarith
  exact_mod_cast hh.trans hcast.symm

/-- Every positive-order Hadamard matrix yields its symmetric block design. -/
theorem exists_hadamard_symmetric_design (k : ℕ) (hk : 0 < k)
    (A : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ)
    (hA : Hadamard.IsHadamard' A) :
    ∃ B : Fin (4 * k - 1) → Finset (Fin (4 * k - 1)),
      (∀ i, (B i).card = 2 * k - 1) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k - 1) := by
  classical
  let F := Fin (4 * k - 1)
  have hcard : Fintype.card F + 1 = 4 * k := by simp [F]; omega
  let e : Option F ≃ Fin (4 * k) := Fintype.equivFinOfCardEq (by simp [hcard])
  let a (i j : Option F) := A (e j) (e i)
  have signs i j : a i j = 1 ∨ a i j = -1 := by
    simpa [a] using hA.1 (e j) (e i)
  have orth i j : ∑ x, a i x * a j x =
      if i = j then (Fintype.card F : ℝ) + 1 else 0 := by
    have h := congrArg (fun M : Matrix _ _ ℝ => M (e i) (e j)) hA.2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.natCast_apply] at h
    calc
      _ = ∑ z, A z (e i) * A z (e j) := e.sum_comp _
      _ = _ := by
        have hr : (Fintype.card F : ℝ) + 1 = (4 * k : ℕ) := by exact_mod_cast hcard
        simpa [e.injective.eq_iff, hr] using h
  obtain ⟨C, cs, cr, cd⟩ := exists_normalized_core a signs orth
  exact hadamard_design_of_core k hk C cs cr (by simpa [F] using cd)

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1.H2 := by
  intro tower residual k odd h23 h29 h4 h2 _
  by_cases h : ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k = q^t*(q+1)
  · obtain ⟨q, t, hp, hr, he⟩ := h
    have h := tower q hp hr t
    rw [← he] at h
    obtain ⟨M, hM⟩ := h
    exact exists_hadamard_symmetric_design k odd.pos M hM
  · exact residual k odd h23 h29 h4 h2 h

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1
