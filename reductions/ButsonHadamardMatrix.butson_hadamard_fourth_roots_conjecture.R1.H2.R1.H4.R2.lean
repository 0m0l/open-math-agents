import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1
import Mathlib

/-!
# Amicable sign quadruples in the odd tail

Four `m × m` sign matrices `W₀, W₁, W₂, W₃` that are pairwise amicable
(`Wₐ Wᵦᵀ = Wᵦ Wₐᵀ`) and satisfy `∑ Wₐ Wₐᵀ = 4m I` give a fourth-root Hadamard
matrix of order `2m` (Turyn's construction). The two signed blocks are
`A = [[W₀, W₁], [W₁, -W₀]]` and `B = [[W₂, W₃], [-W₃, W₂]]`. Then
`A Aᵀ + B Bᵀ = 4m I` and `B Aᵀ = A Bᵀ`, so the quaternary compression of the
parent reduction turns `(A, B)` into a matrix with entries in `{±1, ±i}`.

Williamson quadruples (symmetric circulant matrices) are one example, since
symmetric circulant matrices commute.

A second route, adapted from the merged reduction `R1`, completes any symmetric
or skew-symmetric conference matrix of order `2m` (not only the Paley ones) to a
fourth-root Hadamard matrix by putting `i` or `1` on the diagonal.

The remaining odd tail is split by whether `2m` is a sum of two squares. This is
Belevitch's necessary condition for a symmetric conference matrix of order `2m`.
-/

namespace ButsonTurynAmicable

open ButsonHadamardMatrix Matrix

/-- The two signed `2m × 2m` blocks built from an amicable quadruple satisfy the two
block Gram identities. -/
theorem block_gram {m : ℕ} (W : Fin 4 → Matrix (Fin m) (Fin m) ℤ)
    (am : ∀ a b, W a * (W b)ᵀ = W b * (W a)ᵀ)
    (sm : W 0 * (W 0)ᵀ + W 1 * (W 1)ᵀ + (W 2 * (W 2)ᵀ + W 3 * (W 3)ᵀ) =
      (4 * (m : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    fromBlocks (W 0) (W 1) (W 1) (-W 0) * (fromBlocks (W 0) (W 1) (W 1) (-W 0))ᵀ +
        fromBlocks (W 2) (W 3) (-W 3) (W 2) * (fromBlocks (W 2) (W 3) (-W 3) (W 2))ᵀ =
      (4 * (m : ℤ)) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) ∧
    fromBlocks (W 2) (W 3) (-W 3) (W 2) * (fromBlocks (W 0) (W 1) (W 1) (-W 0))ᵀ =
      fromBlocks (W 0) (W 1) (W 1) (-W 0) * (fromBlocks (W 2) (W 3) (-W 3) (W 2))ᵀ := by
  have h01 := am 0 1
  have h02 := am 0 2
  have h03 := am 0 3
  have h12 := am 1 2
  have h13 := am 1 3
  have h23 := am 2 3
  rw [← fromBlocks_one, fromBlocks_smul]
  simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_neg,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg, smul_zero]
  refine ⟨?_, ?_⟩
  · rw [← sm]
    congr 1
    all_goals first | (rw [h01, h23] <;> abel) | abel
  · congr 1
    all_goals first | rw [h02, h13] | (rw [h12, h03]; abel)

/-- **Turyn's construction.** An amicable quadruple of `m × m` sign matrices with
`∑ Wₐ Wₐᵀ = 4m I` gives a fourth-root Hadamard matrix of order `2m`. -/
theorem of_amicable {m : ℕ} (W : Fin 4 → Matrix (Fin m) (Fin m) ℤ)
    (signs : ∀ a i j, W a i j = 1 ∨ W a i j = -1)
    (amic : ∀ a b i k, (∑ j, W a i j * W b k j) = ∑ j, W b i j * W a k j)
    (gram : ∀ i k, (∑ j : Fin m, ((W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
        (W 2 i j * W 2 k j + W 3 i j * W 3 k j))) =
          if i = k then 4 * (m : ℤ) else 0) :
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M := by
  classical
  have am : ∀ a b, W a * (W b)ᵀ = W b * (W a)ᵀ := by
    intro a b
    ext i k
    simpa [Matrix.mul_apply] using amic a b i k
  have sm : W 0 * (W 0)ᵀ + W 1 * (W 1)ᵀ + (W 2 * (W 2)ᵀ + W 3 * (W 3)ᵀ) =
      (4 * (m : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
    ext i k
    have h := gram i k
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, ← Finset.sum_add_distrib]
    rw [h]
    split_ifs <;> simp
  obtain ⟨hre, him⟩ := block_gram W am sm
  set A := fromBlocks (W 0) (W 1) (W 1) (-W 0) with hA
  set B := fromBlocks (W 2) (W 3) (-W 3) (W 2) with hB
  let e : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm
  have sA : ∀ x y, A x y = 1 ∨ A x y = -1 := by
    intro x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [hA, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.neg_apply]
    · exact signs 0 x y
    · exact signs 1 x y
    · exact signs 1 x y
    · rcases signs 0 x y with h | h <;> simp [h]
  have sB : ∀ x y, B x y = 1 ∨ B x y = -1 := by
    intro x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [hB, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.neg_apply]
    · exact signs 2 x y
    · exact signs 3 x y
    · rcases signs 3 x y with h | h <;> simp [h]
    · exact signs 2 x y
  refine ButsonSignedBlockCompression.of_blocks (n := 2 * m)
    (fun i j => A (e i) (e j)) (fun i j => B (e i) (e j))
    (fun i j => ⟨sA _ _, sB _ _⟩) ?_ ?_
  · intro i k
    have h := congrFun (congrFun hre (e i)) (e k)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, ← Finset.sum_add_distrib] at h
    rw [Fintype.sum_equiv e _ (fun x => A (e i) x * A (e k) x + B (e i) x * B (e k) x)
      (fun _ => rfl), h]
    by_cases hik : i = k
    · subst hik; simp; ring
    · simp [hik, e.injective.ne hik]
  · intro i k
    have h := congrFun (congrFun him (e i)) (e k)
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [Finset.sum_sub_distrib, Fintype.sum_equiv e _ (fun x => B (e i) x * A (e k) x)
      (fun _ => rfl), Fintype.sum_equiv e _ (fun x => A (e i) x * B (e k) x) (fun _ => rfl),
      h, sub_self]

end ButsonTurynAmicable

namespace ButsonConferenceCompletion

open ButsonHadamardMatrix

-- Adapted from the merged reduction ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.
/-- A symmetric conference matrix is completed with an imaginary diagonal, and a
skew-symmetric conference matrix with a real diagonal. -/
private lemma complete_conference {S : Type*} [Fintype S] [DecidableEq S] (C : Matrix S S ℤ)
    (q ε : ℤ) (hε : ε=1 ∨ ε = -1) (hd : ∀ i, C i i=0)
    (ho : ∀ i j, i≠j → C i j=1 ∨ C i j = -1) (ht : ∀ i j, C j i=ε*C i j)
    (hgram : ∀ i j, (∑ t, C i t*C j t) = if i=j then q else 0) :
    ∃ H : Matrix S S ℂ, (∀ i j, H i j^4=1) ∧
      ∀ i j, (∑ t, H i t*star (H j t)) = if i=j then (q : ℂ)+1 else 0 := by
  classical
  let E (i j : S) : ℂ := C i j
  have hreal (i j : S) : star (E i j)=E i j := star_intCast _
  have hg (i j : S) : (∑ t, E i t*E j t)=if i=j then (q : ℂ) else 0 := by
    have h := congrArg (fun z : ℤ => (z : ℂ)) (hgram i j)
    by_cases hij : i=j <;> simpa only [hij,ite_true,ite_false,Int.cast_sum,Int.cast_mul,Int.cast_zero,E] using h
  have he (i j : S) : E j i = (ε : ℂ)*E i j := by
    dsimp only [E]
    exact_mod_cast ht i j
  obtain ⟨d,hfour,hnorm,hcancel⟩ : ∃ d : ℂ, d^4=1 ∧ d*star d=1 ∧ star d+d*(ε : ℂ)=0 := by
    rcases hε with rfl|rfl
    · refine ⟨Complex.I,Complex.I_pow_four,?_,?_⟩ <;> simp
    · refine ⟨1,?_,?_,?_⟩ <;> norm_num
  let D (i t : S) : ℂ := if i=t then d else 0
  let H : Matrix S S ℂ := fun i j => E i j + D i j
  refine ⟨H,?_,?_⟩
  · intro i j
    by_cases hij : i=j
    · subst j
      simpa [H,E,D,hd] using hfour
    · rcases ho i j hij with h|h <;> norm_num [H,E,D,hij,h]
  · intro i j
    have col (f : S → ℂ) (l : S) : (∑ t, f t*star (D l t))=f l*star d := by
      simp [D,apply_ite,Finset.sum_ite_eq]
    have row (f : S → ℂ) (l : S) : (∑ t, D l t*f t)=d*f l := by
      simp [D,ite_mul,Finset.sum_ite_eq]
    have ddiag : (∑ t, D i t*star (D j t))=if i=j then 1 else 0 := by
      rw [row]
      by_cases hij : i=j
      · subst j
        simpa only [D,if_true] using hnorm
      · simp only [D,if_neg (Ne.symm hij),if_neg hij,star_zero,mul_zero]
    have hc : E i j * star d + d * E j i=0 := by
      rw [he i j,show E i j * star d + d*((ε : ℂ)*E i j) = E i j*(star d+d*ε) by ring,hcancel,mul_zero]
    simp only [H,star_add,hreal,add_mul,mul_add,Finset.sum_add_distrib]
    rw [hg,col,row,ddiag]
    by_cases hij : i=j <;> simp only [hij,ite_true,ite_false] at hc ⊢ <;> linear_combination hc


/-- A symmetric or skew-symmetric conference matrix of order `2m` gives a fourth-root
Hadamard matrix of order `2m`. -/
theorem of_conference {m : ℕ} (C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ)
    (hd : ∀ i, C i i = 0) (ho : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (hsym : C.transpose = C ∨ C.transpose = -C)
    (hgram : C * C.transpose = (2 * (m : ℤ) - 1) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ)) :
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M := by
  classical
  have hg : ∀ i j, (∑ t, C i t * C j t) = if i = j then 2 * (m : ℤ) - 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hgram i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply] at h
    rw [h]
    split_ifs <;> simp
  obtain ⟨ε, hε, ht⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i j, C j i = ε * C i j := by
    rcases hsym with h | h
    · refine ⟨1, Or.inl rfl, fun i j => ?_⟩
      have := congrFun (congrFun h i) j
      simpa using this
    · refine ⟨-1, Or.inr rfl, fun i j => ?_⟩
      have := congrFun (congrFun h i) j
      simpa using this
  obtain ⟨H, hfour, hH⟩ := complete_conference C (2 * (m : ℤ) - 1) ε hε hd ho ht hg
  refine ⟨H, by decide, hfour, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply]
  rw [hH]
  split_ifs <;> push_cast <;> ring

end ButsonConferenceCompletion

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R2

open ButsonHadamardMatrix

/-- Residual tail where `2m` is a sum of two squares (so Belevitch's condition does not rule
out symmetric conference matrices of order `2m`), with no amicable quadruple and no
symmetric or skew conference matrix of order `2m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 221 < m → Odd m → (∃ a b : ℕ, a ^ 2 + b ^ 2 = 2 * m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2*m = p^k+1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k+1 = 4*m) →
    (¬ ∃ W : Fin 4 → Matrix (Fin m) (Fin m) ℤ,
      (∀ a i j, W a i j = 1 ∨ W a i j = -1) ∧
      (∀ a b i k, (∑ j, W a i j * W b k j) = ∑ j, W b i j * W a k j) ∧
      ∀ i k, (∑ j : Fin m, ((W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
        (W 2 i j * W 2 k j + W 3 i j * W 3 k j))) =
          if i = k then 4 * (m : ℤ) else 0) →
    (¬ ∃ C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ,
      (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
      (C.transpose = C ∨ C.transpose = -C) ∧
      C * C.transpose = (2 * (m : ℤ) - 1) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ)) →
    let phase (k : ZMod 4) : ℂ := ![1,Complex.I,-1,-Complex.I] k
    (¬ ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (phase (u (j+i)) * star (phase (u (j+k))) +
        phase (v (j+i)) * star (phase (v (j+k))))) = 0) →
    ∃ M, IsButsonHadamard (n := 2*m) 4 M

/-- Residual tail where `2m` is not a sum of two squares, with no amicable quadruple and no
symmetric or skew conference matrix of order `2m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 221 < m → Odd m → (¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = 2 * m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2*m = p^k+1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k+1 = 4*m) →
    (¬ ∃ W : Fin 4 → Matrix (Fin m) (Fin m) ℤ,
      (∀ a i j, W a i j = 1 ∨ W a i j = -1) ∧
      (∀ a b i k, (∑ j, W a i j * W b k j) = ∑ j, W b i j * W a k j) ∧
      ∀ i k, (∑ j : Fin m, ((W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
        (W 2 i j * W 2 k j + W 3 i j * W 3 k j))) =
          if i = k then 4 * (m : ℤ) else 0) →
    (¬ ∃ C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ,
      (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
      (C.transpose = C ∨ C.transpose = -C) ∧
      C * C.transpose = (2 * (m : ℤ) - 1) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ)) →
    let phase (k : ZMod 4) : ℂ := ![1,Complex.I,-1,-Complex.I] k
    (¬ ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (phase (u (j+i)) * star (phase (u (j+k))) +
        phase (v (j+i)) * star (phase (v (j+k))))) = 0) →
    ∃ M, IsButsonHadamard (n := 2*m) 4 M

theorem main : H1 → H2 →
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1.H4 := by
  intro squares nonsquares m hm odd noDirect noHalf phase noPair
  by_cases amicable : ∃ W : Fin 4 → Matrix (Fin m) (Fin m) ℤ,
      (∀ a i j, W a i j = 1 ∨ W a i j = -1) ∧
      (∀ a b i k, (∑ j, W a i j * W b k j) = ∑ j, W b i j * W a k j) ∧
      ∀ i k, (∑ j : Fin m, ((W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
        (W 2 i j * W 2 k j + W 3 i j * W 3 k j))) =
          if i = k then 4 * (m : ℤ) else 0
  · obtain ⟨W, signs, amic, gram⟩ := amicable
    exact ButsonTurynAmicable.of_amicable W signs amic gram
  by_cases conference : ∃ C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ,
      (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
      (C.transpose = C ∨ C.transpose = -C) ∧
      C * C.transpose = (2 * (m : ℤ) - 1) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ)
  · obtain ⟨C, hd, ho, hsym, hgram⟩ := conference
    exact ButsonConferenceCompletion.of_conference C hd ho hsym hgram
  by_cases sq : ∃ a b : ℕ, a ^ 2 + b ^ 2 = 2 * m
  · exact squares m hm odd sq noDirect noHalf amicable conference noPair
  · exact nonsquares m hm odd sq noDirect noHalf amicable conference noPair

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R2
