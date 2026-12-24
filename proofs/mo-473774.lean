import OMAStatements.S_mo_473774
import Mathlib

-- Problem: mo-473774
-- Upstream: https://mathoverflow.net/questions/473774
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_473774
open OMA.S_mo_473774 Finset
variable {R : Type} [CommRing R] {r : ℕ}

lemma condAdd (P : Prop) [Decidable P] (a b : R) :
    (if P then a + b else 0) = (if P then a else 0) + (if P then b else 0) := by
  split <;> simp

lemma splitSum {I : Type} [Fintype I] [DecidableEq I]
    (L : I → I → Prop) [DecidableRel L]
    (h : ∀ i j, L i j ↔ ¬ L j i ∧ i ≠ j) (f : I → I → R) :
    (∑ i, ∑ j, if L i j then f i j + f j i else 0) =
    (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  simp only [condAdd, sum_add_distrib]
  rw [sum_comm (f := fun i j => if L i j then f j i else 0)]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hd : f i i = ∑ j, if i = j then f i j else 0 := by simp
  conv_rhs => rhs; rw [hd]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have := h i j
  split_ifs <;> grind

lemma finSplit (f : Fin r → Fin r → R) :
    (∑ i, ∑ j, if i < j then f i j + f j i else 0) =
    (∑ i, ∑ j, f i j) - ∑ i, f i i :=
  splitSum (· < ·) (by intros; omega) f

lemma twice (x : Fin r → R) :
    2 * chern2 x = chern1 x ^ 2 - powerSum2 x := by
  have h := finSplit (fun i j => x i * x j)
  simp only [mul_comm (x _) (x _), condAdd, sum_add_distrib] at h
  simpa only [two_mul, chern2, chern1, powerSum2, sq, sum_mul, mul_sum, sum_add_distrib,
    mul_comm (x _) (x _)] using h

lemma disc (x : Fin r → R) :
    bogomolovDisc r (chern1 x) (chern2 x) = chern1 x ^ 2 - r * powerSum2 x := by
  unfold bogomolovDisc
  linear_combination (r : R) * twice x

lemma first (x : Fin r → R) : endChern1 x = 0 := by
  simp [endChern1, endRoots, Fintype.sum_prod_type, sum_sub_distrib, ← mul_sum]

lemma differences (x : Fin r → R) :
    (∑ i, ∑ j, (x i - x j) ^ 2) =
      -2 * (chern1 x ^ 2 - r * powerSum2 x) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul, chern1, powerSum2]
  ring

lemma universal [IsDomain R] [CharZero R] (x : Fin r → R) :
    endChern2 x = chern1 x ^ 2 - r * powerSum2 x ∧
    chern1 x ^ 2 - r * powerSum2 x =
      -(∑ i, ∑ j, if i < j then (x i - x j) ^ 2 else 0) := by
  constructor
  · have h := splitSum (fun p q : Fin r × Fin r =>
        p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))
        (by rintro ⟨a,b⟩ ⟨c,d⟩; simp only [ne_eq, Prod.mk.injEq]; omega)
        (fun p q => endRoots x p * endRoots x q)
    have hz : (∑ p, endRoots x p) = 0 := first x
    simp only [mul_comm (endRoots x _) (endRoots x _), condAdd,
      sum_add_distrib, ← mul_sum, hz, mul_zero, sum_const_zero, zero_sub,
      ← sq] at h
    rw [Fintype.sum_prod_type (fun p => endRoots x p ^ 2)] at h
    unfold endRoots at h
    rw [differences] at h
    apply mul_left_cancel₀ (two_ne_zero : (2:R) ≠ 0)
    unfold endChern2 endRoots
    linear_combination h
  · have h := finSplit (fun i j => (x i - x j)^2)
    simp only [sub_sq_comm (x _) (x _), condAdd, sum_add_distrib,
      sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero, sub_zero] at h
    rw [differences] at h
    apply mul_left_cancel₀ (two_ne_zero : (2:R) ≠ 0)
    linear_combination h

lemma transfer (x : Fin r → R) :
    endChern2 x = chern1 x ^ 2 - r * powerSum2 x ∧
    chern1 x ^ 2 - r * powerSum2 x =
      -(∑ i, ∑ j, if i < j then (x i - x j) ^ 2 else 0) := by
  let e := MvPolynomial.eval₂Hom (Int.castRingHom R) x
  obtain ⟨h,k⟩ := universal (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℤ)
  constructor
  · simpa [e, endChern2, endRoots, chern1, powerSum2, apply_ite] using congrArg e h
  · simpa [e, chern1, powerSum2, apply_ite] using congrArg e k

lemma tensorSum {s : ℕ} (x : Fin r → R) (y : Fin s → R) (f : R → R) :
    (∑ k, f (tensorRoots x y k)) = ∑ i, ∑ j, f (x i + y j) := by
  rw [← Fintype.sum_prod_type' (fun i j => f (x i + y j))]
  apply Fintype.sum_equiv finProdFinEquiv.symm
  intro k
  cases s with
  | zero => simp at k; exact Fin.elim0 k
  | succ => rfl

lemma shift (x : Fin r → R) (l : R) :
    chern1 (twistRoots x l) = chern1 x + r * l := by
  simp [chern1, twistRoots, sum_add_distrib]

lemma shiftTwo (x : Fin r → R) :
    chern2 (twistRoots x 1) = chern2 x + ((r:R)-1) * chern1 x +
      chern2 (fun _ : Fin r => (1:R)) := by
  have h := finSplit (fun i _ => x i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h
  have he (a b : R) : (a+1)*(b+1) = a*b+(a+b)+1 := by ring
  simp only [chern2, twistRoots, he, condAdd, sum_add_distrib, one_mul, chern1]
  simp only [condAdd, sum_add_distrib] at h
  rw [h]
  ring

lemma traceId (A : Fin r → Fin r → R) :
    matTrace (traceFreeScaled A) = 0 ∧
    matSqTrace (traceFreeScaled A) =
      (r : R) * ((r : R) * matSqTrace A - (matTrace A) ^ 2) := by
  constructor
  · simp [matTrace, traceFreeScaled, sum_sub_distrib, ← mul_sum]
  · have he (i j : Fin r) :
        traceFreeScaled A i j * traceFreeScaled A j i =
        (r:R)^2 * (A i j * A j i) +
        if i = j then matTrace A ^ 2 - 2 * r * A i i * matTrace A else 0 := by
      by_cases h : i = j
      · subst j; simp [traceFreeScaled]; ring
      · simp [traceFreeScaled, h, Ne.symm h]; ring
    simp [matSqTrace, he, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      matTrace]
    ring

end OMA.Aux_mo_473774

open OMA.S_mo_473774 OMA.Aux_mo_473774 Finset

theorem OMA.solution : type_of% @OMA.S_mo_473774.main := by
  refine ⟨?_, ?_, ?_, (fun _ _ _ A => traceId A), ?_, ?_⟩
  · intro R _ r x
    rw [disc]
    exact ⟨first x, (transfer x).1, (transfer x).2, rfl⟩
  · intro R _ r
    constructor
    · intro x l
      have hp : powerSum2 (twistRoots x l) =
          powerSum2 x + 2 * chern1 x * l + r * l ^ 2 := by
        simp [powerSum2, twistRoots, add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, chern1]
      refine ⟨shift x l, ?_, ?_, ?_⟩
      · rw [twice, twice, hp, shift]; ring
      · rw [disc, disc, hp, shift]; ring
      · rw [disc, disc]; simp [chern1, powerSum2, dualRoots]
    · intro hr A B h
      let i : Fin r := ⟨0, by omega⟩
      let x : Fin r → R := fun j => if i = j then 1 else 0
      have hx : chern1 x = 1 := by simp [chern1, x]
      have h₁ := h x 1
      rw [shift, shiftTwo, hx] at h₁
      have h₀ := h (fun _ => 0) 1
      rw [shift, shiftTwo, show chern1 (fun _ : Fin r => (0:R)) = 0 by simp [chern1]] at h₀
      have hc : 2 * (r:R) * B + ((r:R)-1)*A = 0 := by linear_combination h₁ - h₀
      refine ⟨hc, fun z => ?_⟩
      unfold bogomolovDisc
      linear_combination chern1 z ^ 2 * hc
  · intro R _ r s x y
    constructor
    · rw [disc, disc, disc, Nat.cast_add]
      unfold chern1 powerSum2 sumRoots
      rw [Fin.sum_univ_add (a := r) (b := s), Fin.sum_univ_add (a := r) (b := s)]
      simp only [Fin.append_left, Fin.append_right]
      ring
    · rw [disc, disc, disc, Nat.cast_mul]
      unfold chern1 powerSum2
      rw [tensorSum x y (fun a => a), tensorSum x y (fun a => a^2)]
      simp only [add_sq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum, ← sum_mul]
      ring
  · intro R _ r x
    rw [(traceId _).2, disc]
    simp [matSqTrace, matTrace, chern1, powerSum2, ite_mul, sq]
    ring
  · intro R _ _ _ r A hs
    let B := traceFreeScaled A
    have symmB (i j : Fin r) : B i j = B j i := by
      unfold B traceFreeScaled
      rw [hs i j]
      simp only [eq_comm (a := i)]
    have he : matSqTrace B = ∑ i, ∑ j, B i j ^ 2 := by
      unfold matSqTrace
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [symmB j i, sq]
    have hn (i : Fin r) : 0 ≤ ∑ j, B i j ^ 2 :=
      sum_nonneg fun j _ => sq_nonneg _
    rw [he]
    refine ⟨sum_nonneg fun i _ => hn i, ?_⟩
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => hn i)]
    simp only [mem_univ, forall_const, sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _),
      sq_eq_zero_iff, B, traceFreeScaled, sub_eq_zero]
