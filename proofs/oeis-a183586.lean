import OMAStatements.S_oeis_a183586
import Mathlib

namespace OMA.S_oeis_a183586

section generic
variable {S : Type} [Fintype S] [DecidableEq S] (R : S → S → Prop) [DecidableRel R]

def Chain (n : ℕ) := {y : Fin (n + 1) → S // ∀ i : Fin n, R (y i.castSucc) (y i.succ)}

instance (n : ℕ) : Fintype (Chain R n) := by unfold Chain; infer_instance

def V : ℕ → S → ℕ
  | 0, _ => 1
  | n + 1, s => ∑ t, if R s t then V n t else 0

theorem cardStart (n : ℕ) (s : S) :
    Fintype.card {y : Chain R n // y.1 0 = s} = V R n s := by
  induction n generalizing s with
  | zero =>
    simp only [V]
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨fun _ => s, fun i => i.elim0⟩, rfl⟩, ?_⟩
    rintro ⟨⟨y, hy⟩, h0⟩
    apply Subtype.ext; apply Subtype.ext
    funext j
    have : j = 0 := Fin.ext (by have := j.2; omega)
    subst this; exact h0
  | succ n ih =>
    have e : {y : Chain R (n + 1) // y.1 0 = s} ≃
        Σ t : S, {z : Chain R n // z.1 0 = t ∧ R s t} :=
      { toFun := fun y => ⟨y.1.1 1, ⟨⟨fun j => y.1.1 j.succ, fun i => y.1.2 i.succ⟩, rfl, by
          have h := y.1.2 0
          have h0 : y.1.1 (Fin.castSucc 0) = s := y.2
          rw [h0] at h
          exact h⟩⟩
        invFun := fun p => ⟨⟨Fin.cons s p.2.1.1, by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · have h2 := p.2.2.2
            rw [← p.2.2.1] at h2
            simpa using h2
          · simpa using p.2.1.2 j⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨y, hy⟩, h0⟩
          apply Subtype.ext; apply Subtype.ext
          funext j
          refine Fin.cases ?_ (fun k => ?_) j
          · simpa using h0.symm
          · simp
        right_inv := by
          rintro ⟨t, ⟨⟨z, hz⟩, h1, h2⟩⟩
          simp only [Fin.cons_succ]
          have : (Fin.cons s z : Fin (n + 2) → S) 1 = t := by
            have : (1 : Fin (n + 2)) = Fin.succ 0 := rfl
            rw [this, Fin.cons_succ]; exact h1
          subst this
          rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [V]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : R s t
    · simp only [h, if_true, and_true]
      exact ih t
    · simp only [h, if_false, and_false]
      simp

theorem cardChain (n : ℕ) : Fintype.card (Chain R n) = ∑ s, V R n s := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun y : Chain R n => y.1 0)), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  exact cardStart R n s

end generic

abbrev Rel := BlockOK

instance : DecidableRel Rel := fun u v => by unfold Rel BlockOK; infer_instance

theorem N_eq (n : ℕ) : N n = ∑ s, V Rel n s := by
  change Nat.card (Chain Rel n) = _
  rw [Nat.card_eq_fintype_card, cardChain]

-- The same recurrence holds for chains starting in each of the sixteen rows.
theorem row_rec (n : ℕ) (s : Fin 2 → Fin 4) :
    V Rel (n + 2) s = 8 * V Rel (n + 1) s + 12 * V Rel n s := by
  induction n generalizing s with
  | zero => revert s; decide +kernel
  | succ n ih =>
    conv_lhs => rw [V]
    conv_rhs => congr <;> (arg 2; rw [V])
    rw [Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> simp_all

theorem total_rec (n : ℕ) : N (n + 2) = 8 * N (n + 1) + 12 * N n := by
  simp only [N_eq, row_rec n, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem N1 : N 1 = 144 := by rw [N_eq]; decide +kernel
theorem N2 : N 2 = 1344 := by rw [N_eq]; decide +kernel

theorem scale (n : ℕ) : N (n + 1) = 24 * a (n + 1) := by
  unfold a
  induction n using Nat.twoStepInduction with
  | zero => rw [N1]
  | one => rw [N2]
  | more n h₁ h₂ =>
    have := total_rec (n + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

theorem v1 : a 1 = 6 := by simp [a, N1]
theorem v2 : a 2 = 56 := by simp [a, N2]

theorem hrec (k : ℕ) : a (k + 3) = 8 * a (k + 2) + 12 * a (k + 1) := by
  have := total_rec (k + 1)
  have := scale k
  have := scale (k + 1)
  have := scale (k + 2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

open PowerSeries

theorem gen : mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  let B := mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  change B = _
  unfold G
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  have den : B * (1 - 8 * X - 12 * X ^ 2) =
      B - C (8 : ℚ) * (B * X ^ 1) - C (12 : ℚ) * (B * X ^ 2) := by simp only [map_ofNat]; ring
  have num : 2 * X * (3 + 4 * X) = C (6 : ℚ) * X ^ 1 + C (8 : ℚ) * X ^ 2 := by simp only [map_ofNat]; ring
  rw [den, num]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', B, coeff_mk]
  rcases n with _ | _ | _ | k
  all_goals simp [v1, v2] <;> try norm_num
  have h : (a (k + 3) : ℚ) = 8 * a (k + 2) + 12 * a (k + 1) := by exact_mod_cast hrec k
  linarith

theorem uform (k : ℕ) : (4 - 2 * Real.sqrt 7) ^ (k + 1) * (-5 + 2 * Real.sqrt 7) +
    (2 * (2 + Real.sqrt 7)) ^ (k + 1) * (5 + 2 * Real.sqrt 7) = 6 * Real.sqrt 7 * (a (k + 1) : ℝ) := by
  have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  induction k using Nat.twoStepInduction with
  | zero => rw [v1]; push_cast; ring
  | one => rw [v2]; push_cast; linear_combination (16 * Real.sqrt 7) * hs
  | more k h₁ h₂ =>
    rw [hrec]
    push_cast
    linear_combination (4 * (4 - 2 * Real.sqrt 7) ^ (k + 1) * (-5 + 2 * Real.sqrt 7) +
      4 * (2 * (2 + Real.sqrt 7)) ^ (k + 1) * (5 + 2 * Real.sqrt 7)) * hs + 8 * h₂ + 12 * h₁

end OMA.S_oeis_a183586

open OMA.S_oeis_a183586 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183586.main := by
  refine ⟨?_, gen, ?_⟩
  · rintro (_ | _ | _ | n) hn <;> first | omega | exact hrec n
  · rintro (_ | n) hn
    · omega
    rw [eq_div_iff (by positivity)]
    linarith [uform n]
