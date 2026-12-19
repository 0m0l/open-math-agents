import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3
import Mathlib

/-!
# From next-bit prediction to sampling

At a fixed suffix, the change in acceptance when a random bit replaces
the next generated bit is controlled by two correlations. The predictors
append the two possible bits and that suffix to the observed prefix.
Summing over the remaining suffixes gives a bound with integer counts,
including the case of a verifier that uses no random bits.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R2

open ComplexityTheory

private lemma bit_identity (a b t : Bool) :
    2 * (2 * (if (if t then a else b) = true then (1 : ℤ) else 0) -
      (if a = true then 1 else 0) - (if b = true then 1 else 0)) =
    (if a = t then 1 else -1) - (if b = t then 1 else -1) := by
  cases a <;> cases b <;> cases t <;> decide

/-- Compare the two completions of the same prefix, with the tail fixed. -/
private lemma replace_bit (N k : ℕ) (g : ℕ → List Bool) (V : List Bool → Bool)
    (w : List Bool) (D : ℤ) (long : ∀ i < N, k < (g i).length)
    (corr : ∀ b : Bool, |D * (∑ i ∈ Finset.range N,
      if V ((g i).take k ++ b :: w) = (g i)[k]?.getD false then (1 : ℤ) else -1)| ≤ N) :
    let A := fun j s => ∑ i ∈ Finset.range N,
      if V ((g i).take j ++ s) = true then (1 : ℤ) else 0
    |D * (2 * A (k+1) w - A k (true :: w) - A k (false :: w))| ≤ N := by
  let B := fun b => ∑ i ∈ Finset.range N,
    if V ((g i).take k ++ b :: w) = (g i)[k]?.getD false then (1 : ℤ) else -1
  intro A
  have eq : 2 * (2 * A (k+1) w - A k (true :: w) - A k (false :: w)) =
      B true - B false := by
    dsimp only [A, B]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := long i (Finset.mem_range.mp hi)
    rw [List.take_succ_eq_append_getElem h, List.append_assoc, List.singleton_append,
      List.getElem?_eq_getElem h, Option.getD_some]
    generalize (g i)[k] = t
    cases t
    · exact bit_identity _ _ false
    · exact bit_identity _ _ true
  have h : |D * (B true - B false)| ≤ (N : ℤ) + N := by
    rw [mul_sub]
    exact (abs_sub _ _).trans (add_le_add (corr true) (corr false))
  rw [← eq, mul_left_comm D, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h
  omega

private lemma split_first (d : ℕ) (f : List Bool → ℤ) :
    (∑ r : Fin (d+1) → Bool, f (List.ofFn r)) =
      ∑ r : Fin d → Bool, (f (true :: List.ofFn r) + f (false :: List.ofFn r)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Bool))
    (fun r => f (List.ofFn r)), Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]
  simp [List.ofFn_succ]
/-- The sum at depth k counts all seeds and all d-bit tails. Replacing one
more bit doubles the preceding total and incurs at most one error per tail. -/
private lemma telescope (A : ℕ → List Bool → ℤ) (m N : ℕ) (D : ℤ)
    (step : ∀ k < m, ∀ w : List Bool, k + 1 + w.length = m →
      |D * (2 * A (k+1) w - A k (true :: w) - A k (false :: w))| ≤ N) :
    |D * (2 ^ m * A m [] - ∑ r : Fin m → Bool, A 0 (List.ofFn r))| ≤
      (m : ℤ) * 2 ^ m * N := by
  let H (k d : ℕ) := ∑ r : Fin d → Bool, A k (List.ofFn r)
  have bound (d k : ℕ) (hd : k + d = m) :
      |D * (2 ^ d * A m [] - H k d)| ≤ (d : ℤ) * 2 ^ d * N := by
    induction d generalizing k with
    | zero =>
      simp only [Nat.add_zero] at hd
      subst k
      simp [H]
    | succ d ih =>
      have prev := ih (k+1) (by omega)
      let E := fun r : Fin d → Bool =>
        D * (2 * A (k+1) (List.ofFn r) - A k (true :: List.ofFn r) -
          A k (false :: List.ofFn r))
      have localBound : |∑ r, E r| ≤ (2 : ℤ)^d * N := by
        calc
          _ ≤ ∑ r, |E r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Fin d → Bool, (N : ℤ) := by
            apply Finset.sum_le_sum
            intro r _
            exact step k (by omega) (List.ofFn r) (by rw [List.length_ofFn]; omega)
          _ = _ := by simp
      have sumE : (∑ r, E r) = D * (2 * H (k+1) d - H k (d+1)) := by
        dsimp only [H, E]
        rw [split_first d (A k)]
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      rw [sumE] at localBound
      calc
        _ = |2 * (D * (2 ^ d * A m [] - H (k+1) d)) +
              D * (2 * H (k+1) d - H k (d+1))| := by rw [pow_succ]; congr 1; ring
        _ ≤ |2 * (D * (2 ^ d * A m [] - H (k+1) d))| +
              |D * (2 * H (k+1) d - H k (d+1))| := abs_add_le _ _
        _ ≤ 2 * ((d : ℤ) * 2 ^ d * N) + 2 ^ d * N := by
          rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
          exact add_le_add (mul_le_mul_of_nonneg_left prev (by decide)) localBound
        _ ≤ _ := by
          rw [Nat.cast_succ, pow_succ]
          linarith [show (0 : ℤ) ≤ 2 ^ d * N by positivity]
  exact bound m 0 (by omega)

/-- Polynomial time is preserved when the second input arrives in two pieces. -/
def H1 : Prop :=
  ∀ V : List Bool × List Bool → Bool, IsPolyTime V →
    IsPolyTime (fun z : List Bool × List Bool × List Bool => V (z.1, z.2.1 ++ z.2.2))

/-- For each efficient predictor, generate strings on which its signed
agreement with the next bit is small, even with a fixed auxiliary string.
The auxiliary string is independent of the seed. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (P : List Bool × List Bool × List Bool → Bool), IsPolyTime P →
    ∃ (q : Polynomial ℕ) (G : List Bool × ℕ → List Bool), IsPolyTime G ∧
      ∀ x : List Bool,
        let m := p.eval x.length
        let N := q.eval x.length
        let g := fun i => G (List.replicate x.length true, i)
        0 < N ∧ (∀ i < N, (g i).length = m) ∧
        ∀ k < m, ∀ w : List Bool, k + w.length = m →
          |6 * ((m : ℤ) + 1) * (∑ i ∈ Finset.range N,
            if P (x, (g i).take k, w) = (g i)[k]?.getD false then (1 : ℤ) else -1)| ≤ N

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R3.H2 := by
  intro join predict p V hV
  obtain ⟨q, G, hG, good⟩ := predict p _ (join V hV)
  refine ⟨q, G, hG, ?_⟩
  intro x
  let m := p.eval x.length
  let N := q.eval x.length
  let g := fun i => G (List.replicate x.length true, i)
  obtain ⟨hN, len, corr⟩ := good x
  refine ⟨hN, len, ?_⟩
  let A := fun (j : ℕ) (s : List Bool) => ∑ i ∈ Finset.range N,
    if V (x, (g i).take j ++ s) = true then (1 : ℤ) else 0
  let D := 6 * ((m : ℤ) + 1)
  have step : ∀ k < m, ∀ w : List Bool, k + 1 + w.length = m →
      |D * (2 * A (k+1) w - A k (true :: w) - A k (false :: w))| ≤ N := by
    intro k hk w hw
    apply replace_bit N k g (fun s => V (x,s)) w D
    · intro i hi
      exact hk.trans_eq (len i hi).symm
    · intro b
      apply corr k hk (b :: w)
      rw [List.length_cons, Nat.add_comm w.length, ← Nat.add_assoc]
      exact hw
  have h := telescope A m N D step
  have first : (∑ r : Fin m → Bool, A 0 (List.ofFn r)) =
      (N : ℤ) * (Finset.univ.filter fun r : Fin m → Bool => V (x, List.ofFn r) = true).card := by
    rw [← Finset.sum_boole, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    cases hv : V (x, List.ofFn r) <;> simp [A, hv]
  have last : A m [] = ((Finset.range N).filter fun i => V (x, g i) = true).card := by
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i hi
    have l : (g i).length = m := len i (Finset.mem_range.mp hi)
    rw [List.take_of_length_le l.le, List.append_nil]
  rw [first, last, abs_mul, abs_of_pos (show 0 < D by unfold D; positivity)] at h
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (m : ℤ) + 1 by positivity)
  have posN : 0 < N := hN
  change ((m : ℤ) + 1) * (6 * |2 ^ m *
    (((Finset.range N).filter fun i => V (x, g i) = true).card : ℤ) - (N : ℤ) *
    ((Finset.univ.filter fun r : Fin m → Bool => V (x, List.ofFn r) = true).card : ℤ)|) <
    ((m : ℤ) + 1) * (N * (2 : ℤ) ^ m)
  unfold D at h
  linarith only [h, show (0 : ℤ) < 2 ^ m * N by positivity]

end OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R2
