import OMAStatements.S_mo_414884

open OMA.S_mo_414884
open scoped DirectSum BigOperators

namespace OMA.P_mo_414884

variable {V : ℕ × ℤ → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]

private theorem raises_mul {S T : Operator V} {i k : ℕ} {j l : ℤ}
    (hS : Raises V S i j) (hT : Raises V T k l) :
    Raises V (S * T) (i + k) (j + l) := by
  intro b x
  obtain ⟨y, hy⟩ := hT b x
  obtain ⟨z, hz⟩ := hS (shift b k l) y
  have he : shift (shift b k l) i j = shift b (i + k) (j + l) := by
    simp [shift, add_comm, add_left_comm]
  rw [← he]
  exact ⟨z, by rw [Module.End.mul_apply, hy, hz]⟩

private theorem raises_sum {ι : Type} (s : Finset ι) (F : ι → Operator V) {i : ℕ} {j : ℤ}
    (hF : ∀ a ∈ s, Raises V (F a) i j) :
    Raises V (∑ a ∈ s, F a) i j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro b x
    exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    intro b x
    obtain ⟨y, hy⟩ := hF a (Finset.mem_insert_self a s) b x
    obtain ⟨z, hz⟩ := ih (fun c hc => hF c (Finset.mem_insert_of_mem hc)) b x
    exact ⟨y + z, by rw [Finset.sum_insert ha]; simp only [LinearMap.add_apply, hy, hz, map_add]⟩

private theorem raises_coeff_mul_self (P : Polynomial (Operator V))
    (hP : ∀ i : ℕ, Raises V (P.coeff i) i (1 - (i : ℤ))) (n : ℕ) :
    Raises V ((P * P).coeff n) n (2 - (n : ℤ)) := by
  rw [Polynomial.coeff_mul]
  apply raises_sum
  intro p hp
  have he : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hi : (1 - (p.1 : ℤ)) + (1 - (p.2 : ℤ)) = 2 - (n : ℤ) := by
    omega
  simpa only [he, hi] using raises_mul (hP p.1) (hP p.2)

private theorem total_eq_sum (P : Polynomial (Operator V)) :
    total V P = ∑ i ∈ P.support, P.coeff i := by
  simp [total, Polynomial.eval_eq_sum, Polynomial.sum_def]

private theorem eq_zero_of_total_eq_zero (Q : Polynomial (Operator V)) (w : ℤ)
    (hQ : ∀ i : ℕ, Raises V (Q.coeff i) i (w - (i : ℤ))) (h : total V Q = 0) :
    Q = 0 := by
  classical
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  by_cases hn : n ∈ Q.support
  · apply DirectSum.linearMap_ext
    intro b
    apply LinearMap.ext
    intro x
    let u := DirectSum.lof ℝ _ V b x
    let v := shift b n (w - (n : ℤ))
    let proj := DirectSum.component ℝ _ V v
    obtain ⟨y, hy⟩ := hQ n b x
    change Q.coeff n u = 0
    change Q.coeff n u = DirectSum.lof ℝ _ V v y at hy
    have hz := congrArg (fun T : Operator V => proj (T u)) h
    rw [total_eq_sum] at hz
    change proj ((∑ i ∈ Q.support, Q.coeff i) u) = proj ((0 : Operator V) u) at hz
    simp only [LinearMap.sum_apply, map_sum, LinearMap.zero_apply, map_zero] at hz
    have hs : (∑ i ∈ Q.support, proj (Q.coeff i u)) = proj (Q.coeff n u) := by
      refine Finset.sum_eq_single_of_mem n hn ?_
      intro i _ hi
      obtain ⟨z, hzi⟩ := hQ i b x
      change Q.coeff i u = DirectSum.lof ℝ _ V (shift b i (w - (i : ℤ))) z at hzi
      have hdeg : shift b i (w - (i : ℤ)) ≠ v := by
        intro he
        have hfst := congrArg Prod.fst he
        exact hi (Nat.add_left_cancel hfst)
      rw [hzi]
      change DirectSum.component ℝ _ V v
        (DirectSum.lof ℝ _ V (shift b i (w - (i : ℤ))) z) = 0
      simp [DirectSum.component.of, hdeg]
    rw [hs, hy] at hz
    have hy0 : y = 0 := by
      simpa [proj] using hz
    rw [hy, hy0, map_zero]
  · exact Polynomial.notMem_support_iff.mp hn

private theorem total_mul (P Q : Polynomial (Operator V)) :
    total V (P * Q) = total V P * total V Q := by
  unfold total Polynomial.eval
  exact Polynomial.eval₂_mul_noncomm _ _ (fun _ => Commute.one_right _)

private theorem coeff_sq_zero (P : Polynomial (Operator V)) :
    (P * P).coeff 0 = P.coeff 0 * P.coeff 0 := by
  simp [Polynomial.coeff_mul]

private theorem coeff_sq_one (P : Polynomial (Operator V)) :
    (P * P).coeff 1 = P.coeff 0 * P.coeff 1 + P.coeff 1 * P.coeff 0 := by
  rw [Polynomial.coeff_mul]
  simp [Finset.Nat.sum_antidiagonal_succ (n := 0)]

private theorem coeff_sq_two (P : Polynomial (Operator V)) :
    (P * P).coeff 2 = P.coeff 0 * P.coeff 2 + P.coeff 2 * P.coeff 0 +
      P.coeff 1 * P.coeff 1 := by
  rw [Polynomial.coeff_mul]
  simp only [Finset.Nat.sum_antidiagonal_succ (n := 1),
    Finset.Nat.sum_antidiagonal_succ (n := 0), Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  ac_rfl

private theorem coeff_sq_three (P : Polynomial (Operator V)) :
    (P * P).coeff 3 = P.coeff 0 * P.coeff 3 + P.coeff 3 * P.coeff 0 +
      (P.coeff 1 * P.coeff 2 + P.coeff 2 * P.coeff 1) := by
  rw [Polynomial.coeff_mul]
  simp only [Finset.Nat.sum_antidiagonal_succ (n := 2),
    Finset.Nat.sum_antidiagonal_succ (n := 1), Finset.Nat.sum_antidiagonal_succ (n := 0),
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  ac_rfl

private theorem coeff_sq_higher (P : Polynomial (Operator V)) (n : ℕ) :
    (P * P).coeff (n + 4) = P.coeff 0 * P.coeff (n + 4) + P.coeff (n + 4) * P.coeff 0 +
      (P.coeff 1 * P.coeff (n + 3) + P.coeff (n + 3) * P.coeff 1) +
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, P.coeff (p.1 + 2) * P.coeff (p.2 + 2)) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ (n := n + 3),
    Finset.Nat.sum_antidiagonal_succ (n := n + 2),
    Finset.Nat.sum_antidiagonal_succ' (n := n + 1),
    Finset.Nat.sum_antidiagonal_succ' (n := n)]
  change P.coeff 0 * P.coeff (n + 4) +
    (P.coeff 1 * P.coeff (n + 3) +
      (P.coeff (n + 4) * P.coeff 0 +
        (P.coeff (n + 3) * P.coeff 1 +
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, P.coeff (p.1 + 2) * P.coeff (p.2 + 2)))) = _
  ac_rfl

theorem mul_self_eq_zero_iff (P : Polynomial (Operator V))
    (hP : ∀ i : ℕ, Raises V (P.coeff i) i (1 - (i : ℤ))) :
    total V P * total V P = 0 ↔ ComponentEquations V P := by
  rw [← total_mul]
  have hs : total V (P * P) = 0 ↔ P * P = 0 := by
    refine ⟨eq_zero_of_total_eq_zero (P * P) 2 (raises_coeff_mul_self P hP), ?_⟩
    intro h
    simp [h, total]
  rw [hs]
  unfold ComponentEquations
  simp only [← coeff_sq_zero, ← coeff_sq_one, ← coeff_sq_two, ← coeff_sq_three, ← coeff_sq_higher]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h0, h1, h2, h3, h4⟩
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | n + 4 => exact h4 n

end OMA.P_mo_414884

theorem OMA.solution : type_of% @OMA.S_mo_414884.main := by
  intro V _ _ P hP
  exact OMA.P_mo_414884.mul_self_eq_zero_iff P hP
