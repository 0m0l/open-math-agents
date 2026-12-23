import OMAReductions.R_arxiv_2606_27606_R1

open Finset

private theorem shiftSum (N a : ℕ) (g x : ℕ → ℝ) (cut : ∀ n, N < n → x n = 0) :
    (∑ b ∈ Icc 1 N, g b * x (a+b)^2) =
    ∑ b ∈ Icc 1 N, (if a < b then g (b-a) else 0) * x b^2 := by
  simp only [ite_mul,zero_mul,← sum_filter]
  rw [← sum_filter_of_ne (p := fun b => a+b ≤ N) (s := Icc 1 N)
    (f := fun b => g b * x (a+b)^2) (by
      intro b _ h
      by_contra! h'
      simp [cut _ h'] at h)]
  refine sum_bij' (fun b _ => a+b) (fun b _ => b-a) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b _
    omega
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b _
    simp

theorem OMA.solution : OMA.R_arxiv_2606_27606_R1.H2 := by
  intro N x F G cut hf hg ident s
  let T (a b : ℕ) := Real.sqrt (F a b * G a b) * x a * x b * x (a+b)
  have pair : (∑ a ∈ s, ∑ b ∈ s, (Real.sqrt (F a b * G a b) + Real.sqrt (F b a * G b a)) *
        x a * x b * x (a+b)) = 2 * ∑ a ∈ s, ∑ b ∈ s, T a b := by
    have swap : (∑ a ∈ s, ∑ b ∈ s, T b a) = ∑ a ∈ s, ∑ b ∈ s, T a b := sum_comm
    rw [two_mul, ← swap]
    conv_rhs => lhs; rw [swap]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    unfold T
    rw [Nat.add_comm b a]
    ring
  rw [pair,mul_sum,← sum_add_distrib,mul_sum (a := (2:ℝ)) (f := x),sum_mul]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = x a * ((∑ b ∈ s, F a b * x b^2) + ∑ b ∈ s, G a b * x (a+b)^2) := by
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun b _ => ?_
      unfold T
      rw [Real.sqrt_mul (hf _ _)]
      ring_nf
      simp only [Real.sq_sqrt (hf _ _),Real.sq_sqrt (hg _ _)]
      ring
    _ = _ := by
      rw [shiftSum N a (G a) x cut,← sum_add_distrib,mul_sum,mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [← add_mul,ident]
      ring
