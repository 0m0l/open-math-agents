import OMAStatements.S_oeis_a269270
open OMA.S_oeis_a269270 PowerSeries
lemma e (k : ℕ) : ∀ x, count k x 0 = 3^k := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => intro x; rw [count]; fin_cases x <;> norm_num [colors,ih,pow_succ] <;> (try split_ifs) <;> omega
lemma s (k : ℕ) : ∀ x, count (k+1) x 1=(k+1)*3^k := by
  induction k with
  | zero => intro x; fin_cases x <;> decide
  | succ k ih => intro x; rw [count]; fin_cases x <;> norm_num [colors,e,ih,pow_succ] <;> (try split_ifs) <;> first | omega | ring
lemma f (n : ℕ) : a (n+1)=9^n*(8*n+4) := by
  simp only [a,colors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,s,Nat.add_zero]
  rw [pow_mul]; norm_num; ring
lemma r (n : ℕ) : a (n+3)+81*a (n+1)=18*a (n+2) := by
  rw [f (n+2),f n,f (n+1)]; simp only [pow_succ]; ring
lemma q (g : ℕ → ℚ) (h₀ : g 0=0) (h₁ : g 1=4) (h₂ : g 2=108)
    (hrec : ∀ j, g (j+3)+81*g (j+1)=18*g (j+2)) :
    (1-9*X)^2*(PowerSeries.mk g)=4*X*(1+9*X) := by
  have h : PowerSeries.mk g-C (18:ℚ)*(PowerSeries.mk g*X)+C (81:ℚ)*((PowerSeries.mk g*X)*X) =
      C (4:ℚ)*X + C (36:ℚ)*X^2 := by
    ext k
    by_cases hk : k ≤ 2
    · interval_cases k <;> norm_num [coeff_C_mul,coeff_succ_mul_X,coeff_X,coeff_X_pow,coeff_zero_eq_constantCoeff,h₀,h₁,h₂]
    · obtain ⟨j,rfl⟩ : ∃ j, k=j+3 := ⟨k-3,by omega⟩
      simp [coeff_C_mul,coeff_succ_mul_X,coeff_X_pow]
      linarith [hrec j]
  simp only [map_ofNat] at h
  linear_combination h
theorem OMA.solution : type_of% @OMA.S_oeis_a269270.main :=
  ⟨r,q _ rfl (by exact_mod_cast f 0) (by exact_mod_cast f 1) fun j => by exact_mod_cast r j,f⟩
