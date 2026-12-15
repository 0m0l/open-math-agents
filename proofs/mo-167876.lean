import OMAStatements.S_mo_167876

open Finset
open scoped BigOperators Nat

namespace RookIntegral

theorem triangular_sum (n : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ k ∈ range (n+1), ∑ j ∈ range (k+1), f j k) =
      ∑ j ∈ range (n+1), ∑ k ∈ Icc j n, f j k := by
  calc
    _ = ∑ k ∈ range (n+1), ∑ j ∈ range (n+1), if j≤k then f j k else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter]
      congr 1
      ext j
      have kn := mem_range.mp hk
      simp only [mem_range, mem_filter]
      omega
    _ = ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), if j≤k then f j k else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter]
      congr 1
      ext k
      simp only [mem_filter, mem_range, mem_Icc]
      omega

theorem triangle_shift (j n : ℕ) (hj : j≤n) (f : ℕ → ℤ) :
    (∑ k ∈ Icc j n, f k) = ∑ k ∈ range (n-j+1), f (j+k) := by
  apply sum_bij (fun k _ => k-j)
  · intro k hk
    have bk := mem_Icc.mp hk
    exact mem_range.mpr (by omega)
  · intro a ha b hb heq
    have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    omega
  · intro k hk
    have up := mem_range.mp hk
    refine ⟨j+k,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro k hk
    have hk' := mem_Icc.mp hk
    congr 1
    omega

theorem alternating_choose (m : ℕ) :
    (∑ l ∈ range (m+1), (-1:ℤ)^l * (m.choose l : ℤ)) = 0^m := by
  have binomial := (add_pow (-1:ℤ) 1 m).symm
  simpa only [one_pow,mul_one,neg_add_cancel] using binomial

theorem binomial_factorial (m l : ℕ) (hl : l≤m) :
    (m.choose l : ℤ)^2 * (Nat.factorial l : ℤ) * ((m-l)! : ℤ) =
      (m.choose l : ℤ) * (Nat.factorial m : ℤ) := by
  have h : (m.choose l : ℤ) * (Nat.factorial l : ℤ) * ((m-l)! : ℤ) = (Nat.factorial m : ℤ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  calc
    _ = (m.choose l : ℤ) * ((m.choose l : ℤ) * (Nat.factorial l : ℤ) * ((m-l)! : ℤ)) := by ring
    _ = _ := by rw [h]

theorem combine_signs (j l : ℕ) : (-1:ℤ)^(j+l)*(-1:ℤ)^j = (-1:ℤ)^l := by
  rw [pow_add]
  have up : (-1:ℤ)^j * (-1:ℤ)^j = 1 := by
    rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  calc
    (-1:ℤ)^j * (-1:ℤ)^l * (-1:ℤ)^j = ((-1:ℤ)^j * (-1:ℤ)^j)*(-1:ℤ)^l := by ring
    _ = _ := by rw [up,one_mul]

theorem rook_inversion (n : ℕ) (r : ℕ → ℤ) :
    factorialFunctional n (complementCount n r) = r n := by
  unfold factorialFunctional complementCount
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [triangular_sum]
  have terms (j : ℕ) (hj : j ∈ range (n+1)) :
      (∑ k ∈ Icc j n,
       (-1:ℤ)^k * ((-1:ℤ)^j * r j * ((n-j).choose (k-j) : ℤ)^2 * ((k-j)! : ℤ)) *
          ((n-k)! : ℤ)) = r j * ((n-j)! : ℤ) * (0:ℤ)^(n-j) := by
    have jn : j≤n := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [triangle_shift j n jn]
    conv_rhs => rw [← alternating_choose, Finset.mul_sum]
    apply sum_congr rfl
    intro l hl
    have ln : l≤n-j := Nat.le_of_lt_succ (mem_range.mp hl)
    have jk : j+l-j=l := by omega
    have offset : n-(j+l)=n-j-l := by omega
    rw [jk,offset]
    calc
      _ = ((-1:ℤ)^(j+l)*(-1:ℤ)^j)*r j *
            (((n-j).choose l : ℤ)^2 * (Nat.factorial l : ℤ) * ((n-j-l)! : ℤ)) := by ring
      _ = _ := by rw [combine_signs,binomial_factorial _ _ ln]; ring
  calc
    _ = ∑ j ∈ range (n+1), r j * ((n-j)! : ℤ) * (0:ℤ)^(n-j) := sum_congr rfl terms
    _ = r n := by
      rw [sum_eq_single n]
      · simp
      · intro j hj neq
        have lt : j<n := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hj)) neq
        simp [zero_pow (by omega : n-j≠0)]
      · simp


end RookIntegral

open Set Finset MeasureTheory

namespace RookIntegral

noncomputable section

theorem gamma_moment (m : ℕ) :
    (∫ x in Ioi (0:ℝ), Real.exp (-x)*x^m) = (Nat.factorial m : ℝ) := by
  have h : (0:ℝ) < (m:ℝ)+1 := by positivity
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral h]
  simp only [add_sub_cancel_right, Real.rpow_natCast]

theorem gamma_moment_integrable (m : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x)*x^m) (Ioi 0) := by
  have h : (0:ℝ) < (m:ℝ)+1 := by positivity
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using Real.GammaIntegral_convergent h

theorem integrate_rook (n : ℕ) (q : ℕ → ℤ) :
    (∫ x in Ioi (0:ℝ), rookPolynomial n q x * Real.exp (-x)) =
      (factorialFunctional n q : ℝ) := by
  let coeff (k : ℕ) := (-1 : ℝ)^k * (q k : ℝ)
  have integrable (k : ℕ) : IntegrableOn
      (fun x : ℝ => coeff k * (Real.exp (-x)*x^(n-k))) (Ioi 0) :=
    (gamma_moment_integrable (n-k)).const_mul _
  calc
    _ = ∫ x in Ioi (0:ℝ), ∑ k ∈ range (n+1), coeff k * (Real.exp (-x)*x^(n-k)) := by
      congr 1 with x
      rw [rookPolynomial, sum_mul]
      apply sum_congr rfl
      intro k hk
      dsimp [coeff]
      ring
    _ = ∑ k ∈ range (n+1), coeff k * (Nat.factorial (n-k) : ℝ) := by
      rw [integral_finsetSum _ (fun i _ => integrable i)]
      simp_rw [integral_const_mul, gamma_moment]
    _ = _ := by
      unfold factorialFunctional
      push_cast
      rfl

theorem rook_integral_inversion (n : ℕ) (r : ℕ → ℤ) :
    (∫ x in Ioi (0:ℝ), rookPolynomial n (complementCount n r) x * Real.exp (-x)) =
      (r n : ℝ) := by
  rw [integrate_rook, rook_inversion]

end

end RookIntegral

namespace RookIntegral

theorem support_bounds (n : ℕ) :
    (∀ k > n, (ladder n).clear k = 0) ∧
    (∀ k > n, (ladder n).single k = 0) ∧
    (∀ k > n+1, (ladder n).double k = 0) := by
  induction n with
  | zero =>
    exact ⟨fun k hk => by simp [ladder, Nat.ne_of_gt hk], fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨clear, single, double⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => omega
      | succ j =>
        simp only [ladder, step, shift]
        rw [clear (j+1) (by omega), clear j (by omega),
          single (j+1) (by omega), double (j+1) hk]
    · intro k hk
      cases k with
      | zero => omega
      | succ j =>
        simp only [ladder, step, shift]
        rw [clear j (by omega), single j (by omega)]
    · intro k hk
      cases k with
      | zero => omega
      | succ j =>
        cases j with
        | zero => omega
        | succ l =>
          exact clear l (by omega)

theorem perfect_recurrence (n : ℕ) :
    (ladder (n+2)).clear (n+2) = (ladder (n+1)).clear (n+1) + (ladder n).clear n := by
  obtain ⟨clear, single, _⟩ := support_bounds (n+1)
  change (ladder (n+1)).clear (n+2) + (ladder (n+1)).clear (n+1) +
    2*(ladder (n+1)).single (n+2) + (ladder n).clear n = _
  rw [clear (n+2) (by omega), single (n+2) (by omega)]
  simp

theorem ladder_perfect (n : ℕ) : (ladder n).clear n = shiftedFib n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih ih' =>
    rw [perfect_recurrence, ih, ih', shiftedFib]

end RookIntegral

open Finset

namespace RookIntegral

variable {E A : Type*} [DecidableEq E] [DecidableEq A] [Fintype A]

omit [DecidableEq E] in
theorem mem_intersections (s : Finset E) (f : E → Finset A) (a : A) :
    a ∈ s.inf f ↔ ∀ e ∈ s, a ∈ f e := by
  simp only [← Finset.singleton_subset_iff, Finset.le_inf_iff]

theorem exclude_allowed_edges (allowed : Finset E) (edges : A → Finset E) :
    ((univ.filter fun a => Disjoint allowed (edges a)).card : ℤ) =
      ∑ I ∈ allowed.powerset, (-1 : ℤ)^I.card *
        ((univ.filter fun a => I ⊆ edges a).card : ℤ) := by
  let contains (e : E) := (univ : Finset A).filter fun a => e ∈ edges a
  have included (I : Finset E) :
      I.inf contains = univ.filter fun a => I ⊆ edges a := by
    ext a
    simpa only [mem_intersections, contains, Finset.mem_filter, Finset.mem_univ, true_and] using
      (Finset.subset_iff (s₁ := I) (s₂ := edges a)).symm
  have excluded :
      (allowed.inf fun e => (contains e)ᶜ) =
        univ.filter fun a => Disjoint allowed (edges a) := by
    ext a
    simp [mem_intersections, contains, Finset.disjoint_left]
  simpa only [included, excluded] using inclusion_exclusion_card_inf_compl allowed contains

end RookIntegral

open RookIntegral MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_167876.main := by
  refine ⟨fun _ _ _ _ _ => exclude_allowed_edges, rook_integral_inversion, ?_⟩
  intro n
  rw [rook_integral_inversion, Int.cast_natCast, ladder_perfect]
