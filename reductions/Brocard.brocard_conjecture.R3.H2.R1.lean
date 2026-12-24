import OMAReductions.R_Brocard_brocard_conjecture_R3

-- Credit: @ledester
/- Count starts of windows in the fixed box (p²,p²+4p]. The weight for
a pair is the length of the intersection of its two start intervals. -/
namespace OMA.R_Brocard_brocard_conjecture_R3_H2_R1
open Finset

/-- Lower bound on the trapezoidally weighted prime mass. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 70500000000000 ≤ p →
  29*(p:ℝ)^2 ≤ 10 * ∑ r ∈ (Ioc (p^2) (p^2+4*p)).filter Nat.Prime,
    ((min p (r-p^2) - (r-(p^2+3*p)) : ℕ) : ℝ) * Real.log r

/-- Upper bound on the log-weighted ordered pair correlation, including the diagonal. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 70500000000000 ≤ p →
  5 * (∑ r ∈ (Ioc (p^2) (p^2+4*p)).filter Nat.Prime,
    ∑ s ∈ (Ioc (p^2) (p^2+4*p)).filter Nat.Prime,
      ((min (min p (r-p^2)) (s-p^2) - max (r-(p^2+3*p)) (s-(p^2+3*p)) : ℕ) : ℝ)
        * (Real.log r * Real.log s)) < 47*(p:ℝ)^3

section Proof

private theorem box (p j : ℕ) (hj : j ∈ range p) :
    (∑ r ∈ (Ioc (p^2+j) (p^2+j+3*p)).filter Nat.Prime, Real.log r) =
    ∑ r ∈ (Ioc (p^2) (p^2+4*p)).filter Nat.Prime,
      if p^2+j < r ∧ r ≤ p^2+j+3*p then Real.log r else 0 := by
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext r
  simp only [mem_filter,mem_Ioc]
  have := mem_range.mp hj
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    exact ⟨⟨⟨by omega,by omega⟩,h⟩,a,b⟩
  · exact fun h => ⟨h.2,h.1.2⟩

private theorem overlap (p r s : ℕ) (x y : ℝ) :
    (∑ j ∈ range p, (if p^2+j < r ∧ r ≤ p^2+j+3*p then x else 0) *
      (if p^2+j < s ∧ s ≤ p^2+j+3*p then y else 0)) =
      ((min (min p (r-p^2)) (s-p^2) - max (r-(p^2+3*p)) (s-(p^2+3*p)) : ℕ) : ℝ)
        * (x*y) := by
  have e : ((range p).filter fun j => (p^2+j < r ∧ r ≤ p^2+j+3*p) ∧
      (p^2+j < s ∧ s ≤ p^2+j+3*p)) =
      Ico (max (r-(p^2+3*p)) (s-(p^2+3*p))) (min (min p (r-p^2)) (s-p^2)) := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  trans ∑ j ∈ range p, if (p^2+j < r ∧ r ≤ p^2+j+3*p) ∧
      (p^2+j < s ∧ s ≤ p^2+j+3*p) then x*y else 0
  · apply sum_congr rfl
    intro j _
    by_cases hr : p^2+j < r ∧ r ≤ p^2+j+3*p <;>
      by_cases hs : p^2+j < s ∧ s ≤ p^2+j+3*p <;> simp [hr,hs]
  rw [← sum_filter,e,sum_const,Nat.card_Ico,nsmul_eq_mul]

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R3.H2 := by
  intro lower upper p hp big
  let P := (Ioc (p^2) (p^2+4*p)).filter Nat.Prime
  let f := fun j r : ℕ => if p^2+j < r ∧ r ≤ p^2+j+3*p then Real.log r else 0
  let W := fun j => ∑ r ∈ P, f j r
  have first : 29*(p:ℝ)^2 ≤ 10 * ∑ j ∈ range p, W j := by
    unfold W
    rw [sum_comm]
    refine (lower p hp big).trans_eq ?_
    congr 1
    apply sum_congr rfl
    intro r _
    have e := overlap p r r (Real.log r) 1
    simp only [min_assoc,min_self,max_self,mul_one] at e
    refine e.symm.trans (sum_congr rfl ?_)
    intro j _
    unfold f
    split <;> simp
  have second : 5 * (∑ j ∈ range p, (W j)^2) < 47*(p:ℝ)^3 := by
    unfold W
    simp only [pow_two,sum_mul_sum]
    rw [sum_comm]
    refine lt_of_eq_of_lt ?_ (upper p hp big)
    congr 1
    apply sum_congr rfl
    intro r _
    rw [sum_comm]
    exact sum_congr rfl fun s _ => overlap p r s _ _
  have ew : ∀ j ∈ range p,
      ((∑ r ∈ (Ioc (p^2+j) (p^2+j+3*p)).filter Nat.Prime, Real.log r)
        - 3*(p:ℝ))^2 = (W j)^2 - (6*(p:ℝ))*W j + 9*(p:ℝ)^2 := by
    intro j hj
    rw [box p j hj]
    change (W j - 3*(p:ℝ))^2 = _
    ring
  rw [sum_congr rfl ew,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,
    card_range,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left first (Nat.cast_nonneg p : (0:ℝ) ≤ p)]

end Proof
end OMA.R_Brocard_brocard_conjecture_R3_H2_R1

