import OMAReductions.R_mo_510614_R1

/-!
# Two additional first-row boxes and a uniform second moment

Count permutations whose longest increasing subsequence loses two positions
when the first two letters are removed. The extension count lower-bounds the
sum of the squares of the possible starting values. Its square
is bounded by the product of the two permutation cardinalities.
-/

namespace OMA.R_mo_510614_R1_H2_R1
open OMA.S_mo_510614 MeasureTheory Real Set
open scoped BigOperators

/-- Sort a pair of ranks below the smallest possible starting value. The
resulting two-letter extension together with the order bit records that pair. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let afterTwo := fun perm : Equiv.Perm (Fin (n+2)) => sSup {k : ℕ | ∃ S : Finset (Fin (n+2)),
      IsInc perm S ∧ (∀ i∈S, 2 ≤ i.val) ∧ S.card=k}
    let N := (Finset.univ.filter (fun perm : Equiv.Perm (Fin (n+2)) => afterTwo perm+2=lis perm)).card
    (∑ perm : Equiv.Perm (Fin n), (firstMin perm)^2) ≤ 2*N

/-- Two consecutive first-row additions in Plancherel growth. By RSK the
event count is the inner product of the two standard-tableau dimension
vectors indexed by λ and by λ with two additional first-row cells. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let afterTwo := fun perm : Equiv.Perm (Fin (n+2)) => sSup {k : ℕ | ∃ S : Finset (Fin (n+2)),
      IsInc perm S ∧ (∀ i∈S, 2 ≤ i.val) ∧ S.card=k}
    let N := (Finset.univ.filter (fun perm : Equiv.Perm (Fin (n+2)) => afterTwo perm+2=lis perm)).card
    N^2 ≤ n.factorial*(n+2).factorial

theorem main : H1 → H2 → OMA.R_mo_510614_R1.H2 := by
  classical
  intro h₁ h₂
  refine ⟨fun t : ℝ => 7/(1+t^2),?_,?_⟩
  · simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (7:ℝ)
  intro n t
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,Real.sqrt_zero,div_zero,Ioo_self,indicator_empty,
      Finset.sum_const_zero,zero_div]
    positivity
  let afterTwo := fun perm : Equiv.Perm (Fin (n+2)) => sSup {k : ℕ | ∃ S : Finset (Fin (n+2)),
    IsInc perm S ∧ (∀ i∈S, 2 ≤ i.val) ∧ S.card=k}
  let N := (Finset.univ.filter (fun perm : Equiv.Perm (Fin (n+2)) => afterTwo perm+2=lis perm)).card
  have hsum : (∑ perm : Equiv.Perm (Fin n), ((firstMin perm : ℝ)^2)) ≤ 2*(N:ℝ) := by
    exact_mod_cast h₁ n
  have fac : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have sz : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn' : (0:ℝ)<n := lt_of_lt_of_le zero_lt_one sz
  have hcard : (N:ℝ)^2 ≤ (n.factorial:ℝ)*((n:ℝ)+2)*(n+1)*(n.factorial:ℝ) := by
    have h : N^2 ≤ n.factorial*(n+2).factorial := h₂ n
    rw [Nat.factorial_succ,Nat.factorial_succ] at h
    exact_mod_cast (show N^2≤n.factorial*(n+2)*(n+1)*n.factorial by simpa only [Nat.mul_assoc] using h)
  have inc : ((n:ℝ)+2)*(n+1)≤(3*n)^2 := by
    have t1 : (n:ℝ)+2≤3*n := by linarith
    have t2 : (n:ℝ)+1≤3*n := by linarith
    simpa only [pow_two] using mul_le_mul t1 t2 (by positivity) (by positivity)
  have nc : (N:ℝ)≤3*(n:ℝ)*n.factorial := by
    by_contra! bad
    have p := mul_self_lt_mul_self (show 0≤3*(n:ℝ)*n.factorial by positivity) bad
    have e := mul_le_mul_of_nonneg_right inc (sq_nonneg (n.factorial:ℝ))
    nlinarith only [p,hcard,e]
  let X := fun perm : Equiv.Perm (Fin n) => (firstMin perm : ℝ)/sqrt n
  let W := fun perm : Equiv.Perm (Fin n) => (Ioo 0 (X perm)).indicator (fun _ => (1:ℝ)) t
  have w_one (perm : Equiv.Perm (Fin n)) : W perm ≤ 1 := by
    by_cases h : t∈Ioo 0 (X perm) <;> simp [W,h]
  have w_two (perm : Equiv.Perm (Fin n)) : t^2*W perm ≤ (X perm)^2 := by
    by_cases h : t∈Ioo 0 (X perm)
    · simp only [W,indicator_of_mem h,mul_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2.le) (show 0≤X perm+t by linarith [h.1,h.2])]
    · simp only [W,indicator_of_notMem h,mul_zero];exact sq_nonneg _
  have total₁ : (∑ perm, W perm) ≤ (n.factorial:ℝ) := by
    simpa [Fintype.card_perm] using (Finset.sum_le_sum (fun perm (_ : perm∈Finset.univ) => w_one perm))
  have total₂ : t^2*(∑ perm, W perm) ≤ 6*(n.factorial:ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun perm _ => w_two perm)).trans ?_
    simp only [X,div_pow,Real.sq_sqrt hn'.le,←Finset.sum_div]
    apply (div_le_iff₀ hn').mpr
    linarith only [hsum,nc]
  change (∑ perm, W perm)/(n.factorial:ℝ) ≤ 7/(1+t^2)
  apply (div_le_div_iff₀ fac (by positivity)).mpr
  linarith only [total₁,total₂]

end OMA.R_mo_510614_R1_H2_R1
