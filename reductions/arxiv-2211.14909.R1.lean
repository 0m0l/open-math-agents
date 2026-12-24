import OMAStatements.S_arxiv_2211_14909
/-!
# Log-convexity from the residual growth counts

The table can be certified by connected growth from the least cell. The
residual count E(n) = P(n+1) − 2P(n) removes the two injective operations
on the top-right cell: extend to its right, or start a new row above it.
These operations have disjoint images and deletion of the new top-right
cell recovers the parent. The residual class has counts 0,2,7,25,90,...
starting with the two-cell output.

Writing D(n) = P(n)P(n+2) − P(n+1)^2 gives the transfer identity
E(n)D(n+1) = 2E(n+1)D(n) + P(n+1)(E(n)E(n+2) − E(n+1)^2).
Thus log-convexity of the residual class from the cutoff suffices.
The original conjecture is discussed in Vuong Bui, arXiv:2211.14909.
-/
namespace OMA.R_arxiv_2211_14909_R1
open OMA.S_arxiv_2211_14909
/-- Fixed polyomino counts in areas 1 through 10, with translation only. -/
def H1 : Prop := ∀ i : Fin 10, P (i.val+1) = [1,2,6,19,63,216,760,2725,9910,36446][i.val]!
/-- Eventual log-convexity of the class left after the two canonical extensions. -/
def H2 : Prop := ∀ k : ℕ, 8 ≤ k →
  let e := fun j => (P (j+1) : ℤ) - 2*(P j : ℤ)
  e (k+1)^2 ≤ e k * e (k+2)

private theorem propagate {a b c d : ℤ} (hb : 0 ≤ b) (he : 0 < b-2*a)
    (hf : 0 < c-2*b) (D : b^2 ≤ a*c)
    (E : (c-2*b)^2 ≤ (b-2*a)*(d-2*c)) : 0 < d-2*c ∧ c^2 ≤ b*d := by
  constructor
  · by_contra! hg
    have := mul_nonpos_of_nonneg_of_nonpos he.le hg
    nlinarith [sq_pos_of_pos hf]
  · have eq : (b-2*a)*(b*d-c^2) = 2*(c-2*b)*(a*c-b^2) +
        b*((b-2*a)*(d-2*c)-(c-2*b)^2) := by ring
    have nn : 0 ≤ (b-2*a)*(b*d-c^2) := by
      rw [eq]
      exact add_nonneg (mul_nonneg (by omega) (sub_nonneg.mpr D)) (mul_nonneg hb (sub_nonneg.mpr E))
    by_contra! neg
    exact (not_lt_of_ge nn) (mul_neg_of_pos_of_neg he (sub_neg.mpr neg))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2211_14909.main := by
  intro small tail n hn
  have table (i : ℕ) (hi : i < 10) := small ⟨i,hi⟩
  have smallD (i : Fin 8) : P (i.val+2)^2 ≤ P (i.val+1)*P (i.val+3) := by
    fin_cases i <;> norm_num [table] 
  by_cases near : n ≤ 9
  · obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
    have d := smallD (⟨j,by omega⟩ : Fin 8)
    rw [show j+2-1=j+1 by omega]
    exact d
  let p := fun i => (P i : ℤ)
  have anchor (i : Fin 10) : p (i.val+1) = ([1,2,6,19,63,216,760,2725,9910,36446][i.val]! : ℕ) := by
    change (P (i.val+1):ℤ) = _
    exact_mod_cast small i
  have init : 0 < p 9-2*p 8 ∧ 0 < p 10-2*p 9 ∧ p 9^2 ≤ p 8*p 10 := by
    have a := anchor 7
    have b := anchor 8
    have c := anchor 9
    norm_num at a b c
    rw [a,b,c]
    norm_num
  have recur (k : ℕ) (h : 8 ≤ k) :
      0 < p (k+1)-2*p k ∧ 0 < p (k+2)-2*p (k+1) ∧ p (k+1)^2 ≤ p k*p (k+2) := by
    induction k,h using Nat.le_induction with
    | base => exact init
    | succ k hk ih =>
      have next := propagate (a:=p k) (b:=p (k+1)) (c:=p (k+2)) (d:=p (k+3))
        (by dsimp only [p]; positivity) ih.1 ih.2.1 ih.2.2 (tail k hk)
      exact ⟨ih.2.1,next⟩
  obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
  have out := (recur j (by omega)).2.2
  change (P (j+1):ℤ)^2 ≤ (P j:ℤ)*(P (j+2):ℤ) at out
  exact_mod_cast out
end OMA.R_arxiv_2211_14909_R1
