import OMAReductions.R_OeisA219838_conjecture_3_R1

-- Reduction OeisA219838.conjecture_3.R1.H1.R2 of step OeisA219838.conjecture_3.R1.H1
-- Credit: @NotAnonymous33

namespace OMA.R_OeisA219838_conjecture_3_R1_H1_R2

/-
Use the first half of the row F(x) = x(n-x)+1, restricted to quadratic
nonresidues modulo 7. The shallow test asks that the sixth power of
the least prime factor exceed F(x). The deeper test uses its cube.

A composite passing the deeper test is a product p*q of two primes,
p ≤ q < p². Their quadratic characters modulo 7 are opposite, so they
are distinct. Moreover 4pq + (n-2x)² = n²+4. Different x in the half
row give different prime pairs. This lets the upper estimate run over
a bilinear sum with a square constraint, without a primality test on F.

The two remaining estimates compare counts to the same shallow sieve.
The lower estimate must be strict. The one-third threshold is a proposed
separation of the counts, not an asymptotic assumption on the local
density of a particular row.
-/

open Finset
open scoped Classical


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA219838.conjecture_3.R1.H1.R1.lean#L18-L24 (via LTS Wiki)
lemma quotient_sq_sub_one (z : ℕ) (hz : 1 < z) :
    (z ^ 2 - 1) / (z - 1) = z + 1 := by
  have hzm1 : z - 1 + 1 = z := Nat.sub_add_cancel (by omega)
  have hprod : (z - 1) * (z + 1) + 1 = z ^ 2 := by nlinarith [hzm1]
  have hnum : z ^ 2 - 1 = (z - 1) * (z + 1) := by omega
  rw [hnum]
  exact Nat.mul_div_cancel_left _ (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

private lemma opposite (p q : ℕ) :
    let neg := fun u : ℕ => u%7 = 3 ∨ u%7 = 5 ∨ u%7 = 6
    p*q % 7 = 3 ∨ p*q % 7 = 5 ∨ p*q % 7 = 6 →
    (neg p ↔ ¬ neg q) := by
  intro neg
  have tab : ∀ a b : Fin 7, a.val*b.val % 7 = 3 ∨ a.val*b.val % 7 = 5 ∨
      a.val*b.val % 7 = 6 →
      ((a.val = 3 ∨ a.val = 5 ∨ a.val = 6) ↔ ¬ (b.val = 3 ∨ b.val = 5 ∨ b.val = 6)) := by
    decide +kernel
  intro h
  apply tab ⟨p%7,Nat.mod_lt _ (by decide)⟩ ⟨q%7,Nat.mod_lt _ (by decide)⟩
  rw [Nat.mul_mod p q 7] at h
  exact h

private lemma discriminant (n x : ℕ) (hx : x ≤ n/2) :
    4 * (x*(n-x)+1) + (n-2*x)^2 = n^2 + 4 := by
  have b : n-2*x+2*x = n := by omega
  have e : n-x = (n-2*x)+x := by omega
  rw [e]
  nlinarith only [congrArg (fun t : ℕ => t^2) b]

private lemma half_injective (n x y : ℕ) (hx : x ≤ n/2) (hy : y ≤ n/2)
    (e : x*(n-x)+1 = y*(n-y)+1) : x = y := by
  have a := discriminant n x hx
  have b := discriminant n y hy
  rw [e] at a
  have sq : (n-2*x)^2 = (n-2*y)^2 := by omega
  have same : n-2*x = n-2*y := by nlinarith
  omega

private lemma deep_composite_count (n : ℕ) (hn : 4 ≤ n)
    (bad : ∀ x ∈ Icc 1 (n/2), ¬ (x*(n-x)+1).Prime) :
    let F := fun x : ℕ => x*(n-x)+1
    let neg := fun u : ℕ => u%7 = 3 ∨ u%7 = 5 ∨ u%7 = 6
    let D := (Icc 1 (n/2)).filter fun x => neg (F x) ∧ F x < (F x).minFac ^ 3
    let B := (Icc 2 n ×ˢ Icc 2 (n^2)).filter fun w : ℕ × ℕ =>
      w.1.Prime ∧ w.2.Prime ∧ w.1 < w.2 ∧ w.2 < w.1^2 ∧
      (neg w.1 ↔ ¬ neg w.2) ∧ (∃ k : ℕ, 4 * (w.1*w.2) + k^2 = n^2 + 4)
    D.card ≤ B.card := by
  intro F neg D B
  let factor := fun x : ℕ => ((F x).minFac, F x / (F x).minFac)
  have value (x : ℕ) : (factor x).1 * (factor x).2 = F x :=
    Nat.mul_div_cancel' (Nat.minFac_dvd _)
  apply card_le_card_of_injOn factor
  · intro x hx
    obtain ⟨row,res,deep⟩ := mem_filter.mp hx
    obtain ⟨low,high⟩ := mem_Icc.mp row
    have positive : 1 < F x := by
      have h := Nat.mul_pos (by omega : 0 < x) (by omega : 0 < n-x)
      unfold F
      omega
    have pp : (F x).minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨q,qp,le,eq⟩ := semiprime_of_rough_composite positive (bad x row) deep
    let p := (F x).minFac
    have fact : F x = p*q := eq
    have par : (neg p ↔ ¬ neg q) := by
      apply opposite p q
      rw [← fact]
      exact res
    have lt : p < q := by
      refine lt_of_le_of_ne le ?_
      intro h
      rw [h] at par
      by_cases g : neg q
      · exact (par.mp g) g
      · exact g (par.mpr g)
    have ppos : 0 < p := pp.pos
    have top : q < p^2 := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
      rw [← fact, ← pow_succ']
      exact deep
    have representation : 4*(p*q) + (n-2*x)^2 = n^2+4 := by
      rw [← fact]
      exact discriminant n x high
    have upperP : p ≤ n := by
      by_contra! big
      nlinarith [Nat.mul_le_mul (show n+1 ≤ p by omega) (show n+1 ≤ q by omega),
        Nat.zero_le ((n-2*x)^2)]
    have upperQ : q ≤ n^2 := le_trans top.le (Nat.pow_le_pow_left upperP 2)
    have pair : factor x = (p,q) := by
      change (p,F x / p) = (p,q)
      rw [fact, Nat.mul_div_cancel_left _ ppos]
    rw [pair]
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨pp.two_le,upperP⟩,mem_Icc.mpr ⟨qp.two_le,upperQ⟩⟩,
      pp,qp,lt,top,par,n-2*x,representation⟩
  · intro x hx y hy e
    apply half_injective n x y (mem_Icc.mp (mem_filter.mp hx).1).2
      (mem_Icc.mp (mem_filter.mp hy).1).2
    exact (value x).symm.trans ((congrArg (fun w : ℕ × ℕ => w.1*w.2) e).trans (value y))

-- A lower estimate involving only the two least-factor cutoffs.
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  let F := fun x : ℕ => x * (n-x) + 1
  let neg := fun u : ℕ => u%7 = 3 ∨ u%7 = 5 ∨ u%7 = 6
  let S := (Icc 1 (n/2)).filter fun x => neg (F x) ∧ F x < (F x).minFac ^ 6
  let D := (Icc 1 (n/2)).filter fun x => neg (F x) ∧ F x < (F x).minFac ^ 3
  S.card < 3 * D.card

-- An upper estimate on prime pairs of opposite character in a square equation.
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  let F := fun x : ℕ => x * (n-x) + 1
  let neg := fun u : ℕ => u%7 = 3 ∨ u%7 = 5 ∨ u%7 = 6
  let S := (Icc 1 (n/2)).filter fun x => neg (F x) ∧ F x < (F x).minFac ^ 6
  let B := (Icc 2 n ×ˢ Icc 2 (n^2)).filter fun w : ℕ × ℕ =>
    w.1.Prime ∧ w.2.Prime ∧ w.1 < w.2 ∧ w.2 < w.1^2 ∧
    (neg w.1 ↔ ¬ neg w.2) ∧ (∃ k : ℕ, 4 * (w.1*w.2) + k^2 = n^2 + 4)
  3 * B.card ≤ S.card

theorem main : H1 → H2 → OMA.R_OeisA219838_conjecture_3_R1.H1 := by
  rintro ⟨L,lower⟩ ⟨U,upper⟩
  refine ⟨max 4 (max L U), ?_⟩
  intro n hn
  have low := lower n (by omega)
  have high := upper n (by omega)
  by_contra miss
  have bad : ∀ x ∈ Icc 1 (n/2), ¬ (x*(n-x)+1).Prime := by
    intro x hx prime
    obtain ⟨a,b⟩ := mem_Icc.mp hx
    have ht : 1 < x*(n-x) :=
      lt_of_lt_of_le (by omega : 1 < n-x) (Nat.le_mul_of_pos_left _ (by omega))
    apply miss
    refine ⟨x,n-x,by omega,by omega,by omega,?_⟩
    rw [quotient_sq_sub_one _ ht]
    exact prime
  have count := deep_composite_count n (by omega) bad
  dsimp only at low high count
  omega

end OMA.R_OeisA219838_conjecture_3_R1_H1_R2
