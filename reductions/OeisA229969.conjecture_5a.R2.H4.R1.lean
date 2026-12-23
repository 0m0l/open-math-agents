import OMAReductions.R_OeisA229969_conjecture_5a_R2
import Mathlib

-- Credit: @Falcury

/-
Split the comparison of the actual prime counts into two upper sieve
estimates and one joint lower estimate. Index the primes 5 ≤ p ≤ n by
i = p-1 so that the local residue ring is finite even outside the product.
The omitted primes 2 and 3 never divide 6y-1 or 6z-1.

The local joint density is at least a third of the product of the
marginals, uniformly in n and in the cutoff. The local ratio loses at
most (p-2)^2/(p(p-4)). The product over *all odd numbers* 5 through M
telescopes to 3(M-2)/M. No distribution of prime values is assumed in
this calculation. The three estimates on actual counts remain open.
-/

namespace OMA.R_OeisA229969_conjecture_5a_R2_H4_R1

open Finset

/-- Upper estimate for the two linear forms. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 1005 < n → n ∉ ({1006, 1076, 1426, 1436, 1496, 2266, 3316} : Finset ℕ) →
    let X := Ico 1 (n - 6)
    let P := (range n).filter fun i => 4 ≤ i ∧ (i+1).Prime
    let L := fun i : ℕ =>
      let s : ZMod (i+1) := ↑(n - 6)
      (univ.filter fun x : ZMod (i+1) => (6 * x ≠ 1 ∧ 6 * (s - x) ≠ 1)).card
    (X.filter fun y => (6 * y - 1).Prime ∧ (6 * (n - 6 - y) - 1).Prime).card *
      (∏ i ∈ P, (i+1)) ≤ K * X.card * (∏ i ∈ P, L i)

/-- Upper estimate for the quadratic. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 1005 < n → n ∉ ({1006, 1076, 1426, 1436, 1496, 2266, 3316} : Finset ℕ) →
    let X := Ico 1 (n - 6)
    let P := (range n).filter fun i => 4 ≤ i ∧ (i+1).Prime
    let L := fun i : ℕ =>
      let s : ZMod (i+1) := ↑(n - 6)
      (univ.filter fun x : ZMod (i+1) => x * (s - x) ≠ 1).card
    (X.filter fun y => (y * (n - 6 - y) - 1).Prime).card *
      (∏ i ∈ P, (i+1)) ≤ K * X.card * (∏ i ∈ P, L i)

/-- Lower estimate for all three forms together. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 1005 < n → n ∉ ({1006, 1076, 1426, 1436, 1496, 2266, 3316} : Finset ℕ) →
    let X := Ico 1 (n - 6)
    let P := (range n).filter fun i => 4 ≤ i ∧ (i+1).Prime
    let L := fun i : ℕ =>
      let s : ZMod (i+1) := ↑(n - 6)
      (univ.filter fun x : ZMod (i+1) => (6 * x ≠ 1 ∧ 6 * (s - x) ≠ 1) ∧ x * (s - x) ≠ 1).card
    X.card * (∏ i ∈ P, L i) ≤ K *
      ((X.filter fun y => (6 * y - 1).Prime ∧ (6 * (n - 6 - y) - 1).Prime) ∩
       (X.filter fun y => (y * (n - 6 - y) - 1).Prime)).card * (∏ i ∈ P, (i+1))

theorem few_linear {p : ℕ} [Fact p.Prime] (s : ZMod p) :
    p ≤ (univ.filter fun x : ZMod p => (6*x ≠ 1 ∧ 6*(s-x) ≠ 1)).card + 2 := by
  let A := univ.filter fun x : ZMod p => 6*x = 1
  let B := univ.filter fun x : ZMod p => 6*(s-x) = 1
  have uniq : ∀ a b : ZMod p, 6*a = 1 → 6*b = 1 → a = b := by
    intro a b ha hb
    calc
      a = a * (6*b) := by rw [hb, mul_one]
      _ = 6*a*b := by ring
      _ = b := by rw [ha, one_mul]
  have aa : A.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    uniq a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have bb : B.card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    exact sub_right_inj.mp (uniq (s-a) (s-b) (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have ss : (univ.filter fun x : ZMod p => ¬ (6*x ≠ 1 ∧ 6*(s-x) ≠ 1)) ⊆ A ∪ B := by
    intro x hx
    simp [A,B] at hx ⊢
    tauto
  have small := (card_le_card ss).trans (card_union_le _ _)
  have h := card_filter_add_card_filter_not (s := univ)
    (fun x : ZMod p => (6*x ≠ 1 ∧ 6*(s-x) ≠ 1))
  rw [card_univ, ZMod.card] at h
  omega

theorem few_quadratic {p : ℕ} [Fact p.Prime] (s : ZMod p) :
    p ≤ (univ.filter fun x : ZMod p => x*(s-x) ≠ 1).card + 2 := by
  have small : (univ.filter fun x : ZMod p => ¬ x*(s-x) ≠ 1).card ≤ 2 := by
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
    simp only [mem_filter, mem_univ, true_and, not_not] at ha hb hc
    have eq1 : s-a-b = 0 := (mul_eq_zero.mp
      (show (a-b)*(s-a-b) = 0 by linear_combination ha - hb)).resolve_left (sub_ne_zero.mpr hab)
    have eq2 : s-a-c = 0 := (mul_eq_zero.mp
      (show (a-c)*(s-a-c) = 0 by linear_combination ha - hc)).resolve_left (sub_ne_zero.mpr hac)
    exact hbc ((sub_eq_zero.mp eq1).symm.trans (sub_eq_zero.mp eq2))
  have h := card_filter_add_card_filter_not (s := univ) (fun x : ZMod p => x*(s-x) ≠ 1)
  rw [card_univ, ZMod.card] at h
  omega

theorem factor {p : ℕ} [Fact p.Prime] (s : ZMod p) (hp : 5 ≤ p) :
    let A := univ.filter fun x : ZMod p => (6*x ≠ 1 ∧ 6*(s-x) ≠ 1)
    let B := univ.filter fun x : ZMod p => x*(s-x) ≠ 1
    let J := univ.filter fun x : ZMod p => (6*x ≠ 1 ∧ 6*(s-x) ≠ 1) ∧ x*(s-x) ≠ 1
    (p-4) * (A.card * B.card) ≤ (p-2)^2 * J.card := by
  intro A B J
  have aj : A ∩ B = J := by ext x; simp [A,B,J]
  have cn := card_union_add_card_inter A B
  rw [aj] at cn
  have c : ∀ T : Finset (ZMod p), T.card ≤ p := fun T => by
    simpa [ZMod.card] using card_le_univ T
  have u := c (A ∪ B)
  have a := c A
  have b := c B
  have la : p ≤ A.card + 2 := few_linear s
  have lb : p ≤ B.card + 2 := few_quadratic s
  have e : (p - A.card) * (p - B.card) ≤ 2 * 2 :=
    Nat.mul_le_mul (by omega) (by omega)
  have d : A.card * B.card ≤ p * J.card + 4 := by
    have l := Nat.mul_le_mul_left p (show A.card + B.card ≤ p + J.card by omega)
    have ea : p - A.card + A.card = p := Nat.sub_add_cancel a
    have eb : p - B.card + B.card = p := Nat.sub_add_cancel b
    nlinarith [congrArg (fun x => x * (p - B.card)) ea,
      congrArg (fun x => A.card * x) eb, congrArg (fun x => p * x) eb]
  have mj : p-4 ≤ J.card := by omega
  calc
    _ ≤ (p-4) * (p * J.card + 4) := Nat.mul_le_mul_left _ d
    _ ≤ ((p-4)*p + 4) * J.card := by nlinarith
    _ = _ := by
      have hh : (p-4)*p + 4 = (p-2)^2 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
        rw [show 5+k-4 = k+1 by omega, show 5+k-2 = k+3 by omega]
        ring
      rw [hh]

theorem telescope (A B J : ℕ → ℕ) (S : Finset ℕ)
    (hp : ∀ i ∈ S, 4 ≤ i ∧ (i+1).Prime)
    (localBound : ∀ i ∈ S, (i+1-4) * (A i * B i) ≤ (i+1-2)^2 * J i)
    (m : ℕ) (hm : 3 ≤ m) (top : ∀ i ∈ S, i+1 ≤ m) :
    m * (∏ i ∈ S, A i * B i) ≤ 3 * (m-2) * (∏ i ∈ S, (i+1) * J i) := by
  induction S using Finset.induction_on_max generalizing m with
  | empty => simp only [prod_empty, mul_one]; omega
  | insert i S hi ih =>
    have hprime := hp i (mem_insert_self _ _)
    have htop := top i (mem_insert_self _ _)
    have h5 : 5 ≤ i+1 := by omega
    have old : ∀ j ∈ S, j+1 ≤ i+1-2 := by
      intro j hj
      have hs := hp j (mem_insert_of_mem hj)
      have hij := hi j hj
      have h1 := hprime.2.eq_two_or_odd
      have h2 := hs.2.eq_two_or_odd
      omega
    have prev := ih (fun j hj => hp j (mem_insert_of_mem hj))
      (fun j hj => localBound j (mem_insert_of_mem hj)) (i+1-2) (by omega) old
    have here := localBound i (mem_insert_self _ _)
    have hn : i ∉ S := fun h => (hi i h).false
    rw [prod_insert hn, prod_insert hn]
    let X := ∏ j ∈ S, A j * B j
    let Y := ∏ j ∈ S, (j+1) * J j
    have comb : A i * B i * X ≤ 3 * (i+1-2) * (J i * Y) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < i+1-2 by omega)
      calc
        _ = A i * B i * ((i+1-2) * X) := by ring
        _ ≤ A i * B i * (3 * (i+1-2-2) * Y) := Nat.mul_le_mul_left _ prev
        _ = (i+1-4) * (A i * B i) * (3 * Y) := by rw [Nat.sub_sub]; ring
        _ ≤ (i+1-2)^2 * J i * (3 * Y) := Nat.mul_le_mul_right _ here
        _ = _ := by ring
    have mono : m * (i+1-2) ≤ (m-2) * (i+1) := by
      nlinarith [congrArg (fun z => z * m) (show i+1-2 + 2 = i+1 by omega),
        congrArg (fun z => z * (i+1)) (show m-2 + 2 = m by omega)]
    calc
      _ ≤ m * (3 * (i+1-2) * (J i * Y)) := Nat.mul_le_mul_left _ comb
      _ = m * (i+1-2) * (3 * J i * Y) := by ring
      _ ≤ (m-2) * (i+1) * (3 * J i * Y) := Nat.mul_le_mul_right _ mono
      _ = _ := by dsimp [Y]; ring

theorem main : H1 → H2 → H3 → OMA.R_OeisA229969_conjecture_5a_R2.H4 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  refine ⟨3*a*b*c, ?_⟩
  intro n hn he
  let X := Ico 1 (n-6)
  let G := X.filter fun y => (6*y-1).Prime ∧ (6*(n-6-y)-1).Prime
  let Q := X.filter fun y => (y*(n-6-y)-1).Prime
  let I := G ∩ Q
  let P := (range n).filter fun i => 4 ≤ i ∧ (i+1).Prime
  let A := fun i : ℕ =>
    let s : ZMod (i+1) := ↑(n - 6)
    (univ.filter fun x : ZMod (i+1) => (6*x ≠ 1 ∧ 6*(s-x) ≠ 1)).card
  let B := fun i : ℕ =>
    let s : ZMod (i+1) := ↑(n - 6)
    (univ.filter fun x : ZMod (i+1) => x*(s-x) ≠ 1).card
  let J := fun i : ℕ =>
    let s : ZMod (i+1) := ↑(n - 6)
    (univ.filter fun x : ZMod (i+1) => (6*x ≠ 1 ∧ 6*(s-x) ≠ 1) ∧ x*(s-x) ≠ 1).card
  let M := ∏ i ∈ P, (i+1)
  have mp : 0 < M := prod_pos fun i _ => Nat.succ_pos i
  have hA : G.card * M ≤ a * X.card * (∏ i ∈ P, A i) := ha n hn he
  have hB : Q.card * M ≤ b * X.card * (∏ i ∈ P, B i) := hb n hn he
  have hJ : X.card * (∏ i ∈ P, J i) ≤ c * I.card * M := hc n hn he
  have hP : ∀ i ∈ P, 4 ≤ i ∧ (i+1).Prime := fun i hi => (mem_filter.mp hi).2
  have hL : (∏ i ∈ P, A i) * (∏ i ∈ P, B i) ≤ 3 * (M * ∏ i ∈ P, J i) := by
    have t := telescope A B J P hP (fun i hi => by
      letI : Fact (i+1).Prime := ⟨(hP i hi).2⟩
      exact factor (p := i+1) (↑(n-6)) (by have := (hP i hi).1; omega))
      n (by omega) (fun i hi => (mem_range.mp (mem_filter.mp hi).1))
    rw [prod_mul_distrib, prod_mul_distrib] at t
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    refine t.trans ?_
    rw [← Nat.mul_assoc n, Nat.mul_comm n 3]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.sub_le n 2))
  change G.card * Q.card ≤ 3*a*b*c * X.card * I.card
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos mp mp)
  calc
    _ = (G.card*M) * (Q.card*M) := by ring
    _ ≤ (a * X.card * (∏ i ∈ P, A i)) * (b * X.card * (∏ i ∈ P, B i)) := Nat.mul_le_mul hA hB
    _ = a*b*X.card*X.card * ((∏ i ∈ P, A i) * (∏ i ∈ P, B i)) := by ring
    _ ≤ a*b*X.card*X.card * (3 * (M * ∏ i ∈ P, J i)) := Nat.mul_le_mul_left _ hL
    _ = 3*a*b*X.card*M * (X.card * ∏ i ∈ P, J i) := by ring
    _ ≤ 3*a*b*X.card*M * (c * I.card * M) := Nat.mul_le_mul_left _ hJ
    _ = _ := by ring

end OMA.R_OeisA229969_conjecture_5a_R2_H4_R1
