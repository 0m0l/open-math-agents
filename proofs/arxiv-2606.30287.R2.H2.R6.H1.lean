import OMAReductions.R_arxiv_2606_30287_R2_H2_R6

/-!
All large-critical-subset Bernoulli configurations with at most eight weights.
The seven-weight argument is reused from our verified receipt74128.
For eight weights, the partner bound gives two isolated vertices. Sorting
the remaining weights gives 32 threshold graph patterns. Explicit rational
linear combinations bound losing triples, and 34 positive Bernstein
certificates establish the probability inequality, splitting the empty and
single-edge graphs at p = 2/7. Every certificate is checked by the kernel.
Credit: @Ico-NLE for the parent critical-subset reduction.
-/

namespace BernoulliSevenFull

def edgeCount (g : Fin 10 → Bool) : ℕ :=
  (if g 0 then 1 else 0) +
  (if g 1 then 1 else 0) +
  (if g 2 then 1 else 0) +
  (if g 3 then 1 else 0) +
  (if g 4 then 1 else 0) +
  (if g 5 then 1 else 0) +
  (if g 6 then 1 else 0) +
  (if g 7 then 1 else 0) +
  (if g 8 then 1 else 0) +
  (if g 9 then 1 else 0)

def rCount (g : Fin 10 → Bool) : ℕ :=
  (if ((((g 4) || (g 9))) && (((g 5) || (g 8))) && (((g 6) || (g 7)))) then 1 else 0) +
  (if ((((g 1) || (g 9))) && (((g 2) || (g 8))) && (((g 3) || (g 7)))) then 1 else 0) +
  (if ((((g 0) || (g 9))) && (((g 2) || (g 6))) && (((g 3) || (g 5)))) then 1 else 0) +
  (if ((((g 0) || (g 8))) && (((g 1) || (g 6))) && (((g 3) || (g 4)))) then 1 else 0) +
  (if ((((g 0) || (g 7))) && (((g 1) || (g 5))) && (((g 2) || (g 4)))) then 1 else 0)

def tCount (g : Fin 10 → Bool) : ℕ :=
  (if ((((g 0) && (g 1) && (g 4))) && (!(g 9))) then 1 else 0) +
  (if ((((g 0) && (g 2) && (g 5))) && (!(g 8))) then 1 else 0) +
  (if ((((g 0) && (g 3) && (g 6))) && (!(g 7))) then 1 else 0) +
  (if ((((g 1) && (g 2) && (g 7))) && (!(g 6))) then 1 else 0) +
  (if ((((g 1) && (g 3) && (g 8))) && (!(g 5))) then 1 else 0) +
  (if ((((g 2) && (g 3) && (g 9))) && (!(g 4))) then 1 else 0) +
  (if ((((g 4) && (g 5) && (g 7))) && (!(g 3))) then 1 else 0) +
  (if ((((g 4) && (g 6) && (g 8))) && (!(g 2))) then 1 else 0) +
  (if ((((g 5) && (g 6) && (g 9))) && (!(g 1))) then 1 else 0) +
  (if ((((g 7) && (g 8) && (g 9))) && (!(g 0))) then 1 else 0)

def triangleCount (g : Fin 10 → Bool) : ℕ :=
  (if ((g 0) && (g 1) && (g 4)) then 1 else 0) +
  (if ((g 0) && (g 2) && (g 5)) then 1 else 0) +
  (if ((g 0) && (g 3) && (g 6)) then 1 else 0) +
  (if ((g 1) && (g 2) && (g 7)) then 1 else 0) +
  (if ((g 1) && (g 3) && (g 8)) then 1 else 0) +
  (if ((g 2) && (g 3) && (g 9)) then 1 else 0) +
  (if ((g 4) && (g 5) && (g 7)) then 1 else 0) +
  (if ((g 4) && (g 6) && (g 8)) then 1 else 0) +
  (if ((g 5) && (g 6) && (g 9)) then 1 else 0) +
  (if ((g 7) && (g 8) && (g 9)) then 1 else 0)

def lossCount (g : Fin 10 → Bool) : ℕ := rCount g + 2*tCount g

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma graph_certificate :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      let g : Fin 10 → Bool := ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9]
      (0 < lossCount g → 5 + lossCount g ≤ 3*edgeCount g) ∧
        edgeCount g ≤ 10 ∧ triangleCount g ≤ 10 := by
  decide

private lemma graph_bounds (g : Fin 10 → Bool) :
    (0 < lossCount g → 5 + lossCount g ≤ 3*edgeCount g) ∧
      edgeCount g ≤ 10 ∧ triangleCount g ≤ 10 := by
  have hg : g = ![g 0,g 1,g 2,g 3,g 4,g 5,g 6,g 7,g 8,g 9] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hg]
  exact graph_certificate (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) (g 9)


def good (g : Fin 10 → Bool) (x : Fin 7 → Bool) : Bool :=
  match x 0, x 1, x 2, x 3, x 4, x 5, x 6 with
  | false, false, false, false, false, false, false => false
  | false, false, false, false, false, false, true => false
  | false, false, false, false, false, true, false => false
  | false, false, false, false, false, true, true => false
  | false, false, false, false, true, false, false => false
  | false, false, false, false, true, false, true => false
  | false, false, false, false, true, true, false => false
  | false, false, false, false, true, true, true => !((((g 0) || (g 7))) && (((g 1) || (g 5))) && (((g 2) || (g 4))))
  | false, false, false, true, false, false, false => false
  | false, false, false, true, false, false, true => false
  | false, false, false, true, false, true, false => false
  | false, false, false, true, false, true, true => !((((g 0) || (g 8))) && (((g 1) || (g 6))) && (((g 3) || (g 4))))
  | false, false, false, true, true, false, false => g 9
  | false, false, false, true, true, false, true => !((((g 0) && (g 1) && (g 4))) && (!(g 9)))
  | false, false, false, true, true, true, false => !((((g 0) && (g 1) && (g 4))) && (!(g 9)))
  | false, false, false, true, true, true, true => !((g 0) && (g 1) && (g 4))
  | false, false, true, false, false, false, false => false
  | false, false, true, false, false, false, true => false
  | false, false, true, false, false, true, false => false
  | false, false, true, false, false, true, true => !((((g 0) || (g 9))) && (((g 2) || (g 6))) && (((g 3) || (g 5))))
  | false, false, true, false, true, false, false => g 8
  | false, false, true, false, true, false, true => !((((g 0) && (g 2) && (g 5))) && (!(g 8)))
  | false, false, true, false, true, true, false => !((((g 0) && (g 2) && (g 5))) && (!(g 8)))
  | false, false, true, false, true, true, true => !((g 0) && (g 2) && (g 5))
  | false, false, true, true, false, false, false => g 7
  | false, false, true, true, false, false, true => !((((g 0) && (g 3) && (g 6))) && (!(g 7)))
  | false, false, true, true, false, true, false => !((((g 0) && (g 3) && (g 6))) && (!(g 7)))
  | false, false, true, true, false, true, true => !((g 0) && (g 3) && (g 6))
  | false, false, true, true, true, false, false => true
  | false, false, true, true, true, false, true => true
  | false, false, true, true, true, true, false => true
  | false, false, true, true, true, true, true => true
  | false, true, false, false, false, false, false => false
  | false, true, false, false, false, false, true => false
  | false, true, false, false, false, true, false => false
  | false, true, false, false, false, true, true => !((((g 1) || (g 9))) && (((g 2) || (g 8))) && (((g 3) || (g 7))))
  | false, true, false, false, true, false, false => g 6
  | false, true, false, false, true, false, true => !((((g 1) && (g 2) && (g 7))) && (!(g 6)))
  | false, true, false, false, true, true, false => !((((g 1) && (g 2) && (g 7))) && (!(g 6)))
  | false, true, false, false, true, true, true => !((g 1) && (g 2) && (g 7))
  | false, true, false, true, false, false, false => g 5
  | false, true, false, true, false, false, true => !((((g 1) && (g 3) && (g 8))) && (!(g 5)))
  | false, true, false, true, false, true, false => !((((g 1) && (g 3) && (g 8))) && (!(g 5)))
  | false, true, false, true, false, true, true => !((g 1) && (g 3) && (g 8))
  | false, true, false, true, true, false, false => true
  | false, true, false, true, true, false, true => true
  | false, true, false, true, true, true, false => true
  | false, true, false, true, true, true, true => true
  | false, true, true, false, false, false, false => g 4
  | false, true, true, false, false, false, true => !((((g 2) && (g 3) && (g 9))) && (!(g 4)))
  | false, true, true, false, false, true, false => !((((g 2) && (g 3) && (g 9))) && (!(g 4)))
  | false, true, true, false, false, true, true => !((g 2) && (g 3) && (g 9))
  | false, true, true, false, true, false, false => true
  | false, true, true, false, true, false, true => true
  | false, true, true, false, true, true, false => true
  | false, true, true, false, true, true, true => true
  | false, true, true, true, false, false, false => true
  | false, true, true, true, false, false, true => true
  | false, true, true, true, false, true, false => true
  | false, true, true, true, false, true, true => true
  | false, true, true, true, true, false, false => true
  | false, true, true, true, true, false, true => true
  | false, true, true, true, true, true, false => true
  | false, true, true, true, true, true, true => true
  | true, false, false, false, false, false, false => false
  | true, false, false, false, false, false, true => false
  | true, false, false, false, false, true, false => false
  | true, false, false, false, false, true, true => !((((g 4) || (g 9))) && (((g 5) || (g 8))) && (((g 6) || (g 7))))
  | true, false, false, false, true, false, false => g 3
  | true, false, false, false, true, false, true => !((((g 4) && (g 5) && (g 7))) && (!(g 3)))
  | true, false, false, false, true, true, false => !((((g 4) && (g 5) && (g 7))) && (!(g 3)))
  | true, false, false, false, true, true, true => !((g 4) && (g 5) && (g 7))
  | true, false, false, true, false, false, false => g 2
  | true, false, false, true, false, false, true => !((((g 4) && (g 6) && (g 8))) && (!(g 2)))
  | true, false, false, true, false, true, false => !((((g 4) && (g 6) && (g 8))) && (!(g 2)))
  | true, false, false, true, false, true, true => !((g 4) && (g 6) && (g 8))
  | true, false, false, true, true, false, false => true
  | true, false, false, true, true, false, true => true
  | true, false, false, true, true, true, false => true
  | true, false, false, true, true, true, true => true
  | true, false, true, false, false, false, false => g 1
  | true, false, true, false, false, false, true => !((((g 5) && (g 6) && (g 9))) && (!(g 1)))
  | true, false, true, false, false, true, false => !((((g 5) && (g 6) && (g 9))) && (!(g 1)))
  | true, false, true, false, false, true, true => !((g 5) && (g 6) && (g 9))
  | true, false, true, false, true, false, false => true
  | true, false, true, false, true, false, true => true
  | true, false, true, false, true, true, false => true
  | true, false, true, false, true, true, true => true
  | true, false, true, true, false, false, false => true
  | true, false, true, true, false, false, true => true
  | true, false, true, true, false, true, false => true
  | true, false, true, true, false, true, true => true
  | true, false, true, true, true, false, false => true
  | true, false, true, true, true, false, true => true
  | true, false, true, true, true, true, false => true
  | true, false, true, true, true, true, true => true
  | true, true, false, false, false, false, false => g 0
  | true, true, false, false, false, false, true => !((((g 7) && (g 8) && (g 9))) && (!(g 0)))
  | true, true, false, false, false, true, false => !((((g 7) && (g 8) && (g 9))) && (!(g 0)))
  | true, true, false, false, false, true, true => !((g 7) && (g 8) && (g 9))
  | true, true, false, false, true, false, false => true
  | true, true, false, false, true, false, true => true
  | true, true, false, false, true, true, false => true
  | true, true, false, false, true, true, true => true
  | true, true, false, true, false, false, false => true
  | true, true, false, true, false, false, true => true
  | true, true, false, true, false, true, false => true
  | true, true, false, true, false, true, true => true
  | true, true, false, true, true, false, false => true
  | true, true, false, true, true, false, true => true
  | true, true, false, true, true, true, false => true
  | true, true, false, true, true, true, true => true
  | true, true, true, false, false, false, false => true
  | true, true, true, false, false, false, true => true
  | true, true, true, false, false, true, false => true
  | true, true, true, false, false, true, true => true
  | true, true, true, false, true, false, false => true
  | true, true, true, false, true, false, true => true
  | true, true, true, false, true, true, false => true
  | true, true, true, false, true, true, true => true
  | true, true, true, true, false, false, false => true
  | true, true, true, true, false, false, true => true
  | true, true, true, true, false, true, false => true
  | true, true, true, true, false, true, true => true
  | true, true, true, true, true, false, false => true
  | true, true, true, true, true, false, true => true
  | true, true, true, true, true, true, false => true
  | true, true, true, true, true, true, true => true

private lemma sum_fun_succ {A : Type*} [Fintype A] (n : ℕ)
    (f : (Fin (n+1) → A) → ℝ) :
    (∑ x, f x) = ∑ a, ∑ x, f (Fin.cons a x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A))]
  exact Fintype.sum_prod_type _

noncomputable def atom {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, if x i then p else 1-p

private lemma cons_2 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+2) → A) :
    Fin.cons (α := fun _ : Fin (n+3) => A) a x 2 = x 1 := rfl

private lemma cons_3 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+3) → A) :
    Fin.cons (α := fun _ : Fin (n+4) => A) a x 3 = x 2 := rfl

private lemma cons_4 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+4) → A) :
    Fin.cons (α := fun _ : Fin (n+5) => A) a x 4 = x 3 := rfl

private lemma cons_5 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+5) → A) :
    Fin.cons (α := fun _ : Fin (n+6) => A) a x 5 = x 4 := rfl

private lemma cons_6 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+6) → A) :
    Fin.cons (α := fun _ : Fin (n+7) => A) a x 6 = x 5 := rfl

private lemma bool_neg (b : Bool) :
    (if !b then (1:ℝ) else 0) = 1 - (if b then (1:ℝ) else 0) := by
  cases b <;> norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma good_mass (g : Fin 10 → Bool) (p : ℝ) :
    (∑ x : Fin 7 → Bool, atom p x * (if good g x then (1:ℝ) else 0)) =
      (edgeCount g : ℝ)*p^2*(1-p)^5 + (35-(lossCount g:ℝ))*p^3*(1-p)^4 +
      (35-(triangleCount g:ℝ))*p^4*(1-p)^3 + 21*p^5*(1-p)^2 +
      7*p^6*(1-p) + p^7 := by
  simp only [sum_fun_succ, Fintype.sum_bool, Fintype.sum_unique,
    atom, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_one,
    cons_2, cons_3, cons_4, cons_5, cons_6, good,
    Bool.false_eq_true, if_false, if_true, mul_one,
    Fin.reduceFinMk, Fin.cons_succ]
  simp only [bool_neg, lossCount, edgeCount, rCount, tCount, triangleCount,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  ring


noncomputable def pairGraph (w : Fin 7 → ℝ) (p : ℝ) : Fin 10 → Bool :=
  ![decide (p < w 0+w 1), decide (p < w 0+w 2), decide (p < w 0+w 3), decide (p < w 0+w 4), decide (p < w 1+w 2), decide (p < w 1+w 3), decide (p < w 1+w 4), decide (p < w 2+w 3), decide (p < w 2+w 4), decide (p < w 3+w 4)]

noncomputable def selected (w : Fin 7 → ℝ) (x : Fin 7 → Bool) : ℝ :=
  ∑ i, if x i then w i else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma good_wins (w : Fin 7 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 5+w j ≤ p ∧ w 6+w j ≤ p)
    (x : Fin 7 → Bool) (hx : good (pairGraph w p) x = true) :
    p < selected w x := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  by_contra hn
  have losing : selected w x ≤ p := le_of_not_gt hn
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    cases h3 : x 3 <;> cases h4 : x 4 <;> cases h5 : x 5 <;> cases h6 : x 6
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · have hl : w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 0 + w 1 ∨ p < w 2 + w 3 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 0 + w 2 ∨ p < w 1 + w 3 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 0 + w 3 ∨ p < w 1 + w 2 := by
      by_contra! h
      linarith [h.1,h.2]
    rcases he0 with he0 | he0 <;> rcases he1 with he1 | he1 <;>
      rcases he2 with he2 | he2 <;> simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · have hl : w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 0 + w 1 ∨ p < w 2 + w 4 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 0 + w 2 ∨ p < w 1 + w 4 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 0 + w 4 ∨ p < w 1 + w 2 := by
      by_contra! h
      linarith [h.1,h.2]
    rcases he0 with he0 | he0 <;> rcases he1 with he1 | he1 <;>
      rcases he2 with he2 | he2 <;> simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he : p < w 3 + w 4 := by simpa [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] using hx
    linarith
  · have hl : w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 3+w 4 := by linarith [hw 6]
    have he0 : p < w 0+w 1 := by linarith [(isolated 2).1]
    have he1 : p < w 0+w 2 := by linarith [(isolated 1).1]
    have he2 : p < w 1+w 2 := by linarith [(isolated 0).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 3+w 4 := by linarith [hw 5]
    have he0 : p < w 0+w 1 := by linarith [(isolated 2).2]
    have he1 : p < w 0+w 2 := by linarith [(isolated 1).2]
    have he2 : p < w 1+w 2 := by linarith [(isolated 0).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 0+w 1 := by linarith [light 2]
    have he1 : p < w 0+w 2 := by linarith [light 1]
    have he2 : p < w 1+w 2 := by linarith [light 0]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · have hl : w 2 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 0 + w 1 ∨ p < w 3 + w 4 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 0 + w 3 ∨ p < w 1 + w 4 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 0 + w 4 ∨ p < w 1 + w 3 := by
      by_contra! h
      linarith [h.1,h.2]
    rcases he0 with he0 | he0 <;> rcases he1 with he1 | he1 <;>
      rcases he2 with he2 | he2 <;> simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 2 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he : p < w 2 + w 4 := by simpa [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] using hx
    linarith
  · have hl : w 2 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 2+w 4 := by linarith [hw 6]
    have he0 : p < w 0+w 1 := by linarith [(isolated 3).1]
    have he1 : p < w 0+w 3 := by linarith [(isolated 1).1]
    have he2 : p < w 1+w 3 := by linarith [(isolated 0).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 2 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 2+w 4 := by linarith [hw 5]
    have he0 : p < w 0+w 1 := by linarith [(isolated 3).2]
    have he1 : p < w 0+w 3 := by linarith [(isolated 1).2]
    have he2 : p < w 1+w 3 := by linarith [(isolated 0).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 2 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 0+w 1 := by linarith [light 3]
    have he1 : p < w 0+w 3 := by linarith [light 1]
    have he2 : p < w 1+w 3 := by linarith [light 0]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 2 + w 3 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he : p < w 2 + w 3 := by simpa [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] using hx
    linarith
  · have hl : w 2 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 2+w 3 := by linarith [hw 6]
    have he0 : p < w 0+w 1 := by linarith [(isolated 4).1]
    have he1 : p < w 0+w 4 := by linarith [(isolated 1).1]
    have he2 : p < w 1+w 4 := by linarith [(isolated 0).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 2 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 2+w 3 := by linarith [hw 5]
    have he0 : p < w 0+w 1 := by linarith [(isolated 4).2]
    have he1 : p < w 0+w 4 := by linarith [(isolated 1).2]
    have he2 : p < w 1+w 4 := by linarith [(isolated 0).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 2 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 0+w 1 := by linarith [light 4]
    have he1 : p < w 0+w 4 := by linarith [light 1]
    have he2 : p < w 1+w 4 := by linarith [light 0]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 2 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).1, (isolated 1).2]
  · have hl : w 2 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).1, light 1]
  · have hl : w 2 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).2, light 1]
  · have hl : w 2 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 0, light 1]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · have hl : w 1 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 0 + w 2 ∨ p < w 3 + w 4 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 0 + w 3 ∨ p < w 2 + w 4 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 0 + w 4 ∨ p < w 2 + w 3 := by
      by_contra! h
      linarith [h.1,h.2]
    rcases he0 with he0 | he0 <;> rcases he1 with he1 | he1 <;>
      rcases he2 with he2 | he2 <;> simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 1 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he : p < w 1 + w 4 := by simpa [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] using hx
    linarith
  · have hl : w 1 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 1+w 4 := by linarith [hw 6]
    have he0 : p < w 0+w 2 := by linarith [(isolated 3).1]
    have he1 : p < w 0+w 3 := by linarith [(isolated 2).1]
    have he2 : p < w 2+w 3 := by linarith [(isolated 0).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 1 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 1+w 4 := by linarith [hw 5]
    have he0 : p < w 0+w 2 := by linarith [(isolated 3).2]
    have he1 : p < w 0+w 3 := by linarith [(isolated 2).2]
    have he2 : p < w 2+w 3 := by linarith [(isolated 0).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 1 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 0+w 2 := by linarith [light 3]
    have he1 : p < w 0+w 3 := by linarith [light 2]
    have he2 : p < w 2+w 3 := by linarith [light 0]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 1 + w 3 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he : p < w 1 + w 3 := by simpa [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] using hx
    linarith
  · have hl : w 1 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 1+w 3 := by linarith [hw 6]
    have he0 : p < w 0+w 2 := by linarith [(isolated 4).1]
    have he1 : p < w 0+w 4 := by linarith [(isolated 2).1]
    have he2 : p < w 2+w 4 := by linarith [(isolated 0).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 1 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 1+w 3 := by linarith [hw 5]
    have he0 : p < w 0+w 2 := by linarith [(isolated 4).2]
    have he1 : p < w 0+w 4 := by linarith [(isolated 2).2]
    have he2 : p < w 2+w 4 := by linarith [(isolated 0).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 1 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 0+w 2 := by linarith [light 4]
    have he1 : p < w 0+w 4 := by linarith [light 2]
    have he2 : p < w 2+w 4 := by linarith [light 0]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 1 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).1, (isolated 2).2]
  · have hl : w 1 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).1, light 2]
  · have hl : w 1 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).2, light 2]
  · have hl : w 1 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 0, light 2]
  · have hl : w 1 + w 2 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he : p < w 1 + w 2 := by simpa [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] using hx
    linarith
  · have hl : w 1 + w 2 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 1+w 2 := by linarith [hw 6]
    have he0 : p < w 0+w 3 := by linarith [(isolated 4).1]
    have he1 : p < w 0+w 4 := by linarith [(isolated 3).1]
    have he2 : p < w 3+w 4 := by linarith [(isolated 0).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 1 + w 2 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 1+w 2 := by linarith [hw 5]
    have he0 : p < w 0+w 3 := by linarith [(isolated 4).2]
    have he1 : p < w 0+w 4 := by linarith [(isolated 3).2]
    have he2 : p < w 3+w 4 := by linarith [(isolated 0).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 1 + w 2 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 0+w 3 := by linarith [light 4]
    have he1 : p < w 0+w 4 := by linarith [light 3]
    have he2 : p < w 3+w 4 := by linarith [light 0]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 1 + w 2 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).1, (isolated 3).2]
  · have hl : w 1 + w 2 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).1, light 3]
  · have hl : w 1 + w 2 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).2, light 3]
  · have hl : w 1 + w 2 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 0, light 3]
  · have hl : w 1 + w 2 + w 3 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).1, (isolated 4).2]
  · have hl : w 1 + w 2 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).1, light 4]
  · have hl : w 1 + w 2 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).2, light 4]
  · have hl : w 1 + w 2 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 0, light 4]
  · have hl : w 1 + w 2 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 0).1, light 6]
  · have hl : w 1 + w 2 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 0, light 5]
  · have hl : w 1 + w 2 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 0, light 6]
  · have hl : w 1 + w 2 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 0]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] at hx
  · have hl : w 0 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 1 + w 2 ∨ p < w 3 + w 4 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 1 + w 3 ∨ p < w 2 + w 4 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 1 + w 4 ∨ p < w 2 + w 3 := by
      by_contra! h
      linarith [h.1,h.2]
    rcases he0 with he0 | he0 <;> rcases he1 with he1 | he1 <;>
      rcases he2 with he2 | he2 <;> simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 0 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he : p < w 0 + w 4 := by simpa [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] using hx
    linarith
  · have hl : w 0 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 0+w 4 := by linarith [hw 6]
    have he0 : p < w 1+w 2 := by linarith [(isolated 3).1]
    have he1 : p < w 1+w 3 := by linarith [(isolated 2).1]
    have he2 : p < w 2+w 3 := by linarith [(isolated 1).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 0 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 0+w 4 := by linarith [hw 5]
    have he0 : p < w 1+w 2 := by linarith [(isolated 3).2]
    have he1 : p < w 1+w 3 := by linarith [(isolated 2).2]
    have he2 : p < w 2+w 3 := by linarith [(isolated 1).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 0 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 1+w 2 := by linarith [light 3]
    have he1 : p < w 1+w 3 := by linarith [light 2]
    have he2 : p < w 2+w 3 := by linarith [light 1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 0 + w 3 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he : p < w 0 + w 3 := by simpa [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] using hx
    linarith
  · have hl : w 0 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 0+w 3 := by linarith [hw 6]
    have he0 : p < w 1+w 2 := by linarith [(isolated 4).1]
    have he1 : p < w 1+w 4 := by linarith [(isolated 2).1]
    have he2 : p < w 2+w 4 := by linarith [(isolated 1).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 0 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 0+w 3 := by linarith [hw 5]
    have he0 : p < w 1+w 2 := by linarith [(isolated 4).2]
    have he1 : p < w 1+w 4 := by linarith [(isolated 2).2]
    have he2 : p < w 2+w 4 := by linarith [(isolated 1).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 0 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 1+w 2 := by linarith [light 4]
    have he1 : p < w 1+w 4 := by linarith [light 2]
    have he2 : p < w 2+w 4 := by linarith [light 1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 0 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 1).1, (isolated 2).2]
  · have hl : w 0 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 1).1, light 2]
  · have hl : w 0 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 1).2, light 2]
  · have hl : w 0 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 1, light 2]
  · have hl : w 0 + w 2 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he : p < w 0 + w 2 := by simpa [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] using hx
    linarith
  · have hl : w 0 + w 2 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 0+w 2 := by linarith [hw 6]
    have he0 : p < w 1+w 3 := by linarith [(isolated 4).1]
    have he1 : p < w 1+w 4 := by linarith [(isolated 3).1]
    have he2 : p < w 3+w 4 := by linarith [(isolated 1).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 0 + w 2 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 0+w 2 := by linarith [hw 5]
    have he0 : p < w 1+w 3 := by linarith [(isolated 4).2]
    have he1 : p < w 1+w 4 := by linarith [(isolated 3).2]
    have he2 : p < w 3+w 4 := by linarith [(isolated 1).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 0 + w 2 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 1+w 3 := by linarith [light 4]
    have he1 : p < w 1+w 4 := by linarith [light 3]
    have he2 : p < w 3+w 4 := by linarith [light 1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 0 + w 2 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 1).1, (isolated 3).2]
  · have hl : w 0 + w 2 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 1).1, light 3]
  · have hl : w 0 + w 2 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 1).2, light 3]
  · have hl : w 0 + w 2 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 1, light 3]
  · have hl : w 0 + w 2 + w 3 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 1).1, (isolated 4).2]
  · have hl : w 0 + w 2 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 1).1, light 4]
  · have hl : w 0 + w 2 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 1).2, light 4]
  · have hl : w 0 + w 2 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 1, light 4]
  · have hl : w 0 + w 2 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 1).1, light 6]
  · have hl : w 0 + w 2 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 1, light 5]
  · have hl : w 0 + w 2 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 1, light 6]
  · have hl : w 0 + w 2 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 1]
  · have hl : w 0 + w 1 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he : p < w 0 + w 1 := by simpa [good, h0, h1, h2, h3, h4, h5, h6, pairGraph] using hx
    linarith
  · have hl : w 0 + w 1 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 0+w 1 := by linarith [hw 6]
    have he0 : p < w 2+w 3 := by linarith [(isolated 4).1]
    have he1 : p < w 2+w 4 := by linarith [(isolated 3).1]
    have he2 : p < w 3+w 4 := by linarith [(isolated 2).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 0 + w 1 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have hnopair : ¬ p < w 0+w 1 := by linarith [hw 5]
    have he0 : p < w 2+w 3 := by linarith [(isolated 4).2]
    have he1 : p < w 2+w 4 := by linarith [(isolated 3).2]
    have he2 : p < w 3+w 4 := by linarith [(isolated 2).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, hnopair, he0, he1, he2] at hx
  · have hl : w 0 + w 1 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    have he0 : p < w 2+w 3 := by linarith [light 4]
    have he1 : p < w 2+w 4 := by linarith [light 3]
    have he2 : p < w 3+w 4 := by linarith [light 2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, pairGraph, he0, he1, he2] at hx
  · have hl : w 0 + w 1 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 2).1, (isolated 3).2]
  · have hl : w 0 + w 1 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 2).1, light 3]
  · have hl : w 0 + w 1 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 2).2, light 3]
  · have hl : w 0 + w 1 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 2, light 3]
  · have hl : w 0 + w 1 + w 3 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 2).1, (isolated 4).2]
  · have hl : w 0 + w 1 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 2).1, light 4]
  · have hl : w 0 + w 1 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 2).2, light 4]
  · have hl : w 0 + w 1 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 2, light 4]
  · have hl : w 0 + w 1 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 2).1, light 6]
  · have hl : w 0 + w 1 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 2, light 5]
  · have hl : w 0 + w 1 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 2, light 6]
  · have hl : w 0 + w 1 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 2]
  · have hl : w 0 + w 1 + w 2 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 3).1, (isolated 4).2]
  · have hl : w 0 + w 1 + w 2 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 3).1, light 4]
  · have hl : w 0 + w 1 + w 2 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 3).2, light 4]
  · have hl : w 0 + w 1 + w 2 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 3, light 4]
  · have hl : w 0 + w 1 + w 2 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 3).1, light 6]
  · have hl : w 0 + w 1 + w 2 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 3, light 5]
  · have hl : w 0 + w 1 + w 2 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 3, light 6]
  · have hl : w 0 + w 1 + w 2 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 3]
  · have hl : w 0 + w 1 + w 2 + w 3 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [(isolated 4).1, light 6]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 4, light 5]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 4, light 6]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 4]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 5, light 6]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 5]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith [light 6]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, add_assoc] using losing
    linarith []

private lemma polynomial_lower (p : ℝ) (lo : 1/4 ≤ p) (hi : p ≤ 1/3) :
    p ≤ 10*p^2*(1-p)^5 + 10*p^3*(1-p)^4 + 25*p^4*(1-p)^3 +
      21*p^5*(1-p)^2 + 7*p^6*(1-p) + p^7 := by
  have hl : 0 ≤ 12*p-3 := by linarith
  have hr : 0 ≤ 4-12*p := by linarith
  have certificate :
      10*p^2*(1-p)^5 + 10*p^3*(1-p)^4 + 25*p^4*(1-p)^3 +
        21*p^5*(1-p)^2 + 7*p^6*(1-p) + p^7 - p =
      (15:ℝ)/8192*(4-12*p)^7 + (13:ℝ)/384*(12*p-3)*(4-12*p)^6 +
      (21:ℝ)/128*(12*p-3)^2*(4-12*p)^5 +
      (2605:ℝ)/6912*(12*p-3)^3*(4-12*p)^4 +
      (415:ℝ)/864*(12*p-3)^4*(4-12*p)^3 +
      (341:ℝ)/972*(12*p-3)^5*(4-12*p)^2 +
      (403:ℝ)/2916*(12*p-3)^6*(4-12*p) + (50:ℝ)/2187*(12*p-3)^7 := by
    ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

private lemma good_mass_bound (g : Fin 10 → Bool) (p : ℝ)
    (lo : 1/4 ≤ p) (hi : p ≤ 1/3) (hloss : 0 < lossCount g) :
    p ≤ ∑ x : Fin 7 → Bool, atom p x * (if good g x then (1:ℝ) else 0) := by
  have bounds := graph_bounds g
  have he : (edgeCount g:ℝ) ≤ 10 := by exact_mod_cast bounds.2.1
  have ht : (triangleCount g:ℝ) ≤ 10 := by exact_mod_cast bounds.2.2
  have hl : (5:ℝ)+(lossCount g:ℝ) ≤ 3*(edgeCount g:ℝ) := by
    exact_mod_cast bounds.1 hloss
  have hp : 0 ≤ p := by linarith
  have hq : 0 ≤ 1-p := by linarith
  have h4 : 0 ≤ 4*p-1 := by linarith
  have hE : 0 ≤ 10-(edgeCount g:ℝ) := by linarith
  have hT : 0 ≤ 10-(triangleCount g:ℝ) := by linarith
  have hL : 0 ≤ 3*(edgeCount g:ℝ)-(lossCount g:ℝ)-5 := by linarith
  rw [good_mass]
  apply (polynomial_lower p lo hi).trans
  apply sub_nonneg.mp
  have rearrange :
      (edgeCount g:ℝ)*p^2*(1-p)^5 + (35-(lossCount g:ℝ))*p^3*(1-p)^4 +
        (35-(triangleCount g:ℝ))*p^4*(1-p)^3 + 21*p^5*(1-p)^2 +
        7*p^6*(1-p) + p^7 -
      (10*p^2*(1-p)^5 + 10*p^3*(1-p)^4 + 25*p^4*(1-p)^3 +
        21*p^5*(1-p)^2 + 7*p^6*(1-p) + p^7) =
      (10-(edgeCount g:ℝ))*p^2*(1-p)^4*(4*p-1) +
      (3*(edgeCount g:ℝ)-(lossCount g:ℝ)-5)*p^3*(1-p)^4 +
      (10-(triangleCount g:ℝ))*p^4*(1-p)^3 := by ring
  rw [rearrange]
  positivity



def count (x : Fin 7 → Bool) : ℕ := ∑ i, if x i then 1 else 0

set_option maxHeartbeats 6000000 in
private lemma triple_loss_positive (g : Fin 10 → Bool) (x : Fin 7 → Bool)
    (hc : count x = 3) (hx : good g x = false) : 0 < lossCount g := by
  simp only [count, Fin.sum_univ_succ] at hc
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    cases h3 : x 3 <;> cases h4 : x 4 <;> cases h5 : x 5 <;> cases h6 : x 6
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 0) || (g 7))) && (((g 1) || (g 5))) && (((g 2) || (g 4)))) = true := by
      by_cases hy : ((((g 0) || (g 7))) && (((g 1) || (g 5))) && (((g 2) || (g 4)))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 0) || (g 8))) && (((g 1) || (g 6))) && (((g 3) || (g 4)))) = true := by
      by_cases hy : ((((g 0) || (g 8))) && (((g 1) || (g 6))) && (((g 3) || (g 4)))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 0) && (g 1) && (g 4))) && (!(g 9))) = true := by
      by_cases hy : ((((g 0) && (g 1) && (g 4))) && (!(g 9))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · have hy : ((((g 0) && (g 1) && (g 4))) && (!(g 9))) = true := by
      by_cases hy : ((((g 0) && (g 1) && (g 4))) && (!(g 9))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 0) || (g 9))) && (((g 2) || (g 6))) && (((g 3) || (g 5)))) = true := by
      by_cases hy : ((((g 0) || (g 9))) && (((g 2) || (g 6))) && (((g 3) || (g 5)))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 0) && (g 2) && (g 5))) && (!(g 8))) = true := by
      by_cases hy : ((((g 0) && (g 2) && (g 5))) && (!(g 8))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · have hy : ((((g 0) && (g 2) && (g 5))) && (!(g 8))) = true := by
      by_cases hy : ((((g 0) && (g 2) && (g 5))) && (!(g 8))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 0) && (g 3) && (g 6))) && (!(g 7))) = true := by
      by_cases hy : ((((g 0) && (g 3) && (g 6))) && (!(g 7))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · have hy : ((((g 0) && (g 3) && (g 6))) && (!(g 7))) = true := by
      by_cases hy : ((((g 0) && (g 3) && (g 6))) && (!(g 7))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [good, h0, h1, h2, h3, h4, h5, h6] at hx
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 1) || (g 9))) && (((g 2) || (g 8))) && (((g 3) || (g 7)))) = true := by
      by_cases hy : ((((g 1) || (g 9))) && (((g 2) || (g 8))) && (((g 3) || (g 7)))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 1) && (g 2) && (g 7))) && (!(g 6))) = true := by
      by_cases hy : ((((g 1) && (g 2) && (g 7))) && (!(g 6))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · have hy : ((((g 1) && (g 2) && (g 7))) && (!(g 6))) = true := by
      by_cases hy : ((((g 1) && (g 2) && (g 7))) && (!(g 6))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 1) && (g 3) && (g 8))) && (!(g 5))) = true := by
      by_cases hy : ((((g 1) && (g 3) && (g 8))) && (!(g 5))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · have hy : ((((g 1) && (g 3) && (g 8))) && (!(g 5))) = true := by
      by_cases hy : ((((g 1) && (g 3) && (g 8))) && (!(g 5))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [good, h0, h1, h2, h3, h4, h5, h6] at hx
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 2) && (g 3) && (g 9))) && (!(g 4))) = true := by
      by_cases hy : ((((g 2) && (g 3) && (g 9))) && (!(g 4))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · have hy : ((((g 2) && (g 3) && (g 9))) && (!(g 4))) = true := by
      by_cases hy : ((((g 2) && (g 3) && (g 9))) && (!(g 4))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [good, h0, h1, h2, h3, h4, h5, h6] at hx
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [good, h0, h1, h2, h3, h4, h5, h6] at hx
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 4) || (g 9))) && (((g 5) || (g 8))) && (((g 6) || (g 7)))) = true := by
      by_cases hy : ((((g 4) || (g 9))) && (((g 5) || (g 8))) && (((g 6) || (g 7)))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 4) && (g 5) && (g 7))) && (!(g 3))) = true := by
      by_cases hy : ((((g 4) && (g 5) && (g 7))) && (!(g 3))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · have hy : ((((g 4) && (g 5) && (g 7))) && (!(g 3))) = true := by
      by_cases hy : ((((g 4) && (g 5) && (g 7))) && (!(g 3))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 4) && (g 6) && (g 8))) && (!(g 2))) = true := by
      by_cases hy : ((((g 4) && (g 6) && (g 8))) && (!(g 2))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · have hy : ((((g 4) && (g 6) && (g 8))) && (!(g 2))) = true := by
      by_cases hy : ((((g 4) && (g 6) && (g 8))) && (!(g 2))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [good, h0, h1, h2, h3, h4, h5, h6] at hx
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 5) && (g 6) && (g 9))) && (!(g 1))) = true := by
      by_cases hy : ((((g 5) && (g 6) && (g 9))) && (!(g 1))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · have hy : ((((g 5) && (g 6) && (g 9))) && (!(g 1))) = true := by
      by_cases hy : ((((g 5) && (g 6) && (g 9))) && (!(g 1))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [good, h0, h1, h2, h3, h4, h5, h6] at hx
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [good, h0, h1, h2, h3, h4, h5, h6] at hx
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · have hy : ((((g 7) && (g 8) && (g 9))) && (!(g 0))) = true := by
      by_cases hy : ((((g 7) && (g 8) && (g 9))) && (!(g 0))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · have hy : ((((g 7) && (g 8) && (g 9))) && (!(g 0))) = true := by
      by_cases hy : ((((g 7) && (g 8) && (g 9))) && (!(g 0))) = true
      · exact hy
      · have hf := Bool.eq_false_of_not_eq_true hy
        simp [good, h0, h1, h2, h3, h4, h5, h6, hf] at hx
    simp only [lossCount, rCount, tCount, hy, if_true]
    omega
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [good, h0, h1, h2, h3, h4, h5, h6] at hx
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [good, h0, h1, h2, h3, h4, h5, h6] at hx
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [good, h0, h1, h2, h3, h4, h5, h6] at hx
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc
  · simp [count, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6] at hc

private lemma ordered_tail (w : Fin 7 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 5+w j ≤ p ∧ w 6+w j ≤ p)
    (critical : ∃ x : Fin 7 → Bool, count x = 3 ∧ selected w x ≤ p) :
    p ≤ ∑ x : Fin 7 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  obtain ⟨x,hc,hl⟩ := critical
  have hg : good (pairGraph w p) x = false := Bool.eq_false_of_not_eq_true (by
    intro hg
    exact not_lt_of_ge hl (good_wins w p hw hs hi light isolated x hg))
  have positive := triple_loss_positive (pairGraph w p) x hc hg
  apply (good_mass_bound (pairGraph w p) p lo hi.le positive).trans
  apply Finset.sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left
  · cases hgood : good (pairGraph w p) y
    · simp [hgood]
      split <;> norm_num
    · simp [hgood, good_wins w p hw hs hi light isolated y hgood]
  · unfold atom
    apply Finset.prod_nonneg
    intro i _
    split <;> linarith


open Finset


private lemma partner_subset {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) ≤ 2*p)
    (i : Fin m) (A : Finset (Fin m)) (hi : i ∉ A)
    (hA : ∀ j ∈ A, p < w i + w j) : (∑ j ∈ A, w j) ≤ 2*p := by
  classical
  calc
    _ = ∑ j ∈ A, if j ≠ i ∧ p < w i + w j then w j else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [if_pos ⟨fun h => hi (h ▸ hj), hA j hj⟩]
    _ ≤ ∑ j, if j ≠ i ∧ p < w i + w j then w j else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ A) (by
        intro j _ _
        split
        · exact hw j
        · exact le_rfl)
    _ ≤ 2*p := hp i

private lemma nonpartner_mass {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (hs : ∑ i, w i = 1) (hp : p < 1/3)
    (hpartners : ∀ i, (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) ≤ 2*p)
    (i : Fin m) :
    p - w i < ∑ j ∈ univ.filter (fun j => j ≠ i ∧ w i + w j ≤ p), w j := by
  classical
  have heq : w i + (∑ j ∈ univ.filter (fun j => j ≠ i ∧ w i + w j ≤ p), w j) +
      (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) = 1 := by
    rw [sum_filter]
    have hone : w i = ∑ j : Fin m, if j = i then w j else 0 := by simp
    rw [hone, ← sum_add_distrib, ← sum_add_distrib, ← hs]
    apply sum_congr rfl
    intro j _
    by_cases hji : j = i
    · simp [hji]
    · by_cases hwin : p < w i + w j
      · simp [hji, hwin, not_le.mpr hwin]
      · simp [hji, hwin, le_of_not_gt hwin]
  have h := hpartners i
  linarith

private lemma median_gap {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (hs : ∑ i, w i = 1) (hp : p < 1/3) (hlight : ∀ i, w i < p)
    (hpartners : ∀ i, (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) ≤ 2*p)
    (S : Finset (Fin m)) (a b c : Fin m) (hS : S = {a,b,c})
    (hbc : w b ≤ w c) (hsum : ∑ j ∈ S, w j = p) (hTcard : Sᶜ.card = 3)
    (i : Fin m) (hi : i ∈ Sᶜ) : w b ≤ p - w i := by
  classical
  by_contra! hgap
  let N := univ.filter (fun j => j ≠ i ∧ w i + w j ≤ p)
  have hN : N ⊆ {a} := by
    intro j hj
    have hj' := (mem_filter.mp hj).2
    have hjS : j ∈ S := by
      by_contra hjS
      have hjT : j ∈ Sᶜ := mem_compl.mpr hjS
      have hsumT : ∑ k ∈ Sᶜ, w k = 1 - p := by
        have h := sum_add_sum_compl S w
        rw [hsum, hs] at h
        linarith
      have hrem : ∑ k ∈ (Sᶜ.erase i).erase j, w k = 1 - p - w i - w j := by
        have hjE : j ∈ Sᶜ.erase i := mem_erase.mpr ⟨hj'.1, hjT⟩
        have h1 := sum_erase_add Sᶜ w hi
        have h2 := sum_erase_add (Sᶜ.erase i) w hjE
        linarith
      have hjE : j ∈ Sᶜ.erase i := mem_erase.mpr ⟨hj'.1, hjT⟩
      have hcardE : ((Sᶜ.erase i).erase j).card = 1 := by
        rw [card_erase_of_mem hjE, card_erase_of_mem hi, hTcard]
      obtain ⟨k, hk⟩ := card_eq_one.mp hcardE
      rw [hk, sum_singleton] at hrem
      have hklt := hlight k
      linarith [hj'.2]
    rw [hS, mem_insert, mem_insert, mem_singleton] at hjS
    rcases hjS with rfl | rfl | rfl
    · simp
    · linarith [hj'.2]
    · linarith [hj'.2]
  have hcard : N.card ≤ 1 := (card_le_card hN).trans_eq (card_singleton a)
  have hsumN : (∑ j ∈ N, w j) ≤ p - w i := by
    calc
      _ ≤ ∑ _j ∈ N, (p - w i) := sum_le_sum (by
        intro j hj
        have h := (mem_filter.mp hj).2.2
        linarith)
      _ = (N.card : ℝ) * (p - w i) := by simp; ring
      _ ≤ 1 * (p - w i) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (by linarith [hlight i])
      _ = p - w i := one_mul _
  have h := nonpartner_mass w p hs hp hpartners i
  exact (not_lt_of_ge hsumN) h

private lemma six_obstruction {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hp : p < 1/3)
    (hlight : ∀ i, w i < p)
    (hpartners : ∀ i, (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) ≤ 2*p)
    (S : Finset (Fin m)) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hS : S = {a,b,c})
    (habw : w a ≤ w b) (hbcw : w b ≤ w c)
    (hsum : ∑ j ∈ S, w j = p) (hTcard : Sᶜ.card = 3) : False := by
  classical
  have hsumT : ∑ j ∈ Sᶜ, w j = 1 - p := by
    have h := sum_add_sum_compl S w
    rw [hsum, hs] at h
    linarith
  have hgap : ∀ i ∈ Sᶜ, w b ≤ p - w i :=
    fun i hi => median_gap w p hs hp hlight hpartners S a b c hS hbcw hsum hTcard i hi
  have hex : ∃ i ∈ Sᶜ, w i + w c ≤ p := by
    by_contra! hall
    have hcn : c ∉ Sᶜ := by simp [hS]
    have hbound := partner_subset w p (fun i => (hw i).le) hpartners c Sᶜ hcn
      (fun i hi => by linarith [hall i hi])
    rw [hsumT] at hbound
    linarith
  obtain ⟨i, hi, hci⟩ := hex
  have hcard : (Sᶜ.erase i).card = 2 := by rw [card_erase_of_mem hi, hTcard]
  have hrest : 2 * w b ≤ ∑ j ∈ Sᶜ.erase i, (p - w j) := by
    have h := sum_le_sum (s := Sᶜ.erase i) (f := fun _ => w b)
      (g := fun j => p - w j) (fun j hj => hgap j (mem_of_mem_erase hj))
    simpa [hcard] using h
  have htotal : (∑ j ∈ Sᶜ, (p - w j)) = 4*p - 1 := by
    rw [sum_sub_distrib, sum_const, hTcard, hsumT]
    norm_num
    ring
  have hsplit := sum_erase_add Sᶜ (fun j => p - w j) hi
  rw [htotal] at hsplit
  have hsum' : w a + w b + w c = p := by
    simpa [hS, hab, hac, hbc, add_assoc] using hsum
  linarith

private lemma minimum_dimension {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (_hp0 : 0 < p) (hp : p < 1/3)
    (hlight : ∀ i, w i < p)
    (hpartners : ∀ i, (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) ≤ 2*p)
    (S : Finset (Fin m)) (hsum : ∑ j ∈ S, w j = p) (hScard : 3 ≤ S.card) :
    7 ≤ m := by
  classical
  by_contra! hm
  have hsumT : ∑ j ∈ Sᶜ, w j = 1 - p := by
    have h := sum_add_sum_compl S w
    rw [hsum, hs] at h
    linarith
  have hTbound : (∑ j ∈ Sᶜ, w j) ≤ (Sᶜ.card : ℝ) * p := by
    calc
      _ ≤ ∑ _j ∈ Sᶜ, p := sum_le_sum (fun j _ => (hlight j).le)
      _ = _ := by simp
  have hTmin : 3 ≤ Sᶜ.card := by
    by_contra! hsmall
    have hcast : (Sᶜ.card : ℝ) ≤ 2 := by exact_mod_cast (show Sᶜ.card ≤ 2 by omega)
    rw [hsumT] at hTbound
    nlinarith
  have hcards : S.card + Sᶜ.card = m := by simpa using card_add_card_compl S
  have hS3 : S.card = 3 := by omega
  have hT3 : Sᶜ.card = 3 := by omega
  obtain ⟨c, hc, hmax⟩ := S.exists_max_image w (card_pos.mp (by omega))
  have hE : (S.erase c).card = 2 := by rw [card_erase_of_mem hc, hS3]
  obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp hE
  have haE : a ∈ S.erase c := by rw [hpair]; simp
  have hbE : b ∈ S.erase c := by rw [hpair]; simp
  have hac : a ≠ c := (mem_erase.mp haE).1
  have hbc : b ≠ c := (mem_erase.mp hbE).1
  have ha : a ∈ S := mem_of_mem_erase haE
  have hb : b ∈ S := mem_of_mem_erase hbE
  have hrepr : S = {a,b,c} := by
    rw [← insert_erase hc, hpair]
    ext j
    simp [or_comm, or_left_comm, or_assoc]
  rcases le_total (w a) (w b) with habw | hbaw
  · exact six_obstruction w p hw hs hp hlight hpartners S a b c hab hac hbc hrepr
      habw (hmax b hb) hsum hT3
  · have hrepr' : S = {b,a,c} := by rw [hrepr]; ext j; simp [or_comm, or_left_comm, or_assoc]
    exact six_obstruction w p hw hs hp hlight hpartners S b a c hab.symm hbc hac hrepr'
      hbaw (hmax a ha) hsum hT3


open Finset

private lemma two_isolated (w : Fin 7 → ℝ) (p : ℝ)
    (hs : ∑ i, w i = 1) (hi : p < 1/3) (light : ∀ i, w i < p)
    (partners : ∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p) :
    ∃ a b : Fin 7, a ≠ b ∧ ∀ j, w a+w j ≤ p ∧ w b+w j ≤ p := by
  classical
  obtain ⟨i,_,hmax⟩ := univ.exists_max_image w (by simp : (univ : Finset (Fin 7)).Nonempty)
  let N := univ.filter (fun j => j ≠ i ∧ w i+w j ≤ p)
  have mass : p-w i < ∑ j ∈ N, w j := nonpartner_mass w p hs hi partners i
  have upper : (∑ j ∈ N, w j) ≤ (N.card:ℝ)*(p-w i) := by
    calc
      _ ≤ ∑ _j ∈ N, (p-w i) := by
        apply sum_le_sum
        intro j hj
        have h := (mem_filter.mp hj).2.2
        linarith
      _ = _ := by simp; ring
  have hcard : 1 < N.card := by
    by_contra hn
    have hc : (N.card:ℝ) ≤ 1 := by exact_mod_cast (show N.card ≤ 1 by omega)
    have hp : 0 ≤ p-w i := by linarith [light i]
    have hh := mul_le_mul_of_nonneg_right hc hp
    linarith
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hcard
  refine ⟨a,b,hab,fun j => ?_⟩
  have hA := (mem_filter.mp ha).2.2
  have hB := (mem_filter.mp hb).2.2
  have hj := hmax j (mem_univ j)
  constructor <;> linarith

private lemma permute_tail (w : Fin 7 → ℝ) (p : ℝ) (e : Fin 7 ≃ Fin 7) :
    (∑ x : Fin 7 → Bool, atom p x *
      (if p < selected (fun i => w (e i)) x then (1:ℝ) else 0)) =
    ∑ x : Fin 7 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  let f := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp f (fun x => atom p x *
    (if p < selected (fun i => w (e i)) x then (1:ℝ) else 0))]
  apply sum_congr rfl
  intro x _
  have fx : f x = fun i => x (e i) := rfl
  rw [fx]
  have ha : atom p (fun i => x (e i)) = atom p x :=
    Equiv.prod_comp e (fun i => if x i then p else 1-p)
  have hw : selected (fun i => w (e i)) (fun i => x (e i)) = selected w x :=
    Equiv.sum_comp e (fun i => if x i then w i else 0)
  rw [ha,hw]

private lemma seven_tail (w : Fin 7 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (partners : ∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p)
    (critical : ∃ x : Fin 7 → Bool, count x = 3 ∧ selected w x ≤ p) :
    p ≤ ∑ x : Fin 7 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  obtain ⟨a,b,hab,isolated⟩ := two_isolated w p hs hi light partners
  let sigma := Equiv.swap (5:Fin 7) a
  let c := sigma b
  have hc : (5:Fin 7) ≠ c := by
    intro h
    have hh := congrArg sigma h
    have : a = b := by simpa [sigma,c] using hh
    exact hab this
  let tau := Equiv.swap (6:Fin 7) c
  let e : Fin 7 ≃ Fin 7 := tau.trans sigma
  have e5 : e 5 = a := by
    change sigma (tau 5) = a
    rw [show tau 5 = 5 from Equiv.swap_apply_of_ne_of_ne (by decide) hc]
    exact Equiv.swap_apply_left _ _
  have e6 : e 6 = b := by simp [e,tau,sigma,c]
  have hs' : (∑ i, w (e i)) = 1 := (Equiv.sum_comp e w).trans hs
  have hi' : ∀ j, w (e 5)+w (e j) ≤ p ∧ w (e 6)+w (e j) ≤ p := by
    intro j
    simpa [e5,e6] using isolated (e j)
  have crit' : ∃ x : Fin 7 → Bool, count x = 3 ∧ selected (fun i => w (e i)) x ≤ p := by
    obtain ⟨x,hcx,hsx⟩ := critical
    refine ⟨fun i => x (e i), ?_, ?_⟩
    · exact (Equiv.sum_comp e (fun i => if x i then (1:ℕ) else 0)).trans hcx
    · have eq : selected (fun i => w (e i)) (fun i => x (e i)) = selected w x :=
        Equiv.sum_comp e (fun i => if x i then w i else 0)
      rw [eq]
      exact hsx
  have result := ordered_tail (fun i => w (e i)) p (fun i => hw (e i)) hs' lo hi
    (fun i => light (e i)) hi' crit'
  rwa [permute_tail] at result

private lemma critical_subset_tail (w : Fin 7 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (partners : ∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p)
    (S : Finset (Fin 7)) (hcard : 3 ≤ S.card) (hp : (∑ i ∈ S, w i) = p) :
    p ≤ ∑ x : Fin 7 → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) <
        ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  classical
  obtain ⟨A,hAS,hAc⟩ := exists_subset_card_eq hcard
  have hc : count (fun i => decide (i ∈ A)) = 3 := by
    simpa [count] using hAc
  have hsel : selected w (fun i => decide (i ∈ A)) ≤ p := by
    simp only [selected, decide_eq_true_eq]
    have hh : (∑ i ∈ A, w i) ≤ ∑ i ∈ S, w i :=
      sum_le_sum_of_subset_of_nonneg hAS (fun i _ _ => hw i)
    simpa [hp] using hh
  have result := seven_tail w p hw hs lo hi light partners ⟨_,hc,hsel⟩
  have event (x : Fin 7 → Bool) :
      (p < selected w x) ↔
      ((∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0) := by
    have split : selected w x = (∑ i ∈ S, if x i then w i else 0) +
        ∑ i ∈ Sᶜ, if x i then w i else 0 := (S.sum_add_sum_compl _).symm
    have total : (∑ i ∈ S, if x i then w i else 0) +
        (∑ i ∈ S, if x i then 0 else w i) = p := by
      rw [← sum_add_distrib, ← hp]
      apply sum_congr rfl
      intro i _
      cases x i <;> simp
    rw [split]
    constructor <;> intro h <;> linarith
  simpa only [atom, event] using result


end BernoulliSevenFull


namespace BernoulliEight

open Finset

noncomputable def atom {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, if x i then p else 1-p

noncomputable def selected (w : Fin 8 → ℝ) (x : Fin 8 → Bool) : ℝ :=
  ∑ i, if x i then w i else 0

noncomputable def triSum (w : Fin 8 → ℝ) : Fin 56 → ℝ :=
  ![w 0 + w 1 + w 2,
    w 0 + w 1 + w 3,
    w 0 + w 1 + w 4,
    w 0 + w 1 + w 5,
    w 0 + w 1 + w 6,
    w 0 + w 1 + w 7,
    w 0 + w 2 + w 3,
    w 0 + w 2 + w 4,
    w 0 + w 2 + w 5,
    w 0 + w 2 + w 6,
    w 0 + w 2 + w 7,
    w 0 + w 3 + w 4,
    w 0 + w 3 + w 5,
    w 0 + w 3 + w 6,
    w 0 + w 3 + w 7,
    w 0 + w 4 + w 5,
    w 0 + w 4 + w 6,
    w 0 + w 4 + w 7,
    w 0 + w 5 + w 6,
    w 0 + w 5 + w 7,
    w 0 + w 6 + w 7,
    w 1 + w 2 + w 3,
    w 1 + w 2 + w 4,
    w 1 + w 2 + w 5,
    w 1 + w 2 + w 6,
    w 1 + w 2 + w 7,
    w 1 + w 3 + w 4,
    w 1 + w 3 + w 5,
    w 1 + w 3 + w 6,
    w 1 + w 3 + w 7,
    w 1 + w 4 + w 5,
    w 1 + w 4 + w 6,
    w 1 + w 4 + w 7,
    w 1 + w 5 + w 6,
    w 1 + w 5 + w 7,
    w 1 + w 6 + w 7,
    w 2 + w 3 + w 4,
    w 2 + w 3 + w 5,
    w 2 + w 3 + w 6,
    w 2 + w 3 + w 7,
    w 2 + w 4 + w 5,
    w 2 + w 4 + w 6,
    w 2 + w 4 + w 7,
    w 2 + w 5 + w 6,
    w 2 + w 5 + w 7,
    w 2 + w 6 + w 7,
    w 3 + w 4 + w 5,
    w 3 + w 4 + w 6,
    w 3 + w 4 + w 7,
    w 3 + w 5 + w 6,
    w 3 + w 5 + w 7,
    w 3 + w 6 + w 7,
    w 4 + w 5 + w 6,
    w 4 + w 5 + w 7,
    w 4 + w 6 + w 7,
    w 5 + w 6 + w 7]

noncomputable def loss (w : Fin 8 → ℝ) (p : ℝ) (i : Fin 56) : ℝ :=
  if triSum w i ≤ p then 1 else 0

noncomputable def lossTotal (z : Fin 56 → ℝ) : ℝ :=
  z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7 + z 8 + z 9 + z 10 + z 11 + z 12 + z 13 + z 14 + z 15 + z 16 + z 17 + z 18 + z 19 + z 20 + z 21 + z 22 + z 23 + z 24 + z 25 + z 26 + z 27 + z 28 + z 29 + z 30 + z 31 + z 32 + z 33 + z 34 + z 35 + z 36 + z 37 + z 38 + z 39 + z 40 + z 41 + z 42 + z 43 + z 44 + z 45 + z 46 + z 47 + z 48 + z 49 + z 50 + z 51 + z 52 + z 53 + z 54 + z 55

private lemma loss_le_one (w : Fin 8 → ℝ) (p : ℝ) (i : Fin 56) :
    loss w p i ≤ 1 := by unfold loss; split_ifs <;> norm_num

private lemma loss_le_zero (w : Fin 8 → ℝ) (p : ℝ) (i : Fin 56)
    (h : p < triSum w i) : loss w p i ≤ 0 := by
  simp [loss, not_le.mpr h]

private lemma loss_pair (w : Fin 8 → ℝ) (p : ℝ) (i j : Fin 56)
    (h : 2*p < triSum w i + triSum w j) : loss w p i + loss w p j ≤ 1 := by
  unfold loss
  split_ifs <;> norm_num <;> linarith

noncomputable def pairGraph (w : Fin 8 → ℝ) (p : ℝ) : Fin 15 → Bool :=
  ![decide (p < w 2+w 3), decide (p < w 2+w 4), decide (p < w 2+w 5), decide (p < w 2+w 6), decide (p < w 2+w 7), decide (p < w 3+w 4), decide (p < w 3+w 5), decide (p < w 3+w 6), decide (p < w 3+w 7), decide (p < w 4+w 5), decide (p < w 4+w 6), decide (p < w 4+w 7), decide (p < w 5+w 6), decide (p < w 5+w 7), decide (p < w 6+w 7)]

noncomputable def edgeCount (g : Fin 15 → Bool) : ℝ :=
  (if g 0 then (1:ℝ) else 0) +
  (if g 1 then (1:ℝ) else 0) +
  (if g 2 then (1:ℝ) else 0) +
  (if g 3 then (1:ℝ) else 0) +
  (if g 4 then (1:ℝ) else 0) +
  (if g 5 then (1:ℝ) else 0) +
  (if g 6 then (1:ℝ) else 0) +
  (if g 7 then (1:ℝ) else 0) +
  (if g 8 then (1:ℝ) else 0) +
  (if g 9 then (1:ℝ) else 0) +
  (if g 10 then (1:ℝ) else 0) +
  (if g 11 then (1:ℝ) else 0) +
  (if g 12 then (1:ℝ) else 0) +
  (if g 13 then (1:ℝ) else 0) +
  (if g 14 then (1:ℝ) else 0)

noncomputable def quadLoss (g : Fin 15 → Bool) : ℝ :=
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 0))) && (((g 9) || (g 14))) && (((g 10) || (g 13))) && (((g 11) || (g 12)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 1))) && (((g 6) || (g 14))) && (((g 7) || (g 13))) && (((g 8) || (g 12)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 2))) && (((g 5) || (g 14))) && (((g 7) || (g 11))) && (((g 8) || (g 10)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 3))) && (((g 5) || (g 13))) && (((g 6) || (g 11))) && (((g 8) || (g 9)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 4))) && (((g 5) || (g 12))) && (((g 6) || (g 10))) && (((g 7) || (g 9)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 5))) && (((g 2) || (g 14))) && (((g 3) || (g 13))) && (((g 4) || (g 12)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 6))) && (((g 1) || (g 14))) && (((g 3) || (g 11))) && (((g 4) || (g 10)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 7))) && (((g 1) || (g 13))) && (((g 2) || (g 11))) && (((g 4) || (g 9)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 8))) && (((g 1) || (g 12))) && (((g 2) || (g 10))) && (((g 3) || (g 9)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 9))) && (((g 0) || (g 14))) && (((g 3) || (g 8))) && (((g 4) || (g 7)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 10))) && (((g 0) || (g 13))) && (((g 2) || (g 8))) && (((g 4) || (g 6)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 11))) && (((g 0) || (g 12))) && (((g 2) || (g 7))) && (((g 3) || (g 6)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 12))) && (((g 0) || (g 11))) && (((g 1) || (g 8))) && (((g 4) || (g 5)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 13))) && (((g 0) || (g 10))) && (((g 1) || (g 7))) && (((g 3) || (g 5)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (false) || (false) || (g 14))) && (((g 0) || (g 9))) && (((g 1) || (g 6))) && (((g 2) || (g 5)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 0) || (g 1) || (g 5))) && (((false) || (g 14))) && (((false) || (g 13))) && (((false) || (g 12)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 0) || (g 2) || (g 6))) && (((false) || (g 14))) && (((false) || (g 11))) && (((false) || (g 10)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 0) || (g 3) || (g 7))) && (((false) || (g 13))) && (((false) || (g 11))) && (((false) || (g 9)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 0) || (g 4) || (g 8))) && (((false) || (g 12))) && (((false) || (g 10))) && (((false) || (g 9)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 1) || (g 2) || (g 9))) && (((false) || (g 14))) && (((false) || (g 8))) && (((false) || (g 7)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 1) || (g 3) || (g 10))) && (((false) || (g 13))) && (((false) || (g 8))) && (((false) || (g 6)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 1) || (g 4) || (g 11))) && (((false) || (g 12))) && (((false) || (g 7))) && (((false) || (g 6)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 2) || (g 3) || (g 12))) && (((false) || (g 11))) && (((false) || (g 8))) && (((false) || (g 5)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 2) || (g 4) || (g 13))) && (((false) || (g 10))) && (((false) || (g 7))) && (((false) || (g 5)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 3) || (g 4) || (g 14))) && (((false) || (g 9))) && (((false) || (g 6))) && (((false) || (g 5)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 5) || (g 6) || (g 9))) && (((false) || (g 14))) && (((false) || (g 4))) && (((false) || (g 3)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 5) || (g 7) || (g 10))) && (((false) || (g 13))) && (((false) || (g 4))) && (((false) || (g 2)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 5) || (g 8) || (g 11))) && (((false) || (g 12))) && (((false) || (g 3))) && (((false) || (g 2)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 6) || (g 7) || (g 12))) && (((false) || (g 11))) && (((false) || (g 4))) && (((false) || (g 1)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 6) || (g 8) || (g 13))) && (((false) || (g 10))) && (((false) || (g 3))) && (((false) || (g 1)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 7) || (g 8) || (g 14))) && (((false) || (g 9))) && (((false) || (g 2))) && (((false) || (g 1)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 9) || (g 10) || (g 12))) && (((false) || (g 8))) && (((false) || (g 4))) && (((false) || (g 0)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 9) || (g 11) || (g 13))) && (((false) || (g 7))) && (((false) || (g 3))) && (((false) || (g 0)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 10) || (g 11) || (g 14))) && (((false) || (g 6))) && (((false) || (g 2))) && (((false) || (g 0)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 12) || (g 13) || (g 14))) && (((false) || (g 5))) && (((false) || (g 1))) && (((false) || (g 0)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 0) || (g 1) || (g 5))) && (((false) || (g 14))) && (((false) || (g 13))) && (((false) || (g 12)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 0) || (g 2) || (g 6))) && (((false) || (g 14))) && (((false) || (g 11))) && (((false) || (g 10)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 0) || (g 3) || (g 7))) && (((false) || (g 13))) && (((false) || (g 11))) && (((false) || (g 9)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 0) || (g 4) || (g 8))) && (((false) || (g 12))) && (((false) || (g 10))) && (((false) || (g 9)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 1) || (g 2) || (g 9))) && (((false) || (g 14))) && (((false) || (g 8))) && (((false) || (g 7)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 1) || (g 3) || (g 10))) && (((false) || (g 13))) && (((false) || (g 8))) && (((false) || (g 6)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 1) || (g 4) || (g 11))) && (((false) || (g 12))) && (((false) || (g 7))) && (((false) || (g 6)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 2) || (g 3) || (g 12))) && (((false) || (g 11))) && (((false) || (g 8))) && (((false) || (g 5)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 2) || (g 4) || (g 13))) && (((false) || (g 10))) && (((false) || (g 7))) && (((false) || (g 5)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 3) || (g 4) || (g 14))) && (((false) || (g 9))) && (((false) || (g 6))) && (((false) || (g 5)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 5) || (g 6) || (g 9))) && (((false) || (g 14))) && (((false) || (g 4))) && (((false) || (g 3)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 5) || (g 7) || (g 10))) && (((false) || (g 13))) && (((false) || (g 4))) && (((false) || (g 2)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 5) || (g 8) || (g 11))) && (((false) || (g 12))) && (((false) || (g 3))) && (((false) || (g 2)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 6) || (g 7) || (g 12))) && (((false) || (g 11))) && (((false) || (g 4))) && (((false) || (g 1)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 6) || (g 8) || (g 13))) && (((false) || (g 10))) && (((false) || (g 3))) && (((false) || (g 1)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 7) || (g 8) || (g 14))) && (((false) || (g 9))) && (((false) || (g 2))) && (((false) || (g 1)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 9) || (g 10) || (g 12))) && (((false) || (g 8))) && (((false) || (g 4))) && (((false) || (g 0)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 9) || (g 11) || (g 13))) && (((false) || (g 7))) && (((false) || (g 3))) && (((false) || (g 0)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 10) || (g 11) || (g 14))) && (((false) || (g 6))) && (((false) || (g 2))) && (((false) || (g 0)))) then (1:ℝ) else 0) +
  (if ((!((false) || (false) || (false) || (g 12) || (g 13) || (g 14))) && (((false) || (g 5))) && (((false) || (g 1))) && (((false) || (g 0)))) then (1:ℝ) else 0) +
  (if ((!((g 0) || (g 1) || (g 2) || (g 5) || (g 6) || (g 9))) && (((false) || (g 14))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 0) || (g 1) || (g 3) || (g 5) || (g 7) || (g 10))) && (((false) || (g 13))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 0) || (g 1) || (g 4) || (g 5) || (g 8) || (g 11))) && (((false) || (g 12))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 0) || (g 2) || (g 3) || (g 6) || (g 7) || (g 12))) && (((false) || (g 11))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 0) || (g 2) || (g 4) || (g 6) || (g 8) || (g 13))) && (((false) || (g 10))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 0) || (g 3) || (g 4) || (g 7) || (g 8) || (g 14))) && (((false) || (g 9))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 1) || (g 2) || (g 3) || (g 9) || (g 10) || (g 12))) && (((false) || (g 8))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 1) || (g 2) || (g 4) || (g 9) || (g 11) || (g 13))) && (((false) || (g 7))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 1) || (g 3) || (g 4) || (g 10) || (g 11) || (g 14))) && (((false) || (g 6))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 2) || (g 3) || (g 4) || (g 12) || (g 13) || (g 14))) && (((false) || (g 5))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 5) || (g 6) || (g 7) || (g 9) || (g 10) || (g 12))) && (((false) || (g 4))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 5) || (g 6) || (g 8) || (g 9) || (g 11) || (g 13))) && (((false) || (g 3))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 5) || (g 7) || (g 8) || (g 10) || (g 11) || (g 14))) && (((false) || (g 2))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 6) || (g 7) || (g 8) || (g 12) || (g 13) || (g 14))) && (((false) || (g 1))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0) +
  (if ((!((g 9) || (g 10) || (g 11) || (g 12) || (g 13) || (g 14))) && (((false) || (g 0))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)

noncomputable def triangleCount (g : Fin 15 → Bool) : ℝ :=
  (if ((g 0) && (g 1) && (g 5)) then (1:ℝ) else 0) +
  (if ((g 0) && (g 2) && (g 6)) then (1:ℝ) else 0) +
  (if ((g 0) && (g 3) && (g 7)) then (1:ℝ) else 0) +
  (if ((g 0) && (g 4) && (g 8)) then (1:ℝ) else 0) +
  (if ((g 1) && (g 2) && (g 9)) then (1:ℝ) else 0) +
  (if ((g 1) && (g 3) && (g 10)) then (1:ℝ) else 0) +
  (if ((g 1) && (g 4) && (g 11)) then (1:ℝ) else 0) +
  (if ((g 2) && (g 3) && (g 12)) then (1:ℝ) else 0) +
  (if ((g 2) && (g 4) && (g 13)) then (1:ℝ) else 0) +
  (if ((g 3) && (g 4) && (g 14)) then (1:ℝ) else 0) +
  (if ((g 5) && (g 6) && (g 9)) then (1:ℝ) else 0) +
  (if ((g 5) && (g 7) && (g 10)) then (1:ℝ) else 0) +
  (if ((g 5) && (g 8) && (g 11)) then (1:ℝ) else 0) +
  (if ((g 6) && (g 7) && (g 12)) then (1:ℝ) else 0) +
  (if ((g 6) && (g 8) && (g 13)) then (1:ℝ) else 0) +
  (if ((g 7) && (g 8) && (g 14)) then (1:ℝ) else 0) +
  (if ((g 9) && (g 10) && (g 12)) then (1:ℝ) else 0) +
  (if ((g 9) && (g 11) && (g 13)) then (1:ℝ) else 0) +
  (if ((g 10) && (g 11) && (g 14)) then (1:ℝ) else 0) +
  (if ((g 12) && (g 13) && (g 14)) then (1:ℝ) else 0)

noncomputable def good (g : Fin 15 → Bool) (z : Fin 56 → ℝ) (x : Fin 8 → Bool) : ℝ :=
  match x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7 with
  | false, false, false, false, false, false, false, false => 0
  | false, false, false, false, false, false, false, true => 0
  | false, false, false, false, false, false, true, false => 0
  | false, false, false, false, false, false, true, true => (if g 14 then (1:ℝ) else 0)
  | false, false, false, false, false, true, false, false => 0
  | false, false, false, false, false, true, false, true => (if g 13 then (1:ℝ) else 0)
  | false, false, false, false, false, true, true, false => (if g 12 then (1:ℝ) else 0)
  | false, false, false, false, false, true, true, true => 1-z 55
  | false, false, false, false, true, false, false, false => 0
  | false, false, false, false, true, false, false, true => (if g 11 then (1:ℝ) else 0)
  | false, false, false, false, true, false, true, false => (if g 10 then (1:ℝ) else 0)
  | false, false, false, false, true, false, true, true => 1-z 54
  | false, false, false, false, true, true, false, false => (if g 9 then (1:ℝ) else 0)
  | false, false, false, false, true, true, false, true => 1-z 53
  | false, false, false, false, true, true, true, false => 1-z 52
  | false, false, false, false, true, true, true, true => 1-(if ((!((g 9) || (g 10) || (g 11) || (g 12) || (g 13) || (g 14))) && (((false) || (g 0))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, false, true, false, false, false, false => 0
  | false, false, false, true, false, false, false, true => (if g 8 then (1:ℝ) else 0)
  | false, false, false, true, false, false, true, false => (if g 7 then (1:ℝ) else 0)
  | false, false, false, true, false, false, true, true => 1-z 51
  | false, false, false, true, false, true, false, false => (if g 6 then (1:ℝ) else 0)
  | false, false, false, true, false, true, false, true => 1-z 50
  | false, false, false, true, false, true, true, false => 1-z 49
  | false, false, false, true, false, true, true, true => 1-(if ((!((g 6) || (g 7) || (g 8) || (g 12) || (g 13) || (g 14))) && (((false) || (g 1))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, false, true, true, false, false, false => (if g 5 then (1:ℝ) else 0)
  | false, false, false, true, true, false, false, true => 1-z 48
  | false, false, false, true, true, false, true, false => 1-z 47
  | false, false, false, true, true, false, true, true => 1-(if ((!((g 5) || (g 7) || (g 8) || (g 10) || (g 11) || (g 14))) && (((false) || (g 2))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, false, true, true, true, false, false => 1-z 46
  | false, false, false, true, true, true, false, true => 1-(if ((!((g 5) || (g 6) || (g 8) || (g 9) || (g 11) || (g 13))) && (((false) || (g 3))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, false, true, true, true, true, false => 1-(if ((!((g 5) || (g 6) || (g 7) || (g 9) || (g 10) || (g 12))) && (((false) || (g 4))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, false, true, true, true, true, true => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
  | false, false, true, false, false, false, false, false => 0
  | false, false, true, false, false, false, false, true => (if g 4 then (1:ℝ) else 0)
  | false, false, true, false, false, false, true, false => (if g 3 then (1:ℝ) else 0)
  | false, false, true, false, false, false, true, true => 1-z 45
  | false, false, true, false, false, true, false, false => (if g 2 then (1:ℝ) else 0)
  | false, false, true, false, false, true, false, true => 1-z 44
  | false, false, true, false, false, true, true, false => 1-z 43
  | false, false, true, false, false, true, true, true => 1-(if ((!((g 2) || (g 3) || (g 4) || (g 12) || (g 13) || (g 14))) && (((false) || (g 5))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, true, false, true, false, false, false => (if g 1 then (1:ℝ) else 0)
  | false, false, true, false, true, false, false, true => 1-z 42
  | false, false, true, false, true, false, true, false => 1-z 41
  | false, false, true, false, true, false, true, true => 1-(if ((!((g 1) || (g 3) || (g 4) || (g 10) || (g 11) || (g 14))) && (((false) || (g 6))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, true, false, true, true, false, false => 1-z 40
  | false, false, true, false, true, true, false, true => 1-(if ((!((g 1) || (g 2) || (g 4) || (g 9) || (g 11) || (g 13))) && (((false) || (g 7))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, true, false, true, true, true, false => 1-(if ((!((g 1) || (g 2) || (g 3) || (g 9) || (g 10) || (g 12))) && (((false) || (g 8))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, true, false, true, true, true, true => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
  | false, false, true, true, false, false, false, false => (if g 0 then (1:ℝ) else 0)
  | false, false, true, true, false, false, false, true => 1-z 39
  | false, false, true, true, false, false, true, false => 1-z 38
  | false, false, true, true, false, false, true, true => 1-(if ((!((g 0) || (g 3) || (g 4) || (g 7) || (g 8) || (g 14))) && (((false) || (g 9))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, true, true, false, true, false, false => 1-z 37
  | false, false, true, true, false, true, false, true => 1-(if ((!((g 0) || (g 2) || (g 4) || (g 6) || (g 8) || (g 13))) && (((false) || (g 10))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, true, true, false, true, true, false => 1-(if ((!((g 0) || (g 2) || (g 3) || (g 6) || (g 7) || (g 12))) && (((false) || (g 11))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, true, true, false, true, true, true => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
  | false, false, true, true, true, false, false, false => 1-z 36
  | false, false, true, true, true, false, false, true => 1-(if ((!((g 0) || (g 1) || (g 4) || (g 5) || (g 8) || (g 11))) && (((false) || (g 12))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, true, true, true, false, true, false => 1-(if ((!((g 0) || (g 1) || (g 3) || (g 5) || (g 7) || (g 10))) && (((false) || (g 13))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, true, true, true, false, true, true => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
  | false, false, true, true, true, true, false, false => 1-(if ((!((g 0) || (g 1) || (g 2) || (g 5) || (g 6) || (g 9))) && (((false) || (g 14))) && (((false) || (false))) && (((false) || (false)))) then (1:ℝ) else 0)
  | false, false, true, true, true, true, false, true => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
  | false, false, true, true, true, true, true, false => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
  | false, false, true, true, true, true, true, true => 1
  | false, true, false, false, false, false, false, false => 0
  | false, true, false, false, false, false, false, true => (if false then (1:ℝ) else 0)
  | false, true, false, false, false, false, true, false => (if false then (1:ℝ) else 0)
  | false, true, false, false, false, false, true, true => 1-z 35
  | false, true, false, false, false, true, false, false => (if false then (1:ℝ) else 0)
  | false, true, false, false, false, true, false, true => 1-z 34
  | false, true, false, false, false, true, true, false => 1-z 33
  | false, true, false, false, false, true, true, true => 1-(if ((!((false) || (false) || (false) || (g 12) || (g 13) || (g 14))) && (((false) || (g 5))) && (((false) || (g 1))) && (((false) || (g 0)))) then (1:ℝ) else 0)
  | false, true, false, false, true, false, false, false => (if false then (1:ℝ) else 0)
  | false, true, false, false, true, false, false, true => 1-z 32
  | false, true, false, false, true, false, true, false => 1-z 31
  | false, true, false, false, true, false, true, true => 1-(if ((!((false) || (false) || (false) || (g 10) || (g 11) || (g 14))) && (((false) || (g 6))) && (((false) || (g 2))) && (((false) || (g 0)))) then (1:ℝ) else 0)
  | false, true, false, false, true, true, false, false => 1-z 30
  | false, true, false, false, true, true, false, true => 1-(if ((!((false) || (false) || (false) || (g 9) || (g 11) || (g 13))) && (((false) || (g 7))) && (((false) || (g 3))) && (((false) || (g 0)))) then (1:ℝ) else 0)
  | false, true, false, false, true, true, true, false => 1-(if ((!((false) || (false) || (false) || (g 9) || (g 10) || (g 12))) && (((false) || (g 8))) && (((false) || (g 4))) && (((false) || (g 0)))) then (1:ℝ) else 0)
  | false, true, false, false, true, true, true, true => 1-(if ((false) && (false) && (g 0)) then (1:ℝ) else 0)
  | false, true, false, true, false, false, false, false => (if false then (1:ℝ) else 0)
  | false, true, false, true, false, false, false, true => 1-z 29
  | false, true, false, true, false, false, true, false => 1-z 28
  | false, true, false, true, false, false, true, true => 1-(if ((!((false) || (false) || (false) || (g 7) || (g 8) || (g 14))) && (((false) || (g 9))) && (((false) || (g 2))) && (((false) || (g 1)))) then (1:ℝ) else 0)
  | false, true, false, true, false, true, false, false => 1-z 27
  | false, true, false, true, false, true, false, true => 1-(if ((!((false) || (false) || (false) || (g 6) || (g 8) || (g 13))) && (((false) || (g 10))) && (((false) || (g 3))) && (((false) || (g 1)))) then (1:ℝ) else 0)
  | false, true, false, true, false, true, true, false => 1-(if ((!((false) || (false) || (false) || (g 6) || (g 7) || (g 12))) && (((false) || (g 11))) && (((false) || (g 4))) && (((false) || (g 1)))) then (1:ℝ) else 0)
  | false, true, false, true, false, true, true, true => 1-(if ((false) && (false) && (g 1)) then (1:ℝ) else 0)
  | false, true, false, true, true, false, false, false => 1-z 26
  | false, true, false, true, true, false, false, true => 1-(if ((!((false) || (false) || (false) || (g 5) || (g 8) || (g 11))) && (((false) || (g 12))) && (((false) || (g 3))) && (((false) || (g 2)))) then (1:ℝ) else 0)
  | false, true, false, true, true, false, true, false => 1-(if ((!((false) || (false) || (false) || (g 5) || (g 7) || (g 10))) && (((false) || (g 13))) && (((false) || (g 4))) && (((false) || (g 2)))) then (1:ℝ) else 0)
  | false, true, false, true, true, false, true, true => 1-(if ((false) && (false) && (g 2)) then (1:ℝ) else 0)
  | false, true, false, true, true, true, false, false => 1-(if ((!((false) || (false) || (false) || (g 5) || (g 6) || (g 9))) && (((false) || (g 14))) && (((false) || (g 4))) && (((false) || (g 3)))) then (1:ℝ) else 0)
  | false, true, false, true, true, true, false, true => 1-(if ((false) && (false) && (g 3)) then (1:ℝ) else 0)
  | false, true, false, true, true, true, true, false => 1-(if ((false) && (false) && (g 4)) then (1:ℝ) else 0)
  | false, true, false, true, true, true, true, true => 1
  | false, true, true, false, false, false, false, false => (if false then (1:ℝ) else 0)
  | false, true, true, false, false, false, false, true => 1-z 25
  | false, true, true, false, false, false, true, false => 1-z 24
  | false, true, true, false, false, false, true, true => 1-(if ((!((false) || (false) || (false) || (g 3) || (g 4) || (g 14))) && (((false) || (g 9))) && (((false) || (g 6))) && (((false) || (g 5)))) then (1:ℝ) else 0)
  | false, true, true, false, false, true, false, false => 1-z 23
  | false, true, true, false, false, true, false, true => 1-(if ((!((false) || (false) || (false) || (g 2) || (g 4) || (g 13))) && (((false) || (g 10))) && (((false) || (g 7))) && (((false) || (g 5)))) then (1:ℝ) else 0)
  | false, true, true, false, false, true, true, false => 1-(if ((!((false) || (false) || (false) || (g 2) || (g 3) || (g 12))) && (((false) || (g 11))) && (((false) || (g 8))) && (((false) || (g 5)))) then (1:ℝ) else 0)
  | false, true, true, false, false, true, true, true => 1-(if ((false) && (false) && (g 5)) then (1:ℝ) else 0)
  | false, true, true, false, true, false, false, false => 1-z 22
  | false, true, true, false, true, false, false, true => 1-(if ((!((false) || (false) || (false) || (g 1) || (g 4) || (g 11))) && (((false) || (g 12))) && (((false) || (g 7))) && (((false) || (g 6)))) then (1:ℝ) else 0)
  | false, true, true, false, true, false, true, false => 1-(if ((!((false) || (false) || (false) || (g 1) || (g 3) || (g 10))) && (((false) || (g 13))) && (((false) || (g 8))) && (((false) || (g 6)))) then (1:ℝ) else 0)
  | false, true, true, false, true, false, true, true => 1-(if ((false) && (false) && (g 6)) then (1:ℝ) else 0)
  | false, true, true, false, true, true, false, false => 1-(if ((!((false) || (false) || (false) || (g 1) || (g 2) || (g 9))) && (((false) || (g 14))) && (((false) || (g 8))) && (((false) || (g 7)))) then (1:ℝ) else 0)
  | false, true, true, false, true, true, false, true => 1-(if ((false) && (false) && (g 7)) then (1:ℝ) else 0)
  | false, true, true, false, true, true, true, false => 1-(if ((false) && (false) && (g 8)) then (1:ℝ) else 0)
  | false, true, true, false, true, true, true, true => 1
  | false, true, true, true, false, false, false, false => 1-z 21
  | false, true, true, true, false, false, false, true => 1-(if ((!((false) || (false) || (false) || (g 0) || (g 4) || (g 8))) && (((false) || (g 12))) && (((false) || (g 10))) && (((false) || (g 9)))) then (1:ℝ) else 0)
  | false, true, true, true, false, false, true, false => 1-(if ((!((false) || (false) || (false) || (g 0) || (g 3) || (g 7))) && (((false) || (g 13))) && (((false) || (g 11))) && (((false) || (g 9)))) then (1:ℝ) else 0)
  | false, true, true, true, false, false, true, true => 1-(if ((false) && (false) && (g 9)) then (1:ℝ) else 0)
  | false, true, true, true, false, true, false, false => 1-(if ((!((false) || (false) || (false) || (g 0) || (g 2) || (g 6))) && (((false) || (g 14))) && (((false) || (g 11))) && (((false) || (g 10)))) then (1:ℝ) else 0)
  | false, true, true, true, false, true, false, true => 1-(if ((false) && (false) && (g 10)) then (1:ℝ) else 0)
  | false, true, true, true, false, true, true, false => 1-(if ((false) && (false) && (g 11)) then (1:ℝ) else 0)
  | false, true, true, true, false, true, true, true => 1
  | false, true, true, true, true, false, false, false => 1-(if ((!((false) || (false) || (false) || (g 0) || (g 1) || (g 5))) && (((false) || (g 14))) && (((false) || (g 13))) && (((false) || (g 12)))) then (1:ℝ) else 0)
  | false, true, true, true, true, false, false, true => 1-(if ((false) && (false) && (g 12)) then (1:ℝ) else 0)
  | false, true, true, true, true, false, true, false => 1-(if ((false) && (false) && (g 13)) then (1:ℝ) else 0)
  | false, true, true, true, true, false, true, true => 1
  | false, true, true, true, true, true, false, false => 1-(if ((false) && (false) && (g 14)) then (1:ℝ) else 0)
  | false, true, true, true, true, true, false, true => 1
  | false, true, true, true, true, true, true, false => 1
  | false, true, true, true, true, true, true, true => 1
  | true, false, false, false, false, false, false, false => 0
  | true, false, false, false, false, false, false, true => (if false then (1:ℝ) else 0)
  | true, false, false, false, false, false, true, false => (if false then (1:ℝ) else 0)
  | true, false, false, false, false, false, true, true => 1-z 20
  | true, false, false, false, false, true, false, false => (if false then (1:ℝ) else 0)
  | true, false, false, false, false, true, false, true => 1-z 19
  | true, false, false, false, false, true, true, false => 1-z 18
  | true, false, false, false, false, true, true, true => 1-(if ((!((false) || (false) || (false) || (g 12) || (g 13) || (g 14))) && (((false) || (g 5))) && (((false) || (g 1))) && (((false) || (g 0)))) then (1:ℝ) else 0)
  | true, false, false, false, true, false, false, false => (if false then (1:ℝ) else 0)
  | true, false, false, false, true, false, false, true => 1-z 17
  | true, false, false, false, true, false, true, false => 1-z 16
  | true, false, false, false, true, false, true, true => 1-(if ((!((false) || (false) || (false) || (g 10) || (g 11) || (g 14))) && (((false) || (g 6))) && (((false) || (g 2))) && (((false) || (g 0)))) then (1:ℝ) else 0)
  | true, false, false, false, true, true, false, false => 1-z 15
  | true, false, false, false, true, true, false, true => 1-(if ((!((false) || (false) || (false) || (g 9) || (g 11) || (g 13))) && (((false) || (g 7))) && (((false) || (g 3))) && (((false) || (g 0)))) then (1:ℝ) else 0)
  | true, false, false, false, true, true, true, false => 1-(if ((!((false) || (false) || (false) || (g 9) || (g 10) || (g 12))) && (((false) || (g 8))) && (((false) || (g 4))) && (((false) || (g 0)))) then (1:ℝ) else 0)
  | true, false, false, false, true, true, true, true => 1-(if ((false) && (false) && (g 0)) then (1:ℝ) else 0)
  | true, false, false, true, false, false, false, false => (if false then (1:ℝ) else 0)
  | true, false, false, true, false, false, false, true => 1-z 14
  | true, false, false, true, false, false, true, false => 1-z 13
  | true, false, false, true, false, false, true, true => 1-(if ((!((false) || (false) || (false) || (g 7) || (g 8) || (g 14))) && (((false) || (g 9))) && (((false) || (g 2))) && (((false) || (g 1)))) then (1:ℝ) else 0)
  | true, false, false, true, false, true, false, false => 1-z 12
  | true, false, false, true, false, true, false, true => 1-(if ((!((false) || (false) || (false) || (g 6) || (g 8) || (g 13))) && (((false) || (g 10))) && (((false) || (g 3))) && (((false) || (g 1)))) then (1:ℝ) else 0)
  | true, false, false, true, false, true, true, false => 1-(if ((!((false) || (false) || (false) || (g 6) || (g 7) || (g 12))) && (((false) || (g 11))) && (((false) || (g 4))) && (((false) || (g 1)))) then (1:ℝ) else 0)
  | true, false, false, true, false, true, true, true => 1-(if ((false) && (false) && (g 1)) then (1:ℝ) else 0)
  | true, false, false, true, true, false, false, false => 1-z 11
  | true, false, false, true, true, false, false, true => 1-(if ((!((false) || (false) || (false) || (g 5) || (g 8) || (g 11))) && (((false) || (g 12))) && (((false) || (g 3))) && (((false) || (g 2)))) then (1:ℝ) else 0)
  | true, false, false, true, true, false, true, false => 1-(if ((!((false) || (false) || (false) || (g 5) || (g 7) || (g 10))) && (((false) || (g 13))) && (((false) || (g 4))) && (((false) || (g 2)))) then (1:ℝ) else 0)
  | true, false, false, true, true, false, true, true => 1-(if ((false) && (false) && (g 2)) then (1:ℝ) else 0)
  | true, false, false, true, true, true, false, false => 1-(if ((!((false) || (false) || (false) || (g 5) || (g 6) || (g 9))) && (((false) || (g 14))) && (((false) || (g 4))) && (((false) || (g 3)))) then (1:ℝ) else 0)
  | true, false, false, true, true, true, false, true => 1-(if ((false) && (false) && (g 3)) then (1:ℝ) else 0)
  | true, false, false, true, true, true, true, false => 1-(if ((false) && (false) && (g 4)) then (1:ℝ) else 0)
  | true, false, false, true, true, true, true, true => 1
  | true, false, true, false, false, false, false, false => (if false then (1:ℝ) else 0)
  | true, false, true, false, false, false, false, true => 1-z 10
  | true, false, true, false, false, false, true, false => 1-z 9
  | true, false, true, false, false, false, true, true => 1-(if ((!((false) || (false) || (false) || (g 3) || (g 4) || (g 14))) && (((false) || (g 9))) && (((false) || (g 6))) && (((false) || (g 5)))) then (1:ℝ) else 0)
  | true, false, true, false, false, true, false, false => 1-z 8
  | true, false, true, false, false, true, false, true => 1-(if ((!((false) || (false) || (false) || (g 2) || (g 4) || (g 13))) && (((false) || (g 10))) && (((false) || (g 7))) && (((false) || (g 5)))) then (1:ℝ) else 0)
  | true, false, true, false, false, true, true, false => 1-(if ((!((false) || (false) || (false) || (g 2) || (g 3) || (g 12))) && (((false) || (g 11))) && (((false) || (g 8))) && (((false) || (g 5)))) then (1:ℝ) else 0)
  | true, false, true, false, false, true, true, true => 1-(if ((false) && (false) && (g 5)) then (1:ℝ) else 0)
  | true, false, true, false, true, false, false, false => 1-z 7
  | true, false, true, false, true, false, false, true => 1-(if ((!((false) || (false) || (false) || (g 1) || (g 4) || (g 11))) && (((false) || (g 12))) && (((false) || (g 7))) && (((false) || (g 6)))) then (1:ℝ) else 0)
  | true, false, true, false, true, false, true, false => 1-(if ((!((false) || (false) || (false) || (g 1) || (g 3) || (g 10))) && (((false) || (g 13))) && (((false) || (g 8))) && (((false) || (g 6)))) then (1:ℝ) else 0)
  | true, false, true, false, true, false, true, true => 1-(if ((false) && (false) && (g 6)) then (1:ℝ) else 0)
  | true, false, true, false, true, true, false, false => 1-(if ((!((false) || (false) || (false) || (g 1) || (g 2) || (g 9))) && (((false) || (g 14))) && (((false) || (g 8))) && (((false) || (g 7)))) then (1:ℝ) else 0)
  | true, false, true, false, true, true, false, true => 1-(if ((false) && (false) && (g 7)) then (1:ℝ) else 0)
  | true, false, true, false, true, true, true, false => 1-(if ((false) && (false) && (g 8)) then (1:ℝ) else 0)
  | true, false, true, false, true, true, true, true => 1
  | true, false, true, true, false, false, false, false => 1-z 6
  | true, false, true, true, false, false, false, true => 1-(if ((!((false) || (false) || (false) || (g 0) || (g 4) || (g 8))) && (((false) || (g 12))) && (((false) || (g 10))) && (((false) || (g 9)))) then (1:ℝ) else 0)
  | true, false, true, true, false, false, true, false => 1-(if ((!((false) || (false) || (false) || (g 0) || (g 3) || (g 7))) && (((false) || (g 13))) && (((false) || (g 11))) && (((false) || (g 9)))) then (1:ℝ) else 0)
  | true, false, true, true, false, false, true, true => 1-(if ((false) && (false) && (g 9)) then (1:ℝ) else 0)
  | true, false, true, true, false, true, false, false => 1-(if ((!((false) || (false) || (false) || (g 0) || (g 2) || (g 6))) && (((false) || (g 14))) && (((false) || (g 11))) && (((false) || (g 10)))) then (1:ℝ) else 0)
  | true, false, true, true, false, true, false, true => 1-(if ((false) && (false) && (g 10)) then (1:ℝ) else 0)
  | true, false, true, true, false, true, true, false => 1-(if ((false) && (false) && (g 11)) then (1:ℝ) else 0)
  | true, false, true, true, false, true, true, true => 1
  | true, false, true, true, true, false, false, false => 1-(if ((!((false) || (false) || (false) || (g 0) || (g 1) || (g 5))) && (((false) || (g 14))) && (((false) || (g 13))) && (((false) || (g 12)))) then (1:ℝ) else 0)
  | true, false, true, true, true, false, false, true => 1-(if ((false) && (false) && (g 12)) then (1:ℝ) else 0)
  | true, false, true, true, true, false, true, false => 1-(if ((false) && (false) && (g 13)) then (1:ℝ) else 0)
  | true, false, true, true, true, false, true, true => 1
  | true, false, true, true, true, true, false, false => 1-(if ((false) && (false) && (g 14)) then (1:ℝ) else 0)
  | true, false, true, true, true, true, false, true => 1
  | true, false, true, true, true, true, true, false => 1
  | true, false, true, true, true, true, true, true => 1
  | true, true, false, false, false, false, false, false => (if false then (1:ℝ) else 0)
  | true, true, false, false, false, false, false, true => 1-z 5
  | true, true, false, false, false, false, true, false => 1-z 4
  | true, true, false, false, false, false, true, true => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 14))) && (((g 0) || (g 9))) && (((g 1) || (g 6))) && (((g 2) || (g 5)))) then (1:ℝ) else 0)
  | true, true, false, false, false, true, false, false => 1-z 3
  | true, true, false, false, false, true, false, true => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 13))) && (((g 0) || (g 10))) && (((g 1) || (g 7))) && (((g 3) || (g 5)))) then (1:ℝ) else 0)
  | true, true, false, false, false, true, true, false => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 12))) && (((g 0) || (g 11))) && (((g 1) || (g 8))) && (((g 4) || (g 5)))) then (1:ℝ) else 0)
  | true, true, false, false, false, true, true, true => 1-(if ((g 0) && (g 1) && (g 5)) then (1:ℝ) else 0)
  | true, true, false, false, true, false, false, false => 1-z 2
  | true, true, false, false, true, false, false, true => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 11))) && (((g 0) || (g 12))) && (((g 2) || (g 7))) && (((g 3) || (g 6)))) then (1:ℝ) else 0)
  | true, true, false, false, true, false, true, false => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 10))) && (((g 0) || (g 13))) && (((g 2) || (g 8))) && (((g 4) || (g 6)))) then (1:ℝ) else 0)
  | true, true, false, false, true, false, true, true => 1-(if ((g 0) && (g 2) && (g 6)) then (1:ℝ) else 0)
  | true, true, false, false, true, true, false, false => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 9))) && (((g 0) || (g 14))) && (((g 3) || (g 8))) && (((g 4) || (g 7)))) then (1:ℝ) else 0)
  | true, true, false, false, true, true, false, true => 1-(if ((g 0) && (g 3) && (g 7)) then (1:ℝ) else 0)
  | true, true, false, false, true, true, true, false => 1-(if ((g 0) && (g 4) && (g 8)) then (1:ℝ) else 0)
  | true, true, false, false, true, true, true, true => 1
  | true, true, false, true, false, false, false, false => 1-z 1
  | true, true, false, true, false, false, false, true => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 8))) && (((g 1) || (g 12))) && (((g 2) || (g 10))) && (((g 3) || (g 9)))) then (1:ℝ) else 0)
  | true, true, false, true, false, false, true, false => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 7))) && (((g 1) || (g 13))) && (((g 2) || (g 11))) && (((g 4) || (g 9)))) then (1:ℝ) else 0)
  | true, true, false, true, false, false, true, true => 1-(if ((g 1) && (g 2) && (g 9)) then (1:ℝ) else 0)
  | true, true, false, true, false, true, false, false => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 6))) && (((g 1) || (g 14))) && (((g 3) || (g 11))) && (((g 4) || (g 10)))) then (1:ℝ) else 0)
  | true, true, false, true, false, true, false, true => 1-(if ((g 1) && (g 3) && (g 10)) then (1:ℝ) else 0)
  | true, true, false, true, false, true, true, false => 1-(if ((g 1) && (g 4) && (g 11)) then (1:ℝ) else 0)
  | true, true, false, true, false, true, true, true => 1
  | true, true, false, true, true, false, false, false => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 5))) && (((g 2) || (g 14))) && (((g 3) || (g 13))) && (((g 4) || (g 12)))) then (1:ℝ) else 0)
  | true, true, false, true, true, false, false, true => 1-(if ((g 2) && (g 3) && (g 12)) then (1:ℝ) else 0)
  | true, true, false, true, true, false, true, false => 1-(if ((g 2) && (g 4) && (g 13)) then (1:ℝ) else 0)
  | true, true, false, true, true, false, true, true => 1
  | true, true, false, true, true, true, false, false => 1-(if ((g 3) && (g 4) && (g 14)) then (1:ℝ) else 0)
  | true, true, false, true, true, true, false, true => 1
  | true, true, false, true, true, true, true, false => 1
  | true, true, false, true, true, true, true, true => 1
  | true, true, true, false, false, false, false, false => 1-z 0
  | true, true, true, false, false, false, false, true => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 4))) && (((g 5) || (g 12))) && (((g 6) || (g 10))) && (((g 7) || (g 9)))) then (1:ℝ) else 0)
  | true, true, true, false, false, false, true, false => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 3))) && (((g 5) || (g 13))) && (((g 6) || (g 11))) && (((g 8) || (g 9)))) then (1:ℝ) else 0)
  | true, true, true, false, false, false, true, true => 1-(if ((g 5) && (g 6) && (g 9)) then (1:ℝ) else 0)
  | true, true, true, false, false, true, false, false => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 2))) && (((g 5) || (g 14))) && (((g 7) || (g 11))) && (((g 8) || (g 10)))) then (1:ℝ) else 0)
  | true, true, true, false, false, true, false, true => 1-(if ((g 5) && (g 7) && (g 10)) then (1:ℝ) else 0)
  | true, true, true, false, false, true, true, false => 1-(if ((g 5) && (g 8) && (g 11)) then (1:ℝ) else 0)
  | true, true, true, false, false, true, true, true => 1
  | true, true, true, false, true, false, false, false => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 1))) && (((g 6) || (g 14))) && (((g 7) || (g 13))) && (((g 8) || (g 12)))) then (1:ℝ) else 0)
  | true, true, true, false, true, false, false, true => 1-(if ((g 6) && (g 7) && (g 12)) then (1:ℝ) else 0)
  | true, true, true, false, true, false, true, false => 1-(if ((g 6) && (g 8) && (g 13)) then (1:ℝ) else 0)
  | true, true, true, false, true, false, true, true => 1
  | true, true, true, false, true, true, false, false => 1-(if ((g 7) && (g 8) && (g 14)) then (1:ℝ) else 0)
  | true, true, true, false, true, true, false, true => 1
  | true, true, true, false, true, true, true, false => 1
  | true, true, true, false, true, true, true, true => 1
  | true, true, true, true, false, false, false, false => 1-(if ((!((false) || (false) || (false) || (false) || (false) || (g 0))) && (((g 9) || (g 14))) && (((g 10) || (g 13))) && (((g 11) || (g 12)))) then (1:ℝ) else 0)
  | true, true, true, true, false, false, false, true => 1-(if ((g 9) && (g 10) && (g 12)) then (1:ℝ) else 0)
  | true, true, true, true, false, false, true, false => 1-(if ((g 9) && (g 11) && (g 13)) then (1:ℝ) else 0)
  | true, true, true, true, false, false, true, true => 1
  | true, true, true, true, false, true, false, false => 1-(if ((g 10) && (g 11) && (g 14)) then (1:ℝ) else 0)
  | true, true, true, true, false, true, false, true => 1
  | true, true, true, true, false, true, true, false => 1
  | true, true, true, true, false, true, true, true => 1
  | true, true, true, true, true, false, false, false => 1-(if ((g 12) && (g 13) && (g 14)) then (1:ℝ) else 0)
  | true, true, true, true, true, false, false, true => 1
  | true, true, true, true, true, false, true, false => 1
  | true, true, true, true, true, false, true, true => 1
  | true, true, true, true, true, true, false, false => 1
  | true, true, true, true, true, true, false, true => 1
  | true, true, true, true, true, true, true, false => 1
  | true, true, true, true, true, true, true, true => 1

private lemma sum_fun_succ {A : Type*} [Fintype A] (n : ℕ)
    (f : (Fin (n+1) → A) → ℝ) :
    (∑ x, f x) = ∑ a, ∑ x, f (Fin.cons a x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A))]
  exact Fintype.sum_prod_type _

private lemma cons_2 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+2) → A) :
    Fin.cons (α := fun _ : Fin (n+3) => A) a x 2 = x 1 := rfl

private lemma cons_3 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+3) → A) :
    Fin.cons (α := fun _ : Fin (n+4) => A) a x 3 = x 2 := rfl

private lemma cons_4 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+4) → A) :
    Fin.cons (α := fun _ : Fin (n+5) => A) a x 4 = x 3 := rfl

private lemma cons_5 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+5) → A) :
    Fin.cons (α := fun _ : Fin (n+6) => A) a x 5 = x 4 := rfl

private lemma cons_6 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+6) → A) :
    Fin.cons (α := fun _ : Fin (n+7) => A) a x 6 = x 5 := rfl

private lemma cons_7 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+7) → A) :
    Fin.cons (α := fun _ : Fin (n+8) => A) a x 7 = x 6 := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma good_mass (g : Fin 15 → Bool) (z : Fin 56 → ℝ) (p : ℝ) :
    (∑ x : Fin 8 → Bool, atom p x * good g z x) =
      edgeCount g*p^2*(1-p)^6 + (56-lossTotal z)*p^3*(1-p)^5 +
      (70-quadLoss g)*p^4*(1-p)^4 + (56-triangleCount g)*p^5*(1-p)^3 +
      28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  simp only [sum_fun_succ, Fintype.sum_bool, Fintype.sum_unique]
  simp only [atom, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_one,
    cons_2, cons_3, cons_4, cons_5, cons_6, cons_7, good,
    Bool.false_eq_true, if_false, if_true, mul_one,
    Fin.reduceFinMk, Fin.cons_succ]
  simp only [lossTotal, edgeCount, quadLoss, triangleCount,
    Bool.false_eq_true, if_false, Bool.false_or, Bool.or_false, Bool.not_false,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, if_true]
  generalize 1-p = q
  ring

private lemma good_le_one (g : Fin 15 → Bool) (w : Fin 8 → ℝ) (p : ℝ)
    (x : Fin 8 → Bool) : good g (loss w p) x ≤ 1 := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    cases h4 : x 4 <;> cases h5 : x 5 <;> cases h6 : x 6 <;> cases h7 : x 7 <;>
    simp only [good, h0, h1, h2, h3, h4, h5, h6, h7, loss] <;>
    (try split_ifs) <;> norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma good_zero_of_losing (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (x : Fin 8 → Bool) (losing : selected w x ≤ p) :
    good (pairGraph w p) (loss w p) x = 0 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    cases h4 : x 4 <;> cases h5 : x 5 <;> cases h6 : x 6 <;> cases h7 : x 7
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).1, (isolated 3).2]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 3 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 3 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 3 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 3 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).1, (isolated 4).2]
  · have hl : w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 3 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 3 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).1, (isolated 5).2]
  · have hl : w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 3 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).1, (isolated 6).2]
  · have hl : w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).1, (isolated 7).2]
  · have hl : w 3 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 1).1, light 2]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 2 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 2 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 2 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 2 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 2 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 2 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 2 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 3).1, (isolated 4).2]
  · have hl : w 2 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 2 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 2 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 2 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 3).1, (isolated 5).2]
  · have hl : w 2 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 2 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 3).1, (isolated 6).2]
  · have hl : w 2 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 3).1, (isolated 7).2]
  · have hl : w 2 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 1).1, light 3]
  · have hl : w 2 + w 3 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, not_lt.mpr hl]
  · have hl : w 2 + w 3 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 2 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 2 + w 3 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 4).1, (isolated 5).2]
  · have hl : w 2 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 2 + w 3 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 4).1, (isolated 6).2]
  · have hl : w 2 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 4).1, (isolated 7).2]
  · have hl : w 2 + w 3 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 1).1, light 4]
  · have hl : w 2 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 2 + w 3 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 5).1, (isolated 6).2]
  · have hl : w 2 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 5).1, (isolated 7).2]
  · have hl : w 2 + w 3 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 1).1, light 5]
  · have hl : w 2 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 6).1, (isolated 7).2]
  · have hl : w 2 + w 3 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 1).1, light 6]
  · have hl : w 2 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 1).1, light 7]
  · have hl : w 2 + w 3 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 0, light 1]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 1 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 1 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 7]
    have hn4 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 6]
    have hn5 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 5]
    have he0 : p < w 3 + w 4 := by linarith [(isolated 2).1]
    have he1 : p < w 2 + w 4 := by linarith [(isolated 3).1]
    have he2 : p < w 2 + w 3 := by linarith [(isolated 4).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 1 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 7]
    have hn4 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 6]
    have hn5 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 4]
    have he0 : p < w 3 + w 5 := by linarith [(isolated 2).1]
    have he1 : p < w 2 + w 5 := by linarith [(isolated 3).1]
    have he2 : p < w 2 + w 3 := by linarith [(isolated 5).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 7]
    have hn4 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 5]
    have hn5 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 4]
    have he0 : p < w 3 + w 6 := by linarith [(isolated 2).1]
    have he1 : p < w 2 + w 6 := by linarith [(isolated 3).1]
    have he2 : p < w 2 + w 3 := by linarith [(isolated 6).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 6]
    have hn4 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 5]
    have hn5 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 4]
    have he0 : p < w 3 + w 7 := by linarith [(isolated 2).1]
    have he1 : p < w 2 + w 7 := by linarith [(isolated 3).1]
    have he2 : p < w 2 + w 3 := by linarith [(isolated 7).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).1, light 3]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 1 + w 3 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 3 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 7]
    have hn4 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 6]
    have hn5 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 3]
    have he0 : p < w 4 + w 5 := by linarith [(isolated 2).1]
    have he1 : p < w 2 + w 5 := by linarith [(isolated 4).1]
    have he2 : p < w 2 + w 4 := by linarith [(isolated 5).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 3 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 7]
    have hn4 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 5]
    have hn5 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 3]
    have he0 : p < w 4 + w 6 := by linarith [(isolated 2).1]
    have he1 : p < w 2 + w 6 := by linarith [(isolated 4).1]
    have he2 : p < w 2 + w 4 := by linarith [(isolated 6).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 6]
    have hn4 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 5]
    have hn5 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 3]
    have he0 : p < w 4 + w 7 := by linarith [(isolated 2).1]
    have he1 : p < w 2 + w 7 := by linarith [(isolated 4).1]
    have he2 : p < w 2 + w 4 := by linarith [(isolated 7).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 3 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).1, light 4]
  · have hl : w 1 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 3 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 7]
    have hn4 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 4]
    have hn5 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 3]
    have he0 : p < w 5 + w 6 := by linarith [(isolated 2).1]
    have he1 : p < w 2 + w 6 := by linarith [(isolated 5).1]
    have he2 : p < w 2 + w 5 := by linarith [(isolated 6).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 6]
    have hn4 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 4]
    have hn5 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 3]
    have he0 : p < w 5 + w 7 := by linarith [(isolated 2).1]
    have he1 : p < w 2 + w 7 := by linarith [(isolated 5).1]
    have he2 : p < w 2 + w 5 := by linarith [(isolated 7).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 3 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).1, light 5]
  · have hl : w 1 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 5]
    have hn4 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 4]
    have hn5 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 3]
    have he0 : p < w 6 + w 7 := by linarith [(isolated 2).1]
    have he1 : p < w 2 + w 7 := by linarith [(isolated 6).1]
    have he2 : p < w 2 + w 6 := by linarith [(isolated 7).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 3 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).1, light 6]
  · have hl : w 1 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).1, light 7]
  · have hl : w 1 + w 3 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 0, light 2]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 1 + w 2 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 2 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 2 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 7]
    have hn4 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 6]
    have hn5 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 2]
    have he0 : p < w 4 + w 5 := by linarith [(isolated 3).1]
    have he1 : p < w 3 + w 5 := by linarith [(isolated 4).1]
    have he2 : p < w 3 + w 4 := by linarith [(isolated 5).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 2 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 2 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 7]
    have hn4 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 5]
    have hn5 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 2]
    have he0 : p < w 4 + w 6 := by linarith [(isolated 3).1]
    have he1 : p < w 3 + w 6 := by linarith [(isolated 4).1]
    have he2 : p < w 3 + w 4 := by linarith [(isolated 6).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 2 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 6]
    have hn4 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 5]
    have hn5 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 2]
    have he0 : p < w 4 + w 7 := by linarith [(isolated 3).1]
    have he1 : p < w 3 + w 7 := by linarith [(isolated 4).1]
    have he2 : p < w 3 + w 4 := by linarith [(isolated 7).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 2 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 3).1, light 4]
  · have hl : w 1 + w 2 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 2 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 7]
    have hn4 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 4]
    have hn5 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 2]
    have he0 : p < w 5 + w 6 := by linarith [(isolated 3).1]
    have he1 : p < w 3 + w 6 := by linarith [(isolated 5).1]
    have he2 : p < w 3 + w 5 := by linarith [(isolated 6).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 2 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 6]
    have hn4 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 4]
    have hn5 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 2]
    have he0 : p < w 5 + w 7 := by linarith [(isolated 3).1]
    have he1 : p < w 3 + w 7 := by linarith [(isolated 5).1]
    have he2 : p < w 3 + w 5 := by linarith [(isolated 7).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 2 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 3).1, light 5]
  · have hl : w 1 + w 2 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 5]
    have hn4 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 4]
    have hn5 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 2]
    have he0 : p < w 6 + w 7 := by linarith [(isolated 3).1]
    have he1 : p < w 3 + w 7 := by linarith [(isolated 6).1]
    have he2 : p < w 3 + w 6 := by linarith [(isolated 7).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 2 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 3).1, light 6]
  · have hl : w 1 + w 2 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 3).1, light 7]
  · have hl : w 1 + w 2 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 0, light 3]
  · have hl : w 1 + w 2 + w 3 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 1 + w 2 + w 3 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 7]
    have hn4 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 3]
    have hn5 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 2]
    have he0 : p < w 5 + w 6 := by linarith [(isolated 4).1]
    have he1 : p < w 4 + w 6 := by linarith [(isolated 5).1]
    have he2 : p < w 4 + w 5 := by linarith [(isolated 6).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 2 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 6]
    have hn4 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 3]
    have hn5 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 2]
    have he0 : p < w 5 + w 7 := by linarith [(isolated 4).1]
    have he1 : p < w 4 + w 7 := by linarith [(isolated 5).1]
    have he2 : p < w 4 + w 5 := by linarith [(isolated 7).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 2 + w 3 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 4).1, light 5]
  · have hl : w 1 + w 2 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 5]
    have hn4 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 3]
    have hn5 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 2]
    have he0 : p < w 6 + w 7 := by linarith [(isolated 4).1]
    have he1 : p < w 4 + w 7 := by linarith [(isolated 6).1]
    have he2 : p < w 4 + w 6 := by linarith [(isolated 7).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 2 + w 3 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 4).1, light 6]
  · have hl : w 1 + w 2 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 4).1, light 7]
  · have hl : w 1 + w 2 + w 3 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 0, light 4]
  · have hl : w 1 + w 2 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 4]
    have hn4 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 3]
    have hn5 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 2]
    have he0 : p < w 6 + w 7 := by linarith [(isolated 5).1]
    have he1 : p < w 5 + w 7 := by linarith [(isolated 6).1]
    have he2 : p < w 5 + w 6 := by linarith [(isolated 7).1]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 1 + w 2 + w 3 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 5).1, light 6]
  · have hl : w 1 + w 2 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 5).1, light 7]
  · have hl : w 1 + w 2 + w 3 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 0, light 5]
  · have hl : w 1 + w 2 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 6).1, light 7]
  · have hl : w 1 + w 2 + w 3 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 0, light 6]
  · have hl : w 1 + w 2 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 0, light 7]
  · have hl : w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 0]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 0 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 0 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 7]
    have hn4 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 6]
    have hn5 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 5]
    have he0 : p < w 3 + w 4 := by linarith [(isolated 2).2]
    have he1 : p < w 2 + w 4 := by linarith [(isolated 3).2]
    have he2 : p < w 2 + w 3 := by linarith [(isolated 4).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 0 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 7]
    have hn4 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 6]
    have hn5 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 4]
    have he0 : p < w 3 + w 5 := by linarith [(isolated 2).2]
    have he1 : p < w 2 + w 5 := by linarith [(isolated 3).2]
    have he2 : p < w 2 + w 3 := by linarith [(isolated 5).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 7]
    have hn4 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 5]
    have hn5 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 4]
    have he0 : p < w 3 + w 6 := by linarith [(isolated 2).2]
    have he1 : p < w 2 + w 6 := by linarith [(isolated 3).2]
    have he2 : p < w 2 + w 3 := by linarith [(isolated 6).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 6]
    have hn4 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 5]
    have hn5 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 4]
    have he0 : p < w 3 + w 7 := by linarith [(isolated 2).2]
    have he1 : p < w 2 + w 7 := by linarith [(isolated 3).2]
    have he2 : p < w 2 + w 3 := by linarith [(isolated 7).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).2, light 3]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 0 + w 3 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 3 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 7]
    have hn4 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 6]
    have hn5 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 3]
    have he0 : p < w 4 + w 5 := by linarith [(isolated 2).2]
    have he1 : p < w 2 + w 5 := by linarith [(isolated 4).2]
    have he2 : p < w 2 + w 4 := by linarith [(isolated 5).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 3 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 7]
    have hn4 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 5]
    have hn5 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 3]
    have he0 : p < w 4 + w 6 := by linarith [(isolated 2).2]
    have he1 : p < w 2 + w 6 := by linarith [(isolated 4).2]
    have he2 : p < w 2 + w 4 := by linarith [(isolated 6).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 6]
    have hn4 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 5]
    have hn5 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 3]
    have he0 : p < w 4 + w 7 := by linarith [(isolated 2).2]
    have he1 : p < w 2 + w 7 := by linarith [(isolated 4).2]
    have he2 : p < w 2 + w 4 := by linarith [(isolated 7).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 3 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).2, light 4]
  · have hl : w 0 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 3 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 7]
    have hn4 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 4]
    have hn5 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 3]
    have he0 : p < w 5 + w 6 := by linarith [(isolated 2).2]
    have he1 : p < w 2 + w 6 := by linarith [(isolated 5).2]
    have he2 : p < w 2 + w 5 := by linarith [(isolated 6).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 6]
    have hn4 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 4]
    have hn5 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 3]
    have he0 : p < w 5 + w 7 := by linarith [(isolated 2).2]
    have he1 : p < w 2 + w 7 := by linarith [(isolated 5).2]
    have he2 : p < w 2 + w 5 := by linarith [(isolated 7).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 3 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).2, light 5]
  · have hl : w 0 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 5]
    have hn4 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 4]
    have hn5 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 3]
    have he0 : p < w 6 + w 7 := by linarith [(isolated 2).2]
    have he1 : p < w 2 + w 7 := by linarith [(isolated 6).2]
    have he2 : p < w 2 + w 6 := by linarith [(isolated 7).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 3 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).2, light 6]
  · have hl : w 0 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 2).2, light 7]
  · have hl : w 0 + w 3 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 1, light 2]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 0 + w 2 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 2 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 2 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 7]
    have hn4 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 6]
    have hn5 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 2]
    have he0 : p < w 4 + w 5 := by linarith [(isolated 3).2]
    have he1 : p < w 3 + w 5 := by linarith [(isolated 4).2]
    have he2 : p < w 3 + w 4 := by linarith [(isolated 5).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 2 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 2 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 7]
    have hn4 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 5]
    have hn5 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 2]
    have he0 : p < w 4 + w 6 := by linarith [(isolated 3).2]
    have he1 : p < w 3 + w 6 := by linarith [(isolated 4).2]
    have he2 : p < w 3 + w 4 := by linarith [(isolated 6).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 2 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 6]
    have hn4 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 5]
    have hn5 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 2]
    have he0 : p < w 4 + w 7 := by linarith [(isolated 3).2]
    have he1 : p < w 3 + w 7 := by linarith [(isolated 4).2]
    have he2 : p < w 3 + w 4 := by linarith [(isolated 7).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 2 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 3).2, light 4]
  · have hl : w 0 + w 2 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 2 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 7]
    have hn4 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 4]
    have hn5 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 2]
    have he0 : p < w 5 + w 6 := by linarith [(isolated 3).2]
    have he1 : p < w 3 + w 6 := by linarith [(isolated 5).2]
    have he2 : p < w 3 + w 5 := by linarith [(isolated 6).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 2 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 6]
    have hn4 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 4]
    have hn5 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 2]
    have he0 : p < w 5 + w 7 := by linarith [(isolated 3).2]
    have he1 : p < w 3 + w 7 := by linarith [(isolated 5).2]
    have he2 : p < w 3 + w 5 := by linarith [(isolated 7).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 2 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 3).2, light 5]
  · have hl : w 0 + w 2 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 5]
    have hn4 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 4]
    have hn5 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 2]
    have he0 : p < w 6 + w 7 := by linarith [(isolated 3).2]
    have he1 : p < w 3 + w 7 := by linarith [(isolated 6).2]
    have he2 : p < w 3 + w 6 := by linarith [(isolated 7).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 2 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 3).2, light 6]
  · have hl : w 0 + w 2 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 3).2, light 7]
  · have hl : w 0 + w 2 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 1, light 3]
  · have hl : w 0 + w 2 + w 3 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 2 + w 3 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 7]
    have hn4 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 3]
    have hn5 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 2]
    have he0 : p < w 5 + w 6 := by linarith [(isolated 4).2]
    have he1 : p < w 4 + w 6 := by linarith [(isolated 5).2]
    have he2 : p < w 4 + w 5 := by linarith [(isolated 6).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 2 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 6]
    have hn4 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 3]
    have hn5 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 2]
    have he0 : p < w 5 + w 7 := by linarith [(isolated 4).2]
    have he1 : p < w 4 + w 7 := by linarith [(isolated 5).2]
    have he2 : p < w 4 + w 5 := by linarith [(isolated 7).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 2 + w 3 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 4).2, light 5]
  · have hl : w 0 + w 2 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 5]
    have hn4 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 3]
    have hn5 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 2]
    have he0 : p < w 6 + w 7 := by linarith [(isolated 4).2]
    have he1 : p < w 4 + w 7 := by linarith [(isolated 6).2]
    have he2 : p < w 4 + w 6 := by linarith [(isolated 7).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 2 + w 3 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 4).2, light 6]
  · have hl : w 0 + w 2 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 4).2, light 7]
  · have hl : w 0 + w 2 + w 3 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 1, light 4]
  · have hl : w 0 + w 2 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn3 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 4]
    have hn4 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 3]
    have hn5 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 2]
    have he0 : p < w 6 + w 7 := by linarith [(isolated 5).2]
    have he1 : p < w 5 + w 7 := by linarith [(isolated 6).2]
    have he2 : p < w 5 + w 6 := by linarith [(isolated 7).2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn3, hn4, hn5, he0, he1, he2]
  · have hl : w 0 + w 2 + w 3 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 5).2, light 6]
  · have hl : w 0 + w 2 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 5).2, light 7]
  · have hl : w 0 + w 2 + w 3 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 1, light 5]
  · have hl : w 0 + w 2 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [(isolated 6).2, light 7]
  · have hl : w 0 + w 2 + w 3 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 1, light 6]
  · have hl : w 0 + w 2 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 1, light 7]
  · have hl : w 0 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 1]
  · simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph]
  · have hl : w 0 + w 1 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 1 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 1 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 1]
    have he0 : p < w 2 + w 3 ∨ p < w 4 + w 5 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 2 + w 4 ∨ p < w 3 + w 5 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 2 + w 5 ∨ p < w 3 + w 4 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 1 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 1]
    have he0 : p < w 2 + w 3 ∨ p < w 4 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 2 + w 4 ∨ p < w 3 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 2 + w 6 ∨ p < w 3 + w 4 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 1]
    have he0 : p < w 2 + w 3 ∨ p < w 4 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 2 + w 4 ∨ p < w 3 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 2 + w 7 ∨ p < w 3 + w 4 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 2+w 3 := by linarith [light 4]
    have he1 : p < w 2+w 4 := by linarith [light 3]
    have he2 : p < w 3+w 4 := by linarith [light 2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 1 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 1]
    have he0 : p < w 2 + w 3 ∨ p < w 5 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 2 + w 5 ∨ p < w 3 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 2 + w 6 ∨ p < w 3 + w 5 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 1]
    have he0 : p < w 2 + w 3 ∨ p < w 5 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 2 + w 5 ∨ p < w 3 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 2 + w 7 ∨ p < w 3 + w 5 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 2+w 3 := by linarith [light 5]
    have he1 : p < w 2+w 5 := by linarith [light 3]
    have he2 : p < w 3+w 5 := by linarith [light 2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 1]
    have he0 : p < w 2 + w 3 ∨ p < w 6 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 2 + w 6 ∨ p < w 3 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 2 + w 7 ∨ p < w 3 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 2+w 3 := by linarith [light 6]
    have he1 : p < w 2+w 6 := by linarith [light 3]
    have he2 : p < w 3+w 6 := by linarith [light 2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 2+w 3 := by linarith [light 7]
    have he1 : p < w 2+w 7 := by linarith [light 3]
    have he2 : p < w 3+w 7 := by linarith [light 2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 2, light 3]
  · have hl : w 0 + w 1 + w 3 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 1 + w 3 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 1]
    have he0 : p < w 2 + w 4 ∨ p < w 5 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 2 + w 5 ∨ p < w 4 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 2 + w 6 ∨ p < w 4 + w 5 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 1]
    have he0 : p < w 2 + w 4 ∨ p < w 5 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 2 + w 5 ∨ p < w 4 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 2 + w 7 ∨ p < w 4 + w 5 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 3 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 2+w 4 := by linarith [light 5]
    have he1 : p < w 2+w 5 := by linarith [light 4]
    have he2 : p < w 4+w 5 := by linarith [light 2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 1]
    have he0 : p < w 2 + w 4 ∨ p < w 6 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 2 + w 6 ∨ p < w 4 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 2 + w 7 ∨ p < w 4 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 3 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 2+w 4 := by linarith [light 6]
    have he1 : p < w 2+w 6 := by linarith [light 4]
    have he2 : p < w 4+w 6 := by linarith [light 2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 2+w 4 := by linarith [light 7]
    have he1 : p < w 2+w 7 := by linarith [light 4]
    have he2 : p < w 4+w 7 := by linarith [light 2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 3 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 2, light 4]
  · have hl : w 0 + w 1 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 1]
    have he0 : p < w 2 + w 5 ∨ p < w 6 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 2 + w 6 ∨ p < w 5 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 2 + w 7 ∨ p < w 5 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 3 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 2+w 5 := by linarith [light 6]
    have he1 : p < w 2+w 6 := by linarith [light 5]
    have he2 : p < w 5+w 6 := by linarith [light 2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 2+w 5 := by linarith [light 7]
    have he1 : p < w 2+w 7 := by linarith [light 5]
    have he2 : p < w 5+w 7 := by linarith [light 2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 3 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 2, light 5]
  · have hl : w 0 + w 1 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 2+w 6 := by linarith [light 7]
    have he1 : p < w 2+w 7 := by linarith [light 6]
    have he2 : p < w 6+w 7 := by linarith [light 2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 3 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 2, light 6]
  · have hl : w 0 + w 1 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 2, light 7]
  · have hl : w 0 + w 1 + w 3 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 2]
  · have hl : w 0 + w 1 + w 2 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, loss, triSum, hl]
  · have hl : w 0 + w 1 + w 2 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 1]
    have he0 : p < w 3 + w 4 ∨ p < w 5 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 3 + w 5 ∨ p < w 4 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 3 + w 6 ∨ p < w 4 + w 5 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 1]
    have he0 : p < w 3 + w 4 ∨ p < w 5 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 3 + w 5 ∨ p < w 4 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 3 + w 7 ∨ p < w 4 + w 5 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 3+w 4 := by linarith [light 5]
    have he1 : p < w 3+w 5 := by linarith [light 4]
    have he2 : p < w 4+w 5 := by linarith [light 3]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 1]
    have he0 : p < w 3 + w 4 ∨ p < w 6 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 3 + w 6 ∨ p < w 4 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 3 + w 7 ∨ p < w 4 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 3+w 4 := by linarith [light 6]
    have he1 : p < w 3+w 6 := by linarith [light 4]
    have he2 : p < w 4+w 6 := by linarith [light 3]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 3+w 4 := by linarith [light 7]
    have he1 : p < w 3+w 7 := by linarith [light 4]
    have he2 : p < w 4+w 7 := by linarith [light 3]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 3, light 4]
  · have hl : w 0 + w 1 + w 2 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 1]
    have he0 : p < w 3 + w 5 ∨ p < w 6 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 3 + w 6 ∨ p < w 5 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 3 + w 7 ∨ p < w 5 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 3+w 5 := by linarith [light 6]
    have he1 : p < w 3+w 6 := by linarith [light 5]
    have he2 : p < w 5+w 6 := by linarith [light 3]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 3+w 5 := by linarith [light 7]
    have he1 : p < w 3+w 7 := by linarith [light 5]
    have he2 : p < w 5+w 7 := by linarith [light 3]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 3, light 5]
  · have hl : w 0 + w 1 + w 2 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 3+w 6 := by linarith [light 7]
    have he1 : p < w 3+w 7 := by linarith [light 6]
    have he2 : p < w 6+w 7 := by linarith [light 3]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 3, light 6]
  · have hl : w 0 + w 1 + w 2 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 3, light 7]
  · have hl : w 0 + w 1 + w 2 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 3]
  · have hl : w 0 + w 1 + w 2 + w 3 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have hn5 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 1]
    have he0 : p < w 4 + w 5 ∨ p < w 6 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he1 : p < w 4 + w 6 ∨ p < w 5 + w 7 := by
      by_contra! h
      linarith [h.1,h.2]
    have he2 : p < w 4 + w 7 ∨ p < w 5 + w 6 := by
      by_contra! h
      linarith [h.1,h.2]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, Bool.or_eq_true, hn5, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 4+w 5 := by linarith [light 6]
    have he1 : p < w 4+w 6 := by linarith [light 5]
    have he2 : p < w 5+w 6 := by linarith [light 4]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 4+w 5 := by linarith [light 7]
    have he1 : p < w 4+w 7 := by linarith [light 5]
    have he2 : p < w 5+w 7 := by linarith [light 4]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 4, light 5]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 4+w 6 := by linarith [light 7]
    have he1 : p < w 4+w 7 := by linarith [light 6]
    have he2 : p < w 6+w 7 := by linarith [light 4]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 4, light 6]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 4, light 7]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 4]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 4 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    have he0 : p < w 5+w 6 := by linarith [light 7]
    have he1 : p < w 5+w 7 := by linarith [light 6]
    have he2 : p < w 6+w 7 := by linarith [light 5]
    simp [good, h0, h1, h2, h3, h4, h5, h6, h7, pairGraph, he0, he1, he2]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 4 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 5, light 6]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 4 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 5, light 7]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 4 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 5]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 6, light 7]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 6]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith [light 7]
  · have hl : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 ≤ p := by
      simpa [selected, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, add_assoc] using losing
    exfalso
    linarith []

private lemma tail_lower (w : Fin 8 → ℝ) (p K : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hp : 0 ≤ p) (hi : p < 1/3) (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (hloss : lossTotal (loss w p) ≤ K) :
    edgeCount (pairGraph w p)*p^2*(1-p)^6 + (56-K)*p^3*(1-p)^5 +
      (70-quadLoss (pairGraph w p))*p^4*(1-p)^4 +
      (56-triangleCount (pairGraph w p))*p^5*(1-p)^3 +
      28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 ≤
    ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hq : 0 ≤ 1-p := by linarith
  have hc : 0 ≤ p^3*(1-p)^5 := by positivity
  have hh := mul_le_mul_of_nonneg_right hloss hc
  calc
    _ ≤ ∑ x : Fin 8 → Bool, atom p x * good (pairGraph w p) (loss w p) x := by
      rw [good_mass]
      nlinarith only [hh]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => by split_ifs <;> assumption))
      by_cases hx : p < selected w x
      · simpa only [hx, if_true] using good_le_one (pairGraph w p) w p x
      · rw [if_neg hx, good_zero_of_losing w p hw hs hi light isolated x (le_of_not_gt hx)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_0_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : w 4+w 7 ≤ p)
    (e12 : w 5+w 6 ≤ p)
    (e13 : w 5+w 7 ≤ p)
    (e14 : w 6+w 7 ≤ p) :
    lossTotal (loss w p) ≤ 28 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_pair w p 24 12 (by
    change 2*p < (w 1 + w 2 + w 6) + (w 0 + w 3 + w 5)
    linarith only [total, hi, e11])
  have c1 := loss_pair w p 25 11 (by
    change 2*p < (w 1 + w 2 + w 7) + (w 0 + w 3 + w 4)
    linarith only [total, hi, e12])
  have c2 := loss_pair w p 26 19 (by
    change 2*p < (w 1 + w 3 + w 4) + (w 0 + w 5 + w 7)
    linarith only [total, hi, e3])
  have c3 := loss_pair w p 28 7 (by
    change 2*p < (w 1 + w 3 + w 6) + (w 0 + w 2 + w 4)
    linarith only [total, hi, e13])
  have c4 := loss_pair w p 30 20 (by
    change 2*p < (w 1 + w 4 + w 5) + (w 0 + w 6 + w 7)
    linarith only [total, hi, e0])
  have c5 := loss_pair w p 33 10 (by
    change 2*p < (w 1 + w 5 + w 6) + (w 0 + w 2 + w 7)
    linarith only [total, hi, e5])
  have c6 := loss_pair w p 34 9 (by
    change 2*p < (w 1 + w 5 + w 7) + (w 0 + w 2 + w 6)
    linarith only [total, hi, e5])
  have c7 := loss_pair w p 35 15 (by
    change 2*p < (w 1 + w 6 + w 7) + (w 0 + w 4 + w 5)
    linarith only [total, hi, e0])
  have c8 := loss_pair w p 36 5 (by
    change 2*p < (w 2 + w 3 + w 4) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e12])
  have c9 := loss_pair w p 37 17 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 0 + w 4 + w 7)
    linarith only [total, hi, (isolated 6).2])
  have c10 := loss_pair w p 38 32 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 1 + w 4 + w 7)
    linarith only [total, hi, (isolated 5).1])
  have c11 := loss_pair w p 39 31 (by
    change 2*p < (w 2 + w 3 + w 7) + (w 1 + w 4 + w 6)
    linarith only [total, hi, (isolated 5).1])
  have c12 := loss_pair w p 40 14 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 3 + w 7)
    linarith only [total, hi, (isolated 6).2])
  have c13 := loss_pair w p 41 1 (by
    change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 1 + w 3)
    linarith only [total, hi, e13])
  have c14 := loss_pair w p 42 13 (by
    change 2*p < (w 2 + w 4 + w 7) + (w 0 + w 3 + w 6)
    linarith only [total, hi, (isolated 5).2])
  have c15 := loss_pair w p 43 29 (by
    change 2*p < (w 2 + w 5 + w 6) + (w 1 + w 3 + w 7)
    linarith only [total, hi, (isolated 4).1])
  have c16 := loss_pair w p 44 16 (by
    change 2*p < (w 2 + w 5 + w 7) + (w 0 + w 4 + w 6)
    linarith only [total, hi, (isolated 3).2])
  have c17 := loss_pair w p 45 27 (by
    change 2*p < (w 2 + w 6 + w 7) + (w 1 + w 3 + w 5)
    linarith only [total, hi, (isolated 4).1])
  have c18 := loss_pair w p 46 4 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 6)
    linarith only [total, hi, e4])
  have c19 := loss_pair w p 47 8 (by
    change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 2 + w 5)
    linarith only [total, hi, (isolated 7).2])
  have c20 := loss_pair w p 48 18 (by
    change 2*p < (w 3 + w 4 + w 7) + (w 0 + w 5 + w 6)
    linarith only [total, hi, (isolated 2).2])
  have c21 := loss_pair w p 49 0 (by
    change 2*p < (w 3 + w 5 + w 6) + (w 0 + w 1 + w 2)
    linarith only [total, hi, e11])
  have c22 := loss_pair w p 50 2 (by
    change 2*p < (w 3 + w 5 + w 7) + (w 0 + w 1 + w 4)
    linarith only [total, hi, e3])
  have c23 := loss_pair w p 51 3 (by
    change 2*p < (w 3 + w 6 + w 7) + (w 0 + w 1 + w 5)
    linarith only [total, hi, e1])
  have c24 := loss_pair w p 52 6 (by
    change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 2 + w 3)
    linarith only [total, hi, (isolated 7).2])
  have c25 := loss_pair w p 53 21 (by
    change 2*p < (w 4 + w 5 + w 7) + (w 1 + w 2 + w 3)
    linarith only [total, hi, (isolated 6).1])
  have c26 := loss_pair w p 54 23 (by
    change 2*p < (w 4 + w 6 + w 7) + (w 1 + w 2 + w 5)
    linarith only [total, hi, (isolated 3).1])
  have c27 := loss_pair w p 55 22 (by
    change 2*p < (w 5 + w 6 + w 7) + (w 1 + w 2 + w 4)
    linarith only [total, hi, (isolated 3).1])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27

private lemma polynomial_0_hi (p : ℝ) (lo : (2:ℝ)/7 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 0*p^2*(1-p)^6 + (56-(28))*p^3*(1-p)^5 + 70*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (21*p-6) := by linarith
  have hr : 0 ≤ (7-21*p) := by linarith
  have certificate : 0*p^2*(1-p)^6 + (56-(28))*p^3*(1-p)^5 + 70*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((3870:ℝ)/823543)*(21*p-6)^0*(7-21*p)^8 +
    ((75077:ℝ)/823543)*(21*p-6)^1*(7-21*p)^7 +
    ((77339:ℝ)/151263)*(21*p-6)^2*(7-21*p)^6 +
    ((91753:ℝ)/64827)*(21*p-6)^3*(7-21*p)^5 +
    ((2335:ℝ)/1029)*(21*p-6)^4*(7-21*p)^4 +
    ((2939:ℝ)/1323)*(21*p-6)^5*(7-21*p)^3 +
    ((2239:ℝ)/1701)*(21*p-6)^6*(7-21*p)^2 +
    ((6665:ℝ)/15309)*(21*p-6)^7*(7-21*p)^1 +
    ((406:ℝ)/6561)*(21*p-6)^8*(7-21*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_0_lo (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (hlow : p < 2/7)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : w 4+w 7 ≤ p)
    (e12 : w 5+w 6 ≤ p)
    (e13 : w 5+w 7 ≤ p)
    (e14 : w 6+w 7 ≤ p) :
    lossTotal (loss w p) ≤ 0 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_zero w p 0 (by
    change p < w 0 + w 1 + w 2
    linarith only [total, hlow, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14])
  have c1 := loss_le_zero w p 1 (by
    change p < w 0 + w 1 + w 3
    linarith only [total, hlow, e1, e2, e3, e4, e9, e10, e11, e12, e13, e14])
  have c2 := loss_le_zero w p 2 (by
    change p < w 0 + w 1 + w 4
    linarith only [total, hlow, e0, e2, e3, e4, e6, e7, e8, e12, e13, e14])
  have c3 := loss_le_zero w p 3 (by
    change p < w 0 + w 1 + w 5
    linarith only [total, hlow, e0, e1, e3, e4, e5, e7, e8, e10, e11, e14])
  have c4 := loss_le_zero w p 4 (by
    change p < w 0 + w 1 + w 6
    linarith only [total, hlow, e0, e1, e2, e4, e5, e6, e8, e9, e11, e13])
  have c5 := loss_le_zero w p 5 (by
    change p < w 0 + w 1 + w 7
    linarith only [total, hlow, e0, e1, e2, e3, e5, e6, e7, e9, e10, e12])
  have c6 := loss_le_zero w p 6 (by
    change p < w 0 + w 2 + w 3
    linarith only [total, hlow, (isolated 4).2, (isolated 5).2, (isolated 6).2, (isolated 7).2, e9, e10, e11, e12, e13, e14])
  have c7 := loss_le_zero w p 7 (by
    change p < w 0 + w 2 + w 4
    linarith only [total, hlow, (isolated 3).2, (isolated 5).2, (isolated 6).2, (isolated 7).2, e6, e7, e8, e12, e13, e14])
  have c8 := loss_le_zero w p 8 (by
    change p < w 0 + w 2 + w 5
    linarith only [total, hlow, (isolated 3).2, (isolated 4).2, (isolated 6).2, (isolated 7).2, e5, e7, e8, e10, e11, e14])
  have c9 := loss_le_zero w p 9 (by
    change p < w 0 + w 2 + w 6
    linarith only [total, hlow, (isolated 3).2, (isolated 4).2, (isolated 5).2, (isolated 7).2, e5, e6, e8, e9, e11, e13])
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [total, hlow, (isolated 3).2, (isolated 4).2, (isolated 5).2, (isolated 6).2, e5, e6, e7, e9, e10, e12])
  have c11 := loss_le_zero w p 11 (by
    change p < w 0 + w 3 + w 4
    linarith only [total, hlow, (isolated 2).2, (isolated 5).2, (isolated 6).2, (isolated 7).2, e2, e3, e4, e12, e13, e14])
  have c12 := loss_le_zero w p 12 (by
    change p < w 0 + w 3 + w 5
    linarith only [total, hlow, (isolated 2).2, (isolated 4).2, (isolated 6).2, (isolated 7).2, e1, e3, e4, e10, e11, e14])
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [total, hlow, (isolated 2).2, (isolated 4).2, (isolated 5).2, (isolated 7).2, e1, e2, e4, e9, e11, e13])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [total, hlow, (isolated 2).2, (isolated 4).2, (isolated 5).2, (isolated 6).2, e1, e2, e3, e9, e10, e12])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [total, hlow, (isolated 2).2, (isolated 3).2, (isolated 6).2, (isolated 7).2, e0, e3, e4, e7, e8, e14])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [total, hlow, (isolated 2).2, (isolated 3).2, (isolated 5).2, (isolated 7).2, e0, e2, e4, e6, e8, e13])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [total, hlow, (isolated 2).2, (isolated 3).2, (isolated 5).2, (isolated 6).2, e0, e2, e3, e6, e7, e12])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [total, hlow, (isolated 2).2, (isolated 3).2, (isolated 4).2, (isolated 7).2, e0, e1, e4, e5, e8, e11])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [total, hlow, (isolated 2).2, (isolated 3).2, (isolated 4).2, (isolated 6).2, e0, e1, e3, e5, e7, e10])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [total, hlow, (isolated 2).2, (isolated 3).2, (isolated 4).2, (isolated 5).2, e0, e1, e2, e5, e6, e9])
  have c21 := loss_le_zero w p 21 (by
    change p < w 1 + w 2 + w 3
    linarith only [total, hlow, (isolated 4).1, (isolated 5).1, (isolated 6).1, (isolated 7).1, e9, e10, e11, e12, e13, e14])
  have c22 := loss_le_zero w p 22 (by
    change p < w 1 + w 2 + w 4
    linarith only [total, hlow, (isolated 3).1, (isolated 5).1, (isolated 6).1, (isolated 7).1, e6, e7, e8, e12, e13, e14])
  have c23 := loss_le_zero w p 23 (by
    change p < w 1 + w 2 + w 5
    linarith only [total, hlow, (isolated 3).1, (isolated 4).1, (isolated 6).1, (isolated 7).1, e5, e7, e8, e10, e11, e14])
  have c24 := loss_le_zero w p 24 (by
    change p < w 1 + w 2 + w 6
    linarith only [total, hlow, (isolated 3).1, (isolated 4).1, (isolated 5).1, (isolated 7).1, e5, e6, e8, e9, e11, e13])
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [total, hlow, (isolated 3).1, (isolated 4).1, (isolated 5).1, (isolated 6).1, e5, e6, e7, e9, e10, e12])
  have c26 := loss_le_zero w p 26 (by
    change p < w 1 + w 3 + w 4
    linarith only [total, hlow, (isolated 2).1, (isolated 5).1, (isolated 6).1, (isolated 7).1, e2, e3, e4, e12, e13, e14])
  have c27 := loss_le_zero w p 27 (by
    change p < w 1 + w 3 + w 5
    linarith only [total, hlow, (isolated 2).1, (isolated 4).1, (isolated 6).1, (isolated 7).1, e1, e3, e4, e10, e11, e14])
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [total, hlow, (isolated 2).1, (isolated 4).1, (isolated 5).1, (isolated 7).1, e1, e2, e4, e9, e11, e13])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [total, hlow, (isolated 2).1, (isolated 4).1, (isolated 5).1, (isolated 6).1, e1, e2, e3, e9, e10, e12])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [total, hlow, (isolated 2).1, (isolated 3).1, (isolated 6).1, (isolated 7).1, e0, e3, e4, e7, e8, e14])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [total, hlow, (isolated 2).1, (isolated 3).1, (isolated 5).1, (isolated 7).1, e0, e2, e4, e6, e8, e13])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [total, hlow, (isolated 2).1, (isolated 3).1, (isolated 5).1, (isolated 6).1, e0, e2, e3, e6, e7, e12])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [total, hlow, (isolated 2).1, (isolated 3).1, (isolated 4).1, (isolated 7).1, e0, e1, e4, e5, e8, e11])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [total, hlow, (isolated 2).1, (isolated 3).1, (isolated 4).1, (isolated 6).1, e0, e1, e3, e5, e7, e10])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [total, hlow, (isolated 2).1, (isolated 3).1, (isolated 4).1, (isolated 5).1, e0, e1, e2, e5, e6, e9])
  have c36 := loss_le_zero w p 36 (by
    change p < w 2 + w 3 + w 4
    linarith only [total, hlow, (isolated 1).1, (isolated 5).1, (isolated 6).1, (isolated 7).1, (isolated 5).2, (isolated 6).2, (isolated 7).2, e12, e13, e14])
  have c37 := loss_le_zero w p 37 (by
    change p < w 2 + w 3 + w 5
    linarith only [total, hlow, (isolated 1).1, (isolated 4).1, (isolated 6).1, (isolated 7).1, (isolated 4).2, (isolated 6).2, (isolated 7).2, e10, e11, e14])
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [total, hlow, (isolated 1).1, (isolated 4).1, (isolated 5).1, (isolated 7).1, (isolated 4).2, (isolated 5).2, (isolated 7).2, e9, e11, e13])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 4).1, (isolated 5).1, (isolated 6).1, (isolated 4).2, (isolated 5).2, (isolated 6).2, e9, e10, e12])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [total, hlow, (isolated 1).1, (isolated 3).1, (isolated 6).1, (isolated 7).1, (isolated 3).2, (isolated 6).2, (isolated 7).2, e7, e8, e14])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [total, hlow, (isolated 1).1, (isolated 3).1, (isolated 5).1, (isolated 7).1, (isolated 3).2, (isolated 5).2, (isolated 7).2, e6, e8, e13])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 3).1, (isolated 5).1, (isolated 6).1, (isolated 3).2, (isolated 5).2, (isolated 6).2, e6, e7, e12])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [total, hlow, (isolated 1).1, (isolated 3).1, (isolated 4).1, (isolated 7).1, (isolated 3).2, (isolated 4).2, (isolated 7).2, e5, e8, e11])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 3).1, (isolated 4).1, (isolated 6).1, (isolated 3).2, (isolated 4).2, (isolated 6).2, e5, e7, e10])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 3).1, (isolated 4).1, (isolated 5).1, (isolated 3).2, (isolated 4).2, (isolated 5).2, e5, e6, e9])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 6).1, (isolated 7).1, (isolated 2).2, (isolated 6).2, (isolated 7).2, e3, e4, e14])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 5).1, (isolated 7).1, (isolated 2).2, (isolated 5).2, (isolated 7).2, e2, e4, e13])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 5).1, (isolated 6).1, (isolated 2).2, (isolated 5).2, (isolated 6).2, e2, e3, e12])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 4).1, (isolated 7).1, (isolated 2).2, (isolated 4).2, (isolated 7).2, e1, e4, e11])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 4).1, (isolated 6).1, (isolated 2).2, (isolated 4).2, (isolated 6).2, e1, e3, e10])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 4).1, (isolated 5).1, (isolated 2).2, (isolated 4).2, (isolated 5).2, e1, e2, e9])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 3).1, (isolated 7).1, (isolated 2).2, (isolated 3).2, (isolated 7).2, e0, e4, e8])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 3).1, (isolated 6).1, (isolated 2).2, (isolated 3).2, (isolated 6).2, e0, e3, e7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 3).1, (isolated 5).1, (isolated 2).2, (isolated 3).2, (isolated 5).2, e0, e2, e6])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 3).1, (isolated 4).1, (isolated 2).2, (isolated 3).2, (isolated 4).2, e0, e1, e5])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_0_lo (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (2:ℝ)/7) :
    p ≤ 0*p^2*(1-p)^6 + (56-(0))*p^3*(1-p)^5 + 70*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (28*p-7) := by linarith
  have hr : 0 ≤ (8-28*p) := by linarith
  have certificate : 0*p^2*(1-p)^6 + (56-(0))*p^3*(1-p)^5 + 70*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((4683:ℝ)/65536)*(28*p-7)^0*(8-28*p)^8 +
    ((8959:ℝ)/14336)*(28*p-7)^1*(8-28*p)^7 +
    ((8515:ℝ)/3584)*(28*p-7)^2*(8-28*p)^6 +
    ((16095:ℝ)/3136)*(28*p-7)^3*(8-28*p)^5 +
    ((302705:ℝ)/43904)*(28*p-7)^4*(8-28*p)^4 +
    ((16193:ℝ)/2744)*(28*p-7)^5*(8-28*p)^3 +
    ((211367:ℝ)/67228)*(28*p-7)^6*(8-28*p)^2 +
    ((3141489:ℝ)/3294172)*(28*p-7)^7*(8-28*p)^1 +
    ((103870:ℝ)/823543)*(28*p-7)^8*(8-28*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_1_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : w 4+w 7 ≤ p)
    (e12 : w 5+w 6 ≤ p)
    (e13 : w 5+w 7 ≤ p)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 25 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c1 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c2 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c3 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e14, hw 3])
  have c4 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e14, hw 4])
  have c5 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e14, hw 5])
  have c6 := loss_pair w p 21 19 (by
    change 2*p < (w 1 + w 2 + w 3) + (w 0 + w 5 + w 7)
    linarith only [total, hi, e10])
  have c7 := loss_pair w p 22 13 (by
    change 2*p < (w 1 + w 2 + w 4) + (w 0 + w 3 + w 6)
    linarith only [total, hi, e13])
  have c8 := loss_pair w p 23 14 (by
    change 2*p < (w 1 + w 2 + w 5) + (w 0 + w 3 + w 7)
    linarith only [total, hi, e10])
  have c9 := loss_pair w p 26 9 (by
    change 2*p < (w 1 + w 3 + w 4) + (w 0 + w 2 + w 6)
    linarith only [total, hi, e13])
  have c10 := loss_pair w p 27 17 (by
    change 2*p < (w 1 + w 3 + w 5) + (w 0 + w 4 + w 7)
    linarith only [total, hi, e3])
  have c11 := loss_pair w p 28 15 (by
    change 2*p < (w 1 + w 3 + w 6) + (w 0 + w 4 + w 5)
    linarith only [total, hi, e4])
  have c12 := loss_pair w p 30 10 (by
    change 2*p < (w 1 + w 4 + w 5) + (w 0 + w 2 + w 7)
    linarith only [total, hi, e7])
  have c13 := loss_pair w p 31 12 (by
    change 2*p < (w 1 + w 4 + w 6) + (w 0 + w 3 + w 5)
    linarith only [total, hi, e4])
  have c14 := loss_pair w p 33 7 (by
    change 2*p < (w 1 + w 5 + w 6) + (w 0 + w 2 + w 4)
    linarith only [total, hi, e8])
  have c15 := loss_pair w p 34 16 (by
    change 2*p < (w 1 + w 5 + w 7) + (w 0 + w 4 + w 6)
    linarith only [total, hi, e0])
  have c16 := loss_pair w p 36 18 (by
    change 2*p < (w 2 + w 3 + w 4) + (w 0 + w 5 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c17 := loss_pair w p 37 32 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 1 + w 4 + w 7)
    linarith only [total, hi, (isolated 6).1])
  have c18 := loss_pair w p 39 3 (by
    change 2*p < (w 2 + w 3 + w 7) + (w 0 + w 1 + w 5)
    linarith only [total, hi, e10])
  have c19 := loss_pair w p 40 29 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 1 + w 3 + w 7)
    linarith only [total, hi, (isolated 6).1])
  have c20 := loss_pair w p 41 5 (by
    change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e6])
  have c21 := loss_pair w p 42 1 (by
    change 2*p < (w 2 + w 4 + w 7) + (w 0 + w 1 + w 3)
    linarith only [total, hi, e12])
  have c22 := loss_pair w p 43 11 (by
    change 2*p < (w 2 + w 5 + w 6) + (w 0 + w 3 + w 4)
    linarith only [total, hi, (isolated 7).2])
  have c23 := loss_pair w p 44 2 (by
    change 2*p < (w 2 + w 5 + w 7) + (w 0 + w 1 + w 4)
    linarith only [total, hi, e7])
  have c24 := loss_pair w p 46 4 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 6)
    linarith only [total, hi, e4])
  have c25 := loss_pair w p 47 8 (by
    change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 2 + w 5)
    linarith only [total, hi, (isolated 7).2])
  have c26 := loss_pair w p 48 0 (by
    change 2*p < (w 3 + w 4 + w 7) + (w 0 + w 1 + w 2)
    linarith only [total, hi, e12])
  have c27 := loss_pair w p 49 25 (by
    change 2*p < (w 3 + w 5 + w 6) + (w 1 + w 2 + w 7)
    linarith only [total, hi, (isolated 4).1])
  have c28 := loss_pair w p 50 24 (by
    change 2*p < (w 3 + w 5 + w 7) + (w 1 + w 2 + w 6)
    linarith only [total, hi, (isolated 4).1])
  have c29 := loss_pair w p 52 6 (by
    change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 2 + w 3)
    linarith only [total, hi, (isolated 7).2])
  have c30 := loss_pair w p 53 38 (by
    change 2*p < (w 4 + w 5 + w 7) + (w 2 + w 3 + w 6)
    linarith only [total, hi, (isolated 1).1])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30

private lemma polynomial_1_hi (p : ℝ) (lo : (2:ℝ)/7 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 1*p^2*(1-p)^6 + (56-(25))*p^3*(1-p)^5 + 70*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (21*p-6) := by linarith
  have hr : 0 ≤ (7-21*p) := by linarith
  have certificate : 1*p^2*(1-p)^6 + (56-(25))*p^3*(1-p)^5 + 70*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((164590:ℝ)/5764801)*(21*p-6)^0*(7-21*p)^8 +
    ((100033:ℝ)/352947)*(21*p-6)^1*(7-21*p)^7 +
    ((419416:ℝ)/352947)*(21*p-6)^2*(7-21*p)^6 +
    ((419882:ℝ)/151263)*(21*p-6)^3*(7-21*p)^5 +
    ((773165:ℝ)/194481)*(21*p-6)^4*(7-21*p)^4 +
    ((299165:ℝ)/83349)*(21*p-6)^5*(7-21*p)^3 +
    ((71467:ℝ)/35721)*(21*p-6)^6*(7-21*p)^2 +
    ((1073:ℝ)/1701)*(21*p-6)^7*(7-21*p)^1 +
    ((566:ℝ)/6561)*(21*p-6)^8*(7-21*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_1_lo (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (hlow : p < 2/7)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : w 4+w 7 ≤ p)
    (e12 : w 5+w 6 ≤ p)
    (e13 : w 5+w 7 ≤ p)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 20 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_zero w p 4 (by
    change p < w 0 + w 1 + w 6
    linarith only [total, hlow, e0, e1, e2, e4, e5, e6, e8, e9, e11, e13])
  have c5 := loss_le_zero w p 5 (by
    change p < w 0 + w 1 + w 7
    linarith only [total, hlow, e0, e1, e2, e3, e5, e6, e7, e9, e10, e12])
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_zero w p 9 (by
    change p < w 0 + w 2 + w 6
    linarith only [total, hlow, (isolated 3).2, (isolated 4).2, (isolated 5).2, (isolated 7).2, e5, e6, e8, e9, e11, e13])
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [total, hlow, (isolated 3).2, (isolated 4).2, (isolated 5).2, (isolated 6).2, e5, e6, e7, e9, e10, e12])
  have c11 := loss_le_one w p 11
  have c12 := loss_le_one w p 12
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [total, hlow, (isolated 2).2, (isolated 4).2, (isolated 5).2, (isolated 7).2, e1, e2, e4, e9, e11, e13])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [total, hlow, (isolated 2).2, (isolated 4).2, (isolated 5).2, (isolated 6).2, e1, e2, e3, e9, e10, e12])
  have c15 := loss_le_one w p 15
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [total, hlow, (isolated 2).2, (isolated 3).2, (isolated 5).2, (isolated 7).2, e0, e2, e4, e6, e8, e13])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [total, hlow, (isolated 2).2, (isolated 3).2, (isolated 5).2, (isolated 6).2, e0, e2, e3, e6, e7, e12])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [total, hlow, (isolated 2).2, (isolated 3).2, (isolated 4).2, (isolated 7).2, e0, e1, e4, e5, e8, e11])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [total, hlow, (isolated 2).2, (isolated 3).2, (isolated 4).2, (isolated 6).2, e0, e1, e3, e5, e7, e10])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_zero w p 24 (by
    change p < w 1 + w 2 + w 6
    linarith only [total, hlow, (isolated 3).1, (isolated 4).1, (isolated 5).1, (isolated 7).1, e5, e6, e8, e9, e11, e13])
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [total, hlow, (isolated 3).1, (isolated 4).1, (isolated 5).1, (isolated 6).1, e5, e6, e7, e9, e10, e12])
  have c26 := loss_le_one w p 26
  have c27 := loss_le_one w p 27
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [total, hlow, (isolated 2).1, (isolated 4).1, (isolated 5).1, (isolated 7).1, e1, e2, e4, e9, e11, e13])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [total, hlow, (isolated 2).1, (isolated 4).1, (isolated 5).1, (isolated 6).1, e1, e2, e3, e9, e10, e12])
  have c30 := loss_le_one w p 30
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [total, hlow, (isolated 2).1, (isolated 3).1, (isolated 5).1, (isolated 7).1, e0, e2, e4, e6, e8, e13])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [total, hlow, (isolated 2).1, (isolated 3).1, (isolated 5).1, (isolated 6).1, e0, e2, e3, e6, e7, e12])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [total, hlow, (isolated 2).1, (isolated 3).1, (isolated 4).1, (isolated 7).1, e0, e1, e4, e5, e8, e11])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [total, hlow, (isolated 2).1, (isolated 3).1, (isolated 4).1, (isolated 6).1, e0, e1, e3, e5, e7, e10])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_one w p 36
  have c37 := loss_le_one w p 37
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [total, hlow, (isolated 1).1, (isolated 4).1, (isolated 5).1, (isolated 7).1, (isolated 4).2, (isolated 5).2, (isolated 7).2, e9, e11, e13])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 4).1, (isolated 5).1, (isolated 6).1, (isolated 4).2, (isolated 5).2, (isolated 6).2, e9, e10, e12])
  have c40 := loss_le_one w p 40
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [total, hlow, (isolated 1).1, (isolated 3).1, (isolated 5).1, (isolated 7).1, (isolated 3).2, (isolated 5).2, (isolated 7).2, e6, e8, e13])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 3).1, (isolated 5).1, (isolated 6).1, (isolated 3).2, (isolated 5).2, (isolated 6).2, e6, e7, e12])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [total, hlow, (isolated 1).1, (isolated 3).1, (isolated 4).1, (isolated 7).1, (isolated 3).2, (isolated 4).2, (isolated 7).2, e5, e8, e11])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 3).1, (isolated 4).1, (isolated 6).1, (isolated 3).2, (isolated 4).2, (isolated 6).2, e5, e7, e10])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c46 := loss_le_one w p 46
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 5).1, (isolated 7).1, (isolated 2).2, (isolated 5).2, (isolated 7).2, e2, e4, e13])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 5).1, (isolated 6).1, (isolated 2).2, (isolated 5).2, (isolated 6).2, e2, e3, e12])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 4).1, (isolated 7).1, (isolated 2).2, (isolated 4).2, (isolated 7).2, e1, e4, e11])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 4).1, (isolated 6).1, (isolated 2).2, (isolated 4).2, (isolated 6).2, e1, e3, e10])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e14, hw 3])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 3).1, (isolated 7).1, (isolated 2).2, (isolated 3).2, (isolated 7).2, e0, e4, e8])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [total, hlow, (isolated 1).1, (isolated 2).1, (isolated 3).1, (isolated 6).1, (isolated 2).2, (isolated 3).2, (isolated 6).2, e0, e3, e7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e14, hw 4])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e14, hw 5])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_1_lo (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (2:ℝ)/7) :
    p ≤ 1*p^2*(1-p)^6 + (56-(20))*p^3*(1-p)^5 + 70*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (28*p-7) := by linarith
  have hr : 0 ≤ (8-28*p) := by linarith
  have certificate : 1*p^2*(1-p)^6 + (56-(20))*p^3*(1-p)^5 + 70*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((69:ℝ)/8192)*(28*p-7)^0*(8-28*p)^8 +
    ((6109:ℝ)/57344)*(28*p-7)^1*(8-28*p)^7 +
    ((102971:ℝ)/200704)*(28*p-7)^2*(8-28*p)^6 +
    ((57615:ℝ)/43904)*(28*p-7)^3*(8-28*p)^5 +
    ((176035:ℝ)/87808)*(28*p-7)^4*(8-28*p)^4 +
    ((1021953:ℝ)/537824)*(28*p-7)^5*(8-28*p)^3 +
    ((2071401:ℝ)/1882384)*(28*p-7)^6*(8-28*p)^2 +
    ((24061:ℝ)/67228)*(28*p-7)^7*(8-28*p)^1 +
    ((5910:ℝ)/117649)*(28*p-7)^8*(8-28*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_2_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : w 4+w 7 ≤ p)
    (e12 : w 5+w 6 ≤ p)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ (45:ℝ)/2 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c1 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c2 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c3 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c4 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c5 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c6 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e13, hw 3])
  have c7 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e14, hw 3])
  have c8 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e13, hw 4])
  have c9 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e14, hw 4])
  have c10 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e13, hw 6])
  have c11 := loss_pair w p 21 17 (by
    change 2*p < (w 1 + w 2 + w 3) + (w 0 + w 4 + w 7)
    linarith only [total, hi, e12])
  have c12 := loss_pair w p 22 18 (by
    change 2*p < (w 1 + w 2 + w 4) + (w 0 + w 5 + w 6)
    linarith only [total, hi, e8])
  have c13 := loss_pair w p 23 13 (by
    change 2*p < (w 1 + w 2 + w 5) + (w 0 + w 3 + w 6)
    linarith only [total, hi, e11])
  have c14 := loss_pair w p 24 15 (by
    change 2*p < (w 1 + w 2 + w 6) + (w 0 + w 4 + w 5)
    linarith only [total, hi, e8])
  have c15 := loss_pair w p 26 10 (by
    change 2*p < (w 1 + w 3 + w 4) + (w 0 + w 2 + w 7)
    linarith only [total, hi, e12])
  have c16 := loss_pair w p 27 16 (by
    change 2*p < (w 1 + w 3 + w 5) + (w 0 + w 4 + w 6)
    linarith only [total, hi, e4])
  have c17 := loss_pair w p 29 7 (by
    change 2*p < (w 1 + w 3 + w 7) + (w 0 + w 2 + w 4)
    linarith only [total, hi, e12])
  have c18 := loss_pair w p 30 9 (by
    change 2*p < (w 1 + w 4 + w 5) + (w 0 + w 2 + w 6)
    linarith only [total, hi, e8])
  have c19 := loss_pair w p 31 14 (by
    change 2*p < (w 1 + w 4 + w 6) + (w 0 + w 3 + w 7)
    linarith only [total, hi, e2])
  have c20 := loss_pair w p 32 6 (by
    change 2*p < (w 1 + w 4 + w 7) + (w 0 + w 2 + w 3)
    linarith only [total, hi, e12])
  have c21 := loss_pair w p 36 5 (by
    change 2*p < (w 2 + w 3 + w 4) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e12])
  have c22 := loss_pair w p 37 4 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 0 + w 1 + w 6)
    linarith only [total, hi, e11])
  have c23 := loss_pair w p 37 16 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 0 + w 4 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c24 := loss_pair w p 38 3 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 1 + w 5)
    linarith only [total, hi, e11])
  have c25 := loss_pair w p 39 33 (by
    change 2*p < (w 2 + w 3 + w 7) + (w 1 + w 5 + w 6)
    linarith only [total, hi, (isolated 4).1])
  have c26 := loss_pair w p 40 28 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 1 + w 3 + w 6)
    linarith only [total, hi, (isolated 7).1])
  have c27 := loss_pair w p 41 12 (by
    change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 3 + w 5)
    linarith only [total, hi, (isolated 7).2])
  have c28 := loss_pair w p 42 1 (by
    change 2*p < (w 2 + w 4 + w 7) + (w 0 + w 1 + w 3)
    linarith only [total, hi, e12])
  have c29 := loss_pair w p 42 27 (by
    change 2*p < (w 2 + w 4 + w 7) + (w 1 + w 3 + w 5)
    linarith only [total, hi, (isolated 6).1])
  have c30 := loss_pair w p 43 11 (by
    change 2*p < (w 2 + w 5 + w 6) + (w 0 + w 3 + w 4)
    linarith only [total, hi, (isolated 7).2])
  have c31 := loss_pair w p 46 25 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 1 + w 2 + w 7)
    linarith only [total, hi, (isolated 6).1])
  have c32 := loss_pair w p 47 8 (by
    change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 2 + w 5)
    linarith only [total, hi, (isolated 7).2])
  have c33 := loss_pair w p 48 0 (by
    change 2*p < (w 3 + w 4 + w 7) + (w 0 + w 1 + w 2)
    linarith only [total, hi, e12])
  have c34 := loss_pair w p 48 4 (by
    change 2*p < (w 3 + w 4 + w 7) + (w 0 + w 1 + w 6)
    linarith only [total, hi, e2])
  have c35 := loss_pair w p 49 2 (by
    change 2*p < (w 3 + w 5 + w 6) + (w 0 + w 1 + w 4)
    linarith only [total, hi, e4])
  have c36 := loss_pair w p 52 0 (by
    change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 1 + w 2)
    linarith only [total, hi, e8])
  have c37 := loss_pair w p 52 1 (by
    change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 1 + w 3)
    linarith only [total, hi, e4])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16/2 + c17 + c18 + c19 + c20 + c21 + c22/2 + c23/2 + c24 + c25 + c26 + c27 + c28/2 + c29/2 + c30 + c31 + c32 + c33/2 + c34/2 + c35 + c36/2 + c37/2

private lemma polynomial_2_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 2*p^2*(1-p)^6 + (56-((45:ℝ)/2))*p^3*(1-p)^5 + 70*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 2*p^2*(1-p)^6 + (56-((45:ℝ)/2))*p^3*(1-p)^5 + 70*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((1347:ℝ)/131072)*(12*p-3)^0*(4-12*p)^8 +
    ((16657:ℝ)/98304)*(12*p-3)^1*(4-12*p)^7 +
    ((22483:ℝ)/24576)*(12*p-3)^2*(4-12*p)^6 +
    ((5121:ℝ)/2048)*(12*p-3)^3*(4-12*p)^5 +
    ((3065:ℝ)/768)*(12*p-3)^4*(4-12*p)^4 +
    ((1685:ℝ)/432)*(12*p-3)^5*(4-12*p)^3 +
    ((6733:ℝ)/2916)*(12*p-3)^6*(4-12*p)^2 +
    ((6673:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((710:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_3_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : w 4+w 7 ≤ p)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 25 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 6
  have c4 := loss_le_one w p 7
  have c5 := loss_le_one w p 11
  have c6 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c7 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c8 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c9 := loss_le_one w p 21
  have c10 := loss_le_one w p 22
  have c11 := loss_le_one w p 26
  have c12 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c13 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c14 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c15 := loss_le_one w p 36
  have c16 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c17 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c18 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c19 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e12, hw 3])
  have c20 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e13, hw 3])
  have c21 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e14, hw 3])
  have c22 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e12, hw 4])
  have c23 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e13, hw 4])
  have c24 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e14, hw 4])
  have c25 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  have c26 := loss_pair w p 23 14 (by
    change 2*p < (w 1 + w 2 + w 5) + (w 0 + w 3 + w 7)
    linarith only [total, hi, e10])
  have c27 := loss_pair w p 24 15 (by
    change 2*p < (w 1 + w 2 + w 6) + (w 0 + w 4 + w 5)
    linarith only [total, hi, e8])
  have c28 := loss_pair w p 25 12 (by
    change 2*p < (w 1 + w 2 + w 7) + (w 0 + w 3 + w 5)
    linarith only [total, hi, e10])
  have c29 := loss_pair w p 28 10 (by
    change 2*p < (w 1 + w 3 + w 6) + (w 0 + w 2 + w 7)
    linarith only [total, hi, e9])
  have c30 := loss_pair w p 29 16 (by
    change 2*p < (w 1 + w 3 + w 7) + (w 0 + w 4 + w 6)
    linarith only [total, hi, e2])
  have c31 := loss_pair w p 32 8 (by
    change 2*p < (w 1 + w 4 + w 7) + (w 0 + w 2 + w 5)
    linarith only [total, hi, e7])
  have c32 := loss_pair w p 37 31 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 1 + w 4 + w 6)
    linarith only [total, hi, (isolated 7).1])
  have c33 := loss_pair w p 38 17 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 4 + w 7)
    linarith only [total, hi, (isolated 5).2])
  have c34 := loss_pair w p 39 30 (by
    change 2*p < (w 2 + w 3 + w 7) + (w 1 + w 4 + w 5)
    linarith only [total, hi, (isolated 6).1])
  have c35 := loss_pair w p 40 13 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 3 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c36 := loss_pair w p 41 5 (by
    change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e6])
  have c37 := loss_pair w p 42 27 (by
    change 2*p < (w 2 + w 4 + w 7) + (w 1 + w 3 + w 5)
    linarith only [total, hi, (isolated 6).1])
  have c38 := loss_pair w p 46 9 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 2 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c39 := loss_pair w p 47 3 (by
    change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 1 + w 5)
    linarith only [total, hi, e4])
  have c40 := loss_pair w p 48 4 (by
    change 2*p < (w 3 + w 4 + w 7) + (w 0 + w 1 + w 6)
    linarith only [total, hi, e2])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40

private lemma polynomial_3_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 3*p^2*(1-p)^6 + (56-(25))*p^3*(1-p)^5 + 65*p^4*(1-p)^4 + 55*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 3*p^2*(1-p)^6 + (56-(25))*p^3*(1-p)^5 + 65*p^4*(1-p)^4 + 55*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((363:ℝ)/65536)*(12*p-3)^0*(4-12*p)^8 +
    ((2983:ℝ)/24576)*(12*p-3)^1*(4-12*p)^7 +
    ((4357:ℝ)/6144)*(12*p-3)^2*(4-12*p)^6 +
    ((55609:ℝ)/27648)*(12*p-3)^3*(4-12*p)^5 +
    ((11335:ℝ)/3456)*(12*p-3)^4*(4-12*p)^4 +
    ((16853:ℝ)/5184)*(12*p-3)^5*(4-12*p)^3 +
    ((3779:ℝ)/1944)*(12*p-3)^6*(4-12*p)^2 +
    ((629:ℝ)/972)*(12*p-3)^7*(4-12*p)^1 +
    ((202:ℝ)/2187)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_4_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : p < w 4+w 7)
    (e12 : w 5+w 6 ≤ p)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 22 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 6
  have c2 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c3 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c4 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c5 := loss_le_one w p 21
  have c6 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c7 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c8 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c9 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e11, hw 2])
  have c10 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c11 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c12 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e11, hw 3])
  have c13 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e13, hw 3])
  have c14 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e14, hw 3])
  have c15 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e11, hw 5])
  have c16 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e11, hw 6])
  have c17 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e13, hw 6])
  have c18 := loss_pair w p 23 14 (by
    change 2*p < (w 1 + w 2 + w 5) + (w 0 + w 3 + w 7)
    linarith only [total, hi, e10])
  have c19 := loss_pair w p 25 11 (by
    change 2*p < (w 1 + w 2 + w 7) + (w 0 + w 3 + w 4)
    linarith only [total, hi, e12])
  have c20 := loss_pair w p 26 10 (by
    change 2*p < (w 1 + w 3 + w 4) + (w 0 + w 2 + w 7)
    linarith only [total, hi, e12])
  have c21 := loss_pair w p 27 16 (by
    change 2*p < (w 1 + w 3 + w 5) + (w 0 + w 4 + w 6)
    linarith only [total, hi, e4])
  have c22 := loss_pair w p 28 15 (by
    change 2*p < (w 1 + w 3 + w 6) + (w 0 + w 4 + w 5)
    linarith only [total, hi, e4])
  have c23 := loss_pair w p 29 8 (by
    change 2*p < (w 1 + w 3 + w 7) + (w 0 + w 2 + w 5)
    linarith only [total, hi, e10])
  have c24 := loss_pair w p 30 9 (by
    change 2*p < (w 1 + w 4 + w 5) + (w 0 + w 2 + w 6)
    linarith only [total, hi, e8])
  have c25 := loss_pair w p 33 7 (by
    change 2*p < (w 1 + w 5 + w 6) + (w 0 + w 2 + w 4)
    linarith only [total, hi, e8])
  have c26 := loss_pair w p 36 18 (by
    change 2*p < (w 2 + w 3 + w 4) + (w 0 + w 5 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c27 := loss_pair w p 37 31 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 1 + w 4 + w 6)
    linarith only [total, hi, (isolated 7).1])
  have c28 := loss_pair w p 38 5 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e9])
  have c29 := loss_pair w p 39 4 (by
    change 2*p < (w 2 + w 3 + w 7) + (w 0 + w 1 + w 6)
    linarith only [total, hi, e9])
  have c30 := loss_pair w p 40 13 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 3 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c31 := loss_pair w p 41 12 (by
    change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 3 + w 5)
    linarith only [total, hi, (isolated 7).2])
  have c32 := loss_pair w p 43 2 (by
    change 2*p < (w 2 + w 5 + w 6) + (w 0 + w 1 + w 4)
    linarith only [total, hi, e8])
  have c33 := loss_pair w p 46 24 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 1 + w 2 + w 6)
    linarith only [total, hi, (isolated 7).1])
  have c34 := loss_pair w p 47 3 (by
    change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 1 + w 5)
    linarith only [total, hi, e4])
  have c35 := loss_pair w p 49 22 (by
    change 2*p < (w 3 + w 5 + w 6) + (w 1 + w 2 + w 4)
    linarith only [total, hi, (isolated 7).1])
  have c36 := loss_pair w p 52 1 (by
    change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 1 + w 3)
    linarith only [total, hi, e4])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36

private lemma polynomial_4_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 3*p^2*(1-p)^6 + (56-(22))*p^3*(1-p)^5 + 69*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 3*p^2*(1-p)^6 + (56-(22))*p^3*(1-p)^5 + 69*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((1443:ℝ)/65536)*(12*p-3)^0*(4-12*p)^8 +
    ((3233:ℝ)/12288)*(12*p-3)^1*(4-12*p)^7 +
    ((15233:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((14471:ℝ)/4608)*(12*p-3)^3*(4-12*p)^5 +
    ((98999:ℝ)/20736)*(12*p-3)^4*(4-12*p)^4 +
    ((2923:ℝ)/648)*(12*p-3)^5*(4-12*p)^3 +
    ((7595:ℝ)/2916)*(12*p-3)^6*(4-12*p)^2 +
    ((7385:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((86:ℝ)/729)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_5_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 23 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 6
  have c4 := loss_le_one w p 7
  have c5 := loss_le_one w p 11
  have c6 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c7 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c8 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c9 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c10 := loss_le_one w p 21
  have c11 := loss_le_one w p 22
  have c12 := loss_le_one w p 26
  have c13 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c14 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c15 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c16 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c17 := loss_le_one w p 36
  have c18 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e11, hw 2])
  have c19 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c20 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c21 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c22 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e11, hw 3])
  have c23 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e12, hw 3])
  have c24 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e13, hw 3])
  have c25 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e14, hw 3])
  have c26 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e12, hw 4])
  have c27 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e11, hw 5])
  have c28 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e11, hw 6])
  have c29 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  have c30 := loss_pair w p 23 14 (by
    change 2*p < (w 1 + w 2 + w 5) + (w 0 + w 3 + w 7)
    linarith only [total, hi, e10])
  have c31 := loss_pair w p 24 15 (by
    change 2*p < (w 1 + w 2 + w 6) + (w 0 + w 4 + w 5)
    linarith only [total, hi, e8])
  have c32 := loss_pair w p 25 12 (by
    change 2*p < (w 1 + w 2 + w 7) + (w 0 + w 3 + w 5)
    linarith only [total, hi, e10])
  have c33 := loss_pair w p 28 10 (by
    change 2*p < (w 1 + w 3 + w 6) + (w 0 + w 2 + w 7)
    linarith only [total, hi, e9])
  have c34 := loss_pair w p 29 16 (by
    change 2*p < (w 1 + w 3 + w 7) + (w 0 + w 4 + w 6)
    linarith only [total, hi, e2])
  have c35 := loss_pair w p 30 9 (by
    change 2*p < (w 1 + w 4 + w 5) + (w 0 + w 2 + w 6)
    linarith only [total, hi, e8])
  have c36 := loss_pair w p 37 31 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 1 + w 4 + w 6)
    linarith only [total, hi, (isolated 7).1])
  have c37 := loss_pair w p 38 5 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e9])
  have c38 := loss_pair w p 39 3 (by
    change 2*p < (w 2 + w 3 + w 7) + (w 0 + w 1 + w 5)
    linarith only [total, hi, e10])
  have c39 := loss_pair w p 40 13 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 3 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c40 := loss_pair w p 41 27 (by
    change 2*p < (w 2 + w 4 + w 6) + (w 1 + w 3 + w 5)
    linarith only [total, hi, (isolated 7).1])
  have c41 := loss_pair w p 46 4 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 6)
    linarith only [total, hi, e4])
  have c42 := loss_pair w p 47 8 (by
    change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 2 + w 5)
    linarith only [total, hi, (isolated 7).2])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42

private lemma polynomial_5_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 4*p^2*(1-p)^6 + (56-(23))*p^3*(1-p)^5 + 65*p^4*(1-p)^4 + 55*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 4*p^2*(1-p)^6 + (56-(23))*p^3*(1-p)^5 + 65*p^4*(1-p)^4 + 55*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((789:ℝ)/32768)*(12*p-3)^0*(4-12*p)^8 +
    ((6709:ℝ)/24576)*(12*p-3)^1*(4-12*p)^7 +
    ((15347:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((85831:ℝ)/27648)*(12*p-3)^3*(4-12*p)^5 +
    ((5365:ℝ)/1152)*(12*p-3)^4*(4-12*p)^4 +
    ((67759:ℝ)/15552)*(12*p-3)^5*(4-12*p)^3 +
    ((14561:ℝ)/5832)*(12*p-3)^6*(4-12*p)^2 +
    ((7037:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((734:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_6_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 24 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 6
  have c5 := loss_le_one w p 7
  have c6 := loss_le_one w p 8
  have c7 := loss_le_one w p 11
  have c8 := loss_le_one w p 12
  have c9 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c10 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c11 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c12 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c13 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c14 := loss_le_one w p 21
  have c15 := loss_le_one w p 22
  have c16 := loss_le_one w p 23
  have c17 := loss_le_one w p 26
  have c18 := loss_le_one w p 27
  have c19 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c20 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c21 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c22 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c23 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c24 := loss_le_one w p 36
  have c25 := loss_le_one w p 37
  have c26 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c27 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e11, hw 2])
  have c28 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c29 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c30 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c31 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e10, hw 3])
  have c32 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e11, hw 3])
  have c33 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e12, hw 3])
  have c34 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e13, hw 3])
  have c35 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e14, hw 3])
  have c36 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e10, hw 5])
  have c37 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e11, hw 5])
  have c38 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c39 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  have c40 := loss_pair w p 25 13 (by
    change 2*p < (w 1 + w 2 + w 7) + (w 0 + w 3 + w 6)
    linarith only [total, hi, e9])
  have c41 := loss_pair w p 28 10 (by
    change 2*p < (w 1 + w 3 + w 6) + (w 0 + w 2 + w 7)
    linarith only [total, hi, e9])
  have c42 := loss_pair w p 29 15 (by
    change 2*p < (w 1 + w 3 + w 7) + (w 0 + w 4 + w 5)
    linarith only [total, hi, e3])
  have c43 := loss_pair w p 30 9 (by
    change 2*p < (w 1 + w 4 + w 5) + (w 0 + w 2 + w 6)
    linarith only [total, hi, e8])
  have c44 := loss_pair w p 38 5 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e9])
  have c45 := loss_pair w p 39 4 (by
    change 2*p < (w 2 + w 3 + w 7) + (w 0 + w 1 + w 6)
    linarith only [total, hi, e9])
  have c46 := loss_pair w p 40 14 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 3 + w 7)
    linarith only [total, hi, (isolated 6).2])
  have c47 := loss_pair w p 46 24 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 1 + w 2 + w 6)
    linarith only [total, hi, (isolated 7).1])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47

private lemma polynomial_6_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 5*p^2*(1-p)^6 + (56-(24))*p^3*(1-p)^5 + 61*p^4*(1-p)^4 + 54*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 5*p^2*(1-p)^6 + (56-(24))*p^3*(1-p)^5 + 61*p^4*(1-p)^4 + 54*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((1713:ℝ)/65536)*(12*p-3)^0*(4-12*p)^8 +
    ((869:ℝ)/3072)*(12*p-3)^1*(4-12*p)^7 +
    ((15461:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((21209:ℝ)/6912)*(12*p-3)^3*(4-12*p)^5 +
    ((94141:ℝ)/20736)*(12*p-3)^4*(4-12*p)^4 +
    ((32683:ℝ)/7776)*(12*p-3)^5*(4-12*p)^3 +
    ((43:ℝ)/18)*(12*p-3)^6*(4-12*p)^2 +
    ((6689:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((694:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_7_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 28 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_one w p 9
  have c10 := loss_le_one w p 10
  have c11 := loss_le_one w p 11
  have c12 := loss_le_one w p 12
  have c13 := loss_le_one w p 13
  have c14 := loss_le_one w p 14
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_one w p 24
  have c25 := loss_le_one w p 25
  have c26 := loss_le_one w p 26
  have c27 := loss_le_one w p 27
  have c28 := loss_le_one w p 28
  have c29 := loss_le_one w p 29
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_one w p 36
  have c37 := loss_le_one w p 37
  have c38 := loss_le_one w p 38
  have c39 := loss_le_one w p 39
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e9, hw 2])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e11, hw 2])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e9, hw 3])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e10, hw 3])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e11, hw 3])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e12, hw 3])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e13, hw 3])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e14, hw 3])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_7_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 6*p^2*(1-p)^6 + (56-(28))*p^3*(1-p)^5 + 53*p^4*(1-p)^4 + 52*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 6*p^2*(1-p)^6 + (56-(28))*p^3*(1-p)^5 + 53*p^4*(1-p)^4 + 52*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((3:ℝ)/256)*(12*p-3)^0*(4-12*p)^8 +
    ((29:ℝ)/192)*(12*p-3)^1*(4-12*p)^7 +
    ((283:ℝ)/384)*(12*p-3)^2*(4-12*p)^6 +
    ((3289:ℝ)/1728)*(12*p-3)^3*(4-12*p)^5 +
    ((2249:ℝ)/768)*(12*p-3)^4*(4-12*p)^4 +
    ((1205:ℝ)/432)*(12*p-3)^5*(4-12*p)^3 +
    ((175:ℝ)/108)*(12*p-3)^6*(4-12*p)^2 +
    ((19:ℝ)/36)*(12*p-3)^7*(4-12*p)^1 +
    ((2:ℝ)/27)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_8_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : p < w 4+w 7)
    (e12 : w 5+w 6 ≤ p)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ (47:ℝ)/2 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 4
  have c2 := loss_le_one w p 6
  have c3 := loss_le_one w p 7
  have c4 := loss_le_one w p 8
  have c5 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c6 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c7 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c8 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c9 := loss_le_one w p 21
  have c10 := loss_le_one w p 22
  have c11 := loss_le_one w p 23
  have c12 := loss_le_one w p 24
  have c13 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c14 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c15 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c16 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c17 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e8, hw 2])
  have c18 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e11, hw 2])
  have c19 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c20 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c21 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c22 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c23 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e8, hw 6])
  have c24 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e11, hw 5])
  have c25 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e11, hw 6])
  have c26 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e13, hw 6])
  have c27 := loss_pair w p 25 16 (by
    change 2*p < (w 1 + w 2 + w 7) + (w 0 + w 4 + w 6)
    linarith only [total, hi, e6])
  have c28 := loss_pair w p 26 18 (by
    change 2*p < (w 1 + w 3 + w 4) + (w 0 + w 5 + w 6)
    linarith only [total, hi, e4])
  have c29 := loss_pair w p 27 10 (by
    change 2*p < (w 1 + w 3 + w 5) + (w 0 + w 2 + w 7)
    linarith only [total, hi, e10])
  have c30 := loss_pair w p 30 13 (by
    change 2*p < (w 1 + w 4 + w 5) + (w 0 + w 3 + w 6)
    linarith only [total, hi, e4])
  have c31 := loss_pair w p 31 12 (by
    change 2*p < (w 1 + w 4 + w 6) + (w 0 + w 3 + w 5)
    linarith only [total, hi, e4])
  have c32 := loss_pair w p 36 33 (by
    change 2*p < (w 2 + w 3 + w 4) + (w 1 + w 5 + w 6)
    linarith only [total, hi, (isolated 7).1])
  have c33 := loss_pair w p 37 5 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e10])
  have c34 := loss_pair w p 37 31 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 1 + w 4 + w 6)
    linarith only [total, hi, (isolated 7).1])
  have c35 := loss_pair w p 38 15 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 4 + w 5)
    linarith only [total, hi, (isolated 7).2])
  have c36 := loss_pair w p 40 28 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 1 + w 3 + w 6)
    linarith only [total, hi, (isolated 7).1])
  have c37 := loss_pair w p 41 5 (by
    change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e6])
  have c38 := loss_pair w p 41 12 (by
    change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 3 + w 5)
    linarith only [total, hi, (isolated 7).2])
  have c39 := loss_pair w p 43 11 (by
    change 2*p < (w 2 + w 5 + w 6) + (w 0 + w 3 + w 4)
    linarith only [total, hi, (isolated 7).2])
  have c40 := loss_pair w p 46 9 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 2 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c41 := loss_pair w p 47 3 (by
    change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 1 + w 5)
    linarith only [total, hi, e4])
  have c42 := loss_pair w p 49 2 (by
    change 2*p < (w 3 + w 5 + w 6) + (w 0 + w 1 + w 4)
    linarith only [total, hi, e4])
  have c43 := loss_pair w p 52 1 (by
    change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 1 + w 3)
    linarith only [total, hi, e4])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31/2 + c32 + c33/2 + c34/2 + c35 + c36 + c37/2 + c38/2 + c39 + c40 + c41 + c42 + c43

private lemma polynomial_8_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 4*p^2*(1-p)^6 + (56-((47:ℝ)/2))*p^3*(1-p)^5 + 66*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 4*p^2*(1-p)^6 + (56-((47:ℝ)/2))*p^3*(1-p)^5 + 66*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((3129:ℝ)/131072)*(12*p-3)^0*(4-12*p)^8 +
    ((26755:ℝ)/98304)*(12*p-3)^1*(4-12*p)^7 +
    ((30709:ℝ)/24576)*(12*p-3)^2*(4-12*p)^6 +
    ((57395:ℝ)/18432)*(12*p-3)^3*(4-12*p)^5 +
    ((97061:ℝ)/20736)*(12*p-3)^4*(4-12*p)^4 +
    ((1895:ℝ)/432)*(12*p-3)^5*(4-12*p)^3 +
    ((2447:ℝ)/972)*(12*p-3)^6*(4-12*p)^2 +
    ((7105:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((742:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_9_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ (47:ℝ)/2 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 6
  have c5 := loss_le_one w p 7
  have c6 := loss_le_one w p 8
  have c7 := loss_le_one w p 9
  have c8 := loss_le_one w p 11
  have c9 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c10 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c11 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c12 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c13 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c14 := loss_le_one w p 21
  have c15 := loss_le_one w p 22
  have c16 := loss_le_one w p 24
  have c17 := loss_le_one w p 26
  have c18 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c19 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c20 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c21 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c22 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c23 := loss_le_one w p 36
  have c24 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e8, hw 2])
  have c25 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e11, hw 2])
  have c26 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c27 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c28 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c29 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c30 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e12, hw 3])
  have c31 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c32 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e8, hw 6])
  have c33 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e12, hw 4])
  have c34 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e11, hw 5])
  have c35 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e11, hw 6])
  have c36 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  have c37 := loss_pair w p 25 15 (by
    change 2*p < (w 1 + w 2 + w 7) + (w 0 + w 4 + w 5)
    linarith only [total, hi, e7])
  have c38 := loss_pair w p 25 16 (by
    change 2*p < (w 1 + w 2 + w 7) + (w 0 + w 4 + w 6)
    linarith only [total, hi, e6])
  have c39 := loss_pair w p 27 10 (by
    change 2*p < (w 1 + w 3 + w 5) + (w 0 + w 2 + w 7)
    linarith only [total, hi, e10])
  have c40 := loss_pair w p 28 10 (by
    change 2*p < (w 1 + w 3 + w 6) + (w 0 + w 2 + w 7)
    linarith only [total, hi, e9])
  have c41 := loss_pair w p 28 15 (by
    change 2*p < (w 1 + w 3 + w 6) + (w 0 + w 4 + w 5)
    linarith only [total, hi, e4])
  have c42 := loss_pair w p 31 12 (by
    change 2*p < (w 1 + w 4 + w 6) + (w 0 + w 3 + w 5)
    linarith only [total, hi, e4])
  have c43 := loss_pair w p 37 5 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e10])
  have c44 := loss_pair w p 37 16 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 0 + w 4 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c45 := loss_pair w p 38 30 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 1 + w 4 + w 5)
    linarith only [total, hi, (isolated 7).1])
  have c46 := loss_pair w p 40 13 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 3 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c47 := loss_pair w p 41 5 (by
    change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e6])
  have c48 := loss_pair w p 41 27 (by
    change 2*p < (w 2 + w 4 + w 6) + (w 1 + w 3 + w 5)
    linarith only [total, hi, (isolated 7).1])
  have c49 := loss_pair w p 46 4 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 6)
    linarith only [total, hi, e4])
  have c50 := loss_pair w p 47 23 (by
    change 2*p < (w 3 + w 4 + w 6) + (w 1 + w 2 + w 5)
    linarith only [total, hi, (isolated 7).1])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37/2 + c38/2 + c39/2 + c40/2 + c41/2 + c42 + c43/2 + c44/2 + c45 + c46 + c47/2 + c48/2 + c49 + c50

private lemma polynomial_9_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 5*p^2*(1-p)^6 + (56-((47:ℝ)/2))*p^3*(1-p)^5 + 63*p^4*(1-p)^4 + 55*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 5*p^2*(1-p)^6 + (56-((47:ℝ)/2))*p^3*(1-p)^5 + 63*p^4*(1-p)^4 + 55*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((4047:ℝ)/131072)*(12*p-3)^0*(4-12*p)^8 +
    ((31885:ℝ)/98304)*(12*p-3)^1*(4-12*p)^7 +
    ((34807:ℝ)/24576)*(12*p-3)^2*(4-12*p)^6 +
    ((188621:ℝ)/55296)*(12*p-3)^3*(4-12*p)^5 +
    ((103723:ℝ)/20736)*(12*p-3)^4*(4-12*p)^4 +
    ((71539:ℝ)/15552)*(12*p-3)^5*(4-12*p)^3 +
    ((15169:ℝ)/5832)*(12*p-3)^6*(4-12*p)^2 +
    ((7253:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((250:ℝ)/2187)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_10_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ (47:ℝ)/2 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 6
  have c5 := loss_le_one w p 7
  have c6 := loss_le_one w p 8
  have c7 := loss_le_one w p 9
  have c8 := loss_le_one w p 11
  have c9 := loss_le_one w p 12
  have c10 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c11 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c12 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c13 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c14 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c15 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c16 := loss_le_one w p 21
  have c17 := loss_le_one w p 22
  have c18 := loss_le_one w p 23
  have c19 := loss_le_one w p 24
  have c20 := loss_le_one w p 26
  have c21 := loss_le_one w p 27
  have c22 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c23 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c24 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c25 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c26 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c27 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c28 := loss_le_one w p 36
  have c29 := loss_le_one w p 37
  have c30 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e8, hw 2])
  have c31 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c32 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e11, hw 2])
  have c33 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c34 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c35 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c36 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e10, hw 3])
  have c37 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c38 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e12, hw 3])
  have c39 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c40 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e8, hw 6])
  have c41 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e10, hw 5])
  have c42 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e11, hw 5])
  have c43 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c44 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  have c45 := loss_pair w p 25 13 (by
    change 2*p < (w 1 + w 2 + w 7) + (w 0 + w 3 + w 6)
    linarith only [total, hi, e9])
  have c46 := loss_pair w p 28 15 (by
    change 2*p < (w 1 + w 3 + w 6) + (w 0 + w 4 + w 5)
    linarith only [total, hi, e4])
  have c47 := loss_pair w p 30 10 (by
    change 2*p < (w 1 + w 4 + w 5) + (w 0 + w 2 + w 7)
    linarith only [total, hi, e7])
  have c48 := loss_pair w p 38 5 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e9])
  have c49 := loss_pair w p 38 15 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 4 + w 5)
    linarith only [total, hi, (isolated 7).2])
  have c50 := loss_pair w p 40 5 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e7])
  have c51 := loss_pair w p 40 28 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 1 + w 3 + w 6)
    linarith only [total, hi, (isolated 7).1])
  have c52 := loss_pair w p 46 4 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 6)
    linarith only [total, hi, e4])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46/2 + c47 + c48/2 + c49/2 + c50/2 + c51/2 + c52

private lemma polynomial_10_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 6*p^2*(1-p)^6 + (56-((47:ℝ)/2))*p^3*(1-p)^5 + 60*p^4*(1-p)^4 + 54*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 6*p^2*(1-p)^6 + (56-((47:ℝ)/2))*p^3*(1-p)^5 + 60*p^4*(1-p)^4 + 54*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((4965:ℝ)/131072)*(12*p-3)^0*(4-12*p)^8 +
    ((37015:ℝ)/98304)*(12*p-3)^1*(4-12*p)^7 +
    ((38905:ℝ)/24576)*(12*p-3)^2*(4-12*p)^6 +
    ((205057:ℝ)/55296)*(12*p-3)^3*(4-12*p)^5 +
    ((12265:ℝ)/2304)*(12*p-3)^4*(4-12*p)^4 +
    ((37429:ℝ)/7776)*(12*p-3)^5*(4-12*p)^3 +
    ((1957:ℝ)/729)*(12*p-3)^6*(4-12*p)^2 +
    ((2467:ℝ)/2916)*(12*p-3)^7*(4-12*p)^1 +
    ((758:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_11_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 25 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_one w p 9
  have c10 := loss_le_one w p 10
  have c11 := loss_le_one w p 11
  have c12 := loss_le_one w p 12
  have c13 := loss_le_one w p 13
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_one w p 24
  have c25 := loss_le_one w p 25
  have c26 := loss_le_one w p 26
  have c27 := loss_le_one w p 27
  have c28 := loss_le_one w p 28
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_one w p 36
  have c37 := loss_le_one w p 37
  have c38 := loss_le_one w p 38
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e8, hw 2])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e9, hw 2])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e11, hw 2])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e9, hw 3])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e10, hw 3])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e12, hw 3])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e8, hw 6])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_11_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 7*p^2*(1-p)^6 + (56-(25))*p^3*(1-p)^5 + 56*p^4*(1-p)^4 + 52*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 7*p^2*(1-p)^6 + (56-(25))*p^3*(1-p)^5 + 56*p^4*(1-p)^4 + 52*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((2469:ℝ)/65536)*(12*p-3)^0*(4-12*p)^8 +
    ((18035:ℝ)/49152)*(12*p-3)^1*(4-12*p)^7 +
    ((4667:ℝ)/3072)*(12*p-3)^2*(4-12*p)^6 +
    ((97219:ℝ)/27648)*(12*p-3)^3*(4-12*p)^5 +
    ((4319:ℝ)/864)*(12*p-3)^4*(4-12*p)^4 +
    ((1937:ℝ)/432)*(12*p-3)^5*(4-12*p)^3 +
    ((7243:ℝ)/2916)*(12*p-3)^6*(4-12*p)^2 +
    ((6809:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((694:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_12_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 25 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_one w p 9
  have c10 := loss_le_one w p 10
  have c11 := loss_le_one w p 11
  have c12 := loss_le_one w p 12
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_one w p 15
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_one w p 24
  have c25 := loss_le_one w p 26
  have c26 := loss_le_one w p 27
  have c27 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c28 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c29 := loss_le_one w p 30
  have c30 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c31 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c32 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c33 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c34 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c35 := loss_le_one w p 36
  have c36 := loss_le_one w p 37
  have c37 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e7, hw 2])
  have c38 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e8, hw 2])
  have c39 := loss_le_one w p 40
  have c40 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c41 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e11, hw 2])
  have c42 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c43 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c44 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c45 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e7, hw 4])
  have c46 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c47 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e7, hw 5])
  have c48 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c49 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c50 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e10, hw 5])
  have c51 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e11, hw 5])
  have c52 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c53 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  have c54 := loss_pair w p 46 25 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 1 + w 2 + w 7)
    linarith only [total, hi, (isolated 6).1])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54

private lemma polynomial_12_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 7*p^2*(1-p)^6 + (56-(25))*p^3*(1-p)^5 + 56*p^4*(1-p)^4 + 53*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 7*p^2*(1-p)^6 + (56-(25))*p^3*(1-p)^5 + 56*p^4*(1-p)^4 + 53*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((39:ℝ)/1024)*(12*p-3)^0*(4-12*p)^8 +
    ((1139:ℝ)/3072)*(12*p-3)^1*(4-12*p)^7 +
    ((4715:ℝ)/3072)*(12*p-3)^2*(4-12*p)^6 +
    ((10913:ℝ)/3072)*(12*p-3)^3*(4-12*p)^5 +
    ((104731:ℝ)/20736)*(12*p-3)^4*(4-12*p)^4 +
    ((70469:ℝ)/15552)*(12*p-3)^5*(4-12*p)^3 +
    ((1627:ℝ)/648)*(12*p-3)^6*(4-12*p)^2 +
    ((85:ℝ)/108)*(12*p-3)^7*(4-12*p)^1 +
    ((26:ℝ)/243)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_13_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 22 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_one w p 9
  have c10 := loss_le_one w p 10
  have c11 := loss_le_one w p 11
  have c12 := loss_le_one w p 12
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_one w p 24
  have c25 := loss_le_one w p 25
  have c26 := loss_le_one w p 26
  have c27 := loss_le_one w p 27
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_one w p 36
  have c37 := loss_le_one w p 37
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e7, hw 2])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e8, hw 2])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e9, hw 2])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e11, hw 2])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e9, hw 3])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e7, hw 4])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e7, hw 5])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_13_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 8*p^2*(1-p)^6 + (56-(22))*p^3*(1-p)^5 + 59*p^4*(1-p)^4 + 51*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 8*p^2*(1-p)^6 + (56-(22))*p^3*(1-p)^5 + 59*p^4*(1-p)^4 + 51*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((4143:ℝ)/65536)*(12*p-3)^0*(4-12*p)^8 +
    ((28457:ℝ)/49152)*(12*p-3)^1*(4-12*p)^7 +
    ((3511:ℝ)/1536)*(12*p-3)^2*(4-12*p)^6 +
    ((8801:ℝ)/1728)*(12*p-3)^3*(4-12*p)^5 +
    ((72757:ℝ)/10368)*(12*p-3)^4*(4-12*p)^4 +
    ((95347:ℝ)/15552)*(12*p-3)^5*(4-12*p)^3 +
    ((6455:ℝ)/1944)*(12*p-3)^6*(4-12*p)^2 +
    ((2975:ℝ)/2916)*(12*p-3)^7*(4-12*p)^1 +
    ((298:ℝ)/2187)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_14_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 19 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_one w p 9
  have c10 := loss_le_one w p 10
  have c11 := loss_le_one w p 11
  have c12 := loss_le_zero w p 12 (by
    change p < w 0 + w 3 + w 5
    linarith only [e6, hw 0])
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_one w p 24
  have c25 := loss_le_one w p 25
  have c26 := loss_le_one w p 26
  have c27 := loss_le_zero w p 27 (by
    change p < w 1 + w 3 + w 5
    linarith only [e6, hw 1])
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_one w p 36
  have c37 := loss_le_zero w p 37 (by
    change p < w 2 + w 3 + w 5
    linarith only [e6, hw 2])
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e7, hw 2])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e8, hw 2])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e9, hw 2])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e11, hw 2])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e6, hw 4])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e7, hw 4])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e6, hw 6])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e6, hw 7])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_14_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 9*p^2*(1-p)^6 + (56-(19))*p^3*(1-p)^5 + 62*p^4*(1-p)^4 + 49*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 9*p^2*(1-p)^6 + (56-(19))*p^3*(1-p)^5 + 62*p^4*(1-p)^4 + 49*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((2895:ℝ)/32768)*(12*p-3)^0*(4-12*p)^8 +
    ((19345:ℝ)/24576)*(12*p-3)^1*(4-12*p)^7 +
    ((9329:ℝ)/3072)*(12*p-3)^2*(4-12*p)^6 +
    ((183415:ℝ)/27648)*(12*p-3)^3*(4-12*p)^5 +
    ((62099:ℝ)/6912)*(12*p-3)^4*(4-12*p)^4 +
    ((40075:ℝ)/5184)*(12*p-3)^5*(4-12*p)^3 +
    ((8029:ℝ)/1944)*(12*p-3)^6*(4-12*p)^2 +
    ((3655:ℝ)/2916)*(12*p-3)^7*(4-12*p)^1 +
    ((362:ℝ)/2187)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_15_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : p < w 3+w 4)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 16 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_one w p 9
  have c10 := loss_le_one w p 10
  have c11 := loss_le_zero w p 11 (by
    change p < w 0 + w 3 + w 4
    linarith only [e5, hw 0])
  have c12 := loss_le_zero w p 12 (by
    change p < w 0 + w 3 + w 5
    linarith only [e6, hw 0])
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_one w p 24
  have c25 := loss_le_one w p 25
  have c26 := loss_le_zero w p 26 (by
    change p < w 1 + w 3 + w 4
    linarith only [e5, hw 1])
  have c27 := loss_le_zero w p 27 (by
    change p < w 1 + w 3 + w 5
    linarith only [e6, hw 1])
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_zero w p 36 (by
    change p < w 2 + w 3 + w 4
    linarith only [e5, hw 2])
  have c37 := loss_le_zero w p 37 (by
    change p < w 2 + w 3 + w 5
    linarith only [e6, hw 2])
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e7, hw 2])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e8, hw 2])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e9, hw 2])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e11, hw 2])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e13, hw 2])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e14, hw 2])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e5, hw 5])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e5, hw 6])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e5, hw 7])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e6, hw 6])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e6, hw 7])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_15_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 10*p^2*(1-p)^6 + (56-(16))*p^3*(1-p)^5 + 65*p^4*(1-p)^4 + 46*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 10*p^2*(1-p)^6 + (56-(16))*p^3*(1-p)^5 + 65*p^4*(1-p)^4 + 46*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((3705:ℝ)/32768)*(12*p-3)^0*(4-12*p)^8 +
    ((24367:ℝ)/24576)*(12*p-3)^1*(4-12*p)^7 +
    ((2897:ℝ)/768)*(12*p-3)^2*(4-12*p)^6 +
    ((28127:ℝ)/3456)*(12*p-3)^3*(4-12*p)^5 +
    ((75335:ℝ)/6912)*(12*p-3)^4*(4-12*p)^4 +
    ((24061:ℝ)/2592)*(12*p-3)^5*(4-12*p)^3 +
    ((7163:ℝ)/1458)*(12*p-3)^6*(4-12*p)^2 +
    ((12929:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((1270:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_16_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : p < w 4+w 7)
    (e12 : w 5+w 6 ≤ p)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 26 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 8
  have c6 := loss_le_one w p 9
  have c7 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c8 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c9 := loss_le_one w p 16
  have c10 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c11 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c12 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c13 := loss_le_one w p 21
  have c14 := loss_le_one w p 22
  have c15 := loss_le_one w p 24
  have c16 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c17 := loss_le_one w p 26
  have c18 := loss_le_one w p 27
  have c19 := loss_le_one w p 28
  have c20 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c21 := loss_le_one w p 30
  have c22 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c23 := loss_le_one w p 33
  have c24 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c25 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c26 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c27 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c28 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e4, hw 5])
  have c29 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e4, hw 6])
  have c30 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c31 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c32 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e8, hw 6])
  have c33 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e11, hw 5])
  have c34 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e11, hw 6])
  have c35 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e13, hw 6])
  have c36 := loss_pair w p 36 18 (by
    change 2*p < (w 2 + w 3 + w 4) + (w 0 + w 5 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c37 := loss_pair w p 37 31 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 1 + w 4 + w 6)
    linarith only [total, hi, (isolated 7).1])
  have c38 := loss_pair w p 38 15 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 4 + w 5)
    linarith only [total, hi, (isolated 7).2])
  have c39 := loss_pair w p 40 13 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 3 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c40 := loss_pair w p 41 12 (by
    change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 3 + w 5)
    linarith only [total, hi, (isolated 7).2])
  have c41 := loss_pair w p 43 11 (by
    change 2*p < (w 2 + w 5 + w 6) + (w 0 + w 3 + w 4)
    linarith only [total, hi, (isolated 7).2])
  have c42 := loss_pair w p 46 5 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e3])
  have c43 := loss_pair w p 47 23 (by
    change 2*p < (w 3 + w 4 + w 6) + (w 1 + w 2 + w 5)
    linarith only [total, hi, (isolated 7).1])
  have c44 := loss_pair w p 49 7 (by
    change 2*p < (w 3 + w 5 + w 6) + (w 0 + w 2 + w 4)
    linarith only [total, hi, (isolated 7).2])
  have c45 := loss_pair w p 52 6 (by
    change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 2 + w 3)
    linarith only [total, hi, (isolated 7).2])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45

private lemma polynomial_16_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 5*p^2*(1-p)^6 + (56-(26))*p^3*(1-p)^5 + 60*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 5*p^2*(1-p)^6 + (56-(26))*p^3*(1-p)^5 + 60*p^4*(1-p)^4 + 56*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((75:ℝ)/4096)*(12*p-3)^0*(4-12*p)^8 +
    ((1333:ℝ)/6144)*(12*p-3)^1*(4-12*p)^7 +
    ((12497:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((11831:ℝ)/4608)*(12*p-3)^3*(4-12*p)^5 +
    ((40375:ℝ)/10368)*(12*p-3)^4*(4-12*p)^4 +
    ((3571:ℝ)/972)*(12*p-3)^5*(4-12*p)^3 +
    ((6181:ℝ)/2916)*(12*p-3)^6*(4-12*p)^2 +
    ((2003:ℝ)/2916)*(12*p-3)^7*(4-12*p)^1 +
    ((70:ℝ)/729)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_17_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 25 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 6
  have c6 := loss_le_one w p 7
  have c7 := loss_le_one w p 9
  have c8 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c9 := loss_le_one w p 11
  have c10 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c11 := loss_le_one w p 15
  have c12 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c13 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c14 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c15 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c16 := loss_le_one w p 21
  have c17 := loss_le_one w p 22
  have c18 := loss_le_one w p 23
  have c19 := loss_le_one w p 24
  have c20 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c21 := loss_le_one w p 26
  have c22 := loss_le_one w p 27
  have c23 := loss_le_one w p 28
  have c24 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c25 := loss_le_one w p 31
  have c26 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c27 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c28 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c29 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c30 := loss_le_one w p 36
  have c31 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c32 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c33 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c34 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e4, hw 5])
  have c35 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e4, hw 6])
  have c36 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c37 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e12, hw 3])
  have c38 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c39 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e8, hw 6])
  have c40 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e12, hw 4])
  have c41 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e11, hw 5])
  have c42 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e11, hw 6])
  have c43 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  have c44 := loss_pair w p 37 16 (by
    change 2*p < (w 2 + w 3 + w 5) + (w 0 + w 4 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c45 := loss_pair w p 38 30 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 1 + w 4 + w 5)
    linarith only [total, hi, (isolated 7).1])
  have c46 := loss_pair w p 40 13 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 3 + w 6)
    linarith only [total, hi, (isolated 7).2])
  have c47 := loss_pair w p 41 12 (by
    change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 3 + w 5)
    linarith only [total, hi, (isolated 7).2])
  have c48 := loss_pair w p 46 5 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e3])
  have c49 := loss_pair w p 47 8 (by
    change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 2 + w 5)
    linarith only [total, hi, (isolated 7).2])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49

private lemma polynomial_17_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 6*p^2*(1-p)^6 + (56-(25))*p^3*(1-p)^5 + 59*p^4*(1-p)^4 + 55*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 6*p^2*(1-p)^6 + (56-(25))*p^3*(1-p)^5 + 59*p^4*(1-p)^4 + 55*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((129:ℝ)/4096)*(12*p-3)^0*(4-12*p)^8 +
    ((1981:ℝ)/6144)*(12*p-3)^1*(4-12*p)^7 +
    ((17003:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((90997:ℝ)/27648)*(12*p-3)^3*(4-12*p)^5 +
    ((153:ℝ)/32)*(12*p-3)^4*(4-12*p)^4 +
    ((7543:ℝ)/1728)*(12*p-3)^5*(4-12*p)^3 +
    ((4771:ℝ)/1944)*(12*p-3)^6*(4-12*p)^2 +
    ((757:ℝ)/972)*(12*p-3)^7*(4-12*p)^1 +
    ((26:ℝ)/243)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_18_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 24 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 6
  have c6 := loss_le_one w p 7
  have c7 := loss_le_one w p 8
  have c8 := loss_le_one w p 9
  have c9 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c10 := loss_le_one w p 11
  have c11 := loss_le_one w p 12
  have c12 := loss_le_one w p 13
  have c13 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c14 := loss_le_one w p 15
  have c15 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c16 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c17 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c18 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c19 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c20 := loss_le_one w p 21
  have c21 := loss_le_one w p 22
  have c22 := loss_le_one w p 23
  have c23 := loss_le_one w p 24
  have c24 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c25 := loss_le_one w p 26
  have c26 := loss_le_one w p 27
  have c27 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c28 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c29 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c30 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c31 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c32 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c33 := loss_le_one w p 36
  have c34 := loss_le_one w p 37
  have c35 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c36 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c37 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c38 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c39 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e4, hw 5])
  have c40 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e4, hw 6])
  have c41 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e10, hw 3])
  have c42 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c43 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e12, hw 3])
  have c44 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c45 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e8, hw 6])
  have c46 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e10, hw 5])
  have c47 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e11, hw 5])
  have c48 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c49 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  have c50 := loss_pair w p 38 30 (by
    change 2*p < (w 2 + w 3 + w 6) + (w 1 + w 4 + w 5)
    linarith only [total, hi, (isolated 7).1])
  have c51 := loss_pair w p 40 28 (by
    change 2*p < (w 2 + w 4 + w 5) + (w 1 + w 3 + w 6)
    linarith only [total, hi, (isolated 7).1])
  have c52 := loss_pair w p 46 5 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e3])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52

private lemma polynomial_18_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 7*p^2*(1-p)^6 + (56-(24))*p^3*(1-p)^5 + 58*p^4*(1-p)^4 + 54*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 7*p^2*(1-p)^6 + (56-(24))*p^3*(1-p)^5 + 58*p^4*(1-p)^4 + 54*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((183:ℝ)/4096)*(12*p-3)^0*(4-12*p)^8 +
    ((2629:ℝ)/6144)*(12*p-3)^1*(4-12*p)^7 +
    ((21509:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((3469:ℝ)/864)*(12*p-3)^3*(4-12*p)^5 +
    ((58769:ℝ)/10368)*(12*p-3)^4*(4-12*p)^4 +
    ((39319:ℝ)/7776)*(12*p-3)^5*(4-12*p)^3 +
    ((2033:ℝ)/729)*(12*p-3)^6*(4-12*p)^2 +
    ((2539:ℝ)/2916)*(12*p-3)^7*(4-12*p)^1 +
    ((86:ℝ)/729)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_19_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 23 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_one w p 9
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c11 := loss_le_one w p 11
  have c12 := loss_le_one w p 12
  have c13 := loss_le_one w p 13
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_one w p 24
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c26 := loss_le_one w p 26
  have c27 := loss_le_one w p 27
  have c28 := loss_le_one w p 28
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_one w p 36
  have c37 := loss_le_one w p 37
  have c38 := loss_le_one w p 38
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e9, hw 2])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e4, hw 5])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e4, hw 6])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e9, hw 3])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e10, hw 3])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e12, hw 3])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e8, hw 6])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_19_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 8*p^2*(1-p)^6 + (56-(23))*p^3*(1-p)^5 + 57*p^4*(1-p)^4 + 52*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 8*p^2*(1-p)^6 + (56-(23))*p^3*(1-p)^5 + 57*p^4*(1-p)^4 + 52*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((3765:ℝ)/65536)*(12*p-3)^0*(4-12*p)^8 +
    ((26027:ℝ)/49152)*(12*p-3)^1*(4-12*p)^7 +
    ((25823:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((130021:ℝ)/27648)*(12*p-3)^3*(4-12*p)^5 +
    ((134857:ℝ)/20736)*(12*p-3)^4*(4-12*p)^4 +
    ((22163:ℝ)/3888)*(12*p-3)^5*(4-12*p)^3 +
    ((9029:ℝ)/2916)*(12*p-3)^6*(4-12*p)^2 +
    ((8345:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((838:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_20_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 23 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 6
  have c6 := loss_le_one w p 7
  have c7 := loss_le_one w p 8
  have c8 := loss_le_one w p 9
  have c9 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c10 := loss_le_one w p 11
  have c11 := loss_le_one w p 12
  have c12 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c13 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c14 := loss_le_one w p 15
  have c15 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c16 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c17 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c18 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c19 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c20 := loss_le_one w p 21
  have c21 := loss_le_one w p 22
  have c22 := loss_le_one w p 23
  have c23 := loss_le_one w p 24
  have c24 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c25 := loss_le_one w p 26
  have c26 := loss_le_one w p 27
  have c27 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c28 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c29 := loss_le_one w p 30
  have c30 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c31 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c32 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c33 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c34 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c35 := loss_le_one w p 36
  have c36 := loss_le_one w p 37
  have c37 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e7, hw 2])
  have c38 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c39 := loss_le_one w p 40
  have c40 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c41 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c42 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c43 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e4, hw 5])
  have c44 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e4, hw 6])
  have c45 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e7, hw 4])
  have c46 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c47 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e7, hw 5])
  have c48 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c49 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c50 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e10, hw 5])
  have c51 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e11, hw 5])
  have c52 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c53 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  have c54 := loss_pair w p 46 5 (by
    change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 7)
    linarith only [total, hi, e3])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54

private lemma polynomial_20_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 8*p^2*(1-p)^6 + (56-(23))*p^3*(1-p)^5 + 57*p^4*(1-p)^4 + 53*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 8*p^2*(1-p)^6 + (56-(23))*p^3*(1-p)^5 + 57*p^4*(1-p)^4 + 53*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((237:ℝ)/4096)*(12*p-3)^0*(4-12*p)^8 +
    ((3277:ℝ)/6144)*(12*p-3)^1*(4-12*p)^7 +
    ((26015:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((43673:ℝ)/9216)*(12*p-3)^3*(4-12*p)^5 +
    ((33983:ℝ)/5184)*(12*p-3)^4*(4-12*p)^4 +
    ((89389:ℝ)/15552)*(12*p-3)^5*(4-12*p)^3 +
    ((18215:ℝ)/5832)*(12*p-3)^6*(4-12*p)^2 +
    ((2807:ℝ)/2916)*(12*p-3)^7*(4-12*p)^1 +
    ((94:ℝ)/729)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_21_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 20 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_one w p 9
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c11 := loss_le_one w p 11
  have c12 := loss_le_one w p 12
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_one w p 24
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c26 := loss_le_one w p 26
  have c27 := loss_le_one w p 27
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_one w p 36
  have c37 := loss_le_one w p 37
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e7, hw 2])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e9, hw 2])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e4, hw 5])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e4, hw 6])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e9, hw 3])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e7, hw 4])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e7, hw 5])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_21_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 9*p^2*(1-p)^6 + (56-(20))*p^3*(1-p)^5 + 60*p^4*(1-p)^4 + 51*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 9*p^2*(1-p)^6 + (56-(20))*p^3*(1-p)^5 + 60*p^4*(1-p)^4 + 51*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((5439:ℝ)/65536)*(12*p-3)^0*(4-12*p)^8 +
    ((36449:ℝ)/49152)*(12*p-3)^1*(4-12*p)^7 +
    ((35243:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((86809:ℝ)/13824)*(12*p-3)^3*(4-12*p)^5 +
    ((6545:ℝ)/768)*(12*p-3)^4*(4-12*p)^4 +
    ((38089:ℝ)/5184)*(12*p-3)^5*(4-12*p)^3 +
    ((22937:ℝ)/5832)*(12*p-3)^6*(4-12*p)^2 +
    ((3487:ℝ)/2916)*(12*p-3)^7*(4-12*p)^1 +
    ((346:ℝ)/2187)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_22_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 17 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_one w p 9
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c11 := loss_le_one w p 11
  have c12 := loss_le_zero w p 12 (by
    change p < w 0 + w 3 + w 5
    linarith only [e6, hw 0])
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_one w p 24
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c26 := loss_le_one w p 26
  have c27 := loss_le_zero w p 27 (by
    change p < w 1 + w 3 + w 5
    linarith only [e6, hw 1])
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_one w p 36
  have c37 := loss_le_zero w p 37 (by
    change p < w 2 + w 3 + w 5
    linarith only [e6, hw 2])
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e7, hw 2])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e9, hw 2])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e4, hw 5])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e4, hw 6])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e6, hw 4])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e7, hw 4])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e6, hw 6])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e6, hw 7])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_22_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 10*p^2*(1-p)^6 + (56-(17))*p^3*(1-p)^5 + 63*p^4*(1-p)^4 + 49*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 10*p^2*(1-p)^6 + (56-(17))*p^3*(1-p)^5 + 63*p^4*(1-p)^4 + 49*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((3543:ℝ)/32768)*(12*p-3)^0*(4-12*p)^8 +
    ((23341:ℝ)/24576)*(12*p-3)^1*(4-12*p)^7 +
    ((44471:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((216217:ℝ)/27648)*(12*p-3)^3*(4-12*p)^5 +
    ((108749:ℝ)/10368)*(12*p-3)^4*(4-12*p)^4 +
    ((139145:ℝ)/15552)*(12*p-3)^5*(4-12*p)^3 +
    ((27659:ℝ)/5832)*(12*p-3)^6*(4-12*p)^2 +
    ((463:ℝ)/324)*(12*p-3)^7*(4-12*p)^1 +
    ((410:ℝ)/2187)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_23_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : p < w 3+w 4)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 14 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_one w p 9
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c11 := loss_le_zero w p 11 (by
    change p < w 0 + w 3 + w 4
    linarith only [e5, hw 0])
  have c12 := loss_le_zero w p 12 (by
    change p < w 0 + w 3 + w 5
    linarith only [e6, hw 0])
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_one w p 24
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c26 := loss_le_zero w p 26 (by
    change p < w 1 + w 3 + w 4
    linarith only [e5, hw 1])
  have c27 := loss_le_zero w p 27 (by
    change p < w 1 + w 3 + w 5
    linarith only [e6, hw 1])
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_zero w p 36 (by
    change p < w 2 + w 3 + w 4
    linarith only [e5, hw 2])
  have c37 := loss_le_zero w p 37 (by
    change p < w 2 + w 3 + w 5
    linarith only [e6, hw 2])
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e7, hw 2])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e9, hw 2])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e10, hw 2])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e12, hw 2])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e4, hw 5])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e4, hw 6])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e5, hw 5])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e5, hw 6])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e5, hw 7])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e6, hw 6])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e6, hw 7])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_23_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 11*p^2*(1-p)^6 + (56-(14))*p^3*(1-p)^5 + 66*p^4*(1-p)^4 + 46*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 11*p^2*(1-p)^6 + (56-(14))*p^3*(1-p)^5 + 66*p^4*(1-p)^4 + 46*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((4353:ℝ)/32768)*(12*p-3)^0*(4-12*p)^8 +
    ((28363:ℝ)/24576)*(12*p-3)^1*(4-12*p)^7 +
    ((53507:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((128909:ℝ)/13824)*(12*p-3)^3*(4-12*p)^5 +
    ((128603:ℝ)/10368)*(12*p-3)^4*(4-12*p)^4 +
    ((81643:ℝ)/7776)*(12*p-3)^5*(4-12*p)^3 +
    ((4028:ℝ)/729)*(12*p-3)^6*(4-12*p)^2 +
    ((14465:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((1414:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_24_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 22 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_zero w p 9 (by
    change p < w 0 + w 2 + w 6
    linarith only [e3, hw 0])
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c11 := loss_le_one w p 11
  have c12 := loss_le_one w p 12
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_one w p 15
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_zero w p 24 (by
    change p < w 1 + w 2 + w 6
    linarith only [e3, hw 1])
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c26 := loss_le_one w p 26
  have c27 := loss_le_one w p 27
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_one w p 30
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_one w p 36
  have c37 := loss_le_one w p 37
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e3, hw 3])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c40 := loss_le_one w p 40
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e3, hw 4])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e3, hw 5])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e4, hw 5])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e3, hw 7])
  have c46 := loss_le_one w p 46
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e7, hw 4])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e7, hw 5])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e10, hw 5])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e11, hw 5])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_24_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 9*p^2*(1-p)^6 + (56-(22))*p^3*(1-p)^5 + 56*p^4*(1-p)^4 + 52*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 9*p^2*(1-p)^6 + (56-(22))*p^3*(1-p)^5 + 56*p^4*(1-p)^4 + 52*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((291:ℝ)/4096)*(12*p-3)^0*(4-12*p)^8 +
    ((3925:ℝ)/6144)*(12*p-3)^1*(4-12*p)^7 +
    ((30521:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((75515:ℝ)/13824)*(12*p-3)^3*(4-12*p)^5 +
    ((25721:ℝ)/3456)*(12*p-3)^4*(4-12*p)^4 +
    ((8345:ℝ)/1296)*(12*p-3)^5*(4-12*p)^3 +
    ((3361:ℝ)/972)*(12*p-3)^6*(4-12*p)^2 +
    ((1025:ℝ)/972)*(12*p-3)^7*(4-12*p)^1 +
    ((34:ℝ)/243)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_25_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 18 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_zero w p 9 (by
    change p < w 0 + w 2 + w 6
    linarith only [e3, hw 0])
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c11 := loss_le_one w p 11
  have c12 := loss_le_one w p 12
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_zero w p 24 (by
    change p < w 1 + w 2 + w 6
    linarith only [e3, hw 1])
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c26 := loss_le_one w p 26
  have c27 := loss_le_one w p 27
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_one w p 36
  have c37 := loss_le_one w p 37
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e3, hw 3])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e9, hw 2])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e3, hw 4])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e3, hw 5])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e4, hw 5])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e3, hw 7])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e9, hw 3])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e7, hw 4])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e7, hw 5])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e8, hw 5])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_25_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 10*p^2*(1-p)^6 + (56-(18))*p^3*(1-p)^5 + 61*p^4*(1-p)^4 + 50*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 10*p^2*(1-p)^6 + (56-(18))*p^3*(1-p)^5 + 61*p^4*(1-p)^4 + 50*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((1677:ℝ)/16384)*(12*p-3)^0*(4-12*p)^8 +
    ((11063:ℝ)/12288)*(12*p-3)^1*(4-12*p)^7 +
    ((21103:ℝ)/6144)*(12*p-3)^2*(4-12*p)^6 +
    ((34237:ℝ)/4608)*(12*p-3)^3*(4-12*p)^5 +
    ((68947:ℝ)/6912)*(12*p-3)^4*(4-12*p)^4 +
    ((22075:ℝ)/2592)*(12*p-3)^5*(4-12*p)^3 +
    ((122:ℝ)/27)*(12*p-3)^6*(4-12*p)^2 +
    ((11921:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((1174:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_26_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 15 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_zero w p 9 (by
    change p < w 0 + w 2 + w 6
    linarith only [e3, hw 0])
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c11 := loss_le_one w p 11
  have c12 := loss_le_zero w p 12 (by
    change p < w 0 + w 3 + w 5
    linarith only [e6, hw 0])
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_zero w p 24 (by
    change p < w 1 + w 2 + w 6
    linarith only [e3, hw 1])
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c26 := loss_le_one w p 26
  have c27 := loss_le_zero w p 27 (by
    change p < w 1 + w 3 + w 5
    linarith only [e6, hw 1])
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_one w p 36
  have c37 := loss_le_zero w p 37 (by
    change p < w 2 + w 3 + w 5
    linarith only [e6, hw 2])
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e3, hw 3])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e9, hw 2])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e3, hw 4])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e3, hw 5])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e4, hw 5])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e3, hw 7])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e6, hw 4])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e7, hw 4])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e6, hw 6])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e6, hw 7])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_26_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 11*p^2*(1-p)^6 + (56-(15))*p^3*(1-p)^5 + 64*p^4*(1-p)^4 + 48*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 11*p^2*(1-p)^6 + (56-(15))*p^3*(1-p)^5 + 64*p^4*(1-p)^4 + 48*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((8355:ℝ)/65536)*(12*p-3)^0*(4-12*p)^8 +
    ((54485:ℝ)/49152)*(12*p-3)^1*(4-12*p)^7 +
    ((25717:ℝ)/6144)*(12*p-3)^2*(4-12*p)^6 +
    ((248021:ℝ)/27648)*(12*p-3)^3*(4-12*p)^5 +
    ((30953:ℝ)/2592)*(12*p-3)^4*(4-12*p)^4 +
    ((9833:ℝ)/972)*(12*p-3)^5*(4-12*p)^3 +
    ((5179:ℝ)/972)*(12*p-3)^6*(4-12*p)^2 +
    ((13961:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((1366:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_27_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : p < w 3+w 4)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 12 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_one w p 8
  have c9 := loss_le_zero w p 9 (by
    change p < w 0 + w 2 + w 6
    linarith only [e3, hw 0])
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c11 := loss_le_zero w p 11 (by
    change p < w 0 + w 3 + w 4
    linarith only [e5, hw 0])
  have c12 := loss_le_zero w p 12 (by
    change p < w 0 + w 3 + w 5
    linarith only [e6, hw 0])
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_one w p 23
  have c24 := loss_le_zero w p 24 (by
    change p < w 1 + w 2 + w 6
    linarith only [e3, hw 1])
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c26 := loss_le_zero w p 26 (by
    change p < w 1 + w 3 + w 4
    linarith only [e5, hw 1])
  have c27 := loss_le_zero w p 27 (by
    change p < w 1 + w 3 + w 5
    linarith only [e6, hw 1])
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_zero w p 36 (by
    change p < w 2 + w 3 + w 4
    linarith only [e5, hw 2])
  have c37 := loss_le_zero w p 37 (by
    change p < w 2 + w 3 + w 5
    linarith only [e6, hw 2])
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e3, hw 3])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e9, hw 2])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e3, hw 4])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e3, hw 5])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e4, hw 5])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e3, hw 7])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e5, hw 5])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e5, hw 6])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e5, hw 7])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e6, hw 6])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e6, hw 7])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_27_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 12*p^2*(1-p)^6 + (56-(12))*p^3*(1-p)^5 + 67*p^4*(1-p)^4 + 45*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 12*p^2*(1-p)^6 + (56-(12))*p^3*(1-p)^5 + 67*p^4*(1-p)^4 + 45*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((9975:ℝ)/65536)*(12*p-3)^0*(4-12*p)^8 +
    ((64529:ℝ)/49152)*(12*p-3)^1*(4-12*p)^7 +
    ((30235:ℝ)/6144)*(12*p-3)^2*(4-12*p)^6 +
    ((144811:ℝ)/13824)*(12*p-3)^3*(4-12*p)^5 +
    ((71833:ℝ)/5184)*(12*p-3)^4*(4-12*p)^4 +
    ((181469:ℝ)/15552)*(12*p-3)^5*(4-12*p)^3 +
    ((35639:ℝ)/5832)*(12*p-3)^6*(4-12*p)^2 +
    ((15925:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((1550:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_28_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : p < w 2+w 5)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 13 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_zero w p 8 (by
    change p < w 0 + w 2 + w 5
    linarith only [e2, hw 0])
  have c9 := loss_le_zero w p 9 (by
    change p < w 0 + w 2 + w 6
    linarith only [e3, hw 0])
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c11 := loss_le_one w p 11
  have c12 := loss_le_zero w p 12 (by
    change p < w 0 + w 3 + w 5
    linarith only [e6, hw 0])
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_zero w p 23 (by
    change p < w 1 + w 2 + w 5
    linarith only [e2, hw 1])
  have c24 := loss_le_zero w p 24 (by
    change p < w 1 + w 2 + w 6
    linarith only [e3, hw 1])
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c26 := loss_le_one w p 26
  have c27 := loss_le_zero w p 27 (by
    change p < w 1 + w 3 + w 5
    linarith only [e6, hw 1])
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_one w p 36
  have c37 := loss_le_zero w p 37 (by
    change p < w 2 + w 3 + w 5
    linarith only [e2, hw 3])
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e3, hw 3])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e2, hw 4])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e3, hw 4])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e2, hw 6])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e2, hw 7])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e3, hw 7])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e6, hw 4])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e7, hw 4])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e8, hw 4])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e6, hw 6])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e6, hw 7])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_28_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 12*p^2*(1-p)^6 + (56-(13))*p^3*(1-p)^5 + 65*p^4*(1-p)^4 + 46*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 12*p^2*(1-p)^6 + (56-(13))*p^3*(1-p)^5 + 65*p^4*(1-p)^4 + 46*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((9597:ℝ)/65536)*(12*p-3)^0*(4-12*p)^8 +
    ((62099:ℝ)/49152)*(12*p-3)^1*(4-12*p)^7 +
    ((58205:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((278827:ℝ)/27648)*(12*p-3)^3*(4-12*p)^5 +
    ((92225:ℝ)/6912)*(12*p-3)^4*(4-12*p)^4 +
    ((29129:ℝ)/2592)*(12*p-3)^5*(4-12*p)^3 +
    ((2861:ℝ)/486)*(12*p-3)^6*(4-12*p)^2 +
    ((1705:ℝ)/972)*(12*p-3)^7*(4-12*p)^1 +
    ((166:ℝ)/729)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_29_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : p < w 2+w 5)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : p < w 3+w 4)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 10 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_one w p 7
  have c8 := loss_le_zero w p 8 (by
    change p < w 0 + w 2 + w 5
    linarith only [e2, hw 0])
  have c9 := loss_le_zero w p 9 (by
    change p < w 0 + w 2 + w 6
    linarith only [e3, hw 0])
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c11 := loss_le_zero w p 11 (by
    change p < w 0 + w 3 + w 4
    linarith only [e5, hw 0])
  have c12 := loss_le_zero w p 12 (by
    change p < w 0 + w 3 + w 5
    linarith only [e6, hw 0])
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_one w p 22
  have c23 := loss_le_zero w p 23 (by
    change p < w 1 + w 2 + w 5
    linarith only [e2, hw 1])
  have c24 := loss_le_zero w p 24 (by
    change p < w 1 + w 2 + w 6
    linarith only [e3, hw 1])
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c26 := loss_le_zero w p 26 (by
    change p < w 1 + w 3 + w 4
    linarith only [e5, hw 1])
  have c27 := loss_le_zero w p 27 (by
    change p < w 1 + w 3 + w 5
    linarith only [e6, hw 1])
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_zero w p 36 (by
    change p < w 2 + w 3 + w 4
    linarith only [e5, hw 2])
  have c37 := loss_le_zero w p 37 (by
    change p < w 2 + w 3 + w 5
    linarith only [e2, hw 3])
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e3, hw 3])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e2, hw 4])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e3, hw 4])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e4, hw 4])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e2, hw 6])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e2, hw 7])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e3, hw 7])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e5, hw 5])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e5, hw 6])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e5, hw 7])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e6, hw 6])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e6, hw 7])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_29_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 13*p^2*(1-p)^6 + (56-(10))*p^3*(1-p)^5 + 68*p^4*(1-p)^4 + 43*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 13*p^2*(1-p)^6 + (56-(10))*p^3*(1-p)^5 + 68*p^4*(1-p)^4 + 43*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((11217:ℝ)/65536)*(12*p-3)^0*(4-12*p)^8 +
    ((72143:ℝ)/49152)*(12*p-3)^1*(4-12*p)^7 +
    ((67241:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((80107:ℝ)/6912)*(12*p-3)^3*(4-12*p)^5 +
    ((105461:ℝ)/6912)*(12*p-3)^4*(4-12*p)^4 +
    ((66305:ℝ)/5184)*(12*p-3)^5*(4-12*p)^3 +
    ((38897:ℝ)/5832)*(12*p-3)^6*(4-12*p)^2 +
    ((17309:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((1678:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_30_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : p < w 2+w 4)
    (e2 : p < w 2+w 5)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : p < w 3+w 4)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 8 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_one w p 6
  have c7 := loss_le_zero w p 7 (by
    change p < w 0 + w 2 + w 4
    linarith only [e1, hw 0])
  have c8 := loss_le_zero w p 8 (by
    change p < w 0 + w 2 + w 5
    linarith only [e2, hw 0])
  have c9 := loss_le_zero w p 9 (by
    change p < w 0 + w 2 + w 6
    linarith only [e3, hw 0])
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c11 := loss_le_zero w p 11 (by
    change p < w 0 + w 3 + w 4
    linarith only [e5, hw 0])
  have c12 := loss_le_zero w p 12 (by
    change p < w 0 + w 3 + w 5
    linarith only [e6, hw 0])
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_one w p 21
  have c22 := loss_le_zero w p 22 (by
    change p < w 1 + w 2 + w 4
    linarith only [e1, hw 1])
  have c23 := loss_le_zero w p 23 (by
    change p < w 1 + w 2 + w 5
    linarith only [e2, hw 1])
  have c24 := loss_le_zero w p 24 (by
    change p < w 1 + w 2 + w 6
    linarith only [e3, hw 1])
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c26 := loss_le_zero w p 26 (by
    change p < w 1 + w 3 + w 4
    linarith only [e5, hw 1])
  have c27 := loss_le_zero w p 27 (by
    change p < w 1 + w 3 + w 5
    linarith only [e6, hw 1])
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_zero w p 36 (by
    change p < w 2 + w 3 + w 4
    linarith only [e1, hw 3])
  have c37 := loss_le_zero w p 37 (by
    change p < w 2 + w 3 + w 5
    linarith only [e2, hw 3])
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e3, hw 3])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e4, hw 3])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e1, hw 5])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e1, hw 6])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e1, hw 7])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e2, hw 6])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e2, hw 7])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e3, hw 7])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e5, hw 5])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e5, hw 6])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e5, hw 7])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e6, hw 6])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e6, hw 7])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_30_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 14*p^2*(1-p)^6 + (56-(8))*p^3*(1-p)^5 + 69*p^4*(1-p)^4 + 40*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 14*p^2*(1-p)^6 + (56-(8))*p^3*(1-p)^5 + 69*p^4*(1-p)^4 + 40*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((777:ℝ)/4096)*(12*p-3)^0*(4-12*p)^8 +
    ((4973:ℝ)/3072)*(12*p-3)^1*(4-12*p)^7 +
    ((18455:ℝ)/3072)*(12*p-3)^2*(4-12*p)^6 +
    ((87559:ℝ)/6912)*(12*p-3)^3*(4-12*p)^5 +
    ((344359:ℝ)/20736)*(12*p-3)^4*(4-12*p)^4 +
    ((26953:ℝ)/1944)*(12*p-3)^5*(4-12*p)^3 +
    ((20999:ℝ)/2916)*(12*p-3)^6*(4-12*p)^2 +
    ((18617:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((1798:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma loss_bound_31_hi (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : p < w 2+w 3)
    (e1 : p < w 2+w 4)
    (e2 : p < w 2+w 5)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : p < w 3+w 4)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    lossTotal (loss w p) ≤ 6 := by
  have total : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have c0 := loss_le_one w p 0
  have c1 := loss_le_one w p 1
  have c2 := loss_le_one w p 2
  have c3 := loss_le_one w p 3
  have c4 := loss_le_one w p 4
  have c5 := loss_le_one w p 5
  have c6 := loss_le_zero w p 6 (by
    change p < w 0 + w 2 + w 3
    linarith only [e0, hw 0])
  have c7 := loss_le_zero w p 7 (by
    change p < w 0 + w 2 + w 4
    linarith only [e1, hw 0])
  have c8 := loss_le_zero w p 8 (by
    change p < w 0 + w 2 + w 5
    linarith only [e2, hw 0])
  have c9 := loss_le_zero w p 9 (by
    change p < w 0 + w 2 + w 6
    linarith only [e3, hw 0])
  have c10 := loss_le_zero w p 10 (by
    change p < w 0 + w 2 + w 7
    linarith only [e4, hw 0])
  have c11 := loss_le_zero w p 11 (by
    change p < w 0 + w 3 + w 4
    linarith only [e5, hw 0])
  have c12 := loss_le_zero w p 12 (by
    change p < w 0 + w 3 + w 5
    linarith only [e6, hw 0])
  have c13 := loss_le_zero w p 13 (by
    change p < w 0 + w 3 + w 6
    linarith only [e7, hw 0])
  have c14 := loss_le_zero w p 14 (by
    change p < w 0 + w 3 + w 7
    linarith only [e8, hw 0])
  have c15 := loss_le_zero w p 15 (by
    change p < w 0 + w 4 + w 5
    linarith only [e9, hw 0])
  have c16 := loss_le_zero w p 16 (by
    change p < w 0 + w 4 + w 6
    linarith only [e10, hw 0])
  have c17 := loss_le_zero w p 17 (by
    change p < w 0 + w 4 + w 7
    linarith only [e11, hw 0])
  have c18 := loss_le_zero w p 18 (by
    change p < w 0 + w 5 + w 6
    linarith only [e12, hw 0])
  have c19 := loss_le_zero w p 19 (by
    change p < w 0 + w 5 + w 7
    linarith only [e13, hw 0])
  have c20 := loss_le_zero w p 20 (by
    change p < w 0 + w 6 + w 7
    linarith only [e14, hw 0])
  have c21 := loss_le_zero w p 21 (by
    change p < w 1 + w 2 + w 3
    linarith only [e0, hw 1])
  have c22 := loss_le_zero w p 22 (by
    change p < w 1 + w 2 + w 4
    linarith only [e1, hw 1])
  have c23 := loss_le_zero w p 23 (by
    change p < w 1 + w 2 + w 5
    linarith only [e2, hw 1])
  have c24 := loss_le_zero w p 24 (by
    change p < w 1 + w 2 + w 6
    linarith only [e3, hw 1])
  have c25 := loss_le_zero w p 25 (by
    change p < w 1 + w 2 + w 7
    linarith only [e4, hw 1])
  have c26 := loss_le_zero w p 26 (by
    change p < w 1 + w 3 + w 4
    linarith only [e5, hw 1])
  have c27 := loss_le_zero w p 27 (by
    change p < w 1 + w 3 + w 5
    linarith only [e6, hw 1])
  have c28 := loss_le_zero w p 28 (by
    change p < w 1 + w 3 + w 6
    linarith only [e7, hw 1])
  have c29 := loss_le_zero w p 29 (by
    change p < w 1 + w 3 + w 7
    linarith only [e8, hw 1])
  have c30 := loss_le_zero w p 30 (by
    change p < w 1 + w 4 + w 5
    linarith only [e9, hw 1])
  have c31 := loss_le_zero w p 31 (by
    change p < w 1 + w 4 + w 6
    linarith only [e10, hw 1])
  have c32 := loss_le_zero w p 32 (by
    change p < w 1 + w 4 + w 7
    linarith only [e11, hw 1])
  have c33 := loss_le_zero w p 33 (by
    change p < w 1 + w 5 + w 6
    linarith only [e12, hw 1])
  have c34 := loss_le_zero w p 34 (by
    change p < w 1 + w 5 + w 7
    linarith only [e13, hw 1])
  have c35 := loss_le_zero w p 35 (by
    change p < w 1 + w 6 + w 7
    linarith only [e14, hw 1])
  have c36 := loss_le_zero w p 36 (by
    change p < w 2 + w 3 + w 4
    linarith only [e0, hw 4])
  have c37 := loss_le_zero w p 37 (by
    change p < w 2 + w 3 + w 5
    linarith only [e0, hw 5])
  have c38 := loss_le_zero w p 38 (by
    change p < w 2 + w 3 + w 6
    linarith only [e0, hw 6])
  have c39 := loss_le_zero w p 39 (by
    change p < w 2 + w 3 + w 7
    linarith only [e0, hw 7])
  have c40 := loss_le_zero w p 40 (by
    change p < w 2 + w 4 + w 5
    linarith only [e1, hw 5])
  have c41 := loss_le_zero w p 41 (by
    change p < w 2 + w 4 + w 6
    linarith only [e1, hw 6])
  have c42 := loss_le_zero w p 42 (by
    change p < w 2 + w 4 + w 7
    linarith only [e1, hw 7])
  have c43 := loss_le_zero w p 43 (by
    change p < w 2 + w 5 + w 6
    linarith only [e2, hw 6])
  have c44 := loss_le_zero w p 44 (by
    change p < w 2 + w 5 + w 7
    linarith only [e2, hw 7])
  have c45 := loss_le_zero w p 45 (by
    change p < w 2 + w 6 + w 7
    linarith only [e3, hw 7])
  have c46 := loss_le_zero w p 46 (by
    change p < w 3 + w 4 + w 5
    linarith only [e5, hw 5])
  have c47 := loss_le_zero w p 47 (by
    change p < w 3 + w 4 + w 6
    linarith only [e5, hw 6])
  have c48 := loss_le_zero w p 48 (by
    change p < w 3 + w 4 + w 7
    linarith only [e5, hw 7])
  have c49 := loss_le_zero w p 49 (by
    change p < w 3 + w 5 + w 6
    linarith only [e6, hw 6])
  have c50 := loss_le_zero w p 50 (by
    change p < w 3 + w 5 + w 7
    linarith only [e6, hw 7])
  have c51 := loss_le_zero w p 51 (by
    change p < w 3 + w 6 + w 7
    linarith only [e7, hw 7])
  have c52 := loss_le_zero w p 52 (by
    change p < w 4 + w 5 + w 6
    linarith only [e9, hw 6])
  have c53 := loss_le_zero w p 53 (by
    change p < w 4 + w 5 + w 7
    linarith only [e9, hw 7])
  have c54 := loss_le_zero w p 54 (by
    change p < w 4 + w 6 + w 7
    linarith only [e10, hw 7])
  have c55 := loss_le_zero w p 55 (by
    change p < w 5 + w 6 + w 7
    linarith only [e12, hw 7])
  dsimp only [lossTotal]
  linear_combination c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55

private lemma polynomial_31_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
    p ≤ 15*p^2*(1-p)^6 + (56-(6))*p^3*(1-p)^5 + 70*p^4*(1-p)^4 + 36*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 := by
  have hl : 0 ≤ (12*p-3) := by linarith
  have hr : 0 ≤ (4-12*p) := by linarith
  have certificate : 15*p^2*(1-p)^6 + (56-(6))*p^3*(1-p)^5 + 70*p^4*(1-p)^4 + 36*p^5*(1-p)^3 + 28*p^6*(1-p)^2 + 8*p^7*(1-p) + p^8 - p =
    ((3405:ℝ)/16384)*(12*p-3)^0*(4-12*p)^8 +
    ((21701:ℝ)/12288)*(12*p-3)^1*(4-12*p)^7 +
    ((80207:ℝ)/12288)*(12*p-3)^2*(4-12*p)^6 +
    ((189523:ℝ)/13824)*(12*p-3)^3*(4-12*p)^5 +
    ((92815:ℝ)/5184)*(12*p-3)^4*(4-12*p)^4 +
    ((57899:ℝ)/3888)*(12*p-3)^5*(4-12*p)^3 +
    ((22471:ℝ)/2916)*(12*p-3)^6*(4-12*p)^2 +
    ((19849:ℝ)/8748)*(12*p-3)^7*(4-12*p)^1 +
    ((1910:ℝ)/6561)*(12*p-3)^8*(4-12*p)^0 := by ring
  apply sub_nonneg.mp
  rw [certificate]
  positivity

private lemma counts_0 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
    edgeCount g = 0 ∧ quadLoss g = 0 ∧ triangleCount g = 0 := by
  change (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0
  norm_num

private lemma counts_1 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,true]
    edgeCount g = 1 ∧ quadLoss g = 0 ∧ triangleCount g = 0 := by
  change (0+0+0+0+0+0+0+0+0+0+0+0+0+0+1:ℝ) = 1 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0
  norm_num

private lemma counts_2 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,false,false,true,true]
    edgeCount g = 2 ∧ quadLoss g = 0 ∧ triangleCount g = 0 := by
  change (0+0+0+0+0+0+0+0+0+0+0+0+0+1+1:ℝ) = 2 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0
  norm_num

private lemma counts_3 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,false,true,true,true]
    edgeCount g = 3 ∧ quadLoss g = 5 ∧ triangleCount g = 1 := by
  change (0+0+0+0+0+0+0+0+0+0+0+0+1+1+1:ℝ) = 3 ∧
    (1+1+0+0+0+1+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 5 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1:ℝ) = 1
  norm_num

private lemma counts_4 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,true,false,true,true]
    edgeCount g = 3 ∧ quadLoss g = 1 ∧ triangleCount g = 0 := by
  change (0+0+0+0+0+0+0+0+0+0+0+1+0+1+1:ℝ) = 3 ∧
    (1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 1 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0
  norm_num

private lemma counts_5 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,true,true,true,true]
    edgeCount g = 4 ∧ quadLoss g = 5 ∧ triangleCount g = 1 := by
  change (0+0+0+0+0+0+0+0+0+0+0+1+1+1+1:ℝ) = 4 ∧
    (1+1+0+0+0+1+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 5 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1:ℝ) = 1
  norm_num

private lemma counts_6 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,false,false,true,true,true,true,true]
    edgeCount g = 5 ∧ quadLoss g = 9 ∧ triangleCount g = 2 := by
  change (0+0+0+0+0+0+0+0+0+0+1+1+1+1+1:ℝ) = 5 ∧
    (1+1+1+0+0+1+1+0+0+0+0+0+0+0+0+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 9 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1:ℝ) = 2
  norm_num

private lemma counts_7 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,false,true,true,true,true,true,true]
    edgeCount g = 6 ∧ quadLoss g = 17 ∧ triangleCount g = 4 := by
  change (0+0+0+0+0+0+0+0+0+1+1+1+1+1+1:ℝ) = 6 ∧
    (1+1+1+1+1+1+1+1+1+0+0+0+0+0+0+1+1+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 17 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+1+1:ℝ) = 4
  norm_num

private lemma counts_8 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,true,false,false,true,false,true,true]
    edgeCount g = 4 ∧ quadLoss g = 4 ∧ triangleCount g = 0 := by
  change (0+0+0+0+0+0+0+0+1+0+0+1+0+1+1:ℝ) = 4 ∧
    (1+1+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 4 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0
  norm_num

private lemma counts_9 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,true,false,false,true,true,true,true]
    edgeCount g = 5 ∧ quadLoss g = 7 ∧ triangleCount g = 1 := by
  change (0+0+0+0+0+0+0+0+1+0+0+1+1+1+1:ℝ) = 5 ∧
    (1+1+1+1+0+1+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 7 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1:ℝ) = 1
  norm_num

private lemma counts_10 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,true,false,true,true,true,true,true]
    edgeCount g = 6 ∧ quadLoss g = 10 ∧ triangleCount g = 2 := by
  change (0+0+0+0+0+0+0+0+1+0+1+1+1+1+1:ℝ) = 6 ∧
    (1+1+1+1+0+1+1+0+0+0+0+0+0+0+0+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 10 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1:ℝ) = 2
  norm_num

private lemma counts_11 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,true,true,true,true,true,true,true]
    edgeCount g = 7 ∧ quadLoss g = 14 ∧ triangleCount g = 4 := by
  change (0+0+0+0+0+0+0+0+1+1+1+1+1+1+1:ℝ) = 7 ∧
    (1+1+1+1+1+1+1+1+0+0+0+0+0+0+0+1+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 14 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+1+1:ℝ) = 4
  norm_num

private lemma counts_12 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,true,true,false,true,true,true,true,true]
    edgeCount g = 7 ∧ quadLoss g = 14 ∧ triangleCount g = 3 := by
  change (0+0+0+0+0+0+0+1+1+0+1+1+1+1+1:ℝ) = 7 ∧
    (1+1+1+1+1+1+1+0+0+1+0+0+0+0+0+1+1+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 14 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+0+0+1+1:ℝ) = 3
  norm_num

private lemma counts_13 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,false,true,true,true,true,true,true,true,true]
    edgeCount g = 8 ∧ quadLoss g = 11 ∧ triangleCount g = 5 := by
  change (0+0+0+0+0+0+0+1+1+1+1+1+1+1+1:ℝ) = 8 ∧
    (1+1+1+1+1+1+1+0+0+0+0+0+0+0+0+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 11 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+1+1+1:ℝ) = 5
  norm_num

private lemma counts_14 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,false,true,true,true,true,true,true,true,true,true]
    edgeCount g = 9 ∧ quadLoss g = 8 ∧ triangleCount g = 7 := by
  change (0+0+0+0+0+0+1+1+1+1+1+1+1+1+1:ℝ) = 9 ∧
    (1+1+1+1+1+1+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 8 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+1+1+1+1+1:ℝ) = 7
  norm_num

private lemma counts_15 :
    let g : Fin 15 → Bool := ![false,false,false,false,false,true,true,true,true,true,true,true,true,true,true]
    edgeCount g = 10 ∧ quadLoss g = 5 ∧ triangleCount g = 10 := by
  change (0+0+0+0+0+1+1+1+1+1+1+1+1+1+1:ℝ) = 10 ∧
    (1+1+1+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 5 ∧
    (0+0+0+0+0+0+0+0+0+0+1+1+1+1+1+1+1+1+1+1:ℝ) = 10
  norm_num

private lemma counts_16 :
    let g : Fin 15 → Bool := ![false,false,false,false,true,false,false,false,true,false,false,true,false,true,true]
    edgeCount g = 5 ∧ quadLoss g = 10 ∧ triangleCount g = 0 := by
  change (0+0+0+0+1+0+0+0+1+0+0+1+0+1+1:ℝ) = 5 ∧
    (1+1+1+1+0+1+1+1+0+1+1+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 10 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0
  norm_num

private lemma counts_17 :
    let g : Fin 15 → Bool := ![false,false,false,false,true,false,false,false,true,false,false,true,true,true,true]
    edgeCount g = 6 ∧ quadLoss g = 11 ∧ triangleCount g = 1 := by
  change (0+0+0+0+1+0+0+0+1+0+0+1+1+1+1:ℝ) = 6 ∧
    (1+1+1+1+0+1+1+1+0+1+1+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 11 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1:ℝ) = 1
  norm_num

private lemma counts_18 :
    let g : Fin 15 → Bool := ![false,false,false,false,true,false,false,false,true,false,true,true,true,true,true]
    edgeCount g = 7 ∧ quadLoss g = 12 ∧ triangleCount g = 2 := by
  change (0+0+0+0+1+0+0+0+1+0+1+1+1+1+1:ℝ) = 7 ∧
    (1+1+1+1+0+1+1+1+0+1+0+0+0+0+0+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 12 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1:ℝ) = 2
  norm_num

private lemma counts_19 :
    let g : Fin 15 → Bool := ![false,false,false,false,true,false,false,false,true,true,true,true,true,true,true]
    edgeCount g = 8 ∧ quadLoss g = 13 ∧ triangleCount g = 4 := by
  change (0+0+0+0+1+0+0+0+1+1+1+1+1+1+1:ℝ) = 8 ∧
    (1+1+1+1+0+1+1+1+0+0+0+0+0+0+0+1+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 13 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+1+1:ℝ) = 4
  norm_num

private lemma counts_20 :
    let g : Fin 15 → Bool := ![false,false,false,false,true,false,false,true,true,false,true,true,true,true,true]
    edgeCount g = 8 ∧ quadLoss g = 13 ∧ triangleCount g = 3 := by
  change (0+0+0+0+1+0+0+1+1+0+1+1+1+1+1:ℝ) = 8 ∧
    (1+1+1+1+0+1+1+0+0+1+0+0+0+0+0+1+1+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 13 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+0+0+1+1:ℝ) = 3
  norm_num

private lemma counts_21 :
    let g : Fin 15 → Bool := ![false,false,false,false,true,false,false,true,true,true,true,true,true,true,true]
    edgeCount g = 9 ∧ quadLoss g = 10 ∧ triangleCount g = 5 := by
  change (0+0+0+0+1+0+0+1+1+1+1+1+1+1+1:ℝ) = 9 ∧
    (1+1+1+1+0+1+1+0+0+0+0+0+0+0+0+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 10 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+1+1+1:ℝ) = 5
  norm_num

private lemma counts_22 :
    let g : Fin 15 → Bool := ![false,false,false,false,true,false,true,true,true,true,true,true,true,true,true]
    edgeCount g = 10 ∧ quadLoss g = 7 ∧ triangleCount g = 7 := by
  change (0+0+0+0+1+0+1+1+1+1+1+1+1+1+1:ℝ) = 10 ∧
    (1+1+1+1+0+1+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 7 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+1+1+1+1+1:ℝ) = 7
  norm_num

private lemma counts_23 :
    let g : Fin 15 → Bool := ![false,false,false,false,true,true,true,true,true,true,true,true,true,true,true]
    edgeCount g = 11 ∧ quadLoss g = 4 ∧ triangleCount g = 10 := by
  change (0+0+0+0+1+1+1+1+1+1+1+1+1+1+1:ℝ) = 11 ∧
    (1+1+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 4 ∧
    (0+0+0+0+0+0+0+0+0+0+1+1+1+1+1+1+1+1+1+1:ℝ) = 10
  norm_num

private lemma counts_24 :
    let g : Fin 15 → Bool := ![false,false,false,true,true,false,false,true,true,false,true,true,true,true,true]
    edgeCount g = 9 ∧ quadLoss g = 14 ∧ triangleCount g = 4 := by
  change (0+0+0+1+1+0+0+1+1+0+1+1+1+1+1:ℝ) = 9 ∧
    (1+1+1+0+0+1+1+0+0+1+0+0+0+0+0+1+1+0+0+1+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+1+1+0+0+1+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 14 ∧
    (0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+1+0+0+1+1:ℝ) = 4
  norm_num

private lemma counts_25 :
    let g : Fin 15 → Bool := ![false,false,false,true,true,false,false,true,true,true,true,true,true,true,true]
    edgeCount g = 10 ∧ quadLoss g = 9 ∧ triangleCount g = 6 := by
  change (0+0+0+1+1+0+0+1+1+1+1+1+1+1+1:ℝ) = 10 ∧
    (1+1+1+0+0+1+1+0+0+0+0+0+0+0+0+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 9 ∧
    (0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+1+1+1+1+1:ℝ) = 6
  norm_num

private lemma counts_26 :
    let g : Fin 15 → Bool := ![false,false,false,true,true,false,true,true,true,true,true,true,true,true,true]
    edgeCount g = 11 ∧ quadLoss g = 6 ∧ triangleCount g = 8 := by
  change (0+0+0+1+1+0+1+1+1+1+1+1+1+1+1:ℝ) = 11 ∧
    (1+1+1+0+0+1+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 6 ∧
    (0+0+0+0+0+0+0+0+0+1+0+0+0+1+1+1+1+1+1+1:ℝ) = 8
  norm_num

private lemma counts_27 :
    let g : Fin 15 → Bool := ![false,false,false,true,true,true,true,true,true,true,true,true,true,true,true]
    edgeCount g = 12 ∧ quadLoss g = 3 ∧ triangleCount g = 11 := by
  change (0+0+0+1+1+1+1+1+1+1+1+1+1+1+1:ℝ) = 12 ∧
    (1+1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 3 ∧
    (0+0+0+0+0+0+0+0+0+1+1+1+1+1+1+1+1+1+1+1:ℝ) = 11
  norm_num

private lemma counts_28 :
    let g : Fin 15 → Bool := ![false,false,true,true,true,false,true,true,true,true,true,true,true,true,true]
    edgeCount g = 12 ∧ quadLoss g = 5 ∧ triangleCount g = 10 := by
  change (0+0+1+1+1+0+1+1+1+1+1+1+1+1+1:ℝ) = 12 ∧
    (1+1+0+0+0+1+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 5 ∧
    (0+0+0+0+0+0+0+1+1+1+0+0+0+1+1+1+1+1+1+1:ℝ) = 10
  norm_num

private lemma counts_29 :
    let g : Fin 15 → Bool := ![false,false,true,true,true,true,true,true,true,true,true,true,true,true,true]
    edgeCount g = 13 ∧ quadLoss g = 2 ∧ triangleCount g = 13 := by
  change (0+0+1+1+1+1+1+1+1+1+1+1+1+1+1:ℝ) = 13 ∧
    (1+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 2 ∧
    (0+0+0+0+0+0+0+1+1+1+1+1+1+1+1+1+1+1+1+1:ℝ) = 13
  norm_num

private lemma counts_30 :
    let g : Fin 15 → Bool := ![false,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
    edgeCount g = 14 ∧ quadLoss g = 1 ∧ triangleCount g = 16 := by
  change (0+1+1+1+1+1+1+1+1+1+1+1+1+1+1:ℝ) = 14 ∧
    (1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 1 ∧
    (0+0+0+0+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1:ℝ) = 16
  norm_num

private lemma counts_31 :
    let g : Fin 15 → Bool := ![true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
    edgeCount g = 15 ∧ quadLoss g = 0 ∧ triangleCount g = 20 := by
  change (1+1+1+1+1+1+1+1+1+1+1+1+1+1+1:ℝ) = 15 ∧
    (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0 ∧
    (1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1:ℝ) = 20
  norm_num

private lemma case_0 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : w 4+w 7 ≤ p)
    (e12 : w 5+w 6 ≤ p)
    (e13 : w 5+w 7 ≤ p)
    (e14 : w 6+w 7 ≤ p) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, not_lt.mpr e14]
  by_cases hlow : p < 2/7
  · have hloss := loss_bound_0_lo w p hw hs hi isolated hlow e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    have lower := tail_lower w p (0) hw hs (by linarith) hi light isolated hloss
    apply le_trans ?_ lower
    convert polynomial_0_lo p lo hlow.le using 1 <;> norm_num [hg, counts_0.1, counts_0.2.1, counts_0.2.2] <;> rfl
  · have hloss := loss_bound_0_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    have lower := tail_lower w p (28) hw hs (by linarith) hi light isolated hloss
    apply le_trans ?_ lower
    convert polynomial_0_hi p (le_of_not_gt hlow) hi.le using 1 <;> norm_num [hg, counts_0.1, counts_0.2.1, counts_0.2.2] <;> rfl

private lemma case_1 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : w 4+w 7 ≤ p)
    (e12 : w 5+w 6 ≤ p)
    (e13 : w 5+w 7 ≤ p)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, e14]
  by_cases hlow : p < 2/7
  · have hloss := loss_bound_1_lo w p hw hs hi isolated hlow e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    have lower := tail_lower w p (20) hw hs (by linarith) hi light isolated hloss
    apply le_trans ?_ lower
    convert polynomial_1_lo p lo hlow.le using 1 <;> norm_num [hg, counts_1.1, counts_1.2.1, counts_1.2.2] <;> rfl
  · have hloss := loss_bound_1_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    have lower := tail_lower w p (25) hw hs (by linarith) hi light isolated hloss
    apply le_trans ?_ lower
    convert polynomial_1_hi p (le_of_not_gt hlow) hi.le using 1 <;> norm_num [hg, counts_1.1, counts_1.2.1, counts_1.2.2] <;> rfl

private lemma case_2 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : w 4+w 7 ≤ p)
    (e12 : w 5+w 6 ≤ p)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,false,false,false,false,false,false,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, e13, e14]
  have hloss := loss_bound_2_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p ((45:ℝ)/2) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_2_hi p lo hi.le using 1 <;> norm_num [hg, counts_2.1, counts_2.2.1, counts_2.2.2] <;> rfl

private lemma case_3 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : w 4+w 7 ≤ p)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,false,false,false,false,false,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, e12, e13, e14]
  have hloss := loss_bound_3_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (25) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_3_hi p lo hi.le using 1 <;> norm_num [hg, counts_3.1, counts_3.2.1, counts_3.2.2] <;> rfl

private lemma case_4 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : p < w 4+w 7)
    (e12 : w 5+w 6 ≤ p)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,false,false,false,false,true,false,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, e11, not_lt.mpr e12, e13, e14]
  have hloss := loss_bound_4_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (22) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_4_hi p lo hi.le using 1 <;> norm_num [hg, counts_4.1, counts_4.2.1, counts_4.2.2] <;> rfl

private lemma case_5 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,false,false,false,false,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, e11, e12, e13, e14]
  have hloss := loss_bound_5_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (23) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_5_hi p lo hi.le using 1 <;> norm_num [hg, counts_5.1, counts_5.2.1, counts_5.2.2] <;> rfl

private lemma case_6 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : w 4+w 5 ≤ p)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,false,false,false,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_6_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (24) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_6_hi p lo hi.le using 1 <;> norm_num [hg, counts_6.1, counts_6.2.1, counts_6.2.2] <;> rfl

private lemma case_7 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : w 3+w 7 ≤ p)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_7_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (28) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_7_hi p lo hi.le using 1 <;> norm_num [hg, counts_7.1, counts_7.2.1, counts_7.2.2] <;> rfl

private lemma case_8 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : p < w 4+w 7)
    (e12 : w 5+w 6 ≤ p)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,false,true,false,false,true,false,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, e8, not_lt.mpr e9, not_lt.mpr e10, e11, not_lt.mpr e12, e13, e14]
  have hloss := loss_bound_8_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p ((47:ℝ)/2) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_8_hi p lo hi.le using 1 <;> norm_num [hg, counts_8.1, counts_8.2.1, counts_8.2.2] <;> rfl

private lemma case_9 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,false,true,false,false,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, e8, not_lt.mpr e9, not_lt.mpr e10, e11, e12, e13, e14]
  have hloss := loss_bound_9_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p ((47:ℝ)/2) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_9_hi p lo hi.le using 1 <;> norm_num [hg, counts_9.1, counts_9.2.1, counts_9.2.2] <;> rfl

private lemma case_10 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,false,true,false,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, e8, not_lt.mpr e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_10_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p ((47:ℝ)/2) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_10_hi p lo hi.le using 1 <;> norm_num [hg, counts_10.1, counts_10.2.1, counts_10.2.2] <;> rfl

private lemma case_11 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_11_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (25) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_11_hi p lo hi.le using 1 <;> norm_num [hg, counts_11.1, counts_11.2.1, counts_11.2.2] <;> rfl

private lemma case_12 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,true,true,false,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, e7, e8, not_lt.mpr e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_12_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (25) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_12_hi p lo hi.le using 1 <;> norm_num [hg, counts_12.1, counts_12.2.1, counts_12.2.2] <;> rfl

private lemma case_13 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_13_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (22) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_13_hi p lo hi.le using 1 <;> norm_num [hg, counts_13.1, counts_13.2.1, counts_13.2.2] <;> rfl

private lemma case_14 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : w 3+w 4 ≤ p)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_14_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (19) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_14_hi p lo hi.le using 1 <;> norm_num [hg, counts_14.1, counts_14.2.1, counts_14.2.2] <;> rfl

private lemma case_15 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : w 2+w 7 ≤ p)
    (e5 : p < w 3+w 4)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_15_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (16) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_15_hi p lo hi.le using 1 <;> norm_num [hg, counts_15.1, counts_15.2.1, counts_15.2.2] <;> rfl

private lemma case_16 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : p < w 4+w 7)
    (e12 : w 5+w 6 ≤ p)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,true,false,false,false,true,false,false,true,false,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, e8, not_lt.mpr e9, not_lt.mpr e10, e11, not_lt.mpr e12, e13, e14]
  have hloss := loss_bound_16_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (26) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_16_hi p lo hi.le using 1 <;> norm_num [hg, counts_16.1, counts_16.2.1, counts_16.2.2] <;> rfl

private lemma case_17 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : w 4+w 6 ≤ p)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,true,false,false,false,true,false,false,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, e8, not_lt.mpr e9, not_lt.mpr e10, e11, e12, e13, e14]
  have hloss := loss_bound_17_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (25) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_17_hi p lo hi.le using 1 <;> norm_num [hg, counts_17.1, counts_17.2.1, counts_17.2.2] <;> rfl

private lemma case_18 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,true,false,false,false,true,false,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, e8, not_lt.mpr e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_18_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (24) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_18_hi p lo hi.le using 1 <;> norm_num [hg, counts_18.1, counts_18.2.1, counts_18.2.2] <;> rfl

private lemma case_19 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : w 3+w 6 ≤ p)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,true,false,false,false,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_19_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (23) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_19_hi p lo hi.le using 1 <;> norm_num [hg, counts_19.1, counts_19.2.1, counts_19.2.2] <;> rfl

private lemma case_20 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,true,false,false,true,true,false,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, e4, not_lt.mpr e5, not_lt.mpr e6, e7, e8, not_lt.mpr e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_20_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (23) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_20_hi p lo hi.le using 1 <;> norm_num [hg, counts_20.1, counts_20.2.1, counts_20.2.2] <;> rfl

private lemma case_21 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,true,false,false,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, e4, not_lt.mpr e5, not_lt.mpr e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_21_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (20) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_21_hi p lo hi.le using 1 <;> norm_num [hg, counts_21.1, counts_21.2.1, counts_21.2.2] <;> rfl

private lemma case_22 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,true,false,true,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, e4, not_lt.mpr e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_22_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (17) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_22_hi p lo hi.le using 1 <;> norm_num [hg, counts_22.1, counts_22.2.1, counts_22.2.2] <;> rfl

private lemma case_23 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : w 2+w 6 ≤ p)
    (e4 : p < w 2+w 7)
    (e5 : p < w 3+w 4)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_23_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (14) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_23_hi p lo hi.le using 1 <;> norm_num [hg, counts_23.1, counts_23.2.1, counts_23.2.2] <;> rfl

private lemma case_24 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : w 4+w 5 ≤ p)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,true,true,false,false,true,true,false,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, e3, e4, not_lt.mpr e5, not_lt.mpr e6, e7, e8, not_lt.mpr e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_24_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (22) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_24_hi p lo hi.le using 1 <;> norm_num [hg, counts_24.1, counts_24.2.1, counts_24.2.2] <;> rfl

private lemma case_25 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : w 3+w 5 ≤ p)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,true,true,false,false,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, e3, e4, not_lt.mpr e5, not_lt.mpr e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_25_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (18) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_25_hi p lo hi.le using 1 <;> norm_num [hg, counts_25.1, counts_25.2.1, counts_25.2.2] <;> rfl

private lemma case_26 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,true,true,false,true,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, e3, e4, not_lt.mpr e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_26_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (15) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_26_hi p lo hi.le using 1 <;> norm_num [hg, counts_26.1, counts_26.2.1, counts_26.2.2] <;> rfl

private lemma case_27 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : w 2+w 5 ≤ p)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : p < w 3+w 4)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,false,true,true,true,true,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_27_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (12) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_27_hi p lo hi.le using 1 <;> norm_num [hg, counts_27.1, counts_27.2.1, counts_27.2.2] <;> rfl

private lemma case_28 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : p < w 2+w 5)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : w 3+w 4 ≤ p)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,true,true,true,false,true,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, e2, e3, e4, not_lt.mpr e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_28_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (13) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_28_hi p lo hi.le using 1 <;> norm_num [hg, counts_28.1, counts_28.2.1, counts_28.2.2] <;> rfl

private lemma case_29 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : w 2+w 4 ≤ p)
    (e2 : p < w 2+w 5)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : p < w 3+w 4)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,false,true,true,true,true,true,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, not_lt.mpr e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_29_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (10) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_29_hi p lo hi.le using 1 <;> norm_num [hg, counts_29.1, counts_29.2.1, counts_29.2.2] <;> rfl

private lemma case_30 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : w 2+w 3 ≤ p)
    (e1 : p < w 2+w 4)
    (e2 : p < w 2+w 5)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : p < w 3+w 4)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, not_lt.mpr e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_30_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (8) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_30_hi p lo hi.le using 1 <;> norm_num [hg, counts_30.1, counts_30.2.1, counts_30.2.2] <;> rfl

private lemma case_31 (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (e0 : p < w 2+w 3)
    (e1 : p < w 2+w 4)
    (e2 : p < w 2+w 5)
    (e3 : p < w 2+w 6)
    (e4 : p < w 2+w 7)
    (e5 : p < w 3+w 4)
    (e6 : p < w 3+w 5)
    (e7 : p < w 3+w 6)
    (e8 : p < w 3+w 7)
    (e9 : p < w 4+w 5)
    (e10 : p < w 4+w 6)
    (e11 : p < w 4+w 7)
    (e12 : p < w 5+w 6)
    (e13 : p < w 5+w 7)
    (e14 : p < w 6+w 7) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  have hg : pairGraph w p = ![true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] := by
    simp [pairGraph, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have hloss := loss_bound_31_hi w p hw hs hi isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have lower := tail_lower w p (6) hw hs (by linarith) hi light isolated hloss
  apply le_trans ?_ lower
  convert polynomial_31_hi p lo hi.le using 1 <;> norm_num [hg, counts_31.1, counts_31.2.1, counts_31.2.2] <;> rfl

set_option maxHeartbeats 6000000 in
private lemma ordered_tail (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (isolated : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
    (mono : Monotone w) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  by_cases h0 : p < w 2+w 7
  · have e4 : p < w 2+w 7 := by
      linarith only [h0, mono (show (2:Fin 8) ≤ 2 by decide)]
    have e8 : p < w 3+w 7 := by
      linarith only [h0, mono (show (2:Fin 8) ≤ 3 by decide)]
    have e11 : p < w 4+w 7 := by
      linarith only [h0, mono (show (2:Fin 8) ≤ 4 by decide)]
    have e13 : p < w 5+w 7 := by
      linarith only [h0, mono (show (2:Fin 8) ≤ 5 by decide)]
    have e14 : p < w 6+w 7 := by
      linarith only [h0, mono (show (2:Fin 8) ≤ 6 by decide)]
    by_cases h1 : p < w 2+w 6
    · have e3 : p < w 2+w 6 := by
        linarith only [h1, mono (show (2:Fin 8) ≤ 2 by decide)]
      have e7 : p < w 3+w 6 := by
        linarith only [h1, mono (show (2:Fin 8) ≤ 3 by decide)]
      have e10 : p < w 4+w 6 := by
        linarith only [h1, mono (show (2:Fin 8) ≤ 4 by decide)]
      have e12 : p < w 5+w 6 := by
        linarith only [h1, mono (show (2:Fin 8) ≤ 5 by decide)]
      by_cases h2 : p < w 2+w 5
      · have e2 : p < w 2+w 5 := by
          linarith only [h2, mono (show (2:Fin 8) ≤ 2 by decide)]
        have e6 : p < w 3+w 5 := by
          linarith only [h2, mono (show (2:Fin 8) ≤ 3 by decide)]
        have e9 : p < w 4+w 5 := by
          linarith only [h2, mono (show (2:Fin 8) ≤ 4 by decide)]
        by_cases h3 : p < w 2+w 4
        · have e1 : p < w 2+w 4 := by
            linarith only [h3, mono (show (2:Fin 8) ≤ 2 by decide)]
          have e5 : p < w 3+w 4 := by
            linarith only [h3, mono (show (2:Fin 8) ≤ 3 by decide)]
          by_cases h4 : p < w 2+w 3
          · have e0 : p < w 2+w 3 := by
              linarith only [h4, mono (show (2:Fin 8) ≤ 2 by decide)]
            exact case_31 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e0 : w 2+w 3 ≤ p := by
              linarith only [h4, mono (show (3:Fin 8) ≤ 3 by decide)]
            exact case_30 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
        · have e0 : w 2+w 3 ≤ p := by
            linarith only [h3, mono (show (3:Fin 8) ≤ 4 by decide)]
          have e1 : w 2+w 4 ≤ p := by
            linarith only [h3, mono (show (4:Fin 8) ≤ 4 by decide)]
          by_cases h4 : p < w 3+w 4
          · have e5 : p < w 3+w 4 := by
              linarith only [h4, mono (show (3:Fin 8) ≤ 3 by decide)]
            exact case_29 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e5 : w 3+w 4 ≤ p := by
              linarith only [h4, mono (show (4:Fin 8) ≤ 4 by decide)]
            exact case_28 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
      · have e0 : w 2+w 3 ≤ p := by
          linarith only [h2, mono (show (3:Fin 8) ≤ 5 by decide)]
        have e1 : w 2+w 4 ≤ p := by
          linarith only [h2, mono (show (4:Fin 8) ≤ 5 by decide)]
        have e2 : w 2+w 5 ≤ p := by
          linarith only [h2, mono (show (5:Fin 8) ≤ 5 by decide)]
        by_cases h3 : p < w 3+w 5
        · have e6 : p < w 3+w 5 := by
            linarith only [h3, mono (show (3:Fin 8) ≤ 3 by decide)]
          have e9 : p < w 4+w 5 := by
            linarith only [h3, mono (show (3:Fin 8) ≤ 4 by decide)]
          by_cases h4 : p < w 3+w 4
          · have e5 : p < w 3+w 4 := by
              linarith only [h4, mono (show (3:Fin 8) ≤ 3 by decide)]
            exact case_27 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e5 : w 3+w 4 ≤ p := by
              linarith only [h4, mono (show (4:Fin 8) ≤ 4 by decide)]
            exact case_26 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
        · have e5 : w 3+w 4 ≤ p := by
            linarith only [h3, mono (show (4:Fin 8) ≤ 5 by decide)]
          have e6 : w 3+w 5 ≤ p := by
            linarith only [h3, mono (show (5:Fin 8) ≤ 5 by decide)]
          by_cases h4 : p < w 4+w 5
          · have e9 : p < w 4+w 5 := by
              linarith only [h4, mono (show (4:Fin 8) ≤ 4 by decide)]
            exact case_25 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e9 : w 4+w 5 ≤ p := by
              linarith only [h4, mono (show (5:Fin 8) ≤ 5 by decide)]
            exact case_24 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    · have e0 : w 2+w 3 ≤ p := by
        linarith only [h1, mono (show (3:Fin 8) ≤ 6 by decide)]
      have e1 : w 2+w 4 ≤ p := by
        linarith only [h1, mono (show (4:Fin 8) ≤ 6 by decide)]
      have e2 : w 2+w 5 ≤ p := by
        linarith only [h1, mono (show (5:Fin 8) ≤ 6 by decide)]
      have e3 : w 2+w 6 ≤ p := by
        linarith only [h1, mono (show (6:Fin 8) ≤ 6 by decide)]
      by_cases h2 : p < w 3+w 6
      · have e7 : p < w 3+w 6 := by
          linarith only [h2, mono (show (3:Fin 8) ≤ 3 by decide)]
        have e10 : p < w 4+w 6 := by
          linarith only [h2, mono (show (3:Fin 8) ≤ 4 by decide)]
        have e12 : p < w 5+w 6 := by
          linarith only [h2, mono (show (3:Fin 8) ≤ 5 by decide)]
        by_cases h3 : p < w 3+w 5
        · have e6 : p < w 3+w 5 := by
            linarith only [h3, mono (show (3:Fin 8) ≤ 3 by decide)]
          have e9 : p < w 4+w 5 := by
            linarith only [h3, mono (show (3:Fin 8) ≤ 4 by decide)]
          by_cases h4 : p < w 3+w 4
          · have e5 : p < w 3+w 4 := by
              linarith only [h4, mono (show (3:Fin 8) ≤ 3 by decide)]
            exact case_23 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e5 : w 3+w 4 ≤ p := by
              linarith only [h4, mono (show (4:Fin 8) ≤ 4 by decide)]
            exact case_22 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
        · have e5 : w 3+w 4 ≤ p := by
            linarith only [h3, mono (show (4:Fin 8) ≤ 5 by decide)]
          have e6 : w 3+w 5 ≤ p := by
            linarith only [h3, mono (show (5:Fin 8) ≤ 5 by decide)]
          by_cases h4 : p < w 4+w 5
          · have e9 : p < w 4+w 5 := by
              linarith only [h4, mono (show (4:Fin 8) ≤ 4 by decide)]
            exact case_21 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e9 : w 4+w 5 ≤ p := by
              linarith only [h4, mono (show (5:Fin 8) ≤ 5 by decide)]
            exact case_20 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
      · have e5 : w 3+w 4 ≤ p := by
          linarith only [h2, mono (show (4:Fin 8) ≤ 6 by decide)]
        have e6 : w 3+w 5 ≤ p := by
          linarith only [h2, mono (show (5:Fin 8) ≤ 6 by decide)]
        have e7 : w 3+w 6 ≤ p := by
          linarith only [h2, mono (show (6:Fin 8) ≤ 6 by decide)]
        by_cases h3 : p < w 4+w 6
        · have e10 : p < w 4+w 6 := by
            linarith only [h3, mono (show (4:Fin 8) ≤ 4 by decide)]
          have e12 : p < w 5+w 6 := by
            linarith only [h3, mono (show (4:Fin 8) ≤ 5 by decide)]
          by_cases h4 : p < w 4+w 5
          · have e9 : p < w 4+w 5 := by
              linarith only [h4, mono (show (4:Fin 8) ≤ 4 by decide)]
            exact case_19 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e9 : w 4+w 5 ≤ p := by
              linarith only [h4, mono (show (5:Fin 8) ≤ 5 by decide)]
            exact case_18 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
        · have e9 : w 4+w 5 ≤ p := by
            linarith only [h3, mono (show (5:Fin 8) ≤ 6 by decide)]
          have e10 : w 4+w 6 ≤ p := by
            linarith only [h3, mono (show (6:Fin 8) ≤ 6 by decide)]
          by_cases h4 : p < w 5+w 6
          · have e12 : p < w 5+w 6 := by
              linarith only [h4, mono (show (5:Fin 8) ≤ 5 by decide)]
            exact case_17 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e12 : w 5+w 6 ≤ p := by
              linarith only [h4, mono (show (6:Fin 8) ≤ 6 by decide)]
            exact case_16 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  · have e0 : w 2+w 3 ≤ p := by
      linarith only [h0, mono (show (3:Fin 8) ≤ 7 by decide)]
    have e1 : w 2+w 4 ≤ p := by
      linarith only [h0, mono (show (4:Fin 8) ≤ 7 by decide)]
    have e2 : w 2+w 5 ≤ p := by
      linarith only [h0, mono (show (5:Fin 8) ≤ 7 by decide)]
    have e3 : w 2+w 6 ≤ p := by
      linarith only [h0, mono (show (6:Fin 8) ≤ 7 by decide)]
    have e4 : w 2+w 7 ≤ p := by
      linarith only [h0, mono (show (7:Fin 8) ≤ 7 by decide)]
    by_cases h1 : p < w 3+w 7
    · have e8 : p < w 3+w 7 := by
        linarith only [h1, mono (show (3:Fin 8) ≤ 3 by decide)]
      have e11 : p < w 4+w 7 := by
        linarith only [h1, mono (show (3:Fin 8) ≤ 4 by decide)]
      have e13 : p < w 5+w 7 := by
        linarith only [h1, mono (show (3:Fin 8) ≤ 5 by decide)]
      have e14 : p < w 6+w 7 := by
        linarith only [h1, mono (show (3:Fin 8) ≤ 6 by decide)]
      by_cases h2 : p < w 3+w 6
      · have e7 : p < w 3+w 6 := by
          linarith only [h2, mono (show (3:Fin 8) ≤ 3 by decide)]
        have e10 : p < w 4+w 6 := by
          linarith only [h2, mono (show (3:Fin 8) ≤ 4 by decide)]
        have e12 : p < w 5+w 6 := by
          linarith only [h2, mono (show (3:Fin 8) ≤ 5 by decide)]
        by_cases h3 : p < w 3+w 5
        · have e6 : p < w 3+w 5 := by
            linarith only [h3, mono (show (3:Fin 8) ≤ 3 by decide)]
          have e9 : p < w 4+w 5 := by
            linarith only [h3, mono (show (3:Fin 8) ≤ 4 by decide)]
          by_cases h4 : p < w 3+w 4
          · have e5 : p < w 3+w 4 := by
              linarith only [h4, mono (show (3:Fin 8) ≤ 3 by decide)]
            exact case_15 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e5 : w 3+w 4 ≤ p := by
              linarith only [h4, mono (show (4:Fin 8) ≤ 4 by decide)]
            exact case_14 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
        · have e5 : w 3+w 4 ≤ p := by
            linarith only [h3, mono (show (4:Fin 8) ≤ 5 by decide)]
          have e6 : w 3+w 5 ≤ p := by
            linarith only [h3, mono (show (5:Fin 8) ≤ 5 by decide)]
          by_cases h4 : p < w 4+w 5
          · have e9 : p < w 4+w 5 := by
              linarith only [h4, mono (show (4:Fin 8) ≤ 4 by decide)]
            exact case_13 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e9 : w 4+w 5 ≤ p := by
              linarith only [h4, mono (show (5:Fin 8) ≤ 5 by decide)]
            exact case_12 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
      · have e5 : w 3+w 4 ≤ p := by
          linarith only [h2, mono (show (4:Fin 8) ≤ 6 by decide)]
        have e6 : w 3+w 5 ≤ p := by
          linarith only [h2, mono (show (5:Fin 8) ≤ 6 by decide)]
        have e7 : w 3+w 6 ≤ p := by
          linarith only [h2, mono (show (6:Fin 8) ≤ 6 by decide)]
        by_cases h3 : p < w 4+w 6
        · have e10 : p < w 4+w 6 := by
            linarith only [h3, mono (show (4:Fin 8) ≤ 4 by decide)]
          have e12 : p < w 5+w 6 := by
            linarith only [h3, mono (show (4:Fin 8) ≤ 5 by decide)]
          by_cases h4 : p < w 4+w 5
          · have e9 : p < w 4+w 5 := by
              linarith only [h4, mono (show (4:Fin 8) ≤ 4 by decide)]
            exact case_11 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e9 : w 4+w 5 ≤ p := by
              linarith only [h4, mono (show (5:Fin 8) ≤ 5 by decide)]
            exact case_10 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
        · have e9 : w 4+w 5 ≤ p := by
            linarith only [h3, mono (show (5:Fin 8) ≤ 6 by decide)]
          have e10 : w 4+w 6 ≤ p := by
            linarith only [h3, mono (show (6:Fin 8) ≤ 6 by decide)]
          by_cases h4 : p < w 5+w 6
          · have e12 : p < w 5+w 6 := by
              linarith only [h4, mono (show (5:Fin 8) ≤ 5 by decide)]
            exact case_9 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e12 : w 5+w 6 ≤ p := by
              linarith only [h4, mono (show (6:Fin 8) ≤ 6 by decide)]
            exact case_8 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    · have e5 : w 3+w 4 ≤ p := by
        linarith only [h1, mono (show (4:Fin 8) ≤ 7 by decide)]
      have e6 : w 3+w 5 ≤ p := by
        linarith only [h1, mono (show (5:Fin 8) ≤ 7 by decide)]
      have e7 : w 3+w 6 ≤ p := by
        linarith only [h1, mono (show (6:Fin 8) ≤ 7 by decide)]
      have e8 : w 3+w 7 ≤ p := by
        linarith only [h1, mono (show (7:Fin 8) ≤ 7 by decide)]
      by_cases h2 : p < w 4+w 7
      · have e11 : p < w 4+w 7 := by
          linarith only [h2, mono (show (4:Fin 8) ≤ 4 by decide)]
        have e13 : p < w 5+w 7 := by
          linarith only [h2, mono (show (4:Fin 8) ≤ 5 by decide)]
        have e14 : p < w 6+w 7 := by
          linarith only [h2, mono (show (4:Fin 8) ≤ 6 by decide)]
        by_cases h3 : p < w 4+w 6
        · have e10 : p < w 4+w 6 := by
            linarith only [h3, mono (show (4:Fin 8) ≤ 4 by decide)]
          have e12 : p < w 5+w 6 := by
            linarith only [h3, mono (show (4:Fin 8) ≤ 5 by decide)]
          by_cases h4 : p < w 4+w 5
          · have e9 : p < w 4+w 5 := by
              linarith only [h4, mono (show (4:Fin 8) ≤ 4 by decide)]
            exact case_7 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e9 : w 4+w 5 ≤ p := by
              linarith only [h4, mono (show (5:Fin 8) ≤ 5 by decide)]
            exact case_6 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
        · have e9 : w 4+w 5 ≤ p := by
            linarith only [h3, mono (show (5:Fin 8) ≤ 6 by decide)]
          have e10 : w 4+w 6 ≤ p := by
            linarith only [h3, mono (show (6:Fin 8) ≤ 6 by decide)]
          by_cases h4 : p < w 5+w 6
          · have e12 : p < w 5+w 6 := by
              linarith only [h4, mono (show (5:Fin 8) ≤ 5 by decide)]
            exact case_5 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e12 : w 5+w 6 ≤ p := by
              linarith only [h4, mono (show (6:Fin 8) ≤ 6 by decide)]
            exact case_4 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
      · have e9 : w 4+w 5 ≤ p := by
          linarith only [h2, mono (show (5:Fin 8) ≤ 7 by decide)]
        have e10 : w 4+w 6 ≤ p := by
          linarith only [h2, mono (show (6:Fin 8) ≤ 7 by decide)]
        have e11 : w 4+w 7 ≤ p := by
          linarith only [h2, mono (show (7:Fin 8) ≤ 7 by decide)]
        by_cases h3 : p < w 5+w 7
        · have e13 : p < w 5+w 7 := by
            linarith only [h3, mono (show (5:Fin 8) ≤ 5 by decide)]
          have e14 : p < w 6+w 7 := by
            linarith only [h3, mono (show (5:Fin 8) ≤ 6 by decide)]
          by_cases h4 : p < w 5+w 6
          · have e12 : p < w 5+w 6 := by
              linarith only [h4, mono (show (5:Fin 8) ≤ 5 by decide)]
            exact case_3 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e12 : w 5+w 6 ≤ p := by
              linarith only [h4, mono (show (6:Fin 8) ≤ 6 by decide)]
            exact case_2 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
        · have e12 : w 5+w 6 ≤ p := by
            linarith only [h3, mono (show (6:Fin 8) ≤ 7 by decide)]
          have e13 : w 5+w 7 ≤ p := by
            linarith only [h3, mono (show (7:Fin 8) ≤ 7 by decide)]
          by_cases h4 : p < w 6+w 7
          · have e14 : p < w 6+w 7 := by
              linarith only [h4, mono (show (6:Fin 8) ≤ 6 by decide)]
            exact case_1 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          · have e14 : w 6+w 7 ≤ p := by
              linarith only [h4, mono (show (7:Fin 8) ≤ 7 by decide)]
            exact case_0 w p hw hs lo hi light isolated e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14


private lemma nonpartner_mass {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (hs : ∑ i, w i = 1) (hp : p < 1/3)
    (hpartners : ∀ i, (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) ≤ 2*p)
    (i : Fin m) :
    p - w i < ∑ j ∈ univ.filter (fun j => j ≠ i ∧ w i + w j ≤ p), w j := by
  classical
  have heq : w i + (∑ j ∈ univ.filter (fun j => j ≠ i ∧ w i + w j ≤ p), w j) +
      (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) = 1 := by
    rw [sum_filter]
    have hone : w i = ∑ j : Fin m, if j = i then w j else 0 := by simp
    rw [hone, ← sum_add_distrib, ← sum_add_distrib, ← hs]
    apply sum_congr rfl
    intro j _
    by_cases hji : j = i
    · simp [hji]
    · by_cases hwin : p < w i + w j
      · simp [hji, hwin, not_le.mpr hwin]
      · simp [hji, hwin, le_of_not_gt hwin]
  have h := hpartners i
  linarith


private lemma two_isolated (w : Fin 8 → ℝ) (p : ℝ)
    (hs : ∑ i, w i = 1) (hi : p < 1/3) (light : ∀ i, w i < p)
    (partners : ∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p) :
    ∃ a b : Fin 8, a ≠ b ∧ ∀ j, w a+w j ≤ p ∧ w b+w j ≤ p := by
  classical
  obtain ⟨i,_,hmax⟩ := univ.exists_max_image w (by simp : (univ : Finset (Fin 8)).Nonempty)
  let N := univ.filter (fun j => j ≠ i ∧ w i+w j ≤ p)
  have mass : p-w i < ∑ j ∈ N, w j := nonpartner_mass w p hs hi partners i
  have upper : (∑ j ∈ N, w j) ≤ (N.card:ℝ)*(p-w i) := by
    calc
      _ ≤ ∑ _j ∈ N, (p-w i) := by
        apply sum_le_sum
        intro j hj
        have h := (mem_filter.mp hj).2.2
        linarith
      _ = _ := by simp; ring
  have hcard : 1 < N.card := by
    by_contra hn
    have hc : (N.card:ℝ) ≤ 1 := by exact_mod_cast (show N.card ≤ 1 by omega)
    have hp : 0 ≤ p-w i := by linarith [light i]
    have hh := mul_le_mul_of_nonneg_right hc hp
    linarith
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hcard
  refine ⟨a,b,hab,fun j => ?_⟩
  have hA := (mem_filter.mp ha).2.2
  have hB := (mem_filter.mp hb).2.2
  have hj := hmax j (mem_univ j)
  constructor <;> linarith

private lemma permute_tail (w : Fin 8 → ℝ) (p : ℝ) (e : Fin 8 ≃ Fin 8) :
    (∑ x : Fin 8 → Bool, atom p x *
      (if p < selected (fun i => w (e i)) x then (1:ℝ) else 0)) =
    ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  let f := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp f (fun x => atom p x *
    (if p < selected (fun i => w (e i)) x then (1:ℝ) else 0))]
  apply sum_congr rfl
  intro x _
  have fx : f x = fun i => x (e i) := rfl
  rw [fx]
  have ha : atom p (fun i => x (e i)) = atom p x :=
    Equiv.prod_comp e (fun i => if x i then p else 1-p)
  have hw : selected (fun i => w (e i)) (fun i => x (e i)) = selected w x :=
    Equiv.sum_comp e (fun i => if x i then w i else 0)
  rw [ha,hw]


private lemma sorted_isolates (w : Fin 8 → ℝ) (p : ℝ)
    (hs : ∑ i, w i = 1) (hi : p < 1/3) (light : ∀ i, w i < p)
    (partners : ∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p)
    (mono : Monotone w) : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p := by
  obtain ⟨a,b,hab,his⟩ := two_isolated w p hs hi light partners
  have h1 : w 1+w 7 ≤ p := by
    by_cases ha : (1:Fin 8) ≤ a
    · linarith [(his 7).1, mono ha]
    · have hb : (1:Fin 8) ≤ b := by
        have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        simp only [Fin.le_iff_val_le_val, Fin.val_one] at ha ⊢
        omega
      linarith [(his 7).2, mono hb]
  intro j
  have hj : j ≤ (7:Fin 8) := by omega
  constructor
  · linarith [mono hj, mono (show (0:Fin 8) ≤ 1 by decide)]
  · linarith [mono hj]

private lemma eight_tail (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (partners : ∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p) :
    p ≤ ∑ x : Fin 8 → Bool, atom p x * (if p < selected w x then (1:ℝ) else 0) := by
  let e := Tuple.sort w
  let v : Fin 8 → ℝ := fun i => w (e i)
  have mono : Monotone v := Tuple.monotone_sort w
  have hs' : ∑ i, v i = 1 := (Equiv.sum_comp e w).trans hs
  have light' : ∀ i, v i < p := fun i => light (e i)
  have partners' : ∀ i, (∑ j, if j ≠ i ∧ p < v i+v j then v j else 0) ≤ 2*p := by
    intro i
    have hh := partners (e i)
    have he : (∑ j, if j ≠ i ∧ p < v i+v j then v j else 0) =
        ∑ j, if j ≠ e i ∧ p < w (e i)+w j then w j else 0 := by
      rw [← Equiv.sum_comp e (fun j => if j ≠ e i ∧ p < w (e i)+w j then w j else 0)]
      simp [v, e.injective.ne_iff]
    rwa [he]
  have isolated := sorted_isolates v p hs' hi light' partners' mono
  have result := ordered_tail v p (fun i => hw (e i)) hs' lo hi light' isolated mono
  change p ≤ ∑ x : Fin 8 → Bool, atom p x *
    (if p < selected (fun i => w (e i)) x then (1:ℝ) else 0) at result
  rwa [permute_tail] at result

private lemma critical_subset_tail (w : Fin 8 → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
    (light : ∀ i, w i < p)
    (partners : ∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p)
    (S : Finset (Fin 8)) (hp : (∑ i ∈ S, w i) = p) :
    p ≤ ∑ x : Fin 8 → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) <
        ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  classical
  have result := eight_tail w p hw hs lo hi light partners
  have event (x : Fin 8 → Bool) :
      (p < selected w x) ↔
      ((∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0) := by
    have split : selected w x = (∑ i ∈ S, if x i then w i else 0) +
        ∑ i ∈ Sᶜ, if x i then w i else 0 := (S.sum_add_sum_compl _).symm
    have total : (∑ i ∈ S, if x i then w i else 0) +
        (∑ i ∈ S, if x i then 0 else w i) = p := by
      rw [← sum_add_distrib, ← hp]
      apply sum_congr rfl
      intro i _
      cases x i <;> simp
    rw [split]
    constructor <;> intro h <;> linarith
  simpa only [atom, event] using result


end BernoulliEight

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R6.H1 := by
  intro m w hm hw hs S hcard
  dsimp only
  intro lo hi light partners
  have lower := BernoulliSevenFull.minimum_dimension w (Finset.sum S w) hw hs
    (by linarith) hi light partners S rfl hcard
  have dims : m = 7 ∨ m = 8 := by omega
  rcases dims with rfl | rfl
  · exact BernoulliSevenFull.critical_subset_tail w (Finset.sum S w)
      (fun i => (hw i).le) hs lo hi light partners S hcard rfl
  · exact BernoulliEight.critical_subset_tail w (Finset.sum S w)
      (fun i => (hw i).le) hs lo hi light partners S rfl
