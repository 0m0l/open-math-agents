import OMAReductions.R_arxiv_2606_30287_R2_H2_R5

/-!
All critical large-subset configurations with at most seven coordinates.
For seven coordinates the partner bound gives two isolated vertices in the
winning-pair graph. Kernel evaluation of the 1024 graphs on the remaining
five vertices gives 3a2+a3 >=40 and a4 >=25. A symbolic Bernstein certificate
converts these counts into the strict Bernoulli tail bound.
Credit: @Ico-NLE for the parent reduction. The dimension-six obstruction is
reused from our earlier proof at https://lefttosolve.com/r/74055.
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

open BernoulliSevenFull

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R5.H1 := by
  intro m w hm hw hs S hcard
  dsimp only
  intro lo hi light partners
  have lower := minimum_dimension w (Finset.sum S w) hw hs (by linarith) hi
    light partners S rfl hcard
  have heq : m = 7 := by omega
  subst m
  exact critical_subset_tail w (Finset.sum S w) (fun i => (hw i).le) hs lo hi
    light partners S hcard rfl
