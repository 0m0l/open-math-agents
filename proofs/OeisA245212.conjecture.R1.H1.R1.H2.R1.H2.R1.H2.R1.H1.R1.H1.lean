import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-
Four odd bases with positive even exponents
Left to Solve step OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1

The target H1 comes from the reduction by WahajAB in pull request 294730.
https://github.com/lefttosolve2/open-math-agents/pull/294730

The proof below treats arbitrary odd bases, including repetitions.
It proves 27 times the scale is bounded by 8 times the product in H1.
The argument does not assume the parent divisor-sum conjecture.
-/

open Finset

namespace FourOddScale

private def W (x n : ℕ) := ∑ j ∈ range (n+1), x^j*(j+1)
private def G (x n : ℕ) := ∑ j ∈ range (n+1), x^j
private def P (x n : ℕ) := (n+1)*x^n
private def Q (x n t : ℕ) := (n+1)*(if t ≤ x^n then (x-1)^2 else x^n)

private lemma Ws (x n : ℕ) : W x (n+1) = W x n + x^(n+1)*(n+2) := by
  unfold W
  rw [sum_range_succ]

private lemma Gs (x n : ℕ) : G x (n+1) = G x n + x^(n+1) := by
  unfold G
  rw [sum_range_succ]

private lemma oddPow {x : ℕ} (hx : x%2=1) (n : ℕ) : x^n%2=1 := by
  rw [Nat.pow_mod, hx, one_pow]
  decide

/-- With an even exponent the geometric sum is odd. In the weighted sum,
only even indices contribute modulo two. -/
private lemma parity {x n : ℕ} (hx : x%2=1) (hn : n%2=0) :
    G x n % 2 = 1 ∧ (W x n % 2 = 1 ↔ n % 4 = 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2*m := ⟨n/2, by omega⟩
  clear hn
  induction m with
  | zero => simp [W, G]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega, Gs, Gs, Ws, Ws]
    have h₁ := oddPow hx (2*m+1)
    have h₂ := oddPow hx (2*m+1+1)
    have j₁ : x^(2*m+1)*(2*m+2)%2=0 := by rw [Nat.mul_mod, h₁, one_mul]; omega
    have j₂ : x^(2*m+1+1)*(2*m+1+2)%2=1 := by rw [Nat.mul_mod, h₂, one_mul]; omega
    omega

private lemma oddMul {x y : ℕ} (hx : x%2=1) (hy : y%2=1) : x*y%2=1 := by
  rw [Nat.mul_mod,hx,hy]

private lemma splitOdd {x y : ℕ} (h : x*y%2=1) : x%2=1 ∧ y%2=1 := by
  rw [Nat.mul_mod] at h
  have h₁ : x%2 ≠ 0 := by
    intro k
    rw [k, zero_mul] at h
    omega
  have h₂ : y%2 ≠ 0 := by
    intro k
    rw [k, mul_zero] at h
    omega
  omega

private lemma geomBound {x : ℕ} (hx : 3 ≤ x) (n : ℕ) : 2*G x n ≤ 3*x^n := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [Gs,pow_succ]
    nlinarith only [ih, Nat.mul_le_mul_left (x^n) hx]

private lemma geomId {x : ℕ} (hx : 3 ≤ x) (n : ℕ) :
    (x-1)*G x n + 1 = x^n*x := by
  obtain ⟨z, rfl⟩ : ∃ z, x=z+2 := ⟨x-2, by omega⟩
  rw [show z+2-1=z+1 by omega]
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [Gs, mul_add, add_right_comm, ih, pow_succ]
    ring

/-- The constant term +1 gives the exact error on every large weighted factor. -/
private lemma weightId {x : ℕ} (hx : 3 ≤ x) (n : ℕ) :
    (x-1)^2*W x n = x^n*(x*(n*(x-1)+(x-2)))+1 := by
  obtain ⟨z, rfl⟩ : ∃ z, x=z+2 := ⟨x-2, by omega⟩
  rw [show z+2-1=z+1 by omega,show z+2-2=z by omega]
  induction n with
  | zero =>
    simp [W]
    ring
  | succ n ih =>
    rw [Ws, mul_add, ih, pow_succ]
    ring

/-- A one-sided error, relative to the larger term x.
The parameter m counts how many factors have been multiplied. -/
private structure Bound (t c m x y : ℕ) : Prop where
  lower : y ≤ x
  error : c*t*x ≤ c*t*y + m*x

private lemma prodBound {t c m n x y u v : ℕ}
    (h : Bound t c m x y) (k : Bound t c n u v) :
    Bound t c (m+n) (x*u) (y*v) := by
  refine ⟨Nat.mul_le_mul h.lower k.lower, ?_⟩
  calc
    c*t*(x*u) = c*t*x*u := by ring
    _ ≤ (c*t*y+m*x)*u := Nat.mul_le_mul_right _ h.error
    _ = c*t*u*y + m*x*u := by ring
    _ ≤ (c*t*v+n*u)*y+m*x*u :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ k.error) _
    _ = c*t*(y*v)+m*(x*u)+n*u*y := by ring
    _ ≤ c*t*(y*v)+m*(x*u)+n*u*x :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ h.lower) _
    _ = c*t*(y*v)+(m+n)*(x*u) := by ring

private lemma fourBound {t c x y u v i j k l : ℕ}
    (h : Bound t c 1 x y) (g : Bound t c 1 u v)
    (f : Bound t c 1 i j) (z : Bound t c 1 k l) :
    Bound t c 4 (x*u*i*k) (y*v*j*l) :=
  prodBound (prodBound (prodBound h g) f) z

private lemma fourSmall {a b c d i j k l : ℕ}
    (h : 2*a ≤ i) (g : 2*b ≤ j) (f : 2*c ≤ k) (z : 2*d ≤ l) :
    16*(a*b*c*d) ≤ i*j*k*l := by
  calc
    16*(a*b*c*d) = 2*a*(2*b)*(2*c)*(2*d) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h g) f) z

/-- For powers at or above the threshold we clear denominators by D, then
separate a common factor L and the leading integer coefficients I and J. -/
private def D (x n t : ℕ) := if t ≤ x^n then (x-1)^2 else 1
private def L (x n t : ℕ) := if t ≤ x^n then x^n else 1
private def I (x n t : ℕ) := if t ≤ x^n then x*(n*(x-1)+(x-2)) else W x n
private def J (x n t : ℕ) := if t ≤ x^n then x*(x-1) else G x n

private structure Block (x n t : ℕ) : Prop where
  pos : 0 < L x n t
  odd : I x n t % 2 = 1
  even : t ≤ x^n → J x n t % 2 = 0
  scale : D x n t * P x n = L x n t * Q x n t
  weighted : Bound t 27 1 (D x n t * W x n) (L x n t * I x n t)
  geometric : Bound t 3 1 (L x n t * J x n t) (D x n t * G x n)
  small : 2*(L x n t * J x n t) ≤ L x n t * Q x n t

/-- At a large factor the two errors are 1 and x - 1. The coefficient of
the weighted term is at least 27 since x ≥ 3 and n ≥ 4. At a small factor
we retain the exact sums, so both errors vanish. -/
private lemma block {x n : ℕ} (hx : 3 ≤ x) (ho : x%2=1)
    (hn : 4 ≤ n) (hw : W x n % 2 = 1) (t : ℕ) : Block x n t := by
  by_cases h : t ≤ x^n
  · have m : 2 ≤ x-1 := by omega
    have h₀ : (x-1)%2=0 := by omega
    have ia : (n*(x-1)+(x-2))%2=1 := by
      have he : n*(x-1)%2=0 := by rw [Nat.mul_mod,h₀,mul_zero,Nat.zero_mod]
      omega
    have sc : (x-1)^2 * P x n = x^n*((n+1)*(x-1)^2) := by unfold P; ring
    have g' : 2*(x^n*(x*(x-1))) ≤ x^n*((n+1)*(x-1)^2) := by
      have h₁ : 2*x ≤ (n+1)*(x-1) := by
        have h₂ := Nat.mul_le_mul_right (x-1) (show 5 ≤ n+1 by omega)
        omega
      linarith only [Nat.mul_le_mul_left (x^n*(x-1)) h₁]
    have eqg : x^n*(x*(x-1)) = (x-1)^2*G x n + (x-1) := by
      linarith only [congrArg (fun a => (x-1)*a) (geomId hx n)]
    have lo : 27 ≤ x*(n*(x-1)+(x-2)) :=
      Nat.mul_le_mul hx (Nat.add_le_add (Nat.mul_le_mul hn m) (by omega : 1 ≤ x-2))
    have eqw := weightId hx n
    have err₁ : 27*t ≤ (x-1)^2*W x n := by
      rw [eqw,mul_comm 27]
      exact (Nat.mul_le_mul h lo).trans (Nat.le_add_right _ _)
    have err₂ : 3*t*(x-1) ≤ x^n*(x*(x-1)) := by
      rw [mul_comm 3, mul_assoc]
      exact Nat.mul_le_mul h (Nat.mul_le_mul_right _ hx)
    constructor
    · simp only [L, if_pos h]
      exact Nat.pow_pos (by omega)
    · simpa only [I, if_pos h] using oddMul ho ia
    · intro _
      simp only [J, if_pos h]
      rw [Nat.mul_mod,h₀,mul_zero,Nat.zero_mod]
    · simpa only [D,P,L,Q,if_pos h] using sc
    · simp only [D,L,I,if_pos h]
      refine ⟨by omega, ?_⟩
      rw [eqw, mul_add, mul_one, one_mul]
      omega
    · simp only [L,J,D,if_pos h]
      refine ⟨by omega, ?_⟩
      rw [eqg, mul_add, one_mul]
      linarith only [err₂,eqg]
    · simpa only [L,J,Q,if_pos h] using g'
  · have g' : 2*G x n ≤ P x n :=
      (geomBound hx n).trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ n+1))
    constructor
    · simp [L,h]
    · simpa only [I, if_neg h] using hw
    · exact fun h' => (h h').elim
    · simp [D,L,Q,P,h]
    · simp only [D,L,I,if_neg h,one_mul]
      exact ⟨le_rfl, Nat.le_add_right _ _⟩
    · simp only [D,L,J,if_neg h,one_mul]
      exact ⟨le_rfl, Nat.le_add_right _ _⟩
    · simpa only [L,J,Q,P,if_neg h,one_mul] using g'

/-- Cancel the common factor l after using the parity gap. The error
in the two directions is charged to different products. -/
private lemma gap {t l a b q x y : ℕ} (hl : 0 < l)
    (ha : a%2=1) (hb : b%2=0)
    (hW : Bound t 27 4 x (l*a)) (hG : Bound t 3 4 (l*b) y)
    (hbnd : 16*(l*b) ≤ l*q) (h : x+y = 2*(l*q)) :
    27*t ≤ 8*q := by
  have ne : a+b ≠ 2*q := by omega
  rcases lt_or_gt_of_ne ne with hlt | hgt
  · have h₁ : 27*t*(2*q) ≤ 27*t*(a+b)+8*q := by
      apply Nat.le_of_mul_le_mul_left _ hl
      linarith only [hW.error, Nat.mul_le_mul_left (27*t) hG.lower, h, Nat.zero_le y,
        congrArg (fun z => 27*t*z) h]
    linarith only [h₁, Nat.mul_le_mul_left (27*t) (Nat.succ_le_of_lt hlt)]
  · have h₂ : 12*t*(a+b) ≤ 12*t*(2*q)+q := by
      apply Nat.le_of_mul_le_mul_left _ hl
      linarith only [hG.error, Nat.mul_le_mul_left (3*t) hW.lower, hbnd,
        congrArg (fun z => 3*t*z) h]
    have h₃ : 12*t ≤ q := by
      linarith only [h₂, Nat.mul_le_mul_left (12*t) (Nat.succ_le_of_lt hgt)]
    omega

private lemma regroup (a b c d w x y z : ℕ) :
    a*w*(b*x)*(c*y)*(d*z) = a*b*c*d*(w*x*y*z) := by ring

private lemma someEven {a b c d : ℕ}
    (h : a%2=0 ∨ b%2=0 ∨ c%2=0 ∨ d%2=0) : a*b*c*d%2=0 := by
  by_contra h'
  obtain ⟨h₁,h₂⟩ := splitOdd (show a*b*c*d%2=1 by omega)
  obtain ⟨h₃,h₄⟩ := splitOdd h₁
  obtain ⟨h₅,h₆⟩ := splitOdd h₃
  omega

private lemma scaledEq {a b c d w x y z v u i j k m n p : ℕ}
    (h : w*x*y*z + v*u*i*j = 2*(k*m*n*p)) :
    (a*w*(b*x)*(c*y)*(d*z)) + (a*v*(b*u)*(c*i)*(d*j)) =
      2*((a*k)*(b*m)*(c*n)*(d*p)) := by
  rw [regroup,regroup a b c d v,regroup a b c d k, ← mul_add, h]
  ring
/-- Combine the four relative estimates and use the exact equation. -/
private lemma pressure {a p q r k e f g t : ℕ}
    (A : Block a k t) (B : Block p e t) (C : Block q f t) (E : Block r g t)
    (h : W a k*W p e*W q f*W r g + G a k*G p e*G q f*G r g =
      2*(P a k*P p e*P q f*P r g))
    (ht : t ≤ a^k ∨ t ≤ p^e ∨ t ≤ q^f ∨ t ≤ r^g) :
    27*t ≤ 8*(Q a k t*Q p e t*Q q f t*Q r g t) := by
  have hw := fourBound A.weighted B.weighted C.weighted E.weighted
  have hg := fourBound A.geometric B.geometric C.geometric E.geometric
  have hs := fourSmall A.small B.small C.small E.small
  have eq := scaledEq (a:=D a k t) (b:=D p e t) (c:=D q f t) (d:=D r g t) h
  rw [A.scale,B.scale,C.scale,E.scale,regroup (L a k t)] at eq
  rw [regroup (L a k t) _ _ _ (I a k t)] at hw
  rw [regroup (L a k t) _ _ _ (J a k t)] at hg
  rw [regroup (L a k t) _ _ _ (J a k t),regroup (L a k t) _ _ _ (Q a k t)] at hs
  have he : J a k t*J p e t*J q f t*J r g t%2 = 0 := by
    apply someEven
    rcases ht with h₁ | h₂ | h₃ | h₄
    · exact Or.inl (A.even h₁)
    · exact Or.inr (Or.inl (B.even h₂))
    · exact Or.inr (Or.inr (Or.inl (C.even h₃)))
    · exact Or.inr (Or.inr (Or.inr (E.even h₄)))
  exact gap (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos A.pos B.pos) C.pos) E.pos)
    (oddMul (oddMul (oddMul A.odd B.odd) C.odd) E.odd) he hw hg hs eq

/-- Uniform parity and a stronger scale estimate. Bases need not be prime or distinct. -/
theorem strengthened :
  ∀ a p q r k e f g : ℕ, 3 ≤ a → 3 ≤ p → 3 ≤ q → 3 ≤ r →
    a%2=1 → p%2=1 → q%2=1 → r%2=1 → 0 < k → 0 < e → 0 < f → 0 < g →
    (k%2=0 ∧ e%2=0 ∧ f%2=0 ∧ g%2=0) →
    let A := fun x u : ℕ => ∑ j ∈ range (u+1), x^j*(j+1)
    let B := fun x u : ℕ => ∑ j ∈ range (u+1), x^j
    let P := fun x u : ℕ => (u+1)*x^u
    let Q := fun x u t : ℕ => (u+1)*(if t ≤ x^u then (x-1)^2 else x^u)
    A a k*A p e*A q f*A r g + B a k*B p e*B q f*B r g =
      2*(P a k*P p e*P q f*P r g) →
    (k%4=0 ∧ e%4=0 ∧ f%4=0 ∧ g%4=0) ∧
    (A a k*A p e*A q f)%2=1 ∧
    (∀ t : ℕ, t ≤ a^k ∨ t ≤ p^e ∨ t ≤ q^f ∨ t ≤ r^g →
      27*t ≤ 8*(Q a k t*Q p e t*Q q f t*Q r g t)) := by
  intro a p q r k e f g ha hp hq hr oa op oq orr hk he hf hg hev
  rcases hev with ⟨ek,ee,ef,eg⟩
  dsimp only
  intro h
  change W a k*W p e*W q f*W r g + G a k*G p e*G q f*G r g =
    2*(P a k*P p e*P q f*P r g) at h
  obtain ⟨ga,wa⟩ := parity oa ek
  obtain ⟨gp,wp⟩ := parity op ee
  obtain ⟨gq,wq⟩ := parity oq ef
  obtain ⟨gr,wr⟩ := parity orr eg
  have oddG := oddMul (oddMul (oddMul ga gp) gq) gr
  have oddW : W a k*W p e*W q f*W r g%2 = 1 := by omega
  obtain ⟨o₃,og⟩ := splitOdd oddW
  obtain ⟨o₂,of'⟩ := splitOdd o₃
  obtain ⟨ok,oe⟩ := splitOdd o₂
  have mk := wa.mp ok
  have me := wp.mp oe
  have mf := wq.mp of'
  have mg := wr.mp og
  refine ⟨⟨mk,me,mf,mg⟩,o₃,?_⟩
  intro t ht
  exact pressure (block ha oa (by omega) ok t) (block hp op (by omega) oe t)
    (block hq oq (by omega) of' t) (block hr orr (by omega) og t) h ht

private lemma weaken {t q : ℕ} (h : 27*t ≤ 8*q) : t ≤ q := by omega

end FourOddScale

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a p q r k e f g ha hp hq hr oa op oq orr hk he hf hg hev
  dsimp only
  intro h
  obtain ⟨hm, ho, hs⟩ := FourOddScale.strengthened a p q r k e f g
    ha hp hq hr oa op oq orr hk he hf hg hev h
  exact ⟨hm, ho, fun t ht => FourOddScale.weaken (hs t ht)⟩
