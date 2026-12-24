import OMAReductions.R_OeisA253187_conjecture_2_R2
import Mathlib

/-!
# Angular representation without any lattice-coset restrictions

Write f = m − 2.  Instead of the two original indices, use their sum
and difference.  For k = 5,6,7 the coordinates are respectively
(3(x+y)−1,x−y), (2(x+y)−1,x−y), (5(x+y)−3,x−y).
The third coordinate is 2fz−(f−2).  All the congruences for the inverse
change of variables can be recovered from the norm alone, after choosing
signs.  The remaining questions concern ordinary integral diagonal forms:
does an occupied shell meet a prescribed closed sector with a small offset?
Each step can change all three coordinates.  In particular it need not
preserve the contribution from the generalized polygonal summand.

Credit: @theopavlove
-/

namespace OMA.R_OeisA253187_conjecture_2_R2_H3_R1

open OeisA253187

/-- Angular problem with binary part of discriminant −36. -/
def H1 : Prop :=
  ∀ f : ℤ, (f = 5 ∨ f = 7 ∨ f = 11) → ∀ n : ℕ,
    let N := 2*f*(1 + 12*(n : ℤ)) + 3*(f-2)^2
    (∃ a b c : ℤ, 2*f*(a^2 + 9*b^2) + 3*c^2 = N) →
    ∃ a b c : ℤ, |a| ≤ 3*|b| + 1 ∧ 2*f*(a^2 + 9*b^2) + 3*c^2 = N

/-- Angular problem with binary part of discriminant −16. -/
def H2 : Prop :=
  ∀ f : ℤ, (f = 3 ∨ f = 5) → ∀ n : ℕ,
    let N := 2*f*(1 + 4*(n : ℤ)) + 1*(f-2)^2
    (∃ a b c : ℤ, 2*f*(a^2 + 4*b^2) + 1*c^2 = N) →
    ∃ a b c : ℤ, |a| ≤ 2*|b| + 1 ∧ 2*f*(a^2 + 4*b^2) + 1*c^2 = N

/-- Angular problem with binary part of discriminant −100. -/
def H3 : Prop :=
  ∀ f : ℤ, (f = 3) → ∀ n : ℕ,
    let N := 2*f*(9 + 20*(n : ℤ)) + 5*(f-2)^2
    (∃ a b c : ℤ, 2*f*(a^2 + 25*b^2) + 5*c^2 = N) →
    ∃ a b c : ℤ, |a| ≤ 5*|b| + 3 ∧ 2*f*(a^2 + 25*b^2) + 5*c^2 = N

lemma sign_dvd {p a h : ℤ} (hp : Prime p) (hd : p ∣ a^2-h^2) :
    p ∣ a+h ∨ p ∣ -a+h := by
  have hx : p ∣ (a+h)*(a-h) := by rwa [show (a+h)*(a-h)=a^2-h^2 by ring]
  rcases hp.dvd_mul.mp hx with he|he
  · exact Or.inl he
  · right
    rw [show -a+h = -(a-h) by ring]
    exact dvd_neg.mpr he

lemma lift_last {f l c t N : ℤ}
    (pairs : (l = 3 ∧ (f = 5 ∨ f = 7 ∨ f = 11)) ∨
      (l = 1 ∧ (f = 3 ∨ f = 5)) ∨ (l = 5 ∧ f = 3))
    (eq : 2*f*t + l*c^2 = 2*f*N + l*(f-2)^2) :
    ∃ z : ℤ, 2*f*t + l*(2*f*z-(f-2))^2 = 2*f*N + l*(f-2)^2 := by
  have pr : Prime f := by
    have : f = 3 ∨ f = 5 ∨ f = 7 ∨ f = 11 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> norm_num
  have d : 2*f ∣ c^2-(f-2)^2 := by
    rcases pairs with ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num at eq ⊢ <;> omega
  have a := sign_dvd pr (dvd_trans (dvd_mul_left f 2) d)
  have b := sign_dvd Int.prime_two (dvd_trans (dvd_mul_right 2 f) d)
  have h : 2*f ∣ c+(f-2) ∨ 2*f ∣ -c+(f-2) := by
    have : f = 3 ∨ f = 5 ∨ f = 7 ∨ f = 11 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> norm_num at a b ⊢ <;> omega
  rcases h with ⟨z,hz⟩|⟨z,hz⟩
  · exact ⟨z, by rw [← hz,add_sub_cancel_right]; exact eq⟩
  · exact ⟨z, by rw [← hz,add_sub_cancel_right,neg_sq]; exact eq⟩

lemma unpair {u b : ℤ} (lo : -b ≤ u) (hi : u ≤ b) (par : (u+b)%2 = 0) :
    ∃ x y : ℤ, 0 ≤ x ∧ y ≤ 0 ∧ x+y = u ∧ x-y = b := by
  exact ⟨(u+b)/2,(u-b)/2,by omega,by omega,by omega,by omega⟩

lemma parity (x : ℤ) : 2 ∣ x^2-x := by
  rw [show x^2-x=x*(x-1) by ring]
  exact even_iff_two_dvd.mp (Int.even_mul_pred_self x)

lemma lift_odd {d h a b t : ℤ} (spec : (d = 3 ∧ h = 1) ∨ (d = 5 ∧ h = 3))
    (sec : |a| ≤ d*|b|+h) (eq : a^2 + d^2*b^2 = h^2 + 2*d*t) :
    ∃ x y : ℤ, 0 ≤ x ∧ y ≤ 0 ∧ (d*(x+y)-h)^2 + d^2*(x-y)^2 = h^2 + 2*d*t := by
  have hp : Prime d := by rcases spec with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  have dv : d ∣ a^2-h^2 := ⟨2*t-d*b^2,by linarith only [eq]⟩
  obtain ⟨u,hu⟩ : ∃ u : ℤ, d*u-h = a ∨ d*u-h = -a := by
    rcases sign_dvd hp dv with ⟨u,hu⟩|⟨u,hu⟩
    · exact ⟨u,Or.inl (by linarith)⟩
    · exact ⟨u,Or.inr (by linarith)⟩
  have par : (u+|b|)%2 = 0 := by
    have pa := parity a
    have pb := parity |b|
    rw [sq_abs] at pb
    rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at eq <;> omega
  have upper := le_abs_self a
  have lower := neg_le_abs a
  obtain ⟨x,y,hx,hy,hs,hd⟩ := unpair (u := u) (b := |b|)
    (by rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega)
    (by rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega) par
  refine ⟨x,y,hx,hy,?_⟩
  rw [hs,hd,sq_abs]
  rcases hu with e|e
  · rwa [e]
  · rwa [e,neg_sq]

lemma lift_even {a b t : ℤ} (sec : |a| ≤ 2*|b|+1) (eq : a^2 + 4*b^2 = 1 + 2*t) :
    ∃ x y : ℤ, 0 ≤ x ∧ y ≤ 0 ∧ (2*(x+y)-1)^2 + 4*(x-y)^2 = 1 + 2*t := by
  have pa := parity |a|
  rw [sq_abs] at pa
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  obtain ⟨u,lo,hi,par,hu⟩ : ∃ u : ℤ, -|b| ≤ u ∧ u ≤ |b| ∧ (u+|b|)%2 = 0 ∧
      (2*u-1 = |a| ∨ 2*u-1 = -|a|) := by
    by_cases h : ((1-|a|)/2+|b|)%2 = 0
    · exact ⟨(1-|a|)/2,by omega,by omega,h,Or.inr (by omega)⟩
    · exact ⟨(1+|a|)/2,by omega,by omega,by omega,Or.inl (by omega)⟩
  obtain ⟨x,y,hx,hy,hs,hd⟩ := unpair lo hi par
  refine ⟨x,y,hx,hy,?_⟩
  rw [hs,hd,sq_abs]
  rcases hu with e|e
  · rwa [e,sq_abs]
  · rwa [e,neg_sq,sq_abs]

lemma transport {k f d h l : ℤ} {n : ℕ}
    (spec : (k = 5 ∧ d = 3 ∧ h = 1 ∧ l = 3) ∨
      (k = 6 ∧ d = 2 ∧ h = 1 ∧ l = 1) ∨ (k = 7 ∧ d = 5 ∧ h = 3 ∧ l = 5))
    (pairs : (l = 3 ∧ (f = 5 ∨ f = 7 ∨ f = 11)) ∨
      (l = 1 ∧ (f = 3 ∨ f = 5)) ∨ (l = 5 ∧ f = 3))
    (sector : (∃ a b c : ℤ, 2*f*(a^2 + d^2*b^2) + l*c^2 =
        2*f*(h^2 + 4*l*(n : ℤ)) + l*(f-2)^2) →
      ∃ a b c : ℤ, |a| ≤ d*|b|+h ∧ 2*f*(a^2 + d^2*b^2) + l*c^2 =
        2*f*(h^2 + 4*l*(n : ℤ)) + l*(f-2)^2) :
    let P (x : ℤ) := (k-2)*x^2-(k-4)*x
    let Q (z : ℤ) := f*z^2-(f-2)*z
    (∃ x y z : ℤ, P x + P y + Q z = 2*(n : ℤ)) →
      ∃ x y z : ℤ, 0 ≤ x ∧ y ≤ 0 ∧ P x + P y + Q z = 2*(n : ℤ) := by
  intro P Q
  have ident (x y : ℤ) :
      (d*(x+y)-h)^2 + d^2*(x-y)^2 = h^2 + 2*l*(P x + P y) := by
    dsimp only [P]
    rcases spec with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> ring
  have fp : 0 < f := by omega
  have lp : 0 < l := by omega
  rintro ⟨i,j,r,e⟩
  obtain ⟨a,b,c,angle,norm⟩ := sector (by
    refine ⟨d*(i+j)-h,i-j,2*f*r-(f-2),?_⟩
    rw [ident]
    have e' := congrArg (fun x => 4*f*l*x) e
    dsimp only [Q] at e'
    linarith only [e'])
  obtain ⟨z,ez⟩ := lift_last pairs norm
  have bin : a^2 + d^2*b^2 = h^2 + 2*l*(2*(n : ℤ) - Q z) := by
    apply mul_left_cancel₀ (show 2*f ≠ 0 by positivity)
    dsimp only [Q]
    linarith only [ez]
  obtain ⟨x,y,hx,hy,ex⟩ : ∃ x y : ℤ, 0 ≤ x ∧ y ≤ 0 ∧
      (d*(x+y)-h)^2 + d^2*(x-y)^2 = h^2 + 2*l*(2*(n : ℤ) - Q z) := by
    rcases spec with ⟨_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩
    · exact lift_odd (by decide) angle bin
    · exact lift_even (t := 2*(n : ℤ) - Q z) angle (by convert bin using 1 <;> ring)
    · exact lift_odd (by decide) angle bin
  rw [ident] at ex
  have sum := mul_left_cancel₀ (show 2*l ≠ 0 by positivity) (add_left_cancel ex)
  exact ⟨x,y,z,hx,hy,by linarith only [sum]⟩

theorem main : H1 → H2 → H3 → OMA.R_OeisA253187_conjecture_2_R2.H3 := by
  intro h₁ h₂ h₃ k m pair n
  simp [cPairs] at pair
  rcases pair with a|a|a|a|a|a <;> obtain ⟨rfl,rfl⟩ := a
  · exact transport (k := 5) (f := 5) (d := 3) (h := 1) (l := 3) (n := n)
      (by decide) (by decide) (by norm_num; simpa [H1] using h₁ 5 (by decide) n)
  · exact transport (k := 5) (f := 7) (d := 3) (h := 1) (l := 3) (n := n)
      (by decide) (by decide) (by norm_num; simpa [H1] using h₁ 7 (by decide) n)
  · exact transport (k := 5) (f := 11) (d := 3) (h := 1) (l := 3) (n := n)
      (by decide) (by decide) (by norm_num; simpa [H1] using h₁ 11 (by decide) n)
  · exact transport (k := 6) (f := 3) (d := 2) (h := 1) (l := 1) (n := n)
      (by decide) (by decide) (by norm_num; simpa [H2] using h₂ 3 (by decide) n)
  · exact transport (k := 6) (f := 5) (d := 2) (h := 1) (l := 1) (n := n)
      (by decide) (by decide) (by norm_num; simpa [H2] using h₂ 5 (by decide) n)
  · exact transport (k := 7) (f := 3) (d := 5) (h := 3) (l := 5) (n := n)
      (by decide) (by decide) (by norm_num; simpa [H3] using h₃ 3 (by decide) n)

end OMA.R_OeisA253187_conjecture_2_R2_H3_R1
