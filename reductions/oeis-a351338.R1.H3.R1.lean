import OMAReductions.R_oeis_a351338_R1

/-!
For A351338 the parent reduction by @darbybailey has only the classes
4 and 5 modulo nine left. We descend by cube factors and use a Pell unit
to redistribute signs. In the remaining problem one pair of signed bases
need only have negative sum. The two positive and two negative bases,
and their ordering, are then produced here.

For fixed pair sums p and -q, the equation is an indefinite binary
quadratic equation in the differences. Taking (p,q) = (2,1) or (1,2)
also removes two explicitly recognizable norm families.
-/

namespace OMA.R_oeis_a351338_R1_H3_R1

/-- A nonzero point on the indefinite conic can be moved arbitrarily far
into the positive quadrant while retaining both coordinate parities. -/
def H1 : Prop :=
  ∀ p q u v B : ℤ, 0 < p → 0 < q → (p*q) % 3 = 2 →
    0 ≤ u → 0 ≤ v → 0 < u + v → 0 ≤ B →
    ∃ U V : ℤ, B < U ∧ B < V ∧ (U-u) % 2 = 0 ∧ (V-v) % 2 = 0 ∧
      p*U^2 - q*V^2 = p*u^2 - q*v^2

/-- Check the two outstanding residue classes up to twenty thousand. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 20000 → n % 9 = 4 ∨ n % 9 = 5 →
    ∃ x y z m : ℕ, x^3 + y^3 = n + z^3 + m^3

/-- The residual integer problem, with only one inequality on pair sums. -/
def H3 : Prop :=
  ∀ n : ℕ, 20000 < n → n % 9 = 4 ∨ n % 9 = 5 →
    (∀ d : ℕ, 2 ≤ d → ¬ d^3 ∣ n) →
    (∀ r s : ℤ, 3*(r^2-2*s^2) ≠ 7 - 4*n ∧ 3*(r^2-2*s^2) ≠ 7 + 4*n) →
    ∃ a b c d : ℤ, c+d < 0 ∧ (n : ℤ) = a^3+b^3+c^3+d^3

section Conversion

private lemma natural {n : ℕ} (x y z w : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (he : (n : ℤ) + z^3 + w^3 = x^3+y^3) :
    ∃ X Y Z W : ℕ, X^3 + Y^3 = n + Z^3 + W^3 := by
  refine ⟨x.toNat,y.toNat,z.toNat,w.toNat,?_⟩
  apply (Nat.cast_injective (R := ℤ))
  push_cast
  rwa [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz,
    Int.toNat_of_nonneg hw, eq_comm]

private lemma from_conic (liftPt : H1) {n : ℕ} (p q u v : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hpq : p*q%3 = 2)
    (hu : (u-p)%2 = 0) (hv : (v-q)%2 = 0)
    (he : 4*(n:ℤ) = p^3-q^3 + 3*(p*u^2-q*v^2)) :
    ∃ x y z w : ℕ, x^3 + y^3 = n + z^3 + w^3 := by
  have au : |u|=u ∨ |u|= -u := abs_choice u
  have av : |v|=v ∨ |v|= -v := abs_choice v
  have au0 := abs_nonneg u
  have av0 := abs_nonneg v
  by_cases zero : |u|+|v| = 0
  · have u0 : u = 0 := by omega
    have v0 : v = 0 := by omega
    have pp : p = 2*(p/2) := by omega
    have qq : q = 2*(q/2) := by omega
    refine natural (p/2) (p/2) (q/2) (q/2) (by omega) (by omega) (by omega) (by omega) ?_
    rw [u0,v0,pp,qq] at he
    linarith only [he]
  obtain ⟨U,V,hU,hV,hU2,hV2,eq⟩ :=
    liftPt p q |u| |v| (p+q) hp hq hpq (abs_nonneg _) (abs_nonneg _) (by omega) (by omega)
  rw [sq_abs, sq_abs] at eq
  let x := (U+p)/2
  let y := (V-q)/2
  let z := (U-p)/2
  let w := (V+q)/2
  have hx : 2*x=U+p := by unfold x; omega
  have hy : 2*y=V-q := by unfold y; omega
  have hz : 2*z=U-p := by unfold z; omega
  have hw : 2*w=V+q := by unfold w; omega
  refine natural x y z w (by omega) (by omega) (by omega) (by omega) ?_
  have e : 8*(n:ℤ) + (2*z)^3 + (2*w)^3 = (2*x)^3+(2*y)^3 := by
    rw [hx,hy,hz,hw]
    linear_combination 2*he - 6*eq
  linarith only [e]

private lemma cube_mod (x : ℤ) :
    (x%3=0 ∧ x^3%9=0) ∨ (x%3=1 ∧ x^3%9=1) ∨ (x%3=2 ∧ x^3%9=8) := by
  have e (k r : ℤ) (h : x = 3*k+r) : x^3%9 = r^3%9 := by
    rw [h, show (3*k+r)^3 = r^3+9*(3*k^3+3*k^2*r+k*r^2) by ring]
    omega
  rcases show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega with h|h|h
  · exact Or.inl ⟨h,by rw [e (x/3) 0 (by omega)]; decide⟩
  · exact Or.inr (Or.inl ⟨h,by rw [e (x/3) 1 (by omega)]; decide⟩)
  · exact Or.inr (Or.inr ⟨h,by rw [e (x/3) 2 (by omega)]; decide⟩)

set_option maxHeartbeats 1500000 in
private lemma residue {n : ℕ} (hr : n%9=4 ∨ n%9=5) (a b c d : ℤ)
    (e : (n:ℤ) = a^3+b^3+c^3+d^3) : (a+b)*(-(c+d))%3=2 := by
  have ha := cube_mod a
  have hb := cube_mod b
  have hc := cube_mod c
  have hd := cube_mod d
  have h : ((a+b)%3=2 ∧ (-(c+d))%3=1) ∨ ((a+b)%3=1 ∧ (-(c+d))%3=2) := by omega
  rw [Int.mul_emod]
  rcases h with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> decide

private lemma sign {a b : ℤ} (h : a+b ≤ 0) : a^3+b^3 ≤ 0 := by
  have ht : a^3 ≤ (-b)^3 :=
    (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).monotone (by omega : a ≤ -b)
  linarith

private lemma parity_norm (r s : ℤ) (h : (3*(r^2-2*s^2))%4=3) :
    (r-1)%2=0 ∧ (s-2)%2=0 := by
  have sqmod (x : ℤ) : (x%2=0 ∧ x^2%4=0) ∨ (x%2=1 ∧ x^2%4=1) := by
    have e : x^2=(x%2)^2 + 4*((x/2)^2 + (x/2)*(x%2)) := by
      have dec : x=2*(x/2)+x%2 := by omega
      linear_combination (x+2*(x/2)+x%2)*dec
    rcases show x%2=0 ∨ x%2=1 by omega with h'|h' <;> rw [h'] at e <;> norm_num at e <;> omega
  have hr := sqmod r
  have hs := sqmod s
  omega

private lemma scale_residue {n t d : ℕ} (hr : n%9=4 ∨ n%9=5) (e : n=d^3*t) :
    t%9=4 ∨ t%9=5 := by
  have ed : d^3%9 = 0 ∨ d^3%9 = 1 ∨ d^3%9 = 8 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt d (by decide : 0 < 9)
    interval_cases d%9 <;> decide
  have he : n%9 = ((d^3%9)*(t%9))%9 := by rw [e,Nat.mul_mod]
  rcases ed with h|h|h <;> rw [h] at he <;> omega

private lemma descend (liftPt : H1) (small : H2) (rest : H3) (n : ℕ)
    (hr : n%9=4 ∨ n%9=5) : ∃ x y z w : ℕ, x^3+y^3=n+z^3+w^3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 20000
    · exact small n hn hr
    by_cases hf : ∀ d : ℕ, 2 ≤ d → ¬ d^3 ∣ n
    · by_cases ht : ∀ r s : ℤ, 3*(r^2-2*s^2) ≠ 7 - 4*n ∧ 3*(r^2-2*s^2) ≠ 7 + 4*n
      · obtain ⟨a,b,c,d,hcd,e⟩ := rest n (by omega) hr hf ht
        have hab : 0 < a+b := by
          by_contra! h
          have h1 := sign h
          have h2 := sign hcd.le
          omega
        refine from_conic liftPt (a+b) (-(c+d)) (a-b) (c-d) hab
          (by omega) (residue hr a b c d e) (by omega) (by omega) ?_
        linear_combination 4*e
      push Not at ht
      obtain ⟨r,s,ht⟩ := ht
      have hh := parity_norm r s (by omega)
      by_cases h : 3*(r^2-2*s^2) = 7 - 4*n
      · refine from_conic liftPt 2 1 s r (by decide) (by decide) (by decide) hh.2 hh.1 ?_
        linear_combination h
      · have e : 3*(r^2-2*s^2) = 7 + 4*n := by omega
        refine from_conic liftPt 1 2 r s (by decide) (by decide) (by decide) hh.1 hh.2 ?_
        linear_combination -e
    push Not at hf
    obtain ⟨d,hd,t,he⟩ := hf
    have h2 : 1 < d^3 := one_lt_pow₀ (by omega) (by decide)
    have ht : 0 < t := by by_contra! h; rw [show t=0 by omega, mul_zero] at he; omega
    have htn : t < n := by nlinarith
    obtain ⟨x,y,z,w,hw⟩ := ih t htn (scale_residue hr he)
    refine ⟨d*x,d*y,d*z,d*w,?_⟩
    rw [he, mul_pow, mul_pow, mul_pow, mul_pow, ← mul_add, hw]
    ring

end Conversion

theorem main : H1 → H2 → H3 → OMA.R_oeis_a351338_R1.H3 := by
  intro liftPt small rest n hr
  obtain ⟨x,y,z,w,e⟩ := descend liftPt small rest n hr
  have h : (x:ℤ)^3 + (y:ℤ)^3 = (n:ℤ)+ (z:ℤ)^3+(w:ℤ)^3 := by exact_mod_cast e
  rcases le_total z w with hzw|hwz
  · exact ⟨w,x,y,z,hzw,by linarith⟩
  · exact ⟨z,x,y,w,hwz,by linarith⟩

end OMA.R_oeis_a351338_R1_H3_R1
