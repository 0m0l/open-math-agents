import OMAReductions.R_oeis_a290342_R2
import Mathlib

/-!
# A290342.R2.H2. Reduction to two simultaneous prime values
Credit: @jmillertasirio

Use a representation with positive y and possibly zero triangular index.
The odd-y choice for nonsquare 8n+1 comes from the signed Jacobi count
in #311999 and @MMexicann's project note of December 12. A square factor
of 8n+1 allows scaling a representation at a smaller index.

On the remaining boundary n = x² + 2y² use the identity
8n+1 = 1 + 8x² + 16y². A proper prime divisor of either 1+8x²
(for x positive) or 1+16y² allows a new representation by conjugating
one factor in the corresponding quadratic norm. Thue's lemma from
@er3s56's reduction supplies a factor with the correct orientation.
The first coordinate stays odd and its absolute value changes from 1,
giving a positive triangular index. The second move keeps y positive.
-/

namespace OMA.R_oeis_a290342_R2_H2_R1

/-- Positive y, allowing the triangular index to vanish. For nonsquare
8n+1 take y odd. This is an application of the signed Jacobi count. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < y ∧ (Odd y ∨ IsSquare (8*n+1)) ∧
    x^2+2*y^2+z*(z+1)/2=n

/-- For a possible failure let n = x²+2y² be a representation supplied
by H1 with zero triangular index. Only these simultaneous prime values
and squarefree discriminant parameters can remain. -/
def H2 : Prop :=
  ∀ x y : ℕ, 10 < x^2+2*y^2 → Odd y → 3 ∣ x → ¬3 ∣ y →
    (x = 0 ∨ (8*x^2+1).Prime) → (16*y^2+1).Prime →
    Squarefree (8*(x^2+2*y^2)+1) →
    (∃ s z : ℕ, 0 < s ∧ 0 < z ∧ x^2+2*y^2 = s*s+z*(z+1)/2 ∧
      ∀ p : ℕ, p.Prime → p ∣ s → ¬(p%8=1 ∨ p%8=3)) →
    ∃ a b w : ℕ, 0 < b ∧ 0 < w ∧ a^2+2*b^2+w*(w+1)/2=x^2+2*y^2

open OMA.R_oeis_a290342_R2.PrimeRepresentation

lemma companion {t k p a b : ℤ} (hp : p ∣ 1+k*t^2) (h : p ∣ a-k*t*b) :
    p ∣ a*t+b := by
  rw [show a*t+b = (a-k*t*b)*t + (1+k*t^2)*b by ring]
  exact dvd_add (h.mul_right _) (hp.mul_right _)

/-- Thue's small solution, oriented to divide 1 + t√(-k). If its norm
is twice p, dividing by √(-2) keeps the required congruence. -/
lemma oriented {p : ℕ} (hp : p.Prime) {k : ℤ} (hk : k=1 ∨ k=2)
    (t : ℤ) (hd : (p:ℤ) ∣ 1+k*t^2) :
    ∃ a b : ℤ, a^2+k*b^2 = p ∧ (p:ℤ) ∣ a-k*t*b := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hn,ha,hb,h⟩ := thue (p:=p) (k*t)
  have g := companion hd h
  have hpos : 0 < a^2+k*b^2 := by
    rcases hn with h'|h' <;> rcases hk with rfl|rfl <;> nlinarith [sq_pos_of_ne_zero h']
  have hdv : (p:ℤ) ∣ a^2+k*b^2 := by
    rw [show a^2+k*b^2 = (a-k*t*b)*a + (a*t+b)*(k*b) by ring]
    exact dvd_add (h.mul_right _) (g.mul_right _)
  obtain ⟨d,ed⟩ := hdv
  have pp : (0:ℤ) < p := by exact_mod_cast hp.pos
  have lo : 0 < d := by nlinarith
  have hi : d < 3 := by rcases hk with rfl|rfl <;> nlinarith
  rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
  · exact ⟨a,b,by linarith,h⟩
  have : k=2 := by rcases hk with rfl|rfl <;> first | rfl | linarith
  subst k
  obtain ⟨c,rfl⟩ := even_of_sq a (by omega)
  refine ⟨b,-c,by nlinarith,?_⟩
  rw [show b-2*t*(-c) = 2*c*t+b by ring]
  exact g

lemma unit_pair {a b : ℤ} (h : a*b=1) : a^2=1 ∧ b^2=1 := by
  have e : IsUnit (a*b) := by rw [h];exact isUnit_one
  have ha := Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left e)
  have hb := Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right e)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

lemma not_unit {a b c d k : ℤ} (hk : k = 1 ∨ k = 2)
    (ha : 1 < a^2+k*b^2) (hc : 1 < c^2+k*d^2) (h : a*c+k*b*d = 1) :
    a*c-k*b*d ≠ 1 ∧ a*c-k*b*d ≠ -1 := by
  constructor
  · intro he
    have u := unit_pair (show a*c = 1 by omega)
    have v : k*b*d = 0 := by omega
    rcases mul_eq_zero.mp v with hb|hd
    · have : b = 0 := (mul_eq_zero.mp hb).resolve_left (by omega)
      rw [this,u.1] at ha
      norm_num at ha
    · rw [hd,u.2] at hc
      norm_num at hc
  · intro he
    have h0 : a*c = 0 := by omega
    have v : k*b*d = 1 := by omega
    rw [mul_assoc] at v
    have u := unit_pair v
    have ek : k = 1 := by rcases hk with rfl|rfl <;> norm_num at *
    subst k
    rw [one_mul] at v
    have w := unit_pair v
    rcases mul_eq_zero.mp h0 with rfl|rfl <;> nlinarith

/-- Reversing one factor gives a different representation of the same norm. -/
lemma alternate {k t : ℕ} (hk : k = 1 ∨ k = 2) (ht : 0 < t)
    (hn : ¬(1+k*t^2).Prime) :
    ∃ u v : ℕ, u ≠ 1 ∧ u%2=1 ∧ u^2+k*v^2=1+k*t^2 := by
  obtain ⟨m,hm,hm2,hml⟩ := Nat.exists_dvd_of_not_prime2
    (show 2 ≤ 1+k*t^2 by rcases hk with rfl|rfl <;> nlinarith) hn
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have plt := lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < m) hpm) hml
  have hd : (p:ℤ) ∣ 1+(k:ℤ)*(t:ℤ)^2 := by exact_mod_cast dvd_trans hpm hm
  have hk' : (k:ℤ)=1 ∨ (k:ℤ)=2 := by omega
  obtain ⟨a,b,ep,ha⟩ := oriented hp hk' t hd
  have hb := companion hd ha
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd'⟩ := hb
  have pp : (1:ℤ)<p := by exact_mod_cast hp.one_lt
  have one : a*c+(k:ℤ)*b*d=1 := by
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
    linear_combination ep - a*hc - (k:ℤ)*b*hd'
  have diff : a*d-b*c = (t:ℤ) := by
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
    linear_combination (t:ℤ)*ep + b*hc - a*hd'
  have e : (p:ℤ)*(c^2+(k:ℤ)*d^2) = 1+(k:ℤ)*(t:ℤ)^2 := by
    calc
      _ = (a*c+(k:ℤ)*b*d)^2 + (k:ℤ)*(a*d-b*c)^2 := by rw [← ep];ring
      _ = _ := by rw [one,diff];ring
  have hc' : 1 < c^2+(k:ℤ)*d^2 := by
    zify at plt
    nlinarith
  have hne := not_unit hk' (ep.trans_gt pp) hc' one
  refine ⟨(a*c-(k:ℤ)*b*d).natAbs,(a*d+b*c).natAbs,by omega,by omega,?_⟩
  zify
  rw [sq_abs,sq_abs,← e,← ep]
  ring

lemma tri_double (z : ℕ) : 2*(z*(z+1)/2) = z*(z+1) := by
  have h : 2 ∣ z*(z+1) := by
    rcases (show (2 ∣ z) ∨ (2 ∣ z+1) by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  omega

lemma transform (x y z n : ℕ) :
    x^2+2*y^2 + z*(z+1)/2 = n ↔
    (2*z+1)^2 + 8*x^2 + 16*y^2 = 8*n+1 := by
  have := tri_double z
  constructor <;> intro <;> linarith

lemma residues (a : ℕ) :
    (a^2 % 8 = 0 ∧ a%4 = 0) ∨ (a^2 % 8 = 1 ∧ a%2 = 1) ∨
    (a^2 % 8 = 4 ∧ a%4 = 2) := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 8)
  interval_cases e : a%8 <;> norm_num <;> omega

lemma odd_index {a : ℕ} (ha : a^2 % 8 = 1) (h : a ≠ 1) :
    ∃ z : ℕ, 0 < z ∧ a = 2*z+1 := by
  have := residues a
  exact ⟨a/2,by omega,by omega⟩

lemma first_switch {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : ¬(8*x^2+1).Prime) :
    ∃ a b z : ℕ, 0 < b ∧ 0 < z ∧ a^2+2*b^2+z*(z+1)/2=x^2+2*y^2 := by
  obtain ⟨u,v,hu,ho,he⟩ := alternate (k:=2) (Or.inr rfl) (t:=2*x) (by omega)
    (by rwa [show 1+2*(2*x)^2 = 8*x^2+1 by ring])
  have e : u^2+2*v^2=8*x^2+1 := by linarith
  have h1 := residues u
  have h2 := residues v
  obtain ⟨z,hz,eu⟩ := odd_index (by omega) hu
  obtain ⟨a,ea⟩ : 2 ∣ v := by omega
  rw [eu,ea] at e
  exact ⟨a,y,z,hy,hz,(transform _ _ _ _).mpr (by linarith)⟩

lemma second_switch {x y : ℕ} (hy : 0 < y) (hc : ¬(16*y^2+1).Prime) :
    ∃ a b z : ℕ, 0 < b ∧ 0 < z ∧ a^2+2*b^2+z*(z+1)/2=x^2+2*y^2 := by
  obtain ⟨u,v,hu,ho,he⟩ := alternate (k:=1) (Or.inl rfl) (t:=4*y) (by omega)
    (by rwa [show 1+1*(4*y)^2 = 16*y^2+1 by ring])
  have e : u^2+v^2=16*y^2+1 := by linarith
  have h1 := residues u
  have h2 := residues v
  obtain ⟨z,hz,eu⟩ := odd_index (by omega) hu
  obtain ⟨b,eb⟩ : 4 ∣ v := by omega
  have hb : 0 < b := by
    by_contra! hh
    have h : u^2 = (4*y)^2+1 := by rw [eb,show b=0 by omega] at e; nlinarith
    rcases le_or_gt u (4*y) with h'|h'
    · nlinarith
    · nlinarith
  rw [eu,eb] at e
  exact ⟨x,b,z,hb,hz,(transform _ _ _ _).mpr (by linarith)⟩

lemma square3 (x : ℕ) : (x^2%3=0 ∧ 3 ∣ x) ∨ (x^2%3=1 ∧ ¬3 ∣ x) := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (by decide : 0 < 3)
  interval_cases h : x%3 <;> norm_num <;> omega

lemma allows_scale (h : H1) {n p q : ℕ} (hp : 1 < p) (hq : 17 ≤ q)
    (he : 8*n+1=p^2*q) :
    ∃ a b w : ℕ, 0 < b ∧ 0 < w ∧ a^2+2*b^2+w*(w+1)/2=n := by
  have po : p%2=1 := by
    by_contra h0
    obtain ⟨j,hj⟩ : 2 ∣ p := by omega
    rw [hj,show (2*j)^2*q = 4*(j^2*q) by ring] at he
    omega
  have ps : p^2%8=1 := by have := residues p; omega
  have qe : q%8=1 := by
    have hq' : p^2*q%8=1 := by omega
    rwa [Nat.mul_mod,ps,one_mul,Nat.mod_mod] at hq'
  obtain ⟨x,y,z,hy,_,e⟩ := h (q/8) (by omega)
  rw [transform,show 8*(q/8)+1=q by omega] at e
  obtain ⟨k,hk⟩ : ∃ k, p=2*k+1 := ⟨p/2,by omega⟩
  have hk' : 0 < k := by omega
  refine ⟨p*x,p*y,p*z+k,by positivity,by omega,(transform _ _ _ _).mpr ?_⟩
  rw [he,←e,hk]; ring

lemma nonsq (h : H1) {n : ℕ} (hn : 10 < n) (hn3 : (8*n+1)%3 ≠ 1)
    (hk : ¬Squarefree (8*n+1)) :
    ∃ a b w : ℕ, 0 < b ∧ 0 < w ∧ a^2+2*b^2+w*(w+1)/2=n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hk
  push Not at hk
  obtain ⟨p,hp,q,e⟩ := hk
  rw [← sq] at e
  by_cases big : 17 ≤ q
  · exact allows_scale h hp.one_lt big e
  have qp : q%8 = 1 := by
    have H : p^2*q%8=1 := by omega
    rw [Nat.mul_mod] at H
    have := residues p
    rcases this with h|h|h <;> rw [h.1] at H <;> omega
  rcases (show q=1 ∨ q=9 by omega) with rfl|rfl
  · rw [mul_one] at e
    have h3 : 3 ∣ p := by have := square3 p; omega
    have : p = 3 := ((Nat.dvd_prime hp).mp h3).resolve_left (by decide) |>.symm
    rw [this] at e
    norm_num at e
    omega
  · apply allows_scale h (p:=3) (q:=p^2) (by decide) _ (by rw [e];ring)
    have pp := hp.two_le
    by_contra! he
    have pl : p < 5 := by nlinarith
    interval_cases p <;> norm_num at e <;> omega

lemma small (n : ℕ) (hn : 2 < n) (hi : n ≤ 10) :
    ∃ a b w : ℕ, 0 < b ∧ 0 < w ∧ a^2+2*b^2+w*(w+1)/2=n := by
  interval_cases n
  · exact ⟨0,1,1,by decide⟩
  · exact ⟨1,1,1,by decide⟩
  · exact ⟨0,1,2,by decide⟩
  · exact ⟨1,1,2,by decide⟩
  · exact ⟨2,1,1,by decide⟩
  · exact ⟨0,1,3,by decide⟩
  · exact ⟨0,2,1,by decide⟩
  · exact ⟨1,2,1,by decide⟩

lemma restricted (h : H1) (r : H2) {n s z : ℕ}
    (es : n=s*s+z*(z+1)/2) (hs : 0 < s) (hz : 0 < z) (hn : 2 < n)
    (avoid : ∀ p : ℕ, p.Prime → p ∣ s → ¬(p%8=1 ∨ p%8=3)) :
    ∃ a b w : ℕ, 0 < b ∧ 0 < w ∧ a^2+2*b^2+w*(w+1)/2=n := by
  by_cases lo : n ≤ 10
  · exact small n hn lo
  have h3 : ¬ 3 ∣ s := fun hd => avoid 3 (by decide) hd (by decide)
  have n3 : (8*n+1)%3 ≠ 1 := by
    have e : (2*z+1)^2+8*s^2=8*n+1 := by linarith [tri_double z]
    have := square3 (2*z+1)
    have := square3 s
    omega
  by_cases hsf : Squarefree (8*n+1)
  · obtain ⟨x,y,t,hy,ho,e⟩ := h n (by omega)
    have hy' : Odd y := by
      rcases ho with h'|⟨w,ew⟩
      · exact h'
      have hw : 1 < w := by nlinarith
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by omega)
      exact False.elim (Nat.squarefree_iff_prime_squarefree.mp hsf p hp
        (by rw [ew]; exact Nat.mul_dvd_mul hd hd))
    by_cases ht : t=0
    · rw [ht] at e
      simp only [zero_mul,Nat.zero_div,add_zero] at e
      rw [← e] at hsf es lo n3 ⊢
      by_cases px : x=0 ∨ (8*x^2+1).Prime
      · by_cases py : (16*y^2+1).Prime
        · have hx : 3 ∣ x := by
            rcases px with h0|h0
            · exact h0.symm ▸ dvd_zero _
            by_contra hx
            have hp := square3 x
            have hd : 3 ∣ 8*x^2+1 := by omega
            have he := (Nat.dvd_prime h0).mp hd
            omega
          have ny : ¬ 3 ∣ y := by
            have := square3 x
            have := square3 y
            omega
          exact r x y (by omega) hy' hx ny px py hsf ⟨s,z,hs,hz,es,avoid⟩
        · exact second_switch hy py
      · push Not at px
        exact first_switch (by omega) hy px.2
    · exact ⟨x,y,t,hy,by omega,e⟩
  · exact nonsq h (by omega) n3 hsf

theorem main : H1 → H2 → OMA.R_oeis_a290342_R2.H2 := by
  intro h r s z hs hz hn avoid
  obtain ⟨a,b,w,hb,hw,e⟩ := restricted h r rfl hs hz hn avoid
  have hm : 0 < a^2+2*b^2 := by positivity
  exact ⟨_,w,hm,hw,e,(OMA.R_oeis_a290342_R2.positive_iff hm).mp ⟨a,b,hb,rfl⟩⟩

end OMA.R_oeis_a290342_R2_H2_R1
