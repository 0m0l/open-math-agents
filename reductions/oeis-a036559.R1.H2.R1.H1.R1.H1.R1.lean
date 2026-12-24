import OMAReductions.R_oeis_a036559_R1_H2_R1_H1_R1
import Mathlib

namespace PrimeTurn

/- A split prime p supplies a quaternion of norm p whose rotation sends the
given vector to a multiple of p. If every representation were flat, pulling
back the new normal would force p² = t² + 24ne² with e nonzero. -/

private theorem centred (x k : ℤ) (hk : 0 < k) :
    ∃ r z : ℤ, r = x - k*z ∧ 4*r^2 ≤ k^2 := by
  have he := Int.emod_add_mul_ediv x k
  have hn := Int.emod_nonneg x hk.ne'
  have hl := Int.emod_lt_of_pos x hk
  by_cases h : 2*(x%k) ≤ k
  · refine ⟨x%k, x/k, by omega, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ k+2*(x%k) by omega)]
  · refine ⟨x%k-k, x/k+1, by rw [mul_add, mul_one]; omega, ?_⟩
    nlinarith [mul_nonneg (show 0 ≤ 2*(x%k)-k by omega)
      (show 0 ≤ 3*k-2*(x%k) by omega)]

private theorem half_dvd {k r : ℤ} (h : 4*r^2 = k^2) : k ∣ 2*r := by
  have he : (2*r)^2 = k^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he <;> simp [he]

private theorem smaller {p : ℕ} (hp : p.Prime) {k l r s t u i j m n : ℤ}
    (hk : 1 < k) (hkp : k < p)
    (hr : 4*r^2 ≤ k^2) (hs : 4*s^2 ≤ k^2)
    (ht : 4*t^2 ≤ k^2) (hu : 4*u^2 ≤ k^2)
    (hN : r^2+s^2+t^2+u^2 = k*l)
    (he : (p:ℤ) = l + 2*r*i + 2*s*j + 2*t*m + 2*u*n + k*(i^2+j^2+m^2+n^2)) :
    0 < l ∧ l < k := by
  -- At either endpoint the norm relation would force k to divide p.
  have hbad (hl : k ∣ l) (ha : k ∣ 2*r) (hb : k ∣ 2*s)
      (hc : k ∣ 2*t) (hd : k ∣ 2*u) : False := by
    have hdiv : k ∣ (p:ℤ) := by
      rw [he]
      exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add hl
        (dvd_mul_of_dvd_left ha _)) (dvd_mul_of_dvd_left hb _))
        (dvd_mul_of_dvd_left hc _)) (dvd_mul_of_dvd_left hd _)) (dvd_mul_right _ _)
    have hh : k.toNat ∣ p := by
      have hk' : (k.toNat : ℤ) = k := by omega
      exact_mod_cast (show (k.toNat:ℤ) ∣ (p:ℤ) by rw [hk']; exact hdiv)
    rcases hp.eq_one_or_self_of_dvd _ hh with h|h <;> omega
  have hk0 : 0 < k := by omega
  have hlo : 0 ≤ l := nonneg_of_mul_nonneg_right
    (show 0 ≤ k*l by rw [← hN]; positivity) hk0
  have hhi : l ≤ k := by
    apply le_of_mul_le_mul_left _ hk0
    linarith only [hr,hs,ht,hu,hN]
  refine ⟨hlo.lt_of_ne ?_, hhi.lt_of_ne ?_⟩
  · rintro rfl
    have hz : r=0 ∧ s=0 ∧ t=0 ∧ u=0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply sq_eq_zero_iff.mp <;>
        linarith only [hN, sq_nonneg r, sq_nonneg s, sq_nonneg t, sq_nonneg u]
    rcases hz with ⟨rfl,rfl,rfl,rfl⟩
    exact hbad (dvd_zero _) (by simp) (by simp) (by simp) (by simp)
  · rintro rfl
    exact hbad (dvd_refl _) (half_dvd (by linarith)) (half_dvd (by linarith))
      (half_dvd (by linarith)) (half_dvd (by linarith))

set_option maxHeartbeats 1200000 in
/-- Descend from norm kp to norm p while preserving a predicate stable under
left multiplication and cancellation of positive scalars smaller than p. -/
theorem descend : ∀ (p : ℕ), p.Prime → ∀ (C : ℤ → ℤ → ℤ → ℤ → Prop),
  (∀ a b c d r s t u : ℤ, C a b c d →
    C (r*a+s*b+t*c+u*d) (r*b-s*a-t*d+u*c) (r*c+s*d-t*a-u*b) (r*d-s*c+t*b-u*a)) →
  (∀ k a b c d : ℤ, 0 < k → k < p → C (k*a) (k*b) (k*c) (k*d) → C a b c d) →
  (∃ k a b c d : ℤ, 0 < k ∧ k < p ∧ a^2+b^2+c^2+d^2 = k*p ∧ C a b c d) →
  ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = p ∧ C a b c d := by
  intro p hp C hmul hdiv hex
  suffices aux : ∀ n : ℕ, ∀ k a b c d : ℤ, k ≤ n → 0 < k → k < p →
      a^2+b^2+c^2+d^2 = k*p → C a b c d →
      ∃ x y z w : ℤ, x^2+y^2+z^2+w^2 = p ∧ C x y z w by
    obtain ⟨k,a,b,c,d,hk,hkp,hN,hC⟩ := hex
    exact aux p k a b c d hkp.le hk hkp hN hC
  intro n
  induction n with
  | zero => intro k a b c d hn hk; omega
  | succ n ih =>
    intro k a b c d hn hk hkp hN hC
    by_cases h1 : k = 1
    · exact ⟨a,b,c,d,by simpa [h1] using hN,hC⟩
    obtain ⟨r,i,hr,hr'⟩ := centred a k hk
    obtain ⟨s,j,hs,hs'⟩ := centred b k hk
    obtain ⟨t,m,ht,ht'⟩ := centred c k hk
    obtain ⟨u,o,hu,hu'⟩ := centred d k hk
    let l := (p:ℤ) - 2*(a*i+b*j+c*m+d*o) + k*(i^2+j^2+m^2+o^2)
    have hL : r^2+s^2+t^2+u^2 = k*l := by
      rw [hr,hs,ht,hu]
      unfold l
      linear_combination hN
    have he : (p:ℤ) = l + 2*r*i + 2*s*j + 2*t*m + 2*u*o + k*(i^2+j^2+m^2+o^2) := by
      rw [hr,hs,ht,hu]
      unfold l
      ring
    obtain ⟨hl,hlk⟩ := smaller hp (by omega) hkp hr' hs' ht' hu' hL he
    -- The next quaternion is the conjugate of the centred residue times q, divided by k.
    let x := (p:ℤ) - i*a - j*b - m*c - o*d
    let y := -i*b + j*a + m*d - o*c
    let z := -i*c - j*d + m*a + o*b
    let w := -i*d + j*c - m*b + o*a
    have hx : r*a+s*b+t*c+u*d = k*x := by
      rw [hr,hs,ht,hu]
      unfold x
      linear_combination hN
    have hy : r*b-s*a-t*d+u*c = k*y := by rw [hr,hs,ht,hu]; unfold y; ring
    have hz : r*c+s*d-t*a-u*b = k*z := by rw [hr,hs,ht,hu]; unfold z; ring
    have hw : r*d-s*c+t*b-u*a = k*w := by rw [hr,hs,ht,hu]; unfold w; ring
    refine ih l x y z w (by omega) hl (hlk.trans hkp) ?_ ?_
    · have hprod : (r*a+s*b+t*c+u*d)^2 + (r*b-s*a-t*d+u*c)^2 +
          (r*c+s*d-t*a-u*b)^2 + (r*d-s*c+t*b-u*a)^2 =
          (r^2+s^2+t^2+u^2)*(a^2+b^2+c^2+d^2) := by ring
      rw [hx,hy,hz,hw,hL,hN] at hprod
      apply mul_left_cancel₀ (pow_ne_zero 2 hk.ne')
      linear_combination hprod
    · apply hdiv k x y z w hk hkp
      rw [← hx,← hy,← hz,← hw]
      exact hmul a b c d r s t u hC

/-- Centre each of the four initial coordinates modulo an odd prime. -/
private theorem initial_norm (p : ℕ) (hp : p.Prime) (ho : ¬ 2 ∣ p) (s x y z : ℤ)
    (hs : ¬ (p:ℤ) ∣ s) (hn : (p:ℤ) ∣ s^2+x^2+y^2+z^2) :
    ∃ k a b c d : ℤ, 0 < k ∧ k < p ∧ a^2+b^2+c^2+d^2 = k*p ∧
      (a : ZMod p) = s ∧ (b : ZMod p) = x ∧ (c : ZMod p) = y ∧ (d : ZMod p) = z := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let m (w : ℤ) := (w : ZMod p).valMinAbs
  have hc (w : ℤ) : (m w : ZMod p) = w := ZMod.coe_valMinAbs _
  have hb (w : ℤ) : 4 * (m w)^2 < (p:ℤ)^2 := by
    have h : m w * 2 ∈ Set.Ioc (-(p:ℤ)) (p:ℤ) := ZMod.valMinAbs_mem_Ioc _
    have hl : 0 < (p:ℤ) + 2*m w := by have := h.1; omega
    have hr : 0 < (p:ℤ) - 2*m w := by have := h.2; omega
    nlinarith only [mul_pos hl hr]
  have hdiv : (p:ℤ) ∣ (m s)^2+(m x)^2+(m y)^2+(m z)^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hn
    push_cast at h ⊢
    simpa only [hc] using h
  obtain ⟨k,hk⟩ := hdiv
  have hne : m s ≠ 0 := by
    intro he
    apply hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [← hc s, he, Int.cast_zero]
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  refine ⟨k, m s, m x, m y, m z, ?_, ?_, hk.trans (mul_comm _ _), hc s, hc x, hc y, hc z⟩
  · apply pos_of_mul_pos_right _ hp'.le
    rw [← hk]
    linarith only [sq_pos_of_ne_zero hne, sq_nonneg (m x), sq_nonneg (m y), sq_nonneg (m z)]
  · apply (mul_lt_mul_iff_right₀ hp').mp
    rw [← hk]
    linarith only [hb s,hb x,hb y,hb z]

set_option maxHeartbeats 1500000 in
/-- Descend inside the left ideal of quaternions satisfying qV = sq modulo p.
Multiplying that congruence on the right by the conjugate of q gives the three
required divisibilities since the scalar term has no vector component. -/
theorem quaternion : ∀ (p : ℕ), p.Prime → ¬ 2 ∣ p → ∀ x y z s : ℤ,
  ¬ (p:ℤ) ∣ s → (p:ℤ) ∣ s^2+x^2+y^2+z^2 →
  ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = p ∧
    (p:ℤ) ∣ (a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z ∧
    (p:ℤ) ∣ 2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z ∧
    (p:ℤ) ∣ 2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a^2-b^2-c^2+d^2)*z := by
  intro p hp ho x y z s hs hn
  let C (a b c d : ℤ) : Prop :=
    (p:ℤ) ∣ -b*x-c*y-d*z-a*s ∧
    (p:ℤ) ∣ a*x+c*z-d*y-b*s ∧
    (p:ℤ) ∣ a*y+d*x-b*z-c*s ∧
    (p:ℤ) ∣ a*z+b*y-c*x-d*s
  have hleft : ∀ a b c d r l t u : ℤ, C a b c d →
      C (r*a+l*b+t*c+u*d) (r*b-l*a-t*d+u*c) (r*c+l*d-t*a-u*b) (r*d-l*c+t*b-u*a) := by
    rintro a b c d r l t u ⟨⟨A,hA⟩,⟨B,hB⟩,⟨D,hD⟩,⟨E,hE⟩⟩
    refine ⟨⟨r*A+l*B+t*D+u*E,?_⟩,⟨r*B-l*A-t*E+u*D,?_⟩,
      ⟨r*D+l*E-t*A-u*B,?_⟩,⟨r*E-l*D+t*B-u*A,?_⟩⟩
    · linear_combination r*hA + l*hB + t*hD + u*hE
    · linear_combination r*hB - l*hA - t*hE + u*hD
    · linear_combination r*hD + l*hE - t*hA - u*hB
    · linear_combination r*hE - l*hD + t*hB - u*hA
  have hscale : ∀ k a b c d : ℤ, 0 < k → k < p →
      C (k*a) (k*b) (k*c) (k*d) → C a b c d := by
    rintro k a b c d hk hkp ⟨hA,hB,hD,hE⟩
    have hpk : ¬ (p:ℤ) ∣ k := fun h => hkp.not_ge (Int.le_of_dvd hk h)
    have cancel (m : ℤ) (hm : (p:ℤ) ∣ k*m) : (p:ℤ) ∣ m :=
      ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hm).resolve_left hpk
    refine ⟨cancel _ ?_,cancel _ ?_,cancel _ ?_,cancel _ ?_⟩
    · convert hA using 1; ring
    · convert hB using 1; ring
    · convert hD using 1; ring
    · convert hE using 1; ring
  have hstart : ∃ k a b c d : ℤ, 0 < k ∧ k < p ∧ a^2+b^2+c^2+d^2 = k*p ∧ C a b c d := by
    obtain ⟨k,a,b,c,d,hk,hkp,hq,ha,hb,hc,hd⟩ := initial_norm p hp ho s x y z hs hn
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hn
    push_cast at h
    refine ⟨k,a,b,c,d,hk,hkp,hq,?_,?_,?_,?_⟩
    all_goals
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [ha,hb,hc,hd]
    · linear_combination -h
    all_goals ring
  obtain ⟨a,b,c,d,hnorm,⟨A,hA⟩,⟨B,hB⟩,⟨D,hD⟩,⟨E,hE⟩⟩ := descend p hp C hleft hscale hstart
  refine ⟨a,b,c,d,hnorm,⟨-b*A+a*B-d*D+c*E,?_⟩,
    ⟨-c*A+d*B+a*D-b*E,?_⟩,⟨-d*A-c*B+b*D+a*E,?_⟩⟩
  · linear_combination -b*hA+a*hB-d*hD+c*hE
  · linear_combination -c*hA+d*hB+a*hD-b*hE
  · linear_combination -d*hA-c*hB+b*hD+a*hE

/-- On the plane of zero coordinate sum the Gram determinant is three times
the square of the determinant of the first two coordinates. -/
private lemma plane_row {p : ℕ} [Fact p.Prime] (h3 : (3 : ZMod p) ≠ 0)
    (x y z a b c : ZMod p) (hs : x+y+z = 0) (hn : x^2+y^2+z^2 ≠ 0)
    (ht : a+b+c = 0) (hu : a^2+b^2+c^2 = 0) (hd : a*x+b*y+c*z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hz : z = -(x+y) := by linear_combination hs
  have hc : c = -(a+b) := by linear_combination ht
  subst z
  subst c
  have hdet : 3*(a*y-b*x)^2 = 0 := by
    linear_combination (x^2+y^2+(-(x+y))^2) * hu -
      (a*x+b*y+(-(a+b))*(-(x+y))) * hd
  have hzero : a*y-b*x = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hdet).resolve_left h3)
  have ha : a * (x^2+y^2+(-(x+y))^2) = 0 := by
    linear_combination x * hd + (x+2*y) * hzero
  have hb : b * (x^2+y^2+(-(x+y))^2) = 0 := by
    linear_combination y * hd - (2*x+y) * hzero
  have ha' := (mul_eq_zero.mp ha).resolve_right hn
  have hb' := (mul_eq_zero.mp hb).resolve_right hn
  exact ⟨ha', hb', by rw [ha', hb', add_zero, neg_zero]⟩

theorem axis : ∀ (p : ℕ), p.Prime → ¬ 2 ∣ p → ¬ 3 ∣ p → ∀ x y z : ℤ,
  x+y+z = 0 → ¬ (p:ℤ) ∣ x^2+y^2+z^2 →
  ∀ a b c d e f g h i : ℤ, (∀ u v w : ℤ,
    (a*u+d*v+g*w)^2+(b*u+e*v+h*w)^2+(c*u+f*v+i*w)^2 = (p:ℤ)^2*(u^2+v^2+w^2)) →
  (¬ (p:ℤ) ∣ a ∨ ¬ (p:ℤ) ∣ e ∨ ¬ (p:ℤ) ∣ i) →
  (p:ℤ) ∣ a*x+b*y+c*z → (p:ℤ) ∣ d*x+e*y+f*z → (p:ℤ) ∣ g*x+h*y+i*z →
  ¬ (p:ℤ) ∣ a+b+c ∨ ¬ (p:ℤ) ∣ d+e+f ∨ ¬ (p:ℤ) ∣ g+h+i := by
  intro p hp _ hp3 x y z hs hn a b c d e f g h i hR hdiag hd he hf
  let : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro H
    have dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using H)
    have hp' := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp dvd
    exact hp3 (by rw [hp'])
  have hsum := congrArg (fun t : ℤ => (t : ZMod p)) hs
  have hnorm := mt (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2+y^2+z^2) p).mp hn
  push_cast at hsum hnorm
  have row (l m n : ℤ) (ht : (p:ℤ) ∣ l+m+n) (hr : l^2+m^2+n^2 = (p:ℤ)^2)
      (hprod : (p:ℤ) ∣ l*x+m*y+n*z) : (p:ℤ) ∣ l ∧ (p:ℤ) ∣ m ∧ (p:ℤ) ∣ n := by
    have h₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ht
    have h₂ := congrArg (fun t : ℤ => (t : ZMod p)) hr
    have h₃ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hprod
    push_cast at h₁ h₂ h₃
    have hq : (l : ZMod p)^2+(m : ZMod p)^2+(n : ZMod p)^2 = 0 := by
      simpa only [ZMod.natCast_self, zero_pow (by decide : (2:ℕ) ≠ 0)] using h₂
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact plane_row h3 x y z l m n hsum hnorm h₁ hq h₃
  by_contra hbad
  push Not at hbad
  rcases hdiag with ha | he' | hi
  · exact ha (row a b c hbad.1 (by simpa using hR 1 0 0) hd).1
  · exact he' (row d e f hbad.2.1 (by simpa using hR 0 1 0) he).2.1
  · exact hi (row g h i hbad.2.2 (by simpa using hR 0 0 1) hf).2.2

/- Adding and subtracting the four diagonal identities isolates (2a)², (2b)²,
(2c)² and (2d)². If all three diagonal entries vanish modulo p, each square
of a component is therefore divisible by p². -/
theorem diagonal : ∀ (p : ℕ), p.Prime → ¬ 2 ∣ p → ∀ a b c d : ℤ,
  a^2+b^2+c^2+d^2 = p →
  ¬ (p:ℤ) ∣ a^2+b^2-c^2-d^2 ∨ ¬ (p:ℤ) ∣ a^2-b^2+c^2-d^2 ∨ ¬ (p:ℤ) ∣ a^2-b^2-c^2+d^2 := by
  intro p hp hodd a b c d hnorm
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have htwo : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have hd : p ∣ 2 := by exact_mod_cast h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hge := hp.two_le
    omega
  have component (x : ℤ) (hx : (p : ℤ) ∣ (2 * x)^2) : (p : ℤ)^2 ∣ x^2 :=
    pow_dvd_pow_of_dvd ((hpi.dvd_or_dvd (hpi.dvd_of_dvd_pow hx)).resolve_left htwo) 2
  by_contra! hd
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩ := hd
  have ha := component a ⟨1+r+s+t, by linear_combination hnorm + hr + hs + ht⟩
  have hb := component b ⟨1+r-s-t, by linear_combination hnorm + hr - hs - ht⟩
  have hc := component c ⟨1-r+s-t, by linear_combination hnorm - hr + hs - ht⟩
  have hdd := component d ⟨1-r-s+t, by linear_combination hnorm - hr - hs + ht⟩
  have hsum := dvd_add (dvd_add (dvd_add ha hb) hc) hdd
  rw [hnorm] at hsum
  obtain ⟨q,hq⟩ := hsum
  apply hpi.not_dvd_one
  refine ⟨q, mul_left_cancel₀ hpi.ne_zero ?_⟩
  linear_combination hq

/- Polarise the norm identity against each coordinate vector. Equal coordinates
of the pullback would force every row sum to vanish modulo p. -/
set_option maxHeartbeats 800000 in
theorem pullback : ∀ (p : ℕ), p.Prime → ∀ x y z a b c d e f g h i u v w : ℤ,
  (∀ l m n : ℤ, (a*l+d*m+g*n)^2+(b*l+e*m+h*n)^2+(c*l+f*m+i*n)^2 =
    (p:ℤ)^2*(l^2+m^2+n^2)) →
  (¬ (p:ℤ) ∣ a+b+c ∨ ¬ (p:ℤ) ∣ d+e+f ∨ ¬ (p:ℤ) ∣ g+h+i) →
  u^2 = 1 → v^2 = 1 → w^2 = 1 →
  u*(a*x+b*y+c*z)+v*(d*x+e*y+f*z)+w*(g*x+h*y+i*z) = 0 →
  ∃ l m n : ℤ, l*x+m*y+n*z=0 ∧ l^2+m^2+n^2=3*(p:ℤ)^2 ∧ ¬ (l=m ∧ m=n) := by
  intro p hp x y z a b c d e f g h i u v w H hrow hu hv hw hzero
  let l := a*u+d*v+g*w
  let m := b*u+e*v+h*w
  let n := c*u+f*v+i*w
  have base : l^2+m^2+n^2 = (p:ℤ)^2*(u^2+v^2+w^2) := H u v w
  have hlen : l^2+m^2+n^2 = 3*(p:ℤ)^2 := by
    rw [base, hu, hv, hw]
    ring
  refine ⟨l,m,n,?_,hlen,?_⟩
  · dsimp [l,m,n]
    linear_combination hzero
  rintro ⟨hlm,hmn⟩
  have hl2 : l^2 = (p:ℤ)^2 := by
    rw [← hmn, ← hlm] at hlen
    linarith only [hlen]
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpl : (p:ℤ) ∣ l := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hl2 with hl | hl <;> simp [hl]
  have row (A B C q : ℤ) (hs : A^2+B^2+C^2 = (p:ℤ)^2)
      (ht : (l+A)^2+(m+B)^2+(n+C)^2 = (p:ℤ)^2*(u^2+v^2+w^2+2*q+1)) :
      (p:ℤ) ∣ A+B+C := by
    have hdot : l*A+m*B+n*C = (p:ℤ)^2*q := by
      apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      linear_combination ht - base - hs
    rw [← hmn, ← hlm] at hdot
    have heq : A+B+C = l*q := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hpi.ne_zero)
      linear_combination l * hdot - (A+B+C) * hl2
    rw [heq]
    exact dvd_mul_of_dvd_left hpl q
  rcases hrow with ha | hd | hg
  · apply ha
    refine row a b c u (by simpa using H 1 0 0) ?_
    dsimp [l,m,n]
    linear_combination H (u+1) v w
  · apply hd
    refine row d e f v (by simpa using H 0 1 0) ?_
    dsimp [l,m,n]
    linear_combination H u (v+1) w
  · apply hg
    refine row g h i w (by simpa using H 0 0 1) ?_
    dsimp [l,m,n]
    linear_combination H u v (w+1)

/-- The determinant of the three vectors gives the squarefree obstruction.
The argument also works without the parity assumption on p. -/
theorem obstruction : ∀ (n p : ℕ), Squarefree (6*n) → ¬ 2 ∣ p → ∀ x y z a b c : ℤ,
  x+y+z = 0 → x^2+y^2+z^2 = 6*(n:ℤ) → a*x+b*y+c*z = 0 →
  a^2+b^2+c^2 = 3*(p:ℤ)^2 → ¬ (a=b ∧ b=c) →
  ∃ t e : ℤ, e ≠ 0 ∧ (p:ℤ)^2 = t^2+24*n*e^2 := by
  intro n p hs _ x y z a b c hsum hnorm horth hlen hne
  have hsf : Squarefree (6 * (n : ℤ)) := by
    simpa using Int.squarefree_natCast.mpr hs
  have h6 : Squarefree (6 : ℤ) := hsf.of_mul_left
  let S := a+b+c
  let K := x*(b-c)+y*(c-a)+z*(a-b)
  have hgram : K^2 = 6*(n : ℤ) * (9*(p : ℤ)^2-S^2) := by
    calc
      K^2 = (x^2+y^2+z^2)*(3*(a^2+b^2+c^2)-S^2)
          - 3*(a*x+b*y+c*z)^2 - (a^2+b^2+c^2)*(x+y+z)^2
          + 2*(a*x+b*y+c*z)*(x+y+z)*S := by dsimp [K,S]; ring
      _ = _ := by rw [hsum,hnorm,horth,hlen]; ring
  have hdvd : 6*(n : ℤ) ∣ K := hsf.isRadical 2 K ⟨_,hgram⟩
  obtain ⟨d,hd⟩ := hdvd
  have hdiff : 9*(p : ℤ)^2-S^2 = 6*(n : ℤ)*d^2 := by
    apply mul_left_cancel₀ hsf.ne_zero
    rw [← hgram,hd]
    ring
  -- Since 6 is squarefree and divides the difference, it divides both factors.
  have hsub : (6 : ℤ) ∣ 3*(p : ℤ)-S := by
    apply h6.isRadical 2
    refine ⟨(p : ℤ)*(3*p-S)-n*d^2,?_⟩
    linear_combination -hdiff
  obtain ⟨u,hu⟩ := hsub
  have heq : (n : ℤ)*d^2 = 6*(u*((p : ℤ)-u)) := by
    apply mul_left_cancel₀ (show (6 : ℤ) ≠ 0 by decide)
    linear_combination -hdiff + (3*(p : ℤ)+S-6*u) * hu
  have hdiv : (6 : ℤ) ∣ d^2 :=
    (IsRelPrime.of_squarefree_mul hsf).dvd_of_dvd_mul_left ⟨_,heq⟩
  obtain ⟨e,he⟩ := h6.isRadical 2 d hdiv
  refine ⟨(p : ℤ)-2*u,e,?_,?_⟩
  · intro hz
    rw [he,hz] at hdiff
    have hzero : (a-b)^2 + (b-c)^2 + (c-a)^2 = 0 := by
      dsimp [S] at hdiff
      linear_combination 3*hlen + hdiff
    apply hne
    constructor <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
      linarith only [hzero, sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]
  · rw [he] at heq
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
    linear_combination -2 * heq

private lemma coordinate_sign (a : ℤ) :
    a^2 % 9 = 0 ∨ (a^2 % 3 = 1 ∧ ∃ s : ℤ, s^2 = 1 ∧ (a*s)%3 = 1) := by
  by_cases h : 3 ∣ a
  · obtain ⟨k, rfl⟩ := h
    left
    rw [mul_pow, show (3 : ℤ)^2 = 9 by norm_num, Int.mul_emod_right]
  right
  have h3 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  constructor
  · rw [pow_two, Int.mul_emod]
    rcases h3 with e | e <;> rw [e] <;> norm_num
  rcases h3 with e | e
  · exact ⟨1, by norm_num, by simpa using e⟩
  · exact ⟨-1, by norm_num, by rw [mul_neg_one]; omega⟩

open OMA.S_oeis_a036559

/-- In residue class one a failed witness must be at height zero. -/
private lemma flat {n : ℕ} (hn : n%3=1) (bad : ¬ Attainable n) {x y z : ℤ}
    (h : (n : ℤ)=x^2+x*y+y^2+2*z^2) : z=0 := by
  have hb := abs_lt.mp (show |z| < 2 from lt_of_not_ge fun h' => bad ⟨x, y, z, h, Or.inl h'⟩)
  by_contra hz
  have hz1 : z^2 = 1 := by
    rcases (show z = -1 ∨ z = 1 by omega) with e|e <;> rw [e] <;> norm_num
  have hq : (x-y)^2%3=0 ∨ (x-y)^2%3=1 := by
    rw [sq, Int.mul_emod]
    rcases (show (x-y)%3=0 ∨ (x-y)%3=1 ∨ (x-y)%3=2 by omega) with e|e|e <;> rw [e] <;> decide
  have : (n : ℤ)=(x-y)^2+3*(x*y)+2*z^2 := by rw [h]; ring
  omega

private lemma convertTriple : ∀ (n : ℕ) (a b c : ℤ), n%3 = 1 → a^2+b^2+c^2 = 6*(n : ℤ) →
  (a+b+c)%3 = 0 → a+b+c ≠ 0 →
  Attainable n := by
  intro n a b c hn hlen hsum hne
  have table : ∀ i j k : ZMod 3, i^2+j^2+k^2 = 0 → i+j+k = 0 →
      i-k = 0 ∧ j-i = 0 := by decide +kernel
  have hsq := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2+c^2) 3).2 (by omega)
  have hs := (ZMod.intCast_zmod_eq_zero_iff_dvd (a+b+c) 3).2 (by omega)
  push_cast at hsq hs
  obtain ⟨hac, hba⟩ := table a b c hsq hs
  have hdx := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-c) 3).1 (by simpa using hac)
  have hdy := (ZMod.intCast_zmod_eq_zero_iff_dvd (b-a) 3).1 (by simpa using hba)
  have parity (t : ℤ) : t^2%2 = t%2 := by
    rw [pow_two, Int.mul_emod]
    rcases (show t%2 = 0 ∨ t%2 = 1 by omega) with ht|ht <;> simp [ht]
  have evenSum : (a+b+c)%2 = 0 := by
    have ha := parity a
    have hb := parity b
    have hc := parity c
    omega
  let x := (a-c)/3
  let y := (b-a)/3
  let z := -(a+b+c)/6
  have hx : a-c = 3*x := by dsimp [x]; omega
  have hy : b-a = 3*y := by dsimp [y]; omega
  have hz : -(a+b+c) = 6*z := by dsimp [z]; omega
  have eq : (n : ℤ) = x^2+x*y+y^2+2*z^2 := by
    rw [show a = x-y-2*z by omega, show b = x+2*y-2*z by omega,
      show c = -(2*x+y+2*z) by omega] at hlen
    linarith only [hlen]
  by_contra bad
  have := flat hn bad eq
  omega

/-- A failed representation puts every normalised three-square vector on a plane. -/
private lemma plane (n : ℕ) (hn : n%3=1) (bad : ¬ Attainable n)
    (A B C : ℤ) (hlen : A^2+B^2+C^2=6*(n:ℤ)) :
    ∃ u v w : ℤ, u^2=1 ∧ v^2=1 ∧ w^2=1 ∧ u*A+v*B+w*C=0 := by
  rcases coordinate_sign A with hA | ⟨hA, u, hu, hAu⟩ <;>
    rcases coordinate_sign B with hB | ⟨hB, v, hv, hBv⟩ <;>
    rcases coordinate_sign C with hC | ⟨hC, w, hw, hCw⟩ <;> try omega
  refine ⟨u,v,w,hu,hv,hw,?_⟩
  by_contra h
  apply bad
  apply convertTriple n _ _ _ hn _ _ h
  · rw [mul_pow, mul_pow, mul_pow, hu, hv, hw, one_mul, one_mul, one_mul]
    exact hlen
  · rw [mul_comm u, mul_comm v, mul_comm w]
    omega

set_option maxHeartbeats 1400000 in
private lemma rotate (p : ℕ) (hp : p.Prime) (h2 : ¬ 2 ∣ p) (h3 : ¬ 3 ∣ p)
    (x y z s : ℤ) (hz : x+y+z=0) (hs : ¬ (p:ℤ) ∣ s)
    (hn : ¬ (p:ℤ) ∣ x^2+y^2+z^2) (he : (p:ℤ) ∣ s^2+x^2+y^2+z^2) :
    ∃ a b c d e f g h i : ℤ,
      (∀ u v w : ℤ, (a*u+b*v+c*w)^2+(d*u+e*v+f*w)^2+(g*u+h*v+i*w)^2 =
        (p:ℤ)^2*(u^2+v^2+w^2)) ∧
      (∀ u v w : ℤ, (a*u+d*v+g*w)^2+(b*u+e*v+h*w)^2+(c*u+f*v+i*w)^2 =
        (p:ℤ)^2*(u^2+v^2+w^2)) ∧
      (¬ (p:ℤ) ∣ a+b+c ∨ ¬ (p:ℤ) ∣ d+e+f ∨ ¬ (p:ℤ) ∣ g+h+i) ∧
      (p:ℤ) ∣ a*x+b*y+c*z ∧ (p:ℤ) ∣ d*x+e*y+f*z ∧ (p:ℤ) ∣ g*x+h*y+i*z := by
  obtain ⟨a,b,c,d,hq,hx,hy,hw⟩ := quaternion p hp h2 x y z s hs he
  have ht : ∀ u v w : ℤ,
      ((a^2+b^2-c^2-d^2)*u+2*(b*c+a*d)*v+2*(b*d-a*c)*w)^2+
      (2*(b*c-a*d)*u+(a^2-b^2+c^2-d^2)*v+2*(c*d+a*b)*w)^2+
      (2*(b*d+a*c)*u+2*(c*d-a*b)*v+(a^2-b^2-c^2+d^2)*w)^2 =
        (p:ℤ)^2*(u^2+v^2+w^2) := by
    intro u v w
    rw [← hq]
    ring
  refine ⟨a^2+b^2-c^2-d^2, 2*(b*c-a*d), 2*(b*d+a*c),
    2*(b*c+a*d), a^2-b^2+c^2-d^2, 2*(c*d-a*b),
    2*(b*d-a*c), 2*(c*d+a*b), a^2-b^2-c^2+d^2, ?_, ht,
    axis p hp h2 h3 x y z hz hn _ _ _ _ _ _ _ _ _ ht (diagonal p hp h2 a b c d hq) hx hy hw,
    hx, hy, hw⟩
  intro u v w
  rw [← hq]
  ring

/-- A split prime away from 6n must satisfy the norm identity if n fails. -/
theorem split_prime (n p : ℕ) (hn : n%3=1) (hsf : Squarefree (6*n)) (bad : ¬ Attainable n)
    (X Y : ℤ) (hxy : (n:ℤ)=X^2+X*Y+Y^2)
    (hp : p.Prime) (hcop : ¬ p ∣ 6*n) (s : ℤ) (hroot : (p:ℤ) ∣ s^2+6*n) :
    ∃ t e : ℤ, e ≠ 0 ∧ (p:ℤ)^2=t^2+24*n*e^2 := by
  have h2 : ¬ 2 ∣ p := fun h => hcop (dvd_mul_of_dvd_left
    (by rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h |>.symm]; decide) n)
  have h3 : ¬ 3 ∣ p := fun h => hcop (dvd_mul_of_dvd_left
    (by rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h |>.symm]; decide) n)
  have hnon : ¬ (p:ℤ) ∣ 6*(n:ℤ) := by exact_mod_cast hcop
  have hs : ¬ (p:ℤ) ∣ s := by
    intro hd
    exact hnon ((dvd_add_right (dvd_pow hd (by decide : 2 ≠ 0))).mp hroot)
  let x := X-Y
  let y := X+2*Y
  let z := -2*X-Y
  have hzero : x+y+z=0 := by dsimp [x,y,z]; ring
  have hlen : x^2+y^2+z^2=6*(n:ℤ) := by dsimp [x,y,z]; rw [hxy]; ring
  obtain ⟨a,b,c,d,e,f,g,h,i,hR,hT,haxis,⟨A,hA⟩,⟨B,hB⟩,⟨C,hC⟩⟩ :=
    rotate p hp h2 h3 x y z s hzero hs (by rw [hlen]; exact hnon)
      (by rw [add_assoc, add_assoc, ← add_assoc (x^2), hlen]; exact hroot)
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : A^2+B^2+C^2=6*(n:ℤ) := by
    have hr := hR x y z
    rw [hA,hB,hC,hlen] at hr
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    linear_combination hr
  obtain ⟨u,v,w,hu,hv,hw,hz⟩ := plane n hn bad A B C he
  obtain ⟨l,m,r,ho,hl,hd⟩ := pullback p hp x y z a b c d e f g h i u v w hT haxis hu hv hw
    (by rw [hA,hB,hC]; linear_combination (p:ℤ)*hz)
  exact obstruction n p hsf h2 x y z l m r hzero hlen ho hl hd

/-- A composite value of the quadratic polynomial gives a split prime. -/
theorem polynomial (n : ℕ) (hn : n.Prime) (hn13 : 13 < n)
    (k : ℕ) (hk : 0 < k) (hl : 6*k^2 ≤ n^2) (hc : ¬ (n+6*k^2).Prime) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 6*n ∧ p < n+6 ∧ ∃ s : ℤ, (p:ℤ) ∣ s^2 + 6*n := by
  let p := (n+6*k^2).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n+6*k^2 := Nat.minFac_dvd _
  have h6 : ¬ p ∣ 6 := by
    intro h
    have hpn := (Nat.dvd_add_left (dvd_mul_of_dvd_left h (k^2))).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq hp hn).mp hpn
    have := Nat.le_of_dvd (by decide : 0 < 6) h
    omega
  have hcop : ¬ p ∣ 6*n := by
    intro h
    have hpn := (hp.dvd_mul.mp h).resolve_left h6
    have he := (Nat.prime_dvd_prime_iff_eq hp hn).mp hpn
    have hd' := (Nat.dvd_add_right hpn).mp hd
    have hpk : p ∣ k := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd').resolve_left h6)
    have := Nat.le_of_dvd hk hpk
    have hnk : n^2 ≤ k^2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hlt : p < n+6 := by
    by_contra! h
    have hu : p^2 ≤ n+6*k^2 := Nat.minFac_sq_le_self (by omega) hc
    have hlow := Nat.pow_le_pow_left h 2
    nlinarith
  refine ⟨p,hp,hcop,hlt,6*(k:ℤ),?_⟩
  have hd' : (p:ℤ) ∣ (n:ℤ)+6*k^2 := by exact_mod_cast hd
  rw [show (6*(k:ℤ))^2+6*n = 6*((n:ℤ)+6*k^2) by ring]
  exact dvd_mul_of_dvd_right hd' _

/-- In the prime branch, a failure forces a long run of prime values. -/
theorem prime_run
    (bound : ∀ n p : ℕ, n.Prime → 6 ≤ n → ∀ t e : ℤ, e ≠ 0 →
      (p : ℤ)^2 = t^2 + 24*n*e^2 → n + 6 ≤ p)
    (n : ℕ) (hn : n.Prime) (hn13 : 13 < n) (hr : n%3=1)
    (X Y : ℤ) (he : (n:ℤ)=X^2+X*Y+Y^2) (hbad : ¬ Attainable n)
    (k : ℕ) (hk : 0 < k) (hl : 6*k^2 ≤ n^2) : (n+6*k^2).Prime := by
  have hcop : Nat.Coprime 6 n := by
    apply Nat.coprime_comm.mp
    apply hn.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    omega
  have hsix : Squarefree (6 : ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨Nat.prime_two.prime.squarefree, Nat.prime_three.prime.squarefree⟩
  have hsf := (Nat.squarefree_mul hcop).mpr ⟨hsix, hn.prime.squarefree⟩
  by_contra hc
  obtain ⟨p,hp,hd,hlt,s,hs⟩ := polynomial n hn hn13 k hk hl hc
  obtain ⟨t,e,he0,h⟩ := split_prime n p hr hsf hbad X Y he hp hd s hs
  exact hlt.not_ge (bound n p hn (by omega) t e he0 h)

end PrimeTurn

namespace OMA.R_oeis_a036559_R1_H2_R1_H1_R1_H1_R1

/-- The polynomial takes a composite value in the specified range. -/
def H1 : Prop := ∀ n : ℕ, n.Prime → 13 < n → n % 3 = 1 →
  ∃ k : ℕ, 0 < k ∧ 6*k^2 ≤ n^2 ∧ ¬ (n + 6*k^2).Prime

/-- A lower bound for a nontrivial representation of a square. -/
def H2 : Prop := ∀ n p : ℕ, n.Prime → 6 ≤ n → ∀ t e : ℤ, e ≠ 0 →
  (p : ℤ)^2 = t^2 + 24*n*e^2 → n + 6 ≤ p

theorem main : H1 → H2 → OMA.R_oeis_a036559_R1_H2_R1_H1_R1.H1 := by
  intro composite bound n hn _ hr h1 h7 h13 _ _ hxy
  have hlarge : 13 < n := by
    have := hn.eq_two_or_odd
    omega
  obtain ⟨x, y, he⟩ := hxy
  obtain ⟨k, hk, hl, hc⟩ := composite n hn hlarge hr
  by_contra bad
  exact hc (PrimeTurn.prime_run bound n hn hlarge hr x y he bad k hk hl)

end OMA.R_oeis_a036559_R1_H2_R1_H1_R1_H1_R1
