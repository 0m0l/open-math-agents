import OMAStatements.S_oeis_a275301

/-!
# Two representations in the cube-restricted form of OEIS A275301

Credit to Zhi-Wei Sun for the conjecture, to @JeremyDevs for the statement,
and to the project proof cited in the reduction section for the starting
point of the reduction. Solver account @s-d-h.

Write t = k³. The identity 5(x²+y²) = (x+2y)² + (2x-y)² suggests
representing 5n-t² by u²+5z²+10w². For a unit k modulo 5 this is always
possible, and 4n ≤ t² ≤ 5n suffices for nonnegative x,y after choosing
the sign of u. A second construction applies when 5 divides k and n is
a unit, with the wider interval n ≤ t² ≤ 5n. Both constructions use
the same reduction of positive ternary forms of determinant ten with
a specified vector in the radical modulo 5.

Beyond 100⁶/5 these intervals supply two distinct roots k. For smaller
inputs the interval argument still covers most values. On the remaining
ranges we encode sets of values z²+2w² as bit masks and translate them by
x²+y². The generator of candidate y values uses a rough square root.
The proof only needs that a hit is valid. Coverage of the intervals and
the individual masks is checked by kernel reduction. Below 2576 we count
distinct triples (k,y,w) to include solutions with the same k.

Related background on the ternary form is in Blackwell et al.,
arXiv:1508.02694, §3.6. The proof of regularity is included here.
-/

/-! ## Some identities for integral ternary forms -/

/-! A congruence-restricted ternary representation theorem. -/
namespace FiveTen

def Valid (m : ℤ) := m%5 = 1 ∨ m%5 = 4
def Rep (q : ℤ) := ∃ r s t : ℤ, q = r^2 + 2*s^2 + 5*t^2

theorem sq5 (z : ℤ) : z^2%5 = 0 ∨ z^2%5 = 1 ∨ z^2%5 = 4 := by
  rw [sq, Int.mul_emod]
  have : z%5 = 0 ∨ z%5 = 1 ∨ z%5 = 2 ∨ z%5 = 3 ∨ z%5 = 4 := by omega
  rcases this with h|h|h|h|h <;> rw [h] <;> decide

theorem dvd5sq {z : ℤ} (h : z^2%5 = 0) : ∃ k : ℤ, z = 5*k := by
  have : (5 : ℤ) ∣ z^2 := Int.dvd_of_emod_eq_zero h
  exact (show Prime (5 : ℤ) by norm_num).dvd_of_dvd_pow this

/-- Three index-two sublattices of the even form cover the lattice. -/
theorem evenRep (x y z : ℤ) :
    Rep (2*x^2 + 2*y^2 + 4*z^2 + 2*x*y + 2*x*z) := by
  by_cases h : x%2 = 0
  · obtain ⟨u,rfl⟩ : ∃ u, x=2*u := ⟨x/2,by omega⟩
    exact ⟨u+2*z,u+y,u,by ring⟩
  by_cases h' : (y+z)%2 = 0
  · obtain ⟨u,rfl⟩ : ∃ u, y=2*u-z := ⟨(y+z)/2,by omega⟩
    exact ⟨u+z,x+u,u-z,by ring⟩
  obtain ⟨u,rfl⟩ : ∃ u, x=2*u-y-z := ⟨(x+y+z)/2,by omega⟩
  exact ⟨u-2*z,u-y,u,by ring⟩

theorem even' (q X U z : ℤ) (h : 6*q=3*X^2+U^2+20*z^2)
    (hz : (U+z)%3=0) : Rep q := by
  obtain ⟨y,hy⟩ : ∃ y, U = 3*y-z := ⟨(U+z)/3,by omega⟩
  subst U
  have hp : (X-y-z)%2 = 0 := by
    have d (b : ℤ) : b^2%2 = b%2 := by
      rw [sq,Int.mul_emod]
      rcases show b%2=0 ∨ b%2=1 from by omega with g|g <;> rw [g] <;> decide
    have h' : 2*q=X^2+3*y^2-2*y*z+7*z^2 := by linarith only [h]
    have := d X
    have := d y
    have := d z
    rw [mul_assoc 2 y z] at h'
    omega
  obtain ⟨x,hx⟩ : ∃ x, X = 2*x+y+z := ⟨(X-y-z)/2, by omega⟩
  subst X
  have he : q=2*x^2 + 2*y^2 + 4*z^2 + 2*x*y + 2*x*z := by linarith only [h]
  rw [he]; exact evenRep x y z

theorem even (q X U z : ℤ) (h : 6*q=3*X^2+U^2+20*z^2) : Rep q := by
  have hd : (3:ℤ) ∣ (U+z)*(U-z) :=
    ⟨2*q-X^2-7*z^2,by linear_combination -h⟩
  rcases (show Prime (3 : ℤ) by norm_num).dvd_mul.mp hd with g|g
  · exact even' q X U z h (Int.emod_eq_zero_of_dvd g)
  exact even' q X U (-z) (by simpa using h) (Int.emod_eq_zero_of_dvd g)

/-- The vector being represented is in the radical modulo five. -/
theorem reduced_value (m a A X U z : ℤ) (hm : Valid m)
    (h : a*A*(5*m)=A*X^2+U^2+10*a*z^2)
    (hx : 5 ∣ X) (hu : 5 ∣ U)
    (ha : 0<a) (hA : 0<A) (h1 : 3*a^2 ≤ 4*A) (h2 : 3*A^2 ≤ 40*a)
    (hd : ∃ d e : ℤ, A*e = 10*a+d^2) (q r s t : ℤ)
    (hq : a*A*q=A*r^2+s^2+10*a*t^2) : Rep q := by
  have ha' : a ≤ 2 := by
    by_contra! hc
    have hb : 9*a ≤ 4*A := by nlinarith
    have h3 : 81*a^2 ≤ 16*A^2 := by nlinarith
    nlinarith
  have hA' : A ≤ 5 := by nlinarith
  have hh : A=2 ∨ A=3 ∨ A=5 := by
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨u,rfl⟩ := hu
    have h0 : a*(A*m-2*z^2)=5*(A*x^2+u^2) := by linarith only [h]
    have hz := sq5 z
    unfold Valid at hm
    interval_cases a <;> interval_cases A <;> norm_num at h0 <;> omega
  rcases hh with htwo|hthree|hfive
  · subst A
    have : a=1 := by nlinarith
    subst a
    have he : s%2=0 := by
      have hv : s^2%2=0 := by norm_num at hq; omega
      rw [sq,Int.mul_emod] at hv
      rcases show s%2=0 ∨ s%2=1 from by omega with g|g
      · exact g
      rw [g] at hv; contradiction
    obtain ⟨v,rfl⟩ : ∃ v, s=2*v := ⟨s/2,by omega⟩
    exact ⟨r,v,t,by linarith only [hq]⟩
  · subst A
    obtain ⟨d,e,hd⟩ := hd
    have h3 : d^2%3=0 ∨ d^2%3=1 := by
      rw [sq,Int.mul_emod]
      rcases show d%3=0 ∨ d%3=1 ∨ d%3=2 from by omega with g|g|g <;> rw [g] <;> decide
    have : a=2 := by omega
    subst a
    exact even _ r s t (by linarith only [hq])
  · subst A
    have : a=2 := by nlinarith
    subst a
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨u,rfl⟩ := hu
    have h0 : 10*m=25*x^2+5*u^2+4*z^2 := by linarith only [h]
    obtain ⟨v,rfl⟩ := dvd5sq (z:=z) (by omega)
    have h1' : 2*m=5*x^2+u^2+20*v^2 := by linarith only [h0]
    have := sq5 u
    unfold Valid at hm
    omega

/-! ## Reduction with a marked vector -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a003679.R2.H1.lean#L36-L252 (via LTS Wiki)
/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every suitable radical vector gives a representation. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z m : ℤ, Valid m → Q a b c d e f x y z = 5*m →
  5 ∣ a*x+f*y+e*z → 5 ∣ f*x+b*y+d*z → 5 ∣ e*x+d*y+c*z → ∀ i j k : ℤ, Rep (Q a b c d e f i j k)

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant ten, adapting the determinant-one proof cited above. -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 10 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z m hm h hx hy hz r s t
      have e0 : Q a b c d e f r s t = Q (b+2*k*f+k^2*a) a c e (d+k*e) (f+k*a) s (r-k*s) t := by unfold Q; ring
      rw [e0]
      apply key y (x - k * y) z m hm
      · rw [← h]; unfold Q; ring
      · have he : (b+2*k*f+k^2*a)*y + (f+k*a)*(x-k*y)+(d+k*e)*z = (f*x+b*y+d*z)+k*(a*x+f*y+e*z) := by ring
        rw [he]; exact dvd_add hy (dvd_mul_of_dvd_right hx k)
      · convert hx using 1; ring
      · convert hz using 1; ring
    · by_cases h2 : 40 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = 10*a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z m hm h hx hy hz r s t
        have e0 : Q a b c d e f r s t = Q a (c+2*k*d+k^2*b) b (d+k*b) f (e+k*f) r t (s-k*t) := by unfold Q; ring
        rw [e0]
        apply key x z (y - k * z) m hm
        · rw [← h]; unfold Q; ring
        · convert hx using 1; ring
        · have he : (e+k*f)*x + (c+2*k*d+k^2*b)*z+(d+k*b)*(y-k*z) = (e*x+d*y+c*z)+k*(f*x+b*y+d*z) := by ring
          rw [he]; exact dvd_add hz (dvd_mul_of_dvd_right hy k)
        · convert hy using 1; ring
      · intro x y z m hm h hx hy _ r s t
        apply reduced_value m a (a*b-f^2) (a*x+f*y+e*z)
          (a*(f*x+b*y+d*z)-f*(a*x+f*y+e*z)) z hm _ hx
          (dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _))
          ha hA (by omega) (by omega) _
          _ (a*r+f*s+e*t) (a*(f*r+b*s+d*t)-f*(a*r+f*s+e*t)) t
        · unfold Q
          linear_combination (a*t^2)*hdet
        · rw [← h]
          unfold Q
          linear_combination (a*z^2) * hdet
        · refine ⟨a*d-e*f,a*c-e^2,?_⟩
          linear_combination a * hdet

/-! ## Reciprocity for the first choice of prime -/

open scoped NumberTheorySymbols
open ZMod

/-- In the progression q = -5 mod 8m, reciprocity collapses to a single
Jacobi symbol at five. This includes all even values of m. -/
theorem switch (q : ℕ) (hq : q % 8 = 3) :
    ∀ m : ℕ, 0 < m → m ∣ q + 5 → J((m : ℤ) | q) = J((m : ℤ) | 5) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hd
    have hq2 : q%2 = 1 := by omega
    have ho := Nat.odd_iff.mpr hq2
    have h5 : Odd (5:ℕ) := Nat.odd_iff.mpr rfl
    by_cases he : m%2 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 2*k := ⟨m/2,by omega⟩
      have hd' := dvd_trans (show k ∣ m from ⟨2,by rw [hk,Nat.mul_comm]⟩) hd
      have hs := ih k (by omega) (by omega) hd'
      rw [hk, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.mul_left, hs,
        jacobiSym.at_two ho, jacobiSym.at_two h5, χ₈_nat_eq_if_mod_eight, χ₈_nat_eq_if_mod_eight]
      simp [hq,hq2]
    have hm2 : m%2 = 1 := by omega
    have hm' := Nat.odd_iff.mpr hm2
    have hh : J((q : ℤ) | m) = J(-5 | m) := by
      apply jacobiSym.mod_left'
      apply Int.ModEq.eq
      apply Int.modEq_iff_dvd.mpr
      have : (m : ℤ) ∣ ((q+5:ℕ):ℤ) := Int.natCast_dvd_natCast.mpr hd
      push_cast at this
      rw [show -(5:ℤ) - q = -(q+5:ℤ) by ring]
      exact dvd_neg.mpr this
    have h0 := jacobiSym.quadratic_reciprocity_if (a:=m) (b:=q) hm2 hq2
    have h1 := jacobiSym.quadratic_reciprocity_one_mod_four (a:=5) (by decide) hm'
    norm_num only [Nat.cast_ofNat] at h1
    rw [jacobiSym.neg _ hm', h1] at hh
    rcases show m%4=1 ∨ m%4=3 from by omega with h|h
    · rw [χ₄_nat_one_mod_four h] at hh
      simp [h] at h0; linarith
    · rw [χ₄_nat_three_mod_four h] at hh
      simp [h,show q%4=3 by omega] at h0; linarith

theorem residue (q m : ℕ) (hq : q%8=3) (hm : 0 < m) (hd : m ∣ q+5) (hr : Valid m) :
    J((-2:ℤ) * m | q) = 1 := by
  have hq2 : q%2 = 1 := by omega
  rw [jacobiSym.mul_left, jacobiSym.at_neg_two (Nat.odd_iff.mpr hq2), χ₈'_nat_eq_if_mod_eight,
      switch q hq m hm hd, jacobiSym.mod_left]
  unfold Valid at hr
  rcases hr with h|h <;> norm_num [hq, hq2, h]

/-! ## Regularity at the two square residues -/

/-- The auxiliary prime yields the last two coefficients of the form. -/
theorem aux (m : ℕ) (hm : 0 < m) (hr : Valid m) :
    ∃ b h c : ℤ, 0 < (m:ℤ)*b-5 ∧ ((m:ℤ)*b-5)*c = 2 + m*h^2 := by
  have hc : Nat.Coprime (8*m-5) (8*m) := by
    have hp : Nat.Coprime 5 (8*m) := by
      rw [Nat.coprime_mul_iff_right]
      refine ⟨by decide, (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr ?_⟩
      unfold Valid at hr; omega
    exact (Nat.coprime_self_sub_left (by omega : 5 ≤ 8*m)).mpr hp
  obtain ⟨p, hpm, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq m (q:=8*m) (by omega) hc
  have h1 : p%(8*m)=8*m-5 := by rw [hmod,Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (8*m)
  rw [h1] at h2
  let b := 8*(p/(8*m)+1)
  have hb : p+5=m*b := by unfold b; nlinarith [Nat.sub_add_cancel (show 5 ≤ 8*m by omega)]
  have hp8 : p%8=3 := by rw [mul_assoc] at h2; omega
  have hj := residue p m hp8 hm ⟨b,hb⟩ hr
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : (m:ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff m p).mp he
    exact (Nat.not_le.mpr hpm) (Nat.le_of_dvd hm hd)
  obtain ⟨r,hr'⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
  push_cast at hr'
  obtain ⟨h,hh⟩ := ZMod.intCast_surjective (r/(m:ZMod p))
  have hc : (((2 + (m:ℤ)*h^2:ℤ) : ZMod p)) = 0 := by
    push_cast
    rw [hh]
    field_simp
    linear_combination -hr'
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  have he : (m:ℤ)*b-5 = p := by
    have : (p:ℤ)+5=(m:ℤ)*b := by exact_mod_cast hb
    omega
  exact ⟨b,h,c,by rw [he]; omega,by rw [he]; exact hc.symm⟩

/-- Every natural number congruent to ±1 modulo five has the required representation. -/
theorem regular (m : ℕ) (hr : Valid m) :
    ∃ u z w : ℤ, (m : ℤ) = u^2+5*z^2+10*w^2 := by
  have hm : 0 < m := by unfold Valid at hr; omega
  obtain ⟨b,h,c,hb,hc⟩ := aux m hm hr
  have key := red _ (5*m) b c h 0 5 (by positivity) (by linarith)
    (by linear_combination 5*hc) (le_refl _)
  have hv := key 1 0 0 m hr (by simp [Q]) (by simp) (by simp) (by simp) 1 0 0
  simp [Q] at hv
  obtain ⟨x,y,u,he⟩ := hv
  have hx := sq5 x
  have hy := sq5 y
  obtain ⟨z,rfl⟩ := dvd5sq (z:=x) (by omega)
  obtain ⟨w,rfl⟩ := dvd5sq (z:=y) (by omega)
  exact ⟨u,z,w,by linarith only [he]⟩

/-! ## The second choice of prime and representation of units -/

theorem unit_switch (q : ℕ) (hq : q % 8 = 7) :
    ∀ m : ℕ, 0 < m → m ∣ q + 1 → J((m : ℤ) | q) = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hd
    have hq2 : q%2 = 1 := by omega
    have ho := Nat.odd_iff.mpr hq2
    by_cases he : m%2 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 2*k := ⟨m/2,by omega⟩
      have hd' := dvd_trans (show k ∣ m from ⟨2,by rw [hk,Nat.mul_comm]⟩) hd
      have hs := ih k (by omega) (by omega) hd'
      rw [hk, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, hs,
        jacobiSym.at_two ho, χ₈_nat_eq_if_mod_eight]
      simp [hq,hq2]
    have hm2 : m%2 = 1 := by omega
    have hm' := Nat.odd_iff.mpr hm2
    have hh : J((q : ℤ) | m) = J(-1 | m) := by
      apply jacobiSym.mod_left'
      apply Int.ModEq.eq
      apply Int.modEq_iff_dvd.mpr
      have : (m : ℤ) ∣ ((q+1:ℕ):ℤ) := Int.natCast_dvd_natCast.mpr hd
      push_cast at this
      rw [show -(1:ℤ) - q = -(q+1:ℤ) by ring]
      exact dvd_neg.mpr this
    have h0 := jacobiSym.quadratic_reciprocity_if (a:=m) (b:=q) hm2 hq2
    rw [jacobiSym.at_neg_one hm'] at hh
    rcases show m%4=1 ∨ m%4=3 from by omega with h|h
    · rw [χ₄_nat_one_mod_four h] at hh
      simp [h] at h0; linarith
    · rw [χ₄_nat_three_mod_four h] at hh
      simp [h,show q%4=3 by omega] at h0; linarith

theorem unit_residue (q m : ℕ) (hq : q%8=7) (hm : 0 < m) (hd : m ∣ q+1)
    (hr : q%5=2 ∨ q%5=3) : J((-10:ℤ) * m | q) = 1 := by
  have hq2 : q%2=1 := by omega
  have hq' := Nat.odd_iff.mpr hq2
  have h1 := jacobiSym.quadratic_reciprocity_one_mod_four (a:=5) (by decide) hq'
  norm_num only [Nat.cast_ofNat] at h1
  rw [show -(10:ℤ) = (-2)*5 by decide, jacobiSym.mul_left, unit_switch q hq m hm hd,
    jacobiSym.mul_left, jacobiSym.at_neg_two hq', χ₈'_nat_eq_if_mod_eight, h1, jacobiSym.mod_left]
  have hc : (q:ℤ)%5=2 ∨ (q:ℤ)%5=3 := by omega
  rcases hc with h|h <;> norm_num [hq,hq2,h]

theorem unit_prime (m : ℕ) (hm : 0 < m) (hr : m%5 ≠ 0) :
    ∃ p : ℕ, m < p ∧ p.Prime ∧ p%8=7 ∧ (p%5=2 ∨ p%5=3) ∧ m ∣ p+1 := by
  obtain ⟨r, h1,h2,h3⟩ : ∃ r : ℕ, r < 40*m ∧ (r%5=2 ∨ r%5=3) ∧ 8*m ∣ r+1 := by
    rcases show m%5=1 ∨ m%5=2 ∨ m%5=3 ∨ m%5=4 by omega with h|h|h|h
    · exact ⟨8*m-1,by omega,by omega,1,by omega⟩
    · exact ⟨24*m-1,by omega,by omega,3,by omega⟩
    · exact ⟨8*m-1,by omega,by omega,1,by omega⟩
    · exact ⟨16*m-1,by omega,by omega,2,by omega⟩
  have hc : Nat.Coprime r (40*m) := by
    rw [show 40*m=5*(8*m) by omega,Nat.coprime_mul_iff_right]
    constructor
    · exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (by omega)).symm
    · obtain ⟨s,hs⟩ := h3
      apply Nat.isCoprime_iff_coprime.mp
      refine ⟨-1,s,?_⟩
      have hh : (r:ℤ)+1=8*m*s := by exact_mod_cast hs
      push_cast
      linarith
  obtain ⟨p,hpm,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq m (q:=40*m) (by omega) hc
  have h4 : p%(40*m)=r := by rw [hmod,Nat.mod_eq_of_lt h1]
  have h5 := Nat.div_add_mod p (40*m)
  rw [h4,mul_assoc] at h5
  obtain ⟨s,hs⟩ := h3
  rw [mul_assoc] at hs
  exact ⟨p,hpm,hp,by omega,by omega,40*(p/(40*m))+8*s,by nlinarith⟩

theorem unit_regular (m : ℕ) (hr : m%5 ≠ 0) : Rep m := by
  have hm : 0 < m := by omega
  obtain ⟨p,hpm,hp,h8,h5,hd⟩ := unit_prime m hm hr
  have hj := unit_residue p m h8 hm hd h5
  obtain ⟨b,hb⟩ := hd
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : (m:ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff m p).mp he
    exact (Nat.not_le.mpr hpm) (Nat.le_of_dvd hm hd)
  obtain ⟨r,hr'⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
  push_cast at hr'
  obtain ⟨h,hh⟩ := ZMod.intCast_surjective (r/(m:ZMod p))
  have hc : (((10 + (m:ℤ)*h^2:ℤ) : ZMod p)) = 0 := by
    push_cast
    rw [hh]
    field_simp
    linear_combination -hr'
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  have hb' : (m:ℤ)*b=p+1 := by exact_mod_cast hb.symm
  have h1 : (-h) + b*((m:ℤ)*h) + h*(-p) = 0 := by linear_combination h*hb'
  have h2 : h*((m:ℤ)*h) + c*(-p) = -10 := by linear_combination hc
  have key := red _ m b c h 0 1 (by positivity) (by linarith)
    (by linear_combination c*hb' - hc) (le_refl _)
  have hv := key (-h) (m*h) (-p) (2*p) (by unfold Valid; omega)
    (by unfold Q; linear_combination ((m:ℤ)*h)*h1 - (p:ℤ)*h2)
    (by ring_nf; simp) (by rw [one_mul,h1]; simp) (by rw [zero_mul,zero_add,h2]; decide) 1 0 0
  simpa [Q] using hv

/-! ## Bit masks for the binary form in residue classes modulo five -/

def band (f : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun i b => b ||| f i) n
def block (n : Nat) := (1 <<< n) - (1:Nat)
def squareAt (d i : Nat) := (5*i+d)*(5*i+d)
def zs (u a : Nat) := band (fun i => 1 <<< (squareAt a i/5)) u
def allZ (u a : Nat) :=
  if a == 0 then zs u a else zs u a ||| zs u (5-a)
def zw (u v a b : Nat) :=
  let m := allZ u a
  let p := a*a%5
  band (fun i => m <<< ((p + 2*squareAt b i)/5)) v
def pairZW (u v a b : Nat) :=
  if b == 0 then zw u v a b else zw u v a b ||| zw u v a (5-b)
def byRem (u v r : Nat) : Nat :=
  if r == 1 then pairZW u v 1 0 ||| pairZW u v 2 1
  else if r == 2 then pairZW u v 0 1 ||| pairZW u v 2 2
  else if r == 3 then pairZW u v 0 2 ||| pairZW u v 1 1
  else if r == 4 then pairZW u v 2 0 ||| pairZW u v 1 2
  else 0

/-! ## Translating masks to test candidates -/

def raw (u v : Nat) :=
  let m := band (fun i => 1 <<< (i*i)) u
  band (fun i => m <<< (2*i*i)) v

/-- A guess for the lower endpoint of the useful y range. Only verified hits are used. -/
def root (x : Nat) : Nat :=
  Nat.rec 300000 (fun _ y => (y+x/y)/2) 8

def align (t b mid : Nat) :=
  if Nat.ble mid b then t >>> (b-mid) else t <<< (mid-b)

def oneY (s u v base mid t y : Nat) : Nat :=
  let x := t-2*y
  let p := x*x+y*y
  if Nat.ble (2*y) t && Nat.ble p base then
    let d := base-p
    if s == 1 then align (raw u v) d mid
    else align (byRem u v (d%5)) (d/5) mid
  else 0

def oneK (s u v base mid j k : Nat) : Nat :=
  let t := k*k*k
  let a := (2*t+4-root (5*base-t*t))/5
  if s == 5 && k%5 == 0 then 0
  else band (fun i => oneY s u v base mid t (a+i)) j

def twice (f : Nat → Nat) (n : Nat) : Nat × Nat :=
  Nat.rec (0,0) (fun i q => (q.1 ||| f i, q.2 ||| (q.1 &&& f i))) n

def chunk (s u v start mid j k num auto : Nat) : Nat :=
  let f := fun i => oneK s u v (start+s*mid) mid j (k+i)
  if auto == 0 then (twice f num).2 else band f num

def ok (s u v start mid j k num auto width count : Nat) : Bool :=
  Nat.rec true (fun i r =>
    let a := chunk s u v (start+s*(i*width)) mid j k num auto
    r && ((a &&& block width) == block width)) count

/-! ## From integer representations to natural ones -/

def Sol (n k : ℕ) : Prop :=
  ∃ x y z w : ℕ, x+2*y=k^3 ∧ x^2+y^2+z^2+2*w^2=n

def Two (n : ℕ) : Prop := ∃ k l : ℕ, k ≠ l ∧ Sol n k ∧ Sol n l

theorem from_int {n k : ℕ} (x y z w : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : x+2*y=(k:ℤ)^3) (hn : x^2+y^2+z^2+2*w^2=n) : Sol n k := by
  refine ⟨x.toNat,y.toNat,z.natAbs,w.natAbs,?_,?_⟩
  · zify
    rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
    exact ht
  · zify
    rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, sq_abs, sq_abs]
    exact hn

theorem orient (u t : ℤ) (h : (u^2+t^2)%5=0) :
    ∃ v : ℤ, v^2=u^2 ∧ (2*t-v)%5=0 := by
  have hp : (5:ℤ) ∣ (2*t-u)*(2*t+u) := by
    have h1 := Int.dvd_of_emod_eq_zero h
    rw [show (2*t-u)*(2*t+u) = 5*t^2-(u^2+t^2) by ring]
    exact dvd_sub (dvd_mul_right _ _) h1
  rcases (show Prime (5:ℤ) by norm_num).dvd_or_dvd hp with h|h
  · exact ⟨u,rfl,Int.emod_eq_zero_of_dvd h⟩
  · exact ⟨-u,neg_sq u,by rw [sub_neg_eq_add]; exact Int.emod_eq_zero_of_dvd h⟩

theorem sixth (k : ℕ) (h : k%5 ≠ 0) : k^6%5 = 1 ∨ k^6%5 = 4 := by
  rw [Nat.pow_mod]
  rcases show k%5=1 ∨ k%5=2 ∨ k%5=3 ∨ k%5=4 by omega with h|h|h|h <;> rw [h] <;> decide

theorem narrow (n k : ℕ) (hk : k%5 ≠ 0) (hl : 4*n ≤ k^6) (hh : k^6 ≤ 5*n) :
    Sol n k := by
  have h := sixth k hk
  obtain ⟨u,z,w,he⟩ := regular (5*n-k^6) (by unfold Valid; omega)
  rw [Nat.cast_sub hh] at he
  push_cast at he
  let t := (k:ℤ)^3
  have ht : t^2=(k:ℤ)^6 := by unfold t; ring
  have he' : u^2+t^2=5*((n:ℤ)-z^2-2*w^2) := by linarith only [he,ht]
  obtain ⟨v,hv,hd⟩ := orient u t (by rw [he']; omega)
  have hl' : 4*(n:ℤ) ≤ (k:ℤ)^6 := by exact_mod_cast hl
  have h2 : 4*v^2 ≤ t^2 := by linarith only [he,ht,hl',hv,sq_nonneg z,sq_nonneg w]
  have ht0 : 0 ≤ t := by unfold t; positivity
  have h3 : -t ≤ 2*v ∧ 2*v ≤ t := by
    constructor
    · by_contra! hlt; nlinarith
    · by_contra! hlt; nlinarith
  obtain ⟨y,hy⟩ : ∃ y : ℤ, 2*t-v=5*y := ⟨(2*t-v)/5,by omega⟩
  refine from_int (t-2*y) y z w (by omega) (by omega) (show t-2*y+2*y=t by ring) ?_
  rw [show v=2*t-5*y by omega] at hv
  linarith only [hv,he']

theorem wide (n k : ℕ) (hn : n%5 ≠ 0) (hk : k%5 = 0) (hl : n ≤ k^6) (hh : k^6 ≤ 5*n) :
    Sol n k := by
  have h : k^3%5=0 := by rw [Nat.pow_mod,hk]
  obtain ⟨a,ha⟩ : ∃ a : ℕ, k^3=5*a := ⟨k^3/5,by omega⟩
  have ht : k^6=25*a^2 := by rw [show k^6=(k^3)^2 by ring,ha]; ring
  have h1 : 5*a^2 ≤ n := by omega
  obtain ⟨z,w,c,he⟩ := unit_regular (n-5*a^2) (by omega)
  rw [Nat.cast_sub h1] at he
  push_cast at he
  have hl' : (n:ℤ) ≤ 25*(a:ℤ)^2 := by exact_mod_cast (show n ≤ 25*a^2 by omega)
  have hab : |c| ≤ 2*(a:ℤ) := by
    by_contra! hlt
    nlinarith [sq_abs c,sq_nonneg z,sq_nonneg w]
  have ht' : (k:ℤ)^3=5*(a:ℤ) := by exact_mod_cast ha
  refine from_int (a+2*|c|) (2*a-|c|) z w (by positivity) (by linarith) (by linarith) ?_
  linarith only [he,sq_abs c]

/-! ## Two roots in the unbounded range -/

theorem sixth_gap (r : ℕ) : 4*(101+r)^6 ≤ 5*(98+r)^6 := by
  have e : 5*(98+r)^6 = 4*(101+r)^6 +
      (183131301916*r^0+18933827016*r^1+674137140*r^2+11695120*r^3+108240*r^4+516*r^5+1*r^6) := by ring
  rw [e]
  exact Nat.le_add_right _ _

theorem tail_two (n : ℕ) (hn : 200000000000 ≤ n) : Two n := by
  have hex : ∃ j : ℕ, 5*n < j^6 := by
    exact ⟨5*n+1,lt_of_lt_of_le (by omega : 5*n < 5*n+1)
      (by simpa using Nat.pow_le_pow_right (by omega : 5*n+1>0) (by decide : 1≤6))⟩
  have hj := Nat.find_spec hex
  have h100 : 100 < Nat.find hex := by
    by_contra! hle
    have h := Nat.pow_le_pow_left hle 6
    norm_num at h
    omega
  obtain ⟨r,hr⟩ : ∃ r : ℕ, Nat.find hex = 101+r := ⟨Nat.find hex-101,by omega⟩
  rw [hr] at hj
  have hj' : (100+r)^6 ≤ 5*n :=
    le_of_not_gt (Nat.find_min hex (show 100+r<Nat.find hex by omega))
  have hlow : 4*n ≤ (98+r)^6 := by have := sixth_gap r; omega
  have f (k : ℕ) (hk : k%5 ≠ 0) (h1 : 98+r ≤ k) (h2 : k ≤ 100+r) : Sol n k :=
    narrow n k hk (hlow.trans (Nat.pow_le_pow_left h1 6)) ((Nat.pow_le_pow_left h2 6).trans hj')
  by_cases ha : (98+r)%5 = 0
  · exact ⟨99+r,100+r,by omega,f _ (by omega) (by omega) (by omega),f _ (by omega) (by omega) (by omega)⟩
  by_cases hb : (99+r)%5 = 0
  · exact ⟨98+r,100+r,by omega,f _ ha (by omega) (by omega),f _ (by omega) (by omega) (by omega)⟩
  exact ⟨98+r,99+r,by omega,f _ ha (by omega) (by omega),f _ hb (by omega) (by omega)⟩

/-! ## Reading witnesses from the binary masks -/

theorem hit {f : ℕ → ℕ} {n j : ℕ} (h : (band f n).testBit j = true) :
    ∃ i < n, (f i).testBit j = true := by
  induction n with
  | zero => simp [band] at h
  | succ n ih =>
    change (band f n ||| f n).testBit j = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    · exact ⟨n,by omega,h⟩

theorem moved {s d i : ℕ} (h : (s <<< d).testBit i = true) :
    d ≤ i ∧ s.testBit (i-d) = true := by
  simpa only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] using h

theorem singleton_hit {i j : ℕ} (h : ((1:ℕ) <<< i).testBit j = true) : i = j := by
  obtain ⟨h1,h2⟩ := moved h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2
  omega

theorem square_rem (a i : ℕ) : squareAt a i % 5 = a*a%5 := by
  rw [show squareAt a i=5*(5*i*i+2*a*i)+a*a by unfold squareAt; ring]
  omega

theorem zs_hit {u a j : ℕ} (h : (zs u a).testBit j = true) :
    ∃ z : ℕ, z^2=5*j+a*a%5 := by
  obtain ⟨i,_,h⟩ := hit h
  have h1 := singleton_hit h
  have h2 := square_rem a i
  refine ⟨5*i+a,?_⟩
  rw [sq]
  change squareAt a i = _
  omega

theorem alt (a : ℕ) (ha : a ≤ 2) : (5-a)*(5-a)%5 = a*a%5 := by
  interval_cases a <;> decide

theorem allZ_hit {u a j : ℕ} (ha : a ≤ 2) (h : (allZ u a).testBit j = true) :
    ∃ z : ℕ, z^2=5*j+a*a%5 := by
  unfold allZ at h
  split at h
  · exact zs_hit h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · exact zs_hit h
  rw [← alt a ha]
  exact zs_hit h

def Bin (n : ℕ) := ∃ z w : ℕ, z^2+2*w^2=n

theorem zw_hit {u v a b j : ℕ} (ha : a ≤ 2) (h : (zw u v a b).testBit j = true) :
    Bin (5*j+(a*a%5+2*(b*b%5))%5) := by
  obtain ⟨i,_,h⟩ := hit h
  obtain ⟨hl,ht⟩ := moved h
  obtain ⟨z,hz⟩ := allZ_hit ha ht
  have hw := square_rem b i
  refine ⟨z,5*i+b,?_⟩
  rw [sq (5*i+b)]
  change z^2+2*squareAt b i = _
  omega

theorem pair_hit {u v a b j : ℕ} (ha : a ≤ 2) (hb : b ≤ 2)
    (h : (pairZW u v a b).testBit j = true) : Bin (5*j+(a*a%5+2*(b*b%5))%5) := by
  unfold pairZW at h
  split at h
  · exact zw_hit ha h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · exact zw_hit ha h
  rw [← alt b hb]
  exact zw_hit ha h

theorem byRem_hit {u v r j : ℕ} (h : (byRem u v r).testBit j = true) : Bin (5*j+r) := by
  simp only [byRem,beq_iff_eq] at h
  split_ifs at h with e e e e
  all_goals first
    | (subst r; rw [Nat.testBit_or,Bool.or_eq_true] at h
       rcases h with h|h <;> exact pair_hit (by decide) (by decide) h)
    | simp at h

theorem raw_hit {u v j : ℕ} (h : (raw u v).testBit j = true) : Bin j := by
  obtain ⟨w,_,h⟩ := hit h
  obtain ⟨hl,ht⟩ := moved h
  obtain ⟨z,_,hz⟩ := hit ht
  have e := singleton_hit hz
  refine ⟨z,w,?_⟩
  rw [sq,sq,← mul_assoc]
  omega

/-! ## Soundness of the coverage test -/

theorem align_hit {t b mid j : ℕ} (h : (align t b mid).testBit j = true) :
    ∃ i, t.testBit i = true ∧ i+mid=b+j := by
  unfold align at h
  split at h
  next hp =>
    rw [Nat.ble_eq] at hp
    rw [Nat.testBit_shiftRight] at h
    exact ⟨_,h,by omega⟩
  next hp =>
    rw [Nat.ble_eq] at hp
    obtain ⟨h1,h2⟩ := moved h
    exact ⟨_,h2,by omega⟩

theorem oneY_hit {s u v start mid k y j : ℕ} (hs : s=1 ∨ s=5)
    (h : (oneY s u v (start+s*mid) mid (k*k*k) y).testBit j = true) : Sol (start+s*j) k := by
  let t := k*k*k
  let x := t-2*y
  have ht : k^3=t := by unfold t; ring
  change (oneY s u v (start+s*mid) mid t y).testBit j = true at h
  simp only [oneY,Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at h
  split at h
  next hp =>
    obtain ⟨hy,hp⟩ := hp
    change x*x+y*y ≤ _ at hp
    have hb : ∃ z w : ℕ, x*x+y*y+z^2+2*w^2=start+s*j := by
      rcases hs with rfl|rfl
      · rw [if_pos rfl] at h
        obtain ⟨i,hi,e⟩ := align_hit h
        obtain ⟨z,w,he⟩ := raw_hit hi
        exact ⟨z,w,by dsimp [x] at hp ⊢; omega⟩
      · rw [if_neg (by decide : ¬(5:ℕ)=1)] at h
        obtain ⟨i,hi,e⟩ := align_hit h
        obtain ⟨z,w,he⟩ := byRem_hit hi
        exact ⟨z,w,by dsimp [x] at hp ⊢; omega⟩
    obtain ⟨z,w,he⟩ := hb
    exact ⟨x,y,z,w,by unfold x; omega,by rw [sq x,sq y]; exact he⟩
  next => simp at h

theorem oneK_hit {s u v start mid j k i : ℕ} (hs : s=1 ∨ s=5)
    (h : (oneK s u v (start+s*mid) mid j k).testBit i = true) : Sol (start+s*i) k := by
  simp only [oneK] at h
  split at h
  · simp at h
  obtain ⟨_,_,h⟩ := hit h
  exact oneY_hit hs h

theorem twice_fst (f : ℕ → ℕ) (n : ℕ) : (twice f n).1 = band f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (twice f n).1 ||| f n = band f n ||| f n
    rw [ih]

theorem twice_hit {f : ℕ → ℕ} {n j : ℕ} (h : (twice f n).2.testBit j = true) :
    ∃ a b, a < b ∧ b < n ∧ (f a).testBit j = true ∧ (f b).testBit j = true := by
  induction n with
  | zero => simp [twice] at h
  | succ n ih =>
    change ((twice f n).2 ||| ((twice f n).1 &&& f n)).testBit j = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,twice_fst] at h
    rcases h with h|⟨h1,h2⟩
    · obtain ⟨a,b,h1,h2,h3,h4⟩ := ih h
      exact ⟨a,b,h1,by omega,h3,h4⟩
    · obtain ⟨a,ha,e⟩ := hit h1
      exact ⟨a,n,ha,by omega,e,h2⟩

theorem chunk_hit {s u v start mid j k num auto i : ℕ} (hs : s=1 ∨ s=5)
    (ha : auto ≠ 0 → k+num ≤ auto ∧ Sol (start+s*i) auto)
    (h : (chunk s u v start mid j k num auto).testBit i = true) : Two (start+s*i) := by
  simp only [chunk,beq_iff_eq] at h
  split at h
  · obtain ⟨a,b,hab,_,h1,h2⟩ := twice_hit h
    exact ⟨k+a,k+b,by omega,oneK_hit hs h1,oneK_hit hs h2⟩
  next h0 =>
    obtain ⟨a,ha',h1⟩ := hit h
    obtain ⟨hl,he⟩ := ha h0
    exact ⟨k+a,auto,by omega,oneK_hit hs h1,he⟩

theorem ok_at {s u v start mid j k num auto width count t : ℕ}
    (h : ok s u v start mid j k num auto width count = true) (ht : t < count) :
    chunk s u v (start+s*(t*width)) mid j k num auto &&& block width = block width := by
  induction count with
  | zero => omega
  | succ n ih =>
    change (ok s u v start mid j k num auto width n &&
      ((chunk s u v (start+s*(n*width)) mid j k num auto &&& block width) == block width)) = true at h
    rw [Bool.and_eq_true,beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt|rfl
    · exact ih h.1 hlt
    · exact h.2

theorem ok_hit {s u v start mid j k num auto width count d : ℕ}
    (hs : s=1 ∨ s=5) (h : ok s u v start mid j k num auto width count = true)
    (hd : d < count*width) (ha : auto ≠ 0 → k+num ≤ auto ∧ Sol (start+s*d) auto) :
    Two (start+s*d) := by
  have hw : 0 < width := Nat.pos_of_mul_pos_left (Nat.zero_le d |>.trans_lt hd)
  have ht : d/width < count := (Nat.div_lt_iff_lt_mul hw).mpr hd
  have hi := Nat.mod_lt d hw
  have h1 := congrArg (fun x : ℕ => x.testBit (d%width)) (ok_at h ht)
  have hb : (block width).testBit (d%width) = true := by
    rw [block,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hi
  rw [Nat.testBit_and,hb,Bool.and_true] at h1
  have e : start+s*(d/width*width)+s*(d%width)=start+s*d := by
    rw [add_assoc,← mul_add,Nat.mul_comm (d/width),Nat.div_add_mod]
  rw [← e] at ha ⊢
  exact chunk_hit hs ha h1

/-! ## Combining the analytic and computed intervals -/

/-- For stride one only units are needed after the initial segment.
At stride five the argument indexes multiples of five. -/
def OnRange (s a b : ℕ) : Prop :=
  ∀ r, a ≤ r → r < b → (s=1 → 78000000 ≤ r → r%5 ≠ 0) → Two (s*r)

theorem joinRange {s a m b : ℕ} (p : OnRange s a m) (q : OnRange s m b) : OnRange s a b := by
  intro r hr hb h
  by_cases hm : r < m
  · exact p r hr hm h
  exact q r (by omega) hb h

def Fits (s a b k : ℕ) := k^6 ≤ 5*(s*a) ∧
  ((k%5 ≠ 0 ∧ 4*(s*(b-1)) ≤ k^6) ∨ (s=1 ∧ 78000000 ≤ a ∧ k%5=0 ∧ b-1 ≤ k^6))

instance (s a b k : ℕ) : Decidable (Fits s a b k) := by unfold Fits; infer_instance

theorem fits_sol {s a b k r : ℕ} (h : Fits s a b k) (ha : a ≤ r) (hb : r < b)
    (hr : s=1 → 78000000 ≤ r → r%5 ≠ 0) : Sol (s*r) k := by
  have hu := h.1.trans (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left s ha))
  rcases h.2 with ⟨hk,hl⟩|⟨rfl,h1,hk,hl⟩
  · exact narrow _ _ hk (le_trans (Nat.mul_le_mul_left 4
      (Nat.mul_le_mul_left s (show r ≤ b-1 by omega))) hl) hu
  · rw [one_mul] at hu ⊢
    exact wide _ _ (hr rfl (by omega)) hk (by omega) hu

theorem pairRange (s a b k l : ℕ)
    (h : k ≠ l ∧ Fits s a b k ∧ Fits s a b l) : OnRange s a b := by
  intro r ha hb hr
  exact ⟨k,l,h.1,fits_sol h.2.1 ha hb hr,fits_sol h.2.2 ha hb hr⟩

theorem maskRange (s a b u v mid j k num auto width count : ℕ)
    (hc : (s=1 ∨ s=5) ∧ b ≤ a+count*width ∧
      (auto=0 ∨ (k+num ≤ auto ∧ Fits s a b auto)))
    (h : ok s u v (s*a) mid j k num auto width count = true) : OnRange s a b := by
  intro r ha hb hr
  obtain ⟨hs,hm,hu⟩ := hc
  have he : s*a+s*(r-a) = s*r := by rw [← mul_add,Nat.add_sub_of_le ha]
  rw [← he]
  apply ok_hit hs h (by omega)
  intro ht
  rw [he]
  obtain ⟨hl,hf⟩ := hu.resolve_left ht
  exact ⟨hl,fits_sol hf ha hb hr⟩

/-! ## Full interval certificate -/

/- Each checked subinterval uses either a fixed pair of roots, two roots
from a bit search, or one from each. Adjacent endpoints are identified by
the type of joinRange. All the arithmetic checks are kernel reductions. -/
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem intervals :
    OnRange 1 2576 200000000000 ∧ OnRange 5 15600000 40000000000 := by
  exact ⟨(joinRange
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (maskRange 1 2576 132624 530 380 130048 220 0 10 0 130048 1 (by decide +kernel) (by decide +kernel))
              (maskRange 1 132624 772624 620 435 160000 160 5 7 0 160000 4 (by decide +kernel) (by decide +kernel)))
            (joinRange
              (maskRange 1 772624 3012624 660 470 224000 120 8 6 0 224000 10 (by decide +kernel) (by decide +kernel))
              (maskRange 1 3012624 5572624 700 490 256000 92 11 8 0 256000 10 (by decide +kernel) (by decide +kernel))))
          (joinRange
            (joinRange
              (maskRange 1 5572624 8000001 700 490 256000 92 11 8 0 256000 10 (by decide +kernel) (by decide +kernel))
              (maskRange 1 8000001 10560001 740 520 320000 75 13 8 0 320000 8 (by decide +kernel) (by decide +kernel)))
            (joinRange
              (maskRange 1 10560001 13120001 740 520 320000 75 13 8 0 320000 8 (by decide +kernel) (by decide +kernel))
              (joinRange
                (maskRange 1 13120001 16000001 740 520 320000 75 13 8 0 320000 9 (by decide +kernel) (by decide +kernel))
                (maskRange 1 16000001 20550209 770 540 350016 58 15 7 0 350016 13 (by decide +kernel) (by decide +kernel))))))
        (joinRange
          (joinRange
            (joinRange
              (maskRange 1 20550209 25100417 770 540 350016 58 15 7 0 350016 13 (by decide +kernel) (by decide +kernel))
              (maskRange 1 25100417 29650625 770 540 350016 58 15 7 0 350016 13 (by decide +kernel) (by decide +kernel)))
            (joinRange
              (maskRange 1 29650625 34000001 770 540 350016 58 15 7 0 350016 13 (by decide +kernel) (by decide +kernel))
              (maskRange 1 34000001 39376001 800 560 384000 50 17 8 0 384000 14 (by decide +kernel) (by decide +kernel))))
          (joinRange
            (joinRange
              (maskRange 1 39376001 44752001 800 560 384000 50 17 8 0 384000 14 (by decide +kernel) (by decide +kernel))
              (maskRange 1 44752001 50512001 800 560 384000 50 17 8 0 384000 15 (by decide +kernel) (by decide +kernel)))
            (joinRange
              (maskRange 1 50512001 55888001 800 560 384000 50 17 8 0 384000 14 (by decide +kernel) (by decide +kernel))
              (joinRange
                (maskRange 1 55888001 61264001 800 560 384000 50 17 8 0 384000 14 (by decide +kernel) (by decide +kernel))
                (maskRange 1 61264001 67024001 800 560 384000 50 17 8 0 384000 15 (by decide +kernel) (by decide +kernel)))))))
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (maskRange 1 67024001 72400001 800 560 384000 50 17 8 0 384000 14 (by decide +kernel) (by decide +kernel))
              (maskRange 1 72400001 78000001 800 560 384000 50 17 8 0 384000 15 (by decide +kernel) (by decide +kernel)))
            (joinRange
              (pairRange 1 78000001 96855123 25 27 (by decide +kernel))
              (pairRange 1 96855123 120472577 25 28 (by decide +kernel))))
          (joinRange
            (joinRange
              (pairRange 1 120472577 148705831 25 29 (by decide +kernel))
              (pairRange 1 148705831 244140626 30 25 (by decide +kernel)))
            (joinRange
              (pairRange 1 244140626 268435457 30 32 (by decide +kernel))
              (joinRange
                (pairRange 1 268435457 322866993 30 33 (by decide +kernel))
                (pairRange 1 322866993 386201105 30 34 (by decide +kernel))))))
        (joinRange
          (joinRange
            (joinRange
              (pairRange 1 386201105 729000001 35 30 (by decide +kernel))
              (pairRange 1 729000001 879685941 35 39 (by decide +kernel)))
            (joinRange
              (pairRange 1 879685941 1838265626 40 35 (by decide +kernel))
              (pairRange 1 1838265626 4096000001 45 40 (by decide +kernel))))
          (joinRange
            (joinRange
              (pairRange 1 4096000001 8303765626 50 45 (by decide +kernel))
              (pairRange 1 8303765626 15625000001 55 50 (by decide +kernel)))
            (joinRange
              (pairRange 1 15625000001 46656000001 65 60 (by decide +kernel))
              (joinRange
                (pairRange 1 46656000001 117649000001 75 70 (by decide +kernel))
                (pairRange 1 117649000001 200000000000 90 85 (by decide +kernel)))))))),
    (joinRange
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 15600000 19275613 300 210 108000 30 21 6 27 216000 18 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 5 19275613 19371025 28 27 (by decide +kernel))
                    (maskRange 5 19371025 23792933 300 210 108000 30 22 6 28 216000 21 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (pairRange 5 23792933 24094516 29 28 (by decide +kernel))
                  (joinRange
                    (maskRange 5 24094516 29741167 280 196 113984 26 23 6 29 227968 25 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 29741167 35500148 265 186 100000 27 24 6 0 200000 29 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 35500148 42949673 280 196 113984 26 24 6 31 227968 33 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 5 42949673 44375185 32 31 (by decide +kernel))
                    (maskRange 5 44375185 51658719 280 196 113984 26 26 6 32 227968 32 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (pairRange 5 51658719 53687092 33 32 (by decide +kernel))
                  (joinRange
                    (maskRange 5 53687092 61792177 255 178 120000 22 26 7 33 240000 34 (by decide +kernel) (by decide +kernel))
                    (pairRange 5 61792177 64573399 34 33 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 64573399 77240221 255 178 120000 22 27 7 34 240000 53 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 77240221 87071294 265 186 100000 27 27 8 0 200000 50 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 87071294 102629057 280 196 113984 26 28 7 36 227968 69 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (pairRange 5 102629057 108839117 37 36 (by decide +kernel))
                  (joinRange
                    (maskRange 5 108839117 120437456 255 178 120000 22 29 8 37 240000 49 (by decide +kernel) (by decide +kernel))
                    (pairRange 5 120437456 128286321 38 37 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 128286321 140749751 255 178 120000 22 31 7 38 240000 52 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 5 140749751 150546820 39 38 (by decide +kernel))
                    (maskRange 5 150546820 163266820 255 178 120000 22 31 8 39 240000 53 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 5 163266820 175937189 255 178 120000 22 31 8 39 240000 53 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 175937189 182958053 295 206 130016 21 31 9 0 260032 27 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 5 182958053 190004170 295 206 130016 21 31 9 0 260032 28 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 190004170 204692170 330 231 144000 24 32 8 41 288000 51 (by decide +kernel) (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 204692170 219561270 330 231 144000 24 32 8 41 288000 52 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 5 219561270 237505213 42 41 (by decide +kernel))
                    (maskRange 5 237505213 252854522 310 217 152000 20 33 9 42 304000 51 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (pairRange 5 252854522 274451588 43 42 (by decide +kernel))
                  (joinRange
                    (maskRange 5 274451588 290252555 285 200 160000 16 34 9 43 320000 50 (by decide +kernel) (by decide +kernel))
                    (pairRange 5 290252555 316068153 44 43 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 316068153 331572153 310 217 152000 20 36 8 44 304000 51 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 331572153 347076153 310 217 152000 20 36 8 44 304000 51 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 347076153 362815693 310 217 152000 20 36 8 44 304000 52 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 5 362815693 370876685 295 206 130016 21 36 9 0 260032 31 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 370876685 378971876 295 206 130016 21 36 9 0 260032 32 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 378971876 396251876 285 200 160000 16 36 9 46 320000 54 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 396251876 413851876 285 200 160000 16 36 9 46 320000 55 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 413851876 431168614 285 200 160000 16 36 9 46 320000 55 (by decide +kernel) (by decide +kernel))
                    (pairRange 5 431168614 473714845 47 46 (by decide +kernel))))
                (joinRange
                  (maskRange 5 473714845 489223619 285 200 160000 16 37 10 47 320000 49 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 5 489223619 538960767 48 47 (by decide +kernel))
                    (maskRange 5 538960767 553651489 285 200 160000 16 38 10 48 320000 46 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 5 553651489 611529524 49 48 (by decide +kernel))
                  (joinRange
                    (maskRange 5 611529524 631689524 285 200 160000 16 39 10 49 320000 63 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 631689524 651849524 285 200 160000 16 39 10 49 320000 63 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 5 651849524 672009524 285 200 160000 16 39 10 49 320000 63 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 672009524 692064361 285 200 160000 16 39 10 49 320000 63 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 5 692064361 697865321 310 217 145024 19 39 11 0 290048 20 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 697865321 703851513 310 217 145024 19 39 11 0 290048 21 (by decide +kernel) (by decide +kernel))))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 703851513 721179513 310 217 152000 20 41 9 51 304000 57 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 721179513 738507513 310 217 152000 20 41 9 51 304000 57 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 738507513 756139513 310 217 152000 20 41 9 51 304000 58 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 5 756139513 773467513 310 217 152000 20 41 9 51 304000 57 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 773467513 790824387 310 217 152000 20 41 9 51 304000 58 (by decide +kernel) (by decide +kernel))
                    (pairRange 5 790824387 879814391 52 51 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 879814391 886574446 315 220 200000 13 41 11 52 400000 17 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 5 886574446 988530484 53 52 (by decide +kernel))
                    (maskRange 5 988530484 991796452 315 220 200000 13 42 11 53 400000 9 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (pairRange 5 991796452 1108218057 54 53 (by decide +kernel))
                  (joinRange
                    (maskRange 5 1108218057 1129018057 315 220 200000 13 43 11 54 400000 52 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 1129018057 1149818057 315 220 200000 13 43 11 54 400000 52 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 1149818057 1171018057 315 220 200000 13 43 11 54 400000 53 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 1171018057 1191818057 315 220 200000 13 43 11 54 400000 52 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 1191818057 1212618057 315 220 200000 13 43 11 54 400000 52 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 5 1212618057 1233639179 315 220 200000 13 43 11 54 400000 53 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 5 1233639179 1239745565 56 54 (by decide +kernel))
                    (maskRange 5 1239745565 1256084189 340 238 189984 17 43 12 56 379968 43 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 1256084189 1272802781 340 238 189984 17 43 12 56 379968 44 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 1272802781 1289141405 340 238 189984 17 43 12 56 379968 43 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 1289141405 1305859997 340 238 189984 17 43 12 56 379968 44 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 5 1305859997 1322198621 340 238 189984 17 43 12 56 379968 43 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 1322198621 1338917213 340 238 189984 17 43 12 56 379968 44 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 5 1338917213 1355255837 340 238 189984 17 43 12 56 379968 43 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 1355255837 1371857890 340 238 189984 17 43 12 56 379968 44 (by decide +kernel) (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 5 1371857890 1542048973 57 56 (by decide +kernel))
                  (joinRange
                    (pairRange 5 1542048973 1714822363 58 57 (by decide +kernel))
                    (pairRange 5 1714822363 1903434628 59 58 (by decide +kernel))))
                (joinRange
                  (maskRange 5 1903434628 1925834628 340 238 224000 12 47 12 59 448000 50 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 1925834628 1948234628 340 238 224000 12 47 12 59 448000 50 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 1948234628 1970634628 340 238 224000 12 47 12 59 448000 50 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 1970634628 1993482628 340 238 224000 12 47 12 59 448000 51 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 1993482628 2015882628 340 238 224000 12 47 12 59 448000 50 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 2015882628 2038282628 340 238 224000 12 47 12 59 448000 50 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 5 2038282628 2060814975 340 238 224000 12 47 12 59 448000 51 (by decide +kernel) (by decide +kernel))
                    (pairRange 5 2060814975 2109026683 61 59 (by decide +kernel)))
                  (joinRange
                    (maskRange 5 2109026683 2123497083 365 255 212800 16 47 13 61 425600 34 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 2123497083 2138393083 365 255 212800 16 47 13 61 425600 35 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 2138393083 2153289083 365 255 212800 16 47 13 61 425600 35 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 2153289083 2168185083 365 255 212800 16 47 13 61 425600 35 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 2168185083 2183081083 365 255 212800 16 47 13 61 425600 35 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 5 2183081083 2197551483 365 255 212800 16 47 13 61 425600 34 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 2197551483 2212447483 365 255 212800 16 47 13 61 425600 35 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 2212447483 2227343483 365 255 212800 16 47 13 61 425600 35 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 2227343483 2242239483 365 255 212800 16 47 13 61 425600 35 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 2242239483 2257135483 365 255 212800 16 47 13 61 425600 35 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 2257135483 2272009424 365 255 212800 16 47 13 61 425600 35 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 5 2272009424 2576018719 62 61 (by decide +kernel))
                    (pairRange 5 2576018719 2840011780 63 62 (by decide +kernel)))
                  (joinRange
                    (pairRange 5 2840011780 3126175111 64 63 (by decide +kernel))
                    (maskRange 5 3126175111 3138674311 385 270 201600 20 51 13 64 403200 31 (by decide +kernel) (by decide +kernel)))))))))
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 3138674311 3151576711 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 3151576711 3164479111 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 3164479111 3177381511 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 5 3177381511 3190283911 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 3190283911 3203186311 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 3203186311 3216088711 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 3216088711 3228991111 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 3228991111 3241893511 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 3241893511 3254795911 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 5 3254795911 3267698311 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 3267698311 3280600711 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 3280600711 3293503111 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 3293503111 3306158001 385 270 201600 20 51 13 64 403200 32 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 5 3306158001 3435973837 66 64 (by decide +kernel))
                    (maskRange 5 3435973837 3450018637 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 5 3450018637 3464063437 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 3464063437 3478108237 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 3478108237 3492153037 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 3492153037 3506197837 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 3506197837 3520242637 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 3520242637 3534287437 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 5 3534287437 3548332237 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 3548332237 3562377037 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 5 3562377037 3576421837 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 3576421837 3590466637 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 3590466637 3604511437 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 3604511437 3618335287 365 255 212800 16 51 14 66 425600 33 (by decide +kernel) (by decide +kernel))
                    (pairRange 5 3618335287 4132697501 67 66 (by decide +kernel))))
                (joinRange
                  (pairRange 5 4132697501 4522919109 68 67 (by decide +kernel))
                  (joinRange
                    (pairRange 5 4522919109 4943374132 69 68 (by decide +kernel))
                    (maskRange 5 4943374132 4956993332 400 280 243200 16 54 15 69 486400 28 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 4956993332 4971098932 400 280 243200 16 54 15 69 486400 29 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 4971098932 4984718132 400 280 243200 16 54 15 69 486400 28 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 4984718132 4998823732 400 280 243200 16 54 15 69 486400 29 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 5 4998823732 5012929332 400 280 243200 16 54 15 69 486400 29 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 5012929332 5026548532 400 280 243200 16 54 15 69 486400 28 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 5 5026548532 5040654132 400 280 243200 16 54 15 69 486400 29 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 5040654132 5054273332 400 280 243200 16 54 15 69 486400 28 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 5054273332 5068378932 400 280 243200 16 54 15 69 486400 29 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 5068378932 5082484532 400 280 243200 16 54 15 69 486400 29 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 5082484532 5096103732 400 280 243200 16 54 15 69 486400 28 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 5 5096103732 5110209332 400 280 243200 16 54 15 69 486400 29 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 5110209332 5124011357 400 280 243200 16 54 15 69 486400 29 (by decide +kernel) (by decide +kernel))
                    (pairRange 5 5124011357 5395908155 71 69 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 5395908155 5410500155 400 280 243200 16 56 14 71 486400 30 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 5410500155 5425092155 400 280 243200 16 56 14 71 486400 30 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 5425092155 5440170555 400 280 243200 16 56 14 71 486400 31 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 5 5440170555 5454762555 400 280 243200 16 56 14 71 486400 30 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 5454762555 5469354555 400 280 243200 16 56 14 71 486400 30 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 5 5469354555 5484432955 400 280 243200 16 56 14 71 486400 31 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 5484432955 5499024955 400 280 243200 16 56 14 71 486400 30 (by decide +kernel) (by decide +kernel))))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 5499024955 5513616955 400 280 243200 16 56 14 71 486400 30 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 5513616955 5528695355 400 280 243200 16 56 14 71 486400 31 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 5528695355 5543287355 400 280 243200 16 56 14 71 486400 30 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 5 5543287355 5557879355 400 280 243200 16 56 14 71 486400 30 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 5557879355 5572562781 400 280 243200 16 56 14 71 486400 31 (by decide +kernel) (by decide +kernel))
                    (pairRange 5 5572562781 6405014197 72 71 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 5 6405014197 6965703476 73 72 (by decide +kernel))
                  (joinRange
                    (pairRange 5 6965703476 7566711315 74 73 (by decide +kernel))
                    (maskRange 5 7566711315 7579479315 415 290 255360 16 58 16 74 510720 25 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 5 7579479315 7592247315 415 290 255360 16 58 16 74 510720 25 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 7592247315 7605015315 415 290 255360 16 58 16 74 510720 25 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 7605015315 7617783315 415 290 255360 16 58 16 74 510720 25 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 7617783315 7630551315 415 290 255360 16 58 16 74 510720 25 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 7630551315 7643830035 415 290 255360 16 58 16 74 510720 26 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 7643830035 7656598035 415 290 255360 16 58 16 74 510720 25 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 5 7656598035 7669366035 415 290 255360 16 58 16 74 510720 25 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 7669366035 7682134035 415 290 255360 16 58 16 74 510720 25 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 7682134035 7694902035 415 290 255360 16 58 16 74 510720 25 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 7694902035 7707997144 415 290 255360 16 58 16 74 510720 26 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 5 7707997144 8210324509 76 74 (by decide +kernel))
                    (maskRange 5 8210324509 8220485149 435 304 241920 20 59 16 76 483840 21 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 5 8220485149 8231129629 435 304 241920 20 59 16 76 483840 22 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 8231129629 8241774109 435 304 241920 20 59 16 76 483840 22 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 5 8241774109 8252418589 435 304 241920 20 59 16 76 483840 22 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 8252418589 8263063069 435 304 241920 20 59 16 76 483840 22 (by decide +kernel) (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 5 8263063069 8273707549 435 304 241920 20 59 16 76 483840 22 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 8273707549 8283868189 435 304 241920 20 59 16 76 483840 21 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 8283868189 8294512669 435 304 241920 20 59 16 76 483840 22 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 5 8294512669 8305157149 435 304 241920 20 59 16 76 483840 22 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 5 8305157149 8315801629 435 304 241920 20 59 16 76 483840 22 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 8315801629 8326446109 435 304 241920 20 59 16 76 483840 22 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 5 8326446109 8336895204 435 304 241920 20 59 16 76 483840 22 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 5 8336895204 9634996429 77 76 (by decide +kernel))
                    (pairRange 5 9634996429 10421119005 78 77 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 5 10421119005 11259980036 79 78 (by decide +kernel))
                    (maskRange 5 11259980036 11272344836 410 287 268800 13 62 17 79 537600 23 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 5 11272344836 11284709636 410 287 268800 13 62 17 79 537600 23 (by decide +kernel) (by decide +kernel))
                    (maskRange 5 11284709636 11297181460 410 287 268800 13 62 17 79 537600 24 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 5 11297181460 12154372777 81 79 (by decide +kernel))
                  (joinRange
                    (maskRange 5 12154372777 12160266857 410 287 268800 13 63 17 81 537600 11 (by decide +kernel) (by decide +kernel))
                    (pairRange 5 12160266857 14121476825 82 81 (by decide +kernel))))
                (joinRange
                  (pairRange 5 14121476825 16347018669 84 83 (by decide +kernel))
                  (joinRange
                    (pairRange 5 16347018669 17564901581 86 84 (by decide +kernel))
                    (pairRange 5 17564901581 20228361757 87 86 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 5 20228361757 23220204340 89 88 (by decide +kernel))
                  (joinRange
                    (pairRange 5 23220204340 24849064549 91 89 (by decide +kernel))
                    (pairRange 5 24849064549 28393462603 92 91 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 5 28393462603 32349509173 94 93 (by decide +kernel))
                    (pairRange 5 32349509173 34493489053 96 94 (by decide +kernel)))
                  (joinRange
                    (pairRange 5 34493489053 39137889485 97 96 (by decide +kernel))
                    (pairRange 5 39137889485 40000000000 99 98 (by decide +kernel))))))))))⟩

/-! ## Small values and the exceptions -/

/- For small n there can be two solutions with the same cube root.
Index triples (k,y,w) instead, using all z from a mask of squares. -/
def smallMask (i : ℕ) : ℕ :=
  let w := i%36
  let y := (i/36)%33
  let t := (i/36/33)^3
  let x := t-2*y
  if 2*y ≤ t then
    band (fun z => 1 <<< (z*z)) 51 <<< (x*x+y*y+2*w*w)
  else 0

def excMask : ℕ :=
  (1 <<< 0) ||| (1 <<< 5) ||| (1 <<< 6) ||| (1 <<< 7) ||| (1 <<< 8) ||| (1 <<< 11) |||
  (1 <<< 14) ||| (1 <<< 15) ||| (1 <<< 30) ||| (1 <<< 78) ||| (1 <<< 90) ||| (1 <<< 93) |||
  (1 <<< 106) ||| (1 <<< 111) ||| (1 <<< 117) ||| (1 <<< 125) ||| (1 <<< 223) ||| (1 <<< 335)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem smallProof :
    ((twice smallMask 5940).1 &&& block 2576) = block 2576 ∧
    (((twice smallMask 5940).2 ||| excMask) &&& block 2576) = block 2576 := by
  decide +kernel

/-! ## Counting representations -/

def ways (n : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {x | (∃ c : ℕ, x.1 + 2 * x.2.1 = c ^ 3) ∧
    x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + 2 * x.2.2.2 ^ 2 = n}

def exc : Finset ℕ := {0, 5, 6, 7, 8, 11, 14, 15, 30, 78, 90, 93, 106, 111, 117, 125, 223, 335}

def Good (n : ℕ) := 0 < (ways n).ncard ∧ ((ways n).ncard = 1 → n ∈ exc)

theorem finite_ways (n : ℕ) : (ways n).Finite := by
  have f := Set.finite_Iic n
  apply (f.prod (f.prod (f.prod f))).subset
  rintro ⟨x,y,z,w⟩ ⟨_,h⟩
  change x^2+y^2+z^2+2*w^2=n at h
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

theorem cube_eq {a b : ℕ} (e : a^3=b^3) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact absurd e (Nat.ne_of_lt (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)))
  · exact h
  · exact absurd e.symm (Nat.ne_of_lt (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)))

theorem two_good {n : ℕ} (h : Two n) : Good n := by
  obtain ⟨k,l,hkl,⟨x,y,z,w,hk,he⟩,⟨X,Y,Z,W,hl,hf⟩⟩ := h
  have hh : 1 < (ways n).ncard := by
    apply (Set.one_lt_ncard (finite_ways n)).mpr
    refine ⟨(x,y,z,w),⟨⟨k,hk⟩,he⟩,(X,Y,Z,W),⟨⟨l,hl⟩,hf⟩,?_⟩
    intro eq
    have h₁ : x=X := congrArg Prod.fst eq
    have h₂ : y=Y := congrArg (fun t => t.2.1) eq
    exact hkl (cube_eq (by omega))
  exact ⟨by omega,by omega⟩

theorem small_hit {i n : ℕ} (h : (smallMask i).testBit n = true) :
    ∃ q ∈ ways n, ∃ k : ℕ, q.1+2*q.2.1=k^3 ∧ (k*33+q.2.1)*36+q.2.2.2=i := by
  let w := i%36
  let y := (i/36)%33
  let k := i/36/33
  let x := k^3-2*y
  simp only [smallMask] at h
  split at h
  next hy =>
    obtain ⟨hl,ht⟩ := moved h
    obtain ⟨z,_,hz⟩ := hit ht
    have h1 : z*z=n-(x*x+y*y+2*w*w) := singleton_hit hz
    change x*x+y*y+2*w*w ≤ n at hl
    have he : x+2*y=k^3 := by unfold x y k; omega
    have hn : x^2+y^2+z^2+2*w^2=n := by rw [sq,sq,sq,sq,← mul_assoc]; omega
    exact ⟨(x,y,z,w),⟨⟨k,he⟩,hn⟩,k,he,show (k*33+y)*36+w=i by unfold k y w; omega⟩
  next => simp at h

theorem small_unique {i j n : ℕ} (hi : (smallMask i).testBit n = true)
    (hj : (smallMask j).testBit n = true) (h : (ways n).ncard=1) : i=j := by
  obtain ⟨q,hq,k,hk,he⟩ := small_hit hi
  obtain ⟨r,hr,l,hl,hf⟩ := small_hit hj
  obtain ⟨a,ha⟩ := Set.ncard_eq_one.mp h
  rw [ha,Set.mem_singleton_iff] at hq hr
  subst q r
  have hkl := cube_eq (hk.symm.trans hl)
  rw [← he,← hf,hkl]

theorem single_iff (i j : ℕ) : ((1:ℕ) <<< i).testBit j = true ↔ j=i := by
  refine ⟨fun h => (singleton_hit h).symm,?_⟩
  rintro rfl
  simp [Nat.testBit_shiftLeft]

theorem exc_hit {n : ℕ} (h : excMask.testBit n = true) : n ∈ exc := by
  simpa only [excMask,Nat.testBit_or,Bool.or_eq_true,single_iff,or_assoc,exc,
    Finset.mem_insert,Finset.mem_singleton] using h

theorem in_block {i j : ℕ} (h : i < j) : (block j).testBit i = true := by
  rw [block,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact h

theorem small_good {n : ℕ} (hn : n < 2576) : Good n := by
  have h (a : ℕ) (e : a &&& block 2576 = block 2576) : a.testBit n = true := by
    have ht := in_block hn
    have he := congrArg (fun x : ℕ => x.testBit n) e
    rwa [Nat.testBit_and,ht,Bool.and_true] at he
  obtain ⟨h1,h2⟩ := smallProof
  constructor
  · have ht := h _ h1
    rw [twice_fst] at ht
    obtain ⟨i,_,hi⟩ := hit ht
    obtain ⟨a,ha,_⟩ := small_hit hi
    exact (Set.ncard_pos (finite_ways n)).mpr ⟨a,ha⟩
  · intro he
    have ht := h _ h2
    rw [Nat.testBit_or,Bool.or_eq_true] at ht
    rcases ht with ht|ht
    · obtain ⟨a,b,hab,_,ha,hb⟩ := twice_hit ht
      exact (Nat.ne_of_lt hab (small_unique ha hb he)).elim
    exact exc_hit ht

theorem all_good (ranges : OnRange 1 2576 200000000000 ∧ OnRange 5 15600000 40000000000)
    (n : ℕ) : Good n := by
  by_cases h : n < 2576
  · exact small_good h
  apply two_good
  by_cases ht : 200000000000 ≤ n
  · exact tail_two n ht
  by_cases h5 : n%5=0 ∧ 78000000 ≤ n
  · have he := ranges.2 (n/5) (by omega) (by omega) (by omega)
    rwa [show 5*(n/5)=n by omega] at he
  have he := ranges.1 n (by omega) (by omega) (by omega)
  rwa [one_mul] at he

end FiveTen

theorem OMA.solution : type_of% @OMA.S_oeis_a275301.main := by
  exact FiveTen.all_good FiveTen.intervals
