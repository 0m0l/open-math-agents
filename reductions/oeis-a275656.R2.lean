import OMAStatements.S_oeis_a275656
import Mathlib

/-!
# A275656, ordered four squares
Reduction oeis-a275656.R2 by @jmillertasirio.

Remove factors of four and first try k = 0. In the exceptional case put
N = n - 4. A vector (a,b,c) of squared length N with a,b even and
5*c² ≥ N gives k = 1, since |a|/2 and |b|/2 are then at most |c|.

For N ≡ 2 mod 3 we use a denominator-three transformation. Failure forces
every possible c to be divisible by 3, then by every power of 3.
For p² dividing N we start at N/p² and average four quaternion rotations
at scale p. The two approaches were suggested in @wzwzwz9394's project
note of 12 December 2026. The argument below gives explicit matrices
and proves the bounds for all inputs, including small p.
-/

namespace OMA.R_oeis_a275656_R2

/-- Legendre's three-square theorem. A Lean proof is already available as
`ThreeSquares.three_squares` in proofs/oeis-a275678.R2.H1.lean. -/
def H1 : Prop :=
  ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m

/-- Residual squarefree case, indexed by the radius squared N = n - 4.
We retain all possible k. For n = 113 the ordered form admits k = 2 and k = 3 but excludes k = 1. -/
def H2 : Prop :=
  ∀ N : ℕ, N % 4 = 1 → (∃ s t : ℕ, N + 3 = 4 ^ s * (8 * t + 7)) →
    Squarefree N → N % 3 ≠ 2 →
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = N + 4

lemma mod4sq (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [Nat.pow_mod]
  have : a % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 4 <;> norm_num <;> omega

lemma mod3sq (a : ℤ) : a ^ 2 % 3 = if a % 3 = 0 then 0 else 1 := by
  rw [sq, Int.mul_emod]
  have h : a % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  have l : 0 ≤ a % 3 := Int.emod_nonneg _ (by decide)
  interval_cases e : a % 3 <;> norm_num

lemma threeParity (L : H1) (m : ℕ) (hm : m % 4 = 1) :
    ∃ a b c : ℤ, a % 2 = 0 ∧ b % 2 = 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = m := by
  have ok : ¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7) := by
    rintro ⟨_|s, t, e⟩
    · simp only [pow_zero, one_mul] at e
      omega
    · rw [pow_succ', mul_assoc] at e
      omega
  obtain ⟨a,b,c,eq⟩ := L m ok
  have pat : (a % 2 = 0 ∧ b % 2 = 0) ∨ (a % 2 = 0 ∧ c % 2 = 0) ∨
      (b % 2 = 0 ∧ c % 2 = 0) := by
    have := mod4sq a
    have := mod4sq b
    have := mod4sq c
    omega
  have eq' : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = m := by exact_mod_cast eq
  rcases pat with h|h|h
  · exact ⟨a,b,c,by omega,by omega,eq'⟩
  · exact ⟨a,c,b,by omega,by omega,by linarith⟩
  · exact ⟨b,c,a,by omega,by omega,by linarith⟩

lemma fromCone {m : ℕ} {a b c : ℤ} (ha : a % 2 = 0) (hb : b % 2 = 0)
    (e : a^2 + b^2 + c^2 = m) (h : (m : ℤ) ≤ 5*c^2) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = m + 4 := by
  obtain ⟨x,rfl⟩ : (2:ℤ) ∣ a := by omega
  obtain ⟨y,rfl⟩ : (2:ℤ) ∣ b := by omega
  have hx : x.natAbs ≤ c.natAbs := by
    rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)]
    zify
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg y]
  have hy : y.natAbs ≤ c.natAbs := by
    rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)]
    zify
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg x]
  rcases le_total x.natAbs y.natAbs with hxy|hyx
  · refine ⟨1,_,_,_,hxy,hy,?_⟩
    zify
    rw [sq_abs, sq_abs, sq_abs]
    linarith
  · refine ⟨1,_,_,_,hyx,hx,?_⟩
    zify
    rw [sq_abs, sq_abs, sq_abs]
    linarith

/-- The matrix with rows (2,-1,-2), (-1,2,-2), (2,2,1), divided by 3.
It preserves the length and the parity pattern. -/
lemma reflect {m a b c : ℤ} (ha : a % 2 = 0) (hb : b % 2 = 0)
    (e : a^2 + b^2 + c^2 = m) (d : (a+b-c) % 3 = 0) :
    ∃ x y z : ℤ, x % 2 = 0 ∧ y % 2 = 0 ∧ x^2 + y^2 + z^2 = m ∧
      3*z = 2*a + 2*b + c := by
  let t := (a+b+2*c)/3
  have ht : 3*t = a+b+2*c := by unfold t; omega
  refine ⟨a-t,b-t,2*t-c,by omega,by omega,?_,by omega⟩
  linarith only [e, congrArg (fun u : ℤ => 2*t*u) ht]

lemma mod3sign (a b : ℤ) (ha : a%3 ≠ 0) (hb : b%3 ≠ 0) :
    (a+b)%3 = 0 ∨ (a-b)%3 = 0 := by
  rcases (show a%3 = 1 ∨ a%3 = 2 by omega) with u|u <;>
    rcases (show b%3 = 1 ∨ b%3 = 2 by omega) with v|v <;> omega

lemma divisible {m : ℤ} (hm : m % 3 = 2)
    (bad : ∀ x y z : ℤ, x % 2 = 0 → y % 2 = 0 → x^2+y^2+z^2 = m → 5*z^2 < m)
    {a b c : ℤ} (ha : a % 2 = 0) (hb : b % 2 = 0) (e : a^2+b^2+c^2 = m) :
    c % 3 = 0 := by
  by_contra hc
  have ea : |a| % 2 = 0 := by rcases abs_choice a with h|h <;> omega
  have eb : |b| % 2 = 0 := by rcases abs_choice b with h|h <;> omega
  have em : |a|^2+|b|^2+c^2 = m := by simpa only [sq_abs] using e
  have hd : (|a| + |b|) % 3 ≠ 0 := by
    have s := mod3sq |a|
    have t := mod3sq |b|
    have u := mod3sq c
    split_ifs at s t u <;> omega
  obtain ⟨v, hv, dv⟩ : ∃ v : ℤ, v^2 = c^2 ∧ (|a| + |b| - v) % 3 = 0 := by
    by_cases h : (|a| + |b| - c) % 3 = 0
    · exact ⟨c,rfl,h⟩
    · exact ⟨-c,by ring,by have := mod3sign _ _ hd hc; omega⟩
  obtain ⟨x,y,z,hx,hy,ez,hz⟩ := reflect ea eb (m := m) (c := v) (by rw [hv,em]) dv
  have p := bad a b c ha hb e
  have q := bad x y z hx hy ez
  have uv : m ≤ (|a|+|b|)^2+v^2 := by
    nlinarith only [em,hv,mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  have cmp := sq_nonneg (z+v)
  have hsq := congrArg (fun u : ℤ => u^2) (show 3*z-v = 2*(|a|+|b|) by omega)
  linarith only [p,q,hv,uv,cmp,hsq]

lemma reflectCone {m : ℤ} (hm : m % 3 = 2) {a b c : ℤ}
    (ha : a % 2 = 0) (hb : b % 2 = 0) (e : a^2+b^2+c^2 = m) (hodd : m % 4 = 1) :
    ∃ x y z : ℤ, x % 2 = 0 ∧ y % 2 = 0 ∧ x^2+y^2+z^2 = m ∧ m ≤ 5*z^2 := by
  by_contra! bad
  have step (k : ℕ) : ∀ x y z : ℤ, x % 2 = 0 → y % 2 = 0 → x^2+y^2+z^2 = m →
      (3:ℤ)^k ∣ z := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x y z hx hy eq
      have hz := divisible hm bad hx hy eq
      have s := mod3sq x
      have t := mod3sq y
      have u := mod3sq z
      obtain ⟨w, hw, ew, dw⟩ : ∃ w : ℤ, w % 2 = 0 ∧ w^2 = x^2 ∧ (w+y)%3 = 0 := by
        by_cases h : (x+y)%3 = 0
        · exact ⟨x,hx,rfl,h⟩
        · refine ⟨-x,by omega,by ring,?_⟩
          have hxy : x % 3 ≠ 0 ∧ y % 3 ≠ 0 := by split_ifs at s t u <;> omega
          have := mod3sign _ _ hxy.1 hxy.2
          omega
      obtain ⟨r,s₁,t₁,hr,hs,et,dt⟩ :=
        reflect hw hy (m := m) (c := z) (by rw [ew,eq]) (by omega)
      obtain ⟨r',s₂,t₂,hr',hs',et',dt'⟩ :=
        reflect hw hy (m := m) (c := -z) (by rw [ew,neg_sq,eq]) (by omega)
      have dv := dvd_sub (ih r s₁ t₁ hr hs et) (ih r' s₂ t₂ hr' hs' et')
      have dd : (3:ℤ)^(k+1) ∣ 2*z := by
        rw [pow_succ', show 2*z = 3*(t₁-t₂) by omega]
        exact mul_dvd_mul_left _ dv
      exact (show IsCoprime ((3:ℤ)^(k+1)) 2 from
        (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by norm_num⟩).pow_left).dvd_of_dvd_mul_left dd
  have ne : c ≠ 0 := by
    rintro rfl
    obtain ⟨u,hu⟩ : (2:ℤ) ∣ a := by omega
    obtain ⟨v,hv⟩ : (2:ℤ) ∣ b := by omega
    have : m = 4 * (u^2 + v^2) := by rw [← e,hu,hv]; ring
    omega
  have h := Int.natAbs_dvd_natAbs.mpr (step c.natAbs a b c ha hb e)
  rw [Int.natAbs_pow] at h
  exact (Nat.not_le.mpr (Nat.lt_pow_self (by decide : 1 < (3:ℤ).natAbs)))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) h)

/-- For a rotation of odd scale p find a quaternion of norm p whose two
pairs of coordinates each contribute at least one sixth of p. -/
lemma balance (L : H1) (p : ℕ) (hp : 3 ≤ p) (ho : p % 2 = 1) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = p ∧ 2*(a^2+b^2-c^2-d^2)^2 ≤ (p:ℤ)^2 := by
  by_cases small : p < 24
  · interval_cases p <;> try norm_num at ho
    · exact ⟨1,0,1,1,by decide⟩
    · exact ⟨1,0,2,0,by decide⟩
    · exact ⟨1,1,2,1,by decide⟩
    · exact ⟨2,1,2,0,by decide⟩
    · exact ⟨1,1,3,0,by decide⟩
    · exact ⟨2,0,3,0,by decide⟩
    · exact ⟨2,1,3,1,by decide⟩
    · exact ⟨2,2,3,0,by decide⟩
    · exact ⟨3,1,3,0,by decide⟩
    · exact ⟨2,2,3,2,by decide⟩
    · exact ⟨2,3,3,1,by decide⟩
  let s := Nat.sqrt (p/6)
  have ls : s*s ≤ p/6 := Nat.sqrt_le _
  have us : p/6 < (s+1)*(s+1) := Nat.lt_succ_sqrt _
  have hs : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  obtain ⟨a,ha,hb,pa⟩ : ∃ a : ℕ, s+1 ≤ a ∧ a ≤ s+2 ∧
      (p % 4 = 1 ∧ a % 2 = 0 ∨ p % 4 = 3 ∧ a % 2 = 1) := by
    by_cases he : s % 2 = 0
    · by_cases h : p % 4 = 1
      · exact ⟨s+2,by omega,by omega,by omega⟩
      · exact ⟨s+1,by omega,by omega,by omega⟩
    · by_cases h : p % 4 = 1
      · exact ⟨s+1,by omega,by omega,by omega⟩
      · exact ⟨s+2,by omega,by omega,by omega⟩
  have lo : p ≤ 6*a^2 := by
    have h := Nat.mul_le_mul ha ha
    rw [sq]
    omega
  have hi : 3*a^2 ≤ 2*p := by
    have h := Nat.mul_le_mul (show a ≤ 2*s by omega) (show a ≤ 2*s by omega)
    nlinarith [show 6*(s*s) ≤ p by omega]
  have ok : ¬∃ i j : ℕ, p-a^2 = 4^i*(8*j+7) := by
    have := mod4sq a
    rintro ⟨_|i,j,e⟩
    · simp only [pow_zero,one_mul] at e
      omega
    · rw [pow_succ' 4, mul_assoc] at e
      omega
  obtain ⟨u,v,w,uvw⟩ := L _ ok
  obtain ⟨b,c,d,e,hb,hc⟩ : ∃ b c d : ℕ, a^2+b^2+c^2+d^2 = p ∧ b ≤ c ∧ b ≤ d := by
    rcases le_total u v with h|h
    · rcases le_total u w with g|g
      · exact ⟨u,v,w,by omega,h,g⟩
      · exact ⟨w,u,v,by omega,g,by omega⟩
    · rcases le_total v w with g|g
      · exact ⟨v,u,w,by omega,h,g⟩
      · exact ⟨w,u,v,by omega,by omega,g⟩
  have hn : 6*(a^2+b^2) ≤ 5*p := by nlinarith
  have ee : (a:ℤ)^2+b^2+c^2+d^2 = p := by exact_mod_cast e
  refine ⟨a,b,c,d,ee,?_⟩
  zify at hn lo
  let r : ℤ := (a:ℤ)^2+b^2-c^2-d^2
  have hr : 0 ≤ (2*(p:ℤ)-3*r)*(2*(p:ℤ)+3*r) := by
    apply mul_nonneg <;> dsimp [r] <;> nlinarith only [hn,lo,ee,sq_nonneg (b:ℤ)]
  dsimp [r] at hr
  linarith only [hr, sq_nonneg ((a:ℤ)^2+b^2-c^2-d^2)]

/-- Apply the integral quaternion matrix (scalar part a, vector part c,d,b).
The first two output coordinates are even. -/
lemma rotate (a b c d x y z : ℤ) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    let w := 2*(c*b-a*d)*x + 2*(d*b+a*c)*y + (a^2+b^2-c^2-d^2)*z
    ∃ u v : ℤ, u % 2 = 0 ∧ v % 2 = 0 ∧
      u^2+v^2+w^2 = (a^2+b^2+c^2+d^2)^2*(x^2+y^2+z^2) := by
  dsimp only
  refine ⟨(a^2+c^2-d^2-b^2)*x + 2*(c*d-a*b)*y + 2*(c*b+a*d)*z,
          2*(c*d+a*b)*x + (a^2-c^2+d^2-b^2)*y + 2*(d*b-a*c)*z,?_,?_,?_⟩
  · rw [← Int.dvd_iff_emod_eq_zero]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega : (2:ℤ) ∣ x) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · rw [← Int.dvd_iff_emod_eq_zero]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (by omega : (2:ℤ) ∣ y) _)) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · ring

/-- Average over the four quarter-turns of the first two coordinates.
If z starts too small, one of the four new last coordinates suffices. -/
lemma average {p m u v r x y z : ℤ} (row : u^2+v^2+r^2=p^2)
    (bal : 2*r^2 ≤ p^2) (eq : x^2+y^2+z^2=m) (lo : 5*z^2 < m)
    (h₁ : 5*(u*x+v*y+r*z)^2 < p^2*m) (h₂ : 5*(u*(-x)+v*(-y)+r*z)^2 < p^2*m)
    (h₃ : 5*(u*y+v*(-x)+r*z)^2 < p^2*m) (h₄ : 5*(u*(-y)+v*x+r*z)^2 < p^2*m) :
    False := by
  have w : 0 ≤ (2*(u^2+v^2)-p^2)*(x^2+y^2) :=
    mul_nonneg (by linarith only [row,bal]) (by positivity)
  have g := mul_nonneg (sq_nonneg p) (sub_nonneg.mpr lo.le)
  have e := congrArg (fun a : ℤ => p^2*a) eq
  linarith only [w,g,e,h₁,h₂,h₃,h₄,sq_nonneg (r*z)]

lemma spinCone (L : H1) (p : ℕ) (hp : 3 ≤ p) (ho : p % 2 = 1)
    {m x y z : ℤ} (hx : x%2 = 0) (hy : y%2 = 0) (eq : x^2+y^2+z^2=m) :
    ∃ X Y Z : ℤ, X % 2 = 0 ∧ Y % 2 = 0 ∧ X^2+Y^2+Z^2 = (p:ℤ)^2*m ∧
      (p:ℤ)^2*m ≤ 5*Z^2 := by
  by_cases ok : m ≤ 5*z^2
  · refine ⟨p*x,p*y,p*z,?_,?_,?_,?_⟩
    · rw [Int.mul_emod, hx]; simp
    · rw [Int.mul_emod, hy]; simp
    · rw [← eq]; ring
    · linarith only [mul_le_mul_of_nonneg_left ok (sq_nonneg (p:ℤ))]
  obtain ⟨a,b,c,d,ep,bal⟩ := balance L p hp ho
  by_contra! bad
  have fail (i j : ℤ) (hi : i%2 = 0) (hj : j%2 = 0) (ij : i^2+j^2+z^2=m) :
      5*(2*(c*b-a*d)*i + 2*(d*b+a*c)*j + (a^2+b^2-c^2-d^2)*z)^2 < (p:ℤ)^2*m := by
    obtain ⟨u,v,hu,hv,h⟩ := rotate a b c d i j z hi hj
    rw [ep,ij] at h
    exact bad u v _ hu hv h
  exact average (by rw [← ep]; ring) bal eq (lt_of_not_ge ok)
    (fail x y hx hy eq) (fail (-x) (-y) (by omega) (by omega) (by simpa using eq))
    (fail y (-x) hy (by omega) (by rw [neg_sq,add_comm (y^2),eq]))
    (fail (-y) x (by omega) hx (by rw [neg_sq,add_comm (y^2),eq]))

lemma nonsquarefree (L : H1) {N : ℕ} (hn : N % 4 = 1) (hs : ¬Squarefree N) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = N + 4 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,q,rfl⟩ := hs
  have po : p % 2 = 1 := by
    by_contra h
    have pp := mod4sq p
    rw [sq] at pp
    rw [Nat.mul_mod, pp] at hn
    have : p%2 = 0 := by omega
    simp [this] at hn
  have qo : q % 4 = 1 := by
    have pp := mod4sq p
    rw [sq] at pp
    rw [Nat.mul_mod, pp, po, one_mul, Nat.mod_mod] at hn
    exact hn
  obtain ⟨x,y,z,hx,hy,hz⟩ := threeParity L q qo
  obtain ⟨X,Y,Z,hX,hY,hZ,hb⟩ := spinCone L p (by have := hp.two_le; omega) po hx hy hz
  apply fromCone hX hY (c := Z)
  · push_cast
    rwa [← sq]
  · push_cast
    rwa [← sq]

lemma orderThree (a b c : ℕ) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ x^2+y^2+z^2 = a^2+b^2+c^2 := by
  rcases le_total a b with ab|ab
  · rcases le_total b c with bc|bc
    · exact ⟨a,b,c,ab,bc,rfl⟩
    rcases le_total a c with ac|ac
    · exact ⟨a,c,b,ac,bc,by ring⟩
    · exact ⟨c,a,b,ac,ab,by ring⟩
  · rcases le_total a c with ac|ac
    · exact ⟨b,a,c,ab,ac,by ring⟩
    rcases le_total b c with bc|bc
    · exact ⟨b,c,a,bc,ac,by ring⟩
    · exact ⟨c,b,a,bc,ab,by ring⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275656.main := by
  intro L rem n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hd : 4 ∣ n
    · obtain ⟨q,rfl⟩ := hd
      obtain ⟨k,x,y,z,hx,hy,hz⟩ := ih q (by omega) (by omega)
      exact ⟨k+1,x,y,2*z,hx,by omega,by rw [pow_succ,← hz]; ring⟩
    by_cases h : ∃ s t : ℕ, n-1 = 4^s*(8*t+7)
    · have low : 5 ≤ n ∧ n%4 = 1 := by
        obtain ⟨_|s,t,e⟩ := h
        · simp only [pow_zero,one_mul] at e
          omega
        · rw [pow_succ',mul_assoc] at e
          have : 0 < 4^s*(8*t+7) := by positivity
          omega
      let N := n-4
      have eq : n = N+4 := by unfold N; omega
      have hn4 : N%4 = 1 := by omega
      rw [eq]
      by_cases hs : Squarefree N
      · by_cases ht : N%3 = 2
        · obtain ⟨a,b,c,ha,hb,he⟩ := threeParity L N hn4
          obtain ⟨u,v,w,hu,hv,hw,hw'⟩ := reflectCone (by omega) ha hb he (by omega)
          exact fromCone hu hv hw hw'
        · exact rem N hn4 (by rwa [show N+3 = n-1 by omega]) hs ht
      · exact nonsquarefree L hn4 hs
    · obtain ⟨a,b,c,e⟩ := L (n-1) h
      obtain ⟨x,y,z,hx,hy,hz⟩ := orderThree a b c
      exact ⟨0,x,y,z,hx,hy,by rw [pow_zero,one_mul]; omega⟩

end OMA.R_oeis_a275656_R2
