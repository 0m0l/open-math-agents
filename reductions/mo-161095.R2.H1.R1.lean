import OMAReductions.R_mo_161095_R2

/-!
# A simultaneous divisor test for coprime Hikorski minima
Credit: @Falcury

Translate the first pair by the opposite minimum r, and the second by c.
The translated products are (m+1)r² and (m+1)c². Since the original entries
are coprime, every prime power of r goes entirely to one translated entry,
with at least twice its exponent. The same holds for c. Neither square can
go wholly to one entry by the upper bounds.

This leaves two proper unitary divisor pairs and two factorizations of a
single integer m+1. The smaller translated entries are strictly interlaced.
H2 tests the two resulting diagonal quadratic forms without square roots
or modular inverses. At fixed c,r only one m in range can pass the second
form equation modulo c+r.
-/

namespace OMA.R_mo_161095_R2_H1_R1

open OMA.S_mo_161095

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9ea66814e910912854a4eb7ba365827eb16f596/reductions/mo-161095.R2.lean#L33-L55 (via LTS Wiki)
private theorem bounds {a b c : ℕ} (h : IsNontrivialHT a b c) :
    2 ≤ c ∧ c < b ∧ b ≤ a := by
  obtain ⟨⟨hb, hab, he⟩, hn⟩ := h
  have hb2 : 2 ≤ b := by
    by_contra! hl
    have hb1 : b = 1 := by omega
    subst b
    simp only [Nat.mul_one] at he
    have hc : c = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a)
      simpa using he
    exact hn ⟨rfl, hc⟩
  have hc2 : 2 ≤ c := by
    by_contra! hl
    have lim := Nat.mul_le_mul_left (a+b) (show c ≤ 1 by omega)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hb2
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
    subst a b
    nlinarith
  have hcb : c < b := by
    by_contra! hl
    nlinarith [Nat.mul_le_mul_left (a+b) hl, Nat.mul_self_le_mul_self hb2]
  exact ⟨hc2, hcb, hab⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9ea66814e910912854a4eb7ba365827eb16f596/reductions/mo-161095.R2.lean#L501-L523 (via LTS Wiki)
private theorem realize {c S : ℕ} (hc : 2≤c) (hp : 0<S) (hs : (S^2 + 4 - 4*c*S).sqrt^2 + 4*c*S = S^2 + 4) :
    ∃ a b : ℕ, IsNontrivialHT a b c ∧ a+b=S := by
  let z := (S^2+4-4*c*S).sqrt
  change z^2+4*c*S=S^2+4 at hs
  have hprod := Nat.mul_le_mul hc (show 1≤S by omega)
  have hz : z<S := by
    by_contra! e
    nlinarith only [Nat.pow_le_pow_left e 2,hs,hprod]
  have parity (t : ℕ) : t^2%2=t%2 := by
    rw [pow_two,Nat.mul_mod]
    have h := Nat.mod_lt t (by decide : 0<2)
    interval_cases e : t%2 <;> decide
  have par : z%2=S%2 := by
    rw [show 4*c*S=4*(c*S) by ring] at hs
    have hz2 := parity z
    have hs2 := parity S
    omega
  let b := (S-z)/2
  have sum : S=2*b+z := by dsimp [b]; omega
  refine ⟨b+z,b,⟨⟨by omega,by omega,?_⟩,by omega⟩,by omega⟩
  rw [sum] at hs
  nlinarith only [hs]


private theorem entryFacts {a b c : ℕ} (ht : IsNontrivialHT a b c) :
    a.Coprime b ∧ b < 2*c ∧ a < c^2+c := by
  obtain ⟨_,hb,ha⟩ := bounds ht
  have he := ht.1.2.2
  refine ⟨?_,?_,?_⟩
  · have h : a.gcd b ∣ (a+b)*c :=
      dvd_mul_of_dvd_left (dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)) c
    rw [he] at h
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b)).mpr h)
  · by_contra! h
    nlinarith only [he, Nat.mul_le_mul_left a h, Nat.mul_le_mul_right c ha]
  · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show c+1 ≤ b by omega)
    rw [hv] at he
    nlinarith only [he,Nat.mul_le_mul_right v (show c ≤ a by omega)]

private theorem interlace {a b c p q r : ℕ} (ha : IsNontrivialHT a b c)
    (hp : IsNontrivialHT p q r) (hcr : c < r) (hs : p+q ≤ a+b) :
    b+r < q+c := by
  obtain ⟨_,_,hba⟩ := bounds ha
  have hqr := (bounds hp).2.1
  have e := ha.1.2.2
  have f := hp.1.2.2
  by_contra! bad
  zify at e f hs hcr hqr bad hba
  have hh : (0:ℤ) ≤ ((b:ℤ)+r-(q+c))*((a:ℤ)+r-(q+c)) :=
    mul_nonneg (by omega) (by omega)
  have hk : (0:ℤ) ≤ ((q:ℤ)-r)*((a:ℤ)+b-(p+q)+2*((r:ℤ)-c)) :=
    mul_nonneg (by omega) (by omega)
  nlinarith only [hh,hk,e,f,show (c:ℤ)^2 < (r:ℤ)^2 by nlinarith]

private theorem translate {a b c r m : ℕ} (ha : IsNontrivialHT a b c)
    (h : (c+r)*(a+b) = m*r^2+1) : (a+r)*(b+r) = (m+1)*r^2 := by
  nlinarith only [ha.1.2.2,h]

/-- A square in a translated product splits across complementary unitary divisors. -/
def H1 : Prop := ∀ a b n L : ℕ, 0 < n → a.Coprime b →
    a+n < n^2 → b+n < n^2 → (a+n)*(b+n) = L*n^2 →
    ∃ d e U V : ℕ, 1 < d ∧ 1 < e ∧ d.Coprime e ∧ d*e=n ∧
      U*V=L ∧ a+n=d^2*U ∧ b+n=e^2*V

/-- Exclude simultaneous representations with interlaced small summands.
Both forms use coefficients from complementary divisors of m+1. -/
def H2 : Prop := ∀ c r m d e f g U V W X : ℕ, c < r → c.Coprime r →
    4*r < c^2 → 8 < m → m < c+r →
    1 < d → 1 < e → d.Coprime e → d*e=r →
    1 < f → 1 < g → f.Coprime g → f*g=c →
    U*V=m+1 → W*X=m+1 →
    c+r < e^2*V → e^2*V < r+2*c → e^2*V < g^2*X → g^2*X < c+2*r →
    e^2*V ≤ d^2*U → g^2*X ≤ f^2*W →
    (c+r)*(d^2*U + e^2*V) = m*r^2+1 + (c+r)*(2*r) →
    (c+r)*(f^2*W + g^2*X) ≠ m*c^2+1 + (c+r)*(2*c)

theorem main : H1 → H2 → OMA.R_mo_161095_R2.H1 := by
  intro splitSq exclude c r hc hcr cop
  dsimp only
  let T := (((c+r : ℕ) : ZMod (c^2))⁻¹).val
  let m := ((c+r)*T-1)/c^2
  intro hm good
  obtain ⟨_,_,low,high,_,_,_,_,_,left,right⟩ := good
  change 4*r ≤ T at low
  change T < c^2 at high
  change 8 < m at hm
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9ea66814e910912854a4eb7ba365827eb16f596/reductions/mo-161095.R2.lean#L549-L559 (via LTS Wiki)
  have hpos : 0<T := by omega
  have hpos' : 1≤(c+r)*T := Nat.mul_pos (by omega) hpos
  have hmz := ZMod.mul_val_inv (n:=c^2) ((Nat.coprime_self_add_left.mpr cop.symm).pow_right 2)
  have hz : (((c+r)*T-1 : ℕ) : ZMod (c^2))=0 := by
    rw [Nat.cast_sub hpos',Nat.cast_mul,Nat.cast_one]
    exact sub_eq_zero.mpr hmz
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have div : m*c^2+1=(c+r)*T := by
    have hh := Nat.div_mul_cancel hd
    dsimp [m]
    omega
  have hbound : m < c+r := Nat.lt_of_mul_lt_mul_right (show m*c^2 < (c+r)*c^2 by
    have := Nat.mul_lt_mul_of_pos_left high (show 0<c+r by omega)
    omega)
  obtain ⟨a,b,ha,hab⟩ := realize (S:=T+(r-c)*m) hc (Nat.add_pos_left hpos _) left
  obtain ⟨p,q,hp,hpq⟩ := realize (c:=r) (S:=T) (by omega) hpos right
  have sumA : (c+r)*(a+b) = m*r^2+1 := by
    rw [hab]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hcr.le
    rw [hk,Nat.add_sub_cancel_left]
    rw [hk] at div
    nlinarith only [div]
  have sumP : (c+r)*(p+q) = m*c^2+1 := by rw [hpq,div]
  obtain ⟨cab,bb,ba⟩ := entryFacts ha
  obtain ⟨cpq,bq,_⟩ := entryFacts hp
  obtain ⟨_,cb,abe⟩ := bounds ha
  obtain ⟨_,rq,pqe⟩ := bounds hp
  have al : a+r < r^2 := by
    have h : c+1 ≤ r := hcr
    nlinarith only [ba,Nat.mul_le_mul_right c h,Nat.mul_le_mul_left r h]
  obtain ⟨d,e,U,V,hd,he,hde,der,uv,au,bv⟩ := splitSq a b r (m+1)
    (by omega) cab al (by omega) (translate ha sumA)
  obtain ⟨f,g,W,X,hf,hg,hfg,fgc,wx,pw,qx⟩ := splitSq p q c (m+1)
    (by omega) cpq (by omega) (by omega) (translate hp (by rw [add_comm r c]; exact sumP))
  have gap := interlace ha hp hcr (by omega)
  apply exclude c r m d e f g U V W X hcr cop (by omega) hm hbound hd he hde der hf hg hfg fgc
    uv wx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [←au,←bv,show a+r+(b+r)=a+b+2*r by ring,mul_add,sumA]
  · rw [←pw,←qx,show p+c+(q+c)=p+q+2*c by ring,mul_add,sumP]

end OMA.R_mo_161095_R2_H1_R1
