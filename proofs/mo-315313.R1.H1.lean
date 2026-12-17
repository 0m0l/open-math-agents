import OMAReductions.R_mo_315313_R1

/- Adapted from proofs/mo-315313.lean on upstream/main, commit bd173cf2f9.
   SPDX-License-Identifier: Apache-2.0 -/

namespace ClassFiveCollision
open OMA.S_mo_315313

-- Translate centered offsets back to positive natural coordinates.
def shift (p : ℕ) (a : ℤ) : ℕ := ((p : ℤ) + a).toNat

lemma shift_cast (p : ℕ) (a : ℤ) (h : -(p : ℤ) < a) :
    ((shift p a : ℕ) : ℤ) = (p : ℤ) + a :=
  Int.toNat_of_nonneg (by omega)

lemma shift_coprime (p : ℕ) (hp : p.Prime) (a : ℤ)
    (hl : -(p : ℤ) < a) (hu : a < (p : ℤ)) (ha : a ≠ 0) :
    Nat.Coprime (shift p a) p := by
  have hcast := shift_cast p a hl
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rintro ⟨k, hk⟩
  have hpos : 0 < shift p a := by omega
  have hlt : shift p a < 2 * p := by omega
  have hkn : k = 1 := by
    have hkpos : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hk
      omega
    by_contra h
    have hk2 : 2 ≤ k := by omega
    have := Nat.mul_le_mul_left p hk2
    omega
  simp [hkn] at hk
  omega

lemma shift_admissible (p : ℕ) (hp : p.Prime) (a b c : ℤ)
    (hl : -(p : ℤ) < a) (hab : a < b) (hbc : b < c) (hu : c < (p : ℤ))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hs : a + b + c = 0) :
    Admissible p (shift p a, shift p b, shift p c) := by
  have ca := shift_cast p a hl
  have cb := shift_cast p b (by omega)
  have cc := shift_cast p c (by omega)
  change 0 < shift p a ∧ shift p a < shift p b ∧ shift p b < shift p c ∧
    shift p c < 2*p ∧ Nat.Coprime (shift p a) p ∧ Nat.Coprime (shift p b) p ∧
    Nat.Coprime (shift p c) p ∧ shift p a + shift p b + shift p c = 3*p
  exact ⟨by omega, by omega, by omega, by omega,
    shift_coprime p hp a hl (by omega) ha,
    shift_coprime p hp b (by omega) (by omega) hb,
    shift_coprime p hp c (by omega) hu hc, by omega⟩

lemma f_shifted (p : ℕ) (a b c : ℤ)
    (ha : -(p : ℤ) < a) (hb : -(p : ℤ) < b) (hc : -(p : ℤ) < c)
    (hs : a + b + c = 0) :
    f p (shift p a, shift p b, shift p c) =
      ((p : ℚ)^2 + a*b + a*c + b*c) /
      ((p : ℚ) * ((p : ℚ)^2 + a*b + a*c + b*c) + a*b*c) := by
  have hcast (x : ℤ) (hx : -(p : ℤ) < x) :
      (shift p x : ℚ) = (p : ℚ) + x := by
    exact_mod_cast shift_cast p x hx
  have hs' : (a : ℚ) + b + c = 0 := by exact_mod_cast hs
  unfold f
  dsimp only
  rw [hcast a ha, hcast b hb, hcast c hc]
  congr 1
  · linear_combination 2 * (p : ℚ) * hs'
  · linear_combination (p : ℚ)^2 * hs'

def numerator (p a b c : ℤ) : ℤ := p^2+a*b+a*c+b*c

def rawValue (p a b c : ℤ) : ℚ :=
  (numerator p a b c : ℚ) / ((p*numerator p a b c+a*b*c : ℤ) : ℚ)

def valid (p a b c : ℤ) : Prop :=
  (-p<a ∧ a<p) ∧ (-p<b ∧ b<p) ∧ (-p<c ∧ c<p) ∧
    a≠0 ∧ b≠0 ∧ c≠0 ∧ a≠b ∧ a≠c ∧ b≠c ∧ a+b+c=0

lemma rawValue_swapLeft (p a b c : ℤ) : rawValue p a b c = rawValue p b a c := by
  unfold rawValue numerator
  congr 2 <;> ring

lemma rawValue_swapRight (p a b c : ℤ) : rawValue p a b c = rawValue p a c b := by
  unfold rawValue numerator
  congr 2 <;> ring

lemma rawValue_shift (p : ℕ) (a b c : ℤ)
    (ha : -(p : ℤ) < a) (hb : -(p : ℤ) < b) (hc : -(p : ℤ) < c)
    (hs : a+b+c=0) : f p (shift p a, shift p b, shift p c) = rawValue p a b c := by
  rw [f_shifted p a b c ha hb hc hs]
  unfold rawValue numerator
  push_cast
  rfl

lemma realize (p : ℕ) (hp : p.Prime) (a b c : ℤ) (h : valid p a b c) :
    ∃ t, Admissible p t ∧ f p t = rawValue p a b c ∧
      ∀ m, (m = t.1 ∨ m = t.2.1 ∨ m = t.2.2) ↔
        (m = shift p a ∨ m = shift p b ∨ m = shift p c) := by
  rcases h with ⟨⟨la,ua⟩,⟨lb,ub⟩,⟨lc,uc⟩,na,nb,nc,ab,ac,bc,hs⟩
  have ordered (x y z : ℤ) (hlo : -(p : ℤ) < x) (hxy : x<y) (hyz : y<z)
      (hhi : z < (p : ℤ)) (hx : x≠0) (hy : y≠0) (hz : z≠0) (hs' : x+y+z=0)
      (hval : rawValue p x y z = rawValue p a b c)
      (hm : ∀ m, (m=shift p x ∨ m=shift p y ∨ m=shift p z) ↔
        (m=shift p a ∨ m=shift p b ∨ m=shift p c)) :
      ∃ t, Admissible p t ∧ f p t=rawValue p a b c ∧
        ∀ m, (m=t.1 ∨ m=t.2.1 ∨ m=t.2.2) ↔
          (m=shift p a ∨ m=shift p b ∨ m=shift p c) := by
    exact ⟨(shift p x, shift p y, shift p z),
      shift_admissible p hp x y z hlo hxy hyz hhi hx hy hz hs',
      (rawValue_shift p x y z hlo (by omega) (by omega) hs').trans hval, hm⟩
  rcases lt_or_gt_of_ne ab with hab|hba
  · rcases lt_or_gt_of_ne bc with hbc|hcb
    · exact ordered a b c la hab hbc uc na nb nc hs rfl (by tauto)
    · rcases lt_or_gt_of_ne ac with hac|hca
      · exact ordered a c b la hac hcb ub na nc nb (by omega)
          (rawValue_swapRight p a c b) (by tauto)
      · exact ordered c a b lc hca hab ub nc na nb (by omega)
          ((rawValue_swapLeft p c a b).trans (rawValue_swapRight p a c b)) (by tauto)
  · rcases lt_or_gt_of_ne ac with hac|hca
    · exact ordered b a c lb hba hac uc nb na nc (by omega)
        (rawValue_swapLeft p b a c) (by tauto)
    · rcases lt_or_gt_of_ne bc with hbc|hcb
      · exact ordered b c a lb hbc hca ua nb nc na (by omega)
          ((rawValue_swapRight p b c a).trans (rawValue_swapLeft p b a c)) (by tauto)
      · exact ordered c b a lc hcb hba ua nc nb na (by omega)
          ((rawValue_swapLeft p c b a).trans
            ((rawValue_swapRight p b c a).trans (rawValue_swapLeft p b a c))) (by tauto)

lemma raw_den_pos (p a b c : ℤ) (h : valid p a b c) :
    0 < p*numerator p a b c + a*b*c := by
  rcases h with ⟨⟨la,_⟩,⟨lb,_⟩,⟨lc,_⟩,_,_,_,_,_,_,hs⟩
  have he : p*numerator p a b c + a*b*c = (p+a)*(p+b)*(p+c) := by
    unfold numerator
    linear_combination -p^2*hs
  rw [he]
  exact mul_pos (mul_pos (by omega) (by omega)) (by omega)

lemma rawCollision (p : ℕ) (hp : p.Prime) (a b c d e g : ℤ)
    (hs : valid p a b c) (ht : valid p d e g)
    (hd : a≠d) (he : a≠e) (hg : a≠g)
    (hm : a*b*c * numerator p d e g = d*e*g * numerator p a b c) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  obtain ⟨s,hsa,hsf,hsm⟩ := realize p hp a b c hs
  obtain ⟨t,hta,htf,htm⟩ := realize p hp d e g ht
  refine ⟨s,t,hsa,hta,?_,?_⟩
  · intro hst
    have hh := (hsm (shift p a)).mpr (Or.inl rfl)
    rw [hst] at hh
    have inj (x : ℤ) (hx : -(p : ℤ)<x) (h : shift p a=shift p x) : a=x := by
      have h₁ := shift_cast p a hs.1.1
      have h₂ := shift_cast p x hx
      rw [h] at h₁
      omega
    rcases (htm (shift p a)).mp hh with h|h|h
    · exact hd (inj d ht.1.1 h)
    · exact he (inj e ht.2.1.1 h)
    · exact hg (inj g ht.2.2.1.1 h)
  · rw [hsf,htf]
    unfold rawValue
    have hsd : ((p*numerator p a b c+a*b*c : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (raw_den_pos p a b c hs).ne'
    have htd : ((p*numerator p d e g+d*e*g : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (raw_den_pos p d e g ht).ne'
    rw [div_eq_div_iff hsd htd]
    push_cast
    have hh : (a : ℚ)*b*c * (numerator p d e g : ℚ) =
        (d : ℚ)*e*g * (numerator p a b c : ℚ) := by exact_mod_cast hm
    linear_combination -hh

lemma valid_scale {p n a b c : ℤ} (hn : 0<n) (h : valid (n*p) (n*a) (n*b) (n*c)) :
    valid p a b c := by
  rcases h with ⟨⟨la,ua⟩,⟨lb,ub⟩,⟨lc,uc⟩,na,nb,nc,ab,ac,bc,hs⟩
  rw [← mul_neg] at la lb lc
  refine ⟨⟨(mul_lt_mul_iff_of_pos_left hn).mp la,(mul_lt_mul_iff_of_pos_left hn).mp ua⟩,
    ⟨(mul_lt_mul_iff_of_pos_left hn).mp lb,(mul_lt_mul_iff_of_pos_left hn).mp ub⟩,
    ⟨(mul_lt_mul_iff_of_pos_left hn).mp lc,(mul_lt_mul_iff_of_pos_left hn).mp uc⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    exact na (mul_zero _)
  · rintro rfl
    exact nb (mul_zero _)
  · rintro rfl
    exact nc (mul_zero _)
  · rintro rfl
    exact ab rfl
  · rintro rfl
    exact ac rfl
  · rintro rfl
    exact bc rfl
  · apply mul_left_cancel₀ hn.ne'
    simpa only [mul_add, mul_zero] using hs

lemma scaledCollision (p : ℕ) (hp : p.Prime) (n A B C D E G : ℤ) (hn : 0<n)
    (hs : valid (n*p) A B C) (ht : valid (n*p) D E G)
    (ha : n∣A) (hb : n∣B) (hc : n∣C) (hd : n∣D) (he : n∣E) (hg : n∣G)
    (hAD : A≠D) (hAE : A≠E) (hAG : A≠G)
    (hm : A*B*C * numerator (n*p) D E G = D*E*G * numerator (n*p) A B C) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  obtain ⟨d,rfl⟩ := hd
  obtain ⟨e,rfl⟩ := he
  obtain ⟨g,rfl⟩ := hg
  refine rawCollision p hp a b c d e g (valid_scale hn hs) (valid_scale hn ht) ?_ ?_ ?_ ?_
  · rintro rfl
    exact hAD rfl
  · rintro rfl
    exact hAE rfl
  · rintro rfl
    exact hAG rfl
  · apply mul_left_cancel₀ (pow_ne_zero 5 hn.ne')
    calc
      _ = n*a*(n*b)*(n*c) * numerator (n*p) (n*d) (n*e) (n*g) := by unfold numerator; ring
      _ = _ := hm
      _ = _ := by unfold numerator; ring

def quad (a b c x y : ℤ) : ℤ := a*x^2+b*x*y+c*y^2

lemma quad_mod (a b c x y n : ℤ) :
    quad a b c x y % n = quad a b c (x%n) (y%n) % n := by
  have hx := (Int.mod_modEq x n).symm
  have hy := (Int.mod_modEq y n).symm
  exact (((hx.pow 2).mul_left a).add ((hx.mul_left b).mul hy)).add ((hy.pow 2).mul_left c)

lemma quad_dvd (a b c x y n r s : ℤ) (hx : x%n=r) (hy : y%n=s)
    (h : n∣quad a b c r s) : n∣quad a b c x y := by
  rw [Int.dvd_iff_emod_eq_zero, quad_mod, hx, hy]
  exact Int.emod_eq_zero_of_dvd h

-- Each nonzero resultant for a coordinate or coordinate difference divides this constant.
def resultantModulus : ℕ := 2^12 * 3^10 * 5^5 * 7^3 * 17 * 19 * 23 * 71

lemma prime_avoids_resultant (p : ℕ) (hp : p.Prime) (h : 11<p)
    (h17 : p≠17) (h19 : p≠19) (h23 : p≠23) (h71 : p≠71) : ¬ p∣resultantModulus := by
  have small (q k : ℕ) (hq : 0<q) (hql : q≤11) : ¬ p∣q^k := by
    intro hd
    have := Nat.le_of_dvd hq (hp.dvd_of_dvd_pow hd)
    omega
  have big (q : ℕ) (hq : q.Prime) (hne : p≠q) : ¬ p∣q := by
    rwa [Nat.prime_dvd_prime_iff_eq hp hq]
  simp only [resultantModulus, hp.dvd_mul, small 2 12 (by norm_num) (by norm_num),
    small 3 10 (by norm_num) (by norm_num), small 5 5 (by norm_num) (by norm_num),
    small 7 3 (by norm_num) (by norm_num), big 17 (by norm_num) h17, big 19 (by norm_num) h19,
    big 23 (by norm_num) h23, big 71 (by norm_num) h71, or_self, not_false_eq_true]

lemma norm_y_not_dvd (p : ℕ) (hp : p.Prime) (D x y s : ℤ) (hs : s=1 ∨ s=-1)
    (hn : x^2-D*y^2=s*(p : ℤ)) : ¬ (p : ℤ)∣y := by
  let : Fact p.Prime := ⟨hp⟩
  intro hy
  have hzc := congrArg (fun z : ℤ => (z : ZMod p)) hn
  have hyz := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr hy
  push_cast at hzc
  simp [hyz] at hzc
  have hxd := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hzc
  obtain ⟨X,hX⟩ := hxd
  obtain ⟨Y,hY⟩ := hy
  have hd : (p : ℤ)^2 ∣ (p : ℤ) := by
    refine ⟨s*(X^2-D*Y^2), ?_⟩
    rw [hX,hY] at hn
    rcases hs with rfl|rfl <;> nlinarith only [hn]
  have hh : p^2 ∣ p := by exact_mod_cast hd
  have hp2 := hp.two_le
  have h := Nat.le_of_dvd hp.pos hh
  nlinarith only [h, hp2, Nat.mul_le_mul_left p hp2]

-- A vanishing quadratic at the norm representation forces its resultant to vanish modulo p.
lemma quad_ne (p : ℕ) (hp : p.Prime) (D x y a b c : ℤ)
    (hxy : (p : ℤ)∣x^2-D*y^2) (hy : ¬ (p : ℤ)∣y)
    (havoid : ¬ p∣resultantModulus)
    (hc : ((D*a+c)^2 - D*b^2).natAbs ∣ resultantModulus) : quad a b c x y ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  intro habc
  have hY : (y : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
  have he : (x : ZMod p)^2 - (D : ZMod p)*(y : ZMod p)^2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2-D*y^2) p).mpr hxy
  have hq : (a : ZMod p)*(x : ZMod p)^2 + (b : ZMod p)*x*y + (c : ZMod p)*(y : ZMod p)^2 = 0 := by
    unfold quad at habc
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) habc
  have h : (b : ZMod p)*x + ((D : ZMod p)*a+c)*y = 0 := by
    apply mul_left_cancel₀ hY
    linear_combination hq - (a : ZMod p)*he
  have hR : (((D : ZMod p)*a+c)^2 - (D : ZMod p)*(b : ZMod p)^2) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hY)
    linear_combination (((D : ZMod p)*a+c)*y-(b : ZMod p)*x)*h + (b : ZMod p)^2*he
  have hd : (p : ℤ) ∣ (D*a+c)^2 - D*b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    exact_mod_cast hR
  exact havoid (dvd_trans (Int.natCast_dvd.mp hd) hc)

def safeCoeffs (D a b c : ℤ) : Prop :=
  ((D*a+c)^2-D*b^2).natAbs ∣ resultantModulus ∨ (a≠0 ∧ b=0 ∧ c=-(D*a))

lemma safe_quad_ne (p : ℕ) (hp : p.Prime) (D x y s : ℤ)
    (hs : s=1 ∨ s=-1) (hn : x^2-D*y^2=s*(p : ℤ)) (havoid : ¬p∣resultantModulus) :
    ∀ a b c, safeCoeffs D a b c → quad a b c x y ≠ 0 := by
  intro a b c hc
  rcases hc with hc|⟨ha,rfl,rfl⟩
  · exact quad_ne p hp D x y a b c ⟨s,by simpa [mul_comm] using hn⟩
      (norm_y_not_dvd p hp D x y s hs hn) havoid hc
  · have he : quad a 0 (-(D*a)) x y = a*(s*(p : ℤ)) := by
      unfold quad
      linear_combination a*hn
    rw [he]
    have hsn : s≠0 := by rcases hs with rfl|rfl <;> norm_num
    have hpn : (p : ℤ)≠0 := by exact_mod_cast hp.ne_zero
    exact mul_ne_zero ha (mul_ne_zero hsn hpn)

lemma quad_diff_ne (x y a b c d e g : ℤ)
    (h : quad (a-d) (b-e) (c-g) x y ≠ 0) : quad a b c x y ≠ quad d e g x y := by
  intro he
  apply h
  unfold quad at he ⊢
  linear_combination he

lemma norm_axes (D p : ℕ) (hp : p.Prime) (hD : 2≤D) (hDp : D<p)
    (s x y : ℤ) (hs : s=1 ∨ s=-1) (hn : x^2-(D : ℤ)*y^2=s*(p : ℤ)) :
    x≠0 ∧ y≠0 := by
  have ha : (x^2-(D : ℤ)*y^2).natAbs=p := by rw [hn]; rcases hs with rfl|rfl <;> simp
  constructor
  · intro h
    have he : D*(y.natAbs)^2=p := by simpa [h,Int.natAbs_mul,Int.natAbs_pow] using ha
    have hd : D∣p := ⟨y.natAbs^2,he.symm⟩
    exact (Nat.ne_of_lt hDp) ((Nat.dvd_prime_two_le hp hD).mp hd)
  · intro h
    have he : x.natAbs^2=p := by simpa [h,Int.natAbs_pow] using ha
    have hd : x.natAbs∣p := ⟨x.natAbs,by simpa [pow_two] using he.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hd with e|e
    · rw [e] at he
      have := hp.two_le
      norm_num at he
      omega
    · rw [e] at he
      have := Nat.mul_le_mul_left p hp.two_le
      simp only [pow_two] at he
      omega

-- Minimize the positive second coordinate so a norm-preserving step gives interval bounds.
lemma min_norm (D p : ℕ) (hp : p.Prime) (hD : 2≤D) (hDp : D<p)
    (s : ℤ) (hs : s=1 ∨ s=-1)
    (hex : ∃ x y : ℤ, x^2-(D : ℤ)*y^2=s*(p : ℤ)) :
    ∃ x y : ℤ, 0<x ∧ 0<y ∧ x^2-(D : ℤ)*y^2=s*(p : ℤ) ∧
      ∀ a b : ℤ, a^2-(D : ℤ)*b^2=s*(p : ℤ) → y≤|b| := by
  classical
  let P (n : ℕ) := 0<n ∧ ∃ x : ℤ, 0<x ∧ x^2-(D : ℤ)*(n : ℤ)^2=s*(p : ℤ)
  have qualify (a b : ℤ) (h : a^2-(D : ℤ)*b^2=s*(p : ℤ)) : P b.natAbs := by
    have hne := norm_axes D p hp hD hDp s a b hs h
    refine ⟨Int.natAbs_pos.mpr hne.2,|a|,abs_pos.mpr hne.1,?_⟩
    simpa only [Int.natCast_natAbs,sq_abs] using h
  have hP : ∃ n, P n := by
    obtain ⟨x,y,h⟩ := hex
    exact ⟨y.natAbs,qualify x y h⟩
  obtain ⟨hy,x,hx,hn⟩ := Nat.find_spec hP
  refine ⟨x,Nat.find hP,hx,by exact_mod_cast hy,hn,?_⟩
  intro a b hab
  have h := Nat.find_min' hP (qualify a b hab)
  simpa only [Int.natCast_natAbs] using (show ((Nat.find hP : ℕ) : ℤ) ≤ (b.natAbs : ℤ) by exact_mod_cast h)

lemma norm_descent_bound (D x y s p u v : ℤ) (hn : x^2-D*y^2=s*p)
    (hmin : ∀ a b : ℤ, a^2-D*b^2=s*p → y≤|b|) (huv : u^2-D*v^2=1) :
    ¬ (-y < u*y-v*x ∧ u*y-v*x<y) := by
  intro hshort
  have h : (u*x-D*v*y)^2-D*(u*y-v*x)^2=s*p := calc
    _ = (u^2-D*v^2)*(x^2-D*y^2) := by ring
    _ = _ := by rw [huv, hn, one_mul]
  exact (not_lt_of_ge (hmin _ _ h)) (abs_lt.mpr hshort)

lemma norm_mod_three (D p s x y : ℤ) (hD : D=3 ∨ D=6) (hp : p%3≠0)
    (hs : s=1 ∨ s=-1) (hn : x^2-D*y^2=s*p) : x%3≠0 ∧ (s*p)%3=1 := by
  have hm := quad_mod 1 0 (-D) x y 3
  have hl : quad 1 0 (-D) x y = s*p := by unfold quad; linarith only [hn]
  rw [hl] at hm
  have hrl : 0≤x%3 := by omega
  have hru : x%3<3 := by omega
  have htl : 0≤y%3 := by omega
  have htu : y%3<3 := by omega
  generalize hx : x%3=r at hm hrl hru ⊢
  generalize hy : y%3=t at hm htl htu
  rcases hD with rfl|rfl <;> interval_cases r <;> interval_cases t <;>
    norm_num [quad] at hm ⊢ <;> rcases hs with rfl|rfl <;> omega

lemma norm_six_parity (x y : ℤ) (h : (x^2-6*y^2)%4=3) : x%2=1 ∧ y%2=1 := by
  have hm := quad_mod 1 0 (-6) x y 4
  have hl : quad 1 0 (-6) x y = x^2-6*y^2 := by unfold quad; ring
  rw [hl,h] at hm
  have hrl : 0≤x%4 := by omega
  have hru : x%4<4 := by omega
  have htl : 0≤y%4 := by omega
  have htu : y%4<4 := by omega
  generalize hx : x%4=r at hm hrl hru
  generalize hy : y%4=t at hm htl htu
  interval_cases r <;> interval_cases t <;> norm_num [quad] at hm <;> omega

-- Collision templates for D = 6. The negative norm splits at 2*x = 3*y.
lemma sixNegLow (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<x) (hv : 0<3*y-2*x)
    (hpX : (p : ℤ) = (-1)*(x^2-6*y^2)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-6*y^2=(-1)*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 6 x y (-1) (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad (-3) 8 (-4) x y
  let b := quad 1 (-4) 5 x y
  let c := quad 2 (-4) (-1) x y
  let d := quad (-3) 11 (-6) x y
  let e := quad 1 (-4) 0 x y
  let g := quad 2 (-7) 6 x y
  have bounds :
      (-(1*(p : ℤ)) < a ∧ a < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < b ∧ b < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < c ∧ c < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < d ∧ d < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < e ∧ e < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < g ∧ g < 1*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (1 : ℤ)∣a := one_dvd _
  have bInt : (1 : ℤ)∣b := one_dvd _
  have cInt : (1 : ℤ)∣c := one_dvd _
  have dInt : (1 : ℤ)∣d := one_dvd _
  have eInt : (1 : ℤ)∣e := one_dvd _
  have gInt : (1 : ℤ)∣g := one_dvd _
  have aNe0 : a ≠ 0 := hne (-3) 8 (-4) (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne 1 (-4) 5 (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne 2 (-4) (-1) (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne (-3) 11 (-6) (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 1 (-4) 0 (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne 2 (-7) 6 (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y (-3) 8 (-4) 1 (-4) 5 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y (-3) 8 (-4) 2 (-4) (-1) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y 1 (-4) 5 2 (-4) (-1) (by
      apply hne; exact Or.inr (by norm_num))
  have dNeE : d ≠ e :=
    quad_diff_ne x y (-3) 11 (-6) 1 (-4) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y (-3) 11 (-6) 2 (-7) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 1 (-4) 0 2 (-7) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeD : a ≠ d :=
    quad_diff_ne x y (-3) 8 (-4) (-3) 11 (-6) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y (-3) 8 (-4) 1 (-4) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y (-3) 8 (-4) 2 (-7) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 1 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

lemma sixNegHigh (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<2*x-3*y) (hv : 0<2*y-x)
    (hpX : (p : ℤ) = (-1)*(x^2-6*y^2))
    (r s : ℤ) (hx : x%2=r) (hy : y%2=s)
    (hdiv : 2 ∣ quad (-12) 55 (-63) r s ∧
      2 ∣ quad 2 (-5) 3 r s ∧
      2 ∣ quad 10 (-50) 60 r s ∧
      2 ∣ quad (-5) 17 (-12) r s ∧
      2 ∣ quad 2 (-10) 12 r s ∧
      2 ∣ quad 3 (-7) 0 r s) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-6*y^2=(-1)*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 6 x y (-1) (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad (-12) 55 (-63) x y
  let b := quad 2 (-5) 3 x y
  let c := quad 10 (-50) 60 x y
  let d := quad (-5) 17 (-12) x y
  let e := quad 2 (-10) 12 x y
  let g := quad 3 (-7) 0 x y
  rcases hdiv with ⟨haD,hbD,hcD,hdD,heD,hgD⟩
  have bounds :
      (-(2*(p : ℤ)) < a ∧ a < 2*(p : ℤ)) ∧
      (-(2*(p : ℤ)) < b ∧ b < 2*(p : ℤ)) ∧
      (-(2*(p : ℤ)) < c ∧ c < 2*(p : ℤ)) ∧
      (-(2*(p : ℤ)) < d ∧ d < 2*(p : ℤ)) ∧
      (-(2*(p : ℤ)) < e ∧ e < 2*(p : ℤ)) ∧
      (-(2*(p : ℤ)) < g ∧ g < 2*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (2 : ℤ)∣a := quad_dvd (-12) 55 (-63) x y 2 r s hx hy haD
  have bInt : (2 : ℤ)∣b := quad_dvd 2 (-5) 3 x y 2 r s hx hy hbD
  have cInt : (2 : ℤ)∣c := quad_dvd 10 (-50) 60 x y 2 r s hx hy hcD
  have dInt : (2 : ℤ)∣d := quad_dvd (-5) 17 (-12) x y 2 r s hx hy hdD
  have eInt : (2 : ℤ)∣e := quad_dvd 2 (-10) 12 x y 2 r s hx hy heD
  have gInt : (2 : ℤ)∣g := quad_dvd 3 (-7) 0 x y 2 r s hx hy hgD
  have aNe0 : a ≠ 0 := hne (-12) 55 (-63) (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne 2 (-5) 3 (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne 10 (-50) 60 (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne (-5) 17 (-12) (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 2 (-10) 12 (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne 3 (-7) 0 (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y (-12) 55 (-63) 2 (-5) 3 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y (-12) 55 (-63) 10 (-50) 60 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y 2 (-5) 3 10 (-50) 60 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeE : d ≠ e :=
    quad_diff_ne x y (-5) 17 (-12) 2 (-10) 12 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y (-5) 17 (-12) 3 (-7) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 2 (-10) 12 3 (-7) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeD : a ≠ d :=
    quad_diff_ne x y (-12) 55 (-63) (-5) 17 (-12) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y (-12) 55 (-63) 2 (-10) 12 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y (-12) 55 (-63) 3 (-7) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 2 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

lemma sq_lt_to_lt (a b : ℤ) (ha : 0≤a) (hb : 0≤b) (h : a^2<b^2) : a<b := by
  by_contra! hg
  nlinarith only [h, mul_nonneg (show 0≤a-b by omega) (show 0≤a+b by omega)]

end ClassFiveCollision

open OMA.S_mo_315313 ClassFiveCollision

theorem OMA.solution : OMA.R_mo_315313_R1.H1 := by
  intro p hp large cls _ _ _ _ _ _ _ _
  by_cases h29 : p = 29
  · subst p
    refine ⟨(3,30,54),(9,36,42),?_,?_,?_,?_⟩ <;> norm_num [Admissible,Nat.Coprime,f]
  have hM := prime_avoids_resultant p hp large (by omega) (by omega) (by omega) (by omega)
  have roots := TripleCollisions.exists_sq_six hp large (Or.inl cls)
  obtain ⟨a,b,hab⟩ := Norm6.represent hp large roots
  have seed : a^2-6*b^2=(-1)*(p : ℤ) := by
    rcases hab with pos | neg
    · have h := (norm_mod_three 6 p 1 a b (Or.inr rfl) (by omega)
          (Or.inl rfl) (by simpa using pos)).2
      omega
    · simpa using neg
  obtain ⟨x,y,hx,hy,hn,hmin⟩ := min_norm 6 p hp (by norm_num) (by omega) (-1)
    (Or.inr rfl) ⟨a,b,seed⟩
  change x^2-6*y^2=(-1)*(p : ℤ) at hn
  have hparen : (x^2-6*y^2)%4=3 := by rw [hn]; omega
  obtain ⟨hx2,hy2⟩ := norm_six_parity x y hparen
  have hp0 : (0 : ℤ)<p := by exact_mod_cast hp.pos
  have hxy : x<3*y := sq_lt_to_lt x (3*y) hx.le (by omega)
    (by nlinarith only [hn,hp0,sq_nonneg y])
  have hd := norm_descent_bound 6 x y (-1) p 5 2 hn hmin (by norm_num)
  have hlt : x<2*y := by omega
  have hpr : (p : ℤ)=(-1)*(x^2-6*y^2) := by linarith only [hn]
  by_cases hh : 2*x<3*y
  · exact sixNegLow p hp hM x y hx (by omega) hpr
  · exact sixNegHigh p hp hM x y (by omega) (by omega) hpr 1 1 hx2 hy2 (by norm_num [quad])
