import OMAReductions.R_oeis_a088677_R1

/-!
For a representation let s be the sum of the squares of the two bases. Its complementary
factor is the homogenized twelfth cyclotomic polynomial. Two representations give
incomparable divisors s in the interval N < s³ < 4N. Each divisor has an integer
square test recovering the two bases. For sixth-power-free N, two distinct primes
congruent to one modulo twelve are necessary. Semiprimes admit at most one representation.
-/

namespace OMA.R_oeis_a088677_R1_H2_R1

lemma cofactor_identity {a b : ℕ} (hab : a ≤ b) :
    ((b^2 - a^2)^2 + (a*b)^2 : ℕ) + (a*b)^2 = a^4 + b^4 := by
  zify [Nat.pow_le_pow_left hab 2]
  ring

lemma factor {a b : ℕ} (hab : a ≤ b) : (a^2 + b^2 : ℕ) * ((b^2 - a^2)^2 + (a*b)^2 : ℕ) = (a^6 + b^6 : ℕ) := by
  have h := cofactor_identity hab
  nlinarith only [congrArg ((a^2+b^2)*·) h]

lemma discr (a b : ℕ) : (a^6 + b^6 : ℕ) + 3 * (a^2 + b^2 : ℕ) * (a*b)^2 = ((a^2 + b^2 : ℕ))^3 := by
  ring

lemma short_interval {a b : ℕ} (ha : 0<a) (hab : a<b) :
    (a^6 + b^6 : ℕ) < ((a^2 + b^2 : ℕ))^3 ∧ ((a^2 + b^2 : ℕ))^3 < 4*(a^6 + b^6 : ℕ) := by
  have hb : 0 < b := by omega
  have hs : 0 < (a^2 + b^2 : ℕ) := by positivity
  constructor
  · have hp : 0 < 3* (a^2 + b^2 : ℕ) * (a*b)^2 := by positivity
    linarith only [discr a b,hp]
  · have hh : a^2 < b^2 := Nat.pow_lt_pow_left hab (by decide)
    have hd : 0 < b^2-a^2 := by omega
    have hp : 0 < 3*(a^2 + b^2 : ℕ) * (b^2-a^2)^2 := by positivity
    have hi : ((a^2 + b^2 : ℕ))^3 + 3*(a^2 + b^2 : ℕ) * (b^2-a^2)^2 = 4*(a^6 + b^6 : ℕ) := by
      zify [Nat.pow_le_pow_left hab.le 2]
      ring
    omega

lemma recover {a b c d : ℕ} (hab : a<b) (hcd : c<d)
    (hs : (a^2 + b^2 : ℕ) = (c^2 + d^2 : ℕ)) (hn : (a^6 + b^6 : ℕ) = (c^6 + d^6 : ℕ)) :
    a=c ∧ b=d := by
  have hpos : 0 < 3*(c^2 + d^2 : ℕ) := by
    have : 0 < d := by omega
    positivity
  have he := discr a b
  rw [hs,hn] at he
  have hm : (a*b)^2 = (c*d)^2 := Nat.eq_of_mul_eq_mul_left hpos
    (by linarith only [he,discr c d])
  have hprod := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hm
  have hsum : a+b = c+d := by
    apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    nlinarith
  have hsumZ : (a:ℤ)+b = c+d := by exact_mod_cast hsum
  have hprodZ : (a:ℤ)*b = c*d := by exact_mod_cast hprod
  have hzero : ((a:ℤ)-c)*(a-d)=0 := by
    nlinarith only [congrArg ((a:ℤ)*·) hsumZ,hprodZ]
  rcases mul_eq_zero.mp hzero with h|h <;> omega

lemma divisors_incomparable {N u v : ℕ} (hu : N<u^3) (hv : v^3<4*N)
    (huv : u<v) : ¬ u ∣ v := by
  rintro ⟨k,rfl⟩
  have hk : 2 ≤ k := by
    by_contra! hn
    interval_cases k <;> simp_all
  have hh : (2*u)^3 ≤ (u*k)^3 := Nat.pow_le_pow_left (by nlinarith) 3
  nlinarith

lemma bigger_cofactor {a b : ℕ} (ha : 0<a) (hab : a<b) : (a^2 + b^2 : ℕ) < ((b^2 - a^2)^2 + (a*b)^2 : ℕ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hab
  subst b
  zify [Nat.pow_le_pow_left hab.le 2]
  rw [←sub_pos]
  ring_nf
  positivity

lemma no_root_two : ∀ t : ZMod 2, t^4+1≠t^2 := by decide
lemma no_root_three : ∀ t : ZMod 3, t^4+1≠t^2 := by decide
lemma order_twelve {p : ℕ} (hp : p.Prime) (x : ZMod p) (hx : x^4+1=x^2) :
    orderOf x=12 ∧ p%12=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact no_root_two x hx
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact no_root_three x hx
  have nz2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)))
  have nz3 : (3 : ZMod p) ≠ 0 := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)))
  have h6 : x^6 = -1 := by linear_combination (x^2+1)*hx
  have h12 : x^12=1 := calc
    x^12 = (x^6)^2 := by ring
    _ = 1 := by rw [h6]; norm_num
  have nh6 : x^6 ≠ 1 := by
    intro h
    apply nz2
    linear_combination h6 - h
  have nh4 : x^4 ≠ 1 := by
    intro h
    have he2 : x^2=2 := by linear_combination h - hx
    have he4 : (4 : ZMod p)=1 := calc
      (4 : ZMod p) = (x^2)^2 := by rw [he2]; norm_num
      _ = x^4 := by ring
      _ = 1 := h
    apply nz3
    linear_combination he4
  have horder : orderOf x=12 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) h12
    intro q hq hdiv
    have hq12 : q=2 ∨ q=3 := by
      rw [show (12 : ℕ) = 2^2*3 from rfl] at hdiv
      rcases hq.dvd_mul.mp hdiv with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
    rcases hq12 with rfl|rfl
    · exact nh6
    · exact nh4
  have hx0 : x≠0 := by rintro rfl; simp at hx
  have hd := ZMod.orderOf_dvd_card_sub_one hx0
  rw [horder] at hd
  have := hp.two_le
  exact ⟨horder, by omega⟩

lemma cofactor_primes {a b p : ℕ} (hab : a≤b) (hg : Nat.Coprime a b)
    (hp : p.Prime) (hdiv : p ∣ ((b^2 - a^2)^2 + (a*b)^2 : ℕ)) : p%12=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have hi : (((b^2 - a^2)^2 + (a*b)^2 : ℕ) : ZMod p) + ((a:ZMod p)*b)^2 = (a:ZMod p)^4+(b:ZMod p)^4 := by
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) (cofactor_identity hab)
    push_cast at hh ⊢
    exact hh
  rw [h0, zero_add] at hi
  have hb : (b : ZMod p) ≠ 0 := by
    intro h
    have ha : (a : ZMod p)=0 := by simpa [h] using hi.symm
    have hboth := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp ha)
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
    rw [show a.gcd b=1 from hg] at hboth
    exact hp.not_dvd_one hboth
  apply (order_twelve hp ((a:ZMod p)/b) ?_).2
  field_simp
  linear_combination -hi

lemma side_sq {a b : ℕ} (hab : a≤b) :
    ((a^2 + b^2 : ℕ))^2 = ((b^2 - a^2)^2 + (a*b)^2 : ℕ) + 3*(a*b)^2 := by
  have h := cofactor_identity hab
  nlinarith only [h]

lemma coprime_factors {a b : ℕ} (hab : a≤b) (hg : Nat.Coprime a b) :
    Nat.Coprime ((a^2 + b^2 : ℕ)) (((b^2 - a^2)^2 + (a*b)^2 : ℕ)) := by
  by_contra hn
  obtain ⟨p,hp,hs,hq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hm := cofactor_primes hab hg hp hq
  have hp3 : ¬p ∣ 3 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    omega
  have hs2 : p ∣ ((a^2 + b^2 : ℕ))^2 := dvd_pow hs (by decide)
  rw [side_sq hab] at hs2
  have habp := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ((Nat.dvd_add_iff_right hq).mpr hs2)).resolve_left hp3)
  have hb := hp.dvd_mul.mp habp
  have both : p ∣ a ∧ p ∣ b := by
    rcases hb with h|h
    · exact ⟨h,hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right (dvd_pow h (by decide : 2≠0))).mpr hs)⟩
    · exact ⟨hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_pow h (by decide : 2≠0))).mpr hs),h⟩
  have hc := Nat.dvd_gcd both.1 both.2
  rw [show Nat.gcd a b=1 from hg] at hc
  exact hp.not_dvd_one hc

lemma crossing_prime {u v q r : ℕ} (he : u*q=v*r) (hnd : ¬u∣v) :
    ∃ p, p.Prime ∧ p∣u ∧ p∣r := by
  apply Nat.Prime.not_coprime_iff_dvd.mp
  intro hc
  apply hnd
  apply hc.dvd_of_dvd_mul_right
  rw [←he]
  exact dvd_mul_right _ _

lemma two_prime_witness {a b c d : ℕ}
    (ha : 0<a) (hab : a<b) (hc : 0<c) (hcd : c<d)
    (hg : a.Coprime b) (hg' : c.Coprime d) (hn : (a^6 + b^6 : ℕ)=(c^6 + d^6 : ℕ))
    (hord : (a^2 + b^2 : ℕ) < (c^2 + d^2 : ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%12=1 ∧ q%12=1 ∧ p∣(a^6 + b^6 : ℕ) ∧ q∣(a^6 + b^6 : ℕ) := by
  have he : (a^2 + b^2 : ℕ) * ((b^2 - a^2)^2 + (a*b)^2 : ℕ) = (c^2 + d^2 : ℕ) * ((d^2 - c^2)^2 + (c*d)^2 : ℕ) := by
    rw [factor hab.le,factor hcd.le,hn]
  have hdv := divisors_incomparable ((short_interval ha hab).1)
    (by rw [hn]; exact (short_interval hc hcd).2) hord
  have hpos : 0 < (a^2 + b^2 : ℕ) := by positivity
  have hdv' : ¬ (c^2 + d^2 : ℕ) ∣ (a^2 + b^2 : ℕ) := fun h => (not_le_of_gt hord) (Nat.le_of_dvd hpos h)
  obtain ⟨p,hp,hpu,hpr⟩ := crossing_prime he hdv
  obtain ⟨q,hq,hqv,hqq⟩ := crossing_prime he.symm hdv'
  have hne : p ≠ q := by
    rintro rfl
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hqv,hpr⟩) (coprime_factors hcd.le hg')
  refine ⟨p,q,hp,hq,hne,cofactor_primes hcd.le hg' hp hpr,cofactor_primes hab.le hg hq hqq,?_,?_⟩
  · rw [←factor hab.le]; exact dvd_mul_of_dvd_left hpu _
  · rw [←factor hab.le]; exact dvd_mul_of_dvd_right hqq _

lemma divides_sixth {a b p : ℕ} (ha : p∣a) (hb : p∣b) : p^6∣(a^6 + b^6 : ℕ) :=
  dvd_add (pow_dvd_pow_of_dvd ha 6) (pow_dvd_pow_of_dvd hb 6)

lemma primitive_of_sixth_free {a b : ℕ} (hf : ∀ p : ℕ, p.Prime → ¬p^6∣(a^6 + b^6 : ℕ)) :
    a.Coprime b := by
  by_contra h
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hf p hp (divides_sixth ha hb)

lemma square_tests {a b : ℕ} (ha : 0<a) (hab : a<b) :
    let s := (a^2 + b^2 : ℕ)
    let q := (a^6 + b^6 : ℕ) / s
    let k := Nat.sqrt ((s^2-q)/3)
    0<k ∧ 2*k<s ∧ 3*k^2+q=s^2 ∧ IsSquare (s+2*k) ∧ IsSquare (s-2*k) := by
  have hs : 0<(a^2 + b^2 : ℕ) := by positivity
  have hq : (a^6 + b^6 : ℕ) / (a^2 + b^2 : ℕ) = ((b^2 - a^2)^2 + (a*b)^2 : ℕ) := by
    rw [←factor hab.le,Nat.mul_div_cancel_left _ hs]
  have h := cofactor_identity hab.le
  have he : ((a^2 + b^2 : ℕ))^2=((b^2 - a^2)^2 + (a*b)^2 : ℕ)+3*(a*b)^2 := by nlinarith only [h]
  have hsub : ((a^2 + b^2 : ℕ))^2 - ((b^2 - a^2)^2 + (a*b)^2 : ℕ)=3*(a*b)^2 := by omega
  have hroot : Nat.sqrt ((((a^2 + b^2 : ℕ))^2-(a^6 + b^6 : ℕ) / (a^2 + b^2 : ℕ))/3)=a*b := by
    rw [hq,hsub,Nat.mul_div_cancel_left _ (by decide : 0<3),Nat.sqrt_eq']
  dsimp only
  rw [hroot,hq]
  have hgap : (b-a)^2+2*(a*b)=(a^2 + b^2 : ℕ) := by
    zify [hab.le]
    ring
  have hg : 0 < (b-a)^2 := pow_pos (Nat.sub_pos_of_lt hab) 2
  have hb : 0<b := lt_trans ha hab
  refine ⟨Nat.mul_pos ha hb,by omega,by omega,⟨a+b,?_⟩,⟨b-a,?_⟩⟩
  · ring
  · rw [←sq]
    omega

lemma three_mod_four_forces_common {p a b : ℕ}
    (hp : p.Prime) (h3 : p%4=3) (hpN : p∣(a^6 + b^6 : ℕ)) : p∣a ∧ p∣b := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : (a:ZMod p)^6+(b:ZMod p)^6=0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hpN
  have he : ((a:ZMod p)^3)^2 = -((b:ZMod p)^3)^2 := by linear_combination hz
  have hb : (b:ZMod p)=0 := by
    by_contra h
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (pow_ne_zero 3 h) he) h3
  have ha : (a:ZMod p)=0 := by simpa [hb] using hz
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp ha,(ZMod.natCast_eq_zero_iff _ _).mp hb⟩

lemma primitive_sum_primes {a b c d : ℕ} (hn : (a^6 + b^6 : ℕ)=(c^6 + d^6 : ℕ))
    (hg : (a.gcd c).gcd (d.gcd b)=1) (ho : (a^6 + b^6 : ℕ) % 2=1)
    {p : ℕ} (hp : p.Prime) (hd : p∣(a^6 + b^6 : ℕ)) : p%4=1 := by
  have hodd : ¬2∣p := fun h => (by omega : ¬2∣(a^6 + b^6 : ℕ)) (h.trans hd)
  by_contra h
  have h3 : p%4=3 := by omega
  obtain ⟨ha,hb⟩ := three_mod_four_forces_common hp h3 hd
  rw [hn] at hd
  obtain ⟨hc,hd⟩ := three_mod_four_forces_common hp h3 hd
  have hall := Nat.dvd_gcd (Nat.dvd_gcd ha hc) (Nat.dvd_gcd hd hb)
  rw [hg] at hall
  exact hp.not_dvd_one hall

lemma mixed_side {a b : ℕ} (h : a%2+b%2=1) :
    (a^2 + b^2 : ℕ) % 4=1 ∧ (a^6 + b^6 : ℕ) % 2=1 := by
  have sqmod (t : ℕ) : t^2 % 4=t%2 := by
    have h4 := Nat.mod_lt t (by decide : 0<4)
    have h2 : t%2=t%4%2 := by omega
    rw [h2,Nat.pow_mod]
    generalize t%4=u at *
    interval_cases u <;> decide
  constructor
  · rw [Nat.add_mod,sqmod,sqmod,h]
  · rw [Nat.add_mod,Nat.pow_mod,Nat.pow_mod b]
    have h1 := Nat.mod_lt a (by decide : 0<2)
    have h2 := Nat.mod_lt b (by decide : 0<2)
    generalize a%2=u at *
    generalize b%2=v at *
    interval_cases u <;> interval_cases v <;> norm_num at *

lemma recovered_product {a b : ℕ} (ha : 0<a) (hab : a<b) :
    Nat.sqrt ((((a^2 + b^2 : ℕ))^2-(a^6 + b^6 : ℕ) / (a^2 + b^2 : ℕ))/3) = a*b := by
  have hs : 0<(a^2 + b^2 : ℕ) := by positivity
  have hq : (a^6 + b^6 : ℕ) / (a^2 + b^2 : ℕ)=((b^2 - a^2)^2 + (a*b)^2 : ℕ) := by rw [←factor hab.le,Nat.mul_div_cancel_left _ hs]
  have h := side_sq hab.le
  have hd : ((a^2 + b^2 : ℕ))^2-((b^2 - a^2)^2 + (a*b)^2 : ℕ)=3*(a*b)^2 := by omega
  rw [hq,hd,Nat.mul_div_cancel_left _ (by decide : 0<3),Nat.sqrt_eq']

lemma common_prime_of_parameters {p a b : ℕ} (hp : p.Prime) (hs : p∣(a^2 + b^2 : ℕ)) (hk : p∣a*b) :
    p∣a ∧ p∣b := by
  rcases hp.dvd_mul.mp hk with h|h
  · exact ⟨h,hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right (dvd_pow h (by decide : 2≠0))).mpr hs)⟩
  · exact ⟨hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_pow h (by decide : 2≠0))).mpr hs),h⟩

lemma parameter_coprime {a b c d : ℕ} (hg : (a.gcd c).gcd (d.gcd b)=1) :
    (((a^2 + b^2 : ℕ)).gcd ((c^2 + d^2 : ℕ))).Coprime ((a*b).gcd (c*d)) := by
  by_contra h
  obtain ⟨p,hp,hs,hk⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨ha,hb⟩ := common_prime_of_parameters hp (hs.trans (Nat.gcd_dvd_left _ _))
    (hk.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨hc,hd⟩ := common_prime_of_parameters hp (hs.trans (Nat.gcd_dvd_right _ _))
    (hk.trans (Nat.gcd_dvd_right _ _))
  have h0 := Nat.dvd_gcd (Nat.dvd_gcd ha hc) (Nat.dvd_gcd hd hb)
  rw [hg] at h0
  exact hp.not_dvd_one h0

lemma factors_of_prime_div_left {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : u*v=p*q) (hd : p∣u) (hv : 1<v) : u=p ∧ v=q := by
  obtain ⟨k,hk⟩ := hd
  have h1 : k*v=q := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [←mul_assoc,←hk,h])
  have hvq : v∣q := ⟨k,by rw [←h1,mul_comm]⟩
  have he := ((Nat.dvd_prime hq).mp hvq).resolve_left (by omega)
  refine ⟨?_,he⟩
  subst v
  exact Nat.eq_of_mul_eq_mul_right hq.pos h

lemma smaller_factor_semiprime {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hu : 1<u) (hv : u<v) (h : u*v=p*q) : u=min p q := by
  have hd : p∣u*v := by rw [h]; exact dvd_mul_right _ _
  rcases hp.dvd_mul.mp hd with hd|hd
  · obtain ⟨rfl,rfl⟩ := factors_of_prime_div_left hp hq h hd (by omega)
    exact (min_eq_left hv.le).symm
  · obtain ⟨rfl,rfl⟩ := factors_of_prime_div_left hp hq (by rwa [mul_comm v u]) hd hu
    exact (min_eq_right hv.le).symm

lemma unique_semiprime {a b c d p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0<a) (hab : a<b) (hc : 0<c) (hcd : c<d)
    (hn : (a^6 + b^6 : ℕ)=p*q) (hm : (c^6 + d^6 : ℕ)=p*q) : a=c ∧ b=d := by
  have side_large {x y : ℕ} (hx : 0<x) (hxy : x<y) : 1<(x^2 + y^2 : ℕ) := by
    have h1 : 0 < x^2 := pow_pos hx 2
    have h2 : 0 < y^2 := by have := hx.trans hxy; positivity
    omega
  have h1 := smaller_factor_semiprime hp hq (side_large ha hab) (bigger_cofactor ha hab)
    ((factor hab.le).trans hn)
  have h2 := smaller_factor_semiprime hp hq (side_large hc hcd) (bigger_cofactor hc hcd)
    ((factor hcd.le).trans hm)
  exact recover hab hcd (h1.trans h2.symm) (hn.trans hm.symm)

def H1 : Prop := ∀ N : ℕ,
  let test := fun s : ℕ =>
    let q := N/s
    let k := Nat.sqrt ((s^2-q)/3)
    0<k ∧ 2*k<s ∧ 3*k^2+q=s^2 ∧ IsSquare (s+2*k) ∧ IsSquare (s-2*k)
  N%2=1 → (∀ p : ℕ, p.Prime → p∣N → p%4=1) →
  (∀ p : ℕ, p.Prime → ¬p^6∣N) →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%12=1 ∧ q%12=1 ∧ p∣N ∧ q∣N) →
  (∀ p q : ℕ, p.Prime → q.Prime → N≠p*q) →
    ∀ u v : ℕ, u∣N → v∣N → u<v → ¬u∣v → u%4=1 → v%4=1 →
    N<u^3 → v^3<4*N →
    (u.gcd v).Coprime ((Nat.sqrt ((u^2-N/u)/3)).gcd (Nat.sqrt ((v^2-N/v)/3))) →
    ¬ (test u ∧ test v)

def H2 : Prop := ∀ N : ℕ,
  let test := fun s : ℕ =>
    let q := N/s
    let k := Nat.sqrt ((s^2-q)/3)
    0<k ∧ 2*k<s ∧ 3*k^2+q=s^2 ∧ IsSquare (s+2*k) ∧ IsSquare (s-2*k)
  N%2=1 → (∀ p : ℕ, p.Prime → p∣N → p%4=1) →
  (∃ p : ℕ, p.Prime ∧ p%4=1 ∧ p^6∣N) →
    ∀ u v : ℕ, u∣N → v∣N → u<v → ¬u∣v → u%4=1 → v%4=1 →
    N<u^3 → v^3<4*N →
    (u.gcd v).Coprime ((Nat.sqrt ((u^2-N/u)/3)).gcd (Nat.sqrt ((v^2-N/v)/3))) →
    ¬ (test u ∧ test v)

lemma ordered_forbidden (low : H1) (high : H2) {a b c d : ℕ}
    (ha : 0<a) (hab : a<b) (hc : 0<c) (hcd : c<d)
    (hg : (a.gcd c).gcd (d.gcd b)=1) (ho : a%2+b%2=1) (ho' : c%2+d%2=1)
    (hn : (a^6 + b^6 : ℕ)=(c^6 + d^6 : ℕ)) (hord : (a^2 + b^2 : ℕ)<(c^2 + d^2 : ℕ)) : False := by
  let test := fun s : ℕ =>
    let q := (a^6 + b^6 : ℕ) / s
    let k := Nat.sqrt ((s^2-q)/3)
    0<k ∧ 2*k<s ∧ 3*k^2+q=s^2 ∧ IsSquare (s+2*k) ∧ IsSquare (s-2*k)
  have htu : test ((a^2 + b^2 : ℕ)) := square_tests ha hab
  have htv : test ((c^2 + d^2 : ℕ)) := by
    dsimp only [test]
    rw [hn]
    exact square_tests hc hcd
  have ⟨hu4,hn2⟩ := mixed_side ho
  have hv4 := (mixed_side ho').1
  have hmod : ∀ p : ℕ, p.Prime → p ∣ (a^6 + b^6 : ℕ) → p%4=1 :=
    fun _ hp hd => primitive_sum_primes hn hg hn2 hp hd
  have hdu : (a^2 + b^2 : ℕ) ∣ (a^6 + b^6 : ℕ) := ⟨((b^2 - a^2)^2 + (a*b)^2 : ℕ),(factor hab.le).symm⟩
  have hdv : (c^2 + d^2 : ℕ) ∣ (a^6 + b^6 : ℕ) := ⟨((d^2 - c^2)^2 + (c*d)^2 : ℕ),hn.trans (factor hcd.le).symm⟩
  have hu := (short_interval ha hab).1
  have hv : ((c^2 + d^2 : ℕ))^3<4*(a^6 + b^6 : ℕ) := by rw [hn]; exact (short_interval hc hcd).2
  have hnd := divisors_incomparable hu hv hord
  have hprod : Nat.sqrt ((((c^2 + d^2 : ℕ))^2-(a^6 + b^6 : ℕ) / (c^2 + d^2 : ℕ))/3)=c*d := by
    rw [hn]; exact recovered_product hc hcd
  have hpar : (((a^2 + b^2 : ℕ)).gcd ((c^2 + d^2 : ℕ))).Coprime
      ((Nat.sqrt ((((a^2 + b^2 : ℕ))^2-(a^6 + b^6 : ℕ) / (a^2 + b^2 : ℕ))/3)).gcd
       (Nat.sqrt ((((c^2 + d^2 : ℕ))^2-(a^6 + b^6 : ℕ) / (c^2 + d^2 : ℕ))/3))) := by
    rw [recovered_product ha hab,hprod]
    exact parameter_coprime hg
  by_cases hf : ∀ p : ℕ, p.Prime → ¬p^6 ∣ (a^6 + b^6 : ℕ)
  · have hf' := hf
    rw [hn] at hf'
    have htwo := two_prime_witness ha hab hc hcd (primitive_of_sixth_free hf)
      (primitive_of_sixth_free hf') hn hord
    have hsemi : ∀ p q : ℕ, p.Prime → q.Prime → (a^6 + b^6 : ℕ)≠p*q := by
      intro p q hp hq he
      obtain ⟨rfl,rfl⟩ := unique_semiprime hp hq ha hab hc hcd he (hn.symm.trans he)
      exact (lt_irrefl _) hord
    exact low _ hn2 hmod hf htwo hsemi _ _ hdu hdv hord hnd hu4 hv4 hu hv hpar ⟨htu,htv⟩
  · push Not at hf
    obtain ⟨p,hp,hd⟩ := hf
    have hd' : p∣(a^6 + b^6 : ℕ) := (dvd_pow_self p (by decide : 6≠0)).trans hd
    exact high _ hn2 hmod ⟨p,hp,hmod p hp hd',hd⟩ _ _ hdu hdv hord hnd hu4 hv4 hu hv hpar ⟨htu,htv⟩

theorem main : H1 → H2 → OMA.R_oeis_a088677_R1.H2 := by
  intro low high a c d b ha hac hcd hdb hg _ ho ho' hn
  have hab := (hac.trans hcd).trans hdb
  have hc := ha.trans hac
  rcases lt_trichotomy ((a^2 + b^2 : ℕ)) ((c^2 + d^2 : ℕ)) with h|h|h
  · exact ordered_forbidden low high ha hab hc hcd hg ho ho' hn h
  · exact (ne_of_lt hac) (recover hab hcd h hn).1
  · exact ordered_forbidden low high hc hcd ha hab (by simpa [Nat.gcd_comm] using hg)
      ho' ho (Eq.symm hn) h

end OMA.R_oeis_a088677_R1_H2_R1
