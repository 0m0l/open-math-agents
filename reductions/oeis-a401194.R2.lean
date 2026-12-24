import OMAStatements.S_oeis_a401194

/-!
# Largest incircle tangent lengths of Heronian triangles

Felix Huber gives the prime and prime-square results in A401193 and A401194
and the quadratic representation criterion at twice a prime congruent to
13 modulo 24. KoaOkano's PR #111652 supplied the Lean formalizations for
prime and nonsquarefree lengths, the sufficient quadratic construction,
the close-factor construction and the reduction to prime factors. The
corresponding declarations and the final prime-factor argument are reused
here with attribution.

We prove the complete twice-prime classification and the occurrence of
every product of 5 or 7 with a prime congruent to 5 or 7 modulo 8. Short
vectors and elementary reduction of the indefinite forms of discriminants
5, 28 and 140 give explicit tangent lengths. The remaining cases involve
two widely separated exceptional primes, both at least 13.

Sources:
* https://oeis.org/A401193
* https://oeis.org/A401194
* https://github.com/lefttosolve2/open-math-agents/pull/111652

Statement formalization by @romechenko. Further proofs by @vick33.
-/

namespace HeronianTangent
open OMA.S_oeis_a401194

theorem scale {n : ℕ} (hn : Attained n) {t : ℕ} (ht : 0 < t) : Attained (n*t) := by
  obtain ⟨k,m,a,hm,hmk,hkn,h⟩ := hn
  refine ⟨k*t,m*t,a*t^2,Nat.mul_pos hm ht,Nat.mul_le_mul_right t hmk,
    Nat.mul_le_mul_right t hkn,?_⟩
  calc
    _ = (n*k*m*(n+k+m))*t^4 := by ring
    _ = _ := by rw [h]; ring

theorem attained_sq {d : ℕ} (hd : 2 ≤ d) : Attained (d^2) := by
  by_cases h : d = 2
  · subst d
    exact ⟨4,1,12,by decide,by decide,by decide,by decide⟩
  have h3 : 3 ≤ d := by omega
  refine ⟨2*d+2,2*d+2,(2*d+2)*d*(d+2),by omega,le_rfl,?_,?_⟩
  · nlinarith [Nat.mul_le_mul h3 h3, Nat.mul_self_le_mul_self (show 1 ≤ d-2 by omega),
      Nat.mul_le_mul_left d h3]
  · ring

theorem attained_of_rep {p x y : ℕ} (hp : x^2+2*y^2=p) (hx : 0<x) (hy : 0<y) :
    Attained p := by
  subst p
  by_cases h : x^2 ≤ 2*y^2
  · exact ⟨2*y^2,x^2,2*(x^2+2*y^2)*x*y,by positivity,h,by omega,by ring⟩
  · exact ⟨x^2,2*y^2,2*(x^2+2*y^2)*x*y,by positivity,by omega,by omega,by ring⟩

/-- The short representatives of a square root of -2 give a multiple of
p smaller than 3p. A representation of 2p gives one of p by halving the
even coordinate and exchanging the two coordinates. -/
theorem prime_rep {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hclass : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2 + 2*y^2 = p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hclass
  let B := Fin (p.sqrt + 1) × Fin (p.sqrt + 1)
  let F : B → ZMod p := fun v => v.1.val + r*v.2.val
  have hcard : Fintype.card (ZMod p) < Fintype.card B := by
    simpa [B, ZMod.card, Nat.pow_two] using Nat.lt_succ_sqrt p
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
  let x : ℤ := (u.1.val : ℤ) - v.1.val
  let y : ℤ := (u.2.val : ℤ) - v.2.val
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hh
    apply huv
    apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at hh <;> omega
  have hlx : -(p.sqrt : ℤ) ≤ x ∧ x ≤ (p.sqrt : ℤ) := by
    have hu := u.1.isLt
    have hv := v.1.isLt
    dsimp [x]; omega
  have hly : -(p.sqrt : ℤ) ≤ y ∧ y ≤ (p.sqrt : ℤ) := by
    have hu := u.2.isLt
    have hv := v.2.isLt
    dsimp [y]; omega
  have hs : p.sqrt ^ 2 < p := by
    have hle := Nat.sqrt_le p
    change p.sqrt * p.sqrt ≤ p at hle
    by_contra! h
    have heq : p = p.sqrt * p.sqrt := by nlinarith
    exact hp.not_isSquare ⟨p.sqrt,heq⟩
  have hs' : (p.sqrt:ℤ)^2 < (p:ℤ) := by exact_mod_cast hs
  have hsmall : x^2+2*y^2 < 3*(p:ℤ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlx.2) (by linarith [hlx.1] : 0 ≤ (p.sqrt:ℤ)+x),
      mul_nonneg (sub_nonneg.mpr hly.2) (by linarith [hly.1] : 0 ≤ (p.sqrt:ℤ)+y)]
  have hpos : 0 < x^2+2*y^2 := by
    rcases hne with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
  have hlin : (x : ZMod p) = -r*(y : ZMod p) := by
    dsimp [F] at he
    push_cast [x,y]
    linear_combination he
  have hmod : ((x^2+2*y^2 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hlin]
    linear_combination -(y : ZMod p)^2 * hr
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  have hpz : (0:ℤ) < p := by exact_mod_cast hp.pos
  have ha0 : 0 < a := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hpz.le hn
    omega
  have ha3 : a < 3 := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_left hn hpz.le
    nlinarith
  have hex : ∃ c d : ℤ, c^2 + 2*d^2 = (p:ℤ) := by
    rcases (show a = 1 ∨ a = 2 by omega) with h | h <;> subst a
    · exact ⟨x,y,by linarith⟩
    · have hxe : Even (x^2) := ⟨(p:ℤ)-y^2, by linarith⟩
      have hxe' : Even x := (Int.even_pow.mp hxe).1
      obtain ⟨b,hb⟩ := hxe'
      exact ⟨y,b,by rw [hb] at ha; nlinarith⟩
  obtain ⟨c,d,heq⟩ := hex
  have hnat : c.natAbs^2 + 2*d.natAbs^2 = p := by
    exact_mod_cast (show (c.natAbs:ℤ)^2 + 2*(d.natAbs:ℤ)^2 = (p:ℤ) by simpa using heq)
  refine ⟨c.natAbs,d.natAbs,?_,?_,hnat⟩
  · by_contra! hn
    have hz : c.natAbs=0 := by omega
    rw [hz,zero_pow (by decide),zero_add] at hnat
    have h2p : 2 ∣ p := ⟨_,hnat.symm⟩
    rcases (Nat.dvd_prime hp).mp h2p with h | h <;> omega
  · by_contra! hn
    have hz : d.natAbs=0 := by omega
    simp [hz, sq] at hnat
    exact hp.not_isSquare ⟨_,hnat.symm⟩

/-- With two equal largest tangent lengths, a factor strictly smaller than
the prime divides its square, and hence equals one. -/
private theorem equal_largest {p m w : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmle : m ≤ p) (hw : m*(2*p+m) = w^2) : p ≤ 3 := by
  have hp0 := hp.pos
  have hw0 : 0 < w := by
    by_contra! hn
    have : w = 0 := by omega
    rw [this] at hw
    nlinarith
  have hwlt : w < p+m := by
    by_contra! hn
    have hh := Nat.pow_le_pow_left hn 2
    nlinarith [sq_pos_of_pos hp0]
  let a := p+m-w
  let b := p+m+w
  have hab : a*b=p^2 := by
    have ht := Nat.sub_add_cancel hwlt.le
    dsimp [a,b]
    nlinarith [congrArg (fun z : ℕ => z*(p+m+w)) ht]
  have halt : a < b := by dsimp [a,b]; omega
  have halp : a < p := by
    by_contra! hn
    have hbp : p < b := lt_of_le_of_lt hn halt
    have hmul := Nat.mul_lt_mul_of_pos_left hbp hp0
    have hmul' := Nat.mul_le_mul_right b hn
    nlinarith
  have had : a ∣ p^2 := ⟨b,hab.symm⟩
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp had
  have ha : a = 1 := by
    interval_cases j
    · simpa using he
    · simp at he; omega
    · nlinarith [Nat.le_mul_self p]
  have hb : b = p^2 := by simpa [ha] using hab
  have hsum : a + b = 2*(p+m) := by dsimp [a,b]; omega
  by_contra! h4
  have hmul := Nat.mul_le_mul_right p h4
  nlinarith

theorem prime_necessary {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hat : Attained p) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,m,A,hm,hmk,hkp,h⟩ := hat
  have hp0 := hp.pos
  have hd : p ∣ A^2 := ⟨k*m*(p+k+m), by rw [← h]; ring⟩
  obtain ⟨w,hw⟩ := hp.dvd_of_dvd_pow hd
  have he : k*m*(p+k+m) = p*w^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp0
    rw [hw] at h
    nlinarith only [h]
  by_cases hk : k=p
  · subst k
    have hsq : m*(2*p+m)=w^2 := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      nlinarith only [he]
    have hb := equal_largest hp hm hmk hsq
    have := hp.two_le
    omega
  have hknp : ¬p ∣ k := fun hpk => hk (le_antisymm hkp (Nat.le_of_dvd (by omega) hpk))
  have hmnp : ¬p ∣ m := fun hpm => hknp (by
    have hle := Nat.le_of_dvd hm hpm
    have : k = p := by omega
    simp [this])
  have hd' : p ∣ k*m*(p+k+m) := ⟨w^2,he⟩
  have hdtotal : p ∣ p+k+m := (hp.dvd_mul.mp hd').resolve_left (fun hkm =>
    (hp.dvd_mul.mp hkm).elim hknp hmnp)
  have hds : p ∣ k+m := by
    have hplus : p ∣ p+(k+m) := by simpa [Nat.add_assoc] using hdtotal
    exact (Nat.dvd_add_iff_right (dvd_refl p)).mpr hplus
  obtain ⟨t,ht⟩ := hds
  have ht1 : t = 1 := by
    by_contra hne
    rcases (show t=0 ∨ 2 ≤ t by omega) with h0 | h2
    · simp [h0] at ht; omega
    · have := Nat.mul_le_mul_left p h2
      omega
  have hsum : k+m=p := by simpa [ht1] using ht
  have hsq : 2*k*m = w^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp0
    rw [Nat.add_assoc p k m, hsum] at he
    nlinarith only [he]
  have hsmod : (k:ZMod p) + (m:ZMod p) = 0 := by
    exact_mod_cast (show ((k+m:ℕ):ZMod p)=0 by rw [hsum]; simp)
  have hmod : 2*(k:ZMod p)*(m:ZMod p) = (w:ZMod p)^2 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using congrArg (fun a : ℕ => (a : ZMod p)) hsq
  have hkm : (k:ZMod p) ≠ 0 := fun h0 => hknp ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  apply (ZMod.exists_sq_eq_neg_two_iff hp2).mp
  refine ⟨(w:ZMod p)/(k:ZMod p),?_⟩
  field_simp [hkm]
  linear_combination hmod - 2*(k:ZMod p)*hsmod

theorem nonsquarefree_attained {n : ℕ} (hn : 0 < n) (hs : ¬Squarefree n) : Attained n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,t,ht⟩ := hs
  have htpos : 0 < t := by by_contra! hz; simp [show t=0 by omega] at ht; omega
  rw [ht, ← sq]
  exact scale (attained_sq hp.two_le) htpos



theorem small_missing {n : ℕ} (hn : n ≤ 2) : ¬Attained n := by
  rintro ⟨k,m,a,hm,hmk,hkn,h⟩
  have h' := congrArg Nat.sqrt h
  interval_cases n <;> interval_cases k <;> interval_cases m <;>
    first | omega | (norm_num [Nat.sqrt_eq'] at h'; subst a; norm_num at h)

/-- The two-sided inequalities in Huber's positive quadratic range are exactly
what is needed for both other tangent lengths to be at most 2p. -/
theorem attained_of_range {p : ℕ} (h : InQuadraticRange p) : Attained (2*p) := by
  obtain ⟨x,y,hx,hy,rfl,hlo,hhi⟩ := h
  by_cases hxy : 6*x^2 ≤ 15*y^2
  · exact ⟨15*y^2,6*x^2,30*(2*x^2+5*y^2)*x*y,by positivity,hxy,by omega,by ring⟩
  · exact ⟨6*x^2,15*y^2,30*(2*x^2+5*y^2)*x*y,by positivity,by omega,by omega,by ring⟩

/-- For distinct factors q and q+2t the third tangent length 2t² works
whenever it is no larger than their product. -/
theorem close_factors {q t : ℕ} (ht : 0 < t) (hgap : 2*t^2 ≤ q*(q+2*t)) :
    Attained (q*(q+2*t)) := by
  refine ⟨q*(q+2*t),2*t^2,2*(q*(q+2*t))*t*(q+t),by positivity,hgap,le_rfl,?_⟩
  ring

private theorem of_dvd {d n : ℕ} (hd : Attained d) (h : d ∣ n) (hn : 0 < n) :
    Attained n := by
  obtain ⟨t,rfl⟩ := h
  exact scale hd (Nat.pos_of_mul_pos_left hn)

/-- For an odd prime, the positive and negative residue pairs exhaust the possibilities. -/
theorem class_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (p%8=1 ∨ p%8=3) ∨ (p%8=5 ∨ p%8=7) := by
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  omega

private theorem attained_good {p : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hc : p%8=1 ∨ p%8=3) : Attained p := by
  obtain ⟨x,y,hx,hy,he⟩ := prime_rep hp hp2 hc
  exact attained_of_rep he hx hy

end HeronianTangent

namespace HeronPrime
open OMA.S_oeis_a401194

private theorem short_vector {p U V : ℕ} (hp : p.Prime) (hu : 0 < U) (hv : 0 < V)
    (r : ZMod p) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ (V:ℤ)*x^2 ≤ U*p ∧
      (U:ℤ)*y^2 ≤ V*p ∧ (x : ZMod p) = r*(y : ZMod p) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let B := Nat.sqrt (U*p/V)
  let D := Nat.sqrt (V*p/U)
  have hB : V*B^2 ≤ U*p := by
    have h := Nat.sqrt_le (U*p/V)
    apply le_trans (Nat.mul_le_mul_left V (show B^2 ≤ U*p/V by simpa [B,sq] using h))
    exact Nat.mul_div_le _ _
  have hD : U*D^2 ≤ V*p := by
    have h := Nat.sqrt_le (V*p/U)
    apply le_trans (Nat.mul_le_mul_left U (show D^2 ≤ V*p/U by simpa [D,sq] using h))
    exact Nat.mul_div_le _ _
  have hB' : U*p < V*(B+1)^2 := by
    rw [Nat.mul_comm V]
    apply (Nat.div_lt_iff_lt_mul hv).mp
    simpa [B,sq] using Nat.lt_succ_sqrt (U*p/V)
  have hD' : V*p < U*(D+1)^2 := by
    rw [Nat.mul_comm U]
    apply (Nat.div_lt_iff_lt_mul hu).mp
    simpa [D,sq] using Nat.lt_succ_sqrt (V*p/U)
  have hcard : p < (B+1)*(D+1) := by
    have hc := Nat.mul_lt_mul_of_lt_of_le hB' hD'.le (by positivity)
    by_contra! hn
    have hz := Nat.mul_le_mul_left (U*V) (Nat.pow_le_pow_left hn 2)
    nlinarith only [hc,hz]
  let F : (Fin (B+1) × Fin (D+1)) → ZMod p := fun w => w.1.val - r*w.2.val
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by simpa using hcard)
  let x : ℤ := (u.1.val : ℤ) - v.1.val
  let y : ℤ := (u.2.val : ℤ) - v.2.val
  have short (z : ℤ) (h1 : -(B:ℤ) ≤ z) (h2 : z ≤ (B:ℤ)) : z^2 ≤ (B:ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ (B:ℤ)+z)]
  have short' (z : ℤ) (h1 : -(D:ℤ) ≤ z) (h2 : z ≤ (D:ℤ)) : z^2 ≤ (D:ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ (D:ℤ)+z)]
  have hu1 := u.1.isLt
  have hv1 := v.1.isLt
  have hu2 := u.2.isLt
  have hv2 := v.2.isLt
  refine ⟨x,y,?_,?_,?_,?_⟩
  · by_contra! hh
    apply huv
    apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at hh <;> omega
  · exact (mul_le_mul_of_nonneg_left (short x (by dsimp [x];omega) (by dsimp [x];omega))
      (Nat.cast_nonneg _)).trans (by exact_mod_cast hB)
  · exact (mul_le_mul_of_nonneg_left (short' y (by dsimp [y];omega) (by dsimp [y];omega))
      (Nat.cast_nonneg _)).trans (by exact_mod_cast hD)
  · dsimp [F] at he
    push_cast [x,y]
    linear_combination he


private theorem attained_unordered {n k m A : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hkn : k ≤ n) (hmn : m ≤ n) (h : n*k*m*(n+k+m) = A^2) : Attained n := by
  rcases le_total m k with hh | hh
  · exact ⟨k,m,A,hm,hh,hkn,h⟩
  · exact ⟨m,k,A,hk,hh,hmn,by convert h using 1; ring⟩

/-- The short rectangle places the norm between -3p and p. The two nonzero
possible multiples give explicit Heronian triangles. -/
theorem two_prime_of_seven {p : ℕ} (hp : p.Prime) (hc : p%8=7) : Attained (2*p) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  have hpo : p%2=1 := by omega
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inr hc)
  obtain ⟨x,y,hne,hx,hy,he⟩ := short_vector (U:=2) (V:=3) hp (by decide) (by decide) r
  norm_num at hx hy
  have hm : ((x^2-2*y^2:ℤ) : ZMod p)=0 := by
    push_cast
    rw [he]
    linear_combination -(y:ZMod p)^2*hr
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have hpz : (0:ℤ) < p := by exact_mod_cast hp0
  have ha1 : a < 1 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn hpz.le,sq_nonneg y]
  have ha3 : -3 < a := by
    by_contra! hn
    have h' := mul_le_mul_of_nonneg_left hn hpz.le
    have hpodd : Odd (p:ℤ) := by exact_mod_cast (Nat.odd_iff.mpr hpo)
    obtain ⟨t,ht⟩ := hpodd
    nlinarith [sq_nonneg x,show 2*y^2 < 3*(p:ℤ) by omega]
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
    have hyy : y ≠ 0 := by
      rintro rfl
      norm_num at ha
      rcases hne with h | h <;> simp_all
    have hq : IsSquare (2:ℚ) := by
      refine ⟨(x:ℚ)/y,?_⟩
      have hyq : (y:ℚ) ≠ 0 := by exact_mod_cast hyy
      field_simp
      exact_mod_cast (show 2*y^2=x^2 by nlinarith)
    norm_num at hq
  let X := x.natAbs
  let Y := y.natAbs
  have ex : (X:ℤ)^2=x^2 := by simp [X]
  have ey : (Y:ℤ)^2=y^2 := by simp [Y]
  rcases (show a = -1 ∨ a = -2 by omega) with ha' | ha' <;> subst a
  · have hxy : p+X^2=2*Y^2 := by exact_mod_cast (show (p:ℤ)+X^2=2*Y^2 by nlinarith)
    have hX : 0 < X := by
      by_contra! hn
      have hz : X=0 := by omega
      simp [hz] at hxy
      omega
    have hb : 3*X^2 ≤ 2*p := by exact_mod_cast (show (3:ℤ)*X^2≤2*p by nlinarith)
    apply attained_unordered (k:=p) (m:=3*X^2) (A:=6*p*X*Y) hp0 (by positivity) (by omega) hb
    calc
      _ = 18*p^2*X^2*(p+X^2) := by ring
      _ = _ := by rw [hxy]; ring
  · have hxe : Even (x^2) := ⟨y^2-(p:ℤ),by nlinarith⟩
    obtain ⟨b,hb⟩ := (Int.even_pow.mp hxe).1
    let B := b.natAbs
    have eb : (B:ℤ)^2=b^2 := by simp [B]
    have hby : p+2*B^2=Y^2 := by exact_mod_cast (show (p:ℤ)+2*B^2=Y^2 by rw [hb] at ha; nlinarith)
    have hB : 0 < B := by
      by_contra! hh
      have hz : B=0 := by omega
      simp [hz] at hby
      exact hp.not_isSquare ⟨Y,by simpa [sq] using hby⟩
    have hbound : 6*B^2 ≤ 2*p := by exact_mod_cast (show (6:ℤ)*B^2≤2*p by rw [hb] at hx; nlinarith)
    apply attained_unordered (k:=p) (m:=6*B^2) (A:=6*p*B*Y) hp0 (by positivity) (by omega) hbound
    calc
      _ = 36*p^2*B^2*(p+2*B^2) := by ring
      _ = _ := by rw [hby]; ring

private theorem six_character {p : ℕ} (hp : p.Prime)
    (hc : p%24=5 ∨ p%24=13) :
    (IsSquare (-6:ZMod p) ↔ p%24=5) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp4 : p%4=1 := by omega
  have hp8 : p%8=5 := by omega
  have hp2 : p≠2 := by omega
  have hn2 : ¬ IsSquare (-2:ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]
    omega
  have h2 := (legendreSym.eq_neg_one_iff p (a:=-2)).mpr (by simpa using hn2)
  have hh3 := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q:=3) hp4 (by decide)
  have h6ne : ((-6:ℤ) : ZMod p) ≠ 0 := by
    intro hh
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
    have h6 : p ∣ 6 := by exact_mod_cast (dvd_neg.mp h : (p:ℤ) ∣ 6)
    rcases hp.dvd_mul.mp (show p∣2*3 from h6) with hh|hh
    · have := Nat.le_of_dvd (by decide : 0<2) hh; omega
    · have := Nat.le_of_dvd (by decide : 0<3) hh; omega
  have hmul : legendreSym p (-6) = legendreSym p (-2)*legendreSym p 3 :=
    by simpa only [show (-2:ℤ)*3 = -6 by decide] using legendreSym.mul p (-2) 3
  have h6 := legendreSym.eq_one_iff p h6ne
  norm_num at h6
  rcases hc with h | h
  · have hmod : (p : ZMod 3)=2 := by
      rw [← ZMod.natCast_mod p 3]; norm_num [show p%3=2 by omega]
    have h3n : ¬IsSquare (3:ZMod p) := by
      intro hs
      have hh := hh3.mp (by simpa using hs)
      rw [hmod] at hh
      exact (by decide : ¬ IsSquare (2:ZMod 3)) hh
    have h3 := (legendreSym.eq_neg_one_iff p (a:=3)).mpr (by simpa using h3n)
    simp [h,h6.symm,hmul,h2,h3]
  · have hmod : (p : ZMod 3)=1 := by
      rw [← ZMod.natCast_mod p 3]; norm_num [show p%3=1 by omega]
    have h3s : IsSquare (3:ZMod p) := by
      simpa using hh3.mpr (hmod ▸ IsSquare.one)
    have h3ne : ((3:ℤ) : ZMod p) ≠ 0 := by
      intro hh
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
      have hh : p ∣ 3 := by exact_mod_cast hd
      have := Nat.le_of_dvd (by decide : 0 < 3) hh
      omega
    have h3 := (legendreSym.eq_one_iff p h3ne).mpr (by simpa using h3s)
    simp [h,h6.symm,hmul,h2,h3]

private theorem six_forms {p : ℕ} (hp : p.Prime) (hc : p%24=5) :
    ∃ X Y : ℕ, 0<X ∧ 0<Y ∧ (p=X^2+6*Y^2 ∨ p=2*X^2+3*Y^2) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (six_character hp (Or.inl hc)).mpr hc
  obtain ⟨x,y,hne,hx,hy,he⟩ := short_vector (U:=9) (V:=4) hp (by decide) (by decide) r
  norm_num at hx hy
  have hm : ((x^2+6*y^2:ℤ):ZMod p)=0 := by
    push_cast
    rw [he]
    linear_combination -(y:ZMod p)^2*hr
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have hz : 0<x^2+6*y^2 := by
    rcases hne with h | h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg x]
  have hpz : (0:ℤ) < p := by exact_mod_cast hp.pos
  have ht0 : 0 < t := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hpz.le hn
    omega
  have ht5 : t < 5 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn hpz.le]
  have exs : ∃ a b : ℤ, (p:ℤ)=a^2+6*b^2 ∨ (p:ℤ)=2*a^2+3*b^2 := by
    interval_cases t
    · exact ⟨x,y,Or.inl (by linarith)⟩
    · have ev : Even (x^2) := ⟨(p:ℤ)-3*y^2,by linarith⟩
      obtain ⟨a,ha⟩ := (Int.even_pow.mp ev).1
      exact ⟨a,y,Or.inr (by rw [ha] at ht; nlinarith)⟩
    · have hdiv : (3:ℤ) ∣ x^2 := ⟨(p:ℤ)-2*y^2,by linarith⟩
      obtain ⟨a,ha⟩ := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow hdiv
      exact ⟨y,a,Or.inr (by rw [ha] at ht; nlinarith)⟩
    · have ev : Even (x^2) := ⟨2*(p:ℤ)-3*y^2,by linarith⟩
      obtain ⟨a,ha⟩ := (Int.even_pow.mp ev).1
      have evy : Even (y^2) := ⟨(p:ℤ)-a^2-y^2,by rw [ha] at ht; nlinarith⟩
      obtain ⟨b,hb⟩ := (Int.even_pow.mp evy).1
      exact ⟨a,b,Or.inl (by rw [ha,hb] at ht; nlinarith)⟩
  obtain ⟨a,b,h⟩ := exs
  have hnat : p=a.natAbs^2+6*b.natAbs^2 ∨ p=2*a.natAbs^2+3*b.natAbs^2 := by
    rcases h with h|h
    · left
      exact_mod_cast (show (p:ℤ)=(a.natAbs:ℤ)^2+6*(b.natAbs:ℤ)^2 by simpa using h)
    · right
      exact_mod_cast (show (p:ℤ)=2*(a.natAbs:ℤ)^2+3*(b.natAbs:ℤ)^2 by simpa using h)
  refine ⟨a.natAbs,b.natAbs,?_,?_,hnat⟩
  · by_contra! hn
    have h0 : a.natAbs=0 := by omega
    rcases hnat with h|h <;> simp [h0] at h <;> omega
  · by_contra! hn
    have h0 : b.natAbs=0 := by omega
    rcases hnat with h|h
    · simp [h0] at h
      exact hp.not_isSquare ⟨_,by simpa [sq] using h⟩
    · simp [h0] at h
      omega

theorem two_prime_of_five {p : ℕ} (hp : p.Prime) (hc : p%24=5) : Attained (2*p) := by
  obtain ⟨x,y,hx,hy,h | h⟩ := six_forms hp hc
  · apply attained_unordered (k:=x^2) (m:=6*y^2) (A:=6*p*x*y) (by positivity) (by positivity)
      (by omega) (by omega)
    rw [h]; ring
  · apply attained_unordered (k:=2*x^2) (m:=3*y^2) (A:=6*p*x*y) (by positivity) (by positivity)
      (by omega) (by omega)
    rw [h]; ring

private theorem equal_case {p m w : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (hm : 0 < m) (hmp : m ≤ 2*p) (h : m*(4*p+m)=w^2) : p ∣ m := by
  have hp0 := hp.pos
  have hw0 : 0 < w := by
    by_contra! hn
    have hw : w=0 := by omega
    rw [hw] at h
    nlinarith [Nat.mul_pos hm (show 0 < 4*p+m by omega)]
  have hw : w < m+2*p := by
    by_contra! hn
    nlinarith [Nat.pow_le_pow_left hn 2,sq_pos_of_pos hp0]
  let A := m+2*p-w
  let B := m+2*p+w
  have hA : A+w = m+2*p := Nat.sub_add_cancel hw.le
  have hB : B=m+2*p+w := rfl
  have hprod : A*B=4*p^2 := by
    nlinarith [congrArg (fun z:ℕ => z*B) hA,congrArg (fun z:ℕ => w*z) hB]
  have hbound (a b : ℕ) (hpos : 0 < a) (hsmall : a≤8*p) (he : a*b=4*p^2)
      (hd : p∣a) : p∣b := by
    obtain ⟨t,rfl⟩ := hd
    have ht : t≤8 := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm 8 p] using hsmall) hp0
    have htb : t*b=4*p := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      nlinarith only [he]
    have hpd : p∣t*b := by rw [htb]; exact dvd_mul_left _ _
    apply (hp.dvd_mul.mp hpd).resolve_left
    intro hd
    have htp : 0 < t := Nat.pos_of_mul_pos_left hpos
    have := Nat.le_of_dvd htp hd
    omega
  have hpd : p∣A*B := ⟨4*p,by rw [hprod];ring⟩
  have hpab : p∣A ∧ p∣B := by
    rcases hp.dvd_mul.mp hpd with ha|hb
    · exact ⟨ha,hbound A B (by dsimp [A];omega) (by dsimp [A];omega) hprod ha⟩
    · exact ⟨hbound B A (by dsimp [B];omega) (by dsimp [B];omega)
        (by simpa [Nat.mul_comm] using hprod) hb,hb⟩
  have hsum : A+B=2*m+4*p := by omega
  have hdm : p∣2*m := by
    have := dvd_add hpab.1 hpab.2
    rw [hsum] at this
    exact (Nat.dvd_add_iff_left (dvd_mul_left p 4)).mpr this
  apply (hp.dvd_mul.mp hdm).resolve_left
  intro hd
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

private theorem both_divisible {p k m A : ℕ} (hp : p.Prime) (hk : 0 < k) (hm : 0 < m)
    (hkn : k≤2*p) (hmn : m≤2*p) (h : 2*p*k*m*(2*p+k+m)=A^2)
    (hpk : p∣k) (hpm : p∣m) : False := by
  have hp0 := hp.pos
  obtain ⟨i,rfl⟩ := hpk
  obtain ⟨j,rfl⟩ := hpm
  have hi : i≤2 := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm 2 p] using hkn) hp0
  have hj : j≤2 := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm 2 p] using hmn) hp0
  have h1 : 0 < i := Nat.pos_of_mul_pos_left hk
  have h2 : 0 < j := Nat.pos_of_mul_pos_left hm
  have hd : p^2∣A := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show (p^2)^2∣A^2 from ⟨2*i*j*(2+i+j),by rw [← h];ring⟩)
  obtain ⟨z,rfl⟩ := hd
  have hsmall : 2*i*j*(2+i+j)=z^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p^4 by positivity)
    nlinarith only [h]
  interval_cases i <;> interval_cases j <;> norm_num at hsmall <;>
    (have hz : z ≤ 8 := by
       by_contra! hh
       have he := Nat.pow_le_pow_left (show 8 ≤ z by omega) 2
       norm_num at he
       omega) <;> interval_cases z <;> norm_num at hsmall

private theorem no_multiple {p k m A : ℕ} (hp : p.Prime) (hc : p%24=13)
    (hk : 0 < k) (hm : 0 < m) (hkn : k≤2*p) (hmn : m≤2*p)
    (h : 2*p*k*m*(2*p+k+m)=A^2) : ¬p∣k := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  intro hpk
  by_cases hpm : p ∣ m
  · exact both_divisible hp hk hm hkn hmn h hpk hpm
  obtain ⟨i,rfl⟩ := hpk
  have hi : i≤2 := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm 2 p] using hkn) hp0
  have hi0 : 0 < i := Nat.pos_of_mul_pos_left hk
  have hdiv : p ∣ A := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show p^2∣A^2 from ⟨2*i*m*(2*p+p*i+m),by rw [← h];ring⟩)
  obtain ⟨w,rfl⟩ := hdiv
  have hw : 2*i*m*((2+i)*p+m)=w^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p^2 by positivity)
    nlinarith only [h]
  interval_cases i
  · norm_num at hw
    have hmod := congrArg (fun z:ℕ => (z:ZMod p)) hw
    push_cast at hmod
    simp at hmod
    have hmz : (m:ZMod p)≠0 := fun h0 => hpm ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    have hs : IsSquare (2:ZMod p) := by
      refine ⟨(w:ZMod p)/(m:ZMod p),?_⟩
      field_simp [hmz]
      linear_combination hmod
    have := (ZMod.exists_sq_eq_two_iff (by omega : p≠2)).mp hs
    omega
  · norm_num at hw
    have hw2 : 2 ∣ w := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
      (show 2^2∣w^2 from ⟨m*(4*p+m),by rw [←hw];ring⟩)
    obtain ⟨v,rfl⟩ := hw2
    exact hpm (equal_case (w:=v) hp (by omega) hm hmn (by nlinarith only [hw]))

private theorem split_square {a b w : ℕ} (hab : Nat.Coprime a b) (h : 10*a*b=w^2) :
    ∃ x y : ℕ, (a=x^2 ∧ b=10*y^2) ∨ (a=10*x^2 ∧ b=y^2) ∨
      (a=2*x^2 ∧ b=5*y^2) ∨ (a=5*x^2 ∧ b=2*y^2) := by
  have hf (r s : ℕ) (hrs : r*s=10) (hr : r∣a) (hs : s∣b) :
      ∃ x y : ℕ, a=r*x^2 ∧ b=s*y^2 := by
    obtain ⟨A,hA⟩ := hr
    obtain ⟨B,hB⟩ := hs
    have hw : 10∣w := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
      (show 10^2∣w^2 from ⟨A*B,by rw [←h,hA,hB,←hrs];ring⟩)
    obtain ⟨v,hv⟩ := hw
    have he : A*B=v^2 := by
      have hh : 10^2*(A*B)=w^2 := by rw [←h,hA,hB,←hrs];ring
      rw [hv] at hh
      nlinarith only [hh]
    have hcd : Nat.Coprime A B :=
      (hab.of_dvd_left (show A∣a from ⟨r,by rw [hA];ring⟩)).of_dvd_right
        (show B∣b from ⟨s,by rw [hB];ring⟩)
    obtain ⟨x,hx⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd A B) by
      exact Nat.isUnit_iff.mpr hcd) he
    obtain ⟨y,hy⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd B A) by
      exact Nat.isUnit_iff.mpr hcd.symm) (show B*A=v^2 by simpa [Nat.mul_comm] using he)
    exact ⟨x,y,by rw [hA,hx],by rw [hB,hy]⟩
  have hw2 : 2∣w := Nat.prime_two.dvd_of_dvd_pow (show 2∣w^2 from ⟨5*a*b,by rw [←h];ring⟩)
  have hp5 : Nat.Prime 5 := by decide
  have hw5 : 5∣w := hp5.dvd_of_dvd_pow (show 5∣w^2 from ⟨2*a*b,by rw [←h];ring⟩)
  have h10 : 10∣w := (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd hw2 hw5
  obtain ⟨z,hz⟩ := h10
  have hh : a*b=10*z^2 := by rw [hz] at h; nlinarith only [h]
  have h2 : 2∣a*b := ⟨5*z^2,by rw [hh];ring⟩
  have h5 : 5∣a*b := ⟨2*z^2,by rw [hh];ring⟩
  rcases Nat.prime_two.dvd_mul.mp h2 with h2|h2 <;> rcases hp5.dvd_mul.mp h5 with h5|h5
  · have hd : 10∣a := (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd h2 h5
    obtain ⟨x,y,hx,hy⟩ := hf 10 1 (by decide) hd (one_dvd _)
    exact ⟨x,y,Or.inr (Or.inl ⟨hx,by simpa using hy⟩)⟩
  · obtain ⟨x,y,hx,hy⟩ := hf 2 5 (by decide) h2 h5
    exact ⟨x,y,Or.inr (Or.inr (Or.inl ⟨hx,hy⟩))⟩
  · obtain ⟨x,y,hx,hy⟩ := hf 5 2 (by decide) h5 h2
    exact ⟨x,y,Or.inr (Or.inr (Or.inr ⟨hx,hy⟩))⟩
  · have hd : 10∣b := (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd h2 h5
    obtain ⟨x,y,hx,hy⟩ := hf 1 10 (by decide) (one_dvd _) hd
    exact ⟨x,y,Or.inl ⟨by simpa using hx,hy⟩⟩

private theorem ten_range {p k m w : ℕ} (hp : p.Prime) (hc : p%24=13)
    (hm : 0 < m) (hmk : m≤k) (hkn : k≤2*p) (hs : k+m=3*p)
    (hw : 10*k*m=w^2) : InQuadraticRange p := by
  have hz : ∀ x y z : ZMod 3, x+y=0 → 10*x*y=z^2 → x=0 ∧ y=0 := by decide
  have h0 := hz k m w (by exact_mod_cast (show ((k:ZMod 3)+m)=0 by
    have h := congrArg (fun n:ℕ => (n:ZMod 3)) hs; push_cast at h;rw [show (3:ZMod 3)=0 by decide,zero_mul] at h;exact h))
    (by exact_mod_cast congrArg (fun n:ℕ => (n:ZMod 3)) hw)
  obtain ⟨K,hK⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0.1
  obtain ⟨M,hM⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0.2
  have hs' : K+M=p := by omega
  have hM0 : 0 < M := by omega
  have hK0 : 0 < K := by omega
  have hcop : K.Coprime M := by
    have hd : K.gcd M ∣ p := hs' ▸ dvd_add (Nat.gcd_dvd_left K M) (Nat.gcd_dvd_right K M)
    rcases (Nat.dvd_prime hp).mp hd with h|h
    · exact h
    · have hKp := Nat.gcd_dvd_left K M
      rw [h] at hKp
      have := Nat.le_of_dvd hK0 hKp
      omega
  have hdw : 3∣w := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show 3^2∣w^2 from ⟨10*K*M,by rw [←hw,hK,hM];ring⟩)
  obtain ⟨W,hW⟩ := hdw
  have hw' : 10*K*M=W^2 := by rw [hK,hM,hW] at hw; nlinarith only [hw]
  have hn (a b : ℕ) (h : p=a^2+10*b^2) : False := by
    have h5 : (p : ZMod 8)=5 := by
      rw [← ZMod.natCast_mod p 8];norm_num [show p%8=5 by omega]
    have impossible : ∀ u v : ZMod 8, u^2+10*v^2≠5 := by decide
    apply impossible a b
    rw [←h5]
    simpa using congrArg (fun n:ℕ => (n:ZMod 8)) h.symm
  obtain ⟨x,y,h | h | h | h⟩ := split_square hcop hw'
  · exact False.elim (hn x y (by omega))
  · exact False.elim (hn y x (by omega))
  · refine ⟨x,y,?_,?_,by omega,by omega,by omega⟩
    · by_contra! hh
      have hx : x=0 := by omega
      simp [hx] at h
      omega
    · by_contra! hh
      have hy : y=0 := by omega
      simp [hy] at h
      omega
  · refine ⟨y,x,?_,?_,by omega,by omega,by omega⟩
    · by_contra! hh
      have hy : y=0 := by omega
      simp [hy] at h
      omega
    · by_contra! hh
      have hx : x=0 := by omega
      simp [hx] at h
      omega

theorem range_of_thirteen {p : ℕ} (hp : p.Prime) (hc : p%24=13) (hat : Attained (2*p)) :
    InQuadraticRange p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,m,A,hm,hmk,hkn,h⟩ := hat
  have hk : 0 < k := by omega
  have hmn : m≤2*p := by omega
  have hpk := no_multiple hp hc hk hm hkn hmn h
  have hpm := no_multiple hp hc hm hk hmn hkn (A:=A)
    (by convert h using 1;ring)
  have hp0 := hp.pos
  have hpa : p∣A := hp.dvd_of_dvd_pow (show p∣A^2 from ⟨2*k*m*(2*p+k+m),by rw [←h];ring⟩)
  obtain ⟨w,rfl⟩ := hpa
  have he : 2*k*m*(2*p+k+m)=p*w^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp0
    nlinarith only [h]
  have hd : p∣2*k*m*(2*p+k+m) := ⟨w^2,he⟩
  have hd2 : ¬p∣2 := by intro ha;have := Nat.le_of_dvd (by decide : 0<2) ha;omega
  have hds : p∣2*p+k+m := (hp.dvd_mul.mp hd).resolve_left (fun h0 =>
    (hp.dvd_mul.mp h0).elim (fun hh => (hp.dvd_mul.mp hh).elim hd2 hpk) hpm)
  have hsum : p∣k+m := (Nat.dvd_add_iff_right (dvd_mul_left p 2)).mpr
    (show p∣2*p+(k+m) by simpa [Nat.add_assoc] using hds)
  obtain ⟨j,hj⟩ := hsum
  have hj4 : j < 4 := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left p hh
    have hk' : k=2*p := by omega
    exact hpk (by rw [hk'];exact dvd_mul_left p 2)
  have hj0 : 0 < j := by by_contra! hn; simp [show j=0 by omega] at hj;omega
  have hW : 2*(2+j)*k*m=w^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp0
    rw [←he]
    calc
      _ = 2*k*m*(2*p+p*j) := by ring
      _ = _ := by rw [←hj];ring
  have hkz : (k:ZMod p)≠0 := fun h0 => hpk ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hsumz : (k:ZMod p)+m=0 := by
    have hh := congrArg (fun n:ℕ => (n:ZMod p)) hj
    push_cast at hh;simpa using hh
  have hmod := congrArg (fun n:ℕ => (n:ZMod p)) hW
  push_cast at hmod
  interval_cases j
  · have hs : IsSquare (-6:ZMod p) := by
      refine ⟨(w:ZMod p)/k,?_⟩
      field_simp [hkz]
      linear_combination hmod - 6*(k:ZMod p)*hsumz
    have := (six_character hp (Or.inr hc)).mp hs
    omega
  · have h2z : (2:ZMod p)≠0 := by
      intro hz
      exact hd2 ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz))
    have hs : IsSquare (-2:ZMod p) := by
      refine ⟨(w:ZMod p)/(2*k),?_⟩
      field_simp [hkz,h2z]
      linear_combination hmod - 8*(k:ZMod p)*hsumz
    have := (ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)).mp hs
    omega
  · exact ten_range hp hc hm hmk hkn (by omega) (by simpa using hW)

private theorem pos_form_vector {p D : ℕ} (hp : p.Prime) (ho : Odd p) (dpos : 0 < D)
    (hs : IsSquare (-(D:ZMod p))) :
    ∃ x y t : ℤ, 0 < t ∧ 2*t < D+4 ∧ x^2+D*y^2=(p:ℤ)*t := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hs
  obtain ⟨x,y,hne,hx,hy,he⟩ := short_vector (U:=2) (V:=1) hp (by decide) (by decide) r
  norm_num at hx hy
  have hm : ((x^2+D*y^2:ℤ):ZMod p)=0 := by
    push_cast
    rw [he]
    linear_combination -(y:ZMod p)^2*hr
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have hpz : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hdz : (0:ℤ) < D := by exact_mod_cast dpos
  have hz : 0 < x^2+D*y^2 := by
    rcases hne with h|h
    · nlinarith [sq_pos_of_ne_zero h,mul_nonneg hdz.le (sq_nonneg y)]
    · nlinarith [sq_nonneg x,mul_pos hdz (sq_pos_of_ne_zero h)]
  have ht0 : 0 < t := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hpz.le hn
    omega
  have hy' : 2*y^2 < (p:ℤ) := by
    obtain ⟨k,hk⟩ := ho
    exact lt_of_le_of_ne hy (by exact_mod_cast (show 2*y^2 ≠ (p:ℤ) by rw [hk];push_cast;omega))
  refine ⟨x,y,t,ht0,?_,ht⟩
  by_contra! hn
  nlinarith only [mul_lt_mul_of_pos_left hy' hdz,
    mul_le_mul_of_nonneg_left hn hpz.le,hx,ht]

private theorem axis_impossible {p d t z : ℕ} (hp : p.Prime) (hd : 0 < d) (ht : 0 < t)
    (hdp : d < p) (htp : t < p) (he : d*z^2=t*p) : False := by
  have hpd : ¬p∣d := fun hh => (not_le_of_gt hdp) (Nat.le_of_dvd hd hh)
  have hz : p∣z := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp
    (show p∣d*z^2 by rw [he];exact dvd_mul_left _ _)).resolve_left hpd)
  obtain ⟨k,hk⟩ := hz
  have ht' : t=p*(d*k^2) := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    rw [hk] at he
    nlinarith only [he]
  exact (not_le_of_gt htp) (Nat.le_of_dvd ht ⟨_,ht'⟩)


private theorem five_definite_witness {p t : ℕ} (hp : p.Prime) (h11 : 10 < p)
    (x y : ℤ) (ht : t=1 ∨ t=2 ∨ t=4) (h : x^2+5*y^2=t*(p:ℤ)) :
    Attained (5*p) := by
  let X := x.natAbs
  let Y := y.natAbs
  have hnat : X^2+5*Y^2=t*p := by
    exact_mod_cast (show (X:ℤ)^2+5*(Y:ℤ)^2=t*p by simpa [X,Y] using h)
  have hX : 0 < X := by
    by_contra! hn
    have hz : X=0 := by omega
    simp [hz] at hnat
    exact axis_impossible hp (by decide : 0<5) (by omega) (by omega) (by omega) hnat
  have hY : 0 < Y := by
    by_contra! hn
    have hz : Y=0 := by omega
    simp [hz] at hnat
    exact axis_impossible (t:=t) (z:=X) hp (d:=1) (by decide) (by omega) (by omega) (by omega) (by simpa using hnat)
  obtain ⟨d,hd,hdt⟩ : ∃ d : ℕ, 0 < d ∧ d*t=4 := by
    rcases ht with rfl|rfl|rfl
    · exact ⟨4,by decide,by decide⟩
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
  have hsum : d*X^2+5*d*Y^2=4*p := by
    calc
      _ = d*(X^2+5*Y^2) := by ring
      _ = _ := by rw [hnat,←Nat.mul_assoc,hdt]
  apply attained_unordered (k:=d*X^2) (m:=5*d*Y^2) (A:=15*d*p*X*Y) (by positivity)
    (by positivity) (by omega) (by omega)
  calc
    _ = 5*p*(d*X^2)*(5*d*Y^2)*(5*p+(d*X^2+5*d*Y^2)) := by ring
    _ = _ := by rw [hsum];ring

private theorem ten_definite_witness {p a b : ℕ} (hp : p.Prime) (h11 : 10 < p)
    (x y : ℤ) (hab : a*b=10) (ha : 0 < a) (hb : 0 < b)
    (h : (a:ℤ)*x^2+b*y^2=p) : Attained (5*p) := by
  let X := x.natAbs
  let Y := y.natAbs
  have hnat : a*X^2+b*Y^2=p := by
    exact_mod_cast (show (a:ℤ)*(X:ℤ)^2+b*(Y:ℤ)^2=p by simpa [X,Y] using h)
  have ha10 : a≤10 := hab ▸ Nat.le_mul_of_pos_right _ hb
  have hb10 : b≤10 := hab ▸ Nat.le_mul_of_pos_left _ ha
  have hX : 0 < X := by
    by_contra! hn
    have hz : X=0 := by omega
    simp [hz] at hnat
    exact axis_impossible hp hb (by decide : 0<1) (by omega) (by omega) (by simpa using hnat)
  have hY : 0 < Y := by
    by_contra! hn
    have hz : Y=0 := by omega
    simp [hz] at hnat
    exact axis_impossible hp ha (by decide : 0<1) (by omega) (by omega) (by simpa using hnat)
  have hsum : 3*a*X^2+3*b*Y^2=3*p := by nlinarith only [hnat]
  apply attained_unordered (k:=3*a*X^2) (m:=3*b*Y^2) (A:=60*p*X*Y)
    (by positivity) (by positivity) (by omega) (by omega)
  calc
    _ = 5*p*(3*a*X^2)*(3*b*Y^2)*(5*p+(3*a*X^2+3*b*Y^2)) := by ring
    _ = 360*p^2*(a*b)*X^2*Y^2 := by rw [hsum];ring
    _ = _ := by rw [hab];ring

theorem five_of_neg_five {p : ℕ} (hp : p.Prime) (h11 : 10 < p)
    (h : IsSquare (-5:ZMod p)) : Attained (5*p) := by
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨x,y,t,ht0,ht4,he⟩ := pos_form_vector (D:=5) hp hodd (by decide) (by simpa using h)
  norm_num at ht4 he
  have htmax : t ≤ 4 := by omega
  interval_cases t
  · exact five_definite_witness (t:=1) hp h11 x y (by decide) (by norm_num; linarith)
  · exact five_definite_witness (t:=2) hp h11 x y (by decide) (by norm_num; linarith)
  · have hz : ∀ u v : ZMod 3, u^2+5*v^2=0 → u=v ∨ u= -v := by decide
    have hm := congrArg (fun z:ℤ => (z:ZMod 3)) he
    push_cast at hm
    rw [show (3:ZMod 3)=0 by decide,mul_zero] at hm
    obtain ⟨z,hd,hz2⟩ : ∃ z : ℤ, (3:ℤ)∣x-z ∧ z^2=y^2 := by
      rcases hz x y hm with hh|hh
      · refine ⟨y, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_,rfl⟩
        push_cast;exact sub_eq_zero.mpr hh
      · refine ⟨-y, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_,by ring⟩
        push_cast;exact sub_eq_zero.mpr hh
    obtain ⟨v,hv⟩ := hd
    have hu : x+5*z=3*(v+2*z) := by linarith
    apply five_definite_witness (t:=2) hp h11 (v+2*z) v (by decide)
    norm_num
    nlinarith only [he,hz2,
      congrArg (fun z:ℤ => z^2) hu,congrArg (fun z:ℤ => z^2) hv]
  · exact five_definite_witness (t:=4) hp h11 x y (by decide) (by norm_num; linarith)

theorem five_of_neg_ten {p : ℕ} (hp : p.Prime) (h11 : 10 < p)
    (h : IsSquare (-10:ZMod p)) : Attained (5*p) := by
  obtain ⟨x,y,t,ht0,ht7,he⟩ := pos_form_vector (D:=10) hp (hp.odd_of_ne_two (by omega))
    (by decide) (by simpa using h)
  norm_num at ht7 he
  have exclude_three (u : ℤ) (hu : t=3*u) (hu0 : u=1 ∨ u=2) : False := by
    have hz : ∀ a b : ZMod 3, a^2+10*b^2=0 → a=0 ∧ b=0 := by decide
    have hm := congrArg (fun z:ℤ => (z:ZMod 3)) he
    rw [hu] at hm;push_cast at hm
    simp only [show (3:ZMod 3)=0 by decide,zero_mul,mul_zero] at hm
    obtain ⟨xx,hxx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hz x y hm).1
    obtain ⟨yy,hyy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hz x y hm).2
    norm_num at hxx hyy
    rw [hxx,hyy,hu] at he
    have hdp : (3:ℤ)∣(p:ℤ)*u := ⟨xx^2+10*yy^2,by nlinarith only [he]⟩
    have hdu : ¬(3:ℤ)∣u := by omega
    have hd := ((show Prime (3:ℤ) by norm_num).dvd_mul.mp hdp).resolve_right hdu
    have hdn : 3∣p := by exact_mod_cast hd
    rcases (Nat.dvd_prime hp).mp hdn with hh|hh <;> omega
  have htmax : t ≤ 6 := by omega
  interval_cases t
  · exact ten_definite_witness (a:=1) (b:=10) hp h11 x y (by decide) (by decide) (by decide)
      (by norm_num; linarith)
  · obtain ⟨a,ha⟩ := (Int.even_pow.mp (show Even (x^2) from ⟨(p:ℤ)-5*y^2,by linarith⟩)).1
    exact ten_definite_witness (a:=2) (b:=5) hp h11 a y (by decide) (by decide) (by decide)
      (by rw [ha] at he;norm_num;nlinarith)
  · exact False.elim (exclude_three 1 (by decide) (Or.inl rfl))
  · obtain ⟨a,ha⟩ := (Int.even_pow.mp (show Even (x^2) from ⟨2*(p:ℤ)-5*y^2,by linarith⟩)).1
    obtain ⟨b,hb⟩ := (Int.even_pow.mp (show Even (y^2) from
      ⟨(p:ℤ)-a^2-2*y^2,by rw [ha] at he;nlinarith⟩)).1
    exact ten_definite_witness (a:=1) (b:=10) hp h11 a b (by decide) (by decide) (by decide)
      (by rw [ha,hb] at he;norm_num;nlinarith)
  · have hd : (5:ℤ)∣x^2 := ⟨(p:ℤ)-2*y^2,by linarith⟩
    obtain ⟨a,ha⟩ := (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow hd
    exact ten_definite_witness (a:=5) (b:=2) hp h11 a y (by decide) (by decide) (by decide)
      (by rw [ha] at he;norm_num;nlinarith)
  · exact False.elim (exclude_three 2 (by decide) (Or.inr rfl))

private theorem five_indefinite_norm {p : ℕ} (hp : p.Prime) (h11 : 10 < p)
    (hs : IsSquare (5:ZMod p)) : ∃ a b : ℤ, a^2-5*b^2=p ∨ a^2-5*b^2= -(p:ℤ) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hs
  obtain ⟨x,y,hne,hx,hy,he⟩ := short_vector (U:=1) (V:=1) hp (by decide) (by decide) r
  norm_num at hx hy
  have hstrict (z : ℤ) (hz : z^2≤p) : z^2 < p := by
    apply lt_of_le_of_ne hz
    intro hh
    exact hp.not_isSquare ⟨z.natAbs,by
      exact_mod_cast (show (p:ℤ)=(z.natAbs:ℤ)*z.natAbs by simpa [←sq] using hh.symm)⟩
  have hx' := hstrict x hx
  have hy' := hstrict y hy
  have hm : ((x^2-5*y^2:ℤ):ZMod p)=0 := by
    push_cast;rw [he]
    linear_combination -(y:ZMod p)^2*hr
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have hpz : (0:ℤ) < p := by exact_mod_cast hp.pos
  have ht1 : t < 1 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn hpz.le,sq_nonneg y]
  have ht5 : -5 < t := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn hpz.le,sq_nonneg x]
  have hprod3 (e : ℤ) (hp3 : e=(p:ℤ)) (h3 : (3:ℤ)∣e) : False := by
    rw [hp3] at h3
    have hd : 3∣p := by exact_mod_cast h3
    rcases (Nat.dvd_prime hp).mp hd with hh|hh <;> omega
  interval_cases t
  · have h4 : ∀ u v : ZMod 4, u^2-5*v^2=0 →
        (u=0 ∨ u=2) ∧ (v=0 ∨ v=2) ∨ u+v=0 ∨ u-v=0 := by decide
    have hmod := congrArg (fun z:ℤ => (z:ZMod 4)) ht
    push_cast at hmod
    rw [show (-4:ZMod 4)=0 by decide,mul_zero] at hmod
    rcases h4 x y hmod with hpar | hplus | hminus
    · have hev (z : ℤ) (hz : (z:ZMod 4)=0 ∨ (z:ZMod 4)=2) : Even z := by
        rcases hz with h|h
        · obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
          exact ⟨2*u,by omega⟩
        · have hd : ((z-2:ℤ):ZMod 4)=0 := by push_cast;rw [h];ring
          obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
          exact ⟨2*u+1,by omega⟩
      obtain ⟨a,ha⟩ := hev x hpar.1
      obtain ⟨b,hb⟩ := hev y hpar.2
      exact ⟨a,b,Or.inr (by rw [ha,hb] at ht;nlinarith)⟩
    · have hd : (((x+y:ℤ)):ZMod 4)=0 := by push_cast;exact hplus
      obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
      norm_num at hv
      have hu : x+5*y = 4*(v+y) := by linarith
      refine ⟨v+y,v,Or.inl ?_⟩
      nlinarith only [ht,congrArg (fun z:ℤ => z^2) hv,congrArg (fun z:ℤ => z^2) hu]
    · have hd : (((x-y:ℤ)):ZMod 4)=0 := by push_cast;exact hminus
      obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
      norm_num at hv
      have hu : x-5*y=4*(v-y) := by linarith
      refine ⟨v-y,v,Or.inl ?_⟩
      nlinarith only [ht,congrArg (fun z:ℤ => z^2) hv,congrArg (fun z:ℤ => z^2) hu]
  · have h3 : ∀ u v : ZMod 3, u^2-5*v^2=0 → u=0 ∧ v=0 := by decide
    have hmod := congrArg (fun z:ℤ => (z:ZMod 3)) ht
    push_cast at hmod
    rw [show (-3:ZMod 3)=0 by decide,mul_zero] at hmod
    obtain ⟨A,hA⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h3 x y hmod).1
    obtain ⟨B,hB⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h3 x y hmod).2
    norm_num at hA hB
    exact False.elim (hprod3 p rfl ⟨5*B^2-A^2,by rw [hA,hB] at ht;nlinarith⟩)
  · have h4 : ∀ u v : ZMod 4, u^2-5*v^2≠2 := by decide
    have hodd := hp.odd_of_ne_two (by omega)
    obtain ⟨z,hz⟩ := hodd
    have hm4 := congrArg (fun z:ℤ => (z:ZMod 4)) ht
    rw [hz] at hm4;push_cast at hm4
    exact False.elim (h4 x y (hm4.trans (by
      calc
        _ = (-2:ZMod 4) + (4:ZMod 4)*(-z) := by ring
        _ = 2 := by rw [show (4:ZMod 4)=0 by decide,zero_mul,add_zero];decide)))
  · exact ⟨x,y,Or.inr (by linarith)⟩
  · have hy0 : y≠0 := by rintro rfl;norm_num at ht;rcases hne with hh|hh <;> simp_all
    have hq : IsSquare (5:ℚ) := by
      refine ⟨(x:ℚ)/y,?_⟩
      have hyq : (y:ℚ) ≠ 0 := by exact_mod_cast hy0
      field_simp
      exact_mod_cast (show 5*y^2=x^2 by nlinarith)
    norm_num at hq

private theorem five_pos_witness {p X Y : ℕ} (hp : p.Prime)
    (he : X^2=p+5*Y^2) (hy : 6*Y^2≤p) : Attained (5*p) := by
  have hY : 0 < Y := by
    by_contra! hn
    have hz : Y=0 := by omega
    simp [hz] at he
    exact hp.not_isSquare ⟨X,by simpa [sq] using he.symm⟩
  apply attained_unordered (k:=p) (m:=30*Y^2) (A:=30*p*X*Y) hp.pos (by positivity)
    (by omega) (by omega)
  calc
    _ = 900*p^2*Y^2*(p+5*Y^2) := by ring
    _ = _ := by rw [←he];ring

private theorem five_neg_witness {p X Y : ℕ} (hp : p.Prime) (hp11 : 10 < p)
    (he : 5*Y^2=p+X^2) (hx : 6*X^2≤5*p) : Attained (5*p) := by
  have hX : 0 < X := by
    by_contra! hn
    have hz : X=0 := by omega
    simp [hz] at he
    have hd : 5∣p := ⟨Y^2,he.symm⟩
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  apply attained_unordered (k:=p) (m:=6*X^2) (A:=30*p*X*Y) hp.pos (by positivity)
    (by omega) hx
  calc
    _ = 180*p^2*X^2*(p+X^2) := by ring
    _ = _ := by rw [←he];ring

theorem five_of_pos_five {p : ℕ} (hp : p.Prime) (h11 : 10 < p)
    (hs : IsSquare (5:ZMod p)) : Attained (5*p) := by
  classical
  let P (n : ℕ) : Prop := ∃ z : ℤ, z^2-5*(n:ℤ)^2=p ∨ z^2-5*(n:ℤ)^2= -(p:ℤ)
  have ex : ∃ n, P n := by
    obtain ⟨a,b,h⟩ := five_indefinite_norm hp h11 hs
    exact ⟨b.natAbs,a,by simpa using h⟩
  let Y := Nat.find ex
  obtain ⟨z,hz⟩ := Nat.find_spec ex
  let X := z.natAbs
  have hw : (X:ℤ)^2-5*(Y:ℤ)^2=p ∨ (X:ℤ)^2-5*(Y:ℤ)^2= -(p:ℤ) := by
    simpa [Y,X] using hz
  let u : ℤ := 2*(X:ℤ)-5*(Y:ℤ)
  let v : ℤ := (X:ℤ)-2*(Y:ℤ)
  have ht : u^2-5*v^2= -((X:ℤ)^2-5*(Y:ℤ)^2) := by dsimp [u,v];ring
  have hsm : P v.natAbs := by
    refine ⟨u,?_⟩
    simp only [Int.natCast_natAbs, sq_abs]
    rcases hw with h|h
    · exact Or.inr (by rw [ht,h])
    · exact Or.inl (by rw [ht,h];ring)
  have hm : (Y:ℤ)≤|v| := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast (Nat.find_min' ex hsm)
  have hxy : X ≤ Y ∨ 3*Y ≤ X := by
    by_cases hv : 0≤v
    · rw [abs_of_nonneg hv] at hm
      dsimp [v] at hm
      omega
    · rw [abs_of_nonpos (by omega : v≤0)] at hm
      dsimp [v] at hm
      omega
  have hxz : (0:ℤ)≤X := Nat.cast_nonneg _
  have hyz : (0:ℤ)≤Y := Nat.cast_nonneg _
  have hpz : (0:ℤ) < p := by exact_mod_cast hp.pos
  rcases hxy with hxy|hxy
  · have hsq := Nat.pow_le_pow_left hxy 2
    have hsq' : (X:ℤ)^2≤(Y:ℤ)^2 := by exact_mod_cast hsq
    have he : (X:ℤ)^2-5*(Y:ℤ)^2= -(p:ℤ) := hw.resolve_left (by nlinarith [sq_nonneg (Y:ℤ)])
    apply five_neg_witness (X:=X) (Y:=Y) hp h11
    · exact_mod_cast (show 5*(Y:ℤ)^2=(p:ℤ)+X^2 by linarith)
    · exact_mod_cast (show 6*(X:ℤ)^2≤5*p by nlinarith [sq_nonneg (Y:ℤ)])
  · have hsq := Nat.pow_le_pow_left hxy 2
    have hsq' : (3*(Y:ℤ))^2≤(X:ℤ)^2 := by exact_mod_cast hsq
    have he : (X:ℤ)^2-5*(Y:ℤ)^2=p := hw.resolve_right (by nlinarith [sq_nonneg (Y:ℤ)])
    by_cases hy : 6*Y^2≤p
    · exact five_pos_witness (X:=X) (Y:=Y) hp (by exact_mod_cast
        (show (X:ℤ)^2=p+5*(Y:ℤ)^2 by linarith)) hy
    · have hh : (p:ℤ) < 6*(Y:ℤ)^2 := by exact_mod_cast (show p < 6*Y^2 by omega)
      have h3 : (3:ℤ)*X≤10*Y := by
        by_contra! hn
        have hss := pow_lt_pow_left₀ hn (by positivity : (0:ℤ)≤10*Y) (by decide : 2≠0)
        nlinarith [sq_nonneg (Y:ℤ)]
      have hu0 : 0≤u := by dsimp [u];omega
      have hub : 3*u≤5*(Y:ℤ) := by dsimp [u];omega
      have hsp := pow_le_pow_left₀ (by positivity : (0:ℤ)≤3*u) hub 2
      have hbd : 6*u^2≤5*(p:ℤ) := by nlinarith [sq_nonneg (Y:ℤ)]
      have huv : 5*v^2=(p:ℤ)+u^2 := by linarith
      apply five_neg_witness (X:=u.natAbs) (Y:=v.natAbs) hp h11
      · exact_mod_cast (show 5*(v.natAbs:ℤ)^2=(p:ℤ)+(u.natAbs:ℤ)^2 by simpa using huv)
      · exact_mod_cast (show 6*(u.natAbs:ℤ)^2≤5*(p:ℤ) by simpa using hbd)

private theorem mul_nonsquares {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : ¬IsSquare (a:ZMod p)) (hb : ¬IsSquare (b:ZMod p)) :
    IsSquare ((a*b:ℤ):ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h0 : ((a*b:ℤ):ZMod p)=0
  · rw [h0];exact IsSquare.zero
  apply (legendreSym.eq_one_iff p h0).mp
  rw [legendreSym.mul, (legendreSym.eq_neg_one_iff p).mpr ha,
    (legendreSym.eq_neg_one_iff p).mpr hb]
  decide

/-- Every product of 5 and a distinct prime in the two exceptional classes is attained. -/
theorem attained_five_prime {p : ℕ} (hp : p.Prime) (hc : p%8=5 ∨ p%8=7) :
    Attained (5*p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h11 : 10 < p
  · by_cases hm : IsSquare (-5:ZMod p)
    · exact five_of_neg_five hp h11 hm
    rcases hc with h|h
    · have h2 : ¬IsSquare (2:ZMod p) := by
        rw [ZMod.exists_sq_eq_two_iff (by omega : p≠2)]
        omega
      have hh := mul_nonsquares hp (a:=-5) (b:=2) (by simpa using hm) (by simpa using h2)
      exact five_of_neg_ten hp h11 (by norm_num at hh ⊢; exact hh)
    · have hneg : ¬IsSquare (-1:ZMod p) := by
        rintro ⟨v,hv⟩
        have ht := ZMod.mod_four_ne_three_of_sq_eq_neg_one (y:=v) (by simpa [sq] using hv.symm)
        omega
      have hh := mul_nonsquares hp (a:=-5) (b:=-1) (by simpa using hm) (by simpa using hneg)
      exact five_of_pos_five hp h11 (by norm_num at hh ⊢;exact hh)
  · have h : p=5 ∨ p=7 := by omega
    rcases h with rfl|rfl
    · exact ⟨12,12,420,by decide,by decide,by decide,by decide⟩
    · exact ⟨35,2,420,by decide,by decide,by decide,by decide⟩

/-- The remaining nonrepresented twice-prime branch of the original conjecture. -/
theorem twice_prime_residual {p : ℕ} (hp : p.Prime) (hc : p%8=5 ∨ p%8=7)
    (hr : ¬InQuadraticRange p) : (¬ Attained (2*p)) ↔ p%24=13 := by
  constructor
  · intro h
    rcases hc with hh|hh
    · by_contra hl
      have hmod : p%24=5 ∨ p%24=21 := by omega
      rcases hmod with h5|h21
      · exact h (two_prime_of_five hp h5)
      · have hd : 3∣p := by omega
        rcases (Nat.dvd_prime hp).mp hd with hz|hz <;> omega
    · exact False.elim (h (two_prime_of_seven hp hh))
  · exact fun h ht => hr (range_of_thirteen hp h ht)


private theorem weighted_vector {p a U V : ℕ} (hp : p.Prime) (ha : 0 < a) (hap : a < p)
    (hu : 0 < U) (hv : 0 < V) (b : ℤ) (hs : IsSquare (-((a:ℤ)*b):ZMod p)) :
    ∃ x y t : ℤ, (x≠0 ∨ y≠0) ∧ (V:ℤ)*x^2≤U*p ∧ (U:ℤ)*y^2≤V*p ∧
      (a:ℤ)*x^2+b*y^2=p*t := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hs
  have haz : (a:ZMod p)≠0 := by
    intro hh
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hh
    exact (not_le_of_gt hap) (Nat.le_of_dvd ha hd)
  obtain ⟨x,y,hne,hx,hy,he⟩ := short_vector (U:=U) (V:=V) hp hu hv (r/a)
  have hm : (((a:ℤ)*x^2+b*y^2:ℤ):ZMod p)=0 := by
    push_cast
    rw [he]
    field_simp [haz]
    push_cast at hr
    linear_combination -(y:ZMod p)^2*hr
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  exact ⟨x,y,t,hne,hx,hy,ht⟩

private theorem mod_obstruction {p : ℕ} {A B x y t : ℤ}
    (h : A*x^2+B*y^2=(p:ℤ)*t) (d : ℕ) (P : ZMod d → Prop) (hp : P p)
    (hi : ∀ u v z : ZMod d, P z → (A:ZMod d)*u^2+(B:ZMod d)*v^2≠z*(t:ZMod d)) :
    False := by
  apply hi x y p hp
  simpa using congrArg (fun n:ℤ => (n:ZMod d)) h

private theorem seven_weighted {p : ℕ} (hp : p.Prime) (hlarge : 14 < p)
    (hp8 : (p:ZMod 8)=5) (hp7 : (p:ZMod 7)=3 ∨ (p:ZMod 7)=5 ∨ (p:ZMod 7)=6)
    {b : ℤ} (hb : b=14 ∨ b=(-7))
    (hp5 : (b=14 → (p:ZMod 5)=1 ∨ (p:ZMod 5)=4) ∧
       (b=(-7) → (p:ZMod 5)=2 ∨ (p:ZMod 5)=3))
    (hs : IsSquare (-((5:ℤ)*b):ZMod p)) :
    ∃ x y : ℤ, 5*x^2+b*y^2=p := by
  have oddp := hp.odd_of_ne_two (by omega)
  have hpz : (0:ℤ) < p := by exact_mod_cast hp.pos
  have small (z : ℤ) (h : z^2≤p) : z^2 < p := by
    apply lt_of_le_of_ne h
    intro hh
    exact hp.not_isSquare ⟨z.natAbs,by
      exact_mod_cast (show (p:ℤ)=(z.natAbs:ℤ)*z.natAbs by simpa [←sq] using hh.symm)⟩
  have sieve {x y t : ℤ} (he : 5*x^2+b*y^2=p*t) (nb : -7 < t ∧ t < 17) :
      (b=14 → t=1 ∨ t=4 ∨ t=9 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t < 0 ∨ t=0) ∧
      (b=(-7) → t=0 ∨ t=1 ∨ t=4 ∨ 4 < t) := by
    obtain ⟨nl,nu⟩ := nb
    constructor <;> intro hz <;> subst b
    · have h5 := hp5.1 rfl
      interval_cases t <;> first | decide |
        exact False.elim (mod_obstruction he 8 (fun z => z=5) hp8 (by decide)) |
        exact False.elim (mod_obstruction he 5 (fun z => z=1 ∨ z=4) h5 (by decide)) |
        exact False.elim (mod_obstruction he 7 (fun z => z=3 ∨ z=5 ∨ z=6) hp7 (by decide))
    · have h5 := hp5.2 rfl
      interval_cases t <;> first | decide |
        exact False.elim (mod_obstruction he 8 (fun z => z=5) hp8 (by decide)) |
        exact False.elim (mod_obstruction he 5 (fun z => z=2 ∨ z=3) h5 (by decide)) |
        exact False.elim (mod_obstruction he 7 (fun z => z=3 ∨ z=5 ∨ z=6) hp7 (by decide))
  have reduce4 (b : ℤ) (hb : b=14 ∨ b=(-7)) {x y h : ℤ} (he : 5*x^2+b*y^2=4*h) :
      ∃ a c : ℤ, 5*a^2+b*c^2=h := by
    have hz : ∀ B u v : ZMod 4, (B=14 ∨ B=(-7)) → 5*u^2+B*v^2=0 →
        (u=0 ∨ u=2) ∧ (v=0 ∨ v=2) := by decide
    have hmod := congrArg (fun z:ℤ => (z:ZMod 4)) he
    push_cast at hmod
    rw [show (4:ZMod 4)=0 by decide,zero_mul] at hmod
    have hev (z : ℤ) (hz : (z:ZMod 4)=0 ∨ (z:ZMod 4)=2) : Even z := by
      rcases hz with h|h
      · obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
        exact ⟨2*u,by omega⟩
      · have hd : ((z-2:ℤ):ZMod 4)=0 := by push_cast;rw [h];ring
        obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
        exact ⟨2*u+1,by omega⟩
    obtain ⟨hu,hv⟩ := hz b x y (by rcases hb with rfl|rfl <;> norm_num) hmod
    obtain ⟨a,ha⟩ := hev x hu
    obtain ⟨c,hc⟩ := hev y hv
    refine ⟨a,c,?_⟩
    rw [ha,hc] at he;nlinarith only [he]
  rcases hb with rfl|rfl
  · obtain ⟨x,y,t,hne,hx,hy,he⟩ := weighted_vector (a:=5) (U:=5) (V:=3) hp (by decide)
      (by omega) (by decide) (by decide) 14 hs
    norm_num at hx hy he
    have hlow : 0 < t := by
      by_contra! hn
      rcases hne with hh|hh <;> nlinarith [sq_nonneg x,sq_nonneg y,
        sq_pos_of_ne_zero hh,mul_nonpos_of_nonneg_of_nonpos hpz.le hn]
    have hhigh : t < 17 := by
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_left hn hpz.le]
    have ht := (sieve he (by omega)).1 rfl
    have rr3 (v : ℤ) (htv : t=3*v) : ∃ a c : ℤ, 3*(5*a^2+14*c^2)=(p:ℤ)*v := by
      have hz : ∀ u v : ZMod 3, 5*u^2+14*v^2=0 → u=0 ∧ v=0 := by decide
      have hm := congrArg (fun z:ℤ => (z:ZMod 3)) he
      rw [htv] at hm;push_cast at hm
      simp only [show (3:ZMod 3)=0 by decide,zero_mul,mul_zero] at hm
      obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hz x y hm).1
      obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hz x y hm).2
      norm_num at ha hc
      exact ⟨a,c,by rw [ha,hc,htv] at he;nlinarith only [he]⟩
    rcases ht with ht|ht|ht|ht|ht|ht|hh|hh <;> first | omega | skip
    · exact ⟨x,y,by rw [ht] at he;linarith⟩
    · exact reduce4 14 (Or.inl rfl) (by rw [ht] at he;linarith : 5*x^2+14*y^2=4*(p:ℤ))
    · obtain ⟨a,c,h⟩ := rr3 3 (by omega)
      exact ⟨a,c,by linarith⟩
    · rw [ht] at he
      have hd2 : (2:ℤ)∣x^2 := by omega
      have hd7 : (7:ℤ)∣x^2 := by omega
      obtain ⟨a,ha⟩ := (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow hd2
      obtain ⟨d,hd⟩ := (show Prime (7:ℤ) by norm_num).dvd_of_dvd_pow hd7
      have h14 : (14:ℤ)∣x := by omega
      obtain ⟨v,hv⟩ := h14
      have hp' : (p:ℤ)=70*v^2+y^2 := by rw [hv] at he;nlinarith only [he]
      have hm := congrArg (fun z:ℤ => (z:ZMod 8)) hp'
      push_cast at hm
      have hi : ∀ a b : ZMod 8, 70*a^2+b^2≠5 := by decide
      exact False.elim (hi v y (by rw [hp8] at hm;exact hm.symm))
    · obtain ⟨a,c,h⟩ := rr3 5 (by omega)
      have hd : (3:ℤ)∣(p:ℤ)*5 := ⟨_,h.symm⟩
      have hpd := ((show Prime (3:ℤ) by norm_num).dvd_mul.mp hd).resolve_right (by decide)
      have hd' : 3∣p := by exact_mod_cast hpd
      rcases (Nat.dvd_prime hp).mp hd' with hh|hh <;> omega
    · obtain ⟨a,c,h⟩ := reduce4 14 (Or.inl rfl) (by rw [ht] at he;linarith :
        5*x^2+14*y^2=4*(4*(p:ℤ)))
      exact reduce4 14 (Or.inl rfl) h
  · obtain ⟨x,y,t,hne,hx,hy,he⟩ := weighted_vector (a:=5) (U:=1) (V:=1) hp (by decide)
      (by omega) (by decide) (by decide) (-7) hs
    norm_num at hx hy he
    have hx' := small x hx
    have hy' := small y hy
    have hl : -7 < t := by by_contra! hn;nlinarith [mul_le_mul_of_nonneg_left hn hpz.le,sq_nonneg x]
    have hu : t < 5 := by by_contra! hn;nlinarith [mul_le_mul_of_nonneg_left hn hpz.le,sq_nonneg y]
    have he' : 5*x^2+(-7)*y^2=(p:ℤ)*t := by linarith
    have ht := (sieve he' (by omega)).2 rfl
    rcases ht with ht|ht|ht|hl
    · have hy0 : y≠0 := by
        rintro rfl
        rw [ht] at he
        norm_num at he
        rcases hne with hh|hh <;> simp_all
      have hq : IsSquare (35:ℚ) := by
        refine ⟨5*(x:ℚ)/y,?_⟩
        have hyy : (y:ℚ)≠0 := by exact_mod_cast hy0
        field_simp
        rw [ht] at he
        norm_num
        exact_mod_cast (show 35*y^2=25*x^2 by nlinarith)
      norm_num at hq
    · exact ⟨x,y,by rw [ht] at he;linarith⟩
    · exact reduce4 (-7) (Or.inr rfl) (by rw [ht] at he;linarith : 5*x^2+(-7)*y^2=4*(p:ℤ))
    · omega

private theorem no_inert_division {p d : ℕ} (hp : p.Prime) (hd : d.Prime) (hdp : d < p)
    {a b x y t : ℤ} (h : a*x^2+b*y^2=(p:ℤ)*(d*t))
    (ht : ¬(d:ℤ)∣t)
    (hinert : ∀ u v : ZMod d, (a:ZMod d)*u^2+b*v^2=0 → u=0 ∧ v=0) : False := by
  have hm := congrArg (fun z:ℤ => (z:ZMod d)) h
  push_cast at hm
  simp only [ZMod.natCast_self,zero_mul,mul_zero] at hm
  obtain ⟨X,hX⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hinert x y hm).1
  obtain ⟨Y,hY⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hinert x y hm).2
  have hdz : (0:ℤ) < d := by exact_mod_cast hd.pos
  have hdiv : (d:ℤ)∣(p:ℤ)*t := by
    refine ⟨a*X^2+b*Y^2,?_⟩
    apply Int.eq_of_mul_eq_mul_left (ne_of_gt hdz)
    rw [hX,hY] at h
    nlinarith only [h]
  have hdZ : Prime (d:ℤ) := Nat.prime_iff_prime_int.mp hd
  have hd' : d∣p := by exact_mod_cast (hdZ.dvd_mul.mp hdiv).resolve_right ht
  have := hd.two_le
  rcases (Nat.dvd_prime hp).mp hd' with h|h <;> omega

private theorem seven_pos_norm {p : ℕ} (hp : p.Prime) (hp40 : 40 < p)
    (hs : IsSquare (-7:ZMod p)) : ∃ x y : ℤ, x^2+7*y^2=p := by
  obtain ⟨x,y,t,ht,htb,h⟩ := pos_form_vector (D:=7) hp (hp.odd_of_ne_two (by omega))
    (by decide) (by simpa using hs)
  norm_num at h htb
  have hmax : t≤5 := by omega
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := hodd
  have hp8 : (p:ZMod 8)=1 ∨ (p:ZMod 8)=3 ∨ (p:ZMod 8)=5 ∨ (p:ZMod 8)=7 := by
    rw [← ZMod.natCast_mod p 8]
    rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with hh|hh|hh|hh <;> simp [hh]
  interval_cases t
  · exact ⟨x,y,by linarith⟩
  · exact False.elim (mod_obstruction (A:=1) (B:=7) (x:=x) (y:=y) (t:=2) (p:=p)
      (by norm_num;linarith) 8 (fun z => z=1 ∨ z=3 ∨ z=5 ∨ z=7) hp8 (by decide))
  · exact False.elim (no_inert_division (d:=3) (a:=1) (b:=7) (x:=x) (y:=y) (t:=1) hp
      (by decide) (by omega) (by norm_num;linarith) (by decide) (by decide))
  · have hz : ∀ u v z : ZMod 8, (z=1 ∨ z=3 ∨ z=5 ∨ z=7) → u^2+7*v^2=z*4 →
        (u=0 ∨ u=2 ∨ u=4 ∨ u=6) ∧ (v=0 ∨ v=2 ∨ v=4 ∨ v=6) := by decide
    have hmod := congrArg (fun z:ℤ => (z:ZMod 8)) h
    push_cast at hmod
    have hEven (z : ℤ) (hh : (z:ZMod 8)=0 ∨ (z:ZMod 8)=2 ∨ (z:ZMod 8)=4 ∨ (z:ZMod 8)=6) :
        Even z := by
      have helper (c : ℤ) (hc : (z:ZMod 8)=(c:ZMod 8)) (e : Even c) : Even z := by
        have hw : ((z-c:ℤ):ZMod 8)=0 := by push_cast;rw [hc];ring
        obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hw
        obtain ⟨k,hk⟩ := e
        exact ⟨4*v+k,by omega⟩
      rcases hh with h0|h2|h4|h6
      · exact helper 0 (by simpa using h0) (by decide)
      · exact helper 2 (by simpa using h2) (by decide)
      · exact helper 4 (by simpa using h4) (by decide)
      · exact helper 6 (by simpa using h6) (by decide)
    obtain ⟨a,ha⟩ := hEven x (hz x y p hp8 hmod).1
    obtain ⟨b,hb⟩ := hEven y (hz x y p hp8 hmod).2
    exact ⟨a,b,by rw [ha,hb] at h;nlinarith only [h]⟩
  · exact False.elim (no_inert_division (d:=5) (a:=1) (b:=7) (x:=x) (y:=y) (t:=1) hp
      (by decide) (by omega) (by norm_num;linarith) (by decide) (by decide))

private theorem seven_neg_norm {p : ℕ} (hp : p.Prime) (hp40 : 40 < p)
    (hs : IsSquare (7:ZMod p)) :
    ∃ x y : ℤ, (x^2-7*y^2=p ∨ x^2-7*y^2= -(p:ℤ)) ∨
      (x^2-7*y^2=2*p ∨ x^2-7*y^2= -2*(p:ℤ)) := by
  obtain ⟨x,y,t,hne,hx,hy,h⟩ := weighted_vector (a:=1) (U:=1) (V:=1) hp (by decide)
    (by omega) (by decide) (by decide) (-7) (by norm_num;exact hs)
  norm_num at hx hy h
  have hstrict (z : ℤ) (h : z^2≤p) : z^2 < p := by
    apply lt_of_le_of_ne h
    intro hh
    exact hp.not_isSquare ⟨z.natAbs,by
      exact_mod_cast (show (p:ℤ)=(z.natAbs:ℤ)*z.natAbs by simpa [←sq] using hh.symm)⟩
  have hx' := hstrict x hx
  have hy' := hstrict y hy
  have hpz : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hlow : -7 < t := by by_contra! hn; nlinarith [mul_le_mul_of_nonneg_left hn hpz.le,sq_nonneg x]
  have hhigh : t < 1 := by by_contra! hn; nlinarith [mul_le_mul_of_nonneg_left hn hpz.le,sq_nonneg y]
  have third (e : ℤ) (ht : t= -3*e) : ∃ a b : ℤ, a^2-7*b^2=e*p := by
    have h3 : ∀ u v : ZMod 3, u^2-7*v^2=0 → u=v ∨ u= -v := by decide
    have hm := congrArg (fun z:ℤ => (z:ZMod 3)) h
    rw [ht] at hm;push_cast at hm
    simp only [show (-3:ZMod 3)=0 by decide,zero_mul,mul_zero] at hm
    obtain ⟨z,hd,hz⟩ : ∃ z : ℤ, (3:ℤ)∣x-z ∧ z^2=y^2 := by
      rcases h3 x y (by linear_combination hm) with hh|hh
      · exact ⟨y,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          (show ((x-y:ℤ):ZMod 3)=0 by push_cast;rw [hh];ring),rfl⟩
      · exact ⟨-y,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          (show ((x- -y:ℤ):ZMod 3)=0 by push_cast;rw [hh];ring),by ring⟩
    obtain ⟨v,hv⟩ := hd
    have hu : 2*x+7*z=3*(3*z+2*v) := by linarith
    have hw : x+2*z=3*(z+v) := by linarith
    refine ⟨3*z+2*v,z+v,?_⟩
    rw [ht] at h
    nlinarith only [h,hz,congrArg (fun a:ℤ => a^2) hu,congrArg (fun a:ℤ => a^2) hw]
  interval_cases t
  · obtain ⟨a,b,hab⟩ := third 2 (by decide)
    exact ⟨a,b,Or.inr (Or.inl hab)⟩
  · exact False.elim (no_inert_division (d:=5) (a:=1) (b:=-7) (x:=x) (y:=y) (t:=-1) hp
      (by decide) (by omega) (by norm_num;linarith) (by decide) (by decide))
  · have hd : ∀ u v z : ZMod 8, (z=1 ∨ z=3 ∨ z=5 ∨ z=7) → u^2-7*v^2=z*(-4) →
        (u=0 ∨ u=2 ∨ u=4 ∨ u=6) ∧ (v=0 ∨ v=2 ∨ v=4 ∨ v=6) := by decide
    obtain ⟨q,hq⟩ := hp.odd_of_ne_two (by omega)
    have hp8 : (p:ZMod 8)=1 ∨ (p:ZMod 8)=3 ∨ (p:ZMod 8)=5 ∨ (p:ZMod 8)=7 := by
      rw [← ZMod.natCast_mod p 8]
      rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with hh|hh|hh|hh <;> simp [hh]
    have hm := congrArg (fun z:ℤ => (z:ZMod 8)) h
    push_cast at hm
    obtain ⟨h1,h2⟩ := hd x y p hp8 (by linear_combination hm)
    have hEven (z : ℤ) (hh : (z:ZMod 8)=0 ∨ (z:ZMod 8)=2 ∨ (z:ZMod 8)=4 ∨ (z:ZMod 8)=6) :
        Even z := by
      have helper (c : ℤ) (hc : (z:ZMod 8)=(c:ZMod 8)) (e : Even c) : Even z := by
        have hw : ((z-c:ℤ):ZMod 8)=0 := by push_cast;rw [hc];ring
        obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hw
        obtain ⟨k,hk⟩ := e
        exact ⟨4*v+k,by omega⟩
      rcases hh with h0|h2|h4|h6
      · exact helper 0 (by simpa using h0) (by decide)
      · exact helper 2 (by simpa using h2) (by decide)
      · exact helper 4 (by simpa using h4) (by decide)
      · exact helper 6 (by simpa using h6) (by decide)
    obtain ⟨a,ha⟩ := hEven x h1
    obtain ⟨b,hb⟩ := hEven y h2
    exact ⟨a,b,Or.inl (Or.inr (by rw [ha,hb] at h;nlinarith only [h]))⟩
  · obtain ⟨a,b,hab⟩ := third 1 (by decide)
    exact ⟨a,b,Or.inl (Or.inl (by simpa using hab))⟩
  · exact ⟨x,y,Or.inr (Or.inr (by linarith))⟩
  · exact ⟨x,y,Or.inl (Or.inr (by linarith))⟩
  · have hy0 : y≠0 := by rintro rfl;norm_num at h;rcases hne with hh|hh <;> simp_all
    have hq : IsSquare (7:ℚ) := by
      refine ⟨(x:ℚ)/y,?_⟩
      have hyy : (y:ℚ)≠0 := by exact_mod_cast hy0
      field_simp
      exact_mod_cast (show 7*y^2=x^2 by nlinarith)
    norm_num at hq

private theorem reduced_seven {p : ℕ} (hp : p.Prime) (hp40 : 40 < p) (h : IsSquare (7:ZMod p)) :
    ∃ X Y T : ℕ, (T=1 ∨ T=2) ∧
      ((X:ℤ)^2-7*(Y:ℤ)^2=T*p ∨ (X:ℤ)^2-7*(Y:ℤ)^2= -(T*(p:ℤ))) ∧
      2*(Y:ℤ)^2≤((X:ℤ)-3*Y)^2 := by
  classical
  let P (n : ℕ) : Prop := ∃ x y : ℤ,
    ((x^2-7*y^2=p ∨ x^2-7*y^2= -(p:ℤ)) ∧ n=2*y.natAbs^2) ∨
    ((x^2-7*y^2=2*p ∨ x^2-7*y^2= -2*(p:ℤ)) ∧ n=y.natAbs^2)
  have ex : ∃ n, P n := by
    obtain ⟨x,y,hh|hh⟩ := seven_neg_norm hp hp40 h
    · exact ⟨_,x,y,Or.inl ⟨hh,rfl⟩⟩
    · exact ⟨_,x,y,Or.inr ⟨hh,rfl⟩⟩
  obtain ⟨x,y,hw⟩ := Nat.find_spec ex
  let X := x.natAbs
  let Y := y.natAbs
  let a : ℤ := 3*(X:ℤ)-7*Y
  let b : ℤ := (X:ℤ)-3*Y
  have ht : a^2-7*b^2=2*((X:ℤ)^2-7*(Y:ℤ)^2) := by dsimp [a,b];ring
  rcases hw with ⟨hc,hm⟩ | ⟨hc,hm⟩
  · have hc' : (X:ℤ)^2-7*(Y:ℤ)^2=p ∨ (X:ℤ)^2-7*(Y:ℤ)^2= -(p:ℤ) := by
      simpa [X,Y] using hc
    have hh : P (b.natAbs^2) := by
      refine ⟨a,b,Or.inr ⟨?_,rfl⟩⟩
      rcases hc' with hz|hz
      · exact Or.inl (by rw [ht,hz])
      · exact Or.inr (by rw [ht,hz];ring)
    have hi := Nat.find_min' ex hh
    rw [hm] at hi
    have hh' : 2*(Y:ℤ)^2≤(b.natAbs:ℤ)^2 := by exact_mod_cast hi
    exact ⟨X,Y,1,Or.inl rfl,by simpa using hc',by simpa [b] using hh'⟩
  · have hc' : (X:ℤ)^2-7*(Y:ℤ)^2=2*p ∨ (X:ℤ)^2-7*(Y:ℤ)^2= -2*(p:ℤ) := by
      simpa [X,Y] using hc
    have h02 : ((X:ZMod 2)^2-7*(Y:ZMod 2)^2)=0 := by
      rcases hc' with hz|hz <;> have hh := congrArg (fun v:ℤ => (v:ZMod 2)) hz <;>
        push_cast at hh <;> simpa only [show (2:ZMod 2)=0 by decide,neg_zero,zero_mul] using hh
    have hz : ∀ u v : ZMod 2, u^2-7*v^2=0 → 3*u-7*v=0 ∧ u-3*v=0 := by decide
    obtain ⟨ha,hb⟩ := hz X Y h02
    have hda : (2:ℤ)∣a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [a] using ha)
    have hdb : (2:ℤ)∣b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [b] using hb)
    obtain ⟨A,hA⟩ := hda
    obtain ⟨B,hB⟩ := hdb
    rw [hA,hB] at ht
    have hh : P (2*B.natAbs^2) := by
      refine ⟨A,B,Or.inl ⟨?_,rfl⟩⟩
      rcases hc' with h|h
      · exact Or.inl (by nlinarith only [h,ht])
      · exact Or.inr (by nlinarith only [h,ht])
    have hi := Nat.find_min' ex hh
    rw [hm] at hi
    have hi' : (Y:ℤ)^2≤2*(B.natAbs:ℤ)^2 := by exact_mod_cast hi
    have hz' : 2*(Y:ℤ)^2≤b^2 := by simp only [Int.natCast_natAbs,sq_abs] at hi';rw [hB];nlinarith
    exact ⟨X,Y,2,Or.inr rfl,by simpa using hc',hz'⟩

private theorem seven_geom_norm {p : ℕ} (hp : p.Prime) (hp40 : 40 < p) (h : IsSquare (7:ZMod p)) :
    Attained (7*p) := by
  obtain ⟨X,Y,T,hT,hN,hm⟩ := reduced_seven hp hp40 h
  obtain ⟨d,hd,hdt⟩ : ∃ d : ℕ, 0 < d ∧ d*T=8 := by
    rcases hT with rfl|rfl
    · exact ⟨8,by decide,by decide⟩
    · exact ⟨4,by decide,by decide⟩
  have htp : 0 < T*p := Nat.mul_pos (by omega) hp.pos
  have htpz : (0:ℤ) < T*p := by exact_mod_cast htp
  have hxz : (0:ℤ)≤X := Nat.cast_nonneg _
  have hyz : (0:ℤ)≤Y := Nat.cast_nonneg _
  rcases hN with hN|hN
  · have hxy : 2*(Y:ℤ)≤X := by
      by_contra! hh
      have hs := pow_lt_pow_left₀ hh hxz (by decide : 2≠0)
      nlinarith [sq_nonneg (Y:ℤ)]
    have hfour : 4*(Y:ℤ)≤X := by
      by_contra! hh
      have hf := mul_nonneg (show (0:ℤ)≤X-2*Y by linarith) (show (0:ℤ)≤4*Y-X by linarith)
      nlinarith [sq_nonneg (Y:ℤ)]
    have hf := pow_le_pow_left₀ (by positivity : (0:ℤ)≤4*Y) hfour 2
    have hbound : 8*Y^2≤T*p := by exact_mod_cast (show 8*(Y:ℤ)^2≤T*p by nlinarith [sq_nonneg (Y:ℤ)])
    have hbd : 7*d*Y^2 ≤ 7*p := by
      have hh := Nat.mul_le_mul_left d hbound
      have h8 : d*(T*p)=8*p := by rw [←Nat.mul_assoc,hdt]
      rw [h8] at hh
      nlinarith only [hh]
    have he : X^2=T*p+7*Y^2 := by exact_mod_cast (show (X:ℤ)^2=T*p+7*(Y:ℤ)^2 by linarith)
    have hY : 0 < Y := by
      by_contra! hh
      simp [show Y=0 by omega] at he
      exact axis_impossible (z:=X) (t:=T) hp (by decide : 0<1) (by omega) (by omega) (by omega)
        (by simpa using he)
    have hs : 8*p+7*d*Y^2=d*X^2 := by rw [he,←hdt];ring
    apply attained_unordered (k:=p) (m:=7*d*Y^2) (A:=7*d*p*X*Y) hp.pos (by positivity)
      (by omega) hbd
    calc
      _ = 49*d*p^2*Y^2*(8*p+7*d*Y^2) := by ring
      _ = _ := by rw [hs];ring
  · have hxy : (X:ℤ)≤3*Y := by
      by_contra! hh
      have hs := pow_lt_pow_left₀ hh (by positivity : (0:ℤ)≤3*Y) (by decide : 2≠0)
      nlinarith [sq_nonneg (Y:ℤ)]
    have hthree : 3*(X:ℤ)≤5*Y := by
      by_contra! hh
      have hlt : 3*(3*(Y:ℤ)-X)<4*Y := by linarith
      have hs := pow_lt_pow_left₀ hlt (by nlinarith : (0:ℤ)≤3*(3*Y-X)) (by decide : 2≠0)
      nlinarith [sq_nonneg (Y:ℤ)]
    have hf := pow_le_pow_left₀ (by positivity : (0:ℤ)≤3*X) hthree 2
    have hbound : 8*X^2≤7*(T*p) := by
      exact_mod_cast (show 8*(X:ℤ)^2≤7*(T*p) by nlinarith [sq_nonneg (Y:ℤ)])
    have hbd : d*X^2≤7*p := by
      have hh := Nat.mul_le_mul_left d hbound
      have hh' : d*(7*(T*p))=56*p := by rw [show d*(7*(T*p))=7*(d*T)*p by ring,hdt]
      rw [hh'] at hh
      nlinarith only [hh]
    have he : 7*Y^2=T*p+X^2 := by exact_mod_cast (show 7*(Y:ℤ)^2=T*p+(X:ℤ)^2 by linarith)
    have hX : 0 < X := by
      by_contra! hh
      simp [show X=0 by omega] at he
      exact axis_impossible (z:=Y) (t:=T) hp (by decide : 0<7) (by omega) (by omega) (by omega) he
    have hsum : 8*p+d*X^2=7*d*Y^2 := by
      calc
        _ = d*(T*p+X^2) := by rw [←hdt];ring
        _ = _ := by rw [←he];ring
    apply attained_unordered (k:=p) (m:=d*X^2) (A:=7*d*p*X*Y) hp.pos (by positivity)
      (by omega) hbd
    calc
      _ = 7*d*p^2*X^2*(8*p+d*X^2) := by ring
      _ = _ := by rw [hsum];ring

private theorem seven_geom_def {p : ℕ} (hp : p.Prime) (hp40 : 40 < p) (h : IsSquare (-7:ZMod p)) :
    Attained (7*p) := by
  obtain ⟨x,y,he⟩ := seven_pos_norm hp hp40 h
  let X := x.natAbs
  let Y := y.natAbs
  have hnat : X^2+7*Y^2=p := by
    exact_mod_cast (show (X:ℤ)^2+7*(Y:ℤ)^2=p by simpa [X,Y] using he)
  have hX : 0 < X := by
    by_contra! hn
    simp [show X=0 by omega] at hnat
    exact axis_impossible (z:=Y) (t:=1) hp (by decide : 0<7) (by decide) (by omega) (by omega)
      (by simpa using hnat)
  have hY : 0 < Y := by
    by_contra! hn
    simp [show Y=0 by omega] at hnat
    exact hp.not_isSquare ⟨X,by simpa [sq] using hnat.symm⟩
  apply attained_unordered (k:=2*X^2) (m:=14*Y^2) (A:=42*p*X*Y) (by positivity)
    (by positivity) (by omega) (by omega)
  rw [←hnat];ring

private theorem seven_positive_seventy {p : ℕ} (hp : p.Prime) (hp40 : 40 < p)
    {x y : ℤ} (he : 5*x^2+14*y^2=p) : Attained (7*p) := by
  let X := x.natAbs
  let Y := y.natAbs
  have hnat : 5*X^2+14*Y^2=p := by
    exact_mod_cast (show 5*(X:ℤ)^2+14*(Y:ℤ)^2=p by simpa [X,Y] using he)
  have hX : 0 < X := by
    by_contra! hn
    simp [show X=0 by omega] at hnat
    exact axis_impossible (z:=Y) hp (by decide : 0<14) (by decide : 0<1) (by omega)
      (by omega) (by simpa using hnat)
  have hY : 0 < Y := by
    by_contra! hn
    simp [show Y=0 by omega] at hnat
    exact axis_impossible (p:=p) (d:=5) (t:=1) (z:=X) hp (by decide) (by decide) (by omega)
      (by omega) (by simpa using hnat)
  apply attained_unordered (k:=15*X^2) (m:=42*Y^2) (A:=210*p*X*Y) (by positivity)
    (by positivity) (by omega) (by omega)
  rw [←hnat];ring

private theorem choose35 {p : ℕ} {x y : ℤ} (he : 5*x^2+(-7)*y^2=p) :
    ∃ X Y : ℕ, 5*X^2=p+7*Y^2 ∧ (Y:ℤ)≤|6*(Y:ℤ)-5*(X:ℤ)| := by
  classical
  let P (n : ℕ) : Prop := ∃ z : ℤ, 5*z^2-7*(n:ℤ)^2=p
  have ex : ∃ n, P n := ⟨y.natAbs,x,by simpa [sub_eq_add_neg] using he⟩
  let Y := Nat.find ex
  obtain ⟨z,hz⟩ := Nat.find_spec ex
  let X := z.natAbs
  have hw : 5*(X:ℤ)^2-7*(Y:ℤ)^2=p := by simpa [X,Y] using hz
  have hnat : 5*X^2=p+7*Y^2 := by exact_mod_cast (show 5*(X:ℤ)^2=p+7*(Y:ℤ)^2 by linarith)
  let V : ℤ := 6*(Y:ℤ)-5*(X:ℤ)
  have hv : P V.natAbs := by
    refine ⟨6*(X:ℤ)-7*(Y:ℤ),?_⟩
    simp only [Int.natCast_natAbs,sq_abs]
    dsimp [V];nlinarith only [hw]
  have hmin : (Y:ℤ)≤|V| := by rw [←Int.natCast_natAbs];exact_mod_cast (Nat.find_min' ex hv)
  exact ⟨X,Y,hnat,hmin⟩

private theorem seven_positive_thirtyfive {p : ℕ} (hp : p.Prime) (hp40 : 40 < p)
    {x y : ℤ} (he : 5*x^2+(-7)*y^2=p) : Attained (7*p) := by
  obtain ⟨X,Y,hnat,hmin⟩ := choose35 he
  have hw : 5*(X:ℤ)^2-7*(Y:ℤ)^2=p := by
    have h : 5*(X:ℤ)^2=p+7*(Y:ℤ)^2 := by exact_mod_cast hnat
    linarith
  let V : ℤ := 6*(Y:ℤ)-5*(X:ℤ)
  change (Y:ℤ)≤|V| at hmin
  have hY0 : 0 < Y := by
    by_contra! hy
    simp [show Y=0 by omega] at hnat
    exact axis_impossible (z:=X) hp (by decide : 0<5) (by decide : 0<1) (by omega)
      (by omega) (by simpa using hnat)
  have h5x : (7:ℤ)*Y ≤ 5*X := by
    by_cases h : 0≤V
    · rw [abs_of_nonneg h] at hmin
      dsimp [V] at hmin
      have hxy : X≤Y := by omega
      have hsq := Nat.pow_le_pow_left hxy 2
      have hpz := hp.pos
      nlinarith only [hsq,hnat,hpz]
    · rw [abs_of_nonpos (by omega : V≤0)] at hmin
      dsimp [V] at hmin;omega
  by_cases hy : 12*Y^2≤p
  · apply attained_unordered (k:=5*p) (m:=84*Y^2) (A:=420*p*X*Y) (by have := hp.pos; positivity)
      (by positivity) (by omega) (by omega)
    calc
      _ = 35280*p^2*Y^2*(p+7*Y^2) := by ring
      _ = _ := by rw [←hnat];ring
  · have hxy : (X:ℤ) ≤ 2*Y := by
      by_contra! hn
      have hs := pow_lt_pow_left₀ hn (by positivity : (0:ℤ)≤2*Y) (by decide : 2≠0)
      have hlt : (p:ℤ) < 12*(Y:ℤ)^2 := by exact_mod_cast (show p < 12*Y^2 by omega)
      nlinarith [sq_nonneg (Y:ℤ)]
    let a : ℤ := 5*(X:ℤ)-7*Y
    let b : ℤ := (X:ℤ)-Y
    have heq : 35*b^2=2*(p:ℤ)+a^2 := by dsimp [a,b];nlinarith only [hw]
    have hab : 6*a^2≤7*(p:ℤ) := by
      have hA : 0≤5*(X:ℤ)-7*Y := by linarith
      have hB : 0≤2*(Y:ℤ)-X := by linarith
      have hC : 0≤(X:ℤ)-Y := by omega
      dsimp [a]
      nlinarith [mul_nonneg hA hB, mul_nonneg hC (show 0≤(Y:ℤ) by positivity),sq_nonneg (Y:ℤ)]
    let A := a.natAbs
    let B := b.natAbs
    have heqn : 35*B^2=2*p+A^2 := by
      exact_mod_cast (show 35*(B:ℤ)^2=2*(p:ℤ)+(A:ℤ)^2 by simpa [A,B] using heq)
    have habn : 6*A^2≤7*p := by
      exact_mod_cast (show 6*(A:ℤ)^2≤7*(p:ℤ) by simpa [A] using hab)
    have ha0 : 0 < A := by
      by_contra! hn
      simp [show A=0 by omega] at heqn
      exact axis_impossible (t:=2) (z:=B) hp (by decide : 0<35) (by decide)
        (by omega) (by omega) heqn
    apply attained_unordered (k:=5*p) (m:=6*A^2) (A:=210*p*A*B) (by have := hp.pos; positivity)
      (by positivity) (by omega) habn
    calc
      _ = 1260*p^2*A^2*(2*p+A^2) := by ring
      _ = _ := by rw [←heqn];ring


/-- The products of 7 with the two exceptional prime classes also occur. The
four forms have discriminants -28, 28, -280 and 140. -/
theorem attained_seven_prime {p : ℕ} (hp : p.Prime) (hc : p%8=5 ∨ p%8=7) :
    Attained (7*p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases hlarge : 40 < p
  · by_cases hn : IsSquare (-7:ZMod p)
    · exact seven_geom_def hp hlarge hn
    by_cases hpos : IsSquare (7:ZMod p)
    · exact seven_geom_norm hp hlarge hpos
    have hp8 : p%8=5 := by
      rcases hc with h|h
      · exact h
      exfalso
      have hm : ¬IsSquare (-1:ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff];omega
      have hs := mul_nonsquares hp (a:=-7) (b:=-1) (by simpa using hn) (by simpa using hm)
      exact hpos (by norm_num at hs ⊢;exact hs)
    have hm4 : p%4=1 := by omega
    have h8z : (p:ZMod 8)=5 := by
      have h := congrArg (fun z:ℕ => (z:ZMod 8)) hp8
      simpa using h
    have h7ns : ¬IsSquare (p:ZMod 7) := by
      intro h
      exact hpos (by simpa using (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q:=7)
        hm4 (by decide)).mpr h)
    have h7s := (show ∀ z : ZMod 7, ¬IsSquare z → z=3 ∨ z=5 ∨ z=6 by decide) p h7ns
    have h5nz : (p:ZMod 5)≠0 := by
      intro h
      rcases (Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp h) with hh|hh <;> omega
    have hf := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q:=5) hm4 (by decide)
    by_cases h5 : IsSquare (5:ZMod p)
    · have h5s : IsSquare (p:ZMod 5) := hf.mp (by simpa using h5)
      have h5r := (show ∀ z : ZMod 5, z≠0 → IsSquare z → z=1 ∨ z=4 by decide) p h5nz h5s
      have h2 : ¬IsSquare (2:ZMod p) := by rw [ZMod.exists_sq_eq_two_iff (by omega : p≠2)];omega
      have hh := mul_nonsquares hp (a:=-7) (b:=2) (by simpa using hn) (by simpa using h2)
      have hh' := hh.mul h5
      obtain ⟨x,y,he⟩ := seven_weighted hp (by omega) h8z h7s (b:=14) (Or.inl rfl)
        ⟨fun _ => h5r,by omega⟩ (by norm_num at hh' ⊢;exact hh')
      exact seven_positive_seventy hp hlarge he
    · have h5s : ¬IsSquare (p:ZMod 5) := fun h => h5 (by simpa using hf.mpr h)
      have h5r := (show ∀ z : ZMod 5, ¬IsSquare z → z=2 ∨ z=3 by decide) p h5s
      have hh := mul_nonsquares hp (a:=5) (b:=7) (by simpa using h5) (by simpa using hpos)
      obtain ⟨x,y,he⟩ := seven_weighted hp (by omega) h8z h7s (b:=-7) (Or.inr rfl)
        ⟨by omega,fun _ => h5r⟩ (by norm_num at hh ⊢;exact hh)
      exact seven_positive_thirtyfive hp hlarge he
  · have h : p=5 ∨ p=7 ∨ p=13 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 := by
      have h15 : p ≠ 15 := by rintro rfl; norm_num at hp
      have h21 : p ≠ 21 := by rintro rfl; norm_num at hp
      have h39 : p ≠ 39 := by rintro rfl; norm_num at hp
      omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨15,6,420,by decide,by decide,by decide,by decide⟩
    · exact ⟨3,2,126,by decide,by decide,by decide,by decide⟩
    · exact ⟨26,9,1638,by decide,by decide,by decide,by decide⟩
    · exact ⟨14,9,1932,by decide,by decide,by decide,by decide⟩
    · exact ⟨56,2,2436,by decide,by decide,by decide,by decide⟩
    · exact ⟨31,4,2604,by decide,by decide,by decide,by decide⟩
    · exact ⟨37,28,9324,by decide,by decide,by decide,by decide⟩

end HeronPrime

namespace OMA.R_oeis_a401194_R2
open OMA.S_oeis_a401194 HeronianTangent

/-- Widely separated odd primes with smaller prime congruent to five modulo eight. -/
def H1 : Prop :=
  ∀ p t : ℕ, 7 < p → 0 < t → p.Prime → (p+2*t).Prime → p%8=5 →
    ((p+2*t)%8=5 ∨ (p+2*t)%8=7) → p*(p+2*t) < 2*t^2 → Attained (p*(p+2*t))

/-- Widely separated odd primes with smaller prime congruent to seven modulo eight. -/
def H2 : Prop :=
  ∀ p t : ℕ, 7 < p → 0 < t → p.Prime → (p+2*t).Prime → p%8=7 →
    ((p+2*t)%8=5 ∨ (p+2*t)%8=7) → p*(p+2*t) < 2*t^2 → Attained (p*(p+2*t))

theorem ordered_pair (h1 : H1) (h2 : H2) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p≠2) (hq2 : q≠2) (hle : p≤q) : Attained (p*q) := by
  by_cases eq : p=q
  · subst q; simpa [sq] using attained_sq hp.two_le
  rcases class_cases hp hp2 with hg | hb
  · exact HeronianTangent.of_dvd (HeronianTangent.attained_good hp hp2 hg) (dvd_mul_right p q) (Nat.mul_pos hp.pos hq.pos)
  rcases class_cases hq hq2 with hg | hb'
  · exact HeronianTangent.of_dvd (HeronianTangent.attained_good hq hq2 hg) (dvd_mul_left q p) (Nat.mul_pos hp.pos hq.pos)
  let t := (q-p)/2
  have he : p+2*t=q := by
    have hpo := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
    have hqo := (Nat.Prime.mod_two_eq_one_iff_ne_two hq).mpr hq2
    dsimp [t]; omega
  have ht : 0 < t := by omega
  by_cases hh : 2*t^2 ≤ p*q
  · rw [← he] at hh ⊢
    exact close_factors ht hh
  · rw [←he] at hq hb' hh ⊢
    by_cases hfive : p = 5
    · subst p
      exact HeronPrime.attained_five_prime hq hb'
    by_cases hseven : p = 7
    · subst p
      exact HeronPrime.attained_seven_prime hq hb'
    have hbig : 7 < p := by omega
    rcases hb with hp5 | hp7
    · exact h1 p t hbig ht hp hq hp5 hb' (by omega)
    · exact h2 p t hbig ht hp hq hp7 hb' (by omega)

private theorem odd_composite (h1 : H1) (h2 : H2) {n : ℕ} (hn : 2≤n) (ho : ¬2∣n) (hnp : ¬n.Prime) :
    Attained n := by
  obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hnp
  have ha1 : a≠1 := by rintro rfl; simp at hab; omega
  have hb1 : b≠1 := by rintro rfl; simp at hab; omega
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd ha1
  obtain ⟨q,hq,hqb⟩ := Nat.exists_prime_and_dvd hb1
  have hd : p*q∣n := hab ▸ Nat.mul_dvd_mul hpa hqb
  have hp2 : p≠2 := by rintro rfl; exact ho ((dvd_mul_right 2 q).trans hd)
  have hq2 : q≠2 := by rintro rfl; exact ho ((dvd_mul_left 2 p).trans hd)
  apply HeronianTangent.of_dvd _ hd (by omega)
  rcases le_total p q with h | h
  · exact ordered_pair h1 h2 hp hq hp2 hq2 h
  · simpa [Nat.mul_comm] using ordered_pair h1 h2 hq hp hq2 hp2 h

private theorem twice_prime {p : ℕ} (hp : p.Prime) :
    (¬Attained (2*p)) ↔ p%24=13 ∧ ¬InQuadraticRange p := by
  by_cases he : p=2
  · subst p
    have h4 : Attained (2*2) := by simpa [sq] using attained_sq (d:=2) (by decide)
    simp [h4]
  by_cases hr : InQuadraticRange p
  · simp [hr, attained_of_range hr]
  rcases class_cases hp he with good | bad
  · have ht : Attained (2*p) := by
      simpa [Nat.mul_comm] using scale (HeronianTangent.attained_good hp he good) (t:=2) (by decide)
    have hmod : p%24≠13 := by omega
    simp [ht,hmod]
  · simpa [hr] using HeronPrime.twice_prime_residual hp bad hr

private theorem comp_iff (h1 : H1) (h2 : H2) {n : ℕ} (hn : 2<n) (hnp : ¬n.Prime) :
    (¬Attained n) ↔ ∃ p : ℕ, p.Prime ∧ p%24=13 ∧ n=2*p ∧ ¬InQuadraticRange p := by
  by_cases ho : 2∣n
  · obtain ⟨b,rfl⟩ := ho
    by_cases hbp : b.Prime
    · constructor
      · intro h
        obtain ⟨hmod,hr⟩ := (twice_prime hbp).mp h
        exact ⟨b,hbp,hmod,rfl,hr⟩
      · rintro ⟨p,hp,hmod,he,hr⟩
        have h : b=p := by omega
        exact (twice_prime hbp).mpr (h ▸ And.intro hmod hr)
    · have hb2 : 2≤b := by omega
      have hpos : Attained (2*b) := by
        by_cases hbe : 2∣b
        · have hd : 2*2 ∣ 2*b := Nat.mul_dvd_mul_left 2 hbe
          exact HeronianTangent.of_dvd (by simpa [sq] using attained_sq (d:=2) (by decide)) hd (by omega)
        · simpa [Nat.mul_comm] using scale (odd_composite h1 h2 hb2 hbe hbp) (t:=2) (by decide)
      constructor
      · exact fun h => (h hpos).elim
      · rintro ⟨p,hp,_,he,_⟩
        exact (hbp ((show b=p by omega) ▸ hp)).elim
  · have ha := odd_composite h1 h2 (by omega) ho hnp
    constructor
    · exact fun h => (h ha).elim
    · rintro ⟨p,_,_,he,_⟩
      exact (ho ⟨p,he⟩).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401194.main := by
  intro h1 h2 n
  by_cases hn : n≤2
  · simp [hn,small_missing hn]
  by_cases hp : n.Prime
  · have hp2 : n≠2 := by omega
    have hdouble : ¬∃ p : ℕ, p.Prime ∧ p%24=13 ∧ n=2*p ∧ ¬InQuadraticRange p := by
      rintro ⟨p,hp',_,he,_⟩
      have hd : 2 ∣ n := ⟨p,he⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    simp only [hn, false_or, hp, true_and, hdouble, or_false]
    rcases class_cases hp hp2 with hg | hb
    · have ha := HeronianTangent.attained_good hp hp2 hg
      simp [ha]; omega
    · exact ⟨fun _ => hb, fun _ ha => by have := prime_necessary hp hp2 ha; omega⟩
  · simpa only [hn,false_or,hp,false_and] using comp_iff h1 h2 (n:=n) (by omega) hp

end OMA.R_oeis_a401194_R2
