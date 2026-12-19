import OMAReductions.R_mo_370280_R1

-- Reduction mo-370280.R1.H2.R1 of step mo-370280.R1.H2
-- Credit: @nixhound

open Polynomial OMA.S_mo_370280
open scoped QuadraticAlgebra

namespace OMA.R_mo_370280_R1_H2_R1

private theorem chebCoordinateDvd {c : ℤ} (n : ℕ) (x y : ℤ√c) :
    (n : ℤ√c) ∣ x-y ↔ x.re ≡ y.re [ZMOD n] ∧ x.im ≡ y.im [ZMOD n] := by
  constructor
  · rintro ⟨z,hz⟩
    have hr := congrArg Zsqrtd.re hz
    have hi := congrArg Zsqrtd.im hz
    simp at hr hi
    constructor
    · exact (Int.modEq_iff_dvd.mpr ⟨z.re, by simpa using hr⟩).symm
    · exact (Int.modEq_iff_dvd.mpr ⟨z.im, by simpa using hi⟩).symm
  · rintro ⟨hr,hi⟩
    obtain ⟨r,hr'⟩ := Int.modEq_iff_dvd.mp hr.symm
    obtain ⟨i,hi'⟩ := Int.modEq_iff_dvd.mp hi.symm
    refine ⟨⟨r,i⟩, ?_⟩
    ext
    · simpa using hr'
    · simpa using hi'

/-- The characteristic-p identity used in the parent reduction, over any commutative ring of characteristic p. -/
private theorem chebPrimePoly (p : ℕ) [Fact p.Prime] (odd : Odd p)
    (R : Type*) [CommRing R] [CharP R p] : Chebyshev.T R p = X^p := by
  let _ : Invertible (2 : R) := invertibleOfCoprime (R := R) (Nat.coprime_two_left.mpr odd)
  have f2r : (2:R)^p = 2 := by
    simpa only [one_add_one_eq_two, one_pow] using add_pow_char (1:R) 1 p
  have f2 : (2:R[X])^p = 2 := by
    change (C (2 : R)) ^ p = C 2
    rw [← C_pow, f2r]
  rw [chebyshev_T_eq_dickson_one_one, dickson_one_one_charP, pow_comp, X_comp, mul_pow, f2,
    show (2 : R[X]) = C (2 : R) from rfl, ← mul_assoc, ← C_mul, invOf_mul_self, C_1, one_mul]

-- The characteristic-p Chebyshev and Frobenius argument follows the parent reduction.
private theorem chebBaseFrobenius (p : ℕ) (c : ℤ) (hp : p.Prime) (odd : Odd p) :
    (p : ℤ√c) ∣ chebyshevValue c p - ⟨1, jacobiSym c p⟩ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let R := QuadraticAlgebra (ZMod p) (c : ZMod p) 0
  let s : R := ⟨0, 1⟩
  let _ : CharP R p := ⟨fun n => by
    change (⟨(n : ZMod p), 0⟩ : R) = ⟨0, 0⟩ ↔ p ∣ n
    simpa only [QuadraticAlgebra.ext_iff, and_true] using (CharP.cast_eq_zero_iff (ZMod p) p n)⟩
  have hs : s^2 = (c : R) := by
    ext <;> simp [R,s, pow_two, QuadraticAlgebra.mk_mul_mk]
  let f : ℤ√c →+* R := Zsqrtd.lift ⟨s, by rwa [← pow_two]⟩
  have hf (z : ℤ√c) : f z = ⟨(z.re : ZMod p), (z.im : ZMod p)⟩ := by
    ext <;> simp [R,f,s]
  have hsp : s^p = (legendreSym p c : R)*s := by
    obtain ⟨k, hk⟩ := odd
    have hp' : p = 2*(p/2)+1 := by omega
    calc s^p = (s^2)^(p/2)*s := by rw [← pow_mul, ← pow_succ, ← hp']
         _ = _ := by
           rw [hs]
           congr 1
           simpa [R] using
             (congrArg (algebraMap (ZMod p) R) (legendreSym.eq_pow p c)).symm
  have heval : chebyshevValue c p =
      (Chebyshev.T (ℤ√c) p).eval (⟨1,1⟩ : ℤ√c) := by
    rw [chebyshevValue, aeval_def, ← eval_map, Chebyshev.map_T]
  have harg : f (⟨1,1⟩ : ℤ√c) = 1+s := by rw [hf]; ext <;> simp [R,s]
  have heq : f (chebyshevValue c p) = f ⟨1, jacobiSym c p⟩ := by
    rw [heval, ← eval_map_apply, Chebyshev.map_T, chebPrimePoly p odd R, eval_pow, eval_X,
      harg, add_pow_char _ _ p, one_pow, hsp, hf, ← jacobiSym.legendreSym.to_jacobiSym]
    ext <;> simp [R,s]
  rw [hf, hf, QuadraticAlgebra.ext_iff] at heq
  exact (chebCoordinateDvd p _ _).mpr (by simpa only [ZMod.intCast_eq_intCast_iff] using heq)

private theorem chebBaseSign (p : ℕ) (c : ℤ) (hp : p.Prime) (odd : Odd p)
    (hc : c.gcd p = 1) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e = jacobiSym c p ∧
      (p : ℤ√c) ∣ chebyshevValue c p - ⟨1,e⟩ :=
  ⟨jacobiSym c p, jacobiSym.eq_one_or_neg_one hc, rfl, chebBaseFrobenius p c hp odd⟩

private theorem polynomial_contraction {R : Type*} [CommRing R] (f : R[X])
    (p x y : R) (s : ℕ) (hs : 0 < s) (hder : p ∣ f.derivative.eval y)
    (hxy : p^s ∣ x-y) : p^(s+1) ∣ f.eval x - f.eval y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨u, hu⟩ := hxy
  obtain ⟨v, hv⟩ := hder
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add y (x-y)
  rw [show y+(x-y) = x by ring, hv, hu] at hc
  refine ⟨c*p^j*u^2+v*u, ?_⟩
  rw [← hc]
  simp only [pow_succ]
  ring

private theorem chebyshev_contraction {R : Type*} [CommRing R] (n p s : ℕ)
    (hp : p ∣ n) (hs : 0 < s) (x y : R) (hxy : (p:R)^s ∣ x-y) :
    (p:R)^(s+1) ∣ (Chebyshev.T R n).eval x - (Chebyshev.T R n).eval y := by
  apply polynomial_contraction _ _ _ _ _ hs _ hxy
  obtain ⟨t, ht⟩ := hp
  rw [Chebyshev.T_derivative_eq_U, eval_mul]
  simp only [Int.cast_natCast, eval_natCast]
  rw [ht, Nat.cast_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private theorem cheb_star {R : Type*} [CommRing R] [StarRing R] (i : ℕ) (x : R) :
    star ((Chebyshev.T R i).eval x) = (Chebyshev.T R i).eval (star x) := by
  have h := eval_map_apply (p := Chebyshev.T R i) (starRingEnd R) x
  rwa [Chebyshev.map_T, starRingEnd_apply, starRingEnd_apply, eq_comm] at h

private theorem cheb_commute {R : Type*} [CommRing R] (i j : ℕ) (x : R) :
    (Chebyshev.T R i).eval ((Chebyshev.T R j).eval x) =
      (Chebyshev.T R j).eval ((Chebyshev.T R i).eval x) := by
  rw [← eval_comp, ← eval_comp, ← Chebyshev.T_mul, ← Chebyshev.T_mul, mul_comm]

private theorem star_dvd_difference {R : Type*} [CommRing R] [StarRing R]
    (b : ℕ) {x y : R} (h : (b:R) ∣ x-y) : (b:R) ∣ star x - star y := by
  obtain ⟨k,hk⟩ := h
  refine ⟨star k, ?_⟩
  simpa [mul_comm] using congrArg star hk

/-- A Chebyshev value congruent to either the argument or its conjugate at a prime
retains that sign to the full prime-power precision of a passing modulus. -/
private theorem lift_chebyshev_sign {R : Type*} [CommRing R] [StarRing R]
    (n p : ℕ) (hp : p ∣ n) (x w : R) (hw : w = x ∨ w = star x)
    (hpass : (n:R) ∣ (Chebyshev.T R n).eval x - star x)
    (hbase : (p:R) ∣ (Chebyshev.T R p).eval x - w) :
    ∀ s : ℕ, p^s ∣ n → (p:R)^s ∣ (Chebyshev.T R p).eval x - w := by
  let z := (Chebyshev.T R p).eval x
  have wz : (n:R) ∣ (Chebyshev.T R n).eval z - star z := by
    change (n:R) ∣ (Chebyshev.T R n).eval ((Chebyshev.T R p).eval x) - star ((Chebyshev.T R p).eval x)
    rw [cheb_commute, cheb_star]
    exact hpass.trans (sub_dvd_eval_sub _ _ _)
  have ww : (n:R) ∣ (Chebyshev.T R n).eval w - star w := by
    rcases hw with rfl | rfl
    · exact hpass
    · rw [← cheb_star]
      exact star_dvd_difference n hpass
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    intro hsize
    by_cases hs : s = 0
    · subst s; simpa using hbase
    have hlast : p^s ∣ n := (pow_dvd_pow p (by omega : s ≤ s+1)).trans hsize
    have hcontract := chebyshev_contraction n p s hp (Nat.pos_of_ne_zero hs) z w (ih hlast)
    have hdiv : ((p^(s+1):ℕ):R) ∣ (n:R) := by
      obtain ⟨k,hk⟩ := hsize
      exact ⟨k, by rw [hk, Nat.cast_mul]⟩
    have hnz := hdiv.trans wz
    have hnw := hdiv.trans ww
    have hstar : ((p^(s+1):ℕ):R) ∣ star z - star w := by
      rw [show star z - star w = ((Chebyshev.T R n).eval z - (Chebyshev.T R n).eval w) -
          ((Chebyshev.T R n).eval z - star z) + ((Chebyshev.T R n).eval w - star w) by ring]
      exact dvd_add (dvd_sub (by simpa using hcontract) hnz) hnw
    simpa [z] using star_dvd_difference (p^(s+1)) hstar

private theorem chebValue_as_eval (c : ℤ) (i : ℕ) :
    chebyshevValue c i = (Chebyshev.T (ℤ√c) i).eval (⟨1,1⟩ : ℤ√c) := by
  rw [chebyshevValue, aeval_def, ← eval_map, Chebyshev.map_T]

private theorem cheb_strip_one {c e : ℤ} (d p m : ℕ) (t : ℤ)
    (he : e = 1 ∨ e = -1)
    (hbase : (d : ℤ√c) ∣ chebyshevValue c p - ⟨1,e⟩)
    (hpass : (d : ℤ√c) ∣ chebyshevValue c (p*m) - ⟨1,t⟩) :
    (d : ℤ√c) ∣ chebyshevValue c m - ⟨1,e*t⟩ := by
  let f := Chebyshev.T (ℤ√c) m
  have hc : chebyshevValue c (p*m) = f.eval (chebyshevValue c p) := by
    rw [chebValue_as_eval, Nat.mul_comm p m, Nat.cast_mul, Chebyshev.T_mul,
      eval_comp, chebValue_as_eval]
  have hsub := hbase.trans (sub_dvd_eval_sub _ _ f)
  rw [hc] at hpass
  have htarget : (d : ℤ√c) ∣ f.eval ⟨1,e⟩ - ⟨1,t⟩ := by
    rw [show f.eval ⟨1,e⟩ - (⟨1,t⟩ : ℤ√c) =
      (f.eval (chebyshevValue c p) - ⟨1,t⟩) -
      (f.eval (chebyshevValue c p) - f.eval ⟨1,e⟩) by ring]
    exact dvd_sub hpass hsub
  rcases he with rfl | rfl
  · simpa only [one_mul, chebValue_as_eval] using htarget
  · have hs : f.eval (⟨1,-1⟩ : ℤ√c) = star (chebyshevValue c m) := by
      rw [chebValue_as_eval, cheb_star]
      rfl
    rw [hs] at htarget
    simpa only [star_star, Zsqrtd.star_mk, neg_one_mul] using star_dvd_difference d htarget

private theorem cheb_strip_power {c e : ℤ} (d p k m : ℕ)
    (he : e = 1 ∨ e = -1)
    (hbase : (d : ℤ√c) ∣ chebyshevValue c p - ⟨1,e⟩)
    (hpass : (d : ℤ√c) ∣ chebyshevValue c (p^k*m) - ⟨1,-1⟩) :
    (d : ℤ√c) ∣ chebyshevValue c m - ⟨1,-(e^k)⟩ := by
  have strip (j : ℕ) (t : ℤ)
      (h : (d : ℤ√c) ∣ chebyshevValue c (p^j*m) - ⟨1,t⟩) :
      (d : ℤ√c) ∣ chebyshevValue c m - ⟨1,e^j*t⟩ := by
    induction j generalizing t with
    | zero => simpa only [pow_zero, one_mul] using h
    | succ j ih =>
      rw [pow_succ', mul_assoc] at h
      simpa only [pow_succ, mul_assoc] using
        ih (e*t) (cheb_strip_one d p (p^j*m) t he hbase h)
  simpa using strip k (-1) hpass

private theorem cheb_extend_one {c e : ℤ} (d p m : ℕ) (t : ℤ)
    (he : e = 1 ∨ e = -1)
    (hbase : (d : ℤ√c) ∣ chebyshevValue c p - ⟨1,e⟩)
    (hlocal : (d : ℤ√c) ∣ chebyshevValue c m - ⟨1,t⟩) :
    (d : ℤ√c) ∣ chebyshevValue c (p*m) - ⟨1,e*t⟩ := by
  let f := Chebyshev.T (ℤ√c) m
  have hc : chebyshevValue c (p*m) = f.eval (chebyshevValue c p) := by
    rw [chebValue_as_eval, Nat.mul_comm p m, Nat.cast_mul, Chebyshev.T_mul,
      eval_comp, chebValue_as_eval]
  have hsub := hbase.trans (sub_dvd_eval_sub _ _ f)
  have ht : (d : ℤ√c) ∣ f.eval ⟨1,e⟩ - ⟨1,e*t⟩ := by
    rcases he with rfl | rfl
    · simpa only [one_mul, chebValue_as_eval] using hlocal
    · have hstar : f.eval (⟨1,-1⟩ : ℤ√c) = star (chebyshevValue c m) := by
        rw [chebValue_as_eval, cheb_star]
        rfl
      rw [hstar]
      simpa only [Zsqrtd.star_mk, neg_one_mul] using star_dvd_difference d hlocal
  rw [hc, show f.eval (chebyshevValue c p) - (⟨1,e*t⟩ : ℤ√c) =
    (f.eval (chebyshevValue c p) - f.eval ⟨1,e⟩) + (f.eval ⟨1,e⟩ - ⟨1,e*t⟩) by ring]
  exact dvd_add hsub ht

private theorem cheb_extend_power {c e : ℤ} (d p k m : ℕ)
    (he : e = 1 ∨ e = -1)
    (hbase : (d : ℤ√c) ∣ chebyshevValue c p - ⟨1,e⟩)
    (hlocal : (d : ℤ√c) ∣ chebyshevValue c m - ⟨1,-(e^k)⟩) :
    (d : ℤ√c) ∣ chebyshevValue c (p^k*m) - ⟨1,-1⟩ := by
  have extend (j : ℕ) (t : ℤ) (h : (d : ℤ√c) ∣ chebyshevValue c m - ⟨1,t⟩) :
      (d : ℤ√c) ∣ chebyshevValue c (p^j*m) - ⟨1,e^j*t⟩ := by
    induction j with
    | zero => simpa only [pow_zero, one_mul] using h
    | succ j ih =>
      simpa only [pow_succ', mul_assoc] using
        cheb_extend_one d p (p^j*m) (e^j*t) he hbase ih
  have he2 : e*e = 1 := by rcases he with rfl | rfl <;> norm_num
  simpa only [mul_neg, ← mul_pow, he2, one_pow] using extend k _ hlocal

private theorem cheb_modEq_of_prime_powers {n : ℕ} (hn : n ≠ 0) {a b : ℤ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → a ≡ b [ZMOD (p^n.factorization p : ℕ)]) :
    a ≡ b [ZMOD n] := by
  rw [Int.modEq_iff_dvd, ← Int.natAbs_dvd_natAbs]
  simp only [Int.natAbs_natCast]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  cases k with
  | zero => simp
  | succ k =>
    have hd : p ∣ n := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk
    have hg := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (h p hp hd))
    exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hn).mp hpk)).trans (by simpa using hg)

private theorem cheb_reconstruct {c : ℤ} {n : ℕ} (hn : n ≠ 0)
    (localTests : ∀ p : ℕ, p.Prime → p ∣ n →
      let k := n.factorization p
      let d := p^k
      ∃ e : ℤ, (e=1 ∨ e= -1) ∧
        (d : ℤ√c) ∣ chebyshevValue c p - ⟨1,e⟩ ∧
        (d : ℤ√c) ∣ chebyshevValue c (n/d) - ⟨1,-(e^k)⟩) :
    (n : ℤ√c) ∣ chebyshevValue c n - ⟨1,-1⟩ := by
  have localPass (p : ℕ) (hp : p.Prime) (hd : p ∣ n) :
      ((p^n.factorization p : ℕ) : ℤ√c) ∣ chebyshevValue c n - ⟨1,-1⟩ := by
    obtain ⟨e, he, hbase, hco⟩ := localTests p hp hd
    have hpn := Nat.ordProj_dvd n p
    have heq : p^n.factorization p * (n/(p^n.factorization p)) = n :=
      Nat.mul_div_cancel' hpn
    have hl := cheb_extend_power (c:=c) (p^n.factorization p) p (n.factorization p)
      (n/(p^n.factorization p)) he hbase hco
    simpa only [heq] using hl
  apply (chebCoordinateDvd n _ _).mpr
  have hcoord (p : ℕ) (hp : p.Prime) (hd : p ∣ n) :=
    (chebCoordinateDvd (p^n.factorization p) _ _).mp (localPass p hp hd)
  exact ⟨cheb_modEq_of_prime_powers hn (fun p hp hd => (hcoord p hp hd).1),
    cheb_modEq_of_prime_powers hn (fun p hp hd => (hcoord p hp hd).2)⟩

private theorem leastNonResidue_odd_power (p k : ℕ) (hk : Odd k) :
    leastNonResidue (p^k) = leastNonResidue p := by
  have he (c : ℤ) : jacobiSym c (p^k) = jacobiSym c p := by
    rw [jacobiSym.pow_right]
    rcases jacobiSym.trichotomy c p with h | h | h
    · obtain ⟨j, rfl⟩ := hk
      simp [h]
    · simp [h]
    · simp [h, hk.neg_one_pow]
  unfold leastNonResidue
  simp only [he]

private theorem repeated_factor_cases {n : ℕ} (hn : Odd n) (hs : ¬Squarefree n)
    (hns : ¬ IsSquare n) :
    (∃ p k : ℕ, p.Prime ∧ Odd p ∧ Odd k ∧ 3 ≤ k ∧ n = p^k ∧
      leastNonResidue n = leastNonResidue p) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p^2 ∣ n ∧ q ∣ n) := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p, hp, hpp⟩ := hs
  have hpn : p ∣ n := (dvd_mul_right p p).trans hpp
  have hsquare : p^2 ∣ n := by simpa [sq] using hpp
  have hn0 : n ≠ 0 := by obtain ⟨j, hj⟩ := hn; omega
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.ne_one
  by_cases hm1 : m = 1
  · have hn_eq : n = p^k := by simpa [hm1] using he
    have hk : Odd k := by
      apply Nat.not_even_iff_odd.mp
      intro hk
      exact hns (hn_eq ▸ hk.isSquare_pow p)
    have hkb : 2 ≤ k := by
      rw [hn_eq] at hsquare
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_dvd (pow_pos hp.pos _) hsquare)
    have hk3 : 3 ≤ k := by obtain ⟨j, hj⟩ := hk; omega
    exact Or.inl ⟨p,k,hp,hn.of_dvd_nat hpn,hk,hk3,hn_eq,hn_eq ▸ leastNonResidue_odd_power p k hk⟩
  · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
    have hdiff : p ≠ q := by rintro rfl; exact hm hqm
    exact Or.inr ⟨p,q,hp,hq,hdiff,hsquare,he ▸ hqm.trans (dvd_mul_left _ _)⟩

private theorem csRec (c : ℤ) (n : ℕ) :
  chebyshevValue c (n+2) = 2*(⟨1,1⟩ : ℤ√c)*chebyshevValue c (n+1)-chebyshevValue c n := by
  simp [chebyshevValue,Nat.cast_add,Chebyshev.T_add_two,map_ofNat]

private theorem csVal3 (c : ℤ) :
    chebyshevValue c 3 = ⟨1+12*c,9+4*c⟩ := by
  rw [show (3:ℕ)=1+2 by decide,csRec,show (1+1:ℕ)=0+2 by decide,csRec]
  apply Zsqrtd.ext <;> simp [chebyshevValue] <;> ring

private theorem csVal5 (c : ℤ) :
    chebyshevValue c 5 = ⟨1+100*c+80*c^2,25+140*c+16*c^2⟩ := by
  rw [show (5:ℕ)=3+2 by decide,csRec,show (3+1:ℕ)=2+2 by decide,csRec,
    show (2+1:ℕ)=3 by decide,csVal3,show (2:ℕ)=0+2 by decide,csRec]
  apply Zsqrtd.ext <;> simp [chebyshevValue] <;> ring

private theorem csSmall (p c : ℕ) (hp : p=3 ∨ p=5) (hc : Nat.Coprime c p) :
    ¬ (chebyshevValue c p).re ≡ 1 [ZMOD (p:ℤ)^2] := by
  rintro h
  rcases hp with rfl | rfl
  · rw [csVal3] at h
    change (1+12*(c:ℤ)) % 9 = 1 % 9 at h
    have hd : 3 ∣ c := by omega
    simp [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_right hd] at hc
  · rw [csVal5] at h
    change (1+100*(c:ℤ)+80*(c:ℤ)^2) % 25 = 1 % 25 at h
    have hd : (5:ℤ) ∣ (c:ℤ)^2 := by omega
    have hn : (5:ℕ) ∣ c^2 := by exact_mod_cast hd
    have hprime : Nat.Prime 5 := by decide
    have hdiv := hprime.dvd_of_dvd_pow hn
    simp [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_right hdiv] at hc

private theorem csVal7 (c : ℤ) :
    chebyshevValue c 7 = ⟨1+392*c+1680*c^2+448*c^3,49+1176*c+1232*c^2+64*c^3⟩ := by
  rw [show (7:ℕ)=5+2 by decide,csRec,show (5+1:ℕ)=4+2 by decide,csRec,
    show (4+1:ℕ)=5 by decide,csVal5,show (4:ℕ)=2+2 by decide,csRec,
    show (2+1:ℕ)=3 by decide,csVal3,show (2:ℕ)=0+2 by decide,csRec]
  apply Zsqrtd.ext <;> simp [chebyshevValue] <;> ring

private theorem csSeven (c : ℤ) :
    ((chebyshevValue c 7).re ≡ 1 [ZMOD 49] ∧
     ((chebyshevValue c 7).im ≡ 1 [ZMOD 49] ∨ (chebyshevValue c 7).im ≡ -1 [ZMOD 49])) ↔
    c ≡ 26 [ZMOD 49] := by
  have check : ∀ t : ZMod 49,
      (1+392*t+1680*t^2+448*t^3 = 1 ∧
        ((49+1176*t+1232*t^2+64*t^3 = 1) ∨ (49+1176*t+1232*t^2+64*t^3 = -1))) ↔
       t=26 := by decide
  rw [csVal7]
  change ((1+392*c+1680*c^2+448*c^3) ≡ 1 [ZMOD (49:ℕ)] ∧
    ((49+1176*c+1232*c^2+64*c^3) ≡ 1 [ZMOD (49:ℕ)] ∨
     (49+1176*c+1232*c^2+64*c^3) ≡ -1 [ZMOD (49:ℕ)])) ↔ c ≡ 26 [ZMOD (49:ℕ)]
  simp only [← ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  exact check c


/-- Congruence at a repeated prime lifts from its residue field to its full power in the modulus. -/
private theorem signed_prime_power {n p c : ℕ} (hn : Odd n) (hp : p.Prime) (hpn : p ∣ n)
    (hc : Nat.Coprime c n)
    (pass : (n : ℤ√(c:ℤ)) ∣ chebyshevValue c n - ⟨1,-1⟩) (k : ℕ) (hk : p^k ∣ n) :
    ((p^k : ℕ) : ℤ√(c:ℤ)) ∣ chebyshevValue c p - ⟨1,jacobiSym c p⟩ := by
  have hcp : (c:ℤ).gcd p = 1 := by
    simpa [Int.gcd_eq_natAbs] using hc.coprime_dvd_right hpn
  obtain ⟨e,he,hes,hbase⟩ := chebBaseSign p c hp (hn.of_dvd_nat hpn) hcp
  rw [← hes, chebValue_as_eval]
  rw [chebValue_as_eval] at pass hbase
  let x : ℤ√(c:ℤ) := ⟨1,1⟩
  have hw : (⟨1,e⟩ : ℤ√(c:ℤ)) = x ∨ (⟨1,e⟩ : ℤ√(c:ℤ)) = star x := by
    rcases he with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h]; rfl)
  simpa only [Nat.cast_pow] using lift_chebyshev_sign n p hpn x ⟨1,e⟩ hw pass hbase k hk

/-- The test at an odd modulus is equivalent to two congruences at each primary factor.
At the full precision `p^k`, the first congruence uses index `p` and the second uses
index `n / p^k`. Their signs record the splitting of the quadratic algebra at `p`. -/
theorem primePowerCriterion {n c : ℕ} (hn : Odd n) (hc : Nat.Coprime c n) :
    (n : ℤ√(c:ℤ)) ∣ chebyshevValue c n - ⟨1,-1⟩ ↔
    ∀ p : ℕ, p.Prime → p ∣ n →
      let k := n.factorization p
      let d := p^k
      let e := jacobiSym c p
      (d : ℤ√(c:ℤ)) ∣ chebyshevValue c p - ⟨1,e⟩ ∧
      (d : ℤ√(c:ℤ)) ∣ chebyshevValue c (n/d) - ⟨1,-(e^k)⟩ := by
  have hn0 : n ≠ 0 := by obtain ⟨v,hv⟩ := hn; omega
  have signs (p : ℕ) (hpn : p ∣ n) : jacobiSym c p = 1 ∨ jacobiSym c p = -1 := by
    apply jacobiSym.eq_one_or_neg_one
    simpa [Int.gcd_eq_natAbs] using hc.coprime_dvd_right hpn
  constructor
  · intro pass p hp hpn
    let k := n.factorization p
    let d := p^k
    have hd : d ∣ n := Nat.ordProj_dvd n p
    have base := signed_prime_power hn hp hpn hc pass k hd
    have dn : (d : ℤ√(c:ℤ)) ∣ (n : ℤ√(c:ℤ)) := by
      obtain ⟨v,hv⟩ := hd
      exact ⟨v, by rw [hv, Nat.cast_mul]⟩
    have heq : p^k*(n/d) = n := Nat.mul_div_cancel' hd
    refine ⟨base,cheb_strip_power d p k (n/d) (signs p hpn) base ?_⟩
    rw [heq]
    exact dn.trans pass
  · intro hall
    apply cheb_reconstruct hn0
    intro p hp hpn
    exact ⟨jacobiSym c p,signs p hpn,hall p hp hpn⟩

private theorem selected_negative {n q : ℕ} (hq : q.Prime)
    (hne : jacobiSym (leastNonResidue n) q = -1) : jacobiSym (leastNonResidue n) n = -1 := by
  let C := {c : ℕ | c.Prime ∧ c ≠ 2 ∧ jacobiSym c n = -1}
  by_cases h : C.Nonempty
  · exact (Nat.sInf_mem h).2.2
  · have hzero : leastNonResidue n = 0 := by
      change sInf C = 0
      rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty]
    rw [hzero, Nat.cast_zero, jacobiSym.zero_left hq.one_lt] at hne
    omega

/-- On prime powers of odd exponent at least three, a passing test would force the
prime-index Chebyshev value to lift the negative sign already modulo the cube. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let c : ℤ := leastNonResidue p
    jacobiSym c p = -1 → ¬ ((p : ℤ√c)^3 ∣ chebyshevValue c p - ⟨1,-1⟩)

/-- With distinct prime factors, test each full prime-power divisor using its prime
index and its complementary index. The complementary sign reflects the number of
copies of the prime removed from the original index. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → ¬IsSquare n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p^2 ∣ n ∧ q ∣ n) →
    ¬9 ∣ n → ¬25 ∣ n →
    let c : ℤ := leastNonResidue n
    jacobiSym c n = -1 → (49 ∣ n → c ≡ 26 [ZMOD 49]) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
      let k := n.factorization p
      let d := p^k
      let e := jacobiSym c p
      ¬ ((d : ℤ√c) ∣ chebyshevValue c p - ⟨1,e⟩ ∧
         (d : ℤ√c) ∣ chebyshevValue c (n/d) - ⟨1,-(e^k)⟩)

theorem main : H1 → H2 → OMA.R_mo_370280_R1.H2 := by
  intro pure mixed n hn hsf hns _ hinert htest
  let c := leastNonResidue n
  obtain ⟨q,_,hq,_,_,hin,_,_⟩ := hinert
  have neg : jacobiSym c n = -1 := selected_negative hq hin
  have hn0 : n ≠ 0 := by obtain ⟨v,hv⟩ := hn; omega
  have hc : Nat.Coprime c n := by
    have g : (c:ℤ).gcd n = 1 := by
      by_contra h
      have := jacobiSym.eq_zero_iff.mpr ⟨hn0,h⟩
      omega
    simpa [Int.gcd_eq_natAbs] using g
  have pass : (n : ℤ√(c:ℤ)) ∣ chebyshevValue c n - ⟨1,-1⟩ :=
    (chebCoordinateDvd n _ _).mpr htest
  have exclude (p : ℕ) (hp : p.Prime) (hs : p = 3 ∨ p = 5) (d : p^2 ∣ n) : False := by
    have hpn := (dvd_pow_self p (by decide : 2 ≠ 0)).trans d
    have h := (chebCoordinateDvd (p^2) _ _).mp (signed_prime_power hn hp hpn hc pass 2 d)
    exact csSmall p c hs (hc.coprime_dvd_right hpn) (by simpa using h.1)
  have h9 : ¬9 ∣ n := exclude 3 (by decide) (Or.inl rfl)
  have h25 : ¬25 ∣ n := exclude 5 (by decide) (Or.inr rfl)
  rcases repeated_factor_cases hn hsf hns with ⟨p,k,hp,ho,hk,h3,hpow,hc_eq⟩ | several
  · have d : p^3 ∣ n := hpow ▸ pow_dvd_pow p h3
    have hpn := (dvd_pow_self p (by decide : 3 ≠ 0)).trans d
    have hsq := (pow_dvd_pow p (by decide : 2 ≤ 3)).trans d
    have p7 : 7 ≤ p := by
      by_contra h
      have hh := hp.one_lt
      have : p = 3 ∨ p = 5 := by obtain ⟨v,hv⟩ := ho; omega
      exact exclude p hp this hsq
    have ep : jacobiSym c p = -1 := by
      rw [hpow, jacobiSym.pow_right] at neg
      rcases jacobiSym.trichotomy c p with z|z|z
      · rw [z, zero_pow (by omega)] at neg; omega
      · rw [z, one_pow] at neg; omega
      · exact z
    have l := signed_prime_power hn hp hpn hc pass 3 d
    rw [ep] at l
    change c = leastNonResidue p at hc_eq
    rw [hc_eq] at l ep
    exact pure p hp p7 ep (by simpa using l)
  · have h49 (d : 49 ∣ n) : (c:ℤ) ≡ 26 [ZMOD 49] := by
      have hpn : 7 ∣ n := (by decide : 7 ∣ 49).trans d
      have s := (chebCoordinateDvd 49 _ _).mp (signed_prime_power hn (by decide : Nat.Prime 7) hpn hc pass 2 d)
      apply (csSeven c).mp
      refine ⟨s.1, ?_⟩
      have g : (c:ℤ).gcd 7 = 1 := by simpa [Int.gcd_eq_natAbs] using hc.coprime_dvd_right hpn
      rcases jacobiSym.eq_one_or_neg_one g with he|he
      · exact Or.inl (he ▸ s.2)
      · exact Or.inr (he ▸ s.2)
    obtain ⟨p,hp,hpn,hbad⟩ := mixed n hn hns several h9 h25 neg h49
    exact hbad ((primePowerCriterion hn hc).mp pass p hp hpn)

end OMA.R_mo_370280_R1_H2_R1
