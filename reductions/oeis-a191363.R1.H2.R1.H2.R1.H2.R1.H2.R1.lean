import OMAReductions.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction oeis-a191363.R1.H2.R1.H2.R1.H2.R1.H2.R1: recovering the dyadic scale

In the e≥9 branch of @josephabickel's split, put A=2^(a+1), W=w²,
T=σ(W), R=T−W, D=T−AR. The odd-part balance used by @rickmanelius gives
AW=pD+J, D=2+J G_(e−1), 0<J<D, with G_i=1+p+⋯+p^i.
The point here is that even the unknown scale A can be recovered from w.

Write M=⌊T/R⌋, N=M², n=A(p−1), b=p−A. Then nR=bT+J, M<n<p²,
J N²<T. Seek the least positive r≤N with (rR mod T) N²<T. If none exists
then n>N, forcing T<2AR, so A is the largest power of two ≤M.
Otherwise m=⌊rR/T⌋ satisfies Am<r and rD>W, hence p<Ar, n<N².
The two small remainders force rb=mn exactly. Since r≤n, p is the largest
prime dividing r−m and A=rp/(r+m(p−1)). A further test T mod R>J p⁵
applies to every support; it subsumes the prime-power cofactor case here
without invoking the independent two-prime arguments in #251894.

Both residuals are tests in w alone. For odd a, every divisor of (e+1)/2
is ±1 mod 8 (only +1 when p≡5 mod 48). For even a, every divisor of
(p^j+1)/2 for j dividing (e+1)/2 is 1 mod 4. The descent and power
extraction steps adapt our odd-number companions #293039 and #293212.
-/

-- Credit: @WahajAB

namespace OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction Finset


private theorem right_odd {d k : ℕ} (h : (d*k)%2 = 1) : Odd k := by
  apply Nat.odd_iff.mpr
  rw [Nat.mul_mod] at h
  by_contra! e
  rw [show k%2=0 by omega,mul_zero] at h
  omega

private theorem tiny {v : ℕ} :
    v^2%8 = 0 ∨ v^2%8 = 1 ∨ v^2%8 = 4 := by
  have hs : ∀ t : Fin 8, t.val^2%8 = 0 ∨ t.val^2%8 = 1 ∨ t.val^2%8 = 4 := by
    decide +kernel
  rw [Nat.pow_mod]
  exact hs ⟨_,Nat.mod_lt v (by decide)⟩

private theorem nearest {d : ℕ} (hd : 1 < d) (u : ℕ) :
    ∃ v : ℕ, 4*v^2 ≤ d*d ∧ v^2%d = u^2%d := by
  let x := u%d
  have he : x^2%d = u^2%d := (Nat.pow_mod _ _ _).symm
  obtain ⟨v,hv,hc⟩ : ∃ v : ℕ, 2*v ≤ d ∧ v^2%d = u^2%d := by
    by_cases ht : 2*x ≤ d
    · exact ⟨x,ht,he⟩
    let v := d-x
    have hl : x < d := Nat.mod_lt _ (by omega)
    have hb : v+x=d := Nat.sub_add_cancel hl.le
    refine ⟨v,by omega,?_⟩
    have eq : v^2+d*(2*x)=x^2+d*d := by rw [←hb];ring
    calc
      _ = (v^2+d*(2*x))%d := (Nat.add_mul_mod_self_left _ _ _).symm
      _ = _ := by rw [eq,Nat.add_mul_mod_self_left,he]
  exact ⟨v,by rw [show 4*v^2=2*v*(2*v) by ring]; exact Nat.mul_le_mul hv hv,hc⟩

private theorem plus_descent {d u : ℕ} (ho : Odd d) (h : d ∣ u^2+1) :
    d%4=1 := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases hb : d=1
    · rw [hb]
    have hp := ho.pos
    have hd : 1 < d := by omega
    obtain ⟨v,hv,hc⟩ := nearest hd u
    have hdiv : d ∣ v^2+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hc,←Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd h
    obtain ⟨k,hk⟩ := hdiv
    have hkl : k < d := Nat.lt_of_mul_lt_mul_left
      (show d*k < d*d by have := Nat.mul_le_mul hd hd; omega)
    have hz : (d*k)%4=1 ∨ (d*k)%8=2 := by
      have := tiny (v:=v)
      omega
    rcases Nat.even_or_odd k with ⟨r,hr⟩|hr
    · rw [hr,mul_add] at hz hk
      have he : (d*r)%4=1 := by omega
      have ht := ih r (by omega) (right_odd (d:=d) (by omega)) (u:=v)
        (hk ▸ dvd_add (dvd_mul_left r d) (dvd_mul_left r d))
      rw [Nat.mul_mod,ht,mul_one,Nat.mod_mod] at he
      exact he
    have he : (d*k)%4=1 := by
      have := Nat.odd_iff.mp (ho.mul hr)
      omega
    have ht := ih k hkl hr (u:=v) (hk ▸ dvd_mul_left k d)
    rw [Nat.mul_mod,ht,mul_one,Nat.mod_mod] at he
    exact he



private theorem minus_two {d u : ℕ} (ho : Odd d) (h : 2*u^2 ≡ 1 [MOD d]) :
    d%8=1 ∨ d%8=7 := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases hb : d=1
    · exact Or.inl (by rw [hb])
    have hp := ho.pos
    have hd : 1 < d := by omega
    obtain ⟨v,hv,hc⟩ := nearest hd u
    have hr : (2*v^2)%d=1 := by
      change 2*u^2%d=1%d at h
      rw [← Nat.mul_mod_mod,hc,Nat.mul_mod_mod,h,Nat.mod_eq_of_lt hd]
    let k := 2*v^2/d
    have hk : 1+d*k=2*v^2 := by rw [←hr];exact Nat.mod_add_div _ _
    have hkl : k < d := Nat.lt_of_mul_lt_mul_left (show d*k < d*d by omega)
    have hko := right_odd (d:=d) (k:=k) (by omega)
    have hz : (d*k)%8=1 ∨ (d*k)%8=7 := by have := tiny (v:=v); omega
    have ht := ih k hkl hko (u:=v) (by
      change 2*v^2%k=1%k
      rw [←hk,Nat.add_mul_mod_self_right])
    rw [Nat.mul_mod] at hz
    rcases ht with ht|ht <;> rw [ht] at hz <;> omega

private theorem plus_two {d u : ℕ} (ho : Odd d) (h : d ∣ 2*u^2+1) :
    d%8=1 ∨ d%8=3 := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases hb : d=1
    · exact Or.inl (by rw [hb])
    have hp := ho.pos
    have hd : 1 < d := by omega
    obtain ⟨v,hv,hc⟩ := nearest hd u
    have hdiv : d ∣ 2*v^2+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,←Nat.mul_mod_mod,hc,Nat.mul_mod_mod,←Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd h
    obtain ⟨k,hk⟩ := hdiv
    have hkl : k < d := Nat.lt_of_mul_lt_mul_left
      (show d*k < d*d by have := Nat.mul_le_mul hd hd;omega)
    have hko := right_odd (d:=d) (k:=k) (by omega)
    have hz : (d*k)%8=1 ∨ (d*k)%8=3 := by have := tiny (v:=v);omega
    have ht := ih k hkl hko (u:=v) (hk ▸ dvd_mul_left _ _)
    rw [Nat.mul_mod] at hz
    rcases ht with ht|ht <;> rw [ht] at hz <;> omega


private theorem first_prime {p : ℕ} (hp : p.Prime) (hp24 : p%24=1)
    (hall : ∀ d, d ∣ (p^3+1)/2 → d%4=1) : 193 ≤ p := by
  have ht : (1 < p ∧ p%24=1 ∧ p<193) →
      p=25 ∨ p=49 ∨ p=73 ∨ p=97 ∨ p=121 ∨ p=145 ∨ p=169 := by omega
  by_contra! hx
  rcases ht ⟨hp.one_lt,hp24,hx⟩ with e|e|e|e|e|e|e <;> subst p
  · exact (by decide +kernel : ¬ Nat.Prime 25) hp
  · exact (by decide +kernel : ¬ Nat.Prime 49) hp
  · exact (by decide : ¬ (7:ℕ)%4=1) (hall 7 (by decide +kernel))
  · exact (by decide : ¬ (7:ℕ)%4=1) (hall 7 (by decide +kernel))
  · exact (by decide +kernel : ¬ Nat.Prime 121) hp
  · exact (by decide +kernel : ¬ Nat.Prime 145) hp
  · exact (by decide +kernel : ¬ Nat.Prime 169) hp


private theorem largest {p A r m : ℕ} (hp : p.Prime) (ha : 0 < A) (hl : A < p)
    (_hr : 0 < r) (hh : m < r) (hrn : r ≤ A*(p-1))
    (hc : r*(p-A)=m*(A*(p-1))) :
    (r-m).primeFactors.sup id = p ∧ r*p/(r+m*(p-1))=A := by
  have hnum : r*p=A*(r+m*(p-1)) := by
    linarith only [hc,congrArg (r*·) (Nat.sub_add_cancel hl.le)]
  have hre : r*A + p*(m*A)= r*p + m*A := by
    linarith only [hnum,congrArg (m*A*·) (Nat.sub_add_cancel hp.one_lt.le)]
  have hdiv : p ∣ r-m := by
    have hv : p ∣ (r-m)*A := by
      rw [Nat.sub_mul,show r*A-m*A=r*p-p*(m*A) by omega]
      exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_right _ _)
    exact (hp.dvd_mul.mp hv).resolve_right (fun h => (not_le_of_gt hl) (Nat.le_of_dvd ha h))
  have hpos : 0 < r-m := Nat.sub_pos_of_lt hh
  refine ⟨le_antisymm ?_ ?_,Nat.div_eq_of_eq_mul_left (by omega) hnum⟩
  · apply Finset.sup_le
    intro q hq
    change q ≤ p
    by_contra! hn
    obtain ⟨hpq,hdq,_⟩ := Nat.mem_primeFactors.mp hq
    have hcop := (Nat.coprime_primes hp hpq).mpr hn.ne
    have hhi := Nat.le_of_dvd hpos (hcop.mul_dvd_of_dvd_of_dvd hdiv hdq)
    have hlt : A*(p-1) < p*q :=
      Nat.mul_lt_mul_of_lt_of_lt hl (by omega)
    omega
  · exact Finset.le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨hp,hdiv,hpos.ne'⟩)

private theorem close_eq {r m n b T R X J : ℕ}
    (h : r*R=m*T+X) (h' : n*R=b*T+J) (hx : n*X<T) (hj : r*J<T) :
    r*b=m*n := by
  have hcmp : r*b*T+r*J=m*n*T+n*X := by
    linarith only [congrArg (n*·) h,congrArg (r*·) h']
  rcases lt_trichotomy (r*b) (m*n) with hh|hh|hh
  · have := Nat.mul_le_mul_right T (show r*b+1 ≤ m*n from hh)
    rw [add_mul,one_mul] at this
    omega
  · exact hh
  · have := Nat.mul_le_mul_right T (show m*n+1≤r*b from hh)
    rw [add_mul,one_mul] at this
    omega

private theorem close_size {r m p A T R X D : ℕ}
    (hA : 0 < A) (hr : 0 < r) (_hR : 0 < R)
    (h : r*R=m*T+X) (ht : A*R<T) (hd : D=T-A*R)
    (hh : p*D<A*(T-R)) (hx : A*X<R) :
    m<r ∧ p<A*r := by
  have hmin : R < T := by
    have := Nat.mul_le_mul_right R (show 1≤A from hA)
    rw [one_mul] at this;omega
  have hl : A*m<r := by
    exact Nat.lt_of_mul_lt_mul_right (show A*m*T<r*T by
      linarith only [Nat.mul_lt_mul_of_pos_left ht hr,congrArg (A*·) h,Nat.zero_le (A*X)])
  have hlt : m<r := by
    have := Nat.mul_le_mul_right m (show 1≤A from hA)
    rw [one_mul] at this;omega
  have hw : T-R < r*D := by
    have hu : D+A*R=T := by omega
    linarith only [Nat.mul_le_mul_right T (show A*m+1≤r from hl),congrArg (r*·) hu,
      congrArg (A*·) h,hx,Nat.sub_add_cancel hmin.le]
  have hhigh : p*D<(A*r)*D := by
    rw [mul_assoc]; exact hh.trans (Nat.mul_lt_mul_of_pos_left hw hA)
  exact ⟨hlt,Nat.lt_of_mul_lt_mul_right hhigh⟩


private theorem tight_rem {T R A M X : ℕ} (hA : 2≤A) (hM : A≤M)
    (hT : T<(M+1)*R) (hX : X*(M^2)^2<T) : A*X<R := by
  have h2 : M+1 ≤ M^2 := by
    have := Nat.mul_le_mul_right M (show 2≤M by omega)
    rw [pow_two];omega
  have hi : A*(M+1) ≤ (M^2)^2 := by
    rw [pow_two (M^2)]
    exact Nat.mul_le_mul (by omega) h2
  exact Nat.lt_of_mul_lt_mul_left (show (M+1)*(A*X)<(M+1)*R by
    linarith only [hX,hT,Nat.mul_le_mul_left X hi])

private theorem small_cut {n p A M r X T : ℕ} (hM : A ≤ M) (hr : r ≤ M^2)
    (hn : n=A*(p-1)) (hp : p < A*r) (hx : X*(M^2)^2<T) : n*X<T := by
  have hle : n ≤ (M^2)^2 := by
    calc
      n ≤ A*(A*r) := by rw [hn];exact Nat.mul_le_mul_left _ (by omega)
      _ = A^2*r := by ring
      _ ≤ M^2*M^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hM 2) hr
      _ = _ := (pow_two _).symm
  rw [mul_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hx

private theorem scale_of_empty {n p A M k : ℕ} (hk : 0<k) (hA : A=2^k)
    (hM : A≤M) (hn : n=A*(p-1)) (hlo : M^2<n)
    (hhi : 2*A≤M → p<2*A) : 2^Nat.log 2 M=A := by
  have h : M < 2*A := by
    by_contra! he
    have hu : n ≤ M*M := by
      rw [hn]; exact Nat.mul_le_mul hM (by have := hhi he; omega)
    rw [pow_two] at hlo;omega
  have hv : Nat.log 2 M=k := by
    apply (Nat.log_eq_iff (Or.inl hk.ne')).mpr
    rw [pow_succ,←hA,mul_comm A 2]
    exact ⟨hM,h⟩
  rw [hv,hA]


private theorem scale {A p T R J k : ℕ} (hA : 2 ≤ A) (hk : A=2^(k+1))
    (hp : p.Prime) (hl : A < p) (hR : 0 < R) (ht : A*R<T)
    (hj : 0<J) (hsmall : J*p^8<T)
    (hrec : A*(p-1)*R=(p-A)*T+J) (hlo : p*(T-A*R)<A*(T-R)) :
    let M := T/R
    let N := M^2
    let U := (range (N+1)).filter fun i => 0 < i ∧ (i*R%T)*N^2<T
    let r := if h : U.Nonempty then U.min' h else 0
    let m := r*R/T
    let v := (r-m).primeFactors.sup id
    (if r=0 then 2^Nat.log 2 M else r*v/(r+m*(v-1))) = A := by
  intro M N U r m v
  let n := A*(p-1)
  have hm : A ≤ M := (Nat.le_div_iff_mul_le hR).mpr ht.le
  have hbt : T < (M+1)*R := (Nat.div_lt_iff_lt_mul hR).mp (Nat.lt_succ_self M)
  have hmn : M<n := by
    have hh : T ≤ (p-A)*T := by
      have := Nat.mul_le_mul_right T (show 1 ≤ p-A by omega)
      rwa [one_mul] at this
    apply (Nat.div_lt_iff_lt_mul hR).mpr
    change T<A*(p-1)*R
    omega
  have hmp : M≤p^2 := by
    have : n≤p*p := Nat.mul_le_mul hl.le (Nat.sub_le _ _)
    rw [pow_two];omega
  have hjn : J*N^2<T := by
    have hn : N^2≤p^8 := by
      calc
        N^2 ≤ ((p^2)^2)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hmp 2) 2
        _ = p^8 := by ring
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hn) hsmall
  have hjt : J<T := by
    have hl' : 1 ≤ p^8 := Nat.pow_pos hp.pos
    have := Nat.mul_le_mul_left J hl'
    rw [mul_one] at this
    omega
  have hmem (h : n≤N) : n∈U := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩
    change (A*(p-1)*R%T)*N^2<T
    rw [hrec,add_comm _ J,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hjt]
    exact hjn
  by_cases hu : U.Nonempty
  · have hru : r∈U := by dsimp only [r];rw [dif_pos hu];exact U.min'_mem _
    obtain ⟨hrange,hr,hx⟩ := mem_filter.mp hru
    have hrN : r≤N := Nat.le_of_lt_succ (mem_range.mp hrange)
    have hrn : r≤n := by
      by_cases h : n≤N
      · dsimp only [r];rw [dif_pos hu];exact U.min'_le n (hmem h)
      omega
    let X := r*R%T
    have hX : r*R=m*T+X := by
      dsimp only [m,X]
      rw [mul_comm _ T,add_comm,Nat.mod_add_div]
    have hxr : A*X<R := tight_rem hA hm hbt hx
    obtain ⟨hmr,hpr⟩ := close_size (by omega : 0<A) hr hR hX ht rfl hlo hxr
    have hnx : n*X<T := small_cut hm hrN rfl hpr hx
    have hrj : r*J<T := by
      have hN : N≤N^2 := by
        have : 1≤N := by omega
        have := Nat.mul_le_mul_left N this
        rw [pow_two];omega
      rw [mul_comm]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hrN.trans hN)) hjn
    have hc := close_eq hX hrec hnx hrj
    obtain ⟨hvp,hve⟩ := largest hp (by omega : 0<A) hl hr hmr hrn hc
    change v=p at hvp
    rw [if_neg hr.ne',hvp]
    exact hve
  · have hr : r=0 := by dsimp only [r];rw [dif_neg hu]
    rw [if_pos hr]
    apply scale_of_empty (Nat.succ_pos k) hk hm (n:=n) (p:=p) rfl
    · exact lt_of_not_ge (fun h => hu ⟨n,hmem h⟩)
    · intro he
      have hb := (Nat.le_div_iff_mul_le hR).mp he
      have hr' : T-R<T := by omega
      have hT : 0<T := by omega
      exact Nat.lt_of_mul_lt_mul_right (show p*T < 2*A*T by
        have hd : T ≤ 2*(T-A*R) := by rw [mul_assoc] at hb;omega
        linarith only [Nat.mul_le_mul_left p hd,hlo,Nat.mul_le_mul_left A hr'.le])


private theorem remainder {A p T R J : ℕ} (hp : p.Prime) (hA : 0 < A)
    (hl : A < p) (hj : 0 < J) (hsmall : J*p^8<T)
    (hrec : A*(p-1)*R=(p-A)*T+J) :
    J*p^5<T%R := by
  let b := p-A
  let n := A*(p-1)
  let c := T%R
  let M := T/R
  change n*R=b*T+J at hrec
  have ht : c+R*M=T := Nat.mod_add_div _ _
  have hb : 0 < b := Nat.sub_pos_of_lt hl
  have htn : T < n*R := by
    have := Nat.mul_le_mul_right T (show 1≤b from hb)
    rw [one_mul] at this
    omega
  have hn : n≤p*p := Nat.mul_le_mul hl.le (Nat.sub_le _ _)
  have hs : J*p^6<R := Nat.lt_of_mul_lt_mul_right
    (show J*p^6*(p*p)<R*(p*p) by
      linarith only [hsmall,htn,Nat.mul_le_mul_right R hn])
  have hbM : b*M<n := Nat.lt_of_mul_lt_mul_right
    (show b*M*R<n*R by
      linarith only [hrec,congrArg (b*·) ht,hj,Nat.zero_le (b*c)])
  have hr : R≤J+b*c := by
    linarith only [hrec,congrArg (b*·) ht,Nat.mul_le_mul_right R (show b*M+1≤n from hbM)]
  by_contra! hbad
  have hc : c≤J*p^5 := hbad
  have hb1 : b+1≤p := by dsimp only [b];omega
  have hjp : J ≤ J*p^5 := by
    have := Nat.mul_le_mul_left J (show 1≤p^5 from Nat.pow_pos hp.pos)
    rwa [mul_one] at this
  linarith only [hr,Nat.mul_le_mul_left b hc,Nat.mul_le_mul_right (J*p^5) hb1,hjp,hs]


private theorem recover {p w A T R e : ℕ} (he : 9≤e) (hp : p.Prime) (hA : 0 < A)
    (hAp : A < p) (hc : Nat.Coprime p w) (hR : T=w^2+R)
    (h : sigma 1 (p^e)*((A-1)*T)+2=p^e*(A*w^2)) :
    let D := T - A*R
    let J := A*w^2 % D
    A*R < T ∧ 0 < J ∧ A*w^2/D=p ∧ J ∣ D-2 ∧
    (p-1)*((D-2)/J)+1=p^e ∧ A*w^2=2*p+J*sigma 1 (p^e) ∧
    p*D<A*w^2 ∧ J*p^8<T ∧ A*(p-1)*R=(p-A)*T+J := by
  intro D J
  let V := sigma 1 (p^e)
  let S := ∑ i ∈ range e, p^i
  have hv : V = p*S+1 := by
    rw [show V=∑ i ∈ range (e+1),p^i from sigma_one_apply_prime_pow hp,geom_sum_succ]
  have hv' : V = p^e+S := by
    rw [show V=∑ i ∈ range (e+1),p^i from sigma_one_apply_prime_pow hp,geom_sum_succ']
  have hS : 3 ≤ S := by
    have hh : (∑ i ∈ range 2,p^i) ≤ S :=
      sum_le_sum_of_subset (range_mono (show 2 ≤ e by omega))
    rw [geom_sum_succ,geom_sum_succ] at hh
    simp only [range_zero,sum_empty,mul_zero,zero_add,mul_one] at hh
    have := hp.two_le
    omega
  have hlt : (A-1)*T < A*w^2 := by
    by_contra! hn
    linarith only [Nat.mul_le_mul (show p^e ≤ sigma 1 (p^e) by change p^e ≤ V; omega) hn,h]
  have hb : A*w^2+A*R=(A-1)*T+T := by
    linarith only [congrArg (·*T) (Nat.sub_add_cancel hA),congrArg (A*·) hR]
  have ht : A*R < T := by omega
  have hd : 0 < D := Nat.sub_pos_of_lt ht
  have hsum : D+(A-1)*T=A*w^2 := by have := Nat.sub_add_cancel ht.le;omega
  have hi : D + p*D*S = 2 + A*w^2*S := by
    change V*((A-1)*T)+2=p^e*(A*w^2) at h
    linarith only [congrArg (V*·) hsum,congrArg (·*D) hv,
      congrArg (·*(A*w^2)) hv',h]
  have ha : p*D ≤ A*w^2 := by
    by_contra! hn
    have hh := Nat.mul_le_mul_right S (show A*w^2+1 ≤ p*D from hn)
    linarith only [hh,hi,hS,hd]
  let j := A*w^2-p*D
  have hj : j+p*D=A*w^2 := Nat.sub_add_cancel ha
  have hpos : 0 < j := by
    by_contra! hn
    have hh : p ∣ A*w^2 := ⟨D,by omega⟩
    have hpa := Nat.le_of_dvd hA ((hc.pow_right 2).dvd_of_dvd_mul_right hh)
    omega
  have hdj : D = 2 + j*S := by linarith only [congrArg (·*S) hj,hi]
  have hjd : j < D := by
    have := Nat.mul_le_mul_left j hS
    omega
  have hej : J=j := by
    change A*w^2%D=j
    rw [←hj,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hjd]
  rw [hej]
  refine ⟨ht,hpos,?_,⟨S,by omega⟩,?_,?_,by omega,?_,?_⟩
  · rw [←hj,mul_comm p D,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hjd,zero_add]
  · have : (D-2)/j=S := Nat.div_eq_of_eq_mul_right hpos (by omega)
    rw [this,mul_comm]
    have hh := geom_sum_mul_add (p-1) e
    rw [Nat.sub_add_cancel hp.one_lt.le] at hh
    exact hh
  · change A*w^2=2*p+j*V
    linarith only [congrArg (j*·) hv,hj,congrArg (p*·) hdj]

  · have hs8 : p^8≤S := single_le_sum (f:=fun i:ℕ => p^i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 8<e by omega))
    have := Nat.mul_le_mul_left j hs8
    omega
  · have hh : D+A*R=T := Nat.sub_add_cancel ht.le
    linarith only [hj,congrArg (p*·) hh,congrArg (A*·) hR,
      congrArg (T*·) (Nat.sub_add_cancel hAp.le),congrArg (·*(A*R)) (Nat.sub_add_cancel hp.one_lt.le)]

private theorem gain {w : ℕ} (hw : 1 < w) : w^2 < sigma 1 (w^2) := by
  have h2 : 1 < w^2 := one_lt_pow₀ hw (by decide)
  have hs : ({1,w^2} : Finset ℕ) ⊆ (w^2).divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact one_dvd _
    · exact dvd_rfl
  have ht := sum_le_sum_of_subset (f:=fun x:ℕ => x) hs
  rw [sum_insert (by simp;omega),sum_singleton] at ht
  rw [sigma_one_apply]
  omega



private theorem group_factor {p e m : ℕ} (hp : p.Prime) (hm : 2*m ∣ e+1) :
    (p^m+1)*(∑ i∈range m,p^i) ∣ sigma 1 (p^e) := by
  have hgeo (k : ℕ) : (p-1)*(∑ i∈range k,p^i)=p^k-1 := by
    have hh := geom_sum_mul_add (p-1) k
    rw [Nat.sub_add_cancel hp.one_lt.le] at hh
    rw [mul_comm]
    omega
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.sub_pos_of_lt hp.one_lt)
  rw [sigma_one_apply_prime_pow hp,hgeo]
  refine dvd_trans ?_ (Nat.pow_sub_one_dvd_pow_sub_one p hm)
  have hm' : p^m-1+1=p^m := Nat.sub_add_cancel (pow_pos hp.pos m)
  rw [mul_comm 2 m,pow_mul,←mul_assoc,mul_comm (p-1),mul_assoc,hgeo]
  have hh : (p^m)^2=(p^m-1)*(p^m+1)+1 := by
    linarith only [congrArg (·*(p^m+1)) hm']
  rw [hh,Nat.add_sub_cancel,mul_comm (p^m-1)]


private theorem geom_class {b p : ℕ} (h : p ≡ 1 [MOD b]) (m : ℕ) :
    (∑ i∈range m,p^i) ≡ m [MOD b] := by
  induction m with
  | zero => rw [range_zero,sum_empty]
  | succ m ih =>
    rw [geom_sum_succ]
    simpa only [one_mul] using (h.mul ih).add_right 1

private theorem divide_for {p e a J d w : ℕ} (hd : 2*d ∣ sigma 1 (p^e))
    (he : 2^(a+1)*w^2=2*p+J*sigma 1 (p^e)) :
    2^a*w^2 ≡ p [MOD d] := by
  apply Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ)≠0)
  rw [pow_succ',mul_assoc] at he
  rw [he]
  simpa only [add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd J)).add_left (2*p)

private theorem group_cong {p e a J w m : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (he4 : e%4=1) (hm : m ∣ (e+1)/2)
    (he : 2^(a+1)*w^2=2*p+J*sigma 1 (p^e)) :
    let g := ∑ i∈range m,p^i
    let d := (p^m+1)/2
    let V := 2^a*w^2
    Odd m ∧ Odd g ∧ Odd d ∧ d ∣ V^m+1 ∧ V^m ≡ 1 [MOD g] := by
  intro g d V
  have ho := (show Odd ((e+1)/2) from Nat.odd_iff.mpr (by omega)).of_dvd_nat hm
  have h4 : p ≡ 1 [MOD 4] := hp4
  have h4' : p^m%4=1 := by rw [Nat.pow_mod,hp4,one_pow];rfl
  have hd : 2*d=p^m+1 := by dsimp [d];omega
  have hg : g%4=m%4 := geom_class h4 m
  have hg' : Odd g := by have := Nat.odd_iff.mp ho; exact Nat.odd_iff.mpr (by omega)
  have hgd : (p^m+1)*g∣sigma 1 (p^e) :=
    group_factor hp (show 2*m∣e+1 by
      have hh : 2*((e+1)/2)=e+1 := by omega
      exact hh ▸ Nat.mul_dvd_mul_left 2 hm)
  have hplus : 2*d ∣ sigma 1 (p^e) := hd.symm ▸ (dvd_mul_right _ g).trans hgd
  have hminus : 2*g ∣ sigma 1 (p^e) := (Nat.mul_dvd_mul_right (show 2∣p^m+1 from ⟨d,hd.symm⟩) g).trans hgd
  refine ⟨ho,hg',Nat.odd_iff.mpr (by omega),?_,?_⟩
  · exact Nat.modEq_zero_iff_dvd.mp ((((divide_for hplus he).pow m).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr (hd ▸ dvd_mul_left d 2)))
  · apply ((divide_for hminus he).pow m).trans
    have hh := geom_sum_mul_add (p-1) m
    rw [Nat.sub_add_cancel hp.one_lt.le] at hh
    change p^m%g=1%g
    rw [←hh,add_comm]
    exact Nat.add_mul_mod_self_left _ _ _

private theorem odd_factors {p e a J w m : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (he4 : e%4=1) (hm : m ∣ (e+1)/2) (ha : Odd a)
    (he : 2^(a+1)*w^2=2*p+J*sigma 1 (p^e)) :
    (∀ d, d ∣ (p^m+1)/2 → d%8=1 ∨ d%8=3) ∧
    (∀ d, d ∣ (∑ i∈range m,p^i) → d%8=1 ∨ d%8=7) := by
  obtain ⟨ho,hg,hd,hp',hm'⟩ := group_cong hp hp4 he4 hm he
  obtain ⟨k,hk⟩ := ha.mul ho
  have ht : (2^a*w^2)^m = 2*(2^k*w^m)^2 := by
    rw [mul_pow,←pow_mul,hk,pow_succ,two_mul,pow_add];ring
  rw [ht] at hp' hm'
  exact ⟨fun d h => plus_two (hd.of_dvd_nat h) (h.trans hp'),
    fun d h => minus_two (hg.of_dvd_nat h) (hm'.of_dvd h)⟩

private theorem even_factors {p e a J w m : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (he4 : e%4=1) (hm : m ∣ (e+1)/2) (ha : Even a)
    (he : 2^(a+1)*w^2=2*p+J*sigma 1 (p^e)) :
    ∀ d, d ∣ (p^m+1)/2 → d%4=1 := by
  obtain ⟨_,_,hd,hp',_⟩ := group_cong hp hp4 he4 hm he
  obtain ⟨k,hk⟩ := ha
  have ht : (2^a*w^2)^m = ((2^k*w)^m)^2 := by
    rw [hk,pow_add,show 2^k*2^k*w^2=(2^k*w)^2 by ring,←pow_mul,mul_comm 2 m,pow_mul]
  rw [ht] at hp'
  exact fun d h => plus_descent (hd.of_dvd_nat h) (h.trans hp')


private theorem geom_period {p : ℕ} (hp : p%16=5) (k : ℕ) :
    (∑ i∈range (4*k+1),p^i) ≡ 4*k+1 [MOD 8] := by
  have hp8 : p%8=5 := by omega
  have h4 : p^4 ≡ 1 [MOD 8] := by
    change p^4%8=1%8
    rw [Nat.pow_mod,hp8]
  have hplus : p^3+p^2+p+1 ≡ 4 [MOD 8] := by
    have h2 : p^2%8=1 := by rw [Nat.pow_mod,hp8]
    have h3 : p^3%8=5 := by rw [Nat.pow_mod,hp8]
    change (p^3+p^2+p+1)%8=4%8
    omega
  induction k with
  | zero => simp;exact Nat.ModEq.refl _
  | succ k ih =>
    have ht : (∑ i∈range (4*(k+1)+1),p^i)=
        p^4*(∑ i∈range (4*k+1),p^i)+(p^3+p^2+p+1) := by
      rw [show 4*(k+1)+1=4*k+1+4 by omega]
      rw [geom_sum_succ,geom_sum_succ,geom_sum_succ,geom_sum_succ]
      ring
    rw [ht,show 4*(k+1)+1=4*k+1+4 by omega]
    simpa only [one_mul] using (h4.mul ih).add hplus

private theorem odd_order {p m : ℕ} (hp : p%16=5) (hm : Odd m)
    (hu : (p^m+1)/2%8=1 ∨ (p^m+1)/2%8=3)
    (hg : (∑ i∈range m,p^i)%8=1 ∨ (∑ i∈range m,p^i)%8=7) : m%8=1 := by
  have h4 : p^4 ≡ 1 [MOD 16] := by
    change p^4%16=1%16
    rw [Nat.pow_mod,hp]
  have ht := (h4.pow (m/4)).mul_left (p^(m%4))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at ht
  change p^m%16=p^(m%4)%16 at ht
  have hm4 : m%4=1 := by
    have := Nat.odd_iff.mp hm
    by_contra! hn
    rw [show m%4=3 by omega,Nat.pow_mod p 3,hp] at ht
    omega
  have hf : (∑ i∈range m,p^i)%8=m%8 := by
    rw [show m=4*(m/4)+1 by omega]
    exact geom_period hp _
  omega


private theorem odd_classes {p e a J w : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (he4 : e%4=1) (he9 : 9≤e) (ha : Odd a) (hp3 : p%3=2)
    (he : 2^(a+1)*w^2=2*p+J*sigma 1 (p^e)) :
    13≤e ∧
    ((p%48=17 ∧ ∀ m, m ∣ (e+1)/2 → m%8=1 ∨ m%8=7) ∨
      (p%48=5 ∧ 33≤e ∧ ∀ m, m ∣ (e+1)/2 → m%8=1)) := by
  let n := (e+1)/2
  have h1 := (odd_factors hp hp4 he4 (one_dvd _) ha he).1 _ dvd_rfl
  rw [pow_one] at h1
  have hn : Odd n := Nat.odd_iff.mpr (by dsimp [n];omega)
  have hne : 5 ≤ n := by dsimp [n];omega
  rcases (show p%16=1 ∨ p%16=5 by omega) with h|h
  · have hm : ∀ m, m ∣ n → m%8=1 ∨ m%8=7 := by
      intro m hd
      have hg := (odd_factors hp hp4 he4 hd ha he).2 _ dvd_rfl
      have hh : (∑ i∈range m,p^i)%8=m%8 := geom_class
        (show p≡1 [MOD 8] by change p%8=1%8;omega) m
      rw [hh] at hg
      exact hg
    have ht := hm n dvd_rfl
    exact ⟨by dsimp [n] at ht;omega,Or.inl ⟨by omega,hm⟩⟩
  · have hm : ∀ m, m ∣ n → m%8=1 := by
      intro m hd
      obtain ⟨hx,hy⟩ := odd_factors hp hp4 he4 hd ha he
      exact odd_order h (hn.of_dvd_nat hd) (hx _ dvd_rfl) (hy _ dvd_rfl)
    have ht := hm n dvd_rfl
    have hl : 17 ≤ n := by
      by_contra! hs
      have hk := hm 3 (by rw [show n=9 by omega];decide)
      contradiction
    have : 33≤e := by dsimp [n] at hl;omega
    exact ⟨by omega,Or.inr ⟨by omega,this,hm⟩⟩

private theorem odd_p_three {p e a w b : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (ha : Odd a) (hu : p^e*w^2=(2^(a+1)-1)*b+2) : p%3=2 := by
  obtain ⟨k,hk⟩ := ha
  have ha3 : 2^(a+1)%3=1 := by
    rw [show a+1=2*(k+1) by omega,pow_mul,Nat.pow_mod,show (2:ℕ)^2%3=1 by rfl,one_pow];rfl
  have hx : (2^(a+1)-1)%3=0 := by omega
  have h3 : p%3≠0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  by_contra! hc
  have hpow : p^e%3=1 := by rw [Nat.pow_mod,show p%3=1 by omega,one_pow];rfl
  have hh := congrArg (·%3) hu
  rw [Nat.mul_mod,hpow,one_mul,Nat.mod_mod,Nat.add_mod,Nat.mul_mod _ b,hx,zero_mul] at hh
  rw [Nat.pow_mod w] at hh
  rcases (show w%3=0 ∨ w%3=1 ∨ w%3=2 by omega) with h|h|h <;> rw [h] at hh <;> contradiction


private theorem even_classes {p e a J w : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (he4 : e%4=1) (ha : Even a)
    (he : 2^(a+1)*w^2=2*p+J*sigma 1 (p^e)) :
    p%24=1 ∧ 73≤p ∧ (3 ∣ (e+1)/2 → 193≤p) := by
  have hd := even_factors hp hp4 he4 (one_dvd _) ha he
  rw [pow_one] at hd
  have hp3 : p%3=1 := by
    by_contra! h
    rcases (show p%3=0 ∨ p%3=2 by omega) with heq|heq
    · have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero heq)
      omega
    · have h3 := hd 3 (by omega)
      contradiction
  have h1 := hd _ dvd_rfl
  have hp24 : p%24=1 := by omega
  refine ⟨hp24,?_,fun h => first_prime hp hp24 (even_factors hp hp4 he4 h ha he)⟩
  by_contra! h
  rcases (show p=25 ∨ p=49 by have := hp.one_lt;omega) with h|h <;> subst p
  · exact (by decide +kernel : ¬ Nat.Prime 25) hp
  · exact (by decide +kernel : ¬ Nat.Prime 49) hp


/-- Odd dyadic exponent: order restrictions on every divisor of (e+1)/2. -/
def H1 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w →
    let T := sigma 1 (w^2)
    let R := T-w^2
    let M := T/R
    let N := M^2
    let U := (range (N+1)).filter fun i => 0 < i ∧ (i*R%T)*N^2<T
    let r := if h : U.Nonempty then U.min' h else 0
    let m := r*R/T
    let v := (r-m).primeFactors.sup id
    let A := if r=0 then 2^Nat.log 2 M else r*v/(r+m*(v-1))
    let a := Nat.log 2 A - 1
    let D := T-A*R
    let p := A*w^2/D
    let J := A*w^2%D
    let V := (p-1)*((D-2)/J)+1
    let e := Nat.log p V
    A=2^(a+1) → 0 < a → Odd a → (∀ q, q.Prime → q ∣ w → A < q) →
    0 < D → 0 < J → J ∣ D-2 → J*p^5 < T%R →
    A < p → p.Prime → p.Coprime w → 13 ≤ e → e%4=1 →
    ((p%48=17 ∧ ∀ j, j ∣ (e+1)/2 → j%8=1 ∨ j%8=7) ∨
      (p%48=5 ∧ 33≤e ∧ ∀ j, j ∣ (e+1)/2 → j%8=1)) →
    (∀ j, j ∣ (e+1)/2 →
      (∀ d, d ∣ (p^j+1)/2 → d%8=1 ∨ d%8=3) ∧
      (∀ d, d ∣ (∑ i∈range j,p^i) → d%8=1 ∨ d%8=7)) →
    p^e ≠ V

/-- Even dyadic exponent: special prime and order-dependent plus-factor restrictions. -/
def H2 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w →
    let T := sigma 1 (w^2)
    let R := T-w^2
    let M := T/R
    let N := M^2
    let U := (range (N+1)).filter fun i => 0 < i ∧ (i*R%T)*N^2<T
    let r := if h : U.Nonempty then U.min' h else 0
    let m := r*R/T
    let v := (r-m).primeFactors.sup id
    let A := if r=0 then 2^Nat.log 2 M else r*v/(r+m*(v-1))
    let a := Nat.log 2 A - 1
    let D := T-A*R
    let p := A*w^2/D
    let J := A*w^2%D
    let V := (p-1)*((D-2)/J)+1
    let e := Nat.log p V
    A=2^(a+1) → 0 < a → Even a → (∀ q, q.Prime → q ∣ w → A < q) →
    0 < D → 0 < J → J ∣ D-2 → J*p^5 < T%R →
    A < p → p.Prime → p.Coprime w → 9 ≤ e → e%4=1 →
    p%24=1 → 73≤p → (3 ∣ (e+1)/2 → 193≤p) →
    (∀ j, j ∣ (e+1)/2 → ∀ d, d ∣ (p^j+1)/2 → d%4=1) →
    p^e ≠ V


theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ a u b p e w ha _ hod _ hnp hlarge hrel hp hp4 he9 he4 hc hform _ h
  rw [hform] at hod hlarge hnp hrel h
  let A := 2^(a+1)
  let T := sigma 1 (w^2)
  let R := T-w^2
  let D := T-A*R
  let J := A*w^2%D
  have hA : 0 < A := by dsimp [A]; exact Nat.pow_pos (by decide)
  have hAp : A < p := hlarge p hp
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : e≠0)) _)
  have ho : Odd w := by
    have := (Nat.odd_mul.mp hod).2
    rw [pow_two] at this
    exact (Nat.odd_mul.mp this).1
  have hw : 1 < w := by
    have h₀ := ho.pos
    by_contra! ht
    exact hnp ⟨p,e,hp,by omega,by rw [show w=1 by omega]; simp⟩
  have hq (q : ℕ) (hqp : q.Prime) (hdq : q ∣ w) : A < q :=
    hlarge q hqp (dvd_mul_of_dvd_right (hdq.trans (dvd_pow_self _ (by decide : 2≠0))) _)
  have ht : w^2 < T := gain hw
  have hR : 0 < R := Nat.sub_pos_of_lt ht
  have hr : T=w^2+R := (Nat.add_sub_of_le ht.le).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow e 2).gcd_eq_one] at h
  change sigma 1 (p^e)*T=p^e*w^2+b at h
  change p^e*w^2=(A-1)*b+2 at hrel
  have he : sigma 1 (p^e)*((A-1)*T)+2=p^e*(A*w^2) := by
    linarith only [congrArg ((A-1)*·) h,hrel,
      congrArg (·*(p^e*w^2)) (Nat.sub_add_cancel hA)]
  obtain ⟨hpos,hj,heq,hdiv,hpow,hfactor,hlt,hsize,hrec⟩ := recover he9 hp hA hAp hc hr he
  have hD : 0<D := Nat.sub_pos_of_lt hpos
  have hrem := remainder hp hA hAp hj hsize hrec
  have hA2 : 2≤A := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤a+1 by omega)
    exact this
  have hsc := scale hA2 (show A=2^(a+1) from rfl) hp hAp hR hpos hj hsize hrec (by
    rw [show T-R=w^2 by omega];exact hlt)
  have hid : Nat.log 2 A - 1=a := by
    rw [show A=2^(a+1) from rfl,Nat.log_pow (by decide : 1<2)]
    omega
  rcases Nat.even_or_odd a with hev|hodd
  · obtain ⟨hp24,h73,h193⟩ := even_classes hp hp4 he4 hev hfactor
    have hh := h₂ w hw ho
    dsimp only at hh
    dsimp only [R,T] at hsc heq hpow
    rw [hsc,hid,heq,hpow,Nat.log_pow hp.one_lt] at hh
    exact hh rfl ha hev hq hD hj hdiv hrem hAp hp hc he9 he4 hp24 h73 h193
      (fun _ hd => even_factors hp hp4 he4 hd hev hfactor) rfl
  · have hp3 := odd_p_three hp hp4 hodd hrel
    obtain ⟨he13,hodd'⟩ := odd_classes hp hp4 he4 he9 hodd hp3 hfactor
    have hh := h₁ w hw ho
    dsimp only at hh
    dsimp only [R,T] at hsc heq hpow
    rw [hsc,hid,heq,hpow,Nat.log_pow hp.one_lt] at hh
    exact hh rfl ha hodd hq hD hj hdiv hrem hAp hp hc he13 he4 hodd'
      (fun _ hd => odd_factors hp hp4 he4 hd hodd hfactor) rfl

end OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1_H2_R1
