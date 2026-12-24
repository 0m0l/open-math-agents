import OMAReductions.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction oeis-a191363.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1

In the low-quotient case of #293280, two candidate indices would
give A' = dA with 51d < A. The two strict remainder windows
  p^4 J < D < 2 p^4 J
force the integer (p-1)J' - d(p'-1)J, a multiple of T, to vanish.
But this orders the two remainders in the wrong direction.
The first child reconstructs the only possible index by this finite
test, without testing the forbidden equality. Prime powers w are
excluded; this child only concerns support below 4A².

If a prime q ≥ 4A² divides w, remove its full power: w = b q^a.
Write B = b², S = σ(B), D_b = S - A(S-B). The change of the
unrounded quotient is < 1/2, recovering the special prime p by
rounding AB/D_b. Put M = A p^5 B, L = M - (A-1) σ(p^5) S.
The balance forces L = 2 + (M-qL)(1+q+⋯+q^(2a-1)) with
0 < M-qL < L. The second child reconstructs q and 2a from b and
a bounded index by quotient and logarithm, dropping one prime base.
-/

-- Credit: @WahajAB

namespace OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

-- From @WahajAB, https://github.com/lefttosolve2/open-math-agents/pull/293280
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

-- Divisor and block lemmas adapted from @WahajAB, PRs #303130 and #303321.
private theorem odd_part {v w : ℕ} (hw : Odd w) (hv : v ∣ w) : Odd v := by
  obtain ⟨d,hd⟩ := hv
  rw [hd] at hw
  exact (Nat.odd_mul.mp hw).1

private theorem sigma_ge {v : ℕ} (hv : 0 < v) : v ≤ sigma 1 v := by
  rw [sigma_one_apply]
  exact single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl v,hv.ne'⟩)

private theorem remove_full {w q : ℕ} (hw : 1 < w) (hq : q.Prime) (hqw : q ∣ w) :
    ∃ a b : ℕ, 0 < a ∧ w=b*q^a ∧ q.Coprime b ∧ 0<b := by
  let a := w.factorization q
  let b := w / q^a
  have hw0 : w ≠ 0 := by omega
  have ha : 0 < a := hq.factorization_pos_of_dvd hw0 hqw
  have he : w = b*q^a := by
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self w q).symm
  have hc : q.Coprime b := Nat.coprime_ordCompl hq hw0
  have hn := hq.coprime_iff_not_dvd.mp hc
  refine ⟨a,b,ha,he,hc,Nat.pos_of_ne_zero ?_⟩
  intro hz
  exact hn (by rw [hz]; exact dvd_zero q)

private theorem geometric {q a : ℕ} (hq : q.Prime) (ha : 0 < a) :
    let Q := q^(2*a)
    let X := ∑ i ∈ range (2*a), q^i
    sigma 1 Q = Q+X ∧ Q+X=q*X+1 ∧ q+1 ≤ X := by
  intro Q X
  have hS : sigma 1 Q=Q+X := by
    change sigma 1 (q^(2*a))=q^(2*a)+X
    rw [sigma_one_apply_prime_pow hq,geom_sum_succ']
  refine ⟨hS,?_,?_⟩
  · rw [←hS]
    change sigma 1 (q^(2*a))=q*X+1
    rw [sigma_one_apply_prime_pow hq,geom_sum_succ]
  · have hh : (∑ i ∈ range 2,q^i) ≤ X :=
      sum_le_sum_of_subset (range_mono (by omega : 2 ≤ 2*a))
    rw [geom_sum_succ,geom_sum_succ] at hh
    simp only [range_zero,sum_empty,mul_zero,zero_add,mul_one] at hh
    exact hh

private theorem remainder_window {p D J : ℕ} (hp : 193 ≤ p) (hj : 0<J)
    (he : D=2+J*∑ i ∈ range 5,p^i) :
    p^4*J<D ∧ D<2*p^4*J := by
  have h0 : 0<p := by omega
  have h1 : 1 ≤ p^3 := Nat.pow_pos h0
  have h2 := Nat.pow_le_pow_right h0 (by decide : 1≤3)
  have h3 := Nat.pow_le_pow_right h0 (by decide : 2≤3)
  have h4 : 6*p^3 < p^4 := by
    rw [show p^4 = p*p^3 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) h1
  have hg : (∑ i ∈ range 5,p^i) = 1+p+p^2+p^3+p^4 := by
    norm_num [Finset.sum_range_succ]
  rw [hg] at he
  have hu : 3+p+p^2+p^3 < p^4 := by
    rw [pow_one] at h2
    omega
  constructor
  · linarith only [he,hj,Nat.zero_le (J*p),Nat.zero_le (J*p^2),Nat.zero_le (J*p^3)]
  · linarith only [he,hj,Nat.mul_lt_mul_of_pos_right hu hj]

private theorem relation {A T W R D p J : ℕ} (hT : T=W+R)
    (hD : D+A*R=T) (hQ : A*W=p*D+J) (hA : A<p) :
    A*(p-1)*R=(p-A)*T+J := by
  linarith only [congrArg (A*·) hT,congrArg (p*·) hD,hQ,
    congrArg (·*T) (Nat.sub_add_cancel hA.le),
    congrArg (fun x => A*x*R) (Nat.sub_add_cancel (show 1≤p by omega))]

private theorem apart {A d T R D E p r J K : ℕ}
    (hd : 4≤d) (ha : 0<A) (hlo : 4*(d*A)*R≤T) (hhi : 51*T<4*A^2*R)
    (hD : D+A*R=T) (hE : E+d*A*R=T)
    (hp : A<p) (hp' : 3*p<4*A) (hr : d*A<r) (hr' : 3*r<4*(d*A))
    (hj : p^4*J<D) (hj' : D<2*p^4*J)
    (hk : r^4*K<E) (_hk' : E<2*r^4*K)
    (h : A*(p-1)*R=(p-A)*T+J) (h' : d*A*(r-1)*R=(r-d*A)*T+K) :
    False := by
  have hda : 51*d < A := by
    have ht : 51*d*(4*A*R)<A*(4*A*R) := by linarith only [hlo,hhi]
    exact Nat.lt_of_mul_lt_mul_right ht
  have hdA : 4*A≤d*A := Nat.mul_le_mul_right A hd
  have hpr : 3*p<r := by omega
  have hp0 : 0<p := by omega
  have hr0 : 0<r := by omega
  have hj0 : 0<J := by
    by_contra! hz
    rw [show J=0 by omega,mul_zero] at hj'
    omega
  have h2 : 2*d^2 < A^2 := by
    have hpos := Nat.pow_pos (n:=2) (show 0<d by omega)
    linarith only [hpos,Nat.pow_le_pow_left (show 2*d≤A by omega) 2]
  have h3 : d*(r-1)<p^4 := by
    calc
      d*(r-1) < 2*d^2*A := by
        linarith only [Nat.mul_lt_mul_of_pos_left (show r-1<2*(d*A) by omega)
          (show 0<d by omega)]
      _ < A^3 := by linarith only [Nat.mul_lt_mul_of_pos_right h2 ha]
      _ ≤ p^3 := Nat.pow_le_pow_left hp.le _
      _ ≤ p^4 := Nat.pow_le_pow_right hp0 (by decide)
  have h4 : p-1<r^4 := by
    have hu := Nat.pow_le_pow_right hr0 (by decide : 1≤4)
    rw [pow_one] at hu
    omega
  have hJ : d*(r-1)*J<T := by
    linarith only [Nat.mul_lt_mul_of_pos_right h3 hj0,hj,hD,Nat.zero_le (A*R)]
  have hK : (p-1)*K<T := by
    linarith only [Nat.mul_le_mul_right K h4.le,hk,hE,Nat.zero_le (d*A*R)]
  have same : d*(r-1)*J + T*(d*(r-1)*(p-A)) =
      (p-1)*K + T*((p-1)*(r-d*A)) := by
    linarith only [congrArg (d*(r-1)*·) h,congrArg ((p-1)*·) h']
  have he := congrArg (·%T) same
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hJ,Nat.mod_eq_of_lt hK] at he
  have hs : p-1 < d*(r-1) := by
    have := Nat.mul_le_mul_right (r-1) hd
    omega
  have hJK : J<K := by
    by_contra! hh
    linarith only [he,Nat.mul_lt_mul_of_pos_right hs hj0,
      Nat.mul_le_mul_left (p-1) hh]
  have hpow : 2*p^4 ≤ r^4 := by
    linarith only [Nat.pow_le_pow_left (show 2*p≤r by omega) 4,Nat.zero_le (p^4)]
  have hle : E≤D := by
    have := Nat.mul_le_mul_right R (show A≤d*A by omega)
    omega
  linarith only [Nat.mul_le_mul hpow hJK.le,hj',hk,hle]

private def passes (W T R i : ℕ) : Prop :=
  let A := 2*4^i
  let D := T-A*R
  let p := A*W/D
  let J := A*W%D
  4 ≤ i ∧ 4*A*R≤T ∧ 51*T<4*A^2*R ∧ A<p ∧ 3*p<4*A ∧ p^4*J<D ∧ D<2*p^4*J

private def score (W T R i : ℕ) : ℕ :=
  let A := 2*4^i
  let D := T-A*R
  let p := A*W/D
  let J := A*W%D
  if 4 ≤ i ∧ 4*A*R≤T ∧ 51*T<4*A^2*R ∧ A<p ∧ 3*p<4*A ∧ p^4*J<D ∧ D<2*p^4*J
    then i else 0

private theorem cut_data {W T R A : ℕ} (hT : T=W+R)
    (hlo : 4*A*R≤T) (hp : A<A*W/(T-A*R)) :
    let D := T-A*R
    let p := A*W/D
    let J := A*W%D
    D+A*R=T ∧ A*W=p*D+J ∧ A*(p-1)*R=(p-A)*T+J := by
  intro D p J
  have hD : D+A*R=T := Nat.sub_add_cancel (by linarith only [hlo,Nat.zero_le (A*R)])
  have hQ : A*W=p*D+J := by
    rw [mul_comm p,add_comm]
    exact (Nat.mod_add_div (A*W) D).symm
  exact ⟨hD,hQ,relation hT hD hQ hp⟩

private theorem clash {W T R i j : ℕ} (hT : T=W+R) (hij : i<j)
    (hi : passes W T R i) (hj : passes W T R j) : False := by
  let A := 2*4^i
  let d := 4^(j-i)
  have he : 2*4^j=d*A := by
    dsimp only [A,d]
    rw [show 4^j = 4^(j-i)*4^i by rw [←pow_add,Nat.sub_add_cancel hij.le]]
    ring
  have hd : 4≤d := by
    have hu := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤j-i by omega)
    rw [pow_one] at hu
    exact hu
  have ha : 0<A := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  dsimp only [passes] at hi hj
  rw [he] at hj
  obtain ⟨_,hl,hu,hp,hp',ht,hv⟩ := hi
  obtain ⟨_,hl',_,hr,hr',ht',hv'⟩ := hj
  obtain ⟨hD,_,h⟩ := cut_data hT hl hp
  obtain ⟨hE,_,h'⟩ := cut_data hT hl' hr
  exact apart hd ha hl' hu hD hE hp hp' hr hr' ht hv ht' hv' h h'

private theorem select_index {W T R k w : ℕ} (hT : T=W+R)
    (hk : k≤Nat.log 4 w) (h : passes W T R k) :
    (∑ i ∈ range (Nat.log 4 w+1), score W T R i)=k := by
  rw [sum_eq_single_of_mem k (mem_range.mpr (show k<Nat.log 4 w+1 by omega))]
  · dsimp only [score]
    dsimp only [passes] at h
    exact if_pos h
  · intro i _ hne
    have hn : ¬passes W T R i := by
      intro hi
      rcases lt_or_gt_of_ne hne with hh|hh
      · exact clash hT hh hi h
      · exact clash hT hh h hi
    dsimp only [score]
    dsimp only [passes] at hn
    exact if_neg hn

private theorem cap {w k : ℕ} (hw : 1<w)
    (hall : ∀ q : ℕ, q.Prime → q ∣ w → 4*(2*4^k)≤q) : k≤Nat.log 4 w := by
  have h := hall w.minFac (Nat.minFac_prime hw.ne') (Nat.minFac_dvd _)
  have hle := Nat.le_of_dvd (show 0<w by omega) (Nat.minFac_dvd w)
  exact Nat.le_log_of_pow_le (by decide : 1<4) (by omega : 4^k≤w)

private theorem no_one {Q X T R A q p D J : ℕ} (hT : T=Q+R)
    (ht : T=Q+X) (hg : Q+X=q*X+1) (hx : q+1≤X)
    (hA : 0<A) (hq : 4*A≤q) (hpa : A<p) (hp : 193≤p) (hp' : 3*p<4*A)
    (hD : D+A*R=T) (hj : p^4*J<D)
    (h : A*(p-1)*R=(p-A)*T+J) : False := by
  have hX : 0<X := by omega
  have hR : R=X := by omega
  rw [hR,ht,hg] at h
  have h1 : q*(p-A)<A*(p-1) := by
    have ht' : q*(p-A)*X<A*(p-1)*X := by
      linarith only [h,Nat.zero_le J,show 0<p-A by omega]
    exact Nat.lt_of_mul_lt_mul_right ht'
  have h2 : X≤J+(p-A) := by
    linarith only [h,Nat.mul_le_mul_right X
      (show q*(p-A)+1≤A*(p-1) from h1)]
  have h3 : X<2*J := by omega
  have h4 : q < p^2 := by
    have hu := Nat.mul_le_mul_left q (show 1≤p-A by omega)
    linarith only [hu,h1,Nat.mul_le_mul hpa.le (Nat.sub_le p 1)]
  have h5 : 2*q < p^4 := by
    have hp2 : 2 ≤ p^2 := by
      have hh := Nat.pow_le_pow_left hp 2
      norm_num at hh
      omega
    linarith only [h4,Nat.mul_le_mul_right (p^2) hp2]
  have he : D≤Q := by
    have hu := Nat.mul_le_mul_right R hA
    omega
  linarith only [hj,hg,he,Nat.mul_le_mul_left (p^4) h3.le,
    Nat.mul_lt_mul_of_pos_right h5 hX,show 1≤X from hX]

-- The displacement of the rational quotient on deleting q^a is < 1/2.
-- Both inequalities below are strict, so even the two possible ties are excluded.
private theorem rounded {A B S Q X q p T R D J : ℕ}
    (hA : 0<A) (hS0 : 0<S) (hBS : B≤S) (_hQ0 : 0<Q)
    (hlarge : 4*A^2≤q) (hp : 193≤p) (hg : Q+X=q*X+1)
    (hT : T=B*Q+R) (hS : T=S*(Q+X)) (hlo : 4*A*R≤T) (hD : D+A*R=T)
    (hQ : A*(B*Q)=p*D+J) (hj : p^4*J<D) :
    let d := S-A*(S-B)
    0<d ∧ (2*A*B+d)/(2*d)=p := by
  intro d
  have hb : (S-B)*(Q+X) ≤ R := by
    linarith only [hT,hS,congrArg (·*(Q+X)) (Nat.sub_add_cancel hBS),Nat.zero_le (B*X)]
  have h4 : 4*A*(S-B)≤S := by
    have hh : 4*A*(S-B)*(Q+X)≤S*(Q+X) := by
      linarith only [hS,hlo,Nat.mul_le_mul_left (4*A) hb]
    exact Nat.le_of_mul_le_mul_right hh (by omega : 0<Q+X)
  have hd : d+A*(S-B)=S :=
    Nat.sub_add_cancel (by linarith only [h4,Nat.zero_le (A*(S-B))])
  have hd4 : 3*S≤4*d := by linarith only [hd,h4]
  have hd0 : 0<d := by omega
  have hD4 : 3*T≤4*D := by linarith only [hD,hlo]
  have hrel : d*Q=D+(A-1)*S*X := by
    linarith only [congrArg (·*Q) hd,hD,congrArg (A*·) hT,hS,congrArg (A*·) hS,
      congrArg (fun u => A*u*Q) (Nat.sub_add_cancel hBS),
      congrArg (·*(S*X)) (Nat.sub_add_cancel hA)]
  have hb' : 4*A*B*(A-1)≤q*S := by
    linarith only [Nat.mul_le_mul hlarge hBS,Nat.mul_le_mul_left (4*A*B) (Nat.sub_le A 1)]
  have hsmall : 2*A*B*(A-1)*S*X<d*D := by
    linarith only [Nat.mul_le_mul hd4 hD4,Nat.mul_le_mul_right (8*S*X) hb',
      congrArg (·*(9*S)) hS,congrArg (·*(9*S^2)) hg,
      Nat.pow_pos hS0 (n:=2),Nat.zero_le (q*S^2*X)]
  have hmul : A*B*D + A*B*(A-1)*S*X = (p*D+J)*d := by
    linarith only [congrArg (A*B*·) hrel,congrArg (·*d) hQ]
  have hp4 : 2≤p^4 := by
    have hu := Nat.pow_le_pow_left hp 4
    norm_num at hu
    omega
  have h2J : 2*J<D := lt_of_le_of_lt (Nat.mul_le_mul_right J hp4) hj
  have hleft : p*(2*d)<2*A*B+d := by
    have he : p*(2*d)*D<(2*A*B+d)*D := by
      linarith only [hmul,hsmall,Nat.zero_le (J*d)]
    exact Nat.lt_of_mul_lt_mul_right he
  have hright : 2*A*B+d<(p+1)*(2*d) := by
    have he : (2*A*B+d)*D<(p+1)*(2*d)*D := by
      linarith only [hmul,Nat.mul_lt_mul_of_pos_right h2J hd0,
        Nat.zero_le (A*B*(A-1)*S*X)]
    exact Nat.lt_of_mul_lt_mul_right he
  exact ⟨hd0,Nat.div_eq_of_lt_le (by linarith only [hleft]) (by linarith only [hright])⟩

private theorem raised {A W T R D p J : ℕ} (hA : 0<A) (hT : T=W+R)
    (hD : D+A*R=T) (hQ : A*W=p*D+J) (he : D=2+J*∑ i ∈ range 5,p^i) :
    A*p^5*W=(A-1)*(∑ i ∈ range 6,p^i)*T+2 := by
  let G := ∑ i ∈ range 5,p^i
  let H := ∑ i ∈ range 6,p^i
  have hg : H=p*G+1 := by
    change (∑ i ∈ range 6,p^i)=p*G+1
    rw [geom_sum_succ]
  have hh : H=p^5+G := by
    change (∑ i ∈ range 6,p^i)=p^5+G
    rw [geom_sum_succ']
  have h : D+(A-1)*T=A*W := by
    linarith only [hD,congrArg (A*·) hT,congrArg (·*T) (Nat.sub_add_cancel hA)]
  have h' : D*H=2+A*W*G := by
    linarith only [congrArg (·*G) hQ,congrArg (D*·) hg,show D=2+J*G from he]
  change A*p^5*W=(A-1)*H*T+2
  linarith only [congrArg (·*H) h,h',congrArg (A*W*·) hh]

-- The division argument is adapted from @WahajAB, PR #303321.
private theorem recover {M F Q X q : ℕ} (hq : 3≤q) (hn : ¬q ∣ M)
    (hg : Q+X=q*X+1) (hx : q+1≤X) (he : M*Q=F*(Q+X)+2) :
    let L := M-F
    let K := M%L
    F<M ∧ 0<K ∧ M/L=q ∧ 1+(q-1)*((L-2)/K)=Q := by
  intro L K
  have ht : F<M := by
    by_contra! hh
    linarith only [Nat.mul_le_mul hh (show Q≤Q+X by omega),he]
  have hL : L+F=M := Nat.sub_add_cancel ht.le
  have hX : L+q*L*X=M*X+2 := by
    linarith only [congrArg (·*(Q+X)) hL,congrArg (L*·) hg,he]
  have hle : q*L≤M := by
    by_contra! hh
    linarith only [Nat.mul_le_mul_right X (show M+1≤q*L from hh),
      hX,hx,hq,Nat.zero_le L]
  let c := M-q*L
  have hc : M=q*L+c := (Nat.add_sub_of_le hle).symm
  have hc0 : 0<c := by
    by_contra! hz
    exact hn ⟨L,by omega⟩
  have he' : L=2+c*X := by linarith only [congrArg (·*X) hc,hX]
  have hsmall : c<L := by
    have hh := Nat.mul_le_mul_left c (show 1≤X by omega)
    omega
  have hdiv : M/L=q := Nat.div_eq_of_lt_le (by linarith only [hc,hc0])
    (by linarith only [hc,hsmall])
  have hmod : K=c := by
    have hu := Nat.mod_add_div M L
    rw [hdiv] at hu
    change M%L=c
    linarith only [hu,hc]
  rw [hmod]
  have hpart : (L-2)/c=X := Nat.div_eq_of_eq_mul_right hc0 (by omega : L-2=c*X)
  refine ⟨ht,hc0,hdiv,?_⟩
  rw [hpart,Nat.sub_mul,one_mul]
  have hh := Nat.mul_le_mul_right X (show 1≤q by omega)
  omega

-- Keep the substitutions in the proof below independent of nested let-binders.
private def small (w k : ℕ) : Prop :=
    let T := sigma 1 (w^2)
    let R := T-w^2
    let A := 2*4^k
    let D := T-A*R
    let p := A*w^2/D
    let J := A*w^2%D
    4 ≤ k → 4*A*R ≤ T → 51*T < 4*A^2*R →
    (∀ q, q.Prime → q ∣ w → 4*A ≤ q ∧ q < 4*A^2) →
    A < p → 3*p < 4*A → p.Prime → p.Coprime w → 193 ≤ p → p%24=1 →
    (∀ d, d ∣ (p^3+1)/2 → d%4=1) → J%4=1 → p^4*J < D → D < 2*p^4*J →
    D ≠ 2 + J * ∑ i ∈ range 5, p^i

private def target_at (w k p : ℕ) : Prop :=
    1 < w → Odd w →
    let A := 2*4^k
    let T := sigma 1 (w^2)
    let R := T-w^2
    let D := T-A*R
    let J := A*w^2%D
    p = A*w^2/D → 4*A*R ≤ T → 51*T < 4*A^2*R →
    (∀ r, r.Prime → r ∣ w → 4*A ≤ r) →
    A < p → 3*p < 4*A → p.Prime → p.Coprime w → 193 ≤ p → p%24=1 →
    (∀ d, d ∣ (p^3+1)/2 → d%4=1) → J%4=1 →
    D ≠ 2 + J * ∑ i ∈ range 5, p^i

private def large (b k p q K E : ℕ) : Prop :=
    let A := 2*4^k
    let B := b^2
    let S := sigma 1 B
    let d := S-A*(S-B)
    let M := A*p^5*B
    let F := (A-1)*(∑ i ∈ range 6,p^i)*S
    let w := b*q^(E/2)
    0 < d → F < M → q.Prime → 4*A^2 ≤ q → ¬q ∣ b → 0 < K → 0 < E → Even E →
    target_at w k p

def H1 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w → (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ w=q^e) →
    let T := sigma 1 (w^2)
    let R := T-w^2
    let f := fun i : ℕ =>
      let A := 2*4^i
      let D := T-A*R
      let p := A*w^2/D
      let J := A*w^2%D
      if 4 ≤ i ∧ 4*A*R≤T ∧ 51*T<4*A^2*R ∧ A<p ∧ 3*p<4*A ∧ p^4*J<D ∧ D<2*p^4*J
        then i else 0
    let k := ∑ i ∈ range (Nat.log 4 w+1), f i
    let A := 2*4^k
    let D := T-A*R
    let p := A*w^2/D
    let J := A*w^2%D
    4 ≤ k → 4*A*R ≤ T → 51*T < 4*A^2*R →
    (∀ q, q.Prime → q ∣ w → 4*A ≤ q ∧ q < 4*A^2) →
    A < p → 3*p < 4*A → p.Prime → p.Coprime w → 193 ≤ p → p%24=1 →
    (∀ d, d ∣ (p^3+1)/2 → d%4=1) → J%4=1 → p^4*J < D → D < 2*p^4*J →
    D ≠ 2 + J * ∑ i ∈ range 5, p^i

def H2 : Prop :=
  ∀ b k : ℕ, 1 < b → Odd b → 4 ≤ k → k ≤ Nat.log 4 b →
    let A := 2*4^k
    let B := b^2
    let S := sigma 1 B
    let d := S-A*(S-B)
    let p := (2*A*B+d)/(2*d)
    let M := A*p^5*B
    let F := (A-1)*(∑ i ∈ range 6,p^i)*S
    let L := M-F
    let q := M/L
    let K := M%L
    let E := Nat.log q (1+(q-1)*((L-2)/K))
    let w := b*q^(E/2)
    0 < d → F < M → q.Prime → 4*A^2 ≤ q → ¬q ∣ b → 0 < K → 0 < E → Even E →
    1 < w → Odd w →
    let T := sigma 1 (w^2)
    let R := T-w^2
    let D := T-A*R
    let J := A*w^2%D
    p = A*w^2/D → 4*A*R ≤ T → 51*T < 4*A^2*R →
    (∀ r, r.Prime → r ∣ w → 4*A ≤ r) →
    A < p → 3*p < 4*A → p.Prime → p.Coprime w → 193 ≤ p → p%24=1 →
    (∀ d, d ∣ (p^3+1)/2 → d%4=1) → J%4=1 →
    D ≠ 2 + J * ∑ i ∈ range 5, p^i

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ w k hw ho hk T R A D p J hlo hhi hall hp hp' hpP hc h193 h24 hdiv hJ4 he
  have hA : 0<A := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hT : T=w^2+R := (Nat.add_sub_of_le (gain hw).le).symm
  obtain ⟨hD,hQ,hr⟩ := cut_data hT hlo hp
  have hJ0 : 0<J := by
    have hm := Nat.mod_le J 4
    omega
  obtain ⟨hloJ,hhiJ⟩ := remainder_window h193 hJ0 he
  have hpow : ¬ ∃ q e : ℕ, q.Prime ∧ 0<e ∧ w=q^e := by
    rintro ⟨q,a,hq,ha,hfac⟩
    have hqw : q ∣ w := by rw [hfac]; exact dvd_pow_self _ ha.ne'
    let X := ∑ i ∈ range (2*a), q^i
    obtain ⟨hs,hg,hx⟩ := geometric hq ha
    have hpow2 : w^2=q^(2*a) := by rw [hfac,←pow_mul,mul_comm a]
    have ht : T=w^2+X := by
      change sigma 1 (w^2)=w^2+X
      rw [hpow2]
      exact hs
    have hg' : w^2+X=q*X+1 := by rw [hpow2]; exact hg
    exact no_one hT ht hg' hx hA (hall q hq hqw) hp h193 hp' hD hloJ hr
  by_cases hbig : ∃ q : ℕ, q.Prime ∧ q ∣ w ∧ 4*A^2≤q
  · obtain ⟨q,hq,hqw,hlarge⟩ := hbig
    have hmin := hall q hq hqw
    obtain ⟨a,b,ha,hfac,hcop,hb0⟩ := remove_full hw hq hqw
    have hb : 1<b := by
      by_contra! hn
      apply hpow
      exact ⟨q,a,hq,ha,by rw [show b=1 by omega,one_mul] at hfac; exact hfac⟩
    have hbw : b ∣ w := ⟨q^a,hfac⟩
    have hbodd := odd_part ho hbw
    have hcap : k≤Nat.log 4 b :=
      cap hb (fun r hr' hrd => hall r hr' (hrd.trans hbw))
    let B := b^2
    let S := sigma 1 B
    let Q := q^(2*a)
    let X := ∑ i ∈ range (2*a), q^i
    let d := S-A*(S-B)
    have hB : 0<B := pow_pos hb0 2
    have hBS : B≤S := sigma_ge hB
    have hwQ : w^2=B*Q := by
      change w^2=b^2*q^(2*a)
      rw [hfac,mul_pow,←pow_mul,mul_comm a]
    obtain ⟨hs,hg,hx⟩ := geometric hq ha
    have hs' : sigma 1 Q=Q+X := hs
    have hS : T=S*(Q+X) := by
      change sigma 1 (w^2)=sigma 1 B*(Q+X)
      rw [hwQ,isMultiplicative_sigma.map_mul_of_coprime
        (hcop.symm.pow 2 (2*a)).gcd_eq_one,hs']
    have hTin : T=B*Q+R := by rw [←hwQ]; exact hT
    have hQin : A*(B*Q)=p*D+J := by rw [←hwQ]; exact hQ
    obtain ⟨hd,hpp⟩ := rounded hA (lt_of_lt_of_le hB hBS) hBS
      (show 0<Q from pow_pos hq.pos _) hlarge h193 hg hTin hS hlo hD hQin hloJ
    let M := A*p^5*B
    let F := (A-1)*(∑ i ∈ range 6,p^i)*S
    let L := M-F
    let K := M%L
    have hqp : q.Coprime p := hq.coprime_iff_not_dvd.mpr (by
      intro hd'
      have := Nat.le_of_dvd hpP.pos hd'
      omega)
    have hnd : ¬q ∣ M := by
      intro hd'
      have h1 : q ∣ A*p^5 := (hcop.pow_right 2).dvd_of_dvd_mul_right hd'
      have h2 : q ∣ A := (hqp.pow_right 5).dvd_of_dvd_mul_right h1
      have := Nat.le_of_dvd hA h2
      omega
    have hEq : M*Q=F*(Q+X)+2 := by
      have hz : A*p^5*(B*Q)=(A-1)*(∑ i ∈ range 6,p^i)*(S*(Q+X))+2 := by
        rw [←hwQ,←hS]
        exact raised hA hT hD hQ he
      change A*p^5*B*Q=(A-1)*(∑ i ∈ range 6,p^i)*S*(Q+X)+2
      linarith only [hz]
    obtain ⟨hFM,hK,hq0,hge⟩ :=
      recover (show 3≤q by omega) hnd hg hx hEq
    have hlog : Nat.log q (1+(q-1)*((L-2)/K))=2*a := by
      have hge' : 1+(q-1)*((L-2)/K)=q^(2*a) := hge
      rw [hge',Nat.log_pow hq.one_lt]
    -- Name the computed quantities before rewriting the argument to H2.
    let u := (2*A*B+d)/(2*d)
    let m := A*u^5*B
    let l := m-(A-1)*(∑ i ∈ range 6,u^i)*S
    let v := m/l
    let c := m%l
    let e := Nat.log v (1+(v-1)*((l-2)/c))
    have hu : u=p := hpp
    have hm : m=M := congrArg (fun t : ℕ => A*t^5*B) hu
    have hl : l=L :=
      (congrArg (fun t : ℕ => t-(A-1)*(∑ i ∈ range 6,u^i)*S) hm).trans
        (congrArg (fun t : ℕ => M-(A-1)*(∑ i ∈ range 6,t^i)*S) hu)
    have hv : v=q := ((congrArg (·/l) hm).trans (congrArg (M/·) hl)).trans hq0
    have hck : c=K := (congrArg (·%l) hm).trans (congrArg (M%·) hl)
    have he' : e=2*a := by
      change Nat.log v (1+(v-1)*((l-2)/c))=2*a
      rw [hv,hl,hck]
      exact hlog
    have hh : large b k u v c e := h₂ b k hb hbodd hk hcap
    rw [hu,hv,hck,he'] at hh
    have heven : Even (2*a) := ⟨a,by ring⟩
    have ht : target_at (b*q^(2*a/2)) k p :=
      hh hd hFM hq hlarge (hq.coprime_iff_not_dvd.mp hcop) hK (by omega) heven
    rw [show 2*a/2=a by omega,←hfac] at ht
    exact ht hw ho rfl hlo hhi hall hp hp' hpP hc h193 h24 hdiv hJ4 he
  · have hprime : ∀ q : ℕ, q.Prime → q ∣ w → 4*A≤q ∧ q<4*A^2 := by
      intro q hq hqw
      exact ⟨hall q hq hqw,lt_of_not_ge (fun h => hbig ⟨q,hq,hqw,h⟩)⟩
    have hpass : passes (w^2) T R k := ⟨hk,hlo,hhi,hp,hp',hloJ,hhiJ⟩
    have hsel : (∑ i ∈ range (Nat.log 4 w+1), score (w^2) T R i)=k :=
      select_index hT (cap hw hall) hpass
    have ht : small w (∑ i ∈ range (Nat.log 4 w+1), score (w^2) T R i) :=
      h₁ w hw ho hpow
    rw [hsel] at ht
    exact ht hk hlo hhi hprime hp hp' hpP hc h193 h24 hdiv hJ4 hloJ hhiJ he

end OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
