import OMAReductions.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction oeis-a191363.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1

Take the high-quotient case of #293280. First exclude a single
prime base w=q^a: with G=1+q+⋯+q^(2a−1), the balance implies
G ≤ J+p−A and 2J<G, hence G<2p. But p^4<D≤qG<8p².

If q ≥ 4(p+1)² divides w, delete its entire power to get b.
Write B=b², S=σ(B), d=AB−(A−1)S. Although the high quotient
has no uniform lower bound for D/T, we have d q^(2a) ≥ D
and the unrounded quotient decreases by less than 1/2. Thus
p is recovered by rounding AB/d. Also A(S−B)<S<8A(S−B), so
the cofactor has just two candidate indices, not a free scale.
The quotient and logarithm below reconstruct q and 2a.

The first test excludes rank one and bounds all prime factors;
the second drops one distinct prime factor, trying at most two
reconstructions per smaller input. Neither assumes the balance.
-/

-- Credit: @WahajAB

namespace OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

-- Shared block, balance and recovery arguments adapted from @WahajAB,
-- https://github.com/lefttosolve2/open-math-agents/pull/303488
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

private theorem no_one {Q X T R A q p D J : ℕ} (hT : T=Q+R)
    (ht : T=Q+X) (hg : Q+X=q*X+1) (hx : q+1≤X)
    (hA : 0<A) (hpa : A<p) (hp : 193≤p) (hhi : T<4*A*R)
    (hD : D+A*R=T) (hj : p^4*J<D) (hJ : 0<J)
    (h : A*(p-1)*R=(p-A)*T+J) : False := by
  have hX : 0<X := by omega
  have hR : R=X := by omega
  rw [hR,ht,hg] at h
  have h1 : q*(p-A)<A*(p-1) := by
    have ht' : q*(p-A)*X<A*(p-1)*X := by
      linarith only [h,hJ,Nat.zero_le (p-A)]
    exact Nat.lt_of_mul_lt_mul_right ht'
  have h2 : X≤J+(p-A) := by
    linarith only [h,Nat.mul_le_mul_right X
      (show q*(p-A)+1≤A*(p-1) from h1)]
  have hq : q<4*A := by
    rw [hR,ht,hg] at hhi
    exact Nat.lt_of_mul_lt_mul_right (by omega : q*X<4*A*X)
  have hd : D≤q*X := by
    have := Nat.mul_le_mul_right R hA
    omega
  have h8 : 8*p^2≤p^4 := by
    have hh := Nat.pow_le_pow_left hp 2
    norm_num at hh
    linarith only [Nat.mul_le_mul_right (p^2) (show 8≤p^2 by omega)]
  have h2q : 2*q≤p^4 := by
    have hh := Nat.pow_le_pow_right (by omega : 0<p) (by decide : 1≤2)
    rw [pow_one] at hh
    omega
  have h3 : 2*J<X := by
    have hu : q*(2*J)<q*X := by
      linarith only [Nat.mul_le_mul_right J h2q,hj,hd]
    exact Nat.lt_of_mul_lt_mul_left hu
  have h4 : X<2*p := by omega
  linarith only [hd,Nat.mul_le_mul (show q≤4*p by omega) h4.le,
    hj,h8,Nat.mul_le_mul_left (p^4) (show 1≤J from hJ)]

private theorem index_pair {k S B : ℕ} (hBS : B<S)
    (hl : 2*4^k*(S-B)<S) (hu : S<8*(2*4^k)*(S-B)) :
    let t := Nat.log 4 (S/(2*(S-B)))
    k=t ∨ k=t-1 := by
  intro t
  let n := S/(2*(S-B))
  have hlo : 4^k ≤ n := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<2*(S-B))).mpr
    linarith only [hl]
  have hhi : n < 4^(k+2) := by
    have hd : n*(2*(S-B)) ≤ S := Nat.div_mul_le_self _ _
    have hp : n*(2*(S-B)) < 4^(k+2)*(2*(S-B)) := by
      rw [pow_add]
      linarith only [hd,hu,Nat.zero_le (4^k*(S-B))]
    exact Nat.lt_of_mul_lt_mul_right hp
  by_cases h : n<4^(k+1)
  · left
    have he : t=k := Nat.log_eq_of_pow_le_of_lt_pow hlo h
    exact he.symm
  · right
    have he : t=k+1 := Nat.log_eq_of_pow_le_of_lt_pow (le_of_not_gt h) hhi
    omega

private theorem cofactor_index {k B S Q X q T R : ℕ}
    (hBS : B<S) (hg : Q+X=q*X+1)
    (hT : T=B*Q+R) (hS : T=S*(Q+X))
    (hlo : (2*4^k)*R<T) (hhi : T<4*(2*4^k)*R)
    (hlarge : 8*(2*4^k)≤q) :
    let t := Nat.log 4 (S/(2*(S-B)))
    k=t ∨ k=t-1 := by
  let A := 2*4^k
  have hr : R=(S-B)*(Q+X)+B*X := by
    linarith only [congrArg (·*(Q+X)) (Nat.sub_add_cancel hBS.le),hS,hT]
  have hl : A*(S-B)<S := by
    have hh : A*(S-B)*(Q+X)<S*(Q+X) := by
      linarith only [show A*R<T from hlo,hS,congrArg (A*·) hr,Nat.zero_le (A*B*X)]
    exact Nat.lt_of_mul_lt_mul_right hh
  have hb : 8*A*B*X≤T := by
    linarith only [hS,congrArg (S*·) hg,
      Nat.mul_le_mul_right X (Nat.mul_le_mul (show 8*A≤q from hlarge) hBS.le),
      Nat.zero_le S]
  have hu : S<8*A*(S-B) := by
    have hh : S*(Q+X)<8*A*(S-B)*(Q+X) := by
      linarith only [show T<4*A*R from hhi,congrArg (A*·) hr,hS,hb]
    exact Nat.lt_of_mul_lt_mul_right hh
  exact index_pair hBS hl hu

-- The high quotient has no uniform margin D ≥ cT. Instead use both
-- ABQ < (p+1)D and D ≤ dQ before clearing the common displacement.
private theorem rounded {A B S Q X q p T R D J : ℕ}
    (hA : 0<A) (hQ0 : 0<Q) (hlarge : 4*(p+1)^2≤q)
    (hp : 193≤p) (hg : Q+X=q*X+1) (hT : T=B*Q+R)
    (hS : T=S*(Q+X)) (hD : D+A*R=T)
    (hQ : A*(B*Q)=p*D+J) (hj : p^4*J<D) :
    let d := A*B-(A-1)*S
    0<d ∧ (2*A*B+d)/(2*d)=p := by
  intro d
  have hD0 : 0<D := by omega
  have hbase : D+(A-1)*S*(Q+X)=A*B*Q := by
    linarith only [hD,congrArg (A*·) hT,hS,congrArg (A*·) hS,
      congrArg (·*(S*(Q+X))) (Nat.sub_add_cancel hA)]
  have hc : (A-1)*S<A*B := by
    have hh : (A-1)*S*Q<A*B*Q := by
      linarith only [hbase,hD0,Nat.zero_le ((A-1)*S*X)]
    exact Nat.lt_of_mul_lt_mul_right hh
  have hd : d+(A-1)*S=A*B := Nat.sub_add_cancel hc.le
  have hd0 : 0<d := by
    change 0<A*B-(A-1)*S
    exact Nat.sub_pos_of_lt hc
  have hrel : d*Q=D+(A-1)*S*X := by
    linarith only [congrArg (·*Q) hd,hbase]
  have hp4 : 2≤p^4 := by
    have hu := Nat.pow_le_pow_left hp 4
    norm_num at hu
    omega
  have h2J : 2*J<D := lt_of_le_of_lt (Nat.mul_le_mul_right J hp4) hj
  have hab : A*B*Q≤(p+1)*D := by
    linarith only [hQ,h2J,Nat.zero_le J]
  have hab' : A*B≤(p+1)*d := by
    have hh : A*B*Q≤(p+1)*d*Q := by
      linarith only [hab,Nat.mul_le_mul_left (p+1)
        (show D≤d*Q from by linarith only [hrel,Nat.zero_le ((A-1)*S*X)])]
    exact Nat.le_of_mul_le_mul_right hh hQ0
  have hc' : (A-1)*S*Q≤(p+1)*D := (Nat.mul_le_mul_right Q hc.le).trans hab
  have hnear : 2*(p+1)^2*X<Q := by
    have hle : 2*(p+1)^2+1≤q := by
      have hh : 0<(p+1)^2 := pow_pos (by omega) _
      omega
    linarith only [hg,Nat.mul_le_mul_right X hle]
  have hsmall : 2*A*B*(A-1)*S*X<d*D := by
    have hh : 2*A*B*(A-1)*S*X*Q<d*D*Q := by
      linarith only [Nat.mul_le_mul_right (2*X) (Nat.mul_le_mul hab' hc'),
        Nat.mul_lt_mul_of_pos_left hnear (Nat.mul_pos hd0 hD0)]
    exact Nat.lt_of_mul_lt_mul_right hh
  have hmul : A*B*D + A*B*(A-1)*S*X = (p*D+J)*d := by
    linarith only [congrArg (A*B*·) hrel,congrArg (·*d) hQ]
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

-- Rewrite the recovered values before exposing their dependent tests.
private def target_at (w k p : ℕ) : Prop :=
    1 < w → Odd w →
    let T := sigma 1 (w^2)
    let R := T-w^2
    let A := 2*4^k
    let D := T-A*R
    let J := A*w^2%D
    k=Nat.log 4 (T/(2*R)) → p=A*w^2/D →
    0 < k → A*R < T → T < 4*A*R → (∀ q, q.Prime → q ∣ w → A < q) →
    4*A ≤ 3*p → p.Prime → p.Coprime w → 193 ≤ p → p%24=1 →
    (∀ d, d ∣ (p^3+1)/2 → d%4=1) → J%4=1 →
    D ≠ 2 + J * ∑ i ∈ range 5, p^i

private def large (b k p q K E : ℕ) : Prop :=
    let B := b^2
    let S := sigma 1 B
    let A := 2*4^k
    let d := A*B-(A-1)*S
    let M := A*p^5*B
    let F := (A-1)*(∑ i ∈ range 6,p^i)*S
    let w := b*q^(E/2)
    0 < d → F < M → q.Prime → 4*(p+1)^2 ≤ q → ¬q ∣ b → 0 < K → 0 < E → Even E →
    target_at w k p

def H1 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w → (¬ ∃ q a : ℕ, q.Prime ∧ w=q^a) →
    let T := sigma 1 (w^2)
    let R := T-w^2
    let k := Nat.log 4 (T/(2*R))
    let A := 2*4^k
    let D := T-A*R
    let p := A*w^2/D
    let J := A*w^2%D
    0 < k → A*R < T → T < 4*A*R →
    (∀ q, q.Prime → q ∣ w → A < q ∧ q < 4*(p+1)^2) →
    4*A ≤ 3*p → p.Prime → p.Coprime w → 193 ≤ p → p%24=1 →
    (∀ d, d ∣ (p^3+1)/2 → d%4=1) → J%4=1 →
    D ≠ 2 + J * ∑ i ∈ range 5, p^i

def H2 : Prop :=
  ∀ b : ℕ, 1 < b → Odd b →
    let B := b^2
    let S := sigma 1 B
    let t := Nat.log 4 (S/(2*(S-B)))
    ∀ k : ℕ, (k=t ∨ k=t-1) →
    let A := 2*4^k
    let d := A*B-(A-1)*S
    let p := (2*A*B+d)/(2*d)
    let M := A*p^5*B
    let F := (A-1)*(∑ i ∈ range 6,p^i)*S
    let L := M-F
    let q := M/L
    let K := M%L
    let E := Nat.log q (1+(q-1)*((L-2)/K))
    let w := b*q^(E/2)
    0 < d → F < M → q.Prime → 4*(p+1)^2 ≤ q → ¬q ∣ b → 0 < K → 0 < E → Even E →
    1 < w → Odd w →
    let T := sigma 1 (w^2)
    let R := T-w^2
    let D := T-A*R
    let J := A*w^2%D
    k=Nat.log 4 (T/(2*R)) → p=A*w^2/D →
    0 < k → A*R < T → T < 4*A*R → (∀ r, r.Prime → r ∣ w → A < r) →
    4*A ≤ 3*p → p.Prime → p.Coprime w → 193 ≤ p → p%24=1 →
    (∀ d, d ∣ (p^3+1)/2 → d%4=1) → J%4=1 →
    D ≠ 2 + J * ∑ i ∈ range 5, p^i

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ w hw ho T R k A D p J hk hlo hhi hall hp' hpP hc h193 h24 hdiv hJ4 he
  have hA : 0<A := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hp : A<p := by omega
  have hT : T=w^2+R := (Nat.add_sub_of_le (gain hw).le).symm
  have hD : D+A*R=T := Nat.sub_add_cancel hlo.le
  have hQ : A*w^2=p*D+J := by
    rw [mul_comm p,add_comm]
    exact (Nat.mod_add_div (A*w^2) D).symm
  have hr := relation hT hD hQ hp
  have hJ0 : 0<J := by
    have hm := Nat.mod_le J 4
    omega
  have hloJ := (remainder_window h193 hJ0 he).1
  have hpow : ¬ ∃ q a : ℕ, q.Prime ∧ w=q^a := by
    rintro ⟨q,a,hq,hfac⟩
    have ha : 0<a := by
      by_contra! hh
      rw [show a=0 by omega,pow_zero] at hfac
      omega
    let X := ∑ i ∈ range (2*a), q^i
    obtain ⟨hs,hg,hx⟩ := geometric hq ha
    have hpow2 : w^2=q^(2*a) := by rw [hfac,←pow_mul,mul_comm a]
    have ht : T=w^2+X := by
      change sigma 1 (w^2)=w^2+X
      rw [hpow2]
      exact hs
    have hg' : w^2+X=q*X+1 := by rw [hpow2]; exact hg
    exact no_one hT ht hg' hx hA hp h193 hhi hD hloJ hJ0 hr
  by_cases hbig : ∃ q : ℕ, q.Prime ∧ q ∣ w ∧ 4*(p+1)^2≤q
  · obtain ⟨q,hq,hqw,hlarge⟩ := hbig
    have hqp' : 8*p≤q := by
      linarith only [hlarge,Nat.zero_le (p^2)]
    obtain ⟨a,b,ha,hfac,hcop,hb0⟩ := remove_full hw hq hqw
    have hb : 1<b := by
      by_contra! hh
      apply hpow
      exact ⟨q,a,hq,by rw [show b=1 by omega,one_mul] at hfac; exact hfac⟩
    have hbw : b ∣ w := ⟨q^a,hfac⟩
    have hbodd := odd_part ho hbw
    let B := b^2
    let S := sigma 1 B
    let Q := q^(2*a)
    let X := ∑ i ∈ range (2*a), q^i
    let d := A*B-(A-1)*S
    have hBS : B<S := gain hb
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
    have hcap : k=Nat.log 4 (S/(2*(S-B))) ∨ k=Nat.log 4 (S/(2*(S-B)))-1 :=
      cofactor_index (k:=k) hBS hg hTin hS hlo hhi (show 8*A≤q by omega)
    obtain ⟨hd,hpp⟩ := rounded hA (show 0<Q from pow_pos hq.pos _) hlarge
      h193 hg hTin hS hD hQin hloJ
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
    have hh : large b k u v c e := h₂ b hb hbodd k hcap
    rw [hu,hv,hck,he'] at hh
    have heven : Even (2*a) := ⟨a,by ring⟩
    have ht : target_at (b*q^(2*a/2)) k p :=
      hh hd hFM hq hlarge (hq.coprime_iff_not_dvd.mp hcop) hK (by omega) heven
    rw [show 2*a/2=a by omega,←hfac] at ht
    exact ht hw ho rfl rfl hk hlo hhi hall hp' hpP hc h193 h24 hdiv hJ4 he
  · have hprime : ∀ q : ℕ, q.Prime → q ∣ w → A<q ∧ q<4*(p+1)^2 := by
      intro q hq hqw
      exact ⟨hall q hq hqw,lt_of_not_ge (fun h => hbig ⟨q,hq,hqw,h⟩)⟩
    exact h₁ w hw ho hpow hk hlo hhi hprime hp' hpP hc h193 h24 hdiv hJ4 he

end OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
