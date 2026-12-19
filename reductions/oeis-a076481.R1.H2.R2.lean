import OMAReductions.R_oeis_a076481_R1

namespace OMA.R_oeis_a076481_R1_H2_R2

/-- Multiplying three rational upper bounds without using division.
    Each v bounds the reciprocal of the corresponding prime power. -/
private theorem upper3 {k x A B C P Q R d f g u v w i j h : ℕ}
    (he : k * (A * B * C) + 1 = x * (P * Q * R)) (hpos : 0 < P * Q * R)
    (ha : d*A ≤ u*P) (hb : f*B ≤ v*Q) (hc : g*C ≤ w*R)
    (hi : d ≤ i*P) (hj : f ≤ j*Q) (hh : g ≤ h*R) :
    x * d * f * g ≤ k * u * v * w + i*j*h := by
  apply Nat.le_of_mul_le_mul_right (c := P*Q*R)
  · calc
      x*d*f*g*(P*Q*R) = (x*(P*Q*R))*(d*f*g) := by ring
      _ = k*((d*A)*(f*B)*(g*C)) + d*f*g := by rw [← he]; ring
      _ ≤ k*((u*P)*(v*Q)*(w*R)) + (i*P)*(j*Q)*(h*R) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc))
          (Nat.mul_le_mul (Nat.mul_le_mul hi hj) hh)
      _ = _ := by ring
  · exact hpos

private theorem lower3 {k x A B C P Q R d f g l n t : ℕ}
    (he : k * (A * B * C) + 1 = x * (P * Q * R)) (hpos : 0 < P * Q * R)
    (ha : l*P ≤ d*A) (hb : n*Q ≤ f*B) (hc : t*R ≤ g*C) :
    k*l*n*t ≤ x*d*f*g := by
  apply Nat.le_of_mul_le_mul_right (c := P*Q*R)
  · calc
      k*l*n*t*(P*Q*R) = k*((l*P)*(n*Q)*(t*R)) := by ring
      _ ≤ k*((d*A)*(f*B)*(g*C)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)
      _ ≤ (k*(A*B*C)+1)*(d*f*g) := by
        have := Nat.zero_le (d*f*g)
        nlinarith only [this]
      _ = _ := by rw [he]; ring
  · exact hpos

private theorem geom_data (q e : ℕ) (hq : 1 < q) (he : 0 < e) :
    let P := q^e
    let S := ∑ i ∈ Finset.range (e+1), q^i
    S * (q-1) + 1 = q*P ∧ q ≤ P ∧ P ≤ S := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.sub_add_cancel hq.le, pow_succ'] using geom_sum_mul_add (q-1) (e+1)
  · simpa using (Nat.pow_le_pow_right (by omega : 0 < q) he : q^1 ≤ q^e)
  · exact Finset.single_le_sum (fun i _ => Nat.zero_le (q^i)) (Finset.mem_range.mpr (by omega))

private theorem coarse_upper {q P S y : ℕ} (hgeo : S*(q-1)+1 = q*P)
    (hle : P ≤ S) (hy : 1 ≤ y) (hyq : y ≤ q) : (y-1)*S ≤ y*P := by
  have hq' : q = (q-1)+1 := by omega
  have hy' : y = (y-1)+1 := by omega
  have hm := Nat.mul_le_mul_left (q-y) hle
  rw [Nat.sub_mul, Nat.sub_mul] at hm
  have ha := congrArg (fun t : ℕ => t*S) hq'
  have hb := congrArg (fun t : ℕ => t*S) hy'
  try dsimp only at ha hb
  rw [Nat.add_mul, Nat.one_mul] at ha hb
  nlinarith only [ha,hb,hgeo,hm,Nat.sub_add_cancel (Nat.mul_le_mul_right P hyq),
    Nat.sub_add_cancel (Nat.mul_le_mul_right S hyq)]

private theorem coarse_lower {q P S : ℕ} (hgeo : S*(q-1)+1=q*P)
    (hq : 1 < q) (hP : q ≤ P) : (q+1)*P ≤ q*S := by
  apply Nat.le_of_mul_le_mul_right (c := q-1)
  · have eq := congrArg (fun t : ℕ => q*t) hgeo
    have ht := congrArg (fun t : ℕ => (q+1)*P*t) (Nat.sub_add_cancel hq.le : q-1+1=q)
    try dsimp only at eq ht
    nlinarith only [eq,ht,hP]
  · omega

/-- Capping an exponent does not cap the number being tested. The lower
    numerator is q^(j+1)-1; at the cap the upper numerator increases by one.
    Both use denominator (q-1)*q^j. -/
private theorem clipped (q e E : ℕ) (hq : 1 < q)
    (S : ℕ) (hgeo : S*(q-1)+1=q*q^e) :
    let j := min e E
    let d := (q-1)*q^j
    let l := q^(j+1)-1
    l*q^e ≤ d*S ∧ d*S ≤ (l + if j = E then 1 else 0)*q^e ∧ d ≤ (q-1)*q^e := by
  let j := min e E
  have hj : j ≤ e := min_le_left _ _
  have hqe := Nat.pow_le_pow_right (by omega : 0 < q) hj
  have hpos : 0 < q^(j+1) := pow_pos (by omega) _
  have hL : q^(j+1)-1+1 = q*q^j := by rw [Nat.sub_add_cancel hpos, pow_succ']
  have h1 := congrArg (fun t : ℕ => q^j*t) hgeo
  have h2 := congrArg (fun t : ℕ => t*q^e) hL
  try dsimp only at h1 h2
  change (q^(j+1)-1)*q^e ≤ (q-1)*q^j*S ∧ _ ∧ _
  refine ⟨by nlinarith only [h1,h2,hqe], ?_, Nat.mul_le_mul_left _ hqe⟩
  change (q-1)*q^j*S ≤ ((q^(j+1)-1) + if j = E then 1 else 0)*q^e
  split_ifs with h
  · nlinarith only [h1,h2,Nat.zero_le (q^j)]
  · have hj' : j = e := by dsimp [j] at *; omega
    rw [add_zero]
    nlinarith only [h1,h2,congrArg (fun t : ℕ => q^t) hj']

private theorem sieve_prime (n : ℕ) (hn : n.Prime) :
    (if n ≤ 101 then decide n.Prime else n.gcd (Nat.factorial 101) == 1) = true := by
  split_ifs with h
  · simp [hn]
  · have hc : n.Coprime (Nat.factorial 101) :=
      hn.coprime_iff_not_dvd.mpr (fun hd => h (hn.dvd_factorial.mp hd))
    exact beq_iff_eq.mpr hc


private theorem mem_interval {n start len : ℕ} (lo : start ≤ n) (hi : n < start+len) :
    n ∈ List.range' start len := by
  apply List.mem_range'.mpr
  exact ⟨n-start, by omega, by omega⟩

/-- With three prime powers one only needs two clipped exponents to bound
    the final prime from both sides. The last exponent uses the same enclosure. -/
private theorem three_of_rows (x E : ℕ) (hx : 3 ≤ x) (hE : 0 < E)
    (p : ℕ) (rows : p ≤ 3*x+1 → ∀ i, 0 < i → i ≤ E →
    let sieve (n : ℕ) := if n ≤ 101 then decide n.Prime else n.gcd (Nat.factorial 101) == 1
    let L (z t : ℕ) := z ^ (t + 1) - 1
    let U (z t : ℕ) := L z t + if t = E then 1 else 0
    let d (z t : ℕ) := (z - 1) * z ^ t
    let k := x - 1
    let X := x * d p i
    let Y := k * U p i
    (List.range' (p+1) ((2*X+p-1)/(X-Y) - p)).all (fun q =>
      !sieve q || (List.range' 1 E).all (fun j =>
        let A := X * d q j
        let B := Y * U q j
        let M := k * L p i * L q j
        let V := (p-1)*(q-1)
        decide (A ≤ M) || (decide (B < A) &&
          let lo := max (q+1) (M/(A-M))
          (List.range' lo ((A+V)/(A-B)+1-lo)).all (fun r =>
            !sieve r || (List.range' 1 E).all (fun h =>
              decide (A*d r h < M*L r h ∨ B*U r h + V*(r-1) < A*d r h)))))) = true)
    (q r b c e : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hxp : x < p) (hpq : p < q) (hqr : q < r) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    (x-1) * ((∑ i ∈ Finset.range (b+1), p^i) * (∑ i ∈ Finset.range (c+1), q^i) *
      (∑ i ∈ Finset.range (e+1), r^i)) + 1 ≠ x * (p^b * q^c * r^e) := by
  intro eq
  let k := x-1
  let P := p^b
  let Q := q^c
  let R := r^e
  let S := ∑ i ∈ Finset.range (b+1), p^i
  let T := ∑ i ∈ Finset.range (c+1), q^i
  let W := ∑ i ∈ Finset.range (e+1), r^i
  obtain ⟨gs,hP,hS⟩ := geom_data p b hp.one_lt hb
  obtain ⟨gt,hQ,hT⟩ := geom_data q c hq.one_lt hc
  obtain ⟨gw,hR,hW⟩ := geom_data r e hr.one_lt he
  change S*(p-1)+1 = p*P at gs
  change T*(q-1)+1 = q*Q at gt
  change W*(r-1)+1 = r*R at gw
  change p ≤ P at hP
  change q ≤ Q at hQ
  change r ≤ R at hR
  have hpos : 0 < P*Q*R := Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (pow_pos hr.pos _)
  change k*(S*T*W)+1 = x*(P*Q*R) at eq
  have sp := coarse_upper gs hS (by omega : 1 ≤ p) (le_refl p)
  have tp := coarse_upper gt hT (by omega : 1 ≤ p) hpq.le
  have wp := coarse_upper gw hW (by omega : 1 ≤ p) (hpq.trans hqr).le
  have pb := upper3 eq hpos sp tp wp
    (show p-1 ≤ 1*P by omega) (show p-1 ≤ 1*Q by omega) (show p-1 ≤ 1*R by omega)
  have hxk : k+1=x := by dsimp [k]; omega
  have pBound : p ≤ 3*x+1 := by
    by_contra! hn
    have aux := Nat.mul_le_mul_right (p*p) (show 3*x+2 ≤ p by omega)
    have idp : p-1+1=p := by omega
    have ep : (p-1)^3 + 3*p^2 + 1 = p^3 + 3*p := by
      nth_rewrite 2 [← idp]
      nlinarith only [congrArg (fun n : ℕ => n^3) idp, congrArg (fun n : ℕ => n^2) idp,
        idp]
    have gz := congrArg (fun n : ℕ => n*p*p*p) hxk
    nlinarith only [pb,aux,gz,congrArg (fun n : ℕ => x*n) ep,
      Nat.mul_le_mul_left x (show 1 ≤ 3*p by omega), Nat.le_mul_self p, hp.two_le]
  let i := min b E
  let j := min c E
  let h := min e E
  let L (z t : ℕ) := z^(t+1)-1
  let U (z t : ℕ) := L z t + if t=E then 1 else 0
  let d (z t : ℕ) := (z-1)*z^t
  obtain ⟨ls,us,vs⟩ := clipped p b E hp.one_lt S gs
  obtain ⟨lt',ut,vt⟩ := clipped q c E hq.one_lt T gt
  obtain ⟨lw,uw,vw⟩ := clipped r e E hr.one_lt W gw
  change L p i * P ≤ d p i * S at ls
  change d p i * S ≤ U p i * P at us
  change d p i ≤ (p-1)*P at vs
  change L q j * Q ≤ d q j * T at lt'
  change d q j * T ≤ U q j * Q at ut
  change d q j ≤ (q-1)*Q at vt
  change L r h * R ≤ d r h * W at lw
  change d r h * W ≤ U r h * R at uw
  change d r h ≤ (r-1)*R at vw
  let X := x*d p i
  let Y := k*U p i
  have qU := upper3 eq hpos us (coarse_upper gt hT (by omega : 1 ≤ q) (le_refl q))
    (coarse_upper gw hW (by omega : 1 ≤ q) hqr.le) vs (show q-1 ≤ 1*Q by omega)
      (show q-1 ≤ 1*R by omega)
  change X*(q-1)*(q-1) ≤ Y*q*q+(p-1)*1*1 at qU
  have hX : Y < X := by
    have Ubound : U p i ≤ p*p^i := by
      dsimp [U,L]
      rw [pow_succ']
      have hn : 0 < p*p^i := Nat.mul_pos hp.pos (pow_pos hp.pos _)
      split_ifs <;> omega
    have hcoef : k*p < x*(p-1) := by
      have a := congrArg (fun n : ℕ => n*p) hxk
      have b' := congrArg (fun n : ℕ => x*n) (Nat.sub_add_cancel (by omega : 1 ≤ p) : p-1+1=p)
      nlinarith only [a,b',hxp]
    have pos : 0 < p^i := pow_pos hp.pos _
    dsimp [X,Y,d]
    calc
      k*U p i ≤ k*(p*p^i) := Nat.mul_le_mul_left _ Ubound
      _ < _ := by simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hcoef pos
  have qBound : q ≤ (2*X+p-1)/(X-Y) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have sq : (q-1)*(q-1)+2*q = q*q+1 := by
      nlinarith only [congrArg (fun n : ℕ => n^2) (Nat.sub_add_cancel (by omega : 1 ≤ q) : q-1+1=q),
        (Nat.sub_add_cancel (by omega : 1 ≤ q) : q-1+1=q)]
    have h := congrArg (fun n : ℕ => X*n) sq
    have v := Nat.mul_le_mul_left (p-1) (show 1 ≤ q by omega)
    have N : q*(X-Y)*q ≤ (2*X+p-1)*q := by
      have ha := congrArg (fun n : ℕ => q*n*q) (Nat.sub_add_cancel hX.le)
      have hb' := congrArg (fun n : ℕ => n*q) (show (2*X+p-1)+1=2*X+p by omega)
      have hv := congrArg (fun n : ℕ => n*q) (Nat.sub_add_cancel (by omega : 1 ≤ p) : p-1+1=p)
      nlinarith only [qU,h,v,ha,hb',hv,Nat.zero_le X]
    exact Nat.le_of_mul_le_mul_right N hq.pos
  let A := X*d q j
  let B := Y*U q j
  let M := k*L p i*L q j
  let V := (p-1)*(q-1)
  have rL := lower3 eq hpos ls lt' (coarse_lower gw hr.one_lt hR)
  change M*(r+1) ≤ A*r at rL
  have Mr : 0 < M := by
    have posL (z t : ℕ) (hz : 1 < z) : 0 < L z t := by
      have hz' : 1 < z^(t+1) := one_lt_pow₀ hz (Nat.succ_ne_zero t)
      dsimp [L]; omega
    exact Nat.mul_pos (Nat.mul_pos (by dsimp [k]; omega) (posL _ _ hp.one_lt)) (posL _ _ hq.one_lt)
  have ma : M < A := by
    by_contra! hz
    have hle := Nat.mul_le_mul_right r hz
    rw [Nat.mul_add, Nat.mul_one] at rL
    omega
  have row := rows pBound i (lt_min hb hE) (min_le_right _ _)
  have qr := (List.all_eq_true.mp row) q (mem_interval (by omega) (by omega : q < _+((2*X+p-1)/(X-Y)-p)))
  simp only [sieve_prime q hq, Bool.not_true, Bool.false_or] at qr
  have jj := (List.all_eq_true.mp qr) j (mem_interval (by exact lt_min hc hE)
    (by dsimp [j]; omega : j < 1+E))
  change (decide (A ≤ M) || (decide (B < A) && _)) = true at jj
  simp only [show ¬ A ≤ M by omega, decide_false, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at jj
  obtain ⟨ba, rr⟩ := jj
  have rU := upper3 eq hpos us ut (coarse_upper gw hW (by omega : 1 ≤ r) (le_refl r)) vs vt
    (show r-1 ≤ 1*R by omega)
  change A*(r-1) ≤ B*r+V*1 at rU
  have rhi : r ≤ (A+V)/(A-B) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have a := congrArg (fun n : ℕ => A*n) (Nat.sub_add_cancel (by omega : 1 ≤ r) : r-1+1=r)
    have b' := congrArg (fun n : ℕ => r*n) (Nat.sub_add_cancel ba.le)
    nlinarith only [rU,a,b']
  have rlo : M/(A-M) ≤ r := by
    apply Nat.div_le_of_le_mul
    have a := congrArg (fun n : ℕ => n*r) (Nat.sub_add_cancel ma.le)
    nlinarith only [rL,a]
  have rl : max (q+1) (M/(A-M)) ≤ r := max_le (by omega) rlo
  have rrow := (List.all_eq_true.mp rr) r (mem_interval rl (by omega :
    r < max (q+1) (M/(A-M)) + ((A+V)/(A-B)+1-max (q+1) (M/(A-M)))))
  simp only [sieve_prime r hr, Bool.not_true, Bool.false_or] at rrow
  have hh := (List.all_eq_true.mp rrow) h (mem_interval (by exact lt_min he hE)
    (by dsimp [h]; omega : h < 1+E))
  have low := lower3 eq hpos ls lt' lw
  have high := upper3 eq hpos us ut uw vs vt vw
  change M*L r h ≤ A*d r h at low
  change A*d r h ≤ B*U r h+V*(r-1) at high
  change decide (A*d r h < M*L r h ∨ B*U r h+V*(r-1) < A*d r h) = true at hh
  exact (by omega : ¬ (A*d r h < M*L r h ∨ B*U r h+V*(r-1) < A*d r h)) (of_decide_eq_true hh)

/-- For fixed u, both the missing prime and the entire missing prime power
    are determined by one Euclidean division. No exponent bound is assumed. -/
private theorem recover {B C q e T : ℕ} (hT : 0 < T) (hq : 1 < q) (hne : B ≠ q)
    (hg : T*(q-1)+1=q^e) (h : C*(T+q^e)+1=B*q^e) :
    let D := B-C
    let r := B%D
    1 < D ∧ B/D=q ∧ 0 < r ∧ r ∣ D-1 ∧ 1+(q-1)*((D-1)/r)=q^e := by
  let D := B-C
  have cb : C < B := by
    by_contra! hc
    have hu := Nat.mul_le_mul_right (q^e) hc
    rw [Nat.mul_add] at h
    omega
  have hDC : D+C=B := Nat.sub_add_cancel cb.le
  have hD : 0 < D := by dsimp [D]; omega
  have hfirst : D*q^e=C*T+1 := by
    have v := congrArg (fun n : ℕ => n*q^e) hDC
    nlinarith only [v,h]
  have hfund : D + D*q*T = B*T+1 := by
    have a := congrArg (fun n : ℕ => D*n) hg
    have b := congrArg (fun n : ℕ => n*T) hDC
    have c := congrArg (fun n : ℕ => D*T*n) (Nat.sub_add_cancel hq.le : q-1+1=q)
    nlinarith only [hfirst,a,b,c]
  have hless : D*q < B := by
    by_contra! hbad
    have hm := Nat.mul_le_mul_right T hbad
    have hd1 : D=1 := by omega
    rw [hd1, Nat.one_mul] at hfund hbad
    apply hne
    exact Nat.eq_of_mul_eq_mul_right hT (by omega)
  let w := B-D*q
  have hw : 0 < w := by dsimp [w]; omega
  have hwb : w+D*q=B := Nat.sub_add_cancel hless.le
  have hkey : w*T+1=D := by
    have ht := congrArg (fun n : ℕ => n*T) hwb
    nlinarith only [hfund,ht]
  have hwlt : w < D := by
    have := Nat.mul_le_mul_left w (show 1 ≤ T by omega)
    rw [Nat.mul_one] at this
    omega
  have hquo : B/D=q := Nat.div_eq_of_lt_le (by simpa [mul_comm] using hless.le)
    (by nlinarith only [hwb,hwlt])
  have hrem : B%D=w := by
    have hh := Nat.mod_add_div B D
    rw [hquo] at hh
    omega
  have hd : D-1=w*T := by omega
  change 1 < D ∧ B / D = q ∧ 0 < B%D ∧ B%D ∣ D-1 ∧ _
  rw [hrem]
  refine ⟨by omega,hquo,hw,⟨T,hd⟩,?_⟩
  rw [hd, Nat.mul_div_cancel_left _ hw]
  simpa [Nat.add_comm, Nat.mul_comm] using hg


private theorem halves {s n : ℕ} {f : ℕ → Bool}
    (h₁ : (List.range' s (n/2)).all f = true)
    (h₂ : (List.range' (s+n/2) (n-n/2)).all f = true) :
    (List.range' s n).all f = true := by
  have h : n/2+(n-n/2)=n := by omega
  simpa only [← List.all_append, List.range'_append_1, h] using
    (show ((List.range' s (n/2)).all f && (List.range' (s+n/2) (n-n/2)).all f) = true by
      rw [h₁,h₂]; rfl)

/- Exhaustion certificates: the table selects an enclosure precision, not
    a maximum exponent. Each row replays separately by integer arithmetic. -/
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
private theorem numeric_rows :
    let row (x E p i : ℕ) :=
      let sieve (n : ℕ) := if n ≤ 101 then decide n.Prime else n.gcd (Nat.factorial 101) == 1
      let L (z t : ℕ) := z ^ (t + 1) - 1
      let U (z t : ℕ) := L z t + if t = E then 1 else 0
      let d (z t : ℕ) := (z - 1) * z ^ t
      let k := x - 1
      let X := x * d p i
      let Y := k * U p i
      (List.range' (p+1) ((2*X+p-1)/(X-Y) - p)).all (fun q =>
        !sieve q || (List.range' 1 E).all (fun j =>
          let A := X * d q j
          let B := Y * U q j
          let M := k * L p i * L q j
          let V := (p-1)*(q-1)
          decide (A ≤ M) || (decide (B < A) &&
            let lo := max (q+1) (M/(A-M))
            (List.range' lo ((A+V)/(A-B)+1-lo)).all (fun r =>
              !sieve r || (List.range' 1 E).all (fun h =>
                decide (A*d r h < M*L r h ∨ B*U r h + V*(r-1) < A*d r h))))))
    ∀ x : ℕ, (x = 9 ∨ x = 27 ∨ x = 81) →
    ∀ p : ℕ, x < p → p ≤ 3*x+1 → p.Prime →
      ∃ E : ℕ, 0 < E ∧ ∀ i, 0 < i → i ≤ E → row x E p i = true := by
  intro row x hx p hxp hbound hp
  rcases hx with rfl | rfl | rfl
  · have cover : (List.range' 10 19).all
        (fun z : ℕ => !decide z.Prime || [11,13,17,19,23].contains z) = true := by decide +kernel
    have mem := (List.all_eq_true.mp cover) p (mem_interval (by omega) (by omega))
    simp only [hp, decide_true, Bool.not_true, Bool.false_or, List.contains_iff_mem, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · refine ⟨5, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨5, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨3, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨1, by decide, ?_⟩
      intro i hi hmax
      interval_cases i; dsimp only [row]
      all_goals decide +kernel
  · have cover : (List.range' 28 55).all
        (fun z : ℕ => !decide z.Prime || [29,31,37,41,43,47,53,59,61,67,71,73,79].contains z) = true := by decide +kernel
    have mem := (List.all_eq_true.mp cover) p (mem_interval (by omega) (by omega))
    simp only [hp, decide_true, Bool.not_true, Bool.false_or, List.contains_iff_mem, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨6, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 3 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨5, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 2 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨5, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 1 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨5, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨3, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨3, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨3, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨1, by decide, ?_⟩
      intro i hi hmax
      interval_cases i; dsimp only [row]
      all_goals decide +kernel
  · have cover : (List.range' 82 163).all
        (fun z : ℕ => !decide z.Prime || [83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241].contains z) = true := by decide +kernel
    have mem := (List.all_eq_true.mp cover) p (mem_interval (by omega) (by omega))
    simp only [hp, decide_true, Bool.not_true, Bool.false_or, List.contains_iff_mem, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨7, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 6 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 4 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨5, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 3 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 3 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 3 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨5, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 3 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 3 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 2 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 2 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 2 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 1 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 1 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 1 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 1 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨4, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 1 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨3, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 1 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨3, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 1 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals iterate 1 (all_goals apply halves)
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨3, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨3, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨3, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨2, by decide, ?_⟩
      intro i hi hmax
      interval_cases i <;> dsimp only [row]
      all_goals decide +kernel
    · refine ⟨1, by decide, ?_⟩
      intro i hi hmax
      interval_cases i; dsimp only [row]
      all_goals decide +kernel
    · refine ⟨1, by decide, ?_⟩
      intro i hi hmax
      interval_cases i; dsimp only [row]
      all_goals decide +kernel
private theorem ordered_support (s : Finset ℕ) (hc : s.card = 3) :
    ∃ p q r, p < q ∧ q < r ∧ s = {p,q,r} := by
  obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := Finset.card_eq_three.mp hc
  have perm (i j k : ℕ) (hi : i < j) (hj : j < k)
      (he : ({a,b,c} : Finset ℕ) = {i,j,k}) :
      ∃ p q r, p < q ∧ q < r ∧ s = {p,q,r} := ⟨i,j,k,hi,hj,hs.trans he⟩
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hac with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hbc with h₃ | h₃ <;>
    first | exact perm a b c (by omega) (by omega) (by rfl)
          | apply perm a c b (by omega) (by omega)
          | apply perm b a c (by omega) (by omega)
          | apply perm b c a (by omega) (by omega)
          | apply perm c a b (by omega) (by omega)
          | apply perm c b a (by omega) (by omega)
  all_goals
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

/-- No extra congruence or primality hypothesis on the cofactor is needed
    for these three values of x and three distinct primes, at any multiplicities. -/
theorem three_small (a m : ℕ) (ha : 0 < a) (hat : a < 4) (hm : m ≠ 0)
    (hc : m.primeFactors.card = 3) (hlarge : ∀ q ∈ m.primeFactors, 3^(a+1) < q) :
    (3^(a+1)-1) * (∏ z ∈ m.primeFactors, ∑ i ∈ Finset.range (m.factorization z+1), z^i)
      + 1 ≠ 3^(a+1)*m := by
  let x := 3^(a+1)
  have hx : x = 9 ∨ x = 27 ∨ x = 81 := by dsimp only [x]; interval_cases a <;> decide
  have hx3 : 3 ≤ x := by omega
  obtain ⟨p,q,r,hpq,hqr,hs⟩ := ordered_support _ hc
  have hpr := hpq.trans hqr
  have pm : p ∈ m.primeFactors := by simp [hs]
  have qm : q ∈ m.primeFactors := by simp [hs]
  have rm : r ∈ m.primeFactors := by simp [hs]
  have ep (z : ℕ) (hz : z ∈ m.primeFactors) : 0 < m.factorization z :=
    (Nat.prime_of_mem_primeFactors hz).factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hz)
  have hp := Nat.prime_of_mem_primeFactors pm
  have hq := Nat.prime_of_mem_primeFactors qm
  have hr := Nat.prime_of_mem_primeFactors rm
  have hno : (x-1)*((∑ i ∈ Finset.range (m.factorization p+1), p^i) *
      (∑ i ∈ Finset.range (m.factorization q+1), q^i) *
      (∑ i ∈ Finset.range (m.factorization r+1), r^i)) + 1 ≠
      x*(p^m.factorization p * q^m.factorization q * r^m.factorization r) := by
    by_cases hb : p ≤ 3*x+1
    · obtain ⟨E,hE,hh⟩ := numeric_rows x hx p (hlarge p pm) hb hp
      exact three_of_rows x E hx3 hE p (fun _ => hh) q r _ _ _ hp hq hr
        (hlarge p pm) hpq hqr (ep _ pm) (ep _ qm) (ep _ rm)
    · exact three_of_rows x 1 hx3 (by decide) p (fun hh => (hb hh).elim) q r _ _ _ hp hq hr
        (hlarge p pm) hpq hqr (ep _ pm) (ep _ qm) (ep _ rm)
  have mprod : m = p^m.factorization p * (q^m.factorization q * r^m.factorization r) := by
    simpa [hs,hpq.ne,hpr.ne,hqr.ne] using Nat.prod_primeFactors_pow_factorization hm
  intro heq
  apply hno
  simpa only [x,hs,Finset.prod_insert (show p ∉ ({q,r} : Finset ℕ) by simp [hpq.ne,hpr.ne]),
    Finset.prod_insert (show q ∉ ({r} : Finset ℕ) by simp [hqr.ne]), Finset.prod_singleton,
    Nat.mul_assoc] using heq.trans (congrArg (fun v : ℕ => 3^(a+1)*v) mprod)

/-- Two primes remain after removing the largest prime power. The first three positive a are already excluded. -/
def H1 : Prop := ∀ a u : ℕ, 4 ≤ a → u.primeFactors.card = 2 →
    let x := 3^(a+1)
    let B := x*u
    let D := B-(x-1)*ArithmeticFunction.sigma 1 u
    let q := B/D
    let r := B%D
    let t := 1+(q-1)*((D-1)/r)
    1 < D → q.Prime → x < q → (∀ p ∈ u.primeFactors, x < p ∧ p < q) →
    0 < r → r ∣ D-1 → 1 < t → t = q^(t.factorization q) →
    (u*t)%3 = 1 → (x-1) ∣ u*t-1 → ¬ ((3^a*(u*t)-1)/2).Prime

/-- At least three primes remain after removing the largest prime power. -/
def H2 : Prop := ∀ a u : ℕ, 0 < a → 3 ≤ u.primeFactors.card →
    let x := 3^(a+1)
    let B := x*u
    let D := B-(x-1)*ArithmeticFunction.sigma 1 u
    let q := B/D
    let r := B%D
    let t := 1+(q-1)*((D-1)/r)
    1 < D → q.Prime → x < q → (∀ p ∈ u.primeFactors, x < p ∧ p < q) →
    0 < r → r ∣ D-1 → 1 < t → t = q^(t.factorization q) →
    (u*t)%3 = 1 → (x-1) ∣ u*t-1 → ¬ ((3^a*(u*t)-1)/2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a076481_R1.H2 := by
  intro h2 h3 a m ha hcard
  let x := 3^(a+1)
  change m%3=1 → (x-1) ∣ m-1 → (∀ q ∈ m.primeFactors, x < q) →
    ((3^a*m-1)/2).Prime → _ ≠ x*m
  intro hm3 hdiv hlarge hp eq
  have hm : m ≠ 0 := by omega
  have hsmall : m.primeFactors.card = 3 → 4 ≤ a := by
    intro hc
    by_contra! hat
    exact three_small a m ha hat hm hc hlarge eq
  let q := m.primeFactors.max' (Finset.card_pos.mp (by omega))
  have hqm : q ∈ m.primeFactors := Finset.max'_mem _ _
  have hq := Nat.prime_of_mem_primeFactors hqm
  let e := m.factorization q
  have he : 0 < e := hq.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hqm)
  let u := ordCompl[q] m
  have hu : 0 < u := Nat.ordCompl_pos _ hm
  have hsplit : u*q^e=m := (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self m q)
  have hcop : q.Coprime u := Nat.coprime_ordCompl hq hm
  have hnq : q ∉ u.primeFactors := fun h => (hq.coprime_iff_not_dvd.mp hcop)
    (Nat.dvd_of_mem_primeFactors h)
  have hset : m.primeFactors = insert q u.primeFactors := by
    rw [← hsplit, Nat.primeFactors_mul hu.ne' (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_prime_pow he.ne' hq, Finset.union_comm, Finset.singleton_union]
  have hcard' := congrArg Finset.card hset
  rw [Finset.card_insert_of_notMem hnq] at hcard'
  have huq (p : ℕ) (h : p ∈ u.primeFactors) : x < p ∧ p < q := by
    have hpm : p ∈ m.primeFactors := hset ▸ Finset.mem_insert_of_mem h
    have hn : p ≠ q := fun h' => hnq (h' ▸ h)
    exact ⟨hlarge p hpm, lt_of_le_of_ne (Finset.le_max' _ _ hpm) hn⟩
  have hs : ArithmeticFunction.sigma 1 m =
      ∏ z ∈ m.primeFactors, ∑ i ∈ Finset.range (m.factorization z+1), z^i := by
    simpa only [mul_one] using
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hm
  rw [← hs] at eq
  have hex : (x-1)*ArithmeticFunction.sigma 1 m+1=x*m := eq
  let T := ∑ i ∈ Finset.range e, q^i
  have hT : 0 < T := by
    have hle := Finset.single_le_sum (fun i (_ : i ∈ Finset.range e) => Nat.zero_le (q^i))
      (Finset.mem_range.mpr he)
    change 1 ≤ ∑ i ∈ Finset.range e, q^i
    simpa only [pow_zero] using hle
  have hg : T*(q-1)+1=q^e := by
    simpa only [T,Nat.sub_add_cancel hq.one_lt.le] using geom_sum_mul_add (q-1) e
  have eq' : ((x-1)*ArithmeticFunction.sigma 1 u)*(T+q^e)+1=(x*u)*q^e := by
    rw [← hsplit, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (hcop.symm.pow_right e), ArithmeticFunction.sigma_one_apply_prime_pow hq,
      Finset.sum_range_succ] at hex
    simpa only [T,Nat.mul_assoc] using hex
  have h3x : 3 ∣ x := dvd_pow_self _ (Nat.succ_ne_zero a)
  have hxp : 0 < x := pow_pos (by decide) _
  have hxq := hlarge q hqm
  have hneq : x*u ≠ q := by
    intro v
    have hd : 3 ∣ q := v ▸ dvd_mul_of_dvd_left h3x u
    have ht := (Nat.dvd_prime_two_le hq (by decide : 2 ≤ 3)).mp hd
    have := Nat.le_of_dvd hxp h3x
    omega
  obtain ⟨hD,hQ,hR,hDr,hpow⟩ := recover hT hq.one_lt hneq hg eq'
  have hpowgt : 1 < q^e := one_lt_pow₀ hq.one_lt he.ne'
  have hpower : q^e = q^((q^e).factorization q) := by rw [Nat.factorization_pow_self hq]
  by_cases hc : u.primeFactors.card = 2
  · have hh := h2 a u (hsmall (by omega)) hc
    dsimp only at hh
    rw [hQ] at hh
    rw [hpow] at hh
    exact hh hD hq hxq huq hR hDr hpowgt hpower (by rwa [hsplit]) (by rwa [hsplit]) (by rwa [hsplit])
  · have hh := h3 a u ha (by omega)
    dsimp only at hh
    rw [hQ] at hh
    rw [hpow] at hh
    exact hh hD hq hxq huq hR hDr hpowgt hpower (by rwa [hsplit]) (by rwa [hsplit]) (by rwa [hsplit])


end OMA.R_oeis_a076481_R1_H2_R2
