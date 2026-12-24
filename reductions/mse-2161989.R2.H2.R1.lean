import OMAReductions.R_mse_2161989_R2

-- Reduction mse-2161989.R2.H2.R1 of step mse-2161989.R2.H2
-- Credit: @xiaopengu114-lang

namespace OMA.R_mse_2161989_R2_H2_R1

open OMA.S_mse_2161989

/-- Height input for primitive sums. Outside the primes of T and 2,3,
every prime appearing in the triple appears at least four times.
Compare the height comparison on X in section 4 and the local estimates
in sections 5 and 6 of Beal's conjecture and primes of order three. -/
def H1 : Prop := ∀ A B C T : ℕ, 0 < B → 0 < C → 0 < T → A = B+C → Nat.Coprime A B →
    (∀ q : ℕ, q.Prime → 3 < q → q ∣ A*B*C → q ∣ T ∨ q^4 ∣ A*B*C) →
    A ≤ 2^464*T^35

/-- Bounded verification of the old record and its exclusion at the next index.
No primality or compositeness restrictions are needed in this check. -/
def H2 : Prop := ∀ s : ℕ, 61 < s → s ≤ 100000 →
    ∃ t < s, ¬ IsSquare t ∧ (∀ n < s, ¬ IsSquare n → f n ≤ f t) ∧
    ¬ IsSquare (s*(f t)^2+1)

section Estimates

private lemma lt_from_sq {u v : ℕ} (h : u^2 < v^2) : u < v := by
  by_contra! hn
  exact h.not_ge (Nat.pow_le_pow_left hn 2)

private lemma record_entry {d a b : ℕ} (hb : 0 < b) (he : d*b^2 + 1 = a^2)
    (hle : ∀ x y : ℕ, 0 < y → d*y^2 + 1 = x^2 → b ≤ y) :
    f d = b := by
  have hm : b ∈ {t : ℕ | 0 < t ∧ IsSquare (d * t^2 + 1)} :=
    ⟨hb,a,by simpa only [sq] using he⟩
  apply le_antisymm (Nat.sInf_le hm)
  obtain ⟨hp,c,hc⟩ : 0 < f d ∧ IsSquare (d * (f d)^2 + 1) := Nat.sInf_mem ⟨b,hm⟩
  exact hle c (f d) hp (by simpa only [sq] using hc)

private lemma pell_ns {d a b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (he : d*b^2 + 1 = a^2) : ¬ IsSquare d := by
  rintro ⟨t,rfl⟩
  have hc : (t*b)^2 + 1 = a^2 := by rw [mul_pow, sq t]; exact he
  have hlo : t*b < a := lt_from_sq (by omega)
  have hhi : a < t*b+1 := lt_from_sq (by nlinarith)
  omega

private lemma pell_double {d a b : ℕ} (he : d*b^2+1=a^2) :
    d*(2*a*b)^2+1=(2*d*b^2+1)^2 := by
  rw [show (2*a*b)^2 = 4*a^2*b^2 by ring, ← he]
  ring

-- Divide an intermediate unit by the minimal unit to contradict minimality.
private lemma pell_gap {d a b x y : ℕ} (hd : 0 < d) (he : d*b^2+1=a^2)
    (hle : ∀ u v : ℕ, 0 < v → d*v^2+1=u^2 → b ≤ v)
    (hxy : d*y^2+1=x^2) (hby : b < y) : 2*a*b ≤ y := by
  by_contra! hsmall
  have hid : (b*x)^2 + y^2 = (a*y)^2 + b^2 := by
    rw [mul_pow, mul_pow, ← hxy, ← he]; ring
  have hlow : b*x < a*y := lt_from_sq (by
    have := Nat.pow_lt_pow_left hby (by decide : (2:ℕ) ≠ 0)
    omega)
  have hxl : x < 2*d*b^2+1 := by
    apply lt_from_sq
    rw [← hxy, ← pell_double he]
    exact Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hsmall (by decide)) hd) 1
  have hys : y^2 < 2*b^2*(x+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    nlinarith only [hxy, Nat.mul_lt_mul_of_pos_right hxl (Nat.succ_pos x)]
  have hhigh : a*y < b*(x+1) := lt_from_sq (by nlinarith only [hid,hys])
  have hwle : d*b*y ≤ a*x := by
    have hh : (d*b*y)^2 ≤ (a*x)^2 := by
      rw [mul_pow a, ← he, ← hxy]
      nlinarith only [Nat.zero_le (d*b^2), Nat.zero_le (d*y^2)]
    by_contra! ho
    exact hh.not_gt (Nat.pow_lt_pow_left ho (by decide))
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hlow.le
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hwle
  have hprod : (a*x)^2 + (d*b*y)^2 = d*((a*y)^2+(b*x)^2)+1 := by
    rw [mul_pow a x, mul_pow a y, mul_pow b x, ← he, ← hxy]; ring
  have hcross : a*x*(d*b*y) = d*((a*y)*(b*x)) := by ring
  rw [hz,hw] at hprod hcross
  have hzsol : d*z^2+1 = w^2 := by nlinarith only [hprod,hcross]
  have hmin := hle w z (by omega) hzsol
  rw [Nat.mul_add, Nat.mul_one] at hhigh
  omega

private lemma lift_four {d a b : ℕ} (hd : 0 < d) (he : d*b^2+1=a^2) (ho : Odd b)
    (hle : ∀ u v : ℕ, 0 < v → d*v^2+1=u^2 → b ≤ v) :
    4*d*(a*b)^2+1=(2*d*b^2+1)^2 ∧
    ∀ x y : ℕ, 0 < y → 4*d*y^2+1=x^2 → a*b ≤ y := by
  refine ⟨by rw [← pell_double he]; ring, ?_⟩
  intro x y hy hxy
  have hsol : d*(2*y)^2+1=x^2 := by rw [← hxy]; ring
  have hmin := hle x (2*y) (by omega) hsol
  obtain ⟨k,hk⟩ := ho
  have hgap := pell_gap hd he hle hsol (by omega)
  rw [mul_assoc] at hgap
  omega

private lemma family (k : ℕ) :
    ∃ a b : ℕ, 128*4^k*b^2+1=a^2 ∧ Odd b ∧ 2^(4*2^k)<b ∧
      ∀ u v : ℕ, 0 < v → 128*4^k*v^2+1=u^2 → b ≤ v := by
  induction k with
  | zero =>
    have h := lift_four (d:=8) (a:=3) (b:=1) (by decide) (by decide) (by decide)
        (by intros; omega)
    have h' := lift_four (by decide) h.1 (by decide) h.2
    exact ⟨577,51,h'.1,by decide,by decide,h'.2⟩
  | succ k ih =>
    obtain ⟨a,b,he,ho,hb,hl⟩ := ih
    have hd : 0 < 128*4^k := by positivity
    have ha : Odd a := by
      rw [Nat.odd_iff]
      have hh : (a*a)%2=1 := by
        rw [← sq,← he]
        simp [Nat.add_mod,Nat.mul_mod]
      by_contra! hn
      rw [Nat.mul_mod,show a%2=0 by omega] at hh
      simp at hh
    have hba : b ≤ a := by
      apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
      rw [← he]
      exact (Nat.le_mul_of_pos_left _ hd).trans (by omega)
    rw [show 128*4^(k+1)=4*(128*4^k) by rw [pow_succ];ring]
    obtain ⟨he',hl'⟩ := lift_four hd he ho hl
    refine ⟨_,_,he',ha.mul ho,?_,hl'⟩
    rw [pow_succ 2 k,← mul_assoc,pow_mul]
    exact (Nat.pow_lt_pow_left hb (by decide : (2:ℕ)≠0)).trans_le
      (by rw [sq];exact Nat.mul_le_mul_right _ hba)

private lemma exp_budget (k : ℕ) (hk : 10 ≤ k) :
    465+105*(9+2*k) ≤ 4*2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ]; omega

private lemma large_record {s : ℕ} (hs : 2^27 < s) :
    ∃ n < s, ¬ IsSquare n ∧ 2^465*s^105 < f n := by
  have hex : ∃ j : ℕ, s ≤ 128*4^j := by
    refine ⟨s,?_⟩
    exact (Nat.lt_two_pow_self : s<2^s).le.trans
      ((Nat.pow_le_pow_left (by decide : (2:ℕ)≤4) s).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨k,hlo,hhi⟩ : ∃ k : ℕ, 128*4^k<s ∧ s≤128*4^(k+1) := by
    let j := Nat.find hex
    have hj : s≤128*4^j := Nat.find_spec hex
    have hj' : 0<j := by
      by_contra! he
      rw [show j=0 by omega] at hj
      simp at hj
      omega
    refine ⟨j-1,?_,by rw [Nat.sub_add_cancel hj']; exact hj⟩
    exact lt_of_not_ge (Nat.find_min hex (show j-1<j by omega))
  have hk : 10 ≤ k := by
    by_contra! ht
    have ht' := Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) (show k+1 ≤ 10 by omega)
    omega
  obtain ⟨a,b,he,_,hb,hl⟩ := family k
  have hp : 0 < b := lt_trans (by positivity) hb
  refine ⟨128*4^k,hlo,pell_ns (by positivity) hp he,?_⟩
  rw [record_entry hp he hl]
  have hx : s ≤ 2^(9+2*k) := by
    rw [pow_add, pow_mul]
    rw [pow_succ] at hhi
    change s ≤ 512 * 4^k
    omega
  calc
    2^465*s^105 ≤ 2^465*(2^(9+2*k))^105 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
    _ = 2^(465+105*(9+2*k)) := by rw [pow_add 2 465, mul_comm 105, pow_mul]
    _ ≤ 2^(4*2^k) := Nat.pow_le_pow_right (by decide) (exp_budget k hk)
    _ < b := hb

-- No valuation or factorization API is needed for the fourth-power condition.
private lemma fourth_power {r s x z y A B C g : ℕ}
    (h : A=B+C) (hc : Nat.Coprime A B)
    (hx : r*y^2+1=x^2)
    (hab : A*B*g^2=r*s*y^4)
    (hz : C*g+4*x=2*(z+x))
    (hid : (2*(s-r))^2*(A*B) = r*s*C^2*(z+x)^2)
    (q : ℕ) (hp : q.Prime) (hlt : 3<q) (hd : q ∣ A*B*C) :
    q ∣ r*s*(s-r) ∨ q^4 ∣ A*B*C := by
  by_cases bad : q ∣ r*s*(s-r)
  · exact Or.inl bad
  right
  have hq2 : ¬ q ∣ 2 := fun e => by have := Nat.le_of_dvd (by decide) e; omega
  have hqrs : ¬ q ∣ r*s := fun e => bad (dvd_mul_of_dvd_left e _)
  have hqd : ¬ q ∣ 2*(s-r) := fun e =>
    bad (dvd_mul_of_dvd_right ((hp.dvd_mul.mp e).resolve_left hq2) _)
  have sep : q ∣ C → ¬ q ∣ A*B := by
    intro hC hAB
    apply hp.not_dvd_one
    rw [← hc.gcd_eq_one]
    rw [h] at hAB ⊢
    rcases hp.dvd_mul.mp hAB with hA | hB
    · exact Nat.dvd_gcd hA ((Nat.dvd_add_left hC).mp hA)
    · exact Nat.dvd_gcd (dvd_add hB hC) hB
  have hnC : ¬ q ∣ C := by
    intro hC
    have l : q ∣ (2*(s-r))^2*(A*B) := by
      rw [hid]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hC (by decide : 2≠0)) _) _
    exact sep hC ((hp.dvd_mul.mp l).resolve_left (fun e => hqd (hp.dvd_of_dvd_pow e)))
  have hAB := (hp.dvd_mul.mp hd).resolve_right hnC
  have hy : q ∣ y := by
    have l : q ∣ r*s*y^4 := hab ▸ (dvd_mul_of_dvd_left hAB (g^2))
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp l).resolve_left hqrs)
  have hzx : q ∣ z+x := by
    have l : q ∣ r*s*C^2*(z+x)^2 := by rw [← hid]; exact dvd_mul_of_dvd_right hAB _
    apply hp.dvd_of_dvd_pow (n:=2)
    apply (hp.dvd_mul.mp l).resolve_left
    intro hn
    exact hnC (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hn).resolve_left hqrs))
  have hng : ¬ q ∣ g := by
    intro hg
    have h4x : q ∣ 4*x := (Nat.dvd_add_right (dvd_mul_of_dvd_right hg C)).mp
      (by rw [hz]; exact dvd_mul_of_dvd_right hzx _)
    have hq4 : ¬ q ∣ 4 := fun e => hq2 (hp.dvd_of_dvd_pow (n:=2) e)
    have hqx := (hp.dvd_mul.mp h4x).resolve_left hq4
    apply hp.not_dvd_one
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2≠0)) r)).mp
    rw [hx]
    exact dvd_pow hqx (by decide)
  apply dvd_mul_of_dvd_left
  apply (((hp.coprime_iff_not_dvd.mpr hng).pow_left 4).pow_right 2).dvd_of_dvd_mul_right
  rw [hab]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy 4) _

private lemma shared_bound (height : H1) {r s x z y : ℕ}
    (hr : 0<r) (hs : r<s) (hy : 0<y)
    (hx : r*y^2+1=x^2) (hz : s*y^2+1=z^2) :
    y < 2^430*s^105 := by
  have h1 : 1<x := lt_from_sq (by nlinarith only [hx, Nat.mul_pos hr (pow_pos hy 2)])
  have h2 : x<z := lt_from_sq (by rw [←hx,←hz]; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hs (pow_pos hy 2)) _)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 1≤x by omega)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 1≤z by omega)
  have hu0 : 0<u := by omega
  have hv0 : 0<v := by omega
  let U := (x+1)*v
  let V := u*(z+1)
  let g := Nat.gcd U V
  let A := U/g
  let B := V/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by unfold U; positivity)
  have ha : A*g=U := Nat.div_mul_cancel (Nat.gcd_dvd_left U V)
  have hb : B*g=V := Nat.div_mul_cancel (Nat.gcd_dvd_right U V)
  have hb0 : 0<B := Nat.pos_of_ne_zero (by
    intro e
    have hvp : 0<V := by unfold V; positivity
    rw [e,zero_mul] at hb
    omega)
  have hgdiff : A*g+2*x=B*g+2*z := by
    rw [ha,hb]
    unfold U V
    rw [hu,hv]
    ring
  have hBA : B<A := Nat.lt_of_mul_lt_mul_right (a:=g) (by omega)
  obtain ⟨C,hsum⟩ := Nat.exists_eq_add_of_le hBA.le
  have hC : 0<C := by omega
  have he : C*g+2*x=2*z := by rw [hsum,add_mul] at hgdiff; omega
  have hp : A*B*g^2=r*s*y^4 := by
    have hru : (x+1)*u=r*y^2 := by rw [hu] at hx ⊢; nlinarith only [hx]
    have hsv : (z+1)*v=s*y^2 := by rw [hv] at hz ⊢; nlinarith only [hz]
    calc
      _ = (A*g)*(B*g) := by ring
      _ = ((x+1)*u)*((z+1)*v) := by rw [ha,hb]; unfold U V; ring
      _ = _ := by rw [hru,hsv]; ring
  have hdiff : C*g*(z+x)=2*(s-r)*y^2 := by
    have hsr := Nat.sub_add_cancel hs.le
    nlinarith only [hx,hz,congrArg (fun t => t*y^2) hsr,congrArg (fun t => t*(z+x)) he]
  have hid : (2*(s-r))^2*(A*B)=r*s*C^2*(z+x)^2 := by
    apply Nat.mul_right_cancel (pow_pos hy 4)
    calc
      _ = (2*(s-r)*y^2)^2*(A*B) := by ring
      _ = (A*B*g^2)*C^2*(z+x)^2 := by rw [← hdiff];ring
      _ = _ := by rw [hp];ring
  have hc : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hg
  have ht := Nat.sub_pos_of_lt hs
  have H := height A B C (r*s*(s-r)) hb0 hC (Nat.mul_pos (Nat.mul_pos hr (hr.trans hs)) ht) hsum hc
    (fourth_power hsum hc hx hp (by omega : C*g+4*x=2*(z+x)) hid)
  have hyx : y<x := lt_from_sq (by
    have ht' := Nat.le_mul_of_pos_left (y^2) hr
    omega)
  have hgl : g<2*v := by have := Nat.le_mul_of_pos_left g hC; omega
  have hyl : y<2*A := by
    apply Nat.lt_of_mul_lt_mul_right (a:=v)
    calc
      y*v < (x+1)*v := Nat.mul_lt_mul_of_pos_right (by omega) hv0
      _ = A*g := ha.symm
      _ ≤ A*(2*v) := Nat.mul_le_mul_left _ hgl.le
      _ = 2*A*v := by ring
  have ht2 : 2*(r*s*(s-r)) ≤ s^3 := by
    have ht1 : 2*(r*(s-r)) ≤ s^2 := by
      have hsr := Nat.sub_add_cancel hs.le
      conv_rhs => rw [← hsr]
      nlinarith only [Nat.zero_le (r^2),Nat.zero_le ((s-r)^2)]
    nlinarith only [Nat.mul_le_mul_right s ht1]
  calc
    y < 2*A := hyl
    _ ≤ 2*(2^464*(r*s*(s-r))^35) := Nat.mul_le_mul_left 2 H
    _ = 2^430*(2*(r*s*(s-r)))^35 := by
      rw [mul_pow 2, ← mul_assoc, ← mul_assoc, show (2:ℕ)*2^464=2^430*2^35 by decide]
    _ ≤ 2^430*(s^3)^35 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht2 _)
    _ = _ := by rw [← pow_mul]

private lemma frac_bound {a b c d x y : ℕ}
    (hdet : b*c=a*d+1) (hl : a*y<b*x) (hr : d*x<c*y) : b+d ≤ y := by
  nlinarith only [Nat.mul_le_mul_right y hdet.le, Nat.mul_le_mul_right y hdet.ge,
    Nat.mul_le_mul_right d (Nat.succ_le_of_lt hl),Nat.mul_le_mul_right b (Nat.succ_le_of_lt hr)]

-- A certificate narrows an adjacent pair of fractions, retaining every
-- admissible solution. Stop as soon as the denominator bound is met.
private lemma bracket {p Y x y : ℕ} (hy : 0<y) (he : p*y^2+1=x^2)
    (fuel a b c d : ℕ)
    (hdet : b*c=a*d+1) (hl : a*y<b*x) (hr : d*x<c*y)
    (hw : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ b _ d => decide (Y ≤ b+d))
      (fun _ prev a b c d =>
        if (a+c)^2 < p*(b+d)^2 then prev (a+c) (b+d) c d
        else if p*(b+d)^2+1 < (a+c)^2 then prev a b (a+c) (b+d)
        else false) fuel a b c d = true) : Y ≤ y := by
  induction fuel generalizing a b c d with
  | zero =>
    change decide (Y ≤ b+d) = true at hw
    exact (of_decide_eq_true hw).trans (frac_bound hdet hl hr)
  | succ fuel ih =>
    have hden := frac_bound hdet hl hr
    simp only at hw
    split at hw
    next hlo =>
      apply ih (a+c) (b+d) c d (by nlinarith only [hdet]) _ hr hw
      apply lt_from_sq
      rw [mul_pow,mul_pow,← he]
      nlinarith only [Nat.mul_lt_mul_of_pos_right hlo (pow_pos hy 2), Nat.zero_le ((b+d)^2)]
    next =>
      split at hw
      next hhi =>
        apply ih a b (a+c) (b+d) (by nlinarith only [hdet]) hl _ hw
        apply lt_from_sq
        rw [mul_pow,mul_pow,← he]
        nlinarith only [Nat.mul_lt_mul_of_pos_right hhi (pow_pos hy 2),
          Nat.pow_le_pow_left hden 2]
      next => contradiction

private lemma pell_min {d : ℕ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    0 < f d ∧ ∃ x : ℕ, d*(f d)^2+1=x^2 := by
  obtain ⟨unit, _, positive⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show (0 : ℤ) < d by exact_mod_cast hd) (fun h => hns (Int.isSquare_natCast_iff.mp h))
  have hm : 0 < f d ∧ IsSquare (d*(f d)^2+1) := by
    apply Nat.sInf_mem (s := {c : ℕ | 0 < c ∧ IsSquare (d * c^2 + 1)})
    refine ⟨unit.y.toNat, by omega, Int.isSquare_natCast_iff.mp ⟨unit.x, ?_⟩⟩
    push_cast
    rw [Int.toNat_of_nonneg positive.le, ← sq, unit.prop_x, add_comm]
  simpa only [IsSquare, sq] using hm

private theorem seed_lower {p Y : ℕ} (hp : 0 < p) (hns : ¬ IsSquare p) (fuel : ℕ)
    (hw : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ b _ d => decide (Y ≤ b+d))
      (fun _ prev a b c d =>
        if (a+c)^2 < p*(b+d)^2 then prev (a+c) (b+d) c d
        else if p*(b+d)^2+1 < (a+c)^2 then prev a b (a+c) (b+d)
        else false) fuel 0 1 1 0 = true) : Y ≤ f p := by
  obtain ⟨hy,x,he⟩ := pell_min hp hns
  have hx : 0<x := Nat.pos_of_ne_zero (by intro hz; rw [hz] at he; simp at he)
  exact bracket hy he fuel 0 1 1 0 (by decide) (by simpa) (by simpa) hw

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem witness_one : 2^2321 ≤ f 92821 :=
  seed_lower (by decide) (by decide +kernel) 9755 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem witness_two : 2^3266 ≤ f 169789 :=
  seed_lower (by decide) (by decide +kernel) 14335 (by decide +kernel)

private lemma record_witness {s : ℕ} (hs : 100000<s) :
    ∃ n < s, ¬ IsSquare n ∧ 2^430*s^105 ≤ f n := by
  by_cases small : s ≤ 169789
  · have hp : ¬ IsSquare 92821 := by decide +kernel
    refine ⟨92821,by omega,hp,?_⟩
    calc
      2^430*s^105 ≤ 2^430*(2^18)^105 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : s ≤ 2^18) _)
      _ ≤ 2^2321 := by rw [←pow_mul,←pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ _ := witness_one
  by_cases medium : s ≤ 2^27
  · have hp : ¬ IsSquare 169789 := by decide +kernel
    refine ⟨169789,by omega,hp,?_⟩
    calc
      2^430*s^105 ≤ 2^430*(2^27)^105 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left medium _)
      _ ≤ 2^3266 := by rw [←pow_mul,←pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ _ := witness_two
  obtain ⟨n,hn,hns,hf⟩ := large_record (lt_of_not_ge medium)
  exact ⟨n,hn,hns,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by decide : 430 ≤ 465))).trans hf.le⟩

end Estimates

-- This actually rules out the last square premise without needing a smaller solution.
theorem main : H1 → H2 → OMA.R_mse_2161989_R2.H2 := by
  intro height initial p s hp hps h61 _ _ _ _ old hsquare
  exfalso
  by_cases small : s ≤ 100000
  · obtain ⟨t,ht,htn,hmax,hno⟩ := initial s h61 small
    have he : f p = f t := le_antisymm (hmax p hps hp.prime.not_isSquare) (old t ht htn)
    rw [he] at hsquare
    exact hno hsquare
  obtain ⟨n,hn,hns,hbig⟩ := record_witness (lt_of_not_ge small)
  obtain ⟨hy,x,hx⟩ := pell_min hp.pos hp.prime.not_isSquare
  obtain ⟨z,hz⟩ := hsquare
  have lt := shared_bound height hp.pos hps hy hx (z:=z) (by simpa only [sq] using hz)
  exact lt.not_ge (hbig.trans (old n hn hns))

end OMA.R_mse_2161989_R2_H2_R1
