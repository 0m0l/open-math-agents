import OMAReductions.R_oeis_a373611_R2

-- Credit: @qtyan0721
-- Source: https://oeis.org/A373611
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/130611
-- Related critical-class work by @gabrielmontufar: https://github.com/lefttosolve2/open-math-agents/pull/207415

/-!
Simultaneous necessary conditions on an exception to practical + nonagonal.

First, write D = 56*n+25. For every d (not necessarily prime) with
d*d >= 28 and 14*d^4 <= n, d*d cannot divide D. A critical index
modulo d gives gain d^2. A dyadic lift makes the remaining cofactor small.
The proof works for any odd polygonal order p+2, p >= 5.

Second, for every b in the stated range the critical dyadic annulus for
m = 2^a * 7^b forces a short index and a quotient e*t, where e <= 5
and t is prime and larger than 2*m*e. For distinct b these indices are
distinct, since the exact seven-adic order of the difference is b.
This condition grows with n. No probabilistic assumptions are made.

Third, at EVERY nonnegative index and all m = 2^a * 7^b with 2^a >= 4 and
n - P(k) = m*q > 0 and q <= (2*m)^3 the quotient must be e*t*u,
where t is prime, u is 1 or prime, and each prime exceeds sigma(m*e)+1 and 2*m*e.
Below the cubic threshold q <= (2*m)^2 only one prime is possible.
This also tests odd indices and non-minimal lifts.

H1 isolates the case with two simple roots mod 3, amenable to a joint
short-root covering as in the accepted 17-gonal proof by @wzwzwz9394 (PR #275964).
The proof here uses the practical number API of @jh005479-sudo in R2.
Written with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a373611_R2_H3_R2
open OMA.S_oeis_a373611

private theorem twist (p : Nat) (hp : 0 < p) (ho : p % 2 = 1) (k y : Nat) :
    ∃ t < p, 2^k*t % p = y % p := by
  induction k generalizing y with
  | zero =>
    refine ⟨y%p,Nat.mod_lt _ hp,?_⟩
    rw [Nat.pow_zero,Nat.one_mul,Nat.mod_mod]
  | succ k ih =>
    obtain ⟨z,hz⟩ : ∃ z, 2*z % p = y%p := by
      by_cases h : y%2 = 0
      · refine ⟨y/2,?_⟩
        rw [show 2*(y/2) = y by omega]
      · refine ⟨(y+p)/2,?_⟩
        rw [show 2*((y+p)/2) = y+p by omega, Nat.add_mod_right]
    obtain ⟨t,ht,he⟩ := ih z
    refine ⟨t,ht,?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc,
      ← Nat.mul_mod_mod,he,Nat.mul_mod_mod,hz]

private theorem lift (p m k r z : Nat) (hp : 0 < p) (ho : p % 2 = 1)
    (hm : 0 < m) (he : z%m = r%m) :
    ∃ t < p, (r + m*2^k*t) % (m*p) = z % (m*p) := by
  obtain ⟨t,ht,htw⟩ := twist p hp ho k (p - r/m%p + z/m)
  refine ⟨t,ht,?_⟩
  have hr := Nat.mod_lt (r/m) hp
  have hh : (r/m + 2^k*t)%p = z/m%p := by
    rw [Nat.add_mod,htw,Nat.add_mod_mod,← Nat.add_assoc,
      show r/m%p + (p-r/m%p) = p by omega, Nat.add_mod_left]
  rw [Nat.mul_assoc m, Nat.mod_mul, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hm,hh, Nat.mod_mul (x:=z),he]

private theorem F_eq (p x : Nat) (hp : 5 ≤ p) :
    (x * (2*p*x - (p-2))) + p*x = x*(2*p*x)+2*x := by
  by_cases hx : x = 0
  · simp [hx]
  have h : p ≤ 2*p*x := by
    have := Nat.le_mul_of_pos_right p (show 0 < x by omega)
    rw [Nat.mul_assoc]
    omega
  have e : 2*p*x-(p-2)+p=2*p*x+2 := by omega
  rw [Nat.mul_comm p x, ← Nat.mul_add, e, Nat.mul_add,Nat.mul_comm x 2]

private theorem F_step (p j m t : Nat) (hp : 5 ≤ p) (hm : 0 < m) :
    ∃ c, ((j+m*t) * (2*p*(j+m*t) - (p-2))) = (j * (2*p*j - (p-2))) + m*(c*t) ∧ c%p=2 ∧ c%2=p%2 := by
  let z := 2*j + m*t - 1
  refine ⟨2*p*z+p+2, ?_, ?_, ?_⟩
  · by_cases ht : t=0
    · simp [ht]
    have he : 2*j + m*t = z+1 := by
      have := Nat.mul_pos hm (show 0 < t by omega)
      unfold z
      omega
    have e1 := F_eq p (j+m*t) hp
    have e2 := F_eq p j hp
    have e3 : (j+m*t)*(2*p*(j+m*t))+2*(j+m*t) =
        j*(2*p*j)+2*j + m*t*(2*p*(2*j+m*t)+2) := by grind only
    rw [he] at e3
    have e4 : m*t*(2*p*(z+1)+2) = m*((2*p*z+p+2)*t)+p*(m*t) := by grind only
    rw [e4] at e3
    rw [Nat.mul_add p j] at e1
    omega
  · rw [Nat.mul_comm 2 p, Nat.mul_assoc, Nat.add_assoc, Nat.mul_add_mod,
      Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.add_mod_right,Nat.mul_assoc,Nat.mul_add_mod]

private theorem root_step (p q m r j : Nat) (hp : 5 ≤ p) (ho : p%2=1)
    (hm : 0 < m) (hj : j < m) (he : (j * (2*p*j - (p-2)))%m = r%m) (hq : q = 2 ∨ q = p) :
    ∃ x < m*q, (x * (2*p*x - (p-2))) % (m*q) = r % (m*q) := by
  have hq0 : 0 < q := by omega
  let y := q - (j * (2*p*j - (p-2)))/m%q + r/m
  obtain ⟨t,ht,htw⟩ : ∃ t < q, ∀ c : Nat, c%p=2 → c%2=p%2 → c*t%q=y%q := by
    rcases hq with rfl|rfl
    · refine ⟨y%2,Nat.mod_lt _ (by decide),?_⟩
      intro c _ hc
      rw [Nat.mul_mod,hc,ho,Nat.one_mul,Nat.mod_mod,Nat.mod_mod]
    · obtain ⟨t,ht,htw⟩ := twist _ (by omega) ho 1 y
      refine ⟨t,ht,?_⟩
      intro c hc _
      rw [Nat.mul_mod,hc,Nat.mul_mod_mod]
      exact htw
  obtain ⟨c,hc,hcp,hc2⟩ := F_step p j m t hp hm
  refine ⟨j+m*t,?_,?_⟩
  · have := Nat.mul_le_mul_left m ht
    rw [Nat.mul_succ] at this
    omega
  · have hh : ((j * (2*p*j - (p-2)))/m + c*t)%q = r/m%q := by
      have hr := Nat.mod_lt ((j * (2*p*j - (p-2)))/m) hq0
      rw [Nat.add_mod,htw c hcp hc2,Nat.add_mod_mod]
      unfold y
      rw [← Nat.add_assoc,show (j * (2*p*j - (p-2)))/m%q + (q-(j * (2*p*j - (p-2)))/m%q) = q by omega,Nat.add_mod_left]
    rw [hc,Nat.mod_mul,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hm,hh,
      Nat.mod_mul (x:=r),he]

private theorem roots (p a b r : Nat) (hp : 5 ≤ p) (ho : p%2=1) :
    ∃ j < 2^a*p^b, (j * (2*p*j - (p-2))) % (2^a*p^b) = r % (2^a*p^b) := by
  induction b with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    induction a with
    | zero => exact ⟨0,by decide,by simp [Nat.mod_one]⟩
    | succ a ih =>
      obtain ⟨j,hj,he⟩ := ih
      rw [Nat.pow_succ]
      exact root_step p 2 _ r j hp ho (by omega) hj he (.inl rfl)
  | succ b ih =>
    obtain ⟨j,hj,he⟩ := ih
    rw [Nat.pow_succ,←Nat.mul_assoc]
    exact root_step p p _ r j hp ho (by omega) hj he (.inr rfl)

-- For odd p write h = p-2 and choose r h + 1 = 4 p c.
private theorem disc_inv {p h r c n : Nat} (hr : r*h+1 = 4*p*c) (hc : 0 < c) :
    (8*p*n+h*h)*(r*r) = 8*p*(n*r*r+c*(2*p*c-1))+1 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (fun hp0 => by simp [hp0] at hr)
  have he : 2*p*c-1+1=2*p*c := Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by decide) hp) hc)
  have e : (r*h+1)*(r*h+1)= (4*p*c)*(4*p*c) := by rw [hr]
  have e' := congrArg (fun z => 8*p*(c*z)) he
  grind only

private theorem disc_root {p h r c n d : Nat} (hr : r*h+1 = 4*p*c) (hc : 0 < c)
    (hd : d*d ∣ 8*p*n+h*h) :
    Nat.Coprime (d*d) (8*p) ∧
    ∃ x : Nat, (4*p*x)%d=h%d := by
  constructor
  · let g := Nat.gcd (d*d) (8*p)
    have l : g ∣ 8*p*n+h*h := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd
    have h1 := Nat.dvd_trans l (Nat.dvd_mul_right (8*p*n+h*h) (r*r))
    rw [disc_inv hr hc] at h1
    have h2 : g ∣ 8*p*(n*r*r+c*(2*p*c-1)) :=
      Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right _ _)
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right h2).mpr h1)
  · refine ⟨2*n*r+c*h,?_⟩
    have e : 4*p*(2*n*r+c*h) = h + (8*p*n+h*h)*r := by
      have e' := congrArg (fun x => x*h) hr
      grind only
    rw [e]
    obtain ⟨v, hv⟩ := hd
    rw [hv,Nat.mul_assoc d d,Nat.mul_assoc d,Nat.add_mul_mod_self_left]

private theorem square_gain {p h n d j : Nat} (hp : 5 ≤ p) (eh : p = h+2)
    (hd : d*d ∣ 8*p*n+h*h) (he : (4*p*j)%d=h%d)
    (cop : Nat.Coprime (d*d) (8*p)) (hj : (j * (2*p*j - (p-2))) ≤ n) :
    d*d ∣ n - (j * (2*p*j - (p-2))) := by
  have e1 : 8*p*n+h*h+2*h*(4*p*j) =
      8*p*(n-(j * (2*p*j - (p-2)))) + h*h+(4*p*j)*(4*p*j) := by
    have hF : (j * (2*p*j - (p-2))) + h*j = j*(2*p*j) := by
      have hf := F_eq p j hp
      rw [eh,Nat.add_mul h 2] at hf
      rw [eh]
      omega
    have e := Nat.sub_add_cancel hj
    have e' := congrArg (fun x => 8*p*x) hF
    have e'' := congrArg (fun x => 8*p*x) e
    grind only
  have e2 : ∃ u, h*h+(4*p*j)*(4*p*j) = 2*h*(4*p*j)+d*d*u := by
    have h1 := Nat.mod_add_div (4*p*j) d
    have h2 := Nat.mod_add_div h d
    rw [he] at h1
    generalize 4*p*j = z at *
    rcases Nat.le_total (h/d) (z/d) with h3|h3
    · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le h3
      have ez : z = h+d*w := by rw [hw,Nat.mul_add] at h1; omega
      exact ⟨w*w,by rw [ez]; grind only⟩
    · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le h3
      have ez : h = z+d*w := by rw [hw,Nat.mul_add] at h2; omega
      exact ⟨w*w,by rw [ez]; grind only⟩
  obtain ⟨u,hu⟩ := e2
  rw [Nat.add_assoc (8*p*(n-(j * (2*p*j - (p-2))))),hu] at e1
  apply cop.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (d*d) u)).mpr
  rwa [show 8*p*(n-(j * (2*p*j - (p-2))))+d*d*u=8*p*n+h*h by omega]

private theorem modDiff {n z m : Nat} (le : z ≤ n) : m ∣ n-z ↔ n%m=z%m := by
  constructor
  · rintro ⟨t,ht⟩
    rw [show n=z+m*t by omega,Nat.add_mul_mod_self_left]
  · intro he
    have h1 := Nat.mod_add_div n m
    have h2 := Nat.mod_add_div z m
    rw [he] at h1
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right m (z/m))).mpr
    rw [show n-z+m*(z/m)=m*(n/m) by omega]
    exact Nat.dvd_mul_right _ _

private theorem success' (p d m n j : Nat) (hm : 0 < m) (hp : 0 < d) (hp0 : 0 < p)
    (lo : m*(2*p*m) ≤ n) (hi : n ≤ (m*d)*(2*(m*d)))
    (hj : j < m) (he : n % (m*d) = (j * (2*p*j - (p-2))) % (m*d)) :
    ∃ q : Nat, 0<q ∧ q ≤ 2*(m*d) ∧ m*d*q + (j * (2*p*j - (p-2))) = n := by
  have cl : (j * (2*p*j - (p-2))) < n := by
    have h0 : 0 < 2*p*m := Nat.mul_pos (Nat.mul_pos (by decide) hp0) hm
    have h1 : (j * (2*p*j - (p-2))) ≤ j * (2*p*m) :=
      Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le _ _)
        (Nat.mul_le_mul_left _ (Nat.le_of_lt hj)))
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hj h0)) lo
  let q := n/(m*d) - (j * (2*p*j - (p-2)))/(m*d)
  have hn := Nat.mod_add_div n (m*d)
  have hf := Nat.mod_add_div ((j * (2*p*j - (p-2)))) (m*d)
  rw [he] at hn
  have eq : (m*d)*q + (j * (2*p*j - (p-2))) = n := by
    unfold q
    rw [Nat.mul_sub]
    omega
  have hq : 0 < q := by
    apply Classical.byContradiction
    intro hc
    have hqz : q = 0 := by omega
    rw [hqz,Nat.mul_zero] at eq
    omega
  have hq' : q ≤ 2*(m*d) :=
    Nat.le_of_mul_le_mul_left (by omega : (m*d)*q ≤ (m*d)*(2*(m*d))) (Nat.mul_pos hm hp)
  exact ⟨q,hq,hq',eq⟩

private theorem sqBand {p h r c d a n : Nat}
    (hp : 5 ≤ p) (ho : p%2=1) (eh : p=h+2)
    (hr : r*h+1=4*p*c) (hc : 0<c)
    (hd : d*d ∣ 8*p*n+h*h) (hd0 : 0<d) (hod : d%2=1)
    (lo : (2^a*d)*(2*p*(2^a*d)) ≤ n)
    (hi : n ≤ (2^a*d*d)*(2*(2^a*d*d))) :
    ∃ j q : Nat, 0<q ∧ q ≤ 2*(2^a*d*d) ∧ 2^a*d*d*q + (j * (2*p*j - (p-2))) = n := by
  obtain ⟨cop,x,hx⟩ := disc_root hr hc hd
  obtain ⟨u,hu,he⟩ := roots p a 0 n hp ho
  rw [Nat.pow_zero,Nat.mul_one] at hu he
  obtain ⟨t,ht,htw⟩ := lift d 1 a u x hd0 hod (by decide) (by rw [Nat.mod_one,Nat.mod_one])
  rw [Nat.one_mul,Nat.one_mul] at htw
  let j := u+2^a*t
  have hj : j < 2^a*d := by
    have hh := Nat.mul_le_mul_left (2^a) ht
    rw [Nat.mul_succ] at hh
    unfold j
    omega
  have ha0 : 0<2^a := Nat.pow_pos (by decide)
  have hm : 0<2^a*d := Nat.mul_pos ha0 hd0
  have hF : (j * (2*p*j - (p-2))) ≤ n := by
    have h1 : (j * (2*p*j - (p-2))) ≤ j*(2*p*(2^a*d)) :=
      Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (Nat.le_of_lt hj)))
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hj)) lo)
  have hcon : (4*p*j)%d=h%d := by
    rw [Nat.mul_mod,show j%d=x%d from htw,← Nat.mul_mod,hx]
  have hd2 := square_gain hp eh hd hcon cop hF
  have ha2 : 2^a ∣ n - (j * (2*p*j - (p-2))) := by
    apply (modDiff hF).mpr
    obtain ⟨z,hz,_⟩ := F_step p u (2^a) t hp ha0
    unfold j
    rw [hz,Nat.add_mul_mod_self_left,he]
  have cop2 : Nat.Coprime 2 d := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hod,Nat.gcd_one_left]
  have htot := ((cop2.mul_right cop2).pow_left a).mul_dvd_of_dvd_of_dvd ha2 hd2
  rw [←Nat.mul_assoc] at htot
  exact ⟨j,success' p d _ _ _ hm hd0 (by omega) lo hi hj ((modDiff hF).mp htot)⟩

private theorem ladder {V n : Nat} (hv : 0 < V) (hvn : V ≤ n) :
    ∃ a : Nat, V * (2^a*2^a) ≤ n ∧ n < 4 * (V * (2^a*2^a)) := by
  have h : ∀ b : Nat, n < V*(2^b*2^b) →
      ∃ a : Nat, V*(2^a*2^a) ≤ n ∧ n < 4*(V*(2^a*2^a)) := by
    intro b
    induction b with
    | zero => simp only [Nat.pow_zero,Nat.mul_one]; omega
    | succ b ih =>
      intro hb
      by_cases e : n < V*(2^b*2^b)
      · exact ih e
      · rw [Nat.pow_succ,show V*(2^b*2*(2^b*2))=4*(V*(2^b*2^b)) by grind only] at hb
        exact ⟨b,by omega,hb⟩
  exact h n (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2)))
       (Nat.le_mul_of_pos_left _ hv)))

private theorem inverse_param {p h : Nat} (hp : 5 ≤ p) (ho : p%2=1) (eh : p=h+2) :
    ∃ r c : Nat, r*h+1 = 4*p*c ∧ 0<c := by
  obtain ⟨c,_,hc⟩ := twist h (by omega) (by omega) 3 1
  rw [show (2:Nat)^3=8 by decide,Nat.mod_eq_of_lt (by omega : 1<h)] at hc
  have ht := Nat.mod_add_div (8*c) h
  rw [hc] at ht
  refine ⟨4*c+8*c/h,c,?_,by omega⟩
  rw [eh]; grind only

/-- A uniform elimination of square-divisor classes, including composite d.
    No primality hypothesis is imposed on d or p. -/
private theorem square_family {p n d : Nat} (hp : 5 ≤ p) (ho : p%2=1)
    (hsize : 4*p ≤ d*d)
    (hd : d*d ∣ 8*p*n+(p-2)*(p-2)) (hn : 2*p*(d*d)*(d*d) ≤ n) :
    ∃ a j q : Nat, d ≤ 2*2^a ∧ 0<q ∧ q ≤ 2*(2^a*d*d) ∧ 2^a*d*d*q + (j * (2*p*j - (p-2))) = n := by
  have hd0 : 0<d := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.mul_zero] at hsize; omega)
  have hd2 : 0<d*d := Nat.mul_pos hd0 hd0
  have hod : d%2=1 := by
    obtain ⟨z,hz⟩ := hd
    have e := congrArg (·%2) hz
    simp only [Nat.add_mod,Nat.mul_mod,show (8:Nat)%2=0 by decide,
      show (p-2)%2=1 by omega, Nat.zero_mul,Nat.zero_add,Nat.one_mul,Nat.mod_mod] at e
    rcases Nat.mod_two_eq_zero_or_one d with ee|ee
    · rw [ee] at e; simp at e
    · exact ee
  have hV : 0<2*p*(d*d) := Nat.mul_pos (by omega) hd2
  obtain ⟨a,lo,hi⟩ := ladder hV (Nat.le_trans (Nat.le_mul_of_pos_right _ hd2) hn)
  have ha : d ≤ 2*2^a := by
    have hh := Nat.lt_of_le_of_lt hn hi
    rw [show 4*(2*p*(d*d)*(2^a*2^a)) = 2*p*(d*d)*(2*2^a*(2*2^a)) by grind only] at hh
    have hu := Nat.lt_of_mul_lt_mul_left hh
    apply Classical.byContradiction
    intro h
    have hw := Nat.mul_le_mul (show 2*2^a ≤ d by omega) (show 2*2^a ≤ d by omega)
    omega
  obtain ⟨r,c,hr,hc⟩ := inverse_param (h:=p-2) hp ho (by omega)
  refine ⟨a,?_⟩
  suffices ex : ∃ j q : Nat, 0<q ∧ q ≤ 2*(2^a*d*d) ∧ 2^a*d*d*q + (j * (2*p*j - (p-2))) = n by
    obtain ⟨j,q,hq⟩ := ex
    exact ⟨j,q,ha,hq⟩
  apply sqBand hp ho (by omega : p=p-2+2) hr hc hd hd0 hod
  · rwa [show 2^a*d*(2*p*(2^a*d)) = 2*p*(d*d)*(2^a*2^a) by grind only]
  · apply Nat.le_trans (Nat.le_of_lt hi)
    have bound := Nat.mul_le_mul_left (2*(2^a*2^a)*(d*d)) hsize
    rw [show 4*(2*p*(d*d)*(2^a*2^a))=2*(2^a*2^a)*(d*d)*(4*p) by grind only,
        show 2^a*d*d*(2*(2^a*d*d))=2*(2^a*2^a)*(d*d)*(d*d) by grind only]
    exact bound

private theorem largest_small (q B : Nat) (hB : 0<B) :
    ∃ e, 0<e ∧ e≤B ∧ e ∣ q ∧ ∀ f, f≤B → f ∣ q → f≤e := by
  induction B with
  | zero => omega
  | succ B ih =>
    by_cases hd : B+1 ∣ q
    · exact ⟨B+1,by omega,by omega,hd,fun _ h _ => h⟩
    have hb : 0<B := by
      by_cases h : B=0
      · rw [h] at hd
        exact False.elim (hd (Nat.one_dvd q))
      · omega
    obtain ⟨e,he,h1,h2,h3⟩ := ih hb
    refine ⟨e,he,by omega,h2,?_⟩
    intro f hf hq
    have : f ≠ B+1 := fun h => hd (h ▸ hq)
    exact h3 f (by omega) hq

-- Any failure of a short two-step product certificate forces a large prime.
private theorem forced_prime {p C m q : Nat}
    (hm : 0 < m) (hC : 4*p≤(C+1)*(C+1))
    (hsize : 2*p*C ≤ m) (hcap : q ≤ 8*p*m)
    (bad : ∀ e t : Nat, e*t=q → 0<e → e≤2*m → 2*(m*e)<t) :
    ∃ e t : Nat, 0<e ∧ e≤C ∧ e*t=q ∧ 2*(m*e)<t ∧ 1<t ∧
      ∀ a b : Nat, a*b=t → a=1 ∨ b=1 := by
  obtain ⟨e,he,hsmall,⟨t,het⟩,maxi⟩ := largest_small q (2*m) (by omega)
  have hbig := bad e t het.symm he hsmall
  have hbound : e ≤ C := by
    apply Classical.byContradiction
    intro h
    have ge : C+1 ≤ e := by omega
    have h' := Nat.mul_le_mul_left (2*m) (Nat.le_trans hC (Nat.mul_le_mul ge ge))
    rw [show 2*m*(4*p)=8*p*m by grind only,show 2*m*(e*e)=e*(2*(m*e)) by grind only] at h'
    have := Nat.mul_lt_mul_of_pos_left hbig he
    omega
  have ht : 1<t := by have := Nat.mul_pos hm he; omega
  refine ⟨e,t,he,hbound,het.symm,hbig,ht,?_⟩
  have hdiv : ∀ a b : Nat, a*b=t → a≤b → a=1 := by
    intro a b hab hab'
    have ha : 0<a := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.zero_mul] at hab;omega)
    have hsm : e*a ≤ 2*m := by
      have h1 := Nat.mul_le_mul_left (e*a) (Nat.mul_le_mul_left e hab')
      rw [show e*a*(e*b)=e*(e*(a*b)) by grind only,hab,←het] at h1
      have h2 := Nat.mul_le_mul_left e hcap
      rw [show e*(8*p*m)=(2*p*e)*(4*m) by grind only] at h2
      have h3 := Nat.mul_le_mul_right (4*m) (Nat.le_trans (Nat.mul_le_mul_left (2*p) hbound) hsize)
      rw [show m*(4*m)=2*m*(2*m) by grind only] at h3
      by_cases hl : e*a ≤ 2*m
      · exact hl
      have he' : 2*m < e*a := by omega
      have := Nat.mul_lt_mul_of_lt_of_lt he' he'
      omega
    have he' := maxi (e*a) hsm ⟨b, by rw [Nat.mul_assoc,hab,←het]⟩
    have h1 := Nat.le_of_mul_le_mul_left (show e*a ≤ e*1 by omega) he
    omega
  intro a b hab
  rcases Nat.le_total a b with h|h
  · exact .inl (hdiv a b hab h)
  · exact .inr (hdiv b a (by rw [Nat.mul_comm,hab]) h)

/-- In the critical annulus for EACH exponent b, lack of a two-factor
extension forces a cofactor equal to a prime times at most five. -/
private theorem obstruction9 {n b : Nat} (hn : 325808 < n)
    (large : 14*((7*7^b)*(7*7^b)) ≤ n)
    (bad : ∀ a j e t : Nat, 4 ≤ 2^a → 0<e → e≤2*(2^a*7^b) → 0<t →
      2^a*7^b*(e*t) + j*(14*j-5) = n → 2*(2^a*7^b*e)<t) :
    ∃ a j e t : Nat, 4 ≤ 2^a ∧ 70 ≤ 2^a*7^b ∧ j < 2^a*7^b ∧
      14*((2^a*7^b)*(2^a*7^b)) ≤ n ∧ n < 56*((2^a*7^b)*(2^a*7^b)) ∧
      2^a*7^b*(e*t) + j*(14*j-5) = n ∧ 0<e ∧ e≤5 ∧
      2*(2^a*7^b*e)<t ∧ 1<t ∧ ∀ u v : Nat, u*v=t → u=1 ∨ v=1 := by
  have h7 : 0<7^b := Nat.pow_pos (by decide)
  have h77 := Nat.mul_pos h7 h7
  have small : 14*(7^b*7^b) ≤ n := by
    rw [show 14*((7*7^b)*(7*7^b)) = 686*(7^b*7^b) by grind only] at large
    omega
  obtain ⟨a,lo,hi⟩ := ladder (Nat.mul_pos (by decide : 0<14) h77) small
  let m := 2^a*7^b
  rw [show 14*(7^b*7^b)*(2^a*2^a)=14*(m*m) by unfold m; grind only] at lo hi
  have high : n < 56*(m*m) := by omega
  have hm : 70 ≤ m := by
    apply Classical.byContradiction
    intro h
    have := Nat.mul_le_mul (show m ≤ 69 by omega) (show m ≤ 69 by omega)
    omega
  have ha : 4 ≤ 2^a := by
    apply Classical.byContradiction
    intro h
    have h1 : m ≤ 3*7^b := Nat.mul_le_mul_right _ (by omega : 2^a ≤ 3)
    have h2 := Nat.mul_le_mul h1 h1
    rw [show 3*7^b*(3*7^b) = 9*(7^b*7^b) by grind only] at h2
    rw [show 14*((7*7^b)*(7*7^b)) = 686*(7^b*7^b) by grind only] at large
    omega
  obtain ⟨j,hj,he⟩ := roots 7 a b n (by decide) (by decide)
  change j < m at hj
  change (j*(14*j-5))%m=n%m at he
  have lt : j*(14*j-5) < n := by
    have h1 := Nat.mul_le_mul_left j (show 14*j-5≤14*m by omega)
    have h2 := Nat.mul_lt_mul_of_pos_right hj (show 0<14*m by omega)
    rw [show m*(14*m)=14*(m*m) by grind only] at h2
    omega
  obtain ⟨q,hq⟩ := (modDiff (Nat.le_of_lt lt)).mpr he.symm
  have eq : m*q+j*(14*j-5)=n := by omega
  have mq : 0<q := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at eq;omega)
  have cap : q ≤ 8*7*m := by
    rw [show 56*(m*m)=m*(8*7*m) by grind only] at high
    exact Nat.le_of_mul_le_mul_left (by omega : m*q ≤ m*(8*7*m)) (by omega)
  have gap : ∀ e t : Nat, e*t=q → 0<e → e≤2*m → 2*(m*e)<t := by
    intro e t het ep es
    have ht := Nat.pos_of_ne_zero (show t ≠ 0 from fun h => by rw [h,Nat.mul_zero] at het;omega)
    exact bad a j e t ha ep es ht (by rw [het]; exact eq)
  obtain ⟨e,t,ep,es,et,ht⟩ := forced_prime (p:=7) (C:=5) (by omega : 0 < m) (by decide) hm cap gap
  exact ⟨a,j,e,t,ha,hm,hj,lo,high,by rw [et]; exact eq,ep,es,ht⟩
/-- A subset of the proper divisors with sum m-1, together with m itself,
gives the factor-of-two version of the practical product rule. -/
private theorem grow {m q : Nat} (base : IsPractical m) (qp : 0<q) (qs : q≤2*m) :
    IsPractical (m*q) := by
  obtain ⟨s,hs,he⟩ := base.2 (m-1) (by omega)
  have hm := base.1
  have hnot : m ∉ s := by
    intro hin
    have hle : m ≤ ∑ i ∈ s, i :=
      Finset.single_le_sum (f := fun i : Nat => i) (fun i _ => Nat.zero_le i) hin
    omega
  have hsub : insert m s ⊆ m.divisors := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hin
    · exact Nat.mem_divisors_self _ hm.ne'
    · exact hs hin
  have hle : (∑ i ∈ insert m s, i) ≤ ∑ i ∈ m.divisors, i :=
    Finset.sum_le_sum_of_subset (f := fun i : Nat => i) hsub
  rw [Finset.sum_insert hnot,he] at hle
  exact PracticalNonagonal.practical_mul base qp (by omega)

private theorem seed9 (a b : Nat) (ha : 4≤2^a) : IsPractical (2^a*7^b) := by
  induction b with
  | zero => rw [Nat.pow_zero,Nat.mul_one]; exact PracticalNonagonal.practical_two_pow a
  | succ b ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc]
    have h : 2^a ≤ 2^a*7^b := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact grow ih (by decide) (by omega)

/-- Absorb small factors until all nontrivial divisors of the residual
quotient exceed the product bound at the accumulated practical divisor. -/
private theorem absorb (L : Nat → Nat)
    (push : ∀ s d : Nat, IsPractical s → 0<d → d≤L s → IsPractical (s*d))
    (q m : Nat) (hq : 0<q) (base : IsPractical m)
    (bad : ¬ IsPractical (m*q)) :
    ∃ e r : Nat, 0<e ∧ q=e*r ∧ 1<r ∧
      ∀ a b : Nat, a*b=r → 1<a → max (2*(m*e)) (L (m*e)) < a := by
  induction q using Nat.strongRecOn generalizing m with
  | ind q ih =>
    by_cases h : ∃ a b : Nat, a*b=q ∧ 1<a ∧ a ≤ max (2*m) (L m)
    · obtain ⟨a,b,hab,ha,hsmall⟩ := h
      have hb : 0<b := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz,Nat.mul_zero] at hab
        omega
      have bl : b<q := by
        have := Nat.mul_lt_mul_of_pos_right ha hb
        omega
      have bad' : ¬ IsPractical (m*a*b) := by
        rw [Nat.mul_assoc,hab]
        exact bad
      have pr : IsPractical (m*a) := by
        by_cases hs : a≤2*m
        · exact grow base (by omega) hs
        · exact push m a base (by omega) (by omega)
      obtain ⟨e,r,he,eq,hr,hs⟩ :=
        ih b bl (m*a) hb pr bad'
      refine ⟨a*e,r,Nat.mul_pos (by omega) he,?_,hr,?_⟩
      · rw [Nat.mul_assoc,←eq,hab]
      · rwa [←Nat.mul_assoc m a e]
    · have hq1 : 1<q := by
        by_cases one : q=1
        · rw [one,Nat.mul_one] at bad
          exact False.elim (bad base)
        omega
      refine ⟨1,q,by decide,(Nat.one_mul _).symm,hq1,?_⟩
      intro a b eq ha
      rw [Nat.mul_one]
      exact Nat.lt_of_not_ge (fun hy => h ⟨a,b,eq,ha,hy⟩)

/-- If all nontrivial divisors exceed B and the number is at most
B cubed then any factor in a proper factorization is prime. -/
private theorem end_factor {B r a b : Nat}
    (hs : ∀ c d : Nat, c*d=r → 1<c → B<c)
    (cap : r≤B*B*B) (hab : a*b=r) (ha : 1<a) (hb : 1<b) :
    ∀ u v : Nat, u*v=a → u=1 ∨ v=1 := by
  intro u v huv
  by_cases hu : u=1
  · exact .inl hu
  by_cases hv : v=1
  · exact .inr hv
  have up : 1<u := by
    by_cases hz : u=0
    · rw [hz,Nat.zero_mul] at huv
      omega
    omega
  have vp : 1<v := by
    by_cases hz : v=0
    · rw [hz,Nat.mul_zero] at huv
      omega
    omega
  have ub := hs u (v*b) (by rw [← Nat.mul_assoc,huv,hab]) up
  have vb := hs v (u*b) (by rw [← Nat.mul_assoc,Nat.mul_comm v u,huv,hab]) vp
  have bb := hs b a (by rw [Nat.mul_comm,hab]) hb
  have big := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt ub vb) bb
  rw [huv,hab] at big
  omega

/-- The quartic threshold. Neither the seed nor the index depends on
a preferred lift. Two equal primes are allowed. -/
private theorem quartic (L : Nat → Nat)
    (push : ∀ s d : Nat, IsPractical s → 0<d → d≤L s → IsPractical (s*d))
    (q m : Nat) (hq : 0<q) (base : IsPractical m)
    (cap : q≤(2*m)*(2*m)*(2*m)) (bad : ¬ IsPractical (m*q)) :
    ∃ e t u : Nat, 0<e ∧ q=e*(t*u) ∧ max (2*(m*e)) (L (m*e)) < t ∧ 1<t ∧
      (∀ a b : Nat, a*b=t → a=1 ∨ b=1) ∧
      (u=1 ∨ (max (2*(m*e)) (L (m*e)) < u ∧ 1<u ∧ ∀ a b : Nat, a*b=u → a=1 ∨ b=1)) := by
  obtain ⟨e,r,he,eq,hr,hs⟩ := absorb L push q m hq base bad
  have inc : 2*m ≤ max (2*(m*e)) (L (m*e)) :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right m he)) (Nat.le_max_left _ _)
  have rq : r≤q := by rw [eq]; exact Nat.le_mul_of_pos_left r he
  have cr := Nat.le_trans (Nat.le_trans rq cap) (Nat.mul_le_mul (Nat.mul_le_mul inc inc) inc)
  by_cases split : ∃ a b : Nat, a*b=r ∧ 1<a ∧ 1<b
  · obtain ⟨a,b,hab,ha,hb⟩ := split
    have hba : b*a=r := by rw [Nat.mul_comm,hab]
    exact ⟨e,a,b,he,by rw [hab,eq],hs a b hab ha,ha,end_factor hs cr hab ha hb,
      .inr ⟨hs b a hba hb,hb,end_factor hs cr hba hb ha⟩⟩
  refine ⟨e,r,1,he,by rw [Nat.mul_one,eq],hs r 1 (Nat.mul_one _) hr,hr,?_,.inl rfl⟩
  intro a b hab
  have ha : a≠0 := by intro hz; rw [hz,Nat.zero_mul] at hab; omega
  have hb : b≠0 := by intro hz; rw [hz,Nat.mul_zero] at hab; omega
  by_cases one : a=1
  · exact .inl one
  by_cases other : b=1
  · exact .inr other
  exact False.elim (split ⟨a,b,hab,by omega,by omega⟩)

private theorem elim_square {n d : Nat} (hs : 28≤d*d)
    (hd : d*d ∣ 56*n+25) (hl : 14*(d*d)*(d*d)≤n) : IsRepresentable n := by
  obtain ⟨a,j,q,hda,qp,qs,eq⟩ :=
    square_family (p:=7) (n:=n) (d:=d) (by decide) (by decide) hs hd hl
  have dp : 0<d := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at hs;omega)
  have h1 := grow (PracticalNonagonal.practical_two_pow a) dp hda
  have h2 := grow h1 dp (Nat.le_trans hda (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ dp)))
  refine ⟨_,2*j,grow h2 qp qs,?_⟩
  rw [PracticalNonagonal.even_index]
  exact eq

/-- The branch with two simple roots modulo 3. -/
def H1 : Prop :=
  ∀ n : Nat, 325808 < n → n%15≠6 → n%15≠9 → n%3=0 → IsRepresentable n

/-- Remaining n have no medium square divisor of the discriminant.
Every critical scale forces a prime. All indices are subject to the
quartic factorization restriction, including odd ones. -/
def H2 : Prop :=
  ∀ n : Nat, 325808 < n → n%3≠0 →
    (∀ d : Nat, 28≤d*d → 14*(d*d)*(d*d)≤n → ¬ d*d ∣ 56*n+25) →
    (∀ b : Nat, 14*((7*7^b)*(7*7^b)) ≤ n →
      ∃ a j e t : Nat, 4 ≤ 2^a ∧ 70 ≤ 2^a*7^b ∧ j < 2^a*7^b ∧
        14*((2^a*7^b)*(2^a*7^b)) ≤ n ∧ n < 56*((2^a*7^b)*(2^a*7^b)) ∧
        2^a*7^b*(e*t) + j*(14*j-5) = n ∧ 0<e ∧ e≤5 ∧
        2*(2^a*7^b*e)<t ∧ 1<t ∧ ∀ u v : Nat, u*v=t → u=1 ∨ v=1) →
    (∀ k a b q : Nat, 4≤2^a →
      let m := 2^a*7^b
      0<q → m*q+polygonal k=n →
      q≤(2*m)*(2*m)*(2*m) →
      ∃ e t u : Nat, 0<e ∧ q=e*(t*u) ∧ max (2*(m*e)) ((∑ d ∈ (m*e).divisors, d) + 1) < t ∧ 1<t ∧
        (∀ a b : Nat, a*b=t → a=1 ∨ b=1) ∧
        (u=1 ∨ (max (2*(m*e)) ((∑ d ∈ (m*e).divisors, d) + 1) < u ∧ 1<u ∧ ∀ a b : Nat, a*b=u → a=1 ∨ b=1))) →
    IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a373611_R2.H3 := by
  intro split rest n hn h6 h9
  by_cases h : n%3=0
  · exact split n hn h6 h9 h
  apply Classical.byContradiction
  intro bad
  apply bad
  apply rest n hn h
  · intro d hs hl hd
    exact bad (elim_square hs hd hl)
  · intro b large
    apply obstruction9 hn large
    intro a j e t ha ep es tp eq
    apply Nat.lt_of_not_ge
    intro ts
    apply bad
    refine ⟨_,2*j,grow (grow (seed9 a b ha) ep es) tp ts,?_⟩
    rw [PracticalNonagonal.even_index,Nat.mul_assoc (2^a*7^b) e t]
    exact eq
  · intro k a b q ha m hq eq cap
    exact quartic (fun x => (∑ d ∈ x.divisors, d) + 1)
      (fun _ _ hv hd hsmall => PracticalNonagonal.practical_mul hv hd hsmall)
      q m hq (seed9 a b ha) cap (fun pr => bad ⟨m*q,k,pr,eq⟩)

end OMA.R_oeis_a373611_R2_H3_R2
