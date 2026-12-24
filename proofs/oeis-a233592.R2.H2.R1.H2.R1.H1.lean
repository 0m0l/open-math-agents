import OMAReductions.R_oeis_a233592_R2_H2_R1_H2_R1

-- Step oeis-a233592.R2.H2.R1.H2.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A233592

/-!
# A rigidity argument for a three-digit Blazys prefix

Set N = 2(a+1)e and L = N + 2a + 1. Write d/N = p/q in lowest
terms. Integrality of the terminal digit alone yields
L² = 1 + q z (L p + q). Take r = L - p q z. Then
r² - 1 = q z (q - p r). If r > 1 the congruence r ≡ 2a+1 modulo q
leaves only the endpoint r = 2a+1, which forces d = 2a.
-/

namespace BlazysTriple

/-- At the endpoint the two strict inequalities differ by less than
one integer unit after division by r. -/
private theorem endpoint {p q r z w : ℕ}
    (hr : 1 < r) (qw : q = p*r+w) (hw : 0 < w) (wp : w ≤ p)
    (eq : r^2 = q*z*w+1) : p*p*z+1 = r := by
  have hi : p*z*w < r := by
    by_contra! h
    have : r*r ≤ r*(p*z*w) := Nat.mul_le_mul_left r h
    nlinarith only [eq,this,Nat.mul_le_mul_right (z*w) (show p*r ≤ q by omega)]
  have lo : r ≤ p*z*w+1 := by
    have : q ≤ p*(r+1) := by nlinarith
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r+1 by omega)
    nlinarith only [eq,Nat.mul_le_mul_right (z*w) this]
  have same : q = p*(r+1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < z*w by
      by_contra! bad
      have zero : z*w=0 := by omega
      rw [mul_assoc,zero] at eq
      nlinarith)
    have h : p*z*w+1 = r := by omega
    nlinarith only [eq,congrArg (· * (r+1)) h]
  have : w=p := by nlinarith only [qw,same]
  subst w
  rw [mul_right_comm]
  omega

private theorem small_product {a p q r : ℕ} (hs : q+r ≤ 2*a+1)
    (pr : p*r < q) (hr : 1 < r) : p*r^2 ≤ 2*a*a := by
  calc
    _ = p*r*r := by ring
    _ ≤ q*r := Nat.mul_le_mul_right r pr.le
    _ ≤ _ := by
      by_cases h : r ≤ a
      · exact Nat.mul_le_mul (by omega) h
      · rw [mul_comm q]
        exact Nat.mul_le_mul (by omega) (by omega)

set_option maxHeartbeats 600000 in
private theorem rigidity {a e d N L p q g z : ℕ}
    (ae : a ≤ e) (ed : e ≤ d) (ad : 2*a < d)
    (Ndef : N = 2*(a+1)*e) (Ldef : L=N+2*a+1)
    (qp : 0 < q) (gp : 0 < g) (zp : 0 < z)
    (ddef : d=g*p) (split : N=g*q)
    (eq : L^2 = q*z*(L*p+q)+1) : d=N := by
  have limit : q ≤ p*(2*a+2) := by
    apply Nat.le_of_mul_le_mul_left _ gp
    nlinarith only [split,Ndef,congrArg (· * (2*a+2)) ddef,
      Nat.mul_le_mul_right (2*a+2) ed]
  have lt : p*q*z < L := by
    by_contra! bad
    nlinarith only [Nat.mul_le_mul_right L bad,eq,Nat.zero_le (q*z*q)]
  obtain ⟨r,E⟩ := Nat.exists_eq_add_of_le lt.le
  have rp : 0 < r := by omega
  have rel : r^2 + q*z*(p*r) = q*z*q+1 := by
    rw [E] at eq
    linear_combination eq
  by_cases one : r=1
  · rw [one] at rel
    have : p=q := Nat.eq_of_mul_eq_mul_left (show 0 < q*z by positivity) (by
      nlinarith only [rel])
    rw [ddef,split,this]
  have hr : 1 < r := by omega
  have pr : p*r < q := by
    by_contra! bad
    nlinarith only [hr,rel,Nat.mul_le_mul_left (q*z) bad]
  obtain ⟨w,qw⟩ := Nat.exists_eq_add_of_le pr.le
  have hw : 0 < w := by omega
  have key : r^2 = q*z*w+1 := by
    linear_combination rel + q*z*qw
  have rle : r ≤ 2*a+1 := by
    have : r < 2*a+2 := Nat.lt_of_mul_lt_mul_left (pr.trans_le limit)
    omega
  rcases rle.eq_or_lt with edge|less
  · have wp : w ≤ p := by nlinarith only [qw,limit,congrArg (p * ·) edge]
    have value := endpoint hr qw hw wp key
    have unit : g = p*z := by
      apply Nat.eq_of_mul_eq_mul_right qp
      nlinarith only [split,Ldef,E,edge]
    rw [unit] at ddef
    nlinarith only [edge,value,ddef,ad]
  · have hs : q+r ≤ 2*a+1 := by
      have : g < p*z := by
        apply Nat.lt_of_mul_lt_mul_right (a:=q)
        nlinarith only [split,Ldef,E,less]
      nlinarith only [Nat.mul_le_mul_right q (show g+1 ≤ p*z by omega),split,Ldef,E]
    have upper := small_product hs pr hr
    have lower : N < p*r^2 := by
      have m : q*z ≤ q*z*w := Nat.le_mul_of_pos_right _ hw
      nlinarith only [Ldef,E,less,Nat.mul_le_mul_left p m,congrArg (p * ·) key]
    nlinarith only [Ndef,lower,upper,Nat.mul_le_mul_left (2*a+2) ae,Nat.zero_le a]

/-- The argument does not require the terminal digit to be even. -/
theorem forcedDigit {a e d N L x : ℕ}
    (ap : 0 < a) (ae : a ≤ e) (ed : e ≤ d) (ad : 2*a < d)
    (Ndef : N = 2*(a+1)*e) (Ldef : L=N+2*a+1) (xp : 0 < x)
    (eq : N*(L*d+N)*x + d^2 = L^2*d^2) : d=N := by
  let g := d.gcd N
  let p := d/g
  let q := N/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have np : 0 < N := by
    rw [Ndef]
    have : 0 < e := by omega
    positivity
  have d' : d=g*p := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d N)).symm
  have n' : N=g*q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d N)).symm
  have pp : 0 < p := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at d';omega
  have qp : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at n';omega
  have cp : p.Coprime q := Nat.coprime_div_gcd_div_gcd gp
  have cleared : q*(L*p+q)*x + p^2 = L^2*p^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g^2 by positivity)
    rw [d',n'] at eq
    linear_combination eq
  have dv : p^2 ∣ x := by
    apply ((cp.mul_right ((Nat.coprime_mul_right_add_right p q L).mpr cp)).pow_left 2).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_left (dvd_refl (p^2))).mp
    rw [cleared]
    exact dvd_mul_left _ _
  obtain ⟨z,hz⟩ := dv
  have zp : 0 < z := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hz;omega
  refine rigidity ae ed ad Ndef Ldef qp gp zp d' n' ?_
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p^2 by positivity)
  rw [hz] at cleared
  linear_combination -cleared

end BlazysTriple

theorem OMA.solution : OMA.R_oeis_a233592_R2_H2_R1_H2_R1.H1 := by
  intro a e d ap ae ed ad ne U hh
  obtain ⟨h,lt,eq⟩ := hh
  exfalso
  apply ne
  apply BlazysTriple.forcedDigit (L:=2*U+1) (x:=2*h) ap ae ed ad rfl (by unfold U;ring) (by omega)
  unfold U at eq ⊢
  linear_combination 4*(a+1)*eq
