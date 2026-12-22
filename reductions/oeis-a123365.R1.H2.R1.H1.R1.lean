import OMAReductions.R_oeis_a123365_R1_H2_R1

/- Reduce the mixed cubic-residue equation for two inert prime factors to
44 exponent pairs. The prime bases still range over an infinite set. -/

namespace OMA.CubeGap

/-- The difference from the limiting coefficient is periodic in the exponent;
its value in each of the three residue classes follows from the first three
cube counts. -/
theorem power_error (q : Nat) (hq : 2 ≤ q) (c : Nat → Nat)
    (zero : c 0=1) (one : c 1=q) (two : c 2=q^2-q+1)
    (rec : ∀ i, c (i+3)=q^(i+2)*(q-1)+c i) (e : Nat) :
    ∃ E, E ≤ 2*q^2 ∧ (q^2+q+1)*c e=q^2*q^e+E := by
  have pred : q-1+1=q := by omega
  have sq : 2*q ≤ q^2 := by have := Nat.mul_le_mul_right q hq; grind +ring
  have sub : q^2-q+q=q^2 := by omega
  induction e using Nat.strongRecOn with
  | ind e ih =>
    match e with
    | 0 => exact ⟨q+1,by omega,by rw [zero]; grind +ring⟩
    | 1 => exact ⟨q^2+q,by omega,by rw [one]; grind +ring⟩
    | 2 => exact ⟨q^2+1,by omega,by rw [two]; grind +ring⟩
    | i+3 =>
      obtain ⟨E,le,eqn⟩ := ih i (by omega)
      refine ⟨E,le,?_⟩
      rw [rec,Nat.pow_add,Nat.pow_add]
      grind +ring

/-- The two-unit-count bound of @samyycX: if q,r are the two nonsplit
primes and the target equality holds, the larger prime is bounded in
terms of the smaller. -/
theorem ordered_bound (p q r x y C D : Nat) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hx : 0 < x) (_hy : 0 < y) (pd : p+3 ≤ 2*q)
    (lowC : (q-1)*x+1 ≤ C) (lowD : (r-1)*y+1 ≤ D)
    (main : (p+2)*C*D=p*(q*x)*(r*y)+2) : r ≤ (2*q-1)*(q-1) := by
  cases q with
  | zero => omega
  | succ q =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [Nat.succ_sub_one] at lowC lowD ⊢
      have bound := Nat.mul_le_mul_left (p+2) (Nat.mul_le_mul lowC lowD)
      have slack : 1 ≤ q*x := by have := Nat.mul_pos (show 0 < q by omega) hx; omega
      have s := Nat.mul_le_mul_left (p+2) slack
      have suff : 2*(q+1)*(r+1) < (p+2)*(q+r+1) := by
        by_cases h : 2*(q+1)*(r+1) < (p+2)*(q+r+1)
        · exact h
        · have hh := Nat.mul_le_mul_right (x*y) (Nat.le_of_not_gt h)
          grind +ring
      have pp := Nat.mul_le_mul_right (r+1) pd
      have pd' : p+2 ≤ 2*(q+1)-1 := by omega
      have h := Nat.mul_le_mul_right q pd'
      grind +ring

end OMA.CubeGap

namespace OMA.CubeGap

theorem three_apart (p q : Nat) (hp : p%3=1) (hq : q%3=2) (h : p < 2*q) :
    p+3 ≤ 2*q := by omega

private theorem no_self_divisor {t b : Nat} (big : 1 < t) (cop : t.Coprime b) : ¬ t∣b := by
  intro bad
  have h := Nat.gcd_eq_left bad
  change t.gcd b = 1 at cop
  omega

private theorem frozen_gap (t b k : Nat) (h : ¬t∣b) : k*t^2≠b*(t^2+t+1) := by
  intro eqn
  have div : t ∣ k*t^2 := ⟨k*t,by grind +ring⟩
  have multiple : t∣b*(t^2+t) := ⟨b*(t+1),by grind +ring⟩
  apply h
  apply (Nat.dvd_add_iff_right multiple).mpr
  rwa [show b*(t^2+t)+b=b*(t^2+t+1) by grind +ring,← eqn]

/-- The joint limiting coefficients already disagree modulo p, and the
two coefficients with one exponent fixed disagree modulo q or r. -/
theorem coefficient_gaps (p q r e f C D : Nat) (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (p2 : p.Coprime 2) (pq : p.Coprime q) (pr : p.Coprime r) (qr : q.Coprime r) :
    ((p+2)*q^2*r^2≠p*(q^2+q+1)*(r^2+r+1)) ∧
    ((p+2)*D*q^2≠p*r^f*(q^2+q+1)) ∧
    ((p+2)*C*r^2≠p*q^e*(r^2+r+1)) := by
  refine ⟨?_,frozen_gap q (p*r^f) ((p+2)*D)
    (no_self_divisor hq (pq.symm.mul_right (qr.pow_right f))),
    frozen_gap r (p*q^e) ((p+2)*C) (no_self_divisor hr (pr.symm.mul_right (qr.symm.pow_right e)))⟩
  intro eqn
  have high : p∣p*(q^2+q+1)*(r^2+r+1) := ⟨(q^2+q+1)*(r^2+r+1),by grind +ring⟩
  have low : p∣p*q^2*r^2 := ⟨q^2*r^2,by grind +ring⟩
  apply no_self_divisor hp ((p2.mul_right (pq.pow_right 2)).mul_right (pr.pow_right 2))
  apply (Nat.dvd_add_iff_right low).mpr
  rwa [show p*q^2*r^2+2*q^2*r^2=(p+2)*q^2*r^2 by grind +ring,eqn]

end OMA.CubeGap

namespace OMA.CubeGap

/-- A digit below the base cannot alter the quotient. -/
private theorem coefficient_eq {a b n x y : Nat} (hx : x < n) (hy : y < n)
    (h : a*n+x=b*n+y) : a=b := by
  cases Nat.lt_trichotomy a b with
  | inl ha =>
    have hle := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul] at hle; omega
  | inr hb =>
    rcases hb with hb|hb
    · exact hb
    · have hle := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hb)
      rw [Nat.succ_mul] at hle; omega

/-- The error from one finite prime power bounds that power if the
limiting two coefficients disagree. -/
private theorem freeze {u v m x y b : Nat} (h : u*m+x=v*m+y)
    (unequal : u≠v) (hx : x ≤ b) (hy : y ≤ b) : m ≤ b := by
  by_cases done : m ≤ b
  · exact done
  · exact (unequal (coefficient_eq (by omega) (by omega) h)).elim

private theorem cost_small {p q r : Nat} (hq : 5 ≤ q) (hr : r ≤ (2*q-1)*(q-1))
    (hp : p+2 ≤ 2*q) : 5*(p+2)*q^2*r^2 < q^9 := by
  by_cases h7 : 7 ≤ q
  · have rb : r ≤ 2*q^2 := by
      have h := Nat.mul_le_mul (Nat.sub_le (2*q) 1) (Nat.sub_le q 1)
      calc r  ≤  (2*q-1)*(q-1) := hr
           _  ≤  (2*q)*q := h
           _ = 2*q^2 := by grind
    have sq := Nat.pow_le_pow_left rb 2
    have h := Nat.mul_le_mul hp sq
    have hh := Nat.mul_le_mul_left (5*q^2) h
    have base : 40 < q^2 := by
      have hsq := Nat.pow_le_pow_left h7 2
      omega
    have lt := Nat.mul_lt_mul_of_pos_right base (Nat.pow_pos (n:=7) (by omega : 0 < q))
    calc 5*(p+2)*q^2*r^2  ≤  (5*q^2)*((2*q)*(2*q^2)^2) := by grind +ring
         _ = 40*q^7 := by grind +ring
         _ < q^2*q^7 := lt
         _ = q^9 := by grind +ring
  · have small : q=5 ∨ q=6 := by omega
    rcases small with rfl|rfl
    · have rr : r  ≤  36 := by omega
      have hsq := Nat.pow_le_pow_left rr 2
      have h := Nat.mul_le_mul hp hsq
      grind +ring
    · have rr : r  ≤  55 := by omega
      have hsq := Nat.pow_le_pow_left rr 2
      have h := Nat.mul_le_mul hp hsq
      grind +ring

/-- If both powers are large the remainders fit in a single base-NM
digit. Distinct limiting coefficients then exclude equality. -/
theorem small_exponent (p q r e f C D E F : Nat) (hq : 5 ≤ q) (ord : q ≤ r)
    (hr : r ≤ (2*q-1)*(q-1)) (hp : p+2 ≤ 2*q)
    (he : E ≤ 2*q^2) (hf : F ≤ 2*r^2)
    (eqC : (q^2+q+1)*C=q^2*q^e+E)
    (eqD : (r^2+r+1)*D=r^2*r^f+F)
    (main : (p+2)*C*D=p*q^e*r^f+2)
    (gap : (p+2)*q^2*r^2≠p*(q^2+q+1)*(r^2+r+1)) : e ≤ 8 ∨ f ≤ 8 := by
  by_cases ee : e ≤ 8
  · exact Or.inl ee
  right
  by_cases ff : f ≤ 8
  · exact ff
  exfalso
  let n := q^e
  let m := r^f
  let K := (p+2)*q^2*r^2
  let leftDigit := (p+2)*(q^2*n*F+r^2*m*E+E*F)
  let rightDigit := 2*(q^2+q+1)*(r^2+r+1)
  have qpos : 0 < q := by omega
  have rpos : 0 < r := by omega
  have nlo : q^9 ≤ n := Nat.pow_le_pow_right qpos (by omega)
  have mlo : q^9 ≤ m := Nat.le_trans (Nat.pow_le_pow_left ord 9) (Nat.pow_le_pow_right rpos (by omega))
  have nfour : 4 ≤ n := by
    have h := Nat.pow_le_pow_left hq 9
    omega
  have mfour : 4 ≤ m := by
    have h := Nat.pow_le_pow_left hq 9
    omega
  have cost : 5*K < q^9 := by
    have h := cost_small hq hr hp
    dsimp [K]; grind +ring
  have le₁ := Nat.mul_le_mul_left (q^2*n) hf
  have le₂ := Nat.mul_le_mul_left (r^2*m) he
  have le₃ := Nat.mul_le_mul he hf
  have sum : q^2*n*F+r^2*m*E+E*F  ≤  q^2*r^2*(2*n+2*m+4) := by grind +ring
  have le := Nat.mul_le_mul_left (p+2) sum
  have digit : leftDigit  ≤  K*(2*n+2*m+4) := by dsimp [leftDigit,K]; grind +ring
  have lsmall : leftDigit < n*m := by
    rcases Nat.le_total n m with h|h
    · have h' := Nat.mul_le_mul_left K (show 2*n+2*m+4 ≤ 5*m by omega)
      have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le cost nlo) (by omega : 0 < m)
      grind +ring
    · have h' := Nat.mul_le_mul_left K (show 2*n+2*m+4 ≤ 5*n by omega)
      have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le cost mlo) (by omega : 0 < n)
      grind +ring
  have cap (t : Nat) (ht : 2 ≤ t) : t^2+t+1 ≤ 2*t^2 := by
    have h := Nat.mul_le_mul_right t ht
    grind +ring
  have rd := Nat.mul_le_mul (cap q (by omega)) (cap r (by omega))
  have kge := Nat.mul_le_mul_right (q^2*r^2) (show 8 ≤ 5*(p+2) by omega)
  have rn : rightDigit  ≤  5*K := by dsimp [rightDigit,K]; grind +ring
  have rsmall : rightDigit < n*m := by
    have h := Nat.le_mul_of_pos_right n (by omega : 0 < m)
    omega
  have heq := congrArg (fun c : Nat => (q^2+q+1)*(r^2+r+1)*c) main
  have eqn : K*(n*m)+leftDigit = (p*(q^2+q+1)*(r^2+r+1))*(n*m)+rightDigit := by
    dsimp [K,n,m,leftDigit,rightDigit] at *
    grind +ring
  exact gap (coefficient_eq lsmall rsmall eqn)

end OMA.CubeGap

namespace OMA.CubeGap

private theorem one_frozen (p t n m C D F : Nat) (ht : 2 ≤ t) (nn : 0 < n)
    (hc : C ≤ n) (hf : F ≤ 2*t^2) (eqD : (t^2+t+1)*D=t^2*m+F)
    (main : (p+2)*C*D=p*n*m+2) (gap : (p+2)*C*t^2≠p*n*(t^2+t+1)) :
    m  ≤  2*(p+2)*n*t^2 := by
  have heq := congrArg (fun x => (t^2+t+1)*x) main
  have eqn : ((p+2)*C*t^2)*m + (p+2)*C*F =
      (p*n*(t^2+t+1))*m + 2*(t^2+t+1) := by grind +ring
  have le := Nat.mul_le_mul_left (p+2) (Nat.mul_le_mul hc hf)
  have cap : t^2+t+1 ≤ 2*t^2 := by
    have := Nat.mul_le_mul_right t ht
    grind +ring
  have npos := Nat.le_mul_of_pos_right (p+2) nn
  have cap' := Nat.mul_le_mul_right (2*t^2) (show 2 ≤ (p+2)*n by omega)
  exact freeze eqn gap (by grind +ring) (by grind +ring)

/-- Only finitely many exponent pairs remain: the exponent on the smaller
prime is at most 24 and that on the larger prime is at most 11. -/
theorem bounded_exponents (p q r e f C D E F : Nat) (hq : 5 ≤ q) (ord : q ≤ r)
    (hr : r ≤ (2*q-1)*(q-1)) (hp : p+2 ≤ 2*q) (hc : C ≤ q^e) (hd : D ≤ r^f)
    (he : E ≤ 2*q^2) (hf : F ≤ 2*r^2)
    (eqC : (q^2+q+1)*C=q^2*q^e+E)
    (eqD : (r^2+r+1)*D=r^2*r^f+F)
    (main : (p+2)*C*D=p*q^e*r^f+2)
    (gap : (p+2)*q^2*r^2≠p*(q^2+q+1)*(r^2+r+1))
    (gapQ : (p+2)*D*q^2≠p*r^f*(q^2+q+1))
    (gapR : (p+2)*C*r^2≠p*q^e*(r^2+r+1)) :
    e ≤ 24 ∧ f ≤ 11 ∧ (e ≤ 8 ∨ f ≤ 8) := by
  have qp : 0 < q := by omega
  have rp : 0 < r := by omega
  have small := small_exponent p q r e f C D E F hq ord hr hp he hf eqC eqD main gap
  have leR := one_frozen p r (q^e) (r^f) C D F (by omega) (Nat.pow_pos qp) hc hf eqD main gapR
  have leQ := one_frozen p q (r^f) (q^e) D C E (by omega) (Nat.pow_pos rp) hd he eqC (by grind +ring) gapQ
  have squeeze {a i j : Nat} (ha : 1 < a) (h : a^i ≤ a^j) : i ≤ j := by
    by_cases hi : i ≤ j
    · exact hi
    · have := Nat.pow_lt_pow_right ha (show j < i by omega)
      omega
  suffices e ≤ 24 ∧ f ≤ 11 from ⟨this.1,this.2,small⟩
  rcases small with s|s
  · have qs := Nat.pow_le_pow_right qp s
    have rs := Nat.pow_le_pow_left ord 8
    have maxN := Nat.le_trans qs rs
    have hpR : p+2 ≤ 2*r := by omega
    have b := Nat.mul_le_mul_right (2*r^2) (Nat.mul_le_mul hpR maxN)
    have a := Nat.mul_lt_mul_of_pos_right (by omega : 4 < r) (Nat.pow_pos (n:=11) rp)
    have bound : r^f < r^12 := by grind +ring
    exact ⟨by omega,by have := (Nat.pow_lt_pow_iff_right (by omega : 1 < r)).mp bound;omega⟩
  · have sq : r^2  ≤  q^5 := by
      have rbound : r ≤ 2*q^2 := by
        have h := Nat.mul_le_mul (Nat.sub_le (2*q) 1) (Nat.sub_le q 1)
        grind +ring
      have h := Nat.pow_le_pow_left rbound 2
      have hh := Nat.mul_le_mul_right (q^4) (show 4 ≤ q by omega)
      grind +ring
    have eighth := Nat.pow_le_pow_left sq 4
    have maxN : r^f ≤ q^20 := by
      have h := Nat.pow_le_pow_right rp s
      grind +ring
    have b := Nat.mul_le_mul_right (2*q^2) (Nat.mul_le_mul hp maxN)
    have a := Nat.mul_le_mul_right (q^23) (show 4 ≤ q by omega)
    have bound : q^e  ≤  q^24 := by grind +ring
    exact ⟨squeeze (by omega) bound,by omega⟩

end OMA.CubeGap

namespace OMA.CubeGap

private theorem prime_dvd_one_class (t : Nat) (c : Nat → Nat) (one : c 1=t)
    (rec : ∀ i, c (i+3)=t^(i+2)*(t-1)+c i) (k : Nat) : t ∣ c (3*k+1) := by
  induction k with
  | zero => simp [one]
  | succ k ih =>
    rw [show 3*(k+1)+1=(3*k+1)+3 by omega,rec]
    apply Nat.dvd_add _ ih
    exact ⟨t^(3*k+1+1)*(t-1),by rw [show 3*k+1+2=(3*k+1+1)+1 by omega,Nat.pow_succ];grind +ring⟩

/-- A prime power whose exponent is 1 modulo 3 would force its base to divide 2. -/
theorem exponent_not_one (p q r e f D : Nat) (hq : 2 < q) (he : 0 < e) (c : Nat → Nat)
    (one : c 1=q) (rec : ∀ i, c (i+3)=q^(i+2)*(q-1)+c i)
    (eqn : (p+2)*c e*D=p*q^e*r^f+2) : e%3≠1 := by
  intro bad
  have div : q∣c e := by
    have d := prime_dvd_one_class q c one rec (e/3)
    have re := Nat.mod_add_div e 3
    rwa [show 3*(e/3)+1=e by omega] at d
  have all := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd div (p+2)) D
  rw [eqn] at all
  have divpow : q∣q^e := ⟨q^(e-1),by conv => lhs;rw [show e=e-1+1 by omega,Nat.pow_succ];rw [Nat.mul_comm]⟩
  have base := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd divpow p) (r^f)
  have two := (Nat.dvd_add_iff_right base).mpr all
  have := Nat.le_of_dvd (by decide : 0 < 2) two
  omega

private theorem pow_three (q n : Nat) (hq : q%3=2) :
    q^n%3 = if n%2=0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih,hq]
    split <;> rename_i h
    · rw [if_neg (by omega : (i+1)%2 ≠ 0)]
    · rw [if_pos (by omega : (i+1)%2 = 0)]

theorem exponents_match_parity (p q r e f C D : Nat) (hp : p%3=1)
    (hq : q%3=2) (hr : r%3=2) (eqn : (p+2)*C*D=p*q^e*r^f+2) : e%2=f%2 := by
  have h := congrArg (fun x => x%3) eqn
  change ((p+2)*C*D)%3=(p*q^e*r^f+2)%3 at h
  rw [Nat.add_mod (p*q^e*r^f) 2 3,Nat.mul_mod (p*q^e) (r^f) 3,Nat.mul_mod p (q^e) 3,
      hp,pow_three q e hq,pow_three r f hr] at h
  have left : ((p+2)*C*D)%3=0 := by
    have m : 3∣p+2 := by omega
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd m C) D)
  rw [left] at h
  split at h <;> split at h <;> omega

end OMA.CubeGap

namespace OMA.CubeGap

open OMA.S_oeis_a123365 OMA.R_oeis_a123365_R1 OMA.R_oeis_a123365_R1_H2_R1

/- The prime-power recurrence and its counting argument below are adapted
from @sturdy4days' Apache-2.0 A123365 proof, commit
09c33e525b9ca8d63b2097c01a37b6ffc88973ed, research/A123365/CubeCounts.lean. -/
theorem inert_power_recurrence {q : ℕ} (hq : q.Prime) (hm : q%3=2) (b : ℕ) :
    cubes (q^(b+3)) = (q^(b+3)).totient + cubes (q^b) := by
  classical
  let unitSet (n : ℕ) := Set.range (Units.val : (ZMod n)ˣ → ZMod n)
  let cubeSet (n : ℕ) := Set.range (fun x : ZMod n => x^3)

  have unitSet_card (n : ℕ) [NeZero n] : (unitSet n).ncard = n.totient := by
    dsimp only [unitSet]
    rw [Set.ncard_range_of_injective Units.val_injective,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

  have unitSet_subset {n : ℕ} [NeZero n] (h : n.totient.Coprime 3) :
      unitSet n ⊆ cubeSet n := by
    have card : Nat.card (ZMod n)ˣ = n.totient := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    rintro _ ⟨u,rfl⟩
    obtain ⟨v,hv⟩ := (powCoprime (card ▸ h : (Nat.card (ZMod n)ˣ).Coprime 3)).surjective u
    exact ⟨v,congrArg Units.val hv⟩

  have inert_totient_coprime {n : ℕ} (hn : 0 < n) (h : ∀ q ∈ n.primeFactors, q%3=2) :
      n.totient.Coprime 3 := by
    rw [Nat.totient_eq_prod_factorization hn.ne']
    apply Nat.Coprime.prod_left
    intro q hq
    have hm := h q hq
    exact Nat.coprime_mul_iff_left.mpr ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr
      (show ¬3 ∣ q by omega)).symm.pow_left _, (Nat.prime_three.coprime_iff_not_dvd.mpr
      (show ¬3 ∣ q-1 by omega)).symm⟩

  let scaleCubes (q b : ℕ) (x : ZMod (q^b)) : ZMod (q^(b+3)) :=
    ((q^3*x.val : ℕ) : ZMod (q^(b+3)))

  have scaleCubes_inj {q b : ℕ} (hq : 0 < q) : Function.Injective (scaleCubes q b) := by
    let : NeZero q := ⟨hq.ne'⟩
    intro x y eq
    have bound (v : ZMod (q^b)) : q^3*v.val < q^(b+3) := by
      rw [show b+3=3+b by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_left v.val_lt (pow_pos hq _)
    have inj := congrArg ZMod.val eq
    change (((q^3*x.val : ℕ) : ZMod (q^(b+3)))).val = (((q^3*y.val : ℕ) : ZMod (q^(b+3)))).val at inj
    rw [ZMod.val_natCast_of_lt (bound _), ZMod.val_natCast_of_lt (bound _)] at inj
    exact ZMod.val_injective (q^b) (Nat.eq_of_mul_eq_mul_left (pow_pos hq _) inj)

  have scale_rep {q b t : ℕ} (hq : 0 < q) :
      scaleCubes q b (t : ZMod (q^b)) = ((q^3*t : ℕ) : ZMod (q^(b+3))) := by
    let : NeZero q := ⟨hq.ne'⟩
    dsimp only [scaleCubes]
    rw [ZMod.val_natCast]
    have vanish : ((q^3*q^b : ℕ) : ZMod (q^(b+3))) = 0 := by
      rw [← pow_add, show 3+b=b+3 by omega, ZMod.natCast_self]
    calc
      _ = ((q^3*(t%q^b) + (q^3*q^b)*(t/q^b) : ℕ) : ZMod (q^(b+3))) := by
        rw [Nat.cast_add, Nat.cast_mul (q^3*q^b), vanish, zero_mul, add_zero]
      _ = _ := by rw [Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

  let : NeZero q := ⟨hq.ne_zero⟩
  let units := unitSet (q^(b+3))
  let multiples := scaleCubes q b '' cubeSet (q^b)
  have unitCubes : units ⊆ cubeSet (q^(b+3)) :=
    unitSet_subset (inert_totient_coprime (pow_pos hq.pos _) (by
      intro p hp
      have ep : p=q := by simpa [Nat.primeFactors_prime_pow (by omega : b+3≠0) hq] using hp
      rwa [ep]))
  have unionEq : cubeSet (q^(b+3)) = units ∪ multiples := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      by_cases uv : IsUnit v
      · obtain ⟨u,rfl⟩ := uv
        exact Or.inl ⟨u^3,rfl⟩
      · have qdiv : q ∣ v.val := by
          by_contra bad
          apply uv
          rw [← ZMod.natCast_zmod_val v]
          exact (ZMod.isUnit_natCast_iff_not_dvd_pow hq (by omega : 0 < b+3)).mpr bad
        obtain ⟨t,ht⟩ := qdiv
        refine Or.inr ⟨((t^3 : ℕ) : ZMod (q^b)), ⟨t,by simp⟩,?_⟩
        change scaleCubes q b ((t^3 : ℕ) : ZMod (q^b)) = v^3
        rw [scale_rep hq.pos, ← ZMod.natCast_zmod_val v, ht, ← Nat.cast_pow, mul_pow]
    · rintro (hu|⟨_,⟨v,rfl⟩,rfl⟩)
      · exact unitCubes hu
      · refine ⟨((q*v.val : ℕ) : ZMod (q^(b+3))),?_⟩
        change (((q*v.val : ℕ) : ZMod (q^(b+3))))^3 = scaleCubes q b (v^3)
        conv_rhs => rw [← ZMod.natCast_zmod_val v, ← Nat.cast_pow, scale_rep hq.pos]
        rw [← Nat.cast_pow, mul_pow]
  have disj : Disjoint units multiples := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu⟩ ⟨y,_,rfl⟩
    have isunit : IsUnit (((q^3*y.val : ℕ) : ZMod (q^(b+3)))) := by
      change IsUnit (scaleCubes q b y)
      rw [← hu]
      exact u.isUnit
    have non := (ZMod.isUnit_natCast_iff_not_dvd_pow hq (by omega : 0 < b+3)).mp isunit
    exact non (dvd_mul_of_dvd_left (dvd_pow_self q (by decide : 3≠0)) y.val)
  change (cubeSet (q^(b+3))).ncard = _
  rw [unionEq, Set.ncard_union_eq disj]
  change (unitSet (q^(b+3))).ncard + (scaleCubes q b '' cubeSet (q^b)).ncard = _
  rw [unitSet_card, Set.ncard_image_of_injective _ (scaleCubes_inj hq.pos)]
  rfl

theorem local_counts (q : Nat) (prime : q.Prime) (res : q%3=2) :
    (cubes (q^0) = 1) ∧ (cubes (q^1) = q) ∧ (cubes (q^2) = q^2-q+1) ∧
    (∀ i, cubes (q^(i+3)) = q^(i+2)*(q-1) + cubes (q^i)) := by
  have lower := prime.two_le
  have base := powerBounds q 1 prime res (by decide)
  have cap := L2_cubes_le q prime.pos
  have two := powerBounds q 2 prime res (by decide)
  have twoCap := two.2 (by decide)
  have twoLow := two.1
  simp only [show 2-1=1 by decide, show 2-2=0 by decide, Nat.pow_one,Nat.pow_zero] at twoCap twoLow
  have product : q*(q-1)+q=q^2 := by
    have pos : q-1+1=q := by omega
    calc q*(q-1)+q = q*(q-1+1) := by ring
         _ = q^2 := by rw [pos]; ring
  refine ⟨by simpa using L1_cubes_one, ?_, by omega, ?_⟩
  · simp only [Nat.pow_one] at base ⊢
    have lo := base.1
    simp only [Nat.sub_self,Nat.pow_zero,Nat.one_mul] at lo
    omega
  · intro i
    rw [inert_power_recurrence prime res, Nat.totient_prime_pow_succ prime (i+2)]

end OMA.CubeGap

namespace OMA.R_oeis_a123365_R1_H2_R1_H1_R1

open OMA.S_oeis_a123365 OMA.R_oeis_a123365_R1 OMA.CubeGap

/-- Two even exponents remain in the indicated finite range. -/
def H1 : Prop := ∀ p q r e f : Nat, p.Prime → q.Prime → r.Prime →
  p%3=1 → q%3=2 → r%3=2 → 5 ≤ q → q < r → p+3 ≤ 2*q → r ≤ (2*q-1)*(q-1) →
  2 ≤ e → e ≤ 24 → 2 ≤ f → f ≤ 11 → (e ≤ 8 ∨ f ≤ 8) →
  e%3≠1 → f%3≠1 → e%2=0 → f%2=0 →
  (p+2)*cubes (q^e)*cubes (r^f) ≠ p*q^e*r^f+2

/-- Two odd exponents remain in the indicated finite range. -/
def H2 : Prop := ∀ p q r e f : Nat, p.Prime → q.Prime → r.Prime →
  p%3=1 → q%3=2 → r%3=2 → 5 ≤ q → q < r → p+3 ≤ 2*q → r ≤ (2*q-1)*(q-1) →
  2 ≤ e → e ≤ 24 → 2 ≤ f → f ≤ 11 → (e ≤ 8 ∨ f ≤ 8) →
  e%3≠1 → f%3≠1 → e%2=1 → f%2=1 →
  (p+2)*cubes (q^e)*cubes (r^f) ≠ p*q^e*r^f+2

theorem ordered_exclusion (evenCase : H1) (oddCase : H2)
    {p q r e f : Nat} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (ord : q < r) (plt : p < 2*q)
    (ep : 0 < e) (fp : 0 < f) :
    (p+2)*cubes (q^e)*cubes (r^f) ≠ p*q^e*r^f+2 := by
  intro hit
  have seven := prime_ge_seven p hp ps
  have apart := three_apart p q ps qs plt
  have five : 5 ≤ q := by omega
  have pq := (Nat.coprime_primes hp hq).mpr (show p≠q by omega)
  have pr := (Nat.coprime_primes hp hr).mpr (show p≠r by omega)
  have qr := (Nat.coprime_primes hq hr).mpr (show q≠r by omega)
  have p2 := (Nat.coprime_primes hp Nat.prime_two).mpr (show p≠2 by omega)
  obtain ⟨q0,q1,q2,qrec⟩ := local_counts q hq qs
  obtain ⟨r0,r1,r2,rrec⟩ := local_counts r hr rs
  obtain ⟨E,hE,eqE⟩ := power_error q hq.two_le (fun i => cubes (q^i)) q0 q1 q2 qrec e
  obtain ⟨F,hF,eqF⟩ := power_error r hr.two_le (fun i => cubes (r^i)) r0 r1 r2 rrec f
  have eqQ : q^e=q*q^(e-1) := by
    calc q^e = q^((e-1)+1) := by rw [Nat.sub_add_cancel ep]
         _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
  have eqR : r^f=r*r^(f-1) := by
    calc r^f = r^((f-1)+1) := by rw [Nat.sub_add_cancel fp]
         _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
  have lowQ := (OMA.R_oeis_a123365_R1_H2_R1.powerBounds q e hq qs ep).1
  have lowR := (OMA.R_oeis_a123365_R1_H2_R1.powerBounds r f hr rs fp).1
  have bound := ordered_bound p q r (q^(e-1)) (r^(f-1)) (cubes (q^e)) (cubes (r^f))
    hq.two_le hr.two_le (Nat.pow_pos hq.pos) (Nat.pow_pos hr.pos) apart
    (by simpa only [Nat.mul_comm (q-1)] using lowQ)
    (by simpa only [Nat.mul_comm (r-1)] using lowR)
    (by simpa only [←eqQ,←eqR] using hit)
  obtain ⟨gap,gapQ,gapR⟩ := coefficient_gaps p q r e f (cubes (q^e)) (cubes (r^f))
    hp.one_lt hq.one_lt hr.one_lt p2 pq pr qr
  obtain ⟨eb,fb,small⟩ := bounded_exponents p q r e f (cubes (q^e)) (cubes (r^f)) E F
    five (by omega) bound (by omega) (L2_cubes_le _ (Nat.pow_pos hq.pos))
    (L2_cubes_le _ (Nat.pow_pos hr.pos)) hE hF eqE eqF hit gap gapQ gapR
  have en := exponent_not_one p q r e f (cubes (r^f)) (by omega) ep (fun i => cubes (q^i)) q1 qrec hit
  have fn' := exponent_not_one p r q f e (cubes (q^e)) (by omega) fp (fun i => cubes (r^i)) r1 rrec
    (by simpa only [Nat.mul_right_comm (p+2),Nat.mul_right_comm p] using hit)
  have parity := exponents_match_parity p q r e f _ _ ps qs rs hit
  by_cases ev : e%2=0
  · exact evenCase p q r e f hp hq hr ps qs rs five ord apart bound
      (by omega) eb (by omega) fb small en fn' ev (by omega) hit
  · exact oddCase p q r e f hp hq hr ps qs rs five ord apart bound
      (by omega) eb (by omega) fb small en fn' (by omega) (by omega) hit

theorem main : H1 → H2 → OMA.R_oeis_a123365_R1_H2_R1.H1 := by
  classical
  intro evenCase oddCase p b hp ps hb _odd labels two hit
  obtain ⟨q,r,neq,primes⟩ := Finset.card_eq_two.mp two
  have qmem : q ∈ b.primeFactors := by simp [primes]
  have rmem : r ∈ b.primeFactors := by simp [primes]
  obtain ⟨hq,qd,_⟩ := Nat.mem_primeFactors.mp qmem
  obtain ⟨hr,rd,_⟩ := Nat.mem_primeFactors.mp rmem
  obtain ⟨qs,_,plq⟩ := labels q hq qd
  obtain ⟨rs,_,plr⟩ := labels r hr rd
  have ep := hq.factorization_pos_of_dvd (by omega : b≠0) qd
  have fp := hr.factorization_pos_of_dvd (by omega : b≠0) rd
  let e := b.factorization q
  let f := b.factorization r
  have factors := Nat.prod_primeFactors_pow_factorization (by omega : b≠0)
  have val : b=q^e*r^f := by simpa [primes,neq,e,f] using factors
  have cop := ((Nat.coprime_primes hq hr).mpr neq).pow_left e
  have hit' : (p+2)*cubes (q^e)*cubes (r^f)=p*q^e*r^f+2 := by
    rw [val,L3_cubes_mul _ _ (cop.pow_right f)] at hit
    simpa only [Nat.mul_assoc] using hit
  rcases Nat.lt_or_ge q r with lt|ge
  · exact ordered_exclusion evenCase oddCase hp hq hr ps qs rs lt plq ep fp hit'
  · exact ordered_exclusion evenCase oddCase hp hr hq ps rs qs (by omega) plr fp ep
      (by simpa only [Nat.mul_right_comm (p+2),Nat.mul_right_comm p] using hit')

end OMA.R_oeis_a123365_R1_H2_R1_H1_R1
