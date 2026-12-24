import OMAStatements.S_oeis_a087485

/-!
# A one-cofactor test for deficiency six

Let D be the deficiency of the cofactor b. Divide 2b by D, obtaining quotient q
and remainder r. When D > 6 and a new prime power lowers the deficiency to six,
its prime must be q, and r times a base-q repunit must equal D - 6. The length
of that repunit can be read off with an integer logarithm. Thus the remaining
existence search has a single integer parameter, even for unbounded exponents.

Credit: @retiredrats. The earlier two-prime factorization approach is in R1.
-/

namespace OMA.R_oeis_a087485_R3

open OMA.S_oeis_a087485

/-- Exact change in deficiency on adjoining a coprime prime power. -/
def H1 : Prop := ∀ b q e D r : ℕ, q.Prime → b.Coprime q →
    sigma b + D = 2 * b → q * D + r = 2 * b →
    sigma (b * q ^ e) + D =
      2 * b * q ^ e + r * ∑ j ∈ Finset.range e, q ^ j

/-- Every quantity after b is determined by b. -/
def H2 : Prop := ∃ b : ℕ,
    let D := 2 * b - sigma b
    let q := (2 * b) / D
    let r := (2 * b) % D
    let e := Nat.log q (1 + (q - 1) * ((D - 6) / r))
    7 < b ∧ Odd b ∧ b.Coprime 5 ∧ 6 < D ∧ q.Prime ∧
      2 < q ∧ q ≠ 5 ∧ b.Coprime q ∧ 0 < r ∧
      D = 6 + r * ∑ j ∈ Finset.range e, q ^ j

private theorem sig_mul_power (b q e : ℕ) (hq : q.Prime) (hc : b.Coprime q) :
    sigma (b * q ^ e) = sigma b * ∑ j ∈ Finset.range (e + 1), q ^ j := by
  simpa only [sigma, ← ArithmeticFunction.sigma_one_apply] using
    ((ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
      (hc.pow_right e)).trans (congrArg (ArithmeticFunction.sigma 1 b * ·)
      (ArithmeticFunction.sigma_one_apply_prime_pow (i := e) hq))

private theorem geom (q e : ℕ) : q ^ e + (∑ j ∈ Finset.range e, q ^ j) =
    q * (∑ j ∈ Finset.range e, q ^ j) + 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith

theorem prime_power_balance : H1 := by
  intro b q e D r hq hc hs hd
  rw [sig_mul_power b q e hq hc, Finset.sum_range_succ]
  nlinarith [congrArg (· * (∑ j ∈ Finset.range e, q ^ j)) hs,
    congrArg (· * (∑ j ∈ Finset.range e, q ^ j)) hd,
    congrArg (· * q ^ e) hs, congrArg (D * ·) (geom q e)]

private theorem necessary (b q e : ℕ) (hq : q.Prime) (hc : b.Coprime q)
    (win : 2*(b*q^e) = sigma (b*q^e)+6) :
    let D : ℤ := 2*(b : ℤ) - sigma b
    D-6 = (2*(b : ℤ)-q*D) * (∑ j ∈ Finset.range e, q^j : ℕ) := by
  dsimp only
  rw [sig_mul_power b q e hq hc, Finset.sum_range_succ] at win
  have hh := geom q e
  zify at win hh
  push_cast at *
  linear_combination win + (2*(b:ℤ)-sigma b)*(-hh)

private theorem geom_pos (q e : ℕ) (he : 0 < e) :
    0 < ∑ j ∈ Finset.range e, q^j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [Finset.sum_range_succ']
  simp

set_option maxHeartbeats 900000 in
/-- Removing the full power of the smallest prime from any solution gives
one of the cofactors tested in H2. This means the search loses no solutions. -/
theorem converse : (type_of% @OMA.S_oeis_a087485.main) → H2 := by
  rintro ⟨m,hm,mo,win,m5⟩
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have qd : q ∣ m := Nat.minFac_dvd _
  have q2 : 2 < q := lt_of_le_of_ne hq.two_le (mo.ne_two_of_dvd_nat qd).symm
  have q5 : q ≠ 5 := by
    have h := m5.coprime_dvd_left qd
    intro same
    simp [same] at h
  obtain ⟨e,b,hnb,fac⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) q hq.ne_one
  have hc := (hq.coprime_iff_not_dvd.mpr hnb).symm
  have he : 0 < e := by
    by_contra! h
    have : e = 0 := by omega
    simp [fac,this,hnb] at qd
  have bd : b ∣ m := by rw [fac]; exact dvd_mul_left _ _
  have bpos : 0 < b := by by_contra! h; simp_all
  have w : 2*(b*q^e) = sigma (b*q^e)+6 := by simpa [fac,Nat.mul_comm] using win
  have hbalance := necessary b q e hq hc w
  let G := ∑ j ∈ Finset.range e, q ^ j
  have gpos : 0 < G := geom_pos q e he
  have b_ne : b ≠ 1 := by
    intro b1
    have s1 : sigma 1 = 1 := by decide
    have eq : ((q : ℤ)-2) * (G : ℤ) = 5 := by
      rw [b1,s1] at hbalance
      change (2*(1:ℤ)-1)-6 = (2*1-q*(2*1-1))*(G:ℤ) at hbalance
      linarith
    have small : e ≤ 2 := by
      by_contra! h
      have step := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (show 3 ≤ e by omega))
        (fun (i : ℕ) _ _ => Nat.zero_le (q^i))
      change (∑ j ∈ Finset.range 3, q^j) ≤ G at step
      simp [Finset.sum_range_succ] at step
      have iz : (1:ℤ) ≤ (q:ℤ)-2 := by omega
      have mul := mul_le_mul_of_nonneg_right iz (show (0:ℤ) ≤ G by exact_mod_cast Nat.zero_le G)
      zify at step
      nlinarith
    have qle : q ≤ 7 := by
      have g : (1:ℤ) ≤ G := by exact_mod_cast gpos
      nlinarith [mul_le_mul_of_nonneg_left g (show (0:ℤ) ≤ (q:ℤ)-2 by omega)]
    have ml : m ≤ 49 := by
      rw [fac,b1,mul_one]
      exact (Nat.pow_le_pow_right hq.pos small).trans (Nat.pow_le_pow_left qle 2)
    have tab : ∀ i : Fin 50, 7 < i.val → Odd i.val → i.val.Coprime 5 →
        2*i.val ≠ sigma i.val+6 := by decide +kernel
    exact tab ⟨m,by omega⟩ hm mo m5 win
  have fp : b.minFac.Prime := Nat.minFac_prime b_ne
  have fbig : q < b.minFac := by
    have le := Nat.minFac_le_of_dvd fp.two_le ((Nat.minFac_dvd b).trans bd)
    change q ≤ b.minFac at le
    exact lt_of_le_of_ne le (fun eq => hnb (eq ▸ Nat.minFac_dvd b))
  have bnprime : ¬ b.Prime := by
    intro bp
    have bp7 : 7 ≤ b := by
      rw [bp.minFac_eq] at fbig
      by_contra! h
      have tab : ∀ i : Fin 7, i.val.Prime → i.val.Coprime 5 → i.val ≤ 3 := by decide
      have small : b ≤ 3 := tab ⟨b,h⟩ bp (m5.coprime_dvd_left bd)
      omega
    have sb : sigma b = b+1 := by
      simpa [sigma, ← ArithmeticFunction.sigma_one_apply] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) bp)
    rw [sb] at hbalance
    change (2*(b : ℤ)-(b+1:ℕ))-6 =
      (2*(b:ℤ)-q*(2*b-(b+1:ℕ)))*(G:ℤ) at hbalance
    push_cast at hbalance
    have coeff : 2*(b:ℤ)-q*(2*b-(b+1)) < 0 := by
      nlinarith [mul_nonneg (show 0 ≤ (q:ℤ)-3 by omega) (show 0 ≤ (b:ℤ)-1 by omega)]
    have := mul_neg_of_neg_of_pos coeff (show 0 < (G:ℤ) by exact_mod_cast gpos)
    omega
  have big : 3*q < b := by
    have sq := Nat.minFac_sq_le_self bpos bnprime
    nlinarith [Nat.mul_self_le_mul_self (show q+1 ≤ b.minFac by omega)]
  let D : ℕ := 2*b-sigma b
  let d : ℤ := 2*(b:ℤ)-sigma b
  let r : ℤ := 2*(b:ℤ)-q*d
  change d-6 = r*(G:ℤ) at hbalance
  have d6 : 6 < d := by
    by_contra! dn
    have rp : 0 < r := by
      dsimp [r]
      nlinarith [mul_le_mul_of_nonneg_left dn (show 0 ≤ (q:ℤ) by positivity)]
    have := mul_pos rp (show 0 < (G:ℤ) by exact_mod_cast gpos)
    omega
  have dc : (D : ℤ) = d := by dsimp only [D,d] at d6 ⊢; omega
  have rp : 0 < r := by
    by_contra! nr
    have := mul_nonpos_of_nonpos_of_nonneg nr (show 0 ≤ (G:ℤ) by exact_mod_cast Nat.zero_le G)
    omega
  have rd : r < d := by
    have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ G by exact_mod_cast gpos) rp.le
    nlinarith
  have qdiv : 2*b/D = q := by
    apply Nat.div_eq_of_lt_le
    · zify; nlinarith [show r = 2*(b:ℤ)-q*d from rfl]
    · zify; nlinarith [show r = 2*(b:ℤ)-q*d from rfl]
  let R := (2*b)%D
  have rc : (R : ℤ) = r := by
    have hh := Nat.mod_add_div (2*b) D
    rw [qdiv] at hh
    change R + D*q = 2*b at hh
    zify at hh
    dsimp [r]
    nlinarith
  have rep : D = 6+R*G := by zify; nlinarith
  have ratio : (D-6)/R = G := by
    rw [rep,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (show 0<R by omega)]
  have pwr : 1+(q-1)*G = q^e := by
    have g := geom q e
    change q^e+G=q*G+1 at g
    have eq : q-1+1=q := by omega
    nlinarith [congrArg (·*G) eq]
  refine ⟨b,?_⟩
  change 7 < b ∧ Odd b ∧ b.Coprime 5 ∧ 6 < D ∧ (2*b/D).Prime ∧
    2 < 2*b/D ∧ 2*b/D ≠ 5 ∧ b.Coprime (2*b/D) ∧ 0 < R ∧
    D = 6 + R * ∑ j ∈ Finset.range (Nat.log (2*b/D)
      (1+(2*b/D-1)*((D-6)/R))), (2*b/D)^j
  rw [qdiv,ratio,pwr,Nat.log_pow hq.one_lt]
  exact ⟨by omega,mo.of_dvd_nat bd,m5.coprime_dvd_left bd,by omega,hq,q2,q5,hc,by omega,rep⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087485.main := by
  intro balance search
  obtain ⟨b,h⟩ := search
  let D := 2*b - sigma b
  let q := (2*b)/D
  let r := (2*b)%D
  let e := Nat.log q (1+(q-1)*((D-6)/r))
  obtain ⟨hb,bo,b5,hD,hq,hq2,q5,hc,hr,he⟩ := h
  change 6 < D at hD
  change D = 6 + r * ∑ j ∈ Finset.range e, q ^ j at he
  change 2 < q at hq2
  change q.Prime at hq
  have hs : sigma b + D = 2*b := by dsimp [D] at *; omega
  have hd : q*D+r=2*b := by
    simpa [q,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div (2*b) D
  have eqn := balance b q e D r hq hc hs hd
  have q5' := (Nat.coprime_primes hq (by decide : Nat.Prime 5)).mpr q5
  refine ⟨b*q^e, lt_of_lt_of_le hb (Nat.le_mul_of_pos_right b (pow_pos hq.pos _)),
    bo.mul ((hq.odd_of_ne_two (by omega : q ≠ 2)).pow),
    ?_, b5.mul_left (q5'.pow_left _)⟩
  rw [← Nat.mul_assoc]
  omega

end OMA.R_oeis_a087485_R3
