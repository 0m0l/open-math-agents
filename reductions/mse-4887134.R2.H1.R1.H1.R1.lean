import OMAReductions.R_mse_4887134_R2_H1_R1

/-!
# A quadratic lower bound on both prime factors of a Proth pseudoprime

Write N = 3·2^k+1 = pq and d = gcd(p-1,q-1). The local tests imply N divides
2^d-1, as in @vovakirdan's desk note 962173. Write d = kt+r, 0 ≤ r < k.
Since 3·2^k is -1 modulo N, we get 3^t = (-1)^t·2^r modulo N.
The two positive integer powers cannot be equal, so 3^t+2^r ≥ N.
In particular 3^t > 2^(k+1). The elementary estimate 3^41 < 2^65 gives
41·k·(k+1) < 65·d. The split below retains the exact signed divisibility.
-/

namespace OMA.R_mse_4887134_R2_H1_R1_H1_R1

private theorem productGcd {p q a : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : a+1 = p*q) : a.gcd (p-1) = (p-1).gcd (q-1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  simp only [Nat.succ_sub_one]
  rw [show a = j+(j+1)*i by nlinarith only [h], Nat.gcd_add_mul_right_left, Nat.gcd_comm]

/-- Test the period in either direction with exponents d/k and d%k.
The residue of 3 is a unit since the modulus is one more than a multiple of 3. -/
theorem compressedPowerIff (k d : ℕ) :
    2^d ≡ 1 [MOD 3*2^k+1] ↔
      (3 : ZMod (3*2^k+1))^(d/k) = (-1 : ZMod (3*2^k+1))^(d/k)*2^(d%k) := by
  let N := 3*2^k+1
  let t := d/k
  let r := d%k
  change 2^d ≡ 1 [MOD N] ↔ (3 : ZMod N)^t = (-1 : ZMod N)^t*2^r
  rw [OMA.R_mse_4887134_R2.cast_power]
  simp only [Nat.cast_ofNat]
  have hM : (3 : ZMod N)*2^k = -1 := by
    have e := (ZMod.natCast_eq_zero_iff N N).mpr (dvd_refl N)
    change ((3*2^k+1 : ℕ) : ZMod N) = 0 at e
    push_cast at e
    linear_combination e
  have hprod : (3 : ZMod N)^t*2^d = (-1 : ZMod N)^t*2^r := by
    calc
      _ = ((3 : ZMod N)*2^k)^t*2^r := by
        conv_lhs => rw [show d = k*t+r from (Nat.div_add_mod d k).symm, pow_add, pow_mul]
        rw [mul_pow, mul_assoc]
      _ = _ := by rw [hM]
  have hu : IsUnit (3 : ZMod N) := by
    apply (ZMod.isUnit_iff_coprime 3 N).mpr
    apply (Nat.prime_three.coprime_iff_not_dvd).mpr
    dsimp [N]
    omega
  constructor
  · intro e
    simpa only [e, mul_one] using hprod
  · intro e
    apply (hu.pow t).mul_left_cancel
    rw [mul_one, hprod, e]

/-- Every positive period satisfies a quadratic lower bound on its size, and
the quotient parity determines the sign of the compressed divisibility test. -/
theorem periodTest {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hper : 2^d ≡ 1 [MOD 3*2^k+1]) :
    41*k*(k+1) < 65*d ∧ 5*2^k+2 ≤ 2*3^(d/k) ∧
    ((Even (d/k) ∧ (3*2^k+1) ∣ 3^(d/k)-2^(d%k)) ∨
      (Odd (d/k) ∧ (3*2^k+1) ∣ 3^(d/k)+2^(d%k))) := by
  let N := 3*2^k+1
  let t := d/k
  let r := d%k
  have hr : r < k := Nat.mod_lt _ hk
  have hdkr : d = k*t+r := (Nat.div_add_mod d k).symm
  have hsign : (3 : ZMod N)^t = (-1 : ZMod N)^t*2^r := (compressedPowerIff k d).mp hper
  have hdiff : (3 : ℕ)^t ≠ 2^r := by
    intro e
    by_cases hz : r = 0
    · have hpos : 0 < t := by
        apply Nat.pos_of_ne_zero
        intro ht
        rw [ht, hz, mul_zero, zero_add] at hdkr
        omega
      have h := Nat.one_lt_pow hpos.ne' (by decide : 1 < 3)
      simp [hz] at e
      omega
    · have ho : Odd ((3 : ℕ)^t) := (by decide : Odd (3 : ℕ)).pow
      have he : Even ((2 : ℕ)^r) := (even_two : Even (2 : ℕ)).pow_of_ne_zero hz
      exact (Nat.not_even_iff_odd.mpr ho) (e ▸ he)
  have hsmall : 2*2^r ≤ (2 : ℕ)^k := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hr
  have hlt : 2^r < N := by dsimp [N]; omega
  have ha : N ≤ 3^t+2^r ∧
      ((Even t ∧ N ∣ 3^t-2^r) ∨ (Odd t ∧ N ∣ 3^t+2^r)) := by
    rcases Nat.even_or_odd t with ev | od
    · rw [ev.neg_one_pow, one_mul] at hsign
      have eq : 3^t ≡ 2^r [MOD N] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hsign)
      have hbig : N ≤ 3^t := by
        by_contra! h
        exact hdiff (eq.eq_of_lt_of_lt h hlt)
      exact ⟨by omega, Or.inl ⟨ev, (Nat.modEq_iff_dvd' (by omega : 2^r ≤ 3^t)).mp eq.symm⟩⟩
    · rw [od.neg_one_pow] at hsign
      have hdiv : N ∣ 3^t+2^r := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        linear_combination hsign
      exact ⟨Nat.le_of_dvd (by positivity) hdiv, Or.inr ⟨od,hdiv⟩⟩
  have size := ha.1
  change 3*2^k+1 ≤ 3^t+2^r at size
  have hthird : (2 : ℕ)^(k+1) < 3^t := by rw [pow_succ]; omega
  have hpow : (2 : ℕ)^((k+1)*41) < 2^(65*t) := by
    calc
      _ = ((2 : ℕ)^(k+1))^41 := by rw [pow_mul]
      _ < (3^t)^41 := Nat.pow_lt_pow_left hthird (by decide)
      _ = (3^41)^t := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ ((2 : ℕ)^65)^t := Nat.pow_le_pow_left (by decide : 3^41 ≤ (2 : ℕ)^65) _
      _ = _ := by rw [pow_mul]
  have hrat : (k+1)*41 < 65*t := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) h)) hpow
  have hquad := Nat.mul_lt_mul_of_pos_left hrat hk
  exact ⟨by nlinarith only [hquad, hdkr, Nat.zero_le r], by change 5*2^k+2 ≤ 2*3^t; omega, ha.2⟩

def H1 : Prop := ∀ k p q : ℕ, 1 ≤ k → p.Prime → q.Prime → p ≠ q → 3*2^k+1 = p*q →
    let d := (p-1).gcd (q-1)
    41*k*(k+1) < 65*d → 5*2^k+2 ≤ 2*3^(d/k) → Even (d/k) → (3*2^k+1) ∣ 3^(d/k)-2^(d%k) → False

def H2 : Prop := ∀ k p q : ℕ, 1 ≤ k → p.Prime → q.Prime → p ≠ q → 3*2^k+1 = p*q →
    let d := (p-1).gcd (q-1)
    41*k*(k+1) < 65*d → 5*2^k+2 ≤ 2*3^(d/k) → Odd (d/k) → (3*2^k+1) ∣ 3^(d/k)+2^(d%k) → False

theorem main : H1 → H2 → OMA.R_mse_4887134_R2_H1_R1.H1 := by
  intro evenCase oddCase k hk hs localTests p q hp hq he
  have distinct : p ≠ q := by
    rintro rfl
    apply (Nat.squarefree_iff_prime_squarefree.mp hs) p hp
    rw [he]
  have hP := localTests p hp (he ▸ dvd_mul_right p q)
  have hQ := localTests q hq (he ▸ dvd_mul_left q p)
  rw [productGcd hp.pos hq.pos he] at hP
  rw [productGcd hq.pos hp.pos (he.trans (mul_comm p q)), Nat.gcd_comm (q-1)] at hQ
  have hper := (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr distinct)).mp ⟨hP,hQ⟩
  rw [← he] at hper
  have hd := Nat.gcd_pos_of_pos_left (q-1) (show 0 < p-1 by have := hp.two_le; omega)
  obtain ⟨bound, size, h | h⟩ := periodTest hk hd hper
  · exact evenCase k p q hk hp hq distinct he bound size h.1 h.2
  · exact oddCase k p q hk hp hq distinct he bound size h.1 h.2

end OMA.R_mse_4887134_R2_H1_R1_H1_R1
