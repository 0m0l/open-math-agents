import OMAReductions.R_mo_439695_R2_H2_R1

theorem OMA.solution : OMA.R_mo_439695_R2_H2_R1.H1 := by
  intro G _ _ p q r hp hq hr _ hoq hor hpq _ hrp hpOnce _ _ hnormal _ _ hb _
  obtain ⟨b, hbOrder, hbReal⟩ := hb
  have hodd : Odd (orderOf b) := by
    rw [hbOrder]
    exact hoq.mul hor
  have hcop : (orderOf b).Coprime p := by
    rw [hbOrder]
    have hqp : q.Coprime p := by simpa using Nat.coprime_pow_primes 1 1 hq hp hpq.symm
    have hrp' : r.Coprime p := by simpa using Nat.coprime_pow_primes 1 1 hr hp hrp
    exact hqp.mul_left hrp'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := hnormal
  let R : Subgroup G := P
  let : R.Normal := hP
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hlow := (hp.dvd_iff_one_le_factorization hn).mp
    (show p ∣ Nat.card G from by simpa only [Nat.card_eq_fintype_card] using hpOnce.1)
  have hhigh : ¬ 2 ≤ (Nat.card G).factorization p := by
    intro h
    apply hpOnce.2
    simpa only [Nat.card_eq_fintype_card] using (hp.pow_dvd_iff_le_factorization hn).mpr h
  have hfactor : (Nat.card G).factorization p = 1 := by omega
  have hcard : Nat.card R = p := by
    change Nat.card P = p
    rw [P.card_eq_multiplicity, hfactor, pow_one]
  let : IsCyclic R := isCyclic_of_card_dvd_prime hcard.dvd
  let e := IsCyclic.mulAutMulEquiv R
  let f := e.toMonoidHom.comp (MulAut.conjNormal (H := R))
  obtain ⟨u, hu⟩ := hbReal
  have hinv : f b = (f b)⁻¹ := by
    have hm : f u * f b * (f u)⁻¹ = (f b)⁻¹ := by
      simpa only [map_mul, map_inv] using congrArg f hu
    rwa [mul_comm (f u) (f b), mul_assoc, mul_inv_cancel, mul_one] at hm
  have hsq : f b ^ 2 = 1 := by
    calc
      f b ^ 2 = f b * f b := pow_two _
      _ = f b * (f b)⁻¹ := congrArg (fun t => f b * t) hinv
      _ = 1 := mul_inv_cancel _
  have hpow : f b ^ orderOf b = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hf : f b = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    hodd.coprime_two_left (orderOf_dvd_of_pow_eq_one hsq) (orderOf_dvd_of_pow_eq_one hpow))
  have hconj : MulAut.conjNormal (H := R) b = 1 := by
    apply e.injective
    change f b = e 1
    rw [hf, map_one]
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := R) p hcard.symm.dvd
  have hxG : orderOf (x : G) = p :=
    (orderOf_injective R.subtype Subtype.coe_injective x).trans hx
  have hcomm : Commute b (x : G) := by
    have hh : b * (x : G) * b⁻¹ = (x : G) := by
      rw [← MulAut.conjNormal_apply, hconj]
      rfl
    have hh' := congrArg (fun t : G => t * b) hh
    change b * (x : G) = (x : G) * b
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh'
  refine ⟨b * (x : G), ?_⟩
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hxG]), hxG, hbOrder]
  rw [Nat.mul_comm (q * r) p, ← Nat.mul_assoc]
