import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H3_R1.H2 := by
  intro n q hn hq hlarge hodd hdvd
  let p := (q + 1).factorization 2
  have poweq : 2 ^ p = q + 1 := by
    simpa only [hodd, mul_one] using Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  have hp : p.Prime := by
    have hne : p ≠ 1 := by intro h; rw [h, pow_one] at poweq; omega
    exact (Nat.prime_of_pow_sub_one_prime (a := 2) hne (by rw [poweq]; simpa using hq)).2
  have logeq : Nat.log 2 (q + 1) = p := by
    exact (congrArg (Nat.log 2) poweq.symm).trans (Nat.log_pow (by decide : 1 < 2) p)
  dsimp only
  rw [logeq]
  refine ⟨?_, poweq.symm⟩
  let m := ordCompl[2] n
  have qm : q ∣ m := by
    have h2 : ¬2 ∣ q := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
      omega
    obtain ⟨t,ht⟩ := hdvd
    unfold m
    rw [ht, Nat.ordCompl_mul, (Nat.ordCompl_eq_self_iff_zero_or_not_dvd q Nat.prime_two).mpr (Or.inr h2)]
    exact dvd_mul_right _ _
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  have localOrd : orderOf (2 : ZMod q) = p := by
    apply orderOf_eq_prime
    · have eq := congrArg (fun a : ℕ => (a : ZMod q)) poweq
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self,
        Nat.cast_one, zero_add] using eq
    · intro heq
      have bad : (1 : ZMod q) = 0 := by linear_combination heq
      exact one_ne_zero bad
  have cm : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two hn.ne'
  have pos : 0 < m := Nat.ordCompl_pos 2 hn.ne'
  letI : NeZero m := ⟨pos.ne'⟩
  have unitpow : (2 : ZMod m) ^ m.totient = 1 := by
    have h := congrArg (fun x : (ZMod m)ˣ => x.val) (ZMod.pow_totient (ZMod.unitOfCoprime 2 cm))
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using h
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, (Nat.pos_of_dvd_of_pos
    (orderOf_dvd_of_pow_eq_one unitpow) (Nat.totient_pos.mpr pos)).ne'⟩
  have h := orderOf_map_dvd (ZMod.castHom qm (ZMod q)).toMonoidHom (2 : ZMod m)
  change orderOf (ZMod.castHom qm (ZMod q) 2) ∣ orderOf (2 : ZMod m) at h
  rwa [map_ofNat, localOrd] at h
