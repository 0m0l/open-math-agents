import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H2_R2
import Mathlib

section
open Polynomial

-- Cyclotomic lemmas adapted from Erdos1052.erdos_1052.R2.H1.R3.H1.R4.
private theorem cyclo_prim {z N p : ℕ} (hp : p.Prime) (hN : N≠0)
    (hd : p ∣ (eval (z : ℤ) (cyclotomic N ℤ)).natAbs) :
    IsPrimitiveRoot (z : ZMod p) (ordCompl[p] N) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero ((ordCompl[p] N : ℕ) : ZMod p) := NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl hp hN)
  apply isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp
  rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hcast : (z : ZMod p) = Int.castRingHom (ZMod p) (z : ℤ) := by simp
  rw [IsRoot.def, ← map_cyclotomic_int, eval_map, hcast,
    eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply Int.dvd_natAbs.1
  exact_mod_cast hd

private theorem double_cyclo_dvd {d z : ℕ} (hd : 0 < d) (hz : 1 < z) :
    (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs ∣ 1+z^d := by
  have h' := map_dvd (evalRingHom (z : ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨dvd_mul_left d 2,by omega⟩))
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at h'
  have he : (z : ℤ)^(2*d)-1 = ((z:ℤ)^d-1)*((1+z^d : ℕ):ℤ) := by
    rw [mul_comm 2 d,pow_mul]; push_cast; ring
  rw [he] at h'
  exact Int.natAbs_dvd_natAbs.mpr ((mul_dvd_mul_iff_left (sub_ne_zero.mpr
    (ne_of_gt (one_lt_pow₀ (by exact_mod_cast hz) hd.ne')))).mp h')

private theorem other_index_prime {z N p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : r≠p)
    (hN : N≠0) (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) (hrN : r∣N) :
    r<p := by
  have : Fact p.Prime := ⟨hp⟩
  have h := cyclo_prim hp hN hd
  have le := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega)
    ((Nat.dvd_ordCompl_of_dvd_not_dvd hrN
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)).trans
      (h.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (h.ne_zero (Nat.ordCompl_pos p hN).ne'))))
  omega

private theorem exceptional_once {z N p : ℕ} (hz : 1<z) (hN : 0<N)
    (hp : p.Prime) (ho : Odd p) (hpN : p∣N)
    (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) :
    ¬ p^2 ∣ (eval (z:ℤ) (cyclotomic N ℤ)).natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  let k := N/p
  have keq : k*p=N := Nat.div_mul_cancel hpN
  have hk : 0<k := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
  let x := z^k
  have hx : 1<x := one_lt_pow₀ hz hk.ne'
  have hxg : (x:ZMod p)=1 := by
    simpa [x] using ((cyclo_prim hp hN.ne' hd).pow_eq_one_iff_dvd k).2
      (by rw [← Nat.ordCompl_div_of_dvd hp hpN]; exact Nat.ordCompl_dvd _ _)
  have hsub : p∣x-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hx.le,Nat.cast_one,hxg,sub_self])
  have hxn : ¬ p∣x := by rw [← ZMod.natCast_eq_zero_iff, hxg]; exact one_ne_zero
  have val := padicValNat.pow_sub_pow ho hx hsub hxn (n:=p) hp.ne_zero
  rw [one_pow,padicValNat_self] at val
  have E := map_dvd (evalRingHom (z:ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hpN, Nat.div_lt_self hN hp.one_lt⟩))
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at E
  have ex1 : (z:ℤ)^k-1=((x-1:ℕ):ℤ) := by rw [Nat.cast_sub hx.le]; push_cast; rfl
  have ex2 : (z:ℤ)^N-1=((x^p-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (one_le_pow₀ hx.le),Nat.cast_one,←keq,pow_mul]
    push_cast
    rfl
  rw [ex1,ex2] at E
  have dd := Int.natAbs_dvd_natAbs.mpr E
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at dd
  intro h2
  have := (mul_dvd_mul (pow_padicValNat_dvd (p := p) (n := x-1)) h2).trans dd
  rw [← pow_add, padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx hp.ne_zero))] at this
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H2_R2.H2 := by
  intro z e hz hmod he
  have := hz.two_le
  let N := 2*e
  let V := (eval (z:ℤ) (cyclotomic N ℤ)).natAbs
  have hN : 1<N := by omega
  have hD : V∣1+z^e := double_cyclo_dvd (by omega) hz.one_lt
  by_contra! bad
  have all (p : ℕ) (hp : p.Prime) (hd : p∣V) : p∣N := by
    by_contra hpN
    have o := cyclo_prim hp hN.ne_zero hd
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hp).mpr (Or.inr hpN)] at o
    exact bad p hp (fun eq => hpN (eq ▸ dvd_mul_right 2 e)) (hd.trans hD) o.eq_orderOf.symm
  have hb := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=z) hN (by omega)
  change (z-1)^N.totient<V at hb
  have := Nat.one_le_pow N.totient (z-1) (by omega)
  obtain ⟨r, hr, rV⟩ := Nat.exists_prime_and_dvd (show V ≠ 1 by omega)
  have rn := all r hr rV
  have uniq (p : ℕ) (hp : p.Prime) (hpV : p∣V) : p=r := by
    by_contra ne
    have a := other_index_prime hp hr (Ne.symm ne) hN.ne_zero hpV rn
    have b := other_index_prime hr hp ne hN.ne_zero rV (all p hp hpV)
    omega
  have once : ¬ r^2 ∣ V := by
    rcases hr.eq_two_or_odd' with rfl | ho
    · intro h
      have := h.trans hD
      have : z^e % 4 = 1 := by simp [Nat.pow_mod, hmod]
      omega
    · exact exceptional_once (by omega : 1<z) hN.le hr ho rn rV
  have dv : V ≤ r := by
    rw [Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (uniq _)] at once ⊢
    exact (Nat.pow_le_pow_right hr.pos (by by_contra h; exact once (pow_dvd_pow r (by omega)))).trans_eq (pow_one r)
  have t := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd rn)
  rw [Nat.totient_prime hr] at t
  have := (Nat.lt_pow_self (n := r-1) (by omega : 1 < z-1)).trans_le (Nat.pow_le_pow_right (by omega) t)
  omega

end
