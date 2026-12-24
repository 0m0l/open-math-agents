import OMAStatements.S_arxiv_2206_00958
import Mathlib

namespace P2206

theorem gcd_odd (k' l' g : ℕ) (hcop : Nat.Coprime k' l') (ho : Odd l') :
    Nat.gcd (2 * (g * k')) (g * l') = g := by
  rw [show 2 * (g * k') = g * (2 * k') by ring, Nat.gcd_mul_left]
  have h2 : Nat.Coprime 2 l' := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
    (fun h => by obtain ⟨j, rfl⟩ := ho; omega)
  rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.mul h2 hcop), mul_one]

theorem gcd_even (k' l' g : ℕ) (hcop : Nat.Coprime k' l') (he : Even l') :
    Nat.gcd (2 * (g * k')) (g * l') = g * 2 ∧ Odd k' := by
  obtain ⟨m, hm⟩ := he
  have hl : l' = 2 * m := by omega
  subst hl
  constructor
  · rw [show 2 * (g * k') = g * (2 * k') by ring, Nat.gcd_mul_left, Nat.gcd_mul_left]
    have : Nat.Coprime k' m := Nat.Coprime.coprime_mul_left_right hcop
    rw [Nat.Coprime.gcd_eq_one this]
  · rcases Nat.even_or_odd k' with h | h
    · exfalso
      obtain ⟨j, hj⟩ := h
      have h2 : 2 ∣ Nat.gcd k' (2 * m) := Nat.dvd_gcd ⟨j, by omega⟩ ⟨m, rfl⟩
      rw [Nat.Coprime.gcd_eq_one hcop] at h2
      omega
    · exact h

end P2206

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00958.main := by
  intro p k l hp hk hl
  have hp2 := hp.two_le
  refine ⟨Nat.pow_sub_one_gcd_pow_sub_one p k l, ?_⟩
  set g := Nat.gcd k l with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hk
  have hcop0 : Nat.Coprime (k / g) (l / g) := Nat.coprime_div_gcd_div_gcd hg0
  obtain ⟨k', hk'⟩ : g ∣ k := Nat.gcd_dvd_left k l
  obtain ⟨l', hl'⟩ : g ∣ l := Nat.gcd_dvd_right k l
  have ek : k / g = k' := by rw [hk', Nat.mul_div_cancel_left _ hg0]
  have el : l / g = l' := by rw [hl', Nat.mul_div_cancel_left _ hg0]
  rw [ek] at hcop0
  rw [el] at hcop0 ⊢
  set d := Nat.gcd (p ^ k + 1) (p ^ l - 1) with hd
  have hdk : d ∣ p ^ k + 1 := Nat.gcd_dvd_left _ _
  have hdl : d ∣ p ^ l - 1 := Nat.gcd_dvd_right _ _
  have hpl1 : 1 ≤ p ^ l := Nat.one_le_pow _ _ (by omega)
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
  have hk1 : ((p : ZMod d)) ^ k = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (p ^ k + 1) d).2 hdk
    push_cast at h
    linear_combination h
  have hl1 : ((p : ZMod d)) ^ l = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (p ^ l - 1) d).2 hdl
    rw [Nat.cast_sub hpl1] at h
    push_cast at h
    linear_combination h
  have h2k : ((p : ZMod d)) ^ (2 * k) = 1 := by
    rw [mul_comm, pow_mul, hk1]; norm_num
  have hgl : ((p : ZMod d)) ^ (Nat.gcd (2 * k) l) = 1 := pow_gcd_eq_one.2 ⟨h2k, hl1⟩
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have two_dvd_of : ((p : ZMod d)) ^ g = 1 → d ∣ 2 := by
    intro hu
    have : ((p : ZMod d)) ^ k = 1 := by rw [hk', pow_mul, hu, one_pow]
    rw [hk1] at this
    have h2 : ((2 : ℕ) : ZMod d) = 0 := by
      push_cast
      linear_combination -this
    exact (ZMod.natCast_eq_zero_iff 2 d).1 h2
  refine ⟨fun ho hp2' => ?_, fun ho hpo => ?_, fun he => ?_⟩
  · have hgg : Nat.gcd (2 * k) l = g := by rw [hk', hl']; exact P2206.gcd_odd k' l' g hcop0 ho
    rw [hgg] at hgl
    have h2 := two_dvd_of hgl
    subst hp2'
    have hodd : Odd (2 ^ k + 1) := by
      have : Even (2 ^ k) := (Nat.even_pow.2 ⟨even_two, hk.ne'⟩)
      exact this.add_one
    have hdodd : Odd d := Odd.of_dvd_nat hodd hdk
    have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    rcases hdodd with ⟨j, hj⟩
    omega
  · have hgg : Nat.gcd (2 * k) l = g := by rw [hk', hl']; exact P2206.gcd_odd k' l' g hcop0 ho
    rw [hgg] at hgl
    have h2 := two_dvd_of hgl
    have e1 : 2 ∣ p ^ k + 1 := by
      have : Odd (p ^ k) := hpo.pow
      exact (this.add_one).two_dvd
    have e2 : 2 ∣ p ^ l - 1 := by
      have : Odd (p ^ l) := hpo.pow
      obtain ⟨j, hj⟩ := this
      exact ⟨j, by omega⟩
    exact Nat.dvd_antisymm h2 (Nat.dvd_gcd e1 e2)
  · obtain ⟨hgg, hko⟩ : Nat.gcd (2 * k) l = g * 2 ∧ Odd k' := by
      rw [hk', hl']; exact P2206.gcd_even k' l' g hcop0 he
    rw [hgg, pow_mul] at hgl
    -- u = p^g satisfies u^2 = 1 and u^k' = -1
    have hu : ((p : ZMod d)) ^ g = -1 := by
      obtain ⟨j, hj⟩ := hko
      have : ((p : ZMod d)) ^ k = ((p : ZMod d)) ^ g * ((((p : ZMod d)) ^ g) ^ 2) ^ j := by
        rw [hk', hj, pow_mul, pow_succ, pow_mul, mul_comm]
      rw [hgl, one_pow, mul_one, hk1] at this
      exact this.symm
    have hdvd1 : d ∣ p ^ g + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).1
      push_cast
      rw [hu]; ring
    have hdvd2 : p ^ g + 1 ∣ d := by
      apply Nat.dvd_gcd
      · have := (Odd.nat_add_dvd_pow_add_pow (p ^ g) 1 hko)
        rwa [one_pow, ← pow_mul, ← hk'] at this
      · obtain ⟨m, hm⟩ := he
        have hl2 : l = (2 * g) * m := by rw [hl', hm]; ring
        have hpg : 1 ≤ p ^ g := Nat.one_le_pow _ _ (by omega)
        have h1 : p ^ g + 1 ∣ p ^ (2 * g) - 1 := by
          refine ⟨p ^ g - 1, ?_⟩
          have e := Nat.sq_sub_sq (p ^ g) 1
          rw [one_pow] at e
          rw [show p ^ (2 * g) = (p ^ g) ^ 2 by ring, e]
        have h2 : p ^ (2 * g) - 1 ∣ p ^ l - 1 := by
          rw [hl2]
          have := Nat.sub_dvd_pow_sub_pow (p ^ (2 * g)) 1 m
          rwa [one_pow, ← pow_mul] at this
        exact dvd_trans h1 h2
    exact Nat.dvd_antisymm hdvd1 hdvd2
