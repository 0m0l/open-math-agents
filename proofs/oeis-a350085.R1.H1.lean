import OMAReductions.R_oeis_a350085_R1

-- Credit: @GearoidDC. OEIS A350085, reduction R1 by @tarnhold.
open OMA.S_oeis_a350085
namespace OddMultiplier

-- The twice-odd classification used in R1, via a single odd prime extraction.
private theorem shape {x : ℕ} (big : 4 < x.totient) (h : x.totient % 4 = 2) :
    ∃ q a : ℕ, q.Prime ∧ x.totient = q^a * (q-1) := by
  rcases x.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨b, rfl⟩ | ⟨q,hq,hqx,ho⟩
  · by_cases hb : b < 3
    · exfalso; interval_cases b <;> revert big <;> decide
    have hd := Nat.totient_dvd_of_dvd (pow_dvd_pow 2 (show 3 ≤ b by omega))
    rw [show Nat.totient (2^3) = 4 by decide] at hd
    omega
  have hx : x ≠ 0 := by rintro rfl; simp at big
  obtain ⟨e,y,hny,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx q hq.ne_one
  have he0 : 0 < e := by
    by_contra! hh
    rw [show e = 0 by omega, pow_zero, one_mul] at he
    exact hny (he ▸ hqx)
  have ht : x.totient = q^(e-1)*(q-1)*y.totient := by
    rw [he, Nat.totient_mul ((hq.coprime_iff_not_dvd.mpr hny).pow_left _),
        Nat.totient_prime_pow hq he0]
  have hy : Odd y.totient := by
    by_contra hn
    have heven : 2 ∣ y.totient := by rw [Nat.odd_iff] at hn; omega
    have hq2 : 2 ∣ q-1 := by rw [Nat.odd_iff] at ho; omega
    have hd : 4 ∣ x.totient := by
      rw [ht]
      exact mul_dvd_mul (dvd_mul_of_dvd_right hq2 _) heven
    omega
  rw [Nat.odd_totient_iff_eq_one.mp hy, mul_one] at ht
  exact ⟨q,e-1,hq,ht⟩

-- Force C*s^b+1 to retain the proper factor C*s+1 at a large exponent.
private theorem delayed (C s : ℕ) (hc : 0 < C) (hs : 2 ≤ s) :
    ∃ b : ℕ, C < s^b ∧ ¬ (C*s^b+1).Prime := by
  let D := C*s+1
  have hcD : s.Coprime D := (Nat.coprime_mul_right_add_right s 1 C).mpr (by simp)
  have hd : 1 < D := by unfold D; exact Nat.lt_add_of_pos_left (by positivity)
  have ht : 0 < D.totient := Nat.totient_pos.mpr (by omega)
  let b := D.totient*C+1
  have hb : C < b := by dsimp [b]; nlinarith
  have hpow : s^b ≡ s [MOD D] := by
    have hp := (Nat.ModEq.pow_totient hcD).pow C
    rw [one_pow, ← pow_mul] at hp
    simpa only [b, pow_succ, one_mul] using hp.mul_right s
  have hdvd : D ∣ C*s^b+1 := Nat.modEq_zero_iff_dvd.mp
    (((hpow.mul_left C).add_right 1).trans (dvd_refl D).modEq_zero_nat)
  refine ⟨b, lt_trans hb (lt_of_lt_of_le (Nat.lt_two_pow_self : b < 2^b)
    (Nat.pow_le_pow_left hs b)), ?_⟩
  intro hp
  have hl : D < C*s^b+1 := by
    have hs' : s < s^b := by
      simpa using Nat.pow_lt_pow_right (show 1 < s by omega) (show 1 < b by omega)
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hs' hc) 1
  rcases (Nat.dvd_prime hp).mp hdvd with hh | hh <;> omega

private theorem witness (m : ℕ) (hm : 3 ≤ m) (ho : m % 2 = 1) :
    ∃ k : ℕ, 1 < k ∧ IsTotient k ∧ ¬ IsTotient (m*k) := by
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨s,hs,hs4,hps⟩ : ∃ s : ℕ, s.Prime ∧ s % 4 = 3 ∧ p ≠ s := by
    by_cases h : p = 3
    · exact ⟨7,by decide,by decide,by omega⟩
    · exact ⟨3,by decide,by decide,h⟩
  have hs2 := hs.two_le
  let C := m*(s-1)
  have hc : 0 < C := Nat.mul_pos (by omega) (by omega)
  obtain ⟨b,hb,hn⟩ := delayed C s hc hs2
  have hpos : 0 < s^b := by positivity
  have hk : 1 < s^b*(s-1) := by nlinarith [show 2 ≤ s-1 by omega]
  refine ⟨s^b*(s-1),hk,⟨s^(b+1),Nat.totient_prime_pow_succ hs b⟩, ?_⟩
  rintro ⟨x,hx⟩
  have he : x.totient = C*s^b := by rw [hx]; unfold C; ring
  have hm4 : x.totient % 4 = 2 := by
    have hodd := Nat.odd_iff.mpr ho
    have hsodd : Odd s := by rw [Nat.odd_iff]; omega
    have ht := Nat.odd_iff.mp (hodd.mul (hsodd.pow : Odd (s^b)))
    rw [hx, ← mul_assoc, Nat.mul_mod, show (s-1)%4 = 2 by omega]
    omega
  obtain ⟨q,a,hq,ha⟩ := shape (show 4 < x.totient by rw [hx]; nlinarith) hm4
  rw [he] at ha
  by_cases heq : q = s
  · subst q
    have hm' : m*s^b = s^a := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < s-1 by omega)
      rw [← ha]; unfold C; ring
    have hpd : p ∣ s^a := hm' ▸ dvd_mul_of_dvd_left hpm (s^b)
    exact hps ((Nat.prime_dvd_prime_iff_eq hp hs).mp (hp.dvd_of_dvd_pow hpd))
  have hco := (Nat.coprime_primes hq hs).mpr heq
  have hlarge : s^b ∣ q-1 := by
    apply (hco.symm.pow b a).dvd_of_dvd_mul_left
    rw [← ha]; exact dvd_mul_left _ _
  have hq2 := hq.two_le
  have hl := Nat.le_of_dvd (show 0 < q-1 by omega) hlarge
  by_cases ha0 : a = 0
  · rw [ha0,pow_zero,one_mul] at ha
    exact hn (by rw [ha, Nat.sub_add_cancel (by omega)]; exact hq)
  have hd : q ∣ C*s^b := by
    rw [ha]; exact dvd_mul_of_dvd_left (dvd_pow_self q ha0) _
  have := Nat.le_of_dvd hc ((hco.pow_right b).dvd_of_dvd_mul_right hd)
  omega
end OddMultiplier

theorem OMA.solution : OMA.R_oeis_a350085_R1.H1 := by
  intro r e _ hr _ hm
  apply OddMultiplier.witness _ hm
  have ho : Odd r := by rw [Nat.odd_iff]; omega
  have hp := Nat.odd_iff.mp (ho.pow : Odd (r^(e-1)))
  have h : (r^(e-1)*(r-1)) % 4 = 2 := by
    rw [Nat.mul_mod, show (r-1)%4 = 2 by omega]
    omega
  omega
