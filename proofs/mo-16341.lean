import OMAStatements.S_mo_16341

namespace OMA.S_mo_16341

private theorem three_mod_four_factor (d : ℕ) (hd : d%4=3) :
    ∃ p, p.Prime ∧ p%4=3 ∧ p ∣ d := by
  induction d using Nat.recOnMul with
  | zero => norm_num at hd
  | one => norm_num at hd
  | prime p hp => exact ⟨p,hp,hd,dvd_rfl⟩
  | mul a b ha hb =>
    by_cases h : a%4=3
    · obtain ⟨p,hp,h3,hpa⟩ := ha h
      exact ⟨p,hp,h3,dvd_mul_of_dvd_left hpa b⟩
    · have h' : b%4=3 := by
        rw [Nat.mul_mod] at hd
        have h1 := Nat.mod_lt a (by decide : 0 < 4)
        have h2 := Nat.mod_lt b (by decide : 0 < 4)
        interval_cases a%4 <;> interval_cases b%4 <;> omega
      obtain ⟨p,hp,h3,hpb⟩ := hb h'
      exact ⟨p,hp,h3,dvd_mul_of_dvd_right hpb a⟩

private theorem odd_impossible (k n : ℕ) (hn : 0 < n)
    (h : ((2*k+1:ℕ):ℤ)^2-1 ∣ (3:ℤ)^(2*k+1)+((n.factorial:ℤ)-2)^(2*k+1)) : False := by
  have hd : (4:ℤ) ∣ ((2*k+1:ℕ):ℤ)^2-1 := ⟨(k:ℤ)^2+k,by push_cast; ring⟩
  by_cases h1 : n=1
  · subst n
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (hd.trans h)
    push_cast at hh
    norm_num [pow_succ,pow_mul,show (3:ZMod 4)^2=1 by decide,
      show ((1:ZMod 4)-2)^2=1 by decide] at hh
    rw [show (9:ZMod 4)=1 by decide,one_pow,one_mul] at hh
    exact (by decide : (3:ZMod 4)+ -1≠0) hh
  · have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ((by decide : (2:ℤ) ∣ 4).trans (hd.trans h))
    have hfac : (n.factorial:ZMod 2)=0 := by
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial (by decide) (by omega))
    push_cast at hh
    rw [hfac] at hh
    norm_num at hh
    rw [show (3:ZMod 2)=1 by decide,show (-2:ZMod 2)=0 by decide,one_pow,zero_pow (by omega : 2*k+1≠0),add_zero] at hh
    exact one_ne_zero hh

private theorem factorial_eq_two_case (k n : ℕ) (hk : 0 < k) (hn : 0 < n)
    (h : ((2*k:ℕ):ℤ)^2-1 ∣ (3:ℤ)^(2*k)+((n.factorial:ℤ)-2)^(2*k)) : n=2 := by
  let d := (2*k)^2-1
  have hp1 : 1 ≤ (2*k)^2 := Nat.succ_le_of_lt (pow_pos (by omega : 0 < 2*k) 2)
  have hd : d+1=(2*k)^2 := Nat.sub_add_cancel hp1
  have hd4 : d%4=3 := by
    have hh : d+1=4*(k^2) := hd.trans (by ring)
    omega
  obtain ⟨p,hp,hp4,hpd⟩ := three_mod_four_factor d hd4
  let : Fact p.Prime := ⟨hp⟩
  have hcast : (d:ℤ)=((2*k:ℕ):ℤ)^2-1 := by
    dsimp [d]; rw [Nat.cast_sub hp1]; push_cast; ring
  have hp' : (p:ℤ) ∣ ((2*k:ℕ):ℤ)^2-1 := hcast ▸ (by exact_mod_cast hpd : (p:ℤ) ∣ (d:ℤ))
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hp'.trans h)
  push_cast at he
  have hs : ((3:ZMod p)^k)^2+(((n.factorial:ZMod p)-2)^k)^2=0 := by convert he using 1; ring
  have hp3 : p=3 := by
    by_contra hne
    have h3 : (3:ZMod p)≠0 := by
      intro hz
      exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hz)))
    have hpow : (3:ZMod p)^k≠0 := pow_ne_zero _ h3
    have hw : IsSquare (-1:ZMod p) := by
      refine ⟨((n.factorial:ZMod p)-2)^k/3^k,?_⟩
      field_simp
      linear_combination -hs
    have := (FiniteField.isSquare_neg_one_iff.mp hw)
    simp [ZMod.card,hp4] at this
  have h3zero : (3:ZMod p)=0 := (ZMod.natCast_eq_zero_iff 3 p).mpr (hp3 ▸ dvd_rfl)
  rw [h3zero,zero_pow (by omega : 2*k≠0),zero_add] at he
  have hz := sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)
  have hb : (p:ℤ) ∣ (n.factorial:ℤ)-2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    (by push_cast; exact sub_eq_zero.mpr hz)
  rw [hp3] at hb
  by_contra h2
  by_cases h1 : n=1
  · norm_num [h1] at hb
  · have hfac : (3:ℤ) ∣ (n.factorial:ℤ) := by
      exact_mod_cast Nat.dvd_factorial (by decide : 0 < 3) (by omega : 3 ≤ n)
    omega

private theorem power_case {m : ℕ} (hm : 2 ≤ m) (h : (m:ℤ)^2-1 ∣ (3:ℤ)^m) : m=2 := by
  by_contra hh
  have he : ((m-1)*(m+1):ℕ) ∣ 3^m := by
    have hc : (((m-1)*(m+1):ℕ):ℤ)=(m:ℤ)^2-1 := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega)]; push_cast; ring
    exact_mod_cast hc ▸ h
  have hl := (Nat.dvd_prime_pow Nat.prime_three).mp ((dvd_mul_right (m-1) (m+1)).trans he)
  have hr := (Nat.dvd_prime_pow Nat.prime_three).mp ((dvd_mul_left (m+1) (m-1)).trans he)
  obtain ⟨a,_,ha⟩ := hl
  obtain ⟨b,_,hb⟩ := hr
  have h1 : a≠0 := by rintro rfl; simp at ha; omega
  have h2 : b≠0 := by rintro rfl; simp at hb; omega
  have h3 : 3 ∣ m-1 := ha ▸ dvd_pow_self 3 h1
  have h4 : 3 ∣ m+1 := hb ▸ dvd_pow_self 3 h2
  omega

end OMA.S_mo_16341
open OMA.S_mo_16341

theorem OMA.solution : type_of% @OMA.S_mo_16341.main := by
  intro m n hm hn
  constructor
  · intro h
    rcases Nat.even_or_odd m with he|ho
    · obtain ⟨k,hk⟩ := he
      have heq : m=2*k := by omega
      rw [heq] at h hm ⊢
      have h2 := factorial_eq_two_case k n (by omega) hn h
      subst n
      have hp : ((2*k:ℕ):ℤ)^2-1 ∣ (3:ℤ)^(2*k) := by
        simpa [zero_pow (by omega : 2*k≠0)] using h
      exact ⟨power_case (by omega) hp,rfl⟩
    · obtain ⟨k,rfl⟩ := ho
      exact (odd_impossible k n hn h).elim
  · rintro ⟨rfl,rfl⟩
    decide
