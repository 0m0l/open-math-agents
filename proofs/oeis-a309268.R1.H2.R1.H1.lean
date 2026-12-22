import OMAReductions.R_oeis_a309268_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

/-!
For m = abc with three prime factors, suppose a < b both pass Giuga.
Korselt and Giuga at b force b(b-1) to divide ac-1, so b < c.
Set h = (ab-1)/(c-1), with 0 < h < a. Both a and b divide
D = (h-1)(a+b)-h. Bounds force D = ab. Modulo each of a-1 and b-1
this yields c = h-2. Size forces c+2-h = b-1. Thus a-1 divides
b-1 and c-1, which is impossible since 0 < c-b = h-3 < a-1.

The unit group and Korselt lemmas below are taken from the merged
A309268 R1.H1 proof by KOTATOYADA.
-/

open OMA.S_oeis_a309268 ArithmeticFunction

private theorem unit_pow {m : ℕ} (hm : IsCarmichael m) (u : (ZMod m)ˣ) :
    u ^ (m - 1) = 1 := by
  have : NeZero m := ⟨by have := hm.1; omega⟩
  apply Units.ext
  have h := (ZMod.natCast_eq_natCast_iff _ _ m).mpr
    (hm.2.2 _ (ZMod.val_coe_unit_coprime u))
  simpa only [Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one, Units.val_pow_eq_pow_val,
    Units.val_one] using h

private theorem exponent_dvd {m : ℕ} (hm : IsCarmichael m) :
    carmichael m ∣ m - 1 := by
  rw [carmichael_eq_exponent (by have := hm.1; omega)]
  exact Monoid.exponent_dvd_of_forall_pow_eq_one (unit_pow hm)

private theorem prime_index_and_square {m p : ℕ} (hm : IsCarmichael m) (hp : p.Prime)
    (hpm : p ∣ m) : (p - 1) ∣ (m - 1) ∧ ¬ p ^ 2 ∣ m := by
  constructor
  · by_cases h : p = 2
    · subst p
      exact one_dvd _
    · have he : carmichael p = p - 1 := by
        simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp h
      rw [← he]
      exact (carmichael_dvd hpm).trans (exponent_dvd hm)
  · intro hsq
    have he : p ∣ carmichael (p ^ 2) := by
      by_cases h : p = 2
      · subst p
        rw [carmichael_two_pow_of_le_two (by decide : 2 ≤ 2)]
        decide
      · rw [carmichael_pow_of_prime_ne_two 2 hp h,
          Nat.totient_prime_pow hp (by decide : 0 < 2)]
        exact ⟨p - 1, by simp⟩
    have hd := he.trans ((carmichael_dvd hsq).trans (exponent_dvd hm))
    have hh : p ∣ m - (m - 1) := Nat.dvd_sub hpm hd
    rw [show m - (m - 1) = 1 by have := hm.1; omega] at hh
    exact hp.not_dvd_one hh

private theorem cofactor {m p t : ℕ} (hm : IsCarmichael m)
    (hp : p.Prime) (he : m = p*t) : p-1 ∣ t-1 := by
  have hd := (prime_index_and_square hm hp ⟨t,he⟩).1
  have h : m-1-(p-1)*t = t-1 := by
    have := hp.two_le
    rw [Nat.sub_mul,one_mul,← he]
    have := hm.1
    have : t ≤ m := Nat.le_of_dvd (by omega) ⟨p,he.trans (mul_comm _ _)⟩
    omega
  rw [← h]
  exact Nat.dvd_sub hd (dvd_mul_right _ _)

private theorem div_D {a b c h : ℤ} (ha : a ∣ b*c-1) (he : h*(c-1) = a*b-1) :
    a ∣ (h-1)*(a+b)-h := by
  obtain ⟨x,hx⟩ := ha
  refine ⟨h-1-b^2+h*x,?_⟩
  linear_combination h*hx - b*he

private theorem residue {a b c h : ℤ} (ha : a-1 ∣ b*c-1)
    (hd : (h-1)*(a+b)-h = a*b) : a-1 ∣ c+2-h := by
  have hb : a-1 ∣ b*(h-2)-1 := by
    refine ⟨b-h+1,?_⟩
    linear_combination hd
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨(h-2)*x-c*y,?_⟩
  linear_combination (h-2)*hx - c*hy

set_option maxHeartbeats 900000 in
private theorem obstruction {a b c h : ℤ} (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (cop : IsCoprime a b) (ga : a ∣ b*c-1) (gb : b ∣ a*c-1)
    (ka : a-1 ∣ b*c-1) (kb : b-1 ∣ a*c-1) (he : h*(c-1) = a*b-1) : False := by
  have hp : 0 < h := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ c-1 by omega)]
  have hu : h < a := by
    by_contra! hh
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ c-1 by omega)]
  have hdv : a*b ∣ (h-1)*(a+b)-h := by
    apply cop.mul_dvd (div_D ga he)
    rw [add_comm a b]
    exact div_D gb (by rw [mul_comm b]; exact he)
  have hh : 2 ≤ h := by
    by_contra! hn
    rw [show h = 1 by omega] at hdv
    have hm : a*b ∣ 1 := by simpa using hdv
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) hm
    nlinarith
  have hd : (h-1)*(a+b)-h = a*b := by
    have hl : 0 < (h-1)*(a+b)-h := by
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ h-1 by omega) (show 0 ≤ a+b by omega)]
    have hi : (h-1)*(a+b)-h < 2*(a*b) := by
      nlinarith [mul_le_mul_of_nonneg_right (show h-1 ≤ a by omega) (show 0 ≤ a+b by omega)]
    obtain ⟨z,hz⟩ := hdv
    have hpos : 0 < a*b := by nlinarith
    have hz1 : 0 < z := pos_of_mul_pos_right (by rwa [← hz]) hpos.le
    have hz2 : z < 2 := (mul_lt_mul_iff_right₀ hpos).mp (by rw [← hz,mul_comm _ (2:ℤ)]; exact hi)
    simpa [show z = 1 by omega] using hz
  have h3 : 3 ≤ h := by
    by_contra! hn
    rw [show h = 2 by omega] at hd
    nlinarith
  have hs : c < a+b := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn hp.le]
  have dva := residue ka hd
  have dvb := residue kb (by rw [add_comm b,mul_comm b]; exact hd)
  have hcb : c+2-h = b-1 := by
    obtain ⟨z,hz⟩ := dvb
    have hpos : 0 < b-1 := by omega
    have hz1 : 0 < z := pos_of_mul_pos_right (by rw [← hz]; omega) hpos.le
    have hz2 : z < 2 := (mul_lt_mul_iff_right₀ hpos).mp (by rw [← hz]; omega)
    rw [show z = 1 by omega,mul_one] at hz
    exact hz
  rw [hcb] at dva
  have hdiv : a-1 ∣ c-b := by
    have aux := dvd_sub ka (dvd_mul_of_dvd_left dva c)
    rw [show c-b = b*c-1-(b-1)*c-(b-1) by ring]
    exact dvd_sub aux dva
  have := Int.le_of_dvd (by omega : 0 < c-b) hdiv
  omega

private theorem triple {m a b c : ℕ} (hm : IsCarmichael m)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (hab : a < b)
    (hmul : m = a*b*c) (hga : a ∣ m/a-1) (hgb : b ∣ m/b-1) : False := by
  have ha := pa.two_le
  have hc := pc.two_le
  have ma : m = a*(b*c) := by rw [hmul]; ring
  have mb : m = b*(a*c) := by rw [hmul]; ring
  have ka := cofactor hm pa ma
  have kb := cofactor hm pb mb
  have kc := cofactor hm pc (show m = c*(a*b) by rw [hmul,mul_comm c])
  rw [ma,Nat.mul_div_cancel_left _ pa.pos] at hga
  rw [mb,Nat.mul_div_cancel_left _ pb.pos] at hgb
  have hbc : b < c := by
    have cop : b.Coprime (b-1) := (Nat.coprime_self_sub_right (by omega)).2 (by simp)
    have hdiv := cop.mul_dvd_of_dvd_of_dvd hgb kb
    have hle := Nat.le_of_dvd (show 0 < a*c-1 by
      have : 1 < a*c := by nlinarith
      omega) hdiv
    by_contra! h
    have hge := Nat.mul_le_mul (show a ≤ b-1 by omega) (show c ≤ b by omega)
    rw [mul_comm (b-1)] at hge
    have := Nat.mul_pos pa.pos pc.pos
    omega
  have hab1 : 1 ≤ a*b := by nlinarith
  have hac1 : 1 ≤ a*c := by nlinarith
  have hbc1 : 1 ≤ b*c := by nlinarith
  obtain ⟨h,hh⟩ := kc
  have he : (h : ℤ)*(c-1) = a*b-1 := by
    have hh' := congrArg (Nat.cast : ℕ → ℤ) hh
    rw [Nat.cast_sub hab1, Nat.cast_mul (c-1), Nat.cast_sub (show 1 ≤ c by omega)] at hh'
    push_cast at hh'
    rw [mul_comm]; exact hh'.symm
  have cast_dvd {x u v : ℕ} (h : x ∣ u*v-1) (hl : 1 ≤ u*v) :
      (x : ℤ) ∣ (u:ℤ)*v-1 := by
    have hd : (x : ℤ) ∣ ((u*v-1 : ℕ) : ℤ) := by exact_mod_cast h
    rwa [Nat.cast_sub hl,Nat.cast_one,Nat.cast_mul] at hd
  apply obstruction (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc)
    ((Nat.coprime_primes pa pb).mpr hab.ne).isCoprime
    (cast_dvd hga hbc1) (cast_dvd hgb hac1) _ _ he
  · have := cast_dvd ka hbc1
    rwa [Nat.cast_sub (show 1 ≤ a by omega),Nat.cast_one] at this
  · have := cast_dvd kb hac1
    rwa [Nat.cast_sub (show 1 ≤ b by omega),Nat.cast_one] at this

private theorem two {m p q : ℕ} (hm : IsCarmichael m)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (he : m = p*q) : False := by
  have := hp.two_le
  have := hq.two_le
  have hl := Nat.le_of_dvd (by omega) (cofactor hm hp he)
  have hr := Nat.le_of_dvd (by omega) (cofactor hm hq (he.trans (mul_comm _ _)))
  omega

theorem OMA.solution : OMA.R_oeis_a309268_R1_H2_R1.H1 := by
  intro m hm hcard c hc hcm
  have hm0 : m ≠ 0 := by have := hm.1; omega
  have hsf : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hsq
    exact (prime_index_and_square hm hp (dvd_of_mul_right_dvd hsq)).2 (by rwa [sq])
  have cin : c ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hc,hcm,hm0⟩
  let S := m.primeFactors.erase c
  have hprod : (∏ x ∈ S, x) * c = m := (Finset.prod_erase_mul m.primeFactors
    (fun x => x) cin).trans (Nat.prod_primeFactors_of_squarefree hsf)
  have hS : S.card ≤ 2 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem cin]
    omega
  by_contra! hgood
  have info : ∀ p ∈ S, p.Prime ∧ p ≠ c ∧ p ∣ m/p-1 := by
    intro p hp
    obtain ⟨hne,hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp'
    exact ⟨pp,hne,hgood p pp hd hne⟩
  interval_cases hs : S.card
  · rw [Finset.card_eq_zero.mp hs,Finset.prod_empty,one_mul] at hprod
    exact hm.2.1 (hprod ▸ hc)
  · obtain ⟨a,hs⟩ := Finset.card_eq_one.mp hs
    obtain ⟨pa,hne,_⟩ := info a (by simp [hs])
    rw [hs,Finset.prod_singleton] at hprod
    exact two hm pa hc hne hprod.symm
  · obtain ⟨a,b,hne,hs⟩ := Finset.card_eq_two.mp hs
    obtain ⟨pa,_,hga⟩ := info a (by simp [hs])
    obtain ⟨pb,_,hgb⟩ := info b (by simp [hs])
    rw [hs,Finset.prod_insert (by simpa using hne),Finset.prod_singleton] at hprod
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact triple hm pa pb hc hab hprod.symm hga hgb
    · rw [mul_comm a b] at hprod
      exact triple hm pb pa hc hba hprod.symm hgb hga
