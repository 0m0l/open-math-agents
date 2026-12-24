import OMAStatements.S_mo_37212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_37212.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S N hN hsupp hv2 hv3 hv5
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    by_cases hk : k = 0
    · subst hk; simp
    · have hpN : p ∣ N := dvd_trans (dvd_pow_self p hk) hpk
      haveI : Fact p.Prime := ⟨hp⟩
      have hkle : k ≤ padicValNat p N := (padicValNat_dvd_iff_le (by omega : N ≠ 0)).mp hpk
      by_cases h2 : p = 2
      · subst h2
        exact dvd_trans (Nat.pow_dvd_pow 2 (le_trans hkle hv2)) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      · by_cases h3 : p = 3
        · subst h3
          exact dvd_trans (Nat.pow_dvd_pow 3 (le_trans hkle hv3)) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
        · have hp5 : 5 ≤ p := by
            have := hp.two_le
            by_contra hlt; push_neg at hlt
            interval_cases p
            · exact h2 rfl
            · exact h3 rfl
            · exact absurd hp (by decide)
          have hpS : p ∈ S := hsupp p hp hpN
          have hpF : p ∈ S.filter (fun q ↦ q.Prime ∧ 5 ≤ q) := Finset.mem_filter.mpr ⟨hpS, hp, hp5⟩
          have hk2 : k ≤ 2 := le_trans hkle (hv5 p hpS hp hp5)
          have hpd : p ∣ ∏ q ∈ S.filter (fun q ↦ q.Prime ∧ 5 ≤ q), q := Finset.dvd_prod_of_mem _ hpF
          exact dvd_trans (Nat.pow_dvd_pow p hk2)
            (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpd 2) _)
  · intro B hB
    have heq : {N : ℕ | N ∣ B} = (B.divisors : Set ℕ) := by
      ext N; simp [Nat.mem_divisors, show B ≠ 0 by omega]
    rw [heq]
    exact ⟨B.divisors.finite_toSet, by rw [Nat.card_coe_set_eq]; exact Set.ncard_coe_finset B.divisors⟩
  · intro S b hS hb hsupp
    have hprod_pos : 0 < ∏ p ∈ S, p ^ padicValNat p b :=
      Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _
    have h1 : b ∣ ∏ p ∈ S, p ^ padicValNat p b := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro q k hq hqk
      by_cases hk : k = 0
      · subst hk; simp
      · have hqS : q ∈ S := hsupp q hq (dvd_trans (dvd_pow_self q hk) hqk)
        haveI : Fact q.Prime := ⟨hq⟩
        have hkle : k ≤ padicValNat q b := (padicValNat_dvd_iff_le (by omega : b ≠ 0)).mp hqk
        exact dvd_trans (Nat.pow_dvd_pow q hkle) (Finset.dvd_prod_of_mem _ hqS)
    have h2 : (∏ p ∈ S, p ^ padicValNat p b) ∣ b := by
      clear hsupp hprod_pos h1
      induction S using Finset.induction_on with
      | empty => simp
      | insert p T hpT ih =>
        rw [Finset.prod_insert hpT]
        have hp_prime : p.Prime := hS p (Finset.mem_insert_self p T)
        have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime (p ^ padicValNat p b) (∏ q ∈ T, q ^ padicValNat q b) := by
          refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun q hq ↦ ?_)
          have hne : p ≠ q := fun heq ↦ hpT (heq ▸ hq)
          exact ((Nat.coprime_primes hp_prime (hT q hq)).mpr hne).pow_right _
        have : Fact p.Prime := ⟨hp_prime⟩
        exact hcop.mul_dvd_of_dvd_of_dvd ((padicValNat_dvd_iff_le (by omega : b ≠ 0)).mpr le_rfl) (ih hT)
    exact Nat.dvd_antisymm h1 h2
  · intro A B a b u v hu hv hcop_a hcop_b heq p hp
    have huQ : (u : ℚ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
    have hvQ : (v : ℚ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
    have hZ : b ^ 2 * (u : ℤ) ^ 3 =
        a ^ 3 * (v : ℤ) ^ 2 + A * a * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 + B * (u : ℤ) ^ 3 * (v : ℤ) ^ 2 := by
      have hQ : (b : ℚ) ^ 2 * (u : ℚ) ^ 3 =
          (a : ℚ) ^ 3 * (v : ℚ) ^ 2 + (A : ℚ) * (a : ℚ) * (u : ℚ) ^ 2 * (v : ℚ) ^ 2 +
            (B : ℚ) * (u : ℚ) ^ 3 * (v : ℚ) ^ 2 := by
        field_simp [huQ, hvQ] at heq
        linarith
      exact_mod_cast hQ
    have hnat_eq : b.natAbs ^ 2 * u ^ 3 =
        (a ^ 3 * (v : ℤ) ^ 2 + (u : ℤ) ^ 2 * (v : ℤ) ^ 2 * (A * a + B * (u : ℤ))).natAbs := by
      have h1 : ((b ^ 2 * (u : ℤ) ^ 3).natAbs) = b.natAbs ^ 2 * u ^ 3 := by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
      rw [← h1, hZ]; congr 1; ring
    haveI : Fact p.Prime := ⟨hp⟩
    have hiff : p ∣ u ↔ p ∣ v := by
      constructor
      · intro hpu
        have hpa : ¬ p ∣ a.natAbs := fun hpa ↦
          hp.not_dvd_one (hcop_a ▸ Nat.dvd_gcd hpa hpu)
        have hpaZ : ¬ (p : ℤ) ∣ a := fun h ↦ hpa (Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr h))
        have hdvdZ : (p : ℤ) ∣ a ^ 3 * (v : ℤ) ^ 2 := by
          have hpuZ : (p : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hpu
          have : a ^ 3 * (v : ℤ) ^ 2 = (u : ℤ) * (b ^ 2 * (u : ℤ) ^ 2 - A * a * (u : ℤ) * (v : ℤ) ^ 2 - B * (u : ℤ) ^ 2 * (v : ℤ) ^ 2) := by
            linarith [hZ]
          rw [this]; exact dvd_mul_of_dvd_left hpuZ _
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hp_int.dvd_or_dvd hdvdZ with h1 | h2
        · exact absurd (hp_int.dvd_of_dvd_pow h1) hpaZ
        · exact Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow h2)
      · intro hpv
        have hpb : ¬ p ∣ b.natAbs := fun hpb ↦
          hp.not_dvd_one (hcop_b ▸ Nat.dvd_gcd hpb hpv)
        have hpbZ : ¬ (p : ℤ) ∣ b := fun h ↦ hpb (Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr h))
        have hdvdZ : (p : ℤ) ∣ b ^ 2 * (u : ℤ) ^ 3 := by
          have hpvZ : (p : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr hpv
          have : b ^ 2 * (u : ℤ) ^ 3 = (v : ℤ) ^ 2 * (a ^ 3 + A * a * (u : ℤ) ^ 2 + B * (u : ℤ) ^ 3) := by
            linarith [hZ]
          rw [this]; exact dvd_mul_of_dvd_left (dvd_pow hpvZ (by decide)) _
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hp_int.dvd_or_dvd hdvdZ with h1 | h2
        · exact absurd (hp_int.dvd_of_dvd_pow h1) hpbZ
        · exact Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow h2)
    have hval : 3 * padicValNat p u = 2 * padicValNat p v := by
      by_cases hpu : p ∣ u
      · have hpv : p ∣ v := hiff.mp hpu
        have hpa : ¬ p ∣ a.natAbs := fun hpa ↦ hp.not_dvd_one (hcop_a ▸ Nat.dvd_gcd hpa hpu)
        have hpb : ¬ p ∣ b.natAbs := fun hpb ↦ hp.not_dvd_one (hcop_b ▸ Nat.dvd_gcd hpb hpv)
        set ru := padicValNat p u
        set rv := padicValNat p v
        have hru_pos : 1 ≤ ru :=
          (padicValNat_dvd_iff_le (by omega : u ≠ 0)).mp (by simpa using hpu : p ^ 1 ∣ u)
        have hrv_pos : 1 ≤ rv :=
          (padicValNat_dvd_iff_le (by omega : v ≠ 0)).mp (by simpa using hpv : p ^ 1 ∣ v)
        have hle1 : 3 * ru ≤ 2 * rv := by
          by_contra hgt; push_neg at hgt
          have hd_lhs : (p : ℤ) ^ (2 * rv + 1) ∣ b ^ 2 * (u : ℤ) ^ 3 := by
            have hdu : p ^ ru ∣ u := pow_padicValNat_dvd
            have : p ^ (3 * ru) ∣ u ^ 3 := by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hdu 3
            have : p ^ (2 * rv + 1) ∣ u ^ 3 := dvd_trans (Nat.pow_dvd_pow p (by omega)) this
            exact dvd_mul_of_dvd_right (by exact_mod_cast this) _
          have hd_tail : (p : ℤ) ^ (2 * rv + 1) ∣ (u : ℤ) ^ 2 * (v : ℤ) ^ 2 * (A * a + B * (u : ℤ)) := by
            have hdu : p ^ ru ∣ u := pow_padicValNat_dvd
            have hdv : p ^ rv ∣ v := pow_padicValNat_dvd
            have hd1 : p ^ (2 * ru + 2 * rv) ∣ u ^ 2 * v ^ 2 := by
              rw [pow_add]
              exact mul_dvd_mul (by rw [mul_comm 2 ru, pow_mul]; exact pow_dvd_pow_of_dvd hdu 2)
                (by rw [mul_comm 2 rv, pow_mul]; exact pow_dvd_pow_of_dvd hdv 2)
            have hd2 : p ^ (2 * rv + 1) ∣ u ^ 2 * v ^ 2 := dvd_trans (Nat.pow_dvd_pow p (by omega)) hd1
            exact dvd_mul_of_dvd_left (by exact_mod_cast hd2) _
          have hd_a3 : (p : ℤ) ^ (2 * rv + 1) ∣ a ^ 3 * (v : ℤ) ^ 2 := by
            have : a ^ 3 * (v : ℤ) ^ 2 = b ^ 2 * (u : ℤ) ^ 3 - (u : ℤ) ^ 2 * (v : ℤ) ^ 2 * (A * a + B * (u : ℤ)) := by
              linarith [hZ]
            rw [this]; exact dvd_sub hd_lhs hd_tail
          have hdv_exact : (p : ℤ) ^ (2 * rv) ∣ (v : ℤ) ^ 2 := by
            have hdv : p ^ rv ∣ v := pow_padicValNat_dvd
            have : p ^ (2 * rv) ∣ v ^ 2 := by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hdv 2
            exact_mod_cast this
          have hdv_base : p ^ rv ∣ v := pow_padicValNat_dvd
          obtain ⟨v', hv'⟩ := hdv_base
          have hpv' : ¬ p ∣ v' := fun h ↦ by
            have hd : p ^ (rv + 1) ∣ v := by
              rw [hv', pow_succ]; exact mul_dvd_mul_left _ h
            have : rv + 1 ≤ rv := (padicValNat_dvd_iff_le (by omega : v ≠ 0)).mp hd
            omega
          have hrew : a ^ 3 * (v : ℤ) ^ 2 = (p : ℤ) ^ (2 * rv) * (a ^ 3 * (v' : ℤ) ^ 2) := by
            rw [hv']; push_cast; ring
          rw [hrew, pow_succ] at hd_a3
          have hne0 : ((p : ℤ) ^ (2 * rv)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
          have hd_rem : (p : ℤ) ∣ a ^ 3 * (v' : ℤ) ^ 2 :=
            (mul_dvd_mul_iff_left hne0).mp hd_a3
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases hp_int.dvd_or_dvd hd_rem with h1 | h2
          · exact hpa (by
              have := hp_int.dvd_of_dvd_pow h1
              exact Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr this))
          · exact hpv' (Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow h2))
        have hle2 : 2 * rv ≤ 3 * ru := by
          by_contra hgt; push_neg at hgt
          have hd_a3 : (p : ℤ) ^ (3 * ru + 1) ∣ a ^ 3 * (v : ℤ) ^ 2 := by
            have hdv : p ^ rv ∣ v := pow_padicValNat_dvd
            have : p ^ (2 * rv) ∣ v ^ 2 := by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hdv 2
            exact dvd_mul_of_dvd_right (by exact_mod_cast dvd_trans (Nat.pow_dvd_pow p (by omega)) this) _
          have hd_tail : (p : ℤ) ^ (3 * ru + 1) ∣ (u : ℤ) ^ 2 * (v : ℤ) ^ 2 * (A * a + B * (u : ℤ)) := by
            have hdu : p ^ ru ∣ u := pow_padicValNat_dvd
            have hdv : p ^ rv ∣ v := pow_padicValNat_dvd
            have hd1 : p ^ (2 * ru + 2 * rv) ∣ u ^ 2 * v ^ 2 := by
              rw [pow_add]
              exact mul_dvd_mul (by rw [mul_comm 2 ru, pow_mul]; exact pow_dvd_pow_of_dvd hdu 2)
                (by rw [mul_comm 2 rv, pow_mul]; exact pow_dvd_pow_of_dvd hdv 2)
            exact dvd_mul_of_dvd_left (by exact_mod_cast dvd_trans (Nat.pow_dvd_pow p (by omega)) hd1) _
          have hd_lhs : (p : ℤ) ^ (3 * ru + 1) ∣ b ^ 2 * (u : ℤ) ^ 3 := by
            have : b ^ 2 * (u : ℤ) ^ 3 = a ^ 3 * (v : ℤ) ^ 2 + (u : ℤ) ^ 2 * (v : ℤ) ^ 2 * (A * a + B * (u : ℤ)) := by
              linarith [hZ]
            rw [this]; exact dvd_add hd_a3 hd_tail
          have hdu_base : p ^ ru ∣ u := pow_padicValNat_dvd
          obtain ⟨u', hu'⟩ := hdu_base
          have hpu' : ¬ p ∣ u' := fun h ↦ by
            have hd : p ^ (ru + 1) ∣ u := by
              rw [hu', pow_succ]; exact mul_dvd_mul_left _ h
            have : ru + 1 ≤ ru := (padicValNat_dvd_iff_le (by omega : u ≠ 0)).mp hd
            omega
          have hrew : b ^ 2 * (u : ℤ) ^ 3 = (p : ℤ) ^ (3 * ru) * (b ^ 2 * (u' : ℤ) ^ 3) := by
            rw [hu']; push_cast; ring
          rw [hrew, pow_succ] at hd_lhs
          have hne0 : ((p : ℤ) ^ (3 * ru)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
          have hd_rem : (p : ℤ) ∣ b ^ 2 * (u' : ℤ) ^ 3 := (mul_dvd_mul_iff_left hne0).mp hd_lhs
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases hp_int.dvd_or_dvd hd_rem with h1 | h2
          · exact hpb (by
              have := hp_int.dvd_of_dvd_pow h1
              exact Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr this))
          · exact hpu' (Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow h2))
        omega
      · have hpv : ¬ p ∣ v := fun hv' ↦ hpu (hiff.mpr hv')
        rw [padicValNat.eq_zero_of_not_dvd hpu, padicValNat.eq_zero_of_not_dvd hpv]
    exact ⟨hiff, hval, padicValNat p v - padicValNat p u, by omega, by omega⟩
