import OMAReductions.R_OeisA2326_conjecture2_R2

/-!
# Reduction of `OeisA2326.conjecture2.R2.H2` via Lifting the Exponent (LTE)

We prove that for any odd prime `p`:
1. `OeisA2326.a ((p ^ m - 1) / 2) = orderOf (2 : ZMod (p ^ m))`.
2. By Lifting the Exponent, if `¬ p ^ 3 ∣ 2 ^ (p - 1) - 1`, then
   `OeisA2326.a ((p ^ (k + 1) - 1) / 2) = p * OeisA2326.a ((p ^ k - 1) / 2)` for every `k ≥ 2`.
3. By direct verification, no odd prime `p ≤ 1000` is a Wieferich prime (`¬ p ^ 2 ∣ 2 ^ (p - 1) - 1`),
   discharging the entire `p ≤ 1000` (with `k > 1000`) regime.
4. Every non-Wieferich prime (`¬ p ^ 2 ∣ 2 ^ (p - 1) - 1`) satisfies `¬ p ^ 3 ∣ 2 ^ (p - 1) - 1`.

Thus `OeisA2326.conjecture2.R2.H2` reduces to showing no Wieferich prime `p > 1000` satisfies
`p ^ 3 ∣ 2 ^ (p - 1) - 1`, split at `10 ^ 6` into the bounded computational range (`H1`) and
the open asymptotic tail (`H2`).
-/

-- Reduction OeisA2326.conjecture2.R2.H2.R1 of step OeisA2326.conjecture2.R2.H2
-- Credit: @ACabrejas

namespace OMA.R_OeisA2326_conjecture2_R2_H2_R1

private lemma a_pow_eq_orderOf {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    OeisA2326.a ((p ^ m - 1) / 2) = orderOf (2 : ZMod (p ^ m)) := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hpm_odd : Odd (p ^ m) := hp_odd.pow
  have h_eq : 2 * ((p ^ m - 1) / 2) + 1 = p ^ m := by
    obtain ⟨t, ht⟩ := hpm_odd
    omega
  unfold OeisA2326.a
  rw [h_eq]

private lemma zmod_pow_two_eq_one_iff_dvd {n e : ℕ} :
    (2 : ZMod n) ^ e = 1 ↔ n ∣ 2 ^ e - 1 := by
  rw [← sub_eq_zero]
  have h1 : (1 : ℕ) ≤ 2 ^ e := Nat.one_le_two_pow
  have hcast : ((2 ^ e - 1 : ℕ) : ZMod n) = (2 : ZMod n) ^ e - 1 := by
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  rw [← hcast, ZMod.natCast_eq_zero_iff]

private lemma orderOf_two_pos {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    0 < orderOf (2 : ZMod (p ^ m)) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hcop : Nat.Coprime 2 (p ^ m) := by
    refine Nat.Coprime.pow_right m ?_
    refine (Nat.prime_two.coprime_iff_not_dvd).mpr (fun h => ?_)
    rcases (Nat.dvd_prime hp).mp h with h1 | h2
    · norm_num at h1
    · exact hp2 h2.symm
  have hunit : IsUnit (2 : ZMod (p ^ m)) := (ZMod.isUnit_iff_coprime 2 (p ^ m)).mpr hcop
  exact orderOf_pos_iff.mpr hunit.isOfFinOrder

private lemma orderOf_pow_dvd {p a b : ℕ} (hab : a ≤ b) :
    orderOf (2 : ZMod (p ^ a)) ∣ orderOf (2 : ZMod (p ^ b)) := by
  rw [orderOf_dvd_iff_pow_eq_one, zmod_pow_two_eq_one_iff_dvd]
  have hpow : (2 : ZMod (p ^ b)) ^ orderOf (2 : ZMod (p ^ b)) = 1 := pow_orderOf_eq_one _
  rw [zmod_pow_two_eq_one_iff_dvd] at hpow
  exact dvd_trans (Nat.pow_dvd_pow p hab) hpow

private lemma lte_step {p k d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hdvd : p ^ k ∣ 2 ^ d - 1) (hndvd : ¬ p ^ (k + 1) ∣ 2 ^ d - 1) :
    p ^ (k + 1) ∣ 2 ^ (d * p) - 1 ∧ ¬ p ^ (k + 2) ∣ 2 ^ (d * p) - 1 := by
  obtain ⟨c, hc⟩ := hdvd
  have hnc : ¬ p ∣ c := by
    intro hpc
    apply hndvd
    obtain ⟨c', rfl⟩ := hpc
    refine ⟨c', ?_⟩
    rw [hc]
    ring
  have h2d : 2 ^ d = c * p ^ k + 1 := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [mul_comm] at hc
    omega
  have hmul : 2 ^ (d * p) = (c * p ^ k + 1) ^ p := by
    rw [pow_mul, h2d]
  have hbin : (c * p ^ k + 1) ^ p =
      1 + c * p ^ (k + 1) + ∑ j ∈ Finset.Ico 2 (p + 1), (c * p ^ k) ^ j * p.choose j := by
    rw [add_pow]
    have hp2' : 2 ≤ p := hp.two_le
    have hsplit : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0 : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 (p + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    have h1 : (1 : ℕ) ∉ Finset.Ico 2 (p + 1) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert h0, Finset.sum_insert h1]
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right,
      pow_one, Nat.choose_one_right, Nat.cast_id]
    have hpow1 : c * p ^ k * p = c * p ^ (k + 1) := by ring
    rw [hpow1, ← add_assoc]
  have hS : p ^ (k + 2) ∣ ∑ j ∈ Finset.Ico 2 (p + 1), (c * p ^ k) ^ j * p.choose j := by
    refine Finset.dvd_sum (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    have hj2 : 2 ≤ j := hj.1
    rw [mul_pow, ← pow_mul]
    by_cases hk1 : k = 1
    · subst hk1
      by_cases hj_eq : j = 2
      · subst hj_eq
        have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
        have hch : p ∣ p.choose 2 := Nat.Prime.dvd_choose_self hp (by norm_num) hp_gt2
        have h1 : p ^ 3 ∣ p ^ (1 * 2) * p.choose 2 := by
          obtain ⟨q, hq⟩ := hch
          refine ⟨q, ?_⟩
          rw [hq]
          ring
        exact dvd_trans h1 (by
          rw [mul_assoc]
          exact dvd_mul_left _ _)
      · have hj3 : 3 ≤ j := by omega
        have h1 : p ^ 3 ∣ p ^ (1 * j) := Nat.pow_dvd_pow p (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
    · have hk2 : 2 ≤ k := by omega
      have h1 : p ^ (k + 2) ∣ p ^ (k * j) := Nat.pow_dvd_pow p (by nlinarith)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
  have hsub : 2 ^ (d * p) - 1 =
      c * p ^ (k + 1) + ∑ j ∈ Finset.Ico 2 (p + 1), (c * p ^ k) ^ j * p.choose j := by
    rw [hmul, hbin, add_assoc, Nat.add_sub_cancel_left]
  rw [hsub]
  refine ⟨dvd_add (dvd_mul_left _ _) (dvd_trans (Nat.pow_dvd_pow p (by omega)) hS), ?_⟩
  intro hbad
  have hdvd_c : p ^ (k + 2) ∣ c * p ^ (k + 1) := (Nat.dvd_add_left hS).mp hbad
  rw [pow_succ'] at hdvd_c
  have hpos : 0 < p ^ (k + 1) := pow_pos hp.pos _
  exact hnc ((Nat.mul_dvd_mul_iff_right hpos).mp hdvd_c)

private lemma orderOf_succ_of_not_dvd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hndvd : ¬ p ^ (k + 1) ∣ 2 ^ orderOf (2 : ZMod (p ^ k)) - 1) :
    orderOf (2 : ZMod (p ^ (k + 1))) = p * orderOf (2 : ZMod (p ^ k)) ∧
      ¬ p ^ (k + 2) ∣ 2 ^ orderOf (2 : ZMod (p ^ (k + 1))) - 1 := by
  set dk := orderOf (2 : ZMod (p ^ k))
  set dk1 := orderOf (2 : ZMod (p ^ (k + 1)))
  have hdk_dvd : p ^ k ∣ 2 ^ dk - 1 := by
    rw [← zmod_pow_two_eq_one_iff_dvd]
    exact pow_orderOf_eq_one _
  have hstep := lte_step hp hp2 hk hdk_dvd hndvd
  have hdk1_dvd_pdk : dk1 ∣ p * dk := by
    rw [orderOf_dvd_iff_pow_eq_one, zmod_pow_two_eq_one_iff_dvd, mul_comm]
    exact hstep.1
  have hdk_dvd_dk1 : dk ∣ dk1 := orderOf_pow_dvd (by omega)
  have hdk1_eq : dk1 = p * dk := by
    obtain ⟨m, hm⟩ := hdk_dvd_dk1
    rw [hm, mul_comm p dk] at hdk1_dvd_pdk
    have hdk_pos : 0 < dk := orderOf_two_pos hp hp2
    have hm_dvd_p : m ∣ p := (Nat.mul_dvd_mul_iff_left hdk_pos).mp hdk1_dvd_pdk
    rcases hp.eq_one_or_self_of_dvd m hm_dvd_p with rfl | rfl
    · exfalso
      apply hndvd
      have hpow1 : (2 : ZMod (p ^ (k + 1))) ^ dk1 = 1 := pow_orderOf_eq_one _
      rw [zmod_pow_two_eq_one_iff_dvd, hm, mul_one] at hpow1
      exact hpow1
    · rw [hm, mul_comm]
  refine ⟨hdk1_eq, ?_⟩
  rw [hdk1_eq, mul_comm]
  exact hstep.2

private lemma base_not_dvd_of_not_cube_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hncube : ¬ p ^ 3 ∣ 2 ^ (p - 1) - 1) :
    ¬ p ^ 3 ∣ 2 ^ orderOf (2 : ZMod (p ^ 2)) - 1 := by
  set d1 := orderOf (2 : ZMod p)
  set d2 := orderOf (2 : ZMod (p ^ 2))
  have hd1_dvd_p1 : d1 ∣ p - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have : Fact p.Prime := ⟨hp⟩
    refine ZMod.pow_card_sub_one_eq_one (by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact hp.ne_one h1
      · exact hp2 h2)
  by_cases hp2_dvd : p ^ 2 ∣ 2 ^ d1 - 1
  · have hd2_dvd_d1 : d2 ∣ d1 := by
      rw [orderOf_dvd_iff_pow_eq_one, zmod_pow_two_eq_one_iff_dvd]
      exact hp2_dvd
    have hd1_dvd_d2 : d1 ∣ d2 := by
      have h := orderOf_pow_dvd (p := p) (a := 1) (b := 2) (by norm_num)
      rw [pow_one] at h
      exact h
    have hd2_eq : d2 = d1 := Nat.dvd_antisymm hd2_dvd_d1 hd1_dvd_d2
    intro hbad
    apply hncube
    rw [hd2_eq] at hbad
    obtain ⟨m, hm⟩ := hd1_dvd_p1
    have hdvd_pow : 2 ^ d1 - 1 ∣ 2 ^ (p - 1) - 1 := by
      rw [hm, ← zmod_pow_two_eq_one_iff_dvd, pow_mul,
        zmod_pow_two_eq_one_iff_dvd.mpr dvd_rfl, one_pow]
    exact dvd_trans hbad hdvd_pow
  · have hp2_dvd' : ¬ p ^ (1 + 1) ∣ 2 ^ orderOf (2 : ZMod (p ^ 1)) - 1 := by
      rw [pow_one]
      exact hp2_dvd
    exact (orderOf_succ_of_not_dvd hp hp2 (by norm_num) hp2_dvd').2

private lemma conjecture2_of_not_cube_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hncube : ¬ p ^ 3 ∣ 2 ^ (p - 1) - 1) :
    ∀ k : ℕ, 2 ≤ k → OeisA2326.a ((p ^ (k + 1) - 1) / 2) = p * OeisA2326.a ((p ^ k - 1) / 2) := by
  have hbase : ¬ p ^ 3 ∣ 2 ^ orderOf (2 : ZMod (p ^ 2)) - 1 :=
    base_not_dvd_of_not_cube_dvd hp hp2 hncube
  have hind : ∀ k : ℕ, 2 ≤ k →
      orderOf (2 : ZMod (p ^ (k + 1))) = p * orderOf (2 : ZMod (p ^ k)) ∧
      ¬ p ^ (k + 1) ∣ 2 ^ orderOf (2 : ZMod (p ^ k)) - 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨(orderOf_succ_of_not_dvd hp hp2 (by norm_num) hbase).1, hbase⟩
    | succ k hk ih =>
      have hnext := orderOf_succ_of_not_dvd hp hp2 (by omega) ih.2
      have hsucc := orderOf_succ_of_not_dvd hp hp2 (by omega) hnext.2
      exact ⟨hsucc.1, hnext.2⟩
  intro k hk
  rw [a_pow_eq_orderOf hp hp2, a_pow_eq_orderOf hp hp2]
  exact (hind k hk).1

private lemma modPow_eq :
    ∀ f a e m : ℕ, e < 2 ^ f → 1 < m →
      Nat.rec (fun _ _ _ => 1)
        (fun _ rec a e m =>
          if e = 0 then 1 % m
          else
            let h := rec a (e / 2) m
            let sq := (h * h) % m
            if e % 2 = 0 then sq else (a * sq) % m)
        f a e m = (a ^ e) % m := by
  intro f
  induction f with
  | zero =>
    intro a e m he hm
    have he0 : e = 0 := by simpa using he
    subst he0
    simpa using (Nat.mod_eq_of_lt hm).symm
  | succ f ih =>
    intro a e m he hm
    change (if e = 0 then 1 % m
      else
        let h := Nat.rec (fun _ _ _ => 1)
          (fun _ rec a e m =>
            if e = 0 then 1 % m
            else
              let h := rec a (e / 2) m
              let sq := (h * h) % m
              if e % 2 = 0 then sq else (a * sq) % m) f a (e / 2) m
        let sq := (h * h) % m
        if e % 2 = 0 then sq else (a * sq) % m) = (a ^ e) % m
    by_cases he0 : e = 0
    · subst he0
      simp
    · rw [if_neg he0]
      have he2 : e / 2 < 2 ^ f := by
        rw [pow_succ'] at he
        omega
      have hrec := ih a (e / 2) m he2 hm
      dsimp only
      rw [hrec]
      by_cases heven : e % 2 = 0
      · rw [if_pos heven]
        have he_eq : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he_eq, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · rw [if_neg heven]
        have he_eq : e = 1 + (e / 2 + e / 2) := by omega
        conv_rhs => rw [he_eq, pow_add, pow_one, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

private lemma small_primes_non_wieferich :
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 1000 → ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  let mp : ℕ → ℕ → ℕ → ℕ :=
    Nat.rec (fun _ _ _ => 1)
      (fun _ rec a e m =>
        if e = 0 then 1 % m
        else
          let h := rec a (e / 2) m
          let sq := (h * h) % m
          if e % 2 = 0 then sq else (a * sq) % m)
      10
  have h0 : ∀ p ∈ (Finset.Icc 3 31).filter Nat.Prime, (2 ^ (p - 1)) % (p ^ 2) ≠ 1 := by decide
  have h1 : ∀ p ∈ Finset.Icc 32 250,
      (∃ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), p % d = 0) ∨
        mp 2 (p - 1) (p ^ 2) ≠ 1 := by
    set_option maxRecDepth 4096 in decide
  have h2 : ∀ p ∈ Finset.Icc 251 500,
      (∃ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), p % d = 0) ∨
        mp 2 (p - 1) (p ^ 2) ≠ 1 := by
    set_option maxRecDepth 4096 in decide
  have h3 : ∀ p ∈ Finset.Icc 501 750,
      (∃ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), p % d = 0) ∨
        mp 2 (p - 1) (p ^ 2) ≠ 1 := by
    set_option maxRecDepth 4096 in decide
  have h4 : ∀ p ∈ Finset.Icc 751 1000,
      (∃ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), p % d = 0) ∨
        mp 2 (p - 1) (p ^ 2) ≠ 1 := by
    set_option maxRecDepth 4096 in decide
  intro p hp hp2 hp1000
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp2_gt1 : 1 < p ^ 2 := by nlinarith
  have hne_pow : (2 ^ (p - 1)) % (p ^ 2) ≠ 1 := by
    by_cases hle31 : p ≤ 31
    · exact h0 p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hle31⟩, hp⟩)
    · have hgt31 : 32 ≤ p := by omega
      have hdisj :
          (∃ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), p % d = 0) ∨
            mp 2 (p - 1) (p ^ 2) ≠ 1 := by
        by_cases ha : p ≤ 250
        · exact h1 p (Finset.mem_Icc.mpr ⟨hgt31, ha⟩)
        · by_cases hb : p ≤ 500
          · exact h2 p (Finset.mem_Icc.mpr ⟨by omega, hb⟩)
          · by_cases hc : p ≤ 750
            · exact h3 p (Finset.mem_Icc.mpr ⟨by omega, hc⟩)
            · exact h4 p (Finset.mem_Icc.mpr ⟨by omega, hp1000⟩)
      have hne_mp : mp 2 (p - 1) (p ^ 2) ≠ 1 := by
        rcases hdisj with ⟨d, hd_mem, hd_mod⟩ | hne
        · exfalso
          have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero hd_mod
          have hd_bounds : 2 ≤ d ∧ d ≤ 31 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
            omega
          rcases hp.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl <;> omega
        · exact hne
      dsimp only [mp] at hne_mp
      rw [modPow_eq 10 2 (p - 1) (p ^ 2) (by omega) hp2_gt1] at hne_mp
      exact hne_mp
  intro hdvd
  apply hne_pow
  have h1le : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hmod : (2 ^ (p - 1) - 1) % (p ^ 2) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hadd : 2 ^ (p - 1) = (2 ^ (p - 1) - 1) + 1 := by omega
  rw [hadd, Nat.add_mod, hmod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp2_gt1]

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → p ≤ 10 ^ 6 → p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ p ^ 3 ∣ 2 ^ (p - 1) - 1

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ^ 6 < p → p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ p ^ 3 ∣ 2 ^ (p - 1) - 1

theorem main : H1 → H2 → OMA.R_OeisA2326_conjecture2_R2.H2 := by
  intro h1 h2 k hk p hp hp2 _
  have hncube : ¬ p ^ 3 ∣ 2 ^ (p - 1) - 1 := by
    by_cases hwie : p ^ 2 ∣ 2 ^ (p - 1) - 1
    · by_cases hp1000 : p ≤ 1000
      · exact False.elim (small_primes_non_wieferich p hp hp2 hp1000 hwie)
      · by_cases hp106 : p ≤ 10 ^ 6
        · exact h1 p hp (by omega) hp106 hwie
        · exact h2 p hp (by omega) hwie
    · intro h3
      exact hwie (dvd_trans (Nat.pow_dvd_pow p (by omega)) h3)
  exact conjecture2_of_not_cube_dvd hp hp2 hncube k hk

end OMA.R_OeisA2326_conjecture2_R2_H2_R1
