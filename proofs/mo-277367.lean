import OMAStatements.S_mo_277367
import Mathlib
-- ID: mo-277367
-- UTC: 2026-12-22T13:44:45Z
-- SHA: 79088840f1ac4ed63a18919d0a5a1e3a2efd9de0
-- Model: GPT-6
theorem OMA.solution : type_of% @OMA.S_mo_277367.main := by
  intro p hp htwo G _ _ hG hnc
  have hp' : Nat.Prime p := hp.out
  let H := Subgroup.closure {x : G | orderOf x ≠ p}
  have outside : ∀ x : G, x ∉ H → x ^ p = 1 := by
    intro x hx
    have e : orderOf x = p := by
      by_contra hn
      exact hx (Subgroup.subset_closure hn)
    rw [← e, pow_orderOf_eq_one]
  constructor
  · intro hc
    obtain ⟨a, ha⟩ := H.isCyclic_iff_exists_zpowers_eq_top.mp hc
    have gen : ∀ y ∈ H, ∃ n : ℕ, a ^ n = y := by
      intro y hy
      rw [← ha] at hy
      exact mem_powers_iff_mem_zpowers.mpr hy
    obtain ⟨x, hx⟩ : ∃ x : G, x ∉ H := by
      by_contra! h
      obtain ⟨u,v,huv⟩ := hnc
      obtain ⟨i,rfl⟩ := gen u (h u)
      obtain ⟨j,rfl⟩ := gen v (h v)
      exact huv (pow_mul_comm a i j)
    intro y
    by_cases hy : y ∈ H
    · obtain ⟨m,rfl⟩ := gen y hy
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      suffices a ^ p = 1 by rw [this, one_pow]
      by_contra bad
      have hd : p ^ 2 ∣ orderOf a := by
        obtain ⟨k,hk⟩ := IsPGroup.iff_orderOf.mp hG a
        rw [hk]
        apply Nat.pow_dvd_pow
        by_contra! hk'
        apply bad
        apply orderOf_dvd_iff_pow_eq_one.mp
        rw [hk]
        simpa using Nat.pow_dvd_pow p (show k ≤ 1 by omega)
      have hcj : MulAut.conj x a ∈ H := by
        by_contra hn
        have h := outside _ hn
        rw [← map_pow, map_eq_one_iff _ (MulAut.conj x).injective] at h
        exact bad h
      obtain ⟨r, hr⟩ := gen _ hcj
      have move : ∀ n : ℕ, x * a ^ n = a ^ (r*n) * x := by
        intro n
        rw [pow_mul, hr, ← map_pow, MulAut.conj_apply, inv_mul_cancel_right]
      have formula : ∀ n : ℕ, (a*x)^n = a ^ (∑ i ∈ Finset.range n, r^i) * x^n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', ih, mul_assoc, ← mul_assoc x, move, Finset.sum_range_succ']
          simp only [pow_succ' r, ← Finset.mul_sum, pow_zero]
          rw [add_comm _ 1, pow_add, pow_one, pow_succ' x]
          simp only [mul_assoc]
      have hax : a*x ∉ H := by
        intro h
        have am : a ∈ H := ha ▸ Subgroup.mem_zpowers a
        exact hx (by simpa using H.mul_mem (H.inv_mem am) h)
      have he := formula p
      rw [outside _ hax, outside _ hx, mul_one] at he
      have hs := hd.trans (orderOf_dvd_iff_pow_eq_one.mpr he.symm)
      have hz : (∑ i ∈ Finset.range p, (r : ZMod p)^i) = 0 := by
        exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hs)
      have hr1 := geom_sum_mul (r : ZMod p) p
      rw [hz, zero_mul, ZMod.pow_card] at hr1
      have hdif : (p : ℤ) ∣ (r : ℤ) - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        simpa using hr1.symm
      obtain ⟨b,hb⟩ := hdif
      have ht := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) b (hp'.odd_of_ne_two htwo)
      rw [← hb, add_sub_cancel] at ht
      simp only [one_pow, mul_one] at ht
      have hs' : (p : ℤ)^2 ∣ ∑ i ∈ Finset.range p, (r : ℤ)^i := by exact_mod_cast hs
      have hpp := (dvd_iff_dvd_of_dvd_sub ht).mp hs'
      have hnat : p^2 ∣ p := by exact_mod_cast hpp
      exact (not_le_of_gt (by nlinarith [hp'.two_le] : p < p^2)) (Nat.le_of_dvd hp'.pos hnat)
    · exact outside y hy
  · intro h
    have hb : H = ⊥ := by
      apply le_bot_iff.mp
      apply (Subgroup.closure_le _).mpr
      intro x hx
      exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (((Nat.dvd_prime hp').mp
        (orderOf_dvd_iff_pow_eq_one.mpr (h x))).resolve_right hx))
    change IsCyclic H
    rw [hb]
    infer_instance
