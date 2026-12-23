import OMAStatements.S_mo_387071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  intro G _ _ a b hrel
  have ha : a = 1 := by
    set c := b⁻¹ * a * b with hc
    have hk : ∀ k : ℕ, c ^ k * a * (c ^ k)⁻¹ = a ^ 2 ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        calc c ^ (k + 1) * a * (c ^ (k + 1))⁻¹ = c * (c ^ k * a * (c ^ k)⁻¹) * c⁻¹ := by group
          _ = (c * a * c⁻¹) ^ 2 ^ k := by rw [ih, conj_pow]
          _ = _ := by rw [hrel, ← pow_mul, pow_succ']
    have hn : c ^ orderOf a = 1 := by
      simpa [hc] using conj_pow (a := b⁻¹) (b := a) (i := orderOf a)
    have h := hk (orderOf a)
    rw [hn] at h
    have h1 : a ^ 1 = a ^ 2 ^ orderOf a := by simpa using h
    have h2 := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 (pow_eq_pow_iff_modEq.1 h1)
    set n := orderOf a
    have hn0 : 0 < n := orderOf_pos a
    have : n = 1 := by
      by_contra hne
      have pp := Nat.minFac_prime hne
      have hp2 : n.minFac ≠ 2 := fun h2' => by
        have := (h2' ▸ n.minFac_dvd).trans h2
        have := dvd_pow_self 2 hn0.ne'
        have := Nat.one_le_two_pow (n := n)
        omega
      have hg : n.gcd (n.minFac - 1) = 1 := by
        by_contra hg
        have := pp.two_le
        have := Nat.gcd_pos_of_pos_left (n.minFac - 1) hn0
        have := Nat.minFac_le_of_dvd (by omega) (Nat.gcd_dvd_left n (n.minFac - 1))
        have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n (n.minFac - 1))
        omega
      have := Nat.dvd_gcd ((n.minFac_dvd).trans h2) ((Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).1 (Nat.ModEq.pow_card_sub_one_eq_one pp ((Nat.coprime_primes Nat.prime_two pp).2 hp2.symm)).symm)
      rw [Nat.pow_sub_one_gcd_pow_sub_one, hg] at this
      exact pp.one_lt.ne' (Nat.dvd_one.1 this)
    exact orderOf_eq_one_iff.1 this
  refine ⟨ha, fun hcl => isCyclic_iff_exists_zpowers_eq_top.2 ⟨b, ?_⟩⟩
  rwa [ha, Subgroup.closure_insert_one, ← Subgroup.zpowers_eq_closure] at hcl
