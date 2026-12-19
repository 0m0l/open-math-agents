import OMAStatements.S_mo_140147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_140147.main := by
  intro a b hab hn
  have hg0 : (⟨a, b⟩ : GaussianInt) ≠ 0 := by
    intro h
    have ha : a = 0 := congrArg Zsqrtd.re h
    have hb : b = 0 := congrArg Zsqrtd.im h
    subst ha hb
    norm_num at hn
  have hnormg : (⟨a, b⟩ : GaussianInt).norm = a ^ 2 + b ^ 2 := by
    rw [Zsqrtd.norm_def]; ring
  -- a prime factor of g has prime norm
  have key : ∀ π : GaussianInt, Prime π → π ∣ (⟨a, b⟩ : GaussianInt) →
      Nat.Prime π.norm.natAbs := by
    intro π hπ hdvd
    set n := π.norm.natAbs with hndef
    have hπ0 : π ≠ 0 := hπ.ne_zero
    have hn0 : n ≠ 0 := by
      rw [hndef, Int.natAbs_ne_zero]
      exact (GaussianInt.norm_pos.2 hπ0).ne'
    have hn1 : n ≠ 1 := by
      rw [hndef]; intro h; exact hπ.not_unit (Zsqrtd.norm_eq_one_iff.1 h)
    have hcast : (n : GaussianInt) = π * star π := by
      rw [← Zsqrtd.norm_eq_mul_conj]
      have : ((n : ℤ) : GaussianInt) = (π.norm : GaussianInt) := by
        rw [hndef, GaussianInt.abs_natCast_norm]
      rw [← this]; push_cast; rfl
    have hdn : π ∣ (n : GaussianInt) := ⟨star π, hcast⟩
    rw [← Nat.prod_primeFactorsList hn0, Nat.cast_list_prod, hπ.dvd_prod_iff] at hdn
    obtain ⟨_, hmem, hdq⟩ := hdn
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hmem
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    obtain ⟨x, hx⟩ := hdq
    have hnorm := congrArg (fun z : GaussianInt => z.norm.natAbs) hx
    simp only [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_natCast] at hnorm
    have hdiv : n ∣ q ^ 2 := ⟨x.norm.natAbs, by rw [sq, hnorm]⟩
    obtain ⟨i, hi, hni⟩ := (Nat.dvd_prime_pow hqp).1 hdiv
    interval_cases i
    · simp at hni; exact absurd hni hn1
    · simpa [hni] using hqp
    · exfalso
      have hnorm' : q * q = n * x.norm.natAbs := hnorm
      rw [hni] at hnorm'
      have hx1 : x.norm.natAbs = 1 := by
        have hq0 : 0 < q * q := Nat.mul_pos hqp.pos hqp.pos
        have : q * q * x.norm.natAbs = q * q * 1 := by rw [mul_one]; rw [sq] at hnorm'; exact hnorm'.symm
        exact Nat.eq_of_mul_eq_mul_left hq0 this
      have hxu : IsUnit x := Zsqrtd.norm_eq_one_iff.1 hx1
      have hqdvd : ((q : ℤ) : GaussianInt) ∣ ⟨a, b⟩ := by
        have : (q : GaussianInt) ∣ π := ⟨↑hxu.unit⁻¹, by
          rw [hx, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
        exact_mod_cast this.trans hdvd
      rw [Zsqrtd.intCast_dvd] at hqdvd
      have h1 : (q : ℤ) ∣ (Int.gcd a b : ℤ) := Int.dvd_coe_gcd hqdvd.1 hqdvd.2
      rw [hab] at h1
      have : q ∣ 1 := by exact_mod_cast h1
      exact hqp.one_lt.ne' (Nat.dvd_one.1 this)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, hf, hfa⟩ := UniqueFactorizationMonoid.exists_prime_factors _ hg0
    refine ⟨f.toList, fun π hπ => hf π (Multiset.mem_toList.1 hπ), ?_⟩
    rw [Multiset.prod_toList]
    exact hfa.symm
  · intro factors hprime hassoc
    have hdvd : ∀ π ∈ factors, π ∣ (⟨a, b⟩ : GaussianInt) := fun π hπ =>
      (List.dvd_prod hπ).trans hassoc.symm.dvd
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hp
      have hpp := key π (hprime π hπ) (hdvd π hπ)
      refine ⟨hpp, ?_⟩
      have hsq : (π.norm.natAbs : ℤ) = π.re ^ 2 + π.im ^ 2 := by
        rw [GaussianInt.abs_natCast_norm, Zsqrtd.norm_def]; ring
      have hmod : (π.norm.natAbs : ℤ) % 4 ≠ 3 := by
        rw [hsq]
        have h1 : π.re ^ 2 % 4 = 0 ∨ π.re ^ 2 % 4 = 1 := by
          rcases (by omega : π.re % 4 = 0 ∨ π.re % 4 = 1 ∨ π.re % 4 = 2 ∨ π.re % 4 = 3) with
            h' | h' | h' | h' <;> simp [pow_two, Int.mul_emod, h']
        have h2 : π.im ^ 2 % 4 = 0 ∨ π.im ^ 2 % 4 = 1 := by
          rcases (by omega : π.im % 4 = 0 ∨ π.im % 4 = 1 ∨ π.im % 4 = 2 ∨ π.im % 4 = 3) with
            h' | h' | h' | h' <;> simp [pow_two, Int.mul_emod, h']
        omega
      have hmod' : π.norm.natAbs % 4 ≠ 3 := by exact_mod_cast hmod
      rcases hpp.eq_two_or_odd with h2 | hodd
      · left; exact h2
      · right; omega
    · have hmul : ∀ L : List GaussianInt,
          (L.map (fun π => π.norm.natAbs)).prod = L.prod.norm.natAbs := by
        intro L
        induction L with
        | nil => simp
        | cons x L ih => simp [List.prod_cons, ih, Zsqrtd.norm_mul, Int.natAbs_mul]
      rw [hmul]
      obtain ⟨u, hu⟩ := hassoc
      rw [← hu, Zsqrtd.norm_mul, Int.natAbs_mul, Zsqrtd.norm_eq_one_iff.2 u.isUnit, mul_one,
        hnormg]
  · have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.2 hab
    have hb : IsCoprime b (a ^ 2 + b ^ 2) := by
      have : IsCoprime b (a ^ 2) := hcop.symm.pow_right
      have := this.add_mul_left_right b
      rwa [← sq] at this
    refine ⟨hb, ?_⟩
    set n := (a ^ 2 + b ^ 2).natAbs with hndef
    obtain ⟨u, v, huv⟩ := hb
    have h0 : ((a ^ 2 + b ^ 2 : ℤ) : ZMod n) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hndef]
      exact Int.natAbs_dvd.2 dvd_rfl
    have h1 : ((u : ZMod n)) * (b : ZMod n) = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod n)) huv
      push_cast at this h0
      rw [h0, mul_zero, add_zero] at this
      exact this
    have hunit : IsUnit (b : ZMod n) := isUnit_iff_exists_inv.2 ⟨(u : ZMod n), by rw [mul_comm]; exact h1⟩
    have h2 : (b : ZMod n) * (b : ZMod n)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hunit
    push_cast at h0
    linear_combination ((b : ZMod n)⁻¹) ^ 2 * h0 - ((b : ZMod n) * (b : ZMod n)⁻¹ + 1) * h2
