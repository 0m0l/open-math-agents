import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R2

/-!
After removing powers of p from the numerator a, choose an auxiliary prime q
such that a divides q + 1 and p is a nonsquare modulo q. Euler's criterion
then gives q ∣ p^k + 1 for a suitable k. Writing a*x = q + 1 and q*y = p^k + 1
gives a*x*y = p^k + 1 + y, the desired three-term identity.
-/

private theorem prime_in_two_classes {m n t : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : m.Coprime n) (ht : t.Coprime n) (B : ℕ) :
    ∃ q > B, q.Prime ∧ m ∣ q + 1 ∧ q ≡ t [MOD n] := by
  obtain ⟨r, hrm, hrn⟩ := Nat.chineseRemainder h (m - 1) t
  have hr : r.Coprime (m * n) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_iff_gcd_eq_one, hrm.gcd_eq,
      Nat.coprime_iff_gcd_eq_one, hrn.gcd_eq]
    exact ⟨(Nat.coprime_self_sub_left hm).mpr (Nat.coprime_one_left _), ht⟩
  obtain ⟨q, hqB, hq, hqr⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B (Nat.mul_pos hm hn).ne' hr
  refine ⟨q, hqB, hq, ?_, (hqr.of_dvd (dvd_mul_left n m)).trans hrn⟩
  have hm' := ((hqr.of_dvd (dvd_mul_right m n)).trans hrm).add_right 1
  rw [Nat.sub_add_cancel hm] at hm'
  exact (hm'.dvd_iff dvd_rfl).mpr dvd_rfl

private theorem auxiliary_prime {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hc : p.Coprime a) :
    ∃ q > 4, q.Prime ∧ a ∣ q + 1 ∧ ¬IsSquare (p : ZMod q) := by
  by_cases hp2 : p = 2
  · subst p
    have hc8 : a.Coprime 8 := hc.symm.pow_right 3
    obtain ⟨q, hq4, hq, hd, hmod⟩ :=
      prime_in_two_classes ha (by decide : 0 < 8) hc8 (by decide : Nat.Coprime 3 8) 4
    let : Fact q.Prime := ⟨hq⟩
    refine ⟨q, hq4, hq, hd, ?_⟩
    have hq8 : q % 8 = 3 := hmod
    rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)]
    omega
  let : Fact p.Prime := ⟨hp⟩
  have hpc : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have h4a : (4 * a).Coprime p := ((hpc.pow_right 2).mul_right hc).symm
  have hchoose : ∀ t : ℕ, t.Coprime p →
      ∃ q > p + 4, q.Prime ∧ a ∣ q + 1 ∧ q % 4 = 3 ∧ (q : ZMod p) = t := by
    intro t ht
    obtain ⟨q, hqb, hq, hd, he⟩ :=
      prime_in_two_classes (by positivity) hp.pos h4a ht (p + 4)
    have hd4 := dvd_trans (dvd_mul_right 4 a) hd
    refine ⟨q, hqb, hq, dvd_trans (dvd_mul_left a 4) hd, by omega,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr he⟩
  by_cases hp4 : p % 4 = 1
  · obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by rwa [ZMod.ringChar_zmod_n])
    have huc : u.val.Coprime p := by
      apply Nat.Coprime.symm
      rw [hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
      exact fun h => hu ⟨0, by rw [h, mul_zero]⟩
    obtain ⟨q, hqb, hq, hd, _, he⟩ := hchoose u.val huc
    let : Fact q.Prime := ⟨hq⟩
    refine ⟨q, by omega, hq, hd, ?_⟩
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by omega : q ≠ 2),
      he, ZMod.natCast_zmod_val]
    exact hu
  · have hp3 : p % 4 = 3 := by
      have := hp.mod_two_eq_one_iff_ne_two.mpr hp2
      omega
    obtain ⟨q, hqb, hq, hd, hq3, he⟩ := hchoose 1 (Nat.coprime_one_left p)
    let : Fact q.Prime := ⟨hq⟩
    refine ⟨q, by omega, hq, hd, ?_⟩
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp3 hq3 (by omega)).mp
    rw [he, Nat.cast_one]
    exact ⟨1, by simp⟩

private theorem expansion_of_divisibilities {a q n : ℕ}
    (hq : 4 < q) (hn : q < n) (haq : a ∣ q + 1) (hqn : q ∣ n + 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨x, hx⟩ := haq
  obtain ⟨y, hy⟩ := hqn
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hx
    omega)
  have hy1 : 1 < y := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    omega
  have hyn : y < n := by
    have := Nat.mul_le_mul_right y (show 2 ≤ q by omega)
    omega
  have hn0 : 0 < n := by omega
  have hy0 : 0 < y := by omega
  refine ⟨x * y, x * n, x * n * y, Nat.mul_pos hx0 hy0,
    Nat.mul_lt_mul_of_pos_left hyn hx0, ?_, ?_⟩
  · simpa using Nat.mul_lt_mul_of_pos_left hy1 (Nat.mul_pos hx0 hn0)
  · have hid : a * x * y = n + 1 + y := by rw [← hx, add_mul, ← hy, one_mul]
    have hid' : (a : ℚ) * x * y = n + 1 + y := by exact_mod_cast hid
    push_cast
    field_simp
    linarith

private theorem power_expansion {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hc : p.Coprime a) :
    ∃ k x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / (p^k : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨q, hq4, hq, haq, hns⟩ := auxiliary_prime ha hp hc
  let : Fact q.Prime := ⟨hq⟩
  have he : (p : ZMod q) ^ (q / 2) = -1 := by
    have h := legendreSym.eq_pow q (p : ℤ)
    rw [(legendreSym.eq_neg_one_iff' q).mpr hns] at h
    simpa using h.symm
  -- The odd multiple keeps the residue -1 and makes the power larger than q.
  refine ⟨q / 2 * 3, expansion_of_divisibilities hq4 ?_ haq ?_⟩
  · exact (show q ≤ q / 2 * 3 by omega).trans_lt
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _))
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, pow_mul, he]
    ring

theorem OMA.solution :
    OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R2.H2 := by
  intro a p ha hp
  obtain ⟨e, b, hb, hab⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : a ≠ 0) p hp.ne_one
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hab
    omega)
  obtain ⟨k, x, y, z, hx, hxy, hyz, heq⟩ :=
    power_expansion hb0 hp (hp.coprime_iff_not_dvd.mpr hb)
  refine ⟨e + k, fun _ => ⟨x, y, z, hx, hxy, hyz, ?_⟩⟩
  have hpe : ((p ^ e : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos e).ne'
  rw [hab, pow_add, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hpe, heq]
