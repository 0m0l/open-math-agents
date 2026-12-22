import OMAStatements.S_oeis_a306415

open OMA.S_oeis_a306415

lemma A306415.sqm {c x : ℕ} (hc : c ≠ 0) : IsSquare (c ^ 2 * x) ↔ IsSquare x := by
  refine ⟨fun ⟨r, hr⟩ => ?_, fun ⟨r, hr⟩ => ⟨c * r, by rw [hr]; ring⟩⟩
  obtain ⟨t, rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).1 (⟨x, by rw [sq, ← hr]⟩ : c ^ 2 ∣ r ^ 2)
  exact ⟨t, mul_left_cancel₀ (pow_ne_zero 2 hc) (by rw [hr]; ring)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a306415.main := by
  intro m hm
  rcases m.eq_zero_or_pos with rfl | hm0
  · exact .inl ⟨0, by decide⟩
  have two (j : ℕ) : 2 * T j = j * (j + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
  obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree (m * (m + 1))
  have cl {c k : ℕ} (hc : c ≠ 0) (hk : k * (k + 1) = c ^ 2 * a) (j : ℕ) :
      IsSquare (T j * T k) ↔ ∃ s, j * (j + 1) = a * s ^ 2 := by
    rw [← A306415.sqm two_ne_zero, show 2 ^ 2 * (T j * T k) = j * (j + 1) * (k * (k + 1)) by
      rw [← two, ← two]; ring, hk, mul_left_comm, A306415.sqm hc]
    refine ⟨fun ⟨r, hr⟩ => ?_, fun ⟨s, hs⟩ => ⟨a * s, by rw [hs]; ring⟩⟩
    obtain ⟨u, rfl⟩ := (ha.dvd_pow_iff_dvd two_ne_zero).1 ⟨j * (j + 1), by rw [sq, ← hr]; ring⟩
    exact ⟨u, mul_left_cancel₀ ha.ne_zero (by rw [mul_comm, hr]; ring)⟩
  have P {j s : ℕ} (h : j * (j + 1) = a * s ^ 2) : (2 * j + 1 : ℤ) ^ 2 - 4 * a * s ^ 2 = 1 := by
    linear_combination 4 * (by exact_mod_cast h : (j * (j + 1) : ℤ) = a * s ^ 2)
  have hmb : m * (m + 1) = a * b ^ 2 := by rw [← hab]; ring
  have hx1 : 1 < (Pell.Solution₁.mk _ _ (P hmb)).x := by simp; omega
  obtain ⟨ε, hε⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hx1) (Pell.Solution₁.d_nonsquare_of_one_lt_x hx1)
  have S (p : ℕ) : ∃ j s : ℕ, (ε ^ p).x = 2 * j + 1 ∧ (ε ^ p).y = s ∧ j * (j + 1) = a * s ^ 2 := by
    have h := (ε ^ p).prop_x
    have := Pell.Solution₁.x_pow_pos hε.x_pos p
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le
      (by simpa using hε.y_strictMono.monotone (show (0 : ℤ) ≤ p by positivity))
    obtain ⟨t, ht | ht⟩ := Int.even_or_odd' (ε ^ p).x <;> rw [ht, hs] at h <;> ring_nf at h
    · omega
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ t)
    refine ⟨j, s, ht, hs, ?_⟩
    zify
    ring_nf
    omega
  choose J s hJ using S
  have M : StrictMono J := strictMono_nat_of_lt_succ fun p => by
    have h := hε.y_strictMono (show ((p : ℕ) : ℤ) < (p + 1 : ℕ) by omega)
    simp only [zpow_natCast, (hJ _).2.1, Nat.cast_lt] at h
    by_contra h'
    have := Nat.mul_le_mul (not_lt.1 h') (Nat.add_le_add_right (not_lt.1 h') 1)
    have := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h two_ne_zero) (Nat.pos_of_ne_zero ha.ne_zero)
    have := (hJ p).2.2; have := (hJ (p + 1)).2.2
    omega
  have C {j t : ℕ} (h : j * (j + 1) = a * t ^ 2) : ∃ q, j = J q := by
    obtain ⟨q, hq⟩ := hε.eq_pow_of_nonneg (a := .mk _ _ (P h)) (by simp) (by simp)
    have := congrArg Pell.Solution₁.x hq
    simp [(hJ q).1] at this
    exact ⟨q, by omega⟩
  have D (p : ℕ) : J (2 * p) = 4 * (J p * (J p + 1)) := by
    have := (hJ (2 * p)).1
    rw [pow_mul', sq, Pell.Solution₁.x_mul, (hJ p).1, (hJ p).2.1] at this
    have := (hJ p).2.2
    zify at *
    ring_nf at *
    omega
  have A (p : ℕ) (hp : 1 ≤ p) : A179682 (J p) = J (p + 1) := by
    have hs : s p ≠ 0 := by
      have := hε.y_strictMono (show (0 : ℤ) < p by omega)
      simp [(hJ p).2.1] at this
      omega
    have hk := (hJ p).2.2.trans (mul_comm _ _)
    exact IsLeast.csInf_eq ⟨⟨M (by omega), (cl hs hk _).2 ⟨_, (hJ _).2.2⟩⟩, fun k h => by
      obtain ⟨t, ht⟩ := (cl hs hk _).1 h.2
      obtain ⟨q, rfl⟩ := C ht
      exact M.monotone (by have := M.lt_iff_lt.1 h.1; omega)⟩
  have I (p : ℕ) (hp : 1 ≤ p) : InSeq (J p) ↔ p ≠ 1 := by
    rw [InSeq, A p hp, A033996, show 8 * T (J p) = J (2 * p) by rw [D]; have := two (J p); omega,
      M.injective.ne_iff]
    omega
  obtain ⟨n, rfl⟩ := C hmb
  have : n ≠ 0 := by rintro rfl; have := (hJ 0).1; simp at this; omega
  have := (I n (by omega)).1 hm
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · exact .inl ⟨J r, by rw [D, A033996]; have := two (J r); omega⟩
  · refine .inr ⟨J (2 * r), (I _ (by omega)).2 (by omega), ?_⟩
    rw [A _ (by omega)]
