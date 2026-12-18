import OMAStatements.S_mo_452461

theorem OMA_aux_mod4 : ∀ m : ℕ, (∀ q : ℕ, q.Prime → q ∣ m → q % 4 ≠ 3) → m % 4 ≠ 3 := by
  intro m
  induction m using induction_on_primes with
  | zero => intro _; simp
  | one => intro _; simp
  | prime_mul p n hp ih =>
    intro H
    have h1 : p % 4 ≠ 3 := H p hp (Dvd.intro _ rfl)
    have h2 : n % 4 ≠ 3 := ih (fun q hq hqn => H q hq (Dvd.dvd.mul_left hqn p))
    have h3 : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [Nat.mul_mod]
    interval_cases (p % 4) <;> interval_cases (n % 4) <;> simp_all

theorem OMA_aux_div (d : ℕ) (z : ℤ) (hd : (d : ℤ) ∣ z ^ 2 + 1) : d % 4 ≠ 3 := by
  have hs : IsSquare (-1 : ZMod d) := by
    refine ⟨(z : ZMod d), ?_⟩
    have h0 : ((z ^ 2 + 1 : ℤ) : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).2 hd
    push_cast at h0
    linear_combination (-1 : ZMod d) * h0
  apply OMA_aux_mod4
  intro q hq hqd
  have hq' : Fact q.Prime := ⟨hq⟩
  exact ZMod.exists_sq_eq_neg_one_iff.1 (ZMod.isSquare_neg_one_of_dvd hqd hs)

theorem OMA_aux_fin : ∀ a b X Z : ZMod 4, a ≠ 3 → b ≠ 3 → a * b = Z ^ 2 + 1 →
    a + b = X ^ 2 → False := by
  decide

theorem OMA_aux_cast (d : ℕ) (h : d % 4 ≠ 3) : (d : ZMod 4) ≠ 3 := by
  intro hc
  apply h
  have h2 : ((d : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by
    rw [hc]
    rfl
  exact (ZMod.natCast_eq_natCast_iff' d 3 4).1 h2

theorem OMA.solution : type_of% @OMA.S_mo_452461.main := by
  refine ⟨?_, ⟨3 / 2, -1, 1 / 2, by norm_num⟩⟩
  rintro ⟨x, y, z, h⟩
  have hy : y < 0 := by
    by_contra hy'
    rw [not_lt] at hy'
    nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg y, mul_nonneg (sq_nonneg x) hy']
  have he : 0 < x ^ 2 + y := by
    by_contra he'
    rw [not_lt] at he'
    nlinarith [sq_nonneg z, mul_nonneg_of_nonpos_of_nonpos hy.le he']
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = -y := ⟨(-y).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨e, he2⟩ : ∃ e : ℕ, (e : ℤ) = x ^ 2 + y :=
    ⟨(x ^ 2 + y).toNat, Int.toNat_of_nonneg he.le⟩
  have hprod : (d : ℤ) * e = z ^ 2 + 1 := by
    rw [hd, he2]
    linear_combination (-1 : ℤ) * h
  have hsum : (d : ℤ) + e = x ^ 2 := by
    rw [hd, he2]
    ring
  have h1 := OMA_aux_cast d (OMA_aux_div d z (Dvd.intro _ hprod))
  have h2 := OMA_aux_cast e (OMA_aux_div e z (Dvd.intro_left _ hprod))
  have hp4 := congrArg (Int.cast : ℤ → ZMod 4) hprod
  have hs4 := congrArg (Int.cast : ℤ → ZMod 4) hsum
  push_cast at hp4 hs4
  exact OMA_aux_fin _ _ _ _ h1 h2 hp4 hs4
