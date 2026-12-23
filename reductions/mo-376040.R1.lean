import OMAStatements.S_mo_376040

/-!
# Reduction of MO 376040 to integer approximation above one

The two hypotheses separate the parity cases and require only integer
inequalities for rational targets at least one. Rounding gives arbitrary
real targets at least one, and exchanging the bases handles smaller targets
by taking reciprocals.
-/

namespace OMA.R_mo_376040_R1

/- The common integer approximation property, without a parity restriction. -/

private def IntegerApprox : Prop :=
  ∀ a b : ℕ, 1 < a → 1 < b → Nat.Coprime a b →
    ∀ u v N : ℕ, 1 ≤ v → v ≤ u → 1 ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        |(orderOf (a : ZMod p) : ℤ) * (v : ℤ) - (orderOf (b : ZMod p) : ℤ) * (u : ℤ)| * (N : ℤ) <
          (orderOf (b : ZMod p) : ℤ) * (v : ℤ)

/- Nonzero residues modulo a prime have positive multiplicative order. -/

private theorem orderOf_zmod_pos {p a : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) :
    0 < orderOf (a : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have ha : (a : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hpa h
  obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr ha
  apply orderOf_pos_iff.mpr
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨orderOf u, orderOf_pos u, ?_⟩
  have hpow := congrArg (Units.coeHom (ZMod p)) (pow_orderOf_eq_one u)
  rw [map_pow, map_one] at hpow
  rw [← hu]
  exact hpow

/- Convert the integer inequality with N = v into a real error bound. -/

private theorem integer_bound_real {A B u v : ℕ} (hB : 0 < B) (hv : 0 < v)
    (h : |(A : ℤ) * (v : ℤ) - (B : ℤ) * (u : ℤ)| * (v : ℤ) <
      (B : ℤ) * (v : ℤ)) :
    |(A : ℝ) / (B : ℝ) - (u : ℝ) / (v : ℝ)| < 1 / (v : ℝ) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hcast : StrictMono (fun z : ℤ => (z : ℝ)) := by
    intro x y hxy
    exact Int.cast_lt.mpr hxy
  have hreal : |(A : ℝ) * (v : ℝ) - (B : ℝ) * (u : ℝ)| * (v : ℝ) <
      (B : ℝ) * (v : ℝ) := by
    simpa only [Int.cast_mul, Int.cast_abs, Int.cast_sub, Int.cast_natCast] using hcast h
  have heq : (A : ℝ) / (B : ℝ) - (u : ℝ) / (v : ℝ) =
      ((A : ℝ) * (v : ℝ) - (B : ℝ) * (u : ℝ)) / ((B : ℝ) * (v : ℝ)) := by
    field_simp <;> ring
  rw [heq, abs_div, abs_of_pos (mul_pos hB' hv'),
    div_lt_div_iff₀ (mul_pos hB' hv') hv', one_mul]
  exact hreal

/- Approximate a real target at least one by rounding down at scale v. -/

private theorem approx_ge_one (H : IntegerApprox) {a b : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hcop : Nat.Coprime a b)
    {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε) :
    ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
      |(orderOf (a : ZMod p) : ℝ) / (orderOf (b : ZMod p) : ℝ) - c| < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  let v := max 1 n
  have hv : 1 ≤ v := le_max_left _ _
  have hv0 : 0 < v := hv
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv0
  have hn' : 2 / ε < (v : ℝ) :=
    hn.trans_le (Nat.cast_le.mpr (le_max_right 1 n))
  have hsmall : 2 / (v : ℝ) < ε := by
    rw [div_lt_iff₀ hv', mul_comm ε]
    exact (div_lt_iff₀ hε).mp hn'
  let u := ⌊c * (v : ℝ)⌋₊
  have hvle : (v : ℝ) ≤ c * (v : ℝ) :=
    le_mul_of_one_le_left hv'.le hc
  have hul : (u : ℝ) ≤ c * (v : ℝ) :=
    Nat.floor_le (hv'.le.trans hvle)
  have huu : c * (v : ℝ) < (u : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hvu : v ≤ u := by
    have h : v < u + 1 := by exact_mod_cast hvle.trans_lt huu
    exact Nat.le_of_lt_succ h
  have hfloor : |(u : ℝ) / (v : ℝ) - c| < 1 / (v : ℝ) := by
    have hle : (u : ℝ) / (v : ℝ) ≤ c := (div_le_iff₀ hv').mpr hul
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
      lt_div_iff₀ hv', sub_mul, div_mul_cancel₀ _ hv'.ne']
    linarith only [huu]
  obtain ⟨p, hp, hpa, hpb, h⟩ := H a b ha hb hcop u v v hv hvu hv
  refine ⟨p, hp, hpa, hpb, ?_⟩
  have hr := integer_bound_real (orderOf_zmod_pos hp hpb) hv0 h
  calc
    |(orderOf (a : ZMod p) : ℝ) / (orderOf (b : ZMod p) : ℝ) - c| ≤
        |(orderOf (a : ZMod p) : ℝ) / (orderOf (b : ZMod p) : ℝ) -
          (u : ℝ) / (v : ℝ)| + |(u : ℝ) / (v : ℝ) - c| :=
      abs_sub_le _ _ _
    _ < 1 / (v : ℝ) + 1 / (v : ℝ) := add_lt_add hr hfloor
    _ = 2 / (v : ℝ) := by ring
    _ < ε := hsmall

/- Control the error when taking reciprocals of positive real numbers. -/

private theorem reciprocal_bound {r c ε : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hε : 0 < ε)
    (h : |r - 1 / c| < min (1 / (2 * c)) (ε / (2 * c ^ 2))) :
    |1 / r - c| < ε := by
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
  have hr' : 1 / (2 * c) < r := by
    have he : 1 / c = 1 / (2 * c) + 1 / (2 * c) := by
      field_simp <;> ring
    linarith only [(abs_lt.mp h₁).1, he]
  have hid : 1 / r - c = -(c * (r - 1 / c) / r) := by
    field_simp <;> ring
  rw [hid, abs_neg, abs_div, abs_mul, abs_of_pos hc, abs_of_pos hr,
    div_lt_iff₀ hr]
  calc
    c * |r - 1 / c| < c * (ε / (2 * c ^ 2)) :=
      mul_lt_mul_of_pos_left h₂ hc
    _ = ε * (1 / (2 * c)) := by field_simp <;> ring
    _ < ε * r := mul_lt_mul_of_pos_left hr' hε

/- Exchange the bases to reduce targets below one to targets above one. -/

private theorem approx_lt_one (H : IntegerApprox) {a b : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hcop : Nat.Coprime a b)
    {c ε : ℝ} (hc : 0 < c) (hc1 : c < 1) (hε : 0 < ε) :
    ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
      |(orderOf (a : ZMod p) : ℝ) / (orderOf (b : ZMod p) : ℝ) - c| < ε := by
  have hc' : 1 ≤ 1 / c := (le_div_iff₀ hc).mpr (by simpa using hc1.le)
  let δ := min (1 / (2 * c)) (ε / (2 * c ^ 2))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨p, hp, hpb, hpa, h⟩ :=
    approx_ge_one H hb ha hcop.symm hc' hδ
  refine ⟨p, hp, hpa, hpb, ?_⟩
  have hA : (0 : ℝ) < (orderOf (a : ZMod p) : ℝ) := by
    exact_mod_cast orderOf_zmod_pos hp hpa
  have hB : (0 : ℝ) < (orderOf (b : ZMod p) : ℝ) := by
    exact_mod_cast orderOf_zmod_pos hp hpb
  have hi := reciprocal_bound hc (div_pos hB hA) hε h
  simpa only [one_div, inv_div] using hi

/-- Both bases odd (`Odd a ∧ Odd b`), target ratio `u / v ≥ 1`, pure integer approximation inequality. -/
def H1 : Prop :=
  ∀ a b : ℕ, 1 < a → 1 < b → Nat.Coprime a b → Odd a → Odd b →
    ∀ u v N : ℕ, 1 ≤ v → v ≤ u → 1 ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        |(orderOf (a : ZMod p) : ℤ) * (v : ℤ) - (orderOf (b : ZMod p) : ℤ) * (u : ℤ)| * (N : ℤ) <
          (orderOf (b : ZMod p) : ℤ) * (v : ℤ)

/-- One base even, one odd (`Even (a * b)`), target ratio `u / v ≥ 1`, pure integer approximation inequality. -/
def H2 : Prop :=
  ∀ a b : ℕ, 1 < a → 1 < b → Nat.Coprime a b → Even (a * b) →
    ∀ u v N : ℕ, 1 ≤ v → v ≤ u → 1 ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        |(orderOf (a : ZMod p) : ℤ) * (v : ℤ) - (orderOf (b : ZMod p) : ℤ) * (u : ℤ)| * (N : ℤ) <
          (orderOf (b : ZMod p) : ℤ) * (v : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_376040.main := by
  intro h1 h2
  have H : IntegerApprox := by
    intro a b ha hb hcop
    rcases Nat.even_or_odd a with ea | oa
    · exact h2 a b ha hb hcop (ea.mul_right b)
    rcases Nat.even_or_odd b with eb | ob
    · exact h2 a b ha hb hcop (eb.mul_left a)
    exact h1 a b ha hb hcop oa ob
  intro a b ha hb hcop c ε hc hε
  rcases le_or_gt 1 c with hc1 | hc1
  · exact approx_ge_one H ha hb hcop hc1 hε
  · exact approx_lt_one H ha hb hcop hc hc1 hε

end OMA.R_mo_376040_R1
