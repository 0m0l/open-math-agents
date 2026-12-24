import OMAStatements.S_mo_364784
import Mathlib

private lemma sqrt5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)

private lemma sqrt5_irrational : Irrational (Real.sqrt 5) := by
  exact (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5))

private lemma rat_lin_indep_sqrt5 {p q : ℚ} (h : (p : ℝ) + (q : ℝ) * Real.sqrt 5 = 0) :
    p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq
    simp only [Rat.cast_zero, zero_mul, add_zero] at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have hq_r : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have heq : Real.sqrt 5 = ((-p / q : ℚ) : ℝ) := by
      push_cast
      field_simp [hq_r]
      linarith
    exact sqrt5_irrational ⟨-p / q, heq.symm⟩

private lemma int_of_five_sq_int {w : ℚ} {d : ℤ} (h : 5 * w ^ 2 = (d : ℚ)) :
    ∃ m : ℤ, w = (m : ℚ) := by
  -- 5 * num^2 = d * den^2, gcd(num, den) = 1 => den^2 | 5 => den = 1
  have hnum : 5 * w.num ^ 2 = d * (w.den : ℤ) ^ 2 := by
    have hd_ne : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.pos.ne'
    have hq : 5 * (w.num : ℚ) ^ 2 = (d : ℚ) * (w.den : ℚ) ^ 2 := by
      have hw : (w.num : ℚ) / (w.den : ℚ) = w := w.num_div_den
      rw [← hw] at h
      field_simp [hd_ne] at h
      linarith
    exact_mod_cast hq
  have hcop : IsCoprime w.num (w.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using w.reduced)
  have hdvd_5 : (w.den : ℤ) ^ 2 ∣ 5 := by
    have hdvd : (w.den : ℤ) ^ 2 ∣ 5 * w.num ^ 2 := ⟨d, by linarith⟩
    exact (hcop.symm.pow).dvd_of_dvd_mul_right hdvd
  have hden1 : w.den = 1 := by
    have hnat : w.den ^ 2 ∣ 5 := by exact_mod_cast hdvd_5
    have hle : w.den ^ 2 ≤ 5 := Nat.le_of_dvd (by norm_num) hnat
    have hpos : 0 < w.den := w.pos
    have : w.den ≤ 2 := by nlinarith
    interval_cases w.den
    · rfl
    · norm_num at hnat
  refine ⟨w.num, ?_⟩
  rw [← w.num_div_den, hden1]; simp

private lemma integral_quad_mem_S {p q : ℚ}
    (hint : IsIntegral ℤ ((p : ℝ) + (q : ℝ) * Real.sqrt 5)) :
    ∃ a b : ℤ, (p : ℝ) + (q : ℝ) * Real.sqrt 5 = (a : ℝ) + (b : ℝ) * ((1 + Real.sqrt 5) / 2) := by
  obtain ⟨P, hPm, hPeval⟩ := hint
  have hconj : Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) - (q : ℝ) * Real.sqrt 5) P = 0 := by
    -- Apply the ℚ-algebra automorphism √5 ↦ -√5 of K = ℚ[√5]
    let f : ℤ →+* ℝ := Int.castRingHom ℝ
    have hsplit : ∀ (Q : Polynomial ℤ),
        ∃ u v : ℚ,
          Polynomial.eval₂ f ((p : ℝ) + (q : ℝ) * Real.sqrt 5) Q = (u : ℝ) + (v : ℝ) * Real.sqrt 5 ∧
          Polynomial.eval₂ f ((p : ℝ) - (q : ℝ) * Real.sqrt 5) Q = (u : ℝ) - (v : ℝ) * Real.sqrt 5 := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ ih₁ ih₂ =>
        obtain ⟨u₁, v₁, h₁p, h₁m⟩ := ih₁
        obtain ⟨u₂, v₂, h₂p, h₂m⟩ := ih₂
        exact ⟨u₁ + u₂, v₁ + v₂, by simp [Polynomial.eval₂_add, h₁p, h₂p]; ring,
          by simp [Polynomial.eval₂_add, h₁m, h₂m]; ring⟩
      | monomial k c =>
        have hpow : ∀ n : ℕ, ∃ u v : ℚ,
            ((p : ℝ) + (q : ℝ) * Real.sqrt 5) ^ n = (u : ℝ) + (v : ℝ) * Real.sqrt 5 ∧
            ((p : ℝ) - (q : ℝ) * Real.sqrt 5) ^ n = (u : ℝ) - (v : ℝ) * Real.sqrt 5 := by
          intro n
          induction n with
          | zero => exact ⟨1, 0, by simp, by simp⟩
          | succ m ihm =>
            obtain ⟨u, v, hp, hm⟩ := ihm
            refine ⟨u * p + 5 * v * q, u * q + v * p, ?_, ?_⟩
            · rw [pow_succ, hp]; push_cast; linear_combination (v * q : ℝ) * sqrt5_sq
            · rw [pow_succ, hm]; push_cast; linear_combination (v * q : ℝ) * sqrt5_sq
        obtain ⟨u, v, hp, hm⟩ := hpow k
        exact ⟨(c : ℚ) * u, (c : ℚ) * v,
          by simp [Polynomial.eval₂_monomial, f, hp]; ring,
          by simp [Polynomial.eval₂_monomial, f, hm]; ring⟩
    obtain ⟨u, v, hp, hm⟩ := hsplit P
    have hPeval' : Polynomial.eval₂ f ((p : ℝ) + (q : ℝ) * Real.sqrt 5) P = 0 := hPeval
    rw [hPeval'] at hp
    have ⟨hu, hv⟩ := rat_lin_indep_sqrt5 hp.symm
    subst hu hv
    simpa using hm
  -- Let z₁ = p + q√5, z₂ = p - q√5. Both are integral over ℤ!
  have h1 : IsIntegral ℤ ((p : ℝ) + (q : ℝ) * Real.sqrt 5) := ⟨P, hPm, hPeval⟩
  have h2 : IsIntegral ℤ ((p : ℝ) - (q : ℝ) * Real.sqrt 5) := ⟨P, hPm, hconj⟩
  have htr_int : IsIntegral ℤ ((2 * p : ℚ) : ℝ) := by
    have : ((2 * p : ℚ) : ℝ) = ((p : ℝ) + (q : ℝ) * Real.sqrt 5) + ((p : ℝ) - (q : ℝ) * Real.sqrt 5) := by
      push_cast; ring
    rw [this]; exact h1.add h2
  have hnm_int : IsIntegral ℤ ((p ^ 2 - 5 * q ^ 2 : ℚ) : ℝ) := by
    have : ((p ^ 2 - 5 * q ^ 2 : ℚ) : ℝ) =
        ((p : ℝ) + (q : ℝ) * Real.sqrt 5) * ((p : ℝ) - (q : ℝ) * Real.sqrt 5) := by
      push_cast
      calc (p : ℝ) ^ 2 - 5 * (q : ℝ) ^ 2
          = (p : ℝ) ^ 2 - (Real.sqrt 5 * Real.sqrt 5) * (q : ℝ) ^ 2 := by rw [sqrt5_sq]
        _ = ((p : ℝ) + (q : ℝ) * Real.sqrt 5) * ((p : ℝ) - (q : ℝ) * Real.sqrt 5) := by ring
    rw [this]; exact h1.mul h2
  have hcast_eval : ∀ (x : ℚ) (Q : Polynomial ℤ),
      ((Polynomial.eval₂ (algebraMap ℤ ℚ) x Q : ℚ) : ℝ) =
        Polynomial.eval₂ (algebraMap ℤ ℝ) (x : ℝ) Q := by
    intro x Q
    have hcomp : (Rat.castHom ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ := by
      ext z; simp
    have := Polynomial.hom_eval₂ Q (algebraMap ℤ ℚ) (Rat.castHom ℝ) x
    rw [hcomp] at this
    exact this
  have htr_q : IsIntegral ℤ (2 * p) := by
    obtain ⟨Q, hQm, hQe⟩ := htr_int
    refine ⟨Q, hQm, ?_⟩
    have : ((Polynomial.eval₂ (algebraMap ℤ ℚ) (2 * p) Q : ℚ) : ℝ) = 0 := by
      rw [hcast_eval]; exact hQe
    exact_mod_cast this
  have hnm_q : IsIntegral ℤ (p ^ 2 - 5 * q ^ 2) := by
    obtain ⟨Q, hQm, hQe⟩ := hnm_int
    refine ⟨Q, hQm, ?_⟩
    have : ((Polynomial.eval₂ (algebraMap ℤ ℚ) (p ^ 2 - 5 * q ^ 2) Q : ℚ) : ℝ) = 0 := by
      rw [hcast_eval]; exact hQe
    exact_mod_cast this
  obtain ⟨T, hT⟩ := (isIntegrallyClosed_iff (K := ℚ)).mp (inferInstance : IsIntegrallyClosed ℤ) htr_q
  obtain ⟨N, hN⟩ := (isIntegrallyClosed_iff (K := ℚ)).mp (inferInstance : IsIntegrallyClosed ℤ) hnm_q
  have h5w : 5 * (2 * q) ^ 2 = ((T ^ 2 - 4 * N : ℤ) : ℚ) := by
    push_cast
    change (T : ℚ) = 2 * p at hT
    change (N : ℚ) = p ^ 2 - 5 * q ^ 2 at hN
    rw [hT, hN]; ring
  obtain ⟨b, hb⟩ := int_of_five_sq_int h5w
  have hpar : T ^ 2 - 5 * b ^ 2 = 4 * N := by
    have : ((T ^ 2 - 5 * b ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
      push_cast
      have h1' : (T : ℚ) = 2 * p := hT
      have h2' : (N : ℚ) = p ^ 2 - 5 * q ^ 2 := hN
      have h3' : (b : ℚ) = 2 * q := hb.symm
      rw [h1', h2', h3']; ring
    exact_mod_cast this
  have heven : 2 ∣ T - b := by
    have h4 : (4 : ℤ) ∣ T ^ 2 - b ^ 2 := ⟨N + b ^ 2, by linarith⟩
    have h2 : (2 : ℤ) ∣ (T - b) * (T + b) := by
      have : (T - b) * (T + b) = T ^ 2 - b ^ 2 := by ring
      rw [this]; exact dvd_trans (by decide : (2 : ℤ) ∣ 4) h4
    rcases Int.prime_two.dvd_or_dvd h2 with h | h
    · exact h
    · have : T - b = (T + b) - 2 * b := by ring
      rw [this]; exact dvd_sub h (dvd_mul_right 2 b)
  obtain ⟨a, ha⟩ := heven
  refine ⟨a, b, ?_⟩
  have hp_eq : p = (a : ℚ) + (b : ℚ) / 2 := by
    have h1' : (T : ℚ) = 2 * p := hT
    have h2' : (T : ℚ) = (b : ℚ) + 2 * (a : ℚ) := by exact_mod_cast (by linarith : T = b + 2 * a)
    linarith
  have hq_eq : q = (b : ℚ) / 2 := by
    have h3' : (b : ℚ) = 2 * q := hb.symm
    linarith
  rw [hp_eq, hq_eq]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_364784.main := by
  intro φ α R S K
  have hR_iff : ∀ x : ℝ, x ∈ R ↔ ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * Real.sqrt 5 := by
    let R0 : Subring ℝ :=
      { carrier := {x : ℝ | ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * Real.sqrt 5}
        mul_mem' := by
          rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
          exact ⟨a * c + 5 * b * d, a * d + b * c, by
            push_cast; linear_combination ((b : ℝ) * (d : ℝ)) * sqrt5_sq⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
          exact ⟨a + c, b + d, by push_cast; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        neg_mem' := by
          rintro _ ⟨a, b, rfl⟩
          exact ⟨-a, -b, by push_cast; ring⟩ }
    have hEq : R = R0 := by
      refine le_antisymm ?_ ?_
      · exact Subring.closure_le.mpr (by
          intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, by simp⟩)
      · rintro _ ⟨a, b, rfl⟩
        exact R.add_mem (intCast_mem R a)
          (R.mul_mem (intCast_mem R b) (Subring.subset_closure rfl))
    intro x; rw [hEq]; rfl
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp only [φ]
    calc ((1 + Real.sqrt 5) / 2) ^ 2
        = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 * Real.sqrt 5) / 4 := by ring
      _ = (1 + Real.sqrt 5) / 2 + 1 := by rw [sqrt5_sq]; ring
  have hS_iff : ∀ x : ℝ, x ∈ S ↔ ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * φ := by
    let S0 : Subring ℝ :=
      { carrier := {x : ℝ | ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * φ}
        mul_mem' := by
          rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
          exact ⟨a * c + b * d, a * d + b * c + b * d, by
            push_cast
            calc ((a : ℝ) + (b : ℝ) * φ) * ((c : ℝ) + (d : ℝ) * φ)
                = (a : ℝ) * c + ((a : ℝ) * d + (b : ℝ) * c) * φ + (b : ℝ) * d * φ ^ 2 := by ring
              _ = ((a : ℝ) * c + (b : ℝ) * d) + ((a : ℝ) * d + (b : ℝ) * c + (b : ℝ) * d) * φ := by
                  rw [hφ_sq]; ring⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
          exact ⟨a + c, b + d, by push_cast; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        neg_mem' := by
          rintro _ ⟨a, b, rfl⟩
          exact ⟨-a, -b, by push_cast; ring⟩ }
    have hEq : S = S0 := by
      refine le_antisymm ?_ ?_
      · exact Subring.closure_le.mpr (by
          intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, by simp⟩)
      · rintro _ ⟨a, b, rfl⟩
        exact S.add_mem (intCast_mem S a)
          (S.mul_mem (intCast_mem S b) (Subring.subset_closure rfl))
    intro x; rw [hEq]; rfl
  have hK_iff : ∀ x : ℝ, x ∈ K ↔ ∃ p q : ℚ, x = (p : ℝ) + (q : ℝ) * Real.sqrt 5 := by
    let K0 : Subfield ℝ :=
      { carrier := {x : ℝ | ∃ p q : ℚ, x = (p : ℝ) + (q : ℝ) * Real.sqrt 5}
        mul_mem' := by
          rintro _ _ ⟨p, q, rfl⟩ ⟨r, s, rfl⟩
          exact ⟨p * r + 5 * q * s, p * s + q * r, by
            push_cast; linear_combination ((q : ℝ) * (s : ℝ)) * sqrt5_sq⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨p, q, rfl⟩ ⟨r, s, rfl⟩
          exact ⟨p + r, q + s, by push_cast; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        neg_mem' := by
          rintro _ ⟨p, q, rfl⟩
          exact ⟨-p, -q, by push_cast; ring⟩
        inv_mem' := by
          rintro _ ⟨p, q, rfl⟩
          by_cases h0 : (p : ℝ) + (q : ℝ) * Real.sqrt 5 = 0
          · rw [h0, inv_zero]; exact ⟨0, 0, by simp⟩
          · have hden_q : p ^ 2 - 5 * q ^ 2 ≠ 0 := by
              intro hd
              have hprod : ((p : ℝ) + (q : ℝ) * Real.sqrt 5) * ((p : ℝ) - (q : ℝ) * Real.sqrt 5) = 0 := by
                have : (p : ℝ) ^ 2 - 5 * (q : ℝ) ^ 2 = 0 := by exact_mod_cast hd
                nlinarith [sqrt5_sq]
              have hm : (p : ℝ) - (q : ℝ) * Real.sqrt 5 = 0 :=
                (mul_eq_zero.mp hprod).resolve_left h0
              have := rat_lin_indep_sqrt5 (by push_cast; linarith : ((p : ℚ) : ℝ) + ((-q : ℚ) : ℝ) * Real.sqrt 5 = 0)
              have : p = 0 ∧ q = 0 := ⟨this.1, by linarith [this.2]⟩
              rw [this.1, this.2] at h0; simp at h0
            refine ⟨p / (p ^ 2 - 5 * q ^ 2), -q / (p ^ 2 - 5 * q ^ 2), ?_⟩
            have hden_r : (p : ℝ) ^ 2 - 5 * (q : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hden_q
            push_cast
            have hconj : ((p : ℝ) + (q : ℝ) * Real.sqrt 5) *
                ((p : ℝ) / ((p : ℝ) ^ 2 - 5 * (q : ℝ) ^ 2) +
                 -(q : ℝ) / ((p : ℝ) ^ 2 - 5 * (q : ℝ) ^ 2) * Real.sqrt 5) = 1 := by
              rw [show ((p : ℝ) + (q : ℝ) * Real.sqrt 5) *
                    ((p : ℝ) / ((p : ℝ) ^ 2 - 5 * (q : ℝ) ^ 2) +
                     -(q : ℝ) / ((p : ℝ) ^ 2 - 5 * (q : ℝ) ^ 2) * Real.sqrt 5)
                    = ((p : ℝ) ^ 2 - (q : ℝ) ^ 2 * (Real.sqrt 5 * Real.sqrt 5)) /
                      ((p : ℝ) ^ 2 - 5 * (q : ℝ) ^ 2) by ring]
              rw [sqrt5_sq, show (p : ℝ) ^ 2 - (q : ℝ) ^ 2 * 5 = (p : ℝ) ^ 2 - 5 * (q : ℝ) ^ 2 by ring]
              exact div_self hden_r
            exact (eq_inv_of_mul_eq_one_right hconj).symm }
    have hEq : K = K0 := by
      refine le_antisymm ?_ ?_
      · exact Subfield.closure_le.mpr (by
          intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, by simp⟩)
      · rintro _ ⟨p, q, rfl⟩
        have hq_mem : ∀ r : ℚ, (r : ℝ) ∈ K := fun r => by
          rw [Rat.cast_def]
          exact K.div_mem (intCast_mem K r.num) (natCast_mem K r.den)
        exact K.add_mem (hq_mem p)
          (K.mul_mem (hq_mem q) (Subfield.subset_closure rfl))
    intro x; rw [hEq]; rfl
  have hRS_le : R ≤ S := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := (hR_iff x).mp hx
    exact (hS_iff _).mpr ⟨a - b, 2 * b, by dsimp only [φ]; push_cast; ring⟩
  have hφ_not_R : φ ∉ R := by
    intro hmem
    obtain ⟨a, b, hab⟩ := (hR_iff φ).mp hmem
    have h0 : ((1 / 2 - (a : ℚ) : ℚ) : ℝ) + ((1 / 2 - (b : ℚ) : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
      dsimp only [φ] at hab; push_cast; linarith
    have ⟨h1, _⟩ := rat_lin_indep_sqrt5 h0
    have : (1 : ℚ) = 2 * (a : ℚ) := by linarith
    have : (1 : ℤ) = 2 * a := by exact_mod_cast this
    omega
  have hRS_lt : R < S := lt_of_le_of_ne hRS_le (fun h => hφ_not_R (h ▸ Subring.subset_closure rfl))
  have hSK_le : S ≤ K.toSubring := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := (hS_iff x).mp hx
    exact (hK_iff _).mpr ⟨(a : ℚ) + (b : ℚ) / 2, (b : ℚ) / 2, by dsimp only [φ]; push_cast; ring⟩
  have hα_not_R : α ∉ R := by
    intro hmem
    have hφ_eq : φ = α - 1 := by dsimp only [α, φ]; ring
    rw [hφ_eq] at hφ_not_R
    exact hφ_not_R (R.sub_mem hmem R.one_mem)
  have hα_int_Z : IsIntegral ℤ α := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + Polynomial.C 1, ?_, ?_⟩
    · have h1 : (Polynomial.X ^ 2 - Polynomial.C (3 : ℤ) * Polynomial.X + Polynomial.C (1 : ℤ)).natDegree = 2 := by
        compute_degree!
      rw [Polynomial.Monic, Polynomial.leadingCoeff, h1]
      compute_degree!
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [show (algebraMap ℤ ℝ) 3 = (3 : ℝ) by norm_num, show (algebraMap ℤ ℝ) 1 = (1 : ℝ) by norm_num]
      dsimp only [α]; linear_combination (1 / 4 : ℝ) * sqrt5_sq
  have hZ_iff_S : ∀ z : ℝ, z ∈ K → (IsIntegral ℤ z ↔ z ∈ S) := by
    intro z hz
    constructor
    · intro hint
      obtain ⟨p, q, rfl⟩ := (hK_iff z).mp hz
      obtain ⟨a, b, hab⟩ := integral_quad_mem_S hint
      exact (hS_iff _).mpr ⟨a, b, hab⟩
    · intro hzS
      obtain ⟨a, b, rfl⟩ := (hS_iff z).mp hzS
      have hφ_int : IsIntegral ℤ φ := by
        refine ⟨Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 1, ?_, ?_⟩
        · have h1 : (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C (1 : ℤ)).natDegree = 2 := by
            compute_degree!
          rw [Polynomial.Monic, Polynomial.leadingCoeff, h1]
          compute_degree!
        · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
            Polynomial.eval₂_C]
          rw [show (algebraMap ℤ ℝ) 1 = (1 : ℝ) by norm_num]
          linarith [hφ_sq]
      exact IsIntegral.add (isIntegral_intCast a) (IsIntegral.mul (isIntegral_intCast b) hφ_int)
  have hR_int_Z : ∀ r : R, IsIntegral ℤ (r : ℝ) := by
    rintro ⟨x, hx⟩
    obtain ⟨a, b, rfl⟩ := (hR_iff x).mp hx
    have hs5 : IsIntegral ℤ (Real.sqrt 5) :=
      ⟨Polynomial.X ^ 2 - Polynomial.C 5, Polynomial.monic_X_pow_sub_C 5 (by norm_num),
        by simp [pow_two]⟩
    exact IsIntegral.add (isIntegral_intCast a) (IsIntegral.mul (isIntegral_intCast b) hs5)
  refine ⟨hR_iff, hS_iff, hK_iff, hRS_lt, hSK_le, ?_, ?_, hZ_iff_S, ?_⟩
  · refine ⟨(hR_iff _).mpr ⟨3, 1, by simp⟩, (hR_iff _).mpr ⟨2, 0, by simp⟩,
      (hS_iff _).mpr ⟨1, 1, by dsimp only [α, φ]; ring⟩, hα_not_R,
      by dsimp only [α, φ]; ring, by rw [hφ_sq]; dsimp only [α, φ]; ring,
      by dsimp only [α]; ring,
      by dsimp only [α]; nlinarith [sqrt5_sq], ?_, ?_⟩
    · rw [Real.cos_pi_div_four]
      have : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    · rw [Real.cos_pi_div_five]
      dsimp only [α]
      calc 4 * ((1 + Real.sqrt 5) / 4) ^ 2
          = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 * Real.sqrt 5) / 4 := by ring
        _ = (3 + Real.sqrt 5) / 2 := by rw [sqrt5_sq]; ring
  · exact ⟨(hK_iff _).mpr ⟨3 / 2, 1 / 2, by dsimp only [α]; push_cast; ring⟩, hα_int_Z, hα_not_R⟩
  · intro z
    constructor
    · intro hRz
      have hR_int : Algebra.IsIntegral ℤ R := ⟨fun r => by
        obtain ⟨P, hPm, hPe⟩ := hR_int_Z r
        refine ⟨P, hPm, Subtype.ext ?_⟩
        have hsub : ((Polynomial.eval₂ (algebraMap ℤ R) r P : R) : ℝ) =
            Polynomial.eval₂ (algebraMap ℤ ℝ) (r : ℝ) P := by
          have hcomp : R.subtype.comp (algebraMap ℤ R) = algebraMap ℤ ℝ := by
            ext k; simp
          have := Polynomial.hom_eval₂ P (algebraMap ℤ R) R.subtype r
          rw [hcomp] at this
          exact this
        rw [hsub]; exact hPe⟩
      have hZz : IsIntegral ℤ (z : ℝ) := by
        letI := hR_int
        exact isIntegral_trans (R := ℤ) (A := R) (B := ℝ) (z : ℝ) hRz
      exact (hZ_iff_S (z : ℝ) z.property).mp hZz
    · intro hzS
      have hZz : IsIntegral ℤ (z : ℝ) := (hZ_iff_S (z : ℝ) z.property).mpr hzS
      exact hZz.tower_top
