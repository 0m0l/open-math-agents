import OMAStatements.S_mo_354079

open OMA.S_mo_354079
open Polynomial
open scoped IntermediateField

lemma nonsq_2190153 : ¬ IsSquare (2190153 : ℕ) := by
  rintro ⟨r, hr⟩
  have h1 : r ≤ 1479 ∨ 1480 ≤ r := by omega
  rcases h1 with h | h
  · nlinarith
  · nlinarith

lemma no_galois_cubic {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [IsGalois ℚ K] (hdeg : Module.finrank ℚ K = 3) (a b c : K) (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a)
    (hall : ∀ x : K, x ^ 3 + 7 * x ^ 2 - 66 * x - 219 = 0 → x = a ∨ x = b ∨ x = c)
    (h1 : a + b + c = -7) (h2 : a * b + b * c + c * a = -66) (h3 : a * b * c = 219) :
    False := by
  obtain ⟨δ, hδ⟩ : ∃ δ : K, δ = (a - b) * (b - c) * (c - a) := ⟨_, rfl⟩
  have hδ0 : δ ≠ 0 := by
    rw [hδ]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hbc))
      (sub_ne_zero.mpr hca)
  have hδ2 : δ ^ 2 = 2190153 := by
    have : δ ^ 2 = (a + b + c) ^ 2 * (a * b + b * c + c * a) ^ 2
        - 4 * (a * b + b * c + c * a) ^ 3 - 4 * (a + b + c) ^ 3 * (a * b * c)
        + 18 * (a + b + c) * (a * b + b * c + c * a) * (a * b * c) - 27 * (a * b * c) ^ 2 := by
      rw [hδ]; ring
    rw [this, h1, h2, h3]; norm_num
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 3 := by
    rw [IsGalois.card_aut_eq_finrank]; exact hdeg
  have hfin : Finite (K ≃ₐ[ℚ] K) := Nat.finite_of_card_ne_zero (by omega)
  have hra : a ^ 3 + 7 * a ^ 2 - 66 * a - 219 = 0 := by linear_combination a ^ 2 * h1 - a * h2 + h3
  have hrb : b ^ 3 + 7 * b ^ 2 - 66 * b - 219 = 0 := by linear_combination b ^ 2 * h1 - b * h2 + h3
  have hrc : c ^ 3 + 7 * c ^ 2 - 66 * c - 219 = 0 := by linear_combination c ^ 2 * h1 - c * h2 + h3
  have hfix : ∀ σ : K ≃ₐ[ℚ] K, σ δ = δ := by
    intro σ
    have hσ : ∀ x : K, x ^ 3 + 7 * x ^ 2 - 66 * x - 219 = 0 →
        (σ x = a ∨ σ x = b ∨ σ x = c) := by
      intro x hx
      apply hall
      have h7 : σ (7 : K) = 7 := map_ofNat σ 7
      have h66 : σ (66 : K) = 66 := map_ofNat σ 66
      have h219 : σ (219 : K) = 219 := map_ofNat σ 219
      have := congrArg σ hx
      simpa [h7, h66, h219] using this
    have ha := hσ a hra
    have hb := hσ b hrb
    have hc := hσ c hrc
    have hσδ : σ δ = (σ a - σ b) * (σ b - σ c) * (σ c - σ a) := by
      rw [hδ]; simp
    have hsign : σ δ = δ ∨ σ δ = -δ := by
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
        rcases hc with hc | hc | hc <;>
      first
        | (exfalso; apply hab; apply σ.injective; rw [ha, hb]; done)
        | (exfalso; apply hbc; apply σ.injective; rw [hb, hc]; done)
        | (exfalso; apply hca; apply σ.injective; rw [hc, ha]; done)
        | (left; rw [hσδ, ha, hb, hc, hδ]; done)
        | (left; rw [hσδ, ha, hb, hc, hδ]; ring1)
        | (right; rw [hσδ, ha, hb, hc, hδ]; ring1)
    have hpow : σ ^ 3 = 1 := by
      have := pow_card_eq_one' (G := K ≃ₐ[ℚ] K) (x := σ)
      rwa [hcard] at this
    rcases hsign with h | h
    · exact h
    · exfalso
      have h3' : (σ ^ 3) δ = δ := by rw [hpow]; rfl
      have h4 : (σ ^ 3) δ = -δ := by
        simp [pow_succ, AlgEquiv.mul_apply, h]
      rw [h4] at h3'
      have h2δ : (2 : K) * δ = 0 := by linear_combination (-1 : K) * h3'
      rcases mul_eq_zero.mp h2δ with h | h
      · exact two_ne_zero h
      · exact hδ0 h
  have hbot : δ ∈ (⊥ : IntermediateField ℚ K) := (IsGalois.mem_bot_iff_fixed δ).mpr hfix
  rw [IntermediateField.mem_bot] at hbot
  obtain ⟨q, hq⟩ := hbot
  have hq2 : q ^ 2 = (2190153 : ℚ) := by
    apply (algebraMap ℚ K).injective
    simp [map_pow, hq, hδ2]
  have : IsSquare (2190153 : ℚ) := ⟨q, by rw [← hq2]; ring⟩
  exact nonsq_2190153 (Rat.isSquare_ofNat_iff.mp this)

lemma g_no_rat_root (q : ℚ) : q ^ 3 + 7 * q ^ 2 - 66 * q - 219 ≠ 0 := by
  intro hq
  have hint : IsIntegral ℤ q := by
    refine ⟨X ^ 3 + 7 * X ^ 2 - 66 * X - 219, ?_, ?_⟩
    · monicity!
    · simp [hq]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hz' : (z : ℚ) ^ 3 + 7 * (z : ℚ) ^ 2 - 66 * z - 219 = 0 := by
    have : algebraMap ℤ ℚ z = z := rfl
    rw [this] at hz
    rw [hz]; exact hq
  have hzi : z ^ 3 + 7 * z ^ 2 - 66 * z - 219 = 0 := by exact_mod_cast hz'
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self z
  have : z ^ 3 + 7 * z ^ 2 - 66 * z - 219 = 2 * (z * k + 3 * z ^ 2 - 33 * z) - 219 := by
    linear_combination z * hk
  rw [this] at hzi
  omega

lemma not_in_cyclo (α : ℂ) (hα : α ^ 3 + 7 * α ^ 2 - 66 * α - 219 = 0) (n : ℕ) [NeZero n]
    (L : IntermediateField ℚ ℂ) [IsCyclotomicExtension {n} ℚ L] : α ∉ L := by
  intro hαL
  set g : ℚ[X] := X ^ 3 + 7 * X ^ 2 - 66 * X - 219 with hg
  have hgm : g.Monic := by rw [hg]; monicity!
  have hgd : g.natDegree = 3 := by rw [hg]; compute_degree!
  have hgirr : Irreducible g := by
    rw [hgm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [mem_roots hgm.ne_zero] at hq
    apply g_no_rat_root q
    simpa [hg, IsRoot] using hq
  have hgα : aeval α g = 0 := by
    simp only [hg, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination hα
  have hmin : minpoly ℚ α = g := (minpoly.eq_of_irreducible_of_monic hgirr hgα hgm).symm
  have hint : IsIntegral ℚ α := ⟨g, hgm, by rwa [← aeval_def]⟩
  have hLab : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {n} ℚ L
  have hKL : ℚ⟮α⟯ ≤ L := IntermediateField.adjoin_simple_le_iff.mpr hαL
  have : IsAbelianGalois ℚ ℚ⟮α⟯ := by
    have := hLab
    exact IsAbelianGalois.of_algHom (K := ℚ) (L := ℚ⟮α⟯) (M := ↥L) (IntermediateField.inclusion hKL)
  have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hfr : Module.finrank ℚ ℚ⟮α⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, hgd]
  set α' : ℚ⟮α⟯ := IntermediateField.AdjoinSimple.gen ℚ α with hα'def
  have hα' : α' ^ 3 + 7 * α' ^ 2 - 66 * α' - 219 = 0 := by
    apply (algebraMap ℚ⟮α⟯ ℂ).injective
    simp only [map_sub, map_add, map_mul, map_pow, hα'def,
      IntermediateField.AdjoinSimple.algebraMap_gen, map_ofNat, map_zero]
    exact hα
  have hminK : minpoly ℚ α' = g := (IntermediateField.minpoly_gen ℚ α).trans hmin
  have hsplit : Splits (g.map (algebraMap ℚ ℚ⟮α⟯)) := by
    rw [← hminK]; exact Normal.splits inferInstance α'
  have hgK : g.map (algebraMap ℚ ℚ⟮α⟯) = X ^ 3 + 7 * X ^ 2 - 66 * X - 219 := by simp [hg]
  have hgKm : (g.map (algebraMap ℚ ℚ⟮α⟯)).Monic := hgm.map _
  have hcardr : (g.map (algebraMap ℚ ℚ⟮α⟯)).roots.card = 3 := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map, hgd]
  have hsep0 : (minpoly ℚ α').Separable := Algebra.IsSeparable.isSeparable ℚ α'
  rw [hminK] at hsep0
  have hnodup := nodup_roots (hsep0.map (f := algebraMap ℚ ℚ⟮α⟯))
  have hroots := hsplit.eq_prod_roots_of_monic hgKm
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hcardr
  rw [habc] at hnodup hroots
  rw [hgK] at hroots
  have hab : a ≠ b := by intro h; rw [h] at hnodup; simp at hnodup
  have hbc : b ≠ c := by intro h; rw [h] at hnodup; simp at hnodup
  have hca : c ≠ a := by intro h; rw [h] at hnodup; simp at hnodup
  have hev : ∀ x : ℚ⟮α⟯, x ^ 3 + 7 * x ^ 2 - 66 * x - 219 = (x - a) * ((x - b) * (x - c)) := by
    intro x
    have := congrArg (eval x) hroots
    simp [Multiset.insert_eq_cons] at this
    linear_combination this
  have e0 := hev 0
  have e1 := hev 1
  have em := hev (-1)
  have h3 : a * b * c = 219 := by linear_combination e0
  have h1 : a + b + c = -7 := by linear_combination (1 / 2 : ℚ⟮α⟯) * e1 + (1 / 2 : ℚ⟮α⟯) * em - h3
  have h2 : a * b + b * c + c * a = -66 := by
    linear_combination (-1 / 2 : ℚ⟮α⟯) * e1 + (1 / 2 : ℚ⟮α⟯) * em
  have hall : ∀ x : ℚ⟮α⟯, x ^ 3 + 7 * x ^ 2 - 66 * x - 219 = 0 → x = a ∨ x = b ∨ x = c := by
    intro x hx
    rw [hev x] at hx
    rcases mul_eq_zero.mp hx with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h))
  exact no_galois_cubic hfr a b c hab hbc hca hall h1 h2 h3

theorem OMA.solution : type_of% @OMA.S_mo_354079.main := by
  have hd : (X ^ 3 + 7 * X ^ 2 - 66 * X - 219 : ℂ[X]).degree = 3 := by compute_degree!
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ 3 + 7 * X ^ 2 - 66 * X - 219 : ℂ[X])
    (by rw [hd]; norm_num)
  have hα' : α ^ 3 + 7 * α ^ 2 - 66 * α - 219 = 0 := by simpa [IsRoot] using hα
  refine ⟨α, ⟨![α ^ 2 - 9 * α - 73, 3 * (α ^ 2 - 9 * α - 73), 3 * (α ^ 2 - 9 * α - 73),
    4 * (α ^ 2 - 9 * α - 73), 5 * (α ^ 2 - 9 * α - 73), α * (α ^ 2 - 9 * α - 73),
    α * (3 * α + 87), α * (10 * α - 53)], ?_, ?_⟩, ?_⟩
  · intro h
    have h6 : α * (3 * α + 87) = 0 := by simpa using congrFun h 6
    have h7 : α * (10 * α - 53) = 0 := by simpa using congrFun h 7
    have hne : α ≠ 0 := by
      intro h0
      rw [h0] at hα'
      norm_num at hα'
    have h6' := (mul_eq_zero.mp h6).resolve_left hne
    have h7' := (mul_eq_zero.mp h7).resolve_left hne
    have : (1029 : ℂ) = 0 := by linear_combination 10 * h6' - 3 * h7'
    norm_num at this
  · ext i
    fin_cases i
    all_goals simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    all_goals first | ring1 | linear_combination (-(α - 20)) * hα'
  · intro n _ L hL
    have := hL
    exact not_in_cyclo α hα' n L
