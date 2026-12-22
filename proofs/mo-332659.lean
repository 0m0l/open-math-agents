import OMAStatements.S_mo_332659

/-!
Disproof of MathOverflow question 332659 (Catenarity and epimorphisms of rings).
https://mathoverflow.net/questions/332659
Credit: @Andyi955

We construct an explicit counterexample over K = FractionRing (MvPolynomial (Fin 3) ℚ):
three valuation rings V₁ (rank 3, value group ℤ ×ₗ ℤ ×ₗ ℤ), V₂ (rank 2, value group
ℤ ×ₗ ℝ, sharing the same x-adic coarsening with V₁), and V₃ (rank 3, value group
ℤ ×ₗ ℤ ×ₗ ℤ, shifted at (x - 1, y - 1, z)), all having residue field ℚ.
Let D = V₁ ∩ V₂ ∩ V₃, whose spectrum consists of exactly 8 primes.
Gluing all three maximal ideals of D gives R = ℚ + (n₁ ∩ n₂ ∩ n₃), whose spectrum
has 6 primes arranged as two chains of length 3 between ⊥ and J, so R is catenary.
Gluing n₂ and n₃ gives B = ℚ + (n₂ ∩ n₃), and localizing B at y gives R' = B[y⁻¹].
Then R ↪ R' is an epimorphism of commutative rings, while Spec(R') has 5 primes with
saturated chains ⊥ ⋖ A ⋖ I (length 2) and ⊥ ⋖ B₁ ⋖ B₂ ⋖ I (length 3), so R' is
not catenary.
-/

namespace MO332659

open OMA.S_mo_332659

abbrev Poly := MvPolynomial (Fin 3) ℚ
abbrev K := FractionRing Poly

/-! ### Section 1: Generic monomial valuations on Poly and K -/

section MonomialValBasic

variable {Γ : Type*} [AddCommGroup Γ]

def wFun (w : Fin 3 → Γ) (d : Fin 3 →₀ ℕ) : Γ :=
  d 0 • w 0 + d 1 • w 1 + d 2 • w 2

lemma wFun_zero (w : Fin 3 → Γ) : wFun w 0 = 0 := by
  simp [wFun]

lemma wFun_add (w : Fin 3 → Γ) (d₁ d₂ : Fin 3 →₀ ℕ) :
    wFun w (d₁ + d₂) = wFun w d₁ + wFun w d₂ := by
  simp only [wFun, Finsupp.add_apply, add_nsmul]
  abel

lemma wFun_single (w : Fin 3 → Γ) (i : Fin 3) :
    wFun w (Finsupp.single i 1) = w i := by
  fin_cases i <;> simp [wFun]

end MonomialValBasic

section MonomialValOrder

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]

noncomputable def valPFin (w : Fin 3 → Γ) (p : Poly) (hp : p ≠ 0) : Γ := by
  classical
  exact (p.support.image (wFun w)).min' (by
    rw [Finset.image_nonempty]
    exact MvPolynomial.support_nonempty.mpr hp)

lemma valPFin_le (w : Fin 3 → Γ) {p : Poly} (hp : p ≠ 0) {d : Fin 3 →₀ ℕ}
    (hd : d ∈ p.support) : valPFin w p hp ≤ wFun w d := by
  classical
  unfold valPFin
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hd)

lemma exists_min_monomial (w : Fin 3 → Γ) {p : Poly} (hp : p ≠ 0) :
    ∃ d ∈ p.support, wFun w d = valPFin w p hp := by
  classical
  have hmem : valPFin w p hp ∈ p.support.image (wFun w) := by
    unfold valPFin
    exact Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨d, hd, hwd⟩
  exact ⟨d, hd, hwd⟩

lemma exists_unique_min_monomial (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    {p : Poly} (hp : p ≠ 0) :
    ∃ d ∈ p.support, wFun w d = valPFin w p hp ∧
      ∀ e ∈ p.support, e ≠ d → valPFin w p hp < wFun w e := by
  rcases exists_min_monomial w hp with ⟨d, hd, hwd⟩
  refine ⟨d, hd, hwd, fun e he hed => ?_⟩
  have hle : valPFin w p hp ≤ wFun w e := valPFin_le w hp he
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply hed
  exact hw (heq.symm.trans hwd.symm)

lemma valPFin_neg (w : Fin 3 → Γ) {p : Poly} (hp : p ≠ 0) :
    valPFin w (-p) (neg_ne_zero.mpr hp) = valPFin w p hp := by
  classical
  unfold valPFin
  congr 1
  simp [MvPolynomial.support_neg]

lemma valPFin_add (w : Fin 3 → Γ) {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : p + q ≠ 0) :
    min (valPFin w p hp) (valPFin w q hq) ≤ valPFin w (p + q) hpq := by
  rcases exists_min_monomial w hpq with ⟨d, hd, hwd⟩
  rw [← hwd]
  have hd' : d ∈ p.support ∨ d ∈ q.support := by
    have hsub := MvPolynomial.support_add (p := p) (q := q)
    exact Finset.mem_union.mp (hsub hd)
  rcases hd' with hdp | hdq
  · exact le_trans (min_le_left _ _) (valPFin_le w hp hdp)
  · exact le_trans (min_le_right _ _) (valPFin_le w hq hdq)

lemma valPFin_C (w : Fin 3 → Γ) {c : ℚ} (hc : c ≠ 0) :
    valPFin w (MvPolynomial.C c) (by simpa using hc) = 0 := by
  classical
  unfold valPFin
  have hsupp : (MvPolynomial.C c : Poly).support = {0} := by
    ext d
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, hc, eq_comm]
  simp [hsupp, wFun_zero]

lemma valPFin_X (w : Fin 3 → Γ) (i : Fin 3) :
    valPFin w (MvPolynomial.X i) (MvPolynomial.X_ne_zero i) = w i := by
  classical
  unfold valPFin
  have hsupp : (MvPolynomial.X i : Poly).support = {Finsupp.single i 1} := by
    ext d
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
  simp [hsupp, wFun_single]

lemma exists_rat_valPFin_gt (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0) (heq : valPFin w p hp = valPFin w q hq) :
    ∃ c : ℚ, ∀ hr : p - MvPolynomial.C c * q ≠ 0,
      valPFin w q hq < valPFin w (p - MvPolynomial.C c * q) hr := by
  rcases exists_unique_min_monomial w hw hp with ⟨d₁, hd₁, hwd₁, huniq₁⟩
  rcases exists_unique_min_monomial w hw hq with ⟨d₂, hd₂, hwd₂, huniq₂⟩
  have hd_eq : d₁ = d₂ := hw (hwd₁.trans (heq.trans hwd₂.symm))
  subst hd_eq
  refine ⟨MvPolynomial.coeff d₁ p / MvPolynomial.coeff d₁ q, fun hr => ?_⟩
  rcases exists_min_monomial w hr with ⟨e, he, hwe⟩
  rw [← hwe]
  have he_ne : e ≠ d₁ := by
    intro h
    subst h
    have hcoeff0 : MvPolynomial.coeff e (p - MvPolynomial.C (MvPolynomial.coeff e p /
        MvPolynomial.coeff e q) * q) = 0 := by
      have hq0 : MvPolynomial.coeff e q ≠ 0 := MvPolynomial.mem_support_iff.mp hd₂
      simp [MvPolynomial.coeff_C_mul, div_mul_cancel₀ _ hq0]
    exact MvPolynomial.mem_support_iff.mp he hcoeff0
  have he_mem : e ∈ p.support ∨ e ∈ q.support := by
    have hne := MvPolynomial.mem_support_iff.mp he
    by_contra h
    push Not at h
    have h1 : MvPolynomial.coeff e p = 0 := not_not.mp ((MvPolynomial.mem_support_iff).not.mp h.1)
    have h2 : MvPolynomial.coeff e q = 0 := not_not.mp ((MvPolynomial.mem_support_iff).not.mp h.2)
    apply hne
    simp [MvPolynomial.coeff_C_mul, h1, h2]
  rcases he_mem with hep | heq'
  · rw [← heq]
    exact huniq₁ e hep he_ne
  · exact huniq₂ e heq' he_ne

end MonomialValOrder

section MonomialVal

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

lemma valPFin_mul (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0) :
    valPFin w (p * q) (mul_ne_zero hp hq) = valPFin w p hp + valPFin w q hq := by
  apply le_antisymm
  · rcases exists_unique_min_monomial w hw hp with ⟨d₁, hd₁, hwd₁, huniq₁⟩
    rcases exists_unique_min_monomial w hw hq with ⟨d₂, hd₂, hwd₂, huniq₂⟩
    have hcoeff : MvPolynomial.coeff (d₁ + d₂) (p * q) =
        MvPolynomial.coeff d₁ p * MvPolynomial.coeff d₂ q := by
      rw [MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (d₁, d₂)]
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        by_cases h1 : x.1 ∈ p.support
        · by_cases h2 : x.2 ∈ q.support
          · exfalso
            have hle1 : valPFin w p hp ≤ wFun w x.1 := valPFin_le w hp h1
            have hle2 : valPFin w q hq ≤ wFun w x.2 := valPFin_le w hq h2
            have hsum : wFun w x.1 + wFun w x.2 = valPFin w p hp + valPFin w q hq := by
              rw [← wFun_add, hx, wFun_add, hwd₁, hwd₂]
            have hlt : valPFin w p hp + valPFin w q hq < wFun w x.1 + wFun w x.2 := by
              by_cases hx1 : x.1 = d₁
              · have hx2 : x.2 ≠ d₂ := fun h => hne (Prod.ext hx1 h)
                have h2lt : valPFin w q hq < wFun w x.2 := huniq₂ x.2 h2 hx2
                exact add_lt_add_of_le_of_lt hle1 h2lt
              · have h1lt : valPFin w p hp < wFun w x.1 := huniq₁ x.1 h1 hx1
                exact add_lt_add_of_lt_of_le h1lt hle2
            exact lt_irrefl _ (hsum ▸ hlt)
          · rw [MvPolynomial.mem_support_iff, not_not] at h2
            simp [h2]
        · rw [MvPolynomial.mem_support_iff, not_not] at h1
          simp [h1]
      · intro hnot
        exfalso
        exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
    have hne0 : MvPolynomial.coeff (d₁ + d₂) (p * q) ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hd₁) (MvPolynomial.mem_support_iff.mp hd₂)
    have hmem : d₁ + d₂ ∈ (p * q).support := MvPolynomial.mem_support_iff.mpr hne0
    calc valPFin w (p * q) (mul_ne_zero hp hq)
        ≤ wFun w (d₁ + d₂) := valPFin_le w (mul_ne_zero hp hq) hmem
      _ = wFun w d₁ + wFun w d₂ := wFun_add w d₁ d₂
      _ = valPFin w p hp + valPFin w q hq := by rw [hwd₁, hwd₂]
  · rcases exists_min_monomial w (mul_ne_zero hp hq) with ⟨d, hd, hwd⟩
    rw [← hwd]
    have hne : MvPolynomial.coeff d (p * q) ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_mul] at hne
    obtain ⟨x, hx, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : x.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hterm)
    have h2 : x.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm)
    rw [← hx, wFun_add]
    exact add_le_add (valPFin_le w hp h1) (valPFin_le w hq h2)

/-! Extend monomial valuation from Poly to K = FractionRing Poly -/

lemma algEquiv_ne_zero (σ : Poly ≃ₐ[ℚ] Poly) {p : Poly} (hp : p ≠ 0) : σ p ≠ 0 :=
  fun h => hp (σ.injective (h.trans (map_zero σ).symm))

noncomputable def valK (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    (σ : Poly ≃ₐ[ℚ] Poly) (u : K) : WithTop Γ := by
  classical
  exact Localization.liftOn u
    (fun p q =>
      if hp : p = 0 then ⊤
      else ((valPFin w (σ p) (algEquiv_ne_zero σ hp) -
        valPFin w (σ q.1) (algEquiv_ne_zero σ (nonZeroDivisors.ne_zero q.2)) : Γ) : WithTop Γ))
    (fun {p₁ p₂ q₁ q₂} h => by
      rw [Localization.r_iff_exists] at h
      rcases h with ⟨r, hr⟩
      have hq1 : q₁.1 ≠ 0 := nonZeroDivisors.ne_zero q₁.2
      have hq2 : q₂.1 ≠ 0 := nonZeroDivisors.ne_zero q₂.2
      have hr0 : r.1 ≠ 0 := nonZeroDivisors.ne_zero r.2
      have hmul : q₂.1 * p₁ = q₁.1 * p₂ := mul_left_cancel₀ hr0 (by simpa [mul_assoc] using hr)
      by_cases hp1 : p₁ = 0
      · have hp2 : p₂ = 0 := by
          rw [hp1, mul_zero] at hmul
          exact (mul_eq_zero.mp hmul.symm).resolve_left hq1
        simp [hp1, hp2]
      · have hp2 : p₂ ≠ 0 := by
          intro h2
          rw [h2, mul_zero] at hmul
          exact hp1 ((mul_eq_zero.mp hmul).resolve_left hq2)
        simp only [hp1, hp2, ↓reduceDIte]
        congr 1
        have hσ : σ q₂.1 * σ p₁ = σ q₁.1 * σ p₂ := by
          rw [← map_mul, ← map_mul, hmul]
        have h1 : valPFin w (σ q₂.1 * σ p₁)
            (mul_ne_zero (algEquiv_ne_zero σ hq2) (algEquiv_ne_zero σ hp1)) =
            valPFin w (σ q₁.1 * σ p₂)
            (mul_ne_zero (algEquiv_ne_zero σ hq1) (algEquiv_ne_zero σ hp2)) := by
          congr 1
        rw [valPFin_mul w hw (algEquiv_ne_zero σ hq2) (algEquiv_ne_zero σ hp1),
          valPFin_mul w hw (algEquiv_ne_zero σ hq1) (algEquiv_ne_zero σ hp2)] at h1
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (valPFin w (σ p₁) _), h1, add_comm]))

lemma valK_mk (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    (σ : Poly ≃ₐ[ℚ] Poly) (p : Poly) (q : nonZeroDivisors Poly) (hp : p ≠ 0) :
    valK w hw σ (Localization.mk p q) =
      ((valPFin w (σ p) (algEquiv_ne_zero σ hp) -
        valPFin w (σ q.1) (algEquiv_ne_zero σ (nonZeroDivisors.ne_zero q.2)) : Γ) : WithTop Γ) := by
  classical
  unfold valK
  rw [Localization.liftOn_mk]
  simp [hp]

lemma valK_zero (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly) :
    valK w hw σ 0 = ⊤ := by
  classical
  rw [← Localization.mk_zero (1 : nonZeroDivisors Poly)]
  unfold valK
  rw [Localization.liftOn_mk]
  simp

lemma valK_eq_top_iff (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    (σ : Poly ≃ₐ[ℚ] Poly) (u : K) :
    valK w hw σ u = ⊤ ↔ u = 0 := by
  induction u using Localization.induction_on with
  | H x =>
    rcases x with ⟨p, q⟩
    by_cases hp : p = 0
    · subst hp
      simp [valK_zero]
    · rw [valK_mk w hw σ p q hp]
      constructor
      · intro h
        exact absurd h WithTop.coe_ne_top
      · intro h
        exfalso
        have : Localization.mk p q = Localization.mk 0 1 := by simpa using h
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at this
        rcases this with ⟨c, hc⟩
        have hc0 : c.1 ≠ 0 := nonZeroDivisors.ne_zero c.2
        have h0 : p = 0 := by
          have : c.1 * p = 0 := by simpa using hc
          exact (mul_eq_zero.mp this).resolve_left hc0
        exact hp h0

omit [IsOrderedAddMonoid Γ] in
lemma valPFin_sigma_one (w : Fin 3 → Γ) (σ : Poly ≃ₐ[ℚ] Poly) :
    valPFin w (σ 1) (algEquiv_ne_zero σ one_ne_zero) = 0 := by
  have h1 : σ 1 = MvPolynomial.C (1 : ℚ) := by simp
  have : valPFin w (σ 1) (algEquiv_ne_zero σ one_ne_zero) =
      valPFin w (MvPolynomial.C (1 : ℚ)) (by simp) := by
    congr 1
  rw [this]
  exact valPFin_C w one_ne_zero

lemma valK_algebraMap (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    (σ : Poly ≃ₐ[ℚ] Poly) (p : Poly) (hp : p ≠ 0) :
    valK w hw σ (algebraMap Poly K p) =
      WithTop.some (valPFin w (σ p) (algEquiv_ne_zero σ hp)) := by
  change valK w hw σ (Localization.mk p 1) = _
  rw [valK_mk w hw σ p 1 hp]
  have h1 : valPFin w (σ (1 : nonZeroDivisors Poly).1)
      (algEquiv_ne_zero σ (nonZeroDivisors.ne_zero (1 : nonZeroDivisors Poly).2)) = (0 : Γ) :=
    valPFin_sigma_one w σ
  rw [h1, sub_zero]

lemma valK_one (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly) :
    valK w hw σ 1 = 0 := by
  have h := valK_algebraMap w hw σ 1 one_ne_zero
  rw [map_one] at h
  rw [h, valPFin_sigma_one w σ]
  rfl

lemma valK_rat (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly)
    {c : ℚ} (hc : c ≠ 0) :
    valK w hw σ (c : K) = 0 := by
  have hEq : (c : K) = algebraMap Poly K (MvPolynomial.C c) := by
    rw [← MvPolynomial.algebraMap_eq]
    change (algebraMap ℚ K) c = algebraMap Poly K (algebraMap ℚ Poly c)
    rw [← RingHom.comp_apply, ← IsScalarTower.algebraMap_eq]
  have hcP : (MvPolynomial.C c : Poly) ≠ 0 := by simpa using hc
  rw [hEq, valK_algebraMap w hw σ (MvPolynomial.C c) hcP]
  have hσc : σ (MvPolynomial.C c) = MvPolynomial.C c := by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  have h0 : valPFin w (σ (MvPolynomial.C c)) (algEquiv_ne_zero σ hcP) = 0 := by
    have : valPFin w (σ (MvPolynomial.C c)) (algEquiv_ne_zero σ hcP) =
        valPFin w (MvPolynomial.C c) hcP := by congr 1
    rw [this]
    exact valPFin_C w hc
  rw [h0]
  rfl

lemma valK_neg (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly)
    (u : K) : valK w hw σ (-u) = valK w hw σ u := by
  induction u using Localization.induction_on with
  | H x =>
    rcases x with ⟨p, q⟩
    rw [Localization.neg_mk]
    by_cases hp : p = 0
    · subst hp
      simp [valK_zero]
    · rw [valK_mk w hw σ (-p) q (neg_ne_zero.mpr hp), valK_mk w hw σ p q hp]
      congr 1
      have hneg : valPFin w (σ (-p)) (algEquiv_ne_zero σ (neg_ne_zero.mpr hp)) =
          valPFin w (σ p) (algEquiv_ne_zero σ hp) := by
        have : valPFin w (σ (-p)) (algEquiv_ne_zero σ (neg_ne_zero.mpr hp)) =
            valPFin w (-σ p) (neg_ne_zero.mpr (algEquiv_ne_zero σ hp)) := by
          congr 1; simp
        rw [this]
        exact valPFin_neg w _
      rw [hneg]

lemma valK_mul (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly)
    (u v : K) : valK w hw σ (u * v) = valK w hw σ u + valK w hw σ v := by
  induction u, v using Localization.induction_on₂ with
  | H x y =>
    rcases x with ⟨p₁, q₁⟩
    rcases y with ⟨p₂, q₂⟩
    rw [Localization.mk_mul]
    by_cases hp1 : p₁ = 0
    · subst hp1
      simp [valK_zero]
    · by_cases hp2 : p₂ = 0
      · subst hp2
        simp [valK_zero]
      · rw [valK_mk w hw σ (p₁ * p₂) (q₁ * q₂) (mul_ne_zero hp1 hp2),
          valK_mk w hw σ p₁ q₁ hp1, valK_mk w hw σ p₂ q₂ hp2, ← WithTop.coe_add]
        congr 1
        have hq1 : q₁.1 ≠ 0 := nonZeroDivisors.ne_zero q₁.2
        have hq2 : q₂.1 ≠ 0 := nonZeroDivisors.ne_zero q₂.2
        have hnum : valPFin w (σ (p₁ * p₂)) (algEquiv_ne_zero σ (mul_ne_zero hp1 hp2)) =
            valPFin w (σ p₁) (algEquiv_ne_zero σ hp1) +
            valPFin w (σ p₂) (algEquiv_ne_zero σ hp2) := by
          have : valPFin w (σ (p₁ * p₂)) (algEquiv_ne_zero σ (mul_ne_zero hp1 hp2)) =
              valPFin w (σ p₁ * σ p₂)
                (mul_ne_zero (algEquiv_ne_zero σ hp1) (algEquiv_ne_zero σ hp2)) := by
            congr 1; simp
          rw [this]
          exact valPFin_mul w hw _ _
        have hden : valPFin w (σ (q₁ * q₂).1) (algEquiv_ne_zero σ (mul_ne_zero hq1 hq2)) =
            valPFin w (σ q₁.1) (algEquiv_ne_zero σ hq1) +
            valPFin w (σ q₂.1) (algEquiv_ne_zero σ hq2) := by
          have : valPFin w (σ (q₁ * q₂).1) (algEquiv_ne_zero σ (mul_ne_zero hq1 hq2)) =
              valPFin w (σ q₁.1 * σ q₂.1)
                (mul_ne_zero (algEquiv_ne_zero σ hq1) (algEquiv_ne_zero σ hq2)) := by
            congr 1; simp
          rw [this]
          exact valPFin_mul w hw _ _
        rw [hnum, hden]
        abel

lemma valK_pow (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly)
    (u : K) (n : ℕ) : valK w hw σ (u ^ n) = n • valK w hw σ u := by
  induction n with
  | zero => simp [valK_one]
  | succ n ih =>
    rw [pow_succ, valK_mul, ih, succ_nsmul]

lemma valK_add (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly)
    (u v : K) : min (valK w hw σ u) (valK w hw σ v) ≤ valK w hw σ (u + v) := by
  induction u, v using Localization.induction_on₂ with
  | H x y =>
    rcases x with ⟨p₁, q₁⟩
    rcases y with ⟨p₂, q₂⟩
    by_cases hp1 : p₁ = 0
    · subst hp1
      rw [Localization.mk_zero, zero_add, valK_zero, min_eq_right le_top]
    · by_cases hp2 : p₂ = 0
      · subst hp2
        rw [Localization.mk_zero, add_zero, valK_zero, min_eq_left le_top]
      · rw [Localization.add_mk]
        by_cases hsum : q₂.1 * p₁ + q₁.1 * p₂ = 0
        · have hsum' : q₁.1 * p₂ + q₂.1 * p₁ = 0 := by rw [add_comm]; exact hsum
          rw [hsum', Localization.mk_zero, valK_zero]
          exact le_top
        · have hsum' : q₁.1 * p₂ + q₂.1 * p₁ ≠ 0 := by rw [add_comm]; exact hsum
          have hq1 : q₁.1 ≠ 0 := nonZeroDivisors.ne_zero q₁.2
          have hq2 : q₂.1 ≠ 0 := nonZeroDivisors.ne_zero q₂.2
          rw [valK_mk w hw σ (q₁.1 * p₂ + q₂.1 * p₁) (q₁ * q₂) hsum',
            valK_mk w hw σ p₁ q₁ hp1, valK_mk w hw σ p₂ q₂ hp2,
            ← WithTop.coe_min, WithTop.coe_le_coe]
          have hadd := valPFin_add w (p := σ (q₁.1 * p₂)) (q := σ (q₂.1 * p₁))
            (algEquiv_ne_zero σ (mul_ne_zero hq1 hp2))
            (algEquiv_ne_zero σ (mul_ne_zero hq2 hp1))
            (by rw [← map_add]; exact algEquiv_ne_zero σ hsum')
          have h1 : valPFin w (σ (q₁.1 * p₂)) (algEquiv_ne_zero σ (mul_ne_zero hq1 hp2)) =
              valPFin w (σ q₁.1) (algEquiv_ne_zero σ hq1) +
              valPFin w (σ p₂) (algEquiv_ne_zero σ hp2) := by
            have : valPFin w (σ (q₁.1 * p₂)) (algEquiv_ne_zero σ (mul_ne_zero hq1 hp2)) =
                valPFin w (σ q₁.1 * σ p₂)
                  (mul_ne_zero (algEquiv_ne_zero σ hq1) (algEquiv_ne_zero σ hp2)) := by
              congr 1; simp
            rw [this]; exact valPFin_mul w hw _ _
          have h2 : valPFin w (σ (q₂.1 * p₁)) (algEquiv_ne_zero σ (mul_ne_zero hq2 hp1)) =
              valPFin w (σ q₂.1) (algEquiv_ne_zero σ hq2) +
              valPFin w (σ p₁) (algEquiv_ne_zero σ hp1) := by
            have : valPFin w (σ (q₂.1 * p₁)) (algEquiv_ne_zero σ (mul_ne_zero hq2 hp1)) =
                valPFin w (σ q₂.1 * σ p₁)
                  (mul_ne_zero (algEquiv_ne_zero σ hq2) (algEquiv_ne_zero σ hp1)) := by
              congr 1; simp
            rw [this]; exact valPFin_mul w hw _ _
          have hden : valPFin w (σ (q₁ * q₂).1) (algEquiv_ne_zero σ (mul_ne_zero hq1 hq2)) =
              valPFin w (σ q₁.1) (algEquiv_ne_zero σ hq1) +
              valPFin w (σ q₂.1) (algEquiv_ne_zero σ hq2) := by
            have : valPFin w (σ (q₁ * q₂).1) (algEquiv_ne_zero σ (mul_ne_zero hq1 hq2)) =
                valPFin w (σ q₁.1 * σ q₂.1)
                  (mul_ne_zero (algEquiv_ne_zero σ hq1) (algEquiv_ne_zero σ hq2)) := by
              congr 1; simp
            rw [this]; exact valPFin_mul w hw _ _
          have hσsum : valPFin w (σ (q₁.1 * p₂ + q₂.1 * p₁)) (algEquiv_ne_zero σ hsum') =
              valPFin w (σ (q₁.1 * p₂) + σ (q₂.1 * p₁))
                (by rw [← map_add]; exact algEquiv_ne_zero σ hsum') := by
            congr 1; simp
          rw [hσsum, hden]
          rw [h1, h2] at hadd
          have hsub : min (valPFin w (σ p₁) (algEquiv_ne_zero σ hp1) -
                valPFin w (σ q₁.1) (algEquiv_ne_zero σ hq1))
              (valPFin w (σ p₂) (algEquiv_ne_zero σ hp2) -
                valPFin w (σ q₂.1) (algEquiv_ne_zero σ hq2)) +
              (valPFin w (σ q₁.1) (algEquiv_ne_zero σ hq1) +
                valPFin w (σ q₂.1) (algEquiv_ne_zero σ hq2)) ≤
              valPFin w (σ (q₁.1 * p₂) + σ (q₂.1 * p₁))
                (by rw [← map_add]; exact algEquiv_ne_zero σ hsum') := by
            calc _ = min ((valPFin w (σ p₁) (algEquiv_ne_zero σ hp1) -
                      valPFin w (σ q₁.1) (algEquiv_ne_zero σ hq1)) +
                    (valPFin w (σ q₁.1) (algEquiv_ne_zero σ hq1) +
                      valPFin w (σ q₂.1) (algEquiv_ne_zero σ hq2)))
                    ((valPFin w (σ p₂) (algEquiv_ne_zero σ hp2) -
                      valPFin w (σ q₂.1) (algEquiv_ne_zero σ hq2)) +
                    (valPFin w (σ q₁.1) (algEquiv_ne_zero σ hq1) +
                      valPFin w (σ q₂.1) (algEquiv_ne_zero σ hq2))) :=
                      (min_add_add_right _ _ _).symm
              _ = min (valPFin w (σ q₁.1) (algEquiv_ne_zero σ hq1) +
                      valPFin w (σ p₂) (algEquiv_ne_zero σ hp2))
                    (valPFin w (σ q₂.1) (algEquiv_ne_zero σ hq2) +
                      valPFin w (σ p₁) (algEquiv_ne_zero σ hp1)) := by
                      rw [min_comm]
                      congr 1 <;> abel
              _ ≤ _ := hadd
          exact le_sub_iff_add_le.mpr hsub

lemma valK_add_eq_left_of_lt (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    (σ : Poly ≃ₐ[ℚ] Poly) {u v : K} (h : valK w hw σ u < valK w hw σ v) :
    valK w hw σ (u + v) = valK w hw σ u := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have h1 : min (valK w hw σ (u + v)) (valK w hw σ (-v)) ≤ valK w hw σ (u + v + -v) :=
      valK_add w hw σ (u + v) (-v)
    rw [add_neg_cancel_right, valK_neg] at h1
    have h2 : valK w hw σ u < min (valK w hw σ (u + v)) (valK w hw σ v) := lt_min hgt h
    exact lt_irrefl _ (lt_of_lt_of_le h2 h1)
  · calc valK w hw σ u = min (valK w hw σ u) (valK w hw σ v) := (min_eq_left h.le).symm
      _ ≤ valK w hw σ (u + v) := valK_add w hw σ u v

lemma valK_inv_eq (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly)
    {u : K} (hu : u ≠ 0) {g : Γ} (hg : valK w hw σ u = (g : WithTop Γ)) :
    valK w hw σ u⁻¹ = ((-g : Γ) : WithTop Γ) := by
  have h1 : valK w hw σ (u * u⁻¹) = 0 := by rw [mul_inv_cancel₀ hu, valK_one]
  rw [valK_mul, hg] at h1
  have hne : valK w hw σ u⁻¹ ≠ ⊤ :=
    (valK_eq_top_iff w hw σ u⁻¹).not.mpr (inv_ne_zero hu)
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨g', hg'⟩
  rw [← hg'] at h1 ⊢
  rw [← WithTop.coe_add] at h1
  have hsum : g + g' = 0 := WithTop.coe_eq_coe.mp (by simpa using h1)
  congr 1
  exact eq_neg_of_add_eq_zero_right hsum

lemma valK_inv_nonneg_of_nonpos (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    (σ : Poly ≃ₐ[ℚ] Poly) {u : K} (hu : valK w hw σ u ≤ 0) :
    0 ≤ valK w hw σ u⁻¹ := by
  have hu0 : u ≠ 0 := by
    intro h
    subst h
    rw [valK_zero] at hu
    exact not_le_of_gt (WithTop.coe_lt_top (0 : Γ)) hu
  have hne : valK w hw σ u ≠ ⊤ := (valK_eq_top_iff w hw σ u).not.mpr hu0
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨g, hg⟩
  rw [valK_inv_eq w hw σ hu0 hg.symm]
  have hg0 : g ≤ 0 := WithTop.coe_le_coe.mp (by rw [hg]; exact hu)
  exact WithTop.coe_le_coe.mpr (neg_nonneg.mpr hg0)

lemma valK_inv_pos_of_neg (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    (σ : Poly ≃ₐ[ℚ] Poly) {u : K} (hu : valK w hw σ u < 0) :
    0 < valK w hw σ u⁻¹ := by
  have hu0 : u ≠ 0 := by
    intro h
    subst h
    rw [valK_zero] at hu
    exact not_lt_of_ge le_top hu
  have hne : valK w hw σ u ≠ ⊤ := (valK_eq_top_iff w hw σ u).not.mpr hu0
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨g, hg⟩
  rw [valK_inv_eq w hw σ hu0 hg.symm]
  have hg0 : g < 0 := WithTop.coe_lt_coe.mp (by rw [hg]; exact hu)
  exact WithTop.coe_lt_coe.mpr (neg_pos.mpr hg0)

lemma exists_rat_valK_gt (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    (σ : Poly ≃ₐ[ℚ] Poly) {u : K} (hu : 0 ≤ valK w hw σ u) :
    ∃ c : ℚ, 0 < valK w hw σ (u - (c : K)) := by
  rcases eq_or_lt_of_le hu with h0 | hpos
  · induction u using Localization.induction_on with
    | H x =>
      rcases x with ⟨p, q⟩
      have hp : p ≠ 0 := by
        intro h
        subst h
        rw [Localization.mk_zero, valK_zero] at h0
        exact WithTop.coe_ne_top h0
      have hq : q.1 ≠ 0 := nonZeroDivisors.ne_zero q.2
      rw [valK_mk w hw σ p q hp] at h0
      have hsub : valPFin w (σ p) (algEquiv_ne_zero σ hp) -
          valPFin w (σ q.1) (algEquiv_ne_zero σ hq) = 0 :=
        (WithTop.coe_eq_coe.mp h0).symm
      have heq : valPFin w (σ p) (algEquiv_ne_zero σ hp) =
          valPFin w (σ q.1) (algEquiv_ne_zero σ hq) :=
        sub_eq_zero.mp hsub
      rcases exists_rat_valPFin_gt w hw (algEquiv_ne_zero σ hp) (algEquiv_ne_zero σ hq) heq
        with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hsub_eq : Localization.mk p q - (c : K) =
          Localization.mk (p - MvPolynomial.C c * q.1) q := by
        have hcK : (c : K) = Localization.mk (MvPolynomial.C c * q.1) q := by
          have hc1 : (c : K) = algebraMap Poly K (MvPolynomial.C c) := by
            rw [← MvPolynomial.algebraMap_eq]
            change (algebraMap ℚ K) c = algebraMap Poly K (algebraMap ℚ Poly c)
            rw [← RingHom.comp_apply, ← IsScalarTower.algebraMap_eq]
          rw [hc1]
          change Localization.mk (MvPolynomial.C c) 1 = Localization.mk (MvPolynomial.C c * q.1) q
          rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          change (1 : Poly) * (q.1 * MvPolynomial.C c) = (1 : Poly) * (1 * (MvPolynomial.C c * q.1))
          ring
        rw [hcK, sub_eq_add_neg, Localization.neg_mk, Localization.add_mk]
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        change (1 : Poly) * (q.1 * (q.1 * -(MvPolynomial.C c * q.1) + q.1 * p)) =
          (1 : Poly) * ((q.1 * q.1) * (p - MvPolynomial.C c * q.1))
        ring
      rw [hsub_eq]
      by_cases hr : p - MvPolynomial.C c * q.1 = 0
      · rw [hr, Localization.mk_zero, valK_zero]
        exact WithTop.coe_lt_top 0
      · rw [valK_mk w hw σ (p - MvPolynomial.C c * q.1) q hr]
        have hσc : σ (MvPolynomial.C c) = MvPolynomial.C c := by
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        have hσr : σ (p - MvPolynomial.C c * q.1) = σ p - MvPolynomial.C c * σ q.1 := by
          rw [map_sub, map_mul, hσc]
        have hr' : σ p - MvPolynomial.C c * σ q.1 ≠ 0 := by
          rw [← hσr]; exact algEquiv_ne_zero σ hr
        have hlt : valPFin w (σ q.1) (algEquiv_ne_zero σ hq) <
            valPFin w (σ (p - MvPolynomial.C c * q.1)) (algEquiv_ne_zero σ hr) := by
          have heqv : valPFin w (σ (p - MvPolynomial.C c * q.1)) (algEquiv_ne_zero σ hr) =
              valPFin w (σ p - MvPolynomial.C c * σ q.1) hr' := by congr 1
          rw [heqv]
          exact hc hr'
        exact WithTop.coe_lt_coe.mpr (sub_pos.mpr hlt)
  · exact ⟨0, by simpa using hpos⟩

noncomputable def valSubring (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    (σ : Poly ≃ₐ[ℚ] Poly) : Subring K where
  carrier := {u : K | 0 ≤ valK w hw σ u}
  mul_mem' ha hb := by
    change 0 ≤ valK w hw σ (_ * _)
    rw [valK_mul]
    exact add_nonneg ha hb
  one_mem' := by
    change 0 ≤ valK w hw σ 1
    rw [valK_one]
  add_mem' ha hb := le_trans (le_min ha hb) (valK_add w hw σ _ _)
  zero_mem' := by
    change 0 ≤ valK w hw σ 0
    rw [valK_zero]
    exact le_top
  neg_mem' ha := by
    change 0 ≤ valK w hw σ (-_)
    rw [valK_neg]
    exact ha

lemma valSubring_mem_of_le (w : Fin 3 → Γ) (hw : Function.Injective (wFun w))
    (σ : Poly ≃ₐ[ℚ] Poly) {P : Ideal (valSubring w hw σ)}
    {u v : valSubring w hw σ} (hu : u ∈ P) (hle : valK w hw σ u.1 ≤ valK w hw σ v.1) :
    v ∈ P := by
  by_cases hu0 : u.1 = 0
  · rw [hu0, valK_zero] at hle
    have hv0 : v.1 = 0 := (valK_eq_top_iff w hw σ v.1).mp (top_le_iff.mp hle)
    have : v = 0 := Subtype.ext hv0
    rw [this]
    exact P.zero_mem
  · have hq : 0 ≤ valK w hw σ (v.1 * u.1⁻¹) := by
      rw [valK_mul]
      have hne : valK w hw σ u.1 ≠ ⊤ := (valK_eq_top_iff w hw σ u.1).not.mpr hu0
      rcases WithTop.ne_top_iff_exists.mp hne with ⟨gu, hgu⟩
      rw [valK_inv_eq w hw σ hu0 hgu.symm]
      by_cases hv0 : v.1 = 0
      · rw [hv0, valK_zero]
        exact le_top
      · have hnev : valK w hw σ v.1 ≠ ⊤ := (valK_eq_top_iff w hw σ v.1).not.mpr hv0
        rcases WithTop.ne_top_iff_exists.mp hnev with ⟨gv, hgv⟩
        rw [← hgv, ← WithTop.coe_add]
        have hle' : gu ≤ gv := WithTop.coe_le_coe.mp (by rw [hgu, hgv]; exact hle)
        exact WithTop.coe_le_coe.mpr (by
          rw [← sub_eq_add_neg, sub_nonneg]
          exact hle')
    let q : valSubring w hw σ := ⟨v.1 * u.1⁻¹, hq⟩
    have hmul : q * u = v := Subtype.ext (by simp [q, inv_mul_cancel_right₀ hu0])
    rw [← hmul]
    exact P.mul_mem_left q hu

end MonomialVal

/-! ### Section 2: The three concrete valuations v₁, v₂, v₃ -/

abbrev Γ₁ := ℤ ×ₗ ℤ ×ₗ ℤ
abbrev Γ₂ := ℤ ×ₗ ℝ

def mkΓ₁ (a b c : ℤ) : Γ₁ := toLex (a, toLex (b, c))
def mkΓ₂ (a : ℤ) (r : ℝ) : Γ₂ := toLex (a, r)

lemma Γ₁_le_iff (x y : Γ₁) :
    x ≤ y ↔ (ofLex x).1 < (ofLex y).1 ∨
      ((ofLex x).1 = (ofLex y).1 ∧
        ((ofLex (ofLex x).2).1 < (ofLex (ofLex y).2).1 ∨
          ((ofLex (ofLex x).2).1 = (ofLex (ofLex y).2).1 ∧
            (ofLex (ofLex x).2).2 ≤ (ofLex (ofLex y).2).2))) := by
  rw [Prod.Lex.le_iff, Prod.Lex.le_iff]

lemma Γ₁_lt_iff (x y : Γ₁) :
    x < y ↔ (ofLex x).1 < (ofLex y).1 ∨
      ((ofLex x).1 = (ofLex y).1 ∧
        ((ofLex (ofLex x).2).1 < (ofLex (ofLex y).2).1 ∨
          ((ofLex (ofLex x).2).1 = (ofLex (ofLex y).2).1 ∧
            (ofLex (ofLex x).2).2 < (ofLex (ofLex y).2).2))) := by
  rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]

lemma Γ₁_nonneg_iff (x : Γ₁) :
    (0 : Γ₁) ≤ x ↔ 0 < (ofLex x).1 ∨
      ((ofLex x).1 = 0 ∧
        (0 < (ofLex (ofLex x).2).1 ∨
          ((ofLex (ofLex x).2).1 = 0 ∧ 0 ≤ (ofLex (ofLex x).2).2))) := by
  rw [Γ₁_le_iff]
  change 0 < (ofLex x).1 ∨ ((0 : ℤ) = (ofLex x).1 ∧ (0 < (ofLex (ofLex x).2).1 ∨
    ((0 : ℤ) = (ofLex (ofLex x).2).1 ∧ 0 ≤ (ofLex (ofLex x).2).2))) ↔ _
  simp only [eq_comm]

lemma Γ₁_pos_iff (x : Γ₁) :
    (0 : Γ₁) < x ↔ 0 < (ofLex x).1 ∨
      ((ofLex x).1 = 0 ∧
        (0 < (ofLex (ofLex x).2).1 ∨
          ((ofLex (ofLex x).2).1 = 0 ∧ 0 < (ofLex (ofLex x).2).2))) := by
  rw [Γ₁_lt_iff]
  change 0 < (ofLex x).1 ∨ ((0 : ℤ) = (ofLex x).1 ∧ (0 < (ofLex (ofLex x).2).1 ∨
    ((0 : ℤ) = (ofLex (ofLex x).2).1 ∧ 0 < (ofLex (ofLex x).2).2))) ↔ _
  simp only [eq_comm]

lemma Γ₂_le_iff (x y : Γ₂) :
    x ≤ y ↔ (ofLex x).1 < (ofLex y).1 ∨ ((ofLex x).1 = (ofLex y).1 ∧ (ofLex x).2 ≤ (ofLex y).2) :=
  Prod.Lex.le_iff

lemma Γ₂_lt_iff (x y : Γ₂) :
    x < y ↔ (ofLex x).1 < (ofLex y).1 ∨ ((ofLex x).1 = (ofLex y).1 ∧ (ofLex x).2 < (ofLex y).2) :=
  Prod.Lex.lt_iff

lemma Γ₂_nonneg_iff (x : Γ₂) :
    (0 : Γ₂) ≤ x ↔ 0 < (ofLex x).1 ∨ ((ofLex x).1 = 0 ∧ 0 ≤ (ofLex x).2) := by
  rw [Γ₂_le_iff]
  change 0 < (ofLex x).1 ∨ ((0 : ℤ) = (ofLex x).1 ∧ 0 ≤ (ofLex x).2) ↔ _
  simp only [eq_comm]

lemma Γ₂_pos_iff (x : Γ₂) :
    (0 : Γ₂) < x ↔ 0 < (ofLex x).1 ∨ ((ofLex x).1 = 0 ∧ 0 < (ofLex x).2) := by
  rw [Γ₂_lt_iff]
  change 0 < (ofLex x).1 ∨ ((0 : ℤ) = (ofLex x).1 ∧ 0 < (ofLex x).2) ↔ _
  simp only [eq_comm]

def w₁ : Fin 3 → Γ₁
  | 0 => mkΓ₁ 1 0 0
  | 1 => mkΓ₁ 0 1 0
  | 2 => mkΓ₁ 0 0 1

noncomputable def w₂ : Fin 3 → Γ₂
  | 0 => mkΓ₂ 1 0
  | 1 => mkΓ₂ 0 1
  | 2 => mkΓ₂ 0 (Real.sqrt 2)

lemma wFun_w₁_eq (d : Fin 3 →₀ ℕ) :
    wFun w₁ d = mkΓ₁ (d 0 : ℤ) (d 1 : ℤ) (d 2 : ℤ) := by
  apply ofLex.injective
  apply Prod.ext
  · simp [wFun, w₁, mkΓ₁]
  · apply ofLex.injective
    apply Prod.ext <;> simp [wFun, w₁, mkΓ₁]

lemma hw₁_inj : Function.Injective (wFun w₁) := by
  intro d₁ d₂ h
  rw [wFun_w₁_eq, wFun_w₁_eq] at h
  have h' : ((d₁ 0 : ℤ), ((d₁ 1 : ℤ), (d₁ 2 : ℤ))) =
      ((d₂ 0 : ℤ), ((d₂ 1 : ℤ), (d₂ 2 : ℤ))) := h
  have h0 : d₁ 0 = d₂ 0 := Int.ofNat.inj (congrArg Prod.fst h')
  have h1 : d₁ 1 = d₂ 1 := Int.ofNat.inj (congrArg (fun x => x.2.1) h')
  have h2 : d₁ 2 = d₂ 2 := Int.ofNat.inj (congrArg (fun x => x.2.2) h')
  ext i
  fin_cases i <;> assumption

lemma wFun_w₂_eq (d : Fin 3 →₀ ℕ) :
    wFun w₂ d = mkΓ₂ (d 0 : ℤ) ((d 1 : ℝ) + (d 2 : ℝ) * Real.sqrt 2) := by
  apply ofLex.injective
  ext <;> simp [wFun, w₂, mkΓ₂]

lemma hw₂_inj : Function.Injective (wFun w₂) := by
  intro d₁ d₂ h
  rw [wFun_w₂_eq, wFun_w₂_eq] at h
  have h' : ((d₁ 0 : ℤ), (d₁ 1 : ℝ) + (d₁ 2 : ℝ) * Real.sqrt 2) =
      ((d₂ 0 : ℤ), (d₂ 1 : ℝ) + (d₂ 2 : ℝ) * Real.sqrt 2) := h
  have h0 : d₁ 0 = d₂ 0 := Int.ofNat.inj (congrArg Prod.fst h')
  have hr : (d₁ 1 : ℝ) + (d₁ 2 : ℝ) * Real.sqrt 2 = (d₂ 1 : ℝ) + (d₂ 2 : ℝ) * Real.sqrt 2 :=
    congrArg Prod.snd h'
  have h2 : d₁ 2 = d₂ 2 := by
    by_contra hne
    have hdiff : ((d₁ 2 : ℝ) - (d₂ 2 : ℝ)) ≠ 0 := by
      intro h0'
      exact hne (Nat.cast_injective (sub_eq_zero.mp h0'))
    have hsqrt : Real.sqrt 2 = (((d₂ 1 : ℚ) - (d₁ 1 : ℚ)) / ((d₁ 2 : ℚ) - (d₂ 2 : ℚ)) : ℚ) := by
      push_cast
      rw [eq_div_iff hdiff]
      linarith
    exact irrational_sqrt_two ⟨((d₂ 1 : ℚ) - (d₁ 1 : ℚ)) / ((d₁ 2 : ℚ) - (d₂ 2 : ℚ)), hsqrt.symm⟩
  have h1 : d₁ 1 = d₂ 1 := by
    rw [h2] at hr
    exact Nat.cast_injective (add_right_cancel hr)
  ext i
  fin_cases i <;> assumption

noncomputable def σ₁ : Poly ≃ₐ[ℚ] Poly := AlgEquiv.refl

noncomputable def σ₂ : Poly ≃ₐ[ℚ] Poly :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin 3 =>
      match i with
      | 0 => MvPolynomial.X 0
      | 1 => MvPolynomial.X 1 + 1
      | 2 => MvPolynomial.X 2)
    (MvPolynomial.aeval fun i : Fin 3 =>
      match i with
      | 0 => MvPolynomial.X 0
      | 1 => MvPolynomial.X 1 - 1
      | 2 => MvPolynomial.X 2)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp)

noncomputable def σ₃ : Poly ≃ₐ[ℚ] Poly :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin 3 =>
      match i with
      | 0 => MvPolynomial.X 0 + 1
      | 1 => MvPolynomial.X 1 + 1
      | 2 => MvPolynomial.X 2)
    (MvPolynomial.aeval fun i : Fin 3 =>
      match i with
      | 0 => MvPolynomial.X 0 - 1
      | 1 => MvPolynomial.X 1 - 1
      | 2 => MvPolynomial.X 2)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp)

noncomputable abbrev v₁ (u : K) : WithTop Γ₁ := valK w₁ hw₁_inj σ₁ u
noncomputable abbrev v₂ (u : K) : WithTop Γ₂ := valK w₂ hw₂_inj σ₂ u
noncomputable abbrev v₃ (u : K) : WithTop Γ₁ := valK w₁ hw₁_inj σ₃ u

lemma v₁_zero : v₁ 0 = ⊤ := valK_zero w₁ hw₁_inj σ₁
lemma v₂_zero : v₂ 0 = ⊤ := valK_zero w₂ hw₂_inj σ₂
lemma v₃_zero : v₃ 0 = ⊤ := valK_zero w₁ hw₁_inj σ₃
lemma v₁_one : v₁ 1 = 0 := valK_one w₁ hw₁_inj σ₁
lemma v₂_one : v₂ 1 = 0 := valK_one w₂ hw₂_inj σ₂
lemma v₃_one : v₃ 1 = 0 := valK_one w₁ hw₁_inj σ₃
lemma v₁_neg (u : K) : v₁ (-u) = v₁ u := valK_neg w₁ hw₁_inj σ₁ u
lemma v₂_neg (u : K) : v₂ (-u) = v₂ u := valK_neg w₂ hw₂_inj σ₂ u
lemma v₃_neg (u : K) : v₃ (-u) = v₃ u := valK_neg w₁ hw₁_inj σ₃ u
lemma v₁_mul (u v : K) : v₁ (u * v) = v₁ u + v₁ v := valK_mul w₁ hw₁_inj σ₁ u v
lemma v₂_mul (u v : K) : v₂ (u * v) = v₂ u + v₂ v := valK_mul w₂ hw₂_inj σ₂ u v
lemma v₃_mul (u v : K) : v₃ (u * v) = v₃ u + v₃ v := valK_mul w₁ hw₁_inj σ₃ u v
lemma v₁_pow (u : K) (n : ℕ) : v₁ (u ^ n) = n • v₁ u := valK_pow w₁ hw₁_inj σ₁ u n
lemma v₂_pow (u : K) (n : ℕ) : v₂ (u ^ n) = n • v₂ u := valK_pow w₂ hw₂_inj σ₂ u n
lemma v₃_pow (u : K) (n : ℕ) : v₃ (u ^ n) = n • v₃ u := valK_pow w₁ hw₁_inj σ₃ u n
lemma v₁_rat {c : ℚ} (hc : c ≠ 0) : v₁ (c : K) = 0 := valK_rat w₁ hw₁_inj σ₁ hc
lemma v₂_rat {c : ℚ} (hc : c ≠ 0) : v₂ (c : K) = 0 := valK_rat w₂ hw₂_inj σ₂ hc
lemma v₃_rat {c : ℚ} (hc : c ≠ 0) : v₃ (c : K) = 0 := valK_rat w₁ hw₁_inj σ₃ hc
lemma v₁_algebraMap (p : Poly) (hp : p ≠ 0) :
    v₁ (algebraMap Poly K p) = WithTop.some (valPFin w₁ (σ₁ p) (algEquiv_ne_zero σ₁ hp)) :=
  valK_algebraMap w₁ hw₁_inj σ₁ p hp
lemma v₂_algebraMap (p : Poly) (hp : p ≠ 0) :
    v₂ (algebraMap Poly K p) = WithTop.some (valPFin w₂ (σ₂ p) (algEquiv_ne_zero σ₂ hp)) :=
  valK_algebraMap w₂ hw₂_inj σ₂ p hp
lemma v₃_algebraMap (p : Poly) (hp : p ≠ 0) :
    v₃ (algebraMap Poly K p) = WithTop.some (valPFin w₁ (σ₃ p) (algEquiv_ne_zero σ₃ hp)) :=
  valK_algebraMap w₁ hw₁_inj σ₃ p hp
lemma v₁_add_eq_left_of_lt {u v : K} (h : v₁ u < v₁ v) : v₁ (u + v) = v₁ u :=
  valK_add_eq_left_of_lt w₁ hw₁_inj σ₁ h
lemma v₂_add_eq_left_of_lt {u v : K} (h : v₂ u < v₂ v) : v₂ (u + v) = v₂ u :=
  valK_add_eq_left_of_lt w₂ hw₂_inj σ₂ h
lemma v₃_add_eq_left_of_lt {u v : K} (h : v₃ u < v₃ v) : v₃ (u + v) = v₃ u :=
  valK_add_eq_left_of_lt w₁ hw₁_inj σ₃ h

noncomputable abbrev V₁ : Subring K := valSubring w₁ hw₁_inj σ₁
noncomputable abbrev V₂ : Subring K := valSubring w₂ hw₂_inj σ₂
noncomputable abbrev V₃ : Subring K := valSubring w₁ hw₁_inj σ₃

/-! ### Section 3: Shared first coordinate of v₁ and v₂ -/

lemma X0_pow_dvd_iff (m : ℕ) (p : Poly) :
    (MvPolynomial.X 0 : Poly) ^ m ∣ p ↔ ∀ d ∈ p.support, m ≤ d 0 := by
  constructor
  · rintro ⟨q, rfl⟩ d hd
    have hne : MvPolynomial.coeff d ((MvPolynomial.X 0 : Poly) ^ m * q) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul'] at hne
    by_contra hlt
    have hnot : ¬ Finsupp.single (0 : Fin 3) m ≤ d := by
      intro hle
      exact hlt (by simpa using hle 0)
    simp [hnot] at hne
  · intro h
    refine ⟨∑ d ∈ p.support, MvPolynomial.monomial (d - Finsupp.single 0 m) (MvPolynomial.coeff d p), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d p)) ?_
    ext i
    change d i = (Finsupp.single (0 : Fin 3) m) i + (d i - (Finsupp.single (0 : Fin 3) m) i)
    by_cases hi : i = 0
    · subst hi
      have hm : m ≤ d 0 := h d hd
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hi]
      omega

lemma valPFin_w₁_fst_eq_w₂_fst (p : Poly) (hp : p ≠ 0) :
    (ofLex (valPFin w₁ p hp)).1 = (ofLex (valPFin w₂ (σ₂ p) (algEquiv_ne_zero σ₂ hp))).1 := by
  have hle1 : ∀ m : ℕ, (m : ℤ) ≤ (ofLex (valPFin w₁ p hp)).1 ↔ (MvPolynomial.X 0 : Poly) ^ m ∣ p := by
    intro m
    rw [X0_pow_dvd_iff]
    constructor
    · intro hm d hd
      have hle := valPFin_le w₁ hp hd
      rw [wFun_w₁_eq, Γ₁_le_iff] at hle
      have h1 : (ofLex (valPFin w₁ p hp)).1 ≤ (d 0 : ℤ) := by
        rcases hle with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      exact Int.ofNat_le.mp (le_trans hm h1)
    · intro hd
      rcases exists_min_monomial w₁ hp with ⟨d, hdm, hwd⟩
      rw [← hwd, wFun_w₁_eq]
      exact Int.ofNat_le.mpr (hd d hdm)
  have hle2 : ∀ m : ℕ, (m : ℤ) ≤ (ofLex (valPFin w₂ (σ₂ p) (algEquiv_ne_zero σ₂ hp))).1 ↔
      (MvPolynomial.X 0 : Poly) ^ m ∣ σ₂ p := by
    intro m
    rw [X0_pow_dvd_iff]
    constructor
    · intro hm d hd
      have hle := valPFin_le w₂ (algEquiv_ne_zero σ₂ hp) hd
      rw [wFun_w₂_eq, Γ₂_le_iff] at hle
      have h1 : (ofLex (valPFin w₂ (σ₂ p) (algEquiv_ne_zero σ₂ hp))).1 ≤ (d 0 : ℤ) := by
        rcases hle with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      exact Int.ofNat_le.mp (le_trans hm h1)
    · intro hd
      rcases exists_min_monomial w₂ (algEquiv_ne_zero σ₂ hp) with ⟨d, hdm, hwd⟩
      rw [← hwd, wFun_w₂_eq]
      exact Int.ofNat_le.mpr (hd d hdm)
  have hdvd : ∀ m : ℕ, (MvPolynomial.X 0 : Poly) ^ m ∣ p ↔ (MvPolynomial.X 0 : Poly) ^ m ∣ σ₂ p := by
    intro m
    have hX : σ₂ ((MvPolynomial.X 0 : Poly) ^ m) = (MvPolynomial.X 0 : Poly) ^ m := by
      rw [map_pow]
      have : σ₂ (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [σ₂]
      rw [this]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨σ₂ q, by rw [map_mul, hX]⟩
    · rintro ⟨q, hq⟩
      refine ⟨σ₂.symm q, ?_⟩
      apply σ₂.injective
      rw [map_mul, hX, AlgEquiv.apply_symm_apply, hq]
  rcases exists_min_monomial w₁ hp with ⟨d₁, _, hwd₁⟩
  rcases exists_min_monomial w₂ (algEquiv_ne_zero σ₂ hp) with ⟨d₂, _, hwd₂⟩
  have hnn1 : 0 ≤ (ofLex (valPFin w₁ p hp)).1 := by rw [← hwd₁, wFun_w₁_eq]; exact Nat.cast_nonneg _
  have hnn2 : 0 ≤ (ofLex (valPFin w₂ (σ₂ p) (algEquiv_ne_zero σ₂ hp))).1 := by
    rw [← hwd₂, wFun_w₂_eq]; exact Nat.cast_nonneg _
  obtain ⟨m₁, hm₁⟩ := Int.eq_ofNat_of_zero_le hnn1
  obtain ⟨m₂, hm₂⟩ := Int.eq_ofNat_of_zero_le hnn2
  rw [hm₁, hm₂]
  congr 1
  apply le_antisymm
  · exact Int.ofNat_le.mp (hm₂ ▸ (hle2 m₁).mpr ((hdvd m₁).mp ((hle1 m₁).mp (le_of_eq hm₁.symm))))
  · exact Int.ofNat_le.mp (hm₁ ▸ (hle1 m₂).mpr ((hdvd m₂).mpr ((hle2 m₂).mp (le_of_eq hm₂.symm))))

lemma v₁_fst_eq_v₂_fst {u : K} {g₁ : Γ₁} {g₂ : Γ₂}
    (h₁ : v₁ u = (g₁ : WithTop Γ₁)) (h₂ : v₂ u = (g₂ : WithTop Γ₂)) :
    (ofLex g₁).1 = (ofLex g₂).1 := by
  induction u using Localization.induction_on with
  | H x =>
    rcases x with ⟨p, q⟩
    have hp : p ≠ 0 := by
      intro hp0
      subst hp0
      rw [Localization.mk_zero, v₁_zero] at h₁
      exact WithTop.top_ne_coe h₁
    have hq : q.1 ≠ 0 := nonZeroDivisors.ne_zero q.2
    have hv1 := valK_mk w₁ hw₁_inj σ₁ p q hp
    have hv2 := valK_mk w₂ hw₂_inj σ₂ p q hp
    have hg1 : g₁ = valPFin w₁ p hp - valPFin w₁ q.1 hq :=
      WithTop.coe_eq_coe.mp (h₁.symm.trans hv1)
    have hg2 : g₂ = valPFin w₂ (σ₂ p) (algEquiv_ne_zero σ₂ hp) -
        valPFin w₂ (σ₂ q.1) (algEquiv_ne_zero σ₂ hq) :=
      WithTop.coe_eq_coe.mp (h₂.symm.trans hv2)
    rw [hg1, hg2]
    change (ofLex (valPFin w₁ p hp)).1 - (ofLex (valPFin w₁ q.1 hq)).1 =
      (ofLex (valPFin w₂ (σ₂ p) (algEquiv_ne_zero σ₂ hp))).1 -
      (ofLex (valPFin w₂ (σ₂ q.1) (algEquiv_ne_zero σ₂ hq))).1
    rw [valPFin_w₁_fst_eq_w₂_fst p hp, valPFin_w₁_fst_eq_w₂_fst q.1 hq]

/-! ### Section 4: Prime ideal classifications of V₁, V₂, V₃ -/

def isPosFstΓ₁ : WithTop Γ₁ → Prop
  | ⊤ => True
  | (g : Γ₁) => 0 < (ofLex g).1

def isPosFstOrSndΓ₁ : WithTop Γ₁ → Prop
  | ⊤ => True
  | (g : Γ₁) => 0 < (ofLex g).1 ∨ ((ofLex g).1 = 0 ∧ 0 < (ofLex (ofLex g).2).1)

def isPosFstΓ₂ : WithTop Γ₂ → Prop
  | ⊤ => True
  | (g : Γ₂) => 0 < (ofLex g).1

lemma isPosFstΓ₁_iff_isPosFstΓ₂ (u : K) : isPosFstΓ₁ (v₁ u) ↔ isPosFstΓ₂ (v₂ u) := by
  by_cases hu : u = 0
  · subst hu
    simp [v₁_zero, v₂_zero, isPosFstΓ₁, isPosFstΓ₂]
  · have h1 : v₁ u ≠ ⊤ := (valK_eq_top_iff w₁ hw₁_inj σ₁ u).not.mpr hu
    have h2 : v₂ u ≠ ⊤ := (valK_eq_top_iff w₂ hw₂_inj σ₂ u).not.mpr hu
    rcases WithTop.ne_top_iff_exists.mp h1 with ⟨g₁, hg₁⟩
    rcases WithTop.ne_top_iff_exists.mp h2 with ⟨g₂, hg₂⟩
    rw [← hg₁, ← hg₂]
    simp only [isPosFstΓ₁, isPosFstΓ₂]
    rw [v₁_fst_eq_v₂_fst hg₁.symm hg₂.symm]

lemma isPosFstΓ₁_mono {x y : Γ₁} (hx : isPosFstΓ₁ x) (hle : x ≤ y) : isPosFstΓ₁ y := by
  rw [Γ₁_le_iff] at hle
  change 0 < (ofLex x).1 at hx
  change 0 < (ofLex y).1
  rcases hle with h | ⟨h, _⟩ <;> omega

lemma isPosFstOrSndΓ₁_mono {x y : Γ₁} (hx : isPosFstOrSndΓ₁ x) (hle : x ≤ y) :
    isPosFstOrSndΓ₁ y := by
  rw [Γ₁_le_iff] at hle
  change 0 < (ofLex x).1 ∨ ((ofLex x).1 = 0 ∧ 0 < (ofLex (ofLex x).2).1) at hx
  change 0 < (ofLex y).1 ∨ ((ofLex y).1 = 0 ∧ 0 < (ofLex (ofLex y).2).1)
  rcases hx with hx1 | ⟨hx1, hx2⟩
  · rcases hle with h | ⟨h, _⟩ <;> left <;> omega
  · rcases hle with h | ⟨h, h2⟩
    · left; omega
    · right; refine ⟨by omega, ?_⟩
      rcases h2 with h2lt | ⟨h2eq, _⟩ <;> omega

lemma isPosFstΓ₂_mono {x y : Γ₂} (hx : isPosFstΓ₂ x) (hle : x ≤ y) : isPosFstΓ₂ y := by
  rw [Γ₂_le_iff] at hle
  change 0 < (ofLex x).1 at hx
  change 0 < (ofLex y).1
  rcases hle with h | ⟨h, _⟩ <;> omega

section Lex3Primes

variable (σ : Poly ≃ₐ[ℚ] Poly)

noncomputable def lex3P1 : Ideal (valSubring w₁ hw₁_inj σ) where
  carrier := {u | isPosFstΓ₁ (valK w₁ hw₁_inj σ u.1)}
  add_mem' {u v} hu hv := by
    change isPosFstΓ₁ (valK w₁ hw₁_inj σ u.1) at hu
    change isPosFstΓ₁ (valK w₁ hw₁_inj σ v.1) at hv
    change isPosFstΓ₁ (valK w₁ hw₁_inj σ (u.1 + v.1))
    have hadd := valK_add w₁ hw₁_inj σ u.1 v.1
    cases h : valK w₁ hw₁_inj σ (u.1 + v.1) with
    | top => trivial
    | coe g =>
      rw [h] at hadd
      cases hu' : valK w₁ hw₁_inj σ u.1 with
      | top =>
        rw [hu', min_eq_right le_top] at hadd
        cases hv' : valK w₁ hw₁_inj σ v.1 with
        | top => rw [hv'] at hadd; exact absurd hadd (not_le_of_gt (WithTop.coe_lt_top g))
        | coe gv => rw [hv'] at hadd hv; exact isPosFstΓ₁_mono hv (WithTop.coe_le_coe.mp hadd)
      | coe gu =>
        cases hv' : valK w₁ hw₁_inj σ v.1 with
        | top =>
          rw [hu', hv', min_eq_left le_top] at hadd
          rw [hu'] at hu
          exact isPosFstΓ₁_mono hu (WithTop.coe_le_coe.mp hadd)
        | coe gv =>
          rw [hu', hv', ← WithTop.coe_min] at hadd
          rw [hu'] at hu; rw [hv'] at hv
          rcases min_cases gu gv with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq] at hadd; exact isPosFstΓ₁_mono hu (WithTop.coe_le_coe.mp hadd)
          · rw [heq] at hadd; exact isPosFstΓ₁_mono hv (WithTop.coe_le_coe.mp hadd)
  zero_mem' := by
    change isPosFstΓ₁ (valK w₁ hw₁_inj σ 0)
    rw [valK_zero]
    trivial
  smul_mem' r {u} hu := by
    change isPosFstΓ₁ (valK w₁ hw₁_inj σ u.1) at hu
    change isPosFstΓ₁ (valK w₁ hw₁_inj σ (r.1 * u.1))
    rw [valK_mul]
    cases hu' : valK w₁ hw₁_inj σ u.1 with
    | top => simp [isPosFstΓ₁]
    | coe gu =>
      rw [hu'] at hu
      cases hr' : valK w₁ hw₁_inj σ r.1 with
      | top => simp [isPosFstΓ₁]
      | coe gr =>
        have hr0 : (0 : Γ₁) ≤ gr := WithTop.coe_le_coe.mp (by rw [← hr']; exact r.2)
        rw [Γ₁_nonneg_iff] at hr0
        have hr1 : 0 ≤ (ofLex gr).1 := by rcases hr0 with h | ⟨h, _⟩ <;> omega
        rw [← WithTop.coe_add]
        change 0 < (ofLex gr).1 + (ofLex gu).1
        change 0 < (ofLex gu).1 at hu
        omega

noncomputable def lex3P2 : Ideal (valSubring w₁ hw₁_inj σ) where
  carrier := {u | isPosFstOrSndΓ₁ (valK w₁ hw₁_inj σ u.1)}
  add_mem' {u v} hu hv := by
    change isPosFstOrSndΓ₁ (valK w₁ hw₁_inj σ u.1) at hu
    change isPosFstOrSndΓ₁ (valK w₁ hw₁_inj σ v.1) at hv
    change isPosFstOrSndΓ₁ (valK w₁ hw₁_inj σ (u.1 + v.1))
    have hadd := valK_add w₁ hw₁_inj σ u.1 v.1
    cases h : valK w₁ hw₁_inj σ (u.1 + v.1) with
    | top => trivial
    | coe g =>
      rw [h] at hadd
      cases hu' : valK w₁ hw₁_inj σ u.1 with
      | top =>
        rw [hu', min_eq_right le_top] at hadd
        cases hv' : valK w₁ hw₁_inj σ v.1 with
        | top => rw [hv'] at hadd; exact absurd hadd (not_le_of_gt (WithTop.coe_lt_top g))
        | coe gv => rw [hv'] at hadd hv; exact isPosFstOrSndΓ₁_mono hv (WithTop.coe_le_coe.mp hadd)
      | coe gu =>
        cases hv' : valK w₁ hw₁_inj σ v.1 with
        | top =>
          rw [hu', hv', min_eq_left le_top] at hadd
          rw [hu'] at hu
          exact isPosFstOrSndΓ₁_mono hu (WithTop.coe_le_coe.mp hadd)
        | coe gv =>
          rw [hu', hv', ← WithTop.coe_min] at hadd
          rw [hu'] at hu; rw [hv'] at hv
          rcases min_cases gu gv with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq] at hadd; exact isPosFstOrSndΓ₁_mono hu (WithTop.coe_le_coe.mp hadd)
          · rw [heq] at hadd; exact isPosFstOrSndΓ₁_mono hv (WithTop.coe_le_coe.mp hadd)
  zero_mem' := by
    change isPosFstOrSndΓ₁ (valK w₁ hw₁_inj σ 0)
    rw [valK_zero]
    trivial
  smul_mem' r {u} hu := by
    change isPosFstOrSndΓ₁ (valK w₁ hw₁_inj σ u.1) at hu
    change isPosFstOrSndΓ₁ (valK w₁ hw₁_inj σ (r.1 * u.1))
    rw [valK_mul]
    cases hu' : valK w₁ hw₁_inj σ u.1 with
    | top => simp [isPosFstOrSndΓ₁]
    | coe gu =>
      rw [hu'] at hu
      cases hr' : valK w₁ hw₁_inj σ r.1 with
      | top => simp [isPosFstOrSndΓ₁]
      | coe gr =>
        have hr0 : (0 : Γ₁) ≤ gr := WithTop.coe_le_coe.mp (by rw [← hr']; exact r.2)
        rw [Γ₁_nonneg_iff] at hr0
        rw [← WithTop.coe_add]
        change 0 < (ofLex gr).1 + (ofLex gu).1 ∨
          ((ofLex gr).1 + (ofLex gu).1 = 0 ∧
            0 < (ofLex (ofLex gr).2).1 + (ofLex (ofLex gu).2).1)
        change 0 < (ofLex gu).1 ∨ ((ofLex gu).1 = 0 ∧ 0 < (ofLex (ofLex gu).2).1) at hu
        rcases hr0 with hr1 | ⟨hr1, hr2⟩
        · rcases hu with hu1 | ⟨hu1, _⟩ <;> left <;> omega
        · rcases hu with hu1 | ⟨hu1, hu2⟩
          · left; omega
          · rcases hr2 with hr2lt | ⟨hr2eq, _⟩ <;> right <;> exact ⟨by omega, by omega⟩

noncomputable def lex3M : Ideal (valSubring w₁ hw₁_inj σ) where
  carrier := {u | 0 < valK w₁ hw₁_inj σ u.1}
  add_mem' {u v} hu hv := lt_of_lt_of_le (lt_min hu hv) (valK_add w₁ hw₁_inj σ u.1 v.1)
  zero_mem' := by
    change 0 < valK w₁ hw₁_inj σ 0
    rw [valK_zero]
    exact WithTop.coe_lt_top 0
  smul_mem' r {u} hu := by
    change 0 < valK w₁ hw₁_inj σ u.1 at hu
    change 0 < valK w₁ hw₁_inj σ (r.1 * u.1)
    rw [valK_mul]
    cases hu' : valK w₁ hw₁_inj σ u.1 with
    | top => simp
    | coe gu =>
      cases hr' : valK w₁ hw₁_inj σ r.1 with
      | top => simp
      | coe gr =>
        rw [hu'] at hu
        have hr0 : (0 : Γ₁) ≤ gr := WithTop.coe_le_coe.mp (by rw [← hr']; exact r.2)
        have hu0 : (0 : Γ₁) < gu := WithTop.coe_lt_coe.mp hu
        rw [← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (add_pos_of_nonneg_of_pos hr0 hu0)

lemma lex3_prime_cases (P : Ideal (valSubring w₁ hw₁_inj σ)) (hP : P.IsPrime) :
    P = ⊥ ∨ P = lex3P1 σ ∨ P = lex3P2 σ ∨ P = lex3M σ := by
  have hleM : P ≤ lex3M σ := by
    intro u hu
    change 0 < valK w₁ hw₁_inj σ u.1
    have hu_nn : 0 ≤ valK w₁ hw₁_inj σ u.1 := u.2
    rcases eq_or_lt_of_le hu_nn with h0 | hpos
    · exfalso
      have hinv : 0 ≤ valK w₁ hw₁_inj σ u.1⁻¹ := valK_inv_nonneg_of_nonpos w₁ hw₁_inj σ h0.symm.le
      have hu0 : u.1 ≠ 0 := by
        intro h
        rw [h, valK_zero] at h0
        exact WithTop.coe_ne_top h0
      have h1 : (⟨u.1⁻¹, hinv⟩ : valSubring w₁ hw₁_inj σ) * u = 1 :=
        Subtype.ext (inv_mul_cancel₀ hu0)
      have h1P : (1 : valSubring w₁ hw₁_inj σ) ∈ P := h1 ▸ P.mul_mem_left _ hu
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
    · exact hpos
  by_cases hbot : P = ⊥
  · exact Or.inl hbot
  by_cases hM : ∃ u ∈ P, ∃ g : Γ₁, valK w₁ hw₁_inj σ u.1 = (g : WithTop Γ₁) ∧
      (ofLex g).1 = 0 ∧ (ofLex (ofLex g).2).1 = 0 ∧ 0 < (ofLex (ofLex g).2).2
  · right; right; right
    apply le_antisymm hleM
    intro w hw
    rcases hM with ⟨u, huP, g, hgu, hg1, hg2, hg3⟩
    by_cases hw0 : w.1 = 0
    · rw [show w = 0 from Subtype.ext hw0]; exact P.zero_mem
    · have hne : valK w₁ hw₁_inj σ w.1 ≠ ⊤ := (valK_eq_top_iff w₁ hw₁_inj σ w.1).not.mpr hw0
      rcases WithTop.ne_top_iff_exists.mp hne with ⟨gw, hgw⟩
      have hgwpos : (0 : Γ₁) < gw := WithTop.coe_lt_coe.mp (by rw [hgw]; exact hw)
      rw [Γ₁_pos_iff] at hgwpos
      let n : ℕ := (ofLex (ofLex g).2).2.toNat + 1
      have hle : valK w₁ hw₁_inj σ u.1 ≤ valK w₁ hw₁_inj σ (w ^ n).1 := by
        rw [hgu, Subring.coe_pow, valK_pow, ← hgw, ← WithTop.coe_nsmul, WithTop.coe_le_coe]
        rw [Γ₁_le_iff]
        change (ofLex g).1 < (n : ℤ) * (ofLex gw).1 ∨
          ((ofLex g).1 = (n : ℤ) * (ofLex gw).1 ∧
            ((ofLex (ofLex g).2).1 < (n : ℤ) * (ofLex (ofLex gw).2).1 ∨
              ((ofLex (ofLex g).2).1 = (n : ℤ) * (ofLex (ofLex gw).2).1 ∧
                (ofLex (ofLex g).2).2 ≤ (n : ℤ) * (ofLex (ofLex gw).2).2)))
        have hn : (ofLex (ofLex g).2).2 < (n : ℤ) := by simp only [n]; omega
        rcases hgwpos with hw1 | ⟨hw1, hw23⟩
        · left; rw [hg1]; nlinarith
        · right; refine ⟨by rw [hg1, hw1]; ring, ?_⟩
          rcases hw23 with hw2 | ⟨hw2, hw3⟩
          · left; rw [hg2]; nlinarith
          · right; refine ⟨by rw [hg2, hw2]; ring, ?_⟩
            nlinarith
      exact hP.mem_of_pow_mem n (valSubring_mem_of_le w₁ hw₁_inj σ huP hle)
  · have hle2 : P ≤ lex3P2 σ := by
      intro u hu
      change isPosFstOrSndΓ₁ (valK w₁ hw₁_inj σ u.1)
      cases h : valK w₁ hw₁_inj σ u.1 with
      | top => trivial
      | coe g =>
        have hpos : (0 : Γ₁) < g := WithTop.coe_lt_coe.mp (by rw [← h]; exact hleM hu)
        rw [Γ₁_pos_iff] at hpos
        rcases hpos with h1 | ⟨h1, h23⟩
        · exact Or.inl h1
        · rcases h23 with h2 | ⟨h2, h3⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact absurd ⟨u, hu, g, h, h1, h2, h3⟩ hM
    by_cases hP2 : ∃ u ∈ P, ∃ g : Γ₁, valK w₁ hw₁_inj σ u.1 = (g : WithTop Γ₁) ∧
        (ofLex g).1 = 0 ∧ 0 < (ofLex (ofLex g).2).1
    · right; right; left
      apply le_antisymm hle2
      intro w hw
      rcases hP2 with ⟨u, huP, g, hgu, hg1, hg2⟩
      by_cases hw0 : w.1 = 0
      · rw [show w = 0 from Subtype.ext hw0]; exact P.zero_mem
      · have hne : valK w₁ hw₁_inj σ w.1 ≠ ⊤ := (valK_eq_top_iff w₁ hw₁_inj σ w.1).not.mpr hw0
        rcases WithTop.ne_top_iff_exists.mp hne with ⟨gw, hgw⟩
        change isPosFstOrSndΓ₁ (valK w₁ hw₁_inj σ w.1) at hw
        rw [← hgw] at hw
        let n : ℕ := (ofLex (ofLex g).2).1.toNat + 1
        have hle : valK w₁ hw₁_inj σ u.1 ≤ valK w₁ hw₁_inj σ (w ^ n).1 := by
          rw [hgu, Subring.coe_pow, valK_pow, ← hgw, ← WithTop.coe_nsmul, WithTop.coe_le_coe]
          rw [Γ₁_le_iff]
          change (ofLex g).1 < (n : ℤ) * (ofLex gw).1 ∨
            ((ofLex g).1 = (n : ℤ) * (ofLex gw).1 ∧
              ((ofLex (ofLex g).2).1 < (n : ℤ) * (ofLex (ofLex gw).2).1 ∨
                ((ofLex (ofLex g).2).1 = (n : ℤ) * (ofLex (ofLex gw).2).1 ∧
                  (ofLex (ofLex g).2).2 ≤ (n : ℤ) * (ofLex (ofLex gw).2).2)))
          have hn : (ofLex (ofLex g).2).1 < (n : ℤ) := by simp only [n]; omega
          rcases hw with hw1 | ⟨hw1, hw2⟩
          · left; rw [hg1]; nlinarith
          · right; refine ⟨by rw [hg1, hw1]; ring, Or.inl (by nlinarith)⟩
        exact hP.mem_of_pow_mem n (valSubring_mem_of_le w₁ hw₁_inj σ huP hle)
    · right; left
      have hle1 : P ≤ lex3P1 σ := by
        intro u hu
        change isPosFstΓ₁ (valK w₁ hw₁_inj σ u.1)
        cases h : valK w₁ hw₁_inj σ u.1 with
        | top => trivial
        | coe g =>
          have h2 := hle2 hu
          change isPosFstOrSndΓ₁ (valK w₁ hw₁_inj σ u.1) at h2
          rw [h] at h2
          rcases h2 with h1 | ⟨hg1, hg2⟩
          · exact h1
          · exact absurd ⟨u, hu, g, h, hg1, hg2⟩ hP2
      apply le_antisymm hle1
      intro w hw
      have hex : ∃ u ∈ P, u ≠ 0 := by
        by_contra h
        push Not at h
        apply hbot
        ext u
        simp only [Ideal.mem_bot]
        exact ⟨h u, fun h0 => h0 ▸ P.zero_mem⟩
      rcases hex with ⟨u, huP, hu0⟩
      have hu0' : u.1 ≠ 0 := fun h => hu0 (Subtype.ext h)
      have hneu : valK w₁ hw₁_inj σ u.1 ≠ ⊤ := (valK_eq_top_iff w₁ hw₁_inj σ u.1).not.mpr hu0'
      rcases WithTop.ne_top_iff_exists.mp hneu with ⟨gu, hgu⟩
      have hgu1 : 0 < (ofLex gu).1 := by
        have h1 := hle1 huP
        change isPosFstΓ₁ (valK w₁ hw₁_inj σ u.1) at h1
        rw [← hgu] at h1
        exact h1
      by_cases hw0 : w.1 = 0
      · rw [show w = 0 from Subtype.ext hw0]; exact P.zero_mem
      · have hnew : valK w₁ hw₁_inj σ w.1 ≠ ⊤ := (valK_eq_top_iff w₁ hw₁_inj σ w.1).not.mpr hw0
        rcases WithTop.ne_top_iff_exists.mp hnew with ⟨gw, hgw⟩
        have hgw1 : 0 < (ofLex gw).1 := by
          change isPosFstΓ₁ (valK w₁ hw₁_inj σ w.1) at hw
          rw [← hgw] at hw
          exact hw
        let n : ℕ := (ofLex gu).1.toNat + 1
        have hle : valK w₁ hw₁_inj σ u.1 ≤ valK w₁ hw₁_inj σ (w ^ n).1 := by
          rw [← hgu, Subring.coe_pow, valK_pow, ← hgw, ← WithTop.coe_nsmul, WithTop.coe_le_coe]
          rw [Γ₁_le_iff]
          left
          change (ofLex gu).1 < (n : ℤ) * (ofLex gw).1
          have hn : (ofLex gu).1 < (n : ℤ) := by simp only [n]; omega
          nlinarith
        exact hP.mem_of_pow_mem n (valSubring_mem_of_le w₁ hw₁_inj σ huP hle)

end Lex3Primes

/-! Primes of V₂ (value group ℤ ×ₗ ℝ) -/

noncomputable def V₂P1 : Ideal V₂ where
  carrier := {u | isPosFstΓ₂ (v₂ u.1)}
  add_mem' {u v} hu hv := by
    change isPosFstΓ₂ (v₂ u.1) at hu
    change isPosFstΓ₂ (v₂ v.1) at hv
    change isPosFstΓ₂ (v₂ (u.1 + v.1))
    have hadd : min (v₂ u.1) (v₂ v.1) ≤ v₂ (u.1 + v.1) := valK_add w₂ hw₂_inj σ₂ u.1 v.1
    cases h : v₂ (u.1 + v.1) with
    | top => trivial
    | coe g =>
      rw [h] at hadd
      cases hu' : v₂ u.1 with
      | top =>
        rw [hu', min_eq_right le_top] at hadd
        cases hv' : v₂ v.1 with
        | top => rw [hv'] at hadd; exact absurd hadd (not_le_of_gt (WithTop.coe_lt_top g))
        | coe gv => rw [hv'] at hadd hv; exact isPosFstΓ₂_mono hv (WithTop.coe_le_coe.mp hadd)
      | coe gu =>
        cases hv' : v₂ v.1 with
        | top =>
          rw [hu', hv', min_eq_left le_top] at hadd
          rw [hu'] at hu
          exact isPosFstΓ₂_mono hu (WithTop.coe_le_coe.mp hadd)
        | coe gv =>
          rw [hu', hv', ← WithTop.coe_min] at hadd
          rw [hu'] at hu; rw [hv'] at hv
          rcases min_cases gu gv with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq] at hadd; exact isPosFstΓ₂_mono hu (WithTop.coe_le_coe.mp hadd)
          · rw [heq] at hadd; exact isPosFstΓ₂_mono hv (WithTop.coe_le_coe.mp hadd)
  zero_mem' := by
    change isPosFstΓ₂ (v₂ 0)
    rw [v₂_zero]
    trivial
  smul_mem' r {u} hu := by
    change isPosFstΓ₂ (v₂ u.1) at hu
    change isPosFstΓ₂ (v₂ (r.1 * u.1))
    rw [v₂_mul]
    cases hu' : v₂ u.1 with
    | top => simp [isPosFstΓ₂]
    | coe gu =>
      rw [hu'] at hu
      cases hr' : v₂ r.1 with
      | top => simp [isPosFstΓ₂]
      | coe gr =>
        have hr0 : (0 : Γ₂) ≤ gr := WithTop.coe_le_coe.mp (by rw [← hr']; exact r.2)
        rw [Γ₂_nonneg_iff] at hr0
        have hr1 : 0 ≤ (ofLex gr).1 := by rcases hr0 with h | ⟨h, _⟩ <;> omega
        rw [← WithTop.coe_add]
        change 0 < (ofLex gr).1 + (ofLex gu).1
        change 0 < (ofLex gu).1 at hu
        omega

noncomputable def V₂M : Ideal V₂ where
  carrier := {u | 0 < v₂ u.1}
  add_mem' {u v} hu hv := lt_of_lt_of_le (lt_min hu hv) (valK_add w₂ hw₂_inj σ₂ u.1 v.1)
  zero_mem' := by
    change 0 < v₂ 0
    rw [v₂_zero]
    exact WithTop.coe_lt_top 0
  smul_mem' r {u} hu := by
    change 0 < v₂ u.1 at hu
    change 0 < v₂ (r.1 * u.1)
    rw [v₂_mul]
    cases hu' : v₂ u.1 with
    | top => simp
    | coe gu =>
      cases hr' : v₂ r.1 with
      | top => simp
      | coe gr =>
        rw [hu'] at hu
        have hr0 : (0 : Γ₂) ≤ gr := WithTop.coe_le_coe.mp (by rw [← hr']; exact r.2)
        have hu0 : (0 : Γ₂) < gu := WithTop.coe_lt_coe.mp hu
        rw [← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (add_pos_of_nonneg_of_pos hr0 hu0)

lemma V₂_prime_cases (P : Ideal V₂) (hP : P.IsPrime) :
    P = ⊥ ∨ P = V₂P1 ∨ P = V₂M := by
  have hleM : P ≤ V₂M := by
    intro u hu
    change 0 < v₂ u.1
    have hu_nn : 0 ≤ v₂ u.1 := u.2
    rcases eq_or_lt_of_le hu_nn with h0 | hpos
    · exfalso
      have hinv : 0 ≤ v₂ u.1⁻¹ := valK_inv_nonneg_of_nonpos w₂ hw₂_inj σ₂ h0.symm.le
      have hu0 : u.1 ≠ 0 := by
        intro h
        rw [h, v₂_zero] at h0
        exact WithTop.coe_ne_top h0
      have h1 : (⟨u.1⁻¹, hinv⟩ : V₂) * u = 1 := Subtype.ext (inv_mul_cancel₀ hu0)
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P (h1 ▸ P.mul_mem_left _ hu) isUnit_one)
    · exact hpos
  by_cases hbot : P = ⊥
  · exact Or.inl hbot
  by_cases hM : ∃ u ∈ P, ∃ g : Γ₂, v₂ u.1 = (g : WithTop Γ₂) ∧ (ofLex g).1 = 0 ∧ 0 < (ofLex g).2
  · right; right
    apply le_antisymm hleM
    intro w hw
    rcases hM with ⟨u, huP, g, hgu, hg1, hg2⟩
    by_cases hw0 : w.1 = 0
    · rw [show w = 0 from Subtype.ext hw0]; exact P.zero_mem
    · have hne : v₂ w.1 ≠ ⊤ := (valK_eq_top_iff w₂ hw₂_inj σ₂ w.1).not.mpr hw0
      rcases WithTop.ne_top_iff_exists.mp hne with ⟨gw, hgw⟩
      have hgwpos : (0 : Γ₂) < gw := WithTop.coe_lt_coe.mp (by rw [hgw]; exact hw)
      rw [Γ₂_pos_iff] at hgwpos
      rcases hgwpos with hw1 | ⟨hw1, hw2⟩
      · have hle : v₂ u.1 ≤ v₂ w.1 := by
          rw [hgu, ← hgw, WithTop.coe_le_coe, Γ₂_le_iff]
          left; rw [hg1]; exact hw1
        exact valSubring_mem_of_le w₂ hw₂_inj σ₂ huP hle
      · obtain ⟨n, hn⟩ := exists_nat_gt ((ofLex g).2 / (ofLex gw).2)
        have hlt2 : (ofLex g).2 < (n : ℝ) * (ofLex gw).2 := by
          have := (div_lt_iff₀ hw2).mp hn
          linarith
        have hle : v₂ u.1 ≤ v₂ (w ^ n).1 := by
          rw [hgu, Subring.coe_pow, v₂_pow, ← hgw, ← WithTop.coe_nsmul, WithTop.coe_le_coe, Γ₂_le_iff]
          right
          have h1eq : (ofLex (n • gw)).1 = (n : ℤ) * (ofLex gw).1 := by simp [nsmul_eq_mul]
          have h2eq : (ofLex (n • gw)).2 = (n : ℝ) * (ofLex gw).2 := by simp [nsmul_eq_mul]
          rw [h1eq, h2eq]
          exact ⟨by rw [hg1, hw1]; ring, le_of_lt hlt2⟩
        exact hP.mem_of_pow_mem n (valSubring_mem_of_le w₂ hw₂_inj σ₂ huP hle)
  · right; left
    have hle1 : P ≤ V₂P1 := by
      intro u hu
      change isPosFstΓ₂ (v₂ u.1)
      cases h : v₂ u.1 with
      | top => trivial
      | coe g =>
        have hpos : (0 : Γ₂) < g := WithTop.coe_lt_coe.mp (by rw [← h]; exact hleM hu)
        rw [Γ₂_pos_iff] at hpos
        rcases hpos with h1 | ⟨h1, h2⟩
        · exact h1
        · exact absurd ⟨u, hu, g, h, h1, h2⟩ hM
    apply le_antisymm hle1
    intro w hw
    have hex : ∃ u ∈ P, u ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext u
      simp only [Ideal.mem_bot]
      exact ⟨h u, fun h0 => h0 ▸ P.zero_mem⟩
    rcases hex with ⟨u, huP, hu0⟩
    have hu0' : u.1 ≠ 0 := fun h => hu0 (Subtype.ext h)
    have hneu : v₂ u.1 ≠ ⊤ := (valK_eq_top_iff w₂ hw₂_inj σ₂ u.1).not.mpr hu0'
    rcases WithTop.ne_top_iff_exists.mp hneu with ⟨gu, hgu⟩
    have hgu1 : 0 < (ofLex gu).1 := by
      have h1 := hle1 huP
      change isPosFstΓ₂ (v₂ u.1) at h1
      rw [← hgu] at h1
      exact h1
    by_cases hw0 : w.1 = 0
    · rw [show w = 0 from Subtype.ext hw0]; exact P.zero_mem
    · have hnew : v₂ w.1 ≠ ⊤ := (valK_eq_top_iff w₂ hw₂_inj σ₂ w.1).not.mpr hw0
      rcases WithTop.ne_top_iff_exists.mp hnew with ⟨gw, hgw⟩
      have hgw1 : 0 < (ofLex gw).1 := by
        change isPosFstΓ₂ (v₂ w.1) at hw
        rw [← hgw] at hw
        exact hw
      let n : ℕ := (ofLex gu).1.toNat + 1
      have hle : v₂ u.1 ≤ v₂ (w ^ n).1 := by
        rw [← hgu, Subring.coe_pow, v₂_pow, ← hgw, ← WithTop.coe_nsmul, WithTop.coe_le_coe, Γ₂_le_iff]
        left
        change (ofLex gu).1 < (n : ℤ) * (ofLex gw).1
        have hn : (ofLex gu).1 < (n : ℤ) := by simp only [n]; omega
        nlinarith
      exact hP.mem_of_pow_mem n (valSubring_mem_of_le w₂ hw₂_inj σ₂ huP hle)

/-! ### Section 5: The intersection ring D = V₁ ∩ V₂ ∩ V₃ and its 8 primes -/

noncomputable def D : Subring K := (V₁ ⊓ V₂) ⊓ V₃

lemma mem_D_iff (u : K) : u ∈ D ↔ 0 ≤ v₁ u ∧ 0 ≤ v₂ u ∧ 0 ≤ v₃ u := by
  simp only [D, Subring.mem_inf, and_assoc]
  rfl

noncomputable def DtoV₁ : D →+* V₁ := Subring.inclusion (fun _ h => h.1.1)
noncomputable def DtoV₂ : D →+* V₂ := Subring.inclusion (fun _ h => h.1.2)
noncomputable def DtoV₃ : D →+* V₃ := Subring.inclusion (fun _ h => h.2)

noncomputable def A_D : Ideal D := (lex3P1 σ₁).comap DtoV₁
noncomputable def A'_D : Ideal D := (lex3P2 σ₁).comap DtoV₁
noncomputable def n₁ : Ideal D := (lex3M σ₁).comap DtoV₁
noncomputable def n₂ : Ideal D := V₂M.comap DtoV₂
noncomputable def B₁_D : Ideal D := (lex3P1 σ₃).comap DtoV₃
noncomputable def B₂_D : Ideal D := (lex3P2 σ₃).comap DtoV₃
noncomputable def n₃ : Ideal D := (lex3M σ₃).comap DtoV₃

lemma A_D_eq_V₂P1 : A_D = V₂P1.comap DtoV₂ := by
  ext d
  exact isPosFstΓ₁_iff_isPosFstΓ₂ d.1

lemma n₁_isPrime : n₁.IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : D) ∈ n₁ := h ▸ trivial
    change 0 < v₁ 1 at h1
    rw [v₁_one] at h1
    exact lt_irrefl _ h1
  · intro a b hab
    change 0 < v₁ (a.1 * b.1) at hab
    rw [v₁_mul] at hab
    have ha_nn : 0 ≤ v₁ a.1 := a.2.1.1
    rcases eq_or_lt_of_le ha_nn with ha0 | hapos
    · right
      change 0 < v₁ b.1
      rw [← ha0, zero_add] at hab
      exact hab
    · exact Or.inl hapos

lemma n₂_isPrime : n₂.IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : D) ∈ n₂ := h ▸ trivial
    change 0 < v₂ 1 at h1
    rw [v₂_one] at h1
    exact lt_irrefl _ h1
  · intro a b hab
    change 0 < v₂ (a.1 * b.1) at hab
    rw [v₂_mul] at hab
    have ha_nn : 0 ≤ v₂ a.1 := a.2.1.2
    rcases eq_or_lt_of_le ha_nn with ha0 | hapos
    · right
      change 0 < v₂ b.1
      rw [← ha0, zero_add] at hab
      exact hab
    · exact Or.inl hapos

lemma n₃_isPrime : n₃.IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : D) ∈ n₃ := h ▸ trivial
    change 0 < v₃ 1 at h1
    rw [v₃_one] at h1
    exact lt_irrefl _ h1
  · intro a b hab
    change 0 < v₃ (a.1 * b.1) at hab
    rw [v₃_mul] at hab
    have ha_nn : 0 ≤ v₃ a.1 := a.2.2
    rcases eq_or_lt_of_le ha_nn with ha0 | hapos
    · right
      change 0 < v₃ b.1
      rw [← ha0, zero_add] at hab
      exact hab
    · exact Or.inl hapos

lemma D_prime_le_n (P : Ideal D) (hP : P.IsPrime) :
    P ≤ n₁ ∨ P ≤ n₂ ∨ P ≤ n₃ := by
  have hsub : (P : Set D) ⊆ (n₁ : Set D) ∪ (n₂ : Set D) ∪ (n₃ : Set D) := by
    intro d hd
    by_contra hnot
    simp only [Set.mem_union, SetLike.mem_coe, not_or] at hnot
    rcases hnot with ⟨⟨h1, h2⟩, h3⟩
    have hv1 : v₁ d.1 = 0 := le_antisymm (not_lt.mp h1) d.2.1.1
    have hv2 : v₂ d.1 = 0 := le_antisymm (not_lt.mp h2) d.2.1.2
    have hv3 : v₃ d.1 = 0 := le_antisymm (not_lt.mp h3) d.2.2
    have hd0 : d.1 ≠ 0 := by
      intro h0
      rw [h0, v₁_zero] at hv1
      exact WithTop.top_ne_coe hv1
    have hinv : d.1⁻¹ ∈ D := by
      rw [mem_D_iff]
      exact ⟨valK_inv_nonneg_of_nonpos w₁ hw₁_inj σ₁ hv1.le,
        valK_inv_nonneg_of_nonpos w₂ hw₂_inj σ₂ hv2.le,
        valK_inv_nonneg_of_nonpos w₁ hw₁_inj σ₃ hv3.le⟩
    have h1P : (1 : D) ∈ P := by
      have : (⟨d.1⁻¹, hinv⟩ : D) * d = 1 := Subtype.ext (inv_mul_cancel₀ hd0)
      exact this ▸ P.mul_mem_left _ hd
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
  have hpa := (Ideal.subset_union_prime (s := ({1, 2, 3} : Finset ℕ))
    (f := fun i => if i = 1 then n₁ else if i = 2 then n₂ else n₃)
    (a := 1) (b := 2) (I := P)
    (by
      intro i hi _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact n₁_isPrime
      · exact n₂_isPrime
      · exact n₃_isPrime)).mp
    (by
      intro d hd
      have hmem := hsub hd
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      rcases hmem with (h1 | h2) | h3
      · exact ⟨1, Or.inl rfl, by simpa using h1⟩
      · exact ⟨2, Or.inr (Or.inl rfl), by simpa using h2⟩
      · exact ⟨3, Or.inr (Or.inr rfl), by simpa using h3⟩)
  rcases hpa with ⟨i, hi, hle⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact Or.inl (by simpa using hle)
  · exact Or.inr (Or.inl (by simpa using hle))
  · exact Or.inr (Or.inr (by simpa using hle))

/-! Universal 4-element pigeonhole trick for D_{n_i} = V_i -/

lemma rat_shift_bad_uniq {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly)
    (u : K) (c₁ c₂ : ℚ)
    (h1 : 0 < valK w hw σ ((c₁ : K) + u)) (h2 : 0 < valK w hw σ ((c₂ : K) + u)) : c₁ = c₂ := by
  by_contra hne
  have hdiff : ((c₁ - c₂ : ℚ) : K) = ((c₁ : K) + u) + -((c₂ : K) + u) := by
    push_cast; ring
  have h0 : valK w hw σ ((c₁ - c₂ : ℚ) : K) = 0 := valK_rat w hw σ (sub_ne_zero.mpr hne)
  have hpos : 0 < valK w hw σ ((c₁ - c₂ : ℚ) : K) := by
    rw [hdiff]
    have h2' : 0 < valK w hw σ (-((c₂ : K) + u)) := by rwa [valK_neg]
    exact lt_of_lt_of_le (lt_min h1 h2') (valK_add w hw σ _ _)
  rw [h0] at hpos
  exact lt_irrefl _ hpos

lemma rat_shift_eq_zero {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly)
    (u : K) (c : ℚ) (hc : c ≠ 0) (hu : 0 ≤ valK w hw σ u)
    (hnot : ¬ (0 < valK w hw σ ((c : K) + u))) :
    valK w hw σ ((c : K) + u) = 0 := by
  apply le_antisymm (not_lt.mp hnot)
  have hc0 : valK w hw σ (c : K) = 0 := valK_rat w hw σ hc
  exact le_trans (le_min hc0.ge hu) (valK_add w hw σ _ _)

lemma exists_rat_shift_good (u : K) :
    ∃ c : ℚ, c ≠ 0 ∧
      (0 ≤ v₁ u → v₁ ((c : K) + u) = 0) ∧
      (0 ≤ v₂ u → v₂ ((c : K) + u) = 0) ∧
      (0 ≤ v₃ u → v₃ ((c : K) + u) = 0) := by
  have pick : ∃ c ∈ ({(1 : ℚ), 2, 3, 4} : Finset ℚ),
      ¬ (0 < v₁ ((c : K) + u)) ∧ ¬ (0 < v₂ ((c : K) + u)) ∧ ¬ (0 < v₃ ((c : K) + u)) := by
    by_contra hall
    push Not at hall
    have hcard : ({(1 : ℚ), 2, 3, 4} : Finset ℚ).card ≤ 3 := by
      classical
      let S : Finset ℚ := {1, 2, 3, 4}
      let S₁ : Finset ℚ := S.filter (fun c : ℚ => 0 < v₁ ((c : K) + u))
      let S₂ : Finset ℚ := S.filter (fun c : ℚ => 0 < v₂ ((c : K) + u))
      let S₃ : Finset ℚ := S.filter (fun c : ℚ => 0 < v₃ ((c : K) + u))
      have hsub : S ⊆ S₁ ∪ S₂ ∪ S₃ := by
        intro c hc
        simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂, S₃]
        by_cases h1 : 0 < v₁ ((c : K) + u)
        · exact Or.inl (Or.inl ⟨hc, h1⟩)
        · by_cases h2 : 0 < v₂ ((c : K) + u)
          · exact Or.inl (Or.inr ⟨hc, h2⟩)
          · exact Or.inr ⟨hc, hall c hc (not_lt.mp h1) (not_lt.mp h2)⟩
      have hc1 : S₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
        rat_shift_bad_uniq w₁ hw₁_inj σ₁ u a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      have hc2 : S₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
        rat_shift_bad_uniq w₂ hw₂_inj σ₂ u a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      have hc3 : S₃.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
        rat_shift_bad_uniq w₁ hw₁_inj σ₃ u a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      calc S.card ≤ (S₁ ∪ S₂ ∪ S₃).card := Finset.card_le_card hsub
        _ ≤ (S₁ ∪ S₂).card + S₃.card := Finset.card_union_le _ _
        _ ≤ S₁.card + S₂.card + S₃.card := by linarith [Finset.card_union_le S₁ S₂]
        _ ≤ 3 := by omega
    have h4 : ({(1 : ℚ), 2, 3, 4} : Finset ℚ).card = 4 := by decide
    omega
  rcases pick with ⟨c, hcS, h1, h2, h3⟩
  have hc0 : c ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
    rcases hcS with rfl | rfl | rfl | rfl <;> norm_num
  exact ⟨c, hc0,
    fun hu => rat_shift_eq_zero w₁ hw₁_inj σ₁ u c hc0 hu h1,
    fun hu => rat_shift_eq_zero w₂ hw₂_inj σ₂ u c hc0 hu h2,
    fun hu => rat_shift_eq_zero w₁ hw₁_inj σ₃ u c hc0 hu h3⟩

lemma denom_step {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly)
    (u : K) (c : ℚ) (hc0 : c ≠ 0)
    (hcu : 0 ≤ valK w hw σ u → valK w hw σ ((c : K) + u) = 0) :
    0 ≤ valK w hw σ ((c : K) + u)⁻¹ ∧
      (0 ≤ valK w hw σ u → ¬ (0 < valK w hw σ ((c : K) + u)⁻¹)) := by
  by_cases hu : 0 ≤ valK w hw σ u
  · have h0 := hcu hu
    have hne : ((c : K) + u) ≠ 0 := by
      intro h
      rw [h, valK_zero] at h0
      exact WithTop.top_ne_coe h0
    have hinv : valK w hw σ ((c : K) + u)⁻¹ = 0 := by
      simpa using valK_inv_eq w hw σ hne h0
    exact ⟨hinv.ge, fun _ => by rw [hinv]; exact lt_irrefl _⟩
  · have hneg : valK w hw σ u < 0 := not_le.mp hu
    have hcu_lt : valK w hw σ ((c : K) + u) < 0 := by
      have hcr : valK w hw σ (c : K) = 0 := valK_rat w hw σ hc0
      have heq : valK w hw σ (u + (c : K)) = valK w hw σ u :=
        valK_add_eq_left_of_lt w hw σ (by rw [hcr]; exact hneg)
      rw [add_comm, heq]
      exact hneg
    exact ⟨(valK_inv_pos_of_neg w hw σ hcu_lt).le, fun h => absurd h hu⟩

lemma exists_denom_D (u : K) :
    ∃ s : D, s.1 * u ∈ D ∧
      (0 ≤ v₁ u → s ∉ n₁) ∧
      (0 ≤ v₂ u → s ∉ n₂) ∧
      (0 ≤ v₃ u → s ∉ n₃) := by
  rcases exists_rat_shift_good u with ⟨c, hc0, hc1, hc2, hc3⟩
  have h1 := denom_step w₁ hw₁_inj σ₁ u c hc0 hc1
  have h2 := denom_step w₂ hw₂_inj σ₂ u c hc0 hc2
  have h3 := denom_step w₁ hw₁_inj σ₃ u c hc0 hc3
  have hsD : ((c : K) + u)⁻¹ ∈ D := by
    rw [mem_D_iff]
    exact ⟨h1.1, h2.1, h3.1⟩
  have hcu_ne : (c : K) + u ≠ 0 := by
    intro h0
    have hu_eq : u = -(c : K) := eq_neg_of_add_eq_zero_right h0
    have hv1u : 0 ≤ v₁ u := by
      rw [hu_eq, v₁_neg, v₁_rat hc0]
    have hval0 := hc1 hv1u
    rw [h0, v₁_zero] at hval0
    exact WithTop.top_ne_coe hval0
  have hsuD : ((c : K) + u)⁻¹ * u ∈ D := by
    have heq : ((c : K) + u)⁻¹ * u = 1 - (c : K) * ((c : K) + u)⁻¹ := by
      field_simp [hcu_ne]
      ring
    rw [heq]
    have hcD : (c : K) ∈ D := by
      rw [mem_D_iff]
      exact ⟨(valK_rat w₁ hw₁_inj σ₁ hc0).ge, (valK_rat w₂ hw₂_inj σ₂ hc0).ge,
        (valK_rat w₁ hw₁_inj σ₃ hc0).ge⟩
    exact D.sub_mem D.one_mem (D.mul_mem hcD hsD)
  exact ⟨⟨((c : K) + u)⁻¹, hsD⟩, hsuD, h1.2, h2.2, h3.2⟩

lemma D_prime_cases (P : Ideal D) (hP : P.IsPrime) :
    P = ⊥ ∨ P = A_D ∨ P = A'_D ∨ P = n₁ ∨ P = n₂ ∨ P = B₁_D ∨ P = B₂_D ∨ P = n₃ := by
  have pull_V₁ : P ≤ n₁ → P = ⊥ ∨ P = A_D ∨ P = A'_D ∨ P = n₁ := by
    intro hle
    let Q : Ideal V₁ :=
      { carrier := {u : V₁ | ∃ s : D, s ∉ n₁ ∧ ∃ d : D, d.1 = s.1 * u.1 ∧ d ∈ P}
        add_mem' := by
          rintro u₁ u₂ ⟨s₁, hs₁, d₁, hd₁, hd₁P⟩ ⟨s₂, hs₂, d₂, hd₂, hd₂P⟩
          refine ⟨s₁ * s₂, fun h => (n₁_isPrime.mem_or_mem h).elim hs₁ hs₂,
            s₂ * d₁ + s₁ * d₂, ?_, P.add_mem (P.mul_mem_left s₂ hd₁P) (P.mul_mem_left s₁ hd₂P)⟩
          simp [hd₁, hd₂]; ring
        zero_mem' := ⟨1, fun h => n₁_isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one),
          0, by simp, P.zero_mem⟩
        smul_mem' := by
          rintro r u ⟨s₁, hs₁, d₁, hd₁, hd₁P⟩
          rcases exists_denom_D r.1 with ⟨s₂, hs₂r, hs₂n, _, _⟩
          refine ⟨s₁ * s₂, fun h => (n₁_isPrime.mem_or_mem h).elim hs₁ (hs₂n r.2),
            ⟨s₂.1 * r.1, hs₂r⟩ * d₁, ?_, P.mul_mem_left _ hd₁P⟩
          simp [hd₁]; ring }
    have hQprime : Q.IsPrime := by
      rw [Ideal.isPrime_iff]
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : V₁) ∈ Q := htop ▸ trivial
        rcases h1 with ⟨s, hs, d, hd, hdP⟩
        have hsd : d = s := Subtype.ext (by simpa using hd)
        rw [hsd] at hdP
        exact hs (hle hdP)
      · rintro u₁ u₂ ⟨s, hs, d, hd, hdP⟩
        rcases exists_denom_D u₁.1 with ⟨s₁, hs₁u, hs₁n, _, _⟩
        rcases exists_denom_D u₂.1 with ⟨s₂, hs₂u, hs₂n, _, _⟩
        let d₁ : D := ⟨s₁.1 * u₁.1, hs₁u⟩
        let d₂ : D := ⟨s₂.1 * u₂.1, hs₂u⟩
        have hprod : (s * d₁) * d₂ = s₁ * s₂ * d := by
          apply Subtype.ext
          simp only [Subring.coe_mul, d₁, d₂, hd]
          ring
        have hmem : (s * d₁) * d₂ ∈ P := hprod ▸ P.mul_mem_left (s₁ * s₂) hdP
        rcases hP.mem_or_mem hmem with h1 | h2
        · left
          exact ⟨s * s₁, fun h => (n₁_isPrime.mem_or_mem h).elim hs (hs₁n u₁.2),
            s * d₁, by simp [d₁, mul_assoc], h1⟩
        · right
          exact ⟨s₂, hs₂n u₂.2, d₂, rfl, h2⟩
    have hcomap : Q.comap DtoV₁ = P := by
      ext d
      constructor
      · rintro ⟨s, hs, d', hd', hd'P⟩
        have hmul : d' = s * d := Subtype.ext hd'
        rw [hmul] at hd'P
        exact (hP.mem_or_mem hd'P).resolve_left (fun hsP => hs (hle hsP))
      · intro hdP
        exact ⟨1, fun h => n₁_isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one),
          d, by simp [DtoV₁], hdP⟩
    rw [← hcomap]
    rcases lex3_prime_cases σ₁ Q hQprime with hQ | hQ | hQ | hQ
    · left
      rw [hQ]
      ext d
      simp only [Ideal.mem_comap, Ideal.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
      rfl
    · exact Or.inr (Or.inl (by rw [hQ]; rfl))
    · exact Or.inr (Or.inr (Or.inl (by rw [hQ]; rfl)))
    · exact Or.inr (Or.inr (Or.inr (by rw [hQ]; rfl)))
  have pull_V₂ : P ≤ n₂ → P = ⊥ ∨ P = A_D ∨ P = n₂ := by
    intro hle
    let Q : Ideal V₂ :=
      { carrier := {u : V₂ | ∃ s : D, s ∉ n₂ ∧ ∃ d : D, d.1 = s.1 * u.1 ∧ d ∈ P}
        add_mem' := by
          rintro u₁ u₂ ⟨s₁, hs₁, d₁, hd₁, hd₁P⟩ ⟨s₂, hs₂, d₂, hd₂, hd₂P⟩
          refine ⟨s₁ * s₂, fun h => (n₂_isPrime.mem_or_mem h).elim hs₁ hs₂,
            s₂ * d₁ + s₁ * d₂, ?_, P.add_mem (P.mul_mem_left s₂ hd₁P) (P.mul_mem_left s₁ hd₂P)⟩
          simp [hd₁, hd₂]; ring
        zero_mem' := ⟨1, fun h => n₂_isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one),
          0, by simp, P.zero_mem⟩
        smul_mem' := by
          rintro r u ⟨s₁, hs₁, d₁, hd₁, hd₁P⟩
          rcases exists_denom_D r.1 with ⟨s₂, hs₂r, _, hs₂n, _⟩
          refine ⟨s₁ * s₂, fun h => (n₂_isPrime.mem_or_mem h).elim hs₁ (hs₂n r.2),
            ⟨s₂.1 * r.1, hs₂r⟩ * d₁, ?_, P.mul_mem_left _ hd₁P⟩
          simp [hd₁]; ring }
    have hQprime : Q.IsPrime := by
      rw [Ideal.isPrime_iff]
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : V₂) ∈ Q := htop ▸ trivial
        rcases h1 with ⟨s, hs, d, hd, hdP⟩
        have hsd : d = s := Subtype.ext (by simpa using hd)
        rw [hsd] at hdP
        exact hs (hle hdP)
      · rintro u₁ u₂ ⟨s, hs, d, hd, hdP⟩
        rcases exists_denom_D u₁.1 with ⟨s₁, hs₁u, _, hs₁n, _⟩
        rcases exists_denom_D u₂.1 with ⟨s₂, hs₂u, _, hs₂n, _⟩
        let d₁ : D := ⟨s₁.1 * u₁.1, hs₁u⟩
        let d₂ : D := ⟨s₂.1 * u₂.1, hs₂u⟩
        have hprod : (s * d₁) * d₂ = s₁ * s₂ * d := by
          apply Subtype.ext
          simp only [Subring.coe_mul, d₁, d₂, hd]
          ring
        have hmem : (s * d₁) * d₂ ∈ P := hprod ▸ P.mul_mem_left (s₁ * s₂) hdP
        rcases hP.mem_or_mem hmem with h1 | h2
        · left
          exact ⟨s * s₁, fun h => (n₂_isPrime.mem_or_mem h).elim hs (hs₁n u₁.2),
            s * d₁, by simp [d₁, mul_assoc], h1⟩
        · right
          exact ⟨s₂, hs₂n u₂.2, d₂, rfl, h2⟩
    have hcomap : Q.comap DtoV₂ = P := by
      ext d
      constructor
      · rintro ⟨s, hs, d', hd', hd'P⟩
        have hmul : d' = s * d := Subtype.ext hd'
        rw [hmul] at hd'P
        exact (hP.mem_or_mem hd'P).resolve_left (fun hsP => hs (hle hsP))
      · intro hdP
        exact ⟨1, fun h => n₂_isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one),
          d, by simp [DtoV₂], hdP⟩
    rw [← hcomap]
    rcases V₂_prime_cases Q hQprime with hQ | hQ | hQ
    · left
      rw [hQ]
      ext d
      simp only [Ideal.mem_comap, Ideal.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
      rfl
    · exact Or.inr (Or.inl (by rw [hQ, A_D_eq_V₂P1]))
    · exact Or.inr (Or.inr (by rw [hQ]; rfl))
  have pull_V₃ : P ≤ n₃ → P = ⊥ ∨ P = B₁_D ∨ P = B₂_D ∨ P = n₃ := by
    intro hle
    let Q : Ideal V₃ :=
      { carrier := {u : V₃ | ∃ s : D, s ∉ n₃ ∧ ∃ d : D, d.1 = s.1 * u.1 ∧ d ∈ P}
        add_mem' := by
          rintro u₁ u₂ ⟨s₁, hs₁, d₁, hd₁, hd₁P⟩ ⟨s₂, hs₂, d₂, hd₂, hd₂P⟩
          refine ⟨s₁ * s₂, fun h => (n₃_isPrime.mem_or_mem h).elim hs₁ hs₂,
            s₂ * d₁ + s₁ * d₂, ?_, P.add_mem (P.mul_mem_left s₂ hd₁P) (P.mul_mem_left s₁ hd₂P)⟩
          simp [hd₁, hd₂]; ring
        zero_mem' := ⟨1, fun h => n₃_isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one),
          0, by simp, P.zero_mem⟩
        smul_mem' := by
          rintro r u ⟨s₁, hs₁, d₁, hd₁, hd₁P⟩
          rcases exists_denom_D r.1 with ⟨s₂, hs₂r, _, _, hs₂n⟩
          refine ⟨s₁ * s₂, fun h => (n₃_isPrime.mem_or_mem h).elim hs₁ (hs₂n r.2),
            ⟨s₂.1 * r.1, hs₂r⟩ * d₁, ?_, P.mul_mem_left _ hd₁P⟩
          simp [hd₁]; ring }
    have hQprime : Q.IsPrime := by
      rw [Ideal.isPrime_iff]
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : V₃) ∈ Q := htop ▸ trivial
        rcases h1 with ⟨s, hs, d, hd, hdP⟩
        have hsd : d = s := Subtype.ext (by simpa using hd)
        rw [hsd] at hdP
        exact hs (hle hdP)
      · rintro u₁ u₂ ⟨s, hs, d, hd, hdP⟩
        rcases exists_denom_D u₁.1 with ⟨s₁, hs₁u, _, _, hs₁n⟩
        rcases exists_denom_D u₂.1 with ⟨s₂, hs₂u, _, _, hs₂n⟩
        let d₁ : D := ⟨s₁.1 * u₁.1, hs₁u⟩
        let d₂ : D := ⟨s₂.1 * u₂.1, hs₂u⟩
        have hprod : (s * d₁) * d₂ = s₁ * s₂ * d := by
          apply Subtype.ext
          simp only [Subring.coe_mul, d₁, d₂, hd]
          ring
        have hmem : (s * d₁) * d₂ ∈ P := hprod ▸ P.mul_mem_left (s₁ * s₂) hdP
        rcases hP.mem_or_mem hmem with h1 | h2
        · left
          exact ⟨s * s₁, fun h => (n₃_isPrime.mem_or_mem h).elim hs (hs₁n u₁.2),
            s * d₁, by simp [d₁, mul_assoc], h1⟩
        · right
          exact ⟨s₂, hs₂n u₂.2, d₂, rfl, h2⟩
    have hcomap : Q.comap DtoV₃ = P := by
      ext d
      constructor
      · rintro ⟨s, hs, d', hd', hd'P⟩
        have hmul : d' = s * d := Subtype.ext hd'
        rw [hmul] at hd'P
        exact (hP.mem_or_mem hd'P).resolve_left (fun hsP => hs (hle hsP))
      · intro hdP
        exact ⟨1, fun h => n₃_isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one),
          d, by simp [DtoV₃], hdP⟩
    rw [← hcomap]
    rcases lex3_prime_cases σ₃ Q hQprime with hQ | hQ | hQ | hQ
    · left
      rw [hQ]
      ext d
      simp only [Ideal.mem_comap, Ideal.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
      rfl
    · exact Or.inr (Or.inl (by rw [hQ]; rfl))
    · exact Or.inr (Or.inr (Or.inl (by rw [hQ]; rfl)))
    · exact Or.inr (Or.inr (Or.inr (by rw [hQ]; rfl)))
  rcases D_prime_le_n P hP with h1 | h2 | h3
  · rcases pull_V₁ h1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases pull_V₂ h2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · rcases pull_V₃ h3 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-! ### Section 6: Explicit values of v₁, v₂, v₃ on x, y, z, x - 1, y - 1 -/

noncomputable def xK : K := algebraMap Poly K (MvPolynomial.X 0)
noncomputable def yK : K := algebraMap Poly K (MvPolynomial.X 1)
noncomputable def zK : K := algebraMap Poly K (MvPolynomial.X 2)

lemma v₁_x : v₁ xK = (mkΓ₁ 1 0 0 : WithTop Γ₁) := by
  unfold xK
  rw [v₁_algebraMap _ (MvPolynomial.X_ne_zero 0)]
  congr 1
  exact valPFin_X w₁ 0

lemma v₁_y : v₁ yK = (mkΓ₁ 0 1 0 : WithTop Γ₁) := by
  unfold yK
  rw [v₁_algebraMap _ (MvPolynomial.X_ne_zero 1)]
  congr 1
  exact valPFin_X w₁ 1

lemma v₁_z : v₁ zK = (mkΓ₁ 0 0 1 : WithTop Γ₁) := by
  unfold zK
  rw [v₁_algebraMap _ (MvPolynomial.X_ne_zero 2)]
  congr 1
  exact valPFin_X w₁ 2

lemma v₁_x_sub_one : v₁ (xK - 1) = 0 := by
  rw [sub_eq_add_neg, add_comm]
  have h1 : v₁ (-1) = 0 := by rw [v₁_neg, v₁_one]
  have hlt : v₁ (-1) < v₁ xK := by
    rw [h1, v₁_x]
    exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inl (by decide)))
  rw [v₁_add_eq_left_of_lt hlt, h1]

lemma v₁_y_sub_one : v₁ (yK - 1) = 0 := by
  rw [sub_eq_add_neg, add_comm]
  have h1 : v₁ (-1) = 0 := by rw [v₁_neg, v₁_one]
  have hlt : v₁ (-1) < v₁ yK := by
    rw [h1, v₁_y]
    exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩))
  rw [v₁_add_eq_left_of_lt hlt, h1]

lemma v₂_x : v₂ xK = (mkΓ₂ 1 0 : WithTop Γ₂) := by
  unfold xK
  rw [v₂_algebraMap _ (MvPolynomial.X_ne_zero 0)]
  congr 1
  have hσ : σ₂ (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [σ₂]
  have heq : valPFin w₂ (σ₂ (MvPolynomial.X 0)) (algEquiv_ne_zero σ₂ (MvPolynomial.X_ne_zero 0)) =
      valPFin w₂ (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0) := by congr 1
  rw [heq]
  exact valPFin_X w₂ 0

lemma v₂_y_sub_one : v₂ (yK - 1) = (mkΓ₂ 0 1 : WithTop Γ₂) := by
  have heq : yK - 1 = algebraMap Poly K (MvPolynomial.X 1 - 1) := by
    simp [yK, map_sub, map_one]
  rw [heq]
  have hne : (MvPolynomial.X 1 - 1 : Poly) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.coeff 0) h
    simp [MvPolynomial.coeff_X] at this
  rw [v₂_algebraMap _ hne]
  congr 1
  have hσ : σ₂ (MvPolynomial.X 1 - 1) = MvPolynomial.X 1 := by simp [σ₂]
  have heq' : valPFin w₂ (σ₂ (MvPolynomial.X 1 - 1)) (algEquiv_ne_zero σ₂ hne) =
      valPFin w₂ (MvPolynomial.X 1) (MvPolynomial.X_ne_zero 1) := by congr 1
  rw [heq']
  exact valPFin_X w₂ 1

lemma v₂_y : v₂ yK = 0 := by
  have heq : yK = 1 + (yK - 1) := by ring
  rw [heq]
  have h1 : v₂ 1 = 0 := v₂_one
  have hlt : v₂ 1 < v₂ (yK - 1) := by
    rw [h1, v₂_y_sub_one]
    exact WithTop.coe_lt_coe.mpr (Γ₂_pos_iff _ |>.mpr (Or.inr ⟨rfl, by change (0 : ℝ) < 1; norm_num⟩))
  rw [v₂_add_eq_left_of_lt hlt, h1]

lemma v₂_z : v₂ zK = (mkΓ₂ 0 (Real.sqrt 2) : WithTop Γ₂) := by
  unfold zK
  rw [v₂_algebraMap _ (MvPolynomial.X_ne_zero 2)]
  congr 1
  have hσ : σ₂ (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [σ₂]
  have heq : valPFin w₂ (σ₂ (MvPolynomial.X 2)) (algEquiv_ne_zero σ₂ (MvPolynomial.X_ne_zero 2)) =
      valPFin w₂ (MvPolynomial.X 2) (MvPolynomial.X_ne_zero 2) := by congr 1
  rw [heq]
  exact valPFin_X w₂ 2

lemma v₂_x_sub_one : v₂ (xK - 1) = 0 := by
  rw [sub_eq_add_neg, add_comm]
  have h1 : v₂ (-1) = 0 := by rw [v₂_neg, v₂_one]
  have hlt : v₂ (-1) < v₂ xK := by
    rw [h1, v₂_x]
    exact WithTop.coe_lt_coe.mpr (Γ₂_pos_iff _ |>.mpr (Or.inl (by decide)))
  rw [v₂_add_eq_left_of_lt hlt, h1]

lemma v₃_x_sub_one : v₃ (xK - 1) = (mkΓ₁ 1 0 0 : WithTop Γ₁) := by
  have heq : xK - 1 = algebraMap Poly K (MvPolynomial.X 0 - 1) := by
    simp [xK, map_sub, map_one]
  rw [heq]
  have hne : (MvPolynomial.X 0 - 1 : Poly) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.coeff 0) h
    simp [MvPolynomial.coeff_X] at this
  rw [v₃_algebraMap _ hne]
  congr 1
  have hσ : σ₃ (MvPolynomial.X 0 - 1) = MvPolynomial.X 0 := by simp [σ₃]
  have heq' : valPFin w₁ (σ₃ (MvPolynomial.X 0 - 1)) (algEquiv_ne_zero σ₃ hne) =
      valPFin w₁ (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0) := by congr 1
  rw [heq']
  exact valPFin_X w₁ 0

lemma v₃_y_sub_one : v₃ (yK - 1) = (mkΓ₁ 0 1 0 : WithTop Γ₁) := by
  have heq : yK - 1 = algebraMap Poly K (MvPolynomial.X 1 - 1) := by
    simp [yK, map_sub, map_one]
  rw [heq]
  have hne : (MvPolynomial.X 1 - 1 : Poly) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.coeff 0) h
    simp [MvPolynomial.coeff_X] at this
  rw [v₃_algebraMap _ hne]
  congr 1
  have hσ : σ₃ (MvPolynomial.X 1 - 1) = MvPolynomial.X 1 := by simp [σ₃]
  have heq' : valPFin w₁ (σ₃ (MvPolynomial.X 1 - 1)) (algEquiv_ne_zero σ₃ hne) =
      valPFin w₁ (MvPolynomial.X 1) (MvPolynomial.X_ne_zero 1) := by congr 1
  rw [heq']
  exact valPFin_X w₁ 1

lemma v₃_z : v₃ zK = (mkΓ₁ 0 0 1 : WithTop Γ₁) := by
  unfold zK
  rw [v₃_algebraMap _ (MvPolynomial.X_ne_zero 2)]
  congr 1
  have hσ : σ₃ (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [σ₃]
  have heq : valPFin w₁ (σ₃ (MvPolynomial.X 2)) (algEquiv_ne_zero σ₃ (MvPolynomial.X_ne_zero 2)) =
      valPFin w₁ (MvPolynomial.X 2) (MvPolynomial.X_ne_zero 2) := by congr 1
  rw [heq]
  exact valPFin_X w₁ 2

lemma v₃_x : v₃ xK = 0 := by
  have heq : xK = 1 + (xK - 1) := by ring
  rw [heq]
  have h1 : v₃ 1 = 0 := v₃_one
  have hlt : v₃ 1 < v₃ (xK - 1) := by
    rw [h1, v₃_x_sub_one]
    exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inl (by decide)))
  rw [v₃_add_eq_left_of_lt hlt, h1]

lemma v₃_y : v₃ yK = 0 := by
  have heq : yK = 1 + (yK - 1) := by ring
  rw [heq]
  have h1 : v₃ 1 = 0 := v₃_one
  have hlt : v₃ 1 < v₃ (yK - 1) := by
    rw [h1, v₃_y_sub_one]
    exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩))
  rw [v₃_add_eq_left_of_lt hlt, h1]

lemma yK_mem_D : yK ∈ D := by
  rw [mem_D_iff, v₁_y, v₂_y, v₃_y]
  exact ⟨WithTop.coe_le_coe.mpr (le_of_lt (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩))),
    le_rfl, le_rfl⟩

lemma zK_pos_v₁ : 0 < v₁ zK := by
  rw [v₁_z]; exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, by decide⟩⟩))

lemma zK_pos_v₂ : 0 < v₂ zK := by
  rw [v₂_z]
  exact WithTop.coe_lt_coe.mpr (Γ₂_pos_iff _ |>.mpr (Or.inr ⟨rfl, Real.sqrt_pos.mpr (by norm_num)⟩))

lemma zK_pos_v₃ : 0 < v₃ zK := by
  rw [v₃_z]; exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, by decide⟩⟩))

/-! ### Section 7: The catenary ring R = ℚ + (n₁ ∩ n₂ ∩ n₃) -/

lemma mul_sub_pos {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly)
    {u v : K} {c₁ c₂ : ℚ}
    (h1 : 0 < valK w hw σ (u - (c₁ : K))) (h2 : 0 < valK w hw σ (v - (c₂ : K))) :
    0 < valK w hw σ (u * v - ((c₁ * c₂ : ℚ) : K)) := by
  have h : u * v - ((c₁ * c₂ : ℚ) : K) = (u - c₁) * (v - c₂) + c₁ * (v - c₂) + c₂ * (u - c₁) := by
    push_cast; ring
  rw [h]
  have hA : 0 < valK w hw σ ((u - c₁) * (v - c₂)) := by
    rw [valK_mul]
    cases ha : valK w hw σ (u - c₁) with
    | top => simp
    | coe ga =>
      cases hb : valK w hw σ (v - c₂) with
      | top => simp
      | coe gb =>
        rw [ha] at h1; rw [hb] at h2
        rw [← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (add_pos (WithTop.coe_lt_coe.mp h1) (WithTop.coe_lt_coe.mp h2))
  have hB : 0 < valK w hw σ ((c₁ : K) * (v - c₂)) := by
    by_cases hc : c₁ = 0
    · subst hc; simp [valK_zero]
    · rw [valK_mul, valK_rat w hw σ hc, zero_add]; exact h2
  have hC : 0 < valK w hw σ ((c₂ : K) * (u - c₁)) := by
    by_cases hc : c₂ = 0
    · subst hc; simp [valK_zero]
    · rw [valK_mul, valK_rat w hw σ hc, zero_add]; exact h1
  exact lt_of_lt_of_le (lt_min (lt_of_lt_of_le (lt_min hA hB) (valK_add w hw σ _ _)) hC)
    (valK_add w hw σ _ _)

lemma nonneg_of_sub_rat_pos {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : Fin 3 → Γ) (hw : Function.Injective (wFun w)) (σ : Poly ≃ₐ[ℚ] Poly)
    {u : K} {c : ℚ} (h : 0 < valK w hw σ (u - (c : K))) : 0 ≤ valK w hw σ u := by
  have heq : u = (u - c) + c := by ring
  rw [heq]
  have hc : 0 ≤ valK w hw σ (c : K) := by
    by_cases hc0 : c = 0
    · subst hc0; simp [valK_zero]
    · rw [valK_rat w hw σ hc0]
  exact le_trans (le_min h.le hc) (valK_add w hw σ _ _)

noncomputable def R : Subring K where
  carrier := {u : K | ∃ c : ℚ, 0 < v₁ (u - (c : K)) ∧ 0 < v₂ (u - (c : K)) ∧ 0 < v₃ (u - (c : K))}
  mul_mem' := by
    rintro u v ⟨c₁, h11, h12, h13⟩ ⟨c₂, h21, h22, h23⟩
    exact ⟨c₁ * c₂,
      mul_sub_pos w₁ hw₁_inj σ₁ h11 h21,
      mul_sub_pos w₂ hw₂_inj σ₂ h12 h22,
      mul_sub_pos w₁ hw₁_inj σ₃ h13 h23⟩
  one_mem' := ⟨1, by simp [v₁_zero],
    by simp [v₂_zero], by simp [v₃_zero]⟩
  add_mem' := by
    rintro u v ⟨c₁, h11, h12, h13⟩ ⟨c₂, h21, h22, h23⟩
    refine ⟨c₁ + c₂, ?_, ?_, ?_⟩
    · have h : u + v - ((c₁ + c₂ : ℚ) : K) = (u - c₁) + (v - c₂) := by push_cast; ring
      rw [h]; exact lt_of_lt_of_le (lt_min h11 h21) (valK_add w₁ hw₁_inj σ₁ _ _)
    · have h : u + v - ((c₁ + c₂ : ℚ) : K) = (u - c₁) + (v - c₂) := by push_cast; ring
      rw [h]; exact lt_of_lt_of_le (lt_min h12 h22) (valK_add w₂ hw₂_inj σ₂ _ _)
    · have h : u + v - ((c₁ + c₂ : ℚ) : K) = (u - c₁) + (v - c₂) := by push_cast; ring
      rw [h]; exact lt_of_lt_of_le (lt_min h13 h23) (valK_add w₁ hw₁_inj σ₃ _ _)
  zero_mem' := ⟨0, by simp [v₁_zero],
    by simp [v₂_zero], by simp [v₃_zero]⟩
  neg_mem' := by
    rintro u ⟨c, h1, h2, h3⟩
    refine ⟨-c, ?_, ?_, ?_⟩
    · have h : -u - ((-c : ℚ) : K) = -(u - c) := by push_cast; ring
      rw [h, v₁_neg]; exact h1
    · have h : -u - ((-c : ℚ) : K) = -(u - c) := by push_cast; ring
      rw [h, v₂_neg]; exact h2
    · have h : -u - ((-c : ℚ) : K) = -(u - c) := by push_cast; ring
      rw [h, v₃_neg]; exact h3

lemma R_le_D : R ≤ D := by
  rintro u ⟨c, h1, h2, h3⟩
  rw [mem_D_iff]
  exact ⟨nonneg_of_sub_rat_pos w₁ hw₁_inj σ₁ h1,
    nonneg_of_sub_rat_pos w₂ hw₂_inj σ₂ h2,
    nonneg_of_sub_rat_pos w₁ hw₁_inj σ₃ h3⟩

lemma rat_mem_R (c : ℚ) : (c : K) ∈ R :=
  ⟨c, by simp [v₁_zero], by simp [v₂_zero], by simp [v₃_zero]⟩

lemma mem_R_of_pos {u : K} (h1 : 0 < v₁ u) (h2 : 0 < v₂ u) (h3 : 0 < v₃ u) : u ∈ R :=
  ⟨0, by simpa using h1, by simpa using h2, by simpa using h3⟩

noncomputable def RtoD : R →+* D := Subring.inclusion R_le_D

noncomputable def A_R : Ideal R := A_D.comap RtoD
noncomputable def A'_R : Ideal R := A'_D.comap RtoD
noncomputable def B₁_R : Ideal R := B₁_D.comap RtoD
noncomputable def B₂_R : Ideal R := B₂_D.comap RtoD
noncomputable def J_R : Ideal R := (n₁ ⊓ n₂ ⊓ n₃).comap RtoD

lemma mem_J_R_iff (r : R) : r ∈ J_R ↔ 0 < v₁ r.1 ∧ 0 < v₂ r.1 ∧ 0 < v₃ r.1 := by
  simp only [J_R, Ideal.mem_comap, Ideal.mem_inf, and_assoc]
  rfl

lemma J_R_isMaximal : J_R.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have h : 0 < v₁ 1 := ((mem_J_R_iff 1).mp h1).1
    rw [v₁_one] at h
    exact lt_irrefl _ h
  · intro I x hJI hxJ hxI
    rcases x.2 with ⟨c, h1, h2, h3⟩
    have hc0 : c ≠ 0 := by
      intro h
      subst h
      apply hxJ
      rw [mem_J_R_iff]
      exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    let j : R := ⟨x.1 - (c : K), mem_R_of_pos h1 h2 h3⟩
    have hjJ : j ∈ J_R := (mem_J_R_iff j).mpr ⟨h1, h2, h3⟩
    have hcR : (⟨(c : K), rat_mem_R c⟩ : R) ∈ I := by
      have : (⟨(c : K), rat_mem_R c⟩ : R) = x - j := Subtype.ext (by simp [j])
      rw [this]
      exact I.sub_mem hxI (hJI hjJ)
    have h1I : (1 : R) ∈ I := by
      have : (⟨((c⁻¹ : ℚ) : K), rat_mem_R c⁻¹⟩ : R) * ⟨(c : K), rat_mem_R c⟩ = 1 :=
        Subtype.ext (by
          change ((c⁻¹ : ℚ) : K) * (c : K) = 1
          rw [Rat.cast_inv]
          exact inv_mul_cancel₀ (Rat.cast_ne_zero.mpr hc0))
      rw [← this]
      exact I.mul_mem_left _ hcR
    exact h1I

lemma R_prime_cases (P : Ideal R) (hP : P.IsPrime) :
    P = ⊥ ∨ P = A_R ∨ P = A'_R ∨ P = B₁_R ∨ P = B₂_R ∨ P = J_R := by
  by_cases hJ : J_R ≤ P
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (J_R_isMaximal.eq_of_le hP.ne_top hJ).symm))))
  · rw [SetLike.not_le_iff_exists] at hJ
    rcases hJ with ⟨j₀, hj₀J, hj₀P⟩
    have hj₀v := (mem_J_R_iff j₀).mp hj₀J
    have hmul_mem : ∀ d : D, j₀.1 * d.1 ∈ R := by
      intro d
      apply mem_R_of_pos
      · rw [v₁_mul]; exact add_pos_of_pos_of_nonneg hj₀v.1 d.2.1.1
      · rw [v₂_mul]; exact add_pos_of_pos_of_nonneg hj₀v.2.1 d.2.1.2
      · rw [v₃_mul]; exact add_pos_of_pos_of_nonneg hj₀v.2.2 d.2.2
    let Q : Ideal D :=
      { carrier := {d : D | (⟨j₀.1 * d.1, hmul_mem d⟩ : R) ∈ P}
        add_mem' := by
          intro d₁ d₂ h1 h2
          have heq : (⟨j₀.1 * (d₁ + d₂).1, hmul_mem (d₁ + d₂)⟩ : R) =
              ⟨j₀.1 * d₁.1, hmul_mem d₁⟩ + ⟨j₀.1 * d₂.1, hmul_mem d₂⟩ :=
            Subtype.ext (by simp [mul_add])
          change (⟨j₀.1 * (d₁ + d₂).1, hmul_mem (d₁ + d₂)⟩ : R) ∈ P
          rw [heq]
          exact P.add_mem h1 h2
        zero_mem' := by
          have heq : (⟨j₀.1 * (0 : D).1, hmul_mem 0⟩ : R) = 0 := Subtype.ext (by simp)
          change (⟨j₀.1 * (0 : D).1, hmul_mem 0⟩ : R) ∈ P
          rw [heq]
          exact P.zero_mem
        smul_mem' := by
          intro c d hd
          have h1 : (⟨j₀.1 * (c * d).1, hmul_mem (c * d)⟩ : R) * j₀ =
              ⟨j₀.1 * c.1, hmul_mem c⟩ * ⟨j₀.1 * d.1, hmul_mem d⟩ :=
            Subtype.ext (by simp; ring)
          have hmem : (⟨j₀.1 * (c * d).1, hmul_mem (c * d)⟩ : R) * j₀ ∈ P :=
            h1 ▸ P.mul_mem_left _ hd
          exact (hP.mem_or_mem hmem).resolve_right hj₀P }
    have hQprime : Q.IsPrime := by
      rw [Ideal.isPrime_iff]
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : D) ∈ Q := htop ▸ trivial
        have heq : (⟨j₀.1 * (1 : D).1, hmul_mem 1⟩ : R) = j₀ := Subtype.ext (by simp)
        change (⟨j₀.1 * (1 : D).1, hmul_mem 1⟩ : R) ∈ P at h1
        rw [heq] at h1
        exact hj₀P h1
      · intro d₁ d₂ hd
        have heq : (⟨j₀.1 * d₁.1, hmul_mem d₁⟩ : R) * ⟨j₀.1 * d₂.1, hmul_mem d₂⟩ =
            j₀ * ⟨j₀.1 * (d₁ * d₂).1, hmul_mem (d₁ * d₂)⟩ :=
          Subtype.ext (by simp; ring)
        have hmem : (⟨j₀.1 * d₁.1, hmul_mem d₁⟩ : R) * ⟨j₀.1 * d₂.1, hmul_mem d₂⟩ ∈ P :=
          heq ▸ P.mul_mem_left j₀ hd
        exact hP.mem_or_mem hmem
    have hcomap : Q.comap RtoD = P := by
      ext r
      constructor
      · intro hr
        have heq : (⟨j₀.1 * (RtoD r).1, hmul_mem (RtoD r)⟩ : R) = j₀ * r := Subtype.ext rfl
        rw [Ideal.mem_comap] at hr
        change (⟨j₀.1 * (RtoD r).1, hmul_mem (RtoD r)⟩ : R) ∈ P at hr
        rw [heq] at hr
        exact (hP.mem_or_mem hr).resolve_left hj₀P
      · intro hr
        have heq : (⟨j₀.1 * (RtoD r).1, hmul_mem (RtoD r)⟩ : R) = j₀ * r := Subtype.ext rfl
        rw [Ideal.mem_comap]
        change (⟨j₀.1 * (RtoD r).1, hmul_mem (RtoD r)⟩ : R) ∈ P
        rw [heq]
        exact P.mul_mem_left j₀ hr
    have hj₀Q : RtoD j₀ ∉ Q := by
      intro h
      rw [← hcomap] at hj₀P
      exact hj₀P h
    rw [← hcomap]
    rcases D_prime_cases Q hQprime with hQ | hQ | hQ | hQ | hQ | hQ | hQ | hQ
    · left
      rw [hQ]
      ext r
      simp only [Ideal.mem_comap, Ideal.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
      rfl
    · exact Or.inr (Or.inl (by rw [hQ]; rfl))
    · exact Or.inr (Or.inr (Or.inl (by rw [hQ]; rfl)))
    · exact absurd (show RtoD j₀ ∈ n₁ from hj₀v.1) (by rwa [← hQ])
    · exact absurd (show RtoD j₀ ∈ n₂ from hj₀v.2.1) (by rwa [← hQ])
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQ]; rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQ]; rfl)))))
    · exact absurd (show RtoD j₀ ∈ n₃ from hj₀v.2.2) (by rwa [← hQ])

/-! Witnessing elements in R (all live in J_R) and order structure of Spec(R) -/

noncomputable def xzR : R := ⟨xK * zK, mem_R_of_pos
  (by rw [v₁_mul, v₁_x, v₁_z, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inl (by decide))))
  (by rw [v₂_mul, v₂_x, v₂_z, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (Γ₂_pos_iff _ |>.mpr (Or.inl (by decide))))
  (by rw [v₃_mul, v₃_x, zero_add]; exact zK_pos_v₃)⟩

noncomputable def yzR : R := ⟨yK * zK, mem_R_of_pos
  (by rw [v₁_mul, v₁_y, v₁_z, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩)))
  (by rw [v₂_mul, v₂_y, zero_add]; exact zK_pos_v₂)
  (by rw [v₃_mul, v₃_y, zero_add]; exact zK_pos_v₃)⟩

noncomputable def zR : R := ⟨zK, mem_R_of_pos zK_pos_v₁ zK_pos_v₂ zK_pos_v₃⟩

noncomputable def xm1zR : R := ⟨(xK - 1) * zK, mem_R_of_pos
  (by rw [v₁_mul, v₁_x_sub_one, zero_add]; exact zK_pos_v₁)
  (by rw [v₂_mul, v₂_x_sub_one, zero_add]; exact zK_pos_v₂)
  (by rw [v₃_mul, v₃_x_sub_one, v₃_z, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inl (by decide))))⟩

noncomputable def ym1zR : R := ⟨(yK - 1) * zK, mem_R_of_pos
  (by rw [v₁_mul, v₁_y_sub_one, zero_add]; exact zK_pos_v₁)
  (by rw [v₂_mul, v₂_y_sub_one, v₂_z, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (Γ₂_pos_iff _ |>.mpr (Or.inr ⟨rfl, by
        change (0 : ℝ) < 1 + Real.sqrt 2
        linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]⟩)))
  (by rw [v₃_mul, v₃_y_sub_one, v₃_z, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩)))⟩

lemma A_R_le_A'_R : A_R ≤ A'_R := fun r hu => by
  change isPosFstΓ₁ (v₁ r.1) at hu
  change isPosFstOrSndΓ₁ (v₁ r.1)
  cases h : v₁ r.1 with
  | top => trivial
  | coe g => rw [h] at hu; exact Or.inl hu

lemma B₁_R_le_B₂_R : B₁_R ≤ B₂_R := fun r hu => by
  change isPosFstΓ₁ (v₃ r.1) at hu
  change isPosFstOrSndΓ₁ (v₃ r.1)
  cases h : v₃ r.1 with
  | top => trivial
  | coe g => rw [h] at hu; exact Or.inl hu

lemma pos_of_isPosFstOrSndΓ₁ {x : WithTop Γ₁} (hx : isPosFstOrSndΓ₁ x) : 0 < x := by
  cases x with
  | top => exact WithTop.coe_lt_top 0
  | coe g =>
    change 0 < (ofLex g).1 ∨ ((ofLex g).1 = 0 ∧ 0 < (ofLex (ofLex g).2).1) at hx
    exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (by
      rcases hx with ha | ⟨ha, hb⟩
      · exact Or.inl ha
      · exact Or.inr ⟨ha, Or.inl hb⟩))

lemma A'_R_le_J_R : A'_R ≤ J_R := by
  intro r hr
  have h1 : 0 < v₁ r.1 := pos_of_isPosFstOrSndΓ₁ hr
  rcases r.2 with ⟨c, hc1, hc2, hc3⟩
  have hc0 : c = 0 := by
    by_contra hne
    have hdiff : (c : K) = r.1 - (r.1 - c) := by ring
    have hpos : 0 < v₁ (c : K) := by
      rw [hdiff, sub_eq_add_neg]
      have hneg : 0 < v₁ (-(r.1 - c)) := by rwa [v₁_neg]
      exact lt_of_lt_of_le (lt_min h1 hneg) (valK_add w₁ hw₁_inj σ₁ _ _)
    rw [v₁_rat hne] at hpos
    exact lt_irrefl _ hpos
  subst hc0
  rw [mem_J_R_iff]
  exact ⟨by simpa using hc1, by simpa using hc2, by simpa using hc3⟩

lemma B₂_R_le_J_R : B₂_R ≤ J_R := by
  intro r hr
  have h3 : 0 < v₃ r.1 := pos_of_isPosFstOrSndΓ₁ hr
  rcases r.2 with ⟨c, hc1, hc2, hc3⟩
  have hc0 : c = 0 := by
    by_contra hne
    have hdiff : (c : K) = r.1 - (r.1 - c) := by ring
    have hpos : 0 < v₃ (c : K) := by
      rw [hdiff, sub_eq_add_neg]
      have hneg : 0 < v₃ (-(r.1 - c)) := by rwa [v₃_neg]
      exact lt_of_lt_of_le (lt_min h3 hneg) (valK_add w₁ hw₁_inj σ₃ _ _)
    rw [v₃_rat hne] at hpos
    exact lt_irrefl _ hpos
  subst hc0
  rw [mem_J_R_iff]
  exact ⟨by simpa using hc1, by simpa using hc2, by simpa using hc3⟩

lemma xzR_mem_A_R : xzR ∈ A_R := by
  change isPosFstΓ₁ (v₁ (xK * zK))
  rw [v₁_mul, v₁_x, v₁_z, ← WithTop.coe_add]
  change 0 < (1 : ℤ) + 0
  omega

lemma xzR_not_mem_B₂_R : xzR ∉ B₂_R := by
  change ¬ isPosFstOrSndΓ₁ (v₃ (xK * zK))
  rw [v₃_mul, v₃_x, zero_add, v₃_z]
  change ¬ ((0 : ℤ) < 0 ∨ ((0 : ℤ) = 0 ∧ (0 : ℤ) < 0))
  omega

lemma yzR_mem_A'_R : yzR ∈ A'_R := by
  change isPosFstOrSndΓ₁ (v₁ (yK * zK))
  rw [v₁_mul, v₁_y, v₁_z, ← WithTop.coe_add]
  exact Or.inr ⟨rfl, by decide⟩

lemma yzR_not_mem_A_R : yzR ∉ A_R := by
  change ¬ isPosFstΓ₁ (v₁ (yK * zK))
  rw [v₁_mul, v₁_y, v₁_z, ← WithTop.coe_add]
  change ¬ ((0 : ℤ) < 0 + 0)
  omega

lemma zR_mem_J_R : zR ∈ J_R := (mem_J_R_iff zR).mpr ⟨zK_pos_v₁, zK_pos_v₂, zK_pos_v₃⟩

lemma zR_not_mem_A'_R : zR ∉ A'_R := by
  change ¬ isPosFstOrSndΓ₁ (v₁ zK)
  rw [v₁_z]
  change ¬ ((0 : ℤ) < 0 ∨ ((0 : ℤ) = 0 ∧ (0 : ℤ) < 0))
  omega

lemma zR_not_mem_B₂_R : zR ∉ B₂_R := by
  change ¬ isPosFstOrSndΓ₁ (v₃ zK)
  rw [v₃_z]
  change ¬ ((0 : ℤ) < 0 ∨ ((0 : ℤ) = 0 ∧ (0 : ℤ) < 0))
  omega

lemma xm1zR_mem_B₁_R : xm1zR ∈ B₁_R := by
  change isPosFstΓ₁ (v₃ ((xK - 1) * zK))
  rw [v₃_mul, v₃_x_sub_one, v₃_z, ← WithTop.coe_add]
  change 0 < (1 : ℤ) + 0
  omega

lemma xm1zR_not_mem_A'_R : xm1zR ∉ A'_R := by
  change ¬ isPosFstOrSndΓ₁ (v₁ ((xK - 1) * zK))
  rw [v₁_mul, v₁_x_sub_one, zero_add, v₁_z]
  change ¬ ((0 : ℤ) < 0 ∨ ((0 : ℤ) = 0 ∧ (0 : ℤ) < 0))
  omega

lemma ym1zR_mem_B₂_R : ym1zR ∈ B₂_R := by
  change isPosFstOrSndΓ₁ (v₃ ((yK - 1) * zK))
  rw [v₃_mul, v₃_y_sub_one, v₃_z, ← WithTop.coe_add]
  exact Or.inr ⟨rfl, by decide⟩

lemma ym1zR_not_mem_B₁_R : ym1zR ∉ B₁_R := by
  change ¬ isPosFstΓ₁ (v₃ ((yK - 1) * zK))
  rw [v₃_mul, v₃_y_sub_one, v₃_z, ← WithTop.coe_add]
  change ¬ ((0 : ℤ) < 0 + 0)
  omega

lemma xzR_ne_zero : xzR ≠ 0 := by
  intro h
  have h1 : v₁ xzR.1 = ⊤ := by rw [h]; exact v₁_zero
  have h2 : v₁ xzR.1 = (mkΓ₁ 1 0 1 : WithTop Γ₁) := by
    change v₁ (xK * zK) = _
    rw [v₁_mul, v₁_x, v₁_z, ← WithTop.coe_add]
    rfl
  rw [h2] at h1
  exact WithTop.coe_ne_top h1

lemma xm1zR_ne_zero : xm1zR ≠ 0 := by
  intro h
  have h1 : v₃ xm1zR.1 = ⊤ := by rw [h]; exact v₃_zero
  have h2 : v₃ xm1zR.1 = (mkΓ₁ 1 0 1 : WithTop Γ₁) := by
    change v₃ ((xK - 1) * zK) = _
    rw [v₃_mul, v₃_x_sub_one, v₃_z, ← WithTop.coe_add]
    rfl
  rw [h2] at h1
  exact WithTop.coe_ne_top h1

/-! Primality of the 6 ideals of R -/

lemma lex3P1_isPrime (σ : Poly ≃ₐ[ℚ] Poly) : (lex3P1 σ).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : valSubring w₁ hw₁_inj σ) ∈ lex3P1 σ := htop ▸ trivial
    change isPosFstΓ₁ (valK w₁ hw₁_inj σ 1) at h1
    rw [valK_one] at h1
    exact lt_irrefl (0 : ℤ) h1
  · intro a b hab
    change isPosFstΓ₁ (valK w₁ hw₁_inj σ (a.1 * b.1)) at hab
    rw [valK_mul] at hab
    cases ha : valK w₁ hw₁_inj σ a.1 with
    | top => left; change isPosFstΓ₁ _; rw [ha]; trivial
    | coe ga =>
      cases hb : valK w₁ hw₁_inj σ b.1 with
      | top => right; change isPosFstΓ₁ _; rw [hb]; trivial
      | coe gb =>
        rw [ha, hb, ← WithTop.coe_add] at hab
        have ha_ge : (0 : Γ₁) ≤ ga := WithTop.coe_le_coe.mp (by rw [← ha]; exact a.2)
        have hb_ge : (0 : Γ₁) ≤ gb := WithTop.coe_le_coe.mp (by rw [← hb]; exact b.2)
        rw [Γ₁_nonneg_iff] at ha_ge hb_ge
        have ha0 : 0 ≤ (ofLex ga).1 := by rcases ha_ge with h | ⟨h, _⟩ <;> omega
        have hb0 : 0 ≤ (ofLex gb).1 := by rcases hb_ge with h | ⟨h, _⟩ <;> omega
        have hsum : 0 < (ofLex ga).1 + (ofLex gb).1 := hab
        by_cases h1 : 0 < (ofLex ga).1
        · left; change isPosFstΓ₁ _; rw [ha]; exact h1
        · right; change isPosFstΓ₁ _; rw [hb]; change 0 < (ofLex gb).1; omega

lemma lex3P2_isPrime (σ : Poly ≃ₐ[ℚ] Poly) : (lex3P2 σ).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : valSubring w₁ hw₁_inj σ) ∈ lex3P2 σ := htop ▸ trivial
    change isPosFstOrSndΓ₁ (valK w₁ hw₁_inj σ 1) at h1
    rw [valK_one] at h1
    rcases h1 with h | ⟨_, h⟩ <;> exact lt_irrefl (0 : ℤ) h
  · intro a b hab
    change isPosFstOrSndΓ₁ (valK w₁ hw₁_inj σ (a.1 * b.1)) at hab
    rw [valK_mul] at hab
    cases ha : valK w₁ hw₁_inj σ a.1 with
    | top => left; change isPosFstOrSndΓ₁ _; rw [ha]; trivial
    | coe ga =>
      cases hb : valK w₁ hw₁_inj σ b.1 with
      | top => right; change isPosFstOrSndΓ₁ _; rw [hb]; trivial
      | coe gb =>
        rw [ha, hb, ← WithTop.coe_add] at hab
        have ha_ge : (0 : Γ₁) ≤ ga := WithTop.coe_le_coe.mp (by rw [← ha]; exact a.2)
        have hb_ge : (0 : Γ₁) ≤ gb := WithTop.coe_le_coe.mp (by rw [← hb]; exact b.2)
        rw [Γ₁_nonneg_iff] at ha_ge hb_ge
        rcases ha_ge with ha1 | ⟨ha1, ha23⟩
        · left; change isPosFstOrSndΓ₁ _; rw [ha]; exact Or.inl ha1
        · rcases hb_ge with hb1 | ⟨hb1, hb23⟩
          · right; change isPosFstOrSndΓ₁ _; rw [hb]; exact Or.inl hb1
          · rcases ha23 with ha2 | ⟨ha2, _⟩
            · left; change isPosFstOrSndΓ₁ _; rw [ha]; exact Or.inr ⟨ha1, ha2⟩
            · rcases hb23 with hb2 | ⟨hb2, _⟩
              · right; change isPosFstOrSndΓ₁ _; rw [hb]; exact Or.inr ⟨hb1, hb2⟩
              · exfalso
                rcases hab with h1 | ⟨_, h2⟩
                · change 0 < (ofLex ga).1 + (ofLex gb).1 at h1; omega
                · change 0 < (ofLex (ofLex ga).2).1 + (ofLex (ofLex gb).2).1 at h2; omega

lemma A_R_isPrime : A_R.IsPrime := ((lex3P1_isPrime σ₁).comap DtoV₁).comap RtoD
lemma A'_R_isPrime : A'_R.IsPrime := ((lex3P2_isPrime σ₁).comap DtoV₁).comap RtoD
lemma B₁_R_isPrime : B₁_R.IsPrime := ((lex3P1_isPrime σ₃).comap DtoV₃).comap RtoD
lemma B₂_R_isPrime : B₂_R.IsPrime := ((lex3P2_isPrime σ₃).comap DtoV₃).comap RtoD
lemma J_R_isPrime : J_R.IsPrime := J_R_isMaximal.isPrime
lemma bot_R_isPrime : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot

noncomputable def pBotR : PrimeSpectrum R := ⟨⊥, bot_R_isPrime⟩
noncomputable def pAR : PrimeSpectrum R := ⟨A_R, A_R_isPrime⟩
noncomputable def pA'R : PrimeSpectrum R := ⟨A'_R, A'_R_isPrime⟩
noncomputable def pB1R : PrimeSpectrum R := ⟨B₁_R, B₁_R_isPrime⟩
noncomputable def pB2R : PrimeSpectrum R := ⟨B₂_R, B₂_R_isPrime⟩
noncomputable def pJR : PrimeSpectrum R := ⟨J_R, J_R_isPrime⟩

noncomputable def rkR (p : PrimeSpectrum R) : ℕ := by
  classical
  exact if p = pBotR then 0
    else if p = pAR ∨ p = pB1R then 1
    else if p = pA'R ∨ p = pB2R then 2
    else 3

lemma p_R_cases (p : PrimeSpectrum R) :
    p = pBotR ∨ p = pAR ∨ p = pA'R ∨ p = pB1R ∨ p = pB2R ∨ p = pJR := by
  rcases R_prime_cases p.asIdeal p.isPrime with h | h | h | h | h | h
  · exact Or.inl (PrimeSpectrum.ext h)
  · exact Or.inr (Or.inl (PrimeSpectrum.ext h))
  · exact Or.inr (Or.inr (Or.inl (PrimeSpectrum.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (PrimeSpectrum.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (PrimeSpectrum.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (PrimeSpectrum.ext h)))))

lemma pBotR_lt_pAR : pBotR < pAR :=
  lt_of_le_of_ne bot_le fun h => xzR_ne_zero (Ideal.mem_bot.mp (by
    have h' : A_R = ⊥ := (congrArg PrimeSpectrum.asIdeal h).symm
    rw [← h']; exact xzR_mem_A_R))

lemma pAR_lt_pA'R : pAR < pA'R :=
  lt_of_le_of_ne A_R_le_A'_R fun h => yzR_not_mem_A_R (by
    have h' : A_R = A'_R := congrArg PrimeSpectrum.asIdeal h
    rw [h']; exact yzR_mem_A'_R)

lemma pA'R_lt_pJR : pA'R < pJR :=
  lt_of_le_of_ne A'_R_le_J_R fun h => zR_not_mem_A'_R (by
    have h' : A'_R = J_R := congrArg PrimeSpectrum.asIdeal h
    rw [h']; exact zR_mem_J_R)

lemma pBotR_lt_pB1R : pBotR < pB1R :=
  lt_of_le_of_ne bot_le fun h => xm1zR_ne_zero (Ideal.mem_bot.mp (by
    have h' : B₁_R = ⊥ := (congrArg PrimeSpectrum.asIdeal h).symm
    rw [← h']; exact xm1zR_mem_B₁_R))

lemma pB1R_lt_pB2R : pB1R < pB2R :=
  lt_of_le_of_ne B₁_R_le_B₂_R fun h => ym1zR_not_mem_B₁_R (by
    have h' : B₁_R = B₂_R := congrArg PrimeSpectrum.asIdeal h
    rw [h']; exact ym1zR_mem_B₂_R)

lemma pB2R_lt_pJR : pB2R < pJR :=
  lt_of_le_of_ne B₂_R_le_J_R fun h => zR_not_mem_B₂_R (by
    have h' : B₂_R = J_R := congrArg PrimeSpectrum.asIdeal h
    rw [h']; exact zR_mem_J_R)

lemma not_pAR_le_pB2R : ¬ (pAR ≤ pB2R) := fun h => xzR_not_mem_B₂_R (h xzR_mem_A_R)
lemma not_pB1R_le_pA'R : ¬ (pB1R ≤ pA'R) := fun h => xm1zR_not_mem_A'_R (h xm1zR_mem_B₁_R)

lemma rkR_pBotR : rkR pBotR = 0 := by classical simp [rkR]
lemma rkR_pAR : rkR pAR = 1 := by
  classical
  have h1 : pAR ≠ pBotR := ne_of_gt pBotR_lt_pAR
  simp [rkR, h1]
lemma rkR_pB1R : rkR pB1R = 1 := by
  classical
  have h1 : pB1R ≠ pBotR := ne_of_gt pBotR_lt_pB1R
  simp [rkR, h1]
lemma rkR_pA'R : rkR pA'R = 2 := by
  classical
  have h1 : pA'R ≠ pBotR := ne_of_gt (lt_trans pBotR_lt_pAR pAR_lt_pA'R)
  have h2 : pA'R ≠ pAR := ne_of_gt pAR_lt_pA'R
  have h3 : pA'R ≠ pB1R := fun h => not_pB1R_le_pA'R (le_of_eq h.symm)
  simp [rkR, h1, h2, h3]
lemma rkR_pB2R : rkR pB2R = 2 := by
  classical
  have h1 : pB2R ≠ pBotR := ne_of_gt (lt_trans pBotR_lt_pB1R pB1R_lt_pB2R)
  have h2 : pB2R ≠ pAR := fun h => not_pAR_le_pB2R (le_of_eq h.symm)
  have h3 : pB2R ≠ pB1R := ne_of_gt pB1R_lt_pB2R
  simp [rkR, h1, h2, h3]
lemma rkR_pJR : rkR pJR = 3 := by
  classical
  have h1 : pJR ≠ pBotR := ne_of_gt (lt_trans (lt_trans pBotR_lt_pAR pAR_lt_pA'R) pA'R_lt_pJR)
  have h2 : pJR ≠ pAR := ne_of_gt (lt_trans pAR_lt_pA'R pA'R_lt_pJR)
  have h3 : pJR ≠ pB1R := ne_of_gt (lt_trans pB1R_lt_pB2R pB2R_lt_pJR)
  have h4 : pJR ≠ pA'R := ne_of_gt pA'R_lt_pJR
  have h5 : pJR ≠ pB2R := ne_of_gt pB2R_lt_pJR
  simp [rkR, h1, h2, h3, h4, h5]

lemma rkR_lt_of_lt {p q : PrimeSpectrum R} (h : p < q) : rkR p < rkR q := by
  rcases p_R_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases p_R_cases q with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [rkR_pBotR, rkR_pAR, rkR_pA'R, rkR_pB1R, rkR_pB2R, rkR_pJR]
  all_goals try omega
  all_goals exfalso
  · exact lt_irrefl _ h
  · exact not_lt_of_ge bot_le h
  · exact lt_irrefl _ h
  · exact not_pAR_le_pB2R (le_trans h.le B₁_R_le_B₂_R)
  · exact not_lt_of_ge bot_le h
  · exact not_lt_of_ge A_R_le_A'_R h
  · exact lt_irrefl _ h
  · exact not_pAR_le_pB2R (le_trans A_R_le_A'_R (le_trans h.le B₁_R_le_B₂_R))
  · exact not_pAR_le_pB2R (le_trans A_R_le_A'_R h.le)
  · exact not_lt_of_ge bot_le h
  · exact not_pB1R_le_pA'R (le_trans h.le A_R_le_A'_R)
  · exact lt_irrefl _ h
  · exact not_lt_of_ge bot_le h
  · exact not_pB1R_le_pA'R (le_trans B₁_R_le_B₂_R (le_trans h.le A_R_le_A'_R))
  · exact not_pB1R_le_pA'R (le_trans B₁_R_le_B₂_R h.le)
  · exact not_lt_of_ge B₁_R_le_B₂_R h
  · exact lt_irrefl _ h
  · exact not_lt_of_ge bot_le h
  · exact not_lt_of_ge (le_trans A_R_le_A'_R A'_R_le_J_R) h
  · exact not_lt_of_ge A'_R_le_J_R h
  · exact not_lt_of_ge (le_trans B₁_R_le_B₂_R B₂_R_le_J_R) h
  · exact not_lt_of_ge B₂_R_le_J_R h
  · exact lt_irrefl _ h

lemma rkR_covBy {p q : PrimeSpectrum R} (h : p ⋖ q) : rkR q = rkR p + 1 := by
  have hlt := rkR_lt_of_lt h.1
  rcases p_R_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases p_R_cases q with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [rkR_pBotR, rkR_pAR, rkR_pA'R, rkR_pB1R, rkR_pB2R, rkR_pJR] at hlt ⊢
  all_goals try omega
  · exfalso; exact h.2 pBotR_lt_pAR pAR_lt_pA'R
  · exfalso; exact h.2 pBotR_lt_pB1R pB1R_lt_pB2R
  · exfalso; exact h.2 pBotR_lt_pAR (lt_trans pAR_lt_pA'R pA'R_lt_pJR)
  · exfalso; exact h.2 pAR_lt_pA'R pA'R_lt_pJR
  · exfalso; exact h.2 pB1R_lt_pB2R pB2R_lt_pJR

lemma rkR_le_of_le {p q : PrimeSpectrum R} (h : p ≤ q) : rkR p ≤ rkR q := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (rkR_lt_of_lt hlt)

lemma R_catenary : IsCatenary R := by
  intro p q hpq
  refine ⟨rkR q - rkR p, ?_, ?_⟩
  · intro c hh hl
    have hstep : ∀ k : ℕ, (hk : k ≤ c.length) → rkR (c 0) + k ≤ rkR (c ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k ≤ c.length := Nat.le_of_succ_le hk
        have hlt : c ⟨k, Nat.lt_succ_of_le hk'⟩ < c ⟨k + 1, Nat.lt_succ_of_le hk⟩ :=
          c.strictMono (by simp)
        have hrk : rkR (c ⟨k, Nat.lt_succ_of_le hk'⟩) < rkR (c ⟨k + 1, Nat.lt_succ_of_le hk⟩) :=
          rkR_lt_of_lt hlt
        have := ih hk'
        omega
    have h := hstep c.length le_rfl
    have h0 : c 0 = p := hh
    have hlast : c ⟨c.length, Nat.lt_succ_self c.length⟩ = q := hl
    rw [h0, hlast] at h
    omega
  · intro c hh hl hsat
    have hstep : ∀ k : ℕ, (hk : k ≤ c.length) → rkR (c ⟨k, Nat.lt_succ_of_le hk⟩) = rkR (c 0) + k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k ≤ c.length := Nat.le_of_succ_le hk
        have hcov : c ⟨k, Nat.lt_succ_of_le hk'⟩ ⋖ c ⟨k + 1, Nat.lt_succ_of_le hk⟩ :=
          hsat ⟨k, hk⟩
        have hrk := rkR_covBy hcov
        rw [hrk, ih hk']
        omega
    have h := hstep c.length le_rfl
    have h0 : c 0 = p := hh
    have hlast : c ⟨c.length, Nat.lt_succ_self c.length⟩ = q := hl
    rw [h0, hlast] at h
    have hrkle := rkR_le_of_le hpq
    omega

/-! ### Section 8: The ring B = ℚ + (n₂ ∩ n₃), R' = B[y⁻¹], and epimorphism R →+* R' -/

noncomputable def B : Subring K where
  carrier := {u : K | 0 ≤ v₁ u ∧ ∃ c : ℚ, 0 < v₂ (u - (c : K)) ∧ 0 < v₃ (u - (c : K))}
  mul_mem' := by
    rintro u v ⟨hu1, c₁, h12, h13⟩ ⟨hv1, c₂, h22, h23⟩
    exact ⟨by rw [v₁_mul]; exact add_nonneg hu1 hv1,
      c₁ * c₂,
      mul_sub_pos w₂ hw₂_inj σ₂ h12 h22,
      mul_sub_pos w₁ hw₁_inj σ₃ h13 h23⟩
  one_mem' := ⟨by rw [v₁_one],
    1, by simp [v₂_zero], by simp [v₃_zero]⟩
  add_mem' := by
    rintro u v ⟨hu1, c₁, h12, h13⟩ ⟨hv1, c₂, h22, h23⟩
    refine ⟨le_trans (le_min hu1 hv1) (valK_add w₁ hw₁_inj σ₁ _ _), c₁ + c₂, ?_, ?_⟩
    · have h : u + v - ((c₁ + c₂ : ℚ) : K) = (u - c₁) + (v - c₂) := by push_cast; ring
      rw [h]; exact lt_of_lt_of_le (lt_min h12 h22) (valK_add w₂ hw₂_inj σ₂ _ _)
    · have h : u + v - ((c₁ + c₂ : ℚ) : K) = (u - c₁) + (v - c₂) := by push_cast; ring
      rw [h]; exact lt_of_lt_of_le (lt_min h13 h23) (valK_add w₁ hw₁_inj σ₃ _ _)
  zero_mem' := ⟨by rw [v₁_zero]; exact le_top,
    0, by simp [v₂_zero], by simp [v₃_zero]⟩
  neg_mem' := by
    rintro u ⟨hu1, c, h2, h3⟩
    refine ⟨by rw [v₁_neg]; exact hu1, -c, ?_, ?_⟩
    · have h : -u - ((-c : ℚ) : K) = -(u - c) := by push_cast; ring
      rw [h, v₂_neg]; exact h2
    · have h : -u - ((-c : ℚ) : K) = -(u - c) := by push_cast; ring
      rw [h, v₃_neg]; exact h3

lemma B_le_D : B ≤ D := by
  rintro u ⟨hu1, c, h2, h3⟩
  rw [mem_D_iff]
  exact ⟨hu1, nonneg_of_sub_rat_pos w₂ hw₂_inj σ₂ h2, nonneg_of_sub_rat_pos w₁ hw₁_inj σ₃ h3⟩

lemma R_le_B : R ≤ B := by
  intro u hu
  have huD := R_le_D hu
  rw [mem_D_iff] at huD
  rcases hu with ⟨c, _, h2, h3⟩
  exact ⟨huD.1, c, h2, h3⟩

lemma yK_mem_B : yK ∈ B := by
  refine ⟨?_, 1, ?_, ?_⟩
  · rw [v₁_y]
    exact WithTop.coe_le_coe.mpr (le_of_lt (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩)))
  · rw [Rat.cast_one, v₂_y_sub_one]
    exact WithTop.coe_lt_coe.mpr (Γ₂_pos_iff _ |>.mpr (Or.inr ⟨rfl, by change (0 : ℝ) < 1; norm_num⟩))
  · rw [Rat.cast_one, v₃_y_sub_one]
    exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩))

noncomputable def R' : Subring K where
  carrier := {u : K | ∃ k : ℕ, yK ^ k * u ∈ B}
  mul_mem' := by
    rintro u v ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    have heq : yK ^ (k₁ + k₂) * (u * v) = (yK ^ k₁ * u) * (yK ^ k₂ * v) := by
      rw [pow_add]; ring
    rw [heq]
    exact B.mul_mem h₁ h₂
  one_mem' := ⟨0, by simp [B.one_mem]⟩
  add_mem' := by
    rintro u v ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    have heq : yK ^ (k₁ + k₂) * (u + v) = yK ^ k₂ * (yK ^ k₁ * u) + yK ^ k₁ * (yK ^ k₂ * v) := by
      rw [pow_add]; ring
    rw [heq]
    exact B.add_mem (B.mul_mem (B.pow_mem yK_mem_B k₂) h₁) (B.mul_mem (B.pow_mem yK_mem_B k₁) h₂)
  zero_mem' := ⟨0, by simp [B.zero_mem]⟩
  neg_mem' := by
    rintro u ⟨k, h⟩
    refine ⟨k, ?_⟩
    rw [mul_neg]
    exact B.neg_mem h

lemma B_le_R' : B ≤ R' := fun _ hu => ⟨0, by simpa using hu⟩
lemma R_le_R' : R ≤ R' := le_trans R_le_B B_le_R'

noncomputable def f : R →+* R' := Subring.inclusion R_le_R'

lemma yK_ne_zero : yK ≠ 0 := by
  intro h
  have h1 := v₁_y
  rw [h, v₁_zero] at h1
  exact WithTop.top_ne_coe h1

lemma yK_mem_R' : yK ∈ R' := B_le_R' yK_mem_B
lemma yK_inv_mem_R' : yK⁻¹ ∈ R' := ⟨1, by simp [mul_inv_cancel₀ yK_ne_zero, B.one_mem]⟩

lemma y_mul_y_sub_one_mem_R : yK * (yK - 1) ∈ R := by
  apply mem_R_of_pos
  · rw [v₁_mul, v₁_y, v₁_y_sub_one, add_zero]
    exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩))
  · rw [v₂_mul, v₂_y, zero_add, v₂_y_sub_one]
    exact WithTop.coe_lt_coe.mpr (Γ₂_pos_iff _ |>.mpr (Or.inr ⟨rfl, by change (0 : ℝ) < 1; norm_num⟩))
  · rw [v₃_mul, v₃_y, zero_add, v₃_y_sub_one]
    exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩))

lemma y_sq_mul_y_sub_one_mem_R : yK ^ 2 * (yK - 1) ∈ R := by
  apply mem_R_of_pos
  · rw [v₁_mul, v₁_pow, v₁_y, v₁_y_sub_one, add_zero, ← WithTop.coe_nsmul]
    exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩))
  · rw [v₂_mul, v₂_pow, v₂_y, smul_zero, zero_add, v₂_y_sub_one]
    exact WithTop.coe_lt_coe.mpr (Γ₂_pos_iff _ |>.mpr (Or.inr ⟨rfl, by change (0 : ℝ) < 1; norm_num⟩))
  · rw [v₃_mul, v₃_pow, v₃_y, smul_zero, zero_add, v₃_y_sub_one]
    exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩))

lemma f_epi : IsCommRingEpi f := by
  intro T _ g₁ g₂ hcomp
  let yR' : R' := ⟨yK, yK_mem_R'⟩
  let yiR' : R' := ⟨yK⁻¹, yK_inv_mem_R'⟩
  have hy_inv : yR' * yiR' = 1 := Subtype.ext (mul_inv_cancel₀ yK_ne_zero)
  let t₁ : T := g₁ yR'
  let t₂ : T := g₂ yR'
  let u₁ : T := g₁ yiR'
  let u₂ : T := g₂ yiR'
  have htu₁ : t₁ * u₁ = 1 := by
    change g₁ yR' * g₁ yiR' = 1
    rw [← map_mul, hy_inv, map_one]
  have htu₂ : t₂ * u₂ = 1 := by
    change g₂ yR' * g₂ yiR' = 1
    rw [← map_mul, hy_inv, map_one]
  have hag : ∀ r : R, g₁ (f r) = g₂ (f r) := fun r => congrArg (fun h => h r) hcomp
  have heq1 : t₁ * (t₁ - 1) = t₂ * (t₂ - 1) := by
    have h := hag ⟨yK * (yK - 1), y_mul_y_sub_one_mem_R⟩
    have hf : f ⟨yK * (yK - 1), y_mul_y_sub_one_mem_R⟩ = yR' * (yR' - 1) := Subtype.ext rfl
    rw [hf] at h
    simpa [t₁, t₂, map_mul, map_sub, map_one] using h
  have heq2 : t₁ ^ 2 * (t₁ - 1) = t₂ ^ 2 * (t₂ - 1) := by
    have h := hag ⟨yK ^ 2 * (yK - 1), y_sq_mul_y_sub_one_mem_R⟩
    have hf : f ⟨yK ^ 2 * (yK - 1), y_sq_mul_y_sub_one_mem_R⟩ = yR' ^ 2 * (yR' - 1) := Subtype.ext rfl
    rw [hf] at h
    simpa [t₁, t₂, map_mul, map_pow, map_sub, map_one] using h
  have ht_eq : t₁ = t₂ := by
    have hA : (t₁ - t₂) * (t₁ * (t₁ - 1)) = 0 := by
      calc (t₁ - t₂) * (t₁ * (t₁ - 1))
          = t₁ ^ 2 * (t₁ - 1) - t₂ * (t₁ * (t₁ - 1)) := by ring
        _ = t₂ ^ 2 * (t₂ - 1) - t₂ * (t₂ * (t₂ - 1)) := by rw [heq2, heq1]
        _ = 0 := by ring
    have hB : (t₁ - t₂) * (t₁ - 1) = 0 := by
      calc (t₁ - t₂) * (t₁ - 1)
          = (t₁ - t₂) * (t₁ - 1) * (t₁ * u₁) := by rw [htu₁, mul_one]
        _ = ((t₁ - t₂) * (t₁ * (t₁ - 1))) * u₁ := by ring
        _ = 0 := by rw [hA, zero_mul]
    have hC : (t₁ - t₂) * (t₁ + t₂ - 1) = 0 := by
      calc (t₁ - t₂) * (t₁ + t₂ - 1)
          = t₁ * (t₁ - 1) - t₂ * (t₂ - 1) := by ring
        _ = 0 := sub_eq_zero.mpr heq1
    have hD : (t₁ - t₂) * t₂ = 0 := by
      calc (t₁ - t₂) * t₂
          = (t₁ - t₂) * (t₁ + t₂ - 1) - (t₁ - t₂) * (t₁ - 1) := by ring
        _ = 0 := by rw [hC, hB, sub_self]
    have hE : t₁ - t₂ = 0 := by
      calc t₁ - t₂ = (t₁ - t₂) * (t₂ * u₂) := by rw [htu₂, mul_one]
        _ = ((t₁ - t₂) * t₂) * u₂ := by ring
        _ = 0 := by rw [hD, zero_mul]
    exact sub_eq_zero.mp hE
  have hag_B : ∀ b : B, g₁ ⟨b.1, B_le_R' b.2⟩ = g₂ ⟨b.1, B_le_R' b.2⟩ := by
    intro b
    rcases b.2 with ⟨hb1, c₂, hb2, hb3⟩
    rcases exists_rat_valK_gt w₁ hw₁_inj σ₁ hb1 with ⟨c₁, hc1⟩
    let b' : K := b.1 - (c₁ : K) - ((c₂ - c₁ : ℚ) : K) * yK
    have hb'_R : b' ∈ R := by
      apply mem_R_of_pos
      · have h1 : b' = (b.1 - c₁) + -(((c₂ - c₁ : ℚ) : K) * yK) := by simp [b', sub_eq_add_neg]
        rw [h1]
        have hypos : 0 < v₁ (-(((c₂ - c₁ : ℚ) : K) * yK)) := by
          rw [v₁_neg]
          by_cases hc : c₂ - c₁ = 0
          · rw [hc]; simp [v₁_zero]
          · rw [v₁_mul, v₁_rat hc, zero_add, v₁_y]
            exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩))
        exact lt_of_lt_of_le (lt_min hc1 hypos) (valK_add w₁ hw₁_inj σ₁ _ _)
      · have h2 : b' = (b.1 - c₂) + -(((c₂ - c₁ : ℚ) : K) * (yK - 1)) := by
          simp [b']; ring
        rw [h2]
        have hypos : 0 < v₂ (-(((c₂ - c₁ : ℚ) : K) * (yK - 1))) := by
          rw [v₂_neg]
          by_cases hc : c₂ - c₁ = 0
          · rw [hc]; simp [v₂_zero]
          · rw [v₂_mul, v₂_rat hc, zero_add, v₂_y_sub_one]
            exact WithTop.coe_lt_coe.mpr (Γ₂_pos_iff _ |>.mpr (Or.inr ⟨rfl, by change (0 : ℝ) < 1; norm_num⟩))
        exact lt_of_lt_of_le (lt_min hb2 hypos) (valK_add w₂ hw₂_inj σ₂ _ _)
      · have h3 : b' = (b.1 - c₂) + -(((c₂ - c₁ : ℚ) : K) * (yK - 1)) := by
          simp [b']; ring
        rw [h3]
        have hypos : 0 < v₃ (-(((c₂ - c₁ : ℚ) : K) * (yK - 1))) := by
          rw [v₃_neg]
          by_cases hc : c₂ - c₁ = 0
          · rw [hc]; simp [v₃_zero]
          · rw [v₃_mul, v₃_rat hc, zero_add, v₃_y_sub_one]
            exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩))
        exact lt_of_lt_of_le (lt_min hb3 hypos) (valK_add w₁ hw₁_inj σ₃ _ _)
    have hdecomp : (⟨b.1, B_le_R' b.2⟩ : R') =
        f ⟨b', hb'_R⟩ + f ⟨(c₁ : K), rat_mem_R c₁⟩ +
          f ⟨((c₂ - c₁ : ℚ) : K), rat_mem_R (c₂ - c₁)⟩ * yR' := by
      apply Subtype.ext
      change b.1 = b' + (c₁ : K) + ((c₂ - c₁ : ℚ) : K) * yK
      simp only [b']
      ring
    rw [hdecomp]
    simp only [map_add, map_mul]
    rw [hag ⟨b', hb'_R⟩, hag ⟨(c₁ : K), rat_mem_R c₁⟩,
      hag ⟨((c₂ - c₁ : ℚ) : K), rat_mem_R (c₂ - c₁)⟩]
    change _ + _ * t₁ = _ + _ * t₂
    rw [ht_eq]
  ext u
  rcases u.2 with ⟨k, hk⟩
  let b : B := ⟨yK ^ k * u.1, hk⟩
  have hmul : yR' ^ k * u = ⟨b.1, B_le_R' b.2⟩ := Subtype.ext (by simp [yR', b])
  have h1 : g₁ (yR' ^ k) * g₁ u = g₂ (yR' ^ k) * g₂ u := by
    rw [← map_mul, ← map_mul, hmul, hag_B b]
  rw [map_pow, map_pow] at h1
  change t₁ ^ k * g₁ u = t₂ ^ k * g₂ u at h1
  rw [ht_eq] at h1
  calc g₁ u = (t₂ * u₂) ^ k * g₁ u := by rw [htu₂, one_pow, one_mul]
    _ = u₂ ^ k * (t₂ ^ k * g₁ u) := by rw [mul_pow]; ring
    _ = u₂ ^ k * (t₂ ^ k * g₂ u) := by rw [h1]
    _ = (t₂ * u₂) ^ k * g₂ u := by rw [mul_pow]; ring
    _ = g₂ u := by rw [htu₂, one_pow, one_mul]

/-! ### Section 9: Spectrum of R' and non-catenarity of R' -/

noncomputable def BtoD : B →+* D := Subring.inclusion B_le_D
noncomputable def BtoR' : B →+* R' := Subring.inclusion B_le_R'

noncomputable def I_B : Ideal B := (n₂ ⊓ n₃).comap BtoD
noncomputable def A_B : Ideal B := A_D.comap BtoD
noncomputable def B₁_B : Ideal B := B₁_D.comap BtoD
noncomputable def B₂_B : Ideal B := B₂_D.comap BtoD

lemma mem_I_B_iff (b : B) : b ∈ I_B ↔ 0 < v₂ b.1 ∧ 0 < v₃ b.1 := by
  simp only [I_B, Ideal.mem_comap, Ideal.mem_inf]
  rfl

lemma rat_mem_B (c : ℚ) : (c : K) ∈ B := R_le_B (rat_mem_R c)

lemma mem_B_of_pos {u : K} (h1 : 0 ≤ v₁ u) (h2 : 0 < v₂ u) (h3 : 0 < v₃ u) : u ∈ B :=
  ⟨h1, 0, by simpa using h2, by simpa using h3⟩

lemma I_B_isMaximal : I_B.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have h : 0 < v₂ 1 := ((mem_I_B_iff 1).mp h1).1
    rw [v₂_one] at h
    exact lt_irrefl _ h
  · intro I x hII hxI_B hxI
    rcases x.2 with ⟨hx1, c, h2, h3⟩
    have hc0 : c ≠ 0 := by
      intro h
      subst h
      apply hxI_B
      rw [mem_I_B_iff]
      exact ⟨by simpa using h2, by simpa using h3⟩
    have hxm1 : 0 ≤ v₁ (x.1 - (c : K)) := by
      rw [sub_eq_add_neg]
      have hc : 0 ≤ v₁ (-(c : K)) := by rw [v₁_neg, v₁_rat hc0]
      exact le_trans (le_min hx1 hc) (valK_add w₁ hw₁_inj σ₁ _ _)
    let j : B := ⟨x.1 - (c : K), mem_B_of_pos hxm1 h2 h3⟩
    have hjI : j ∈ I_B := (mem_I_B_iff j).mpr ⟨h2, h3⟩
    have hcB : (⟨(c : K), rat_mem_B c⟩ : B) ∈ I := by
      have : (⟨(c : K), rat_mem_B c⟩ : B) = x - j := Subtype.ext (by simp [j])
      rw [this]
      exact I.sub_mem hxI (hII hjI)
    have h1I : (1 : B) ∈ I := by
      have : (⟨((c⁻¹ : ℚ) : K), rat_mem_B c⁻¹⟩ : B) * ⟨(c : K), rat_mem_B c⟩ = 1 :=
        Subtype.ext (by
          change ((c⁻¹ : ℚ) : K) * (c : K) = 1
          rw [Rat.cast_inv]
          exact inv_mul_cancel₀ (Rat.cast_ne_zero.mpr hc0))
      rw [← this]
      exact I.mul_mem_left _ hcB
    exact h1I

lemma B_prime_cases_of_not_mem_y (P : Ideal B) (hP : P.IsPrime)
    (hy : (⟨yK, yK_mem_B⟩ : B) ∉ P) :
    P = ⊥ ∨ P = A_B ∨ P = B₁_B ∨ P = B₂_B ∨ P = I_B := by
  by_cases hI : I_B ≤ P
  · exact Or.inr (Or.inr (Or.inr (Or.inr (I_B_isMaximal.eq_of_le hP.ne_top hI).symm)))
  · rw [SetLike.not_le_iff_exists] at hI
    rcases hI with ⟨j₀, hj₀I, hj₀P⟩
    have hj₀v := (mem_I_B_iff j₀).mp hj₀I
    have hmul_mem : ∀ d : D, j₀.1 * d.1 ∈ B := by
      intro d
      apply mem_B_of_pos
      · rw [v₁_mul]; exact add_nonneg j₀.2.1 d.2.1.1
      · rw [v₂_mul]; exact add_pos_of_pos_of_nonneg hj₀v.1 d.2.1.2
      · rw [v₃_mul]; exact add_pos_of_pos_of_nonneg hj₀v.2 d.2.2
    let Q : Ideal D :=
      { carrier := {d : D | (⟨j₀.1 * d.1, hmul_mem d⟩ : B) ∈ P}
        add_mem' := by
          intro d₁ d₂ h1 h2
          have heq : (⟨j₀.1 * (d₁ + d₂).1, hmul_mem (d₁ + d₂)⟩ : B) =
              ⟨j₀.1 * d₁.1, hmul_mem d₁⟩ + ⟨j₀.1 * d₂.1, hmul_mem d₂⟩ :=
            Subtype.ext (by simp [mul_add])
          change (⟨j₀.1 * (d₁ + d₂).1, hmul_mem (d₁ + d₂)⟩ : B) ∈ P
          rw [heq]
          exact P.add_mem h1 h2
        zero_mem' := by
          have heq : (⟨j₀.1 * (0 : D).1, hmul_mem 0⟩ : B) = 0 := Subtype.ext (by simp)
          change (⟨j₀.1 * (0 : D).1, hmul_mem 0⟩ : B) ∈ P
          rw [heq]
          exact P.zero_mem
        smul_mem' := by
          intro c d hd
          have h1 : (⟨j₀.1 * (c * d).1, hmul_mem (c * d)⟩ : B) * j₀ =
              ⟨j₀.1 * c.1, hmul_mem c⟩ * ⟨j₀.1 * d.1, hmul_mem d⟩ :=
            Subtype.ext (by simp; ring)
          have hmem : (⟨j₀.1 * (c * d).1, hmul_mem (c * d)⟩ : B) * j₀ ∈ P :=
            h1 ▸ P.mul_mem_left _ hd
          exact (hP.mem_or_mem hmem).resolve_right hj₀P }
    have hQprime : Q.IsPrime := by
      rw [Ideal.isPrime_iff]
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : D) ∈ Q := htop ▸ trivial
        have heq : (⟨j₀.1 * (1 : D).1, hmul_mem 1⟩ : B) = j₀ := Subtype.ext (by simp)
        change (⟨j₀.1 * (1 : D).1, hmul_mem 1⟩ : B) ∈ P at h1
        rw [heq] at h1
        exact hj₀P h1
      · intro d₁ d₂ hd
        have heq : (⟨j₀.1 * d₁.1, hmul_mem d₁⟩ : B) * ⟨j₀.1 * d₂.1, hmul_mem d₂⟩ =
            j₀ * ⟨j₀.1 * (d₁ * d₂).1, hmul_mem (d₁ * d₂)⟩ :=
          Subtype.ext (by simp; ring)
        have hmem : (⟨j₀.1 * d₁.1, hmul_mem d₁⟩ : B) * ⟨j₀.1 * d₂.1, hmul_mem d₂⟩ ∈ P :=
          heq ▸ P.mul_mem_left j₀ hd
        exact hP.mem_or_mem hmem
    have hcomap : Q.comap BtoD = P := by
      ext b
      constructor
      · intro hb
        have heq : (⟨j₀.1 * (BtoD b).1, hmul_mem (BtoD b)⟩ : B) = j₀ * b := Subtype.ext rfl
        rw [Ideal.mem_comap] at hb
        change (⟨j₀.1 * (BtoD b).1, hmul_mem (BtoD b)⟩ : B) ∈ P at hb
        rw [heq] at hb
        exact (hP.mem_or_mem hb).resolve_left hj₀P
      · intro hb
        have heq : (⟨j₀.1 * (BtoD b).1, hmul_mem (BtoD b)⟩ : B) = j₀ * b := Subtype.ext rfl
        rw [Ideal.mem_comap]
        change (⟨j₀.1 * (BtoD b).1, hmul_mem (BtoD b)⟩ : B) ∈ P
        rw [heq]
        exact P.mul_mem_left j₀ hb
    have hj₀Q : BtoD j₀ ∉ Q := fun h => hj₀P (by rwa [← hcomap])
    have hyQ : (⟨yK, yK_mem_D⟩ : D) ∉ Q := by
      intro h
      apply hy
      rw [← hcomap]
      exact h
    rw [← hcomap]
    rcases D_prime_cases Q hQprime with hQ | hQ | hQ | hQ | hQ | hQ | hQ | hQ
    · left
      rw [hQ]
      ext b
      simp only [Ideal.mem_comap, Ideal.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
      rfl
    · exact Or.inr (Or.inl (by rw [hQ]; rfl))
    · exfalso
      apply hyQ
      rw [hQ]
      change isPosFstOrSndΓ₁ (v₁ yK)
      rw [v₁_y]
      exact Or.inr ⟨rfl, by decide⟩
    · exfalso
      apply hyQ
      rw [hQ]
      change 0 < v₁ yK
      rw [v₁_y]
      exact WithTop.coe_lt_coe.mpr (Γ₁_pos_iff _ |>.mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩))
    · exact absurd (show BtoD j₀ ∈ n₂ from hj₀v.1) (by rwa [← hQ])
    · exact Or.inr (Or.inr (Or.inl (by rw [hQ]; rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQ]; rfl))))
    · exact absurd (show BtoD j₀ ∈ n₃ from hj₀v.2) (by rwa [← hQ])

noncomputable def extR' (Q : Ideal B) : Ideal R' where
  carrier := {u : R' | ∃ k : ℕ, ∃ b : B, b.1 = yK ^ k * u.1 ∧ b ∈ Q}
  add_mem' := by
    rintro u₁ u₂ ⟨k₁, b₁, hb₁, hb₁Q⟩ ⟨k₂, b₂, hb₂, hb₂Q⟩
    refine ⟨k₁ + k₂, (⟨yK, yK_mem_B⟩ : B) ^ k₂ * b₁ + (⟨yK, yK_mem_B⟩ : B) ^ k₁ * b₂, ?_,
      Q.add_mem (Q.mul_mem_left _ hb₁Q) (Q.mul_mem_left _ hb₂Q)⟩
    simp [hb₁, hb₂, pow_add]; ring
  zero_mem' := ⟨0, 0, by simp, Q.zero_mem⟩
  smul_mem' := by
    rintro r u ⟨k, b, hb, hbQ⟩
    rcases r.2 with ⟨m, hm⟩
    refine ⟨m + k, ⟨yK ^ m * r.1, hm⟩ * b, ?_, Q.mul_mem_left _ hbQ⟩
    simp [hb, pow_add]; ring

lemma extR'_isPrime {Q : Ideal B} (hQ : Q.IsPrime) (hy : (⟨yK, yK_mem_B⟩ : B) ∉ Q) :
    (extR' Q).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : R') ∈ extR' Q := htop ▸ trivial
    rcases h1 with ⟨k, b, hb, hbQ⟩
    have hbk : b = (⟨yK, yK_mem_B⟩ : B) ^ k := Subtype.ext (by simpa using hb)
    rw [hbk] at hbQ
    exact hy (hQ.mem_of_pow_mem k hbQ)
  · rintro u₁ u₂ ⟨k, b, hb, hbQ⟩
    rcases u₁.2 with ⟨k₁, h₁⟩
    rcases u₂.2 with ⟨k₂, h₂⟩
    let b₁ : B := ⟨yK ^ k₁ * u₁.1, h₁⟩
    let b₂ : B := ⟨yK ^ k₂ * u₂.1, h₂⟩
    have hprod : ((⟨yK, yK_mem_B⟩ : B) ^ k * b₁) * b₂ =
        (⟨yK, yK_mem_B⟩ : B) ^ (k₁ + k₂) * b := by
      apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_pow, b₁, b₂, hb, pow_add]
      ring
    have hmem : ((⟨yK, yK_mem_B⟩ : B) ^ k * b₁) * b₂ ∈ Q :=
      hprod ▸ Q.mul_mem_left _ hbQ
    rcases hQ.mem_or_mem hmem with h1 | h2
    · left
      exact ⟨k + k₁, (⟨yK, yK_mem_B⟩ : B) ^ k * b₁, by simp [b₁, pow_add, mul_assoc], h1⟩
    · right
      exact ⟨k₂, b₂, rfl, h2⟩

lemma extR'_comap_eq {P : Ideal R'} : extR' (P.comap BtoR') = P := by
  ext u
  constructor
  · rintro ⟨k, b, hb, hbP⟩
    have hmul : (⟨yK, yK_mem_R'⟩ : R') ^ k * u = BtoR' b := Subtype.ext hb.symm
    have h1 : (⟨yK⁻¹, yK_inv_mem_R'⟩ : R') ^ k * BtoR' b = u := by
      rw [← hmul, ← mul_assoc, ← mul_pow]
      have hy1 : (⟨yK⁻¹, yK_inv_mem_R'⟩ : R') * ⟨yK, yK_mem_R'⟩ = 1 :=
        Subtype.ext (inv_mul_cancel₀ yK_ne_zero)
      rw [hy1, one_pow, one_mul]
    rw [← h1]
    exact P.mul_mem_left _ hbP
  · intro huP
    rcases u.2 with ⟨k, hk⟩
    refine ⟨k, ⟨yK ^ k * u.1, hk⟩, rfl, ?_⟩
    rw [Ideal.mem_comap]
    have hmul : BtoR' ⟨yK ^ k * u.1, hk⟩ = (⟨yK, yK_mem_R'⟩ : R') ^ k * u := Subtype.ext rfl
    rw [hmul]
    exact P.mul_mem_left _ huP

lemma R'_prime_cases (P : Ideal R') (hP : P.IsPrime) :
    P = ⊥ ∨ P = extR' A_B ∨ P = extR' B₁_B ∨ P = extR' B₂_B ∨ P = extR' I_B := by
  have hy : (⟨yK, yK_mem_B⟩ : B) ∉ P.comap BtoR' := by
    intro h
    rw [Ideal.mem_comap] at h
    have h1 : (⟨yK⁻¹, yK_inv_mem_R'⟩ : R') * BtoR' ⟨yK, yK_mem_B⟩ = 1 :=
      Subtype.ext (inv_mul_cancel₀ yK_ne_zero)
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P (h1 ▸ P.mul_mem_left _ h) isUnit_one)
  have hBcases := B_prime_cases_of_not_mem_y (P.comap BtoR') (hP.comap BtoR') hy
  rw [← extR'_comap_eq (P := P)]
  rcases hBcases with h | h | h | h | h
  · left
    rw [h]
    ext u
    simp only [Ideal.mem_bot]
    constructor
    · rintro ⟨k, b, hb, hb0⟩
      rw [Ideal.mem_bot] at hb0
      rw [hb0] at hb
      have h0 : yK ^ k * u.1 = 0 := hb.symm
      exact Subtype.ext ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero k yK_ne_zero))
    · rintro rfl
      exact (extR' ⊥).zero_mem
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inr (Or.inr (Or.inl (by rw [h])))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]))))

lemma y_not_mem_A_B : (⟨yK, yK_mem_B⟩ : B) ∉ A_B := by
  change ¬ isPosFstΓ₁ (v₁ yK)
  rw [v₁_y]
  change ¬ ((0 : ℤ) < 0)
  omega

lemma y_not_mem_B₁_B : (⟨yK, yK_mem_B⟩ : B) ∉ B₁_B := by
  change ¬ isPosFstΓ₁ (v₃ yK)
  rw [v₃_y]
  change ¬ ((0 : ℤ) < 0)
  omega

lemma y_not_mem_B₂_B : (⟨yK, yK_mem_B⟩ : B) ∉ B₂_B := by
  change ¬ isPosFstOrSndΓ₁ (v₃ yK)
  rw [v₃_y]
  change ¬ ((0 : ℤ) < 0 ∨ ((0 : ℤ) = 0 ∧ (0 : ℤ) < 0))
  omega

lemma y_not_mem_I_B : (⟨yK, yK_mem_B⟩ : B) ∉ I_B := by
  intro h
  have h2 : 0 < v₂ yK := ((mem_I_B_iff _).mp h).1
  rw [v₂_y] at h2
  exact lt_irrefl _ h2

lemma A_B_isPrime : A_B.IsPrime := ((lex3P1_isPrime σ₁).comap DtoV₁).comap BtoD
lemma B₁_B_isPrime : B₁_B.IsPrime := ((lex3P1_isPrime σ₃).comap DtoV₃).comap BtoD
lemma B₂_B_isPrime : B₂_B.IsPrime := ((lex3P2_isPrime σ₃).comap DtoV₃).comap BtoD
lemma I_B_isPrime : I_B.IsPrime := I_B_isMaximal.isPrime

noncomputable def pBotR' : PrimeSpectrum R' := ⟨⊥, Ideal.isPrime_bot⟩
noncomputable def pAR' : PrimeSpectrum R' := ⟨extR' A_B, extR'_isPrime A_B_isPrime y_not_mem_A_B⟩
noncomputable def pB1R' : PrimeSpectrum R' := ⟨extR' B₁_B, extR'_isPrime B₁_B_isPrime y_not_mem_B₁_B⟩
noncomputable def pB2R' : PrimeSpectrum R' := ⟨extR' B₂_B, extR'_isPrime B₂_B_isPrime y_not_mem_B₂_B⟩
noncomputable def pIR' : PrimeSpectrum R' := ⟨extR' I_B, extR'_isPrime I_B_isPrime y_not_mem_I_B⟩

lemma p_R'_cases (p : PrimeSpectrum R') :
    p = pBotR' ∨ p = pAR' ∨ p = pB1R' ∨ p = pB2R' ∨ p = pIR' := by
  rcases R'_prime_cases p.asIdeal p.isPrime with h | h | h | h | h
  · exact Or.inl (PrimeSpectrum.ext h)
  · exact Or.inr (Or.inl (PrimeSpectrum.ext h))
  · exact Or.inr (Or.inr (Or.inl (PrimeSpectrum.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (PrimeSpectrum.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (PrimeSpectrum.ext h))))

lemma A_B_le_I_B : A_B ≤ I_B := by
  intro b hb
  have h2 : 0 < v₂ b.1 := by
    have hb2 : isPosFstΓ₂ (v₂ b.1) := (isPosFstΓ₁_iff_isPosFstΓ₂ b.1).mp hb
    cases h : v₂ b.1 with
    | top => exact WithTop.coe_lt_top 0
    | coe g =>
      rw [h] at hb2
      exact WithTop.coe_lt_coe.mpr (Γ₂_pos_iff _ |>.mpr (Or.inl hb2))
  rcases b.2 with ⟨_, c, hc2, hc3⟩
  have hc0 : c = 0 := by
    by_contra hne
    have hdiff : (c : K) = b.1 - (b.1 - c) := by ring
    have hpos : 0 < v₂ (c : K) := by
      rw [hdiff, sub_eq_add_neg]
      have hneg : 0 < v₂ (-(b.1 - c)) := by rwa [v₂_neg]
      exact lt_of_lt_of_le (lt_min h2 hneg) (valK_add w₂ hw₂_inj σ₂ _ _)
    rw [v₂_rat hne] at hpos
    exact lt_irrefl _ hpos
  subst hc0
  rw [mem_I_B_iff]
  exact ⟨by simpa using hc2, by simpa using hc3⟩

lemma B₁_B_le_B₂_B : B₁_B ≤ B₂_B := fun b hu => by
  change isPosFstΓ₁ (v₃ b.1) at hu
  change isPosFstOrSndΓ₁ (v₃ b.1)
  cases h : v₃ b.1 with
  | top => trivial
  | coe g => rw [h] at hu; exact Or.inl hu

lemma B₂_B_le_I_B : B₂_B ≤ I_B := by
  intro b hb
  have h3 : 0 < v₃ b.1 := pos_of_isPosFstOrSndΓ₁ hb
  rcases b.2 with ⟨_, c, hc2, hc3⟩
  have hc0 : c = 0 := by
    by_contra hne
    have hdiff : (c : K) = b.1 - (b.1 - c) := by ring
    have hpos : 0 < v₃ (c : K) := by
      rw [hdiff, sub_eq_add_neg]
      have hneg : 0 < v₃ (-(b.1 - c)) := by rwa [v₃_neg]
      exact lt_of_lt_of_le (lt_min h3 hneg) (valK_add w₁ hw₁_inj σ₃ _ _)
    rw [v₃_rat hne] at hpos
    exact lt_irrefl _ hpos
  subst hc0
  rw [mem_I_B_iff]
  exact ⟨by simpa using hc2, by simpa using hc3⟩

lemma extR'_mono {Q₁ Q₂ : Ideal B} (h : Q₁ ≤ Q₂) : extR' Q₁ ≤ extR' Q₂ := by
  rintro u ⟨k, b, hb, hbQ⟩
  exact ⟨k, b, hb, h hbQ⟩

lemma mem_extR'_iff_of_B {Q : Ideal B} (hQ : Q.IsPrime) (hy : (⟨yK, yK_mem_B⟩ : B) ∉ Q) (b : B) :
    BtoR' b ∈ extR' Q ↔ b ∈ Q := by
  constructor
  · rintro ⟨k, b', hb', hb'Q⟩
    have heq : b' = (⟨yK, yK_mem_B⟩ : B) ^ k * b := Subtype.ext hb'
    rw [heq] at hb'Q
    exact (hQ.mem_or_mem hb'Q).resolve_left fun hk => hy (hQ.mem_of_pow_mem k hk)
  · intro hb
    exact ⟨0, b, by simp [BtoR'], hb⟩

lemma pBotR'_lt_pAR' : pBotR' < pAR' := by
  refine lt_of_le_of_ne bot_le fun h => ?_
  have hmem : f xzR ∈ pAR'.asIdeal :=
    (mem_extR'_iff_of_B A_B_isPrime y_not_mem_A_B ⟨xzR.1, R_le_B xzR.2⟩).mpr xzR_mem_A_R
  have hbot : f xzR ∈ (⊥ : Ideal R') := by
    have h' : pAR'.asIdeal = ⊥ := (congrArg PrimeSpectrum.asIdeal h).symm
    rw [← h']; exact hmem
  rw [Ideal.mem_bot] at hbot
  exact xzR_ne_zero (Subtype.ext (by simpa [f] using congrArg Subtype.val hbot))

lemma pAR'_lt_pIR' : pAR' < pIR' := by
  refine lt_of_le_of_ne (extR'_mono A_B_le_I_B) fun h => ?_
  have hmem : f zR ∈ pIR'.asIdeal :=
    (mem_extR'_iff_of_B I_B_isPrime y_not_mem_I_B ⟨zR.1, R_le_B zR.2⟩).mpr
      ((mem_I_B_iff _).mpr ⟨zK_pos_v₂, zK_pos_v₃⟩)
  have hA : f zR ∈ pAR'.asIdeal := by
    have h' : pAR'.asIdeal = pIR'.asIdeal := congrArg PrimeSpectrum.asIdeal h
    rw [h']; exact hmem
  have hzA : (⟨zR.1, R_le_B zR.2⟩ : B) ∈ A_B :=
    (mem_extR'_iff_of_B A_B_isPrime y_not_mem_A_B ⟨zR.1, R_le_B zR.2⟩).mp hA
  exact zR_not_mem_A'_R (A_R_le_A'_R hzA)

lemma pBotR'_lt_pB1R' : pBotR' < pB1R' := by
  refine lt_of_le_of_ne bot_le fun h => ?_
  have hmem : f xm1zR ∈ pB1R'.asIdeal :=
    (mem_extR'_iff_of_B B₁_B_isPrime y_not_mem_B₁_B ⟨xm1zR.1, R_le_B xm1zR.2⟩).mpr xm1zR_mem_B₁_R
  have hbot : f xm1zR ∈ (⊥ : Ideal R') := by
    have h' : pB1R'.asIdeal = ⊥ := (congrArg PrimeSpectrum.asIdeal h).symm
    rw [← h']; exact hmem
  rw [Ideal.mem_bot] at hbot
  exact xm1zR_ne_zero (Subtype.ext (by simpa [f] using congrArg Subtype.val hbot))

lemma pB1R'_lt_pB2R' : pB1R' < pB2R' := by
  refine lt_of_le_of_ne (extR'_mono B₁_B_le_B₂_B) fun h => ?_
  have hmem : f ym1zR ∈ pB2R'.asIdeal :=
    (mem_extR'_iff_of_B B₂_B_isPrime y_not_mem_B₂_B ⟨ym1zR.1, R_le_B ym1zR.2⟩).mpr ym1zR_mem_B₂_R
  have h1 : f ym1zR ∈ pB1R'.asIdeal := by
    have h' : pB1R'.asIdeal = pB2R'.asIdeal := congrArg PrimeSpectrum.asIdeal h
    rw [h']; exact hmem
  exact ym1zR_not_mem_B₁_R
    ((mem_extR'_iff_of_B B₁_B_isPrime y_not_mem_B₁_B ⟨ym1zR.1, R_le_B ym1zR.2⟩).mp h1)

lemma pB2R'_lt_pIR' : pB2R' < pIR' := by
  refine lt_of_le_of_ne (extR'_mono B₂_B_le_I_B) fun h => ?_
  have hmem : f zR ∈ pIR'.asIdeal :=
    (mem_extR'_iff_of_B I_B_isPrime y_not_mem_I_B ⟨zR.1, R_le_B zR.2⟩).mpr
      ((mem_I_B_iff _).mpr ⟨zK_pos_v₂, zK_pos_v₃⟩)
  have h2 : f zR ∈ pB2R'.asIdeal := by
    have h' : pB2R'.asIdeal = pIR'.asIdeal := congrArg PrimeSpectrum.asIdeal h
    rw [h']; exact hmem
  exact zR_not_mem_B₂_R
    ((mem_extR'_iff_of_B B₂_B_isPrime y_not_mem_B₂_B ⟨zR.1, R_le_B zR.2⟩).mp h2)

lemma not_pAR'_le_pB2R' : ¬ (pAR' ≤ pB2R') := by
  intro h
  have hmem : f xzR ∈ pAR'.asIdeal :=
    (mem_extR'_iff_of_B A_B_isPrime y_not_mem_A_B ⟨xzR.1, R_le_B xzR.2⟩).mpr xzR_mem_A_R
  exact xzR_not_mem_B₂_R
    ((mem_extR'_iff_of_B B₂_B_isPrime y_not_mem_B₂_B ⟨xzR.1, R_le_B xzR.2⟩).mp (h hmem))

lemma not_pB1R'_le_pAR' : ¬ (pB1R' ≤ pAR') := by
  intro h
  have hmem : f xm1zR ∈ pB1R'.asIdeal :=
    (mem_extR'_iff_of_B B₁_B_isPrime y_not_mem_B₁_B ⟨xm1zR.1, R_le_B xm1zR.2⟩).mpr xm1zR_mem_B₁_R
  have hA : (⟨xm1zR.1, R_le_B xm1zR.2⟩ : B) ∈ A_B :=
    (mem_extR'_iff_of_B A_B_isPrime y_not_mem_A_B ⟨xm1zR.1, R_le_B xm1zR.2⟩).mp (h hmem)
  exact xm1zR_not_mem_A'_R (A_R_le_A'_R hA)

lemma pBotR'_covBy_pAR' : pBotR' ⋖ pAR' := by
  refine ⟨pBotR'_lt_pAR', fun q h1 h2 => ?_⟩
  rcases p_R'_cases q with rfl | rfl | rfl | rfl | rfl
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2
  · exact not_pB1R'_le_pAR' h2.le
  · exact not_pB1R'_le_pAR' (le_trans (extR'_mono B₁_B_le_B₂_B) h2.le)
  · exact not_lt_of_ge (extR'_mono A_B_le_I_B) h2

lemma pAR'_covBy_pIR' : pAR' ⋖ pIR' := by
  refine ⟨pAR'_lt_pIR', fun q h1 h2 => ?_⟩
  rcases p_R'_cases q with rfl | rfl | rfl | rfl | rfl
  · exact not_lt_of_ge bot_le h1
  · exact lt_irrefl _ h1
  · exact not_pAR'_le_pB2R' (le_trans h1.le (extR'_mono B₁_B_le_B₂_B))
  · exact not_pAR'_le_pB2R' h1.le
  · exact lt_irrefl _ h2

lemma pBotR'_covBy_pB1R' : pBotR' ⋖ pB1R' := by
  refine ⟨pBotR'_lt_pB1R', fun q h1 h2 => ?_⟩
  rcases p_R'_cases q with rfl | rfl | rfl | rfl | rfl
  · exact lt_irrefl _ h1
  · exact not_pAR'_le_pB2R' (le_trans h2.le (extR'_mono B₁_B_le_B₂_B))
  · exact lt_irrefl _ h2
  · exact not_lt_of_ge (extR'_mono B₁_B_le_B₂_B) h2
  · exact not_lt_of_ge (le_trans (extR'_mono B₁_B_le_B₂_B) (extR'_mono B₂_B_le_I_B)) h2

lemma pB1R'_covBy_pB2R' : pB1R' ⋖ pB2R' := by
  refine ⟨pB1R'_lt_pB2R', fun q h1 h2 => ?_⟩
  rcases p_R'_cases q with rfl | rfl | rfl | rfl | rfl
  · exact not_lt_of_ge bot_le h1
  · exact not_pB1R'_le_pAR' h1.le
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2
  · exact not_lt_of_ge (extR'_mono B₂_B_le_I_B) h2

lemma pB2R'_covBy_pIR' : pB2R' ⋖ pIR' := by
  refine ⟨pB2R'_lt_pIR', fun q h1 h2 => ?_⟩
  rcases p_R'_cases q with rfl | rfl | rfl | rfl | rfl
  · exact not_lt_of_ge bot_le h1
  · exact not_pB1R'_le_pAR' (le_trans (extR'_mono B₁_B_le_B₂_B) h1.le)
  · exact not_lt_of_ge (extR'_mono B₁_B_le_B₂_B) h1
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2

noncomputable def chain2 : LTSeries (PrimeSpectrum R') where
  length := 2
  toFun := ![pBotR', pAR', pIR']
  step := fun i => by
    fin_cases i
    · exact pBotR'_lt_pAR'
    · exact pAR'_lt_pIR'

noncomputable def chain3 : LTSeries (PrimeSpectrum R') where
  length := 3
  toFun := ![pBotR', pB1R', pB2R', pIR']
  step := fun i => by
    fin_cases i
    · exact pBotR'_lt_pB1R'
    · exact pB1R'_lt_pB2R'
    · exact pB2R'_lt_pIR'

lemma chain2_saturated : IsSaturated chain2 := by
  intro i
  fin_cases i
  · exact pBotR'_covBy_pAR'
  · exact pAR'_covBy_pIR'

lemma chain3_saturated : IsSaturated chain3 := by
  intro i
  fin_cases i
  · exact pBotR'_covBy_pB1R'
  · exact pB1R'_covBy_pB2R'
  · exact pB2R'_covBy_pIR'

lemma R'_not_catenary : ¬ IsCatenary R' := by
  intro hcat
  rcases hcat pBotR' pIR' bot_le with ⟨n, _, hsat⟩
  have h2 : chain2.length = n := hsat chain2 rfl rfl chain2_saturated
  have h3 : chain3.length = n := hsat chain3 rfl rfl chain3_saturated
  change 2 = n at h2
  change 3 = n at h3
  omega

end MO332659

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332659.main) := fun h =>
  MO332659.R'_not_catenary
    (h MO332659.R MO332659.R' MO332659.f MO332659.R_catenary MO332659.f_epi)
