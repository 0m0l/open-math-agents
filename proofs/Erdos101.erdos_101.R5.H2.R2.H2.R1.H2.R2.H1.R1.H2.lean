import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
Proof of `Erdos101.erdos_101.R5.H2.R2.H2.R1.H2.R2.H1.R1.H2`:
finite intersection certificate for the unique nonlinear factor of a cubic,
via a linear-algebra Bézout bound on `polyLe k` and 1D IVT at a smooth real root.
-/

-- Credit: @longvvy

namespace Erdos101H2Proof

open EuclideanGeometry MvPolynomial

/-- Total degree of a product of nonzero multivariate polynomials over a domain. -/
private lemma totalDegree_mul_eq {σ R : Type*} [DecidableEq σ] [CommRing R] [IsDomain R]
    {p q : MvPolynomial σ R} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  apply le_antisymm (totalDegree_mul p q)
  have hhp : homogeneousComponent p.totalDegree p ≠ 0 := by
    intro h0
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup p.support
      (MvPolynomial.support_nonempty.mpr hp) (fun s => s.sum fun _ e => e)
    have hcoeff : coeff m (homogeneousComponent p.totalDegree p) = coeff m p := by
      rw [coeff_homogeneousComponent, if_pos (show Finsupp.degree m = p.totalDegree from hdeg.symm)]
    rw [h0, coeff_zero] at hcoeff
    exact (mem_support_iff.mp hm) hcoeff.symm
  have hhq : homogeneousComponent q.totalDegree q ≠ 0 := by
    intro h0
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup q.support
      (MvPolynomial.support_nonempty.mpr hq) (fun s => s.sum fun _ e => e)
    have hcoeff : coeff m (homogeneousComponent q.totalDegree q) = coeff m q := by
      rw [coeff_homogeneousComponent, if_pos (show Finsupp.degree m = q.totalDegree from hdeg.symm)]
    rw [h0, coeff_zero] at hcoeff
    exact (mem_support_iff.mp hm) hcoeff.symm
  have hprod_ne : homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q ≠ 0 :=
    mul_ne_zero hhp hhq
  have hcomp : homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
    ext s
    rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
    split_ifs with hs
    · refine Finset.sum_congr rfl fun ab hab => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
      by_cases h1 : coeff ab.1 p = 0
      · simp [h1]
      · by_cases h2 : coeff ab.2 q = 0
        · simp [h2]
        · have hle1 : Finsupp.degree ab.1 ≤ p.totalDegree :=
            le_totalDegree (mem_support_iff.mpr h1)
          have hle2 : Finsupp.degree ab.2 ≤ q.totalDegree :=
            le_totalDegree (mem_support_iff.mpr h2)
          have hsum : Finsupp.degree ab.1 + Finsupp.degree ab.2 =
              p.totalDegree + q.totalDegree := by
            rw [← map_add, hab, hs]
          rw [if_pos (by omega), if_pos (by omega)]
    · symm
      apply Finset.sum_eq_zero
      intro ab hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
      split_ifs with h1 h2
      · exfalso
        apply hs
        rw [← hab, map_add, h1, h2]
      · simp
      · simp
      · simp
  rw [← hcomp] at hprod_ne
  by_contra hlt
  push Not at hlt
  exact hprod_ne (homogeneousComponent_eq_zero _ _ hlt)

/-- Submodule of 2-variable real polynomials of total degree at most `k`. -/
private def polyLe (k : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) where
  carrier := {p | p.totalDegree ≤ k}
  zero_mem' := by simp
  add_mem' hp hq := (totalDegree_add _ _).trans (max_le hp hq)
  smul_mem' c _ hp := (totalDegree_smul_le c _).trans hp

/-- Exponent pairs `(a, b)` with `a + b ≤ k`. -/
private def triSet (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ab => ab.1 + ab.2 ≤ k)

private lemma two_mul_triSet_card (k : ℕ) : 2 * (triSet k).card = (k + 1) * (k + 2) := by
  induction k with
  | zero =>
    have : triSet 0 = {(0, 0)} := by decide
    rw [this]; norm_num
  | succ k ih =>
    have hsplit : triSet (k + 1) =
        triSet k ∪ (Finset.range (k + 2)).image (fun a => (a, k + 1 - a)) := by
      ext ⟨a, b⟩
      simp only [triSet, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨⟨ha, hb⟩, hab⟩
        by_cases hle : a + b ≤ k
        · left; exact ⟨⟨by omega, by omega⟩, hle⟩
        · right; exact ⟨a, by omega, Prod.ext rfl (by omega)⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨a', ha', heq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · cases heq; exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint (triSet k) ((Finset.range (k + 2)).image (fun a => (a, k + 1 - a))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image] at h1 h2
      rcases h2 with ⟨a', ha', heq⟩
      cases heq
      omega
    have hinj : Function.Injective (fun a : ℕ => (a, k + 1 - a)) := fun a b h =>
      congrArg Prod.fst h
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
      Finset.card_range]
    linarith

private noncomputable def pairToExp (ab : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![ab.1, ab.2]

private lemma pairToExp_apply_zero (ab : ℕ × ℕ) : pairToExp ab 0 = ab.1 := by
  simp [pairToExp]

private lemma pairToExp_apply_one (ab : ℕ × ℕ) : pairToExp ab 1 = ab.2 := by
  simp [pairToExp]

private lemma pairToExp_sum (ab : ℕ × ℕ) : (pairToExp ab).sum (fun _ e => e) = ab.1 + ab.2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two,
    pairToExp_apply_zero, pairToExp_apply_one]

private lemma pairToExp_eq_iff (ab₁ ab₂ : ℕ × ℕ) : pairToExp ab₁ = pairToExp ab₂ ↔ ab₁ = ab₂ := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp only [pairToExp_apply_zero, pairToExp_apply_one] at h0 h1
    exact Prod.ext h0 h1
  · intro h; rw [h]

private lemma exp_eq_pairToExp (s : Fin 2 →₀ ℕ) : s = pairToExp (s 0, s 1) := by
  ext i
  fin_cases i <;> simp [pairToExp]

private lemma exp_sum_eq (s : Fin 2 →₀ ℕ) : s.sum (fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

/-- Explicit linear equivalence between `polyLe k` and `triSet k → ℝ`. -/
private noncomputable def polyLeEquiv (k : ℕ) : polyLe k ≃ₗ[ℝ] (triSet k → ℝ) where
  toFun p ab := coeff (pairToExp ab.1) p.1
  map_add' p q := by ext ab; simp
  map_smul' c p := by ext ab; simp
  invFun f :=
    ⟨∑ ab : triSet k, monomial (pairToExp ab.1) (f ab), by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
      intro ab _
      refine (totalDegree_monomial_le (pairToExp ab.1) (f ab)).trans ?_
      change (pairToExp ab.1).sum (fun _ e => e) ≤ k
      rw [pairToExp_sum]
      exact (Finset.mem_filter.mp ab.2).2⟩
  left_inv p := by
    ext s
    change coeff s (∑ ab : triSet k, monomial (pairToExp ab.1) (coeff (pairToExp ab.1) p.1)) =
      coeff s p.1
    rw [coeff_sum]
    by_cases hs : (s 0, s 1) ∈ triSet k
    · rw [Finset.sum_eq_single ⟨(s 0, s 1), hs⟩]
      · rw [coeff_monomial, if_pos (exp_eq_pairToExp s).symm]
        exact congrArg (fun e => coeff e p.1) (exp_eq_pairToExp s).symm
      · intro ab _ hne
        rw [coeff_monomial, if_neg]
        intro heq
        apply hne
        apply Subtype.ext
        have : pairToExp ab.1 = pairToExp (s 0, s 1) := heq.trans (exp_eq_pairToExp s)
        exact (pairToExp_eq_iff _ _).mp this
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : coeff s p.1 = 0 := by
        by_contra hne
        have hmem : s ∈ p.1.support := mem_support_iff.mpr hne
        have hle : s 0 + s 1 ≤ k := by
          rw [← exp_sum_eq]
          exact (le_totalDegree hmem).trans p.2
        apply hs
        simp only [triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hle⟩
      rw [hzero]
      apply Finset.sum_eq_zero
      intro ab _
      rw [coeff_monomial, if_neg]
      intro heq
      apply hs
      have : ab.1 = (s 0, s 1) := (pairToExp_eq_iff _ _).mp (heq.trans (exp_eq_pairToExp s))
      rw [← this]
      exact ab.2
  right_inv f := by
    ext ab
    change coeff (pairToExp ab.1) (∑ ab' : triSet k, monomial (pairToExp ab'.1) (f ab')) = f ab
    rw [coeff_sum, Finset.sum_eq_single ab]
    · rw [coeff_monomial, if_pos rfl]
    · intro ab' _ hne
      rw [coeff_monomial, if_neg]
      intro heq
      exact hne (Subtype.ext ((pairToExp_eq_iff _ _).mp heq))
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma polyLe_finite (k : ℕ) : Module.Finite ℝ (polyLe k) :=
  Module.Finite.equiv (polyLeEquiv k).symm

private lemma polyLe_finrank (k : ℕ) : Module.finrank ℝ (polyLe k) = (triSet k).card := by
  rw [(polyLeEquiv k).finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- Linear algebra Bézout bound: an irreducible polynomial `P` and a nonzero polynomial `R`
not divisible by `P` have at most `P.totalDegree * R.totalDegree` common real zeros. -/
private theorem bezout_bound {P R : MvPolynomial (Fin 2) ℝ}
    (hP : Irreducible P) (hdvd : ¬ P ∣ R)
    (T : Finset ℝ²)
    (hT : ∀ x ∈ T, eval (fun i => x i) P = 0 ∧ eval (fun i => x i) R = 0) :
    T.card ≤ P.totalDegree * R.totalDegree := by
  set d₁ := P.totalDegree
  set d₂ := R.totalDegree
  set k := d₁ + d₂ + T.card
  have : Module.Finite ℝ (polyLe k) := polyLe_finite k
  have : Module.Finite ℝ (polyLe (k - d₁)) := polyLe_finite (k - d₁)
  have : Module.Finite ℝ (polyLe (k - d₂)) := polyLe_finite (k - d₂)
  have : Module.Finite ℝ (polyLe (k - d₁ - d₂)) := polyLe_finite (k - d₁ - d₂)
  -- Linear map Φ : polyLe (k - d₁) × polyLe (k - d₂) → polyLe k, (A, B) ↦ A*P + B*R
  let Φ : (polyLe (k - d₁) × polyLe (k - d₂)) →ₗ[ℝ] polyLe k :=
    { toFun := fun AB =>
        ⟨AB.1.1 * P + AB.2.1 * R, by
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · refine (totalDegree_mul _ _).trans ?_
            have hA : AB.1.1.totalDegree ≤ k - d₁ := AB.1.2
            change AB.1.1.totalDegree + d₁ ≤ k
            omega
          · refine (totalDegree_mul _ _).trans ?_
            have hB : AB.2.1.totalDegree ≤ k - d₂ := AB.2.2
            change AB.2.1.totalDegree + d₂ ≤ k
            omega⟩
      map_add' := fun x y => by apply Subtype.ext; dsimp; ring
      map_smul' := fun c x => by
        apply Subtype.ext
        change (c • x.1.1) * P + (c • x.2.1) * R = c • (x.1.1 * P + x.2.1 * R)
        simp [smul_add] }
  -- Surjection Ψ : polyLe (k - d₁ - d₂) → ker Φ, C ↦ (-C*R, C*P)
  let Ψ : polyLe (k - d₁ - d₂) →ₗ[ℝ] LinearMap.ker Φ :=
    { toFun := fun C =>
        ⟨(⟨-C.1 * R, by
            refine (totalDegree_mul _ _).trans ?_
            rw [totalDegree_neg]
            have hC : C.1.totalDegree ≤ k - d₁ - d₂ := C.2
            change C.1.totalDegree + d₂ ≤ k - d₁
            omega⟩,
          ⟨C.1 * P, by
            refine (totalDegree_mul _ _).trans ?_
            have hC : C.1.totalDegree ≤ k - d₁ - d₂ := C.2
            change C.1.totalDegree + d₁ ≤ k - d₂
            omega⟩),
          by
            rw [LinearMap.mem_ker]
            apply Subtype.ext
            change -C.1 * R * P + C.1 * P * R = 0
            ring⟩
      map_add' := fun x y => by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring
      map_smul' := fun c x => by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · change -(c • x.1) * R = c • (-x.1 * R)
          simp
        · change (c • x.1) * P = c • (x.1 * P)
          simp }
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, hker⟩
    rw [LinearMap.mem_ker] at hker
    have hab : A * P + B * R = 0 := congrArg Subtype.val hker
    have hPprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
    have hPdvdBR : P ∣ B * R := ⟨-A, by linear_combination hab⟩
    have hPdvdB : P ∣ B := (hPprime.dvd_or_dvd hPdvdBR).resolve_right hdvd
    rcases hPdvdB with ⟨C, rfl⟩
    have hAeq : A = -C * R := by
      have h0 : (A + C * R) * P = 0 := by linear_combination hab
      have h1 : A + C * R = 0 := (mul_eq_zero.mp h0).resolve_right hP.ne_zero
      linear_combination h1
    have hCdeg : C.totalDegree ≤ k - d₁ - d₂ := by
      by_cases hC0 : C = 0
      · simp [hC0]
      · have hdeg := totalDegree_mul_eq hP.ne_zero hC0
        have : P.totalDegree + C.totalDegree ≤ k - d₂ := hdeg ▸ hB
        omega
    refine ⟨⟨C, hCdeg⟩, ?_⟩
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · change -C * R = A; exact hAeq.symm
    · change C * P = P * C; ring
  have hker_le : Module.finrank ℝ (LinearMap.ker Φ) ≤ Module.finrank ℝ (polyLe (k - d₁ - d₂)) :=
    LinearMap.finrank_le_finrank_of_surjective hΨ_surj
  -- Evaluation map evT : polyLe k → (T → ℝ)
  let evT : polyLe k →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun f t => eval (fun i => t.1 i) f.1
      map_add' := fun f g => by ext t; simp
      map_smul' := fun c f => by ext t; simp [smul_eq_mul] }
  -- Surjectivity of evT via Lagrange interpolation
  have hevT_surj : Function.Surjective evT := by
    intro g
    let sep (s t : ℝ²) : MvPolynomial (Fin 2) ℝ :=
      if t 0 ≠ s 0 then X 0 - MvPolynomial.C (s 0) else X 1 - MvPolynomial.C (s 1)
    have hsep_deg (s t : ℝ²) : (sep s t).totalDegree ≤ 1 := by
      dsimp only [sep]
      split_ifs <;>
        exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
    have hsep_s (s t : ℝ²) : eval (fun i => s i) (sep s t) = 0 := by
      dsimp only [sep]; split_ifs <;> simp
    have hsep_t (s t : ℝ²) (hne : s ≠ t) : eval (fun i => t i) (sep s t) ≠ 0 := by
      dsimp only [sep]
      split_ifs with h0
      · simp [sub_ne_zero.mpr h0]
      · push Not at h0
        have h1 : t 1 ≠ s 1 := by
          intro h1
          apply hne
          ext i; fin_cases i
          · exact h0.symm
          · exact h1.symm
        simp [sub_ne_zero.mpr h1]
    let ind (t : T) : MvPolynomial (Fin 2) ℝ :=
      ∏ s ∈ T.erase t.1,
        MvPolynomial.C ((eval (fun i => t.1 i) (sep s t.1))⁻¹) * sep s t.1
    have hind_deg (t : T) : (ind t).totalDegree ≤ k := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ s ∈ T.erase t.1,
            (MvPolynomial.C ((eval (fun i => t.1 i) (sep s t.1))⁻¹) * sep s t.1).totalDegree
          ≤ ∑ _s ∈ T.erase t.1, 1 := by
            refine Finset.sum_le_sum fun s _ => ?_
            exact (totalDegree_mul _ _).trans (by simp [hsep_deg s t.1])
        _ = (T.erase t.1).card := by simp
        _ ≤ T.card := Finset.card_erase_le
        _ ≤ k := by omega
    have hind_self (t : T) : eval (fun i => t.1 i) (ind t) = 1 := by
      dsimp only [ind]
      rw [map_prod]
      apply Finset.prod_eq_one
      intro s hs
      have hne : s ≠ t.1 := (Finset.mem_erase.mp hs).1
      simp only [map_mul, eval_C]
      exact inv_mul_cancel₀ (hsep_t s t.1 hne)
    have hind_other (t u : T) (hne : u ≠ t) : eval (fun i => u.1 i) (ind t) = 0 := by
      dsimp only [ind]
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), u.2⟩) ?_
      simp [hsep_s u.1 t.1]
    let f : MvPolynomial (Fin 2) ℝ := ∑ t : T, MvPolynomial.C (g t) * ind t
    have hf_deg : f.totalDegree ≤ k := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
      exact (totalDegree_mul _ _).trans (by simp [hind_deg t])
    refine ⟨⟨f, hf_deg⟩, ?_⟩
    ext u
    change eval (fun i => u.1 i) (∑ t : T, MvPolynomial.C (g t) * ind t) = g u
    rw [map_sum, Finset.sum_eq_single u]
    · simp [hind_self u]
    · intro t _ hne
      simp [hind_other t u hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- range Φ ≤ ker evT
  have hrange_le : LinearMap.range Φ ≤ LinearMap.ker evT := by
    rintro _ ⟨⟨A, B⟩, rfl⟩
    rw [LinearMap.mem_ker]
    ext t
    have ht := hT t.1 t.2
    change eval (fun i => t.1 i) (A.1 * P + B.1 * R) = 0
    simp [ht.1, ht.2]
  -- Rank-nullity comparison
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 := LinearMap.finrank_range_add_finrank_ker evT
  have hrange_evT : Module.finrank ℝ (LinearMap.range evT) = T.card := by
    rw [LinearMap.range_eq_top.mpr hevT_surj, finrank_top, Module.finrank_pi, Fintype.card_coe]
  have hmono : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ (LinearMap.ker evT) :=
    Submodule.finrank_mono hrange_le
  rw [Module.finrank_prod, polyLe_finrank, polyLe_finrank] at h1
  rw [hrange_evT, polyLe_finrank] at h2
  rw [polyLe_finrank] at hker_le
  have hk := two_mul_triSet_card k
  have hk1 := two_mul_triSet_card (k - d₁)
  have hk2 := two_mul_triSet_card (k - d₂)
  have hk12 := two_mul_triSet_card (k - d₁ - d₂)
  have hbound_nat :
      T.card + (triSet (k - d₁)).card + (triSet (k - d₂)).card ≤
        (triSet k).card + (triSet (k - d₁ - d₂)).card := by omega
  have hbound_two :
      2 * T.card + (k - d₁ + 1) * (k - d₁ + 2) + (k - d₂ + 1) * (k - d₂ + 2) ≤
        (k + 1) * (k + 2) + (k - d₁ - d₂ + 1) * (k - d₁ - d₂ + 2) := by omega
  zify [show d₁ ≤ k by omega, show d₂ ≤ k by omega, show d₂ ≤ k - d₁ by omega] at hbound_two ⊢
  nlinarith

/-- Partial derivative strictly lowers the total degree of any polynomial with nonzero partial. -/
private lemma totalDegree_pderiv_lt {P : MvPolynomial (Fin 2) ℝ} {i : Fin 2}
    (hD : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup (pderiv i P).support
    (MvPolynomial.support_nonempty.mpr hD) (fun s => s.sum fun _ e => e)
  have hcoeff : coeff m (pderiv i P) ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hcoeff
  have hmem : m + Finsupp.single i 1 ∈ P.support := by
    rw [mem_support_iff]
    intro h0
    rw [h0, zero_mul] at hcoeff
    exact hcoeff rfl
  have hle : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree := le_totalDegree hmem
  have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
  have hsup : (pderiv i P).totalDegree = m.sum (fun _ e => e) := hdeg
  omega

/-- A polynomial of positive total degree over `ℝ` has at least one nonzero partial derivative. -/
private lemma exists_pderiv_ne_zero {P : MvPolynomial (Fin 2) ℝ} (hpos : 0 < P.totalDegree) :
    ∃ i : Fin 2, pderiv i P ≠ 0 := by
  by_contra hall
  push Not at hall
  have hle : P.totalDegree ≤ 0 := by
    refine Finset.sup_le fun s hs => ?_
    have hcoeff : coeff s P ≠ 0 := mem_support_iff.mp hs
    have hzero_coord (i : Fin 2) : s i = 0 := by
      by_contra hne
      have h1 : coeff (s - Finsupp.single i 1) (pderiv i P) = 0 := by rw [hall i, coeff_zero]
      rw [coeff_pderiv] at h1
      have hadd : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
        ext k
        by_cases hk : k = i
        · subst hk; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]
        · simp [hk]
      rw [hadd] at h1
      have hpos_c : (0 : ℝ) < (((s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : ℝ) + 1 := by
        positivity
      exact (mul_ne_zero hcoeff hpos_c.ne') h1
    rw [exp_sum_eq, hzero_coord 0, hzero_coord 1]
  omega

/-- Construct a point in `ℝ²` with coordinate `i` set to `v` and the other coordinate set to `u`. -/
private noncomputable def mkPt (i : Fin 2) (u v : ℝ) : ℝ² :=
  WithLp.toLp 2 (fun k : Fin 2 => if k = i then v else u)

private lemma mkPt_other (i j : Fin 2) (hne : j ≠ i) (u v : ℝ) : mkPt i u v j = u := by
  simp [mkPt, hne]

private lemma mkPt_eq (i j : Fin 2) (hne : j ≠ i) (x : ℝ²) : mkPt i (x j) (x i) = x := by
  ext k
  by_cases hk : k = i
  · subst hk; simp [mkPt]
  · have hkj : k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    subst hkj; simp [mkPt, hne]

private lemma continuous_eval_mkPt_u (P : MvPolynomial (Fin 2) ℝ) (i : Fin 2) (v : ℝ) :
    Continuous (fun u : ℝ => eval (fun k => mkPt i u v k) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, eval_X]
    refine hp.mul ?_
    by_cases hk : k = i
    · subst hk; simp [mkPt]; exact continuous_const
    · simp [mkPt, hk]; exact continuous_id

private lemma continuous_eval_mkPt_v (P : MvPolynomial (Fin 2) ℝ) (i : Fin 2) (u : ℝ) :
    Continuous (fun v : ℝ => eval (fun k => mkPt i u v k) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, eval_X]
    refine hp.mul ?_
    by_cases hk : k = i
    · subst hk; simp [mkPt]; exact continuous_id
    · simp [mkPt, hk]; exact continuous_const

private lemma hasDerivAt_eval_mkPt (P : MvPolynomial (Fin 2) ℝ) (i : Fin 2) (u v : ℝ) :
    HasDerivAt (fun t : ℝ => eval (fun k => mkPt i u t k) P)
      (eval (fun k => mkPt i u v k) (pderiv i P)) v := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [pderiv_C] using hasDerivAt_const v a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    have hX : HasDerivAt (fun t : ℝ => eval (fun r => mkPt i u t r) (X k))
        (if k = i then (1 : ℝ) else 0) v := by
      simp only [eval_X]
      by_cases hk : k = i
      · subst hk; simp [mkPt]; exact hasDerivAt_id v
      · simp [mkPt, hk]; exact hasDerivAt_const v u
    have hmul : HasDerivAt
        (fun t : ℝ => eval (fun r => mkPt i u t r) p * eval (fun r => mkPt i u t r) (X k))
        (eval (fun r => mkPt i u v r) (pderiv i p) * eval (fun r => mkPt i u v r) (X k) +
          eval (fun r => mkPt i u v r) p * (if k = i then (1 : ℝ) else 0)) v :=
      hp.mul hX
    have hfun : (fun t : ℝ => eval (fun r => mkPt i u t r) (p * X k)) =
        (fun t : ℝ => eval (fun r => mkPt i u t r) p * eval (fun r => mkPt i u t r) (X k)) := by
      funext t
      exact map_mul _ p (X k)
    have hval : eval (fun r => mkPt i u v r) (pderiv i (p * X k)) =
        eval (fun r => mkPt i u v r) (pderiv i p) * eval (fun r => mkPt i u v r) (X k) +
          eval (fun r => mkPt i u v r) p * (if k = i then (1 : ℝ) else 0) := by
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, pderiv_X]
      by_cases hk : k = i
      · subst hk; simp [Pi.single_eq_same]; ring
      · simp [hk]; ring
    rw [hfun, hval]
    exact hmul

/-- A smooth real zero of `C` (with `pderiv i C > 0`) forces infinitely many real zeros via IVT. -/
private lemma infinite_zeros_of_smooth_pos {C : MvPolynomial (Fin 2) ℝ} {x₀ : ℝ²} {i : Fin 2}
    (h0 : eval (fun k => x₀ k) C = 0)
    (hpos : 0 < eval (fun k => x₀ k) (pderiv i C)) :
    Set.Infinite {x : ℝ² | eval (fun k => x k) C = 0} := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have hji : j ≠ i := by fin_cases i <;> decide
  set u₀ := x₀ j
  set v₀ := x₀ i
  have hpt : mkPt i u₀ v₀ = x₀ := mkPt_eq i j hji x₀
  let F : ℝ → ℝ → ℝ := fun u v => eval (fun k => mkPt i u v k) C
  have hF0 : F u₀ v₀ = 0 := by dsimp only [F]; rw [hpt]; exact h0
  set d' := eval (fun k => x₀ k) (pderiv i C)
  have hderiv : HasDerivAt (F u₀) d' v₀ := by
    have h := hasDerivAt_eval_mkPt C i u₀ v₀
    rw [hpt] at h
    exact h
  -- From HasDerivAt, get ε > 0 with F u₀ (v₀ - ε) < 0 < F u₀ (v₀ + ε)
  have hslope := hderiv.tendsto_slope_zero
  rw [Metric.tendsto_nhds] at hslope
  have hball := hslope (d' / 2) (by positivity)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hball
  rcases hball with ⟨r, hr_pos, hr_sub⟩
  set ε := r / 2
  have hε_pos : 0 < ε := by positivity
  have hplus_mem : ε ∈ Metric.ball (0 : ℝ) r ∩ {(0 : ℝ)}ᶜ := by
    simp [Metric.mem_ball, hε_pos.ne', ε, abs_of_pos hr_pos]; linarith
  have hminus_mem : -ε ∈ Metric.ball (0 : ℝ) r ∩ {(0 : ℝ)}ᶜ := by
    simp [Metric.mem_ball, hε_pos.ne', ε, abs_of_pos hr_pos]; linarith
  have hplus_dist : dist (ε⁻¹ • (F u₀ (v₀ + ε) - F u₀ v₀)) d' < d' / 2 := hr_sub hplus_mem
  have hminus_dist : dist ((-ε)⁻¹ • (F u₀ (v₀ + -ε) - F u₀ v₀)) d' < d' / 2 := hr_sub hminus_mem
  rw [Real.dist_eq, smul_eq_mul, hF0, sub_zero] at hplus_dist hminus_dist
  have hF_plus : 0 < F u₀ (v₀ + ε) := by
    have hgt : d' / 2 < ε⁻¹ * F u₀ (v₀ + ε) := by linarith [(abs_lt.mp hplus_dist).1]
    have h1 : 0 < ε⁻¹ * F u₀ (v₀ + ε) := by linarith
    exact pos_of_mul_pos_right h1 (inv_nonneg.mpr hε_pos.le)
  have hF_minus : F u₀ (v₀ - ε) < 0 := by
    have hgt : d' / 2 < (-ε)⁻¹ * F u₀ (v₀ + -ε) := by linarith [(abs_lt.mp hminus_dist).1]
    have h1 : 0 < (-ε)⁻¹ * F u₀ (v₀ - ε) := by
      have : v₀ + -ε = v₀ - ε := (sub_eq_add_neg v₀ ε).symm
      rw [← this]; linarith
    have hneg : (-ε)⁻¹ < 0 := inv_neg''.mpr (neg_lt_zero.mpr hε_pos)
    nlinarith
  -- By continuity in u, there exists δ > 0 so signs persist on Ioo (u₀ - δ) (u₀ + δ)
  have hcont_minus : ContinuousAt (fun u => F u (v₀ - ε)) u₀ :=
    (continuous_eval_mkPt_u C i (v₀ - ε)).continuousAt
  have hcont_plus : ContinuousAt (fun u => F u (v₀ + ε)) u₀ :=
    (continuous_eval_mkPt_u C i (v₀ + ε)).continuousAt
  have hopen_m : {u : ℝ | F u (v₀ - ε) < 0} ∈ nhds u₀ :=
    hcont_minus.preimage_mem_nhds (isOpen_Iio.mem_nhds hF_minus)
  have hopen_p : {u : ℝ | 0 < F u (v₀ + ε)} ∈ nhds u₀ :=
    hcont_plus.preimage_mem_nhds (isOpen_Ioi.mem_nhds hF_plus)
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hopen_m hopen_p) with ⟨δ, hδ_pos, hδ_sub⟩
  -- For every u ∈ Ioo (u₀ - δ) (u₀ + δ), IVT produces v_u with F u v_u = 0
  have hex : ∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), ∃ v : ℝ, F u v = 0 := by
    intro u hu
    have hball_u : u ∈ Metric.ball u₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have ⟨hm, hp⟩ := hδ_sub hball_u
    have hivt := intermediate_value_Icc (by linarith : v₀ - ε ≤ v₀ + ε)
      (continuous_eval_mkPt_v C i u).continuousOn
    have h0_mem : (0 : ℝ) ∈ Set.Icc (F u (v₀ - ε)) (F u (v₀ + ε)) := ⟨hm.le, hp.le⟩
    rcases hivt h0_mem with ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  let g : Set.Ioo (u₀ - δ) (u₀ + δ) → ℝ² :=
    fun u => mkPt i u.1 (Classical.choose (hex u.1 u.2))
  have hg_inj : Function.Injective g := by
    intro u₁ u₂ h
    apply Subtype.ext
    have hj := congrArg (fun p : ℝ² => p j) h
    simpa [g, mkPt_other i j hji] using hj
  have hg_mem : Set.range g ⊆ {x : ℝ² | eval (fun k => x k) C = 0} := by
    rintro _ ⟨u, rfl⟩
    exact Classical.choose_spec (hex u.1 u.2)
  have hinf_Ioo : (Set.Ioo (u₀ - δ) (u₀ + δ)).Infinite := Set.Ioo_infinite (by linarith)
  have : Infinite (Set.Ioo (u₀ - δ) (u₀ + δ)) := hinf_Ioo.to_subtype
  exact (Set.infinite_range_of_injective hg_inj).mono hg_mem

private lemma infinite_zeros_of_smooth {C : MvPolynomial (Fin 2) ℝ} {x₀ : ℝ²} {i : Fin 2}
    (h0 : eval (fun k => x₀ k) C = 0)
    (hne : eval (fun k => x₀ k) (pderiv i C) ≠ 0) :
    Set.Infinite {x : ℝ² | eval (fun k => x k) C = 0} := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hinf := infinite_zeros_of_smooth_pos (C := -C) (x₀ := x₀) (i := i)
      (by simp [h0]) (by simp [map_neg]; linarith)
    refine hinf.mono ?_
    intro x hx
    change eval (fun k => x k) C = 0
    have hx' : eval (fun k => x k) (-C) = 0 := hx
    simpa [map_neg] using hx'
  · exact infinite_zeros_of_smooth_pos h0 hpos

end Erdos101H2Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R2_H1_R1.H2 := by
  open EuclideanGeometry MvPolynomial Erdos101H2Proof in
  intro d Q hQ hQdeg A hAne hAirr hAsamp
  -- Step 1: Every P ∈ A divides Q (otherwise Bézout bounds T.card ≤ 3*d ≤ d*(d+3))
  have hPdvdQ : ∀ P ∈ A, P ∣ Q := by
    intro P hP
    by_contra hndvd
    rcases hAsamp P hP with ⟨T, hTcard, hTzeros⟩
    have hPinfo := hAirr P hP
    have hbez := bezout_bound hPinfo.1 hndvd T hTzeros
    have hle : P.totalDegree * Q.totalDegree ≤ d * (d + 3) := by
      have h1 : P.totalDegree * Q.totalDegree ≤ d * 3 :=
        Nat.mul_le_mul hPinfo.2.2 hQdeg
      nlinarith
    omega
  -- Step 2: Pick C from the nonempty list A
  obtain ⟨C, hCmem⟩ : ∃ C, C ∈ A := List.exists_mem_of_ne_nil A hAne
  have hCinfo := hAirr C hCmem
  have hCdvdQ : C ∣ Q := hPdvdQ C hCmem
  have hCdeg3 : C.totalDegree ≤ 3 :=
    (totalDegree_le_of_dvd_of_isDomain hCdvdQ hQ).trans hQdeg
  -- Every P ∈ A is associated to C (otherwise P * C ∣ Q forces 4 ≤ Q.totalDegree ≤ 3)
  have hPassoc : ∀ P ∈ A, Associated P C := by
    intro P hP
    by_contra hnot
    have hPinfo := hAirr P hP
    have hCprime : Prime C := UniqueFactorizationMonoid.irreducible_iff_prime.mp hCinfo.1
    have hndvd : ¬ C ∣ P := by
      intro hd
      exact hnot (hCinfo.1.associated_of_dvd hPinfo.1 hd).symm
    rcases hPdvdQ P hP with ⟨Q₁, hQ₁⟩
    have hCdvdQ₁ : C ∣ Q₁ := by
      have : C ∣ P * Q₁ := hQ₁ ▸ hCdvdQ
      exact (hCprime.dvd_or_dvd this).resolve_left hndvd
    rcases hCdvdQ₁ with ⟨Q₂, rfl⟩
    have hPCdvdQ : P * C ∣ Q := ⟨Q₂, by rw [hQ₁]; ring⟩
    have hdeg_le : (P * C).totalDegree ≤ Q.totalDegree :=
      totalDegree_le_of_dvd_of_isDomain hPCdvdQ hQ
    have hdeg_eq : (P * C).totalDegree = P.totalDegree + C.totalDegree :=
      totalDegree_mul_eq hPinfo.1.ne_zero hCinfo.1.ne_zero
    omega
  -- Step 3: C has a smooth real zero x₀ (since C and pderiv i C have ≤ 3*2 = 6 common zeros < 10 < T.card)
  obtain ⟨i, hDi⟩ := exists_pderiv_ne_zero (show 0 < C.totalDegree by omega)
  have hDlt : (pderiv i C).totalDegree < C.totalDegree := totalDegree_pderiv_lt hDi
  have hndvdD : ¬ C ∣ pderiv i C := by
    intro hd
    have := totalDegree_le_of_dvd_of_isDomain hd hDi
    omega
  rcases hAsamp C hCmem with ⟨T, hTcard, hTzeros⟩
  let Tsing := T.filter (fun x => eval (fun k => x k) (pderiv i C) = 0)
  have hTsing_le : Tsing.card ≤ C.totalDegree * (pderiv i C).totalDegree :=
    bezout_bound hCinfo.1 hndvdD Tsing (fun x hx => by
      have hm := Finset.mem_filter.mp hx
      exact ⟨(hTzeros x hm.1).1, hm.2⟩)
  have h6lt : Tsing.card < T.card := by
    have hd2 : 2 ≤ d := le_trans hCinfo.2.1 hCinfo.2.2
    have h10 : 10 ≤ d * (d + 3) := by nlinarith
    have h6 : C.totalDegree * (pderiv i C).totalDegree ≤ 6 := by nlinarith
    omega
  have hnonempty : (T \ Tsing).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : T ⊆ Tsing := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  rcases hnonempty with ⟨x₀, hx₀⟩
  have hx₀T : x₀ ∈ T := (Finset.mem_sdiff.mp hx₀).1
  have hx₀ns : x₀ ∉ Tsing := (Finset.mem_sdiff.mp hx₀).2
  have hx₀C : eval (fun k => x₀ k) C = 0 := (hTzeros x₀ hx₀T).1
  have hx₀D : eval (fun k => x₀ k) (pderiv i C) ≠ 0 := by
    intro heq
    exact hx₀ns (Finset.mem_filter.mpr ⟨hx₀T, heq⟩)
  -- Step 4: Smooth point yields infinitely many real zeros of C, hence of every associated P ∈ A
  have hinfC : Set.Infinite {x : ℝ² | eval (fun k => x k) C = 0} :=
    infinite_zeros_of_smooth hx₀C hx₀D
  refine ⟨C, hCinfo.1, hCdeg3, ?_⟩
  intro P hP
  rcases (hPassoc P hP).symm.dvd with ⟨U, hPU⟩
  refine hinfC.mono ?_
  intro x hx
  refine ⟨?_, hx⟩
  rw [hPU, map_mul, hx, zero_mul]
