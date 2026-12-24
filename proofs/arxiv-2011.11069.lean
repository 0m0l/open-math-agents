import OMAStatements.S_arxiv_2011_11069
import Mathlib

/-!
Proof of `OMA.S_arxiv_2011_11069.main`:
1. `d = 2, 2 ≤ k ≤ n`: products of basis elements of the annihilator of `span(pts)` give
   `C(n + 2 - k, 2)` linearly independent singular quadrics, strictly exceeding `expectedDim n 2 k`.
2. `(2, 4, 5), (3, 4, 9), (4, 4, 14)`: `C(n + 2, 2) > k` yields a nonzero quadric `Q` vanishing
   on `pts`, whose square `Q²` is a nonzero singular quartic.
3. `(4, 3, 7)`: pulling back the `3 × 3` Hankel cubic determinant along `M⁻¹` yields a nonzero
   cubic singular along the entire rational normal quartic curve.
-/

namespace Arxiv201111069Aux

open OMA.S_arxiv_2011_11069 MvPolynomial

/-- Represent a linear functional `L : (Fin (n + 1) → K) →ₗ[K] K` as a degree-`1` polynomial. -/
private noncomputable def linToPoly {K : Type*} [Field K] {n : ℕ}
    (L : (Fin (n + 1) → K) →ₗ[K] K) : MvPolynomial (Fin (n + 1)) K :=
  ∑ i : Fin (n + 1), C (L (Pi.single i 1)) * X i

private lemma linToPoly_eval {K : Type*} [Field K] {n : ℕ}
    (L : (Fin (n + 1) → K) →ₗ[K] K) (p : Fin (n + 1) → K) :
    eval p (linToPoly L) = L p := by
  unfold linToPoly
  rw [map_sum]
  have hp : p = ∑ i : Fin (n + 1), p i • Pi.single i (1 : K) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [map_smul, smul_eq_mul, mul_comm]

private lemma linToPoly_homog {K : Type*} [Field K] {n : ℕ}
    (L : (Fin (n + 1) → K) →ₗ[K] K) : (linToPoly L).IsHomogeneous 1 := by
  unfold linToPoly
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  exact (isHomogeneous_X K i).C_mul _

private lemma linToPoly_pderiv_eval {K : Type*} [Field K] {n : ℕ}
    (L : (Fin (n + 1) → K) →ₗ[K] K) (i : Fin (n + 1)) (p : Fin (n + 1) → K) :
    eval p (pderiv i (linToPoly L)) = L (Pi.single i 1) := by
  unfold linToPoly
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single i]
  · simp [pderiv_X]
  · intro x _ hx; simp [pderiv_X, hx]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Number of ordered pairs `(a, b) ∈ Fin s × Fin s` with `a ≤ b` equals `Nat.choose (s + 1) 2`. -/
private lemma card_upper_pairs (s : ℕ) :
    (Finset.univ.filter (fun p : Fin s × Fin s => p.1 ≤ p.2)).card = Nat.choose (s + 1) 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    let S := Finset.univ.filter (fun p : Fin (s + 1) × Fin (s + 1) => p.1 ≤ p.2)
    let T := Finset.univ.filter (fun p : Fin s × Fin s => p.1 ≤ p.2)
    let U : Finset (Fin (s + 1) × Fin (s + 1)) :=
      Finset.image (fun p : Fin s × Fin s => (Fin.castSucc p.1, Fin.castSucc p.2)) T
    let V : Finset (Fin (s + 1) × Fin (s + 1)) :=
      Finset.image (fun a : Fin (s + 1) => (a, Fin.last s)) Finset.univ
    have hdisj : Disjoint U V := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      rcases Finset.mem_image.mp hxU with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp hxV with ⟨a, _, h⟩
      have h2 : Fin.castSucc p.2 = Fin.last s := (Prod.mk.inj h).2.symm
      exact (Fin.castSucc_lt_last p.2).ne h2
    have hunion : S = U ∪ V := by
      ext ⟨a, b⟩
      simp only [S, U, V, T, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro hab
        by_cases hb : b = Fin.last s
        · exact Or.inr ⟨a, rfl, hb.symm⟩
        · left
          obtain ⟨b', rfl⟩ := Fin.eq_castSucc_of_ne_last hb
          have ha : a ≠ Fin.last s := fun h => by
            subst h; exact not_le_of_gt (Fin.castSucc_lt_last b') hab
          obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last ha
          exact ⟨(a', b'), by simpa using hab, rfl, rfl⟩
      · rintro (⟨⟨a', b'⟩, hab', rfl, rfl⟩ | ⟨a', rfl, rfl⟩)
        · simpa using hab'
        · exact Fin.le_last _
    have hcU : U.card = T.card := by
      refine Finset.card_image_of_injective T ?_
      intro p₁ p₂ h
      exact Prod.ext (Fin.castSucc_injective s (Prod.mk.inj h).1)
        (Fin.castSucc_injective s (Prod.mk.inj h).2)
    have hcV : V.card = s + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hchoose : Nat.choose (s + 2) 2 = Nat.choose (s + 1) 2 + (s + 1) := by
      rw [Nat.choose_succ_succ (s + 1) 1, Nat.choose_one_right, add_comm]
    change S.card = Nat.choose (s + 2) 2
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcU, hcV, ih, hchoose]

/-- `homogSubmodule K n d` is finite-dimensional over `K`. -/
private lemma finite_homogSubmodule {K : Type*} [Field K] (n d : ℕ) :
    Module.Finite K (homogSubmodule K n d) := by
  classical
  let S : Finset (Fin (n + 1) →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (d + 1)).image
      (fun f => Finsupp.equivFunOnFinite.symm f)
  let G : Finset (MvPolynomial (Fin (n + 1)) K) := S.image (fun m => monomial m 1)
  have hle : homogSubmodule K n d ≤ Submodule.span K (G : Set (MvPolynomial (Fin (n + 1)) K)) := by
    intro F hF
    rw [F.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdeg : ∑ i : Fin (n + 1), m i = d := by
      have h := hF (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
    have hmS : m ∈ S := by
      refine Finset.mem_image.mpr ⟨fun i => m i, ?_, by ext i; simp⟩
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
      have : m i ≤ ∑ j : Fin (n + 1), m j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hmG : monomial m (1 : K) ∈ (G : Set _) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hmS, rfl⟩)
    rw [show monomial m (coeff m F) = coeff m F • monomial m (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmG)
  have hfinG : Module.Finite K (Submodule.span K (G : Set (MvPolynomial (Fin (n + 1)) K))) :=
    Module.Finite.span_of_finite K G.finite_toSet
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma finite_singSubmodule {K : Type*} [Field K] (n d k : ℕ)
    (pts : Fin k → Fin (n + 1) → K) :
    Module.Finite K (singSubmodule K n d k pts) := by
  have := finite_homogSubmodule (K := K) n d
  exact Module.Finite.of_injective
    (Submodule.inclusion (show singSubmodule K n d k pts ≤ homogSubmodule K n d from fun _ h => h.1))
    (Submodule.inclusion_injective _)

/-- For `n + 1` variables, `finrank K (homogSubmodule K n 2) ≥ Nat.choose (n + 2) 2`. -/
private lemma finrank_homog2_ge {K : Type*} [Field K] (n : ℕ) :
    Nat.choose (n + 2) 2 ≤ Module.finrank K (homogSubmodule K n 2) := by
  let P := { p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2 }
  let f : P → homogSubmodule K n 2 := fun p =>
    ⟨X p.1.1 * X p.1.2, (isHomogeneous_X K p.1.1).mul (isHomogeneous_X K p.1.2)⟩
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hpoly : ∑ q : P, c q • (X q.1.1 * X q.1.2 : MvPolynomial (Fin (n + 1)) K) = 0 := by
      simpa [f] using congrArg Subtype.val hc
    have hev_same : ∀ a : Fin (n + 1), c ⟨(a, a), le_refl a⟩ = 0 := by
      intro a
      have h := congrArg (eval (Pi.single a (1 : K))) hpoly
      rw [map_sum, map_zero] at h
      have hsum : ∑ q : P, eval (Pi.single a (1 : K))
          (c q • (X q.1.1 * X q.1.2 : MvPolynomial (Fin (n + 1)) K)) =
          c ⟨(a, a), le_refl a⟩ := by
        rw [Finset.sum_eq_single ⟨(a, a), le_refl a⟩]
        · simp [smul_eq_C_mul]
        · intro q _ hq
          have hne : q.1.1 ≠ a ∨ q.1.2 ≠ a := by
            by_contra hall; push Not at hall
            exact hq (Subtype.ext (Prod.ext hall.1 hall.2))
          rcases hne with h1 | h2
          · simp [smul_eq_C_mul, Pi.single_apply, h1]
          · simp [smul_eq_C_mul, Pi.single_apply, h2]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rwa [hsum] at h
    by_cases heq : p.1.1 = p.1.2
    · have : p = ⟨(p.1.1, p.1.1), le_refl _⟩ := Subtype.ext (Prod.ext rfl heq.symm)
      rw [this]; exact hev_same p.1.1
    · let a := p.1.1
      let b := p.1.2
      have hab : a ≠ b := heq
      have h := congrArg (eval (Pi.single a (1 : K) + Pi.single b (1 : K))) hpoly
      rw [map_sum, map_zero] at h
      have hsum : ∑ q : P, eval (Pi.single a (1 : K) + Pi.single b (1 : K))
          (c q • (X q.1.1 * X q.1.2 : MvPolynomial (Fin (n + 1)) K)) = c p := by
        rw [Finset.sum_eq_single p]
        · simp [smul_eq_C_mul, a, b, hab, hab.symm]
        · intro q _ hq
          by_cases h1 : q.1.1 = q.1.2
          · have : q = ⟨(q.1.1, q.1.1), le_refl _⟩ := Subtype.ext (Prod.ext rfl h1.symm)
            rw [this, hev_same q.1.1, zero_smul, map_zero]
          · have hmiss : (q.1.1 ≠ a ∧ q.1.1 ≠ b) ∨ (q.1.2 ≠ a ∧ q.1.2 ≠ b) := by
              by_contra hall; push Not at hall
              rcases eq_or_ne q.1.1 a with hq1 | hq1
              · rcases eq_or_ne q.1.2 a with hq2 | hq2
                · exact h1 (hq1.trans hq2.symm)
                · exact hq (Subtype.ext (Prod.ext hq1 (hall.2 hq2)))
              · have hq1b : q.1.1 = b := hall.1 hq1
                rcases eq_or_ne q.1.2 a with hq2 | hq2
                · have hle := q.2; rw [hq1b, hq2] at hle
                  exact hab (le_antisymm p.2 hle)
                · exact h1 (hq1b.trans (hall.2 hq2).symm)
            rcases hmiss with ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
            · simp [smul_eq_C_mul, Pi.single_apply, h1a, h1b]
            · simp [smul_eq_C_mul, Pi.single_apply, h2a, h2b]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rwa [hsum] at h
  haveI := finite_homogSubmodule (K := K) n 2
  have hle := hli.fintype_card_le_finrank
  have hcard : Fintype.card P = Nat.choose (n + 2) 2 := by
    rw [Fintype.card_subtype]
    exact card_upper_pairs (n + 1)
  rwa [hcard] at hle

private lemma dual_eval_surjective {K : Type*} [Field K] {n s : ℕ}
    (f : Fin s → (Fin (n + 1) → K) →ₗ[K] K) (hf : LinearIndependent K f) :
    Function.Surjective (LinearMap.pi f) := by
  let Φ := LinearMap.pi f
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have hlt_top : LinearMap.range Φ < ⊤ := lt_top_iff_ne_top.mpr hne
  have hq_pos : 0 < Module.finrank K ((Fin s → K) ⧸ LinearMap.range Φ) := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range Φ)
    have h2 := Submodule.finrank_lt_finrank_of_lt hlt_top
    rw [finrank_top] at h2
    omega
  let bQ := Module.finBasis K ((Fin s → K) ⧸ LinearMap.range Φ)
  let i0 : Fin (Module.finrank K ((Fin s → K) ⧸ LinearMap.range Φ)) := ⟨0, hq_pos⟩
  let ψ : (Fin s → K) →ₗ[K] K := (bQ.coord i0).comp (LinearMap.range Φ).mkQ
  have hc_zero : ∀ i : Fin s, ψ (Pi.single i 1) = 0 := by
    have hsum : ∑ i : Fin s, ψ (Pi.single i 1) • f i = 0 := LinearMap.ext fun x => by
      have hψx : ψ (Φ x) = 0 := by
        change bQ.coord i0 ((LinearMap.range Φ).mkQ (Φ x)) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self Φ x), map_zero]
      have hexp : Φ x = ∑ i : Fin s, (f i x) • Pi.single i (1 : K) := by
        ext j; simp [Φ, LinearMap.pi_apply, Pi.single_apply]
      rw [hexp, map_sum] at hψx
      rw [LinearMap.sum_apply]; simp only [LinearMap.smul_apply, smul_eq_mul]
      have hψx' : ∑ i : Fin s, f i x * ψ (Pi.single i 1) = 0 := by
        simpa [map_smul, smul_eq_mul] using hψx
      simpa [mul_comm] using hψx'
    exact Fintype.linearIndependent_iff.mp hf _ hsum
  have hψ_zero : ψ = 0 := LinearMap.ext fun y => by
    have hy : y = ∑ i : Fin s, y i • Pi.single i (1 : K) := by
      ext j; simp [Pi.single_apply]
    rw [hy, map_sum]; simp [map_smul, hc_zero]
  obtain ⟨y, hy⟩ := (Submodule.mkQ_surjective (LinearMap.range Φ)) (bQ i0)
  have h1 : ψ y = 1 := by simp [ψ, hy, bQ.coord_apply]
  rw [hψ_zero, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

private lemma quad_prod_lower_bound {K : Type*} [Field K] {n k : ℕ}
    (pts : Fin k → Fin (n + 1) → K)
    (harith : expectedDim n 2 k < (Nat.choose (n + 2 - k) 2 : ℤ))
    (s : ℕ) (hs_ge : n + 1 - k ≤ s)
    (g : Fin s → (Fin (n + 1) → K) →ₗ[K] K)
    (hg_zero : ∀ i j, g i (pts j) = 0)
    (hB_li : LinearIndependent K g) :
    expectedDim n 2 k < (Module.finrank K (singSubmodule K n 2 k pts) : ℤ) := by
  let Φ : (Fin (n + 1) → K) →ₗ[K] (Fin s → K) := LinearMap.pi g
  have hΦ_surj : Function.Surjective Φ := dual_eval_surjective g hB_li
  let P := { p : Fin s × Fin s // p.1 ≤ p.2 }
  let f : P → singSubmodule K n 2 k pts := fun p =>
    ⟨linToPoly (g p.1.1) * linToPoly (g p.1.2),
     ⟨(linToPoly_homog _).mul (linToPoly_homog _), fun j i => by
       have h1 : eval (pts j) (linToPoly (g p.1.1)) = 0 := by rw [linToPoly_eval]; exact hg_zero p.1.1 j
       have h2 : eval (pts j) (linToPoly (g p.1.2)) = 0 := by rw [linToPoly_eval]; exact hg_zero p.1.2 j
       rw [pderiv_mul, map_add, map_mul, map_mul, h1, h2]; ring⟩⟩
  have hdual : ∀ a : Fin s, ∃ v : Fin (n + 1) → K, ∀ b : Fin s, g b v = if b = a then 1 else 0 := by
    intro a
    obtain ⟨v, hv⟩ := hΦ_surj (Pi.single a 1)
    exact ⟨v, fun b => by simpa [Φ, LinearMap.pi_apply, Pi.single_apply] using congrFun hv b⟩
  choose v hv using hdual
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hpoly : ∑ q : P, c q • (linToPoly (g q.1.1) * linToPoly (g q.1.2)) = 0 := by
      simpa [f] using congrArg Subtype.val hc
    have hsame : ∀ a : Fin s, c ⟨(a, a), le_refl a⟩ = 0 := by
      intro a
      have h := congrArg (eval (v a)) hpoly
      rw [map_sum, map_zero] at h
      have hsum : ∑ q : P, eval (v a) (c q • (linToPoly (g q.1.1) * linToPoly (g q.1.2))) =
          c ⟨(a, a), le_refl a⟩ := by
        rw [Finset.sum_eq_single ⟨(a, a), le_refl a⟩]
        · simp [smul_eq_C_mul, linToPoly_eval, hv]
        · intro q _ hq
          have hne : q.1.1 ≠ a ∨ q.1.2 ≠ a := by
            by_contra hall; push Not at hall
            exact hq (Subtype.ext (Prod.ext hall.1 hall.2))
          rcases hne with h1 | h2
          · simp [smul_eq_C_mul, linToPoly_eval, hv, h1]
          · simp [smul_eq_C_mul, linToPoly_eval, hv, h2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rwa [hsum] at h
    by_cases heq : p.1.1 = p.1.2
    · have : p = ⟨(p.1.1, p.1.1), le_refl _⟩ := Subtype.ext (Prod.ext rfl heq.symm)
      rw [this]; exact hsame p.1.1
    · let a := p.1.1; let b := p.1.2
      have hab : a ≠ b := heq
      have h := congrArg (eval (v a + v b)) hpoly
      rw [map_sum, map_zero] at h
      have hsum : ∑ q : P, eval (v a + v b) (c q • (linToPoly (g q.1.1) * linToPoly (g q.1.2))) =
          c p := by
        rw [Finset.sum_eq_single p]
        · simp [smul_eq_C_mul, linToPoly_eval, map_add, hv, a, b, hab, hab.symm]
        · intro q _ hq
          by_cases h1 : q.1.1 = q.1.2
          · have : q = ⟨(q.1.1, q.1.1), le_refl _⟩ := Subtype.ext (Prod.ext rfl h1.symm)
            rw [this, hsame q.1.1, zero_smul, map_zero]
          · have hmiss : (q.1.1 ≠ a ∧ q.1.1 ≠ b) ∨ (q.1.2 ≠ a ∧ q.1.2 ≠ b) := by
              by_contra hall; push Not at hall
              rcases eq_or_ne q.1.1 a with hq1 | hq1
              · rcases eq_or_ne q.1.2 a with hq2 | hq2
                · exact h1 (hq1.trans hq2.symm)
                · exact hq (Subtype.ext (Prod.ext hq1 (hall.2 hq2)))
              · have hq1b : q.1.1 = b := hall.1 hq1
                rcases eq_or_ne q.1.2 a with hq2 | hq2
                · have hle := q.2; rw [hq1b, hq2] at hle
                  exact hab (le_antisymm p.2 hle)
                · exact h1 (hq1b.trans (hall.2 hq2).symm)
            rcases hmiss with ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
            · simp [smul_eq_C_mul, linToPoly_eval, map_add, hv, h1a, h1b]
            · simp [smul_eq_C_mul, linToPoly_eval, map_add, hv, h2a, h2b]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rwa [hsum] at h
  have hle : Nat.choose (s + 1) 2 ≤ Module.finrank K (singSubmodule K n 2 k pts) := by
    haveI := finite_singSubmodule (K := K) n 2 k pts
    have := hli.fintype_card_le_finrank
    rwa [Fintype.card_subtype, card_upper_pairs s] at this
  have hmono : Nat.choose (n + 2 - k) 2 ≤ Nat.choose (s + 1) 2 :=
    Nat.choose_le_choose 2 (by omega)
  exact lt_of_lt_of_le harith (by exact_mod_cast le_trans hmono hle)

/-- Elementary existence of `s ≥ n + 1 - k` linearly independent functionals vanishing on `k` points. -/
private lemma exists_ann_li {K : Type*} [Field K] {n : ℕ} :
    ∀ (k : ℕ) (pts : Fin k → Fin (n + 1) → K),
      ∃ (s : ℕ) (g : Fin s → (Fin (n + 1) → K) →ₗ[K] K),
        n + 1 - k ≤ s ∧ (∀ i j, g i (pts j) = 0) ∧ LinearIndependent K g
  | 0, _ => by
    refine ⟨n + 1, fun i => LinearMap.proj i, by omega, fun _ j => j.elim0, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrArg (fun L : (Fin (n + 1) → K) →ₗ[K] K => L (Pi.single i 1)) hc
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, Pi.single_apply] using h
  | k + 1, pts => by
    obtain ⟨s, g, hs, hgz, hgli⟩ := exists_ann_li k (fun j => pts (Fin.castSucc j))
    let p_last := pts (Fin.last k)
    let c : Fin s → K := fun i => g i p_last
    by_cases hall : ∀ i : Fin s, c i = 0
    · refine ⟨s, g, by omega, fun i j => ?_, hgli⟩
      refine Fin.lastCases ?_ ?_ j
      · exact hall i
      · intro j'; exact hgz i j'
    · push Not at hall
      obtain ⟨i0, hi0⟩ := hall
      let T := { i : Fin s // i ≠ i0 }
      have hcard : Fintype.card T = s - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      let e : Fin (s - 1) ≃ T := (Fintype.equivFinOfCardEq hcard).symm
      let g' : Fin (s - 1) → (Fin (n + 1) → K) →ₗ[K] K :=
        fun t => c i0 • g (e t).1 - c (e t).1 • g i0
      refine ⟨s - 1, g', by omega, fun t j => ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ j
        · change c i0 * c (e t).1 - c (e t).1 * c i0 = 0; ring
        · intro j'
          change c i0 * g (e t).1 (pts (Fin.castSucc j')) - c (e t).1 * g i0 (pts (Fin.castSucc j')) = 0
          rw [hgz _ j', hgz _ j']; ring
      · rw [Fintype.linearIndependent_iff]
        intro a ha t
        let coeff : Fin s → K := fun i =>
          if h : i = i0 then -∑ u : Fin (s - 1), a u * c (e u).1
          else a (e.symm ⟨i, h⟩) * c i0
        have hsum : ∑ i : Fin s, coeff i • g i = 0 := by
          have hsplit : ∑ i : Fin s, coeff i • g i =
              coeff i0 • g i0 + ∑ i : T, coeff i.1 • g i.1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            congr 1
            symm
            refine Finset.sum_bij (fun (i : T) _ => i.1) ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩
            · intro i₁ _ i₂ _ h; exact Subtype.ext h
            · intro i hi; exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [hsplit]
          have hsub : ∑ i : T, coeff i.1 • g i.1 =
              ∑ u : Fin (s - 1), (a u * c i0) • g (e u).1 := by
            rw [← e.sum_comp]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [coeff, (e u).2]
          rw [hsub]
          have hc0 : coeff i0 = -∑ u : Fin (s - 1), a u * c (e u).1 := by simp [coeff]
          have hneg : (-∑ u : Fin (s - 1), a u * c (e u).1) • g i0 =
              -((∑ u : Fin (s - 1), a u * c (e u).1) • g i0) := LinearMap.ext fun _ => neg_mul _ _
          rw [hc0, hneg, Finset.sum_smul]
          have hrew : ∑ u : Fin (s - 1), a u • g' u =
              (∑ u : Fin (s - 1), (a u * c i0) • g (e u).1) -
              (∑ u : Fin (s - 1), (a u * c (e u).1) • g i0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp only [g']; rw [smul_sub, smul_smul, smul_smul]
          -- keep ha
          calc -(∑ u : Fin (s - 1), (a u * c (e u).1) • g i0) +
                ∑ u : Fin (s - 1), (a u * c i0) • g (e u).1
              = (∑ u : Fin (s - 1), (a u * c i0) • g (e u).1) -
                (∑ u : Fin (s - 1), (a u * c (e u).1) • g i0) := by abel
            _ = 0 := by rw [← hrew]; exact ha
        have hzero := Fintype.linearIndependent_iff.mp hgli coeff hsum (e t).1
        have hne : (e t).1 ≠ i0 := (e t).2
        have heq_symm : e.symm ⟨(e t).1, hne⟩ = t := e.symm_apply_eq.mpr rfl
        simp only [coeff, dif_neg hne, heq_symm] at hzero
        exact (mul_eq_zero.mp hzero).resolve_right hi0

/-- Case (1): `d = 2` and `2 ≤ k ≤ n`. -/
private lemma case_d2 {K : Type*} [Field K] (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    expectedDim n 2 k < (Nat.choose (n + 2 - k) 2 : ℤ) ∧
    ∀ pts : Fin k → Fin (n + 1) → K,
      expectedDim n 2 k < (Module.finrank K (singSubmodule K n 2 k pts) : ℤ) := by
  have harith : expectedDim n 2 k < (Nat.choose (n + 2 - k) 2 : ℤ) := by
    unfold expectedDim
    apply max_lt
    · have hpos : 0 < Nat.choose (n + 2 - k) 2 := Nat.choose_pos (by omega)
      exact_mod_cast hpos
    · have h1 : 2 * Nat.choose (n + 2 - k) 2 = (n + 2 - k) * (n + 1 - k) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 2 - k)).two_dvd]
        congr 1; omega
      have h2 : 2 * Nat.choose (n + 2) 2 = (n + 2) * (n + 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 2)).two_dvd]
        rfl
      have h1Z : (2 : ℤ) * (Nat.choose (n + 2 - k) 2 : ℤ) =
          ((n : ℤ) + 2 - k) * ((n : ℤ) + 1 - k) := by
        have := congrArg (Nat.cast (R := ℤ)) h1
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
        push_cast at this; linarith
      have h2Z : (2 : ℤ) * (Nat.choose (n + 2) 2 : ℤ) =
          ((n : ℤ) + 2) * ((n : ℤ) + 1) := by
        have := congrArg (Nat.cast (R := ℤ)) h2
        push_cast at this; linarith
      have hkZ : (2 : ℤ) ≤ k := by exact_mod_cast hk
      have hpos_k : (0 : ℤ) < (k : ℤ) * ((k : ℤ) - 1) := by nlinarith
      linarith [h1Z, h2Z, hpos_k, show ((n : ℤ) + 2 - k) * ((n : ℤ) + 1 - k) -
        (((n : ℤ) + 2) * ((n : ℤ) + 1) - 2 * k * ((n : ℤ) + 1)) =
        (k : ℤ) * ((k : ℤ) - 1) by ring]
  refine ⟨harith, ?_⟩
  intro pts
  obtain ⟨s, g, hs_dim, hg_zero, hg_li⟩ := exists_ann_li k pts
  exact quad_prod_lower_bound pts harith s hs_dim g hg_zero hg_li


/-- Case (2): Double-quadric exceptions `(2, 4, 5)`, `(3, 4, 9)`, `(4, 4, 14)`. -/
private lemma case_double_quadric {K : Type*} [Field K] (n k : ℕ)
    (h : (n = 2 ∧ k = 5) ∨ (n = 3 ∧ k = 9) ∨ (n = 4 ∧ k = 14)) :
    expectedDim n 4 k = 0 ∧
    ∀ pts : Fin k → Fin (n + 1) → K,
      ∃ F ∈ singSubmodule K n 4 k pts, F ≠ 0 ∧
      expectedDim n 4 k < (Module.finrank K (singSubmodule K n 4 k pts) : ℤ) := by
  have hexp : expectedDim n 4 k = 0 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      unfold expectedDim <;> decide
  have hlt_dim : k < Nat.choose (n + 2) 2 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨hexp, ?_⟩
  intro pts
  let ev : homogSubmodule K n 2 →ₗ[K] (Fin k → K) :=
    { toFun := fun Q j => eval (pts j) Q.1
      map_add' := fun Q₁ Q₂ => by ext j; exact map_add _ _ _
      map_smul' := fun c Q => by ext j; simp [smul_eq_C_mul] }
  have hdim_lt : Module.finrank K (Fin k → K) < Module.finrank K (homogSubmodule K n 2) := by
    rw [Module.finrank_fin_fun]
    exact lt_of_lt_of_le hlt_dim (finrank_homog2_ge n)
  have hnot_inj : ¬ Function.Injective ev := fun hinj =>
    not_lt.mpr (LinearMap.finrank_le_finrank_of_injective hinj) hdim_lt
  have hker_ne : LinearMap.ker ev ≠ ⊥ := by
    intro hbot; exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨Q, hQmem, hQne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hQ0 : Q.1 ≠ 0 := fun h0 => hQne (Subtype.ext h0)
  let F : MvPolynomial (Fin (n + 1)) K := Q.1 ^ 2
  have hF_hom : F.IsHomogeneous 4 := by
    dsimp only [F]; rw [sq]; exact Q.2.mul Q.2
  have hF_sing : ∀ j : Fin k, ∀ i : Fin (n + 1), eval (pts j) (pderiv i F) = 0 := by
    intro j i
    have hj : eval (pts j) Q.1 = 0 := congrFun hQmem j
    dsimp only [F]; rw [sq, pderiv_mul, map_add, map_mul, map_mul, hj]; ring
  have hF_mem : F ∈ singSubmodule K n 4 k pts := ⟨hF_hom, hF_sing⟩
  have hF_ne : F ≠ 0 := pow_ne_zero 2 hQ0
  have hfr_pos : 0 < Module.finrank K (singSubmodule K n 4 k pts) := by
    haveI := finite_singSubmodule (K := K) n 4 k pts
    haveI : Nontrivial (singSubmodule K n 4 k pts) := ⟨⟨⟨F, hF_mem⟩, 0, fun h => hF_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  exact ⟨F, hF_mem, hF_ne, by rw [hexp]; exact_mod_cast hfr_pos⟩

/-- Case (3): `(4, 3, 7)` via the `3 × 3` Hankel cubic determinant on the rational normal quartic. -/
private lemma case_437 {K : Type*} [Field K] :
    expectedDim 4 3 7 = 0 ∧
    ∀ (M : Matrix (Fin 5) (Fin 5) K), IsUnit M.det →
    ∀ (s t : Fin 7 → K),
      let pts : Fin 7 → Fin 5 → K := fun j =>
        M.mulVec ![s j ^ 4, s j ^ 3 * t j, s j ^ 2 * t j ^ 2, s j * t j ^ 3, t j ^ 4]
      ∃ F ∈ singSubmodule K 4 3 7 pts, F ≠ 0 ∧
      expectedDim 4 3 7 < (Module.finrank K (singSubmodule K 4 3 7 pts) : ℤ) := by
  have hexp : expectedDim 4 3 7 = 0 := by unfold expectedDim; decide
  refine ⟨hexp, ?_⟩
  intro M hM s t
  dsimp only
  let pts : Fin 7 → Fin 5 → K := fun j =>
    M.mulVec ![s j ^ 4, s j ^ 3 * t j, s j ^ 2 * t j ^ 2, s j * t j ^ 3, t j ^ 4]
  let L : Fin 5 → MvPolynomial (Fin 5) K := fun a =>
    ∑ b : Fin 5, C (M⁻¹ a b) * X b
  have hL_hom : ∀ a, (L a).IsHomogeneous 1 := fun a =>
    IsHomogeneous.sum _ _ _ fun b _ => (isHomogeneous_X K b).C_mul _
  have hL_eval : ∀ (j : Fin 7) (a : Fin 5),
      eval (pts j) (L a) =
        (![s j ^ 4, s j ^ 3 * t j, s j ^ 2 * t j ^ 2, s j * t j ^ 3, t j ^ 4] : Fin 5 → K) a := by
    intro j a
    dsimp only [L, pts]
    rw [map_sum]
    have : ∑ b : Fin 5, eval (M.mulVec ![s j ^ 4, s j ^ 3 * t j, s j ^ 2 * t j ^ 2, s j * t j ^ 3, t j ^ 4])
        (C (M⁻¹ a b) * X b) =
        (M⁻¹ * M).mulVec ![s j ^ 4, s j ^ 3 * t j, s j ^ 2 * t j ^ 2, s j * t j ^ 3, t j ^ 4] a := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [this, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  let F : MvPolynomial (Fin 5) K :=
    L 0 * (L 2 * L 4 - L 3 * L 3) -
    L 1 * (L 1 * L 4 - L 3 * L 2) +
    L 2 * (L 1 * L 3 - L 2 * L 2)
  have hF_hom : F.IsHomogeneous 3 := by
    have hmul3 : ∀ a b c : Fin 5, (L a * (L b * L c)).IsHomogeneous 3 := fun a b c => by
      have h2 := (hL_hom b).mul (hL_hom c)
      exact (hL_hom a).mul h2
    have h1 := ((hL_hom 0).mul ((hL_hom 2).mul (hL_hom 4) |>.sub ((hL_hom 3).mul (hL_hom 3))))
    have h2 := ((hL_hom 1).mul ((hL_hom 1).mul (hL_hom 4) |>.sub ((hL_hom 3).mul (hL_hom 2))))
    have h3 := ((hL_hom 2).mul ((hL_hom 1).mul (hL_hom 3) |>.sub ((hL_hom 2).mul (hL_hom 2))))
    exact (h1.sub h2).add h3
  have hF_sing : ∀ j : Fin 7, ∀ i : Fin 5, eval (pts j) (pderiv i F) = 0 := by
    intro j i
    set a := s j; set b := t j
    have e0 : eval (pts j) (L 0) = a ^ 4 := by simpa using hL_eval j 0
    have e1 : eval (pts j) (L 1) = a ^ 3 * b := by simpa using hL_eval j 1
    have e2 : eval (pts j) (L 2) = a ^ 2 * b ^ 2 := by simpa using hL_eval j 2
    have e3 : eval (pts j) (L 3) = a * b ^ 3 := by simpa using hL_eval j 3
    have e4 : eval (pts j) (L 4) = b ^ 4 := by simpa using hL_eval j 4
    dsimp only [F]
    simp only [map_add, map_sub, pderiv_mul, map_mul, e0, e1, e2, e3, e4]
    ring
  have hF_ne : F ≠ 0 := by
    intro h0
    let w : Fin 5 → K := ![1, 0, 1, 0, 0]
    let p : Fin 5 → K := M.mulVec w
    have hLp : ∀ a : Fin 5, eval p (L a) = w a := by
      intro a
      dsimp only [L, p]
      rw [map_sum]
      have : ∑ b : Fin 5, eval (M.mulVec w) (C (M⁻¹ a b) * X b) = (M⁻¹ * M).mulVec w a := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      rw [this, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
    have hev := congrArg (eval p) h0
    rw [map_zero] at hev
    dsimp only [F] at hev
    simp only [map_add, map_sub, map_mul, hLp, w, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hev
    norm_num at hev
  have hF_mem : F ∈ singSubmodule K 4 3 7 pts := ⟨hF_hom, hF_sing⟩
  have hfr_pos : 0 < Module.finrank K (singSubmodule K 4 3 7 pts) := by
    haveI := finite_singSubmodule (K := K) 4 3 7 pts
    haveI : Nontrivial (singSubmodule K 4 3 7 pts) :=
      ⟨⟨⟨F, hF_mem⟩, 0, fun h => hF_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  exact ⟨F, hF_mem, hF_ne, by rw [hexp]; exact_mod_cast hfr_pos⟩

end Arxiv201111069Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11069.main :=
  fun _ _ => ⟨Arxiv201111069Aux.case_d2, Arxiv201111069Aux.case_double_quadric, Arxiv201111069Aux.case_437⟩
