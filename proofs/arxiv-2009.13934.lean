import OMAStatements.S_arxiv_2009_13934
import Mathlib

open MvPolynomial

private lemma act_neg_monomial (m : Fin 2 →₀ ℕ) (c : ℂ) :
    OMA.S_arxiv_2009_13934.act (-1) (monomial m c) =
      ((-1 : ℂ) ^ (m 0 + m 1)) • monomial m c := by
  rw [OMA.S_arxiv_2009_13934.act, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_two, Units.val_neg, Units.val_one, neg_smul, one_smul,
    algebraMap_eq, smul_eq_C_mul]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  rw [neg_pow, neg_pow, map_pow, map_neg, show (C (1 : ℂ) : OMA.S_arxiv_2009_13934.B) = 1 from map_one C, pow_add]
  ring

private lemma coeff_act_neg (p : OMA.S_arxiv_2009_13934.B) (m : Fin 2 →₀ ℕ) :
    coeff m (OMA.S_arxiv_2009_13934.act (-1) p) = (-1 : ℂ) ^ (m 0 + m 1) * coeff m p := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  simp_rw [act_neg_monomial, coeff_smul, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hm
    have hc : coeff m p = 0 := notMem_support_iff.mp hm
    simp [hc]

private lemma mem_C_iff_even_coeff (p : OMA.S_arxiv_2009_13934.B) :
    p ∈ OMA.S_arxiv_2009_13934.C ↔
      ∀ m : Fin 2 →₀ ℕ, Odd (m 0 + m 1) → coeff m p = 0 := by
  constructor
  · intro hp m hm
    have h := congr_arg (coeff m) (hp (-1))
    rw [coeff_act_neg, hm.neg_one_pow] at h
    linear_combination -h / 2
  · intro hp g
    rcases Int.units_eq_one_or g with rfl | rfl
    · have : OMA.S_arxiv_2009_13934.act 1 = AlgHom.id ℂ OMA.S_arxiv_2009_13934.B := by
        ext i; simp [OMA.S_arxiv_2009_13934.act]
      simp [this]
    · ext m
      rw [coeff_act_neg]
      rcases Nat.even_or_odd (m 0 + m 1) with he | ho
      · simp [he.neg_one_pow]
      · simp [hp m ho]

private lemma monomial_eq_two (m : Fin 2 →₀ ℕ) (c : ℂ) :
    (monomial m c : OMA.S_arxiv_2009_13934.B) =
      algebraMap ℂ OMA.S_arxiv_2009_13934.B c * (X 0 ^ m 0 * X 1 ^ m 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, algebraMap_eq]

private lemma monomial_even_mem_adjoin (m : Fin 2 →₀ ℕ) (c : ℂ) (he : Even (m 0 + m 1)) :
    (monomial m c : OMA.S_arxiv_2009_13934.B) ∈
      Algebra.adjoin ℂ
        ({X 0 ^ 2, X 0 * X 1, X 1 ^ 2} : Set OMA.S_arxiv_2009_13934.B) := by
  set S : Subalgebra ℂ OMA.S_arxiv_2009_13934.B :=
    Algebra.adjoin ℂ ({X 0 ^ 2, X 0 * X 1, X 1 ^ 2} : Set OMA.S_arxiv_2009_13934.B)
  have h0 : (X 0 ^ 2 : OMA.S_arxiv_2009_13934.B) ∈ S :=
    Algebra.subset_adjoin (by simp)
  have h01 : (X 0 * X 1 : OMA.S_arxiv_2009_13934.B) ∈ S :=
    Algebra.subset_adjoin (by simp)
  have h1 : (X 1 ^ 2 : OMA.S_arxiv_2009_13934.B) ∈ S :=
    Algebra.subset_adjoin (by simp)
  rw [monomial_eq_two]
  apply S.mul_mem (S.algebraMap_mem c)
  rcases Nat.even_or_odd (m 0) with ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨b, hb⟩ : Even (m 1) := by
      rcases he with ⟨t, ht⟩
      exact ⟨t - a, by omega⟩
    have : (X 0 ^ m 0 * X 1 ^ m 1 : OMA.S_arxiv_2009_13934.B) =
        (X 0 ^ 2) ^ a * (X 1 ^ 2) ^ b := by
      rw [← pow_mul, ← pow_mul]; congr 2 <;> omega
    rw [this]
    exact S.mul_mem (S.pow_mem h0 a) (S.pow_mem h1 b)
  · obtain ⟨b, hb⟩ : Odd (m 1) := by
      rcases he with ⟨t, ht⟩
      exact ⟨t - a - 1, by omega⟩
    have : (X 0 ^ m 0 * X 1 ^ m 1 : OMA.S_arxiv_2009_13934.B) =
        (X 0 * X 1) * (X 0 ^ 2) ^ a * (X 1 ^ 2) ^ b := by
      rw [← pow_mul, ← pow_mul, ha, hb]; ring
    rw [this]
    exact S.mul_mem (S.mul_mem h01 (S.pow_mem h0 a)) (S.pow_mem h1 b)

private lemma C_eq_adjoin :
    OMA.S_arxiv_2009_13934.C =
      Algebra.adjoin ℂ
        ({X 0 ^ 2, X 0 * X 1, X 1 ^ 2} : Set OMA.S_arxiv_2009_13934.B) := by
  apply le_antisymm
  · intro p hp
    rw [mem_C_iff_even_coeff] at hp
    rw [p.as_sum]
    apply Subalgebra.sum_mem
    intro m hm
    apply monomial_even_mem_adjoin
    rcases Nat.even_or_odd (m 0 + m 1) with he | ho
    · exact he
    · exfalso; exact (mem_support_iff.mp hm) (hp m ho)
  · refine Algebra.adjoin_le ?_
    intro p hp g
    rcases hp with rfl | rfl | rfl
    · simp only [map_pow, OMA.S_arxiv_2009_13934.act, aeval_X]
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp
    · simp only [map_mul, OMA.S_arxiv_2009_13934.act, aeval_X]
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp
    · simp only [map_pow, OMA.S_arxiv_2009_13934.act, aeval_X]
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp

private lemma C_isIntegrallyClosed : IsIntegrallyClosed OMA.S_arxiv_2009_13934.C := by
  let KC := FractionRing OMA.S_arxiv_2009_13934.C
  let KB := FractionRing OMA.S_arxiv_2009_13934.B
  have hinj : Function.Injective (algebraMap OMA.S_arxiv_2009_13934.C OMA.S_arxiv_2009_13934.B) :=
    Subtype.val_injective
  have hle : nonZeroDivisors OMA.S_arxiv_2009_13934.C ≤
      (nonZeroDivisors OMA.S_arxiv_2009_13934.B).comap
        (algebraMap OMA.S_arxiv_2009_13934.C OMA.S_arxiv_2009_13934.B) := by
    intro y hy
    exact mem_nonZeroDivisors_of_ne_zero fun h =>
      (mem_nonZeroDivisors_iff_ne_zero.mp hy) (hinj (by simpa using h))
  let φ : KC →+* KB :=
    IsLocalization.map (M := nonZeroDivisors OMA.S_arxiv_2009_13934.C)
      (T := nonZeroDivisors OMA.S_arxiv_2009_13934.B) KB
      (algebraMap OMA.S_arxiv_2009_13934.C OMA.S_arxiv_2009_13934.B) hle
  have hφ_inj : Function.Injective φ := φ.injective
  rw [isIntegrallyClosed_iff KC]
  intro x hx
  have hy : IsIntegral OMA.S_arxiv_2009_13934.B (φ x) := by
    have h1 : IsIntegral OMA.S_arxiv_2009_13934.C (φ x) := by
      rcases hx with ⟨p, hmon, hp⟩
      refine ⟨p, hmon, ?_⟩
      have hcomp : φ.comp (algebraMap OMA.S_arxiv_2009_13934.C KC) =
          (algebraMap OMA.S_arxiv_2009_13934.B KB).comp
            (algebraMap OMA.S_arxiv_2009_13934.C OMA.S_arxiv_2009_13934.B) := by
        ext c; simp [φ]
      have hmap := congr_arg φ hp
      rw [Polynomial.hom_eval₂, hcomp] at hmap
      simpa [IsScalarTower.algebraMap_eq OMA.S_arxiv_2009_13934.C
        OMA.S_arxiv_2009_13934.B KB] using hmap
    exact h1.tower_top
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy
  obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj (nonZeroDivisors OMA.S_arxiv_2009_13934.C) x
  have hmul_B : (d : OMA.S_arxiv_2009_13934.C).1 * b = c.1 := by
    apply IsFractionRing.injective OMA.S_arxiv_2009_13934.B KB
    have hmap := congr_arg φ hcd
    rw [map_mul, show φ (algebraMap OMA.S_arxiv_2009_13934.C KC d.1) =
        algebraMap OMA.S_arxiv_2009_13934.B KB d.1.1 by simp [φ],
      show φ (algebraMap OMA.S_arxiv_2009_13934.C KC c) =
        algebraMap OMA.S_arxiv_2009_13934.B KB c.1 by simp [φ],
      ← hb, ← map_mul, mul_comm] at hmap
    exact hmap
  have hb_mem : b ∈ OMA.S_arxiv_2009_13934.C := by
    intro g
    have hd_ne : (d : OMA.S_arxiv_2009_13934.C).1 ≠ 0 := by
      intro h0
      exact (mem_nonZeroDivisors_iff_ne_zero.mp d.2) (Subtype.ext h0)
    have h1 := congr_arg (OMA.S_arxiv_2009_13934.act g) hmul_B
    rw [map_mul, d.1.2 g, c.2 g, ← hmul_B] at h1
    exact mul_left_cancel₀ hd_ne h1
  refine ⟨⟨b, hb_mem⟩, ?_⟩
  apply hφ_inj
  simpa [φ, IsLocalization.map_eq] using hb

private lemma module_finite_C_B :
    Module.Finite OMA.S_arxiv_2009_13934.C OMA.S_arxiv_2009_13934.B := by
  refine ⟨⟨{1, X 0, X 1}, ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  rw [p.as_sum]
  apply Submodule.sum_mem
  intro m _
  rcases Nat.even_or_odd (m 0 + m 1) with he | ho
  · have hmC : (monomial m (p.coeff m) : OMA.S_arxiv_2009_13934.B) ∈
        OMA.S_arxiv_2009_13934.C := by
      rw [C_eq_adjoin]; exact monomial_even_mem_adjoin m (p.coeff m) he
    have : (monomial m (p.coeff m) : OMA.S_arxiv_2009_13934.B) =
        (⟨monomial m (p.coeff m), hmC⟩ : OMA.S_arxiv_2009_13934.C) • (1 : OMA.S_arxiv_2009_13934.B) := by
      simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rcases Nat.even_or_odd (m 0) with h0e | h0o
    · have hm1_pos : 1 ≤ m 1 := by
        rcases h0e with ⟨a, ha⟩; rcases ho with ⟨t, ht⟩; omega
      let m' : Fin 2 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1 - 1)
      have hm'_even : Even (m' 0 + m' 1) := by
        rcases h0e with ⟨a, ha⟩; rcases ho with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        simp [m']; omega
      have hmC : (monomial m' (p.coeff m) : OMA.S_arxiv_2009_13934.B) ∈
          OMA.S_arxiv_2009_13934.C := by
        rw [C_eq_adjoin]; exact monomial_even_mem_adjoin m' (p.coeff m) hm'_even
      have heq : (monomial m (p.coeff m) : OMA.S_arxiv_2009_13934.B) =
          (⟨monomial m' (p.coeff m), hmC⟩ : OMA.S_arxiv_2009_13934.C) •
            (X 1 : OMA.S_arxiv_2009_13934.B) := by
        change monomial m (p.coeff m) = monomial m' (p.coeff m) * X 1
        rw [monomial_eq_two, monomial_eq_two]
        have hm'0 : m' 0 = m 0 := by simp [m']
        have hm'1 : m' 1 = m 1 - 1 := by simp [m']
        rw [hm'0, hm'1, mul_assoc, mul_assoc]
        congr 2
        rw [← pow_succ, show m 1 - 1 + 1 = m 1 by omega]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have hm0_pos : 1 ≤ m 0 := by rcases h0o with ⟨a, ha⟩; omega
      let m' : Fin 2 →₀ ℕ := Finsupp.single 0 (m 0 - 1) + Finsupp.single 1 (m 1)
      have hm'_even : Even (m' 0 + m' 1) := by
        rcases ho with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        simp [m']; omega
      have hmC : (monomial m' (p.coeff m) : OMA.S_arxiv_2009_13934.B) ∈
          OMA.S_arxiv_2009_13934.C := by
        rw [C_eq_adjoin]; exact monomial_even_mem_adjoin m' (p.coeff m) hm'_even
      have heq : (monomial m (p.coeff m) : OMA.S_arxiv_2009_13934.B) =
          (⟨monomial m' (p.coeff m), hmC⟩ : OMA.S_arxiv_2009_13934.C) •
            (X 0 : OMA.S_arxiv_2009_13934.B) := by
        change monomial m (p.coeff m) = monomial m' (p.coeff m) * X 0
        rw [monomial_eq_two, monomial_eq_two]
        have hm'0 : m' 0 = m 0 - 1 := by simp [m']
        have hm'1 : m' 1 = m 1 := by simp [m']
        rw [hm'0, hm'1]
        have hpow : (X 0 : OMA.S_arxiv_2009_13934.B) ^ m 0 = X 0 ^ (m 0 - 1) * X 0 := by
          rw [← pow_succ, show m 0 - 1 + 1 = m 0 by omega]
        rw [hpow]; ring
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma not_flat_C_B :
    ¬ Module.Flat OMA.S_arxiv_2009_13934.C OMA.S_arxiv_2009_13934.B := by
  intro hflat
  have hx0sq : (X 0 ^ 2 : OMA.S_arxiv_2009_13934.B) ∈ OMA.S_arxiv_2009_13934.C := by
    rw [C_eq_adjoin]; exact Algebra.subset_adjoin (by simp)
  have hx01 : (-(X 0 * X 1) : OMA.S_arxiv_2009_13934.B) ∈ OMA.S_arxiv_2009_13934.C := by
    rw [C_eq_adjoin]
    exact Subalgebra.neg_mem _ (Algebra.subset_adjoin (by simp))
  let f : Fin 2 → OMA.S_arxiv_2009_13934.C := fun i =>
    if i = 0 then ⟨X 0 ^ 2, hx0sq⟩ else ⟨-(X 0 * X 1), hx01⟩
  let x : Fin 2 → OMA.S_arxiv_2009_13934.B := fun i =>
    if i = 0 then X 1 else X 0
  have hrel : ∑ i : Fin 2, f i • x i = 0 := by
    rw [Fin.sum_univ_two]
    change (X 0 ^ 2 : OMA.S_arxiv_2009_13934.B) * X 1 + -(X 0 * X 1) * X 0 = 0
    ring
  have htriv : Module.IsTrivialRelation f x :=
    @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero OMA.S_arxiv_2009_13934.C
      OMA.S_arxiv_2009_13934.B _ _ _ hflat (Fin 2) _ f x hrel
  obtain ⟨k, a, y, hy, ha⟩ := htriv
  have ha0_const : ∀ j : Fin k, coeff 0 (a 0 j).1 = 0 := by
    intro j
    have haj : (f 0 * a 0 j + f 1 * a 1 j).1 = 0 := by
      have := ha j
      rw [Fin.sum_univ_two] at this
      exact congr_arg Subtype.val this
    have hmul : (X 0 : OMA.S_arxiv_2009_13934.B) * (a 0 j).1 =
        X 1 * (a 1 j).1 := by
      have hx0_ne : (X 0 : OMA.S_arxiv_2009_13934.B) ≠ 0 := X_ne_zero 0
      apply mul_left_cancel₀ hx0_ne
      change X 0 ^ 2 * (a 0 j).1 + -(X 0 * X 1) * (a 1 j).1 = 0 at haj
      linear_combination haj
    have hc := congr_arg (coeff (Finsupp.single 0 1)) hmul
    rw [coeff_X_mul', coeff_X_mul'] at hc
    simpa [Finsupp.single_apply] using hc
  have ha0_x1 : ∀ j : Fin k, coeff (Finsupp.single 1 1) (a 0 j).1 = 0 := by
    intro j
    have := (mem_C_iff_even_coeff (a 0 j).1).mp (a 0 j).2 (Finsupp.single 1 1)
    exact this (by simp)
  have hcoeff := congr_arg (coeff (Finsupp.single 1 1)) (hy 0)
  change coeff (Finsupp.single 1 1) (X 1 : OMA.S_arxiv_2009_13934.B) =
    coeff (Finsupp.single 1 1) (∑ j : Fin k, (a 0 j).1 * y j) at hcoeff
  rw [coeff_sum, coeff_X] at hcoeff
  have hrhs : ∑ j : Fin k, coeff (Finsupp.single 1 1) ((a 0 j).1 * y j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_mul, Finsupp.antidiagonal_single]
    simp [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, ha0_const j, ha0_x1 j]
  rw [hrhs] at hcoeff
  simp at hcoeff

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_13934.main := by
  refine ⟨C_eq_adjoin, inferInstance, C_isIntegrallyClosed, module_finite_C_B, ?_, not_flat_C_B⟩
  have : Module.Finite OMA.S_arxiv_2009_13934.C OMA.S_arxiv_2009_13934.B := module_finite_C_B
  have : FaithfulSMul OMA.S_arxiv_2009_13934.C OMA.S_arxiv_2009_13934.B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  exact Algebra.IsIntegral.comap_surjective OMA.S_arxiv_2009_13934.C OMA.S_arxiv_2009_13934.B
