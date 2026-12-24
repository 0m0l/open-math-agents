import OMAStatements.S_arxiv_2201_09002
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_09002.main := by
  intro ℓ hℓ ε hε C
  set f : (ZMod ℓ)[X] := X ^ 2 - Polynomial.C ε with hf
  have hdeg : f.natDegree = 2 := by rw [hf]; exact natDegree_X_pow_sub_C
  have hirr : Irreducible f := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
    intro x hx
    apply hε
    simp only [hf, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
    exact ⟨x, by rw [← hx]; ring⟩
  have : Fact (Irreducible f) := ⟨hirr⟩
  let J : Matrix (Fin 2) (Fin 2) (ZMod ℓ) := !![0, ε; 1, 0]
  have hJ : aeval J f = 0 := by
    simp only [hf, map_sub, map_pow, aeval_X, aeval_C]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, sq, Algebra.algebraMap_eq_smul_one]
  let φ : AdjoinRoot f →+* Matrix (Fin 2) (Fin 2) (ZMod ℓ) :=
    Ideal.Quotient.lift (Ideal.span {f}) (aeval J).toRingHom (by
      intro p hp
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hp
      simp [hJ])
  have hof : ∀ a : ZMod ℓ, φ (AdjoinRoot.of f a) = algebraMap (ZMod ℓ) _ a := by
    intro a
    rw [← AdjoinRoot.mk_C]
    exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_C J a)
  have hroot : φ (AdjoinRoot.root f) = J := by
    exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X J)
  have hφ : ∀ a b : ZMod ℓ,
      φ (AdjoinRoot.of f a + AdjoinRoot.of f b * AdjoinRoot.root f) = !![a, ε * b; b, a] := by
    intro a b
    rw [map_add, map_mul, hof, hof, hroot]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Algebra.algebraMap_eq_smul_one, mul_comm]
  have hrep : ∀ x : AdjoinRoot f, ∃ a b : ZMod ℓ,
      x = AdjoinRoot.of f a + AdjoinRoot.of f b * AdjoinRoot.root f := by
    intro x
    let pb := AdjoinRoot.powerBasis hirr.ne_zero
    obtain ⟨p, hp, rfl⟩ := pb.exists_eq_aeval x
    have hp1 : p.natDegree ≤ 1 := by
      have : pb.dim = 2 := by simp [pb, hdeg]
      omega
    refine ⟨p.coeff 0, p.coeff 1, ?_⟩
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hp1]
    rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
    simp only [pb, AdjoinRoot.powerBasis_gen, AdjoinRoot.algebraMap_eq]
    ring
  have hinj : Function.Injective φ := φ.injective
  have hC : C = φ '' {x | x ≠ 0} := by
    ext M
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      refine ⟨AdjoinRoot.of f a + AdjoinRoot.of f b * AdjoinRoot.root f, ?_, hφ a b⟩
      intro h0
      have := hφ a b
      rw [h0, map_zero] at this
      apply hab
      have h1 := congrFun (congrFun this 0) 0
      have h2 := congrFun (congrFun this 1) 0
      simp at h1 h2
      simp [← h1, ← h2]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, b, rfl⟩ := hrep x
      refine ⟨a, b, ?_, hφ a b⟩
      rintro hab
      simp only [Prod.mk.injEq] at hab
      apply hx
      simp [hab.1, hab.2]
  have : Module.Finite (ZMod ℓ) (AdjoinRoot f) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod ℓ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hC]
    rintro _ ⟨x, hx, rfl⟩
    exact (IsUnit.mk0 x hx).map φ
  · rw [hC]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, mul_ne_zero hx hy, map_mul φ x y⟩
  · rw [hC, Set.ncard_image_of_injective _ hinj]
    have hcard : Nat.card (AdjoinRoot f) = ℓ ^ 2 := by
      let pb := AdjoinRoot.powerBasis hirr.ne_zero
      rw [Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod]
      simp [pb, hdeg]
    have h := Set.ncard_add_ncard_compl ({0} : Set (AdjoinRoot f))
    have hs : ({0}ᶜ : Set (AdjoinRoot f)) = {x | x ≠ 0} := by ext; simp
    rw [hs, Set.ncard_singleton, hcard] at h
    omega
  · obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (AdjoinRoot f)ˣ)
    refine ⟨φ u, ?_, ?_⟩
    · rw [hC]; exact ⟨u, u.ne_zero, rfl⟩
    · rw [hC]
      rintro _ ⟨x, hx, rfl⟩
      have hmem : Units.mk0 x hx ∈ Submonoid.powers u :=
        (mem_powers_iff_mem_zpowers).2 (hu _)
      obtain ⟨k, hk⟩ := hmem
      refine ⟨k, ?_⟩
      rw [← map_pow]
      congr 1
      have := congrArg Units.val hk
      simpa using this.symm
