import OMAStatements.S_mo_126515
import Mathlib

-- Problem: mo-126515
-- Upstream: https://mathoverflow.net/questions/126515
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open AlgebraicGeometry CategoryTheory
namespace OMA.Aux_mo_126515
open DirectSum
universe u

lemma countSpec {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (x : A) : (spectrum ℂ x).Countable := by
  nontriviality A
  obtain ⟨p, hp, he⟩ := Algebra.IsIntegral.isIntegral (R := ℂ) x
  apply (p.roots.toFinset.finite_toSet.countable).mono
  intro c hc
  have h := Set.image_subset_iff.mp (spectrum.subset_polynomial_aeval x p) hc
  change Polynomial.aeval x p = 0 at he
  rw [he, spectrum.zero_eq] at h
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp.ne_zero).mpr h)

variable {A : ℕ → Type u} [∀ n, CommRing (A n)] [∀ n, Algebra ℂ (A n)]
    [∀ n, FiniteDimensional ℂ (A n)] {R : Type u} [CommRing R] [Algebra ℂ R]
    {f : ∀ n, A (n + 1) →ₐ[ℂ] A n} {p : ∀ n, R →ₐ[ℂ] A n}

lemma inverse (h : S_mo_126515.IsTowerLimit f p) (x : R) :
    ∃ (c : ℂ) (y : R), algebraMap ℂ R c * y = 1 + x * y := by
  let : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ⋃ n, spectrum ℂ (p n x) := by
    by_contra! hn
    exact Set.not_countable_univ ((Set.countable_iUnion fun n => countSpec (p n x)).mono
      fun a _ => hn a)
  let z := algebraMap ℂ R c - x
  have hz (n : ℕ) : IsUnit (p n z) := by
    simp only [z, map_sub, AlgHom.commutes]
    exact not_not.mp fun hn => hc (Set.mem_iUnion.mpr ⟨n, spectrum.mem_iff.mpr hn⟩)
  choose a ha using fun n => isUnit_iff_exists_inv.mp (hz n)
  obtain ⟨y, hy⟩ := h.2.2 a fun n => by
    apply (hz n).mul_left_cancel
    rw [ha, ← h.1 z n, ← map_mul, ha, map_one]
  refine ⟨c, y, ?_⟩
  have he : z * y = 1 := h.2.1 _ _ fun n => by rw [map_mul, hy, ha, map_one]
  exact sub_eq_iff_eq_add.mp (by simpa only [z, sub_mul] using he)

lemma emptyProj (h : S_mo_126515.IsTowerLimit f p)
    (𝒜 : ℕ → Submodule ℂ R) [GradedAlgebra 𝒜] : IsEmpty (Proj 𝒜) := by
  classical
  refine ⟨fun (P : ProjectiveSpectrum 𝒜) => P.not_irrelevant_le ?_⟩
  apply (HomogeneousIdeal.irrelevant_le 𝒜).mpr
  intro i hi x hx
  change x ∈ 𝒜 i at hx
  let I := P.asHomogeneousIdeal.toIdeal
  change x ∈ I
  by_contra hn
  obtain ⟨c, y, hy⟩ := inverse h x
  have ho : (1 : R) ∈ 𝒜 0 := SetLike.one_mem_graded 𝒜
  have hc : algebraMap ℂ R c ∈ 𝒜 0 := by
    simpa [Algebra.smul_def] using (𝒜 0).smul_mem c ho
  have eq (j : ℕ) : algebraMap ℂ R c * (decompose 𝒜 y j : R) =
      (decompose 𝒜 (1 : R) j : R) + (decompose 𝒜 (x * y) j : R) := by
    rw [← coe_decompose_mul_of_left_mem_zero 𝒜 hc, hy, decompose_add]
    rfl
  have aux (n : ℕ) : (decompose 𝒜 y (i * n) : R) ∉ I := by
    induction n with
    | zero =>
      rw [mul_zero]
      have e := eq 0
      rw [decompose_of_mem_same 𝒜 ho, coe_decompose_mul_of_left_mem_of_not_le 𝒜 hx
        (not_le.mpr hi), add_zero] at e
      intro hm
      exact P.isPrime.one_notMem (e ▸ I.mul_mem_left (algebraMap ℂ R c) hm)
    | succ n ih =>
      rw [Nat.mul_succ, Nat.add_comm]
      have e := eq (i + i * n)
      rw [decompose_of_mem_ne 𝒜 ho (by omega), zero_add,
        coe_decompose_mul_add_of_left_mem 𝒜 hx] at e
      intro hm
      have hm' := I.mul_mem_left (algebraMap ℂ R c) hm
      rw [e] at hm'
      exact ih ((P.isPrime.mem_or_mem hm').resolve_left hn)
  let s := (decompose 𝒜 y).support
  let n := s.sup id + 1
  have hm : i * n ∈ s := DFinsupp.mem_support_iff.mpr fun he =>
    aux n (by rw [he]; exact I.zero_mem)
  have hl : i * n ≤ s.sup id := Finset.le_sup (f := id) hm
  exact (Nat.not_succ_le_self _) ((Nat.le_mul_of_pos_left n hi).trans hl)

end OMA.Aux_mo_126515

open OMA.Aux_mo_126515 in
theorem OMA.solution : type_of% @OMA.S_mo_126515.main := by
  intro A B _ _ _ _ _ _ f g R S _ _ _ _ p q T e 𝒜 _ ℬ _ h k _ _ _ _ _
  let := emptyProj h 𝒜
  let := emptyProj k ℬ
  exact ⟨isInitialOfIsEmpty.uniqueUpToIso isInitialOfIsEmpty⟩
