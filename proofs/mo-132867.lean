import OMAStatements.S_mo_132867
import Mathlib

namespace OMAH132867
open MvPolynomial OMA.S_mo_132867

theorem zmem {K : Type*} [Field K] {n : ℕ} (T : Set (MvPolynomial (Fin n) K)) (x : Fin n → K) :
    x ∈ zeroLocus K (Ideal.span T) ↔ ∀ f ∈ T, eval x f = 0 := by
  rw [mem_zeroLocus_iff]
  constructor
  · intro h f hf
    exact h f (Ideal.subset_span hf)
  · intro h p hp
    have hle : Ideal.span T ≤ RingHom.ker (aeval x : MvPolynomial (Fin n) K →ₐ[K] K).toRingHom := by
      rw [Ideal.span_le]
      intro f hf
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact h f hf
    simpa using hle hp

theorem L1 {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔
      redundancyIdeal S p = ⊤ := by
  constructor
  · intro h
    by_contra hI
    have hne : (zeroLocus K (redundancyIdeal S p)).Nonempty := by
      by_contra h'
      rw [Set.not_nonempty_iff_eq_empty] at h'
      have := vanishingIdeal_zeroLocus_eq_radical (K := K) (redundancyIdeal S p)
      rw [h', vanishingIdeal_empty, eq_comm, Ideal.radical_eq_top] at this
      exact hI this
    obtain ⟨pt, hpt⟩ := hne
    rw [mem_zeroLocus_iff] at hpt
    have hx : ∀ f ∈ S, eval (fun i => pt (some i)) f = 0 := by
      intro f hf
      have := hpt (rename some f) (Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩))
      rw [aeval_rename] at this
      exact this
    have hp := h _ hx
    have := hpt (1 - X none * rename some p) (Ideal.subset_span (Or.inr rfl))
    rw [map_sub, map_one, map_mul, aeval_X, aeval_rename] at this
    have hp' : (aeval (pt ∘ some)) p = 0 := hp
    rw [hp', mul_zero, sub_zero] at this
    exact one_ne_zero this
  · intro hI x hx
    by_contra hp
    let pt : Option (Fin n) → K := fun o => o.elim (eval x p)⁻¹ x
    have hle : redundancyIdeal S p ≤ RingHom.ker (aeval pt).toRingHom := by
      unfold redundancyIdeal
      rw [Ideal.span_le]
      rintro q (⟨f, hf, rfl⟩ | hq)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_rename]
        exact hx f hf
      · rw [Set.mem_singleton_iff] at hq
        subst hq
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_sub, map_one, map_mul, aeval_X, aeval_rename]
        have e1 : (aeval (pt ∘ some)) p = eval x p := rfl
        rw [e1]
        simp [pt, inv_mul_cancel₀ hp]
    have h1 : (1 : MvPolynomial (Option (Fin n)) K) ∈ redundancyIdeal S p := by rw [hI]; trivial
    have := hle h1
    simp at this
end OMAH132867

open MvPolynomial OMA.S_mo_132867 OMAH132867 in
theorem OMA.solution : type_of% @OMA.S_mo_132867.main := by
  refine ⟨fun S p => L1 S p, fun {K} _ _ {n} S T => ?_, ?_⟩
  · constructor
    · intro h
      refine ⟨fun p hp => (L1 _ p).mp fun x hx => ?_, fun p hp => (L1 _ p).mp fun x hx => ?_⟩
      · have : x ∈ zeroLocus K (Ideal.span (T : Set (MvPolynomial (Fin n) K))) := (zmem _ x).mpr hx
        rw [h, zmem] at this
        exact this p hp
      · have : x ∈ zeroLocus K (Ideal.span (S : Set (MvPolynomial (Fin n) K))) := (zmem _ x).mpr hx
        rw [← h, zmem] at this
        exact this p hp
    · rintro ⟨h1, h2⟩
      ext x
      rw [zmem, zmem]
      exact ⟨fun hx p hp => (L1 _ p).mpr (h1 p hp) x hx, fun hx p hp => (L1 _ p).mpr (h2 p hp) x hx⟩
  · intro h
    have := h 1 0 0 (by norm_num)
    norm_num at this
