import OMAStatements.S_mo_39466
import Mathlib

open MvPolynomial

theorem OMA.key39466 {n k : ℕ} (a : Fin k → ℕ) (c : Fin k → Fin n → ℂ)
    (torus : Bool) (s : Finset (Fin n)) (u : Fin n → ℂ) (y : Option (Fin n) → ℂ) :
    OMA.S_mo_39466.systemIdeal a c torus s u ≤ RingHom.ker (eval y) ↔
      ((∀ j, ∑ i, c j i * y (some i) ^ a j = 0) ∧ (∀ i ∈ s, y (some i) = u i)) ∧
        (torus = true → y none * ∏ i, y (some i) = 1) := by
  unfold OMA.S_mo_39466.systemIdeal
  rw [Ideal.span_le]
  cases torus <;>
    simp only [Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff,
      Set.singleton_subset_iff, Set.empty_subset, SetLike.mem_coe, RingHom.mem_ker,
      Set.mem_preimage, if_true, if_false, Bool.false_eq_true] <;>
    simp [OMA.S_mo_39466.equation, sub_eq_zero, Set.subset_def] <;> tauto

theorem OMA.solution : type_of% @OMA.S_mo_39466.main := by
  intro n k a c torus s u
  constructor
  · rintro ⟨x, hs, he, ht⟩
    let y : Option (Fin n) → ℂ := fun o => Option.elim o (if torus then (∏ i, x i)⁻¹ else 0) x
    have hle : OMA.S_mo_39466.systemIdeal a c torus s u ≤ RingHom.ker (eval y) := by
      rw [OMA.key39466]
      refine ⟨⟨fun j => by simpa [y] using he j, fun i hi => by simpa [y] using hs i hi⟩, ?_⟩
      intro htt
      have hp : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ht htt i)
      simp [y, htt, inv_mul_cancel₀ hp]
    intro htop
    exact RingHom.ker_ne_top (eval y) (top_le_iff.mp (htop ▸ hle))
  · intro hI
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨y, rfl⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
    have hle : OMA.S_mo_39466.systemIdeal a c torus s u ≤ RingHom.ker (eval y) := by
      intro p hp
      have := (MvPolynomial.mem_vanishingIdeal_singleton_iff y p).mp (hIM hp)
      simpa [RingHom.mem_ker, aeval_eq_eval] using this
    rw [OMA.key39466] at hle
    obtain ⟨⟨he, hs⟩, ht⟩ := hle
    refine ⟨fun i => y (some i), hs, he, ?_⟩
    intro htt i hi
    have h1 := ht htt
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero] at h1
    exact zero_ne_one h1
