import OMAStatements.S_mo_278709
import Mathlib

open TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_278709.main := by
  intro A B _ _ φ I e hn hI hsur he hφ hle
  obtain ⟨n, hn⟩ := hn
  have hem : e ∈ I := (hI e).2 (by rw [hφ]; rfl)
  have hspan : Ideal.span {e} ≤ I :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hem)
  have hp : ∀ k : ℕ, I ≤ Ideal.span {e} ⊔ I ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine hle.trans (sup_le le_sup_left ?_)
      refine (Ideal.mul_mono (le_refl I) ih).trans ?_
      rw [Ideal.mul_sup, pow_succ']
      exact sup_le_sup Ideal.mul_le_right le_rfl
  have hi : I = Ideal.span {e} :=
    le_antisymm (by simpa [hn] using hp n) hspan
  have factor : ∀ x, x ∈ I → ∃ a, x = e * a := by
    rw [hi]
    intro x hx
    exact Ideal.mem_span_singleton.mp hx
  have hs : ∀ a : A, snd (φ (e * a)) = fst (φ a) := by
    intro a
    rw [map_mul, hφ, snd_mul]
    change (0 : B) * snd (φ a) + 1 * fst (φ a) = _
    rw [zero_mul, one_mul, zero_add]
  refine ⟨hi, (injective_iff_map_eq_zero φ).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := factor x ((hI x).2 (by rw [hx]; rfl))
    obtain ⟨b, rfl⟩ := factor a ((hI a).2 (by rw [← hs, hx]; rfl))
    rw [← mul_assoc, he, zero_mul]
  · intro y
    obtain ⟨x, hx⟩ := hsur (fst y)
    obtain ⟨a, ha⟩ := hsur (snd y - snd (φ x))
    refine ⟨x + e * a, ?_⟩
    rw [map_add]
    apply TrivSqZeroExt.ext
    · rw [fst_add, hx, map_mul, hφ, fst_mul]
      change fst y + 0 * fst (φ a) = _
      rw [zero_mul, add_zero]
    · rw [snd_add, hs, ha, add_sub_cancel]
