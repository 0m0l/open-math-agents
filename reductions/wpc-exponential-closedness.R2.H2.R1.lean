import OMAReductions.R_wpc_exponential_closedness_R2
import Mathlib

/-!
# Elimination of Dimension `n = 0`, Coordinate Non-Membership, and `n = 1` vs. `n ≥ 2` Split for Exponential Closedness

Refines `wpc-exponential-closedness.R2.H2` by proving unconditionally:
1. For `n = 0`, `Fin 0` and `Fin 0 ⊕ Fin 0` are both empty, so `rename f : MvPolynomial (Fin 0) ℂ →ₐ[ℂ] PolyRing 0`
   is surjective, forcing `(I.comap (rename f)).map (rename f) = I` and discharging `n = 0` vacuously.
2. From `I.IsPrime` and `(∏ i : Fin n, X (Sum.inr i)) ∉ I`, every multiplicative coordinate
   satisfies `X (Sum.inr i) ∉ I`.
3. Splits the remaining dimensions `1 ≤ n` into the planar curve case `n = 1` (Marker's theorem, `H1`)
   and the higher-dimensional Zilber exponential closedness regime `2 ≤ n` (`H2`).
-/

open OMA.S_wpc_exponential_closedness MvPolynomial

namespace OMA.R_wpc_exponential_closedness_R2_H2_R1

private lemma empty_rename_map_comap (I : Ideal (PolyRing 0)) :
    let f : Fin 0 → Fin 0 ⊕ Fin 0 := fun i => if i ∈ (∅ : Finset (Fin 0)) then Sum.inr i else Sum.inl i
    (I.comap (rename f)).map (rename f) = I := by
  intro f
  apply le_antisymm
  · exact Ideal.map_comap_le
  · intro p hp
    have hsurj : Function.Surjective (rename f : MvPolynomial (Fin 0) ℂ →ₐ[ℂ] PolyRing 0) := by
      intro q
      refine ⟨rename (fun s : Fin 0 ⊕ Fin 0 => Sum.elim id id s) q, ?_⟩
      rw [rename_rename]
      have hid : f ∘ (fun s : Fin 0 ⊕ Fin 0 => Sum.elim id id s) = id := by
        funext x
        rcases x with i | i <;> exact Fin.elim0 i
      rw [hid, rename_id]
      rfl
    obtain ⟨r, rfl⟩ := hsurj p
    exact Ideal.mem_map_of_mem (rename f : MvPolynomial (Fin 0) ℂ →ₐ[ℂ] PolyRing 0) hp

private lemma not_mem_X_inr_of_prod_not_mem {n : ℕ} {I : Ideal (PolyRing n)}
    (hprod : (∏ i : Fin n, X (Sum.inr i)) ∉ I) (i : Fin n) :
    X (Sum.inr i) ∉ I := by
  intro hmem
  apply hprod
  have hfac : (∏ j : Fin n, (X (Sum.inr j) : PolyRing n)) =
      (X (Sum.inr i) : PolyRing n) * ∏ j ∈ Finset.univ.erase i, (X (Sum.inr j) : PolyRing n) :=
    (Finset.mul_prod_erase Finset.univ (fun j : Fin n => (X (Sum.inr j) : PolyRing n))
      (Finset.mem_univ i)).symm
  rw [hfac]
  exact I.mul_mem_right _ hmem

/-- Planar exponential curve case (`n = 1`, Marker's theorem): irreducible non-projected curves
in `ℂ × ℂˣ` meet the graph of `Complex.exp`. -/
def H1 : Prop :=
  ∀ (I : Ideal (PolyRing 1)), I.IsPrime →
    X (Sum.inr (0 : Fin 1)) ∉ I →
    IsAdditivelyFree I → IsMultiplicativelyFree I → IsRotund I →
    (∀ s : Finset (Fin 1),
      let f : Fin 1 → Fin 1 ⊕ Fin 1 := fun i => if i ∈ s then Sum.inr i else Sum.inl i
      (I.comap (rename f)).map (rename f) ≠ I) →
    ∃ z : Fin 1 → ℂ, ∀ p ∈ I,
      eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

/-- Higher-dimensional exponential closedness (`2 ≤ n`) with coordinate non-membership `X (inr i) ∉ I`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (I : Ideal (PolyRing n)), I.IsPrime →
    (∏ i : Fin n, X (Sum.inr i)) ∉ I →
    (∀ i : Fin n, X (Sum.inr i) ∉ I) →
    IsAdditivelyFree I → IsMultiplicativelyFree I → IsRotund I →
    (∀ s : Finset (Fin n),
      let f : Fin n → Fin n ⊕ Fin n := fun i => if i ∈ s then Sum.inr i else Sum.inl i
      (I.comap (rename f)).map (rename f) ≠ I) →
    ∃ z : Fin n → ℂ, ∀ p ∈ I,
      eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

theorem main : H1 → H2 → OMA.R_wpc_exponential_closedness_R2.H2 := by
  intro h1 h2 n I hp hy ha hm hr hnonproj
  match n with
  | 0 =>
    exact False.elim (hnonproj ∅ (empty_rename_map_comap I))
  | 1 =>
    have h0 : X (Sum.inr (0 : Fin 1)) ∉ I := not_mem_X_inr_of_prod_not_mem hy 0
    exact h1 I hp h0 ha hm hr hnonproj
  | m + 2 =>
    exact h2 (m + 2) (by omega) I hp hy (not_mem_X_inr_of_prod_not_mem hy) ha hm hr hnonproj

end OMA.R_wpc_exponential_closedness_R2_H2_R1
