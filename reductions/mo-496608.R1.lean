import OMAStatements.S_mo_496608
import Mathlib

/-!
Credit: @bigdegenenergy.
The characteristic-free bound in dimension two is separated from the
uniform bound in dimensions at least three.
-/

namespace OMA.R_mo_496608_R1

open scoped BigOperators
open OMA.S_mo_496608 (UnitDifferences)

/-- The two-dimensional clique bound, including small characteristics. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K], ∀ S : Finset (Fin 2 → K),
    UnitDifferences S → S.card ≤ 10

/-- A single linear coefficient works from dimension three onward, with
characteristic cutoffs that may depend on the dimension. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ n : ℕ, 3 ≤ n → ∃ p₀ : ℕ,
      ∀ (K : Type) [Field K], ringChar K = 0 ∨ p₀ < ringChar K →
        ∀ S : Finset (Fin n → K), UnitDifferences S → S.card ≤ C * n

open Polynomial

private theorem coord_ne {K : Type} [Field K] {n : ℕ}
    {S : Finset (Fin n → K)} (hS : UnitDifferences S)
    {x y : Fin n → K} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (i : Fin n) :
    x i ≠ y i := by
  classical
  intro hi
  have hz : (∏ j : Fin n, (x j - y j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi)
  rcases hS x hx y hy hxy with h | h
  · exact one_ne_zero (h.symm.trans hz)
  · exact neg_ne_zero.mpr one_ne_zero (h.symm.trans hz)

private theorem one_dimensional_bound {K : Type} [Field K]
    (S : Finset (Fin 1 → K)) (hS : UnitDifferences S) : S.card ≤ 3 := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨a, ha⟩ := he
    let T : Finset K := {a 0, a 0 + 1, a 0 - 1}
    have hm : Set.MapsTo (fun x : Fin 1 → K => x 0) (S : Set _) (T : Set _) := by
      intro x hx
      change x ∈ S at hx
      change x 0 ∈ T
      by_cases hxa : x = a
      · simp [T, hxa]
      · have h := hS x hx a ha hxa
        simp only [Fin.prod_univ_one] at h
        rcases h with h | h
        · have h' : x 0 = a 0 + 1 := by linear_combination h
          simp [T, h']
        · have h' : x 0 = a 0 - 1 := by linear_combination h
          simp [T, h']
    have hi : (S : Set (Fin 1 → K)).InjOn (fun x => x 0) := by
      intro x hx y hy hxy
      by_contra hne
      exact coord_ne hS hx hy hne 0 hxy
    have hT₁ := Finset.card_insert_le (a 0) ({a 0 + 1, a 0 - 1} : Finset K)
    have hT₂ := Finset.card_insert_le (a 0 + 1) ({a 0 - 1} : Finset K)
    rw [Finset.card_singleton] at hT₂
    have hT : T.card ≤ 3 := by dsimp [T]; omega
    exact (Finset.card_le_card_of_injOn _ hm hi).trans hT
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- Two fixed points and the two signs give four nonzero quadratics in
one coordinate; that coordinate already determines a point of the clique. -/
theorem two_dimensional_bound : H1 := by
  intro K _ S hS
  classical
  by_cases hs : 1 < S.card
  · obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hs
    let A : K := b 0 - a 0
    let B : K := b 1 - a 1
    have hB : B ≠ 0 := sub_ne_zero.mpr (coord_ne hS hb ha hab.symm 1)
    let Q (e d : K) : K[X] := C B * X ^ 2 - C (e + A * B - d) * X ^ 1 + C (A * e)
    have hQdeg (e d : K) : (Q e d).natDegree ≤ 2 := by
      apply (natDegree_add_le _ _).trans
      apply max_le
      · apply (natDegree_sub_le _ _).trans
        exact max_le (natDegree_C_mul_X_pow_le _ _) ((natDegree_C_mul_X_pow_le _ _).trans (by decide))
      · simp only [natDegree_C]; omega
    have hQne (e d : K) : Q e d ≠ 0 := by
      intro hz
      have hc := congrArg (fun p : K[X] => p.coeff 2) hz
      exact hB (by simpa [Q, coeff_add, coeff_sub, coeff_C_mul_X_pow] using hc)
    have hQeval {u v e d : K} (he : u * v = e) (hd : (u - A) * (v - B) = d) :
        (Q e d).eval u = 0 := by
      simp only [Q, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination (u - A) * he - u * hd
    let P : K[X] := (Q 1 1 * Q 1 (-1)) * (Q (-1) 1 * Q (-1) (-1))
    have hPne : P ≠ 0 := mul_ne_zero (mul_ne_zero (hQne _ _) (hQne _ _))
      (mul_ne_zero (hQne _ _) (hQne _ _))
    have hPdeg : P.natDegree ≤ 8 := by
      have h₁ : (Q 1 1 * Q 1 (-1)).natDegree ≤ 4 :=
        natDegree_mul_le.trans (Nat.add_le_add (hQdeg _ _) (hQdeg _ _))
      have h₂ : (Q (-1) 1 * Q (-1) (-1)).natDegree ≤ 4 :=
        natDegree_mul_le.trans (Nat.add_le_add (hQdeg _ _) (hQdeg _ _))
      exact natDegree_mul_le.trans (Nat.add_le_add h₁ h₂)
    let T := (S.erase a).erase b
    let g (x : Fin 2 → K) := x 0 - a 0
    have hT : T.card ≤ 8 := by
      have hg : (T : Set (Fin 2 → K)).InjOn g := by
        intro x hx y hy hxy
        have hx' : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        have hy' : y ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
        by_contra hne
        exact coord_ne hS hx' hy' hne 0 (sub_left_inj.mp hxy)
      have hroots : (T.image g).val ⊆ P.roots := by
        intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hu)
        apply (mem_roots hPne).mpr
        change P.eval (g x) = 0
        have hxb := Finset.mem_erase.mp hx
        have hxa := Finset.mem_erase.mp hxb.2
        have he := hS x hxa.2 a ha hxa.1
        have hd := hS x hxa.2 b hb hxb.1
        simp only [Fin.prod_univ_two] at he hd
        have hd' : (g x - A) * ((x 1 - a 1) - B) = 1 ∨
            (g x - A) * ((x 1 - a 1) - B) = -1 := by
          simpa [g, A, B, sub_sub_sub_cancel_right] using hd
        change g x * (x 1 - a 1) = 1 ∨ g x * (x 1 - a 1) = -1 at he
        rcases he with he | he <;> rcases hd' with hd' | hd' <;>
          simp [P, eval_mul, hQeval he hd']
      rw [← Finset.card_image_of_injOn hg]
      exact (card_le_degree_of_subset_roots hroots).trans hPdeg
    have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have h₁ := Finset.card_erase_add_one ha
    have h₂ := Finset.card_erase_add_one hb'
    change T.card + 1 = (S.erase a).card at h₂
    omega
  · omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_496608.main := by
  intro h₁ h₂
  obtain ⟨C, _, hC⟩ := h₂
  refine ⟨max 5 C, by omega, ?_⟩
  intro n hn
  by_cases hlarge : 3 ≤ n
  · obtain ⟨p₀, hp₀⟩ := hC n hlarge
    refine ⟨p₀, ?_⟩
    intro K _ hchar S hS
    exact (hp₀ K hchar S hS).trans (Nat.mul_le_mul_right n (le_max_right 5 C))
  · have hn' : n = 1 ∨ n = 2 := by omega
    rcases hn' with rfl | rfl
    · refine ⟨0, ?_⟩
      intro K _ _ S hS
      have hb := one_dimensional_bound S hS
      simpa only [Nat.mul_one] using hb.trans (show 3 ≤ max 5 C by omega)
    · refine ⟨0, ?_⟩
      intro K _ _ S hS
      exact (h₁ K S hS).trans (Nat.mul_le_mul_right 2 (le_max_left 5 C))

end OMA.R_mo_496608_R1
