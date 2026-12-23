import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1
import Mathlib

/-!
Step `LatinSquare.latinSquareNearTransversal.R2.H1.R1.H1` (odd order). If `h (T i j) = f i * g j` for a
group `G` of odd order `n`, the cells `(i, g⁻¹ (f i))` carry the symbols `h⁻¹ ((f i)²)`. Squaring is
injective in a group of odd order (`z = (z * z) ^ (m + 1)` when `|G| = 2m + 1`), so these `n` cells form
a transversal; dropping one cell leaves a near-transversal of size `n - 1`.
-/

namespace OMA.LatinOddNearTransversal

theorem sq_inj {G : Type} [Group G] {m : ℕ} (hm : Nat.card G = 2 * m + 1) {x y : G}
    (hxy : x * x = y * y) : x = y := by
  have key : ∀ z : G, (z * z) ^ (m + 1) = z := by
    intro z
    rw [← pow_two, ← pow_mul, show 2 * (m + 1) = Nat.card G + 1 by omega, pow_succ,
      pow_card_eq_one', one_mul]
  rw [← key x, hxy, key y]

end OMA.LatinOddNearTransversal

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1.H1 := by
  rintro n T ⟨m, hm⟩ h2 ⟨G, _, f, g, h, hT⟩
  have hcard : Nat.card G = 2 * m + 1 := by
    rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin, hm]
  let c : Fin n → Fin n × Fin n := fun i => (i, g.symm (f i))
  have hc : Function.Injective c := fun i j hij => congrArg Prod.fst hij
  have e : ∀ k, h (T.mat k (g.symm (f k))) = f k * f k := fun k => by
    rw [hT, Equiv.apply_symm_apply]
  let i0 : Fin n := ⟨0, by omega⟩
  have mem : ∀ p ∈ (Finset.univ.erase i0).image c, ∃ i, c i = p := by
    intro p hp
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hp
    exact ⟨i, hi⟩
  refine ⟨(Finset.univ.erase i0).image c, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hc, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · intro x y hxy
    obtain ⟨i, hi⟩ := mem x.1 x.2
    obtain ⟨j, hj⟩ := mem y.1 y.2
    have h1 : x.1.1 = y.1.1 := hxy
    rw [← hi, ← hj] at h1
    have hij : i = j := h1
    exact Subtype.ext (by rw [← hi, ← hj, hij])
  · intro x y hxy
    obtain ⟨i, hi⟩ := mem x.1 x.2
    obtain ⟨j, hj⟩ := mem y.1 y.2
    have h1 : x.1.2 = y.1.2 := hxy
    rw [← hi, ← hj] at h1
    have h1' : g.symm (f i) = g.symm (f j) := h1
    have hij : i = j := f.injective (g.symm.injective h1')
    exact Subtype.ext (by rw [← hi, ← hj, hij])
  · intro x y hxy
    obtain ⟨i, hi⟩ := mem x.1 x.2
    obtain ⟨j, hj⟩ := mem y.1 y.2
    have h1 : T.mat x.1.1 x.1.2 = T.mat y.1.1 y.1.2 := hxy
    rw [← hi, ← hj] at h1
    have h1' : T.mat i (g.symm (f i)) = T.mat j (g.symm (f j)) := h1
    have h3 := congrArg h h1'
    rw [e, e] at h3
    have hij : i = j := f.injective (OMA.LatinOddNearTransversal.sq_inj hcard h3)
    exact Subtype.ext (by rw [← hi, ← hj, hij])
