import OMAStatements.S_mo_32648
import Mathlib

open OMA.S_mo_32648

private lemma factorχ (G : Type) [Group G] (p : ℕ) (χ : G →* Multiplicative (ZMod p)) :
    ∃ φ : H₁ G p →* Multiplicative (ZMod p), ∀ g, φ (q G p g) = χ g := by
  let a := Abelianization.lift χ
  have ha : Powers G p ≤ a.ker := by
    rintro x ⟨y, rfl⟩
    change a (y ^ p) = 1
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    change p • (a y).toAdd = 0
    simp [nsmul_eq_mul]
  refine ⟨QuotientGroup.lift _ a ha, ?_⟩
  intro g
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_32648.main := by
  intro G inst p hp χ hs f F hcomm hmap g
  obtain ⟨φ, hφ⟩ := factorχ G p χ
  have mem (x : G) : q G p x ∈ χ.ker.map (q G p) ↔ x ∈ χ.ker := by
    constructor
    · rintro ⟨y, hy, he⟩
      change χ x = 1
      rw [← hφ x, ← he, hφ y]
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [← mem, ← mem, hcomm]
  constructor
  · intro h
    rw [← hmap] at h
    obtain ⟨z, hz, he⟩ := h
    exact F.injective he ▸ hz
  · intro h
    rw [← hmap]
    exact ⟨_, h, rfl⟩
