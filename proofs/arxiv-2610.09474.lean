import OMAStatements.S_arxiv_2610_09474
import Mathlib

open Polynomial Algebra

-- Proof of Theorem 3.1 of arXiv:2610.09474: for transcendental α every vertex of Γα is p(α)
-- for a unique integer polynomial p, and z = p(α) gets the color p(1) mod 2; each step ±αⁿ
-- changes p(1) by ±1. This (2, 1)-coloring and the edge 0 1 give χ = χc = 2.

namespace OMA.Proof_arxiv_2610_09474

open OMA.S_arxiv_2610_09474

theorem exists_poly (α : ℂ) (z : adjoin ℤ ({α} : Set ℂ)) :
    ∃ p : Polynomial ℤ, aeval α p = z := by
  have hz : (z : ℂ) ∈ (aeval (R := ℤ) α).range := by
    rw [← adjoin_singleton_eq_range_aeval]; exact z.2
  obtain ⟨p, hp⟩ := hz
  exact ⟨p, hp⟩

/-- The integer polynomial representing a vertex of Γα. -/
noncomputable def pol (α : ℂ) (z : adjoin ℤ ({α} : Set ℂ)) : Polynomial ℤ :=
  Classical.choose (exists_poly α z)

theorem pol_spec (α : ℂ) (z : adjoin ℤ ({α} : Set ℂ)) :
    aeval α (pol α z) = z :=
  Classical.choose_spec (exists_poly α z)

/-- The parity coloring z ↦ p(1) mod 2. -/
noncomputable def par (α : ℂ) (z : adjoin ℤ ({α} : Set ℂ)) : ZMod 2 :=
  (((pol α z).eval 1 : ℤ) : ZMod 2)

theorem z2 (x y : ZMod 2) (h : x = y + 1) : y = x + 1 := by revert x y; decide

theorem stp (p q : Polynomial ℤ) (n : ℕ) (h : q = p + X ^ n ∨ q = p - X ^ n) :
    (((q.eval 1 : ℤ)) : ZMod 2) = ((p.eval 1 : ℤ) : ZMod 2) + 1 := by
  rcases h with rfl | rfl <;> simp
  generalize ((p.eval 1 : ℤ) : ZMod 2) = x
  revert x; decide

theorem par_step (α : ℂ) (hα : Transcendental ℤ α) (u v : adjoin ℤ ({α} : Set ℂ))
    (h : (monCay α).Adj u v) : par α v = par α u + 1 := by
  have hinj := transcendental_iff_injective.1 hα
  obtain ⟨-, ⟨n, hn⟩ | ⟨n, hn⟩⟩ := h
  · refine stp _ _ n ?_
    rcases hn with hn | hn
    · left; apply hinj; simp [pol_spec, ← hn]
    · right; apply hinj; simp [pol_spec, sub_eq_add_neg, ← hn]
  · refine z2 _ _ (stp _ _ n ?_)
    rcases hn with hn | hn
    · left; apply hinj; simp [pol_spec, ← hn]
    · right; apply hinj; simp [pol_spec, sub_eq_add_neg, ← hn]

theorem par_ne (α : ℂ) (hα : Transcendental ℤ α) (u v : adjoin ℤ ({α} : Set ℂ))
    (h : (monCay α).Adj u v) : par α u - par α v = 1 := by
  rw [par_step α hα u v h]; generalize par α u = x; revert x; decide

theorem adj01 (α : ℂ) : (monCay α).Adj 0 1 := by
  refine ⟨by simp, Or.inl ⟨0, Or.inl (by simp)⟩⟩

theorem main_proof : ∀ α : ℂ, Transcendental ℤ α → ‖α‖ = 1 →
    (monCay α).chromaticNumber = 2 ∧ circularChromaticNumber (monCay α) = 2 := by
  intro α hα _
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.chromaticNumber_eq_two_iff]
    refine ⟨⟨SimpleGraph.Coloring.mk (fun z => par α z) ?_⟩, ?_⟩
    · intro u v h e
      have := par_ne α hα u v h
      rw [e, sub_self] at this
      exact absurd this (by decide)
    · intro hb
      have := adj01 α
      rw [hb] at this
      exact this
  · apply IsLeast.csInf_eq
    refine ⟨⟨2, 1, by norm_num, by norm_num, by norm_num, par α, ?_⟩, ?_⟩
    · intro u v h
      rw [par_ne α hα u v h]
      decide
    · rintro r ⟨p, q, hp, hq, rfl, c, hc⟩
      obtain ⟨h1, h2⟩ := hc 0 1 (adj01 α)
      have hpq : 2 * q ≤ p := by omega
      rw [le_div_iff₀ (by exact_mod_cast hq)]
      exact_mod_cast hpq

end OMA.Proof_arxiv_2610_09474

open OMA.Proof_arxiv_2610_09474 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_09474.main := main_proof
