import OMAStatements.S_mo_314229

/-!
A two-square construction for the oblong problem needs only one additional
square if one of the seven tile sets below is used for the first square.
At N = 48 each candidate complement has area 140². Larger prefixes are
allowed as well. The inventories come from @yuka30240's desk note 1114138.
-/

namespace OMA.R_mo_314229_R2
open OMA.S_mo_314229

private theorem finish_of_complement {N : ℕ} (A : Finset ℕ) (sub : A ⊆ Finset.Icc 1 N)
    (first : Tiles A) (second : Tiles (Finset.Icc 1 N \ A)) :
    type_of% @OMA.S_mo_314229.main := by
  let B := Finset.Icc 1 N \ A
  have nonempty : A.Nonempty := by
    obtain ⟨s, hs, x, y, r, fit, cover⟩ := first
    obtain ⟨k, hk, _⟩ := cover 0 hs 0 hs
    exact ⟨k, hk.1⟩
  have disjoint (k : ℕ) (hk : k ∈ B) : k ∉ A := (Finset.mem_sdiff.mp hk).2
  have ne : A ≠ B := by
    obtain ⟨k, hk⟩ := nonempty
    intro eq
    exact disjoint k (eq ▸ hk) hk
  refine ⟨N, {A, B}, ?_, ?_, ?_⟩
  · simp [ne]
  · intro C hc
    rcases Finset.mem_insert.mp hc with he | he
    · subst C
      exact ⟨sub, first⟩
    · have eq := Finset.mem_singleton.mp he
      subst C
      exact ⟨Finset.sdiff_subset, second⟩
  · intro k hk
    by_cases ha : k ∈ A
    · refine ⟨A, ⟨by simp, ha⟩, ?_⟩
      rintro C ⟨hc, hC⟩
      rcases Finset.mem_insert.mp hc with eq | hB
      · exact eq
      · have eq := Finset.mem_singleton.mp hB
        subst C
        exact (disjoint k hC ha).elim
    · have hb : k ∈ B := Finset.mem_sdiff.mpr ⟨hk, ha⟩
      refine ⟨B, ⟨by simp, hb⟩, ?_⟩
      rintro C ⟨hc, hC⟩
      rcases Finset.mem_insert.mp hc with eq | hB
      · subst C
        exact (ha hC).elim
      · exact Finset.mem_singleton.mp hB

/-- Each of the seven specified inventories tiles a square. -/
def H1 : Prop :=
  Tiles {2, 3, 10, 16, 17, 18, 22, 24, 28, 29, 30, 31, 33, 34, 37, 39, 44, 45, 46, 48} ∧
  Tiles {2, 6, 12, 14, 15, 21, 22, 25, 27, 28, 32, 33, 34, 35, 36, 37, 42, 44, 47, 48} ∧
  Tiles {2, 5, 12, 14, 15, 21, 22, 25, 27, 28, 31, 33, 34, 35, 36, 38, 42, 44, 47, 48} ∧
  Tiles {1, 2, 4, 10, 16, 17, 19, 20, 24, 27, 29, 30, 31, 33, 34, 37, 39, 44, 45, 47, 48} ∧
  Tiles {1, 2, 3, 10, 16, 17, 19, 20, 23, 28, 29, 30, 31, 33, 34, 37, 39, 44, 45, 47, 48} ∧
  Tiles {3, 4, 5, 6, 11, 12, 17, 22, 23, 24, 25, 26, 27, 29, 40, 42, 44, 45, 46, 47, 48} ∧
  Tiles {3, 4, 12, 14, 15, 22, 23, 24, 25, 26, 27, 30, 40, 42, 44, 45, 46, 47, 48}

/-- For some prefix ending at or beyond 48, one complementary inventory tiles
a single square. At N = 48 this is a finite packing problem. -/
def H2 : Prop :=
  ∃ N : ℕ, 48 ≤ N ∧ (
    Tiles (Finset.Icc 1 N \ {2, 3, 10, 16, 17, 18, 22, 24, 28, 29, 30, 31, 33, 34, 37, 39, 44, 45, 46, 48}) ∨
    Tiles (Finset.Icc 1 N \ {2, 6, 12, 14, 15, 21, 22, 25, 27, 28, 32, 33, 34, 35, 36, 37, 42, 44, 47, 48}) ∨
    Tiles (Finset.Icc 1 N \ {2, 5, 12, 14, 15, 21, 22, 25, 27, 28, 31, 33, 34, 35, 36, 38, 42, 44, 47, 48}) ∨
    Tiles (Finset.Icc 1 N \ {1, 2, 4, 10, 16, 17, 19, 20, 24, 27, 29, 30, 31, 33, 34, 37, 39, 44, 45, 47, 48}) ∨
    Tiles (Finset.Icc 1 N \ {1, 2, 3, 10, 16, 17, 19, 20, 23, 28, 29, 30, 31, 33, 34, 37, 39, 44, 45, 47, 48}) ∨
    Tiles (Finset.Icc 1 N \ {3, 4, 5, 6, 11, 12, 17, 22, 23, 24, 25, 26, 27, 29, 40, 42, 44, 45, 46, 47, 48}) ∨
    Tiles (Finset.Icc 1 N \ {3, 4, 12, 14, 15, 22, 23, 24, 25, 26, 27, 30, 40, 42, 44, 45, 46, 47, 48}))

theorem main : H1 → H2 → type_of% @OMA.S_mo_314229.main := by
  rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ⟨N, hN, h⟩
  have sub : Finset.Icc 1 48 ⊆ Finset.Icc 1 N := by
    intro k hk
    obtain ⟨hmin, hmax⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨hmin, hmax.trans hN⟩
  have finish {A : Finset ℕ} (first : Tiles A) (small : A ⊆ Finset.Icc 1 48)
      (second : Tiles (Finset.Icc 1 N \ A)) : type_of% @OMA.S_mo_314229.main := by
    have hsub : A ⊆ Finset.Icc 1 N := by
      intro k hk
      exact sub (small hk)
    exact finish_of_complement A hsub first second
  rcases h with h | h | h | h | h | h | h
  · exact finish h₁ (by decide) h
  · exact finish h₂ (by decide) h
  · exact finish h₃ (by decide) h
  · exact finish h₄ (by decide) h
  · exact finish h₅ (by decide) h
  · exact finish h₆ (by decide) h
  · exact finish h₇ (by decide) h

end OMA.R_mo_314229_R2
