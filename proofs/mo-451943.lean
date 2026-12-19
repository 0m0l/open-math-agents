import OMAStatements.S_mo_451943
import Mathlib

namespace MO451943

open OMA.S_mo_451943

def sd (α : Type) : Setoid (Set α) where
  r X Y := (symmDiff X Y).Finite
  iseqv := ⟨fun X => by simp, fun {X Y} h => by rwa [symmDiff_comm],
    fun {X Y Z} h1 h2 => (h1.union h2).subset (symmDiff_triangle X Y Z)⟩

noncomputable def rep {α : Type} (X : Set α) : Set α := (Quotient.mk (sd α) X).out

theorem rep_rel {α : Type} (X : Set α) : (symmDiff (rep X) X).Finite :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (sd α) X))

theorem rep_eq_of {α : Type} {X Y : Set α} (h : (symmDiff X Y).Finite) : rep X = rep Y :=
  congrArg Quotient.out (Quotient.sound (s := sd α) h)

def SS {α : Type} (A : Set α) : Set (Set α) :=
  {X | X ∈ Big A ∧ Even (symmDiff X (rep X)).ncard}

theorem ncard_symmDiff_singleton {α : Type} (D : Set α) (hD : D.Finite) (b : α) :
    (Even (symmDiff D {b}).ncard ↔ ¬ Even D.ncard) := by
  by_cases hb : b ∈ D
  · have e : symmDiff D {b} = D \ {b} := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_diff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact absurd (h1 ▸ hb) h2
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h1, h2⟩
    rw [e]
    have h := Set.ncard_sdiff_singleton_add_one hb hD
    rw [← h, Nat.even_add_one]
    exact not_not.symm
  · have e : symmDiff D {b} = insert b D := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr h1
        · exact Or.inl h1
      · rintro (h | h)
        · exact Or.inr ⟨h, fun hx => hb (h ▸ hx)⟩
        · exact Or.inl ⟨h, fun hx => hb (hx ▸ h)⟩
    rw [e, Set.ncard_insert_of_notMem hb hD, Nat.even_add_one]

end MO451943

theorem OMA.solution : type_of% @OMA.S_mo_451943.main := by
  intro α A hA
  refine ⟨MO451943.SS A, fun X hX => hX.1, ?_⟩
  intro B hB hmono
  have hBA : B ⊆ A := hB.1
  obtain ⟨e⟩ := hB.2
  have hAinf : Infinite ↥A := hA.to_subtype
  have hBinf' : Infinite ↥B := Infinite.of_injective e.symm e.symm.injective
  have hBinf : B.Infinite := Set.infinite_coe_iff.mp hBinf'
  obtain ⟨b, hb⟩ := hBinf.nonempty
  have hC : B \ {b} ∈ OMA.S_mo_451943.Big A := by
    refine ⟨Set.sdiff_subset.trans hBA, ?_⟩
    have hCinf : (B \ {b}).Infinite := hBinf.sdiff (Set.finite_singleton b)
    have h1 : Cardinal.mk ↥(B \ {b}) + 1 = Cardinal.mk ↥B := by
      rw [← Cardinal.mk_insert (show b ∉ B \ {b} from fun h => h.2 rfl),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hb]
    have h2 : Cardinal.mk ↥(B \ {b}) = Cardinal.mk ↥B := by
      rw [← h1, Cardinal.add_one_of_aleph0_le (Cardinal.infinite_iff.mp hCinf.to_subtype)]
    obtain ⟨e2⟩ := Cardinal.eq.mp h2
    exact ⟨e2.trans e⟩
  have hrep : MO451943.rep (B \ {b}) = MO451943.rep B := by
    apply MO451943.rep_eq_of
    refine (Set.finite_singleton b).subset ?_
    intro x hx
    rw [Set.mem_symmDiff] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1.1 h2
    · by_contra hxb
      exact h2 ⟨h1, hxb⟩
  have hfin : (symmDiff B (MO451943.rep B)).Finite := by
    have h := MO451943.rep_rel B
    rwa [symmDiff_comm] at h
  have hsd : symmDiff (B \ {b}) (MO451943.rep B)
      = symmDiff (symmDiff B (MO451943.rep B)) {b} := by
    have e1 : B \ {b} = symmDiff B {b} := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_diff]
      constructor
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact absurd (h1 ▸ hb) h2
    rw [e1, symmDiff_right_comm]
  have hpar := MO451943.ncard_symmDiff_singleton _ hfin b
  rw [← hsd] at hpar
  by_cases hev : Even (symmDiff B (MO451943.rep B)).ncard
  · have hBS : B ∈ MO451943.SS A := ⟨hB, hev⟩
    have hCS : B \ {b} ∉ MO451943.SS A := by
      intro h
      have h2 := h.2
      rw [hrep] at h2
      exact (hpar.mp h2) hev
    rcases hmono with h | h
    · exact h B subset_rfl hBS
    · exact hCS (h _ Set.sdiff_subset hC)
  · have hBS : B ∉ MO451943.SS A := fun h => hev h.2
    have hCS : B \ {b} ∈ MO451943.SS A := by
      refine ⟨hC, ?_⟩
      rw [hrep]
      exact hpar.mpr hev
    rcases hmono with h | h
    · exact h _ Set.sdiff_subset hCS
    · exact hBS (h B subset_rfl hB)
