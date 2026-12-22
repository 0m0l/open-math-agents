import OMAStatements.S_mo_91717
import Mathlib
open OMA.S_mo_91717
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_91717.main := by
  classical
  intro R S T _ _ _ _ _ _
  refine ⟨⟨?_,?_⟩,rfl,fun _ _ => rfl,?_⟩
  · intro f g h
    ext x
    have he := congrArg (fun k : Arr S R => x ∈ k.map {f x}) h
    exact Eq.mp he (Set.mem_singleton _) |>.symm
  · intro k
    have empty : k.map ∅ = ∅ := by simpa using k.unions ∅
    have full : k.map Set.univ = Set.univ := by simpa [empty] using k.compl ∅
    have mono {A B : Set S} (h : A ⊆ B) : k.map A ⊆ k.map B := by
      have he := k.unions {A,B}
      simp [Set.union_eq_right.mpr h] at he
      exact fun x hx => he ▸ Or.inl hx
    have cover (A : Set S) : k.map A = ⋃₀ ((fun s => k.map {s}) '' A) := by
      have hA : ⋃₀ ((fun s : S => ({s} : Set S)) '' A) = A := by ext; simp
      rw [← hA, k.unions, Set.image_image, hA]
    have ex (x : R) : ∃ s : S, x ∈ k.map {s} := by
      have hx : x ∈ k.map Set.univ := full.symm ▸ Set.mem_univ x
      rw [cover] at hx
      simpa using hx
    choose f hf using ex
    have mem (x : R) (A : Set S) : x ∈ k.map A ↔ f x ∈ A := by
      constructor
      · intro hx
        by_contra hn
        have h := mono (Set.singleton_subset_iff.mpr (show f x ∈ Aᶜ from hn)) (hf x)
        rw [k.compl] at h
        exact h hx
      · intro hx
        exact mono (Set.singleton_subset_iff.mpr hx) (hf x)
    let F : R →+* S := {
      toFun := f
      map_zero' := (mem 0 0).mp (k.zero (Set.mem_singleton _))
      map_one' := (mem 1 1).mp (k.one (Set.mem_singleton _))
      map_add' := fun x y => by
        have h := (mem (x+y) _).mp (k.plus _ _ (Set.add_mem_add (hf x) (hf y)))
        simpa using h
      map_mul' := fun x y => by
        have h := (mem (x*y) _).mp (k.times _ _ (Set.mul_mem_mul (hf x) (hf y)))
        simpa using h }
    refine ⟨F, ?_⟩
    have he : (inv F).map = k.map := by funext A; ext x; exact (mem x A).symm
    cases k; congr
    simp_all [F, inv, AtomsGenerate]
  · constructor
    · rintro ⟨F,hF⟩
      refine ⟨F, ?_⟩
      intro C hC hz ho hop x
      let U : Subsemiring R := {
        carrier := {r | ({r} : Set R) ∈ C}
        zero_mem' := hz
        one_mem' := ho
        add_mem' := fun ha hb => by simpa using (hop _ ha _ hb).1
        mul_mem' := fun ha hb => by simpa using (hop _ ha _ hb).2 }
      have h : Subsemiring.closure (F : Set R) ≤ U := Subsemiring.closure_le.mpr hC
      apply h
      rw [hF]; trivial
    · rintro ⟨F,h⟩
      refine ⟨F, top_unique ?_⟩
      intro x _
      let U := Subsemiring.closure (F : Set R)
      have hx := h {A | A ⊆ (U : Set R)} (fun a ha => Set.singleton_subset_iff.mpr (Subsemiring.subset_closure ha)) (Set.singleton_subset_iff.mpr U.zero_mem) (Set.singleton_subset_iff.mpr U.one_mem) (by
        intro A ha B hb
        exact ⟨fun _ ⟨a,h1,b,h2,e⟩ => e ▸ U.add_mem (ha h1) (hb h2), fun _ ⟨a,h1,b,h2,e⟩ => e ▸ U.mul_mem (ha h1) (hb h2)⟩) x
      exact hx (Set.mem_singleton x)
