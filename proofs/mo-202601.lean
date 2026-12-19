import OMAStatements.S_mo_202601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202601.main := by
  have key : ∀ (G : Type) [Group G] (x y : {g : G // g ≠ 1}),
      (x : G) * y = y * x → (OMA.S_mo_202601.commGraph G).Reachable x y := by
    intro G _ x y h
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable (by
        unfold OMA.S_mo_202601.commGraph
        rw [SimpleGraph.fromRel_adj]
        exact ⟨hxy, Or.inl h⟩))
  constructor
  · intro G _ z hz hzc
    have hc : ∀ x : {g : G // g ≠ 1}, (OMA.S_mo_202601.commGraph G).Reachable x ⟨z, hz⟩ := by
      intro x
      apply key
      have := Subgroup.mem_center_iff.mp hzc (x : G)
      exact this
    haveI : Nonempty {g : G // g ≠ 1} := ⟨⟨z, hz⟩⟩
    exact ⟨fun u v => (hc u).trans (hc v).symm⟩
  · intro H K _ _ _ _
    obtain ⟨a, ha⟩ := exists_ne (1 : H)
    obtain ⟨b, hb⟩ := exists_ne (1 : K)
    have ha' : ((a, (1 : K)) : H × K) ≠ 1 := fun h => ha (congrArg Prod.fst h)
    have hb' : (((1 : H), b) : H × K) ≠ 1 := fun h => hb (congrArg Prod.snd h)
    let p0 : {g : H × K // g ≠ 1} := ⟨(a, 1), ha'⟩
    let q0 : {g : H × K // g ≠ 1} := ⟨(1, b), hb'⟩
    have hpq : (OMA.S_mo_202601.commGraph (H × K)).Reachable p0 q0 := by
      apply key
      simp [p0, q0, Prod.ext_iff]
    have hc : ∀ x : {g : H × K // g ≠ 1}, (OMA.S_mo_202601.commGraph (H × K)).Reachable x p0 := by
      rintro ⟨⟨h, k⟩, hx⟩
      by_cases hh : h = 1
      · subst hh
        apply key
        simp [p0]
      · have h1 : (h, (1 : K)) ≠ 1 := fun e => hh (congrArg Prod.fst e)
        have r1 : (OMA.S_mo_202601.commGraph (H × K)).Reachable ⟨(h, k), hx⟩ ⟨(h, 1), h1⟩ := by
          apply key
          simp [Prod.ext_iff]
        have r2 : (OMA.S_mo_202601.commGraph (H × K)).Reachable (⟨(h, 1), h1⟩ : {g : H × K // g ≠ 1}) q0 := by
          apply key
          simp [q0, Prod.ext_iff]
        exact r1.trans (r2.trans hpq.symm)
    haveI : Nonempty {g : H × K // g ≠ 1} := ⟨p0⟩
    exact ⟨fun u v => (hc u).trans (hc v).symm⟩
