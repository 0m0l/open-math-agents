import OMAStatements.S_mo_500224
import Mathlib

-- Problem: mo-500224
-- Upstream: https://mathoverflow.net/questions/500224
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_500224.main := by
  intro P hpair hunif
  obtain ⟨s, hs⟩ := hpair
  obtain ⟨r, hr, hall⟩ := hunif
  have side (t : {t // t ∈ P.sides}) {z : UpperHalfPlane} (hz : z ∈ t.val) :
      z ∈ frontier P.region := by
    rw [P.frontier_eq]
    exact Set.mem_iUnion₂.mpr ⟨t.val, t.property, hz⟩
  have ends {a b : P.Point} (h : P.Step a b) :
      a.2.val ∈ frontier P.region ∧ b.2.val ∈ frontier P.region := by
    obtain ⟨t, ht, _, he⟩ := h
    refine ⟨side t ht, ?_⟩
    rw [he]
    exact side ⟨_, P.image_is_side t⟩ (Set.mem_image_of_mem _ ht)
  obtain ⟨y, hy⟩ := P.nonempty_side s.val s.property
  have yc := (side s hy).1
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp yc r hr
  let X : ↥(closure P.region) := ⟨x, subset_closure hx⟩
  let c : P.Point := (1, X)
  have outside : c.2.val ∉ frontier P.region :=
    fun h => h.2 (P.isOpen_region.interior_eq.symm ▸ hx : x ∈ interior P.region)
  have inv {a b : P.Point} (h : Relation.EqvGen P.Step a b) : a = c ↔ b = c := by
    induction h with
    | rel a b hab =>
      exact iff_of_false (fun e => outside (e ▸ (ends hab).1))
        (fun e => outside (e ▸ (ends hab).2))
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  have yb : y ∈ Metric.ball X.val r := Metric.mem_ball.mpr hdist
  obtain ⟨a, ha⟩ := (hall X).2.2 y yb
  let b : P.Point := (1, ⟨y, yc⟩)
  have hab : Relation.EqvGen P.Step a b := by
    change b ∈ P.glueClass a
    rw [← ha]
    exact ⟨⟨c, Relation.EqvGen.refl _, rfl, yb⟩, rfl⟩
  have ht := side ⟨_, P.image_is_side s⟩ (Set.mem_image_of_mem _ hy)
  let g : P.group := ⟨P.pair s, Subgroup.subset_closure ⟨s, rfl⟩⟩
  let d : P.Point := (g⁻¹, ⟨P.pair s y, ht.1⟩)
  have hbd : P.Step b d := ⟨s, hy, (one_mul _).symm, rfl⟩
  have hd : d ∈ P.glueClass a := Relation.EqvGen.trans _ _ _ hab (.rel _ _ hbd)
  rw [← ha] at hd
  obtain ⟨u, hu, he, _⟩ := hd.1
  have eu : u = c := (inv hu).mp rfl
  rw [eu] at he
  have eg : g⁻¹ = 1 := he
  exact hs (congrArg Subtype.val (inv_eq_one.mp eg))
