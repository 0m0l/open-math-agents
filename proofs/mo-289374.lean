import OMAStatements.S_mo_289374
import Mathlib

-- Problem: mo-289374
-- Upstream: https://mathoverflow.net/questions/289374
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_289374.main := by
  intro X Y _ m r C
  obtain ⟨ρ, hρ⟩ : ∃ ρ : X → ℕ, ∀ x, ρ x = (letI := C.field x; (C.A x).rank) :=
    ⟨_, fun _ => rfl⟩
  have hs : ∀ x, OMA.S_mo_289374.stabilizer C x = r - ρ x := by
    intro x
    rw [hρ]
    rfl
  have hle : ∀ x, ρ x ≤ r := by
    intro x
    rw [hρ]
    let _ := C.field x
    exact (C.A x).rank_le_width
  have hmono : ∀ y z : Y, y ∈ closure ({z} : Set Y) → ρ (C.π y) ≤ ρ (C.π z) := by
    intro y z h
    rw [hρ, hρ]
    exact C.rankMono y z h
  have hT : ∀ x, (letI := C.field x; (C.A x).transpose.rank) = ρ x := by
    intro x
    rw [hρ]
    let _ := C.field x
    exact Matrix.rank_transpose (C.A x)
  have hfb : ∀ y, C.dim y + ρ (C.π y) ≤ C.baseDim (C.π y) + m := by
    intro y
    rw [← hT]
    exact C.fiberBound y
  have hfg : ∀ x, ∃ y, C.π y = x ∧ C.dim y + ρ x = C.baseDim x + m := by
    intro x
    rw [← hT]
    exact C.fiberGeneric x
  constructor
  · intro hV y
    obtain ⟨z, hz, hyz⟩ := C.cover y
    refine closure_mono ?_ hyz
    intro w hw
    obtain rfl : w = z := hw
    by_contra hne
    have hne' : OMA.S_mo_289374.stabilizer C (C.π w) ≠ 0 := hne
    have h1 := hV _ (Nat.pos_of_ne_zero hne') _ rfl
    rw [hs] at h1 hne'
    have h2 := C.height w hz
    have h3 := hfb w
    have h4 := hle (C.π w)
    have h5 := C.baseLe (C.π w)
    omega
  · intro hD n hn x hx
    obtain ⟨y, rfl, hy⟩ := hfg x
    have hcl : IsClosed (⋃ z ∈ C.generic ∩ {z | OMA.S_mo_289374.stabilizer C (C.π z) = 0},
        closure ({z} : Set Y)) :=
      (C.finite.subset Set.inter_subset_left).isClosed_biUnion fun _ _ => isClosed_closure
    have hsub : {y : Y | OMA.S_mo_289374.stabilizer C (C.π y) = 0} ⊆
        ⋃ z ∈ C.generic ∩ {z | OMA.S_mo_289374.stabilizer C (C.π z) = 0},
        closure ({z} : Set Y) := by
      intro s hs0
      obtain ⟨z, hz, hsz⟩ := C.cover s
      have h1 := hmono s z hsz
      have hs0' : OMA.S_mo_289374.stabilizer C (C.π s) = 0 := hs0
      have hz0 : OMA.S_mo_289374.stabilizer C (C.π z) = 0 := by
        rw [hs] at hs0' ⊢
        omega
      exact Set.mem_biUnion (x := z) ⟨hz, hz0⟩ hsz
    have hmem := closure_minimal hsub hcl (hD y)
    obtain ⟨z, ⟨_, hz0⟩, hyz⟩ := Set.mem_iUnion₂.1 hmem
    have hz0' : OMA.S_mo_289374.stabilizer C (C.π z) = 0 := hz0
    have hne : y ≠ z := by
      rintro rfl
      omega
    have h1 := C.drop y z hyz hne
    have h2 := hfb z
    have h3 := C.baseLe (C.π z)
    have h4 := hle (C.π z)
    have h5 := hle (C.π y)
    rw [hs] at hz0' hx
    omega
