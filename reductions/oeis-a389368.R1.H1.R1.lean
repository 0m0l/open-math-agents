import OMAReductions.R_oeis_a389368_R1

/-!
Every starting value in [1,100] enters one of thirteen forward orbits.
The 54 starting values that reach 1 do so in at most 20 iterations.
The remaining 46 enter one of the twelve listed orbits in at most 66 iterations.
-/
namespace OMA.R_oeis_a389368_R1_H1_R1

open OMA.S_oeis_a389368

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem cover (i : Fin 100) :
    ∃ k : ℕ, a^[k] (i.val+1) = 1 ∨ a^[k] (i.val+1) ∈ [38,49,58,66,86,88,97] ∨
      a^[k] (i.val+1) ∈ [313,523,553,613,673] := by
  let jumps : List ℕ := [0,6,1,2,7,10,1,9,2,13,6,7,5,2,1,14,4,37,3,17,5,7,2,13,12,22,7,6,8,8,4,18,1,5,10,4,16,0,1,24,3,1,9,4,17,39,9,9,0,9,2,1,8,16,5,66,10,0,13,2,11,22,6,25,33,0,3,3,4,1,7,4,12,1,5,8,19,17,1,10,4,1,2,14,6,0,1,0,12,1,15,10,20,9,14,3,0,16,4,13]
  have h : ∀ j : Fin 100,
      let y := a^[jumps[j.val]?.getD 0] (j.val+1)
      y = 1 ∨ y ∈ [38,49,58,66,86,88,97] ∨ y ∈ [313,523,553,613,673] := by
    unfold jumps
    decide +kernel
  exact ⟨_, h i⟩

/-- The seven representative orbits with starting value at most 100. -/
def H1 : Prop := ∀ r ∈ ([38,49,58,66,86,88,97] : List ℕ), ∃ m : ℕ, a^[m] r = 1

/-- The five larger common orbit values. -/
def H2 : Prop := ∀ r ∈ ([313,523,553,613,673] : List ℕ), ∃ m : ℕ, a^[m] r = 1

theorem main : H1 → H2 → OMA.R_oeis_a389368_R1.H1 := by
  intro h₁ h₂ n hbound hpos
  have hi : n-1 < 100 := by omega
  obtain ⟨k, hk⟩ := cover ⟨n-1, hi⟩
  simp only [Nat.sub_add_cancel hpos] at hk
  rcases hk with h | h | h
  · exact ⟨k, h⟩
  · obtain ⟨m, hm⟩ := h₁ _ h
    exact ⟨m+k, by simpa only [Function.iterate_add_apply] using hm⟩
  · obtain ⟨m, hm⟩ := h₂ _ h
    exact ⟨m+k, by simpa only [Function.iterate_add_apply] using hm⟩


/-- The reduction also preserves necessity. Each larger representative is the first iterate
of the corresponding seed in the list 42, 70, 74, 82, 90. -/
theorem necessary (h : OMA.R_oeis_a389368_R1.H1) : H1 ∧ H2 := by
  have forward {n : ℕ} (hn : ∃ m : ℕ, a^[m] n = 1) : ∃ m : ℕ, a^[m] (a n) = 1 := by
    obtain ⟨m, hm⟩ := hn
    use m
    calc
      a^[m] (a n) = a^[m+1] n := (Function.iterate_succ_apply a m n).symm
      _ = a (a^[m] n) := Function.iterate_succ_apply' a m n
      _ = 1 := by rw [hm]; decide +kernel
  constructor
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h _ (by decide) (by decide)
  · intro r hr
    have imgs : ([313,523,553,613,673] : List ℕ) = [42,70,74,82,90].map a := by decide +kernel
    rw [imgs, List.mem_map] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    apply forward
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact h _ (by decide) (by decide)

end OMA.R_oeis_a389368_R1_H1_R1
