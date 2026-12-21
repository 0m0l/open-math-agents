import OMAStatements.S_mo_256170

section

open Classical

theorem OMA.solution : type_of% @OMA.S_mo_256170.main := by
  intro Prov HasProofOfBot hcons hgodel hmp f M T hMf
  let M' : ℕ → ℕ := fun x => if HasProofOfBot x then f x + 1 else M x
  let T' : ℕ → ℕ := fun x => x + T x
  refine ⟨M', T', ?_, fun _ => rfl, ?_⟩
  · intro x
    simp [M', hcons x, hMf x]
  · intro hprov
    apply hgodel
    refine hmp (∀ x, M' x = f x) (∀ n, ¬ HasProofOfBot n) ?_ hprov
    intro hM' n hbot
    have h1 := hM' n
    simp only [M', if_pos hbot] at h1
    omega

end
