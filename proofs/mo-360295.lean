import OMAStatements.S_mo_360295

open OMA.S_mo_360295

namespace OMA.P_mo_360295

def word : FreeGroup Bool :=
  FreeGroup.of false * FreeGroup.of true *
    (FreeGroup.of false)⁻¹ * (FreeGroup.of true)⁻¹

lemma word_ne_one : word ≠ 1 := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let φ : FreeGroup Bool →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift (fun x => if x then b else a)
  intro he
  have hm := congrArg (fun x => φ x) he
  change φ word = φ 1 at hm
  have hp : a * b * a⁻¹ * b⁻¹ = 1 := by
    simpa [φ, word] using hm
  have hx := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hp
  change (2 : Fin 3) = 0 at hx
  exact (by decide : (2 : Fin 3) ≠ 0) hx

end OMA.P_mo_360295

open OMA.P_mo_360295

theorem OMA.solution : type_of% @OMA.S_mo_360295.main := by
  let f : EdgeMap := fun i => if i = 0 then word else 1
  let g : EdgeMap := fun _ => 1
  refine ⟨f, g, 0, ?_, ?_, ?_⟩
  · intro c
    ext i
    simp [pull₀]
  · intro w
    ext i
    by_cases hi : i = 0 <;>
      simp [pull₁, f, g, hi, delta, word] <;> omega
  · intro hc
    have hf : loop f = word := by simp (discharger := decide) [loop, f]
    have hg : loop g = 1 := by simp [loop, g]
    rw [hf, hg] at hc
    exact word_ne_one (isConj_one_left.mp hc)
