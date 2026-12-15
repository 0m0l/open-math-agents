import OMAStatements.S_mo_331197

/-!
Proof of `OMA.S_mo_331197.main` (MathOverflow 331197).
Credit: @yhay81
-/

open OMA.S_mo_331197

private lemma llp_of_inj_surj {A B X Y : Type} {i : A → B} {p : X → Y}
    (hi : Function.Injective i) (hp : Function.Surjective p) : HasLLP i p := by
  intro u v hsq
  classical
  let l : B → X := fun b =>
    if h : ∃ a : A, i a = b then u h.choose else (hp (v b)).choose
  refine ⟨l, ?_, ?_⟩
  · funext a
    have hex : ∃ a' : A, i a' = i a := ⟨a, rfl⟩
    simp only [Function.comp_apply, l, dif_pos hex]
    exact congrArg u (hi hex.choose_spec)
  · funext b
    simp only [Function.comp_apply, l]
    by_cases hex : ∃ a : A, i a = b
    · rw [dif_pos hex]
      have h1 := congrFun hsq hex.choose
      simp only [Function.comp_apply] at h1
      rw [h1, hex.choose_spec]
    · rw [dif_neg hex]
      exact (hp (v b)).choose_spec

theorem OMA.solution : type_of% @OMA.S_mo_331197.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B i
    constructor
    · intro hi X Y p hp
      exact llp_of_inj_surj hi hp
    · intro hllp a₁ a₂ heq
      have hsurj : Function.Surjective (fun _ : A => PUnit.unit) := fun _ => ⟨a₁, rfl⟩
      obtain ⟨l, hli, -⟩ := hllp A PUnit (fun _ => PUnit.unit) hsurj id (fun _ => PUnit.unit) rfl
      have h1 : l (i a₁) = a₁ := congrFun hli a₁
      have h2 : l (i a₂) = a₂ := congrFun hli a₂
      rw [← h1, heq, h2]
  · intro X Y p
    constructor
    · intro hp A B i hi
      exact llp_of_inj_surj hi hp
    · intro hllp y
      have hinj : Function.Injective (PEmpty.elim : PEmpty → Y) := fun a => a.elim
      obtain ⟨l, -, hpl⟩ := hllp PEmpty Y PEmpty.elim hinj PEmpty.elim id (funext fun a => a.elim)
      exact ⟨l y, congrFun hpl y⟩
  · intro X Y f
    refine ⟨X ⊕ Y, Sum.inl, Sum.elim f id, fun _ _ h => Sum.inl.inj h,
      fun y => ⟨Sum.inr y, rfl⟩, rfl⟩
