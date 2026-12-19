import OMAStatements.S_mo_149802
open OMA.S_mo_149802
namespace OMAAux_S_mo_149802

theorem main_aux : ∀ (α : Type) (L : Language α),
    (∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ), M.accepts = L) ↔
      ∃ r : List α → List α → Prop, Equivalence r ∧
        (∀ x y u v : List α, r u v → r (x ++ u ++ y) (x ++ v ++ y)) ∧
        Finite (Quot r) ∧ (∀ u v : List α, r u v → (u ∈ L ↔ v ∈ L))  := by
  intro α L
  constructor
  · rintro ⟨σ, _, M, rfl⟩
    let r : List α → List α → Prop := fun u v => ∀ q : σ, M.evalFrom q u = M.evalFrom q v
    have eqv : Equivalence r := ⟨fun _ _ => rfl, fun h q => (h q).symm, fun h h' q => (h q).trans (h' q)⟩
    refine ⟨r, eqv, ?_, ?_, ?_⟩
    · intro x y u v h q
      simp only [DFA.evalFrom_of_append]
      rw [h]
    · let F : Quot r → σ → σ := Quot.lift (fun u q => M.evalFrom q u) fun u v h => funext h
      refine Finite.of_injective F fun a b h => ?_
      induction a using Quot.ind with
      | mk u =>
        induction b using Quot.ind with
        | mk v => exact Quot.sound fun q => congrFun h q
    · intro u v h
      show M.evalFrom M.start u ∈ M.accept ↔ M.evalFrom M.start v ∈ M.accept
      rw [h]
  · rintro ⟨r, eqv, hc, hf, hL⟩
    have : Fintype (Quot r) := Fintype.ofFinite _
    let M : DFA α (Quot r) :=
      { step := fun q a => Quot.lift (fun u => Quot.mk r (u ++ [a]))
          (fun u v h => Quot.sound (by simpa using hc [] [a] u v h)) q
        start := Quot.mk r []
        accept := {q | Quot.lift (fun u => u ∈ L) (fun u v h => propext (hL u v h)) q} }
    have ev : ∀ w : List α, M.eval w = Quot.mk r w := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w a ih =>
        rw [DFA.eval_append_singleton, ih]
    refine ⟨Quot r, inferInstance, M, ?_⟩
    ext w
    rw [DFA.mem_accepts, ev]
    rfl
end OMAAux_S_mo_149802

theorem OMA.solution : type_of% @OMA.S_mo_149802.main := by exact @OMAAux_S_mo_149802.main_aux
