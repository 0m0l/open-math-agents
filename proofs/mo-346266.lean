import OMAStatements.S_mo_346266
import Mathlib.Tactic

open OMA.S_mo_346266

def W45q : QuiverData 1 := fun _ _ => 0

def W45P : Rep ℚ W45q where
  dim := fun _ => 1
  arrow := fun a => Fin.elim0 a

def W45Z : Rep ℚ W45q where
  dim := fun _ => 0
  arrow := fun a => Fin.elim0 a

lemma W45_arrow_eq {X Y : Rep ℚ W45q} (e e' : ArrowMaps X Y) : e = e' := by
  funext i j a
  exact Fin.elim0 a

lemma W45_hom_Z_eq {W : Rep ℚ W45q} (f g : Hom W W45Z) : f = g := by
  cases f with
  | mk fv fc =>
    cases g with
    | mk gv gc =>
      have : fv = gv := by
        funext i
        apply LinearMap.ext
        intro x
        funext k
        exact Fin.elim0 k
      subst this
      rfl

lemma W45_tau : Tau W45P W45Z := by
  refine ⟨⟨0, fun _ => rfl⟩, fun W t => ?_⟩
  refine ⟨⟨fun _ => 0, fun a => Fin.elim0 a⟩, ?_, ?_⟩
  · intro e
    have h1 : e = boundary W45P W 0 := W45_arrow_eq _ _
    rw [h1, t.2]
    rfl
  · intro g _
    exact W45_hom_Z_eq _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346266.main) := by
  intro h
  have hac : Acyclic W45q := by
    have key : ∀ a b, Relation.TransGen (fun i j => 0 < W45q i j) a b → False := by
      intro a b hab
      induction hab with
      | single h => exact lt_irrefl 0 h
      | tail _ h _ => exact lt_irrefl 0 h
    intro i hi
    exact key i i hi
  have hpre : Preprojective W45P :=
    ⟨1, W45Z, ⟨W45P, rfl, W45_tau⟩, fun i => by
      show Subsingleton (Fin 0 → ℚ)
      infer_instance⟩
  obtain ⟨s, P', Y, hs, _, hit, f, hf⟩ := h ℚ 1 W45q hac W45P hpre 1
  cases s with
  | zero => omega
  | succ s =>
    obtain ⟨Z, _, ℓ, hℓ⟩ := hit
    obtain ⟨g, _, hg⟩ := hℓ Y ⟨0, fun _ => rfl⟩
    have hz : ∀ (g' : Hom Y Y), g' = g := by
      intro g'
      apply hg
      intro e
      have h1 : (fun i j a => (e i j a).comp (g'.vertex i)) = boundary Y Z 0 :=
        W45_arrow_eq _ _
      rw [h1, ℓ.2]
      rfl
    have hid : (⟨fun _ => LinearMap.id, fun a => Fin.elim0 a⟩ : Hom Y Y) =
        ⟨fun _ => 0, fun a => Fin.elim0 a⟩ := by
      rw [hz ⟨fun _ => LinearMap.id, fun a => Fin.elim0 a⟩,
        hz ⟨fun _ => 0, fun a => Fin.elim0 a⟩]
    have hall : ∀ x : Y.space 0, x = 0 := by
      intro x
      have := congrArg (fun H : Hom Y Y => H.vertex 0 x) hid
      simpa using this
    have h2 := hf 0 (a₁ := fun _ => 1) (a₂ := 0) (by rw [hall (f.vertex 0 _), hall (f.vertex 0 _)])
    have h3 := congrFun h2 (⟨0, by simp [W45P]⟩ : Fin (W45P.dim 0))
    simp at h3
