import OMAStatements.S_mo_510536
import Mathlib

-- ID: mo-510536
-- UTC: 2026-12-23T05:15:17Z
-- SHA: 30df327bf5e1e06c15504216b234eb3fbcacbd77
-- Model: GPT-6

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510536.main) := by
  intro h
  let D := TopCat.of (ULift Bool)
  let X := TopCat.toSSet.obj D
  let Y : SSet := Δ[0]
  let f : X ⟶ Y := SSet.stdSimplex.isTerminalObj₀.from X
  let c (b : Bool) : SSet.toTop.obj Y ⟶ D :=
    TopCat.ofHom (ContinuousMap.const _ (ULift.up b))
  let a (b : Bool) : Y ⟶ X := sSetTopAdj.homEquiv Y D (c b)
  specialize h X Y f (by
    intro n
    refine ⟨0, fun b => ⟨b ≫ a false, 0, fun _ => b, le_rfl, ?_, rfl, fun i => Fin.elim0 i⟩⟩
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (ULift Unit)
  let F : (ULift Unit) → SSet := fun _ => X
  let G : (ULift Unit) → SSet := fun _ => Y
  let g := Limits.Pi.map (f := F) (g := G) (fun _ => f)
  let s (b : Bool) : Y ⟶ ∏ᶜ F := Limits.Pi.lift (fun _ => a b)
  have he : s false ≫ g = s true ≫ g := by
    apply Limits.Pi.hom_ext
    intro i
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let z : SSet.toTop.obj Y := default
  let x (b : Bool) := SSet.toTop.map (s b) z
  have hj : Joined (x false) (x true) := by
    apply h.2.1
    have e : SSet.toTop.map g (x false) = SSet.toTop.map g (x true) := by
      have t := congrArg (fun k => SSet.toTop.map k) he
      simp only [Functor.map_comp] at t
      exact congrArg (fun k => k z) t
    change Joined (SSet.toTop.map g (x false)) (SSet.toTop.map g (x true))
    rw [e]
  let r := SSet.toTop.map (Limits.Pi.π F (ULift.up ())) ≫ sSetTopAdj.counit.app D
  have hr (b : Bool) : r (x b) = ULift.up b := by
    have t : SSet.toTop.map (s b) ≫ r = c b := by
      dsimp only [r]
      rw [← Category.assoc, ← Functor.map_comp]
      have hs : s b ≫ Limits.Pi.π F (ULift.up ()) = a b := Limits.Pi.lift_π _ _
      rw [hs]
      have ht := (sSetTopAdj.homEquiv Y D).symm_apply_apply (c b)
      rw [sSetTopAdj.homEquiv_counit] at ht
      exact ht
    exact congrArg (fun k => k z) t
  let : DiscreteTopology ((𝟭 TopCat).obj D) := inferInstanceAs (DiscreteTopology (ULift Bool))
  obtain ⟨p⟩ := hj.map r.hom.continuous
  have eq := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    p.continuous (x := 0) (y := 1)
  rw [p.source, p.target, hr, hr] at eq
  cases eq
