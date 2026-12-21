import OMAStatements.S_mo_49289
import Mathlib

open Set Topology Filter
open scoped unitInterval
open OMA.S_mo_49289

private def inc : C(Unit, Bool) := ⟨fun _ => false, continuous_const⟩

private theorem inc_hep : Hurewicz inc := by
  intro Z _ f h hh
  refine ⟨⟨fun p => if p.1 = false then h ((), p.2) else f p.1, ?_⟩, ?_, ?_⟩
  · apply Continuous.if
    · intro p hp
      have hc : IsClopen {p : Bool × I | p.1 = false} := (isClopen_discrete ({false} : Set Bool)).preimage (continuous_fst (X := Bool) (Y := I))
      rw [hc.frontier_eq] at hp
      exact False.elim hp
    · fun_prop
    · fun_prop
  · intro x
    cases x <;> simp [inc, hh ()]
  · intro a t
    cases a
    rfl

private def toMap (f : ℕ → Bool) : C(ℕ, Bool) := ⟨f, continuous_of_discreteTopology⟩

private theorem continuous_toMap : Continuous toMap := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_prod_of_discrete_right.mpr
  intro n
  exact continuous_apply n

private instance : CompactSpace C(ℕ, Bool) := by
  have hs : Function.Surjective toMap := fun f => ⟨f, ContinuousMap.ext fun _ => rfl⟩
  constructor
  have hc := isCompact_univ.image continuous_toMap
  simpa only [image_univ, hs.range_eq] using hc

private theorem cg_compact (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    CompactlyGenerated X := by
  intro s hs
  exact hs X (ContinuousMap.id X)

private theorem cg_discrete (X : Type) [TopologicalSpace X] [DiscreteTopology X] :
    CompactlyGenerated X := fun s _ => isClosed_discrete s

private def c : C(ℕ, Bool) := ContinuousMap.const _ false
private def a₀ : C(ℕ, Unit) := ContinuousMap.const _ ()
private abbrev B := C(ℕ, Bool)
private abbrev Z := {p : B × I // p.1 = c ∨ p.2 = 0}

private theorem not_hep : ¬ Hurewicz (postcomp (Y := ℕ) inc) := by
  intro hep
  let f : C(B, Z) := ⟨fun b => ⟨(b, 0), Or.inr rfl⟩, by fun_prop⟩
  let h : C(C(ℕ, Unit) × I, Z) := ⟨fun p => ⟨(c, p.2), Or.inl rfl⟩, by fun_prop⟩
  have hc (a : C(ℕ, Unit)) : postcomp inc a = c := rfl
  obtain ⟨H, H0, H1⟩ := hep Z f h (fun a => by apply Subtype.ext; rw [hc]; rfl)
  have fixed (b : B) (t : I) : (H (b, t)).val.1 = b := by
    ext n
    let g : I → Bool := fun s => (H (b, s)).val.1 n
    have hg : Continuous g := by dsimp [g]; fun_prop
    have eq : g t = g 0 := (isPreconnected_univ.image g hg.continuousOn).subsingleton
      (mem_image_of_mem g (mem_univ t)) (mem_image_of_mem g (mem_univ 0))
    exact eq.trans (congrArg (fun z : Z => z.val.1 n) (H0 b))
  have op : IsOpen ({c} : Set B) := by
    have cont : Continuous (fun b : B => (H (b, 1)).val.2) := by fun_prop
    convert (isClosed_singleton (x := (0 : I))).isOpen_compl.preimage cont using 1
    ext b
    change b = c ↔ (H (b, 1)).val.2 ≠ 0
    constructor
    · rintro rfl
      have e := congrArg (fun z : Z => z.val.2) (H1 a₀ 1)
      change (H (c, 1)).val.2 = 1 at e
      simp [e]
    · intro hn
      rcases (H (b, 1)).property with he | hz
      · exact (fixed b 1).symm.trans he
      · exact False.elim (hn hz)
  have op' : IsOpen (toMap ⁻¹' {c}) := op.preimage continuous_toMap
  let seq : ℕ → ℕ → Bool := fun k n => if n = k then true else false
  have lim : Tendsto seq atTop (𝓝 (fun _ : ℕ => false)) := by
    apply tendsto_pi_nhds.mpr
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop n] with k hk
    simp [seq, Ne.symm hk]
  have hm : ∀ᶠ k in atTop, seq k ∈ toMap ⁻¹' {c} :=
    lim.eventually (op'.mem_nhds (by rfl))
  obtain ⟨k, hk⟩ := hm.exists
  have he := congrArg (fun g : C(ℕ, Bool) => g k) hk
  simp [seq, toMap, c] at he

theorem OMA.solution : type_of% @OMA.S_mo_49289.main := by
  intro all
  have : CompactSpace C(ℕ, Unit) := by apply Finite.compactSpace
  exact not_hep (all Unit Bool ℕ inc (cg_compact _) (cg_compact _) (cg_discrete _)
    (cg_compact _) (cg_compact _) inc_hep)
