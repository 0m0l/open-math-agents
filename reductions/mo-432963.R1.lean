import OMAStatements.S_mo_432963
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fin.VecNotation

/- Credit: @bigdegenenergy. -/
namespace OMA.R_mo_432963_R1

open OMA.S_mo_432963 (IsTarskiPlane SegmentCircle CircleCircle)

/-- Circle-circle for the real Euclidean plane and all relational copies of it.
No segment-circle hypothesis is needed in this case. -/
def H1 : Prop :=
  ∀ (P : Type) (B : P → P → P → Prop) (C : P → P → P → P → Prop),
    (∃ e : P ≃ EuclideanSpace ℝ (Fin 2),
      (∀ x y z, B x y z ↔ Wbtw ℝ (e x) (e y) (e z)) ∧
      (∀ x y z w, C x y z w ↔ dist (e x) (e y) = dist (e z) (e w))) →
    CircleCircle B C

/-- The remaining Tarski planes: circle-circle under segment-circle when there
is no relational isomorphism to the standard real Euclidean plane. It suffices
 to state this in `Type`: a failure in any universe would persist in a countable
 subplane containing the given configuration and closed under the existential axioms. -/
def H2 : Prop :=
  ∀ (P : Type) (B : P → P → P → Prop) (C : P → P → P → P → Prop),
    IsTarskiPlane B C → SegmentCircle B C →
    (¬ ∃ e : P ≃ EuclideanSpace ℝ (Fin 2),
      (∀ x y z, B x y z ↔ Wbtw ℝ (e x) (e y) (e z)) ∧
      (∀ x y z w, C x y z w ↔ dist (e x) (e y) = dist (e z) (e w))) →
    CircleCircle B C

/-- Use the intermediate value theorem on the circle centered at `e a`,
including the radius-zero case. -/
theorem real_plane_case : H1 := by
  intro P B C hmodel a c r x y p q hxr hry hpx hqy hpq
  obtain ⟨e, heb, hec⟩ := hmodel
  let S := Metric.sphere (e a) (dist (e a) (e p))
  have hrank : Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    apply (Module.rank_eq_ofNat_iff_finrank_eq_ofNat 2).2
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hS : IsPreconnected S := isPreconnected_sphere (by rw [hrank]; norm_num) _ _
  have hp : e p ∈ S := Metric.mem_sphere'.2 rfl
  have hq : e q ∈ S := Metric.mem_sphere'.2 ((hec a p a q).1 hpq).symm
  have hx : dist (e c) (e x) + dist (e x) (e r) = dist (e c) (e r) :=
    ((heb c x r).1 hxr).dist_add_dist
  have hy : dist (e c) (e r) + dist (e r) (e y) = dist (e c) (e y) :=
    ((heb c r y).1 hry).dist_add_dist
  have hl : dist (e c) (e p) ≤ dist (e c) (e r) := by
    rw [(hec c p c x).1 hpx, ← hx]
    exact le_add_of_nonneg_right dist_nonneg
  have hu : dist (e c) (e r) ≤ dist (e c) (e q) := by
    rw [(hec c q c y).1 hqy, ← hy]
    exact le_add_of_nonneg_right dist_nonneg
  have hf : Continuous (fun w : EuclideanSpace ℝ (Fin 2) => dist (e c) w) :=
    continuous_const.dist continuous_id
  obtain ⟨w, hw, hwc⟩ := hS.intermediate_value hp hq hf.continuousOn
    (show dist (e c) (e r) ∈ Set.Icc (dist (e c) (e p)) (dist (e c) (e q)) from ⟨hl, hu⟩)
  refine ⟨e.symm w, (hec a (e.symm w) a p).2 ?_, (hec c (e.symm w) c r).2 ?_⟩
  · rw [e.apply_symm_apply]
    exact Metric.mem_sphere'.1 hw
  · rw [e.apply_symm_apply]
    exact hwc

universe u

private theorem countable_closure {P : Type u} (s : Set P) (hs : s.Countable)
    (F : Fin 3 → (Fin 6 → P) → P) :
    ∃ t : Set P, t.Countable ∧ s ⊆ t ∧
      ∀ (j : Fin 3) (a : Fin 6 → P), (∀ i, a i ∈ t) → F j a ∈ t := by
  classical
  let step (t : Set P) := t ∪ Set.range (fun a : Fin 3 × (Fin 6 → t) =>
    F a.1 (fun i => (a.2 i).1))
  let T (n : ℕ) := step^[n] s
  have hzero : T 0 = s := rfl
  have hsucc (n : ℕ) : T (n + 1) = step (T n) := Function.iterate_succ_apply' _ _ _
  have hcount (n : ℕ) : (T n).Countable := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [hsucc]
      let _ : Countable (T n) := ih
      exact ih.union (Set.countable_range _)
  have hmono : Monotone T := monotone_nat_of_le_succ fun n => by
    rw [hsucc]
    exact fun _ h => Or.inl h
  refine ⟨⋃ n, T n, Set.countable_iUnion hcount, ?_, ?_⟩
  · rw [← hzero]
    exact Set.subset_iUnion T 0
  · intro j a ha
    have ha' : ∀ i, ∃ n, a i ∈ T n := fun i => Set.mem_iUnion.1 (ha i)
    choose k hk using ha'
    let N := Finset.univ.sup k
    have hN (i : Fin 6) : a i ∈ T N :=
      hmono (Finset.le_sup (f := k) (Finset.mem_univ i)) (hk i)
    apply Set.mem_iUnion.2
    refine ⟨N + 1, ?_⟩
    rw [hsucc]
    exact Or.inr ⟨(j, fun i => ⟨a i, hN i⟩), rfl⟩

private theorem transfer_small_planes {P : Type u}
    {B : P → P → P → Prop} {C : P → P → P → P → Prop}
    (hsmall : ∀ (Q : Type) (BQ : Q → Q → Q → Prop) (CQ : Q → Q → Q → Q → Prop),
      IsTarskiPlane BQ CQ → SegmentCircle BQ CQ → CircleCircle BQ CQ)
    (hplane : IsTarskiPlane B C) (hseg : SegmentCircle B C) : CircleCircle B C := by
  classical
  intro a c r x y p q hxr hry hpx hqy hpq
  obtain ⟨d, e, f, hdef⟩ := hplane.lowerDimension
  choose W₀ hW₀ using hplane.segmentConstruction
  have existsW₁ (a b c p q : P) : ∃ z, B a p c → B b q c → B p z b ∧ B q z a := by
    by_cases h : B a p c ∧ B b q c
    · obtain ⟨z, hz⟩ := hplane.innerPasch _ _ _ _ _ h.1 h.2
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨a, fun ha hb => (h ⟨ha, hb⟩).elim⟩
  have existsW₂ (c r x y p q : P) :
      ∃ z, B c x r → B c r y → C c p c x → C c q c y → B p z q ∧ C c z c r := by
    by_cases h : B c x r ∧ B c r y ∧ C c p c x ∧ C c q c y
    · obtain ⟨z, hz⟩ := hseg c r x y p q h.1 h.2.1 h.2.2.1 h.2.2.2
      exact ⟨z, fun _ _ _ _ => hz⟩
    · exact ⟨c, fun h₁ h₂ h₃ h₄ => (h ⟨h₁, h₂, h₃, h₄⟩).elim⟩
  choose W₁ hW₁ using existsW₁
  choose W₂ hW₂ using existsW₂
  let F : Fin 3 → (Fin 6 → P) → P :=
    ![fun v => W₀ (v 0) (v 1) (v 2) (v 3), fun v => W₁ (v 0) (v 1) (v 2) (v 3) (v 4),
      fun v => W₂ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)]
  let v : Fin 10 → P := ![a, c, r, x, y, p, q, d, e, f]
  obtain ⟨t, ht, hvt, hF⟩ := countable_closure (Set.range v) (Set.countable_range _) F
  obtain ⟨code, hcode⟩ := Set.countable_iff_exists_injective.1 ht
  let Q := Set.range code
  let E : Q ≃ t := (Equiv.ofInjective code hcode).symm
  let g (z : Q) : P := (E z).1
  have hg : Function.Injective g := Subtype.val_injective.comp E.injective
  have into (w : P) (hw : w ∈ t) : ∃ z : Q, g z = w :=
    ⟨E.symm ⟨w, hw⟩, by simp [g]⟩
  choose b hb using fun i : Fin 10 => into (v i) (hvt (Set.mem_range_self i))
  have closed (j : Fin 3) (w : Fin 6 → Q) : ∃ z : Q, g z = F j (g ∘ w) :=
    into _ (hF j _ fun i => (E (w i)).2)
  let BQ (a b c : Q) := B (g a) (g b) (g c)
  let CQ (a b c d : Q) := C (g a) (g b) (g c) (g d)
  have hQ : IsTarskiPlane BQ CQ := {
    congruenceReversal a b := hplane.congruenceReversal (g a) (g b)
    congruenceTransitivity _ _ _ _ _ _ h₁ h₂ :=
      hplane.congruenceTransitivity _ _ _ _ _ _ h₁ h₂
    congruenceIdentity _ _ _ h := hg (hplane.congruenceIdentity _ _ _ h)
    segmentConstruction a b c q := by
      obtain ⟨z, hz⟩ := closed 0 ![a, b, c, q, q, q]
      change g z = W₀ (g a) (g b) (g c) (g q) at hz
      refine ⟨z, ?_⟩
      change B (g q) (g a) (g z) ∧ C (g a) (g z) (g b) (g c)
      rw [hz]
      exact hW₀ _ _ _ _
    fiveSegments _ _ _ _ _ _ _ _ hab h₁ h₂ h₃ h₄ h₅ h₆ :=
      hplane.fiveSegments _ _ _ _ _ _ _ _ (fun h => hab (hg h)) h₁ h₂ h₃ h₄ h₅ h₆
    betweennessIdentity _ _ h := hg (hplane.betweennessIdentity _ _ h)
    innerPasch a b c p q h₁ h₂ := by
      obtain ⟨z, hz⟩ := closed 1 ![a, b, c, p, q, q]
      change g z = W₁ (g a) (g b) (g c) (g p) (g q) at hz
      refine ⟨z, ?_⟩
      change B (g p) (g z) (g b) ∧ B (g q) (g z) (g a)
      rw [hz]
      exact hW₁ _ _ _ _ _ h₁ h₂
    lowerDimension := by
      refine ⟨b 7, b 8, b 9, ?_⟩
      simpa only [BQ, hb] using! hdef
    upperDimension _ _ _ _ _ hpq h₁ h₂ h₃ :=
      hplane.upperDimension _ _ _ _ _ (fun h => hpq (hg h)) h₁ h₂ h₃ }
  have hSQ : SegmentCircle BQ CQ := by
    intro c r x y p q h₁ h₂ h₃ h₄
    obtain ⟨z, hz⟩ := closed 2 ![c, r, x, y, p, q]
    change g z = W₂ (g c) (g r) (g x) (g y) (g p) (g q) at hz
    refine ⟨z, ?_⟩
    change B (g p) (g z) (g q) ∧ C (g c) (g z) (g c) (g r)
    rw [hz]
    exact hW₂ _ _ _ _ _ _ h₁ h₂ h₃ h₄
  have hcircle := hsmall Q BQ CQ hQ hSQ (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
  obtain ⟨z, hz⟩ := hcircle
    (by simpa only [BQ, hb] using! hxr) (by simpa only [BQ, hb] using! hry)
    (by simpa only [CQ, hb] using! hpx) (by simpa only [CQ, hb] using! hqy)
    (by simpa only [CQ, hb] using! hpq)
  exact ⟨g z, by simpa only [CQ, hb] using! hz⟩

/-- Split on the existence of the real Euclidean coordinatization. For the
universe-polymorphic target a countable subplane suffices for each configuration. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_432963.main := by
  intro h1 h2 P B C hplane hseg
  refine transfer_small_planes ?_ hplane hseg
  intro Q BQ CQ hQ hSQ
  by_cases hmodel : ∃ e : Q ≃ EuclideanSpace ℝ (Fin 2),
      (∀ x y z, BQ x y z ↔ Wbtw ℝ (e x) (e y) (e z)) ∧
      (∀ x y z w, CQ x y z w ↔ dist (e x) (e y) = dist (e z) (e w))
  · exact h1 Q BQ CQ hmodel
  · exact h2 Q BQ CQ hQ hSQ hmodel

end OMA.R_mo_432963_R1
