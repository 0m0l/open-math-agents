import OMAStatements.S_mo_108937

open scoped MonoidAlgebra BigOperators
open OMA.S_mo_108937

namespace OMA.S_mo_108937

private theorem sum_regularIdempotents {Q : Type*} [Group Q] [Finite Q] :
    ∃ s : Finset (isotypicComponents ℂ[Q] ℂ[Q]), ∑ a ∈ s, regularIdempotent a = 1 := by
  classical
  let := regularDecomposition (Q := Q)
  exact ⟨_, DirectSum.sum_support_decompose
    (fun c : isotypicComponents ℂ[Q] ℂ[Q] => (c.val : Ideal ℂ[Q])) 1⟩

private theorem regularIdempotent_mem {Q : Type*} [Group Q] [Finite Q]
    (a : isotypicComponents ℂ[Q] ℂ[Q]) : regularIdempotent a ∈ a.val := by
  classical
  let := regularDecomposition (Q := Q)
  exact (DirectSum.decompose
    (fun c : isotypicComponents ℂ[Q] ℂ[Q] => (c.val : Ideal ℂ[Q])) 1 a).property

private theorem action_mem_isotypic {R W S : Type*} [Ring R] [AddCommGroup W] [Module R W]
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] (x : W) {a : R} (ha : a ∈ isotypicComponent R R S) :
    a • x ∈ isotypicComponent R W S := by
  let f := LinearMap.toSpanSingleton R W x
  suffices isotypicComponent R R S ≤ (isotypicComponent R W S).comap f from this ha
  exact LinearMap.le_comap_isotypicComponent S f

private theorem orbit_span {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (hρ : ρ.IsIrreducible) {v : W} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun g : G => ρ g v) = ⊤ := by
  let orbit := Set.range fun g : G => ρ g v
  let σ : Subrepresentation ρ :=
    ⟨Submodule.span ℂ orbit, fun g => by
      change Submodule.span ℂ orbit ≤ (Submodule.span ℂ orbit).comap (ρ g)
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨g * k, by simp⟩⟩
  have htop := (hρ.eq_bot_or_eq_top σ).resolve_left fun h => hv <| by
    have hm : v ∈ σ.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
    rw [h] at hm
    exact hm
  exact congrArg Subrepresentation.toSubmodule htop

section

variable {O : Type*} [CommRing O] [IsLocalRing O]
  [IsNoetherianRing O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)]
variable {F : Type*} [Field F] [Algebra O F]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ (GL₂ F) V)

omit [IsNoetherianRing O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)] in
private theorem congruence_antitone : Antitone (congruence O) := by
  intro m l h g hg
  let f := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := IsLocalRing.maximalIdeal O) h)
  have hf : (reduction O m) g = Matrix.GeneralLinearGroup.map f ((reduction O l) g) := rfl
  change (reduction O m) g = 1
  rw [hf, show (reduction O l) g = 1 from hg, map_one]

omit [IsNoetherianRing O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)] in
private theorem fixedAt_mono : Monotone (fixedAt O ρ) := by
  intro m l h v hv g
  exact hv ⟨g.val, congruence_antitone h g.property⟩

private theorem finiteAverage_mem (m l : ℕ) (x : fixedAt O ρ l) :
    (finiteAverage O ρ m l x : V) ∈ fixedAt O ρ m := by
  let : Fintype (averagingGroup O m l) := Fintype.ofFinite _
  let : Invertible (Fintype.card (averagingGroup O m l) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  have hinv : finiteAverage O ρ m l x ∈
      Representation.invariants ((quotientAction O ρ l).comp (averagingGroup O m l).subtype) :=
    Representation.averageMap_invariant _ _
  intro g
  let q : averagingGroup O m l :=
    ⟨QuotientGroup.mk' (congruence O l) g.val, ⟨g.val, g.property, rfl⟩⟩
  exact congrArg Subtype.val (hinv q)

private theorem finiteAverage_eq_self (m l : ℕ) (x : fixedAt O ρ l)
    (hx : (x : V) ∈ fixedAt O ρ m) : finiteAverage O ρ m l x = x := by
  let : Fintype (averagingGroup O m l) := Fintype.ofFinite _
  let : Invertible (Fintype.card (averagingGroup O m l) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  apply Representation.averageMap_id
  rintro ⟨q, hq⟩
  obtain ⟨g, hg, rfl⟩ := hq
  exact Subtype.ext (hx ⟨g, hg⟩)

private noncomputable def averageToFixed (m l : ℕ) :
    fixedAt O ρ l →ₗ[ℂ] fixedAt O ρ m :=
  ((fixedAt O ρ l).subtype.comp (finiteAverage O ρ m l)).codRestrict
    (fixedAt O ρ m) (finiteAverage_mem ρ m l)

private theorem finiteAverage_span (v : V) (hirr : ρ.IsIrreducible) (hv : v ≠ 0)
    (hsm : ∀ x : V, ∃ l, x ∈ fixedAt O ρ l) (m : ℕ) :
    Submodule.span ℂ {y : fixedAt O ρ m | ∃ (g : GL₂ F) (l : ℕ) (hg : ρ g v ∈ fixedAt O ρ l),
      (y : V) = (finiteAverage O ρ m l ⟨ρ g v, hg⟩ : V)} = ⊤ := by
  classical
  apply top_unique
  intro x _
  have hx : (x : V) ∈ Submodule.span ℂ (Set.range fun g : GL₂ F => ρ g v) := by
    rw [orbit_span ρ hirr hv]
    trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  -- The translates in the finite expansion are all fixed at a common level.
  choose level hlevel using fun g : GL₂ F => hsm (ρ g v)
  let l : ℕ := max m (c.support.sup level)
  let xl : fixedAt O ρ l := ⟨x, fixedAt_mono ρ (le_max_left _ _) x.property⟩
  have hw (g : GL₂ F) (hg : g ∈ c.support) : ρ g v ∈ fixedAt O ρ l :=
    fixedAt_mono ρ ((Finset.le_sup hg).trans (le_max_right _ _)) (hlevel g)
  let w (g : GL₂ F) : fixedAt O ρ l :=
    if hg : g ∈ c.support then ⟨ρ g v, hw g hg⟩ else 0
  have hw_eq (g : GL₂ F) (hg : g ∈ c.support) :
      w g = ⟨ρ g v, hw g hg⟩ := dif_pos hg
  have hsum : (∑ g ∈ c.support, c g • w g) = xl := by
    apply Subtype.ext
    change (fixedAt O ρ l).subtype (∑ g ∈ c.support, c g • w g) = (x : V)
    simp only [map_sum, map_smul]
    exact (Finset.sum_congr rfl fun g hg => by rw [hw_eq g hg]; rfl).trans hc
  have hfx : averageToFixed ρ m l xl = x := by
    apply Subtype.ext
    change (finiteAverage O ρ m l xl : V) = (x : V)
    rw [finiteAverage_eq_self ρ m l xl x.property]
  rw [← hfx, ← hsum, map_sum]
  apply Submodule.sum_mem
  intro g hg
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨g, l, hw g hg, congrArg (fun z => (averageToFixed ρ m l z : V)) (hw_eq g hg)⟩

private theorem basisCandidates_span (v : V) (hirr : ρ.IsIrreducible) (hv : v ≠ 0)
    (hsm : ∀ x : V, ∃ l, x ∈ fixedAt O ρ l) (m : ℕ) :
    Submodule.span ℂ {x | BasisCandidate O ρ v m x} = ⊤ := by
  classical
  let A := {y : fixedAt O ρ m | ∃ (g : GL₂ F) (l : ℕ) (hg : ρ g v ∈ fixedAt O ρ l),
    (y : V) = (finiteAverage O ρ m l ⟨ρ g v, hg⟩ : V)}
  let P := Submodule.span ℂ {x | BasisCandidate O ρ v m x}
  let e := (quotientAction O ρ m).asModuleEquiv
  have hA : Submodule.span ℂ A = ⊤ := finiteAverage_span ρ v hirr hv hsm m
  have hsub : Submodule.span ℂ A ≤ P.comap e.symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro y ⟨g, l, hg, heq⟩
    change e.symm y ∈ P
    -- Resolve the average into isotypic vectors using the identity of the group algebra.
    obtain ⟨s, hs⟩ := sum_regularIdempotents (Q := LevelQuotient O m)
    have hy : (∑ a ∈ s, regularIdempotent a • e.symm y) = e.symm y := by
      rw [← Finset.sum_smul, hs, one_smul]
    rw [← hy]
    apply Submodule.sum_mem
    intro a _
    apply Submodule.subset_span
    obtain ⟨S, hS, htype⟩ := a.property
    have ha := regularIdempotent_mem a
    rw [htype] at ha
    exact ⟨g, l, hg, a, y, heq, rfl, S, hS, htype, action_mem_isotypic _ ha⟩
  apply top_unique
  intro x _
  have hx : e x ∈ Submodule.span ℂ A := by rw [hA]; trivial
  have hy := hsub hx
  change e.symm (e x) ∈ P at hy
  simpa using hy

end

private theorem greedy_independent {W : Type*} [AddCommGroup W] [Module ℂ W]
    (r : W → W → Prop) [IsWellOrder W r] (s : Set W) :
    LinearIndepOn ℂ id (greedySet r s) := by
  classical
  let : LinearOrder W := linearOrderOfSTO r
  rw [linearIndepOn_iff_linearIndepOn_finset]
  intro t
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert a t hmax ih =>
    intro h
    have ha : a ∈ greedySet r s := h (Finset.mem_insert_self a t)
    have ht : (t : Set W) ⊆ greedySet r s :=
      fun _ hx => h (Finset.mem_insert_of_mem hx)
    rw [Finset.coe_insert]
    refine (ih ht).id_insert ?_
    have hle : (t : Set W) ⊆ {y | y ∈ s ∧ r y a} :=
      fun y hy => ⟨(ht hy).1, hmax y hy⟩
    exact fun hm => ha.2 (Submodule.span_mono hle hm)

private theorem greedy_span {W : Type*} [AddCommGroup W] [Module ℂ W]
    (r : W → W → Prop) [IsWellOrder W r] (s : Set W) :
    Submodule.span ℂ s ≤ Submodule.span ℂ (greedySet r s) := by
  classical
  have wf : WellFounded r := IsWellFounded.wf
  apply Submodule.span_le.mpr
  intro x hx
  refine wf.induction (C := fun a => a ∈ s → a ∈ Submodule.span ℂ (greedySet r s)) x ?_ hx
  intro a ih ha
  by_cases hselected : a ∈ greedySet r s
  · exact Submodule.subset_span hselected
  · have hm : a ∈ Submodule.span ℂ {y | y ∈ s ∧ r y a} := by
      by_contra h
      exact hselected ⟨ha, h⟩
    exact (Submodule.span_le.mpr fun y (hy : y ∈ {y | y ∈ s ∧ r y a}) => ih y hy.2 hy.1) hm

private theorem greedy_basis {W : Type*} [AddCommGroup W] [Module ℂ W] (s : Set W)
    (hs : Submodule.span ℂ s = ⊤) :
    ∃ (r : W → W → Prop) (_ : IsWellOrder W r) (b : Module.Basis (greedySet r s) ℂ W),
      ∀ i, b i = i.val := by
  classical
  let r : W → W → Prop := WellOrderingRel
  let : IsWellOrder W r := WellOrderingRel.isWellOrder
  have hli : LinearIndependent ℂ (fun i : greedySet r s => (i : W)) :=
    (greedy_independent r s).linearIndependent
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun i : greedySet r s => (i : W)) := by
    rw [Subtype.range_coe_subtype]
    exact hs.ge.trans (greedy_span r s)
  exact ⟨r, inferInstance, Module.Basis.mk hli hspan, fun i => Module.Basis.mk_apply _ _ i⟩

end OMA.S_mo_108937

theorem OMA.solution : type_of% @OMA.S_mo_108937.main := by
  intro O _ _ _ _ _ F _ _ _ _ V _ _ ρ ω ψ Λ n v₀ hirr hsm hω hψ hψne hΛ hn hnew hnorm m
  have hv : v₀ ≠ 0 := by
    intro h
    simp [h] at hnorm
  exact greedy_basis _ (basisCandidates_span ρ v₀ hirr hv hsm m)
