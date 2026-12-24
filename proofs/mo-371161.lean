import OMAStatements.S_mo_371161

open scoped Manifold ContDiff
open Topology


open OMA.S_mo_371161

theorem hasKahlerMetric_zero (M : Type) [TopologicalSpace M] [ChartedSpace (E 0) M] :
    HasKahlerMetric 0 M := by
  refine ⟨fun x => (chartAt (E 0) x).source, fun _ _ => 0, ?_, ?_, ?_, ?_⟩
  · exact fun x => ⟨(chartAt (E 0) x).open_source, mem_chart_source _ x, Set.Subset.rfl⟩
  · exact fun _ _ _ _ => contDiffAt_const
  · exact fun _ _ _ v hv => (hv (Subsingleton.elim v 0)).elim
  · intro x y p _ _ v
    exact congrArg₂ (leviQuad (n := 0) (fun _ => 0))
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The presentation ⟨x | x⟩ presents the trivial group. -/
theorem oneRelator_of_subsingleton (G : Type) [Group G] [Subsingleton G] : OneRelator G := by
  refine ⟨Unit, FreeGroup.of (), FreeGroup.of_ne_one (), ?_⟩
  let R : Set (FreeGroup Unit) := {FreeGroup.of ()}
  have h : ∀ x : PresentedGroup R, x = 1 := by
    intro x
    apply Subgroup.mem_bot.mp
    refine PresentedGroup.generated_by R ⊥ ?_ x
    intro i
    cases i
    apply Subgroup.mem_bot.mpr
    exact PresentedGroup.one_of_mem (rels := R) (x := FreeGroup.of ()) rfl
  exact ⟨{ toFun := fun _ => 1
           invFun := fun _ => 1
           left_inv := fun x => (h x).symm
           right_inv := fun _ => Subsingleton.elim _ _
           map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩

private theorem projective_zero (M : Type) [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (E 0) M] : ProjectiveComplex 0 M := by
  let : DiscreteTopology M := ChartedSpace.discreteTopology (H := E 0) (M := M)
  refine ⟨0, fun _ _ => 1, ?_, ?_⟩
  · intro x y _
    have h := (isClopen_discrete ({y} : Set M)).eq_univ ⟨y, rfl⟩
    change x ∈ ({y} : Set M)
    rw [h]
    exact Set.mem_univ _
  · intro x
    refine ⟨0, Filter.Eventually.of_forall (fun _ => one_ne_zero), ?_, ?_⟩
    · exact analyticAt_const
    · exact fun _ _ _ => Subsingleton.elim _ _

private theorem isolated_serre {B M : Type} [TopologicalSpace B] [TopologicalSpace M]
    (b : B) (hb : IsClopen ({b} : Set B)) : SerreMap (fun _ : M => b) := by
  refine ⟨continuous_const, ?_⟩
  intro k D f H hf hH h0
  refine ⟨fun w => f w.1, hf.comp continuous_fst, fun _ => rfl, ?_⟩
  rintro ⟨z,t⟩
  have h : Continuous (fun u : unitInterval => H (z,u)) :=
    hH.comp (continuous_const.prodMk continuous_id)
  have he := (hb.preimage h).eq_univ ⟨0, h0 z⟩
  symm
  change t ∈ (fun u : unitInterval => H (z,u)) ⁻¹' {b}
  rw [he]
  exact Set.mem_univ _

private theorem exampleGroup : KahlerGroup (FundamentalGroup (E 0) 0) := by
  exact ⟨0, E 0, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 0, hasKahlerMetric_zero _, ⟨MulEquiv.refl _⟩,
    hasKahlerMetric_zero _⟩

noncomputable section
open Metric Set
namespace IsolatedBase

private abbrev Line := Fin 1 → ℝ
private def extra : Line := fun _ => 2
private def baseSet : Set Line := insert extra (closedBall 0 1)
private def vertices : Set Line := insert extra (sphere 0 1)

private lemma extra_out : extra ∉ closedBall (0 : Line) 1 := by
  simp only [mem_closedBall_iff_norm, sub_zero, Pi.norm_def, Finset.univ_unique,
    Fin.default_eq_zero, Fin.isValue, Finset.sup_singleton, coe_nnnorm, Real.norm_eq_abs]
  norm_num [extra]

private lemma vertices_finite : vertices.Finite := by
  have h : sphere (0 : Line) 1 = {-1, 1} := by
    ext f
    simp only [mem_sphere_iff_norm, sub_zero, Pi.norm_def, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sup_singleton, coe_nnnorm, Real.norm_eq_abs, abs_eq (zero_le_one' ℝ),
      mem_insert_iff, mem_singleton_iff]
    rw [eq_const_of_unique (f := f),
      ← Function.funext_iff_of_subsingleton (x := 0) (y := 0)]
    simp [Function.const_apply, or_comm]
  rw [vertices, h]
  exact ((finite_singleton _).insert _).insert _

private lemma vertex_out (v : vertices) : v.val ∉ ball (0 : Line) 1 := by
  rcases v.property with h | h
  · rw [show v.val = extra from h]
    exact fun hb => extra_out (ball_subset_closedBall hb)
  · exact fun hb => (ne_of_lt (mem_ball.mp hb)) (mem_sphere.mp h)

private abbrev cells : ℕ → Type
  | 0 => vertices
  | 1 => Unit
  | _ + 2 => Empty

private def attach : (n : ℕ) → cells n → PartialEquiv (Fin n → ℝ) Line
  | 0, i => PartialEquiv.single 0 (i : vertices).val
  | 1, _ => PartialEquiv.ofSet (ball 0 1)
  | _ + 2, i => Empty.elim i

private abbrev cw : Topology.CWComplex baseSet :=
  Topology.CWComplex.mkFinite baseSet cells attach
    (by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact inferInstanceAs (IsEmpty Empty))
    (by
      rintro (_ | (_ | k))
      · exact vertices_finite.to_subtype
      · exact inferInstanceAs (Finite Unit)
      · exact inferInstanceAs (Finite Empty))
    (by
      rintro (_ | (_ | k)) i
      · exact (ball_eq_singleton_of_subsingleton zero_lt_one).symm
      · rfl
      · exact Empty.elim i)
    (by
      rintro (_ | (_ | k)) i
      · exact continuousOn_const
      · exact continuousOn_id
      · exact Empty.elim i)
    (by
      rintro (_ | (_ | k)) i
      · exact continuousOn_const
      · exact continuousOn_id
      · exact Empty.elim i)
    (by
      simp_rw [PairwiseDisjoint, Set.Pairwise, Function.onFun]
      rintro ⟨(_ | (_ | k)), i⟩ _ ⟨(_ | (_ | l)), j⟩ _ h
      · apply Set.disjoint_left.mpr
        rintro x ⟨_, _, hx⟩ ⟨_, _, hy⟩
        have hij : i = j := Subtype.ext ((show (i : vertices).val = x from hx).trans
          (show (j : vertices).val = x from hy).symm)
        exact h (by rw [hij])
      · apply Set.disjoint_left.mpr
        rintro x ⟨_, _, hx⟩ ⟨y, hy, hxy⟩
        exact vertex_out i (by rwa [(show (i : vertices).val = x from hx), ← (show y = x from hxy)])
      · exact Empty.elim j
      · apply Set.disjoint_left.mpr
        rintro x ⟨y, hy, hxy⟩ ⟨_, _, hx⟩
        exact vertex_out j (by rwa [(show (j : vertices).val = x from hx), ← (show y = x from hxy)])
      · exact (h (by rw [show i = j from Subsingleton.elim (α := Unit) i j])).elim
      · exact Empty.elim j
      all_goals exact Empty.elim i)
    (by
      rintro (_ | (_ | k)) i
      · simp [sphere_eq_empty_of_subsingleton]
      · intro x hx
        simp only [mem_iUnion]
        exact ⟨0, zero_lt_one, (⟨x, Or.inr hx⟩ : vertices), 0,
          mem_closedBall_self zero_le_one, rfl⟩
      · exact Empty.elim i)
    (by
      refine subset_antisymm ?_ ?_
      · apply iUnion₂_subset_iff.mpr
        rintro (_ | (_ | k)) i
        · rintro x ⟨_, _, rfl⟩
          exact insert_subset_insert sphere_subset_closedBall (show (i : vertices).val ∈ vertices from (i : vertices).property)
        · rintro x ⟨y, hy, rfl⟩
          exact Or.inr hy
        · exact Empty.elim i
      · intro x hx
        simp only [mem_iUnion, mem_image]
        rcases hx with hx | hx
        · exact ⟨0, (⟨extra, Or.inl rfl⟩ : vertices), 0,
            mem_closedBall_self zero_le_one, (show x = extra from hx).symm⟩
        · exact ⟨1, (), x, hx, rfl⟩)

private lemma point_clopen : IsClopen ({(⟨extra, Or.inl rfl⟩ : baseSet)} : Set baseSet) := by
  refine ⟨isClosed_singleton, ?_⟩
  have h : (Subtype.val : baseSet → Line) ⁻¹' (closedBall 0 1)ᶜ =
      {(⟨extra, Or.inl rfl⟩ : baseSet)} := by
    ext x
    constructor
    · intro hx
      exact Subtype.ext (Or.resolve_right (show x.val = extra ∨ x.val ∈ closedBall (0 : Line) 1 from x.property) hx)
    · rintro rfl
      exact extra_out
  rw [← h]
  exact isClosed_closedBall.isOpen_compl.preimage continuous_subtype_val

end IsolatedBase

open IsolatedBase in
private theorem cwWitness :
    ∃ (B : Type) (_t : TopologicalSpace B) (_h : T2Space B) (S : Set B)
      (c : Topology.CWComplex S) (b : S),
      IsClopen ({b} : Set S) ∧ Nonempty (c.cell 1) ∧ ∀ n : ℕ, 1 < n → IsEmpty (c.cell n) := by
  refine ⟨Line, inferInstance, inferInstance, baseSet, cw, ⟨extra, Or.inl rfl⟩,
    point_clopen, ⟨()⟩, ?_⟩
  rintro (_ | (_ | k)) h
  · omega
  · omega
  · exact inferInstanceAs (IsEmpty Empty)

end

private theorem impossible_realization (G : Type) [Group G] : ¬ RequestedRealization G := by
  rintro ⟨n, M, t, hs, hc, hconn, charts, hm, x, hk, hi, hp, hn⟩
  by_cases h : n = 0
  · subst n
    exact hn (projective_zero M)
  obtain ⟨B, u, hb, S, c, b, hcl, h1, hdim⟩ := cwWitness
  exact hp ⟨B, u, hb, S, c, 1, by decide, by omega, h1, hdim, fun _ => b,
    isolated_serre b hcl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371161.main) := by
  rintro (h | h)
  · exact impossible_realization _ (h _ exampleGroup)
  · exact impossible_realization _ (h _ exampleGroup (oneRelator_of_subsingleton _))
