import OMAStatements.S_mo_201945
import Mathlib

-- Credit: @xor2k, original Lean proof in #117986. Statement by @YevhenDiachenko0 in #111320.
-- Source: https://mathoverflow.net/questions/201945 by erz, second question.

/-!
# A discontinuous supremum in the compact-open topology

Take X to consist of the principal ultrafilters on the naturals and one free
ultrafilter. Every compact subset is finite, so the compact-open topology on
C(X) is the topology of pointwise convergence. The unit ball of absolutely
summable functions vanishing at the free point is pointwise compact and
absolutely convex. Its supremum is 1 at every principal point and 0 at the
free point.
-/

namespace OMA.P_mo_201945

open Filter Topology Set

/-- the underlying set: one free ultrafilter and all principal ones -/
def XS : Set (Ultrafilter ℕ) := {u | u = hyperfilter ℕ ∨ ∃ n : ℕ, u = pure n}

abbrev X : Type := XS

/-- the free point -/
noncomputable def pt : X := ⟨hyperfilter ℕ, Or.inl rfl⟩

/-- the isolated points -/
def ι (n : ℕ) : X := ⟨pure n, Or.inr ⟨n, rfl⟩⟩

lemma cases (x : X) : x = pt ∨ ∃ n, x = ι n := by
  obtain ⟨u, hu⟩ := x
  rcases hu with h | ⟨n, h⟩
  · left; exact Subtype.ext h
  · right; exact ⟨n, Subtype.ext h⟩

lemma hyper_ne_pure (n : ℕ) : (hyperfilter ℕ : Ultrafilter ℕ) ≠ pure n := by
  intro h
  have h1 : ({n}ᶜ : Set ℕ) ∈ hyperfilter ℕ := (Set.finite_singleton n).compl_mem_hyperfilter
  rw [h, Ultrafilter.mem_pure] at h1
  exact h1 rfl

lemma pt_ne (n : ℕ) : pt ≠ ι n := fun h => hyper_ne_pure n (congrArg Subtype.val h)

lemma ι_inj : Function.Injective ι :=
  fun _ _ h => Ultrafilter.pure_injective (congrArg Subtype.val h)

lemma isOpen_ι (n : ℕ) : IsOpen ({ι n} : Set X) := by
  have e : {x : X | ({n} : Set ℕ) ∈ x.1} = {ι n} := by
    ext x
    change ({n} : Set ℕ) ∈ x.1 ↔ x = ι n
    constructor
    · intro h
      have hx : x.1 = (pure n : Ultrafilter ℕ) := Ultrafilter.eq_of_le (Filter.le_pure_iff.mpr h)
      exact Subtype.ext hx
    · rintro rfl
      exact Ultrafilter.mem_pure.mpr rfl
  rw [← e]
  exact (ultrafilter_isOpen_basic _).preimage continuous_subtype_val

/-- The free point contributes zero, so the finite sums may range over all of X. -/
def Kfun : Set (X → ℝ) := {g | g pt = 0 ∧ ∀ s : Finset X, ∑ x ∈ s, |g x| ≤ 1}

lemma abs_le_one {g : X → ℝ} (hg : g ∈ Kfun) (x : X) : |g x| ≤ 1 := by
  simpa using hg.2 {x}

lemma cont_of_mem {g : X → ℝ} (hg : g ∈ Kfun) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases cases x with rfl | ⟨n, rfl⟩
  · -- Absolute summability forces convergence to zero outside finite sets.
    have hs : Summable (fun x => |g x|) :=
      summable_of_sum_le (f := fun x => |g x|) (fun x => abs_nonneg (g x)) hg.2
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hg.1]
    exact (Summable.of_abs hs).tendsto_cofinite_zero.mono_left (nhdsNE_le_cofinite pt)
  · rw [ContinuousAt, (isOpen_singleton_iff_nhds_eq_pure _).1 (isOpen_ι n)]
    exact tendsto_pure_nhds g (ι n)

lemma exists_bad {A : Set ℕ} (hA : A.Infinite) :
    ∃ B : Set ℕ, B.Infinite ∧ B ⊆ A ∧ B ∉ (hyperfilter ℕ : Ultrafilter ℕ) := by
  let e := hA.natEmbedding A
  have hinj : Function.Injective (fun k : ℕ => (e k : ℕ)) :=
    fun a b h => e.injective (Subtype.ext h)
  have i0 : (Set.range (fun k : ℕ => (e (2 * k) : ℕ))).Infinite :=
    Set.infinite_range_of_injective (fun a b h => by have := hinj h; omega)
  have i1 : (Set.range (fun k : ℕ => (e (2 * k + 1) : ℕ))).Infinite :=
    Set.infinite_range_of_injective (fun a b h => by have := hinj h; omega)
  by_cases h0 : Set.range (fun k : ℕ => (e (2 * k) : ℕ)) ∈ (hyperfilter ℕ : Ultrafilter ℕ)
  · refine ⟨_, i1, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩; exact (e _).2
    · intro h1
      obtain ⟨m, ⟨k, hk⟩, ⟨l, hl⟩⟩ := Filter.nonempty_of_mem (Filter.inter_mem h0 h1)
      have := hinj (hk.trans hl.symm)
      omega
  · refine ⟨_, i0, ?_, h0⟩
    rintro _ ⟨k, rfl⟩; exact (e _).2

lemma compact_finite {A : Set X} (hA : IsCompact A) : A.Finite := by
  by_contra hinf
  have hA' : {n : ℕ | ι n ∈ A}.Infinite := by
    intro hfin
    apply hinf
    apply ((Set.finite_singleton pt).union (hfin.image ι)).subset
    intro x hx
    rcases cases x with rfl | ⟨n, rfl⟩
    · left; rfl
    · right; exact ⟨n, hx, rfl⟩
  obtain ⟨B, hBinf, hBA, hB⟩ := exists_bad hA'
  -- The clopen set cut out by B omits the free point. Its intersection
  -- with A is compact and discrete, yet contains the infinite image of B.
  have hc : IsCompact (A ∩ {x : X | B ∈ x.1}) :=
    hA.inter_right ((ultrafilter_isClosed_basic B).preimage continuous_subtype_val)
  have hd : IsDiscrete (A ∩ {x : X | B ∈ x.1}) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    rcases cases x with rfl | ⟨n, rfl⟩
    · exact (hB hx.2).elim
    · exact ⟨_, isOpen_ι n, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hx)⟩
  have hfin := Set.Finite.preimage ι_inj.injOn (hc.finite hd)
  exact hBinf (hfin.subset fun _ hn => ⟨hBA hn, Ultrafilter.mem_pure.mpr hn⟩)

lemma inducing_coe : IsInducing (DFunLike.coe : C(X, ℝ) → X → ℝ) := by
  refine ⟨le_antisymm (continuous_iff_le_induced.1 continuous_coeFun) ?_⟩
  rw [ContinuousMap.compactOpen_eq]
  apply le_generateFrom
  rintro _ ⟨K, hK, V, hV, rfl⟩
  have e : {f : C(X, ℝ) | Set.MapsTo f K V}
      = ⋂ x ∈ K, (DFunLike.coe : C(X, ℝ) → X → ℝ) ⁻¹' {g | g x ∈ V} := by
    ext f
    simp [Set.MapsTo]
  have key : IsOpen[TopologicalSpace.induced (DFunLike.coe : C(X, ℝ) → X → ℝ) inferInstance]
      (⋂ x ∈ K, (DFunLike.coe : C(X, ℝ) → X → ℝ) ⁻¹' {g | g x ∈ V}) := by
    apply @Set.Finite.isOpen_biInter _ _ (TopologicalSpace.induced _ _) _ _ (compact_finite hK)
    intro x _
    apply isOpen_induced
    have hV' : IsOpen V := hV
    exact hV'.preimage (continuous_apply x)
  rw [← e] at key
  exact key

lemma Kfun_compact : IsCompact Kfun := by
  have hcl : IsClosed Kfun := by
    have e : Kfun = {g : X → ℝ | g pt = 0} ∩ ⋂ s : Finset X, {g | ∑ n ∈ s, |g n| ≤ 1} := by
      ext g; simp [Kfun]
    rw [e]
    apply IsClosed.inter (isClosed_eq (continuous_apply pt) continuous_const)
    apply isClosed_iInter
    intro s
    exact isClosed_le (continuous_finsetSum _ fun n _ => (continuous_apply n).abs)
      continuous_const
  have hsub : Kfun ⊆ Set.pi Set.univ (fun _ : X => Set.Icc (-1 : ℝ) 1) := by
    intro g hg x _
    exact abs_le.1 (abs_le_one hg x)
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hcl hsub

/-- the counterexample family -/
def E : Set C(X, ℝ) := (DFunLike.coe : C(X, ℝ) → X → ℝ) ⁻¹' Kfun

lemma E_compact : IsCompact E := by
  refine (inducing_coe.isCompact_preimage_iff ?_).2 Kfun_compact
  intro g hg
  exact ⟨⟨g, cont_of_mem hg⟩, rfl⟩

lemma E_convex (a b : ℝ) (hab : |a| + |b| ≤ 1) (f : C(X, ℝ)) (hf : f ∈ E) (g : C(X, ℝ))
    (hg : g ∈ E) : a • f + b • g ∈ E := by
  have hf' : (f : X → ℝ) ∈ Kfun := hf
  have hg' : (g : X → ℝ) ∈ Kfun := hg
  change ((a • f + b • g : C(X, ℝ)) : X → ℝ) ∈ Kfun
  constructor
  · simp [hf'.1, hg'.1]
  · intro s
    have h1 : ∑ n ∈ s, |(a • f + b • g : C(X, ℝ)) n|
        ≤ ∑ n ∈ s, (|a| * |f n| + |b| * |g n|) := by
      apply Finset.sum_le_sum
      intro n _
      rw [← abs_mul, ← abs_mul]
      simpa using abs_add_le (a * f n) (b * g n)
    have h2 : ∑ n ∈ s, (|a| * |f n| + |b| * |g n|)
        = |a| * ∑ n ∈ s, |f n| + |b| * ∑ n ∈ s, |g n| := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left (hf'.2 s) (abs_nonneg a)
    have h4 := mul_le_mul_of_nonneg_left (hg'.2 s) (abs_nonneg b)
    linarith

open Classical in
/-- indicator of an isolated point -/
noncomputable def ind (n : ℕ) : X → ℝ := fun x => if x = ι n then 1 else 0

lemma ind_mem (n : ℕ) : ind n ∈ Kfun := by
  classical
  constructor
  · simp [ind, pt_ne]
  · intro s
    have h : ∀ x : X, |ind n x| = if x = ι n then 1 else 0 := by
      intro x
      unfold ind
      split_ifs <;> simp
    simp only [h, Finset.sum_ite_eq']
    split_ifs <;> norm_num

end OMA.P_mo_201945

open OMA.P_mo_201945 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201945.main) := by
  intro h
  have hc := h X E E_convex E_compact.closure
  have h0 : sSup ((fun f : C(X, ℝ) => f pt) '' E) < 1 := by
    have : sSup ((fun f : C(X, ℝ) => f pt) '' E) ≤ 0 := by
      apply csSup_le
      · exact ⟨_, ⟨⟨ind 0, cont_of_mem (ind_mem 0)⟩, ind_mem 0, rfl⟩⟩
      · rintro _ ⟨f, hf, rfl⟩
        have hf' : (f : X → ℝ) ∈ Kfun := hf
        exact le_of_eq hf'.1
    linarith
  have h1 : ∀ n : ℕ, 1 ≤ sSup ((fun f : C(X, ℝ) => f (ι n)) '' E) := by
    intro n
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      have hf' : (f : X → ℝ) ∈ Kfun := hf
      exact (le_abs_self _).trans (abs_le_one hf' (ι n))
    · refine ⟨⟨ind n, cont_of_mem (ind_mem n)⟩, ind_mem n, ?_⟩
      simp [ind]
  -- The principal points converge to the free point along its own ultrafilter.
  have ht : Tendsto ι (hyperfilter ℕ : Filter ℕ) (𝓝 pt) :=
    tendsto_subtype_rng.mpr (Ultrafilter.tendsto_pure_self (hyperfilter ℕ))
  exact h0.not_ge (ge_of_tendsto' ((hc.tendsto pt).comp ht) h1)
