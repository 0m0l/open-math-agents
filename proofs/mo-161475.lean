-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_161475
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section

open MeasureTheory Filter Topology Set BoundedContinuousFunction
open scoped NNReal ENNReal CompactlySupported InnerProductSpace BoundedContinuousFunction

namespace MO161475Proof

/-! ### Section 1: Quotient transfer for the Grothendieck property -/

lemma hasGrothendieckProperty_of_subsingleton {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Subsingleton X] :
    OMA.S_mo_161475.HasGrothendieckProperty X := by
  intro f g _ Φ
  have hfg : ∀ n, f n = g := fun n => by
    ext x
    rw [Subsingleton.elim x 0]
    simp
  simp_rw [hfg]
  exact tendsto_const_nhds

lemma hasGrothendieckProperty_of_quotient {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (q : Y →L[ℝ] X)
    (hq_norm : ∀ y : Y, ‖q y‖ ≤ ‖y‖)
    (hq_lift : ∀ x : X, ∃ y : Y, q y = x ∧ ‖y‖ ≤ ‖x‖)
    (hY : OMA.S_mo_161475.HasGrothendieckProperty Y) :
    OMA.S_mo_161475.HasGrothendieckProperty X := by
  intro f g hfg Φ
  let qStar : (X →L[ℝ] ℝ) →L[ℝ] (Y →L[ℝ] ℝ) := q.precomp ℝ
  have hqStar_norm : ∀ φ : X →L[ℝ] ℝ, ‖qStar φ‖ = ‖φ‖ := by
    intro φ
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun y => ?_
      change ‖φ (q y)‖ ≤ ‖φ‖ * ‖y‖
      exact (φ.le_opNorm (q y)).trans (mul_le_mul_of_nonneg_left (hq_norm y) (norm_nonneg φ))
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (qStar φ)) fun x => ?_
      obtain ⟨y, hyq, hyn⟩ := hq_lift x
      calc ‖φ x‖ = ‖(qStar φ) y‖ := by simp [qStar, hyq]
        _ ≤ ‖qStar φ‖ * ‖y‖ := (qStar φ).le_opNorm y
        _ ≤ ‖qStar φ‖ * ‖x‖ := mul_le_mul_of_nonneg_left hyn (norm_nonneg _)
  have hqStar_inj : Function.Injective qStar := by
    intro φ₁ φ₂ h
    ext x
    obtain ⟨y, hyq, _⟩ := hq_lift x
    have := congrArg (fun u : Y →L[ℝ] ℝ => u y) h
    simpa [qStar, hyq] using this
  let R : Subspace ℝ (Y →L[ℝ] ℝ) := LinearMap.range qStar.toLinearMap
  have hR_inv : ∀ u : R, ∃! φ : X →L[ℝ] ℝ, qStar φ = u.1 := by
    intro u
    obtain ⟨φ, hφ⟩ := u.2
    exact ⟨φ, hφ, fun φ' hφ' => hqStar_inj (hφ'.trans hφ.symm)⟩
  let invMap : R →ₗ[ℝ] (X →L[ℝ] ℝ) :=
    { toFun := fun u => Classical.choose (hR_inv u).exists
      map_add' := fun u₁ u₂ => by
        apply hqStar_inj
        rw [map_add]
        have h1 := Classical.choose_spec (hR_inv u₁).exists
        have h2 := Classical.choose_spec (hR_inv u₂).exists
        have h12 := Classical.choose_spec (hR_inv (u₁ + u₂)).exists
        rw [h1, h2, h12]
        rfl
      map_smul' := fun c u => by
        apply hqStar_inj
        rw [map_smul]
        have h1 := Classical.choose_spec (hR_inv u).exists
        have h2 := Classical.choose_spec (hR_inv (c • u)).exists
        rw [h1, h2]
        rfl }
  have hinv_eq : ∀ φ : X →L[ℝ] ℝ, invMap ⟨qStar φ, ⟨φ, rfl⟩⟩ = φ := fun φ => by
    apply hqStar_inj
    exact Classical.choose_spec (hR_inv ⟨qStar φ, ⟨φ, rfl⟩⟩).exists
  let Φ₀_lin : R →ₗ[ℝ] ℝ :=
    { toFun := fun u => Φ (invMap u)
      map_add' := fun u₁ u₂ => by rw [map_add, map_add]
      map_smul' := fun c u => by rw [map_smul, map_smul]; rfl }
  have hΦ₀_bound : ∀ u : R, ‖Φ₀_lin u‖ ≤ ‖Φ‖ * ‖u‖ := fun u => by
    change ‖Φ (invMap u)‖ ≤ ‖Φ‖ * ‖u‖
    have hu : qStar (invMap u) = u.1 := Classical.choose_spec (hR_inv u).exists
    calc ‖Φ (invMap u)‖ ≤ ‖Φ‖ * ‖invMap u‖ := Φ.le_opNorm _
      _ = ‖Φ‖ * ‖qStar (invMap u)‖ := by rw [hqStar_norm]
      _ = ‖Φ‖ * ‖u‖ := by rw [hu]; rfl
  let Φ₀ : StrongDual ℝ R :=
    { toLinearMap := Φ₀_lin
      cont := AddMonoidHomClass.continuous_of_bound Φ₀_lin ‖Φ‖ hΦ₀_bound }
  obtain ⟨Ψ, hΨ_ext, _⟩ := exists_extension_norm_eq R Φ₀
  have hΨ_q : ∀ φ : X →L[ℝ] ℝ, Ψ (qStar φ) = Φ φ := by
    intro φ
    have h1 := hΨ_ext ⟨qStar φ, ⟨φ, rfl⟩⟩
    simpa [Φ₀, Φ₀_lin, hinv_eq] using h1
  have h_wstar : ∀ y : Y, Tendsto (fun n => qStar (f n) y) atTop (nhds (qStar g y)) :=
    fun y => hfg (q y)
  have h_weak := hY (fun n => qStar (f n)) (qStar g) h_wstar Ψ
  simpa [hΨ_q] using h_weak

/-! ### Section 2: Stone space of a measurable space -/

abbrev MeasSet (Ω : Type) [MeasurableSpace Ω] := { A : Set Ω // MeasurableSet A }

def stoneCarrier (Ω : Type) [MeasurableSpace Ω] : Set (MeasSet Ω → Bool) :=
  { φ |
    φ ⟨∅, .empty⟩ = false ∧
    φ ⟨Set.univ, .univ⟩ = true ∧
    (∀ A B : MeasSet Ω, φ ⟨A.1 ∪ B.1, A.2.union B.2⟩ = (φ A || φ B)) ∧
    (∀ A : MeasSet Ω, φ ⟨A.1ᶜ, A.2.compl⟩ = !(φ A)) }

abbrev StoneSpace (Ω : Type) [MeasurableSpace Ω] : Type :=
  stoneCarrier Ω

lemma isClosed_stoneCarrier (Ω : Type) [MeasurableSpace Ω] :
    IsClosed (stoneCarrier Ω) := by
  have h1 : IsClosed { φ : MeasSet Ω → Bool | φ ⟨∅, .empty⟩ = false } :=
    isClosed_eq (continuous_apply _) continuous_const
  have h2 : IsClosed { φ : MeasSet Ω → Bool | φ ⟨Set.univ, .univ⟩ = true } :=
    isClosed_eq (continuous_apply _) continuous_const
  have h3 : IsClosed { φ : MeasSet Ω → Bool |
      ∀ A B : MeasSet Ω, φ ⟨A.1 ∪ B.1, A.2.union B.2⟩ = (φ A || φ B) } := by
    have : { φ : MeasSet Ω → Bool |
        ∀ A B : MeasSet Ω, φ ⟨A.1 ∪ B.1, A.2.union B.2⟩ = (φ A || φ B) } =
        ⋂ A : MeasSet Ω, ⋂ B : MeasSet Ω,
          { φ : MeasSet Ω → Bool | φ ⟨A.1 ∪ B.1, A.2.union B.2⟩ = (φ A || φ B) } := by
      ext φ; simp
    rw [this]
    refine isClosed_iInter fun A => isClosed_iInter fun B => ?_
    have hor : Continuous (fun p : Bool × Bool => p.1 || p.2) := continuous_of_discreteTopology
    have hpair : Continuous (fun φ : MeasSet Ω → Bool => (φ A, φ B)) :=
      (continuous_apply A).prodMk (continuous_apply B)
    exact isClosed_eq (continuous_apply _) (hor.comp hpair)
  have h4 : IsClosed { φ : MeasSet Ω → Bool |
      ∀ A : MeasSet Ω, φ ⟨A.1ᶜ, A.2.compl⟩ = !(φ A) } := by
    have : { φ : MeasSet Ω → Bool |
        ∀ A : MeasSet Ω, φ ⟨A.1ᶜ, A.2.compl⟩ = !(φ A) } =
        ⋂ A : MeasSet Ω, { φ : MeasSet Ω → Bool | φ ⟨A.1ᶜ, A.2.compl⟩ = !(φ A) } := by
      ext φ; simp
    rw [this]
    refine isClosed_iInter fun A => ?_
    have hnot : Continuous (fun b : Bool => !b) := continuous_of_discreteTopology
    exact isClosed_eq (continuous_apply _) (hnot.comp (continuous_apply A))
  exact h1.inter (h2.inter (h3.inter h4))

instance instCompactSpaceStoneSpace (Ω : Type) [MeasurableSpace Ω] :
    CompactSpace (StoneSpace Ω) :=
  isCompact_iff_compactSpace.mp (isClosed_stoneCarrier Ω).isCompact

lemma bcf_sum_apply {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (F : ι → α →ᵇ ℝ) (x : α) : (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

namespace StoneSpace

variable {Ω : Type} [MeasurableSpace Ω]

def clopen (A : MeasSet Ω) : Set (StoneSpace Ω) :=
  { φ | φ.1 A = true }

lemma isClopen_clopen (A : MeasSet Ω) : IsClopen (clopen A) := by
  have hc : Continuous (fun φ : StoneSpace Ω => φ.1 A) :=
    (continuous_apply A).comp continuous_subtype_val
  exact ⟨(isClosed_discrete ({true} : Set Bool)).preimage hc,
    (isOpen_discrete ({true} : Set Bool)).preimage hc⟩

lemma clopen_empty : clopen (⟨∅, .empty⟩ : MeasSet Ω) = ∅ := by
  ext φ
  simp only [clopen, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rw [φ.2.1]
  decide

lemma clopen_univ : clopen (⟨Set.univ, .univ⟩ : MeasSet Ω) = Set.univ := by
  ext φ
  simp only [clopen, mem_ofPred_eq, mem_univ, iff_true]
  exact φ.2.2.1

lemma clopen_union (A B : MeasSet Ω) :
    clopen ⟨A.1 ∪ B.1, A.2.union B.2⟩ = clopen A ∪ clopen B := by
  ext φ
  simp only [clopen, mem_ofPred_eq, mem_union]
  rw [φ.2.2.2.1 A B]
  simp

lemma clopen_compl (A : MeasSet Ω) :
    clopen ⟨A.1ᶜ, A.2.compl⟩ = (clopen A)ᶜ := by
  ext φ
  simp only [clopen, mem_ofPred_eq, mem_compl_iff]
  rw [φ.2.2.2.2 A]
  simp

lemma clopen_inter (A B : MeasSet Ω) :
    clopen ⟨A.1 ∩ B.1, A.2.inter B.2⟩ = clopen A ∩ clopen B := by
  let Ac : MeasSet Ω := ⟨A.1ᶜ, A.2.compl⟩
  let Bc : MeasSet Ω := ⟨B.1ᶜ, B.2.compl⟩
  let U : MeasSet Ω := ⟨Ac.1 ∪ Bc.1, Ac.2.union Bc.2⟩
  have h1 : (⟨A.1 ∩ B.1, A.2.inter B.2⟩ : MeasSet Ω) = ⟨U.1ᶜ, U.2.compl⟩ := by
    apply Subtype.ext; ext x; simp [U, Ac, Bc]
  rw [h1, clopen_compl U, clopen_union Ac Bc, clopen_compl A, clopen_compl B]
  ext φ; simp

lemma clopen_diff (A B : MeasSet Ω) :
    clopen ⟨A.1 \ B.1, A.2.diff B.2⟩ = clopen A \ clopen B := by
  let Bc : MeasSet Ω := ⟨B.1ᶜ, B.2.compl⟩
  have h : (⟨A.1 \ B.1, A.2.diff B.2⟩ : MeasSet Ω) = ⟨A.1 ∩ Bc.1, A.2.inter Bc.2⟩ :=
    Subtype.ext rfl
  rw [h, clopen_inter A Bc, clopen_compl B]
  rfl

lemma clopen_biUnion {ι : Type*} (s : Finset ι) (F : ι → MeasSet Ω) :
    clopen ⟨⋃ i ∈ s, (F i).1, MeasurableSet.biUnion s.countable_toSet fun i _ => (F i).2⟩ =
      ⋃ i ∈ s, clopen (F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have : (⟨⋃ i ∈ (∅ : Finset ι), (F i).1,
        MeasurableSet.biUnion (∅ : Finset ι).countable_toSet fun i _ => (F i).2⟩ : MeasSet Ω) =
        ⟨∅, .empty⟩ := Subtype.ext (by simp)
    rw [this, clopen_empty]; simp
  | @insert a s ha ih =>
    let S : MeasSet Ω := ⟨⋃ i ∈ s, (F i).1, MeasurableSet.biUnion s.countable_toSet fun i _ => (F i).2⟩
    have hEq : (⟨⋃ i ∈ insert a s, (F i).1,
        MeasurableSet.biUnion (insert a s).countable_toSet fun i _ => (F i).2⟩ : MeasSet Ω) =
        ⟨(F a).1 ∪ S.1, (F a).2.union S.2⟩ := Subtype.ext (by simp [S])
    rw [hEq, clopen_union (F a) S, ih]
    simp

lemma clopen_biInter {ι : Type*} (s : Finset ι) (F : ι → MeasSet Ω) :
    clopen ⟨⋂ i ∈ s, (F i).1, MeasurableSet.biInter s.countable_toSet fun i _ => (F i).2⟩ =
      ⋂ i ∈ s, clopen (F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have : (⟨⋂ i ∈ (∅ : Finset ι), (F i).1,
        MeasurableSet.biInter (∅ : Finset ι).countable_toSet fun i _ => (F i).2⟩ : MeasSet Ω) =
        ⟨Set.univ, .univ⟩ := Subtype.ext (by simp)
    rw [this, clopen_univ]; simp
  | @insert a s ha ih =>
    let S : MeasSet Ω := ⟨⋂ i ∈ s, (F i).1, MeasurableSet.biInter s.countable_toSet fun i _ => (F i).2⟩
    have hEq : (⟨⋂ i ∈ insert a s, (F i).1,
        MeasurableSet.biInter (insert a s).countable_toSet fun i _ => (F i).2⟩ : MeasSet Ω) =
        ⟨(F a).1 ∩ S.1, (F a).2.inter S.2⟩ := Subtype.ext (by simp [S])
    rw [hEq, clopen_inter (F a) S, ih]
    simp

def ev (ω : Ω) : StoneSpace Ω :=
  ⟨fun A => @decide (ω ∈ A.1) (Classical.propDecidable _), by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro A B
      by_cases hA : ω ∈ A.1 <;> by_cases hB : ω ∈ B.1 <;> simp [hA, hB]
    · intro A
      by_cases hA : ω ∈ A.1 <;> simp [hA]⟩

@[simp]
lemma ev_mem_clopen (ω : Ω) (A : MeasSet Ω) :
    ev ω ∈ clopen A ↔ ω ∈ A.1 := by
  change (@decide (ω ∈ A.1) (Classical.propDecidable _) = true) ↔ ω ∈ A.1
  simp

lemma clopen_mono {A B : MeasSet Ω} (h : A.1 ⊆ B.1) : clopen A ⊆ clopen B := by
  have hEq : (⟨A.1 ∪ B.1, A.2.union B.2⟩ : MeasSet Ω) = B :=
    Subtype.ext (Set.union_eq_right.mpr h)
  intro φ hφ
  have : φ ∈ clopen A ∪ clopen B := Or.inl hφ
  rwa [← clopen_union, hEq] at this

lemma clopen_eq_empty_iff {A : MeasSet Ω} : clopen A = ∅ ↔ A.1 = ∅ := by
  constructor
  · intro h
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hω
    have : ev ω ∈ clopen A := (ev_mem_clopen ω A).mpr hω
    rw [h] at this
    exact this
  · intro h
    have hEq : A = ⟨∅, .empty⟩ := Subtype.ext h
    rw [hEq, clopen_empty]

lemma disjoint_clopen_iff {A B : MeasSet Ω} :
    Disjoint (clopen A) (clopen B) ↔ Disjoint A.1 B.1 := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty,
    ← clopen_inter, clopen_eq_empty_iff]

lemma exists_clopen_subset_of_mem_isOpen {x : StoneSpace Ω} {U : Set (StoneSpace Ω)}
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ A : MeasSet Ω, x ∈ clopen A ∧ clopen A ⊆ U := by
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV_open, rfl⟩ := hU
  rw [isOpen_pi_iff] at hV_open
  obtain ⟨I, u, hu, hpi⟩ := hV_open x.1 hx
  let B : MeasSet Ω → MeasSet Ω := fun a =>
    if x.1 a = true then a else ⟨a.1ᶜ, a.2.compl⟩
  let A : MeasSet Ω :=
    ⟨⋂ a ∈ I, (B a).1, MeasurableSet.biInter I.countable_toSet fun a _ => (B a).2⟩
  refine ⟨A, ?_, ?_⟩
  · rw [clopen_biInter]
    simp only [Set.mem_iInter]
    intro a _
    dsimp [B]
    cases hxa : x.1 a
    · simp [clopen, x.2.2.2.2, hxa]
    · simp [clopen, hxa]
  · intro y hy
    rw [clopen_biInter] at hy
    simp only [Set.mem_iInter] at hy
    apply hpi
    intro a ha
    have hya := hy a ha
    dsimp [B] at hya
    have heq : y.1 a = x.1 a := by
      cases hxa : x.1 a
      · simp [clopen, y.2.2.2.2, hxa] at hya
        exact hya
      · simp [clopen, hxa] at hya
        exact hya
    rw [heq]
    exact (hu a ha).2

lemma exists_clopen_between_compact_open {C U : Set (StoneSpace Ω)}
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ A : MeasSet Ω, C ⊆ clopen A ∧ clopen A ⊆ U := by
  have hcover : ∀ x : StoneSpace Ω, x ∈ C →
      ∃ A : MeasSet Ω, x ∈ clopen A ∧ clopen A ⊆ U :=
    fun x hx => exists_clopen_subset_of_mem_isOpen hU (hCU hx)
  choose F hFx hFU using fun x : C => hcover x.1 x.2
  have hCsub : C ⊆ ⋃ x : C, clopen (F x) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hFx ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : C => clopen (F x))
    (fun x => (isClopen_clopen (F x)).isOpen) hCsub
  let A : MeasSet Ω :=
    ⟨⋃ x ∈ s, (F x).1, MeasurableSet.biUnion s.countable_toSet fun x _ => (F x).2⟩
  refine ⟨A, ?_, ?_⟩
  · rw [clopen_biUnion]
    exact hs
  · rw [clopen_biUnion]
    exact Set.iUnion₂_subset fun x _ => hFU x

lemma exists_measSet_of_isClopen {W : Set (StoneSpace Ω)} (hW : IsClopen W) :
    ∃ A : MeasSet Ω, clopen A = W := by
  obtain ⟨A, h1, h2⟩ := exists_clopen_between_compact_open hW.isClosed.isCompact hW.isOpen Subset.rfl
  exact ⟨A, Subset.antisymm h2 h1⟩

lemma exists_pairwiseDisjoint_clopen_sep {N : ℕ}
    (C O : Fin N → Set (StoneSpace Ω))
    (hC : ∀ r, IsCompact (C r))
    (hO : ∀ r, IsOpen (O r))
    (hCO : ∀ r, C r ⊆ O r)
    (hdisj : Pairwise fun r s => Disjoint (C r) (C s)) :
    ∃ V : Fin N → Set (StoneSpace Ω),
      (∀ r, IsClopen (V r)) ∧
      (∀ r, C r ⊆ V r) ∧
      (∀ r, V r ⊆ O r) ∧
      Pairwise fun r s => Disjoint (V r) (V s) := by
  have hW : ∀ r : Fin N, ∃ W : Set (StoneSpace Ω),
      IsClopen W ∧ C r ⊆ W ∧ W ⊆ O r ∧ ∀ s, s ≠ r → Disjoint W (C s) := by
    intro r
    let Kother : Set (StoneSpace Ω) := ⋃ (s : Fin N) (_ : s ≠ r), C s
    have hKother_closed : IsClosed Kother :=
      isClosed_iUnion_of_finite fun s => isClosed_iUnion_of_finite fun _ => (hC s).isClosed
    have hU_open : IsOpen (O r \ Kother) := (hO r).sdiff hKother_closed
    have hCsub : C r ⊆ O r \ Kother := by
      intro x hx
      refine ⟨hCO r hx, ?_⟩
      simp only [Kother, Set.mem_iUnion, not_exists]
      intro s hsr hxs
      exact (hdisj hsr.symm).le_bot ⟨hx, hxs⟩
    obtain ⟨A, h1, h2⟩ := exists_clopen_between_compact_open (hC r) hU_open hCsub
    refine ⟨clopen A, isClopen_clopen A, h1, fun x hx => (h2 hx).1, fun s hsr => ?_⟩
    rw [Set.disjoint_left]
    intro x hxW hxCs
    exact (h2 hxW).2 (Set.mem_iUnion₂.mpr ⟨s, hsr, hxCs⟩)
  choose W hW_clopen hW_C hW_O hW_disj using hW
  let V : Fin N → Set (StoneSpace Ω) := fun r =>
    W r \ ⋃ (s : Fin N) (_ : s < r), W s
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro r
    have hU : IsClopen (⋃ (s : Fin N) (_ : s < r), W s) :=
      isClopen_iUnion_of_finite fun s => isClopen_iUnion_of_finite fun _ => hW_clopen s
    exact (hW_clopen r).diff hU
  · intro r x hx
    refine ⟨hW_C r hx, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro s hsr hxWs
    exact (hW_disj s r hsr.ne').le_bot ⟨hxWs, hx⟩
  · intro r x hx
    exact hW_O r hx.1
  · intro r s hrs
    rw [Set.disjoint_left]
    intro x hxr hxs
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · exact hxs.2 (Set.mem_iUnion₂.mpr ⟨r, hlt, hxr.1⟩)
    · exact hxr.2 (Set.mem_iUnion₂.mpr ⟨s, hgt, hxs.1⟩)

def indicatorClopen (A : MeasSet Ω) : StoneSpace Ω →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨(clopen A).indicator (fun _ => (1 : ℝ)), by
    have hcl := isClopen_clopen A
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ clopen A
    · have hev : (clopen A).indicator (fun _ => (1 : ℝ)) =ᶠ[nhds x] fun _ => 1 := by
        filter_upwards [hcl.isOpen.mem_nhds hx] with y hy
        simp [hy]
      exact (continuousAt_const (y := (1 : ℝ))).congr hev.symm
    · have hev : (clopen A).indicator (fun _ => (1 : ℝ)) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [hcl.isClosed.isOpen_compl.mem_nhds hx] with y hy
        have hny : y ∉ clopen A := hy
        simp [hny]
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm⟩

@[simp]
lemma indicatorClopen_apply (A : MeasSet Ω) (x : StoneSpace Ω) :
    indicatorClopen A x = (clopen A).indicator (fun _ => (1 : ℝ)) x := rfl

lemma indicatorClopen_nonneg (A : MeasSet Ω) (x : StoneSpace Ω) :
    0 ≤ indicatorClopen A x := by
  by_cases hx : x ∈ clopen A <;> simp [hx]

lemma indicatorClopen_le_one (A : MeasSet Ω) (x : StoneSpace Ω) :
    indicatorClopen A x ≤ 1 := by
  by_cases hx : x ∈ clopen A <;> simp [hx]

lemma indicatorClopen_ev (A : MeasSet Ω) (ω : Ω) :
    (clopen A).indicator (fun _ => (1 : ℝ)) (ev ω) = A.1.indicator (fun _ => (1 : ℝ)) ω := by
  by_cases h : ω ∈ A.1 <;> simp [h]

lemma exists_clopen_simple_approx (F : StoneSpace Ω →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (B : Fin m → MeasSet Ω),
      (Pairwise fun i j => Disjoint (B i).1 (B j).1) ∧
      (⋃ i : Fin m, (B i).1) = Set.univ ∧
      (∀ i, ∃ x : StoneSpace Ω, x ∈ clopen (B i) ∧ c i = F x) ∧
      ∀ x : StoneSpace Ω,
        |F x - ∑ i : Fin m, c i * indicatorClopen (B i) x| ≤ ε := by
  have hcov : ∀ x : StoneSpace Ω, ∃ A : MeasSet Ω,
      x ∈ clopen A ∧ ∀ y ∈ clopen A, |F y - F x| < ε / 2 := by
    intro x
    have hU : IsOpen { y : StoneSpace Ω | |F y - F x| < ε / 2 } :=
      isOpen_lt ((F.continuous.sub continuous_const).abs) continuous_const
    have hxU : x ∈ { y : StoneSpace Ω | |F y - F x| < ε / 2 } := by
      simpa using half_pos hε
    exact exists_clopen_subset_of_mem_isOpen hU hxU
  choose A hAx hAeps using hcov
  have huniv : (Set.univ : Set (StoneSpace Ω)) ⊆ ⋃ x : StoneSpace Ω, clopen (A x) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hAx x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => clopen (A x))
    (fun x => (isClopen_clopen (A x)).isOpen) huniv
  classical
  let e := s.equivFin
  let m₀ := s.card
  let A' : Fin m₀ → MeasSet Ω := fun i => A (e.symm i).1
  let D : Fin m₀ → MeasSet Ω := fun i =>
    ⟨(A' i).1 \ ⋃ (j : Fin m₀) (_ : j < i), (A' j).1,
      (A' i).2.diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ => (A' j).2)⟩
  let nonemptyIdx := Finset.univ.filter (fun i : Fin m₀ => (D i).1.Nonempty)
  let e' := nonemptyIdx.equivFin
  let m := nonemptyIdx.card
  let B : Fin m → MeasSet Ω := fun k => D (e'.symm k).1
  have hB_nonempty : ∀ k : Fin m, (clopen (B k)).Nonempty := by
    intro k
    have hk : (B k).1.Nonempty := (Finset.mem_filter.mp (e'.symm k).2).2
    obtain ⟨ω, hω⟩ := hk
    exact ⟨ev ω, (ev_mem_clopen ω (B k)).mpr hω⟩
  choose xB hxB using hB_nonempty
  let c : Fin m → ℝ := fun k => F (xB k)
  have hD_disj : Pairwise fun i j : Fin m₀ => Disjoint (D i).1 (D j).1 := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hωj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hωi.1⟩)
    · exact hωi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hωj.1⟩)
  have hD_cover : (⋃ i : Fin m₀, (D i).1) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hmem : ev ω ∈ ⋃ x ∈ s, clopen (A x) := hs (Set.mem_univ _)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨x, hxs, hxω⟩ := hmem
    have hex : ∃ i : Fin m₀, ω ∈ (A' i).1 := by
      refine ⟨e ⟨x, hxs⟩, ?_⟩
      dsimp [A']
      rw [Equiv.symm_apply_apply]
      exact (ev_mem_clopen ω (A x)).mp hxω
    let i₀ := Nat.find (show ∃ n : ℕ, ∃ h : n < m₀, ω ∈ (A' ⟨n, h⟩).1 by
      obtain ⟨i, hi⟩ := hex; exact ⟨i.1, i.2, hi⟩)
    have hi₀ := Nat.find_spec (show ∃ n : ℕ, ∃ h : n < m₀, ω ∈ (A' ⟨n, h⟩).1 by
      obtain ⟨i, hi⟩ := hex; exact ⟨i.1, i.2, hi⟩)
    obtain ⟨hlt, hmem'⟩ := hi₀
    refine ⟨⟨i₀, hlt⟩, hmem', ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j hj hωj
    exact Nat.find_min _ hj ⟨j.2, hωj⟩
  refine ⟨m, c, B, ?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ hk
    exact hD_disj fun h => hk (e'.symm.injective (Subtype.ext h))
  · ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hω : ω ∈ ⋃ i : Fin m₀, (D i).1 := by rw [hD_cover]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
    have hmem : i ∈ nonemptyIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ω, hi⟩⟩
    refine ⟨e' ⟨i, hmem⟩, ?_⟩
    dsimp [B]
    rw [Equiv.symm_apply_apply]
    exact hi
  · intro k
    exact ⟨xB k, hxB k, rfl⟩
  · intro x
    have hcovB : (⋃ k : Fin m, clopen (B k)) = Set.univ := by
      have h1 : (⟨⋃ k ∈ (Finset.univ : Finset (Fin m)), (B k).1,
          MeasurableSet.biUnion (Finset.univ : Finset (Fin m)).countable_toSet
            fun k _ => (B k).2⟩ : MeasSet Ω) = ⟨Set.univ, .univ⟩ := by
        apply Subtype.ext
        ext ω
        simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_univ, iff_true]
        have hω : ω ∈ ⋃ i : Fin m₀, (D i).1 := by rw [hD_cover]; trivial
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
        have hmem : i ∈ nonemptyIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ω, hi⟩⟩
        exact Set.mem_iUnion.mpr ⟨e' ⟨i, hmem⟩, by dsimp [B]; rw [Equiv.symm_apply_apply]; exact hi⟩
      have h2 := congrArg clopen h1
      rw [clopen_biUnion, clopen_univ] at h2
      simpa using h2
    have hxB_mem : x ∈ ⋃ k : Fin m, clopen (B k) := by rw [hcovB]; trivial
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hxB_mem
    have hsum : ∑ i : Fin m, c i * indicatorClopen (B i) x = c k₀ := by
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne
        have hdisj : Disjoint (clopen (B k)) (clopen (B k₀)) :=
          disjoint_clopen_iff.mpr (hD_disj fun h => hne (e'.symm.injective (Subtype.ext h)))
        have hnot : x ∉ clopen (B k) := fun hx' => hdisj.le_bot ⟨hx', hk₀⟩
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [hsum]
    have hsub : clopen (B k₀) ⊆ clopen (A' (e'.symm k₀).1) :=
      clopen_mono Set.sdiff_subset
    have h1 := hAeps (e.symm (e'.symm k₀).1).1 x (hsub hk₀)
    have h2 := hAeps (e.symm (e'.symm k₀).1).1 (xB k₀) (hsub (hxB k₀))
    have h3 : |F x - F (xB k₀)| ≤
        |F x - F (e.symm (e'.symm k₀).1).1| + |F (xB k₀) - F (e.symm (e'.symm k₀).1).1| := by
      calc |F x - F (xB k₀)|
          = |(F x - F (e.symm (e'.symm k₀).1).1) - (F (xB k₀) - F (e.symm (e'.symm k₀).1).1)| := by
            ring_nf
        _ ≤ |F x - F (e.symm (e'.symm k₀).1).1| + |F (xB k₀) - F (e.symm (e'.symm k₀).1).1| :=
            abs_sub _ _
    dsimp [c]
    linarith

/-! ### Section 3: Metric quotient map from (StoneSpace Ω →ᵇ ℝ) onto Lp ℝ ⊤ μ -/

def evalOnOmega (F : StoneSpace Ω →ᵇ ℝ) : Ω → ℝ := fun ω => F (ev ω)

lemma measurable_evalOnOmega (F : StoneSpace Ω →ᵇ ℝ) : Measurable (evalOnOmega F) := by
  have hstep : ∀ n : ℕ, ∃ s : Ω → ℝ, Measurable s ∧
      ∀ ω : Ω, |evalOnOmega F ω - s ω| ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨m, c, B, _, _, _, happrox⟩ := exists_clopen_simple_approx F hpos
    refine ⟨fun ω => ∑ i : Fin m, c i * (B i).1.indicator (fun _ => (1 : ℝ)) ω, ?_, ?_⟩
    · refine Finset.measurable_sum Finset.univ fun i _ => ?_
      exact measurable_const.mul (measurable_const.indicator (B i).2)
    · intro ω
      have := happrox (ev ω)
      simpa only [evalOnOmega, indicatorClopen_apply, indicatorClopen_ev] using this
  choose s hs_meas hs_bound using hstep
  refine measurable_of_tendsto_metrizable hs_meas (tendsto_pi_nhds.mpr fun ω => ?_)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    gcongr
  exact (hs_bound n ω).trans_lt (hle.trans_lt hN)

lemma memLp_evalOnOmega (μ : Measure Ω) (F : StoneSpace Ω →ᵇ ℝ) :
    MemLp (evalOnOmega F) ⊤ μ :=
  memLp_top_of_bound (measurable_evalOnOmega F).aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun ω => F.norm_coe_le_norm (ev ω))

def evalToLp (μ : Measure Ω) (F : StoneSpace Ω →ᵇ ℝ) : Lp ℝ ⊤ μ :=
  (memLp_evalOnOmega μ F).toLp (evalOnOmega F)

lemma norm_evalToLp_le (μ : Measure Ω) (F : StoneSpace Ω →ᵇ ℝ) :
    ‖evalToLp μ F‖ ≤ ‖F‖ := by
  rw [evalToLp, Lp.norm_toLp, eLpNorm_exponent_top]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg F) ?_
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun ω => F.norm_coe_le_norm (ev ω))

def quotientMap (μ : Measure Ω) : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] Lp ℝ ⊤ μ :=
  LinearMap.mkContinuous
    { toFun := evalToLp μ
      map_add' := fun F G => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_evalOnOmega μ (F + G)),
          Lp.coeFn_add (evalToLp μ F) (evalToLp μ G),
          MemLp.coeFn_toLp (memLp_evalOnOmega μ F),
          MemLp.coeFn_toLp (memLp_evalOnOmega μ G)] with ω h1 h2 h3 h4
        dsimp only [evalToLp] at h2 ⊢
        rw [h1, h2, Pi.add_apply, h3, h4]
        rfl
      map_smul' := fun c F => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_evalOnOmega μ (c • F)),
          Lp.coeFn_smul c (evalToLp μ F),
          MemLp.coeFn_toLp (memLp_evalOnOmega μ F)] with ω h1 h2 h3
        dsimp only [evalToLp] at h2 ⊢
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        rfl }
    1
    (fun F => by simpa using norm_evalToLp_le μ F)

lemma norm_quotientMap_le (μ : Measure Ω) (F : StoneSpace Ω →ᵇ ℝ) :
    ‖quotientMap μ F‖ ≤ ‖F‖ :=
  norm_evalToLp_le μ F

lemma exists_lift_to_stoneSpace (μ : Measure Ω) (x : Lp ℝ ⊤ μ) :
    ∃ F : StoneSpace Ω →ᵇ ℝ, quotientMap μ F = x ∧ ‖F‖ ≤ ‖x‖ := by
  by_cases hx0 : ‖x‖ = 0
  · refine ⟨0, ?_, by simp⟩
    have hx : x = 0 := norm_eq_zero.mp hx0
    rw [hx, map_zero]
  have hM_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
  set M := ‖x‖
  have hf_meas : Measurable (x : Ω → ℝ) := (Lp.stronglyMeasurable x).measurable
  have hf_ae : ∀ᵐ ω ∂μ, |x ω| ≤ M := by
    have hlt : eLpNorm (x : Ω → ℝ) ⊤ μ ≠ ⊤ := Lp.eLpNorm_ne_top x
    have hae := ae_le_eLpNormEssSup (f := (x : Ω → ℝ)) (μ := μ)
    rw [← eLpNorm_exponent_top] at hae
    filter_upwards [hae] with ω hω
    have h1 : ENNReal.toReal ‖x ω‖ₑ ≤ ENNReal.toReal (eLpNorm (x : Ω → ℝ) ⊤ μ) :=
      ENNReal.toReal_mono hlt hω
    have hM_eq : ENNReal.toReal (eLpNorm (x : Ω → ℝ) ⊤ μ) = M := by
      rw [← Lp.norm_def]
    rw [hM_eq] at h1
    simpa [Real.norm_eq_abs] using h1
  let y : Ω → ℝ := fun ω => if |x ω| ≤ M then x ω else 0
  have hy_meas : Measurable y :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf_meas) measurable_const)
      hf_meas measurable_const
  have hy_bound : ∀ ω, |y ω| ≤ M := by
    intro ω
    dsimp [y]
    split_ifs with h
    · exact h
    · simpa using hM_pos.le
  have hy_ae : y =ᵐ[μ] (x : Ω → ℝ) := by
    filter_upwards [hf_ae] with ω hω
    simp [y, hω]
  let binSet : (n : ℕ) → Fin (2 * 2 ^ n) → Set ℝ := fun n k =>
    let N : ℝ := (2 ^ n : ℕ)
    let h : ℝ := M / N
    let a : ℝ := (-M) + (k.1 : ℝ) * h
    let b : ℝ := (-M) + ((k.1 : ℝ) + 1) * h
    if k.1 + 1 = 2 * 2 ^ n then Set.Icc a M else Set.Ico a b
  let binVal : (n : ℕ) → Fin (2 * 2 ^ n) → ℝ := fun n k =>
    (-M) + ((k.1 : ℝ) + 1 / 2) * (M / (2 ^ n : ℕ))
  have hbin_meas : ∀ n k, MeasurableSet (binSet n k) := by
    intro n k
    dsimp [binSet]
    split_ifs
    · exact measurableSet_Icc
    · exact measurableSet_Ico
  have hbin_val_bound : ∀ n k, |binVal n k| ≤ M := by
    intro n k
    dsimp [binVal]
    have hN : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
    have hk1 : (k.1 : ℝ) + 1 ≤ 2 * (2 ^ n : ℕ) := by
      have : k.1 + 1 ≤ 2 * 2 ^ n := k.2
      exact_mod_cast this
    rw [abs_le]
    constructor
    · have : 0 ≤ ((k.1 : ℝ) + 1 / 2) * (M / (2 ^ n : ℕ)) := by positivity
      linarith
    · have h1 : ((k.1 : ℝ) + 1 / 2) * (M / (2 ^ n : ℕ)) ≤ (2 * (2 ^ n : ℕ)) * (M / (2 ^ n : ℕ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      have h2 : (2 * ((2 ^ n : ℕ) : ℝ)) * (M / (2 ^ n : ℕ)) = 2 * M := by
        field_simp [hN.ne']
      linarith
  have hbin_approx : ∀ n k t, t ∈ binSet n k → |t - binVal n k| ≤ M / (2 ^ n : ℕ) := by
    intro n k t ht
    have hN : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
    have h_pos : 0 < M / (2 ^ n : ℕ) := by positivity
    dsimp [binSet] at ht
    dsimp [binVal]
    split_ifs at ht with hlast
    · have h2 : ((k.1 : ℝ) + 1) * (M / (2 ^ n : ℕ)) = 2 * M := by
        have hk : ((k.1 : ℝ) + 1) = 2 * ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hlast
        rw [hk]
        field_simp [hN.ne']
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
  have hbin_disj : ∀ n, Pairwise fun i j : Fin (2 * 2 ^ n) => Disjoint (binSet n i) (binSet n j) := by
    intro n i j hij
    rw [Set.disjoint_left]
    intro t hti htj
    have hN : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
    have h_pos : 0 < M / (2 ^ n : ℕ) := by positivity
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hne : i.1 + 1 ≠ 2 * 2 ^ n := by omega
      have hile : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      dsimp [binSet] at hti htj
      rw [if_neg hne] at hti
      have hbi : (-M) + ((i.1 : ℝ) + 1) * (M / (2 ^ n : ℕ)) ≤ (-M) + (j.1 : ℝ) * (M / (2 ^ n : ℕ)) := by
        have := mul_le_mul_of_nonneg_right hile h_pos.le
        linarith
      split_ifs at htj <;> linarith [hti.2, htj.1]
    · have hne : j.1 + 1 ≠ 2 * 2 ^ n := by omega
      have hjle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      dsimp [binSet] at hti htj
      rw [if_neg hne] at htj
      have hbj : (-M) + ((j.1 : ℝ) + 1) * (M / (2 ^ n : ℕ)) ≤ (-M) + (i.1 : ℝ) * (M / (2 ^ n : ℕ)) := by
        have := mul_le_mul_of_nonneg_right hjle h_pos.le
        linarith
      split_ifs at hti <;> linarith [htj.2, hti.1]
  have hbin_cover : ∀ n t, |t| ≤ M → ∃ k : Fin (2 * 2 ^ n), t ∈ binSet n k := by
    intro n t ht
    rw [abs_le] at ht
    have h2n_pos : 0 < 2 * 2 ^ n := by positivity
    have hN : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
    have h_pos : 0 < M / (2 ^ n : ℕ) := by positivity
    by_cases htM : t = M
    · refine ⟨⟨2 * 2 ^ n - 1, by omega⟩, ?_⟩
      dsimp [binSet]
      have hlast : 2 * 2 ^ n - 1 + 1 = 2 * 2 ^ n := by omega
      rw [if_pos hlast]
      have hle : ((2 * 2 ^ n - 1 : ℕ) : ℝ) * (M / (2 ^ n : ℕ)) ≤ 2 * M := by
        have h1 : ((2 * 2 ^ n - 1 : ℕ) : ℝ) ≤ 2 * ((2 ^ n : ℕ) : ℝ) := by
          have : 2 * 2 ^ n - 1 ≤ 2 * 2 ^ n := Nat.sub_le _ _
          exact_mod_cast this
        calc ((2 * 2 ^ n - 1 : ℕ) : ℝ) * (M / (2 ^ n : ℕ))
            ≤ (2 * ((2 ^ n : ℕ) : ℝ)) * (M / (2 ^ n : ℕ)) :=
              mul_le_mul_of_nonneg_right h1 h_pos.le
          _ = 2 * M := by field_simp [hN.ne']
      exact ⟨by linarith, by linarith⟩
    · have htlt : t < M := lt_of_le_of_ne ht.2 htM
      let q : ℝ := (t + M) / (M / (2 ^ n : ℕ))
      have hq_nonneg : 0 ≤ q := div_nonneg (by linarith [ht.1]) h_pos.le
      have hq_lt : q < (2 * 2 ^ n : ℕ) := by
        dsimp [q]
        rw [div_lt_iff₀ h_pos]
        have h2 : ((2 * 2 ^ n : ℕ) : ℝ) * (M / (2 ^ n : ℕ)) = 2 * M := by
          push_cast; field_simp [hN.ne']
        linarith
      let k := Nat.floor q
      have hk_lt : k < 2 * 2 ^ n := (Nat.floor_lt hq_nonneg).mpr hq_lt
      refine ⟨⟨k, hk_lt⟩, ?_⟩
      have hk1 : (k : ℝ) ≤ q := Nat.floor_le hq_nonneg
      have hk2 : q < (k : ℝ) + 1 := Nat.lt_floor_add_one q
      have hlo : (-M) + (k : ℝ) * (M / (2 ^ n : ℕ)) ≤ t := by
        have := (le_div_iff₀ h_pos).mp hk1
        linarith
      have hhi : t < (-M) + ((k : ℝ) + 1) * (M / (2 ^ n : ℕ)) := by
        have := (div_lt_iff₀ h_pos).mp hk2
        linarith
      dsimp [binSet]
      split_ifs
      · exact ⟨hlo, ht.2⟩
      · exact ⟨hlo, hhi⟩
  let A : (n : ℕ) → Fin (2 * 2 ^ n) → MeasSet Ω := fun n k =>
    ⟨y ⁻¹' (binSet n k), hy_meas (hbin_meas n k)⟩
  let s : ℕ → StoneSpace Ω →ᵇ ℝ := fun n =>
    ∑ k : Fin (2 * 2 ^ n), binVal n k • indicatorClopen (A n k)
  have hA_disj : ∀ n, Pairwise fun i j => Disjoint (A n i).1 (A n j).1 := fun n i j hij =>
    (hbin_disj n hij).preimage y
  have hA_cover : ∀ n, (⋃ k : Fin (2 * 2 ^ n), clopen (A n k)) = Set.univ := by
    intro n
    have h1 : (⟨⋃ k ∈ (Finset.univ : Finset (Fin (2 * 2 ^ n))), (A n k).1,
        MeasurableSet.biUnion (Finset.univ : Finset _).countable_toSet fun k _ => (A n k).2⟩ :
        MeasSet Ω) = ⟨Set.univ, .univ⟩ := by
      apply Subtype.ext
      ext ω
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨k, hk⟩ := hbin_cover n (y ω) (hy_bound ω)
      exact ⟨k, hk⟩
    have h2 := congrArg clopen h1
    rw [clopen_biUnion, clopen_univ] at h2
    simpa using h2
  have hs_eval : ∀ n φ k, φ ∈ clopen (A n k) → s n φ = binVal n k := by
    intro n φ k hφk
    have hsum : s n φ = ∑ i : Fin (2 * 2 ^ n), binVal n i * indicatorClopen (A n i) φ := by
      rw [bcf_sum_apply]
      rfl
    rw [hsum, Finset.sum_eq_single k]
    · simp [hφk]
    · intro i _ hne
      have hdisj := disjoint_clopen_iff.mpr (hA_disj n hne)
      have hnot : φ ∉ clopen (A n i) := fun h => hdisj.le_bot ⟨h, hφk⟩
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hs_norm : ∀ n, ‖s n‖ ≤ M := by
    intro n
    rw [BoundedContinuousFunction.norm_le hM_pos.le]
    intro φ
    have hmem : φ ∈ ⋃ k, clopen (A n k) := by rw [hA_cover n]; trivial
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
    rw [Real.norm_eq_abs, hs_eval n φ k hk]
    exact hbin_val_bound n k
  have hs_ev_approx : ∀ n ω, |y ω - s n (ev ω)| ≤ M / (2 ^ n : ℕ) := by
    intro n ω
    obtain ⟨k, hk⟩ := hbin_cover n (y ω) (hy_bound ω)
    have hmem : ev ω ∈ clopen (A n k) := (ev_mem_clopen ω (A n k)).mpr hk
    rw [hs_eval n (ev ω) k hmem]
    exact hbin_approx n k (y ω) hk
  have hs_dist : ∀ n m, dist (s n) (s m) ≤ M / (2 ^ n : ℕ) + M / (2 ^ m : ℕ) := by
    intro n m
    rw [dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
    intro φ
    have hmem1 : φ ∈ ⋃ k, clopen (A n k) := by rw [hA_cover n]; trivial
    have hmem2 : φ ∈ ⋃ k, clopen (A m k) := by rw [hA_cover m]; trivial
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp hmem1
    obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp hmem2
    let I12 : MeasSet Ω := ⟨(A n k₁).1 ∩ (A m k₂).1, (A n k₁).2.inter (A m k₂).2⟩
    have hne_cl : clopen I12 ≠ ∅ := by
      rw [clopen_inter]
      exact Set.Nonempty.ne_empty ⟨φ, hk₁, hk₂⟩
    have hne_om : I12.1.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (mt (clopen_eq_empty_iff (A := I12)).mpr hne_cl)
    obtain ⟨ω, hω1, hω2⟩ := hne_om
    have he1 : s n φ = s n (ev ω) := by
      rw [hs_eval n φ k₁ hk₁, hs_eval n (ev ω) k₁ ((ev_mem_clopen ω (A n k₁)).mpr hω1)]
    have he2 : s m φ = s m (ev ω) := by
      rw [hs_eval m φ k₂ hk₂, hs_eval m (ev ω) k₂ ((ev_mem_clopen ω (A m k₂)).mpr hω2)]
    change |s n φ - s m φ| ≤ M / (2 ^ n : ℕ) + M / (2 ^ m : ℕ)
    rw [he1, he2]
    calc |s n (ev ω) - s m (ev ω)|
        = |(y ω - s m (ev ω)) - (y ω - s n (ev ω))| := by ring_nf
      _ ≤ |y ω - s m (ev ω)| + |y ω - s n (ev ω)| := abs_sub _ _
      _ ≤ M / (2 ^ m : ℕ) + M / (2 ^ n : ℕ) := add_le_add (hs_ev_approx m ω) (hs_ev_approx n ω)
      _ = M / (2 ^ n : ℕ) + M / (2 ^ m : ℕ) := add_comm _ _
  have hs_cauchy : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ => M / ((2 ^ n : ℕ) : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 := h1.const_mul M
      simp only [mul_zero] at h2
      refine h2.congr fun n => ?_
      push_cast
      rw [one_div, inv_pow, div_eq_mul_inv]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn m hm => ?_⟩
    have hn' : M / ((2 ^ n : ℕ) : ℝ) < ε / 2 := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have hm' : M / ((2 ^ m : ℕ) : ℝ) < ε / 2 := by
      have := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    exact (hs_dist n m).trans_lt (by linarith)
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hs_cauchy
  refine ⟨F, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_evalOnOmega μ F), hy_ae] with ω hω1 hω2
    change (evalToLp μ F : Ω → ℝ) ω = x ω
    dsimp only [evalToLp]
    rw [hω1]
    have hF_ev : Tendsto (fun n => s n (ev ω)) atTop (nhds (F (ev ω))) :=
      ((continuous_eval_const (ev ω)).continuousAt.tendsto).comp hF
    have hy_ev : Tendsto (fun n => s n (ev ω)) atTop (nhds (y ω)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htend : Tendsto (fun n : ℕ => M / ((2 ^ n : ℕ) : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 := h1.const_mul M
        simp only [mul_zero] at h2
        refine h2.congr fun n => ?_
        push_cast
        rw [one_div, inv_pow, div_eq_mul_inv]
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      refine ⟨N, fun n hn => ?_⟩
      have hn' : M / ((2 ^ n : ℕ) : ℝ) < ε := by
        have := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this
      rw [Real.dist_eq, abs_sub_comm]
      exact (hs_ev_approx n ω).trans_lt hn'
    have heq : F (ev ω) = y ω := tendsto_nhds_unique hF_ev hy_ev
    exact heq.trans hω2
  · have hnorm_tend : Tendsto (fun n => ‖s n‖) atTop (nhds ‖F‖) := hF.norm
    exact le_of_tendsto hnorm_tend (Eventually.of_forall hs_norm)

end StoneSpace

/-! ### Section 4: Jordan decomposition, Riesz measures, and Abel summation -/

section JordanAndRiesz

variable {K : Type} [TopologicalSpace K] [CompactSpace K]

def posFn (F : K →ᵇ ℝ) : K →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => max (F x) 0, F.continuous.max continuous_const⟩

def negFn (F : K →ᵇ ℝ) : K →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => max (-F x) 0, F.continuous.neg.max continuous_const⟩

def absFn (F : K →ᵇ ℝ) : K →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => |F x|, F.continuous.abs⟩

lemma posFn_nonneg (F : K →ᵇ ℝ) (x : K) : 0 ≤ posFn F x := le_max_right _ _
lemma negFn_nonneg (F : K →ᵇ ℝ) (x : K) : 0 ≤ negFn F x := le_max_right _ _
lemma absFn_nonneg (F : K →ᵇ ℝ) (x : K) : 0 ≤ absFn F x := abs_nonneg _

lemma posFn_sub_negFn (F : K →ᵇ ℝ) : posFn F - negFn F = F := by
  ext x
  change max (F x) 0 - max (-F x) 0 = F x
  rcases le_total 0 (F x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

lemma norm_posFn_le (F : K →ᵇ ℝ) : ‖posFn F‖ ≤ ‖F‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg F)]
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (posFn_nonneg F x)]
  exact max_le ((le_abs_self (F x)).trans (F.norm_coe_le_norm x)) (norm_nonneg F)

lemma norm_negFn_le (F : K →ᵇ ℝ) : ‖negFn F‖ ≤ ‖F‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg F)]
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (negFn_nonneg F x)]
  exact max_le ((neg_le_abs (F x)).trans (F.norm_coe_le_norm x)) (norm_nonneg F)

def posVal (f : (K →ᵇ ℝ) →L[ℝ] ℝ) (F : K →ᵇ ℝ) : ℝ :=
  sSup { r : ℝ | ∃ G : K →ᵇ ℝ, (∀ x, 0 ≤ G x ∧ G x ≤ F x) ∧ r = f G }

omit [CompactSpace K] in
lemma posVal_bddAbove (f : (K →ᵇ ℝ) →L[ℝ] ℝ) (F : K →ᵇ ℝ) :
    BddAbove { r : ℝ | ∃ G : K →ᵇ ℝ, (∀ x, 0 ≤ G x ∧ G x ≤ F x) ∧ r = f G } := by
  refine ⟨‖f‖ * ‖F‖, ?_⟩
  rintro r ⟨G, hG, rfl⟩
  have hGn : ‖G‖ ≤ ‖F‖ := by
    rw [BoundedContinuousFunction.norm_le (norm_nonneg F)]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hG x).1]
    exact (hG x).2.trans ((le_abs_self (F x)).trans (F.norm_coe_le_norm x))
  calc f G ≤ |f G| := le_abs_self _
    _ ≤ ‖f‖ * ‖G‖ := f.le_opNorm G
    _ ≤ ‖f‖ * ‖F‖ := mul_le_mul_of_nonneg_left hGn (norm_nonneg f)

omit [CompactSpace K] in
lemma posVal_nonempty (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {F : K →ᵇ ℝ} (hF : ∀ x, 0 ≤ F x) :
    { r : ℝ | ∃ G : K →ᵇ ℝ, (∀ x, 0 ≤ G x ∧ G x ≤ F x) ∧ r = f G }.Nonempty :=
  ⟨0, 0, fun x => ⟨le_rfl, hF x⟩, (map_zero f).symm⟩

omit [CompactSpace K] in
lemma posVal_nonneg (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {F : K →ᵇ ℝ} (hF : ∀ x, 0 ≤ F x) :
    0 ≤ posVal f F :=
  le_csSup (posVal_bddAbove f F) ⟨0, fun x => ⟨le_rfl, hF x⟩, (map_zero f).symm⟩

omit [CompactSpace K] in
lemma le_posVal (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {F : K →ᵇ ℝ} (hF : ∀ x, 0 ≤ F x) :
    f F ≤ posVal f F :=
  le_csSup (posVal_bddAbove f F) ⟨F, fun x => ⟨hF x, le_rfl⟩, rfl⟩

omit [CompactSpace K] in
lemma posVal_le_norm (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {F : K →ᵇ ℝ} (hF : ∀ x, 0 ≤ F x) :
    posVal f F ≤ ‖f‖ * ‖F‖ := by
  refine csSup_le (posVal_nonempty f hF) ?_
  rintro r ⟨G, hG, rfl⟩
  have hGn : ‖G‖ ≤ ‖F‖ := by
    rw [BoundedContinuousFunction.norm_le (norm_nonneg F)]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hG x).1]
    exact (hG x).2.trans ((le_abs_self (F x)).trans (F.norm_coe_le_norm x))
  exact (le_abs_self _).trans ((f.le_opNorm G).trans (mul_le_mul_of_nonneg_left hGn (norm_nonneg f)))

omit [CompactSpace K] in
lemma posVal_zero (f : (K →ᵇ ℝ) →L[ℝ] ℝ) : posVal f 0 = 0 := by
  apply le_antisymm
  · have := posVal_le_norm f (F := (0 : K →ᵇ ℝ)) (fun _ => le_rfl)
    simpa using this
  · exact posVal_nonneg f (fun _ => le_rfl)

omit [CompactSpace K] in
lemma posVal_smul (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    {F : K →ᵇ ℝ} (hF : ∀ x, 0 ≤ F x) :
    posVal f (c • F) = c * posVal f F := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [posVal_zero]
  apply le_antisymm
  · refine csSup_le (posVal_nonempty f fun x => mul_nonneg hc (hF x)) ?_
    rintro r ⟨G, hG, rfl⟩
    have hG' : ∀ x, 0 ≤ (c⁻¹ • G) x ∧ (c⁻¹ • G) x ≤ F x := fun x => by
      change 0 ≤ c⁻¹ * G x ∧ c⁻¹ * G x ≤ F x
      refine ⟨mul_nonneg (inv_nonneg.mpr hc) (hG x).1, ?_⟩
      rw [inv_mul_le_iff₀ hcpos]
      exact (hG x).2
    have hle : f (c⁻¹ • G) ≤ posVal f F := le_csSup (posVal_bddAbove f F) ⟨c⁻¹ • G, hG', rfl⟩
    rw [map_smul, smul_eq_mul] at hle
    have := mul_le_mul_of_nonneg_left hle hc
    rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at this
  · rw [← le_div_iff₀' hcpos]
    refine csSup_le (posVal_nonempty f hF) ?_
    rintro r ⟨G, hG, rfl⟩
    rw [le_div_iff₀' hcpos]
    have hG' : ∀ x, 0 ≤ (c • G) x ∧ (c • G) x ≤ (c • F) x := fun x => by
      change 0 ≤ c * G x ∧ c * G x ≤ c * F x
      exact ⟨mul_nonneg hc (hG x).1, mul_le_mul_of_nonneg_left (hG x).2 hc⟩
    have hle : f (c • G) ≤ posVal f (c • F) :=
      le_csSup (posVal_bddAbove f (c • F)) ⟨c • G, hG', rfl⟩
    simpa [map_smul, smul_eq_mul] using hle

lemma posVal_add (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {F₁ F₂ : K →ᵇ ℝ}
    (hF₁ : ∀ x, 0 ≤ F₁ x) (hF₂ : ∀ x, 0 ≤ F₂ x) :
    posVal f (F₁ + F₂) = posVal f F₁ + posVal f F₂ := by
  apply le_antisymm
  · refine csSup_le (posVal_nonempty f fun x => add_nonneg (hF₁ x) (hF₂ x)) ?_
    rintro r ⟨G, hG, rfl⟩
    let G₁ : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun x => min (G x) (F₁ x), G.continuous.min F₁.continuous⟩
    let G₂ : K →ᵇ ℝ := G - G₁
    have hG₁ : ∀ x, 0 ≤ G₁ x ∧ G₁ x ≤ F₁ x := fun x =>
      ⟨le_min (hG x).1 (hF₁ x), min_le_right _ _⟩
    have hG₂ : ∀ x, 0 ≤ G₂ x ∧ G₂ x ≤ F₂ x := fun x => by
      change 0 ≤ G x - min (G x) (F₁ x) ∧ G x - min (G x) (F₁ x) ≤ F₂ x
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      have hG2 : G x ≤ F₁ x + F₂ x := (hG x).2
      rcases le_total (G x) (F₁ x) with hle | hle
      · rw [min_eq_left hle, sub_self]; exact hF₂ x
      · rw [min_eq_right hle]; linarith
    have hsum : G₁ + G₂ = G := by ext x; simp [G₂]
    calc f G = f (G₁ + G₂) := by rw [hsum]
      _ = f G₁ + f G₂ := map_add f G₁ G₂
      _ ≤ posVal f F₁ + posVal f F₂ :=
        add_le_add (le_csSup (posVal_bddAbove f F₁) ⟨G₁, hG₁, rfl⟩)
          (le_csSup (posVal_bddAbove f F₂) ⟨G₂, hG₂, rfl⟩)
  · have h1 : ∀ G₁ : K →ᵇ ℝ, (∀ x, 0 ≤ G₁ x ∧ G₁ x ≤ F₁ x) →
        f G₁ + posVal f F₂ ≤ posVal f (F₁ + F₂) := by
      intro G₁ hG₁
      rw [add_comm, ← le_sub_iff_add_le]
      refine csSup_le (posVal_nonempty f hF₂) ?_
      rintro r ⟨G₂, hG₂, rfl⟩
      rw [le_sub_iff_add_le, add_comm]
      have hG12 : ∀ x, 0 ≤ (G₁ + G₂) x ∧ (G₁ + G₂) x ≤ (F₁ + F₂) x := fun x =>
        ⟨add_nonneg (hG₁ x).1 (hG₂ x).1, add_le_add (hG₁ x).2 (hG₂ x).2⟩
      rw [← map_add]
      exact le_csSup (posVal_bddAbove f (F₁ + F₂)) ⟨G₁ + G₂, hG12, rfl⟩
    rw [← le_sub_iff_add_le]
    refine csSup_le (posVal_nonempty f hF₁) ?_
    rintro r ⟨G₁, hG₁, rfl⟩
    rw [le_sub_iff_add_le]
    exact h1 G₁ hG₁

lemma posVal_sub_eq (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {A B F : K →ᵇ ℝ}
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (hEq : A - B = F) :
    posVal f (posFn F) - posVal f (negFn F) = posVal f A - posVal f B := by
  have h1 : A + negFn F = B + posFn F := by
    ext x
    have hx := congrArg (fun G : K →ᵇ ℝ => G x) (hEq.trans (posFn_sub_negFn F).symm)
    change A x - B x = posFn F x - negFn F x at hx
    change A x + negFn F x = B x + posFn F x
    linarith
  have h2 := congrArg (posVal f) h1
  rw [posVal_add f hA (negFn_nonneg F), posVal_add f hB (posFn_nonneg F)] at h2
  linarith

def posPart (f : (K →ᵇ ℝ) →L[ℝ] ℝ) : (K →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun F => posVal f (posFn F) - posVal f (negFn F)
      map_add' := fun F₁ F₂ => by
        have hEq : (posFn F₁ + posFn F₂) - (negFn F₁ + negFn F₂) = F₁ + F₂ := by
          ext x
          have h1 := congrArg (fun G : K →ᵇ ℝ => G x) (posFn_sub_negFn F₁)
          have h2 := congrArg (fun G : K →ᵇ ℝ => G x) (posFn_sub_negFn F₂)
          change posFn F₁ x - negFn F₁ x = F₁ x at h1
          change posFn F₂ x - negFn F₂ x = F₂ x at h2
          change (posFn F₁ x + posFn F₂ x) - (negFn F₁ x + negFn F₂ x) = F₁ x + F₂ x
          linarith
        rw [posVal_sub_eq f (fun x => add_nonneg (posFn_nonneg F₁ x) (posFn_nonneg F₂ x))
            (fun x => add_nonneg (negFn_nonneg F₁ x) (negFn_nonneg F₂ x)) hEq,
          posVal_add f (posFn_nonneg F₁) (posFn_nonneg F₂),
          posVal_add f (negFn_nonneg F₁) (negFn_nonneg F₂)]
        ring
      map_smul' := fun c F => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · have hEq : c • posFn F - c • negFn F = c • F := by
            ext x
            have h1 := congrArg (fun G : K →ᵇ ℝ => G x) (posFn_sub_negFn F)
            change posFn F x - negFn F x = F x at h1
            change c * posFn F x - c * negFn F x = c * F x
            nlinarith
          rw [posVal_sub_eq f (fun x => mul_nonneg hc (posFn_nonneg F x))
              (fun x => mul_nonneg hc (negFn_nonneg F x)) hEq,
            posVal_smul f hc (posFn_nonneg F), posVal_smul f hc (negFn_nonneg F)]
          ring
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          have hEq : (-c) • negFn F - (-c) • posFn F = c • F := by
            ext x
            have h1 := congrArg (fun G : K →ᵇ ℝ => G x) (posFn_sub_negFn F)
            change posFn F x - negFn F x = F x at h1
            change (-c) * negFn F x - (-c) * posFn F x = c * F x
            nlinarith
          rw [posVal_sub_eq f (fun x => mul_nonneg hnc (negFn_nonneg F x))
              (fun x => mul_nonneg hnc (posFn_nonneg F x)) hEq,
            posVal_smul f hnc (negFn_nonneg F), posVal_smul f hnc (posFn_nonneg F)]
          ring }
    ‖f‖
    (fun F => by
      change |posVal f (posFn F) - posVal f (negFn F)| ≤ ‖f‖ * ‖F‖
      have hp0 := posVal_nonneg f (posFn_nonneg F)
      have hn0 := posVal_nonneg f (negFn_nonneg F)
      have hp1 : posVal f (posFn F) ≤ ‖f‖ * ‖F‖ :=
        (posVal_le_norm f (posFn_nonneg F)).trans
          (mul_le_mul_of_nonneg_left (norm_posFn_le F) (norm_nonneg f))
      have hn1 : posVal f (negFn F) ≤ ‖f‖ * ‖F‖ :=
        (posVal_le_norm f (negFn_nonneg F)).trans
          (mul_le_mul_of_nonneg_left (norm_negFn_le F) (norm_nonneg f))
      rw [abs_le]
      constructor <;> linarith)

lemma posPart_apply_of_nonneg (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {F : K →ᵇ ℝ} (hF : ∀ x, 0 ≤ F x) :
    posPart f F = posVal f F := by
  have hp : posFn F = F := by ext x; exact max_eq_left (hF x)
  have hn : negFn F = 0 := by ext x; exact max_eq_right (neg_nonpos.mpr (hF x))
  change posVal f (posFn F) - posVal f (negFn F) = posVal f F
  rw [hp, hn, posVal_zero, sub_zero]

lemma posPart_nonneg (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {F : K →ᵇ ℝ} (hF : ∀ x, 0 ≤ F x) :
    0 ≤ posPart f F := by
  rw [posPart_apply_of_nonneg f hF]
  exact posVal_nonneg f hF

def negPart (f : (K →ᵇ ℝ) →L[ℝ] ℝ) : (K →ᵇ ℝ) →L[ℝ] ℝ := posPart f - f

lemma negPart_nonneg (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {F : K →ᵇ ℝ} (hF : ∀ x, 0 ≤ F x) :
    0 ≤ negPart f F := by
  change 0 ≤ posPart f F - f F
  rw [posPart_apply_of_nonneg f hF]
  exact sub_nonneg.mpr (le_posVal f hF)

lemma posPart_sub_negPart (f : (K →ᵇ ℝ) →L[ℝ] ℝ) : posPart f - negPart f = f := by
  ext F; simp [negPart]

def absFun (f : (K →ᵇ ℝ) →L[ℝ] ℝ) : (K →ᵇ ℝ) →L[ℝ] ℝ := posPart f + negPart f

lemma absFun_nonneg (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {F : K →ᵇ ℝ} (hF : ∀ x, 0 ≤ F x) :
    0 ≤ absFun f F :=
  add_nonneg (posPart_nonneg f hF) (negPart_nonneg f hF)

lemma absFun_mono (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {F G : K →ᵇ ℝ} (hFG : ∀ x, F x ≤ G x) :
    absFun f F ≤ absFun f G := by
  have h := absFun_nonneg f (F := G - F) (fun x => sub_nonneg.mpr (hFG x))
  rw [map_sub] at h
  linarith

lemma abs_apply_le_absFun (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {H F : K →ᵇ ℝ}
    (hHF : ∀ x, |H x| ≤ F x) :
    |f H| ≤ absFun f F := by
  have hF : ∀ x, 0 ≤ F x := fun x => (abs_nonneg (H x)).trans (hHF x)
  have hbound : ∀ H' : K →ᵇ ℝ, (∀ x, |H' x| ≤ F x) → f H' ≤ absFun f F := by
    intro H' hH'
    let G : K →ᵇ ℝ := (1 / 2 : ℝ) • (H' + F)
    have hG : ∀ x, 0 ≤ G x ∧ G x ≤ F x := fun x => by
      have hab := abs_le.mp (hH' x)
      change 0 ≤ (1 / 2 : ℝ) * (H' x + F x) ∧ (1 / 2 : ℝ) * (H' x + F x) ≤ F x
      constructor <;> linarith
    have hle : f G ≤ posVal f F := le_csSup (posVal_bddAbove f F) ⟨G, hG, rfl⟩
    have hfG : f G = (1 / 2 : ℝ) * (f H' + f F) := by
      simp [G, map_smul, map_add]; ring
    have habs : absFun f F = 2 * posVal f F - f F := by
      change posPart f F + (posPart f F - f F) = 2 * posVal f F - f F
      rw [posPart_apply_of_nonneg f hF]
      ring
    linarith
  rw [abs_le]
  refine ⟨?_, hbound H hHF⟩
  have := hbound (-H) (fun x => by simpa using hHF x)
  rw [map_neg] at this
  linarith

lemma absFun_le_of_forall_abs_le (f : (K →ᵇ ℝ) →L[ℝ] ℝ) {F : K →ᵇ ℝ}
    (hF : ∀ x, 0 ≤ F x) {M : ℝ}
    (hM : ∀ H : K →ᵇ ℝ, (∀ x, |H x| ≤ F x) → f H ≤ M) :
    absFun f F ≤ M := by
  have habs : absFun f F = 2 * posVal f F - f F := by
    change posPart f F + (posPart f F - f F) = 2 * posVal f F - f F
    rw [posPart_apply_of_nonneg f hF]
    ring
  rw [habs]
  have hpos : posVal f F ≤ (M + f F) / 2 := by
    refine csSup_le (posVal_nonempty f hF) ?_
    rintro r ⟨G, hG, rfl⟩
    let H : K →ᵇ ℝ := (2 : ℝ) • G - F
    have hH : ∀ x, |H x| ≤ F x := fun x => by
      change |2 * G x - F x| ≤ F x
      rw [abs_le]
      constructor <;> linarith [(hG x).1, (hG x).2]
    have hle := hM H hH
    have hfH : f H = 2 * f G - f F := by simp [H, map_sub, map_smul]
    linarith
  linarith

lemma absFun_one (f : (K →ᵇ ℝ) →L[ℝ] ℝ) : absFun f 1 = ‖f‖ := by
  apply le_antisymm
  · refine absFun_le_of_forall_abs_le f (fun _ => zero_le_one) fun H hH => ?_
    have hHn : ‖H‖ ≤ 1 := by
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro x
      exact hH x
    calc f H ≤ |f H| := le_abs_self _
      _ ≤ ‖f‖ * ‖H‖ := f.le_opNorm H
      _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hHn (norm_nonneg f)
      _ = ‖f‖ := mul_one _
  · refine ContinuousLinearMap.opNorm_le_bound f (absFun_nonneg f fun _ => zero_le_one) fun H => ?_
    have hH : ∀ x, |H x| ≤ (‖H‖ • (1 : K →ᵇ ℝ)) x := fun x => by
      simpa [Real.norm_eq_abs] using H.norm_coe_le_norm x
    calc ‖f H‖ = |f H| := Real.norm_eq_abs _
      _ ≤ absFun f (‖H‖ • (1 : K →ᵇ ℝ)) := abs_apply_le_absFun f hH
      _ = absFun f 1 * ‖H‖ := by rw [map_smul, smul_eq_mul, mul_comm]

lemma norm_absFun (f : (K →ᵇ ℝ) →L[ℝ] ℝ) : ‖absFun f‖ = ‖f‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun H => ?_
    have h1 : ∀ x, (-‖H‖ • (1 : K →ᵇ ℝ)) x ≤ H x := fun x => by
      have := (abs_le.mp (H.norm_coe_le_norm x)).1
      simpa using this
    have h2 : ∀ x, H x ≤ (‖H‖ • (1 : K →ᵇ ℝ)) x := fun x => by
      have := (abs_le.mp (H.norm_coe_le_norm x)).2
      simpa using this
    have hm1 := absFun_mono f h1
    have hm2 := absFun_mono f h2
    simp only [map_smul, smul_eq_mul, absFun_one] at hm1 hm2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · have h1 := (absFun f).le_opNorm 1
    rw [absFun_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg f)] at h1
    have h1n : ‖(1 : K →ᵇ ℝ)‖ ≤ 1 := by
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro _; simp
    exact h1.trans (by nlinarith [norm_nonneg (absFun f)])

omit [CompactSpace K] in
lemma abs_pos_functional_le (Λ : (K →ᵇ ℝ) →L[ℝ] ℝ)
    (hΛ : ∀ F : K →ᵇ ℝ, (∀ x, 0 ≤ F x) → 0 ≤ Λ F)
    {G P : K →ᵇ ℝ} (hGP : ∀ x, |G x| ≤ P x) :
    |Λ G| ≤ Λ P := by
  have h1 := hΛ (P - G) (fun x => sub_nonneg.mpr ((le_abs_self _).trans (hGP x)))
  have h2 := hΛ (P + G) (fun x => by
    have hgp := (abs_le.mp (hGP x)).1
    change 0 ≤ P x + G x
    linarith)
  rw [map_sub] at h1
  rw [map_add] at h2
  rw [abs_le]
  constructor <;> linarith

omit [CompactSpace K] in
lemma pos_functional_mono (Λ : (K →ᵇ ℝ) →L[ℝ] ℝ)
    (hΛ : ∀ F : K →ᵇ ℝ, (∀ x, 0 ≤ F x) → 0 ≤ Λ F)
    {F G : K →ᵇ ℝ} (hFG : ∀ x, F x ≤ G x) :
    Λ F ≤ Λ G := by
  have h := hΛ (G - F) (fun x => sub_nonneg.mpr (hFG x))
  rw [map_sub] at h
  linarith

def toCompactlySupported (F : K →ᵇ ℝ) : C_c(K, ℝ) :=
  ⟨F.toContinuousMap, HasCompactSupport.of_compactSpace F.toContinuousMap⟩

def toPosMap (Λ : (K →ᵇ ℝ) →L[ℝ] ℝ) (hΛ : ∀ F : K →ᵇ ℝ, (∀ x, 0 ≤ F x) → 0 ≤ Λ F) :
    C_c(K, ℝ) →ₚ[ℝ] ℝ where
  toFun F := Λ (BoundedContinuousFunction.mkOfCompact F.toContinuousMap)
  map_add' F G := by
    have h : BoundedContinuousFunction.mkOfCompact (F + G).toContinuousMap =
        BoundedContinuousFunction.mkOfCompact F.toContinuousMap +
        BoundedContinuousFunction.mkOfCompact G.toContinuousMap := by ext x; rfl
    rw [h, map_add]
  map_smul' c F := by
    have h : BoundedContinuousFunction.mkOfCompact (c • F).toContinuousMap =
        c • BoundedContinuousFunction.mkOfCompact F.toContinuousMap := by ext x; rfl
    rw [h, map_smul]; rfl
  monotone' F G hFG := pos_functional_mono Λ hΛ hFG

variable [T2Space K]

def rieszOf [MeasurableSpace K] [BorelSpace K]
    (Λ : (K →ᵇ ℝ) →L[ℝ] ℝ) (hΛ : ∀ F : K →ᵇ ℝ, (∀ x, 0 ≤ F x) → 0 ≤ Λ F) : Measure K :=
  RealRMK.rieszMeasure (toPosMap Λ hΛ)

lemma integral_rieszOf [MeasurableSpace K] [BorelSpace K]
    (Λ : (K →ᵇ ℝ) →L[ℝ] ℝ) (hΛ : ∀ F : K →ᵇ ℝ, (∀ x, 0 ≤ F x) → 0 ≤ Λ F)
    (F : K →ᵇ ℝ) :
    ∫ x, F x ∂(rieszOf Λ hΛ) = Λ F := by
  have h := RealRMK.integral_rieszMeasure (toPosMap Λ hΛ) (toCompactlySupported F)
  have hEq : BoundedContinuousFunction.mkOfCompact (toCompactlySupported F).toContinuousMap = F := by
    ext x; rfl
  have hRhs : (toPosMap Λ hΛ) (toCompactlySupported F) = Λ F := by
    change Λ (BoundedContinuousFunction.mkOfCompact (toCompactlySupported F).toContinuousMap) = Λ F
    rw [hEq]
  change ∫ x, (toCompactlySupported F) x ∂(RealRMK.rieszMeasure (toPosMap Λ hΛ)) = Λ F
  exact h.trans hRhs

lemma regular_rieszOf [MeasurableSpace K] [BorelSpace K]
    (Λ : (K →ᵇ ℝ) →L[ℝ] ℝ) (hΛ : ∀ F : K →ᵇ ℝ, (∀ x, 0 ≤ F x) → 0 ≤ Λ F) :
    (rieszOf Λ hΛ).Regular :=
  RealRMK.regular_rieszMeasure (toPosMap Λ hΛ)

lemma isFiniteMeasure_rieszOf [MeasurableSpace K] [BorelSpace K]
    (Λ : (K →ᵇ ℝ) →L[ℝ] ℝ) (hΛ : ∀ F : K →ᵇ ℝ, (∀ x, 0 ≤ F x) → 0 ≤ Λ F) :
    IsFiniteMeasure (rieszOf Λ hΛ) :=
  inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure (toPosMap Λ hΛ)))

end JordanAndRiesz

namespace StoneSpace

variable {Ω : Type} [MeasurableSpace Ω]

instance instMeasurableSpaceStoneSpace : MeasurableSpace (StoneSpace Ω) :=
  borel (StoneSpace Ω)

instance instBorelSpaceStoneSpace : BorelSpace (StoneSpace Ω) := ⟨rfl⟩

lemma rieszOf_clopen (Λ : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (hΛ : ∀ F : StoneSpace Ω →ᵇ ℝ, (∀ x, 0 ≤ F x) → 0 ≤ Λ F)
    (A : MeasSet Ω) :
    (rieszOf Λ hΛ).real (clopen A) = Λ (indicatorClopen A) := by
  have : IsFiniteMeasure (rieszOf Λ hΛ) := isFiniteMeasure_rieszOf Λ hΛ
  have hm : MeasurableSet (clopen A) := (isClopen_clopen A).isOpen.measurableSet
  rw [← integral_indicator_one hm]
  exact integral_rieszOf Λ hΛ (indicatorClopen A)

lemma rieszOf_univ (Λ : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (hΛ : ∀ F : StoneSpace Ω →ᵇ ℝ, (∀ x, 0 ≤ F x) → 0 ≤ Λ F) :
    (rieszOf Λ hΛ).real Set.univ = Λ 1 := by
  have : IsFiniteMeasure (rieszOf Λ hΛ) := isFiniteMeasure_rieszOf Λ hΛ
  rw [← integral_indicator_one MeasurableSet.univ]
  have h1 : ∀ x : StoneSpace Ω,
      (Set.univ : Set (StoneSpace Ω)).indicator (1 : StoneSpace Ω → ℝ) x =
      (1 : StoneSpace Ω →ᵇ ℝ) x := fun _ => by simp
  simp_rw [h1]
  exact integral_rieszOf Λ hΛ 1

lemma sum_rieszOf_le_of_compact
    (Λ₁ Λ₂ Λν : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (h₁ : ∀ F, (∀ x, 0 ≤ F x) → 0 ≤ Λ₁ F)
    (h₂ : ∀ F, (∀ x, 0 ≤ F x) → 0 ≤ Λ₂ F)
    (hν : ∀ F, (∀ x, 0 ≤ F x) → 0 ≤ Λν F)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hle : ∀ F, (∀ x, 0 ≤ F x) → Λ₁ F + Λ₂ F ≤ C₀ * Λν F)
    {S : Set (StoneSpace Ω)} (hS : IsCompact S) :
    (rieszOf Λ₁ h₁ + rieszOf Λ₂ h₂) S ≤ ENNReal.ofReal C₀ * (rieszOf Λν hν) S := by
  have : (rieszOf Λν hν).Regular := regular_rieszOf Λν hν
  have : IsFiniteMeasure (rieszOf Λ₁ h₁) := isFiniteMeasure_rieszOf Λ₁ h₁
  have : IsFiniteMeasure (rieszOf Λ₂ h₂) := isFiniteMeasure_rieszOf Λ₂ h₂
  have : IsFiniteMeasure (rieszOf Λν hν) := isFiniteMeasure_rieszOf Λν hν
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  by_cases hC0 : C₀ = 0
  · subst hC0
    have hV : (rieszOf Λ₁ h₁ + rieszOf Λ₂ h₂) S ≤ 0 := by
      have h1 : (rieszOf Λ₁ h₁ + rieszOf Λ₂ h₂) S ≤
          (rieszOf Λ₁ h₁ + rieszOf Λ₂ h₂) Set.univ := measure_mono (Set.subset_univ _)
      have hu1 : (rieszOf Λ₁ h₁).real Set.univ = Λ₁ 1 := rieszOf_univ Λ₁ h₁
      have hu2 : (rieszOf Λ₂ h₂).real Set.univ = Λ₂ 1 := rieszOf_univ Λ₂ h₂
      have hle1 : Λ₁ 1 + Λ₂ 1 ≤ 0 := by simpa using hle 1 (fun _ => zero_le_one)
      have h1n : 0 ≤ Λ₁ 1 := h₁ 1 (fun _ => zero_le_one)
      have h2n : 0 ≤ Λ₂ 1 := h₂ 1 (fun _ => zero_le_one)
      have h01 : (rieszOf Λ₁ h₁) Set.univ = 0 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        change ENNReal.ofReal ((rieszOf Λ₁ h₁).real Set.univ) = 0
        rw [hu1]
        exact ENNReal.ofReal_eq_zero.mpr (by linarith)
      have h02 : (rieszOf Λ₂ h₂) Set.univ = 0 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        change ENNReal.ofReal ((rieszOf Λ₂ h₂).real Set.univ) = 0
        rw [hu2]
        exact ENNReal.ofReal_eq_zero.mpr (by linarith)
      simpa [Measure.add_apply, h01, h02] using h1
    exact hV.trans bot_le
  have hC_pos : 0 < C₀ := lt_of_le_of_ne hC₀ (Ne.symm hC0)
  have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε : ℝ) / C₀) :=
    ENNReal.ofReal_pos.mpr (div_pos hε hC_pos)
  obtain ⟨V, hSV, hV_open, hV_le⟩ :=
    Set.exists_isOpen_le_add S (rieszOf Λν hν) hδ_pos.ne'
  obtain ⟨A, hSA, hAV⟩ := exists_clopen_between_compact_open hS hV_open hSV
  have h_cl : (rieszOf Λ₁ h₁ + rieszOf Λ₂ h₂) (clopen A) ≤
      ENNReal.ofReal C₀ * (rieszOf Λν hν) (clopen A) := by
    have hr1 : (rieszOf Λ₁ h₁) (clopen A) = ENNReal.ofReal (Λ₁ (indicatorClopen A)) := by
      rw [← rieszOf_clopen Λ₁ h₁ A, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hr2 : (rieszOf Λ₂ h₂) (clopen A) = ENNReal.ofReal (Λ₂ (indicatorClopen A)) := by
      rw [← rieszOf_clopen Λ₂ h₂ A, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hrν : (rieszOf Λν hν) (clopen A) = ENNReal.ofReal (Λν (indicatorClopen A)) := by
      rw [← rieszOf_clopen Λν hν A, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [Measure.add_apply, hr1, hr2, hrν,
      ← ENNReal.ofReal_add (h₁ _ (indicatorClopen_nonneg A)) (h₂ _ (indicatorClopen_nonneg A)),
      ← ENNReal.ofReal_mul hC₀]
    exact ENNReal.ofReal_le_ofReal (hle (indicatorClopen A) (indicatorClopen_nonneg A))
  calc (rieszOf Λ₁ h₁ + rieszOf Λ₂ h₂) S
      ≤ (rieszOf Λ₁ h₁ + rieszOf Λ₂ h₂) (clopen A) := measure_mono hSA
    _ ≤ ENNReal.ofReal C₀ * (rieszOf Λν hν) (clopen A) := h_cl
    _ ≤ ENNReal.ofReal C₀ * (rieszOf Λν hν) V := by gcongr
    _ ≤ ENNReal.ofReal C₀ * ((rieszOf Λν hν) S + ENNReal.ofReal ((ε : ℝ) / C₀)) := by gcongr
    _ = ENNReal.ofReal C₀ * (rieszOf Λν hν) S + (ε : ℝ≥0∞) := by
        rw [mul_add, ← ENNReal.ofReal_mul hC₀, mul_div_cancel₀ _ hC_pos.ne', ENNReal.ofReal_coe_nnreal]

lemma sum_rieszOf_le_of_isOpen
    (Λ₁ Λ₂ Λν : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (h₁ : ∀ F, (∀ x, 0 ≤ F x) → 0 ≤ Λ₁ F)
    (h₂ : ∀ F, (∀ x, 0 ≤ F x) → 0 ≤ Λ₂ F)
    (hν : ∀ F, (∀ x, 0 ≤ F x) → 0 ≤ Λν F)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hle : ∀ F, (∀ x, 0 ≤ F x) → Λ₁ F + Λ₂ F ≤ C₀ * Λν F)
    {U : Set (StoneSpace Ω)} (hU : IsOpen U) :
    (rieszOf Λ₁ h₁ + rieszOf Λ₂ h₂) U ≤ ENNReal.ofReal C₀ * (rieszOf Λν hν) U := by
  have hreg1 : (rieszOf Λ₁ h₁).Regular := regular_rieszOf Λ₁ h₁
  have hreg2 : (rieszOf Λ₂ h₂).Regular := regular_rieszOf Λ₂ h₂
  have hfin1 : IsFiniteMeasure (rieszOf Λ₁ h₁) := isFiniteMeasure_rieszOf Λ₁ h₁
  have hfin2 : IsFiniteMeasure (rieszOf Λ₂ h₂) := isFiniteMeasure_rieszOf Λ₂ h₂
  set μ₁ := rieszOf Λ₁ h₁
  set μ₂ := rieszOf Λ₂ h₂
  set R := ENNReal.ofReal C₀ * (rieszOf Λν hν) U
  have hpair : ∀ K₁ K₂ : Set (StoneSpace Ω), K₁ ⊆ U → IsCompact K₁ → K₂ ⊆ U → IsCompact K₂ →
      μ₁ K₁ + μ₂ K₂ ≤ R := by
    intro K₁ K₂ hK₁U hK₁ hK₂U hK₂
    calc μ₁ K₁ + μ₂ K₂
        ≤ μ₁ (K₁ ∪ K₂) + μ₂ (K₁ ∪ K₂) :=
          add_le_add (measure_mono Set.subset_union_left) (measure_mono Set.subset_union_right)
      _ = (μ₁ + μ₂) (K₁ ∪ K₂) := (Measure.add_apply μ₁ μ₂ _).symm
      _ ≤ ENNReal.ofReal C₀ * (rieszOf Λν hν) (K₁ ∪ K₂) :=
          sum_rieszOf_le_of_compact Λ₁ Λ₂ Λν h₁ h₂ hν hC₀ hle (hK₁.union hK₂)
      _ ≤ R := by
          dsimp only [R]
          have hsub : K₁ ∪ K₂ ⊆ U := Set.union_subset hK₁U hK₂U
          gcongr
  have hsup1 : μ₁ U = ⨆ (K ⊆ U) (_ : IsCompact K), μ₁ K :=
    hreg1.innerRegular.measure_eq_iSup hU
  have hsup2 : μ₂ U = ⨆ (K ⊆ U) (_ : IsCompact K), μ₂ K :=
    hreg2.innerRegular.measure_eq_iSup hU
  have hstep1 : ∀ K₁ : Set (StoneSpace Ω), K₁ ⊆ U → IsCompact K₁ → μ₁ K₁ + μ₂ U ≤ R := by
    intro K₁ hK₁U hK₁
    have hK₁_le : μ₁ K₁ ≤ R := by
      have := hpair K₁ ∅ hK₁U hK₁ (Set.empty_subset U) isCompact_empty
      simpa using this
    have hμ₂_le : μ₂ U ≤ R - μ₁ K₁ := by
      rw [hsup2]
      refine iSup₂_le fun K₂ hK₂U => iSup_le fun hK₂ => ?_
      exact ENNReal.le_sub_of_add_le_left (measure_ne_top μ₁ K₁) (hpair K₁ K₂ hK₁U hK₁ hK₂U hK₂)
    calc μ₁ K₁ + μ₂ U ≤ μ₁ K₁ + (R - μ₁ K₁) := add_le_add le_rfl hμ₂_le
      _ = R := add_tsub_cancel_of_le hK₁_le
  have hμ₂U_le : μ₂ U ≤ R := by
    have := hstep1 ∅ (Set.empty_subset U) isCompact_empty
    simpa using this
  have hμ₁_le : μ₁ U ≤ R - μ₂ U := by
    rw [hsup1]
    refine iSup₂_le fun K₁ hK₁U => iSup_le fun hK₁ => ?_
    exact ENNReal.le_sub_of_add_le_right (measure_ne_top μ₂ U) (hstep1 K₁ hK₁U hK₁)
  rw [Measure.add_apply]
  calc μ₁ U + μ₂ U ≤ (R - μ₂ U) + μ₂ U := add_le_add hμ₁_le le_rfl
    _ = R := tsub_add_cancel_of_le hμ₂U_le

/-! #### Abel summation for clopen-simple functions -/

lemma abel_summation_clopen (f : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (A : MeasSet Ω) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ B : MeasSet Ω, B.1 ⊆ A.1 → |f (indicatorClopen B)| ≤ M) :
    ∀ (m : ℕ) (c : Fin m → ℝ) (D : Fin m → MeasSet Ω),
      (∀ i, 0 ≤ c i ∧ c i ≤ 1) →
      (∀ i, (D i).1 ⊆ A.1) →
      (Pairwise fun i j => Disjoint (D i).1 (D j).1) →
      |f (∑ i : Fin m, c i • indicatorClopen (D i))| ≤ M := by
  intro m
  induction m with
  | zero =>
    intro c D _ _ _
    simp [hM_nonneg]
  | succ m ih =>
    intro c D hc hDA hdisj
    obtain ⟨i₀, _, hi₀_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin (m + 1))) c Finset.univ_nonempty
    let c₀ := c i₀
    have hc₀_nonneg : 0 ≤ c₀ := (hc i₀).1
    have hc₀_le_one : c₀ ≤ 1 := (hc i₀).2
    let U : MeasSet Ω :=
      ⟨⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), (D i).1,
        MeasurableSet.biUnion (Finset.univ : Finset _).countable_toSet fun i _ => (D i).2⟩
    have hUA : U.1 ⊆ A.1 := Set.iUnion₂_subset fun i _ => hDA i
    have hsum_ind : ∑ i : Fin (m + 1), indicatorClopen (D i) = indicatorClopen U := by
      ext x
      rw [bcf_sum_apply, indicatorClopen_apply]
      have hUcl : clopen U = ⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), clopen (D i) :=
        clopen_biUnion Finset.univ D
      rw [hUcl]
      by_cases hx : x ∈ ⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), clopen (D i)
      · rw [Set.indicator_of_mem hx]
        simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion] at hx
        obtain ⟨k, hk⟩ := hx
        rw [Finset.sum_eq_single k]
        · simp [hk]
        · intro i _ hne
          have hnot : x ∉ clopen (D i) := fun h => (disjoint_clopen_iff.mpr (hdisj hne)).le_bot ⟨h, hk⟩
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ k) h
      · rw [Set.indicator_of_notMem hx]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : x ∉ clopen (D i) := fun h => hx (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, h⟩)
        simp [hnot]
    by_cases hc₀_eq : c₀ = 1
    · have hci : ∀ i, c i = 1 := fun i => le_antisymm (hc i).2 (hc₀_eq ▸ hi₀_min i (Finset.mem_univ i))
      have hEq : ∑ i : Fin (m + 1), c i • indicatorClopen (D i) = indicatorClopen U := by
        simp_rw [hci, one_smul]
        exact hsum_ind
      rw [hEq]
      exact hM U hUA
    · have h1mc₀_pos : 0 < 1 - c₀ := sub_pos.mpr (lt_of_le_of_ne hc₀_le_one hc₀_eq)
      let e : Fin m ↪ Fin (m + 1) := Fin.succAboveEmb i₀
      let c' : Fin m → ℝ := fun j => (c (e j) - c₀) / (1 - c₀)
      let D' : Fin m → MeasSet Ω := fun j => D (e j)
      have hc' : ∀ j, 0 ≤ c' j ∧ c' j ≤ 1 := fun j => by
        have hge : c₀ ≤ c (e j) := hi₀_min (e j) (Finset.mem_univ _)
        have hle : c (e j) ≤ 1 := (hc (e j)).2
        refine ⟨div_nonneg (sub_nonneg.mpr hge) h1mc₀_pos.le, (div_le_one h1mc₀_pos).mpr (by linarith)⟩
      have hD'A : ∀ j, (D' j).1 ⊆ A.1 := fun j => hDA (e j)
      have hD'disj : Pairwise fun j₁ j₂ => Disjoint (D' j₁).1 (D' j₂).1 :=
        fun j₁ j₂ h => hdisj (e.injective.ne h)
      have hih := ih c' D' hc' hD'A hD'disj
      have hdecomp : ∑ i : Fin (m + 1), c i • indicatorClopen (D i) =
          c₀ • indicatorClopen U + (1 - c₀) • ∑ j : Fin m, c' j • indicatorClopen (D' j) := by
        rw [← hsum_ind, Finset.smul_sum, Finset.smul_sum]
        rw [Fin.sum_univ_succAbove _ i₀, Fin.sum_univ_succAbove _ i₀]
        simp only [c₀, e, Fin.succAboveEmb_apply, c', D']
        rw [add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ h1mc₀_pos.ne', ← add_smul]
        ring_nf
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc |c₀ * f (indicatorClopen U) + (1 - c₀) * f (∑ j, c' j • indicatorClopen (D' j))|
          ≤ |c₀ * f (indicatorClopen U)| + |(1 - c₀) * f (∑ j, c' j • indicatorClopen (D' j))| :=
            abs_add_le _ _
        _ = c₀ * |f (indicatorClopen U)| + (1 - c₀) * |f (∑ j, c' j • indicatorClopen (D' j))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc₀_nonneg, abs_of_nonneg h1mc₀_pos.le]
        _ ≤ c₀ * M + (1 - c₀) * M :=
            add_le_add (mul_le_mul_of_nonneg_left (hM U hUA) hc₀_nonneg)
              (mul_le_mul_of_nonneg_left hih h1mc₀_pos.le)
        _ = M := by ring

lemma exists_clopen_subset_abs_ge (f : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (A : MeasSet Ω) {ε : ℝ} (hε : 0 < ε)
    (hge : ε ≤ absFun f (indicatorClopen A)) :
    ∃ B : MeasSet Ω, B.1 ⊆ A.1 ∧ ε / 3 ≤ |f (indicatorClopen B)| := by
  by_contra h
  push Not at h
  have hM : ∀ B : MeasSet Ω, B.1 ⊆ A.1 → |f (indicatorClopen B)| ≤ ε / 3 :=
    fun B hBA => (h B hBA).le
  have hnonneg_bound : ∀ G : StoneSpace Ω →ᵇ ℝ,
      (∀ x, 0 ≤ G x ∧ G x ≤ indicatorClopen A x) → |f G| ≤ ε / 3 := by
    intro G hG
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hδ' : 0 < δ / (‖f‖ + 1) := div_pos hδ (by positivity)
    obtain ⟨m, c, B, hBdisj, _, hBc, hBapprox⟩ := exists_clopen_simple_approx G hδ'
    let D : Fin m → MeasSet Ω := fun i => ⟨(B i).1 ∩ A.1, (B i).2.inter A.2⟩
    let S : StoneSpace Ω →ᵇ ℝ := ∑ i : Fin m, c i • indicatorClopen (D i)
    have hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1 := fun i => by
      obtain ⟨x, _, hx⟩ := hBc i
      rw [hx]
      exact ⟨(hG x).1, (hG x).2.trans (indicatorClopen_le_one A x)⟩
    have hDA : ∀ i, (D i).1 ⊆ A.1 := fun i => Set.inter_subset_right
    have hDdisj : Pairwise fun i j => Disjoint (D i).1 (D j).1 :=
      fun i j hij => (hBdisj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hS_le : |f S| ≤ ε / 3 := abel_summation_clopen f A (by linarith) hM m c D hc hDA hDdisj
    have hGS_norm : ‖G - S‖ ≤ δ / (‖f‖ + 1) := by
      rw [BoundedContinuousFunction.norm_le hδ'.le]
      intro x
      change |G x - S x| ≤ δ / (‖f‖ + 1)
      have hSx : S x = ∑ i : Fin m, c i * indicatorClopen (D i) x := by
        rw [bcf_sum_apply]; rfl
      rw [hSx]
      by_cases hxA : x ∈ clopen A
      · have hEq : ∀ i, indicatorClopen (D i) x = indicatorClopen (B i) x := fun i => by
          simp only [indicatorClopen_apply, D, clopen_inter]
          by_cases hxB : x ∈ clopen (B i) <;> simp [hxB, hxA]
        simp_rw [hEq]
        exact hBapprox x
      · have hGx0 : G x = 0 := by
          have h1 := (hG x).1
          have h2 := (hG x).2
          simp [hxA] at h2
          linarith
        have hS0 : ∑ i : Fin m, c i * indicatorClopen (D i) x = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hnot : x ∉ clopen (D i) := by
            simp only [D, clopen_inter, Set.mem_inter_iff, not_and]
            intro _; exact hxA
          simp [hnot]
        rw [hGx0, hS0, sub_zero, abs_zero]
        exact hδ'.le
    have hmul_le : ‖f‖ * (δ / (‖f‖ + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hδ, norm_nonneg f]
    calc |f G| = |f S + f (G - S)| := by rw [← map_add, add_sub_cancel]
      _ ≤ |f S| + |f (G - S)| := abs_add_le _ _
      _ ≤ ε / 3 + ‖f‖ * ‖G - S‖ := add_le_add hS_le (f.le_opNorm (G - S))
      _ ≤ ε / 3 + ‖f‖ * (δ / (‖f‖ + 1)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hGS_norm (norm_nonneg f))
      _ ≤ ε / 3 + δ := add_le_add le_rfl hmul_le
  have hle : absFun f (indicatorClopen A) ≤ 2 * (ε / 3) := by
    refine absFun_le_of_forall_abs_le f (indicatorClopen_nonneg A) fun H hH => ?_
    have hp : ∀ x, 0 ≤ posFn H x ∧ posFn H x ≤ indicatorClopen A x := fun x =>
      ⟨posFn_nonneg H x, max_le ((le_abs_self _).trans (hH x)) (indicatorClopen_nonneg A x)⟩
    have hn : ∀ x, 0 ≤ negFn H x ∧ negFn H x ≤ indicatorClopen A x := fun x =>
      ⟨negFn_nonneg H x, max_le ((neg_le_abs _).trans (hH x)) (indicatorClopen_nonneg A x)⟩
    calc f H = f (posFn H - negFn H) := by rw [posFn_sub_negFn]
      _ = f (posFn H) - f (negFn H) := map_sub _ _ _
      _ ≤ |f (posFn H)| + |f (negFn H)| := by
          linarith [le_abs_self (f (posFn H)), neg_le_abs (f (negFn H))]
      _ ≤ ε / 3 + ε / 3 := add_le_add (hnonneg_bound _ hp) (hnonneg_bound _ hn)
      _ = 2 * (ε / 3) := by ring
  linarith

/-! ### Section 5: Rosenthal's lemma for finitely additive measures on a σ-algebra -/

lemma sum_inv_two_pow_lt (t : ℕ) :
    ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (s + 2) < 1 / 2 := by
  have h : ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (s + 2) = 1 / 2 - (1 / 2 : ℝ) ^ (t + 1) := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (t + 1) := by positivity
  linarith

lemma infinite_pigeonhole_fin {P : ℕ} {I : Set ℕ} (hI : I.Infinite)
    (S : Fin P → Set ℕ) (hcov : I ⊆ ⋃ r : Fin P, S r) :
    ∃ r : Fin P, (I ∩ S r).Infinite := by
  by_contra h
  push Not at h
  have hfin : (⋃ r : Fin P, I ∩ S r).Finite := Set.finite_iUnion h
  have hsub : I ⊆ ⋃ r : Fin P, I ∩ S r := fun m hm => by
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hcov hm)
    exact Set.mem_iUnion.mpr ⟨r, hm, hr⟩
  exact hI (hfin.subset hsub)

lemma finadd_mono {mu : MeasSet Ω → ℝ}
    (hnonneg : ∀ A, 0 ≤ mu A)
    (hadd : ∀ A B : MeasSet Ω, Disjoint A.1 B.1 → mu ⟨A.1 ∪ B.1, A.2.union B.2⟩ = mu A + mu B)
    {A B : MeasSet Ω} (hAB : A.1 ⊆ B.1) :
    mu A ≤ mu B := by
  let D : MeasSet Ω := ⟨B.1 \ A.1, B.2.diff A.2⟩
  have hdisj : Disjoint A.1 D.1 := disjoint_sdiff_self_right
  have hEq : (⟨A.1 ∪ D.1, A.2.union D.2⟩ : MeasSet Ω) = B :=
    Subtype.ext (Set.union_sdiff_cancel hAB)
  have h1 := hadd A D hdisj
  rw [hEq] at h1
  linarith [hnonneg D]

lemma finadd_biUnion {ι : Type*} {mu : MeasSet Ω → ℝ}
    (hzero : mu ⟨∅, .empty⟩ = 0)
    (hadd : ∀ A B : MeasSet Ω, Disjoint A.1 B.1 → mu ⟨A.1 ∪ B.1, A.2.union B.2⟩ = mu A + mu B)
    (s : Finset ι) (F : ι → MeasSet Ω)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => (F i).1) :
    mu ⟨⋃ i ∈ s, (F i).1, MeasurableSet.biUnion s.countable_toSet fun i _ => (F i).2⟩ =
      ∑ i ∈ s, mu (F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hEq : (⟨⋃ i ∈ (∅ : Finset ι), (F i).1,
        MeasurableSet.biUnion (∅ : Finset ι).countable_toSet fun i _ => (F i).2⟩ : MeasSet Ω) =
        ⟨∅, .empty⟩ := Subtype.ext (by simp)
    rw [hEq, hzero]; simp
  | @insert a s ha ih =>
    have hsub : (s : Set ι).PairwiseDisjoint fun i => (F i).1 :=
      hdisj.subset (by simp)
    have hdisj_a : Disjoint (F a).1 (⋃ i ∈ s, (F i).1) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      exact hdisj (by simp) (by simp [hi]) hne
    let S : MeasSet Ω := ⟨⋃ i ∈ s, (F i).1, MeasurableSet.biUnion s.countable_toSet fun i _ => (F i).2⟩
    have hEq : (⟨⋃ i ∈ insert a s, (F i).1,
        MeasurableSet.biUnion (insert a s).countable_toSet fun i _ => (F i).2⟩ : MeasSet Ω) =
        ⟨(F a).1 ∪ S.1, (F a).2.union S.2⟩ := Subtype.ext (by simp [S])
    rw [hEq, hadd (F a) S hdisj_a, ih hsub, Finset.sum_insert ha]

lemma rosenthal_step
    (mu : ℕ → MeasSet Ω → ℝ) {M : ℝ}
    (hzero : ∀ k, mu k ⟨∅, .empty⟩ = 0)
    (hnonneg : ∀ k A, 0 ≤ mu k A)
    (hadd : ∀ k (A B : MeasSet Ω), Disjoint A.1 B.1 →
      mu k ⟨A.1 ∪ B.1, A.2.union B.2⟩ = mu k A + mu k B)
    (hbound : ∀ k, mu k ⟨Set.univ, .univ⟩ ≤ M)
    (E : ℕ → MeasSet Ω) (hEdisj : Pairwise fun i j => Disjoint (E i).1 (E j).1)
    {I : Set ℕ} (hI : I.Infinite) (b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, n ∈ I ∧ b < n ∧ ∃ I' : Set ℕ, I'.Infinite ∧ I' ⊆ I ∧
      (∀ m ∈ I', n < m) ∧ (∀ m ∈ I', mu m (E n) < δ) ∧
      mu n ⟨⋃ i ∈ I', (E i).1, MeasurableSet.biUnion (Set.to_countable I') fun i _ => (E i).2⟩ < δ := by
  let I₀ : Set ℕ := I \ { m : ℕ | m ≤ b }
  have hI₀ : I₀.Infinite := hI.sdiff (Set.finite_le_nat b)
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (M / δ)
  let P : ℕ := max 1 P₀
  have hP_pos : 0 < P := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 P₀)
  have hMP : M < (P : ℝ) * δ := by
    have h1 : M / δ < (P : ℝ) := hP₀.trans_le (by exact_mod_cast le_max_right 1 P₀)
    exact (div_lt_iff₀ hδ).mp h1
  let a : Fin P → ℕ := fun r => Nat.nth (· ∈ I₀) r.1
  have ha_mem : ∀ r : Fin P, a r ∈ I₀ := fun r => Nat.nth_mem_of_infinite hI₀ r.1
  have ha_inj : Function.Injective a := fun r₁ r₂ h =>
    Fin.ext (Nat.nth_injective hI₀ h)
  have hcov1 : I₀ ⊆ ⋃ r : Fin P, { m : ℕ | mu m (E (a r)) < δ } := by
    intro m _
    by_contra h
    simp only [Set.mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at h
    have hdisj_a : ((Finset.univ : Finset (Fin P)) : Set (Fin P)).PairwiseDisjoint
        fun r => (E (a r)).1 := fun r₁ _ r₂ _ hne => hEdisj (ha_inj.ne hne)
    have hsum : ∑ r : Fin P, mu m (E (a r)) ≤ M := by
      rw [← finadd_biUnion (hzero m) (hadd m) Finset.univ (fun r => E (a r)) hdisj_a]
      exact (finadd_mono (hnonneg m) (hadd m) (Set.subset_univ _)).trans (hbound m)
    have hge : (P : ℝ) * δ ≤ ∑ r : Fin P, mu m (E (a r)) := by
      calc (P : ℝ) * δ = ∑ _r : Fin P, δ := by simp
        _ ≤ ∑ r : Fin P, mu m (E (a r)) := Finset.sum_le_sum fun r _ => h r
    linarith
  obtain ⟨r₀, hI₁⟩ := infinite_pigeonhole_fin hI₀ _ hcov1
  let n : ℕ := a r₀
  let I₂ : Set ℕ := (I₀ ∩ { m : ℕ | mu m (E n) < δ }) \ { m : ℕ | m ≤ n }
  have hI₂ : I₂.Infinite := hI₁.sdiff (Set.finite_le_nat n)
  let J : Fin P → Set ℕ := fun s => Set.range (fun k : ℕ => Nat.nth (· ∈ I₂) (P * k + s.1))
  have hJ_sub : ∀ s : Fin P, J s ⊆ I₂ := by
    intro s m hm
    obtain ⟨k, rfl⟩ := hm
    exact Nat.nth_mem_of_infinite hI₂ (P * k + s.1)
  have hJ_inf : ∀ s : Fin P, (J s).Infinite := by
    intro s
    refine Set.infinite_range_of_injective fun k₁ k₂ h => ?_
    have h1 := Nat.nth_injective hI₂ h
    have h2 : P * k₁ = P * k₂ := Nat.add_right_cancel h1
    exact Nat.eq_of_mul_eq_mul_left hP_pos h2
  have hJ_disj : Pairwise fun s₁ s₂ : Fin P => Disjoint (J s₁) (J s₂) := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    rintro m ⟨k₁, rfl⟩ ⟨k₂, hk₂⟩
    have h1 : P * k₂ + s₂.1 = P * k₁ + s₁.1 := Nat.nth_injective hI₂ hk₂
    have hmod := congrArg (· % P) h1
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt s₂.2, Nat.mod_eq_of_lt s₁.2] at hmod
    exact hne (Fin.ext hmod.symm)
  let U : Fin P → MeasSet Ω := fun s =>
    ⟨⋃ i ∈ J s, (E i).1, MeasurableSet.biUnion (Set.to_countable (J s)) fun i _ => (E i).2⟩
  have hU_disj : ((Finset.univ : Finset (Fin P)) : Set (Fin P)).PairwiseDisjoint fun s => (U s).1 := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun, U]
    rw [Set.disjoint_iUnion₂_left]
    intro i hi
    rw [Set.disjoint_iUnion₂_right]
    intro j hj
    have hij : i ≠ j := fun heq => (hJ_disj hne).le_bot ⟨hi, heq ▸ hj⟩
    exact hEdisj hij
  have hex_s : ∃ s : Fin P, mu n (U s) < δ := by
    by_contra h
    push Not at h
    have hsum : ∑ s : Fin P, mu n (U s) ≤ M := by
      rw [← finadd_biUnion (hzero n) (hadd n) Finset.univ U hU_disj]
      exact (finadd_mono (hnonneg n) (hadd n) (Set.subset_univ _)).trans (hbound n)
    have hge : (P : ℝ) * δ ≤ ∑ s : Fin P, mu n (U s) := by
      calc (P : ℝ) * δ = ∑ _s : Fin P, δ := by simp
        _ ≤ ∑ s : Fin P, mu n (U s) := Finset.sum_le_sum fun s _ => h s
    linarith
  obtain ⟨s₀, hs₀⟩ := hex_s
  refine ⟨n, (ha_mem r₀).1, Nat.lt_of_not_le (ha_mem r₀).2, J s₀, hJ_inf s₀,
    fun m hm => (hJ_sub s₀ hm).1.1.1,
    fun m hm => Nat.lt_of_not_le (hJ_sub s₀ hm).2,
    fun m hm => (hJ_sub s₀ hm).1.2,
    hs₀⟩

lemma rosenthal_lemma
    (mu : ℕ → MeasSet Ω → ℝ) {M : ℝ}
    (hzero : ∀ k, mu k ⟨∅, .empty⟩ = 0)
    (hnonneg : ∀ k A, 0 ≤ mu k A)
    (hadd : ∀ k (A B : MeasSet Ω), Disjoint A.1 B.1 →
      mu k ⟨A.1 ∪ B.1, A.2.union B.2⟩ = mu k A + mu k B)
    (hbound : ∀ k, mu k ⟨Set.univ, .univ⟩ ≤ M)
    (E : ℕ → MeasSet Ω) (hEdisj : Pairwise fun i j => Disjoint (E i).1 (E j).1)
    {η : ℝ} (hη : 0 < η) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ t : ℕ, mu (φ t) ⟨⋃ (s : ℕ) (_ : s ≠ t), (E (φ s)).1,
        MeasurableSet.biUnion (Set.to_countable _) fun s _ => (E (φ s)).2⟩ < η := by
  let State := { p : ℕ × Set ℕ // p.2.Infinite }
  have hstep0 := rosenthal_step mu hzero hnonneg hadd hbound E hEdisj
    (Set.infinite_univ (α := ℕ)) 0 (δ := η * (1 / 2 : ℝ) ^ 2) (by positivity)
  let init : State :=
    ⟨(Classical.choose hstep0, Classical.choose (Classical.choose_spec hstep0).2.2),
      (Classical.choose_spec (Classical.choose_spec hstep0).2.2).1⟩
  let next : ℕ → State → State := fun t st =>
    have hst := rosenthal_step mu hzero hnonneg hadd hbound E hEdisj
      st.2 st.1.1 (δ := η * (1 / 2 : ℝ) ^ (t + 3)) (by positivity)
    ⟨(Classical.choose hst, Classical.choose (Classical.choose_spec hst).2.2),
      (Classical.choose_spec (Classical.choose_spec hst).2.2).1⟩
  let seq : ℕ → State := Nat.rec init next
  let φ : ℕ → ℕ := fun t => (seq t).1.1
  let I : ℕ → Set ℕ := fun t => (seq t).1.2
  have hinit_spec := Classical.choose_spec (Classical.choose_spec hstep0).2.2
  have hstep_spec : ∀ t,
      φ (t + 1) ∈ I t ∧ φ t < φ (t + 1) ∧ I (t + 1) ⊆ I t ∧
      (∀ m ∈ I (t + 1), φ (t + 1) < m) ∧
      (∀ m ∈ I (t + 1), mu m (E (φ (t + 1))) < η * (1 / 2 : ℝ) ^ (t + 3)) ∧
      mu (φ (t + 1)) ⟨⋃ i ∈ I (t + 1), (E i).1,
        MeasurableSet.biUnion (Set.to_countable _) fun i _ => (E i).2⟩ <
          η * (1 / 2 : ℝ) ^ (t + 3) := by
    intro t
    have hst := rosenthal_step mu hzero hnonneg hadd hbound E hEdisj
      (seq t).2 (seq t).1.1 (δ := η * (1 / 2 : ℝ) ^ (t + 3)) (by positivity)
    have h1 := Classical.choose_spec hst
    have h2 := Classical.choose_spec h1.2.2
    exact ⟨h1.1, h1.2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun t => (hstep_spec t).2.1
  have hI_anti : ∀ s t, s ≤ t → I t ⊆ I s := by
    intro s t hst
    induction hst with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (hstep_spec k).2.2.1.trans ih
  have hφ_mem : ∀ s t, s < t → φ t ∈ I s := by
    intro s t hst
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨k, rfl⟩
    exact hI_anti s k (Nat.lt_succ_iff.mp hst) (hstep_spec k).1
  have hhead : ∀ s t, s < t → mu (φ t) (E (φ s)) < η * (1 / 2 : ℝ) ^ (s + 2) := by
    intro s t hst
    cases s with
    | zero => exact hinit_spec.2.2.2.1 (φ t) (hφ_mem 0 t hst)
    | succ s => exact (hstep_spec s).2.2.2.2.1 (φ t) (hφ_mem (s + 1) t hst)
  have htail : ∀ t, mu (φ t) ⟨⋃ i ∈ I t, (E i).1,
      MeasurableSet.biUnion (Set.to_countable _) fun i _ => (E i).2⟩ <
        η * (1 / 2 : ℝ) ^ (t + 2) := by
    intro t
    cases t with
    | zero => exact hinit_spec.2.2.2.2
    | succ t => exact (hstep_spec t).2.2.2.2.2
  refine ⟨φ, hφ_strict, fun t => ?_⟩
  let Hset : MeasSet Ω :=
    ⟨⋃ s ∈ Finset.range t, (E (φ s)).1,
      MeasurableSet.biUnion (Finset.range t).countable_toSet fun s _ => (E (φ s)).2⟩
  let Tset : MeasSet Ω :=
    ⟨⋃ (s : ℕ) (_ : t < s), (E (φ s)).1,
      MeasurableSet.biUnion (Set.to_countable _) fun s _ => (E (φ s)).2⟩
  have hEq : (⟨⋃ (s : ℕ) (_ : s ≠ t), (E (φ s)).1,
      MeasurableSet.biUnion (Set.to_countable _) fun s _ => (E (φ s)).2⟩ : MeasSet Ω) =
      ⟨Hset.1 ∪ Tset.1, Hset.2.union Tset.2⟩ := by
    apply Subtype.ext
    ext ω
    simp only [Hset, Tset, Set.mem_union, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨s, hne, hω⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨s, hlt, hω⟩
      · exact Or.inr ⟨s, hgt, hω⟩
    · rintro (⟨s, hlt, hω⟩ | ⟨s, hgt, hω⟩)
      · exact ⟨s, hlt.ne, hω⟩
      · exact ⟨s, hgt.ne', hω⟩
  have hHT_disj : Disjoint Hset.1 Tset.1 := by
    rw [Set.disjoint_left]
    intro ω hH hT
    simp only [Hset, Set.mem_iUnion, Finset.mem_range] at hH
    simp only [Tset, Set.mem_iUnion] at hT
    obtain ⟨s₁, hs₁, hω₁⟩ := hH
    obtain ⟨s₂, hs₂, hω₂⟩ := hT
    have hne : φ s₁ ≠ φ s₂ := hφ_strict.injective.ne (by omega)
    exact (hEdisj hne).le_bot ⟨hω₁, hω₂⟩
  rw [hEq, hadd (φ t) Hset Tset hHT_disj]
  have hH_disj : ((Finset.range t : Finset ℕ) : Set ℕ).PairwiseDisjoint fun s => (E (φ s)).1 :=
    fun s₁ _ s₂ _ hne => hEdisj (hφ_strict.injective.ne hne)
  have hH_val : mu (φ t) Hset < η / 2 := by
    rw [finadd_biUnion (hzero (φ t)) (hadd (φ t)) (Finset.range t) (fun s => E (φ s)) hH_disj]
    calc ∑ s ∈ Finset.range t, mu (φ t) (E (φ s))
        ≤ ∑ s ∈ Finset.range t, η * (1 / 2 : ℝ) ^ (s + 2) :=
          Finset.sum_le_sum fun s hs => (hhead s t (Finset.mem_range.mp hs)).le
      _ = η * ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (s + 2) := (Finset.mul_sum _ _ _).symm
      _ < η * (1 / 2) := mul_lt_mul_of_pos_left (sum_inv_two_pow_lt t) hη
      _ = η / 2 := by ring
  have hT_sub : Tset.1 ⊆ ⋃ i ∈ I t, (E i).1 := by
    intro ω hω
    simp only [Tset, Set.mem_iUnion] at hω
    obtain ⟨s, hs, hωs⟩ := hω
    exact Set.mem_iUnion₂.mpr ⟨φ s, hφ_mem t s hs, hωs⟩
  have hT_val : mu (φ t) Tset < η / 2 := by
    let Iset : MeasSet Ω :=
      ⟨⋃ i ∈ I t, (E i).1, MeasurableSet.biUnion (Set.to_countable _) fun i _ => (E i).2⟩
    have h1 : mu (φ t) Tset ≤ mu (φ t) Iset :=
      finadd_mono (hnonneg (φ t)) (hadd (φ t)) (B := Iset) hT_sub
    have h2 : mu (φ t) Iset < η * (1 / 2 : ℝ) ^ (t + 2) := htail t
    have hpow : (1 / 2 : ℝ) ^ (t + 2) ≤ 1 / 4 := by
      have : (1 / 2 : ℝ) ^ (t + 2) = (1 / 2 : ℝ) ^ t * (1 / 4) := by ring
      rw [this]
      have hle : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    nlinarith
  linarith

/-! ### Section 6: Uniform ν-continuity on clopen sets -/

lemma disjoint_clopen_from_disjoint_compact
    (μp μm : ℕ → Measure (StoneSpace Ω))
    (hreg_p : ∀ k, (μp k).Regular) (hreg_m : ∀ k, (μm k).Regular)
    (hfin_p : ∀ k, IsFiniteMeasure (μp k)) (hfin_m : ∀ k, IsFiniteMeasure (μm k))
    {M d : ℝ} (hd : 0 < d)
    (hbound : ∀ k, (μp k).real Set.univ + (μm k).real Set.univ ≤ M)
    (D : ℕ → Set (StoneSpace Ω))
    (hD_comp : ∀ k, IsCompact (D k))
    (hD_disj : Pairwise fun i j => Disjoint (D i) (D j))
    (hD_ge : ∀ k, d ≤ |(μp k).real (D k) - (μm k).real (D k)|) :
    ∃ (idx : ℕ → ℕ) (W : ℕ → Set (StoneSpace Ω)),
      StrictMono idx ∧
      (∀ j, IsClopen (W j)) ∧
      (Pairwise fun i j => Disjoint (W i) (W j)) ∧
      ∀ j, d / 2 ≤ |(μp (idx j)).real (W j) - (μm (idx j)).real (W j)| := by
  let τ : ℕ → Set (StoneSpace Ω) → ℝ := fun k S => (μp k).real S - (μm k).real S
  let ρ : ℕ → Set (StoneSpace Ω) → ℝ := fun k S => (μp k).real S + (μm k).real S
  have hτ_le_ρ : ∀ k S, |τ k S| ≤ ρ k S := fun k S => by
    have hp : 0 ≤ (μp k).real S := measureReal_nonneg
    have hm : 0 ≤ (μm k).real S := measureReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  have hτ_diff : ∀ k (S T : Set (StoneSpace Ω)),
      MeasurableSet S → MeasurableSet T → T ⊆ S → τ k S - τ k T = τ k (S \ T) := by
    intro k S T _ hT hTS
    have := hfin_p k
    have := hfin_m k
    dsimp [τ]
    rw [measureReal_sdiff hTS hT (measure_ne_top (μp k) S),
      measureReal_sdiff hTS hT (measure_ne_top (μm k) S)]
    ring
  have hstep : ∀ (j : ℕ) (I : Set ℕ) (U : Set (StoneSpace Ω)) (b : ℕ),
      I.Infinite → IsClopen U →
      (∀ m ∈ I, d - d * ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ (i + 3) ≤ |τ m (D m ∩ U)|) →
      ∃ (k : ℕ) (W : Set (StoneSpace Ω)) (I' : Set ℕ),
        b < k ∧ k ∈ I ∧ IsClopen W ∧ W ⊆ U ∧ d / 2 ≤ |τ k W| ∧
        I'.Infinite ∧ I' ⊆ I ∧
        ∀ m ∈ I', d - d * ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (i + 3) ≤
          |τ m (D m ∩ (U \ W))| := by
    intro j I U b hI hU hinv
    let I₀ : Set ℕ := I \ { m : ℕ | m ≤ b }
    have hI₀ : I₀.Infinite := hI.sdiff (Set.finite_le_nat b)
    let δj : ℝ := d * (1 / 2 : ℝ) ^ (j + 3)
    have hδj : 0 < δj := by positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M / δj)
    let N : ℕ := max 1 N₀
    have hMN : M < (N : ℝ) * δj := by
      have h1 : M / δj < (N : ℝ) := hN₀.trans_le (by exact_mod_cast le_max_right 1 N₀)
      exact (div_lt_iff₀ hδj).mp h1
    let a : Fin N → ℕ := fun r => Nat.nth (· ∈ I₀) r.1
    have ha_mem : ∀ r, a r ∈ I₀ := fun r => Nat.nth_mem_of_infinite hI₀ r.1
    have ha_inj : Function.Injective a := fun r₁ r₂ h => Fin.ext (Nat.nth_injective hI₀ h)
    let C : Fin N → Set (StoneSpace Ω) := fun r => D (a r) ∩ U
    have hC_comp : ∀ r, IsCompact (C r) := fun r => (hD_comp (a r)).inter_right hU.isClosed
    have hC_disj : Pairwise fun r s => Disjoint (C r) (C s) := fun r s hrs =>
      (hD_disj (ha_inj.ne hrs)).mono Set.inter_subset_left Set.inter_subset_left
    have hO_ex : ∀ r : Fin N, ∃ O : Set (StoneSpace Ω),
        IsOpen O ∧ C r ⊆ O ∧ O ⊆ U ∧ ρ (a r) (O \ C r) < d / 4 := by
      intro r
      have := hreg_p (a r)
      have := hreg_m (a r)
      have := hfin_p (a r)
      have := hfin_m (a r)
      have hd8 : (0 : ℝ≥0∞) < ENNReal.ofReal (d / 10) := ENNReal.ofReal_pos.mpr (by linarith)
      obtain ⟨O₁, hCO₁, hO₁_open, hO₁_le⟩ := Set.exists_isOpen_le_add (C r) (μp (a r)) hd8.ne'
      obtain ⟨O₂, hCO₂, hO₂_open, hO₂_le⟩ := Set.exists_isOpen_le_add (C r) (μm (a r)) hd8.ne'
      let O := O₁ ∩ O₂ ∩ U
      refine ⟨O, (hO₁_open.inter hO₂_open).inter hU.isOpen,
        fun x hx => ⟨⟨hCO₁ hx, hCO₂ hx⟩, hx.2⟩, Set.inter_subset_right, ?_⟩
      have hC_meas : MeasurableSet (C r) := (hC_comp r).isClosed.measurableSet
      have hp_le : (μp (a r)).real (O \ C r) ≤ d / 10 := by
        have hsub : O \ C r ⊆ O₁ \ C r :=
          Set.sdiff_subset_sdiff_left (Set.inter_subset_left.trans Set.inter_subset_left)
        calc (μp (a r)).real (O \ C r)
            ≤ (μp (a r)).real (O₁ \ C r) := measureReal_mono hsub (measure_ne_top _ _)
          _ = (μp (a r)).real O₁ - (μp (a r)).real (C r) :=
              measureReal_sdiff hCO₁ hC_meas (measure_ne_top _ _)
          _ ≤ d / 10 := by
              have hto := ENNReal.toReal_mono
                (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hO₁_le
              rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
                ENNReal.toReal_ofReal (by linarith)] at hto
              change ((μp (a r)) O₁).toReal - ((μp (a r)) (C r)).toReal ≤ d / 10
              linarith
      have hm_le : (μm (a r)).real (O \ C r) ≤ d / 10 := by
        have hsub : O \ C r ⊆ O₂ \ C r :=
          Set.sdiff_subset_sdiff_left (Set.inter_subset_left.trans Set.inter_subset_right)
        calc (μm (a r)).real (O \ C r)
            ≤ (μm (a r)).real (O₂ \ C r) := measureReal_mono hsub (measure_ne_top _ _)
          _ = (μm (a r)).real O₂ - (μm (a r)).real (C r) :=
              measureReal_sdiff hCO₂ hC_meas (measure_ne_top _ _)
          _ ≤ d / 10 := by
              have hto := ENNReal.toReal_mono
                (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hO₂_le
              rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
                ENNReal.toReal_ofReal (by linarith)] at hto
              change ((μm (a r)) O₂).toReal - ((μm (a r)) (C r)).toReal ≤ d / 10
              linarith
      dsimp [ρ]
      linarith
    choose O hO_open hCO hOU hO_small using hO_ex
    obtain ⟨V, hV_clopen, hCV, hVO, hV_disj⟩ :=
      exists_pairwiseDisjoint_clopen_sep C O hC_comp hO_open hCO hC_disj
    have hcov : I₀ ⊆ ⋃ r : Fin N, { m : ℕ | ρ m (V r) < δj } := by
      intro m _
      by_contra h
      simp only [Set.mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at h
      have := hfin_p m
      have := hfin_m m
      have hV_meas : ∀ r, MeasurableSet (V r) := fun r => (hV_clopen r).isOpen.measurableSet
      have hsum_p : ∑ r : Fin N, (μp m).real (V r) ≤ (μp m).real Set.univ := by
        rw [← measureReal_biUnion_finset (fun r _ s _ hrs => hV_disj hrs) (fun r _ => hV_meas r)]
        exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      have hsum_m : ∑ r : Fin N, (μm m).real (V r) ≤ (μm m).real Set.univ := by
        rw [← measureReal_biUnion_finset (fun r _ s _ hrs => hV_disj hrs) (fun r _ => hV_meas r)]
        exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      have hsum_tot : ∑ r : Fin N, ρ m (V r) ≤ M := by
        dsimp [ρ]
        rw [Finset.sum_add_distrib]
        linarith [hbound m]
      have hge : (N : ℝ) * δj ≤ ∑ r : Fin N, ρ m (V r) := by
        calc (N : ℝ) * δj = ∑ _r : Fin N, δj := by simp
          _ ≤ ∑ r : Fin N, ρ m (V r) := Finset.sum_le_sum fun r _ => h r
      linarith
    obtain ⟨r₀, hI'⟩ := infinite_pigeonhole_fin hI₀ _ hcov
    have hsum_lt : ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ (i + 3) < 1 / 4 := by
      have h1 : ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ (i + 3) =
          (1 / 2 : ℝ) * ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ (i + 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [h1]
      linarith [sum_inv_two_pow_lt j]
    have hCr₀_ge : 3 * d / 4 ≤ |τ (a r₀) (C r₀)| := by
      have h1 := hinv (a r₀) (ha_mem r₀).1
      nlinarith
    have hVr₀_ge : d / 2 ≤ |τ (a r₀) (V r₀)| := by
      have hdiff_eq := hτ_diff (a r₀) (V r₀) (C r₀)
        (hV_clopen r₀).isOpen.measurableSet (hC_comp r₀).isClosed.measurableSet (hCV r₀)
      have hsmall : |τ (a r₀) (V r₀ \ C r₀)| < d / 4 := by
        have := hfin_p (a r₀)
        have := hfin_m (a r₀)
        have h1 := hτ_le_ρ (a r₀) (V r₀ \ C r₀)
        have hsub : V r₀ \ C r₀ ⊆ O r₀ \ C r₀ := Set.sdiff_subset_sdiff_left (hVO r₀)
        have h2 : ρ (a r₀) (V r₀ \ C r₀) ≤ ρ (a r₀) (O r₀ \ C r₀) :=
          add_le_add (measureReal_mono hsub (measure_ne_top _ _))
            (measureReal_mono hsub (measure_ne_top _ _))
        linarith [hO_small r₀]
      have htri : |τ (a r₀) (C r₀)| ≤ |τ (a r₀) (V r₀)| + |τ (a r₀) (V r₀) - τ (a r₀) (C r₀)| := by
        calc |τ (a r₀) (C r₀)| = |τ (a r₀) (V r₀) - (τ (a r₀) (V r₀) - τ (a r₀) (C r₀))| := by ring_nf
          _ ≤ |τ (a r₀) (V r₀)| + |τ (a r₀) (V r₀) - τ (a r₀) (C r₀)| := abs_sub _ _
      rw [hdiff_eq] at htri
      linarith
    refine ⟨a r₀, V r₀, I₀ ∩ { m : ℕ | ρ m (V r₀) < δj },
      Nat.lt_of_not_le (ha_mem r₀).2, (ha_mem r₀).1, hV_clopen r₀,
      (hVO r₀).trans (hOU r₀), hVr₀_ge, hI', fun m hm => hm.1.1, fun m hm => ?_⟩
    have hmI : m ∈ I := hm.1.1
    have hρm : ρ m (V r₀) < δj := hm.2
    have h1 := hinv m hmI
    have hEq_diff : D m ∩ (U \ V r₀) = (D m ∩ U) \ (D m ∩ V r₀) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hsub : D m ∩ V r₀ ⊆ D m ∩ U :=
      Set.inter_subset_inter_right (D m) ((hVO r₀).trans (hOU r₀))
    have hdiff_eq := hτ_diff m (D m ∩ U) (D m ∩ V r₀)
      ((hD_comp m).isClosed.measurableSet.inter hU.isOpen.measurableSet)
      ((hD_comp m).isClosed.measurableSet.inter (hV_clopen r₀).isOpen.measurableSet)
      hsub
    have hsmall : |τ m (D m ∩ V r₀)| < δj := by
      have := hfin_p m
      have := hfin_m m
      have hle1 := hτ_le_ρ m (D m ∩ V r₀)
      have hle2 : ρ m (D m ∩ V r₀) ≤ ρ m (V r₀) :=
        add_le_add (measureReal_mono Set.inter_subset_right (measure_ne_top _ _))
          (measureReal_mono Set.inter_subset_right (measure_ne_top _ _))
      linarith
    have htri : |τ m (D m ∩ U)| ≤ |τ m (D m ∩ (U \ V r₀))| + |τ m (D m ∩ V r₀)| := by
      rw [hEq_diff, ← hdiff_eq]
      calc |τ m (D m ∩ U)| = |(τ m (D m ∩ U) - τ m (D m ∩ V r₀)) + τ m (D m ∩ V r₀)| := by ring_nf
        _ ≤ |τ m (D m ∩ U) - τ m (D m ∩ V r₀)| + |τ m (D m ∩ V r₀)| := abs_add_le _ _
    rw [Finset.sum_range_succ, mul_add]
    dsimp [δj] at hsmall
    linarith
  let State (j : ℕ) :=
    { p : (Set ℕ × Set (StoneSpace Ω)) × (ℕ × Set (StoneSpace Ω)) //
      p.1.1.Infinite ∧ IsClopen p.1.2 ∧ IsClopen p.2.2 ∧
      p.2.2 ∩ p.1.2 = ∅ ∧ d / 2 ≤ |τ p.2.1 p.2.2| ∧
      ∀ m ∈ p.1.1, d - d * ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (i + 3) ≤ |τ m (D m ∩ p.1.2)| }
  have h0_inv : ∀ m ∈ (Set.univ : Set ℕ),
      d - d * ∑ i ∈ Finset.range 0, (1 / 2 : ℝ) ^ (i + 3) ≤ |τ m (D m ∩ Set.univ)| := by
    intro m _
    simpa using hD_ge m
  have h0 := hstep 0 Set.univ Set.univ 0 Set.infinite_univ isClopen_univ h0_inv
  let init : State 0 :=
    let k0 := Classical.choose h0
    have hk0 := Classical.choose_spec h0
    let W0 := Classical.choose hk0
    have hW0 := Classical.choose_spec hk0
    let I1 := Classical.choose hW0
    have hI1 := Classical.choose_spec hW0
    ⟨((I1, Set.univ \ W0), (k0, W0)),
      hI1.2.2.2.2.2.1, isClopen_univ.diff hI1.2.2.1, hI1.2.2.1,
      by ext x; simp, hI1.2.2.2.2.1, hI1.2.2.2.2.2.2.2⟩
  let next : (j : ℕ) → State j → State (j + 1) := fun j st =>
    have hj := hstep (j + 1) st.1.1.1 st.1.1.2 st.1.2.1 st.2.1 st.2.2.1 st.2.2.2.2.2.2
    let kj := Classical.choose hj
    have hkj := Classical.choose_spec hj
    let Wj := Classical.choose hkj
    have hWj := Classical.choose_spec hkj
    let Ij := Classical.choose hWj
    have hIj := Classical.choose_spec hWj
    ⟨((Ij, st.1.1.2 \ Wj), (kj, Wj)),
      hIj.2.2.2.2.2.1, st.2.2.1.diff hIj.2.2.1, hIj.2.2.1,
      by ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]; tauto,
      hIj.2.2.2.2.1, hIj.2.2.2.2.2.2.2⟩
  let seq : (j : ℕ) → State j := Nat.rec init next
  let idx : ℕ → ℕ := fun j => (seq j).1.2.1
  let W : ℕ → Set (StoneSpace Ω) := fun j => (seq j).1.2.2
  let U : ℕ → Set (StoneSpace Ω) := fun j => (seq j).1.1.2
  have hnext_props : ∀ j, idx j < idx (j + 1) ∧ W (j + 1) ⊆ U j ∧ U (j + 1) = U j \ W (j + 1) := by
    intro j
    have hj := hstep (j + 1) (seq j).1.1.1 (seq j).1.1.2 (seq j).1.2.1
      (seq j).2.1 (seq j).2.2.1 (seq j).2.2.2.2.2.2
    have hkj := Classical.choose_spec hj
    have hWj := Classical.choose_spec hkj
    have hIj := Classical.choose_spec hWj
    exact ⟨hIj.1, hIj.2.2.2.1, rfl⟩
  have hU_anti : ∀ i j, i ≤ j → U j ⊆ U i := by
    intro i j hij
    induction hij with
    | refl => exact Subset.rfl
    | @step k _ ih =>
      have hsub : U (k + 1) ⊆ U k := by
        rw [(hnext_props k).2.2]
        exact Set.sdiff_subset
      exact hsub.trans ih
  have hW_sub_U : ∀ i j, i < j → W j ⊆ U i := by
    intro i j hij
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨k, rfl⟩
    exact (hnext_props k).2.1.trans (hU_anti i k (Nat.lt_succ_iff.mp hij))
  refine ⟨idx, W, strictMono_nat_of_lt_succ fun j => (hnext_props j).1,
    fun j => (seq j).2.2.2.1, ?_, fun j => (seq j).2.2.2.2.2.1⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hxUi : x ∈ U i := hW_sub_U i j hlt hxj
    have hbot : x ∈ W i ∩ U i := ⟨hxi, hxUi⟩
    rw [(seq i).2.2.2.2.1] at hbot
    exact hbot
  · have hxUj : x ∈ U j := hW_sub_U j i hgt hxi
    have hbot : x ∈ W j ∩ U j := ⟨hxj, hxUj⟩
    rw [(seq j).2.2.2.2.1] at hbot
    exact hbot

lemma uniform_nu_cont_of_weakStar_zero
    (f : ℕ → (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (hf_wstar : ∀ F : StoneSpace Ω →ᵇ ℝ, Tendsto (fun n => f n F) atTop (nhds 0))
    {M : ℝ} (hf_bound : ∀ n, ‖f n‖ ≤ M)
    (Λ : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (hΛ : ∀ F : StoneSpace Ω →ᵇ ℝ, (∀ x, 0 ≤ F x) → 0 ≤ Λ F)
    (C : ℕ → ℝ) (hC_pos : ∀ n, 0 < C n)
    (hdom : ∀ n (F : StoneSpace Ω →ᵇ ℝ), (∀ x, 0 ≤ F x) → absFun (f n) F ≤ C n * Λ F) :
    ∀ ε > 0, ∃ δ > 0, ∀ A : MeasSet Ω,
      (rieszOf Λ hΛ).real (clopen A) < δ → ∀ n, absFun (f n) (indicatorClopen A) < ε := by
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hfail⟩ := hnot
  let c : ℝ := ε / 3
  have hc : 0 < c := by positivity
  have hfail_abs : ∀ δ > 0, ∃ n : ℕ, ∃ A : MeasSet Ω,
      (rieszOf Λ hΛ).real (clopen A) < δ ∧ c ≤ |f n (indicatorClopen A)| := by
    intro δ hδ
    obtain ⟨A, hAν, n, hAn⟩ := hfail δ hδ
    obtain ⟨B, hBA, hBge⟩ := exists_clopen_subset_abs_ge (f n) A hε hAn
    have := isFiniteMeasure_rieszOf Λ hΛ
    have hBν : (rieszOf Λ hΛ).real (clopen B) < δ :=
      (measureReal_mono (clopen_mono hBA) (measure_ne_top _ _)).trans_lt hAν
    exact ⟨n, B, hBν, hBge⟩
  let μp : ℕ → Measure (StoneSpace Ω) := fun n => rieszOf (posPart (f n)) (fun _ hF => posPart_nonneg (f n) hF)
  let μm : ℕ → Measure (StoneSpace Ω) := fun n => rieszOf (negPart (f n)) (fun _ hF => negPart_nonneg (f n) hF)
  let ν : Measure (StoneSpace Ω) := rieszOf Λ hΛ
  have hfin_p : ∀ n, IsFiniteMeasure (μp n) := fun n => isFiniteMeasure_rieszOf _ _
  have hfin_m : ∀ n, IsFiniteMeasure (μm n) := fun n => isFiniteMeasure_rieszOf _ _
  have hfin_ν : IsFiniteMeasure ν := isFiniteMeasure_rieszOf _ _
  have hreg_p : ∀ n, (μp n).Regular := fun n => regular_rieszOf _ _
  have hreg_m : ∀ n, (μm n).Regular := fun n => regular_rieszOf _ _
  have hf_clopen : ∀ n (A : MeasSet Ω),
      f n (indicatorClopen A) = (μp n).real (clopen A) - (μm n).real (clopen A) := by
    intro n A
    rw [rieszOf_clopen, rieszOf_clopen]
    have h1 := congrArg (fun u : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ => u (indicatorClopen A))
      (posPart_sub_negPart (f n))
    exact h1.symm
  have hdom_open : ∀ n (U : Set (StoneSpace Ω)), IsOpen U →
      (μp n + μm n) U ≤ ENNReal.ofReal (C n) * ν U := by
    intro n U hU
    exact sum_rieszOf_le_of_isOpen (posPart (f n)) (negPart (f n)) Λ
      (fun _ hF => posPart_nonneg (f n) hF) (fun _ hF => negPart_nonneg (f n) hF) hΛ
      (hC_pos n).le (fun F hF => hdom n F hF) hU
  let maxC : ℕ → ℝ := fun m => 1 + ∑ j ∈ Finset.range (m + 1), C j
  have hmaxC_pos : ∀ m, 0 < maxC m := fun m => by
    have hsum : 0 ≤ ∑ j ∈ Finset.range (m + 1), C j :=
      Finset.sum_nonneg fun j _ => (hC_pos j).le
    dsimp [maxC]; linarith
  have hC_le_maxC : ∀ j m, j ≤ m → C j ≤ maxC m := fun j m hjm => by
    have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)
    have hle := Finset.single_le_sum (fun i _ => (hC_pos i).le) hmem
    dsimp [maxC]; linarith
  let stepPair : ℕ → (ℕ × MeasSet Ω) → (ℕ × MeasSet Ω) := fun k prev =>
    let δk : ℝ := (c / (4 * (2 : ℝ) ^ (k + 1))) / maxC prev.1
    have hδk : 0 < δk := div_pos (by positivity) (hmaxC_pos prev.1)
    have hex := hfail_abs δk hδk
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  have hinit_ex := hfail_abs 1 zero_lt_one
  let initPair : ℕ × MeasSet Ω :=
    (Classical.choose hinit_ex, Classical.choose (Classical.choose_spec hinit_ex))
  let pairSeq : ℕ → ℕ × MeasSet Ω := Nat.rec initPair stepPair
  let nk : ℕ → ℕ := fun k => (pairSeq k).1
  let Ak : ℕ → MeasSet Ω := fun k => (pairSeq k).2
  have hpair_ge : ∀ k, c ≤ |f (nk k) (indicatorClopen (Ak k))| := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (Classical.choose_spec hinit_ex)).2
    | succ k =>
      let δk : ℝ := (c / (4 * (2 : ℝ) ^ (k + 1))) / maxC (nk k)
      have hδk : 0 < δk := div_pos (by positivity) (hmaxC_pos (nk k))
      exact (Classical.choose_spec (Classical.choose_spec (hfail_abs δk hδk))).2
  have hpair_nu : ∀ k, ν.real (clopen (Ak (k + 1))) < (c / (4 * (2 : ℝ) ^ (k + 1))) / maxC (nk k) := by
    intro k
    let δk : ℝ := (c / (4 * (2 : ℝ) ^ (k + 1))) / maxC (nk k)
    have hδk : 0 < δk := div_pos (by positivity) (hmaxC_pos (nk k))
    exact (Classical.choose_spec (Classical.choose_spec (hfail_abs δk hδk))).1
  have hnk_strict : StrictMono nk := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    by_contra hle
    push Not at hle
    have hC_le : C (nk (k + 1)) ≤ maxC (nk k) := hC_le_maxC _ _ hle
    have h1 := hpair_ge (k + 1)
    have h2 : |f (nk (k + 1)) (indicatorClopen (Ak (k + 1)))| ≤
        C (nk (k + 1)) * ν.real (clopen (Ak (k + 1))) := by
      calc |f (nk (k + 1)) (indicatorClopen (Ak (k + 1)))|
          ≤ absFun (f (nk (k + 1))) (indicatorClopen (Ak (k + 1))) :=
            abs_apply_le_absFun (f (nk (k + 1))) (fun x => by
              rw [abs_of_nonneg (indicatorClopen_nonneg _ x)])
        _ ≤ C (nk (k + 1)) * Λ (indicatorClopen (Ak (k + 1))) :=
            hdom (nk (k + 1)) _ (indicatorClopen_nonneg _)
        _ = C (nk (k + 1)) * ν.real (clopen (Ak (k + 1))) := by rw [rieszOf_clopen]
    have h3 := hpair_nu k
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have h4 : C (nk (k + 1)) * ν.real (clopen (Ak (k + 1))) < c / (4 * (2 : ℝ) ^ (k + 1)) := by
      calc C (nk (k + 1)) * ν.real (clopen (Ak (k + 1)))
          ≤ maxC (nk k) * ν.real (clopen (Ak (k + 1))) :=
            mul_le_mul_of_nonneg_right hC_le measureReal_nonneg
        _ < maxC (nk k) * ((c / (4 * (2 : ℝ) ^ (k + 1))) / maxC (nk k)) :=
            mul_lt_mul_of_pos_left h3 (hmaxC_pos (nk k))
        _ = c / (4 * (2 : ℝ) ^ (k + 1)) := mul_div_cancel₀ _ (hmaxC_pos (nk k)).ne'
    have h5 : c / (4 * (2 : ℝ) ^ (k + 1)) < c := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  let tailOpen : ℕ → Set (StoneSpace Ω) := fun k => ⋃ (j : ℕ) (_ : k < j), clopen (Ak j)
  have htailOpen_open : ∀ k, IsOpen (tailOpen k) := fun k =>
    isOpen_iUnion fun j => isOpen_iUnion fun _ => (isClopen_clopen (Ak j)).isOpen
  let D : ℕ → Set (StoneSpace Ω) := fun k => clopen (Ak k) \ tailOpen k
  have hD_comp : ∀ k, IsCompact (D k) := fun k =>
    (isClopen_clopen (Ak k)).isClosed.isCompact.diff (htailOpen_open k)
  have hD_disj : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hlt, hxj.1⟩)
    · exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hgt, hxi.1⟩)
  have hD_ge : ∀ k, 3 * c / 4 ≤ |(μp (nk k)).real (D k) - (μm (nk k)).real (D k)| := by
    intro k
    have := hfin_p (nk k)
    have := hfin_m (nk k)
    have htail_bound : (μp (nk k)).real (tailOpen k) + (μm (nk k)).real (tailOpen k) ≤ c / 4 := by
      have h1 : (μp (nk k) + μm (nk k)) (tailOpen k) ≤ ENNReal.ofReal (C (nk k)) * ν (tailOpen k) :=
        hdom_open (nk k) (tailOpen k) (htailOpen_open k)
      have h2 : ν (tailOpen k) ≤ ∑' j : ℕ, ν (clopen (Ak (k + 1 + j))) := by
        have hsub : tailOpen k ⊆ ⋃ j : ℕ, clopen (Ak (k + 1 + j)) := by
          intro x hx
          simp only [tailOpen, Set.mem_iUnion] at hx
          obtain ⟨j, hkj, hxj⟩ := hx
          refine Set.mem_iUnion.mpr ⟨j - (k + 1), ?_⟩
          have : k + 1 + (j - (k + 1)) = j := by omega
          rwa [this]
        exact (measure_mono hsub).trans (measure_iUnion_le _)
      have hterm : ∀ j : ℕ, ENNReal.ofReal (C (nk k)) * ν (clopen (Ak (k + 1 + j))) ≤
          ENNReal.ofReal (c * (1 / 2 : ℝ) ^ (j + 3)) := by
        intro j
        have hkj : nk k ≤ nk (k + j) := hnk_strict.monotone (by omega)
        have hC_le : C (nk k) ≤ maxC (nk (k + j)) := hC_le_maxC _ _ hkj
        have hnu_j := hpair_nu (k + j)
        have hidx : k + j + 1 = k + 1 + j := by omega
        rw [hidx] at hnu_j
        have hreal : C (nk k) * ν.real (clopen (Ak (k + 1 + j))) ≤ c * (1 / 2 : ℝ) ^ (j + 3) := by
          have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (k + 1 + j) := by
            have : j + 1 ≤ k + 1 + j := by omega
            exact pow_le_pow_right₀ (by norm_num) this
          have hdiv_eq : c / (4 * (2 : ℝ) ^ (j + 1)) = c * (1 / 2 : ℝ) ^ (j + 3) := by
            have h2 : (4 : ℝ) * (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (j + 3) := by ring
            rw [h2, div_eq_mul_inv, one_div, inv_pow]
          calc C (nk k) * ν.real (clopen (Ak (k + 1 + j)))
              ≤ maxC (nk (k + j)) * ν.real (clopen (Ak (k + 1 + j))) :=
                mul_le_mul_of_nonneg_right hC_le measureReal_nonneg
            _ ≤ maxC (nk (k + j)) * ((c / (4 * (2 : ℝ) ^ (k + 1 + j))) / maxC (nk (k + j))) :=
                mul_le_mul_of_nonneg_left hnu_j.le (hmaxC_pos _).le
            _ = c / (4 * (2 : ℝ) ^ (k + 1 + j)) := mul_div_cancel₀ _ (hmaxC_pos _).ne'
            _ ≤ c / (4 * (2 : ℝ) ^ (j + 1)) := by gcongr
            _ = c * (1 / 2 : ℝ) ^ (j + 3) := hdiv_eq
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← ENNReal.ofReal_mul (hC_pos (nk k)).le]
        exact ENNReal.ofReal_le_ofReal hreal
      have htsum_enn : ENNReal.ofReal (C (nk k)) * ν (tailOpen k) ≤ ENNReal.ofReal (c / 4) := by
        calc ENNReal.ofReal (C (nk k)) * ν (tailOpen k)
            ≤ ENNReal.ofReal (C (nk k)) * ∑' j : ℕ, ν (clopen (Ak (k + 1 + j))) := by gcongr
          _ = ∑' j : ℕ, ENNReal.ofReal (C (nk k)) * ν (clopen (Ak (k + 1 + j))) :=
              ENNReal.tsum_mul_left.symm
          _ ≤ ∑' j : ℕ, ENNReal.ofReal (c * (1 / 2 : ℝ) ^ (j + 3)) :=
              ENNReal.tsum_le_tsum hterm
          _ = ENNReal.ofReal (∑' j : ℕ, c * (1 / 2 : ℝ) ^ (j + 3)) := by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)]
              have hs : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) := summable_geometric_two
              have hEq : (fun j : ℕ => c * (1 / 2 : ℝ) ^ (j + 3)) =
                  (fun j : ℕ => (c * (1 / 8 : ℝ)) * (1 / 2 : ℝ) ^ j) := by
                ext j; ring
              rw [hEq]
              exact hs.mul_left _
          _ = ENNReal.ofReal (c / 4) := by
              congr 1
              have hEq : (fun j : ℕ => c * (1 / 2 : ℝ) ^ (j + 3)) =
                  (fun j : ℕ => (c * (1 / 8 : ℝ)) * (1 / 2 : ℝ) ^ j) := by
                ext j; ring
              rw [hEq, tsum_mul_left, tsum_geometric_two]
              ring
      have htot := h1.trans htsum_enn
      rw [Measure.add_apply] at htot
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_ofReal (by positivity)] at hto
      exact hto
    have hdiff_p : (μp (nk k)).real (clopen (Ak k)) - (μp (nk k)).real (D k) =
        (μp (nk k)).real (clopen (Ak k) ∩ tailOpen k) := by
      have hEq : clopen (Ak k) \ (clopen (Ak k) ∩ tailOpen k) = D k := by
        ext x; simp only [D, Set.mem_sdiff, Set.mem_inter_iff]; tauto
      have hm : MeasurableSet (clopen (Ak k) ∩ tailOpen k) :=
        (isClopen_clopen (Ak k)).isOpen.measurableSet.inter (htailOpen_open k).measurableSet
      have h1 := measureReal_sdiff (μ := μp (nk k))
        (Set.inter_subset_left (s := clopen (Ak k)) (t := tailOpen k))
        hm (measure_ne_top (μp (nk k)) _)
      rw [hEq] at h1
      linarith
    have hdiff_m : (μm (nk k)).real (clopen (Ak k)) - (μm (nk k)).real (D k) =
        (μm (nk k)).real (clopen (Ak k) ∩ tailOpen k) := by
      have hEq : clopen (Ak k) \ (clopen (Ak k) ∩ tailOpen k) = D k := by
        ext x; simp only [D, Set.mem_sdiff, Set.mem_inter_iff]; tauto
      have hm : MeasurableSet (clopen (Ak k) ∩ tailOpen k) :=
        (isClopen_clopen (Ak k)).isOpen.measurableSet.inter (htailOpen_open k).measurableSet
      have h1 := measureReal_sdiff (μ := μm (nk k))
        (Set.inter_subset_left (s := clopen (Ak k)) (t := tailOpen k))
        hm (measure_ne_top (μm (nk k)) _)
      rw [hEq] at h1
      linarith
    have hA_ge : c ≤ |(μp (nk k)).real (clopen (Ak k)) - (μm (nk k)).real (clopen (Ak k))| := by
      rw [← hf_clopen]
      exact hpair_ge k
    have hp_le : (μp (nk k)).real (clopen (Ak k) ∩ tailOpen k) ≤ (μp (nk k)).real (tailOpen k) :=
      measureReal_mono Set.inter_subset_right (measure_ne_top (μp (nk k)) _)
    have hm_le : (μm (nk k)).real (clopen (Ak k) ∩ tailOpen k) ≤ (μm (nk k)).real (tailOpen k) :=
      measureReal_mono Set.inter_subset_right (measure_ne_top (μm (nk k)) _)
    have htri : |(μp (nk k)).real (clopen (Ak k)) - (μm (nk k)).real (clopen (Ak k))| ≤
        |(μp (nk k)).real (D k) - (μm (nk k)).real (D k)| +
        |(μp (nk k)).real (clopen (Ak k) ∩ tailOpen k) - (μm (nk k)).real (clopen (Ak k) ∩ tailOpen k)| := by
      have hEq : (μp (nk k)).real (clopen (Ak k)) - (μm (nk k)).real (clopen (Ak k)) =
          ((μp (nk k)).real (D k) - (μm (nk k)).real (D k)) +
          ((μp (nk k)).real (clopen (Ak k) ∩ tailOpen k) -
           (μm (nk k)).real (clopen (Ak k) ∩ tailOpen k)) := by linarith
      rw [hEq]
      exact abs_add_le _ _
    have habs_int : |(μp (nk k)).real (clopen (Ak k) ∩ tailOpen k) -
        (μm (nk k)).real (clopen (Ak k) ∩ tailOpen k)| ≤
        (μp (nk k)).real (clopen (Ak k) ∩ tailOpen k) +
        (μm (nk k)).real (clopen (Ak k) ∩ tailOpen k) := by
      rw [abs_le]
      constructor <;> linarith [measureReal_nonneg (μ := μp (nk k)) (s := clopen (Ak k) ∩ tailOpen k),
        measureReal_nonneg (μ := μm (nk k)) (s := clopen (Ak k) ∩ tailOpen k)]
    linarith
  have hbound_k : ∀ k, (μp (nk k)).real Set.univ + (μm (nk k)).real Set.univ ≤ M := by
    intro k
    rw [rieszOf_univ, rieszOf_univ]
    change absFun (f (nk k)) 1 ≤ M
    rw [absFun_one]
    exact hf_bound (nk k)
  obtain ⟨idx, W, hidx_strict, hW_clopen, hW_disj, hW_ge⟩ :=
    disjoint_clopen_from_disjoint_compact (fun k => μp (nk k)) (fun k => μm (nk k))
      (fun k => hreg_p (nk k)) (fun k => hreg_m (nk k))
      (fun k => hfin_p (nk k)) (fun k => hfin_m (nk k))
      (by positivity : 0 < 3 * c / 4) hbound_k D hD_comp hD_disj hD_ge
  choose E hE_eq using fun j => exists_measSet_of_isClopen (hW_clopen j)
  have hE_disj : Pairwise fun i j => Disjoint (E i).1 (E j).1 := fun i j hij => by
    change Disjoint (E i).1 (E j).1
    rw [← disjoint_clopen_iff, hE_eq i, hE_eq j]
    exact hW_disj hij
  let mj : ℕ → ℕ := fun j => nk (idx j)
  have hmj_strict : StrictMono mj := hnk_strict.comp hidx_strict
  let mu : ℕ → MeasSet Ω → ℝ := fun j A => absFun (f (mj j)) (indicatorClopen A)
  have hmu_zero : ∀ j, mu j ⟨∅, .empty⟩ = 0 := fun j => by
    have h0 : indicatorClopen (⟨∅, .empty⟩ : MeasSet Ω) = 0 := by
      ext x
      change indicatorClopen (⟨∅, .empty⟩ : MeasSet Ω) x = 0
      rw [indicatorClopen_apply, clopen_empty]
      simp
    change absFun (f (mj j)) (indicatorClopen ⟨∅, .empty⟩) = 0
    rw [h0, map_zero]
  have hmu_nonneg : ∀ j A, 0 ≤ mu j A := fun j A => absFun_nonneg _ (indicatorClopen_nonneg A)
  have hmu_add : ∀ j (A B : MeasSet Ω), Disjoint A.1 B.1 →
      mu j ⟨A.1 ∪ B.1, A.2.union B.2⟩ = mu j A + mu j B := by
    intro j A B hAB
    have hsum : indicatorClopen ⟨A.1 ∪ B.1, A.2.union B.2⟩ =
        indicatorClopen A + indicatorClopen B := by
      ext x
      simp only [indicatorClopen_apply, BoundedContinuousFunction.coe_add, Pi.add_apply, clopen_union]
      have hdisj := disjoint_clopen_iff.mpr hAB
      by_cases hxA : x ∈ clopen A
      · have hxB : x ∉ clopen B := fun h => hdisj.le_bot ⟨hxA, h⟩
        simp [hxA, hxB]
      · by_cases hxB : x ∈ clopen B <;> simp [hxA, hxB]
    dsimp [mu]
    rw [hsum, map_add]
  have hmu_bound : ∀ j, mu j ⟨Set.univ, .univ⟩ ≤ M := fun j => by
    have h1 : indicatorClopen (⟨Set.univ, .univ⟩ : MeasSet Ω) = 1 := by
      ext x; simp [clopen_univ]
    dsimp [mu]
    rw [h1, absFun_one]
    exact hf_bound (mj j)
  let d : ℝ := 3 * c / 4
  have hd : 0 < d := by positivity
  obtain ⟨φ, hφ_strict, hφ_small⟩ :=
    rosenthal_lemma mu hmu_zero hmu_nonneg hmu_add hmu_bound E hE_disj (η := d / 4) (by positivity)
  let Eall : MeasSet Ω :=
    ⟨⋃ s : ℕ, (E (φ s)).1, MeasurableSet.iUnion fun s => (E (φ s)).2⟩
  let Ftest : StoneSpace Ω →ᵇ ℝ := indicatorClopen Eall
  have hFtest_ge : ∀ t : ℕ, d / 4 < |f (mj (φ t)) Ftest| := by
    intro t
    let Erest : MeasSet Ω :=
      ⟨⋃ (s : ℕ) (_ : s ≠ t), (E (φ s)).1,
        MeasurableSet.biUnion (Set.to_countable _) fun s _ => (E (φ s)).2⟩
    have hdisj_t : Disjoint (E (φ t)).1 Erest.1 := by
      rw [Set.disjoint_left]
      intro ω hω1 hω2
      simp only [Erest, Set.mem_iUnion] at hω2
      obtain ⟨s, hne, hωs⟩ := hω2
      exact (hE_disj (hφ_strict.injective.ne hne)).le_bot ⟨hωs, hω1⟩
    have hUnion : Eall = ⟨(E (φ t)).1 ∪ Erest.1, (E (φ t)).2.union Erest.2⟩ := by
      apply Subtype.ext
      ext ω
      simp only [Eall, Erest, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨s, hs⟩
        by_cases hst : s = t
        · exact Or.inl (hst ▸ hs)
        · exact Or.inr ⟨s, hst, hs⟩
      · rintro (h | ⟨s, _, hs⟩)
        · exact ⟨t, h⟩
        · exact ⟨s, hs⟩
    have hF_split : Ftest = indicatorClopen (E (φ t)) + indicatorClopen Erest := by
      ext x
      change indicatorClopen Eall x = indicatorClopen (E (φ t)) x + indicatorClopen Erest x
      rw [hUnion]
      simp only [indicatorClopen_apply, clopen_union]
      have hdisj := disjoint_clopen_iff.mpr hdisj_t
      by_cases hx1 : x ∈ clopen (E (φ t))
      · have hx2 : x ∉ clopen Erest := fun h => hdisj.le_bot ⟨hx1, h⟩
        simp [hx1, hx2]
      · by_cases hx2 : x ∈ clopen Erest <;> simp [hx1, hx2]
    have hge_t : d / 2 ≤ |f (mj (φ t)) (indicatorClopen (E (φ t)))| := by
      rw [hf_clopen, hE_eq (φ t)]
      exact hW_ge (φ t)
    have hsmall_t : |f (mj (φ t)) (indicatorClopen Erest)| < d / 4 :=
      (abs_apply_le_absFun (f (mj (φ t))) (fun x => by
        rw [abs_of_nonneg (indicatorClopen_nonneg _ x)])).trans_lt (hφ_small t)
    rw [hF_split, map_add]
    have htri : |f (mj (φ t)) (indicatorClopen (E (φ t)))| ≤
        |f (mj (φ t)) (indicatorClopen (E (φ t))) + f (mj (φ t)) (indicatorClopen Erest)| +
        |f (mj (φ t)) (indicatorClopen Erest)| := by
      calc |f (mj (φ t)) (indicatorClopen (E (φ t)))|
          = |(f (mj (φ t)) (indicatorClopen (E (φ t))) + f (mj (φ t)) (indicatorClopen Erest)) -
             f (mj (φ t)) (indicatorClopen Erest)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    linarith
  have htend : Tendsto (fun t => f (mj (φ t)) Ftest) atTop (nhds 0) :=
    (hf_wstar Ftest).comp (hmj_strict.comp hφ_strict).tendsto_atTop
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp htend) (d / 4) (by positivity)
  have h1 := hT T le_rfl
  rw [Real.dist_eq, sub_zero] at h1
  linarith [hFtest_ge T]

/-! ### Section 7: Weak convergence via L²(ν) Riesz representation and truncation -/

def StoneFun (Ω : Type) [MeasurableSpace Ω] : Type := StoneSpace Ω →ᵇ ℝ

instance instNormedAddCommGroupStoneFun (Ω : Type) [MeasurableSpace Ω] :
    NormedAddCommGroup (StoneFun Ω) :=
  inferInstanceAs (NormedAddCommGroup (StoneSpace Ω →ᵇ ℝ))

instance instNormedSpaceStoneFun (Ω : Type) [MeasurableSpace Ω] :
    NormedSpace ℝ (StoneFun Ω) :=
  inferInstanceAs (NormedSpace ℝ (StoneSpace Ω →ᵇ ℝ))

instance instCompleteSpaceStoneFun (Ω : Type) [MeasurableSpace Ω] :
    CompleteSpace (StoneFun Ω) :=
  inferInstanceAs (CompleteSpace (StoneSpace Ω →ᵇ ℝ))

def toBCF : StoneFun Ω →L[ℝ] (StoneSpace Ω →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by simp; exact le_rfl)

def fromBCF : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] StoneFun Ω :=
  LinearMap.mkContinuous
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by simp; exact le_rfl)

lemma toBCF_fromBCF (F : StoneSpace Ω →ᵇ ℝ) : toBCF (fromBCF F) = F := rfl

lemma norm_comp_fromBCF (f : StoneFun Ω →L[ℝ] ℝ) : ‖f.comp fromBCF‖ = ‖f‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun F => ?_
    exact f.le_opNorm (fromBCF F)
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun x => ?_
    exact (f.comp fromBCF).le_opNorm (toBCF x)

lemma norm_comp_toBCF (g : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ) : ‖g.comp toBCF‖ = ‖g‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun x => ?_
    exact g.le_opNorm (toBCF x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (g.comp toBCF)) fun F => ?_
    exact (g.comp toBCF).le_opNorm (fromBCF F)

lemma weak_tendsto_zero_of_uniform_nu_cont
    (f : ℕ → StoneFun Ω →L[ℝ] ℝ)
    (hf_wstar : ∀ F : StoneSpace Ω →ᵇ ℝ, Tendsto (fun n => f n (fromBCF F)) atTop (nhds 0))
    {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ n, ‖f n‖ ≤ M)
    (Λ : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (hΛ : ∀ F : StoneSpace Ω →ᵇ ℝ, (∀ x, 0 ≤ F x) → 0 ≤ Λ F)
    (C : ℕ → ℝ) (hC_pos : ∀ n, 0 < C n)
    (hdom : ∀ n (F : StoneSpace Ω →ᵇ ℝ), (∀ x, 0 ≤ F x) →
      absFun ((f n).comp fromBCF) F ≤ C n * Λ F)
    (hunif : ∀ ε > 0, ∃ δ > 0, ∀ A : MeasSet Ω,
      (rieszOf Λ hΛ).real (clopen A) < δ → ∀ n,
      absFun ((f n).comp fromBCF) (indicatorClopen A) < ε)
    (Φ : (StoneFun Ω →L[ℝ] ℝ) →L[ℝ] ℝ) :
    Tendsto (fun n => Φ (f n)) atTop (nhds 0) := by
  let fb : ℕ → (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ := fun n => (f n).comp fromBCF
  let ν : Measure (StoneSpace Ω) := rieszOf Λ hΛ
  have hfin_ν : IsFiniteMeasure ν := isFiniteMeasure_rieszOf Λ hΛ
  let ι₀ : (StoneSpace Ω →ᵇ ℝ) →ₗ[ℝ] Lp ℝ 2 ν :=
    (BoundedContinuousFunction.toLp (α := StoneSpace Ω) (E := ℝ) (2 : ℝ≥0∞) ν ℝ).toLinearMap
  have hcoe_ι₀ : ∀ F : StoneSpace Ω →ᵇ ℝ, (ι₀ F : StoneSpace Ω → ℝ) =ᵐ[ν] F :=
    fun F => BoundedContinuousFunction.coeFn_toLp (μ := ν) (𝕜 := ℝ) (p := 2) F
  have hinner_ι₀ : ∀ F G : StoneSpace Ω →ᵇ ℝ, ⟪ι₀ F, ι₀ G⟫_ℝ = Λ (F * G) := by
    intro F G
    rw [L2.inner_def]
    have hae : (fun x => ⟪(ι₀ F : StoneSpace Ω → ℝ) x, (ι₀ G : StoneSpace Ω → ℝ) x⟫_ℝ) =ᵐ[ν]
        (fun x => (F * G) x) := by
      filter_upwards [hcoe_ι₀ F, hcoe_ι₀ G] with x hxF hxG
      rw [hxF, hxG, RCLike.inner_apply, mul_comm]
      rfl
    rw [integral_congr_ae hae]
    exact integral_rieszOf Λ hΛ (F * G)
  have hnorm_sq_ι₀ : ∀ F : StoneSpace Ω →ᵇ ℝ, ‖ι₀ F‖ ^ 2 = Λ (F * F) := by
    intro F
    rw [← real_inner_self_eq_norm_sq, hinner_ι₀]
  have hΛ_one_nonneg : 0 ≤ Λ 1 := hΛ 1 (fun _ => zero_le_one)
  have hnorm_ι₀_one : ‖ι₀ 1‖ = Real.sqrt (Λ 1) := by
    have hsq : ‖ι₀ 1‖ ^ 2 = Λ 1 := by
      simpa using hnorm_sq_ι₀ 1
    rw [← Real.sqrt_sq (norm_nonneg (ι₀ 1)), hsq]
  have hnorm_ι₀_le : ∀ F : StoneSpace Ω →ᵇ ℝ, ‖ι₀ F‖ ≤ ‖F‖ * Real.sqrt (Λ 1) := by
    intro F
    have hsq : ‖ι₀ F‖ ^ 2 ≤ (‖F‖ * Real.sqrt (Λ 1)) ^ 2 := by
      rw [hnorm_sq_ι₀, mul_pow, Real.sq_sqrt hΛ_one_nonneg]
      have hle : ∀ x, (F * F) x ≤ ((‖F‖ ^ 2) • (1 : StoneSpace Ω →ᵇ ℝ)) x := fun x => by
        change F x * F x ≤ ‖F‖ ^ 2 * 1
        rw [mul_one, ← sq]
        have hx : |F x| ≤ ‖F‖ := F.norm_coe_le_norm x
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      calc Λ (F * F) ≤ Λ ((‖F‖ ^ 2) • (1 : StoneSpace Ω →ᵇ ℝ)) := pos_functional_mono Λ hΛ hle
        _ = ‖F‖ ^ 2 * Λ 1 := by rw [map_smul, smul_eq_mul]
    exact le_of_sq_le_sq hsq (by positivity)
  have hΛ_abs_le : ∀ F : StoneSpace Ω →ᵇ ℝ, Λ (absFn F) ≤ Real.sqrt (Λ 1) * ‖ι₀ F‖ := by
    intro F
    have h1 : Λ (absFn F) = ⟪ι₀ (absFn F), ι₀ 1⟫_ℝ := by
      rw [hinner_ι₀, mul_one]
    have hnorm_abs : ‖ι₀ (absFn F)‖ = ‖ι₀ F‖ := by
      have hsq : ‖ι₀ (absFn F)‖ ^ 2 = ‖ι₀ F‖ ^ 2 := by
        rw [hnorm_sq_ι₀, hnorm_sq_ι₀]
        congr 1
        ext x
        change |F x| * |F x| = F x * F x
        rw [← sq, ← sq, sq_abs]
      exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
        (le_of_sq_le_sq hsq.ge (norm_nonneg _))
    calc Λ (absFn F) = ⟪ι₀ (absFn F), ι₀ 1⟫_ℝ := h1
      _ ≤ ‖ι₀ (absFn F)‖ * ‖ι₀ 1‖ := real_inner_le_norm _ _
      _ = Real.sqrt (Λ 1) * ‖ι₀ F‖ := by rw [hnorm_abs, hnorm_ι₀_one, mul_comm]
  let H : Submodule ℝ (Lp ℝ 2 ν) := (LinearMap.range ι₀).topologicalClosure
  have hH_complete : CompleteSpace H := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let ι : (StoneSpace Ω →ᵇ ℝ) →ₗ[ℝ] H :=
    ι₀.codRestrict H (fun F => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self ι₀ F))
  have hι_dense : DenseRange ι := by
    rw [denseRange_iff_closure_range]
    ext v
    simp only [Set.mem_univ, iff_true]
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    change v.1 ∈ closure ((Subtype.val : H → Lp ℝ 2 ν) '' Set.range (fun F => ι F))
    have hsub : (Subtype.val : H → Lp ℝ 2 ν) '' Set.range (fun F => ι F) =
        (LinearMap.range ι₀ : Set (Lp ℝ 2 ν)) := by
      ext u
      simp only [Set.mem_image, Set.mem_range, SetLike.mem_coe, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨F, rfl⟩, rfl⟩; exact ⟨F, rfl⟩
      · rintro ⟨F, rfl⟩; exact ⟨ι F, ⟨F, rfl⟩, rfl⟩
    rw [hsub]
    exact v.2
  have hriesz_rep : ∀ (g : (StoneSpace Ω →ᵇ ℝ) →ₗ[ℝ] ℝ) (Cg : ℝ), 0 ≤ Cg →
      (∀ F, |g F| ≤ Cg * Λ (absFn F)) →
      ∃ w : H, ∀ F : StoneSpace Ω →ᵇ ℝ, g F = ⟪w.1, ι₀ F⟫_ℝ := by
    intro g Cg hCg hg
    have hnorm : ∃ C' : ℝ, ∀ F : StoneSpace Ω →ᵇ ℝ, ‖g F‖ ≤ C' * ‖ι F‖ := by
      refine ⟨Cg * Real.sqrt (Λ 1), fun F => ?_⟩
      change |g F| ≤ Cg * Real.sqrt (Λ 1) * ‖ι₀ F‖
      calc |g F| ≤ Cg * Λ (absFn F) := hg F
        _ ≤ Cg * (Real.sqrt (Λ 1) * ‖ι₀ F‖) := mul_le_mul_of_nonneg_left (hΛ_abs_le F) hCg
        _ = Cg * Real.sqrt (Λ 1) * ‖ι₀ F‖ := by ring
    let gExt : H →L[ℝ] ℝ := g.extendOfNorm ι
    let w : H := (InnerProductSpace.toDual ℝ H).symm gExt
    refine ⟨w, fun F => ?_⟩
    have h1 : ⟪w, ι F⟫_ℝ = gExt (ι F) := by
      simp [w, InnerProductSpace.toDual_symm_apply]
    have h2 : gExt (ι F) = g F := LinearMap.extendOfNorm_eq hι_dense hnorm F
    exact (h1.trans h2).symm
  let mulLambda : (StoneSpace Ω →ᵇ ℝ) → (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ := fun h =>
    LinearMap.mkContinuous
      { toFun := fun G => Λ (h * G)
        map_add' := fun G₁ G₂ => by rw [mul_add, map_add]
        map_smul' := fun c G => by
          have h1 : h * (c • G) = c • (h * G) := by ext x; simp [mul_left_comm]
          rw [h1, map_smul]; rfl }
      (Λ (absFn h))
      (fun G => by
        change |Λ (h * G)| ≤ Λ (absFn h) * ‖G‖
        have hle : ∀ x, |(h * G) x| ≤ (‖G‖ • absFn h) x := fun x => by
          change |h x * G x| ≤ ‖G‖ * |h x|
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (G.norm_coe_le_norm x) (abs_nonneg _)
        calc |Λ (h * G)| ≤ Λ (‖G‖ • absFn h) := abs_pos_functional_le Λ hΛ hle
          _ = Λ (absFn h) * ‖G‖ := by rw [map_smul, smul_eq_mul, mul_comm])
  let mulLambdaF : (StoneSpace Ω →ᵇ ℝ) → StoneFun Ω →L[ℝ] ℝ := fun h => (mulLambda h).comp toBCF
  have hmulLambda_norm : ∀ h : StoneSpace Ω →ᵇ ℝ, ‖mulLambda h‖ ≤ Λ (absFn h) := fun h =>
    LinearMap.mkContinuous_norm_le _ (hΛ (absFn h) (absFn_nonneg h)) _
  have hmulLambdaF_norm : ∀ h : StoneSpace Ω →ᵇ ℝ, ‖mulLambdaF h‖ ≤ Λ (absFn h) := fun h => by
    dsimp [mulLambdaF]
    rw [norm_comp_toBCF]
    exact hmulLambda_norm h
  have hmulLambdaF_add : ∀ h₁ h₂ : StoneSpace Ω →ᵇ ℝ,
      mulLambdaF (h₁ + h₂) = mulLambdaF h₁ + mulLambdaF h₂ := fun h₁ h₂ => by
    ext x; change Λ ((h₁ + h₂) * toBCF x) = Λ (h₁ * toBCF x) + Λ (h₂ * toBCF x); rw [add_mul, map_add]
  have hmulLambdaF_sub : ∀ h₁ h₂ : StoneSpace Ω →ᵇ ℝ,
      mulLambdaF (h₁ - h₂) = mulLambdaF h₁ - mulLambdaF h₂ := fun h₁ h₂ => by
    ext x; change Λ ((h₁ - h₂) * toBCF x) = Λ (h₁ * toBCF x) - Λ (h₂ * toBCF x); rw [sub_mul, map_sub]
  have hmulLambdaF_smul : ∀ (c : ℝ) (h : StoneSpace Ω →ᵇ ℝ),
      mulLambdaF (c • h) = c • mulLambdaF h := fun c h => by
    ext x; change Λ ((c • h) * toBCF x) = c * Λ (h * toBCF x); rw [smul_mul_assoc, map_smul, smul_eq_mul]
  have hfn_approx : ∀ (n : ℕ) {ε₁ : ℝ}, 0 < ε₁ →
      ∃ (m : ℕ) (c : Fin m → ℝ) (B : Fin m → MeasSet Ω),
        (Pairwise fun i j => Disjoint (B i).1 (B j).1) ∧
        (⋃ i : Fin m, (B i).1) = Set.univ ∧
        ‖f n - mulLambdaF (∑ i : Fin m, c i • indicatorClopen (B i))‖ < ε₁ := by
    intro n ε₁ hε₁
    obtain ⟨wn, hwn⟩ := hriesz_rep (fb n).toLinearMap (C n) (hC_pos n).le fun F => by
      calc |fb n F| ≤ absFun (fb n) (absFn F) := abs_apply_le_absFun (fb n) (fun _ => le_rfl)
        _ ≤ C n * Λ (absFn F) := hdom n (absFn F) (absFn_nonneg F)
    have hη₁ : 0 < (ε₁ / 2) / (Real.sqrt (Λ 1) + 1) := div_pos (half_pos hε₁) (by positivity)
    have hball := Metric.mem_closure_iff.mp (hι_dense wn) ((ε₁ / 2) / (Real.sqrt (Λ 1) + 1)) hη₁
    obtain ⟨_, ⟨h₀, rfl⟩, hh₀⟩ := hball
    have hdist1 : ‖f n - mulLambdaF h₀‖ < ε₁ / 2 := by
      have hle : ‖f n - mulLambdaF h₀‖ ≤ ‖wn - ι h₀‖ * Real.sqrt (Λ 1) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
        let G : StoneSpace Ω →ᵇ ℝ := toBCF x
        have hGx : ‖G‖ = ‖x‖ := rfl
        change |fb n G - Λ (h₀ * G)| ≤ ‖wn - ι h₀‖ * Real.sqrt (Λ 1) * ‖x‖
        have heq : fb n G - Λ (h₀ * G) = ⟪wn.1 - ι₀ h₀, ι₀ G⟫_ℝ := by
          have hfnG : fb n G = ⟪wn.1, ι₀ G⟫_ℝ := hwn G
          rw [hfnG, ← hinner_ι₀ h₀ G, inner_sub_left]
        rw [heq, ← hGx]
        calc |⟪wn.1 - ι₀ h₀, ι₀ G⟫_ℝ| ≤ ‖wn.1 - ι₀ h₀‖ * ‖ι₀ G‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖wn - ι h₀‖ * (‖G‖ * Real.sqrt (Λ 1)) :=
              mul_le_mul_of_nonneg_left (hnorm_ι₀_le G) (norm_nonneg _)
          _ = ‖wn - ι h₀‖ * Real.sqrt (Λ 1) * ‖G‖ := by ring
      rw [dist_eq_norm] at hh₀
      have hmul : ((ε₁ / 2) / (Real.sqrt (Λ 1) + 1)) * Real.sqrt (Λ 1) < ε₁ / 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [half_pos hε₁, Real.sqrt_nonneg (Λ 1)]
      calc ‖f n - mulLambdaF h₀‖ ≤ ‖wn - ι h₀‖ * Real.sqrt (Λ 1) := hle
        _ ≤ ((ε₁ / 2) / (Real.sqrt (Λ 1) + 1)) * Real.sqrt (Λ 1) :=
            mul_le_mul_of_nonneg_right hh₀.le (Real.sqrt_nonneg _)
        _ < ε₁ / 2 := hmul
    have hδ₂ : 0 < (ε₁ / 2) / (Λ 1 + 1) := div_pos (half_pos hε₁) (by positivity)
    obtain ⟨m, c, B, hBdisj, hBcov, _, hBapprox⟩ := exists_clopen_simple_approx h₀ hδ₂
    let h : StoneSpace Ω →ᵇ ℝ := ∑ i : Fin m, c i • indicatorClopen (B i)
    have hh_norm : ‖h₀ - h‖ ≤ (ε₁ / 2) / (Λ 1 + 1) := by
      rw [BoundedContinuousFunction.norm_le hδ₂.le]
      intro x
      change |h₀ x - h x| ≤ (ε₁ / 2) / (Λ 1 + 1)
      have hx : h x = ∑ i : Fin m, c i * indicatorClopen (B i) x := by
        rw [bcf_sum_apply]; rfl
      rw [hx]
      exact hBapprox x
    have hdist2 : ‖mulLambdaF h₀ - mulLambdaF h‖ < ε₁ / 2 := by
      rw [← hmulLambdaF_sub]
      have h1 : Λ (absFn (h₀ - h)) ≤ ‖h₀ - h‖ * Λ 1 := by
        have hle : ∀ x, absFn (h₀ - h) x ≤ (‖h₀ - h‖ • (1 : StoneSpace Ω →ᵇ ℝ)) x := fun x => by
          change |(h₀ - h) x| ≤ ‖h₀ - h‖ * 1
          rw [mul_one]
          exact (h₀ - h).norm_coe_le_norm x
        calc Λ (absFn (h₀ - h)) ≤ Λ (‖h₀ - h‖ • (1 : StoneSpace Ω →ᵇ ℝ)) :=
              pos_functional_mono Λ hΛ hle
          _ = ‖h₀ - h‖ * Λ 1 := by rw [map_smul, smul_eq_mul]
      have h2 : ((ε₁ / 2) / (Λ 1 + 1)) * Λ 1 < ε₁ / 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [half_pos hε₁, hΛ_one_nonneg]
      calc ‖mulLambdaF (h₀ - h)‖ ≤ Λ (absFn (h₀ - h)) := hmulLambdaF_norm _
        _ ≤ ‖h₀ - h‖ * Λ 1 := h1
        _ ≤ ((ε₁ / 2) / (Λ 1 + 1)) * Λ 1 := mul_le_mul_of_nonneg_right hh_norm hΛ_one_nonneg
        _ < ε₁ / 2 := h2
    refine ⟨m, c, B, hBdisj, hBcov, ?_⟩
    calc ‖f n - mulLambdaF h‖ = ‖(f n - mulLambdaF h₀) + (mulLambdaF h₀ - mulLambdaF h)‖ := by
          congr 1; abel
      _ ≤ ‖f n - mulLambdaF h₀‖ + ‖mulLambdaF h₀ - mulLambdaF h‖ := norm_add_le _ _
      _ < ε₁ / 2 + ε₁ / 2 := add_lt_add hdist1 hdist2
      _ = ε₁ := add_halves ε₁
  let K₀ : ℝ := ‖Φ‖ + 1
  have hK₀_pos : 0 < K₀ := by positivity
  let ψ : (StoneSpace Ω →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h => Φ (mulLambdaF h)
      map_add' := fun h₁ h₂ => by rw [hmulLambdaF_add, map_add]
      map_smul' := fun c h => by simp [hmulLambdaF_smul, map_smul] }
  have hψ_bound : ∀ h : StoneSpace Ω →ᵇ ℝ, |ψ h| ≤ K₀ * Λ (absFn h) := fun h => by
    calc |Φ (mulLambdaF h)| ≤ ‖Φ‖ * ‖mulLambdaF h‖ := Φ.le_opNorm _
      _ ≤ ‖Φ‖ * Λ (absFn h) := mul_le_mul_of_nonneg_left (hmulLambdaF_norm h) (norm_nonneg Φ)
      _ ≤ K₀ * Λ (absFn h) := mul_le_mul_of_nonneg_right (by linarith) (hΛ _ (absFn_nonneg h))
  obtain ⟨w, hw⟩ := hriesz_rep ψ K₀ hK₀_pos.le hψ_bound
  have hex_bounded_b : ∀ η > 0, ∃ b : StoneSpace Ω →ᵇ ℝ, ‖b‖ ≤ K₀ ∧ ‖w - ι b‖ < η := by
    intro η hη
    obtain ⟨_, ⟨b₀, rfl⟩, hb₀⟩ := Metric.mem_closure_iff.mp (hι_dense w) η hη
    rw [dist_eq_norm] at hb₀
    let b : StoneSpace Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun x => max (min (b₀ x) K₀) (-K₀), (b₀.continuous.min continuous_const).max continuous_const⟩
    let r : StoneSpace Ω →ᵇ ℝ := b₀ - b
    have hb_norm : ‖b‖ ≤ K₀ := by
      rw [BoundedContinuousFunction.norm_le hK₀_pos.le]
      intro x
      change |max (min (b₀ x) K₀) (-K₀)| ≤ K₀
      rw [abs_le]
      exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
    have hbr_eq : b * r = K₀ • absFn r := by
      ext x
      change b x * (b₀ x - b x) = K₀ * |b₀ x - b x|
      rcases lt_or_ge K₀ (b₀ x) with hgt | hle
      · have hbx : b x = K₀ := by
          change max (min (b₀ x) K₀) (-K₀) = K₀
          rw [min_eq_right hgt.le, max_eq_left (by linarith)]
        rw [hbx, abs_of_nonneg (by linarith)]
      · rcases lt_or_ge (b₀ x) (-K₀) with hlt | hge
        · have hbx : b x = -K₀ := by
            change max (min (b₀ x) K₀) (-K₀) = -K₀
            rw [min_eq_left (by linarith), max_eq_right hlt.le]
          rw [hbx, abs_of_nonpos (by linarith)]
          ring
        · have hbx : b x = b₀ x := by
            change max (min (b₀ x) K₀) (-K₀) = b₀ x
            rw [min_eq_left hle, max_eq_left hge]
          rw [hbx, sub_self, abs_zero, mul_zero, mul_zero]
    have hsq_le : ‖w - ι b‖ ^ 2 ≤ ‖w - ι b₀‖ ^ 2 := by
      have hsub : w - ι b₀ = (w - ι b) - ι r := by
        have : b₀ = b + r := by ext x; simp [r]
        rw [this, map_add]
        abel
      rw [hsub, norm_sub_sq_real (w - ι b) (ι r)]
      have hinner_le : ⟪w - ι b, ι r⟫_ℝ ≤ 0 := by
        have h1 : ⟪w - ι b, ι r⟫_ℝ = ⟪w.1, ι₀ r⟫_ℝ - ⟪ι₀ b, ι₀ r⟫_ℝ := by
          change ⟪w.1 - ι₀ b, ι₀ r⟫_ℝ = _
          rw [inner_sub_left]
        rw [h1, ← hw r, hinner_ι₀ b r, hbr_eq, map_smul, smul_eq_mul]
        linarith [(abs_le.mp (hψ_bound r)).2]
      nlinarith [sq_nonneg ‖ι r‖]
    have hnorm_le : ‖w - ι b‖ ≤ ‖w - ι b₀‖ := le_of_sq_le_sq hsq_le (norm_nonneg _)
    exact ⟨b, hb_norm, hnorm_le.trans_lt hb₀⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := hunif (ε / (10 * K₀)) (by positivity)
  let R : ℝ := (M + 1) / δ + 1
  have hR_pos : 0 < R := by positivity
  have hMR_lt : (M + 1) / R < δ := by
    rw [div_lt_iff₀ hR_pos]
    have h1 : (M + 1) = ((M + 1) / δ) * δ := by field_simp [hδ.ne']
    nlinarith
  let η : ℝ := (ε / 10) / (R * Real.sqrt (Λ 1) + 1)
  have hη_pos : 0 < η := div_pos (by positivity) (by positivity)
  obtain ⟨b, hb_norm, hb_dist⟩ := hex_bounded_b η hη_pos
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hf_wstar b)) (ε / 10) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hε₁_pos : 0 < min 1 (ε / (10 * K₀)) := lt_min zero_lt_one (by positivity)
  obtain ⟨m, c, B, hBdisj, hBcov, hfn_h⟩ := hfn_approx n hε₁_pos
  let h : StoneSpace Ω →ᵇ ℝ := ∑ i : Fin m, c i • indicatorClopen (B i)
  have hfn_h1 : ‖f n - mulLambdaF h‖ < 1 := hfn_h.trans_le (min_le_left _ _)
  have hfn_h2 : ‖f n - mulLambdaF h‖ < ε / (10 * K₀) := hfn_h.trans_le (min_le_right _ _)
  have hBcov_cl : (⋃ i : Fin m, clopen (B i)) = Set.univ := by
    have h1 : (⟨⋃ i ∈ (Finset.univ : Finset (Fin m)), (B i).1,
        MeasurableSet.biUnion (Finset.univ : Finset _).countable_toSet fun i _ => (B i).2⟩ :
        MeasSet Ω) = ⟨Set.univ, .univ⟩ := by
      apply Subtype.ext
      simpa using hBcov
    have h2 := congrArg clopen h1
    rw [clopen_biUnion, clopen_univ] at h2
    simpa using h2
  have hh_eval : ∀ x i, x ∈ clopen (B i) → h x = c i := by
    intro x i hxi
    have hsum : h x = ∑ j : Fin m, c j * indicatorClopen (B j) x := by
      rw [bcf_sum_apply]; rfl
    rw [hsum, Finset.sum_eq_single i]
    · simp [hxi]
    · intro j _ hne
      have hnot : x ∉ clopen (B j) := fun h' => (disjoint_clopen_iff.mpr (hBdisj hne)).le_bot ⟨h', hxi⟩
      simp [hnot]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  classical
  let bigIdx : Finset (Fin m) := Finset.univ.filter (fun i => R < |c i|)
  let A : MeasSet Ω :=
    ⟨⋃ i ∈ bigIdx, (B i).1, MeasurableSet.biUnion bigIdx.countable_toSet fun i _ => (B i).2⟩
  have hAcl : clopen A = ⋃ i ∈ bigIdx, clopen (B i) := clopen_biUnion bigIdx B
  let s : StoneSpace Ω →ᵇ ℝ :=
    ∑ i : Fin m, (if 0 ≤ c i then (1 : ℝ) else -1) • indicatorClopen (B i)
  have hs_eval : ∀ x i, x ∈ clopen (B i) → s x = if 0 ≤ c i then 1 else -1 := by
    intro x i hxi
    have hsum : s x = ∑ j : Fin m, (if 0 ≤ c j then (1 : ℝ) else -1) * indicatorClopen (B j) x := by
      rw [bcf_sum_apply]; rfl
    rw [hsum, Finset.sum_eq_single i]
    · simp [hxi]
    · intro j _ hne
      have hnot : x ∉ clopen (B j) := fun h' => (disjoint_clopen_iff.mpr (hBdisj hne)).le_bot ⟨h', hxi⟩
      simp [hnot]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  have hs_norm : ‖s‖ ≤ 1 := by
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro x
    have hmem : x ∈ ⋃ i, clopen (B i) := by rw [hBcov_cl]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    rw [Real.norm_eq_abs, hs_eval x i hi]
    split_ifs <;> norm_num
  have hhs_eq : h * s = absFn h := by
    ext x
    have hmem : x ∈ ⋃ i, clopen (B i) := by rw [hBcov_cl]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    change h x * s x = |h x|
    rw [hh_eval x i hi, hs_eval x i hi]
    split_ifs with hci
    · rw [mul_one, abs_of_nonneg hci]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hci)]
  have hR_le_abs : ∀ x, (R • indicatorClopen A) x ≤ absFn h x := by
    intro x
    change R * indicatorClopen A x ≤ |h x|
    by_cases hxA : x ∈ clopen A
    · rw [indicatorClopen_apply, Set.indicator_of_mem hxA, mul_one]
      rw [hAcl] at hxA
      simp only [Set.mem_iUnion] at hxA
      obtain ⟨i, hi_big, hxi⟩ := hxA
      rw [hh_eval x i hxi]
      exact (Finset.mem_filter.mp hi_big).2.le
    · rw [indicatorClopen_apply, Set.indicator_of_notMem hxA, mul_zero]
      exact abs_nonneg _
  have hνA_lt : ν.real (clopen A) < δ := by
    have hmul_le : ‖mulLambdaF h‖ ≤ M + 1 := by
      calc ‖mulLambdaF h‖ = ‖f n - (f n - mulLambdaF h)‖ := by congr 1; abel
        _ ≤ ‖f n‖ + ‖f n - mulLambdaF h‖ := norm_sub_le _ _
        _ ≤ M + 1 := add_le_add (hf_bound n) hfn_h1.le
    have hRν : R * ν.real (clopen A) ≤ M + 1 := by
      calc R * ν.real (clopen A) = Λ (R • indicatorClopen A) := by
            rw [map_smul, smul_eq_mul, rieszOf_clopen]
        _ ≤ Λ (absFn h) := pos_functional_mono Λ hΛ hR_le_abs
        _ = mulLambdaF h (fromBCF s) := by rw [← hhs_eq]; rfl
        _ ≤ |mulLambdaF h (fromBCF s)| := le_abs_self _
        _ ≤ ‖mulLambdaF h‖ * ‖fromBCF s‖ := (mulLambdaF h).le_opNorm (fromBCF s)
        _ ≤ (M + 1) * 1 := mul_le_mul hmul_le hs_norm (norm_nonneg s) (by linarith)
        _ = M + 1 := mul_one _
    have hdiv : ν.real (clopen A) ≤ (M + 1) / R := (le_div_iff₀' hR_pos).mpr hRν
    exact hdiv.trans_lt hMR_lt
  have hfnA_lt : absFun (fb n) (indicatorClopen A) < ε / (10 * K₀) :=
    hδ_unif A hνA_lt n
  let h₁ : StoneSpace Ω →ᵇ ℝ := h * (1 - indicatorClopen A)
  let h₂ : StoneSpace Ω →ᵇ ℝ := h * indicatorClopen A
  have hh_sum : h = h₁ + h₂ := by
    ext x
    change h x = h x * (1 - indicatorClopen A x) + h x * indicatorClopen A x
    ring
  have hh₁_norm : ‖h₁‖ ≤ R := by
    rw [BoundedContinuousFunction.norm_le hR_pos.le]
    intro x
    change |h x * (1 - indicatorClopen A x)| ≤ R
    by_cases hxA : x ∈ clopen A
    · rw [indicatorClopen_apply, Set.indicator_of_mem hxA, sub_self, mul_zero, abs_zero]
      exact hR_pos.le
    · rw [indicatorClopen_apply, Set.indicator_of_notMem hxA, sub_zero, mul_one]
      have hmem : x ∈ ⋃ i, clopen (B i) := by rw [hBcov_cl]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      rw [hh_eval x i hi]
      by_contra hgt
      push Not at hgt
      have hi_big : i ∈ bigIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
      exact hxA (hAcl ▸ Set.mem_iUnion₂.mpr ⟨i, hi_big, hi⟩)
  have hh₂_abs : absFn h₂ = h * (s * indicatorClopen A) := by
    ext x
    change |h x * indicatorClopen A x| = h x * (s x * indicatorClopen A x)
    rw [abs_mul, abs_of_nonneg (indicatorClopen_nonneg A x)]
    have hx := congrArg (fun G : StoneSpace Ω →ᵇ ℝ => G x) hhs_eq
    change h x * s x = |h x| at hx
    rw [← hx]
    ring
  have hsA_le : ∀ x, |(s * indicatorClopen A) x| ≤ indicatorClopen A x := fun x => by
    change |s x * indicatorClopen A x| ≤ indicatorClopen A x
    rw [abs_mul, abs_of_nonneg (indicatorClopen_nonneg A x)]
    have hsx : |s x| ≤ 1 := (s.norm_coe_le_norm x).trans hs_norm
    nlinarith [indicatorClopen_nonneg A x]
  have hsA_norm : ‖s * indicatorClopen A‖ ≤ 1 := by
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro x
    exact (hsA_le x).trans (indicatorClopen_le_one A x)
  have hh₂_norm : ‖mulLambdaF h₂‖ < 2 * ε / (10 * K₀) := by
    have h1 : Λ (absFn h₂) = fb n (s * indicatorClopen A) +
        (mulLambdaF h - f n) (fromBCF (s * indicatorClopen A)) := by
      rw [hh₂_abs]
      change mulLambdaF h (fromBCF (s * indicatorClopen A)) = _
      simp [fb]
    have h2 : fb n (s * indicatorClopen A) < ε / (10 * K₀) :=
      ((le_abs_self _).trans (abs_apply_le_absFun (fb n) hsA_le)).trans_lt hfnA_lt
    have h3 : (mulLambdaF h - f n) (fromBCF (s * indicatorClopen A)) < ε / (10 * K₀) := by
      calc (mulLambdaF h - f n) (fromBCF (s * indicatorClopen A))
          ≤ |(mulLambdaF h - f n) (fromBCF (s * indicatorClopen A))| := le_abs_self _
        _ ≤ ‖mulLambdaF h - f n‖ * ‖fromBCF (s * indicatorClopen A)‖ :=
            (mulLambdaF h - f n).le_opNorm _
        _ = ‖f n - mulLambdaF h‖ * ‖s * indicatorClopen A‖ := by rw [norm_sub_rev]; rfl
        _ ≤ ‖f n - mulLambdaF h‖ * 1 := mul_le_mul_of_nonneg_left hsA_norm (norm_nonneg _)
        _ = ‖f n - mulLambdaF h‖ := mul_one _
        _ < ε / (10 * K₀) := hfn_h2
    calc ‖mulLambdaF h₂‖ ≤ Λ (absFn h₂) := hmulLambdaF_norm h₂
      _ < ε / (10 * K₀) + ε / (10 * K₀) := by rw [h1]; linarith
      _ = 2 * ε / (10 * K₀) := by ring
  have hΦ_le : ‖Φ‖ ≤ K₀ := by linarith
  have ht1 : |Φ (f n - mulLambdaF h)| < ε / 10 := by
    calc |Φ (f n - mulLambdaF h)| ≤ ‖Φ‖ * ‖f n - mulLambdaF h‖ := Φ.le_opNorm _
      _ ≤ K₀ * ‖f n - mulLambdaF h‖ := mul_le_mul_of_nonneg_right hΦ_le (norm_nonneg _)
      _ < K₀ * (ε / (10 * K₀)) := mul_lt_mul_of_pos_left hfn_h2 hK₀_pos
      _ = ε / 10 := by field_simp [hK₀_pos.ne']
  have ht2 : |Φ (mulLambdaF h₂)| < 2 * ε / 10 := by
    calc |Φ (mulLambdaF h₂)| ≤ ‖Φ‖ * ‖mulLambdaF h₂‖ := Φ.le_opNorm _
      _ ≤ K₀ * ‖mulLambdaF h₂‖ := mul_le_mul_of_nonneg_right hΦ_le (norm_nonneg _)
      _ < K₀ * (2 * ε / (10 * K₀)) := mul_lt_mul_of_pos_left hh₂_norm hK₀_pos
      _ = 2 * ε / 10 := by field_simp [hK₀_pos.ne']
  have ht3 : |Φ (mulLambdaF h₁) - mulLambdaF h₁ (fromBCF b)| < ε / 10 := by
    have heq : Φ (mulLambdaF h₁) - mulLambdaF h₁ (fromBCF b) = ⟪w.1 - ι₀ b, ι₀ h₁⟫_ℝ := by
      have h1 : Φ (mulLambdaF h₁) = ψ h₁ := rfl
      have h2 : mulLambdaF h₁ (fromBCF b) = Λ (b * h₁) := by
        change Λ (h₁ * b) = Λ (b * h₁); rw [mul_comm]
      rw [h1, hw h₁, h2, ← hinner_ι₀ b h₁, inner_sub_left]
    rw [heq]
    have hmul : η * (R * Real.sqrt (Λ 1)) < ε / 10 := by
      dsimp [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [hε, hR_pos, Real.sqrt_nonneg (Λ 1)]
    calc |⟪w.1 - ι₀ b, ι₀ h₁⟫_ℝ| ≤ ‖w.1 - ι₀ b‖ * ‖ι₀ h₁‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w - ι b‖ * (R * Real.sqrt (Λ 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact (hnorm_ι₀_le h₁).trans (mul_le_mul_of_nonneg_right hh₁_norm (Real.sqrt_nonneg _))
      _ ≤ η * (R * Real.sqrt (Λ 1)) :=
          mul_le_mul_of_nonneg_right hb_dist.le (by positivity)
      _ < ε / 10 := hmul
  have ht4 : |mulLambdaF h₁ (fromBCF b) - f n (fromBCF b)| < 3 * ε / 10 := by
    have hsplit : mulLambdaF h₁ (fromBCF b) - f n (fromBCF b) =
        (mulLambdaF h - f n) (fromBCF b) - mulLambdaF h₂ (fromBCF b) := by
      have h1 : mulLambdaF h = mulLambdaF h₁ + mulLambdaF h₂ := by rw [hh_sum, hmulLambdaF_add]
      have h2 := congrArg (fun u : StoneFun Ω →L[ℝ] ℝ => u (fromBCF b)) h1
      change mulLambdaF h (fromBCF b) = mulLambdaF h₁ (fromBCF b) + mulLambdaF h₂ (fromBCF b) at h2
      change mulLambdaF h₁ (fromBCF b) - f n (fromBCF b) =
        (mulLambdaF h (fromBCF b) - f n (fromBCF b)) - mulLambdaF h₂ (fromBCF b)
      linarith
    rw [hsplit]
    have ha : |(mulLambdaF h - f n) (fromBCF b)| < ε / 10 := by
      calc |(mulLambdaF h - f n) (fromBCF b)|
          ≤ ‖mulLambdaF h - f n‖ * ‖fromBCF b‖ := (mulLambdaF h - f n).le_opNorm (fromBCF b)
        _ = ‖f n - mulLambdaF h‖ * ‖b‖ := by rw [norm_sub_rev]; rfl
        _ ≤ ‖f n - mulLambdaF h‖ * K₀ := mul_le_mul_of_nonneg_left hb_norm (norm_nonneg _)
        _ < (ε / (10 * K₀)) * K₀ := mul_lt_mul_of_pos_right hfn_h2 hK₀_pos
        _ = ε / 10 := by field_simp [hK₀_pos.ne']
    have hb' : |mulLambdaF h₂ (fromBCF b)| < 2 * ε / 10 := by
      calc |mulLambdaF h₂ (fromBCF b)|
          ≤ ‖mulLambdaF h₂‖ * ‖fromBCF b‖ := (mulLambdaF h₂).le_opNorm (fromBCF b)
        _ ≤ ‖mulLambdaF h₂‖ * K₀ := mul_le_mul_of_nonneg_left hb_norm (norm_nonneg _)
        _ < (2 * ε / (10 * K₀)) * K₀ := mul_lt_mul_of_pos_right hh₂_norm hK₀_pos
        _ = 2 * ε / 10 := by field_simp [hK₀_pos.ne']
    have htri := abs_sub ((mulLambdaF h - f n) (fromBCF b)) (mulLambdaF h₂ (fromBCF b))
    linarith
  have ht5 : |f n (fromBCF b)| < ε / 10 := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero] at this
  have hdecomp : Φ (f n) = Φ (f n - mulLambdaF h) + Φ (mulLambdaF h₂) +
      (Φ (mulLambdaF h₁) - mulLambdaF h₁ (fromBCF b)) +
      (mulLambdaF h₁ (fromBCF b) - f n (fromBCF b)) + f n (fromBCF b) := by
    have h1 : Φ (f n - mulLambdaF h) = Φ (f n) - Φ (mulLambdaF h) := map_sub Φ _ _
    have h2 : Φ (mulLambdaF h) = Φ (mulLambdaF h₁) + Φ (mulLambdaF h₂) := by
      rw [hh_sum, hmulLambdaF_add, map_add]
    linarith
  rw [hdecomp]
  have htri : |Φ (f n - mulLambdaF h) + Φ (mulLambdaF h₂) +
      (Φ (mulLambdaF h₁) - mulLambdaF h₁ (fromBCF b)) +
      (mulLambdaF h₁ (fromBCF b) - f n (fromBCF b)) + f n (fromBCF b)| ≤
      |Φ (f n - mulLambdaF h)| + |Φ (mulLambdaF h₂)| +
      |Φ (mulLambdaF h₁) - mulLambdaF h₁ (fromBCF b)| +
      |mulLambdaF h₁ (fromBCF b) - f n (fromBCF b)| + |f n (fromBCF b)| := by
    calc _ ≤ |Φ (f n - mulLambdaF h) + Φ (mulLambdaF h₂) +
              (Φ (mulLambdaF h₁) - mulLambdaF h₁ (fromBCF b)) +
              (mulLambdaF h₁ (fromBCF b) - f n (fromBCF b))| + |f n (fromBCF b)| :=
            abs_add_le _ _
      _ ≤ |Φ (f n - mulLambdaF h) + Φ (mulLambdaF h₂) +
              (Φ (mulLambdaF h₁) - mulLambdaF h₁ (fromBCF b))| +
              |mulLambdaF h₁ (fromBCF b) - f n (fromBCF b)| + |f n (fromBCF b)| := by
            linarith [abs_add_le (Φ (f n - mulLambdaF h) + Φ (mulLambdaF h₂) +
              (Φ (mulLambdaF h₁) - mulLambdaF h₁ (fromBCF b)))
              (mulLambdaF h₁ (fromBCF b) - f n (fromBCF b))]
      _ ≤ |Φ (f n - mulLambdaF h) + Φ (mulLambdaF h₂)| +
              |Φ (mulLambdaF h₁) - mulLambdaF h₁ (fromBCF b)| +
              |mulLambdaF h₁ (fromBCF b) - f n (fromBCF b)| + |f n (fromBCF b)| := by
            linarith [abs_add_le (Φ (f n - mulLambdaF h) + Φ (mulLambdaF h₂))
              (Φ (mulLambdaF h₁) - mulLambdaF h₁ (fromBCF b))]
      _ ≤ _ := by
            linarith [abs_add_le (Φ (f n - mulLambdaF h)) (Φ (mulLambdaF h₂))]
  linarith

/-! ### Section 8: Grothendieck property for StoneFun Ω and Lp ℝ ⊤ μ -/

lemma hasGrothendieckProperty_stoneFun :
    OMA.S_mo_161475.HasGrothendieckProperty (StoneFun Ω) := by
  intro f g hfg Φ
  let u : ℕ → StoneFun Ω →L[ℝ] ℝ := fun n => f n - g
  let ub : ℕ → (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ := fun n => (u n).comp fromBCF
  have hu_wstar : ∀ x : StoneFun Ω, Tendsto (fun n => u n x) atTop (nhds 0) := by
    intro x
    have := (hfg x).sub_const (g x)
    simpa [u] using this
  have hpt_bdd : ∀ x : StoneFun Ω, ∃ C, ∀ n, ‖u n x‖ ≤ C := by
    intro x
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hu_wstar x)) 1 zero_lt_one
    let S : Finset ℝ := (Finset.range (N + 1)).image (fun n => ‖u n x‖)
    have hS_ne : S.Nonempty :=
      ⟨‖u 0 x‖, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), rfl⟩⟩
    refine ⟨max (1 : ℝ) (S.sup' hS_ne id), fun n => ?_⟩
    by_cases hn : n < N + 1
    · have hmem : ‖u n x‖ ∈ S := Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩
      exact (Finset.le_sup' (f := id) hmem).trans (le_max_right (1 : ℝ) _)
    · have h1 := hN n (by omega)
      rw [Real.dist_eq, sub_zero] at h1
      exact h1.le.trans (le_max_left (1 : ℝ) _)
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus hpt_bdd
  let M : ℝ := max 0 M₀
  have hM : 0 ≤ M := le_max_left 0 M₀
  have hu_bound : ∀ n, ‖u n‖ ≤ M := fun n => (hM₀ n).trans (le_max_right 0 M₀)
  have hub_bound : ∀ n, ‖ub n‖ ≤ M := fun n => by
    dsimp [ub]
    rw [norm_comp_fromBCF]
    exact hu_bound n
  let term : ℕ → StoneFun Ω →L[ℝ] ℝ :=
    fun n => ((1 / 2 : ℝ) ^ (n + 1) / (1 + ‖u n‖)) • ((absFun (ub n)).comp toBCF)
  have hterm_norm : ∀ n, ‖term n‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    dsimp [term]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_comp_toBCF, norm_absFun]
    dsimp [ub]
    rw [norm_comp_fromBCF]
    have h1 : ‖u n‖ / (1 + ‖u n‖) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
      have : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n * (1 / 2) := by ring
      rw [this]
      linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
    calc (1 / 2 : ℝ) ^ (n + 1) / (1 + ‖u n‖) * ‖u n‖
        = (1 / 2 : ℝ) ^ (n + 1) * (‖u n‖ / (1 + ‖u n‖)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + 1) := mul_one _
      _ ≤ (1 / 2 : ℝ) ^ n := h2
  have hsumm : Summable term :=
    Summable.of_norm_bounded summable_geometric_two hterm_norm
  let ΛF : StoneFun Ω →L[ℝ] ℝ := ∑' n, term n
  let Λ : (StoneSpace Ω →ᵇ ℝ) →L[ℝ] ℝ := ΛF.comp fromBCF
  have hΛ_apply : ∀ F : StoneSpace Ω →ᵇ ℝ,
      Λ F = ∑' n, ((1 / 2 : ℝ) ^ (n + 1) / (1 + ‖u n‖)) * absFun (ub n) F := by
    intro F
    have h1 := (ContinuousLinearMap.apply ℝ ℝ (fromBCF F)).map_tsum hsumm
    simpa [Λ, ΛF, term, toBCF_fromBCF] using h1
  have hΛ_nonneg : ∀ F : StoneSpace Ω →ᵇ ℝ, (∀ x, 0 ≤ F x) → 0 ≤ Λ F := by
    intro F hF
    rw [hΛ_apply F]
    exact tsum_nonneg fun n => mul_nonneg (by positivity) (absFun_nonneg (ub n) hF)
  let C : ℕ → ℝ := fun n => (2 : ℝ) ^ (n + 1) * (1 + ‖u n‖)
  have hC_pos : ∀ n, 0 < C n := fun n => by positivity
  have hdom : ∀ n (F : StoneSpace Ω →ᵇ ℝ), (∀ x, 0 ≤ F x) → absFun (ub n) F ≤ C n * Λ F := by
    intro n F hF
    rw [hΛ_apply F]
    have hsF : Summable (fun k => ((1 / 2 : ℝ) ^ (k + 1) / (1 + ‖u k‖)) * absFun (ub k) F) := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ (fromBCF F)).summable hsumm)
      simpa [term, toBCF_fromBCF] using h1
    have hle := hsF.le_tsum n (fun k _ => mul_nonneg (by positivity) (absFun_nonneg (ub k) hF))
    have hmul := mul_le_mul_of_nonneg_left hle (hC_pos n).le
    have hcancel : C n * (((1 / 2 : ℝ) ^ (n + 1) / (1 + ‖u n‖)) * absFun (ub n) F) =
        absFun (ub n) F := by
      dsimp [C]
      have h2 : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by
        rw [← mul_pow]; norm_num
      have h1u : (1 + ‖u n‖) ≠ 0 := by positivity
      calc (2 : ℝ) ^ (n + 1) * (1 + ‖u n‖) * ((1 / 2 : ℝ) ^ (n + 1) / (1 + ‖u n‖) * absFun (ub n) F)
          = ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) * ((1 + ‖u n‖) / (1 + ‖u n‖)) * absFun (ub n) F := by ring
        _ = 1 * 1 * absFun (ub n) F := by rw [h2, div_self h1u]
        _ = absFun (ub n) F := by ring
    rwa [hcancel] at hmul
  have hunif := uniform_nu_cont_of_weakStar_zero ub (fun F => hu_wstar (fromBCF F)) hub_bound
    Λ hΛ_nonneg C hC_pos hdom
  have hu_weak := weak_tendsto_zero_of_uniform_nu_cont u (fun F => hu_wstar (fromBCF F)) hM hu_bound
    Λ hΛ_nonneg C hC_pos hdom hunif Φ
  have hfinal := hu_weak.add_const (Φ g)
  simpa [u, map_sub] using hfinal

end StoneSpace

theorem main_proof :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
      OMA.S_mo_161475.HasGrothendieckProperty (MeasureTheory.Lp ℝ ⊤ μ) := by
  intro Ω _ μ
  by_cases hΩ : Nonempty Ω
  · exact hasGrothendieckProperty_of_quotient
      ((StoneSpace.quotientMap μ).comp StoneSpace.toBCF)
      (fun x => StoneSpace.norm_quotientMap_le μ (StoneSpace.toBCF x))
      (fun x => by
        obtain ⟨F, hFq, hFn⟩ := StoneSpace.exists_lift_to_stoneSpace μ x
        exact ⟨StoneSpace.fromBCF F, hFq, hFn⟩)
      StoneSpace.hasGrothendieckProperty_stoneFun
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    have : Subsingleton (MeasureTheory.Lp ℝ ⊤ μ) := by
      refine ⟨fun x y => ?_⟩
      apply Lp.ext
      exact Eventually.of_forall fun ω => (IsEmpty.false ω).elim
    exact hasGrothendieckProperty_of_subsingleton

end MO161475Proof

theorem OMA.solution : type_of% @OMA.S_mo_161475.main :=
  MO161475Proof.main_proof
