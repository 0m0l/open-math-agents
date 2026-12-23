import OMAStatements.S_mo_509175
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic

open OMA.S_mo_509175
open Set Topology
open scoped BigOperators

namespace OMA.P_mo_509175

def forward {n : ℕ} (y : vertexChart n) : chartTarget n := by
  have hy := y.property
  change (∀ j, 0 ≤ y.val j) ∧ (∑ j, y.val j) = 1 ∧
    (∃ j, y.val j = 0) ∧ 0 < y.val none at hy
  refine ⟨fun i => y.val (some i), ⟨fun i => hy.1 _, ?_⟩, ?_⟩
  · obtain ⟨j, hj⟩ := hy.2.2.1
    cases j with
    | none => linarith [hy.2.2.2]
    | some i => exact ⟨i, hj⟩
  · have he := hy.2.1
    rw [Fintype.sum_option] at he
    change (∑ i, y.val (some i)) < 1
    linarith [hy.2.2.2]

def backward {n : ℕ} (x : chartTarget n) : vertexChart n := by
  have hx := x.property
  change ((∀ i, 0 ≤ x.val i) ∧ ∃ i, x.val i = 0) ∧
    (∑ i, x.val i) < 1 at hx
  refine ⟨fun j => j.elim (1 - ∑ i, x.val i) x.val, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | none => exact sub_nonneg.mpr hx.2.le
    | some i => exact hx.1.1 i
  · rw [Fintype.sum_option]
    simp
  · obtain ⟨i, hi⟩ := hx.1.2
    exact ⟨some i, hi⟩
  · exact sub_pos.mpr hx.2

def chartHomeo (n : ℕ) : vertexChart n ≃ₜ chartTarget n where
  toFun := forward
  invFun := backward
  left_inv y := by
    apply Subtype.ext
    funext j
    cases j with
    | none =>
      have he := y.property.2.1
      rw [Fintype.sum_option] at he
      change 1 - (∑ i, y.val (some i)) = y.val none
      linarith
    | some i => rfl
  right_inv x := by
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (some i)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    cases j with
    | none =>
      change Continuous (fun x : chartTarget n => 1 - ∑ i, x.val i)
      exact continuous_const.sub (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp continuous_subtype_val)
    | some i =>
      exact (continuous_apply i).comp continuous_subtype_val

lemma faceClopen {n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ orthantBoundary n)
    (i : Fin n) : @IsClopen S (faceGenerated S) {x : S | x.val i = 0} := by
  letI : TopologicalSpace S := faceGenerated S
  have ho : IsOpen {x : S | x.val i = 0} := by
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨i, univ, isOpen_univ, by ext x; simp⟩
  refine ⟨?_, ho⟩
  apply isOpen_compl_iff.mp
  have he : {x : S | x.val i = 0}ᶜ =
      ⋃ j : Fin n, {x : S | x.val j = 0 ∧ x.val ∈ {v | v i ≠ 0}} := by
    ext x
    simp only [mem_compl_iff, mem_setOf_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := (hS x.property).2
      exact ⟨j, hj, hx⟩
    · rintro ⟨j, hj, h⟩
      exact h
  rw [he]
  apply isOpen_iUnion
  intro j
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  refine ⟨j, {v | v i ≠ 0}, ?_, rfl⟩
  exact isClosed_singleton.isOpen_compl.preimage (continuous_apply i)

lemma stratumClopen {n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ orthantBoundary n)
    (I : Set (Fin n)) : @IsClopen S (faceGenerated S) (zeroStratum S I) := by
  classical
  letI : TopologicalSpace S := faceGenerated S
  let A : Fin n → Set S := fun i =>
    if i ∈ I then {x : S | x.val i = 0} else {x : S | x.val i = 0}ᶜ
  have he : zeroStratum S I = ⋂ i, A i := by
    ext x
    simp only [zeroStratum, mem_setOf_eq, mem_iInter, A]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ I <;> simp [hi]
  rw [he]
  apply isClopen_iInter_of_finite
  intro i
  by_cases hi : i ∈ I
  · simpa [A, hi] using faceClopen S hS i
  · simpa [A, hi] using (faceClopen S hS i).compl

lemma topology_ne (n : ℕ) (hn : 2 ≤ n) :
    faceGenerated (chartTarget n) ≠ (inferInstance : TopologicalSpace (chartTarget n)) := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hji : j ≠ i := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  intro he
  have hc := faceClopen (chartTarget n) (fun _ hx => hx.1) i
  rw [he] at hc
  let f : Icc (0 : ℝ) (1/2) → chartTarget n := fun t =>
    ⟨fun k => if k = i then t.val else 0, by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro k
        change 0 ≤ (if k = i then t.val else 0)
        split_ifs
        · exact t.property.1
        · exact le_rfl
      · exact ⟨j, by simp [hji]⟩
      · change (∑ k : Fin n, if k = i then t.val else 0) < 1
        simp
        linarith [t.property.2]⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    change Continuous (fun t : Icc (0 : ℝ) (1/2) => if k = i then t.val else 0)
    split_ifs
    · exact continuous_subtype_val
    · exact continuous_const
  letI : ConnectedSpace (Icc (0 : ℝ) (1/2)) :=
    Subtype.connectedSpace (isConnected_Icc (by norm_num))
  have hu := (hc.preimage hf).eq_univ ⟨⟨0, by constructor <;> norm_num⟩, by simp [f]⟩
  have hm : (⟨1/2, by constructor <;> norm_num⟩ : Icc (0 : ℝ) (1/2)) ∈
      f ⁻¹' {x : chartTarget n | x.val i = 0} := hu.symm ▸ mem_univ _
  norm_num [f] at hm

end OMA.P_mo_509175

open OMA.P_mo_509175

theorem OMA.solution : type_of% @OMA.S_mo_509175.main := by
  intro n
  refine ⟨⟨chartHomeo n, fun y i => rfl⟩, stratumClopen, topology_ne n, ?_⟩
  intro U
  have ho (j : Option (Fin n)) : IsOpen (chartDomain n j) :=
    isOpen_lt continuous_const ((continuous_apply j).comp continuous_subtype_val)
  constructor
  · exact fun h j => h.inter (ho j)
  · intro h
    have he : U = ⋃ j, U ∩ chartDomain n j := by
      ext y
      simp only [mem_iUnion, mem_inter_iff]
      constructor
      · intro hy
        have hs := y.property
        by_contra hn
        push_neg at hn
        have hz (j : Option (Fin n)) : y.val j = 0 := by
          have hj := hn j hy
          change ¬ 0 < y.val j at hj
          exact le_antisymm (le_of_not_gt hj) (hs.1 j)
        have hh := hs.2.1
        simp [hz] at hh
      · rintro ⟨j, hj, _⟩
        exact hj
    rw [he]
    exact isOpen_iUnion h
