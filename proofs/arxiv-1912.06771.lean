import OMAStatements.S_arxiv_1912_06771
import Mathlib

section Mod_Defs

namespace OMA_1912_06771

open scoped BigOperators Matrix
open OMA.S_arxiv_1912_06771

/-- Depth of vertex `v` in the breadth-first complete `d`-ary tree. -/
def depth (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | v + 1 => depth d (v / d) + 1
termination_by v => v
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self v d)

/-- `isDesc d u v` holds iff `v` is in the subtree rooted at `u`. -/
def isDesc (d : ℕ) (u : ℕ) : ℕ → Bool
  | 0 => decide (u = 0)
  | v + 1 => decide (u = v + 1) || isDesc d u (v / d)
termination_by v => v
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self v d)

/-- Vertices in the subtree rooted at `u` inside `T_h`. -/
def subTree (d h : ℕ) (u : Fin (nodeCount d h)) : Finset (Fin (nodeCount d h)) :=
  Finset.univ.filter fun v => isDesc d u.val v.val = true

/-- Vertices at depth `r` inside `T_h`. -/
def depthSet (d h r : ℕ) : Finset (Fin (nodeCount d h)) :=
  Finset.univ.filter fun v => depth d v.val = r

/-- Cumulative subtree node counts `S(j) = ∑_{i < j} n_i`. -/
def S_sum (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => S_sum d j + nodeCount d j

/-- Kron reduction weight at depth `r` of `T_h`. -/
noncomputable def kronCoeff (d h r : ℕ) : ℝ :=
  if r = 0 then
    1 / ((nodeCount d h : ℝ) * (S_sum d h : ℝ))
  else
    1 / ((S_sum d (h - r) : ℝ) * (S_sum d (h - r + 1) : ℝ))

/-- Right-action transposition permutation matrix on `Equiv.Perm V`. -/
def swapMat {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
  Matrix.of fun σ τ => if (Equiv.swap u v).trans σ = τ then 1 else 0

/-- Single-edge interchange Laplacian `I - T_{u,v}`. -/
def edgeLap {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
  1 - swapMat u v

/-- Complete-graph interchange Laplacian on subset `S ⊆ V`. -/
noncomputable def cliqueLap {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
  (1 / 2 : ℝ) • ∑ u ∈ S, ∑ v ∈ S, edgeLap u v

/-- Interchange Laplacian of the complete `d`-ary tree `T_h`. -/
def treeLap (d h : ℕ) :
    Matrix (Equiv.Perm (Fin (nodeCount d h))) (Equiv.Perm (Fin (nodeCount d h))) ℝ :=
  ∑ v : Fin (nodeCount d h), if v.val ≠ 0 then edgeLap v (parent d v) else 0

/-- Sum of clique Laplacians over all depth-`r` subtrees of `T_h`. -/
noncomputable def levelCliques (d h r : ℕ) :
    Matrix (Equiv.Perm (Fin (nodeCount d h))) (Equiv.Perm (Fin (nodeCount d h))) ℝ :=
  ∑ v ∈ depthSet d h r, cliqueLap (subTree d h v)

/-- Hierarchical Kron-reduced Laplacian on `T_h`. -/
noncomputable def kronLap (d h : ℕ) :
    Matrix (Equiv.Perm (Fin (nodeCount d h))) (Equiv.Perm (Fin (nodeCount d h))) ℝ :=
  ∑ r ∈ Finset.range h, kronCoeff d h r • levelCliques d h r

/-- `(d + 1)`-colorings of `d * q + 1` vertices with `d` blocks of size `q` and 1 singleton. -/
abbrev Coloring (d q : ℕ) :=
  { f : Fin (d * q + 1) → Fin (d + 1) //
    (∀ c : Fin d, (Finset.univ.filter fun i => f i = c.castSucc).card = q) ∧
    (Finset.univ.filter fun i => f i = Fin.last d).card = 1 }

lemma filter_comp_equiv_card {α β : Type*} [Fintype α] [DecidableEq β]
    (e : α ≃ α) (f : α → β) (b : β) :
    (Finset.univ.filter fun i => f (e i) = b).card =
      (Finset.univ.filter fun i => f i = b).card := by
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [e.apply_symm_apply] using hj

/-- Transposition action on `Coloring d q`. -/
def multisliceSwap (d q : ℕ) (u v : Fin (d * q + 1)) (f : Coloring d q) : Coloring d q :=
  ⟨fun i => f.1 (Equiv.swap u v i),
    ⟨fun c => by rw [filter_comp_equiv_card]; exact f.2.1 c,
     by rw [filter_comp_equiv_card]; exact f.2.2⟩⟩

/-- Complete-graph Laplacian on the multislice `Coloring d q`. -/
noncomputable def multisliceLap (d q : ℕ) : Matrix (Coloring d q) (Coloring d q) ℝ :=
  (1 / 2 : ℝ) • ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
    (1 - Matrix.of fun f g : Coloring d q => if multisliceSwap d q u v f = g then (1 : ℝ) else 0)

/-- Matrix exponential using the canonical product topology on `Matrix ι ι ℝ`. -/
noncomputable def matExp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  NormedSpace.exp A

/-- Basic arithmetic facts about `nodeCount` and `S_sum`. -/
lemma nodeCount_zero (d : ℕ) : nodeCount d 0 = 1 := by
  simp [nodeCount]

lemma nodeCount_succ (d h : ℕ) : nodeCount d (h + 1) = nodeCount d h + d ^ (h + 1) := by
  simp [nodeCount, Finset.sum_range_succ]

lemma nodeCount_succ_eq (d h : ℕ) : nodeCount d (h + 1) = d * nodeCount d h + 1 := by
  induction h with
  | zero => simp [nodeCount]
  | succ h ih =>
    have h1 := nodeCount_succ d (h + 1)
    have h2 := nodeCount_succ d h
    have h3 : d ^ (h + 1 + 1) = d * d ^ (h + 1) := by ring
    nlinarith

lemma nodeCount_pos (d h : ℕ) : 0 < nodeCount d h := by
  induction h with
  | zero => simp [nodeCount]
  | succ h ih => rw [nodeCount_succ]; omega

lemma two_le_nodeCount {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) : 2 ≤ nodeCount d h := by
  cases h with
  | zero => omega
  | succ h =>
    rw [nodeCount_succ_eq]
    have := nodeCount_pos d h
    nlinarith

lemma mul_nodeCount_eq (d h : ℕ) (hd : 2 ≤ d) :
    (d - 1) * nodeCount d h + 1 = d ^ (h + 1) := by
  induction h with
  | zero => simp [nodeCount]; omega
  | succ h ih =>
    rw [nodeCount_succ]
    zify [show 1 ≤ d by omega] at ih ⊢
    nlinarith [pow_succ d (h + 1)]

lemma S_sum_pos (d h : ℕ) (hh : 1 ≤ h) : 0 < S_sum d h := by
  cases h with
  | zero => omega
  | succ h =>
    simp only [S_sum]
    have := nodeCount_pos d h
    omega

lemma mul_S_sum_eq (d j : ℕ) (hd : 2 ≤ d) :
    (d - 1) * S_sum d j + j + 1 = nodeCount d j := by
  induction j with
  | zero => simp [S_sum, nodeCount]
  | succ j ih =>
    rw [S_sum, nodeCount_succ_eq]
    zify [show 1 ≤ d by omega] at ih ⊢
    nlinarith

lemma S_sum_lt_div (d j : ℕ) (hd : 2 ≤ d) :
    ((d : ℝ) - 1) * (S_sum d j : ℝ) < (nodeCount d j : ℝ) := by
  have h := mul_S_sum_eq d j hd
  have hcast : ((d : ℝ) - 1) * (S_sum d j : ℝ) + (j : ℝ) + 1 = (nodeCount d j : ℝ) := by
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    rw [← hd1]
    exact_mod_cast h
  linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]

/-- Exact relation between `transition d h` and `treeLap d h`. -/
lemma transition_eq_one_sub_treeLap (d h : ℕ) (hd : 2 ≤ d) (hh : 1 ≤ h) :
    transition d h = 1 - (1 / (2 * ((nodeCount d h : ℝ) - 1))) • treeLap d h := by
  have hn2 : 2 ≤ nodeCount d h := two_le_nodeCount hd hh
  have hn_ne : (nodeCount d h : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ nodeCount d h := by exact_mod_cast hn2
    linarith
  ext σ τ
  simp only [transition, treeLap, edgeLap, swapMat, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.one_apply, smul_eq_mul]
  have hsum_ite :
      (∑ v : Fin (nodeCount d h),
        (if v.val ≠ 0 then
          (1 : Matrix (Equiv.Perm (Fin (nodeCount d h))) (Equiv.Perm (Fin (nodeCount d h))) ℝ) σ τ -
            if (Equiv.swap v (parent d v)).trans σ = τ then (1 : ℝ) else 0
        else 0)) =
      ((nodeCount d h : ℝ) - 1) * (if σ = τ then (1 : ℝ) else 0) -
        ∑ v : Fin (nodeCount d h),
          if v.val ≠ 0 ∧ (Equiv.swap v (parent d v)).trans σ = τ then (1 : ℝ) else 0 := by
    have hsplit :
        ∀ v : Fin (nodeCount d h),
          (if v.val ≠ 0 then
            (if σ = τ then (1 : ℝ) else 0) -
              if (Equiv.swap v (parent d v)).trans σ = τ then (1 : ℝ) else 0
          else 0) =
          (if v.val ≠ 0 then (if σ = τ then (1 : ℝ) else 0) else 0) -
            (if v.val ≠ 0 ∧ (Equiv.swap v (parent d v)).trans σ = τ then (1 : ℝ) else 0) := by
      intro v
      by_cases hv : v.val ≠ 0 <;> simp [hv]
    simp_rw [Matrix.one_apply, hsplit, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0)).card =
        nodeCount d h - 1 := by
      have h0 : (⟨0, nodeCount_pos d h⟩ : Fin (nodeCount d h)) ∈ (Finset.univ : Finset _) :=
        Finset.mem_univ _
      have heq : (Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0)) =
          Finset.univ.erase ⟨0, nodeCount_pos d h⟩ := by
        ext v
        simp [Fin.ext_iff]
      rw [heq, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin]
    rw [hcard, Nat.cast_sub (by omega)]
    simp
  have h1 : (∑ v : Fin (nodeCount d h),
      (if v.val ≠ 0 then edgeLap v (parent d v) else 0) σ τ) =
      ∑ v : Fin (nodeCount d h),
        if v.val ≠ 0 then
          (1 : Matrix (Equiv.Perm (Fin (nodeCount d h))) (Equiv.Perm (Fin (nodeCount d h))) ℝ) σ τ -
            if (Equiv.swap v (parent d v)).trans σ = τ then (1 : ℝ) else 0
        else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v.val ≠ 0 <;> simp [hv, edgeLap, swapMat]
  change (if σ = τ then 1 / 2 else 0) +
      (∑ v : Fin (nodeCount d h),
        if v.val ≠ 0 ∧ (Equiv.swap v (parent d v)).trans σ = τ then 1 else 0) /
        (2 * ((nodeCount d h : ℝ) - 1)) =
      (if σ = τ then 1 else 0) -
        1 / (2 * ((nodeCount d h : ℝ) - 1)) *
          ∑ v : Fin (nodeCount d h), (if v.val ≠ 0 then edgeLap v (parent d v) else 0) σ τ
  rw [h1, hsum_ite]
  by_cases hst : σ = τ
  · simp only [hst, ↓reduceIte]
    field_simp [hn_ne]
    ring
  · simp only [hst, ↓reduceIte]
    field_simp [hn_ne]
    ring

/-- Verify `matExp` is definitionally identical under `Matrix.Norms.Operator`. -/
lemma matExp_eq_operator_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    matExp A = (by open scoped Matrix.Norms.Operator in exact NormedSpace.exp A) := rfl

end OMA_1912_06771
end Mod_Defs

section Mod_Octopus

namespace OMA_1912_06771.Octopus

open scoped BigOperators Matrix
open OMA.S_arxiv_1912_06771
open OMA_1912_06771

/-! ## Section 1: Permutation matrices and basic PSD lemmas -/

section PermMat

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Right-action permutation matrix of `π` on `Equiv.Perm V`. -/
def permMat (π : Equiv.Perm V) : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
  Matrix.of fun σ τ => if π.trans σ = τ then 1 else 0

lemma permMat_apply (π σ τ : Equiv.Perm V) :
    permMat π σ τ = if π.trans σ = τ then 1 else 0 := rfl

lemma swapMat_eq_permMat (u v : V) :
    swapMat u v = permMat (Equiv.swap u v) := rfl

lemma permMat_one : permMat (1 : Equiv.Perm V) = 1 := by
  ext σ τ
  simp [permMat, Matrix.one_apply, Equiv.Perm.one_def]

lemma permMat_mul (π₁ π₂ : Equiv.Perm V) :
    permMat π₁ * permMat π₂ = permMat (π₁ * π₂) := by
  ext σ τ
  simp only [Matrix.mul_apply, permMat_apply]
  rw [Finset.sum_eq_single (π₁.trans σ)]
  · have h : π₂.trans (π₁.trans σ) = (π₁ * π₂).trans σ := by
      ext x
      simp [Equiv.Perm.mul_apply]
    simp [h]
  · intro ρ _ hρ
    simp [Ne.symm hρ]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma permMat_transpose (π : Equiv.Perm V) :
    (permMat π)ᵀ = permMat π⁻¹ := by
  ext σ τ
  simp only [Matrix.transpose_apply, permMat_apply]
  have h : π.trans τ = σ ↔ π⁻¹.trans σ = τ := by
    constructor <;> intro heq <;> ext x
    · have := congr_arg (fun f => f (π⁻¹ x)) heq
      simpa using this.symm
    · have := congr_arg (fun f => f (π x)) heq
      simpa using this.symm
  simp [h]

lemma permMat_conjTranspose (π : Equiv.Perm V) :
    (permMat π)ᴴ = permMat π⁻¹ := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, permMat_transpose]

lemma swapMat_self (u : V) : swapMat u u = 1 := by
  rw [swapMat_eq_permMat, Equiv.swap_self, ← Equiv.Perm.one_def, permMat_one]

lemma swapMat_comm (u v : V) : swapMat u v = swapMat v u := by
  rw [swapMat_eq_permMat, swapMat_eq_permMat, Equiv.swap_comm]

lemma swapMat_mul_self (u v : V) : swapMat u v * swapMat u v = 1 := by
  rw [swapMat_eq_permMat, permMat_mul, Equiv.swap_mul_self, permMat_one]

lemma swapMat_transpose (u v : V) : (swapMat u v)ᵀ = swapMat u v := by
  rw [swapMat_eq_permMat, permMat_transpose, Equiv.swap_inv]

lemma swapMat_isHermitian (u v : V) : (swapMat u v).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, swapMat_transpose]

lemma edgeLap_self (u : V) : edgeLap u u = 0 := by
  simp [edgeLap, swapMat_self]

lemma edgeLap_comm (u v : V) : edgeLap u v = edgeLap v u := by
  simp [edgeLap, swapMat_comm]

lemma edgeLap_isHermitian (u v : V) : (edgeLap u v).IsHermitian := by
  rw [edgeLap]
  exact Matrix.isHermitian_one.sub (swapMat_isHermitian u v)

lemma cliqueLap_insert {v : V} {S : Finset V} (hv : v ∉ S) :
    cliqueLap (insert v S) = cliqueLap S + ∑ u ∈ S, edgeLap v u := by
  unfold cliqueLap
  rw [Finset.sum_insert hv]
  simp_rw [Finset.sum_insert hv]
  rw [edgeLap_self, zero_add, Finset.sum_add_distrib]
  have hsymm : ∑ u ∈ S, edgeLap u v = ∑ u ∈ S, edgeLap v u :=
    Finset.sum_congr rfl fun u _ => edgeLap_comm u v
  rw [hsymm]
  module

lemma viaEmbedding_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (a b : α) :
    Equiv.Perm.viaEmbeddingHom ι (Equiv.swap a b) = Equiv.swap (ι a) (ι b) := by
  ext y
  rw [Equiv.Perm.viaEmbeddingHom_apply]
  by_cases hy : y ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hy
    rw [Equiv.Perm.viaEmbedding_apply]
    by_cases hxa : x = a
    · subst hxa; simp
    · by_cases hxb : x = b
      · subst hxb; simp [Equiv.swap_apply_right]
      · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Equiv.swap_apply_of_ne_of_ne (ι.injective.ne hxa) (ι.injective.ne hxb)]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hy]
    have hya : y ≠ ι a := fun h => hy ⟨a, h.symm⟩
    have hyb : y ≠ ι b := fun h => hy ⟨b, h.symm⟩
    rw [Equiv.swap_apply_of_ne_of_ne hya hyb]

lemma posSemidef_of_sq_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c) (hH : M.IsHermitian)
    (hsq : M * M = c • M) : M.PosSemidef := by
  have h1 : (Mᴴ * M).PosSemidef := by
    simpa using Matrix.PosSemidef.one.conjTranspose_mul_mul_same M
  have h2 : M = (c⁻¹) • (Mᴴ * M) := by
    rw [hH.eq, hsq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [h2]
  exact h1.smul (inv_nonneg.mpr hc.le)

lemma posSemidef_sub_of_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c) (hH : M.IsHermitian)
    (hsq : ((c ^ 2) • (1 : Matrix ι ι ℝ) - M * M).PosSemidef) :
    (c • (1 : Matrix ι ι ℝ) - M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y => ?_
  · have hcH : (c • (1 : Matrix ι ι ℝ)).IsHermitian := by
      simp [Matrix.IsHermitian]
    exact hcH.sub hH
  · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hcs : (y ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (y ⬝ᵥ y) * ((M *ᵥ y) ⬝ᵥ (M *ᵥ y)) := by
      simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (M *ᵥ y)
    have hMy : (M *ᵥ y) ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ ((M * M) *ᵥ y) := by
      have hMt : Mᵀ = M := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
      calc (M *ᵥ y) ⬝ᵥ (M *ᵥ y)
          = (y ᵥ* Mᵀ) ⬝ᵥ (M *ᵥ y) := by rw [Matrix.vecMul_transpose]
        _ = (y ᵥ* M) ⬝ᵥ (M *ᵥ y) := by rw [hMt]
        _ = y ⬝ᵥ (M *ᵥ (M *ᵥ y)) := (Matrix.dotProduct_mulVec y M (M *ᵥ y)).symm
        _ = y ⬝ᵥ ((M * M) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    have hpsd := hsq.dotProduct_mulVec_nonneg y
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
    have hyy : 0 ≤ y ⬝ᵥ y := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    have hbound : (y ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (c * (y ⬝ᵥ y)) ^ 2 := by
      calc (y ⬝ᵥ (M *ᵥ y)) ^ 2
          ≤ (y ⬝ᵥ y) * (y ⬝ᵥ ((M * M) *ᵥ y)) := hMy ▸ hcs
        _ ≤ (y ⬝ᵥ y) * (c ^ 2 * (y ⬝ᵥ y)) := mul_le_mul_of_nonneg_left hpsd hyy
        _ = (c * (y ⬝ᵥ y)) ^ 2 := by ring
    have hcyy : 0 ≤ c * (y ⬝ᵥ y) := mul_nonneg hc hyy
    nlinarith

/-- Cesi's `A_{u,w} = (v u) + (v w) - (u w)` operator at center `v`. -/
def cesiA (v u w : V) : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
  swapMat v u + swapMat v w - swapMat u w

lemma cesiA_comm (v u w : V) : cesiA v u w = cesiA v w u := by
  simp only [cesiA, add_comm (swapMat v u), swapMat_comm u w]

end PermMat

/-! ## Section 2: Finite group-algebra positivity for A4 and A5 via decide -/

section ConcreteS4

structure P4 where
  a0 : Fin 4
  a1 : Fin 4
  a2 : Fin 4
  a3 : Fin 4
  deriving DecidableEq

namespace P4

def apply (p : P4) : Fin 4 → Fin 4
  | 0 => p.a0
  | 1 => p.a1
  | 2 => p.a2
  | 3 => p.a3

def ofFn (f : Fin 4 → Fin 4) : P4 := ⟨f 0, f 1, f 2, f 3⟩

def id : P4 := ⟨0, 1, 2, 3⟩

def mul (p q : P4) : P4 :=
  ⟨p.apply q.a0, p.apply q.a1, p.apply q.a2, p.apply q.a3⟩

def findPre (p : P4) (y : Fin 4) : Fin 4 :=
  if p.a0 = y then 0
  else if p.a1 = y then 1
  else if p.a2 = y then 2
  else 3

def inv (p : P4) : P4 :=
  ⟨findPre p 0, findPre p 1, findPre p 2, findPre p 3⟩

def swap (i j : Fin 4) : P4 :=
  ofFn fun k => if k = i then j else if k = j then i else k

def valid (p : P4) : Bool :=
  decide (p.mul p.inv = id) && decide (p.inv.mul p = id)

lemma ext {p q : P4} (h : ∀ i, p.apply i = q.apply i) : p = q := by
  cases p; cases q
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [apply] at h0 h1 h2 h3
  subst h0 h1 h2 h3; rfl

lemma apply_mul (p q : P4) (i : Fin 4) : (p.mul q).apply i = p.apply (q.apply i) := by
  fin_cases i <;> rfl

lemma apply_id (i : Fin 4) : id.apply i = i := by
  fin_cases i <;> rfl

lemma apply_swap (i j k : Fin 4) : (swap i j).apply k = Equiv.swap i j k := by
  fin_cases k <;> simp [swap, ofFn, apply, Equiv.swap_apply_def]

def toPerm (p : P4) : Equiv.Perm (Fin 4) :=
  if h : p.valid = true then
    have h1 : p.mul p.inv = id := of_decide_eq_true (Bool.and_elim_left h)
    have h2 : p.inv.mul p = id := of_decide_eq_true (Bool.and_elim_right h)
    { toFun := p.apply
      invFun := p.inv.apply
      left_inv := fun i => by
        rw [← apply_mul, h2, apply_id]
      right_inv := fun i => by
        rw [← apply_mul, h1, apply_id] }
  else 1

lemma toPerm_apply {p : P4} (hp : p.valid = true) (i : Fin 4) :
    p.toPerm i = p.apply i := by
  simp [toPerm, hp]

lemma toPerm_id : id.toPerm = 1 := by
  ext i
  have h : id.valid = true := by decide
  rw [toPerm_apply h, apply_id]; rfl

lemma toPerm_swap (i j : Fin 4) : (swap i j).toPerm = Equiv.swap i j := by
  have hv : ∀ a b : Fin 4, (swap a b).valid = true := by decide
  ext k
  rw [toPerm_apply (hv i j), apply_swap]

lemma toPerm_mul {p q : P4} (hp : p.valid = true) (hq : q.valid = true)
    (hpq : (p.mul q).valid = true) :
    (p.mul q).toPerm = p.toPerm * q.toPerm := by
  ext i
  rw [toPerm_apply hpq, apply_mul, Equiv.Perm.mul_apply, toPerm_apply hp, toPerm_apply hq]

lemma toPerm_inv {p : P4} (hp : p.valid = true) (hpi : p.inv.valid = true) :
    p.inv.toPerm = (p.toPerm)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  ext i
  have h1 : p.mul p.inv = id := of_decide_eq_true (Bool.and_elim_left hp)
  rw [Equiv.Perm.mul_apply, toPerm_apply hp, toPerm_apply hpi, ← apply_mul, h1, apply_id]
  rfl

lemma mul_left_cancel_valid {x y g : P4} (hx : x.valid = true) :
    x.mul y = g ↔ y = x.inv.mul g := by
  have hx1 : x.mul x.inv = id := of_decide_eq_true (Bool.and_elim_left hx)
  have hx2 : x.inv.mul x = id := of_decide_eq_true (Bool.and_elim_right hx)
  constructor
  · intro h
    apply ext; intro i
    calc y.apply i = id.apply (y.apply i) := (apply_id _).symm
      _ = (x.inv.mul x).apply (y.apply i) := by rw [hx2]
      _ = x.inv.apply ((x.mul y).apply i) := by rw [apply_mul, apply_mul]
      _ = x.inv.apply (g.apply i) := by rw [h]
      _ = (x.inv.mul g).apply i := (apply_mul _ _ _).symm
  · intro h
    apply ext; intro i
    calc (x.mul y).apply i = x.apply ((x.inv.mul g).apply i) := by rw [apply_mul, h]
      _ = (x.mul x.inv).apply (g.apply i) := by rw [apply_mul, apply_mul]
      _ = id.apply (g.apply i) := by rw [hx1]
      _ = g.apply i := apply_id _

def alt4 : List P4 := [
  ⟨0,1,2,3⟩, ⟨0,2,3,1⟩, ⟨0,3,1,2⟩, ⟨1,0,3,2⟩,
  ⟨1,2,0,3⟩, ⟨1,3,2,0⟩, ⟨2,0,1,3⟩, ⟨2,1,3,0⟩,
  ⟨2,3,0,1⟩, ⟨3,0,2,1⟩, ⟨3,1,0,2⟩, ⟨3,2,1,0⟩
]

def c4Fast (p : P4) : ℤ :=
  let k : ℕ :=
    (if p.a0 = 0 then 1 else 0) + (if p.a1 = 1 then 1 else 0) +
    (if p.a2 = 2 then 1 else 0) + (if p.a3 = 3 then 1 else 0)
  if k = 4 then 2
  else if k = 1 then -1
  else if k = 0 ∧ p.mul p = id then 2
  else 0

def mulList (L1 L2 : List (ℤ × P4)) : List (ℤ × P4) :=
  L1.flatMap fun x => L2.map fun y => (x.1 * y.1, x.2.mul y.2)

def negList (L : List (ℤ × P4)) : List (ℤ × P4) :=
  L.map fun x => (-x.1, x.2)

def T4 (a : Fin 4) : List (ℤ × P4) := [(1, swap 3 a)]

def A4L (a b : Fin 4) : List (ℤ × P4) :=
  [(1, swap 3 a), (1, swap 3 b), (-1, swap a b)]

def expr4 : List (ℤ × P4) :=
  [(4, id)] ++
  negList (mulList (T4 0) (A4L 1 2)) ++
  negList (mulList (A4L 1 2) (T4 0)) ++
  negList (mulList (A4L 0 1) (A4L 0 2)) ++
  negList (mulList (A4L 0 2) (A4L 0 1))

def coeff (L : List (ℤ × P4)) (g : P4) : ℤ :=
  (L.map fun x => if x.2 = g then x.1 else 0).sum

lemma alt4_nodup : alt4.Nodup := by decide
lemma alt4_valid_all : alt4.all (fun g => g.valid) = true := by decide
lemma expr4_mem_all : expr4.all (fun x => decide (x.2 ∈ alt4)) = true := by decide
lemma expr4_coeff_all : alt4.all (fun g => decide (coeff expr4 g = c4Fast g)) = true := by decide
lemma alt4_inv_all :
    alt4.all (fun g => decide (g.inv ∈ alt4 ∧ g.inv.inv = g ∧ c4Fast g.inv = c4Fast g)) = true := by
  decide
lemma alt4_mul_all :
    alt4.all (fun x => alt4.all (fun y => decide (x.mul y ∈ alt4))) = true := by decide
lemma c4_sq_all :
    alt4.all (fun g =>
      decide ((alt4.map fun x => c4Fast x * c4Fast (x.inv.mul g)).sum = 12 * c4Fast g)) = true := by
  decide

lemma alt4_valid {g : P4} (hg : g ∈ alt4) : g.valid = true :=
  List.all_eq_true.mp alt4_valid_all g hg

lemma expr4_mem {x : ℤ × P4} (hx : x ∈ expr4) : x.2 ∈ alt4 :=
  of_decide_eq_true (List.all_eq_true.mp expr4_mem_all x hx)

lemma expr4_coeff {g : P4} (hg : g ∈ alt4) : coeff expr4 g = c4Fast g :=
  of_decide_eq_true (List.all_eq_true.mp expr4_coeff_all g hg)

lemma alt4_inv {g : P4} (hg : g ∈ alt4) :
    g.inv ∈ alt4 ∧ g.inv.inv = g ∧ c4Fast g.inv = c4Fast g :=
  of_decide_eq_true (List.all_eq_true.mp alt4_inv_all g hg)

lemma alt4_mul {x y : P4} (hx : x ∈ alt4) (hy : y ∈ alt4) : x.mul y ∈ alt4 :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp alt4_mul_all x hx) y hy)

lemma c4_sq {g : P4} (hg : g ∈ alt4) :
    (alt4.map fun x => c4Fast x * c4Fast (x.inv.mul g)).sum = 12 * c4Fast g :=
  of_decide_eq_true (List.all_eq_true.mp c4_sq_all g hg)

section Matrix4

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def φ4 (ι : Fin 4 ↪ V) (p : P4) :
    Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
  permMat (Equiv.Perm.viaEmbeddingHom ι p.toPerm)

noncomputable def evalL4 (ι : Fin 4 ↪ V) (L : List (ℤ × P4)) :
    Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
  (L.map fun x => (x.1 : ℝ) • φ4 ι x.2).sum

lemma evalL4_append (ι : Fin 4 ↪ V) (L1 L2 : List (ℤ × P4)) :
    evalL4 ι (L1 ++ L2) = evalL4 ι L1 + evalL4 ι L2 := by
  simp [evalL4, List.map_append, List.sum_append]

lemma evalL4_negList (ι : Fin 4 ↪ V) (L : List (ℤ × P4)) :
    evalL4 ι (negList L) = - evalL4 ι L := by
  induction L with
  | nil => simp [evalL4, negList]
  | cons x xs ih =>
    simp only [evalL4, negList, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    rw [neg_smul, neg_add]

lemma evalL4_mulList (ι : Fin 4 ↪ V) (L1 L2 : List (ℤ × P4))
    (h1 : ∀ x ∈ L1, x.2.valid = true)
    (h2 : ∀ y ∈ L2, y.2.valid = true)
    (h12 : ∀ x ∈ L1, ∀ y ∈ L2, (x.2.mul y.2).valid = true) :
    evalL4 ι (mulList L1 L2) = evalL4 ι L1 * evalL4 ι L2 := by
  induction L1 with
  | nil => simp [evalL4, mulList]
  | cons x xs ih =>
    have hx : x.2.valid = true := h1 x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z.2.valid = true := fun z hz => h1 z (List.mem_cons_of_mem _ hz)
    have hxs12 : ∀ z ∈ xs, ∀ y ∈ L2, (z.2.mul y.2).valid = true :=
      fun z hz y hy => h12 z (List.mem_cons_of_mem _ hz) y hy
    change evalL4 ι ((L2.map fun y => (x.1 * y.1, x.2.mul y.2)) ++ mulList xs L2) = _
    rw [evalL4_append, ih hxs hxs12]
    have hhead : evalL4 ι (L2.map fun y => (x.1 * y.1, x.2.mul y.2)) =
        ((x.1 : ℝ) • φ4 ι x.2) * evalL4 ι L2 := by
      have hx12 : ∀ y ∈ L2, (x.2.mul y.2).valid = true := fun y hy => h12 x List.mem_cons_self y hy
      clear ih hxs hxs12 h1 h12
      induction L2 with
      | nil => simp [evalL4]
      | cons y ys ihy =>
        have hy : y.2.valid = true := h2 y List.mem_cons_self
        have hxy : (x.2.mul y.2).valid = true := hx12 y List.mem_cons_self
        have hys : ∀ z ∈ ys, z.2.valid = true := fun z hz => h2 z (List.mem_cons_of_mem _ hz)
        have hxy_ys : ∀ z ∈ ys, (x.2.mul z.2).valid = true :=
          fun z hz => hx12 z (List.mem_cons_of_mem _ hz)
        simp only [evalL4, List.map_cons, List.sum_cons] at ihy ⊢
        rw [ihy hys hxy_ys, mul_add]
        congr 1
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        · push_cast; rfl
        · simp only [φ4, toPerm_mul hx hy hxy, map_mul, permMat_mul]
    rw [hhead]
    simp only [evalL4, List.map_cons, List.sum_cons, add_mul]

lemma evalL4_eq_sum_coeff (ι : Fin 4 ↪ V) (L : List (ℤ × P4)) (S : List P4)
    (hmem : ∀ x ∈ L, x.2 ∈ S) :
    evalL4 ι L = ∑ g ∈ S.toFinset, (coeff L g : ℝ) • φ4 ι g := by
  induction L with
  | nil =>
    simp [evalL4, coeff]
  | cons x xs ih =>
    have hx : x.2 ∈ S := hmem x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z.2 ∈ S := fun z hz => hmem z (List.mem_cons_of_mem _ hz)
    simp only [evalL4, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih hxs]
    have hcoeff : ∀ g, coeff (x :: xs) g = (if x.2 = g then x.1 else 0) + coeff xs g := by
      intro g; simp [coeff]
    simp_rw [hcoeff, Int.cast_add, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single x.2]
    · simp
    · intro g _ hgx
      simp [Ne.symm hgx]
    · intro hnot
      exact absurd (List.mem_toFinset.mpr hx) hnot

lemma evalL4_T4 (ι : Fin 4 ↪ V) (a : Fin 4) :
    evalL4 ι (T4 a) = swapMat (ι 3) (ι a) := by
  simp [evalL4, T4, φ4, toPerm_swap, viaEmbedding_swap, swapMat_eq_permMat]

lemma evalL4_A4L (ι : Fin 4 ↪ V) (a b : Fin 4) :
    evalL4 ι (A4L a b) = cesiA (ι 3) (ι a) (ι b) := by
  simp [evalL4, A4L, φ4, toPerm_swap, viaEmbedding_swap, swapMat_eq_permMat, cesiA, sub_eq_add_neg,
    add_assoc]

lemma evalL4_expr4 (ι : Fin 4 ↪ V) :
    evalL4 ι expr4 =
      (4 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
        (swapMat (ι 3) (ι 0) * cesiA (ι 3) (ι 1) (ι 2) +
         cesiA (ι 3) (ι 1) (ι 2) * swapMat (ι 3) (ι 0) +
         cesiA (ι 3) (ι 0) (ι 1) * cesiA (ι 3) (ι 0) (ι 2) +
         cesiA (ι 3) (ι 0) (ι 2) * cesiA (ι 3) (ι 0) (ι 1)) := by
  have hv_swap : ∀ a b : Fin 4, (swap a b).valid = true := by decide
  have hv_mul : ∀ a b c d : Fin 4, ((swap a b).mul (swap c d)).valid = true := by decide
  have hT : ∀ a, ∀ x ∈ T4 a, x.2.valid = true := by
    intro a x hx; simp [T4] at hx; rcases hx with rfl; exact hv_swap _ _
  have hA : ∀ a b, ∀ x ∈ A4L a b, x.2.valid = true := by
    intro a b x hx; simp [A4L] at hx; rcases hx with rfl | rfl | rfl <;> exact hv_swap _ _
  have hTA : ∀ a b c, ∀ x ∈ T4 a, ∀ y ∈ A4L b c, (x.2.mul y.2).valid = true := by
    intro a b c x hx y hy
    simp [T4] at hx; rcases hx with rfl
    simp [A4L] at hy; rcases hy with rfl | rfl | rfl <;> exact hv_mul _ _ _ _
  have hAT : ∀ a b c, ∀ x ∈ A4L a b, ∀ y ∈ T4 c, (x.2.mul y.2).valid = true := by
    intro a b c x hx y hy
    simp [A4L] at hx; simp [T4] at hy; rcases hy with rfl
    rcases hx with rfl | rfl | rfl <;> exact hv_mul _ _ _ _
  have hAA : ∀ a b c d, ∀ x ∈ A4L a b, ∀ y ∈ A4L c d, (x.2.mul y.2).valid = true := by
    intro a b c d x hx y hy
    simp [A4L] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> exact hv_mul _ _ _ _
  simp only [expr4]
  repeat rw [evalL4_append]
  simp only [evalL4_negList]
  rw [evalL4_mulList ι (T4 0) (A4L 1 2) (hT 0) (hA 1 2) (hTA 0 1 2)]
  rw [evalL4_mulList ι (A4L 1 2) (T4 0) (hA 1 2) (hT 0) (hAT 1 2 0)]
  rw [evalL4_mulList ι (A4L 0 1) (A4L 0 2) (hA 0 1) (hA 0 2) (hAA 0 1 0 2)]
  rw [evalL4_mulList ι (A4L 0 2) (A4L 0 1) (hA 0 2) (hA 0 1) (hAA 0 2 0 1)]
  rw [evalL4_T4, evalL4_A4L, evalL4_A4L, evalL4_A4L]
  have hid : evalL4 ι [(4, id)] = (4 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) := by
    simp [evalL4, φ4, toPerm_id, permMat_one]
  rw [hid]
  abel

lemma matA4_posSemidef (ι : Fin 4 ↪ V) :
    ((4 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
      (swapMat (ι 3) (ι 0) * cesiA (ι 3) (ι 1) (ι 2) +
       cesiA (ι 3) (ι 1) (ι 2) * swapMat (ι 3) (ι 0) +
       cesiA (ι 3) (ι 0) (ι 1) * cesiA (ι 3) (ι 0) (ι 2) +
       cesiA (ι 3) (ι 0) (ι 2) * cesiA (ι 3) (ι 0) (ι 1))).PosSemidef := by
  rw [← evalL4_expr4 ι]
  set M : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
    ∑ g ∈ alt4.toFinset, (c4Fast g : ℝ) • φ4 ι g
  have hM_eq : evalL4 ι expr4 = M := by
    rw [evalL4_eq_sum_coeff ι expr4 alt4 (fun x hx => expr4_mem hx)]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [expr4_coeff (List.mem_toFinset.mp hg)]
  rw [hM_eq]
  refine posSemidef_of_sq_eq_smul (c := (12 : ℝ)) (by norm_num) ?_ ?_
  · show Mᴴ = M
    have hM_conj : Mᴴ = ∑ g ∈ alt4.toFinset, (c4Fast g : ℝ) • (φ4 ι g)ᴴ := by
      simp only [M, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial]
    rw [hM_conj]
    have hterm : ∀ g ∈ alt4.toFinset, (c4Fast g : ℝ) • (φ4 ι g)ᴴ = (c4Fast g : ℝ) • φ4 ι g.inv := by
      intro g hg
      have hg' : g ∈ alt4 := List.mem_toFinset.mp hg
      have hgi : g.inv ∈ alt4 := (alt4_inv hg').1
      congr 1
      simp only [φ4, permMat_conjTranspose, ← map_inv, ← toPerm_inv (alt4_valid hg') (alt4_valid hgi)]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun g _ => g.inv) ?_ ?_ ?_ ?_
    · intro g hg
      exact List.mem_toFinset.mpr (alt4_inv (List.mem_toFinset.mp hg)).1
    · intro g₁ hg₁ g₂ hg₂ heq
      have h1 := (alt4_inv (List.mem_toFinset.mp hg₁)).2.1
      have h2 := (alt4_inv (List.mem_toFinset.mp hg₂)).2.1
      rw [← h1, ← h2, heq]
    · intro g hg
      have hgi := alt4_inv (List.mem_toFinset.mp hg)
      exact ⟨g.inv, List.mem_toFinset.mpr hgi.1, hgi.2.1⟩
    · intro g hg
      rw [(alt4_inv (List.mem_toFinset.mp hg)).2.2]
  · calc M * M
        = ∑ x ∈ alt4.toFinset, ∑ y ∈ alt4.toFinset,
            (((c4Fast x * c4Fast y : ℤ) : ℝ) • φ4 ι (x.mul y)) := by
          dsimp only [M]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
          have hx' := List.mem_toFinset.mp hx
          have hy' := List.mem_toFinset.mp hy
          have hxy' := alt4_mul hx' hy'
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          congr 1
          · push_cast; rfl
          · simp only [φ4, permMat_mul, ← map_mul,
              ← toPerm_mul (alt4_valid hx') (alt4_valid hy') (alt4_valid hxy')]
      _ = ∑ x ∈ alt4.toFinset, ∑ y ∈ alt4.toFinset, ∑ g ∈ alt4.toFinset,
            if x.mul y = g then (((c4Fast x * c4Fast y : ℤ) : ℝ) • φ4 ι g) else 0 := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
          have hxy : x.mul y ∈ alt4.toFinset :=
            List.mem_toFinset.mpr (alt4_mul (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy))
          rw [Finset.sum_eq_single (x.mul y)]
          · simp
          · intro g _ hg; simp [Ne.symm hg]
          · intro h; exact absurd hxy h
      _ = ∑ g ∈ alt4.toFinset,
            (∑ x ∈ alt4.toFinset, ∑ y ∈ alt4.toFinset,
              if x.mul y = g then ((c4Fast x * c4Fast y : ℤ) : ℝ) else 0) • φ4 ι g := by
          conv_lhs =>
            arg 2; ext x; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [Finset.sum_smul]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
      _ = ∑ g ∈ alt4.toFinset, ((12 * c4Fast g : ℤ) : ℝ) • φ4 ι g := by
          refine Finset.sum_congr rfl fun g hg => ?_
          congr 1
          have hg' := List.mem_toFinset.mp hg
          have hinner : ∀ x ∈ alt4.toFinset,
              (∑ y ∈ alt4.toFinset, if x.mul y = g then ((c4Fast x * c4Fast y : ℤ) : ℝ) else 0) =
                ((c4Fast x * c4Fast (x.inv.mul g) : ℤ) : ℝ) := by
            intro x hx
            have hx' := List.mem_toFinset.mp hx
            have hxi := (alt4_inv hx').1
            have hxig : x.inv.mul g ∈ alt4.toFinset :=
              List.mem_toFinset.mpr (alt4_mul hxi hg')
            rw [Finset.sum_eq_single (x.inv.mul g)]
            · have heq : x.mul (x.inv.mul g) = g :=
                (mul_left_cancel_valid (alt4_valid hx')).mpr rfl
              simp [heq]
            · intro y _ hy
              have hne : x.mul y ≠ g := fun h => hy ((mul_left_cancel_valid (alt4_valid hx')).mp h)
              simp [hne]
            · intro h; exact absurd hxig h
          rw [Finset.sum_congr rfl hinner]
          rw [← Int.cast_sum]
          congr 1
          rw [List.sum_toFinset _ alt4_nodup]
          exact c4_sq hg'
      _ = (12 : ℝ) • M := by
          simp only [M, Finset.smul_sum, smul_smul, Int.cast_mul, Int.cast_ofNat]

end Matrix4

end P4

end ConcreteS4

section ConcreteS5

structure P5 where
  a0 : Fin 5
  a1 : Fin 5
  a2 : Fin 5
  a3 : Fin 5
  a4 : Fin 5
  deriving DecidableEq

namespace P5

def apply (p : P5) : Fin 5 → Fin 5
  | 0 => p.a0
  | 1 => p.a1
  | 2 => p.a2
  | 3 => p.a3
  | 4 => p.a4

def ofFn (f : Fin 5 → Fin 5) : P5 := ⟨f 0, f 1, f 2, f 3, f 4⟩

def id : P5 := ⟨0, 1, 2, 3, 4⟩

def mul (p q : P5) : P5 :=
  ⟨p.apply q.a0, p.apply q.a1, p.apply q.a2, p.apply q.a3, p.apply q.a4⟩

def findPre (p : P5) (y : Fin 5) : Fin 5 :=
  if p.a0 = y then 0
  else if p.a1 = y then 1
  else if p.a2 = y then 2
  else if p.a3 = y then 3
  else 4

def inv (p : P5) : P5 :=
  ⟨findPre p 0, findPre p 1, findPre p 2, findPre p 3, findPre p 4⟩

def swap (i j : Fin 5) : P5 :=
  ofFn fun k => if k = i then j else if k = j then i else k

def valid (p : P5) : Bool :=
  decide (p.mul p.inv = id) && decide (p.inv.mul p = id)

lemma ext {p q : P5} (h : ∀ i, p.apply i = q.apply i) : p = q := by
  cases p; cases q
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [apply] at h0 h1 h2 h3 h4
  subst h0 h1 h2 h3 h4; rfl

lemma apply_mul (p q : P5) (i : Fin 5) : (p.mul q).apply i = p.apply (q.apply i) := by
  fin_cases i <;> rfl

lemma apply_id (i : Fin 5) : id.apply i = i := by
  fin_cases i <;> rfl

lemma apply_swap (i j k : Fin 5) : (swap i j).apply k = Equiv.swap i j k := by
  fin_cases k <;> simp [swap, ofFn, apply, Equiv.swap_apply_def]

def toPerm (p : P5) : Equiv.Perm (Fin 5) :=
  if h : p.valid = true then
    have h1 : p.mul p.inv = id := of_decide_eq_true (Bool.and_elim_left h)
    have h2 : p.inv.mul p = id := of_decide_eq_true (Bool.and_elim_right h)
    { toFun := p.apply
      invFun := p.inv.apply
      left_inv := fun i => by
        rw [← apply_mul, h2, apply_id]
      right_inv := fun i => by
        rw [← apply_mul, h1, apply_id] }
  else 1

lemma toPerm_apply {p : P5} (hp : p.valid = true) (i : Fin 5) :
    p.toPerm i = p.apply i := by
  simp [toPerm, hp]

lemma toPerm_id : id.toPerm = 1 := by
  ext i
  have h : id.valid = true := by decide
  rw [toPerm_apply h, apply_id]; rfl

lemma toPerm_swap (i j : Fin 5) : (swap i j).toPerm = Equiv.swap i j := by
  have hv : ∀ a b : Fin 5, (swap a b).valid = true := by decide
  ext k
  rw [toPerm_apply (hv i j), apply_swap]

lemma toPerm_mul {p q : P5} (hp : p.valid = true) (hq : q.valid = true)
    (hpq : (p.mul q).valid = true) :
    (p.mul q).toPerm = p.toPerm * q.toPerm := by
  ext i
  rw [toPerm_apply hpq, apply_mul, Equiv.Perm.mul_apply, toPerm_apply hp, toPerm_apply hq]

lemma toPerm_inv {p : P5} (hp : p.valid = true) (hpi : p.inv.valid = true) :
    p.inv.toPerm = (p.toPerm)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  ext i
  have h1 : p.mul p.inv = id := of_decide_eq_true (Bool.and_elim_left hp)
  rw [Equiv.Perm.mul_apply, toPerm_apply hp, toPerm_apply hpi, ← apply_mul, h1, apply_id]
  rfl

lemma mul_left_cancel_valid {x y g : P5} (hx : x.valid = true) :
    x.mul y = g ↔ y = x.inv.mul g := by
  have hx1 : x.mul x.inv = id := of_decide_eq_true (Bool.and_elim_left hx)
  have hx2 : x.inv.mul x = id := of_decide_eq_true (Bool.and_elim_right hx)
  constructor
  · intro h
    apply ext; intro i
    calc y.apply i = id.apply (y.apply i) := (apply_id _).symm
      _ = (x.inv.mul x).apply (y.apply i) := by rw [hx2]
      _ = x.inv.apply ((x.mul y).apply i) := by rw [apply_mul, apply_mul]
      _ = x.inv.apply (g.apply i) := by rw [h]
      _ = (x.inv.mul g).apply i := (apply_mul _ _ _).symm
  · intro h
    apply ext; intro i
    calc (x.mul y).apply i = x.apply ((x.inv.mul g).apply i) := by rw [apply_mul, h]
      _ = (x.mul x.inv).apply (g.apply i) := by rw [apply_mul, apply_mul]
      _ = id.apply (g.apply i) := by rw [hx1]
      _ = g.apply i := apply_id _

def alt5 : List P5 := [
  ⟨0,1,2,3,4⟩, ⟨0,1,3,4,2⟩, ⟨0,1,4,2,3⟩, ⟨0,2,1,4,3⟩, ⟨0,2,3,1,4⟩,
  ⟨0,2,4,3,1⟩, ⟨0,3,1,2,4⟩, ⟨0,3,2,4,1⟩, ⟨0,3,4,1,2⟩, ⟨0,4,1,3,2⟩,
  ⟨0,4,2,1,3⟩, ⟨0,4,3,2,1⟩, ⟨1,0,2,4,3⟩, ⟨1,0,3,2,4⟩, ⟨1,0,4,3,2⟩,
  ⟨1,2,0,3,4⟩, ⟨1,2,3,4,0⟩, ⟨1,2,4,0,3⟩, ⟨1,3,0,4,2⟩, ⟨1,3,2,0,4⟩,
  ⟨1,3,4,2,0⟩, ⟨1,4,0,2,3⟩, ⟨1,4,2,3,0⟩, ⟨1,4,3,0,2⟩, ⟨2,0,1,3,4⟩,
  ⟨2,0,3,4,1⟩, ⟨2,0,4,1,3⟩, ⟨2,1,0,4,3⟩, ⟨2,1,3,0,4⟩, ⟨2,1,4,3,0⟩,
  ⟨2,3,0,1,4⟩, ⟨2,3,1,4,0⟩, ⟨2,3,4,0,1⟩, ⟨2,4,0,3,1⟩, ⟨2,4,1,0,3⟩,
  ⟨2,4,3,1,0⟩, ⟨3,0,1,4,2⟩, ⟨3,0,2,1,4⟩, ⟨3,0,4,2,1⟩, ⟨3,1,0,2,4⟩,
  ⟨3,1,2,4,0⟩, ⟨3,1,4,0,2⟩, ⟨3,2,0,4,1⟩, ⟨3,2,1,0,4⟩, ⟨3,2,4,1,0⟩,
  ⟨3,4,0,1,2⟩, ⟨3,4,1,2,0⟩, ⟨3,4,2,0,1⟩, ⟨4,0,1,2,3⟩, ⟨4,0,2,3,1⟩,
  ⟨4,0,3,1,2⟩, ⟨4,1,0,3,2⟩, ⟨4,1,2,0,3⟩, ⟨4,1,3,2,0⟩, ⟨4,2,0,1,3⟩,
  ⟨4,2,1,3,0⟩, ⟨4,2,3,0,1⟩, ⟨4,3,0,2,1⟩, ⟨4,3,1,0,2⟩, ⟨4,3,2,1,0⟩
]

def supp5 : List P5 := [
  ⟨0,1,2,3,4⟩, ⟨0,1,3,4,2⟩, ⟨0,1,4,2,3⟩, ⟨0,2,1,4,3⟩, ⟨0,2,4,3,1⟩,
  ⟨0,3,2,4,1⟩, ⟨0,3,4,1,2⟩, ⟨0,4,1,3,2⟩, ⟨0,4,2,1,3⟩, ⟨0,4,3,2,1⟩,
  ⟨1,0,2,4,3⟩, ⟨1,0,3,2,4⟩, ⟨1,0,4,3,2⟩, ⟨1,4,2,3,0⟩, ⟨2,1,0,4,3⟩,
  ⟨2,1,4,3,0⟩, ⟨2,3,0,1,4⟩, ⟨2,4,0,3,1⟩, ⟨3,1,2,4,0⟩, ⟨3,1,4,0,2⟩,
  ⟨3,2,1,0,4⟩, ⟨3,4,2,0,1⟩, ⟨4,0,2,3,1⟩, ⟨4,1,0,3,2⟩, ⟨4,1,2,0,3⟩,
  ⟨4,1,3,2,0⟩, ⟨4,2,1,3,0⟩, ⟨4,3,2,1,0⟩
]

def c5Fast (p : P5) : ℤ :=
  let k : ℕ :=
    (if p.a0 = 0 then 1 else 0) + (if p.a1 = 1 then 1 else 0) +
    (if p.a2 = 2 then 1 else 0) + (if p.a3 = 3 then 1 else 0) +
    (if p.a4 = 4 then 1 else 0)
  if k = 5 then 3
  else if k = 2 then (if p.a4 = 4 then 0 else -1)
  else if k = 1 ∧ p.mul p = id then (if p.a4 = 4 then -1 else 1)
  else 0

def mulList (L1 L2 : List (ℤ × P5)) : List (ℤ × P5) :=
  L1.flatMap fun x => L2.map fun y => (x.1 * y.1, x.2.mul y.2)

def negList (L : List (ℤ × P5)) : List (ℤ × P5) :=
  L.map fun x => (-x.1, x.2)

def A5L (a b : Fin 5) : List (ℤ × P5) :=
  [(1, swap 4 a), (1, swap 4 b), (-1, swap a b)]

def expr5 : List (ℤ × P5) :=
  [(6, id)] ++
  negList (mulList (A5L 0 1) (A5L 2 3)) ++
  negList (mulList (A5L 2 3) (A5L 0 1)) ++
  negList (mulList (A5L 0 2) (A5L 1 3)) ++
  negList (mulList (A5L 1 3) (A5L 0 2)) ++
  negList (mulList (A5L 0 3) (A5L 1 2)) ++
  negList (mulList (A5L 1 2) (A5L 0 3))

def coeff (L : List (ℤ × P5)) (g : P5) : ℤ :=
  (L.map fun x => if x.2 = g then x.1 else 0).sum

lemma alt5_nodup : alt5.Nodup := by decide
lemma supp5_nodup : supp5.Nodup := by decide
lemma alt5_valid_all : alt5.all (fun g => g.valid) = true := by decide
lemma expr5_mem_all : expr5.all (fun x => decide (x.2 ∈ alt5)) = true := by decide
lemma expr5_coeff_all : alt5.all (fun g => decide (coeff expr5 g = 2 * c5Fast g)) = true := by decide
lemma supp5_sub_all : supp5.all (fun g => decide (g ∈ alt5)) = true := by decide
lemma alt5_zero_outside_supp5_all :
    alt5.all (fun g => decide (c5Fast g = 0 ∨ g ∈ supp5)) = true := by decide
lemma supp5_inv_all :
    supp5.all (fun g => decide (g.inv ∈ supp5 ∧ g.inv.inv = g ∧ c5Fast g.inv = c5Fast g)) = true := by
  decide
lemma supp5_mul_all :
    supp5.all (fun x => supp5.all (fun y => decide (x.mul y ∈ alt5))) = true := by decide
lemma supp5_closed_all :
    supp5.all (fun x => alt5.all (fun g =>
      decide (c5Fast (x.inv.mul g) = 0 ∨ x.inv.mul g ∈ supp5))) = true := by decide
lemma c5_sq_all :
    alt5.all (fun g =>
      decide ((supp5.map fun x => c5Fast x * c5Fast (x.inv.mul g)).sum = 12 * c5Fast g)) = true := by
  decide

lemma alt5_valid {g : P5} (hg : g ∈ alt5) : g.valid = true :=
  List.all_eq_true.mp alt5_valid_all g hg

lemma expr5_mem {x : ℤ × P5} (hx : x ∈ expr5) : x.2 ∈ alt5 :=
  of_decide_eq_true (List.all_eq_true.mp expr5_mem_all x hx)

lemma expr5_coeff {g : P5} (hg : g ∈ alt5) : coeff expr5 g = 2 * c5Fast g :=
  of_decide_eq_true (List.all_eq_true.mp expr5_coeff_all g hg)

lemma supp5_sub {g : P5} (hg : g ∈ supp5) : g ∈ alt5 :=
  of_decide_eq_true (List.all_eq_true.mp supp5_sub_all g hg)

lemma alt5_zero_outside_supp5 {g : P5} (hg : g ∈ alt5) : c5Fast g = 0 ∨ g ∈ supp5 :=
  of_decide_eq_true (List.all_eq_true.mp alt5_zero_outside_supp5_all g hg)

lemma supp5_inv {g : P5} (hg : g ∈ supp5) :
    g.inv ∈ supp5 ∧ g.inv.inv = g ∧ c5Fast g.inv = c5Fast g :=
  of_decide_eq_true (List.all_eq_true.mp supp5_inv_all g hg)

lemma supp5_mul {x y : P5} (hx : x ∈ supp5) (hy : y ∈ supp5) : x.mul y ∈ alt5 :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp supp5_mul_all x hx) y hy)

lemma supp5_closed {x g : P5} (hx : x ∈ supp5) (hg : g ∈ alt5) :
    c5Fast (x.inv.mul g) = 0 ∨ x.inv.mul g ∈ supp5 :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp supp5_closed_all x hx) g hg)

lemma c5_sq {g : P5} (hg : g ∈ alt5) :
    (supp5.map fun x => c5Fast x * c5Fast (x.inv.mul g)).sum = 12 * c5Fast g :=
  of_decide_eq_true (List.all_eq_true.mp c5_sq_all g hg)

section Matrix5

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def φ5 (ι : Fin 5 ↪ V) (p : P5) :
    Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
  permMat (Equiv.Perm.viaEmbeddingHom ι p.toPerm)

noncomputable def evalL5 (ι : Fin 5 ↪ V) (L : List (ℤ × P5)) :
    Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
  (L.map fun x => (x.1 : ℝ) • φ5 ι x.2).sum

lemma evalL5_append (ι : Fin 5 ↪ V) (L1 L2 : List (ℤ × P5)) :
    evalL5 ι (L1 ++ L2) = evalL5 ι L1 + evalL5 ι L2 := by
  simp [evalL5, List.map_append, List.sum_append]

lemma evalL5_negList (ι : Fin 5 ↪ V) (L : List (ℤ × P5)) :
    evalL5 ι (negList L) = - evalL5 ι L := by
  induction L with
  | nil => simp [evalL5, negList]
  | cons x xs ih =>
    simp only [evalL5, negList, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    rw [neg_smul, neg_add]

lemma evalL5_mulList (ι : Fin 5 ↪ V) (L1 L2 : List (ℤ × P5))
    (h1 : ∀ x ∈ L1, x.2.valid = true)
    (h2 : ∀ y ∈ L2, y.2.valid = true)
    (h12 : ∀ x ∈ L1, ∀ y ∈ L2, (x.2.mul y.2).valid = true) :
    evalL5 ι (mulList L1 L2) = evalL5 ι L1 * evalL5 ι L2 := by
  induction L1 with
  | nil => simp [evalL5, mulList]
  | cons x xs ih =>
    have hx : x.2.valid = true := h1 x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z.2.valid = true := fun z hz => h1 z (List.mem_cons_of_mem _ hz)
    have hxs12 : ∀ z ∈ xs, ∀ y ∈ L2, (z.2.mul y.2).valid = true :=
      fun z hz y hy => h12 z (List.mem_cons_of_mem _ hz) y hy
    change evalL5 ι ((L2.map fun y => (x.1 * y.1, x.2.mul y.2)) ++ mulList xs L2) = _
    rw [evalL5_append, ih hxs hxs12]
    have hhead : evalL5 ι (L2.map fun y => (x.1 * y.1, x.2.mul y.2)) =
        ((x.1 : ℝ) • φ5 ι x.2) * evalL5 ι L2 := by
      have hx12 : ∀ y ∈ L2, (x.2.mul y.2).valid = true := fun y hy => h12 x List.mem_cons_self y hy
      clear ih hxs hxs12 h1 h12
      induction L2 with
      | nil => simp [evalL5]
      | cons y ys ihy =>
        have hy : y.2.valid = true := h2 y List.mem_cons_self
        have hxy : (x.2.mul y.2).valid = true := hx12 y List.mem_cons_self
        have hys : ∀ z ∈ ys, z.2.valid = true := fun z hz => h2 z (List.mem_cons_of_mem _ hz)
        have hxy_ys : ∀ z ∈ ys, (x.2.mul z.2).valid = true :=
          fun z hz => hx12 z (List.mem_cons_of_mem _ hz)
        simp only [evalL5, List.map_cons, List.sum_cons] at ihy ⊢
        rw [ihy hys hxy_ys, mul_add]
        congr 1
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        · push_cast; rfl
        · simp only [φ5, toPerm_mul hx hy hxy, map_mul, permMat_mul]
    rw [hhead]
    simp only [evalL5, List.map_cons, List.sum_cons, add_mul]

lemma evalL5_eq_sum_coeff (ι : Fin 5 ↪ V) (L : List (ℤ × P5)) (S : List P5)
    (hmem : ∀ x ∈ L, x.2 ∈ S) :
    evalL5 ι L = ∑ g ∈ S.toFinset, (coeff L g : ℝ) • φ5 ι g := by
  induction L with
  | nil =>
    simp [evalL5, coeff]
  | cons x xs ih =>
    have hx : x.2 ∈ S := hmem x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z.2 ∈ S := fun z hz => hmem z (List.mem_cons_of_mem _ hz)
    simp only [evalL5, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih hxs]
    have hcoeff : ∀ g, coeff (x :: xs) g = (if x.2 = g then x.1 else 0) + coeff xs g := by
      intro g; simp [coeff]
    simp_rw [hcoeff, Int.cast_add, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single x.2]
    · simp
    · intro g _ hgx
      simp [Ne.symm hgx]
    · intro hnot
      exact absurd (List.mem_toFinset.mpr hx) hnot

lemma evalL5_A5L (ι : Fin 5 ↪ V) (a b : Fin 5) :
    evalL5 ι (A5L a b) = cesiA (ι 4) (ι a) (ι b) := by
  simp [evalL5, A5L, φ5, toPerm_swap, viaEmbedding_swap, swapMat_eq_permMat, cesiA, sub_eq_add_neg,
    add_assoc]

lemma evalL5_expr5 (ι : Fin 5 ↪ V) :
    evalL5 ι expr5 =
      (6 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
        (cesiA (ι 4) (ι 0) (ι 1) * cesiA (ι 4) (ι 2) (ι 3) +
         cesiA (ι 4) (ι 2) (ι 3) * cesiA (ι 4) (ι 0) (ι 1) +
         cesiA (ι 4) (ι 0) (ι 2) * cesiA (ι 4) (ι 1) (ι 3) +
         cesiA (ι 4) (ι 1) (ι 3) * cesiA (ι 4) (ι 0) (ι 2) +
         cesiA (ι 4) (ι 0) (ι 3) * cesiA (ι 4) (ι 1) (ι 2) +
         cesiA (ι 4) (ι 1) (ι 2) * cesiA (ι 4) (ι 0) (ι 3)) := by
  have hv_swap : ∀ a b : Fin 5, (swap a b).valid = true := by decide
  have hv_mul : ∀ a b c d : Fin 5, ((swap a b).mul (swap c d)).valid = true := by decide
  have hA : ∀ a b, ∀ x ∈ A5L a b, x.2.valid = true := by
    intro a b x hx; simp [A5L] at hx; rcases hx with rfl | rfl | rfl <;> exact hv_swap _ _
  have hAA : ∀ a b c d, ∀ x ∈ A5L a b, ∀ y ∈ A5L c d, (x.2.mul y.2).valid = true := by
    intro a b c d x hx y hy
    simp [A5L] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> exact hv_mul _ _ _ _
  simp only [expr5]
  repeat rw [evalL5_append]
  simp only [evalL5_negList]
  rw [evalL5_mulList ι (A5L 0 1) (A5L 2 3) (hA 0 1) (hA 2 3) (hAA 0 1 2 3)]
  rw [evalL5_mulList ι (A5L 2 3) (A5L 0 1) (hA 2 3) (hA 0 1) (hAA 2 3 0 1)]
  rw [evalL5_mulList ι (A5L 0 2) (A5L 1 3) (hA 0 2) (hA 1 3) (hAA 0 2 1 3)]
  rw [evalL5_mulList ι (A5L 1 3) (A5L 0 2) (hA 1 3) (hA 0 2) (hAA 1 3 0 2)]
  rw [evalL5_mulList ι (A5L 0 3) (A5L 1 2) (hA 0 3) (hA 1 2) (hAA 0 3 1 2)]
  rw [evalL5_mulList ι (A5L 1 2) (A5L 0 3) (hA 1 2) (hA 0 3) (hAA 1 2 0 3)]
  simp only [evalL5_A5L]
  have hid : evalL5 ι [(6, id)] = (6 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) := by
    simp [evalL5, φ5, toPerm_id, permMat_one]
  rw [hid]
  abel

lemma matA5_posSemidef (ι : Fin 5 ↪ V) :
    ((6 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
      (cesiA (ι 4) (ι 0) (ι 1) * cesiA (ι 4) (ι 2) (ι 3) +
       cesiA (ι 4) (ι 2) (ι 3) * cesiA (ι 4) (ι 0) (ι 1) +
       cesiA (ι 4) (ι 0) (ι 2) * cesiA (ι 4) (ι 1) (ι 3) +
       cesiA (ι 4) (ι 1) (ι 3) * cesiA (ι 4) (ι 0) (ι 2) +
       cesiA (ι 4) (ι 0) (ι 3) * cesiA (ι 4) (ι 1) (ι 2) +
       cesiA (ι 4) (ι 1) (ι 2) * cesiA (ι 4) (ι 0) (ι 3))).PosSemidef := by
  rw [← evalL5_expr5 ι]
  set M : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
    ∑ g ∈ supp5.toFinset, (c5Fast g : ℝ) • φ5 ι g
  have hM_alt : ∑ g ∈ alt5.toFinset, (c5Fast g : ℝ) • φ5 ι g = M := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro g hg
      exact List.mem_toFinset.mpr (supp5_sub (List.mem_toFinset.mp hg))
    · intro g hg hnot
      rcases alt5_zero_outside_supp5 (List.mem_toFinset.mp hg) with h0 | hmem
      · simp [h0]
      · exact absurd (List.mem_toFinset.mpr hmem) hnot
  have hM_eq : evalL5 ι expr5 = (2 : ℝ) • M := by
    rw [evalL5_eq_sum_coeff ι expr5 alt5 (fun x hx => expr5_mem hx)]
    rw [← hM_alt, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [expr5_coeff (List.mem_toFinset.mp hg), smul_smul]
    push_cast; rfl
  rw [hM_eq]
  refine Matrix.PosSemidef.smul ?_ (by norm_num : (0 : ℝ) ≤ 2)
  refine posSemidef_of_sq_eq_smul (c := (12 : ℝ)) (by norm_num) ?_ ?_
  · show Mᴴ = M
    have hM_conj : Mᴴ = ∑ g ∈ supp5.toFinset, (c5Fast g : ℝ) • (φ5 ι g)ᴴ := by
      simp only [M, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial]
    rw [hM_conj]
    have hterm : ∀ g ∈ supp5.toFinset, (c5Fast g : ℝ) • (φ5 ι g)ᴴ = (c5Fast g : ℝ) • φ5 ι g.inv := by
      intro g hg
      have hg' : g ∈ supp5 := List.mem_toFinset.mp hg
      have hgi : g.inv ∈ supp5 := (supp5_inv hg').1
      congr 1
      simp only [φ5, permMat_conjTranspose, ← map_inv,
        ← toPerm_inv (alt5_valid (supp5_sub hg')) (alt5_valid (supp5_sub hgi))]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun g _ => g.inv) ?_ ?_ ?_ ?_
    · intro g hg
      exact List.mem_toFinset.mpr (supp5_inv (List.mem_toFinset.mp hg)).1
    · intro g₁ hg₁ g₂ hg₂ heq
      have h1 := (supp5_inv (List.mem_toFinset.mp hg₁)).2.1
      have h2 := (supp5_inv (List.mem_toFinset.mp hg₂)).2.1
      rw [← h1, ← h2, heq]
    · intro g hg
      have hgi := supp5_inv (List.mem_toFinset.mp hg)
      exact ⟨g.inv, List.mem_toFinset.mpr hgi.1, hgi.2.1⟩
    · intro g hg
      rw [(supp5_inv (List.mem_toFinset.mp hg)).2.2]
  · calc M * M
        = ∑ x ∈ supp5.toFinset, ∑ y ∈ supp5.toFinset,
            (((c5Fast x * c5Fast y : ℤ) : ℝ) • φ5 ι (x.mul y)) := by
          dsimp only [M]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
          have hx' := List.mem_toFinset.mp hx
          have hy' := List.mem_toFinset.mp hy
          have hxy' := supp5_mul hx' hy'
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          congr 1
          · push_cast; rfl
          · simp only [φ5, permMat_mul, ← map_mul,
              ← toPerm_mul (alt5_valid (supp5_sub hx')) (alt5_valid (supp5_sub hy'))
                (alt5_valid hxy')]
      _ = ∑ x ∈ supp5.toFinset, ∑ y ∈ supp5.toFinset, ∑ g ∈ alt5.toFinset,
            if x.mul y = g then (((c5Fast x * c5Fast y : ℤ) : ℝ) • φ5 ι g) else 0 := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
          have hxy : x.mul y ∈ alt5.toFinset :=
            List.mem_toFinset.mpr (supp5_mul (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy))
          rw [Finset.sum_eq_single (x.mul y)]
          · simp
          · intro g _ hg; simp [Ne.symm hg]
          · intro h; exact absurd hxy h
      _ = ∑ g ∈ alt5.toFinset,
            (∑ x ∈ supp5.toFinset, ∑ y ∈ supp5.toFinset,
              if x.mul y = g then ((c5Fast x * c5Fast y : ℤ) : ℝ) else 0) • φ5 ι g := by
          conv_lhs =>
            arg 2; ext x; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [Finset.sum_smul]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
      _ = ∑ g ∈ alt5.toFinset, ((12 * c5Fast g : ℤ) : ℝ) • φ5 ι g := by
          refine Finset.sum_congr rfl fun g hg => ?_
          congr 1
          have hg' := List.mem_toFinset.mp hg
          have hinner : ∀ x ∈ supp5.toFinset,
              (∑ y ∈ supp5.toFinset, if x.mul y = g then ((c5Fast x * c5Fast y : ℤ) : ℝ) else 0) =
                ((c5Fast x * c5Fast (x.inv.mul g) : ℤ) : ℝ) := by
            intro x hx
            have hx' := List.mem_toFinset.mp hx
            have hx_val : x.valid = true := alt5_valid (supp5_sub hx')
            by_cases hmem : x.inv.mul g ∈ supp5.toFinset
            · rw [Finset.sum_eq_single (x.inv.mul g)]
              · have heq : x.mul (x.inv.mul g) = g :=
                  (mul_left_cancel_valid hx_val).mpr rfl
                simp [heq]
              · intro y _ hy
                have hne : x.mul y ≠ g := fun h => hy ((mul_left_cancel_valid hx_val).mp h)
                simp [hne]
              · intro h; exact absurd hmem h
            · have h0 : c5Fast (x.inv.mul g) = 0 := by
                rcases supp5_closed hx' hg' with h0 | hIn
                · exact h0
                · exact absurd (List.mem_toFinset.mpr hIn) hmem
              have hsum0 :
                  (∑ y ∈ supp5.toFinset,
                    if x.mul y = g then ((c5Fast x * c5Fast y : ℤ) : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun y hy => ?_
                have hne : x.mul y ≠ g := by
                  intro heq
                  have hy_eq : y = x.inv.mul g := (mul_left_cancel_valid hx_val).mp heq
                  exact hmem (hy_eq ▸ hy)
                simp [hne]
              rw [hsum0, h0]
              simp
          rw [Finset.sum_congr rfl hinner]
          rw [← Int.cast_sum]
          congr 1
          rw [List.sum_toFinset _ supp5_nodup]
          exact c5_sq hg'
      _ = (12 : ℝ) • ∑ g ∈ alt5.toFinset, (c5Fast g : ℝ) • φ5 ι g := by
          simp only [Finset.smul_sum, smul_smul, Int.cast_mul, Int.cast_ofNat]
      _ = (12 : ℝ) • M := by rw [hM_alt]

end Matrix5

end P5

end ConcreteS5

/-! ## Section 3: Cesi's Quartic Identity and Weighted Octopus Inequality -/

section WeightedOctopus

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma swap_mul_swap_eq_left {v i j : V} (hi : i ≠ v) (hj : j ≠ v) (hij : i ≠ j) :
    Equiv.swap v i * Equiv.swap v j = Equiv.swap i j * Equiv.swap v i := by
  ext y
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all [Ne.symm]

omit [Fintype V] in
private lemma swap_mul_swap_eq_right {v i j : V} (hi : i ≠ v) (hj : j ≠ v) (hij : i ≠ j) :
    Equiv.swap v j * Equiv.swap v i = Equiv.swap v i * Equiv.swap i j := by
  ext y
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all [Ne.symm]

private lemma swapMat_mul_cesiA_add {v i j : V} (hi : i ≠ v) (hj : j ≠ v) (hij : i ≠ j) :
    swapMat v i * cesiA v i j + cesiA v i j * swapMat v i =
      (2 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) := by
  unfold cesiA
  have h1 : swapMat i j * swapMat v i = swapMat v i * swapMat v j := by
    simp only [swapMat_eq_permMat, permMat_mul, swap_mul_swap_eq_left hi hj hij]
  have h2 : swapMat v i * swapMat i j = swapMat v j * swapMat v i := by
    simp only [swapMat_eq_permMat, permMat_mul, swap_mul_swap_eq_right hi hj hij]
  simp only [mul_add, mul_sub, add_mul, sub_mul, swapMat_mul_self, h1, h2]
  module

private lemma cesiA_mul_self {v i j : V} (hi : i ≠ v) (hj : j ≠ v) (hij : i ≠ j) :
    cesiA v i j * cesiA v i j =
      (3 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
        swapMat v i * swapMat v j - swapMat v j * swapMat v i := by
  unfold cesiA
  have h1 : swapMat i j * swapMat v i = swapMat v i * swapMat v j := by
    simp only [swapMat_eq_permMat, permMat_mul, swap_mul_swap_eq_left hi hj hij]
  have h2 : swapMat v i * swapMat i j = swapMat v j * swapMat v i := by
    simp only [swapMat_eq_permMat, permMat_mul, swap_mul_swap_eq_right hi hj hij]
  have h3 : swapMat i j * swapMat v j = swapMat v j * swapMat v i := by
    rw [swapMat_comm i j]
    simp only [swapMat_eq_permMat, permMat_mul, swap_mul_swap_eq_left hj hi hij.symm]
  have h4 : swapMat v j * swapMat i j = swapMat v i * swapMat v j := by
    rw [swapMat_comm i j]
    simp only [swapMat_eq_permMat, permMat_mul, swap_mul_swap_eq_right hj hi hij.symm]
  simp only [mul_add, mul_sub, add_mul, sub_mul, swapMat_mul_self, h1, h2, h3, h4]
  module

private def emb4 (i j k v : V) (hi : i ≠ v) (hj : j ≠ v) (hk : k ≠ v)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 4 ↪ V :=
  ⟨fun
    | 0 => i
    | 1 => j
    | 2 => k
    | 3 => v, by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp only at h ⊢ <;>
      first | rfl | exact absurd h hi | exact absurd h hi.symm |
        exact absurd h hj | exact absurd h hj.symm |
        exact absurd h hk | exact absurd h hk.symm |
        exact absurd h hij | exact absurd h hij.symm |
        exact absurd h hik | exact absurd h hik.symm |
        exact absurd h hjk | exact absurd h hjk.symm⟩

private def emb5 (i j k l v : V)
    (hi : i ≠ v) (hj : j ≠ v) (hk : k ≠ v) (hl : l ≠ v)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : Fin 5 ↪ V :=
  ⟨fun
    | 0 => i
    | 1 => j
    | 2 => k
    | 3 => l
    | 4 => v, by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp only at h ⊢ <;>
      first | rfl | exact absurd h hi | exact absurd h hi.symm |
        exact absurd h hj | exact absurd h hj.symm |
        exact absurd h hk | exact absurd h hk.symm |
        exact absurd h hl | exact absurd h hl.symm |
        exact absurd h hij | exact absurd h hij.symm |
        exact absurd h hik | exact absurd h hik.symm |
        exact absurd h hil | exact absurd h hil.symm |
        exact absurd h hjk | exact absurd h hjk.symm |
        exact absurd h hjl | exact absurd h hjl.symm |
        exact absurd h hkl | exact absurd h hkl.symm⟩

private lemma termA4_posSemidef {i j k v : V}
    (hi : i ≠ v) (hj : j ≠ v) (hk : k ≠ v)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((4 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
      (swapMat v i * cesiA v j k + cesiA v j k * swapMat v i +
       cesiA v i j * cesiA v i k + cesiA v i k * cesiA v i j)).PosSemidef :=
  P4.matA4_posSemidef (emb4 i j k v hi hj hk hij hik hjk)

private lemma termA5_posSemidef {i j k l v : V}
    (hi : i ≠ v) (hj : j ≠ v) (hk : k ≠ v) (hl : l ≠ v)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ((6 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
      (cesiA v i j * cesiA v k l + cesiA v k l * cesiA v i j +
       cesiA v i k * cesiA v j l + cesiA v j l * cesiA v i k +
       cesiA v i l * cesiA v j k + cesiA v j k * cesiA v i l)).PosSemidef :=
  P5.matA5_posSemidef (emb5 i j k l v hi hj hk hl hij hik hil hjk hjl hkl)

/-! Nested `erase` summation helper lemmas. -/

section EraseSums

omit [Fintype V]

private lemma sum_erase_eq_sum_ite {M : Type*} [AddCommMonoid M]
    (U : Finset V) (a : V) (f : V → M) :
    ∑ b ∈ U.erase a, f b = ∑ b ∈ U, if b ≠ a then f b else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext b
  simp [Finset.mem_erase, and_comm]

private lemma sum_erase_comm2 {M : Type*} [AddCommMonoid M]
    (U : Finset V) (f : V → V → M) :
    ∑ i ∈ U, ∑ j ∈ U.erase i, f i j = ∑ i ∈ U, ∑ j ∈ U.erase i, f j i := by
  simp_rw [sum_erase_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma sum_erase_comm3_12 {M : Type*} [AddCommMonoid M]
    (U : Finset V) (f : V → V → V → M) :
    ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, f i j k =
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, f j i k := by
  rw [sum_erase_comm2 U (fun i j => ∑ k ∈ (U.erase i).erase j, f i j k)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.erase_right_comm]

private lemma sum_erase_comm3_23 {M : Type*} [AddCommMonoid M]
    (U : Finset V) (f : V → V → V → M) :
    ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, f i j k =
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, f i k j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_erase_comm2 (U.erase i) (fun j k => f i j k)

private lemma sum_erase_swap12 {M : Type*} [AddCommMonoid M]
    (U : Finset V) (f : V → V → V → V → M) :
    ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
      ∑ l ∈ ((U.erase i).erase j).erase k, f i j k l =
    ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
      ∑ l ∈ ((U.erase i).erase j).erase k, f j i k l := by
  rw [sum_erase_comm2 U (fun i j => ∑ k ∈ (U.erase i).erase j,
    ∑ l ∈ ((U.erase i).erase j).erase k, f i j k l)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.erase_right_comm]

private lemma sum_erase_swap23 {M : Type*} [AddCommMonoid M]
    (U : Finset V) (f : V → V → V → V → M) :
    ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
      ∑ l ∈ ((U.erase i).erase j).erase k, f i j k l =
    ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
      ∑ l ∈ ((U.erase i).erase j).erase k, f i k j l := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_erase_comm3_12 (U.erase i) (fun j k l => f i j k l)

private lemma sum_erase_swap34 {M : Type*} [AddCommMonoid M]
    (U : Finset V) (f : V → V → V → V → M) :
    ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
      ∑ l ∈ ((U.erase i).erase j).erase k, f i j k l =
    ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
      ∑ l ∈ ((U.erase i).erase j).erase k, f i j l k := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact sum_erase_comm2 ((U.erase i).erase j) (fun k l => f i j k l)

private lemma sum_pair_split {M : Type*} [AddCommMonoid M]
    (U : Finset V) (f : V → V → M) :
    ∑ i ∈ U, ∑ j ∈ U, f i j =
      ∑ i ∈ U, f i i + ∑ i ∈ U, ∑ j ∈ U.erase i, f i j := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (Finset.add_sum_erase U (f i) hi).symm

private lemma sum_single_pair_split {M : Type*} [AddCommMonoid M]
    (U : Finset V) (f : V → V → V → M) :
    ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U.erase j, f i j k =
      ∑ j ∈ U, ∑ k ∈ U.erase j, f j j k +
      ∑ j ∈ U, ∑ k ∈ U.erase j, f k j k +
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, f i j k := by
  rw [Finset.sum_comm]
  have h1 : ∀ j ∈ U, ∑ i ∈ U, ∑ k ∈ U.erase j, f i j k =
      ∑ k ∈ U.erase j, f j j k + ∑ k ∈ U.erase j, f k j k +
      ∑ k ∈ U.erase j, ∑ i ∈ (U.erase j).erase k, f i j k := by
    intro j hj
    rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkU : k ∈ U := Finset.mem_of_mem_erase hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hk_er : k ∈ U.erase j := Finset.mem_erase.mpr ⟨hkj, hkU⟩
    rw [← Finset.add_sum_erase U (fun i => f i j k) hj]
    rw [← Finset.add_sum_erase (U.erase j) (fun i => f i j k) hk_er]
    abel
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  calc ∑ j ∈ U, ∑ k ∈ U.erase j, ∑ i ∈ (U.erase j).erase k, f i j k
      = ∑ j ∈ U, ∑ i ∈ U.erase j, ∑ k ∈ (U.erase j).erase i, f i j k :=
        sum_erase_comm3_23 U (fun j k i => f i j k)
    _ = ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, f i j k :=
        sum_erase_comm3_12 U (fun j i k => f i j k)

private lemma sum_pair_pair_split {M : Type*} [AddCommMonoid M]
    (U : Finset V) (f : V → V → V → V → M) :
    ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ U, ∑ l ∈ U.erase k, f i j k l =
      ∑ i ∈ U, ∑ j ∈ U.erase i, (f i j i j + f i j j i) +
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (f i j i k + f i j j k + f i j k i + f i j k j) +
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ∑ l ∈ ((U.erase i).erase j).erase k, f i j k l := by
  have hinner : ∀ i ∈ U, ∀ j ∈ U.erase i,
      ∑ k ∈ U, ∑ l ∈ U.erase k, f i j k l =
        (f i j i j + f i j j i) +
        ∑ k ∈ (U.erase i).erase j, (f i j i k + f i j j k + f i j k i + f i j k j) +
        ∑ k ∈ (U.erase i).erase j, ∑ l ∈ ((U.erase i).erase j).erase k, f i j k l := by
    intro i hi j hj
    have hjU : j ∈ U := Finset.mem_of_mem_erase hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hi_erj : i ∈ U.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
    rw [← Finset.add_sum_erase U (fun k => ∑ l ∈ U.erase k, f i j k l) hi]
    rw [← Finset.add_sum_erase (U.erase i) (fun k => ∑ l ∈ U.erase k, f i j k l) hj]
    rw [← Finset.add_sum_erase (U.erase i) (fun l => f i j i l) hj]
    rw [← Finset.add_sum_erase (U.erase j) (fun l => f i j j l) hi_erj]
    have hcomm : (U.erase j).erase i = (U.erase i).erase j := Finset.erase_right_comm
    rw [hcomm]
    have hthird :
        ∑ k ∈ (U.erase i).erase j, ∑ l ∈ U.erase k, f i j k l =
          ∑ k ∈ (U.erase i).erase j, (f i j k i + f i j k j) +
          ∑ k ∈ (U.erase i).erase j, ∑ l ∈ ((U.erase i).erase j).erase k, f i j k l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      have hi_erk : i ∈ U.erase k := Finset.mem_erase.mpr ⟨hki.symm, hi⟩
      have hj_erki : j ∈ (U.erase k).erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_erase.mpr ⟨hkj.symm, hjU⟩⟩
      rw [← Finset.add_sum_erase (U.erase k) (fun l => f i j k l) hi_erk]
      rw [← Finset.add_sum_erase ((U.erase k).erase i) (fun l => f i j k l) hj_erki]
      have her3 : ((U.erase k).erase i).erase j = ((U.erase i).erase j).erase k := by
        ext x; simp only [Finset.mem_erase]; tauto
      rw [her3, add_assoc]
    rw [hthird]
    simp only [Finset.sum_add_distrib]
    abel
  calc ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ U, ∑ l ∈ U.erase k, f i j k l
      = ∑ i ∈ U, ∑ j ∈ U.erase i,
          ((f i j i j + f i j j i) +
           ∑ k ∈ (U.erase i).erase j, (f i j i k + f i j j k + f i j k i + f i j k j) +
           ∑ k ∈ (U.erase i).erase j, ∑ l ∈ ((U.erase i).erase j).erase k, f i j k l) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hinner i hi j hj
    _ = _ := by
        simp only [Finset.sum_add_distrib]

private lemma Iw_sq_expansion (U : Finset V) (x : V → ℝ) :
    (∑ i ∈ U, x i ^ 2 + (1 / 2 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, x i * x j) ^ 2 =
      ∑ i ∈ U, x i ^ 4 +
      (3 / 2 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 +
      2 * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 3 * x j +
      2 * ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k +
      (1 / 4 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ∑ l ∈ ((U.erase i).erase j).erase k, x i * x j * x k * x l := by
  set S2 := ∑ i ∈ U, x i ^ 2
  set Sp := ∑ i ∈ U, ∑ j ∈ U.erase i, x i * x j
  have hS2_sq : S2 ^ 2 = ∑ i ∈ U, x i ^ 4 + ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 := by
    dsimp only [S2]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [sum_pair_split U (fun i j => x i ^ 2 * x j ^ 2)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hS2_Sp : S2 * Sp =
      2 * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 3 * x j +
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k := by
    have hmul : S2 * Sp = ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U.erase j, x i ^ 2 * (x j * x k) := by
      dsimp only [S2, Sp]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    rw [hmul, sum_single_pair_split U (fun i j k => x i ^ 2 * (x j * x k))]
    have h1 : ∑ j ∈ U, ∑ k ∈ U.erase j, x j ^ 2 * (x j * x k) =
        ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 3 * x j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j ∈ U, ∑ k ∈ U.erase j, x k ^ 2 * (x j * x k) =
        ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 3 * x j := by
      rw [sum_erase_comm2 U (fun j k => x k ^ 2 * (x j * x k))]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * (x j * x k) =
        ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2, h3]; ring
  have hSp_sq : Sp ^ 2 =
      2 * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 +
      4 * ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k +
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ∑ l ∈ ((U.erase i).erase j).erase k, x i * x j * x k * x l := by
    rw [sq]
    have hmul : Sp * Sp =
        ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ U, ∑ l ∈ U.erase k, (x i * x j) * (x k * x l) := by
      dsimp only [Sp]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    rw [hmul, sum_pair_pair_split]
    have ha : ∑ i ∈ U, ∑ j ∈ U.erase i, ((x i * x j) * (x i * x j) + (x i * x j) * (x j * x i)) =
        2 * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hb : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ((x i * x j) * (x i * x k) + (x i * x j) * (x j * x k) +
         (x i * x j) * (x k * x i) + (x i * x j) * (x k * x j)) =
        4 * ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k := by
      have h1 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, (x i * x j) * (x i * x k) =
          ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      have h2 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, (x i * x j) * (x j * x k) =
          ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k := by
        rw [sum_erase_comm3_12]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      have h3 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, (x i * x j) * (x k * x i) =
          ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      have h4 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, (x i * x j) * (x k * x j) =
          ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k := by
        rw [sum_erase_comm3_12]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      simp only [Finset.sum_add_distrib]
      rw [h1, h2, h3, h4]; ring
    have hc : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ∑ l ∈ ((U.erase i).erase j).erase k, (x i * x j) * (x k * x l) =
        ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ∑ l ∈ ((U.erase i).erase j).erase k, x i * x j * x k * x l :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [ha, hb, hc]
  calc (S2 + (1 / 2 : ℝ) * Sp) ^ 2
      = S2 ^ 2 + S2 * Sp + (1 / 4 : ℝ) * Sp ^ 2 := by ring
    _ = _ := by rw [hS2_sq, hS2_Sp, hSp_sq]; ring

end EraseSums

private lemma w_hat_sq_expansion (v : V) (x : V → ℝ) :
    let U := Finset.univ.erase v
    let W := ∑ i ∈ U, x i ^ 2 • swapMat v i +
      (1 / 2 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • cesiA v i j
    W * W =
      (∑ i ∈ U, x i ^ 4 +
       (3 / 2 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 +
       2 * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 3 * x j) •
         (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) +
      (1 / 2 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i ^ 2 * x j * x k) •
          (swapMat v i * cesiA v j k + cesiA v j k * swapMat v i +
           cesiA v i j * cesiA v i k + cesiA v i k * cesiA v i j) +
      (1 / 24 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ∑ l ∈ ((U.erase i).erase j).erase k,
          (x i * x j * x k * x l) •
            (cesiA v i j * cesiA v k l + cesiA v k l * cesiA v i j +
             cesiA v i k * cesiA v j l + cesiA v j l * cesiA v i k +
             cesiA v i l * cesiA v j k + cesiA v j k * cesiA v i l) := by
  intro U W
  set P := ∑ i ∈ U, x i ^ 2 • swapMat v i
  set Q := ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • cesiA v i j
  have hWW : W * W = P * P + (1 / 2 : ℝ) • (P * Q + Q * P) + (1 / 4 : ℝ) • (Q * Q) := by
    dsimp only [W]
    rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    norm_num
    module
  have hPP : P * P =
      (∑ i ∈ U, x i ^ 4) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) +
      ∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 2 * x j ^ 2) • (swapMat v i * swapMat v j) := by
    dsimp only [P]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [sum_pair_split U (fun i j => (x i ^ 2 • swapMat v i) * (x j ^ 2 • swapMat v j))]
    congr 1
    · rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, swapMat_mul_self]
      congr 1; ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hPQ : P * Q + Q * P =
      (4 * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 3 * x j) •
        (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) +
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i ^ 2 * x j * x k) • (swapMat v i * cesiA v j k + cesiA v j k * swapMat v i) := by
    have hcomb : P * Q + Q * P =
        ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U.erase j,
          (x i ^ 2 * (x j * x k)) • (swapMat v i * cesiA v j k + cesiA v j k * swapMat v i) := by
      dsimp only [P, Q]
      have h1 : (∑ i ∈ U, x i ^ 2 • swapMat v i) *
          (∑ j ∈ U, ∑ k ∈ U.erase j, (x j * x k) • cesiA v j k) =
          ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U.erase j,
            (x i ^ 2 * (x j * x k)) • (swapMat v i * cesiA v j k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h2 : (∑ j ∈ U, ∑ k ∈ U.erase j, (x j * x k) • cesiA v j k) *
          (∑ i ∈ U, x i ^ 2 • swapMat v i) =
          ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U.erase j,
            (x i ^ 2 * (x j * x k)) • (cesiA v j k * swapMat v i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (x j * x k)]
      rw [h1, h2]
      simp_rw [← Finset.sum_add_distrib, ← smul_add]
    rw [hcomb, sum_single_pair_split]
    have hdiag1 : ∑ j ∈ U, ∑ k ∈ U.erase j,
        (x j ^ 2 * (x j * x k)) • (swapMat v j * cesiA v j k + cesiA v j k * swapMat v j) =
        (2 * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 3 * x j) •
          (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) := by
      simp_rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
      have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
      have hkv : k ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      rw [swapMat_mul_cesiA_add hjv hkv hkj.symm, smul_smul]
      congr 1; ring
    have hdiag2 : ∑ j ∈ U, ∑ k ∈ U.erase j,
        (x k ^ 2 * (x j * x k)) • (swapMat v k * cesiA v j k + cesiA v j k * swapMat v k) =
        (2 * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 3 * x j) •
          (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) := by
      rw [sum_erase_comm2 U (fun j k =>
        (x k ^ 2 * (x j * x k)) • (swapMat v k * cesiA v j k + cesiA v j k * swapMat v k))]
      simp_rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
      have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
      have hkv : k ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      rw [cesiA_comm v k j, swapMat_mul_cesiA_add hjv hkv hkj.symm, smul_smul]
      congr 1; ring
    have h3 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i ^ 2 * (x j * x k)) • (swapMat v i * cesiA v j k + cesiA v j k * swapMat v i) =
        ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          (x i ^ 2 * x j * x k) • (swapMat v i * cesiA v j k + cesiA v j k * swapMat v i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
    rw [hdiag1, hdiag2, h3]
    module
  have hQQ : Q * Q =
      (6 * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2) •
        (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
      (4 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 2 * x j ^ 2) • (swapMat v i * swapMat v j) +
      (2 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i ^ 2 * x j * x k) • (cesiA v i j * cesiA v i k + cesiA v i k * cesiA v i j) +
      (1 / 6 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ∑ l ∈ ((U.erase i).erase j).erase k,
          (x i * x j * x k * x l) •
            (cesiA v i j * cesiA v k l + cesiA v k l * cesiA v i j +
             cesiA v i k * cesiA v j l + cesiA v j l * cesiA v i k +
             cesiA v i l * cesiA v j k + cesiA v j k * cesiA v i l) := by
    have hmul : Q * Q =
        ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ U, ∑ l ∈ U.erase k,
          ((x i * x j) * (x k * x l)) • (cesiA v i j * cesiA v k l) := by
      dsimp only [Q]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hmul, sum_pair_pair_split]
    have hQQ2 : ∑ i ∈ U, ∑ j ∈ U.erase i,
        (((x i * x j) * (x i * x j)) • (cesiA v i j * cesiA v i j) +
         ((x i * x j) * (x j * x i)) • (cesiA v i j * cesiA v j i)) =
        (6 * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2) •
          (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
        (4 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i,
          (x i ^ 2 * x j ^ 2) • (swapMat v i * swapMat v j) := by
      have hterm : ∀ i ∈ U, ∀ j ∈ U.erase i,
          ((x i * x j) * (x i * x j)) • (cesiA v i j * cesiA v i j) +
          ((x i * x j) * (x j * x i)) • (cesiA v i j * cesiA v j i) =
          (6 * (x i ^ 2 * x j ^ 2)) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
          (2 : ℝ) • ((x i ^ 2 * x j ^ 2) • (swapMat v i * swapMat v j)) -
          (2 : ℝ) • ((x i ^ 2 * x j ^ 2) • (swapMat v j * swapMat v i)) := by
        intro i hi j hj
        have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
        have hjv : j ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [cesiA_comm v j i, cesiA_mul_self hiv hjv hji.symm]
        have hx1 : (x i * x j) * (x i * x j) = x i ^ 2 * x j ^ 2 := by ring
        have hx2 : (x i * x j) * (x j * x i) = x i ^ 2 * x j ^ 2 := by ring
        rw [hx1, hx2]
        module
      have hsw : ∑ i ∈ U, ∑ j ∈ U.erase i,
          (x i ^ 2 * x j ^ 2) • (swapMat v j * swapMat v i) =
          ∑ i ∈ U, ∑ j ∈ U.erase i,
            (x i ^ 2 * x j ^ 2) • (swapMat v i * swapMat v j) := by
        rw [sum_erase_comm2 U (fun i j => (x i ^ 2 * x j ^ 2) • (swapMat v j * swapMat v i))]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm (x j ^ 2)]
      calc ∑ i ∈ U, ∑ j ∈ U.erase i,
            (((x i * x j) * (x i * x j)) • (cesiA v i j * cesiA v i j) +
             ((x i * x j) * (x j * x i)) • (cesiA v i j * cesiA v j i))
          = ∑ i ∈ U, ∑ j ∈ U.erase i,
              ((6 * (x i ^ 2 * x j ^ 2)) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
               (2 : ℝ) • ((x i ^ 2 * x j ^ 2) • (swapMat v i * swapMat v j)) -
               (2 : ℝ) • ((x i ^ 2 * x j ^ 2) • (swapMat v j * swapMat v i))) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
        _ = (6 * ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2) •
              (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
            (2 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i,
              (x i ^ 2 * x j ^ 2) • (swapMat v i * swapMat v j) -
            (2 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i,
              (x i ^ 2 * x j ^ 2) • (swapMat v j * swapMat v i) := by
            simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
        _ = _ := by rw [hsw]; module
    have hQQ3 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (((x i * x j) * (x i * x k)) • (cesiA v i j * cesiA v i k) +
         ((x i * x j) * (x j * x k)) • (cesiA v i j * cesiA v j k) +
         ((x i * x j) * (x k * x i)) • (cesiA v i j * cesiA v k i) +
         ((x i * x j) * (x k * x j)) • (cesiA v i j * cesiA v k j)) =
        (2 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          (x i ^ 2 * x j * x k) • (cesiA v i j * cesiA v i k + cesiA v i k * cesiA v i j) := by
      set T3 := ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i ^ 2 * x j * x k) • (cesiA v i j * cesiA v i k)
      have hT3_sw : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          (x i ^ 2 * x j * x k) • (cesiA v i k * cesiA v i j) = T3 := by
        rw [sum_erase_comm3_23]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        congr 1; ring
      have h1 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ((x i * x j) * (x i * x k)) • (cesiA v i j * cesiA v i k) = T3 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by congr 1; ring
      have h2 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ((x i * x j) * (x j * x k)) • (cesiA v i j * cesiA v j k) = T3 := by
        rw [sum_erase_comm3_12]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [cesiA_comm v j i]
        congr 1; ring
      have h3 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ((x i * x j) * (x k * x i)) • (cesiA v i j * cesiA v k i) = T3 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by rw [cesiA_comm v k i]; congr 1; ring
      have h4 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ((x i * x j) * (x k * x j)) • (cesiA v i j * cesiA v k j) = T3 := by
        rw [sum_erase_comm3_12]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [cesiA_comm v j i, cesiA_comm v k i]
        congr 1; ring
      simp only [Finset.sum_add_distrib]
      rw [h1, h2, h3, h4]
      simp only [smul_add, Finset.sum_add_distrib]
      rw [hT3_sw]
      module
    have hQQ4 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ∑ l ∈ ((U.erase i).erase j).erase k,
          ((x i * x j) * (x k * x l)) • (cesiA v i j * cesiA v k l) =
        (1 / 6 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ∑ l ∈ ((U.erase i).erase j).erase k,
            (x i * x j * x k * x l) •
              (cesiA v i j * cesiA v k l + cesiA v k l * cesiA v i j +
               cesiA v i k * cesiA v j l + cesiA v j l * cesiA v i k +
               cesiA v i l * cesiA v j k + cesiA v j k * cesiA v i l) := by
      set T4 := ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ∑ l ∈ ((U.erase i).erase j).erase k,
          (x i * x j * x k * x l) • (cesiA v i j * cesiA v k l)
      have hp0 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ∑ l ∈ ((U.erase i).erase j).erase k,
            ((x i * x j) * (x k * x l)) • (cesiA v i j * cesiA v k l) = T4 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by congr 1; ring
      have hp1 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ∑ l ∈ ((U.erase i).erase j).erase k,
            (x i * x j * x k * x l) • (cesiA v k l * cesiA v i j) = T4 := by
        rw [sum_erase_swap23, sum_erase_swap12, sum_erase_swap34, sum_erase_swap23]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by congr 1; ring
      have hp2 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ∑ l ∈ ((U.erase i).erase j).erase k,
            (x i * x j * x k * x l) • (cesiA v i k * cesiA v j l) = T4 := by
        rw [sum_erase_swap23]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by congr 1; ring
      have hp3 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ∑ l ∈ ((U.erase i).erase j).erase k,
            (x i * x j * x k * x l) • (cesiA v j l * cesiA v i k) = T4 := by
        rw [sum_erase_swap12, sum_erase_swap23, sum_erase_swap34, sum_erase_swap23]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
            rw [cesiA_comm v l k]; congr 1; ring
      have hp4 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ∑ l ∈ ((U.erase i).erase j).erase k,
            (x i * x j * x k * x l) • (cesiA v i l * cesiA v j k) = T4 := by
        rw [sum_erase_swap34, sum_erase_swap23]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by congr 1; ring
      have hp5 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ∑ l ∈ ((U.erase i).erase j).erase k,
            (x i * x j * x k * x l) • (cesiA v j k * cesiA v i l) = T4 := by
        rw [sum_erase_swap12, sum_erase_swap23]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by congr 1; ring
      rw [hp0]
      simp only [smul_add, Finset.sum_add_distrib]
      rw [hp1, hp2, hp3, hp4, hp5]
      module
    rw [hQQ2, hQQ3, hQQ4]
  rw [hWW, hPP, hPQ, hQQ]
  simp only [smul_add, Finset.sum_add_distrib]
  module

/-- General Weighted Octopus Inequality (Caputo-Liggett-Richthammer / Cesi). -/
theorem weighted_octopus (v : V) (x : V → ℝ) (hxv : x v = 0) (hx : ∀ u, 0 ≤ x u) :
    ((∑ u, x u) • ∑ u, x u • edgeLap v u -
      (1 / 2 : ℝ) • ∑ u₁, ∑ u₂, (x u₁ * x u₂) • edgeLap u₁ u₂).PosSemidef := by
  set U : Finset V := Finset.univ.erase v
  set Iw : ℝ := ∑ i ∈ U, x i ^ 2 + (1 / 2 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, x i * x j
  set w_hat : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
    ∑ i ∈ U, x i ^ 2 • swapMat v i +
      (1 / 2 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • cesiA v i j
  have hIw_nonneg : 0 ≤ Iw := by
    apply add_nonneg
    · exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    · refine mul_nonneg (by norm_num) ?_
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hx i) (hx j)
  have hw_herm : w_hat.IsHermitian := by
    have h1 : (∑ i ∈ U, x i ^ 2 • swapMat v i).IsHermitian := by
      simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(swapMat_isHermitian v i).eq]
    have h2 : (∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • cesiA v i j).IsHermitian := by
      simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        star_trivial]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hA : (cesiA v i j).IsHermitian :=
        ((swapMat_isHermitian v i).add (swapMat_isHermitian v j)).sub (swapMat_isHermitian i j)
      rw [hA.eq]
    have h3 : ((1 / 2 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • cesiA v i j).IsHermitian := by
      simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, h2.eq]
    exact h1.add h3
  have hsq_psd : ((Iw ^ 2) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) - w_hat * w_hat).PosSemidef := by
    have hdiff : (Iw ^ 2) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) - w_hat * w_hat =
        (1 / 2 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          (x i ^ 2 * x j * x k) •
            ((4 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
              (swapMat v i * cesiA v j k + cesiA v j k * swapMat v i +
               cesiA v i j * cesiA v i k + cesiA v i k * cesiA v i j)) +
        (1 / 24 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ∑ l ∈ ((U.erase i).erase j).erase k,
            (x i * x j * x k * x l) •
              ((6 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
                (cesiA v i j * cesiA v k l + cesiA v k l * cesiA v i j +
                 cesiA v i k * cesiA v j l + cesiA v j l * cesiA v i k +
                 cesiA v i l * cesiA v j k + cesiA v j k * cesiA v i l)) := by
      rw [Iw_sq_expansion U x, w_hat_sq_expansion v x]
      simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
      have h4 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          (x i ^ 2 * x j * x k * 4) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) =
          (4 * ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k) •
            (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) := by
        simp_rw [Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by congr 1; ring
      have h6 : ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ∑ l ∈ ((U.erase i).erase j).erase k,
            (x i * x j * x k * x l * 6) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) =
          (6 * ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
            ∑ l ∈ ((U.erase i).erase j).erase k, x i * x j * x k * x l) •
            (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) := by
        simp_rw [Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by congr 1; ring
      rw [h4, h6]
      module
    rw [hdiff]
    refine Matrix.PosSemidef.add ?_ ?_
    · refine Matrix.PosSemidef.smul ?_ (by norm_num)
      refine Matrix.posSemidef_sum U fun i hi =>
        Matrix.posSemidef_sum (U.erase i) fun j hj =>
          Matrix.posSemidef_sum ((U.erase i).erase j) fun k hk => ?_
      have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjv : j ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      have hkv : k ≠ v :=
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))).1
      refine (termA4_posSemidef hiv hjv hkv hji.symm hki.symm hkj.symm).smul ?_
      exact mul_nonneg (mul_nonneg (sq_nonneg (x i)) (hx j)) (hx k)
    · refine Matrix.PosSemidef.smul ?_ (by norm_num)
      refine Matrix.posSemidef_sum U fun i hi =>
        Matrix.posSemidef_sum (U.erase i) fun j hj =>
          Matrix.posSemidef_sum ((U.erase i).erase j) fun k hk =>
            Matrix.posSemidef_sum (((U.erase i).erase j).erase k) fun l hl => ?_
      have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjv : j ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      have hkv : k ≠ v :=
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))).1
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1
      have hli : l ≠ i :=
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))).1
      have hlv : l ≠ v :=
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)))).1
      refine (termA5_posSemidef hiv hjv hkv hlv hji.symm hki.symm hli.symm
        hkj.symm hlj.symm hlk.symm).smul ?_
      exact mul_nonneg (mul_nonneg (mul_nonneg (hx i) (hx j)) (hx k)) (hx l)
  have hlin_psd : (Iw • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) - w_hat).PosSemidef :=
    posSemidef_sub_of_sq_le hIw_nonneg hw_herm hsq_psd
  have hlin_eq :
      Iw • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) - w_hat =
        (∑ u, x u) • ∑ u, x u • edgeLap v u -
          (1 / 2 : ℝ) • ∑ u₁, ∑ u₂, (x u₁ * x u₂) • edgeLap u₁ u₂ := by
    have hsum_U : ∑ u : V, x u = ∑ i ∈ U, x i := by
      rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ v), hxv, zero_add]
    have hstar_U : ∑ u : V, x u • edgeLap v u = ∑ i ∈ U, x i • edgeLap v i := by
      rw [← Finset.add_sum_erase Finset.univ (fun u => x u • edgeLap v u) (Finset.mem_univ v),
        hxv, zero_smul, zero_add]
    have hpair_U : ∑ u₁ : V, ∑ u₂ : V, (x u₁ * x u₂) • edgeLap u₁ u₂ =
        ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • edgeLap i j := by
      rw [← Finset.add_sum_erase Finset.univ (fun u₁ => ∑ u₂ : V, (x u₁ * x u₂) • edgeLap u₁ u₂)
        (Finset.mem_univ v)]
      have hz1 : ∑ u₂ : V, (x v * x u₂) • edgeLap v u₂ = 0 := by simp [hxv]
      rw [hz1, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.add_sum_erase Finset.univ (fun u₂ => (x i * x u₂) • edgeLap i u₂)
        (Finset.mem_univ v), hxv, mul_zero, zero_smul, zero_add]
      rw [← Finset.add_sum_erase U (fun j => (x i * x j) • edgeLap i j) hi,
        edgeLap_self, smul_zero, zero_add]
    rw [hsum_U, hstar_U, hpair_U]
    have h1 : (∑ i ∈ U, x i) • ∑ j ∈ U, x j • edgeLap v j =
        ∑ i ∈ U, x i ^ 2 • edgeLap v i +
        ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • edgeLap v i := by
      rw [Finset.smul_sum]
      have hterm : ∀ j ∈ U, (∑ i ∈ U, x i) • (x j • edgeLap v j) =
          ∑ i ∈ U, (x i * x j) • edgeLap v j := by
        intro j _
        rw [smul_smul, Finset.sum_mul, Finset.sum_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      rw [sum_pair_split U (fun i j => (x i * x j) • edgeLap v j)]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by rw [sq]
      · rw [sum_erase_comm2 U (fun i j => (x i * x j) • edgeLap v j)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [mul_comm (x j)]
    have h2 : ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • edgeLap v i =
        (1 / 2 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • (edgeLap v i + edgeLap v j) := by
      have hsw : ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • edgeLap v j =
          ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • edgeLap v i := by
        rw [sum_erase_comm2 U (fun i j => (x i * x j) • edgeLap v j)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [mul_comm (x j)]
      simp only [smul_add, Finset.sum_add_distrib, hsw]
      module
    rw [h1, h2]
    dsimp only [Iw, w_hat]
    have hIw_exp : (∑ i ∈ U, x i ^ 2 + (1 / 2 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, x i * x j) •
        (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) =
        ∑ i ∈ U, x i ^ 2 • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) +
        (1 / 2 : ℝ) • ∑ i ∈ U, ∑ j ∈ U.erase i,
          (x i * x j) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) := by
      rw [add_smul, Finset.sum_smul, mul_smul]
      congr 2
      simp_rw [Finset.sum_smul]
    rw [hIw_exp]
    have hL1 : ∑ i ∈ U, x i ^ 2 • edgeLap v i =
        ∑ i ∈ U, x i ^ 2 • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
        ∑ i ∈ U, x i ^ 2 • swapMat v i := by
      simp only [edgeLap, smul_sub, Finset.sum_sub_distrib]
    have hL2 : ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • (edgeLap v i + edgeLap v j) -
        ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • edgeLap i j =
        ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
        ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • cesiA v i j := by
      simp only [← Finset.sum_sub_distrib, ← smul_sub]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [edgeLap, cesiA]
      abel
    conv_rhs => rw [hL1, add_sub_assoc, ← smul_sub, hL2]
    module
  rw [← hlin_eq]
  exact hlin_psd

/-! ## Section 4: Virtual-Leaf Splitting and Root Inequality -/

theorem virtual_leaf_splitting {v p : V} {S : Finset V} {w : ℝ}
    (hv : v ∉ S) (hp : p ∉ S) (hvp : v ≠ p) (hw : 0 ≤ w) :
    ((edgeLap v p + w • ∑ u ∈ S, edgeLap v u) -
      (1 / (1 + ((S.card : ℝ) + 1) * w)) •
        (w • ∑ u ∈ insert v S, edgeLap p u + w ^ 2 • cliqueLap (insert v S))).PosSemidef := by
  let x : V → ℝ := fun u => if u = p then 1 else if u ∈ S then w else 0
  have hxv : x v = 0 := by simp [x, hvp, hv]
  have hx : ∀ u, 0 ≤ x u := by
    intro u; dsimp only [x]; split_ifs <;> linarith
  have hoct := weighted_octopus v x hxv hx
  have hsum_x : ∑ u : V, x u = 1 + (S.card : ℝ) * w := by
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ p)]
    have hxp : x p = 1 := by simp [x]
    rw [hxp]
    congr 1
    have hsub : S ⊆ Finset.univ.erase p := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hu), Finset.mem_univ u⟩
    rw [← Finset.sum_subset hsub]
    · have hcongr : ∀ u ∈ S, x u = w := fun u hu => by
        have hup : u ≠ p := fun h => hp (h ▸ hu)
        simp [x, hup, hu]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    · intro u hu huS
      have hup : u ≠ p := (Finset.mem_erase.mp hu).1
      simp [x, hup, huS]
  have hstar_x : ∑ u : V, x u • edgeLap v u = edgeLap v p + w • ∑ u ∈ S, edgeLap v u := by
    rw [← Finset.add_sum_erase Finset.univ (fun u => x u • edgeLap v u) (Finset.mem_univ p)]
    have hxp : x p = 1 := by simp [x]
    rw [hxp, one_smul]
    congr 1
    have hsub : S ⊆ Finset.univ.erase p := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hu), Finset.mem_univ u⟩
    rw [← Finset.sum_subset hsub, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hup : u ≠ p := fun h => hp (h ▸ hu)
      simp [x, hup, hu]
    · intro u hu huS
      have hup : u ≠ p := (Finset.mem_erase.mp hu).1
      simp [x, hup, huS]
  have hpair_x : (1 / 2 : ℝ) • ∑ u₁ : V, ∑ u₂ : V, (x u₁ * x u₂) • edgeLap u₁ u₂ =
      w • ∑ u ∈ S, edgeLap p u + w ^ 2 • cliqueLap S := by
    have hsub : S ⊆ Finset.univ.erase p := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hu), Finset.mem_univ u⟩
    have hinner : ∀ u₁ : V, ∑ u₂ : V, (x u₁ * x u₂) • edgeLap u₁ u₂ =
        x u₁ • edgeLap u₁ p + (x u₁ * w) • ∑ u₂ ∈ S, edgeLap u₁ u₂ := by
      intro u₁
      rw [← Finset.add_sum_erase Finset.univ (fun u₂ => (x u₁ * x u₂) • edgeLap u₁ u₂)
        (Finset.mem_univ p)]
      have hxp : x p = 1 := by simp [x]
      rw [hxp, mul_one]
      congr 1
      rw [← Finset.sum_subset hsub, Finset.smul_sum]
      · refine Finset.sum_congr rfl fun u₂ hu₂ => ?_
        have hup : u₂ ≠ p := fun h => hp (h ▸ hu₂)
        simp [x, hup, hu₂]
      · intro u₂ hu₂ hu₂S
        have hup : u₂ ≠ p := (Finset.mem_erase.mp hu₂).1
        simp [x, hup, hu₂S]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib]
    have hA : ∑ u₁ : V, x u₁ • edgeLap u₁ p = w • ∑ u ∈ S, edgeLap p u := by
      rw [← Finset.add_sum_erase Finset.univ (fun u₁ => x u₁ • edgeLap u₁ p) (Finset.mem_univ p),
        edgeLap_self, smul_zero, zero_add]
      rw [← Finset.sum_subset hsub, Finset.smul_sum]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hup : u ≠ p := fun h => hp (h ▸ hu)
        simp [x, hup, hu, edgeLap_comm u p]
      · intro u hu huS
        have hup : u ≠ p := (Finset.mem_erase.mp hu).1
        simp [x, hup, huS]
    have hB : ∑ u₁ : V, (x u₁ * w) • ∑ u₂ ∈ S, edgeLap u₁ u₂ =
        w • ∑ u ∈ S, edgeLap p u + (2 * w ^ 2) • cliqueLap S := by
      rw [← Finset.add_sum_erase Finset.univ (fun u₁ => (x u₁ * w) • ∑ u₂ ∈ S, edgeLap u₁ u₂)
        (Finset.mem_univ p)]
      have hxp : x p = 1 := by simp [x]
      rw [hxp, one_mul]
      congr 1
      rw [← Finset.sum_subset hsub]
      · unfold cliqueLap
        rw [smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
        have hup : u₁ ≠ p := fun h => hp (h ▸ hu₁)
        simp only [x, hup, hu₁, ↓reduceIte]
        congr 1; ring
      · intro u₁ hu₁ hu₁S
        have hup : u₁ ≠ p := (Finset.mem_erase.mp hu₁).1
        simp [x, hup, hu₁S]
    rw [hA, hB]
    module
  rw [hsum_x, hstar_x, hpair_x] at hoct
  set denom : ℝ := 1 + ((S.card : ℝ) + 1) * w
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    have hcard : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hscaled := hoct.smul (inv_nonneg.mpr hdenom_pos.le)
  have hEq :
      (edgeLap v p + w • ∑ u ∈ S, edgeLap v u) -
        (1 / denom) • (w • ∑ u ∈ insert v S, edgeLap p u + w ^ 2 • cliqueLap (insert v S)) =
      denom⁻¹ •
        ((1 + (S.card : ℝ) * w) • (edgeLap v p + w • ∑ u ∈ S, edgeLap v u) -
          (w • ∑ u ∈ S, edgeLap p u + w ^ 2 • cliqueLap S)) := by
    rw [Finset.sum_insert hv, cliqueLap_insert hv, edgeLap_comm p v]
    have h1 : denom * denom⁻¹ = 1 := mul_inv_cancel₀ hdenom_pos.ne'
    have h2 : (1 : ℝ) / denom = denom⁻¹ := one_div denom
    rw [h2]
    set A := edgeLap v p
    set B := ∑ u ∈ S, edgeLap v u
    set C := ∑ u ∈ S, edgeLap p u
    set D := cliqueLap S
    have hsplit : (1 : ℝ) = denom⁻¹ * (1 + (S.card : ℝ) * w) + denom⁻¹ * w := by
      have : denom = (1 + (S.card : ℝ) * w) + w := by dsimp only [denom]; ring
      calc (1 : ℝ) = denom⁻¹ * denom := by rw [mul_comm, h1]
        _ = denom⁻¹ * ((1 + (S.card : ℝ) * w) + w) := by rw [this]
        _ = denom⁻¹ * (1 + (S.card : ℝ) * w) + denom⁻¹ * w := by ring
    calc (A + w • B) - denom⁻¹ • (w • (A + C) + w ^ 2 • (D + B))
        = (1 : ℝ) • (A + w • B) - denom⁻¹ • (w • (A + C) + w ^ 2 • (D + B)) := by rw [one_smul]
      _ = (denom⁻¹ * (1 + (S.card : ℝ) * w) + denom⁻¹ * w) • (A + w • B) -
            denom⁻¹ • (w • (A + C) + w ^ 2 • (D + B)) := by rw [← hsplit]
      _ = denom⁻¹ • ((1 + (S.card : ℝ) * w) • (A + w • B) - (w • C + w ^ 2 • D)) := by
          module
  rw [hEq]
  exact hscaled

theorem root_inequality {ρ : V} {U : Finset V} (hρ : ρ ∈ U) :
    ((U.card : ℝ) • ∑ u ∈ U, edgeLap ρ u - cliqueLap U).PosSemidef := by
  set S : Finset V := U.erase ρ
  have hρS : ρ ∉ S := Finset.notMem_erase ρ U
  have hUeq : U = insert ρ S := (Finset.insert_erase hρ).symm
  let x : V → ℝ := fun u => if u ∈ S then 1 else 0
  have hxρ : x ρ = 0 := by simp [x, hρS]
  have hx : ∀ u, 0 ≤ x u := fun u => by dsimp only [x]; split_ifs <;> norm_num
  have hoct := weighted_octopus ρ x hxρ hx
  have hsum_x : ∑ u : V, x u = (S.card : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · simp [x]
    · intro u _ huS; simp [x, huS]
  have hstar_x : ∑ u : V, x u • edgeLap ρ u = ∑ u ∈ S, edgeLap ρ u := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun u hu => by simp [x, hu]
    · intro u _ huS; simp [x, huS]
  have hpair_x : (1 / 2 : ℝ) • ∑ u₁ : V, ∑ u₂ : V, (x u₁ * x u₂) • edgeLap u₁ u₂ = cliqueLap S := by
    unfold cliqueLap
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun u₂ hu₂ => by simp [x, hu₁, hu₂]
      · intro u₂ _ hu₂S; simp [x, hu₂S]
    · intro u₁ _ hu₁S
      refine Finset.sum_eq_zero fun u₂ _ => by simp [x, hu₁S]
  rw [hsum_x, hstar_x, hpair_x] at hoct
  have hEq : (U.card : ℝ) • ∑ u ∈ U, edgeLap ρ u - cliqueLap U =
      (S.card : ℝ) • ∑ u ∈ S, edgeLap ρ u - cliqueLap S := by
    rw [hUeq, Finset.card_insert_of_notMem hρS, Nat.cast_add, Nat.cast_one,
      Finset.sum_insert hρS, edgeLap_self, zero_add, cliqueLap_insert hρS]
    module
  rw [hEq]
  exact hoct

end WeightedOctopus

/-! ## Section 5: BFS Tree Structure and Inductive Kron Reduction -/

section TreeKron

private lemma depth_zero_eq (d : ℕ) : depth d 0 = 0 := by
  simp [depth]

private lemma depth_succ_eq (d m : ℕ) : depth d (m + 1) = depth d (m / d) + 1 := by
  simp [depth]

private lemma depth_eq_zero_iff (d v : ℕ) : depth d v = 0 ↔ v = 0 := by
  cases v with
  | zero => simp [depth]
  | succ m => simp [depth]

private lemma depth_of_ne_zero {d v : ℕ} (hv : v ≠ 0) :
    depth d v = depth d ((v - 1) / d) + 1 := by
  cases v with
  | zero => exact absurd rfl hv
  | succ m => simp [depth]

private lemma nodeCount_mono {d a b : ℕ} (hab : a ≤ b) : nodeCount d a ≤ nodeCount d b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rw [nodeCount_succ]
    omega

private lemma depth_le_iff_lt_nodeCount {d : ℕ} (hd : 2 ≤ d) (r v : ℕ) :
    depth d v ≤ r ↔ v < nodeCount d r := by
  induction r generalizing v with
  | zero =>
    rw [nodeCount_zero]
    cases v with
    | zero => simp [depth]
    | succ m => simp [depth]
  | succ r ih =>
    cases v with
    | zero =>
      simp [depth, nodeCount_pos]
    | succ m =>
      rw [depth_succ_eq, Nat.add_le_add_iff_right, ih, nodeCount_succ_eq,
        Nat.add_lt_add_iff_right, Nat.div_lt_iff_lt_mul (by omega), mul_comm]

private lemma depth_le_height {d h : ℕ} (hd : 2 ≤ d) (v : Fin (nodeCount d h)) :
    depth d v.val ≤ h :=
  (depth_le_iff_lt_nodeCount hd h v.val).mpr v.isLt

private lemma child_lt_nodeCount {d h : ℕ} (hd : 2 ≤ d)
    (v : Fin (nodeCount d h)) (hv : depth d v.val < h) (c : Fin d) :
    d * v.val + 1 + c.val < nodeCount d h := by
  have hv_lt : v.val < nodeCount d (depth d v.val) :=
    (depth_le_iff_lt_nodeCount hd (depth d v.val) v.val).mp le_rfl
  have h1 : d * v.val + 1 + c.val < nodeCount d (depth d v.val + 1) := by
    rw [nodeCount_succ_eq]
    have hc : c.val < d := c.isLt
    nlinarith
  have h2 : nodeCount d (depth d v.val + 1) ≤ nodeCount d h :=
    nodeCount_mono hv
  exact lt_of_lt_of_le h1 h2

private def child {d h : ℕ} (hd : 2 ≤ d) (v : Fin (nodeCount d h))
    (hv : depth d v.val < h) (c : Fin d) : Fin (nodeCount d h) :=
  ⟨d * v.val + 1 + c.val, child_lt_nodeCount hd v hv c⟩

private lemma child_val {d h : ℕ} (hd : 2 ≤ d) (v : Fin (nodeCount d h))
    (hv : depth d v.val < h) (c : Fin d) :
    (child hd v hv c).val = d * v.val + 1 + c.val := rfl

private lemma child_ne_zero {d h : ℕ} (hd : 2 ≤ d) (v : Fin (nodeCount d h))
    (hv : depth d v.val < h) (c : Fin d) :
    (child hd v hv c).val ≠ 0 := by
  rw [child_val]; omega

private lemma child_sub_one_div {d : ℕ} (hd : 2 ≤ d) (v : ℕ) (c : Fin d) :
    (d * v + 1 + c.val - 1) / d = v := by
  have h1 : d * v + 1 + c.val - 1 = d * v + c.val := by omega
  rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.isLt, add_zero]

private lemma parent_child {d h : ℕ} (hd : 2 ≤ d) (v : Fin (nodeCount d h))
    (hv : depth d v.val < h) (c : Fin d) :
    parent d (child hd v hv c) = v := by
  ext
  simp only [parent, child_val]
  exact child_sub_one_div hd v.val c

private lemma depth_child {d h : ℕ} (hd : 2 ≤ d) (v : Fin (nodeCount d h))
    (hv : depth d v.val < h) (c : Fin d) :
    depth d (child hd v hv c).val = depth d v.val + 1 := by
  rw [depth_of_ne_zero (child_ne_zero hd v hv c), child_val, child_sub_one_div hd v.val c]

private lemma child_injective {d h : ℕ} (hd : 2 ≤ d) (v : Fin (nodeCount d h))
    (hv : depth d v.val < h) : Function.Injective (child hd v hv) := by
  intro c₁ c₂ h
  have hv' : (child hd v hv c₁).val = (child hd v hv c₂).val := congr_arg Fin.val h
  simp only [child_val] at hv'
  exact Fin.ext (by omega)

private lemma isDesc_refl (d u : ℕ) : isDesc d u u = true := by
  cases u with
  | zero => simp [isDesc]
  | succ m => simp [isDesc]

private lemma isDesc_succ_iff (d u m : ℕ) :
    isDesc d u (m + 1) = true ↔ u = m + 1 ∨ isDesc d u (m / d) = true := by
  simp [isDesc]

private lemma isDesc_zero (d v : ℕ) : isDesc d 0 v = true := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    cases v with
    | zero => simp [isDesc]
    | succ m =>
      rw [isDesc_succ_iff]
      right
      exact ih (m / d) (Nat.lt_succ_of_le (Nat.div_le_self m d))

private lemma isDesc_trans {d a b c : ℕ} :
    isDesc d a b = true → isDesc d b c = true → isDesc d a c = true := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hab hbc
    cases c with
    | zero =>
      simp [isDesc] at hbc
      subst hbc
      exact hab
    | succ m =>
      rw [isDesc_succ_iff] at hbc ⊢
      rcases hbc with rfl | hbc'
      · exact (isDesc_succ_iff d a m).mp hab
      · right
        exact ih (m / d) (Nat.lt_succ_of_le (Nat.div_le_self m d)) hab hbc'

private lemma depth_le_of_isDesc {d u v : ℕ} :
    isDesc d u v = true → depth d u ≤ depth d v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro h
    cases v with
    | zero =>
      simp [isDesc] at h
      subst h; exact le_rfl
    | succ m =>
      rw [isDesc_succ_iff] at h
      rcases h with rfl | h'
      · exact le_rfl
      · have hle := ih (m / d) (Nat.lt_succ_of_le (Nat.div_le_self m d)) h'
        rw [depth_succ_eq]
        omega

private lemma eq_of_isDesc_of_depth_eq {d u v : ℕ}
    (h1 : isDesc d u v = true) (h2 : depth d u = depth d v) : u = v := by
  cases v with
  | zero =>
    simp [isDesc] at h1
    exact h1
  | succ m =>
    rw [isDesc_succ_iff] at h1
    rcases h1 with rfl | h1'
    · rfl
    · have hle := depth_le_of_isDesc h1'
      rw [depth_succ_eq] at h2
      omega

private lemma not_isDesc_both_of_depth_eq {d u₁ u₂ v : ℕ}
    (hdep : depth d u₁ = depth d u₂) (hne : u₁ ≠ u₂) :
    ¬ (isDesc d u₁ v = true ∧ isDesc d u₂ v = true) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rintro ⟨h1, h2⟩
    cases v with
    | zero =>
      simp [isDesc] at h1 h2
      exact hne (h1.trans h2.symm)
    | succ m =>
      rw [isDesc_succ_iff] at h1 h2
      rcases h1 with rfl | h1'
      · have heq := eq_of_isDesc_of_depth_eq ((isDesc_succ_iff d u₂ m).mpr h2) hdep.symm
        exact hne heq.symm
      · rcases h2 with rfl | h2'
        · have heq := eq_of_isDesc_of_depth_eq ((isDesc_succ_iff d u₁ m).mpr (Or.inr h1')) hdep
          exact hne heq
        · exact ih (m / d) (Nat.lt_succ_of_le (Nat.div_le_self m d)) ⟨h1', h2'⟩

private lemma isDesc_iff_eq_or_child {d : ℕ} (hd : 2 ≤ d) (u v : ℕ) :
    isDesc d u v = true ↔ v = u ∨ ∃ c : Fin d, isDesc d (d * u + 1 + c.val) v = true := by
  constructor
  · induction v using Nat.strongRecOn with
    | ind v ih =>
      intro huv
      by_cases hvu : v = u
      · exact Or.inl hvu
      · right
        cases v with
        | zero =>
          simp [isDesc] at huv
          exact absurd huv.symm hvu
        | succ m =>
          rw [isDesc_succ_iff] at huv
          rcases huv with rfl | huv'
          · exact absurd rfl hvu
          · by_cases hdiv : m / d = u
            · refine ⟨⟨m % d, Nat.mod_lt m (by omega)⟩, ?_⟩
              have heq : d * u + 1 + m % d = m + 1 := by
                have hdm := Nat.div_add_mod m d
                rw [hdiv] at hdm
                omega
              rw [heq]
              exact isDesc_refl d (m + 1)
            · rcases ih (m / d) (Nat.lt_succ_of_le (Nat.div_le_self m d)) huv' with hbad | ⟨c, hc⟩
              · exact absurd hbad hdiv
              · refine ⟨c, ?_⟩
                rw [isDesc_succ_iff]
                exact Or.inr hc
  · rintro (rfl | ⟨c, hc⟩)
    · exact isDesc_refl d v
    · have huc : isDesc d u (d * u + 1 + c.val) = true := by
        have hpos : d * u + 1 + c.val = (d * u + c.val) + 1 := by omega
        rw [hpos, isDesc_succ_iff]
        right
        have hdiv : (d * u + c.val) / d = u := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.isLt, add_zero]
        rw [hdiv]
        exact isDesc_refl d u
      exact isDesc_trans huc hc

private lemma mem_subTree_iff {d h : ℕ} {u v : Fin (nodeCount d h)} :
    v ∈ subTree d h u ↔ isDesc d u.val v.val = true := by
  simp [subTree]

private lemma mem_depthSet_iff {d h r : ℕ} {v : Fin (nodeCount d h)} :
    v ∈ depthSet d h r ↔ depth d v.val = r := by
  simp [depthSet]

private lemma self_mem_subTree {d h : ℕ} (u : Fin (nodeCount d h)) :
    u ∈ subTree d h u :=
  mem_subTree_iff.mpr (isDesc_refl d u.val)

private lemma parent_notMem_subTree {d h : ℕ} {u : Fin (nodeCount d h)} (hu : u.val ≠ 0) :
    parent d u ∉ subTree d h u := by
  intro hmem
  have hle := depth_le_of_isDesc (mem_subTree_iff.mp hmem)
  have hdep := depth_of_ne_zero (d := d) hu
  simp only [parent] at hle
  omega

private lemma parent_ne_self {d h : ℕ} {u : Fin (nodeCount d h)} (hu : u.val ≠ 0) :
    parent d u ≠ u := by
  intro h
  have := parent_notMem_subTree hu
  rw [h] at this
  exact this (self_mem_subTree u)

private lemma disjoint_subTree_of_depth_eq {d h : ℕ} {u₁ u₂ : Fin (nodeCount d h)}
    (hdep : depth d u₁.val = depth d u₂.val) (hne : u₁ ≠ u₂) :
    Disjoint (subTree d h u₁) (subTree d h u₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact not_isDesc_both_of_depth_eq hdep (fun h => hne (Fin.ext h))
    ⟨mem_subTree_iff.mp hv1, mem_subTree_iff.mp hv2⟩

private lemma subTree_eq_insert_biUnion {d h : ℕ} (hd : 2 ≤ d)
    (u : Fin (nodeCount d h)) (hu : depth d u.val < h) :
    subTree d h u =
      insert u (Finset.univ.biUnion fun c : Fin d => subTree d h (child hd u hu c)) := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_subTree_iff,
    child_val]
  rw [isDesc_iff_eq_or_child hd u.val v.val]
  simp [Fin.ext_iff]

private lemma notMem_biUnion_children {d h : ℕ} (hd : 2 ≤ d)
    (u : Fin (nodeCount d h)) (hu : depth d u.val < h) :
    u ∉ Finset.univ.biUnion fun c : Fin d => subTree d h (child hd u hu c) := by
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_subTree_iff]
  rintro ⟨c, hc⟩
  have hle := depth_le_of_isDesc hc
  rw [depth_child hd u hu c] at hle
  omega

private lemma subTree_erase_eq_biUnion {d h : ℕ} (hd : 2 ≤ d)
    (u : Fin (nodeCount d h)) (hu : depth d u.val < h) :
    (subTree d h u).erase u =
      Finset.univ.biUnion fun c : Fin d => subTree d h (child hd u hu c) := by
  rw [subTree_eq_insert_biUnion hd u hu, Finset.erase_insert (notMem_biUnion_children hd u hu)]

private lemma pairwiseDisjoint_children {d h : ℕ} (hd : 2 ≤ d)
    (u : Fin (nodeCount d h)) (hu : depth d u.val < h) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin d))
      (fun c => subTree d h (child hd u hu c)) := by
  intro c₁ _ c₂ _ hne
  refine disjoint_subTree_of_depth_eq ?_ ?_
  · rw [depth_child, depth_child]
  · intro heq; exact hne (child_injective hd u hu heq)

private lemma subTree_eq_singleton_of_depth_eq {d h : ℕ} (hd : 2 ≤ d)
    (u : Fin (nodeCount d h)) (hu : depth d u.val = h) :
    subTree d h u = {u} := by
  ext v
  simp only [mem_subTree_iff, Finset.mem_singleton]
  constructor
  · intro hv
    have h1 := depth_le_of_isDesc hv
    have h2 := depth_le_height hd v
    have hdep : depth d u.val = depth d v.val := by omega
    exact (Fin.ext (eq_of_isDesc_of_depth_eq hv hdep)).symm
  · rintro rfl
    exact isDesc_refl d _

private lemma subTree_card {d h : ℕ} (hd : 2 ≤ d) :
    ∀ j : ℕ, j ≤ h → ∀ u : Fin (nodeCount d h), depth d u.val = h - j →
      (subTree d h u).card = nodeCount d j := by
  intro j
  induction j with
  | zero =>
    intro _ u hu
    simp only [Nat.sub_zero] at hu
    rw [subTree_eq_singleton_of_depth_eq hd u hu, Finset.card_singleton, nodeCount_zero]
  | succ j ih =>
    intro hj u hu
    have hu_lt : depth d u.val < h := by omega
    rw [subTree_eq_insert_biUnion hd u hu_lt,
      Finset.card_insert_of_notMem (notMem_biUnion_children hd u hu_lt),
      Finset.card_biUnion (pairwiseDisjoint_children hd u hu_lt)]
    have hch : ∀ c : Fin d, (subTree d h (child hd u hu_lt c)).card = nodeCount d j := by
      intro c
      refine ih (by omega) (child hd u hu_lt c) ?_
      rw [depth_child hd u hu_lt c, hu]
      omega
    rw [Finset.sum_congr rfl fun c _ => hch c, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, nodeCount_succ_eq]

private lemma subTree_inter_depthSet_self {d h : ℕ} (u : Fin (nodeCount d h)) :
    subTree d h u ∩ depthSet d h (depth d u.val) = {u} := by
  ext v
  simp only [Finset.mem_inter, mem_subTree_iff, mem_depthSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact (Fin.ext (eq_of_isDesc_of_depth_eq h1 h2.symm)).symm
  · rintro rfl
    exact ⟨isDesc_refl d _, rfl⟩

private lemma subTree_inter_depthSet_gt {d h : ℕ} (hd : 2 ≤ d)
    (u : Fin (nodeCount d h)) (hu : depth d u.val < h) {r : ℕ} (hr : depth d u.val < r) :
    subTree d h u ∩ depthSet d h r =
      Finset.univ.biUnion fun c : Fin d =>
        subTree d h (child hd u hu c) ∩ depthSet d h r := by
  ext v
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_subTree_iff,
    mem_depthSet_iff, child_val]
  rw [isDesc_iff_eq_or_child hd u.val v.val]
  constructor
  · rintro ⟨heq | ⟨c, hc⟩, hdep⟩
    · rw [heq] at hdep; omega
    · exact ⟨c, hc, hdep⟩
  · rintro ⟨c, hc, hdep⟩
    exact ⟨Or.inr ⟨c, hc⟩, hdep⟩

private lemma pairwiseDisjoint_children_inter {d h : ℕ} (hd : 2 ≤ d)
    (u : Fin (nodeCount d h)) (hu : depth d u.val < h) (r : ℕ) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin d))
      (fun c => subTree d h (child hd u hu c) ∩ depthSet d h r) := by
  intro c₁ hc₁ c₂ hc₂ hne
  exact (pairwiseDisjoint_children hd u hu hc₁ hc₂ hne).mono
    Finset.inter_subset_left Finset.inter_subset_left

private lemma subTree_zero (d h : ℕ) :
    subTree d h ⟨0, nodeCount_pos d h⟩ = Finset.univ := by
  ext v
  simp [mem_subTree_iff, isDesc_zero]

private lemma depthSet_zero (d h : ℕ) :
    depthSet d h 0 = {⟨0, nodeCount_pos d h⟩} := by
  ext v
  simp [mem_depthSet_iff, depth_eq_zero_iff, Fin.ext_iff]

/-- Inductive Kron reduction on a subtree of height `j` rooted at a non-root vertex `v` of depth `h - j`. -/
private lemma subtree_kron_psd {d h : ℕ} (hd : 2 ≤ d) :
    ∀ j : ℕ, j + 1 ≤ h → ∀ v : Fin (nodeCount d h), depth d v.val = h - j →
      (edgeLap (parent d v) v +
        ∑ w ∈ (subTree d h v).erase v, edgeLap w (parent d w) -
        ((1 / (S_sum d (j + 1) : ℝ)) • ∑ u ∈ subTree d h v, edgeLap (parent d v) u +
         ∑ r ∈ Finset.range j,
           (1 / ((S_sum d (j - r) : ℝ) * (S_sum d (j - r + 1) : ℝ))) •
             ∑ z ∈ subTree d h v ∩ depthSet d h (h - j + r),
               cliqueLap (subTree d h z))).PosSemidef := by
  intro j
  induction j with
  | zero =>
    intro _ v hv
    simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, add_zero] at hv ⊢
    rw [subTree_eq_singleton_of_depth_eq hd v hv, Finset.erase_singleton, Finset.sum_empty,
      Finset.sum_singleton]
    have hS1 : (S_sum d 1 : ℝ) = 1 := by simp [S_sum, nodeCount_zero]
    rw [hS1]
    simp [Matrix.PosSemidef.zero]
  | succ j ih =>
    intro hj v hv
    have hv_lt : depth d v.val < h := by omega
    have hv_ne0 : v.val ≠ 0 := by
      intro h0
      have : depth d v.val = 0 := by rw [h0, depth_zero_eq]
      omega
    let ch : Fin d → Fin (nodeCount d h) := child hd v hv_lt
    have hch_ih : ∀ c : Fin d,
        (edgeLap v (ch c) +
          ∑ w ∈ (subTree d h (ch c)).erase (ch c), edgeLap w (parent d w) -
          ((1 / (S_sum d (j + 1) : ℝ)) • ∑ u ∈ subTree d h (ch c), edgeLap v u +
           ∑ r ∈ Finset.range j,
             (1 / ((S_sum d (j - r) : ℝ) * (S_sum d (j - r + 1) : ℝ))) •
               ∑ z ∈ subTree d h (ch c) ∩ depthSet d h (h - j + r),
                 cliqueLap (subTree d h z))).PosSemidef := by
      intro c
      have hpc : parent d (ch c) = v := parent_child hd v hv_lt c
      have hdc : depth d (ch c).val = h - j := by
        rw [depth_child hd v hv_lt c, hv]; omega
      simpa only [hpc] using ih (by omega) (ch c) hdc
    have hsum_ch := Matrix.posSemidef_sum (Finset.univ : Finset (Fin d)) fun c _ => hch_ih c
    set S : Finset (Fin (nodeCount d h)) := (subTree d h v).erase v
    have hS_eq : S = Finset.univ.biUnion fun c : Fin d => subTree d h (ch c) :=
      subTree_erase_eq_biUnion hd v hv_lt
    have hedges : ∑ c : Fin d,
        (edgeLap v (ch c) + ∑ w ∈ (subTree d h (ch c)).erase (ch c), edgeLap w (parent d w)) =
        ∑ w ∈ S, edgeLap w (parent d w) := by
      rw [hS_eq, Finset.sum_biUnion (pairwiseDisjoint_children hd v hv_lt)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.add_sum_erase (subTree d h (ch c)) (fun w => edgeLap w (parent d w))
        (self_mem_subTree (ch c)), parent_child hd v hv_lt c, edgeLap_comm (ch c) v]
    have hstar : ∑ c : Fin d, ∑ u ∈ subTree d h (ch c), edgeLap v u =
        ∑ u ∈ S, edgeLap v u := by
      rw [hS_eq, Finset.sum_biUnion (pairwiseDisjoint_children hd v hv_lt)]
    have hcliques :
        ∑ c : Fin d, ∑ r ∈ Finset.range j,
          (1 / ((S_sum d (j - r) : ℝ) * (S_sum d (j - r + 1) : ℝ))) •
            ∑ z ∈ subTree d h (ch c) ∩ depthSet d h (h - j + r), cliqueLap (subTree d h z) =
        ∑ r ∈ Finset.range j,
          (1 / ((S_sum d (j - r) : ℝ) * (S_sum d (j - r + 1) : ℝ))) •
            ∑ z ∈ subTree d h v ∩ depthSet d h (h - j + r), cliqueLap (subTree d h z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.smul_sum]
      congr 1
      have hgt : depth d v.val < h - j + r := by omega
      rw [subTree_inter_depthSet_gt hd v hv_lt hgt,
        Finset.sum_biUnion (pairwiseDisjoint_children_inter hd v hv_lt (h - j + r))]
    have hsum_ch' :
        (∑ w ∈ S, edgeLap w (parent d w) -
          ((1 / (S_sum d (j + 1) : ℝ)) • ∑ u ∈ S, edgeLap v u +
           ∑ r ∈ Finset.range j,
             (1 / ((S_sum d (j - r) : ℝ) * (S_sum d (j - r + 1) : ℝ))) •
               ∑ z ∈ subTree d h v ∩ depthSet d h (h - j + r),
                 cliqueLap (subTree d h z))).PosSemidef := by
      have heq :
          ∑ c : Fin d,
            (edgeLap v (ch c) +
              ∑ w ∈ (subTree d h (ch c)).erase (ch c), edgeLap w (parent d w) -
              ((1 / (S_sum d (j + 1) : ℝ)) • ∑ u ∈ subTree d h (ch c), edgeLap v u +
               ∑ r ∈ Finset.range j,
                 (1 / ((S_sum d (j - r) : ℝ) * (S_sum d (j - r + 1) : ℝ))) •
                   ∑ z ∈ subTree d h (ch c) ∩ depthSet d h (h - j + r),
                     cliqueLap (subTree d h z))) =
          ∑ w ∈ S, edgeLap w (parent d w) -
            ((1 / (S_sum d (j + 1) : ℝ)) • ∑ u ∈ S, edgeLap v u +
             ∑ r ∈ Finset.range j,
               (1 / ((S_sum d (j - r) : ℝ) * (S_sum d (j - r + 1) : ℝ))) •
                 ∑ z ∈ subTree d h v ∩ depthSet d h (h - j + r),
                   cliqueLap (subTree d h z)) := by
        rw [Finset.sum_sub_distrib, hedges, Finset.sum_add_distrib, ← Finset.smul_sum, hstar,
          hcliques]
      rwa [heq] at hsum_ch
    have hv_notS : v ∉ S := Finset.notMem_erase v (subTree d h v)
    have hp_notS : parent d v ∉ S := fun h =>
      parent_notMem_subTree hv_ne0 (Finset.mem_of_mem_erase h)
    have hvp : v ≠ parent d v := (parent_ne_self hv_ne0).symm
    set w0 : ℝ := 1 / (S_sum d (j + 1) : ℝ)
    have hw0_nonneg : 0 ≤ w0 := by positivity
    have hvl := virtual_leaf_splitting hv_notS hp_notS hvp hw0_nonneg
    have hinsert : insert v S = subTree d h v := Finset.insert_erase (self_mem_subTree v)
    have hScard : ((S.card : ℝ) + 1) = (nodeCount d (j + 1) : ℝ) := by
      have hc1 : S.card + 1 = (subTree d h v).card := by
        rw [← Finset.card_insert_of_notMem hv_notS, hinsert]
      have hc2 : (subTree d h v).card = nodeCount d (j + 1) :=
        subTree_card hd (j + 1) (by omega) v hv
      exact_mod_cast (hc1.trans hc2)
    have hS1_pos : (0 : ℝ) < (S_sum d (j + 1) : ℝ) := by
      exact_mod_cast S_sum_pos d (j + 1) (by omega)
    have hS2_pos : (0 : ℝ) < (S_sum d (j + 2) : ℝ) := by
      exact_mod_cast S_sum_pos d (j + 2) (by omega)
    have hS2_eq : (S_sum d (j + 2) : ℝ) = (S_sum d (j + 1) : ℝ) + (nodeCount d (j + 1) : ℝ) := by
      exact_mod_cast (rfl : S_sum d (j + 2) = S_sum d (j + 1) + nodeCount d (j + 1))
    have hcoeff1 : (1 / (1 + ((S.card : ℝ) + 1) * w0)) * w0 = 1 / (S_sum d (j + 2) : ℝ) := by
      rw [hScard]
      dsimp only [w0]
      have hne1 : (S_sum d (j + 1) : ℝ) ≠ 0 := hS1_pos.ne'
      have hne2 : (S_sum d (j + 2) : ℝ) ≠ 0 := hS2_pos.ne'
      field_simp [hne1, hne2]
      linarith
    have hcoeff2 : (1 / (1 + ((S.card : ℝ) + 1) * w0)) * w0 ^ 2 =
        1 / ((S_sum d (j + 1) : ℝ) * (S_sum d (j + 2) : ℝ)) := by
      rw [hScard]
      dsimp only [w0]
      have hne1 : (S_sum d (j + 1) : ℝ) ≠ 0 := hS1_pos.ne'
      have hne2 : (S_sum d (j + 2) : ℝ) ≠ 0 := hS2_pos.ne'
      field_simp [hne1, hne2]
      linarith
    have hvl' :
        ((edgeLap (parent d v) v + (1 / (S_sum d (j + 1) : ℝ)) • ∑ u ∈ S, edgeLap v u) -
          ((1 / (S_sum d (j + 2) : ℝ)) • ∑ u ∈ subTree d h v, edgeLap (parent d v) u +
           (1 / ((S_sum d (j + 1) : ℝ) * (S_sum d (j + 2) : ℝ))) •
             cliqueLap (subTree d h v))).PosSemidef := by
      have heq :
          (edgeLap v (parent d v) + w0 • ∑ u ∈ S, edgeLap v u) -
            (1 / (1 + ((S.card : ℝ) + 1) * w0)) •
              (w0 • ∑ u ∈ insert v S, edgeLap (parent d v) u + w0 ^ 2 • cliqueLap (insert v S)) =
          (edgeLap (parent d v) v + (1 / (S_sum d (j + 1) : ℝ)) • ∑ u ∈ S, edgeLap v u) -
            ((1 / (S_sum d (j + 2) : ℝ)) • ∑ u ∈ subTree d h v, edgeLap (parent d v) u +
             (1 / ((S_sum d (j + 1) : ℝ) * (S_sum d (j + 2) : ℝ))) •
               cliqueLap (subTree d h v)) := by
        rw [edgeLap_comm v (parent d v), hinsert, smul_add, smul_smul, smul_smul,
          hcoeff1, hcoeff2]
      rwa [heq] at hvl
    have hcomb := hvl'.add hsum_ch'
    have hrange :
        ∑ r ∈ Finset.range (j + 1),
          (1 / ((S_sum d (j + 1 - r) : ℝ) * (S_sum d (j + 1 - r + 1) : ℝ))) •
            ∑ z ∈ subTree d h v ∩ depthSet d h (h - (j + 1) + r),
              cliqueLap (subTree d h z) =
        (1 / ((S_sum d (j + 1) : ℝ) * (S_sum d (j + 2) : ℝ))) • cliqueLap (subTree d h v) +
        ∑ r ∈ Finset.range j,
          (1 / ((S_sum d (j - r) : ℝ) * (S_sum d (j - r + 1) : ℝ))) •
            ∑ z ∈ subTree d h v ∩ depthSet d h (h - j + r),
              cliqueLap (subTree d h z) := by
      rw [Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · simp only [Nat.sub_zero, add_zero]
        rw [← hv, subTree_inter_depthSet_self, Finset.sum_singleton]
      · refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : j + 1 - (r + 1) = j - r := by omega
        have h2 : h - (j + 1) + (r + 1) = h - j + r := by omega
        rw [h1, h2]
    have hfinal :
        ((edgeLap (parent d v) v + (1 / (S_sum d (j + 1) : ℝ)) • ∑ u ∈ S, edgeLap v u) -
          ((1 / (S_sum d (j + 2) : ℝ)) • ∑ u ∈ subTree d h v, edgeLap (parent d v) u +
           (1 / ((S_sum d (j + 1) : ℝ) * (S_sum d (j + 2) : ℝ))) •
             cliqueLap (subTree d h v))) +
        (∑ w ∈ S, edgeLap w (parent d w) -
          ((1 / (S_sum d (j + 1) : ℝ)) • ∑ u ∈ S, edgeLap v u +
           ∑ r ∈ Finset.range j,
             (1 / ((S_sum d (j - r) : ℝ) * (S_sum d (j - r + 1) : ℝ))) •
               ∑ z ∈ subTree d h v ∩ depthSet d h (h - j + r),
                 cliqueLap (subTree d h z))) =
        edgeLap (parent d v) v + ∑ w ∈ S, edgeLap w (parent d w) -
          ((1 / (S_sum d (j + 1 + 1) : ℝ)) • ∑ u ∈ subTree d h v, edgeLap (parent d v) u +
           ∑ r ∈ Finset.range (j + 1),
             (1 / ((S_sum d (j + 1 - r) : ℝ) * (S_sum d (j + 1 - r + 1) : ℝ))) •
               ∑ z ∈ subTree d h v ∩ depthSet d h (h - (j + 1) + r),
                 cliqueLap (subTree d h z)) := by
      rw [hrange]
      abel
    rwa [hfinal] at hcomb

/-- Main exported theorem: the interchange Laplacian of `T_h` dominates its hierarchical
Kron-reduced clique Laplacian `kronLap d h` in the Loewner (PSD) order. -/
theorem kron_reduction_psd (d h : ℕ) (hd : 2 ≤ d) (hh : 1 ≤ h) :
    (OMA_1912_06771.treeLap d h - OMA_1912_06771.kronLap d h).PosSemidef := by
  let root : Fin (nodeCount d h) := ⟨0, nodeCount_pos d h⟩
  have hroot_lt : depth d root.val < h := by
    show depth d 0 < h
    rw [depth_zero_eq]; omega
  let ch : Fin d → Fin (nodeCount d h) := child hd root hroot_lt
  have hch_psd : ∀ c : Fin d,
      (edgeLap root (ch c) +
        ∑ w ∈ (subTree d h (ch c)).erase (ch c), edgeLap w (parent d w) -
        ((1 / (S_sum d h : ℝ)) • ∑ u ∈ subTree d h (ch c), edgeLap root u +
         ∑ r ∈ Finset.range (h - 1),
           (1 / ((S_sum d (h - 1 - r) : ℝ) * (S_sum d (h - 1 - r + 1) : ℝ))) •
             ∑ z ∈ subTree d h (ch c) ∩ depthSet d h (h - (h - 1) + r),
               cliqueLap (subTree d h z))).PosSemidef := by
    intro c
    have hpc : parent d (ch c) = root := parent_child hd root hroot_lt c
    have hdc : depth d (ch c).val = h - (h - 1) := by
      rw [depth_child hd root hroot_lt c]
      show depth d 0 + 1 = h - (h - 1)
      rw [depth_zero_eq]; omega
    have hj : h - 1 + 1 = h := by omega
    simpa only [hpc, hj] using subtree_kron_psd hd (h - 1) (by omega) (ch c) hdc
  have hsum_ch := Matrix.posSemidef_sum (Finset.univ : Finset (Fin d)) fun c _ => hch_psd c
  have hbiUnion_univ :
      (Finset.univ : Finset (Fin (nodeCount d h))).erase root =
        Finset.univ.biUnion fun c : Fin d => subTree d h (ch c) := by
    rw [← subTree_zero d h]
    exact subTree_erase_eq_biUnion hd root hroot_lt
  have htree_eq : ∑ c : Fin d,
      (edgeLap root (ch c) + ∑ w ∈ (subTree d h (ch c)).erase (ch c), edgeLap w (parent d w)) =
      treeLap d h := by
    unfold treeLap
    rw [← Finset.add_sum_erase Finset.univ
      (fun v : Fin (nodeCount d h) => if v.val ≠ 0 then edgeLap v (parent d v) else 0)
      (Finset.mem_univ root)]
    have hz0 : (if root.val ≠ 0 then edgeLap root (parent d root) else 0) = 0 := by
      simp [root]
    rw [hz0, zero_add]
    have hnz : ∑ v ∈ Finset.univ.erase root,
        (if v.val ≠ 0 then edgeLap v (parent d v) else 0) =
        ∑ v ∈ Finset.univ.erase root, edgeLap v (parent d v) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hne : v ≠ root := (Finset.mem_erase.mp hv).1
      have hv0 : v.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [hv0]
    rw [hnz, hbiUnion_univ, Finset.sum_biUnion (pairwiseDisjoint_children hd root hroot_lt)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.add_sum_erase (subTree d h (ch c)) (fun w => edgeLap w (parent d w))
      (self_mem_subTree (ch c)), parent_child hd root hroot_lt c, edgeLap_comm (ch c) root]
  have hstar_eq : ∑ c : Fin d, ∑ u ∈ subTree d h (ch c), edgeLap root u =
      ∑ u : Fin (nodeCount d h), edgeLap root u := by
    rw [← Finset.sum_biUnion (pairwiseDisjoint_children hd root hroot_lt), ← hbiUnion_univ]
    rw [← Finset.add_sum_erase Finset.univ (fun u => edgeLap root u) (Finset.mem_univ root),
      edgeLap_self, zero_add]
  have hcliques_eq :
      ∑ c : Fin d, ∑ r ∈ Finset.range (h - 1),
        (1 / ((S_sum d (h - 1 - r) : ℝ) * (S_sum d (h - 1 - r + 1) : ℝ))) •
          ∑ z ∈ subTree d h (ch c) ∩ depthSet d h (h - (h - 1) + r),
            cliqueLap (subTree d h z) =
      ∑ r ∈ Finset.range (h - 1), kronCoeff d h (r + 1) • levelCliques d h (r + 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.smul_sum]
    have hcoeff : 1 / ((S_sum d (h - 1 - r) : ℝ) * (S_sum d (h - 1 - r + 1) : ℝ)) =
        kronCoeff d h (r + 1) := by
      unfold kronCoeff
      have hsub : h - (r + 1) = h - 1 - r := by omega
      simp [hsub]
    rw [hcoeff]
    congr 1
    have hr_eq : h - (h - 1) + r = r + 1 := by omega
    rw [hr_eq]
    have hgt : depth d root.val < r + 1 := by
      show depth d 0 < r + 1; rw [depth_zero_eq]; omega
    have hinter : depthSet d h (r + 1) =
        Finset.univ.biUnion fun c : Fin d =>
          subTree d h (ch c) ∩ depthSet d h (r + 1) := by
      have := subTree_inter_depthSet_gt hd root hroot_lt hgt
      rw [subTree_zero, Finset.univ_inter] at this
      exact this
    conv_rhs =>
      unfold levelCliques
      rw [hinter, Finset.sum_biUnion (pairwiseDisjoint_children_inter hd root hroot_lt (r + 1))]
  have hsum_ch' :
      (treeLap d h -
        ((1 / (S_sum d h : ℝ)) • ∑ u : Fin (nodeCount d h), edgeLap root u +
         ∑ r ∈ Finset.range (h - 1), kronCoeff d h (r + 1) • levelCliques d h (r + 1))).PosSemidef := by
    have heq :
        ∑ c : Fin d,
          (edgeLap root (ch c) +
            ∑ w ∈ (subTree d h (ch c)).erase (ch c), edgeLap w (parent d w) -
            ((1 / (S_sum d h : ℝ)) • ∑ u ∈ subTree d h (ch c), edgeLap root u +
             ∑ r ∈ Finset.range (h - 1),
               (1 / ((S_sum d (h - 1 - r) : ℝ) * (S_sum d (h - 1 - r + 1) : ℝ))) •
                 ∑ z ∈ subTree d h (ch c) ∩ depthSet d h (h - (h - 1) + r),
                   cliqueLap (subTree d h z))) =
        treeLap d h -
          ((1 / (S_sum d h : ℝ)) • ∑ u : Fin (nodeCount d h), edgeLap root u +
           ∑ r ∈ Finset.range (h - 1), kronCoeff d h (r + 1) • levelCliques d h (r + 1)) := by
      rw [Finset.sum_sub_distrib, htree_eq, Finset.sum_add_distrib, ← Finset.smul_sum, hstar_eq,
        hcliques_eq]
    rwa [heq] at hsum_ch
  have hroot_ineq := root_inequality (V := Fin (nodeCount d h)) (Finset.mem_univ root)
  have hroot_scaled := hroot_ineq.smul
    (show (0 : ℝ) ≤ 1 / ((nodeCount d h : ℝ) * (S_sum d h : ℝ)) by positivity)
  have hroot_psd :
      ((1 / (S_sum d h : ℝ)) • ∑ u : Fin (nodeCount d h), edgeLap root u -
        kronCoeff d h 0 • levelCliques d h 0).PosSemidef := by
    have hn_pos : (0 : ℝ) < (nodeCount d h : ℝ) := by exact_mod_cast nodeCount_pos d h
    have hS_pos : (0 : ℝ) < (S_sum d h : ℝ) := by exact_mod_cast S_sum_pos d h hh
    have hcard : ((Finset.univ : Finset (Fin (nodeCount d h))).card : ℝ) = (nodeCount d h : ℝ) := by
      simp
    have hlev0 : levelCliques d h 0 = cliqueLap (Finset.univ : Finset (Fin (nodeCount d h))) := by
      unfold levelCliques
      rw [depthSet_zero, Finset.sum_singleton, subTree_zero]
    have hk0 : kronCoeff d h 0 = 1 / ((nodeCount d h : ℝ) * (S_sum d h : ℝ)) := by
      simp [kronCoeff]
    have heq :
        (1 / ((nodeCount d h : ℝ) * (S_sum d h : ℝ))) •
          (((Finset.univ : Finset (Fin (nodeCount d h))).card : ℝ) •
            ∑ u ∈ (Finset.univ : Finset (Fin (nodeCount d h))), edgeLap root u -
            cliqueLap (Finset.univ : Finset (Fin (nodeCount d h)))) =
        (1 / (S_sum d h : ℝ)) • ∑ u : Fin (nodeCount d h), edgeLap root u -
          kronCoeff d h 0 • levelCliques d h 0 := by
      rw [hcard, hlev0, hk0, smul_sub, smul_smul]
      congr 2
      field_simp [hn_pos.ne', hS_pos.ne']
    rwa [heq] at hroot_scaled
  have hcomb := hsum_ch'.add hroot_psd
  have hkron_eq :
      kronCoeff d h 0 • levelCliques d h 0 +
      ∑ r ∈ Finset.range (h - 1), kronCoeff d h (r + 1) • levelCliques d h (r + 1) =
      kronLap d h := by
    unfold kronLap
    have hrange : Finset.range h = Finset.range ((h - 1) + 1) := by congr 1; omega
    conv_rhs => rw [hrange, Finset.sum_range_succ']
    rw [add_comm]
  have hfinal :
      (treeLap d h -
        ((1 / (S_sum d h : ℝ)) • ∑ u : Fin (nodeCount d h), edgeLap root u +
         ∑ r ∈ Finset.range (h - 1), kronCoeff d h (r + 1) • levelCliques d h (r + 1))) +
      ((1 / (S_sum d h : ℝ)) • ∑ u : Fin (nodeCount d h), edgeLap root u -
        kronCoeff d h 0 • levelCliques d h 0) =
      treeLap d h - kronLap d h := by
    rw [← hkron_eq]
    abel
  rwa [hfinal] at hcomb

end TreeKron

end OMA_1912_06771.Octopus
end Mod_Octopus

section Mod_TraceProduct

namespace OMA_1912_06771.TraceProduct

open scoped BigOperators Matrix
open OMA.S_arxiv_1912_06771
open OMA_1912_06771

/-! ### Section 1: Spectral and Matrix Exponential Utilities -/

section MatrixExpUtils

variable {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

lemma matExp_eq_tsum (A : Matrix ι ι ℝ) :
    matExp A = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k := by
  rw [matExp, NormedSpace.exp_eq_tsum ℝ]

lemma matExp_zero : matExp (0 : Matrix ι ι ℝ) = 1 := by
  rw [matExp, NormedSpace.exp_zero]

lemma matExp_add_of_commute {A B : Matrix ι ι ℝ} (h : Commute A B) :
    matExp (A + B) = matExp A * matExp B := by
  rw [matExp, matExp, matExp]
  exact Matrix.exp_add_of_commute A B h

lemma matExp_transpose (A : Matrix ι ι ℝ) :
    matExp Aᵀ = (matExp A)ᵀ := by
  rw [matExp, matExp]
  exact Matrix.exp_transpose A

lemma matExp_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (matExp A).IsSymm := by
  rw [matExp]
  exact hA.exp

lemma matExp_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (matExp A).IsHermitian := by
  rw [matExp]
  exact hA.exp

section OperatorNormHelpers

open scoped Matrix.Norms.Operator

lemma hasSum_matExp_series (A : Matrix ι ι ℝ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) (matExp A) := by
  rw [matExp_eq_operator_exp]
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A

lemma summable_matExp_series (A : Matrix ι ι ℝ) :
    Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) :=
  (hasSum_matExp_series A).summable

lemma hasSum_matExp_apply (A : Matrix ι ι ℝ) (i j : ι) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (A ^ k) i j) (matExp A i j) := by
  let evLin : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ev : Matrix ι ι ℝ →L[ℝ] ℝ := evLin.toContinuousLinearMap
  have hmap := (hasSum_matExp_series A).map ev ev.continuous
  exact hmap.congr_fun fun k => by
    change ev ((k.factorial : ℝ)⁻¹ • A ^ k) = _
    rw [map_smul]
    rfl

lemma matExp_apply_tsum (A : Matrix ι ι ℝ) (i j : ι) :
    matExp A i j = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (A ^ k) i j :=
  (hasSum_matExp_apply A i j).tsum_eq.symm

lemma summable_matExp_apply (A : Matrix ι ι ℝ) (i j : ι) :
    Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (A ^ k) i j) :=
  (hasSum_matExp_apply A i j).summable

end OperatorNormHelpers

lemma matExp_diagonal (v : ι → ℝ) :
    matExp (Matrix.diagonal v) = Matrix.diagonal (fun i => Real.exp (v i)) := by
  ext i j
  rw [matExp_apply_tsum]
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    have hpow : ∀ k : ℕ, (Matrix.diagonal v ^ k) i i = v i ^ k := by
      intro k
      rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply]
    simp_rw [hpow]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    simp only [smul_eq_mul]
  · simp only [Matrix.diagonal_apply_ne _ h]
    have hpow : ∀ k : ℕ, (Matrix.diagonal v ^ k) i j = 0 := by
      intro k
      rw [Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ h]
    simp_rw [hpow, mul_zero, tsum_zero]

lemma matExp_smul_one (c : ℝ) :
    matExp (c • (1 : Matrix ι ι ℝ)) = Real.exp c • (1 : Matrix ι ι ℝ) := by
  have h1 : c • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ => c) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have h2 : Real.exp c • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ => Real.exp c) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [h1, h2, matExp_diagonal]

lemma matExp_apply_nonneg_of_nonneg {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) (i j : ι) :
    0 ≤ matExp B i j := by
  rw [matExp_apply_tsum]
  refine tsum_nonneg fun k => mul_nonneg (by positivity) ?_
  have hpow : ∀ n : ℕ, ∀ a b : ι, 0 ≤ (B ^ n) a b := by
    intro n
    induction n with
    | zero =>
      intro a b
      by_cases h : a = b <;> simp [h]
    | succ n ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hB c b)
  exact hpow k i j

lemma matExp_smul_one_add_nonneg (c : ℝ) {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) (i j : ι) :
    0 ≤ matExp (c • (1 : Matrix ι ι ℝ) + B) i j := by
  have hcomm : Commute (c • (1 : Matrix ι ι ℝ)) B := by
    simp [Commute, SemiconjBy]
  rw [matExp_add_of_commute hcomm, matExp_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_nonneg c) (matExp_apply_nonneg_of_nonneg hB i j)

lemma matExp_submatrix_equiv (e : ι₁ ≃ ι₂) (A : Matrix ι₂ ι₂ ℝ) :
    (matExp A).submatrix e e = matExp (A.submatrix e e) := by
  ext i j
  simp only [Matrix.submatrix_apply]
  rw [matExp_apply_tsum, matExp_apply_tsum]
  congr 1
  ext k
  congr 1
  have hpow : ∀ n : ℕ, (A ^ n).submatrix e e = (A.submatrix e e) ^ n := by
    intro n
    induction n with
    | zero =>
      ext a b
      by_cases h : a = b <;> simp [h]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih, Matrix.submatrix_mul_equiv]
  exact congr_fun (congr_fun (hpow k) i) j

lemma matExp_intertwine {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : Matrix α α ℝ) (R : Matrix β β ℝ) (J : Matrix α β ℝ) (h : L * J = J * R) :
    matExp L * J = J * matExp R := by
  have hpow : ∀ k : ℕ, L ^ k * J = J * R ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [matExp_apply_tsum]
  calc
    ∑ c : α, (∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (L ^ k) a c) * J c b
      = ∑ c : α, ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * (L ^ k) a c) * J c b := by
          refine Finset.sum_congr rfl fun c _ => tsum_mul_right.symm
    _ = ∑' k : ℕ, ∑ c : α, ((k.factorial : ℝ)⁻¹ * (L ^ k) a c) * J c b := by
          rw [Summable.tsum_finsetSum fun c _ => (summable_matExp_apply L a c).mul_right (J c b)]
    _ = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (L ^ k * J) a b := by
          congr 1; ext k
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
    _ = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (J * R ^ k) a b := by
          congr 1; ext k; rw [hpow k]
    _ = ∑' k : ℕ, ∑ c : β, J a c * ((k.factorial : ℝ)⁻¹ * (R ^ k) c b) := by
          congr 1; ext k
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ c : β, ∑' k : ℕ, J a c * ((k.factorial : ℝ)⁻¹ * (R ^ k) c b) := by
          rw [Summable.tsum_finsetSum fun c _ => (summable_matExp_apply R c b).mul_left (J a c)]
    _ = ∑ c : β, J a c * (∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (R ^ k) c b) := by
          refine Finset.sum_congr rfl fun c _ => tsum_mul_left

lemma trace_matExp_eq_sum_exp_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Matrix.trace (matExp A) = ∑ i : ι, Real.exp (hA.eigenvalues i) := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self _
  have hU_mul' : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU_unit : IsUnit U := ⟨⟨U, star U, hU_mul, hU_mul'⟩, rfl⟩
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU_mul
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * U⁻¹ := by
    have hs := hA.spectral_theorem
    simpa [U, hU_inv, Unitary.conjStarAlgAut_apply, Function.comp_def] using hs
  conv_lhs => rw [hspec]
  rw [matExp, Matrix.exp_conj U _ hU_unit, ← matExp, matExp_diagonal,
    Matrix.trace_mul_cycle, hU_inv, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]

lemma trace_matExp_nonneg_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    0 ≤ Matrix.trace (matExp A) := by
  rw [trace_matExp_eq_sum_exp_eigenvalues hA]
  exact Finset.sum_nonneg fun i _ => Real.exp_nonneg _

lemma trace_one_sub_smul_pow_le_trace_matExp {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {c : ℝ} (hbound : (1 - c • A).PosSemidef) (k : ℕ) :
    Matrix.trace ((1 - c • A) ^ k) ≤ Matrix.trace (matExp (-((k : ℝ) * c) • A)) := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self _
  have hU_mul' : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU_mul
  have hU_unit : IsUnit U := ⟨⟨U, star U, hU_mul, hU_mul'⟩, rfl⟩
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    have hs := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hs
  have hP : 1 - c • A = U * Matrix.diagonal (fun i => 1 - c * hA.eigenvalues i) * star U := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    calc
      (1 : Matrix ι ι ℝ) - U * Matrix.diagonal (c • hA.eigenvalues) * star U
        = U * (1 : Matrix ι ι ℝ) * star U - U * Matrix.diagonal (c • hA.eigenvalues) * star U := by
            rw [Matrix.mul_one, hU_mul]
      _ = U * ((1 : Matrix ι ι ℝ) - Matrix.diagonal (c • hA.eigenvalues)) * star U := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => 1 - c * hA.eigenvalues i) * star U := by
            congr 2
            ext i j
            by_cases h : i = j <;> simp [h]
  have hPpow : ∀ n : ℕ,
      (1 - c • A) ^ n = U * Matrix.diagonal (fun i => (1 - c * hA.eigenvalues i) ^ n) * star U := by
    intro n
    induction n with
    | zero =>
      simp [hU_mul]
    | succ n ih =>
      rw [pow_succ, ih, hP]
      calc
        U * Matrix.diagonal (fun i => (1 - c * hA.eigenvalues i) ^ n) * star U *
            (U * Matrix.diagonal (fun i => 1 - c * hA.eigenvalues i) * star U)
          = U * (Matrix.diagonal (fun i => (1 - c * hA.eigenvalues i) ^ n) *
              (star U * U) * Matrix.diagonal (fun i => 1 - c * hA.eigenvalues i)) * star U := by
                simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (1 - c * hA.eigenvalues i) ^ (n + 1)) * star U := by
              rw [hU_mul', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              simp only [pow_succ]
  have htr_lhs : Matrix.trace ((1 - c • A) ^ k) = ∑ i : ι, (1 - c * hA.eigenvalues i) ^ k := by
    rw [hPpow k, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
  have htr_rhs : Matrix.trace (matExp (-((k : ℝ) * c) • A)) =
      ∑ i : ι, Real.exp (-((k : ℝ) * c) * hA.eigenvalues i) := by
    have hE : -((k : ℝ) * c) • A =
        U * Matrix.diagonal (fun i => -((k : ℝ) * c) * hA.eigenvalues i) * U⁻¹ := by
      conv_lhs => rw [hspec]
      rw [hU_inv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      rfl
    rw [hE, matExp, Matrix.exp_conj U _ hU_unit, ← matExp, matExp_diagonal,
      Matrix.trace_mul_cycle, hU_inv, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr_lhs, htr_rhs]
  refine Finset.sum_le_sum fun i _ => ?_
  have hnn : 0 ≤ 1 - c * hA.eigenvalues i := by
    have hdiag : (Matrix.diagonal (fun j => 1 - c * hA.eigenvalues j)).PosSemidef := by
      have hconj := hbound.conjTranspose_mul_mul_same U
      have heq : Uᴴ * (1 - c • A) * U = Matrix.diagonal (fun j => 1 - c * hA.eigenvalues j) := by
        rw [hP]
        change star U * (U * Matrix.diagonal (fun j => 1 - c * hA.eigenvalues j) * star U) * U = _
        calc
          star U * (U * Matrix.diagonal (fun j => 1 - c * hA.eigenvalues j) * star U) * U
            = (star U * U) * Matrix.diagonal (fun j => 1 - c * hA.eigenvalues j) * (star U * U) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun j => 1 - c * hA.eigenvalues j) := by
                rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
      rw [← heq]
      exact hconj
    simpa using hdiag.diag_nonneg (i := i)
  have hexp : 1 - c * hA.eigenvalues i ≤ Real.exp (-(c * hA.eigenvalues i)) := by
    linarith [Real.add_one_le_exp (-(c * hA.eigenvalues i))]
  calc
    (1 - c * hA.eigenvalues i) ^ k
      ≤ (Real.exp (-(c * hA.eigenvalues i))) ^ k := pow_le_pow_left₀ hnn hexp k
    _ = Real.exp ((k : ℝ) * (-(c * hA.eigenvalues i))) := (Real.exp_nat_mul _ k).symm
    _ = Real.exp (-((k : ℝ) * c) * hA.eigenvalues i) := by ring_nf

end MatrixExpUtils

/-! ### Section 2: PSD Monotonicity of Trace Exponential (Duhamel Derivative) -/

section PSDMonotonicity

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma hasDerivAt_trace_pow_add_smul (X H : Matrix ι ι ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Matrix.trace ((X + s • H) ^ k))
      (if k = 0 then 0 else (k : ℝ) * Matrix.trace ((X + t • H) ^ (k - 1) * H)) t := by
  let φ : ℝ → Matrix ι ι ℝ := fun s => X + s • H
  have hφ : HasDerivAt φ H t := by
    have h1 : HasDerivAt (fun s : ℝ => s • H) ((1 : ℝ) • H) t :=
      (hasDerivAt_id t).smul_const H
    have h2 : HasDerivAt (fun s : ℝ => X + s • H) (0 + (1 : ℝ) • H) t :=
      (hasDerivAt_const t X).add h1
    simpa [φ] using h2
  have hpow : HasDerivAt (fun s : ℝ => (φ s) ^ k)
      (∑ i ∈ Finset.range k, (φ t) ^ (k.pred - i) * H * (φ t) ^ i) t :=
    hφ.fun_pow' k
  let trCLM : Matrix ι ι ℝ →L[ℝ] ℝ := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  have htr : HasDerivAt (fun s : ℝ => trCLM ((φ s) ^ k))
      (trCLM (∑ i ∈ Finset.range k, (φ t) ^ (k.pred - i) * H * (φ t) ^ i)) t :=
    trCLM.hasFDerivAt.comp_hasDerivAt t hpow
  have hval : trCLM (∑ i ∈ Finset.range k, (φ t) ^ (k.pred - i) * H * (φ t) ^ i) =
      if k = 0 then 0 else (k : ℝ) * Matrix.trace ((X + t • H) ^ (k - 1) * H) := by
    change Matrix.trace (∑ i ∈ Finset.range k, (φ t) ^ (k.pred - i) * H * (φ t) ^ i) = _
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.pred_succ,
        Nat.add_sub_cancel, Matrix.trace_sum]
      have hterm : ∀ i ∈ Finset.range (m + 1),
          Matrix.trace ((φ t) ^ (m - i) * H * (φ t) ^ i) = Matrix.trace ((φ t) ^ m * H) := by
        intro i hi
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Matrix.trace_mul_cycle, ← pow_add, Nat.add_sub_of_le him]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hval] at htr
  exact htr

lemma hasDerivAt_trace_matExp_add_smul (X H : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Matrix.trace (matExp (X + s • H)))
      (Matrix.trace (matExp (X + t • H) * H)) t := by
  let trCLM : Matrix ι ι ℝ →L[ℝ] ℝ := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  have htr_eq : ∀ s : ℝ, Matrix.trace (matExp (X + s • H)) =
      ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * Matrix.trace ((X + s • H) ^ k) := by
    intro s
    have hmap := (hasSum_matExp_series (X + s • H)).map trCLM trCLM.continuous
    simpa [trCLM, smul_eq_mul] using hmap.tsum_eq.symm
  have htr_le : ∀ A : Matrix ι ι ℝ, |Matrix.trace A| ≤ (Fintype.card ι : ℝ) * ‖A‖ := by
    intro A
    have hdiag : ∀ i : ι, |A i i| ≤ ‖A‖ := fun i => by
      have h1 : ‖A i i‖₊ ≤ ∑ j : ι, ‖A i j‖₊ :=
        Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => bot_le) (Finset.mem_univ i)
      have h2 : ∑ j : ι, ‖A i j‖₊ ≤ ‖A‖₊ := by
        rw [Matrix.linfty_opNNNorm_def]
        exact Finset.le_sup (f := fun r => ∑ c : ι, ‖A r c‖₊) (Finset.mem_univ i)
      exact_mod_cast h1.trans h2
    calc
      |Matrix.trace A| = |∑ i : ι, A i i| := rfl
      _ ≤ ∑ i : ι, |A i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, ‖A‖ := Finset.sum_le_sum fun i _ => hdiag i
      _ = (Fintype.card ι : ℝ) * ‖A‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let g : ℕ → ℝ → ℝ := fun k s => (k.factorial : ℝ)⁻¹ * Matrix.trace ((X + s • H) ^ k)
  let g' : ℕ → ℝ → ℝ := fun k s =>
    if k = 0 then 0 else ((k - 1).factorial : ℝ)⁻¹ * Matrix.trace ((X + s • H) ^ (k - 1) * H)
  have hg : ∀ k s, HasDerivAt (g k) (g' k s) s := by
    intro k s
    have h1 := (hasDerivAt_trace_pow_add_smul X H k s).const_mul ((k.factorial : ℝ)⁻¹)
    have hval : (k.factorial : ℝ)⁻¹ *
        (if k = 0 then 0 else (k : ℝ) * Matrix.trace ((X + s • H) ^ (k - 1) * H)) = g' k s := by
      cases k with
      | zero => simp [g']
      | succ m =>
        simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
        have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hm]
    rw [hval] at h1
    exact h1
  let R : ℝ := |t| + 1
  let C : ℝ := ‖X‖ + R * ‖H‖ + 1
  let K : ℝ := max 1 ‖(1 : Matrix ι ι ℝ)‖
  let Nι : ℝ := Fintype.card ι
  let u : ℕ → ℝ := fun k =>
    if k = 0 then 0 else ((k - 1).factorial : ℝ)⁻¹ * (Nι * (K * C ^ (k - 1) * ‖H‖))
  have hu : Summable u := by
    have hbase : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹) * (Nι * (K * C ^ m * ‖H‖))) := by
      have hexp := Real.summable_pow_div_factorial C
      have hscaled := hexp.mul_left (Nι * K * ‖H‖)
      refine hscaled.congr fun m => ?_
      ring
    rw [← summable_nat_add_iff 1]
    exact hbase.congr fun m => by simp [u]
  have hg' : ∀ k s, s ∈ Metric.ball t 1 → ‖g' k s‖ ≤ u k := by
    intro k s hs
    cases k with
    | zero => simp [g', u]
    | succ m =>
      simp only [g', u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Real.norm_eq_abs]
      have hsR : |s| ≤ R := by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have := abs_sub_abs_le_abs_sub s t
        linarith
      have hnormX : ‖X + s • H‖ ≤ C := by
        calc
          ‖X + s • H‖ ≤ ‖X‖ + ‖s • H‖ := norm_add_le _ _
          _ = ‖X‖ + |s| * ‖H‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖X‖ + R * ‖H‖ := by gcongr
          _ ≤ C := by linarith
      have hC_nn : 0 ≤ C := by
        have := norm_nonneg X
        have := norm_nonneg H
        have : 0 ≤ R := by positivity
        nlinarith
      have hK_ge_one : 1 ≤ K := le_max_left _ _
      have hpow_le : ‖(X + s • H) ^ m‖ ≤ K * C ^ m := by
        cases m with
        | zero =>
          simp only [pow_zero, mul_one]
          exact le_max_right 1 ‖(1 : Matrix ι ι ℝ)‖
        | succ m' =>
          calc
            ‖(X + s • H) ^ (m' + 1)‖ ≤ ‖X + s • H‖ ^ (m' + 1) := norm_pow_le' _ (Nat.succ_pos m')
            _ ≤ C ^ (m' + 1) := by gcongr
            _ = 1 * C ^ (m' + 1) := (one_mul _).symm
            _ ≤ K * C ^ (m' + 1) := by gcongr
      have htr_bd : |Matrix.trace ((X + s • H) ^ m * H)| ≤ Nι * (K * C ^ m * ‖H‖) := by
        calc
          |Matrix.trace ((X + s • H) ^ m * H)|
            ≤ Nι * ‖(X + s • H) ^ m * H‖ := htr_le _
          _ ≤ Nι * (‖(X + s • H) ^ m‖ * ‖H‖) := by gcongr; exact norm_mul_le _ _
          _ ≤ Nι * (K * C ^ m * ‖H‖) := by gcongr
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m.factorial : ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left htr_bd (by positivity)
  have hg0 : Summable (fun k => g k t) := by
    have hmap := (hasSum_matExp_series (X + t • H)).map trCLM trCLM.continuous
    exact hmap.summable.congr fun k => by simp [g, trCLM, smul_eq_mul]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball t 1).isPreconnected (fun k s _ => hg k s) hg'
    (Metric.mem_ball_self zero_lt_one) hg0 (Metric.mem_ball_self zero_lt_one)
  have hderiv_val : ∑' k : ℕ, g' k t = Matrix.trace (matExp (X + t • H) * H) := by
    have hsum_g' : Summable (fun k => g' k t) :=
      hu.of_norm_bounded fun k => hg' k t (Metric.mem_ball_self zero_lt_one)
    rw [hsum_g'.tsum_eq_zero_add]
    simp only [g', ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    let mulRLin : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => Matrix.trace (A * H)
        map_add' := fun A B => by rw [Matrix.add_mul, Matrix.trace_add]
        map_smul' := fun r A => by simp }
    let mulR : Matrix ι ι ℝ →L[ℝ] ℝ := mulRLin.toContinuousLinearMap
    have hmap := (hasSum_matExp_series (X + t • H)).map mulR mulR.continuous
    simpa [mulR, mulRLin, smul_eq_mul] using hmap.tsum_eq
  rw [hderiv_val] at hderiv
  exact hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall htr_eq)

theorem trace_matExp_neg_smul_le_of_posSemidef {A B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) (hAB : (A - B).PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ) :
    Matrix.trace (matExp (-θ • A)) ≤ Matrix.trace (matExp (-θ • B)) := by
  let X : Matrix ι ι ℝ := -θ • B
  let H : Matrix ι ι ℝ := -θ • (A - B)
  let f : ℝ → ℝ := fun s => Matrix.trace (matExp (X + s • H))
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (Matrix.trace (matExp (X + s • H) * H)) s :=
    fun s => hasDerivAt_trace_matExp_add_smul X H s
  have hf_diff : Differentiable ℝ f := fun s => (hf_deriv s).differentiableAt
  have hf_nonpos : ∀ s : ℝ, deriv f s ≤ 0 := by
    intro s
    rw [(hf_deriv s).deriv]
    let Y : Matrix ι ι ℝ := X + s • H
    have hY_symm : Y.IsHermitian := by
      have hX : X.IsHermitian := by
        simpa [X, Matrix.IsHermitian] using congr_arg ((-θ) • ·) hB.eq
      have hH : H.IsHermitian := by
        simpa [H, Matrix.IsHermitian] using congr_arg ((-θ) • ·) hAB.1.eq
      have hsH : (s • H).IsHermitian := by
        simpa [Matrix.IsHermitian] using congr_arg (s • ·) hH.eq
      exact hX.add hsH
    let M : Matrix ι ι ℝ := matExp ((1 / 2 : ℝ) • Y)
    have hM_herm : M.IsHermitian := by
      apply matExp_isHermitian
      simpa [Matrix.IsHermitian] using congr_arg ((1 / 2 : ℝ) • ·) hY_symm.eq
    have hMM : M * M = matExp Y := by
      rw [← matExp_add_of_commute (Commute.refl _)]
      congr 1
      rw [← add_smul]
      norm_num
    have htr_eq : Matrix.trace (matExp Y * H) = -θ * Matrix.trace (Mᴴ * (A - B) * M) := by
      rw [← hMM]
      simp only [H, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [hM_herm.eq, Matrix.mul_assoc, Matrix.trace_mul_comm M (M * (A - B))]
    rw [htr_eq]
    have hpsd : (Mᴴ * (A - B) * M).PosSemidef := hAB.conjTranspose_mul_mul_same M
    have htr_nn : 0 ≤ Matrix.trace (Mᴴ * (A - B) * M) := hpsd.trace_nonneg
    nlinarith
  have hanti : Antitone f := antitone_of_deriv_nonpos hf_diff hf_nonpos
  have hle : f 1 ≤ f 0 := hanti (by norm_num : (0 : ℝ) ≤ 1)
  have hf0 : f 0 = Matrix.trace (matExp (-θ • B)) := by
    simp [f, X]
  have hf1 : f 1 = Matrix.trace (matExp (-θ • A)) := by
    have heq : X + (1 : ℝ) • H = -θ • A := by
      simp only [X, H, one_smul, smul_sub]
      abel
    dsimp only [f]
    rw [heq]
  linarith

end PSDMonotonicity

/-! ### Section 3: Permutation Matrix Symmetries, Invariance, and L2 Bound -/

section PermInvariance

section BasicInv

variable {G : Type*} [Group G]

def IsLeftMulInv (M : Matrix G G ℝ) : Prop :=
  ∀ ρ σ τ : G, M (ρ * σ) (ρ * τ) = M σ τ

def IsRightMulInv (M : Matrix G G ℝ) : Prop :=
  ∀ ρ σ τ : G, M (σ * ρ) (τ * ρ) = M σ τ

lemma isLeftMulInv_zero : IsLeftMulInv (0 : Matrix G G ℝ) := fun _ _ _ => rfl

lemma isLeftMulInv_one [DecidableEq G] : IsLeftMulInv (1 : Matrix G G ℝ) := by
  intro ρ σ τ
  simp [Matrix.one_apply]

lemma isLeftMulInv_add {A B : Matrix G G ℝ} (hA : IsLeftMulInv A) (hB : IsLeftMulInv B) :
    IsLeftMulInv (A + B) := by
  intro ρ σ τ
  simp [hA ρ σ τ, hB ρ σ τ]

lemma isLeftMulInv_sub {A B : Matrix G G ℝ} (hA : IsLeftMulInv A) (hB : IsLeftMulInv B) :
    IsLeftMulInv (A - B) := by
  intro ρ σ τ
  simp [hA ρ σ τ, hB ρ σ τ]

lemma isLeftMulInv_neg {A : Matrix G G ℝ} (hA : IsLeftMulInv A) :
    IsLeftMulInv (-A) := by
  intro ρ σ τ
  simp [hA ρ σ τ]

lemma isLeftMulInv_smul (c : ℝ) {A : Matrix G G ℝ} (hA : IsLeftMulInv A) :
    IsLeftMulInv (c • A) := by
  intro ρ σ τ
  simp [hA ρ σ τ]

lemma isLeftMulInv_sum {α : Type*} (s : Finset α) (f : α → Matrix G G ℝ)
    (hf : ∀ a ∈ s, IsLeftMulInv (f a)) : IsLeftMulInv (∑ a ∈ s, f a) := by
  intro ρ σ τ
  simp only [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun a ha => hf a ha ρ σ τ

lemma isRightMulInv_zero : IsRightMulInv (0 : Matrix G G ℝ) := fun _ _ _ => rfl

lemma isRightMulInv_one [DecidableEq G] : IsRightMulInv (1 : Matrix G G ℝ) := by
  intro ρ σ τ
  simp [Matrix.one_apply]

lemma isRightMulInv_add {A B : Matrix G G ℝ} (hA : IsRightMulInv A) (hB : IsRightMulInv B) :
    IsRightMulInv (A + B) := by
  intro ρ σ τ
  simp [hA ρ σ τ, hB ρ σ τ]

lemma isRightMulInv_sub {A B : Matrix G G ℝ} (hA : IsRightMulInv A) (hB : IsRightMulInv B) :
    IsRightMulInv (A - B) := by
  intro ρ σ τ
  simp [hA ρ σ τ, hB ρ σ τ]

lemma isRightMulInv_smul (c : ℝ) {A : Matrix G G ℝ} (hA : IsRightMulInv A) :
    IsRightMulInv (c • A) := by
  intro ρ σ τ
  simp [hA ρ σ τ]

end BasicInv

section FiniteInv

variable {G : Type*} [Group G] [Fintype G]

lemma isLeftMulInv_mul {A B : Matrix G G ℝ} (hA : IsLeftMulInv A) (hB : IsLeftMulInv B) :
    IsLeftMulInv (A * B) := by
  intro ρ σ τ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv (Equiv.mulLeft ρ)
    (fun π => A σ π * B π τ)
    (fun π => A (ρ * σ) π * B π (ρ * τ))
    (fun π => by
      change A σ π * B π τ = A (ρ * σ) (ρ * π) * B (ρ * π) (ρ * τ)
      rw [hA ρ σ π, hB ρ π τ])).symm

lemma isLeftMulInv_pow [DecidableEq G] {A : Matrix G G ℝ} (hA : IsLeftMulInv A) (k : ℕ) :
    IsLeftMulInv (A ^ k) := by
  induction k with
  | zero => exact isLeftMulInv_one
  | succ k ih => rw [pow_succ]; exact isLeftMulInv_mul ih hA

lemma isLeftMulInv_matExp [DecidableEq G] {A : Matrix G G ℝ} (hA : IsLeftMulInv A) :
    IsLeftMulInv (matExp A) := by
  intro ρ σ τ
  rw [matExp_apply_tsum, matExp_apply_tsum]
  congr 1; ext k
  rw [isLeftMulInv_pow hA k ρ σ τ]

lemma trace_eq_card_mul_one_one {M : Matrix G G ℝ} (hM : IsLeftMulInv M) :
    Matrix.trace M = (Fintype.card G : ℝ) * M 1 1 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have hconst : ∀ σ : G, M σ σ = M 1 1 := fun σ => by
    have := hM σ 1 1
    simpa using this
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma isRightMulInv_mul {A B : Matrix G G ℝ} (hA : IsRightMulInv A) (hB : IsRightMulInv B) :
    IsRightMulInv (A * B) := by
  intro ρ σ τ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv (Equiv.mulRight ρ)
    (fun π => A σ π * B π τ)
    (fun π => A (σ * ρ) π * B π (τ * ρ))
    (fun π => by
      change A σ π * B π τ = A (σ * ρ) (π * ρ) * B (π * ρ) (τ * ρ)
      rw [hA ρ σ π, hB ρ π τ])).symm

lemma isRightMulInv_pow [DecidableEq G] {A : Matrix G G ℝ} (hA : IsRightMulInv A) (k : ℕ) :
    IsRightMulInv (A ^ k) := by
  induction k with
  | zero => exact isRightMulInv_one
  | succ k ih => rw [pow_succ]; exact isRightMulInv_mul ih hA

lemma isRightMulInv_matExp [DecidableEq G] {A : Matrix G G ℝ} (hA : IsRightMulInv A) :
    IsRightMulInv (matExp A) := by
  intro ρ σ τ
  rw [matExp_apply_tsum, matExp_apply_tsum]
  congr 1; ext k
  rw [isRightMulInv_pow hA k ρ σ τ]

lemma matExp_one_apply_le_one_one [DecidableEq G] {K : Matrix G G ℝ} (hK_symm : K.IsSymm)
    (hK_inv : IsLeftMulInv K) (π : G) :
    matExp K 1 π ≤ matExp K 1 1 := by
  let M : Matrix G G ℝ := matExp ((1 / 2 : ℝ) • K)
  have hM_symm : M.IsSymm := matExp_isSymm (by
    simpa [Matrix.IsSymm] using congr_arg ((1 / 2 : ℝ) • ·) hK_symm.eq)
  have hM_inv : IsLeftMulInv M := isLeftMulInv_matExp (isLeftMulInv_smul _ hK_inv)
  have hMM : M * M = matExp K := by
    rw [← matExp_add_of_commute (Commute.refl _)]
    congr 1
    rw [← add_smul]
    norm_num
  have hMM_inv : IsLeftMulInv (M * M) := isLeftMulInv_mul hM_inv hM_inv
  rw [← hMM, Matrix.mul_apply]
  have hle : ∑ γ : G, M 1 γ * M γ π ≤ (1 / 2 : ℝ) * (∑ γ : G, (M 1 γ) ^ 2 + ∑ γ : G, (M γ π) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    nlinarith [sq_nonneg (M 1 γ - M γ π)]
  have h1 : ∑ γ : G, (M 1 γ) ^ 2 = (M * M) 1 1 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hsym : M γ 1 = M 1 γ := congr_fun (congr_fun hM_symm.eq 1) γ
    rw [sq, hsym]
  have h2 : ∑ γ : G, (M γ π) ^ 2 = (M * M) 1 1 := by
    have hpi : (M * M) π π = (M * M) 1 1 := by simpa using hMM_inv π 1 1
    rw [← hpi, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hsym : M π γ = M γ π := congr_fun (congr_fun hM_symm.eq γ) π
    rw [sq, hsym]
  rw [h1, h2] at hle
  linarith

end FiniteInv

end PermInvariance

section GraphLaplacians

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma swapMat_apply_eq_mul (u v : V) (σ τ : Equiv.Perm V) :
    swapMat u v σ τ = if σ * Equiv.swap u v = τ then 1 else 0 := by
  simp only [swapMat, Matrix.of_apply]
  have h : (Equiv.swap u v).trans σ = σ * Equiv.swap u v := rfl
  rw [h]

lemma swapMat_isSymm (u v : V) : (swapMat u v).IsSymm := by
  ext σ τ
  simp only [Matrix.transpose_apply, swapMat_apply_eq_mul]
  have h : τ * Equiv.swap u v = σ ↔ σ * Equiv.swap u v = τ := by
    constructor <;> intro heq <;> subst heq <;> simp [mul_assoc]
  simp [h]

lemma swapMat_isHermitian (u v : V) : (swapMat u v).IsHermitian :=
  swapMat_isSymm u v

lemma swapMat_isLeftMulInv (u v : V) : IsLeftMulInv (swapMat u v) := by
  intro ρ σ τ
  simp only [swapMat_apply_eq_mul, mul_assoc, mul_right_inj]

lemma swapMat_mul_self (u v : V) : swapMat u v * swapMat u v = 1 := by
  ext σ τ
  rw [Matrix.mul_apply]
  simp_rw [swapMat_apply_eq_mul]
  have hsum : (∑ π : Equiv.Perm V,
      (if σ * Equiv.swap u v = π then (1 : ℝ) else 0) *
        (if π * Equiv.swap u v = τ then (1 : ℝ) else 0)) =
      if (σ * Equiv.swap u v) * Equiv.swap u v = τ then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (σ * Equiv.swap u v)]
    · simp
    · intro π _ hne
      simp [hne.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hsum, mul_assoc, Equiv.swap_mul_self, mul_one]
  simp [Matrix.one_apply]

lemma swapMat_nonneg (u v : V) (σ τ : Equiv.Perm V) : 0 ≤ swapMat u v σ τ := by
  rw [swapMat_apply_eq_mul]
  split_ifs <;> norm_num

lemma swapMat_row_sum (u v : V) (σ : Equiv.Perm V) :
    ∑ τ : Equiv.Perm V, swapMat u v σ τ = 1 := by
  simp_rw [swapMat_apply_eq_mul]
  simp

lemma edgeLap_isSymm (u v : V) : (edgeLap u v).IsSymm := by
  rw [edgeLap]
  exact Matrix.isSymm_one.sub (swapMat_isSymm u v)

lemma edgeLap_isHermitian (u v : V) : (edgeLap u v).IsHermitian :=
  edgeLap_isSymm u v

lemma edgeLap_isLeftMulInv (u v : V) : IsLeftMulInv (edgeLap u v) :=
  isLeftMulInv_sub isLeftMulInv_one (swapMat_isLeftMulInv u v)

lemma edgeLap_posSemidef (u v : V) : (edgeLap u v).PosSemidef := by
  have heq : edgeLap u v = (1 / 2 : ℝ) • ((edgeLap u v)ᴴ * edgeLap u v) := by
    rw [(edgeLap_isHermitian u v).eq, edgeLap]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, swapMat_mul_self]
    ext σ τ
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    ring
  rw [heq]
  exact (Matrix.posSemidef_conjTranspose_mul_self (edgeLap u v)).smul (by norm_num)

lemma two_one_sub_edgeLap_posSemidef (u v : V) :
    ((2 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) - edgeLap u v).PosSemidef := by
  let A := (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) + swapMat u v
  have hA_herm : A.IsHermitian := Matrix.isHermitian_one.add (swapMat_isHermitian u v)
  have heq : (2 : ℝ) • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) - edgeLap u v =
      (1 / 2 : ℝ) • (Aᴴ * A) := by
    rw [hA_herm.eq]
    simp only [A, edgeLap, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      swapMat_mul_self]
    ext σ τ
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    ring
  rw [heq]
  exact (Matrix.posSemidef_conjTranspose_mul_self A).smul (by norm_num)

lemma edgeLap_row_sum (u v : V) (σ : Equiv.Perm V) :
    ∑ τ : Equiv.Perm V, edgeLap u v σ τ = 0 := by
  simp only [edgeLap, Matrix.sub_apply, Finset.sum_sub_distrib, swapMat_row_sum]
  simp [Matrix.one_apply]

lemma cliqueLap_isSymm (S : Finset V) : (cliqueLap S).IsSymm := by
  rw [cliqueLap]
  have hsum : (∑ u ∈ S, ∑ v ∈ S, edgeLap u v).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun v _ => (edgeLap_isSymm u v).eq
  rw [Matrix.IsSymm, Matrix.transpose_smul, hsum.eq]

lemma cliqueLap_isHermitian (S : Finset V) : (cliqueLap S).IsHermitian :=
  cliqueLap_isSymm S

lemma cliqueLap_isLeftMulInv (S : Finset V) : IsLeftMulInv (cliqueLap S) := by
  rw [cliqueLap]
  exact isLeftMulInv_smul _ (isLeftMulInv_sum _ _ fun u _ =>
    isLeftMulInv_sum _ _ fun v _ => edgeLap_isLeftMulInv u v)

lemma swapMat_mul_right (u v : V) (ρ σ τ : Equiv.Perm V) :
    swapMat u v (σ * ρ) (τ * ρ) = swapMat (ρ u) (ρ v) σ τ := by
  simp only [swapMat_apply_eq_mul]
  have hconj : ρ * Equiv.swap u v * ρ⁻¹ = Equiv.swap (ρ u) (ρ v) := by
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases h1 : x = ρ u
    · subst h1; simp
    · by_cases h2 : x = ρ v
      · subst h2; simp
      · have h1' : ρ⁻¹ x ≠ u := fun h => h1 (by simpa using congr_arg ρ h)
        have h2' : ρ⁻¹ x ≠ v := fun h => h2 (by simpa using congr_arg ρ h)
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp
  have hiff : σ * ρ * Equiv.swap u v = τ * ρ ↔ σ * Equiv.swap (ρ u) (ρ v) = τ := by
    rw [← hconj]
    constructor
    · intro h
      have := congr_arg (· * ρ⁻¹) h
      simpa [mul_assoc] using this
    · intro h
      have := congr_arg (· * ρ) h
      simpa [mul_assoc] using this
  simp [hiff]

lemma cliqueLap_univ_isRightMulInv :
    IsRightMulInv (cliqueLap (Finset.univ : Finset V)) := by
  intro ρ σ τ
  simp only [cliqueLap, Matrix.smul_apply, Matrix.sum_apply, edgeLap, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  congr 1
  have hiff : σ * ρ = τ * ρ ↔ σ = τ := mul_left_inj ρ
  simp_rw [hiff, swapMat_mul_right]
  exact Fintype.sum_equiv ρ
    (fun u => ∑ v : V, ((if σ = τ then (1 : ℝ) else 0) - swapMat (ρ u) (ρ v) σ τ))
    (fun u => ∑ v : V, ((if σ = τ then (1 : ℝ) else 0) - swapMat u v σ τ))
    (fun u => Fintype.sum_equiv ρ
      (fun v => (if σ = τ then (1 : ℝ) else 0) - swapMat (ρ u) (ρ v) σ τ)
      (fun v => (if σ = τ then (1 : ℝ) else 0) - swapMat (ρ u) v σ τ)
      (fun _ => rfl))

lemma treeLap_isSymm (d h : ℕ) : (treeLap d h).IsSymm := by
  rw [treeLap, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v.val ≠ 0 <;> simp [hv, (edgeLap_isSymm _ _).eq]

lemma treeLap_isHermitian (d h : ℕ) : (treeLap d h).IsHermitian :=
  treeLap_isSymm d h

lemma treeLap_isLeftMulInv (d h : ℕ) : IsLeftMulInv (treeLap d h) := by
  rw [treeLap]
  refine isLeftMulInv_sum _ _ fun v _ => ?_
  by_cases hv : v.val ≠ 0
  · simpa [hv] using edgeLap_isLeftMulInv v (parent d v)
  · simpa [hv] using isLeftMulInv_zero

lemma treeLap_row_sum (d h : ℕ) (σ : Equiv.Perm (Fin (nodeCount d h))) :
    ∑ τ, treeLap d h σ τ = 0 := by
  simp only [treeLap, Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : v.val ≠ 0
  · simpa [hv] using edgeLap_row_sum v (parent d v) σ
  · simp [hv]

lemma kronLap_isSymm (d h : ℕ) : (kronLap d h).IsSymm := by
  rw [kronLap, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.transpose_smul, levelCliques, Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ => (cliqueLap_isSymm _).eq

lemma kronLap_isHermitian (d h : ℕ) : (kronLap d h).IsHermitian :=
  kronLap_isSymm d h

lemma card_nonroot (d h : ℕ) :
    (Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0)).card =
      nodeCount d h - 1 := by
  have h0 : (⟨0, nodeCount_pos d h⟩ : Fin (nodeCount d h)) ∈ (Finset.univ : Finset _) :=
    Finset.mem_univ _
  have heq : (Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0)) =
      Finset.univ.erase ⟨0, nodeCount_pos d h⟩ := by
    ext v; simp [Fin.ext_iff]
  rw [heq, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin]

lemma two_sub_one_mul_one_sub_treeLap_posSemidef (d h : ℕ) (hd : 2 ≤ d) (hh : 1 ≤ h) :
    ((2 * ((nodeCount d h : ℝ) - 1)) • (1 : Matrix _ _ ℝ) - treeLap d h).PosSemidef := by
  have hn2 : 2 ≤ nodeCount d h := two_le_nodeCount hd hh
  have heq : (2 * ((nodeCount d h : ℝ) - 1)) • (1 : Matrix _ _ ℝ) - treeLap d h =
      ∑ v ∈ Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0),
        ((2 : ℝ) • (1 : Matrix _ _ ℝ) - edgeLap v (parent d v)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_nonroot]
    have htree : treeLap d h =
        ∑ v ∈ Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0),
          edgeLap v (parent d v) := by
      rw [treeLap, Finset.sum_filter]
    rw [← htree]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_sub (by omega), Nat.cast_one, mul_comm]
  rw [heq]
  exact Matrix.posSemidef_sum _ fun v _ => two_one_sub_edgeLap_posSemidef v (parent d v)

lemma transition_isSymm (d h : ℕ) (hd : 2 ≤ d) (hh : 1 ≤ h) :
    (transition d h).IsSymm := by
  rw [transition_eq_one_sub_treeLap d h hd hh, Matrix.IsSymm, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_smul, (treeLap_isSymm d h).eq]

lemma transition_isLeftMulInv (d h : ℕ) (hd : 2 ≤ d) (hh : 1 ≤ h) :
    IsLeftMulInv (transition d h) := by
  rw [transition_eq_one_sub_treeLap d h hd hh]
  exact isLeftMulInv_sub isLeftMulInv_one (isLeftMulInv_smul _ (treeLap_isLeftMulInv d h))

lemma transition_posSemidef (d h : ℕ) (hd : 2 ≤ d) (hh : 1 ≤ h) :
    (transition d h).PosSemidef := by
  have hn2 : 2 ≤ nodeCount d h := two_le_nodeCount hd hh
  have hn_pos : (0 : ℝ) < (nodeCount d h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ nodeCount d h := by exact_mod_cast hn2
    linarith
  have heq : transition d h = (1 / (2 * ((nodeCount d h : ℝ) - 1))) •
      ((2 * ((nodeCount d h : ℝ) - 1)) • (1 : Matrix _ _ ℝ) - treeLap d h) := by
    rw [transition_eq_one_sub_treeLap d h hd hh, smul_sub, smul_smul]
    have hne : (2 * ((nodeCount d h : ℝ) - 1)) ≠ 0 := by linarith
    field_simp [hne]
    simp
  rw [heq]
  exact (two_sub_one_mul_one_sub_treeLap_posSemidef d h hd hh).smul (by positivity)

lemma transition_row_sum (d h : ℕ) (hd : 2 ≤ d) (hh : 1 ≤ h)
    (σ : Equiv.Perm (Fin (nodeCount d h))) :
    ∑ τ, transition d h σ τ = 1 := by
  rw [transition_eq_one_sub_treeLap d h hd hh]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, treeLap_row_sum, mul_zero, sub_zero]
  simp [Matrix.one_apply]

lemma transition_pow_row_sum (d h : ℕ) (hd : 2 ≤ d) (hh : 1 ≤ h) (t : ℕ)
    (σ : Equiv.Perm (Fin (nodeCount d h))) :
    ∑ τ, (transition d h ^ t) σ τ = 1 := by
  induction t generalizing σ with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ']
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ π, ∑ τ, transition d h σ π * (transition d h ^ t) π τ
        = ∑ π, transition d h σ π * ∑ τ, (transition d h ^ t) π τ := by
            refine Finset.sum_congr rfl fun π _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ π, transition d h σ π := by simp_rw [ih, mul_one]
      _ = 1 := transition_row_sum d h hd hh σ

theorem four_mul_tv_sq_add_one_le_trace_matExp_treeLap (d h T : ℕ) (hd : 2 ≤ d) (hh : 1 ≤ h) :
    4 * (totalVariation d h T) ^ 2 + 1 ≤
      Matrix.trace (matExp (-((T : ℝ) / ((nodeCount d h : ℝ) - 1)) • treeLap d h)) := by
  let P := transition d h
  let G := Equiv.Perm (Fin (nodeCount d h))
  have hN : (Fintype.card G : ℝ) = ((nodeCount d h).factorial : ℝ) := by
    simp [G, Fintype.card_perm]
  have hN_pos : (0 : ℝ) < ((nodeCount d h).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (nodeCount d h)
  have hN_ne : ((nodeCount d h).factorial : ℝ) ≠ 0 := ne_of_gt hN_pos
  have htv : 2 * totalVariation d h T =
      ∑ σ : G, |(P ^ T) 1 σ - 1 / ((nodeCount d h).factorial : ℝ)| := by
    rw [totalVariation]
    have hone : (Equiv.refl (Fin (nodeCount d h))) = (1 : G) := rfl
    rw [hone]
    ring
  have hcs : (2 * totalVariation d h T) ^ 2 ≤
      ((nodeCount d h).factorial : ℝ) *
        ∑ σ : G, ((P ^ T) 1 σ - 1 / ((nodeCount d h).factorial : ℝ)) ^ 2 := by
    rw [htv]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G))
      (f := fun σ : G => |(P ^ T) 1 σ - 1 / ((nodeCount d h).factorial : ℝ)|)
    simp only [Finset.card_univ, sq_abs] at h
    simpa [hN] using h
  have hexpand : ∑ σ : G, ((P ^ T) 1 σ - 1 / ((nodeCount d h).factorial : ℝ)) ^ 2 =
      (∑ σ : G, ((P ^ T) 1 σ) ^ 2) - 1 / ((nodeCount d h).factorial : ℝ) := by
    have hrow : ∑ σ : G, (P ^ T) 1 σ = 1 := transition_pow_row_sum d h hd hh T 1
    calc
      ∑ σ : G, ((P ^ T) 1 σ - 1 / ((nodeCount d h).factorial : ℝ)) ^ 2
        = ∑ σ : G, (((P ^ T) 1 σ) ^ 2 -
            2 * (1 / ((nodeCount d h).factorial : ℝ)) * (P ^ T) 1 σ +
            (1 / ((nodeCount d h).factorial : ℝ)) ^ 2) := by
              refine Finset.sum_congr rfl fun σ _ => by ring
      _ = (∑ σ : G, ((P ^ T) 1 σ) ^ 2) -
            2 * (1 / ((nodeCount d h).factorial : ℝ)) * (∑ σ : G, (P ^ T) 1 σ) +
            ∑ _σ : G, (1 / ((nodeCount d h).factorial : ℝ)) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ σ : G, ((P ^ T) 1 σ) ^ 2) - 1 / ((nodeCount d h).factorial : ℝ) := by
              rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
              field_simp [hN_ne]
              ring
  have hL2 : 4 * (totalVariation d h T) ^ 2 + 1 ≤
      ((nodeCount d h).factorial : ℝ) * ∑ σ : G, ((P ^ T) 1 σ) ^ 2 := by
    rw [hexpand] at hcs
    have h1 : ((nodeCount d h).factorial : ℝ) *
        ((∑ σ : G, ((P ^ T) 1 σ) ^ 2) - 1 / ((nodeCount d h).factorial : ℝ)) =
        ((nodeCount d h).factorial : ℝ) * (∑ σ : G, ((P ^ T) 1 σ) ^ 2) - 1 := by
      field_simp [hN_ne]
    nlinarith
  have hsymmT : (P ^ T).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_pow, (transition_isSymm d h hd hh).eq]
  have hsum_sq : ∑ σ : G, ((P ^ T) 1 σ) ^ 2 = (P ^ (2 * T)) 1 1 := by
    rw [two_mul, pow_add, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsym : (P ^ T) σ 1 = (P ^ T) 1 σ := congr_fun (congr_fun hsymmT.eq 1) σ
    rw [sq, hsym]
  have htr : ((nodeCount d h).factorial : ℝ) * (P ^ (2 * T)) 1 1 = Matrix.trace (P ^ (2 * T)) := by
    rw [← hN]
    exact (trace_eq_card_mul_one_one (isLeftMulInv_pow (transition_isLeftMulInv d h hd hh) (2 * T))).symm
  have hstep1 : 4 * (totalVariation d h T) ^ 2 + 1 ≤ Matrix.trace (P ^ (2 * T)) := by
    rwa [hsum_sq, htr] at hL2
  have hn2 : 2 ≤ nodeCount d h := two_le_nodeCount hd hh
  have hn_pos : (0 : ℝ) < (nodeCount d h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ nodeCount d h := by exact_mod_cast hn2
    linarith
  let c : ℝ := 1 / (2 * ((nodeCount d h : ℝ) - 1))
  have hP_eq : P = 1 - c • treeLap d h := transition_eq_one_sub_treeLap d h hd hh
  have hbound : (1 - c • treeLap d h).PosSemidef := by
    rw [← hP_eq]
    exact transition_posSemidef d h hd hh
  have hstep2 := trace_one_sub_smul_pow_le_trace_matExp (treeLap_isHermitian d h) hbound (2 * T)
  have hcoeff : -(((2 * T : ℕ) : ℝ) * c) = -((T : ℝ) / ((nodeCount d h : ℝ) - 1)) := by
    simp only [c, Nat.cast_mul, Nat.cast_ofNat]
    have hne : (nodeCount d h : ℝ) - 1 ≠ 0 := ne_of_gt hn_pos
    field_simp [hne]
  rw [← hP_eq, hcoeff] at hstep2
  exact hstep1.trans hstep2

end GraphLaplacians

/-! ### Section 4: Tree Combinatorics and Canonical Subtree Splitting -/

section TreeCombinatorics

lemma depth_zero_iff (d v : ℕ) : depth d v = 0 ↔ v = 0 := by
  cases v <;> simp [depth]

lemma depth_le_iff_lt_nodeCount {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    ∀ v : ℕ, depth d v ≤ r ↔ v < nodeCount d r := by
  induction r with
  | zero =>
    intro v
    rw [nodeCount_zero]
    cases v <;> simp [depth]
  | succ r ih =>
    intro v
    cases v with
    | zero =>
      simp [depth, nodeCount_pos]
    | succ w =>
      rw [depth, nodeCount_succ_eq]
      simp only [Nat.add_le_add_iff_right, ih (w / d)]
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d), mul_comm]
      omega

lemma isDesc_refl (d u : ℕ) : isDesc d u u = true := by
  cases u <;> simp [isDesc]

lemma isDesc_zero (d v : ℕ) : isDesc d 0 v = true := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    cases v with
    | zero => simp [isDesc]
    | succ w =>
      rw [isDesc]
      simp only [Bool.or_eq_true]
      right
      exact ih (w / d) (Nat.lt_succ_of_le (Nat.div_le_self w d))

lemma isDesc_trans {d u w v : ℕ} (h1 : isDesc d u w = true) (h2 : isDesc d w v = true) :
    isDesc d u v = true := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    cases v with
    | zero =>
      simp [isDesc] at h2
      subst h2
      exact h1
    | succ v' =>
      rw [isDesc] at h2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
      rcases h2 with rfl | h2'
      · exact h1
      · rw [isDesc]
        simp only [Bool.or_eq_true]
        right
        exact ih (v' / d) (Nat.lt_succ_of_le (Nat.div_le_self v' d)) h2'

/-- Canonical embedding of `T_j` into the `i`-th child subtree of `T_{j+1}`. -/
def embedChild (d : ℕ) (i : Fin d) : ℕ → ℕ
  | 0 => i.val + 1
  | w + 1 => d * embedChild d i (w / d) + (w % d) + 1
termination_by w => w
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self w d)

/-- Inverse of `embedChild d i` on nonroot vertices of `T_{j+1}`. -/
def unembedChild (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => if w < d then 0 else d * unembedChild d (w / d) + (w % d) + 1
termination_by w => w
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self w d)

/-- Index of the child of the root whose subtree contains a nonroot vertex `u`. -/
def topChild (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => if w < d then w else topChild d (w / d)
termination_by w => w
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self w d)

lemma embedChild_pos (d : ℕ) (i : Fin d) (v : ℕ) : 0 < embedChild d i v := by
  cases v <;> simp [embedChild]

lemma mul_add_mod_div_eq {d : ℕ} (hd : 0 < d) (m w : ℕ) :
    (d * m + w % d) / d = m := by
  rw [Nat.mul_add_div hd, Nat.div_eq_of_lt (Nat.mod_lt w hd), add_zero]

lemma mul_add_mod_mod_eq {d : ℕ} (hd : 0 < d) (m w : ℕ) :
    (d * m + w % d) % d = w % d := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt w hd)]

lemma depth_embedChild {d : ℕ} (hd : 2 ≤ d) (i : Fin d) (v : ℕ) :
    depth d (embedChild d i v) = depth d v + 1 := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    cases v with
    | zero =>
      rw [embedChild, depth, depth, Nat.div_eq_of_lt i.isLt, depth]
    | succ w =>
      rw [embedChild, depth, mul_add_mod_div_eq (by omega),
        ih (w / d) (Nat.lt_succ_of_le (Nat.div_le_self w d)), depth]

lemma embedChild_lt_nodeCount {d : ℕ} (hd : 2 ≤ d) (j : ℕ) (i : Fin d) {v : ℕ}
    (hv : v < nodeCount d j) : embedChild d i v < nodeCount d (j + 1) := by
  rw [← depth_le_iff_lt_nodeCount hd] at hv ⊢
  rw [depth_embedChild hd]
  omega

lemma isDesc_embedChild_root {d : ℕ} (hd : 2 ≤ d) (i : Fin d) (v : ℕ) :
    isDesc d (i.val + 1) (embedChild d i v) = true := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    cases v with
    | zero =>
      rw [embedChild]
      exact isDesc_refl d _
    | succ w =>
      rw [embedChild, isDesc]
      simp only [Bool.or_eq_true]
      right
      rw [mul_add_mod_div_eq (by omega)]
      exact ih (w / d) (Nat.lt_succ_of_le (Nat.div_le_self w d))

lemma unembedChild_embedChild {d : ℕ} (hd : 2 ≤ d) (i : Fin d) (v : ℕ) :
    unembedChild d (embedChild d i v) = v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    cases v with
    | zero =>
      simp [embedChild, unembedChild, i.isLt]
    | succ w =>
      rw [embedChild, unembedChild]
      have hm : d ≤ d * embedChild d i (w / d) :=
        Nat.le_mul_of_pos_right d (embedChild_pos d i (w / d))
      have hnotlt : ¬ (d * embedChild d i (w / d) + w % d < d) := by omega
      have hdpos : 0 < d := by omega
      simp only [hnotlt, ↓reduceIte, mul_add_mod_div_eq hdpos, mul_add_mod_mod_eq hdpos]
      rw [ih (w / d) (Nat.lt_succ_of_le (Nat.div_le_self w d)), Nat.div_add_mod]

lemma embedChild_injective {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    Function.Injective (embedChild d i) := by
  intro a b h
  have := congr_arg (unembedChild d) h
  simpa [unembedChild_embedChild hd] using this

lemma embedChild_unembedChild_of_isDesc {d : ℕ} (hd : 2 ≤ d) (i : Fin d) (u : ℕ)
    (h : isDesc d (i.val + 1) u = true) : embedChild d i (unembedChild d u) = u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    cases u with
    | zero =>
      simp [isDesc] at h
    | succ w =>
      rw [unembedChild]
      by_cases hw : w < d
      · simp only [hw, ↓reduceIte, embedChild]
        rw [isDesc, Nat.div_eq_of_lt hw] at h
        simp [isDesc] at h
        omega
      · simp only [hw, ↓reduceIte]
        rw [isDesc] at h
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        have hne : i.val + 1 ≠ w + 1 := by omega
        have h' : isDesc d (i.val + 1) (w / d) = true := h.resolve_left hne
        rw [embedChild, mul_add_mod_div_eq (by omega), mul_add_mod_mod_eq (by omega),
          ih (w / d) (Nat.lt_succ_of_le (Nat.div_le_self w d)) h', Nat.div_add_mod]

lemma isDesc_embedChild_iff {d : ℕ} (hd : 2 ≤ d) (i : Fin d) (u v : ℕ) :
    isDesc d (embedChild d i u) (embedChild d i v) = isDesc d u v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    cases v with
    | zero =>
      rw [embedChild, isDesc, isDesc, Nat.div_eq_of_lt i.isLt]
      have hpos : embedChild d i u ≠ 0 := ne_of_gt (embedChild_pos d i u)
      have h0 : isDesc d (embedChild d i u) 0 = false := by simp [isDesc, hpos]
      rw [h0, Bool.or_false]
      have hiff : embedChild d i u = i.val + 1 ↔ u = 0 := by
        have hroot : i.val + 1 = embedChild d i 0 := by simp [embedChild]
        rw [hroot]
        exact (embedChild_injective hd i).eq_iff
      simp [hiff]
    | succ w =>
      rw [embedChild, isDesc, isDesc, mul_add_mod_div_eq (by omega)]
      have hiff : embedChild d i u = d * embedChild d i (w / d) + w % d + 1 ↔ u = w + 1 := by
        have hrhs : d * embedChild d i (w / d) + w % d + 1 = embedChild d i (w + 1) := by
          simp [embedChild]
        rw [hrhs]
        exact (embedChild_injective hd i).eq_iff
      rw [ih (w / d) (Nat.lt_succ_of_le (Nat.div_le_self w d))]
      simp [hiff]

lemma topChild_lt {d : ℕ} (hd : 2 ≤ d) (u : ℕ) : topChild d u < d := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    cases u with
    | zero => simp [topChild]; omega
    | succ w =>
      rw [topChild]
      split_ifs with hw
      · exact hw
      · exact ih (w / d) (Nat.lt_succ_of_le (Nat.div_le_self w d))

lemma topChild_embedChild {d : ℕ} (hd : 2 ≤ d) (i : Fin d) (v : ℕ) :
    topChild d (embedChild d i v) = i.val := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    cases v with
    | zero =>
      simp [embedChild, topChild, i.isLt]
    | succ w =>
      rw [embedChild, topChild]
      have hm : d ≤ d * embedChild d i (w / d) :=
        Nat.le_mul_of_pos_right d (embedChild_pos d i (w / d))
      have hnotlt : ¬ (d * embedChild d i (w / d) + w % d < d) := by omega
      have hdpos : 0 < d := by omega
      simp only [hnotlt, ↓reduceIte, mul_add_mod_div_eq hdpos]
      exact ih (w / d) (Nat.lt_succ_of_le (Nat.div_le_self w d))

lemma isDesc_topChild {d : ℕ} (hd : 2 ≤ d) (u : ℕ) (hu : u ≠ 0) :
    isDesc d (topChild d u + 1) u = true := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    cases u with
    | zero => exact (hu rfl).elim
    | succ w =>
      rw [topChild]
      by_cases hw : w < d
      · simp only [hw, ↓reduceIte]
        exact isDesc_refl d _
      · simp only [hw, ↓reduceIte]
        rw [isDesc]
        simp only [Bool.or_eq_true]
        right
        have hdiv_ne : w / d ≠ 0 := by
          intro h0
          have := Nat.div_eq_zero_iff.mp h0
          omega
        exact ih (w / d) (Nat.lt_succ_of_le (Nat.div_le_self w d)) hdiv_ne

lemma embedChild_topChild_unembedChild {d : ℕ} (hd : 2 ≤ d) (u : ℕ) (hu : u ≠ 0) :
    embedChild d ⟨topChild d u, topChild_lt hd u⟩ (unembedChild d u) = u :=
  embedChild_unembedChild_of_isDesc hd ⟨topChild d u, topChild_lt hd u⟩ u (isDesc_topChild hd u hu)

lemma unembedChild_lt_nodeCount {d : ℕ} (hd : 2 ≤ d) (j : ℕ) {u : ℕ} (hu : u ≠ 0)
    (hlt : u < nodeCount d (j + 1)) : unembedChild d u < nodeCount d j := by
  have heq := embedChild_topChild_unembedChild hd u hu
  rw [← depth_le_iff_lt_nodeCount hd] at hlt ⊢
  rw [← heq, depth_embedChild hd] at hlt
  omega

lemma div_lt_of_lt_mul_left {a d q : ℕ} (h : a < d * q) : a / q < d :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm])

lemma mul_div_add_mod (a b : ℕ) : a / b * b + a % b = a := by
  rw [mul_comm, Nat.div_add_mod]

lemma mul_add_div_right {b : ℕ} (hb : 0 < b) (a c : ℕ) : (a * b + c) / b = a + c / b := by
  rw [mul_comm, Nat.mul_add_div hb]

lemma mul_add_mod_right (a b c : ℕ) : (a * b + c) % b = c % b := by
  rw [mul_comm, Nat.mul_add_mod]

/-- Embedding of block `i` of size `q` into `Fin (d * q + 1)`. -/
def blockEmb (d q : ℕ) (i : Fin d) : Fin q ↪ Fin (d * q + 1) where
  toFun v := ⟨i.val * q + v.val, by
    have h1 : (i.val + 1) * q ≤ d * q := Nat.mul_le_mul_right q i.isLt
    have h2 : i.val * q + v.val < (i.val + 1) * q := by nlinarith [v.isLt]
    omega⟩
  inj' a b h := by
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)

@[simp]
lemma blockEmb_val (d q : ℕ) (i : Fin d) (v : Fin q) :
    (blockEmb d q i v).val = i.val * q + v.val := rfl

lemma blockEmb_lt (d q : ℕ) (i : Fin d) (v : Fin q) :
    (blockEmb d q i v).val < d * q := by
  rw [blockEmb_val]
  have h1 : (i.val + 1) * q ≤ d * q := Nat.mul_le_mul_right q i.isLt
  nlinarith [v.isLt]

/-- Embedding of `T_j` into the `i`-th child subtree of `T_{j+1}`. -/
def embedChildFin (d j : ℕ) (hd : 2 ≤ d) (i : Fin d) :
    Fin (nodeCount d j) ↪ Fin (nodeCount d (j + 1)) where
  toFun v := ⟨embedChild d i v.val, embedChild_lt_nodeCount hd j i v.isLt⟩
  inj' a b h := by
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (embedChild_injective hd i h)

@[simp]
lemma embedChildFin_val (d j : ℕ) (hd : 2 ≤ d) (i : Fin d) (v : Fin (nodeCount d j)) :
    (embedChildFin d j hd i v).val = embedChild d i v.val := rfl

/-- Canonical bijection between `Fin (d * nodeCount d j + 1)` and `Fin (nodeCount d (j + 1))`
sending block `i` to the `i`-th child subtree and `Fin.last` to the root `0`. -/
def treeSplitEquiv (d j : ℕ) (hd : 2 ≤ d) :
    Fin (d * nodeCount d j + 1) ≃ Fin (nodeCount d (j + 1)) where
  toFun x :=
    if hx : x.val < d * nodeCount d j then
      let q := nodeCount d j
      have hq : 0 < q := nodeCount_pos d j
      let i : Fin d := ⟨x.val / q, div_lt_of_lt_mul_left hx⟩
      let v : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
      embedChildFin d j hd i v
    else
      ⟨0, nodeCount_pos d (j + 1)⟩
  invFun u :=
    if hu : u.val = 0 then
      Fin.last (d * nodeCount d j)
    else
      let q := nodeCount d j
      let i : Fin d := ⟨topChild d u.val, topChild_lt hd u.val⟩
      let v : Fin q := ⟨unembedChild d u.val, unembedChild_lt_nodeCount hd j hu u.isLt⟩
      blockEmb d q i v
  left_inv x := by
    dsimp only
    by_cases hx : x.val < d * nodeCount d j
    · simp only [hx, ↓reduceDIte]
      have hne : (embedChildFin d j hd ⟨x.val / nodeCount d j, div_lt_of_lt_mul_left hx⟩
          ⟨x.val % nodeCount d j, Nat.mod_lt _ (nodeCount_pos d j)⟩).val ≠ 0 :=
        ne_of_gt (embedChild_pos d _ _)
      simp only [hne, ↓reduceDIte]
      ext
      simp only [blockEmb_val, embedChildFin_val, topChild_embedChild hd, unembedChild_embedChild hd]
      exact mul_div_add_mod x.val (nodeCount d j)
    · simp only [hx, ↓reduceDIte]
      ext
      simp only [Fin.val_last]
      omega
  right_inv u := by
    dsimp only
    by_cases hu : u.val = 0
    · simp only [hu, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
      ext
      exact hu.symm
    · simp only [hu, ↓reduceDIte]
      let q := nodeCount d j
      have hq : 0 < q := nodeCount_pos d j
      let i : Fin d := ⟨topChild d u.val, topChild_lt hd u.val⟩
      let v : Fin q := ⟨unembedChild d u.val, unembedChild_lt_nodeCount hd j hu u.isLt⟩
      have hlt : (blockEmb d q i v).val < d * q := blockEmb_lt d q i v
      change (if hx : (blockEmb d q i v).val < d * q then
        embedChildFin d j hd ⟨(blockEmb d q i v).val / q, div_lt_of_lt_mul_left hx⟩
          ⟨(blockEmb d q i v).val % q, Nat.mod_lt _ hq⟩
        else ⟨0, nodeCount_pos d (j + 1)⟩) = u
      rw [dif_pos hlt]
      ext
      simp only [embedChildFin_val]
      have hdiv : (blockEmb d q i v).val / q = i.val := by
        rw [blockEmb_val, mul_add_div_right hq, Nat.div_eq_of_lt v.isLt, add_zero]
      have hmod : (blockEmb d q i v).val % q = v.val := by
        rw [blockEmb_val, mul_add_mod_right, Nat.mod_eq_of_lt v.isLt]
      have hi_eq : (⟨(blockEmb d q i v).val / q, div_lt_of_lt_mul_left hlt⟩ : Fin d) = i :=
        Fin.ext hdiv
      rw [hi_eq, hmod]
      exact embedChild_topChild_unembedChild hd u.val hu

lemma treeSplitEquiv_blockEmb (d j : ℕ) (hd : 2 ≤ d) (i : Fin d) (v : Fin (nodeCount d j)) :
    treeSplitEquiv d j hd (blockEmb d (nodeCount d j) i v) = embedChildFin d j hd i v := by
  let q := nodeCount d j
  have hq : 0 < q := nodeCount_pos d j
  have hlt : (blockEmb d q i v).val < d * q := blockEmb_lt d q i v
  change (if hx : (blockEmb d q i v).val < d * q then
    embedChildFin d j hd ⟨(blockEmb d q i v).val / q, div_lt_of_lt_mul_left hx⟩
      ⟨(blockEmb d q i v).val % q, Nat.mod_lt _ hq⟩
    else ⟨0, nodeCount_pos d (j + 1)⟩) = embedChildFin d j hd i v
  rw [dif_pos hlt]
  ext
  simp only [embedChildFin_val]
  have hdiv : (blockEmb d q i v).val / q = i.val := by
    rw [blockEmb_val, mul_add_div_right hq, Nat.div_eq_of_lt v.isLt, add_zero]
  have hmod : (blockEmb d q i v).val % q = v.val := by
    rw [blockEmb_val, mul_add_mod_right, Nat.mod_eq_of_lt v.isLt]
  have hi_eq : (⟨(blockEmb d q i v).val / q, div_lt_of_lt_mul_left hlt⟩ : Fin d) = i :=
    Fin.ext hdiv
  rw [hi_eq, hmod]

lemma depthSet_zero (d h : ℕ) : depthSet d h 0 = {⟨0, nodeCount_pos d h⟩} := by
  ext v
  simp [depthSet, depth_zero_iff, Fin.ext_iff]

lemma subTree_zero (d h : ℕ) : subTree d h ⟨0, nodeCount_pos d h⟩ = Finset.univ := by
  ext v
  simp [subTree, isDesc_zero]

lemma depthSet_succ (d j r : ℕ) (hd : 2 ≤ d) :
    depthSet d (j + 1) (r + 1) =
      Finset.univ.biUnion fun i : Fin d => (depthSet d j r).map (embedChildFin d j hd i) := by
  ext u
  simp only [depthSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_map]
  constructor
  · intro hdep
    have hu : u.val ≠ 0 := by
      intro h0
      rw [h0, depth] at hdep
      omega
    let i : Fin d := ⟨topChild d u.val, topChild_lt hd u.val⟩
    let v : Fin (nodeCount d j) := ⟨unembedChild d u.val, unembedChild_lt_nodeCount hd j hu u.isLt⟩
    refine ⟨i, v, ?_, ?_⟩
    · have heq := embedChild_topChild_unembedChild hd u.val hu
      have hd' : depth d (embedChild d i v.val) = depth d v.val + 1 := depth_embedChild hd i v.val
      change depth d v.val = r
      have heq' : embedChild d i v.val = u.val := heq
      rw [heq'] at hd'
      omega
    · ext
      exact embedChild_topChild_unembedChild hd u.val hu
  · rintro ⟨i, v, hv, rfl⟩
    change depth d (embedChild d i v.val) = r + 1
    rw [depth_embedChild hd, hv]

lemma depthSet_succ_disjoint (d j r : ℕ) (hd : 2 ≤ d) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d)))
      (fun i : Fin d => (depthSet d j r).map (embedChildFin d j hd i)) := by
  intro i₁ _ i₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  simp only [Finset.mem_map] at hu1 hu2
  rcases hu1 with ⟨v₁, _, rfl⟩
  rcases hu2 with ⟨v₂, _, hEq⟩
  have hval : embedChild d i₂ v₂.val = embedChild d i₁ v₁.val := congr_arg Fin.val hEq
  have ht := congr_arg (topChild d) hval
  simp only [topChild_embedChild hd] at ht
  exact hne (Fin.ext ht.symm)

lemma subTree_embedChildFin (d j : ℕ) (hd : 2 ≤ d) (i : Fin d) (u : Fin (nodeCount d j)) :
    subTree d (j + 1) (embedChildFin d j hd i u) =
      (subTree d j u).map (embedChildFin d j hd i) := by
  ext w
  simp only [subTree, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hw
    have hroot : isDesc d (i.val + 1) (embedChild d i u.val) = true :=
      isDesc_embedChild_root hd i u.val
    have hdesc_i : isDesc d (i.val + 1) w.val = true := isDesc_trans hroot hw
    have hw_ne : w.val ≠ 0 := by
      intro h0
      rw [h0] at hdesc_i
      simp [isDesc] at hdesc_i
    let v : Fin (nodeCount d j) := ⟨unembedChild d w.val, unembedChild_lt_nodeCount hd j hw_ne w.isLt⟩
    have hv_eq : embedChildFin d j hd i v = w := by
      ext
      exact embedChild_unembedChild_of_isDesc hd i w.val hdesc_i
    refine ⟨v, ?_, hv_eq⟩
    rw [← isDesc_embedChild_iff hd i u.val v.val]
    have hv_val : embedChild d i v.val = w.val := congr_arg Fin.val hv_eq
    rw [hv_val]
    exact hw
  · rintro ⟨v, hv, rfl⟩
    change isDesc d (embedChild d i u.val) (embedChild d i v.val) = true
    rw [isDesc_embedChild_iff hd i]
    exact hv

end TreeCombinatorics

/-! ### Section 5: Multislice Lumping and Commuting Subgroup Factorization -/

section MultisliceFactorization

/-- Base `(d+1)`-coloring of `Fin (d * q + 1)` assigning color `i` to block `i`
and `Fin.last d` to `Fin.last (d * q)`. -/
def baseColorFun (d q : ℕ) (_hq : 0 < q) (x : Fin (d * q + 1)) : Fin (d + 1) :=
  if hx : x.val < d * q then
    (⟨x.val / q, div_lt_of_lt_mul_left hx⟩ : Fin d).castSucc
  else
    Fin.last d

lemma baseColorFun_blockEmb (d q : ℕ) (hq : 0 < q) (i : Fin d) (v : Fin q) :
    baseColorFun d q hq (blockEmb d q i v) = i.castSucc := by
  have hlt : (blockEmb d q i v).val < d * q := blockEmb_lt d q i v
  simp only [baseColorFun, hlt, ↓reduceDIte]
  congr 1
  ext
  simp only [blockEmb_val]
  rw [mul_add_div_right hq, Nat.div_eq_of_lt v.isLt, add_zero]

lemma baseColorFun_last (d q : ℕ) (hq : 0 < q) :
    baseColorFun d q hq (Fin.last (d * q)) = Fin.last d := by
  simp [baseColorFun]

def baseColor (d q : ℕ) (hq : 0 < q) : Coloring d q :=
  ⟨baseColorFun d q hq,
    ⟨fun c => by
      have heq : (Finset.univ.filter fun x : Fin (d * q + 1) =>
          baseColorFun d q hq x = c.castSucc) = Finset.univ.map (blockEmb d q c) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hx
          by_cases hlt : x.val < d * q
          · simp only [baseColorFun, hlt, ↓reduceDIte, Fin.ext_iff, Fin.val_castSucc] at hx
            refine ⟨⟨x.val % q, Nat.mod_lt _ hq⟩, ?_⟩
            ext
            simp only [blockEmb_val, ← hx]
            exact mul_div_add_mod x.val q
          · simp only [baseColorFun, hlt, ↓reduceDIte] at hx
            exact absurd hx.symm (Fin.castSucc_ne_last c)
        · rintro ⟨v, rfl⟩
          exact baseColorFun_blockEmb d q hq c v
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin],
    by
      have heq : (Finset.univ.filter fun x : Fin (d * q + 1) =>
          baseColorFun d q hq x = Fin.last d) = {Fin.last (d * q)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hlt : x.val < d * q
          · simp only [baseColorFun, hlt, ↓reduceDIte] at hx
            exact absurd hx (Fin.castSucc_ne_last _)
          · ext
            simp only [Fin.val_last]
            omega
        · rintro rfl
          exact baseColorFun_last d q hq
      rw [heq, Finset.card_singleton]⟩⟩

/-- Orbit projection from `Equiv.Perm (Fin (d * q + 1))` to `Coloring d q`. -/
def colorMap (d q : ℕ) (hq : 0 < q) (σ : Equiv.Perm (Fin (d * q + 1))) : Coloring d q :=
  ⟨fun x => (baseColor d q hq).1 (σ x),
    ⟨fun c => by rw [filter_comp_equiv_card]; exact (baseColor d q hq).2.1 c,
     by rw [filter_comp_equiv_card]; exact (baseColor d q hq).2.2⟩⟩

lemma colorMap_mul_swap (d q : ℕ) (hq : 0 < q) (u v : Fin (d * q + 1))
    (σ : Equiv.Perm (Fin (d * q + 1))) :
    colorMap d q hq (σ * Equiv.swap u v) = multisliceSwap d q u v (colorMap d q hq σ) := by
  ext x
  rfl

/-- Subgroup embedding of blockwise permutations `(Fin d → Equiv.Perm (Fin q))`
into `Equiv.Perm (Fin (d * q + 1))`. -/
def blockPermFun (d q : ℕ) (hq : 0 < q) (π : Fin d → Equiv.Perm (Fin q))
    (x : Fin (d * q + 1)) : Fin (d * q + 1) :=
  if hx : x.val < d * q then
    let i : Fin d := ⟨x.val / q, div_lt_of_lt_mul_left hx⟩
    let v : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
    blockEmb d q i (π i v)
  else
    Fin.last (d * q)

lemma blockPermFun_blockEmb (d q : ℕ) (hq : 0 < q) (π : Fin d → Equiv.Perm (Fin q))
    (i : Fin d) (v : Fin q) :
    blockPermFun d q hq π (blockEmb d q i v) = blockEmb d q i (π i v) := by
  have hlt : (blockEmb d q i v).val < d * q := blockEmb_lt d q i v
  simp only [blockPermFun, hlt, ↓reduceDIte]
  have hdiv : (i.val * q + v.val) / q = i.val := by
    rw [mul_add_div_right hq, Nat.div_eq_of_lt v.isLt, add_zero]
  have hmod : (i.val * q + v.val) % q = v.val := by
    rw [mul_add_mod_right, Nat.mod_eq_of_lt v.isLt]
  have hi : (⟨(blockEmb d q i v).val / q, div_lt_of_lt_mul_left hlt⟩ : Fin d) = i := by
    ext; simpa [blockEmb_val] using hdiv
  have hv : (⟨(blockEmb d q i v).val % q, Nat.mod_lt _ hq⟩ : Fin q) = v := by
    ext; simpa [blockEmb_val] using hmod
  rw [hi, hv]

lemma blockPermFun_last (d q : ℕ) (hq : 0 < q) (π : Fin d → Equiv.Perm (Fin q)) :
    blockPermFun d q hq π (Fin.last (d * q)) = Fin.last (d * q) := by
  simp [blockPermFun]

lemma blockPermFun_comp (d q : ℕ) (hq : 0 < q) (π₁ π₂ : Fin d → Equiv.Perm (Fin q))
    (x : Fin (d * q + 1)) :
    blockPermFun d q hq π₁ (blockPermFun d q hq π₂ x) = blockPermFun d q hq (π₁ * π₂) x := by
  by_cases hx : x.val < d * q
  · let i : Fin d := ⟨x.val / q, div_lt_of_lt_mul_left hx⟩
    let v : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
    have hx_eq : x = blockEmb d q i v := by
      ext
      simp only [blockEmb_val, i, v]
      exact (mul_div_add_mod x.val q).symm
    rw [hx_eq, blockPermFun_blockEmb, blockPermFun_blockEmb, blockPermFun_blockEmb]
    rfl
  · have hx_eq : x = Fin.last (d * q) := by
      ext; simp only [Fin.val_last]; omega
    rw [hx_eq, blockPermFun_last, blockPermFun_last, blockPermFun_last]

lemma blockPermFun_one (d q : ℕ) (hq : 0 < q) (x : Fin (d * q + 1)) :
    blockPermFun d q hq 1 x = x := by
  by_cases hx : x.val < d * q
  · let i : Fin d := ⟨x.val / q, div_lt_of_lt_mul_left hx⟩
    let v : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
    have hx_eq : x = blockEmb d q i v := by
      ext
      simp only [blockEmb_val, i, v]
      exact (mul_div_add_mod x.val q).symm
    rw [hx_eq, blockPermFun_blockEmb]
    rfl
  · have hx_eq : x = Fin.last (d * q) := by
      ext; simp only [Fin.val_last]; omega
    rw [hx_eq, blockPermFun_last]

def blockPerm (d q : ℕ) (hq : 0 < q) :
    (Fin d → Equiv.Perm (Fin q)) →* Equiv.Perm (Fin (d * q + 1)) where
  toFun π :=
    { toFun := blockPermFun d q hq π
      invFun := blockPermFun d q hq π⁻¹
      left_inv := fun x => by rw [blockPermFun_comp, inv_mul_cancel, blockPermFun_one]
      right_inv := fun x => by rw [blockPermFun_comp, mul_inv_cancel, blockPermFun_one] }
  map_one' := Equiv.ext fun x => blockPermFun_one d q hq x
  map_mul' π₁ π₂ := Equiv.ext fun x => (blockPermFun_comp d q hq π₁ π₂ x).symm

lemma blockPerm_blockEmb (d q : ℕ) (hq : 0 < q) (π : Fin d → Equiv.Perm (Fin q))
    (i : Fin d) (v : Fin q) :
    blockPerm d q hq π (blockEmb d q i v) = blockEmb d q i (π i v) :=
  blockPermFun_blockEmb d q hq π i v

lemma blockPerm_last (d q : ℕ) (hq : 0 < q) (π : Fin d → Equiv.Perm (Fin q)) :
    blockPerm d q hq π (Fin.last (d * q)) = Fin.last (d * q) :=
  blockPermFun_last d q hq π

lemma blockPerm_injective (d q : ℕ) (hq : 0 < q) :
    Function.Injective (blockPerm d q hq) := by
  intro π₁ π₂ h
  ext i v
  have hx := congr_arg (fun σ : Equiv.Perm (Fin (d * q + 1)) => σ (blockEmb d q i v)) h
  simp only [blockPerm_blockEmb] at hx
  exact congr_arg Fin.val ((blockEmb d q i).injective hx)

lemma blockPerm_update_swap (d q : ℕ) (hq : 0 < q) (i : Fin d) (u v : Fin q) :
    blockPerm d q hq (Function.update 1 i (Equiv.swap u v)) =
      Equiv.swap (blockEmb d q i u) (blockEmb d q i v) := by
  ext x
  by_cases hx : x.val < d * q
  · let j : Fin d := ⟨x.val / q, div_lt_of_lt_mul_left hx⟩
    let w : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
    have hx_eq : x = blockEmb d q j w := by
      ext
      simp only [blockEmb_val, j, w]
      exact (mul_div_add_mod x.val q).symm
    rw [hx_eq, blockPerm_blockEmb]
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      by_cases hwu : w = u
      · subst hwu; simp
      · by_cases hwv : w = v
        · subst hwv; simp
        · have h1 : blockEmb d q j w ≠ blockEmb d q j u := fun h => hwu ((blockEmb d q j).injective h)
          have h2 : blockEmb d q j w ≠ blockEmb d q j v := fun h => hwv ((blockEmb d q j).injective h)
          rw [Equiv.swap_apply_of_ne_of_ne hwu hwv, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · simp only [Function.update_of_ne hji, Pi.one_apply, Equiv.Perm.coe_one, id_eq]
      have h1 : blockEmb d q j w ≠ blockEmb d q i u := by
        intro h
        have hc := congr_arg (baseColorFun d q hq) h
        rw [baseColorFun_blockEmb, baseColorFun_blockEmb] at hc
        exact hji (Fin.castSucc_injective d hc)
      have h2 : blockEmb d q j w ≠ blockEmb d q i v := by
        intro h
        have hc := congr_arg (baseColorFun d q hq) h
        rw [baseColorFun_blockEmb, baseColorFun_blockEmb] at hc
        exact hji (Fin.castSucc_injective d hc)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · have hx_eq : x = Fin.last (d * q) := by
      ext; simp only [Fin.val_last]; omega
    rw [hx_eq, blockPerm_last]
    have h1 : Fin.last (d * q) ≠ blockEmb d q i u := by
      intro h
      have hc := congr_arg (baseColorFun d q hq) h
      rw [baseColorFun_last, baseColorFun_blockEmb] at hc
      exact (Fin.castSucc_ne_last i) hc.symm
    have h2 : Fin.last (d * q) ≠ blockEmb d q i v := by
      intro h
      have hc := congr_arg (baseColorFun d q hq) h
      rw [baseColorFun_last, baseColorFun_blockEmb] at hc
      exact (Fin.castSucc_ne_last i) hc.symm
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma baseColorFun_blockPerm (d q : ℕ) (hq : 0 < q) (π : Fin d → Equiv.Perm (Fin q))
    (x : Fin (d * q + 1)) :
    baseColorFun d q hq (blockPerm d q hq π x) = baseColorFun d q hq x := by
  by_cases hx : x.val < d * q
  · let i : Fin d := ⟨x.val / q, div_lt_of_lt_mul_left hx⟩
    let v : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
    have hx_eq : x = blockEmb d q i v := by
      ext
      simp only [blockEmb_val, i, v]
      exact (mul_div_add_mod x.val q).symm
    rw [hx_eq, blockPerm_blockEmb, baseColorFun_blockEmb, baseColorFun_blockEmb]
  · have hx_eq : x = Fin.last (d * q) := by
      ext; simp only [Fin.val_last]; omega
    rw [hx_eq, blockPerm_last]

lemma exists_blockPerm_of_color_preserving (d q : ℕ) (hq : 0 < q)
    (ρ : Equiv.Perm (Fin (d * q + 1)))
    (hρ : ∀ x : Fin (d * q + 1), baseColorFun d q hq (ρ x) = baseColorFun d q hq x) :
    ∃ π : Fin d → Equiv.Perm (Fin q), ρ = blockPerm d q hq π := by
  have hρ_block : ∀ (i : Fin d) (v : Fin q),
      (ρ (blockEmb d q i v)).val < d * q ∧ (ρ (blockEmb d q i v)).val / q = i.val := by
    intro i v
    have hc := hρ (blockEmb d q i v)
    rw [baseColorFun_blockEmb] at hc
    by_cases hlt : (ρ (blockEmb d q i v)).val < d * q
    · simp only [baseColorFun, hlt, ↓reduceDIte, Fin.ext_iff, Fin.val_castSucc] at hc
      exact ⟨hlt, hc⟩
    · simp only [baseColorFun, hlt, ↓reduceDIte] at hc
      exact absurd hc.symm (Fin.castSucc_ne_last i)
  have hρ_inv : ∀ x : Fin (d * q + 1), baseColorFun d q hq (ρ⁻¹ x) = baseColorFun d q hq x := by
    intro x
    have := hρ (ρ⁻¹ x)
    simpa using this.symm
  have hρ_inv_block : ∀ (i : Fin d) (v : Fin q),
      (ρ⁻¹ (blockEmb d q i v)).val < d * q ∧ (ρ⁻¹ (blockEmb d q i v)).val / q = i.val := by
    intro i v
    have hc := hρ_inv (blockEmb d q i v)
    rw [baseColorFun_blockEmb] at hc
    by_cases hlt : (ρ⁻¹ (blockEmb d q i v)).val < d * q
    · simp only [baseColorFun, hlt, ↓reduceDIte, Fin.ext_iff, Fin.val_castSucc] at hc
      exact ⟨hlt, hc⟩
    · simp only [baseColorFun, hlt, ↓reduceDIte] at hc
      exact absurd hc.symm (Fin.castSucc_ne_last i)
  let π : Fin d → Equiv.Perm (Fin q) := fun i =>
    { toFun := fun v => ⟨(ρ (blockEmb d q i v)).val % q, Nat.mod_lt _ hq⟩
      invFun := fun v => ⟨(ρ⁻¹ (blockEmb d q i v)).val % q, Nat.mod_lt _ hq⟩
      left_inv := fun v => by
        dsimp only
        have hrec : blockEmb d q i ⟨(ρ (blockEmb d q i v)).val % q, Nat.mod_lt _ hq⟩ =
            ρ (blockEmb d q i v) := by
          ext
          simp only [blockEmb_val, ← (hρ_block i v).2]
          exact mul_div_add_mod _ q
        rw [hrec]
        have hinv_id : ρ⁻¹ (ρ (blockEmb d q i v)) = blockEmb d q i v := ρ.symm_apply_apply _
        rw [hinv_id]
        ext
        simp only [blockEmb_val]
        rw [mul_add_mod_right, Nat.mod_eq_of_lt v.isLt]
      right_inv := fun v => by
        dsimp only
        have hrec : blockEmb d q i ⟨(ρ⁻¹ (blockEmb d q i v)).val % q, Nat.mod_lt _ hq⟩ =
            ρ⁻¹ (blockEmb d q i v) := by
          ext
          simp only [blockEmb_val, ← (hρ_inv_block i v).2]
          exact mul_div_add_mod _ q
        rw [hrec]
        have hinv_id : ρ (ρ⁻¹ (blockEmb d q i v)) = blockEmb d q i v := ρ.apply_symm_apply _
        rw [hinv_id]
        ext
        simp only [blockEmb_val]
        rw [mul_add_mod_right, Nat.mod_eq_of_lt v.isLt] }
  refine ⟨π, ?_⟩
  ext x
  by_cases hx : x.val < d * q
  · let i : Fin d := ⟨x.val / q, div_lt_of_lt_mul_left hx⟩
    let v : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
    have hx_eq : x = blockEmb d q i v := by
      ext
      simp only [blockEmb_val, i, v]
      exact (mul_div_add_mod x.val q).symm
    rw [hx_eq, blockPerm_blockEmb, blockEmb_val]
    dsimp only [π, Equiv.coe_fn_mk]
    rw [← (hρ_block i v).2]
    exact (mul_div_add_mod _ q).symm
  · have hx_eq : x = Fin.last (d * q) := by
      ext; simp only [Fin.val_last]; omega
    rw [hx_eq, blockPerm_last]
    have hc := hρ (Fin.last (d * q))
    rw [baseColorFun_last] at hc
    by_cases hlt : (ρ (Fin.last (d * q))).val < d * q
    · simp only [baseColorFun, hlt, ↓reduceDIte] at hc
      exact absurd hc (Fin.castSucc_ne_last _)
    · simp only [Fin.val_last]
      omega

lemma colorMap_eq_iff (d q : ℕ) (hq : 0 < q) (σ τ : Equiv.Perm (Fin (d * q + 1))) :
    colorMap d q hq σ = colorMap d q hq τ ↔
      ∃ π : Fin d → Equiv.Perm (Fin q), σ = blockPerm d q hq π * τ := by
  constructor
  · intro h
    have hpres : ∀ y : Fin (d * q + 1),
        baseColorFun d q hq ((σ * τ⁻¹) y) = baseColorFun d q hq y := by
      intro y
      have hy := congr_fun (congr_arg Subtype.val h) (τ⁻¹ y)
      simpa [colorMap, baseColor, Equiv.Perm.coe_mul] using hy
    rcases exists_blockPerm_of_color_preserving d q hq (σ * τ⁻¹) hpres with ⟨π, hπ⟩
    refine ⟨π, ?_⟩
    rw [← hπ, mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨π, rfl⟩
    apply Subtype.ext
    funext x
    exact baseColorFun_blockPerm d q hq π (τ x)

lemma colorMap_surjective (d q : ℕ) (hq : 0 < q) :
    Function.Surjective (colorMap d q hq) := by
  intro f
  have hfib_card : ∀ c : Fin d,
      Fintype.card {x : Fin (d * q + 1) // f.1 x = c.castSucc} = q := by
    intro c
    rw [Fintype.card_subtype]
    exact f.2.1 c
  let e : ∀ c : Fin d, {x : Fin (d * q + 1) // f.1 x = c.castSucc} ≃ Fin q :=
    fun c => Fintype.equivFinOfCardEq (hfib_card c)
  have hlast_card : (Finset.univ.filter fun x : Fin (d * q + 1) => f.1 x = Fin.last d).card = 1 :=
    f.2.2
  rcases Finset.card_eq_one.mp hlast_card with ⟨x_last, hx_last⟩
  let σ_fun : Fin (d * q + 1) → Fin (d * q + 1) := fun x =>
    if hx : (f.1 x).val < d then
      let c : Fin d := ⟨(f.1 x).val, hx⟩
      have hfc : f.1 x = c.castSucc := by ext; rfl
      blockEmb d q c (e c ⟨x, hfc⟩)
    else
      Fin.last (d * q)
  have hbase : ∀ x : Fin (d * q + 1), baseColorFun d q hq (σ_fun x) = f.1 x := by
    intro x
    dsimp only [σ_fun]
    by_cases hx : (f.1 x).val < d
    · simp only [hx, ↓reduceDIte, baseColorFun_blockEmb]
      ext; rfl
    · simp only [hx, ↓reduceDIte, baseColorFun_last]
      ext
      simp only [Fin.val_last]
      omega
  have hinj : Function.Injective σ_fun := by
    intro x y hxy
    have hfx : f.1 x = f.1 y := by
      rw [← hbase x, ← hbase y, hxy]
    dsimp only [σ_fun] at hxy
    by_cases hx : (f.1 x).val < d
    · have hy : (f.1 y).val < d := by rwa [← hfx]
      simp only [hx, hy, ↓reduceDIte] at hxy
      let c : Fin d := ⟨(f.1 x).val, hx⟩
      have hval_eq : (f.1 y).val = (f.1 x).val := congr_arg Fin.val hfx.symm
      have hc_eq : (⟨(f.1 y).val, hy⟩ : Fin d) = c := Fin.ext hval_eq
      have hsubst : ∀ (c₁ c₂ : Fin d) (_ : c₁ = c₂) (z : Fin (d * q + 1))
          (hz₁ : f.1 z = c₁.castSucc) (hz₂ : f.1 z = c₂.castSucc),
          blockEmb d q c₁ (e c₁ ⟨z, hz₁⟩) = blockEmb d q c₂ (e c₂ ⟨z, hz₂⟩) := by
        rintro _ _ rfl _ _ _; rfl
      have h1 : blockEmb d q c (e c ⟨x, by ext; rfl⟩) =
          blockEmb d q c (e c ⟨y, by rw [← hfx]; ext; rfl⟩) :=
        hxy.trans (hsubst ⟨(f.1 y).val, hy⟩ c hc_eq y (by ext; rfl) (by rw [← hfx]; ext; rfl))
      have heq := (e c).injective ((blockEmb d q c).injective h1)
      exact congr_arg Subtype.val heq
    · have hfx_last : f.1 x = Fin.last d := by ext; simp only [Fin.val_last]; omega
      have hfy_last : f.1 y = Fin.last d := hfx.symm.trans hfx_last
      have hx_mem : x ∈ ({x_last} : Finset _) := by
        rw [← hx_last]; simp [hfx_last]
      have hy_mem : y ∈ ({x_last} : Finset _) := by
        rw [← hx_last]; simp [hfy_last]
      simp only [Finset.mem_singleton] at hx_mem hy_mem
      exact hx_mem.trans hy_mem.symm
  let σ : Equiv.Perm (Fin (d * q + 1)) :=
    Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, ?_⟩
  apply Subtype.ext
  funext x
  exact hbase x

lemma card_coloring_mul (d q : ℕ) (hq : 0 < q) :
    Fintype.card (Coloring d q) * (q.factorial ^ d) = (d * q + 1).factorial := by
  have htotal : Fintype.card (Equiv.Perm (Fin (d * q + 1))) = (d * q + 1).factorial := by
    simp [Fintype.card_perm]
  rw [← htotal]
  have hfib : ∀ f : Coloring d q,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (d * q + 1)) =>
        colorMap d q hq σ = f).card = q.factorial ^ d := by
    intro f
    rcases colorMap_surjective d q hq f with ⟨τ, rfl⟩
    have hcard_H : Fintype.card (Fin d → Equiv.Perm (Fin q)) = q.factorial ^ d := by
      simp [Fintype.card_perm]
    rw [← hcard_H, ← Finset.card_univ]
    refine (Finset.card_bij (fun π _ => blockPerm d q hq π * τ) ?_ ?_ ?_).symm
    · intro π _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [colorMap_eq_iff]
      exact ⟨π, rfl⟩
    · intro π₁ _ π₂ _ h
      exact blockPerm_injective d q hq (mul_right_cancel h)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases (colorMap_eq_iff d q hq σ τ).mp hσ with ⟨π, rfl⟩
      exact ⟨π, Finset.mem_univ _, rfl⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := colorMap d q hq)
    (s := (Finset.univ : Finset (Equiv.Perm (Fin (d * q + 1)))))
    (t := (Finset.univ : Finset (Coloring d q))) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at hsum
  rw [hsum]
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Lumping matrix `J f σ = 1_{colorMap σ = f}`. -/
def lumpMat (d q : ℕ) (hq : 0 < q) :
    Matrix (Coloring d q) (Equiv.Perm (Fin (d * q + 1))) ℝ :=
  Matrix.of fun f σ => if colorMap d q hq σ = f then 1 else 0

lemma multisliceLap_mul_lumpMat (d q : ℕ) (hq : 0 < q) :
    multisliceLap d q * lumpMat d q hq =
      lumpMat d q hq * cliqueLap (Finset.univ : Finset (Fin (d * q + 1))) := by
  rw [multisliceLap, cliqueLap, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [edgeLap, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext f τ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [lumpMat, Matrix.of_apply, swapMat_apply_eq_mul]
  have hlhs : (∑ g : Coloring d q,
      (if multisliceSwap d q u v f = g then (1 : ℝ) else 0) *
        (if colorMap d q hq τ = g then 1 else 0)) =
      if colorMap d q hq τ = multisliceSwap d q u v f then 1 else 0 := by
    rw [Finset.sum_eq_single (multisliceSwap d q u v f)]
    · simp
    · intro g _ hne; simp [hne.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hrhs : (∑ σ : Equiv.Perm (Fin (d * q + 1)),
      (if colorMap d q hq σ = f then (1 : ℝ) else 0) *
        (if σ * Equiv.swap u v = τ then 1 else 0)) =
      if colorMap d q hq (τ * Equiv.swap u v) = f then 1 else 0 := by
    rw [Finset.sum_eq_single (τ * Equiv.swap u v)]
    · simp [mul_assoc]
    · intro σ _ hne
      have hne' : σ * Equiv.swap u v ≠ τ := by
        intro h
        apply hne
        have := congr_arg (· * Equiv.swap u v) h
        simpa [mul_assoc] using this
      simp [hne']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hlhs, hrhs, colorMap_mul_swap]
  have hinv : ∀ g : Coloring d q, multisliceSwap d q u v (multisliceSwap d q u v g) = g := by
    intro g; ext x; simp [multisliceSwap]
  have hiff : colorMap d q hq τ = multisliceSwap d q u v f ↔
      multisliceSwap d q u v (colorMap d q hq τ) = f := by
    constructor
    · intro h; rw [h, hinv]
    · intro h; rw [← h, hinv]
  simp [hiff]

lemma trace_matExp_multisliceLap_eq (d q : ℕ) (hq : 0 < q) (a : ℝ) :
    Matrix.trace (matExp (-a • multisliceLap d q)) =
      (Fintype.card (Coloring d q) : ℝ) *
        ∑ π : Fin d → Equiv.Perm (Fin q),
          matExp (-a • cliqueLap (Finset.univ : Finset (Fin (d * q + 1)))) 1
            (blockPerm d q hq π) := by
  let Z := cliqueLap (Finset.univ : Finset (Fin (d * q + 1)))
  let J := lumpMat d q hq
  have hint : (-a • multisliceLap d q) * J = J * (-a • Z) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, multisliceLap_mul_lumpMat d q hq]
  have hexp := matExp_intertwine (-a • multisliceLap d q) (-a • Z) J hint
  have hZ_symm : (matExp (-a • Z)).IsSymm :=
    matExp_isSymm (by simpa [Matrix.IsSymm] using congr_arg ((-a) • ·) (cliqueLap_isSymm _).eq)
  have hZ_rinv : IsRightMulInv (matExp (-a • Z)) :=
    isRightMulInv_matExp (isRightMulInv_smul (-a) cliqueLap_univ_isRightMulInv)
  have hdiag : ∀ f : Coloring d q,
      matExp (-a • multisliceLap d q) f f =
        ∑ π : Fin d → Equiv.Perm (Fin q), matExp (-a • Z) 1 (blockPerm d q hq π) := by
    intro f
    rcases colorMap_surjective d q hq f with ⟨τ, rfl⟩
    have hent := congr_fun (congr_fun hexp (colorMap d q hq τ)) τ
    rw [Matrix.mul_apply, Matrix.mul_apply] at hent
    have hlhs : ∑ g : Coloring d q,
        matExp (-a • multisliceLap d q) (colorMap d q hq τ) g * J g τ =
        matExp (-a • multisliceLap d q) (colorMap d q hq τ) (colorMap d q hq τ) := by
      simp only [J, lumpMat, Matrix.of_apply]
      rw [Finset.sum_eq_single (colorMap d q hq τ)]
      · simp
      · intro g _ hne; simp [hne.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hrhs : ∑ σ : Equiv.Perm (Fin (d * q + 1)),
        J (colorMap d q hq τ) σ * matExp (-a • Z) σ τ =
        ∑ π : Fin d → Equiv.Perm (Fin q), matExp (-a • Z) 1 (blockPerm d q hq π) := by
      simp only [J, lumpMat, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      refine (Finset.sum_bij (fun π _ => blockPerm d q hq π * τ) ?_ ?_ ?_ ?_).symm
      · intro π _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [colorMap_eq_iff]
        exact ⟨π, rfl⟩
      · intro π₁ _ π₂ _ h
        exact blockPerm_injective d q hq (mul_right_cancel h)
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        rcases (colorMap_eq_iff d q hq σ τ).mp hσ with ⟨π, rfl⟩
        exact ⟨π, Finset.mem_univ _, rfl⟩
      · intro π _
        have hr := hZ_rinv τ (blockPerm d q hq π) 1
        rw [one_mul] at hr
        rw [hr]
        exact congr_fun (congr_fun hZ_symm.eq (blockPerm d q hq π)) 1
    rw [hlhs, hrhs] at hent
    exact hent
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [hdiag]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma matExp_neg_smul_cliqueLap_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {a : ℝ} (ha : 0 ≤ a) (S : Finset V) (σ τ : Equiv.Perm V) :
    0 ≤ matExp (-a • cliqueLap S) σ τ := by
  let c : ℝ := -(a * ((S.card : ℝ) ^ 2 / 2))
  let B : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
    (a / 2 : ℝ) • ∑ u ∈ S, ∑ v ∈ S, swapMat u v
  have heq : -a • cliqueLap S = c • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) + B := by
    ext α β
    simp only [cliqueLap, edgeLap, c, B, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hB : ∀ α β, 0 ≤ B α β := by
    intro α β
    simp only [B, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => swapMat_nonneg u v α β
  rw [heq]
  exact matExp_smul_one_add_nonneg c hB σ τ

/-- Tensor product of `d` matrices on `Equiv.Perm (Fin q)`. -/
def tensorProd {d q : ℕ}
    (M : Fin d → Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) :
    Matrix (Fin d → Equiv.Perm (Fin q)) (Fin d → Equiv.Perm (Fin q)) ℝ :=
  Matrix.of fun α β => ∏ i : Fin d, M i (α i) (β i)

lemma tensorProd_one (d q : ℕ) :
    tensorProd (fun _ : Fin d => (1 : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ)) = 1 := by
  ext α β
  simp only [tensorProd, Matrix.of_apply, Matrix.one_apply]
  by_cases h : α = β
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ i : Fin d, α i ≠ β i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma tensorProd_mul {d q : ℕ}
    (M N : Fin d → Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) :
    tensorProd M * tensorProd N = tensorProd (fun i => M i * N i) := by
  ext α β
  rw [Matrix.mul_apply]
  simp only [tensorProd, Matrix.of_apply, Matrix.mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i γ => M i (α i) γ * N i γ (β i))).symm

def kronSingle {d q : ℕ} (i : Fin d)
    (B : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) :
    Matrix (Fin d → Equiv.Perm (Fin q)) (Fin d → Equiv.Perm (Fin q)) ℝ :=
  tensorProd (Function.update (fun _ => 1) i B)

def kronSum (d : ℕ) {q : ℕ} (B : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) :
    Matrix (Fin d → Equiv.Perm (Fin q)) (Fin d → Equiv.Perm (Fin q)) ℝ :=
  ∑ i : Fin d, kronSingle i B

lemma kronSingle_pow {d q : ℕ} (i : Fin d)
    (B : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) (k : ℕ) :
    kronSingle i B ^ k = kronSingle i (B ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, kronSingle, Function.update_eq_self_iff.mpr rfl, tensorProd_one]
  | succ k ih =>
    rw [pow_succ, ih, kronSingle, kronSingle, tensorProd_mul]
    congr 1; ext j
    by_cases hj : j = i
    · subst hj; simp [pow_succ]
    · simp [hj]

lemma kronSingle_commute {d q : ℕ} {i j : Fin d} (hij : i ≠ j)
    (B C : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) :
    Commute (kronSingle i B) (kronSingle j C) := by
  change kronSingle i B * kronSingle j C = kronSingle j C * kronSingle i B
  rw [kronSingle, kronSingle, tensorProd_mul, tensorProd_mul]
  congr 1; ext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

lemma matExp_kronSingle {d q : ℕ} (i : Fin d)
    (B : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) :
    matExp (kronSingle i B) = kronSingle i (matExp B) := by
  ext α β
  rw [matExp_apply_tsum]
  simp_rw [kronSingle_pow]
  by_cases hother : ∀ j : Fin d, j ≠ i → α j = β j
  · have hval : ∀ M : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ,
        kronSingle i M α β = M (α i) (β i) := by
      intro M
      simp only [kronSingle, tensorProd, Matrix.of_apply]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [hji, hother j hji]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
    simp_rw [hval]
    exact (matExp_apply_tsum B (α i) (β i)).symm
  · push Not at hother
    rcases hother with ⟨j, hji, hne⟩
    have hzero : ∀ M : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ,
        kronSingle i M α β = 0 := by
      intro M
      simp only [kronSingle, tensorProd, Matrix.of_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hji, hne]
    simp_rw [hzero, mul_zero, tsum_zero]

lemma matExp_kronSum (d : ℕ) {q : ℕ}
    (B : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) :
    matExp (kronSum d B) = tensorProd (fun _ : Fin d => matExp B) := by
  have hgen : ∀ s : Finset (Fin d),
      matExp (∑ i ∈ s, kronSingle i B) =
        tensorProd (fun i : Fin d => if i ∈ s then matExp B else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [matExp_zero, tensorProd_one]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hcomm : Commute (kronSingle i B) (∑ j ∈ s, kronSingle j B) :=
        Commute.sum_right _ _ _ fun j hj =>
          kronSingle_commute (by rintro rfl; exact hi hj) B B
      rw [matExp_add_of_commute hcomm, matExp_kronSingle, ih, kronSingle, tensorProd_mul]
      congr 1; ext j
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [hji]
  simpa [kronSum] using hgen Finset.univ

lemma kronSingle_isSymm {d q : ℕ} (i : Fin d)
    {B : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ} (hB : B.IsSymm) :
    (kronSingle i B).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, kronSingle, tensorProd, Matrix.of_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self]
    exact congr_fun (congr_fun hB.eq (α j)) (β j)
  · simp [hji, Matrix.one_apply, eq_comm]

lemma kronSum_isSymm (d : ℕ) {q : ℕ}
    {B : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ} (hB : B.IsSymm) :
    (kronSum d B).IsSymm := by
  rw [kronSum, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ => (kronSingle_isSymm i hB).eq

lemma kronSingle_isLeftMulInv {d q : ℕ} (i : Fin d)
    {B : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ} (hB : IsLeftMulInv B) :
    IsLeftMulInv (kronSingle i B) := by
  intro ρ α β
  simp only [kronSingle, tensorProd, Matrix.of_apply, Pi.mul_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji; simp [hB (ρ j) (α j) (β j)]
  · simp [hji, Matrix.one_apply]

lemma kronSum_isLeftMulInv (d : ℕ) {q : ℕ}
    {B : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ} (hB : IsLeftMulInv B) :
    IsLeftMulInv (kronSum d B) :=
  isLeftMulInv_sum _ _ fun i _ => kronSingle_isLeftMulInv i hB

lemma kronSingle_add {d q : ℕ} (i : Fin d)
    (B C : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) :
    kronSingle i (B + C) = kronSingle i B + kronSingle i C := by
  ext α β
  simp only [kronSingle, tensorProd, Matrix.of_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have heq : ∀ M : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ,
      ∏ j ∈ Finset.univ.erase i,
        (Function.update (fun _ => (1 : Matrix _ _ ℝ)) i M) j (α j) (β j) =
      ∏ j ∈ Finset.univ.erase i, (1 : Matrix _ _ ℝ) (α j) (β j) := by
    intro M
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  simp only [Function.update_self, Matrix.add_apply, heq]
  ring

lemma kronSingle_sub {d q : ℕ} (i : Fin d)
    (B C : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) :
    kronSingle i (B - C) = kronSingle i B - kronSingle i C := by
  ext α β
  simp only [kronSingle, tensorProd, Matrix.of_apply, Matrix.sub_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have heq : ∀ M : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ,
      ∏ j ∈ Finset.univ.erase i,
        (Function.update (fun _ => (1 : Matrix _ _ ℝ)) i M) j (α j) (β j) =
      ∏ j ∈ Finset.univ.erase i, (1 : Matrix _ _ ℝ) (α j) (β j) := by
    intro M
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  simp only [Function.update_self, Matrix.sub_apply, heq]
  ring

lemma kronSingle_smul {d q : ℕ} (i : Fin d) (c : ℝ)
    (B : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) :
    kronSingle i (c • B) = c • kronSingle i B := by
  ext α β
  simp only [kronSingle, tensorProd, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have heq : ∀ M : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ,
      ∏ j ∈ Finset.univ.erase i,
        (Function.update (fun _ => (1 : Matrix _ _ ℝ)) i M) j (α j) (β j) =
      ∏ j ∈ Finset.univ.erase i, (1 : Matrix _ _ ℝ) (α j) (β j) := by
    intro M
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, heq]
  ring

lemma kronSingle_zero {d q : ℕ} (i : Fin d) :
    kronSingle i (0 : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) = 0 := by
  ext α β
  simp only [kronSingle, tensorProd, Matrix.of_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

lemma kronSingle_sum {d q : ℕ} {α : Type*} (i : Fin d) (s : Finset α)
    (f : α → Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) :
    kronSingle i (∑ a ∈ s, f a) = ∑ a ∈ s, kronSingle i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kronSingle_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, kronSingle_add, ih, Finset.sum_insert ha]

lemma kronSum_neg (d : ℕ) {q : ℕ} (B : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) :
    kronSum d (-B) = -kronSum d B := by
  simp only [kronSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := kronSingle_smul i (-1 : ℝ) B
  simpa using h1

/-- Right-multiplication permutation matrix for `ρ : Equiv.Perm V`. -/
def rightPermMat {V : Type*} [Fintype V] [DecidableEq V] (ρ : Equiv.Perm V) :
    Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
  Matrix.of fun σ τ => if σ * ρ = τ then 1 else 0

lemma rightPermMat_one {V : Type*} [Fintype V] [DecidableEq V] :
    rightPermMat (1 : Equiv.Perm V) = 1 := by
  ext σ τ
  simp [rightPermMat, Matrix.one_apply]

lemma rightPermMat_mul {V : Type*} [Fintype V] [DecidableEq V] (ρ₁ ρ₂ : Equiv.Perm V) :
    rightPermMat ρ₁ * rightPermMat ρ₂ = rightPermMat (ρ₁ * ρ₂) := by
  ext σ τ
  rw [Matrix.mul_apply]
  simp only [rightPermMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ * ρ₁)]
  · simp [mul_assoc]
  · intro γ _ hne; simp [hne.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma rightPermMat_isLeftMulInv {V : Type*} [Fintype V] [DecidableEq V] (ρ : Equiv.Perm V) :
    IsLeftMulInv (rightPermMat ρ) := by
  intro α σ τ
  simp [rightPermMat, mul_assoc]

lemma commute_of_isRightMulInv_rightPermMat {V : Type*} [Fintype V] [DecidableEq V]
    {Z : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ} (hZ : IsRightMulInv Z) (ρ : Equiv.Perm V) :
    Commute Z (rightPermMat ρ) := by
  ext σ τ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [rightPermMat, Matrix.of_apply]
  have hlhs : ∑ γ, Z σ γ * (if γ * ρ = τ then (1 : ℝ) else 0) = Z σ (τ * ρ⁻¹) := by
    rw [Finset.sum_eq_single (τ * ρ⁻¹)]
    · simp [mul_assoc]
    · intro γ _ hne
      have hne' : γ * ρ ≠ τ := by
        intro h; apply hne
        have := congr_arg (· * ρ⁻¹) h
        simpa [mul_assoc] using this
      simp [hne']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hrhs : ∑ γ, (if σ * ρ = γ then (1 : ℝ) else 0) * Z γ τ = Z (σ * ρ) τ := by
    rw [Finset.sum_eq_single (σ * ρ)]
    · simp
    · intro γ _ hne; simp [hne.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hlhs, hrhs]
  have h := hZ ρ⁻¹ (σ * ρ) τ
  simpa [mul_assoc] using h

/-- Lift a left-multiplication-invariant matrix on `Fin d → Equiv.Perm (Fin q)`
to `Equiv.Perm (Fin (d * q + 1))`. -/
def liftH (d q : ℕ) (hq : 0 < q)
    (K : Matrix (Fin d → Equiv.Perm (Fin q)) (Fin d → Equiv.Perm (Fin q)) ℝ) :
    Matrix (Equiv.Perm (Fin (d * q + 1))) (Equiv.Perm (Fin (d * q + 1))) ℝ :=
  ∑ π : Fin d → Equiv.Perm (Fin q), K 1 π • rightPermMat (blockPerm d q hq π)

lemma liftH_add (d q : ℕ) (hq : 0 < q) (K₁ K₂ : Matrix _ _ ℝ) :
    liftH d q hq (K₁ + K₂) = liftH d q hq K₁ + liftH d q hq K₂ := by
  simp only [liftH, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma liftH_sub (d q : ℕ) (hq : 0 < q) (K₁ K₂ : Matrix _ _ ℝ) :
    liftH d q hq (K₁ - K₂) = liftH d q hq K₁ - liftH d q hq K₂ := by
  simp only [liftH, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma liftH_neg (d q : ℕ) (hq : 0 < q) (K : Matrix _ _ ℝ) :
    liftH d q hq (-K) = -liftH d q hq K := by
  simp only [liftH, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]

lemma liftH_smul (d q : ℕ) (hq : 0 < q) (c : ℝ) (K : Matrix _ _ ℝ) :
    liftH d q hq (c • K) = c • liftH d q hq K := by
  simp only [liftH, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma liftH_sum {α : Type*} (d q : ℕ) (hq : 0 < q) (s : Finset α)
    (f : α → Matrix (Fin d → Equiv.Perm (Fin q)) (Fin d → Equiv.Perm (Fin q)) ℝ) :
    liftH d q hq (∑ a ∈ s, f a) = ∑ a ∈ s, liftH d q hq (f a) := by
  simp only [liftH, Matrix.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

lemma liftH_one (d q : ℕ) (hq : 0 < q) :
    liftH d q hq 1 = 1 := by
  simp only [liftH, Matrix.one_apply]
  rw [Finset.sum_eq_single 1]
  · simp [rightPermMat_one]
  · intro π _ hne; simp [hne.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma liftH_isLeftMulInv (d q : ℕ) (hq : 0 < q)
    (K : Matrix (Fin d → Equiv.Perm (Fin q)) (Fin d → Equiv.Perm (Fin q)) ℝ) :
    IsLeftMulInv (liftH d q hq K) :=
  isLeftMulInv_sum _ _ fun _ _ => isLeftMulInv_smul _ (rightPermMat_isLeftMulInv _)

lemma liftH_mul (d q : ℕ) (hq : 0 < q)
    {K₁ K₂ : Matrix (Fin d → Equiv.Perm (Fin q)) (Fin d → Equiv.Perm (Fin q)) ℝ}
    (hK₂ : IsLeftMulInv K₂) :
    liftH d q hq (K₁ * K₂) = liftH d q hq K₁ * liftH d q hq K₂ := by
  simp only [liftH, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum, smul_smul, rightPermMat_mul, ← map_mul]
  calc
    ∑ π : Fin d → Equiv.Perm (Fin q), (K₁ * K₂) 1 π • rightPermMat (blockPerm d q hq π)
      = ∑ π, ∑ π₁, (K₁ 1 π₁ * K₂ π₁ π) • rightPermMat (blockPerm d q hq π) := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ π₁, ∑ π, (K₁ 1 π₁ * K₂ π₁ π) • rightPermMat (blockPerm d q hq π) := Finset.sum_comm
    _ = ∑ π₁, ∑ π₂, (K₁ 1 π₁ * K₂ 1 π₂) • rightPermMat (blockPerm d q hq (π₁ * π₂)) := by
          refine Finset.sum_congr rfl fun π₁ _ => ?_
          exact (Fintype.sum_equiv (Equiv.mulLeft π₁)
            (fun π₂ => (K₁ 1 π₁ * K₂ 1 π₂) • rightPermMat (blockPerm d q hq (π₁ * π₂)))
            (fun π => (K₁ 1 π₁ * K₂ π₁ π) • rightPermMat (blockPerm d q hq π))
            (fun π₂ => by
              change (K₁ 1 π₁ * K₂ 1 π₂) • rightPermMat (blockPerm d q hq (π₁ * π₂)) =
                (K₁ 1 π₁ * K₂ π₁ (π₁ * π₂)) • rightPermMat (blockPerm d q hq (π₁ * π₂))
              have hinv := hK₂ π₁ 1 π₂
              rw [mul_one] at hinv
              rw [hinv])).symm
    _ = ∑ π₂, ∑ π₁, (K₂ 1 π₂ * K₁ 1 π₁) • rightPermMat (blockPerm d q hq (π₁ * π₂)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun π₂ _ => Finset.sum_congr rfl fun π₁ _ => ?_
          rw [mul_comm (K₁ 1 π₁)]

lemma liftH_pow (d q : ℕ) (hq : 0 < q)
    {K : Matrix (Fin d → Equiv.Perm (Fin q)) (Fin d → Equiv.Perm (Fin q)) ℝ}
    (hK : IsLeftMulInv K) (k : ℕ) :
    liftH d q hq (K ^ k) = (liftH d q hq K) ^ k := by
  induction k with
  | zero => simp [liftH_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, liftH_mul d q hq hK, ih]

lemma matExp_liftH (d q : ℕ) (hq : 0 < q)
    {K : Matrix (Fin d → Equiv.Perm (Fin q)) (Fin d → Equiv.Perm (Fin q)) ℝ}
    (hK : IsLeftMulInv K) :
    matExp (liftH d q hq K) = liftH d q hq (matExp K) := by
  ext σ τ
  rw [matExp_apply_tsum]
  have hterm : ∀ k : ℕ, (k.factorial : ℝ)⁻¹ * ((liftH d q hq K) ^ k) σ τ =
      ∑ π : Fin d → Equiv.Perm (Fin q),
        ((k.factorial : ℝ)⁻¹ * (K ^ k) 1 π) * rightPermMat (blockPerm d q hq π) σ τ := by
    intro k
    rw [← liftH_pow d q hq hK k]
    simp only [liftH, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => by ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun π _ =>
    (summable_matExp_apply K 1 π).mul_right (rightPermMat (blockPerm d q hq π) σ τ)]
  simp only [liftH, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matExp_apply_tsum]
  refine Finset.sum_congr rfl fun π _ => tsum_mul_right

lemma liftH_kronSingle_swapMat (d q : ℕ) (hq : 0 < q) (i : Fin d) (u v : Fin q) :
    liftH d q hq (kronSingle i (swapMat u v)) = swapMat (blockEmb d q i u) (blockEmb d q i v) := by
  let π₀ : Fin d → Equiv.Perm (Fin q) := Function.update 1 i (Equiv.swap u v)
  have hent : ∀ π : Fin d → Equiv.Perm (Fin q),
      kronSingle i (swapMat u v) 1 π = if π = π₀ then 1 else 0 := by
    intro π
    simp only [kronSingle, tensorProd, Matrix.of_apply]
    by_cases hπ : π = π₀
    · subst hπ
      rw [if_pos rfl]
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        simp [π₀, swapMat_apply_eq_mul]
      · simp [π₀, hji]
    · rw [if_neg hπ]
      have hex : ∃ j : Fin d, π j ≠ π₀ j := by
        by_contra hall
        push Not at hall
        exact hπ (funext hall)
      rcases hex with ⟨j, hj⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, swapMat_apply_eq_mul, one_mul, Pi.one_apply]
        have hne : Equiv.swap u v ≠ π j := by
          intro h
          apply hj
          simp [π₀, h]
        simp [hne]
      · simp only [Function.update_of_ne hji, Matrix.one_apply, Pi.one_apply]
        have hne : (1 : Equiv.Perm (Fin q)) ≠ π j := by
          intro h
          apply hj
          simp [π₀, hji, h]
        simp [hne]
  rw [liftH]
  simp_rw [hent]
  rw [Finset.sum_eq_single π₀]
  · simp only [↓reduceIte, one_smul]
    ext σ τ
    simp only [rightPermMat, Matrix.of_apply, swapMat_apply_eq_mul, π₀,
      blockPerm_update_swap d q hq i u v]
  · intro π _ hne; simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma liftH_kronSingle_edgeLap (d q : ℕ) (hq : 0 < q) (i : Fin d) (u v : Fin q) :
    liftH d q hq (kronSingle i (edgeLap u v)) = edgeLap (blockEmb d q i u) (blockEmb d q i v) := by
  rw [edgeLap, edgeLap, kronSingle_sub, liftH_sub, liftH_kronSingle_swapMat]
  congr 1
  have h1 : kronSingle i (1 : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ) = 1 := by
    simp [kronSingle, tensorProd_one]
  rw [h1, liftH_one]

lemma liftH_kronSingle_cliqueLap (d q : ℕ) (hq : 0 < q) (i : Fin d) (S : Finset (Fin q)) :
    liftH d q hq (kronSingle i (cliqueLap S)) = cliqueLap (S.map (blockEmb d q i)) := by
  rw [cliqueLap, cliqueLap, kronSingle_smul, liftH_smul]
  congr 1
  rw [Finset.sum_map, kronSingle_sum, liftH_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_map, kronSingle_sum, liftH_sum]
  exact Finset.sum_congr rfl fun v _ => liftH_kronSingle_edgeLap d q hq i u v

lemma commute_cliqueLap_univ_liftH (d q : ℕ) (hq : 0 < q)
    (K : Matrix (Fin d → Equiv.Perm (Fin q)) (Fin d → Equiv.Perm (Fin q)) ℝ) :
    Commute (cliqueLap (Finset.univ : Finset (Fin (d * q + 1)))) (liftH d q hq K) := by
  rw [liftH]
  refine Commute.sum_right _ _ _ fun π _ => ?_
  exact (commute_of_isRightMulInv_rightPermMat cliqueLap_univ_isRightMulInv _).smul_right _

theorem trace_matExp_single_step_le (d q : ℕ) (hq : 0 < q) {a : ℝ} (ha : 0 ≤ a)
    {B : Matrix (Equiv.Perm (Fin q)) (Equiv.Perm (Fin q)) ℝ}
    (hB_symm : B.IsSymm) (hB_inv : IsLeftMulInv B) :
    Matrix.trace (matExp (-(a • cliqueLap (Finset.univ : Finset (Fin (d * q + 1))) +
        liftH d q hq (kronSum d B)))) ≤
      Matrix.trace (matExp (-a • multisliceLap d q)) *
        (Matrix.trace (matExp (-B))) ^ d := by
  let Z := cliqueLap (Finset.univ : Finset (Fin (d * q + 1)))
  let K := kronSum d B
  have hK_symm : K.IsSymm := kronSum_isSymm d hB_symm
  have hK_inv : IsLeftMulInv K := kronSum_isLeftMulInv d hB_inv
  have hnegK_symm : (-K).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg, hK_symm.eq]
  have hnegK_inv : IsLeftMulInv (-K) := isLeftMulInv_neg hK_inv
  have hcomm : Commute (-a • Z) (liftH d q hq (-K)) := by
    rw [liftH_neg]
    exact ((commute_cliqueLap_univ_liftH d q hq K).smul_left (-a)).neg_right
  have hexp_split :
      matExp (-(a • Z + liftH d q hq K)) =
        matExp (-a • Z) * liftH d q hq (matExp (-K)) := by
    have heq : -(a • Z + liftH d q hq K) = -a • Z + liftH d q hq (-K) := by
      rw [liftH_neg, neg_smul]
      abel
    rw [heq, matExp_add_of_commute hcomm, matExp_liftH d q hq hnegK_inv]
  have hprod_inv : IsLeftMulInv (matExp (-a • Z) * liftH d q hq (matExp (-K))) :=
    isLeftMulInv_mul (isLeftMulInv_matExp (isLeftMulInv_smul (-a) (cliqueLap_isLeftMulInv _)))
      (liftH_isLeftMulInv d q hq _)
  rw [hexp_split, trace_eq_card_mul_one_one hprod_inv]
  have hG_card : (Fintype.card (Equiv.Perm (Fin (d * q + 1))) : ℝ) =
      (Fintype.card (Coloring d q) : ℝ) * (q.factorial : ℝ) ^ d := by
    have h1 := card_coloring_mul d q hq
    have h2 : Fintype.card (Equiv.Perm (Fin (d * q + 1))) = (d * q + 1).factorial := by
      simp [Fintype.card_perm]
    rw [h2, ← h1]
    push_cast
    rfl
  have hdiag_sum :
      (matExp (-a • Z) * liftH d q hq (matExp (-K))) 1 1 =
        ∑ π : Fin d → Equiv.Perm (Fin q),
          matExp (-a • Z) 1 (blockPerm d q hq π⁻¹) * matExp (-K) 1 π := by
    rw [Matrix.mul_apply]
    simp only [liftH, Matrix.sum_apply, Matrix.smul_apply, rightPermMat, Matrix.of_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_eq_single (blockPerm d q hq π⁻¹)]
    · simp
    · intro τ _ hne
      have hne' : τ * blockPerm d q hq π ≠ 1 := by
        intro h
        apply hne
        have := congr_arg (· * (blockPerm d q hq π)⁻¹) h
        simpa [mul_assoc, map_inv] using this
      simp [hne']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hdom :
      ∑ π : Fin d → Equiv.Perm (Fin q),
        matExp (-a • Z) 1 (blockPerm d q hq π⁻¹) * matExp (-K) 1 π ≤
      (∑ π : Fin d → Equiv.Perm (Fin q),
        matExp (-a • Z) 1 (blockPerm d q hq π)) * matExp (-K) 1 1 := by
    have hstep1 :
        ∑ π : Fin d → Equiv.Perm (Fin q),
          matExp (-a • Z) 1 (blockPerm d q hq π⁻¹) * matExp (-K) 1 π ≤
        ∑ π : Fin d → Equiv.Perm (Fin q),
          matExp (-a • Z) 1 (blockPerm d q hq π⁻¹) * matExp (-K) 1 1 := by
      refine Finset.sum_le_sum fun π _ => ?_
      exact mul_le_mul_of_nonneg_left
        (matExp_one_apply_le_one_one hnegK_symm hnegK_inv π)
        (matExp_neg_smul_cliqueLap_nonneg ha _ _ _)
    rw [← Finset.sum_mul] at hstep1
    have hreindex :
        ∑ π : Fin d → Equiv.Perm (Fin q), matExp (-a • Z) 1 (blockPerm d q hq π⁻¹) =
        ∑ π : Fin d → Equiv.Perm (Fin q), matExp (-a • Z) 1 (blockPerm d q hq π) :=
      Fintype.sum_equiv (Equiv.inv _)
        (fun π => matExp (-a • Z) 1 (blockPerm d q hq π⁻¹))
        (fun π => matExp (-a • Z) 1 (blockPerm d q hq π))
        (fun _ => rfl)
    rwa [hreindex] at hstep1
  have hK11 : matExp (-K) 1 1 = (matExp (-B) 1 1) ^ d := by
    rw [show -K = kronSum d (-B) from (kronSum_neg d B).symm, matExp_kronSum d]
    simp [tensorProd]
  have htrB : Matrix.trace (matExp (-B)) = (q.factorial : ℝ) * matExp (-B) 1 1 := by
    have h1 := trace_eq_card_mul_one_one (isLeftMulInv_matExp (isLeftMulInv_neg hB_inv))
    simpa [Fintype.card_perm] using h1
  rw [hdiag_sum]
  calc
    (Fintype.card (Equiv.Perm (Fin (d * q + 1))) : ℝ) *
        ∑ π : Fin d → Equiv.Perm (Fin q),
          matExp (-a • Z) 1 (blockPerm d q hq π⁻¹) * matExp (-K) 1 π
      ≤ (Fintype.card (Equiv.Perm (Fin (d * q + 1))) : ℝ) *
          ((∑ π : Fin d → Equiv.Perm (Fin q),
            matExp (-a • Z) 1 (blockPerm d q hq π)) * matExp (-K) 1 1) := by
          exact mul_le_mul_of_nonneg_left hdom (Nat.cast_nonneg _)
    _ = ((Fintype.card (Coloring d q) : ℝ) *
          ∑ π : Fin d → Equiv.Perm (Fin q),
            matExp (-a • Z) 1 (blockPerm d q hq π)) *
          ((q.factorial : ℝ) * matExp (-B) 1 1) ^ d := by
          rw [hG_card, hK11, mul_pow]
          ring
    _ = Matrix.trace (matExp (-a • multisliceLap d q)) * (Matrix.trace (matExp (-B))) ^ d := by
          rw [trace_matExp_multisliceLap_eq d q hq a, htrB]

end MultisliceFactorization

/-! ### Section 6: Weighted Kron Laplacians, Recursive Unrolling, and Final Theorem -/

section WeightedKron

/-- Weighted hierarchical Kron-reduced Laplacian on `T_j`, parameterized by weights
`w : ℕ → ℝ` indexed by height from bottom (`j - 1 - r`). -/
noncomputable def weightedKronLap (d : ℕ) (w : ℕ → ℝ) (j : ℕ) :
    Matrix (Equiv.Perm (Fin (nodeCount d j))) (Equiv.Perm (Fin (nodeCount d j))) ℝ :=
  ∑ r ∈ Finset.range j, w (j - 1 - r) • levelCliques d j r

lemma weightedKronLap_isSymm (d : ℕ) (w : ℕ → ℝ) (j : ℕ) :
    (weightedKronLap d w j).IsSymm := by
  rw [weightedKronLap, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.transpose_smul, levelCliques, Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ => (cliqueLap_isSymm _).eq

lemma weightedKronLap_isHermitian (d : ℕ) (w : ℕ → ℝ) (j : ℕ) :
    (weightedKronLap d w j).IsHermitian :=
  weightedKronLap_isSymm d w j

lemma weightedKronLap_isLeftMulInv (d : ℕ) (w : ℕ → ℝ) (j : ℕ) :
    IsLeftMulInv (weightedKronLap d w j) := by
  rw [weightedKronLap]
  refine isLeftMulInv_sum _ _ fun r _ => ?_
  exact isLeftMulInv_smul _ (isLeftMulInv_sum _ _ fun v _ => cliqueLap_isLeftMulInv _)

lemma swapMat_submatrix_permCongr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂) (u v : V₁) :
    (swapMat (e u) (e v)).submatrix (Equiv.permCongr e) (Equiv.permCongr e) = swapMat u v := by
  ext σ τ
  simp only [Matrix.submatrix_apply, swapMat_apply_eq_mul]
  have hswap : Equiv.swap (e u) (e v) = Equiv.permCongr e (Equiv.swap u v) := by
    ext x
    simp only [Equiv.permCongr_apply]
    by_cases h1 : x = e u
    · subst h1; simp
    · by_cases h2 : x = e v
      · subst h2; simp
      · have h1' : e.symm x ≠ u := fun h => h1 (by simpa using congr_arg e h)
        have h2' : e.symm x ≠ v := fun h => h2 (by simpa using congr_arg e h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2',
          e.apply_symm_apply]
  have hmul : Equiv.permCongr e σ * Equiv.permCongr e (Equiv.swap u v) =
      Equiv.permCongr e (σ * Equiv.swap u v) := by
    ext x
    simp [Equiv.permCongr_apply]
  rw [hswap, hmul]
  simp only [(Equiv.permCongr e).injective.eq_iff]

lemma edgeLap_submatrix_permCongr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂) (u v : V₁) :
    (edgeLap (e u) (e v)).submatrix (Equiv.permCongr e) (Equiv.permCongr e) = edgeLap u v := by
  ext σ τ
  simp only [Matrix.submatrix_apply, edgeLap, Matrix.sub_apply, Matrix.one_apply,
    (Equiv.permCongr e).injective.eq_iff]
  have h := congr_fun (congr_fun (swapMat_submatrix_permCongr e u v) σ) τ
  simpa [Matrix.submatrix_apply] using congr_arg ((if σ = τ then (1 : ℝ) else 0) - ·) h

lemma cliqueLap_submatrix_permCongr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂) (S : Finset V₁) :
    (cliqueLap (S.map e.toEmbedding)).submatrix (Equiv.permCongr e) (Equiv.permCongr e) =
      cliqueLap S := by
  ext σ τ
  simp only [Matrix.submatrix_apply, cliqueLap, Matrix.smul_apply, Matrix.sum_apply,
    Finset.sum_map, Equiv.coe_toEmbedding, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have h := congr_fun (congr_fun (edgeLap_submatrix_permCongr e u v) σ) τ
  simpa [Matrix.submatrix_apply] using h

lemma cliqueLap_univ_submatrix_permCongr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂) :
    (cliqueLap (Finset.univ : Finset V₂)).submatrix (Equiv.permCongr e) (Equiv.permCongr e) =
      cliqueLap (Finset.univ : Finset V₁) := by
  have huniv : (Finset.univ : Finset V₁).map e.toEmbedding = Finset.univ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨e.symm x, e.apply_symm_apply x⟩
  rw [← huniv]
  exact cliqueLap_submatrix_permCongr e Finset.univ

lemma weightedKronLap_succ_submatrix (d : ℕ) (hd : 2 ≤ d) (w : ℕ → ℝ) (j : ℕ) :
    (weightedKronLap d w (j + 1)).submatrix
        (Equiv.permCongr (treeSplitEquiv d j hd))
        (Equiv.permCongr (treeSplitEquiv d j hd)) =
      w j • cliqueLap (Finset.univ : Finset (Fin (d * nodeCount d j + 1))) +
        liftH d (nodeCount d j) (nodeCount_pos d j) (kronSum d (weightedKronLap d w j)) := by
  let e := treeSplitEquiv d j hd
  let eP := Equiv.permCongr e
  let q := nodeCount d j
  have hq : 0 < q := nodeCount_pos d j
  have hsplit : weightedKronLap d w (j + 1) =
      w j • levelCliques d (j + 1) 0 +
        ∑ r ∈ Finset.range j, w (j - 1 - r) • levelCliques d (j + 1) (r + 1) := by
    rw [weightedKronLap, Finset.sum_range_succ']
    rw [add_comm (∑ x ∈ Finset.range j, _)]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hidx : j + 1 - 1 - (r + 1) = j - 1 - r := by omega
    rw [hidx]
  have hsub_add : ∀ A B : Matrix (Equiv.Perm (Fin (nodeCount d (j + 1)))) _ ℝ,
      (A + B).submatrix eP eP = A.submatrix eP eP + B.submatrix eP eP := fun _ _ => rfl
  have hsub_smul : ∀ (c : ℝ) (A : Matrix (Equiv.Perm (Fin (nodeCount d (j + 1)))) _ ℝ),
      (c • A).submatrix eP eP = c • A.submatrix eP eP := fun _ _ => rfl
  change (weightedKronLap d w (j + 1)).submatrix eP eP = _
  rw [hsplit, hsub_add, hsub_smul]
  congr 1
  · rw [levelCliques, depthSet_zero, Finset.sum_singleton, subTree_zero,
      cliqueLap_univ_submatrix_permCongr e]
  · rw [kronSum, liftH_sum]
    have hbot : ∀ i : Fin d,
        liftH d q hq (kronSingle i (weightedKronLap d w j)) =
          ∑ r ∈ Finset.range j, w (j - 1 - r) •
            ∑ u ∈ depthSet d j r, cliqueLap ((subTree d j u).map (blockEmb d q i)) := by
      intro i
      rw [weightedKronLap, kronSingle_sum, liftH_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [kronSingle_smul, liftH_smul]
      congr 1
      rw [levelCliques, kronSingle_sum, liftH_sum]
      exact Finset.sum_congr rfl fun u _ => liftH_kronSingle_cliqueLap d q hq i (subTree d j u)
    have hsum_bot :
        ∑ i : Fin d, liftH d (nodeCount d j) (nodeCount_pos d j)
          (kronSingle i (weightedKronLap d w j)) =
        ∑ i : Fin d, ∑ r ∈ Finset.range j, w (j - 1 - r) •
          ∑ u ∈ depthSet d j r, cliqueLap ((subTree d j u).map (blockEmb d q i)) :=
      Finset.sum_congr rfl fun i _ => hbot i
    rw [hsum_bot, Finset.sum_comm]
    ext σ τ
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [levelCliques, depthSet_succ d j r hd, Finset.sum_biUnion (depthSet_succ_disjoint d j r hd),
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_map, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsub : subTree d (j + 1) (embedChildFin d j hd i u) =
        ((subTree d j u).map (blockEmb d q i)).map e.toEmbedding := by
      rw [subTree_embedChildFin d j hd i u, Finset.map_map]
      congr 1
      ext v
      exact congr_arg Fin.val (treeSplitEquiv_blockEmb d j hd i v).symm
    rw [hsub]
    have hcl := congr_fun (congr_fun
      (cliqueLap_submatrix_permCongr e ((subTree d j u).map (blockEmb d q i))) σ) τ
    simpa [Matrix.submatrix_apply, eP] using hcl

theorem trace_matExp_neg_weightedKronLap_le (d : ℕ) (hd : 2 ≤ d)
    (w : ℕ → ℝ) (hw : ∀ k : ℕ, 0 ≤ w k) (j : ℕ) :
    Matrix.trace (matExp (-weightedKronLap d w j)) ≤
      ∏ r ∈ Finset.range j,
        (Matrix.trace (matExp (-w (j - 1 - r) •
          multisliceLap d (nodeCount d (j - 1 - r))))) ^ (d ^ r) := by
  induction j with
  | zero =>
    simp only [weightedKronLap, Finset.range_zero, Finset.sum_empty, neg_zero, matExp_zero,
      Finset.prod_empty]
    simp [Matrix.trace, nodeCount_zero]
  | succ j ih =>
    let e := treeSplitEquiv d j hd
    let eP := Equiv.permCongr e
    let q := nodeCount d j
    have hq : 0 < q := nodeCount_pos d j
    have htr_eq : Matrix.trace (matExp (-weightedKronLap d w (j + 1))) =
        Matrix.trace (matExp (-(w j • cliqueLap (Finset.univ : Finset (Fin (d * q + 1))) +
          liftH d q hq (kronSum d (weightedKronLap d w j))))) := by
      have hsub := weightedKronLap_succ_submatrix d hd w j
      have htr1 : Matrix.trace (matExp (-weightedKronLap d w (j + 1))) =
          Matrix.trace ((matExp (-weightedKronLap d w (j + 1))).submatrix eP eP) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
        exact (Fintype.sum_equiv eP _ _ (fun _ => rfl)).symm
      have hneg : (-weightedKronLap d w (j + 1)).submatrix eP eP =
          -((weightedKronLap d w (j + 1)).submatrix eP eP) := rfl
      rw [htr1, matExp_submatrix_equiv eP, hneg, hsub]
    have hstep := trace_matExp_single_step_le d q hq (hw j)
      (weightedKronLap_isSymm d w j) (weightedKronLap_isLeftMulInv d w j)
    have hms_nn : 0 ≤ Matrix.trace (matExp (-w j • multisliceLap d q)) := by
      rw [trace_matExp_multisliceLap_eq d q hq (w j)]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun π _ =>
        matExp_neg_smul_cliqueLap_nonneg (hw j) _ _ _)
    have hB_nn : 0 ≤ Matrix.trace (matExp (-weightedKronLap d w j)) :=
      trace_matExp_nonneg_of_isHermitian
        (by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, (weightedKronLap_isHermitian d w j).eq])
    have hpow_le : (Matrix.trace (matExp (-weightedKronLap d w j))) ^ d ≤
        (∏ r ∈ Finset.range j,
          (Matrix.trace (matExp (-w (j - 1 - r) •
            multisliceLap d (nodeCount d (j - 1 - r))))) ^ (d ^ r)) ^ d :=
      pow_le_pow_left₀ hB_nn ih d
    have hprod_eq :
        Matrix.trace (matExp (-w j • multisliceLap d q)) *
          (∏ r ∈ Finset.range j,
            (Matrix.trace (matExp (-w (j - 1 - r) •
              multisliceLap d (nodeCount d (j - 1 - r))))) ^ (d ^ r)) ^ d =
        ∏ r ∈ Finset.range (j + 1),
          (Matrix.trace (matExp (-w (j + 1 - 1 - r) •
            multisliceLap d (nodeCount d (j + 1 - 1 - r))))) ^ (d ^ r) := by
      let F : ℕ → ℝ := fun k => Matrix.trace (matExp (-w k • multisliceLap d (nodeCount d k)))
      change F j * (∏ r ∈ Finset.range j, F (j - 1 - r) ^ (d ^ r)) ^ d =
        ∏ r ∈ Finset.range (j + 1), F (j + 1 - 1 - r) ^ (d ^ r)
      rw [Finset.prod_range_succ', mul_comm, ← Finset.prod_pow]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      have hidx : j - (r + 1) = j - 1 - r := by omega
      rw [hidx, ← pow_mul, pow_succ]
    calc
      Matrix.trace (matExp (-weightedKronLap d w (j + 1)))
        = Matrix.trace (matExp (-(w j • cliqueLap (Finset.univ : Finset (Fin (d * q + 1))) +
            liftH d q hq (kronSum d (weightedKronLap d w j))))) := htr_eq
      _ ≤ Matrix.trace (matExp (-w j • multisliceLap d q)) *
            (Matrix.trace (matExp (-weightedKronLap d w j))) ^ d := hstep
      _ ≤ Matrix.trace (matExp (-w j • multisliceLap d q)) *
            (∏ r ∈ Finset.range j,
              (Matrix.trace (matExp (-w (j - 1 - r) •
                multisliceLap d (nodeCount d (j - 1 - r))))) ^ (d ^ r)) ^ d :=
            mul_le_mul_of_nonneg_left hpow_le hms_nn
      _ = ∏ r ∈ Finset.range (j + 1),
            (Matrix.trace (matExp (-w (j + 1 - 1 - r) •
              multisliceLap d (nodeCount d (j + 1 - 1 - r))))) ^ (d ^ r) := hprod_eq

lemma kronCoeff_nonneg (d h r : ℕ) : 0 ≤ kronCoeff d h r := by
  rw [kronCoeff]
  split_ifs <;> positivity

theorem tv_sq_le_trace_product (d h T : ℕ) (hd : 2 ≤ d) (hh : 1 ≤ h)
    (hKron : (OMA_1912_06771.treeLap d h - OMA_1912_06771.kronLap d h).PosSemidef) :
    4 * (OMA.S_arxiv_1912_06771.totalVariation d h T) ^ 2 + 1 ≤
      ∏ r ∈ Finset.range h,
        (Matrix.trace (OMA_1912_06771.matExp
          (-(((T : ℝ) / ((OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) - 1)) *
              OMA_1912_06771.kronCoeff d h r) •
            OMA_1912_06771.multisliceLap d (OMA.S_arxiv_1912_06771.nodeCount d (h - 1 - r))))) ^ (d ^ r) := by
  have hn2 : 2 ≤ nodeCount d h := two_le_nodeCount hd hh
  have hn_pos : (0 : ℝ) < (nodeCount d h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ nodeCount d h := by exact_mod_cast hn2
    linarith
  let θ : ℝ := (T : ℝ) / ((nodeCount d h : ℝ) - 1)
  have hθ : 0 ≤ θ := by positivity
  have h1 : 4 * (totalVariation d h T) ^ 2 + 1 ≤
      Matrix.trace (matExp (-θ • treeLap d h)) :=
    four_mul_tv_sq_add_one_le_trace_matExp_treeLap d h T hd hh
  have h2 : Matrix.trace (matExp (-θ • treeLap d h)) ≤
      Matrix.trace (matExp (-θ • kronLap d h)) :=
    trace_matExp_neg_smul_le_of_posSemidef (kronLap_isHermitian d h) hKron hθ
  let w : ℕ → ℝ := fun k => θ * kronCoeff d h (h - 1 - k)
  have hw : ∀ k : ℕ, 0 ≤ w k := fun k => mul_nonneg hθ (kronCoeff_nonneg d h _)
  have hwk_eq : weightedKronLap d w h = θ • kronLap d h := by
    rw [weightedKronLap, kronLap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hlt : r < h := Finset.mem_range.mp hr
    have hidx : h - 1 - (h - 1 - r) = r := by omega
    simp only [w, hidx, mul_smul]
  have h3 := trace_matExp_neg_weightedKronLap_le d hd w hw h
  rw [hwk_eq, ← neg_smul] at h3
  have hrhs_eq :
      ∏ r ∈ Finset.range h,
        (Matrix.trace (matExp (-w (h - 1 - r) •
          multisliceLap d (nodeCount d (h - 1 - r))))) ^ (d ^ r) =
      ∏ r ∈ Finset.range h,
        (Matrix.trace (matExp (-(θ * kronCoeff d h r) •
          multisliceLap d (nodeCount d (h - 1 - r))))) ^ (d ^ r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hlt : r < h := Finset.mem_range.mp hr
    have hidx : h - 1 - (h - 1 - r) = r := by omega
    simp only [w, hidx]
  rw [hrhs_eq] at h3
  exact (h1.trans h2).trans h3

end WeightedKron

end OMA_1912_06771.TraceProduct
end Mod_TraceProduct

section Mod_JuntaAndUpper

namespace OMA_1912_06771.JuntaAndUpper

open scoped BigOperators Matrix RealInnerProductSpace
open OMA.S_arxiv_1912_06771 OMA_1912_06771

/-!
Part A: Junta Filtration and Multislice Heat-Kernel Trace Bound
-/

section TraceEigenbasis

private lemma pi_normedSpace_exp_apply {Ω : Type*} (v : Ω → ℝ) (j : Ω) :
    (NormedSpace.exp v) j = Real.exp (v j) := by
  have hhas : HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹ • v ^ n))
      (fun i => NormedSpace.exp (v i)) := by
    rw [HasSum, tendsto_pi_nhds]
    intro i
    have hi := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (v i)
    rw [HasSum] at hi
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply] using hi
  have heq : NormedSpace.exp v = fun i => NormedSpace.exp (v i) := by
    rw [NormedSpace.exp_eq_tsum_rat]
    exact hhas.tsum_eq
  rw [heq, Real.exp_eq_exp_ℝ]

private lemma trace_matExp_eq_sum_of_eigenbasis
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (A : Matrix Ω Ω ℝ)
    (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ Ω))
    (ν : ι → ℝ)
    (hEig : ∀ i : ι, A.toEuclideanLin (B i) = ν i • B i) :
    Matrix.trace (matExp A) = ∑ i : ι, Real.exp (ν i) := by
  have hcard : Fintype.card Ω = Fintype.card ι := by
    have h1 : Module.finrank ℝ (EuclideanSpace ℝ Ω) = Fintype.card Ω := finrank_euclideanSpace
    have h2 : Module.finrank ℝ (EuclideanSpace ℝ Ω) = Fintype.card ι :=
      Module.finrank_eq_card_basis B.toBasis
    omega
  let e : Ω ≃ ι := Fintype.equivOfCardEq hcard
  let B' : OrthonormalBasis Ω ℝ (EuclideanSpace ℝ Ω) := B.reindex e.symm
  let ν' : Ω → ℝ := fun j => ν (e j)
  have hEig' : ∀ j : Ω, A *ᵥ ⇑(B' j) = ν' j • ⇑(B' j) := by
    intro j
    have h := hEig (e j)
    have h' : A.toEuclideanLin (B' j) = ν' j • B' j := by
      simpa [B', ν', OrthonormalBasis.reindex_apply] using h
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using congr_arg WithLp.ofLp h'
  let U : Matrix.unitaryGroup Ω ℝ :=
    ⟨(EuclideanSpace.basisFun Ω ℝ).toBasis.toMatrix B'.toBasis,
      (EuclideanSpace.basisFun Ω ℝ).toMatrix_orthonormalBasis_mem_unitary B'⟩
  let u : (Matrix Ω Ω ℝ)ˣ := Unitary.toUnits U
  have hU_apply : ∀ i j : Ω, (u : Matrix Ω Ω ℝ) i j = (B' j) i := by
    intro i j
    change ((EuclideanSpace.basisFun Ω ℝ).toBasis.toMatrix B'.toBasis) i j = (B' j) i
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    simp [EuclideanSpace.basisFun_repr]
  have hAU : A * (u : Matrix Ω Ω ℝ) = (u : Matrix Ω Ω ℝ) * Matrix.diagonal ν' := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hcol : (∑ k : Ω, A i k * (u : Matrix Ω Ω ℝ) k j) = (A *ᵥ ⇑(B' j)) i := by
      simp [Matrix.mulVec, dotProduct, hU_apply]
    rw [hcol, hEig' j, Pi.smul_apply, smul_eq_mul, hU_apply, mul_comm]
  have hA_conj : A = (u : Matrix Ω Ω ℝ) * Matrix.diagonal ν' * (u⁻¹ : (Matrix Ω Ω ℝ)ˣ) := by
    calc A = A * ((u : Matrix Ω Ω ℝ) * (u⁻¹ : (Matrix Ω Ω ℝ)ˣ)) := by simp
      _ = (A * (u : Matrix Ω Ω ℝ)) * (u⁻¹ : (Matrix Ω Ω ℝ)ˣ) := by rw [Matrix.mul_assoc]
      _ = (u : Matrix Ω Ω ℝ) * Matrix.diagonal ν' * (u⁻¹ : (Matrix Ω Ω ℝ)ˣ) := by rw [hAU]
  have hexp :
      matExp A = (u : Matrix Ω Ω ℝ) * Matrix.diagonal (NormedSpace.exp ν') *
        (u⁻¹ : (Matrix Ω Ω ℝ)ˣ) := by
    change NormedSpace.exp A = _
    rw [hA_conj, Matrix.exp_units_conj, Matrix.exp_diagonal]
  rw [hexp, Matrix.trace_mul_cycle]
  have hinv : ((u⁻¹ : (Matrix Ω Ω ℝ)ˣ) : Matrix Ω Ω ℝ) * (u : Matrix Ω Ω ℝ) = 1 := u.inv_mul
  rw [hinv, Matrix.one_mul, Matrix.trace_diagonal]
  calc ∑ j : Ω, (NormedSpace.exp ν') j
      = ∑ j : Ω, Real.exp (ν (e j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact pi_normedSpace_exp_apply ν' j
    _ = ∑ i : ι, Real.exp (ν i) := Equiv.sum_comp e (fun i => Real.exp (ν i))

private lemma trace_matExp_nonneg_of_isHermitian
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {A : Matrix Ω Ω ℝ} (hA : A.IsHermitian) :
    0 ≤ Matrix.trace (matExp A) := by
  have hEig : ∀ i : Ω, A.toEuclideanLin (hA.eigenvectorBasis i) =
      hA.eigenvalues i • hA.eigenvectorBasis i := by
    intro i
    apply WithLp.ofLp_injective
    simpa [Matrix.toLpLin_apply, WithLp.toLp_smul] using hA.mulVec_eigenvectorBasis i
  rw [trace_matExp_eq_sum_of_eigenbasis A hA.eigenvectorBasis hA.eigenvalues hEig]
  exact Finset.sum_nonneg fun i _ => Real.exp_nonneg _

end TraceEigenbasis

section MultisliceBasic

private def c0 (d : ℕ) : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩

private def colorCount (d q : ℕ) (c : Fin (d + 1)) : ℕ :=
  if c = Fin.last d then 1 else q

private lemma coloring_card_eq (d q : ℕ) (f : Coloring d q) (c : Fin (d + 1)) :
    (Finset.univ.filter fun i => f.1 i = c).card = colorCount d q c := by
  unfold colorCount
  by_cases hc : c = Fin.last d
  · subst hc
    simp [f.2.2]
  · simp only [hc, ↓reduceIte]
    have hlt : c.val < d := by
      have h1 : c.val ≤ d := Nat.le_of_lt_succ c.isLt
      have h2 : c.val ≠ d := fun h => hc (Fin.ext h)
      omega
    have hcast : (⟨c.val, hlt⟩ : Fin d).castSucc = c := Fin.ext rfl
    rw [← hcast]
    exact f.2.1 ⟨c.val, hlt⟩

private lemma coloring_card_c0 (d q : ℕ) (hd : 1 ≤ d) (f : Coloring d q) :
    (Finset.univ.filter fun i => f.1 i = c0 d).card = q := by
  have hne : c0 d ≠ Fin.last d := by
    intro h
    have hv : (0 : ℕ) = d := congr_arg Fin.val h
    omega
  rw [coloring_card_eq, colorCount, if_neg hne]

private lemma multisliceSwap_invol (d q : ℕ) (u v : Fin (d * q + 1)) (f : Coloring d q) :
    multisliceSwap d q u v (multisliceSwap d q u v f) = f := by
  apply Subtype.ext
  funext i
  simp [multisliceSwap]

private lemma multisliceSwap_comm (d q : ℕ) (u v : Fin (d * q + 1)) (f : Coloring d q) :
    multisliceSwap d q u v f = multisliceSwap d q v u f := by
  apply Subtype.ext
  funext i
  simp [multisliceSwap, Equiv.swap_comm]

private lemma multisliceLap_isHermitian (d q : ℕ) : (multisliceLap d q).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext f g
  simp only [multisliceLap, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have h1 : (g = f) ↔ (f = g) := eq_comm
  have h2 : (multisliceSwap d q u v g = f) ↔ (multisliceSwap d q u v f = g) := by
    constructor <;> intro h
    · rw [← h, multisliceSwap_invol]
    · rw [← h, multisliceSwap_invol]
  simp only [h1, h2]

private lemma multisliceLap_mulVec (d q : ℕ) (x : Coloring d q → ℝ) (f : Coloring d q) :
    ((multisliceLap d q) *ᵥ x) f =
      (1 / 2 : ℝ) * ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
        (x f - x (multisliceSwap d q u v f)) := by
  simp only [multisliceLap, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.sum_mulVec, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (multisliceSwap d q u v f)]
  · simp
  · intro g _ hg
    simp [Ne.symm hg]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

end MultisliceBasic

section JuntaFiltration

private abbrev JuntaIdx (d q k : ℕ) :=
  { p : Finset (Fin (d * q + 1)) × (Fin (d * q + 1) → Fin (d + 1)) //
    p.1.card = k ∧ (∀ i ∈ p.1, p.2 i ≠ c0 d) ∧ (∀ i ∉ p.1, p.2 i = c0 d) }

private lemma card_juntaIdx (d q k : ℕ) :
    Fintype.card (JuntaIdx d q k) = (d * q + 1).choose k * d ^ k := by
  let e : JuntaIdx d q k ≃
      Σ I : { s : Finset (Fin (d * q + 1)) // s.card = k },
        (I.1 → { c : Fin (d + 1) // c ≠ c0 d }) :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, fun i => ⟨p.1.2 i.1, p.2.2.1 i.1 i.2⟩⟩
      invFun := fun x =>
        ⟨(x.1.1, fun i => if hi : i ∈ x.1.1 then (x.2 ⟨i, hi⟩).1 else c0 d),
          x.1.2,
          fun i hi => by simp only [hi, ↓reduceDIte]; exact (x.2 ⟨i, hi⟩).2,
          fun i hi => by simp only [hi, ↓reduceDIte]⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext i
          by_cases hi : i ∈ p.1.1
          · simp [hi]
          · simp [hi, p.2.2.2 i hi]
      right_inv := fun x => by
        rcases x with ⟨⟨I, hI⟩, f⟩
        dsimp only
        refine Sigma.ext (Subtype.ext rfl) ?_
        simp only [heq_eq_eq]
        funext ⟨i, hi⟩
        apply Subtype.ext
        simp [hi] }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hcol : Fintype.card { c : Fin (d + 1) // c ≠ c0 d } = d := by
    have h1 : Fintype.card { c : Fin (d + 1) // c ≠ c0 d } =
        (Finset.univ.erase (c0 d)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
          invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hpow : ∀ I : { s : Finset (Fin (d * q + 1)) // s.card = k },
      Fintype.card (I.1 → { c : Fin (d + 1) // c ≠ c0 d }) = d ^ k := by
    intro I
    rw [Fintype.card_fun, hcol, Fintype.card_coe, I.2]
  simp_rw [hpow, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  have hsub : Fintype.card { s : Finset (Fin (d * q + 1)) // s.card = k } =
      (Finset.powersetCard k (Finset.univ : Finset (Fin (d * q + 1)))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hsub, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private noncomputable def phi (d q k : ℕ) (p : JuntaIdx d q k) :
    EuclideanSpace ℝ (Coloring d q) :=
  WithLp.toLp 2 (fun f : Coloring d q => if ∀ i ∈ p.1.1, f.1 i = p.1.2 i then (1 : ℝ) else 0)

private lemma phi_apply (d q k : ℕ) (p : JuntaIdx d q k) (f : Coloring d q) :
    (phi d q k p) f = if ∀ i ∈ p.1.1, f.1 i = p.1.2 i then (1 : ℝ) else 0 := rfl

private noncomputable def W (d q : ℕ) : ℕ → Submodule ℝ (EuclideanSpace ℝ (Coloring d q))
  | 0 => Submodule.span ℝ (Set.range (phi d q 0))
  | k + 1 => W d q k ⊔ Submodule.span ℝ (Set.range (phi d q (k + 1)))

private noncomputable def V (d q : ℕ) : ℕ → Submodule ℝ (EuclideanSpace ℝ (Coloring d q))
  | 0 => W d q 0
  | k + 1 => W d q (k + 1) ⊓ (W d q k)ᗮ

private lemma W_mono (d q : ℕ) : Monotone (W d q) := by
  refine monotone_nat_of_le_succ fun k => ?_
  exact le_sup_left

private lemma phi_mem_W (d q k : ℕ) (p : JuntaIdx d q k) : phi d q k p ∈ W d q k := by
  cases k with
  | zero => exact Submodule.subset_span ⟨p, rfl⟩
  | succ k =>
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨p, rfl⟩)

private lemma V_le_W (d q k : ℕ) : V d q k ≤ W d q k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact inf_le_left

private lemma iSup_V_eq_W (d q : ℕ) : ∀ k : ℕ, (⨆ j : Fin (k + 1), V d q j.1) = W d q k
  | 0 => by
    apply le_antisymm
    · refine iSup_le fun j => ?_
      have hj : j.1 = 0 := by omega
      rw [hj]
      exact le_rfl
    · exact le_iSup (fun j : Fin 1 => V d q j.1) ⟨0, Nat.zero_lt_one⟩
  | k + 1 => by
    have ih := iSup_V_eq_W d q k
    apply le_antisymm
    · refine iSup_le fun j => ?_
      exact (V_le_W d q j.1).trans (W_mono d q (Nat.le_of_lt_succ j.isLt))
    · intro w hw
      have hdecomp : w = (W d q k).starProjection w + (w - (W d q k).starProjection w) := by
        abel
      rw [hdecomp]
      refine Submodule.add_mem _ ?_ ?_
      · have hw1 : (W d q k).starProjection w ∈ ⨆ j : Fin (k + 1), V d q j.1 :=
          ih.symm ▸ Submodule.starProjection_apply_mem (W d q k) w
        have hle : (⨆ j : Fin (k + 1), V d q j.1) ≤ ⨆ j : Fin (k + 2), V d q j.1 := by
          refine iSup_le fun j => ?_
          exact le_iSup (fun i : Fin (k + 2) => V d q i.1) ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩
        exact hle hw1
      · have hw2_W : w - (W d q k).starProjection w ∈ W d q (k + 1) :=
          Submodule.sub_mem _ hw ((W_mono d q (Nat.le_succ k)) (Submodule.starProjection_apply_mem _ _))
        have hw2_orth : w - (W d q k).starProjection w ∈ (W d q k)ᗮ :=
          Submodule.sub_starProjection_mem_orthogonal w
        have hw2_V : w - (W d q k).starProjection w ∈ V d q (k + 1) := ⟨hw2_W, hw2_orth⟩
        exact le_iSup (fun i : Fin (k + 2) => V d q i.1) ⟨k + 1, Nat.lt_succ_self _⟩ hw2_V

private lemma V_orth (d q : ℕ) {j k : ℕ} (hjk : j ≠ k)
    {x y : EuclideanSpace ℝ (Coloring d q)} (hx : x ∈ V d q j) (hy : y ∈ V d q k) :
    ⟪x, y⟫ = 0 := by
  rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
  · cases k with
    | zero => omega
    | succ k =>
      have hxW : x ∈ W d q k := (W_mono d q (Nat.le_of_lt_succ hlt)) (V_le_W d q j hx)
      exact hy.2 x hxW
  · cases j with
    | zero => omega
    | succ j =>
      have hyW : y ∈ W d q j := (W_mono d q (Nat.le_of_lt_succ hgt)) (V_le_W d q k hy)
      exact inner_eq_zero_symm.mp (hx.2 y hyW)

private lemma W_top (d q : ℕ) (hd : 2 ≤ d) : W d q (d * q + 1 - q) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hsingle : ∀ f₀ : Coloring d q, EuclideanSpace.single f₀ (1 : ℝ) ∈ W d q (d * q + 1 - q) := by
    intro f₀
    let I : Finset (Fin (d * q + 1)) := Finset.univ.filter fun i => f₀.1 i ≠ c0 d
    have hI_card : I.card = d * q + 1 - q := by
      have hcompl : I = (Finset.univ.filter fun i => f₀.1 i = c0 d)ᶜ := by
        ext i
        simp [I]
      rw [hcompl, Finset.card_compl, Fintype.card_fin, coloring_card_c0 d q (by omega) f₀]
    let p : JuntaIdx d q (d * q + 1 - q) :=
      ⟨(I, f₀.1), hI_card,
        fun i hi => (Finset.mem_filter.mp hi).2,
        fun i hi => by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)⟩
    have hphi_eq : phi d q (d * q + 1 - q) p = EuclideanSpace.single f₀ (1 : ℝ) := by
      apply PiLp.ext
      intro f
      rw [phi_apply, PiLp.single_apply]
      by_cases hff : f = f₀
      · subst hff
        simp [p]
      · simp only [hff, ↓reduceIte]
        rw [if_neg]
        intro hall
        apply hff
        apply Subtype.ext
        funext i
        let J : Finset (Fin (d * q + 1)) := Finset.univ.filter fun j => f.1 j ≠ c0 d
        have hJ_card : J.card = d * q + 1 - q := by
          have hcompl : J = (Finset.univ.filter fun j => f.1 j = c0 d)ᶜ := by
            ext j
            simp [J]
          rw [hcompl, Finset.card_compl, Fintype.card_fin, coloring_card_c0 d q (by omega) f]
        have hIJ_sub : I ⊆ J := by
          intro j hj
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ j, ?_⟩
          rw [hall j hj]
          exact (Finset.mem_filter.mp hj).2
        have hIJ : I = J := Finset.eq_of_subset_of_card_le hIJ_sub (by omega)
        by_cases hi : i ∈ I
        · exact hall i hi
        · have hiJ : i ∉ J := hIJ ▸ hi
          have hf_i : f.1 i = c0 d := by
            by_contra hne
            exact hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          have hf0_i : f₀.1 i = c0 d := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          rw [hf_i, hf0_i]
    rw [← hphi_eq]
    exact phi_mem_W d q (d * q + 1 - q) p
  have hx_eq : x = ∑ f₀ : Coloring d q, x f₀ • EuclideanSpace.single f₀ (1 : ℝ) := by
    apply PiLp.ext
    intro f
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hx_eq]
  exact Submodule.sum_mem _ fun f₀ _ => Submodule.smul_mem _ _ (hsingle f₀)

private def swapIdxAll (d q k : ℕ) (u v : Fin (d * q + 1)) (p : JuntaIdx d q k) :
    JuntaIdx d q k :=
  if huv : u ∈ p.1.1 ∧ v ∈ p.1.1 then
    ⟨(p.1.1, fun i => p.1.2 (Equiv.swap u v i)),
      p.2.1,
      fun i hi => by
        dsimp only at hi ⊢
        have hsw : Equiv.swap u v i ∈ p.1.1 := by
          by_cases hiu : i = u
          · subst hiu; simpa using huv.2
          · by_cases hiv : i = v
            · subst hiv; simpa using huv.1
            · rwa [Equiv.swap_apply_of_ne_of_ne hiu hiv]
        exact p.2.2.1 _ hsw,
      fun i hi => by
        dsimp only at hi ⊢
        have hiu : i ≠ u := fun h => hi (h ▸ huv.1)
        have hiv : i ≠ v := fun h => hi (h ▸ huv.2)
        rw [Equiv.swap_apply_of_ne_of_ne hiu hiv]
        exact p.2.2.2 i hi⟩
  else p

private lemma swapIdxAll_fst (d q k : ℕ) (u v : Fin (d * q + 1)) (p : JuntaIdx d q k) :
    (swapIdxAll d q k u v p).1.1 = p.1.1 := by
  unfold swapIdxAll
  split_ifs <;> rfl

private lemma swapIdxAll_invol (d q k : ℕ) (u v : Fin (d * q + 1)) (p : JuntaIdx d q k) :
    swapIdxAll d q k u v (swapIdxAll d q k u v p) = p := by
  unfold swapIdxAll
  by_cases huv : u ∈ p.1.1 ∧ v ∈ p.1.1
  · rw [dif_pos huv, dif_pos huv]
    apply Subtype.ext
    dsimp only
    apply Prod.ext
    · rfl
    · funext i
      simp
  · rw [dif_neg huv, dif_neg huv]

private def eraseIdx (d q k : ℕ) (p : JuntaIdx d q (k + 1)) (u : Fin (d * q + 1))
    (hu : u ∈ p.1.1) : JuntaIdx d q k :=
  ⟨(p.1.1.erase u, Function.update p.1.2 u (c0 d)),
    by rw [Finset.card_erase_of_mem hu, p.2.1]; omega,
    fun i hi => by
      dsimp only at hi ⊢
      rcases Finset.mem_erase.mp hi with ⟨hiu, hiI⟩
      rw [Function.update_of_ne hiu]
      exact p.2.2.1 i hiI,
    fun i hi => by
      dsimp only at hi ⊢
      by_cases hiu : i = u
      · subst hiu
        simp
      · rw [Function.update_of_ne hiu]
        have hiI : i ∉ p.1.1 := fun h => hi (Finset.mem_erase.mpr ⟨hiu, h⟩)
        exact p.2.2.2 i hiI⟩

private lemma phi_multisliceSwap_eq_swapIdxAll (d q k : ℕ) (u v : Fin (d * q + 1))
    (p : JuntaIdx d q k) (hu : u ∈ p.1.1) (hv : v ∈ p.1.1) (f : Coloring d q) :
    (phi d q k p) (multisliceSwap d q u v f) = (phi d q k (swapIdxAll d q k u v p)) f := by
  simp only [phi_apply, multisliceSwap, swapIdxAll, hu, hv, and_self, ↓reduceDIte]
  congr 1
  apply propext
  constructor
  · intro h i hi
    have hsw : Equiv.swap u v i ∈ p.1.1 := by
      by_cases hiu : i = u
      · subst hiu; simpa using hv
      · by_cases hiv : i = v
        · subst hiv; simpa using hu
        · rwa [Equiv.swap_apply_of_ne_of_ne hiu hiv]
    simpa using h (Equiv.swap u v i) hsw
  · intro h i hi
    have hsw : Equiv.swap u v i ∈ p.1.1 := by
      by_cases hiu : i = u
      · subst hiu; simpa using hv
      · by_cases hiv : i = v
        · subst hiv; simpa using hu
        · rwa [Equiv.swap_apply_of_ne_of_ne hiu hiv]
    simpa using h (Equiv.swap u v i) hsw

private lemma phi_multisliceSwap_of_not_mem (d q k : ℕ) (u v : Fin (d * q + 1))
    (p : JuntaIdx d q k) (hu : u ∉ p.1.1) (hv : v ∉ p.1.1) (f : Coloring d q) :
    (phi d q k p) (multisliceSwap d q u v f) = (phi d q k p) f := by
  simp only [phi_apply, multisliceSwap]
  congr 1
  apply propext
  constructor <;> intro h i hi
  · have hiu : i ≠ u := fun h' => hu (h' ▸ hi)
    have hiv : i ≠ v := fun h' => hv (h' ▸ hi)
    simpa [Equiv.swap_apply_of_ne_of_ne hiu hiv] using h i hi
  · have hiu : i ≠ u := fun h' => hu (h' ▸ hi)
    have hiv : i ≠ v := fun h' => hv (h' ▸ hi)
    simpa [Equiv.swap_apply_of_ne_of_ne hiu hiv] using h i hi

private lemma phi_zero_lap (d q : ℕ) (p : JuntaIdx d q 0) :
    (multisliceLap d q).toEuclideanLin (phi d q 0 p) = 0 := by
  have hI : p.1.1 = ∅ := Finset.card_eq_zero.mp p.2.1
  apply PiLp.ext
  intro f
  change ((multisliceLap d q) *ᵥ ⇑(phi d q 0 p)) f = 0
  rw [multisliceLap_mulVec]
  have hterm : ∀ u v : Fin (d * q + 1),
      (phi d q 0 p) f - (phi d q 0 p) (multisliceSwap d q u v f) = 0 := by
    intro u v
    simp [phi_apply, hI]
  simp [hterm]

private lemma cross_sum_formula (d q k : ℕ) (p : JuntaIdx d q (k + 1))
    (u : Fin (d * q + 1)) (hu : u ∈ p.1.1) (f : Coloring d q) :
    (∑ v ∈ p.1.1ᶜ, ((phi d q (k + 1) p) f - (phi d q (k + 1) p) (multisliceSwap d q u v f))) =
      ((d * q + 1 - (k + 1) + 1 : ℕ) : ℝ) * (phi d q (k + 1) p) f +
        ((∑ i ∈ p.1.1.erase u, if p.1.2 i = p.1.2 u then (1 : ℝ) else 0) -
          (colorCount d q (p.1.2 u) : ℝ)) * (phi d q k (eraseIdx d q k p u hu)) f := by
  let ψ : ℝ := (phi d q k (eraseIdx d q k p u hu)) f
  have hψ_def : ψ = if ∀ i ∈ p.1.1.erase u, f.1 i = p.1.2 i then (1 : ℝ) else 0 := by
    simp only [ψ, phi_apply, eraseIdx]
    congr 1
    apply propext
    constructor <;> intro h i hi
    · have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
      simpa [Function.update_of_ne hiu] using h i hi
    · have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
      simpa [Function.update_of_ne hiu] using h i hi
  have hphi_eq : (phi d q (k + 1) p) f = ψ * (if f.1 u = p.1.2 u then (1 : ℝ) else 0) := by
    rw [phi_apply, hψ_def]
    by_cases h1 : ∀ i ∈ p.1.1.erase u, f.1 i = p.1.2 i
    · by_cases h2 : f.1 u = p.1.2 u
      · have hall : ∀ i ∈ p.1.1, f.1 i = p.1.2 i := by
          intro i hi
          by_cases hiu : i = u
          · subst hiu; exact h2
          · exact h1 i (Finset.mem_erase.mpr ⟨hiu, hi⟩)
        rw [if_pos hall, if_pos h1, if_pos h2, mul_one]
      · have hnot : ¬ ∀ i ∈ p.1.1, f.1 i = p.1.2 i := fun hall => h2 (hall u hu)
        rw [if_neg hnot, if_pos h1, if_neg h2, mul_zero]
    · have hnot : ¬ ∀ i ∈ p.1.1, f.1 i = p.1.2 i := by
        intro hall
        exact h1 fun i hi => hall i (Finset.mem_of_mem_erase hi)
      rw [if_neg hnot, if_neg h1, zero_mul]
  have hswap_v : ∀ v ∈ p.1.1ᶜ,
      (phi d q (k + 1) p) (multisliceSwap d q u v f) =
        ψ * (if f.1 v = p.1.2 u then (1 : ℝ) else 0) := by
    intro v hv
    have hv_not : v ∉ p.1.1 := Finset.mem_compl.mp hv
    rw [phi_apply, hψ_def]
    by_cases h1 : ∀ i ∈ p.1.1.erase u, f.1 i = p.1.2 i
    · by_cases h2 : f.1 v = p.1.2 u
      · have hall : ∀ i ∈ p.1.1, (multisliceSwap d q u v f).1 i = p.1.2 i := by
          intro i hi
          change f.1 (Equiv.swap u v i) = p.1.2 i
          by_cases hiu : i = u
          · subst hiu; simpa using h2
          · have hiv : i ≠ v := fun h => hv_not (h ▸ hi)
            rw [Equiv.swap_apply_of_ne_of_ne hiu hiv]
            exact h1 i (Finset.mem_erase.mpr ⟨hiu, hi⟩)
        rw [if_pos hall, if_pos h1, if_pos h2, mul_one]
      · have hnot : ¬ ∀ i ∈ p.1.1, (multisliceSwap d q u v f).1 i = p.1.2 i := by
          intro hall
          have := hall u hu
          change f.1 (Equiv.swap u v u) = p.1.2 u at this
          simp at this
          exact h2 this
        rw [if_neg hnot, if_pos h1, if_neg h2, mul_zero]
    · have hnot : ¬ ∀ i ∈ p.1.1, (multisliceSwap d q u v f).1 i = p.1.2 i := by
        intro hall
        apply h1
        intro i hi
        rcases Finset.mem_erase.mp hi with ⟨hiu, hiI⟩
        have hiv : i ≠ v := fun h => hv_not (h ▸ hiI)
        have hi_eq : f.1 (Equiv.swap u v i) = p.1.2 i := hall i hiI
        simpa [Equiv.swap_apply_of_ne_of_ne hiu hiv] using hi_eq
      rw [if_neg hnot, if_neg h1, zero_mul]
  have hsum_compl :
      (∑ v ∈ p.1.1ᶜ, ((phi d q (k + 1) p) f - (phi d q (k + 1) p) (multisliceSwap d q u v f))) =
        (p.1.1ᶜ.card : ℝ) * (phi d q (k + 1) p) f -
          ψ * ∑ v ∈ p.1.1ᶜ, (if f.1 v = p.1.2 u then (1 : ℝ) else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv => hswap_v v hv
  have htotal :
      (∑ v : Fin (d * q + 1), if f.1 v = p.1.2 u then (1 : ℝ) else 0) =
        (colorCount d q (p.1.2 u) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast coloring_card_eq d q f (p.1.2 u)
  have hsplit_ind :
      (∑ v ∈ p.1.1ᶜ, if f.1 v = p.1.2 u then (1 : ℝ) else 0) =
        (colorCount d q (p.1.2 u) : ℝ) -
          (if f.1 u = p.1.2 u then (1 : ℝ) else 0) -
          ∑ i ∈ p.1.1.erase u, if f.1 i = p.1.2 u then (1 : ℝ) else 0 := by
    have h1 : (∑ v ∈ p.1.1, if f.1 v = p.1.2 u then (1 : ℝ) else 0) +
        (∑ v ∈ p.1.1ᶜ, if f.1 v = p.1.2 u then (1 : ℝ) else 0) =
        (colorCount d q (p.1.2 u) : ℝ) := by
      rw [Finset.sum_add_sum_compl, htotal]
    have h2 : (∑ v ∈ p.1.1, if f.1 v = p.1.2 u then (1 : ℝ) else 0) =
        (if f.1 u = p.1.2 u then (1 : ℝ) else 0) +
          ∑ i ∈ p.1.1.erase u, if f.1 i = p.1.2 u then (1 : ℝ) else 0 := by
      rw [← Finset.add_sum_erase _ _ hu]
    linarith
  have hψ_erase :
      ψ * (∑ i ∈ p.1.1.erase u, if f.1 i = p.1.2 u then (1 : ℝ) else 0) =
        (∑ i ∈ p.1.1.erase u, if p.1.2 i = p.1.2 u then (1 : ℝ) else 0) * ψ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hψ_def]
    by_cases h1 : ∀ j ∈ p.1.1.erase u, f.1 j = p.1.2 j
    · rw [if_pos h1, h1 i hi, one_mul, mul_one]
    · rw [if_neg h1, zero_mul, mul_zero]
  have hcard_compl : (p.1.1ᶜ.card : ℝ) + 1 = ((d * q + 1 - (k + 1) + 1 : ℕ) : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, p.2.1]
    push_cast
    rfl
  rw [hsum_compl, hsplit_ind]
  have hmul : ψ * ((colorCount d q (p.1.2 u) : ℝ) -
      (if f.1 u = p.1.2 u then (1 : ℝ) else 0) -
      ∑ i ∈ p.1.1.erase u, if f.1 i = p.1.2 u then (1 : ℝ) else 0) =
      (colorCount d q (p.1.2 u) : ℝ) * ψ -
        (phi d q (k + 1) p) f -
        (∑ i ∈ p.1.1.erase u, if p.1.2 i = p.1.2 u then (1 : ℝ) else 0) * ψ := by
    calc ψ * ((colorCount d q (p.1.2 u) : ℝ) -
          (if f.1 u = p.1.2 u then (1 : ℝ) else 0) -
          ∑ i ∈ p.1.1.erase u, if f.1 i = p.1.2 u then (1 : ℝ) else 0)
        = (colorCount d q (p.1.2 u) : ℝ) * ψ -
          ψ * (if f.1 u = p.1.2 u then (1 : ℝ) else 0) -
          ψ * ∑ i ∈ p.1.1.erase u, if f.1 i = p.1.2 u then (1 : ℝ) else 0 := by ring
      _ = (colorCount d q (p.1.2 u) : ℝ) * ψ - (phi d q (k + 1) p) f -
          (∑ i ∈ p.1.1.erase u, if p.1.2 i = p.1.2 u then (1 : ℝ) else 0) * ψ := by
        rw [← hphi_eq, hψ_erase]
  rw [hmul]
  change (p.1.1ᶜ.card : ℝ) * (phi d q (k + 1) p) f -
      ((colorCount d q (p.1.2 u) : ℝ) * ψ - (phi d q (k + 1) p) f -
        (∑ i ∈ p.1.1.erase u, if p.1.2 i = p.1.2 u then (1 : ℝ) else 0) * ψ) =
      ((d * q + 1 - (k + 1) + 1 : ℕ) : ℝ) * (phi d q (k + 1) p) f +
        ((∑ i ∈ p.1.1.erase u, if p.1.2 i = p.1.2 u then (1 : ℝ) else 0) -
          (colorCount d q (p.1.2 u) : ℝ)) * ψ
  rw [← hcard_compl]
  ring

private lemma lap_phi_succ_eq (d q k : ℕ) (p : JuntaIdx d q (k + 1)) :
    ∃ w ∈ W d q k,
      (multisliceLap d q).toEuclideanLin (phi d q (k + 1) p) =
        (((k + 1 : ℕ) : ℝ) * ((d * q + 1 - (k + 1) + 1 : ℕ) : ℝ)) • phi d q (k + 1) p +
        (1 / 2 : ℝ) • ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
          (phi d q (k + 1) p - phi d q (k + 1) (swapIdxAll d q (k + 1) u v p)) +
        w := by
  let coeff : ∀ u ∈ p.1.1, ℝ := fun u _ =>
    (∑ i ∈ p.1.1.erase u, if p.1.2 i = p.1.2 u then (1 : ℝ) else 0) -
      (colorCount d q (p.1.2 u) : ℝ)
  let w : EuclideanSpace ℝ (Coloring d q) :=
    ∑ u ∈ p.1.1.attach, coeff u.1 u.2 • phi d q k (eraseIdx d q k p u.1 u.2)
  have hw_mem : w ∈ W d q k := by
    refine Submodule.sum_mem _ fun u _ => ?_
    exact Submodule.smul_mem _ _ (phi_mem_W d q k (eraseIdx d q k p u.1 u.2))
  refine ⟨w, hw_mem, ?_⟩
  apply PiLp.ext
  intro f
  change ((multisliceLap d q) *ᵥ ⇑(phi d q (k + 1) p)) f = _
  rw [multisliceLap_mulVec]
  let F : Fin (d * q + 1) → Fin (d * q + 1) → ℝ :=
    fun u v => (phi d q (k + 1) p) f - (phi d q (k + 1) p) (multisliceSwap d q u v f)
  have hF_symm : ∀ u v, F u v = F v u := by
    intro u v
    simp only [F, multisliceSwap_comm]
  have hsplit4 :
      (∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1), F u v) =
        (∑ u ∈ p.1.1, ∑ v ∈ p.1.1, F u v) +
        (∑ u ∈ p.1.1, ∑ v ∈ p.1.1ᶜ, F u v) +
        (∑ u ∈ p.1.1ᶜ, ∑ v ∈ p.1.1, F u v) +
        (∑ u ∈ p.1.1ᶜ, ∑ v ∈ p.1.1ᶜ, F u v) := by
    have h1 : (∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1), F u v) =
        (∑ u ∈ p.1.1, ∑ v : Fin (d * q + 1), F u v) +
        (∑ u ∈ p.1.1ᶜ, ∑ v : Fin (d * q + 1), F u v) :=
      (Finset.sum_add_sum_compl p.1.1 _).symm
    rw [h1]
    have h2 : ∀ u, (∑ v : Fin (d * q + 1), F u v) =
        (∑ v ∈ p.1.1, F u v) + (∑ v ∈ p.1.1ᶜ, F u v) := fun u =>
      (Finset.sum_add_sum_compl p.1.1 _).symm
    simp_rw [h2, Finset.sum_add_distrib]
    ring
  have hcc : (∑ u ∈ p.1.1ᶜ, ∑ v ∈ p.1.1ᶜ, F u v) = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    simp only [F]
    rw [phi_multisliceSwap_of_not_mem d q (k + 1) u v p
      (Finset.mem_compl.mp hu) (Finset.mem_compl.mp hv) f, sub_self]
  have hcross_eq :
      (∑ u ∈ p.1.1ᶜ, ∑ v ∈ p.1.1, F u v) = ∑ u ∈ p.1.1, ∑ v ∈ p.1.1ᶜ, F u v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hF_symm v u
  have hII :
      (∑ u ∈ p.1.1, ∑ v ∈ p.1.1, F u v) =
        ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
          ((phi d q (k + 1) p) f - (phi d q (k + 1) (swapIdxAll d q (k + 1) u v p)) f) := by
    symm
    rw [← Finset.sum_add_sum_compl p.1.1]
    have hcompl_u : (∑ u ∈ p.1.1ᶜ, ∑ v : Fin (d * q + 1),
        ((phi d q (k + 1) p) f - (phi d q (k + 1) (swapIdxAll d q (k + 1) u v p)) f)) = 0 := by
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => ?_
      have hu_not : ¬(u ∈ p.1.1 ∧ v ∈ p.1.1) := fun h => (Finset.mem_compl.mp hu) h.1
      simp [swapIdxAll, hu_not]
    rw [hcompl_u, add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_add_sum_compl p.1.1]
    have hcompl_v : (∑ v ∈ p.1.1ᶜ,
        ((phi d q (k + 1) p) f - (phi d q (k + 1) (swapIdxAll d q (k + 1) u v p)) f)) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hv_not : ¬(u ∈ p.1.1 ∧ v ∈ p.1.1) := fun h => (Finset.mem_compl.mp hv) h.2
      simp [swapIdxAll, hv_not]
    rw [hcompl_v, add_zero]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [F]
    rw [phi_multisliceSwap_eq_swapIdxAll d q (k + 1) u v p hu hv f]
  have hcross_val :
      (∑ u ∈ p.1.1, ∑ v ∈ p.1.1ᶜ, F u v) =
        (((k + 1 : ℕ) : ℝ) * ((d * q + 1 - (k + 1) + 1 : ℕ) : ℝ)) * (phi d q (k + 1) p) f +
          w f := by
    have h1 : (∑ u ∈ p.1.1, ∑ v ∈ p.1.1ᶜ, F u v) =
        ∑ u ∈ p.1.1.attach, ∑ v ∈ p.1.1ᶜ, F u.1 v := by
      rw [← Finset.sum_attach (s := p.1.1) (f := fun u => ∑ v ∈ p.1.1ᶜ, F u v)]
    rw [h1]
    have h2 : ∀ u ∈ p.1.1.attach,
        (∑ v ∈ p.1.1ᶜ, F u.1 v) =
          ((d * q + 1 - (k + 1) + 1 : ℕ) : ℝ) * (phi d q (k + 1) p) f +
          coeff u.1 u.2 * (phi d q k (eraseIdx d q k p u.1 u.2)) f := fun u _ =>
      cross_sum_formula d q k p u.1 u.2 f
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach,
      p.2.1, nsmul_eq_mul, ← mul_assoc]
    congr 1
    simp only [w, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * (∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1), F u v) = _
  rw [hsplit4, hcc, hcross_eq, hII, hcross_val]
  simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

private lemma lap_mapsTo_W (d q : ℕ) :
    ∀ k : ℕ, ∀ w ∈ W d q k, (multisliceLap d q).toEuclideanLin w ∈ W d q k
  | 0 => by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨p, rfl⟩
      rw [phi_zero_lap]
      exact Submodule.zero_mem _
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ a hx
  | k + 1 => by
    have ih := lap_mapsTo_W d q k
    intro w hw
    rcases Submodule.mem_sup.mp hw with ⟨w1, hw1, w2, hw2, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (ih w1 hw1)) ?_
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw2
    · rintro _ ⟨p, rfl⟩
      rcases lap_phi_succ_eq d q k p with ⟨wl, hwl, heq⟩
      rw [heq]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.mem_sup_left hwl)
      · exact Submodule.smul_mem _ _ (phi_mem_W d q (k + 1) p)
      · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ =>
          Submodule.sum_mem _ fun v _ => Submodule.sub_mem _ ?_ ?_)
        · exact phi_mem_W d q (k + 1) p
        · exact phi_mem_W d q (k + 1) (swapIdxAll d q (k + 1) u v p)
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ a hx

private lemma lap_isSymmetric (d q : ℕ) :
    (multisliceLap d q).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (multisliceLap_isHermitian d q)

private lemma lap_mapsTo_V (d q : ℕ) (k : ℕ) :
    ∀ v ∈ V d q k, (multisliceLap d q).toEuclideanLin v ∈ V d q k := by
  cases k with
  | zero => exact lap_mapsTo_W d q 0
  | succ k =>
    intro v hv
    refine ⟨lap_mapsTo_W d q (k + 1) v hv.1, ?_⟩
    intro w hw
    rw [← lap_isSymmetric d q]
    exact hv.2 _ (lap_mapsTo_W d q k w hw)

private lemma starProjection_V_comm_lap (d q k : ℕ)
    {w : EuclideanSpace ℝ (Coloring d q)} (hw : w ∈ W d q (k + 1)) :
    (multisliceLap d q).toEuclideanLin ((V d q (k + 1)).starProjection w) =
      (V d q (k + 1)).starProjection ((multisliceLap d q).toEuclideanLin w) := by
  let u2 : EuclideanSpace ℝ (Coloring d q) := (W d q k).starProjection w
  let u1 : EuclideanSpace ℝ (Coloring d q) := w - u2
  have hu2_W : u2 ∈ W d q k := Submodule.starProjection_apply_mem _ _
  have hu1_V : u1 ∈ V d q (k + 1) :=
    ⟨Submodule.sub_mem _ hw (W_mono d q (Nat.le_succ k) hu2_W),
      Submodule.sub_starProjection_mem_orthogonal w⟩
  have hu2_orth : u2 ∈ (V d q (k + 1))ᗮ := by
    intro v hv
    exact inner_eq_zero_symm.mp (hv.2 u2 hu2_W)
  have hproj_w : (V d q (k + 1)).starProjection w = u1 :=
    Submodule.eq_starProjection_of_mem_orthogonal' hu1_V hu2_orth (by simp [u1])
  have hLu1_V : (multisliceLap d q).toEuclideanLin u1 ∈ V d q (k + 1) :=
    lap_mapsTo_V d q (k + 1) u1 hu1_V
  have hLu2_orth : (multisliceLap d q).toEuclideanLin u2 ∈ (V d q (k + 1))ᗮ := by
    intro v hv
    exact inner_eq_zero_symm.mp (hv.2 _ (lap_mapsTo_W d q k u2 hu2_W))
  have hLw : (multisliceLap d q).toEuclideanLin w =
      (multisliceLap d q).toEuclideanLin u1 + (multisliceLap d q).toEuclideanLin u2 := by
    rw [← map_add]
    congr 1
    simp [u1]
  rw [hproj_w]
  exact (Submodule.eq_starProjection_of_mem_orthogonal' hLu1_V hLu2_orth hLw).symm

private noncomputable def piMap (d q k : ℕ) :
    EuclideanSpace ℝ (JuntaIdx d q k) →ₗ[ℝ] EuclideanSpace ℝ (Coloring d q) where
  toFun x := ∑ p : JuntaIdx d q k, x p • (V d q k).starProjection (phi d q k p)
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private lemma range_piMap (d q k : ℕ) : LinearMap.range (piMap d q k) = V d q k := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
  · intro v hv
    have hv_span : v ∈ Submodule.span ℝ (Set.range fun p : JuntaIdx d q k =>
        (V d q k).starProjection (phi d q k p)) := by
      cases k with
      | zero =>
        have hproj : ∀ u ∈ W d q 0, (V d q 0).starProjection u = u := fun u hu =>
          Submodule.starProjection_eq_self_iff.mpr hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨p, rfl⟩
          rw [← hproj _ (phi_mem_W d q 0 p)]
          exact Submodule.subset_span ⟨p, rfl⟩
        · exact Submodule.zero_mem _
        · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
        · intro a x _ hx; exact Submodule.smul_mem _ a hx
      | succ k =>
        rcases Submodule.mem_sup.mp hv.1 with ⟨w1, hw1, w2, hw2, hw_eq⟩
        have h1 : (V d q (k + 1)).starProjection w1 = 0 := by
          refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) ?_
          rw [sub_zero]
          intro u hu
          exact inner_eq_zero_symm.mp (hu.2 w1 hw1)
        have hv_eq : v = (V d q (k + 1)).starProjection w2 := by
          have := Submodule.starProjection_eq_self_iff.mpr hv
          rw [← this, ← hw_eq, map_add, h1, zero_add]
        rw [hv_eq]
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw2
        · rintro _ ⟨p, rfl⟩
          exact Submodule.subset_span ⟨p, rfl⟩
        · simp
        · intro x y _ _ hx hy
          rw [map_add]
          exact Submodule.add_mem _ hx hy
        · intro a x _ hx
          rw [map_smul]
          exact Submodule.smul_mem _ a hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_span
    · rintro _ ⟨p, rfl⟩
      refine ⟨EuclideanSpace.single p (1 : ℝ), ?_⟩
      simp [piMap, PiLp.single_apply]
    · exact ⟨0, map_zero _⟩
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, map_add _ _ _⟩
    · rintro a _ _ ⟨x, rfl⟩
      exact ⟨a • x, map_smul _ _ _⟩

private lemma finrank_V_le (d q k : ℕ) :
    Module.finrank ℝ (V d q k) ≤ (d * q + 1).choose k * d ^ k := by
  rw [← range_piMap d q k]
  calc Module.finrank ℝ (LinearMap.range (piMap d q k))
      ≤ Module.finrank ℝ (EuclideanSpace ℝ (JuntaIdx d q k)) := LinearMap.finrank_range_le _
    _ = Fintype.card (JuntaIdx d q k) := finrank_euclideanSpace
    _ = (d * q + 1).choose k * d ^ k := card_juntaIdx d q k

private noncomputable def BMap (d q k : ℕ) :
    EuclideanSpace ℝ (JuntaIdx d q k) →ₗ[ℝ] EuclideanSpace ℝ (JuntaIdx d q k) where
  toFun x := WithLp.toLp 2 (fun p : JuntaIdx d q k =>
    (1 / 2 : ℝ) * ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
      (x p - x (swapIdxAll d q k u v p)))
  map_add' x y := by
    apply PiLp.ext
    intro p
    simp only [PiLp.add_apply]
    change (1 / 2 : ℝ) * ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
        ((x p + y p) - (x (swapIdxAll d q k u v p) + y (swapIdxAll d q k u v p))) =
      (1 / 2 : ℝ) * (∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
        (x p - x (swapIdxAll d q k u v p))) +
      (1 / 2 : ℝ) * (∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
        (y p - y (swapIdxAll d q k u v p)))
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  map_smul' a x := by
    apply PiLp.ext
    intro p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (1 / 2 : ℝ) * ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
        (a * x p - a * x (swapIdxAll d q k u v p)) =
      a * ((1 / 2 : ℝ) * ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
        (x p - x (swapIdxAll d q k u v p)))
    rw [← mul_assoc, mul_comm a (1 / 2 : ℝ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring

private lemma inner_BMap_nonneg (d q k : ℕ) (x : EuclideanSpace ℝ (JuntaIdx d q k)) :
    0 ≤ ⟪BMap d q k x, x⟫ := by
  rw [PiLp.inner_apply]
  have h1 : (∑ p : JuntaIdx d q k, inner ℝ (BMap d q k x p) (x p)) =
      (1 / 2 : ℝ) * ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
        ∑ p : JuntaIdx d q k, (x p - x (swapIdxAll d q k u v p)) * x p := by
    simp only [BMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, RCLike.inner_apply,
      conj_trivial]
    trans ∑ p : JuntaIdx d q k, (1 / 2 : ℝ) *
        ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
          (x p - x (swapIdxAll d q k u v p)) * x p
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    · rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
  rw [h1]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
  let e : JuntaIdx d q k ≃ JuntaIdx d q k :=
    { toFun := swapIdxAll d q k u v
      invFun := swapIdxAll d q k u v
      left_inv := swapIdxAll_invol d q k u v
      right_inv := swapIdxAll_invol d q k u v }
  have hreidx :
      (∑ p : JuntaIdx d q k, (x p - x (e p)) * x p) =
        ∑ p : JuntaIdx d q k, (x (e p) - x p) * x (e p) := by
    rw [← Equiv.sum_comp e (fun p => (x p - x (e p)) * x p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : e (e p) = p := swapIdxAll_invol d q k u v p
    rw [this]
  have hsq :
      2 * (∑ p : JuntaIdx d q k, (x p - x (e p)) * x p) =
        ∑ p : JuntaIdx d q k, (x p - x (e p)) ^ 2 := by
    have hadd : (∑ p : JuntaIdx d q k, (x p - x (e p)) * x p) +
        (∑ p : JuntaIdx d q k, (x (e p) - x p) * x (e p)) =
        ∑ p : JuntaIdx d q k, (x p - x (e p)) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  have hnn : 0 ≤ ∑ p : JuntaIdx d q k, (x p - x (e p)) ^ 2 :=
    Finset.sum_nonneg fun p _ => sq_nonneg _
  change 0 ≤ ∑ p : JuntaIdx d q k, (x p - x (e p)) * x p
  linarith

private lemma lap_comp_piMap_succ (d q k : ℕ) (x : EuclideanSpace ℝ (JuntaIdx d q (k + 1))) :
    (multisliceLap d q).toEuclideanLin (piMap d q (k + 1) x) =
      piMap d q (k + 1)
        ((((k + 1 : ℕ) : ℝ) * ((d * q + 1 - (k + 1) + 1 : ℕ) : ℝ)) • x +
          BMap d q (k + 1) x) := by
  let c : ℝ := ((k + 1 : ℕ) : ℝ) * ((d * q + 1 - (k + 1) + 1 : ℕ) : ℝ)
  let g : JuntaIdx d q (k + 1) → EuclideanSpace ℝ (Coloring d q) :=
    fun p => (V d q (k + 1)).starProjection (phi d q (k + 1) p)
  have h_on_p : ∀ p : JuntaIdx d q (k + 1),
      (multisliceLap d q).toEuclideanLin (g p) =
        c • g p +
        (1 / 2 : ℝ) • ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
          (g p - g (swapIdxAll d q (k + 1) u v p)) := by
    intro p
    change (multisliceLap d q).toEuclideanLin ((V d q (k + 1)).starProjection (phi d q (k + 1) p)) = _
    rw [starProjection_V_comm_lap d q k (phi_mem_W d q (k + 1) p)]
    rcases lap_phi_succ_eq d q k p with ⟨w, hw, heq⟩
    rw [heq]
    have hproj_w : (V d q (k + 1)).starProjection w = 0 := by
      refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) ?_
      rw [sub_zero]
      intro v hv
      exact inner_eq_zero_symm.mp (hv.2 w hw)
    simp only [map_add, map_smul, map_sum, map_sub, hproj_w, add_zero, c, g]
  have hL : (multisliceLap d q).toEuclideanLin (piMap d q (k + 1) x) =
      c • piMap d q (k + 1) x +
      (1 / 2 : ℝ) • ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
        ∑ p : JuntaIdx d q (k + 1), x p • (g p - g (swapIdxAll d q (k + 1) u v p)) := by
    have hpi : piMap d q (k + 1) x = ∑ p : JuntaIdx d q (k + 1), x p • g p := rfl
    rw [hpi, map_sum]
    simp_rw [map_smul, h_on_p, smul_add, Finset.sum_add_distrib]
    apply congrArg₂ HAdd.hAdd
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => smul_comm _ _ _
    · rw [Finset.smul_sum]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.sum_congr rfl fun p _ => smul_comm _ _ _
  have hB : piMap d q (k + 1) (BMap d q (k + 1) x) =
      (1 / 2 : ℝ) • ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
        ∑ p : JuntaIdx d q (k + 1), x p • (g p - g (swapIdxAll d q (k + 1) u v p)) := by
    have hstep1 :
        (∑ p : JuntaIdx d q (k + 1),
          ((1 / 2 : ℝ) * ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
            (x p - x (swapIdxAll d q (k + 1) u v p))) • g p) =
        (1 / 2 : ℝ) • ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
          ∑ p : JuntaIdx d q (k + 1), (x p - x (swapIdxAll d q (k + 1) u v p)) • g p := by
      calc (∑ p : JuntaIdx d q (k + 1),
            ((1 / 2 : ℝ) * ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
              (x p - x (swapIdxAll d q (k + 1) u v p))) • g p)
          = ∑ p : JuntaIdx d q (k + 1), (1 / 2 : ℝ) •
              ((∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
                (x p - x (swapIdxAll d q (k + 1) u v p))) • g p) := by
            refine Finset.sum_congr rfl fun p _ => mul_smul _ _ _
        _ = (1 / 2 : ℝ) • ∑ p : JuntaIdx d q (k + 1),
              ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
                (x p - x (swapIdxAll d q (k + 1) u v p)) • g p := by
            rw [← Finset.smul_sum]
            apply congr_arg ((1 / 2 : ℝ) • ·)
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_smul
        _ = (1 / 2 : ℝ) • ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
              ∑ p : JuntaIdx d q (k + 1), (x p - x (swapIdxAll d q (k + 1) u v p)) • g p := by
            apply congr_arg ((1 / 2 : ℝ) • ·)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    have hB_def : piMap d q (k + 1) (BMap d q (k + 1) x) =
        ∑ p : JuntaIdx d q (k + 1),
          ((1 / 2 : ℝ) * ∑ u : Fin (d * q + 1), ∑ v : Fin (d * q + 1),
            (x p - x (swapIdxAll d q (k + 1) u v p))) • g p := rfl
    rw [hB_def, hstep1]
    apply congr_arg ((1 / 2 : ℝ) • ·)
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hsub1 : (∑ p : JuntaIdx d q (k + 1), (x p - x (swapIdxAll d q (k + 1) u v p)) • g p) =
        (∑ p : JuntaIdx d q (k + 1), x p • g p) -
          ∑ p : JuntaIdx d q (k + 1), x (swapIdxAll d q (k + 1) u v p) • g p := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => sub_smul _ _ _
    have hsub2 : (∑ p : JuntaIdx d q (k + 1), x p • (g p - g (swapIdxAll d q (k + 1) u v p))) =
        (∑ p : JuntaIdx d q (k + 1), x p • g p) -
          ∑ p : JuntaIdx d q (k + 1), x p • g (swapIdxAll d q (k + 1) u v p) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => smul_sub _ _ _
    rw [hsub1, hsub2]
    apply congr_arg ((∑ p : JuntaIdx d q (k + 1), x p • g p) - ·)
    let e : JuntaIdx d q (k + 1) ≃ JuntaIdx d q (k + 1) :=
      { toFun := swapIdxAll d q (k + 1) u v
        invFun := swapIdxAll d q (k + 1) u v
        left_inv := swapIdxAll_invol d q (k + 1) u v
        right_inv := swapIdxAll_invol d q (k + 1) u v }
    change (∑ p : JuntaIdx d q (k + 1), x (e p) • g p) =
      ∑ p : JuntaIdx d q (k + 1), x p • g (e p)
    rw [← Equiv.sum_comp e (fun p => x p • g (e p))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : e (e p) = p := swapIdxAll_invol d q (k + 1) u v p
    rw [this]
  rw [map_add, map_smul, hL, hB]

private lemma eigenvalue_V_ge (d q k : ℕ)
    {v : EuclideanSpace ℝ (Coloring d q)} (hv : v ∈ V d q k) (hv0 : v ≠ 0) {μ : ℝ}
    (heig : (multisliceLap d q).toEuclideanLin v = μ • v) :
    (k : ℝ) * ((d * q + 1 - k + 1 : ℕ) : ℝ) ≤ μ := by
  cases k with
  | zero =>
    have hLv : (multisliceLap d q).toEuclideanLin v = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨p, rfl⟩; exact phi_zero_lap d q p
      · exact map_zero _
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro a x _ hx; rw [map_smul, hx, smul_zero]
    rw [hLv] at heig
    have hμ : μ = 0 := by
      by_contra hne
      exact hv0 ((smul_eq_zero.mp heig.symm).resolve_left hne)
    simp [hμ]
  | succ k =>
    let y : EuclideanSpace ℝ (JuntaIdx d q (k + 1)) := (piMap d q (k + 1)).adjoint v
    have hy0 : y ≠ 0 := by
      intro hy
      have hv_range : v ∈ LinearMap.range (piMap d q (k + 1)) := by
        rw [range_piMap]; exact hv
      rcases hv_range with ⟨x, rfl⟩
      have hinner : ⟪piMap d q (k + 1) x, piMap d q (k + 1) x⟫ = 0 := by
        rw [← LinearMap.adjoint_inner_right]
        change ⟪x, y⟫ = 0
        rw [hy, inner_zero_right]
      exact hv0 (inner_self_eq_zero.mp hinner)
    have hyy_pos : 0 < ⟪y, y⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hy0)
    let c : ℝ := ((k + 1 : ℕ) : ℝ) * ((d * q + 1 - (k + 1) + 1 : ℕ) : ℝ)
    have hkey : μ * ⟪y, y⟫ = c * ⟪y, y⟫ + ⟪BMap d q (k + 1) y, y⟫ := by
      have h1 : ⟪piMap d q (k + 1) y, v⟫ = ⟪y, y⟫ := by
        rw [← LinearMap.adjoint_inner_right]
      calc μ * ⟪y, y⟫
          = μ * ⟪piMap d q (k + 1) y, v⟫ := by rw [h1]
        _ = ⟪piMap d q (k + 1) y, μ • v⟫ := by rw [inner_smul_right]
        _ = ⟪piMap d q (k + 1) y, (multisliceLap d q).toEuclideanLin v⟫ := by rw [heig]
        _ = ⟪(multisliceLap d q).toEuclideanLin (piMap d q (k + 1) y), v⟫ := by
          rw [lap_isSymmetric d q]
        _ = ⟪piMap d q (k + 1) (c • y + BMap d q (k + 1) y), v⟫ := by
          rw [lap_comp_piMap_succ]
        _ = ⟪c • y + BMap d q (k + 1) y, y⟫ := by
          rw [← LinearMap.adjoint_inner_right]
        _ = c * ⟪y, y⟫ + ⟪BMap d q (k + 1) y, y⟫ := by
          rw [inner_add_left, inner_smul_left]
          simp
    have hBnn : 0 ≤ ⟪BMap d q (k + 1) y, y⟫ := inner_BMap_nonneg d q (k + 1) y
    have hmul : c * ⟪y, y⟫ ≤ μ * ⟪y, y⟫ := by linarith
    exact le_of_mul_le_mul_right hmul hyy_pos

end JuntaFiltration

theorem multislice_trace_exp_nonneg (d q : ℕ) (s : ℝ) :
    0 ≤ Matrix.trace (OMA_1912_06771.matExp (-s • OMA_1912_06771.multisliceLap d q)) := by
  have hH : (-s • multisliceLap d q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      (multisliceLap_isHermitian d q).eq]
  exact trace_matExp_nonneg_of_isHermitian hH

theorem multislice_trace_exp_le (d q : ℕ) (hd : 2 ≤ d) (hq : 1 ≤ q) (s : ℝ) (hs : 0 ≤ s) :
    Matrix.trace (OMA_1912_06771.matExp (-s • OMA_1912_06771.multisliceLap d q)) ≤
      1 + ∑ k ∈ Finset.Icc 1 (d * q + 1 - q),
        ((Nat.choose (d * q + 1) k : ℝ) * (d : ℝ) ^ k) *
          Real.exp (-s * (k : ℝ) * ((d * q + 1 - k + 1 : ℕ) : ℝ)) := by
  let M : ℕ := d * q + 1 - q
  have hM_pos : 1 ≤ M := by
    have : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd
    omega
  let L_op := (multisliceLap d q).toEuclideanLin
  have hsymm : L_op.IsSymmetric := lap_isSymmetric d q
  let Lk : ∀ k : Fin (M + 1), Module.End ℝ (V d q k.1) :=
    fun k => L_op.restrict (lap_mapsTo_V d q k.1)
  have hLk_symm : ∀ k : Fin (M + 1), (Lk k).IsSymmetric := by
    intro k x y
    exact hsymm x.1 y.1
  let bk : ∀ k : Fin (M + 1), OrthonormalBasis (Fin (Module.finrank ℝ (V d q k.1))) ℝ (V d q k.1) :=
    fun k => (hLk_symm k).eigenvectorBasis rfl
  let μk : ∀ k : Fin (M + 1), Fin (Module.finrank ℝ (V d q k.1)) → ℝ :=
    fun k => (hLk_symm k).eigenvalues rfl
  let ι := Σ k : Fin (M + 1), Fin (Module.finrank ℝ (V d q k.1))
  let vec : ι → EuclideanSpace ℝ (Coloring d q) := fun idx => (bk idx.1 idx.2 : _)
  have hon : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]
    rintro ⟨k1, j1⟩ ⟨k2, j2⟩
    by_cases hk : k1 = k2
    · subst hk
      have hinner : ⟪vec ⟨k1, j1⟩, vec ⟨k1, j2⟩⟫ = ⟪bk k1 j1, bk k1 j2⟫ := rfl
      rw [hinner, (bk k1).inner_eq_ite]
      by_cases hj : j1 = j2
      · subst hj; simp
      · have hne : (⟨k1, j1⟩ : ι) ≠ ⟨k1, j2⟩ := fun h => hj (eq_of_heq (Sigma.mk.inj h).2)
        simp [hj, hne]
    · have hne : (⟨k1, j1⟩ : ι) ≠ ⟨k2, j2⟩ := fun h => hk (Sigma.mk.inj h).1
      rw [if_neg hne]
      exact V_orth d q (fun h => hk (Fin.ext h)) (bk k1 j1).2 (bk k2 j2).2
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range vec) := by
    rw [← W_top d q hd, ← iSup_V_eq_W d q M]
    refine iSup_le fun k => ?_
    intro x hx
    have hrepr : (⟨x, hx⟩ : V d q k.1) = ∑ j, (bk k).repr ⟨x, hx⟩ j • bk k j :=
      ((bk k).sum_repr ⟨x, hx⟩).symm
    have hx_eq : x = ∑ j, (bk k).repr ⟨x, hx⟩ j • vec ⟨k, j⟩ := by
      have := congr_arg Subtype.val hrepr
      simpa [vec] using this
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, j⟩, rfl⟩)
  let B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Coloring d q)) :=
    OrthonormalBasis.mk hon hsp
  have hEig : ∀ idx : ι,
      (-s • multisliceLap d q).toEuclideanLin (B idx) = (-s * μk idx.1 idx.2) • B idx := by
    rintro ⟨k, j⟩
    have hB : B ⟨k, j⟩ = vec ⟨k, j⟩ := by simp [B]
    rw [hB]
    have hL_eig : L_op (vec ⟨k, j⟩) = μk k j • vec ⟨k, j⟩ := by
      have h1 := (hLk_symm k).apply_eigenvectorBasis rfl j
      exact congr_arg Subtype.val h1
    have hsmul : (-s • multisliceLap d q).toEuclideanLin (vec ⟨k, j⟩) =
        (-s) • L_op (vec ⟨k, j⟩) := by
      apply WithLp.ofLp_injective
      simp [L_op, Matrix.toLpLin_apply]
    rw [hsmul, hL_eig, smul_smul]
  rw [trace_matExp_eq_sum_of_eigenbasis (-s • multisliceLap d q) B
    (fun idx => -s * μk idx.1 idx.2) hEig]
  rw [Fintype.sum_sigma]
  have hbound_k : ∀ k : Fin (M + 1),
      (∑ j : Fin (Module.finrank ℝ (V d q k.1)), Real.exp (-s * μk k j)) ≤
        (Module.finrank ℝ (V d q k.1) : ℝ) *
          Real.exp (-s * (k.1 : ℝ) * ((d * q + 1 - k.1 + 1 : ℕ) : ℝ)) := by
    intro k
    have hle : ∀ j : Fin (Module.finrank ℝ (V d q k.1)),
        Real.exp (-s * μk k j) ≤
          Real.exp (-s * (k.1 : ℝ) * ((d * q + 1 - k.1 + 1 : ℕ) : ℝ)) := by
      intro j
      refine Real.exp_le_exp.mpr ?_
      have hv_ne : vec ⟨k, j⟩ ≠ 0 := by
        intro h0
        have h1 : ‖vec ⟨k, j⟩‖ = 1 := hon.1 ⟨k, j⟩
        rw [h0, norm_zero] at h1
        norm_num at h1
      have hL_eig : L_op (vec ⟨k, j⟩) = μk k j • vec ⟨k, j⟩ := by
        have h1 := (hLk_symm k).apply_eigenvectorBasis rfl j
        exact congr_arg Subtype.val h1
      have hμ_ge := eigenvalue_V_ge d q k.1 (bk k j).2 hv_ne hL_eig
      have hmul : s * ((k.1 : ℝ) * ((d * q + 1 - k.1 + 1 : ℕ) : ℝ)) ≤ s * μk k j :=
        mul_le_mul_of_nonneg_left hμ_ge hs
      linarith
    calc (∑ j : Fin (Module.finrank ℝ (V d q k.1)), Real.exp (-s * μk k j))
        ≤ ∑ _j : Fin (Module.finrank ℝ (V d q k.1)),
            Real.exp (-s * (k.1 : ℝ) * ((d * q + 1 - k.1 + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j _ => hle j
      _ = (Module.finrank ℝ (V d q k.1) : ℝ) *
            Real.exp (-s * (k.1 : ℝ) * ((d * q + 1 - k.1 + 1 : ℕ) : ℝ)) := by
          simp
  calc (∑ k : Fin (M + 1), ∑ j : Fin (Module.finrank ℝ (V d q k.1)),
          Real.exp (-s * μk k j))
      ≤ ∑ k : Fin (M + 1), (Module.finrank ℝ (V d q k.1) : ℝ) *
          Real.exp (-s * (k.1 : ℝ) * ((d * q + 1 - k.1 + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ => hbound_k k
    _ = ∑ k ∈ Finset.range (M + 1), (Module.finrank ℝ (V d q k) : ℝ) *
          Real.exp (-s * (k : ℝ) * ((d * q + 1 - k + 1 : ℕ) : ℝ)) := by
        exact Fin.sum_univ_eq_sum_range
          (fun k => (Module.finrank ℝ (V d q k) : ℝ) *
            Real.exp (-s * (k : ℝ) * ((d * q + 1 - k + 1 : ℕ) : ℝ))) (M + 1)
    _ = (Module.finrank ℝ (V d q 0) : ℝ) * Real.exp 0 +
        ∑ k ∈ Finset.Icc 1 M, (Module.finrank ℝ (V d q k) : ℝ) *
          Real.exp (-s * (k : ℝ) * ((d * q + 1 - k + 1 : ℕ) : ℝ)) := by
        have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hrange, Finset.sum_insert (by simp)]
        simp
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 M,
          ((Nat.choose (d * q + 1) k : ℝ) * (d : ℝ) ^ k) *
            Real.exp (-s * (k : ℝ) * ((d * q + 1 - k + 1 : ℕ) : ℝ)) := by
        refine add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
        · rw [Real.exp_zero, mul_one]
          have h0 := finrank_V_le d q 0
          simp only [Nat.choose_zero_right, pow_zero, mul_one] at h0
          exact_mod_cast h0
        · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          exact_mod_cast finrank_V_le d q k

/-!
Part B: Asymptotic Upper Bound on Total Variation Mixing Time
-/

section UpperBoundHelpers

private lemma pow_le_nodeCount (d h : ℕ) : d ^ h ≤ nodeCount d h := by
  unfold nodeCount
  exact Finset.single_le_sum (f := fun i => d ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self h))

private lemma pow_mul_nodeCount_le (d a b : ℕ) :
    d ^ b * nodeCount d a ≤ nodeCount d (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, nodeCount_succ_eq, pow_succ']
    nlinarith

private lemma nodeCount_succ_le (d j : ℕ) :
    nodeCount d (j + 1) ≤ (d + 1) * nodeCount d j := by
  rw [nodeCount_succ_eq]
  have hpos := nodeCount_pos d j
  nlinarith

private lemma nodeCount_le_of_le (d : ℕ) {a b : ℕ} (hab : a ≤ b) :
    nodeCount d a ≤ nodeCount d b := by
  unfold nodeCount
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))

private lemma sum_pow_range_le_nodeCount (d h : ℕ) :
    ∑ r ∈ Finset.range h, d ^ r ≤ nodeCount d h := by
  unfold nodeCount
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ h))

private lemma nodeCount_sub_eq (d h r : ℕ) (hr : r < h) :
    d * nodeCount d (h - 1 - r) + 1 = nodeCount d (h - r) := by
  have h1 : h - 1 - r + 1 = h - r := by omega
  rw [← h1, nodeCount_succ_eq]

private lemma sq_le_two_pow {h : ℕ} (hh : 4 ≤ h) : h ^ 2 ≤ 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    nlinarith

private lemma tendsto_nodeCount_atTop {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun h : ℕ => (nodeCount d h : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun h => ?_) tendsto_natCast_atTop_atTop
  have h1 : h ≤ 2 ^ h := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : 2 ^ h ≤ d ^ h := Nat.pow_le_pow_left hd h
  have h3 : d ^ h ≤ nodeCount d h := pow_le_nodeCount d h
  exact_mod_cast h1.trans (h2.trans h3)

private lemma tendsto_div_nodeCount_zero {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun h : ℕ => (h : ℝ) / (nodeCount d h : ℝ)) Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun h : ℕ => (h : ℝ)⁻¹) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with h hh
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : h ^ 2 ≤ nodeCount d h :=
      (sq_le_two_pow hh).trans ((Nat.pow_le_pow_left hd h).trans (pow_le_nodeCount d h))
    have hsqR : ((h : ℝ) ^ 2) ≤ (nodeCount d h : ℝ) := by exact_mod_cast hsq
    have hpos : (0 : ℝ) < (h : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (nodeCount d h : ℝ) := by exact_mod_cast nodeCount_pos d h
    rw [div_le_iff₀ hn_pos, inv_mul_eq_div, le_div_iff₀ hpos]
    nlinarith
  · exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
    rwa [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at this
  have h3 : (Real.exp x - 1) * (1 - x) ≤ x := by nlinarith
  have h4 : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr (Real.one_le_exp hx0)
  have h5 : (Real.exp x - 1) * (1 / 2) ≤ (Real.exp x - 1) * (1 - x) :=
    mul_le_mul_of_nonneg_left (by linarith) h4
  linarith

private lemma mul_exp_neg_le_two_div {x : ℝ} (hx : 0 < x) :
    x * Real.exp (-x) ≤ 2 / x := by
  have hsum : ∑ i ∈ Finset.range 3, x ^ i / (i.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg (le_of_lt hx) 3
  have h3 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    simpa [Finset.sum_range_succ, Nat.factorial] using hsum
  have hsq : x ^ 2 / 2 ≤ Real.exp x := by linarith
  have hmul : (x ^ 2 / 2) * Real.exp (-x) ≤ 1 := by
    calc (x ^ 2 / 2) * Real.exp (-x)
        ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_div_iff₀ hx]
  nlinarith

private lemma choose_le_pow_div_factorial (m k : ℕ) :
    (Nat.choose m k : ℝ) ≤ (m : ℝ) ^ k / (k.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hfac_pos]
  have h1 : k.factorial * m.choose k ≤ m ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m k
  have h2 : ((k.factorial * m.choose k : ℕ) : ℝ) ≤ ((m ^ k : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  linarith

private lemma sum_pow_div_factorial_Icc_le {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, a ^ k / (k.factorial : ℝ) ≤ Real.exp a - 1 := by
  have hsum := Real.sum_le_exp_of_nonneg ha (N + 1)
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)] at hsum
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
  linarith

private lemma kronCoeff_nonneg (d h r : ℕ) : 0 ≤ kronCoeff d h r := by
  unfold kronCoeff
  split_ifs <;> positivity

private lemma gamma_lower_zero {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) {δ' θ : ℝ} (hδ' : 0 < δ')
    (hθ : (1 + δ') * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1) ≤ θ) :
    (1 + δ') * Real.log (nodeCount d h : ℝ) ≤
      θ * kronCoeff d h 0 * (nodeCount d h : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (nodeCount d h : ℝ) := by exact_mod_cast two_le_nodeCount hd hh
  have hn_pos : (0 : ℝ) < (nodeCount d h : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (nodeCount d h : ℝ) := Real.log_pos (by linarith)
  have hS_pos : (0 : ℝ) < (S_sum d h : ℝ) := by exact_mod_cast S_sum_pos d h hh
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hS_lt : ((d : ℝ) - 1) * (S_sum d h : ℝ) < (nodeCount d h : ℝ) := S_sum_lt_div d h hd
  have hkron : kronCoeff d h 0 * (nodeCount d h : ℝ) = 1 / (S_sum d h : ℝ) := by
    unfold kronCoeff
    simp only [↓reduceIte]
    field_simp [ne_of_gt hn_pos, ne_of_gt hS_pos]
  have hinv : ((d : ℝ) - 1) / (nodeCount d h : ℝ) ≤ 1 / (S_sum d h : ℝ) := by
    rw [div_le_div_iff₀ hn_pos hS_pos]
    linarith
  have hθ_nn : 0 ≤ (1 + δ') * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1) :=
    by positivity
  calc (1 + δ') * Real.log (nodeCount d h : ℝ)
      = ((1 + δ') * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1)) *
          (((d : ℝ) - 1) / (nodeCount d h : ℝ)) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hd1]
    _ ≤ θ * (1 / (S_sum d h : ℝ)) :=
        mul_le_mul hθ hinv (by positivity) (hθ_nn.trans hθ)
    _ = θ * (kronCoeff d h 0 * (nodeCount d h : ℝ)) := by rw [hkron]
    _ = θ * kronCoeff d h 0 * (nodeCount d h : ℝ) := by ring

private lemma gamma_lower_pos {d h r : ℕ} (hd : 2 ≤ d) (hr0 : 1 ≤ r) (hrh : r < h)
    {δ' θ : ℝ} (hδ' : 0 < δ')
    (hθ : (1 + δ') * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1) ≤ θ) :
    (1 + δ') * ((d : ℝ) - 1) *
        ((nodeCount d h : ℝ) / (nodeCount d (h - r + 1) : ℝ)) *
        Real.log (nodeCount d h : ℝ) ≤
      θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hn2 : (2 : ℝ) ≤ (nodeCount d h : ℝ) := by
    exact_mod_cast two_le_nodeCount hd (by omega)
  have hlog_pos : 0 < Real.log (nodeCount d h : ℝ) := Real.log_pos (by linarith)
  have hS1_pos : (0 : ℝ) < (S_sum d (h - r) : ℝ) := by
    exact_mod_cast S_sum_pos d (h - r) (by omega)
  have hS2_pos : (0 : ℝ) < (S_sum d (h - r + 1) : ℝ) := by
    exact_mod_cast S_sum_pos d (h - r + 1) (by omega)
  have hm_pos : (0 : ℝ) < (nodeCount d (h - r) : ℝ) := by
    exact_mod_cast nodeCount_pos d (h - r)
  have hm1_pos : (0 : ℝ) < (nodeCount d (h - r + 1) : ℝ) := by
    exact_mod_cast nodeCount_pos d (h - r + 1)
  have hS1_lt : ((d : ℝ) - 1) * (S_sum d (h - r) : ℝ) < (nodeCount d (h - r) : ℝ) :=
    S_sum_lt_div d (h - r) hd
  have hS2_lt : ((d : ℝ) - 1) * (S_sum d (h - r + 1) : ℝ) < (nodeCount d (h - r + 1) : ℝ) :=
    S_sum_lt_div d (h - r + 1) hd
  have hprod_lt :
      ((d : ℝ) - 1) ^ 2 * ((S_sum d (h - r) : ℝ) * (S_sum d (h - r + 1) : ℝ)) <
        (nodeCount d (h - r) : ℝ) * (nodeCount d (h - r + 1) : ℝ) := by
    have hmul := mul_lt_mul'' hS1_lt hS2_lt (by positivity) (by positivity)
    linarith [show (((d : ℝ) - 1) * (S_sum d (h - r) : ℝ)) *
      (((d : ℝ) - 1) * (S_sum d (h - r + 1) : ℝ)) =
      ((d : ℝ) - 1) ^ 2 * ((S_sum d (h - r) : ℝ) * (S_sum d (h - r + 1) : ℝ)) by ring]
  have hkron_ge :
      ((d : ℝ) - 1) ^ 2 / (nodeCount d (h - r + 1) : ℝ) ≤
        kronCoeff d h r * (nodeCount d (h - r) : ℝ) := by
    unfold kronCoeff
    have hr_ne : r ≠ 0 := by omega
    simp only [hr_ne, ↓reduceIte]
    rw [one_div_mul_eq_div, div_le_div_iff₀ hm1_pos (mul_pos hS1_pos hS2_pos)]
    linarith
  have hθ_nn : 0 ≤ (1 + δ') * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1) :=
    by positivity
  calc (1 + δ') * ((d : ℝ) - 1) *
          ((nodeCount d h : ℝ) / (nodeCount d (h - r + 1) : ℝ)) *
          Real.log (nodeCount d h : ℝ)
      = ((1 + δ') * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1)) *
          (((d : ℝ) - 1) ^ 2 / (nodeCount d (h - r + 1) : ℝ)) := by
        field_simp [ne_of_gt hd1, ne_of_gt hm1_pos]
    _ ≤ θ * (kronCoeff d h r * (nodeCount d (h - r) : ℝ)) :=
        mul_le_mul hθ hkron_ge (by positivity) (hθ_nn.trans hθ)
    _ = θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ) := by ring

private lemma m_mul_gamma_lower {d h r : ℕ} (hd : 2 ≤ d) (hrh : r < h)
    {δ' θ : ℝ} (hδ' : 0 < δ')
    (hθ : (1 + δ') * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1) ≤ θ) :
    ((1 + δ') * ((d : ℝ) - 1) / ((d : ℝ) + 1)) * (nodeCount d h : ℝ) *
        Real.log (nodeCount d h : ℝ) ≤
      (nodeCount d (h - r) : ℝ) * (θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ (nodeCount d h : ℝ) := by
    exact_mod_cast two_le_nodeCount hd (by omega)
  have hlog_pos : 0 < Real.log (nodeCount d h : ℝ) := Real.log_pos (by linarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.sub_zero]
    have h0 := gamma_lower_zero hd (by omega) hδ' hθ
    have hfrac : ((d : ℝ) - 1) / ((d : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hd_pos]
      linarith
    calc ((1 + δ') * ((d : ℝ) - 1) / ((d : ℝ) + 1)) * (nodeCount d h : ℝ) *
            Real.log (nodeCount d h : ℝ)
        = (((d : ℝ) - 1) / ((d : ℝ) + 1)) *
            ((nodeCount d h : ℝ) * ((1 + δ') * Real.log (nodeCount d h : ℝ))) := by ring
      _ ≤ 1 * ((nodeCount d h : ℝ) * ((1 + δ') * Real.log (nodeCount d h : ℝ))) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = (nodeCount d h : ℝ) * ((1 + δ') * Real.log (nodeCount d h : ℝ)) := one_mul _
      _ ≤ (nodeCount d h : ℝ) * (θ * kronCoeff d h 0 * (nodeCount d h : ℝ)) :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
  · have hr1 : 1 ≤ r := by omega
    have hg := gamma_lower_pos hd hr1 hrh hδ' hθ
    have hm_pos : (0 : ℝ) < (nodeCount d (h - r) : ℝ) := by
      exact_mod_cast nodeCount_pos d (h - r)
    have hm1_pos : (0 : ℝ) < (nodeCount d (h - r + 1) : ℝ) := by
      exact_mod_cast nodeCount_pos d (h - r + 1)
    have hstep : (nodeCount d (h - r + 1) : ℝ) ≤ ((d : ℝ) + 1) * (nodeCount d (h - r) : ℝ) := by
      exact_mod_cast nodeCount_succ_le d (h - r)
    have hratio : 1 / ((d : ℝ) + 1) ≤
        (nodeCount d (h - r) : ℝ) / (nodeCount d (h - r + 1) : ℝ) := by
      rw [div_le_div_iff₀ hd_pos hm1_pos]
      linarith
    have hd1_nn : 0 ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    calc ((1 + δ') * ((d : ℝ) - 1) / ((d : ℝ) + 1)) * (nodeCount d h : ℝ) *
            Real.log (nodeCount d h : ℝ)
        = (1 / ((d : ℝ) + 1)) *
            ((1 + δ') * ((d : ℝ) - 1) * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ)) := by
          ring
      _ ≤ ((nodeCount d (h - r) : ℝ) / (nodeCount d (h - r + 1) : ℝ)) *
            ((1 + δ') * ((d : ℝ) - 1) * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (nodeCount d (h - r) : ℝ) *
            ((1 + δ') * ((d : ℝ) - 1) *
              ((nodeCount d h : ℝ) / (nodeCount d (h - r + 1) : ℝ)) *
              Real.log (nodeCount d h : ℝ)) := by ring
      _ ≤ (nodeCount d (h - r) : ℝ) * (θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ)) :=
          mul_le_mul_of_nonneg_left hg (le_of_lt hm_pos)

private lemma gamma_lower_r_cases {d h r : ℕ} (hd : 2 ≤ d) (hrh : r < h)
    {δ' θ : ℝ} (hδ' : 0 < δ')
    (hθ : (1 + δ') * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1) ≤ θ) :
    ((if r < 2 then (1 : ℝ) else 2) * (1 + δ') * Real.log (nodeCount d h : ℝ)) ≤
      θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (nodeCount d h : ℝ) := by
    exact_mod_cast two_le_nodeCount hd (by omega)
  have hlog_pos : 0 < Real.log (nodeCount d h : ℝ) := Real.log_pos (by linarith)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.zero_lt_two, ↓reduceIte, one_mul, Nat.sub_zero]
    exact gamma_lower_zero hd (by omega) hδ' hθ
  · have hr1 : 1 ≤ r := by omega
    have hg := gamma_lower_pos hd hr1 hrh hδ' hθ
    have hm1_pos : (0 : ℝ) < (nodeCount d (h - r + 1) : ℝ) := by
      exact_mod_cast nodeCount_pos d (h - r + 1)
    have hpow_le : d ^ (r - 1) * nodeCount d (h - r + 1) ≤ nodeCount d h := by
      have heq : (h - r + 1) + (r - 1) = h := by omega
      simpa [heq] using pow_mul_nodeCount_le d (h - r + 1) (r - 1)
    have hpow_leR : (d : ℝ) ^ (r - 1) * (nodeCount d (h - r + 1) : ℝ) ≤ (nodeCount d h : ℝ) := by
      exact_mod_cast hpow_le
    have hratio : (d : ℝ) ^ (r - 1) ≤ (nodeCount d h : ℝ) / (nodeCount d (h - r + 1) : ℝ) := by
      rwa [le_div_iff₀ hm1_pos]
    have hmid : (1 + δ') * ((d : ℝ) - 1) * (d : ℝ) ^ (r - 1) * Real.log (nodeCount d h : ℝ) ≤
        θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ) := by
      calc (1 + δ') * ((d : ℝ) - 1) * (d : ℝ) ^ (r - 1) * Real.log (nodeCount d h : ℝ)
          ≤ (1 + δ') * ((d : ℝ) - 1) * ((nodeCount d h : ℝ) / (nodeCount d (h - r + 1) : ℝ)) *
              Real.log (nodeCount d h : ℝ) := by
            have h1 : 0 ≤ (1 + δ') * ((d : ℝ) - 1) := by nlinarith
            have h2 := mul_le_mul_of_nonneg_left hratio h1
            exact mul_le_mul_of_nonneg_right h2 (le_of_lt hlog_pos)
        _ ≤ θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ) := hg
    by_cases hr2 : r < 2
    · rw [if_pos hr2, one_mul]
      have hfactor : (1 : ℝ) ≤ ((d : ℝ) - 1) * (d : ℝ) ^ (r - 1) := by
        have h1 : r - 1 = 0 := by omega
        rw [h1, pow_zero, mul_one]
        linarith
      calc (1 + δ') * Real.log (nodeCount d h : ℝ)
          = 1 * ((1 + δ') * Real.log (nodeCount d h : ℝ)) := (one_mul _).symm
        _ ≤ (((d : ℝ) - 1) * (d : ℝ) ^ (r - 1)) * ((1 + δ') * Real.log (nodeCount d h : ℝ)) :=
            mul_le_mul_of_nonneg_right hfactor (by positivity)
        _ = (1 + δ') * ((d : ℝ) - 1) * (d : ℝ) ^ (r - 1) * Real.log (nodeCount d h : ℝ) := by ring
        _ ≤ θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ) := hmid
    · rw [if_neg hr2]
      have hr2' : 1 ≤ r - 1 := by omega
      have hpow_ge : (2 : ℝ) ≤ (d : ℝ) ^ (r - 1) := by
        calc (2 : ℝ) ≤ (d : ℝ) := hd_ge2
          _ = (d : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (d : ℝ) ^ (r - 1) := pow_le_pow_right₀ (by linarith) hr2'
      have hfactor : (2 : ℝ) ≤ ((d : ℝ) - 1) * (d : ℝ) ^ (r - 1) := by nlinarith
      calc 2 * (1 + δ') * Real.log (nodeCount d h : ℝ)
          = 2 * ((1 + δ') * Real.log (nodeCount d h : ℝ)) := by ring
        _ ≤ (((d : ℝ) - 1) * (d : ℝ) ^ (r - 1)) * ((1 + δ') * Real.log (nodeCount d h : ℝ)) :=
            mul_le_mul_of_nonneg_right hfactor (by positivity)
        _ = (1 + δ') * ((d : ℝ) - 1) * (d : ℝ) ^ (r - 1) * Real.log (nodeCount d h : ℝ) := by ring
        _ ≤ θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ) := hmid

private lemma level_trace_le {d h r : ℕ} (hd : 2 ≤ d) (hrh : r < h)
    {δ' θ ε₀ : ℝ} (hδ' : 0 < δ') (hε0_pos : 0 < ε₀)
    (hε0_le : ε₀ ≤ 1 / (2 * ((d : ℝ) + 1)))
    (hθ_nn : 0 ≤ θ)
    (hθ : (1 + δ') * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1) ≤ θ) :
    let q := nodeCount d (h - 1 - r)
    let m := nodeCount d (h - r)
    let s := θ * kronCoeff d h r
    let Γ := s * (m : ℝ)
    let c2 := (ε₀ / 2) * ((1 + δ') * ((d : ℝ) - 1) / ((d : ℝ) + 1))
    Matrix.trace (matExp (-s • multisliceLap d q)) ≤
      1 + ((Real.exp ((d : ℝ) * (m : ℝ) * Real.exp (-(1 - ε₀) * Γ)) - 1) +
        Real.exp ((nodeCount d h : ℝ) *
          (Real.log ((d : ℝ) + 1) - c2 * Real.log (nodeCount d h : ℝ)))) := by
  intro q m s Γ c2
  have hm_eq : d * q + 1 = m := nodeCount_sub_eq d h r hrh
  have hq_pos : 1 ≤ q := nodeCount_pos d (h - 1 - r)
  have hs_nn : 0 ≤ s := mul_nonneg hθ_nn (kronCoeff_nonneg d h r)
  have htr := multislice_trace_exp_le d q hd hq_pos s hs_nn
  conv at htr => rhs; rw [hm_eq]
  let N : ℕ := Nat.floor (ε₀ * (m : ℝ))
  let term : ℕ → ℝ := fun k =>
    ((Nat.choose m k : ℝ) * (d : ℝ) ^ k) *
      Real.exp (-s * (k : ℝ) * ((m - k + 1 : ℕ) : ℝ))
  have hsplit :
      (∑ k ∈ Finset.Icc 1 (m - q), term k) =
        (∑ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => k ≤ N), term k) +
        (∑ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => ¬ k ≤ N), term k) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (m - q)) (fun k => k ≤ N) term).symm
  have hA_nn : 0 ≤ (d : ℝ) * (m : ℝ) * Real.exp (-(1 - ε₀) * Γ) := by positivity
  have hreg1 :
      (∑ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => k ≤ N), term k) ≤
        Real.exp ((d : ℝ) * (m : ℝ) * Real.exp (-(1 - ε₀) * Γ)) - 1 := by
    let A : ℝ := (d : ℝ) * (m : ℝ) * Real.exp (-(1 - ε₀) * Γ)
    have hterm_le : ∀ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => k ≤ N),
        term k ≤ A ^ k / (k.factorial : ℝ) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkIcc, hkN⟩
      have hkm : k ≤ m := (Finset.mem_Icc.mp hkIcc).2.trans (Nat.sub_le m q)
      have hk_le : (k : ℝ) ≤ ε₀ * (m : ℝ) := by
        have h1 : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        have h2 : (N : ℝ) ≤ ε₀ * (m : ℝ) := Nat.floor_le (by positivity)
        exact h1.trans h2
      have hmk1 : (1 - ε₀) * (m : ℝ) ≤ ((m - k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_one]
        linarith
      have hexp_le :
          Real.exp (-s * (k : ℝ) * ((m - k + 1 : ℕ) : ℝ)) ≤
            (Real.exp (-(1 - ε₀) * Γ)) ^ k := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hsk_nn : 0 ≤ s * (k : ℝ) := mul_nonneg hs_nn (Nat.cast_nonneg k)
        have hmul := mul_le_mul_of_nonneg_left hmk1 hsk_nn
        have hΓ : s * (k : ℝ) * ((1 - ε₀) * (m : ℝ)) = (k : ℝ) * ((1 - ε₀) * Γ) := by
          simp only [Γ]; ring
        linarith
      have hch := choose_le_pow_div_factorial m k
      have hcoeff : (Nat.choose m k : ℝ) * (d : ℝ) ^ k ≤
          ((d : ℝ) * (m : ℝ)) ^ k / (k.factorial : ℝ) := by
        calc (Nat.choose m k : ℝ) * (d : ℝ) ^ k
            ≤ ((m : ℝ) ^ k / (k.factorial : ℝ)) * (d : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hch (by positivity)
          _ = ((d : ℝ) * (m : ℝ)) ^ k / (k.factorial : ℝ) := by
              rw [mul_pow]; ring
      calc term k
          ≤ (((d : ℝ) * (m : ℝ)) ^ k / (k.factorial : ℝ)) * (Real.exp (-(1 - ε₀) * Γ)) ^ k :=
            mul_le_mul hcoeff hexp_le (Real.exp_nonneg _) (by positivity)
        _ = A ^ k / (k.factorial : ℝ) := by
            simp only [A, mul_pow]; ring
    have hsub : (Finset.Icc 1 (m - q)).filter (fun k => k ≤ N) ⊆ Finset.Icc 1 N := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkIcc, hkN⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hkIcc).1, hkN⟩
    calc (∑ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => k ≤ N), term k)
        ≤ ∑ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => k ≤ N), A ^ k / (k.factorial : ℝ) :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ k ∈ Finset.Icc 1 N, A ^ k / (k.factorial : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
      _ ≤ Real.exp A - 1 := sum_pow_div_factorial_Icc_le hA_nn N
  have hreg2 :
      (∑ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => ¬ k ≤ N), term k) ≤
        Real.exp ((nodeCount d h : ℝ) *
          (Real.log ((d : ℝ) + 1) - c2 * Real.log (nodeCount d h : ℝ))) := by
    have hmΓ := m_mul_gamma_lower hd hrh hδ' hθ
    have hexp_unif : ∀ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => ¬ k ≤ N),
        Real.exp (-s * (k : ℝ) * ((m - k + 1 : ℕ) : ℝ)) ≤
          Real.exp (-c2 * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ)) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkIcc, hkN⟩
      have hk_le_mq : k ≤ m - q := (Finset.mem_Icc.mp hkIcc).2
      have hkm : k ≤ m := hk_le_mq.trans (Nat.sub_le m q)
      have hk_gt : ε₀ * (m : ℝ) < (k : ℝ) := by
        have hlt : N < k := Nat.lt_of_not_ge hkN
        have h1 : ε₀ * (m : ℝ) < (N : ℝ) + 1 := Nat.lt_floor_add_one (ε₀ * (m : ℝ))
        have h2 : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        exact lt_of_lt_of_le h1 h2
      have hq1_le : q + 1 ≤ m - k + 1 := by omega
      have hm_le_dq1 : m ≤ (d + 1) * (q + 1) := by
        rw [← hm_eq]
        nlinarith
      have hmk1_ge_2eps : 2 * ε₀ * (m : ℝ) ≤ ((m - k + 1 : ℕ) : ℝ) := by
        have h1 : (m : ℝ) ≤ ((d : ℝ) + 1) * ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hm_le_dq1
        have h2 : ((q + 1 : ℕ) : ℝ) ≤ ((m - k + 1 : ℕ) : ℝ) := by exact_mod_cast hq1_le
        have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        have h3 : 2 * ε₀ * ((d : ℝ) + 1) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hε0_le (show (0 : ℝ) ≤ 2 * ((d : ℝ) + 1) by positivity)
          have hne : 2 * ((d : ℝ) + 1) ≠ 0 := by positivity
          rw [one_div_mul_cancel hne] at this
          linarith
        have h4 : 2 * ε₀ * (m : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) by positivity]
        linarith
      have hprod_ge : (ε₀ / 2) * (m : ℝ) ^ 2 ≤ (k : ℝ) * ((m - k + 1 : ℕ) : ℝ) := by
        by_cases hhalf : (k : ℝ) ≤ (m : ℝ) / 2
        · have hmk1_half : (m : ℝ) / 2 ≤ ((m - k + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_one]
            linarith
          nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
        · have hgt : (m : ℝ) / 2 < (k : ℝ) := lt_of_not_ge hhalf
          nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
      refine Real.exp_le_exp.mpr ?_
      have hs_prod :
          c2 * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ) ≤
            s * (k : ℝ) * ((m - k + 1 : ℕ) : ℝ) := by
        calc c2 * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ)
            = (ε₀ / 2) * (((1 + δ') * ((d : ℝ) - 1) / ((d : ℝ) + 1)) *
                (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ)) := by
              simp only [c2]; ring
          _ ≤ (ε₀ / 2) * ((m : ℝ) * Γ) :=
              mul_le_mul_of_nonneg_left hmΓ (by positivity)
          _ = s * ((ε₀ / 2) * (m : ℝ) ^ 2) := by
              simp only [Γ]; ring
          _ ≤ s * ((k : ℝ) * ((m - k + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hprod_ge hs_nn
          _ = s * (k : ℝ) * ((m - k + 1 : ℕ) : ℝ) := by ring
      linarith
    have hsum_coeff :
        (∑ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => ¬ k ≤ N),
          (Nat.choose m k : ℝ) * (d : ℝ) ^ k) ≤ ((d : ℝ) + 1) ^ (nodeCount d h) := by
      have hsub : (Finset.Icc 1 (m - q)).filter (fun k => ¬ k ≤ N) ⊆ Finset.range (m + 1) := by
        intro k hk
        have hkm : k ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2.trans (Nat.sub_le m q)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)
      have hbinom :
          (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * (d : ℝ) ^ k) =
            ((d : ℝ) + 1) ^ m := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [one_pow, mul_one, mul_comm]
      have hm_le_n : m ≤ nodeCount d h := nodeCount_le_of_le d (Nat.sub_le h r)
      calc (∑ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => ¬ k ≤ N),
              (Nat.choose m k : ℝ) * (d : ℝ) ^ k)
          ≤ ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * (d : ℝ) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
        _ = ((d : ℝ) + 1) ^ m := hbinom
        _ ≤ ((d : ℝ) + 1) ^ (nodeCount d h) :=
            pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]) hm_le_n
    have hpow_exp : ((d : ℝ) + 1) ^ (nodeCount d h) =
        Real.exp ((nodeCount d h : ℝ) * Real.log ((d : ℝ) + 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    calc (∑ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => ¬ k ≤ N), term k)
        ≤ ∑ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => ¬ k ≤ N),
            ((Nat.choose m k : ℝ) * (d : ℝ) ^ k) *
              Real.exp (-c2 * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ)) :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (hexp_unif k hk) (by positivity)
      _ = (∑ k ∈ (Finset.Icc 1 (m - q)).filter (fun k => ¬ k ≤ N),
            (Nat.choose m k : ℝ) * (d : ℝ) ^ k) *
            Real.exp (-c2 * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ ((d : ℝ) + 1) ^ (nodeCount d h) *
            Real.exp (-c2 * (nodeCount d h : ℝ) * Real.log (nodeCount d h : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_coeff (Real.exp_nonneg _)
      _ = Real.exp ((nodeCount d h : ℝ) *
            (Real.log ((d : ℝ) + 1) - c2 * Real.log (nodeCount d h : ℝ))) := by
          rw [hpow_exp, ← Real.exp_add]
          congr 1
          ring
  have htot : (∑ k ∈ Finset.Icc 1 (m - q), term k) ≤
      (Real.exp ((d : ℝ) * (m : ℝ) * Real.exp (-(1 - ε₀) * Γ)) - 1) +
        Real.exp ((nodeCount d h : ℝ) *
          (Real.log ((d : ℝ) + 1) - c2 * Real.log (nodeCount d h : ℝ))) := by
    rw [hsplit]
    exact add_le_add hreg1 hreg2
  linarith

end UpperBoundHelpers

theorem upper_bound_tv
    (hBound : ∀ (d h T : ℕ), 2 ≤ d → 1 ≤ h →
      4 * (OMA.S_arxiv_1912_06771.totalVariation d h T) ^ 2 + 1 ≤
        ∏ r ∈ Finset.range h,
          (Matrix.trace (OMA_1912_06771.matExp
            (-(((T : ℝ) / ((OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) - 1)) *
                OMA_1912_06771.kronCoeff d h r) •
              OMA_1912_06771.multisliceLap d (OMA.S_arxiv_1912_06771.nodeCount d (h - 1 - r))))) ^ (d ^ r)) :
    ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ h in Filter.atTop,
        ∃ T : ℕ,
          (T : ℝ) ≤ (1 + δ) * ((OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) ^ 2 *
            Real.log (OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) / ((d : ℝ) - 1)) ∧
          OMA.S_arxiv_1912_06771.totalVariation d h T ≤ ε := by
  intro d hd ε hε0 _hε1 δ hδ
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := by positivity
  let ε₀ : ℝ := min (δ' / (4 * (1 + δ'))) (1 / (2 * ((d : ℝ) + 1)))
  have hε0_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hε0_le1 : ε₀ ≤ δ' / (4 * (1 + δ')) := min_le_left _ _
  have hε0_le2 : ε₀ ≤ 1 / (2 * ((d : ℝ) + 1)) := min_le_right _ _
  let c1 : ℝ := δ' / 2
  have hc1_pos : 0 < c1 := by positivity
  have h1_sub_eps : 1 + c1 ≤ (1 - ε₀) * (1 + δ') := by
    have hmul : ε₀ * (1 + δ') ≤ δ' / 4 := by
      have h := mul_le_mul_of_nonneg_right hε0_le1 (show (0 : ℝ) ≤ 1 + δ' by linarith)
      have hne : (1 + δ') ≠ 0 := by linarith
      have hrhs : δ' / (4 * (1 + δ')) * (1 + δ') = δ' / 4 := by
        field_simp [hne]
      linarith
    simp only [c1]
    linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let c2 : ℝ := (ε₀ / 2) * ((1 + δ') * ((d : ℝ) - 1) / ((d : ℝ) + 1))
  have hc2_pos : 0 < c2 := by positivity
  have hn_top : Filter.Tendsto (fun h : ℕ => (nodeCount d h : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_nodeCount_atTop hd
  have hlog_top :
      Filter.Tendsto (fun h : ℕ => Real.log (nodeCount d h : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hn_top
  have hrpow_zero :
      Filter.Tendsto (fun h : ℕ => (nodeCount d h : ℝ) ^ (-c1)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hc1_pos).comp hn_top
  have hinv_zero :
      Filter.Tendsto (fun h : ℕ => (nodeCount d h : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hn_top
  have hdiv_zero :
      Filter.Tendsto (fun h : ℕ => (h : ℝ) / (nodeCount d h : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_div_nodeCount_zero hd
  have hev_h1 : ∀ᶠ h in Filter.atTop, 1 ≤ h := Filter.eventually_ge_atTop 1
  have hev_ceil : ∀ᶠ h in Filter.atTop,
      1 ≤ δ' * ((nodeCount d h : ℝ) ^ 2 * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1)) := by
    have hlim : Filter.Tendsto
        (fun h : ℕ => δ' * ((nodeCount d h : ℝ) * (Real.log 2 / ((d : ℝ) - 1))))
        Filter.atTop Filter.atTop := by
      have hconst : 0 < δ' * (Real.log 2 / ((d : ℝ) - 1)) := by
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        positivity
      have := Filter.Tendsto.const_mul_atTop hconst hn_top
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    filter_upwards [hev_h1, hlim.eventually_ge_atTop 1] with h hh hge
    have hn2 : (2 : ℝ) ≤ (nodeCount d h : ℝ) := by exact_mod_cast two_le_nodeCount hd hh
    have hlog2 : Real.log 2 ≤ Real.log (nodeCount d h : ℝ) :=
      Real.log_le_log (by norm_num) hn2
    have hsq : (nodeCount d h : ℝ) ≤ (nodeCount d h : ℝ) ^ 2 := by nlinarith
    have hmul : (nodeCount d h : ℝ) * Real.log 2 ≤
        (nodeCount d h : ℝ) ^ 2 * Real.log (nodeCount d h : ℝ) :=
      mul_le_mul hsq hlog2 (le_of_lt (Real.log_pos (by norm_num))) (by positivity)
    have hdiv : (nodeCount d h : ℝ) * (Real.log 2 / ((d : ℝ) - 1)) ≤
        (nodeCount d h : ℝ) ^ 2 * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hmul (le_of_lt hd1_pos)
    have := mul_le_mul_of_nonneg_left hdiv (le_of_lt hδ')
    linarith
  have hev_A0 : ∀ᶠ h in Filter.atTop, (d : ℝ) * (nodeCount d h : ℝ) ^ (-c1) ≤ 1 / 2 := by
    have hlim : Filter.Tendsto
        (fun h : ℕ => (d : ℝ) * (nodeCount d h : ℝ) ^ (-c1)) Filter.atTop (nhds 0) := by
      simpa using hrpow_zero.const_mul (d : ℝ)
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ hx => le_of_lt hx
  have hev_A2 : ∀ᶠ h in Filter.atTop, (d : ℝ) / (nodeCount d h : ℝ) ≤ 1 / 2 := by
    have hlim : Filter.Tendsto
        (fun h : ℕ => (d : ℝ) / (nodeCount d h : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv_zero.const_mul (d : ℝ)
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ hx => le_of_lt hx
  have hev_reg2 : ∀ᶠ h in Filter.atTop,
      Real.log ((d : ℝ) + 1) + 1 ≤ c2 * Real.log (nodeCount d h : ℝ) :=
    (Filter.Tendsto.const_mul_atTop hc2_pos hlog_top).eventually_ge_atTop
      (Real.log ((d : ℝ) + 1) + 1)
  have hlog_eps_pos : 0 < Real.log (1 + 4 * ε ^ 2) := Real.log_pos (by nlinarith)
  have hev_sum : ∀ᶠ h in Filter.atTop,
      4 * (d : ℝ) * (nodeCount d h : ℝ) ^ (-c1) +
        2 * (h : ℝ) * (d : ℝ) / (nodeCount d h : ℝ) +
        2 / (nodeCount d h : ℝ) ≤ Real.log (1 + 4 * ε ^ 2) := by
    have h1 : Filter.Tendsto
        (fun h : ℕ => 4 * (d : ℝ) * (nodeCount d h : ℝ) ^ (-c1)) Filter.atTop (nhds 0) := by
      simpa [mul_assoc] using hrpow_zero.const_mul (4 * (d : ℝ))
    have h2 : Filter.Tendsto
        (fun h : ℕ => 2 * (h : ℝ) * (d : ℝ) / (nodeCount d h : ℝ)) Filter.atTop (nhds 0) := by
      have htmp : Filter.Tendsto
          (fun h : ℕ => (2 * (d : ℝ)) * ((h : ℝ) / (nodeCount d h : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa using hdiv_zero.const_mul (2 * (d : ℝ))
      exact htmp.congr fun h => by ring
    have h3 : Filter.Tendsto
        (fun h : ℕ => 2 / (nodeCount d h : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv_zero.const_mul (2 : ℝ)
    have htot : Filter.Tendsto
        (fun h : ℕ => 4 * (d : ℝ) * (nodeCount d h : ℝ) ^ (-c1) +
          2 * (h : ℝ) * (d : ℝ) / (nodeCount d h : ℝ) +
          2 / (nodeCount d h : ℝ)) Filter.atTop (nhds 0) := by
      simpa using (h1.add h2).add h3
    exact (htot.eventually (Iio_mem_nhds hlog_eps_pos)).mono fun _ hx => le_of_lt hx
  filter_upwards [hev_h1, hev_ceil, hev_A0, hev_A2, hev_reg2, hev_sum] with
    h hh hceil hA0 hA2 hreg2 hsum_small
  let n : ℕ := nodeCount d h
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast two_le_nodeCount hd hh
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  let X : ℝ := (1 + δ') * ((n : ℝ) ^ 2 * Real.log (n : ℝ) / ((d : ℝ) - 1))
  have hX_pos : 0 < X := by positivity
  let T : ℕ := Nat.ceil X
  refine ⟨T, ?_, ?_⟩
  · have hT_lt : (T : ℝ) < X + 1 := Nat.ceil_lt_add_one (le_of_lt hX_pos)
    have hδ_eq : 1 + δ = (1 + δ') + δ' := by simp only [δ']; ring
    rw [hδ_eq, add_mul]
    linarith
  · let θ : ℝ := (T : ℝ) / ((n : ℝ) - 1)
    have hθ_nn : 0 ≤ θ := by
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      positivity
    have hθ_ge : (1 + δ') * (n : ℝ) * Real.log (n : ℝ) / ((d : ℝ) - 1) ≤ θ := by
      have hXT : X ≤ (T : ℝ) := Nat.le_ceil X
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hdiv : X / (n : ℝ) ≤ (T : ℝ) / ((n : ℝ) - 1) := by
        calc X / (n : ℝ) ≤ X / ((n : ℝ) - 1) :=
              div_le_div_of_nonneg_left (le_of_lt hX_pos) hn1_pos (by linarith)
          _ ≤ (T : ℝ) / ((n : ℝ) - 1) :=
              div_le_div_of_nonneg_right hXT (le_of_lt hn1_pos)
      have hX_div : X / (n : ℝ) = (1 + δ') * (n : ℝ) * Real.log (n : ℝ) / ((d : ℝ) - 1) := by
        simp only [X]
        field_simp [ne_of_gt hn_pos, ne_of_gt hd1_pos]
      rwa [hX_div] at hdiv
    let B_all : ℝ := Real.exp ((n : ℝ) * (Real.log ((d : ℝ) + 1) - c2 * Real.log (n : ℝ)))
    let A_fn : ℕ → ℝ := fun r =>
      (d : ℝ) * (nodeCount d (h - r) : ℝ) *
        Real.exp (-(1 - ε₀) * (θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ)))
    let η_fn : ℕ → ℝ := fun r => (Real.exp (A_fn r) - 1) + B_all
    have hprod_le :
        (∏ r ∈ Finset.range h,
          (Matrix.trace (matExp
            (-(θ * kronCoeff d h r) • multisliceLap d (nodeCount d (h - 1 - r))))) ^ (d ^ r)) ≤
          Real.exp (∑ r ∈ Finset.range h, (d : ℝ) ^ r * η_fn r) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod (fun r _ => ?_) (fun r hr => ?_)
      · exact pow_nonneg (multislice_trace_exp_nonneg d (nodeCount d (h - 1 - r)) _) _
      · have hrh : r < h := Finset.mem_range.mp hr
        have htr := level_trace_le hd hrh hδ' hε0_pos hε0_le2 hθ_nn hθ_ge
        have htr_nn : 0 ≤ Matrix.trace (matExp
            (-(θ * kronCoeff d h r) • multisliceLap d (nodeCount d (h - 1 - r)))) :=
          multislice_trace_exp_nonneg _ _ _
        have htr_exp : Matrix.trace (matExp
            (-(θ * kronCoeff d h r) • multisliceLap d (nodeCount d (h - 1 - r)))) ≤
            Real.exp (η_fn r) := by
          calc Matrix.trace (matExp
                (-(θ * kronCoeff d h r) • multisliceLap d (nodeCount d (h - 1 - r))))
              ≤ 1 + η_fn r := htr
            _ ≤ Real.exp (η_fn r) := by
                simpa [add_comm] using Real.add_one_le_exp (η_fn r)
        calc (Matrix.trace (matExp
              (-(θ * kronCoeff d h r) • multisliceLap d (nodeCount d (h - 1 - r))))) ^ (d ^ r)
            ≤ (Real.exp (η_fn r)) ^ (d ^ r) := pow_le_pow_left₀ htr_nn htr_exp (d ^ r)
          _ = Real.exp ((d : ℝ) ^ r * η_fn r) := by
              rw [← Real.exp_nat_mul]
              push_cast
              rfl
    have hA_bound : ∀ r ∈ Finset.range h,
        A_fn r ≤ 1 / 2 ∧
          (d : ℝ) ^ r * A_fn r ≤
            (if r < 2 then (d : ℝ) * (n : ℝ) ^ (-c1) else 0) + (d : ℝ) / (n : ℝ) := by
      intro r hr
      have hrh : r < h := Finset.mem_range.mp hr
      have hg := gamma_lower_r_cases hd hrh hδ' hθ_ge
      have hdm_le : (d : ℝ) ^ r * (nodeCount d (h - r) : ℝ) ≤ (n : ℝ) := by
        have h1 : d ^ r * nodeCount d (h - r) ≤ nodeCount d h := by
          have heq : (h - r) + r = h := by omega
          simpa [heq] using pow_mul_nodeCount_le d (h - r) r
        exact_mod_cast h1
      have hm_le : (nodeCount d (h - r) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast nodeCount_le_of_le d (Nat.sub_le h r)
      have h1_sub_pos : 0 ≤ 1 - ε₀ := by
        have : ε₀ ≤ 1 / 2 := hε0_le2.trans (by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith)
        linarith
      by_cases hr2 : r < 2
      · rw [if_pos hr2] at hg ⊢
        have hexp_le :
            Real.exp (-(1 - ε₀) * (θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ))) ≤
              (n : ℝ) ^ (-(1 + c1)) := by
          rw [Real.rpow_def_of_pos hn_pos]
          refine Real.exp_le_exp.mpr ?_
          have h1 : (1 + c1) * Real.log (n : ℝ) ≤
              (1 - ε₀) * (θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ)) := by
            calc (1 + c1) * Real.log (n : ℝ)
                ≤ ((1 - ε₀) * (1 + δ')) * Real.log (n : ℝ) :=
                  mul_le_mul_of_nonneg_right h1_sub_eps (le_of_lt hlog_pos)
              _ = (1 - ε₀) * (1 * (1 + δ') * Real.log (n : ℝ)) := by ring
              _ ≤ (1 - ε₀) * (θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hg h1_sub_pos
          linarith
        have hmul_rpow : (n : ℝ) * (n : ℝ) ^ (-(1 + c1)) = (n : ℝ) ^ (-c1) := by
          rw [show (n : ℝ) * (n : ℝ) ^ (-(1 + c1)) =
            (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 + c1)) by rw [Real.rpow_one]]
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
        have hA_le : A_fn r ≤ (d : ℝ) * (n : ℝ) ^ (-c1) := by
          calc A_fn r
              ≤ (d : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(1 + c1)) := by
                have h1 := mul_le_mul_of_nonneg_left hm_le (show (0 : ℝ) ≤ (d : ℝ) by positivity)
                exact mul_le_mul h1 hexp_le (Real.exp_nonneg _) (by positivity)
            _ = (d : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(1 + c1))) := by ring
            _ = (d : ℝ) * (n : ℝ) ^ (-c1) := by rw [hmul_rpow]
        have hdA_le : (d : ℝ) ^ r * A_fn r ≤ (d : ℝ) * (n : ℝ) ^ (-c1) := by
          calc (d : ℝ) ^ r * A_fn r
              = (d : ℝ) * ((d : ℝ) ^ r * (nodeCount d (h - r) : ℝ)) *
                  Real.exp (-(1 - ε₀) * (θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ))) := by
                simp only [A_fn]; ring
            _ ≤ (d : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(1 + c1)) := by
                have h1 := mul_le_mul_of_nonneg_left hdm_le (show (0 : ℝ) ≤ (d : ℝ) by positivity)
                exact mul_le_mul h1 hexp_le (Real.exp_nonneg _) (by positivity)
            _ = (d : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(1 + c1))) := by ring
            _ = (d : ℝ) * (n : ℝ) ^ (-c1) := by rw [hmul_rpow]
        exact ⟨hA_le.trans hA0, by linarith [show (0 : ℝ) ≤ (d : ℝ) / (n : ℝ) by positivity]⟩
      · rw [if_neg hr2] at hg ⊢
        rw [zero_add]
        have hexp_le :
            Real.exp (-(1 - ε₀) * (θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ))) ≤
              1 / (n : ℝ) ^ 2 := by
          have h2log : 2 * Real.log (n : ℝ) ≤
              (1 - ε₀) * (θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ)) := by
            have h1_le : 1 ≤ (1 - ε₀) * (1 + δ') := by linarith
            calc 2 * Real.log (n : ℝ)
                = 2 * 1 * Real.log (n : ℝ) := by ring
              _ ≤ 2 * ((1 - ε₀) * (1 + δ')) * Real.log (n : ℝ) := by
                  nlinarith [hlog_pos]
              _ = (1 - ε₀) * (2 * (1 + δ') * Real.log (n : ℝ)) := by ring
              _ ≤ (1 - ε₀) * (θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hg h1_sub_pos
          have hinv2 : Real.exp (-(2 * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ 2 := by
            rw [Real.exp_neg, show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
          rw [← hinv2]
          refine Real.exp_le_exp.mpr ?_
          linarith
        have hA_le : A_fn r ≤ (d : ℝ) / (n : ℝ) := by
          calc A_fn r
              ≤ (d : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 2) := by
                have h1 := mul_le_mul_of_nonneg_left hm_le (show (0 : ℝ) ≤ (d : ℝ) by positivity)
                exact mul_le_mul h1 hexp_le (Real.exp_nonneg _) (by positivity)
            _ = (d : ℝ) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
        have hdA_le : (d : ℝ) ^ r * A_fn r ≤ (d : ℝ) / (n : ℝ) := by
          calc (d : ℝ) ^ r * A_fn r
              = (d : ℝ) * ((d : ℝ) ^ r * (nodeCount d (h - r) : ℝ)) *
                  Real.exp (-(1 - ε₀) * (θ * kronCoeff d h r * (nodeCount d (h - r) : ℝ))) := by
                simp only [A_fn]; ring
            _ ≤ (d : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 2) := by
                have h1 := mul_le_mul_of_nonneg_left hdm_le (show (0 : ℝ) ≤ (d : ℝ) by positivity)
                exact mul_le_mul h1 hexp_le (Real.exp_nonneg _) (by positivity)
            _ = (d : ℝ) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
        exact ⟨hA_le.trans hA2, hdA_le⟩
    have hsum_A :
        (∑ r ∈ Finset.range h, (d : ℝ) ^ r * (Real.exp (A_fn r) - 1)) ≤
          4 * (d : ℝ) * (n : ℝ) ^ (-c1) + 2 * (h : ℝ) * (d : ℝ) / (n : ℝ) := by
      have hterm : ∀ r ∈ Finset.range h,
          (d : ℝ) ^ r * (Real.exp (A_fn r) - 1) ≤
            2 * ((if r < 2 then (d : ℝ) * (n : ℝ) ^ (-c1) else 0) + (d : ℝ) / (n : ℝ)) := by
        intro r hr
        have hA_nn : 0 ≤ A_fn r := by simp only [A_fn]; positivity
        have hbd := hA_bound r hr
        have hexp1 : Real.exp (A_fn r) - 1 ≤ 2 * A_fn r := exp_sub_one_le_two_mul hA_nn hbd.1
        calc (d : ℝ) ^ r * (Real.exp (A_fn r) - 1)
            ≤ (d : ℝ) ^ r * (2 * A_fn r) :=
              mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ = 2 * ((d : ℝ) ^ r * A_fn r) := by ring
          _ ≤ 2 * ((if r < 2 then (d : ℝ) * (n : ℝ) ^ (-c1) else 0) + (d : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hbd.2 (by norm_num)
      have hif : (∑ r ∈ Finset.range h, if r < 2 then (d : ℝ) * (n : ℝ) ^ (-c1) else 0) ≤
          2 * ((d : ℝ) * (n : ℝ) ^ (-c1)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.range h).filter (fun r => r < 2)).card ≤ 2 := by
          have hsub : (Finset.range h).filter (fun r => r < 2) ⊆ Finset.range 2 := by
            intro r hr
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
          simpa using Finset.card_le_card hsub
        have hcardR : (((Finset.range h).filter (fun r => r < 2)).card : ℝ) ≤ 2 := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardR (by positivity)
      calc (∑ r ∈ Finset.range h, (d : ℝ) ^ r * (Real.exp (A_fn r) - 1))
          ≤ ∑ r ∈ Finset.range h,
              2 * ((if r < 2 then (d : ℝ) * (n : ℝ) ^ (-c1) else 0) + (d : ℝ) / (n : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 2 * (∑ r ∈ Finset.range h, if r < 2 then (d : ℝ) * (n : ℝ) ^ (-c1) else 0) +
            2 * (∑ _r ∈ Finset.range h, (d : ℝ) / (n : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
        _ ≤ 2 * (2 * ((d : ℝ) * (n : ℝ) ^ (-c1))) + 2 * ((h : ℝ) * ((d : ℝ) / (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            linarith
        _ = 4 * (d : ℝ) * (n : ℝ) ^ (-c1) + 2 * (h : ℝ) * (d : ℝ) / (n : ℝ) := by ring
    have hsum_B :
        (∑ r ∈ Finset.range h, (d : ℝ) ^ r * B_all) ≤ 2 / (n : ℝ) := by
      rw [← Finset.sum_mul]
      have hpow_sum : (∑ r ∈ Finset.range h, (d : ℝ) ^ r) ≤ (n : ℝ) := by
        exact_mod_cast sum_pow_range_le_nodeCount d h
      have hB_le : B_all ≤ Real.exp (-(n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hneg : Real.log ((d : ℝ) + 1) - c2 * Real.log (n : ℝ) ≤ -1 := by linarith
        nlinarith
      calc (∑ r ∈ Finset.range h, (d : ℝ) ^ r) * B_all
          ≤ (n : ℝ) * Real.exp (-(n : ℝ)) :=
            mul_le_mul hpow_sum hB_le (Real.exp_nonneg _) (le_of_lt hn_pos)
        _ ≤ 2 / (n : ℝ) := mul_exp_neg_le_two_div hn_pos
    have hsum_eta :
        (∑ r ∈ Finset.range h, (d : ℝ) ^ r * η_fn r) ≤ Real.log (1 + 4 * ε ^ 2) := by
      have hsplit_eta :
          (∑ r ∈ Finset.range h, (d : ℝ) ^ r * η_fn r) =
            (∑ r ∈ Finset.range h, (d : ℝ) ^ r * (Real.exp (A_fn r) - 1)) +
            (∑ r ∈ Finset.range h, (d : ℝ) ^ r * B_all) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by simp only [η_fn]; ring
      rw [hsplit_eta]
      linarith
    have htv_sq : 4 * (totalVariation d h T) ^ 2 + 1 ≤ 1 + 4 * ε ^ 2 := by
      calc 4 * (totalVariation d h T) ^ 2 + 1
          ≤ ∏ r ∈ Finset.range h,
              (Matrix.trace (matExp
                (-(θ * kronCoeff d h r) • multisliceLap d (nodeCount d (h - 1 - r))))) ^ (d ^ r) :=
            hBound d h T hd hh
        _ ≤ Real.exp (∑ r ∈ Finset.range h, (d : ℝ) ^ r * η_fn r) := hprod_le
        _ ≤ Real.exp (Real.log (1 + 4 * ε ^ 2)) := Real.exp_le_exp.mpr hsum_eta
        _ = 1 + 4 * ε ^ 2 := Real.exp_log (by positivity)
    nlinarith

end OMA_1912_06771.JuntaAndUpper
end Mod_JuntaAndUpper

section Mod_LowerBound

namespace OMA_1912_06771.LowerBound

open scoped BigOperators Matrix
open Filter Topology OMA.S_arxiv_1912_06771 OMA_1912_06771

/-!
Section 1: Chebyshev Wilson Lemma
-/

section Wilson

variable {Ω : Type*} [Fintype Ω]

private lemma mat_pow_nonneg [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : ∀ x y, 0 ≤ P x y) :
    ∀ t : ℕ, ∀ x y, 0 ≤ (P ^ t) x y
  | 0, x, y => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | t + 1, x, y => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (mat_pow_nonneg hP t x z) (hP z y)

private lemma mat_pow_row_sum [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hrow : ∀ x, ∑ y, P x y = 1) :
    ∀ t : ℕ, ∀ x, ∑ y, (P ^ t) x y = 1
  | 0, x => by
    simp [Matrix.one_apply]
  | t + 1, x => by
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ z, ∑ y, (P ^ t) x z * P z y
          = ∑ z, (P ^ t) x z * ∑ y, P z y := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.mul_sum]
      _ = ∑ z, (P ^ t) x z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hrow z, mul_one]
      _ = 1 := mat_pow_row_sum hrow t x

private lemma mat_pow_eigen [DecidableEq Ω] {P : Matrix Ω Ω ℝ} {F : Ω → ℝ} {γ : ℝ}
    (heig : ∀ x, ∑ y, P x y * F y = (1 - γ) * F x) :
    ∀ t : ℕ, ∀ x, ∑ y, (P ^ t) x y * F y = (1 - γ) ^ t * F x
  | 0, x => by
    simp [Matrix.one_apply]
  | t + 1, x => by
    simp_rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      ∑ z, ∑ y, (P ^ t) x z * P z y * F y
          = ∑ z, (P ^ t) x z * ∑ y, P z y * F y := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ z, (P ^ t) x z * ((1 - γ) * F z) := by
            refine Finset.sum_congr rfl fun z _ => by rw [heig z]
      _ = (1 - γ) * ∑ z, (P ^ t) x z * F z := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by ring
      _ = (1 - γ) * ((1 - γ) ^ t * F x) := by rw [mat_pow_eigen heig t x]
      _ = (1 - γ) ^ (t + 1) * F x := by ring

private lemma step_sq_bound {P : Matrix Ω Ω ℝ} {F : Ω → ℝ} {γ R : ℝ}
    (hrow : ∀ x, ∑ y, P x y = 1)
    (heig : ∀ x, ∑ y, P x y * F y = (1 - γ) * F x)
    (hvar : ∀ x, ∑ y, P x y * (F y - F x) ^ 2 ≤ R) (x : Ω) :
    ∑ y, P x y * (F y) ^ 2 ≤ R + (1 - γ) ^ 2 * (F x) ^ 2 := by
  have h1 :
      ∑ y, P x y * (F y - F x) ^ 2 =
        (∑ y, P x y * (F y) ^ 2) - 2 * F x * (∑ y, P x y * F y) + (F x) ^ 2 * (∑ y, P x y) := by
    have hsplit : ∀ y, P x y * (F y - F x) ^ 2 =
        P x y * (F y) ^ 2 - 2 * F x * (P x y * F y) + (F x) ^ 2 * P x y := fun y => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [heig x, hrow x] at h1
  nlinarith [hvar x, sq_nonneg (γ * F x)]

private lemma stationary_sq_bound [Nonempty Ω] {P : Matrix Ω Ω ℝ} {F : Ω → ℝ} {γ R : ℝ}
    (hrow : ∀ x, ∑ y, P x y = 1)
    (hcol : ∀ y, ∑ x, P x y = 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (heig : ∀ x, ∑ y, P x y * F y = (1 - γ) * F x)
    (hvar : ∀ x, ∑ y, P x y * (F y - F x) ^ 2 ≤ R) :
    (∑ x, (F x) ^ 2) / (Fintype.card Ω : ℝ) ≤ R / γ := by
  have hsum :
      ∑ x, ∑ y, P x y * (F y) ^ 2 ≤ ∑ x, (R + (1 - γ) ^ 2 * (F x) ^ 2) :=
    Finset.sum_le_sum fun x _ => step_sq_bound hrow heig hvar x
  have hlhs : ∑ x, ∑ y, P x y * (F y) ^ 2 = ∑ y, (F y) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, hcol y, one_mul]
  have hrhs : ∑ x, (R + (1 - γ) ^ 2 * (F x) ^ 2) =
      (Fintype.card Ω : ℝ) * R + (1 - γ) ^ 2 * ∑ x, (F x) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hlhs, hrhs] at hsum
  have hS_nonneg : 0 ≤ ∑ x, (F x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Ω)
  have hγ_le : γ * (∑ x, (F x) ^ 2) ≤ (Fintype.card Ω : ℝ) * R := by
    have hcoeff : γ ≤ 1 - (1 - γ) ^ 2 := by nlinarith
    nlinarith
  rw [div_le_div_iff₀ hcard_pos hγ0]
  linarith

private lemma pow_var_bound [DecidableEq Ω] {P : Matrix Ω Ω ℝ} {F : Ω → ℝ} {γ R : ℝ}
    (hP : ∀ x y, 0 ≤ P x y)
    (hrow : ∀ x, ∑ y, P x y = 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hR : 0 ≤ R)
    (heig : ∀ x, ∑ y, P x y * F y = (1 - γ) * F x)
    (hvar : ∀ x, ∑ y, P x y * (F y - F x) ^ 2 ≤ R) :
    ∀ t : ℕ, ∀ x,
      ∑ y, (P ^ t) x y * (F y - (1 - γ) ^ t * F x) ^ 2 ≤ R / γ := by
  have hexp : ∀ t x,
      ∑ y, (P ^ t) x y * (F y - (1 - γ) ^ t * F x) ^ 2 =
        (∑ y, (P ^ t) x y * (F y) ^ 2) - ((1 - γ) ^ t * F x) ^ 2 := by
    intro t x
    have hsplit : ∀ y, (P ^ t) x y * (F y - (1 - γ) ^ t * F x) ^ 2 =
        (P ^ t) x y * (F y) ^ 2 - 2 * ((1 - γ) ^ t * F x) * ((P ^ t) x y * F y) +
          ((1 - γ) ^ t * F x) ^ 2 * (P ^ t) x y := fun y => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [mat_pow_eigen heig t x, mat_pow_row_sum hrow t x]
    ring
  intro t
  induction t with
  | zero =>
    intro x
    rw [hexp 0 x]
    simp only [pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, sub_self]
    exact div_nonneg hR hγ0.le
  | succ t ih =>
    intro x
    rw [hexp (t + 1) x]
    have hstep :
        ∑ y, (P ^ (t + 1)) x y * (F y) ^ 2 ≤ R + (1 - γ) ^ 2 * ∑ z, (P ^ t) x z * (F z) ^ 2 := by
      calc
        ∑ y, (P ^ (t + 1)) x y * (F y) ^ 2
            = ∑ z, (P ^ t) x z * ∑ y, P z y * (F y) ^ 2 := by
              simp_rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ ∑ z, (P ^ t) x z * (R + (1 - γ) ^ 2 * (F z) ^ 2) := by
              refine Finset.sum_le_sum fun z _ => ?_
              exact mul_le_mul_of_nonneg_left (step_sq_bound hrow heig hvar z)
                (mat_pow_nonneg hP t x z)
        _ = R * (∑ z, (P ^ t) x z) + (1 - γ) ^ 2 * ∑ z, (P ^ t) x z * (F z) ^ 2 := by
              have hsp : ∀ z, (P ^ t) x z * (R + (1 - γ) ^ 2 * (F z) ^ 2) =
                  R * (P ^ t) x z + (1 - γ) ^ 2 * ((P ^ t) x z * (F z) ^ 2) := fun z => by ring
              simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = R + (1 - γ) ^ 2 * ∑ z, (P ^ t) x z * (F z) ^ 2 := by
              rw [mat_pow_row_sum hrow t x, mul_one]
    have hih := ih x
    rw [hexp t x] at hih
    have hsub :
        (∑ y, (P ^ (t + 1)) x y * (F y) ^ 2) - ((1 - γ) ^ (t + 1) * F x) ^ 2 ≤
          R + (1 - γ) ^ 2 * (R / γ) := by
      have hpow : ((1 - γ) ^ (t + 1) * F x) ^ 2 = (1 - γ) ^ 2 * ((1 - γ) ^ t * F x) ^ 2 := by
        ring
      rw [hpow]
      nlinarith [sq_nonneg (1 - γ)]
    have hrec : R + (1 - γ) ^ 2 * (R / γ) ≤ R / γ := by
      have hdiff : R / γ - (R + (1 - γ) ^ 2 * (R / γ)) = R * (1 - γ) := by
        field_simp [hγ0.ne']
        ring
      nlinarith
    linarith

private lemma tv_ge_event_diff [DecidableEq Ω] {p q : Ω → ℝ}
    (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1) (A : Finset Ω) :
    (∑ y ∈ A, p y) - (∑ y ∈ A, q y) ≤ (∑ y, |p y - q y|) / 2 := by
  have hS : ∑ y ∈ A, (p y - q y) ≤ ∑ y ∈ A, |p y - q y| :=
    Finset.sum_le_sum fun y _ => le_abs_self _
  have hT : ∑ y ∈ Aᶜ, (q y - p y) ≤ ∑ y ∈ Aᶜ, |p y - q y| :=
    Finset.sum_le_sum fun y _ => by
      rw [abs_sub_comm]
      exact le_abs_self _
  have hsum_zero : (∑ y ∈ A, (p y - q y)) + (∑ y ∈ Aᶜ, (p y - q y)) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hp, hq, sub_self]
  have hcompl_eq : ∑ y ∈ Aᶜ, (q y - p y) = ∑ y ∈ A, (p y - q y) := by
    have hneg : ∑ y ∈ Aᶜ, (q y - p y) = - ∑ y ∈ Aᶜ, (p y - q y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  have htot : ∑ y, |p y - q y| = (∑ y ∈ A, |p y - q y|) + (∑ y ∈ Aᶜ, |p y - q y|) := by
    rw [Finset.sum_add_sum_compl]
  have hdiff : (∑ y ∈ A, p y) - (∑ y ∈ A, q y) = ∑ y ∈ A, (p y - q y) :=
    (Finset.sum_sub_distrib _ _).symm
  linarith

private theorem wilson_chebyshev_lower [DecidableEq Ω] [Nonempty Ω]
    (P : Matrix Ω Ω ℝ) (F : Ω → ℝ) (γ R : ℝ) (x₀ : Ω) (t : ℕ)
    (hP : ∀ x y, 0 ≤ P x y)
    (hrow : ∀ x, ∑ y, P x y = 1)
    (hcol : ∀ y, ∑ x, P x y = 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hR : 0 ≤ R)
    (heig : ∀ x, ∑ y, P x y * F y = (1 - γ) * F x)
    (hvar : ∀ x, ∑ y, P x y * (F y - F x) ^ 2 ≤ R)
    (hFx0 : 0 < F x₀) :
    1 - 8 * R / (γ * ((1 - γ) ^ t * F x₀) ^ 2) ≤
      (∑ y, |(P ^ t) x₀ y - 1 / (Fintype.card Ω : ℝ)|) / 2 := by
  set μ : ℝ := (1 - γ) ^ t * F x₀
  have hμ_pos : 0 < μ := mul_pos (pow_pos (by linarith) t) hFx0
  have hμ2_pos : 0 < (μ / 2) ^ 2 := by positivity
  set A : Finset Ω := Finset.univ.filter fun y => μ / 2 ≤ F y
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Ω)
  have hq_sum : ∑ _y : Ω, (1 / (Fintype.card Ω : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hcard_pos.ne']
  have htv := tv_ge_event_diff (mat_pow_row_sum hrow t x₀) hq_sum A
  have hp_compl : ∑ y ∈ A, (P ^ t) x₀ y = 1 - ∑ y ∈ Aᶜ, (P ^ t) x₀ y := by
    have := Finset.sum_add_sum_compl A (fun y => (P ^ t) x₀ y)
    rw [mat_pow_row_sum hrow t x₀] at this
    linarith
  have hAc_bound : ∑ y ∈ Aᶜ, (P ^ t) x₀ y ≤ 4 * R / (γ * μ ^ 2) := by
    have hcheb : (μ / 2) ^ 2 * ∑ y ∈ Aᶜ, (P ^ t) x₀ y ≤ R / γ := by
      calc
        (μ / 2) ^ 2 * ∑ y ∈ Aᶜ, (P ^ t) x₀ y
            = ∑ y ∈ Aᶜ, (P ^ t) x₀ y * (μ / 2) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ ∑ y ∈ Aᶜ, (P ^ t) x₀ y * (F y - μ) ^ 2 := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hlt : F y < μ / 2 := by
                simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_le] at hy
                exact hy
              have hsq : (μ / 2) ^ 2 ≤ (F y - μ) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_left hsq (mat_pow_nonneg hP t x₀ y)
        _ ≤ ∑ y, (P ^ t) x₀ y * (F y - μ) ^ 2 := by
              refine Finset.sum_le_univ_sum_of_nonneg fun y => ?_
              exact mul_nonneg (mat_pow_nonneg hP t x₀ y) (sq_nonneg _)
        _ ≤ R / γ := pow_var_bound hP hrow hγ0 hγ1 hR heig hvar t x₀
    have hdiv : ∑ y ∈ Aᶜ, (P ^ t) x₀ y ≤ (R / γ) / (μ / 2) ^ 2 :=
      (le_div_iff₀' hμ2_pos).2 hcheb
    have hsimp : (R / γ) / (μ / 2) ^ 2 = 4 * R / (γ * μ ^ 2) := by
      field_simp [hγ0.ne', hμ_pos.ne']
      ring
    linarith
  have hA_bound : ∑ _y ∈ A, (1 / (Fintype.card Ω : ℝ)) ≤ 4 * R / (γ * μ ^ 2) := by
    have hcheb : (μ / 2) ^ 2 * ∑ _y ∈ A, (1 / (Fintype.card Ω : ℝ)) ≤ R / γ := by
      calc
        (μ / 2) ^ 2 * ∑ _y ∈ A, (1 / (Fintype.card Ω : ℝ))
            = ∑ _y ∈ A, (1 / (Fintype.card Ω : ℝ)) * (μ / 2) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ ∑ y ∈ A, (1 / (Fintype.card Ω : ℝ)) * (F y) ^ 2 := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hge : μ / 2 ≤ F y := by
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hy
                exact hy
              have hsq : (μ / 2) ^ 2 ≤ (F y) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ ∑ y, (1 / (Fintype.card Ω : ℝ)) * (F y) ^ 2 := by
              refine Finset.sum_le_univ_sum_of_nonneg fun y => by positivity
        _ = (∑ y, (F y) ^ 2) / (Fintype.card Ω : ℝ) := by
              rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
        _ ≤ R / γ := stationary_sq_bound hrow hcol hγ0 hγ1 heig hvar
    have hdiv : ∑ _y ∈ A, (1 / (Fintype.card Ω : ℝ)) ≤ (R / γ) / (μ / 2) ^ 2 :=
      (le_div_iff₀' hμ2_pos).2 hcheb
    have hsimp : (R / γ) / (μ / 2) ^ 2 = 4 * R / (γ * μ ^ 2) := by
      field_simp [hγ0.ne', hμ_pos.ne']
      ring
    linarith
  have h8 : 8 * R / (γ * μ ^ 2) = 4 * R / (γ * μ ^ 2) + 4 * R / (γ * μ ^ 2) := by ring
  linarith

end Wilson

/-!
Section 2: Root Existence and Asymptotic Bounds for `x`, `λ`, `γ`
-/

section RootAsymptotics

private lemma one_sub_mul_le_pow_sub {u : ℝ} (hu1 : u ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - u := by linarith
    have h2 : (1 - (m : ℝ) * u) * (1 - u) ≤ (1 - u) ^ m * (1 - u) :=
      mul_le_mul_of_nonneg_right ih h1
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg u)]

private lemma six_mul_two_h_add_one_le_two_pow : ∀ h : ℕ, 7 ≤ h → 6 * (2 * h + 1) ≤ 2 ^ h := by
  intro h hh
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases h7 : h = 6
    · subst h7; norm_num
    · have hh7 : 7 ≤ h := by omega
      have hih := ih hh7
      have hpow : 128 ≤ 2 ^ h := by
        calc
          128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh7
      rw [pow_succ]
      omega

private lemma six_mul_c_le_D {d h : ℕ} (hd : 2 ≤ d) (hh : 7 ≤ h) :
    6 * ((d : ℝ) - 1) * (2 * (h : ℝ) + 1) ≤ (d : ℝ) ^ (h + 1) := by
  have h1 : 6 * (2 * h + 1) ≤ 2 ^ h := six_mul_two_h_add_one_le_two_pow h hh
  have h2 : 2 ^ h ≤ d ^ h := Nat.pow_le_pow_left hd h
  have h3 : 6 * (2 * h + 1) ≤ d ^ h := h1.trans h2
  have h3r : 6 * (2 * (h : ℝ) + 1) ≤ (d : ℝ) ^ h := by exact_mod_cast h3
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  calc
    6 * ((d : ℝ) - 1) * (2 * (h : ℝ) + 1)
        ≤ (d : ℝ) * (6 * (2 * (h : ℝ) + 1)) := by nlinarith
    _ ≤ (d : ℝ) * (d : ℝ) ^ h := mul_le_mul_of_nonneg_left h3r hd_pos.le
    _ = (d : ℝ) ^ (h + 1) := by rw [pow_succ']

private def rootPoly (d h : ℕ) (x : ℝ) : ℝ :=
  (d : ℝ) ^ (h + 1) * x ^ (2 * h + 2) - (d : ℝ) ^ (h + 1) * x ^ (2 * h + 1) + (d : ℝ) * x - 1

private lemma rootPoly_one_sub (d h : ℕ) (hd : 2 ≤ d) (α : ℝ) :
    rootPoly d h (1 - α / (d : ℝ) ^ (h + 1)) =
      ((d : ℝ) - 1) - α * (1 - α / (d : ℝ) ^ (h + 1)) ^ (2 * h + 1) - α / (d : ℝ) ^ h := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hD0 : (d : ℝ) ^ (h + 1) ≠ 0 := pow_ne_zero _ hd0
  unfold rootPoly
  have hpow : (1 - α / (d : ℝ) ^ (h + 1)) ^ (2 * h + 2) =
      (1 - α / (d : ℝ) ^ (h + 1)) ^ (2 * h + 1) * (1 - α / (d : ℝ) ^ (h + 1)) := by
    rw [pow_succ]
  rw [hpow, pow_succ (d : ℝ) h]
  field_simp [hd0, pow_ne_zero h hd0]
  ring

private lemma exists_root_bounds {d h : ℕ} (hd : 2 ≤ d) (hh : 7 ≤ h) :
    ∃ x : ℝ,
      rootPoly d h x = 0 ∧
      ((d : ℝ) - 1) / (d : ℝ) ^ (h + 1) ≤ 1 - x ∧
      1 - x ≤ ((d : ℝ) - 1) / (d : ℝ) ^ (h + 1) +
        2 * ((d : ℝ) - 1) ^ 2 * (2 * (h : ℝ) + 1) / ((d : ℝ) ^ (h + 1)) ^ 2 := by
  set c : ℝ := (d : ℝ) - 1
  set D : ℝ := (d : ℝ) ^ (h + 1)
  have hc_pos : 0 < c := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD_pos : 0 < D := by positivity
  have hdh_pos : 0 < (d : ℝ) ^ h := by positivity
  have h6 : 6 * c * (2 * (h : ℝ) + 1) ≤ D := six_mul_c_le_D hd hh
  set K : ℝ := 2 * c ^ 2 * (2 * (h : ℝ) + 1) / D
  set a : ℝ := c + K
  have hK_pos : 0 < K := by positivity
  have hK_le : K ≤ c / 3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have : K * 3 = c * (6 * c * (2 * (h : ℝ) + 1) / D) := by
      dsimp only [K]; ring
    rw [this]
    have hfrac : 6 * c * (2 * (h : ℝ) + 1) / D ≤ 1 := (div_le_one hD_pos).2 h6
    nlinarith
  have ha_pos : 0 < a := by linarith
  have ha_le : a ≤ 4 / 3 * c := by linarith
  have haD_le1 : a / D ≤ 1 := by
    rw [div_le_one hD_pos]
    have hh_ge : (1 : ℝ) ≤ 2 * (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
    nlinarith
  have hL_neg : rootPoly d h (1 - a / D) < 0 := by
    rw [rootPoly_one_sub d h hd a]
    have hbern : 1 - ((2 * h + 1 : ℕ) : ℝ) * (a / D) ≤ (1 - a / D) ^ (2 * h + 1) :=
      one_sub_mul_le_pow_sub haD_le1 (2 * h + 1)
    have hcast : ((2 * h + 1 : ℕ) : ℝ) = 2 * (h : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hbern
    have hmul : a * (1 - (2 * (h : ℝ) + 1) * (a / D)) ≤ a * (1 - a / D) ^ (2 * h + 1) :=
      mul_le_mul_of_nonneg_left hbern ha_pos.le
    have ha2_lt : a ^ 2 < 2 * c ^ 2 := by nlinarith
    have hterm : (2 * (h : ℝ) + 1) * a ^ 2 / D < K := by
      dsimp only [K]
      rw [div_lt_div_iff_of_pos_right hD_pos]
      have h2h : 0 < 2 * (h : ℝ) + 1 := by positivity
      nlinarith
    have hadh : 0 < a / (d : ℝ) ^ h := div_pos ha_pos hdh_pos
    have hexp : c - a * (1 - (2 * (h : ℝ) + 1) * (a / D)) =
        (2 * (h : ℝ) + 1) * a ^ 2 / D - K := by
      dsimp only [a]; ring
    linarith
  have hR_pos : 0 < rootPoly d h (1 - c / D) := by
    rw [rootPoly_one_sub d h hd c]
    set t : ℝ := c / D
    have ht_pos : 0 < t := div_pos hc_pos hD_pos
    have ht_lt1 : t < 1 := by
      rw [div_lt_one hD_pos]
      have : (1 : ℝ) ≤ 2 * (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
      nlinarith
    have hpow_le : (1 - t) ^ (2 * h + 1) ≤ (1 - t) ^ 3 :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    have hcube : (1 - t) ^ 3 < 1 - 3 * t + 3 * t ^ 2 := by
      have : (1 - t) ^ 3 = 1 - 3 * t + 3 * t ^ 2 - t ^ 3 := by ring
      nlinarith [pow_pos ht_pos 3]
    have h3c_lt : 3 * c < D := by
      have : (1 : ℝ) ≤ 2 * (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
      nlinarith
    have h3t2 : 3 * c ^ 2 / D < 2 * (d : ℝ) - 3 := by
      have hlt : 3 * c ^ 2 / D < c := by
        rw [div_lt_iff₀ hD_pos]
        nlinarith
      linarith
    have hkey : (d : ℝ) / D < 3 * t - 3 * t ^ 2 := by
      have hrw : 3 * t - 3 * t ^ 2 = (3 * c - 3 * c ^ 2 / D) / D := by
        dsimp only [t]; field_simp [hD_pos.ne']
      rw [hrw, div_lt_div_iff_of_pos_right hD_pos]
      dsimp only [c] at h3t2 ⊢
      linarith
    have hdD : (d : ℝ) / D = 1 / (d : ℝ) ^ h := by
      dsimp only [D]
      rw [pow_succ']
      field_simp [show (d : ℝ) ≠ 0 by positivity, hdh_pos.ne']
    have h1 : (1 - t) ^ (2 * h + 1) < 1 - 1 / (d : ℝ) ^ h := by linarith
    have h2 : c - c * (1 - t) ^ (2 * h + 1) - c / (d : ℝ) ^ h =
        c * (1 - (1 - t) ^ (2 * h + 1) - 1 / (d : ℝ) ^ h) := by ring
    rw [h2]
    exact mul_pos hc_pos (by linarith)
  have hle : 1 - a / D ≤ 1 - c / D := by
    have : c / D ≤ a / D := div_le_div_of_nonneg_right (by linarith) hD_pos.le
    linarith
  have hcont : ContinuousOn (rootPoly d h) (Set.Icc (1 - a / D) (1 - c / D)) := by
    unfold rootPoly
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (rootPoly d h (1 - a / D)) (rootPoly d h (1 - c / D)) :=
    ⟨hL_neg.le, hR_pos.le⟩
  obtain ⟨x, hxIcc, hxg⟩ := intermediate_value_Icc hle hcont hmem
  refine ⟨x, hxg, ?_, ?_⟩
  · linarith [hxIcc.2]
  · have : a / D = c / D + 2 * c ^ 2 * (2 * (h : ℝ) + 1) / D ^ 2 := by
      dsimp only [a, K]; field_simp [hD_pos.ne']
    linarith [hxIcc.1]

end RootAsymptotics

/-!
Section 3: Tree Structure, `val`, Eigenfunction `f`, and `F`
-/

section TreeStructure

private lemma nodeCount_mono {d : ℕ} : Monotone (nodeCount d) := by
  intro a b hab
  unfold nodeCount
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hab 1))

private lemma pow_le_nodeCount (d h : ℕ) : d ^ h ≤ nodeCount d h := by
  unfold nodeCount
  exact Finset.single_le_sum (f := fun i => d ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_self h))

private lemma depth_zero (d : ℕ) : depth d 0 = 0 := by
  rw [depth]

private lemma depth_succ (d v : ℕ) : depth d (v + 1) = depth d (v / d) + 1 := by
  rw [depth]

private lemma depth_eq_zero_iff (d v : ℕ) : depth d v = 0 ↔ v = 0 := by
  cases v with
  | zero => simp [depth_zero]
  | succ v => simp [depth_succ]

private lemma depth_of_ne_zero (d v : ℕ) (hv : v ≠ 0) :
    depth d v = depth d ((v - 1) / d) + 1 := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
  simp [depth_succ]

private lemma depth_parent_add_one {d h : ℕ} (v : Fin (nodeCount d h)) (hv : v.val ≠ 0) :
    depth d v.val = depth d (parent d v).val + 1 := by
  simpa [parent] using depth_of_ne_zero d v.val hv

private lemma depth_le_iff_lt_nodeCount {d : ℕ} (hd : 1 ≤ d) :
    ∀ k v : ℕ, depth d v ≤ k ↔ v < nodeCount d k
  | 0, v => by
    rw [Nat.le_zero, depth_eq_zero_iff, nodeCount_zero, Nat.lt_one_iff]
  | k + 1, 0 => by
    simp [depth_zero, nodeCount_pos]
  | k + 1, v + 1 => by
    rw [depth_succ, Nat.add_le_add_iff_right, depth_le_iff_lt_nodeCount hd k (v / d),
      Nat.div_lt_iff_lt_mul (by omega : 0 < d), nodeCount_succ_eq, mul_comm (nodeCount d k) d]
    omega

private lemma depth_le_h {d h : ℕ} (hd : 1 ≤ d) (v : Fin (nodeCount d h)) :
    depth d v.val ≤ h :=
  (depth_le_iff_lt_nodeCount hd h v.val).2 v.isLt

private lemma isDesc_zero (d u : ℕ) (hu : u ≠ 0) : isDesc d u 0 = false := by
  rw [isDesc]
  simp [hu]

private lemma isDesc_succ (d u v : ℕ) :
    isDesc d u (v + 1) = (decide (u = v + 1) || isDesc d u (v / d)) := by
  rw [isDesc]

private lemma isDesc_of_ne_zero (d u v : ℕ) (hv : v ≠ 0) :
    isDesc d u v = (decide (u = v) || isDesc d u ((v - 1) / d)) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
  simpa using isDesc_succ d u w

private lemma isDesc_eq_parent {d u v : ℕ} (hud : u ≤ d) (hv : v ≠ 0)
    (hp : (v - 1) / d ≠ 0) :
    isDesc d u v = isDesc d u ((v - 1) / d) := by
  rw [isDesc_of_ne_zero d u v hv]
  have hge : d ≤ v - 1 := by
    by_contra hlt
    exact hp (Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt))
  have hne : u ≠ v := by omega
  simp [hne]

private lemma isDesc_of_parent_zero {d u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hp : (v - 1) / d = 0) :
    isDesc d u v = decide (u = v) := by
  rw [isDesc_of_ne_zero d u v hv, hp, isDesc_zero d u hu, Bool.or_false]

private lemma isDesc_disjoint {d : ℕ} (hd : 2 ≤ d) :
    ∀ v : ℕ, ¬ (isDesc d 1 v = true ∧ isDesc d 2 v = true) := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hv : v = 0
    · subst hv
      simp [isDesc_zero]
    · by_cases hp : (v - 1) / d = 0
      · rw [isDesc_of_parent_zero (by omega) hv hp, isDesc_of_parent_zero (by omega) hv hp]
        simp only [decide_eq_true_eq]
        omega
      · rw [isDesc_eq_parent (by omega) hv hp, isDesc_eq_parent (by omega) hv hp]
        exact ih ((v - 1) / d) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))

private lemma child_lt_nodeCount {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    {u : Fin (nodeCount d h)} (hu : depth d u.val < h) (j : Fin d) :
    d * u.val + 1 + j.val < nodeCount d h := by
  have hh1 : h = (h - 1) + 1 := by omega
  have hlt : u.val < nodeCount d (h - 1) :=
    (depth_le_iff_lt_nodeCount hd (h - 1) u.val).1 (by omega)
  have hnc : nodeCount d h = d * nodeCount d (h - 1) + 1 := by
    conv_lhs => rw [hh1]
    exact nodeCount_succ_eq d (h - 1)
  have hj : j.val < d := j.isLt
  have hle : u.val + 1 ≤ nodeCount d (h - 1) := hlt
  nlinarith

private lemma no_child_of_depth_eq {d h : ℕ} (hd : 1 ≤ d)
    {u : Fin (nodeCount d h)} (hu : depth d u.val = h)
    (v : Fin (nodeCount d h)) (hv : v.val ≠ 0) :
    parent d v ≠ u := by
  intro hpeq
  have h1 := depth_parent_add_one v hv
  have h2 := depth_le_h hd v
  rw [hpeq, hu] at h1
  omega

private lemma children_sum_eq {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (u : Fin (nodeCount d h)) (hu : depth d u.val < h) (g : Fin (nodeCount d h) → ℝ) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0 ∧ parent d v = u), g v) =
      ∑ j : Fin d, g ⟨d * u.val + 1 + j.val, child_lt_nodeCount hd hh hu j⟩ := by
  symm
  refine Finset.sum_bij
    (fun (j : Fin d) _ => (⟨d * u.val + 1 + j.val, child_lt_nodeCount hd hh hu j⟩ : Fin (nodeCount d h)))
    ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by omega, ?_⟩
    ext
    simp only [parent]
    have hsub : d * u.val + 1 + j.val - 1 = d * u.val + j.val := by omega
    rw [hsub, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt j.isLt, add_zero]
  · intro j₁ _ j₂ _ heq
    have hval : d * u.val + 1 + j₁.val = d * u.val + 1 + j₂.val := congrArg Fin.val heq
    ext
    omega
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨⟨(v.val - 1) % d, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
    ext
    simp only
    have hpu : (v.val - 1) / d = u.val := congrArg Fin.val hv.2
    have hdm := Nat.div_add_mod (v.val - 1) d
    rw [hpu] at hdm
    omega
  · intro j _
    rfl

private lemma card_subTree_depth {d h u : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (hu1 : 1 ≤ u) (hud : u ≤ d) :
    ∀ k : ℕ, k + 1 ≤ h →
      (Finset.univ.filter fun v : Fin (nodeCount d h) =>
        depth d v.val = k + 1 ∧ isDesc d u v.val = true).card = d ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    have hu_lt : u < nodeCount d h := by
      have h1 : nodeCount d 1 = d + 1 := by simp [nodeCount, Finset.sum_range_succ]; omega
      have h2 : nodeCount d 1 ≤ nodeCount d h := nodeCount_mono hh
      omega
    have hset :
        (Finset.univ.filter fun v : Fin (nodeCount d h) =>
          depth d v.val = 1 ∧ isDesc d u v.val = true) = {⟨u, hu_lt⟩} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro ⟨hd1, hdesc⟩
        have hv0 : v.val ≠ 0 := by
          intro h0; rw [h0, depth_zero] at hd1; omega
        rw [depth_of_ne_zero d v.val hv0] at hd1
        have hp0 : (v.val - 1) / d = 0 := (depth_eq_zero_iff d _).1 (by omega)
        rw [isDesc_of_parent_zero (by omega) hv0 hp0] at hdesc
        simp only [decide_eq_true_eq] at hdesc
        exact hdesc.symm
      · intro hv
        rw [hv]
        have hp0 : (u - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
        refine ⟨?_, ?_⟩
        · rw [depth_of_ne_zero d u (by omega), hp0, depth_zero]
        · rw [isDesc_of_parent_zero (by omega) (by omega) hp0]
          simp
    rw [hset, Finset.card_singleton, pow_zero]
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    set S := Finset.univ.filter fun v : Fin (nodeCount d h) =>
      depth d v.val = k + 1 ∧ isDesc d u v.val = true
    set T := Finset.univ.filter fun v : Fin (nodeCount d h) =>
      depth d v.val = k + 2 ∧ isDesc d u v.val = true
    have hbij : T.card = (S ×ˢ (Finset.univ : Finset (Fin d))).card := by
      symm
      refine Finset.card_bij
        (fun (pj : Fin (nodeCount d h) × Fin d) hpj =>
          (⟨d * pj.1.val + 1 + pj.2.val,
            child_lt_nodeCount (by omega) hh (by
              simp only [Finset.mem_product, S, Finset.mem_filter, Finset.mem_univ, true_and,
                and_true] at hpj
              omega) pj.2⟩ : Fin (nodeCount d h)))
        ?_ ?_ ?_
      · intro ⟨p, j⟩ hpj
        simp only [Finset.mem_product, S, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hpj
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiv : (d * p.val + 1 + j.val - 1) / d = p.val := by
          have hsub : d * p.val + 1 + j.val - 1 = d * p.val + j.val := by omega
          rw [hsub, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt j.isLt, add_zero]
        have hp0 : p.val ≠ 0 := by
          intro h0; rw [h0, depth_zero] at hpj; omega
        refine ⟨?_, ?_⟩
        · rw [depth_of_ne_zero d _ (by omega), hdiv, hpj.1]
        · rw [isDesc_eq_parent hud (by omega) (by rw [hdiv]; exact hp0), hdiv, hpj.2]
      · intro ⟨p₁, j₁⟩ _ ⟨p₂, j₂⟩ _ heq
        have hval : d * p₁.val + 1 + j₁.val = d * p₂.val + 1 + j₂.val := congrArg Fin.val heq
        have hsub : d * p₁.val + j₁.val = d * p₂.val + j₂.val := by omega
        have hp_eq : p₁.val = p₂.val := by
          have h1 := congrArg (· / d) hsub
          simp only [Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt j₁.isLt,
            Nat.div_eq_of_lt j₂.isLt, add_zero] at h1
          exact h1
        have hj_eq : j₁.val = j₂.val := by nlinarith
        exact Prod.ext (Fin.ext hp_eq) (Fin.ext hj_eq)
      · intro v hv
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hv0 : v.val ≠ 0 := by
          intro h0; rw [h0, depth_zero] at hv; omega
        have hdp : depth d (parent d v).val = k + 1 := by
          have := depth_parent_add_one v hv0
          omega
        have hp0 : (parent d v).val ≠ 0 := by
          intro h0; rw [h0, depth_zero] at hdp; omega
        have hdesc_p : isDesc d u (parent d v).val = true := by
          have := isDesc_eq_parent hud hv0 hp0
          simpa [parent, this] using hv.2
        refine ⟨(parent d v, ⟨(v.val - 1) % d, Nat.mod_lt _ (by omega)⟩), ?_, ?_⟩
        · simp only [Finset.mem_product, S, Finset.mem_filter, Finset.mem_univ, true_and,
            and_true]
          exact ⟨hdp, hdesc_p⟩
        · ext
          simp only [parent]
          have hdm := Nat.div_add_mod (v.val - 1) d
          omega
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, hih, pow_succ]

end TreeStructure

/-!
Section 4: Explicit Eigenfunction `f` and Interchange Test Function `F`
-/

section Eigenfunction

private noncomputable def levelVal (d : ℕ) (x : ℝ) (l : ℕ) : ℝ :=
  (d : ℝ) * x ^ (l + 2) - (d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ l

private noncomputable def eigenF (d h : ℕ) (x : ℝ) (v : Fin (nodeCount d h)) : ℝ :=
  if isDesc d 1 v.val then levelVal d x (depth d v.val)
  else if isDesc d 2 v.val then -levelVal d x (depth d v.val)
  else 0

private noncomputable def testF (d h : ℕ) (x : ℝ)
    (σ : Equiv.Perm (Fin (nodeCount d h))) : ℝ :=
  ∑ u : Fin (nodeCount d h), eigenF d h x u * eigenF d h x (σ u)

private lemma levelVal_zero (d : ℕ) (x : ℝ) : levelVal d x 0 = 0 := by
  simp [levelVal]

private lemma levelVal_recurrence {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : x ≠ 0) (l : ℕ) (hl : 1 ≤ l) :
    levelVal d x (l - 1) + (d : ℝ) * levelVal d x (l + 1) =
      ((d : ℝ) * x + 1 / x) * levelVal d x l := by
  cases l with
  | zero => omega
  | succ m =>
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hdx0 : (d : ℝ) * x ≠ 0 := mul_ne_zero hd0 hx
    have hpow0 : ((d : ℝ) * x) ^ m ≠ 0 := pow_ne_zero m hdx0
    unfold levelVal
    simp only [Nat.add_sub_cancel]
    have h1 : x ^ (m + 1 + 2) = x ^ (m + 2) * x := by ring
    have h2 : x ^ (m + 1 + 1 + 2) = x ^ (m + 2) * x ^ 2 := by ring
    have h3 : ((d : ℝ) * x) ^ (m + 1) = ((d : ℝ) * x) ^ m * ((d : ℝ) * x) := pow_succ _ m
    have h4 : ((d : ℝ) * x) ^ (m + 1 + 1) = ((d : ℝ) * x) ^ m * ((d : ℝ) * x) ^ 2 := by ring
    rw [h1, h2, h3, h4]
    field_simp [hx, hd0, hpow0]
    ring

private lemma levelVal_leaf_eq {d h : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : x ≠ 0)
    (hroot : rootPoly d h x = 0) :
    levelVal d x h = levelVal d x (h + 1) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hdx0 : (d : ℝ) * x ≠ 0 := mul_ne_zero hd0 hx
  have hpow0 : ((d : ℝ) * x) ^ (h + 1) ≠ 0 := pow_ne_zero (h + 1) hdx0
  suffices hmul : ((d : ℝ) * x) ^ (h + 1) * (levelVal d x h - levelVal d x (h + 1)) = 0 by
    have := (mul_eq_zero.1 hmul).resolve_left hpow0
    linarith
  have hident :
      ((d : ℝ) * x) ^ (h + 1) * (levelVal d x h - levelVal d x (h + 1)) =
        -(d : ℝ) * x ^ 2 * rootPoly d h x := by
    unfold levelVal rootPoly
    have hp1 : ((d : ℝ) * x) ^ (h + 1) = ((d : ℝ) * x) ^ h * ((d : ℝ) * x) := pow_succ _ h
    have hp2 : ((d : ℝ) * x) ^ h ≠ 0 := pow_ne_zero h hdx0
    have hmulpow : ((d : ℝ) * x) ^ (h + 1) = (d : ℝ) ^ (h + 1) * x ^ (h + 1) := mul_pow _ _ _
    have hleft :
        ((d : ℝ) * x) ^ (h + 1) *
          ((d : ℝ) * x ^ (h + 2) - (d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ h -
            ((d : ℝ) * x ^ (h + 3) - (d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ (h + 1))) =
        ((d : ℝ) * x) ^ (h + 1) * ((d : ℝ) * x ^ (h + 2) - (d : ℝ) * x ^ (h + 3)) -
          (d : ℝ) * x ^ 2 * ((d : ℝ) * x) + (d : ℝ) * x ^ 2 := by
      field_simp [hp2, hdx0]
      rw [hp1]
      ring
    rw [hleft, hmulpow]
    have hx1 : x ^ (h + 1) * x ^ (h + 2) = x ^ 2 * x ^ (2 * h + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hx2 : x ^ (h + 1) * x ^ (h + 3) = x ^ 2 * x ^ (2 * h + 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      (d : ℝ) ^ (h + 1) * x ^ (h + 1) * ((d : ℝ) * x ^ (h + 2) - (d : ℝ) * x ^ (h + 3)) -
          (d : ℝ) * x ^ 2 * ((d : ℝ) * x) + (d : ℝ) * x ^ 2
          = (d : ℝ) * (d : ℝ) ^ (h + 1) * (x ^ (h + 1) * x ^ (h + 2)) -
              (d : ℝ) * (d : ℝ) ^ (h + 1) * (x ^ (h + 1) * x ^ (h + 3)) -
              (d : ℝ) * x ^ 2 * ((d : ℝ) * x) + (d : ℝ) * x ^ 2 := by ring
      _ = (d : ℝ) * (d : ℝ) ^ (h + 1) * (x ^ 2 * x ^ (2 * h + 1)) -
            (d : ℝ) * (d : ℝ) ^ (h + 1) * (x ^ 2 * x ^ (2 * h + 2)) -
            (d : ℝ) * x ^ 2 * ((d : ℝ) * x) + (d : ℝ) * x ^ 2 := by rw [hx1, hx2]
      _ = -(d : ℝ) * x ^ 2 *
            ((d : ℝ) ^ (h + 1) * x ^ (2 * h + 2) - (d : ℝ) ^ (h + 1) * x ^ (2 * h + 1) +
              (d : ℝ) * x - 1) := by ring
  rw [hident, hroot, mul_zero]

private lemma eigenF_root {d h : ℕ} (x : ℝ) (u : Fin (nodeCount d h)) (hu : u.val = 0) :
    eigenF d h x u = 0 := by
  simp [eigenF, hu, isDesc_zero]

private lemma eigenF_lap_vertex {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) {x : ℝ} (hx : x ≠ 0)
    (hroot : rootPoly d h x = 0) (u : Fin (nodeCount d h)) :
    (if u.val ≠ 0 then eigenF d h x u - eigenF d h x (parent d u) else 0) +
      (∑ v ∈ Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0 ∧ parent d v = u),
        (eigenF d h x u - eigenF d h x v)) =
      ((d : ℝ) + 1 - ((d : ℝ) * x + 1 / x)) * eigenF d h x u := by
  by_cases hu0 : u.val = 0
  · have hdu0 : depth d u.val = 0 := by rw [hu0, depth_zero]
    have hlt : depth d u.val < h := by omega
    rw [if_neg (by omega), zero_add, eigenF_root x u hu0, mul_zero]
    rw [children_sum_eq (by omega) hh u hlt]
    have hj_lt : ∀ j : Fin d, j.val + 1 < nodeCount d h := fun j => by
      have := child_lt_nodeCount (by omega) hh hlt j
      rw [hu0] at this
      omega
    have hsum :
        ∑ j : Fin d, (0 - eigenF d h x ⟨d * u.val + 1 + j.val, child_lt_nodeCount (by omega) hh hlt j⟩) =
          -(∑ j : Fin d, eigenF d h x ⟨j.val + 1, hj_lt j⟩) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfin : (⟨d * u.val + 1 + j.val, child_lt_nodeCount (by omega) hh hlt j⟩ :
          Fin (nodeCount d h)) =
          ⟨j.val + 1, hj_lt j⟩ := by
        ext; simp [hu0]; omega
      rw [hfin]; ring
    rw [hsum, neg_eq_zero]
    have hterm : ∀ j : Fin d,
        eigenF d h x ⟨j.val + 1, hj_lt j⟩ =
          if j.val = 0 then levelVal d x 1
          else if j.val = 1 then -levelVal d x 1
          else 0 := by
      intro j
      have hp0 : (j.val + 1 - 1) / d = 0 := by
        simp [Nat.div_eq_of_lt j.isLt]
      have hd1 : depth d (j.val + 1) = 1 := by
        rw [depth_of_ne_zero d _ (by omega), hp0, depth_zero]
      have h1 : isDesc d 1 (j.val + 1) = decide (1 = j.val + 1) :=
        isDesc_of_parent_zero (by omega) (by omega) hp0
      have h2 : isDesc d 2 (j.val + 1) = decide (2 = j.val + 1) :=
        isDesc_of_parent_zero (by omega) (by omega) hp0
      unfold eigenF
      simp only [hd1, h1, h2]
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · by_cases hj1 : j.val = 1
        · simp [hj1]
        · have hne2 : 2 ≠ j.val + 1 := by omega
          simp [hj0, hj1, hne2]
    simp_rw [hterm]
    have hj0 : (⟨0, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    have hj1 : (⟨1, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ hj0]
    have hj1' : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d) :=
      Finset.mem_erase.2 ⟨h01.symm, hj1⟩
    rw [← Finset.add_sum_erase _ _ hj1']
    have hrest :
        ∑ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).erase ⟨1, by omega⟩,
          (if j.val = 0 then levelVal d x 1
           else if j.val = 1 then -levelVal d x 1
           else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne1 : j ≠ ⟨1, by omega⟩ := (Finset.mem_erase.1 hj).1
      have hne0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      have hv0 : j.val ≠ 0 := fun h => hne0 (Fin.ext h)
      have hv1 : j.val ≠ 1 := fun h => hne1 (Fin.ext h)
      simp [hv0, hv1]
    simp [hrest]
  · rw [if_pos hu0]
    set l : ℕ := depth d u.val
    have hl1 : 1 ≤ l := by
      have : depth d u.val ≠ 0 := mt (depth_eq_zero_iff d u.val).1 hu0
      omega
    have hlh : l ≤ h := depth_le_h (by omega) u
    have hdp : depth d (parent d u).val = l - 1 := by
      have := depth_parent_add_one u hu0
      omega
    by_cases h1 : isDesc d 1 u.val = true
    · have hfu : eigenF d h x u = levelVal d x l := by simp [eigenF, h1, l]
      have hfp : eigenF d h x (parent d u) = levelVal d x (l - 1) := by
        by_cases hp0 : (parent d u).val = 0
        · have hl_eq : l = 1 := by
            have := depth_parent_add_one u hu0
            rw [hp0, depth_zero] at this
            exact this
          rw [eigenF_root x (parent d u) hp0, hl_eq, Nat.sub_self, levelVal_zero]
        · have hp1 : isDesc d 1 (parent d u).val = true := by
            have := isDesc_eq_parent (u := 1) (by omega) hu0 hp0
            simpa [parent, this] using h1
          simp [eigenF, hp1, hdp]
      rw [hfu, hfp]
      by_cases hlt : l < h
      · rw [children_sum_eq (by omega) hh u hlt]
        have hchild : ∀ j : Fin d,
            eigenF d h x ⟨d * u.val + 1 + j.val, child_lt_nodeCount (by omega) hh hlt j⟩ =
              levelVal d x (l + 1) := by
          intro j
          have hdiv : (d * u.val + 1 + j.val - 1) / d = u.val := by
            have hsub : d * u.val + 1 + j.val - 1 = d * u.val + j.val := by omega
            rw [hsub, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt j.isLt, add_zero]
          have hd_c : depth d (d * u.val + 1 + j.val) = l + 1 := by
            rw [depth_of_ne_zero d _ (by omega), hdiv]
          have hdesc_c : isDesc d 1 (d * u.val + 1 + j.val) = true := by
            rw [isDesc_eq_parent (u := 1) (by omega) (by omega) (by rw [hdiv]; exact hu0), hdiv, h1]
          simp [eigenF, hdesc_c, hd_c]
        simp_rw [hchild, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hrec := levelVal_recurrence hd hx l hl1
        linarith
      · have hleq : l = h := by omega
        have hempty :
            Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0 ∧ parent d v = u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v _ hcond
          exact no_child_of_depth_eq (by omega) hleq v hcond.1 hcond.2
        rw [hempty, Finset.sum_empty, add_zero]
        have hrec := levelVal_recurrence hd hx h (by omega)
        have hleaf := levelVal_leaf_eq hd hx hroot
        rw [← hleaf] at hrec
        rw [hleq]
        linarith
    · by_cases h2 : isDesc d 2 u.val = true
      · have hfu : eigenF d h x u = -levelVal d x l := by simp [eigenF, h1, h2, l]
        have hfp : eigenF d h x (parent d u) = -levelVal d x (l - 1) := by
          by_cases hp0 : (parent d u).val = 0
          · have hl_eq : l = 1 := by
              have := depth_parent_add_one u hu0
              rw [hp0, depth_zero] at this
              exact this
            rw [eigenF_root x (parent d u) hp0, hl_eq, Nat.sub_self, levelVal_zero, neg_zero]
          · have hp2 : isDesc d 2 (parent d u).val = true := by
              have := isDesc_eq_parent (u := 2) (by omega) hu0 hp0
              simpa [parent, this] using h2
            have hp1 : isDesc d 1 (parent d u).val ≠ true := fun h1p =>
              isDesc_disjoint hd (parent d u).val ⟨h1p, hp2⟩
            simp [eigenF, hp1, hp2, hdp]
        rw [hfu, hfp]
        by_cases hlt : l < h
        · rw [children_sum_eq (by omega) hh u hlt]
          have hchild : ∀ j : Fin d,
              eigenF d h x ⟨d * u.val + 1 + j.val, child_lt_nodeCount (by omega) hh hlt j⟩ =
                -levelVal d x (l + 1) := by
            intro j
            have hdiv : (d * u.val + 1 + j.val - 1) / d = u.val := by
              have hsub : d * u.val + 1 + j.val - 1 = d * u.val + j.val := by omega
              rw [hsub, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt j.isLt, add_zero]
            have hd_c : depth d (d * u.val + 1 + j.val) = l + 1 := by
              rw [depth_of_ne_zero d _ (by omega), hdiv]
            have hdesc_c2 : isDesc d 2 (d * u.val + 1 + j.val) = true := by
              rw [isDesc_eq_parent (u := 2) (by omega) (by omega) (by rw [hdiv]; exact hu0), hdiv, h2]
            have hdesc_c1 : isDesc d 1 (d * u.val + 1 + j.val) ≠ true := fun h1c =>
              isDesc_disjoint hd _ ⟨h1c, hdesc_c2⟩
            simp [eigenF, hdesc_c1, hdesc_c2, hd_c]
          simp_rw [hchild, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hrec := levelVal_recurrence hd hx l hl1
          linarith
        · have hleq : l = h := by omega
          have hempty :
              Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0 ∧ parent d v = u) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v _ hcond
            exact no_child_of_depth_eq (by omega) hleq v hcond.1 hcond.2
          rw [hempty, Finset.sum_empty, add_zero]
          have hrec := levelVal_recurrence hd hx h (by omega)
          have hleaf := levelVal_leaf_eq hd hx hroot
          rw [← hleaf] at hrec
          rw [hleq]
          linarith
      · have hfu : eigenF d h x u = 0 := by simp [eigenF, h1, h2]
        have hfp : eigenF d h x (parent d u) = 0 := by
          by_cases hp0 : (parent d u).val = 0
          · exact eigenF_root x (parent d u) hp0
          · have hp1 : isDesc d 1 (parent d u).val ≠ true := by
              have := isDesc_eq_parent (u := 1) (by omega) hu0 hp0
              simpa [parent, this] using h1
            have hp2 : isDesc d 2 (parent d u).val ≠ true := by
              have := isDesc_eq_parent (u := 2) (by omega) hu0 hp0
              simpa [parent, this] using h2
            simp [eigenF, hp1, hp2]
        have hchildren0 :
            ∑ v ∈ Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0 ∧ parent d v = u),
              (eigenF d h x u - eigenF d h x v) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hp_eq : (v.val - 1) / d = u.val := congrArg Fin.val hv.2
          have hv1 : isDesc d 1 v.val ≠ true := by
            rw [isDesc_eq_parent (u := 1) (by omega) hv.1 (by rw [hp_eq]; exact hu0), hp_eq]
            exact h1
          have hv2 : isDesc d 2 v.val ≠ true := by
            rw [isDesc_eq_parent (u := 2) (by omega) hv.1 (by rw [hp_eq]; exact hu0), hp_eq]
            exact h2
          rw [hfu]
          simp [eigenF, hv1, hv2]
        rw [hchildren0, hfu, hfp]
        ring

private lemma testF_swap_diff (d h : ℕ) (x : ℝ)
    (a b : Fin (nodeCount d h)) (σ : Equiv.Perm (Fin (nodeCount d h))) :
    testF d h x σ - testF d h x ((Equiv.swap a b).trans σ) =
      (eigenF d h x a - eigenF d h x b) * (eigenF d h x (σ a) - eigenF d h x (σ b)) := by
  by_cases hab : a = b
  · subst hab
    simp [Equiv.swap_self]
  · unfold testF
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ u : Fin (nodeCount d h),
        eigenF d h x u * eigenF d h x (σ u) -
          eigenF d h x u * eigenF d h x (((Equiv.swap a b).trans σ) u) =
        if u = a then eigenF d h x a * (eigenF d h x (σ a) - eigenF d h x (σ b))
        else if u = b then eigenF d h x b * (eigenF d h x (σ b) - eigenF d h x (σ a))
        else 0 := by
      intro u
      by_cases hua : u = a
      · subst hua; simp [Equiv.trans_apply, Equiv.swap_apply_left]; ring
      · by_cases hub : u = b
        · subst hub; simp [hua, Equiv.trans_apply, Equiv.swap_apply_right]; ring
        · simp [hua, hub, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hua hub]
    simp_rw [hsplit]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ hb_mem]
    have hrest :
        ∑ u ∈ (Finset.univ.erase a).erase b,
          (if u = a then eigenF d h x a * (eigenF d h x (σ a) - eigenF d h x (σ b))
           else if u = b then eigenF d h x b * (eigenF d h x (σ b) - eigenF d h x (σ a))
           else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hub : u ≠ b := (Finset.mem_erase.1 hu).1
      have hua : u ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1
      simp [hua, hub]
    simp only [↓reduceIte, Ne.symm hab, hrest, add_zero]
    ring

private lemma treeLap_mulVec_testF {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) {x : ℝ} (hx : x ≠ 0)
    (hroot : rootPoly d h x = 0) (σ : Equiv.Perm (Fin (nodeCount d h))) :
    ((treeLap d h).mulVec (testF d h x)) σ =
      ((d : ℝ) + 1 - ((d : ℝ) * x + 1 / x)) * testF d h x σ := by
  have h1 :
      ((treeLap d h).mulVec (testF d h x)) σ =
        ∑ v : Fin (nodeCount d h),
          if v.val ≠ 0 then
            (eigenF d h x v - eigenF d h x (parent d v)) *
              (eigenF d h x (σ v) - eigenF d h x (σ (parent d v)))
          else 0 := by
    simp only [Matrix.mulVec, dotProduct, treeLap, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v.val ≠ 0
    · rw [if_pos hv, if_pos hv]
      simp only [edgeLap, swapMat, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [testF_swap_diff d h x v (parent d v) σ]
      ring
    · simp [hv]
  rw [h1]
  have h2 :
      (∑ v : Fin (nodeCount d h),
        if v.val ≠ 0 then
          (eigenF d h x v - eigenF d h x (parent d v)) *
            (eigenF d h x (σ v) - eigenF d h x (σ (parent d v)))
        else 0) =
      (∑ u : Fin (nodeCount d h),
        (if u.val ≠ 0 then eigenF d h x u - eigenF d h x (parent d u) else 0) *
          eigenF d h x (σ u)) +
      (∑ u : Fin (nodeCount d h),
        (∑ v ∈ Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0 ∧ parent d v = u),
          (eigenF d h x u - eigenF d h x v)) * eigenF d h x (σ u)) := by
    have hsplit : ∀ v : Fin (nodeCount d h),
        (if v.val ≠ 0 then
          (eigenF d h x v - eigenF d h x (parent d v)) *
            (eigenF d h x (σ v) - eigenF d h x (σ (parent d v)))
        else 0) =
        (if v.val ≠ 0 then eigenF d h x v - eigenF d h x (parent d v) else 0) *
          eigenF d h x (σ v) +
        (if v.val ≠ 0 then
          (eigenF d h x (parent d v) - eigenF d h x v) * eigenF d h x (σ (parent d v))
        else 0) := by
      intro v
      by_cases hv : v.val ≠ 0
      · simp [hv]; ring
      · simp [hv]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    have hgroup :
        (∑ u : Fin (nodeCount d h),
          (∑ v ∈ Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0 ∧ parent d v = u),
            (eigenF d h x u - eigenF d h x v)) * eigenF d h x (σ u)) =
        ∑ u : Fin (nodeCount d h),
          ∑ v : Fin (nodeCount d h),
            if v.val ≠ 0 ∧ parent d v = u then
              (eigenF d h x (parent d v) - eigenF d h x v) * eigenF d h x (σ (parent d v))
            else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hcond : v.val ≠ 0 ∧ parent d v = u
      · simp [hcond]
      · simp [hcond]
    rw [hgroup, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v.val ≠ 0
    · simp [hv]
    · simp [hv]
  rw [h2, ← Finset.sum_add_distrib]
  calc
    ∑ u : Fin (nodeCount d h),
        ((if u.val ≠ 0 then eigenF d h x u - eigenF d h x (parent d u) else 0) *
            eigenF d h x (σ u) +
          (∑ v ∈ Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0 ∧ parent d v = u),
            (eigenF d h x u - eigenF d h x v)) * eigenF d h x (σ u))
        = ∑ u : Fin (nodeCount d h),
            (((if u.val ≠ 0 then eigenF d h x u - eigenF d h x (parent d u) else 0) +
              ∑ v ∈ Finset.univ.filter (fun v : Fin (nodeCount d h) => v.val ≠ 0 ∧ parent d v = u),
                (eigenF d h x u - eigenF d h x v)) * eigenF d h x (σ u)) := by
          refine Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ u : Fin (nodeCount d h),
          (((d : ℝ) + 1 - ((d : ℝ) * x + 1 / x)) * eigenF d h x u) * eigenF d h x (σ u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [eigenF_lap_vertex hd hh hx hroot u]
    _ = ((d : ℝ) + 1 - ((d : ℝ) * x + 1 / x)) * testF d h x σ := by
          unfold testF
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring

private lemma transition_nonneg {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (σ τ : Equiv.Perm (Fin (nodeCount d h))) :
    0 ≤ transition d h σ τ := by
  have hn2 : 2 ≤ nodeCount d h := two_le_nodeCount hd hh
  have hden : (0 : ℝ) < 2 * ((nodeCount d h : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (nodeCount d h : ℝ) := by exact_mod_cast hn2
    linarith
  unfold transition
  refine add_nonneg (by split_ifs <;> norm_num) ?_
  refine div_nonneg ?_ hden.le
  exact Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num

private lemma swap_trans_eq_iff {V : Type*} [DecidableEq V] (a b : V)
    (σ τ : Equiv.Perm V) :
    (Equiv.swap a b).trans σ = τ ↔ (Equiv.swap a b).trans τ = σ := by
  have hinv : ∀ (σ' τ' : Equiv.Perm V), (Equiv.swap a b).trans σ' = τ' →
      (Equiv.swap a b).trans τ' = σ' := by
    intro σ' τ' h
    rw [← h]
    ext v
    simp [Equiv.trans_apply]
  exact ⟨hinv σ τ, hinv τ σ⟩

private lemma transition_symm (d h : ℕ) (σ τ : Equiv.Perm (Fin (nodeCount d h))) :
    transition d h σ τ = transition d h τ σ := by
  unfold transition
  congr 1
  · by_cases hst : σ = τ <;> simp [hst, eq_comm]
  · congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [swap_trans_eq_iff]

private lemma card_nonroot (d h : ℕ) :
    (Finset.univ.filter fun v : Fin (nodeCount d h) => v.val ≠ 0).card = nodeCount d h - 1 := by
  have h0 : (⟨0, nodeCount_pos d h⟩ : Fin (nodeCount d h)) ∈ (Finset.univ : Finset _) :=
    Finset.mem_univ _
  have heq : (Finset.univ.filter fun v : Fin (nodeCount d h) => v.val ≠ 0) =
      Finset.univ.erase ⟨0, nodeCount_pos d h⟩ := by
    ext v
    simp [Fin.ext_iff]
  rw [heq, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin]

private lemma transition_row_sum {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (σ : Equiv.Perm (Fin (nodeCount d h))) :
    ∑ τ, transition d h σ τ = 1 := by
  have hn2 : 2 ≤ nodeCount d h := two_le_nodeCount hd hh
  have hn1 : (nodeCount d h : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (nodeCount d h : ℝ) := by exact_mod_cast hn2
    linarith
  unfold transition
  rw [Finset.sum_add_distrib]
  have h1 : ∑ τ : Equiv.Perm (Fin (nodeCount d h)), (if σ = τ then (1 : ℝ) / 2 else 0) = 1 / 2 := by
    simp
  have h2 :
      (∑ τ : Equiv.Perm (Fin (nodeCount d h)),
        (∑ v : Fin (nodeCount d h),
          if v.val ≠ 0 ∧ (Equiv.swap v (parent d v)).trans σ = τ then (1 : ℝ) else 0) /
          (2 * ((nodeCount d h : ℝ) - 1))) = 1 / 2 := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner :
        (∑ v : Fin (nodeCount d h),
          ∑ τ : Equiv.Perm (Fin (nodeCount d h)),
            if v.val ≠ 0 ∧ (Equiv.swap v (parent d v)).trans σ = τ then (1 : ℝ) else 0) =
          (nodeCount d h : ℝ) - 1 := by
      have hite : ∀ v : Fin (nodeCount d h),
          (∑ τ : Equiv.Perm (Fin (nodeCount d h)),
            if v.val ≠ 0 ∧ (Equiv.swap v (parent d v)).trans σ = τ then (1 : ℝ) else 0) =
            if v.val ≠ 0 then 1 else 0 := by
        intro v
        by_cases hv : v.val ≠ 0
        · simp [hv]
        · simp [hv]
      simp_rw [hite]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_nonroot,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [hinner]
    field_simp [hn1]
  linarith

private lemma transition_col_sum {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (τ : Equiv.Perm (Fin (nodeCount d h))) :
    ∑ σ, transition d h σ τ = 1 := by
  simp_rw [transition_symm d h _ τ]
  exact transition_row_sum hd hh τ

private lemma transition_eigen_testF {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) {x : ℝ} (hx : x ≠ 0)
    (hroot : rootPoly d h x = 0) (σ : Equiv.Perm (Fin (nodeCount d h))) :
    ∑ τ, transition d h σ τ * testF d h x τ =
      (1 - ((d : ℝ) + 1 - ((d : ℝ) * x + 1 / x)) / (2 * ((nodeCount d h : ℝ) - 1))) *
        testF d h x σ := by
  have hmul : ∑ τ, transition d h σ τ * testF d h x τ =
      ((transition d h).mulVec (testF d h x)) σ := rfl
  rw [hmul, transition_eq_one_sub_treeLap d h hd hh]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [treeLap_mulVec_testF hd hh hx hroot σ]
  ring

private lemma transition_jump_var_eq {d h : ℕ} (x : ℝ)
    (σ : Equiv.Perm (Fin (nodeCount d h))) :
    ∑ τ, transition d h σ τ * (testF d h x τ - testF d h x σ) ^ 2 =
      (∑ v : Fin (nodeCount d h),
        if v.val ≠ 0 then
          ((eigenF d h x v - eigenF d h x (parent d v)) *
            (eigenF d h x (σ v) - eigenF d h x (σ (parent d v)))) ^ 2
        else 0) / (2 * ((nodeCount d h : ℝ) - 1)) := by
  unfold transition
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h1 :
      ∑ τ : Equiv.Perm (Fin (nodeCount d h)),
        (if σ = τ then (1 : ℝ) / 2 else 0) * (testF d h x τ - testF d h x σ) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hst : σ = τ
    · subst hst; simp
    · simp [hst]
  rw [h1, zero_add]
  have h2 :
      (∑ τ : Equiv.Perm (Fin (nodeCount d h)),
        (∑ v : Fin (nodeCount d h),
          if v.val ≠ 0 ∧ (Equiv.swap v (parent d v)).trans σ = τ then (1 : ℝ) else 0) /
          (2 * ((nodeCount d h : ℝ) - 1)) * (testF d h x τ - testF d h x σ) ^ 2) =
      (∑ v : Fin (nodeCount d h),
        ∑ τ : Equiv.Perm (Fin (nodeCount d h)),
          (if v.val ≠ 0 ∧ (Equiv.swap v (parent d v)).trans σ = τ then (1 : ℝ) else 0) *
            (testF d h x τ - testF d h x σ) ^ 2) / (2 * ((nodeCount d h : ℝ) - 1)) := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h2]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v.val ≠ 0
  · simp [hv]
    have hdiff := testF_swap_diff d h x v (parent d v) σ
    have hneg : testF d h x ((Equiv.swap v (parent d v)).trans σ) - testF d h x σ =
        -(eigenF d h x v - eigenF d h x (parent d v)) *
          (eigenF d h x (σ v) - eigenF d h x (σ (parent d v))) := by linarith
    rw [hneg]
    ring
  · simp [hv]

end Eigenfunction

/-!
Section 5: Quantitative Bounds on `f`, `F(1)`, `R`, and `γ`
-/

section Quantitative

private lemma abs_levelVal_le {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx0 : 3 / 4 ≤ x) (hx1 : x ≤ 1)
    (l : ℕ) : |levelVal d x l| ≤ (d : ℝ) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hx_pos : 0 < x := by linarith
  have hdx_ge1 : (1 : ℝ) ≤ (d : ℝ) * x := by nlinarith
  have hT1_nonneg : 0 ≤ (d : ℝ) * x ^ (l + 2) := by positivity
  have hT1_le : (d : ℝ) * x ^ (l + 2) ≤ (d : ℝ) := by
    have : x ^ (l + 2) ≤ 1 := pow_le_one₀ hx_pos.le hx1
    nlinarith
  have hT2_nonneg : 0 ≤ (d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ l := by positivity
  have hT2_le : (d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ l ≤ (d : ℝ) := by
    have hpow : (1 : ℝ) ≤ ((d : ℝ) * x) ^ l := one_le_pow₀ hdx_ge1
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx_pos.le hx1
    rw [div_le_iff₀ (by positivity : 0 < ((d : ℝ) * x) ^ l)]
    nlinarith
  unfold levelVal
  rw [abs_le]
  constructor <;> linarith

private lemma abs_eigenF_le {d h : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx0 : 3 / 4 ≤ x) (hx1 : x ≤ 1)
    (v : Fin (nodeCount d h)) : |eigenF d h x v| ≤ (d : ℝ) := by
  unfold eigenF
  split_ifs
  · exact abs_levelVal_le hd hx0 hx1 _
  · rw [abs_neg]; exact abs_levelVal_le hd hx0 hx1 _
  · rw [abs_zero]; positivity

private lemma alpha_le_four_thirds {d h : ℕ} (hd : 2 ≤ d) (hh : 7 ≤ h) {x : ℝ}
    (hlow : 1 - x ≤ ((d : ℝ) - 1) / (d : ℝ) ^ (h + 1) +
      2 * ((d : ℝ) - 1) ^ 2 * (2 * (h : ℝ) + 1) / ((d : ℝ) ^ (h + 1)) ^ 2) :
    1 - x ≤ 4 / 3 * ((d : ℝ) - 1) / (d : ℝ) ^ (h + 1) := by
  set c : ℝ := (d : ℝ) - 1
  set D : ℝ := (d : ℝ) ^ (h + 1)
  have hc_pos : 0 < c := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hD_pos : 0 < D := by positivity
  have h6 : 6 * c * (2 * (h : ℝ) + 1) ≤ D := six_mul_c_le_D hd hh
  have hK : 2 * c ^ 2 * (2 * (h : ℝ) + 1) / D ^ 2 ≤ c / (3 * D) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hD_pos) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h6 (mul_nonneg hc_pos.le hD_pos.le)
    linarith
  have hadd : c / D + c / (3 * D) = 4 / 3 * c / D := by ring
  linarith

private lemma x_pow_h_add_two_ge {d h : ℕ} (hd : 2 ≤ d) (hh : 7 ≤ h) {x : ℝ}
    (hlow : 1 - x ≤ ((d : ℝ) - 1) / (d : ℝ) ^ (h + 1) +
      2 * ((d : ℝ) - 1) ^ 2 * (2 * (h : ℝ) + 1) / ((d : ℝ) ^ (h + 1)) ^ 2) :
    (6 : ℝ) / 7 ≤ x ^ (h + 2) := by
  set c : ℝ := (d : ℝ) - 1
  set D : ℝ := (d : ℝ) ^ (h + 1)
  have hc_pos : 0 < c := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hD_pos : 0 < D := by positivity
  have h6 : 6 * c * (2 * (h : ℝ) + 1) ≤ D := six_mul_c_le_D hd hh
  have hα_le : 1 - x ≤ 4 / 3 * c / D := alpha_le_four_thirds hd hh hlow
  have hα_le1 : 1 - x ≤ 1 := by
    have h2h : (15 : ℝ) ≤ 2 * (h : ℝ) + 1 := by
      have : (7 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    have : 4 / 3 * c / D ≤ 1 := by
      rw [div_le_one hD_pos]
      nlinarith
    linarith
  have hbern := one_sub_mul_le_pow_sub hα_le1 (h + 2)
  have hsub : 1 - (1 - x) = x := by ring
  rw [hsub] at hbern
  have hmul : ((h + 2 : ℕ) : ℝ) * (1 - x) ≤ 1 / 7 := by
    have hh_ge : (7 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hcast : ((h + 2 : ℕ) : ℝ) = (h : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    have h1 : ((h : ℝ) + 2) * (1 - x) ≤ ((h : ℝ) + 2) * (4 / 3 * c / D) :=
      mul_le_mul_of_nonneg_left hα_le (by positivity)
    have h2 : ((h : ℝ) + 2) * (4 / 3 * c / D) ≤ 1 / 7 := by
      rw [mul_div_assoc', div_le_iff₀ hD_pos]
      have h3 : 7 * ((h : ℝ) + 2) * (4 / 3) ≤ 6 * (2 * (h : ℝ) + 1) := by linarith
      nlinarith
    linarith
  linarith

private lemma x_ge_three_fourths {d h : ℕ} (hd : 2 ≤ d) (hh : 7 ≤ h) {x : ℝ}
    (hlow : 1 - x ≤ ((d : ℝ) - 1) / (d : ℝ) ^ (h + 1) +
      2 * ((d : ℝ) - 1) ^ 2 * (2 * (h : ℝ) + 1) / ((d : ℝ) ^ (h + 1)) ^ 2)
    (hx_le : x ≤ 1) :
    (3 : ℝ) / 4 ≤ x := by
  have hpow := x_pow_h_add_two_ge hd hh hlow
  have hx_nonneg : 0 ≤ x := by
    set c : ℝ := (d : ℝ) - 1
    set D : ℝ := (d : ℝ) ^ (h + 1)
    have hc_pos : 0 < c := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hD_pos : 0 < D := by positivity
    have h6 : 6 * c * (2 * (h : ℝ) + 1) ≤ D := six_mul_c_le_D hd hh
    have hα_le : 1 - x ≤ 4 / 3 * c / D := alpha_le_four_thirds hd hh hlow
    have h2h : (15 : ℝ) ≤ 2 * (h : ℝ) + 1 := by
      have : (7 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    have hcD : 4 / 3 * c / D ≤ 1 / 2 := by
      rw [div_le_iff₀ hD_pos]
      nlinarith
    linarith
  have hle : x ^ (h + 2) ≤ x := by
    calc
      x ^ (h + 2) ≤ x ^ 1 := pow_le_pow_of_le_one hx_nonneg hx_le (by omega)
      _ = x := pow_one x
  linarith

private lemma levelVal_h_ge {d h : ℕ} (hd : 2 ≤ d) (hh : 7 ≤ h) {x : ℝ}
    (hlow : 1 - x ≤ ((d : ℝ) - 1) / (d : ℝ) ^ (h + 1) +
      2 * ((d : ℝ) - 1) ^ 2 * (2 * (h : ℝ) + 1) / ((d : ℝ) ^ (h + 1)) ^ 2)
    (hx_le : x ≤ 1) :
    (3 : ℝ) / 4 * (d : ℝ) ≤ levelVal d x h := by
  have hx34 : (3 : ℝ) / 4 ≤ x := x_ge_three_fourths hd hh hlow hx_le
  have hxpow : (6 : ℝ) / 7 ≤ x ^ (h + 2) := x_pow_h_add_two_ge hd hh hlow
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdx : (3 : ℝ) / 2 ≤ (d : ℝ) * x := by nlinarith
  have hdx_pow : (16 : ℝ) ≤ ((d : ℝ) * x) ^ h := by
    calc
      (16 : ℝ) ≤ ((3 : ℝ) / 2) ^ 7 := by norm_num
      _ ≤ ((3 : ℝ) / 2) ^ h := pow_le_pow_right₀ (by norm_num) hh
      _ ≤ ((d : ℝ) * x) ^ h := pow_le_pow_left₀ (by norm_num) hdx h
  have hT2 : (d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ h ≤ (d : ℝ) / 16 := by
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hx_le
    rw [div_le_div_iff₀ (by positivity : 0 < ((d : ℝ) * x) ^ h) (by norm_num : (0 : ℝ) < 16)]
    nlinarith
  unfold levelVal
  nlinarith

private lemma testF_refl_ge {d h : ℕ} (hd : 2 ≤ d) (hh : 7 ≤ h) {x : ℝ}
    (hlow : 1 - x ≤ ((d : ℝ) - 1) / (d : ℝ) ^ (h + 1) +
      2 * ((d : ℝ) - 1) ^ 2 * (2 * (h : ℝ) + 1) / ((d : ℝ) ^ (h + 1)) ^ 2)
    (hx_le : x ≤ 1) :
    (d : ℝ) * (nodeCount d h : ℝ) / 2 ≤ testF d h x (Equiv.refl _) := by
  have hval : (3 : ℝ) / 4 * (d : ℝ) ≤ levelVal d x h := levelVal_h_ge hd hh hlow hx_le
  have hval_sq : (9 : ℝ) / 16 * (d : ℝ) ^ 2 ≤ (levelVal d x h) ^ 2 := by nlinarith
  set L1 := Finset.univ.filter fun v : Fin (nodeCount d h) =>
    depth d v.val = h ∧ isDesc d 1 v.val = true
  set L2 := Finset.univ.filter fun v : Fin (nodeCount d h) =>
    depth d v.val = h ∧ isDesc d 2 v.val = true
  have hdisj : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [L1, L2, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact isDesc_disjoint hd v.val ⟨hv1.2, hv2.2⟩
  have hcard1 : L1.card = d ^ (h - 1) := by
    have := card_subTree_depth hd (by omega : 1 ≤ h) (u := 1) (by omega) (by omega) (h - 1) (by omega)
    simpa [L1, show h - 1 + 1 = h by omega] using this
  have hcard2 : L2.card = d ^ (h - 1) := by
    have := card_subTree_depth hd (by omega : 1 ≤ h) (u := 2) (by omega) (by omega) (h - 1) (by omega)
    simpa [L2, show h - 1 + 1 = h by omega] using this
  have hsum_ge :
      ∑ v ∈ L1 ∪ L2, (eigenF d h x v) ^ 2 ≤ testF d h x (Equiv.refl _) := by
    unfold testF
    simp_rw [Equiv.refl_apply, ← sq]
    exact Finset.sum_le_univ_sum_of_nonneg fun v => sq_nonneg _
  have hL1 : ∑ v ∈ L1, (eigenF d h x v) ^ 2 = (L1.card : ℝ) * (levelVal d x h) ^ 2 := by
    have hcongr : ∀ v ∈ L1, (eigenF d h x v) ^ 2 = (levelVal d x h) ^ 2 := by
      intro v hv
      simp only [L1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp [eigenF, hv.1, hv.2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hL2 : ∑ v ∈ L2, (eigenF d h x v) ^ 2 = (L2.card : ℝ) * (levelVal d x h) ^ 2 := by
    have hcongr : ∀ v ∈ L2, (eigenF d h x v) ^ 2 = (levelVal d x h) ^ 2 := by
      intro v hv
      simp only [L2, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have h1 : isDesc d 1 v.val ≠ true := fun h1v => isDesc_disjoint hd v.val ⟨h1v, hv.2⟩
      simp [eigenF, h1, hv.1, hv.2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_union hdisj, hL1, hL2, hcard1, hcard2] at hsum_ge
  have hpow : (d : ℝ) ^ (h - 1) * (d : ℝ) ^ 2 = (d : ℝ) ^ (h + 1) := by
    rw [← pow_add]; congr 1; omega
  have hmul_eq : ((d : ℝ) - 1) * (nodeCount d h : ℝ) + 1 = (d : ℝ) ^ (h + 1) := by
    have hnat := mul_nodeCount_eq d h hd
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hd1]
    exact_mod_cast hnat
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD_ge : (d : ℝ) * (nodeCount d h : ℝ) / 2 ≤ (d : ℝ) ^ (h + 1) := by
    have hn_nonneg : (0 : ℝ) ≤ (nodeCount d h : ℝ) := by positivity
    nlinarith
  have hpow_nonneg : (0 : ℝ) ≤ ((d ^ (h - 1) : ℕ) : ℝ) := by positivity
  have hcast_pow : ((d ^ (h - 1) : ℕ) : ℝ) = (d : ℝ) ^ (h - 1) := by push_cast; rfl
  rw [hcast_pow] at hsum_ge
  have hstep :
      (9 : ℝ) / 8 * (d : ℝ) ^ (h + 1) ≤
        (d : ℝ) ^ (h - 1) * (levelVal d x h) ^ 2 + (d : ℝ) ^ (h - 1) * (levelVal d x h) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hval_sq (by positivity : 0 ≤ (d : ℝ) ^ (h - 1))
    nlinarith [hpow]
  have hD_pos : (0 : ℝ) < (d : ℝ) ^ (h + 1) := by positivity
  linarith

private lemma abs_levelVal_diff_le {d h : ℕ} (hd : 2 ≤ d) (hh : 7 ≤ h) {x : ℝ}
    (hlow : 1 - x ≤ ((d : ℝ) - 1) / (d : ℝ) ^ (h + 1) +
      2 * ((d : ℝ) - 1) ^ 2 * (2 * (h : ℝ) + 1) / ((d : ℝ) ^ (h + 1)) ^ 2)
    (hx_le : x ≤ 1) {l : ℕ} (hl : l < h) :
    |levelVal d x l - levelVal d x (l + 1)| ≤ 3 * (d : ℝ) / (d : ℝ) ^ l := by
  have hx34 : (3 : ℝ) / 4 ≤ x := x_ge_three_fourths hd hh hlow hx_le
  have hx_pos : 0 < x := by linarith
  have hxpow : (6 : ℝ) / 7 ≤ x ^ (h + 2) := x_pow_h_add_two_ge hd hh hlow
  have hxl : (1 : ℝ) / 2 ≤ x ^ l := by
    have : x ^ (h + 2) ≤ x ^ l := pow_le_pow_of_le_one hx_pos.le hx_le (by omega)
    linarith
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdx_gt1 : (1 : ℝ) < (d : ℝ) * x := by nlinarith
  set c : ℝ := (d : ℝ) - 1
  set D : ℝ := (d : ℝ) ^ (h + 1)
  have hc_pos : 0 < c := by linarith
  have hD_pos : 0 < D := by positivity
  have h6 : 6 * c * (2 * (h : ℝ) + 1) ≤ D := six_mul_c_le_D hd hh
  have hα_le : 1 - x ≤ 4 / 3 * c / D := alpha_le_four_thirds hd hh hlow
  have hdiff :
      levelVal d x l - levelVal d x (l + 1) =
        (d : ℝ) * x ^ (l + 2) * (1 - x) -
          ((d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ l) * (1 - 1 / ((d : ℝ) * x)) := by
    unfold levelVal
    rw [pow_succ ((d : ℝ) * x) l, pow_succ x (l + 2)]
    field_simp [show (d : ℝ) * x ≠ 0 by linarith, pow_ne_zero l (show (d : ℝ) * x ≠ 0 by linarith)]
    ring
  rw [hdiff]
  have htri := abs_sub ((d : ℝ) * x ^ (l + 2) * (1 - x))
    (((d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ l) * (1 - 1 / ((d : ℝ) * x)))
  have hT1_nonneg : 0 ≤ (d : ℝ) * x ^ (l + 2) * (1 - x) := by
    exact mul_nonneg (by positivity) (by linarith)
  have hT2_nonneg : 0 ≤ ((d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ l) * (1 - 1 / ((d : ℝ) * x)) := by
    refine mul_nonneg (by positivity) ?_
    have : 1 / ((d : ℝ) * x) ≤ 1 := (div_le_one (by linarith)).2 hdx_gt1.le
    linarith
  rw [abs_of_nonneg hT1_nonneg, abs_of_nonneg hT2_nonneg] at htri
  have hT1_le : (d : ℝ) * x ^ (l + 2) * (1 - x) ≤ (d : ℝ) / (d : ℝ) ^ l := by
    have hxl2 : x ^ (l + 2) ≤ 1 := pow_le_one₀ hx_pos.le hx_le
    have h1 : (d : ℝ) * x ^ (l + 2) * (1 - x) ≤ (d : ℝ) * (4 / 3 * c / D) := by
      have hdx_le : (d : ℝ) * x ^ (l + 2) ≤ (d : ℝ) := by nlinarith
      exact mul_le_mul hdx_le hα_le (by linarith) (by positivity)
    have hdl_le : (d : ℝ) ^ l * (d : ℝ) ^ 2 ≤ D := by
      dsimp only [D]
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : (d : ℝ) * (4 / 3 * c / D) ≤ (d : ℝ) / (d : ℝ) ^ l := by
      rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by positivity : 0 < (d : ℝ) ^ l)]
      have h43 : 4 / 3 * c ≤ (d : ℝ) ^ 2 := by nlinarith
      calc
        (d : ℝ) * (4 / 3 * c) * (d : ℝ) ^ l
            = (d : ℝ) * ((d : ℝ) ^ l * (4 / 3 * c)) := by ring
        _ ≤ (d : ℝ) * ((d : ℝ) ^ l * (d : ℝ) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left h43 (by positivity)
        _ ≤ (d : ℝ) * D := mul_le_mul_of_nonneg_left hdl_le (by positivity)
    linarith
  have hT2_le : ((d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ l) * (1 - 1 / ((d : ℝ) * x)) ≤
      2 * (d : ℝ) / (d : ℝ) ^ l := by
    have hfac : 1 - 1 / ((d : ℝ) * x) ≤ 1 := by
      have : 0 < 1 / ((d : ℝ) * x) := by positivity
      linarith
    have h1 : ((d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ l) * (1 - 1 / ((d : ℝ) * x)) ≤
        (d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ l := by
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ l by positivity]
    have h2 : (d : ℝ) * x ^ 2 / ((d : ℝ) * x) ^ l ≤ 2 * (d : ℝ) / (d : ℝ) ^ l := by
      rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx_pos.le hx_le
      calc
        (d : ℝ) * x ^ 2 * (d : ℝ) ^ l
            ≤ (d : ℝ) * 1 * (d : ℝ) ^ l := by
              nlinarith [show (0 : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ l by positivity]
        _ = 2 * (d : ℝ) * ((d : ℝ) ^ l * (1 / 2)) := by ring
        _ ≤ 2 * (d : ℝ) * ((d : ℝ) ^ l * x ^ l) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hxl (by positivity)
    linarith
  have hadd : (d : ℝ) / (d : ℝ) ^ l + 2 * (d : ℝ) / (d : ℝ) ^ l = 3 * (d : ℝ) / (d : ℝ) ^ l := by
    ring
  linarith

private lemma jump_var_le {d h : ℕ} (hd : 2 ≤ d) (hh : 7 ≤ h) {x : ℝ}
    (hlow : 1 - x ≤ ((d : ℝ) - 1) / (d : ℝ) ^ (h + 1) +
      2 * ((d : ℝ) - 1) ^ 2 * (2 * (h : ℝ) + 1) / ((d : ℝ) ^ (h + 1)) ^ 2)
    (hx_le : x ≤ 1) (σ : Equiv.Perm (Fin (nodeCount d h))) :
    ∑ τ, transition d h σ τ * (testF d h x τ - testF d h x σ) ^ 2 ≤
      72 * (d : ℝ) ^ 4 / ((nodeCount d h : ℝ) - 1) := by
  rw [transition_jump_var_eq]
  have hn2 : 2 ≤ nodeCount d h := two_le_nodeCount hd (by omega)
  have hden_pos : (0 : ℝ) < (nodeCount d h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (nodeCount d h : ℝ) := by exact_mod_cast hn2
    linarith
  have hx34 : (3 : ℝ) / 4 ≤ x := x_ge_three_fourths hd hh hlow hx_le
  have hnum_le :
      (∑ v : Fin (nodeCount d h),
        if v.val ≠ 0 then
          ((eigenF d h x v - eigenF d h x (parent d v)) *
            (eigenF d h x (σ v) - eigenF d h x (σ (parent d v)))) ^ 2
        else 0) ≤ 144 * (d : ℝ) ^ 4 := by
    -- Partition non-zero vertices in subTree 1 ∪ subTree 2 by depth of parent
    have hterm_le : ∀ v : Fin (nodeCount d h),
        (if v.val ≠ 0 then
          ((eigenF d h x v - eigenF d h x (parent d v)) *
            (eigenF d h x (σ v) - eigenF d h x (σ (parent d v)))) ^ 2
        else 0) ≤
        if v.val ≠ 0 ∧ (isDesc d 1 v.val = true ∨ isDesc d 2 v.val = true) then
          36 * (d : ℝ) ^ 4 / (d : ℝ) ^ (2 * depth d (parent d v).val)
        else 0 := by
      intro v
      by_cases hv : v.val ≠ 0
      · by_cases hdesc : isDesc d 1 v.val = true ∨ isDesc d 2 v.val = true
        · rw [if_pos hv, if_pos ⟨hv, hdesc⟩]
          set l := depth d (parent d v).val
          have hdv : depth d v.val = l + 1 := depth_parent_add_one v hv
          have hlh : l < h := by
            have := depth_le_h (by omega) v
            omega
          have hdiff_eq : |eigenF d h x v - eigenF d h x (parent d v)| =
              |levelVal d x l - levelVal d x (l + 1)| := by
            rcases hdesc with h1 | h2
            · have hfv : eigenF d h x v = levelVal d x (l + 1) := by simp [eigenF, h1, hdv]
              have hfp : eigenF d h x (parent d v) = levelVal d x l := by
                by_cases hp0 : (parent d v).val = 0
                · have hl0 : l = 0 := by simp [l, hp0, depth_zero]
                  rw [eigenF_root x (parent d v) hp0, hl0, levelVal_zero]
                · have hp1 : isDesc d 1 (parent d v).val = true := by
                    have := isDesc_eq_parent (u := 1) (by omega) hv hp0
                    simpa [parent, this] using h1
                  simp [eigenF, hp1, l]
              rw [hfv, hfp, abs_sub_comm]
            · have h1 : isDesc d 1 v.val ≠ true := fun h1v => isDesc_disjoint hd v.val ⟨h1v, h2⟩
              have hfv : eigenF d h x v = -levelVal d x (l + 1) := by simp [eigenF, h1, h2, hdv]
              have hfp : eigenF d h x (parent d v) = -levelVal d x l := by
                by_cases hp0 : (parent d v).val = 0
                · have hl0 : l = 0 := by simp [l, hp0, depth_zero]
                  rw [eigenF_root x (parent d v) hp0, hl0, levelVal_zero, neg_zero]
                · have hp2 : isDesc d 2 (parent d v).val = true := by
                    have := isDesc_eq_parent (u := 2) (by omega) hv hp0
                    simpa [parent, this] using h2
                  have hp1 : isDesc d 1 (parent d v).val ≠ true := fun h1p =>
                    isDesc_disjoint hd (parent d v).val ⟨h1p, hp2⟩
                  simp [eigenF, hp1, hp2, l]
              rw [hfv, hfp]
              have : -levelVal d x (l + 1) - -levelVal d x l = levelVal d x l - levelVal d x (l + 1) := by
                ring
              rw [this]
          have h1 : |eigenF d h x v - eigenF d h x (parent d v)| ≤ 3 * (d : ℝ) / (d : ℝ) ^ l := by
            rw [hdiff_eq]
            exact abs_levelVal_diff_le hd hh hlow hx_le hlh
          have h2 : |eigenF d h x (σ v) - eigenF d h x (σ (parent d v))| ≤ 2 * (d : ℝ) := by
            calc
              |eigenF d h x (σ v) - eigenF d h x (σ (parent d v))|
                  ≤ |eigenF d h x (σ v)| + |eigenF d h x (σ (parent d v))| := abs_sub _ _
              _ ≤ (d : ℝ) + (d : ℝ) := add_le_add (abs_eigenF_le hd hx34 hx_le _)
                    (abs_eigenF_le hd hx34 hx_le _)
              _ = 2 * (d : ℝ) := by ring
          have hprod :
              |(eigenF d h x v - eigenF d h x (parent d v)) *
                (eigenF d h x (σ v) - eigenF d h x (σ (parent d v)))| ≤
                6 * (d : ℝ) ^ 2 / (d : ℝ) ^ l := by
            rw [abs_mul]
            calc
              |eigenF d h x v - eigenF d h x (parent d v)| *
                  |eigenF d h x (σ v) - eigenF d h x (σ (parent d v))|
                  ≤ (3 * (d : ℝ) / (d : ℝ) ^ l) * (2 * (d : ℝ)) :=
                    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = 6 * (d : ℝ) ^ 2 / (d : ℝ) ^ l := by ring
          have hsq :
              ((eigenF d h x v - eigenF d h x (parent d v)) *
                (eigenF d h x (σ v) - eigenF d h x (σ (parent d v)))) ^ 2 ≤
                (6 * (d : ℝ) ^ 2 / (d : ℝ) ^ l) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
          have hsimp : (6 * (d : ℝ) ^ 2 / (d : ℝ) ^ l) ^ 2 =
              36 * (d : ℝ) ^ 4 / (d : ℝ) ^ (2 * l) := by
            rw [div_pow, ← pow_mul, mul_comm l 2]
            ring
          linarith
        · have hdesc' := not_or.1 hdesc
          have hv1 : isDesc d 1 v.val ≠ true := hdesc'.1
          have hv2 : isDesc d 2 v.val ≠ true := hdesc'.2
          have hfv : eigenF d h x v = 0 := by simp [eigenF, hv1, hv2]
          have hfp : eigenF d h x (parent d v) = 0 := by
            by_cases hp0 : (parent d v).val = 0
            · exact eigenF_root x (parent d v) hp0
            · have hp1 : isDesc d 1 (parent d v).val ≠ true := by
                have := isDesc_eq_parent (u := 1) (by omega) hv hp0
                simpa [parent, this] using hv1
              have hp2 : isDesc d 2 (parent d v).val ≠ true := by
                have := isDesc_eq_parent (u := 2) (by omega) hv hp0
                simpa [parent, this] using hv2
              simp [eigenF, hp1, hp2]
          simp [hv, hv1, hv2, hfv, hfp]
      · simp [hv]
    calc
      (∑ v : Fin (nodeCount d h),
          if v.val ≠ 0 then
            ((eigenF d h x v - eigenF d h x (parent d v)) *
              (eigenF d h x (σ v) - eigenF d h x (σ (parent d v)))) ^ 2
          else 0)
          ≤ ∑ v : Fin (nodeCount d h),
              if v.val ≠ 0 ∧ (isDesc d 1 v.val = true ∨ isDesc d 2 v.val = true) then
                36 * (d : ℝ) ^ 4 / (d : ℝ) ^ (2 * depth d (parent d v).val)
              else 0 := Finset.sum_le_sum fun v _ => hterm_le v
      _ = ∑ v ∈ Finset.univ.filter (fun v : Fin (nodeCount d h) =>
            v.val ≠ 0 ∧ (isDesc d 1 v.val = true ∨ isDesc d 2 v.val = true)),
            36 * (d : ℝ) ^ 4 / (d : ℝ) ^ (2 * depth d (parent d v).val) := by
            rw [Finset.sum_filter]
      _ = ∑ l ∈ Finset.range h,
            ∑ v ∈ (Finset.univ.filter (fun v : Fin (nodeCount d h) =>
              v.val ≠ 0 ∧ (isDesc d 1 v.val = true ∨ isDesc d 2 v.val = true))).filter
              (fun v => depth d (parent d v).val = l),
              36 * (d : ℝ) ^ 4 / (d : ℝ) ^ (2 * depth d (parent d v).val) := by
            symm
            exact Finset.sum_fiberwise_of_maps_to (fun v hv => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              rw [Finset.mem_range]
              have h1 := depth_parent_add_one v hv.1
              have h2 := depth_le_h (by omega) v
              omega) _
      _ = ∑ l ∈ Finset.range h,
            ∑ v ∈ (Finset.univ.filter (fun v : Fin (nodeCount d h) =>
              v.val ≠ 0 ∧ (isDesc d 1 v.val = true ∨ isDesc d 2 v.val = true))).filter
              (fun v => depth d (parent d v).val = l),
              36 * (d : ℝ) ^ 4 / (d : ℝ) ^ (2 * l) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun v hv => ?_
            simp only [Finset.mem_filter] at hv
            rw [hv.2]
      _ = ∑ l ∈ Finset.range h,
            (2 * (d : ℝ) ^ l) * (36 * (d : ℝ) ^ 4 / (d : ℝ) ^ (2 * l)) := by
            refine Finset.sum_congr rfl fun l hl => ?_
            rw [Finset.mem_range] at hl
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            set S1 := Finset.univ.filter fun v : Fin (nodeCount d h) =>
              depth d v.val = l + 1 ∧ isDesc d 1 v.val = true
            set S2 := Finset.univ.filter fun v : Fin (nodeCount d h) =>
              depth d v.val = l + 1 ∧ isDesc d 2 v.val = true
            have heq :
                ((Finset.univ.filter (fun v : Fin (nodeCount d h) =>
                  v.val ≠ 0 ∧ (isDesc d 1 v.val = true ∨ isDesc d 2 v.val = true))).filter
                  (fun v => depth d (parent d v).val = l)) = S1 ∪ S2 := by
              ext v
              simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              constructor
              · rintro ⟨⟨hv0, h12⟩, hdp⟩
                have hdv : depth d v.val = l + 1 := by
                  rw [depth_parent_add_one v hv0, hdp]
                rcases h12 with h1 | h2
                · exact Or.inl ⟨hdv, h1⟩
                · exact Or.inr ⟨hdv, h2⟩
              · intro h12
                rcases h12 with ⟨hdv, h1⟩ | ⟨hdv, h2⟩
                · have hv0 : v.val ≠ 0 := by
                    intro h0; rw [h0, depth_zero] at hdv; omega
                  have hdp : depth d (parent d v).val = l := by
                    have := depth_parent_add_one v hv0; omega
                  exact ⟨⟨hv0, Or.inl h1⟩, hdp⟩
                · have hv0 : v.val ≠ 0 := by
                    intro h0; rw [h0, depth_zero] at hdv; omega
                  have hdp : depth d (parent d v).val = l := by
                    have := depth_parent_add_one v hv0; omega
                  exact ⟨⟨hv0, Or.inr h2⟩, hdp⟩
            have hdisj : Disjoint S1 S2 := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
              exact isDesc_disjoint hd v.val ⟨hv1.2, hv2.2⟩
            have hc1 : S1.card = d ^ l :=
              card_subTree_depth hd (by omega) (u := 1) (by omega) (by omega) l (by omega)
            have hc2 : S2.card = d ^ l :=
              card_subTree_depth hd (by omega) (u := 2) (by omega) (by omega) l (by omega)
            rw [heq, Finset.card_union_of_disjoint hdisj, hc1, hc2]
            push_cast
            ring
      _ = 72 * (d : ℝ) ^ 4 * ∑ l ∈ Finset.range h, ((1 : ℝ) / (d : ℝ)) ^ l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hd0 : (d : ℝ) ≠ 0 := by positivity
            have hdl0 : (d : ℝ) ^ l ≠ 0 := pow_ne_zero l hd0
            have h2l : (d : ℝ) ^ (2 * l) = (d : ℝ) ^ l * (d : ℝ) ^ l := by
              rw [← pow_add, two_mul]
            rw [h2l, one_div, inv_pow]
            field_simp [hdl0]
            ring
      _ ≤ 72 * (d : ℝ) ^ 4 * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinv : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 := by
              have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              exact one_div_le_one_div_of_le (by norm_num) hd2
            have hsum_le :
                ∑ l ∈ Finset.range h, ((1 : ℝ) / (d : ℝ)) ^ l ≤
                  ∑ l ∈ Finset.range h, ((1 : ℝ) / 2) ^ l :=
              Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (by positivity) hinv l
            have hgeom : ∑ l ∈ Finset.range h, ((1 : ℝ) / 2) ^ l = 2 * (1 - ((1 : ℝ) / 2) ^ h) := by
              rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
              ring
            have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ h := by positivity
            linarith
      _ = 144 * (d : ℝ) ^ 4 := by ring
  have hdiv :
      (∑ v : Fin (nodeCount d h),
        if v.val ≠ 0 then
          ((eigenF d h x v - eigenF d h x (parent d v)) *
            (eigenF d h x (σ v) - eigenF d h x (σ (parent d v)))) ^ 2
        else 0) / (2 * ((nodeCount d h : ℝ) - 1)) ≤
        (144 * (d : ℝ) ^ 4) / (2 * ((nodeCount d h : ℝ) - 1)) :=
    div_le_div_of_nonneg_right hnum_le (by linarith)
  have hsimp : (144 * (d : ℝ) ^ 4) / (2 * ((nodeCount d h : ℝ) - 1)) =
      72 * (d : ℝ) ^ 4 / ((nodeCount d h : ℝ) - 1) := by
    field_simp [hden_pos.ne']
    ring
  linarith

private lemma gap_bounds {d h : ℕ} (hd : 2 ≤ d) (hh : 7 ≤ h) {x : ℝ}
    (hhi : ((d : ℝ) - 1) / (d : ℝ) ^ (h + 1) ≤ 1 - x)
    (hlow : 1 - x ≤ ((d : ℝ) - 1) / (d : ℝ) ^ (h + 1) +
      2 * ((d : ℝ) - 1) ^ 2 * (2 * (h : ℝ) + 1) / ((d : ℝ) ^ (h + 1)) ^ 2) :
    let γ : ℝ := ((d : ℝ) + 1 - ((d : ℝ) * x + 1 / x)) / (2 * ((nodeCount d h : ℝ) - 1))
    let n : ℝ := (nodeCount d h : ℝ)
    let c : ℝ := (d : ℝ) - 1
    let D : ℝ := (d : ℝ) ^ (h + 1)
    0 < γ ∧ γ < 1 ∧
    c / (8 * n ^ 2) ≤ γ ∧
    γ ≤ (c / (2 * n ^ 2)) * (n / (n - 1)) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D) ∧
    γ ≤ 4 / 3 * c / n ^ 2 := by
  intro γ n c D
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast two_le_nodeCount hd (show 1 ≤ h by omega)
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hmul_eq : c * n + 1 = D := by
    dsimp only [c, n, D]
    have hnat := mul_nodeCount_eq d h hd
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hd1]
    exact_mod_cast hnat
  have h6 : 6 * c * (2 * (h : ℝ) + 1) ≤ D := six_mul_c_le_D hd hh
  have hx_lt1 : x < 1 := by
    have : 0 < c / D := div_pos hc_pos hD_pos
    linarith
  have hx34 : (3 : ℝ) / 4 ≤ x := x_ge_three_fourths hd hh hlow hx_lt1.le
  have hx_pos : 0 < x := by linarith
  set α : ℝ := 1 - x
  have hα_ge : c / D ≤ α := hhi
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hc_pos hD_pos) hα_ge
  have hα_le43 : α ≤ 4 / 3 * c / D := alpha_le_four_thirds hd hh hlow
  have hident : (d : ℝ) + 1 - ((d : ℝ) * x + 1 / x) = c * α - α ^ 2 / x := by
    dsimp only [c, α]
    field_simp [hx_pos.ne']
    ring
  have hD_ge256 : (256 : ℝ) ≤ D := by
    dsimp only [D]
    calc
      (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (2 : ℝ) ^ (h + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (d : ℝ) ^ (h + 1) := pow_le_pow_left₀ (by norm_num) hd_ge2 (h + 1)
  have hnum_ge : c ^ 2 / (2 * D) ≤ (d : ℝ) + 1 - ((d : ℝ) * x + 1 / x) := by
    rw [hident]
    have h1 : c ^ 2 / D ≤ c * α := by
      have := mul_le_mul_of_nonneg_left hα_ge hc_pos.le
      have hrw : c * (c / D) = c ^ 2 / D := by ring
      linarith
    have h2 : α ^ 2 / x ≤ 4 * c ^ 2 / D ^ 2 := by
      have hα2 : α ^ 2 ≤ 2 * c ^ 2 / D ^ 2 := by
        have hsq : α ^ 2 ≤ (4 / 3 * c / D) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_le43 2
        have h16 : (4 / 3 * c / D) ^ 2 = (16 / 9) * (c ^ 2 / D ^ 2) := by ring
        have h2eq : 2 * c ^ 2 / D ^ 2 = 2 * (c ^ 2 / D ^ 2) := by ring
        have hnn : 0 ≤ c ^ 2 / D ^ 2 := by positivity
        linarith
      have hdiv : α ^ 2 / x ≤ α ^ 2 / (1 / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg α) (by norm_num) (by linarith)
      have hhalf : α ^ 2 / (1 / 2) = 2 * α ^ 2 := by ring
      have h4eq : 4 * c ^ 2 / D ^ 2 = 2 * (2 * c ^ 2 / D ^ 2) := by ring
      linarith
    have h3 : 4 * c ^ 2 / D ^ 2 ≤ c ^ 2 / (2 * D) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hD_pos) (by positivity : 0 < 2 * D)]
      have h8D : 8 * D ≤ D ^ 2 := by nlinarith [hD_ge256]
      have hmul := mul_le_mul_of_nonneg_left h8D (sq_nonneg c)
      linarith
    have hsub : c ^ 2 / D - c ^ 2 / (2 * D) = c ^ 2 / (2 * D) := by ring
    linarith
  have hnum_le : (d : ℝ) + 1 - ((d : ℝ) * x + 1 / x) ≤
      (c ^ 2 / D) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D) := by
    rw [hident]
    have hsq_nn : 0 ≤ α ^ 2 / x := div_nonneg (sq_nonneg α) hx_pos.le
    have hmul := mul_le_mul_of_nonneg_left hlow hc_pos.le
    have hrw :
        c * (c / D + 2 * c ^ 2 * (2 * (h : ℝ) + 1) / D ^ 2) =
          (c ^ 2 / D) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D) := by
      field_simp [hD_pos.ne']
    linarith
  have hγ_ge : c / (8 * n ^ 2) ≤ γ := by
    dsimp only [γ]
    have h1 : c ^ 2 / (2 * D) / (2 * (n - 1)) ≤
        ((d : ℝ) + 1 - ((d : ℝ) * x + 1 / x)) / (2 * (n - 1)) :=
      div_le_div_of_nonneg_right hnum_ge (by linarith)
    have hD_le : D ≤ 2 * c * n := by
      have : 1 ≤ c * n := by nlinarith
      linarith
    have h2 : c / (8 * n ^ 2) ≤ c ^ 2 / (2 * D) / (2 * (n - 1)) := by
      rw [div_div, div_le_div_iff₀ (by positivity : 0 < 8 * n ^ 2) (by positivity : 0 < 2 * D * (2 * (n - 1)))]
      nlinarith [mul_nonneg hc_pos.le hn_pos.le]
    linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  have hγ_upper : γ ≤ (c / (2 * n ^ 2)) * (n / (n - 1)) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D) := by
    dsimp only [γ]
    have h1 :
        ((d : ℝ) + 1 - ((d : ℝ) * x + 1 / x)) / (2 * (n - 1)) ≤
          ((c ^ 2 / D) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D)) / (2 * (n - 1)) :=
      div_le_div_of_nonneg_right hnum_le (by linarith)
    have hcn_lt : c * n < D := by linarith
    have hbase : c ^ 2 / D / (2 * (n - 1)) ≤ (c / (2 * n ^ 2)) * (n / (n - 1)) := by
      have hl : c ^ 2 / D / (2 * (n - 1)) = c ^ 2 / (2 * D * (n - 1)) := by
        rw [div_div]; congr 1; ring
      have hr : (c / (2 * n ^ 2)) * (n / (n - 1)) = c / (2 * n * (n - 1)) := by
        field_simp [hn_pos.ne', hn1_pos.ne']
      rw [hl, hr, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hc_pos hn1_pos]
    have hfac_nn : 0 ≤ 1 + 2 * c * (2 * (h : ℝ) + 1) / D := by positivity
    have hmul : (c ^ 2 / D / (2 * (n - 1))) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D) ≤
        ((c / (2 * n ^ 2)) * (n / (n - 1))) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D) :=
      mul_le_mul_of_nonneg_right hbase hfac_nn
    have hrew : ((c ^ 2 / D) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D)) / (2 * (n - 1)) =
        (c ^ 2 / D / (2 * (n - 1))) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D) := by ring
    linarith
  have hγ_le43 : γ ≤ 4 / 3 * c / n ^ 2 := by
    have hn_ratio : n / (n - 1) ≤ 2 := by
      rw [div_le_iff₀ hn1_pos]
      linarith
    have hfac_le : 1 + 2 * c * (2 * (h : ℝ) + 1) / D ≤ 4 / 3 := by
      have : 2 * c * (2 * (h : ℝ) + 1) / D ≤ 1 / 3 := by
        rw [div_le_iff₀ hD_pos]
        linarith
      linarith
    have hprod : (n / (n - 1)) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D) ≤ 8 / 3 := by
      have hnn : 0 ≤ 1 + 2 * c * (2 * (h : ℝ) + 1) / D := by positivity
      calc
        (n / (n - 1)) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D)
            ≤ 2 * (4 / 3) := mul_le_mul hn_ratio hfac_le hnn (by norm_num)
        _ = 8 / 3 := by norm_num
    have hbase_nn : 0 ≤ c / (2 * n ^ 2) := by positivity
    calc
      γ ≤ (c / (2 * n ^ 2)) * ((n / (n - 1)) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D)) := by
            linarith [mul_assoc (c / (2 * n ^ 2)) (n / (n - 1)) (1 + 2 * c * (2 * (h : ℝ) + 1) / D)]
      _ ≤ (c / (2 * n ^ 2)) * (8 / 3) := mul_le_mul_of_nonneg_left hprod hbase_nn
      _ = 4 / 3 * c / n ^ 2 := by ring
  have hγ_lt1 : γ < 1 := by
    have hc_lt_n : c < n := by
      have hpow : (d : ℝ) ^ h ≤ n := by
        dsimp only [n]
        exact_mod_cast pow_le_nodeCount d h
      have hdh : (d : ℝ) ≤ (d : ℝ) ^ h := by
        calc
          (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (d : ℝ) ^ h := pow_le_pow_right₀ (by linarith) (by omega)
      dsimp only [c]
      linarith
    have h43 : 4 / 3 * c / n ^ 2 < 1 := by
      rw [div_lt_one (sq_pos_of_pos hn_pos)]
      have h2n : 2 * n ≤ n ^ 2 := by
        have := mul_le_mul_of_nonneg_right hn_ge2 hn_pos.le
        linarith [sq n]
      linarith
    linarith
  exact ⟨hγ_pos, hγ_lt1, hγ_ge, hγ_upper, hγ_le43⟩

end Quantitative

/-!
Section 6: Asymptotic Closing of `lower_bound_tv`
-/

section Closing

private lemma exp_neg_div_le_one_sub {γ : ℝ} (hγ1 : γ < 1) :
    Real.exp (-(γ / (1 - γ))) ≤ 1 - γ := by
  have h1 : 0 < 1 - γ := by linarith
  have hexp : 1 + γ / (1 - γ) ≤ Real.exp (γ / (1 - γ)) := by
    linarith [Real.add_one_le_exp (γ / (1 - γ))]
  have hsimp : 1 + γ / (1 - γ) = (1 - γ)⁻¹ := by
    field_simp [h1.ne']
    ring
  rw [hsimp] at hexp
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (inv_pos.2 h1) hexp
  rwa [inv_inv] at hinv

private lemma tendsto_nodeCount_atTop {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun h : ℕ => (nodeCount d h : ℝ)) atTop atTop := by
  have h2 : Tendsto (fun h : ℕ => (2 : ℝ) ^ h) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine tendsto_atTop_mono (fun h => ?_) h2
  have h1 : 2 ^ h ≤ d ^ h := Nat.pow_le_pow_left hd h
  have h3 : d ^ h ≤ nodeCount d h := pow_le_nodeCount d h
  exact_mod_cast h1.trans h3

private lemma tendsto_linear_div_pow_zero {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun h : ℕ => (2 * (h : ℝ) + 1) / (d : ℝ) ^ (h + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun h : ℕ => ((h : ℝ) ^ 1) / (2 : ℝ) ^ h) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have h2 : Tendsto (fun h : ℕ => (1 : ℝ) / (2 : ℝ) ^ h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hcomb : Tendsto (fun h : ℕ => (2 * (h : ℝ) + 1) / (2 : ℝ) ^ h) atTop (𝓝 0) := by
    have heq : (fun h : ℕ => (2 * (h : ℝ) + 1) / (2 : ℝ) ^ h) =
        fun h : ℕ => 2 * (((h : ℝ) ^ 1) / (2 : ℝ) ^ h) + (1 : ℝ) / (2 : ℝ) ^ h := by
      ext h; simp [pow_one]; ring
    rw [heq]
    simpa using (h1.const_mul 2).add h2
  refine squeeze_zero (fun h => by positivity) (fun h => ?_) hcomb
  have hpow : (2 : ℝ) ^ h ≤ (d : ℝ) ^ (h + 1) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    calc
      (2 : ℝ) ^ h ≤ (2 : ℝ) ^ (h + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ h)
      _ ≤ (d : ℝ) ^ (h + 1) := pow_le_pow_left₀ (by norm_num) hd2 (h + 1)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow

theorem lower_bound_tv :
    ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ h in Filter.atTop,
        ∀ t : ℕ, (t : ℝ) < (1 - δ) * ((OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) ^ 2 *
          Real.log (OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) / ((d : ℝ) - 1)) →
          ε < OMA.S_arxiv_1912_06771.totalVariation d h t := by
  intro d hd ε hε0 hε1 δ hδ0
  by_cases hδ1 : 1 ≤ δ
  · filter_upwards [eventually_ge_atTop 1] with h hh t ht
    exfalso
    have hn2 : (2 : ℝ) ≤ (nodeCount d h : ℝ) := by exact_mod_cast two_le_nodeCount hd hh
    have hlog : 0 < Real.log (nodeCount d h : ℝ) := Real.log_pos (by linarith)
    have hc : 0 < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hpos : 0 < (nodeCount d h : ℝ) ^ 2 * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1) := by
      positivity
    have hle : (1 - δ) * ((nodeCount d h : ℝ) ^ 2 * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    linarith
  have hδ1' : δ < 1 := lt_of_not_ge hδ1
  set c : ℝ := (d : ℝ) - 1
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  set η : ℝ := δ / (2 * (1 - δ))
  have hη_pos : 0 < η := div_pos hδ0 (by linarith)
  have hη_eq : (1 - δ) * (1 + η) = 1 - δ / 2 := by
    dsimp only [η]
    field_simp [show (1 - δ) ≠ 0 by linarith]
    ring
  set C : ℝ := 36864 * (d : ℝ) ^ 2 / c
  have hC_pos : 0 < C := by positivity
  have hn_top : Tendsto (fun h : ℕ => (nodeCount d h : ℝ)) atTop atTop :=
    tendsto_nodeCount_atTop hd
  have hlog_top : Tendsto (fun h : ℕ => Real.log (nodeCount d h : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn_top
  -- Tendsto for M h → 1
  have hinv_n : Tendsto (fun h : ℕ => (1 : ℝ) / (nodeCount d h : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn_top
  have hratio : Tendsto (fun h : ℕ => (nodeCount d h : ℝ) / ((nodeCount d h : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun h : ℕ => (1 - (1 : ℝ) / (nodeCount d h : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hinv_n).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with h hh
    have hn2 : (2 : ℝ) ≤ (nodeCount d h : ℝ) := by exact_mod_cast two_le_nodeCount hd hh
    field_simp [show (nodeCount d h : ℝ) ≠ 0 by linarith,
      show (nodeCount d h : ℝ) - 1 ≠ 0 by linarith]
  have hfac2 :
      Tendsto (fun h : ℕ => 1 + 2 * c * (2 * (h : ℝ) + 1) / (d : ℝ) ^ (h + 1)) atTop (𝓝 1) := by
    have hlin := tendsto_linear_div_pow_zero hd
    have hmul : Tendsto (fun h : ℕ => 2 * c * ((2 * (h : ℝ) + 1) / (d : ℝ) ^ (h + 1))) atTop (𝓝 0) := by
      simpa using hlin.const_mul (2 * c)
    have hadd : Tendsto (fun h : ℕ => 1 + 2 * c * ((2 * (h : ℝ) + 1) / (d : ℝ) ^ (h + 1))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hmul
    refine hadd.congr fun h => by ring
  have hinv_n2 : Tendsto (fun h : ℕ => 4 / 3 * c / (nodeCount d h : ℝ) ^ 2) atTop (𝓝 0) := by
    have hn2_top : Tendsto (fun h : ℕ => (nodeCount d h : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hn_top
    exact tendsto_const_nhds.div_atTop hn2_top
  have hden3 : Tendsto (fun h : ℕ => 1 - 4 / 3 * c / (nodeCount d h : ℝ) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv_n2
  have hM_tendsto :
      Tendsto (fun h : ℕ =>
        ((nodeCount d h : ℝ) / ((nodeCount d h : ℝ) - 1)) *
          (1 + 2 * c * (2 * (h : ℝ) + 1) / (d : ℝ) ^ (h + 1)) /
          (1 - 4 / 3 * c / (nodeCount d h : ℝ) ^ 2)) atTop (𝓝 1) := by
    have hlim := (hratio.mul hfac2).div hden3 (by norm_num : (1 : ℝ) ≠ 0)
    rw [mul_one, div_one] at hlim
    exact hlim
  have hEv_M : ∀ᶠ h in atTop,
      ((nodeCount d h : ℝ) / ((nodeCount d h : ℝ) - 1)) *
        (1 + 2 * c * (2 * (h : ℝ) + 1) / (d : ℝ) ^ (h + 1)) /
        (1 - 4 / 3 * c / (nodeCount d h : ℝ) ^ 2) ≤ 1 + η := by
    exact (hM_tendsto.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + η))).mono fun _ h => h.le
  have hEv_den : ∀ᶠ h in atTop, 0 < 1 - 4 / 3 * c / (nodeCount d h : ℝ) ^ 2 :=
    hden3.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  -- Tendsto for C * exp(-(δ/2) * log n) → 0
  have hErr_tendsto :
      Tendsto (fun h : ℕ => C * Real.exp (-(δ / 2) * Real.log (nodeCount d h : ℝ))) atTop (𝓝 0) := by
    have harg : Tendsto (fun h : ℕ => -(δ / 2) * Real.log (nodeCount d h : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith : -(δ / 2) < 0) hlog_top
    have hexp : Tendsto (fun h : ℕ => Real.exp (-(δ / 2) * Real.log (nodeCount d h : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    simpa using hexp.const_mul C
  have hEv_err : ∀ᶠ h in atTop,
      C * Real.exp (-(δ / 2) * Real.log (nodeCount d h : ℝ)) < 1 - ε :=
    hErr_tendsto.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 1 - ε))
  filter_upwards [eventually_ge_atTop 7, hEv_M, hEv_den, hEv_err] with h hh hM hden herr t ht
  obtain ⟨x, hroot, hhi, hlow⟩ := exists_root_bounds hd hh
  have hx_lt1 : x < 1 := by
    have : 0 < c / (d : ℝ) ^ (h + 1) := by positivity
    linarith
  have hx34 : (3 : ℝ) / 4 ≤ x := x_ge_three_fourths hd hh hlow hx_lt1.le
  have hx_ne : x ≠ 0 := by linarith
  set n : ℝ := (nodeCount d h : ℝ)
  set D : ℝ := (d : ℝ) ^ (h + 1)
  set γ : ℝ := ((d : ℝ) + 1 - ((d : ℝ) * x + 1 / x)) / (2 * (n - 1))
  set R : ℝ := 72 * (d : ℝ) ^ 4 / (n - 1)
  have ⟨hγ0, hγ1, hγ_ge, hγ_upper, hγ_le43⟩ := gap_bounds hd hh hhi hlow
  have hn2 : (2 : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast two_le_nodeCount hd (show 1 ≤ h by omega)
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hR_nonneg : 0 ≤ R := by positivity
  have hF0_ge : (d : ℝ) * n / 2 ≤ testF d h x (Equiv.refl _) :=
    testF_refl_ge hd hh hlow hx_lt1.le
  have hF0_pos : 0 < testF d h x (Equiv.refl _) := lt_of_lt_of_le (by positivity) hF0_ge
  have hwilson := wilson_chebyshev_lower (transition d h) (testF d h x) γ R (Equiv.refl _) t
    (transition_nonneg hd (by omega))
    (transition_row_sum hd (by omega))
    (transition_col_sum hd (by omega))
    hγ0 hγ1 hR_nonneg
    (transition_eigen_testF hd (by omega) hx_ne hroot)
    (jump_var_le hd hh hlow hx_lt1.le)
    hF0_pos
  have hcard : (Fintype.card (Equiv.Perm (Fin (nodeCount d h))) : ℝ) = ((nodeCount d h).factorial : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have htv_eq :
      (∑ σ : Equiv.Perm (Fin (nodeCount d h)),
        |(transition d h ^ t) (Equiv.refl _) σ -
          1 / (Fintype.card (Equiv.Perm (Fin (nodeCount d h))) : ℝ)|) / 2 =
        totalVariation d h t := by
    unfold totalVariation
    rw [hcard]
  rw [htv_eq] at hwilson
  -- Bound γ / (1 - γ) ≤ (1 + η) * (c / (2 * n^2))
  have hγ_div_le : γ / (1 - γ) ≤ (1 + η) * (c / (2 * n ^ 2)) := by
    have h1 : 1 - 4 / 3 * c / n ^ 2 ≤ 1 - γ := by linarith
    have h2 : γ / (1 - γ) ≤ γ / (1 - 4 / 3 * c / n ^ 2) :=
      div_le_div_of_nonneg_left hγ0.le hden h1
    have h3 :
        γ / (1 - 4 / 3 * c / n ^ 2) ≤
          (c / (2 * n ^ 2)) *
            ((n / (n - 1)) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D) /
              (1 - 4 / 3 * c / n ^ 2)) := by
      have hrew :
          (c / (2 * n ^ 2)) *
              ((n / (n - 1)) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D) /
                (1 - 4 / 3 * c / n ^ 2)) =
            ((c / (2 * n ^ 2)) * (n / (n - 1)) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D)) /
              (1 - 4 / 3 * c / n ^ 2) := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hγ_upper hden.le
    have h4 :
        (c / (2 * n ^ 2)) *
            ((n / (n - 1)) * (1 + 2 * c * (2 * (h : ℝ) + 1) / D) /
              (1 - 4 / 3 * c / n ^ 2)) ≤
          (c / (2 * n ^ 2)) * (1 + η) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    linarith
  -- Bound 2 * t * (γ / (1 - γ)) ≤ (1 - δ/2) * log n
  have hexp_arg : 2 * (t : ℝ) * (γ / (1 - γ)) ≤ (1 - δ / 2) * Real.log n := by
    have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have h1 : 2 * (t : ℝ) * (γ / (1 - γ)) ≤
        2 * ((1 - δ) * (n ^ 2 * Real.log n / c)) * ((1 + η) * (c / (2 * n ^ 2))) := by
      refine mul_le_mul ?_ hγ_div_le (div_nonneg hγ0.le (by linarith)) ?_
      · linarith
      · have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
        have : 0 ≤ 1 - δ := by linarith
        positivity
    have h2 :
        2 * ((1 - δ) * (n ^ 2 * Real.log n / c)) * ((1 + η) * (c / (2 * n ^ 2))) =
          (1 - δ) * (1 + η) * Real.log n := by
      field_simp [hc_pos.ne', hn_pos.ne']
    rw [h2, hη_eq] at h1
    exact h1
  -- Lower bound (1 - γ)^(2*t) ≥ exp(-(1 - δ/2) * log n)
  have hdecay_ge : Real.exp (-((1 - δ / 2) * Real.log n)) ≤ ((1 - γ) ^ t) ^ 2 := by
    have hstep := exp_neg_div_le_one_sub hγ1
    have hpow : (Real.exp (-(γ / (1 - γ)))) ^ (2 * t) ≤ (1 - γ) ^ (2 * t) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hstep (2 * t)
    rw [← Real.exp_nat_mul] at hpow
    have hcast : ((2 * t : ℕ) : ℝ) * (-(γ / (1 - γ))) = -(2 * (t : ℝ) * (γ / (1 - γ))) := by
      push_cast; ring
    rw [hcast] at hpow
    have hpow_sq : (1 - γ) ^ (2 * t) = ((1 - γ) ^ t) ^ 2 := by
      rw [← pow_mul, mul_comm]
    rw [hpow_sq] at hpow
    have hmono : Real.exp (-((1 - δ / 2) * Real.log n)) ≤
        Real.exp (-(2 * (t : ℝ) * (γ / (1 - γ)))) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  -- Bound 8 * R / (γ * ((1 - γ)^t * F(1))^2) ≤ C * exp(-(δ/2) * log n)
  have herr_le :
      8 * R / (γ * ((1 - γ) ^ t * testF d h x (Equiv.refl _)) ^ 2) ≤
        C * Real.exp (-(δ / 2) * Real.log n) := by
    have hF0_sq : (d : ℝ) ^ 2 * n ^ 2 / 4 ≤ (testF d h x (Equiv.refl _)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ (d : ℝ) * n / 2) hF0_ge 2
      linarith
    have hγF : c * (d : ℝ) ^ 2 / 32 ≤ γ * (testF d h x (Equiv.refl _)) ^ 2 := by
      calc
        c * (d : ℝ) ^ 2 / 32
            = (c / (8 * n ^ 2)) * ((d : ℝ) ^ 2 * n ^ 2 / 4) := by
              field_simp [hn_pos.ne']; ring
        _ ≤ γ * (testF d h x (Equiv.refl _)) ^ 2 :=
              mul_le_mul hγ_ge hF0_sq (by positivity) hγ0.le
    have hR_le : 8 * R ≤ 1152 * (d : ℝ) ^ 4 / n := by
      dsimp only [R]
      have hn_half : n / 2 ≤ n - 1 := by linarith
      have h1 : 72 * (d : ℝ) ^ 4 / (n - 1) ≤ 72 * (d : ℝ) ^ 4 / (n / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hn_half
      have h2 : 8 * (72 * (d : ℝ) ^ 4 / (n / 2)) = 1152 * (d : ℝ) ^ 4 / n := by
        field_simp [hn_pos.ne']; ring
      linarith
    have hden_ge :
        (c * (d : ℝ) ^ 2 / 32) * Real.exp (-((1 - δ / 2) * Real.log n)) ≤
          γ * ((1 - γ) ^ t * testF d h x (Equiv.refl _)) ^ 2 := by
      have hrew : γ * ((1 - γ) ^ t * testF d h x (Equiv.refl _)) ^ 2 =
          (γ * (testF d h x (Equiv.refl _)) ^ 2) * ((1 - γ) ^ t) ^ 2 := by ring
      rw [hrew]
      exact mul_le_mul hγF hdecay_ge (Real.exp_pos _).le (by positivity)
    have hdiv_le :
        8 * R / (γ * ((1 - γ) ^ t * testF d h x (Equiv.refl _)) ^ 2) ≤
          (1152 * (d : ℝ) ^ 4 / n) /
            ((c * (d : ℝ) ^ 2 / 32) * Real.exp (-((1 - δ / 2) * Real.log n))) :=
      div_le_div₀ (by positivity) hR_le (by positivity) hden_ge
    have hsimp :
        (1152 * (d : ℝ) ^ 4 / n) /
            ((c * (d : ℝ) ^ 2 / 32) * Real.exp (-((1 - δ / 2) * Real.log n))) =
          C * Real.exp (-(δ / 2) * Real.log n) := by
      have hn_exp : n = Real.exp (Real.log n) := (Real.exp_log hn_pos).symm
      have hexp_comb :
          (Real.exp (Real.log n) * Real.exp (-((1 - δ / 2) * Real.log n)))⁻¹ =
            Real.exp (-(δ / 2) * Real.log n) := by
        rw [← Real.exp_add, ← Real.exp_neg]
        congr 1
        ring
      dsimp only [C]
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      calc
        (1152 * (d : ℝ) ^ 4 / n) /
            ((c * (d : ℝ) ^ 2 / 32) * Real.exp (-((1 - δ / 2) * Real.log n)))
            = (36864 * (d : ℝ) ^ 2 / c) *
                (n * Real.exp (-((1 - δ / 2) * Real.log n)))⁻¹ := by
              field_simp [hc_pos.ne', hn_pos.ne', hd0, (Real.exp_pos _).ne']
              ring
        _ = (36864 * (d : ℝ) ^ 2 / c) *
              (Real.exp (Real.log n) * Real.exp (-((1 - δ / 2) * Real.log n)))⁻¹ := by
              rw [← hn_exp]
        _ = (36864 * (d : ℝ) ^ 2 / c) * Real.exp (-(δ / 2) * Real.log n) := by
              rw [hexp_comb]
    linarith
  linarith

end Closing

end OMA_1912_06771.LowerBound
end Mod_LowerBound

section Mod_Assemble

namespace OMA_1912_06771.Assemble

open Filter Topology OMA.S_arxiv_1912_06771

lemma denom_pos {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) :
    0 < (nodeCount d h : ℝ) ^ 2 * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1) := by
  have hn : (2 : ℝ) ≤ (nodeCount d h : ℝ) := by
    exact_mod_cast OMA_1912_06771.two_le_nodeCount hd hh
  have hlog : 0 < Real.log (nodeCount d h : ℝ) := Real.log_pos (by linarith)
  have hd_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  positivity

theorem main_proved : type_of% @OMA.S_arxiv_1912_06771.main := by
  intro d hd ε hε0 hε1
  have hBound : ∀ (d' h' T : ℕ), 2 ≤ d' → 1 ≤ h' →
      4 * (totalVariation d' h' T) ^ 2 + 1 ≤
        ∏ r ∈ Finset.range h',
          (Matrix.trace (OMA_1912_06771.matExp
            (-(((T : ℝ) / ((nodeCount d' h' : ℝ) - 1)) *
                OMA_1912_06771.kronCoeff d' h' r) •
              OMA_1912_06771.multisliceLap d' (nodeCount d' (h' - 1 - r))))) ^ (d' ^ r) :=
    fun d' h' T hd' hh' =>
      OMA_1912_06771.TraceProduct.tv_sq_le_trace_product d' h' T hd' hh'
        (OMA_1912_06771.Octopus.kron_reduction_psd d' h' hd' hh')
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hδ : 0 < (1 - a) / 2 := by linarith
    have hlow := OMA_1912_06771.LowerBound.lower_bound_tv d hd ε hε0 hε1 ((1 - a) / 2) hδ
    have hupp := OMA_1912_06771.JuntaAndUpper.upper_bound_tv hBound d hd ε hε0 hε1 1 one_pos
    filter_upwards [hlow, hupp, eventually_ge_atTop 1] with h hh_low hh_upp hh1
    rcases hh_upp with ⟨T, _, hT_tv⟩
    have hne : {t | totalVariation d h t ≤ ε}.Nonempty := ⟨T, hT_tv⟩
    have hmem : mixingTime d h ε ∈ {t | totalVariation d h t ≤ ε} := Nat.sInf_mem hne
    have hge : (1 - (1 - a) / 2) *
        ((nodeCount d h : ℝ) ^ 2 * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1)) ≤
        (mixingTime d h ε : ℝ) := by
      by_contra hlt
      have hlt' : (mixingTime d h ε : ℝ) < (1 - (1 - a) / 2) *
          ((nodeCount d h : ℝ) ^ 2 * Real.log (nodeCount d h : ℝ) / ((d : ℝ) - 1)) :=
        lt_of_not_ge hlt
      exact not_lt_of_ge hmem (hh_low (mixingTime d h ε) hlt')
    have hden := denom_pos hd hh1
    exact (lt_div_iff₀ hden).mpr (by nlinarith)
  · have hδ : 0 < (b - 1) / 2 := by linarith
    have hupp := OMA_1912_06771.JuntaAndUpper.upper_bound_tv hBound d hd ε hε0 hε1 ((b - 1) / 2) hδ
    filter_upwards [hupp, eventually_ge_atTop 1] with h hh_upp hh1
    rcases hh_upp with ⟨T, hT_le, hT_tv⟩
    have hmix_le : mixingTime d h ε ≤ T := Nat.sInf_le hT_tv
    have hmix_real : (mixingTime d h ε : ℝ) ≤ (T : ℝ) := by exact_mod_cast hmix_le
    have hden := denom_pos hd hh1
    exact (div_lt_iff₀ hden).mpr (by nlinarith)

end OMA_1912_06771.Assemble
end Mod_Assemble

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06771.main :=
  OMA_1912_06771.Assemble.main_proved
