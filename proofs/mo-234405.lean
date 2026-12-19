import OMAStatements.S_mo_234405
import Mathlib

/-! Sharp minimum and maximum ranks after realignment. The maximum
construction starts from the identity example mentioned in the discussion
of MathOverflow 234405. Perturbing its first matricization in diagonal
coordinates attains every prescribed positive rank while keeping the second
matricization invertible. Rectangular masks realize the sharp minima. -/

open OMA.S_mo_234405 Matrix
open scoped Matrix

namespace RealignmentProof

private abbrev Pair (n : ℕ) := Fin n × Fin n
private abbrev Tensor (K : Type*) (n : ℕ) := Fin n → Fin n → Fin n → Fin n → K

private theorem rank_zero_iff {K I : Type*} [Field K] [Fintype I] (A : Matrix I I K) :
    A.rank = 0 ↔ A = 0 := by
  classical
  constructor
  · rw [rank_eq_finrank_span_cols,Submodule.finrank_eq_zero]
    intro h
    ext i j
    have hj : A.col j ∈ Submodule.span K (Set.range A.col) := Submodule.subset_span ⟨j,rfl⟩
    rw [h] at hj
    exact congrFun (show A.col j = 0 from hj) i
  · rintro rfl
    exact rank_zero

private theorem zero_iff {K : Type*} [Field K] {n : ℕ} (t : Tensor K n) :
    (matM t).rank = 0 ↔ (matN t).rank = 0 := by
  rw [rank_zero_iff, rank_zero_iff]
  constructor <;> intro h <;> ext ⟨i,j⟩ ⟨k,l⟩ <;>
    exact congrFun (congrFun h (i,k)) (j,l)

private def mask {K : Type*} [Field K] {n : ℕ} (S : Finset (Pair n)) : Tensor K n :=
  fun i j k l => if i = k ∧ j = l ∧ (i,j) ∈ S then 1 else 0

private theorem rank_mask {K : Type*} [Field K] {n : ℕ} (S : Finset (Pair n)) :
    (matM (mask (K:=K) S)).rank = S.card := by
  classical
  have diag : matM (mask (K:=K) S) = diagonal (fun i => if i ∈ S then (1:K) else 0) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [matM,mask,diagonal_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [diag,rank_diagonal]
  simp

private def diagVector {K : Type*} [Field K] {n : ℕ} (S : Finset (Fin n)) (p : Pair n) : K :=
  if p.1 = p.2 ∧ p.1 ∈ S then 1 else 0

private theorem rectangle {K : Type*} [Field K] {n : ℕ} (A B : Finset (Fin n)) :
    matN (mask (K:=K) (A ×ˢ B)) =
      vecMulVec (diagVector A) (diagVector B) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [matN,mask,diagVector,vecMulVec_apply,Finset.mem_product]
  split_ifs <;> simp_all <;> grind

private theorem split_mask {K : Type*} [Field K] {n : ℕ} (P Q : Finset (Pair n))
    (dis : Disjoint P Q) :
    matN (mask (K:=K) (P ∪ Q)) = matN (mask P) + matN (mask Q) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases h : i = k
  · subst k
    by_cases h' : j = l
    · subst l
      by_cases hp : (i,j) ∈ P
      · have hq := Finset.disjoint_left.mp dis hp
        simp [matN,mask,Matrix.add_apply,hp,hq]
      · simp [matN,mask,Matrix.add_apply,hp]
    · simp [matN,mask,Matrix.add_apply,h']
  · simp [matN,mask,Matrix.add_apply,h]

/-- Two outer products factor through a two-dimensional coefficient space. -/
private theorem two_outer {K I : Type*} [Field K] [Fintype I] (a b c d : I → K) :
    (vecMulVec a b + vecMulVec c d).rank ≤ 2 := by
  let L : Matrix I (Fin 2) K := fun i => ![a i,c i]
  let R : Matrix (Fin 2) I K := ![b,d]
  have fac : vecMulVec a b + vecMulVec c d = L*R := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    rfl
  rw [fac]
  exact (rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

private theorem subset_size {n k : ℕ} (h : k ≤ n) : ∃ S : Finset (Fin n), S.card = k := by
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s:=Finset.univ (α:=Fin n)) (n:=k) (by simpa using h)
  exact ⟨S,hS⟩

private theorem product_case (K : Type*) [Field K] {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    ∃ t : Tensor K n, (matM t).rank = a*b ∧ (matN t).rank ≤ 1 := by
  obtain ⟨A,hA⟩ := subset_size ha
  obtain ⟨B,hB⟩ := subset_size hb
  refine ⟨mask (A ×ˢ B),?_,?_⟩
  · rw [rank_mask,Finset.card_product,hA,hB]
  · rw [rectangle]
    exact rank_vecMulVec_le _ _

/-- Pack complete rows followed by a single partial row. -/
private theorem two_rows_case (K : Type*) [Field K] {n r : ℕ} (hn : 0 < n)
    (hr : r < n*n) : ∃ t : Tensor K n, (matM t).rank = r ∧ (matN t).rank ≤ 2 := by
  have hq := (Nat.div_lt_iff_lt_mul hn).mpr hr
  obtain ⟨A,hA⟩ := subset_size (Nat.le_of_lt hq)
  obtain ⟨B,hB⟩ := subset_size (Nat.le_of_lt (Nat.mod_lt r hn))
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s:=A) (t:=Finset.univ) (by simpa [hA] using hq)
  let U := Finset.univ (α:=Fin n)
  let P := A ×ˢ U
  let Q := {v} ×ˢ B
  have dis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z hp hq'
    exact hv (by simpa [show z.1=v by simpa [Q] using (Finset.mem_product.mp hq').1] using
      (Finset.mem_product.mp hp).1)
  refine ⟨mask (P ∪ Q),?_,?_⟩
  · rw [rank_mask,Finset.card_union_of_disjoint dis]
    simp only [P,Q,U,Finset.card_product,hA,hB,Finset.card_univ,Fintype.card_fin,
      Finset.card_singleton,one_mul]
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div r n
  · rw [split_mask P Q dis]
    change (matN (mask (K:=K) (A ×ˢ U)) + matN (mask ({v} ×ˢ B))).rank ≤ 2
    rw [rectangle,rectangle]
    exact two_outer _ _ _ _

open Kronecker

private theorem diagonal_factors {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) : ∃ (L R : Matrix I I K) (d : I → K),
      IsUnit L.det ∧ IsUnit R.det ∧ A = L * diagonal d * R := by
  obtain ⟨l,r,d,h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  exact ⟨_,_,d,by rw [TransvectionStruct.det_toMatrix_prod]; exact isUnit_one,
    by rw [TransvectionStruct.det_toMatrix_prod]; exact isUnit_one,h⟩

private theorem rank_factors {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (L D R : Matrix I I K) (l : IsUnit L.det) (r : IsUnit R.det) :
    (L*D*R).rank = D.rank := by
  rw [rank_mul_eq_left_of_isUnit_det _ _ r,rank_mul_eq_right_of_isUnit_det _ _ l]

private theorem kron_rank {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A B : Matrix I I K) : (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  obtain ⟨L,R,d,hl,hr,rfl⟩ := diagonal_factors A
  obtain ⟨L',R',d',hl',hr',rfl⟩ := diagonal_factors B
  rw [mul_kronecker_mul,mul_kronecker_mul,rank_factors,rank_factors L _ R hl hr,
    rank_factors L' _ R' hl' hr',diagonal_kronecker_diagonal]
  · simp only [rank_diagonal]
    rw [← Fintype.card_prod]
    apply Fintype.card_congr
    exact { toFun := fun ⟨(i,j),h⟩ => (⟨i,left_ne_zero_of_mul h⟩,⟨j,right_ne_zero_of_mul h⟩)
            invFun := fun ⟨⟨i,hi⟩,⟨j,hj⟩⟩ => ⟨(i,j),mul_ne_zero hi hj⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  · rw [det_kronecker]
    exact (hl.pow _).mul (hl'.pow _)
  · rw [det_kronecker]
    exact (hr.pow _).mul (hr'.pow _)

private theorem outer_at_rank_one {K I : Type*} [Field K] [Fintype I]
    (A : Matrix I I K) (h : A.rank = 1) :
    ∃ a b : I → K, A = vecMulVec a b := by
  classical
  rw [rank_eq_finrank_span_cols] at h
  obtain ⟨v,_,hv⟩ := finrank_eq_one_iff'.mp h
  have col (j : I) : A.col j ∈ Submodule.span K (Set.range A.col) := Submodule.subset_span ⟨j,rfl⟩
  choose b hb using fun j => hv ⟨A.col j,col j⟩
  refine ⟨v,b,?_⟩
  ext i j
  have eqn := congrArg (fun w : Submodule.span K (Set.range A.col) => w.val i) (hb j)
  change b j * v.val i = A i j at eqn
  exact eqn.symm.trans (mul_comm _ _)

private theorem factorable_at_one {K : Type*} [Field K] {n : ℕ} (t : Tensor K n)
    (h : (matN t).rank = 1) (hp : 0 < (matM t).rank) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ a*b=(matM t).rank := by
  obtain ⟨u,v,huv⟩ := outer_at_rank_one _ h
  let A : Matrix (Fin n) (Fin n) K := fun i k => u (i,k)
  let B : Matrix (Fin n) (Fin n) K := fun j l => v (j,l)
  have mk : matM t = A ⊗ₖ B := by
    ext ⟨i,j⟩ ⟨k,l⟩
    exact congrFun (congrFun huv (i,k)) (j,l)
  rw [mk,kron_rank] at hp ⊢
  exact ⟨_,_,Nat.pos_of_mul_pos_right hp,by simpa using A.rank_le_card_width,
    Nat.pos_of_mul_pos_left hp,by simpa using B.rank_le_card_width,rfl⟩


private def tensorOf {K : Type*} {n : ℕ} (A : Matrix (Pair n) (Pair n) K) : Tensor K n :=
  fun i j k l => A (i,j) (k,l)

/-- Start at a tensor with invertible second matricization, and perturb
selected zero diagonal entries in a rank normal form of its first matrix.
Invertibility of the second matrix persists on a neighborhood of zero. -/
private theorem maximum_case (K : Type) [RCLike K] {n r : ℕ}
    (hr : 1 ≤ r) (hrn : r ≤ n^2) :
    ∃ t : Tensor K n, (matM t).rank = r ∧ (matN t).rank = n^2 := by
  classical
  let v : Pair n → K := fun p => if p.1=p.2 then 1 else 0
  let A := vecMulVec v v
  have hid : matN (tensorOf A) = 1 := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [matN,tensorOf,A,vecMulVec_apply,v,Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  obtain ⟨L,R,d,hL,hR,hFac⟩ := diagonal_factors A
  let S₀ := Finset.univ.filter fun i => d i ≠ 0
  have card0 : S₀.card = A.rank := by
    rw [hFac,rank_factors _ _ _ hL hR,rank_diagonal,Fintype.card_subtype]
  have bound0 : S₀.card ≤ r := card0.le.trans ((rank_vecMulVec_le v v).trans hr)
  obtain ⟨S,inc,_,size⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S₀) bound0
    (show r ≤ (Finset.univ (α:=Pair n)).card by simpa [Pair,pow_two] using hrn)
  let coeff (z : K) (i : Pair n) := if d i ≠ 0 then d i else if i ∈ S then z else 0
  let family (z : K) := L * diagonal (coeff z) * R
  have start : family 0 = A := by
    have h : coeff 0 = d := by
      funext i
      by_cases hi : d i=0 <;> simp [coeff,hi]
    change L * diagonal (coeff 0) * R = A
    rw [h,←hFac]
  have ranks (z : K) (hz : z ≠ 0) : (family z).rank = r := by
    change (L * diagonal (coeff z) * R).rank = r
    rw [rank_factors _ _ _ hL hR,rank_diagonal,Fintype.card_subtype,←size]
    congr 1
    ext i
    by_cases hi : d i = 0
    · simp [coeff,hi,hz]
    · have mem := inc (show i ∈ S₀ by simpa [S₀] using hi)
      simp [coeff,hi,mem]
  have cc : Continuous coeff := continuous_pi fun i => by
    by_cases h : d i = 0 <;> by_cases h' : i ∈ S <;> simp [coeff,h,h',continuous_const]
    exact continuous_id
  have cf : Continuous family := (continuous_const.matrix_mul cc.matrix_diagonal).matrix_mul continuous_const
  have detCont : Continuous (fun z => (matN (tensorOf (family z))).det) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j => cf.matrix_elem (i.1,j.1) (i.2,j.2)
  have det0 : (matN (tensorOf (family 0))).det ≠ 0 := by rw [start,hid,det_one]; exact one_ne_zero
  have near : ∀ᶠ z in nhdsWithin (0:K) {0}ᶜ, (matN (tensorOf (family z))).det ≠ 0 :=
    (detCont.continuousAt.eventually_ne det0).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hdet,hz⟩ := (near.and (self_mem_nhdsWithin : {0}ᶜ ∈ nhdsWithin (0:K) {0}ᶜ)).exists
  refine ⟨tensorOf (family z),ranks z hz,?_⟩
  simpa [Pair,pow_two] using rank_of_det_ne_zero hdet

end RealignmentProof

open RealignmentProof in
theorem OMA.solution : type_of% @OMA.S_mo_234405.main := by
  intro K _ n hn
  refine ⟨fun t => zero_iff t,?_⟩
  intro r hr hrn
  have pos (t : Tensor K n) (ht : (matM t).rank = r) : 1 ≤ (matN t).rank := by
    by_contra! h
    have := (zero_iff t).mpr (show (matN t).rank = 0 by omega)
    omega
  refine ⟨⟨maximum_case K hr hrn,?_⟩,?_,?_⟩
  · rintro s ⟨t,_,rfl⟩
    simpa [pow_two] using (matN t).rank_le_card_width
  · rintro ⟨a,b,_,ha,_,hb,hab⟩
    obtain ⟨t,hm,h⟩ := product_case K ha hb
    have ht := hm.trans hab
    exact ⟨⟨t,ht,le_antisymm h (pos t ht)⟩,fun _ ⟨u,hu,eqn⟩ => eqn ▸ pos u hu⟩
  · intro noProduct
    have lower (t : Tensor K n) (ht : (matM t).rank = r) : 2 ≤ (matN t).rank := by
      by_contra! small
      have h := pos t ht
      have f := factorable_at_one t (show (matN t).rank=1 by omega) (by omega)
      exact noProduct (ht ▸ f)
    have strict : r < n*n := by
      rw [pow_two] at hrn
      refine lt_of_le_of_ne hrn ?_
      intro eqn
      exact noProduct ⟨n,n,hn,le_rfl,hn,le_rfl,eqn.symm⟩
    obtain ⟨t,ht,h⟩ := two_rows_case K hn strict
    exact ⟨⟨t,ht,le_antisymm h (lower t ht)⟩,fun _ ⟨u,hu,eqn⟩ => eqn ▸ lower u hu⟩
