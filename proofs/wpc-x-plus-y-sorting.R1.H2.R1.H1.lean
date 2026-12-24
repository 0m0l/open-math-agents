import OMAReductions.R_wpc_x_plus_y_sorting_R1_H2_R1

-- Step wpc-x-plus-y-sorting.R1.H2.R1.H1: hypothesis H1 of reduction wpc-x-plus-y-sorting.R1.H2.R1
-- Credit: @vavo

open Finset Matrix
open scoped BigOperators

namespace PairGrid

variable {α ι : Type} [Fintype α] [Fintype ι]

-- Choose a feasible point with as many tight inequalities as possible.
omit [Fintype α] in
private lemma vertex (L : ι → (α → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (sep : ∀ d, (∀ i, L i d = 0) → d = 0)
    (feas : ∃ x, ∀ i, b i ≤ L i x) :
    ∃ x, (∀ i, b i ≤ L i x) ∧ ∀ d, (∀ i, b i = L i x → L i d = 0) → d = 0 := by
  classical
  let T (x) := univ.filter fun i => b i = L i x
  let S := univ.filter fun s : Finset ι => ∃ x, (∀ i, b i ≤ L i x) ∧ T x = s
  obtain ⟨y,hy⟩ := feas
  obtain ⟨s,hs,maxs⟩ := exists_max_image S Finset.card
    ⟨T y,mem_filter.mpr ⟨mem_univ _,y,hy,rfl⟩⟩
  obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨x,hx,fun d hd => sep d (fun i => ?_)⟩
  have stop (v : α → ℝ) (hv : ∀ j, b j = L j x → L j v = 0) :
      ¬ L i v < 0 := by
    intro h
    let R j := (L j x - b j) / (-L j v)
    obtain ⟨k,hk,hmin⟩ := exists_min_image (univ.filter fun j => L j v < 0) R
      ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have neg := (mem_filter.mp hk).2
    have pos : 0 < -L k v := neg_pos.mpr neg
    have nn : 0 ≤ R k := div_nonneg (sub_nonneg.mpr (hx k)) pos.le
    let w := x + R k • v
    have val (j) : L j w = L j x + R k * L j v := by simp [w]
    have hw (j) : b j ≤ L j w := by
      rw [val]
      by_cases hj : L j v < 0
      · have le := (le_div_iff₀ (neg_pos.mpr hj)).mp (hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩))
        linarith
      · linarith [mul_nonneg nn (le_of_not_gt hj), hx j]
    have sub : T x ⊂ T w := by
      constructor
      · intro j hj
        have eq := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_univ _,by rw [val,hv j eq,mul_zero,add_zero,eq]⟩
      · intro back
        have eq : b k = L k w := by
          rw [val]
          have : R k * (-L k v) = L k x - b k := div_mul_cancel₀ _ pos.ne'
          linarith
        exact neg.ne (hv k (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ _,eq⟩))).2)
    exact (card_lt_card sub).not_ge (maxs _ (mem_filter.mpr ⟨mem_univ _,w,hw,rfl⟩))
  have h := stop (-d) (by intro j hj; rw [map_neg,hd j hj,neg_zero])
  rw [map_neg] at h
  linarith [stop d hd]

private lemma selectRows [DecidableEq α] (A : Matrix ι α ℝ)
    (inj : Function.Injective A.mulVec) :
    ∃ f : α → ι, IsUnit (A.submatrix f id).det := by
  classical
  obtain ⟨κ,g,hg,span,li⟩ := exists_linearIndependent' ℝ A.row
  let : Fintype κ := Fintype.ofInjective g hg
  have size : Fintype.card α = Fintype.card κ := by
    have col := Matrix.mulVec_injective_iff.mp inj
    rw [linearIndependent_iff_card_eq_finrank_span.mp col,
      linearIndependent_iff_card_eq_finrank_span.mp li,Set.finrank,Set.finrank,
      span,← A.rank_eq_finrank_span_row,← A.rank_eq_finrank_span_cols]
  let e := Fintype.equivOfCardEq size
  refine ⟨g ∘ e, ?_⟩
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp
    (li.comp e e.injective))

variable [DecidableEq α]

private lemma detBound (A : Matrix α α ℤ)
    (h : ∀ i, ∑ j, |A i j| ≤ 8) : |A.det| ≤ 8 ^ Fintype.card α := by
  let f (g : α → α) := ∏ i, |A i (g i)|
  let c : Equiv.Perm α → (α → α) := fun σ => σ
  have inj : Function.Injective c := fun _ _ he => Equiv.ext (congrFun he)
  rw [← det_transpose,det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm α, f (c σ) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro σ _
      rw [abs_mul,Finset.abs_prod]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs,f,c]
    _ = ∑ g ∈ univ.image c, f g := (sum_image inj.injOn).symm
    _ ≤ ∑ g, f g := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro g _ _; exact prod_nonneg fun _ _ => abs_nonneg _)
    _ = ∏ i, ∑ j, |A i j| := (Fintype.prod_sum (κ := fun _ : α => α) (fun i j => |A i j|)).symm
    _ ≤ ∏ _i : α, (8 : ℤ) := prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun i _ => h i)
    _ = _ := by simp

private lemma roundGrid (A : Matrix α α ℤ) (b : α → ℤ) (x : α → ℝ)
    (row : ∀ i, ∑ j, |A i j| ≤ 4) (rhs : ∀ i, |b i| ≤ 1)
    (unit : IsUnit ((Int.castRingHom ℝ).mapMatrix A).det)
    (eq : (Int.castRingHom ℝ).mapMatrix A *ᵥ x = fun i => (b i : ℝ)) :
    ∃ (a : α → ℤ) (t : ℝ), 0 < t ∧ (∀ i, |a i| ≤ 8 ^ Fintype.card α) ∧
      ∀ i, (a i : ℝ) = t * x i := by
  let B := (Int.castRingHom ℝ).mapMatrix A
  have bound (i : α) : |A.cramer b i| ≤ 8 ^ Fintype.card α := by
    rw [cramer_apply]
    apply detBound
    intro r
    calc
      _ ≤ ∑ j, (|A r j| + if j = i then (1 : ℤ) else 0) := by
        apply sum_le_sum
        intro j _
        rw [updateCol_apply]
        split <;> linarith [rhs r,abs_nonneg (A r j)]
      _ ≤ _ := by rw [sum_add_distrib]; simp; linarith [row r]
  have cast (i : α) : (A.cramer b i : ℝ) = B.det * x i := by
    have e : (Int.castRingHom ℝ).mapMatrix (A.updateCol i b) =
        B.updateCol i (fun j => (b j : ℝ)) := by
      ext r j
      by_cases h : j = i <;> simp [B,h]
    rw [cramer_apply]
    change (Int.castRingHom ℝ) _ = _
    rw [RingHom.map_det,e,← cramer_apply,← eq,cramer_eq_adjugate_mulVec,
      mulVec_mulVec]
    change ((B.adjugate * B) *ᵥ x) i = _
    rw [adjugate_mul,smul_mulVec,one_mulVec]
    rfl
  rcases lt_or_gt_of_ne (show B.det ≠ 0 from unit.ne_zero) with neg | pos
  · refine ⟨fun i => -A.cramer b i,-B.det,neg_pos.mpr neg,fun i => by simpa using bound i,?_⟩
    intro i
    simp [cast]
  · exact ⟨A.cramer b,B.det,pos,bound,cast⟩

private def evalRow (r : α → ℤ) : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (fun i => (r i : ℝ)) ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

private lemma compress (R : ι → α → ℤ) (z : α → ℝ)
    (small : ∀ i, ∑ j, |R i j| ≤ 4)
    (sep : ∀ d, (∀ i, evalRow (R i) d = 0) → d = 0)
    (non : ∀ i, 0 ≤ evalRow (R i) z) :
    ∃ a : α → ℤ, (∀ i, |a i| ≤ 8 ^ Fintype.card α) ∧
      ∀ i, 0 ≤ evalRow (R i) (fun j => (a j : ℝ)) ∧
        (0 < evalRow (R i) z → 0 < evalRow (R i) (fun j => (a j : ℝ))) := by
  classical
  let L := fun i => evalRow (R i)
  let b (i) : ℤ := if 0 < L i z then 1 else 0
  have hb (i) : 0 ≤ b i ∧ |b i| ≤ 1 := by unfold b; split <;> norm_num
  have feas : ∃ y, ∀ i, (b i : ℝ) ≤ L i y := by
    let w i := if 0 < L i z then (L i z)⁻¹ else 0
    have nn (i) : 0 ≤ w i := by
      unfold w
      split
      · exact inv_nonneg.mpr (non i)
      · exact le_rfl
    refine ⟨(∑ j, w j) • z, fun i => ?_⟩
    rw [map_smul,smul_eq_mul]
    have h := mul_le_mul_of_nonneg_right
      (single_le_sum (f := w) (fun j _ => nn j) (mem_univ i)) (show 0 ≤ L i z from non i)
    apply le_trans _ h
    by_cases pos : 0 < L i z
    · simp [b,w,pos,inv_mul_cancel₀ pos.ne']
    · simp [b,w,pos]
  obtain ⟨x,ok,full⟩ := vertex L (fun i => (b i : ℝ)) sep feas
  let T := { i : ι // (b i : ℝ) = L i x }
  let A : Matrix T α ℝ := Matrix.of fun i j => (R i.val j : ℝ)
  have inj : Function.Injective A.mulVec := by
    intro u v eq
    apply sub_eq_zero.mp
    apply full
    intro i hi
    rw [map_sub,sub_eq_zero]
    exact congrFun eq (⟨i,hi⟩ : T)
  obtain ⟨g,hu⟩ := selectRows A inj
  let B : Matrix α α ℤ := Matrix.of fun i => R (g i).val
  obtain ⟨a,t,ht,bound,cast⟩ := roundGrid B (fun i => b (g i).val) x
    (fun i => small _) (fun i => (hb _).2) hu (funext fun i => (g i).property.symm)
  refine ⟨a,bound,fun i => ?_⟩
  change 0 ≤ L i _ ∧ (0 < L i z → 0 < L i _)
  rw [show (fun j => (a j : ℝ)) = t • x from funext cast,map_smul,smul_eq_mul]
  refine ⟨mul_nonneg ht.le (le_trans (by exact_mod_cast (hb i).1) (ok i)),fun h => ?_⟩
  have le := ok i
  simp [b,h] at le
  exact mul_pos ht (by linarith)

private def e (i : α) (j : α) : ℤ := if j = i then 1 else 0
private def cmp (i j k l : α) := e k + e l - e i - e j

private lemma cmp_small (i j k l : α) : ∑ m, |cmp i j k l m| ≤ 4 := by
  have one (r : α) : ∑ m, |e r m| = 1 := by simp [e,abs_ite]
  calc
    _ ≤ ∑ m, (|e k m| + |e l m| + |e i m| + |e j m|) := by
      apply sum_le_sum
      intro m _
      simp only [cmp,Pi.sub_apply,Pi.add_apply]
      exact (abs_sub _ _).trans (add_le_add_left
        ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    _ = 4 := by rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,one,one,one,one]; norm_num

private lemma eval_e (x : α → ℝ) (i : α) : evalRow (e i) x = x i := by
  change ∑ j, (e i j : ℝ) * x j = _
  simp [e,ite_mul]

private lemma eval_cmp (x : α → ℝ) (i j k l : α) :
    evalRow (cmp i j k l) x = x k + x l - x i - x j := by
  change ∑ m, (cmp i j k l m : ℝ) * x m = _
  simp [cmp,e,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,ite_mul]

end PairGrid

open PairGrid

theorem OMA.solution : OMA.R_wpc_x_plus_y_sorting_R1_H2_R1.H1 := by
  classical
  intro α _ z
  let S := (Icc (fun _ : α => (-4 : ℤ)) (fun _ => 4)).filter
    fun r => (∑ i, |r i|) ≤ 4 ∧ 0 ≤ evalRow r z
  have mem (r : α → ℤ) (h : ∑ i, |r i| ≤ 4) (pos : 0 ≤ evalRow r z) : r ∈ S := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,h,pos⟩
    · intro i
      exact (abs_le.mp ((single_le_sum (f := fun j => |r j|) (fun j _ => abs_nonneg _) (mem_univ i)).trans h)).1
    · intro i
      exact (abs_le.mp ((single_le_sum (f := fun j => |r j|) (fun j _ => abs_nonneg _) (mem_univ i)).trans h)).2
  have sep (d : α → ℝ) (hd : ∀ r : S, evalRow r.val d = 0) : d = 0 := by
    ext i
    have neg (x : α → ℝ) : evalRow (-e i) x = -x i := by
      change ∑ j, ((-e i) j : ℝ) * x j = _
      simp [PairGrid.e,ite_mul]
    rcases le_total 0 (z i) with h | h
    · have eq := hd ⟨e i,mem _ (by simp [PairGrid.e,abs_ite]) (by rwa [eval_e])⟩
      exact (eval_e d i).symm.trans eq
    · have eq := hd ⟨-e i,mem _ (by simp [PairGrid.e,abs_ite]) (by rw [neg]; linarith)⟩
      exact neg_eq_zero.mp ((neg d).symm.trans eq)
  obtain ⟨a,bound,keep⟩ := compress (fun r : S => r.val) z
    (fun r => (mem_filter.mp r.property).2.1) sep (fun r => (mem_filter.mp r.property).2.2)
  refine ⟨a,bound,fun i j k l => ?_⟩
  let y : α → ℝ := fun i => (a i : ℝ)
  have h : z i + z j ≤ z k + z l ↔ y i + y j ≤ y k + y l := by
    constructor
    · intro le
      have pos : 0 ≤ evalRow (cmp i j k l) z := by rw [eval_cmp]; linarith
      have res : 0 ≤ evalRow (cmp i j k l) y := (keep ⟨_,mem _ (cmp_small i j k l) pos⟩).1
      rw [eval_cmp] at res
      linarith
    · contrapose!
      intro lt
      have pos : 0 < evalRow (cmp k l i j) z := by rw [eval_cmp]; linarith
      have res : 0 < evalRow (cmp k l i j) y := (keep ⟨_,mem _ (cmp_small k l i j) pos.le⟩).2 pos
      rw [eval_cmp] at res
      linarith
  unfold y at h
  exact_mod_cast h
