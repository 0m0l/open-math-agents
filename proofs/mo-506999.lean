import OMAStatements.S_mo_506999
import Mathlib

namespace OMA.Aux506999
open OMA.S_mo_506999 Matrix Complex Finset Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable def sizeR (n : ℕ+) : ℝ := n.val
lemma size_pos (n : ℕ+) : 0 < sizeR n := by unfold sizeR; exact_mod_cast n.property
lemma trace_formula {n : ℕ+} (a : Mat n) :
    (traceNormed (star a*a)).re = (∑ j,∑ i, ‖a i j‖^2)/sizeR n := by
  unfold traceNormed sizeR
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.star_apply,Complex.re_sum,star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

noncomputable def flattenM {n : ℕ+} (a : Mat n) : EuclideanSpace ℂ (Fin n.val × Fin n.val) := WithLp.toLp 2 (fun ij => a ij.2 ij.1)
lemma hs_formula {n : ℕ+} (a : Mat n) : normTwo a = ‖flattenM a‖ / Real.sqrt (sizeR n) := by
  rw [normTwo,trace_formula,Real.sqrt_div (by positivity),PiLp.norm_eq_of_L2,Fintype.sum_prod_type]
  rfl
lemma hs_add {n : ℕ+} (a b : Mat n) : normTwo (a+b) ≤ normTwo a + normTwo b := by
  simp only [hs_formula,←add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (flattenM a) (flattenM b)) (Real.sqrt_nonneg _)
lemma hs_neg {n : ℕ+} (a : Mat n) : normTwo (-a)=normTwo a := by
  simp only [hs_formula]; congr 1; exact norm_neg (flattenM a)
lemma hs_diag {n : ℕ+} (v : Fin n.val → ℂ) :
    normTwo (Matrix.diagonal v) = Real.sqrt ((∑ i,‖v i‖^2)/sizeR n) := by
  rw [normTwo,trace_formula]; congr 2
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [Matrix.diagonal_apply_ne _ h]
  · simp
lemma hs_le {n : ℕ+} (a : Mat n) : normTwo a ≤ ‖a‖ := by
  have hc (j : Fin n.val) : (∑ i,‖a i j‖^2) ≤ ‖a‖^2 := by
    have h := Matrix.l2_opNorm_mulVec a (PiLp.single 2 j (1:ℂ))
    rw [PiLp.norm_single,norm_one,mul_one,PiLp.norm_eq_of_L2] at h
    have he : (PiLp.single 2 j (1:ℂ) : EuclideanSpace ℂ (Fin n.val)).ofLp = Pi.single j 1 := rfl
    rw [he,Matrix.mulVec_single_one] at h
    exact (Real.sqrt_le_left (norm_nonneg a)).mp h
  rw [normTwo,trace_formula,Real.sqrt_le_left (norm_nonneg _),div_le_iff₀ (size_pos _)]
  simpa [sizeR,mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc j)

noncomputable def wt (k : ℕ) : ℝ := (1/2:ℝ)^k
lemma wt_hs : HasSum wt 2 := by
  change HasSum (fun k:ℕ => (1/2:ℝ)^k) 2
  convert hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1) using 1 <;> norm_num
lemma wt_pos (k : ℕ) : 0<wt k := by unfold wt; positivity
noncomputable def piece {n : ℕ+} (a : Mat n) (k : ℕ) : Mat n := (wt k:ℂ) • a^(4^k)
noncomputable def F : Assignment 1 := fun _ x => ∑' k,piece (x.val 0) k
noncomputable def Q (N : ℕ) : FreeAlgebra ℂ (Fin 1) :=
  ∑ k∈range N,(wt k:ℂ) • (FreeAlgebra.ι ℂ (0:Fin 1))^(4^k)
lemma eval_Q {n : ℕ+} (x : MatrixTuple 1 n) (N : ℕ) :
    evalPoly (Q N) x = ∑ k∈range N,piece (x.val 0) k := by
  unfold evalPoly Q; rw [map_sum]; apply Finset.sum_congr rfl; intro k _
  rw [map_smul,map_pow, FreeAlgebra.lift_ι_apply]; rfl
lemma piece_bound {n : ℕ+} (x : MatrixTuple 1 n) (k : ℕ) : ‖piece (x.val 0) k‖ ≤ wt k := by
  rw [piece,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wt_pos _)]
  exact mul_le_of_le_one_right (wt_pos k).le ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (x.property 0).2))
lemma piece_sum {n : ℕ+} (x : MatrixTuple 1 n) : Summable (piece (x.val 0)) :=
  wt_hs.summable.of_norm_bounded (piece_bound x)
lemma F_bound {n : ℕ+} (x : MatrixTuple 1 n) : ‖F n x‖ ≤ 2 := (norm_tsum_le_tsum_norm (piece_sum x).norm).trans ((piece_sum x).norm.tsum_le_tsum (piece_bound x) wt_hs.summable) |>.trans_eq wt_hs.tsum_eq
lemma Q_bound {n : ℕ+} (x : MatrixTuple 1 n) (N : ℕ) : ‖evalPoly (Q N) x‖ ≤ 2 := by
  rw [eval_Q]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => piece_bound x k)).trans (sum_le_hasSum _ (fun k _ => (wt_pos _).le) wt_hs))
lemma F_Q_bound {n : ℕ+} (x : MatrixTuple 1 n) (N : ℕ) :
    normTwo (F n x-evalPoly (Q N) x) ≤ 2-∑ k∈range N,wt k := by
  rw [eval_Q]
  have ha := (piece_sum x).sum_add_tsum_nat_add N
  have hw := wt_hs.summable.sum_add_tsum_nat_add N
  rw [wt_hs.tsum_eq] at hw
  change _ + _ = F n x at ha
  rw [← ha,add_sub_cancel_left]
  apply (hs_le _).trans
  have ss := (summable_nat_add_iff N).mpr (piece_sum x)
  have sw := (summable_nat_add_iff N).mpr wt_hs.summable
  apply (norm_tsum_le_tsum_norm ss.norm).trans
  have he := ss.norm.tsum_le_tsum (fun k => piece_bound x (k+N)) sw
  linarith

noncomputable def unitX : MatrixTuple 1 1 := ⟨fun _ => 1, fun _ => ⟨IsSelfAdjoint.one _,le_of_eq (norm_one)⟩⟩
lemma F_unit : F 1 unitX = (2:ℂ) • (1:Mat 1) := by
  have hh := wt_hs.mapL Complex.ofRealCLM
  have hs := hh.smul_const (1:Mat 1)
  convert hs.tsum_eq using 1
  · simp [F,piece,unitX]
  · norm_num
lemma is_F : IsAssignment F := by
  have hB : BddAbove (assignmentNorms F) := ⟨2,by intro t ht; obtain ⟨n,x,e⟩ := ht; exact e ▸ F_bound x⟩
  refine ⟨hB,?_⟩
  intro s _ ε he
  have h0 : Tendsto (fun N => 2-∑ k∈range N,wt k) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (2:ℝ))).sub wt_hs.tendsto_sum_nat
  obtain ⟨N,hN⟩ := (h0.eventually_lt_const he).exists
  refine ⟨Q N,fun n y => (Q_bound y N).trans ?_,?_⟩
  · apply le_csSup hB
    exact ⟨1,unitX,by simp [F_unit,norm_smul]⟩
  · apply le_trans (Filter.limsup_le_of_le (a := 2-∑ k∈range N,wt k) ?_ (.of_forall fun i => F_Q_bound (s i).2 N)) hN.le
    exact isCoboundedUnder_le_of_le atTop (x := 0) fun i => Real.sqrt_nonneg _
end OMA.Aux506999
namespace OMA.Aux506999
open OMA.S_mo_506999 Matrix Complex Finset Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable def level (k : ℕ) : ℝ := Real.exp (-(4:ℝ)⁻¹^k)
lemma level_pos (k : ℕ) : 0<level k := Real.exp_pos _
lemma level_le (k : ℕ) : level k≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
lemma level_gap (k : ℕ) : 0≤1-level k ∧ 1-level k≤(4:ℝ)⁻¹^k := by
  exact ⟨sub_nonneg.mpr (level_le k),by have := Real.add_one_le_exp (-(4:ℝ)⁻¹^k); unfold level; linarith⟩
lemma level_pow (k : ℕ) : level k^(4^k) ≤ 1/2 := by
  unfold level
  rw [←Real.exp_nat_mul]
  have he : ((4^k:ℕ):ℝ)*(-(4:ℝ)⁻¹^k) = -1 := by push_cast; rw [inv_pow]; field_simp
  rw [he,Real.exp_neg]
  exact (inv_anti₀ (by norm_num : (0:ℝ)<2) (by linarith [Real.add_one_le_exp (1:ℝ)] : 2≤Real.exp 1)).trans_eq (by norm_num)

abbrev Tag (n : ℕ) := (k : Fin (n+1)) × (Fin (2^(n-k.val)) × Bool)
instance tag_inhabited (n : ℕ) : Nonempty (Tag n) := ⟨⟨0,⟨0,by positivity⟩,false⟩⟩
def dim (n : ℕ) : ℕ+ := ⟨Fintype.card (Tag n),Fintype.card_pos⟩
noncomputable def eFin (n : ℕ) : Tag n ≃ Fin (dim n).val := Fintype.equivFin _
def repCnt (n : ℕ) (k : ℕ) := 2^(n-k)
noncomputable def cw (K : Type*) [Field K] (k : ℕ) := (1/(2:K))^k
noncomputable def totalW (K : Type*) [Field K] (n : ℕ) := ∑ k∈range (n+1),cw K k
lemma scaled_count {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : k≤n) :
    cw K n*(repCnt n k:K)=cw K k := by
  unfold cw repCnt; push_cast
  rw [show n=k+(n-k) by omega] at *
  simp [pow_add,one_div,inv_pow]
lemma scaled_sum {K : Type*} [Field K] [CharZero K] (n : ℕ) (f : ℕ→Bool→K) :
    cw K n*(∑ i : Fin (dim n).val, f ((eFin n).symm i).1.val ((eFin n).symm i).2.2) =
      ∑ k∈range (n+1),cw K k*(f k false+f k true) := by
  rw [(eFin n).symm.sum_comp (fun i : Tag n => f i.1.val i.2.2)]
  rw [Fintype.sum_sigma]; simp_rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro k _
  rw [←mul_assoc]; have hh := scaled_count (K := K) (show k.val≤n by omega)
  unfold repCnt at hh; rw [hh]; ring
lemma scaled_dim (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    cw K n*((dim n).val:K) = 2*totalW K n := by
  have h := scaled_sum (K := K) n (fun _ _ => 1)
  simpa [totalW,mul_add,Finset.sum_add_distrib,two_mul] using h
lemma tag_avg {K : Type*} [Field K] [CharZero K] (n : ℕ) (f : ℕ→Bool→K) :
    (∑ i : Fin (dim n).val, f ((eFin n).symm i).1.val ((eFin n).symm i).2.2) / ((dim n).val:K) =
    (∑ k∈range (n+1),cw K k*(f k false+f k true)) / (2*totalW K n) := by
  rw [← scaled_dim,← scaled_sum]; exact (mul_div_mul_left _ _ (show cw K n ≠ 0 by exact pow_ne_zero _ (one_div_ne_zero (by norm_num)))).symm

noncomputable def value (sw : ℕ→Bool) (k : ℕ) (b : Bool) : ℝ := if b=sw k then 1 else level k
noncomputable def diagM (n : ℕ) (f : ℕ→Bool→ℂ) : Mat (dim n) :=
  Matrix.diagonal fun i => f ((eFin n).symm i).1.val ((eFin n).symm i).2.2
noncomputable def tuple (n : ℕ) (sw : ℕ→Bool) : MatrixTuple 1 (dim n) := by
  refine ⟨fun _ => diagM n (fun k b => (value sw k b:ℂ)),fun _ => ⟨?_,?_⟩⟩
  · unfold diagM; simp [IsSelfAdjoint,Matrix.star_eq_conjTranspose]
  · rw [diagM,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; rw [Complex.norm_real,Real.norm_eq_abs]; unfold value; split <;> simp [abs_of_pos (level_pos _),level_le]

noncomputable def sval (P : FreeAlgebra ℂ (Fin 1)) (z : ℂ) := FreeAlgebra.lift ℂ (fun _ => z) P

lemma scalar_eval (n : ℕ) (sw : ℕ→Bool) (P : FreeAlgebra ℂ (Fin 1)) :
    evalPoly P (tuple n sw) = diagM n (fun k b => sval P (value sw k b)) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp [sval,evalPoly,diagM,Matrix.algebraMap_eq_diagonal]
  | grade1 j => simp [sval,evalPoly,tuple]
  | mul a b ha hb =>
    simp only [evalPoly,map_mul] at *
    rw [ha,hb]; simp [diagM,Matrix.diagonal_mul_diagonal,sval]
  | add a b ha hb =>
    simp only [evalPoly,map_add] at *
    rw [ha,hb]; simp [diagM,←Matrix.diagonal_add,sval]

lemma sval_bdd (P : FreeAlgebra ℂ (Fin 1)) : ∃ B : ℝ, 0≤B ∧ ∀z:ℂ, ‖z‖≤1 → ‖sval P z‖≤B := by
  induction P using FreeAlgebra.induction with
  | grade0 c => exact ⟨‖c‖,norm_nonneg _,by simp [sval]⟩
  | grade1 j => exact ⟨1,zero_le_one,by simp [sval]⟩
  | mul a b ha hb =>
    obtain ⟨A,hA,ha⟩ := ha; obtain ⟨B,hB,hb⟩ := hb
    refine ⟨A*B,mul_nonneg hA hB,fun z hz => ?_⟩
    simpa [sval,norm_mul] using mul_le_mul (ha z hz) (hb z hz) (norm_nonneg _) hA
  | add a b ha hb =>
    obtain ⟨A,hA,ha⟩ := ha; obtain ⟨B,hB,hb⟩ := hb
    exact ⟨A+B,add_nonneg hA hB,fun z hz => by simpa [sval] using (norm_add_le (sval a z) (sval b z)).trans (add_le_add (ha z hz) (hb z hz))⟩

lemma trace_diagM (n : ℕ) (f : ℕ→Bool→ℂ) : traceNormed (diagM n f) =
    (∑ k∈range (n+1),cw ℂ k*(f k false+f k true))/(2*totalW ℂ n) := by
  unfold traceNormed diagM; rw [Matrix.trace_diagonal]; exact tag_avg _ _
lemma sum_vals (h : ℂ→ℂ) (sw : ℕ→Bool) (k : ℕ) :
    h (value sw k false)+h (value sw k true)=h 1+h (level k) := by
  cases he : sw k <;> simp [value,he,add_comm]
lemma trace_stage (P : FreeAlgebra ℂ (Fin 1)) (n : ℕ) (sw : ℕ→Bool) :
    traceNormed (evalPoly P (tuple n sw)) =
      (∑ k∈range (n+1),cw ℂ k*(sval P 1+sval P (level k))) / (2*totalW ℂ n) := by
  rw [scalar_eval,trace_diagM]; simp_rw [sum_vals]

def toggle (m k : ℕ) : Bool := decide (k=m)
noncomputable def seqM : MatrixSequence 1 := fun t =>
  ⟨dim (t/2),tuple (t/2) (if t%2=0 then (fun _ => false) else toggle ((t/2).unpair.1))⟩
lemma moments : MomentsConverge seqM := by
  intro P
  obtain ⟨B,hB,hp⟩ := sval_bdd P
  have hc : HasSum (cw ℂ) 2 := by
    change HasSum (fun k:ℕ => (1/(2:ℂ))^k) 2
    convert wt_hs.mapL Complex.ofRealCLM using 1 <;> simp [wt,Function.comp_def]
  have ht : Summable (fun k => cw ℂ k*(sval P 1+sval P (level k))) := by
    apply (wt_hs.summable.mul_right (B+B)).of_norm_bounded
    intro k
    rw [norm_mul]
    have hh : ‖cw ℂ k‖ = wt k := by simp [cw,wt,norm_div]
    rw [hh]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hp _ (by simp)) (hp _ (by simp [abs_of_pos (level_pos _),level_le])))) (wt_pos _).le
  have hd : Tendsto (fun n : ℕ => n/2+1) atTop atTop := tendsto_atTop.mpr (fun k => (eventually_ge_atTop (2*k)).mono (fun n h => by omega))
  refine ⟨(∑' k, cw ℂ k*(sval P 1+sval P (level k)))/(2*2),?_⟩
  have h := (ht.hasSum.tendsto_sum_nat.comp hd).div (tendsto_const_nhds.mul (hc.tendsto_sum_nat.comp hd)) (by norm_num : (2:ℂ)*2 ≠ 0)
  apply h.congr
  intro i; simp only [seqM,trace_stage,totalW]; rfl
end OMA.Aux506999
namespace OMA.Aux506999
open OMA.S_mo_506999 Matrix Complex Finset Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable def strength (n m : ℕ) := Real.sqrt (wt m/totalW ℝ n)
noncomputable def evalDiag (n : ℕ) (sw : ℕ→Bool) (f : ℝ→ℂ) := diagM n (fun k b => f (value sw k b))
lemma dist_diag (n m : ℕ) (hm : m≤n) (f : ℝ→ℂ) :
    normTwo (evalDiag n (fun _=>false) f - evalDiag n (toggle m) f) =
      ‖f 1 - f (level m)‖ * strength n m := by
  let d := fun k b => f (value (fun _=>false) k b) - f (value (toggle m) k b)
  have he : evalDiag n (fun _=>false) f - evalDiag n (toggle m) f = diagM n d := by
    unfold evalDiag diagM
    rw [←Matrix.diagonal_sub]
  rw [he,diagM,hs_diag]
  have hh := tag_avg n (fun k b => ‖d k b‖^2)
  change _ / sizeR (dim n) = _ at hh
  rw [hh]
  have hd (k : ℕ) : ‖d k false‖^2+‖d k true‖^2 = if k=m then 2*‖f 1-f (level m)‖^2 else 0 := by
    by_cases h:k=m
    · subst k; simp [d,value,toggle,norm_sub_rev,two_mul]
    · simp [d,value,toggle,h]
  simp_rw [hd,mul_ite,mul_zero]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr (by omega))]
  have hh' : cw ℝ m*(2*‖f 1-f (level m)‖^2)/(2*totalW ℝ n) =
      ‖f 1-f (level m)‖^2*(wt m/totalW ℝ n) := by unfold cw wt; ring
  rw [hh',Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]; rfl

lemma strength_lower (n m : ℕ) : Real.sqrt (wt m/2) ≤ strength n m := by
  apply Real.sqrt_le_sqrt
  have W : totalW ℝ n ≤ 2 := sum_le_hasSum _ (fun k _ => (wt_pos k).le) wt_hs
  have hW : 0<totalW ℝ n := Finset.sum_pos (fun k _ => wt_pos k) ⟨0,by simp⟩
  exact div_le_div_of_nonneg_left (wt_pos m).le hW W

noncomputable def pol (N : ℕ) (t : ℝ) := ∑ k ∈ range N,wt k*t^(4^k)
lemma eval_pol (N : ℕ) (t : ℝ) : sval (Q N) t = (pol N t : ℂ) := by
  unfold sval Q pol; rw [map_sum]; push_cast
  apply Finset.sum_congr rfl; intro k _
  rw [map_smul,map_pow,FreeAlgebra.lift_ι_apply]; rfl
lemma pol_gap (m N : ℕ) (hm : m<N) : wt m/2 ≤ pol N 1-pol N (level m) := by
  unfold pol; rw [← Finset.sum_sub_distrib]
  have nz (k : ℕ) (_ : k∈range N) : 0 ≤ wt k*1^(4^k)-wt k*(level m)^(4^k) := by
    rw [one_pow,mul_one]; exact sub_nonneg.mpr (mul_le_of_le_one_right (wt_pos _).le (pow_le_one₀ (level_pos _).le (level_le _)))
  have hh := Finset.single_le_sum nz (mem_range.mpr hm)
  simp only [one_pow,mul_one] at hh ⊢
  linarith [mul_le_mul_of_nonneg_left (level_pow m) (wt_pos m).le]

lemma Q_dist (m n N : ℕ) (hm : m≤n) (hN : m<N) :
    (wt m/2)*strength n m ≤ normTwo (evalPoly (Q N) (tuple n (fun _=>false))-evalPoly (Q N) (tuple n (toggle m))) := by
  rw [scalar_eval,scalar_eval]
  simp_rw [eval_pol]
  change _ ≤ normTwo (evalDiag n _ (fun t => (pol N t:ℂ)) - evalDiag n _ (fun t => (pol N t:ℂ)))
  rw [dist_diag _ _ hm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((pol_gap _ _ hN).trans (le_abs_self _)) (Real.sqrt_nonneg _)

lemma inp_dist (m n : ℕ) (hm : m≤n) (j : Fin 1) :
    normTwo ((tuple n (fun _=>false)).val j - (tuple n (toggle m)).val j) =
      (1-level m)*strength n m := by
  change normTwo (evalDiag n _ (fun t => (t:ℂ)) - evalDiag n _ (fun t => (t:ℂ))) = _
  rw [dist_diag _ _ hm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (level_gap _).1]

lemma geom_ratio (C : ℝ) (hC : 0<C) : ∃ m : ℕ,C*(1-level m)<wt m/2 := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*C) (by norm_num : (1:ℝ)<2)
  refine ⟨m,(mul_le_mul_of_nonneg_left (level_gap m).2 hC.le).trans_lt ?_⟩
  unfold wt
  have he : (4:ℝ)^m = (2^m:ℝ)^2 := by rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul]; ring_nf
  rw [inv_pow,he,one_div,inv_pow]
  have hp : 0<(2:ℝ)^m := by positivity
  field_simp; nlinarith [mul_pos hp (sub_pos.mpr hm)]

lemma four_errors {n : ℕ+} (a b c d e f : Mat n) :
    normTwo (a-f) ≤ normTwo (b-a) + normTwo (b-c) + normTwo (c-d) + normTwo (e-d) + normTwo (e-f) := by
  have h1 := hs_add (a-b) (b-c)
  have h2 := hs_add (a-c) (c-d)
  have h3 := hs_add (a-d) (d-e)
  have h4 := hs_add (a-e) (e-f)
  rw [sub_add_sub_cancel] at h1 h2 h3 h4
  have hr (x y : Mat n) : normTwo (x-y) = normTwo (y-x) := by simpa only [neg_sub] using hs_neg (y-x)
  rw [hr a b] at h1; rw [hr d e] at h3; linarith
end OMA.Aux506999
namespace OMA.Aux506999
open OMA.S_mo_506999 Matrix Complex Finset Filter Topology
open scoped Matrix.Norms.L2Operator

lemma fail_match (g : Assignment 1) (hg : IsUniformlyLipschitz g)
    (hf : Tendsto (fun i => normTwo (F (seqM i).1 (seqM i).2-g (seqM i).1 (seqM i).2)) atTop (𝓝 0)) : False := by
  obtain ⟨C,hC,hLip⟩ := hg
  obtain ⟨m,hm⟩ := geom_ratio C hC
  let E := (wt m/2-C*(1-level m))*Real.sqrt (wt m/2)
  have hE : 0<E := mul_pos (sub_pos.mpr hm) (Real.sqrt_pos.mpr (by have := wt_pos m; linarith))
  have h0 : Tendsto (fun N => 2-∑ k∈range N,wt k) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (2:ℝ))).sub wt_hs.tendsto_sum_nat
  obtain ⟨N,hN,hNm⟩ := ((h0.eventually_lt_const (by linarith : 0<E/8)).and (eventually_gt_atTop m)).exists
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hf.eventually_lt_const (by linarith : 0<E/8))
  let n := Nat.pair m M
  have hn : m≤n := Nat.left_le_pair _ _
  have hM' : M≤n := Nat.right_le_pair _ _
  let a := tuple n (fun _=>false)
  let b := tuple n (toggle m)
  have seqEq (i k : ℕ) (he : i/2=k) : seqM i = ⟨dim k,tuple k (if i%2=0 then (fun _ => false) else toggle (k.unpair.1))⟩ := by subst k; rfl
  have ha : seqM (2*n) = ⟨dim n,a⟩ := by rw [seqEq _ n (by omega),if_pos (by omega)]
  have hb : seqM (2*n+1) = ⟨dim n,b⟩ := by
    rw [seqEq _ n (by omega),if_neg (by omega),show n.unpair.1=m by simp [n]]
  have hay := hM (2*n) (by omega)
  have hby := hM (2*n+1) (by omega)
  rw [ha] at hay; rw [hb] at hby
  change normTwo (F (dim n) a-g (dim n) a) < _ at hay
  change normTwo (F (dim n) b-g (dim n) b) < _ at hby
  have hmid := hLip (dim n) a b
  have hr : (fun j : Fin 1 => normTwo (a.val j-b.val j)) = fun _ => (1-level m)*strength n m := funext (inp_dist m n hn)
  rw [hr,Set.range_const,csSup_singleton] at hmid
  have hh := four_errors (evalPoly (Q N) a) (F (dim n) a) (g (dim n) a) (g (dim n) b) (F (dim n) b) (evalPoly (Q N) b)
  have he : E ≤ (wt m/2-C*(1-level m))*strength n m := mul_le_mul_of_nonneg_left (strength_lower n m) (sub_nonneg.mpr hm.le)
  have haQ := F_Q_bound a N
  have hbQ := F_Q_bound b N
  have hl := Q_dist m n N hn hNm
  change _ ≤ normTwo (evalPoly (Q N) a - evalPoly (Q N) b) at hl
  linarith
end OMA.Aux506999

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506999.main) := by
  intro h
  obtain ⟨g,_,hg,he⟩ := h 1 (by decide) OMA.Aux506999.seqM OMA.Aux506999.F OMA.Aux506999.moments OMA.Aux506999.is_F
  exact OMA.Aux506999.fail_match g hg he
