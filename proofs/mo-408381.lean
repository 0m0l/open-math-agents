import OMAStatements.S_mo_408381
import Mathlib

/-!
In exponential coordinates the derivative of multiplication is vector
addition, as seen by restricting it to the two coordinate axes. The
three disjoint spectral projections consequently give identity derivative
for the factor map. In the matrix case each conjugated entry is multiplied
by a power of an eigenvalue ratio. Convergence preserves the determinant.
For the quarter turn, conjugation is periodic and small noncentral shears
lie outside the product.
-/
noncomputable section
namespace HorosphericalProof
open OMA.S_mo_408381
open Filter Topology Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι]

variable {G : Type*} [Group G] [TopologicalSpace G]

def chartMul (c : Coordinates ι G) (xy : V ι × V ι) := c.log (c.exp xy.1 * c.exp xy.2)

theorem mulDerivative (μ : V ι × V ι → V ι)
    (smooth : ContDiffAt ℝ ω μ (0,0))
    (hx : (fun x : V ι => μ (x,0)) =ᶠ[𝓝 0] id)
    (hy : (fun y : V ι => μ (0,y)) =ᶠ[𝓝 0] id) :
    HasFDerivAt μ
      (ContinuousLinearMap.fst ℝ (V ι) (V ι) + ContinuousLinearMap.snd ℝ (V ι) (V ι)) (0,0) := by
  let L := fderiv ℝ μ (0,0)
  have hl : HasFDerivAt μ L (0,0) := (smooth.differentiableAt (by simp)).hasFDerivAt
  have left := (hl.comp (f:=fun x : V ι => (x,0)) 0 (hasFDerivAt_prodMk_left (0:V ι) (0:V ι))).congr_of_eventuallyEq hx.symm
  have right := (hl.comp (f:=fun x : V ι => (0,x)) 0 (hasFDerivAt_prodMk_right (0:V ι) (0:V ι))).congr_of_eventuallyEq hy.symm
  have e1 := left.unique (hasFDerivAt_id (𝕜:=ℝ) (0:V ι))
  have e2 := right.unique (hasFDerivAt_id (𝕜:=ℝ) (0:V ι))
  convert hl using 1
  apply ContinuousLinearMap.ext
  intro x
  have h1 := congrArg (fun (T : V ι →L[ℝ] V ι) => T x.1) e1
  have h2 := congrArg (fun (T : V ι →L[ℝ] V ι) => T x.2) e2
  change L (x.1,0) = x.1 at h1
  change L (0,x.2) = x.2 at h2
  have hr := L.map_add (x.1,0) (0,x.2)
  simpa [h1,h2] using hr.symm

@[simp] theorem project_apply (p : ι → Prop) [DecidablePred p] (x : V ι) (i : ι) :
    project p x i = if p i then x i else 0 := by
  dsimp [project]; split <;> rfl
end HorosphericalProof
end

noncomputable section
namespace HorosphericalProof
open OMA.S_mo_408381
open Filter Topology Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι]

def composeThree (μ : V ι × V ι → V ι) (r : ι → ℝ) (x : V ι) : V ι :=
  μ (μ (centerP r x, plusP r x),minusP r x)

theorem threeInverse {μ : V ι × V ι → V ι} (r : ι → ℝ)
    (smooth : ContDiffAt ℝ ω μ (0,0))
    (hx : (fun x : V ι => μ (x,0)) =ᶠ[𝓝 0] id)
    (hy : (fun y : V ι => μ (0,y)) =ᶠ[𝓝 0] id) :
    LocalAnalyticInverse (composeThree μ r) := by
  let C := centerP r
  let P := plusP r
  let N := minusP r
  let A := ContinuousLinearMap.fst ℝ (V ι) (V ι) + ContinuousLinearMap.snd ℝ (V ι) (V ι)
  have dm := mulDerivative μ smooth hx hy
  have z : μ (0,0)=0 := hx.self_of_nhds
  have dz : HasFDerivAt (fun x => μ (C x,P x)) (A.comp (C.prod P)) 0 := by
    exact (by simpa only [map_zero] using dm : HasFDerivAt μ A (C 0,P 0)).comp 0
      (C.hasFDerivAt.prodMk P.hasFDerivAt)
  have dy : HasFDerivAt (composeThree μ r) (A.comp ((A.comp (C.prod P)).prod N)) 0 := by
    exact (by simpa only [map_zero,z] using dm : HasFDerivAt μ A (μ (C 0,P 0),N 0)).comp 0
      (dz.prodMk N.hasFDerivAt)
  have total : A.comp ((A.comp (C.prod P)).prod N) = ContinuousLinearMap.id ℝ (V ι) := by
    apply ContinuousLinearMap.ext
    intro x
    funext i
    change (centerP r x i + plusP r x i) + minusP r x i=x i
    rcases lt_trichotomy (r i) 1 with h|h|h
    · simp [centerP,plusP,minusP,h,h.ne,h.not_gt]
    · simp [centerP,plusP,minusP,h]
    · simp [centerP,plusP,minusP,h,h.ne',h.not_gt]
  rw [total] at dy
  have sm1 : ContDiffAt ℝ ω (fun x => μ (C x,P x)) 0 :=
    (by simpa only [map_zero] using smooth : ContDiffAt ℝ ω μ (C 0,P 0)).comp 0
      (C.contDiff.contDiffAt.prodMk P.contDiff.contDiffAt)
  have sm : ContDiffAt ℝ ω (composeThree μ r) 0 :=
    (by simpa only [map_zero,z] using smooth : ContDiffAt ℝ ω μ (μ (C 0,P 0),N 0)).comp 0
      (sm1.prodMk N.contDiff.contDiffAt)
  let F := composeThree μ r
  have f0 : F 0=0 := by simp [F,composeThree,z]
  let I := ContinuousLinearEquiv.refl ℝ (V ι)
  have dI : HasFDerivAt F (I : V ι →L[ℝ] V ι) 0 := dy
  let e := sm.toOpenPartialHomeomorph F dI (by simp)
  have src : (0:V ι)∈e.source := sm.mem_toOpenPartialHomeomorph_source dI (by simp)
  have co : (e : V ι → V ι)=F := rfl
  have tgt : (0:V ι)∈e.target := by rw [←f0];exact e.map_source src
  have g0 : e.symm 0=0 := by simpa only [co,f0] using e.left_inv src
  refine ⟨f0,sm,e.symm,g0,e.contDiffAt_symm tgt (by simpa only [co,g0] using dI) (by simpa only [co,g0] using sm),e.eventually_left_inverse src,?_⟩
  simpa only [co,f0] using e.eventually_right_inverse' src
end HorosphericalProof
end

noncomputable section
namespace HorosphericalProof
open OMA.S_mo_408381
open Filter Topology Set
variable {ι : Type*} [Fintype ι] {G : Type*} [Group G] [TopologicalSpace G]

theorem scales_pow {a : G} {c : Coordinates ι G} {r : ι → ℝ} (h : scales a c r)
    (n : ℕ) (x : V ι) :
    (a^n)⁻¹*c.exp x*a^n = c.exp (fun i => r i^n*x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = a⁻¹*((a^n)⁻¹*c.exp x*a^n)*a := by rw [pow_succ, mul_inv_rev]; group
      _ = _ := by rw [ih,h]; congr 1; funext i; rw [pow_succ]; ring

theorem scales_inv {a : G} {c : Coordinates ι G} {r : ι → ℝ}
    (h : scales a c r) (hr : ∀ i, 0<r i) : scales a⁻¹ c (fun i => (r i)⁻¹) := by
  intro x
  have inv := h (fun i => (r i)⁻¹ * x i)
  have f : (fun i => r i * ((r i)⁻¹ * x i))=x := by
    funext i;rw [←mul_assoc,mul_inv_cancel₀ (hr i).ne',one_mul]
  rw [f] at inv
  rw [←inv]
  group

theorem scale_contracts {a : G} {c : Coordinates ι G} {r : ι → ℝ}
    (h : scales a c r) (hr : ∀ i,0<r i) (x : V ι) (hx : ∀ i, 1 ≤ r i → x i=0) :
    contractedBy a (c.exp x) := by
  have cv : Tendsto (fun n : ℕ => fun i => r i^n*x i) atTop (𝓝 (0:V ι)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases small : r i < 1
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hr i).le small).mul_const (x i)
    · simp [hx i (le_of_not_gt small)]
  have out := c.exp_cont.tendsto.comp cv
  simpa only [contractedBy,scales_pow h,c.exp_zero,Function.comp_def] using out

theorem neutral_commutes {a : G} {c : Coordinates ι G} {r : ι → ℝ}
    (h : scales a c r) (x : V ι) (hx : ∀ i, r i ≠ 1 → x i=0) : Commute a (c.exp x) := by
  have f : (fun i => r i * x i)=x := by
    funext i;by_cases eq : r i=1 <;> simp [eq,hx]
  have z := h x
  rw [f] at z
  change a * c.exp x = c.exp x * a
  calc
    _ = a*(a⁻¹*c.exp x*a) := by rw [z]
    _ = _ := by group
end HorosphericalProof
end

noncomputable section
namespace HorosphericalProof
open OMA.S_mo_408381
open Filter Topology Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι] {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]

theorem generalSplit (c : Coordinates ι G) (a : G) (r : ι → ℝ) (hr : ∀ i, 0<r i)
    (action : scales a c r) : SplitConclusion c a r := by
  let F := composeThree (chartMul c) r
  let H := groupProduct c r
  have inv : LocalAnalyticInverse F := threeInverse r c.smooth_mul
    (by simpa [Filter.EventuallyEq,chartMul,c.exp_zero] using c.log_exp)
    (by simpa [Filter.EventuallyEq,chartMul,c.exp_zero] using c.log_exp)
  obtain ⟨fz,fs,J,jz,js,left,right⟩ := inv
  have cv (p : V ι →L[ℝ] V ι) : Tendsto (fun x => c.exp (p x)) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def,c.exp_zero] using c.exp_cont.tendsto.comp (p.continuous.tendsto' 0 0 (map_zero p))
  have cv2 : Tendsto (fun x => c.exp (centerP r x)*c.exp (plusP r x)) (𝓝 0) (𝓝 1) := by
    simpa using (cv (centerP r)).mul (cv (plusP r))
  have cv3 : Tendsto H (𝓝 0) (𝓝 1) := by
    change Tendsto (fun x => (c.exp (centerP r x)*c.exp (plusP r x))*c.exp (minusP r x)) _ _
    simpa using cv2.mul (cv (minusP r))
  have near12 : ∀ᶠ x in 𝓝 (0:V ι), c.exp (c.log (c.exp (centerP r x)*c.exp (plusP r x))) =
      c.exp (centerP r x)*c.exp (plusP r x) :=
    cv2.eventually c.exp_log
  have eq : F =ᶠ[𝓝 0] (fun x => c.log (H x)) := by
    filter_upwards [near12] with x hx
    dsimp [F,composeThree,chartMul,H,groupProduct]
    rw [hx]
  have z : c.log (H 0)=0 := eq.self_of_nhds.symm.trans fz
  have jt : Tendsto J (𝓝 0) (𝓝 0) := by simpa [jz] using js.continuousAt.tendsto
  have right' : ∀ᶠ y in 𝓝 0, c.log (H (J y))=y := by
    filter_upwards [right,jt.eventually eq] with y hy he
    exact he.symm.trans hy
  refine ⟨⟨z,fs.congr_of_eventuallyEq eq.symm,J,jz,js,?_,right'⟩,?_,?_⟩
  · filter_upwards [eq,left] with x hx hy
    rwa [←hx]
  · intro x
    refine ⟨neutral_commutes action _ (fun i hi => by simp [centerP,hi]),
      scale_contracts action hr _ (fun i hi => by simp [plusP,not_lt.mpr hi]),
      scale_contracts (scales_inv action hr) (fun i => inv_pos.mpr (hr i)) _ ?_⟩
    intro i hi
    have le : r i ≤ 1 := (one_le_inv₀ (hr i)).mp hi
    simp [minusP,not_lt.mpr le]
  · have lt : Tendsto c.log (𝓝 1) (𝓝 0) := by simpa [c.log_one] using c.log_cont.tendsto
    have prodt := cv3.comp (jt.comp lt)
    filter_upwards [lt.eventually right',prodt.eventually c.exp_log,c.exp_log] with g h hg hg'
    refine ⟨J (c.log g),?_⟩
    exact hg.symm.trans ((congrArg c.exp h).trans hg')
end HorosphericalProof
end

noncomputable section
namespace HorosphericalProof
open OMA.S_mo_408381
open Matrix Filter Topology Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem offset_entries (A : Mat ι) : offset (entries A)=A := by
  ext i j; simp [offset,entries]

@[simp] theorem entries_offset (x : V (ι × ι)) : entries (offset x)=x := by
  funext ij; simp [offset,entries]

@[simp] theorem offset_at_zero : offset (0:V (ι × ι))=(1:Mat ι) := by ext i j;simp [offset]

@[simp] theorem entries_at_one : entries (1:Mat ι)=0 := by ext ij;simp [entries]

def matrixLaw (p : V (ι × ι) × V (ι × ι)) := entries (offset p.1 * offset p.2)

theorem matrixLaw_smooth : ContDiff ℝ ω (@matrixLaw ι _ _) := by
  apply contDiff_pi.mpr
  intro ij
  dsimp [matrixLaw,entries,offset,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply]
  fun_prop

theorem matrixInverse (d : ι → ℝ) : LocalAnalyticInverse (fun x => entries (matrixProduct d x)) := by
  have inv := threeInverse (ratios d) (matrixLaw_smooth.contDiffAt (x:=(0,0)))
    (by filter_upwards with x; simp [matrixLaw])
    (by filter_upwards with x; simp [matrixLaw])
  have eq : composeThree matrixLaw (ratios d)=(fun x => entries (matrixProduct d x)) := by
    funext x; simp [composeThree,matrixLaw,matrixProduct]
  rwa [eq] at inv

theorem entries_cont : Continuous (@entries ι _) := by
  apply continuous_pi;intro ij
  dsimp [entries]
  fun_prop
end HorosphericalProof
end

noncomputable section
namespace HorosphericalProof
open OMA.S_mo_408381
open Matrix Filter Topology Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diagonalConjugate (d : ι → ℝ) (n : ℕ) (A : Mat ι) : Mat ι :=
  diagonal (fun i => (d i)⁻¹ ^ n) * A * diagonal (fun j => (d j)^n)

def diagonalContracts (d : ι → ℝ) (A : Mat ι) : Prop :=
  Tendsto (fun n => diagonalConjugate d n A) atTop (𝓝 1)

theorem diagonalEntry (d : ι → ℝ) (hd : ∀ i, 0<d i) (n : ℕ) (x : V (ι × ι)) (i j : ι) :
    diagonalConjugate d n (offset x) i j =
      (1 : Mat ι) i j + ratios d (i,j)^n*x (i,j) := by
  dsimp [diagonalConjugate,ratios]
  rw [mul_diagonal,diagonal_mul]
  simp only [offset,Matrix.add_apply,Matrix.of_apply]
  by_cases e : i=j
  · subst j
    rw [div_self (hd i).ne',one_pow,one_mul,inv_pow]
    field_simp [(hd i).ne']
  · rw [Matrix.one_apply_ne e,zero_add,zero_add,div_pow,div_eq_mul_inv,inv_pow]
    ring

theorem diagonalDet (d : ι → ℝ) (hd : ∀ i, 0<d i) (n : ℕ) (A : Mat ι) :
    (diagonalConjugate d n A).det=A.det := by
  rw [diagonalConjugate,det_mul,det_mul,det_diagonal,det_diagonal]
  calc
    _ = (∏ i, (d i)⁻¹^n * d i^n) * A.det := by rw [Finset.prod_mul_distrib];ring
    _ = _ := by
      have cancel (i : ι) : (d i)⁻¹^n*d i^n=1 := by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (hd i).ne')]
      simp only [cancel,Finset.prod_const_one,one_mul]

theorem diag_contracts_support (d : ι → ℝ) (hd : ∀ i,0<d i) (x : V (ι × ι))
    (h : ∀ i j, 1 ≤ ratios d (i,j) → x (i,j)=0) : diagonalContracts d (offset x) := by
  apply tendsto_pi_nhds.mpr;intro i
  apply tendsto_pi_nhds.mpr;intro j
  simp only [diagonalEntry d hd]
  suffices hh : Tendsto (fun n : ℕ => ratios d (i,j)^n*x (i,j)) atTop (𝓝 0) by
    simpa only [add_zero] using hh.const_add ((1:Mat ι) i j)
  by_cases sm : ratios d (i,j)<1
  · have pos : 0 ≤ ratios d (i,j) := (div_pos (hd j) (hd i)).le
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pos sm).mul_const (x (i,j))
  · simp [h i j (le_of_not_gt sm)]

theorem det_of_contraction {d : ι → ℝ} (hd : ∀ i,0<d i) {A : Mat ι} (h : diagonalContracts d A) :
    A.det=1 := by
  have hh := (continuous_id.matrix_det.tendsto (1:Mat ι)).comp h
  have lim : Tendsto (fun _ : ℕ => A.det) atTop (𝓝 1) := by
    simpa [Function.comp_def,diagonalDet d hd] using hh
  exact tendsto_nhds_unique tendsto_const_nhds lim

theorem center_matrix (d : ι → ℝ) (hd : ∀ i,0<d i) (x : V (ι × ι)) :
    Commute (diagonal d) (offset (centerP (ratios d) x)) := by
  apply Matrix.ext;intro i j
  rw [diagonal_mul,mul_diagonal]
  by_cases eq : i = j
  · subst j; exact mul_comm _ _
  · simp only [offset,Matrix.add_apply,Matrix.one_apply_ne eq,zero_add,Matrix.of_apply,centerP,project_apply]
    by_cases same : ratios d (i,j) = 1
    · have dd : d j=d i := (div_eq_one_iff_eq (hd i).ne').1 same
      simp [same,dd,mul_comm]
    · simp [same]

theorem plus_matrix (d : ι → ℝ) (hd : ∀ i,0<d i) (x : V (ι × ι)) :
    diagonalContracts d (offset (plusP (ratios d) x)) :=
  diag_contracts_support d hd _ fun i j h => by simp [plusP,not_lt.mpr h]

theorem minus_matrix (d : ι → ℝ) (hd : ∀ i,0<d i) (x : V (ι × ι)) :
    diagonalContracts (fun i => (d i)⁻¹) (offset (minusP (ratios d) x)) := by
  apply diag_contracts_support _ (fun i => inv_pos.mpr (hd i))
  intro i j h
  have hpos : 0<ratios d (i,j) := div_pos (hd j) (hd i)
  have he : ratios (fun i => (d i)⁻¹) (i,j) = (ratios d (i,j))⁻¹ := by simp [ratios,inv_div,div_eq_mul_inv,mul_comm]
  rw [he] at h
  simp [minusP,not_lt.mpr ((one_le_inv₀ hpos).mp h)]
end HorosphericalProof
end

noncomputable section
namespace HorosphericalProof
open OMA.S_mo_408381
open Matrix Filter Topology Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contraction_iff_support (d : ι → ℝ) (hd : ∀ i, 0<d i) (x : V (ι × ι)) :
    diagonalContracts d (offset x) ↔ ∀ i j, 1 ≤ ratios d (i,j) → x (i,j)=0 := by
  refine ⟨?_,diag_contracts_support d hd x⟩
  intro h i j hge
  have hh := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j
  simp only [diagonalEntry d hd] at hh
  have cv : Tendsto (fun n : ℕ => ratios d (i,j)^n*x (i,j)) atTop (𝓝 0) := by
    simpa using hh.sub_const ((1:Mat ι) i j)
  have bd (n : ℕ) : |x (i,j)| ≤ |ratios d (i,j)^n*x (i,j)| := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg (zero_le_one.trans hge) n)]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hge)
  have z : |x (i,j)| ≤ 0 := by simpa using ge_of_tendsto' cv.abs bd
  exact abs_nonpos_iff.mp z

theorem centralizer_iff (d : ι → ℝ) (hd : ∀ i,0<d i) (A : Mat ι) :
    Commute (diagonal d) A ↔ centerP (ratios d) (entries A)=entries A := by
  constructor
  · intro h
    funext ij
    obtain ⟨i,j⟩ := ij
    simp only [centerP,project_apply]
    split
    · rfl
    · rename_i hn
      have ne : d j≠d i := by
        intro he;apply hn; exact (div_eq_one_iff_eq (hd i).ne').mpr he
      have ij : i≠j := fun e => ne (by rw [e])
      have eq := congrArg (fun B : Mat ι => B i j) h.eq
      simp only [diagonal_mul,mul_diagonal] at eq
      have z : A i j=0 := by
        apply (mul_eq_zero.mp (show (d i-d j)*A i j=0 by linarith)).resolve_left
        exact sub_ne_zero.mpr ne.symm
      simp [entries,ij,z,Matrix.one_apply_ne ij]
  · intro h
    have hc := center_matrix d hd (entries A)
    rwa [h,offset_entries] at hc

theorem contracted_iff_project (d : ι → ℝ) (hd : ∀ i,0<d i) (A : Mat ι) :
    diagonalContracts d A ↔ plusP (ratios d) (entries A)=entries A := by
  have iff := contraction_iff_support d hd (entries A)
  rw [offset_entries] at iff
  refine iff.trans ⟨?_,?_⟩
  · intro h
    funext ij
    by_cases small : ratios d ij<1
    · simp [plusP,small]
    · simpa [plusP,small] using (h ij.1 ij.2 (le_of_not_gt small)).symm
  · intro h i j hij
    simpa [plusP,not_lt.mpr hij] using (congrFun h (i,j)).symm

theorem inverse_contracted_iff_project (d : ι → ℝ) (hd : ∀ i,0<d i) (A : Mat ι) :
    diagonalContracts (fun i => (d i)⁻¹) A ↔ minusP (ratios d) (entries A)=entries A := by
  rw [contracted_iff_project _ (fun i => inv_pos.mpr (hd i))]
  have eq : plusP (ratios (fun i => (d i)⁻¹)) = minusP (ratios d) := by
    apply ContinuousLinearMap.ext;intro x;funext ij
    have pos : 0<ratios d ij := div_pos (hd _) (hd _)
    have h : ratios (fun i => (d i)⁻¹) ij = (ratios d ij)⁻¹ := by simp [ratios,inv_div,div_eq_mul_inv,mul_comm]
    simp [plusP,minusP,h,inv_lt_one₀ pos]
  rw [eq]
end HorosphericalProof
end

noncomputable section
namespace HorosphericalProof
open OMA.S_mo_408381
open Matrix Filter Topology Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diag_pow {d : ι → ℝ} {a : SL ι} (ha : a.1=diagonal d) (n : ℕ) :
    (a^n).1=diagonal (fun i => (d i)^n) := by
  induction n with
  | zero => simp [diagonal_one]
  | succ n ih =>
    rw [pow_succ]
    change (a^n).1*a.1=_
    rw [ih,ha,diagonal_mul_diagonal]
    congr 1

theorem diag_inv {d : ι → ℝ} (hd : ∀ i, 0<d i) {a : SL ι} (ha : a.1=diagonal d) :
    (a⁻¹).1 = diagonal (fun i => (d i)⁻¹) := by
  let D : Mat ι := diagonal (fun i => (d i)⁻¹)
  have au : a.1 * D=1 := by
    rw [ha,diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (hd _).ne',diagonal_one]
  calc
    _ = (a⁻¹).1 * (a.1*D) := by rw [au,mul_one]
    _ = _ := by
      have cancel : (a⁻¹).1*a.1=(1:Mat ι) := congrArg (fun u : SL ι => u.1) (inv_mul_cancel a)
      rw [←mul_assoc,cancel,one_mul]

theorem slConj_eq {d : ι → ℝ} (hd : ∀ i, 0<d i) {a : SL ι} (ha : a.1=diagonal d)
    (u : SL ι) : slContracts a u ↔ diagonalContracts d u.1 := by
  have inv := diag_inv hd ha
  have h (n : ℕ) : (((a ^ n)⁻¹*u*a^n).1 : Mat ι)=diagonalConjugate d n u.1 := by
    rw [←inv_pow]
    change (a⁻¹ ^n).1*u.1*(a^n).1 = _
    rw [diag_pow ha,diag_pow inv]
    rfl
  simp only [slContracts,h,diagonalContracts]

theorem specialSplit (d : ι → ℝ) (hd : ∀ i,0<d i) (a : SL ι) (ha : a.1=diagonal d) :
    MatrixConclusion d a := by
  have pos := matrixInverse d
  have inv := diag_inv hd ha
  have idp (i : ι) : 0 < (d i)⁻¹ := inv_pos.mpr (hd i)
  have CZ (u : SL ι) : Commute a u ↔ Commute (diagonal d) u.1 := by
    change a*u=u*a ↔ _
    rw [←ha]
    exact ⟨fun h => congrArg (fun v : SL ι => v.1) h, fun h => Subtype.ext (show a.1*u.1=u.1*a.1 from h)⟩
  refine ⟨pos,fun g => ⟨(CZ g).trans (centralizer_iff d hd g.1),
    (slConj_eq hd ha g).trans (contracted_iff_project d hd g.1),
    (slConj_eq idp inv g).trans (inverse_contracted_iff_project d hd g.1)⟩,?_⟩
  obtain ⟨_,_,J,_,_,_,right⟩ := pos
  have et : Tendsto entries (𝓝 (1:Mat ι)) (𝓝 0) := by
    simpa using entries_cont.tendsto (1:Mat ι)
  refine ⟨{A | entries (matrixProduct d (J (entries A)))=entries A},et.eventually right,?_⟩
  intro g h
  let x := J (entries g.1)
  have product : matrixProduct d x=g.1 := by
    simpa only [offset_entries] using congrArg offset (show entries (matrixProduct d x)=entries g.1 from h)
  let p : SL ι := ⟨offset (plusP (ratios d) x),det_of_contraction hd (plus_matrix d hd x)⟩
  let m : SL ι := ⟨offset (minusP (ratios d) x),det_of_contraction idp (minus_matrix d hd x)⟩
  have zd := congrArg det product
  change (offset (centerP (ratios d) x)*p.1*m.1).det=g.1.det at zd
  rw [det_mul,det_mul,p.2,m.2,g.2,mul_one,mul_one] at zd
  let z : SL ι := ⟨offset (centerP (ratios d) x),zd⟩
  exact ⟨z,p,m,(CZ z).mpr (center_matrix d hd x),(slConj_eq hd ha p).mpr (plus_matrix d hd x),
    (slConj_eq idp inv m).mpr (minus_matrix d hd x),Subtype.ext product.symm⟩
end HorosphericalProof
end

noncomputable section
namespace HorosphericalProof
open OMA.S_mo_408381
open Filter Topology Matrix

theorem finiteOrder {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : G → X) (inj : Function.Injective f) {a g : G} {m : ℕ} (hm : 0 < m)
    (period : a^m=1)
    (h : Tendsto (fun n : ℕ => f ((a^n)⁻¹*g*a^n)) atTop (𝓝 (f 1))) : g=1 := by
  have large : Tendsto (fun n : ℕ => m*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ m*n by nlinarith only [hm]) tendsto_id
  have hh := h.comp large
  apply inj
  simpa [Function.comp_def,pow_mul,period] using hh

def shear (t : ℝ) : G := ⟨!![1,t;0,1],by norm_num [det_fin_two_of]⟩

theorem rotationOrder : OMA.S_mo_408381.rotation^4=1 := by
  apply Subtype.ext
  change (!![0,-1;1,0] : M)^4=1
  rw [show (4:ℕ)=2+2 by decide,pow_add,pow_two]
  norm_num [Matrix.mul_fin_two]
  exact Matrix.one_fin_two.symm

theorem shear_central (t : ℝ) (h : shear t * OMA.S_mo_408381.rotation = OMA.S_mo_408381.rotation * shear t) : t=0 := by
  have h00 := congrArg (fun g : G => g.1 0 0) h
  change (((shear t).1 * OMA.S_mo_408381.rotation.1 : M) 0 0) = (((OMA.S_mo_408381.rotation.1 * (shear t).1 : M)) 0 0) at h00
  simpa [shear,OMA.S_mo_408381.rotation,Matrix.mul_apply,Fin.sum_univ_two] using h00

theorem shear_zero : shear 0=1 := by
  apply Subtype.ext
  change (!![1,0;0,1] : M)=1
  simp [Matrix.one_fin_two]

theorem shear_cont : Continuous (fun t : ℝ => (shear t).1) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [shear] <;> fun_prop
end HorosphericalProof
end

noncomputable section
namespace HorosphericalProof
open OMA.S_mo_408381
open Filter Topology Matrix Set

theorem trivialContraction {a g : G} {q : ℕ} (hq : 0<q) (ha : a^q=1)
    (hg : contracts a g) : g=1 :=
  finiteOrder (fun x : G => x.1) Subtype.val_injective (a:=a) (g:=g) hq ha hg

theorem rotation_not_product : ¬productNear OMA.S_mo_408381.rotation := by
  rintro ⟨V,hV,full⟩
  have t : Tendsto (fun t : ℝ => (shear t).1) (𝓝 0) (𝓝 (1:M)) := by
    have hh := shear_cont.tendsto 0
    change Tendsto _ _ (𝓝 (shear 0).1) at hh
    rw [shear_zero] at hh
    exact hh
  have near : {t : ℝ | (shear t).1 ∈ V} ∈ 𝓝 0 := t hV
  obtain ⟨e,he,ball⟩ := Metric.mem_nhds_iff.mp near
  have inside : e/2 ∈ Metric.ball (0:ℝ) e := by
    simp [Metric.mem_ball,abs_of_pos he,half_lt_self he]
  obtain ⟨z,p,m,hz,hp,hm,eq⟩ := full _ (ball inside)
  have p1 := trivialContraction (by decide : 0<4) rotationOrder hp
  have m1 := trivialContraction (by decide : 0<4)
    (show (OMA.S_mo_408381.rotation⁻¹)^4=1 by rw [inv_pow,rotationOrder,inv_one]) hm
  have ez : shear (e/2)=z := by simpa [p1,m1] using eq
  have zero := shear_central (e/2) (ez ▸ hz)
  linarith
end HorosphericalProof
end

noncomputable section
namespace HorosphericalProof
open OMA.S_mo_408381
open Matrix Set

def circleMatrix (q : Circle) : G :=
  ⟨!![(q:ℂ).re,-(q:ℂ).im;(q:ℂ).im,(q:ℂ).re],by
    simp only [det_fin_two_of,neg_mul,sub_neg_eq_add]
    simpa only [Complex.normSq_apply] using Circle.normSq_coe q⟩

def rotations : Circle →* G where
  toFun := circleMatrix
  map_one' := by apply Subtype.ext; simp [circleMatrix,Matrix.one_fin_two]
  map_mul' x y := by
    apply Subtype.ext
    change (circleMatrix (x*y)).1 = ((circleMatrix x).1 * (circleMatrix y).1 : M)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circleMatrix,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring

def quarter : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

theorem quarter_image : rotations quarter=OMA.S_mo_408381.rotation := by
  apply Subtype.ext
  change (circleMatrix quarter).1=OMA.S_mo_408381.rotation.1
  simp [circleMatrix,quarter,OMA.S_mo_408381.rotation]

theorem rotations_injective : Function.Injective rotations := by
  intro x y he
  apply Circle.ext
  apply Complex.ext
  · exact congrArg (fun g : G => g.1 0 0) he
  · exact congrArg (fun g : G => g.1 1 0) he

theorem rotations_continuous : Continuous (fun z : Circle => (rotations z).1) := by
  apply continuous_pi;intro i;apply continuous_pi;intro j
  fin_cases i <;> fin_cases j <;> simp [rotations,circleMatrix] <;> fun_prop

theorem rotations_centralizer (g : G) : Commute g OMA.S_mo_408381.rotation ↔ g ∈ rotations.range := by
  constructor
  · intro h
    induction g using Matrix.SpecialLinearGroup.fin_two_induction with
    | h a b c d det =>
      let g : G := ⟨!![a,b;c,d],by rwa [Matrix.det_fin_two_of]⟩
      change g*OMA.S_mo_408381.rotation=OMA.S_mo_408381.rotation*g at h
      have hh : (g.1 * OMA.S_mo_408381.rotation.1 : M) = (OMA.S_mo_408381.rotation.1*g.1 : M) := congrArg Subtype.val h
      have i := congrArg (fun m : M => m 0 0) hh
      have j := congrArg (fun m : M => m 0 1) hh
      simp [g,OMA.S_mo_408381.rotation,Matrix.mul_apply,Fin.sum_univ_two] at i j
      have b' : b= -c := by linarith
      have d' : d=a := by linarith
      let z : ℂ := ⟨a,c⟩
      have norm : ‖z‖=1 := by
        have sq := Complex.sq_norm z
        rw [Complex.normSq_apply] at sq
        change ‖z‖^2=a*a+c*c at sq
        rw [b',d'] at det
        nlinarith [norm_nonneg z]
      refine ⟨⟨z,mem_sphere_zero_iff_norm.mpr norm⟩,?_⟩
      apply Subtype.ext
      change (!![a,-c;c,a] : M)=!![a,b;c,d]
      rw [b',d']
  · rintro ⟨q,rfl⟩
    rw [←quarter_image]
    exact (Commute.all q quarter).map rotations

theorem maximal_circle : ∀ H : Subgroup G, rotations.range ≤ H →
    (∀ x ∈ H, ∀ y ∈ H, Commute x y) → H=rotations.range := by
  intro H incl comm
  apply le_antisymm _ incl
  intro x hx
  exact (rotations_centralizer x).mp (comm x hx OMA.S_mo_408381.rotation (incl ⟨quarter,quarter_image⟩))
end HorosphericalProof
end

open OMA.S_mo_408381 HorosphericalProof in
theorem OMA.solution : type_of% @OMA.S_mo_408381.main := by
  refine ⟨?_,?_,rotations,rotations_injective,rotations_continuous,⟨quarter,quarter_image⟩,
    maximal_circle,rotation_not_product⟩
  · intro ι _ _ d hd a ha
    exact specialSplit d hd a ha
  · intro ι K _ _ _ _ c a r hr act
    exact generalSplit c a r hr act
