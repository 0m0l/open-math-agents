import OMAStatements.S_mo_339012
import Mathlib

/-!
The half-open cells partition the cube exactly. Translation and dilation
give the branch Jacobian. Pairing corresponding inverse branches contracts
distances on every iterate. The uniform oscillation estimate gives the
continuous-density result, and approximation by bounded continuous
functions extends mixing to integrable densities.
-/
noncomputable section
namespace OMA.S_mo_339012.Proof
open Set MeasureTheory Filter
open scoped Topology

theorem mem_cube {d : ℕ} {x : E d} : x∈cube d ↔ ∀ i, 0≤x i ∧ x i<1 := by simp [cube]

theorem mem_cell {d m : ℕ} {x : E d} {a : Digit d m} :
    x∈cell a ↔ ∀ i, (a i:ℝ)/m ≤ x i ∧ x i < ((a i:ℝ)+1)/m := by simp [cell]

theorem cube_meas (d : ℕ) : MeasurableSet (cube d) := MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem cell_meas {d m : ℕ} (a : Digit d m) : MeasurableSet (cell a) := MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem cube_mass (d : ℕ) : volume (cube d)=1 := by
  simpa [cube] using Real.volume_pi_Ico (a:=(0:E d)) (b:=fun _ => (1:ℝ))

theorem expand_meas {d : ℕ} (m : ℕ) : Measurable (@expand d m) := by
  apply measurable_pi_lambda;intro i;dsimp [expand];fun_prop

theorem step_cont {d m : ℕ} (a : Digit d m) : Continuous (step a) := by
  apply continuous_pi;intro i;dsimp [step];fun_prop

theorem step_cell {d m : ℕ} (hm : 0 < m) (a : Digit d m) {x : E d} (hx : x∈cube d) :
    step a x∈cell a := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  intro i _
  obtain ⟨le,lt⟩ := mem_cube.mp hx i
  exact ⟨(div_le_div_iff_of_pos_right pos).mpr (by linarith),
    (div_lt_div_iff_of_pos_right pos).mpr (by linarith)⟩

theorem cell_cube {d m : ℕ} (hm : 0 < m) (a : Digit d m) : cell a ⊆ cube d := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  intro x hx i _
  obtain ⟨lo,hi⟩ := mem_cell.mp hx i
  have amax : (a i:ℝ)+1 ≤ m := by exact_mod_cast (a i).isLt
  exact ⟨(div_nonneg (Nat.cast_nonneg _) pos.le).trans lo,hi.trans_le ((div_le_iff₀ pos).mpr (by linarith))⟩

theorem expand_step {d m : ℕ} (hm : 0 < m) (a : Digit d m) {x : E d} (hx : x∈cube d) :
    expand m (step a x)=x := by
  funext i
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have cancel : (m:ℝ) * ((x i+(a i:ℝ))/m)=x i+(a i:ℝ) := by field_simp [pos.ne']
  simp [expand,step,cancel,Int.fract_eq_self.mpr (mem_cube.mp hx i)]

theorem digits {d m : ℕ} (hm : 0 < m) {x : E d} (hx : x∈cube d) : ∃ a : Digit d m, x∈cell a := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have hfloor (i : Fin d) : ⌊(m:ℝ)*x i⌋₊ < m := by
    apply (Nat.floor_lt (mul_nonneg pos.le (mem_cube.mp hx i).1)).mpr
    simpa using mul_lt_mul_of_pos_left (mem_cube.mp hx i).2 pos
  let a (i : Fin d) : Fin m := ⟨_,hfloor i⟩
  refine ⟨a,mem_cell.mpr ?_⟩
  intro i
  exact ⟨(div_le_iff₀ pos).mpr (by simpa [a,mul_comm] using Nat.floor_le (mul_nonneg pos.le (mem_cube.mp hx i).1)),
    (lt_div_iff₀ pos).mpr (by simpa [a,mul_comm] using Nat.lt_floor_add_one ((m:ℝ)*x i))⟩

theorem distinct_cells {d m : ℕ} (hm : 0 < m) : Pairwise (fun a b : Digit d m => Disjoint (cell a) (cell b)) := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x ha hb
  apply hab
  funext i
  apply Fin.ext
  obtain ⟨la,ua⟩ := mem_cell.mp ha i
  obtain ⟨lb,ub⟩ := mem_cell.mp hb i
  have h1 := (div_lt_div_iff_of_pos_right pos).mp (la.trans_lt ub)
  have h2 := (div_lt_div_iff_of_pos_right pos).mp (lb.trans_lt ua)
  have h3 : (a i).val < (b i).val+1 := by exact_mod_cast h1
  have h4 : (b i).val < (a i).val+1 := by exact_mod_cast h2
  omega

theorem union_cells {d m : ℕ} (hm : 0 < m) : (⋃ a : Digit d m, cell a) = cube d :=
  Set.Subset.antisymm (Set.iUnion_subset (cell_cube hm)) (fun _ hx => Set.mem_iUnion.mpr (digits hm hx))
end OMA.S_mo_339012.Proof
end

noncomputable section
namespace OMA.S_mo_339012.Proof
open Set MeasureTheory Filter
open scoped Topology
variable {d m : ℕ}


theorem branch_preimage (hm : 0 < m) (a : Digit d m) : (step a) ⁻¹' cell a=cube d := by
  ext x
  constructor
  · intro hx
    apply mem_cube.mpr
    intro i
    have pos : 0 < (m:ℝ) := by exact_mod_cast hm
    obtain ⟨le,lt⟩ := mem_cell.mp hx i
    simp only [step,div_le_div_iff_of_pos_right pos,div_lt_div_iff_of_pos_right pos] at le lt
    exact ⟨by linarith,by linarith⟩
  · exact step_cell hm a

theorem branch_map (hm : 0 < m) (a : Digit d m) :
    (volume : Measure (E d)).map (step a) = ENNReal.ofReal ((m:ℝ)^d) • volume := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  let b : E d := fun i => (a i:ℝ)/m
  have eq : step a = (fun x : E d => b+x) ∘ (fun x : E d => (m:ℝ)⁻¹ • x) := by
    funext x i; change (x i+(a i:ℝ))/m=(a i:ℝ)/m+(m:ℝ)⁻¹*x i; ring
  rw [eq,←Measure.map_map (measurable_const_add b) (measurable_const_smul _),
    Measure.map_addHaar_smul volume (inv_ne_zero pos.ne'),Measure.map_smul,map_add_left_eq_self]
  simp [Module.finrank_pi,abs_of_nonneg (pow_nonneg pos.le _)]

theorem restricted_branch (hm : 0 < m) (a : Digit d m) :
    (volume.restrict (cube d)).map (step a) = ENNReal.ofReal ((m:ℝ)^d) • volume.restrict (cell a) := by
  rw [←branch_preimage hm a,←Measure.restrict_map (step_cont a).measurable (cell_meas a),
    branch_map hm,Measure.restrict_smul]

theorem branch_integral (hm : 0 < m) (a : Digit d m) {f : E d → ℝ} (hf : Measurable f) :
    ∫ x in cube d, f (step a x) = (m:ℝ)^d * ∫ y in cell a, f y := by
  rw [←integral_map (step_cont a).measurable.aemeasurable hf.aestronglyMeasurable,restricted_branch hm,
    integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg (Nat.cast_nonneg _) _),smul_eq_mul]

theorem continuous_integrable {f : E d → ℝ} (hf : Continuous f) : IntegrableOn f (cube d) := by
  apply (hf.continuousOn.integrableOn_compact (isCompact_Icc (α:=E d) (a:=0) (b:=1))).mono_set
  intro x hx
  exact ⟨fun i => (mem_cube.mp hx i).1,fun i => (mem_cube.mp hx i).2.le⟩

theorem transfer_cont (f : E d → ℝ) (hf : Continuous f) : Continuous (transfer m f) := by
  unfold transfer
  exact continuous_finsetSum _ (fun a _ => continuous_const.mul (hf.comp (step_cont a)))

theorem weight_sum (hm : 0 < m) : ∑ _a : Digit d m, weight d m = 1 := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  simp [weight,Fintype.card_pi,pos.ne',pow_ne_zero _ pos.ne']

theorem transfer_integral (hm : 0 < m) (f : E d → ℝ) (hf : Continuous f) :
    ∫ x in cube d, transfer m f x = ∫ x in cube d, f x := by
  unfold transfer
  rw [integral_finsetSum (f:=fun a x => weight d m * f (step a x)) _ (fun a _ => continuous_integrable (continuous_const.mul (hf.comp (step_cont a))))]
  conv_rhs => rw [←union_cells (d:=d) hm]
  rw [integral_iUnion_fintype cell_meas (distinct_cells hm)
    (fun a => (continuous_integrable hf).mono_set (cell_cube hm a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul,branch_integral hm a hf.measurable,←mul_assoc]
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  simp [weight,pow_ne_zero d pos.ne']
end OMA.S_mo_339012.Proof
end

noncomputable section
namespace OMA.S_mo_339012.Proof
open Set MeasureTheory Filter
open scoped Topology
variable {d m : ℕ}


theorem branch_dist (hm : 0 < m) (a : Digit d m) (x y : E d) :
    dist (step a x) (step a y) ≤ (m:ℝ)⁻¹ * dist x y := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  apply (dist_pi_le_iff (mul_nonneg (inv_nonneg.mpr pos.le) dist_nonneg)).mpr
  intro i
  have eq : step a x i-step a y i=(x i-y i)/m := by dsimp [step];ring
  rw [Real.dist_eq,eq,abs_div,abs_of_pos pos,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (inv_nonneg.mpr pos.le)

theorem diameter {x y : E d} (hx : x∈cube d) (hy : y∈cube d) : dist x y ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).mpr;intro i
  obtain ⟨px,qx⟩ := mem_cube.mp hx i
  obtain ⟨py,qy⟩ := mem_cube.mp hy i
  rw [Real.dist_eq,abs_le];constructor <;> linarith

theorem transferLip (hm : 0 < m) {f : E d → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (lip : ∀ x y, |f x-f y| ≤ K * dist x y) (x y : E d) :
    |transfer m f x-transfer m f y| ≤ K * (m:ℝ)⁻¹ * dist x y := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have wp : 0≤weight d m := by dsimp [weight]; positivity
  simp only [transfer,←Finset.sum_sub_distrib,←mul_sub]
  calc
    _ ≤ ∑ a : Digit d m, |weight d m * (f (step a x)-f (step a y))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Digit d m, weight d m * (K * ((m:ℝ)⁻¹ * dist x y)) := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul,abs_of_nonneg wp]
      exact mul_le_mul_of_nonneg_left ((lip _ _).trans (mul_le_mul_of_nonneg_left (branch_dist hm a x y) hk)) wp
    _ = _ := by rw [←Finset.sum_mul,weight_sum hm,one_mul,mul_assoc]

theorem iterLip (hm : 0 < m) {f : E d → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (lip : ∀ x y, |f x-f y| ≤ K * dist x y) (n : ℕ) (x y : E d) :
    |(transfer m)^[n] f x-(transfer m)^[n] f y| ≤ (K * ((m:ℝ)⁻¹)^n) * dist x y := by
  induction n generalizing x y with
  | zero => simpa using lip x y
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simpa [pow_succ,mul_assoc] using (transferLip hm (K:=K*((m:ℝ)⁻¹)^n) (by positivity) ih x y)

theorem iter_cont {f : E d → ℝ} (hf : Continuous f) (n : ℕ) : Continuous ((transfer m)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply'];exact transfer_cont _ ih

theorem iter_integral (hm : 0 < m) {f : E d → ℝ} (hf : Continuous f) (n : ℕ) :
    ∫ x in cube d, (transfer m)^[n] f x = ∫ x in cube d, f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',transfer_integral hm _ (iter_cont hf n),ih]

theorem probability (d : ℕ) : IsProbabilityMeasure (volume.restrict (cube d)) := by
  constructor; simp [cube_mass]

theorem sup_bound (hm : 0 < m) {K : NNReal} {f : E d → ℝ} (hf : LipschitzWith K f) (n : ℕ) {x : E d} (hx : x∈cube d) :
    |(transfer m)^[n] f x - ∫ y in cube d, f y| ≤ K * ((m:ℝ)⁻¹)^n := by
  letI := probability d
  let F := (transfer m)^[n] f
  have cv : Continuous F := iter_cont hf.continuous n
  have eq : F x - ∫ y in cube d, f y = ∫ y in cube d, F x-F y := by
    rw [integral_sub (integrable_const _) (continuous_integrable cv)]
    simp [F]; exact (iter_integral hm hf.continuous n).symm
  change |F x - ∫ y in cube d, f y| ≤ _
  rw [eq,←Real.norm_eq_abs]
  have bd : ∀ᵐ y ∂volume.restrict (cube d), ‖F x-F y‖ ≤ K * ((m:ℝ)⁻¹)^n := by
    filter_upwards [ae_restrict_mem (cube_meas d)] with y hy
    rw [Real.norm_eq_abs]
    have l := iterLip hm K.coe_nonneg (fun a b => hf.dist_le_mul a b) n x y
    exact l.trans (mul_le_of_le_one_right (by positivity) (diameter hx hy))
  simpa using norm_integral_le_of_norm_le_const bd
end OMA.S_mo_339012.Proof
end

noncomputable section
namespace OMA.S_mo_339012.Proof
open Set MeasureTheory Filter
open scoped Topology
variable {d m : ℕ}


theorem expand_cube (m : ℕ) (x : E d) : expand m x∈cube d :=
  mem_cube.mpr fun i => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem bounded_integrable {f : E d → ℝ} (hf : Measurable f) {B : ℝ} (bd : ∀ x∈cube d, |f x| ≤ B) :
    IntegrableOn f (cube d) := by
  letI := probability d
  apply (integrable_const B).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (cube_meas d)] with x hx
  simpa [Real.norm_eq_abs] using bd x hx

theorem cont_bdd {f : E d → ℝ} (hf : Continuous f) : ∃ C : ℝ, ∀ x∈cube d, |f x| ≤ C := by
  obtain ⟨C,h⟩ := (isCompact_Icc (α:=E d) (a:=0) (b:=1)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C,fun x hx => h _ ⟨fun i => (mem_cube.mp hx i).1,fun i => (mem_cube.mp hx i).2.le⟩⟩

theorem dual (hm : 0 < m) {f g : E d → ℝ} (hf : Continuous f) (hg : Measurable g)
    {B : ℝ} (bd : ∀ x∈cube d, |g x| ≤ B) :
    ∫ x in cube d, transfer m f x * g x = ∫ y in cube d, f y * g (expand m y) := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨C,cb⟩ := cont_bdd hf
  let H := fun y => f y * g (expand m y)
  have hH : Measurable H := hf.measurable.mul (hg.comp (expand_meas _))
  have hi : IntegrableOn H (cube d) := bounded_integrable hH (B:=C*B) fun y hy => by
    rw [show |H y|=|f y| * |g (expand m y)| from abs_mul _ _]
    exact mul_le_mul (cb y hy) (bd _ (expand_cube m y)) (abs_nonneg _) ((abs_nonneg _).trans (cb y hy))
  let F (a : Digit d m) (x : E d) := weight d m * (f (step a x)*g x)
  have fi (a : Digit d m) : IntegrableOn (F a) (cube d) := by
    apply bounded_integrable ((measurable_const.mul ((hf.measurable.comp (step_cont a).measurable).mul hg))) (B:=|weight d m| * (C*B))
    intro x hx
    dsimp [F]
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (cb _ (cell_cube hm a (step_cell hm a hx))) (bd _ hx)
      (abs_nonneg _) ((abs_nonneg _).trans (cb x hx))) (abs_nonneg _)
  have fe (x : E d) : transfer m f x * g x=∑ a, F a x := by simp [transfer,F,Finset.sum_mul,mul_assoc]
  simp_rw [fe]
  rw [integral_finsetSum _ (fun a _ => fi a)]
  change _ = ∫ y in cube d, H y
  conv_rhs => rw [←union_cells (d:=d) hm]
  rw [integral_iUnion_fintype cell_meas (distinct_cells hm) (fun a => hi.mono_set (cell_cube hm a))]
  apply Finset.sum_congr rfl
  intro a _
  have eq : ∀ᵐ x ∂volume.restrict (cube d), F a x=weight d m*H (step a x) := by
    filter_upwards [ae_restrict_mem (cube_meas d)] with x hx
    simp [F,H,expand_step hm a hx]
  rw [integral_congr_ae eq,integral_const_mul,branch_integral hm a hH,←mul_assoc]
  simp [weight,pow_ne_zero d pos.ne']

theorem iter_dual (hm : 0 < m) {f g : E d → ℝ} (hf : Continuous f) (hg : Measurable g)
    {B : ℝ} (bd : ∀ x∈cube d, |g x| ≤ B) (n : ℕ) :
    ∫ x in cube d, (transfer m)^[n] f x * g x = ∫ y in cube d, f y * g ((expand m)^[n] y) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (f:=transfer m)]
    rw [dual hm (iter_cont hf n) hg bd]
    simpa [Function.iterate_succ_apply'] using
      ih (g:=fun x => g (expand m x)) (hg.comp (expand_meas _)) (fun x _ => bd _ (expand_cube m x))
end OMA.S_mo_339012.Proof
end

noncomputable section
namespace OMA.S_mo_339012.Proof
open Set MeasureTheory Filter
open scoped Topology
variable {d m : ℕ}


theorem transfer_one (hm : 0 < m) (x : E d) : transfer m (fun _ => 1) x=1 := by
  simpa [transfer] using weight_sum (d:=d) hm

theorem measure_preserving (hm : 0 < m) : MeasurePreserving (@expand d m)
    (volume.restrict (cube d)) (volume.restrict (cube d)) := by
  let μ : Measure (E d) := volume.restrict (cube d)
  letI : IsProbabilityMeasure μ := probability d
  refine ⟨expand_meas _,Measure.ext (fun s hs => ?_)⟩
  let g : E d → ℝ := s.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hs
  have bd (x : E d) (_ : x∈cube d) : |g x| ≤ 1 := by
    by_cases h : x∈s <;> simp [g,h]
  have eq := dual hm (f:=fun _ => (1:ℝ)) continuous_const hg bd
  simp only [transfer_one hm,one_mul] at eq
  have gr : (fun y => g (expand m y)) = (expand m ⁻¹' s).indicator (fun _ => (1:ℝ)) := rfl
  change (∫ x, g x ∂μ)=(∫ x, g (expand m x) ∂μ) at eq
  rw [gr,integral_indicator (expand_meas m hs),integral_const] at eq
  simp only [g,integral_indicator hs,integral_const] at eq
  change μ.map (expand m) s=μ s
  rw [Measure.map_apply (expand_meas _) hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp
  simpa [Measure.real] using eq.symm

theorem mixing_bound (hm : 0 < m) {K : NNReal} {f g : E d → ℝ} (hf : LipschitzWith K f) (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (bd : ∀ x∈cube d, |g x| ≤ B) (n : ℕ) :
    |(∫ x in cube d, f x * g ((expand m)^[n] x)) -
     (∫ x in cube d, f x)*(∫ x in cube d, g x)| ≤ (K * ((m:ℝ)⁻¹)^n)*B := by
  letI := probability d
  let F := (transfer m)^[n] f
  let A := ∫ x in cube d, f x
  have cv : Continuous F := iter_cont hf.continuous n
  obtain ⟨C,cb⟩ := cont_bdd cv
  have hi : IntegrableOn (fun x => F x*g x) (cube d) :=
    bounded_integrable (cv.measurable.mul hg) (B:=C*B)
      fun x hx => by rw [abs_mul]; exact mul_le_mul (cb _ hx) (bd _ hx) (abs_nonneg _) ((abs_nonneg _).trans (cb _ hx))
  have eq : (∫ y in cube d, F y * g y) - A * (∫ y in cube d, g y) =
      ∫ y in cube d, (F y-A)*g y := by
    simp_rw [sub_mul]
    rw [integral_sub hi ((bounded_integrable hg bd).const_mul A), integral_const_mul]
  rw [←iter_dual hm hf.continuous hg bd n]
  change |(∫ y in cube d, F y * g y) - A * (∫ y in cube d, g y)| ≤ _
  rw [eq,←Real.norm_eq_abs]
  have b : ∀ᵐ y ∂volume.restrict (cube d), ‖(F y-A)*g y‖ ≤ (K * ((m:ℝ)⁻¹)^n)*B := by
    filter_upwards [ae_restrict_mem (cube_meas d)] with y hy
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (sup_bound hm hf n hy) (bd _ hy) (abs_nonneg _) (by positivity)
  simpa using norm_integral_le_of_norm_le_const b
end OMA.S_mo_339012.Proof
end

noncomputable section
namespace OMA.S_mo_339012.Proof
open Set MeasureTheory Filter
open scoped Topology
variable {d m : ℕ}


theorem oscillation (hm : 0 < m) {f : E d → ℝ} {δ ε : ℝ} (n : ℕ)
    (modulus : ∀ x∈cube d, ∀ y∈cube d, dist x y ≤ δ → |f x-f y| ≤ ε)
    {x y : E d} (hx : x∈cube d) (hy : y∈cube d) (hxy : (m:ℝ)⁻¹^n * dist x y ≤ δ) :
    |(transfer m)^[n] f x - (transfer m)^[n] f y| ≤ ε := by
  induction n generalizing x y with
  | zero => exact modulus _ hx _ hy (by simpa using hxy)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [transfer,←Finset.sum_sub_distrib,←mul_sub]
    calc
      _ ≤ ∑ a : Digit d m, |weight d m * ((transfer m)^[n] f (step a x) - (transfer m)^[n] f (step a y))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Digit d m, weight d m * ε := by
        apply Finset.sum_le_sum
        intro a _
        have wp : 0≤weight d m := by dsimp [weight]; positivity
        rw [abs_mul,abs_of_nonneg wp]
        apply mul_le_mul_of_nonneg_left _ wp
        apply ih (cell_cube hm a (step_cell hm a hx)) (cell_cube hm a (step_cell hm a hy))
        exact (mul_le_mul_of_nonneg_left (branch_dist hm a x y) (by positivity)).trans
          (by simpa [pow_succ,mul_assoc] using hxy)
      _ = ε := by rw [←Finset.sum_mul,weight_sum hm,one_mul]

theorem uniform_convergence (hm : 1 < m) {f : E d → ℝ} (hf : Continuous f) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∀ x∈cube d,
      |(transfer m)^[n] f x - ∫ y in cube d, f y| ≤ ε := by
  letI := probability d
  intro ε he
  have pos : 1 < (m:ℝ) := by exact_mod_cast hm
  let K := Icc (0:E d) 1
  have subset : cube d ⊆ K := fun _ hx => ⟨fun i => (mem_cube.mp hx i).1,fun i => (mem_cube.mp hx i).2.le⟩
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous (s:=K) hf.continuousOn
  obtain ⟨δ,hδ,md⟩ := Metric.uniformContinuousOn_iff.mp uc ε he
  have shrink := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith : 0≤(m:ℝ)))
    (inv_lt_one_of_one_lt₀ pos)
  filter_upwards [shrink.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  intro x hx
  let F := (transfer m)^[n] f
  have cv : Continuous F := iter_cont hf n
  have bd : ∀ y∈cube d, |F x-F y| ≤ ε := by
    intro y hy
    refine oscillation (show 0 < m by omega) n (δ:=δ/2) ?_ hx hy ?_
    · intro a ha b hb small
      exact (md a (subset ha) b (subset hb) (small.trans_lt (half_lt_self hδ))).le
    · exact (mul_le_of_le_one_right (by positivity) (diameter hx hy)).trans hn.le
  have eq : F x - ∫ y in cube d, f y = ∫ y in cube d, F x-F y := by
    rw [integral_sub (integrable_const _) (continuous_integrable cv)]
    simp [F];exact (iter_integral (show 0 < m by omega) hf n).symm
  change |F x - ∫ y in cube d, f y| ≤ _
  rw [eq,←Real.norm_eq_abs]
  have ae : ∀ᵐ y ∂volume.restrict (cube d), ‖F x-F y‖ ≤ ε :=
    (ae_restrict_mem (cube_meas d)).mono (fun y hy => bd y hy)
  simpa using norm_integral_le_of_norm_le_const ae
end OMA.S_mo_339012.Proof
end

noncomputable section
namespace OMA.S_mo_339012.Proof
open Set MeasureTheory Filter
open scoped Topology
variable {d m : ℕ}


theorem mixed_integrable {f g : E d → ℝ} (hf : IntegrableOn f (cube d)) (hg : Measurable g)
    {B : ℝ} (bd : ∀ x∈cube d, |g x| ≤ B) : IntegrableOn (fun x => f x*g x) (cube d) := by
  apply (hf.norm.mul_const B).mono' (hf.1.mul hg.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (cube_meas d)] with x hx
  simpa only [Real.norm_eq_abs,Pi.mul_apply,abs_mul] using mul_le_mul_of_nonneg_left (bd x hx) (abs_nonneg (f x))

theorem mixed_bound {f g : E d → ℝ} (hf : IntegrableOn f (cube d)) (hg : Measurable g)
    {B : ℝ} (bd : ∀ x∈cube d, |g x| ≤ B) :
    |∫ x in cube d, f x * g x| ≤ (∫ x in cube d, |f x|) * B := by
  rw [←Real.norm_eq_abs,←integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (mixed_integrable hf hg bd).norm (hf.norm.mul_const B)
  filter_upwards [ae_restrict_mem (cube_meas d)] with x hx
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (bd x hx) (abs_nonneg _)

theorem iter_on_cube (m n : ℕ) {x : E d} (hx : x∈cube d) : (expand m)^[n] x∈cube d := by
  cases n with
  | zero => exact hx
  | succ n => rw [Function.iterate_succ_apply'];exact expand_cube _ _

theorem continuous_corr (hm : 1 < m) {f g : E d → ℝ} (hf : Continuous f) (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (bd : ∀ x∈cube d, |g x| ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, |correlation m n f g| ≤ δ*B := by
  letI := probability d
  filter_upwards [uniform_convergence hm hf δ hδ] with n hn
  let F := (transfer m)^[n] f
  let A := ∫ x in cube d, f x
  have intF := continuous_integrable (iter_cont (m:=m) hf n)
  have diff : IntegrableOn (fun y => F y - A) (cube d) := intF.sub (integrable_const _)
  have bound : ∀ᵐ y ∂volume.restrict (cube d), |F y-A| ≤ δ :=
    (ae_restrict_mem (cube_meas d)).mono (fun y hy => hn y hy)
  have I : (∫ y in cube d, |F y - A|) ≤ δ := by
    simpa using integral_mono_ae diff.abs (integrable_const δ) bound
  have eq : correlation m n f g = ∫ y in cube d, (F y-A)*g y := by
    simp only [correlation,←iter_dual (show 0 < m by omega) hf hg bd n,sub_mul]
    rw [integral_sub (mixed_integrable intF hg bd) ((bounded_integrable hg bd).const_mul A),integral_const_mul]
  rw [eq]
  exact (mixed_bound diff hg bd).trans (mul_le_mul_of_nonneg_right I hB)

theorem strong_mixing (hm : 1 < m) {f g : E d → ℝ} (hf : IntegrableOn f (cube d)) (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (bd : ∀ x∈cube d, |g x| ≤ B) :
    Tendsto (fun n => correlation m n f g) atTop (𝓝 0) := by
  letI := probability d
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/(4*(B+1))
  have hp : 0<δ := by dsimp [δ]; positivity
  obtain ⟨h,approx,hi⟩ := hf.exists_boundedContinuous_integral_sub_le hp
  have iv : IntegrableOn (fun x => f x-h x) (cube d) := hf.sub hi
  have small : (∫ x in cube d, |f x-h x|) ≤ δ := approx
  have mean : |(∫ x in cube d, f x)-(∫ x in cube d, h x)| ≤ δ := by
    rw [←integral_sub hf hi,←Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans small
  have gb : |∫ x in cube d, g x| ≤ B := by
    have H := norm_integral_le_of_norm_le_const (μ:=volume.restrict (cube d)) ((ae_restrict_mem (cube_meas d)).mono
      (fun x hx => show ‖g x‖ ≤ B from bd x hx))
    simpa using H
  filter_upwards [continuous_corr hm h.continuous hg hB bd hp] with n cn
  let b := fun x : E d => g ((expand m)^[n] x)
  have mb : Measurable b := hg.comp (expand_meas m |>.iterate n)
  have bb (x) (hx : x∈cube d) : |b x| ≤ B := bd _ (iter_on_cube m n hx)
  have L := mixed_bound iv mb bb
  have close : |(∫ x in cube d, f x*b x)-(∫ x in cube d, h x*b x)| ≤ δ*B := by
    rw [← integral_sub (mixed_integrable hf mb bb) (mixed_integrable hi mb bb)]
    simp_rw [←sub_mul]
    exact L.trans (mul_le_mul_of_nonneg_right small hB)
  let A := ∫ x in cube d, f x
  let H := ∫ x in cube d, h x
  let G := ∫ x in cube d, g x
  have eq : correlation m n f g = correlation m n h g +
      ((∫ x in cube d, f x*b x)-(∫ x in cube d, h x*b x)) - (A-H)*G := by
    dsimp [correlation,A,H,G,b];ring
  have prod : |(A-H)*G| ≤ δ*B := by rw [abs_mul]; exact mul_le_mul mean gb (abs_nonneg _) hp.le
  have last : 3*(δ*B)<ε := by
    have ID : δ * (4*(B+1))=ε := by dsimp [δ]; field_simp
    nlinarith [mul_nonneg hp.le hB]
  rw [Real.dist_0_eq_abs,eq]
  have tri := abs_add_le (correlation m n h g) ((∫ x in cube d, f x*b x)-(∫ x in cube d, h x*b x))
  exact (abs_sub _ _).trans_lt (by linarith)
end OMA.S_mo_339012.Proof
end

noncomputable section
namespace OMA.S_mo_339012.Proof
open Set
variable {X κ : Type*} [PseudoMetricSpace X] [Fintype κ]

theorem branch_estimate (b : κ → X → X) (w : κ → X → ℝ) (f : X → ℝ)
    (ρ M K B : ℝ) (L : κ → ℝ) (hr : 0 ≤ ρ) (hk : 0 ≤ K) (hB : 0 ≤ B)
    (branch : ∀ i x y, dist (b i x) (b i y) ≤ ρ*dist x y)
    (positive : ∀ i x, 0 ≤ w i x) (mass : ∀ x, ∑ i, w i x ≤ M)
    (distortion : ∀ i x y, |w i x-w i y| ≤ L i*dist x y)
    (bound : ∀ x, |f x| ≤ B) (lip : ∀ x y, |f x-f y| ≤ K*dist x y) :
    (∀ x, |weighted b w f x| ≤ M*B) ∧
    ∀ x y, |weighted b w f x-weighted b w f y| ≤ (M*ρ*K+B*(∑ i,L i))*dist x y := by
  constructor
  · intro x
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, w i x*B := Finset.sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (positive i x)];exact mul_le_mul_of_nonneg_left (bound _) (positive i x)
      _ ≤ _ := by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (mass x) hB
  · intro x y
    rw [weighted,weighted,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    let D := dist x y
    have d0 : 0 ≤ D := dist_nonneg
    calc
      _ ≤ ∑ i, (w i x*(K*(ρ*D))+(L i*D)*B) := by
        apply Finset.sum_le_sum;intro i _
        have eq : w i x*f (b i x)-w i y*f (b i y) =
            w i x*(f (b i x)-f (b i y))+(w i x-w i y)*f (b i y) := by ring
        rw [eq]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul,abs_of_nonneg (positive i x)]
        exact add_le_add (mul_le_mul_of_nonneg_left ((lip _ _).trans (mul_le_mul_of_nonneg_left (branch i x y) hk)) (positive i x))
          (mul_le_mul (distortion i x y) (bound _) (abs_nonneg _) ((abs_nonneg _).trans (distortion i x y)))
      _ = (∑ i, w i x)*(K*(ρ*D)) + ((∑ i, L i)*D)*B := by
        rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul]
      _ ≤ M*(K*(ρ*D)) + ((∑ i, L i)*D)*B := by gcongr; exact mass x
      _ = _ := by dsimp [D];ring
end OMA.S_mo_339012.Proof
end

noncomputable section
namespace OMA.S_mo_339012.Proof
open Set MeasureTheory Filter
variable {d m : ℕ}

theorem step_expand (hm : 0 < m) (a : Digit d m) {x : E d} (hx : x∈cell a) :
    step a (expand m x)=x := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  funext i
  obtain ⟨le,lt⟩ := mem_cell.mp hx i
  have floor : ⌊(m:ℝ)*x i⌋ = ((a i).val : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨by simpa [mul_comm] using (div_le_iff₀ pos).mp le,
      by simpa [mul_comm] using (lt_div_iff₀ pos).mp lt⟩
  simp only [step,expand,Int.fract,floor,Int.cast_natCast,sub_add_cancel]
  field_simp [pos.ne']
end OMA.S_mo_339012.Proof
end

open OMA.S_mo_339012 OMA.S_mo_339012.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_339012.main := by
  constructor
  · intro d m hm
    have pos : 0 < m := by omega
    exact ⟨⟨union_cells pos,distinct_cells pos⟩,
      fun a => ⟨fun _ hx => ⟨step_cell pos a hx,expand_step pos a hx⟩,fun _ hy => step_expand pos a hy,branch_dist pos a⟩,
      ⟨cube_mass d,measure_preserving pos⟩,
      fun _ _ hf hg _ hb n => iter_dual pos hf hg hb n,
      fun _ _ hf n _ hx => sup_bound pos hf n hx,
      fun _ hf => uniform_convergence hm hf,
      fun _ _ _ hf hg _ hp hb n => mixing_bound pos hf hg hp hb n,
      fun _ _ hf hg _ hp hb => strong_mixing hm hf hg hp hb⟩
  · intro X κ _ _ b w f ρ M K B L hr _ hk hb
    exact branch_estimate b w f ρ M K B L hr hk hb
