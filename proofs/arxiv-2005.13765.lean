import OMAStatements.S_arxiv_2005_13765

namespace OMA.S_arxiv_2005_13765

open MeasureTheory
open scoped BigOperators Topology

noncomputable section
open Filter
open Complex (I)

set_option maxHeartbeats 800000 in
abbrev Pot := ℝ → ℂ

set_option maxHeartbeats 800000 in
def Q (k : ℂ) := 2 * I * k

set_option maxHeartbeats 800000 in
lemma Q_ne {k : ℂ} (hk : k ≠ 0) : Q k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hk

set_option maxHeartbeats 800000 in
def gap (q : ℂ) (d : ℝ) := (Complex.exp (q * d) - 1) / q

set_option maxHeartbeats 800000 in
def chain (q : ℂ) : {n : ℕ} → (Fin (n+1) → ℝ) → ℂ
  | 0, _ => 1
  | _+1, x => gap q (x 1 - x 0) * chain q (fun i => x i.succ)

set_option maxHeartbeats 800000 in
def kernelMat (k : ℂ) {n : ℕ} (x : Fin n → ℝ) :=
  Matrix.of fun i j => freeKernel k (x i) (x j)

/- Ordered determinant by elimination of the first row, then induction. -/
set_option maxHeartbeats 800000 in
lemma scalar_Q {k : ℂ} (hk : k ≠ 0) : I / (2 * k) = -1 / Q k := by
  unfold Q
  field_simp
  simp [Complex.I_sq]

set_option maxHeartbeats 800000 in
lemma kernel_head {k : ℂ} (hk : k ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    freeKernel k a a + -Complex.exp (I*k*↑(b-a)) * freeKernel k b a =
      gap (Q k) (b-a) := by
  simp only [freeKernel, sub_self, abs_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, abs_of_nonneg (sub_nonneg.mpr hab), scalar_Q hk, gap]
  rw [show Q k * ↑(b-a) = I*k*↑(b-a) + I*k*↑(b-a) by unfold Q; ring, Complex.exp_add]
  ring

set_option maxHeartbeats 800000 in
lemma kernel_tail (k : ℂ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    freeKernel k a c + -Complex.exp (I*k*↑(b-a)) * freeKernel k b c = 0 := by
  simp only [freeKernel, abs_of_nonpos (sub_nonpos.mpr (hab.trans hbc)),
    abs_of_nonpos (sub_nonpos.mpr hbc)]
  rw [show I*k*↑(-(a-c)) = I*k*↑(b-a) + I*k*↑(-(b-c)) by push_cast; ring,
    Complex.exp_add]
  ring

set_option maxHeartbeats 800000 in
lemma det_ordered {k : ℂ} (hk : k ≠ 0) {n : ℕ} (x : Fin (n+1) → ℝ)
    (hx : Monotone x) :
    (kernelMat k x).det = (-1 / Q k) * chain (Q k) x := by
  induction n with
  | zero =>
    change (kernelMat (n := 1) k x).det = _
    rw [Matrix.det_unique]
    simp [kernelMat, freeKernel, chain, scalar_Q hk]
  | succ n ih =>
    let M := kernelMat k x
    let c := -Complex.exp (I*k*↑(x 1 - x 0))
    let T := M.updateRow 0 (M 0 + c • M 1)
    have dT : T.det = M.det :=
      Matrix.det_updateRow_add_smul_self M (by simp : (0 : Fin (n+2)) ≠ 1) c
    have d0 : T 0 0 = gap (Q k) (x 1 - x 0) := by
      simp only [T, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact kernel_head hk (hx (Fin.zero_le _))
    have d1 (j : Fin (n+1)) : T 0 j.succ = 0 := by
      simp only [T, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact kernel_tail k (hx (Fin.zero_le 1)) (hx (Fin.succ_le_succ_iff.mpr (Fin.zero_le j) : (1 : Fin (n+2)) ≤ j.succ))
    have dtail : T.submatrix Fin.succ Fin.succ = kernelMat k (fun i => x i.succ) := by
      ext i j : 1
      simp [T, M, kernelMat]
    change M.det = _
    rw [← dT, Matrix.det_succ_row_zero, Fin.sum_univ_succ, d0, Fin.succAbove_zero, dtail,
      ih _ (fun _ _ h => hx (Fin.succ_le_succ_iff.mpr h))]
    simp [d1, chain]
    ring

/- Actual measurable representatives and a pointwise weighted ball. -/
set_option maxHeartbeats 800000 in
def W (t : ℝ) : ℝ := Real.exp (2*|t|) * ↑(Nat.factorial ⌊|t|⌋₊)

set_option maxHeartbeats 800000 in
lemma Wpos (t : ℝ) : 0 < W t :=
  mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _))

set_option maxHeartbeats 800000 in
def Bnd (u : Pot) (r : ℝ) : Prop := ∀ t, ‖u t‖ * W t ≤ r

set_option maxHeartbeats 800000 in
def Ball (u : Pot) : Prop := Measurable u ∧ Bnd u (1/8)

set_option maxHeartbeats 800000 in
lemma sharp_decay {u : Pot} (hu : Ball u) (N : ℝ) (hn : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, ‖u t‖ ≤ C * Real.exp (-(N*|t|)) := by
  let a := Real.exp N
  refine ⟨Real.exp a * a, mul_pos (Real.exp_pos _) (Real.exp_pos _), ?_⟩
  intro t
  let l := ⌊|t|⌋₊
  have hf : 0 < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hw : (l.factorial : ℝ) ≤ W t :=
    le_mul_of_one_le_left hf.le (Real.one_le_exp (by positivity))
  have hsmall : ‖u t‖ * l.factorial ≤ 1 :=
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans ((hu.2 t).trans (by norm_num))
  have hpow := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp a (Real.exp_pos _).le l)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ ‖u t‖ * Real.exp ((l : ℝ)*N + N) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have ht : |t| ≤ (l : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      nlinarith [mul_le_mul_of_nonneg_left ht hn]
    _ = ‖u t‖ * (a^l * a) := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ ‖u t‖ * ((Real.exp a * l.factorial) * a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
        (norm_nonneg _)
    _ = ‖u t‖ * l.factorial * (Real.exp a * a) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le hsmall

set_option maxHeartbeats 800000 in
lemma fast_decay {u : Pot} (hu : Ball u) : SuperExponential u := by
  intro N
  obtain ⟨C,hC,h⟩ := sharp_decay hu N (Nat.cast_nonneg _)
  exact ⟨C,hC,Eventually.of_forall h⟩

set_option maxHeartbeats 800000 in
lemma norm_series {ι : Type} {f : ι → ℂ} {g : ι → ℝ} {w b : ℝ} (hw : 0 < w)
    (hg : HasSum g b) (h : ∀ i, ‖f i‖ * w ≤ g i) :
    Summable f ∧ ‖∑' i, f i‖ * w ≤ b := by
  have hs : Summable f := (hg.summable.div_const w).of_norm_bounded
    (fun i => (le_div_iff₀ hw).mpr (h i))
  refine ⟨hs, ?_⟩
  calc
    _ ≤ (∑' i, ‖f i‖) * w := mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hs.norm) hw.le
    _ ≤ b := hasSum_le h (hs.norm.hasSum.mul_right w) hg

set_option maxHeartbeats 800000 in
lemma Wseries {ι : Type} [Countable ι] {F : ι → Pot} {g : ι → ℝ} {b : ℝ}
    (hm : ∀ i, Measurable (F i)) (hg : HasSum g b) (h : ∀ i, Bnd (F i) (g i)) :
    Measurable (fun t => ∑' i, F i t) ∧ Bnd (fun t => ∑' i, F i t) b :=
  ⟨Measurable.tsum hm, fun t => (norm_series (Wpos t) hg (fun i => h i t)).2⟩

/- The prescribed data. We sum directly on pairs of indices. At large positive
integer translates the first contributing term dominates the remaining series. -/
set_option maxHeartbeats 800000 in
def term (z : ℂ) (n : ℕ) : ℂ := z^n / n.factorial

set_option maxHeartbeats 800000 in
def shift (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) - p.2
set_option maxHeartbeats 800000 in
def box (s : ℝ) : Pot := fun t => if t ∈ Set.Ico s (s+1) then 1 else 0
set_option maxHeartbeats 800000 in
def coeff (p : ℕ × ℕ) := (1/1024 : ℂ) * term (1/64) p.1 * term (-1/64) p.2
set_option maxHeartbeats 800000 in
def dataTerm (p : ℕ × ℕ) : Pot := fun t => coeff p * box (shift p) t
set_option maxHeartbeats 800000 in
def target : Pot := fun t => ∑' p, dataTerm p t

set_option maxHeartbeats 800000 in
def geo (i : ℕ) := (1/4 : ℝ)^i
set_option maxHeartbeats 800000 in
def major (p : ℕ × ℕ) := 1/64 * (geo p.1 * geo p.2)

set_option maxHeartbeats 800000 in
lemma norm_term (z : ℂ) (n : ℕ) : ‖term z n‖ = ‖z‖^n / n.factorial := by
  simp [term, norm_pow]

set_option maxHeartbeats 800000 in
lemma major_hasSum : HasSum major (1/36) := by
  have h : HasSum geo (4/3) := by
    rw [show (4/3:ℝ) = (1-1/4)⁻¹ by norm_num]
    exact hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have hm := h.summable.mul_of_nonneg h.summable
    (fun i => by simp [geo]) (fun i => by simp [geo])
  have he := hm.tsum_prod
  simp only [h.summable.tsum_mul_left, h.tsum_eq, h.summable.tsum_mul_right] at he
  have hh := hm.hasSum.mul_left (1/64 : ℝ)
  rw [he] at hh
  rw [show (1/36:ℝ) = 1/64 * (4/3 * (4/3)) by norm_num]
  exact hh

set_option maxHeartbeats 800000 in
lemma exp_two_bound : Real.exp 2 ≤ 16 := by
  have h : Real.exp (1/2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [show (2:ℝ) = (4:ℕ) * (1/2:ℝ) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h _).trans (by norm_num)

set_option maxHeartbeats 800000 in
lemma weight_box (a b : ℕ) (t : ℝ) (ht : t ∈ Set.Ico (shift (a,b)) (shift (a,b)+1)) :
    W t ≤ (16^(a+b+1) * (a.factorial * (b.factorial : ℝ))) := by
  simp only [shift, Set.mem_Ico] at ht
  have h1 : |t| < (max a b : ℕ) + (1:ℝ) := by
    rw [abs_lt]
    have ha : (a : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_left a b
    have hb : (b : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_right a b
    constructor <;> linarith
  have h2 : ⌊|t|⌋₊ ≤ max a b := by
    by_contra! he
    have : ((max a b + 1 : ℕ) : ℝ) ≤ ⌊|t|⌋₊ := by exact_mod_cast he
    push_cast at this h1
    linarith [Nat.floor_le (abs_nonneg t)]
  have h3 : (Nat.factorial ⌊|t|⌋₊) ≤ a.factorial * b.factorial := by
    apply (Nat.factorial_le h2).trans
    rcases le_total a b with h|h
    · rw [max_eq_right h]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    · rw [max_eq_left h]
      exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have h4 : Real.exp (2*|t|) ≤ 16^(a+b+1) := by
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le exp_two_bound _)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : ((max a b : ℕ) : ℝ) ≤ ((a+b : ℕ) : ℝ) := by exact_mod_cast (by omega : max a b ≤ a+b)
    push_cast at *
    linarith
  exact mul_le_mul h4 (by exact_mod_cast h3) (by positivity) (by positivity)

set_option maxHeartbeats 800000 in
lemma data_bound (p : ℕ × ℕ) : Bnd (dataTerm p) (major p) := by
  rcases p with ⟨a,b⟩
  intro t
  by_cases ht : t ∈ Set.Ico (shift (a,b)) (shift (a,b)+1)
  · simp only [dataTerm, box, if_pos ht, mul_one]
    apply (mul_le_mul_of_nonneg_left (weight_box a b t ht) (norm_nonneg (coeff (a,b)))).trans
    have ha : (a.factorial : ℝ) ≠ 0 := by positivity
    have hb : (b.factorial : ℝ) ≠ 0 := by positivity
    simp only [coeff, norm_mul, norm_term, norm_div, norm_one, norm_neg, major, geo]
    norm_num
    rw [pow_succ, pow_add]
    field_simp
    ring_nf
    norm_num
    rw [mul_assoc _ (16^a) (16^b), mul_mul_mul_comm, ← mul_pow, ← mul_pow]
    norm_num
  · simp [dataTerm, box, ht, major, geo]

set_option maxHeartbeats 800000 in
lemma data_meas (p : ℕ × ℕ) : Measurable (dataTerm p) :=
  measurable_const.mul (Measurable.ite measurableSet_Ico measurable_const measurable_const)

set_option maxHeartbeats 800000 in
lemma target_small : Measurable target ∧ Bnd target (1/36) :=
  Wseries data_meas major_hasSum data_bound

set_option maxHeartbeats 800000 in
lemma coeff_shrink (a b : ℕ) :
    ‖coeff (a+1,b+1)‖ ≤ ‖coeff (a,b)‖ * (1/4) := by
  have ht (z : ℂ) (n : ℕ) : term z (n+1) = term z n * z / (n+1:ℂ) := by
    simp [term, pow_succ, Nat.factorial_succ, div_eq_mul_inv]
    ring
  have eq : coeff (a+1,b+1) =
      coeff (a,b) * ((1/64) * (-1/64)) / (((a:ℂ)+1)*(b+1)) := by
    simp only [coeff, ht, div_eq_mul_inv, mul_inv]
    ring
  rw [eq, norm_div, norm_mul]
  have hl (n : ℕ) : 1 ≤ ‖(n:ℂ) + 1‖ := by
    rw [← Nat.cast_add_one, Complex.norm_natCast]
    simp
  apply (div_le_self (by positivity) (by rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le (hl _) (hl _))).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  norm_num [norm_mul, norm_div]

set_option maxHeartbeats 800000 in
lemma target_on (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (j:ℝ) (j+1)) :
    target t = ∑' b : ℕ, coeff (j+b,b) := by
  let e : ℕ → ℕ × ℕ := fun b => (j+b,b)
  have hi : Function.Injective e := fun _ _ h => congrArg Prod.snd h
  have hs : Function.support (fun p => dataTerm p t) ⊆ Set.range e := by
    rintro ⟨a,b⟩ h
    have hb : t ∈ Set.Ico (shift (a,b)) (shift (a,b)+1) := by
      by_contra hn
      exact h (by simp [dataTerm, box, hn])
    simp only [Set.mem_Ico, shift] at ht hb
    have h₁ : a < j+b+1 := by exact_mod_cast (show (a:ℝ) < j+b+1 by linarith)
    have h₂ : j+b < a+1 := by exact_mod_cast (show (j:ℝ)+b < a+1 by linarith)
    exact ⟨b, Prod.ext (by change j+b = a; omega) rfl⟩
  unfold target
  rw [← hi.tsum_eq hs]
  apply tsum_congr
  intro b
  have he : shift (e b) = j := by simp [e, shift]
  simp only [dataTerm, box, he, if_pos ht, mul_one]
  rfl

set_option maxHeartbeats 800000 in
lemma target_nz (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (j:ℝ) (j+1)) :
    target t ≠ 0 := by
  rw [target_on j ht]
  let v := fun b : ℕ => coeff (j+b,b)
  have hp : 0 < ‖v 0‖ := norm_pos_iff.mpr (by simp [v, coeff, term]; positivity)
  have hd (b : ℕ) : ‖v (b+1)‖ ≤ ‖v 0‖ * (1/4)^(b+1) := by
    induction b with
    | zero => simpa [v] using coeff_shrink j 0
    | succ b ih =>
      rw [pow_succ, ← mul_assoc]
      exact (coeff_shrink (j + (b+1)) (b+1)).trans
        (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left
    (‖v 0‖ * (1/4))
  obtain ⟨summ, htail⟩ := norm_series (f := fun b => v (b+1)) zero_lt_one hs
    (fun b => by rw [mul_one]; exact (hd b).trans (by ring_nf; exact le_rfl))
  change ∑' b, v b ≠ 0
  rw [tsum_eq_zero_add' summ]
  intro h
  rw [show (∑' b, v (b+1)) = -v 0 by exact eq_neg_of_add_eq_zero_right h, norm_neg] at htail
  linarith

set_option maxHeartbeats 800000 in
lemma target_unbounded : ¬CompactlySupported target := by
  rintro ⟨R, _, h⟩
  obtain ⟨j,hj⟩ := exists_nat_gt R
  have hz : volume (Set.Ico (j:ℝ) (j+1)) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    intro t ht he
    exact target_nz j ht (he ((hj.trans_le ht.1).trans_le (le_abs_self _)))
  simp [Real.volume_Ico] at hz

/- n here counts the integration variables in the density for L_(n+2). -/
set_option maxHeartbeats 800000 in
abbrev Sites (n : ℕ) := Fin n → ℝ
set_option maxHeartbeats 800000 in
abbrev sitesVol (n : ℕ) := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
set_option maxHeartbeats 800000 in
def D (n : ℕ) (t : ℝ) (x : Sites (n+2)) : ℝ :=
  if StrictMono x then
    ∫ s : Sites n,
      (if (∀ i, s i ∈ Set.Icc 0 (x i.castSucc.succ - x i.castSucc.castSucc)) ∧
          t - x 0 - ∑ i, s i ∈ Set.Icc 0 (x (Fin.last _) - x (Fin.last n).castSucc)
        then (1:ℝ) else 0) ∂sitesVol n
  else 0

set_option maxHeartbeats 800000 in
def L (n : ℕ) (u : Pot) : Pot := fun t =>
  ∫ x : Sites (n+2), (D n t x : ℂ) * ∏ i, u (x i) ∂sitesVol (n+2)

set_option maxHeartbeats 800000 in
def K (u : Pot) : Pot := fun t => ∑' n, L n u t

set_option maxHeartbeats 800000 in
def mass (n : ℕ) (t : ℝ) (x : Sites (n+2)) :=
  |D n t x| * ∏ i, (W (x i))⁻¹

open scoped Classical in
set_option maxHeartbeats 800000 in
lemma D_meas (n : ℕ) : Measurable (Function.uncurry (D n)) := by
  let P (z : ℝ × Sites (n+2)) (s : Sites n) : Prop :=
    (∀ i, s i ∈ Set.Icc 0 (z.2 i.castSucc.succ - z.2 i.castSucc.castSucc)) ∧
      z.1 - z.2 0 - ∑ i, s i ∈ Set.Icc 0 (z.2 (Fin.last _) - z.2 (Fin.last n).castSucc)
  let F := fun z s => if P z s then (1:ℝ) else 0
  have ho : MeasurableSet {z : ℝ × Sites (n+2) | StrictMono z.2} := by
    simp only [StrictMono, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _
    exact measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply j).comp measurable_snd)
  have hm : Measurable (Function.uncurry F) := by
    apply Measurable.ite _ measurable_const measurable_const
    simp only [P, Set.mem_Icc, Set.ofPred_and, Set.ofPred_forall]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) ?_
    all_goals
      apply MeasurableSet.inter
      all_goals apply measurableSet_le <;> fun_prop
  have hl : Measurable (fun z => ∫ s, F z s ∂sitesVol n) := by
    have he (z) : (∫ s, F z s ∂sitesVol n) =
        (∫⁻ s, ENNReal.ofReal (F z s) ∂sitesVol n).toReal := by
      apply integral_eq_lintegral_of_nonneg_ae
      · exact Eventually.of_forall (fun s => by unfold F; split <;> norm_num)
      · exact (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    simp_rw [he]
    exact (Measurable.lintegral_prod_right (ν := sitesVol n)
      (f := fun z s => ENNReal.ofReal (F z s)) hm.ennreal_ofReal).ennreal_toReal
  exact Measurable.ite ho hl measurable_const

/- Bounds on positive functions, using only the nonnegative product integral. -/
set_option maxHeartbeats 800000 in
def ray (d : ℝ) := if 0 ≤ d then Real.exp (-d) else 0

set_option maxHeartbeats 800000 in
def Budget (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ t, 0 ≤ f t) ∧ (∫⁻ t, ENNReal.ofReal (f t)) ≤ 1

set_option maxHeartbeats 800000 in
lemma ray_meas : Measurable ray :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    (Real.measurable_exp.comp measurable_id.neg) measurable_const

set_option maxHeartbeats 800000 in
lemma ray_nn (d : ℝ) : 0 ≤ ray d := by unfold ray; split <;> positivity

set_option maxHeartbeats 800000 in
lemma ray_mass (y : ℝ → ℝ) (hy : Measurable y) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hvol : ∀ s a : ℝ, volume (y ⁻¹' Set.Ico s (s+a)) = ENNReal.ofReal (a*b)) :
    (∫⁻ t, ENNReal.ofReal (ray (y t))) ≤ ENNReal.ofReal b := by
  have aux (a : ℝ) (ha : 0 < a) :
      (∫⁻ t, ENNReal.ofReal (ray (y t))) ≤ ENNReal.ofReal (b+a) := by
    let r := Real.exp (-a)
    have hr : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let f (n : ℕ) := (y ⁻¹' Set.Ico (n*a) (n*a+a)).indicator (fun _ => ENNReal.ofReal (r^n))
    have hm (n) : Measurable (f n) := measurable_const.indicator (hy measurableSet_Ico)
    have hv (n) : (∫⁻ t, f n t) = ENNReal.ofReal (r^n * (a*b)) := by
      unfold f
      rw [lintegral_indicator (hy measurableSet_Ico), lintegral_const, Measure.restrict_apply_univ,
        hvol, ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    have hle (t) : ENNReal.ofReal (ray (y t)) ≤ ∑' n, f n t := by
      by_cases ht : 0 ≤ y t
      · let n := ⌊y t/a⌋₊
        have h₁ : n*a ≤ y t := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg ht ha.le))
        have h₂ : y t < n*a+a := by
          simpa only [add_mul, one_mul] using (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (y t/a))
        apply le_trans _ (ENNReal.le_tsum (f := fun i => f i t) n)
        unfold f
        rw [Set.indicator_of_mem (show t ∈ y ⁻¹' Set.Ico (n*a) (n*a+a) from Set.mem_Ico.mpr ⟨h₁,h₂⟩), ray, if_pos ht]
        apply ENNReal.ofReal_le_ofReal
        unfold r
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        linarith
      · simp [ray, ht]
    apply (lintegral_mono hle).trans
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    simp_rw [hv]
    have hs := (hasSum_geometric_of_lt_one hr.le hr1).mul_right (a*b)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_eq_div, div_le_iff₀ (sub_pos.mpr hr1)]
    have hr' : r*(1+a) ≤ 1 := by
      rw [show r = (Real.exp a)⁻¹ from Real.exp_neg _, inv_mul_le_iff₀ (Real.exp_pos _), mul_one,
        add_comm]
      exact Real.add_one_le_exp a
    have hlt := mul_le_mul_of_nonneg_left (show a ≤ (1+a)*(1-r) by linarith) hb
    have hlt' := mul_le_mul_of_nonneg_right (show b*(1+a) ≤ b+a by nlinarith) (sub_pos.mpr hr1).le
    linarith
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  simpa [ENNReal.ofReal_add hb] using aux ε (by exact_mod_cast hε)

set_option maxHeartbeats 800000 in
lemma budget_plus (c : ℝ) : Budget (fun t => ray (t-c)) := by
  refine ⟨ray_meas.comp (measurable_id.sub measurable_const),fun _ => ray_nn _, ?_⟩
  rw [← ENNReal.ofReal_one]
  apply ray_mass _ (by fun_prop) zero_le_one le_rfl
  intro s a
  rw [show ((fun t => t-c) ⁻¹' Set.Ico s (s+a)) = Set.Ico (s+c) (s+a+c) by
    ext t; simp only [Set.mem_preimage, Set.mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add],
    Real.volume_Ico]
  ring_nf

set_option maxHeartbeats 800000 in
lemma budget_minus (c : ℝ) : Budget (fun t => ray (c-t)) := by
  refine ⟨ray_meas.comp (measurable_const.sub measurable_id),fun _ => ray_nn _, ?_⟩
  rw [← ENNReal.ofReal_one]
  apply ray_mass _ (by fun_prop) zero_le_one le_rfl
  intro s a
  rw [show ((fun t => c-t) ⁻¹' Set.Ico s (s+a)) = Set.Ioc (c-(s+a)) (c-s) by
    ext t; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]; constructor <;>
      intro h <;> constructor <;> linarith, Real.volume_Ioc]
  ring_nf

set_option maxHeartbeats 800000 in
def bulk (t : ℝ) := Real.exp (-(2*|t|))
set_option maxHeartbeats 800000 in
lemma bulk_mass : Budget bulk := by
  refine ⟨by unfold bulk; fun_prop,fun _ => (Real.exp_pos _).le,?_⟩
  have h₁ := ray_mass (fun t => 2*t) (by fun_prop) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by
      intro s a
      rw [show ((fun t : ℝ => 2*t) ⁻¹' Set.Ico s (s+a)) = Set.Ico (s/2) ((s+a)/2) by
        ext t; simp only [Set.mem_preimage, Set.mem_Ico]; constructor <;>
          intro h <;> constructor <;> linarith, Real.volume_Ico]
      ring_nf)
  have h₂ := ray_mass (fun t => -2*t) (by fun_prop) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by
      intro s a
      rw [show ((fun t : ℝ => -2*t) ⁻¹' Set.Ico s (s+a)) = Set.Ioc (-(s+a)/2) (-s/2) by
        ext t; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]; constructor <;>
          intro h <;> constructor <;> linarith, Real.volume_Ioc]
      ring_nf)
  have h (t) : ENNReal.ofReal (bulk t) ≤ ENNReal.ofReal (ray (2*t)) + ENNReal.ofReal (ray (-2*t)) := by
    rcases le_total 0 t with ht|ht
    · apply le_add_right
      simp [bulk,abs_of_nonneg ht,ray, show 0 ≤ 2*t by linarith]
    · apply le_add_left
      simp [bulk,abs_of_nonpos ht,ray, show 2*t ≤ 0 by linarith]
  apply (lintegral_mono h).trans
  rw [lintegral_add_left (f := fun t : ℝ => ENNReal.ofReal (ray (2*t)))
    (ray_meas.comp (by fun_prop : Measurable (fun t : ℝ => 2*t))).ennreal_ofReal]
  apply (add_le_add h₁ h₂).trans
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

set_option maxHeartbeats 800000 in
lemma pi_mass {n : ℕ} (f : Fin n → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    (hn : ∀ i t, 0 ≤ f i t) :
    (∫⁻ x, ENNReal.ofReal (∏ i, f i (x i)) ∂sitesVol n) =
      ∏ i, ∫⁻ t, ENNReal.ofReal (f i t) := by
  induction n with
  | zero => simp [sitesVol]
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    let A := fun t => ENNReal.ofReal (f 0 t)
    let B := fun x : Sites n => ENNReal.ofReal (∏ i, g i (x i))
    have mA : Measurable A := (hf 0).ennreal_ofReal
    have mB : Measurable B := (Finset.measurable_prod _
      fun i _ => (hf i.succ).comp (measurable_pi_apply i)).ennreal_ofReal
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0
    have h := hp.lintegral_comp ((mA.comp measurable_fst).mul (mB.comp measurable_snd))
    apply Eq.trans _ (h.trans _)
    · apply lintegral_congr
      intro x
      rw [Fin.prod_univ_succ, ENNReal.ofReal_mul (hn _ _)]
      rfl
    · rw [lintegral_prod _ ((mA.comp measurable_fst).mul (mB.comp measurable_snd)).aemeasurable,
        Fin.prod_univ_succ]
      change (∫⁻ t, ∫⁻ x, A t * B x ∂sitesVol n) = _
      simp_rw [lintegral_const_mul _ mB, lintegral_mul_const _ mA]
      rw [← ih g (fun i => hf i.succ) (fun i => hn i.succ)]

set_option maxHeartbeats 800000 in
lemma dominate {n : ℕ} (f : Fin n → ℝ → ℝ) (hb : ∀ i, Budget (f i)) {c : ℝ} (hc : 0 ≤ c)
    {F : Sites n → ℝ} (hm : Measurable F) (h : ∀ x, ‖F x‖ ≤ c * ∏ i, f i (x i)) :
    Integrable F (sitesVol n) ∧ ‖∫ x, F x ∂sitesVol n‖ ≤ c := by
  let g := fun x : Sites n => c * ∏ i, f i (x i)
  have hg : Measurable g := measurable_const.mul (Finset.measurable_prod _ fun i _ =>
    (hb i).1.comp (measurable_pi_apply i))
  have hn : 0 ≤ᵐ[sitesVol n] g := Eventually.of_forall fun x =>
    mul_nonneg hc (Finset.prod_nonneg fun i _ => (hb i).2.1 _)
  have ha : (∫⁻ x, ENNReal.ofReal (g x) ∂sitesVol n) ≤ ENNReal.ofReal c := by
    simp only [g, ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, pi_mass f (fun i => (hb i).1)
      (fun i => (hb i).2.1)]
    exact mul_le_of_le_one_right zero_le (Finset.prod_le_one
      (fun _ _ => zero_le) (fun i _ => (hb i).2.2))
  have hi : Integrable g (sitesVol n) :=
    ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr (ha.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi.mono' hm.aestronglyMeasurable (Eventually.of_forall h),
    (norm_integral_le_of_norm_le hi (Eventually.of_forall h)).trans
      (by rw [integral_eq_lintegral_of_nonneg_ae hn hg.aestronglyMeasurable]
          exact ENNReal.toReal_le_of_le_ofReal hc ha)⟩

set_option maxHeartbeats 800000 in
def gapVec {n : ℕ} (x : Sites (n+2)) (i : Fin n) := x i.castSucc.succ - x i.castSucc.castSucc

set_option maxHeartbeats 800000 in
lemma gapTel {n : ℕ} (x : Sites (n+2)) :
    ∑ i, gapVec x i = x (Fin.last n).castSucc - x 0 := by
  let y := fun j : Fin (n+1) => x j.castSucc
  unfold gapVec
  rw [Finset.sum_sub_distrib]
  change (∑ i : Fin n, y i.succ) - (∑ i : Fin n, y i.castSucc) = y (Fin.last n) - y 0
  linarith [Fin.sum_univ_succ y, Fin.sum_univ_castSucc y]

/- Each density is bounded on both sides by exponential functions. Integrating
the deficits gives the bound at the last endpoint. -/
set_option maxHeartbeats 800000 in
lemma D_ray {n : ℕ} (x : Sites (n+2)) (t : ℝ) :
    |D n t x| ≤ Real.exp (t-x 0) ∧ |D n t x| ≤ Real.exp (x (Fin.last _)-t) ∧
    (D n t x ≠ 0 → x 0 ≤ t ∧ t ≤ x (Fin.last _)) := by
  let P := fun s : Sites n => (∀ i, s i ∈ Set.Icc 0 (gapVec x i)) ∧
    t-x 0-∑ i, s i ∈ Set.Icc 0 (x (Fin.last _) - x (Fin.last n).castSucc)
  let F := fun s => if P s then (1:ℝ) else 0
  have hm : Measurable F := by
    apply Measurable.ite _ measurable_const measurable_const
    simp only [P, Set.mem_Icc, Set.ofPred_and, Set.ofPred_forall]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) ?_
    all_goals
      apply MeasurableSet.inter
      all_goals apply measurableSet_le <;> fun_prop
  have hp (s) (hs : P s) : ∑ i, s i ≤ t-x 0 ∧ ∑ i, (gapVec x i-s i) ≤ x (Fin.last _) - t := by
    rw [Finset.sum_sub_distrib,gapTel]
    exact ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  by_cases hx : StrictMono x
  · have he : D n t x = ∫ s, F s ∂sitesVol n := by rw [D, if_pos hx]; rfl
    refine ⟨?_,?_,?_⟩
    · rw [he, ← Real.norm_eq_abs]
      have hb : Budget ray := by simpa only [sub_zero] using budget_plus 0
      apply (dominate (fun _ => ray) (fun _ => hb) (Real.exp_pos _).le hm ?_).2
      intro s
      by_cases hs : P s
      · have hsr : ∀ i, ray (s i) = Real.exp (-(s i)) := fun i => if_pos (hs.1 i).1
        simp only [F, if_pos hs, norm_one, hsr, ← Real.exp_sum, Finset.sum_neg_distrib,
          ← Real.exp_add]
        apply Real.one_le_exp
        linarith [(hp s hs).1]
      · simp only [F, if_neg hs, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => ray_nn _)
    · rw [he, ← Real.norm_eq_abs]
      apply (dominate (fun i s => ray (gapVec x i-s)) (fun i => budget_minus _)
        (Real.exp_pos _).le hm ?_).2
      intro s
      by_cases hs : P s
      · have hsr : ∀ i, ray (gapVec x i-s i) = Real.exp (-(gapVec x i-s i)) :=
          fun i => if_pos (sub_nonneg.mpr (hs.1 i).2)
        simp only [F, if_pos hs, norm_one, hsr, ← Real.exp_sum, Finset.sum_neg_distrib,
          ← Real.exp_add]
        apply Real.one_le_exp
        linarith [(hp s hs).2]
      · simp only [F, if_neg hs, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => ray_nn _)
    · intro h
      have : ∃ s, P s := by
        by_contra! hn
        exact h (by simp only [he, F, if_neg (hn _), integral_zero])
      obtain ⟨s,hs⟩ := this
      have ht := (Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hs.1 i).1)).trans (hp s hs).1
      have hu := (Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
        sub_nonneg.mpr (hs.1 i).2)).trans (hp s hs).2
      exact ⟨by linarith,by linarith⟩
  · simp [D,hx,(Real.exp_pos _).le]

set_option maxHeartbeats 800000 in
lemma Wmeas : Measurable W := by
  have hf : Measurable (fun t : ℝ => ⌊t⌋₊) :=
    (show Monotone (fun t : ℝ => ⌊t⌋₊) from fun _ _ h => Nat.floor_mono h).measurable
  have hg : Measurable (fun n : ℕ => (n.factorial : ℝ)) := measurable_of_countable _
  exact (Real.measurable_exp.comp (by fun_prop : Measurable (fun t : ℝ => 2 * |t|))).mul
    (hg.comp (hf.comp (by fun_prop : Measurable (fun t : ℝ => |t|))))

set_option maxHeartbeats 800000 in
lemma Wbulk (t : ℝ) : (W t)⁻¹ ≤ bulk t := by
  unfold W bulk
  rw [Real.exp_neg,← one_div,← one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  apply le_mul_of_one_le_right (Real.exp_pos _).le
  exact_mod_cast (show 1 ≤ ⌊|t|⌋₊.factorial from Nat.factorial_pos _)

set_option maxHeartbeats 800000 in
lemma Wtail {t y d : ℝ} (hd : 0 ≤ d) (he : |y| = |t| + d) :
    Real.exp d * (W y)⁻¹ ≤ (W t)⁻¹ * ray d := by
  rw [ray, if_pos hd, ← div_eq_mul_inv, inv_mul_eq_div, div_le_div_iff₀ (Wpos _) (Wpos _)]
  have hle : (Nat.factorial ⌊|t|⌋₊ : ℝ) ≤ Nat.factorial ⌊|y|⌋₊ := by
    exact_mod_cast Nat.factorial_le (Nat.floor_mono (show |t| ≤ |y| by linarith))
  unfold W
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
    show d+2*|t| = -d+2*|y| by linarith]
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/- Keep one endpoint and drop the ordering of the other sites. A unit bound
already suffices here because the contraction takes place on a small ball. -/
set_option maxHeartbeats 800000 in
lemma endpoint_budget {n : ℕ} (t : ℝ) (j : Fin (n+2)) (d : ℝ → ℝ) (hd : Budget (ray ∘ d))
    (he : ∀ x : Sites (n+2), D n t x ≠ 0 → 0 ≤ d (x j) ∧ |x j| = |t| + d (x j) ∧
      |D n t x| ≤ Real.exp (d (x j))) :
    Integrable (mass n t) (sitesVol (n+2)) ∧
    (∫ x, mass n t x ∂sitesVol (n+2)) * W t ≤ 1 := by
  let f : Fin (n+2) → ℝ → ℝ := fun i => if i = j then ray ∘ d else bulk
  have hb (i) : Budget (f i) := by unfold f; split; exact hd; exact bulk_mass
  have hm : Measurable (mass n t) :=
    ((show Measurable (fun a : ℝ => |a|) by fun_prop).comp
      ((D_meas n).comp (measurable_const.prodMk measurable_id))).mul
      (Finset.measurable_prod _ fun i _ => (Wmeas.comp (measurable_pi_apply i)).inv)
  have h (x : Sites (n+2)) : ‖mass n t x‖ ≤ (W t)⁻¹ * ∏ i, f i (x i) := by
    have hw (i) := Wpos (x i)
    rw [mass, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg fun i _ => (inv_pos.mpr (hw i)).le))]
    by_cases hz : D n t x = 0
    · rw [hz,abs_zero,zero_mul]
      exact mul_nonneg (inv_pos.mpr (Wpos _)).le (Finset.prod_nonneg fun i _ => (hb i).2.1 _)
    obtain ⟨hn,hy,hu⟩ := he x hz
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => f i (x i)) (Finset.mem_univ j), ← mul_assoc, ← mul_assoc]
    apply mul_le_mul _ _ (Finset.prod_nonneg fun i _ => (inv_pos.mpr (hw i)).le)
      (mul_nonneg (inv_pos.mpr (Wpos _)).le ((hb j).2.1 _))
    · simp only [f, if_true, Function.comp_apply]
      exact (mul_le_mul_of_nonneg_right hu (inv_pos.mpr (hw j)).le).trans (Wtail hn hy)
    · apply Finset.prod_le_prod (fun i _ => (inv_pos.mpr (hw i)).le)
      intro i hi
      simp only [f, if_neg (Finset.mem_erase.mp hi).1]
      exact Wbulk _
  obtain ⟨hi,hh⟩ := dominate f hb (inv_pos.mpr (Wpos _)).le hm h
  refine ⟨hi, ?_⟩
  rw [Real.norm_eq_abs] at hh
  rw [← le_div_iff₀ (Wpos _), one_div]
  exact (le_abs_self _).trans hh

set_option maxHeartbeats 800000 in
lemma mass_bound (n : ℕ) (t : ℝ) :
    Integrable (mass n t) (sitesVol (n+2)) ∧
    (∫ x, mass n t x ∂sitesVol (n+2)) * W t ≤ 1 := by
  rcases le_total 0 t with ht|ht
  · apply endpoint_budget t (Fin.last _) (fun y => y-t) (budget_plus t)
    intro x hx
    have h := (D_ray x t).2.2 hx
    exact ⟨sub_nonneg.mpr h.2, by rw [abs_of_nonneg ht, abs_of_nonneg (ht.trans h.2)]; ring,
      (D_ray x t).2.1⟩
  · apply endpoint_budget t 0 (fun y => t-y) (budget_minus t)
    intro x hx
    have h := (D_ray x t).2.2 hx
    exact ⟨sub_nonneg.mpr h.1, by rw [abs_of_nonpos ht, abs_of_nonpos (h.1.trans ht)]; ring,
      (D_ray x t).1⟩

/- The diagonal difference estimate and Picard inversion. -/
set_option maxHeartbeats 800000 in
lemma prod_est {m : ℕ} (x : Sites m) {u : Pot} {r : ℝ} (hu : Bnd u r)
    (s : Finset (Fin m)) :
    ‖∏ i ∈ s, u (x i)‖ ≤ r^s.card * ∏ i ∈ s, (W (x i))⁻¹ := by
  rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro i _
  exact (le_div_iff₀ (Wpos _)).mpr (hu _)

set_option maxHeartbeats 800000 in
lemma prod_diff {m : ℕ} (x : Sites m) {u v : Pot} {d : ℝ} (hu : Ball u)
    (hv : Ball v) (hd : 0 ≤ d) (h : Bnd (u-v) d) (s : Finset (Fin m)) :
    ‖(∏ i ∈ s, u (x i)) - ∏ i ∈ s, v (x i)‖ ≤
      s.card * (1/8:ℝ)^(s.card-1) * d * ∏ i ∈ s, (W (x i))⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi]
    let U := ∏ j ∈ s, u (x j)
    let V := ∏ j ∈ s, v (x j)
    let R := ∏ j ∈ s, (W (x j))⁻¹
    have ha : ‖u (x i) - v (x i)‖ ≤ d * (W (x i))⁻¹ :=
      (le_div_iff₀ (Wpos _)).mpr (h _)
    have hb : ‖v (x i)‖ ≤ 1/8 * (W (x i))⁻¹ :=
      (le_div_iff₀ (Wpos _)).mpr (hv.2 _)
    have hW : 0 < W (x i) := Wpos _
    change ‖u (x i)*U - v (x i)*V‖ ≤ _
    rw [show u (x i)*U - v (x i)*V = (u (x i)-v (x i))*U + v (x i)*(U-V) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    apply (add_le_add (mul_le_mul ha (prod_est x hu.2 s) (norm_nonneg U) (by positivity))
      (mul_le_mul hb ih (norm_nonneg (U-V)) (by positivity))).trans
    push_cast
    cases s.card with
    | zero => norm_num; apply le_of_eq; ring
    | succ l => simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]; apply le_of_eq; ring

set_option maxHeartbeats 800000 in
lemma L_function {u : Pot} (hu : Ball u) (n : ℕ) :
    Measurable (fun z : ℝ × Sites (n+2) => (D n z.1 z.2 : ℂ) * ∏ i, u (z.2 i)) :=
  (Complex.measurable_ofReal.comp (D_meas n)).mul
    (Finset.measurable_prod _ fun i _ => hu.1.comp ((measurable_pi_apply i).comp measurable_snd))

set_option maxHeartbeats 800000 in
lemma L_int {u : Pot} (hu : Ball u) (n : ℕ) (t : ℝ) :
    Integrable (fun x : Sites (n+2) => (D n t x : ℂ) * ∏ i, u (x i)) (sitesVol (n+2)) := by
  apply ((mass_bound n t).1.const_mul ((1/8:ℝ)^(n+2))).mono'
    (((L_function hu n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  simp only [Function.comp_apply, id_eq]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hh := prod_est x hu.2 Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hh
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (by unfold mass; exact le_of_eq (by ring))

set_option maxHeartbeats 800000 in
lemma param_real {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] {f : X → Y → ℝ} (hm : Measurable (Function.uncurry f))
    (hi : ∀ t, Integrable (f t) ν) :
    Measurable (fun t => ∫ x, f t x ∂ν) := by
  simp_rw [fun t => integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi t)]
  exact (Measurable.lintegral_prod_right (ν := ν)
    (f := fun t x => ENNReal.ofReal (f t x)) hm.ennreal_ofReal).ennreal_toReal.sub
      (Measurable.lintegral_prod_right (ν := ν)
        (f := fun t x => ENNReal.ofReal (-f t x)) hm.neg.ennreal_ofReal).ennreal_toReal

/- Bochner integral facts used below, derived with the six original imports. -/
set_option maxHeartbeats 800000 in
lemma ind_eval {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) (hμ : μ s < ⊤) (c : E) :
    (∫ x, s.indicator (fun _ => c) x ∂μ) = μ.real s • c := by
  let : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 : s.indicator (fun _ => c) =ᵐ[μ.restrict s] fun _ => c :=
    (ae_restrict_mem hs).mono fun _ hx => Set.indicator_of_mem hx _
  have h0 : s.indicator (fun _ => c) =ᵐ[μ.restrict sᶜ] fun _ => (0:E) :=
    (ae_restrict_mem hs.compl).mono fun _ hx => Set.indicator_of_notMem hx _
  have h0i : Integrable (fun _ => (0:E)) (μ.restrict sᶜ) := integrable_zero _ _ _
  have he := integral_add_measure ((integrable_const c).congr h1.symm) (h0i.congr h0.symm)
  rw [Measure.restrict_add_restrict_compl hs, integral_congr_ae h1, integral_congr_ae h0,
    integral_zero, add_zero, integral_const, Measure.real, Measure.restrict_apply_univ] at he
  exact he

set_option maxHeartbeats 800000 in
lemma coord_int {α : Type} [MeasurableSpace α] {μ : Measure α} (T : ℂ →L[ℝ] ℝ)
    {f : α → ℂ} (hf : Integrable f μ) :
    (∫ x, T (f x) ∂μ) = T (∫ x, f x ∂μ) := by
  refine Integrable.induction (fun f => (∫ x, T (f x) ∂μ) = T (∫ x, f x ∂μ)) ?_ ?_ ?_ ?_ hf
  · intro c s hs hμ
    rw [ind_eval hs hμ, map_smul, ← ind_eval hs hμ]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by by_cases h : x ∈ s <;> simp [h]
  · intro f g _ hi hj ei ej
    simp only [Pi.add_apply, map_add, integral_add hi hj,
      integral_add (T.integrable_comp hi) (T.integrable_comp hj), ei, ej]
  · apply isClosed_eq _ (T.continuous.comp continuous_integral)
    have he : (fun f : Lp ℂ 1 μ => ∫ x, T (f x) ∂μ) =
        fun f => ∫ x, (T.compLpL 1 μ f) x ∂μ := by
      funext f
      exact integral_congr_ae (T.coeFn_compLpL f).symm
    rw [he]
    exact continuous_integral.comp (T.compLpL 1 μ).continuous
  · intro f g e _ he
    rw [← integral_congr_ae e, ← he]
    exact integral_congr_ae (e.fun_comp T).symm

set_option maxHeartbeats 800000 in
lemma param_complex {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] (f : X → Y → ℂ) (hm : Measurable (Function.uncurry f))
    (hi : ∀ t, Integrable (f t) ν) :
    Measurable (fun t => ∫ x, f t x ∂ν) := by
  have hr := param_real (f := fun t x => (f t x).re)
    (Complex.measurable_re.comp hm) (fun t => (hi t).re)
  have him := param_real (f := fun t x => (f t x).im)
    (Complex.measurable_im.comp hm) (fun t => (hi t).im)
  have he (t : X) : (∫ x, f t x ∂ν) = ↑(∫ x, (f t x).re ∂ν) +
      ↑(∫ x, (f t x).im ∂ν)*I := by
    rw [show (∫ x, (f t x).re ∂ν) = ((∫ x, f t x ∂ν)).re from
          coord_int Complex.reCLM (hi t),
        show (∫ x, (f t x).im ∂ν) = ((∫ x, f t x ∂ν)).im from
          coord_int Complex.imCLM (hi t), Complex.re_add_im]
  rw [show (fun t => ∫ x, f t x ∂ν) = _ from funext he]
  exact (Complex.measurable_ofReal.comp hr).add
    ((Complex.measurable_ofReal.comp him).mul measurable_const)

set_option maxHeartbeats 800000 in
lemma L_meas {u : Pot} (hu : Ball u) (n : ℕ) : Measurable (L n u) :=
  param_complex _ (L_function hu n) (L_int hu n)

/- Integrating in two orders. The real positive and negative parts reduce
the assertion for complex functions to nonnegative Fubini. -/
section Iterated
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

omit [SFinite μ] [SFinite ν] in
set_option maxHeartbeats 800000 in
lemma nn_iter (f : X → Y → ℝ) (_hm : Measurable (Function.uncurry f))
    (hi : ∀ x, Integrable (f x) ν) (hn : ∀ x y, 0 ≤ f x y) :
    (∫⁻ x, ENNReal.ofReal (∫ y, f x y ∂ν) ∂μ) =
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x y) ∂ν ∂μ :=
  lintegral_congr fun x => ofReal_integral_eq_lintegral_ofReal (hi x)
    (Eventually.of_forall (hn x))

set_option maxHeartbeats 800000 in
lemma nnflip (f : X → Y → ℝ) (hm : Measurable (Function.uncurry f)) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x y) ∂ν ∂μ) =
    ∫⁻ y, ∫⁻ x, ENNReal.ofReal (f x y) ∂μ ∂ν :=
  (lintegral_prod _ (hm.ennreal_ofReal.aemeasurable)).symm.trans
    (lintegral_prod_symm _ (hm.ennreal_ofReal.aemeasurable))

omit [SFinite μ] in
set_option maxHeartbeats 800000 in
lemma iter_real (f : X → Y → ℝ) (hm : Measurable (Function.uncurry f))
    (hi : ∀ x, Integrable (f x) ν)
    (ht : (∫⁻ x, ∫⁻ y, ENNReal.ofReal |f x y| ∂ν ∂μ) < ⊤) :
    (∫ x, ∫ y, f x y ∂ν ∂μ) =
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x y) ∂ν ∂μ).toReal -
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (-f x y) ∂ν ∂μ).toReal := by
  have aux (g : X → Y → ℝ) (hg : Measurable (Function.uncurry g))
      (h : ∀ x y, g x y ≤ |f x y|) :
      Integrable (fun x => (∫⁻ y, ENNReal.ofReal (g x y) ∂ν).toReal) μ ∧
      (∫ x, (∫⁻ y, ENNReal.ofReal (g x y) ∂ν).toReal ∂μ) =
        (∫⁻ x, ∫⁻ y, ENNReal.ofReal (g x y) ∂ν ∂μ).toReal := by
    have ha := Measurable.lintegral_prod_right (ν := ν)
      (f := fun x y => ENNReal.ofReal (g x y)) hg.ennreal_ofReal
    have hb : ∀ x, (∫⁻ y, ENNReal.ofReal (g x y) ∂ν) < ⊤ := by
      intro x
      apply lt_of_le_of_lt (lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (h x y)))
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => abs_nonneg _)).mp
        (hi x).abs.hasFiniteIntegral
    have hc := (lintegral_mono (μ := μ) (fun x => lintegral_mono (μ := ν)
      (fun y => ENNReal.ofReal_le_ofReal (h x y)))).trans_lt ht
    have hn : 0 ≤ᵐ[μ] fun x => (∫⁻ y, ENNReal.ofReal (g x y) ∂ν).toReal :=
      Eventually.of_forall fun _ => ENNReal.toReal_nonneg
    have hd := ha.ennreal_toReal.aestronglyMeasurable (μ := μ)
    refine ⟨⟨hd,(hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩, ?_⟩
    · simpa only [ENNReal.ofReal_toReal (hb _).ne] using hc
    · rw [integral_eq_lintegral_of_nonneg_ae hn hd]
      simp only [ENNReal.ofReal_toReal (hb _).ne]
  obtain ⟨hp,hpe⟩ := aux f hm (fun _ _ => le_abs_self _)
  obtain ⟨hn,hne⟩ := aux (fun x y => -f x y) hm.neg (fun _ _ => neg_le_abs _)
  simp_rw [fun x => integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi x)]
  rw [integral_sub hp hn,hpe,hne]

omit [SFinite μ] in
set_option maxHeartbeats 800000 in
lemma iter_int (f : X → Y → ℂ) (hm : Measurable (Function.uncurry f))
    (hi : ∀ x, Integrable (f x) ν)
    (ht : (∫⁻ x, ∫⁻ y, ENNReal.ofReal ‖f x y‖ ∂ν ∂μ) < ⊤) :
    Integrable (fun x => ∫ y, f x y ∂ν) μ ∧ Integrable (fun x => ∫ y, ‖f x y‖ ∂ν) μ := by
  have hm' : Measurable (fun x => ∫ y, ‖f x y‖ ∂ν) :=
    param_real (f := fun x y => ‖f x y‖) hm.norm (fun x => (hi x).norm)
  have hn : 0 ≤ᵐ[μ] fun x => ∫ y, ‖f x y‖ ∂ν :=
    Eventually.of_forall fun x => integral_nonneg fun _ => norm_nonneg _
  have hi' : Integrable (fun x => ∫ y, ‖f x y‖ ∂ν) μ := by
    refine ⟨hm'.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
    rw [nn_iter _ hm.norm (fun x => (hi x).norm) (fun _ _ => norm_nonneg _)]
    exact ht
  exact ⟨hi'.mono' (param_complex f hm hi).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_integral_le_integral_norm _), hi'⟩

set_option maxHeartbeats 800000 in
lemma iter_swap (f : X → Y → ℂ) (hm : Measurable (Function.uncurry f))
    (hi : ∀ x, Integrable (f x) ν) (hj : ∀ y, Integrable (fun x => f x y) μ)
    (ht : Integrable (fun x => ∫ y, ‖f x y‖ ∂ν) μ) :
    (∫ x, ∫ y, f x y ∂ν ∂μ) = ∫ y, ∫ x, f x y ∂μ ∂ν := by
  have hn : (∫⁻ x, ∫⁻ y, ENNReal.ofReal ‖f x y‖ ∂ν ∂μ) < ⊤ := by
    rw [← nn_iter (fun x y => ‖f x y‖) hm.norm (fun x => (hi x).norm)
      (fun _ _ => norm_nonneg _)]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      integral_nonneg (fun y => norm_nonneg (f x y)))).mp ht.hasFiniteIntegral
  have hn' := hn
  rw [nnflip (fun x y => ‖f x y‖) hm.norm] at hn'
  have hr := (iter_int f hm hi hn).1
  have hl := (iter_int (fun y x => f x y) (hm.comp measurable_swap) hj hn').1
  have aux (T : ℂ →L[ℝ] ℝ) (hT : ∀ z, |T z| ≤ ‖z‖) :
      T (∫ x, ∫ y, f x y ∂ν ∂μ) = T (∫ y, ∫ x, f x y ∂μ ∂ν) := by
    let g := fun x y => T (f x y)
    have hmg : Measurable (Function.uncurry g) := T.continuous.measurable.comp hm
    have hi' (x) : Integrable (g x) ν := T.integrable_comp (hi x)
    have hj' (y) : Integrable (fun x => g x y) μ := T.integrable_comp (hj y)
    have ha := iter_real g hmg hi' (μ := μ) (by
      exact lt_of_le_of_lt (lintegral_mono (fun x => lintegral_mono (fun y =>
        ENNReal.ofReal_le_ofReal (hT (f x y))))) hn)
    have hb := iter_real (fun y x => g x y) (hmg.comp measurable_swap) hj' (μ := ν) (by
      exact lt_of_le_of_lt (lintegral_mono (fun y => lintegral_mono (fun x =>
        ENNReal.ofReal_le_ofReal (hT (f x y))))) hn')
    rw [nnflip g hmg, nnflip (fun x y => -g x y) hmg.neg] at ha
    rw [← coord_int T hr, ← coord_int T hl]
    simp_rw [← (fun x => coord_int T (hi x)), ← (fun y => coord_int T (hj y))]
    exact ha.trans hb.symm
  exact Complex.ext (aux Complex.reCLM Complex.abs_re_le_norm)
    (aux Complex.imCLM Complex.abs_im_le_norm)

end Iterated

set_option maxHeartbeats 800000 in
lemma L_lip {u v : Pot} {d : ℝ} (hu : Ball u) (hv : Ball v) (hd : 0 ≤ d)
    (h : Bnd (u-v) d) (n : ℕ) :
    Bnd (L n u - L n v) ((1/4) * geo n * d) := by
  intro t
  let c := ((n:ℝ)+2) * (1/8:ℝ)^(n+1) * d
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c ≤ (1/4) * geo n * d := by
    apply mul_le_mul_of_nonneg_right _ hd
    have hn : (n:ℝ)+2 ≤ 2 * 2^n := by
      clear hc c
      induction n with
      | zero => norm_num
      | succ n ih => rw [pow_succ, Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) n]
    apply (mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ (1/8)^(n+1))).trans
    rw [pow_succ, show (2:ℝ)*2^n*((1/8)^n*(1/8)) = 1/4 * ((2*(1/8))^n) by
      rw [mul_pow]; ring]
    norm_num [geo]
  have hi := (mass_bound n t).1.const_mul c
  simp only [Pi.sub_apply, L]
  rw [← integral_sub (L_int hu n t) (L_int hv n t)]
  apply (mul_le_mul_of_nonneg_right (norm_integral_le_of_norm_le hi ?_) (Wpos t).le).trans
  · rw [integral_const_mul, mul_assoc]
    exact (mul_le_of_le_one_right hc (mass_bound n t).2).trans he
  · apply Eventually.of_forall
    intro x
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hh := prod_diff x hu hv hd h Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] at hh
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg (D n t x))).trans (by
      unfold mass c
      apply le_of_eq
      simp only [show n+2-1 = n+1 by omega]
      ring)

set_option maxHeartbeats 800000 in
lemma zero_ball : Ball 0 :=
  ⟨measurable_const, fun t => by simp⟩

set_option maxHeartbeats 800000 in
lemma L_zero (n : ℕ) : L n 0 = 0 := by
  funext t
  simp [L]

set_option maxHeartbeats 800000 in
lemma K_geo (d : ℝ) : HasSum (fun n => 1/4 * geo n * d) (d/3) := by
  have h := ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_left (1/4)).mul_right d
  rw [show d/3 = 1/4 * (1 - 1/4)⁻¹ * d by ring]
  exact h

set_option maxHeartbeats 800000 in
lemma L_sum {u : Pot} (hu : Ball u) (t : ℝ) : Summable (fun n => L n u t) := by
  apply (norm_series (Wpos t) (K_geo (1/8)) ?_).1
  intro n
  simpa only [L_zero, sub_zero] using L_lip hu zero_ball (by norm_num : (0:ℝ) ≤ 1/8)
    (by simpa only [sub_zero] using hu.2) n t

set_option maxHeartbeats 800000 in
lemma K_lip {u v : Pot} {d : ℝ} (hu : Ball u) (hv : Ball v) (hd : 0 ≤ d)
    (h : Bnd (u-v) d) : Bnd (K u - K v) (d/3) := by
  intro t
  simp only [K, Pi.sub_apply]
  rw [← (L_sum hu t).tsum_sub (L_sum hv t)]
  exact (norm_series (Wpos t) (K_geo d) (fun n => L_lip hu hv hd h n t)).2

set_option maxHeartbeats 800000 in
def step (u : Pot) : Pot := target - K u

set_option maxHeartbeats 800000 in
lemma step_ball {u : Pot} (hu : Ball u) : Ball (step u) := by
  refine ⟨target_small.1.sub (Measurable.tsum (L_meas hu)), ?_⟩
  have hk := K_lip hu zero_ball (by norm_num : (0:ℝ) ≤ 1/8) (by simpa using hu.2)
  have hk0 : K 0 = 0 := by funext t; simp [K,L_zero]
  rw [hk0, sub_zero] at hk
  intro t
  apply (mul_le_mul_of_nonneg_right (norm_sub_le (target t) (K u t)) (Wpos t).le).trans
  rw [add_mul]
  linarith [target_small.2 t, hk t]

set_option maxHeartbeats 800000 in
lemma step_lip {u v : Pot} {d : ℝ} (hu : Ball u) (hv : Ball v) (hd : 0 ≤ d)
    (h : Bnd (u-v) d) : Bnd (step u - step v) (d/3) := by
  intro t
  simp only [step, Pi.sub_apply, sub_sub_sub_cancel_left, norm_sub_rev (K v t) (K u t)]
  exact K_lip hu hv hd h t

set_option maxHeartbeats 800000 in
def iter : ℕ → Pot
  | 0 => 0
  | n+1 => step (iter n)

set_option maxHeartbeats 800000 in
lemma iter_ball (n : ℕ) : Ball (iter n) := by
  induction n with
  | zero => exact zero_ball
  | succ n ih => exact step_ball ih

set_option maxHeartbeats 800000 in
lemma iter_inc (n : ℕ) : Bnd (iter n - iter (n+1)) ((1/8) * (1/3)^n) := by
  induction n with
  | zero =>
    intro t
    simpa only [iter, Pi.sub_apply, Pi.zero_apply, zero_sub, norm_neg, pow_zero, mul_one]
      using (iter_ball 1).2 t
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
    exact step_lip (iter_ball n) (iter_ball (n+1)) (by positivity) ih

set_option maxHeartbeats 800000 in
lemma iter_dist (t : ℝ) (n : ℕ) :
    dist (iter n t) (iter (n+1) t) ≤ (1/8 / W t) * (1/3)^n := by
  rw [dist_eq_norm, div_mul_eq_mul_div]
  exact (le_div_iff₀ (Wpos t)).mpr (iter_inc n t)

/- The limit of the actual pointwise iterates is a concrete measurable witness. -/
set_option maxHeartbeats 800000 in
lemma invert : ∃ u, Ball u ∧ u + K u = target := by
  have h (t : ℝ) := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/3) (1/8 / W t) (by norm_num) (iter_dist t))
  choose u hu using h
  have hball : Ball u := by
    refine ⟨measurable_of_tendsto_metrizable (fun i => (iter_ball i).1)
      (tendsto_pi_nhds.mpr hu), ?_⟩
    intro t
    exact le_of_tendsto ((hu t).norm.mul_const (W t)) (Eventually.of_forall
      (fun n => (iter_ball n).2 t))
  have hdiff (n : ℕ) : Bnd (iter n - u) ((1/8) * (1/3)^n / (1-1/3)) := by
    intro t
    have he := dist_le_of_le_geometric_of_tendsto (1/3) (1/8 / W t) (by norm_num)
      (iter_dist t) (hu t) n
    rw [dist_eq_norm, div_mul_eq_mul_div, div_right_comm] at he
    exact (le_div_iff₀ (Wpos t)).mp he
  have he : u = step u := by
    funext t
    have hl : Tendsto (fun n => ‖iter (n+1) t - step u t‖ * W t) atTop
        (𝓝 (‖u t - step u t‖ * W t)) :=
      (((hu t).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds).norm.mul_const _
    have hr : Tendsto (fun n : ℕ => (1/8:ℝ) * (1/3)^n / (1-1/3) / 3) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_div] using (((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).const_mul (1/8)).div_const (1-1/3)).div_const 3
    have hle := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall (fun n =>
      step_lip (iter_ball n) hball (by norm_num; positivity) (hdiff n) t))
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      ((mul_le_mul_iff_left₀ (Wpos t)).mp (by simpa using hle)) (norm_nonneg _)))
  exact ⟨u, hball, eq_sub_iff_add_eq.mp he⟩

set_option maxHeartbeats 800000 in
lemma D_support (n : ℕ) (t : ℝ) (x : Sites (n+2)) (R : ℝ)
    (hx : ∀ i, |x i| ≤ R) (ht : R < |t|) : D n t x = 0 := by
  have htel : ∑ i : Fin n, (x i.castSucc.succ - x i.castSucc.castSucc) =
      x (Fin.last n).castSucc - x 0 := by
    let y := fun j : Fin (n+1) => x j.castSucc
    rw [Finset.sum_sub_distrib]
    change (∑ i : Fin n, y i.succ) - (∑ i : Fin n, y i.castSucc) = y (Fin.last n) - y 0
    linarith [Fin.sum_univ_succ y, Fin.sum_univ_castSucc y]
  unfold D
  split
  · have hfalse (s : Sites n) : ¬ ((∀ i, s i ∈ Set.Icc 0 (x i.castSucc.succ - x i.castSucc.castSucc)) ∧
          t - x 0 - ∑ i, s i ∈ Set.Icc 0 (x (Fin.last _) - x (Fin.last n).castSucc)) := by
      rintro ⟨hs, hlow, hupp⟩
      have hn : 0 ≤ ∑ i, s i := Finset.sum_nonneg (fun i _ => (hs i).1)
      have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hs i).2)
      rw [htel] at hl
      apply ht.not_ge
      rw [abs_le]
      constructor
      · linarith [(abs_le.mp (hx 0)).1]
      · linarith [(abs_le.mp (hx (Fin.last _))).2]
    simp only [if_neg (hfalse _), integral_zero]
  · rfl

set_option maxHeartbeats 800000 in
lemma compact_beta {u : Pot} (h : CompactlySupported u) : CompactlySupported (u + K u) := by
  obtain ⟨R, hr, h⟩ := h
  refine ⟨R, hr, ?_⟩
  filter_upwards [h] with t ht ht'
  have hz (n : ℕ) : L n u t = 0 := by
    have he : ∀ᵐ x ∂sitesVol (n+2), ∀ i, R < |x i| → u (x i) = 0 := by
      rw [ae_all_iff]
      intro i
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+2) => (volume : Measure ℝ)) i).ae h
    unfold L
    apply (integral_congr_ae (g := fun _ => (0:ℂ)) ?_).trans (integral_zero _ _)
    filter_upwards [he] with x hxx
    by_cases hb : ∀ i, |x i| ≤ R
    · simp [D_support n t x R hb ht']
    · push Not at hb
      obtain ⟨i,hi⟩ := hb
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hxx i hi), mul_zero]
  simp [K, ht ht', hz]

/- Laplace transform of the data. The factors at opposite arguments cancel. -/
set_option maxHeartbeats 800000 in
def ph (q : ℂ) : ℂ := Complex.exp ((1/64) * (Complex.exp q - Complex.exp (-q)))
set_option maxHeartbeats 800000 in
def lp (u : Pot) (q : ℂ) := ∫ t : ℝ, Complex.exp (q * t) * u t
set_option maxHeartbeats 800000 in
def H (q : ℂ) := lp (box 0) q

set_option maxHeartbeats 800000 in
lemma term_summable (z : ℂ) : Summable (fun n => ‖term z n‖) := by
  simp only [norm_term]
  exact Real.summable_pow_div_factorial _

set_option maxHeartbeats 800000 in
lemma exp_tsum (z : ℂ) : (∑' n, term z n) = Complex.exp z := by
  apply HasSum.tsum_eq
  rw [hasSum_iff_tendsto_nat_of_summable_norm (term_summable z), Complex.exp_def,
    Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := CauSeq.equiv_lim (Complex.exp' z) ε hε
  exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact hN n hn⟩

set_option maxHeartbeats 800000 in
lemma shift_factor (q : ℂ) (p : ℕ × ℕ) :
    coeff p * Complex.exp (q * shift p) =
      1/1024 * (term (1/64 * Complex.exp q) p.1 * term (-1/64 * Complex.exp (-q)) p.2) := by
  rw [show q * (shift p : ℂ) = p.1 * q + p.2 * (-q) by unfold shift; push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul]
  simp only [term, coeff, mul_pow]
  ring

set_option maxHeartbeats 800000 in
lemma phase_sum (q : ℂ) :
    HasSum (fun p => coeff p * Complex.exp (q * shift p)) (1/1024 * ph q) := by
  let x := (1/64 : ℂ) * Complex.exp q
  let y := (-1/64 : ℂ) * Complex.exp (-q)
  have hs := (term_summable x).mul_norm (term_summable y)
  have he := tsum_mul_tsum_of_summable_norm (term_summable x) (term_summable y)
  rw [exp_tsum, exp_tsum, ← Complex.exp_add, show x+y = 1/64 * (Complex.exp q -
    Complex.exp (-q)) by unfold x y; ring] at he
  simp_rw [shift_factor]
  have ht := hs.of_norm.hasSum
  rw [← he] at ht
  exact ht.mul_left _

set_option maxHeartbeats 800000 in
lemma ph_cancel (q : ℂ) : ph q * ph (-q) = 1 := by
  simp only [ph, neg_neg, ← Complex.exp_add]
  rw [show (1/64:ℂ)*(Complex.exp q - Complex.exp (-q)) +
    1/64*(Complex.exp (-q) - Complex.exp q) = 0 by ring, Complex.exp_zero]

set_option maxHeartbeats 800000 in
lemma exp_an (z : ℂ) : AnalyticAt ℂ Complex.exp z := by
  let c := fun n : ℕ => Complex.exp z / n.factorial
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hr : (1:ENNReal) ≤ p.radius := by
    have hs : Summable (fun n => ‖p n‖ * ((1:NNReal) : ℝ)^n) := by
      simpa [p, c, FormalMultilinearSeries.ofScalars_norm, norm_div, div_eq_mul_inv] using
        (Real.summable_pow_div_factorial 1).mul_left ‖Complex.exp z‖
    simpa using p.le_radius_of_summable hs
  apply HasFPowerSeriesOnBall.analyticAt (p := p) (r := 1)
  refine ⟨hr, zero_lt_one, ?_⟩
  intro y _
  rw [Complex.exp_add]
  have ht := (term_summable y).of_norm.hasSum
  rw [exp_tsum] at ht
  apply (ht.mul_left (Complex.exp z)).congr_fun
  intro n
  simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, c, smul_eq_mul, term]
  ring

set_option maxHeartbeats 800000 in
lemma integral_series {ι : Type} [Countable ι] (f : ι → Pot)
    (hf : ∀ i, Measurable (f i)) (hi : ∀ i, Integrable (f i))
    (hs : ∀ t, Summable (fun i => f i t)) (ha : Summable (fun i => ∫ t, ‖f i t‖)) :
    (∫ t, ∑' i, f i t) = ∑' i, ∫ t, f i t := by
  classical
  let g := fun i t => ‖f i t‖
  let G := fun t => ∑' i, g i t
  let F := fun t => ∑' i, f i t
  have hm : Measurable G := Measurable.tsum fun i => (hf i).norm
  have hn : 0 ≤ᵐ[volume] G := Eventually.of_forall fun t => tsum_nonneg fun i => norm_nonneg _
  have hG : (∫⁻ t, ENNReal.ofReal (G t)) = ENNReal.ofReal (∑' i, ∫ t, g i t) := by
    have he (t) : ENNReal.ofReal (G t) = ∑' i, ENNReal.ofReal (g i t) :=
      ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg _) (hs t).norm
    simp_rw [he]
    rw [lintegral_tsum (fun i => (hf i).norm.ennreal_ofReal.aemeasurable),
      ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun t => norm_nonneg _) ha]
    exact tsum_congr fun i => (ofReal_integral_eq_lintegral_ofReal (hi i).norm
      (Eventually.of_forall fun t => norm_nonneg _)).symm
  have hGi : Integrable G := ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
    (by rw [hG]; exact ENNReal.ofReal_lt_top)⟩
  have hFi : Integrable F := hGi.mono' (Measurable.tsum hf).aestronglyMeasurable
    (Eventually.of_forall fun t => norm_tsum_le_tsum_norm (hs t).norm)
  have he : (∫ t, G t) = ∑' i, ∫ t, g i t := by
    rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable, hG,
      ENNReal.toReal_ofReal (tsum_nonneg fun i => integral_nonneg fun t => norm_nonneg _)]
  have hle (s : Finset ι) :
      ‖(∑ i ∈ s, ∫ t, f i t) - ∫ t, F t‖ ≤
        (∑' i, ∫ t, g i t) - ∑ i ∈ s, ∫ t, g i t := by
    have hg (i) : Integrable (g i) := (hi i).norm
    have isf := integrable_finsetSum s (fun i _ => hi i)
    have isg := integrable_finsetSum s (fun i _ => hg i)
    rw [← he, ← integral_finsetSum s (fun i _ => hi i), ← integral_finsetSum s (fun i _ => hg i),
      ← integral_sub isf hFi, ← integral_sub hGi isg]
    apply norm_integral_le_of_norm_le (hGi.sub isg)
    apply Eventually.of_forall
    intro t
    simp only [F, G, Pi.sub_apply]
    rw [← (hs t).sum_add_tsum_compl (s := s), ← (show Summable (fun i => g i t) from
      (hs t).norm).sum_add_tsum_compl (s := s), ← sub_sub, sub_self, zero_sub, norm_neg, add_sub_cancel_left]
    exact norm_tsum_le_tsum_norm ((hs t).norm.subtype _)
  have hl : Tendsto (fun s : Finset ι => (∑' i, ∫ t, g i t) - ∑ i ∈ s, ∫ t, g i t)
      atTop (𝓝 0) := by
    simpa only [g, sub_self] using! (tendsto_const_nhds (x := ∑' i, ∫ t, g i t)).sub ha.hasSum
  exact (HasSum.tsum_eq (tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun s => norm_nonneg _) hle hl) :
    HasSum (fun i => ∫ t, f i t) (∫ t, F t))).symm

set_option maxHeartbeats 800000 in
def unitBox (s : ℝ) (t : ℝ) := if t ∈ Set.Ico s (s+1) then (1:ℝ) else 0

set_option maxHeartbeats 800000 in
lemma unitBox_mass (s : ℝ) :
    Integrable (unitBox s) ∧ (∫ t, unitBox s t) = 1 := by
  have hm : Measurable (unitBox s) :=
    Measurable.ite measurableSet_Ico measurable_const measurable_const
  have hn : 0 ≤ᵐ[volume] unitBox s :=
    Eventually.of_forall (fun t => by unfold unitBox; split <;> norm_num)
  have he : (∫⁻ t, ENNReal.ofReal (unitBox s t)) = 1 := by
    rw [show (fun t => ENNReal.ofReal (unitBox s t)) =
        (Set.Ico s (s+1)).indicator (fun _ => (1:ENNReal)) by
          ext t : 1; by_cases h : t ∈ Set.Ico s (s+1) <;> simp [unitBox, h],
        lintegral_indicator measurableSet_Ico, lintegral_const, Measure.restrict_apply_univ]
    simp [Real.volume_Ico]
  exact ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (by simp [he])⟩, by rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable, he]; simp⟩

set_option maxHeartbeats 800000 in
lemma base_bound (q : ℂ) (t : ℝ) :
    ‖Complex.exp (q*t)*box 0 t‖ ≤ Real.exp |q.re| * unitBox 0 t := by
  by_cases ht : t ∈ Set.Ico (0:ℝ) (0+1)
  · simp only [box, unitBox, if_pos ht, mul_one, Complex.norm_exp, Real.exp_le_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (mul_le_mul_of_nonneg_right (le_abs_self q.re) ht.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) (by simpa using ht.2.le))
  · simp only [box, unitBox, if_neg ht, mul_zero, norm_zero, le_refl]

set_option maxHeartbeats 800000 in
lemma H_bound (q : ℂ) : ‖H q‖ ≤ Real.exp |q.re| := by
  apply (norm_integral_le_of_norm_le ((unitBox_mass 0).1.const_mul _)
    (Eventually.of_forall (base_bound q))).trans
  rw [integral_const_mul, (unitBox_mass 0).2, mul_one]

set_option maxHeartbeats 800000 in
def lapTerm (q : ℂ) (p : ℕ × ℕ) (t : ℝ) := Complex.exp (q * t) * dataTerm p t

set_option maxHeartbeats 800000 in
lemma shift_box (s t : ℝ) : box s (t+s) = box 0 t := by
  simp [box, Set.mem_Ico, add_comm s (1:ℝ)]

set_option maxHeartbeats 800000 in
lemma translated (q : ℂ) (p : ℕ × ℕ) (t : ℝ) :
    lapTerm q p (t + shift p) =
      (coeff p * Complex.exp (q * shift p)) * (Complex.exp (q * t) * box 0 t) := by
  simp only [lapTerm, dataTerm, shift_box, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

set_option maxHeartbeats 800000 in
lemma shifted_integral (q : ℂ) (p : ℕ × ℕ) : (∫ t, lapTerm q p t) =
    coeff p * Complex.exp (q * shift p) * H q := by
  rw [← (measurePreserving_add_right (volume : Measure ℝ) (shift p)).integral_comp
    (MeasurableEquiv.addRight (shift p)).measurableEmbedding (lapTerm q p)]
  simp_rw [translated, integral_const_mul]
  rfl

set_option maxHeartbeats 800000 in
lemma transform_swap (q : ℂ) :
    lp target q = ∑' p, ∫ t, lapTerm q p t := by
  let a := fun p => coeff p * Complex.exp (q * shift p)
  have hm (p) : Measurable (lapTerm q p) :=
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul Complex.measurable_ofReal)).mul (data_meas p)
  have hb (p) (t : ℝ) :
      ‖lapTerm q p t‖ ≤ (‖a p‖ * Real.exp |q.re|) * unitBox (shift p) t := by
    obtain ⟨x,rfl⟩ : ∃ x, t = x + shift p := ⟨t-shift p, by ring⟩
    rw [translated, norm_mul, mul_assoc, show unitBox (shift p) (x+shift p) = unitBox 0 x by
      simp [unitBox, Set.mem_Ico, add_comm (shift p) (1:ℝ)]]
    exact mul_le_mul_of_nonneg_left (base_bound q x) (norm_nonneg _)
  have hi (p) : Integrable (lapTerm q p) :=
    ((unitBox_mass (shift p)).1.const_mul _).mono' (hm p).aestronglyMeasurable
      (Eventually.of_forall (hb p))
  have ha : Summable (fun p => ∫ t, ‖lapTerm q p t‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      ((phase_sum q).summable.norm.mul_right (Real.exp |q.re|))
    intro p
    apply (integral_mono (hi p).norm ((unitBox_mass (shift p)).1.const_mul _) (hb p)).trans
    rw [integral_const_mul, (unitBox_mass (shift p)).2, mul_one]
  have hs (t) : Summable (fun p => dataTerm p t) :=
    (norm_series (Wpos t) major_hasSum (fun p => data_bound p t)).1
  rw [← integral_series (lapTerm q) hm hi
    (fun t => (hs t).mul_left _) ha]
  exact integral_congr_ae (Eventually.of_forall fun t => ((hs t).tsum_mul_left _).symm)

set_option maxHeartbeats 800000 in
lemma transform (q : ℂ) : lp target q = 1/1024 * ph q * H q := by
  rw [transform_swap]
  simp_rw [shifted_integral]
  exact ((phase_sum q).mul_right _).tsum_eq

set_option maxHeartbeats 800000 in
lemma transform_pair (q : ℂ) : lp target q * lp target (-q) =
    (1/1024)^2 * H q * H (-q) := by
  rw [transform, transform]
  calc
    _ = (1/1024)^2 * H q * H (-q) * (ph q * ph (-q)) := by ring
    _ = _ := by rw [ph_cancel, mul_one]

/- Finite transfer identities for the ordered kernel. For the integral series
we use a direct triangle decomposition later in the proof. -/
set_option maxHeartbeats 800000 in
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

set_option maxHeartbeats 800000 in
def carrier (q : ℂ) (x y : ℝ) : Mat :=
  !![-1, -Complex.exp (-q*y); Complex.exp (q*x), Complex.exp (q*x)*Complex.exp (-q*y)]

set_option maxHeartbeats 800000 in
def C (q : ℂ) (x : ℝ) : Mat := (q⁻¹) • carrier q x x

set_option maxHeartbeats 800000 in
lemma carrier_mul (q : ℂ) (x y z w : ℝ) :
    carrier q x y * carrier q z w =
      (Complex.exp (q*↑(z-y)) - 1) • carrier q x w := by
  rw [show q*↑(z-y) = -q*y + q*z by push_cast; ring, Complex.exp_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [carrier, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

set_option maxHeartbeats 800000 in
lemma site_det (q a : ℂ) (x : ℝ) : (1 + a • C q x).det = 1 := by
  have he : Complex.exp (q*x) * Complex.exp (-q*x) = 1 := by
    rw [← Complex.exp_add, show q * (x:ℂ) + -q * x = 0 by ring, Complex.exp_zero]
  simp only [neg_mul] at he
  simp [C, carrier, Matrix.det_fin_two]
  linear_combination a*q⁻¹ * he

set_option maxHeartbeats 800000 in
def orderedC (q : ℂ) : {n : ℕ} → Sites (n+1) → Mat
  | 0, x => C q (x 0)
  | _+1, x => C q (x 0) * orderedC q (fun i => x i.succ)

set_option maxHeartbeats 800000 in
lemma site_chain (q : ℂ) {n : ℕ} (x : Sites (n+1)) :
    orderedC q x = (chain q x / q) • carrier q (x 0) (x (Fin.last n)) := by
  induction n with
  | zero => simp [orderedC, C, chain, Fin.last]
  | succ n ih =>
    rw [orderedC, ih, C, smul_mul_assoc, mul_smul_comm, carrier_mul, chain]
    simp only [smul_smul, gap, show (0:Fin (n+1)).succ = 1 by rfl]
    congr 1
    ring

/- A maximum principle from the local power series factorization. -/
set_option maxHeartbeats 800000 in
lemma local_max_const {f : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ f a) (hna : f a ≠ 0)
    (hm : ∀ᶠ z in 𝓝 a, ‖f z‖ ≤ ‖f a‖) : f =ᶠ[𝓝 a] (fun _ => f a) := by
  let h := fun z => f z - f a
  have hh : AnalyticAt ℂ h a := ha.sub analyticAt_const
  by_cases htop : analyticOrderAt h a = ⊤
  · exact (analyticOrderAt_eq_top.mp htop).mono (fun _ e => sub_eq_zero.mp e)
  obtain ⟨g,hg,hng,he⟩ := hh.analyticOrderAt_ne_top.mp htop
  let n := analyticOrderNatAt h a
  have hn : n ≠ 0 := by
    intro hz
    have e : h a = (a-a)^n • g a := he.self_of_nhds
    simp [h, hz] at e
    exact hng e.symm
  let d := Complex.exp (Complex.log (f a / g a) / n)
  have hd : d^n = f a / g a := by
    unfold d
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn),
      Complex.exp_log (div_ne_zero hna hng)]
  let x := fun r : ℝ => a + r*d
  have hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 a) := by
    have hx0 : Continuous x := by unfold x; fun_prop
    simpa [x] using (hx0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have near : ∀ᶠ r in 𝓝[>] (0:ℝ), (d^n * g (x r) / f a).re > 0 := by
    have ht : Tendsto (fun r => (d^n * g (x r) / f a).re) (𝓝[>] (0:ℝ))
        (𝓝 (d^n * g a / f a).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        (((hg.continuousAt.tendsto.comp hx).const_mul _).div_const _)
    rw [show (d^n * g a / f a).re = 1 by rw [hd, div_mul_cancel₀ _ hng, div_self hna, Complex.one_re]] at ht
    exact ht.eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨r,hr,hrm,hre,hrp⟩ :=
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and ((hx.eventually hm).and ((hx.eventually he).and near))).exists
  have hr0 : 0 < r := hr
  have eq : f (x r) / f a = 1 + (r:ℂ)^n * (d^n * g (x r) / f a) := by
    change f (x r) - f a = (a + (r:ℂ)*d - a)^n • g (x r) at hre
    rw [add_sub_cancel_left, smul_eq_mul, mul_pow] at hre
    rw [sub_eq_iff_eq_add.mp hre]
    field_simp
    ring
  have h1 : ‖f (x r) / f a‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hna)]
    exact hrm
  have h2 := (Complex.re_le_norm _).trans h1
  rw [eq, ← Complex.ofReal_pow, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h2
  exact False.elim ((lt_add_of_pos_right (1:ℝ) (mul_pos (pow_pos hr0 n) hrp)).not_ge h2)

set_option maxHeartbeats 800000 in
def disk := {z : ℂ | ‖z‖ < 1}

set_option maxHeartbeats 800000 in
lemma disk_nhd {z : ℂ} (hz : z ∈ disk) : ∀ᶠ y in 𝓝 z, y ∈ disk :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds hz)

set_option maxHeartbeats 800000 in
lemma disk_max {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disk)
    {p q : ℂ → ℝ} (hp : Continuous p) (hq : Continuous q) (hn : ∀ z ∈ disk, 0 ≤ q z)
    (hb : ∀ z, ‖z‖ = 1 → q z = p z ∧ 0 < p z)
    {M : ℝ} (hM : 0 < M) (h : ∀ z ∈ disk, ‖f z‖ * q z ≤ M * p z) :
    ∀ z ∈ disk, ‖f z‖ ≤ M := by
  intro z hz
  by_contra! hbad
  obtain ⟨b,hb1,hb2⟩ := exists_between hbad
  let S := Metric.closedBall (0:ℂ) 1 ∩ {y | b*q y ≤ M*p y}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le (continuous_const.mul hq)
      (continuous_const.mul hp))
  have hzS : z ∈ S := ⟨by simpa [Metric.mem_closedBall] using (show ‖z‖ ≤ 1 from
    le_of_lt hz), (mul_le_mul_of_nonneg_right hb2.le (hn z hz)).trans (h z hz)⟩
  have hs : S ⊆ disk := by
    intro y hy
    have hl : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy.1
    refine hl.lt_of_ne (fun he => ?_)
    obtain ⟨he', hpos⟩ := hb y he
    exact (mul_lt_mul_of_pos_right hb1 hpos).not_ge (by rw [← he']; simpa [he'] using hy.2)
  have hc : ContinuousOn (fun y => ‖f y‖) S := (hf.continuousOn.mono hs).norm
  obtain ⟨a,ha,hmax⟩ := hS.exists_isMaxOn ⟨z,hzS⟩ hc
  have ha' := hs ha
  have hlarge := hb2.trans_le (hmax hzS)
  have hcont : ContinuousAt (fun y => ‖f y‖) a := (hf a ha').continuousAt.norm
  have hloc : ∀ᶠ y in 𝓝 a, ‖f y‖ ≤ ‖f a‖ := by
    filter_upwards [disk_nhd ha', hcont.eventually (lt_mem_nhds hlarge)] with y hy hyb
    exact hmax (show y ∈ S from ⟨by simpa [Metric.mem_closedBall] using (show ‖y‖ ≤ 1
      from le_of_lt hy), (mul_le_mul_of_nonneg_right hyb.le (hn y hy)).trans (h y hy)⟩)
  have hall := hf.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := f a)) (by
      rw [show disk = Metric.ball (0:ℂ) 1 by ext; simp [disk]]
      exact (convex_ball _ _).isPreconnected) ha'
        (local_max_const (hf a ha') (norm_pos_iff.mp ((hM.trans hb1).trans hlarge)) hloc)
  have hS' : disk ⊆ S := by
    intro y hy
    have he : f y = f a := hall hy
    exact ⟨by simpa [Metric.mem_closedBall] using (show ‖y‖ ≤ 1 from le_of_lt hy),
      (mul_le_mul_of_nonneg_right (by rwa [he] : b < ‖f y‖).le (hn y hy)).trans (h y hy)⟩
  have hclosed : closure disk ⊆ S := closure_minimal hS' hS.isClosed
  have h1 : (1:ℂ) ∈ closure disk := by
    rw [show disk = Metric.ball (0:ℂ) 1 by ext; simp [disk], closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
    simp
  exact (show ‖(1:ℂ)‖ < 1 from hs (hclosed h1)).ne (norm_one)

open scoped ComplexConjugate

/- A local factor need not be maximal. This lets us directly carry the
order used in breitWignerTerm through the disk substitution. -/
set_option maxHeartbeats 800000 in
def Factor (f : ℂ → ℂ) (a : ℂ) (n : ℕ) :=
  ∃ g, AnalyticAt ℂ g a ∧ f =ᶠ[𝓝 a] (fun z => (z-a)^n * g z)

set_option maxHeartbeats 800000 in
lemma on_sphere {a z : ℂ} (ha : a ∈ disk) (hz : ‖z‖ = 1) :
    ‖z-a‖ = ‖1 - conj a * z‖ ∧ 0 < ‖1 - conj a * z‖ := by
  have hne : z ≠ a := fun e => (show ‖a‖ < 1 from ha).ne (e ▸ hz)
  have he : ‖1 - conj a * z‖ = ‖z-a‖ := by
    rw [show (1:ℂ) - conj a * z = z * conj (z-a) by
      rw [map_sub, mul_sub, Complex.mul_conj, ← Complex.sq_norm, hz]
      simp [mul_comm], norm_mul, Complex.norm_conj, hz, one_mul]
  exact ⟨he.symm, he.symm ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hne)⟩

set_option maxHeartbeats 800000 in
lemma remove_factor {f : ℂ → ℂ} {M : ℝ} (hM : 0 < M) (hf : AnalyticOnNhd ℂ f disk)
    (hb : ∀ z ∈ disk, ‖f z‖ ≤ M) {a : ℂ} {n : ℕ} (ha : a ∈ disk) (hna : a ≠ 0)
    (he : Factor f a n) :
    ∃ F, AnalyticOnNhd ℂ F disk ∧ (∀ z ∈ disk, ‖F z‖ ≤ M) ∧
      ‖f 0‖ = ‖F 0‖ * ‖a‖^n ∧
      ∀ b : ℂ, b ≠ a → ∀ m, Factor f b m → Factor F b m := by
  obtain ⟨g,hg,hfg⟩ := he
  let p := fun z : ℂ => 1 - conj a * z
  let u := fun z : ℂ => (p z / (z-a)) ^ n
  let F := fun z => if z = a then g z * p z ^ n else f z * u z
  have hap (z) : AnalyticAt ℂ p z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hau (z) (h : z ≠ a) : AnalyticAt ℂ u z :=
    ((hap z).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h)).pow n
  have hout (b) (h : b ≠ a) : F =ᶠ[𝓝 b] fun z => f z * u z :=
    (show ∀ᶠ z in 𝓝 b, z ≠ a from isOpen_compl_singleton.mem_nhds h).mono fun z hz => if_neg hz
  have hF : AnalyticOnNhd ℂ F disk := by
    intro b hbd
    by_cases eq : b = a
    · subst b
      apply (hg.mul ((hap a).pow n)).congr
      filter_upwards [hfg] with z hz
      change g z * p z ^ n = F z
      by_cases h : z = a
      · simp [F, h]
      · rw [show F z = f z * u z from if_neg h, hz]
        unfold u
        rw [div_pow]
        field_simp [sub_ne_zero.mpr h]
    · exact ((hf b hbd).mul (hau b eq)).congr (hout b eq).symm
  have hnorm (z : ℂ) (hz : z ≠ a) : ‖F z‖ * ‖z-a‖^n = ‖f z‖ * ‖p z‖^n := by
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
    simp only [F, if_neg hz, u, norm_mul, norm_pow, norm_div, div_pow]
    field_simp
  refine ⟨F,hF,?_,?_,?_⟩
  · apply disk_max hF (p := fun z => ‖p z‖^n) (q := fun z => ‖z-a‖^n)
      (by unfold p; fun_prop) (by fun_prop) (fun _ _ => by positivity) _ hM
    · intro z hz
      by_cases eq : z = a
      · by_cases hn : n = 0
        · subst n
          simpa [F, eq, hfg.self_of_nhds] using hb a ha
        · rw [eq, sub_self, norm_zero, zero_pow hn, mul_zero]; positivity
      · rw [hnorm _ eq]
        exact mul_le_mul_of_nonneg_right (hb z hz) (by positivity)
    · intro z hz
      obtain ⟨e,ep⟩ := on_sphere ha hz
      exact ⟨congrArg (fun r => r^n) e, pow_pos ep _⟩
  · simpa [p] using (hnorm 0 (Ne.symm hna)).symm
  · rintro b hba m ⟨l,hl,hel⟩
    refine ⟨l*u, hl.mul (hau b hba), ?_⟩
    filter_upwards [hout b hba,hel] with z hz he
    rw [hz,he,Pi.mul_apply,mul_assoc]

set_option maxHeartbeats 800000 in
lemma blaschke_product {ι : Type} (s : Finset ι) (a : ι → ℂ) (n : ι → ℕ)
    (hD : ∀ i ∈ s, a i ∈ disk) (hne : ∀ i ∈ s, a i ≠ 0)
    (hin : ∀ i ∈ s, ∀ j ∈ s, a i = a j → i = j)
    {M : ℝ} (hM : 0 < M)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disk) (hb : ∀ z ∈ disk, ‖f z‖ ≤ M)
    (hfac : ∀ i ∈ s, Factor f (a i) (n i)) :
    ‖f 0‖ ≤ M * ∏ i ∈ s, ‖a i‖ ^ n i := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using hb 0 (by simp [disk])
  | @insert i s hi ih =>
    have h0 := Finset.mem_insert_self i s
    have hm (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    obtain ⟨F,hF,hbF,h0F,hrest⟩ :=
      remove_factor hM hf hb (hD i h0) (hne i h0) (hfac i h0)
    have ht (j) (hj : j ∈ s) : Factor F (a j) (n j) := by
      apply hrest _ _ _ (hfac j (hm j hj))
      intro h
      exact hi (hin j (hm j hj) i h0 h ▸ hj)
    have hl := ih (fun j h => hD j (hm j h)) (fun j h => hne j (hm j h))
      (fun j h k g => hin j (hm j h) k (hm k g)) hF hbF ht
    rw [h0F, Finset.prod_insert hi, mul_left_comm, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans (le_of_eq (by ring))

set_option maxHeartbeats 800000 in
lemma blaschke_sum {ι : Type} (s : Finset ι) (a : ι → ℂ) (n : ι → ℕ)
    (hD : ∀ i ∈ s, a i ∈ disk) (hne : ∀ i ∈ s, a i ≠ 0)
    (hin : ∀ i ∈ s, ∀ j ∈ s, a i = a j → i = j)
    {M : ℝ} (hM : 0 < M)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disk) (hb : ∀ z ∈ disk, ‖f z‖ ≤ M)
    (hfac : ∀ i ∈ s, Factor f (a i) (n i)) (h0 : f 0 ≠ 0) :
    ∑ i ∈ s, (n i : ℝ) * (1 - ‖a i‖^2) ≤ 2*(Real.log M - Real.log ‖f 0‖) := by
  have hp (i) (hi : i ∈ s) := norm_pos_iff.mpr (hne i hi)
  have ht := Real.log_le_log (norm_pos_iff.mpr h0)
    (blaschke_product s a n hD hne hin hM hf hb hfac)
  have hpow (i) (hi : i ∈ s) := pow_ne_zero (n i) (hp i hi).ne'
  rw [Real.log_mul hM.ne' (Finset.prod_ne_zero_iff.mpr hpow), Real.log_prod hpow] at ht
  calc
    _ ≤ ∑ i ∈ s, -2 * Real.log (‖a i‖ ^ n i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Real.log_pow]
      have h := Real.log_le_sub_one_of_pos (pow_pos (hp i hi) 2)
      rw [Real.log_pow] at h
      push_cast at h
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (n i))]
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

/- Control of the comparison function near zero and on the unit circle. -/
set_option maxHeartbeats 800000 in
lemma box_integral : (∫ t, box 0 t) = 1 := by
  rw [show box 0 = (Set.Ico (0:ℝ) (0+1)).indicator (fun _ => (1:ℂ)) by
    funext t; simp only [box, Set.indicator]]
  rw [ind_eval measurableSet_Ico (by simp [Real.volume_Ico])]
  simp [Measure.real, Real.volume_Ico]

set_option maxHeartbeats 800000 in
lemma H_lower : ∃ r : ℝ, 0 < r ∧ ∀ q : ℂ, ‖q‖ < r → 1/2 ≤ ‖H q‖ := by
  obtain ⟨r,hr,he⟩ := Metric.continuousAt_iff.mp (Complex.continuous_exp.continuousAt
    (x := 0)) (1/2) (by norm_num)
  refine ⟨r,hr,fun q hq => ?_⟩
  have hm : Measurable (box 0) :=
    Measurable.ite measurableSet_Ico measurable_const measurable_const
  have hb : Integrable (box 0) := (unitBox_mass 0).1.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun t => by unfold box unitBox; split <;> simp)
  have hi : Integrable (fun t : ℝ => Complex.exp (q*t)*box 0 t) :=
    ((unitBox_mass 0).1.const_mul _).mono'
      ((Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.measurable_ofReal)).mul hm).aestronglyMeasurable
      (Eventually.of_forall (base_bound q))
  have h : ‖H q - 1‖ ≤ 1/2 := by
    unfold H lp
    rw [← box_integral, ← integral_sub hi hb]
    apply (norm_integral_le_of_norm_le ((unitBox_mass 0).1.const_mul (1/2:ℝ)) ?_).trans
    · rw [integral_const_mul, (unitBox_mass 0).2, mul_one]
    · apply Eventually.of_forall
      intro t
      by_cases ht : t ∈ Set.Ico (0:ℝ) (0+1)
      · have ht1 : ‖(t:ℂ)‖ ≤ 1 := by rw [Complex.norm_of_nonneg ht.1]; simpa using ht.2.le
        have hle : dist (q*t) (0:ℂ) < r := by
          rw [dist_zero_right, norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) ht1).trans_lt hq
        simpa only [box, unitBox, if_pos ht, mul_one, dist_eq_norm, Complex.exp_zero]
          using (he hle).le
      · simp only [box, unitBox, if_neg ht, mul_zero, sub_self, norm_zero, le_refl]
  linarith [norm_sub_norm_le (1:ℂ) (H q), norm_sub_rev (H q) 1, norm_one (α := ℂ)]

set_option maxHeartbeats 800000 in
def P (k : ℂ) := Q k ^ 2 - (1/1024)^2 * H (Q k) * H (-Q k)

set_option maxHeartbeats 800000 in
lemma Q_norm (k : ℂ) : ‖Q k‖ = 2 * ‖k‖ := by simp [Q]
set_option maxHeartbeats 800000 in
lemma Q_re (k : ℂ) : (Q k).re = -2*k.im := by simp [Q, Complex.mul_re]

set_option maxHeartbeats 800000 in
lemma P_small : ∃ r : ℝ, 0 < r ∧ ∀ k : ℂ, ‖k‖ < r → P k ≠ 0 := by
  obtain ⟨r,hr,hh⟩ := H_lower
  refine ⟨min (r/2) (1/8192), by positivity, ?_⟩
  intro k hk h
  have hb : ‖Q k‖ < r := by rw [Q_norm]; linarith [(lt_min_iff.mp hk).1]
  have ht := congrArg norm (sub_eq_zero.mp h)
  rw [norm_pow, norm_mul, norm_mul, norm_pow, norm_div, norm_one,
      Complex.norm_ofNat, Q_norm] at ht
  have h₁ := hh (Q k) hb
  have h₂ := hh (-Q k) (by rwa [norm_neg])
  have h₃ := mul_le_mul h₁ h₂ (by norm_num) (norm_nonneg _)
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) (lt_min_iff.mp hk).2.le 2
  nlinarith

set_option maxHeartbeats 800000 in
lemma P_tail (k : ℂ) : ‖(1/1024:ℂ)^2 * H (Q k) * H (-Q k)‖ ≤
    (1/1024:ℝ)^2 * Real.exp (2 * |(Q k).re|) := by
  rw [norm_mul, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, mul_assoc,
    two_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (H_bound _) (by simpa using H_bound (-Q k))
    (norm_nonneg _) (Real.exp_pos _).le) (by positivity)

set_option maxHeartbeats 800000 in
lemma P_large {k : ℂ} (h : ‖k‖ = 1) : P k ≠ 0 := by
  intro e
  have hb := P_tail k
  rw [← sub_eq_zero.mp e, norm_pow, Q_norm, h] at hb
  have ht := (Complex.abs_re_le_norm (Q k)).trans (show ‖Q k‖ ≤ 2 by rw [Q_norm,h]; norm_num)
  have h₁ : Real.exp (2*|(Q k).re|) ≤ 16*16 := by
    rw [two_mul, Real.exp_add]
    have h₂ := (Real.exp_le_exp.mpr ht).trans exp_two_bound
    exact mul_le_mul h₂ h₂ (by positivity) (by norm_num)
  linarith

set_option maxHeartbeats 800000 in
def fromD (z : ℂ) := (1+z)/(1-z)
set_option maxHeartbeats 800000 in
def intoD (w : ℂ) := (w-1)/(w+1)

set_option maxHeartbeats 800000 in
lemma disk_ne {z : ℂ} (hz : z ∈ disk) : 1-z ≠ 0 :=
  sub_ne_zero.mpr fun h => (show ‖z‖ < 1 from hz).ne (by rw [← h, norm_one])

set_option maxHeartbeats 800000 in
lemma from_pos {z : ℂ} (hz : z ∈ disk) : 0 < (fromD z).re := by
  have hn := norm_pos_iff.mpr (disk_ne hz)
  have hl : 0 < Complex.normSq (1-z) := by rw [← Complex.sq_norm]; positivity
  have h : ‖z‖^2 < 1 := by nlinarith [show ‖z‖ < 1 from hz, norm_nonneg z]
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  unfold fromD
  rw [Complex.div_re, ← add_div]
  apply div_pos _ hl
  simp [Complex.add_re, Complex.sub_re]
  nlinarith

set_option maxHeartbeats 800000 in
lemma half_ne {w : ℂ} (hw : 0 < w.re) : w+1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

set_option maxHeartbeats 800000 in
lemma into_good {w : ℂ} (hw : 0 < w.re) :
    intoD w ∈ disk ∧ fromD (intoD w) = w ∧
      (1-‖intoD w‖^2) * ‖w+1‖^2 = 4*w.re := by
  have h := half_ne hw
  have hn := norm_pos_iff.mpr h
  have hsq : ‖w+1‖^2 - ‖w-1‖^2 = 4*w.re := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hd : ‖intoD w‖ < 1 := by
    rw [intoD, norm_div, div_lt_one hn]
    nlinarith [norm_nonneg (w-1)]
  refine ⟨hd, ?_, ?_⟩
  · rw [fromD, div_eq_iff (disk_ne hd), intoD]
    field_simp
    ring
  · rw [intoD,norm_div,div_pow,sub_mul,div_mul_cancel₀ _ (by positivity),one_mul]
    exact hsq

set_option maxHeartbeats 800000 in
lemma from_an {z : ℂ} (hz : z ∈ disk) : AnalyticAt ℂ fromD z :=
  (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) (disk_ne hz)

set_option maxHeartbeats 800000 in
structure Axis (c : ℂ) : Prop where
  size : ‖c‖ = 1
  width : ∀ k : ℂ, |(c*k).re| = |k.im|

set_option maxHeartbeats 800000 in
lemma Axis.nz {c} (hc : Axis c) : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc.size]; norm_num)

set_option maxHeartbeats 800000 in
def kOf (c z : ℂ) := fromD z / c
set_option maxHeartbeats 800000 in
def damp (z : ℂ) := (1-z)^2 * Complex.exp (-4 * fromD z)
set_option maxHeartbeats 800000 in
def test (c z : ℂ) := damp z * P (kOf c z)

set_option maxHeartbeats 800000 in
lemma kOf_an (c : ℂ) (hc : Axis c) {z : ℂ} (hz : z ∈ disk) :
    AnalyticAt ℂ (kOf c) z :=
  (from_an hz).div analyticAt_const hc.nz

set_option maxHeartbeats 800000 in
lemma kOf_ne {c : ℂ} (hc : Axis c) {z : ℂ} (hz : z ∈ disk) : kOf c z ≠ 0 := by
  apply div_ne_zero _ hc.nz
  intro h
  simpa [h] using from_pos hz

set_option maxHeartbeats 800000 in
lemma damp_an {z : ℂ} (hz : z ∈ disk) : AnalyticAt ℂ damp z :=
  ((analyticAt_const.sub analyticAt_id).pow 2).mul
    ((exp_an _).comp (analyticAt_const.mul (from_an hz)))

set_option maxHeartbeats 800000 in
lemma test_ne {c : ℂ} (hc : Axis c) : test c 0 ≠ 0 := by
  apply mul_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
  · apply P_large
    simp [kOf, fromD, hc.size]

set_option maxHeartbeats 800000 in
lemma P_bound (k : ℂ) : ‖P k‖ ≤ (4*‖k‖^2+1) * Real.exp (2*|(Q k).re|) := by
  have h := (norm_sub_le (Q k ^ 2) _).trans
    (add_le_add (le_refl _) (P_tail k))
  rw [norm_pow, Q_norm] at h
  refine h.trans ?_
  have he : 1 ≤ Real.exp (2*|(Q k).re|) := Real.one_le_exp (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg ‖k‖)]

set_option maxHeartbeats 800000 in
lemma test_bound {c : ℂ} (hc : Axis c) (z : ℂ) (hz : z ∈ disk) : ‖test c z‖ ≤ 20 := by
  have hw := hc.width (kOf c z)
  rw [kOf, mul_div_cancel₀ _ hc.nz, abs_of_pos (from_pos hz)] at hw
  have hq : 2*|(Q (kOf c z)).re| = 4 * (fromD z).re := by
    rw [Q_re, abs_mul, hw]
    norm_num [kOf]; ring
  have hd : ‖damp z‖ = ‖1-z‖^2 * (Real.exp (4*(fromD z).re))⁻¹ := by
    simp only [damp, norm_mul, norm_pow, Complex.norm_exp, ← Real.exp_neg]
    simp [Complex.mul_re]
  have h1 : ‖1-z‖ * ‖kOf c z‖ = ‖1+z‖ := by
    rw [kOf, norm_div, hc.size, div_one, ← norm_mul, fromD, mul_div_cancel₀ _ (disk_ne hz)]
  have hm : ‖1-z‖^2 ≤ 4 := by
    nlinarith [norm_sub_le (1:ℂ) z, show ‖z‖ < 1 from hz, norm_nonneg (1-z), norm_one (α := ℂ)]
  have hp : ‖1+z‖^2 ≤ 4 := by
    nlinarith [norm_add_le (1:ℂ) z, show ‖z‖ < 1 from hz, norm_nonneg (1+z), norm_one (α := ℂ)]
  rw [test,norm_mul]
  apply (mul_le_mul_of_nonneg_left (P_bound _) (norm_nonneg _)).trans
  rw [hd, hq]
  calc
    _ = 4*(‖1-z‖*‖kOf c z‖)^2 + ‖1-z‖^2 := by field_simp
    _ ≤ _ := by rw [h1]; linarith

set_option maxHeartbeats 800000 in
def mom (q : ℂ) (n : ℕ) (t : ℝ) :=
  (Complex.exp (q*t) * box 0 t) * term t n
set_option maxHeartbeats 800000 in
def momBd (q : ℂ) (n : ℕ) := Real.exp |q.re| * (1^n / n.factorial)

set_option maxHeartbeats 800000 in
lemma mom_bound (q : ℂ) (n : ℕ) (t : ℝ) : ‖mom q n t‖ ≤ momBd q n * unitBox 0 t := by
  by_cases ht : t ∈ Set.Ico (0:ℝ) (0+1)
  · have h : ‖(t:ℂ)‖ ≤ 1 := by rw [Complex.norm_of_nonneg ht.1]; simpa using ht.2.le
    rw [mom,norm_mul,norm_term,momBd,mul_right_comm]
    exact mul_le_mul (base_bound q t)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity))
      (by positivity) ((norm_nonneg _).trans (base_bound q t))
  · simp only [mom,box,unitBox,if_neg ht,mul_zero,zero_mul,norm_zero,le_refl]

set_option maxHeartbeats 800000 in
lemma H_an (q : ℂ) : AnalyticAt ℂ H q := by
  let c := fun n => ∫ t, mom q n t
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hm (n) : Measurable (mom q n) := by
    have hb : Measurable (box 0) :=
      Measurable.ite measurableSet_Ico measurable_const measurable_const
    exact ((Complex.continuous_exp.measurable.comp
      (measurable_const.mul Complex.measurable_ofReal)).mul hb).mul
      (by unfold term; fun_prop : Measurable (fun t : ℝ => term t n))
  have hi (n) : Integrable (mom q n) := ((unitBox_mass 0).1.const_mul _).mono'
    (hm n).aestronglyMeasurable (Eventually.of_forall (mom_bound q n))
  have hr : (1:ENNReal) ≤ p.radius := by
    have hs : Summable (fun n => ‖p n‖ * ((1:NNReal) : ℝ)^n) := by
      apply Summable.of_nonneg_of_le (fun n => by positivity) _
        ((Real.summable_pow_div_factorial 1).mul_left (Real.exp |q.re|))
      intro n
      simp only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
      apply (norm_integral_le_of_norm_le ((unitBox_mass 0).1.const_mul _)
        (Eventually.of_forall (mom_bound q n))).trans
      rw [integral_const_mul, (unitBox_mass 0).2, mul_one]
      simp [momBd]
    simpa using p.le_radius_of_summable hs
  apply HasFPowerSeriesOnBall.analyticAt (p := p) (r := 1)
  refine ⟨hr, zero_lt_one, ?_⟩
  intro y _
  let f := fun n t => mom q n t * y^n
  have he (t : ℝ) (n : ℕ) :
      f n t = (Complex.exp (q*t) * box 0 t) * term (y*t) n := by
    simp only [f,mom,term,mul_pow]; ring
  have hs (t) : HasSum (fun n => f n t) (Complex.exp ((q+y)*t) * box 0 t) := by
    have ht := (term_summable (y*t)).of_norm.hasSum
    rw [exp_tsum] at ht
    simp_rw [he]
    rw [add_mul,Complex.exp_add,mul_right_comm]
    exact ht.mul_left _
  have ha : Summable (fun n => ∫ t, ‖f n t‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      ((Real.summable_pow_div_factorial ‖y‖).mul_left (Real.exp |q.re|))
    intro n
    have h : ∀ t, ‖f n t‖ ≤ momBd q n * ‖y‖^n * unitBox 0 t := by
      intro t
      unfold f
      rw [norm_mul,norm_pow,mul_right_comm (momBd q n)]
      exact mul_le_mul_of_nonneg_right (mom_bound q n t) (by positivity)
    apply (integral_mono ((hi n).mul_const (y^n)).norm
      ((unitBox_mass 0).1.const_mul _) h).trans
    rw [integral_const_mul,(unitBox_mass 0).2,mul_one]
    unfold momBd
    apply le_of_eq; ring
  have hswap := integral_series f (fun n => (hm n).mul measurable_const)
    (fun n => (hi n).mul_const _) (fun t => (hs t).summable) ha
  simp_rw [(hs _).tsum_eq] at hswap
  have hi' : Summable (fun n => ∫ t, f n t) :=
    ha.of_norm_bounded (fun n => norm_integral_le_integral_norm _)
  rw [show H (q+y) = _ from hswap]
  apply hi'.hasSum.congr_fun
  intro n
  simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, c, f,
    integral_mul_const]

set_option maxHeartbeats 800000 in
lemma P_an (k : ℂ) : AnalyticAt ℂ P k := by
  have ha : AnalyticAt ℂ Q k := analyticAt_const.mul analyticAt_id
  exact (ha.pow 2).sub ((analyticAt_const.mul ((H_an _).comp ha)).mul
    ((H_an _).comp (f := fun z => -(Q z)) ha.neg))

set_option maxHeartbeats 800000 in
lemma factor_order {f : ℂ → ℂ} {k : ℂ} (ha : AnalyticAt ℂ f k) :
    Factor f k (analyticOrderNatAt f k) := by
  by_cases h : analyticOrderAt f k = ⊤
  · exact ⟨f, ha, Eventually.of_forall fun z => by simp [analyticOrderNatAt,h]⟩
  · obtain ⟨g,hg,_,he⟩ := ha.analyticOrderAt_ne_top.mp h
    exact ⟨g,hg,he⟩

/- Local boundedness of the opposite determinant suffices for the order bound. -/
set_option maxHeartbeats 800000 in
def Valid (u : Pot) : Prop :=
  (∀ k : ℂ, k ≠ 0 → ∃ M : ℝ, ∀ᶠ z in 𝓝 k, ‖scatteringDet u z‖ ≤ M) ∧
    ∀ k : ℂ, k ≠ 0 → P k = Q k^2 * scatteringDet u k * scatteringDet u (-k)

/- Factor the analytic comparison function. If its order n were smaller than
the packet order m, division by the nth power would leave a nonzero germ
bounded in norm by a multiple of the positive power m - n. -/
set_option maxHeartbeats 800000 in
lemma P_factor {u : Pot} (hu : Valid u) {k : ℂ} (hk : k ≠ 0) :
    Factor P k (analyticOrderNatAt (scatteringDet u) k) := by
  let m := analyticOrderNatAt (scatteringDet u) k
  by_cases hm : m = 0
  · exact ⟨P,P_an k,Eventually.of_forall fun z => by change P z = (z-k)^m*P z; simp [hm]⟩
  have hf : AnalyticAt ℂ (scatteringDet u) k := by
    by_contra h
    exact hm (by simp [m,analyticOrderNatAt,analyticOrderAt_eq_zero.mpr (Or.inl h)])
  obtain ⟨f,hf',he⟩ := factor_order hf
  by_cases hp : analyticOrderAt P k = ⊤
  · exact ⟨fun _ => 0,analyticAt_const,(analyticOrderAt_eq_top.mp hp).mono fun z hz =>
      by simp [hz]⟩
  let n := analyticOrderNatAt P k
  obtain ⟨g,hg,hg0,hg'⟩ := (P_an k).analyticOrderAt_ne_top.mp hp
  have hnm : m ≤ n := by
    by_contra! hn
    obtain ⟨M,hM⟩ := hu.1 (-k) (neg_ne_zero.mpr hk)
    let r := fun z => (Q z)^2 * f z
    have hc : ContinuousAt r k := by
      have hq : ContinuousAt Q k := by unfold Q; fun_prop
      exact (hq.pow 2).mul hf'.continuousAt
    have ht : Tendsto (fun z => ‖z-k‖^(m-n)*‖r z‖*M) (𝓝[≠] k) (𝓝 0) := by
      have ht' : ContinuousAt (fun z => ‖z-k‖^(m-n)*‖r z‖*M) k :=
        (((continuousAt_id.sub continuousAt_const).norm.pow (m-n)).mul hc.norm).mul continuousAt_const
      simpa only [sub_self,norm_zero,zero_pow (Nat.sub_pos_of_lt hn).ne',zero_mul] using
        ht'.tendsto.mono_left (nhdsWithin_le_nhds (s := {k}ᶜ))
    have h₁ : ∀ᶠ z in 𝓝 k, ‖scatteringDet u (-z)‖ ≤ M :=
      (continuousAt_id.neg : ContinuousAt (fun z : ℂ => -z) k).eventually hM
    have h₂ : ∀ᶠ z in 𝓝 k, z ≠ 0 := isOpen_compl_singleton.mem_nhds hk
    have h₃ : ∀ᶠ z in 𝓝[≠] k, ‖g z‖ ≤ ‖z-k‖^(m-n)*‖r z‖*M := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds, hg'.filter_mono nhdsWithin_le_nhds,
        h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z hz hzg hzm hz0 hzk
      have hzz : z ≠ k := hzk
      have eq : (z-k)^n * g z = (z-k)^n * ((z-k)^(m-n) * r z * scatteringDet u (-z)) := by
        calc
          _ = P z := hzg.symm
          _ = _ := by
            rw [hu.2 z hz0, hz, ← mul_assoc ((z-k)^n), ← mul_assoc ((z-k)^n),
              ← pow_add,Nat.add_sub_of_le hn.le]
            unfold r m
            ring
      have eq' := mul_left_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr hzz)) eq
      rw [eq',norm_mul,norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left hzm (by positivity)
    have hle := le_of_tendsto_of_tendsto
      (hg.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds) ht h₃
    exact (norm_pos_iff.mpr hg0).not_ge hle
  refine ⟨fun z => (z-k)^(n-m)*g z, ((analyticAt_id.sub analyticAt_const).pow _).mul hg, ?_⟩
  filter_upwards [hg'] with z hz
  change P z = (z-k)^m * ((z-k)^(n-m)*g z)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hnm]
  exact hz

set_option maxHeartbeats 800000 in
lemma test_an {c : ℂ} (hc : Axis c) :
    AnalyticOnNhd ℂ (test c) disk :=
  fun _ hz => (damp_an hz).mul ((P_an _).comp (kOf_an c hc hz))

set_option maxHeartbeats 800000 in
lemma test_factor {u : Pot} (hu : Valid u) {c : ℂ} (hc : Axis c)
    {k : ℂ} (hk : 0 < (c*k).re) :
    Factor (test c) (intoD (c*k)) (analyticOrderNatAt (scatteringDet u) k) := by
  let a := intoD (c*k)
  have h := into_good hk
  have ha : a ∈ disk := h.1
  have he : kOf c a = k := by rw [kOf, show fromD a = _ from h.2.1, mul_div_cancel_left₀ _ hc.nz]
  have hne : k ≠ 0 := he ▸ kOf_ne hc ha
  obtain ⟨g,hg,hfg⟩ := P_factor hu hne
  let l := fun z : ℂ => (1+c*k) / (1-z) / c
  have hl : AnalyticAt ℂ l a :=
    (analyticAt_const.div (analyticAt_const.sub analyticAt_id) (disk_ne ha)).div analyticAt_const hc.nz
  have hl' (z) (hz : z ∈ disk) : kOf c z - k = (z-a)*l z := by
    unfold kOf fromD l a intoD
    field_simp [hc.nz, disk_ne hz, half_ne hk]
    ring
  let m := analyticOrderNatAt (scatteringDet u) k
  refine ⟨fun z => damp z * (l z)^m * g (kOf c z),
    ((damp_an ha).mul (hl.pow m)).mul (hg.comp_of_eq (kOf_an c hc ha) he), ?_⟩
  have ht : Tendsto (kOf c) (𝓝 a) (𝓝 k) := he ▸ (kOf_an c hc ha).continuousAt.tendsto
  filter_upwards [disk_nhd ha, ht.eventually hfg] with z hz h₂
  rw [test,h₂,hl' z hz,mul_pow]
  unfold m
  ring

set_option maxHeartbeats 800000 in
def orders (u : Pot) := analyticOrderNatAt (scatteringDet u)

set_option maxHeartbeats 800000 in
lemma root {u : Pot} (hu : Valid u) {k : ℂ} (hk : k ≠ 0) (hn : orders u k ≠ 0) :
    P k = 0 := by
  have h : scatteringDet u k = 0 := by
    by_contra h
    exact hn (by simp [orders, analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr h)])
  rw [hu.2 k hk, h, mul_zero, zero_mul]

set_option maxHeartbeats 800000 in
lemma bw_abs (u : Pot) (k : ℂ) : ‖breitWignerTerm u k‖ = orders u k * |k.im| / ‖k‖^2 := by
  by_cases hk : k = 0
  · simp [hk, breitWignerTerm]
  simp [breitWignerTerm, hk, orders]

set_option maxHeartbeats 800000 in
def active (u : Pot) (c k : ℂ) := 0 < (c*k).re ∧ orders u k ≠ 0

set_option maxHeartbeats 800000 in
lemma active_ne {u : Pot} {c k : ℂ} (h : active u c k) : k ≠ 0 := by
  intro he
  simpa [he] using h.1

set_option maxHeartbeats 800000 in
lemma active_into {u : Pot} (hu : Valid u) {c k} (hc : Axis c) (h : active u c k) :
    intoD (c*k) ≠ 0 := by
  intro e
  have he := (into_good h.1).2.1
  rw [e] at he
  have h1 : ‖k‖ = 1 := by
    have ht := congrArg norm he
    simpa [fromD,norm_mul,hc.size] using ht.symm
  exact P_large h1 (root hu (active_ne h) h.2)

set_option maxHeartbeats 800000 in
lemma bw_le {u : Pot} (hu : Valid u) {c k} (hc : Axis c) (h : active u c k)
    {r : ℝ} (hr : 0 < r) (hs : ∀ k : ℂ, ‖k‖ < r → P k ≠ 0) :
    ‖breitWignerTerm u k‖ ≤ ((1+1/r)^2/4) *
      ((orders u k : ℝ) * (1-‖intoD (c*k)‖^2)) := by
  have hk := active_ne h
  have hkr : r ≤ ‖k‖ := le_of_not_gt (fun ht => hs _ ht (root hu hk h.2))
  have ha : ‖c*k+1‖^2 ≤ (1+1/r)^2 * ‖k‖^2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_add_le _ _).trans
    rw [norm_mul,hc.size,norm_one,add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add le_rfl ((one_le_div hr).mpr hkr)
  obtain ⟨hd,_,he⟩ := into_good h.1
  have hn : 0 ≤ 1-‖intoD (c*k)‖^2 := by
    nlinarith [show ‖intoD (c*k)‖ < 1 from hd, norm_nonneg (intoD (c*k))]
  rw [bw_abs, ← hc.width, abs_of_pos h.1, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hk) 2)]
  have hm := mul_le_mul_of_nonneg_left ha hn
  rw [he] at hm
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (orders u k))]

open scoped Classical in
set_option maxHeartbeats 800000 in
def side (u : Pot) (c k : ℂ) : ℝ := if active u c k then ‖breitWignerTerm u k‖ else 0

open scoped Classical in
set_option maxHeartbeats 800000 in
lemma side_sum {u : Pot} (hu : Valid u) {c : ℂ} (hc : Axis c) : Summable (side u c) := by
  obtain ⟨r,hr,hs⟩ := P_small
  apply summable_of_sum_le (c := ((1+1/r)^2/4)*(2*(Real.log 20 - Real.log ‖test c 0‖)))
    (fun k => by unfold side; split <;> simp)
  intro s
  let t := s.filter (active u c)
  have ht (k) (h : k ∈ t) : active u c k := (Finset.mem_filter.mp h).2
  have hi (k) (hk : k ∈ t) (l) (hl : l ∈ t) (he : intoD (c*k) = intoD (c*l)) : k = l := by
    apply mul_left_cancel₀ hc.nz
    rw [← (into_good (ht k hk).1).2.1, ← (into_good (ht l hl).1).2.1, he]
  have hb := blaschke_sum t (fun k => intoD (c*k)) (orders u)
    (fun k h => (into_good (ht k h).1).1) (fun k h => active_into hu hc (ht k h))
    hi (by norm_num : (0:ℝ) < 20) (test_an hc) (test_bound hc)
    (fun k h => test_factor hu hc (ht k h).1) (test_ne hc)
  simp only [side, ← Finset.sum_filter]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (1+1/r)^2 / 4))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k h => bw_le hu hc (ht k h) hr hs

open scoped Classical in
set_option maxHeartbeats 800000 in
lemma summable_of_valid {u : Pot} (hu : Valid u) : Summable (breitWignerTerm u) := by
  have hp : Axis I := ⟨Complex.norm_I, by intro k; simp⟩
  have hm : Axis (-I) := ⟨by simp, by intro k; simp⟩
  apply Summable.of_norm_bounded ((side_sum hu hp).add (side_sum hu hm))
  intro k
  simp only [bw_abs, side, active, Complex.I_mul_re, neg_mul, Complex.neg_re, neg_neg]
  by_cases h : orders u k = 0
  · simp [h]
  rcases lt_trichotomy k.im 0 with hl|hl|hl
  · simp [h,hl,not_lt_of_ge hl.le]
  · simp [hl]
  · simp [h,hl,not_lt_of_ge hl.le]

/- Sorting, permutation invariance and removal of the factorial. On ties
the integrand is zero, so the permutation identity is pointwise. -/
set_option maxHeartbeats 800000 in
lemma site_sort {n} (x : Sites n) (hx : Function.Injective x) :
    ∃ e : Equiv.Perm (Fin n), StrictMono (x ∘ e) := by
  let s := Finset.univ.image x
  have hc : s.card = n := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  let y := s.orderEmbOfFin hc
  have hy (i : Fin n) : ∃ j, x j = y i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hc i)
    exact ⟨j,hj⟩
  choose e he using hy
  have hi : Function.Injective e := by
    intro i j h
    apply y.injective
    rw [← he, ← he, h]
  refine ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hi), ?_⟩
  intro i j hij
  change x (e i) < x (e j)
  rw [he,he]
  exact y.strictMono hij

set_option maxHeartbeats 800000 in
lemma site_unique {n} (x : Sites n) (e p : Equiv.Perm (Fin n))
    (he : StrictMono (x ∘ e)) (hp : StrictMono (x ∘ p)) : p = e := by
  have h (a b : Equiv.Perm (Fin n)) (ha : StrictMono (x ∘ a)) (hb : StrictMono (x ∘ b)) :
      StrictMono (a.symm ∘ b) := by
    intro i j hij
    apply ha.lt_iff_lt.mp
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact hb hij
  apply Equiv.ext
  intro i
  have h1 : i ≤ e.symm (p i) := (h e p he hp).id_le i
  have h2 := (h p e hp he).id_le (e.symm (p i))
  simp only [Function.comp_apply, id_eq, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h2
  exact (e.symm_apply_eq.mp (le_antisymm h2 h1))

set_option maxHeartbeats 800000 in
lemma integral_perm {n : ℕ} (p : Equiv.Perm (Fin n)) (f : Sites n → ℂ) :
    (∫ x, f (x ∘ p) ∂sitesVol n) = ∫ x, f x ∂sitesVol n := by
  have hp := measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure ℝ)) p.symm
  apply Eq.trans _ (hp.integral_comp' f)
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  apply congrArg f
  funext i
  exact (by simpa using (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin n => ℝ) p.symm x (p i)).symm)

set_option maxHeartbeats 800000 in
lemma int_perm {n : ℕ} (p : Equiv.Perm (Fin n)) {f : Sites n → ℂ}
    (hf : Integrable f (sitesVol n)) :
    Integrable (fun x => f (x ∘ p)) (sitesVol n) := by
  have hp := measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure ℝ)) p.symm
  apply (hp.integrable_comp_of_integrable hf).congr
  apply Eventually.of_forall
  intro x
  apply congrArg f
  funext i
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin n => ℝ) p.symm x (p i))

/- Ordered coefficients, indexed by the number of gaps. -/
set_option maxHeartbeats 800000 in
def ordered (u : Pot) (q : ℂ) (n : ℕ) (x : Sites (n+1)) : ℂ :=
  if StrictMono x then (∏ i, u (x i)) * chain q x else 0

set_option maxHeartbeats 800000 in
def alpha (u : Pot) (q : ℂ) (n : ℕ) := ∫ x, ordered u q n x ∂sitesVol (n+1)
set_option maxHeartbeats 800000 in
def beta (u : Pot) (q : ℂ) (n : ℕ) :=
  ∫ x, Complex.exp (q * x 0) * ordered u q n x ∂sitesVol (n+1)
set_option maxHeartbeats 800000 in
def aa (u : Pot) (q : ℂ) := 1 - (∑' n, alpha u q n) / q
set_option maxHeartbeats 800000 in
def bb (u : Pot) (q : ℂ) := (∑' n, beta u q n) / q

set_option maxHeartbeats 800000 in
def fred (u : Pot) (k : ℂ) (n : ℕ) (x : Sites n) :=
  (∏ i, u (x i)) * (kernelMat k x).det

set_option maxHeartbeats 800000 in
lemma fred_reindex (u : Pot) (k : ℂ) {n : ℕ} (x : Sites n) (p : Equiv.Perm (Fin n)) :
    fred u k n (x ∘ p) = fred u k n x := by
  exact congrArg₂ (· * ·) (Equiv.prod_comp p (fun i => u (x i)))
    (Matrix.det_submatrix_equiv_self p (kernelMat k x))

set_option maxHeartbeats 800000 in
lemma fred_sum (u : Pot) (k : ℂ) (hk : k ≠ 0) {n : ℕ} (x : Sites (n+1)) :
    fred u k (n+1) x =
      ∑ p : Equiv.Perm (Fin (n+1)), (-1/Q k)*ordered u (Q k) n (x ∘ p) := by
  by_cases hx : Function.Injective x
  · obtain ⟨e,he⟩ := site_sort x hx
    rw [Finset.sum_eq_single e]
    · rw [← fred_reindex _ _ x e, fred, det_ordered hk _ he.monotone, ordered, if_pos he]
      ring
    · intro p _ hp
      rw [ordered, if_neg (fun h => hp (site_unique x e p he h)), mul_zero]
    · simp
  · unfold Function.Injective at hx
    push Not at hx
    obtain ⟨i,j,hij,hn⟩ := hx
    have hdet : (kernelMat k x).det = 0 := by
      apply Matrix.det_zero_of_row_eq hn
      funext y
      simp [kernelMat,hij]
    rw [fred,hdet,mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro p _
    have h : ¬StrictMono (x ∘ p) := by
      intro h
      exact hn (p.symm.injective (h.injective (a₁ := p.symm i) (a₂ := p.symm j) (by simpa using hij)))
    rw [ordered,if_neg h,mul_zero]

set_option maxHeartbeats 800000 in
lemma fred_empty (u : Pot) (k : ℂ) :
    (1 / ((0:ℕ).factorial : ℂ)) * (∫ x, fred u k 0 x ∂sitesVol 0) = 1 := by
  simp [fred, Measure.real, sitesVol]

set_option maxHeartbeats 800000 in
def dampSite (m t : ℝ) := Real.exp (m*|t|)

set_option maxHeartbeats 800000 in
lemma site_bound {u : Pot} (hu : Ball u) {m : ℝ} (hm : 0 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, ‖u t‖ * (dampSite m t)^2 ≤ C * bulk t := by
  obtain ⟨C,hC,h⟩ := sharp_decay hu (2+2*m) (by positivity)
  refine ⟨C,hC,fun t => ?_⟩
  apply (mul_le_mul_of_nonneg_right (h t) (sq_nonneg _)).trans
  unfold bulk dampSite
  rw [mul_assoc, sq, ← Real.exp_add, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

set_option maxHeartbeats 800000 in
lemma gap_bound (q : ℂ) (x y : ℝ) :
    ‖gap q (y-x)‖ ≤ (2/‖q‖) * (dampSite ‖q‖ x * dampSite ‖q‖ y) := by
  have he : ‖Complex.exp (q * ↑(y-x))‖ ≤ dampSite ‖q‖ x * dampSite ‖q‖ y := by
    rw [Complex.norm_exp,dampSite,dampSite,← Real.exp_add,Real.exp_le_exp,← mul_add]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,add_comm]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (norm_nonneg _)
  have h1 : ‖(1:ℂ)‖ ≤ dampSite ‖q‖ x * dampSite ‖q‖ y := by
    rw [norm_one,dampSite,dampSite,← Real.exp_add]
    exact Real.one_le_exp (by positivity)
  rw [gap,norm_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)

set_option maxHeartbeats 800000 in
lemma chain_bound {u : Pot} {q : ℂ} {C : ℝ} (hC : 0 < C)
    (h : ∀ t, ‖u t‖ * (dampSite ‖q‖ t)^2 ≤ C * bulk t)
    {n : ℕ} (x : Sites (n+1)) :
    ‖(∏ i, u (x i)) * chain q x‖ * dampSite ‖q‖ (x 0) ≤
      C * (C*(2/‖q‖))^n * ∏ i, bulk (x i) := by
  induction n with
  | zero =>
    simp [chain]
    apply le_trans _ (h _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact le_self_pow₀ (Real.one_le_exp (by positivity)) (by decide)
  | succ n ih =>
    let y := fun i : Fin (n+1) => x i.succ
    have hh := ih y
    rw [Fin.prod_univ_succ,chain,Fin.prod_univ_succ (fun i => bulk (x i)),pow_succ]
    have hd (t) : 0 < dampSite ‖q‖ t := Real.exp_pos _
    have hb (t) : 0 < bulk t := Real.exp_pos _
    rw [norm_mul, norm_mul, norm_mul]
    rw [norm_mul] at hh
    have hgap := gap_bound q (x 0) (x 1)
    have h0 := h (x 0)
    calc
      _ ≤ ‖u (x 0)‖ * ‖∏ i, u (y i)‖ *
          ((2 / ‖q‖ * (dampSite ‖q‖ (x 0) * dampSite ‖q‖ (x 1))) * ‖chain q y‖) *
            dampSite ‖q‖ (x 0) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hgap (norm_nonneg _)) (by positivity)) (hd _).le
      _ = (‖u (x 0)‖ * (dampSite ‖q‖ (x 0))^2) *
          (‖∏ i, u (y i)‖ * ‖chain q y‖ * dampSite ‖q‖ (y 0)) * (2 / ‖q‖) := by
            rw [show y 0 = x 1 by rfl]; ring
      _ ≤ (C*bulk (x 0)) * (C * (C*(2/‖q‖))^n * ∏ i, bulk (y i)) * (2/‖q‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h0 hh
          (mul_nonneg (by positivity) (hd _).le) (mul_nonneg hC.le (hb _).le)) (by positivity)
      _ = _ := by unfold y; ring

/- Use the symmetry of the majorant to retain the factorial in this step. -/
set_option maxHeartbeats 800000 in
lemma ordered_int {n : ℕ} (F : Sites n → ℂ) (hm : Measurable F)
    (hs : ∀ x, ¬StrictMono x → F x = 0) {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ x, ‖F x‖ ≤ a * ∏ i, bulk (x i)) :
    Integrable F (sitesVol n) ∧
    (∫ x, ‖F x‖ ∂sitesVol n) ≤ a / n.factorial := by
  have hi : Integrable F (sitesVol n) := by
    rw [← integrable_norm_iff hm.aestronglyMeasurable]
    exact (dominate (fun _ => bulk) (fun _ => bulk_mass) ha hm.norm
      (by intro x; simpa using hb x)).1
  refine ⟨hi,?_⟩
  let G := fun p : Equiv.Perm (Fin n) => fun x : Sites n => ‖F (x ∘ p)‖
  have gi (p) : Integrable (G p) (sitesVol n) := (int_perm p hi).norm
  have gm (p) : Measurable (G p) := (hm.comp (measurable_pi_lambda _ fun i =>
    measurable_pi_apply (p i))).norm
  have he (p) : (∫ x, G p x ∂sitesVol n) = ∫ x, ‖F x‖ ∂sitesVol n := by
    have hp := measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure ℝ)) p.symm
    apply Eq.trans _ (hp.integral_comp' (fun y => ‖F y‖))
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    apply congrArg norm
    apply congrArg F
    funext i
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin n => ℝ) p.symm x (p i)).symm
  have hub (x : Sites n) : ‖∑ p, G p x‖ ≤ a * ∏ i, bulk (x i) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    by_cases hh : ∃ p : Equiv.Perm (Fin n), StrictMono (x ∘ p)
    · obtain ⟨e,he⟩ := hh
      rw [Finset.sum_eq_single e]
      · apply (hb (x ∘ e)).trans
        rw [← Equiv.prod_comp e (fun i => bulk (x i))]
        exact le_rfl
      · intro p _ hp
        exact norm_eq_zero.mpr (hs _ fun h => hp (site_unique x e p he h))
      · simp
    · push Not at hh
      simp only [fun p => hs _ (hh p), norm_zero, Finset.sum_const_zero]
      exact mul_nonneg ha (Finset.prod_nonneg (fun i _ => bulk_mass.2.1 _))
  have h := (dominate (fun _ => bulk) (fun _ => bulk_mass) ha
    (Finset.measurable_sum _ fun p _ => gm p) hub).2
  rw [integral_finsetSum _ (fun p _ => gi p),Real.norm_eq_abs] at h
  simp_rw [he] at h
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at h
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (le_abs_self _).trans h

set_option maxHeartbeats 800000 in
lemma chain_meas (q : ℂ) (n : ℕ) :
    Measurable (fun x : Sites (n+1) => chain q x) := by
  induction n with
  | zero => simp only [chain]; exact measurable_const
  | succ n ih =>
    simp only [chain]
    apply Measurable.mul
    · unfold gap
      fun_prop
    · exact ih.comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.succ)

set_option maxHeartbeats 800000 in
lemma ordered_meas {u : Pot} (hu : Ball u) (q : ℂ) (n : ℕ) : Measurable (ordered u q n) := by
  apply Measurable.ite _ ((Finset.measurable_prod _ fun i _ =>
    hu.1.comp (measurable_pi_apply i)).mul (chain_meas q n)) measurable_const
  simp only [StrictMono, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
    fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

set_option maxHeartbeats 800000 in
lemma ordered_growth {u : Pot} (hu : Ball u) (q : ℂ) (_hq : q ≠ 0) :
    (∀ n, Integrable (ordered u q n) (sitesVol (n+1))) ∧
      Summable (alpha u q) := by
  obtain ⟨C,hC,hb⟩ := site_bound hu (norm_nonneg q)
  let r := C*(2/‖q‖)
  have hr : 0 ≤ r := by unfold r; positivity
  have h (n : ℕ) := ordered_int (ordered u q n) (ordered_meas hu q n)
    (fun x hx => if_neg hx) (by positivity : 0 ≤ C*r^n)
    (by
      intro x
      by_cases hx : StrictMono x
      · rw [ordered,if_pos hx]
        exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))).trans
          (chain_bound hC hb x)
      · rw [ordered,if_neg hx,norm_zero]
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => bulk_mass.2.1 _))
  refine ⟨fun n => (h n).1, ?_⟩
  apply ((Real.summable_pow_div_factorial r).mul_left C).of_norm_bounded
  intro n
  apply (norm_integral_le_integral_norm _).trans ((h n).2.trans _)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))

set_option maxHeartbeats 800000 in
lemma fredholm {u : Pot} (hu : Ball u) (k : ℂ) (hk : k ≠ 0) :
    scatteringDet u k = aa u (Q k) := by
  obtain ⟨hi,hs⟩ := ordered_growth hu (Q k) (Q_ne hk)
  let b := fun n : ℕ =>
    (1 / (n.factorial : ℂ)) * (∫ x, fred u k n x ∂sitesVol n)
  have he (n : ℕ) : b (n+1) = (-1 / Q k) * alpha u (Q k) n := by
    dsimp only [b]
    simp_rw [fred_sum u k hk]
    rw [integral_finsetSum _ (fun p _ => (int_perm p (hi n)).const_mul _)]
    simp_rw [integral_const_mul, integral_perm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    unfold alpha
    rw [← mul_assoc, one_div, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos (n+1)).ne'), one_mul]
  change (∑' n, b n) = _
  rw [tsum_eq_zero_add' (by simp_rw [he]; exact hs.mul_left _), show b 0 = 1 from fred_empty u k]
  simp_rw [he, hs.tsum_mul_left, aa]
  ring

set_option maxHeartbeats 800000 in
lemma local_bound {u : Pot} (hu : Ball u) (k : ℂ) (hk : k ≠ 0) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝 k, ‖scatteringDet u z‖ ≤ M := by
  let b := ‖Q k‖ / 2
  have hb : 0 < b := half_pos (norm_pos_iff.mpr (Q_ne hk))
  obtain ⟨C,hC,h⟩ := site_bound hu (show 0 ≤ ‖Q k‖ + 1 by positivity)
  let r := C*(2/b)
  have hr : 0 ≤ r := by unfold r; positivity
  have hs := (Real.summable_pow_div_factorial r).mul_left C
  refine ⟨1 + (∑' n, C * (r^n/n.factorial)) / b, ?_⟩
  have hc : ContinuousAt (fun z => ‖Q z‖) k := by unfold Q; fun_prop
  have hb' : b < ‖Q k‖ := half_lt_self (norm_pos_iff.mpr (Q_ne hk))
  filter_upwards [hc.eventually (lt_mem_nhds hb'), hc.eventually (gt_mem_nhds
    (show ‖Q k‖ < ‖Q k‖ + 1 by linarith))] with z hz hl
  have hn : z ≠ 0 := by intro he; simp [he,Q] at hz; linarith
  have h' (t : ℝ) : ‖u t‖ * (dampSite ‖Q z‖ t)^2 ≤ C * bulk t := by
    apply le_trans _ (h t)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl.le (abs_nonneg _))
  have he (n : ℕ) : ‖alpha u (Q z) n‖ ≤ C * (r^n/n.factorial) := by
    have ha := ordered_int (ordered u (Q z) n) (ordered_meas hu (Q z) n)
      (fun x hx => if_neg hx) (by positivity : 0 ≤ C*r^n)
      (by
        intro x
        by_cases hx : StrictMono x
        · rw [ordered,if_pos hx]
          apply le_trans _ (show C*(C*(2/‖Q z‖))^n * (∏ i, bulk (x i)) ≤ _ from
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by norm_num) hb hz.le) hC.le) n)
              hC.le) (Finset.prod_nonneg fun i _ => bulk_mass.2.1 _))
          apply le_trans _ (chain_bound hC h' x)
          exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
        · rw [ordered,if_neg hx,norm_zero]
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => bulk_mass.2.1 _))
    apply (norm_integral_le_integral_norm _).trans (ha.2.trans _)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  have hs' := (hs.of_norm_bounded he).norm
  rw [fredholm hu z hn,aa]
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_div]
  exact add_le_add le_rfl ((div_le_div_of_nonneg_right
    ((norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum he hs)) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (tsum_nonneg fun _ => by positivity) hb hz.le))

/- Identification of the second ordered series as the transform of u + K u. -/
set_option maxHeartbeats 800000 in
lemma bulk_int : Integrable bulk := by
  refine ⟨bulk_mass.1.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall bulk_mass.2.1)).mpr ?_⟩
  exact bulk_mass.2.2.trans_lt (by simp)

set_option maxHeartbeats 800000 in
def wave (q : ℂ) (t : ℝ) := Complex.exp (q*t)
set_option maxHeartbeats 800000 in
lemma wave_meas (q : ℂ) : Measurable (wave q) := by unfold wave; fun_prop
set_option maxHeartbeats 800000 in
lemma wave_le (q : ℂ) (t : ℝ) : ‖wave q t‖ ≤ dampSite ‖q‖ t := by
  rw [wave, Complex.norm_exp, dampSite, Real.exp_le_exp]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]

set_option maxHeartbeats 800000 in
lemma wave_W (q : ℂ) : ∃ C : ℝ, 0 < C ∧ ∀ t, ‖wave q t‖ * (W t)⁻¹ ≤ C * bulk t := by
  let v : Pot := fun t => ↑((1/8 : ℝ) / W t)
  have hv : Ball v := by
    refine ⟨Complex.measurable_ofReal.comp (measurable_const.div Wmeas),fun t => ?_⟩
    have hw := Wpos t
    simp only [v, Complex.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/8/W t)]
    rw [div_mul_cancel₀ _ hw.ne']
  obtain ⟨C,hC,h⟩ := site_bound hv (norm_nonneg q)
  refine ⟨8*C,by positivity,fun t => ?_⟩
  have hd := (wave_le q t).trans (le_self_pow₀ (Real.one_le_exp (by positivity)) (by decide : 2 ≠ 0))
  have hw := Wpos t
  have he := h t
  rw [show v t = ↑((1/8:ℝ)/W t) by rfl, Complex.norm_of_nonneg (by positivity),
    div_eq_mul_inv (1/8:ℝ)] at he
  exact (mul_le_mul_of_nonneg_right hd (inv_pos.mpr hw).le).trans (by linarith)

set_option maxHeartbeats 800000 in
def Fker (u : Pot) (q : ℂ) (n : ℕ) (t : ℝ) (x : Sites (n+2)) :=
  wave q t * ((D n t x : ℂ) * ∏ i, u (x i))

set_option maxHeartbeats 800000 in
lemma F_int {u : Pot} (hu : Ball u) (q : ℂ) (n) (t) :
    Integrable (Fker u q n t) (sitesVol (n+2)) :=
  (L_int hu n t).const_mul _

set_option maxHeartbeats 800000 in
lemma F_norm {u : Pot} (hu : Ball u) (q : ℂ) (n) (t) :
    (∫ x, ‖Fker u q n t x‖ ∂sitesVol (n+2)) ≤
      (1/8)^(n+2) * (‖wave q t‖ * (W t)⁻¹) := by
  have hi := (mass_bound n t).1.const_mul ((1/8:ℝ)^(n+2) * ‖wave q t‖)
  apply (integral_mono ((F_int hu q n t).norm) hi ?_).trans
  · rw [integral_const_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [one_div] using (le_div_iff₀ (Wpos t)).mpr (mass_bound n t).2
  intro x
  have he := prod_est x hu.2 Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at he
  simp only [Fker,norm_mul,Complex.norm_real,Real.norm_eq_abs,mass]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    (norm_nonneg _)).trans
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
def seg (a b : ℝ) (t : ℝ) : ℝ := if t ∈ Set.Icc a b then 1 else 0

set_option maxHeartbeats 800000 in
lemma seg_m (a b) : Measurable (seg a b) :=
  Measurable.ite measurableSet_Icc measurable_const measurable_const

set_option maxHeartbeats 800000 in
lemma seg_int (a b) : Integrable (seg a b) := by
  refine ⟨(seg_m a b).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun t => show 0 ≤ seg a b t by unfold seg; split <;> simp)).mpr ?_⟩
  rw [show (fun t => ENNReal.ofReal (seg a b t)) =
      (Set.Icc a b).indicator (fun _ => (1:ENNReal)) by
        funext t; by_cases h : t ∈ Set.Icc a b <;> simp [seg,h],
    lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,one_mul]
  exact ENNReal.ofReal_lt_top

set_option maxHeartbeats 800000 in
lemma wave_seg {t a b : ℝ} (q : ℂ) (h : t ∈ Set.Icc a b) :
    ‖wave q t‖ ≤ Real.exp (‖q‖ * (|a|+|b|)) := by
  apply (wave_le _ _).trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b, h.1,h.2]

set_option maxHeartbeats 800000 in
lemma D_int {n : ℕ} (q : ℂ) (x : Sites (n+2)) :
    Integrable (fun t => wave q t * (D n t x : ℂ)) := by
  let a := x 0
  let b := x (Fin.last _)
  have hm : Measurable (fun t => wave q t * (D n t x : ℂ)) :=
    (wave_meas _).mul (Complex.measurable_ofReal.comp
      ((D_meas n).comp (measurable_id.prodMk measurable_const)))
  apply ((seg_int a b).const_mul (Real.exp (‖q‖*(|a|+|b|)) * Real.exp (b-a))).mono'
    hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases ht : t ∈ Set.Icc a b
  · rw [seg,if_pos ht,mul_one]
    exact mul_le_mul (wave_seg q ht) ((D_ray x t).1.trans
      (Real.exp_le_exp.mpr (sub_le_sub ht.2 (le_refl _)))) (abs_nonneg _) (Real.exp_pos _).le
  · have he : D n t x = 0 := Classical.byContradiction fun h => ht ((D_ray x t).2.2 h)
    simp only [he,seg,if_neg ht,abs_zero,mul_zero,le_refl]

set_option maxHeartbeats 800000 in
lemma prod_iter {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite μ] [SFinite ν] (f : X → Y → ℂ)
    (hm : Measurable (Function.uncurry f)) (hi : Integrable (Function.uncurry f) (μ.prod ν))
    (hj : ∀ x, Integrable (f x) ν) :
    (∫ z, f z.1 z.2 ∂μ.prod ν) = ∫ x, ∫ y, f x y ∂ν ∂μ := by
  have ht : (∫⁻ x, ∫⁻ y, ENNReal.ofReal ‖f x y‖ ∂ν ∂μ) < ⊤ := by
    erw [← lintegral_prod _ (hm.norm.ennreal_ofReal.aemeasurable)]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => norm_nonneg _)).mp
      hi.norm.hasFiniteIntegral
  have ho := (iter_int f hm hj ht).1
  have aux (T : ℂ →L[ℝ] ℝ) (hT : ∀ z, |T z| ≤ ‖z‖) :
      T (∫ z, f z.1 z.2 ∂μ.prod ν) = T (∫ x, ∫ y, f x y ∂ν ∂μ) := by
    let g := fun x y => T (f x y)
    have hmg : Measurable (Function.uncurry g) := T.continuous.measurable.comp hm
    have hi' (x) : Integrable (g x) ν := T.integrable_comp (hj x)
    have ha := iter_real g hmg hi' (μ := μ) (by
      exact lt_of_le_of_lt (lintegral_mono (fun x => lintegral_mono (fun y =>
        ENNReal.ofReal_le_ofReal (hT (f x y))))) ht)
    change T (∫ z, Function.uncurry f z ∂μ.prod ν) = _
    rw [← coord_int T hi, ← coord_int T ho]
    simp_rw [← (fun x => coord_int T (hj x))]
    apply Eq.trans _ ha.symm
    erw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (T.integrable_comp hi),
      lintegral_prod _ hmg.ennreal_ofReal.aemeasurable,
      lintegral_prod _ hmg.neg.ennreal_ofReal.aemeasurable]
    rfl
  exact Complex.ext (aux Complex.reCLM Complex.abs_re_le_norm)
    (aux Complex.imCLM Complex.abs_im_le_norm)

set_option maxHeartbeats 800000 in
lemma split_first {n} (f : Sites (n+1) → ℂ) (hm : Measurable f)
    (hi : Integrable f (sitesVol (n+1)))
    (hj : ∀ t : ℝ, Integrable (fun x : Sites n => f (Fin.cons t x)) (sitesVol n)) :
    (∫ x, f x ∂sitesVol (n+1)) = ∫ t, ∫ x : Sites n, f (Fin.cons t x) ∂sitesVol n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : MeasurePreserving e (sitesVol (n+1)) ((volume : Measure ℝ).prod (sitesVol n)) :=
    measurePreserving_piFinSuccAbove _ 0
  have hx (z : ℝ × Sites n) : e.symm z = Fin.cons z.1 z.2 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  rw [← he.symm.integral_comp' f]
  have hi' := he.symm.integrable_comp_of_integrable hi
  have hm' := hm.comp e.symm.measurable
  apply Eq.trans (prod_iter (fun t x => f (e.symm (t,x))) hm' hi' ?_) _
  · simpa only [hx] using hj
  · simp_rw [hx]

set_option maxHeartbeats 800000 in
lemma int_pi {n} (f : Fin n → Pot) (hm : ∀ i, Measurable (f i)) (hi : ∀ i, Integrable (f i)) :
    Integrable (fun x => ∏ i, f i (x i)) (sitesVol n) := by
  have ha : Measurable (fun x : Sites n => ∏ i, f i (x i)) :=
    Finset.measurable_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)
  rw [← integrable_norm_iff ha.aestronglyMeasurable]
  simp_rw [norm_prod]
  constructor
  · exact (Finset.measurable_prod _ fun i _ => (hm i).norm.comp
      (measurable_pi_apply i)).aestronglyMeasurable
  · apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      Finset.prod_nonneg fun i _ => norm_nonneg (f i (x i)))).mpr
    rw [pi_mass (fun i t => ‖f i t‖) (fun i => (hm i).norm) (fun _ _ => norm_nonneg _)]
    apply ENNReal.prod_lt_top
    intro i _
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => norm_nonneg _)).mp
      (hi i).norm.hasFiniteIntegral

set_option maxHeartbeats 800000 in
lemma pi_integral {n} (f : Fin n → Pot) (hm : ∀ i, Measurable (f i)) (hi : ∀ i, Integrable (f i)) :
    (∫ x, ∏ i, f i (x i) ∂sitesVol n) = ∏ i, ∫ t, f i t := by
  induction n with
  | zero => simp [Measure.real,sitesVol]
  | succ n ih =>
    rw [split_first (fun x : Sites (n+1) => ∏ i, f i (x i)) (Finset.measurable_prod _ fun i _ => (hm i).comp (measurable_pi_apply i))
      (int_pi f hm hi) ?_, Fin.prod_univ_succ]
    · simp_rw [Fin.prod_univ_succ (n := n),Fin.cons_zero,Fin.cons_succ, integral_const_mul,
        ih (fun i => f i.succ) (fun i => hm _) (fun i => hi _), integral_mul_const]
    · intro t
      simp_rw [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
      exact (int_pi (fun i : Fin n => f i.succ) (fun i => hm _) (fun i => hi _)).const_mul _

set_option maxHeartbeats 800000 in
def band (q : ℂ) (d : ℝ) : Pot := fun t => wave q t * (seg 0 d t : ℂ)
set_option maxHeartbeats 800000 in
def J (q : ℂ) (d : ℝ) := ∫ t, band q d t

set_option maxHeartbeats 800000 in
lemma band_m (q d) : Measurable (band q d) :=
  (wave_meas q).mul (Complex.measurable_ofReal.comp (seg_m 0 d))

set_option maxHeartbeats 800000 in
lemma band_i (q d) : Integrable (band q d) := by
  apply ((seg_int 0 d).const_mul (Real.exp (‖q‖*(|(0:ℝ)|+|d|)))).mono'
    (band_m q d).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  by_cases ht : t ∈ Set.Icc 0 d
  · simpa only [band,seg,if_pos ht,Complex.ofReal_one,mul_one] using wave_seg q ht
  · simp only [band,seg,if_neg ht,Complex.ofReal_zero,mul_zero,norm_zero,le_refl]

set_option maxHeartbeats 800000 in
lemma wave_add (q : ℂ) (a b : ℝ) : wave q (a+b) = wave q a * wave q b := by
  simp [wave, mul_add, Complex.exp_add]

/- Translation and a small-interval limit evaluate the integral over one gap. -/
set_option maxHeartbeats 800000 in
lemma J_add (q : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    J q (a+b) = J q a + wave q a * J q b := by
  have hp := measurePreserving_sub_right (volume : Measure ℝ) a
  have hi := hp.integrable_comp_of_integrable (band_i q b)
  have he := hp.integral_comp (MeasurableEquiv.subRight a).measurableEmbedding (band q b)
  unfold J
  erw [← he, ← integral_const_mul, ← integral_add (band_i q a) (hi.const_mul _)]
  apply integral_congr_ae
  have hn : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff]
  filter_upwards [hn] with t ht
  change band q (a+b) t = band q a t + wave q a * band q b (t-a)
  have hw : wave q a * wave q (t-a) = wave q t := by rw [← wave_add]; congr 1; ring
  simp only [band, ← mul_assoc,hw,seg, Set.mem_Icc]
  split_ifs <;> simp <;> exfalso <;> grind

/- Translate two adjacent intervals in either order. Sending the length of
one of them to zero identifies J without a calculus import. -/
set_option maxHeartbeats 800000 in
lemma J_zero_limit (q : ℂ) : Tendsto (fun h : ℝ => J q h / h) (𝓝[>] 0) (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,he⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (wave q) (0:ℝ) by unfold wave; fun_prop) (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hr)] with h hh hh'
  change 0 < h at hh
  have hi : (∫ t, (seg 0 h t : ℂ)) = h := by
    rw [show (fun t => (seg 0 h t : ℂ)) = (Set.Icc 0 h).indicator (fun _ => (1:ℂ)) by
      funext t; by_cases ht : t ∈ Set.Icc 0 h <;> simp [seg,ht],
      ind_eval measurableSet_Icc (by simp [Real.volume_Icc])]
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hh.le, Complex.real_smul]
  have hir : (∫ t, seg 0 h t) = h := by
    rw [show seg 0 h = (Set.Icc 0 h).indicator (fun _ => (1:ℝ)) by
      funext t; by_cases ht : t ∈ Set.Icc 0 h <;> simp [seg,ht],
      ind_eval measurableSet_Icc (by simp [Real.volume_Icc])]
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hh.le]
  have hc : Integrable (fun t => (seg 0 h t : ℂ)) := by
    apply (seg_int 0 h).mono'
      (Complex.measurable_ofReal.comp (seg_m 0 h)).aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      change ‖(seg 0 h t : ℂ)‖ ≤ seg 0 h t
      unfold seg; split <;> simp
  rw [dist_eq_norm,div_sub_one (by exact_mod_cast hh.ne'), norm_div,Complex.norm_of_nonneg hh.le,
    div_lt_iff₀ hh]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right (half_lt_self hε) hh)
  unfold J
  rw [← hi, ← integral_sub (band_i q h) hc]
  apply (norm_integral_le_of_norm_le ((seg_int 0 h).const_mul (ε/2)) ?_).trans
  · rw [integral_const_mul, hir]
  apply Eventually.of_forall
  intro t
  by_cases ht : t ∈ Set.Icc 0 h
  · have ht' : dist t 0 < r := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hh'
    have hw : wave q 0 = 1 := by simp [wave]
    simpa only [band,seg,if_pos ht,Complex.ofReal_one,mul_one,dist_eq_norm,hw] using (he ht').le
  · simp only [band,seg,if_neg ht,Complex.ofReal_zero,mul_zero,sub_self,norm_zero,le_refl]

set_option maxHeartbeats 800000 in
lemma wave_zero_limit (q : ℂ) :
    Tendsto (fun h : ℝ => (wave q h-1) / h) (𝓝[>] 0) (𝓝 q) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun h : ℝ => ‖q * (h : ℂ)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((show Continuous (fun h : ℝ => ‖q * (h : ℂ)‖) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hu : Tendsto (fun h : ℝ => ‖q‖^2*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun h : ℝ => ‖q‖^2*h) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one)] with h hh hq
  change 0 < h at hh
  have hh' : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [div_sub' hh', mul_comm (h:ℂ) q,norm_div,Complex.norm_of_nonneg hh.le,div_le_iff₀ hh]
  have he := Complex.exp_bound_sq 0 (q*h) hq.le
  simp only [zero_add,Complex.exp_zero,smul_eq_mul,mul_one,norm_one,one_mul,norm_mul,
    Complex.norm_of_nonneg hh.le] at he
  simpa only [wave,mul_pow,pow_two,mul_assoc,mul_comm,mul_left_comm] using he

set_option maxHeartbeats 800000 in
lemma J_gap {q : ℂ} (hq : q ≠ 0) {d : ℝ} (hd : 0 ≤ d) : J q d = gap q d := by
  have ht := (wave_zero_limit q).mul_const (J q d)
  have he : (fun h : ℝ => (wave q h-1) / h * J q d) =ᶠ[𝓝[>] 0]
      (fun h : ℝ => (J q h / h) * (wave q d-1)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    have hb := J_add q hh.le hd
    rw [add_comm, J_add q hd hh.le] at hb
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    linear_combination -hb
  have hr := tendsto_nhds_unique (ht.congr' he) ((J_zero_limit q).mul_const _)
  rw [one_mul] at hr
  exact (eq_div_iff hq).mpr (by rw [mul_comm]; exact hr)

set_option maxHeartbeats 800000 in
def lastGap {n} (x : Sites (n+2)) := x (Fin.last _) - x (Fin.last n).castSucc
set_option maxHeartbeats 800000 in
def offset {n} (x : Sites (n+2)) (s : Sites n) := x 0 + ∑ i, s i
set_option maxHeartbeats 800000 in
def inBox {n} (x : Sites (n+2)) (t : ℝ) (s : Sites n) :=
  (∀ i, s i ∈ Set.Icc 0 (gapVec x i)) ∧ t-x 0-∑ i, s i ∈ Set.Icc 0 (lastGap x)

set_option maxHeartbeats 800000 in
def slice {n} (x : Sites (n+2)) (q : ℂ) (s : Sites n) :=
  wave q (x 0) * ∏ i, band q (gapVec x i) (s i)

set_option maxHeartbeats 800000 in
def conv {n} (x : Sites (n+2)) (q : ℂ) (s : Sites n) (t : ℝ) :=
  slice x q s * band q (lastGap x) (t - offset x s)

set_option maxHeartbeats 800000 in
lemma slice_i {n} (x : Sites (n+2)) (q : ℂ) : Integrable (slice x q) (sitesVol n) :=
  (int_pi (fun i => band q (gapVec x i)) (fun _ => band_m _ _) (fun _ => band_i _ _)).const_mul _

set_option maxHeartbeats 800000 in
lemma conv_m {n} (x : Sites (n+2)) (q : ℂ) :
    Measurable (Function.uncurry (conv x q)) := by
  have hs : Measurable (slice x q) :=
    measurable_const.mul (Finset.measurable_prod _ fun i _ =>
      (band_m q (gapVec x i)).comp (measurable_pi_apply i))
  have ho : Measurable (offset x) := by unfold offset; fun_prop
  exact (hs.comp measurable_fst).mul
    ((band_m _ _).comp (measurable_snd.sub (ho.comp measurable_fst)))

open scoped Classical in
set_option maxHeartbeats 800000 in
lemma conv_eq {n} (x : Sites (n+2)) (q : ℂ) (s : Sites n) (t : ℝ) :
    conv x q s t = wave q t * ((if inBox x t s then (1:ℝ) else 0) : ℝ) := by
  have he : t-offset x s = t-x 0-∑ i,s i := by unfold offset; ring
  by_cases hi : ∀ i, s i ∈ Set.Icc 0 (gapVec x i)
  · have hb (i) : band q (gapVec x i) (s i) = wave q (s i) := by
      simp only [band,seg,if_pos (hi i),Complex.ofReal_one,mul_one]
    have hsum : ∏ i, wave q (s i) = wave q (∑ i, s i) := by
      simp [wave,Finset.mul_sum,Complex.exp_sum]
    rw [conv,slice]
    simp_rw [hb,hsum,← wave_add]
    have hof : wave q (x 0 + ∑ i, s i) * wave q (t-offset x s) = wave q t := by
      rw [← wave_add]; unfold offset; congr 1; ring
    rw [band, ← mul_assoc, hof, he]
    simp [seg,inBox,hi]
  · have hz : ∏ i, band q (gapVec x i) (s i) = 0 := by
      push Not at hi
      obtain ⟨i,h⟩ := hi
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [band,seg,if_neg h,Complex.ofReal_zero,mul_zero]
    simp only [conv,slice,hz,mul_zero,zero_mul,if_neg (show ¬inBox x t s from fun h => hi h.1),
      Complex.ofReal_zero]

set_option maxHeartbeats 800000 in
lemma conv_i {n} (x : Sites (n+2)) (q : ℂ) (t : ℝ) :
    Integrable (fun s => conv x q s t) (sitesVol n) := by
  let c := Real.exp (‖q‖ * (|(0:ℝ)| + |lastGap x|))
  have hb (r) : ‖band q (lastGap x) r‖ ≤ c := by
    by_cases hr : r ∈ Set.Icc (0:ℝ) (lastGap x)
    · simpa only [band,seg,if_pos hr,Complex.ofReal_one,mul_one] using wave_seg q hr
    · simp only [band,seg,if_neg hr,Complex.ofReal_zero,mul_zero,norm_zero]
      exact (Real.exp_pos _).le
  apply ((slice_i x q).norm.mul_const c).mono'
    (((conv_m x q).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact Eventually.of_forall fun s => by
    change ‖slice x q s * band q (lastGap x) (t-offset x s)‖ ≤ ‖slice x q s‖ * c
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

set_option maxHeartbeats 800000 in
lemma coe_int {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hi : Integrable (fun x => (f x : ℂ)) μ) :
    (∫ x, (f x : ℂ) ∂μ) = ↑(∫ x, f x ∂μ) := by
  have h := coord_int Complex.reCLM hi
  have h' := coord_int Complex.imCLM hi
  apply Complex.ext
  · simpa using h.symm
  · simpa using h'.symm

open scoped Classical in
set_option maxHeartbeats 800000 in
lemma conv_D {n} (x : Sites (n+2)) (hx : StrictMono x) (q : ℂ) (t) :
    (∫ s, conv x q s t ∂sitesVol n) = wave q t * (D n t x : ℂ) := by
  have hi := conv_i x q t
  simp_rw [conv_eq] at hi ⊢
  rw [integral_const_mul, D, if_pos hx]
  congr 1
  let f := fun s => if inBox x t s then (1:ℝ) else 0
  have hh : Integrable (fun s => (f s : ℂ)) (sitesVol n) := by
    apply (hi.const_mul (wave q t)⁻¹).congr
    exact Eventually.of_forall fun s => inv_mul_cancel_left₀ (Complex.exp_ne_zero _) _
  apply (coe_int hh).trans
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  by_cases h : inBox x t s
  · exact Eq.trans (if_pos h) (Eq.symm (if_pos (show (∀ i, s i ∈ Set.Icc 0 (x i.castSucc.succ -
      x i.castSucc.castSucc)) ∧ t - x 0 - ∑ i,s i ∈ Set.Icc 0 (x (Fin.last _) -
        x (Fin.last n).castSucc) from h)))
  · exact Eq.trans (if_neg h) (Eq.symm (if_neg (show ¬((∀ i, s i ∈ Set.Icc 0 (x i.castSucc.succ -
      x i.castSucc.castSucc)) ∧ t - x 0 - ∑ i,s i ∈ Set.Icc 0 (x (Fin.last _) -
        x (Fin.last n).castSucc)) from h)))

set_option maxHeartbeats 800000 in
lemma chain_prod (q : ℂ) {n} (x : Sites (n+2)) :
    chain q x = (∏ i, gap q (gapVec x i)) * gap q (lastGap x) := by
  induction n with
  | zero => simp [chain,lastGap]
  | succ n ih =>
    rw [chain, ih, Fin.prod_univ_succ, mul_assoc]
    rfl

set_option maxHeartbeats 800000 in
lemma D_transform {n : ℕ} (q : ℂ) (hq : q ≠ 0) (x : Sites (n+2)) (hx : StrictMono x) :
    (∫ t, wave q t * (D n t x : ℂ)) = wave q (x 0) * chain q x := by
  have hi (s) : Integrable (conv x q s) :=
    ((measurePreserving_sub_right volume (offset x s)).integrable_comp_of_integrable
      (band_i q (lastGap x))).const_mul _
  have hnorm (s) : (∫ t, ‖conv x q s t‖) =
      ‖slice x q s‖ * ∫ r, ‖band q (lastGap x) r‖ := by
    simp_rw [conv,norm_mul,integral_const_mul]
    rw [(measurePreserving_sub_right volume (offset x s)).integral_comp
      (MeasurableEquiv.subRight (offset x s)).measurableEmbedding (fun r => ‖band q (lastGap x) r‖)]
  have ht : Integrable (fun s => ∫ t, ‖conv x q s t‖) (sitesVol n) := by
    simp_rw [hnorm]
    exact (slice_i x q).norm.mul_const _
  have ht' (s) : (∫ t, conv x q s t) = slice x q s * J q (lastGap x) := by
    simp_rw [conv,integral_const_mul]
    rw [(measurePreserving_sub_right volume (offset x s)).integral_comp
      (MeasurableEquiv.subRight (offset x s)).measurableEmbedding (band q (lastGap x))]
    rfl
  have hl : 0 ≤ lastGap x := sub_nonneg.mpr (hx.monotone (Fin.le_last _))
  have hg (i : Fin n) : 0 ≤ gapVec x i := sub_nonneg.mpr (hx.monotone (by change (i.val:ℕ) ≤ i.val+1; omega))
  simp_rw [← conv_D x hx q]
  rw [← iter_swap _ (conv_m x q) hi (conv_i x q) ht]
  simp_rw [ht',integral_mul_const,slice,integral_const_mul]
  rw [pi_integral (fun i => band q (gapVec x i)) (fun i => band_m _ _) (fun i => band_i _ _)]
  change wave q (x 0) * (∏ i, J q (gapVec x i)) * J q (lastGap x) = _
  simp_rw [J_gap hq hl, fun i => J_gap hq (hg i),chain_prod,mul_assoc]

set_option maxHeartbeats 800000 in
lemma L_transform {u : Pot} (hu : Ball u) (q : ℂ) (hq : q ≠ 0) (n) :
    lp (L n u) q = beta u q (n+1) := by
  have hm : Measurable (Function.uncurry (Fker u q n)) :=
    ((wave_meas q).comp measurable_fst).mul (L_function hu n)
  have hj (x) : Integrable (fun t => Fker u q n t x) := by
    simp only [Fker,← mul_assoc]
    exact (D_int q x).mul_const _
  obtain ⟨C,hC,h⟩ := wave_W q
  have ht : Integrable (fun t => ∫ x, ‖Fker u q n t x‖ ∂sitesVol (n+2)) := by
    have hm' := param_real (f := fun t x => ‖Fker u q n t x‖) hm.norm
      (fun t => (F_int hu q n t).norm)
    apply ((bulk_int.const_mul C).const_mul ((1/8:ℝ)^(n+2))).mono' hm'.aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (F_norm hu q n t).trans (mul_le_mul_of_nonneg_left (h t) (by positivity))
  have he := iter_swap _ hm (F_int hu q n) hj ht
  apply Eq.trans _ (he.trans _)
  · apply integral_congr_ae
    exact Eventually.of_forall fun t => (integral_const_mul (wave q t)
      (fun x : Sites (n+2) => (D n t x : ℂ)* ∏ i, u (x i))).symm
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    simp only [Fker,← mul_assoc, integral_mul_const,ordered]
    by_cases hx : StrictMono x
    · rw [if_pos hx,D_transform q hq x hx]; unfold wave; ring
    · simp [hx,D]

set_option maxHeartbeats 800000 in
lemma beta_zero (u : Pot) (q : ℂ) : beta u q 0 = lp u q := by
  have hp := measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))
  apply Eq.trans _ (hp.integral_comp' (fun t => wave q t * u t))
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hx : StrictMono x := fun i j h => False.elim (by omega)
  simp only [ordered, if_pos hx, chain, mul_one]
  rw [Fin.prod_univ_succ]
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  rfl

set_option maxHeartbeats 800000 in
lemma beta_sum {u : Pot} (hu : Ball u) (q : ℂ) (hq : q ≠ 0) :
    (∑' n, beta u q n) = lp (u + K u) q := by
  obtain ⟨C,hC,h⟩ := wave_W q
  let f := fun n t => wave q t * L n u t
  have hm (n) : Measurable (f n) := (wave_meas _).mul (L_meas hu _)
  have hb (n t) : ‖f n t‖ ≤ (1/8)^(n+2) * (C * bulk t) := by
    have he : f n t = ∫ x, Fker u q n t x ∂sitesVol (n+2) :=
      (integral_const_mul (wave q t) (fun x : Sites (n+2) => (D n t x : ℂ)* ∏ i, u (x i))).symm
    rw [he]
    exact (norm_integral_le_integral_norm _).trans ((F_norm hu q n t).trans
      (mul_le_mul_of_nonneg_left (h t) (by positivity)))
  have hi (n) : Integrable (f n) := ((bulk_int.const_mul C).const_mul _).mono'
    (hm n).aestronglyMeasurable (Eventually.of_forall (hb n))
  have hs (t) : Summable (fun n => f n t) := (L_sum hu t).mul_left _
  have ha : Summable (fun n => ∫ t, ‖f n t‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      (((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
        (by norm_num)).summable.mul_right ((1/8)^2)).mul_right (∫ t, C * bulk t))
    intro n
    apply (integral_mono (hi n).norm ((bulk_int.const_mul C).const_mul _) (hb n)).trans
    rw [integral_const_mul _ (fun t => C * bulk t),pow_add]
  have he := integral_series f hm hi hs ha
  have hl : Integrable (fun t => wave q t * u t) := by
    apply (bulk_int.const_mul C).mono' ((wave_meas _).mul hu.1).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    rw [Pi.mul_apply,norm_mul]
    have ht : ‖u t‖ ≤ (W t)⁻¹ := by
      rw [← one_div,le_div_iff₀ (Wpos _)]
      exact (hu.2 t).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans (h t)
  have hk : Integrable (fun t => wave q t * K u t) := by
    have hK : Bnd (K u) (1/8/3) := by
      have hk := K_lip hu zero_ball (by norm_num : (0:ℝ) ≤ 1/8) (by simpa using hu.2)
      simpa only [show K 0 = 0 by funext t; simp [K,L_zero],sub_zero] using hk
    apply (bulk_int.const_mul C).mono'
      ((wave_meas _).mul (Measurable.tsum (L_meas hu))).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    rw [Pi.mul_apply,norm_mul]
    have ht : ‖K u t‖ ≤ (W t)⁻¹ := by
      rw [← one_div,le_div_iff₀ (Wpos _)]
      exact (hK t).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans (h t)
  have heq (n) : beta u q (n+1) = ∫ t, f n t := (L_transform hu q hq n).symm
  have hsum : Summable (fun n => beta u q (n+1)) := by
    simp_rw [heq]
    exact ha.of_norm_bounded (fun _ => norm_integral_le_integral_norm _)
  rw [tsum_eq_zero_add' hsum, beta_zero]
  simp_rw [heq]
  rw [← he]
  change (∫ t, wave q t * u t) + _ = ∫ t, wave q t * (u t + K u t)
  have e (t) : (∑' n, f n t) = wave q t * K u t := (L_sum hu t).tsum_mul_left _
  simp_rw [e, mul_add, integral_add hl hk]

/- Conservation of the two-column determinant by splitting the square into
triangles. The diagonal is negligible in every one-dimensional slice. -/
set_option maxHeartbeats 800000 in
def tailFun (f : Pot) (t : ℝ) := ∫ x, if t < x then f x else 0
set_option maxHeartbeats 800000 in
def triangle (f g : Pot) (x y : ℝ) := if x < y then f x * g y else 0

set_option maxHeartbeats 800000 in
lemma triangle_m {f g : Pot} (hf : Measurable f) (hg : Measurable g) :
    Measurable (Function.uncurry (triangle f g)) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) measurable_const

set_option maxHeartbeats 800000 in
lemma triangle_aux {f g : Pot} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable f) (hj : Integrable g) :
    (∀ x, Integrable (triangle f g x)) ∧
    (∀ y, Integrable (fun x => triangle f g x y)) ∧
    Integrable (fun x => ∫ y, ‖triangle f g x y‖) := by
  have hm := triangle_m hf hg
  have hb (x y) : ‖triangle f g x y‖ ≤ ‖f x‖ * ‖g y‖ := by
    unfold triangle; split
    · rw [norm_mul]
    · rw [norm_zero]; positivity
  have ha (x : ℝ) : Integrable (triangle f g x) :=
    (hj.norm.const_mul _).mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (hb x))
  refine ⟨ha, fun y => (hi.norm.mul_const _).mono'
    (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall (fun x => hb x y)), ?_⟩
  have hm' := param_real (f := fun x y => ‖triangle f g x y‖) hm.norm (fun x => (ha x).norm)
  apply (hi.norm.mul_const (∫ y, ‖g y‖)).mono' hm'.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),← integral_const_mul]
  exact integral_mono (ha x).norm (hj.norm.const_mul _) (hb x)

set_option maxHeartbeats 800000 in
lemma triangle_eval (f g : Pot) (x) :
    (∫ y, triangle f g x y) = f x * tailFun g x := by
  rw [tailFun,← integral_const_mul]
  simp [triangle]

set_option maxHeartbeats 800000 in
lemma tri_int {f g : Pot} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable f) (hj : Integrable g) : Integrable (fun x => f x * tailFun g x) := by
  obtain ⟨ha,_,ht⟩ := triangle_aux hf hg hi hj
  simp_rw [← triangle_eval]
  apply ht.mono' (param_complex _ (triangle_m hf hg) ha).aestronglyMeasurable
  exact Eventually.of_forall fun x => norm_integral_le_integral_norm _

set_option maxHeartbeats 800000 in
lemma tri_prod {f g : Pot} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable f) (hj : Integrable g) :
    (∫ x, f x) * (∫ x, g x) =
      ∫ x, f x * tailFun g x + g x * tailFun f x := by
  obtain ⟨ha,hb,ht⟩ := triangle_aux hf hg hi hj
  obtain ⟨ha',hb',ht'⟩ := triangle_aux hg hf hj hi
  rw [integral_add (tri_int hf hg hi hj) (tri_int hg hf hj hi)]
  simp_rw [← triangle_eval]
  rw [iter_swap _ (triangle_m hg hf) ha' hb' ht', ← integral_mul_const]
  have hz : Integrable (fun x => ∫ y, triangle g f y x) := by
    have he := tri_int hf hg hi hj
    apply ((hi.mul_const (∫ y, g y)).sub he).congr
    apply Eventually.of_forall
    intro x
    rw [Pi.sub_apply,sub_eq_iff_eq_add,← triangle_eval,← integral_const_mul,
      ← integral_add (hb' x) (ha x)]
    apply integral_congr_ae
    have hne : ∀ᵐ y : ℝ, y ≠ x := by simp [ae_iff]
    filter_upwards [hne] with y hy
    rcases hy.lt_or_gt with h|h <;> simp [triangle,h,not_lt_of_ge h.le,mul_comm]
  rw [← integral_add (by simpa only [triangle_eval] using tri_int hf hg hi hj) hz]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [← integral_const_mul, ← integral_add (ha x) (hb' x)]
  apply integral_congr_ae
  have hne : ∀ᵐ y : ℝ, y ≠ x := by simp [ae_iff]
  filter_upwards [hne] with y hy
  rcases hy.lt_or_gt with h|h <;> simp [triangle,h,not_lt_of_ge h.le,mul_comm]

/- The first site is t. The remaining sites carry the cut potential.
The densities R and S integrate to A and B, including for every cut. -/
set_option maxHeartbeats 800000 in
def A (u : Pot) (q : ℂ) := ∑' n, alpha u q n
set_option maxHeartbeats 800000 in
def B (u : Pot) (q : ℂ) := ∑' n, beta u q n
set_option maxHeartbeats 800000 in
def cut (u : Pot) (t : ℝ) : Pot := fun y => if t < y then u y else 0

set_option maxHeartbeats 800000 in
def R (u : Pot) (q : ℂ) : Pot := fun t =>
  u t * (1 - A (cut u t) q / q + wave (-q) t * B (cut u t) q / q)

set_option maxHeartbeats 800000 in
def S (u : Pot) (q : ℂ) : Pot := fun t => wave q t * R u q t

set_option maxHeartbeats 800000 in
structure Rep (u : Pot) (q : ℂ) : Prop where
  mr : Measurable (R u q)
  ms : Measurable (S u q)
  ir : Integrable (R u q)
  isg : Integrable (S u q)
  ar : A u q = ∫ t, R u q t
  bs : B u q = ∫ t, S u q t
  atail : ∀ t, A (cut u t) q = tailFun (R u q) t
  btail : ∀ t, B (cut u t) q = tailFun (S u q) t

set_option maxHeartbeats 800000 in
lemma cancel_point {u : Pot} {q : ℂ} (hp : Rep u q) (hm : Rep u (-q)) (h : q ≠ 0) (x : ℝ) :
    q * (R u (-q) x - R u q x) - (R u q x * tailFun (R u (-q)) x +
      R u (-q) x * tailFun (R u q) x) +
      (S u q x * tailFun (S u (-q)) x + S u (-q) x * tailFun (S u q) x) = 0 := by
  rw [← hp.atail, ← hm.atail, ← hp.btail, ← hm.btail]
  unfold S R
  simp only [neg_neg]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma conservation {u : Pot} {q : ℂ} (hp : Rep u q) (hm : Rep u (-q)) (hq : q ≠ 0) :
    q * (A u (-q) - A u q) - A u q * A u (-q) + B u q * B u (-q) = 0 := by
  rw [hp.ar,hm.ar,hp.bs,hm.bs,tri_prod hp.mr hm.mr hp.ir hm.ir,
    tri_prod hp.ms hm.ms hp.isg hm.isg, ← integral_sub hm.ir hp.ir,← integral_const_mul]
  have hr := (tri_int hp.mr hm.mr hp.ir hm.ir).add (tri_int hm.mr hp.mr hm.ir hp.ir)
  have hs := (tri_int hp.ms hm.ms hp.isg hm.isg).add (tri_int hm.ms hp.ms hm.isg hp.isg)
  erw [← integral_sub ((hm.ir.sub hp.ir).const_mul q) hr,
    ← integral_add (((hm.ir.sub hp.ir).const_mul q).sub hr) hs]
  exact (integral_congr_ae (μ := (volume : Measure ℝ)) (Eventually.of_forall (cancel_point hp hm hq))).trans (integral_zero _ _)

set_option maxHeartbeats 800000 in
lemma cut_ball {u : Pot} (hu : Ball u) (t) : Ball (cut u t) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_id) hu.1 measurable_const,?_⟩
  intro x
  unfold cut
  split
  · exact hu.2 x
  · simp

set_option maxHeartbeats 800000 in
def twist (q : ℂ) (w : Pot) :=
  Measurable w ∧ ∀ t, ‖w t‖ ≤ dampSite ‖q‖ t

set_option maxHeartbeats 800000 in
lemma tw_one (q) : twist q (fun _ => 1) :=
  ⟨measurable_const,fun t => by rw [norm_one]; exact Real.one_le_exp (by positivity)⟩
set_option maxHeartbeats 800000 in
lemma tw_wave (q) : twist q (wave q) := ⟨wave_meas _,wave_le _⟩

set_option maxHeartbeats 800000 in
def rowF (u : Pot) (q : ℂ) (w : Pot) (n : ℕ) (x : Sites (n+1)) :=
  w (x 0) * ordered u q n x
set_option maxHeartbeats 800000 in
def rowI (u : Pot) (q : ℂ) (w : Pot) (n : ℕ) :=
  ∫ x, rowF u q w n x ∂sitesVol (n+1)
set_option maxHeartbeats 800000 in
def rowAt (u : Pot) (q : ℂ) (w : Pot) (n : ℕ) (t : ℝ) :=
  ∫ x : Sites (n+1), rowF u q w (n+1) (Fin.cons t x) ∂sitesVol (n+1)

set_option maxHeartbeats 800000 in
lemma row_meas {u : Pot} {q w} (hu : Ball u) (hw : twist q w) (n) :
    Measurable (rowF u q w n) :=
  (hw.1.comp (measurable_pi_apply 0)).mul (ordered_meas hu _ _)

set_option maxHeartbeats 800000 in
lemma row_bound {u : Pot} {q w} (hu : Ball u) (hw : twist q w) :
    ∃ C r : ℝ, 0 < C ∧ 0 ≤ r ∧ ∀ n (x : Sites (n+1)),
      ‖rowF u q w n x‖ ≤ C * r^n * ∏ i, bulk (x i) := by
  obtain ⟨C,hC,hb⟩ := site_bound hu (norm_nonneg q)
  refine ⟨C,C*(2/‖q‖),hC,by positivity,fun n x => ?_⟩
  by_cases h : StrictMono x
  · rw [rowF,ordered,if_pos h,norm_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (hw.2 _) (norm_nonneg _)).trans (chain_bound hC hb x)
  · simp only [rowF,ordered,if_neg h,mul_zero,norm_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => bulk_mass.2.1 _)

set_option maxHeartbeats 800000 in
lemma rows_int {u : Pot} {q w} (hu : Ball u) (hw : twist q w) (n) :
    Integrable (rowF u q w n) (sitesVol (n+1)) := by
  obtain ⟨C,r,hC,hr,h⟩ := row_bound hu hw
  exact (ordered_int _ (row_meas hu hw n) (fun x hx => by rw [rowF, ordered, if_neg hx,mul_zero])
    (by positivity) (h n)).1

set_option maxHeartbeats 800000 in
lemma row_tail {u : Pot} {q w} (hu : Ball u) (hw : twist q w) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ n t,
      Integrable (fun x : Sites (n+1) => rowF u q w (n+1) (Fin.cons t x)) (sitesVol (n+1)) ∧
      ‖rowAt u q w n t‖ ≤ d n * bulk t := by
  obtain ⟨C,r,hC,hr,h⟩ := row_bound hu hw
  refine ⟨fun n => (C*r)*(r^n / n.factorial),
    (Real.summable_pow_div_factorial r).mul_left _,fun n t => ?_⟩
  have hb := bulk_mass.2.1 t
  let F := fun x : Sites (n+1) => rowF u q w (n+1) (Fin.cons t x)
  have hm : Measurable F := (row_meas hu hw _).comp (by
    apply measurable_pi_lambda
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using (measurable_pi_apply j : Measurable (fun x : Sites (n+1) => x j)))
  have hz (x) (h' : ¬StrictMono x) : F x = 0 := by
    have he : ¬StrictMono (Fin.cons t x : Sites (n+2)) := by
      intro hh
      exact h' fun i j hij => by simpa using hh (Fin.succ_lt_succ_iff.mpr hij)
    unfold F
    rw [rowF,ordered,if_neg he,mul_zero]
  have hh (x : Sites (n+1)) : ‖F x‖ ≤ (C*r^(n+1)*bulk t) * ∏ i, bulk (x i) := by
    apply (h (n+1) (Fin.cons t x)).trans
    rw [Fin.prod_univ_succ,Fin.cons_zero,mul_assoc]
    simp [mul_assoc]
  have he := ordered_int F hm hz (by positivity) hh
  refine ⟨he.1,(norm_integral_le_integral_norm F).trans (he.2.trans ?_)⟩
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ) < n.factorial)
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))).trans
  exact le_of_eq (by rw [pow_succ]; ring)

/- The twist is either one or the exponential at the first site. The fixed-site
integrals have an integrable, summable majorant. -/
set_option maxHeartbeats 800000 in
lemma row_expand {u : Pot} {q w} (hu : Ball u) (hw : twist q w) :
    Summable (rowI u q w) ∧
    Measurable (fun t => w t*u t + ∑' n, rowAt u q w n t) ∧
    Integrable (fun t => w t*u t + ∑' n, rowAt u q w n t) ∧
    (∑' n, rowI u q w n) = ∫ t, w t*u t + ∑' n, rowAt u q w n t := by
  obtain ⟨d,hd,h⟩ := row_tail hu hw
  have hm (n) : Measurable (rowAt u q w n) := by
    apply param_complex (fun t x => rowF u q w (n+1) (Fin.cons t x)) _ (fun t => (h n t).1)
    apply (row_meas hu hw _).comp
    apply measurable_pi_lambda
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (measurable_fst : Measurable (Prod.fst : ℝ × Sites (n+1) → ℝ))
    · simpa [Function.comp_def] using ((measurable_pi_apply j).comp
        (measurable_snd : Measurable (Prod.snd : ℝ × Sites (n+1) → Sites (n+1))))
  have hi (n) : Integrable (rowAt u q w n) := (bulk_int.const_mul (d n)).mono'
    (hm n).aestronglyMeasurable (Eventually.of_forall fun t => (h n t).2)
  have hs (t) := (hd.mul_right (bulk t)).of_norm_bounded (fun n => (h n t).2)
  have ha : Summable (fun n => ∫ t, ‖rowAt u q w n t‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      (hd.mul_right (∫ t, bulk t))
    intro n
    apply (integral_mono (hi n).norm (bulk_int.const_mul (d n)) (fun t => (h n t).2)).trans
    rw [integral_const_mul]
  have hsum := integral_series _ hm hi hs ha
  have h₀ : rowI u q w 0 = ∫ t, w t*u t := by
    have hp := measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))
    apply Eq.trans _ (hp.integral_comp' (fun t => w t*u t))
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    have hx : StrictMono x := fun i j h => False.elim (by omega)
    rw [rowF,ordered, if_pos hx, chain, mul_one,Fin.prod_univ_succ]
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    rfl
  have h₁ (n) : rowI u q w (n+1) = ∫ t, rowAt u q w n t :=
    split_first _ (row_meas hu hw _) (rows_int hu hw _) (fun t => (h n t).1)
  have h₂ : Summable (fun n => rowI u q w (n+1)) := by
    simp_rw [h₁]
    exact ha.of_norm_bounded fun _ => norm_integral_le_integral_norm _
  have ht : Integrable (fun t => ∑' n, rowAt u q w n t) := by
    apply (bulk_int.const_mul (∑' n, d n)).mono' (Measurable.tsum hm).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    rw [← hd.tsum_mul_right]
    exact (norm_tsum_le_tsum_norm (hs t).norm).trans
      ((hs t).norm.tsum_le_tsum (fun n => (h n t).2) (hd.mul_right _))
  have hw0 : Integrable (fun t => w t * u t) := by
    obtain ⟨C,r,hC,hr,hb⟩ := row_bound hu hw
    apply (bulk_int.const_mul C).mono' (hw.1.mul hu.1).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    have he := hb 0 (fun _ => t)
    have hx : StrictMono (fun _ : Fin (0+1) => t) := fun i j h => False.elim (by omega)
    simpa [rowF,ordered,hx,chain,Fin.prod_univ_succ] using he
  refine ⟨(summable_nat_add_iff 1).mp h₂, (hw.1.mul hu.1).add (Measurable.tsum hm),
    hw0.add ht, ?_⟩
  rw [tsum_eq_zero_add' h₂,h₀, integral_add hw0 ht,hsum]
  simp_rw [h₁]

set_option maxHeartbeats 800000 in
lemma cut_order {u : Pot} (q : ℂ) (t : ℝ) {n} (x : Sites (n+1)) :
    ordered u q (n+1) (Fin.cons t x) =
      u t * gap q (x 0 - t) * ordered (cut u t) q n x := by
  have he : StrictMono (Fin.cons t x : Sites (n+2)) ↔ StrictMono x ∧ t < x 0 := by
    constructor
    · intro h
      exact ⟨fun i j hij => by simpa using h (Fin.succ_lt_succ_iff.mpr hij),
        by simpa using h (Fin.succ_pos (0:Fin (n+1)))⟩
    · rintro ⟨hx,ht⟩ i j hij
      revert hij
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
      · simp
      · intro _
        simpa using ht.trans_le (hx.monotone (Fin.zero_le b))
      · simp
      · simpa using (fun h : a < b => hx h)
  by_cases hx : StrictMono x
  · by_cases h : t < x 0
    · have hu (i) : cut u t (x i) = u (x i) :=
        if_pos (h.trans_le (hx.monotone (Fin.zero_le i)))
      rw [ordered, if_pos (he.mpr ⟨hx,h⟩),ordered,if_pos hx,chain,Fin.prod_univ_succ]
      simp only [hu, Fin.cons_zero, Fin.cons_succ, show (1:Fin (n+2)) = Fin.succ 0 by rfl]
      ring
    · have hz : (∏ i, cut u t (x i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ 0) (if_neg h)
      rw [ordered,if_neg (fun e => h (he.mp e).2),ordered,if_pos hx,hz,zero_mul,mul_zero]
  · rw [ordered, if_neg (fun e => hx (he.mp e).1),ordered,if_neg hx,mul_zero]

set_option maxHeartbeats 800000 in
lemma row_formula {u : Pot} {q w} (hu : Ball u) (_hw : twist q w) (t : ℝ) (n : ℕ) :
    rowAt u q w n t = (w t * u t / q) *
      (wave (-q) t * beta (cut u t) q n - alpha (cut u t) q n) := by
  have hcut := cut_ball hu t
  have ha : Integrable (ordered (cut u t) q n) (sitesVol (n+1)) := by
    simpa only [rowF,one_mul] using (show Integrable (fun x => (1:ℂ) * ordered (cut u t) q n x)
      (sitesVol (n+1)) from rows_int hcut (tw_one q) n)
  have hb := rows_int hcut (tw_wave q) n
  change _ = _ * (wave (-q) t * (∫ x, rowF (cut u t) q (wave q) n x ∂sitesVol (n+1)) -
    ∫ x, ordered (cut u t) q n x ∂sitesVol (n+1))
  rw [← integral_const_mul, ← integral_sub (hb.const_mul _) ha, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only [rowF]
  rw [Fin.cons_zero, cut_order, gap, show q * ↑(x 0 - t) = -q*t + q*x 0 by push_cast;ring,
    Complex.exp_add]
  unfold wave
  ring

set_option maxHeartbeats 800000 in
lemma row_R {u : Pot} {q w} (hu : Ball u) (hw : twist q w) (t : ℝ) :
    w t*u t + ∑' n, rowAt u q w n t = w t * R u q t := by
  have hcut := cut_ball hu t
  have ha : Summable (alpha (cut u t) q) := by
    have he := (row_expand hcut (tw_one q)).1
    have hh : rowI (cut u t) q (fun _ => 1) = alpha (cut u t) q := by
      funext n; simp [rowI,rowF,alpha]
    rwa [hh] at he
  have hb : Summable (beta (cut u t) q) := (row_expand hcut (tw_wave q)).1
  simp_rw [row_formula hu hw t]
  rw [((hb.mul_left (wave (-q) t)).sub ha).tsum_mul_left,
    (hb.mul_left (wave (-q) t)).tsum_sub ha, hb.tsum_mul_left]
  unfold R A B
  ring

set_option maxHeartbeats 800000 in
lemma rep_basic {u : Pot} (hu : Ball u) (q : ℂ) :
    Measurable (R u q) ∧ Integrable (R u q) ∧ A u q = ∫ t, R u q t := by
  have he := (row_expand hu (tw_one q)).2
  have hx (t) := row_R hu (tw_one q) t
  simp only [one_mul] at hx
  simp_rw [one_mul, hx] at he
  have hh (n) : rowI u q (fun _ => 1) n = alpha u q n := by simp [rowI,rowF,alpha]
  simp_rw [hh] at he
  exact he

set_option maxHeartbeats 800000 in
lemma rep_wave {u : Pot} (hu : Ball u) (q : ℂ) :
    Measurable (S u q) ∧ Integrable (S u q) ∧ B u q = ∫ t, S u q t := by
  have he := (row_expand hu (tw_wave q)).2
  simp_rw [row_R hu (tw_wave q)] at he
  exact he

set_option maxHeartbeats 800000 in
lemma R_cut (u : Pot) (q : ℂ) (t y : ℝ) :
    R (cut u t) q y = if t < y then R u q y else 0 := by
  by_cases ht : t < y
  · have he : cut (cut u t) y = cut u y := by
      funext z
      by_cases hy : y < z
      · simp [cut,hy,ht.trans hy]
      · simp [cut,hy]
    rw [if_pos ht,R,R,he,show cut u t y = u y from if_pos ht]
  · simp [R,cut,ht]

set_option maxHeartbeats 800000 in
lemma representation {u : Pot} (hu : Ball u) (q : ℂ) (_hq : q ≠ 0) : Rep u q := by
  obtain ⟨mr,ir,ar⟩ := rep_basic hu q
  obtain ⟨ms,isg,bs⟩ := rep_wave hu q
  refine ⟨mr,ms,ir,isg,ar,bs,?_,?_⟩
  · intro t
    rw [(rep_basic (cut_ball hu t) q).2.2]
    simp_rw [R_cut,tailFun]
  · intro t
    rw [(rep_wave (cut_ball hu t) q).2.2,tailFun]
    simp [S,R_cut]

set_option maxHeartbeats 800000 in
lemma transfer_det {u : Pot} (hu : Ball u) (q : ℂ) (hq : q ≠ 0) :
    aa u q * aa u (-q) - bb u q * bb u (-q) = 1 := by
  have h := conservation (representation hu q hq) (representation hu (-q) (neg_ne_zero.mpr hq)) hq
  change (1 - A u q / q) * (1 - A u (-q) / (-q)) - B u q / q * (B u (-q) / (-q)) = 1
  field_simp
  linear_combination h

/- Combination with the specially prescribed data and the decision. -/
set_option maxHeartbeats 800000 in
lemma validity {u : Pot} (hu : Ball u) (he : u + K u = target) : Valid u := by
  constructor
  · exact local_bound hu
  · intro k hk
    have hn := Q_ne hk
    have ht := transfer_det hu (Q k) hn
    rw [bb, bb, beta_sum hu _ hn, beta_sum hu _ (neg_ne_zero.mpr hn), he] at ht
    rw [fredholm hu _ hk, fredholm hu _ (neg_ne_zero.mpr hk),
      show Q (-k) = -Q k by simp [Q], P, ← transform_pair]
    field_simp at ht
    linear_combination -ht

set_option maxHeartbeats 800000 in
lemma counterexample : ∃ u : ℝ → ℂ, AEStronglyMeasurable u volume ∧ SuperExponential u ∧
    Summable (breitWignerTerm u) ∧ ¬ CompactlySupported u := by
  obtain ⟨u,hu,he⟩ := invert
  refine ⟨u, hu.1.aestronglyMeasurable, fast_decay hu,
    summable_of_valid (validity hu he), ?_⟩
  intro h
  apply target_unbounded
  rw [← he]
  exact compact_beta h

set_option maxHeartbeats 800000 in
theorem not_main : ¬ (∀ V : ℝ → ℂ, AEStronglyMeasurable V volume → SuperExponential V →
    (Summable (breitWignerTerm V) ↔ CompactlySupported V)) := by
  intro h
  obtain ⟨u,hm,hs,hw,hc⟩ := counterexample
  exact hc ((h u hm hs).mp hw)

end

end OMA.S_arxiv_2005_13765

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2005_13765.main) :=
  OMA.S_arxiv_2005_13765.not_main
