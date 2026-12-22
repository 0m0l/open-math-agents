import OMAReductions.R_opg_slice_ribbon_problem_0_R1_H2_R2

-- Credit: @longvvy

/-!
Separate a compact set from arcs reaching the unit circle by a finite
Blaschke product. We use extremal interpolation nodes in the pseudohyperbolic
metric. A small interior perturbation then makes the squared norm Morse.
-/

noncomputable section
open Set Metric Filter Function Topology
open scoped ComplexConjugate ContDiff
namespace DiskSeparation

abbrev D := closedBall (0 : ℂ) 1
abbrev U := ball (0 : ℂ) 1
abbrev T := sphere (0 : ℂ) 1

def Witness (A : Set ℂ) (z : ℂ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ f z = 1 ∧ ∀ w ∈ A, ‖f w‖ ≤ 1/2

def Sep (A : Set ℂ) (z : ℂ) := ∃ f, Witness A z f

variable {A B : Set ℂ}

lemma move_sep {b y : ℂ} {r : ℝ} (_hr : 0 < r) (h : ∀ w ∈ A, r ≤ ‖w-b‖)
    (hy : ‖y-b‖ < r/8) (hb : Sep A b) : Sep A y := by
  obtain ⟨f,hf,hfb,ha⟩ := hb
  let g := fun w => f w ^ 2
  have hg : Differentiable ℂ g := hf.pow 2
  let d := dslope g b
  have hd : Differentiable ℂ d := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (univ_mem : (univ : Set ℂ) ∈ 𝓝 b)).mpr
      hg.differentiableOn)
  refine ⟨fun w => 1 + (w-y) * d w, by fun_prop, by simp, ?_⟩
  intro w hw
  have he : (w-b)*d w = g w - 1 := by
    simpa [d, smul_eq_mul, g, hfb] using sub_smul_dslope g b w
  have h1 : ‖g w‖ ≤ 1/4 := by
    simp only [g,norm_pow]
    nlinarith [ha w hw, norm_nonneg (f w)]
  have h2 : ‖w-b‖ * ‖d w‖ ≤ 2 := by
    rw [← norm_mul, he]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  dsimp only
  rw [show 1 + (w-y)*d w = g w - (y-b)*d w by linear_combination he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_right (show 8 * ‖y-b‖ ≤ ‖w-b‖ by linarith [h w hw])
    (norm_nonneg (d w))]

lemma propagate (hA : IsCompact A) {S : Set ℂ} (hs : IsPreconnected S)
    (ha : Disjoint A S) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) (hp : Sep A x) : Sep A y := by
  suffices Sep A x ↔ Sep A y from this.mp hp
  refine hs.induction₂ (fun a b => Sep A a ↔ Sep A b) ?_
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) hx hy
  intro z hz
  obtain ⟨r,hr,h⟩ := hA.exists_forall_le' (f := fun w => ‖w-z‖)
    (by fun_prop) (a := 0) (fun w hw => norm_pos_iff.mpr (sub_ne_zero.mpr
      (ne_of_mem_of_not_mem hw (disjoint_left.mp ha · hz))))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (show 0 < r/16 by positivity))]
    with b hb
  rw [mem_ball, dist_eq_norm] at hb
  refine ⟨move_sep hr h (by linarith), move_sep (half_pos hr) ?_ ?_⟩
  · intro w hw
    have e := norm_sub_le_norm_sub_add_norm_sub w b z
    linarith [h w hw]
  · rw [norm_sub_rev]; linarith

lemma boundary_sep (hA : IsCompact A) (hAU : A ⊆ U) (z : ℂ) (hz : z ∈ T) :
    Sep A z := by
  rw [mem_sphere, dist_zero_right] at hz
  rcases A.eq_empty_or_nonempty with e|ne
  · exact ⟨fun _ => 1, differentiable_const _, rfl, by simp [e]⟩
  obtain ⟨a,ha,hm⟩ := hA.exists_isMaxOn ne (continuous_norm.continuousOn)
  have hl : ‖a‖ < 1 := by simpa [U] using hAU ha
  obtain ⟨m,h⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hl).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  have zn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  refine ⟨fun w => (w/z)^m, by fun_prop, by simp [zn], ?_⟩
  intro w hw
  rw [norm_pow,norm_div,hz,div_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hm hw) _).trans (le_of_lt h)

lemma uniform_sep (hb : IsCompact B) (hp : ∀ z ∈ B, Sep A z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ B, ∃ f, Witness A z f ∧ ∀ w ∈ D, ‖f w‖ ≤ C := by
  refine hb.induction_on (p := fun S => ∃ C : ℝ, 0 ≤ C ∧
    ∀ z ∈ S, ∃ f, Witness A z f ∧ ∀ w ∈ D, ‖f w‖ ≤ C) ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, by simp⟩
  · rintro s t h ⟨c,hc,ht⟩
    exact ⟨c,hc,fun z hz => ht z (h hz)⟩
  · rintro s t ⟨c,hc,hs⟩ ⟨d,hd,ht⟩
    refine ⟨max c d, le_max_of_le_left hc, ?_⟩
    rintro z (hz|hz)
    · obtain ⟨f,hf,h⟩ := hs z hz
      exact ⟨f,hf, fun w hw => le_max_of_le_left (h w hw)⟩
    · obtain ⟨f,hf,h⟩ := ht z hz
      exact ⟨f,hf, fun w hw => le_max_of_le_right (h w hw)⟩
  intro z hz
  obtain ⟨f,hf,he,ha⟩ := hp z hz
  obtain ⟨c,hc⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (hf.continuous.pow 2).continuousOn
  refine ⟨{w | 1/2 < ‖f w‖^2}, mem_nhdsWithin_of_mem_nhds
    ((hf.continuous.norm.pow 2).continuousAt.preimage_mem_nhds
      (lt_mem_nhds (by simp [he]; norm_num))), 2 * |c|, by positivity, ?_⟩
  intro y hy
  change 1/2 < ‖f y‖^2 at hy
  have hn : 0 < ‖f y‖^2 := by linarith
  have hne : (f y)^2 ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_pow]; exact hn.ne')
  refine ⟨fun w => f w ^ 2 / f y ^ 2, ⟨by fun_prop, div_self hne, ?_⟩, ?_⟩
  · intro w hw
    dsimp only
    rw [norm_div,norm_pow,norm_pow,div_le_iff₀ hn]
    nlinarith [ha w hw, norm_nonneg (f w)]
  · intro w hw
    dsimp only
    rw [norm_div,norm_pow,norm_pow,div_le_iff₀ hn]
    rw [← norm_pow]
    exact (hc w hw).trans ((le_abs_self c).trans (by nlinarith [abs_nonneg c]))

def b (a z : ℂ) := (z-a)/(1-conj a*z)

lemma den {a z : ℂ} (ha : a ∈ U) (hz : z ∈ D) : 1-conj a*z ≠ 0 := by
  have h : ‖conj a*z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    simp [U] at ha
    simp [D] at hz
    nlinarith [norm_nonneg a]
  exact sub_ne_zero.mpr (fun e => by rw [← e, norm_one] at h; exact lt_irrefl _ h)

lemma b_ne {a z : ℂ} (ha : a ∈ U) (hz : z ∈ D) (hne : z ≠ a) :
    b a z ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (den ha hz)

lemma b_diff {a : ℂ} (ha : a ∈ U) : DifferentiableOn ℂ (b a) D := by
  unfold b
  exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun _ hz => den ha hz

lemma b_cont {a z : ℂ} (ha : a ∈ U) (hz : z ∈ D) :
    ContinuousAt (fun t : ℂ × ℂ => b t.1 t.2) (a,z) := by
  unfold b
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (den ha hz)

lemma b_symm (a z : ℂ) : ‖b a z‖ = ‖b z a‖ := by
  unfold b
  rw [norm_div,norm_div,norm_sub_rev z a,← Complex.norm_conj (1 - conj a*z)]
  simp [mul_comm]

lemma b_identity (a z : ℂ) :
    ‖1-conj a*z‖^2 - ‖z-a‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one,
    Complex.normSq_mul, Complex.normSq_conj, one_mul, Complex.conj_re, mul_comm z (conj a)]
  ring

lemma b_lt {a z : ℂ} (ha : a ∈ U) (hz : z ∈ U) : ‖b a z‖ < 1 := by
  have hn := norm_pos_iff.mpr (den ha (ball_subset_closedBall hz))
  simp [U] at ha hz
  rw [b,norm_div,div_lt_one hn]
  nlinarith [b_identity a z, norm_nonneg (z-a),
    mul_pos (show 0 < 1-‖a‖^2 by nlinarith [norm_nonneg a])
      (show 0 < 1-‖z‖^2 by nlinarith [norm_nonneg z])]

lemma b_circle {a z : ℂ} (ha : a ∈ U) (hz : z ∈ T) : ‖b a z‖ = 1 := by
  have hn := norm_pos_iff.mpr (den ha (sphere_subset_closedBall hz))
  rw [mem_sphere,dist_zero_right] at hz
  have he := b_identity a z
  rw [hz] at he
  rw [b,norm_div,div_eq_iff hn.ne',one_mul]
  nlinarith [norm_nonneg (z-a)]

section Nodes
variable {ι : Type}

def P (a : ι → ℂ) (S : Finset ι) (z : ℂ) := ∏ i ∈ S, b (a i) z

lemma P_diff {a : ι → ℂ} (ha : ∀ i, a i ∈ U) (S : Finset ι) :
    DifferentiableOn ℂ (P a S) D :=
  DifferentiableOn.fun_finsetProd (f := fun i => b (a i)) (fun i _ => b_diff (ha i))

lemma P_circle {a : ι → ℂ} (ha : ∀ i, a i ∈ U) (S : Finset ι) {z : ℂ} (hz : z ∈ T) :
    ‖P a S z‖ = 1 := by
  rw [P,norm_prod]
  exact Finset.prod_eq_one (fun i _ => b_circle (ha i) hz)

variable [DecidableEq ι]

lemma P_split (a : ι → ℂ) (S : Finset ι) {i : ι} (hi : i ∈ S) (z : ℂ) :
    P a S z = P a (S.erase i) z * b (a i) z :=
  (Finset.prod_erase_mul S (fun j => b (a j) z) hi).symm

lemma P_zero (a : ι → ℂ) (S : Finset ι) {i : ι} (hi : i ∈ S) :
    P a S (a i) = 0 := by rw [P_split a S hi]; simp [b]

def energy (a : ι → ℂ) (s : Finset ι) :=
  ∏ i ∈ s, ∏ j ∈ s, if i = j then (1 : ℝ) else ‖b (a j) (a i)‖

lemma energy_split (a : ι → ℂ) (s : Finset ι) {i : ι} (hi : i ∈ s) :
    energy a s = energy a (s.erase i) * ‖P a (s.erase i) (a i)‖ ^ 2 := by
  let d := fun k j => if k = j then (1 : ℝ) else ‖b (a j) (a k)‖
  change (∏ k ∈ s, ∏ j ∈ s, d k j) = _
  rw [← Finset.prod_erase_mul s (fun k => ∏ j ∈ s, d k j) hi]
  have e (k : ι) : (∏ j ∈ s, d k j) = (∏ j ∈ s.erase i, d k j) * d k i :=
    (Finset.prod_erase_mul _ _ hi).symm
  simp_rw [e]
  rw [Finset.prod_mul_distrib]
  have e₁ : (∏ k ∈ s.erase i, d k i) = ‖P a (s.erase i) (a i)‖ := by
    rw [P,norm_prod]
    exact Finset.prod_congr rfl fun k hk => by
      simp only [d,if_neg (Finset.ne_of_mem_erase hk), b_symm (a i)]
  have e₂ : (∏ j ∈ s.erase i, d i j) = ‖P a (s.erase i) (a i)‖ := by
    rw [P,norm_prod]
    exact Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj).symm
  rw [e₁,e₂, show d i i = 1 by simp [d],mul_one,mul_assoc,← sq]
  rfl

lemma energy_pos {a : ι → ℂ} (ha : ∀ i, a i ∈ U) (h : Injective a) (s : Finset ι) :
    0 < energy a s := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split
  · exact one_pos
  · exact norm_pos_iff.mpr (b_ne (ha j) (ball_subset_closedBall (ha i)) (h.ne ‹i ≠ j›))

lemma nodes (hA : IsCompact A) (hU : A ⊆ U) (hinf : A.Infinite) (n : ℕ) :
    ∃ a : Fin n → ℂ, (∀ i, a i ∈ A) ∧ Injective a ∧
      ∀ i x, x ∈ A → ‖P a (Finset.univ.erase i) x‖ ≤ ‖P a (Finset.univ.erase i) (a i)‖ := by
  let K : Set (Fin n → ℂ) := Set.univ.pi fun _ => A
  have hk : IsCompact K := isCompact_univ_pi (fun _ => hA)
  let t : Fin n → ℂ := fun i => (hinf.natEmbedding _ i.val).val
  have ht : t ∈ K := fun _ _ => Subtype.property _
  have ti : Injective t := fun _ _ he =>
    Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext he))
  have hc : ContinuousOn (fun a => energy a Finset.univ) K := by
    unfold energy
    refine continuousOn_finsetProd _ (fun i _ => continuousOn_finsetProd _ fun j _ => ?_)
    by_cases hij : i = j
    · simp only [hij, if_true]; exact continuousOn_const
    · simp only [if_neg hij]
      intro a ha
      apply ContinuousAt.continuousWithinAt
      exact ((b_cont (hU (ha j trivial)) (ball_subset_closedBall (hU (ha i trivial)))).comp
        (f := fun t : Fin n → ℂ => (t j, t i))
        ((continuous_apply j).prodMk (continuous_apply i)).continuousAt).norm
  obtain ⟨a,ha,hm⟩ := hk.exists_isMaxOn ⟨t,ht⟩ hc
  have haU (i) := hU (ha i trivial)
  have hpos : 0 < energy a Finset.univ :=
    (energy_pos (fun i => hU (ht i trivial)) ti _).trans_le (hm ht)
  have hi : Injective a := by
    intro i j he
    by_contra hne
    apply hpos.ne'
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hne,he,b]))
  refine ⟨a,fun i => ha i trivial, hi, fun i x hx => ?_⟩
  let a' := update a i x
  have hx' : a' ∈ K := by
    intro j _
    by_cases h : j = i
    · simpa [a',h] using hx
    · simpa [a',h] using ha j trivial
  let s := Finset.univ.erase i
  have e (j) (hj : j ∈ s) : a' j = a j := update_of_ne (Finset.ne_of_mem_erase hj) _ _
  have ee : energy a' s = energy a s := by
    exact Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun k hk' => by
      rw [e j hj,e k hk']
  have ep : P a' s (a' i) = P a s x := by
    rw [show a' i = x from update_self ..]
    exact Finset.prod_congr rfl fun j hj => by rw [e j hj]
  have h : energy a' Finset.univ ≤ energy a Finset.univ := hm hx'
  rw [energy_split _ _ (Finset.mem_univ i), energy_split a Finset.univ (Finset.mem_univ i),
    ee,ep] at h
  have hh := le_of_mul_le_mul_left h (energy_pos haU hi s)
  exact le_of_sq_le_sq hh (norm_nonneg _)

lemma many_zeros {a : ι → ℂ} (ha : ∀ i, a i ∈ U) (hi : Injective a)
    (S : Finset ι) {M : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    (hz : ∀ i ∈ S, f (a i) = 0) (ht : ∀ z ∈ T, ‖f z‖ ≤ M) :
    ∀ z ∈ D, ‖f z‖ ≤ M * ‖P a S z‖ := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    intro z h
    simp only [P, Finset.prod_empty,norm_one,mul_one]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hf.diffContOnCl_ball (Subset.rfl : D ⊆ D))
    · rwa [frontier_ball _ one_ne_zero]
    · rwa [closure_ball _ one_ne_zero]
  | @insert i S hn ih =>
    let g := fun z => (1 - conj (a i) * z) * dslope f (a i) z
    have hd : DifferentiableOn ℂ g D :=
      DifferentiableOn.mul (by fun_prop)
        ((Complex.differentiableOn_dslope
          (mem_of_superset (isOpen_ball.mem_nhds (ha i)) ball_subset_closedBall)).mpr hf)
    have he (z) (h : z ∈ D) : f z = g z * b (a i) z := by
      have hv := sub_smul_dslope f (a i) z
      rw [smul_eq_mul,hz i (Finset.mem_insert_self ..),sub_zero] at hv
      unfold g b
      rw [← mul_div_assoc,eq_div_iff (den (ha i) h)]
      linear_combination -(1-conj (a i)*z) * hv
    have h0 (j) (hj : j ∈ S) : g (a j) = 0 := by
      have h := hz j (Finset.mem_insert_of_mem hj)
      rw [he _ (ball_subset_closedBall (ha j))] at h
      exact (mul_eq_zero.mp h).resolve_right (b_ne (ha i) (ball_subset_closedBall (ha j))
        (hi.ne (ne_of_mem_of_not_mem hj hn)))
    have h1 (z) (h : z ∈ T) : ‖g z‖ ≤ M := by
      have l := ht z h
      rwa [he z (sphere_subset_closedBall h),norm_mul,b_circle (ha i) h,mul_one] at l
    intro z h
    rw [he z h,norm_mul,P,Finset.prod_insert hn,norm_mul (b (a i) z),mul_comm ‖b (a i) z‖,← mul_assoc M]
    exact mul_le_mul_of_nonneg_right (ih hd h0 h1 z h) (norm_nonneg _)

end Nodes

/-- Interpolate after multiplying by the value at the test point. This
keeps the interpolation coefficients small even for closely spaced nodes. -/
lemma interp {n : ℕ} {a : Fin n → ℂ} (ha : ∀ i, a i ∈ A) (hu : A ⊆ U)
    (hi : Injective a)
    (he : ∀ i x, x ∈ A → ‖P a (Finset.univ.erase i) x‖ ≤ ‖P a (Finset.univ.erase i) (a i)‖)
    {y : ℂ} (hy : y ∈ D) {δ : ℝ} (hd : 0 < δ) (hl : ∀ i, δ ≤ ‖b (a i) y‖)
    {C : ℝ} {f : ℂ → ℂ} (hw : Witness A y f) (hc : ∀ z ∈ D, ‖f z‖ ≤ C) (m : ℕ)
    {x : ℂ} (hx : x ∈ A) (hxy : ‖P a Finset.univ y‖ ≤ ‖P a Finset.univ x‖) :
    1 ≤ ‖P a Finset.univ x‖ * C^m + n * (1/2:ℝ)^m + n * (1/2:ℝ)^m / δ := by
  let S : Finset (Fin n) := Finset.univ
  let Q (i : Fin n) := P a (S.erase i)
  let v := P a S y
  have hU (i) := hu (ha i)
  have hv : 0 < ‖v‖ := by
    unfold v P
    rw [norm_prod]
    exact Finset.prod_pos fun i _ => hd.trans_le (hl i)
  have hvq (i) : ‖v‖ ≤ ‖Q i (a i)‖ := by
    apply hxy.trans
    rw [P_split a _ (Finset.mem_univ i),norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (b_lt (hU i) (hu hx)).le).trans
      (he i x hx)
  let c (i) := v / Q i (a i) * f (a i)^m
  have hcb (i) : ‖c i‖ ≤ (1/2:ℝ)^m := by
    unfold c
    rw [norm_mul,norm_div,norm_pow]
    exact (mul_le_of_le_one_left (by positivity)
      ((div_le_one (hv.trans_le (hvq i))).mpr (hvq i))).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hw.2.2 _ (ha i)) m)
  let L := fun z => ∑ i, c i * Q i z
  have lb (z : ℂ) (t : ℝ) (ht : ∀ i, ‖Q i z‖ ≤ t) :
      ‖L z‖ ≤ n * (1/2:ℝ)^m * t := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin n, (1/2:ℝ)^m * t :=
        Finset.sum_le_sum (fun i _ => by
          rw [norm_mul]; exact mul_le_mul (hcb i) (ht i) (norm_nonneg _) (by positivity))
      _ = _ := by simp [mul_assoc]
  let R (z) := v * f z ^ m - L z
  have dr : DifferentiableOn ℂ R D := by
    refine DifferentiableOn.sub (DifferentiableOn.mul (by fun_prop) (hw.1.differentiableOn.pow _)) ?_
    exact DifferentiableOn.fun_sum (A := fun i z => c i * Q i z)
      (fun i _ => DifferentiableOn.mul (by fun_prop) (P_diff hU _))
  have zr (i : Fin n) (_ : i ∈ S) : R (a i) = 0 := by
    unfold R L
    rw [Finset.sum_eq_single i]
    · have hne := norm_ne_zero_iff.mp (hv.trans_le (hvq i)).ne'
      unfold c
      field_simp
      ring
    · intro j _ hji
      rw [show Q j (a i) = 0 from P_zero a _ (Finset.mem_erase.mpr
        ⟨hji.symm,Finset.mem_univ _⟩),mul_zero]
    · simp
  have br (z) (hz : z ∈ T) :
      ‖R z‖ ≤ ‖P a Finset.univ x‖ * C^m + n * (1/2:ℝ)^m := by
    apply (norm_sub_le _ _).trans
    refine add_le_add ?_ ?_
    · rw [norm_mul,norm_pow]
      have h := hc z (sphere_subset_closedBall hz)
      exact mul_le_mul hxy (pow_le_pow_left₀ (norm_nonneg _) h m) (by positivity) (norm_nonneg _)
    · simpa using lb z 1 (fun i => (P_circle hU (S.erase i) hz).le)
  have ly : ‖L y‖ ≤ n * (1/2:ℝ)^m / δ * ‖v‖ := by
    rw [div_mul_eq_mul_div,mul_div_assoc]
    refine lb y _ fun i => (le_div_iff₀ hd).mpr ?_
    have e : ‖v‖ = ‖Q i y‖ * ‖b (a i) y‖ := by
      rw [← norm_mul]; exact congrArg norm (P_split a _ (Finset.mem_univ i) y)
    rw [e]
    exact mul_le_mul_of_nonneg_left (hl i) (norm_nonneg _)
  have hr := many_zeros hU hi S dr zr br y hy
  apply le_of_mul_le_mul_right _ hv
  rw [one_mul,add_mul]
  calc
    ‖v‖ = ‖R y + L y‖ := by simp [R,hw.2.1]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hr ly)

lemma choose_sizes {ρ C δ : ℝ} (hρ : 0 ≤ ρ) (h1 : ρ < 1) (hc : 0 ≤ C) (_hd : 0 < δ) :
    ∃ n m : ℕ, 0 < n ∧ ρ^n * C^m + n * (1/2:ℝ)^m + n * (1/2:ℝ)^m / δ < 1 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ h1).mul_const C
  rw [zero_mul] at ht
  obtain ⟨k,hk,hkc⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds one_pos))).exists
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (pow_nonneg hρ k) hc) hkc
  have hq := (tendsto_self_mul_const_pow_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (k:ℝ)
  have hs := (hp.add hq).add (hq.div_const δ)
  simp only [mul_zero,zero_add,zero_div] at hs
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop 0).and
    (hs.eventually (gt_mem_nhds one_pos))).exists
  refine ⟨k*m,m,Nat.mul_pos hk hm,?_⟩
  simpa only [pow_mul, mul_pow, Nat.cast_mul, mul_assoc] using h

lemma product_sep (hA : IsCompact A) (hU : A ⊆ U) (hB : IsCompact B) (hD : B ⊆ D)
    (hab : Disjoint A B) (an : A.Nonempty) (bn : B.Nonempty) (hs : ∀ z ∈ B, Sep A z) :
    ∃ (ι : Type) (S : Finset ι) (a : ι → ℂ), S.Nonempty ∧ (∀ i ∈ S, a i ∈ U) ∧
      ∀ x ∈ A, ∀ y ∈ B, ‖P a S x‖ < ‖P a S y‖ := by
  classical
  rcases A.finite_or_infinite with hf|hi
  · refine ⟨ℂ,hf.toFinset,id,by simpa using an,
      fun i h => hU (hf.mem_toFinset.mp h),fun x hx y hy => ?_⟩
    change ‖P id _ (id x)‖ < _
    rw [P_zero id _ (hf.mem_toFinset.mpr hx),norm_zero]
    exact norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr (fun i hi =>
      b_ne (hU (hf.mem_toFinset.mp hi)) (hD hy)
        (ne_of_mem_of_not_mem hy (disjoint_left.mp hab (hf.mem_toFinset.mp hi)))))
  let d (p : ℂ × ℂ) := ‖b p.1 p.2‖
  have cont : ContinuousOn d (A ×ˢ D) := fun p h =>
    (b_cont (hU h.1) h.2).norm.continuousWithinAt
  obtain ⟨p,hp,hm⟩ := (hA.prod hA).exists_isMaxOn (an.prod an)
    (cont.mono (Set.prod_mono (Subset.rfl) (hU.trans ball_subset_closedBall)))
  obtain ⟨q,hq,hl⟩ := (hA.prod hB).exists_isMinOn (an.prod bn)
    (cont.mono (Set.prod_mono Subset.rfl hD))
  have hd : 0 < d q := norm_pos_iff.mpr
    (b_ne (hU hq.1) (hD hq.2) (ne_of_mem_of_not_mem hq.2 (disjoint_left.mp hab hq.1)))
  obtain ⟨C,hc,hw⟩ := uniform_sep hB hs
  obtain ⟨n,m,hn,hlt⟩ := choose_sizes (norm_nonneg _) (b_lt (hU hp.1) (hU hp.2)) hc hd
  obtain ⟨a,ha,inj,he⟩ := nodes hA hU hi n
  refine ⟨Fin n, Finset.univ, a, ⟨⟨0,hn⟩,Finset.mem_univ _⟩,
    fun i _ => hU (ha i), fun x hx y hy => ?_⟩
  by_contra! h
  obtain ⟨f,hf,hf'⟩ := hw y hy
  have l := interp ha hU inj he (hD hy) hd (fun i => hl (show (a i,y) ∈ A ×ˢ B from ⟨ha i,hy⟩)) hf hf' m hx h
  have le : ‖P a Finset.univ x‖ ≤ d p ^ n := by
    rw [P,norm_prod]
    calc
      _ ≤ ∏ _ : Fin n, d p := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        fun i _ => hm (show (a i,x) ∈ A ×ˢ A from ⟨ha i,hx⟩)
      _ = _ := by simp
  exact hlt.not_ge (l.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right le (pow_nonneg hc _)) le_rfl) le_rfl))

lemma b_analytic {a z : ℂ} (ha : a ∈ U) (hz : z ∈ D) : AnalyticAt ℂ (b a) z :=
  (analyticAt_id.sub analyticAt_const).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (den ha hz)

lemma b_radial {a z : ℂ} (ha : a ∈ U) (hz : z ∈ T) :
    ∃ r : ℝ, 0 < r ∧ z * deriv (b a) z = r * b a z := by
  have hn := den ha (sphere_subset_closedBall hz)
  have he : deriv (b a) z =
      (1 * (1-conj a*z) - (z-a)*(-(conj a*1))) / (1-conj a*z)^2 :=
    ((hasDerivAt_id' z).sub_const a |>.div
      (((hasDerivAt_id' z).const_mul (conj a)).const_sub 1) hn).deriv
  have hp : 0 < Complex.normSq (1-conj a*z) := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hn) _
  have hq : 0 < 1 - Complex.normSq a := by
    rw [Complex.normSq_eq_norm_sq]
    simp [U] at ha
    nlinarith [norm_nonneg a]
  refine ⟨(1-Complex.normSq a)/Complex.normSq (1-conj a*z), div_pos hq hp, ?_⟩
  have zc : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖z‖ = 1 by simpa [T] using hz]
    simp
  have zd : z * conj (1-conj a*z) = z-a := by
    simp only [map_sub,map_one,map_mul,starRingEnd_self_apply]
    linear_combination -a * zc
  rw [he,b,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
    ← Complex.mul_conj,← Complex.mul_conj]
  have hn' : conj (1-conj a*z) ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hn
  rw [← mul_div_assoc, div_mul_div_comm, div_eq_div_iff (pow_ne_zero 2 hn)
    (mul_ne_zero (mul_ne_zero hn hn') hn)]
  linear_combination (1-conj a*z)^2 * (1-a*conj a) * zd

lemma product_analytic {ι : Type} {S : Finset ι} {a : ι → ℂ}
    (ha : ∀ i ∈ S, a i ∈ U) : AnalyticOnNhd ℂ (P a S) D := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show P a ∅ = fun _ => 1 by funext; simp [P]]
    exact fun _ _ => analyticAt_const
  | @insert i s hn ih =>
    rw [show P a (insert i s) = b (a i) * P a s by funext z; simp [P,hn]]
    exact fun z hz => (b_analytic (ha i (Finset.mem_insert_self ..)) hz).mul
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) z hz)

lemma product_radial {ι : Type} {S : Finset ι} {a : ι → ℂ}
    (ha : ∀ i ∈ S, a i ∈ U) {z : ℂ} (hz : z ∈ T) :
    ‖P a S z‖ = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ (S.Nonempty → 0 < r) ∧
      z * deriv (P a S) z = r * P a S z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show P a ∅ = fun _ => 1 by funext; simp [P]]
    exact ⟨norm_one,0,le_rfl,by simp,by simp⟩
  | @insert i s hn ih =>
    have hi := ha i (Finset.mem_insert_self ..)
    have hs : ∀ j ∈ s, a j ∈ U := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    obtain ⟨h,r,hr,_,er⟩ := ih hs
    obtain ⟨t,ht,et⟩ := b_radial hi hz
    have hd := sphere_subset_closedBall hz
    rw [show P a (insert i s) = b (a i) * P a s by funext z; simp [P,hn]]
    refine ⟨by rw [Pi.mul_apply,norm_mul,b_circle hi hz,h,mul_one],
      t+r, by positivity, fun _ => by positivity, ?_⟩
    rw [deriv_mul (b_analytic hi hd).differentiableAt
      (product_analytic hs z hd).differentiableAt, Pi.mul_apply, Complex.ofReal_add]
    linear_combination (P a s z) * et + (b (a i) z) * er

/-- Only finitely many critical values occur on a compact disk of analyticity.
Locally the derivative is either zero throughout or has isolated zeros. -/
lemma critical_values {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) :
    (f '' {z ∈ D | deriv f z = 0}).Finite := by
  have hk : IsCompact D := isCompact_closedBall _ _
  refine hk.induction_on (p := fun S => (f '' {z ∈ S | deriv f z = 0}).Finite)
    (by simp) ?_ ?_ ?_
  · intro s t h ht
    exact ht.subset (image_mono (fun _ hx => ⟨h hx.1,hx.2⟩))
  · intro s t hs ht
    exact (hs.union ht).subset (by
      rintro _ ⟨x,⟨hx,he⟩,rfl⟩
      rcases hx with h|h
      · exact Or.inl ⟨x,⟨h,he⟩,rfl⟩
      · exact Or.inr ⟨x,⟨h,he⟩,rfl⟩)
  intro x hx
  rcases (hf x hx).deriv.eventually_eq_zero_or_eventually_ne_zero with h|h
  · obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp
      (h.and (hf x hx).eventually_analyticAt)
    refine ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),
      (finite_singleton (f x)).subset ?_⟩
    rintro _ ⟨z,⟨hz,_⟩,rfl⟩
    have hd : DifferentiableOn ℂ f (ball x r) :=
      fun _ hw => (hb hw).2.differentiableAt.differentiableWithinAt
    apply (convex_ball x r).is_const_of_fderivWithin_eq_zero hd _ hz (mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen isOpen_ball hw,
      (hb hw).2.differentiableAt.hasDerivAt.hasFDerivAt.fderiv,(hb hw).1]
    ext
    simp
  · obtain ⟨s,hs,he⟩ := eventually_iff_exists_mem.mp (eventually_nhdsWithin_iff.mp h)
    refine ⟨s,mem_nhdsWithin_of_mem_nhds hs,(finite_singleton (f x)).subset ?_⟩
    rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
    have : z = x := by
      by_contra hne
      exact he z hz hne hz'
    simp [this]

lemma choose_regular {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) {W : Set ℂ} (hw : W ∈ 𝓝 0) :
    ∃ u ∈ W, ∀ z ∈ D, f z + u = 0 → deriv f z ≠ 0 := by
  let K := (fun z : ℂ => -z) '' (f '' {z ∈ D | deriv f z = 0})
  have hk : K.Finite := (critical_values hf).image _
  have h : (K \ {0})ᶜ ∈ 𝓝 (0:ℂ) :=
    (hk.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  obtain ⟨u,hne,hu,hu'⟩ := Filter.nonempty_of_mem
    (inter_mem_nhdsWithin _ (inter_mem hw h) : {0}ᶜ ∩ (W ∩ (K \ {0})ᶜ) ∈ 𝓝[≠] (0:ℂ))
  refine ⟨u,hu,fun z hz he hd => hu' ⟨⟨f z, ⟨z,⟨hz,hd⟩,rfl⟩, ?_⟩,hne⟩⟩
  linear_combination -he

lemma smooth_extension {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) :
    ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ ∀ z ∈ D, F =ᶠ[𝓝 z] f := by
  obtain ⟨δ,hδ,h⟩ := (isCompact_closedBall (0:ℂ) 1).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ f) (show D ⊆ _ from fun _ hx => hf _ hx)
  rw [cthickening_closedBall hδ.le zero_le_one] at h
  let φ : ContDiffBump (0:ℂ) := ⟨1+δ/2,δ+1,by linarith,by linarith⟩
  refine ⟨fun z => φ z • f z, contDiff_iff_contDiffAt.mpr (fun z => ?_), ?_⟩
  · by_cases hz : z ∈ closedBall (0:ℂ) (δ+1)
    · have ha : AnalyticAt ℂ f z := h hz
      exact φ.contDiff.contDiffAt.smul (ha.contDiffAt.restrict_scalars ℝ)
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
      rw [φ.zero_of_le_dist (le_of_not_ge hy),zero_smul]
  intro z hz
  have hz' : z ∈ ball (0:ℂ) φ.rIn := by
    change dist z 0 < 1+δ/2
    linarith [mem_closedBall.mp hz]
  filter_upwards [isOpen_ball.mem_nhds hz'] with y hy
  rw [φ.one_of_mem_closedBall (ball_subset_closedBall hy),one_smul]

def Reg (f : ℂ → ℂ) (z : ℂ) := f z ≠ 0 ∧ IsUnit (fderiv ℝ f z)

lemma analytic_reg {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hv : f z ≠ 0)
    (hd : deriv f z ≠ 0) : Reg f z := by
  refine ⟨hv,?_⟩
  rw [(hf.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv,
    ContinuousLinearMap.isUnit_iff_bijective]
  change Bijective (fun w : ℂ => w * deriv f z)
  exact ⟨fun _ _ h => mul_right_cancel₀ hd h,fun w => ⟨w / deriv f z,div_mul_cancel₀ _ hd⟩⟩

lemma inner_radius {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (ht : ∀ z ∈ T, Reg f z) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ D, z ∈ ball (0:ℂ) r ∨ Reg f z := by
  have ho : IsOpen {z | Reg f z} :=
    (isOpen_ne.preimage hf.continuous).inter
      (Units.isOpen.preimage (hf.continuous_fderiv (by simp)))
  let K := D ∩ {z | Reg f z}ᶜ
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right ho.isClosed_compl
  rcases K.eq_empty_or_nonempty with e|ne
  · refine ⟨1/2,by norm_num,by norm_num,fun z hz => Or.inr ?_⟩
    by_contra h
    have : z ∈ K := ⟨hz,h⟩
    simp [e] at this
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn ne continuous_norm.continuousOn
  have h : ‖x‖ < 1 := by
    refine lt_of_le_of_ne (by simpa [D] using hx.1) ?_
    intro he
    exact hx.2 (ht x (by simpa [T] using he))
  obtain ⟨r,hr,hr'⟩ := exists_between h
  refine ⟨r,(norm_nonneg _).trans_lt hr,hr',fun z hz => or_iff_not_imp_right.mpr ?_⟩
  intro hn
  rw [mem_ball,dist_zero_right]
  exact (hm (show z ∈ K from ⟨hz,hn⟩)).trans_lt hr

abbrev Params := ℂ × ℂ

lemma stable_reg {f : Params → ℂ → ℂ} (hf : ContDiff ℝ ∞ (uncurry f)) {r : ℝ}
    (hr : ∀ z ∈ D, z ∈ ball (0:ℂ) r ∨ Reg (f 0) z) :
    ∀ᶠ p in 𝓝 (0:Params), ∀ z ∈ D, z ∈ ball (0:ℂ) r ∨ Reg (f p) z := by
  have hc : Continuous (fun t : Params × ℂ => fderiv ℝ (f t.1) t.2) := by
    have h : ContDiff ℝ ∞ (uncurry (fun t : Params × ℂ => f t.1)) :=
      hf.comp (show ContDiff ℝ ∞ (fun t : (Params × ℂ) × ℂ => (t.1.1,t.2)) by fun_prop)
    exact (h.fderiv (contDiff_snd (𝕜 := ℝ) (n := (0:ℕ∞ω))) (by simp)).continuous
  apply (isCompact_closedBall (0:ℂ) 1).eventually_forall_of_forall_eventually
  intro z hz
  rcases hr z hz with h|⟨h,h'⟩
  · filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds
      (show ((0:Params),z) ∈ Prod.snd ⁻¹' ball (0:ℂ) r from h)] with t ht
    exact Or.inl ht
  · filter_upwards [hf.continuous.continuousAt.eventually_ne
        (show uncurry f (0,z) ≠ 0 from h),
      (Units.isOpen.preimage hc).mem_nhds (x := ((0:Params),z)) h'] with t ht ht'
    exact Or.inr ⟨ht,ht'⟩

def Separated (A B : Set ℂ) (f : ℂ → ℂ) :=
  ∀ x ∈ A, ∀ y ∈ B, ‖f x‖ < ‖f y‖

lemma stable_sep {f : Params → ℂ → ℂ} (hf : ContDiff ℝ ∞ (uncurry f))
    (ha : IsCompact A) (hb : IsCompact B) (h : Separated A B (f 0)) :
    ∀ᶠ p in 𝓝 (0:Params), Separated A B (f p) := by
  have l : Continuous (fun t : Params × ℂ × ℂ => ‖f t.1 t.2.1‖) :=
    (hf.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).norm
  have r : Continuous (fun t : Params × ℂ × ℂ => ‖f t.1 t.2.2‖) :=
    (hf.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).norm
  have ev : ∀ᶠ p in 𝓝 (0:Params), ∀ t ∈ A ×ˢ B, ‖f p t.1‖ < ‖f p t.2‖ :=
    (ha.prod hb).eventually_forall_of_forall_eventually
      (fun t ht => l.continuousAt.eventually_lt r.continuousAt (h _ ht.1 _ ht.2))
  exact ev.mono fun _ hp x hx y hy => hp (x,y) ⟨hx,hy⟩

def SimplePoint (f : ℂ → ℂ) (z : ℂ) :=
  AnalyticAt ℂ f z ∧ (deriv f z = 0 → f z ≠ 0 ∧ deriv (deriv f) z ≠ 0)

lemma perturb {F : ℂ → ℂ} (hf : ContDiff ℝ ∞ F) (han : AnalyticOnNhd ℂ F D)
    (ht : ∀ z ∈ T, ‖F z‖ = 1 ∧ Reg F z)
    (ha : IsCompact A) (hb : IsCompact B) (hs : Separated A B F) :
    ∃ v : ℂ → ℂ, ContDiff ℝ ∞ v ∧ Separated A B v ∧ (∀ z ∈ T, ‖v z‖ = 1 ∧ Reg v z) ∧
      ∀ z ∈ U, Reg v z ∨ SimplePoint v z := by
  obtain ⟨r,hr,hr',hreg⟩ := inner_radius hf (fun z hz => (ht z hz).2)
  let χ : ContDiffBump (0:ℂ) := ⟨r,(r+1)/2,hr,by linarith⟩
  let V (p : Params) (z : ℂ) := F z + χ z • (p.1 * z + p.2)
  have hv : ContDiff ℝ ∞ (uncurry V) := by
    have hc : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contDiff
    unfold V uncurry
    fun_prop
  have eq : V 0 = F := by funext z; simp [V]
  have he := (stable_reg hv (r := r) (by rw [eq]; exact hreg)).and
    (stable_sep hv ha hb (by rw [eq]; exact hs))
  obtain ⟨s,hs₀,t,ht₀,hp⟩ := mem_nhds_prod_iff.mp
    (show {p | (∀ z ∈ D, z ∈ ball (0:ℂ) r ∨ Reg (V p) z) ∧ Separated A B (V p)}
      ∈ 𝓝 ((0:ℂ),(0:ℂ)) from he)
  obtain ⟨u,hu,hu'⟩ := choose_regular han.deriv hs₀
  let g := fun z => F z + u*z
  have hg : AnalyticOnNhd ℂ g D := fun z hz =>
    (han z hz).add (analyticAt_const.mul analyticAt_id)
  obtain ⟨d,hd,hd'⟩ := choose_regular hg ht₀
  obtain ⟨hp₁,hp₂⟩ := hp (show (u,d) ∈ s ×ˢ t from ⟨hu,hd⟩)
  refine ⟨V (u,d), hv.comp (show ContDiff ℝ ∞ (fun z : ℂ => ((u,d),z)) by fun_prop),
    hp₂, ?_, ?_⟩
  · intro z hz
    have hvz : V (u,d) =ᶠ[𝓝 z] F := by
      have h : χ.rOut < dist z 0 := by
        rw [mem_sphere] at hz
        change (r+1)/2 < _
        linarith
      filter_upwards [continuousAt_const.eventually_lt
        (continuousAt_id.dist continuousAt_const) h] with w hw
      change χ.rOut < dist w 0 at hw
      simp only [V,χ.zero_of_le_dist hw.le, zero_smul, add_zero]
    have h := ht z hz
    unfold Reg at h ⊢
    rwa [hvz.eq_of_nhds, hvz.fderiv_eq]
  intro z hz
  have hzD := ball_subset_closedBall hz
  rcases hp₁ z hzD with h|h
  · right
    let G := fun w => g w + d
    have heq : V (u,d) =ᶠ[𝓝 z] G := by
      filter_upwards [isOpen_ball.mem_nhds h] with w hw
      have ho := χ.one_of_mem_closedBall (ball_subset_closedBall hw)
      simp [V,G,g,ho,add_assoc]
    have dg : deriv G =ᶠ[𝓝 z] fun w => deriv F w + u := by
      filter_upwards [(han z hzD).eventually_analyticAt] with w hw
      simpa [G,g] using ((hw.differentiableAt.hasDerivAt.add
        ((hasDerivAt_id' w).const_mul u)).add_const d).deriv
    refine ⟨((hg z hzD).add analyticAt_const).congr heq.symm, fun hzero => ?_⟩
    rw [heq.deriv_eq] at hzero
    have h₂ := hu' z hzD (dg.eq_of_nhds.symm.trans hzero)
    constructor
    · rw [heq.eq_of_nhds]
      intro hz'
      apply hd' z hzD hz'
      exact (((hg z hzD).differentiableAt.hasDerivAt.add_const d).deriv).symm.trans hzero
    · rw [heq.deriv.deriv_eq, dg.deriv_eq,
        ((han z hzD).deriv.differentiableAt.hasDerivAt.add_const u).deriv]
      exact h₂
  · exact Or.inl h

open OMA.S_opg_slice_ribbon_problem_0

abbrev E := Euclidean 2
def e : E ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
abbrev L : E →L[ℝ] ℂ := e.toContinuousLinearEquiv.toContinuousLinearMap

def q (v : ℂ → ℂ) (x : E) := ‖v (e x)‖ ^ 2

lemma smooth_q {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (q v) := (hv.comp L.contDiff).norm_sq ℝ

lemma dq {v : ℂ → ℂ} {x : E} (hv : DifferentiableAt ℝ v (e x)) (h : E) :
    fderiv ℝ (q v) x h = 2 * inner ℝ (v (e x)) (fderiv ℝ v (e x) (e h)) := by
  rw [show fderiv ℝ (q v) x = _ from (hv.hasFDerivAt.comp x L.hasFDerivAt).norm_sq.fderiv]
  simp [L,mul_add]

lemma dq_regular {v : ℂ → ℂ} {x : E} (hv : ContDiff ℝ ∞ v) (h : Reg v (e x)) :
    fderiv ℝ (q v) x ≠ 0 := by
  obtain ⟨u,hu⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp h.2).2 (v (e x))
  obtain ⟨w,rfl⟩ := e.surjective u
  intro he
  have hw := dq (hv.differentiable (by simp) (e x)) w
  rw [he,zero_apply,hu,real_inner_self_eq_norm_sq] at hw
  exact (show 0 < 2 * ‖v (e x)‖ ^ 2 from
    mul_pos two_pos (pow_pos (norm_pos_iff.mpr h.1) _)).ne hw

lemma dq_holo {v : ℂ → ℂ} {x : E} (hv : AnalyticAt ℂ v (e x)) (h : E) :
    fderiv ℝ (q v) x h = 2 * inner ℝ (v (e x)) (e h * deriv v (e x)) := by
  have d := hv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [dq d.differentiableAt, d.fderiv]
  rfl

lemma hessian {v : ℂ → ℂ} {x : E} (hv : ContDiff ℝ ∞ v) (ha : AnalyticAt ℂ v (e x))
    (w h : E) :
    fderiv ℝ (fderiv ℝ (q v)) x w h =
      2 * (inner ℝ (v (e x)) (e h * (e w * deriv (deriv v) (e x))) +
        inner ℝ (e w * deriv v (e x)) (e h * deriv v (e x))) := by
  have hc : DifferentiableAt ℝ (fderiv ℝ (q v)) x :=
    ((smooth_q hv).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hd := hc.hasFDerivAt.clm_apply (hasFDerivAt_const h x (𝕜 := ℝ))
  have hf := (ha.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp x L.hasFDerivAt
  have hg := (ha.deriv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp x L.hasFDerivAt
  have he : (fun y => fderiv ℝ (q v) y h) =ᶠ[𝓝 x]
      (fun y => 2 * inner ℝ (v (e y)) (e h * deriv v (e y))) := by
    filter_upwards [e.continuous.continuousAt.eventually ha.eventually_analyticAt] with y hy
    exact dq_holo hy h
  have h₂ := (hf.inner ℝ (hg.const_mul (e h))).const_mul (2:ℝ)
  have eq := congrArg (fun g : E →L[ℝ] ℝ => g w) (hd.unique (h₂.congr_of_eventuallyEq he))
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
    zero_add, ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply] at eq
  exact eq

lemma morse {v : ℂ → ℂ} {x : E} (hv : ContDiff ℝ ∞ v)
    (h : SimplePoint v (e x)) (h0 : fderiv ℝ (q v) x = 0) :
    Injective (fderiv ℝ (fderiv ℝ (q v)) x) := by
  suffices ∀ w, fderiv ℝ (fderiv ℝ (q v)) x w = 0 → w = 0 from
    fun a b he => sub_eq_zero.mp (this (a-b) (by rw [map_sub,he,sub_self]))
  intro w hw
  by_contra hn
  have hw' : e w ≠ 0 := by simpa using hn
  by_cases hd : deriv v (e x) = 0
  · obtain ⟨hne,hd'⟩ := h.2 hd
    obtain ⟨t,ht⟩ := e.surjective (v (e x) / (e w * deriv (deriv v) (e x)))
    have he := hessian hv h.1 w t
    rw [hw,zero_apply,ht,div_mul_cancel₀ _ (mul_ne_zero hw' hd'),
      hd,mul_zero,mul_zero,inner_zero_right,add_zero,real_inner_self_eq_norm_sq] at he
    exact (mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos (norm_pos_iff.mpr hne) 2)).ne he
  · have hz : v (e x) = 0 := by
      by_contra hne
      exact dq_regular hv (analytic_reg h.1 hne hd) h0
    have he := hessian hv h.1 w w
    rw [hw,zero_apply,hz,inner_zero_left,zero_add,
      real_inner_self_eq_norm_sq] at he
    exact (mul_pos (by norm_num : (0:ℝ) < 2)
      (pow_pos (norm_pos_iff.mpr (mul_ne_zero hw' hd)) 2)).ne he

lemma open_local {v : ℂ → ℂ} {z : ℂ} (hv : ContDiff ℝ ∞ v)
    (h : Reg v z ∨ SimplePoint v z) : 𝓝 (v z) ≤ map v (𝓝 z) := by
  rcases h with h|h
  · exact ((hv.contDiffAt.hasStrictFDerivAt (x := z) (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp h.2).2)).ge
  rcases h.1.eventually_constant_or_nhds_le_map_nhds with hc|ho
  · have hd : deriv v =ᶠ[𝓝 z] fun _ => (0:ℂ) := by
      have he : v =ᶠ[𝓝 z] fun _ => v z := hc
      simpa using he.deriv
    exact ((h.2 hd.eq_of_nhds).2 (by rw [hd.deriv_eq]; simp)).elim
  · exact ho

lemma planar (ha : IsCompact A) (hu : A ⊆ U) (hb : IsCompact B) (hd : B ⊆ D)
    (hab : Disjoint A B) (hs : ∀ z ∈ B, Sep A z) :
    ∃ v : ℂ → ℂ, ContDiff ℝ ∞ v ∧ Separated A B v ∧ (∀ z ∈ T, ‖v z‖ = 1 ∧ Reg v z) ∧
      ∀ z ∈ U, Reg v z ∨ SimplePoint v z := by
  by_cases h : A.Nonempty ∧ B.Nonempty
  · obtain ⟨ι,S,a,hn,ha',hs'⟩ := product_sep ha hu hb hd hab h.1 h.2 hs
    have hp := product_analytic ha'
    obtain ⟨F,hf,he⟩ := smooth_extension hp
    have hF : AnalyticOnNhd ℂ F D := fun z hz => (hp z hz).congr (he z hz).symm
    apply perturb hf hF _ ha hb
    · intro x hx y hy
      rw [(he x (ball_subset_closedBall (hu hx))).eq_of_nhds,(he y (hd hy)).eq_of_nhds]
      exact hs' x hx y hy
    intro z hz
    obtain ⟨hnorm,r,_,hr,eq⟩ := product_radial ha' hz
    have hd' := sphere_subset_closedBall hz
    have hm : ‖F z‖ = 1 := (congrArg norm (he z hd').eq_of_nhds).trans hnorm
    refine ⟨hm,analytic_reg (hF z hd') (norm_ne_zero_iff.mp (by rw [hm]; norm_num)) ?_⟩
    rw [(he z hd').deriv_eq]
    intro hzero
    rw [hzero,mul_zero] at eq
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hr hn).ne')
      (norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)) eq.symm
  refine ⟨id,contDiff_id,fun x hx y hy => (h ⟨⟨x,hx⟩,⟨y,hy⟩⟩).elim, ?_,?_⟩
  · intro z hz
    have hz' : ‖z‖ = 1 := by simpa [T] using hz
    exact ⟨hz',analytic_reg analyticAt_id (norm_ne_zero_iff.mp (by simp [hz'])) (by simp)⟩
  · exact fun z _ => Or.inr ⟨analyticAt_id,by simp⟩

lemma inU {x : E} (hx : x ∈ ball (0:E) 1) : e x ∈ U := by
  simpa [U] using hx

lemma onT {x : E} (hx : x ∈ BoundaryCircle) : e x ∈ T := by
  simpa [T,BoundaryCircle] using hx

lemma open_image {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (h : ∀ z ∈ U, Reg v z ∨ SimplePoint v z) {W : Set E}
    (hs : W ⊆ ball (0:E) 1) (hw : IsOpen W) :
    IsOpen ((fun x => e.symm (v (e x))) '' W) := by
  change IsOpen ((e.symm ∘ v ∘ e) '' W)
  rw [image_comp, image_comp]
  apply e.symm.toHomeomorph.isOpenMap
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  apply open_local hv (h (e x) (inU (hs hx)))
  exact image_mem_map ((e.toHomeomorph.isOpenMap _ hw).mem_nhds (mem_image_of_mem e hx))

end DiskSeparation

open DiskSeparation OMA.S_opg_slice_ribbon_problem_0

theorem OMA.solution : OMA.R_opg_slice_ribbon_problem_0_R1_H2_R2.H2 := by
  intro A n a B hA hU hab ha _
  have hb : IsCompact B := isCompact_iUnion (fun i =>
    isCompact_Icc.image (ha i).1.continuous)
  have heA : e '' A ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact inU (hU hx)
  have heB : e '' B ⊆ D := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨t,ht,rfl⟩ := hi
    rcases ht.1.eq_or_lt with h|h
    · rw [← h]
      exact sphere_subset_closedBall (onT (ha i).2.2.1)
    rcases ht.2.eq_or_lt with h'|h'
    · rw [h']
      exact sphere_subset_closedBall (onT (ha i).2.2.2.1)
    exact ball_subset_closedBall (inU ((ha i).2.2.2.2 ⟨h,h'⟩))
  have he : Disjoint (e '' A) (e '' B) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp hab hx (e.injective he ▸ hy)
  have hc := hA.image e.continuous
  have hs : ∀ z ∈ e '' B, Sep (e '' A) z := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    let S := e '' (a i '' Icc 0 1)
    have hp : IsPreconnected S :=
      (isPreconnected_Icc.image _ (ha i).1.continuous.continuousOn).image _
        e.continuous.continuousOn
    have sub : S ⊆ e '' B := image_mono (subset_iUnion (fun j => a j '' Icc 0 1) i)
    apply propagate hc hp (he.mono_right sub)
      (mem_image_of_mem e (mem_image_of_mem (a i) (left_mem_Icc.mpr zero_le_one)))
      (mem_image_of_mem e hi)
    exact boundary_sep hc heA _ (onT (ha i).2.2.1)
  obtain ⟨v,hv,sep,ht,hm⟩ := planar hc heA (hb.image e.continuous) heB he hs
  refine ⟨fun x => e.symm (v (e x)), ?_⟩
  have eq : (fun x => ‖e.symm (v (e x))‖ ^ 2) = q v := by
    funext x
    rw [e.symm.norm_map]
    rfl
  dsimp only
  rw [eq]
  refine ⟨e.symm.toContinuousLinearEquiv.contDiff.comp (hv.comp L.contDiff),
    fun _ h ho => open_image hv hm h ho, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h,h'⟩ := ht _ (onT hx)
    exact ⟨by rw [e.symm.norm_map,h,one_pow],dq_regular hv h'⟩
  · intro x hx hz
    rcases hm _ (inU hx) with h|h
    · exact (dq_regular hv h hz).elim
    · exact morse hv h hz
  · intro x hx y hy
    rw [e.symm.norm_map,e.symm.norm_map]
    exact pow_lt_pow_left₀ (sep _ (mem_image_of_mem e hx) _ (mem_image_of_mem e hy))
      (norm_nonneg _) (by decide : 2 ≠ 0)

end
