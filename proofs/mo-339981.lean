import OMAStatements.S_mo_339981

namespace OMA.P_mo_339981

open OMA.S_mo_339981
open Filter Set
open scoped NNReal Topology

noncomputable section

variable {X Γ : Type*} [MetricSpace X] [Group Γ] [MulAction Γ X]

private def prod (o x y : X) : ℝ :=
  (dist o x + dist o y - dist x y) / 2

private theorem prod_comm (o x y : X) : prod o x y = prod o y x := by
  unfold prod
  rw [dist_comm x y]
  ring

private theorem prod_nonneg (o x y : X) : 0 ≤ prod o x y := by
  unfold prod
  linarith [dist_triangle_left x y o]

private theorem prod_le (o x y : X) : prod o x y ≤ dist o x := by
  unfold prod
  linarith [dist_triangle o x y]

private theorem prod_base_le (o p x y : X) : prod o x y ≤ prod p x y + dist o p := by
  unfold prod
  linarith [dist_triangle o p x, dist_triangle o p y]

private theorem prod_le_move (o x y z : X) : prod o x y ≤ prod o x z + dist y z := by
  unfold prod
  linarith [dist_triangle o z y, dist_triangle x y z, dist_comm y z]

private theorem prod_smul (I : ∀ g : Γ, Isometry (fun x : X => g • x))
    (g : Γ) (o x y : X) : prod (g • o) (g • x) (g • y) = prod o x y := by
  simp only [prod, (I g).dist_eq]

private theorem prod_flip (I : ∀ g : Γ, Isometry (fun x : X => g • x))
    (g : Γ) (p x : X) :
    prod p (g • p) (g • x) + prod p (g⁻¹ • p) x = dist p (g • p) := by
  have h₁ : dist p (g • x) = dist (g⁻¹ • p) x := by
    simpa only [smul_smul, inv_mul_cancel, one_smul] using ((I g⁻¹).dist_eq p (g • x)).symm
  have h₂ : dist p (g⁻¹ • p) = dist p (g • p) := by
    simpa only [smul_smul, inv_mul_cancel, one_smul, dist_comm] using
      (I g⁻¹).dist_eq (g • p) p
  unfold prod
  rw [h₁, h₂, (I g).dist_eq]
  ring

private theorem seg_dist {p x : X} {a : ℝ → X} (ha : IsSegment p x a)
    {t : ℝ} (ht : t ∈ Icc 0 (dist p x)) :
    dist p (a t) = t ∧ dist (a t) x = dist p x - t := by
  have h₀ : (0 : ℝ) ∈ Icc 0 (dist p x) := ⟨le_rfl, dist_nonneg⟩
  have h₁ : dist p x ∈ Icc 0 (dist p x) := ⟨dist_nonneg, le_rfl⟩
  constructor
  · simpa [ha.1, abs_of_nonneg ht.1] using ha.2.2 0 h₀ t ht
  · simpa [ha.2.1, abs_of_nonpos (sub_nonpos.mpr ht.2)] using
      ha.2.2 t ht (dist p x) h₁

private theorem sinh_scale {t a : ℝ} (h : t ≤ a) :
    Real.sinh t ≤ Real.exp (t - a) * Real.sinh a := by
  have he : Real.exp ((t - a) + (-a)) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add] at he
  have he' : Real.exp (t - a) * Real.exp a = Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.sinh_eq, Real.sinh_eq, ← mul_div_assoc, mul_sub, he']
  linarith

/-- Initial portions of segments approach one another as their endpoint product grows. -/
private theorem radial (cat : IsCATMinusOne X) {p x y : X} {a b : ℝ → X}
    (ha : IsSegment p x a) (hb : IsSegment p y b) {t : ℝ}
    (ht : 0 ≤ t) (hxt : t ≤ dist p x) (hyt : t ≤ dist p y) :
    Real.cosh (dist (a t) (b t)) - 1 ≤ Real.exp (2 * (t - prod p x y)) := by
  obtain ⟨k, hk, hcos, hcomp⟩ := cat.2 p x y a b ha hb
  have hdiff : Real.cosh (dist x y) - Real.cosh (dist p x - dist p y) =
      (Real.sinh (dist p x) * Real.sinh (dist p y)) * (1 - k) := by
    rw [hcos, Real.cosh_sub]
    ring
  have hcb : Real.cosh (dist x y) ≤ Real.exp (dist x y) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -(dist x y) ≤ dist x y by linarith [dist_nonneg (x := x) (y := y)])]
  have hs := mul_le_mul (sinh_scale hxt) (sinh_scale hyt)
    (Real.sinh_nonneg_iff.mpr ht)
    (mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr dist_nonneg))
  have hm := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hk.2)
  have hm' : Real.sinh t * Real.sinh t * (1 - k) ≤
      Real.exp ((t - dist p x) + (t - dist p y)) *
        (Real.cosh (dist x y) - Real.cosh (dist p x - dist p y)) := by
    rw [Real.exp_add, hdiff]
    convert hm using 1 <;> first | rfl | ring
  have hbnd : Real.cosh (dist x y) - Real.cosh (dist p x - dist p y) ≤
      Real.exp (dist x y) := by
    linarith [Real.one_le_cosh (dist p x - dist p y)]
  calc
    _ ≤ Real.sinh t * Real.sinh t * (1 - k) := by
      have h := hcomp t ⟨ht, hxt⟩ t ⟨ht, hyt⟩
      nlinarith only [h, Real.cosh_sq_sub_sinh_sq t]
    _ ≤ _ := hm'
    _ ≤ Real.exp ((t - dist p x) + (t - dist p y)) * Real.exp (dist x y) :=
      mul_le_mul_of_nonneg_left hbnd (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold prod; ring

private theorem four (cat : IsCATMinusOne X) (p x y z : X) :
    min (prod p x y) (prod p y z) ≤ prod p x z + 2 := by
  let t := min (prod p x y) (prod p y z)
  have ht : 0 ≤ t := le_min (prod_nonneg ..) (prod_nonneg ..)
  have hxy : t ≤ prod p x y := min_le_left ..
  have hyz : t ≤ prod p y z := min_le_right ..
  have hxt := hxy.trans (prod_le p x y)
  have hyt := hyz.trans (prod_le p y z)
  have hzt : t ≤ dist p z := by
    rw [prod_comm p y z] at hyz
    exact hyz.trans (prod_le p z y)
  obtain ⟨a, ha⟩ := cat.1 p x
  obtain ⟨b, hb⟩ := cat.1 p y
  obtain ⟨c, hc⟩ := cat.1 p z
  have small : ∀ d : ℝ, 0 ≤ d → Real.cosh d - 1 ≤ 1 → d ≤ 2 := by
    intro d hd h
    have he' : 4 ≤ Real.exp (2 : ℝ) := by
      have hh : 2 ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have h₂ : 2 ≤ Real.cosh 2 := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-2)]
    have := Real.cosh_le_cosh.mp (show Real.cosh d ≤ Real.cosh 2 by linarith)
    simpa [abs_of_nonneg hd] using this
  have hab := small _ dist_nonneg ((radial cat ha hb ht hxt hyt).trans
    (Real.exp_le_one_iff.mpr (by linarith)))
  have hbc := small _ dist_nonneg ((radial cat hb hc ht hyt hzt).trans
    (Real.exp_le_one_iff.mpr (by linarith)))
  have hax := (seg_dist ha ⟨ht,hxt⟩).2
  have hcz := (seg_dist hc ⟨ht,hzt⟩).2
  have hh := dist_triangle x (a t) z
  rw [dist_comm x (a t), hax] at hh
  have hh' := dist_triangle (a t) (b t) z
  have hh'' := dist_triangle (b t) (c t) z
  change t ≤ _
  unfold prod
  linarith

private theorem bridge (cat : IsCATMinusOne X) {p a b c : X} {M : ℝ}
    (hab : M + 2 < prod p a b) (hac : prod p a c ≤ M) :
    prod p b c ≤ M + 2 := by
  have h := four cat p a b c
  by_contra! hn
  have hlt := lt_min hab hn
  linarith

/-- Large successive orbit segments lose at most twice their overlap and a comparison error. -/
private theorem length_defect (cat : IsCATMinusOne X)
    (I : ∀ g : Γ, Isometry (fun x : X => g • x)) (p : X) (g : Γ) :
    |dist p (g • p) - translationLength (X := X) g| ≤
      2 * prod p (g • p) (g⁻¹ • p) + 4 := by
  let _ : Nonempty X := ⟨p⟩
  have bdd : BddBelow (range (fun x : X => dist x (g • x))) :=
    ⟨0, forall_mem_range.mpr fun _ => dist_nonneg⟩
  have hle : translationLength (X := X) g ≤ dist p (g • p) := ciInf_le bdd p
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  let d := dist p (g • p)
  let a := prod p (g • p) (g⁻¹ • p)
  change d - translationLength (X := X) g ≤ 2 * a + 4
  by_cases hsmall : d ≤ 2 * a + 4
  · have : 0 ≤ translationLength (X := X) g :=
      le_ciInf (fun x : X => dist_nonneg)
    linarith
  push Not at hsmall
  let q := fun n : ℕ => (g ^ n) • p
  have hstep (n : ℕ) : q (n + 1) = g ^ n • (g • p) := by
    simp only [q, pow_succ, mul_smul]
  have hback (n : ℕ) : q n = g ^ (n + 1) • (g⁻¹ • p) := by
    simp only [q, pow_succ, mul_smul, ← mul_smul g g⁻¹, mul_inv_cancel, one_smul]
  have hdist (n : ℕ) : dist (q n) (q (n + 1)) = d := by
    rw [hstep]
    exact (I (g ^ n)).dist_eq p (g • p)
  have hturn (n : ℕ) : prod (q (n + 1)) (q (n + 2)) (q n) = a := by
    calc
      _ = prod (g ^ (n + 1) • p) (g ^ (n + 1) • (g • p))
            (g ^ (n + 1) • (g⁻¹ • p)) := by rw [← hstep (n + 1), ← hback n]
      _ = a := prod_smul I _ _ _ _
  have hnext (n : ℕ) : prod (q n) (q 0) (q (n + 1)) ≤ a + 2 := by
    induction n with
    | zero =>
      have : 0 ≤ a := prod_nonneg ..
      simp [prod]
      linarith
    | succ n ih =>
      have he : prod (q (n + 1)) (q n) (q 0) +
          prod (q n) (q 0) (q (n + 1)) = d := by
        unfold prod
        linarith [hdist n, dist_comm (q (n + 1)) (q n),
          dist_comm (q (n + 1)) (q 0)]
      have hc : a + 2 < prod (q (n + 1)) (q n) (q 0) := by linarith
      exact bridge cat hc (by rw [prod_comm, hturn])
  have hlower (n : ℕ) : (n : ℝ) * (d - 2 * a - 4) ≤ dist p (q n) := by
    induction n with
    | zero => simp [q]
    | succ n ih =>
      have he : q 0 = p := by simp [q]
      have hh := hnext n
      unfold prod at hh
      rw [he, hdist n, dist_comm (q n) p] at hh
      push_cast
      nlinarith
  apply sub_le_iff_le_add.mpr
  have hmin : d - 2 * a - 4 ≤ translationLength (X := X) g := by
    apply le_ciInf
    intro x
    by_contra! hn
    obtain ⟨n, hn'⟩ := exists_nat_gt
      (2 * dist p x / (d - 2 * a - 4 - dist x (g • x)))
    have hmul := (div_lt_iff₀ (show 0 < d - 2 * a - 4 - dist x (g • x) by linarith)).mp hn'
    have hpow (k : ℕ) : dist x (g ^ k • x) ≤ (k : ℝ) * dist x (g • x) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_smul]
        have hh := dist_triangle x (g ^ k • x) (g ^ k • (g • x))
        rw [(I (g ^ k)).dist_eq] at hh
        push_cast
        linarith
    have hh := dist_triangle p x (q n)
    have hh' := dist_triangle x (g ^ n • x) (q n)
    have he : dist (g ^ n • x) (q n) = dist p x := by
      change dist (g ^ n • x) (g ^ n • p) = dist p x
      rw [(I (g ^ n)).dist_eq, dist_comm]
    rw [he] at hh'
    nlinarith [hlower n, hpow n]
  linarith

/-- Combine witnesses for finite sets of corrections into one ultrafilter on the orbit. -/
private theorem escape (cat : IsCATMinusOne X)
    (I : ∀ g : Γ, Isometry (fun x : X => g • x)) (p : X)
    (fail : ¬ ∃ (F : Finset Γ) (D : ℝ), 0 ≤ D ∧
        ∀ γ : Γ, ∃ f ∈ F, |dist p ((γ * f) • p) - translationLength (X := X) (γ * f)| ≤ D) :
    ∃ (U : Ultrafilter (Finset Γ × ℕ)) (x : Finset Γ × ℕ → X),
      (∀ i, ∃ g : Γ, x i = g • p) ∧
      ∀ (h : Γ) (R : ℝ), ∀ᶠ i in (U : Filter (Finset Γ × ℕ)), R ≤ prod p (x i) (h • x i) := by
  classical
  have choose_g (i : Finset Γ × ℕ) : ∃ g : Γ, ∀ f ∈ insert 1 i.1,
      (i.2 : ℝ) < prod p ((g * f) • p) ((g * f)⁻¹ • p) := by
    by_contra! hn
    apply fail
    refine ⟨insert 1 i.1, 2 * (i.2 : ℝ) + 4, by positivity, ?_⟩
    intro g
    obtain ⟨f,hf,h⟩ := hn g
    exact ⟨f,hf,(length_defect cat I p (g*f)).trans (by linarith)⟩
  choose g hg using choose_g
  let U : Ultrafilter (Finset Γ × ℕ) := Ultrafilter.of atTop
  let x : Finset Γ × ℕ → X := fun i => g i • p
  refine ⟨U,x,fun i => ⟨g i,rfl⟩,?_⟩
  intro h R
  obtain ⟨n,hn⟩ := exists_nat_gt (R + 2 * dist p (h • p) + 2)
  apply (Ultrafilter.of_le (f := (atTop : Filter (Finset Γ × ℕ))))
  filter_upwards [eventually_ge_atTop ({h}, n)] with i hi
  have hf : h ∈ insert 1 i.1 := Finset.mem_insert_of_mem (hi.1 (Finset.mem_singleton_self h))
  have h₁ := hg i 1 (Finset.mem_insert_self ..)
  simp only [mul_one] at h₁
  let y := (g i)⁻¹ • p
  have h₂ := hg i h hf
  rw [mul_inv_rev, mul_smul h⁻¹, mul_smul] at h₂
  have he : dist (g i • (h • p)) (x i) = dist p (h • p) := by
    simpa only [x, dist_comm] using (I (g i)).dist_eq (h • p) p
  have h₃ := prod_le_move p (h⁻¹ • y) (g i • (h • p)) (x i)
  rw [he, prod_comm p (h⁻¹ • y) (g i • (h • p)), prod_comm p (h⁻¹ • y) (x i)] at h₃
  have h₄ := prod_base_le p (h⁻¹ • p) (x i) (h⁻¹ • y)
  have hiso : prod (h⁻¹ • p) (x i) (h⁻¹ • y) = prod p (h • x i) y := by
    simpa only [smul_smul, mul_inv_cancel, one_smul] using
      (prod_smul I h (h⁻¹ • p) (x i) (h⁻¹ • y)).symm
  have hinv : dist p (h⁻¹ • p) = dist p (h • p) := by
    simpa only [smul_smul, mul_inv_cancel, one_smul, dist_comm] using
      ((I h).dist_eq p (h⁻¹ • p)).symm
  rw [hiso, hinv] at h₄
  have h₅ := four cat p (x i) y (h • x i)
  rw [prod_comm p y (h • x i)] at h₅
  have hN : (n : ℝ) ≤ (i.2 : ℝ) := by exact_mod_cast hi.2
  have h₆ : R + 2 ≤ min (prod p (x i) y) (prod p (h • x i) y) := by
    change (i.2 : ℝ) < prod p (x i) y at h₁
    change (i.2 : ℝ) < prod p (g i • (h • p)) (h⁻¹ • y) at h₂
    rw [le_min_iff]
    constructor <;> linarith [dist_nonneg (x := p) (y := h • p)]
  linarith

/-- Extract a sequence of orbit points that approach the same direction as the ultrafilter. -/
private theorem orbit_sequence (cat : IsCATMinusOne X)
    (I : ∀ g : Γ, Isometry (fun x : X => g • x)) (p : X)
    {ι : Type*} (U : Ultrafilter ι) (x : ι → X)
    (horbit : ∀ i, ∃ g : Γ, x i = g • p)
    (hfix : ∀ (h : Γ) (R : ℝ), ∀ᶠ i in (U : Filter ι), R ≤ prod p (x i) (h • x i)) :
    ∃ y : ℕ → X,
      (∀ (n m : ℕ), min (n : ℝ) (m : ℝ) - 2 ≤ prod p (y n) (y m)) ∧
      ∀ (h : Γ) (n : ℕ), (n : ℝ) - dist p (h • p) - 4 ≤ prod p (y n) (h • y n) := by
  classical
  have unbounded (R : ℝ) : ∃ h : Γ, R ≤ dist p (h • p) := by
    obtain ⟨i,hi⟩ := (hfix 1 R).exists
    obtain ⟨h,he⟩ := horbit i
    exact ⟨h, by simpa [he, prod] using hi⟩
  have hy (n : ℕ) : ∃ y : X, ∀ᶠ i in (U : Filter ι), (n : ℝ) ≤ prod p (x i) y := by
    obtain ⟨h,hh⟩ := unbounded (2 * (n : ℝ) + 2)
    have H : ∀ᶠ i in (U : Filter ι),
        (n : ℝ) ≤ prod p (x i) (h • p) ∨ (n : ℝ) ≤ prod p (x i) (h⁻¹ • p) := by
      filter_upwards [hfix h (dist p (h • p) + 3)] with i hi
      have h₁ : prod p (h • p) (h • x i) ≤ prod p (x i) (h • p) + 2 := by
        rw [prod_comm p (h • p) (h • x i)]
        apply bridge cat _ le_rfl
        linarith [prod_le p (h • p) (x i), prod_comm p (h • p) (x i)]
      have h₂ := prod_flip I h p (x i)
      rw [prod_comm p (h⁻¹ • p) (x i)] at h₂
      by_contra! hc
      linarith [hc.1, hc.2]
    rcases U.eventually_or.mp H with h₁ | h₂
    · exact ⟨h • p,h₁⟩
    · exact ⟨h⁻¹ • p,h₂⟩
  choose y hy using hy
  refine ⟨y, ?_, ?_⟩
  · intro n m
    obtain ⟨i,hn,hm⟩ := ((hy n).and (hy m)).exists
    have hh := four cat p (y n) (x i) (y m)
    rw [prod_comm p (y n) (x i)] at hh
    linarith [le_trans (min_le_min hn hm) hh]
  · intro h n
    obtain ⟨i,hn,hf⟩ := ((hy n).and (hfix h n)).exists
    have hp := four cat p (y n) (x i) (h • x i)
    rw [prod_comm p (y n) (x i)] at hp
    have hp' : (n : ℝ) - 2 ≤ prod p (y n) (h • x i) := by
      linarith [(le_min hn hf).trans hp]
    have hq := prod_base_le (h • p) p (h • x i) (h • y n)
    rw [prod_smul I] at hq
    have hq' : (n : ℝ) - dist p (h • p) ≤ prod p (h • x i) (h • y n) := by
      linarith [dist_comm p (h • p)]
    have hr := four cat p (y n) (h • x i) (h • y n)
    have hb : (n : ℝ) - dist p (h • p) - 2 ≤
        min (prod p (y n) (h • x i)) (prod p (h • x i) (h • y n)) :=
      le_min (by linarith [dist_nonneg (x := p) (y := h • p)]) (by linarith)
    linarith [hb.trans hr]

private theorem ray_dist (r : Ray X) (t : ℝ≥0) :
    dist (r.val 0) (r.val t) = (t : ℝ) := by
  rw [r.property.dist_eq]
  change |(0 : ℝ) - (t : ℝ)| = (t : ℝ)
  simp

/-- Completeness gives the limiting ray by pointwise limits of the segments from the basepoint. -/
private theorem ray_of_sequence [CompleteSpace X] (cat : IsCATMinusOne X)
    (I : ∀ g : Γ, Isometry (fun x : X => g • x)) (p : X) (y : ℕ → X)
    (hclose : ∀ (n m : ℕ), min (n : ℝ) (m : ℝ) - 2 ≤ prod p (y n) (y m))
    (hfix : ∀ (h : Γ) (n : ℕ), (n : ℝ) - dist p (h • p) - 4 ≤ prod p (y n) (h • y n)) :
    ∃ r : Ray X, FixedRay (Γ := Γ) r := by
  have hlen (n : ℕ) : (n : ℝ) - 2 ≤ dist p (y n) := by
    simpa only [min_self] using (hclose n n).trans (prod_le p (y n) (y n))
  choose a ha using fun n : ℕ => cat.1 p (y n)
  have H (t : ℝ≥0) : CauchySeq (fun n => a n t) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    have hp : 0 < Real.cosh ε - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr he.ne')
    obtain ⟨N,hN⟩ := exists_nat_gt (max ((t : ℝ) + 2)
      ((t : ℝ) + 2 - Real.log (Real.cosh ε - 1) / 2))
    refine ⟨N, fun n hn m hm => ?_⟩
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm' : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hh := hclose n m
    have hh' := (le_min hn' hm').trans (show min (n : ℝ) (m : ℝ) ≤ prod p (y n) (y m) + 2 by linarith)
    have hb₁ := (le_max_left _ _).trans_lt hN
    have hb₂ := (le_max_right _ _).trans_lt hN
    have hn'' : (t : ℝ) ≤ dist p (y n) := by linarith only [hb₁, hn', hlen n]
    have hm'' : (t : ℝ) ≤ dist p (y m) := by linarith only [hb₁, hm', hlen m]
    have hd := radial cat (ha n) (ha m) (t := (t : ℝ)) t.property hn'' hm''
    have hex : Real.exp (2 * ((t : ℝ) - prod p (y n) (y m))) < Real.cosh ε - 1 := by
      conv_rhs => rw [← Real.exp_log hp]
      apply Real.exp_lt_exp.mpr
      linarith
    have hs := Real.cosh_lt_cosh.mp (show Real.cosh (dist (a n t) (a m t)) < Real.cosh ε by linarith only [hd, hex])
    simpa [abs_of_nonneg (dist_nonneg (x := a n t) (y := a m t)), abs_of_pos he] using hs
  choose r hr using fun t : ℝ≥0 => cauchySeq_tendsto_of_complete (H t)
  have risom : Isometry r := by
    apply Isometry.of_dist_eq
    intro s t
    apply tendsto_nhds_unique ((hr s).dist (hr t))
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_gt (max (s : ℝ) (t : ℝ) + 2)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hs := le_max_left (s : ℝ) (t : ℝ)
    have ht := le_max_right (s : ℝ) (t : ℝ)
    exact ((ha n).2.2 s ⟨s.property, by linarith [hlen n]⟩ t
      ⟨t.property, by linarith [hlen n]⟩).symm
  have hr0 : r 0 = p := tendsto_nhds_unique (hr 0)
    (tendsto_const_nhds.congr fun n => (ha n).1.symm)
  let ray : Ray X := ⟨r,risom⟩
  refine ⟨ray, fun h => ⟨3 * dist p (h • p) + 12, fun t => ?_⟩⟩
  let d := dist p (h • p)
  have hd : 0 ≤ d := dist_nonneg
  obtain ⟨N,hN⟩ := exists_nat_gt ((t : ℝ) + d + 4)
  have happ := Metric.tendsto_nhds.mp (hr t) 1 zero_lt_one
  obtain ⟨n,hn,happ'⟩ := ((eventually_ge_atTop N).and happ).exists
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htlen : (t : ℝ) ≤ dist p (y n) := by linarith only [hN, hn', hd, hlen n]
  have hseg := seg_dist (ha n) (t := (t : ℝ)) ⟨t.property, htlen⟩
  have ht : prod p (a n t) (y n) = t := by
    unfold prod
    rw [hseg.1, hseg.2]
    ring
  have hp : (t : ℝ) - 1 ≤ prod p (r t) (y n) := by
    have h := prod_le_move p (y n) (a n t) (r t)
    rw [prod_comm p (y n) (a n t), prod_comm p (y n) (r t), ht] at h
    linarith
  have hq : (t : ℝ) - 1 - d ≤ prod p (h • y n) (h • r t) := by
    have hq' := prod_base_le (h • p) p (h • y n) (h • r t)
    rw [prod_smul I, prod_comm p (y n) (r t), dist_comm (h • p) p] at hq'
    linarith
  have hx : (t : ℝ) ≤ prod p (y n) (h • y n) := by linarith [hfix h n]
  have hh := four cat p (r t) (y n) (h • y n)
  have hlow : (t : ℝ) - 3 ≤ prod p (r t) (h • y n) := by
    linarith [(le_min hp (show (t : ℝ) - 1 ≤ _ by linarith)).trans hh]
  have hh' := four cat p (r t) (h • y n) (h • r t)
  have hlow' : (t : ℝ) - d - 5 ≤ prod p (r t) (h • r t) := by
    have hmin : (t : ℝ) - d - 3 ≤
        min (prod p (r t) (h • y n)) (prod p (h • y n) (h • r t)) :=
      le_min (by linarith) (by linarith)
    linarith [hmin.trans hh']
  have hrt : dist p (r t) = t := by simpa only [ray, hr0] using ray_dist ray t
  have hs : dist p (h • r t) ≤ d + t := by
    simpa only [d, (I h).dist_eq, hrt] using dist_triangle p (h • p) (h • r t)
  change dist (r t) (h • r t) ≤ _
  unfold prod at hlow'
  linarith

private theorem point_prod (p : X) (r : Ray X) (s t : ℝ≥0) (hst : s ≤ t) :
    (s : ℝ) - dist p (r.val 0) ≤ prod p (r.val s) (r.val t) := by
  have hrt : dist (r.val s) (r.val t) = (t : ℝ) - s := by
    rw [r.property.dist_eq]
    change |(s : ℝ) - (t : ℝ)| = (t : ℝ) - s
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hst))]
    ring
  have h₁ := dist_triangle (r.val 0) p (r.val s)
  have h₂ := dist_triangle (r.val 0) p (r.val t)
  rw [ray_dist, dist_comm (r.val 0) p] at h₁ h₂
  unfold prod
  linarith

private theorem asymptotic_of_unbounded (cat : IsCATMinusOne X) (p : X) (r s : Ray X)
    (hu : ∀ R : ℝ, ∃ t : ℝ≥0, R ≤ prod p (r.val t) (s.val t)) :
    Asymptotic r s := by
  let C := dist p (r.val 0)
  let D := dist p (s.val 0)
  have hC : 0 ≤ C := dist_nonneg
  have hD : 0 ≤ D := dist_nonneg
  refine ⟨3 * (C + D) + 8, fun t => ?_⟩
  obtain ⟨u,hu⟩ := hu ((t : ℝ) + C)
  have hdu : dist p (r.val u) ≤ C + u := by
    simpa only [C, ray_dist] using dist_triangle p (r.val 0) (r.val u)
  have htu : t ≤ u := by
    have hh : (t : ℝ) ≤ (u : ℝ) := by
      linarith [prod_le p (r.val u) (s.val u)]
    exact_mod_cast hh
  have hrt := point_prod p r t u htu
  have hst := point_prod p s t u htu
  change (t : ℝ) - C ≤ _ at hrt
  change (t : ℝ) - D ≤ _ at hst
  have h₁ := four cat p (r.val t) (r.val u) (s.val u)
  have h₂ := four cat p (r.val t) (s.val u) (s.val t)
  rw [prod_comm p (s.val u) (s.val t)] at h₂
  have hp : (t : ℝ) - C - 2 ≤ prod p (r.val t) (s.val u) := by
    linarith [(le_min hrt (show (t : ℝ) - C ≤ _ by linarith)).trans h₁]
  have hq : (t : ℝ) - C - D - 4 ≤ prod p (r.val t) (s.val t) := by
    have hm : (t : ℝ) - C - D - 2 ≤
        min (prod p (r.val t) (s.val u)) (prod p (s.val t) (s.val u)) :=
      le_min (by linarith) (by linarith)
    linarith [hm.trans h₂]
  have hr : dist p (r.val t) ≤ C + t := by
    simpa only [C, ray_dist] using dist_triangle p (r.val 0) (r.val t)
  have hs : dist p (s.val t) ≤ D + t := by
    simpa only [D, ray_dist] using dist_triangle p (s.val 0) (s.val t)
  unfold prod at hq
  linarith

/-- Two distinct fixed directions bound the overlap of every orbit step with its inverse. -/
private theorem two_fixed_bound (cat : IsCATMinusOne X)
    (I : ∀ g : Γ, Isometry (fun x : X => g • x)) (p : X) (r s : Ray X)
    (hr : FixedRay (Γ := Γ) r) (hs : FixedRay (Γ := Γ) s)
    (hneq : ¬ Asymptotic r s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : Γ, prod p (h • p) (h⁻¹ • p) ≤ M := by
  classical
  have hb : ∃ B : ℝ, ∀ t : ℝ≥0, prod p (r.val t) (s.val t) ≤ B := by
    by_contra! hu
    exact hneq (asymptotic_of_unbounded cat p r s (fun R => (hu R).imp fun _ h => h.le))
  obtain ⟨B,hB⟩ := hb
  have hB₀ : 0 ≤ B := (prod_nonneg ..).trans (hB 0)
  refine ⟨2 * B + 18, by linarith, fun h => ?_⟩
  let d := dist p (h • p)
  by_cases hsmall : d ≤ 2 * B + 18
  · exact (prod_le ..).trans hsmall
  push Not at hsmall
  obtain ⟨Cr,hCr⟩ := hr h
  obtain ⟨Cs,hCs⟩ := hs h
  let T : ℝ≥0 := ⟨max 0
    (d + B + 10 + dist p (r.val 0) + dist p (s.val 0) + |Cr| + |Cs|),
      le_max_left _ _⟩
  have hT : d + B + 10 + dist p (r.val 0) + dist p (s.val 0) + |Cr| + |Cs| ≤ (T : ℝ) :=
    le_max_right _ _
  have hd : 0 ≤ d := dist_nonneg
  have big (w : Ray X) (C : ℝ)
      (hc : dist (w.val T) (h • w.val T) ≤ C)
      (hT' : d + B + 10 + dist p (w.val 0) + |C| ≤ (T : ℝ)) :
      B + 8 < prod p (w.val T) (h • w.val T) := by
    have h₁ := dist_triangle (w.val 0) p (w.val T)
    rw [ray_dist, dist_comm (w.val 0) p] at h₁
    have h₂ := dist_triangle (h • p) p (h • w.val T)
    rw [(I h).dist_eq, dist_comm (h • p) p] at h₂
    change dist p (w.val T) ≤ d + dist p (h • w.val T) at h₂
    unfold prod
    linarith [le_abs_self C, abs_nonneg C]
  have hR := big r Cr (hCr T) (by linarith [abs_nonneg Cs, dist_nonneg (x := p) (y := s.val 0)])
  have hS := big s Cs (hCs T) (by linarith [abs_nonneg Cr, dist_nonneg (x := p) (y := r.val 0)])
  have hc := bridge cat (show B + 2 < _ by linarith [hR]) (hB T)
  have hc' : prod p (h • s.val T) (h • r.val T) ≤ B + 4 := by
    have hss : B + 2 + 2 < prod p (s.val T) (h • s.val T) := by linarith
    have hsc : prod p (s.val T) (h • r.val T) ≤ B + 2 := by rwa [prod_comm]
    linarith [bridge cat hss hsc]
  have hmin := four cat p (h • s.val T) (h • p) (h • r.val T)
  rw [prod_comm p (h • s.val T) (h • p)] at hmin
  have hmin' : min (prod p (h • p) (h • s.val T)) (prod p (h • p) (h • r.val T)) ≤ B + 6 := by
    linarith
  have finish (v : X) (hv : B + 8 < prod p v (h • v))
      (hl : prod p (h • p) (h • v) ≤ B + 6) :
      prod p (h • p) (h⁻¹ • p) ≤ B + 10 := by
    have hlow : prod p (h • p) v ≤ B + 8 := by
      rw [prod_comm]
      have hv' : B + 6 + 2 < prod p (h • v) v := by
        rw [prod_comm]
        linarith
      have hl' : prod p (h • v) (h • p) ≤ B + 6 := by rwa [prod_comm]
      linarith [bridge cat hv' hl']
    have he := prod_flip I h p v
    have hhigh : B + 8 + 2 < prod p v (h⁻¹ • p) := by
      rw [prod_comm]
      linarith
    rw [prod_comm]
    have hl' : prod p v (h • p) ≤ B + 8 := by rwa [prod_comm]
    linarith [bridge cat hhigh hl']
  rw [min_le_iff] at hmin'
  rcases hmin' with h₁ | h₂
  · exact (finish _ hS h₁).trans (by linarith)
  · exact (finish _ hR h₂).trans (by linarith)

end

end OMA.P_mo_339981

open OMA.S_mo_339981 OMA.P_mo_339981

theorem OMA.solution : type_of% @OMA.S_mo_339981.main := by
  classical
  intro Γ X _ _ _ _ cat I hred p
  by_contra fail
  obtain ⟨U,x,horbit,hfix⟩ := escape cat I p fail
  obtain ⟨y,hclose,hyfix⟩ := orbit_sequence cat I p U x horbit hfix
  obtain ⟨r,hr⟩ := ray_of_sequence cat I p y hclose hyfix
  apply hred
  refine ⟨r,hr,fun s hs => ?_⟩
  by_contra hneq
  obtain ⟨M,hM,hbound⟩ := two_fixed_bound cat I p r s hr hs hneq
  apply fail
  refine ⟨{1},2 * M + 4,by linarith,fun γ => ⟨1, Finset.mem_singleton_self 1,?_⟩⟩
  rw [mul_one]
  exact (length_defect cat I p γ).trans (by linarith [hbound γ])
