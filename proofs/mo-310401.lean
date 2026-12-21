import OMAStatements.S_mo_310401

open MeasureTheory Filter Topology
open scoped BigOperators

namespace OMA.S_mo_310401
namespace Helper

noncomputable section

private def u (t : ℝ) (a : ℤ) : ℝ := t ^ (2 * a - 1 : ℤ)

private lemma u_pos {t : ℝ} (ht : 0 < t) (a : ℤ) : 0 < u t a :=
  zpow_pos ht _

private lemma u_reflect (t : ℝ) (a : ℤ) : u t (1 - a) = (u t a)⁻¹ := by
  unfold u
  rw [show 2 * (1 - a) - 1 = -(2 * a - 1) by ring, zpow_neg]

private lemma weight_reflect (t : ℝ) (a : ℤ) : weight t (1 - a) = -weight t a := by
  unfold weight
  rw [show 2 * (1 - a) - 1 = 1 - 2 * a by ring,
    show 1 - 2 * (1 - a) = 2 * a - 1 by ring, ← neg_sub, inv_neg]

private lemma u_sq_ne_one {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (a : ℤ) :
    u t a ^ 2 ≠ 1 := by
  intro h
  have hp := u_pos h0 a
  have hu : u t a = 1 := by nlinarith
  have hs := zpow_right_strictAnti₀ h0 h1
  have he : t ^ (2 * a - 1 : ℤ) = t ^ (0 : ℤ) := by simpa [u] using hu
  have := hs.injective he
  omega

private lemma weight_eq {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (a : ℤ) :
    weight t a = u t a / (u t a ^ 2 - 1) := by
  have hu := (u_pos h0 a).ne'
  have hd : u t a ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (u_sq_ne_one h0 h1 a)
  have he : u t a - (u t a)⁻¹ ≠ 0 := by
    intro he
    apply hd
    field_simp [hu] at he
    nlinarith
  unfold weight
  rw [show (1 - 2 * a : ℤ) = -(2 * a - 1) by ring, zpow_neg]
  change (u t a - (u t a)⁻¹)⁻¹ = _
  field_simp [hu, hd, he]

private lemma weight_bound {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : ℕ) :
    ‖weight t ((j : ℤ) + 1)‖ ≤ (t / (1 - t ^ 2)) * (t ^ 2) ^ j := by
  let a : ℤ := (j : ℤ) + 1
  have hu : u t a ≤ t := by
    unfold u
    simpa using zpow_right_anti₀ h0 h1.le (show (1 : ℤ) ≤ 2 * a - 1 by dsimp [a]; omega)
  have hp := u_pos h0 a
  have hd : 0 < 1 - t ^ 2 := by nlinarith
  have hs : u t a ^ 2 ≤ t ^ 2 := by nlinarith
  have hu' : 0 < 1 - u t a ^ 2 := by linarith
  have he : u t a = t * (t ^ 2) ^ j := by
    unfold u
    rw [show 2 * a - 1 = 1 + (2 : ℤ) * (j : ℤ) by dsimp [a]; ring,
      zpow_add₀ h0.ne', zpow_mul, zpow_one, zpow_natCast]
    norm_num
  change ‖weight t a‖ ≤ _
  rw [weight_eq h0 h1, Real.norm_eq_abs, abs_div, abs_of_pos hp,
    abs_of_neg (show u t a ^ 2 - 1 < 0 by linarith), neg_sub]
  calc
    u t a / (1 - u t a ^ 2) ≤ u t a / (1 - t ^ 2) :=
      div_le_div_of_nonneg_left hp.le hd (by linarith)
    _ = _ := by rw [he]; ring

private lemma weight_summable {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Summable fun a : ℤ => ‖weight t a‖ := by
  have hs : Summable fun j : ℕ => ‖weight t ((j : ℤ) + 1)‖ :=
    ((summable_geometric_of_lt_one (show 0 ≤ t ^ 2 by positivity)
      (show t ^ 2 < 1 by nlinarith)).mul_left (t / (1 - t ^ 2))).of_nonneg_of_le
        (fun _ => norm_nonneg _) (weight_bound h0 h1)
  have hn : Summable fun j : ℕ => ‖weight t (-(j : ℤ))‖ := by
    convert hs using 1
    ext j
    rw [show -(j : ℤ) = 1 - ((j : ℤ) + 1) by ring, weight_reflect, norm_neg]
  apply summable_int_iff_summable_nat_and_neg.mpr
  refine ⟨?_, hn⟩
  exact (summable_nat_add_iff 1).mp (by simpa using hs)

private def step (a : ℤ) : ℝ := if 1 ≤ a then 1 else 0

private def F (t : ℝ) (a : ℤ) : ℝ := (1 - u t a ^ 2)⁻¹

private lemma F_reflect {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (a : ℤ) :
    F t (1 - a) = 1 - F t a := by
  have hn := (u_pos h0 a).ne'
  have hd : 1 - u t a ^ 2 ≠ 0 := sub_ne_zero.mpr (u_sq_ne_one h0 h1 a).symm
  have hd'' : u t a ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (u_sq_ne_one h0 h1 a)
  have he : 1 - (u t a)⁻¹ ^ 2 = (u t a ^ 2 - 1) / u t a ^ 2 := by
    field_simp [hn]
  unfold F
  rw [u_reflect, he, inv_div]
  field_simp [hd, hd'']
  ring

private lemma F_step_summable {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Summable fun a : ℤ => F t a - step a := by
  apply (weight_summable h0 h1).of_norm_bounded
  have bound : ∀ a : ℤ, 1 ≤ a → ‖F t a - step a‖ ≤ ‖weight t a‖ := by
    intro a ha
    have hu := u_pos h0 a
    have hlt : u t a < 1 := zpow_lt_one₀ h0 h1 (by omega)
    have hd : 1 - u t a ^ 2 ≠ 0 := sub_ne_zero.mpr (u_sq_ne_one h0 h1 a).symm
    have hd' : u t a ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (u_sq_ne_one h0 h1 a)
    have hid : F t a - step a = -u t a * weight t a := by
      simp only [step, if_pos ha, F, weight_eq h0 h1]
      field_simp [hd, hd']
      ring
    rw [hid, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos hu]
    exact mul_le_of_le_one_left (norm_nonneg _) hlt.le
  intro a
  by_cases ha : 1 ≤ a
  · exact bound a ha
  · have hb : 1 ≤ 1 - a := by omega
    have he : F t (1 - a) - step (1 - a) = -(F t a - step a) := by
      simp [F_reflect h0 h1, step, ha, hb]
    simpa only [he, weight_reflect, norm_neg] using bound (1 - a) hb

private lemma shift_sum (f : ℤ → ℝ) (m : ℤ) :
    (∑' a : ℤ, f (a - m)) = ∑' a : ℤ, f a :=
  (Equiv.addRight (-m)).tsum_eq f

private lemma shift_summable {f : ℤ → ℝ} (hf : Summable f) (m : ℤ) :
    Summable fun a : ℤ => f (a - m) :=
  (Equiv.addRight (-m)).summable_iff.mpr hf

private lemma step_diff_one : HasSum (fun a : ℤ => step a - step (a - 1)) 1 := by
  convert (hasSum_ite_eq (1 : ℤ) (1 : ℝ)) using 1
  ext a
  unfold step
  split_ifs <;> first | omega | norm_num

private lemma step_diff (m : ℤ) : HasSum (fun a : ℤ => step a - step (a - m)) (m : ℝ) := by
  have hadd (i j : ℤ)
      (hi : HasSum (fun a : ℤ => step a - step (a - i)) (i : ℝ))
      (hj : HasSum (fun a : ℤ => step a - step (a - j)) (j : ℝ)) :
      HasSum (fun a : ℤ => step a - step (a - (i + j))) ((i + j : ℤ) : ℝ) := by
    have hj' := (Equiv.addRight (-i)).hasSum_iff.mpr hj
    rw [Int.cast_add]
    convert hi.add hj' using 1
    ext a
    change step a - step (a - (i + j)) =
      step a - step (a - i) + (step (a + -i) - step (a + -i - j))
    rw [show a + -i = a - i by ring, show a - (i + j) = a - i - j by ring]
    ring
  have hn : HasSum (fun a : ℤ => step a - step (a - (-1))) ((-1 : ℤ) : ℝ) := by
    have hh := ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr step_diff_one).neg
    have he : (fun a : ℤ => step a - step (a - (-1))) =
        (fun a : ℤ => -(step (a + 1) - step (a + 1 - 1))) := by
      funext a
      rw [show a - (-1) = a + 1 by ring, add_sub_cancel_right]
      ring
    rw [he]
    simpa [Function.comp_def] using hh
  induction m using Int.induction_on with
  | zero => simp
  | succ i hi => simpa using hadd i 1 hi (by simpa using step_diff_one)
  | pred i hi => simpa [sub_eq_add_neg] using hadd (-(i : ℤ)) (-1) hi hn

private lemma F_diff {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (m : ℤ) :
    HasSum (fun a : ℤ => F t a - F t (a - m)) (m : ℝ) := by
  let f : ℤ → ℝ := fun a => F t a - step a
  have hf : Summable f := F_step_summable h0 h1
  have hh := hf.hasSum.sub (shift_summable hf m).hasSum
  rw [shift_sum, sub_self] at hh
  have he : (fun a : ℤ => F t a - F t (a - m)) =
      (fun a : ℤ => (f a - f (a - m)) + (step a - step (a - m))) := by
    funext a
    dsimp [f]
    ring
  rw [he]
  simpa only [zero_add] using hh.add (step_diff m)

private lemma weight_le_total {t : ℝ} (hw : Summable fun a : ℤ => ‖weight t a‖) (a : ℤ) :
    ‖weight t a‖ ≤ ∑' b : ℤ, ‖weight t b‖ :=
  hw.le_tsum a (fun _ _ => norm_nonneg _)

private lemma convolution_term {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (a m : ℤ) (hm : m ≠ 0) :
    weight t a * weight t (m + 1 - a) =
      (t ^ (2 * m : ℤ) / (1 - t ^ (4 * m : ℤ))) * (F t a - F t (a - m)) := by
  have hq : t ^ (4 * m : ℤ) ≠ 1 := by
    intro he
    have he' : t ^ (4 * m : ℤ) = t ^ (0 : ℤ) := by simpa using he
    have := (zpow_right_strictAnti₀ h0 h1).injective he'
    omega
  have hp : u t a = t ^ (2 * m : ℤ) * u t (a - m) := by
    unfold u
    rw [← zpow_add₀ h0.ne']
    congr 1
    ring
  have hqq : t ^ (4 * m : ℤ) = (t ^ (2 * m : ℤ)) ^ 2 := by
    rw [show 4 * m = (2 * m) * 2 by ring, zpow_mul]
    rfl
  have ha := u_sq_ne_one h0 h1 a
  have hb := u_sq_ne_one h0 h1 (a - m)
  rw [show m + 1 - a = 1 - (a - m) by ring, weight_reflect]
  simp only [weight_eq h0 h1, F]
  rw [hp] at ha ⊢
  rw [hqq]
  rw [hqq] at hq
  generalize t ^ (2 * m : ℤ) = q at hq ha ⊢
  generalize u t (a - m) = v at ha hb ⊢
  simp only [mul_pow] at ha ⊢
  field_simp [sub_ne_zero.mpr ha, sub_ne_zero.mpr ha.symm, sub_ne_zero.mpr hb,
    sub_ne_zero.mpr hb.symm, sub_ne_zero.mpr hq.symm]
  ring

private lemma convolution {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (m : ℤ) :
    (∑' a : ℤ, weight t a * weight t (m + 1 - a)) = coefficient t m := by
  by_cases hm : m = 0
  · subst m
    simp [coefficient, zeroCoefficient, weight_reflect, ← pow_two, tsum_neg]
  · simp only [coefficient, if_neg hm, convolution_term h0 h1 _ _ hm]
    rw [tsum_mul_left, (F_diff h0 h1 m).tsum_eq]
    ring

private lemma norm_prod_summable {R : Type*} [NormedRing R]
    {α β : Type*} {f : α → R} {g : β → R}
    (hf : Summable fun a => ‖f a‖) (hg : Summable fun b => ‖g b‖) :
    Summable fun z : α × β => ‖f z.1 * g z.2‖ :=
  (hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _)

private lemma pi_summable {R : Type*} [NormedCommRing R] {n : ℕ} {α : Fin n → Type*}
    (f : ∀ i, α i → R) (hf : ∀ i, Summable fun a => ‖f i a‖) :
    Summable fun x : ∀ i, α i => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    have : Finite (∀ i, α i) := Finite.of_injective (fun _ => ()) (by
      intro x y _
      funext i
      exact i.elim0)
    exact Summable.of_finite
  | succ n ih =>
    let e := Fin.consEquiv α
    apply e.summable_iff.mp
    convert norm_prod_summable (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ)) using 1
    funext z
    simp [e, Fin.prod_univ_succ]

private lemma pi_tsum {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {n : ℕ} {α : Fin n → Type*}
    (f : ∀ i, α i → R) (hf : ∀ i, Summable fun a => ‖f i a‖) :
    (∑' x : ∀ i, α i, ∏ i, f i (x i)) = ∏ i, ∑' a, f i a := by
  induction n with
  | zero =>
    have : Unique (∀ i, α i) := ⟨⟨fun i => i.elim0⟩, fun x => by
      funext i
      exact i.elim0⟩
    simp
  | succ n ih =>
    rw [← (Fin.consEquiv α).tsum_eq, Fin.prod_univ_succ, ← ih (fun i => f i.succ) (fun i => hf i.succ),
      tsum_mul_tsum_of_summable_norm (hf 0)
        (pi_summable (fun i : Fin n => f i.succ) (fun i => hf i.succ))]
    apply tsum_congr
    intro z
    simp [Fin.prod_univ_succ]

private def quadWeight (t : ℝ) (x : Quad) : ℝ :=
  weight t x.1 * weight t x.2.1 * weight t x.2.2.1 * weight t x.2.2.2

private lemma quad_summable {t : ℝ} (hw : Summable fun a : ℤ => ‖weight t a‖) :
    Summable fun q : Quad => ‖quadWeight t q‖ := by
  simpa only [quadWeight, norm_mul, mul_assoc] using
    (norm_prod_summable hw (norm_prod_summable hw (norm_prod_summable hw hw)))

private lemma fourier_summable {t : ℝ} (hw : Summable fun a : ℤ => ‖weight t a‖)
    {n : ℕ} (p : Fin n → Fin n) : Summable fun x => ‖fourierTerm t p x‖ := by
  classical
  have hs := pi_summable (fun _ : Fin n => quadWeight t) (fun _ => quad_summable hw)
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro x
  by_cases hx : constrained p x
  · simp [fourierTerm, hx, quadWeight]
  · simpa only [fourierTerm, if_neg hx, norm_zero] using
      (norm_nonneg (∏ i, quadWeight t (x i)))

private lemma fubini {α β : Type*} {f : α × β → ℝ}
    (hf : Summable fun z => ‖f z‖) :
    (∀ a, Summable fun b => ‖f (a, b)‖) ∧
    (Summable fun a => ‖∑' b, f (a, b)‖) ∧
    (∑' z, f z) = ∑' a, ∑' b, f (a, b) := by
  have h := (summable_prod_of_nonneg (f := fun z => ‖f z‖) (fun _ => norm_nonneg _)).mp hf
  exact ⟨h.1, h.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => norm_tsum_le_tsum_norm (h.1 a)),
    hf.of_norm.tsum_prod' (fun a => (h.1 a).of_norm)⟩

private def localTerm (t : ℝ) (r s : ℤ) (z : ℤ × ℤ) : ℝ :=
  quadWeight t (z.2, r - 2 * z.1 - s + 2 - z.2, z.1 + s, z.1)

private lemma local_summable {t : ℝ} (hw : Summable fun a : ℤ => ‖weight t a‖) (r s : ℤ) :
    Summable fun z => ‖localTerm t r s z‖ := by
  let c := ∑' b : ℤ, ‖weight t b‖
  refine ((norm_prod_summable hw hw).mul_right (c * c)).of_nonneg_of_le
    (fun _ => norm_nonneg _) ?_
  intro z
  simp only [localTerm, quadWeight, norm_mul]
  calc
    _ ≤ ‖weight t z.2‖ * c * c * ‖weight t z.1‖ := by
      gcongr <;> apply weight_le_total hw
    _ = _ := by ring

private lemma local_inner {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (r s d : ℤ) :
    (∑' a : ℤ, localTerm t r s (d, a)) =
      coefficient t (r - 2 * d - s + 1) * weight t (d + s) * weight t d := by
  simp only [localTerm, quadWeight]
  rw [tsum_mul_right, tsum_mul_right]
  rw [show r - 2 * d - s + 2 = r - 2 * d - s + 1 + 1 by ring,
    convolution h0 h1 (r - 2 * d - s + 1)]

private def walkEquiv {n : ℕ} (p : Fin n → Fin n) :
    ((Fin n → ℤ) × (Fin n → ℤ × ℤ)) ≃ {x : Fin n → Quad // constrained p x} where
  toFun z := ⟨fun i => ((z.2 i).2, z.1 (p i) - 2 * (z.2 i).1 - z.1 i + 2 - (z.2 i).2,
      (z.2 i).1 + z.1 i, (z.2 i).1), by
    intro i
    dsimp
    ring⟩
  invFun x := (fun i => (x.val i).2.2.1 - (x.val i).2.2.2,
    fun i => ((x.val i).2.2.2, (x.val i).1))
  left_inv z := by
    rcases z with ⟨m, v⟩
    apply Prod.ext
    · funext i
      dsimp
      ring
    · rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    have hi := x.property i
    dsimp
    congr 1
    apply Prod.ext
    · dsimp
      linarith
    · apply Prod.ext
      · dsimp
        ring
      · rfl

set_option maxHeartbeats 800000 in
private lemma walk_sum {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {n : ℕ} (p : Fin n → Fin n) :
    (∀ r s : ℤ, Summable fun d =>
      ‖coefficient t (r - 2 * d - s + 1) * weight t (d + s) * weight t d‖) ∧
    (Summable fun m : Fin n → ℤ => ‖∏ i, transition t (m (p i)) (m i)‖) ∧
    (∑' x, fourierTerm t p x) =
      (∑' m : Fin n → ℤ, ∏ i, transition t (m (p i)) (m i)) := by
  classical
  have hw := weight_summable h0 h1
  let f : (Fin n → ℤ) × (Fin n → ℤ × ℤ) → ℝ :=
    fun z => ∏ i, localTerm t (z.1 (p i)) (z.1 i) (z.2 i)
  have hloc (r s : ℤ) := fubini (local_summable hw r s)
  have ht (r s : ℤ) : (∑' z, localTerm t r s z) = transition t r s := by
    rw [(hloc r s).2.2]
    exact tsum_congr fun d => local_inner h0 h1 r s d
  have hf : Summable (fun z => ‖f z‖) := by
    have hs := (pi_summable (fun _ : Fin n => quadWeight t) (fun _ => quad_summable hw)).subtype
      (constrained p)
    apply (walkEquiv p).summable_iff.mpr at hs
    exact hs
  have he (m : Fin n → ℤ) : (∑' v, f (m, v)) = ∏ i, transition t (m (p i)) (m i) := by
    dsimp [f]
    rw [pi_tsum (fun i z => localTerm t (m (p i)) (m i) z)
      (fun i => local_summable hw (m (p i)) (m i))]
    exact Finset.prod_congr rfl fun i _ => ht _ _
  refine ⟨fun r s => ?_, ?_, ?_⟩
  · simpa only [local_inner h0 h1] using (hloc r s).2.1
  · simpa only [he] using (fubini hf).2.1
  · calc
      (∑' x, fourierTerm t p x) =
          ∑' x : {x : Fin n → Quad // constrained p x}, ∏ i, quadWeight t (x.val i) := by
        calc
          _ = ∑' x, Set.indicator {x | constrained p x} (fun x => ∏ i, quadWeight t (x i)) x := by
            apply tsum_congr
            intro x
            by_cases hx : constrained p x <;> simp [hx, Set.indicator, fourierTerm, quadWeight]
          _ = _ := (tsum_subtype {x | constrained p x} (fun x => ∏ i, quadWeight t (x i))).symm
      _ = ∑' z, f z := ((walkEquiv p).tsum_eq _).symm
      _ = ∑' m : Fin n → ℤ, ∏ i, transition t (m (p i)) (m i) := by
        rw [(fubini hf).2.2]
        exact tsum_congr he

private def phase (v : ℝ) : ℂ := Complex.exp ((v : ℂ) * Complex.I)

private lemma phase_add (v w : ℝ) : phase (v + w) = phase v * phase w := by
  simp [phase, add_mul, Complex.exp_add]

private lemma phase_norm (v : ℝ) : ‖phase v‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I v

private def halfTerm (t x : ℝ) (a : ℤ) : ℂ := (weight t a : ℂ) * halfMode a x

private lemma half_norm (t x : ℝ) (a : ℤ) : ‖halfTerm t x a‖ = ‖weight t a‖ := by
  change ‖(weight t a : ℂ) * phase (((a : ℝ) - 1 / 2) * x)‖ = _
  rw [norm_mul, phase_norm, mul_one, Complex.norm_real]

private lemma sn_odd (t x : ℝ) : jacobiSnScaled t (-x) = -jacobiSnScaled t x := by
  let e : ℤ ≃ ℤ :=
    ⟨fun a => 1 - a, fun a => 1 - a, fun a => by ring, fun a => by ring⟩
  have he (a : ℤ) : halfMode (e a) (-x) = halfMode a x := by
    unfold halfMode
    congr 2
    change (((((1 - a : ℤ) : ℝ) - 1 / 2) * -x : ℝ) : ℂ) =
      (((((a : ℤ) : ℝ) - 1 / 2) * x : ℝ) : ℂ)
    push_cast
    ring
  unfold jacobiSnScaled snModes
  rw [← e.tsum_eq (fun a => (weight t a : ℂ) * halfMode a (-x))]
  simp only [he]
  have hw (a : ℤ) : weight t (e a) = -weight t a := weight_reflect t a
  simp only [hw, Complex.ofReal_neg, neg_mul, tsum_neg, mul_neg]

private lemma rho_neg_left (t x y : ℝ) : rho t (-x) y = rho t x y := by
  unfold rho
  rw [show -x + y = -(x - y) by ring, show -x - y = -(x + y) by ring]
  simp only [sn_odd]
  ring

private lemma rho_neg_right (t x y : ℝ) : rho t x (-y) = rho t x y := by
  unfold rho
  rw [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

private def own (q : Quad) : ℤ := q.1 + q.2.1 + q.2.2.1 + q.2.2.2 - 2

private def diff (q : Quad) : ℤ := q.2.2.1 - q.2.2.2

private def freq {n : ℕ} (p : Fin n → Fin n) (q : Fin n → Quad) (i : Fin n) : ℤ :=
  own (q i) - diff (q (p i))

private def site (t x y : ℝ) (q : Quad) : ℂ :=
  (quadWeight t q : ℂ) * phase ((own q : ℝ) * x + (diff q : ℝ) * y)

private lemma site_norm (t x y : ℝ) (q : Quad) : ‖site t x y q‖ = ‖quadWeight t q‖ := by
  simp [site, phase_norm]

private lemma site_eq (t x y : ℝ) (q : Quad) :
    site t x y q =
      halfTerm t x q.1 * (halfTerm t x q.2.1 *
        (halfTerm t (x + y) q.2.2.1 * halfTerm t (x - y) q.2.2.2)) := by
  simp only [site, halfTerm, quadWeight, Complex.ofReal_mul]
  change _ = (weight t q.1 : ℂ) * phase (((q.1 : ℝ) - 1 / 2) * x) *
    ((weight t q.2.1 : ℂ) * phase (((q.2.1 : ℝ) - 1 / 2) * x) *
      ((weight t q.2.2.1 : ℂ) * phase (((q.2.2.1 : ℝ) - 1 / 2) * (x + y)) *
        ((weight t q.2.2.2 : ℂ) * phase (((q.2.2.2 : ℝ) - 1 / 2) * (x - y)))))
  have he : phase ((own q : ℝ) * x + (diff q : ℝ) * y) =
      phase (((q.1 : ℝ) - 1 / 2) * x) * (phase (((q.2.1 : ℝ) - 1 / 2) * x) *
        (phase (((q.2.2.1 : ℝ) - 1 / 2) * (x + y)) *
          phase (((q.2.2.2 : ℝ) - 1 / 2) * (x - y)))) := by
    simp only [← phase_add]
    congr 1
    simp only [own, diff, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    ring
  rw [he]
  ring

private lemma site_tsum {t : ℝ} (hw : Summable fun a : ℤ => ‖weight t a‖) (x y : ℝ) :
    snModes t x * (snModes t x * (snModes t (x + y) * snModes t (x - y))) =
      ∑' q, site t x y q := by
  have hs (v : ℝ) : Summable fun a => ‖halfTerm t v a‖ := by
    simpa only [half_norm] using hw
  change (∑' a, halfTerm t x a) * ((∑' a, halfTerm t x a) *
    ((∑' a, halfTerm t (x + y) a) * (∑' a, halfTerm t (x - y) a))) = _
  rw [tsum_mul_tsum_of_summable_norm (hs (x + y)) (hs (x - y)),
    tsum_mul_tsum_of_summable_norm (hs x) (norm_prod_summable (hs (x + y)) (hs (x - y))),
    tsum_mul_tsum_of_summable_norm (hs x)
      (norm_prod_summable (hs x) (norm_prod_summable (hs (x + y)) (hs (x - y))))]
  exact tsum_congr fun q => (site_eq t x y q).symm

private def scalar (t : ℝ) : ℂ := 2 / (thetaTwo t : ℂ) ^ 2

private lemma rho_series {t : ℝ} (hw : Summable fun a : ℤ => ‖weight t a‖) (x y : ℝ) :
    rho t x y = scalar t ^ 4 * ∑' q, site t x y q := by
  rw [← site_tsum hw]
  unfold rho jacobiSnScaled
  have h : (2 * Complex.I / (thetaTwo t : ℂ) ^ 2) = scalar t * Complex.I := by
    unfold scalar
    ring
  have hi : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  rw [h]
  calc
    _ = (scalar t ^ 4 * (snModes t x * (snModes t x *
        (snModes t (x + y) * snModes t (x - y))))) * Complex.I ^ 4 := by ring
    _ = _ := by rw [hi, mul_one]

private def totalWeight {n : ℕ} (t : ℝ) (q : Fin n → Quad) : ℝ :=
  ∏ i, quadWeight t (q i)

private def expTerm {n : ℕ} (t : ℝ) (p : Fin n → Fin n)
    (q : Fin n → Quad) (x : Fin n → ℝ) : ℂ :=
  (totalWeight t q : ℂ) * ∏ i, phase ((freq p q i : ℝ) * x i)

private lemma expTerm_norm {n : ℕ} (t : ℝ) (p : Fin n → Fin n)
    (q : Fin n → Quad) (x : Fin n → ℝ) : ‖expTerm t p q x‖ = ‖totalWeight t q‖ := by
  simp [expTerm, norm_prod, phase_norm]

private lemma phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  simp only [phase, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

private lemma site_prod {n : ℕ} (t : ℝ) (p : Equiv.Perm (Fin n)) (q : Fin n → Quad)
    (x : Fin n → ℝ) :
    (∏ i, site t (x i) (-x (p.symm i)) (q i)) = expTerm t p q x := by
  simp only [site, expTerm, Finset.prod_mul_distrib, totalWeight, Complex.ofReal_prod]
  congr 1
  rw [← phase_sum, ← phase_sum]
  congr 1
  have h := p.bijective.sum_comp (fun i => (diff (q i) : ℝ) * x (p.symm i))
  simp only [Equiv.symm_apply_apply] at h
  simp only [mul_neg, ← sub_eq_add_neg, freq, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  linarith

private def kernel {n : ℕ} (t : ℝ) (p : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : ℂ :=
  ∏ i, rho t (x i) (x (p.symm i))

private lemma kernel_exp {n : ℕ} {t : ℝ} (hw : Summable fun a : ℤ => ‖weight t a‖)
    (p : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    kernel t p x = scalar t ^ (4 * n) * ∑' q, expTerm t p q x := by
  unfold kernel
  simp only [← rho_neg_right t (x _) (x (p.symm _)), rho_series hw, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul]
  rw [← pi_tsum (fun i => site t (x i) (-x (p.symm i)))
    (fun i => by simpa only [site_norm] using quad_summable hw)]
  congr 1
  exact tsum_congr fun q => site_prod t p q x

private def signed (b : Bool) (x : ℝ) : ℝ := if b then -x else x

private lemma rho_signed (t : ℝ) (b c : Bool) (x y : ℝ) :
    rho t (signed b x) (signed c y) = rho t x y := by
  cases b <;> cases c <;> simp [signed, rho_neg_left, rho_neg_right]

private def cosMode (k : ℤ) (x : ℝ) : ℂ := (Real.cos ((k : ℝ) * x) : ℂ)

private lemma cosMode_sum (k : ℤ) (x : ℝ) :
    (∑ b : Bool, (2 : ℂ)⁻¹ * phase ((k : ℝ) * signed b x)) = cosMode k x := by
  rw [Fintype.sum_bool]
  simp only [signed, Bool.false_eq_true, if_false, if_true, mul_neg,
    phase, Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    cosMode, Complex.ofReal_cos]
  ring

private def cosTerm {n : ℕ} (t : ℝ) (p : Fin n → Fin n)
    (q : Fin n → Quad) (x : Fin n → ℝ) : ℂ :=
  (totalWeight t q : ℂ) * ∏ i, cosMode (freq p q i) (x i)

private def avg (n : ℕ) : ℂ := ∏ _ : Fin n, (2 : ℂ)⁻¹

private lemma avg_sum (n : ℕ) : (∑ _ : Fin n → Bool, avg n) = 1 := by
  unfold avg
  rw [← Fintype.prod_sum (fun (_ : Fin n) (_ : Bool) => (2 : ℂ)⁻¹)]
  simp

private lemma cosTerm_sum {n : ℕ} (t : ℝ) (p : Fin n → Fin n)
    (q : Fin n → Quad) (x : Fin n → ℝ) :
    (∑ e : Fin n → Bool, avg n * expTerm t p q (fun i => signed (e i) (x i))) =
      cosTerm t p q x := by
  simp only [expTerm, cosTerm, ← cosMode_sum, Fintype.prod_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.prod_mul_distrib]
  unfold avg
  ring

private lemma kernel_cos {n : ℕ} {t : ℝ} (hw : Summable fun a : ℤ => ‖weight t a‖)
    (p : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    kernel t p x = scalar t ^ (4 * n) * ∑' q, cosTerm t p q x := by
  classical
  have he (e : Fin n → Bool) : kernel t p (fun i => signed (e i) (x i)) = kernel t p x := by
    simp only [kernel, rho_signed]
  have hs (e : Fin n → Bool) : Summable fun q =>
      avg n * expTerm t p q (fun i => signed (e i) (x i)) := by
    apply Summable.of_norm
    simp only [norm_mul, expTerm_norm]
    exact (pi_summable (fun _ : Fin n => quadWeight t)
      (fun _ => quad_summable hw)).mul_left _
  calc
    _ = ∑ e : Fin n → Bool, avg n * kernel t p (fun i => signed (e i) (x i)) := by
      simp only [he, ← Finset.sum_mul, avg_sum, one_mul]
    _ = scalar t ^ (4 * n) *
        ∑ e : Fin n → Bool, ∑' q, avg n * expTerm t p q (fun i => signed (e i) (x i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [kernel_exp hw, tsum_mul_left]
      ring
    _ = _ := by
      rw [← Summable.tsum_finsetSum (fun e _ => hs e)]
      congr 1
      exact tsum_congr fun q => cosTerm_sum t p q x

private lemma cosMode_integral (b : ℝ) (hb : 0 ≤ b) (h : ∀ k : ℤ, Real.sin ((k : ℝ) * b) = 0)
    (k : ℤ) :
    (∫ x, cosMode k x ∂volume.restrict (Set.Ioc 0 b)) = if k = 0 then (b : ℂ) else 0 := by
  unfold cosMode
  rw [integral_complex_ofReal, ← intervalIntegral.integral_of_le hb]
  by_cases hk : k = 0
  · subst k
    simp
  · rw [if_neg hk]
    have hn : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [intervalIntegral.integral_comp_mul_left Real.cos hn, integral_cos, mul_zero,
      Real.sin_zero, h k]
    simp

private lemma cosTerm_norm {n : ℕ} (t : ℝ) (p : Fin n → Fin n)
    (q : Fin n → Quad) (x : Fin n → ℝ) : ‖cosTerm t p q x‖ ≤ ‖totalWeight t q‖ := by
  rw [cosTerm, norm_mul, Complex.norm_real, norm_prod]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  simpa only [cosMode, Complex.norm_real, Real.norm_eq_abs] using
    Real.abs_cos_le_one ((freq p q i : ℝ) * x i)

private lemma cosTerm_continuous {n : ℕ} (t : ℝ) (p : Fin n → Fin n)
    (q : Fin n → Quad) : Continuous (cosTerm t p q) := by
  unfold cosTerm cosMode
  fun_prop

private lemma cosTerm_integral {n : ℕ} (t : ℝ) (p : Fin n → Fin n)
    (b : ℝ) (hb : 0 ≤ b) (h : ∀ k : ℤ, Real.sin ((k : ℝ) * b) = 0)
    (q : Fin n → Quad) :
    (∫ x, cosTerm t p q x ∂boxMeasure n b) = (b : ℂ) ^ n * (fourierTerm t p q : ℂ) := by
  classical
  unfold cosTerm boxMeasure
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  simp only [cosMode_integral b hb h]
  have he (i : Fin n) : freq p q i = 0 ↔
      (q i).1 + (q i).2.1 + (q i).2.2.1 + (q i).2.2.2 =
        (q (p i)).2.2.1 - (q (p i)).2.2.2 + 2 := by
    unfold freq own diff
    omega
  by_cases hc : constrained p q
  · have hh (i : Fin n) : freq p q i = 0 := (he i).mpr (hc i)
    simp [hh, fourierTerm, hc, totalWeight, quadWeight, mul_comm]
  · have hh : ∃ i, freq p q i ≠ 0 := by
      by_contra! hh
      exact hc fun i => (he i).mp (hh i)
    obtain ⟨i, hi⟩ := hh
    have hz : (∏ j : Fin n, if freq p q j = 0 then (b : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    simp [hz, fourierTerm, hc]

private lemma kernel_integral {n : ℕ} {t : ℝ} (hw : Summable fun a : ℤ => ‖weight t a‖)
    (p : Equiv.Perm (Fin n)) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ k : ℤ, Real.sin ((k : ℝ) * b) = 0) :
    (∫ x, kernel t p x ∂boxMeasure n b) =
      (b : ℂ) ^ n * scalar t ^ (4 * n) * (∑' q, fourierTerm t p q : ℝ) := by
  let μ := boxMeasure n b
  let : IsFiniteMeasure μ := by
    dsimp [μ, boxMeasure]
    infer_instance
  have hi (q : Fin n → Quad) : Integrable (cosTerm t p q) μ :=
    Integrable.of_bound (cosTerm_continuous t p q).aestronglyMeasurable _
      (Filter.Eventually.of_forall (cosTerm_norm t p q))
  have hs : Summable fun q => ∫ x, ‖cosTerm t p q x‖ ∂μ := by
    have hw' : Summable fun q : Fin n → Quad => ‖totalWeight t q‖ :=
      pi_summable (fun _ : Fin n => quadWeight t) (fun _ => quad_summable hw)
    refine (hw'.mul_right (μ Set.univ).toReal).of_nonneg_of_le
      (fun q => integral_nonneg fun _ => norm_nonneg _) ?_
    intro q
    calc
      _ ≤ ∫ _ : Fin n → ℝ, ‖totalWeight t q‖ ∂μ :=
        integral_mono (hi q).norm (integrable_const _) (cosTerm_norm t p q)
      _ = _ := by simp [measureReal_def, mul_comm]
  change (∫ x, kernel t p x ∂μ) = _
  simp only [kernel_cos hw, integral_const_mul,
    ← integral_tsum_of_summable_integral_norm hi hs]
  have he (q : Fin n → Quad) : (∫ x, cosTerm t p q x ∂μ) =
      (b : ℂ) ^ n * (fourierTerm t p q : ℂ) := cosTerm_integral t p b hb h q
  simp only [he, tsum_mul_left, ← Complex.ofReal_tsum]
  ring

private def prev (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun i := i - 1
  invFun i := i + 1
  left_inv i := sub_add_cancel i 1
  right_inv i := add_sub_cancel_right i 1

private lemma cyclic_eval {t : ℝ} (hw : Summable fun a : ℤ => ‖weight t a‖)
    (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (h : ∀ k : ℤ, Real.sin ((k : ℝ) * b) = 0) :
    cyclicIntegral t n b = (b : ℂ) ^ (n + 1) * scalar t ^ (4 * (n + 1)) *
      (∑' q, fourierTerm t (fun i : Fin (n + 1) => i - 1) q : ℝ) :=
  kernel_integral hw (prev n) b hb h

lemma prove (t : ℝ) (h0 : 0 < t) (h1 : t < 1) (n : ℕ) :
    let p : Fin (n + 1) → Fin (n + 1) := fun i => i - 1
    cyclicIntegral t n (2 * Real.pi) = (2 : ℂ) ^ (n + 1) * cyclicIntegral t n Real.pi ∧
    cyclicIntegral t n Real.pi =
      normalization t (n + 1) * (∑' x, fourierTerm t p x : ℝ) ∧
    (Summable fun x => ‖fourierTerm t p x‖) ∧
    (∀ r s : ℤ, Summable fun d =>
      ‖coefficient t (r - 2 * d - s + 1) * weight t (d + s) * weight t d‖) ∧
    (Summable fun m : Fin (n + 1) → ℤ => ‖∏ i, transition t (m (p i)) (m i)‖) ∧
    (∑' x, fourierTerm t p x) =
      (∑' m : Fin (n + 1) → ℤ, ∏ i, transition t (m (p i)) (m i)) ∧
    cyclicIntegral t n Real.pi =
      normalization t (n + 1) *
        (∑' m : Fin (n + 1) → ℤ, ∏ i, transition t (m (p i)) (m i) : ℝ) := by
  dsimp only
  have hw := weight_summable h0 h1
  have hπ := cyclic_eval hw n Real.pi Real.pi_pos.le Real.sin_int_mul_pi
  have h₂π := cyclic_eval hw n (2 * Real.pi) Real.two_pi_pos.le (fun k => by
    rw [show (k : ℝ) * (2 * Real.pi) = (((k * 2 : ℤ) : ℝ) * Real.pi) by push_cast; ring]
    exact Real.sin_int_mul_pi (k * 2))
  have hnormalized : cyclicIntegral t n Real.pi = normalization t (n + 1) *
      (∑' q, fourierTerm t (fun i : Fin (n + 1) => i - 1) q : ℝ) := hπ
  obtain ⟨hl, hm, he⟩ := walk_sum h0 h1 (fun i : Fin (n + 1) => i - 1)
  refine ⟨?_, hnormalized, fourier_summable hw _, hl, hm, he, ?_⟩
  · rw [h₂π, hπ, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_pow]
    ring
  · rw [hnormalized, he]

end
end Helper
end OMA.S_mo_310401

theorem OMA.solution : type_of% @OMA.S_mo_310401.main :=
  OMA.S_mo_310401.Helper.prove
