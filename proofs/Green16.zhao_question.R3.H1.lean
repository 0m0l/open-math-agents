import OMAReductions.R_Green16_zhao_question_R3

/-!
# Behrend sets for the one-sided case of Zhao's question

We prove H1 of AdamOl135's reduction R3. We use the box, sphere, counting and
digit lemmas of Mathlib's formalization of Behrend's construction. Radix
`2 * (3*d) + 1` accommodates total weight six without carries. On a sphere
of squared radius k, the function u ↦ k - ⟨a,u⟩ vanishes just at a. Testing
the weighted equation against this function rules out a unique excess at a.
-/

open Finset Filter Topology

namespace ZhaoSphere

private def wt (x y z a : ℕ) : ℕ :=
  (if x = a then 1 else 0) + (if y = a then 2 else 0) + (if z = a then 3 else 0)

private lemma support {x y z a : ℕ} (h : 0 < wt x y z a) :
    a ∈ ({x, y, z} : Finset ℕ) := by
  by_contra ha
  simp only [mem_insert, mem_singleton, not_or] at ha
  simp [wt, Ne.symm ha.1, Ne.symm ha.2.1, Ne.symm ha.2.2] at h

private lemma integrate {B : Finset ℕ} {x y z : ℕ}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (f : ℕ → ℕ) :
    ∑ a ∈ B, wt x y z a * f a = f x + 2 * f y + 3 * f z := by
  simp [wt, add_mul, ite_mul, sum_add_distrib, sum_ite_eq, hx, hy, hz]

private lemma total {B : Finset ℕ} {x y z : ℕ}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
    ∑ a ∈ B, wt x y z a = 6 := by
  simpa using integrate hx hy hz (fun _ => 1)

private lemma outside {B : Finset ℕ} {x y z a : ℕ}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (ha : a ∉ B) :
    wt x y z a = 0 := by
  have h : ∀ u ∈ B, u ≠ a := fun u hu e => ha (e ▸ hu)
  simp [wt, h _ hx, h _ hy, h _ hz]

private lemma surplus {B : Finset ℕ} {p q : ℕ → ℕ}
    (hs : ∑ a ∈ B, p a = ∑ a ∈ B, q a)
    (hne : ¬ ∀ a ∈ B, p a = q a) : ∃ a ∈ B, q a < p a := by
  by_contra! h
  exact hne ((sum_eq_sum_iff_of_le h).mp hs)

private lemma two_surpluses {B : Finset ℕ} {p q : ℕ → ℕ}
    (hs : ∑ a ∈ B, p a = ∑ a ∈ B, q a)
    (hne : ¬ ∀ a ∈ B, p a = q a)
    (ht : ∀ a ∈ B, ∃ f : ℕ → ℕ, f a = 0 ∧ (∀ b ∈ B, b ≠ a → 0 < f b) ∧
      ∑ u ∈ B, p u * f u = ∑ u ∈ B, q u * f u) :
    ∃ a b, a ≠ b ∧ q a < p a ∧ q b < p b := by
  obtain ⟨a, ha, hpa⟩ := surplus hs hne
  obtain ⟨c, hc, hqc⟩ := surplus hs.symm (fun h => hne fun i hi => (h i hi).symm)
  obtain ⟨f, hz, hpos, he⟩ := ht a ha
  by_contra! h
  have hle : ∀ i ∈ B, p i * f i ≤ q i * f i := by
    intro i _
    by_cases hi : i = a
    · simp [hi, hz]
    · exact Nat.mul_le_mul_right _ (h a i (Ne.symm hi) hpa)
  have hca : c ≠ a := by rintro rfl; exact absurd hqc (not_lt_of_ge hpa.le)
  exact he.not_lt (sum_lt_sum hle ⟨c, hc, Nat.mul_lt_mul_of_pos_right hqc (hpos c hc hca)⟩)

variable {n d k : ℕ}

private def dot (a : Fin n → ℕ) : (Fin n → ℕ) →+ ℕ where
  toFun u := ∑ i, a i * u i
  map_zero' := by simp
  map_add' u v := by simp [mul_add, sum_add_distrib]

private lemma norm {u : Fin n → ℕ} (hu : u ∈ Behrend.sphere n d k) :
    ∑ i, u i ^ 2 = k := (mem_filter.mp hu).2

private lemma dot_lt {a u : Fin n → ℕ} (ha : a ∈ Behrend.sphere n d k)
    (hu : u ∈ Behrend.sphere n d k) (hne : u ≠ a) :
    dot a u < k := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hlt : 2 * a j * u j < a j ^ 2 + u j ^ 2 := by
    rcases lt_or_gt_of_ne hj with h | h
    · nlinarith [Nat.mul_pos (Nat.sub_pos_of_lt h) (Nat.sub_pos_of_lt h),
        Nat.sub_add_cancel h.le]
    · nlinarith [Nat.mul_pos (Nat.sub_pos_of_lt h) (Nat.sub_pos_of_lt h),
        Nat.sub_add_cancel h.le]
  have hh : (∑ i, 2 * a i * u i) < ∑ i, (a i ^ 2 + u i ^ 2) :=
    sum_lt_sum (fun i _ => two_mul_le_add_sq _ _) ⟨j, mem_univ _, hlt⟩
  simp only [mul_assoc, ← mul_sum, sum_add_distrib, norm ha, norm hu] at hh
  change (∑ i, a i * u i) < k
  omega

private def base (d : ℕ) := 2 * (3 * d) + 1

private def code (d : ℕ) (u : Fin n → ℕ) := Behrend.map (base d) u + 1

private lemma small {u : Fin n → ℕ} (hu : u ∈ Behrend.sphere n d k) (i : Fin n) :
    u i < d := Behrend.mem_box.mp (Behrend.sphere_subset_box hu) i

private lemma code_inj (n d k : ℕ) :
    Set.InjOn (code d) (Behrend.sphere n d k : Set (Fin n → ℕ)) := by
  intro u hu v hv h
  apply Behrend.map_injOn (d := base d) _ _ (Nat.add_right_cancel h)
  · intro i
    have := small hu i
    unfold base
    omega
  · intro i
    have := small hv i
    unfold base
    omega

private lemma code_bounds {u : Fin n → ℕ} (hu : u ∈ Behrend.sphere n d k) :
    code d u ∈ Icc 1 ((base d) ^ n) := by
  refine mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt ?_⟩
  have h : u ≤ fun _ => 3 * d := by
    intro i
    have := small hu i
    change u i ≤ 3 * d
    omega
  exact (Behrend.map_monotone (base d) h).trans_lt (Behrend.sum_lt (n := n) (d := 3 * d))

private def mix (u v w : Fin n → ℕ) := u + v + v + w + w + w

private lemma mix_small {u v w : Fin n → ℕ} (hu : u ∈ Behrend.sphere n d k)
    (hv : v ∈ Behrend.sphere n d k) (hw : w ∈ Behrend.sphere n d k) :
    ∀ i, mix u v w i < base d := by
  intro i
  have := small hu i
  have := small hv i
  have := small hw i
  simp only [mix, Pi.add_apply, base]
  omega

private lemma test {u v w u' v' w' a : Fin n → ℕ}
    (hu : u ∈ Behrend.sphere n d k) (hv : v ∈ Behrend.sphere n d k)
    (hw : w ∈ Behrend.sphere n d k) (hu' : u' ∈ Behrend.sphere n d k)
    (hv' : v' ∈ Behrend.sphere n d k) (hw' : w' ∈ Behrend.sphere n d k)
    (ha : a ∈ Behrend.sphere n d k)
    (he : code d u + 2 * code d v + 3 * code d w =
      code d u' + 2 * code d v' + 3 * code d w') :
    k - dot a u + 2 * (k - dot a v) + 3 * (k - dot a w) =
    k - dot a u' + 2 * (k - dot a v') + 3 * (k - dot a w') := by
  have hm : mix u v w = mix u' v' w' := by
    apply Behrend.map_injOn (d := base d) (mix_small hu hv hw) (mix_small hu' hv' hw')
    simp only [mix, map_add]
    unfold code at he
    omega
  have hh := congrArg (dot a) hm
  simp only [mix, map_add] at hh
  have hh' : ∀ b ∈ Behrend.sphere n d k, dot a b ≤ k := by
    intro b hb
    rcases eq_or_ne b a with rfl | h
    · exact le_of_eq (by simpa [dot, sq] using norm ha)
    · exact (dot_lt ha hb h).le
  have := hh' _ hu
  have := hh' _ hv
  have := hh' _ hw
  have := hh' _ hu'
  have := hh' _ hv'
  have := hh' _ hw'
  omega

private def balanced (B : Finset ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ x' ∈ B, ∀ y' ∈ B, ∀ z' ∈ B,
    x + 2 * y + 3 * z = x' + 2 * y' + 3 * z' →
    ¬ Green16.IsTrivialZhaoSolution x y z x' y' z' →
    (∃ a ∈ ({x, y, z} : Finset ℕ), ∃ b ∈ ({x, y, z} : Finset ℕ),
      a ≠ b ∧ wt x' y' z' a < wt x y z a ∧ wt x' y' z' b < wt x y z b) ∧
    (∃ a ∈ ({x', y', z'} : Finset ℕ), ∃ b ∈ ({x', y', z'} : Finset ℕ),
      a ≠ b ∧ wt x y z a < wt x' y' z' a ∧ wt x y z b < wt x' y' z' b)

private lemma image_balanced (n d k : ℕ) :
    balanced ((Behrend.sphere n d k).image (code d)) := by
  let B := (Behrend.sphere n d k).image (code d)
  have lift : ∀ x ∈ B, ∃ v ∈ Behrend.sphere n d k, code d v = x :=
    fun _ h => mem_image.mp h
  choose! v hv hvx using lift
  intro x hx y hy z hz x' hx' y' hy' z' hz' he hn
  let p := wt x y z
  let q := wt x' y' z'
  have hs : ∑ t ∈ B, p t = ∑ t ∈ B, q t :=
    (total hx hy hz).trans (total hx' hy' hz').symm
  have hd : ¬ ∀ t ∈ B, p t = q t := by
    intro h
    apply hn
    intro t
    by_cases ht : t ∈ B
    · exact h t ht
    · exact (outside hx hy hz ht).trans (outside hx' hy' hz' ht).symm
  have ht : ∀ a ∈ B, ∃ f : ℕ → ℕ, f a = 0 ∧ (∀ b ∈ B, b ≠ a → 0 < f b) ∧
      ∑ t ∈ B, p t * f t = ∑ t ∈ B, q t * f t := by
    intro a ha
    let f := fun b => k - dot (v a) (v b)
    refine ⟨f, ?_, ?_, ?_⟩
    · have ha' : dot (v a) (v a) = k := by simpa [dot, sq] using norm (hv a ha)
      simp [f, ha']
    · intro b hb hne
      apply Nat.sub_pos_of_lt (dot_lt (hv a ha) (hv b hb) ?_)
      intro h
      apply hne
      rw [← hvx b hb, ← hvx a ha, h]
    · dsimp only [p, q]
      rw [integrate hx hy hz, integrate hx' hy' hz']
      apply test (hv x hx) (hv y hy) (hv z hz) (hv x' hx') (hv y' hy') (hv z' hz') (hv a ha)
      rwa [hvx x hx, hvx y hy, hvx z hz, hvx x' hx', hvx y' hy', hvx z' hz']
  constructor
  · obtain ⟨a, b, hab, ha, hb⟩ := two_surpluses hs hd ht
    exact ⟨a, support (Nat.zero_lt_of_lt ha), b, support (Nat.zero_lt_of_lt hb), hab, ha, hb⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := two_surpluses hs.symm
      (fun h => hd fun i hi => (h i hi).symm) (fun a h => by
        obtain ⟨f, hf, hp, heq⟩ := ht a h
        exact ⟨f, hf, hp, heq.symm⟩)
    exact ⟨a, support (Nat.zero_lt_of_lt ha), b, support (Nat.zero_lt_of_lt hb), hab, ha, hb⟩


/- Fix a dimension n. For N large enough, take the largest digit range d with
(7d)^n ≤ N. Then N < (14d)^n. Once d ≥ n·14^(n-3), the sphere bound gives
at least (14d)^(n-3) points. -/

private def cutoff (n : ℕ) := n * 14 ^ (n - 3) + 1

private def cost (n : ℕ) := (7 * cutoff n) ^ n

private lemma choose_width {N : ℕ} (hn : 3 ≤ n) (hN : cost n ≤ N) :
    ∃ d : ℕ, cutoff n ≤ d ∧ base d ^ n ≤ N ∧ N ≤ (14 * d) ^ n := by
  let P := fun d : ℕ => (7 * d) ^ n ≤ N
  let d := Nat.findGreatest P N
  have fits : ∀ i, P i → i ≤ N := by
    intro i hi
    have := (Nat.le_self_pow (by omega : n ≠ 0) (7 * i)).trans hi
    omega
  have hp : P (cutoff n) := hN
  have hc : cutoff n ≤ d := Nat.le_findGreatest (fits _ hp) hp
  have hd : P d := Nat.findGreatest_spec (fits _ hp) hp
  have hd0 : 1 ≤ d := le_trans (Nat.succ_pos _) hc
  refine ⟨d, hc, (Nat.pow_le_pow_left (by unfold base; omega : base d ≤ 7 * d) n).trans hd, ?_⟩
  have hnext : ¬ P (d + 1) := by
    intro h
    have : d + 1 ≤ d := Nat.le_findGreatest (fits _ h) h
    omega
  exact (le_of_not_ge hnext).trans (Nat.pow_le_pow_left (by omega) n)

private lemma estimate {N : ℕ} (hn : 3 ≤ n) (hc : cutoff n ≤ d)
    (hu : N ≤ (14 * d) ^ n) :
    (N : ℝ) ^ (1 - 3 / (n : ℝ)) ≤ (↑(d ^ n) : ℝ) / ↑(n * d ^ 2) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hd : 0 < d := lt_of_lt_of_le (Nat.succ_pos _) hc
  have ne : 0 ≤ 1 - 3 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr hn')
  have he : (n : ℝ) * (1 - 3 / (n : ℝ)) = ↑(n - 3 : ℕ) := by
    rw [Nat.cast_sub hn]
    push_cast
    field_simp
  have mul : (14 * d) ^ (n - 3) * (n * d ^ 2) ≤ d ^ n := by
    have h : n * 14 ^ (n - 3) ≤ d := (Nat.le_succ _).trans hc
    calc
      _ = n * 14 ^ (n - 3) * (d ^ (n - 3) * d ^ 2) := by rw [mul_pow]; ring
      _ ≤ d * (d ^ (n - 3) * d ^ 2) := Nat.mul_le_mul_right _ h
      _ = d ^ n := by
        rw [← pow_add, ← pow_succ', show n - 3 + 2 + 1 = n by omega]
  calc
    _ ≤ ((↑(14 * d : ℕ) : ℝ) ^ n) ^ (1 - 3 / (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) ne
    _ = (↑((14 * d) ^ (n - 3)) : ℝ) := by
      rw [← Real.rpow_natCast_mul (by positivity), he, Real.rpow_natCast, Nat.cast_pow]
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast mul

private def dimension (N : ℕ) := Nat.findGreatest (fun n => cost n ≤ N) N

private lemma dimension_top : Tendsto dimension atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (cost m)] with N h hk
  exact Nat.le_findGreatest h hk

end ZhaoSphere

open ZhaoSphere

theorem OMA.solution : OMA.R_Green16_zhao_question_R3.H1 := by
  have hdim : Tendsto (fun N => (dimension N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp dimension_top
  refine ⟨fun N => 3 / (dimension N : ℝ), (tendsto_const_nhds (x := (3 : ℝ))).div_atTop hdim, ?_⟩
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop (cost 3),
    dimension_top.eventually (eventually_ge_atTop 3)] with N hN hc hn
  have hfit : cost (dimension N) ≤ N :=
    Nat.findGreatest_spec (P := fun n => cost n ≤ N) hN hc
  obtain ⟨d, hd, hl, hu⟩ := choose_width hn hfit
  obtain ⟨k, hk⟩ := Behrend.exists_large_sphere (dimension N) d
  refine ⟨(Behrend.sphere (dimension N) d k).image (code d), ?_, ?_, image_balanced _ _ _⟩
  · intro x hx
    obtain ⟨u, h, rfl⟩ := mem_image.mp hx
    exact Icc_subset_Icc_right hl (code_bounds h)
  · rw [card_image_iff.mpr (code_inj _ _ _)]
    exact (estimate hn hd hu).trans hk

