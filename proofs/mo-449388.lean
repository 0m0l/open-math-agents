import OMAStatements.S_mo_449388

open OMA.S_mo_449388 Bundle Set Metric Filter
open scoped BigOperators NNReal Topology
namespace OMA.Fib

abbrev Base (d : ℕ) := ↥(proposedBase d)
noncomputable def a {d : ℕ} (w : Base d) : Fin (d + 1) → ℂ := Fin.cons (-1) (fun i => -w.val i)

lemma a_nonzero {d : ℕ} (w : Base d) (i : Fin (d+1)) : a w i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [a]
  · simpa [a] using (w.prop.1 j).1

lemma a_injective {d : ℕ} (w : Base d) : Function.Injective (a w) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · intro h
    exact ((w.prop.1 j).2 (by simpa [a] using h.symm)).elim
  · intro h
    exact ((w.prop.1 i).2 (by simpa [a] using h)).elim
  · intro h
    by_contra hne
    exact w.prop.2 i j (fun e => hne (congrArg Fin.succ e)) (by simpa [a] using h)

lemma continuous_a {d : ℕ} (i : Fin (d+1)) : Continuous (fun w : Base d => a w i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · have h : Continuous (fun w : Base d => w.val j) := (continuous_apply j).comp continuous_subtype_val
    exact h.neg

lemma sq_ne {x y : ℂ} (h₁ : x ≠ y) (h₂ : x ≠ -y) : x ^ 2 ≠ y ^ 2 := by
  intro e
  have h : (x-y)*(x+y) = 0 := by linear_combination e
  rcases mul_eq_zero.mp h with h | h
  · exact h₁ (sub_eq_zero.mp h)
  · exact h₂ (eq_neg_of_add_eq_zero_left h)

lemma sq_one_ne {d : ℕ} (z : SignedComplement (d+1)) (i : Fin (d+1)) : z.val i ^ 2 - 1 ≠ 0 :=
  sub_ne_zero.mpr (by simpa using sq_ne (z.prop.1 i).1 (z.prop.1 i).2)

noncomputable def proj {d : ℕ} (z : SignedComplement (d+1)) : Base d := by
  let v : Fin (d+1) → ℂ := fun i => z.val i ^ 2 - 1
  refine ⟨fun i => v i.succ / v 0, ?_⟩
  have hne : ∀ i, v i ≠ 0 := sq_one_ne z
  have hi : Function.Injective v := by
    intro i j e
    by_contra hij
    exact sq_ne (z.prop.2 i j hij).1 (z.prop.2 i j hij).2 (sub_left_injective e)
  refine ⟨fun i => ⟨div_ne_zero (hne _) (hne _), ?_⟩, fun i j hij e => ?_⟩
  · intro e
    exact Fin.succ_ne_zero i (hi ((div_eq_one_iff_eq (hne 0)).mp e))
  · exact hij (Fin.succ_injective _ (hi ((div_left_inj' (hne 0)).mp e)))

lemma continuous_proj {d : ℕ} : Continuous (@proj d) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (((continuous_apply i.succ).comp continuous_subtype_val).pow 2 |>.sub continuous_const).div
    (((continuous_apply 0).comp continuous_subtype_val).pow 2 |>.sub continuous_const) (fun z => sq_one_ne z 0)

abbrev Fiber {d : ℕ} (b : Base d) :=
  {y : ℂ × (Fin (d+1) → ℂ) // y.1 ≠ 0 ∧ ∀ i, y.2 i ^ 2 * y.1 = y.1 - a b i}

noncomputable def param {d : ℕ} (z : SignedComplement (d+1)) : ℂ := (z.val 0 ^ 2 - 1)⁻¹

lemma continuous_param {d : ℕ} : Continuous (@param d) :=
  ((((continuous_apply 0).comp continuous_subtype_val).pow 2).sub continuous_const).inv₀
    (fun z => sq_one_ne z 0)

lemma eq_param {d : ℕ} (z : SignedComplement (d+1)) (i : Fin (d+1)) :
    z.val i ^ 2 * param z = param z - a (proj z) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change z.val 0 ^ 2 * (z.val 0 ^ 2 - 1)⁻¹ = (z.val 0 ^ 2 - 1)⁻¹ - (-1)
    field_simp [sq_one_ne z 0]
    ring
  · change z.val j.succ ^ 2 * (z.val 0 ^ 2 - 1)⁻¹ = (z.val 0 ^ 2 - 1)⁻¹ - (-((z.val j.succ ^ 2 - 1) / (z.val 0 ^ 2 - 1)))
    field_simp [sq_one_ne z 0]
    ring

noncomputable def pack {d : ℕ} (z : SignedComplement (d+1)) : Fiber (proj z) :=
  ⟨(param z, z.val), inv_ne_zero (sq_one_ne z 0), eq_param z⟩

noncomputable def out {d : ℕ} {b : Base d} (y : Fiber b) : SignedComplement (d+1) := by
  refine ⟨y.val.2, ?_⟩
  have h (i : Fin (d+1)) : y.val.2 i ^ 2 ≠ 1 := by
    intro e
    exact a_nonzero b i (by linear_combination y.prop.2 i - y.val.1 * e)
  refine ⟨fun i => ⟨fun e => h i (by simp [e]), fun e => h i (by simp [e])⟩, fun i j hij => ?_⟩
  have h' : y.val.2 i ^ 2 ≠ y.val.2 j ^ 2 := by
    intro e
    apply hij
    apply a_injective b
    linear_combination y.prop.2 i - y.prop.2 j - y.val.1 * e
  exact ⟨fun e => h' (by rw [e]), fun e => h' (by simp [e])⟩

lemma param_out {d : ℕ} {b : Base d} (y : Fiber b) : param (out y) = y.val.1 := by
  have h := y.prop.2 0
  change y.val.2 0 ^ 2 * y.val.1 = y.val.1 - (-1) at h
  change (y.val.2 0 ^ 2 - 1)⁻¹ = y.val.1
  apply (inv_eq_iff_eq_inv).2
  rw [← one_div, eq_div_iff y.prop.1]
  linear_combination h

lemma proj_out {d : ℕ} {b : Base d} (y : Fiber b) : proj (out y) = b := by
  apply Subtype.ext
  funext i
  change (y.val.2 i.succ ^ 2 - 1) / (y.val.2 0 ^ 2 - 1) = b.val i
  have h := y.prop.2 i.succ
  change y.val.2 i.succ ^ 2 * y.val.1 = y.val.1 - (-b.val i) at h
  rw [div_eq_mul_inv, show (y.val.2 0 ^ 2 - 1)⁻¹ = y.val.1 from param_out y]
  linear_combination h

noncomputable def rt (z : ℂ) : ℂ := z ^ ((2 : ℂ)⁻¹)
lemma rt_sq (z : ℂ) : rt z ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2
lemma rt_ne {z : ℂ} (h : z ≠ 0) : rt z ≠ 0 := by
  intro e
  apply h
  rw [← rt_sq z, e]
  norm_num

lemma fiber_point {d : ℕ} (b : Base d) : Nonempty (Fiber b) := by
  refine ⟨⟨(1, fun i => rt (1 - a b i)), one_ne_zero, fun i => ?_⟩⟩
  simp [rt_sq]

lemma affine_bad (u v c : ℂ) (h : u ≠ c) : {t : ℂ | u + t * v = c}.Countable := by
  by_cases hv : v = 0
  · simp [hv, h]
  · refine (Set.countable_singleton ((c-u)/v)).mono ?_
    intro t ht
    change u + t * v = c at ht
    exact (eq_div_iff hv).2 (by linear_combination ht)

lemma base_point (d : ℕ) : Nonempty (Base d) := by
  refine ⟨⟨fun i => ((i.val + 2 : ℕ) : ℂ), ?_⟩⟩
  refine ⟨fun i => ⟨?_, ?_⟩, fun i j hij e => ?_⟩
  · change ((i.val + 2 : ℕ) : ℂ) ≠ 0
    exact_mod_cast (show i.val + 2 ≠ 0 by omega)
  · change ((i.val + 2 : ℕ) : ℂ) ≠ 1
    exact_mod_cast (show i.val + 2 ≠ 1 by omega)
  · apply hij
    apply Fin.ext
    change ((i.val + 2 : ℕ) : ℂ) = ((j.val + 2 : ℕ) : ℂ) at e
    have h : i.val + 2 = j.val + 2 := by exact_mod_cast e
    omega

lemma base_path (d : ℕ) : PathConnectedSpace (Base d) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  obtain ⟨x⟩ := base_point d
  refine ⟨x.val, x.prop, ?_⟩
  intro y hy
  let f (t : ℂ) (i : Fin d) := x.val i + t * (y i - x.val i)
  let A : Fin d → Set ℂ := fun i => {t | f t i = 0}
  let C : Fin d → Set ℂ := fun i => {t | f t i = 1}
  let D : Fin d → Fin d → Set ℂ := fun i j => {t | i ≠ j ∧ f t i = f t j}
  let T : Set ℂ := (⋃ i, A i) ∪ (⋃ i, C i) ∪ (⋃ i, ⋃ j, D i j)
  have hT : T.Countable := by
    refine ((Set.countable_iUnion (fun i => affine_bad _ _ _ (x.prop.1 i).1)).union
      (Set.countable_iUnion (fun i => affine_bad _ _ _ (x.prop.1 i).2))).union ?_
    refine Set.countable_iUnion fun i => Set.countable_iUnion fun j => ?_
    by_cases h : i = j
    · simp [D, h]
    · have hsub := sub_ne_zero.mpr (x.prop.2 i j h)
      refine (affine_bad (x.val i - x.val j) ((y i - x.val i) - (y j - x.val j)) 0 hsub).mono ?_
      intro t ht
      have he : f t i = f t j := ht.2
      dsimp [f] at he
      change (x.val i - x.val j) + t * ((y i - x.val i) - (y j - x.val j)) = 0
      linear_combination he
  have hf : Continuous f := continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)
  have hmap : MapsTo f Tᶜ (proposedBase d) := by
    intro t ht
    simp only [T, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at ht
    exact ⟨fun i => ⟨ht.1.1 i, ht.1.2 i⟩, fun i j hij e => ht.2 i j ⟨hij,e⟩⟩
  have hback : ∀ t : ℂ, f t ∈ proposedBase d → t ∈ Tᶜ := by
    intro t ht
    simp only [T, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨⟨fun i => (ht.1 i).1, fun i => (ht.1 i).2⟩, fun i j h => ht.2 i j h.1 h.2⟩
  have h0 : f 0 = x.val := by funext i; simp [f]
  have h1 : f 1 = y := by funext i; simp [f]
  have hrank : 1 < Module.rank ℝ ℂ := by simp
  have hj := (hT.isPathConnected_compl_of_one_lt_rank hrank).joinedIn 0 (hback 0 (h0 ▸ x.prop)) 1 (hback 1 (h1 ▸ hy))
  have hsub : f '' Tᶜ ⊆ proposedBase d := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmap ht
  simpa only [h0, h1] using (hj.map hf).mono hsub

noncomputable def bump (r : ℝ) (a x : ℂ) : ℝ := max 0 (min 1 (2 - dist x a / r))

lemma bump_one {r : ℝ} (hr : 0 < r) {a x : ℂ} (h : dist x a ≤ r) : bump r a x = 1 := by
  have h' : dist x a / r ≤ 1 := (div_le_iff₀ hr).2 (by simpa using h)
  simp [bump, min_eq_left (by linarith : (1 : ℝ) ≤ 2 - dist x a / r)]

lemma bump_zero {r : ℝ} (hr : 0 < r) {a x : ℂ} (h : 2 * r ≤ dist x a) : bump r a x = 0 := by
  have h' : 2 ≤ dist x a / r := (le_div_iff₀ hr).2 h
  simp [bump, max_eq_left (show min 1 (2 - dist x a / r) ≤ 0 from (min_le_right ..).trans (by linarith))]

lemma bump_lip {r : ℝ} (hr : 0 < r) (a x y : ℂ) :
    |bump r a x - bump r a y| ≤ dist x y / r := by
  have pair_max (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
    simpa [Real.dist_eq, Prod.dist_eq] using (lipschitzWith_max.dist_le_mul (0,u) (0,v))
  have pair_min (u v : ℝ) : |min 1 u - min 1 v| ≤ |u - v| := by
    simpa [Real.dist_eq, Prod.dist_eq] using (lipschitzWith_min.dist_le_mul (1,u) (1,v))
  refine (pair_max ..).trans ((pair_min ..).trans ?_)
  rw [show 2 - dist x a / r - (2 - dist y a / r) = (dist y a - dist x a) / r by ring,
    abs_div, abs_of_pos hr, dist_comm x y]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le y x a) hr.le

lemma continuous_bump (r : ℝ) (a : ℂ) : Continuous (bump r a) :=
  continuous_const.max (continuous_const.min (continuous_const.sub ((continuous_id.dist continuous_const).div_const r)))

noncomputable def shift {ι : Type} [Fintype ι] (r : ℝ) (a b : ι → ℂ) (x : ℂ) : ℂ :=
  ∑ i, (bump r (a i) x : ℂ) * (b i - a i)

lemma shift_lip {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 < r) (a b : ι → ℂ) (x y : ℂ) :
    ‖shift r a b x - shift r a b y‖ ≤ (∑ i, ‖b i - a i‖) * (dist x y / r) := by
  rw [shift, shift, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖b i - a i‖]
  exact mul_le_mul_of_nonneg_right (bump_lip hr _ _ _) (norm_nonneg _)

lemma shift_plateau {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 < r) {a : ι → ℂ}
    (ha : ∀ i j, i ≠ j → 3 * r ≤ dist (a i) (a j)) (b : ι → ℂ) (j : ι)
    {x : ℂ} (hx : dist x (a j) ≤ r) : shift r a b x = b j - a j := by
  classical
  rw [shift, Finset.sum_eq_single j]
  · simp [bump_one hr hx]
  · intro i _ hij
    have htri := dist_triangle (a j) x (a i)
    rw [dist_comm (a j) x] at htri
    have hz := bump_zero hr (show 2 * r ≤ dist x (a i) by linarith [ha j i (Ne.symm hij)])
    simp [hz]
  · simp

section
variable {B : Type} (g : B → ℂ → ℂ)

lemma contract (hlip : ∀ b : B, LipschitzWith (1/2 : ℝ≥0) (g b)) (b : B) (y : ℂ) :
    ContractingWith (1/2 : ℝ≥0) (fun x => y - g b x) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
  have he : (y - g b x) - (y - g b z) = g b z - g b x := by abel
  rw [dist_eq_norm, he, ← dist_eq_norm, dist_comm x z]
  exact (hlip b).dist_le_mul z x

variable (hlip : ∀ b : B, LipschitzWith (1/2 : ℝ≥0) (g b))
noncomputable def unmove (b : B) (y : ℂ) : ℂ :=
  ContractingWith.fixedPoint (fun x => y - g b x) (contract g hlip b y)

lemma move_unmove (b : B) (y : ℂ) : unmove g hlip b y + g b (unmove g hlip b y) = y := by
  have h : y - g b (unmove g hlip b y) = unmove g hlip b y := ContractingWith.fixedPoint_isFixedPt (contract g hlip b y)
  linear_combination -h

lemma unmove_move (b : B) (x : ℂ) : unmove g hlip b (x + g b x) = x := by
  symm
  apply ContractingWith.fixedPoint_unique
  change x + g b x - g b x = x
  abel

lemma continuous_unmove [TopologicalSpace B] (hg : Continuous (Function.uncurry g)) :
    Continuous (fun p : B × ℂ => unmove g hlip p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let x := unmove g hlip p.1 p.2
  have hdist (q : B × ℂ) : dist (unmove g hlip q.1 q.2) x ≤ 2 * dist q.2 (x + g q.1 x) := by
    have h := (hlip q.1).dist_le_mul (unmove g hlip q.1 q.2) x
    have ht := norm_sub_le (q.2 - (x + g q.1 x)) (g q.1 (unmove g hlip q.1 q.2) - g q.1 x)
    rw [show q.2 - (x + g q.1 x) - (g q.1 (unmove g hlip q.1 q.2) - g q.1 x) =
        unmove g hlip q.1 q.2 - x by linear_combination -(move_unmove g hlip q.1 q.2)] at ht
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h ⊢
    linarith
  have hc : Continuous (fun q : B × ℂ => 2 * dist q.2 (x + g q.1 x)) :=
    continuous_const.mul (continuous_snd.dist (continuous_const.add (hg.comp (continuous_fst.prodMk continuous_const))))
  have hz : 2 * dist p.2 (x + g p.1 x) = 0 := by rw [show x + g p.1 x = p.2 from move_unmove g hlip _ _]; simp
  apply Metric.continuousAt_iff'.2
  intro ε hε
  have hmem := (isOpen_Iio.preimage hc).mem_nhds (show 2 * dist p.2 (x + g p.1 x) < ε by rwa [hz])
  exact Filter.mem_of_superset hmem fun q hq => (hdist q).trans_lt hq
end

noncomputable def ratio {B : Type} (g : B → ℂ → ℂ) (a : ℂ) (p : B × ℂ) : ℂ :=
  1 + (g p.1 p.2 - g p.1 a) / (p.2 - a)

lemma ratio_mul {B : Type} (g : B → ℂ → ℂ) (a : ℂ) (p : B × ℂ) :
    (p.2 - a) * ratio g a p = p.2 + g p.1 p.2 - (a + g p.1 a) := by
  by_cases he : p.2 = a
  · simp [ratio, he]
  · unfold ratio
    field_simp [sub_ne_zero.mpr he]
    ring

lemma ratio_pos {B : Type} (g : B → ℂ → ℂ)
    (hlip : ∀ b : B, LipschitzWith (1/2 : ℝ≥0) (g b)) (a : ℂ) (p : B × ℂ) : 0 < (ratio g a p).re := by
  by_cases he : p.2 = a
  · simp [ratio, he]
  · have h := (hlip p.1).dist_le_mul p.2 a
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
    have h' : ‖(g p.1 p.2 - g p.1 a) / (p.2 - a)‖ ≤ 1/2 := by
      rw [norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))).2 h
    have h'' := Complex.abs_re_le_norm ((g p.1 p.2 - g p.1 a) / (p.2 - a))
    rw [ratio, Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp h'').1]

lemma continuous_ratio {B : Type} [TopologicalSpace B] (g : B → ℂ → ℂ)
    (hg : Continuous (Function.uncurry g)) (a : ℂ) (r : ℝ) (hr : 0 < r)
    (hflat : ∀ b x, dist x a ≤ r → g b x = g b a) : Continuous (ratio g a) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases he : p.2 = a
  · have hev : ∀ᶠ q : B × ℂ in 𝓝 p, dist q.2 a < r :=
      ((isOpen_lt (continuous_snd.dist continuous_const) continuous_const).mem_nhds
        (show dist p.2 a < r by simpa [he] using hr))
    apply ContinuousAt.congr (g := ratio g a) (f := fun _ => (1 : ℂ)) continuousAt_const
    filter_upwards [hev] with q hq
    simp [ratio, hflat _ _ hq.le]
  · exact continuousAt_const.add ((hg.continuousAt.sub (hg.comp (continuous_fst.prodMk continuous_const)).continuousAt).div
      (continuous_snd.continuousAt.sub continuousAt_const) (sub_ne_zero.mpr he))

lemma continuous_rt_ratio {B : Type} [TopologicalSpace B] (g : B → ℂ → ℂ)
    (hlip : ∀ b : B, LipschitzWith (1/2 : ℝ≥0) (g b)) (a : ℂ)
    (h : Continuous (ratio g a)) : Continuous (fun p => rt (ratio g a p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact h.continuousAt.cpow continuousAt_const (Or.inl (ratio_pos g hlip a p))

structure Motion {d : ℕ} (b : Base d) (U : Set (Base d)) where
  h : ↥U × ℂ → ℂ
  k : ↥U × ℂ → ℂ
  l : Fin (d+1) → ↥U × ℂ → ℂ
  ch : Continuous h
  ck : Continuous k
  cl : ∀ i, Continuous (l i)
  hk : ∀ c t, h (c, k (c,t)) = t
  kh : ∀ c t, k (c, h (c,t)) = t
  hzero : ∀ c, h (c,0) = 0
  lne : ∀ i p, l i p ≠ 0
  step_eq : ∀ i (p : ↥U × ℂ),
    (p.2 - a b i) * l i p ^ 2 * h p = (h p - a p.1.val i) * p.2

lemma center_radius {m : ℕ} (a : Fin (m+2) → ℂ) (ha : Function.Injective a) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → 3 * r ≤ dist (a i) (a j) := by
  let S : Finset (Fin (m+2) × Fin (m+2)) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  have hS : S.Nonempty := ⟨(0, Fin.succ 0), by simp [S]⟩
  obtain ⟨q,hq, hmin⟩ := Finset.exists_min_image S (fun q => dist (a q.1) (a q.2)) hS
  have hn : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
  have hd : 0 < dist (a q.1) (a q.2) := dist_pos.mpr (fun h => hn (ha h))
  exact ⟨dist (a q.1) (a q.2) / 3, by positivity, fun i j hij => by
    have h := hmin (i,j) (by simp [S,hij]); dsimp at h; linarith⟩

noncomputable def centers {d : ℕ} (w : Base d) : Fin (d+2) → ℂ := Fin.cons 0 (a w)

lemma centers_inj {d : ℕ} (w : Base d) : Function.Injective (centers w) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · intro e
    exact (a_nonzero w j (by simpa only [centers, Fin.cons_zero, Fin.cons_succ] using e.symm)).elim
  · intro e
    exact (a_nonzero w i (by simpa only [centers, Fin.cons_zero, Fin.cons_succ] using e)).elim
  · intro e
    exact congrArg Fin.succ (a_injective w e)

lemma continuous_centers {d : ℕ} (i : Fin (d+2)) : Continuous (fun b : Base d => centers b i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_a j

lemma local_motion {d : ℕ} (b : Base d) : ∃ U : Set (Base d), IsOpen U ∧ b ∈ U ∧ Nonempty (Motion b U) := by
  obtain ⟨r, hr, hsep⟩ := center_radius (centers b) (centers_inj b)
  let U : Set (Base d) := {c | (∑ i, ‖centers c i - centers b i‖) < r / 2}
  have hU : IsOpen U := isOpen_lt
    (continuous_finsetSum _ fun i _ => ((continuous_centers i).sub continuous_const).norm) continuous_const
  have hb : b ∈ U := by
    change (∑ i : Fin (d+2), ‖centers b i - centers b i‖) < r / 2
    simpa using (half_pos hr)
  let g (c : ↥U) := shift r (centers b) (centers c.val)
  have hg : Continuous (Function.uncurry g) := by
    change Continuous (fun p : ↥U × ℂ => ∑ i : Fin (d+2),
      (bump r (centers b i) p.2 : ℂ) * (centers p.1.val i - centers b i))
    apply continuous_finsetSum
    intro i _
    exact (Complex.continuous_ofReal.comp ((continuous_bump r _).comp continuous_snd)).mul
      (((continuous_centers i).comp (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
  have hlip (c : ↥U) : LipschitzWith (1/2 : ℝ≥0) (g c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine (shift_lip hr (centers b) (centers c.val) x y).trans ?_
    have hc : (∑ i, ‖centers c.val i - centers b i‖) ≤ r / 2 := le_of_lt c.prop
    exact (mul_le_mul_of_nonneg_right hc (div_nonneg dist_nonneg hr.le)).trans
      (le_of_eq (by field_simp [ne_of_gt hr]))
  have hflat (i : Fin (d+2)) (c : ↥U) (x : ℂ) (hx : dist x (centers b i) ≤ r) :
      g c x = centers c.val i - centers b i := shift_plateau hr hsep _ i hx
  have hcenter (i : Fin (d+2)) (c : ↥U) : centers b i + g c (centers b i) = centers c.val i := by
    rw [hflat i c (centers b i) (by simpa using hr.le)]
    abel
  let s (i : Fin (d+2)) (p : ↥U × ℂ) := rt (ratio g (centers b i) p)
  have hs (i : Fin (d+2)) : Continuous (s i) := continuous_rt_ratio g hlip _
    (continuous_ratio g hg _ r hr fun c x hx => by
      rw [hflat i c x hx, hflat i c (centers b i) (by simpa using hr.le)])
  have hsn (i : Fin (d+2)) (p : ↥U × ℂ) : s i p ≠ 0 := by
    apply rt_ne
    intro e
    have hp := ratio_pos g hlip (centers b i) p
    simp [e] at hp
  let h (p : ↥U × ℂ) := p.2 + g p.1 p.2
  have hrmul (i : Fin (d+2)) (p : ↥U × ℂ) :
      (p.2 - centers b i) * s i p ^ 2 = h p - centers p.1.val i := by
    change (p.2 - centers b i) * rt (ratio g (centers b i) p) ^ 2 = _
    rw [rt_sq, ratio_mul, hcenter]
  refine ⟨U,hU,hb,⟨{
    h := h
    k := fun p => unmove g hlip p.1 p.2
    l := fun i p => s i.succ p / s 0 p
    ch := continuous_snd.add hg
    ck := continuous_unmove g hlip hg
    cl := fun i => (hs i.succ).div (hs 0) (hsn 0)
    hk := move_unmove g hlip
    kh := unmove_move g hlip
    hzero := ?_
    lne := fun i p => div_ne_zero (hsn i.succ p) (hsn 0 p)
    step_eq := ?_ }⟩⟩
  · intro c
    exact hcenter 0 c
  · intro i p
    change (p.2 - a b i) * (s i.succ p / s 0 p) ^ 2 * h p = (h p - a p.1.val i) * p.2
    have h₀ : p.2 * s 0 p ^ 2 = h p := by
      simpa only [centers, Fin.cons_zero, sub_zero] using hrmul 0 p
    have hi : (p.2 - a b i) * s i.succ p ^ 2 = h p - a p.1.val i := hrmul i.succ p
    rw [div_pow, ← hi, ← h₀]
    field_simp [hsn 0 p]
    <;> ring

namespace Motion
variable {d : ℕ} {b : Base d} {U : Set (Base d)} (M : Motion b U)

lemma move_nonzero (c : ↥U) {t : ℂ} (ht : t ≠ 0) : M.h (c,t) ≠ 0 := by
  intro h
  have he : M.h (c,t) = M.h (c,0) := h.trans (M.hzero c).symm
  apply ht
  simpa only [M.kh] using congrArg (fun x => M.k (c,x)) he

lemma unmove_nonzero (c : ↥U) {t : ℂ} (ht : t ≠ 0) : M.k (c,t) ≠ 0 := by
  intro h
  exact ht (by rw [← M.hk c t, h, M.hzero])

noncomputable def fwd (c : ↥U) (y : Fiber b) : Fiber c.val := by
  let p := (c,y.val.1)
  refine ⟨(M.h p, fun i => y.val.2 i * M.l i p), M.move_nonzero c y.prop.1, fun i => ?_⟩
  apply mul_right_cancel₀ y.prop.1
  change (y.val.2 i * M.l i p) ^ 2 * M.h p * y.val.1 = (M.h p - a c.val i) * y.val.1
  calc
    _ = (y.val.2 i ^ 2 * y.val.1) * M.l i p ^ 2 * M.h p := by ring
    _ = _ := by rw [y.prop.2 i]; exact M.step_eq i p

noncomputable def bwd (c : ↥U) (y : Fiber c.val) : Fiber b := by
  let p := (c,M.k (c,y.val.1))
  have hn : p.2 ≠ 0 := M.unmove_nonzero c y.prop.1
  refine ⟨(p.2, fun i => y.val.2 i / M.l i p), hn, fun i => ?_⟩
  have he : M.h p = y.val.1 := M.hk c y.val.1
  have h := M.step_eq i p
  change (p.2 - a b i) * M.l i p ^ 2 * M.h p = (M.h p - a c.val i) * p.2 at h
  rw [he, ← y.prop.2 i] at h
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 (M.lne i p)) y.prop.1)
  change (y.val.2 i / M.l i p) ^ 2 * p.2 * (M.l i p ^ 2 * y.val.1) = _
  rw [div_pow]
  calc
    _ = (y.val.2 i ^ 2 * y.val.1) * p.2 := by field_simp [M.lne i p]
    _ = _ := by linear_combination -h

lemma bwd_fwd (c : ↥U) (y : Fiber b) : M.bwd c (M.fwd c y) = y := by
  apply Subtype.ext
  apply Prod.ext
  · exact M.kh c y.val.1
  · funext i
    change y.val.2 i * M.l i (c,y.val.1) / M.l i (c,M.k (c,M.h (c,y.val.1))) = y.val.2 i
    rw [M.kh, mul_div_cancel_right₀ _ (M.lne i _)]

lemma fwd_bwd (c : ↥U) (y : Fiber c.val) : M.fwd c (M.bwd c y) = y := by
  apply Subtype.ext
  apply Prod.ext
  · exact M.hk c y.val.1
  · funext i
    exact div_mul_cancel₀ _ (M.lne i _)

lemma continuous_fwd : Continuous (fun q : ↥U × Fiber b => (M.fwd q.1 q.2).val) := by
  have ht : Continuous (fun q : ↥U × Fiber b => (q.1,q.2.val.1)) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  exact (M.ch.comp ht).prodMk (continuous_pi fun i =>
    ((continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).mul ((M.cl i).comp ht))

lemma continuous_bwd {X : Type} [TopologicalSpace X] (c : X → ↥U) (hc : Continuous c)
    (y : ∀ x, Fiber (c x).val) (hy : Continuous (fun x => (y x).val)) :
    Continuous (fun x => M.bwd (c x) (y x)) := by
  have ht : Continuous (fun x => M.k (c x,(y x).val.1)) := M.ck.comp (hc.prodMk hy.fst)
  apply Continuous.subtype_mk
  exact ht.prodMk (continuous_pi fun i => ((continuous_apply i).comp hy.snd).div
    ((M.cl i).comp (hc.prodMk ht)) (fun x => M.lne i _))

noncomputable def fiberHomeo (c : ↥U) : Fiber c.val ≃ₜ Fiber b where
  toFun := M.bwd c
  invFun := M.fwd c
  left_inv := M.fwd_bwd c
  right_inv := M.bwd_fwd c
  continuous_toFun := M.continuous_bwd (fun _ => c) continuous_const id continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk
    (M.continuous_fwd.comp (continuous_const.prodMk continuous_id)) _

end Motion

noncomputable def makeChart {B E F : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace F]
    {p : E → B} (hp : Continuous p) {U : Set B} (hU : IsOpen U)
    (e₀ : E) (f₀ : F) (f : ↥(p ⁻¹' U) → F) (g : ↥U × F → E)
    (hf : Continuous f) (hg : Continuous g) (hpg : ∀ y, p (g y) = y.1.val)
    (hl : ∀ (x : E) (hx : p x ∈ U), g (⟨p x, hx⟩, f ⟨x, hx⟩) = x)
    (hr : ∀ y : ↥U × F, f ⟨g y, show p (g y) ∈ U from hpg y ▸ y.1.prop⟩ = y.2) :
    Trivialization F p := by
  classical
  let Fwd (x : E) : B × F := (p x, if hx : p x ∈ U then f ⟨x, hx⟩ else f₀)
  let Bwd (y : B × F) : E := if hy : y.1 ∈ U then g (⟨y.1, hy⟩, y.2) else e₀
  have fwd (x : E) (hx : p x ∈ U) : Fwd x = (p x, f ⟨x,hx⟩) := by simp [Fwd,hx]
  have bwd (y : B × F) (hy : y.1 ∈ U) : Bwd y = g (⟨y.1,hy⟩,y.2) := by simp [Bwd,hy]
  refine
    { toFun := Fwd
      invFun := Bwd
      source := p ⁻¹' U
      target := U ×ˢ univ
      map_source' := fun x hx => ⟨hx, mem_univ _⟩
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := hU.preimage hp
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun x _ => rfl }
  · intro y hy
    have hy' : y.1 ∈ U := hy.1
    change p (Bwd y) ∈ U
    rw [bwd y hy', hpg]
    exact hy'
  · intro x hx
    rw [fwd x hx, bwd (p x, f ⟨x,hx⟩) hx]
    exact hl x hx
  · intro y hy
    have hy' : y.1 ∈ U := hy.1
    rw [bwd y hy', fwd _ (show p (g (⟨y.1, hy'⟩, y.2)) ∈ U from hpg _ ▸ hy')]
    exact Prod.ext (hpg _) (hr _)
  · rw [continuousOn_iff_continuous_domRestrict]
    have he : (p ⁻¹' U).domRestrict Fwd = fun x : ↥(p ⁻¹' U) => (p x.val, f x) := by
      funext x
      exact fwd x.val x.prop
    rw [he]
    exact (hp.comp continuous_subtype_val).prodMk hf
  · rw [continuousOn_iff_continuous_domRestrict]
    have he : (U ×ˢ (univ : Set F)).domRestrict Bwd = fun y : ↥(U ×ˢ (univ : Set F)) =>
        g (⟨y.val.1, y.prop.1⟩, y.val.2) := by
      funext y
      exact bwd y.val y.prop.1
    rw [he]
    exact hg.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val))

lemma motion_chart {d : ℕ} {b : Base d} {U : Set (Base d)} (M : Motion b U)
    (hU : IsOpen U) (hb : b ∈ U) : ∃ e : Trivialization (Fiber b) (@proj d), b ∈ e.baseSet := by
  obtain ⟨y₀⟩ := fiber_point b
  let c (x : ↥(@proj d ⁻¹' U)) : ↥U := ⟨proj x.val, x.prop⟩
  let f (x : ↥(@proj d ⁻¹' U)) := M.bwd (c x) (pack x.val)
  let g (y : ↥U × Fiber b) := out (M.fwd y.1 y.2)
  have hf : Continuous f := M.continuous_bwd c
    ((continuous_proj.comp continuous_subtype_val).subtype_mk _)
    (fun x => pack x.val) ((continuous_param.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.comp continuous_subtype_val))
  have hg : Continuous g := (continuous_snd.comp M.continuous_fwd).subtype_mk _
  have hpg (y : ↥U × Fiber b) : proj (g y) = y.1.val := proj_out _
  have hl (x : SignedComplement (d+1)) (hx : proj x ∈ U) : g (⟨proj x,hx⟩, f ⟨x,hx⟩) = x := by
    change out (M.fwd ⟨proj x,hx⟩ (M.bwd ⟨proj x,hx⟩ (pack x))) = x
    rw [M.fwd_bwd]
    rfl
  have hmem (c' : ↥U) (v : Fiber c'.val) : proj (out v) ∈ U := by
    rw [proj_out v]
    exact c'.prop
  have hback (c' : ↥U) (v : Fiber c'.val) :
      f ⟨out v, hmem c' v⟩ = M.bwd c' v := by
    let t : ↥U := ⟨proj (out v), hmem c' v⟩
    have ht : t = c' := Subtype.ext (proj_out v)
    apply Subtype.ext
    change (M.k (t, param (out v)), fun i => v.val.2 i / M.l i (t,M.k (t,param (out v)))) =
      (M.k (c', v.val.1), fun i => v.val.2 i / M.l i (c',M.k (c',v.val.1)))
    rw [ht, param_out]
  have hr (y : ↥U × Fiber b) : f ⟨g y, show proj (g y) ∈ U from hpg y ▸ y.1.prop⟩ = y.2 :=
    (hback y.1 (M.fwd y.1 y.2)).trans (M.bwd_fwd y.1 y.2)
  exact ⟨makeChart continuous_proj hU (out y₀) y₀ f g hf hg hpg hl hr, hb⟩

lemma commonFiber {B E : Type} [TopologicalSpace B] [PreconnectedSpace B] [TopologicalSpace E]
    {p : E → B} (b₀ : B) (F : B → Type) [∀ b, TopologicalSpace (F b)]
    (h : ∀ b : B, ∃ e : Trivialization (F b) p, b ∈ e.baseSet)
    (hf : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∀ c ∈ U, Nonempty (F c ≃ₜ F b)) :
    ∀ b : B, ∃ e : Trivialization (F b₀) p, b ∈ e.baseSet := by
  let S : Set B := {b | Nonempty (F b ≃ₜ F b₀)}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro b (hb : Nonempty (F b ≃ₜ F b₀))
    obtain ⟨U, hU, hbU, ht⟩ := hf b
    exact Filter.mem_of_superset (hU.mem_nhds hbU) fun c hc =>
      (ht c hc).elim fun k => hb.elim fun j => ⟨k.trans j⟩
  have hc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro b (hb : ¬ Nonempty (F b ≃ₜ F b₀))
    obtain ⟨U, hU, hbU, ht⟩ := hf b
    exact Filter.mem_of_superset (hU.mem_nhds hbU) fun c hc (hn : Nonempty (F c ≃ₜ F b₀)) =>
      hb ((ht c hc).elim fun k => hn.elim fun j => ⟨k.symm.trans j⟩)
  have hcl : IsClopen S := ⟨by simpa using hc.isClosed_compl, ho⟩
  have heq : S = univ := hcl.eq_univ ⟨b₀, ⟨Homeomorph.refl _⟩⟩
  intro b
  obtain ⟨k⟩ : Nonempty (F b ≃ₜ F b₀) := show b ∈ S by rw [heq]; trivial
  obtain ⟨e, he⟩ := h b
  exact ⟨e.transFiberHomeomorph k, he⟩

lemma signed_bundle (d : ℕ) : ∃ b₀ : Base d, IsBundleProjection (Fiber b₀) (@proj d) := by
  letI := base_path d
  obtain ⟨b₀⟩ := base_point d
  refine ⟨b₀, continuous_proj, ?_, commonFiber b₀ Fiber ?_ ?_⟩
  · intro b
    obtain ⟨y⟩ := fiber_point b
    exact ⟨out y, proj_out y⟩
  · intro b
    obtain ⟨U, hU, hb, ⟨M⟩⟩ := local_motion b
    exact motion_chart M hU hb
  · intro b
    obtain ⟨U, hU, hb, ⟨M⟩⟩ := local_motion b
    exact ⟨U, hU, hb, fun c hc => ⟨M.fiberHomeo ⟨c,hc⟩⟩⟩

end OMA.Fib

open OMA.Fib

theorem OMA.solution : type_of% @OMA.S_mo_449388.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨b, hb⟩ := signed_bundle d
    exact ⟨proposedBase d, Or.inl rfl, proj, Fiber b, inferInstance, hb⟩
