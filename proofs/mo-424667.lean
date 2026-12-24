import OMAStatements.S_mo_424667
open Filter Topology Set MeasureTheory OMA.S_mo_424667
noncomputable section
namespace OMA_Helpers
open Real

-- An odd heat kernel derivative, extended by zero to nonpositive times.
def w (t : ℝ) := (√t)⁻¹
def E (x t : ℝ) := exp (-(x * w t)^2)
def K (x t : ℝ) := x * w t ^ 3 * E x t
def D (x t : ℝ) := w t ^ 3 * E x t - 2*x^2*w t ^ 5 * E x t
def T (x t : ℝ) := x^3*w t ^ 7 * E x t - 3/2*x*w t ^ 5 * E x t

lemma kx (x t : ℝ) : HasDerivAt (fun z => K z t) (D x t) x := by
  have h := hasDerivAt_id' x
  convert (h.mul_const (w t ^ 3)).mul (((h.mul_const (w t)).pow 2).neg.exp) using 1 <;> try rfl
  unfold D E
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

lemma dx (x t : ℝ) : HasDerivAt (fun z => D z t) (4*T x t) x := by
  have h := hasDerivAt_id' x
  have e := ((h.mul_const (w t)).pow 2).neg.exp
  convert (e.const_mul (w t ^ 3)).sub ((((h.pow 2).const_mul 2).mul_const (w t ^ 5)).mul e) using 1 <;> try rfl
  unfold T E
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

lemma ktp (x t : ℝ) (ht : 0 < t) : HasDerivAt (K x) (T x t) t := by
  have hw : HasDerivAt w (-(w t)^3/2) t := by
    convert (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne' using 1 <;> try rfl
    unfold w
    field_simp
  convert ((hw.pow 3).const_mul x).mul (((hw.const_mul x).pow 2).neg.exp) using 1 <;> try rfl
  unfold T E
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

lemma bound (z : ℝ) (k : ℕ) (hk : k ≤ 8) :
    |z|^k * exp (-z^2) ≤ 24 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  by_cases h : |z| ≤ 1
  · have := pow_le_one₀ (abs_nonneg z) h (n := k)
    nlinarith [Real.add_one_le_exp (z^2)]
  · have hh := Real.pow_div_factorial_le_exp (z^2) (sq_nonneg _) 4
    norm_num [Nat.factorial] at hh
    apply (pow_le_pow_right₀ (le_of_not_ge h) hk).trans
    rw [show (8:ℕ) = 2*4 by decide, pow_mul, sq_abs]
    linarith

lemma monoB (x t : ℝ) (a b : ℕ) (hb : b ≤ 8) (hab : a+2 ≤ b) (hx : 1 ≤ |x|) :
    |x^a*w t^b*E x t| ≤ 24/x^2 := by
  have h0 : 0 < |x| := by linarith
  rw [le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp h0)), abs_mul, abs_mul, abs_pow,
    abs_pow, abs_of_pos (show 0 < E x t from exp_pos _), ← sq_abs]
  have h := bound (x*w t) b hb
  rw [abs_mul, mul_pow] at h
  calc
    _ = |x|^(a+2)*|w t|^b*E x t := by rw [pow_add]; ring
    _ ≤ |x|^b*|w t|^b*E x t := by
      unfold E
      gcongr
    _ ≤ _ := h

lemma kt (x t : ℝ) : HasDerivAt (K x) (T x t) t := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · have ht : T x t = 0 := by simp [T,w,Real.sqrt_eq_zero_of_nonpos h.le]
    rw [ht]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with s hs
    simp [K,w,Real.sqrt_eq_zero_of_nonpos hs.le]
  · simp [T,w]
    by_cases hx : x = 0
    · subst x
      unfold K
      simpa using hasDerivAt_const (0:ℝ) (0:ℝ)
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
    apply squeeze_zero_norm' _ (show Tendsto (fun s : ℝ => |s| *(24/|x|^6)) (𝓝[≠] 0) (𝓝 0) by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := 0))).abs.mul_const (24/|x|^6)))
    filter_upwards with s
    have hz : K x 0 = 0 := by simp [K,w]
    rw [hz,sub_zero,sub_zero,Real.norm_eq_abs]
    rcases le_or_gt s 0 with hs|hs
    · simp [K,w,Real.sqrt_eq_zero_of_nonpos hs]
      positivity
    have hw : w s ^ 2 = 1/s := by simp [w,inv_pow,Real.sq_sqrt hs.le]
    have he := bound (x*w s) 7 (by decide)
    rw [abs_mul,mul_pow,abs_of_nonneg (show 0 ≤ w s by unfold w; positivity)] at he
    rw [abs_div,abs_of_pos hs, K,abs_mul,abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ w s by unfold w; positivity),
      abs_of_pos (show 0 < E x s from exp_pos _)]
    rw [div_le_iff₀ hs, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ = (|x| ^ 7 * w s ^ 7 * E x s) * s ^ 2 := by
        have hsq : w s ^ 2 * s = 1 := by rw [hw]; field_simp
        linear_combination -(|x|^7*w s^3*E x s)*(w s^2*s+1)*hsq
      _ ≤ 24 * s ^ 2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = _ := by ring
  · exact ktp x t h

-- The noncentral translates and their derivatives have a common summable bound.
def B (n : ℤ) := 400 * (1/(n:ℝ)^2)

lemma sb : Summable B := (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left 400
def R (f : ℝ → ℝ → ℝ) (n : ℤ) (x t : ℝ) := if n = 0 then 0 else f (x+4*n) t
def J := Ioo (-1 : ℝ) 3

lemma bounds (n : ℤ) (x t : ℝ) (hx : x ∈ J) :
    ‖R K n x t‖ ≤ B n ∧ ‖R D n x t‖ ≤ B n ∧ ‖R T n x t‖ ≤ B n ∧ ‖4 * R T n x t‖ ≤ B n := by
  by_cases hn : n = 0
  · simp [R,hn,B]
  let z : ℝ := x+4*n
  have hn1 : 1 ≤ |(n:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |n| by have := abs_pos.mpr hn; omega)
  have hz : |(n:ℝ)| ≤ |z| := by
    unfold z
    rcases hx with ⟨hl,hu⟩
    cases le_total (n:ℝ) 0 with
    | inl h => rw [abs_of_nonpos h] at hn1 ⊢; exact le_trans (by linarith) (neg_le_abs _)
    | inr h => rw [abs_of_nonneg h] at hn1 ⊢; exact le_trans (by linarith) (le_abs_self _)
  have aux (a b : ℕ) (hb : b ≤ 8) (hab : a+2 ≤ b) :
      |z^a*w t^b*E z t| ≤ 24/(n:ℝ)^2 := by
    apply (monoB z t a b hb hab (hn1.trans hz)).trans
    rw [← sq_abs z, ← sq_abs (n:ℝ)]
    gcongr
  have ha := aux 1 3 (by decide) (by decide)
  have hb := aux 0 3 (by decide) (by decide)
  have hc := aux 2 5 (by decide) (by decide)
  have hd := aux 3 7 (by decide) (by decide)
  have he := aux 1 5 (by decide) (by decide)
  simp only [pow_zero,pow_one,one_mul,abs_le] at ha hb hc hd he
  simp only [R,if_neg hn,Real.norm_eq_abs,abs_le,B,K,D,T]
  dsimp [z] at *
  have hp : 0 ≤ 1/(n:ℝ)^2 := by positivity
  simp only [div_eq_mul_inv] at ha hb hc hd he hp ⊢
  constructor
  · constructor <;> linarith
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith
def P (f : ℝ → ℝ → ℝ) (x t : ℝ) := f x t + ∑' n, R f n x t

lemma pt (x t : ℝ) (hx : x ∈ J) : HasDerivAt (P K x) (P T x t) t := by
  apply (kt x t).add
  apply hasDerivAt_tsum (g := fun n => R K n x) (g' := fun n => R T n x) (y₀ := t) sb
  · intro n u
    unfold R
    by_cases h : n = 0
    · simpa [R,h] using hasDerivAt_const u (0:ℝ)
    · simpa [R,h] using kt (x+4*n) u
  · exact fun n u => (bounds n x u hx).2.2.1
  · exact sb.of_norm_bounded fun n => (bounds n x t hx).1

lemma p0 (x t : ℝ) (hx : x ∈ J) : HasDerivAt (fun z => P K z t) (P D x t) x := by
  apply (kx x t).add
  apply hasDerivAt_tsum_of_isPreconnected (g := fun n z => R K n z t)
    (g' := fun n z => R D n z t) sb isOpen_Ioo (convex_Ioo _ _).isPreconnected _ _ hx _ hx
  · intro n z _
    by_cases h : n = 0
    · simpa [R,h] using hasDerivAt_const z (0:ℝ)
    · simpa [R,h,Function.comp_def] using (kx (z+4*n) t).comp z ((hasDerivAt_id' z).add_const (4*(n:ℝ)))
  · exact fun n z hz => (bounds n z t hz).2.1
  · exact sb.of_norm_bounded fun n => (bounds n x t hx).1

lemma p1 (x t : ℝ) (hx : x ∈ J) : HasDerivAt (fun z => P D z t) (4 * P T x t) x := by
  unfold P
  rw [mul_add, ← tsum_mul_left]
  apply (dx x t).add
  apply hasDerivAt_tsum_of_isPreconnected (g := fun n z => R D n z t)
    (g' := fun n z => 4 * R T n z t) sb isOpen_Ioo (convex_Ioo _ _).isPreconnected _ _ hx _ hx
  · intro n z _
    by_cases h : n = 0
    · simpa [R,h] using hasDerivAt_const z (0:ℝ)
    · simpa [R,h,Function.comp_def] using (dx (z+4*n) t).comp z ((hasDerivAt_id' z).add_const (4*(n:ℝ)))
  · exact fun n z hz => (bounds n z t hz).2.2.2
  · exact sb.of_norm_bounded fun n => (bounds n x t hx).2.1

-- Reflection pairs the terms at both ends of the shifted channel.

lemma wall (x t : ℝ) (hx : x = 0 ∨ x = 2) : P K x t = 0 := by
  have hj : x ∈ J := by rcases hx with rfl|rfl <;> norm_num [J]
  let f := fun n : ℤ => K (x+4*n) t
  have hf : Summable f := by
    have hr : Summable (fun n => R K n x t) := sb.of_norm_bounded fun n => (bounds n x t hj).1
    have hi : Summable (fun n : ℤ => if n = 0 then K x t else 0) := summable_of_ne_finset_zero (s := {0}) (by intro n hn; simp only [Finset.mem_singleton] at hn; simp [hn])
    apply (hi.add hr).congr
    intro n
    by_cases h : n = 0 <;> simp [h,f,R]
  have eq : P K x t = ∑' n, f n := by
    rw [hf.tsum_eq_add_tsum_ite 0]
    simp [P,R,f]
  rw [eq]
  obtain ⟨m,hm⟩ : ∃ m : ℤ, x = 2*m := by
    rcases hx with rfl|rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.subRight m)
  have he : (∑' n, f n) = -(∑' n, f n) := by
    rw [← tsum_neg, ← e.tsum_eq f]
    apply tsum_congr
    intro n
    have hn : x + 4*(e n:ℝ) = -(x+4*n) := by
      change x + 4*((-n-m:ℤ):ℝ) = _
      push_cast
      rw [hm]
      ring
    simp only [f,hn,K,E,neg_mul,neg_sq]
  linarith

-- Along t = s² the central term grows while the remaining sum stays bounded.

lemma peak : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 0 < P K s (s^2) := by
  have h : Tendsto (fun s : ℝ => s^2 * (∑' n, B n)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).mul_const (∑' n, B n)
  obtain ⟨s,hs,hs1,hsb⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one' ℝ))).and (h.eventually (gt_mem_nhds (exp_pos (-1)))))).exists
  change 0 < s at hs
  refine ⟨s,hs,hs1,?_⟩
  have hj : s ∈ J := ⟨by linarith, by linarith⟩
  have ha : ∀ n, ‖R K n s (s^2)‖ ≤ B n := fun n => (bounds n s _ hj).1
  have hb := (norm_tsum_le_tsum_norm (sb.of_norm_bounded ha).norm).trans (Summable.tsum_le_tsum ha (sb.of_norm_bounded ha).norm sb)
  rw [Real.norm_eq_abs,abs_le] at hb
  have hk : K s (s^2) = exp (-1) / s^2 := by
    simp [K,E,w,Real.sqrt_sq hs.le,hs.ne']
    field_simp
  unfold P
  rw [hk]
  have hh : (∑' n, B n) < exp (-1)/s^2 := by rw [lt_div_iff₀ (by positivity),mul_comm]; exact hsb
  linarith
abbrev F := ℝ → ℝ → ℝ
structure Good (f : F) : Prop where
  bd : ∀ t y : ℝ, y = -1 ∨ y = 1 → f t y = 0
  jet : ∀ t : ℝ, ∀ y : ℝ, y+1 ∈ J → ∃ a b : ℝ,
    HasDerivAt (fun s => f s y) a t ∧ HasDerivAt (f t) b y ∧ HasDerivAt (deriv (f t)) (4*a) y
def pulse (r : ℝ) : F := fun t y => P K (y+1) (t-r)

lemma pulse0 (r t y : ℝ) (h : t ≤ r) : pulse r t y = 0 := by
  simp [pulse,P,R,K,w,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)]

lemma gp (r : ℝ) : Good (pulse r) := by
  constructor
  · intro t y hy
    apply wall
    rcases hy with rfl|rfl <;> norm_num
  intro t y hj
  have hh (z : ℝ) (hz : z+1 ∈ J) : HasDerivAt (pulse r t) (P D (z+1) (t-r)) z := by
    unfold pulse
    simpa [Function.comp_def] using (p0 _ (t-r) hz).comp z ((hasDerivAt_id' z).add_const 1)
  refine ⟨P T (y+1) (t-r),_,?_,hh y hj,?_⟩
  · simpa [pulse,Function.comp_def] using (pt _ (t-r) hj).comp t ((hasDerivAt_id' t).sub_const r)
  have he : HasDerivAt (fun z => P D (z+1) (t-r)) (4*P T (y+1) (t-r)) y := by
    simpa [Function.comp_def] using (p1 _ (t-r) hj).comp y ((hasDerivAt_id' y).add_const 1)
  apply he.congr_of_eventuallyEq
  filter_upwards [((continuousAt_id.add continuousAt_const).eventually (isOpen_Ioo.mem_nhds hj))] with z hz
  exact (hh z hz).deriv

lemma nearJ {y : ℝ} (h : y+1 ∈ J) : ∀ᶠ z : ℝ in 𝓝 y, z+1 ∈ J :=
  ((continuousAt_id.add continuousAt_const).eventually (isOpen_Ioo.mem_nhds h))

lemma cj {y : ℝ} (h : y ∈ channel) : y+1 ∈ J := by
  rcases h with ⟨hl,hu⟩
  exact ⟨by linarith, by linarith⟩
def mix (f g : F) (c : ℝ) : F := fun t y => f t y + c*g t y

lemma gm {f g : F} (hf : Good f) (hg : Good g) (c : ℝ) : Good (mix f g c) := by
  constructor
  · intro t y hy
    simp [mix,hf.bd t y hy,hg.bd t y hy]
  intro t y hy
  obtain ⟨a,b,ha,hb,hb'⟩ := hf.jet t y hy
  obtain ⟨d,e,hd,he,he'⟩ := hg.jet t y hy
  refine ⟨a+c*d,b+c*e,ha.add (hd.const_mul c),hb.add (he.const_mul c),?_⟩
  rw [show 4*(a+c*d) = 4*a+c*(4*d) by ring]
  apply (hb'.add (he'.const_mul c)).congr_of_eventuallyEq
  filter_upwards [nearJ hy] with z hz
  obtain ⟨_,_,_,h1,_⟩ := hf.jet t z hz
  obtain ⟨_,_,_,h2,_⟩ := hg.jet t z hz
  change deriv (mix f g c t) z = deriv (f t) z + c*deriv (g t) z
  rw [h1.deriv,h2.deriv]
  exact (h1.add (h2.const_mul c)).deriv
def energy (f : F) (t : ℝ) := ∫ z in cell 1, (f t z.2)^2

lemma cont {f : F} (hf : Good f) (t : ℝ) {y : ℝ} (hy : y ∈ channel) : ContinuousAt (f t) y := by
  obtain ⟨_,_,_,h,_⟩ := hf.jet t y (cj hy)
  exact h.continuousAt

lemma it {f : F} (hf : Good f) (t : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ => (f t z.2)^2) (cell 1) := by
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  intro z hz
  exact (((cont hf t hz.2).comp continuousAt_snd).pow 2).continuousWithinAt

-- One of the two signs preserves at least the energy of the new pulse.

lemma plus {f g : F} (hf : Good f) (hg : Good g) (t : ℝ) :
    ∃ c : ℝ, energy g t ≤ energy (mix f g c) t := by
  have he : energy (mix f g 1) t + energy (mix f g (-1)) t =
      2*(energy f t + energy g t) := by
    unfold energy
    rw [← integral_add (it (gm hf hg _) t) (it (gm hf hg _) t),
        ← integral_add (it hf t) (it hg t), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    unfold mix
    ring
  have h0 : 0 ≤ energy f t := integral_nonneg fun z => sq_nonneg _
  by_cases h : energy g t ≤ energy (mix f g 1) t
  · exact ⟨1,h⟩
  exact ⟨-1,by linarith⟩

lemma positive : ∃ d : ℝ, 0 < d ∧ d < 1 ∧ 0 < energy (pulse 0) d := by
  obtain ⟨s,hs,hs1,hp⟩ := peak
  refine ⟨s^2,by positivity,by nlinarith,?_⟩
  let z : ℝ × ℝ := (1/2,s-1)
  have hc : z ∈ interior (cell 1) := by
    rw [cell,channel,interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨⟨by norm_num [z],by norm_num [z]⟩,⟨by dsimp [z];linarith,by dsimp [z];linarith⟩⟩
  have hh : pulse 0 (s^2) z.2 ≠ 0 := by simpa [pulse,z] using hp.ne'
  unfold energy
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun a => sq_nonneg _)) (it (gp 0) (s^2))).2
  apply Measure.measure_pos_of_mem_nhds volume (x := z)
  have ht : ContinuousAt (fun a : ℝ × ℝ => pulse 0 (s^2) a.2) z :=
    (cont (gp 0) _ (interior_subset hc).2).comp continuousAt_snd
  filter_upwards [ht.eventually_ne hh,mem_interior_iff_mem_nhds.mp hc] with a ha hb
  exact ⟨pow_ne_zero _ ha,hb⟩

-- Each later pulse vanishes up to its starting time, so the sequence stabilizes locally.
abbrev G := {f : F // Good f}
def step (d : ℝ) (n : ℕ) (f : G) : G :=
  let c := (plus f.property (gp n) (n+d)).choose
  ⟨mix f.val (pulse n) c, gm f.property (gp n) c⟩
def seq (d : ℝ) : ℕ → G := Nat.rec (motive := fun _ => G) ⟨pulse 0,gp 0⟩ (step d)

lemma stable (d t : ℝ) (m n : ℕ) (ht : t ≤ m) (hm : m ≤ n) :
    (seq d n).val t = (seq d m).val t := by
  induction n,hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    change (step d n (seq d n)).val t = _
    funext y
    have hh : t ≤ n := ht.trans (by exact_mod_cast hn)
    simp only [step,mix,pulse0 _ _ _ hh,mul_zero,add_zero,ih]
def flow (d : ℝ) : F := fun t => (seq d ⌈t⌉₊).val t

lemma flow_eq (d t : ℝ) (n : ℕ) (ht : t ≤ n) : flow d t = (seq d n).val t :=
  (stable d t _ _ (Nat.le_ceil t) (Nat.ceil_le.mpr ht)).symm

lemma gf (d : ℝ) : Good (flow d) := by
  constructor
  · intro t y hy
    exact (seq d ⌈t⌉₊).property.bd t y hy
  intro t y hy
  obtain ⟨n,hn⟩ := exists_nat_gt t
  obtain ⟨a,b,ha,hb,hc⟩ := (seq d n).property.jet t y hy
  rw [flow_eq d t n hn.le]
  refine ⟨a,b,?_,hb,hc⟩
  apply ha.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hn] with s hs
  rw [flow_eq d s n hs.le]

lemma high (d : ℝ) (hd : d < 1) (n : ℕ) :
    energy (pulse 0) d ≤ energy (flow d) (n+d) := by
  have hh : (n:ℝ)+d ≤ (↑(n+1 : ℕ) : ℝ) := by push_cast; linarith
  have he : energy (pulse 0) d = energy (pulse n) (n+d) := by
    simp [energy,pulse]
  rw [he]
  have eq : energy (flow d) (n+d) = energy (seq d (n+1)).val (n+d) := by
    unfold energy
    simp only [flow_eq d _ _ hh]
  rw [eq]
  exact (plus (seq d n).property (gp n) (n+d)).choose_spec
def vel (f : F) : OMA.S_mo_424667.Field := fun _ y t => y + f t y

lemma eqns {f : F} (hf : Good f) : equations (1/4) (vel f) 0 0 := by
  intro x y hy t _
  have hj := cj (show y ∈ channel from ⟨hy.1.le,hy.2.le⟩)
  obtain ⟨a,b,ha,hb,hc⟩ := hf.jet t y hj
  have h0 (r : ℝ) : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 r := hasDerivAt_const _ _
  refine ⟨a,0,1+b,0,4*a,0,0,0,0,0,0,0,?_,?_,h0 x,h0 y,?_,?_,by norm_num⟩
  · refine ⟨(ha.const_add y).hasDerivWithinAt,hasDerivAt_const x _,(hasDerivAt_id' y).add hb,?_,?_⟩
    · simpa [vel] using h0 x
    apply (hc.const_add 1).congr_of_eventuallyEq
    filter_upwards [nearJ hj] with z hz
    obtain ⟨_,_,_,hz',_⟩ := hf.jet t z hz
    change deriv (fun v => v + f t v) z = 1 + deriv (f t) z
    rw [hz'.deriv]
    exact ((hasDerivAt_id' z).add hz').deriv
  · refine ⟨(h0 t).hasDerivWithinAt,h0 x,h0 y,?_,?_⟩
    · simpa using h0 x
    · simpa using h0 y
  · simp
  · simp

lemma vc {f : F} (hf : Good f) (t x : ℝ) : ContinuousOn (fun y => vel f x y t) channel :=
  fun _ hy => (continuousAt_id.add (cont hf t hy)).continuousWithinAt

lemma bdry {f : F} (hf : Good f) : boundary 1 (vel f) 0 0 := by
  intro t _ x
  refine ⟨vc hf t x,continuousOn_const,fun _ _ => ⟨rfl,rfl,rfl⟩,?_⟩
  intro b hb
  exact ⟨by simp [vel,hf.bd t b hb], rfl,(hasDerivAt_const b (0:ℝ)).hasDerivWithinAt⟩

end OMA_Helpers
open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424667.main) := by
  intro H
  obtain ⟨d,hd,hd1,hp⟩ := positive
  have hf := gf d
  have h := H (1/4) 1 (by norm_num) (by norm_num) (vel (flow d)) 0 0 (eqns hf) (bdry hf)
    (fun t _ => ⟨(vc hf t 0).comp continuous_snd.continuousOn (fun _ hz => hz.2),
      continuousOn_const,continuousOn_const⟩)
  have he : Tendsto (energy (flow d)) atTop (𝓝 0) := by
    unfold energy
    simpa [vel,meanPressure] using h
  obtain ⟨r,hr⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hp))
  obtain ⟨n,hn⟩ := exists_nat_gt r
  exact (not_lt_of_ge (high d hd1 n)) (hr (n+d) (by linarith))
