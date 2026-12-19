import OMAStatements.S_mo_295430

/-!
# A dilation argument for complex positional representations

Source https://mathoverflow.net/questions/295430 by Jarek Duda.
See also J. Duda, *Complex base numeral systems*, arXiv:0712.1309.
Compare the expansion constraints for self-affine tilings in
R. Kenyon and B. Solomyak, arXiv:0801.1993. We do not assume
finite local complexity or use a classification of such tilings.

For the digit set 0,…,n−1 and |z|² = n, surjectivity alone forces
the trace 2 Re z to be integral. The argument includes n = 2.

* Let F be the fractional tile and I the integer parts. The union
  of the n sets F+d is zF. Area gives multiplicity one almost
  everywhere. Iteration gives the same assertion for I+F.
* Split off k fractional places. Their n-term translation sums
  commute. In each place separately the step u can be replaced by
  (1+nm)u for any integer m without affecting the count. Indeed,
  if the sum is constant, the function being summed has period nu.
* The all-zero and all-one digit strings in the modified sum imply
  that polynomials all of whose coefficients are 1 modulo n stay
  uniformly away from zero at z. Rounding in a small rescaled copy
  of ℤ+ℤz now proves that ℤ[z] is discrete.
* A least nonzero absolute imaginary part in this ring detects the
  integrality of the trace.
-/

/-!
## Finite words and tiles
-/

open Set Filter Topology MeasureTheory OMA.S_mo_295430
noncomputable section
namespace DigitRigidity

variable {z x y : ℂ} {n k l : ℕ}

lemma step {d : ℕ} (hy : y ∈ words n z k) (hd : d < n) :
    z*y+d ∈ words n z (k+1) := ⟨y,hy,d,hd,rfl⟩

lemma zero_word (hn : 0 < n) (k : ℕ) : (0:ℂ) ∈ words n z k := by
  induction k with
  | zero => exact rfl
  | succ k ih => simpa using step ih hn

lemma extend_word (hn : 0 < n) (h : k ≤ l) : words n z k ⊆ words n z l := by
  induction k generalizing l with
  | zero =>
    rintro x (rfl : x = 0)
    exact zero_word hn _
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rintro x ⟨a,ha,d,hd,rfl⟩
      exact step (ih (by omega : k ≤ l) ha) hd

lemma words_fin (n k : ℕ) (z : ℂ) : (words n z k).Finite := by
  induction k with
  | zero => exact finite_singleton _
  | succ k ih =>
    apply ((ih.prod (finite_Iio n)).image (fun p : ℂ × ℕ => z*p.1+p.2)).subset
    rintro x ⟨a,ha,d,hd,rfl⟩
    exact ⟨(a,d),⟨ha,hd⟩,rfl⟩

lemma word_integer (h : x ∈ words n z k) : x ∈ integers n z := mem_iUnion.mpr ⟨k,h⟩

lemma zero_integer (n : ℕ) (z : ℂ) : (0:ℂ) ∈ integers n z :=
  word_integer (k := 0) rfl

lemma count_integer (n : ℕ) (z : ℂ) : (integers n z).Countable :=
  countable_iUnion fun k => (words_fin _ k _).countable

lemma ne_of_expand (hz : 1 < ‖z‖) : z ≠ 0 := norm_pos_iff.mp (by linarith)

lemma maj (n : ℕ) (hz : 1 < ‖z‖) :
    Summable fun j : ℕ => (n:ℝ)*‖z⁻¹‖^(j+1) := by
  apply Summable.mul_left
  exact (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (norm_nonneg _) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz))

lemma digit_bound (z : ℂ) (j : ℕ) (d : ℕ → Fin n) :
    ‖((d j).val:ℂ)*z⁻¹^(j+1)‖ ≤ (n:ℝ)*‖z⁻¹‖^(j+1) := by
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  gcongr
  exact (d j).isLt.le

lemma compact_tile (n : ℕ) (hz : 1 < ‖z‖) : IsCompact (tile n z) := by
  apply isCompact_range
  exact continuous_tsum (fun j => (continuous_of_discreteTopology (f := fun i : Fin n =>
    (i.val:ℂ)*z⁻¹^(j+1))).comp (continuous_apply j)) (maj n hz) (digit_bound z)

lemma digits_step (hz : 1 < ‖z‖) (d : ℕ → Fin n) :
    z*digits z d = (d 0).val + digits z (fun j => d (j+1)) := by
  have hs := (maj n hz).of_norm_bounded (fun j => digit_bound z j d)
  unfold digits
  rw [hs.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  · have := ne_of_expand hz
    simp only [zero_add, pow_one]
    field_simp
  apply tsum_congr
  intro j
  rw [pow_succ _ (j+1)]
  have := ne_of_expand hz
  field_simp

lemma tile_step (hz : 1 < ‖z‖) :
    x ∈ tile n z ↔ ∃ d : ℕ, d < n ∧ z*x-d ∈ tile n z := by
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨_, (d 0).isLt, fun j => d (j+1), by rw [digits_step hz, add_sub_cancel_left]⟩
  rintro ⟨d,hd,e,he⟩
  let f : ℕ → Fin n := fun j => Nat.casesOn (motive := fun _ => Fin n) j ⟨d,hd⟩ e
  refine ⟨f, mul_left_cancel₀ (ne_of_expand hz) ?_⟩
  rw [digits_step hz]
  change (d:ℂ)+digits z e = _
  rw [he]
  ring

lemma tile_iter (hz : 1 < ‖z‖) (k : ℕ) :
    x ∈ tile n z ↔ ∃ a ∈ words n z k, z^k*x-a ∈ tile n z := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨a,ha,hx⟩ := ih.mp h
      obtain ⟨d,hd,he⟩ := (tile_step hz).mp hx
      exact ⟨_, step ha hd, by rwa [show z^(k+1)*x-(z*a+d) = z*(z^k*x-a)-d by ring]⟩
    rintro ⟨_,⟨a,ha,d,hd,rfl⟩,he⟩
    apply ih.mpr
    refine ⟨a,ha,(tile_step hz).mpr ⟨d,hd,?_⟩⟩
    rwa [show z*(z^k*x-a)-d = z^(k+1)*x-(z*a+d) by ring]

lemma cover_interior (hz : 1 < ‖z‖) (hc : Covers n z) : (interior (tile n z)).Nonempty := by
  have : Countable (integers n z) := (count_integer n z).to_subtype
  let U := fun i : integers n z => {x : ℂ | x - i.val ∈ tile n z}
  have hu : ⋃ i, U i = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨a,ha,ht⟩ := hc t
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,ht⟩
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := U) (fun i => (compact_tile n hz).isClosed.preimage (continuous_id.sub continuous_const)) hu
  refine ⟨x-i.val, mem_interior_iff_mem_nhds.mpr ?_⟩
  have h : Tendsto (fun y => y+i.val) (𝓝 (x-i.val)) (𝓝 x) := by
    simpa [ContinuousAt] using (continuousAt_id (x := x-i.val)).add_const i.val
  filter_upwards [h (mem_interior_iff_mem_nhds.mp hx)] with y hy
  change y+i.val-i.val ∈ tile n z at hy
  simpa using hy


/-!
## Unique digits and separation from area scaling

Only surjectivity is used. Compactness and Baire give interior.
The area of zF is the sum of the areas of F+d, so the first
digit pieces have multiplicity one almost everywhere.
-/

lemma det_mul (z : ℂ) : LinearMap.det (Algebra.lmul ℝ ℂ z) = ‖z‖^2 := by
  change Algebra.norm ℝ z = _
  rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

lemma ae_sub (a : ℂ) {P : ℂ → Prop} (h : ∀ᵐ x, P x) : ∀ᵐ x, P (x-a) := by
  simpa only [sub_eq_add_neg] using
    (measurePreserving_add_right volume (-a)).quasiMeasurePreserving.ae h

lemma ae_mul {a : ℂ} (ha : a ≠ 0) {P : ℂ → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ x, P (a*x) := by
  have hd : LinearMap.det (Algebra.lmul ℝ ℂ a) ≠ 0 := by
    rw [det_mul]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
  rw [ae_iff] at h ⊢
  change volume ((Algebra.lmul ℝ ℂ a) ⁻¹' {x | ¬ P x}) = 0
  rw [Measure.addHaar_preimage_linearMap volume hd, h, mul_zero]

def Single (n : ℕ) (z x : ℂ) :=
  ∀ d e : ℕ, d < n → e < n → x-d ∈ tile n z → x-e ∈ tile n z → d = e

lemma one_digit (hz : 1 < ‖z‖) (hs : ‖z‖^2 = n) : ∀ᵐ x, Single n z x := by
  classical
  let T := tile n z
  let S := (fun t => z*t) '' T
  let D := fun d : ℕ => (fun t : ℂ => t + -(d:ℂ)) ⁻¹' T
  let f : ℂ → ENNReal := S.indicator 1
  let g : ℕ → ℂ → ENNReal := fun d => (D d).indicator 1
  let G := fun x => ∑ d ∈ Finset.range n, g d x
  have ht : IsCompact T := compact_tile n hz
  have hc : IsCompact S := ht.image (continuous_const.mul continuous_id)
  have hm (d : ℕ) : MeasurableSet (D d) :=
    ht.measurableSet.preimage (measurable_id.add_const _)
  have hg (d : ℕ) : Measurable (g d) := measurable_const.indicator (hm d)
  have hfg : f ≤ᵐ[volume] G := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨d,hd,hd'⟩ := (tile_step hz).mp ha
      have h : z*a ∈ D d := by simpa only [D, mem_preimage, sub_eq_add_neg, T] using hd'
      have h' : z*a ∈ S := ⟨_,ha,rfl⟩
      change f (z*a) ≤ ∑ i ∈ Finset.range n, g i (z*a)
      apply le_trans _ (Finset.single_le_sum (f := fun j => g j (z*a)) (fun _ _ => bot_le)
        (Finset.mem_range.mpr hd))
      simp only [f, g, indicator_of_mem h', indicator_of_mem h, le_refl]
    · simp [f, hx]
  have he : ∫⁻ x, f x = volume S := lintegral_indicator_one hc.measurableSet
  have hv : volume S = (n:ENNReal)*volume T := by
    change volume ((Algebra.lmul ℝ ℂ z) '' T) = _
    rw [Measure.addHaar_image_linearMap, det_mul, hs, abs_of_nonneg (by positivity),
      ENNReal.ofReal_natCast]
  have hu : ∫⁻ x, G x = (n:ENNReal)*volume T := by
    unfold G
    rw [lintegral_finsetSum _ (fun d _ => hg d)]
    have hh (d : ℕ) : ∫⁻ x, g d x = volume T := by
      rw [show ∫⁻ x, g d x = volume (D d) from lintegral_indicator_one (hm d)]
      exact measure_preimage_add_right _ _ _
    simp [hh]
  have ha : f =ᵐ[volume] G := ae_eq_of_ae_le_of_lintegral_le hfg
    (by rw [he]; exact hc.measure_lt_top.ne)
    (Measurable.aemeasurable (by unfold G; exact Finset.measurable_fun_sum _ (fun i _ => hg i)))
    (by rw [hu, he, hv])
  filter_upwards [ha] with x hx
  intro d e hd he' hxd hxe
  by_contra hde
  have hd' : x ∈ D d := by simpa only [D, mem_preimage, sub_eq_add_neg, T] using hxd
  have he'' : x ∈ D e := by simpa only [D, mem_preimage, sub_eq_add_neg, T] using hxe
  have hsub : ({d,e} : Finset ℕ) ⊆ Finset.range n := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_range.mpr hd
    · exact Finset.mem_range.mpr he'
  have hle : ∑ i ∈ ({d,e} : Finset ℕ), g i x ≤ f x := by
    rw [hx]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; exact bot_le)
  have hf : f x ≤ 1 := by by_cases h : x ∈ S <;> simp [f,h]
  have h := hle.trans hf
  norm_num [g, hd', he'', hde] at h

lemma prefix_unique (hz : 1 < ‖z‖) (hs : ‖z‖^2 = n) (k : ℕ) :
    ∀ᵐ x, ∀ a ∈ words n z k, ∀ b ∈ words n z k,
      x-a ∈ tile n z → x-b ∈ tile n z → a = b := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    have h0 := ne_of_expand hz
    have : Countable (words n z k) := (words_fin n k z).countable.to_subtype
    have hall : ∀ᵐ x, ∀ a : words n z k, Single n z (x-z*a.val) :=
      ae_all_iff.mpr fun a => ae_sub _ (one_digit hz hs)
    filter_upwards [ae_mul (inv_ne_zero h0) ih, hall] with x hi hj
    rintro _ ⟨a,ha,d,hd,rfl⟩ _ ⟨b,hb,e,he,rfl⟩ hxd hxe
    have h₁ : z⁻¹*x-a ∈ tile n z := by
      apply (tile_step hz).mpr
      exact ⟨d,hd,by rwa [show z*(z⁻¹*x-a)-d = x-(z*a+d) by field_simp; ring]⟩
    have h₂ : z⁻¹*x-b ∈ tile n z := by
      apply (tile_step hz).mpr
      exact ⟨e,he,by rwa [show z*(z⁻¹*x-b)-e = x-(z*b+e) by field_simp; ring]⟩
    obtain rfl := hi a ha b hb h₁ h₂
    have eq := hj ⟨a,ha⟩ d e hd he (by rwa [sub_sub]) (by rwa [sub_sub])
    rw [eq]


structure Base (n : ℕ) (z : ℂ) : Prop where
  size : 2 ≤ n
  sq : ‖z‖^2 = n
  cover : Covers n z

variable {z a b x y : ℂ} {n k : ℕ}

lemma Base.pos (h : Base n z) : 0 < n := by have := h.size; omega

lemma Base.expands (h : Base n z) : 1 < ‖z‖ := by
  have : (2:ℝ) ≤ n := by exact_mod_cast h.size
  nlinarith [h.sq, norm_nonneg z]

lemma Base.ne (h : Base n z) : z ≠ 0 := ne_of_expand h.expands

lemma Base.uni (h : Base n z) :
    ∀ᵐ x, ∀ a ∈ integers n z, ∀ b ∈ integers n z,
      x-a ∈ tile n z → x-b ∈ tile n z → a = b := by
  filter_upwards [ae_all_iff.mpr (prefix_unique h.expands h.sq)] with x hx
  intro a ha b hb
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := mem_iUnion.mp hb
  exact hx (max i j) a (extend_word h.pos (le_max_left i j) hi)
    b (extend_word h.pos (le_max_right i j) hj)

lemma meet_open {s : Set ℂ} (ho : IsOpen s) (hs : s.Nonempty)
    {P : ℂ → Prop} (hp : ∀ᵐ x, P x) : ∃ x ∈ s, P x := by
  by_contra! h
  exact (ho.measure_pos volume hs).not_ge
    ((measure_mono (show s ⊆ {x | ¬ P x} from h)).trans_eq (ae_iff.mp hp))

lemma finite_separated {s : Set ℂ} (r : ℝ) (hr : 0 < r)
    (h : ∀ a ∈ s, ∀ b ∈ s, ‖a-b‖ < r → a = b) (R : ℝ) :
    {a ∈ s | ‖a‖ ≤ R}.Finite := by
  obtain ⟨t,ht,hu⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0:ℂ) R).totallyBounded (r/2) (by positivity)
  apply (ht.biUnion (t := fun y => s ∩ Metric.ball y (r/2)) ?_).subset
  · rintro a ⟨ha,hr'⟩
    obtain ⟨b,hb,hb'⟩ := mem_iUnion₂.mp (hu (by simpa using hr' : a ∈ Metric.closedBall 0 R))
    exact mem_iUnion₂.mpr ⟨b,hb,ha,hb'⟩
  intro y _
  apply Set.Subsingleton.finite
  rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩
  apply h a ha b hb
  rw [← dist_eq_norm]
  exact (dist_triangle_right a b y).trans_lt (by linarith [Metric.mem_ball.mp ha', Metric.mem_ball.mp hb'])


/-! ## Tiles after setting the first k fractional digits to zero -/

def Live (n : ℕ) (z : ℂ) (k : ℕ) (x : ℂ) : Prop :=
  ∃ i ∈ integers n z, z^k*(x-i) ∈ tile n z

open Classical in
def T (n : ℕ) (z : ℂ) (k : ℕ) (x : ℂ) : ℤ := if Live n z k x then 1 else 0

lemma live_iff : T n z k x ≠ 0 ↔ Live n z k x := by simp [T]

lemma Base.digit (h : Base n z) {d : ℕ} :
    Live n z (k+1) (x-d/z^(k+1)) ↔
    ∃ i ∈ integers n z, z^(k+1)*(x-i)-d ∈ tile n z := by
  have hne := pow_ne_zero (k+1) h.ne
  unfold Live
  apply exists_congr
  intro i
  rw [show z^(k+1)*(x-d/z^(k+1)-i) = z^(k+1)*(x-i)-d by field_simp; ring]

lemma Base.down (h : Base n z) {i : ℂ} {d : ℕ} (hd : d < n)
    (hi : z^(k+1)*(x-i)-d ∈ tile n z) : z^k*(x-i) ∈ tile n z := by
  apply (tile_step h.expands).mpr
  exact ⟨d,hd,by rwa [pow_succ', mul_assoc] at hi⟩

lemma Base.live_step (h : Base n z) :
    Live n z k x ↔ ∃ d : ℕ, d < n ∧ Live n z (k+1) (x-d/z^(k+1)) := by
  constructor
  · rintro ⟨i,hi,he⟩
    obtain ⟨d,hd,hu⟩ := (tile_step h.expands).mp he
    exact ⟨d,hd,h.digit.mpr ⟨i,hi,by rwa [pow_succ', mul_assoc]⟩⟩
  rintro ⟨d,hd,hl⟩
  obtain ⟨i,hi,he⟩ := h.digit.mp hl
  exact ⟨i,hi,h.down hd he⟩

lemma Base.t_sum (h : Base n z) (k : ℕ) :
    ∀ᵐ x, T n z k x = ∑ d ∈ Finset.range n, T n z (k+1) (x-d/z^(k+1)) := by
  classical
  have : Countable (integers n z) := (count_integer n z).to_subtype
  have hall : ∀ᵐ x, ∀ i : integers n z, Single n z (z^(k+1)*(x-i.val)) :=
    ae_all_iff.mpr fun i => ae_sub _ (ae_mul (pow_ne_zero _ h.ne) (one_digit h.expands h.sq))
  filter_upwards [h.uni, hall] with x hu hv
  by_cases he : Live n z k x
  · obtain ⟨d,hd,hl⟩ := h.live_step.mp he
    obtain ⟨i,hi,hi'⟩ := h.digit.mp hl
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr hd)]
    · simp [T,he,hl]
    intro e he' hed
    by_contra hne
    obtain ⟨j,hj,hj'⟩ := h.digit.mp (live_iff.mp hne)
    have hel := Finset.mem_range.mp he'
    obtain rfl := hu i hi j hj ((tile_iter h.expands k).mpr
      ⟨_, zero_word h.pos k, by simpa using h.down hd hi'⟩) ((tile_iter h.expands k).mpr
        ⟨_,zero_word h.pos k,by simpa using h.down hel hj'⟩)
    exact hed (hv ⟨i,hi⟩ e d hel hd hj' hi')
  · rw [show T n z k x = 0 from not_ne_iff.mp (mt live_iff.mp he)]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    by_contra hne
    exact he (h.live_step.mpr ⟨d,Finset.mem_range.mp hd,live_iff.mp hne⟩)

end DigitRigidity
end

/-!
## Changing all the place values independently

If the n translates of g with step u sum to one, subtraction at x
and x−u shows that g has period nu. We may therefore replace u by
(1+nm)u for any integer m. The operators at different places commute,
so the changes can be made independently, with no bound on m.
-/

noncomputable section
namespace DigitRigidity

variable {n k : ℕ} {z u : ℂ} {f g : ℂ → ℤ}

def row (n : ℕ) (u : ℂ) (f : ℂ → ℤ) (x : ℂ) : ℤ :=
  ∑ j ∈ Finset.range n, f (x-j*u)

lemma row_congr (n : ℕ) (u : ℂ) (he : ∀ᵐ x, f x = g x) :
    ∀ᵐ x, row n u f x = row n u g x := by
  have ha : ∀ᵐ x, ∀ j : ℕ, f (x-j*u) = g (x-j*u) :=
    ae_all_iff.mpr fun _ => ae_sub _ he
  filter_upwards [ha] with x hx
  exact Finset.sum_congr rfl (fun i _ => hx i)

lemma row_comm (n : ℕ) (u v : ℂ) (f : ℂ → ℤ) :
    row n u (row n v f) = row n v (row n u f) := by
  funext x
  unfold row
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg f (sub_right_comm _ _ _)

lemma row_period (he : ∀ᵐ x, row n u f x = 1) : ∀ᵐ x, f (x-n*u) = f x := by
  filter_upwards [he,ae_sub u he] with x hx hy
  have ht := Finset.sum_range_sub' (fun i : ℕ => f (x-i*u)) n
  rw [Finset.sum_sub_distrib] at ht
  simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Nat.cast_zero,zero_mul,sub_zero,
    add_comm (_*u) u, ← sub_sub] at ht
  change row n u f x - row n u f (x-u) = f x - f (x-n*u) at ht
  rw [hx,hy,sub_self] at ht
  exact (sub_eq_zero.mp ht.symm).symm

lemma multiples (he : ∀ᵐ x, f (x-u) = f x) (m : ℤ) :
    ∀ᵐ x, f (x-m*u) = f x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    filter_upwards [ih,ae_sub ((i:ℂ)*u) he] with x hx hy
    push_cast at hx ⊢
    rwa [add_mul,one_mul,← sub_sub,hy]
  | pred i ih =>
    filter_upwards [ih,ae_sub ((- (i:ℂ)-1)*u) he] with x hx hy
    push_cast at hx ⊢
    rwa [← hy,show x-(-(i:ℂ)-1)*u-u = x-(-(i:ℂ))*u by ring]

lemma change_step (he : ∀ᵐ x, row n u f x = 1) (m : ℤ) :
    ∀ᵐ x, row n ((1+n*m)*u) f x = 1 := by
  have hm (j : ℕ) : ∀ᵐ x, f (x-j*((1+n*m)*u)) = f (x-j*u) := by
    filter_upwards [ae_sub (j*u) (multiples (row_period he) ((j:ℤ)*m))] with x hx
    push_cast at hx
    rwa [show x-j*((1+n*m)*u) = x-j*u-(j*m)*(n*u) by ring]
  filter_upwards [he,ae_all_iff.mpr hm] with x hx hy
  exact (Finset.sum_congr rfl (fun i _ => hy i)).trans hx

def rows (n : ℕ) (z : ℂ) : ℕ → (ℕ → ℤ) → (ℂ → ℤ) → ℂ → ℤ
  | 0, _, f => f
  | k+1, d, f =>
    row n ((1+n*d 0)*(1/z^(k+1))) (rows n z k (fun i => d (i+1)) f)

lemma rows_congr (n : ℕ) (z : ℂ) (k : ℕ) (d : ℕ → ℤ) (he : ∀ᵐ x, f x = g x) :
    ∀ᵐ x, rows n z k d f x = rows n z k d g x := by
  induction k generalizing d with
  | zero => exact he
  | succ k ih => exact row_congr _ _ (ih _)

lemma rows_comm (n : ℕ) (z u : ℂ) (k : ℕ) (d : ℕ → ℤ) (f : ℂ → ℤ) :
    row n u (rows n z k d f) = rows n z k d (row n u f) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [rows, rows, row_comm, ih]

lemma Base.count (h : Base n z) (k : ℕ) (d : ℕ → ℤ) :
    ∀ᵐ x, rows n z k d (T n z k) x = 1 := by
  induction k generalizing d with
  | zero =>
    exact Eventually.of_forall (fun x => by simp [rows,T,Live,h.cover x])
  | succ k ih =>
    rw [rows]
    apply change_step
    rw [rows_comm]
    have he : ∀ᵐ x, row n (1/z^(k+1)) (T n z (k+1)) x = T n z k x := by
      filter_upwards [h.t_sum k] with x hx
      simpa only [row,mul_one_div] using hx.symm
    filter_upwards [rows_congr n z k (fun i => d (i+1)) he,ih (fun i => d (i+1))] with x hx hy
    exact hx.trans hy

end DigitRigidity
end

open Polynomial
noncomputable section
namespace DigitRigidity

variable {z : ℂ} {n k : ℕ}

def packet (n : ℕ) (z : ℂ) (k : ℕ) (d : ℕ → ℤ) : ℂ :=
  ∑ j ∈ Finset.range k, (1+(n:ℂ)*d j)*z^j

lemma packet_succ (n : ℕ) (z : ℂ) (k : ℕ) (d : ℕ → ℤ) (hz : z ≠ 0) :
    packet n z (k+1) d / z^(k+1) =
      (1+n*d 0)*(1/z^(k+1)) + packet n z k (fun i => d (i+1)) / z^k := by
  have e : packet n z (k+1) d = z*packet n z k (fun i => d (i+1)) + (1+n*d 0) := by
    unfold packet
    rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  field_simp
  ring

lemma rows_nonneg (n : ℕ) (z : ℂ) (k : ℕ) (d : ℕ → ℤ)
    (f : ℂ → ℤ) (hf : ∀ x, 0 ≤ f x) (x : ℂ) : 0 ≤ rows n z k d f x := by
  induction k generalizing d x with
  | zero => exact hf x
  | succ k ih =>
    rw [rows,row]
    exact Finset.sum_nonneg (fun j _ => ih _ _)

/-- Keep the all-zero and all-one choices in the product of sums. -/
lemma Base.two_terms (h : Base n z) (k : ℕ) (d : ℕ → ℤ) (f : ℂ → ℤ) (hf : ∀ x, 0 ≤ f x)
    (x : ℂ) :
    f x ≤ rows n z k d f x ∧ f (x-packet n z k d/z^k) ≤ rows n z k d f x ∧
    (0 < k → f x + f (x-packet n z k d/z^k) ≤ rows n z k d f x) := by
  induction k generalizing d x with
  | zero => simp [rows,packet]
  | succ k ih =>
    let u : ℂ := (1+n*d 0)*(1/z^(k+1))
    let e := fun j => d (j+1)
    let g := fun j : ℕ => rows n z k e f (x-j*u)
    have hsub : ({0,1} : Finset ℕ) ⊆ Finset.range n := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      exact Finset.mem_range.mpr (by have := h.size; omega)
    have hl : g 0 + g 1 ≤ rows n z (k+1) d f x := by
      have he : (∑ j ∈ ({0,1} : Finset ℕ), g j) ≤ ∑ j ∈ Finset.range n, g j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => rows_nonneg _ _ _ _ _ hf _)
      rw [rows,row]
      simpa only [Finset.sum_pair (by decide : (0:ℕ) ≠ 1)] using he
    have h₀ : f x ≤ g 0 := by simpa only [g,Nat.cast_zero,zero_mul,sub_zero] using (ih e x).1
    have h₁ : f (x-packet n z (k+1) d/z^(k+1)) ≤ g 1 := by
      rw [packet_succ _ _ _ _ h.ne,← sub_sub]
      simpa only [g,Nat.cast_one,one_mul] using (ih e (x-u)).2.1
    have hb := (add_le_add h₀ h₁).trans hl
    exact ⟨(le_add_of_nonneg_right (hf _)).trans hb,
      (le_add_of_nonneg_left (hf _)).trans hb,fun _ => hb⟩

/-- The same radius works for polynomials of arbitrary length and
arbitrarily large signed coefficients congruent to 1 modulo n. -/
lemma Base.packet_bound (h : Base n z) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, 0 < k → ∀ d : ℕ → ℤ, r ≤ ‖packet n z k d‖ := by
  obtain ⟨p,hp⟩ := cover_interior h.expands h.cover
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨r/2, by positivity, ?_⟩
  intro k hk d
  by_contra! he
  have hne := pow_ne_zero k h.ne
  obtain ⟨t,ht,hu⟩ := meet_open Metric.isOpen_ball (s := Metric.ball p (r/2))
    ⟨p,Metric.mem_ball_self (by positivity)⟩ (ae_mul (inv_ne_zero hne) (h.count k d))
  have h₀ : Live n z k ((z^k)⁻¹*t) := by
    refine ⟨0,zero_integer _ _,?_⟩
    rw [sub_zero,mul_inv_cancel_left₀ hne]
    exact hb (Metric.ball_subset_ball (by linarith) ht)
  have h₁ : Live n z k ((z^k)⁻¹*t - packet n z k d/z^k) := by
    refine ⟨0,zero_integer _ _,?_⟩
    rw [sub_zero,mul_sub,mul_inv_cancel_left₀ hne,mul_div_cancel₀ _ hne]
    apply hb
    rw [Metric.mem_ball,dist_eq_norm,sub_right_comm]
    rw [Metric.mem_ball,dist_eq_norm] at ht
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hh := (h.two_terms k d (T n z k) (fun y => by unfold T; split <;> simp)
    ((z^k)⁻¹*t)).2.2 hk
  rw [hu] at hh
  norm_num [T,h₀,h₁] at hh

lemma packet_eval (n : ℕ) (z : ℂ) (p : ℤ[X]) (hp : p.natDegree < k) :
    packet n z k p.coeff = (∑ j ∈ Finset.range k, z^j) + n*aeval z p := by
  rw [packet,aeval_eq_sum_range' hp,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [zsmul_eq_mul]
  ring

end DigitRigidity
end

/-!
## Discreteness of ℤ[z]

If w = p(z) is very small and nonzero, the lattice nw(ℤ+ℤz)
has small covering radius. Use it to cancel 1+z+...+z^(deg p+1)
up to a small error. The resulting polynomial is still 1 modulo n
in every place. This contradicts the uniform bound.
-/

open Polynomial
open scoped ComplexConjugate
noncomputable section
namespace DigitRigidity

variable {z a : ℂ} {n k : ℕ}

lemma word_conj (he : conj z = z) (ha : a ∈ words n z k) : conj a = a := by
  induction k generalizing a with
  | zero => rw [show a = 0 from ha,map_zero]
  | succ k ih =>
    obtain ⟨p,hp,d,_,rfl⟩ := ha
    simp [ih hp,he]

lemma Base.nonreal (h : Base n z) : conj z ≠ z := by
  intro he
  obtain ⟨a,ha,d,hd⟩ := h.cover Complex.I
  obtain ⟨k,hk⟩ := mem_iUnion.mp ha
  have e : conj (digits z d) = digits z d := by
    simp [digits,Complex.conj_tsum,he]
  rw [hd,map_sub,word_conj he hk,Complex.conj_I] at e
  apply Complex.I_ne_zero
  linear_combination -e/2

lemma rem_lt (u v : ℝ) (hv : v ≠ 0) :
    |u-(⌊u/v⌋:ℝ)*v| < |v| := by
  rw [show u-(⌊u/v⌋:ℝ)*v = (u/v-⌊u/v⌋)*v by field_simp, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact mul_lt_of_lt_one_left (abs_pos.mpr hv) (by linarith [Int.lt_floor_add_one (u/v)])

lemma round_re (x : ℂ) :
    ‖x-(⌊x.re⌋:ℂ)‖ ≤ 1+|x.im| := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,Complex.intCast_re,Complex.intCast_im,sub_zero]
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one x.re]

lemma Base.round (h : Base n z) (t : ℂ) :
    ∃ a b : ℤ, ‖t-(a+b*z)‖ ≤ 1+|z.im| := by
  let b := ⌊t.im/z.im⌋
  let y := t-b*z
  have hz : z.im ≠ 0 := mt Complex.conj_eq_iff_im.mpr h.nonreal
  have he : |y.im| < |z.im| := by
    simpa only [y,b,Complex.sub_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
      zero_mul,add_zero] using rem_lt t.im z.im hz
  refine ⟨⌊y.re⌋,b,?_⟩
  rw [add_comm (⌊y.re⌋:ℂ),← sub_sub]
  exact (round_re y).trans (by linarith)

lemma Base.ring_bound (h : Base n z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℤ[X], aeval z p ≠ 0 → δ ≤ ‖aeval z p‖ := by
  obtain ⟨r,hr,hb⟩ := h.packet_bound
  have hn := h.pos
  refine ⟨r/(n*(1+|z.im|)), by positivity, ?_⟩
  intro p hp
  let k := p.natDegree + 2
  let S := ∑ j ∈ Finset.range k, z^j
  let w := aeval z p
  let t := -S/(n*w)
  have hw : (n:ℂ)*w ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hp
  obtain ⟨a,b,hab⟩ := h.round t
  let q := p*(C a + C b * X)
  have hq : q.natDegree < k := by
    have he : (C a + C b * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    exact lt_of_le_of_lt natDegree_mul_le (by unfold k; omega)
  have e : S+n*aeval z q = (n:ℂ)*w*((a+b*z)-t) := by
    simp [q]
    change S+n*(w*(a+b*z)) = _
    rw [mul_sub, show (n:ℂ)*w*t = -S by unfold t; exact mul_div_cancel₀ _ hw]
    ring
  have hh := hb k (by unfold k; omega) q.coeff
  rw [packet_eval n z q hq,e,norm_mul,norm_mul,Complex.norm_natCast,norm_sub_rev] at hh
  apply (div_le_iff₀ (by positivity)).mpr
  change r ≤ ‖w‖ * _
  exact (hh.trans (mul_le_mul_of_nonneg_left hab (by positivity))).trans_eq (by ring)

def Rng (z : ℂ) : Set ℂ := range (fun p : ℤ[X] => aeval z p)

lemma Base.finite_ring (h : Base n z) (M : ℝ) : {x ∈ Rng z | ‖x‖ ≤ M}.Finite := by
  obtain ⟨δ,hd,hg⟩ := h.ring_bound
  apply finite_separated δ hd _ M
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ he
  by_contra hh
  have hp : aeval z (p-q) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr hh
  have ht := hg _ hp
  rw [map_sub] at ht
  exact he.not_ge ht

end DigitRigidity
end

/-!
## Recovering the trace

Subtracting ordinary integers controls the real part. Hence there
is a smallest nonzero absolute imaginary part in ℤ[z], attained at
some p(z). All imaginary parts are integer multiples of this one.
Multiplying p(z)−p(0) by z+conj z stays in ℤ[z], since the factor z
clears the denominator of conj z = n/z. Thus the trace is integral.
-/

open Polynomial
open scoped ComplexConjugate
noncomputable section
namespace DigitRigidity

variable {z : ℂ} {n : ℕ}

lemma Base.minimal (h : Base n z) :
    ∃ p : ℤ[X], (aeval z p).im ≠ 0 ∧
    ∀ q : ℤ[X], (aeval z q).im ≠ 0 → |(aeval z p).im| ≤ |(aeval z q).im| := by
  let S := {x ∈ Rng z | ‖x‖ ≤ 1+|z.im| ∧ x.im ≠ 0}
  have hs : S.Finite :=
    (h.finite_ring (1+|z.im|)).subset fun _ hx => ⟨hx.1,hx.2.1⟩
  have shift (q : ℤ[X]) (hq : (aeval z q).im ≠ 0) (hu : |(aeval z q).im| ≤ |z.im|) :
      ∃ x ∈ S, x.im = (aeval z q).im := by
    let w := aeval z q
    let b := ⌊w.re⌋
    have he : (w-(b:ℂ)).im = w.im := by simp
    refine ⟨w-b,⟨⟨q-C b,by simp [w]⟩,?_,by rw [he]; exact hq⟩,he⟩
    exact (round_re w).trans (add_le_add le_rfl hu)
  have h₁ : z.im ≠ 0 := mt Complex.conj_eq_iff_im.mpr h.nonreal
  obtain ⟨y,hy,he⟩ := shift X (by simpa using h₁) (by simp)
  rw [aeval_X] at he
  obtain ⟨x,hx,hmin⟩ := hs.isCompact.exists_isMinOn ⟨y,hy⟩
    (f := fun t : ℂ => |t.im|) (by fun_prop)
  obtain ⟨p,rfl⟩ := hx.1
  refine ⟨p,hx.2.2,?_⟩
  intro q hq
  rcases le_total |(aeval z q).im| |z.im| with hl|hl
  · obtain ⟨u,hu,heq⟩ := shift q hq hl
    rw [← heq]
    exact hmin hu
  · rw [← he] at hl
    exact (hmin hy).trans hl

lemma Base.product (h : Base n z) : z*conj z = n := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h.sq,Complex.ofReal_natCast]

lemma Base.trace_int (h : Base n z) : ∃ m : ℤ, 2*z.re = (m:ℝ) := by
  obtain ⟨p,hp,hm⟩ := h.minimal
  let t := 2*z.re
  let q : ℤ[X] := (X^2+C (n:ℤ))*p.divX
  have eq : aeval z q = (t:ℂ)*(aeval z p - (p.coeff 0:ℂ)) := by
    have he := congrArg (aeval z) p.X_mul_divX_add
    simp at he
    rw [show (t:ℂ) = z + conj z from (Complex.add_conj z).symm]
    simp [q]
    rw [← h.product]
    linear_combination (z+conj z)*he
  have e : (aeval z q).im = t*(aeval z p).im := by rw [eq]; simp
  let m := ⌊(aeval z q).im/(aeval z p).im⌋
  have hr : (aeval z (q-C m*p)).im = (aeval z q).im - m*(aeval z p).im := by
    simp [Complex.mul_im]
  have hd : (aeval z (q-C m*p)).im = 0 := by
    by_contra he
    have hh := hm _ he
    rw [hr] at hh
    exact (rem_lt _ _ hp).not_ge hh
  rw [hr,e] at hd
  exact ⟨m,mul_right_cancel₀ hp (sub_eq_zero.mp hd)⟩

lemma Base.result (h : Base n z) : ∃ a : ℤ, z^2 = a*z - n := by
  obtain ⟨m,hm⟩ := h.trace_int
  have he : z+conj z = (m:ℂ) := by rw [Complex.add_conj,hm,Complex.ofReal_intCast]
  exact ⟨m,by linear_combination z*he-h.product⟩

end DigitRigidity
end

theorem OMA.solution : type_of% @OMA.S_mo_295430.main := by
  intro n z hn hz hc
  exact DigitRigidity.Base.result ⟨hn,hz,hc⟩
