import OMAStatements.S_mo_145404

open OMA.S_mo_145404
open scoped ENNReal NNReal BigOperators Topology
open Filter Metric
namespace OMA145404

instance : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩

def ix : ℕ ≃ PNat where
  toFun n := ⟨n+1, Nat.succ_pos n⟩
  invFun i := i.val - 1
  left_inv n := by simp
  right_inv i := Subtype.ext (Nat.sub_add_cancel i.property)
@[simp] lemma ix_val (n : ℕ) : (ix n).val = n+1 := rfl

@[simp] lemma ee (i j : PNat) : e i j = if j = i then 1 else 0 := by
  change (Pi.single i (1 : ℝ) : PNat → ℝ) j = _
  by_cases h : j = i
  · subst j; simp
  · rw [if_neg h]
    exact @Pi.single_eq_of_ne PNat (fun _ => ℝ) _ _ i j h 1

lemma smul_e (c : ℝ) (i : PNat) : c • e i = lp.single 1 i c := by
  ext j
  simp only [lp.coeFn_smul, Pi.smul_apply, ee, lp.coeFn_single]
  by_cases h : j = i <;> simp [h]

lemma norm_remove (a : EllOne) (i : PNat) : ‖a - a i • e i‖ = ‖a‖ - ‖a i‖ := by
  have hp : 0 < (1 : ENNReal).toReal := by simp
  simpa [smul_e] using lp.norm_compl_sum_single hp a {i}

lemma norm_add_e (a : EllOne) (i : PNat) (t : ℝ) (h : a i = 0) :
    ‖a + t • e i‖ = ‖a‖ + ‖t‖ := by
  have hh : (a + t • e i) i = t := by change a i + t * e i i = t; simp [h]
  have hr := norm_remove (a + t • e i) i
  rw [hh, add_sub_cancel_right] at hr
  linarith

lemma norm_e (i : PNat) : ‖e i‖ = 1 := by
  simpa using norm_add_e (0 : EllOne) i 1 (by simp)

lemma val_child1 (i : PNat) : ((2 * i + 1 : PNat) : ℕ) = 2 * (i : ℕ) + 1 := by norm_cast
lemma val_child2 (i : PNat) : ((2 * i + 2 : PNat) : ℕ) = 2 * (i : ℕ) + 2 := by norm_cast

lemma child1_ne (i : PNat) : 2 * i + 1 ≠ i := by
  intro h
  have hh := congrArg PNat.val h
  rw [val_child1] at hh
  omega

lemma child2_ne (i : PNat) : 2 * i + 2 ≠ i := by
  intro h
  have hh := congrArg PNat.val h
  rw [val_child2] at hh
  omega

noncomputable def push (i : PNat) : EllOne →ₗ[ℝ] EllOne where
  toFun a := a - a i • x i
  map_add' a b := by
    change a + b - (a i + b i) • x i = (a - a i • x i) + (b - b i • x i)
    rw [add_smul]; abel
  map_smul' c a := by
    change c • a - (c • a i) • x i = c • (a - a i • x i)
    rw [smul_sub, smul_smul]; rfl

lemma push_apply (i : PNat) (a : EllOne) : push i a = a - a i • x i := rfl

lemma push_split (i : PNat) (a : EllOne) : push i a =
    a - a i • e i + (a i / 2) • e (2 * i + 1) + (a i / 2) • e (2 * i + 2) := by
  rw [push_apply, x, smul_sub, smul_smul, smul_add, show a i * (1 / 2 : ℝ) = a i / 2 by ring]
  abel

lemma push_le (i : PNat) (a : EllOne) : ‖push i a‖ ≤ ‖a‖ := by
  rw [push_split]
  calc
    _ ≤ ‖a - a i • e i‖ + ‖(a i / 2) • e (2 * i + 1)‖ + ‖(a i / 2) • e (2 * i + 2)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = _ := by simp [norm_remove, norm_smul, norm_e, Real.norm_eq_abs]; ring

lemma push_eq (i : PNat) (a : EllOne) (h₁ : a (2 * i + 1) = 0)
    (h₂ : a (2 * i + 2) = 0) : ‖push i a‖ = ‖a‖ := by
  have g₁ : (a - a i • e i) (2 * i + 1) = 0 := by
    change a _ - a i * e i _ = 0
    simp [h₁, child1_ne]
  have g₂ : (a - a i • e i + (a i / 2) • e (2 * i + 1)) (2 * i + 2) = 0 := by
    change a _ - a i * e i _ + (a i / 2) * e (2 * i + 1) _ = 0
    simp [h₂, child2_ne]
  rw [push_split, norm_add_e _ _ _ g₂, norm_add_e _ _ _ g₁, norm_remove]
  simp [Real.norm_eq_abs]
  ring

lemma push_off (i j : PNat) (h₀ : j ≠ i) (h₁ : j ≠ 2*i+1) (h₂ : j ≠ 2*i+2) (a : EllOne) :
    push i a j = a j := by
  rw [push_split]
  change a j - a i * e i j + a i / 2 * e (2*i+1) j + a i / 2 * e (2*i+2) j = a j
  simp [h₀, h₁, h₂]

lemma xx (i : PNat) : x i i = 1 := by
  change e i i - (1/2:ℝ) * (e (2*i+1) i + e (2*i+2) i) = 1
  simp [(child1_ne i).symm, (child2_ne i).symm]

lemma push_x_lt (i j : PNat) (h : i.val < j.val) : push i (x j) = x j := by
  have h₀ : i ≠ j := fun he => by rw [he] at h; exact (lt_irrefl _) h
  have h₁ : i ≠ 2*j+1 := fun he => by rw [he, val_child1] at h; omega
  have h₂ : i ≠ 2*j+2 := fun he => by rw [he, val_child2] at h; omega
  have hz : x j i = 0 := by
    change e j i - (1/2:ℝ) * (e (2*j+1) i + e (2*j+2) i) = 0
    simp [h₀, h₁, h₂]
  simp [push_apply, hz]

noncomputable def M : ℕ → EllOne →ₗ[ℝ] EllOne
  | 0 => LinearMap.id
  | n+1 => (push (ix n)).comp (M n)

lemma M_next (n : ℕ) (a : EllOne) : M (n+1) a = push (ix n) (M n a) := rfl

lemma M_le (n : ℕ) (a : EllOne) : ‖M n a‖ ≤ ‖a‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (push_le _ _).trans ih

lemma M_x (n k : ℕ) : M n (x (ix k)) = if k < n then 0 else x (ix k) := by
  induction n with
  | zero => simp [M]
  | succ n ih =>
    rw [M_next, ih]
    rcases lt_trichotomy k n with h | rfl | h
    · simp [h, h.trans (Nat.lt_succ_self n)]
    · simp [push_apply, xx]
    · rw [if_neg (by omega), if_neg (by omega)]
      apply push_x_lt
      simp [h]

lemma M_span (a : EllOne) (ha : a ∈ Submodule.span ℝ (Set.range x)) :
    ∃ n : ℕ, ∀ m ≥ n, M m a = 0 := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨i, rfl⟩ := h
    obtain ⟨k, rfl⟩ := ix.surjective i
    exact ⟨k+1, fun m hm => by rw [M_x, if_pos (by omega)]⟩
  | zero => exact ⟨0, fun m _ => map_zero (M m)⟩
  | add a b ha hb ia ib =>
    obtain ⟨n, hn⟩ := ia
    obtain ⟨k, hk⟩ := ib
    exact ⟨max n k, fun m hm => by rw [map_add, hn m (le_max_left .. |>.trans hm), hk m (le_max_right .. |>.trans hm), add_zero]⟩
  | smul c a ha ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, fun m hm => by rw [map_smul, hn m hm, smul_zero]⟩

lemma M_support (a : EllOne) (n N : ℕ) (h : ∀ j : PNat, N < j.val → a j = 0) :
    ∀ j : PNat, max N (2*n+2) < j.val → M n a j = 0 := by
  induction n with
  | zero => exact fun j hj => h j (by omega)
  | succ n ih =>
    intro j hj
    rw [M_next, push_off]
    · exact ih j (by omega)
    · intro he; rw [he, ix_val] at hj; omega
    · intro he; rw [he, val_child1, ix_val] at hj; omega
    · intro he; rw [he, val_child2, ix_val] at hj; omega

lemma M_norm_succ (a : EllOne) (n N : ℕ) (hn : N ≤ n)
    (ha : ∀ j : PNat, N < j.val → a j = 0) : ‖M (n+1) a‖ = ‖M n a‖ := by
  rw [M_next]
  apply push_eq
  · apply M_support a n N ha
    rw [val_child1, ix_val]; omega
  · apply M_support a n N ha
    rw [val_child2, ix_val]; omega

lemma M_norm_const (a : EllOne) (n m : ℕ) (hnm : n ≤ m)
    (ha : ∀ j : PNat, n < j.val → a j = 0) : ‖M m a‖ = ‖M n a‖ := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [M_norm_succ a m n hm ha, ih]

lemma memU_x (i : PNat) : x i ∈ U₀ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))

lemma sub_M_mem (n : ℕ) (a : EllOne) : a - M n a ∈ U₀ := by
  induction n with
  | zero => change a - a ∈ U₀; simp
  | succ n ih =>
    rw [M_next, push_apply, sub_sub_eq_add_sub, add_sub_right_comm]
    exact U₀.add_mem ih (U₀.smul_mem _ (memU_x _))

noncomputable def mass (a : EllOne) : ℕ → ℝ := (fun i : PNat => ‖a i‖) ∘ ix
lemma mass_nonneg (a : EllOne) (n : ℕ) : 0 ≤ mass a n := norm_nonneg _
lemma mass_sum (a : EllOne) : HasSum (mass a) ‖a‖ := by
  unfold mass
  apply ix.hasSum_iff.mpr
  have h : 0 < (1 : ENNReal).toReal := by simp
  simpa only [ENNReal.toReal_one, Real.rpow_one] using lp.hasSum_norm h a

noncomputable def tail (a : EllOne) (n : ℕ) : ℝ := ∑' k : ℕ, mass a (k+n)
lemma summable_tail (a : EllOne) (n : ℕ) : Summable (fun k : ℕ => mass a (k+n)) :=
  (summable_nat_add_iff n).mpr (mass_sum a).summable
lemma mass_tail_sum (a : EllOne) (n : ℕ) : (∑ k ∈ Finset.range n, mass a k) + tail a n = ‖a‖ := by
  rw [tail, (mass_sum a).summable.sum_add_tsum_nat_add, (mass_sum a).tsum_eq]
lemma tail_zero (a : EllOne) : tail a 0 = ‖a‖ := by simpa using mass_tail_sum a 0
lemma tail_step (a : EllOne) (n : ℕ) : tail a n = mass a n + tail a (n+1) := by
  have h := mass_tail_sum a n
  have h' := mass_tail_sum a (n+1)
  rw [Finset.sum_range_succ] at h'
  linarith
lemma tail_nonneg (a : EllOne) (n : ℕ) : 0 ≤ tail a n := tsum_nonneg (fun k => mass_nonneg a (k+n))
lemma tail_anti (a : EllOne) : Antitone (tail a) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [tail_step a n]
  exact le_add_of_nonneg_left (mass_nonneg _ _)
lemma tail_le (a : EllOne) (n : ℕ) : tail a n ≤ ‖a‖ := (tail_anti a (Nat.zero_le n)).trans_eq (tail_zero a)
lemma tail_tendsto (a : EllOne) : Tendsto (tail a) atTop (𝓝 0) := by
  rw [show tail a = fun n => ‖a‖ - ∑ k ∈ Finset.range n, mass a k from funext fun n => by linarith [mass_tail_sum a n]]
  simpa only [sub_self] using (tendsto_const_nhds (x := ‖a‖)).sub ((mass_sum a).tendsto_sum_nat)
lemma mass_diff (a b : EllOne) (n : ℕ) : |mass a n - mass b n| ≤ mass (a-b) n :=
  abs_norm_sub_norm_le _ _
lemma tail_diff (a b : EllOne) (n : ℕ) : |tail a n - tail b n| ≤ ‖a-b‖ := by
  rw [tail, tail, ← (summable_tail a n).tsum_sub (summable_tail b n)]
  have h : Summable (fun k : ℕ => ‖mass a (k+n) - mass b (k+n)‖) :=
    (summable_tail (a-b) n).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact mass_diff a b (k+n))
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm h).trans <| (h.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact mass_diff a b (k+n)) (summable_tail (a-b) n)).trans (tail_le (a-b) n)

noncomputable def trunc (a : EllOne) (n : ℕ) : EllOne :=
  ∑ i ∈ (Finset.range n).map ix.toEmbedding, lp.single 1 i (a i)
lemma trunc_support (a : EllOne) (n : ℕ) (i : PNat) (hi : n < i.val) : trunc a n i = 0 := by
  rw [trunc, lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
  have hk' := Finset.mem_range.mp hk
  have hn : i ≠ ix k := by intro h; rw [h, ix_val] at hi; omega
  simp only [lp.coeFn_single]
  exact @Pi.single_eq_of_ne PNat (fun _ => ℝ) _ _ (ix k) i hn _
lemma norm_sub_trunc (a : EllOne) (n : ℕ) : ‖a - trunc a n‖ = tail a n := by
  have h : 0 < (1 : ENNReal).toReal := by simp
  have hh := lp.norm_compl_sum_single h a ((Finset.range n).map ix.toEmbedding)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hh
  rw [trunc, hh]
  simp only [Finset.sum_map, Equiv.coe_toEmbedding]
  change ‖a‖ - ∑ k ∈ Finset.range n, mass a k = tail a n
  linarith [mass_tail_sum a n]

noncomputable def delta (a : EllOne) : ℝ := Metric.infDist a (U₀ : Set EllOne)
lemma closedU : IsClosed (U₀ : Set EllOne) := isClosed_closure
lemma delta_nonneg (a : EllOne) : 0 ≤ delta a := Metric.infDist_nonneg
lemma delta_le_norm (a : EllOne) : delta a ≤ ‖a‖ := by
  simpa only [delta, dist_eq_norm, sub_zero] using Metric.infDist_le_dist_of_mem (x := a) (U₀.zero_mem)
lemma delta_zero_iff (a : EllOne) : delta a = 0 ↔ a ∈ U₀ :=
  (closedU.mem_iff_infDist_zero ⟨0, U₀.zero_mem⟩).symm
lemma delta_diff (a b : EllOne) : |delta a - delta b| ≤ ‖a-b‖ := by
  have h : delta a ≤ delta b + dist a b := Metric.infDist_le_infDist_add_dist
  have h' : delta b ≤ delta a + dist b a := Metric.infDist_le_infDist_add_dist
  rw [dist_comm b a] at h'
  rw [abs_le, ← dist_eq_norm]
  constructor <;> linarith

lemma M_est (a : EllOne) (n : ℕ) : ‖M n a‖ ≤ delta a + 2 * tail a n := by
  let z := trunc a n
  have hc : ∀ u ∈ U₀, ‖M n z‖ ≤ dist z u := by
    have hc₁ : IsClosed {u : EllOne | ‖M n z‖ ≤ dist z u} := isClosed_le continuous_const (continuous_const.dist continuous_id)
    apply closure_minimal _ hc₁
    intro v hv
    obtain ⟨k, hk⟩ := M_span v hv
    change ‖M n z‖ ≤ dist z v
    rw [← M_norm_const z n (max n k) (le_max_left n k) (trunc_support a n), dist_eq_norm]
    simpa [map_sub, hk (max n k) (le_max_right n k)] using M_le (max n k) (z-v)
  have hh : ‖M n a‖ - 2 * tail a n ≤ delta a := by
    apply (Metric.le_infDist ⟨0, U₀.zero_mem⟩).mpr
    intro u hu
    have ht : ‖a - z‖ = tail a n := norm_sub_trunc _ _
    have hb := norm_add_le (M n (a-z)) (M n z)
    rw [← map_add, sub_add_cancel] at hb
    have hma := M_le n (a-z)
    have hd := dist_triangle z a u
    rw [dist_comm z a, dist_eq_norm a z, ht] at hd
    linarith [hc u hu]
  linarith

lemma abs_max_zero (a b : ℝ) : |max a 0 - max b 0| ≤ |a-b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm (max a 0), abs_sub_comm a]
    exact this b a (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max_right 0 h)), abs_of_nonneg (sub_nonneg.mpr h)]
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb, max_eq_left (hb.trans h)]
  · rw [max_eq_right hb]
    by_cases ha : 0 ≤ a
    · rw [max_eq_left ha]; linarith
    · rw [max_eq_right (le_of_not_ge ha)]; linarith

noncomputable def cut (t : ℝ) := (max (1-t) 0)^2

lemma cut_anti : Antitone cut := by
  intro a b h
  have h₁ : max (1-b) 0 ≤ max (1-a) 0 := max_le_max_right _ (by linarith)
  unfold cut
  exact pow_le_pow_left₀ (le_max_right _ _) h₁ 2

lemma cut_ge (a : ℝ) (ha : 1 ≤ a) : cut a = 0 := by
  simp [cut, max_eq_right (show 1-a ≤ 0 by linarith)]

lemma cut_lip (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |cut a-cut b| ≤ 2*|a-b| := by
  let u := max (1-a) 0
  let v := max (1-b) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have hu' : u ≤ 1 := max_le (by linarith) zero_le_one
  have hv' : v ≤ 1 := max_le (by linarith) zero_le_one
  change |u^2-v^2| ≤ _
  rw [show u^2-v^2 = (u-v)*(u+v) by ring, abs_mul, abs_of_nonneg (add_nonneg hu hv)]
  have huv : |u-v| ≤ |a-b| := by
    have hh := abs_max_zero (1-a) (1-b)
    convert hh using 1
    rw [show 1-a-(1-b) = b-a by ring, abs_sub_comm]
  calc
    _ ≤ |a-b| * (u+v) := mul_le_mul_of_nonneg_right huv (add_nonneg hu hv)
    _ ≤ |a-b| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = _ := by ring

noncomputable def hinge (u w : ℝ) := u^2 - (max (u-w) 0)^2

lemma hinge_order (w u v : ℝ) (hw : 0 ≤ w) (hu : 0 ≤ u) (huv : u ≤ v) :
    0 ≤ hinge v w - hinge u w ∧ hinge v w - hinge u w ≤ 2*w*(v-u) := by
  unfold hinge
  by_cases h₁ : w ≤ u
  · rw [max_eq_left (sub_nonneg.mpr (h₁.trans huv)), max_eq_left (sub_nonneg.mpr h₁)]
    constructor
    · nlinarith [mul_nonneg hw (sub_nonneg.mpr huv)]
    · ring_nf; exact le_rfl
  · have huw : u ≤ w := le_of_not_ge h₁
    rw [max_eq_right (sub_nonpos.mpr huw)]
    by_cases h₂ : w ≤ v
    · rw [max_eq_left (sub_nonneg.mpr h₂)]
      constructor
      · nlinarith [mul_nonneg hw (sub_nonneg.mpr h₂), mul_nonneg (sub_nonneg.mpr huw) (add_nonneg hw hu)]
      · nlinarith [sq_nonneg (w-u)]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h₂))]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ v+u by linarith)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 2*w-v-u by linarith)]

lemma hinge_lip (w u v : ℝ) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |hinge u w - hinge v w| ≤ 2*w*|u-v| := by
  wlog h : v ≤ u generalizing u v
  · rw [abs_sub_comm (hinge u w), abs_sub_comm u]
    exact this v u hv hu (le_of_not_ge h)
  obtain ⟨hh, hh'⟩ := hinge_order w v u hw hv h
  rw [abs_of_nonneg hh, abs_of_nonneg (sub_nonneg.mpr h)]
  exact hh'

lemma cut_hinge (b w : ℝ) (hw : 0 ≤ w) : cut b - cut (b+w) = hinge (max (1-b) 0) w := by
  have h : max (1-(b+w)) 0 = max (max (1-b) 0-w) 0 := by
    by_cases hb : 0 ≤ 1-b
    · rw [max_eq_left hb, show 1-(b+w) = 1-b-w by ring]
    · rw [max_eq_right (le_of_not_ge hb), max_eq_right (show (0:ℝ)-w ≤ 0 by linarith), max_eq_right (show 1-(b+w) ≤ 0 by linarith)]
  simp only [cut, hinge, h]

lemma cut_inc (b d u v : ℝ) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |(cut b-cut (b+u))-(cut d-cut (d+v))| ≤ 2*|u-v| + 2*v*|b-d| := by
  calc
    _ ≤ |(cut b-cut (b+u))-(cut b-cut (b+v))| + |(cut b-cut (b+v))-(cut d-cut (d+v))| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (by
      rw [show cut b-cut (b+u)-(cut b-cut (b+v)) = cut (b+v)-cut (b+u) by ring]
      have h := cut_lip (b+v) (b+u) (by positivity) (by positivity)
      rw [show b+v-(b+u) = v-u by ring, abs_sub_comm v u] at h
      exact h) (by
      rw [cut_hinge b v hv, cut_hinge d v hv]
      refine (hinge_lip v _ _ hv (le_max_right _ _) (le_max_right _ _)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [show 1-b-(1-d) = d-b by ring, abs_sub_comm d b] using abs_max_zero (1-b) (1-d))

lemma ratio_diff (A B p q s D : ℝ) (hs : 0 < s) (hp : s ≤ p) (hq : s ≤ q)
    (hB : 0 ≤ B) (hD : |p-q| ≤ D) :
    |A/p-B/q| ≤ |A-B|/s + (D/s)*(B/s) := by
  have hp' := hs.trans_le hp
  have hq' := hs.trans_le hq
  have hD' := (abs_nonneg _).trans hD
  rw [show A/p-B/q = (A-B)/p + ((q-p)/p)*(B/q) by field_simp <;> ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_div, abs_of_pos hp', abs_of_pos hq', abs_of_nonneg hB, abs_sub_comm q p]
  apply add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hs hp)
  apply mul_le_mul
  · exact (div_le_div_of_nonneg_right hD hp'.le).trans (div_le_div_of_nonneg_left hD' hs hp)
  · exact div_le_div_of_nonneg_left hB hs hq
  · positivity
  · positivity

noncomputable def qt (a : EllOne) (n : ℕ) : ℝ := cut (tail a n / delta a)
noncomputable def wt (a : EllOne) (n : ℕ) : ℝ := qt a (n+1) - qt a n
lemma qt_ge (a : EllOne) (ha : 0 < delta a) (n : ℕ) (h : delta a ≤ tail a n) :
    qt a n = 0 := cut_ge _ ((le_div_iff₀ ha).mpr (by simpa using h))
lemma qt_zero (a : EllOne) (ha : 0 < delta a) : qt a 0 = 0 :=
  qt_ge a ha 0 ((delta_le_norm a).trans_eq (tail_zero a).symm)
lemma wt_ge (a : EllOne) (ha : 0 < delta a) (n : ℕ) (h : delta a ≤ tail a (n+1)) :
    wt a n = 0 := by
  rw [wt, qt_ge a ha _ h, qt_ge a ha _ (h.trans (tail_anti a (Nat.le_succ n))), sub_self]
lemma wt_nonneg (a : EllOne) (n : ℕ) : 0 ≤ wt a n :=
  sub_nonneg.mpr (cut_anti (div_le_div_of_nonneg_right (tail_anti a (Nat.le_succ n)) (delta_nonneg a)))
lemma wt_sum (a : EllOne) (ha : 0 < delta a) : HasSum (wt a) 1 := by
  have hh (n : ℕ) : (∑ k ∈ Finset.range n, wt a k) = qt a n := by
    induction n with
    | zero => simp [qt_zero a ha]
    | succ n ih => rw [Finset.sum_range_succ, ih, wt, add_sub_cancel]
  apply (hasSum_iff_tendsto_nat_of_nonneg (wt_nonneg a) 1).mpr
  simp_rw [hh]
  have hc : Continuous cut := by unfold cut; fun_prop
  have ht : Tendsto (fun n => tail a n / delta a) atTop (𝓝 0) := by simpa using (tail_tendsto a).div_const (delta a)
  change Tendsto (cut ∘ (fun n => tail a n / delta a)) atTop (𝓝 1)
  have h0 : cut 0 = 1 := by norm_num [cut]
  rw [← h0]
  exact (hc.continuousAt (x := 0)).tendsto.comp ht

lemma wt_diff_summable (a b : EllOne) (ha : 0 < delta a) (hb : 0 < delta b) :
    Summable (fun n => |wt a n - wt b n|) := by
  simpa only [Real.norm_eq_abs] using (((wt_sum a ha).summable.sub (wt_sum b hb).summable).norm)

lemma close_scales (a b : EllOne) (h : ‖a-b‖ < min (delta a) (delta b)) :
    delta a ≤ 2*min (delta a) (delta b) ∧ delta b ≤ 2*min (delta a) (delta b) := by
  have hdd := abs_le.mp (delta_diff a b)
  rcases le_total (delta a) (delta b) with hh | hh
  · rw [min_eq_left hh] at h ⊢
    constructor <;> linarith [delta_nonneg a]
  · rw [min_eq_right hh] at h ⊢
    constructor <;> linarith [delta_nonneg b]

set_option maxHeartbeats 2000000 in
lemma wt_compare (a b : EllOne) (hclose : ‖a-b‖ < min (delta a) (delta b)) :
    (∑' n, |wt a n - wt b n|) ≤ 40 * (‖a-b‖ / min (delta a) (delta b)) := by
  classical
  let D := ‖a-b‖
  let s := min (delta a) (delta b)
  let rho := D/s
  have hD : 0 ≤ D := norm_nonneg _
  have hs : 0 < s := hD.trans_lt hclose
  have hsa : s ≤ delta a := min_le_left _ _
  have hsb : s ≤ delta b := min_le_right _ _
  have ha := hs.trans_le hsa
  have hb := hs.trans_le hsb
  have hrho : 0 ≤ rho := div_nonneg hD hs.le
  have hdd : |delta a - delta b| ≤ D := delta_diff a b
  obtain ⟨hda,hdb⟩ := close_scales a b hclose
  have hex : ∃ n : ℕ, tail a (n+1) ≤ delta a ∨ tail b (n+1) ≤ delta b := by
    obtain ⟨n, hn⟩ := (Filter.Tendsto.eventually_lt_const ha (tail_tendsto a)).exists
    exact ⟨n, Or.inl ((tail_anti a (Nat.le_succ n)).trans hn.le)⟩
  let N := Nat.find hex
  have htN : tail a (N+1) ≤ delta a ∨ tail b (N+1) ≤ delta b := Nat.find_spec hex
  have hsmall (n : ℕ) (hn : N+1 ≤ n) : tail a n ≤ 3*s ∧ tail b n ≤ 3*s := by
    have h := abs_le.mp (tail_diff a b n)
    rcases htN with ht | ht
    · have ht' := (tail_anti a hn).trans ht
      constructor <;> linarith
    · have ht' := (tail_anti b hn).trans ht
      constructor <;> linarith
  have hnormed (n : ℕ) (hn : N+1 ≤ n) : |tail a n / delta a-tail b n / delta b| ≤ 4*rho := by
    have h := ratio_diff (tail a n) (tail b n) _ _ s D hs hsa hsb (tail_nonneg b n) hdd
    have h₁ : |tail a n-tail b n| / s ≤ rho := div_le_div_of_nonneg_right (tail_diff a b n) hs.le
    have h₂ : tail b n / s ≤ 3 := (div_le_iff₀ hs).mpr (by linarith [(hsmall n hn).2])
    have h₃ := mul_le_mul_of_nonneg_left h₂ hrho
    linarith
  have hoff (n : ℕ) (hn : n < N) : wt a n = 0 ∧ wt b n = 0 := by
    have h := not_or.mp (Nat.find_min hex hn)
    exact ⟨wt_ge a ha n (le_of_not_ge h.1), wt_ge b hb n (le_of_not_ge h.2)⟩
  have hNzero : qt a N = 0 ∧ qt b N = 0 := by
    by_cases hn : N = 0
    · rw [hn]; exact ⟨qt_zero a ha, qt_zero b hb⟩
    · have h := not_or.mp (Nat.find_min hex (m := N-1) (by omega))
      rw [show N-1+1 = N by omega] at h
      exact ⟨qt_ge a ha _ (le_of_not_ge h.1), qt_ge b hb _ (le_of_not_ge h.2)⟩
  have hfirst : |wt a N - wt b N| ≤ 8*rho := by
    rw [wt, wt, hNzero.1, hNzero.2, sub_zero, sub_zero]
    have h := cut_lip (tail a (N+1)/delta a) (tail b (N+1)/delta b)
      (div_nonneg (tail_nonneg a _) ha.le) (div_nonneg (tail_nonneg b _) hb.le)
    exact h.trans (by linarith [hnormed (N+1) le_rfl])
  have hrest (n : ℕ) (hn : N+1 ≤ n) :
      |wt a n - wt b n| ≤ (2/s)*mass (a-b) n + (10*rho/s)*mass b n := by
    have hh := cut_inc (tail a (n+1)/delta a) (tail b (n+1)/delta b)
      (mass a n/delta a) (mass b n/delta b) (div_nonneg (tail_nonneg a _) ha.le)
      (div_nonneg (mass_nonneg a n) ha.le) (div_nonneg (mass_nonneg b n) hb.le)
    have hwa : cut (tail a (n+1)/delta a)-cut (tail a (n+1)/delta a+mass a n/delta a) = wt a n := by
      rw [← add_div, add_comm (tail a (n+1)), ← tail_step]
      rfl
    have hwb : cut (tail b (n+1)/delta b)-cut (tail b (n+1)/delta b+mass b n/delta b) = wt b n := by
      rw [← add_div, add_comm (tail b (n+1)), ← tail_step]
      rfl
    rw [hwa, hwb] at hh
    have h₁ := ratio_diff (mass a n) (mass b n) _ _ s D hs hsa hsb (mass_nonneg b n) hdd
    have h₂ := div_le_div_of_nonneg_right (mass_diff a b n) hs.le
    have h₃ := div_le_div_of_nonneg_left (mass_nonneg b n) hs hsb
    have h₄ := mul_le_mul (show 2*(mass b n/delta b) ≤ 2*(mass b n/s) by linarith)
      (hnormed (n+1) (by omega)) (abs_nonneg _) (mul_nonneg (by norm_num) (div_nonneg (mass_nonneg b n) hs.le))
    have h₅ : (2/s)*mass (a-b) n + (10*rho/s)*mass b n =
        2*(mass (a-b) n/s) + 2*(rho*(mass b n/s)) + (2*(mass b n/s))*(4*rho) := by ring
    rw [h₅]
    linarith
  let F := fun n => |wt a n - wt b n|
  have hF : Summable F := wt_diff_summable a b ha hb
  have hFs : Summable (fun k : ℕ => F (k+(N+1))) := (summable_nat_add_iff (N+1)).mpr hF
  have hsum := hF.sum_add_tsum_nat_add (N+1)
  have hvanish : ∑ n ∈ Finset.range N, F n = 0 := Finset.sum_eq_zero (fun n hn => by
    obtain ⟨h₁,h₂⟩ := hoff n (Finset.mem_range.mp hn)
    simp [F,h₁,h₂])
  rw [Finset.sum_range_succ, hvanish, zero_add] at hsum
  have hconst : (∑' k : ℕ, F (k+(N+1))) ≤ (2/s)*tail (a-b) (N+1) + (10*rho/s)*tail b (N+1) := by
    have hh := hFs.tsum_le_tsum (fun k => hrest (k+(N+1)) (by omega))
      (((summable_tail (a-b) (N+1)).mul_left (2/s)).add ((summable_tail b (N+1)).mul_left (10*rho/s)))
    rw [Summable.tsum_add ((summable_tail (a-b) (N+1)).mul_left (2/s))
      ((summable_tail b (N+1)).mul_left (10*rho/s)), tsum_mul_left, tsum_mul_left] at hh
    exact hh
  have h1 := mul_le_mul_of_nonneg_left (tail_le (a-b) (N+1)) (show 0 ≤ 2/s by positivity)
  have h2 := mul_le_mul_of_nonneg_left ((hsmall (N+1) le_rfl).2) (show 0 ≤ 10*rho/s by positivity)
  have h3 : (2/s)*D = 2*rho := by dsimp [rho]; ring
  have h4 : (10*rho/s)*(3*s) = 30*rho := by field_simp <;> ring
  change (∑' n, F n) ≤ _
  rw [← hsum]
  change F N ≤ 8*rho at hfirst
  linarith

lemma normsum_bound {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E} {g : ℕ → ℝ}
    (hg : Summable g) (h : ∀ n, ‖f n‖ ≤ g n) : ‖∑' n, f n‖ ≤ ∑' n, g n := by
  have hh := hg.of_nonneg_of_le (fun n => norm_nonneg (f n)) h
  exact (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum h hg)

noncomputable def res (a : EllOne) : EllOne :=
  if 0 < delta a then ∑' n, wt a n • M (n+1) a else 0

lemma res_summable (a : EllOne) (ha : 0 < delta a) : Summable (fun n => wt a n • M (n+1) a) := by
  apply Summable.of_norm
  apply ((wt_sum a ha).summable.mul_left ‖a‖).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (wt_nonneg a n), mul_comm ‖a‖]
  exact mul_le_mul_of_nonneg_left (M_le _ _) (wt_nonneg _ _)

lemma res_bound (a : EllOne) : ‖res a‖ ≤ 3*delta a := by
  by_cases ha : 0 < delta a
  · rw [res, if_pos ha]
    refine (normsum_bound ((wt_sum a ha).summable.mul_left (3*delta a)) (fun n => ?_)).trans_eq ?_
    · by_cases hw : wt a n = 0
      · simp [hw]
      · have hh : tail a (n+1) < delta a := lt_of_not_ge fun h => hw (wt_ge a ha n h)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (wt_nonneg a n), mul_comm (3*delta a)]
        exact mul_le_mul_of_nonneg_left ((M_est a (n+1)).trans (by linarith)) (wt_nonneg _ _)
    · rw [tsum_mul_left, (wt_sum a ha).tsum_eq, mul_one]
  · rw [res, if_neg ha, norm_zero]
    linarith [delta_nonneg a]

set_option maxHeartbeats 1000000 in
lemma res_close (a b : EllOne) (hclose : ‖a-b‖ < min (delta a) (delta b)) :
    ‖res a - res b‖ ≤ 321*‖a-b‖ := by
  let D := ‖a-b‖
  let s := min (delta a) (delta b)
  have hD : 0 ≤ D := norm_nonneg _
  have hs : 0 < s := hD.trans_lt hclose
  have ha : 0 < delta a := hs.trans_le (min_le_left _ _)
  have hb : 0 < delta b := hs.trans_le (min_le_right _ _)
  obtain ⟨hda,hdb⟩ := close_scales a b hclose
  have hw := wt_diff_summable a b ha hb
  rw [res, res, if_pos ha, if_pos hb, ← (res_summable a ha).tsum_sub (res_summable b hb)]
  have hpt (n : ℕ) : ‖wt a n • M (n+1) a - wt b n • M (n+1) b‖ ≤
      D*wt a n + (8*s)*|wt a n - wt b n| := by
    rw [show wt a n • M (n+1) a - wt b n • M (n+1) b =
        wt a n • M (n+1) (a-b) + (wt a n - wt b n) • M (n+1) b by
      rw [map_sub, smul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (wt_nonneg _ _), mul_comm D]
      exact mul_le_mul_of_nonneg_left (M_le _ _) (wt_nonneg _ _)
    · by_cases h : wt a n - wt b n = 0
      · simp [h]
      · have hit : tail b (n+1) ≤ 3*s := by
          by_cases hn : wt b n = 0
          · have hn' : wt a n ≠ 0 := by intro he; apply h; simp [he,hn]
            have haa : tail a (n+1) < delta a := lt_of_not_ge (fun hh => hn' (wt_ge a ha n hh))
            have he := (abs_le.mp (tail_diff a b (n+1))).1
            linarith
          · have hh : tail b (n+1) < delta b := lt_of_not_ge (fun hh => hn (wt_ge b hb n hh))
            linarith
        rw [norm_smul, Real.norm_eq_abs, mul_comm (8*s)]
        exact mul_le_mul_of_nonneg_left ((M_est b (n+1)).trans (by linarith)) (abs_nonneg _)
  refine (normsum_bound (((wt_sum a ha).summable.mul_left D).add (hw.mul_left (8*s))) hpt).trans ?_
  rw [Summable.tsum_add ((wt_sum a ha).summable.mul_left D) (hw.mul_left (8*s)),
    tsum_mul_left, tsum_mul_left, (wt_sum a ha).tsum_eq, mul_one]
  have hl := mul_le_mul_of_nonneg_left (wt_compare a b hclose) (show 0 ≤ 8*s by positivity)
  have hh : (8*s)*(40*(D/s)) = 320*D := by field_simp <;> ring
  change (8*s) * (∑' n, |wt a n - wt b n|) ≤ (8*s)*(40*(D/s)) at hl
  rw [hh] at hl
  linarith

lemma res_lip (a b : EllOne) : ‖res a - res b‖ ≤ 321*‖a-b‖ := by
  by_cases h : ‖a-b‖ < min (delta a) (delta b)
  · exact res_close a b h
  have hmin := le_of_not_gt h
  have hdiff := abs_le.mp (delta_diff a b)
  have h₁ := res_bound a
  have h₂ := res_bound b
  refine (norm_sub_le _ _).trans ?_
  rcases le_total (delta a) (delta b) with hh | hh
  · rw [min_eq_left hh] at hmin
    linarith [norm_nonneg (a-b)]
  · rw [min_eq_right hh] at hmin
    linarith [norm_nonneg (a-b)]

lemma ret_mem (a : EllOne) : a - res a ∈ U₀ := by
  by_cases ha : 0 < delta a
  · have hs := (wt_sum a ha).summable
    have hconst : (∑' n, wt a n • a) = a := by rw [hs.tsum_smul_const, (wt_sum a ha).tsum_eq, one_smul]
    have hh := (hs.smul_const a).sub (res_summable a ha)
    have he : (∑' n, (wt a n • a - wt a n • M (n+1) a)) = a - res a := by
      rw [(hs.smul_const a).tsum_sub (res_summable a ha), hconst, res, if_pos ha]
    rw [← he]
    apply closedU.mem_of_tendsto hh.hasSum.tendsto_sum_nat
    exact Filter.Eventually.of_forall (fun n => U₀.sum_mem (fun k hk => by
      rw [← smul_sub]
      exact U₀.smul_mem _ (sub_M_mem _ _)))
  · rw [res, if_neg ha, sub_zero]
    exact (delta_zero_iff a).mp (le_antisymm (le_of_not_gt ha) (delta_nonneg a))

end OMA145404

open OMA145404

theorem OMA.solution : type_of% @OMA.S_mo_145404.main := by
  let r : EllOne → U₀ := fun a => ⟨a-res a, ret_mem a⟩
  refine ⟨322, r, lipschitzWith_iff_dist_le_mul.mpr ?_, ?_⟩
  · intro a b
    change dist (a-res a) (b-res b) ≤ (322 : NNReal).val * dist a b
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_comm]
    have hh := res_lip a b
    have he := norm_sub_le (a-b) (res a-res b)
    norm_num at *
    linarith
  · intro u
    apply Subtype.ext
    change (u : EllOne) - res u = u
    rw [res, if_neg, sub_zero]
    rw [(delta_zero_iff _).mpr u.property]
    exact lt_irrefl _
