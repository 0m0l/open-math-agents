import OMAStatements.S_mo_251924

/-!
# MathOverflow 251924

We use the Garling norm with $p=1$ and $w_n=1/\sqrt{n+1}$.
See Albiac, Ansorena and Wallis, On Garling sequence spaces,
https://arxiv.org/abs/1703.07772, Sections 1, 4 and 5.

A test pairs increasing weight indices with increasing coordinates.
Allowing gaps among the weights gives the same supremum since closing
the gaps increases each weight. We require uniform decay of tail tests.

The key estimate is `growth`. A vector with small coordinates adds almost
its full norm to that of a fixed vector. Thus a sequence with norms bounded
below and square-root growth of sums must have large coordinates.
We apply this twice, using sparse differences of the competing basis to
transfer the estimate in one direction.
-/

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

def w (n : ℕ) : ℝ := 1 / Real.sqrt (n + 1)

lemma wp (n : ℕ) : 0 < w n := by unfold w; positivity

lemma w0 : w 0 = 1 := by simp [w]

lemma wa : Antitone w := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1))

def test (x : ℕ → K) (s : Finset ℕ) (f : ℕ → ℕ) : ℝ :=
  ∑ i ∈ s, ‖x (f i)‖ * w i

lemma test_add (x y : ℕ → K) (s : Finset ℕ) (f : ℕ → ℕ) :
    test (x + y) s f ≤ test x s f + test y s f := by
  unfold test
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (wp i).le

lemma test_mul (a : K) (x : ℕ → K) (s : Finset ℕ) (f : ℕ → ℕ) :
    test (a • x) s f = ‖a‖ * test x s f := by
  simp [test, mul_sum, mul_assoc]

def Small (x : ℕ → K) (N : ℕ) (C : ℝ) : Prop :=
  ∀ s f, StrictMonoOn f (s : Finset ℕ) → (∀ i ∈ s, N ≤ f i) → test x s f ≤ C

def space (K : Type) [RCLike K] : Submodule K (ℕ → K) where
  carrier := {x | (∃ C, Small x 0 C) ∧ ∀ ε : ℝ, 0 < ε → ∃ N, Small x N ε}
  zero_mem' := by
    constructor
    · exact ⟨0, fun s f _ _ => by simp [test]⟩
    · exact fun ε h => ⟨0, fun s f _ _ => by simpa [test] using h.le⟩
  add_mem' := by
    rintro x y ⟨⟨C,h⟩,hx⟩ ⟨⟨D,g⟩,hy⟩
    constructor
    · exact ⟨C+D, fun s f hf hn => (test_add x y s f).trans
        (add_le_add (h s f hf hn) (g s f hf hn))⟩
    · intro ε he
      obtain ⟨m,hm⟩ := hx (ε/2) (half_pos he)
      obtain ⟨n,hn⟩ := hy (ε/2) (half_pos he)
      refine ⟨max m n, fun s f hf hmn => (test_add x y s f).trans ?_⟩
      exact (add_le_add (hm s f hf fun i hi => (max_le_iff.mp (hmn i hi)).1)
        (hn s f hf fun i hi => (max_le_iff.mp (hmn i hi)).2)).trans (by linarith)
  smul_mem' := by
    rintro a x ⟨⟨C,h⟩,hx⟩
    constructor
    · refine ⟨‖a‖ * C, fun s f hf hn => ?_⟩
      rw [test_mul]
      exact mul_le_mul_of_nonneg_left (h s f hf hn) (norm_nonneg _)
    · intro ε he
      obtain ⟨n,hn⟩ := hx (ε / (‖a‖ + 1)) (by positivity)
      refine ⟨n, fun s f hf hg => ?_⟩
      rw [test_mul, mul_comm]
      have ht : 0 ≤ test x s f := sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (wp i).le
      linarith [(le_div_iff₀ (by positivity : 0 < ‖a‖ + 1)).mp (hn s f hf hg)]

def gauge (x : space K) : ℝ :=
  sSup {r | ∃ (s : Finset ℕ) (f : ℕ → ℕ), StrictMonoOn f s ∧ test x.val s f = r}

lemma test_le (x : space K) (s : Finset ℕ) (f : ℕ → ℕ) (hf : StrictMonoOn f s) :
    test x.val s f ≤ gauge x := by
  apply le_csSup _ (show _ ∈ {r | ∃ (t : Finset ℕ) (g : ℕ → ℕ),
    StrictMonoOn g t ∧ test x.val t g = r} from ⟨s,f,hf,rfl⟩)
  obtain ⟨C,h⟩ := x.property.1
  refine ⟨C, ?_⟩
  rintro _ ⟨t,g,hg,rfl⟩
  exact h t g hg fun i _ => Nat.zero_le _

lemma gauge_le (x : space K) {C : ℝ}
    (h : ∀ (s : Finset ℕ) f, StrictMonoOn f s → test x.val s f ≤ C) : gauge x ≤ C := by
  apply csSup_le
  · exact ⟨_, ∅, id, strictMono_id.strictMonoOn _, rfl⟩
  · rintro _ ⟨s,f,hf,rfl⟩
    exact h s f hf

lemma entry_le (x : space K) (i : ℕ) : ‖x.val i‖ ≤ gauge x := by
  simpa [test,w0] using test_le x {0} (fun n => n + i) (fun _ _ _ _ h => Nat.add_lt_add_right h i)

instance group (K : Type) [RCLike K] : NormedAddCommGroup (space K) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := gauge
      map_zero' := le_antisymm (gauge_le 0 fun s f _ => by simp [test])
        ((norm_nonneg _).trans (entry_le (0 : space K) 0))
      add_le' := fun x y => gauge_le _ fun s f hf =>
        (test_add x.val y.val s f).trans (add_le_add (test_le x s f hf) (test_le y s f hf))
      neg' := fun x => by
        apply le_antisymm
        · exact gauge_le _ fun s f hf => by simpa [test] using test_le x s f hf
        · exact gauge_le _ fun s f hf => by simpa [test] using test_le (-x) s f hf
      eq_zero_of_map_eq_zero' := fun x hx => by
        apply Subtype.ext
        funext i
        exact norm_le_zero_iff.mp ((entry_le x i).trans_eq hx) }

instance vector (K : Type) [RCLike K] : NormedSpace K (space K) :=
  NormedSpace.mk fun a x => gauge_le (a • x) fun s f hf => by
    change test (a • x.val) s f ≤ ‖a‖ * gauge x
    rw [test_mul]
    exact mul_le_mul_of_nonneg_left (test_le x s f hf) (norm_nonneg _)

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

instance (priority := high) gu (K : Type) [RCLike K] : UniformSpace (space K) :=
  (group K).toMetricSpace.toUniformSpace

instance (priority := high) gt (K : Type) [RCLike K] : TopologicalSpace (space K) :=
  (gu K).toTopologicalSpace

lemma joint (x y : ℕ → K) (s : Finset ℕ) (f : ℕ → ℕ) :
    test x s f ≤ test y s f + test (y - x) s f := by
  unfold test
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← add_mul, Pi.sub_apply, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right (by simpa [add_comm] using norm_add_le (x (f i) - y (f i)) (y (f i))) (wp i).le

instance complete (K : Type) [RCLike K] : CompleteSpace (space K) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hc (i : ℕ) : CauchySeq fun j => (u j).val i := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε he
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (entry_le (u m - u n) i) (by
      change ‖u m - u n‖ < ε
      rw [← dist_eq_norm]
      exact hN m hm n hn)
  choose x hx using fun i => cauchySeq_tendsto_of_complete (hc i)
  have h (ε : ℝ) (he : 0 < ε) : ∃ N, ∀ m ≥ N, Small ((u m).val - x) 0 ε := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε he
    refine ⟨N, fun m hm s f hf _ => ?_⟩
    have lim : Tendsto (fun j => test ((u m).val - (u j).val) s f) atTop
        (𝓝 (test ((u m).val - x) s f)) :=
      tendsto_finsetSum s fun i _ => (tendsto_const_nhds.sub (hx (f i))).norm.mul_const _
    apply le_of_tendsto lim
    filter_upwards [eventually_ge_atTop N] with j hj
    have hj' := hN m hm j hj
    rw [dist_eq_norm] at hj'
    exact (test_le (u m - u j) s f hf).trans hj'.le
  have xm : x ∈ space K := by
    constructor
    · obtain ⟨N,hN⟩ := h 1 one_pos
      exact ⟨‖u N‖ + 1, fun s f hf hg => (joint x _ s f).trans
        (add_le_add (test_le (u N) s f hf) (hN N le_rfl s f hf hg))⟩
    · intro ε he
      obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
      obtain ⟨M,hM⟩ := (u N).property.2 (ε/2) (half_pos he)
      exact ⟨M, fun s f hf hg => (joint x _ s f).trans
        ((add_le_add (hM s f hf hg) (hN N le_rfl s f hf fun _ _ => Nat.zero_le _)).trans
          (by linarith))⟩
  refine ⟨⟨x,xm⟩, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (gauge_le _ fun s f hf => hN m hm s f hf fun _ _ => Nat.zero_le _)
    (half_lt_self he)

def axis (K : Type) [RCLike K] (j : ℕ) : space K := by
  refine ⟨Pi.single j 1, ?_, ?_⟩
  · refine ⟨1, fun s f hf _ => ?_⟩
    unfold test
    by_cases h : ∃ i ∈ s, f i = j
    · obtain ⟨i,hi,rfl⟩ := h
      rw [sum_eq_single_of_mem i hi]
      · simpa using (wa (Nat.zero_le i)).trans_eq w0
      · intro k hk hki
        have hne : f k ≠ f i := fun e => hki (hf.injOn hk hi e)
        simp [Pi.single_eq_of_ne hne]
    · push Not at h
      rw [sum_eq_zero fun i hi => by simp [Pi.single_eq_of_ne (h i hi)]]
      exact zero_le_one
  · intro ε he
    refine ⟨j+1, fun s f _ hn => ?_⟩
    unfold test
    rw [sum_eq_zero fun i hi => by simp [Pi.single_eq_of_ne (ne_of_gt (Nat.lt_of_succ_le (hn i hi)))]]
    exact he.le

def ev (K : Type) [RCLike K] (i : ℕ) : StrongDual K (space K) :=
  (LinearMap.mkContinuous
    (show space K →ₗ[K] K from { toFun := fun x => x.val i
                                 map_add' := fun _ _ => rfl
                                 map_smul' := fun _ _ => rfl })
    1 fun x => by rw [one_mul]; exact entry_le x i)

lemma ev_axis (i j : ℕ) : ev K i (axis K j) = (Pi.single j (1 : K) : ℕ → K) i := rfl

lemma expand_coord (s : Finset ℕ) (a : ℕ → K) (i : ℕ) :
    ev K i (∑ j ∈ s, a j • axis K j) = if i ∈ s then a i else 0 := by
  simp [map_sum, ev_axis, Pi.single_apply]

lemma restrict_test (x : ℕ → K) (s : Finset ℕ) (f : ℕ → ℕ)
    (p : ℕ → Prop) [DecidablePred p] (h : ∀ i ∈ s, ¬p i → x (f i) = 0) :
    test x s f = test x (s.filter p) f := by
  exact (sum_subset (filter_subset _ _) fun i hi hn => by
    simp [h i hi fun hp => hn (mem_filter.mpr ⟨hi,hp⟩)]).symm

def canon (K : Type) [RCLike K] : UnconditionalSchauderBasis ℕ K (space K) where
  basis := axis K
  coord := ev K
  ortho := fun i j => by rw [ev_axis]; simp only [Pi.single_apply]; split <;> rfl
  expansion x := by
    change Tendsto (fun t : Finset ℕ => ∑ i ∈ t, ev K i x • axis K i) atTop (𝓝 x)
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨N,hN⟩ := x.property.2 _ (half_pos he)
    filter_upwards [eventually_ge_atTop (range N)] with t ht
    rw [dist_comm, dist_eq_norm]
    let y := x - ∑ i ∈ t, ev K i x • axis K i
    have hy (i : ℕ) : y.val i = if i ∈ t then 0 else x.val i := by
      change ev K i (x - _) = _
      rw [map_sub, expand_coord]
      split
      · exact sub_self _
      · exact sub_zero _
    refine lt_of_le_of_lt (gauge_le y ?_) (half_lt_self he)
    intro s f hf
    rw [restrict_test _ _ _ (fun i => f i ∉ t) (by
      intro i _ hi
      simp [hy, not_not.mp hi])]
    refine le_trans ?_ (hN (s.filter fun i => f i ∉ t) f
      (hf.mono (filter_subset _ _)) (fun i hi =>
        le_of_not_gt fun h => (mem_filter.mp hi).2 (ht (mem_range.mpr h))))
    exact sum_le_sum fun i hi => by simp [hy, (mem_filter.mp hi).2]


open OMA.S_mo_251924

lemma move_coord (s : Finset ℕ) (a : ℕ → K) (φ : ℕ → ℕ) (hφ : Function.Injective φ)
    (i : ℕ) : ev K (φ i) (∑ j ∈ s, a j • axis K (φ j)) = if i ∈ s then a i else 0 := by
  simp [map_sum, ev_axis, Pi.single_apply, hφ.eq_iff]

lemma move_zero (s : Finset ℕ) (a : ℕ → K) (φ : ℕ → ℕ)
    (i : ℕ) (hi : i ∉ s.image φ) : ev K i (∑ j ∈ s, a j • axis K (φ j)) = 0 := by
  rw [map_sum]
  exact sum_eq_zero fun j hj => by
    have hn : i ≠ φ j := fun h => hi (mem_image.mpr ⟨j,hj,h.symm⟩)
    simp [ev_axis, Pi.single_eq_of_ne hn]

lemma spread (s : Finset ℕ) (a : ℕ → K) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ‖∑ i ∈ s, a i • axis K i‖ = ‖∑ i ∈ s, a i • axis K (φ i)‖ := by
  let x := ∑ i ∈ s, a i • axis K i
  let y := ∑ i ∈ s, a i • axis K (φ i)
  have h (i : ℕ) : y.val (φ i) = x.val i :=
    (move_coord s a φ hφ.injective i).trans (expand_coord s a i).symm
  apply le_antisymm
  · refine gauge_le x fun t f hf => ?_
    refine le_trans ?_ (test_le y t (φ ∘ f) (fun _ hi _ hj hij => hφ (hf hi hj hij)))
    simp [test, h]
  · refine gauge_le y fun t f hf => ?_
    let u := t.filter fun i => f i ∈ s.image φ
    let g := Function.invFun φ ∘ f
    have hg (i : ℕ) (hi : i ∈ u) : φ (g i) = f i := by
      obtain ⟨j,_,hj⟩ := mem_image.mp (mem_filter.mp hi).2
      exact Function.invFun_eq ⟨j,hj⟩
    have gm : StrictMonoOn g u := by
      intro i hi j hj hij
      rw [← hφ.lt_iff_lt, hg i hi, hg j hj]
      exact hf (filter_subset _ _ hi) (filter_subset _ _ hj) hij
    rw [restrict_test _ _ _ (fun i => f i ∈ s.image φ) (fun i _ hn => move_zero s a φ _ hn)]
    refine le_trans ?_ (test_le x u g gm)
    exact sum_le_sum fun i hi => by
      change ‖y.val (f i)‖ * w i ≤ _
      rw [← hg i hi, h]

lemma sub (K : Type) [RCLike K] : Subsymmetric K (canon K) := by
  intro φ hφ
  refine ⟨1, le_rfl, fun s a => ?_⟩
  change ‖∑ i ∈ s, a i • axis K i‖ ≤ 1 * ‖∑ i ∈ s, a i • axis K (φ i)‖ ∧ _
  simpa only [one_mul, canon, spread s a φ hφ] using
    (and_self_iff.mpr (le_refl ‖∑ i ∈ s, a i • axis K (φ i)‖))

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

lemma mass (n : ℕ) : ∑ i ∈ range n, w i ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    unfold w
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
      sq_nonneg (Real.sqrt (n + 1 : ℝ) - Real.sqrt n)]

lemma cap_sum (s : Finset ℕ) (M : ℕ) :
    ∑ i ∈ s, (if i ≤ M then w i else 0) ≤ 2 * Real.sqrt (M + 1 : ℝ) := by
  rw [← sum_filter, ← Nat.cast_succ]
  refine le_trans ?_ (mass (M+1))
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr
    (Nat.lt_succ_of_le (mem_filter.mp hi).2)) fun i _ _ => (wp i).le

lemma conv (s : Finset ℕ) (g : ℕ → ℕ) (hg : StrictAntiOn g s) :
    ∑ i ∈ s, w (g i) * w i ≤ 4 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨j,hj,hmax⟩ := exists_max_image s (fun i => min i (g i)) h
  let M := min j (g j)
  let z := fun i => if i ≤ M then w i else 0
  have aux (i : ℕ) (hi : i ∈ s) : w (g i) * w i ≤ (z i + z (g i)) * w M := by
    have hi' : min i (g i) ≤ M := hmax i hi
    have hi'' : M ≤ max i (g i) := by
      rcases lt_or_ge i j with hij|hij
      · exact (min_le_right _ _).trans ((hg hi hj hij).le.trans (le_max_right _ _))
      · exact (min_le_left _ _).trans (hij.trans (le_max_left _ _))
    have hz (k : ℕ) : 0 ≤ z k := by unfold z; split; exact (wp _).le; exact le_rfl
    rcases le_total i (g i) with hle|hle
    · rw [min_eq_left hle] at hi'
      rw [max_eq_right hle] at hi''
      rw [mul_comm]
      exact mul_le_mul (by simpa [z,hi'] using hz (g i)) (wa hi'') (wp _).le
        (add_nonneg (hz _) (hz _))
    · rw [min_eq_right hle] at hi'
      rw [max_eq_left hle] at hi''
      exact mul_le_mul (by simpa [z,hi'] using hz i) (wa hi'') (wp _).le
        (add_nonneg (hz _) (hz _))
  refine (sum_le_sum aux).trans ?_
  rw [← sum_mul, sum_add_distrib, ← sum_image hg.injOn]
  refine (mul_le_mul_of_nonneg_right (add_le_add (cap_sum s M)
    (cap_sum (s.image g) M)) (wp M).le).trans ?_
  unfold w
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

lemma harmonic : ¬ Summable fun n => w n * w n := by
  have eq : (fun n => w n * w n) = fun n : ℕ => (↑(n+1) : ℝ)⁻¹ := by
    funext n
    rw [w, one_div, ← mul_inv, Real.mul_self_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
  rw [eq, summable_nat_add_iff (f := fun i : ℕ => (i : ℝ)⁻¹) 1]
  exact Real.not_summable_natCast_inv

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

open OMA.S_mo_251924

lemma combine (p : ℕ → ℕ) (hp : StrictMono p) (σ : ℕ → Equiv.Perm ℕ)
    (hσ : ∀ n i, i ∉ Ico (p n) (p (n+1)) → σ n i = i) :
    ∃ τ : Equiv.Perm ℕ, ∀ n i, i ∈ Ico (p n) (p (n+1)) → τ i = σ n i := by
  classical
  let R (i n : ℕ) := i ∈ Ico (p n) (p (n+1))
  have uniq {i m n} (hm : R i m) (hn : R i n) : m = n := by
    have a := mem_Ico.mp hm
    have b := mem_Ico.mp hn
    exact le_antisymm (Nat.le_of_lt_succ (hp.lt_iff_lt.mp (a.1.trans_lt b.2)))
      (Nat.le_of_lt_succ (hp.lt_iff_lt.mp (b.1.trans_lt a.2)))
  let F (g : ℕ → Equiv.Perm ℕ) (i : ℕ) := if h : ∃ n, R i n then g h.choose i else i
  have eq (g : ℕ → Equiv.Perm ℕ) (i n) (hi : R i n) : F g i = g n i := by
    have h : ∃ k, R i k := ⟨n,hi⟩
    simp only [F, dif_pos h, uniq h.choose_spec hi]
  have inv (g : ℕ → Equiv.Perm ℕ) (hg : ∀ n i, ¬R i n → g n i = i) (i : ℕ) :
      F (fun n => (g n).symm) (F g i) = i := by
    by_cases h : ∃ n, R i n
    · obtain ⟨n,hn⟩ := h
      have hg' : R (g n i) n := by
        by_contra hw
        have e : g n i = i := (g n).injective (hg n _ hw)
        exact hw (e.symm ▸ hn)
      rw [eq g i n hn, eq (fun k => (g k).symm) _ n hg']
      exact Equiv.symm_apply_apply _ _
    · simp [F,h]
  exact ⟨⟨F σ, F (fun n => (σ n).symm), inv σ hσ,
    inv (fun n => (σ n).symm) (fun n i hi => (σ n).symm_apply_eq.mpr (hσ n i hi).symm)⟩,
    fun n i hi => eq σ i n hi⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace K X]

def Tail (d : SchauderBasis K X) (N : ℕ) (C : ℝ) : Prop :=
  ∀ M > N, ∀ σ : Equiv.Perm ℕ, (∀ i, i ∉ Ico N M → σ i = i) →
    ∀ s : Finset ℕ, s ⊆ Ico N M → ∀ a : ℕ → K,
    ‖∑ i ∈ s, a i • d (σ i)‖ ≤ C * ‖∑ i ∈ s, a i • d i‖

/-- If the bounds fail on every tail, join disjoint finite counterexamples into one permutation. -/
lemma uniform_tail (d : SchauderBasis K X) (hd : SymmetricBasis K d) :
    ∃ N C, 1 ≤ C ∧ Tail d N C := by
  by_contra! h
  have bad (N : ℕ) := h N ((N : ℝ) + 1) (by simp)
  unfold Tail at bad
  push Not at bad
  choose M hM σ hσ s hs a ha using bad
  let p : ℕ → ℕ := Nat.rec 0 (fun _ j => M j)
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun i => hM (p i)
  obtain ⟨τ,hτ⟩ := combine p hp (fun i => σ (p i)) (fun i => hσ (p i))
  obtain ⟨C,_,hc⟩ := hd τ
  obtain ⟨n,hn⟩ := exists_nat_gt C
  apply (ha (p n)).not_ge
  have e := (hc (s (p n)) (a (p n))).2
  have eq : (∑ i ∈ s (p n), a (p n) i • d (τ i)) =
      ∑ i ∈ s (p n), a (p n) i • d (σ (p n) i) :=
    sum_congr rfl fun i hi => by rw [hτ n i (hs (p n) hi)]
  rw [eq] at e
  exact e.trans (mul_le_mul_of_nonneg_right (by
    have : (n : ℝ) ≤ p n := by exact_mod_cast hp.id_le n
    linarith) (norm_nonneg _))

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

open OMA.S_mo_251924

def ordered (b : UnconditionalSchauderBasis ℕ K (space K)) : SchauderBasis K (space K) where
  basis := b
  coord := b.coord
  ortho := b.ortho
  expansion x := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact (b.expansion x).tendsto_sum_nat

lemma reverse_bound (K : Type) [RCLike K] (N M : ℕ) :
    ‖∑ i ∈ Ico N M, (RCLike.ofReal (w (M-1-i)) : K) • axis K i‖ ≤ 4 := by
  let a := fun i => (RCLike.ofReal (w (M-1-i)) : K)
  let x := ∑ i ∈ Ico N M, a i • axis K i
  have hx (i : ℕ) : x.val i = if i ∈ Ico N M then a i else 0 := expand_coord _ _ _
  refine gauge_le x fun s f hf => ?_
  let t := s.filter fun i => f i ∈ Ico N M
  have ht (i : ℕ) (hi : i ∈ t) : f i ∈ Ico N M := (mem_filter.mp hi).2
  have hg : StrictAntiOn (fun i => M-1-f i) t := by
    intro i hi j hj hij
    have h1 := hf (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij
    have h2 := (mem_Ico.mp (ht j hj)).2
    change M-1-f j < M-1-f i
    omega
  rw [restrict_test _ _ _ (fun i => f i ∈ Ico N M) (by intro i _ hn; simp [hx,hn])]
  refine le_trans (sum_le_sum ?_) (conv t _ hg)
  intro i hi
  simp [hx,ht i hi,a, abs_of_pos (wp _)]

/-- Reversing a finite string of weights changes a bounded norm into a harmonic sum. -/
lemma not_sym (K : Type) [RCLike K] : ¬ SymmetricBasis K (ordered (canon K)) := by
  intro h
  obtain ⟨N,C,hC,bound⟩ := uniform_tail _ h
  apply harmonic
  refine summable_of_sum_range_le (c := C * 4) (fun i => mul_nonneg (wp i).le (wp i).le) ?_
  intro n
  by_cases hn : n = 0
  · simpa [hn] using (show (0 : ℝ) ≤ C * 4 by linarith)
  let M := N + n
  let r (i : ℕ) := if i ∈ Ico N M then N + (M-1-i) else i
  have hr : Function.Involutive r := by
    intro i
    unfold r
    split_ifs <;> simp only [mem_Ico] at * <;> omega
  let σ : Equiv.Perm ℕ := ⟨r,r,hr,hr⟩
  let a := fun i => (RCLike.ofReal (w (M-1-i)) : K)
  let y := ∑ i ∈ Ico N M, a i • axis K (σ i)
  have hy : ‖y‖ ≤ C * 4 :=
    (bound M (by omega) σ (fun i hi => show r i = i from if_neg hi) _ (Subset.refl _) a).trans
      (mul_le_mul_of_nonneg_left (reverse_bound K N M) (by linarith))
  refine le_trans ?_ ((test_le y (range n) (fun i => N+i)
    (fun _ _ _ _ hij => Nat.add_lt_add_left hij N)).trans hy)
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have hj : M-1-i ∈ Ico N M := mem_Ico.mpr (by omega)
  have hj' : M-1-(M-1-i) = i := by omega
  have he : σ (M-1-i) = N+i := by change r _ = _; simp only [r,if_pos hj,hj']
  have hv : y.val (N+i) = a (M-1-i) := by
    rw [← he]
    exact (move_coord _ _ _ σ.injective _).trans (if_pos hj)
  simp [hv,a,hj',abs_of_pos (wp _)]
end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

lemma paste (x : space K) (s t : Finset ℕ) (f g : ℕ → ℕ)
    (hf : StrictMonoOn f s) (hg : StrictMonoOn g t)
    (h : ∀ i ∈ s, ∀ j ∈ t, i < j ∧ f i < g j) :
    test x.val s f + test x.val t g ≤ ‖x‖ := by
  let u := fun i => if i ∈ s then f i else g i
  have dis : Disjoint s t := disjoint_left.mpr fun i hi hj =>
    (lt_irrefl i) (h i hi i hj).1
  have l (i) (hi : i ∈ s) : u i = f i := if_pos hi
  have r (i) (hi : i ∈ t) : u i = g i :=
    if_neg (fun hs => disjoint_left.mp dis hs hi)
  have hu : StrictMonoOn u (s ∪ t : Finset ℕ) := by
    intro i hi j hj hij
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · rw [l _ hi, l _ hj]; exact hf hi hj hij
    · rw [l _ hi, r _ hj]; exact (h i hi j hj).2
    · exact (not_lt_of_ge hij.le (h j hj i hi).1).elim
    · rw [r _ hi, r _ hj]; exact hg hi hj hij
  refine le_trans ?_ (test_le x _ u hu)
  unfold test
  rw [sum_union dis]
  exact add_le_add (sum_le_sum fun i hi => by rw [l _ hi])
    (sum_le_sum fun i hi => by rw [r _ hi])

lemma tiny_cost (y : space K) {δ : ℝ} (hy : ∀ j, ‖y.val j‖ ≤ δ)
    (s : Finset ℕ) (f : ℕ → ℕ) :
    test y.val s f ≤ s.card * δ := by
  have h : ∀ i ∈ s, ‖y.val (f i)‖ * w i ≤ δ := fun i _ =>
    (mul_le_of_le_one_right (norm_nonneg _) ((wa (Nat.zero_le i)).trans_eq w0)).trans (hy _)
  simpa only [test,sum_const,nsmul_eq_mul] using sum_le_sum h

lemma witness (x : space K) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset ℕ) (f : ℕ → ℕ), StrictMonoOn f s ∧ ‖x‖ < test x.val s f + ε := by
  by_contra! h
  have hx : ‖x‖ ≤ ‖x‖ - ε :=
    gauge_le x fun s f hf => le_sub_iff_add_le.mpr (h s f hf)
  linarith

/-- Keep a test for the first vector. Discard the few conflicting terms in a test for the second. -/
lemma growth (x : space K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : space K, (∀ j, ‖y.val j‖ ≤ δ) →
      ‖x‖ + ‖y‖ ≤ ‖x + y‖ + 5 * ε := by
  obtain ⟨s,f,hf,hs⟩ := witness x he
  obtain ⟨n,hn⟩ := x.property.2 ε he
  let A := s.sup id + 1
  let B := s.sup f + 1 + n
  let D : ℝ := s.card + (A : ℝ) + B + 1
  have hd : 0 < D := by unfold D; positivity
  let δ := ε / D
  have hd' : 0 < δ := div_pos he hd
  refine ⟨δ, hd', fun y hy => ?_⟩
  obtain ⟨t,g,hg,ht⟩ := witness y he
  let p := fun j => A ≤ j ∧ B ≤ g j
  let v := t.filter p
  let u := t.filter (fun j => ¬ p j)
  have hu : u.card ≤ A+B := by
    let z := fun j => if j < A then j else A + g j
    have hz : Set.InjOn z u := by
      intro i hi j hj e
      unfold z at e
      split_ifs at e <;> first | omega | exact hg.injOn (mem_filter.mp hi).1 (mem_filter.mp hj).1 (by omega)
    rw [← card_image_of_injOn hz]
    refine le_trans (card_le_card (show u.image z ⊆ range (A+B) from ?_)) (card_range _).le
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    have hj' : ¬(A ≤ j ∧ B ≤ g j) := (mem_filter.mp hj).2
    rw [mem_range]
    unfold z
    split <;> omega
  have hv : StrictMonoOn g v := hg.mono (filter_subset _ _)
  have hxv := hn v g hv (fun j hj => le_trans (show n ≤ B by unfold B; omega)
    (show B ≤ g j from (mem_filter.mp hj).2.2))
  have hcat := paste (x+y) s v f g hf hv (by
    intro i hi j hj
    have h1 : i ≤ s.sup id := le_sup (f := id) hi
    have h2 := le_sup (f := f) hi
    have h3 : A ≤ j ∧ B ≤ g j := (mem_filter.mp hj).2
    unfold A B at h3
    omega)
  have xl : test x.val s f ≤ test (x+y).val s f + test y.val s f := by
    simpa using joint x.val (x.val + y.val) s f
  have yl : test y.val v g ≤ test (x+y).val v g + test x.val v g := by
    simpa using joint y.val (x.val + y.val) v g
  have split : test y.val v g + test y.val u g = test y.val t g :=
    sum_filter_add_sum_filter_not _ _ _
  have hcost : test y.val s f + test y.val u g ≤ ε := by
    refine (add_le_add (tiny_cost y hy s f) (tiny_cost y hy u g)).trans ?_
    rw [← add_mul]
    have hu' : (u.card : ℝ) ≤ A + (B : ℝ) := by exact_mod_cast hu
    have de : D * δ = ε := mul_div_cancel₀ _ hd.ne'
    exact (mul_le_mul_of_nonneg_right (show (s.card : ℝ) + u.card ≤ D by
      unfold D; linarith) hd'.le).trans_eq de
  linarith

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

lemma large (x : ℕ → space K) {c C : ℝ} (hc : 0 < c)
    (hl : ∀ n, c ≤ ‖x n‖)
    (hu : ∀ s : Finset ℕ, ‖∑ i ∈ s, x i‖ ≤ C * Real.sqrt s.card) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ i, δ ≤ ‖(x n).val i‖ := by
  by_contra! h
  have lower (m : ℕ) : ∃ s : Finset ℕ, s.card = m ∧ (m : ℝ) * (c/2) ≤ ‖∑ i ∈ s, x i‖ := by
    induction m with
    | zero => exact ⟨∅, by simp⟩
    | succ m ih =>
      obtain ⟨s,hs,hs'⟩ := ih
      obtain ⟨δ,hd,hg⟩ := growth (∑ i ∈ s, x i) (show 0 < c/10 by positivity)
      obtain ⟨n,hn,hn'⟩ := h δ hd (s.sup id + 1)
      have hn'' : n ∉ s := fun hi => Nat.not_succ_le_self _
        (hn.trans (show n ≤ s.sup id from le_sup (f := id) hi))
      refine ⟨insert n s, by rw [card_insert_of_notMem hn'',hs], ?_⟩
      rw [sum_insert hn'',add_comm (x n), Nat.cast_succ]
      linarith [hg (x n) fun j => (hn' j).le, hl n]
  obtain ⟨m,hm⟩ := exists_nat_gt (max (C / (c/2)) 0)
  obtain ⟨s,hs,hs'⟩ := lower (m*m)
  have b := hs'.trans (hu s)
  rw [hs,Nat.cast_mul,Real.sqrt_mul_self (by positivity)] at b
  have p := (max_lt_iff.mp hm).2
  have q := (div_lt_iff₀ (half_pos hc)).mp (max_lt_iff.mp hm).1
  nlinarith [mul_lt_mul_of_pos_left q p]

lemma weight_sum (s : Finset ℕ) : ∑ i ∈ s, w i ≤ 2 * Real.sqrt s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    let i := s.max' h
    let u := s.erase i
    have hi : i ∈ s := max'_mem s h
    have hi' : i ∉ u := notMem_erase _ _
    have hiu : insert i u = s := insert_erase hi
    have hs := ih u (erase_ssubset hi)
    have hcard : u.card ≤ i := by
      refine le_trans (card_le_card (show u ⊆ range i from ?_)) (card_range i).le
      intro j hj
      exact mem_range.mpr (lt_of_le_of_ne (le_max' s j (mem_erase.mp hj).2) (mem_erase.mp hj).1)
    rw [← hiu, sum_insert hi', card_insert_of_notMem hi', Nat.cast_succ, add_comm]
    refine (add_le_add hs (wa hcard)).trans ?_
    unfold w
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (u.card : ℝ) + 1),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) u.card),
      sq_nonneg (Real.sqrt (u.card + 1 : ℝ) - Real.sqrt u.card)]

lemma democratic (s : Finset ℕ) (a : ℕ → K) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ s, a i • axis K i‖ ≤ 2 * Real.sqrt s.card := by
  let x := ∑ i ∈ s, a i • axis K i
  have hx (i : ℕ) : x.val i = if i ∈ s then a i else 0 := expand_coord _ _ _
  refine gauge_le x fun t f hf => ?_
  let u := t.filter fun i => f i ∈ s
  have hu : u.card ≤ s.card := by
    rw [← card_image_of_injOn (hf.mono (show (u : Set ℕ) ⊆ t from filter_subset _ _)).injOn]
    apply card_le_card
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  rw [restrict_test _ _ _ (fun i => f i ∈ s) (by intro i _ hn; simp [hx,hn])]
  refine le_trans (sum_le_sum ?_) ((weight_sum u).trans ?_)
  · intro i hi
    have h : f i ∈ s := (mem_filter.mp hi).2
    rw [hx, if_pos h]
    exact mul_le_of_le_one_left (wp i).le (ha _ h)
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hu)) (by norm_num)

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

open OMA.S_mo_251924
variable {X : Type} [NormedAddCommGroup X] [NormedSpace K X]

/-- Choosing signs successively bounds the diagonal sum by one signed double sum. -/
lemma diagonal (s : Finset ℕ) (F : ℕ → ℕ → X) (z : X) :
    ∃ r : ℕ → K, (∀ i, r i = 1 ∨ r i = -1) ∧
      ‖z + ∑ i ∈ s, F i i‖ ≤ ‖z + ∑ i ∈ s, ∑ j ∈ s, (r i * r j) • F i j‖ := by
  induction s using Finset.induction_on generalizing z with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨r,hr,hle⟩ := ih (z + F k k)
    let y := ∑ i ∈ s, ∑ j ∈ s, (r i * r j) • F i j
    let b := (∑ i ∈ s, r i • F i k) + ∑ j ∈ s, r j • F k j
    let x := z + F k k + y
    have hx : ‖x‖ ≤ max ‖x + b‖ ‖x - b‖ := by
      have hh := norm_add_le (x + b) (x - b)
      rw [show x + b + (x - b) = x + x by abel, ← two_smul K x, norm_smul] at hh
      norm_num at hh
      exact le_max_iff.mpr (by by_cases h : ‖x‖ ≤ ‖x+b‖; exact Or.inl h; right; linarith)
    rw [sum_insert hk, ← add_assoc]
    have L := hle.trans hx
    rcases le_max_iff.mp L with h|h
    · refine ⟨Function.update r k 1, fun i => ?_, ?_⟩
      · by_cases hi : i = k <;> simp [hi, hr]
      refine h.trans_eq (congrArg norm ?_)
      have he (i) (hi : i ∈ s) : Function.update r k 1 i = r i :=
        Function.update_of_ne (by exact ne_of_mem_of_not_mem hi hk) _ _
      simp only [sum_insert hk, Function.update_self, one_mul, one_smul, sum_add_distrib]
      simp +contextual only [he, mul_one, x,b,y]
      abel
    · refine ⟨Function.update r k (-1), fun i => ?_, ?_⟩
      · by_cases hi : i = k <;> simp [hi, hr]
      refine h.trans_eq (congrArg norm ?_)
      have he (i) (hi : i ∈ s) : Function.update r k (-1) i = r i :=
        Function.update_of_ne (by exact ne_of_mem_of_not_mem hi hk) _ _
      simp only [sum_insert hk, Function.update_self, neg_mul, mul_neg, one_mul, neg_neg,
        one_smul, neg_smul, sum_add_distrib, sum_neg_distrib]
      simp +contextual only [he, mul_one, x,b,y]
      abel

def Dom (K : Type) [RCLike K] {X : Type} [NormedAddCommGroup X] [NormedSpace K X]
    (x y : ℕ → X) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Finset ℕ) (a : ℕ → K),
    ‖∑ i ∈ s, a i • x i‖ ≤ C * ‖∑ i ∈ s, a i • y i‖

lemma Dom.trans {x y z : ℕ → X} (h : Dom K x y) (g : Dom K y z) : Dom K x z := by
  obtain ⟨C,hC,f⟩ := h
  obtain ⟨D,hD,b⟩ := g
  exact ⟨C*D, one_le_mul_of_one_le_of_one_le hC hD, fun s a => (f s a).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (b s a) (by linarith))⟩

lemma both {x y : ℕ → X} (h : Dom K x y) (g : Dom K y x) : EquivalentSequences K x y := by
  obtain ⟨C,hC,f⟩ := h
  obtain ⟨D,_,b⟩ := g
  exact ⟨max C D, le_max_of_le_left hC, fun s a =>
    ⟨(f s a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    (b s a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩⟩

lemma dirs {x y : ℕ → X} (h : EquivalentSequences K x y) : Dom K x y ∧ Dom K y x := by
  obtain ⟨C,hC,f⟩ := h
  exact ⟨⟨C,hC,fun s a => (f s a).1⟩,⟨C,hC,fun s a => (f s a).2⟩⟩

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

open OMA.S_mo_251924
variable {X : Type} [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X]

lemma abs_sum (s : Finset ℕ) (f : ℕ → ℝ) {B : ℝ}
    (h : ∀ t ⊆ s, |∑ i ∈ t, f i| ≤ B) : ∑ i ∈ s, |f i| ≤ 2*B := by
  let p := fun i => 0 ≤ f i
  rw [← sum_filter_add_sum_filter_not s p]
  have h1 := (abs_le.mp (h (s.filter p) (filter_subset _ _))).2
  have h2 := (abs_le.mp (h (s.filter fun i => ¬p i) (filter_subset _ _))).1
  have ep : (∑ i ∈ s.filter p, |f i|) = ∑ i ∈ s.filter p, f i :=
    sum_congr rfl fun i hi => abs_of_nonneg (mem_filter.mp hi).2
  rw [ep]
  have e : (∑ i ∈ s.filter (fun i => ¬p i), |f i|) = -∑ i ∈ s.filter (fun i => ¬p i), f i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)
  rw [e]
  linarith

lemma scalar_sum (s : Finset ℕ) (f : ℕ → K) {B : ℝ}
    (h : ∀ t ⊆ s, ‖∑ i ∈ t, f i‖ ≤ B) : ∑ i ∈ s, ‖f i‖ ≤ 4*B := by
  have hr := abs_sum s (fun i => RCLike.re (f i)) (B := B) fun t ht => by
    rw [← map_sum]
    exact (RCLike.abs_re_le_norm _).trans (h t ht)
  have hi := abs_sum s (fun i => RCLike.im (f i)) (B := B) fun t ht => by
    rw [← map_sum]
    exact (RCLike.abs_im_le_norm _).trans (h t ht)
  refine le_trans (sum_le_sum (g := fun i => |RCLike.re (f i)| + |RCLike.im (f i)|) ?_) ?_
  · intro i _
    have he := RCLike.norm_sq_eq_def (z := f i)
    nlinarith [sq_abs (RCLike.re (f i)), sq_abs (RCLike.im (f i)),
      mul_nonneg (abs_nonneg (RCLike.re (f i))) (abs_nonneg (RCLike.im (f i))),
      abs_nonneg (RCLike.re (f i)), abs_nonneg (RCLike.im (f i))]
  · rw [sum_add_distrib]; linarith

lemma proj_bound (b : UnconditionalSchauderBasis ℕ K X) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ (s : Finset ℕ) (x : X), ‖b.proj s x‖ ≤ P * ‖x‖ := by
  obtain ⟨P,h⟩ := b.exists_norm_proj_le
  exact ⟨max 1 P, le_max_left _ _, fun s x => ((b.proj s).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((h s).trans (le_max_right _ _)) (norm_nonneg _))⟩

lemma multiplier (b : UnconditionalSchauderBasis ℕ K X) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ (s : Finset ℕ) (φ : ℕ → ℕ), Function.Injective φ →
      ∀ (x : X) (a : ℕ → K) (D : ℝ), 0 ≤ D → (∀ i ∈ s, ‖a i‖ ≤ D) →
      ‖∑ i ∈ s, a i • (b.coord (φ i) x • b (φ i))‖ ≤ D * (P * ‖x‖) := by
  obtain ⟨P,hP,h⟩ := proj_bound b
  refine ⟨4*P,by linarith, fun s φ hf x a D hd ha => ?_⟩
  let y := fun i => b.coord (φ i) x • b (φ i)
  obtain ⟨g,hg,e⟩ := exists_dual_vector'' K (∑ i ∈ s, a i • y i)
  have aux : ∑ i ∈ s, ‖g (y i)‖ ≤ 4*(P*‖x‖) := by
    refine scalar_sum s (fun i => g (y i)) fun t _ => ?_
    rw [← map_sum]
    have eq : (∑ i ∈ t, y i) = b.proj (t.image φ) x := by
      rw [GeneralSchauderBasis.proj_apply, sum_image hf.injOn]
    rw [eq]
    exact (g.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hg).trans (h _ _))
  change ‖∑ i ∈ s, a i • y i‖ ≤ _
  have he := congrArg norm e
  rw [RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),map_sum] at he
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc 4 P]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left aux hd)
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg _)

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

open OMA.S_mo_251924
variable {X : Type} [NormedAddCommGroup X] [NormedSpace K X]

lemma coeff (b : UnconditionalSchauderBasis ℕ K X) (s : Finset ℕ) (φ : ℕ → ℕ)
    (hf : Function.Injective φ) (a : ℕ → K) (i : ℕ) :
    b.coord (φ i) (∑ j ∈ s, a j • b (φ j)) = if i ∈ s then a i else 0 := by
  simp [map_sum,b.ortho,Pi.single_apply,hf.eq_iff]

variable [CompleteSpace X]

/-- Large diagonal entries on two subsequences give domination by the first basis. -/
lemma extract (b c : UnconditionalSchauderBasis ℕ K X)
    (hb : Subsymmetric K b) (hc : Subsymmetric K c)
    (φ ψ : ℕ → ℕ) (hf : StrictMono φ) (hg : StrictMono ψ)
    {δ : ℝ} (hd : 0 < δ) (h : ∀ i, δ ≤ ‖c.coord (ψ i) (b (φ i))‖) :
    Dom K c b := by
  refine (dirs (hc ψ hg)).1.trans (Dom.trans ?_ (dirs (hb φ hf)).2)
  obtain ⟨P,hP,hp⟩ := multiplier b
  obtain ⟨Q,hQ,hq⟩ := multiplier c
  let u := fun i => c.coord (ψ i) (b (φ i))
  have hu (i) : u i ≠ 0 := norm_pos_iff.mp (hd.trans_le (h i))
  refine ⟨max 1 (Q * (δ⁻¹ * P)), le_max_left _ _, fun s a => ?_⟩
  let F := fun i j => (a j * (u j)⁻¹ * c.coord (ψ i) (b (φ j))) • c (ψ i)
  obtain ⟨r,hr,e⟩ := diagonal (K := K) s F 0
  rw [zero_add,zero_add] at e
  have he : (∑ i ∈ s, F i i) = ∑ i ∈ s, a i • c (ψ i) := by
    refine sum_congr rfl fun i _ => ?_
    change (a i * (u i)⁻¹ * u i) • _ = _
    rw [mul_assoc,inv_mul_cancel₀ (hu i),mul_one]
  rw [he] at e
  have hr' (i) : ‖r i‖ = 1 := by rcases hr i with h'|h' <;> simp [h']
  let x := ∑ j ∈ s, a j • b (φ j)
  let y := ∑ j ∈ s, (r j * (u j)⁻¹) • (a j • b (φ j))
  have hy : ‖y‖ ≤ δ⁻¹ * (P * ‖x‖) := by
    have a1 := hp s φ hf.injective x (fun i => r i * (u i)⁻¹) δ⁻¹ (by positivity)
      (fun i _ => by
        rw [norm_mul,hr',one_mul,norm_inv]
        exact inv_anti₀ hd (h i))
    refine le_trans (le_of_eq (congrArg norm ?_)) a1
    exact sum_congr rfl fun i hi => by unfold x; rw [coeff b s φ hf.injective,if_pos hi]
  have a2 := hq s ψ hg.injective y r 1 zero_le_one fun i _ => (hr' i).le
  rw [one_mul] at a2
  refine e.trans (le_trans (le_of_eq (congrArg norm ?_)) (a2.trans ?_))
  · refine sum_congr rfl fun i _ => ?_
    unfold y
    rw [map_sum,sum_smul,smul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [F,map_smul,smul_eq_mul,smul_smul]
    congr 1
    ring
  · refine (mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ Q)).trans ?_
    rw [← mul_assoc δ⁻¹, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

lemma pairs {R : ℕ → ℕ → Prop} (h : ∀ m, ∃ i > m, ∃ j > m, R i j) :
    ∃ φ ψ : ℕ → ℕ, StrictMono φ ∧ StrictMono ψ ∧ ∀ i, R (φ i) (ψ i) := by
  choose f hf g hg hfg using h
  let p : ℕ → ℕ := Nat.rec 0 (fun _ m => max (f m) (g m))
  exact ⟨f ∘ p, g ∘ p,
    strictMono_nat_of_lt_succ (fun n => lt_of_le_of_lt (le_max_left _ _) (hf (p (n+1)))),
    strictMono_nat_of_lt_succ (fun n => lt_of_le_of_lt (le_max_right _ _) (hg (p (n+1)))),
    fun i => hfg (p i)⟩

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

open OMA.S_mo_251924

def Slow (x : ℕ → space K) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ, ‖∑ i ∈ s, x i‖ ≤ C * Real.sqrt s.card

lemma slow_axis (K : Type) [RCLike K] : Slow (axis K) := by
  refine ⟨2,by norm_num,fun s => ?_⟩
  simpa using democratic s (fun _ => (1 : K)) (by simp)

lemma Slow.dom {x y : ℕ → space K} (hy : Slow y) (h : Dom K x y) : Slow x := by
  obtain ⟨C,hC,hc⟩ := hy
  obtain ⟨D,hD,hd⟩ := h
  have hd' : 0 < D := by linarith
  refine ⟨D*C, by positivity, fun s => ?_⟩
  have h1 := hd s (fun _ => 1)
  simp only [one_smul] at h1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (hc s) hd'.le)

lemma Slow.weak {x : ℕ → space K} (h : Slow x) (g : StrongDual K (space K))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, ‖g (x n)‖ < ε := by
  obtain ⟨C,hC,hc⟩ := h
  by_contra hn
  have hh (N : ℕ) : ∃ n > N, ε ≤ ‖g (x n)‖ := by
    by_contra! h'
    exact hn ((eventually_gt_atTop N).mono h')
  obtain ⟨φ,hφ,hf⟩ := Nat.exists_strictMono_subsequence hh
  obtain ⟨m,hm⟩ := exists_nat_gt (4 * ‖g‖ * C / ε)
  let s := (range (m*m)).image φ
  have hs : s.card = m*m := by simp [s,card_image_of_injective _ hφ.injective]
  have lo : ∑ _i ∈ s, ε ≤ ∑ i ∈ s, ‖g (x i)‖ := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hf j
  have hi : ∑ i ∈ s, ‖g (x i)‖ ≤ 4*(‖g‖ * (C * Real.sqrt s.card)) := by
    refine scalar_sum s (fun i => g (x i)) fun t ht => ?_
    rw [← map_sum]
    exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hc t).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (by exact_mod_cast card_le_card ht)) hC.le)) (norm_nonneg _))
  have H := lo.trans hi
  rw [sum_const,nsmul_eq_mul,hs,Nat.cast_mul,Real.sqrt_mul_self (by positivity)] at H
  have hm' : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  nlinarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ he).mp hm) hm']

lemma dist_lower (b : UnconditionalSchauderBasis ℕ K (space K)) (hb : Subsymmetric K b) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ ‖b i‖ := by
  have pos (i) : 0 < ‖b i‖ := norm_pos_iff.mpr (b.linearIndependent.ne_zero i)
  by_contra! h
  have aux (n m : ℕ) : ∃ i > m, ((n:ℝ)+1)*‖b i‖ < ‖b n‖ := by
    let s := range (m+1)
    have hs : s.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
    obtain ⟨j,hj,hm⟩ := exists_min_image s (fun i => ‖b i‖) hs
    obtain ⟨i,hi⟩ := h (min ‖b j‖ (‖b n‖ / ((n:ℝ)+1)))
      (lt_min (pos _) (div_pos (pos _) (by positivity)))
    rw [lt_min_iff] at hi
    exact ⟨i,lt_of_not_ge (fun e => hi.1.not_ge (hm i (mem_range.mpr (by omega)))),
      by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hi.2⟩
  choose f hf hg using aux
  let p : ℕ → ℕ := Nat.rec (f 0 0) (fun n j => f (n+1) j)
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun n => hf (n+1) (p n)
  obtain ⟨D,_,hd⟩ := hb p hp
  obtain ⟨n,hn⟩ := exists_nat_gt D
  have h1 := (hd {n+1} (fun _ => 1)).1
  simp only [sum_singleton,one_smul] at h1
  have h2 : ((↑(n+1) : ℝ)+1)*‖b (p (n+1))‖ < ‖b (n+1)‖ := hg (n+1) (p n)
  push_cast at h2
  nlinarith [pos (p (n+1))]

lemma comparison (b c : UnconditionalSchauderBasis ℕ K (space K))
    (hb : Subsymmetric K b) (hc : Subsymmetric K c) (hs : Slow b)
    {δ : ℝ} (hd : 0 < δ) (h : ∀ᶠ n in atTop, ∃ j, δ ≤ ‖c.coord j (b n)‖) :
    Dom K c b := by
  have aux (m : ℕ) : ∃ i > m, ∃ j > m, δ ≤ ‖c.coord j (b i)‖ := by
    have hh : ∀ᶠ n in atTop, ∀ j ∈ range (m+1), ‖c.coord j (b n)‖ < δ :=
      (eventually_all_finset _).mpr fun j _ => hs.weak (c.coord j) hd
    obtain ⟨i,hi,hi',j,hj⟩ := ((eventually_gt_atTop m).and (hh.and h)).exists
    exact ⟨i,hi,j,lt_of_not_ge (fun e => hj.not_gt (hi' j (mem_range.mpr (by omega)))),hj⟩
  obtain ⟨φ,ψ,hφ,hψ,h'⟩ := pairs aux
  exact extract b c hb hc φ ψ hφ hψ hd h'

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

open OMA.S_mo_251924

lemma upper (b : UnconditionalSchauderBasis ℕ K (space K)) (hb : Subsymmetric K b) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ‖b i‖ ≤ C := by
  by_contra! h
  have aux (n m : ℕ) : ∃ i > m, ((n:ℝ)+1)*‖b n‖ < ‖b i‖ := by
    let s := range (m+1)
    have hs : s.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
    obtain ⟨j,hj,hm⟩ := exists_max_image s (fun i => ‖b i‖) hs
    obtain ⟨i,hi⟩ := h (‖b j‖ + ((n:ℝ)+1)*‖b n‖ + 1) (by positivity)
    exact ⟨i,lt_of_not_ge (fun e => by
      have he := hm i (mem_range.mpr (by omega))
      nlinarith [norm_nonneg (b n),Nat.cast_nonneg (α := ℝ) n]),
      by linarith [norm_nonneg (b j)]⟩
  choose f hf hg using aux
  let p : ℕ → ℕ := Nat.rec (f 0 0) (fun n j => f (n+1) j)
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun n => hf (n+1) (p n)
  obtain ⟨D,_,hd⟩ := hb p hp
  obtain ⟨n,hn⟩ := exists_nat_gt D
  have h1 := (hd {n+1} (fun _ => 1)).2
  simp only [sum_singleton,one_smul] at h1
  have h2 : ((↑(n+1) : ℝ)+1)*‖b (n+1)‖ < ‖b (p (n+1))‖ := hg (n+1) (p n)
  push_cast at h2
  nlinarith [norm_nonneg (b (n+1))]

lemma vanishes (x : space K) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ i ≥ N, ‖x.val i‖ ≤ ε := by
  obtain ⟨N,hN⟩ := x.property.2 ε he
  refine ⟨N,fun i hi => ?_⟩
  simpa [test,w0] using hN {0} (fun n => n + i)
    (fun _ _ _ _ h => Nat.add_lt_add_right h i) (fun _ _ => hi.trans (Nat.le_add_left _ _))

/-- Pair nearby finite prefixes. At each coordinate only one difference can be large. -/
lemma sparse (b : UnconditionalSchauderBasis ℕ K (space K)) (hb : Subsymmetric K b) :
    ∃ (φ ψ : ℕ → ℕ) (B : ℝ), StrictMono φ ∧ StrictMono ψ ∧
    (∀ i j, φ i ≠ ψ j) ∧ 0 < B ∧ ∀ (s : Finset ℕ) (k : ℕ),
      ∑ i ∈ s, ‖(b (φ i) - b (ψ i)).val k‖ ≤ B := by
  obtain ⟨C,hC,hc⟩ := upper b hb
  have aux (m : ℕ) : ∃ i j M : ℕ, m < i ∧ i < j ∧ j < M ∧
      ∀ k, k ∉ Ico m M → ‖(b i - b j).val k‖ ≤ (1 / (2:ℝ))^m := by
    let x (i : ℕ) : Fin m → K := fun k => (b i).val k
    have hx (i : ℕ) : x i ∈ Metric.closedBall 0 C := by
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hC.le]
      exact fun k => (entry_le (b i) k).trans (hc _)
    obtain ⟨y,_,φ,hφ,hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hx
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ((1 / (2:ℝ))^m) (by positivity)
    let a := m+n+1
    let i := φ a
    let j := φ (a+1)
    obtain ⟨N,hN⟩ := vanishes (b i - b j) (show 0 < (1 / (2:ℝ))^m by positivity)
    refine ⟨i,j,N+j+1, lt_of_lt_of_le (show m < a by unfold a; omega) (hφ.id_le a),
      hφ (Nat.lt_succ_self _), by omega, fun k hk => ?_⟩
    by_cases hkm : k < m
    · have he := hn a (by unfold a; omega) (a+1) (by unfold a; omega)
      rw [dist_eq_norm] at he
      exact (norm_le_pi_norm (x i - x j) (⟨k,hkm⟩ : Fin m)).trans he.le
    · exact hN k (by simp only [mem_Ico] at hk; omega)
  choose f g M hf hg hM h using aux
  let p : ℕ → ℕ := Nat.rec 0 (fun _ m => M m)
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun n =>
    (hf (p n)).trans ((hg _).trans (hM _))
  have sep {i j} (hij : i < j) : g (p i) < f (p j) :=
    lt_trans (hM _) (lt_of_le_of_lt (hp.monotone (show i+1 ≤ j from hij)) (hf _))
  refine ⟨f ∘ p,g ∘ p,2*C+2, fun i j hij => (hg _).trans (sep hij),
    fun i j hij => (sep hij).trans (hg _), ?_, by positivity, fun s k => ?_⟩
  · intro i j
    rcases lt_trichotomy i j with h'|rfl|h'
    · exact ((hg _).trans ((sep h').trans (hg _))).ne
    · exact (hg _).ne
    · exact (sep h').ne'
  let u := fun i => ‖(b (f (p i)) - b (g (p i))).val k‖
  have cost (t : Finset ℕ) (ht : ∀ i ∈ t, k ∉ Ico (p i) (p (i+1))) :
      ∑ i ∈ t, u i ≤ 2 := by
    refine le_trans (sum_le_sum fun i hi => h (p i) k (ht i hi)) ?_
    rw [← sum_image hp.injective.injOn]
    exact (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
      tsum_geometric_two
  change ∑ i ∈ s, u i ≤ _
  by_cases z : ∃ i ∈ s, k ∈ Ico (p i) (p (i+1))
  · obtain ⟨i,hi,hk⟩ := z
    rw [← add_sum_erase _ _ hi]
    refine add_le_add ?_ (cost _ ?_)
    · exact (entry_le (b (f (p i)) - b (g (p i))) k).trans
        ((norm_sub_le (b (f (p i))) (b (g (p i)))).trans (show _ ≤ 2*C by linarith [hc (f (p i)),hc (g (p i))]))
    · intro j hj hj'
      have h1 := mem_Ico.mp hk
      have h2 := mem_Ico.mp hj'
      have h3 : i < j+1 := hp.lt_iff_lt.mp (h1.1.trans_lt h2.2)
      have h4 : j < i+1 := hp.lt_iff_lt.mp (h2.1.trans_lt h1.2)
      exact (mem_erase.mp hj).1 (by omega)
  · push Not at z
    exact (cost s z).trans (by linarith)

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

open OMA.S_mo_251924

lemma diff_equiv (b : UnconditionalSchauderBasis ℕ K (space K)) (hb : Subsymmetric K b)
    {φ ψ : ℕ → ℕ} (hf : StrictMono φ) (hg : StrictMono ψ) (h : ∀ i j, φ i ≠ ψ j) :
    EquivalentSequences K b (fun i => b (φ i) - b (ψ i)) := by
  obtain ⟨C,hC,hc⟩ := hb φ hf
  obtain ⟨D,hD,hd⟩ := hb ψ hg
  obtain ⟨P,hP,hp⟩ := proj_bound b
  apply both
  · refine ⟨C*P,one_le_mul_of_one_le_of_one_le hC hP, fun s a => ?_⟩
    rw [mul_assoc]
    refine (hc s a).1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    refine le_trans (le_of_eq (congrArg norm ?_)) (hp (s.image φ) _)
    rw [map_sum]
    refine sum_congr rfl fun i hi => ?_
    have hn : ψ i ∉ s.image φ := by
      rintro he
      obtain ⟨j,_,hj⟩ := mem_image.mp he
      exact h j i hj
    rw [map_smul,map_sub,GeneralSchauderBasis.proj_apply_basis_mem,
      GeneralSchauderBasis.proj_apply_basis_mem,if_pos (mem_image_of_mem _ hi),if_neg hn,sub_zero]
  · refine ⟨C+D, by linarith, fun s a => ?_⟩
    simp only [smul_sub,sum_sub_distrib,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hc s a).2 (hd s a).2)

lemma transport (b : UnconditionalSchauderBasis ℕ K (space K)) (u : ℕ → space K)
    (h : EquivalentSequences K b u) :
    ∃ (T : space K → space K) (D : ℝ), 1 ≤ D ∧
      (∀ x, HasSum (fun i => b.coord i x • u i) (T x)) ∧
      (∀ x, ‖x‖ ≤ D * ‖T x‖) ∧
      ∀ s : Finset ℕ, ‖∑ i ∈ s, T (axis K i)‖ ≤ D * ‖∑ i ∈ s, axis K i‖ := by
  obtain ⟨D,hD,hd⟩ := h
  have hD' : 0 < D := by linarith
  have ht (x : space K) : Summable fun i => b.coord i x • u i := by
    rw [summable_iff_vanishing_norm]
    intro ε he
    obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp (b.expansion x).summable (ε/D)
      (by positivity)
    refine ⟨s,fun t ht => ((hd t (fun i => b.coord i x)).2).trans_lt ?_⟩
    rw [mul_comm]
    exact (lt_div_iff₀ hD').mp (hs t ht)
  let T := fun x => ∑' i, b.coord i x • u i
  have lim (x) : HasSum (fun i => b.coord i x • u i) (T x) := (ht x).hasSum
  have exp (x) : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, b.coord i x • b i) atTop (𝓝 x) :=
    b.expansion x
  refine ⟨T,D,hD,lim,?_,?_⟩
  · intro x
    exact le_of_tendsto_of_tendsto (exp x).norm (tendsto_const_nhds.mul (lim x).norm)
      (Eventually.of_forall fun t => (hd t (fun i => b.coord i x)).1)
  · intro s
    have hl : Tendsto (fun t : Finset ℕ => ∑ i ∈ s, ∑ j ∈ t, b.coord j (axis K i) • u j)
        atTop (𝓝 (∑ i ∈ s, T (axis K i))) :=
      tendsto_finsetSum s fun i _ => lim _
    refine le_of_tendsto_of_tendsto hl.norm
      (tendsto_const_nhds.mul (exp (∑ i ∈ s, axis K i)).norm) (Eventually.of_forall ?_)
    intro t
    dsimp only
    rw [sum_comm]
    simp only [map_sum,← sum_smul]
    exact (hd t (fun j => ∑ i ∈ s, b.coord j (axis K i))).2

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

open OMA.S_mo_251924

lemma big_coeff {y : space K} {u : ℕ → space K} {a : ℕ → K}
    (h : HasSum (fun i => a i • u i) y)
    {B δ : ℝ} (hb : 0 < B) (hd : 0 < δ)
    (hu : ∀ (s : Finset ℕ) (k : ℕ), ∑ i ∈ s, ‖(u i).val k‖ ≤ B)
    (k : ℕ) (hk : δ ≤ ‖y.val k‖) : ∃ j, δ/2/B ≤ ‖a j‖ := by
  by_contra! hn
  have he : Tendsto (fun s : Finset ℕ => ev K k (∑ i ∈ s, a i • u i)) atTop
      (𝓝 (ev K k y)) := ((ev K k).continuous.tendsto y).comp h
  have hh : ‖y.val k‖ ≤ δ/2 := by
    apply le_of_tendsto he.norm
    refine Eventually.of_forall fun s => ?_
    rw [map_sum]
    refine (norm_sum_le _ _).trans (le_trans ?_ (show δ/2/B * B ≤ δ/2 by
      rw [div_mul_cancel₀ _ hb.ne']))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu s k) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [map_smul,norm_smul]
      exact mul_le_mul_of_nonneg_right (hn i).le (norm_nonneg _)
  linarith

/-- Compare the two bases in both directions using large entries of their coordinate matrices. -/
lemma unique (b : UnconditionalSchauderBasis ℕ K (space K)) (hb : Subsymmetric K b) :
    EquivalentSequences K (canon K) b := by
  obtain ⟨φ,ψ,B,hφ,hψ,hfg,hB,hrow⟩ := sparse b hb
  let u := fun i => b (φ i) - b (ψ i)
  obtain ⟨T,D,hD,ht,hl,hu⟩ := transport b u (diff_equiv b hb hφ hψ hfg)
  have hd : 0 < D := by linarith
  obtain ⟨C,hC,hc⟩ := slow_axis K
  obtain ⟨c,hc',hl'⟩ := dist_lower (canon K) (sub K)
  have L (i : ℕ) : c/D ≤ ‖T (axis K i)‖ := by
    rw [div_le_iff₀ hd,mul_comm]
    exact (hl' i).trans (hl _)
  have U (s : Finset ℕ) : ‖∑ i ∈ s, T (axis K i)‖ ≤ D*C * Real.sqrt s.card := by
    rw [mul_assoc]
    exact (hu s).trans (mul_le_mul_of_nonneg_left (hc s) hd.le)
  obtain ⟨δ,hδ,N,hN⟩ := large (fun i => T (axis K i)) (div_pos hc' hd) L U
  have dom : Dom K b (canon K) := by
    refine comparison (canon K) b (sub K) hb (slow_axis K)
      (show 0 < δ/2/B by positivity) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨k,hk⟩ := hN n hn
    exact big_coeff (ht (axis K n)) hB hδ hrow k hk
  have slow : Slow b := (slow_axis K).dom dom
  obtain ⟨A,_,ha⟩ := slow
  obtain ⟨a,ha',hlo⟩ := dist_lower b hb
  obtain ⟨ε,he,M,hM⟩ := large b ha' hlo ha
  exact both (comparison b (canon K) hb (sub K) ((slow_axis K).dom dom) he
    ((eventually_ge_atTop M).mono hM)) dom

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

open OMA.S_mo_251924
variable {X : Type} [NormedAddCommGroup X] [NormedSpace K X]

lemma reindex (s : Finset ℕ) (a : ℕ → K) (f : ℕ → ℕ) (hf : Function.Injective f)
    (x : ℕ → X) :
    (∑ i ∈ s.image f, a (Function.invFun f i) • x i) =
      ∑ i ∈ s, a i • x (f i) := by
  rw [sum_image hf.injOn]
  exact sum_congr rfl fun i _ => by rw [Function.leftInverse_invFun hf i]

lemma Dom.move {x y : ℕ → X} (h : Dom K x y) (f : ℕ → ℕ) (hf : Function.Injective f) :
    Dom K (fun i => x (f i)) (fun i => y (f i)) := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C,hC,fun s a => ?_⟩
  have e := hc (s.image f) (fun i => a (Function.invFun f i))
  rw [reindex s a f hf, reindex s a f hf] at e
  exact e

lemma Tail.compare {d : SchauderBasis K X} {N : ℕ} {C : ℝ} (h : Tail d N C)
    (s : Finset ℕ) (a : ℕ → K) (f g : ℕ → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (lf : ∀ i ∈ s, N ≤ f i) (lg : ∀ i ∈ s, N ≤ g i) :
    ‖∑ i ∈ s, a i • d (g i)‖ ≤ C * ‖∑ i ∈ s, a i • d (f i)‖ := by
  let M := N + s.sup f + s.sup g + 1
  have fm (i) (hi : i ∈ s) : f i ∈ Ico N M :=
    mem_Ico.mpr ⟨lf i hi, by have := le_sup (f := f) hi; unfold M; omega⟩
  have gm (i) (hi : i ∈ s) : g i ∈ Ico N M :=
    mem_Ico.mpr ⟨lg i hi, by have := le_sup (f := g) hi; unfold M; omega⟩
  let F : s → {i // i ∈ Ico N M} := fun i => ⟨f i, fm _ i.property⟩
  let G : s → {i // i ∈ Ico N M} := fun i => ⟨g i, gm _ i.property⟩
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair F G
    (fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e)))
    (fun _ _ e => Subtype.ext (hg (congrArg Subtype.val e)))
  let σ := Equiv.Perm.subtypeCongr τ (Equiv.refl _)
  have hs (i) (hi : i ∈ s) : σ (f i) = g i := by
    unfold σ
    rw [Equiv.Perm.subtypeCongr.left_apply _ _ (fm i hi)]
    exact congrArg Subtype.val (hτ ⟨i,hi⟩)
  have he := h M (by unfold M; omega) σ (fun i hi =>
    Equiv.Perm.subtypeCongr.right_apply _ _ hi) (s.image f) (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact fm j hj) (fun i => a (Function.invFun f i))
  rw [reindex s a f hf (fun i => d (σ i)), reindex s a f hf d] at he
  have e : (∑ i ∈ s, a i • d (σ (f i))) = ∑ i ∈ s, a i • d (g i) :=
    sum_congr rfl fun i hi => by rw [hs i hi]
  rwa [e] at he

lemma cut (d : SchauderBasis K X) (n : ℕ) (s : Finset ℕ) (a : ℕ → K)
    (f : ℕ → ℕ) :
    d.proj n (∑ i ∈ s, a i • d (f i)) =
      ∑ i ∈ s.filter (fun i => f i < n), a i • d (f i) := by
  simp only [map_sum,map_smul,SchauderBasis.proj_apply_basis_mem,sum_filter,smul_ite,smul_zero]

lemma head_compare {d : SchauderBasis K X} {N : ℕ} {C : ℝ} (h : Tail d N C)
    (hc : 1 ≤ C) (f g : ℕ → ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (same : ∀ i, f i < N ↔ g i < N) (eq : ∀ i, f i < N → f i = g i) :
    Dom K (fun i => d (g i)) (fun i => d (f i)) := by
  let P := ‖d.proj N‖
  have hp : 0 ≤ P := norm_nonneg _
  refine ⟨P+C*(1+P), by nlinarith, fun s a => ?_⟩
  let p := fun i => f i < N
  let x := ∑ i ∈ s, a i • d (f i)
  let y := ∑ i ∈ s.filter p, a i • d (f i)
  have hy : ‖y‖ ≤ P * ‖x‖ := by
    unfold y p
    rw [← cut]
    exact (d.proj N).le_opNorm _
  have hy' : (∑ i ∈ s.filter p, a i • d (g i)) = y :=
    sum_congr rfl fun i hi => by rw [eq i (mem_filter.mp hi).2]
  let t := s.filter fun i => ¬p i
  have hz : (∑ i ∈ t, a i • d (f i)) = x - y :=
    eq_sub_of_add_eq' (sum_filter_add_sum_filter_not s p _)
  rw [← sum_filter_add_sum_filter_not s p,hy']
  refine (norm_add_le _ _).trans ?_
  rw [add_mul,mul_assoc]
  refine add_le_add hy ((h.compare t a f g hf hg
    (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
    (fun i hi => le_of_not_gt fun hi' => (mem_filter.mp hi).2 ((same i).mpr hi'))).trans ?_)
  rw [hz,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by gcongr)) (by linarith)




/-- Move the initial segment into the tail to obtain uniform bounds on all finite rearrangements. -/
lemma full_compare (d : SchauderBasis K X) (h : SymmetricBasis K d) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (s : Finset ℕ) (a : ℕ → K) (f g : ℕ → ℕ),
      Function.Injective f → Function.Injective g →
      ‖∑ i ∈ s, a i • d (g i)‖ ≤ D * ‖∑ i ∈ s, a i • d (f i)‖ := by
  obtain ⟨N,C,hC,hc⟩ := uniform_tail d h
  let F := fun i : ℕ => if i < N then i else i+N
  have hF : Function.Injective F := by
    intro i j e
    unfold F at e
    split_ifs at e <;> omega
  have lt (i) : id i < N ↔ F i < N := by
    simp only [id,F]; split <;> omega
  have eq (i) (hi : id i < N) : id i = F i := (if_pos hi).symm
  have d1 := head_compare hc hC id F Function.injective_id hF lt eq
  have d2 := head_compare hc hC F id hF Function.injective_id
    (fun i => (lt i).symm) (fun i hi => (eq i ((lt i).mpr hi)).symm)
  let r := fun i : ℕ => if i < N then i+N else if i < N+N then i-N else i
  have hr : Function.Involutive r := by
    intro i
    unfold r
    split_ifs <;> omega
  let σ : Equiv.Perm ℕ := ⟨r,r,hr,hr⟩
  have hs : ∀ i, N ≤ σ (F i) := by
    intro i
    change N ≤ r (F i)
    unfold r F
    split_ifs <;> omega
  obtain ⟨u,v⟩ := dirs (h σ)
  let y := fun i => d (σ (F i))
  have y1 : Dom K d y := d2.trans (u.move F hF)
  have y2 : Dom K y d := (v.move F hF).trans d1
  obtain ⟨A,hA,ha⟩ := y1
  obtain ⟨B,hB,hb⟩ := y2
  refine ⟨A*(C*B),one_le_mul_of_one_le_of_one_le hA
    (one_le_mul_of_one_le_of_one_le hC hB), fun s a f g hf hg => ?_⟩
  have e1 := ha (s.image g) (fun i => a (Function.invFun g i))
  have e2 := hb (s.image f) (fun i => a (Function.invFun f i))
  rw [reindex s a g hg,reindex s a g hg] at e1
  rw [reindex s a f hf,reindex s a f hf] at e2
  have e3 : ‖∑ i ∈ s, a i • y (g i)‖ ≤ C * ‖∑ i ∈ s, a i • y (f i)‖ :=
    hc.compare s a (σ ∘ F ∘ f) (σ ∘ F ∘ g)
      (σ.injective.comp (hF.comp hf)) (σ.injective.comp (hF.comp hg))
      (fun i _ => hs (f i)) (fun i _ => hs (g i))
  rw [mul_assoc A,mul_assoc C]
  exact e1.trans (mul_le_mul_of_nonneg_left
    (e3.trans (mul_le_mul_of_nonneg_left e2 (by linarith))) (by linarith))

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

open OMA.S_mo_251924
variable {X : Type} [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X]

lemma suppression (d : SchauderBasis K X) (h : SymmetricBasis K d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : Finset ℕ), t ⊆ s → ∀ a : ℕ → K,
      ‖∑ i ∈ t, a i • d i‖ ≤ C * ‖∑ i ∈ s, a i • d i‖ := by
  obtain ⟨D,hD,hd⟩ := full_compare d h
  obtain ⟨P,hp⟩ := d.exists_norm_proj_le
  have dpos : 0 < D := by linarith
  let B := max P 1
  have bp : 0 < B := lt_max_of_lt_right zero_lt_one
  refine ⟨D*(B*D), by positivity, fun s t ht a => ?_⟩
  let M := t.sup id + 1
  have hM (i) (hi : i ∈ t) : i < M := Nat.lt_succ_of_le (le_sup (f := id) hi)
  let f := fun i => if i ∈ t then i else i+M
  have hf : Function.Injective f := by
    intro i j e
    unfold f at e
    split_ifs at e with hi hj hj
    · exact e
    · have := hM i hi; omega
    · have := hM j hj; omega
    · omega
  have hcut : s.filter (fun i => f i < M) = t := by
    ext i
    by_cases hi : i ∈ t
    · simp [f,hi,ht hi,hM i hi]
    · simp [f,hi]
  have h1 : ‖∑ i ∈ t, a i • d i‖ ≤ D * ‖∑ i ∈ t, a i • d (f i)‖ :=
    hd t a f id hf Function.injective_id
  have h2 : ‖∑ i ∈ s, a i • d (f i)‖ ≤ D * ‖∑ i ∈ s, a i • d i‖ :=
    hd s a id f Function.injective_id hf
  have h3 := (d.proj M).le_opNorm (∑ i ∈ s, a i • d (f i))
  rw [cut,hcut] at h3
  rw [mul_assoc D, mul_assoc B]
  exact h1.trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul
    ((hp M).trans (le_max_left _ _)) h2 (norm_nonneg _) bp.le)) dpos.le)

lemma uncond (d : SchauderBasis K X) (h : SymmetricBasis K d) (x : X) :
    HasSum (fun i => d.coord i x • d i) x := by
  obtain ⟨C,hC,hc⟩ := suppression d h
  let a := fun i => d.coord i x
  have lim : Tendsto (fun n => ∑ i ∈ range n, a i • d i) atTop (𝓝 x) := by
    simpa only [SchauderBasis.proj_apply] using d.tendsto_proj x
  have hs : Summable (fun i => a i • d i) := by
    apply summable_iff_vanishing_norm.mpr
    intro ε he
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp lim.cauchySeq (ε/C) (by positivity)
    refine ⟨range n,fun t ht => ?_⟩
    let m := n + t.sup id + 1
    have hm : n ≤ m := by unfold m; omega
    have inc : t ⊆ range m \ range n := by
      intro i hi
      have hle : i ≤ t.sup id := le_sup (f := id) hi
      exact mem_sdiff.mpr ⟨mem_range.mpr (by unfold m; omega),disjoint_left.mp ht hi⟩
    have h1 := hn m hm n le_rfl
    rw [dist_eq_norm] at h1
    refine (hc _ _ inc a).trans_lt ?_
    rw [sum_sdiff_eq_sub (range_mono hm),mul_comm]
    exact (lt_div_iff₀ hC).mp h1
  have e := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat lim
  have e' := hs.hasSum
  rw [e] at e'
  exact e'

lemma sym_sub (d : SchauderBasis K X) (h : SymmetricBasis K d) :
    ∃ b : UnconditionalSchauderBasis ℕ K X, Subsymmetric K b ∧ b.basis = d.basis := by
  let b : UnconditionalSchauderBasis ℕ K X := ⟨d.basis,d.coord,d.ortho,uncond d h⟩
  obtain ⟨C,hC,hc⟩ := full_compare d h
  exact ⟨b,fun φ hφ => ⟨C,hC, fun s a =>
    ⟨hc s a φ id hφ.injective Function.injective_id,
     hc s a id φ Function.injective_id hφ.injective⟩⟩,rfl⟩

end Garling
end

noncomputable section
open Finset Filter Topology
namespace Garling
variable {K : Type} [RCLike K]

open OMA.S_mo_251924

lemma impossible (K : Type) [RCLike K] :
    ¬ ∃ d : SchauderBasis K (space K), SymmetricBasis K d := by
  rintro ⟨d,hd⟩
  obtain ⟨b,hb,e⟩ := sym_sub d hd
  have eq : EquivalentSequences K (canon K) d := by
    rw [← e]
    exact unique b hb
  obtain ⟨u,v⟩ := dirs eq
  apply not_sym K
  intro σ
  obtain ⟨p,q⟩ := dirs (hd σ)
  exact both (u.trans (p.trans (v.move σ σ.injective)))
    ((u.move σ σ.injective).trans (q.trans v))

end Garling
end

theorem OMA.solution : type_of% @OMA.S_mo_251924.main := by
  intro K inst
  exact ⟨Garling.space K, Garling.group K, Garling.vector K, Garling.complete K,
    Garling.canon K, Garling.sub K, fun b h => Garling.unique b h, Garling.impossible K⟩
