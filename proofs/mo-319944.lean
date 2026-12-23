import OMAStatements.S_mo_319944

open Filter Set OMA.S_mo_319944
open scoped Topology
noncomputable section
namespace OMA_Helpers

-- The lattice argument follows Samir Hamad, The Grothendieck property of Lipschitz
-- spaces over normed spaces, https://hexagonmath.org/pdf/2612.02454v1

abbrev U := Ultrafilter ℕ
def shift (k : ℕ) (u : U) : U := u.map (· + k)

-- A minimal closed shift-invariant set supplies a recurrent ultrafilter.
theorem recurrent : ∃ p : U, ∀ A ∈ p, ∃ M : ℕ, ∀ j : ℕ,
    ∃ k ≤ M, A ∈ shift k (shift j p) := by
  let S : Set (Set U) := {K | K.Nonempty ∧ IsClosed K ∧
    ∀ p ∈ K, ∀ j, shift j p ∈ K}
  obtain ⟨K, hK, hm⟩ := zorn_superset S (by
    intro c hc h
    rcases c.eq_empty_or_nonempty with h0 | h0
    · subst c
      exact ⟨univ, ⟨univ_nonempty, isClosed_univ, by simp⟩, by simp⟩
    have := h0.to_subtype
    have hd : Directed (· ⊇ ·) (fun i : c => i.val) := by
      intro i j
      rcases h.total i.prop j.prop with hij | hij
      · exact ⟨i, le_rfl, hij⟩
      · exact ⟨j, hij, le_rfl⟩
    have hd' := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      hd (fun i => (hc i.prop).1) (fun i => (hc i.prop).2.1.isCompact)
      (fun i => (hc i.prop).2.1)
    refine ⟨_, ⟨hd', isClosed_iInter fun i => (hc i.prop).2.1, ?_⟩,
      fun s hs => iInter_subset _ (⟨s,hs⟩ : c)⟩
    intro p hp j
    exact mem_iInter.mpr fun i => (hc i.prop).2.2 _ (mem_iInter.mp hp i) j)
  obtain ⟨p,hp⟩ := hK.1
  refine ⟨p, fun A hA => ?_⟩
  let V := fun k : ℕ => {u : U | A ∈ shift k u}
  have ho : ∀ k, IsOpen (V k) := fun k => ultrafilter_isOpen_basic ((· + k) ⁻¹' A)
  have hc : K ⊆ ⋃ k, V k := by
    intro q hq
    by_contra he
    have hs : K \ (⋃ k, V k) ∈ S := by
      refine ⟨⟨q,hq,he⟩, hK.2.1.sdiff (isOpen_iUnion ho), ?_⟩
      intro r hr j
      refine ⟨hK.2.2 r hr.1 j, fun hj => hr.2 ?_⟩
      obtain ⟨k,hk⟩ := mem_iUnion.mp hj
      apply mem_iUnion.mpr
      refine ⟨j+k, ?_⟩
      change A ∈ shift (j+k) r
      change A ∈ shift k (shift j r) at hk
      simpa [shift, Ultrafilter.map_map, Function.comp_def, add_assoc] using hk
    have hh := hm hs sdiff_subset hp
    apply hh.2
    exact mem_iUnion.mpr ⟨0, by change A ∈ shift 0 p; simpa [shift]⟩
  obtain ⟨s,hs⟩ := hK.2.1.isCompact.elim_finite_subcover V ho hc
  refine ⟨s.sup id, fun j => ?_⟩
  obtain ⟨k,hk,hv⟩ := mem_iUnion₂.mp (hs (hK.2.2 p hp j))
  exact ⟨k,Finset.le_sup (f := id) hk,hv⟩

def L {ι E : Type} [NormedAddCommGroup E] (p : Ultrafilter ι) (f : ι → E) :=
  limUnder (p : Filter ι) f

theorem conv {ι E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {p : Ultrafilter ι} {f : ι → E} {C : ℝ} (h : ∀ᶠ i in (p : Filter ι), ‖f i‖ ≤ C) :
    Tendsto f (p : Filter ι) (𝓝 (L p f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0 : E) C).ultrafilter_le_nhds (p.map f)
    (le_principal_iff.mpr (by
      change ∀ᶠ i in (p : Filter ι), f i ∈ Metric.closedBall 0 C
      simpa [Metric.mem_closedBall] using h))
  exact ⟨x,hx⟩

def u : U := Ultrafilter.of atTop

theorem large {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) : ∀ᶠ n in (u : Filter ℕ), P n :=
  h.filter_mono (Ultrafilter.of_le _)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def pack (f : X → ℂ) (C : ℝ)
    (ha : ∀ x y, f (x+y) = f x + f y) (hs : ∀ c : ℂ, ∀ x, f (c • x) = c * f x)
    (hb : ∀ x, ‖f x‖ ≤ C * ‖x‖) : Dual X :=
  LinearMap.mkContinuous (σ := RingHom.id ℂ) {toFun := f, map_add' := ha, map_smul' := hs} C hb

def cluster (f : ℕ → Dual X) (p : U) (C : ℝ)
    (h : ∀ᶠ i in (p : Filter ℕ), ‖f i‖ ≤ C) : Dual X := by
  have hb (x : X) : ∀ᶠ i in (p : Filter ℕ), ‖f i x‖ ≤ C * ‖x‖ := by
    filter_upwards [h] with i hi using (f i).le_of_opNorm_le hi _
  have ht (x : X) := conv (hb x)
  refine pack (fun x => L p fun i => f i x) C (fun x y => ?_) (fun c x => ?_)
    (fun x => le_of_tendsto (ht x).norm (hb x))
  · exact tendsto_nhds_unique (ht _) (by simpa only [map_add] using (ht x).add (ht y))
  · exact tendsto_nhds_unique (ht _) (by
      simpa only [map_smul, smul_eq_mul] using (ht x).const_mul c)

theorem cluster_apply (f : ℕ → Dual X) (p : U) (C : ℝ)
    (h : ∀ᶠ i in (p : Filter ℕ), ‖f i‖ ≤ C) (x : X) :
    Tendsto (fun i => f i x) (p : Filter ℕ) (𝓝 (cluster f p C h x)) :=
  conv (C := C * ‖x‖) (by filter_upwards [h] with i hi using (f i).le_of_opNorm_le hi _)

def D (j : ℕ) := (2 : ℝ)^j

theorem dp (j) : 0 < D j := by unfold D; positivity

-- Each large coefficient consumes a fixed amount of the remaining energy.
theorem weakNull (p : U) (hp : ∀ A ∈ p, ∃ M : ℕ, ∀ j : ℕ, ∃ k ≤ M,
    A ∈ shift k (shift j p)) (d : ℕ → ℕ)
    (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) (E : ℕ → ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (he : ∀ j y, 0 ≤ E j y ∧ E j y ≤ B ∧ E (j+1) y + ‖a j y‖^2 ≤ E j y)
    (hv : ∀ j y k, ‖a j (y+k) - a j y‖ ≤ B * k / D j)
    (ht : ∀ j, Tendsto (fun y => a j (y + d j)) (p : Filter ℕ) (𝓝 (b j))) :
    Tendsto b atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [dist_zero_right]
  by_contra hf
  have hm (i j y : ℕ) (h : i ≤ j) : E j y ≤ E i y := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => nlinarith [(he j y).2.2, sq_nonneg ‖a j y‖]
  have aux (n : ℕ) : ∃ i t : ℕ, ∀ᶠ y in (p : Filter ℕ),
      E i (y+t) ≤ B - n * (ε/2)^2 := by
    induction n with
    | zero => exact ⟨0,0, Eventually.of_forall fun y => by simpa using (he 0 y).2.1⟩
    | succ n ih =>
      obtain ⟨i,t,h⟩ := ih
      obtain ⟨M,hM⟩ := hp _ h
      have hl : Tendsto (fun j => B * ((M : ℝ)+t) / D j) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      obtain ⟨j,hj,hij,hj'⟩ := (show ∃ j, ¬ ‖b j‖ < ε ∧ i ≤ j ∧
          B * ((M : ℝ)+t) / D j < ε / 4 from
        ((show ∃ᶠ j in atTop, ¬ ‖b j‖ < ε by change ¬ ∀ᶠ j in atTop, ¬¬ ‖b j‖ < ε; simpa using hf).and_eventually
          ((eventually_ge_atTop i).and (hl.eventually (gt_mem_nhds (by positivity))))).exists)
      obtain ⟨k,hk,hk'⟩ := hM (d j)
      refine ⟨j+1,d j+k+t, ?_⟩
      change ∀ᶠ y in (p : Filter ℕ), E i (y+d j+k+t) ≤ B - n * (ε/2)^2 at hk'
      filter_upwards [hk', (ht j).norm.eventually
        (lt_mem_nhds (show 3 * ε / 4 < ‖b j‖ by linarith))] with y hy hy'
      have hvar := (hv j (y+d j) (k+t)).trans (show B * ((k+t : ℕ) : ℝ) / D j ≤
          B * ((M : ℝ) + t) / D j by
        push_cast
        have := dp j
        gcongr)
      have hn := norm_le_norm_sub_add (a j (y+d j)) (a j (y+d j+(k+t)))
      rw [norm_sub_rev] at hn
      simp only [add_assoc] at hy hvar hn hy' ⊢
      have ht' : ε / 2 ≤ ‖a j (y+(d j+(k+t)))‖ := by linarith
      push_cast
      nlinarith [(he j (y+(d j+(k+t)))).2.2, hm i j (y+(d j+(k+t))) hij]
  obtain ⟨n,hn⟩ := exists_nat_gt (B / (ε/2)^2)
  obtain ⟨i,t,h⟩ := aux n
  obtain ⟨y,hy⟩ := h.exists
  linarith [(he i (y+t)).1, (div_lt_iff₀ (by positivity : 0 < (ε/2)^2)).mp hn]

-- Pair neighboring horizontal intervals at every step.
def avg {K : Type} [Field K] : ℕ → (ℕ → K) → K
  | 0, f => f 0
  | n+1, f => avg n fun i => (f (2*i) + f (2*i+1)) / 2

theorem avg_const {K : Type} [Field K] [CharZero K] (n : ℕ) (c : K) :
    avg n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [avg, show (c+c)/2 = c by ring] using ih

theorem avg_add {K : Type} [Field K] (n : ℕ) (f g : ℕ → K) :
    avg n (fun i => f i + g i) = avg n f + avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [avg, ← ih]
    congr 1
    funext i
    ring

theorem avg_mul (n : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    avg n (fun i => c * f i) = c * avg n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [avg, ← ih]
    congr 1
    funext i
    ring

theorem avg_le (n : ℕ) (f g : ℕ → ℝ) (h : ∀ i, f i ≤ g i) :
    avg n f ≤ avg n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih => exact ih _ _ fun i => by gcongr <;> apply h

theorem avg_norm (n : ℕ) (f : ℕ → ℂ) {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) :
    ‖avg n f‖ ≤ C := by
  induction n generalizing f with
  | zero => exact h _
  | succ n ih =>
    apply ih
    intro i
    rw [norm_div]
    simp only [Complex.norm_ofNat]
    linarith [norm_add_le (f (2*i)) (f (2*i+1)), h (2*i), h (2*i+1)]

theorem avg_sq (n : ℕ) (f : ℕ → ℂ) :
    ‖avg n f‖ ^ 2 ≤ avg n (fun i => ‖f i‖^2) := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    refine (ih _).trans (avg_le n _ _ fun i => ?_)
    dsimp
    rw [norm_div, Complex.norm_ofNat]
    nlinarith [parallelogram_law_with_norm ℂ (f (2*i)) (f (2*i+1)),
      sq_nonneg ‖f (2*i) - f (2*i+1)‖]

def slope (f : ℕ → ℕ → ℂ) (j y i : ℕ) : ℂ :=
  (f ((i+1)*2^j) y - f (i*2^j) y) / (D j : ℂ)

def diff (f : ℕ → ℕ → ℂ) (j y i : ℕ) : ℂ :=
  (slope f j y (2*i) - slope f j y (2*i+1)) / 2

def en (f : ℕ → ℕ → ℂ) (j y N : ℕ) : ℝ :=
  avg (N-j) fun i => ‖slope f j y i‖^2

def co (f : ℕ → ℕ → ℂ) (j y N : ℕ) : ℂ :=
  avg (N-(j+1)) (diff f j y)

theorem decay (f : ℕ → ℕ → ℂ) (j y N : ℕ) (hj : j < N) :
    en f (j+1) y N + ‖co f j y N‖^2 ≤ en f j y N := by
  unfold co en
  rw [show N-j = N-(j+1)+1 by omega, avg]
  refine (add_le_add le_rfl (avg_sq _ _)).trans ?_
  rw [← avg_add]
  apply avg_le
  intro i
  have he : slope f (j+1) y i = (slope f j y (2*i) + slope f j y (2*i+1))/2 := by
    unfold slope D
    rw [show (i+1)*2^(j+1) = (2*i+1+1)*2^j by ring, show i*2^(j+1) = 2*i*2^j by ring]
    push_cast
    rw [pow_succ]
    ring
  dsimp only [diff]
  rw [he, norm_div, norm_div, Complex.norm_ofNat]
  linarith [parallelogram_law_with_norm ℂ (slope f j y (2*i)) (slope f j y (2*i+1))]

structure Grid (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  F : X → ℕ → ℕ → ℂ
  add : ∀ z w i y, F (z+w) i y = F z i y + F w i y
  mul : ∀ (c : ℂ) z i y, F (c • z) i y = c * F z i y
  lip : ∀ z i y i' y', ‖F z i y - F z i' y'‖ ≤
    2 * ‖z‖ * (|(i : ℝ) - i'| + |(y : ℝ) - y'|)

variable (G : Grid X)

theorem sl_bound (z : X) (j y i : ℕ) : ‖slope (G.F z) j y i‖ ≤ 2 * ‖z‖ := by
  rw [slope, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (dp j),
    div_le_iff₀ (dp j)]
  apply (G.lip ..).trans
  push_cast
  rw [add_mul, one_mul, add_sub_cancel_left, sub_self, abs_zero, add_zero, abs_of_pos (by positivity)]
  exact le_rfl

theorem df_bound (z : X) (j y i : ℕ) : ‖diff (G.F z) j y i‖ ≤ 2 * ‖z‖ := by
  rw [diff, norm_div, Complex.norm_ofNat]
  linarith [norm_sub_le (slope (G.F z) j y (2*i)) (slope (G.F z) j y (2*i+1)),
    sl_bound G z j y (2*i), sl_bound G z j y (2*i+1)]

theorem co_var (z : X) (j y k N : ℕ) :
    ‖co (G.F z) j (y+k) N - co (G.F z) j y N‖ ≤ 4 * ‖z‖ * k / D j := by
  have h (i : ℕ) : ‖G.F z i (y+k) - G.F z i y‖ ≤ 2 * ‖z‖ * k := by
    simpa using G.lip z i (y+k) i y
  have hs (i : ℕ) : ‖slope (G.F z) j (y+k) i - slope (G.F z) j y i‖ ≤ 4 * ‖z‖ * k / D j := by
    unfold slope
    rw [← sub_div, sub_sub_sub_comm, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (dp j)]
    apply div_le_div_of_nonneg_right _ (dp j).le
    apply (norm_sub_le _ _).trans
    linarith [h ((i+1)*2^j), h (i*2^j)]
  unfold co
  rw [sub_eq_add_neg, ← neg_one_mul, ← avg_mul, ← avg_add]
  apply avg_norm
  intro i
  rw [neg_one_mul, ← sub_eq_add_neg, diff, diff, ← sub_div, sub_sub_sub_comm,
    norm_div, Complex.norm_ofNat]
  have h' := (norm_sub_le _ _).trans (add_le_add (hs (2*i)) (hs (2*i+1)))
  linarith

def test (j y N : ℕ) : Dual X :=
  pack (fun z => co (G.F z) j y N) 2
    (by
      intro z w
      unfold co
      rw [← avg_add]
      congr 1
      funext i
      simp only [diff, slope, G.add]
      ring)
    (by
      intro c z
      unfold co
      rw [← avg_mul]
      congr 1
      funext i
      simp only [diff, slope, G.mul]
      ring)
    (fun z => avg_norm _ _ (df_bound G z j y))

theorem test_bd (j y N : ℕ) : ‖test G j y N‖ ≤ 2 :=
  (test G j y N).opNorm_le_bound (by norm_num) fun z => avg_norm _ _ (df_bound G z j y)

def row (j y : ℕ) : Dual X :=
  cluster (test G j y) u 2 (Eventually.of_forall (test_bd G j y))

theorem row_lim (z : X) (j y : ℕ) :
    Tendsto (co (G.F z) j y) (u : Filter ℕ) (𝓝 (row G j y z)) :=
  cluster_apply _ _ _ (Eventually.of_forall (test_bd G j y)) z

theorem row_bd (j y : ℕ) : ‖row G j y‖ ≤ 2 :=
  (row G j y).opNorm_le_bound (by norm_num) fun z =>
    le_of_tendsto (row_lim G z j y).norm (Eventually.of_forall fun _ => avg_norm _ _ (df_bound G z j y))

def d (j : ℕ) := 4 * 2^j
def seq (p : U) (j : ℕ) : Dual X :=
  cluster (fun y => row G j (y+d j)) p 2 (Eventually.of_forall fun _ => row_bd G j _)

theorem seq_lim (p : U) (hp : ∀ A ∈ p, ∃ M : ℕ, ∀ j : ℕ, ∃ k ≤ M,
    A ∈ shift k (shift j p)) (z : X) :
    Tendsto (fun j => seq G p j z) atTop (𝓝 0) := by
  let E := fun j y => L u (en (G.F z) j y)
  have he (j y N : ℕ) : 0 ≤ en (G.F z) j y N ∧ en (G.F z) j y N ≤ (2*‖z‖)^2 := by
    constructor
    · simpa only [en, avg_const] using avg_le (N-j) (fun _ => 0)
        (fun i => ‖slope (G.F z) j y i‖^2) (fun _ => sq_nonneg _)
    · exact (avg_le (N-j) (fun i => ‖slope (G.F z) j y i‖^2)
        (fun _ => (2*‖z‖)^2) (fun i => by gcongr; exact sl_bound G z j y i)).trans_eq (avg_const _ _)
  have ht (j y : ℕ) : Tendsto (en (G.F z) j y) (u : Filter ℕ) (𝓝 (E j y)) :=
    conv (C := (2*‖z‖)^2) (Eventually.of_forall fun N => by
      rw [Real.norm_eq_abs, abs_of_nonneg (he j y N).1]
      exact (he j y N).2)
  refine weakNull p hp d (fun j y => row G j y z) _ E ((2*‖z‖)^2 + 4*‖z‖)
    (by positivity) ?_ ?_ (fun j => cluster_apply _ _ _ (Eventually.of_forall
      fun y => row_bd G j (y+d j)) z)
  · intro j y
    refine ⟨ge_of_tendsto (ht j y) (Eventually.of_forall fun N => (he j y N).1),
      (le_of_tendsto (ht j y) (Eventually.of_forall fun N => (he j y N).2)).trans
        (le_add_of_nonneg_right (by positivity)), ?_⟩
    exact le_of_tendsto_of_tendsto ((ht (j+1) y).add ((row_lim G z j y).norm.pow 2))
      (ht j y) (large (by filter_upwards [eventually_gt_atTop j] with N hN using decay _ _ _ _ hN))
  · intro j y k
    apply (le_of_tendsto ((row_lim G z j (y+k)).sub (row_lim G z j y)).norm
      (Eventually.of_forall (co_var G z j y k))).trans
    have := dp j
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem fail (p : U) (hp : ∀ A ∈ p, ∃ M : ℕ, ∀ j : ℕ, ∃ k ≤ M,
    A ∈ shift k (shift j p)) (C : ℝ)
    (h : ∀ m : ℕ, ∃ z : X, ‖z‖ ≤ C ∧ ∀ j ≤ m, seq G p j z = 1) :
    ¬ IsGrothendieck X := by
  choose z hz he using h
  let J : X →L[ℂ] Dual (Dual X) := NormedSpace.inclusionInDoubleDual ℂ X
  have hb : ∀ᶠ n in (u : Filter ℕ), ‖J (z n)‖ ≤ ‖J‖ * C :=
    Eventually.of_forall fun n => (J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hz n) (norm_nonneg _))
  let w := cluster (fun n => J (z n)) u _ hb
  have hw (j) : w (seq G p j) = 1 :=
    tendsto_nhds_unique (cluster_apply _ _ _ hb _) (tendsto_const_nhds.congr' (large (by
      filter_upwards [eventually_ge_atTop j] with n hn using (he n j hn).symm)))
  intro hG
  have h0 := hG (seq G p) 0 (seq_lim G p hp) w
  simp only [hw, map_zero] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

open MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff
abbrev V := Coordinates 2
abbrev W := COne 2
abbrev B := Dual (Dual W)

-- Mollification realizes Lipschitz data in the bidual up to an additive constant.
def smooth (φ : ContDiffBump (0 : V)) (g : V → ℝ) :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] g

theorem smooth_lip (φ : ContDiffBump (0 : V)) (g : V → ℝ) (hg : LipschitzWith 1 g) :
    LipschitzWith 1 (smooth φ g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hi (z : V) : Integrable (fun t => φ.normed volume t * g (z-t)) volume :=
    (φ.continuous_normed.mul (hg.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.mul_right)
  simp only [smooth, convolution, lsmul_apply, smul_eq_mul, dist_eq_norm_sub,
    NNReal.coe_one, one_mul]
  rw [← integral_sub (hi x) (hi y)]
  refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const ‖x-y‖)
    (Eventually.of_forall fun t => ?_)).trans ?_
  · rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed _)]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed _)
    simpa [dist_eq_norm_sub] using hg.dist_le_mul (x-t) (y-t)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

theorem smooth_diff (φ : ContDiffBump (0 : V)) (g : V → ℝ) (hg : LipschitzWith 1 g) :
    ContDiff ℝ 1 (smooth φ g) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (n := 1) _ φ.contDiff_normed
    hg.continuous.locallyIntegrable

def pt (x : Cube 2) : V := fun i => x i

theorem pt_cont : Continuous pt := continuous_pi fun i => (continuous_apply i).subtype_val

theorem makeJet (g : V → ℝ) (hg : LipschitzWith 1 g) (hd : ContDiff ℝ 1 g) :
    ∃ a : W, ‖a‖ ≤ 1 ∧ ∀ x : Cube 2, a.val.1 x = ↑(g (pt x) - g 0) := by
  let f : V → ℂ := fun z => ↑(g z - g 0)
  have hc : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp (hd.sub contDiff_const)
  have hl : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [f, dist_eq_norm_sub, ← Complex.ofReal_sub] using hg.dist_le_mul x y
  let e (i : Fin 2) : V := Pi.single i 1
  let a : Jet 2 :=
    (⟨f ∘ pt, hc.continuous.comp pt_cont⟩, fun i =>
      ⟨fun x => fderiv ℝ f (pt x) (e i),
       ((hc.continuous_fderiv (by simp)).comp pt_cont).clm_apply continuous_const⟩)
  have ha : IsJet a := by
    intro x hx
    have h := (hc.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt (s := cubeSet 2)
    refine (h.congr (f₁ := extension a.1) ?_ ?_).congr_fderiv ?_
    · intro y hy
      simp [extension, hy]; rfl
    · simp [extension, hx]; rfl
    · apply ContinuousLinearMap.ext
      intro v
      have hv : ∑ i, v i • e i = v := by
        ext i
        simp [e, Finset.sum_apply, Pi.single_apply]
      simp only [differential, sum_apply, smulRight_apply, proj_apply]
      change _ = ∑ i, v i • (fderiv ℝ f x) (e i)
      simp_rw [← map_smul, ← map_sum, hv]
  refine ⟨⟨a,ha⟩, ?_, fun _ => rfl⟩
  change ‖a‖ ≤ 1
  apply norm_prod_le_iff.mpr
  constructor
  · apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro x
    have h : ‖pt x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      unfold pt
      rw [Real.norm_eq_abs, abs_of_nonneg (x i).prop.1]
      exact (x i).prop.2
    have h' := hl.dist_le_mul (pt x) 0
    rw [show f 0 = 0 by simp [f], dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at h'
    exact h'.trans h
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro x
    apply ((fderiv ℝ f (pt x)).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hl) (e i)).trans
    simp [e]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    by_cases h : j = i <;> simp [h]

def ev (x : Cube 2) : Dual W :=
  pack (fun a : W => a.val.1 x) 1 (fun _ _ => rfl) (fun _ _ => rfl)
    (fun a => by rw [one_mul]; exact (a.val.1.norm_coe_le_norm _).trans (norm_fst_le a.val))

def J : W →L[ℂ] B := NormedSpace.inclusionInDoubleDual ℂ W

theorem realize (g : V → ℝ) (hg : LipschitzWith 1 g) :
    ∃ z : B, ‖z‖ ≤ 1 ∧ ∀ x : Cube 2, z (ev x) = ↑(g (pt x) - g 0) := by
  let φ : ℕ → ContDiffBump (0 : V) := fun n =>
    ⟨(1 / ((n:ℝ)+1))/2, 1 / ((n:ℝ)+1), by positivity, by
      have : 0 < 1 / ((n:ℝ)+1) := by positivity
      linarith⟩
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hh (x : V) : Tendsto (fun n => smooth (φ n) g x) (u : Filter ℕ) (𝓝 (g x)) :=
    (ContDiffBump.convolution_tendsto_right_of_continuous ht hg.continuous x).mono_left
      (Ultrafilter.of_le _)
  choose a ha he using fun n => makeJet _ (smooth_lip (φ n) g hg) (smooth_diff (φ n) g hg)
  have hb : ∀ᶠ n in (u : Filter ℕ), ‖J (a n)‖ ≤ 1 :=
    Eventually.of_forall fun n => (J (a n)).opNorm_le_bound zero_le_one fun l => by
      rw [one_mul]
      exact (l.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (ha n))
  refine ⟨cluster _ _ _ hb, ?_, fun x => ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro l
    exact le_of_tendsto (cluster_apply _ _ _ hb l).norm (by
      filter_upwards [hb] with n hn using (J (a n)).le_of_opNorm_le hn _)
  · apply tendsto_nhds_unique (cluster_apply _ _ _ hb _)
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hh (pt x)).sub (hh 0))).congr (fun n => (he n x).symm)


theorem ev_bound (x y : Cube 2) : ‖ev x - ev y‖ ≤ 2 * ‖pt x - pt y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  let f' (z : V) := differential fun i => extension (a.val.2 i) z
  have hd (z : V) (hz : z ∈ cubeSet 2) :
      HasFDerivWithinAt (extension a.val.1) (f' z) (cubeSet 2) z := by
    simpa [f', extension, hz] using (show IsJet a.val from a.prop) z hz
  have hb (z : V) (hz : z ∈ cubeSet 2) : ‖f' z‖ ≤ 2 * ‖a‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    simp only [f', differential, Fin.sum_univ_two, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, extension, dif_pos hz]
    have h (i : Fin 2) : ‖w i • (a.val.2 i) (toCube z hz)‖ ≤ ‖w‖ * ‖a‖ := by
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm _ _) (((a.val.2 i).norm_coe_le_norm _).trans
        ((norm_le_pi_norm a.val.2 i).trans (norm_snd_le a.val))) (norm_nonneg _) (norm_nonneg _)
    apply (norm_add_le _ _).trans
    apply (add_le_add (h 0) (h 1)).trans
    exact le_of_eq (by ring)
  have hc : Convex ℝ (cubeSet 2) := by
    have h : cubeSet 2 = pi univ (fun _ : Fin 2 => Icc (0:ℝ) 1) := by
      ext x
      exact ⟨fun h i _ => h i, fun h i => h i (mem_univ _)⟩
    rw [h]
    exact convex_pi fun _ _ => convex_Icc _ _
  have hx : pt x ∈ cubeSet 2 := fun i => (x i).prop
  have hy : pt y ∈ cubeSet 2 := fun i => (y i).prop
  have h := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb hy hx
  rw [mul_right_comm (2:ℝ)]
  simp only [extension, dif_pos hx, dif_pos hy] at h
  exact h

-- Place successively finer finite grids in disjoint bands of the square.
def r (n : ℕ) := 1 / (4:ℝ)^(n+1)
def s (n : ℕ) := r n / (n+1)

theorem rp (n) : 0 < r n := by unfold r; positivity
theorem sp (n) : 0 < s n := by unfold s r; positivity
theorem step_le {n x : ℕ} (h : x ≤ n) : s n * x ≤ r n := by
  rw [s, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have := rp n
  gcongr
  exact_mod_cast h.trans (Nat.le_succ n)

def pos (n x y : ℕ) : V := ![2*r n + s n*x, s n*y]

theorem inside {n x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) : pos n x y ∈ cubeSet 2 := by
  have hr : r n ≤ 1/4 := by
    unfold r
    gcongr
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_add_left 1 n)
  have := sp n
  have := rp n
  intro i
  fin_cases i <;> simp [pos] <;> constructor <;> first | positivity | linarith [step_le hx, step_le hy]

def P (n x y : ℕ) : Cube 2 :=
  toCube (pos n (min x n) (min y n)) (inside (min_le_right ..) (min_le_right ..))

theorem ptP {n x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    pt (P n x y) = pos n x y := by
  change pos n (min x n) (min y n) = _
  rw [min_eq_left hx, min_eq_left hy]

theorem pos_dist (n x y i j : ℕ) : ‖pos n x y - pos n i j‖ ≤
    s n * (|(x:ℝ) - i| + |(y:ℝ) - j|) := by
  have := sp n
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  fin_cases k <;> simp [pos, ← mul_sub, abs_of_pos this]
  · gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
  · gcongr; exact le_add_of_nonneg_left (abs_nonneg _)

def val (z : B) (x y n : ℕ) :=
  (z (ev (P n x y)) - z (ev (P n 0 0))) / (s n : ℂ)

theorem val_bd (z : B) (x y i j : ℕ) :
    ∀ᶠ n in (u : Filter ℕ), ‖val z x y n - val z i j n‖ ≤
      2 * ‖z‖ * (|(x:ℝ) - i| + |(y:ℝ) - j|) := by
  apply large
  filter_upwards [eventually_ge_atTop x, eventually_ge_atTop y, eventually_ge_atTop i,
    eventually_ge_atTop j] with n hx hy hi hj
  rw [val, val, ← sub_div, sub_sub_sub_cancel_right, ← map_sub, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sp n), div_le_iff₀ (sp n)]
  have h := ev_bound (P n x y) (P n i j)
  rw [ptP hx hy, ptP hi hj] at h
  apply (z.le_opNorm _).trans
  apply (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (pos_dist n x y i j) (by norm_num))) (norm_nonneg z)).trans
  exact le_of_eq (by ring)

theorem val_lim (z : B) (x y : ℕ) :
    Tendsto (val z x y) (u : Filter ℕ) (𝓝 (L u (val z x y))) := by
  apply conv (C := 2 * ‖z‖ * (|(x:ℝ) - 0| + |(y:ℝ) - 0|))
  simpa [val] using val_bd z x y 0 0

def square : Grid B where
  F z x y := L u (val z x y)
  add z w i y := tendsto_nhds_unique (val_lim _ _ _) (((val_lim z i y).add
    (val_lim w i y)).congr (by intro n; simp [val]; ring))
  mul c z i y := tendsto_nhds_unique (val_lim _ _ _) (((val_lim z i y).const_mul c).congr
    (by intro n; simp [val]; ring))
  lip z i y x j := le_of_tendsto ((val_lim z i y).sub (val_lim z x j)).norm (val_bd ..)

theorem extend (R : V → ℝ → Prop)
    (h : ∀ x a y b, R x a → R y b → |a-b| ≤ dist x y) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ ∀ x a, R x a → g x = a := by
  classical
  let S := {x | ∃ a, R x a}
  let f (x : V) := if h : x ∈ S then Classical.choose h else (0:ℝ)
  have hf (x) (hx : x ∈ S) : R x (f x) := by
    rw [show f x = _ from dif_pos hx]
    exact Classical.choose_spec hx
  have hl : LipschitzOnWith 1 f S := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    simpa [Real.dist_eq] using h _ _ _ _ (hf x hx) (hf y hy)
  obtain ⟨g,hg,he⟩ := hl.extend_real
  refine ⟨g,hg,fun x a ha => ?_⟩
  have hx : x ∈ S := ⟨a,ha⟩
  rw [← he hx]
  simpa [sub_eq_zero] using h _ _ _ _ (hf x hx) ha

theorem sep {n m x y i j : ℕ} (hm : n < m) (hi : i ≤ m) :
    r n ≤ dist (pos n x y) (pos m i j) := by
  have h : 4*r m ≤ r n := by
    have h : r m ≤ r (n+1) := by
      unfold r
      gcongr <;> norm_num
      omega
    apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans
    unfold r
    rw [pow_succ (4:ℝ) (n+1)]
    exact le_of_eq (by ring)
  apply le_trans _ (dist_le_pi_dist (pos n x y) (pos m i j) 0)
  rw [Real.dist_eq]
  apply le_trans _ (le_abs_self _)
  simp only [pos, Matrix.cons_val_zero]
  have := sp n
  linarith [step_le hi, rp m, show 0 ≤ s n * x by positivity]

def dataSet (T : ℕ → ℕ → ℕ → Prop) (v : V) (a : ℝ) :=
  ∃ n x y t : ℕ, x ≤ n ∧ y ≤ n ∧ T x y t ∧ v = pos n x y ∧ a = s n * t

theorem interpolate (T : ℕ → ℕ → ℕ → Prop)
    (ht : ∀ x y t, T x y t → t ≤ x)
    (hl : ∀ x y t i j b, T x y t → T i j b → t ≤ b ∨
      t + i ≤ b + x ∨ t + x ≤ b + i ∨ t + j ≤ b + y ∨ t + y ≤ b + j) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ ∀ n x y t : ℕ, x ≤ n → y ≤ n → T x y t →
      g (pos n x y) = s n * t := by
  have hs (v a w c) (ha : dataSet T v a) (hc : dataSet T w c) : a - c ≤ dist v w := by
    obtain ⟨n,x,y,t,hx,hy,h,rfl,rfl⟩ := ha
    obtain ⟨m,i,j,b,hi,hj,h',rfl,rfl⟩ := hc
    have htn := (ht _ _ _ h).trans hx
    have hbm := (ht _ _ _ h').trans hi
    have hn := sp n
    have hm := sp m
    rcases lt_trichotomy n m with hnm | rfl | hnm
    · exact (sub_le_self _ (by positivity)).trans ((step_le htn).trans (sep hnm hi))
    · have h₀ := dist_le_pi_dist (pos n x y) (pos n i j) 0
      have h₁ := dist_le_pi_dist (pos n x y) (pos n i j) 1
      simp only [Real.dist_eq, pos, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_sub_add_left_eq_sub, abs_le] at h₀ h₁
      have hd := dist_nonneg (x := pos n x y) (y := pos n i j)
      rcases hl _ _ _ _ _ _ h h' with hh | hh | hh | hh | hh <;>
        have hh' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hh) hn.le <;>
        push_cast at hh' <;> linarith!
    · rw [dist_comm]
      have h' : r n ≤ r m := by unfold r; gcongr; norm_num
      exact (sub_le_self _ (by positivity)).trans
        ((step_le htn).trans (h'.trans (sep hnm hx)))
  obtain ⟨g,hg,he⟩ := extend (dataSet T) (by
    intro x a y b ha hb
    exact abs_sub_le_iff.mpr ⟨hs _ _ _ _ ha hb, (hs _ _ _ _ hb ha).trans_eq (dist_comm _ _)⟩)
  exact ⟨g,hg,fun n x y t hx hy h => he _ _ ⟨n,x,y,t,hx,hy,h,rfl,rfl⟩⟩

theorem spaced (p : U) (m : ℕ) :
    ∃ A ∈ p, ∀ a ∈ A, ∀ b ∈ A, a = b ∨ a + 10 * 2^m ≤ b ∨ b + 10 * 2^m ≤ a := by
  let M := 10 * 2^m
  have he (k : ℕ) (h : ∀ᶠ n in (p : Filter ℕ), n % M < k) :
      ∃ i, ∀ᶠ n in (p : Filter ℕ), n % M = i := by
    induction k with
    | zero => obtain ⟨n,hn⟩ := h.exists; omega
    | succ k ih =>
      have hh : ∀ᶠ n in (p : Filter ℕ), n % M < k ∨ n % M = k := by
        filter_upwards [h] with n hn; omega
      exact (Ultrafilter.eventually_or.mp hh).elim ih (fun hk => ⟨k,hk⟩)
  obtain ⟨i,hi⟩ := he M (Eventually.of_forall fun _ => Nat.mod_lt _ (by unfold M; positivity))
  refine ⟨{n | n % M = i}, hi, fun a ha b hb => ?_⟩
  change a % M = i at ha
  change b % M = i at hb
  have h₁ := Nat.mod_add_div a M
  have h₂ := Nat.mod_add_div b M
  change a = b ∨ a + M ≤ b ∨ b + M ≤ a
  rcases lt_trichotomy (a/M) (b/M) with h | h | h
  · have := Nat.mul_le_mul_left M h
    rw [Nat.mul_succ] at this
    omega
  · rw [h] at h₁
    omega
  · have := Nat.mul_le_mul_left M h
    rw [Nat.mul_succ] at this
    omega

-- Alternating values force opposite slopes on the two halves of each interval.
def samples (A : Set ℕ) (m x y t : ℕ) : Prop :=
  (x = 0 ∧ y = 0 ∧ t = 0) ∨ ∃ a ∈ A, ∃ j ≤ m, ∃ k : ℕ, x = k*2^j ∧ y = a+d j ∧
    t = (k%2)*2^j

theorem samples_le (A : Set ℕ) (m x y t : ℕ) (h : samples A m x y t) : t ≤ x := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨a,ha,j,hj,k,rfl,rfl,rfl⟩
  · exact le_rfl
  · exact Nat.mul_le_mul_right _ (Nat.mod_le ..)

theorem samples_lip (A : Set ℕ) (m : ℕ)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a = b ∨ a + 10 * 2^m ≤ b ∨ b + 10 * 2^m ≤ a)
    (x y t i w b : ℕ) (h : samples A m x y t) (h' : samples A m i w b) :
    t ≤ b ∨ t + i ≤ b + x ∨ t + x ≤ b + i ∨ t + w ≤ b + y ∨ t + y ≤ b + w := by
  have ht := samples_le A m x y t h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨a,ha,j,hj,k,rfl,rfl,rfl⟩
  · omega
  rcases h' with ⟨rfl,rfl,rfl⟩ | ⟨c,hc,l,hl,q,rfl,rfl,rfl⟩
  · omega
  have h₁ : k%2 * 2^j ≤ 2^j := by simpa using Nat.mul_le_mul_right (2^j) (show k%2 ≤ 1 by omega)
  have h₂ : 2^j ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) hj
  have h₃ : 2^l ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) hl
  unfold d
  rcases hs a ha c hc with rfl | h | h
  · rcases lt_trichotomy j l with h | rfl | h
    · have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
      rw [pow_succ] at h'
      omega
    · rcases lt_trichotomy k q with h | rfl | h
      · have := Nat.mul_le_mul_right (2^j) h
        rw [Nat.succ_mul] at this
        omega
      · omega
      · have := Nat.mul_le_mul_right (2^j) h
        rw [Nat.succ_mul] at this
        omega
    · have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
      rw [pow_succ] at h'
      omega
  · omega
  · omega


theorem match_samples (A : Set ℕ) (m : ℕ)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a = b ∨ a + 10 * 2^m ≤ b ∨ b + 10 * 2^m ≤ a) :
    ∃ z : B, ‖z‖ ≤ 1 ∧ ∀ x y t : ℕ, samples A m x y t → square.F z x y = t := by
  obtain ⟨g,hg,he⟩ := interpolate _ (samples_le A m) (samples_lip A m hs)
  obtain ⟨z,hz,h⟩ := realize g hg
  refine ⟨z,hz,fun x y t ht => ?_⟩
  apply tendsto_nhds_unique (val_lim z x y)
  apply tendsto_const_nhds.congr'
  apply large
  filter_upwards [eventually_ge_atTop x, eventually_ge_atTop y] with n hx hy
  rw [val, h, h, ptP hx hy, ptP (Nat.zero_le n) (Nat.zero_le n),
    he n x y t hx hy ht, he n 0 0 0 (Nat.zero_le n) (Nat.zero_le n) (Or.inl ⟨rfl,rfl,rfl⟩)]
  have hn : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sp n).ne'
  push_cast
  field_simp
  ring

theorem ones (p : U) (m : ℕ) :
    ∃ z : B, ‖z‖ ≤ 1 ∧ ∀ j ≤ m, seq square p j z = 1 := by
  obtain ⟨A,hA,hs⟩ := spaced p m
  obtain ⟨z,hz,he⟩ := match_samples A m hs
  refine ⟨z,hz,fun j hj => ?_⟩
  apply tendsto_nhds_unique (cluster_apply _ _ _ (Eventually.of_forall
    fun y => row_bd square j (y+d j)) z)
  apply tendsto_const_nhds.congr'
  filter_upwards [show ∀ᶠ y in (p : Filter ℕ), y ∈ A from hA] with y hy
  symm
  apply tendsto_nhds_unique (row_lim square z j (y+d j))
  apply tendsto_const_nhds.congr
  intro N
  have hv (k : ℕ) : square.F z (k*2^j) (y+d j) = ↑((k%2)*2^j : ℕ) :=
    he _ _ _ (Or.inr ⟨y,hy,j,hj,k,rfl,rfl,rfl⟩)
  have hd : diff (square.F z) j (y+d j) = fun _ => 1 := by
    funext i
    simp only [diff, slope, hv, show (2*i+1+1)%2 = 0 by omega, show (2*i+1)%2 = 1 by omega,
      show (2*i)%2 = 0 by omega]
    simp [D]
  rw [co, hd, avg_const]

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319944.main) := by
  intro h
  obtain ⟨p,hp⟩ := recurrent
  exact fail square p hp 1 (ones p) (h 2)
