import OMAStatements.S_mo_234036

/-!
# A Banach space with the BD property and without the weak Gelfand–Phillips property

Source: https://mathoverflow.net/questions/234036 (Ioana Ghenciu)
Credit: @Cameron-Lyons

Let G be the bounded real functions on finite subsets of ℕ. Write r n for the
nth sign and Y for their closed linear span. We build a closed subspace X of
G × ℓ∞(Forest, G/Y). Its generators pair a function g with a gated copy of
its coset. Gates are indexed by countably labelled trees. Only the labels of
a tree can be used with its gate. The sets of trees closed under rooted
subtrees form the evaluation domain Forest.

* Countable families in the second coordinate are captured by projections
  with separable range. In the first coordinate we detect escape inside Y
  using weak-star-null probes built from finite sign averages. Together
  these give norm precompactness of limited sets, hence BD.
* Every operator from X into c₀ stabilizes on the lifts above a suitable
  tree. Common upper bounds then give a linear operator on G agreeing
  with the given one on the lifted signs.
* Those signs cannot have weakly compact closure in X. Their images under
  all the operators in question do. We give the needed Grothendieck
  argument directly, with a quadratic minimization, a disjoint selection,
  and a diagonal form of Phillips' lemma on finitely additive measures.

All spaces and operators are over the reals.
-/

/-! ## Limited sequences and compactness in separable spaces -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

section Limited

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def Limited (u : ℕ → E) : Prop :=
  ∀ φ : ℕ → E →L[ℝ] ℝ, (∀ x, Tendsto (fun n => φ n x) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k, |φ n (u k)| ≤ ε

theorem lim_of_set {A : Set E} (h : IsLimitedSet A) {u : ℕ → E} (hu : ∀ n, u n ∈ A) :
    Limited u := by
  intro φ hφ ε hε
  obtain ⟨N,hN⟩ := h φ hφ ε hε
  exact eventually_atTop.2 ⟨N, fun n hn k => hN n hn _ (hu k)⟩

theorem Limited.map {u : ℕ → E} (hu : Limited u) (f : E →L[ℝ] H) :
    Limited (f ∘ u) := fun φ hφ => hu (fun n => (φ n).comp f) (fun x => hφ (f x))

theorem Limited.pick {u : ℕ → E} (hu : Limited u) (a : ℕ → ℕ) :
    Limited (u ∘ a) := by
  intro φ hφ ε hε
  filter_upwards [hu φ hφ ε hε] with n hn k using hn (a k)

theorem Limited.bound {u : ℕ → E} (hu : Limited u) (f : E →L[ℝ] ℝ) :
    ∃ C : ℝ, ∀ k, |f (u k)| ≤ C := by
  let g : ℕ → E →L[ℝ] ℝ := fun n => ((n : ℝ)+1)⁻¹ • f
  have hg (x : E) : Tendsto (fun n => g n x) atTop (𝓝 0) := by
    simpa [g, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (f x)
  obtain ⟨n,hn⟩ := (hu g hg 1 one_pos).exists
  refine ⟨n+1, fun k => ?_⟩
  have hk := hn k
  simp only [g, smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos (show 0 < (n:ℝ)+1 by positivity)] at hk
  simpa using (inv_mul_le_iff₀ (show 0 < (n:ℝ)+1 by positivity)).mp hk

theorem Limited.diag {u : ℕ → E} (hu : Limited u) {J : Type} [Countable J]
    (f : J → E →L[ℝ] ℝ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, CauchySeq fun n => f j (u (σ n)) := by
  choose C hC using fun j => hu.bound (f j)
  let s := fun j => Set.Icc (-(C j)) (C j)
  have hs : IsCompact {x : J → ℝ | ∀ j, x j ∈ s j} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨x, -, σ, hσ, h⟩ := hs.tendsto_subseq (x := fun n j => f j (u n))
    fun i j => abs_le.mp (hC j i)
  exact ⟨σ, hσ, fun j => (tendsto_pi_nhds.mp h j).cauchySeq⟩

theorem Limited.separable {u : ℕ → E} [TopologicalSpace.SeparableSpace E] (hu : Limited u) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ CauchySeq (u ∘ σ) := by
  have hb (p : ℕ × ℕ) : ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ f (u p.1) - f (u p.2) = dist (u p.1) (u p.2) := by
    rw [dist_eq_norm]
    by_cases h : ‖u p.1 - u p.2‖ = 0
    · exact ⟨0, by simp, by simp [h]⟩
    obtain ⟨f, hf, hfx⟩ := exists_dual_vector ℝ _ h
    exact ⟨f, hf.le, by simpa [map_sub] using hfx⟩
  choose f hf hf' using hb
  obtain ⟨σ,hσ,hs⟩ := hu.diag f
  refine ⟨σ,hσ, ?_⟩
  by_contra hh
  rw [Metric.cauchySeq_iff] at hh
  push Not at hh
  obtain ⟨e,he,bad⟩ := hh
  choose i hi j hj hij using bad
  let p : ℕ → ℕ × ℕ := fun n => (σ (i n), σ (j n))
  let g := fun n => StrongDual.toWeakDual (f (p n))
  obtain ⟨l,-,τ,hτ,ht⟩ := (WeakDual.isSeqCompact_closedBall ℝ E 0 1)
    (x := g) (fun n => show dist (f (p n)) 0 ≤ 1 by simpa using hf (p n))
  let L := l.toStrongDual
  have hw (x : E) : Tendsto (fun n => (f (p (τ n)) - L) x) atTop (𝓝 0) := by
    have h : Tendsto (fun n => f (p (τ n)) x) atTop (𝓝 (L x)) :=
      ((WeakDual.eval_continuous x).tendsto l).comp ht
    simpa using h.sub_const (L x)
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (hu (fun n => f (p (τ n)) - L) hw (e / 6) (by positivity))
  obtain ⟨b,hb'⟩ := Metric.cauchySeq_iff.mp (hs (p (τ a))) (e / 6) (by positivity)
  let N := max a b
  let z := τ N
  have hz : b ≤ z := le_trans (le_max_right _ _) (hτ.id_le N)
  have hdist := hb' (i z) (hz.trans (hi z)) (j z) (hz.trans (hj z))
  rw [Real.dist_eq] at hdist
  have h1 := abs_le.mp (ha a le_rfl (σ (i z)))
  have h2 := abs_le.mp (ha a le_rfl (σ (j z)))
  have h3 := abs_le.mp (ha N (le_max_left _ _) (σ (i z)))
  have h4 := abs_le.mp (ha N (le_max_left _ _) (σ (j z)))
  simp only [sub_apply] at h1 h2 h3 h4
  have h5 : e ≤ f (p (τ N)) (u (σ (i z))) - f (p (τ N)) (u (σ (j z))) :=
    (hij z).trans_eq (hf' (p z)).symm
  linarith only [he, (abs_lt.mp hdist).2, h1, h2, h3, h4, h5]

end Limited

end BG
end

/-! ## Sign functions, the closed span and ultrafilter limits -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

open BoundedContinuousFunction

/-- We use all bounded functions on a discrete set of sign patterns. -/
scoped instance fsTopo : TopologicalSpace (Finset ℕ) := ⊥
scoped instance fsDisc : DiscreteTopology (Finset ℕ) := ⟨rfl⟩

abbrev G := Finset ℕ →ᵇ ℝ

def pack (f : Finset ℕ → ℝ) {C : ℝ} (h : ∀ x, |f x| ≤ C) : G :=
  ofNormedAddCommGroup f continuous_of_discreteTopology C (by simpa [Real.norm_eq_abs])

theorem ev_le (x : G) (t : Finset ℕ) : |x t| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_coe_le_norm x t

theorem bnd {x : G} {C : ℝ} (h : ∀ t, |x t| ≤ C) : ‖x‖ ≤ C :=
  norm_le_of_nonempty.mpr (by simpa [Real.norm_eq_abs])

def r (i : ℕ) : G :=
  pack (fun t => if i ∈ t then 1 else -1) (C := 1)
    (by intro t; split <;> simp)

theorem r_apply (i : ℕ) (t : Finset ℕ) :
    r i t = if i ∈ t then 1 else -1 := rfl

theorem r_norm (i : ℕ) : ‖r i‖ ≤ 1 := by
  apply bnd
  intro t
  rw [r_apply]
  split <;> simp

def Y := (Submodule.span ℝ (Set.range r)).topologicalClosure

instance yClosed : IsClosed (Y : Set G) := Submodule.isClosed_topologicalClosure _

theorem r_mem (n : ℕ) : r n ∈ Y :=
  Submodule.le_topologicalClosure _ <| Submodule.subset_span ⟨n, rfl⟩

/-- The ultrafilter used for ordinary averages and dual norms. -/
def V : Ultrafilter ℕ := Ultrafilter.of atTop

theorem Vle : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

theorem real_lim (U : Ultrafilter ℕ) (x : ℕ → ℝ) {C : ℝ} (h : ∀ n, |x n| ≤ C) :
    Tendsto x (U : Filter ℕ) (𝓝 ((U : Filter ℕ).limUnder x)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨p, -, hp⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds'
    (U.map x) (Ultrafilter.mem_map.2 <| Filter.Eventually.of_forall fun i => abs_le.mp (h i))
  exact ⟨p,hp⟩

theorem pointLimit (f : ℕ → G →ₗ[ℝ] ℝ) {C : ℝ} (hf : ∀ i x, |f i x| ≤ C * ‖x‖) :
    ∃ L : G →L[ℝ] ℝ, ∀ x, Tendsto (fun i => f i x) (V : Filter ℕ) (𝓝 (L x)) := by
  let l := fun x => (V : Filter ℕ).limUnder (fun i => f i x)
  have hl (x : G) : Tendsto (fun i => f i x) (V : Filter ℕ) (𝓝 (l x)) :=
    real_lim V _ fun i => hf i x
  let L : G →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun x y => tendsto_nhds_unique (hl _) (by
        simpa only [map_add] using (hl x).add (hl y))
      map_smul' := fun c x => tendsto_nhds_unique (hl _) (by
        simpa only [map_smul, RingHom.id_apply] using (hl x).const_smul c) }
  exact ⟨L.mkContinuous C (fun x => by
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (hl x).abs (Eventually.of_forall fun i => hf i x)), hl⟩

end BG
end

/-! ## Orthogonality for the mean of finite sign averages -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

open BoundedContinuousFunction

def av (n : ℕ) : G →ₗ[ℝ] ℝ where
  toFun x := (2^n : ℝ)⁻¹ * ∑ t ∈ (range n).powerset, x t
  map_add' x y := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' c x := by simp [← Finset.mul_sum, mul_left_comm]

theorem av_const (n : ℕ) : av n 1 = 1 := by
  change (2 ^ n : ℝ)⁻¹ * (∑ _t ∈ (range n).powerset, (1 : ℝ)) = 1
  simp

theorem av_bound (n : ℕ) (x : G) : |av n x| ≤ 1 * ‖x‖ := by
  change |(2^n : ℝ)⁻¹ * ∑ t ∈ (range n).powerset, x t| ≤ _
  rw [abs_mul, abs_of_pos (show 0 < (2^n : ℝ)⁻¹ by positivity), one_mul,
    inv_mul_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_card_nsmul (range n).powerset (fun t => |x t|) ‖x‖
    (fun t _ => ev_le x t)

theorem av_cancel (n i : ℕ) (hi : i < n) (x : G)
    (hx : ∀ t, i ∉ t → x (insert i t) = - x t) : av n x = 0 := by
  let s := (range n).erase i
  have hr : range n = insert i s := (insert_erase (mem_range.mpr hi)).symm
  change (2^n : ℝ)⁻¹ * (∑ t ∈ (range n).powerset, x t) = 0
  rw [hr, sum_powerset_insert (notMem_erase i (range n)), ← Finset.sum_add_distrib]
  suffices ∑ t ∈ s.powerset, (x t + x (insert i t)) = 0 by rw [this, mul_zero]
  apply sum_eq_zero
  intro t ht
  rw [hx t (fun h => notMem_erase i (range n) (mem_powerset.mp ht h)), add_neg_cancel]

theorem exists_mean :
    ∃ M : G →L[ℝ] ℝ, (∀ x : G, 0 ≤ M (x*x)) ∧ (∀ i, M (r i) = 0) ∧
      ∀ i j, M (r i * r j) = if i = j then 1 else 0 := by
  obtain ⟨M,hM⟩ := pointLimit av av_bound
  have zero (x : G) (i : ℕ) (h : ∀ t, i ∉ t → x (insert i t) = -x t) :
      M x = 0 := by
    apply tendsto_nhds_unique (hM x)
    apply tendsto_const_nhds.congr'
    exact ((eventually_gt_atTop i).filter_mono Vle).mono fun n hn => (av_cancel n i hn x h).symm
  refine ⟨M, fun x => ?_, fun i => zero _ i ?_, fun i j => ?_⟩
  · apply ge_of_tendsto (hM _)
    apply Eventually.of_forall
    intro n
    change 0 ≤ (2^n : ℝ)⁻¹ * ∑ t ∈ (range n).powerset, x t * x t
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => mul_self_nonneg _)
  · intro t ht
    simp [r_apply,ht]
  · split
    next h =>
      subst j
      have ht : r i * r i = 1 := by
        ext t
        change r i t * r i t = 1
        rw [r_apply]
        split <;> simp
      rw [ht]
      exact tendsto_nhds_unique (hM _) (by simpa only [av_const] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) (V : Filter ℕ) (𝓝 1)))
    next h =>
      apply zero _ i
      intro t ht
      by_cases hj : j ∈ t <;> simp [r_apply, ht, Ne.symm h, hj]


/-- Subtracting one orthogonal component spends its squared coefficient. -/
theorem sign_tendsto (M : G →L[ℝ] ℝ) (pos : ∀ f, 0 ≤ M (f*f))
    (orth : ∀ i j, M (r i * r j) = if i = j then 1 else 0) (x : G) :
    Tendsto (fun i => M (r i * x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro e he
  by_contra! bad
  have spend (k : ℕ) : ∃ (a : G) (N : ℕ), M (a*a) + k * e^2 ≤ M (x*x) ∧
      ∀ j ≥ N, M (r j * a) = M (r j * x) := by
    induction k with
    | zero => exact ⟨x,0,by simp, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨a,N,ha,hh⟩ := ih
      obtain ⟨i,hi,hu⟩ := bad N
      let c := M (r i * a)
      have hc : e ≤ |c| := by simpa [Real.dist_eq, c, hh i hi] using hu
      have hc2 : e^2 ≤ c^2 := by nlinarith [sq_abs c]
      refine ⟨a - c • r i, i+1, ?_, ?_⟩
      · have hs : M ((a - c • r i)*(a - c • r i)) = M (a*a) - c^2 := by
          simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,map_sub,map_smul,
            smul_eq_mul, orth i i, if_true, mul_comm a (r i)]
          unfold c
          ring
        rw [hs,Nat.cast_add,Nat.cast_one]
        nlinarith
      · intro j hj
        simp only [mul_sub, mul_smul_comm, map_sub, map_smul, orth, if_neg
          (show j ≠ i by omega), smul_zero, sub_zero, hh j (by omega)]
  obtain ⟨k,hk⟩ := exists_nat_gt (M (x*x) / e^2)
  obtain ⟨a,_,ha,_⟩ := spend k
  linarith [pos a, (div_lt_iff₀ (sq_pos_of_pos he)).mp hk]

end BG
end

/-! ## Weak-star-null probes from disjoint finite blocks -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

open BoundedContinuousFunction

def pre {I H : Type} [TopologicalSpace I] [DiscreteTopology I] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (d : I → I) : (I →ᵇ H) →L[ℝ] (I →ᵇ H) :=
  let u : C(I,I) := ⟨d, continuous_of_discreteTopology⟩
  let f : (I →ᵇ H) →ₗ[ℝ] (I →ᵇ H) :=
    { toFun := fun x => x.compContinuous u
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  f.mkContinuous 1 (fun x => by rw [one_mul]; exact norm_compContinuous_le x u)

theorem Y_ext {f g : G →L[ℝ] ℝ} (hr : ∀ i, f (r i) = g (r i)) {x : G} (hx : x ∈ Y) :
    f x = g x := by
  have h : Y ≤ (f - g).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (f-g).isClosed_ker
    rintro _ ⟨i, rfl⟩
    exact (sub_eq_zero.mpr (hr i) : f (r i) - g (r i) = 0)
  exact sub_eq_zero.mp (h hx : f x - g x = 0)

/-- Every disjoint sequence of finite coordinate blocks yields a weak-star null
sequence on all bounded functions which reads the signed block sums on Y. -/
theorem block_test (d : ℕ → Finset ℕ) (hd : Pairwise fun i j => Disjoint (d i) (d j)) :
    ∃ φ : ℕ → G →L[ℝ] ℝ, (∀ x, Tendsto (fun j => φ j x) atTop (𝓝 0)) ∧
      ∀ j (x : G), x ∈ Y → φ j x = (x (d j) - x ∅) / 2 := by
  obtain ⟨M,hpos,h0,horth⟩ := exists_mean
  let p : G →L[ℝ] G := pre (fun t : Finset ℕ => t.biUnion d)
  let φ := fun j => (M.comp (ContinuousLinearMap.mul ℝ G (r j))).comp p
  refine ⟨φ, fun x => sign_tendsto M hpos horth (p x), fun j x hx => ?_⟩
  let ψ : G →L[ℝ] ℝ := (2⁻¹ : ℝ) • (evalCLM ℝ (d j) - evalCLM ℝ ∅)
  suffices φ j x = ψ x by simpa [ψ, div_eq_inv_mul] using this
  refine Y_ext (fun i => ?_) hx
  have read (k : ℕ) (hi : i ∈ d k) : p (r i) = r k := by
    ext t
    have hmem : i ∈ t.biUnion d ↔ k ∈ t := by
      refine ⟨fun h => ?_, fun h => mem_biUnion.2 ⟨k,h,hi⟩⟩
      obtain ⟨l,hl,hil⟩ := mem_biUnion.1 h
      have : l = k := by_contra fun h' => disjoint_left.mp (hd h') hil hi
      exact this ▸ hl
    change r i (t.biUnion d) = r k t
    simp only [r_apply,hmem]
  change M (r j * p (r i)) = (2⁻¹ : ℝ) * (r i (d j) - r i ∅)
  by_cases hi : i ∈ d j
  · rw [read j hi, horth]
    norm_num [r_apply, hi]
  · by_cases hu : ∃ k, i ∈ d k
    · obtain ⟨k,hk⟩ := hu
      have hne : j ≠ k := by rintro rfl; exact hi hk
      rw [read k hk,horth]
      simp [r_apply, hi, hne]
    · have hp : p (r i) = -1 := by
        ext t
        have ht : i ∉ t.biUnion d := by
          intro h
          obtain ⟨k,-,hk⟩ := mem_biUnion.mp h
          exact hu ⟨k,hk⟩
        change r i (t.biUnion d) = -1
        simp [r_apply,ht]
      have hmul : r j * (-1 : G) = -r j := by
        ext t
        change r j t * (-1 : ℝ) = -r j t
        ring
      rw [hp, hmul, map_neg, h0]
      simp [hi,r_apply]
end BG
end

/-! ## Uniform approximation inside the sign span -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

open BoundedContinuousFunction

theorem small_blocks {u : ℕ → G} (hu : Limited u) (hy : ∀ i, u i ∈ Y)
    {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ k : ℕ, ∀ t : Finset ℕ, Disjoint t (range N) → |u k t - u k ∅| ≤ e := by
  by_contra! h
  choose k f hdis hbig using h
  choose b hb using fun n => (f n).exists_nat_subset_range
  let a : ℕ → ℕ := Nat.rec 0 fun _ j => max (j+1) (b j)
  have step (n : ℕ) : a (n+1) = max (a n+1) (b (a n)) := rfl
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n => by rw [step]; omega
  have hd (i j : ℕ) (hij : i < j) : Disjoint (f (a i)) (f (a j)) := by
    have hlt := ha.monotone (Nat.succ_le_of_lt hij)
    rw [step] at hlt
    exact (hdis (a j)).symm.mono_left <|
      (hb _).trans (range_mono (le_trans (le_max_right _ _) hlt))
  obtain ⟨φ,hφ,hr⟩ := block_test (f ∘ a) (fun i j hne => by
    rcases hne.lt_or_gt with h' | h'
    · exact hd i j h'
    · exact (hd j i h').symm)
  obtain ⟨j,hj⟩ := (hu φ hφ (e / 2) (by positivity)).exists
  have h2 := hj (k (a j))
  rw [hr _ _ (hy _), abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num),
    Function.comp_apply] at h2
  linarith [hbig (a j)]

theorem split_evaluation {x : G} (hx : x ∈ Y) (s t : Finset ℕ) :
    x t - x (t ∩ s) = x (t \ s) - x ∅ := by
  let ev : Finset ℕ → G →L[ℝ] ℝ := fun i => evalCLM ℝ i
  refine Y_ext (f := ev t - ev (t ∩ s)) (g := ev (t \ s) - ev ∅) (fun i => ?_) hx
  by_cases ht : i ∈ t <;> by_cases hs : i ∈ s <;> simp [ev, r_apply, ht, hs]

theorem y_subseq {u : ℕ → G} (hu : Limited u) (hy : ∀ i, u i ∈ Y) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ CauchySeq (u ∘ σ) := by
  let ev : Finset ℕ → G →L[ℝ] ℝ := fun t => evalCLM ℝ t
  obtain ⟨σ,hσ,hs⟩ := hu.diag ev
  refine ⟨σ,hσ,Metric.cauchySeq_iff.mpr ?_⟩
  intro e he
  obtain ⟨N,hN⟩ := small_blocks hu hy (e := e/4) (by positivity)
  choose b hb using fun t => Metric.cauchySeq_iff.mp (hs t) (e/4) (by positivity)
  refine ⟨(range N).powerset.sup b,fun i hi j hj => ?_⟩
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le
    (show (0:ℝ) ≤ 3*(e/4) by positivity)).mpr ?_) (by linarith)
  intro t
  have hlt : b (t ∩ range N) ≤ (range N).powerset.sup b :=
    le_sup (f := b) (mem_powerset.mpr inter_subset_right)
  have h := hb _ i (hlt.trans hi) j (hlt.trans hj)
  change dist (u (σ i) (t ∩ range N)) (u (σ j) (t ∩ range N)) < e/4 at h
  have hn (l : ℕ) : |u (σ l) t - u (σ l) (t ∩ range N)| ≤ e/4 := by
    rw [split_evaluation (hy _)]
    exact hN _ _ sdiff_disjoint
  change dist (u (σ i) t) (u (σ j) t) ≤ _
  rw [Real.dist_eq] at h ⊢
  exact abs_sub_le_iff.mpr (by
    constructor <;> linarith only [abs_sub_le_iff.mp (hn i), abs_sub_le_iff.mp (hn j), abs_lt.mp h])

end BG
end

/-! ## Lifting Cauchy subsequences through the quotient -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

open BoundedContinuousFunction

theorem Y_missing (x : G) (hx : x ∈ Y) (h : ∀ t, x t = -1) : False := by
  have hx' : x ∈ closure (Submodule.span ℝ (Set.range r) : Set G) := hx
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx' (1/2) (by norm_num)
  have flag : ∃ S : Finset ℕ, ∀ t : Finset ℕ, S ⊆ t → y t = - y ∅ := by
    change y ∈ Submodule.span ℝ (Set.range r) at hy
    clear hd
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact ⟨{i},fun t ht => by simp [r_apply, singleton_subset_iff.mp ht]⟩
    | zero => exact ⟨∅,fun _ _ => by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨s,hs⟩ := hz
      obtain ⟨t,ht⟩ := hw
      refine ⟨s ∪ t, fun a ha => ?_⟩
      simp only [BoundedContinuousFunction.add_apply, hs a (subset_union_left.trans ha),
        ht a (subset_union_right.trans ha)]
      abel
    | smul a z _ hz =>
      obtain ⟨s,hs⟩ := hz
      exact ⟨s, fun t ht => by simp [hs t ht]⟩
  obtain ⟨s,hs⟩ := flag
  have hh := (BoundedContinuousFunction.dist_le (by norm_num : (0:ℝ) ≤ 1/2)).mp hd.le
  have h1 := hh s
  have h2 := hh ∅
  rw [Real.dist_eq, h, hs s (Subset.refl _)] at h1
  rw [Real.dist_eq, h] at h2
  linarith only [abs_le.mp h1, abs_le.mp h2]

theorem Limited.sub {x y : ℕ → G} (hx : Limited x) (hy : Limited y) :
    Limited (fun n => x n - y n) := by
  intro φ hφ e he
  filter_upwards [hx φ hφ (e/2) (by positivity), hy φ hφ (e/2) (by positivity)] with n hn hm k
  rw [map_sub]
  exact (abs_sub _ _).trans (by linarith [hn k,hm k])

theorem limited_convergent {v : ℕ → G} {x : G} (hv : Tendsto v atTop (𝓝 x)) : Limited v := by
  intro φ hφ e he
  obtain ⟨C,hC⟩ := banach_steinhaus (g := φ) (fun y => by
    obtain ⟨C,hC⟩ := (hφ y).norm.bddAbove_range
    exact ⟨C, fun i => hC ⟨i,rfl⟩⟩)
  have hsmall : Tendsto (fun n => C * ‖v n - x‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul C
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hsmall.eventually (gt_mem_nhds (half_pos he)))
  have small (y : G) : ∀ᶠ i in atTop, |φ i y| < e/2 := by
    simpa using (hφ y).abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < e/2 by simpa using half_pos he))
  have hf : ∀ᶠ i in atTop, ∀ k ∈ range N, |φ i (v k)| < e/2 :=
    (eventually_all_finset _).mpr fun k _ => small (v k)
  filter_upwards [hf,small x] with i hi hi' k
  by_cases hk : k < N
  · linarith [hi k (mem_range.mpr hk)]
  · have h := (φ i).le_of_opNorm_le (hC i) (v k - x)
    rw [map_sub, Real.norm_eq_abs] at h
    have ht := abs_sub_le (φ i (v k)) (φ i x) 0
    rw [sub_zero,sub_zero] at ht
    linarith only [ht, hN k (le_of_not_gt hk), h, hi']

abbrev D := G ⧸ Y
abbrev q : G →L[ℝ] D := Y.mkQL

theorem quotient_compact {u : ℕ → G} (hu : Limited u) (hq : CauchySeq (q ∘ u)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ CauchySeq (u ∘ σ) := by
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hq
  obtain ⟨x,hx⟩ := Y.mkQ_surjective l
  change q x = l at hx
  choose v hv hb using fun n => Submodule.Quotient.norm_mk_lt ((q ∘ u) n - l)
    (show (0:ℝ) < 1/((n:ℝ)+1) by positivity)
  have hv0 : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hb n).le) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hl).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let w := fun n => v n + x
  have hw : Tendsto w atTop (𝓝 x) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [w] using hv0)
  have hy (n : ℕ) : u n - w n ∈ Y := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change q (u n - (v n + x)) = 0
    have h : q (v n) = q (u n) - l := hv n
    rw [map_sub,map_add,h,hx,sub_add_cancel,sub_self]
  obtain ⟨σ,hσ,hs⟩ := y_subseq (hu.sub (limited_convergent hw)) hy
  refine ⟨σ,hσ, ?_⟩
  have eq : u ∘ σ = (fun n => u n - w n) ∘ σ + w ∘ σ := by ext; simp
  rw [eq]
  exact hs.add (hw.comp hσ.tendsto_atTop).cauchySeq

end BG
end

/-! ## The labelled trees and the Banach space -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

open BoundedContinuousFunction

/-- A countably branching labelled tree. A lower tree is any rooted subtree. -/
abbrev Tree := List ℕ → G

def shift (t : Tree) (l : List ℕ) : Tree := fun w => t (l ++ w)
def Below (s t : Tree) : Prop := ∃ l, s = shift t l
def Has (t : Tree) (g : G) : Prop := ∃ l, t l = g

theorem below_self (t : Tree) : Below t t := ⟨[],rfl⟩

theorem Below.trans {u v w : Tree} (h : Below u v) (k : Below v w) : Below u w := by
  obtain ⟨l,rfl⟩ := h
  obtain ⟨m,rfl⟩ := k
  exact ⟨m ++ l, by funext b; simp [shift]⟩

theorem Below.has {s t : Tree} (hst : Below s t) {x : G} (hx : Has s x) : Has t x := by
  obtain ⟨l,rfl⟩ := hst
  obtain ⟨w,rfl⟩ := hx
  exact ⟨l ++ w, rfl⟩

theorem upper_seq (f : ℕ → Tree) : ∃ t, ∀ i, Below (f i) t :=
  ⟨(fun l => match l with | [] => 0 | i :: w => f i w), fun i => ⟨[i],rfl⟩⟩

theorem upper_pair (s t : Tree) : ∃ u, Below s u ∧ Below t u := by
  obtain ⟨u,hu⟩ := upper_seq (fun i => if i = 0 then s else t)
  exact ⟨u,by simpa using hu 0, by simpa using hu 1⟩

theorem upper_label (s : Tree) (g : G) : ∃ u, Below s u ∧ Has u g := by
  obtain ⟨u,h,k⟩ := upper_pair s (fun _ => g)
  exact ⟨u,h,k.has ⟨[],rfl⟩⟩

/-- The sets of trees closed under taking subtrees. -/
structure Forest where
  nodes : Set Tree
  down : ∀ ⦃s t⦄, Below s t → t ∈ nodes → s ∈ nodes

instance : TopologicalSpace Forest := ⊥
instance : DiscreteTopology Forest := ⟨rfl⟩

def allTrees : Forest := ⟨Set.univ, fun _ _ _ _ => trivial⟩
def prune (B I : Forest) : Forest :=
  ⟨I.nodes ∩ B.nodes, fun _ _ h k => ⟨I.down h k.1, B.down h k.2⟩⟩

theorem countable_cover {s : Set Tree} (hs : s.Countable) :
    ∃ B : Forest, B.nodes.Countable ∧ s ⊆ B.nodes := by
  let u := ⋃ t ∈ s, Set.range (shift t)
  have hu (x : Tree) : x ∈ u ↔ ∃ t ∈ s, Below x t := by
    simp only [u, Set.mem_iUnion, Set.mem_range, Below, eq_comm, exists_prop]
  have hd : ∀ ⦃a b⦄, Below a b → b ∈ u → a ∈ u := by
    intro a b h k
    obtain ⟨t,ht,hbt⟩ := (hu b).mp k
    exact (hu a).mpr ⟨t,ht,h.trans hbt⟩
  exact ⟨⟨u,hd⟩,hs.biUnion (fun t _ => Set.countable_range (shift t)),
    fun t ht => (hu t).mpr ⟨t,ht,below_self t⟩⟩

abbrev W := Forest →ᵇ D

def gate (t : Tree) (g : G) : W :=
  ofNormedAddCommGroup (fun I : Forest => if t ∈ I.nodes then q g else 0)
    continuous_of_discreteTopology ‖g‖ (by
      intro I
      split
      · exact Submodule.Quotient.norm_mk_le Y _
      · exact (norm_zero (E := D)).le.trans (norm_nonneg g))

theorem gate_apply (t : Tree) (g : G) (I : Forest) :
    gate t g I = if t ∈ I.nodes then q g else 0 := rfl

def seed (p : Tree × List ℕ) : G × W := (p.1 p.2, gate p.1 (p.1 p.2))

/-- The desired space. Only countably many labels are allowed at a given tree. -/
def X : Submodule ℝ (G × W) :=
  (Submodule.span ℝ (Set.range seed)).topologicalClosure

instance xClosed : IsClosed (X : Set (G × W)) := Submodule.isClosed_topologicalClosure _

def lift (t : Tree) (g : G) (h : Has t g) : X :=
  ⟨(g,gate t g), Submodule.le_topologicalClosure _ (Submodule.subset_span (by
    obtain ⟨l,hl⟩ := h
    exact ⟨(t,l), by simp [seed,hl]⟩))⟩

end BG
end

/-! ## Separable projections in the second coordinate -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

open BoundedContinuousFunction

-- Pin the standard norm to the same pseudometric as the quotient abbreviation.
scoped instance wNormed : NormedAddCommGroup W :=
  BoundedContinuousFunction.instNormedAddCommGroup (α := Forest) (β := D)

def fstX : X →L[ℝ] G := (ContinuousLinearMap.fst ℝ G W).comp X.subtypeL
def sndX : X →L[ℝ] W := (ContinuousLinearMap.snd ℝ G W).comp X.subtypeL

theorem project (x : X) : q (fstX x) = sndX x allTrees := by
  let op : G × W →L[ℝ] D := q.comp (ContinuousLinearMap.fst ℝ G W) -
    (evalCLM ℝ allTrees).comp (ContinuousLinearMap.snd ℝ G W)
  have h : X ≤ op.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) op.isClosed_ker
    rintro _ ⟨⟨t,l⟩,rfl⟩
    change q (t l) - gate t (t l) allTrees = 0
    rw [gate_apply, if_pos (show t ∈ allTrees.nodes from trivial), sub_self]
  exact sub_eq_zero.mp (h x.property : q (fstX x) - sndX x allTrees = 0)

def cut (B : Forest) : W →L[ℝ] W := pre (H := D) (prune B)

theorem cut_gate (B : Forest) (t : Tree) (x : G) :
    cut B (gate t x) = if t ∈ B.nodes then gate t x else 0 := by
  ext I
  change gate t x (prune B I) = _
  by_cases h : t ∈ B.nodes <;> simp [gate_apply,prune,h]

def piece (B : Forest) : Submodule ℝ W :=
  (Submodule.span ℝ (Set.range (fun p : B.nodes × List ℕ => gate p.1.val (p.1.val p.2)))).topologicalClosure

theorem piece_sep (B : Forest) (hb : B.nodes.Countable) :
    TopologicalSpace.SeparableSpace (piece B) := by
  have : Countable B.nodes := hb.to_subtype
  have h : TopologicalSpace.IsSeparable (piece B : Set W) :=
    (Set.countable_range _).isSeparable.span.closure
  exact h.separableSpace

theorem cut_mem (B : Forest) (x : X) : cut B (sndX x) ∈ piece B := by
  let op : G × W →L[ℝ] W := (cut B).comp (ContinuousLinearMap.snd ℝ G W)
  have hc : IsClosed (piece B : Set W) := Submodule.isClosed_topologicalClosure _
  have h : X ≤ (piece B).comap op.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (hc.preimage op.continuous)
    rintro _ ⟨⟨t,l⟩,rfl⟩
    change cut B (gate t (t l)) ∈ piece B
    rw [cut_gate]
    split
    next ht =>
      exact Submodule.le_topologicalClosure _ <| Submodule.subset_span ⟨(⟨t,ht⟩,l),rfl⟩
    next => exact (piece B).zero_mem
  exact h x.property

theorem finite_support (x : G × W) (hx : x ∈ Submodule.span ℝ (Set.range seed)) :
    ∃ S : Set Tree, S.Countable ∧ ∀ B : Forest, S ⊆ B.nodes → cut B x.2 = x.2 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨t,l⟩,rfl⟩ := hz
    exact ⟨{t}, Set.countable_singleton _,fun B h => by
      change cut B (gate t (t l)) = _
      rw [cut_gate, if_pos (h (Set.mem_singleton t))]
      rfl⟩
  | zero => exact ⟨∅,Set.countable_empty,fun B _ => (cut B).map_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hs,hx⟩ := hx
    obtain ⟨t,ht,hy⟩ := hy
    refine ⟨s ∪ t,hs.union ht, fun B h => ?_⟩
    change cut B (x.2 + y.2) = x.2 + y.2
    rw [map_add,hx B (Set.Subset.trans Set.subset_union_left h),
      hy B (Set.Subset.trans Set.subset_union_right h)]
  | smul a x _ hx =>
    obtain ⟨s,hs,hx⟩ := hx
    refine ⟨s,hs,fun B h => ?_⟩
    change cut B (a • x.2) = a • x.2
    rw [map_smul,hx B h]

theorem countable_support (x : X) :
    ∃ S : Set Tree, S.Countable ∧ ∀ B : Forest, S ⊆ B.nodes → cut B (sndX x) = sndX x := by
  have hx : x.1 ∈ closure (Submodule.span ℝ (Set.range seed) : Set (G × W)) := x.2
  obtain ⟨z,hz,h⟩ := mem_closure_iff_seq_limit.mp hx
  choose s hs hr using fun i => finite_support (z i) (hz i)
  refine ⟨⋃ i, s i, Set.countable_iUnion hs,fun B hb => ?_⟩
  have h2 := h.snd_nhds
  apply tendsto_nhds_unique (((cut B).continuous.tendsto _).comp h2)
  exact h2.congr' (Eventually.of_forall fun i => (hr i B ((Set.subset_iUnion s i).trans hb)).symm)

set_option synthInstance.maxHeartbeats 80000 in
theorem snd_subseq {u : ℕ → X} (hu : Limited u) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ CauchySeq ((sndX ∘ u) ∘ σ) := by
  choose s hs hr using fun i => countable_support (u i)
  obtain ⟨B,hB,h⟩ := countable_cover (Set.countable_iUnion hs)
  have := piece_sep B hB
  let P := ((cut B).comp sndX).codRestrict (piece B) (cut_mem B)
  obtain ⟨σ,hσ,hl⟩ := (hu.map (H := ↥(piece B)) P).separable
  refine ⟨σ,hσ,Metric.cauchySeq_iff.mpr ?_⟩
  intro e he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hl e he
  refine ⟨N, fun i hi j hj => ?_⟩
  have hd := hN i hi j hj
  change dist (cut B (sndX (u (σ i)))) (cut B (sndX (u (σ j)))) < e at hd
  rwa [hr _ B ((Set.subset_iUnion s _).trans h), hr _ B ((Set.subset_iUnion s _).trans h)] at hd

end BG
end

/-! ## Norm precompactness of all limited sets -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

theorem limited_subseq {u : ℕ → X} (hu : Limited u) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ CauchySeq (u ∘ σ) := by
  obtain ⟨σ,hσ,hs⟩ := snd_subseq hu
  have hq : CauchySeq (q ∘ (fstX ∘ (u ∘ σ))) := by
    refine Metric.cauchySeq_iff.mpr fun e he => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hs e he
    refine ⟨N,fun i hi j hj => ?_⟩
    simp only [Function.comp_apply, project]
    exact lt_of_le_of_lt ((BoundedContinuousFunction.dist_le dist_nonneg).mp le_rfl allTrees)
      (hN i hi j hj)
  obtain ⟨τ,hτ,ht⟩ := quotient_compact ((hu.pick σ).map (H := G) fstX) hq
  refine ⟨σ ∘ τ,hσ.comp hτ,Metric.cauchySeq_iff.mpr fun e he => ?_⟩
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp ht e he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hs.comp_tendsto hτ.tendsto_atTop) e he
  refine ⟨max M N,fun i hi j hj => ?_⟩
  change dist (u (σ (τ i))).val (u (σ (τ j))).val < e
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨hM i (le_trans (le_max_left _ _) hi) j (le_trans (le_max_left _ _) hj),
    hN i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj)⟩

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (hsub : ∀ {u : ℕ → E}, Limited u → ∃ σ : ℕ → ℕ, StrictMono σ ∧ CauchySeq (u ∘ σ))

include hsub

theorem limited_compact {A : Set E} (h : IsLimitedSet A) : IsCompact (closure A) := by
  rw [isCompact_iff_isSeqCompact]
  intro z hz
  choose u hu hd using fun n => Metric.mem_closure_iff.mp (hz n)
    (1/((n : ℝ)+1)) (by positivity)
  obtain ⟨σ,hσ,hs⟩ := hsub (lim_of_set h hu)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hs
  have hz' : Tendsto (fun i => z i - u i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun i => norm_nonneg _) (fun i => by
      rw [← dist_eq_norm]
      exact (hd i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨x,isClosed_closure.mem_of_tendsto hx (Eventually.of_forall fun i =>
    subset_closure (hu (σ i))),σ,hσ,?_⟩
  simpa [Function.comp_def] using (hz'.comp hσ.tendsto_atTop).add hx

theorem bd_of_subseq : HasBD E := by
  intro A hA
  have hc := (limited_compact hsub hA).image (toWeakSpaceCLM ℝ E).continuous
  exact hc.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_mono subset_closure) hc.isClosed)

end

theorem bd : HasBD X := bd_of_subseq (E := ↥X) limited_subseq

end BG
end

/-! ## An estimate on successive disjoint bands -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

open BoundedContinuousFunction

theorem size {x : X} {R : ℝ} (h : 0 ≤ R) (h₁ : ‖fstX x‖ ≤ R)
    (h₂ : ∀ I, ‖sndX x I‖ ≤ R) : ‖x‖ ≤ R := by
  change ‖x.val‖ ≤ R
  rw [Prod.norm_def]
  exact max_le h₁ ((BoundedContinuousFunction.norm_le h).mpr h₂)

theorem size₂ (x : X) (I : Forest) : ‖sndX x I‖ ≤ ‖x‖ := by
  apply le_trans (norm_coe_le_norm (sndX x) I)
  change ‖x.val.2‖ ≤ ‖x.val‖
  rw [Prod.norm_def]
  exact le_max_right _ _

theorem lift_size (t : Tree) (g : G) (h : Has t g) : ‖lift t g h‖ ≤ ‖g‖ := by
  refine size (norm_nonneg _) le_rfl fun I => ?_
  change ‖gate t g I‖ ≤ _
  rw [gate_apply]
  split
  · exact Submodule.Quotient.norm_mk_le Y _
  · exact (norm_zero (E := D)).le.trans (norm_nonneg g)

def band (t w : Tree) (x : X) : Prop :=
  fstX x = 0 ∧ (∀ I : Forest, t ∉ I.nodes → sndX x I = 0) ∧
    ∀ I : Forest, w ∈ I.nodes → sndX x I = 0

theorem band.neg {t w : Tree} {x : X} (h : band t w x) : band t w ((-1:ℝ) • x) := by
  exact ⟨by rw [map_smul,h.1,smul_zero],
    fun I hI => by simp [h.2.1 I hI, map_smul],
    fun I hI => by simp [h.2.2 I hI, map_smul]⟩

theorem flip_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖(-1:ℝ) • x‖ = ‖x‖ := by simp

theorem bound_op {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (f : E →L[ℝ] H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖ :=
  ⟨‖f‖, norm_nonneg _, f.le_opNorm⟩

/-- An arbitrarily long signed sum from successive bands would have bounded norm. -/
theorem small_band (φ : X →L[ℝ] ℝ) {R e : ℝ} (hR : 0 ≤ R) (he : 0 < e) :
    ∃ t : Tree, ∀ w, Below t w → ∀ x, band t w x → ‖x‖ ≤ R → |φ x| ≤ e := by
  by_contra! bad
  have step (t : Tree) : ∃ w, Below t w ∧ ∃ x, band t w x ∧ ‖x‖ ≤ R ∧ e < φ x := by
    obtain ⟨w,hw,x,hx,hr,ha⟩ := bad t
    rcases lt_abs.mp ha with hp|hn
    · exact ⟨w,hw,x,hx,hr,hp⟩
    · exact ⟨w,hw,(-1:ℝ) • x,hx.neg,(flip_norm (E := ↥X) x).le.trans hr,
        by rw [map_smul,smul_eq_mul,neg_one_mul]; exact hn⟩
  have big (n : ℕ) : ∃ t : Tree, ∃ x : X, fstX x = 0 ∧
      (∀ I : Forest, t ∈ I.nodes → sndX x I = 0) ∧ ‖x‖ ≤ R ∧ (n:ℝ) * e ≤ φ x := by
    induction n with
    | zero => exact ⟨0,0,by simp,by simp,by simpa using hR,by simp⟩
    | succ n ih =>
      obtain ⟨t,x,hx,h0,hr,hφ⟩ := ih
      obtain ⟨w,hw,y,hy,hs,ha⟩ := step t
      have f : fstX (x+y) = 0 := by rw [map_add,hx,hy.1,add_zero]
      refine ⟨w,x+y,f,fun I hI => ?_,size hR (by rw [f,norm_zero]; exact hR) ?_,?_⟩
      · simp [h0 I (I.down hw hI),hy.2.2 I hI]
      · intro I
        by_cases hi : t ∈ I.nodes
        · simpa [h0 I hi] using (size₂ y I).trans hs
        · simpa [hy.2.1 I hi] using (size₂ x I).trans hr
      · rw [map_add,Nat.cast_succ]
        linarith
  obtain ⟨C,hC,hb⟩ := bound_op (E := ↥X) φ
  obtain ⟨n,hn⟩ := exists_nat_gt (C * R / e)
  obtain ⟨_,x,_,_,hr,hφ⟩ := big n
  have h := hb x
  rw [Real.norm_eq_abs] at h
  exact (not_le.mpr ((div_lt_iff₀ he).mp hn)) <|
    hφ.trans ((le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hr hC)))

end BG
end

/-! ## Simultaneous stabilization for operators into c₀ -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

theorem still (φ : X →L[ℝ] ℝ) :
    ∃ t : Tree, ∀ w, Below t w → ∀ x, band t w x → φ x = 0 := by
  choose b hb using fun n : ℕ => small_band φ (R := n) (by positivity)
    (e := 1/((n:ℝ)+1)) (by positivity)
  obtain ⟨t,ht⟩ := upper_seq b
  refine ⟨t,fun w hw x hx => ?_⟩
  by_contra hn
  have he := abs_pos.mpr hn
  obtain ⟨n,hr,ha⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ‖x‖) |>.and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he))).exists
  exact ha.not_ge (hb n w ((ht n).trans hw) x
    ⟨hx.1,fun I hI => hx.2.1 I fun h => hI (I.down (ht n) h),hx.2.2⟩ hr)

abbrev Z := C₀(ℕ, ℝ)

theorem zle (x : Z) (i : ℕ) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact BoundedContinuousFunction.norm_coe_le_norm x.toBCF i

def coord (i : ℕ) : Z →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x : Z => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => by rw [one_mul,Real.norm_eq_abs]; exact zle x i)

theorem kill_band (T : X →L[ℝ] Z) :
    ∃ t : Tree, ∀ w, Below t w → ∀ x, band t w x → T x = 0 := by
  choose b hb using fun i => still ((coord i).comp T)
  obtain ⟨t,ht⟩ := upper_seq b
  refine ⟨t,fun w hw x hx => ZeroAtInftyContinuousMap.ext fun i => ?_⟩
  exact hb i w ((ht i).trans hw) x
    ⟨hx.1,fun I hI => hx.2.1 I fun h => hI (I.down (ht i) h),hx.2.2⟩

theorem stable (T : X →L[ℝ] Z) :
    ∃ t : Tree, ∀ u v, Below t u → Below t v → ∀ g (hu : Has u g) (hv : Has v g),
      T (lift u g hu) = T (lift v g hv) := by
  obtain ⟨t,ht⟩ := kill_band T
  have h (u w : Tree) (h₁ : Below t u) (h₂ : Below u w) (g : G) (h : Has u g) :
      T (lift u g h) = T (lift w g (h₂.has h)) := by
    let x := lift u g h
    let y := lift w g (h₂.has h)
    have hx : band t w (x + (-1:ℝ) • y) := by
      refine ⟨?_,?_,?_⟩
      · rw [map_add,map_smul]
        change g + (-1:ℝ) • g = 0
        ext I
        change g I + (-1:ℝ) * g I = 0
        ring
      · intro I hI
        have hu : u ∉ I.nodes := fun a => hI (I.down h₁ a)
        have hw : w ∉ I.nodes := fun a => hu (I.down h₂ a)
        change gate u g I + (-1:ℝ) • gate w g I = 0
        simp [gate_apply,hu,hw]
      · intro I hI
        change gate u g I + (-1:ℝ) • gate w g I = 0
        simp [gate_apply,hI,I.down h₂ hI]
    have eq := ht w (h₁.trans h₂) _ hx
    rw [map_add,map_smul] at eq
    apply ZeroAtInftyContinuousMap.ext
    intro i
    have hi := congrArg (fun z : Z => z i) eq
    change T x i + (-1:ℝ) * T y i = 0 at hi
    change T x i = T y i
    linarith only [hi]
  refine ⟨t,fun u v hu hv g a b => ?_⟩
  obtain ⟨w,hw,hw'⟩ := upper_pair u v
  exact (h u w hu hw g a).trans (h v w hv hw' g b).symm

end BG
end

/-! ## Extending the values on the lifted signs -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

def e (n : ℕ) : X := lift (fun _ => r n) (r n) ⟨[],rfl⟩

theorem gate_r (t : Tree) (n : ℕ) : gate t (r n) = 0 := by
  have h : q (r n) = 0 := (Submodule.Quotient.mk_eq_zero Y).mpr (r_mem n)
  ext I
  simp [gate_apply,h]

theorem snd_e (n : ℕ) : sndX (e n) = 0 := gate_r _ n

theorem lift_r (t : Tree) (n : ℕ) (h : Has t (r n)) : lift t (r n) h = e n := by
  apply Subtype.ext
  change (r n, gate t (r n)) = (r n, gate _ (r n))
  rw [gate_r,gate_r]

theorem lift_add (t : Tree) (x y : G) (a : Has t x) (b : Has t y) (c : Has t (x+y)) :
    lift t (x+y) c = lift t x a + lift t y b := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change gate t (x+y) = gate t x + gate t y
  ext I
  by_cases h : t ∈ I.nodes <;> simp [gate_apply,h]

theorem lift_smul (t : Tree) (k : ℝ) (x : G) (a : Has t x) (b : Has t (k • x)) :
    lift t (k • x) b = k • lift t x a := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change gate t (k • x) = k • gate t x
  ext I
  by_cases h : t ∈ I.nodes <;> simp [gate_apply,h]

/-- Every operator into the null sequences agrees on the chosen vectors with
an operator defined on the full space of bounded functions. -/
theorem extend (T : X →L[ℝ] Z) : ∃ S : G →L[ℝ] Z, ∀ n, S (r n) = T (e n) := by
  obtain ⟨t,ht⟩ := stable T
  choose u hu hg using upper_label t
  let f := fun x => T (lift (u x) x (hg x))
  have val (x : G) (w : Tree) (h : Below t w) (a : Has w x) : f x = T (lift w x a) :=
    ht (u x) w (hu x) h x (hg x) a
  have add (x y : G) : f (x+y) = f x + f y := by
    obtain ⟨v,hx,hy⟩ := upper_pair (u x) (u y)
    obtain ⟨w,hw,hs⟩ := upper_label v (x+y)
    have h := ((hu x).trans hx).trans hw
    rw [val (x+y) w h hs,val x w h ((hx.trans hw).has (hg x)),
      val y w h ((hy.trans hw).has (hg y)),lift_add w x y
      ((hx.trans hw).has (hg x)) ((hy.trans hw).has (hg y)),map_add]
  have mul (k : ℝ) (x : G) : f (k • x) = k • f x := by
    obtain ⟨w,hw,hs⟩ := upper_label (u x) (k • x)
    have h := (hu x).trans hw
    rw [val (k • x) w h hs,val x w h (hw.has (hg x)),lift_smul w k x (hw.has (hg x)),map_smul]
  let L : G →ₗ[ℝ] Z := { toFun := f, map_add' := add, map_smul' := mul }
  obtain ⟨C,hC,hb⟩ := bound_op (E := ↥X) (H := Z) T
  refine ⟨L.mkContinuous C (fun x => (hb (lift (u x) x (hg x))).trans
    (mul_le_mul_of_nonneg_left (lift_size _ _ _) hC)), fun n => ?_⟩
  change T (lift _ (r n) _) = _
  rw [lift_r]

end BG
end

/-! ## Failure of relative weak compactness in X -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

theorem weak_cluster {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℕ → E)
    (h : IsRelWeaklyCompact (Set.range v)) :
    ∃ x : E, ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (v n)) (V : Filter ℕ) (𝓝 (f x)) := by
  let z := toWeakSpace ℝ E ∘ v
  obtain ⟨x,_,hx⟩ := h.ultrafilter_le_nhds' (V.map z) <| Ultrafilter.mem_map.2 <|
    Eventually.of_forall (fun n => subset_closure ⟨v n,⟨n,rfl⟩,rfl⟩)
  have hz : Tendsto z (V : Filter ℕ) (𝓝 x) := hx
  exact ⟨(toWeakSpace ℝ E).symm x,fun f =>
    ((WeakBilin.eval_continuous (topDualPairing ℝ E).flip f).tendsto x).comp hz⟩

theorem zero_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E)
    (h : ∀ f : E →L[ℝ] ℝ, f x = 0) : x = 0 :=
  SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) h

/-- Each coordinate sees the negative constant at infinity, which is absent from Y. -/
theorem escape : ¬ IsRelWeaklyCompact (Set.range e) := by
  intro hc
  obtain ⟨x,h⟩ := weak_cluster (E := ↥X) e hc
  have hy : fstX x ∈ Y := by
    rw [← Submodule.Quotient.mk_eq_zero]
    apply zero_test (E := D)
    intro f
    refine tendsto_nhds_unique (h (f.comp (q.comp fstX))) ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    change 0 = f (q (r i))
    rw [show q (r i) = 0 from (Submodule.Quotient.mk_eq_zero Y).mpr (r_mem i),map_zero]
  refine Y_missing _ hy fun t => tendsto_nhds_unique
    (h ((BoundedContinuousFunction.evalCLM ℝ t).comp fstX)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(eventually_gt_atTop (t.sup id)).filter_mono Vle] with i hi
  have hn : i ∉ t := fun h => hi.not_ge (Finset.le_sup (f := id) h)
  exact (if_neg hn : (if i ∈ t then (1:ℝ) else -1) = -1).symm

end BG
end

/-! ## Thinning for bounded finitely additive measures -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

theorem chain {α : Type} {P : α → Prop} (a : α) (ha : P a)
    (R : ℕ → α → α → Prop) (h : ∀ n x, P x → ∃ y, P y ∧ R n x y) :
    ∃ z : ℕ → α, (∀ n, P (z n)) ∧ ∀ n, R n (z n) (z (n+1)) := by
  choose f hf using show ∀ n (x : Subtype P), ∃ y : Subtype P, R n x y from by
    intro n x
    obtain ⟨y,hy,hr⟩ := h n x.val x.property
    exact ⟨⟨y,hy⟩,hr⟩
  let z : ℕ → Subtype P := Nat.rec ⟨a,ha⟩ f
  exact ⟨fun n => (z n).val, fun n => (z n).property,fun n => hf n (z n)⟩

def Charge (μ : Set ℕ → ℝ) : Prop :=
  ∀ A B : Set ℕ, Disjoint A B → μ (A ∪ B) = μ A + μ B

theorem divide {J : Set ℕ} (hJ : J.Infinite) :
    ∃ K L : Set ℕ, K.Infinite ∧ L.Infinite ∧ K ⊆ J ∧ L ⊆ J ∧ Disjoint K L := by
  let u := hJ.natEmbedding J
  let p := fun i : ℕ => (u (2*i)).val
  let q := fun i : ℕ => (u (2*i+1)).val
  have hp : Function.Injective p := by
    intro i j h
    have : 2*i = 2*j := u.injective (Subtype.ext h)
    omega
  have hq : Function.Injective q := by
    intro i j h
    have : 2*i+1 = 2*j+1 := u.injective (Subtype.ext h)
    omega
  refine ⟨Set.range p,Set.range q,Set.infinite_range_of_injective hp,
    Set.infinite_range_of_injective hq,Set.range_subset_iff.mpr (fun i => (u _).property),
    Set.range_subset_iff.mpr (fun i => (u _).property),Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨i,rfl⟩ ⟨j,h⟩
  have : 2*j+1 = 2*i := u.injective (Subtype.ext h)
  omega

/-- A bounded charge can be made uniformly small by thinning any infinite set. -/
theorem thin {μ : Set ℕ → ℝ} (hμ : Charge μ) {C : ℝ} (hb : ∀ A, |μ A| ≤ C)
    {J : Set ℕ} (hJ : J.Infinite) {d : ℝ} (hd : 0 < d) :
    ∃ K : Set ℕ, K.Infinite ∧ K ⊆ J ∧ ∀ A ⊆ K, |μ A| ≤ d := by
  by_contra! h
  have big (n : ℕ) : ∃ P N S : Set ℕ, S.Infinite ∧ S ⊆ J ∧
      Disjoint P S ∧ Disjoint N S ∧ (n:ℝ) * d ≤ μ P - μ N := by
    induction n with
    | zero => exact ⟨∅,∅,J,hJ,Set.Subset.rfl,by simp,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨P,N,S,hS,hs,hp,hn,hl⟩ := ih
      obtain ⟨K,L,hK,hL,hk,hℓ,hkl⟩ := divide hS
      obtain ⟨A,ha,hm⟩ := h K hK (hk.trans hs)
      have hal := hkl.mono_left ha
      have hsub := ha.trans hk
      have hpl := hp.mono_right hℓ
      have hnl := hn.mono_right hℓ
      rcases lt_abs.mp hm with hm | hm
      · refine ⟨P ∪ A,N,L,hL,hℓ.trans hs,Disjoint.sup_left hpl hal,hnl,?_⟩
        rw [hμ P A (hp.mono_right hsub),Nat.cast_succ]
        linarith
      · refine ⟨P,N ∪ A,L,hL,hℓ.trans hs,hpl,Disjoint.sup_left hnl hal,?_⟩
        rw [hμ N A (hn.mono_right hsub),Nat.cast_succ]
        linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C/d)
  obtain ⟨P,N,_,_,_,_,_,h⟩ := big n
  linarith [(div_lt_iff₀ hd).mp hn, (abs_le.mp (hb P)).2,(abs_le.mp (hb N)).1]

end BG
end

/-! ## Phillips' diagonal argument -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

/-- Diagonal form of Phillips' lemma for charges on all subsets of ℕ. -/
theorem diagonal {μ : ℕ → Set ℕ → ℝ} (ha : ∀ n, Charge (μ n))
    (hb : ∀ n, ∃ C : ℝ, ∀ A, |μ n A| ≤ C)
    (hz : ∀ A, Tendsto (fun i => μ i A) atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d) (hl : ∀ i, d < μ i {i}) : False := by
  let OK := fun z : Set ℕ × Set ℕ => z.1 ⊆ z.2 ∧ (z.2 \ z.1).Infinite
  let R := fun (n : ℕ) (x y : Set ℕ × Set ℕ) => x.1 ⊆ y.1 ∧ y.2 ⊆ x.2 ∧
    ∃ i ≥ n, ∀ A, y.1 ⊆ A → A ⊆ y.2 → d/2 < μ i A
  have step : ∀ n x, OK x → ∃ y, OK y ∧ R n x y := by
    rintro n ⟨P,B⟩ ⟨hP,hB⟩
    change P ⊆ B at hP
    change (B \ P).Infinite at hB
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((hz P).eventually
      (lt_mem_nhds (show -(d/4) < 0 by linarith)))
    obtain ⟨i,⟨hi,hi'⟩,hni⟩ := hB.exists_gt (max N n)
    have hneg : -(d/4) < μ i P := hN i ((le_max_left _ _).trans hni.le)
    let Q := P ∪ {i}
    have hq : Q ⊆ B := Set.union_subset hP (Set.singleton_subset_iff.mpr hi)
    obtain ⟨C,hC⟩ := hb i
    obtain ⟨K,hK,hk,hs⟩ := thin (ha i) hC (hB.sdiff (Set.finite_singleton i))
      (show 0 < d/4 by positivity)
    have hk' : K ⊆ B \ Q := by
      intro j hj
      obtain ⟨⟨hj,hjp⟩,hji⟩ := hk hj
      exact ⟨hj,fun h => h.elim hjp hji⟩
    have hqk : Disjoint Q K := Set.disjoint_left.mpr fun j hj hj' => (hk' hj').2 hj
    refine ⟨(Q,Q ∪ K),⟨Set.subset_union_left, hK.mono (fun j hj =>
      ⟨Or.inr hj,(hk' hj).2⟩)⟩, Set.subset_union_left,
      Set.union_subset hq (fun j hj => (hk' hj).1), i,(le_max_right _ _).trans hni.le,?_⟩
    intro A hA hA'
    have hsub : A \ Q ⊆ K := fun j hj => (hA' hj.1).resolve_left hj.2
    have heq : A = Q ∪ (A \ Q) := by
      ext j
      exact ⟨fun hj => or_iff_not_imp_left.mpr fun h => ⟨hj,h⟩,
        fun h => h.elim (@hA j) fun f => f.1⟩
    have hadd : μ i Q = μ i P + μ i {i} := ha i P {i} (Set.disjoint_singleton_right.mpr hi')
    rw [heq,ha i Q _ (hqk.mono_right hsub),hadd]
    linarith only [hl i,hneg,(abs_le.mp (hs _ hsub)).1]
  obtain ⟨z,hz',hr⟩ := chain (P := OK) (∅,Set.univ) (by simp [OK,Set.infinite_univ]) R step
  have hp : Monotone fun n => (z n).1 :=
    monotone_nat_of_le_succ (fun n => (hr n).1)
  have hq : Antitone fun n => (z n).2 :=
    antitone_nat_of_succ_le (fun n => (hr n).2.1)
  let A := ⋃ n, (z n).1
  have hu (k : ℕ) : A ⊆ (z k).2 := by
    refine Set.iUnion_subset fun n => ?_
    rcases le_total n k with h|h
    · exact (hp h).trans (hz' k).1
    · exact (hz' n).1.trans (hq h)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hz A).eventually (gt_mem_nhds (half_pos hd)))
  obtain ⟨i,hi,h⟩ := (hr N).2.2
  exact (hN i hi).not_ge (h A (Set.subset_iUnion (fun n => (z n).1) (N+1)) (hu _)).le

end BG
end

/-! ## Testing disjointly supported functions -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

theorem incompatible {φ : ℕ → G →L[ℝ] ℝ}
    (hz : ∀ x, Tendsto (fun i => φ i x) atTop (𝓝 0))
    (x : ℕ → G) (hn : ∀ i, ‖x i‖ ≤ 2)
    (hs : ∀ i j t, x i t ≠ 0 → x j t ≠ 0 → i = j)
    {d : ℝ} (hd : 0 < d) (hl : ∀ i, d < φ i (x i)) : False := by
  let f := fun (A : Set ℕ) (t : Finset ℕ) =>
    if h : ∃ i, x i t ≠ 0 then if h.choose ∈ A then x h.choose t else 0 else 0
  have hf (A t) : |f A t| ≤ 2 := by
    dsimp [f]
    split
    next h =>
      split
      · exact (ev_le _ _).trans (hn _)
      · simp
    next => simp
  let mix := fun A => pack (f A) (hf A)
  have add (A B : Set ℕ) (h : Disjoint A B) : mix (A ∪ B) = mix A + mix B := by
    ext t
    change f _ t = f A t + f B t
    by_cases hp : ∃ i, x i t ≠ 0
    · by_cases ha : hp.choose ∈ A
      · have hb := Set.disjoint_left.mp h ha
        simp [f,hp,ha,hb]
      · simp [f,hp,ha]
    · simp [f,hp]
  have one (i : ℕ) : mix {i} = x i := by
    ext t
    change f {i} t = x i t
    by_cases hp : ∃ j, x j t ≠ 0
    · by_cases hi : x i t = 0
      · have he : hp.choose ≠ i := fun h => hp.choose_spec (h.symm ▸ hi)
        simp [f,hp,he,hi]
      · have he := hs _ _ _ hp.choose_spec hi
        simp [f,hp,he]
    · have hi : x i t = 0 := Classical.byContradiction fun h => hp ⟨i,h⟩
      simp [f,hp,hi]
  refine diagonal (μ := fun n A => φ n (mix A)) (fun n A B h => ?_)
    (fun n => ⟨‖φ n‖ * 2,fun A => ?_⟩) (fun A => hz (mix A)) hd (fun i => ?_)
  · simp only [add A B h,map_add]
  · rw [← Real.norm_eq_abs]
    exact ((φ n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (bnd (hf A)) (norm_nonneg _))
  · rw [one]
    exact hl i

end BG
end

/-! ## A positive functional controlling the dual sequence -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

open BoundedContinuousFunction

theorem almost_norm (f : G →L[ℝ] ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ s : G, ‖s‖ ≤ 1 ∧ ‖f‖ - d < f s := by
  obtain ⟨x,hx,hf⟩ := f.exists_lt_apply_of_lt_opNorm (sub_lt_self ‖f‖ hd)
  rw [Real.norm_eq_abs] at hf
  rcases lt_abs.mp hf with h|h
  · exact ⟨x,hx.le,h⟩
  · exact ⟨-x,by rw [norm_neg]; exact hx.le, by rwa [map_neg]⟩

theorem control_estimate (f : G →L[ℝ] ℝ) (s : G) (hs : ‖s‖ ≤ 1)
    {d : ℝ} (hd : ‖f‖ - d < f s) (h w : G) (hw : ∀ t, |w t| ≤ h t) :
    f w ≤ f (s*h) + ‖h‖ * d := by
  have hnorm : ‖‖h‖ • s - s*h + w‖ ≤ ‖h‖ := by
    refine bnd fun t => ?_
    change |‖h‖ * s t - s t * h t + w t| ≤ _
    rw [show ‖h‖ * s t - s t * h t = (‖h‖ - h t) * s t by ring]
    have ha : 0 ≤ ‖h‖ - h t := sub_nonneg.mpr ((le_abs_self _).trans (ev_le _ _))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg ha]
    have hs' := mul_le_mul_of_nonneg_left ((ev_le s t).trans hs) ha
    linarith only [hs',hw t]
  have hle := (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg f))
  rw [Real.norm_eq_abs,map_add,map_sub,map_smul,smul_eq_mul] at hle
  linarith only [(abs_le.mp hle).2,mul_le_mul_of_nonneg_left hd.le (norm_nonneg h)]

def Controls (L : G →L[ℝ] ℝ) (φ : ℕ → G →L[ℝ] ℝ) : Prop :=
  ∀ (h : G) (c : ℝ), L h < c →
    ∀ᶠ i in (V : Filter ℕ), ∀ w : G, (∀ t, |w t| ≤ h t) → φ i w < c

theorem Controls.pos {L : G →L[ℝ] ℝ} {φ : ℕ → G →L[ℝ] ℝ} (hl : Controls L φ)
    {h : G} (hh : ∀ t, 0 ≤ h t) : 0 ≤ L h := by
  by_contra! hn
  obtain ⟨i,hi⟩ := (hl h 0 hn).exists
  have he := hi 0 (by simpa using hh)
  simp at he

theorem Controls.mono' {L : G →L[ℝ] ℝ} {φ : ℕ → G →L[ℝ] ℝ} (hl : Controls L φ)
    {x y : G} (h : ∀ t, x t ≤ y t) : L x ≤ L y := by
  have hg : 0 ≤ L (y-x) := hl.pos (fun t => sub_nonneg.mpr (h t))
  rwa [map_sub,sub_nonneg] at hg

/-- A positive limit of almost norming twists controls all vectors
dominated by any one fixed positive function. -/
theorem variation {φ : ℕ → G →L[ℝ] ℝ} {C : ℝ} (hb : ∀ i, ‖φ i‖ ≤ C) :
    ∃ L : G →L[ℝ] ℝ, Controls L φ := by
  let d := fun i : ℕ => 1/((i:ℝ)+1)
  choose s hs ht using fun i => almost_norm (φ i) (d := d i) (by unfold d; positivity)
  let a := fun i => (φ i).toLinearMap.comp (LinearMap.mulLeft ℝ (s i))
  have ha (i x) : |a i x| ≤ C * ‖x‖ := by
    change |φ i (s i * x)| ≤ _
    rw [← Real.norm_eq_abs]
    refine ((φ i).le_opNorm _).trans ?_
    have h := norm_mul_le (s i) x
    have h' : ‖s i * x‖ ≤ ‖x‖ := h.trans (mul_le_of_le_one_left (norm_nonneg _) (hs i))
    exact mul_le_mul (hb i) h' (norm_nonneg _) ((norm_nonneg (φ i)).trans (hb i))
  obtain ⟨L,hL⟩ := pointLimit a ha
  refine ⟨L,fun h c hc => ?_⟩
  have ht0 : Tendsto d (V : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Vle
  have hlim : Tendsto (fun i => a i h + ‖h‖ * d i) (V : Filter ℕ) (𝓝 (L h)) := by
    simpa using (hL h).add (ht0.const_mul ‖h‖)
  filter_upwards [hlim.eventually (gt_mem_nhds hc)] with i hi w hw
  exact lt_of_le_of_lt (control_estimate (φ i) (s i) (hs i) (ht i) h w hw) hi

end BG
end

/-! ## Quadratic minimization under finite constraints -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

open BoundedContinuousFunction

def Good (φ : ℕ → G →L[ℝ] ℝ) (a : ℝ) (n : ℕ) (x : G) : Prop :=
  ‖x‖ ≤ 1 ∧ ∀ i < n, a ≤ φ i x

theorem Good.mid {φ : ℕ → G →L[ℝ] ℝ} {a : ℝ} {n : ℕ} {x y : G}
    (hx : Good φ a n x) (hy : Good φ a n y) :
    Good φ a n ((1/2:ℝ) • (x+y)) := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [norm_add_le x y,hx.1,hy.1]
  · intro i hi
    rw [map_smul,map_add,smul_eq_mul]
    linarith only [hx.2 i hi,hy.2 i hi]

theorem energy_identity (L : G →L[ℝ] ℝ) (x y : G) :
    L ((y-x)*(y-x)) + 4 * L (((1/2:ℝ) • (x+y)) * ((1/2:ℝ) • (x+y))) =
      2 * L (x*x) + 2 * L (y*y) := by
  have he : (y-x)*(y-x) + (4:ℝ) • (((1/2:ℝ) • (x+y)) * ((1/2:ℝ) • (x+y))) =
      (2:ℝ) • (x*x) + (2:ℝ) • (y*y) := by
    ext t
    simp only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,
      BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul]
    ring
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg L he

/-- Midpoints make near-minimizers of the quadratic energy close on every later set. -/
theorem near {φ : ℕ → G →L[ℝ] ℝ} {a : ℝ} (h : ∀ n, ∃ x, Good φ a n x)
    {L : G →L[ℝ] ℝ} (hl : Controls L φ) {d : ℝ} (hd : 0 < d) :
    ∃ x : G, ‖x‖ ≤ 1 ∧ ∀ n, ∃ y, Good φ a n y ∧ L ((y-x)*(y-x)) < d := by
  let S := {b : ℝ | ∃ n, ∀ x, Good φ a n x → b ≤ L (x*x)}
  have hs : S.Nonempty := ⟨0,0,fun x _ => hl.pos (fun t => mul_self_nonneg (x t))⟩
  have hb : BddAbove S := by
    refine ⟨L 1, ?_⟩
    rintro b ⟨n,hn⟩
    obtain ⟨x,hx⟩ := h n
    refine (hn x hx).trans (hl.mono' (fun t => ?_))
    change x t * x t ≤ 1
    have ht := abs_le.mp ((ev_le x t).trans hx.1)
    nlinarith only [ht.1,ht.2]
  have find (n : ℕ) : ∃ x, Good φ a n x ∧ L (x*x) < sSup S + d/8 := by
    by_contra! hn
    have he : sSup S + d/8 ∈ S := ⟨n,hn⟩
    linarith [le_csSup hb he]
  obtain ⟨b,⟨N,hN⟩,hb'⟩ := exists_lt_of_lt_csSup hs (sub_lt_self _ (show 0 < d/8 by positivity))
  obtain ⟨x,hx,hx'⟩ := find N
  refine ⟨x,hx.1,fun n => ?_⟩
  obtain ⟨y,hy,hy'⟩ := find (max n N)
  have hyN : Good φ a N y :=
    ⟨hy.1,fun i hi => hy.2 i (lt_of_lt_of_le hi (le_max_right _ _))⟩
  refine ⟨y,⟨hy.1,fun i hi => hy.2 i (lt_of_lt_of_le hi (le_max_left _ _))⟩,?_⟩
  linarith only [hN _ (hx.mid hyN), energy_identity L x y,hx',hy',hb']

end BG
end

/-! ## Removing the previously used coordinates -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

abbrev Region := Set (Finset ℕ)

def mask (A : Region) : G :=
  pack (fun t => if t ∈ A then 1 else 0) (C := 1) (by intro t; split <;> simp)

theorem mask_apply (A : Region) (t : Finset ℕ) :
    mask A t = if t ∈ A then 1 else 0 := rfl

def crop (v : G) (A : Region) : G := v * mask A

theorem crop_apply (v : G) (A : Region) (t : Finset ℕ) :
    crop v A t = if t ∈ A then v t else 0 := by
  change v t * mask A t = _
  rw [mask_apply]
  split <;> simp

theorem crop_le (v : G) (A : Region) : ‖crop v A‖ ≤ ‖v‖ := by
  apply bnd
  intro t
  rw [crop_apply]
  split
  · exact ev_le _ _
  · simp

theorem dominated {v : G} (hv : ‖v‖ ≤ 2) (A : Region) :
    ∀ t, |crop v A t| ≤ ((2:ℝ) • mask A) t := by
  intro t
  change _ ≤ (2:ℝ) * mask A t
  rw [crop_apply,mask_apply]
  split
  · simpa using (ev_le v t).trans hv
  · simp

def part (v : G) (c : ℝ) (A : Region) : Region := {t | c < |v t| ∧ t ∉ A}

theorem residual (v : G) {c : ℝ} (hc : 0 < c) (A : Region) :
    ‖v - crop v A - crop v (part v c A)‖ ≤ c := by
  refine bnd fun t => ?_
  change |v t - crop v A t - crop v (part v c A) t| ≤ c
  by_cases ht : t ∈ A
  · simp [crop_apply,part,ht,hc.le]
  by_cases h : c < |v t|
  · simp [crop_apply,part,ht,h,hc.le]
  · simpa [crop_apply,part,ht,h] using le_of_not_gt h

theorem new_mass {φ : ℕ → G →L[ℝ] ℝ} {L : G →L[ℝ] ℝ} (hl : Controls L φ)
    (v : G) {c : ℝ} (hc : 0 < c) (A : Region) {d : ℝ}
    (hv : L (v*v) < c^2 * (d - L (mask A))) : L (mask (A ∪ part v c A)) < d := by
  have he : mask (A ∪ part v c A) = mask A + mask (part v c A) := by
    ext t
    change mask _ t = mask _ t + mask _ t
    by_cases ht : t ∈ A <;> simp [mask_apply,part,ht]
  have hs : L ((c^2) • mask (part v c A)) ≤ L (v*v) := by
    apply hl.mono'
    intro t
    change c^2 * mask (part v c A) t ≤ v t * v t
    rw [mask_apply]
    split
    next h =>
      rw [mul_one,← sq,← sq_abs (v t)]
      exact pow_le_pow_left₀ hc.le (le_of_lt h.1) _
    next => simpa using mul_self_nonneg (v t)
  rw [map_smul,smul_eq_mul] at hs
  rw [he,map_add]
  have := lt_of_mul_lt_mul_left (hs.trans_lt hv) (sq_nonneg c)
  linarith

end BG
end

/-! ## Extraction of a disjoint sequence -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

theorem extract_part {φ : ℕ → G →L[ℝ] ℝ} {L : G →L[ℝ] ℝ} (hl : Controls L φ)
    {C : ℝ} (hC : 0 < C) (hb : ∀ i, ‖φ i‖ ≤ C)
    (hz : ∀ x, Tendsto (fun i => φ i x) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) (h : ∀ n, ∃ x, Good φ a n x)
    (n : ℕ) (A : Region) (hA : L (mask A) < a/16) :
    ∃ B : Region, L (mask B) < a/16 ∧ A ⊆ B ∧ ∃ i ≥ n, ∃ z : G, ‖z‖ ≤ 2 ∧
      a/2 < φ i z ∧ ∀ t, z t ≠ 0 → t ∈ B ∧ t ∉ A := by
  let c := a / (8*C)
  have hc : 0 < c := by unfold c; positivity
  have hcc : C*c = a/8 := by unfold c; field_simp
  have hp : 0 < c^2 * (a/16 - L (mask A)) :=
    mul_pos (pow_pos hc _) (sub_pos.mpr hA)
  obtain ⟨x,hx,hy⟩ := near h hl hp
  have h₁ := hl ((2:ℝ) • mask A) (a/8) (by rw [map_smul,smul_eq_mul]; linarith)
  have h₂ := ((hz x).mono_left Vle).eventually (gt_mem_nhds (show 0 < a/8 by positivity))
  obtain ⟨i,hi,hi',hni⟩ := (h₁.and (h₂.and ((eventually_ge_atTop n).filter_mono Vle))).exists
  obtain ⟨y,hy,hxy⟩ := hy (i+1)
  let v := y-x
  have hv : ‖v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [hy.1,hx])
  let B := part v c A
  refine ⟨A ∪ B,new_mass hl _ hc A hxy,Set.subset_union_left,
    i,hni,crop v B,(crop_le _ _).trans hv,?_,?_⟩
  · have old := hi _ (dominated hv A)
    have small := ((φ i).le_of_opNorm_le (hb i) _).trans
      (mul_le_mul_of_nonneg_left (residual v hc A) hC.le)
    change ‖φ i (v - crop v A - crop v B)‖ ≤ C*c at small
    rw [Real.norm_eq_abs,map_sub,map_sub,hcc] at small
    have hφ : φ i v = φ i y - φ i x := map_sub (φ i) y x
    linarith only [(abs_le.mp small).2, old, hφ, hi',hy.2 i (Nat.lt_succ_self i),ha]
  · intro t ht
    have ht' : t ∈ B := by
      by_contra hn
      exact ht (by rw [crop_apply,if_neg hn])
    exact ⟨Or.inr ht',ht'.2⟩

theorem no_good {φ : ℕ → G →L[ℝ] ℝ} {C : ℝ} (hC : 0 < C) (hb : ∀ i, ‖φ i‖ ≤ C)
    (hz : ∀ x, Tendsto (fun i => φ i x) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) (h : ∀ n, ∃ x, Good φ a n x) : False := by
  obtain ⟨L,hl⟩ := variation hb
  let P := fun A => L (mask A) < a/16
  let R := fun n (A B : Region) => A ⊆ B ∧ ∃ i ≥ n, ∃ z : G, ‖z‖ ≤ 2 ∧
    a/2 < φ i z ∧ ∀ t, z t ≠ 0 → t ∈ B ∧ t ∉ A
  have h0 : P ∅ := by
    have he : mask ∅ = 0 := by ext; simp [mask_apply]
    unfold P
    rw [he,map_zero]
    positivity
  obtain ⟨A,-,hr⟩ := chain (P := P) ∅ h0 R (extract_part hl hC hb hz ha h)
  have hm : Monotone A := monotone_nat_of_le_succ fun n => (hr n).1
  choose i hi z hn hg hs using fun n => (hr n).2
  have ht : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  refine incompatible (φ := φ ∘ i) (fun x => (hz x).comp ht) z hn ?_ (half_pos ha) hg
  intro m n t h1 h2
  have h₁ := hs m t h1
  have h₂ := hs n t h2
  exact le_antisymm (le_of_not_gt fun h => h₁.2 (hm h h₂.1))
    (le_of_not_gt fun h => h₂.2 (hm h h₁.1))

end BG
end

/-! ## Coordinate limits of operator images lie in c₀ -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

theorem upper_null {φ : ℕ → G →L[ℝ] ℝ} {C : ℝ} (hC : 0 < C) (hb : ∀ i, ‖φ i‖ ≤ C)
    (hz : ∀ x, Tendsto (fun i => φ i x) atTop (𝓝 0))
    {U : Ultrafilter ℕ} {y : ℕ → ℝ}
    (hy : ∀ i, Tendsto (fun j => φ i (r j)) (U : Filter ℕ) (𝓝 (y i)))
    {a : ℝ} (ha : 0 < a) : ∀ᶠ i in atTop, y i < a := by
  by_contra! h
  choose σ hσ hs using frequently_atTop.mp h
  have ht : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  refine no_good (φ := fun i => φ (σ i)) hC (fun i => hb _) (fun x => (hz x).comp ht)
    (half_pos ha) (fun n => ?_)
  have h : ∀ᶠ j in (U : Filter ℕ), ∀ i ∈ range n, a/2 < φ (σ i) (r j) :=
    (eventually_all_finset _).mpr fun i _ => (hy _).eventually
      (lt_mem_nhds ((half_lt_self ha).trans_le (hs i)))
  obtain ⟨j,hj⟩ := h.exists
  exact ⟨r j,r_norm j,fun i hi => (hj i (mem_range.mpr hi)).le⟩

theorem dual_null {φ : ℕ → G →L[ℝ] ℝ} {C : ℝ} (hC : 0 < C) (hb : ∀ i, ‖φ i‖ ≤ C)
    (hz : ∀ x, Tendsto (fun i => φ i x) atTop (𝓝 0))
    {U : Ultrafilter ℕ} {y : ℕ → ℝ}
    (hy : ∀ i, Tendsto (fun j => φ i (r j)) (U : Filter ℕ) (𝓝 (y i))) :
    Tendsto y atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun _ ha => upper_null hC hb hz hy ha⟩
  have h₁ (i : ℕ) : ‖-φ i‖ ≤ C := (norm_neg (φ i)).le.trans (hb i)
  have h₂ (x : G) : Tendsto (fun i => (-φ i) x) atTop (𝓝 0) := by
    simpa using (hz x).neg
  have h₃ (i : ℕ) : Tendsto (fun j => (-φ i) (r j)) (U : Filter ℕ) (𝓝 (-y i)) :=
    (hy i).neg
  filter_upwards [upper_null (φ := fun i => -φ i) (y := fun i => -y i)
    hC h₁ h₂ h₃ (neg_pos.mpr ha)] with i hi
  exact neg_lt_neg_iff.mp hi

theorem z_null (x : Z) : Tendsto x atTop (𝓝 0) := by
  rw [← cocompact_eq_atTop]
  exact x.zero_at_infty'

def toZ (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0)) : Z :=
  { toFun := u
    continuous_toFun := continuous_of_discreteTopology
    zero_at_infty' := by rwa [cocompact_eq_atTop] }

theorem coord_limit (S : G →L[ℝ] Z) (U : Ultrafilter ℕ) :
    ∃ y : Z, ∀ i, Tendsto (fun j => S (r j) i) (U : Filter ℕ) (𝓝 (y i)) := by
  let φ := fun i => (coord i).comp S
  let y := fun i => (U : Filter ℕ).limUnder (fun j => φ i (r j))
  have h (i x) : |φ i x| ≤ ‖S‖ * ‖x‖ := (zle (S x) i).trans (S.le_opNorm x)
  have hy (i : ℕ) : Tendsto (fun j => φ i (r j)) (U : Filter ℕ) (𝓝 (y i)) :=
    real_lim U _ fun j => (h i _).trans (mul_le_of_le_one_right (norm_nonneg S) (r_norm j))
  have hb (i) : ‖φ i‖ ≤ ‖S‖+1 :=
    (ContinuousLinearMap.opNorm_le_bound (φ i) (norm_nonneg S)
      (fun x => by rw [Real.norm_eq_abs]; exact h i x)).trans (by linarith)
  have hz (x) : Tendsto (fun i => φ i x) atTop (𝓝 0) := z_null (S x)
  have ht := dual_null (by positivity : 0 < ‖S‖+1) hb hz hy
  exact ⟨toZ y ht,hy⟩

end BG
end

/-! ## Weak convergence on bounded subsets of c₀ -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

theorem znorm {x : Z} {C : ℝ} (h : ∀ i, |x i| ≤ C) : ‖x‖ ≤ C :=
  (BoundedContinuousFunction.norm_le_of_nonempty (f := x.toBCF)).mpr
    (fun i => by rw [Real.norm_eq_abs]; exact h i)

theorem almost_z (f : Z →L[ℝ] ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ y : Z, ‖y‖ ≤ 1 ∧ ‖f‖ - d < f y := by
  obtain ⟨x,hx,hf⟩ := f.exists_lt_apply_of_lt_opNorm (sub_lt_self ‖f‖ hd)
  rw [Real.norm_eq_abs] at hf
  rcases lt_abs.mp hf with h|h
  · exact ⟨x,hx.le,h⟩
  · exact ⟨-x,(norm_neg x).le.trans hx.le, by rwa [map_neg]⟩

/-- A functional on c₀ is uniformly small on bounded vectors small on a suitable
finite initial segment. Test it on the sum with an almost norming vector. -/
theorem z_tail (f : Z →L[ℝ] ℝ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ d > 0, ∃ N : ℕ, ∀ w : Z, ‖w‖ ≤ C → (∀ i < N, |w i| ≤ d) → |f w| < ε := by
  obtain ⟨d,hd,hu⟩ := exists_pos_mul_lt hε (C + ‖f‖ * (C+1))
  obtain ⟨y,hy,hf⟩ := almost_z f hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (z_null y)) d hd)
  have upper (w : Z) (hw : ‖w‖ ≤ C) (hs : ∀ i < N, |w i| ≤ d) : f w < ε := by
    have he : ‖C • y + w‖ ≤ C + (C+1)*d := by
      refine znorm fun i => ?_
      change |C * y i + w i| ≤ _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hC]
      by_cases hi : i < N
      · have h := mul_le_of_le_one_right hC ((zle y i).trans hy)
        linarith only [h,hs i hi,mul_nonneg hC hd.le]
      · have h := hN i (le_of_not_gt hi)
        rw [Real.dist_eq,sub_zero] at h
        linarith only [mul_le_mul_of_nonneg_left h.le hC,(zle w i).trans hw,hd]
    have h := (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg f))
    rw [Real.norm_eq_abs,map_add,map_smul,smul_eq_mul] at h
    linarith only [hu,mul_le_mul_of_nonneg_left hf.le hC,(abs_le.mp h).2]
  refine ⟨d,hd,N,fun w hw hs => abs_lt.mpr ⟨?_,upper w hw hs⟩⟩
  have hn := upper (-w) ((norm_neg w).le.trans hw) fun i hi => by
    change |-w i| ≤ d
    rw [abs_neg]
    exact hs i hi
  rw [map_neg] at hn
  linarith only [hn]

theorem z_weak {U : Ultrafilter ℕ} {v : ℕ → Z} {y : Z} {C : ℝ}
    (hb : ∀ n, ‖v n‖ ≤ C) (hy : ∀ i, Tendsto (fun n => v n i) (U : Filter ℕ) (𝓝 (y i)))
    (f : Z →L[ℝ] ℝ) : Tendsto (fun n => f (v n)) (U : Filter ℕ) (𝓝 (f y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,N,h⟩ := z_tail f (add_nonneg ((norm_nonneg (v 0)).trans (hb 0))
    (norm_nonneg y)) hε
  have he : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ range N, dist (v n i) (y i) < d :=
    (eventually_all_finset _).mpr fun i _ => Metric.tendsto_nhds.mp (hy i) d hd
  filter_upwards [he] with n hn
  rw [Real.dist_eq,← map_sub]
  apply h _ ((norm_sub_le _ _).trans (add_le_add_left (hb n) _))
  intro i hi
  exact (Real.dist_eq _ _ ▸ (hn i (mem_range.mpr hi)).le : |v n i - y i| ≤ d)

end BG
end

/-! ## Compactness and conclusion -/

noncomputable section
namespace BG

open Filter Topology Finset OMA.S_mo_234036
open scoped Classical ZeroAtInfty

/-- All ultrafilter limits on the index set suffice for relative compactness. -/
theorem compact_range {E : Type} [TopologicalSpace E] [T3Space E] (v : ℕ → E)
    (h : ∀ U : Ultrafilter ℕ, ∃ y, Tendsto v (U : Filter ℕ) (𝓝 y)) :
    IsCompact (closure (Set.range v)) := by
  have h' (U : Ultrafilter ℕ) : ∃ c, Tendsto v (comap pure (𝓝 U)) (𝓝 c) := by
    obtain ⟨y,hy⟩ := h U
    exact ⟨y,hy.mono_left (ultrafilter_comap_pure_nhds _)⟩
  have hc : Continuous (Ultrafilter.extend v) := by
    let _ : TopologicalSpace ℕ := ⊥
    exact isDenseInducing_pure.continuous_extend h'
  have hk := isCompact_range hc
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  rintro _ ⟨i,rfl⟩
  exact ⟨pure i,ultrafilter_extend_pure v i⟩

theorem weak_range {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℕ → E)
    (h : ∀ U : Ultrafilter ℕ, ∃ y : E, ∀ f : E →L[ℝ] ℝ,
      Tendsto (fun n => f (v n)) (U : Filter ℕ) (𝓝 (f y))) :
    IsRelWeaklyCompact (Set.range v) := by
  have hinj : Function.Injective ⇑(topDualPairing ℝ E).flip := by
    intro x y he
    apply sub_eq_zero.mp
    apply zero_test
    intro f
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun g : StrongDual ℝ E →ₗ[ℝ] ℝ => g f) he)
  unfold IsRelWeaklyCompact
  rw [← Set.range_comp]
  apply compact_range
  intro U
  obtain ⟨y,hy⟩ := h U
  exact ⟨toWeakSpace ℝ E y,
    (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ E).flip hinj).mpr hy⟩

theorem image_compact (S : G →L[ℝ] Z) : IsRelWeaklyCompact (Set.range (S ∘ r)) := by
  apply weak_range
  intro U
  obtain ⟨y,hy⟩ := coord_limit S U
  have hb (n) : ‖S (r n)‖ ≤ ‖S‖ :=
    (S.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg S) (r_norm n))
  exact ⟨y,z_weak hb hy⟩

theorem groth : IsGrothendieckSet (Set.range e) := by
  intro T
  obtain ⟨S,hS⟩ := extend T
  have he : T ∘ e = S ∘ r := funext (fun n => (hS n).symm)
  rw [← Set.range_comp,he]
  exact image_compact S

theorem result : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : CompleteSpace E), HasBD E ∧ ¬ HasWGP E :=
  ⟨↥X,inferInstance,inferInstance,inferInstance,bd,fun h => escape (h _ groth)⟩

end BG
end

theorem OMA.solution : type_of% @OMA.S_mo_234036.main := BG.result
