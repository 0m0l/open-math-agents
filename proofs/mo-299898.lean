import OMAStatements.S_mo_299898
import Mathlib

/-!
# An arithmetic code for the boundary theorem, and a choice-equivalent filling problem
Source: https://mathoverflow.net/questions/299898
Credit: @Cameron-Lyons

We complete the absoluteness strategy suggested by Andreas Blass.
Avoid quantifying over new points of the plane in the inner model.
Instead, test Taylor coefficients and samples on two fixed countable
grids. The two moduli are purely arithmetic in these data. We prove
equivalence, including the exact closed graph recovered in the outer
universe. For the application, apply the ZFC boundary theorem in L[r]
to obtain the arithmetic conclusion for each code r. ZF suffices for
the reverse direction: the compact sets used are Euclidean, the graph
fibers are unique, and any required approximations from a list can
use the first suitable index.

For the first question use possibly uncountable disk books. No choice
is used to decide which page an embedded filling determines. Its center
has a unique nonzero coordinate.
-/

namespace OMA.S_mo_299898

open Filter Set Function Metric Topology
open scoped Topology BigOperators

noncomputable section

/-! ## Simultaneous embedded fillings and unique decoding -/

section

variable {A : Type} [DecidableEq A] {s : Set A}

lemma rim {a : A} {z : ℂ} (h : z ∈ S) : page a z = (z,0) := by
  have hz : ‖z‖ = 1 := by simpa [S,mem_sphere] using h
  simp [page,hz]
  rfl

lemma fill {a : A} (ha : a ∈ s) : filling s (page a) := by
  refine ⟨?_,fun _ _ _ _ h => congrArg Prod.fst h,fun _ h => rim h,fun z hz => ⟨a,ha,z,hz,rfl⟩⟩
  apply Continuous.continuousOn
  apply Continuous.prodMk continuous_id
  apply continuous_pi
  intro b
  by_cases h : b = a <;> simp [h] <;> fun_prop

lemma decode {F : ℂ → ℂ × (A → ℝ)} (hf : filling s F) :
    ∃! a, a ∈ s ∧ (F 0).2 a ≠ 0 := by
  have h0 : (0:ℂ) ∈ C := by simp [C]
  obtain ⟨a,ha,z,hz,e⟩ := hf.2.2.2 0 h0
  have h : ‖z‖ ≠ 1 := by
    intro k
    have hs : z ∈ S := by simpa [S,mem_sphere]
    have eq := hf.2.1 h0 hz (e.trans ((rim hs).trans (hf.2.2.1 z hs).symm))
    rw [←eq,norm_zero] at k
    exact zero_ne_one k
  refine ⟨a,⟨ha,?_⟩,?_⟩
  · rw [e]
    simp [page,sub_ne_zero.mpr (Ne.symm h)]
  · intro b hb
    by_contra n
    exact hb.2 (by simp [e,page,n])

lemma book_result : books := by
  intro B _
  refine ⟨fun _ _ h => fill h,fun _ _ h => decode h,?_⟩
  intro I t
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨fun i => page (f i),fun i => fill (hf i)⟩
  · rintro ⟨F,hF⟩
    let f (i : I) := (decode (hF i)).choose
    exact ⟨f,fun i => (decode (hF i)).choose_spec.1.1⟩

end

/-! ## A countable system of tolerances and inner radii -/

lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
lemma step_small {ε : ℝ} (h : 0 < ε) : ∃ n, step n < ε := exists_nat_one_div_lt h

lemma rad_nonneg (n : ℕ) : 0 ≤ rad n := by
  rw [rad,step,sub_nonneg,div_le_iff₀ (by positivity)]
  simp

lemma rad_lt (n : ℕ) : rad n < 1 := sub_lt_self _ (step_pos n)

lemma rad_big {x : ℂ} (h : x ∈ D) : ∃ k, ‖x‖ < rad k := by
  have u : ‖x‖ < 1 := by simpa [D,mem_ball] using h
  obtain ⟨k,hk⟩ := step_small (sub_pos.mpr u)
  exact ⟨k,by unfold rad; linarith⟩

lemma rad_mono : Monotone rad := by
  intro i j hij
  unfold rad step
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) _

lemma portion (k : ℕ) : closedBall (0:ℂ) (rad k) ⊆ D := closedBall_subset_ball (rad_lt k)

lemma inside : D ⊆ C := ball_subset_closedBall
lemma border : S ⊆ C := sphere_subset_closedBall
lemma shut : closure D = C := closure_ball _ (by norm_num : (1:ℝ) ≠ 0)

/-! ## Pairwise separation on compact images -/

lemma anti_step : Antitone step := by
  intro i j hij
  unfold step
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

abbrev PlanePair := ℂ × ℂ

lemma uniform_on_compact {K : Set PlanePair} (hc : IsCompact K)
    (hi : InjOn Prod.fst K) (n : ℕ) :
    ∃ m, ∀ a ∈ K, ∀ b ∈ K, dist a.1 b.1 < step m → dist a.2 b.2 < step n := by
  let W := fun m => {q : PlanePair × PlanePair |
    step m < dist q.1.1 q.2.1 ∨ dist q.1.2 q.2.2 < step n}
  have ho (m : ℕ) : IsOpen (W m) := by
    change IsOpen ({q : PlanePair × PlanePair | step m < dist q.1.1 q.2.1} ∪
      {q : PlanePair × PlanePair | dist q.1.2 q.2.2 < step n})
    exact (isOpen_lt continuous_const (by fun_prop)).union (isOpen_lt (by fun_prop) continuous_const)
  have hm : Monotone W := by
    intro i j hij q h
    exact h.imp_left ((anti_step hij).trans_lt)
  have hv : K ×ˢ K ⊆ ⋃ m, W m := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_iUnion]
    by_cases e : x.1 = y.1
    · have g : x = y := hi hx hy e
      subst y
      exact ⟨0,Or.inr (by simpa using step_pos n)⟩
    obtain ⟨m,hm'⟩ := step_small (dist_pos.mpr e)
    exact ⟨m,Or.inl hm'⟩
  obtain ⟨m,h⟩ := (hc.prod hc).elim_directed_cover W ho hv hm.directed_le
  exact ⟨m,fun a ha b hb e => (h (show (a,b) ∈ K ×ˢ K from ⟨ha,hb⟩)).resolve_left e.asymm⟩

lemma inverse_samples {K : Set ℂ} {f : ℂ → ℂ} (hk : IsCompact K)
    (hc : ContinuousOn f K) (hi : InjOn f K) {s : Set ℕ} {x : ℕ → ℂ}
    (hx : MapsTo x s K) : modulus s (f ∘ x) x := by
  let g := fun z => (f z,z)
  have k : IsCompact (g '' K) := hk.image_of_continuousOn (hc.prodMk continuousOn_id)
  have i : InjOn Prod.fst (g '' K) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ h
    exact congrArg g (hi ha hb h)
  intro n
  obtain ⟨m,h⟩ := uniform_on_compact k i n
  exact ⟨m,fun _ hj _ hl => h _ (mem_image_of_mem _ (hx hj)) _ (mem_image_of_mem _ (hx hl))⟩

/-! ## Uniqueness of each fiber, including at new points -/

lemma both_samples {K : Set ℂ} {f : ℂ → ℂ} (hk : IsCompact K)
    (hc : ContinuousOn f K) (hi : InjOn f K) {x : ℕ → ℂ}
    (hx : range x ⊆ K) : both x (f ∘ x) := by
  have h := Metric.uniformContinuousOn_iff.mp (hk.uniformContinuousOn_of_continuous hc)
  refine ⟨?_,inverse_samples hk hc hi (fun i _ => hx (mem_range_self i))⟩
  intro n
  obtain ⟨d,hd,hf⟩ := h (step n) (step_pos n)
  obtain ⟨m,hm⟩ := step_small hd
  exact ⟨m,fun i _ j _ e => hf _ (hx (mem_range_self i)) _ (hx (mem_range_self j)) (e.trans hm)⟩

lemma functional {s : Set ℕ} {x y : ℕ → ℂ} (hm : modulus s x y) :
    InjOn Prod.fst (closure ((fun i => (x i,y i)) '' s)) := by
  let L := (fun i => (x i,y i)) '' s
  intro a ha b hb e
  refine Prod.ext e ?_
  by_contra h
  obtain ⟨n,hn⟩ := step_small (dist_pos.mpr h)
  obtain ⟨m,k⟩ := hm n
  let W := {q : PlanePair × PlanePair | step m ≤ dist q.1.1 q.2.1} ∪
    {q : PlanePair × PlanePair | dist q.1.2 q.2.2 ≤ step n}
  have hc : IsClosed W := (isClosed_le continuous_const (by fun_prop)).union
    (isClosed_le (by fun_prop) continuous_const)
  have i : L ×ˢ L ⊆ W := by
    rintro ⟨_,_⟩ ⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩
    exact or_iff_not_imp_left.mpr (fun h' => (k i hi j hj (lt_of_not_ge h')).le)
  have hh : (a,b) ∈ W := closure_minimal i hc (by rw [closure_prod_eq]; exact ⟨ha,hb⟩)
  apply hn.not_ge
  exact hh.resolve_left (by change ¬ step m ≤ dist a.1 b.1; rw [e,dist_self]; exact (step_pos m).not_ge)

lemma code_inj {x y : ℕ → ℂ} (h : both x y) :
    InjOn Prod.fst (codeGraph x y) ∧ InjOn Prod.snd (codeGraph x y) := by
  have f := functional h.1
  have g := functional h.2
  rw [image_univ] at f g
  have k : MapsTo Prod.swap (codeGraph x y) (codeGraph y x) := by
    intro z hz
    have u := image_closure_subset_closure_image continuous_swap (mem_image_of_mem _ hz)
    rw [←range_comp] at u
    exact u
  exact ⟨f,fun _ ha _ hb e => Prod.swap_injective (g (k ha) (k hb) e)⟩

/-! ## The countable graph determines the entire map and its inverse -/

lemma bound_equiv {x : ℕ → ℂ} : boundedList x ↔ Bornology.IsBounded (range x) := by
  rw [isBounded_iff_subset_closedBall (0:ℂ)]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    rintro _ ⟨i,rfl⟩
    simpa [mem_closedBall] using h i
  · rintro ⟨r,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt r
    refine ⟨n,fun i => ?_⟩
    exact (show ‖x i‖ ≤ r by simpa [mem_closedBall] using h (mem_range_self i)).trans hn.le

lemma projected {a : ℕ → PlanePair} (h : IsCompact (closure (range a)))
    {p : PlanePair → ℂ} (hp : Continuous p) :
    p '' closure (range a) = closure (range (p ∘ a)) := by
  rw [range_comp]
  exact Subset.antisymm (image_closure_subset_closure_image hp)
    (closure_minimal (image_mono subset_closure) (h.image hp).isClosed)

lemma recover_map {x y : ℕ → ℂ} (hx : IsCompact (closure (range x))) (hy : boundedList y)
    (h : both x y) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closure (range x)) ∧ InjOn F (closure (range x)) ∧
      (∀ i, F (x i) = y i) ∧ F '' closure (range x) = closure (range y) ∧
      ∀ u v, (u,v) ∈ codeGraph x y ↔ u ∈ closure (range x) ∧ v = F u := by
  classical
  have ky : IsCompact (closure (range y)) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,(bound_equiv.mp hy).closure⟩
  have hk : IsCompact (codeGraph x y) := by
    apply (hx.prod ky).closure_of_subset
    rintro _ ⟨i,rfl⟩
    exact ⟨subset_closure (mem_range_self i),subset_closure (mem_range_self i)⟩
  have kx : Prod.fst '' codeGraph x y = closure (range x) := projected hk continuous_fst
  have k2 : Prod.snd '' codeGraph x y = closure (range y) := projected hk continuous_snd
  obtain ⟨hf,hs⟩ := code_inj h
  have ex (a : ℂ) (ha : a ∈ closure (range x)) : ∃! b, (a,b) ∈ codeGraph x y := by
    rw [←kx] at ha
    obtain ⟨⟨u,v⟩,he,rfl⟩ := ha
    exact ⟨v,he,fun _ hb => congrArg Prod.snd (hf hb he rfl)⟩
  let F := fun a => if ha : a ∈ closure (range x) then (ex a ha).choose else 0
  have l (a : ℂ) (ha : a ∈ closure (range x)) : (a,F a) ∈ codeGraph x y := by
    rw [show F a = (ex a ha).choose by exact dif_pos ha]
    exact (ex a ha).choose_spec.1
  have r (a b : ℂ) : (a,b) ∈ codeGraph x y ↔ a ∈ closure (range x) ∧ b = F a := by
    constructor
    · intro e
      have ha : a ∈ closure (range x) := kx ▸ mem_image_of_mem Prod.fst e
      exact ⟨ha,congrArg Prod.snd (hf e (l a ha) rfl)⟩
    · rintro ⟨ha,rfl⟩
      exact l a ha
  refine ⟨F,?_,fun a ha b hb e => congrArg Prod.fst (hs (l a ha) (l b hb) e),?_,?_,r⟩
  · rw [Metric.continuousOn_iff]
    intro a ha ε hε
    obtain ⟨n,hn⟩ := step_small hε
    obtain ⟨m,hm⟩ := uniform_on_compact hk hf n
    exact ⟨step m,step_pos m,fun b hb d => (hm _ (l b hb) _ (l a ha) d).trans hn⟩
  · intro i
    exact ((r _ _).mp (subset_closure (mem_range_self i))).2.symm
  · rw [←k2]
    ext b
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨_,l a ha,rfl⟩
    · rintro ⟨⟨u,v⟩,hu,rfl⟩
      exact ⟨u,((r _ _).mp hu).1,((r _ _).mp hu).2.symm⟩

/-! ## The boundary extension recovered in the outer universe -/

section

variable {z : ℕ → ℂ} {f : ℂ → ℂ}

lemma open_image (hd : DifferentiableOn ℂ f D) (hi : InjOn f D) :
    ∀ U ⊆ D, IsOpen U → IsOpen (f '' U) := by
  refine ((hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0:ℂ) (1:ℝ)).isPreconnected).resolve_left ?_
  rintro ⟨a,h⟩
  have h0 : (0:ℂ) ∈ D := by simp [D]
  have hx : (1/2:ℂ) ∈ D := by norm_num [D,mem_ball]
  have e := hi h0 hx ((h _ h0).trans (h _ hx).symm)
  norm_num at e

lemma closure_values (hz : range z ⊆ D) (hd : closure (range z) = C)
    (hc : ContinuousOn f D) : closure (range (f ∘ z)) = closure (f '' D) := by
  rw [range_comp]
  refine Subset.antisymm (closure_mono (image_mono hz)) (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨x,hx,rfl⟩
  exact ((hc x hx).mono hz).mem_closure_image (by rw [hd]; exact inside hx)

lemma recover_disk (hz : range z ⊆ D) (hd : closure (range z) = C)
    (hf : jordan f) (h : both z (f ∘ z)) :
    ∃ F, extension f F ∧ ∀ x y, (x,y) ∈ codeGraph z (f ∘ z) ↔ x ∈ C ∧ y = F x := by
  have b : boundedList (f ∘ z) := by
    apply bound_equiv.mpr
    rw [range_comp]
    exact hf.2.2.1.subset (image_mono hz)
  have k := recover_map (x:=z) (by rw [hd]; exact isCompact_closedBall _ _) b h
  rw [hd,closure_values hz hd hf.1.continuousOn] at k
  obtain ⟨F,hc,hi,_,he,hg⟩ := k
  have e : EqOn F f D := by
    intro x hx
    have c : ContinuousWithinAt (fun u => (u,f u)) (range z) x :=
      continuousWithinAt_id.prodMk ((hf.1.continuousOn x hx).mono hz)
    have l := c.mem_closure_image (by rw [hd]; exact inside hx)
    rw [←range_comp] at l
    exact ((hg x (f x)).mp l).2.symm
  refine ⟨F,⟨hc,hi,e,he,?_⟩,hg⟩
  rw [(open_image hf.1 hf.2.1 D Subset.rfl isOpen_ball).frontier_eq,
      show S = C \ D from closedBall_sdiff_ball.symm,hi.image_sdiff,
      inter_eq_self_of_subset_right inside,he,e.image_eq]

end

/-! ## Coding holomorphic functions by one sequence -/

lemma eval_diff (a : ℕ → ℂ) (ha : ∀ k, Summable (fun n => ‖a n‖*rad k^n)) :
    DifferentiableOn ℂ (values a) D := by
  intro x hx
  obtain ⟨k,hk⟩ := rad_big hx
  have l : x ∈ ball (0:ℂ) (rad k) := by simpa [mem_ball] using hk
  have c : DifferentiableOn ℂ (values a) (ball (0:ℂ) (rad k)) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (F:=fun n z => a n * z^n)
      (ha k) (fun _ => by fun_prop) isOpen_ball
    intro n z hz
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (show ‖z‖ < rad k by simpa [mem_ball] using hz).le n) (norm_nonneg _)
  exact (c.differentiableAt (isOpen_ball.mem_nhds l)).differentiableWithinAt

lemma encode {f : ℂ → ℂ} (h : DifferentiableOn ℂ f D) :
    ∃ a : ℕ → ℂ, (∀ k, Summable (fun n => ‖a n‖*rad k^n)) ∧ EqOn (values a) f D := by
  let a := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  have hh (x : ℂ) (hx : x ∈ D) : HasSum (fun n => a n*x^n) (f x) := by
    convert! Complex.hasSum_taylorSeries_on_ball h hx using 1
    ext n
    simp only [a,smul_eq_mul,sub_zero]
    ring
  refine ⟨a,fun k => ?_, fun _ hx => (hh _ hx).tsum_eq⟩
  have l : (rad k : ℂ) ∈ D := by
    simpa only [D,mem_ball,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg (rad_nonneg k)]
      using rad_lt k
  simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (rad_nonneg k)]
    using summable_norm_iff.mpr (hh _ l).summable

/-! ## Injectivity on the disk from bounded inner samples -/

section

variable {z : ℕ → ℂ} {f : ℂ → ℂ}

def inner (z : ℕ → ℂ) (k : ℕ) := {i | ‖z i‖ ≤ rad k}

lemma grid_dense (hd : closure (range z) = C) {k : ℕ} {x : ℂ}
    (h : ‖x‖ < rad k) : x ∈ closure (z '' inner z k) := by
  have hx : x ∈ ball (0:ℂ) (rad k) := by simpa [mem_ball] using h
  have l : x ∈ closure (ball (0:ℂ) (rad k) ∩ range z) :=
    isOpen_ball.inter_closure ⟨hx,by rw [hd]; exact inside (portion k (ball_subset_closedBall hx))⟩
  refine closure_mono ?_ l
  rintro _ ⟨a,⟨i,rfl⟩⟩
  exact ⟨i,(show ‖z i‖ < rad k by simpa [mem_ball] using a).le,rfl⟩

lemma lift_inner {E : Type} [TopologicalSpace E] {g : ℂ → E} (hg : ContinuousOn g D)
    (hz : range z ⊆ D) (hd : closure (range z) = C) {k : ℕ} {x : ℂ}
    (h : ‖x‖ < rad k) : g x ∈ closure ((g ∘ z) '' inner z k) := by
  have hD := portion k (a:=x) (by simpa [mem_closedBall] using h.le)
  rw [image_comp]
  exact ((hg x hD).mono ((image_subset_range _ _).trans hz)).mem_closure_image (grid_dense hd h)

lemma local_inj (hc : ContinuousOn f D) (hz : range z ⊆ D) (hd : closure (range z) = C)
    (hi : ∀ k, modulus (inner z k) (f ∘ z) z) : InjOn f D := by
  intro x hx y hy e
  obtain ⟨m,hm⟩ := rad_big hx
  obtain ⟨n,hn⟩ := rad_big hy
  have k := hc.prodMk (continuousOn_id (s:=D))
  have a := lift_inner k hz hd (hm.trans_le (rad_mono (le_max_left m n)))
  have b := lift_inner k hz hd (hn.trans_le (rad_mono (le_max_right m n)))
  exact congrArg Prod.snd (functional (hi (max m n)) a b e)

end

/-! ## Recover the entire frontier from the tests -/

section

variable {z v : ℕ → ℂ} {f : ℂ → ℂ}

lemma boundary_eq (hc : ContinuousOn f D) (ho : IsOpen (f '' D))
    (hz : range z ⊆ D) (hd : closure (range z) = C)
    (h : tests z (f ∘ z) v) : closure (range v) = frontier (f '' D) := by
  rw [ho.frontier_eq,←closure_values hz hd hc]
  obtain ⟨_,_,hs,he,ht⟩ := h
  apply Subset.antisymm
  · have e : range v ⊆ closure (range (f ∘ z)) := by
      rintro _ ⟨j,rfl⟩
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n,hn⟩ := step_small hε
      obtain ⟨i,hi⟩ := he j n
      exact ⟨_,mem_range_self i,hi.trans hn⟩
    intro y hy
    refine ⟨closure_minimal e isClosed_closure hy,?_⟩
    rintro ⟨x,hx,rfl⟩
    obtain ⟨k,hk⟩ := rad_big hx
    obtain ⟨n,hn⟩ := hs k
    have disj : (f ∘ z '' inner z k) ×ˢ range v ⊆
        {q : PlanePair | step n ≤ dist q.1 q.2} := by
      rintro ⟨_,_⟩ ⟨⟨i,hi,rfl⟩,⟨j,rfl⟩⟩
      exact hn i hi j
    have u := closure_minimal disj (isClosed_le continuous_const (by fun_prop))
    rw [closure_prod_eq] at u
    have b : step n ≤ dist (f x) (f x) := u (show (f x,f x) ∈ _ from ⟨lift_inner hc hz hd hk,hy⟩)
    rw [dist_self] at b
    exact (step_pos n).not_ge b
  · rintro y ⟨hy,hny⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := step_small (half_pos hε)
    obtain ⟨k,hk⟩ := ht n
    have closed := ((isCompact_closedBall (0:ℂ) (rad k)).image_of_continuousOn
      (hc.mono (portion k))).isClosed
    have hnot : y ∈ (f '' closedBall (0:ℂ) (rad k))ᶜ :=
      fun ey => hny (image_mono (portion k) ey)
    obtain ⟨_,⟨hb,hb'⟩,⟨i,rfl⟩⟩ := mem_closure_iff_nhds.mp hy _
      (inter_mem (ball_mem_nhds y (half_pos hε)) (closed.isOpen_compl.mem_nhds hnot))
    have hr : rad k < ‖z i‖ := by
      by_contra! a
      exact hb' (mem_image_of_mem f (by simpa [mem_closedBall] using a))
    obtain ⟨j,hj⟩ := hk i hr
    refine ⟨_,mem_range_self j,?_⟩
    exact (dist_triangle _ ((f ∘ z) i) _).trans_lt
      ((add_lt_add (mem_ball'.mp hb) (hj.trans hn)).trans_eq (add_halves ε))

end

/-! ## Uniform escape to the boundary -/

lemma gap {K L : Set ℂ} (hk : IsCompact K) (hl : IsCompact L) (sep : ∀ x ∈ K, x ∉ L) :
    ∃ n, ∀ u ∈ K, ∀ v ∈ L, step n ≤ dist u v := by
  let M := (fun p : PlanePair => dist p.1 p.2) '' (K ×ˢ L)
  have hh : IsClosed M := ((hk.prod hl).image (by fun_prop)).isClosed
  have e : (0:ℝ) ∈ Mᶜ := by
    rintro ⟨⟨u,v⟩,⟨hu,hv⟩,h⟩
    have a : u = v := dist_eq_zero.mp h
    exact sep u hu (a.symm ▸ hv)
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (hh.isOpen_compl.mem_nhds e)
  obtain ⟨n,hn⟩ := step_small hε
  refine ⟨n,fun u hu v hv => ?_⟩
  by_contra! he
  exact h (show dist u v ∈ ball (0:ℝ) ε by simpa [mem_ball,Real.norm_eq_abs] using he.trans hn)
    ⟨(u,v),⟨hu,hv⟩,rfl⟩

lemma tail_mod {f : ℂ → ℂ} {v : ℕ → ℂ} (hf : jordan f)
    (he : closure (range v) = frontier (f '' D)) (n : ℕ) :
    ∃ k, ∀ x ∈ D, rad k < ‖x‖ → ∃ j, dist (f x) (v j) < step n := by
  let A := ⋃ j, ball (v j) (step n)
  let W := fun k => f '' ball (0:ℂ) (rad k) ∪ A
  have i (k : ℕ) : ball (0:ℂ) (rad k) ⊆ D := ball_subset_closedBall.trans (portion k)
  have o := open_image hf.1 hf.2.1
  have cov : closure (f '' D) ⊆ ⋃ k, W k := by
    intro x hx
    rw [mem_iUnion]
    by_cases h : x ∈ f '' D
    · obtain ⟨z,hz,rfl⟩ := h
      obtain ⟨k,hk⟩ := rad_big hz
      exact ⟨k,Or.inl (mem_image_of_mem f (by simpa [mem_ball] using hk))⟩
    have e : x ∈ closure (range v) := by rw [he,(o D Subset.rfl isOpen_ball).frontier_eq]; exact ⟨hx,h⟩
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := Metric.mem_closure_iff.mp e (step n) (step_pos n)
    exact ⟨0,Or.inr (mem_iUnion.mpr ⟨j,hj⟩)⟩
  have ho (k) : IsOpen (W k) := (o _ (i k) isOpen_ball).union (isOpen_iUnion (fun _ => isOpen_ball))
  have hm : Monotone W := fun k l h => union_subset_union (image_mono
    (ball_subset_ball (rad_mono h))) Subset.rfl
  have hc : IsCompact (closure (f '' D)) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hf.2.2.1.closure⟩
  obtain ⟨k,hk⟩ := hc.elim_directed_cover W ho cov hm.directed_le
  refine ⟨k,fun x hx h => ?_⟩
  rcases hk (subset_closure (mem_image_of_mem f hx)) with ⟨y,hy,e⟩|hA
  · have e' := hf.2.1 (i k hy) hx e
    subst y
    exact (h.asymm (by simpa [mem_ball] using hy)).elim
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hA
    exact ⟨j,hj⟩

/-! ## Every Jordan map gives data passing the tests -/

section

variable {f : ℂ → ℂ} {z p v : ℕ → ℂ}

lemma to_tests (hf : jordan f) (hz : range z ⊆ D) (hd : closure (range z) = C)
    (he : closure (range v) = frontier (f '' D)) : tests z (f ∘ z) v := by
  have h := hf.1.continuousOn
  have ho := open_image hf.1 hf.2.1 D Subset.rfl isOpen_ball
  have hv : range v ⊆ closure (f '' D) :=
    subset_closure.trans (he.symm ▸ frontier_subset_closure)
  have ky : IsCompact (closure (range v)) := by
    rw [he]
    exact (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hf.2.2.1.closure⟩
      : IsCompact (closure (f '' D))).of_isClosed_subset isClosed_frontier frontier_subset_closure
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply bound_equiv.mpr
    rw [range_comp]
    exact hf.2.2.1.subset (image_mono hz)
  · intro k
    exact inverse_samples (isCompact_closedBall _ _) (h.mono (portion k))
      (hf.2.1.mono (portion k)) (by intro i hi; simpa [mem_closedBall] using (show ‖z i‖ ≤ rad k from hi))
  · intro k
    have hs : ∀ y ∈ f '' closedBall 0 (rad k), y ∉ closure (range v) := by
      intro y hy e
      rw [he,ho.frontier_eq] at e
      exact e.2 (image_mono (portion k) hy)
    obtain ⟨n,hn⟩ := gap ((isCompact_closedBall _ _).image_of_continuousOn (h.mono (portion k))) ky hs
    refine ⟨n,fun i hi j => ?_⟩
    exact hn _ (mem_image_of_mem f (by simpa [mem_closedBall] using hi)) _
      (subset_closure (mem_range_self j))
  · intro j n
    have h' := hv (mem_range_self j)
    rw [←closure_values hz hd h] at h'
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp h' _ (step_pos n)
    exact ⟨i,hi⟩
  · intro n
    obtain ⟨k,hk⟩ := tail_mod hf he n
    exact ⟨k,fun i => hk _ (hz (mem_range_self i))⟩

lemma curve_samples (hf : jordan f) (hp : closure (range p) = S) :
    ∃ v, boundedList v ∧ both p v ∧ closure (range v) = frontier (f '' D) := by
  obtain ⟨g,hc,hi,he⟩ := hf.2.2.2
  have hs : range p ⊆ S := hp ▸ subset_closure
  have k := isCompact_sphere (0:ℂ) 1
  have m := k.image_of_continuousOn hc
  refine ⟨g ∘ p,?_,both_samples k hc hi hs,?_⟩
  · apply bound_equiv.mpr
    rw [range_comp]
    exact m.isBounded.subset (image_mono hs)
  · rw [range_comp,←he]
    refine Subset.antisymm (closure_minimal (image_mono hs) m.isClosed) ?_
    simpa only [hp] using (hc.mono hp.subset).image_closure

end

/-! ## The arithmetic reduction, in both directions -/

lemma equivalence {z p : ℕ → ℂ} (hz : range z ⊆ D) (hd : closure (range z) = C)
    (hp : closure (range p) = S) : caratheodory ↔ arithmeticTest z p := by
  constructor
  · intro cmt a v ha hv hpair h
    let f := values a
    have hf : DifferentiableOn ℂ f D := eval_diff a ha
    have hi := local_inj hf.continuousOn hz hd h.2.1
    have he := boundary_eq hf.continuousOn (open_image hf hi D Subset.rfl isOpen_ball) hz hd h
    have k := recover_map (x:=p) (by rw [hp]; exact isCompact_sphere _ _) hv hpair
    rw [hp,he] at k
    obtain ⟨g,hg,gi,_,eg,_⟩ := k
    have bh := (bound_equiv.mp h.1).closure
    rw [closure_values hz hd hf.continuousOn] at bh
    obtain ⟨F,hc,hj,eq,_,_⟩ := cmt f ⟨hf,hi,bh.subset subset_closure,g,hg,gi,eg⟩
    have e : F ∘ z = values a ∘ z := funext fun i => eq (hz (mem_range_self i))
    rw [←e]
    exact both_samples (isCompact_closedBall _ _) hc hj (hz.trans inside)
  · intro h f hf
    obtain ⟨a,ha,e⟩ := encode hf.1
    obtain ⟨v,hv,hp',he⟩ := curve_samples hf hp
    have hh := h a v ha hv hp'
    have ev : values a ∘ z = f ∘ z := funext fun i => e (hz (mem_range_self i))
    rw [ev] at hh
    obtain ⟨F,hF,_⟩ := recover_disk hz hd hf (hh (to_tests hf hz hd he))
    exact ⟨F,hF⟩

end

end OMA.S_mo_299898

open OMA.S_mo_299898

theorem OMA.solution : type_of% @OMA.S_mo_299898.main := by
  refine ⟨book_result,?_⟩
  intro z p hz hd hp
  exact ⟨equivalence hz hd hp,fun _ hf h => recover_disk hz hd hf h⟩
