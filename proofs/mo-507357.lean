import OMAStatements.S_mo_507357

/-!
# Extending the Fremlin–Talagrand Gaussian to the weak Borel sets

Problem: MathOverflow 507357.
Background: D. H. Fremlin and M. Talagrand, A Gaussian Measure on l∞,
Annals of Probability 8 (1980), DOI 10.1214/aop/1176994583.
Related decomposition: proposed OMA reduction PR 221968 (coordinate
series, Gaussian limits and the extension problem). All three parts are
proved here from Mathlib, without assuming the extension.

We enlarge the null ideal of the coordinate product in two stages. For each
individual singular test we kill positive tail mass, then make each tail
open set not already small conull. The substantive point is faithfulness:
no coordinate Borel set of positive measure becomes negligible.

The proof glues a tree of proposals. A column has one global owner. On a
branch using that owner, calibrate its absolute Gaussian tail by a finite
mixture CDF; otherwise use a spare value in the remaining CDF interval.
This preserves the exact product law along each branch. A closed set of
arrays with many successful branches permits nonmeasurable requirements
to be imposed afterwards, by finite-change saturation and compact fusion.
Disjoint descendant buckets control every remaining test by finite bounds.

Only countable additivity on the weak Borel sets is claimed. No weak
regularity or extension to norm Borel sets is required.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal
namespace TailGauss

abbrev Seq := ℕ → ℝ
def high (x : Seq) (d : ℝ) : Set ℕ := {n | d < |x n|}
def D : Set Seq := {x | ∀ᶠ n in atTop, |x n| ≤ 2}
def light {ι : Type} [Fintype ι] (A : ι → Set ℕ) (k : ℕ) : Prop :=
  ∀ᶠ n in atTop, Set.ncard {i | n ∈ A i} ≤ k

/- A test bounds the total mass of every finite family by its eventual
overlap multiplicity. In particular finite sets carry no mass. This is
stable under ultrafilter limits; countable additivity is never needed. -/
structure Test where
  val : Set ℕ → ℝ
  pos : ∀ s, 0 ≤ val s
  mono : Monotone val
  add : ∀ s t, val (s ∪ t) ≤ val s + val t
  lim : ∀ {ι : Type} [Fintype ι] (A : ι → Set ℕ) (k : ℕ), light A k → ∑ i, val (A i) ≤ k

instance : CoeFun Test (fun _ => Set ℕ → ℝ) := ⟨Test.val⟩

def van (ν : Test) (x : Seq) : Prop := ∀ d : ℝ, 0 < d → ν (high x d) = 0

def Near (ν : Test) (r : ℝ) (x y : Seq) : Prop := ν (high (y - x) r) < r

def TailOpen (U : Set Seq) : Prop :=
  ∀ x ∈ U, ∃ (ν : Test) (r : ℝ), 0 < r ∧ ∀ y ∈ D, Near ν r x y → y ∈ U

instance : Inhabited Test := ⟨
    { val := fun _ => 0
      pos := fun _ => le_rfl
      mono := fun _ _ _ => le_rfl
      add := by simp
      lim := by intro ι _ A k _; simp }⟩

theorem Test.le_one (ν : Test) (s : Set ℕ) : ν s ≤ 1 := by
  have h := ν.lim (fun _ : Unit => s) 1 (by
    filter_upwards with n
    exact (Set.ncard_le_card _).trans (by simp))
  simpa using h

theorem Test.null (ν : Test) {s : Set ℕ} (h : ∀ᶠ i in atTop, i ∉ s) :
    ν s = 0 := by
  have e := ν.lim (fun _ : Unit => s) 0 (by
    filter_upwards [h] with n hn
    simp [hn])
  exact le_antisymm (by simpa using e) (ν.pos _)

theorem Test.union_zero (ν : Test) {s t : Set ℕ} (hs : ν s = 0) (ht : ν t = 0) :
    ν (s ∪ t) = 0 := by
  exact le_antisymm ((ν.add _ _).trans (by simp [hs, ht])) (ν.pos _)

theorem high_sub {x y : Seq} {d : ℝ} :
    high (x - y) (2 * d) ⊆ high x d ∪ high y d := by
  intro n hn
  change 2*d < |x n - y n| at hn
  change d < |x n| ∨ d < |y n|
  by_contra! h'
  linarith [abs_sub (x n) (y n)]

theorem Test.change (ν : Test) {x y : Seq} (h : x =ᶠ[atTop] y)
    (hx : van ν x) : van ν y := by
  intro d hd
  refine le_antisymm ((ν.mono (show high y d ⊆ high x d ∪ {n | x n ≠ y n} from ?_)).trans
    (le_of_eq (ν.union_zero (hx d hd) (ν.null ?_)))) (ν.pos _)
  · intro n hn
    by_cases he : x n = y n
    · exact Or.inl (show d < |x n| by rw [he]; exact hn)
    · exact Or.inr he
  · filter_upwards [h] with n he
    exact not_not.mpr he

theorem near_triangle {x y : Seq} {r d : ℝ} (ν : Test)
    (h : ν (high (y - x) d) < d) (hd : d < r) :
    ∃ e : ℝ, 0 < e ∧ ∀ z : Seq, Near ν e y z → ∃ f < r, Near ν f x z := by
  let e := (r - d) / 2
  have he : 0 < e := by unfold e; linarith
  refine ⟨e, he, fun z hz => ⟨d+e, by unfold e; linarith, ?_⟩⟩
  have sub : high (z-x) (d+e) ⊆ high (y-x) d ∪ high (z-y) e := by
    intro n hn
    change d + e < |z n - x n| at hn
    change d < |y n-x n| ∨ e < |z n-y n|
    by_contra! hh
    linarith [abs_sub_le (z n) (y n) (x n)]
  exact ((ν.mono sub).trans (ν.add _ _)).trans_lt (add_lt_add h hz)

/-! Countably generated enlargements of the null ideal, in dual filter form. -/
def adjoin {ι : Type} (l : Filter Seq) (S : ι → Set Seq) : Filter Seq :=
  l ⊓ countableGenerate (Set.range S)

instance {ι : Type} (l : Filter Seq) [CountableInterFilter l] (S : ι → Set Seq) :
    CountableInterFilter (adjoin l S) := by unfold adjoin; infer_instance

theorem adjoin_le {ι : Type} {l : Filter Seq} {S : ι → Set Seq} : adjoin l S ≤ l :=
  inf_le_left

theorem adjoin_mem {ι : Type} (l : Filter Seq) (S : ι → Set Seq) (i : ι) :
    S i ∈ adjoin l S := by
  exact (show adjoin l S ≤ countableGenerate (Set.range S) from inf_le_right)
    (mem_countableGenerate_iff.mpr ⟨{S i}, singleton_subset_iff.mpr ⟨i,rfl⟩,
      countable_singleton _, by simp⟩)

theorem adjoin_out {ι : Type} [Nonempty ι] {l : Filter Seq} {S : ι → Set Seq}
    {p : Seq → Prop} (h : ∀ᶠ x in adjoin l S, p x) :
    ∃ u : ℕ → ι, ∀ᶠ x in l, (∀ i, x ∈ S (u i)) → p x := by
  obtain ⟨A,hA,B,hB,he⟩ := mem_inf_iff.mp h
  obtain ⟨T, hT, hcnt, hsub⟩ := mem_countableGenerate_iff.mp hB
  let i : ι := Classical.arbitrary ι
  obtain ⟨f,hf⟩ := (hcnt.insert (S i)).exists_eq_range (insert_nonempty _ _)
  have hf' : ∀ n, ∃ u, S u = f n := by
    intro n
    have ht : f n ∈ insert (S i) T := hf.symm ▸ mem_range_self n
    exact (insert_subset_iff.mpr ⟨mem_range_self _,hT⟩ : insert (S i) T ⊆ range S) ht
  choose u hu using hf'
  refine ⟨u, ?_⟩
  filter_upwards [hA] with x hx hx'
  have hb : x ∈ B := by
    apply hsub
    apply mem_sInter.mpr
    intro a ha
    obtain ⟨n,rfl⟩ := show a ∈ range f by rw [← hf]; exact mem_insert_of_mem _ ha
    rw [← hu]
    exact hx' n
  exact (he.symm ▸ (show x ∈ A ∩ B from ⟨hx,hb⟩) : x ∈ {y | p y})

abbrev SmallLaw (γ : Measure Seq) : Filter Seq :=
  adjoin (ae γ) (fun ν : Test => {x | van ν x})

abbrev BigOpen (γ : Measure Seq) :=
  {U : Set Seq // TailOpen U ∧ ∃ᶠ x in SmallLaw γ, x ∈ U}

abbrev Law (γ : Measure Seq) : Filter Seq :=
  adjoin (SmallLaw γ) (fun U : BigOpen γ => U.val)

theorem ae_law {γ : Measure Seq} : Law γ ≤ ae γ :=
  adjoin_le.trans adjoin_le

theorem test_ae {γ : Measure Seq} (ν : Test) : ∀ᶠ x in Law γ, van ν x :=
  adjoin_le (adjoin_mem (ae γ) (fun ρ : Test => {x | van ρ x}) ν)

theorem open_zero_one {γ : Measure Seq} {U : Set Seq} (h : TailOpen U) :
    (∀ᶠ x in Law γ, x ∈ U) ∨ (∀ᶠ x in Law γ, x ∉ U) := by
  by_cases hu : ∃ᶠ x in SmallLaw γ, x ∈ U
  · exact Or.inl (adjoin_mem (SmallLaw γ) (fun W : BigOpen γ => W.val) ⟨U,h,hu⟩)
  · exact Or.inr ((not_frequently.mp hu).filter_mono adjoin_le)

def Represent (l : Filter Seq) (s : Set Seq) : Prop :=
  ∃ t : Set Seq, MeasurableSet t ∧ ∀ᶠ x in l, x ∈ s ↔ x ∈ t

variable {l : Filter Seq} {s t : Set Seq}

theorem represent_measurable (h : MeasurableSet s) : Represent l s :=
  ⟨s,h,Eventually.of_forall fun _ => Iff.rfl⟩

theorem Represent.congr (h : Represent l s) (hst : ∀ᶠ x in l, x ∈ t ↔ x ∈ s) :
    Represent l t := by
  obtain ⟨u,hu,h'⟩ := h
  exact ⟨u,hu,(hst.and h').mono fun _ h => h.1.trans h.2⟩

theorem Represent.inter (h : Represent l s) (ht : Represent l t) :
    Represent l (s ∩ t) := by
  obtain ⟨u,hu,h'⟩ := h
  obtain ⟨v,hv,hv'⟩ := ht
  exact ⟨_,hu.inter hv,(h'.and hv').mono fun _ h => and_congr h.1 h.2⟩

theorem Represent.compl (h : Represent l s) : Represent l sᶜ := by
  obtain ⟨u,hu,h'⟩ := h
  exact ⟨_,hu.compl,h'.mono fun _ h => not_congr h⟩

theorem represent_iUnion {ι : Type} [Countable ι] [CountableInterFilter l]
    {u : ι → Set Seq} (h : ∀ i, Represent l (u i)) : Represent l (⋃ i, u i) := by
  choose v hv he using h
  refine ⟨_,MeasurableSet.iUnion hv, ?_⟩
  filter_upwards [eventually_countable_forall.mpr he] with x hx
  exact mem_iUnion.trans ((exists_congr hx).trans mem_iUnion.symm)

theorem represent_open {γ : Measure Seq} {U : Set Seq} (h : TailOpen U) :
    Represent (Law γ) U := by
  rcases open_zero_one (γ := γ) h with he|he
  · exact ⟨univ,MeasurableSet.univ,he.mono fun _ h' => iff_of_true h' trivial⟩
  · exact ⟨∅,MeasurableSet.empty,he.mono fun _ h' => iff_of_false h' (notMem_empty _)⟩

/- Faithfulness is stronger than properness. It makes the coordinate
Borel representative unique modulo the original product null sets. -/
def Faithful (l : Filter Seq) (γ : Measure Seq) : Prop :=
  ∀ s : Set Seq, MeasurableSet s → (∀ᶠ x in l, x ∉ s) → γ s = 0

theorem Faithful.congr {γ : Measure Seq} (hf : Faithful l γ)
    (h : MeasurableSet s) (ht : MeasurableSet t)
    (hst : ∀ᶠ x in l, x ∈ s ↔ x ∈ t) : γ s = γ t := by
  have h₁ : γ (s \ t) = 0 := hf _ (h.diff ht) (hst.mono fun _ hh hs => hs.2 (hh.mp hs.1))
  have h₂ : γ (t \ s) = 0 := hf _ (ht.diff h) (hst.mono fun _ hh hs => hs.2 (hh.mpr hs.1))
  exact measure_congr (ae_eq_set.mpr ⟨h₁,h₂⟩)

theorem extend [CountableInterFilter l] {γ : Measure Seq} [IsProbabilityMeasure γ]
    (hf : Faithful l γ) {X : Type} [MeasurableSpace X] (f : Seq → X)
    (hr : ∀ s : Set X, MeasurableSet s → Represent l (f ⁻¹' s)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ (s : Set X), MeasurableSet s → ∀ t : Set Seq, MeasurableSet t →
        (∀ᶠ x in l, f x ∈ s ↔ x ∈ t) → μ s = γ t := by
  choose b hb hc using hr
  let m (s : Set X) (h : MeasurableSet s) := γ (b s h)
  have same (s : Set X) (h : MeasurableSet s) (t : Set Seq) (ht : MeasurableSet t)
      (he : ∀ᶠ x in l, f x ∈ s ↔ x ∈ t) : m s h = γ t :=
    hf.congr (hb s h) ht (((hc s h).and he).mono fun _ H => H.1.symm.trans H.2)
  have mz : m ∅ MeasurableSet.empty = 0 :=
    (same ∅ MeasurableSet.empty ∅ MeasurableSet.empty
      (Eventually.of_forall fun _ => Iff.rfl)).trans (measure_empty)
  have mu {u : ℕ → Set X} (hu : ∀ i, MeasurableSet (u i))
      (hd : Pairwise (Function.onFun Disjoint u)) :
      m (⋃ i, u i) (.iUnion hu) = ∑' i, m (u i) (hu i) := by
    let v i := b (u i) (hu i)
    have hvm (i) : MeasurableSet (v i) := hb _ _
    have hve (i) : ∀ᶠ x in l, f x ∈ u i ↔ x ∈ v i := hc _ _
    have hvd : Pairwise (Function.onFun (AEDisjoint γ) v) := by
      intro i j hij
      apply hf _ ((hvm i).inter (hvm j))
      filter_upwards [hve i,hve j] with x hi hj hx
      exact Set.disjoint_left.mp (hd hij) (hi.mpr hx.1) (hj.mpr hx.2)
    refine (same _ _ (⋃ i, v i) (.iUnion hvm) ?_).trans
      (measure_iUnion₀ hvd fun i => (hvm i).nullMeasurableSet)
    filter_upwards [eventually_countable_forall.mpr hve] with x hx
    exact mem_iUnion.trans ((exists_congr hx).trans mem_iUnion.symm)
  refine ⟨Measure.ofMeasurable m mz @mu, ⟨?_⟩, ?_⟩
  · rw [Measure.ofMeasurable_apply _ .univ]
    exact (same _ _ univ .univ (Eventually.of_forall fun _ => Iff.rfl)).trans
      (measure_univ)
  · intro s hs t ht he
    rw [Measure.ofMeasurable_apply _ hs]
    exact same _ _ _ ht he

/-- The local rectangle property on eventually bounded sequences. -/
def Box (m : ℕ) : Set Seq := {x | ∀ n, |x n| ≤ m}

def Rect (A : Set Seq) : Prop :=
  ∀ x ∈ A, x ∈ D → ∃ (G : Set Seq) (m : ℕ) (ν : Test) (r : ℝ),
    IsOpen G ∧ x ∈ G ∩ Box m ∧ 0 < r ∧
      ∀ y ∈ D, y ∈ G ∩ Box m → Near ν r x y → y ∈ A

def localPart (A B : Set Seq) : Set Seq :=
  {x | ∃ (ν : Test) (r : ℝ), 0 < r ∧
    ∀ y ∈ D, y ∈ B → Near ν r x y → y ∈ A}

theorem localPart_open (A B : Set Seq) : TailOpen (localPart A B) := by
  rintro x ⟨ν,r,hr,h⟩
  refine ⟨ν, r / 3, by positivity, fun y _ hy => ⟨ν,r/3,by positivity,?_⟩⟩
  intro z hz hB hz'
  apply h _ hz hB
  have sub : high (z - x) r ⊆ high (y - x) (r/3) ∪ high (z-y) (r/3) := by
    intro n hn
    change r < |z n - x n| at hn
    change r/3 < |y n - x n| ∨ r/3 < |z n - y n|
    by_contra! hh
    linarith [abs_sub_le (z n) (y n) (x n)]
  exact ((ν.mono sub).trans (ν.add _ _)).trans_lt
    ((add_lt_add hy hz').trans (by linarith))

theorem box_meas (m : ℕ) : MeasurableSet (Box m) := by
  rw [show Box m = ⋂ n : ℕ, {x : Seq | |x n| ≤ m} by ext x; simp [Box]]
  exact .iInter fun n => measurableSet_le (measurable_pi_apply n |>.abs) measurable_const

theorem rect_represent {γ : Measure Seq} (hD : ∀ᵐ x ∂γ, x ∈ D)
    {A : Set Seq} (h : Rect A) : Represent (Law γ) A := by
  let T := TopologicalSpace.countableBasis Seq
  have hT := TopologicalSpace.isBasis_countableBasis Seq
  let F (p : T × ℕ) : Set Seq := p.1.val ∩ Box p.2
  let U (p : T × ℕ) := F p ∩ localPart A (F p)
  have rep (p : T × ℕ) : Represent (Law γ) (U p) :=
    (represent_measurable ((hT.isOpen p.1.property).measurableSet.inter (box_meas p.2))).inter
      (represent_open (localPart_open _ _))
  apply (represent_iUnion rep).congr
  filter_upwards [hD.filter_mono ae_law] with x hx
  rw [mem_iUnion]
  constructor
  · intro hA
    obtain ⟨G,m,ν,r,hG,⟨hxG,hxm⟩,hr,h'⟩ := h _ hA hx
    obtain ⟨g,hg,hxg,hsub⟩ := hT.exists_subset_of_mem_open hxG hG
    refine ⟨(⟨g,hg⟩,m),⟨hxg,hxm⟩,ν,r,hr,fun y hy hfy => ?_⟩
    exact h' y hy ⟨hsub hfy.1,hfy.2⟩
  · rintro ⟨p,hp,ν,r,hr,h'⟩
    apply h' x hx hp
    have h0 : ν (high (x-x) r) = 0 := ν.null (by
      filter_upwards with n
      simp [high, not_lt, hr.le])
    exact h0.trans_lt hr

def mid (ν τ : Test) : Test where
  val s := (ν s + τ s)/2
  pos s := div_nonneg (add_nonneg (ν.pos _) (τ.pos _)) (by norm_num)
  mono := fun s t h => by dsimp; gcongr; exact ν.mono h; exact τ.mono h
  add s t := by linarith [ν.add s t,τ.add s t]
  lim := by
    intro ι _ A k h
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith [ν.lim A k h,τ.lim A k h]

theorem near_mid {ν τ : Test} {x y : Seq} {r u : ℝ}
    (h : Near (mid ν τ) (min r u / 2) x y) (hr : 0 < r) (hu : 0 < u) :
    Near ν r x y ∧ Near τ u x y := by
  let d := min r u / 2
  have hr' : d ≤ r := by unfold d; linarith [min_le_left r u]
  have hu' : d ≤ u := by unfold d; linarith [min_le_right r u]
  have hh : (ν (high (y-x) d) + τ (high (y-x) d))/2 < d := h
  constructor
  · exact (ν.mono (show high (y-x) r ⊆ high (y-x) d from fun _ e => hr'.trans_lt e)).trans_lt
      (by unfold d at *; linarith [τ.pos (high (y-x) (min r u / 2)), min_le_left r u])
  · exact (τ.mono (show high (y-x) u ⊆ high (y-x) d from fun _ e => hu'.trans_lt e)).trans_lt
      (by unfold d at *; linarith [ν.pos (high (y-x) (min r u / 2)), min_le_right r u])

theorem Rect.inter {A B : Set Seq} (ha : Rect A) (hb : Rect B) : Rect (A ∩ B) := by
  rintro x ⟨hx,hx'⟩ hD
  obtain ⟨G,m,ν,r,hG,⟨hxG,hxm⟩,hr,h⟩ := ha x hx hD
  obtain ⟨H,n,τ,u,hH,⟨hxH,hxn⟩,hu,h'⟩ := hb x hx' hD
  refine ⟨G ∩ H, min m n, mid ν τ, min r u/2, hG.inter hH, ⟨⟨hxG,hxH⟩,?_⟩,
    by positivity, ?_⟩
  · intro i
    rw [Nat.cast_min]
    exact le_min (hxm i) (hxn i)
  · rintro y hDy ⟨⟨hyG,hyH⟩,hym⟩ hy
    have hs := near_mid hy hr hu
    exact ⟨h y hDy ⟨hyG,fun i => (hym i).trans (by gcongr; exact min_le_left _ _)⟩ hs.1,
      h' y hDy ⟨hyH,fun i => (hym i).trans (by gcongr; exact min_le_right _ _)⟩ hs.2⟩

theorem bounded_D {x : Seq} (hx : x ∈ D) : ∃ m : ℕ, x ∈ Box m := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 hx
  obtain ⟨m,hm⟩ := exists_nat_gt (2 + ∑ i ∈ Finset.range n, |x i|)
  refine ⟨m, fun i => ?_⟩
  by_cases hi : n ≤ i
  · exact (hn i hi).trans (by linarith [show 0 ≤ ∑ j ∈ Finset.range n, |x j| by positivity])
  · exact (Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg (x j))
      (Finset.mem_range.mpr (lt_of_not_ge hi))).trans (by linarith)

theorem rect_univ : Rect univ := by
  intro x _ hx
  obtain ⟨m,hm⟩ := bounded_D hx
  exact ⟨univ,m,default,1,isOpen_univ,⟨trivial,hm⟩,one_pos,fun _ _ _ _ => trivial⟩

theorem rect_iInter {ι : Type} [Finite ι] {u : ι → Set Seq} (h : ∀ i, Rect (u i)) :
    Rect (⋂ i, u i) := by
  classical
  have aux (s : Finset ι) : Rect (⋂ i ∈ s, u i) := by
    induction s using Finset.induction_on with
    | empty => simpa using rect_univ
    | insert i s _ ih => simpa only [Finset.set_biInter_insert] using (h i).inter ih
  let _ := Fintype.ofFinite ι
  simpa using aux Finset.univ

/-! Every linear functional is a coordinate series plus a singular part. -/
abbrev E := lp (fun _ : ℕ => ℝ) ⊤
abbrev W := WeakSpace ℝ E
abbrev Dual := E →L[ℝ] ℝ
abbrev coord (n : ℕ) : Dual := lp.evalCLM ℝ (fun _ : ℕ => ℝ) ⊤ n
abbrev cell (n : ℕ) : E := lp.single ⊤ n 1
abbrev coeff (f : Dual) (n : ℕ) := f (cell n)

def pack (x : Seq) : E := by
  classical
  exact if h : Memℓp x ⊤ then ⟨x,h⟩ else 0

theorem pack_eq {x : Seq} {C : ℝ} (h : ∀ i, |x i| ≤ C) : (pack x : Seq) = x := by
  have he : Memℓp x ⊤ := memℓp_infty_iff.mpr ⟨C, by
    rintro _ ⟨i,rfl⟩
    simpa only [Real.norm_eq_abs] using h i⟩
  rw [pack, dif_pos he]

theorem pack_D {x : Seq} (h : x ∈ D) : (pack x : Seq) = x := by
  obtain ⟨m,hm⟩ := bounded_D h
  exact pack_eq (C := m) hm

theorem coord_norm (x : E) (n : ℕ) : |x n| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x n

theorem coeff_summable (f : Dual) : Summable fun i => |coeff f i| := by
  classical
  apply summable_of_sum_le (c := ‖f‖) (fun _ => abs_nonneg _)
  intro s
  let a (n : ℕ) : ℝ := if 0 ≤ coeff f n then 1 else -1
  let x : E := ∑ n ∈ s, a n • cell n
  have hx : ‖x‖ ≤ 1 := by
    apply lp.norm_le_of_forall_le zero_le_one
    intro i
    simp only [x,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,cell,
      lp.single_apply, smul_eq_mul]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single_of_mem i hi]
      · unfold a; split <;> simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji.symm]
    · rw [Finset.sum_eq_zero fun j hj => by
        simp [Pi.single_eq_of_ne (show i ≠ j by rintro rfl; contradiction)]]
      simp
  have hf : f x = ∑ i ∈ s, |coeff f i| := by
    simp only [x,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    change a i * coeff f i = _
    unfold a
    split <;> rename_i h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  rw [← hf]
  exact (le_abs_self _).trans ((show |f x| ≤ ‖f‖ * ‖x‖ by
    simpa only [Real.norm_eq_abs] using f.le_opNorm x).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx))

def evalSeries (f : Dual) (x : Seq) : ℝ := ∑' n, coeff f n * x n

theorem series_sum {f : Dual} {x : Seq} {m : ℝ} (hx : ∀ i, |x i| ≤ m) :
    Summable fun i => coeff f i * x i := by
  refine ((coeff_summable f).mul_right m).of_norm_bounded ?_
  intro i
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

def reg (f : Dual) : Dual :=
  LinearMap.mkContinuous
    ({ toFun := fun x : E => evalSeries f x
       map_add' := by
         intro x y
         simp only [evalSeries,lp.coeFn_add,Pi.add_apply,mul_add]
         exact (series_sum (f := f) (coord_norm x)).tsum_add (series_sum (coord_norm y))
       map_smul' := by
         intro c x
         simp only [evalSeries,lp.coeFn_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
         simp_rw [mul_left_comm (coeff f _) c]
         exact tsum_mul_left } : E →ₗ[ℝ] ℝ)
    (∑' n, |coeff f n|) (by
      intro x
      change ‖∑' n, coeff f n * x n‖ ≤ _
      apply (norm_tsum_le_tsum_norm (series_sum (f:=f) (coord_norm x)).norm).trans
      rw [← tsum_mul_right]
      apply Summable.tsum_le_tsum _ (series_sum (coord_norm x)).norm
        ((coeff_summable f).mul_right ‖x‖)
      intro i
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (coord_norm _ _) (abs_nonneg _))

theorem reg_coeff (f : Dual) (n : ℕ) : reg f (cell n) = coeff f n := by
  change (∑' i, coeff f i * cell n i) = _
  rw [tsum_eq_single n]
  · simp [cell]
  · intro i hi
    simp [cell,Pi.single_eq_of_ne hi]

def cut (s : Set ℕ) (x : E) : E := pack (s.indicator (x : Seq))

theorem cut_apply (s : Set ℕ) (x : E) (i : ℕ) :
    cut s x i = s.indicator (x : Seq) i := by
  have h : ∀ j, |s.indicator (x : Seq) j| ≤ ‖x‖ := by
    intro j
    by_cases hj : j ∈ s
    · rw [indicator_of_mem hj]; exact coord_norm x j
    · rw [indicator_of_notMem hj, abs_zero]; exact norm_nonneg _
  exact congrFun (pack_eq h) i

def Singular (f : Dual) : Prop := ∀ i, coeff f i = 0

theorem zero_fin {f : Dual} (h : Singular f) {x : E}
    (hx : ∀ᶠ i in atTop, x i = 0) : f x = 0 := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hx
  have he : x = ∑ i ∈ Finset.range m, x i • cell i := by
    apply Subtype.ext
    funext j
    simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,cell,lp.single_apply]
    by_cases hj : j < m
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
      · simp
      · intro i _ hji
        simp [Pi.single_eq_of_ne hji.symm]
    · rw [hm j (not_lt.mp hj)]
      symm
      exact Finset.sum_eq_zero fun i hi => by
        simp [Pi.single_eq_of_ne (show j ≠ i from ne_of_gt
          ((Finset.mem_range.mp hi).trans_le (not_lt.mp hj)))]
  conv_lhs => rw [he,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,show f (cell i) = 0 from h i,smul_zero]

theorem tail_le {f : Dual} (h : Singular f) (x : E) (c : ℝ)
    (hx : ∀ᶠ i in atTop, |x i| ≤ c) : |f x| ≤ ‖f‖ * c := by
  let A := {i | |x i| ≤ c}
  have h0 := zero_fin h (x := x - cut A x) (by
    filter_upwards [hx] with i hi
    simp only [lp.coeFn_sub,Pi.sub_apply,cut_apply,indicator_of_mem (show i ∈ A from hi),sub_self])
  rw [map_sub,sub_eq_zero] at h0
  have hc : 0 ≤ c := by obtain ⟨i,hi⟩ := hx.exists; exact (abs_nonneg _).trans hi
  have hn : ‖cut A x‖ ≤ c := by
    apply lp.norm_le_of_forall_le hc
    intro i
    rw [cut_apply, Real.norm_eq_abs]
    by_cases hi : i ∈ A
    · rw [indicator_of_mem hi]; exact hi
    · rw [indicator_of_notMem hi,abs_zero]; exact hc
  rw [h0,← Real.norm_eq_abs]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

def Piece (A : Set ℕ) (x : E) : Prop :=
  ∀ᶠ n in atTop, |x n| ≤ 1 ∧ (n ∉ A → x n = 0)

def vals (f : Dual) (A : Set ℕ) : Set ℝ :=
  {r | ∃ x : E, Piece A x ∧ f x = r}

def mass (f : Dual) (A : Set ℕ) := sSup (vals f A)

theorem zero_vals (f : Dual) (A : Set ℕ) : 0 ∈ vals f A :=
  ⟨0,Eventually.of_forall (fun n => by simp),map_zero f⟩

theorem piece_le {f : Dual} (h : Singular f) {A : Set ℕ} {x : E}
    (hx : Piece A x) : f x ≤ mass f A := by
  apply le_csSup _ (show f x ∈ vals f A from ⟨x,hx,rfl⟩)
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  simpa using (le_abs_self _).trans (tail_le h y 1 (hy.mono fun _ hi => hi.1))

theorem mass_le {f : Dual} {A : Set ℕ} {c : ℝ}
    (h : ∀ x, Piece A x → f x ≤ c) : mass f A ≤ c := by
  apply csSup_le ⟨0,zero_vals _ _⟩
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem sum_mass {f : Dual} {ι : Type} (A : ι → Set ℕ) (s : Finset ι) (c : ℝ)
    (h : ∀ x : ι → E, (∀ i ∈ s, Piece (A i) (x i)) → ∑ i ∈ s, f (x i) ≤ c) :
    ∑ i ∈ s, mass f (A i) ≤ c := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simpa using h (fun _ => 0) (by simp)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,← le_sub_iff_add_le]
    apply mass_le
    intro y hy
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro x hx
    have h' := h (Function.update x i y) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa using hy
      · simpa [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)] using hx j hj)
    rw [Finset.sum_insert hi,Function.update_self,add_comm] at h'
    rw [le_sub_iff_add_le]
    exact le_of_eq_of_le (congrArg (· + f y) (Finset.sum_congr rfl (fun j hj => by
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]))) h'

theorem mass_overlap {f : Dual} (hf : Singular f) {ι : Type} [Fintype ι]
    (A : ι → Set ℕ) (k : ℕ) (h : light A k) :
    ∑ i, mass f (A i) ≤ ‖f‖ * k := by
  classical
  apply sum_mass
  intro x hx
  rw [← map_sum]
  apply (le_abs_self _).trans
  apply tail_le hf
  have hh : ∀ᶠ n in atTop, ∀ i, |x i n| ≤ 1 ∧ (n ∉ A i → x i n = 0) :=
    eventually_all.mpr fun i => hx i (Finset.mem_univ _)
  filter_upwards [hh,h] with n hn hl
  rw [lp.coeFn_sum, Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, (if n ∈ A i then (1:ℝ) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split <;> rename_i hi
      · exact (hn i).1
      · rw [(hn i).2 hi,abs_zero]
    _ ≤ (k:ℝ) := by
      rw [Finset.sum_boole]
      rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype] at hl
      exact_mod_cast hl

theorem mass_union {f : Dual} (hf : Singular f) (s t : Set ℕ) :
    mass f (s ∪ t) ≤ mass f s + mass f t := by
  apply mass_le
  intro x hx
  have hs : Piece s (cut s x) := by
    filter_upwards [hx] with n hn
    by_cases h : n ∈ s <;> simp [cut_apply,h,hn.1]
  have ht : Piece t (x - cut s x) := by
    filter_upwards [hx] with n hn
    by_cases h : n ∈ s
    · simp [cut_apply,h]
    · simp only [lp.coeFn_sub,Pi.sub_apply,cut_apply,indicator_of_notMem h,sub_zero]
      exact ⟨hn.1,fun ht => hn.2 (fun e => e.elim h ht)⟩
  have := add_le_add (piece_le hf hs) (piece_le hf ht)
  rwa [← map_add,add_sub_cancel] at this

theorem mass_mono {f : Dual} (hf : Singular f) : Monotone (mass f) := by
  intro s t h
  apply mass_le
  intro x hx
  apply piece_le hf
  filter_upwards [hx] with n hn
  exact ⟨hn.1,fun ht => hn.2 (mt (@h n) ht)⟩

def mkTest {f : Dual} (hf : Singular f) : Test where
  val s := mass f s / (‖f‖ + 1)
  pos s := by
    have he : 0 ≤ mass f s := (map_zero f).symm.trans_le
      (piece_le hf (show Piece s 0 from Eventually.of_forall fun _ => by simp))
    exact div_nonneg he (by positivity)
  mono := fun s t h => div_le_div_of_nonneg_right (mass_mono hf h) (by positivity)
  add s t := by rw [← add_div]; exact div_le_div_of_nonneg_right (mass_union hf s t) (by positivity)
  lim := by
    intro ι _ A k h
    rw [← Finset.sum_div,div_le_iff₀ (by positivity : 0 < ‖f‖ + 1)]
    nlinarith [mass_overlap hf A k h]

theorem mass_abs {f : Dual} (hf : Singular f) {A : Set ℕ} {x : E}
    (h : ∀ᶠ n in atTop, |x n| ≤ 4 ∧ (n ∉ A → x n = 0)) :
    |f x| ≤ 4 * mass f A := by
  have aux : Piece A ((4:ℝ)⁻¹ • x) := by
    filter_upwards [h] with n hn
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul]
    norm_num
    exact ⟨by linarith [hn.1],hn.2⟩
  have aux' : Piece A (-((4:ℝ)⁻¹ • x)) := by
    filter_upwards [aux] with n hn
    change |-(((4:ℝ)⁻¹ • x : E) n)| ≤ 1 ∧ (n ∉ A → -(((4:ℝ)⁻¹ • x : E) n) = 0)
    simpa only [abs_neg,neg_eq_zero] using hn
  have h₁ := piece_le hf aux
  have h₂ := piece_le hf aux'
  rw [map_neg] at h₂
  simp only [map_smul,smul_eq_mul] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem control {f : Dual} (hf : Singular f) (x : E)
    (h : ∀ᶠ n in atTop, |x n| ≤ 4) {r : ℝ} (hr : 0 < r)
    (hm : mkTest hf (high x r) < r) :
    |f x| < (5*‖f‖+4) * r := by
  let A := high x r
  have hs : |f (cut A x)| ≤ 4 * mass f A := by
    apply mass_abs hf
    filter_upwards [h] with n hn
    by_cases hi : n ∈ A <;> simp [cut_apply, hi, hn]
  have ht : |f (x - cut A x)| ≤ ‖f‖ * r := by
    apply tail_le hf
    filter_upwards with n
    by_cases hi : n ∈ A
    · simp [cut_apply,hi,hr.le]
    · simp only [lp.coeFn_sub,Pi.sub_apply,cut_apply,indicator_of_notMem hi,sub_zero]
      exact le_of_not_gt hi
  have hm' := (div_lt_iff₀ (by positivity : 0 < ‖f‖+1)).mp
    (show mass f A / (‖f‖+1) < r from hm)
  have h' := abs_add_le (f (cut A x)) (f (x - cut A x))
  rw [← map_add,add_sub_cancel] at h'
  linarith

theorem test_zero {f : Dual} (hf : Singular f) {x : Seq} (h : x ∈ D)
    (ht : van (mkTest hf) x) : f (pack x) = 0 := by
  by_contra hn
  have hh := abs_pos.mpr hn
  let c := 5*‖f‖+4
  have hc : 0 < c := by unfold c; positivity
  let d := |f (pack x)| / c
  have hd : 0 < d := div_pos hh hc
  have e := control hf (pack x) (by
    rw [pack_D h]
    exact Eventually.mono h fun _ he => he.trans (by norm_num)) hd
    (by rw [pack_D h,ht d hd]; exact hd)
  exact (lt_irrefl _ (e.trans_eq (mul_div_cancel₀ _ hc.ne')))

theorem series_cont (f : Dual) (m : ℕ) : ContinuousOn (evalSeries f) (Box m) := by
  apply continuousOn_tsum (f := fun n (x : Seq) => coeff f n * x n)
    (fun n => (continuous_const.mul (continuous_apply n)).continuousOn)
    ((coeff_summable f).mul_right (m:ℝ))
  intro n x hx
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hx n) (abs_nonneg _)

theorem singular_sub (f : Dual) : Singular (f - reg f) := by
  intro i
  simp only [coeff,sub_apply,reg_coeff]
  exact sub_self _

theorem rect_preimage (f : Dual) {V : Set ℝ} (hV : IsOpen V) :
    Rect {x | f (pack x) ∈ V} := by
  intro x hx hD
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV (f (pack x)) hx
  obtain ⟨m,hm⟩ := bounded_D hD
  obtain ⟨G,hG,hxG,hsub⟩ := mem_nhdsWithin.mp
    ((series_cont f m x hm) (Metric.ball_mem_nhds _ (half_pos hε)))
  let g := f - reg f
  let C := 5*‖g‖+4
  have hC : 0 < C := by unfold C; positivity
  let r := (ε/2) / C
  have hr : 0 < r := div_pos (half_pos hε) hC
  refine ⟨G,m,mkTest (singular_sub f),r,hG,⟨hxG,hm⟩,hr,?_⟩
  intro y hy hgy hnear
  have hc : |g (pack y - pack x)| < C * r := by
    apply control (singular_sub f) _ _ hr
    · rw [lp.coeFn_sub,pack_D hy,pack_D hD]
      exact hnear
    · rw [lp.coeFn_sub,pack_D hy,pack_D hD]
      filter_upwards [hy,hD] with i hi hj
      rw [Pi.sub_apply]
      linarith [abs_sub (y i) (x i)]
  have e (z : Seq) (hz : z ∈ D) : reg f (pack z) = evalSeries f z :=
    congrArg (evalSeries f) (pack_D hz)
  have hb : |evalSeries f y - evalSeries f x| < ε/2 := by
    simpa only [Metric.mem_ball,mem_preimage,Real.dist_eq] using hsub hgy
  change |(f - reg f) (pack y - pack x)| < _ at hc
  rw [map_sub,sub_apply,sub_apply,e _ hy,e _ hD,
    show C*r = ε/2 from mul_div_cancel₀ _ hC.ne'] at hc
  apply hball
  rw [Metric.mem_ball,Real.dist_eq]
  rw [abs_lt] at hb hc ⊢
  constructor <;> linarith

abbrev intoW (x : Seq) : W := toWeakSpace ℝ E (pack x)
abbrev outW (x : W) : E := (toWeakSpace ℝ E).symm x

/- A weak open set can be an uncountable union. On each bounded box
only the coordinate factor is second countable. For each coordinate basis
element we may unite all its suitable tail factors, as in localPart. -/
theorem weak_rect {s : Set W} (h : IsOpen s) : Rect (intoW ⁻¹' s) := by
  change IsOpen[TopologicalSpace.induced
    (fun x : W => fun f : Dual => f (outW x)) Pi.topologicalSpace] s at h
  obtain ⟨u,hu,rfl⟩ := isOpen_induced_iff.mp h
  intro x hx hxD
  obtain ⟨I,V,hV,hsub⟩ := isOpen_pi_iff.mp hu (fun f : Dual => f (pack x)) hx
  let A (f : I) := {y : Seq | f.val (pack y) ∈ V f.val}
  have ha : Rect (⋂ f : I, A f) :=
    rect_iInter fun f => rect_preimage f.val (hV _ f.property).1
  obtain ⟨G,m,ν,r,hG,hxG,hr,h'⟩ :=
    ha x (mem_iInter.mpr fun f => (hV _ f.property).2) hxD
  refine ⟨G,m,ν,r,hG,hxG,hr,?_⟩
  intro y hy hgy hn
  exact hsub (show (fun f : Dual => f (pack y)) ∈ (↑I : Set Dual).pi V from
    fun f hf => mem_iInter.mp (h' y hy hgy hn) ⟨f,hf⟩)

abbrev pulls (f : Seq → W) (l : Filter Seq) [CountableInterFilter l] : MeasurableSpace W where
  MeasurableSet' s := Represent l (f ⁻¹' s)
  measurableSet_empty := represent_measurable (by simp)
  measurableSet_compl _ h := h.compl
  measurableSet_iUnion u hu := by rw [preimage_iUnion]; exact represent_iUnion hu

theorem rep_weak {γ : Measure Seq} (hD : ∀ᵐ x ∂γ, x ∈ D) :
    borel W ≤ pulls intoW (Law γ) := by
  apply MeasurableSpace.generateFrom_le
  intro s hs
  exact rect_represent hD (weak_rect hs)

noncomputable local instance weakMeas : MeasurableSpace W := borel W
local instance weakBorel : BorelSpace W := ⟨rfl⟩

theorem weak_eval (f : Dual) : Measurable fun x : W => f (outW x) :=
  (show Continuous fun x : W => f (outW x) from
    WeakBilin.eval_continuous (topDualPairing ℝ E).flip f).measurable

theorem eval_meas (f : Dual) : Measurable (evalSeries f) :=
  Measurable.tsum fun i => measurable_const.mul (measurable_pi_apply i)

theorem weak_lift {γ : Measure Seq} [IsProbabilityMeasure γ]
    (hD : ∀ᵐ x ∂γ, x ∈ D) (hf : Faithful (Law γ) γ) :
    ∃ μ : Measure W, IsProbabilityMeasure μ ∧
      ∀ f : Dual, μ.map (fun x => f (outW x)) = γ.map (evalSeries f) := by
  obtain ⟨μ,hμ,he⟩ := extend hf intoW (fun _ hs => rep_weak hD _ hs)
  refine ⟨μ,hμ,?_⟩
  intro f
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (weak_eval f) hs,Measure.map_apply (eval_meas f) hs]
  apply he _ (weak_eval f hs) _ (eval_meas f hs)
  filter_upwards [hD.filter_mono ae_law,test_ae (mkTest (singular_sub f))] with x hx hx'
  have hzero := test_zero (singular_sub f) hx hx'
  rw [sub_apply,sub_eq_zero] at hzero
  change f (pack x) ∈ s ↔ evalSeries f x ∈ s
  rw [hzero, show reg f (pack x) = evalSeries f x from congrArg (evalSeries f) (pack_D hx)]

/-! Coordinate product and the law of every linear functional. -/
def varG (n : ℕ) : ℝ≥0 := ((2 * Real.log (n+2))⁻¹).toNNReal
def univar (n : ℕ) := gaussianReal 0 (varG n)
instance univarProb (n : ℕ) : IsProbabilityMeasure (univar n) := by
  unfold univar; infer_instance

def gamma : Measure Seq := Measure.infinitePi univar
instance gammaProb : IsProbabilityMeasure gamma := by unfold gamma; infer_instance

theorem pos_log (n : ℕ) : 0 < Real.log ((n:ℝ)+2) :=
  Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem varG_eq (n : ℕ) : (varG n : ℝ) = (2*Real.log (n+2))⁻¹ :=
  Real.coe_toNNReal _ (by have := pos_log n; positivity)

def varTerm (f : Dual) (n : ℕ) : ℝ := coeff f n ^ 2 / (2 * Real.log (n+2))

theorem sum_var (f : Dual) : Summable (varTerm f) := by
  have bound : ∀ n, |coeff f n| ≤ ‖f‖ := by
    intro n
    have he : ‖cell n‖ ≤ 1 := by
      apply lp.norm_le_of_forall_le zero_le_one
      intro i
      by_cases h : i = n
      · simp [cell,h]
      · simp [cell,Pi.single_eq_of_ne h]
    rw [coeff,← Real.norm_eq_abs]
    exact (f.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  have hlog := Real.log_pos (show (1:ℝ)<2 by norm_num)
  apply ((coeff_summable f).mul_right (‖f‖ / (2 * Real.log 2))).of_nonneg_of_le
  · intro n; unfold varTerm; have := pos_log n; positivity
  intro n
  rw [varTerm, ← mul_div_assoc, ← sq_abs, sq]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (bound n) (abs_nonneg _))
    (by positivity) (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) n])

def partialSum (f : Dual) (N : ℕ) (x : Seq) := ∑ i ∈ Finset.range N, coeff f i * x i

theorem partial_meas (f : Dual) (N : ℕ) : Measurable (partialSum f N) := by
  unfold partialSum
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

theorem partial_char (f : Dual) (N : ℕ) (t : ℝ) :
    charFun (gamma.map (partialSum f N)) t =
      Complex.exp (-(↑(∑ i ∈ Finset.range N, varTerm f i) : ℂ) * t^2 / 2) := by
  have hindep : iIndepFun (fun i (x : Seq) => coeff f i * x i) gamma :=
    iIndepFun_infinitePi (P := univar) (X := fun i x => coeff f i * x)
      (fun i => measurable_const.mul measurable_id)
  have he (i : ℕ) :
      charFun (gamma.map (fun x => coeff f i * x i)) t =
        Complex.exp (-(varTerm f i : ℂ) * t^2 / 2) := by
    rw [charFun_map_mul_comp (measurable_pi_apply i).aemeasurable, gamma,
      Measure.infinitePi_map_eval,univar,charFun_gaussianReal,varG_eq]
    congr 1
    unfold varTerm
    push_cast
    ring
  unfold partialSum
  rw [(hindep.restrict (Finset.range N)).charFun_map_fun_finsetSum_eq_prod
    (X := fun i (x : Seq) => coeff f i * x i)
    (fun i _ => (measurable_const.mul (measurable_pi_apply i)).aemeasurable),
    Finset.prod_apply]
  simp_rw [he,← Complex.exp_sum]
  rw [← Finset.sum_div,← Finset.sum_mul,Finset.sum_neg_distrib,Complex.ofReal_sum]

theorem series_law (hD : ∀ᵐ x ∂gamma, x ∈ D) (f : Dual) :
    gamma.map (evalSeries f) = gaussianReal 0 (Real.toNNReal (∑' n, varTerm f n)) := by
  apply Measure.ext_of_charFun
  funext t
  let ψ (x : ℝ) := Complex.exp (t * (x:ℂ) * Complex.I)
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  have lim : Tendsto (fun n => charFun (gamma.map (partialSum f n)) t)
      atTop (𝓝 (charFun (gamma.map (evalSeries f)) t)) := by
    have eq (g : Seq → ℝ) (hg : Measurable g) :
        charFun (gamma.map g) t = ∫ x, ψ (g x) ∂gamma := by
      rw [charFun_apply_real]
      exact integral_map hg.aemeasurable hψ.aestronglyMeasurable
    simp_rw [eq (evalSeries f) (eval_meas f),fun n => eq (partialSum f n) (partial_meas f n)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hψ.measurable.comp (partial_meas f n)).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with x
      unfold ψ
      rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hD] with x hx
      obtain ⟨m,hm⟩ := bounded_D hx
      exact (hψ.tendsto _).comp ((series_sum (f := f) (m := m) hm).hasSum.tendsto_sum_nat)
  apply tendsto_nhds_unique lim
  have hv : 0 ≤ ∑' n, varTerm f n := tsum_nonneg fun n => by
    unfold varTerm
    have := pos_log n
    positivity
  simp_rw [partial_char,charFun_gaussianReal,Real.coe_toNNReal _ hv,Complex.ofReal_zero,
    mul_zero,zero_mul,zero_sub,neg_mul,neg_div]
  have ht := (sum_var f).hasSum.tendsto_sum_nat
  exact (((ht.ofReal.mul_const ((t:ℂ)^2)).div_const 2).neg).cexp

theorem main_of_faithful (hD : ∀ᵐ x ∂gamma, x ∈ D) (hf : Faithful (Law gamma) gamma) :
    ∃ μ : Measure W, IsProbabilityMeasure μ ∧ ∀ f : Dual,
      μ.map (fun x => f (outW x)) = gaussianReal 0 (Real.toNNReal (∑' n, varTerm f n)) := by
  obtain ⟨μ,hμ,he⟩ := weak_lift hD hf
  exact ⟨μ,hμ,fun f => (he f).trans (series_law hD f)⟩

/-- Weak-star sequential compactness would not suffice here; use all ultrafilters. -/
theorem test_cluster {α : Type} (L : Ultrafilter α) (f : α → Test) :
    ∃ ν : Test, ∀ A, Tendsto (fun x => f x A) L (𝓝 (ν A)) := by
  have h (A : Set ℕ) : ∃ b ∈ Icc (0:ℝ) 1, Tendsto (fun x => f x A) L (𝓝 b) := by
    have hh : Icc (0:ℝ) 1 ∈ L.map (fun x => f x A) := by
      apply Ultrafilter.mem_map.mpr
      exact Filter.Eventually.of_forall fun x => ⟨(f x).pos A,(f x).le_one A⟩
    exact isCompact_Icc.ultrafilter_le_nhds' (L.map fun x => f x A) hh
  choose b hb ht using h
  refine ⟨⟨b, fun A => (hb A).1, ?_, ?_, ?_⟩,ht⟩
  · intro s t hst
    exact le_of_tendsto_of_tendsto (ht s) (ht t)
      (Eventually.of_forall fun x => (f x).mono hst)
  · intro s t
    exact le_of_tendsto_of_tendsto (ht _) ((ht s).add (ht t))
      (Eventually.of_forall fun x => (f x).add s t)
  · intro ι _ A k hA
    exact le_of_tendsto (tendsto_finsetSum _ (fun i _ => ht (A i)))
      (Eventually.of_forall fun x => (f x).lim A k hA)

theorem Test.union_zero_fin {ι : Type} (ν : Test) (s : Finset ι) (A : ι → Set ℕ)
    (h : ∀ i ∈ s, ν (A i) = 0) : ν (⋃ i ∈ s, A i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact ν.null (Eventually.of_forall fun _ => notMem_empty _)
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact ν.union_zero (h _ (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem near_zero (ν : Test) {r : ℝ} (hr : 0 < r) {x y : Seq} (h : x =ᶠ[atTop] y) :
    Near ν r x y := by
  apply lt_of_eq_of_lt _ hr
  apply ν.null
  filter_upwards [h] with n hn
  simp [high,hn,hr.le]

theorem Test.congr (ν : Test) {A B : Set ℕ}
    (h : ∀ᶠ n in atTop, n ∈ A ↔ n ∈ B) : ν A = ν B := by
  have help (C E : Set ℕ) (hc : ∀ᶠ n in atTop, n ∈ C → n ∈ E) :
      ν C ≤ ν E := by
    have hz : ν (C \ E) = 0 := ν.null (hc.mono fun _ h e => e.2 (h e.1))
    have hsub : C ⊆ E ∪ (C \ E) := by grind
    simpa [hz] using (ν.mono hsub).trans (ν.add E (C \ E))
  exact le_antisymm (help A B (h.mono fun _ he => he.mp))
    (help B A (h.mono fun _ he => he.mpr))

def Witness (U : Set Seq) (r : ℝ) (x : Seq) (ν : Test) : Prop :=
  ∀ y ∈ D, Near ν r x y → y ∈ U

theorem Witness.change {U : Set Seq} {r : ℝ} {x x' : Seq} {ν : Test}
    (h : Witness U r x ν) (h' : x =ᶠ[atTop] x') : Witness U r x' ν := by
  intro y hy he
  apply h _ hy
  have he' : ν (high (y-x) r) = ν (high (y-x') r) := ν.congr (by
    filter_upwards [h'] with n hn
    simp [high,hn])
  exact he'.trans_lt he

def CanChoose (U : Set Seq) (r : ℝ) (ν₀ : Test) : Prop :=
  ∀ (A : Set ℕ), ν₀ A = 0 → ∀ (p : Seq → Prop), (∀ᶠ x in SmallLaw gamma, p x) →
    ∃ x ∈ D, p x ∧ ∃ ν, Witness U r x ν ∧ ν A < r / 16

theorem select_test (hD : ∀ᵐ x ∂gamma, x ∈ D) (U : BigOpen gamma) :
    ∃ (r : ℝ) (ν₀ : Test), 0 < r ∧ CanChoose U.val r ν₀ := by
  let r (k : ℕ) := 1 / ((k:ℝ)+1)
  have h : ∃ k : ℕ, ∃ᶠ x in SmallLaw gamma, ∃ ν, Witness U.val (r k) x ν := by
    by_contra! hn
    have ht : ∀ᶠ x in SmallLaw gamma, ∀ k, ¬∃ ν, Witness U.val (r k) x ν :=
      eventually_countable_forall.mpr (fun k => (hn k).mono fun _ h ⟨ν,hν⟩ => h ν hν)
    obtain ⟨x,hx,hxx⟩ := (U.property.2.and_eventually ht).exists
    obtain ⟨ν,d,hd,he⟩ := U.property.1 x hx
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hd
    refine hxx k ⟨ν, fun y hy he' => he y hy ?_⟩
    have hsub : high (y-x) d ⊆ high (y-x) (r k) := fun _ e => hk.trans e
    exact ((ν.mono hsub).trans_lt he').trans hk
  obtain ⟨k,hk⟩ := h
  let L := SmallLaw gamma ⊓ 𝓟 {x | ∃ ν, Witness U.val (r k) x ν}
  have : L.NeBot := frequently_iff_neBot.mp hk
  let F := Ultrafilter.of L
  have hF : (F : Filter Seq) ≤ L := Ultrafilter.of_le L
  have hF' := hF.trans (show L ≤ SmallLaw gamma from inf_le_left)
  have hw : ∀ᶠ x in F, ∃ ν, Witness U.val (r k) x ν :=
    (le_principal_iff.mp (hF.trans inf_le_right))
  classical
  let f : Seq → Test := fun x =>
    if h : ∃ ν, Witness U.val (r k) x ν then h.choose else default
  obtain ⟨ν₀,hlim⟩ := test_cluster F f
  have hr : 0 < r k := by unfold r; positivity
  refine ⟨r k,ν₀,hr,?_⟩
  intro A hA p hp
  have hn : ∀ᶠ x in F, f x A < r k / 16 :=
    (hlim A).eventually (gt_mem_nhds (by rw [hA]; positivity))
  obtain ⟨x,⟨⟨hx,hp'⟩,hD'⟩,hn'⟩ :=
    (((hw.and (hp.filter_mono hF')).and (hD.filter_mono (hF'.trans adjoin_le))).and hn).exists
  exact ⟨x,hD',hp',f x,by simpa only [f,dif_pos hx] using hx.choose_spec,hn'⟩

/-! A criterion for faithfulness involving one positive Borel set,
countably many negative tests and countably many positive open constraints. -/
def CanPaste : Prop :=
  ∀ (K : Set Seq), MeasurableSet K → gamma K ≠ 0 → K ⊆ D →
    ∀ (τ : ℕ → Test) (U : ℕ → BigOpen gamma),
      ∃ z ∈ K, (∀ j, van (τ j) z) ∧ ∀ i, z ∈ (U i).val

theorem faithful_of_paste (hD : ∀ᵐ x ∂gamma, x ∈ D) [NeBot (SmallLaw gamma)]
    (hp : CanPaste) : Faithful (Law gamma) gamma := by
  have : TailOpen univ := fun _ _ => ⟨default,1,one_pos,fun _ _ _ => trivial⟩
  have : Nonempty (BigOpen gamma) := ⟨⟨univ, this, Frequently.of_forall fun _ => trivial⟩⟩
  intro s hs h
  by_contra hn
  obtain ⟨U,hU⟩ := adjoin_out h
  obtain ⟨τ,ht⟩ := adjoin_out hU
  obtain ⟨B,hB,hB₀,hB'⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (ht.and hD))
  have hne : gamma (s \ B) ≠ 0 := fun e => hn ((measure_mono_null
    (show s ⊆ (s \ B) ∪ B by grind) (measure_union_null e hB')))
  have hk (x) (hx : x ∈ s \ B) := not_not.mp (mt (@hB x) hx.2)
  obtain ⟨z,hz,hzτ,hzU⟩ := hp (s \ B) (hs.diff hB₀) hne (fun x hx => (hk x hx).2) τ U
  exact (hk z hz).1 hzτ hzU hz.1

def sat (K : Set Seq) : Set Seq := {x | ∃ y ∈ K, x =ᶠ[atTop] y}

theorem sat_meas {K : Set Seq} (hK : IsCompact K) : MeasurableSet (sat K) := by
  let g : ℕ → Seq → Seq := fun i x n => x (n+i)
  have he : sat K = ⋃ i : ℕ, g i ⁻¹' (g i '' K) := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨i,hi⟩ := eventually_atTop.mp hxy
      exact mem_iUnion.mpr ⟨i,y,hy,funext fun n => (hi (n+i) (by omega)).symm⟩
    · intro h
      obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp h
      refine ⟨y,hy,eventually_atTop.mpr ⟨i,?_⟩⟩
      intro n hn
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (congrFun he m).symm
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  have hc : Continuous (g i) := by unfold g; fun_prop
  exact hc.measurable ((hK.image hc).measurableSet)

theorem pmSeq {α : Type} {m : MeasurableSpace α} (f : α → Seq)
    (h : ∀ i, Measurable[m] (fun x => f x i)) :
    @Measurable α Seq m (inferInstanceAs (MeasurableSpace Seq)) f :=
  measurable_pi_iff.mpr h

set_option maxHeartbeats 600000 in
theorem eventually_sat (K : Set Seq) (hK : IsCompact K) (hne : gamma K ≠ 0) :
    ∀ᵐ x ∂gamma, x ∈ sat K := by
  let M (i : ℕ) := MeasurableSpace.comap (fun x : Seq => x i) (borel ℝ)
  have hM (n) : M n ≤ (inferInstanceAs (MeasurableSpace Seq)) :=
    (measurable_pi_apply n (X := fun _ : ℕ => ℝ)).comap_le
  have he : iIndep M gamma :=
    iIndepFun_infinitePi (P:=univar) (X:=fun _ x => x) (fun _ => measurable_id)
  have hs := sat_meas hK
  have ht : MeasurableSet[limsup M atTop] (sat K) := by
    rw [limsup_eq_iInf_iSup_of_nat,MeasurableSpace.measurableSet_iInf]
    intro n
    let f : Seq → Seq := fun x j => if n ≤ j then x j else 0
    have hf : @Measurable Seq Seq (⨆ i, ⨆ (_ : i ≥ n), M i)
        (inferInstanceAs (MeasurableSpace Seq)) f := by
      apply pmSeq
      intro j
      by_cases h : n ≤ j
      · simp only [f,if_pos h]
        exact Measurable.of_comap_le (le_iSup_of_le j (le_iSup_of_le h le_rfl))
      · simp only [f,if_neg h]
        exact measurable_const
    have hpre : f ⁻¹' sat K = sat K := by
      ext x
      have eq : f x =ᶠ[atTop] x := (eventually_ge_atTop n).mono fun j h => if_pos h
      exact exists_congr fun y => and_congr_right fun _ =>
        ⟨fun h => eq.symm.trans h,fun h => eq.trans h⟩
    rw [← hpre]
    exact hf hs
  have hmt := measure_zero_or_one_of_measurableSet_limsup_atTop hM he ht
  rcases hmt with h|h
  · exact (hne (measure_mono_null (show K ⊆ sat K from fun x hx => ⟨x,hx,.rfl⟩) h)).elim
  · rw [ae_iff]
    change gamma (sat K)ᶜ = 0
    rw [measure_compl hs (measure_ne_top _ _),h,measure_univ,tsub_self]

theorem sat_full {S : Set Seq} (hs : MeasurableSet S) (hne : gamma S ≠ 0) :
    ∀ᵐ x ∂gamma, x ∈ sat S := by
  obtain ⟨K,hsub,hK,hpos⟩ := hs.exists_lt_isCompact (pos_iff_ne_zero.mpr hne)
  filter_upwards [eventually_sat K hK hpos.ne'] with x hx
  obtain ⟨y,hy,he⟩ := hx
  exact ⟨y,hsub hy,he⟩

abbrev Rows := ℕ → Seq
def grid : Measure Rows := Measure.infinitePi (fun _ : ℕ => gamma)
instance gridProb : IsProbabilityMeasure grid := by unfold grid; infer_instance

def emit (i : ℕ) (z : Seq × Rows) : Rows := Function.update z.2 i z.1
theorem emit_meas (i : ℕ) : Measurable (emit i) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · subst j; simpa only [emit,Function.update_self] using
      (measurable_fst : Measurable (fun p : Seq × Rows => p.1))
  · simpa only [emit,Function.update_of_ne h,Function.comp_def] using
      (measurable_pi_apply (X := fun _ : ℕ => Seq) j).comp
        (measurable_snd : Measurable (fun p : Seq × Rows => p.2))

theorem emit_law (i : ℕ) : (gamma.prod grid).map (emit i) = grid := by
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (emit_meas i) (MeasurableSet.pi (Finset.countable_toSet s) fun j _ => ht j)]
  by_cases hi : i ∈ s
  · have hpre : emit i ⁻¹' (↑s : Set ℕ).pi t =
        t i ×ˢ (↑(s.erase i) : Set ℕ).pi t := by
      ext x
      constructor
      · intro h
        refine ⟨by simpa [emit] using h i hi, ?_⟩
        intro j hj
        obtain ⟨hji,hjs⟩ := Finset.mem_erase.mp hj
        simpa [emit,Function.update_of_ne hji] using h j hjs
      · rintro ⟨hx,hy⟩ j hj
        by_cases hji : j = i
        · subst j; simpa [emit] using hx
        · simpa [emit,Function.update_of_ne hji] using hy j (Finset.mem_erase.mpr ⟨hji,hj⟩)
    rw [hpre,Measure.prod_prod,grid,Measure.infinitePi_pi _ (fun j _ => ht j)]
    exact Finset.mul_prod_erase s (fun n => gamma (t n)) hi
  · have hpre : emit i ⁻¹' (↑s : Set ℕ).pi t = univ ×ˢ (↑s : Set ℕ).pi t := by
      ext x
      have hh (j : ℕ) (hj : j ∈ s) : j ≠ i := by rintro rfl; contradiction
      constructor
      · exact fun hx => ⟨trivial,fun j hj => by
          simpa [emit,Function.update_of_ne (hh j hj)] using hx j hj⟩
      · exact fun hx j hj => by
          simpa [emit,Function.update_of_ne (hh j hj)] using hx.2 j hj
    rw [hpre,Measure.prod_prod,measure_univ,one_mul,grid,Measure.infinitePi_pi _ (fun j _ => ht j)]

def GoodRow (C : Set Rows) (i : ℕ) : Set Seq :=
  {x | grid {a | Function.update a i x ∈ C} ≠ 0}

theorem good_row {C : Set Rows} (hC : MeasurableSet C) (hne : grid C ≠ 0) (i : ℕ) :
    ∀ᵐ x ∂gamma, x ∈ sat (GoodRow C i) := by
  have hm := emit_meas i hC
  have hf : Measurable (fun x => grid {a | Function.update a i x ∈ C}) :=
    measurable_measure_prodMk_left hm
  apply sat_full (hf (measurableSet_singleton (0 : ℝ≥0∞)).compl)
  intro hz
  apply hne
  have he : (fun x => grid {a | Function.update a i x ∈ C}) =ᵐ[gamma] 0 := by
    rw [Filter.EventuallyEq,ae_iff]
    exact hz
  calc
    grid C = (gamma.prod grid) (emit i ⁻¹' C) := by
      rw [← Measure.map_apply (emit_meas i) hC,emit_law]
    _ = 0 := by
      rw [Measure.prod_apply hm]
      exact (lintegral_congr_ae he).trans (by simp)

def lockRows (n : ℕ) (a b : Rows) : Rows := fun i => if i < n then a i else b i

theorem lock_cont (n : ℕ) (a : Rows) : Continuous (lockRows n a) := by
  apply continuous_pi
  intro i
  by_cases h : i < n
  · simp [lockRows,h,continuous_const]
  · simpa only [lockRows,if_neg h] using (continuous_apply (A := fun _ : ℕ => Seq) i)

theorem lock_step (n : ℕ) (a b : Rows) (x : Seq) :
    lockRows (n+1) (Function.update a n x) b =
    lockRows n a (Function.update b n x) := by
  funext i
  by_cases h : i = n
  · subst i; simp [lockRows]
  · simp only [lockRows,Function.update_of_ne h, show i < n+1 ↔ i < n by omega]

def prior (d : ℕ → ℝ) (a : Rows) (n : ℕ) : Set ℕ :=
  ⋃ i ∈ Finset.range n, high (a i) (d i)

def Accept (τ : ℕ → Test) (U : ℕ → Set Seq) (r d : ℕ → ℝ) (a : Rows) : Prop :=
  ∀ i, a i ∈ D ∧ (∀ j, van (τ j) (a i)) ∧
    ∃ ν, Witness (U i) (r i) (a i) ν ∧ ν (prior d a i) < r i / 16

/- No measurability is assumed of the constraints in Accept. Each finite
prefix is chosen with a positive remaining section of the closed event. -/
theorem choose_rows {τ σ : ℕ → Test} {U : ℕ → Set Seq} {r d : ℕ → ℝ}
    (hs : ∀ i, CanChoose (U i) (r i) (σ i)) (hd : ∀ i, 0 < d i)
    {C : Set Rows} (hC : IsClosed C) (hne : grid C ≠ 0) :
    ∃ a ∈ C, Accept τ U r d a := by
  classical
  let St (n : ℕ) (a : Rows) := grid (lockRows n a ⁻¹' C) ≠ 0 ∧
    ∀ j < n, ∀ i, van (σ i) (a j)
  let Pick (n : ℕ) (a : Rows) (y : Seq) :=
    St (n+1) (Function.update a n y) ∧ y ∈ D ∧ (∀ j, van (τ j) y) ∧
      ∃ ν, Witness (U n) (r n) y ν ∧ ν (prior d a n) < r n / 16
  have step (n) (a : Rows) (ha : St n a) : ∃ y, Pick n a y := by
    have hG := good_row ((hC.preimage (lock_cont n a)).measurableSet) ha.1 n
    have hσ : σ n (prior d a n) = 0 :=
      (σ n).union_zero_fin _ _ fun i hi => ha.2 i (Finset.mem_range.mp hi) n (d i) (hd i)
    have h₁ : ∀ᶠ x in SmallLaw gamma, ∀ j, van (τ j) x :=
      eventually_countable_forall.mpr fun j =>
        adjoin_mem (ae gamma) (fun ρ : Test => {x | van ρ x}) (τ j)
    have h₂ : ∀ᶠ x in SmallLaw gamma, ∀ j, van (σ j) x :=
      eventually_countable_forall.mpr fun j =>
        adjoin_mem (ae gamma) (fun ρ : Test => {x | van ρ x}) (σ j)
    obtain ⟨x,hx,⟨⟨hτ,hσ'⟩,y,hy,he⟩,ν,hw,hprior⟩ :=
      hs n _ hσ _ ((h₁.and h₂).and (hG.filter_mono adjoin_le))
    refine ⟨y,⟨?_,?_⟩,?_,fun j => (τ j).change he (hτ j),ν,hw.change he,hprior⟩
    · change grid {b | lockRows n a (Function.update b n y) ∈ C} ≠ 0 at hy
      simpa only [preimage,lock_step] using hy
    · intro i hi j
      by_cases h : i = n
      · subst i
        rw [Function.update_self]
        exact (σ j).change he (hσ' j)
      · rw [Function.update_of_ne h]
        exact ha.2 i (by omega) j
    · filter_upwards [hx,he] with i hi he'
      rwa [← he']
  let f (n) (a : {a // St n a}) := (step n a.val a.property).choose
  have hf (n) (a : {a // St n a}) : Pick n a.val (f n a) :=
    (step n _ a.property).choose_spec
  let X : (n : ℕ) → {a // St n a} :=
    Nat.rec (motive := fun n => {a // St n a}) ⟨0,by
        have e : lockRows 0 0 = id := by ext b j n; simp [lockRows]
        simpa [St,e] using hne⟩
      (fun n a => ⟨Function.update a.val n (f n a), (hf n a).1⟩)
  let b : Rows := fun n => f n (X n)
  have hX (n) : (X (n+1)).val = Function.update (X n).val n (b n) := rfl
  have he (i n : ℕ) (hi : i < n) : (X n).val i = b i := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [hX]
      by_cases h : i = n
      · subst i; rw [Function.update_self]
      · rw [Function.update_of_ne h,ih (by omega)]
  have hseq (n) : ∃ y ∈ C, ∀ i < n, y i = b i := by
    obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero (X n).property.1
    exact ⟨lockRows n (X n).val z,hz,fun i hi => by simp [lockRows,hi,he i n hi]⟩
  choose y hy hy' using hseq
  refine ⟨b,hC.mem_of_tendsto (f := y) (x := b) (b := atTop) ?_ (Eventually.of_forall hy),?_⟩
  · apply tendsto_pi_nhds.mpr
    exact fun i => tendsto_nhds_of_eventually_eq ((eventually_gt_atTop i).mono
      (fun n hn => hy' n i hn))
  · intro i
    have hp := (hf i (X i)).2
    have hp' : prior d (X i).val i = prior d b i := by
      unfold prior
      apply iUnion_congr
      intro j
      apply iUnion_congr
      intro hj
      rw [he j i (Finset.mem_range.mp hj)]
    rw [hp'] at hp
    exact hp

def unit : Measure ℝ := volume.restrict (Ico (0:ℝ) 1)
instance unitProb : IsProbabilityMeasure unit := ⟨by simp [unit]⟩

theorem unit_mem : ∀ᵐ x ∂unit, x ∈ Ico (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

theorem unit_single (a : ℝ) : unit {a} = 0 :=
  measure_mono_null (Subset.refl _) (by simp [unit])

/-! Finite branching by binary prefixes of a single real parameter. -/
def label (k : ℕ) (a : ℝ) : ℕ := ⌊(2:ℝ)^k * (1+a)⌋₊

theorem label_meas (k : ℕ) : Measurable (label k) := by
  unfold label
  fun_prop

theorem label_bound {a : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (k : ℕ) :
    2^k ≤ label k a ∧ label k a < 2^(k+1) := by
  unfold label
  constructor
  · rw [Nat.le_floor_iff (by have := ha.1; positivity)]
    push_cast
    exact le_mul_of_one_le_right (by positivity) (by linarith [ha.1])
  · rw [Nat.floor_lt (by have := ha.1; positivity)]
    push_cast
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left (by linarith [ha.2]) (by positivity)

theorem label_mass (k i : ℕ) : unit {a | label k a = i} ≤ ((2:ℝ≥0∞)^k)⁻¹ := by
  let L := (2:ℝ)^k
  have hL : 0 < L := by unfold L; positivity
  rw [unit,Measure.restrict_apply (measurableSet_eq_fun (label_meas _) measurable_const)]
  calc
    _ ≤ volume (Ico ((i:ℝ)/L-1) (((i:ℝ)+1)/L-1)) := by
      apply measure_mono
      rintro a ⟨hi,ha⟩
      change ⌊L * (1+a)⌋₊ = i at hi
      have ha₀ := ha.1
      have h₁ := Nat.floor_le (show 0 ≤ L*(1+a) by positivity)
      have h₂ := Nat.lt_floor_add_one (L*(1+a))
      rw [hi] at h₁ h₂
      exact ⟨sub_le_iff_le_add.mpr ((div_le_iff₀ hL).mpr (by linarith)),
        lt_sub_iff_add_lt.mpr ((lt_div_iff₀ hL).mpr (by linarith))⟩
    _ = ((2:ℝ≥0∞)^k)⁻¹ := by
      rw [Real.volume_Ico,show (((i:ℝ)+1)/L-1)-((i:ℝ)/L-1)=L⁻¹ by ring,
        ENNReal.ofReal_inv_of_pos hL,ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ))]
      norm_num

def band (k i : ℕ) : Prop := 2^k ≤ i ∧ i < 2^(k+1)

theorem band_lt {k j i m : ℕ} (hk : band k i) (hj : band j m) (h : k < j) :
    i < m := hk.2.trans_le ((Nat.pow_le_pow_right (by decide) h).trans hj.1)

theorem band_eq {k j i : ℕ} (hk : band k i) (hj : band j i) : k = j := by
  rcases lt_trichotomy k j with h|h|h
  · exact (lt_irrefl i (band_lt hk hj h)).elim
  · exact h
  · exact (lt_irrefl i (band_lt hj hk h)).elim

theorem label_refine {a b : ℝ} {k j : ℕ} (hk : k ≤ j) (h : label j a = label j b) :
    label k a = label k b := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  have formula (a : ℝ) : label (k+m) a / 2^m = label k a := by
    unfold label
    rw [← Nat.floor_div_natCast]
    push_cast
    rw [pow_add,mul_right_comm, mul_div_cancel_right₀ _ (by positivity)]
  rw [← formula,← formula,h]

def level (k : ℕ → ℕ) (v : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, band (k i) v then h.choose else 0

theorem level_eq {k : ℕ → ℕ} (hk : StrictMono k) (i : ℕ)
    {a : ℝ} (ha : a ∈ Ico (0:ℝ) 1) : level k (label (k i) a) = i := by
  have h : ∃ j, band (k j) (label (k i) a) := ⟨i,label_bound ha _⟩
  rw [level,dif_pos h]
  exact hk.injective (band_eq h.choose_spec (label_bound ha _))

def bucket (ω : ℕ → ℕ) (k i : ℕ) : Set ℕ :=
  {n | ∃ a ∈ Ico (0:ℝ) 1, label k a = i ∧ ∃ j ≥ k, ω n = label j a}

theorem bucket_one (ω : ℕ → ℕ) (k : ℕ) {n i j : ℕ}
    (h : n ∈ bucket ω k i) (h' : n ∈ bucket ω k j) : i = j := by
  obtain ⟨a,ha,rfl,u,hu,he⟩ := h
  obtain ⟨b,hb,rfl,v,hv,he'⟩ := h'
  have eq : u = v :=
    band_eq (show band u (ω n) by rw [he]; exact label_bound ha _)
      (show band v (ω n) by rw [he']; exact label_bound hb _)
  subst v
  exact label_refine hu (he.symm.trans he')

def missed (ω : ℕ → ℕ) (k : ℕ) (ν : Test) (r : ℝ) :=
  {a ∈ Ico (0:ℝ) 1 | r ≤ ν (bucket ω k (label k a))}

theorem missed_le (ω : ℕ → ℕ) (k : ℕ) (ν : Test) {r : ℝ} (hr : 0 < r) :
    unit (missed ω k ν r) ≤ (⌈1/r⌉₊ : ℝ≥0∞) * ((2:ℝ≥0∞)^k)⁻¹ := by
  classical
  let s := (Finset.range (2^(k+1))).filter (fun i => r ≤ ν (bucket ω k i))
  have hl : light (fun i : s => bucket ω k i.val) 1 := by
    filter_upwards with n
    apply (Set.ncard_le_one_iff_subsingleton).mpr
    intro i hi j hj
    exact Subtype.ext (bucket_one ω k hi hj)
  have hl' : ∑ i : s, ν (bucket ω k i.val) ≤ (1:ℝ) := by simpa using ν.lim _ _ hl
  have hcard : s.card ≤ ⌈1/r⌉₊ := by
    have hsum : (s.card : ℝ) * r ≤ 1 := calc
      _ = ∑ _i : s, r := by simp
      _ ≤ _ := le_trans (b := ∑ i : s, ν (bucket ω k i.val)) (Finset.sum_le_sum (fun i _ => (Finset.mem_filter.mp i.property).2)) hl'
    exact_mod_cast ((le_div_iff₀ hr).mpr hsum).trans (Nat.le_ceil (1/r))
  calc
    _ ≤ unit (⋃ i ∈ s, {a | label k a = i}) := by
      apply measure_mono
      rintro a ⟨ha,h⟩
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (label_bound ha k).2,h⟩,rfl⟩
    _ ≤ ∑ i ∈ s, unit {a | label k a = i} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ s, ((2:ℝ≥0∞)^k)⁻¹ := Finset.sum_le_sum fun i _ => label_mass _ _
    _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; gcongr

def loss (r : ℕ → ℝ) (i : ℕ) := min (r i / 16) (1/((i:ℝ)+1))

def charge (i m : ℕ) (e : ℝ) : ℝ≥0∞ :=
  ((2:ℝ≥0∞)^(m+1) + (i+1 : ℕ)) * (⌈1/e⌉₊ : ℝ≥0∞)

theorem widths (r : ℕ → ℝ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∑' i : ℕ, charge i (k i) (loss r i) * ((2:ℝ≥0∞)^(k (i+1)))⁻¹ < ε := by
  obtain ⟨δ,hδ,hδ'⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  have hs (i m : ℕ) : ∃ k > m,
      charge i m (loss r i) * ((2:ℝ≥0∞)^k)⁻¹ < δ i := by
    have h := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (2:ℝ≥0∞)⁻¹ < 1 by norm_num)
    have ht := ENNReal.Tendsto.const_mul (a := charge i m (loss r i)) h
      (Or.inr (by unfold charge; finiteness))
    rw [mul_zero] at ht
    obtain ⟨j,hm,hj⟩ := ((eventually_gt_atTop m).and (ht.eventually (gt_mem_nhds (hδ i)))).exists
    exact ⟨j,hm,by simpa only [ENNReal.inv_pow] using hj⟩
  choose f hf hf' using hs
  let k : ℕ → ℕ := Nat.rec 0 f
  exact ⟨k,strictMono_nat_of_lt_succ fun i => hf i (k i),
    (ENNReal.tsum_le_tsum (fun i => (hf' i (k i)).le)).trans_lt hδ'⟩

/- At each depth discard only a finite union of cylinders, using all
possible current vertices, before summing the losses over depths. -/
def GoodBranch (r : ℕ → ℝ) (ν τ : ℕ → Test) (ω k : ℕ → ℕ) (b : ℝ) : Prop :=
  ∀ i, let B := bucket ω (k (i+1)) (label (k (i+1)) b)
       ν (label (k i) b) B < loss r i ∧ ∀ j ≤ i, τ j B < loss r i

theorem branch_good {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (ν τ : ℕ → Test)
    (ω k : ℕ → ℕ) {P : Set ℝ} (hP : P ⊆ Ico (0:ℝ) 1)
    (hp : ∑' i : ℕ, charge i (k i) (loss r i) * ((2:ℝ≥0∞)^(k (i+1)))⁻¹ < unit P) :
    ∃ b ∈ P, GoodBranch r ν τ ω k b := by
  let bad (i : ℕ) (ρ : ℕ → Test) (m : ℕ) :=
    ⋃ j ∈ Finset.range m, missed ω (k (i+1)) (ρ j) (loss r i)
  have hb (i : ℕ) (ρ : ℕ → Test) (m : ℕ) : unit (bad i ρ m) ≤
      (m:ℝ≥0∞) * ((⌈1/loss r i⌉₊ : ℝ≥0∞) * ((2:ℝ≥0∞)^(k (i+1)))⁻¹) := by
    have h : 0 < loss r i := lt_min (by linarith [hr i]) (by positivity)
    exact (measure_biUnion_finset_le _ _).trans <| (Finset.sum_le_sum
      (fun j _ => missed_le ω (k (i+1)) (ρ j) h)).trans (by simp)
  let A (i : ℕ) := bad i ν (2^(k i+1)) ∪ bad i τ (i+1)
  have hA (i : ℕ) : unit (A i) ≤ charge i (k i) (loss r i) * ((2:ℝ≥0∞)^(k (i+1)))⁻¹ := by
    refine (measure_union_le _ _).trans ((add_le_add (hb _ _ _) (hb _ _ _)).trans ?_)
    simp only [charge, Nat.cast_pow,Nat.cast_ofNat,← add_mul, mul_assoc,le_refl]
  by_contra! h
  apply hp.not_ge
  refine (measure_mono (show P ⊆ ⋃ i, A i from ?_)).trans
    ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hA))
  intro b hb'
  have h0 := hP hb'
  by_contra ht
  apply h b hb'
  intro i
  have hn := fun ha => ht (mem_iUnion.mpr ⟨i,ha⟩)
  exact ⟨lt_of_not_ge fun e => hn (Or.inl (mem_iUnion₂.mpr
    ⟨_,Finset.mem_range.mpr (label_bound h0 _).2,h0,e⟩)),
    fun j hj => lt_of_not_ge fun e => hn (Or.inr (mem_iUnion₂.mpr
      ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),h0,e⟩))⟩

def onPath (k : ℕ → ℕ) (b : ℝ) (v : ℕ) : Prop := ∃ i, label (k i) b = v

/- The analytic requirement is a vanishing absolute error from the
selected owner, with target zero off the branch. -/
open scoped Classical in
def Blend (k : ℕ → ℕ) (d : ℕ → ℝ) (a : Rows) (ω : ℕ → ℕ) (b : ℝ) (z : Seq) : Prop :=
  (∀ v > 0, ∀ᶠ n in atTop, n ∉ prior d a v → n ∈ high (a v) (d v) → ω n = v) ∧
  (∀ n, 0 < ω n → n ∈ high (a (ω n)) (d (ω n))) ∧
  ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, |z n - (if onPath k b (ω n) then a (ω n) n else 0)| ≤ t

theorem Test.mono' {A B : Set ℕ} (ν : Test) (h : ∀ᶠ n in atTop, n ∈ A → n ∈ B) :
    ν A ≤ ν B := by
  calc
    _ = ν (A ∩ B) := ν.congr (by filter_upwards [h] with n hn; exact ⟨fun e => ⟨e,hn e⟩,And.left⟩)
    _ ≤ _ := ν.mono inter_subset_right

theorem label_pos {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1) (k : ℕ) : 0 < label k b :=
  lt_of_lt_of_le (by positivity) (label_bound hb k).1

theorem blend_near {k : ℕ → ℕ} (hk : StrictMono k)
    {r d : ℕ → ℝ} {ν τ : ℕ → Test} {ω : ℕ → ℕ} {a : Rows} {z : Seq} {b : ℝ}
    (hb : b ∈ Ico (0:ℝ) 1) (hg : GoodBranch r ν τ ω k b)
    (h : Blend k d a ω b z) (i : ℕ) (hr : 0 < r i)
    (hd : d (label (k i) b) ≤ r i / 8)
    (hν : ν (label (k i) b) (prior d a (label (k i) b)) < r i/16) :
    Near (ν (label (k i) b)) (r i) (a (label (k i) b)) z := by
  classical
  let v := label (k i) b
  let B := bucket ω (k (i+1)) (label (k (i+1)) b)
  have hp : 0 < v := label_pos hb _
  have hB : ν v B < r i / 16 := (hg i).1.trans_le (min_le_left _ _)
  have hbound : ν v (prior d a v ∪ B) < r i :=
    (ν v).add _ _ |>.trans_lt ((add_lt_add hν hB).trans (by linarith))
  apply lt_of_le_of_lt _ hbound
  apply Test.mono'
  filter_upwards [h.1 v hp,h.2.2 (r i / 2) (by linarith)] with n ho he
  intro hn
  change r i < |z n - a v n| at hn
  by_contra hn'
  obtain ⟨hpr,hbn⟩ := not_or.mp hn'
  split_ifs at he with hw
  · obtain ⟨j,hj⟩ := hw
    rcases lt_trichotomy j i with e|e|e
    · have hl : ω n < v := hj ▸ band_lt (label_bound hb (k j)) (label_bound hb (k i)) (hk e)
      exact hpr (mem_iUnion₂.mpr ⟨ω n,Finset.mem_range.mpr hl,
        h.2.1 n (hj ▸ label_pos hb _)⟩)
    · subst j
      rw [← hj] at he
      change |z n - a v n| ≤ r i / 2 at he
      linarith
    · exact hbn ⟨b,hb,rfl,k j,hk.monotone e,hj.symm⟩
  · have hv : |a v n| ≤ d v := le_of_not_gt fun e => hw ⟨i,(ho hpr e).symm⟩
    rw [sub_zero] at he
    change d v ≤ r i / 8 at hd
    linarith [abs_sub (z n) (a v n)]

theorem blend_van {k : ℕ → ℕ} (hk : StrictMono k)
    {r d : ℕ → ℝ} {ν τ : ℕ → Test} {ω : ℕ → ℕ} {a : Rows} {z : Seq} {b : ℝ}
    (hb : b ∈ Ico (0:ℝ) 1) (hg : GoodBranch r ν τ ω k b)
    (h : Blend k d a ω b z) (j : ℕ) (hv : ∀ v, van (τ j) (a v)) : van (τ j) z := by
  classical
  intro t ht
  refine le_antisymm ?_ ((τ j).pos _)
  apply ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop j] with i hi
  let B := bucket ω (k (i+1)) (label (k (i+1)) b)
  let A := prior (fun _ => t/2) a (2^(k (i+1)))
  have hB : τ j B ≤ 1/((i:ℝ)+1) := ((hg i).2 j hi).le.trans (min_le_right _ _)
  have hA : τ j A = 0 := (τ j).union_zero_fin _ _ (fun v _ => hv v _ (by linarith))
  have hbound : τ j (A ∪ B) ≤ 1/((i:ℝ)+1) :=
    ((τ j).add _ _).trans (by rw [hA,zero_add]; exact hB)
  refine le_trans ((τ j).mono' ?_) hbound
  filter_upwards [h.2.2 (t/2) (by linarith)] with n he
  intro hn
  change t < |z n| at hn
  split_ifs at he with hw
  · obtain ⟨l,hl⟩ := hw
    rcases lt_or_ge l (i+1) with e|e
    · have hl' : ω n < 2^(k (i+1)) := by
        rw [← hl]
        exact (label_bound hb _).2.trans_le (Nat.pow_le_pow_right (by decide) (hk e))
      apply Or.inl
      exact mem_iUnion₂.mpr ⟨ω n,Finset.mem_range.mpr hl',
        show t / 2 < |a (ω n) n| by linarith [abs_sub_abs_le_abs_sub (z n) (a (ω n) n)]⟩
    · exact Or.inr ⟨b,hb,rfl,k l,hk.monotone e,hl.symm⟩
  · rw [sub_zero] at he
    linarith

def cutoff (r : ℕ → ℝ) (k : ℕ → ℕ) (v : ℕ) := loss r (level k v)

def CanBlend : Prop :=
  ∀ (k : ℕ → ℕ), StrictMono k → ∀ (r : ℕ → ℝ), (∀ i, 0 < r i) →
    ∀ (K : Set Seq), MeasurableSet K → gamma K ≠ 0 →
      ∀ ε, ε < gamma K → ∃ (C : Set Rows), IsClosed C ∧ grid C ≠ 0 ∧
        ∀ a ∈ C, ∃ (ω : ℕ → ℕ) (P : Set ℝ), P ⊆ Ico (0:ℝ) 1 ∧ ε < unit P ∧
          ∀ b ∈ P, ∃ z ∈ K, Blend k (cutoff r k) a ω b z

theorem paste_of_blend (hD : ∀ᵐ x ∂gamma, x ∈ D) (h : CanBlend) : CanPaste := by
  intro K hK hK' hsub τ U
  choose r σ hr hs using fun i => select_test hD (U i)
  have he : 0 < gamma K := pos_iff_ne_zero.mpr hK'
  obtain ⟨ε,hε,hε'⟩ := exists_between he
  obtain ⟨k,hk,hbudget⟩ := widths r hε.ne'
  obtain ⟨C,hC,hC',hc⟩ := h k hk r hr K hK hK' ε hε'
  have hd (v) : 0 < cutoff r k v := lt_min (by linarith [hr (level k v)]) (by positivity)
  obtain ⟨a,ha,hacc⟩ := choose_rows (τ := τ) (U := fun v => (U (level k v)).val)
    (σ := σ ∘ level k) (r := r ∘ level k) (fun v => hs (level k v)) hd hC hC'
  choose ν hw hn using fun v => (hacc v).2.2
  obtain ⟨ω,P,hP,hP',hblend⟩ := hc a ha
  obtain ⟨b,hb,hg⟩ := branch_good hr ν τ ω k hP (hbudget.trans hP')
  obtain ⟨z,hz,hb'⟩ := hblend b hb
  refine ⟨z,hz,fun j => blend_van hk (hP hb) hg hb' j (fun v => (hacc v).2.1 j),?_⟩
  intro i
  have hw' := hw (label (k i) b)
  have hn' := hn (label (k i) b)
  simp only [Function.comp_apply,level_eq hk i (hP hb)] at hw' hn'
  exact hw' z (hsub hz) (blend_near hk (hP hb) hg hb' i (hr i) (by
    rw [cutoff,level_eq hk i (hP hb)]
    exact (min_le_left _ _).trans (by linarith [hr i])) hn')

/-! Uniformizing the absolute Gaussian tail, keeping its sign. -/

theorem varG_ne (n : ℕ) : varG n ≠ 0 := by
  have h := pos_log n
  apply ne_of_apply_ne (fun x : ℝ≥0 => (x:ℝ))
  simpa only [varG_eq,NNReal.coe_zero] using
    (show (2 * Real.log ((n:ℝ)+2))⁻¹ ≠ 0 by positivity)

instance univarNull (n : ℕ) : NullSingletonClass (univar n) :=
  nullSingletonClass_gaussianReal (varG_ne n)

def q (n : ℕ) (t : ℝ) := 2 * (univar n).real (Ioi t)

theorem q_pos (n : ℕ) (t : ℝ) : 0 < q n t := by
  have h : univar n (Ioi t) ≠ 0 := fun he =>
    (show volume (Ioi t) ≠ 0 by simp) (gaussianReal_absolutelyContinuous' 0 (varG_ne n) he)
  exact mul_pos (by norm_num) (ENNReal.toReal_pos h (measure_ne_top _ _))

theorem q_anti (n : ℕ) : Antitone (q n) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (measureReal_mono (Ioi_subset_Ioi h)) (by norm_num)

theorem univar_symm (n : ℕ) (t : ℝ) :
    (univar n).real (Iio (-t)) = (univar n).real (Ioi t) := by
  have hs : (univar n).map (fun x => -x) = univar n := by
    simp [univar,gaussianReal_map_neg]
  conv_lhs => rw [measureReal_def,← hs,Measure.map_apply (show Measurable (fun x : ℝ => -x) by fun_prop) measurableSet_Iio]
  rw [show (fun x : ℝ => -x) ⁻¹' Iio (-t) = Ioi t by ext; simp]
  rfl

theorem q_zero (n : ℕ) : q n 0 = 1 := by
  have hs := univar_symm n 0
  rw [neg_zero] at hs
  have h := probReal_compl_eq_one_sub (μ := univar n) (s := Ioi (0:ℝ)) measurableSet_Ioi
  rw [compl_Ioi, ← measureReal_congr Iio_ae_eq_Iic,hs] at h
  unfold q
  linarith

theorem q_cont (n : ℕ) : Continuous (q n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_const_nhds.mul ((ENNReal.tendsto_toReal (measure_ne_top (univar n) (Ioi x))).comp ?_)
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (As := fun y => Ioi y)
    _ measurableSet_Ioi (fun _ => measurableSet_Ioi)
  filter_upwards [(univar n).ae_ne x] with y hy
  rcases hy.lt_or_gt with h|h
  · filter_upwards [lt_mem_nhds h] with z hz
    simp only [mem_Ioi,not_lt.mpr hz.le,not_lt.mpr h.le]
  · filter_upwards [gt_mem_nhds h] with z hz
    simp only [mem_Ioi,h,hz]

theorem q_zero_atTop (n : ℕ) : Tendsto (q n) atTop (𝓝 0) := by
  have hm : Tendsto (fun t : ℝ => univar n (Ioi t)) atTop (𝓝 (univar n ∅)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      _ MeasurableSet.empty (fun _ => measurableSet_Ioi)
    filter_upwards with x
    filter_upwards [eventually_gt_atTop x] with t ht
    simp [not_lt.mpr ht.le]
  rw [measure_empty] at hm
  unfold q; simpa [measureReal_def,Function.comp_def] using
    (tendsto_const_nhds (x := (2:ℝ))).mul ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm)

theorem gauss_tail_integral (n : ℕ) (μ t : ℝ) :
    (gaussianReal μ (varG n)).real (Ioi t) = ∫ x in Ioi t, gaussianPDFReal μ (varG n) x := by
  rw [measureReal_def,gaussianReal_apply_eq_integral μ (varG_ne n),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

def decay (n : ℕ) (d : ℝ) := ((n:ℝ)+2) ^ (-(d^2 : ℝ))

theorem decay_pos (n : ℕ) (d : ℝ) : 0 < decay n d := by unfold decay; positivity

theorem q_shift (n : ℕ) {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) :
    q n (t+d) ≤ decay n d * q n t := by
  have he : (univar n).real (Ioi (t+d)) = (gaussianReal (-d) (varG n)).real (Ioi t) := by
    have h : (univar n).map (fun x => x-d) = gaussianReal (-d) (varG n) := by
      simp [univar,gaussianReal_map_sub_const]
    rw [measureReal_def,measureReal_def,← h,Measure.map_apply
      (show Measurable (fun x : ℝ => x-d) by fun_prop) measurableSet_Ioi]
    rw [show (fun x : ℝ => x-d) ⁻¹' Ioi t = Ioi (t+d) by ext; simp]
  unfold q
  rw [he,univar,gauss_tail_integral,gauss_tail_integral,mul_left_comm (decay n d) 2,
    ← integral_const_mul (decay n d)]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_gaussianPDFReal _ _).restrict
    ((integrable_gaussianPDFReal 0 (varG n)).const_mul (decay n d)).restrict ?_) (show (0:ℝ) ≤ 2 by norm_num)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 ≤ x := ht.trans (le_of_lt hx)
  have hl := pos_log n
  rw [gaussianPDFReal,gaussianPDFReal,sub_zero,sub_neg_eq_add,mul_left_comm (decay n d),
    decay,Real.rpow_def_of_pos (by positivity),← Real.exp_add,varG_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hx' hd) hl.le]

theorem q_strict (n : ℕ) {t u : ℝ} (ht : 0 ≤ t) (hu : t < u) : q n u < q n t := by
  have hd : 0 < u-t := sub_pos.mpr hu
  have h : decay n (u-t) < 1 := by
    rw [decay,Real.rpow_def_of_pos (by positivity),Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (pos_log n) (neg_neg_of_pos (sq_pos_of_pos hd))
  have hs := q_shift n ht hd.le
  rw [add_sub_cancel] at hs
  exact hs.trans_lt (mul_lt_of_lt_one_left (q_pos n t) h)

theorem q_lt_iff (n : ℕ) {t u : ℝ} (ht : 0 ≤ t) : q n u < q n t ↔ t < u :=
  ⟨fun h => lt_of_not_ge (fun hu => h.not_ge (q_anti n hu)),q_strict n ht⟩

theorem inv_exists (n : ℕ) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    ∃ r : ℝ, 0 ≤ r ∧ q n r = u := by
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((q_zero_atTop n).eventually (gt_mem_nhds hu.1))).exists
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc' ht (q_cont n).continuousOn
    (show u ∈ Icc (q n t) (q n 0) from ⟨he.le,(q_zero n).symm ▸ hu.2⟩)
  exact ⟨r,hr.1,hr'⟩

open scoped Classical in
def invQ (n : ℕ) (u : ℝ) := if h : u ∈ Ioc (0:ℝ) 1 then (inv_exists n h).choose else 0

theorem invQ_nonneg (n : ℕ) (u : ℝ) : 0 ≤ invQ n u := by
  unfold invQ
  split
  · rename_i h; exact (inv_exists n h).choose_spec.1
  · exact le_rfl

theorem q_invQ (n : ℕ) {u : ℝ} (h : u ∈ Ioc (0:ℝ) 1) : q n (invQ n u) = u := by
  rw [invQ,dif_pos h]
  exact (inv_exists n h).choose_spec.2

theorem invQ_gt (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    t < invQ n u ↔ 0 < u ∧ u < q n t := by
  by_cases h : u ∈ Ioc (0:ℝ) 1
  · rw [← q_lt_iff n ht,q_invQ n h]
    simp [h.1]
  rw [invQ,dif_neg h]
  exact iff_of_false (not_lt.mpr ht) (fun hu =>
    h ⟨hu.1,(hu.2.le.trans (q_anti n ht)).trans_eq (q_zero n)⟩)

theorem invQ_meas (n : ℕ) : Measurable (invQ n) := by
  apply measurable_of_Ioi
  intro t
  rcases le_or_gt 0 t with h|h
  · rw [show invQ n ⁻¹' Ioi t = Ioo 0 (q n t) by ext; exact invQ_gt n h _]
    exact measurableSet_Ioo
  · rw [show invQ n ⁻¹' Ioi t = univ by
      exact eq_univ_of_forall fun u => h.trans_le (invQ_nonneg n u)]
    exact MeasurableSet.univ

theorem q_decay {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : q n t ≤ decay n t := by
  simpa [q_zero] using q_shift n (le_refl 0) ht

theorem decay_zero {t : ℝ} (ht : 0 < t) : Tendsto (fun n => decay n t) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (sq_pos_of_pos ht)).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem q_small {t : ℝ} (ht : 0 < t) : Tendsto (fun n => q n t) atTop (𝓝 0) :=
  squeeze_zero (fun n => (q_pos n t).le) (q_decay ht.le) (decay_zero ht)

theorem q_range (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : q n t ∈ Ioc (0:ℝ) 1 :=
  ⟨q_pos n t,(q_anti n ht).trans_eq (q_zero n)⟩

theorem q_apply_iff (n : ℕ) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) (x : ℝ) :
    q n |x| < u ↔ invQ n u < |x| := by
  rw [← q_lt_iff n (invQ_nonneg n u),q_invQ n hu]

def signB (x : ℝ) : Bool := if 0 ≤ x then true else false
theorem signB_meas : Measurable signB :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

def decode (n : ℕ) (s : Bool) (u : ℝ) := if s then invQ n u else -(invQ n u)
theorem decode_abs (n : ℕ) (s : Bool) (u : ℝ) : |decode n s u| = invQ n u := by
  cases s <;> simp [decode,abs_of_nonneg (invQ_nonneg n u)]

theorem decode_meas {Ω : Type} [MeasurableSpace Ω] (n : ℕ) {s : Ω → Bool} {u : Ω → ℝ}
    (hs : Measurable s) (hu : Measurable u) :
    Measurable (fun x => decode n (s x) (u x)) :=
  Measurable.ite (hs (measurableSet_singleton true)) ((invQ_meas _).comp hu)
    (((invQ_meas _).comp hu).neg)

def Flat {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (S : Ω → Bool) (U : Ω → ℝ) :=
  ∀ s : Bool, ∀ t ∈ Icc (0:ℝ) 1, μ.real {x | S x = s ∧ 0 < U x ∧ U x < t} = t/2

theorem flat_raw (n : ℕ) : Flat (univar n) signB (fun x => q n |x|) := by
  intro s t ht
  rcases ht.1.eq_or_lt with he|hp
  · subst t
    simp [q_pos,show ∀ x : ℝ, ¬ q n |x| < 0 from fun x => not_lt.mpr (q_pos n _).le]
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨hp,ht.2⟩
  have h := q_invQ n ht'
  have hbase : (univar n).real (Ioi (invQ n t)) = t / 2 := by unfold q at h; linarith
  have hn := invQ_nonneg n t
  cases s
  · rw [← hbase,← univar_symm]
    congr 1
    ext x
    simp only [mem_ofPred,signB,q_pos,true_and,q_apply_iff n ht',mem_Iio]
    split
    · simp [show ¬ x < -invQ n t by linarith]
    · rename_i hx; simp [abs_of_neg (lt_of_not_ge hx),lt_neg]
  · rw [← hbase]
    congr 1
    ext x
    simp only [mem_ofPred,signB,q_pos,true_and,q_apply_iff n ht',mem_Ioi]
    split
    · rename_i hx; simp [abs_of_nonneg hx]
    · simp [show ¬ invQ n t < x by linarith]

theorem q_abs (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (univar n).real {x | t < |x|} = q n t := by
  rw [show {x : ℝ | t < |x|} = Ioi t ∪ Iio (-t) by ext; simp [lt_abs,lt_neg]]
  rw [measureReal_union (disjoint_left.mpr fun x hx h =>
    (by have hx' : t < x := hx; have h' : x < -t := h; linarith)) measurableSet_Iio,
    univar_symm,q,two_mul]

theorem flat_law {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Bool} {U : Ω → ℝ} (n : ℕ) (hs : Measurable S) (hu : Measurable U)
    (h : Flat μ S U) : μ.map (fun x => decode n (S x) (U x)) = univar n := by
  let f := fun x => decode n (S x) (U x)
  have hf : Measurable f := decode_meas n hs hu
  have hpos {t : ℝ} (ht : 0 ≤ t) : (μ.map f).real (Ioi t) = q n t/2 := by
    rw [measureReal_def,Measure.map_apply hf measurableSet_Ioi,← h true _ (Ioc_subset_Icc_self (q_range n ht))]
    have he : f ⁻¹' Ioi t = {x | S x = true ∧ 0 < U x ∧ U x < q n t} := by
      ext x
      have hn := invQ_nonneg n (U x)
      cases he : S x <;> simp [f,he,decode,invQ_gt n ht,show ¬ t < -invQ n (U x) by linarith]
    rw [he]
    rfl
  have hneg {t : ℝ} (ht : 0 ≤ t) : (μ.map f).real (Iio (-t)) = q n t/2 := by
    rw [measureReal_def,Measure.map_apply hf measurableSet_Iio,← h false _ (Ioc_subset_Icc_self (q_range n ht))]
    have he : f ⁻¹' Iio (-t) = {x | S x = false ∧ 0 < U x ∧ U x < q n t} := by
      ext x
      have hn := invQ_nonneg n (U x)
      cases he : S x <;> simp [f,he,decode,invQ_gt n ht,show ¬ invQ n (U x) < -t by linarith]
    rw [he]
    rfl
  have : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  apply Measure.ext_of_Iic
  intro t
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μ.map f).real (Iic t) = (univar n).real (Iic t)
  rcases le_or_gt 0 t with ht|ht
  · rw [← compl_Ioi,probReal_compl_eq_one_sub measurableSet_Ioi,
      probReal_compl_eq_one_sub measurableSet_Ioi,hpos ht,q]
    ring
  · let c := -t
    have hc : 0 < c := neg_pos.mpr ht
    rw [show t = -c from (neg_neg t).symm,← measureReal_congr
      (μ := univar n) Iio_ae_eq_Iic,univar_symm,show (univar n).real (Ioi c) = q n c / 2 by
        unfold q; ring]
    refine le_antisymm ?_ ((hneg hc.le).symm.trans_le (measureReal_mono Iio_subset_Iic_self))
    apply ge_of_tendsto (((q_cont n).continuousWithinAt
      (x := c) (s := Iio c)).tendsto.div_const 2)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hc)] with x hx hx'
    rw [← hneg (show 0 ≤ x from le_of_lt hx')]
    exact measureReal_mono (Iic_subset_Iio.mpr (neg_lt_neg hx))

theorem gamma_D : ∀ᵐ x ∂gamma, x ∈ D := by
  let A (n : ℕ) := {x : Seq | 2 < |x n|}
  have hu (n : ℕ) : gamma (A n) ≤ ENNReal.ofReal (1 / (((n:ℝ)+2)^4)) := by
    have h : gamma (A n) = univar n {x | 2 < |x|} := by
      rw [← Measure.infinitePi_map_eval univar n,Measure.map_apply
        (show Measurable (fun x : Seq => x n) from measurable_pi_apply n)
        (show MeasurableSet {x : ℝ | 2 < |x|} from measurableSet_lt measurable_const measurable_id.abs)]
      rfl
    rw [h,← ENNReal.ofReal_toReal (measure_ne_top _ _),← measureReal_def,
      q_abs n (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    refine (q_decay (by norm_num : (0:ℝ) ≤ 2) n).trans ?_
    rw [decay,Real.rpow_neg (by positivity),show ((2:ℝ)^2) = (4:ℕ) by norm_num,Real.rpow_natCast,
      one_div]
  have hsum : Summable fun n : ℕ => 1/(((n:ℝ)+2)^4) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4))
  have ha : ∑' i, gamma (A i) ≠ ∞ :=
    ne_top_of_le_ne_top (hsum.tsum_ofReal_ne_top) (ENNReal.tsum_le_tsum hu)
  filter_upwards [ae_eventually_notMem ha] with x hx
  exact hx.mono fun _ hn => le_of_not_gt hn

def raw (n : ℕ) (s : Bool) (t : ℝ) := {x | signB x = s ∧ q n |x| < t}

theorem raw_meas (n : ℕ) (s : Bool) (t : ℝ) : MeasurableSet (raw n s t) :=
  (signB_meas (measurableSet_singleton s)).inter
    (measurableSet_lt ((q_cont n).measurable.comp measurable_id.abs) measurable_const)

theorem raw_prob (n : ℕ) (s : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (univar n).real (raw n s t) = t / 2 := by
  simpa [raw,q_pos] using flat_raw n s t ht

theorem raw_ext (n : ℕ) (s : Bool) (t : ℝ) :
    (univar n).real (raw n s t) = min (max t 0) 1 / 2 := by
  rcases le_or_gt t 0 with h|h
  · have he : raw n s t = ∅ := eq_empty_of_forall_notMem fun x hx =>
      (q_pos n _).not_ge (hx.2.le.trans h)
    simp [he,h]
  rw [max_eq_left h.le]
  rcases le_or_gt t 1 with h'|h'
  · rw [min_eq_left h',raw_prob _ _ ⟨h.le,h'⟩]
  rw [min_eq_right h'.le,← raw_prob n s (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp)]
  apply measureReal_congr
  filter_upwards [(univar n).ae_ne 0] with x hx
  have h1 : q n |x| < 1 := (q_strict n le_rfl (abs_pos.mpr hx)).trans_eq (q_zero n)
  change (signB x = s ∧ q n |x| < t) = (signB x = s ∧ q n |x| < 1)
  simp [h1,h1.trans h']

theorem raw_null (n : ℕ) (b : ℝ) : ∀ᵐ x ∂univar n, q n |x| ≠ b := by
  filter_upwards [(univar n).ae_ne (invQ n b),(univar n).ae_ne (-invQ n b)] with x hx hy
  intro eq
  have hb : b ∈ Ioc (0:ℝ) 1 := eq ▸ q_range n (abs_nonneg _)
  have he := q_invQ n hb
  have he' : |x| = invQ n b := by
    rcases lt_trichotomy |x| (invQ n b) with h|h|h
    · linarith [q_strict n (abs_nonneg x) h]
    · exact h
    · linarith [q_strict n (invQ_nonneg n b) h]
  rcases le_or_gt 0 x with h|h
  · exact hx ((abs_of_nonneg h).symm.trans he')
  · rw [abs_of_neg h] at he'
    exact hy (by linarith)

/-! To prove the first ideal proper, rotate a common uniform tail by
a real parameter. Distinct rotations have eventually disjoint high sets.
The inverse tail at zero was defined to be zero, not an infinite value. -/
def spin (b u : ℝ) := if u < b then u + 1 - b else u - b

theorem spin_meas {Ω : Type} [MeasurableSpace Ω] {b u : Ω → ℝ} (hb : Measurable b)
    (hu : Measurable u) : Measurable (fun x => spin (b x) (u x)) :=
  Measurable.ite (measurableSet_lt hu hb) ((hu.add_const _).sub hb) (hu.sub hb)

theorem flat_spin (n : ℕ) {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1) :
    Flat (univar n) signB (fun x => spin b (q n |x|)) := by
  intro s t ht
  have h0 := hb.1
  have h1 := hb.2
  have ht0 := ht.1
  have ht1 := ht.2
  have he : {x | signB x = s ∧ 0 < spin b (q n |x|) ∧ spin b (q n |x|) < t} =ᵐ[univar n]
      (raw n s (b+t-1) ∪ (raw n s (b+t) \ raw n s b) : Set ℝ) := by
    filter_upwards [raw_null n b] with x hx
    have hq := q_pos n |x|
    change (signB x = s ∧ 0 < spin b (q n |x|) ∧ spin b (q n |x|) < t) =
      ((signB x = s ∧ q n |x| < b+t-1) ∨ ((signB x = s ∧ q n |x| < b+t) ∧ ¬(signB x = s ∧ q n |x| < b)))
    unfold spin
    split <;> grind
  have hd : Disjoint (raw n s (b+t-1)) (raw n s (b+t) \ raw n s b) := by
    apply disjoint_left.mpr
    rintro x ⟨hx,h⟩ ⟨_,he'⟩
    exact he' ⟨hx,by linarith⟩
  have hs : raw n s b ⊆ raw n s (b+t) := fun x hx => ⟨hx.1,hx.2.trans_le (by linarith)⟩
  rw [measureReal_congr he,measureReal_union hd ((raw_meas _ _ _).diff (raw_meas _ _ _)),
    measureReal_sdiff hs (raw_meas _ _ _),raw_ext,raw_ext,raw_prob n s (Ico_subset_Icc_self hb)]
  rcases le_or_gt (b+t) 1 with h|h
  · rw [max_eq_right (by linarith : b+t-1 ≤ 0),max_eq_left (by linarith : 0 ≤ b+t),
      min_eq_left h,min_eq_left (by norm_num : (0:ℝ) ≤ 1)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ b+t-1),max_eq_left (by linarith : 0 ≤ b+t),
      min_eq_right h.le,min_eq_left (by linarith : b+t-1 ≤ 1)]
    ring

def rotation (b : ℝ) (x : Seq) : Seq :=
  fun n => decode n (signB (x n)) (spin b (q n |x n|))

theorem rotation_meas {Ω : Type} [MeasurableSpace Ω] {b : Ω → ℝ} {x : Ω → Seq}
    (hb : Measurable b) (hx : Measurable x) : Measurable fun y => rotation (b y) (x y) := by
  apply measurable_pi_lambda
  intro n
  have h := (measurable_pi_apply n).comp hx
  exact decode_meas n (signB_meas.comp h) (spin_meas hb ((q_cont n).measurable.comp h.abs))

theorem rotation_law {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1) : gamma.map (rotation b) = gamma := by
  let f (n : ℕ) (x : ℝ) := decode n (signB x) (spin b (q n |x|))
  have hu (n : ℕ) : Measurable fun x : ℝ => spin b (q n |x|) :=
    spin_meas measurable_const ((q_cont n).measurable.comp measurable_id.abs)
  have hf (n : ℕ) : Measurable (f n) := decode_meas n signB_meas (hu n)
  have he (n : ℕ) : (univar n).map (f n) = univar n := flat_law n signB_meas (hu n) (flat_spin n hb)
  exact (Measure.infinitePi_map_pi univar hf).trans (by simp_rw [he]; rfl)

theorem spin_disjoint {b c : ℝ} (hb : b ∈ Ico (0:ℝ) 1) (hc : c ∈ Ico (0:ℝ) 1)
    (h : b < c) (x : Seq) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, n ∈ high (rotation b x) t → n ∉ high (rotation c x) t := by
  have hb0 := hb.1
  have hc1 := hc.2
  filter_upwards [(q_small ht).eventually (gt_mem_nhds (sub_pos.mpr h)),
    (q_small ht).eventually (gt_mem_nhds (by linarith : 0 < 1+b-c))] with n h1 h2
  intro h' h''
  change t < |decode n _ _| at h' h''
  rw [decode_abs,invQ_gt n ht.le] at h' h''
  unfold spin at h' h''
  split_ifs at h' h'' <;> linarith

theorem spin_finite (ν : Test) (x : Seq) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    {b ∈ Ico (0:ℝ) 1 | r ≤ ν (high (rotation b x) t)}.Finite := by
  classical
  by_contra h
  obtain ⟨k,hk⟩ := exists_nat_gt (1/r)
  obtain ⟨s,hsub,hcard⟩ := Set.Infinite.exists_subset_card_eq h k
  let A (b : s) := high (rotation b.val x) t
  have hL : light A 1 := by
    have hE : ∀ᶠ n in atTop, ∀ i j : s, n ∈ A i → n ∈ A j → i = j := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      have hi := (hsub i.property).1
      have hj := (hsub j.property).1
      rcases lt_trichotomy i.val j.val with e|e|e
      · filter_upwards [spin_disjoint hi hj e x ht] with n hn
        exact fun u v => (hn u v).elim
      · exact Eventually.of_forall fun _ _ _ => Subtype.ext e
      · filter_upwards [spin_disjoint hj hi e x ht] with n hn
        exact fun u v => (hn v u).elim
    filter_upwards [hE] with n hn
    exact ncard_le_one_iff_subsingleton.mpr fun i hi j hj => hn i j hi hj
  have hle : (k:ℝ)*r ≤ 1 := calc
    _ = ∑ _b : s, r := by simp [hcard]
    _ ≤ ∑ b : s, ν (A b) := Finset.sum_le_sum fun b _ => (hsub b.property).2
    _ ≤ 1 := by simpa using ν.lim _ _ hL
  exact (div_lt_iff₀ hr).mp hk |>.not_ge hle

theorem van_rotation (ν : Test) (x : Seq) :
    ∀ᵐ b ∂unit, van ν (rotation b x) := by
  let bad (i j : ℕ) :=
    {b ∈ Ico (0:ℝ) 1 | 1/((j:ℝ)+1) ≤ ν (high (rotation b x) (1/((i:ℝ)+1)))}
  have : NullSingletonClass unit := ⟨unit_single⟩
  have hz (i j : ℕ) : unit (bad i j) = 0 :=
    (spin_finite ν x (by positivity) (by positivity)).countable.measure_zero _
  have h : ∀ᵐ b ∂unit, ∀ i j, b ∉ bad i j := by
    simp only [ae_all_iff]
    intro i j
    simpa only [ae_iff,not_not,ofPred_mem_eq] using hz i j
  filter_upwards [unit_mem,h] with b hb hn
  intro d hd
  refine le_antisymm ?_ (ν.pos _)
  by_contra! hp
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt hd
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hp
  exact hn i j ⟨hb,hj.le.trans (ν.mono fun n h => hi.trans h)⟩

theorem small_proper : NeBot (SmallLaw gamma) := by
  constructor
  intro he
  have h : ∀ᶠ _x in SmallLaw gamma, False := by rw [he]; simp
  obtain ⟨τ,hτ⟩ := adjoin_out h
  obtain ⟨T,hsub,hT,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hτ)
  have hm : ∀ᵐ x ∂gamma, ∀ᵐ b ∂unit, rotation b x ∉ T := by
    apply (Measure.ae_ae_comm (p := fun b x => rotation b x ∉ T)
      ((rotation_meas measurable_fst measurable_snd) hT.compl)).mp
    filter_upwards [unit_mem] with b hb
    apply (ae_map_iff (rotation_meas measurable_const measurable_id).aemeasurable hT.compl).mp
    change ∀ᵐ y ∂gamma.map (rotation b), y ∉ T
    rw [rotation_law hb]
    simpa only [ae_iff,mem_compl_iff,not_not,ofPred_mem_eq] using hz
  obtain ⟨x,hx⟩ := hm.exists
  have hv : ∀ᵐ b ∂unit, ∀ i, van (τ i) (rotation b x) :=
    ae_all_iff.mpr fun i => van_rotation (τ i) x
  obtain ⟨b,hb,hv'⟩ := (hx.and hv).exists
  exact hb (hsub fun h' => h' hv')

/-! A finite proposal window growing at a sufficiently slow rate. -/
def Budget (n m : ℕ) (d : ℕ → ℝ) := ∑ v ∈ Finset.Icc 1 m, q n (d v) ≤ 1/2

def Tight (n m : ℕ) := ((m:ℝ)+2)*decay n (1/((m:ℝ)+1)) < 1

open scoped Classical in
def width (d : ℕ → ℝ) (n : ℕ) :=
  Nat.findGreatest (fun m => Budget n m d ∧ Tight n m) n

theorem width_any {d : ℕ → ℝ} (hd : ∀ v, 0 < d v) (m : ℕ) :
    ∀ᶠ n in atTop, Budget n m d ∧ Tight n m ∧ m ≤ n := by
  have ht := (decay_zero (by positivity : 0 < 1/((m:ℝ)+1))).const_mul ((m:ℝ)+2)
  rw [mul_zero] at ht
  have hb := tendsto_finsetSum (Finset.Icc 1 m) (fun v _ => q_small (hd v))
  simp only [Finset.sum_const_zero] at hb
  exact (hb.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    ((ht.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop _))

theorem width_top {d : ℕ → ℝ} (hd : ∀ v, 0 < d v) : Tendsto (width d) atTop atTop := by
  classical
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [width_any hd m] with n hn
  exact Nat.le_findGreatest hn.2.2 ⟨hn.1,hn.2.1⟩

theorem width_budget (d : ℕ → ℝ) (n : ℕ) : Budget n (width d n) d := by
  classical
  by_cases h : ∃ m ≤ n, Budget n m d ∧ Tight n m
  · obtain ⟨m,hm,he⟩ := h
    exact (Nat.findGreatest_spec (P := fun j => Budget n j d ∧ Tight n j) hm he).1
  have hw : width d n = 0 := Nat.findGreatest_eq_zero_iff.mpr (fun i _ hi e => h ⟨i,hi,e⟩)
  rw [hw]
  simp [Budget]

theorem width_gap {d : ℕ → ℝ} (hd : ∀ v, 0 < d v) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
      ((width d n:ℝ)+2) * q n (t+δ) < q n t := by
  classical
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat.comp (width_top hd)).eventually
    (gt_mem_nhds hδ)
  filter_upwards [width_any hd 0,h] with n hn hδ'
  intro t ht
  let m := width d n
  let δ' := 1/((m:ℝ)+1)
  have h' : Tight n m := (Nat.findGreatest_spec
    (P := fun j => Budget n j d ∧ Tight n j) hn.2.2 ⟨hn.1,hn.2.1⟩).2
  calc
    _ ≤ ((m:ℝ)+2)*q n (t+δ') := mul_le_mul_of_nonneg_left
      (q_anti n (add_le_add_right (le_of_lt hδ') t)) (by positivity)
    _ ≤ ((m:ℝ)+2)*(decay n δ' * q n t) := mul_le_mul_of_nonneg_left
      (q_shift n ht (by unfold δ'; positivity)) (by positivity)
    _ < _ := by rw [← mul_assoc]; exact mul_lt_of_lt_one_left (q_pos n t) h'

def colLaw (n : ℕ) := Measure.infinitePi (fun _ : ℕ => univar n)
instance colLawProb (n : ℕ) : IsProbabilityMeasure (colLaw n) := by
  unfold colLaw; infer_instance

def columnSet (n : ℕ) (A : Set ℝ) : Set Seq := {x | x n ∈ A}
def rectangle (s : Finset ℕ) (A : ℕ → Set ℝ) : Set Seq := {x | ∀ i ∈ s, x i ∈ A i}

theorem column_prob (n v : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    (colLaw n).real (columnSet v A) = (univar n).real A := by
  have h : (colLaw n).map (fun x : Seq => x v) = univar n :=
    Measure.infinitePi_map_eval (fun _ : ℕ => univar n) v
  rw [measureReal_def,measureReal_def,← h,Measure.map_apply
    (show Measurable (fun x : Seq => x v) from measurable_pi_apply v) hA]
  rfl

theorem rect_prob (n : ℕ) (s : Finset ℕ) (A : ℕ → Set ℝ) (hA : ∀ v, MeasurableSet (A v)) :
    (colLaw n).real (rectangle s A) = ∏ v ∈ s, (univar n).real (A v) := by
  change (colLaw n ((s : Set ℕ).pi A)).toReal = _
  rw [colLaw,Measure.infinitePi_pi _ (fun i _ => hA i),ENNReal.toReal_prod]
  rfl

theorem rect_add (n : ℕ) {s : Finset ℕ} {v : ℕ} (hv : v ∉ s)
    {A : ℕ → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) {B : Set ℝ} (hB : MeasurableSet B) :
    (colLaw n).real (rectangle s A ∩ columnSet v B) =
      (colLaw n).real (rectangle s A) * (univar n).real B := by
  let A' := fun i => if i = v then B else A i
  have hA' (i) : MeasurableSet (A' i) := by unfold A'; split; exact hB; exact hA i
  have he : rectangle s A ∩ columnSet v B = rectangle (insert v s) A' := by
    ext x
    change ((∀ i ∈ s, x i ∈ A i) ∧ x v ∈ B) ↔ ∀ i ∈ insert v s, x i ∈ A' i
    simp only [A',Finset.forall_mem_insert,if_true]
    exact ⟨fun h => ⟨h.2,fun i hi => by rw [if_neg (ne_of_mem_of_not_mem hi hv)]; exact h.1 i hi⟩,
      fun h => ⟨fun i hi => by simpa [ne_of_mem_of_not_mem hi hv] using h.2 i hi,h.1⟩⟩
  rw [he,rect_prob _ _ _ hA',rect_prob _ _ _ hA,Finset.prod_insert hv,mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [A',ne_of_mem_of_not_mem hi hv]
  · simp [A']

/-! Single-column proposal events and the probability of remaining eligible. -/
def front (d : ℕ → ℝ) (v : ℕ) : Set Seq :=
  rectangle (Finset.Ico 1 v) (fun i => {t | |t| ≤ d i})

def win (d : ℕ → ℝ) (v : ℕ) : Set Seq :=
  front d v ∩ columnSet v {t | d v < |t|}

theorem front_meas (d : ℕ → ℝ) (v : ℕ) : MeasurableSet (front d v) := by
  exact MeasurableSet.pi (Finset.countable_toSet (Finset.Ico 1 v))
    fun i _ => measurableSet_le measurable_id.abs measurable_const

theorem win_meas (d : ℕ → ℝ) (v : ℕ) : MeasurableSet (win d v) :=
  (front_meas d v).inter (measurableSet_lt measurable_const (measurable_pi_apply v).abs)

theorem win_unique {d : ℕ → ℝ} {v w : ℕ} (hv : 0 < v) (hw : 0 < w) {x : Seq}
    (h : x ∈ win d v) (h' : x ∈ win d w) : v = w := by
  rcases lt_trichotomy v w with e|e|e
  · exact False.elim (not_le.mpr (show d v < |x v| from h.2) (h'.1 v (Finset.mem_Ico.mpr ⟨hv,e⟩)))
  · exact e
  · exact False.elim (not_le.mpr (show d w < |x w| from h'.2) (h.1 w (Finset.mem_Ico.mpr ⟨hw,e⟩)))

def weight (n : ℕ) (d : ℕ → ℝ) (v : ℕ) := (colLaw n).real (front d v)

theorem weight_pos (n : ℕ) (d : ℕ → ℝ) (v : ℕ) : 0 ≤ weight n d v :=
  measureReal_nonneg

theorem weight_le (n : ℕ) (d : ℕ → ℝ) (v : ℕ) : weight n d v ≤ 1 :=
  measureReal_le_one

theorem weight_lb {n m v : ℕ} {d : ℕ → ℝ} (hd : ∀ w, 0 < d w)
    (hb : Budget n m d) (hv : v ≤ m) : 1/2 ≤ weight n d v := by
  let E (w : ℕ) := columnSet w {x | d w < |x|}
  have h : (colLaw n).real (front d v)ᶜ ≤ 1/2 := calc
    _ ≤ (colLaw n).real (⋃ i ∈ Finset.Icc 1 m, E i) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      change ¬∀ i ∈ Finset.Ico 1 v, |x i| ≤ d i at hx
      push Not at hx
      obtain ⟨i,hi,he⟩ := hx
      obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
      exact mem_iUnion₂.mpr ⟨i,Finset.mem_Icc.mpr ⟨h1,h2.le.trans hv⟩,he⟩
    _ ≤ ∑ i ∈ Finset.Icc 1 m, (colLaw n).real (E i) := measureReal_biUnion_finset_le _ _
    _ = ∑ i ∈ Finset.Icc 1 m, q n (d i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (column_prob _ _ (show MeasurableSet {x : ℝ | d i < |x|} from
        measurableSet_lt measurable_const measurable_id.abs)).trans (q_abs n (hd _).le)
    _ ≤ _ := hb
  rw [probReal_compl_eq_one_sub (front_meas _ _)] at h
  unfold weight
  linarith

theorem front_prob (n : ℕ) (d : ℕ → ℝ) (v : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (colLaw n).real (front d v ∩ columnSet v B) = weight n d v * (univar n).real B :=
  rect_add _ (by simp : v ∉ Finset.Ico 1 v)
    (fun i => show MeasurableSet {t : ℝ | |t| ≤ d i} from
      measurableSet_le measurable_id.abs measurable_const) hB

theorem win_prob (n : ℕ) {d : ℕ → ℝ} (hd : ∀ w, 0 < d w) (v : ℕ) :
    (colLaw n).real (win d v) = weight n d v * q n (d v) := by
  rw [win,front_prob _ _ _ (show MeasurableSet {x : ℝ | d v < |x|} from
    measurableSet_lt measurable_const measurable_id.abs),q_abs _ (hd v).le]

theorem win_zero_prob (n : ℕ) (d : ℕ → ℝ) {v : ℕ} (hv : 0 < v)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (colLaw n).real (win d v ∩ columnSet 0 B) =
      (colLaw n).real (win d v) * (univar n).real B := by
  let A (i : ℕ) : Set ℝ := if i = v then {t | d v < |t|} else {t | |t| ≤ d i}
  have ha (i) : MeasurableSet (A i) := by
    unfold A
    split
    · exact measurableSet_lt measurable_const measurable_id.abs
    · exact measurableSet_le measurable_id.abs measurable_const
  have he : win d v = rectangle (insert v (Finset.Ico 1 v)) A := by
    ext x
    change ((∀ i ∈ Finset.Ico 1 v, |x i| ≤ d i) ∧ d v < |x v|) ↔
      ∀ i ∈ insert v (Finset.Ico 1 v), x i ∈ A i
    rw [Finset.forall_mem_insert]
    exact ⟨fun h => ⟨by simpa [A] using h.2,fun i hi => by
      simpa [A,(Finset.mem_Ico.mp hi).2.ne] using h.1 i hi⟩,
      fun h => ⟨fun i hi => by simpa [A,(Finset.mem_Ico.mp hi).2.ne] using h.2 i hi,
        by simpa [A] using h.1⟩⟩
  rw [he]
  exact rect_add _ (by simp [hv.ne]) ha hB

def colored (n : ℕ) (d : ℕ → ℝ) (v : ℕ) (s : Bool) (t : ℝ) :=
  win d v ∩ columnSet v (raw n s t)

theorem colored_prob (n : ℕ) {d : ℕ → ℝ} (hd : ∀ w, 0 < d w) (v : ℕ)
    (s : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (colLaw n).real (colored n d v s t) = weight n d v * (min t (q n (d v)) / 2) := by
  have he : colored n d v s t = front d v ∩ columnSet v (raw n s (min t (q n (d v)))) := by
    ext x
    change ((x ∈ front d v ∧ d v < |x v|) ∧ signB (x v) = s ∧ q n |x v| < t) ↔
      (x ∈ front d v ∧ signB (x v) = s ∧ q n |x v| < min t (q n (d v)))
    rw [lt_min_iff,q_lt_iff n (hd v).le]
    tauto
  rw [he,front_prob _ _ _ (raw_meas _ _ _),raw_prob _ _
    ⟨le_min ht.1 (q_pos n _).le,(min_le_left _ _).trans ht.2⟩]

open scoped Classical in
def winner (d : ℕ → ℝ) (m : ℕ) (x : Seq) :=
  if h : ∃ v ∈ Finset.Icc 1 m, x ∈ win d v then h.choose else 0

theorem winner_spec {d : ℕ → ℝ} {m : ℕ} {x : Seq}
    (hw : winner d m x ≠ 0) :
    winner d m x ∈ Finset.Icc 1 m ∧ x ∈ win d (winner d m x) := by
  unfold winner at *
  split <;> rename_i h
  · exact h.choose_spec
  · exact False.elim (hw (dif_neg h))

theorem winner_of {d : ℕ → ℝ} {m v : ℕ} {x : Seq} (hv : v ∈ Finset.Icc 1 m)
    (hx : x ∈ win d v) : winner d m x = v := by
  have h : ∃ w ∈ Finset.Icc 1 m, x ∈ win d w := ⟨v,hv,hx⟩
  rw [winner,dif_pos h]
  exact win_unique (Finset.mem_Icc.mp h.choose_spec.1).1
    (Finset.mem_Icc.mp hv).1 h.choose_spec.2 hx

theorem winner_meas (d : ℕ → ℝ) (m : ℕ) : Measurable (winner d m) := by
  apply measurable_to_countable'
  intro v
  by_cases h : v ∈ Finset.Icc 1 m
  · have hv : 0 < v := (Finset.mem_Icc.mp h).1
    have he : winner d m ⁻¹' {v} = win d v := by
      ext x
      change winner d m x = v ↔ _
      exact ⟨fun e => e ▸ (winner_spec (e.trans_ne hv.ne')).2,winner_of h⟩
    rw [he]
    exact win_meas _ _
  by_cases h0 : v = 0
  · subst v
    have he : winner d m ⁻¹' {0} = (⋃ j ∈ Finset.Icc 1 m, win d j)ᶜ := by
      ext x
      change winner d m x = 0 ↔ ¬ x ∈ ⋃ j ∈ Finset.Icc 1 m, win d j
      rw [mem_iUnion₂]
      constructor
      · rintro e ⟨j,hj,he'⟩
        have : 0 < j := (Finset.mem_Icc.mp hj).1
        exact this.ne (e.symm.trans (winner_of hj he'))
      · exact fun hn => by_contra fun ha => hn ⟨_,(winner_spec ha).1,(winner_spec ha).2⟩
    rw [he]
    exact (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => win_meas d i).compl
  have he : winner d m ⁻¹' {v} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    change winner d m x = v at hx
    exact h (hx ▸ (winner_spec (hx.trans_ne h0)).1)
  rw [he]
  exact MeasurableSet.empty

def pick (d : ℕ → ℝ) (m : ℕ) (S : Finset ℕ) : Set Seq :=
  {x | winner d m x ∈ S}

theorem pick_meas (d : ℕ → ℝ) (m : ℕ) (S : Finset ℕ) : MeasurableSet (pick d m S) :=
  (winner_meas _ _) (S.countable_toSet.measurableSet)

theorem win_disj {m : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (d : ℕ → ℝ) :
    (S : Set ℕ).PairwiseDisjoint (win d) := by
  intro i hi j hj h
  exact disjoint_left.mpr fun _ hx hy => h (win_unique (Finset.mem_Icc.mp (hS hi)).1
    (Finset.mem_Icc.mp (hS hj)).1 hx hy)

theorem pick_iff {m : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m)
    (d : ℕ → ℝ) (x : Seq) :
    x ∈ pick d m S ↔ ∃ v ∈ S, x ∈ win d v := by
  constructor
  · intro h
    have hv : 0 < winner d m x := (Finset.mem_Icc.mp (hS h)).1
    exact ⟨winner d m x,h,(winner_spec hv.ne').2⟩
  · rintro ⟨v,hv,he⟩
    change winner d m x ∈ S
    rw [winner_of (hS hv) he]
    exact hv

/- A branch uses only the winning labels in S. Its subdistribution
function for the uncalibrated tail variable is mix, with mass mix 1. -/
def mix (n : ℕ) (d : ℕ → ℝ) (S : Finset ℕ) (u : ℝ) :=
  ∑ v ∈ S, weight n d v * min u (q n (d v))

theorem mix_cont (n : ℕ) (d : ℕ → ℝ) (S : Finset ℕ) : Continuous (mix n d S) := by
  unfold mix
  fun_prop

theorem mix_mono (n : ℕ) (d : ℕ → ℝ) (S : Finset ℕ) : Monotone (mix n d S) :=
  fun _ _ h => Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (min_le_min_right _ h) (weight_pos n d v)

theorem mix_zero (n : ℕ) (d : ℕ → ℝ) (S : Finset ℕ) : mix n d S 0 = 0 := by
  exact Finset.sum_eq_zero fun v _ => by rw [min_eq_left (q_pos n _).le,mul_zero]

theorem mix_one (n : ℕ) {d : ℕ → ℝ} (hd : ∀ v, 0 < d v) (S : Finset ℕ) :
    mix n d S 1 = ∑ v ∈ S, weight n d v * q n (d v) :=
  Finset.sum_congr rfl fun v _ => by rw [min_eq_right (q_range n (hd v).le).2]

theorem mix_le {n m : ℕ} {d : ℕ → ℝ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 m) (hb : Budget n m d) : mix n d S 1 ≤ 1/2 := calc
  _ ≤ ∑ v ∈ S, q n (d v) := Finset.sum_le_sum fun v _ => calc
      _ ≤ weight n d v * q n (d v) := mul_le_mul_of_nonneg_left (min_le_right _ _) (weight_pos _ _ _)
      _ ≤ _ := mul_le_of_le_one_left (q_pos n _).le (weight_le n d v)
  _ ≤ ∑ v ∈ Finset.Icc 1 m, q n (d v) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => (q_pos n _).le)
  _ ≤ _ := hb

theorem mix_bound {n m : ℕ} {d : ℕ → ℝ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 m) {u : ℝ} (hu : 0 ≤ u) : mix n d S u ≤ m * u := by
  have hcard : S.card ≤ m := by simpa [Nat.card_Icc] using Finset.card_le_card hS
  calc
    _ ≤ ∑ _v ∈ S, u := Finset.sum_le_sum fun v _ => calc
      _ ≤ weight n d v * u := mul_le_mul_of_nonneg_left (min_le_left _ _) (weight_pos _ _ _)
      _ ≤ _ := mul_le_of_le_one_left hu (weight_le n d v)
    _ ≤ _ := by rw [Finset.sum_const,nsmul_eq_mul]; gcongr

theorem mix_lb {n m v : ℕ} {d : ℕ → ℝ} {S : Finset ℕ}
    (hd : ∀ w, 0 < d w) (hS : S ⊆ Finset.Icc 1 m) (hb : Budget n m d) (hv : v ∈ S)
    {u : ℝ} (hu : 0 ≤ u) (he : u ≤ q n (d v)) : u / 2 ≤ mix n d S u := by
  calc
    _ = (1/2:ℝ)*u := by ring
    _ ≤ weight n d v * min u (q n (d v)) := by
      rw [min_eq_left he]
      exact mul_le_mul_of_nonneg_right (weight_lb hd hb (Finset.mem_Icc.mp (hS hv)).2) hu
    _ ≤ _ := Finset.single_le_sum (f := fun w => weight n d w * min u (q n (d w)))
      (fun w _ => mul_nonneg (weight_pos _ _ _) (le_min hu (q_pos n _).le)) hv

theorem mix_iff {n m v : ℕ} {d : ℕ → ℝ} {S : Finset ℕ}
    (hd : ∀ w, 0 < d w) (hS : S ⊆ Finset.Icc 1 m) (hb : Budget n m d) (hv : v ∈ S)
    {u : ℝ} (he : u < q n (d v)) (z : ℝ) : mix n d S u < mix n d S z ↔ u < z := by
  refine ⟨fun h => lt_of_not_ge (fun h' => h.not_ge (mix_mono n d S h')), fun h => ?_⟩
  apply Finset.sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left (min_le_min_right _ h.le) (weight_pos n d i)
  · refine ⟨v,hv,mul_lt_mul_of_pos_left ?_
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (weight_lb hd hb (Finset.mem_Icc.mp (hS hv)).2))⟩
    rw [min_eq_left he.le]
    exact lt_min h he

def landed (d : ℕ → ℝ) (m : ℕ) (x : Seq) := x (winner d m x)

theorem landed_meas (d : ℕ → ℝ) (m : ℕ) : Measurable (landed d m) := by
  have h : Measurable (fun z : Seq × ℕ => z.1 z.2) :=
    measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
  exact h.comp (measurable_id.prodMk (winner_meas _ _))

theorem pick_raw {n m : ℕ} {d : ℕ → ℝ} {S : Finset ℕ}
    (hd : ∀ w, 0 < d w) (hS : S ⊆ Finset.Icc 1 m) (s : Bool)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (colLaw n).real (pick d m S ∩ (landed d m ⁻¹' raw n s t)) = mix n d S t / 2 := by
  have he : pick d m S ∩ (landed d m ⁻¹' raw n s t) = ⋃ v ∈ S, colored n d v s t := by
    ext x
    rw [mem_inter_iff,pick_iff hS,mem_iUnion₂]
    constructor
    · rintro ⟨⟨v,hv,hx⟩,he⟩
      unfold landed at he
      rw [mem_preimage,winner_of (hS hv) hx] at he
      exact ⟨v,hv,hx,he⟩
    · rintro ⟨v,hv,hx,he⟩
      refine ⟨⟨_,hv,hx⟩,?_⟩
      rw [mem_preimage,landed,winner_of (hS hv) hx]
      exact he
  have hd' : (S : Set ℕ).PairwiseDisjoint (fun v => colored n d v s t) :=
    (win_disj hS d).mono (fun _ => inter_subset_left)
  have hm (i) : MeasurableSet (colored n d i s t) :=
    (win_meas d i).inter ((measurable_pi_apply i) (raw_meas n s t))
  rw [he,measureReal_biUnion_finset hd' (fun v _ => hm v) (fun _ _ => measure_ne_top _ _),
    mix,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (colored_prob n hd i s ht).trans (mul_div_assoc _ _ _).symm

theorem spare_raw {n m : ℕ} {d : ℕ → ℝ} {S : Finset ℕ}
    (hd : ∀ w, 0 < d w) (hS : S ⊆ Finset.Icc 1 m) (s : Bool)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (colLaw n).real (columnSet 0 (raw n s t) \ pick d m S) =
      (1 - mix n d S 1) * (t / 2) := by
  let E := columnSet 0 (raw n s t)
  have hE : MeasurableSet E := (measurable_pi_apply 0) (raw_meas n s t)
  have he : pick d m S ∩ E = ⋃ v ∈ S, win d v ∩ E := by
    ext x
    rw [mem_inter_iff,pick_iff hS,mem_iUnion₂]
    exact ⟨fun ⟨⟨v,hv,hx⟩,he⟩ => ⟨v,hv,hx,he⟩,
      fun ⟨v,hv,hx,he⟩ => ⟨⟨v,hv,hx⟩,he⟩⟩
  have hd' : (S : Set ℕ).PairwiseDisjoint (fun v => win d v ∩ E) :=
    (win_disj hS d).mono (fun _ => inter_subset_left)
  have hprob : (colLaw n).real (pick d m S ∩ E) = mix n d S 1 * (t / 2) := by
    rw [he,measureReal_biUnion_finset hd' (fun v _ => (win_meas _ _).inter hE)
      (fun _ _ => measure_ne_top _ _),mix_one _ hd,Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv => ?_
    unfold E
    rw [win_zero_prob _ _ (Finset.mem_Icc.mp (hS hv)).1 (raw_meas _ _ _),win_prob _ hd,raw_prob _ _ ht]
  have hE' : (colLaw n).real E = t / 2 :=
    (column_prob _ _ (raw_meas n s t)).trans (raw_prob n s ht)
  rw [show columnSet 0 (raw n s t) \ pick d m S = E \ (pick d m S ∩ E) by
        change E \ _ = _
        ext; simp,
      measureReal_sdiff inter_subset_right ((pick_meas _ _ _).inter hE),hE',hprob]
  ring

theorem pick_lt {n m : ℕ} {d : ℕ → ℝ} {S : Finset ℕ}
    (hd : ∀ w, 0 < d w) (hS : S ⊆ Finset.Icc 1 m)
    {x : Seq} (hx : x ∈ pick d m S) : q n |landed d m x| < q n (d (winner d m x)) := by
  have hp : 0 < winner d m x := (Finset.mem_Icc.mp (hS hx)).1
  exact (q_lt_iff _ (hd _).le).mpr (winner_spec hp.ne').2.2

theorem pick_bounds {n m : ℕ} {d : ℕ → ℝ} {S : Finset ℕ}
    (hd : ∀ w, 0 < d w) (hS : S ⊆ Finset.Icc 1 m) (hb : Budget n m d)
    {x : Seq} (hx : x ∈ pick d m S) :
    0 < mix n d S (q n |landed d m x|) ∧ mix n d S (q n |landed d m x|) < mix n d S 1 := by
  have hlt := pick_lt (n := n) hd hS hx
  exact ⟨lt_of_lt_of_le (half_pos (q_pos n _)) (mix_lb hd hS hb hx (q_pos _ _).le hlt.le),
    (mix_iff hd hS hb hx hlt _).mpr (hlt.trans_le (q_range _ (hd _).le).2)⟩

open scoped Classical

def chosenSign (d : ℕ → ℝ) (m : ℕ) (S : Finset ℕ) (x : Seq) :=
  if x ∈ pick d m S then signB (landed d m x) else signB (x 0)

def chosenU (n : ℕ) (d : ℕ → ℝ) (m : ℕ) (S : Finset ℕ) (x : Seq) :=
  if x ∈ pick d m S then mix n d S (q n |landed d m x|)
  else mix n d S 1 + (1 - mix n d S 1) * q n |x 0|

theorem chosenSign_meas (d : ℕ → ℝ) (m : ℕ) (S : Finset ℕ) : Measurable (chosenSign d m S) :=
  Measurable.ite (pick_meas _ _ _) (signB_meas.comp (landed_meas _ _))
    (signB_meas.comp (measurable_pi_apply 0))

theorem chosenU_meas (n : ℕ) (d : ℕ → ℝ) (m : ℕ) (S : Finset ℕ) :
    Measurable (chosenU n d m S) :=
  Measurable.ite (pick_meas d m S)
    ((mix_cont n d S).measurable.comp ((q_cont n).measurable.comp (landed_meas _ _).abs))
    (measurable_const.add (measurable_const.mul
      ((q_cont n).measurable.comp (measurable_pi_apply 0).abs)))

theorem mix_nonneg (n : ℕ) (d : ℕ → ℝ) (S : Finset ℕ) : 0 ≤ mix n d S 1 :=
  (mix_zero _ _ _).symm.trans_le (mix_mono _ _ _ zero_le_one)

theorem spare_pos {n m : ℕ} {d : ℕ → ℝ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 m) (hb : Budget n m d) (x : Seq) :
    mix n d S 1 < mix n d S 1 + (1 - mix n d S 1) * q n |x 0| :=
  lt_add_of_pos_right _ (mul_pos (by linarith [mix_le hS hb]) (q_pos _ _))

/- The spare coordinate is independent of the winner events. The two
cases split the target interval at the mass of the selected winners. -/
theorem flat_mix {n m : ℕ} {d : ℕ → ℝ} {S : Finset ℕ}
    (hd : ∀ w, 0 < d w) (hS : S ⊆ Finset.Icc 1 m) (hb : Budget n m d) :
    Flat (colLaw n) (chosenSign d m S) (chosenU n d m S) := by
  intro s t ht
  let E := {x | chosenSign d m S x = s ∧ 0 < chosenU n d m S x ∧ chosenU n d m S x < t}
  change (colLaw n).real E = _
  rcases le_or_gt t (mix n d S 1) with ht'|ht'
  · obtain ⟨z,hz,he⟩ := intermediate_value_Icc zero_le_one (mix_cont n d S).continuousOn
      (show t ∈ Icc (mix n d S 0) (mix n d S 1) by rw [mix_zero]; exact ⟨ht.1,ht'⟩)
    have hEq : E = pick d m S ∩ (landed d m ⁻¹' raw n s z) := by
      ext x
      by_cases hx : x ∈ pick d m S
      · have hpos := (pick_bounds hd hS hb hx).1
        have hiff := mix_iff hd hS hb hx (pick_lt hd hS hx) z
        rw [he] at hiff
        simp [E,chosenSign,chosenU,hx,hpos,raw,hiff]
      · have hnt := (ht'.trans_lt (spare_pos hS hb x)).not_gt
        simp [E,chosenSign,chosenU,hx,hnt]
    rw [hEq,pick_raw hd hS s hz,he]
  · let p := mix n d S 1
    let z := (t - p)/(1-p)
    have hp : 0 < 1 - p := by unfold p; linarith [mix_le hS hb]
    have hz : z ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht'.le) hp.le,(div_le_one hp).mpr (by linarith [ht.2])⟩
    let A := pick d m S ∩ (landed d m ⁻¹' raw n s 1)
    let B := columnSet 0 (raw n s z) \ pick d m S
    have hEq : E = A ∪ B := by
      ext x
      by_cases hx : x ∈ pick d m S
      · have hpos := (pick_bounds hd hS hb hx).1
        have hlt := (pick_bounds hd hS hb hx).2.trans ht'
        have h1 : q n |landed d m x| < 1 :=
          (pick_lt hd hS hx).trans_le (q_range _ (hd _).le).2
        simp [E,A,B,chosenSign,chosenU,hx,hpos,hlt,raw,h1]
      · have hpos := (mix_nonneg _ _ _).trans_lt (spare_pos hS hb x)
        have hiff : mix n d S 1 + (1 - mix n d S 1) * q n |x 0| < t ↔ q n |x 0| < z := by
          rw [show z = (t-p)/(1-p) from rfl,lt_div_iff₀ hp]
          unfold p; constructor <;> intro he <;> linarith
        simp [E,A,B,chosenSign,chosenU,hx,hpos,raw,hiff,columnSet]
    have hab : Disjoint A B := disjoint_left.mpr fun _ ha hb' => hb'.2 ha.1
    have hm : MeasurableSet B :=
      ((measurable_pi_apply 0) (raw_meas n s z)).diff (pick_meas _ _ _)
    rw [hEq,measureReal_union hab hm (measure_ne_top _ _) (measure_ne_top _ _)]
    unfold A B
    rw [pick_raw hd hS s (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp),spare_raw hd hS s hz]
    change p / 2 + (1 - p) * (z / 2) = t / 2
    unfold z
    field_simp
    ring

def sample (n : ℕ) (d : ℕ → ℝ) (m : ℕ) (S : Finset ℕ) (x : Seq) :=
  decode n (chosenSign d m S x) (chosenU n d m S x)

theorem sample_meas (n : ℕ) (d : ℕ → ℝ) (m : ℕ) (S : Finset ℕ) :
    Measurable (sample n d m S) := decode_meas _ (chosenSign_meas _ _ _) (chosenU_meas _ _ _ _)

theorem sample_law {n m : ℕ} {d : ℕ → ℝ} {S : Finset ℕ}
    (hd : ∀ w, 0 < d w) (hS : S ⊆ Finset.Icc 1 m) (hb : Budget n m d) :
    (colLaw n).map (sample n d m S) = univar n :=
  flat_law _ (chosenSign_meas _ _ _) (chosenU_meas _ _ _ _) (flat_mix hd hS hb)

def crew (k : ℕ → ℕ) (m : ℕ) (b : ℝ) := (Finset.Icc 1 m).filter (onPath k b)

theorem crew_sub (k : ℕ → ℕ) (m : ℕ) (b : ℝ) :
    crew k m b ⊆ Finset.Icc 1 m := Finset.filter_subset _ _

theorem crew_fiber (k : ℕ → ℕ) (m : ℕ) (S : Finset ℕ) :
    MeasurableSet {b | crew k m b = S} := by
  have hm (v : ℕ) : MeasurableSet {b | v ∈ crew k m b} := by
    by_cases hv : v ∈ Finset.Icc 1 m
    · simp only [crew,Finset.mem_filter,hv,true_and,onPath,ofPred_exists]
      exact MeasurableSet.iUnion fun i => measurableSet_eq_fun (label_meas _) measurable_const
    · simp [crew,hv]
  rw [show {b | crew k m b = S} = ⋂ v : ℕ, {b | v ∈ crew k m b ↔ v ∈ S} by
    ext b; simp [Finset.ext_iff]]
  apply MeasurableSet.iInter
  intro v
  by_cases hv : v ∈ S
  · simpa [hv] using hm v
  · simp only [hv,iff_false]
    exact (hm v).compl

def process (k : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) (x : Seq) (b : ℝ) :=
  sample n d (width d n) (crew k (width d n) b) x

theorem process_meas (k : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) :
    Measurable (Function.uncurry (process k d n)) := by
  intro T hT
  let m := width d n
  have he : Function.uncurry (process k d n) ⁻¹' T =
      ⋃ S : Finset ℕ, {z : Seq × ℝ | crew k m z.2 = S} ∩ {z | sample n d m S z.1 ∈ T} := by
    ext z
    rw [mem_iUnion]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨S,he,h⟩ => by
      change crew k m z.2 = S at he
      subst S
      exact h⟩
  rw [he]
  exact MeasurableSet.iUnion fun S => (measurable_snd (crew_fiber k m S)).inter
    (measurable_fst (sample_meas _ _ _ _ hT))

theorem abs_decode_sub (n : ℕ) (x u : ℝ) :
    |decode n (signB x) u - x| = |invQ n u - (|x|)| := by
  unfold signB
  split
  · rename_i hx; simp [decode,abs_of_nonneg hx]
  · rename_i hx
    simp only [decode,Bool.false_eq_true,if_false,abs_of_neg (lt_of_not_ge hx)]
    rw [show -invQ n u - x = -(invQ n u - -x) by ring,abs_neg]

def Gap (n m : ℕ) (δ : ℝ) := ∀ t : ℝ, 0 ≤ t → ((m:ℝ)+2) * q n (t+δ) < q n t

/-! Multiplicative changes of tail probabilities become vanishing
absolute changes of magnitudes under the slowly growing window. -/
theorem upper_gap {n m : ℕ} {δ : ℝ} (hg : Gap n m δ)
    {t : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) {w : ℝ} (hle : q n t / 2 ≤ w) :
    invQ n w ≤ t+δ := by
  by_contra! he
  have h := ((invQ_gt n (by positivity : 0 ≤ t+δ) w).mp he).2
  nlinarith [hg t ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (q_pos n (t+δ)).le]

theorem chosen_error {n m : ℕ} {δ : ℝ} (hg : Gap n m δ) (hδ : 0 < δ)
    {d : ℕ → ℝ} {S : Finset ℕ} (hd : ∀ w, 0 < d w)
    (hS : S ⊆ Finset.Icc 1 m) (hb : Budget n m d) {x : Seq} (hx : x ∈ pick d m S) :
    |sample n d m S x - landed d m x| ≤ δ := by
  let t := |landed d m x|
  let w := mix n d S (q n t)
  have ht : 0 ≤ t := abs_nonneg _
  have hw : w ∈ Ioc (0:ℝ) 1 :=
    ⟨(pick_bounds hd hS hb hx).1,
      ((pick_bounds hd hS hb hx).2.le.trans (mix_le hS hb)).trans (by norm_num)⟩
  have hle : q n t / 2 ≤ w := mix_lb hd hS hb hx (q_pos n _).le (pick_lt hd hS hx).le
  have hu : w ≤ m * q n t := mix_bound hS (q_pos n t).le
  rw [sample,chosenSign,chosenU,if_pos hx,if_pos hx,abs_decode_sub,abs_le]
  change -δ ≤ invQ n w - t ∧ invQ n w - t ≤ δ
  refine ⟨?_,by linarith [upper_gap hg ht hδ hle]⟩
  by_contra! hn
  have hc := hg _ (invQ_nonneg n w)
  rw [q_invQ n hw] at hc
  have hq := q_anti n (show invQ n w + δ ≤ t by linarith)
  have hml : (m:ℝ)*q n t ≤ ((m:ℝ)+2) * q n (invQ n w + δ) :=
    mul_le_mul (by linarith) hq (q_pos n _).le (by positivity)
  linarith

theorem spare_error {n m : ℕ} {δ : ℝ} (hg : Gap n m δ) (hδ : 0 < δ)
    {d : ℕ → ℝ} {S : Finset ℕ} (hd : ∀ w, 0 < d w)
    (hS : S ⊆ Finset.Icc 1 m) (hb : Budget n m d) {x : Seq} (hx : x ∉ pick d m S)
    {v : ℕ} (hv : v ∈ S) : |sample n d m S x| ≤ d v + δ := by
  rw [sample,decode_abs,chosenU,if_neg hx]
  apply upper_gap hg (hd v).le hδ
  exact (mix_lb hd hS hb hv (q_pos n _).le le_rfl).trans
    (((mix_mono n d S) (q_range n (hd v).le).2).trans (spare_pos hS hb x).le)

def assemble (f : ℕ → Seq → ℝ → ℝ) (a : Rows) (b : ℝ) : Seq :=
  fun n => f n (fun v => a v n) b

/- Transposition turns the array of independent rows into an array of independent
columns, with the n-th column distributed as an infinite product of univar n. -/
theorem grid_columns :
    grid.map (fun (a : Rows) n v => a v n) = Measure.infinitePi colLaw := by
  let c := MeasurableEquiv.curry ℕ ℕ ℝ
  let s := MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℕ => ℝ) (Equiv.prodComm ℕ ℕ)
  have h₁ : grid.map c.symm = Measure.infinitePi (fun p : ℕ × ℕ => univar p.2) :=
    Measure.infinitePi_map_curry_symm (fun (_ n : ℕ) => univar n)
  have h₂ : (Measure.infinitePi (fun p : ℕ × ℕ => univar p.2)).map s =
      Measure.infinitePi (fun p : ℕ × ℕ => univar p.1) :=
    Measure.infinitePi_map_piCongrLeft (fun p : ℕ × ℕ => univar p.1) (Equiv.prodComm ℕ ℕ)
  have h₃ : (Measure.infinitePi (fun p : ℕ × ℕ => univar p.1)).map c =
      Measure.infinitePi colLaw :=
    Measure.infinitePi_map_curry (fun (n _ : ℕ) => univar n)
  have ht : (fun (a : Rows) n v => a v n) = c ∘ (s ∘ c.symm) := by
    funext a n v
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ × ℕ => ℝ)
      (Equiv.prodComm ℕ ℕ) (c.symm a) (v,n)).symm
  rw [ht, ← Measure.map_map c.measurable (s.measurable.comp c.symm.measurable),
    ← Measure.map_map s.measurable c.symm.measurable, h₁, h₂, h₃]

theorem assemble_meas {f : ℕ → Seq → ℝ → ℝ}
    (hf : ∀ n, Measurable (Function.uncurry (f n))) :
    Measurable (Function.uncurry (assemble f)) := by
  apply measurable_pi_lambda
  intro n
  have hm : Measurable (fun z : Rows × ℝ => fun v => z.1 v n) :=
    measurable_pi_lambda _ fun v => (measurable_pi_apply n).comp
      ((measurable_pi_apply v).comp measurable_fst)
  exact (hf n).comp (hm.prodMk measurable_snd)

theorem assemble_law {f : ℕ → Seq → ℝ → ℝ}
    (hf : ∀ n, Measurable (Function.uncurry (f n)))
    (hl : ∀ n, ∀ b ∈ Ico (0:ℝ) 1, (colLaw n).map (fun x => f n x b) = univar n)
    {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1) : grid.map (fun a => assemble f a b) = gamma := by
  let g : ℕ → Seq → ℝ := fun n x => f n x b
  have hg : ∀ n, Measurable (g n) := fun n => (hf n).of_uncurry_right
  have hg' : Measurable (fun z : Rows => fun n => g n (z n)) :=
    measurable_pi_lambda _ fun n => (hg n).comp (measurable_pi_apply n)
  have ht : Measurable (fun z : Rows => fun n v => z v n) :=
    measurable_pi_lambda _ fun n => measurable_pi_lambda _ fun v =>
       (measurable_pi_apply n).comp (measurable_pi_apply v)
  change grid.map ((fun z : Rows => fun n => g n (z n)) ∘ (fun z : Rows => fun n v => z v n)) =
    Measure.infinitePi univar
  have hq : (fun n => (colLaw n).map (g n)) = univar := funext fun n => hl n b hb
  rw [← Measure.map_map hg' ht, grid_columns, Measure.infinitePi_map_pi (f:=g) colLaw hg, hq]

theorem splice_data (f : ℕ → Seq → ℝ → ℝ)
    (hf : ∀ n, Measurable (Function.uncurry (f n)))
    (hl : ∀ n, ∀ b ∈ Ico (0:ℝ) 1, (colLaw n).map (fun x => f n x b) = univar n)
    {K : Set Seq} (hK : MeasurableSet K) {ε : ℝ≥0∞} (he : ε < gamma K) :
    ∃ C : Set Rows, IsClosed C ∧ grid C ≠ 0 ∧
      ∀ a ∈ C, ε < unit {b ∈ Ico (0:ℝ) 1 | assemble f a b ∈ K} := by
  let S : Set (Rows × ℝ) := {z | z.2 ∈ Ico (0:ℝ) 1 ∧ assemble f z.1 z.2 ∈ K}
  have hs : MeasurableSet S :=
    (measurable_snd measurableSet_Ico).inter (assemble_meas hf hK)
  have hb : (fun b => grid ((fun a : Rows => (a,b)) ⁻¹' S)) =ᵐ[unit] fun _ => gamma K := by
    filter_upwards [unit_mem] with b hb
    have hs' : (fun a : Rows => (a,b)) ⁻¹' S = (fun a => assemble f a b) ⁻¹' K := by
      ext a
      exact ⟨fun h => h.2, fun h => ⟨hb,h⟩⟩
    have hm : Measurable (fun a => assemble f a b) := (assemble_meas hf).of_uncurry_right
    rw [hs', ← Measure.map_apply hm hK, assemble_law hf hl hb]
  have hg : (grid.prod unit) S = gamma K := by
    rw [Measure.prod_apply_symm hs, lintegral_congr_ae hb, lintegral_const, measure_univ, mul_one]
  let u : Rows → ℝ≥0∞ := fun a => unit (Prod.mk a ⁻¹' S)
  have hm : Measurable u := measurable_measure_prodMk_left hs
  have hp : 0 < grid {a | ε < u a} := by
    by_contra! hn
    have ha : ∀ᵐ a ∂grid, u a ≤ ε := by
      rw [ae_iff]
      simpa only [not_le] using nonpos_iff_eq_zero.mp hn
    have hu : (∫⁻ a, u a ∂grid) ≤ ∫⁻ _a, ε ∂grid := lintegral_mono_ae ha
    apply he.not_ge
    rw [← hg, Measure.prod_apply hs]
    exact hu.trans (by simp)
  obtain ⟨C,hC,hco,hpos⟩ := (measurableSet_lt measurable_const hm).exists_lt_isCompact hp
  exact ⟨C,hco.isClosed,hpos.ne',fun _ ha => hC ha⟩

def owner (d : ℕ → ℝ) (a : Rows) (n : ℕ) :=
  winner d (width d n) (fun v => a v n)

theorem owner_first {d : ℕ → ℝ} (hd : ∀ v, 0 < d v) (a : Rows) (v : ℕ) (hv : 0 < v) :
    ∀ᶠ n in atTop, n ∉ prior d a v → n ∈ high (a v) (d v) → owner d a n = v := by
  filter_upwards [(width_top hd).eventually (eventually_ge_atTop v)] with n hn
  intro hpr hhi
  refine winner_of (Finset.mem_Icc.mpr ⟨hv,hn⟩) ⟨?_,hhi⟩
  intro i hi
  change |a i n| ≤ d i
  exact le_of_not_gt (fun h => hpr (mem_iUnion₂.mpr
    ⟨i,Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2,h⟩))

theorem owner_high (d : ℕ → ℝ) (a : Rows) (n : ℕ) (h : 0 < owner d a n) :
    n ∈ high (a (owner d a n)) (d (owner d a n)) :=
  (winner_spec (d := d) (m := width d n) (x := fun v => a v n) h.ne').2.2

theorem owner_path {k : ℕ → ℕ} {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1)
    (d : ℕ → ℝ) (a : Rows) (n : ℕ) :
    onPath k b (owner d a n) ↔
    (fun v => a v n) ∈ pick d (width d n) (crew k (width d n) b) := by
  change onPath k b (owner d a n) ↔ owner d a n ∈ crew k (width d n) b
  rw [crew,Finset.mem_filter]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  have hp : 0 < owner d a n := by
    obtain ⟨i,hi⟩ := h
    rw [← hi]
    exact label_pos hb _
  exact (winner_spec (d := d) (m := width d n) (x := fun v => a v n) hp.ne').1

/- A fixed sufficiently deep label on the path bounds the fallback
error for all large columns. No simultaneous boundedness of all outputs
is assumed; we use only those branches that land in the positive set. -/
theorem process_blend {k : ℕ → ℕ} (hk : StrictMono k) {r : ℕ → ℝ}
    (hr : ∀ v, 0 < r v) (a : Rows) {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1) :
    Blend k (cutoff r k) a (owner (cutoff r k) a) b (assemble (process k (cutoff r k)) a b) := by
  let d := cutoff r k
  have hd (v) : 0 < d v := lt_min (by linarith [hr (level k v)]) (by positivity)
  refine ⟨owner_first hd a,owner_high _ _,?_⟩
  intro t ht
  have hhalf := half_pos ht
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt hhalf
  let v := label (k i) b
  have hv : 0 < v := label_pos hb _
  have hsmall : d v < t / 2 := by
    unfold d v cutoff
    rw [level_eq hk i hb]
    exact lt_of_le_of_lt (min_le_right _ _) hi
  filter_upwards [width_gap hd hhalf,(width_top hd).eventually (eventually_ge_atTop v)] with n hg hn
  let m := width d n
  let S := crew k m b
  let x := fun w => a w n
  have hS : S ⊆ Finset.Icc 1 m := crew_sub _ _ _
  have hv' : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv,hn⟩,i,rfl⟩
  change |sample n d m S x - (if onPath k b (owner d a n) then landed d m x else 0)| ≤ t
  split
  · rename_i h
    exact (chosen_error hg hhalf hd hS (width_budget d n) ((owner_path hb d a n).mp h)).trans
      (half_le_self ht.le)
  · rename_i h
    rw [sub_zero]
    exact (spare_error hg hhalf hd hS (width_budget d n)
      (mt (owner_path hb d a n).mpr h) hv').trans (by linarith)

theorem can_blend : CanBlend := by
  intro k hk r hr K hK _ ε hε
  let d := cutoff r k
  have hd (v) : 0 < d v := lt_min (by linarith [hr (level k v)]) (by positivity)
  have hl (n : ℕ) (b : ℝ) (_hb : b ∈ Ico (0:ℝ) 1) :
      (colLaw n).map (fun x => process k d n x b) = univar n :=
    sample_law hd (crew_sub k (width d n) b) (width_budget d n)
  obtain ⟨C,hC,hC',h⟩ := splice_data (process k d) (process_meas k d) hl hK hε
  exact ⟨C,hC,hC',fun a ha => ⟨owner d a,_,fun _ h => h.1,h a ha,fun b hb =>
    ⟨_,hb.2,process_blend hk hr a hb.1⟩⟩⟩

theorem extension :
    ∃ μ : Measure W, IsProbabilityMeasure μ ∧ ∀ f : Dual,
      μ.map (fun x => f (outW x)) = gaussianReal 0 (Real.toNNReal (∑' n, varTerm f n)) := by
  have : NeBot (SmallLaw gamma) := small_proper
  exact main_of_faithful gamma_D (faithful_of_paste gamma_D (paste_of_blend gamma_D can_blend))

end TailGauss

theorem OMA.solution : type_of% @OMA.S_mo_507357.main := by
  exact TailGauss.extension
