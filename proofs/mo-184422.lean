import OMAStatements.S_mo_184422
import Mathlib
open OMA.S_mo_184422 Set Filter Function MeasureTheory PiNat
open scoped Classical Topology ENNReal
namespace OMA_Helpers

abbrev C (x : Bits) (n : ℕ) := cylinder (E := fun _ => Bool) x n
lemma op (x : Bits) (n : ℕ) : IsOpen (C x n) := isOpen_cylinder _ _ _
lemma base {U : Set Bits} (h : IsOpen U) {x : Bits} (hx : x ∈ U) :
    ∃ n, C x n ⊆ U := by
  obtain ⟨_, ⟨y,n,rfl⟩, hy, hs⟩ :=
    (isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx h
  exact ⟨n, (mem_cylinder_iff_eq.mp hy).subset.trans hs⟩

lemma category (S : Set Bits) : IsMeagre S ↔ blockSmall S := by
  constructor
  · intro h
    obtain ⟨T,ho,hd,ct,sub⟩ := mem_residual_iff.mp h
    let : Countable T := countable_coe_iff.mpr ct
    obtain ⟨e,he⟩ := exists_injective_nat T
    have step (n : ℕ) :
        ∃ m > n, ∃ u, ∀ x, matchesBlock x n m u → ∀ t : T, e t ≤ n → x ∈ t.val := by
      let I := {t : T // e t ≤ n}
      have : Finite I := Finite.of_injective (fun t : I => (⟨e t.val,by omega⟩ : Fin (n+1)))
        (fun a b h => Subtype.ext (he (congrArg Fin.val h)))
      let : Fintype I := Fintype.ofFinite I
      let J := I × (Fin n → Bool)
      suffices ∀ s : Finset J, ∃ m > n, ∃ u, ∀ x, matchesBlock x n m u →
          ∀ p ∈ s, (∀ i : Fin n, x i = p.2 i) → x ∈ p.1.val.val by
        obtain ⟨m,a,u,b⟩ := this Finset.univ
        exact ⟨m,a,u,fun x hx t ht => b x hx (⟨t,ht⟩,fun i => x i) (Finset.mem_univ _) (fun _ => rfl)⟩
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨n+1,by omega,fun _ => false,by simp⟩
      | @insert p s _ ih =>
        obtain ⟨m,a,u,b⟩ := ih
        let v : Bits := fun i => if h : i < n then p.2 ⟨i,h⟩ else u i
        obtain ⟨y,hy,ht⟩ := (hd _ p.1.val.prop).inter_open_nonempty (C v m) (op _ _)
          ⟨v,self_mem_cylinder _ _⟩
        obtain ⟨l,hl⟩ := base (ho _ p.1.val.prop) ht
        refine ⟨max l m,by omega,y,?_⟩
        intro x hx q hq hpre
        rcases Finset.mem_insert.mp hq with rfl|hs
        · apply hl
          intro i hi
          by_cases h : i < n
          · rw [hy i (by omega)]
            simpa [v,h] using hpre ⟨i,h⟩
          exact hx i (by omega) (by omega)
        apply b x _ q hs hpre
        intro i hi hi'
        rw [hx i hi (by omega),hy i hi']
        simp [v,not_lt.mpr hi]
    choose m hm u hu using step
    refine ⟨m,u,hm,?_⟩
    intro x hx
    by_contra hn
    apply sub _ hx
    intro t ht
    obtain ⟨n,hn',hn''⟩ := (show ∃ n ≥ e ⟨t,ht⟩, matchesBlock x n (m n) (u n) by
      by_contra! h'
      exact hn (eventually_atTop.2 ⟨_,h'⟩))
    exact hu n x hn'' ⟨t,ht⟩ hn'
  · rintro ⟨m,u,hm,h⟩
    let U (N : ℕ) := {x | ∃ n ≥ N, matchesBlock x n (m n) (u n)}
    have r (N) : U N ∈ residual Bits := by
      apply residual_of_dense_open
      · apply isOpen_iff_mem_nhds.mpr
        rintro x ⟨n,a,b⟩
        exact mem_of_superset ((op x (m n)).mem_nhds (self_mem_cylinder _ _))
          fun y hy => ⟨n,a,fun i hi hi' => (hy i hi').trans (b i hi hi')⟩
      rw [dense_iff_inter_open]
      rintro V hv ⟨x,hx⟩
      obtain ⟨l,hl⟩ := base hv hx
      refine ⟨fun i => if i < l then x i else u (max N l) i,hl ?_,max N l,le_max_left _ _,?_⟩
      · intro i hi
        simp [hi]
      intro i hi _
      simp [show ¬ i < l by omega]
    apply mem_of_superset (countable_iInter_mem.mpr r)
    intro x hx hs
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h x hs)
    obtain ⟨n,a,b⟩ := mem_iInter.mp hx N
    exact hN n a b

variable {μ : Measure Bits} [IsProbabilityMeasure μ]
def rich (μ : Measure Bits) (X : Set Bits) (t : ℕ) :=
  ∃ x : Bits, μ.real (C x t) < 2 * μ.real (C x t ∩ X)

lemma splitC (μ : Measure Bits) [IsProbabilityMeasure μ] (x : Bits) (n : ℕ) (X : Set Bits) :
    μ.real (C x n ∩ X) =
    μ.real (C (update x n false) (n+1) ∩ X) +
    μ.real (C (update x n true) (n+1) ∩ X) := by
  have eq : C x n = C (update x n false) (n+1) ∪ C (update x n true) (n+1) := by
    ext y
    simp only [C, mem_union, mem_cylinder_iff, update_apply]
    constructor
    · intro h
      cases e : y n
      · left; intro i hi; split <;> grind
      · right; intro i hi; split <;> grind
    · rintro (h|h) i hi <;> simpa [hi.ne] using h i (by omega)
  rw [eq]
  have d : Disjoint (C (update x n false) (n+1)) (C (update x n true) (n+1)) := by
    apply disjoint_left.mpr
    intro y a b
    have := a n (by omega)
    have := b n (by omega)
    simp_all
  rw [← measureReal_restrict_apply (op _ _).measurableSet,
      ← measureReal_restrict_apply (op _ _).measurableSet,
      ← measureReal_restrict_apply ((op _ _).union (op _ _)).measurableSet,
      measureReal_union d (op _ _).measurableSet]

lemma finer {X : Set Bits} {n t : ℕ} (h : rich μ X n) (hn : n ≤ t) : rich μ X t := by
  induction t, hn using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_contra! h
    unfold rich at h
    push Not at h
    have e := splitC μ x t univ
    simp only [inter_univ] at e
    rw [splitC, e] at hx
    linarith [h (update x t false), h (update x t true)]

def inside (U : Set Bits) (t : ℕ) := {x : Bits | C x t ⊆ U}

lemma inc (U : Set Bits) : Monotone (inside U) :=
  fun _ _ h x hx => (cylinder_anti x h).trans hx

lemma exhaust {U : Set Bits} (h : IsOpen U) : ⋃ t, inside U t = U := by
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨t,ht⟩ => ht (self_mem_cylinder x t), base h⟩

lemma bound {U X : Set Bits} {t : ℕ} (h : ¬ rich μ X t) :
    2 * μ.real (inside U t ∩ X) ≤ μ.real U := by
  suffices ∀ d n, n + d = t → ∀ x : Bits,
      2 * μ.real (C x n ∩ (inside U t ∩ X)) ≤ μ.real (C x n ∩ U) by
    simpa [C] using this t 0 (by omega) (fun _ => false)
  intro d
  induction d with
  | zero =>
    intro n e x
    simp at e
    subst n
    by_cases a : C x t ⊆ U
    · rw [inter_eq_self_of_subset_left a]
      have m : μ.real (C x t ∩ (inside U t ∩ X)) ≤ μ.real (C x t ∩ X) :=
        measureReal_mono (by grind)
      exact (by linarith : 2 * μ.real (C x t ∩ (inside U t ∩ X)) ≤ 2 * μ.real (C x t ∩ X)).trans
        (le_of_not_gt fun b => h ⟨x,b⟩)
    · have z : C x t ∩ (inside U t ∩ X) = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro y ⟨hy,hu,-⟩
        exact a ((mem_cylinder_iff_eq.mp hy).symm.subset.trans hu)
      simp [z, measureReal_nonneg]
  | succ d ih =>
    intro n e x
    rw [splitC, splitC μ x n U, mul_add]
    exact add_le_add (ih _ (by omega) _) (ih _ (by omega) _)

lemma conv {s : ℕ → Set Bits} (h : Monotone s) :
    Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop h)

lemma approx (E : Set Bits) {r : ℝ} (hr : μ.real E < r) :
    ∃ U, E ⊆ U ∧ IsOpen U ∧ μ.real U < r := by
  obtain ⟨U,a,b,c⟩ := E.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal r)
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hr)
  exact ⟨U,a,b,(ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp c⟩

lemma localBound (E : Set Bits) {r : ℝ} (hr : μ.real E < r) :
    ∀ᶠ t in atTop, ∀ X, ¬ rich μ X t → 2 * μ.real (E ∩ X) ≤ r := by
  obtain ⟨U,a,b,c⟩ := approx E hr
  have l := conv (μ := μ) (inc U)
  rw [exhaust b] at l
  filter_upwards [l.eventually (lt_mem_nhds (show (3 * μ.real U - r)/2 < μ.real U by linarith))] with t ht X h
  have mi : MeasurableSet (inside U t) := by
    apply IsOpen.measurableSet
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact mem_of_superset ((op x t).mem_nhds (self_mem_cylinder _ _))
      fun y hy => (mem_cylinder_iff_eq.mp hy).subset.trans hx
  have sub : inside U t ⊆ U := fun x hx => hx (self_mem_cylinder _ _)
  have e := measureReal_inter_add_sdiff (μ := μ) (s := U) mi
  rw [inter_eq_self_of_subset_right sub] at e
  have m : μ.real (E ∩ X) ≤ μ.real (inside U t ∩ X) + μ.real (U \ inside U t) :=
    (measureReal_mono (by grind : E ∩ X ⊆ (inside U t ∩ X) ∪ (U \ inside U t)) (μ := μ)).trans
      (measureReal_union_le _ _)
  change (3 * μ.real U - r)/2 < μ.real (inside U t) at ht
  linarith [bound (U := U) h]

noncomputable abbrev H := (hyperfilter ℕ).toFilter

lemma residualSet (L X : ℕ → Set Bits) (ml : ∀ j, MeasurableSet (L j))
    (E : Set Bits) (me : MeasurableSet E) (r : ℝ) (hr : μ.real E < r)
    (hx : ∀ t, r < 2 * μ.real (E ∩ X t)) :
    ∃ A, positive μ A ∧ ∀ j, 0 < μ.real (A ∩ L j) →
      ∀ᶠ t in H, rich μ (X t ∩ L j) t := by
  let B (j : ℕ) := if (∀ᶠ t in H, rich μ (X t ∩ L j) t) then ∅ else L j
  have mb (j) : MeasurableSet (B j) := by unfold B; split <;> simp [ml]
  let S (n : ℕ) := E ∩ ⋃ j < n, B j
  have ms (n) : MeasurableSet (S n) := me.inter (MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => mb j)
  have ss (n) : S n ⊆ E := inter_subset_left
  have est (n : ℕ) : ∀ a : ℝ, μ.real (S n) < a →
      ∀ᶠ t in H, 2 * μ.real (S n ∩ X t) ≤ a := by
    induction n with
    | zero =>
      intro a ha
      simp [S] at ha ⊢
      exact ha.le
    | succ n ih =>
      intro a ha
      have eq : S (n+1) = S n ∪ ((E ∩ B n) \ S n) := by
        have u : (⋃ j < n+1, B j) = (⋃ j < n, B j) ∪ B n := by
          ext x
          simp only [mem_iUnion, mem_union, Nat.lt_succ_iff, le_iff_lt_or_eq]
          aesop
        unfold S
        rw [u]
        tauto_set
      let T := (E ∩ B n) \ S n
      have ma := measureReal_union (μ := μ) (disjoint_sdiff_right :
        Disjoint (S n) T) ((me.inter (mb n)).diff (ms n))
      rw [eq, ma] at ha
      obtain ⟨b,hb,hb'⟩ := exists_between (show μ.real (S n) < a - μ.real T by linarith)
      have ht : ∀ᶠ t in H, 2 * μ.real (T ∩ X t) ≤ a - b := by
        have hbt : μ.real T < a - b := by linarith
        by_cases q : ∀ᶠ t in H, rich μ (X t ∩ L n) t
        · simp [T,B,q] at hbt ⊢
          exact hbt.le
        have hn : ∀ᶠ t in H, ¬ rich μ (X t ∩ L n) t := by
          exact (Ultrafilter.eventually_not).2 q
        filter_upwards [hn, (localBound T hbt).filter_mono Nat.hyperfilter_le_atTop] with t u v
        have e : T ∩ X t = T ∩ (X t ∩ L n) := by simp only [T,B,if_neg q]; grind
        rw [e]
        exact v _ u
      filter_upwards [ht, ih b hb] with t ht hi
      rw [eq, union_inter_distrib_right]
      linarith [measureReal_union_le (μ := μ) (S n ∩ X t) (T ∩ X t)]
  let W := ⋃ n, S n
  have mw : MeasurableSet W := MeasurableSet.iUnion ms
  refine ⟨E \ W, ⟨me.diff mw, ?_⟩, ?_⟩
  · by_contra! h
    have mono : Monotone S := fun i j hij => inter_subset_inter_right _ (iUnion_mono fun k =>
      iUnion_mono' fun hk => ⟨lt_of_lt_of_le hk hij, Subset.rfl⟩)
    have l := conv (μ := μ) mono
    have sw : W ⊆ E := iUnion_subset ss
    have p := measureReal_inter_add_sdiff (μ := μ) (s := E) mw
    rw [inter_eq_self_of_subset_right sw] at p
    obtain ⟨n,hn⟩ := (l.eventually (lt_mem_nhds
      (show (3 * μ.real E - r)/2 < μ.real W by linarith))).exists
    change (3 * μ.real E - r)/2 < μ.real (S n) at hn
    obtain ⟨t,ht⟩ := (est n (2 * μ.real (S n) - μ.real E + (r-μ.real E)/2) (by linarith)).exists
    have e := measureReal_inter_add_sdiff (μ := μ) (s := E) (ms n)
    rw [inter_eq_self_of_subset_right (ss n)] at e
    have m : μ.real (E ∩ X t) ≤ μ.real (S n ∩ X t) + μ.real (E \ S n) :=
      (measureReal_mono (μ := μ) (by grind : E ∩ X t ⊆ (S n ∩ X t) ∪ (E \ S n))).trans
        (measureReal_union_le _ _)
    linarith [hx t]
  · intro j hj
    by_contra q
    have e : (E \ W) ∩ L j = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨⟨he,hw⟩,hl⟩
      exact hw (mem_iUnion.mpr ⟨j+1,he,mem_iUnion.mpr ⟨j,mem_iUnion.mpr
        ⟨Nat.lt_succ_self j,by simpa [B,q] using hl⟩⟩⟩)
    simp [e] at hj

abbrev Code := ℕ × ℕ × ℚ
noncomputable def cell (i : Code) := C (TopologicalSpace.denseSeq Bits i.1) i.2.1
def fits (μ : Measure Bits) (i : Code) (X : Set Bits) :=
  μ.real (cell i) < (i.2.2 : ℝ) ∧ (i.2.2 : ℝ) < 2 * μ.real (cell i ∩ X)

lemma codeExists {X : Set Bits} (hx : positive μ X) : ∃ i, fits μ i X := by
  obtain ⟨t,h⟩ := (localBound X (show μ.real X < 3 / 2 * μ.real X by linarith [hx.2])).exists
  have hr : rich μ X t := by
    by_contra hn
    have := h X hn
    rw [inter_self] at this
    linarith [hx.2]
  obtain ⟨x,hx'⟩ := hr
  obtain ⟨q,hq⟩ := exists_rat_btwn hx'
  obtain ⟨_,hy,i,rfl⟩ := (show Dense (range (TopologicalSpace.denseSeq Bits)) from TopologicalSpace.denseRange_denseSeq Bits).inter_open_nonempty
    (C x t) (op x t) ⟨x,self_mem_cylinder _ _⟩
  refine ⟨(i,t,q),?_⟩
  simpa only [fits,cell,C,mem_cylinder_iff_eq.mp hy] using hq

lemma overlap {X Y E : Set Bits} (my : MeasurableSet Y)
    (hx : μ.real E < 2 * μ.real (E ∩ X)) (hy : μ.real E < 2 * μ.real (E ∩ Y))
    (me : MeasurableSet E) : 0 < μ.real (X ∩ Y) := by
  have a : μ.real ((E ∩ X) ∪ (E ∩ Y)) ≤ μ.real E := measureReal_mono (by tauto_set)
  have b : μ.real ((E ∩ X) ∩ (E ∩ Y)) ≤ μ.real (X ∩ Y) := measureReal_mono (by tauto_set)
  linarith [measureReal_union_add_inter (μ := μ) (s := E ∩ X) (me.inter my)]

lemma ccc : productCCC μ := by
  intro A h d
  choose i hi using fun p : A => codeExists (h p p.prop).1
  choose j hj using fun p : A => codeExists (h p p.prop).2
  have aux {X Y : Set Bits} {k} (m : MeasurableSet Y) (a : fits μ k X) (b : fits μ k Y) :=
    overlap m (a.1.trans a.2) (b.1.trans b.2) (op _ _).measurableSet
  have inj : Injective (fun p : A => (i p,j p)) := by
    intro p q e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact Subtype.ext (d p p.prop q q.prop
      (aux (h q q.prop).1.1 (a ▸ hi p) (hi q))
      (aux (h q q.prop).2.1 (b ▸ hj p) (hj q)))
  exact countable_coe_iff.mp (_root_.Function.Injective.countable inj)

lemma uniform {D : Table} (hd : predense μ D) (n : ℕ) (i j : Code) :
    ∃ t, ∀ X Y, fits μ i X → fits μ j Y →
      ∃ k, rich μ (X ∩ (D n k).left) t ∧ rich μ (Y ∩ (D n k).right) t := by
  by_contra! h
  choose X Y hx hy bad using h
  obtain ⟨A,ha,pa⟩ := residualSet (fun k => (D n k).left) X
    (fun k => (hd.1 n k).1.1) (cell i) (op _ _).measurableSet _ (hx 0).1 (fun t => (hx t).2)
  obtain ⟨B,hb,pb⟩ := residualSet (fun k => (D n k).right) Y
    (fun k => (hd.1 n k).2.1.1) (cell j) (op _ _).measurableSet _ (hy 0).1 (fun t => (hy t).2)
  obtain ⟨k,u,v⟩ := hd.2 n A B ha hb
  obtain ⟨t,a,b⟩ := ((pa k u).and (pb k v)).exists
  exact bad t k a b

lemma shiftM (z : Bits) : Measurable (shift z) := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f := fun b => xor (z i) b)).comp (continuous_apply i)

lemma pairBlock (hc : coin μ) {X Y : Set Bits} (mx : MeasurableSet X) (my : MeasurableSet Y)
    {f : ℕ → ℕ} (hf : StrictMono f) (n m : ℕ) (w : Bits)
    (hx : rich μ X (f n)) (hy : rich μ Y (f n)) :
    ∃ A B, positive μ A ∧ positive μ B ∧ A ⊆ X ∧ B ⊆ Y ∧
      ∀ x ∈ A, ∀ y ∈ B, ∀ k, n ≤ k → k < m → xor (x (f k)) (y (f k)) = w k := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  let z : Bits := fun i => if i < f n then xor (x i) (y i) else w (invFun f i)
  have e : shift z ⁻¹' C y (f n) = C x (f n) := by
    ext a
    simp only [mem_preimage,C,mem_cylinder_iff,shift,z]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [if_pos hi]
    cases x i <;> cases a i <;> cases y i <;> decide
  have inv (s) (hs : MeasurableSet s) : μ.real (shift z ⁻¹' s) = μ.real s := by
    simp only [measureReal_def,hc z s hs]
  rw [← inv _ (op _ _).measurableSet, ← inv _ ((op _ _).measurableSet.inter my),
    preimage_inter,e] at hy
  have p := overlap (my.preimage (shiftM z)) hx hy (op _ _).measurableSet
  let T := X ∩ shift z ⁻¹' Y
  have mt : MeasurableSet T := mx.inter (my.preimage (shiftM z))
  obtain ⟨i,hi⟩ := codeExists (μ := μ) (X := T) ⟨mt,p⟩
  obtain ⟨a,ha⟩ := finer (show rich μ T i.2.1 from ⟨_,hi.1.trans hi.2⟩)
    (le_max_left _ (f m))
  let A := C a (max i.2.1 (f m)) ∩ T
  have ma : MeasurableSet A := (op _ _).measurableSet.inter mt
  have pa : 0 < μ.real A := by
    unfold A
    linarith [measureReal_nonneg (μ := μ) (s := C a (max i.2.1 (f m)))]
  have zz (b : Bits) : shift z (shift z b) = b := by
    funext k
    simp [shift]
  refine ⟨A,shift z ⁻¹' A,⟨ma,pa⟩,⟨ma.preimage (shiftM z),by rwa [inv _ ma]⟩,
    fun _ h => h.2.1, fun b h => ?_, ?_⟩
  · have u : shift z (shift z b) ∈ Y := h.2.2
    rwa [zz] at u
  intro b hb c hc' k nk km
  have lt := lt_of_lt_of_le (hf km) (le_max_right i.2.1 (f m))
  have eq := (hb.1 _ lt).trans (hc'.1 _ lt).symm
  rw [eq]
  simp [shift,z,not_lt.mpr (hf.monotone nk),leftInverse_invFun hf.injective k]

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_184422.main := by
  refine ⟨category,?_⟩
  intro μ inst hc
  refine ⟨ccc,?_⟩
  intro F hF D hd
  choose t ht using uniform hd
  obtain ⟨e,he⟩ := exists_surjective_nat (Code × Code)
  let g (n : ℕ) := (Finset.range (n+1)).sup fun a => t n (e a).1 (e a).2
  obtain ⟨f,hf,hg⟩ := hF.2 g
  refine ⟨f,hf,?_⟩
  intro N X Y hx hy
  obtain ⟨i,hi⟩ := codeExists hx
  obtain ⟨j,hj⟩ := codeExists hy
  obtain ⟨a,ha⟩ := he (i,j)
  obtain ⟨n,hn,lt⟩ := hg (max N a)
  have le : t n i j ≤ f n := by
    apply le_trans _ lt.le
    have b := Finset.le_sup (f := fun b => t n (e b).1 (e b).2)
      (show a ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))
    rw [ha] at b
    exact b
  obtain ⟨k,p,q⟩ := ht n i j X Y hi hj
  exact ⟨n,by omega,k,pairBlock hc (hx.1.inter (hd.1 n k).1.1)
    (hy.1.inter (hd.1 n k).2.1.1) (hF.1 f hf) n _ _ (finer p le) (finer q le)⟩
