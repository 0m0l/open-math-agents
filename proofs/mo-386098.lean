import OMAStatements.S_mo_386098

/-!
Enlargement in a Baire-space product, preserving the base point.
Source: D. S. Lipham, https://mathoverflow.net/questions/386098
Credit: @damred.

For the original result, see also Tomás Correia,
https://www.tomdco.com/research/v0.0.202612030005/mo-386098
and the earlier batch #188930. Here we prove a stronger result by a
different construction. In complete Erdős space the homeomorphism
onto the enlargement may be chosen to change only one preassigned coordinate.

Over a separable metric base with clopen approximations to strict
distance superlevels, we grow a pruned tree of Baire digits in each
fiber. Each forbidden cylinder activates a test that tightens strictly
at every later digit. Consequently weak and strict tests define the
same infinite branches. The weak version makes the image closed.
The strict version supplies the locally constant relabeling of each
infinite set of children, using least clopen witnesses. A failed
finite test certifies disjointness from the original set already
before its last digit; this gives relative nowhere density.
-/

open Set Filter Function TopologicalSpace PiNat
open scoped Topology Classical
noncomputable section

namespace FiberCopy

abbrev Seq := ℕ → ℕ
abbrev Word := List ℕ

section Split

variable {W : Type} [TopologicalSpace W]

/-- Disjointify a countable subcover; empty pieces are permitted. -/
lemma split_clopen [SecondCountableTopology W] (V : Set W) (P : Set W → Prop)
    (h : ∀ w ∈ V, ∃ U : Set W, IsClopen U ∧ w ∈ U ∧ U ⊆ V ∧ P U) :
    ∃ D : ℕ → Set W, (∀ n, IsClopen (D n)) ∧ (∀ w, w ∈ V ↔ ∃ n, w ∈ D n) ∧
      (∀ w i j, w ∈ D i → w ∈ D j → i = j) ∧
      ∀ n, (D n).Nonempty → ∃ U, P U ∧ D n ⊆ U := by
  by_cases hv : V.Nonempty
  · choose C hc hw hs hp using (fun w : V => h w w.prop)
    have hl := HereditarilyLindelofSpace.isLindelof V
    obtain ⟨I,hi,hu⟩ := hl.elim_countable_subcover C (fun w => (hc w).isOpen)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hw _⟩)
    obtain ⟨w, hw'⟩ := hv
    obtain ⟨i,hi',_⟩ := mem_iUnion₂.mp (hu hw')
    obtain ⟨a,rfl⟩ := hi.exists_eq_range ⟨i,hi'⟩
    let D (n : ℕ) := C (a n) \ ⋃ j ∈ Finset.range n, C (a j)
    refine ⟨D, fun n => (hc _).diff (isClopen_biUnion_finset (fun j _ => hc (a j))),
      ?_, ?_, fun n _ => ⟨_, hp (a n), sdiff_subset⟩⟩
    · intro x
      constructor
      · intro hx
        have hg : ∃ n, x ∈ C (a n) := by
          obtain ⟨y,⟨n,rfl⟩,hy⟩ := mem_iUnion₂.mp (hu hx)
          exact ⟨n,hy⟩
        refine ⟨Nat.find hg, Nat.find_spec hg, ?_⟩
        intro he
        obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp he
        exact Nat.find_min hg (Finset.mem_range.mp hk) hxk
      · rintro ⟨n,hn⟩
        exact hs _ hn.1
    · intro x i j hi hj
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hj.2 (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hij,hi.1⟩)).elim
      · exact hij
      · exact (hi.2 (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hij,hj.1⟩)).elim
  · rw [not_nonempty_iff_eq_empty.mp hv]
    exact ⟨fun _ => ∅, fun _ => isClopen_empty, by simp, by simp, by simp⟩

def Visible (A : Set W) : Prop :=
  ∀ w ∈ A, ∃ C : Set W, IsClopen C ∧ w ∈ C ∧ C ⊆ A

lemma Visible.isOpen {A : Set W} (h : Visible A) : IsOpen A := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro w hw
  obtain ⟨C,hc,hx,hs⟩ := h w hw
  exact ⟨C,hs,hc.isOpen,hx⟩

lemma decision {A : Set W} (h : IsClopen A) (w : W) :
    ∀ᶠ u in 𝓝 w, (u ∈ A ↔ w ∈ A) := by
  by_cases hw : w ∈ A
  · exact Eventually.mono (h.isOpen.mem_nhds hw) (fun _ hu => iff_of_true hu hw)
  · exact Eventually.mono (h.compl.isOpen.mem_nhds hw) (fun _ hu => iff_of_false hu hw)

lemma nth_stable (C : ℕ → Set W) (hc : ∀ i, IsClopen (C i))
    {w : W} (hi : {i | w ∈ C i}.Infinite) (k : ℕ) :
    ∀ᶠ v in 𝓝 w, Nat.nth (fun i => v ∈ C i) k = Nat.nth (fun i => w ∈ C i) k := by
  let j := Nat.nth (fun i => w ∈ C i) k
  have hj : w ∈ C j := Nat.nth_mem_of_infinite hi k
  have hk : Nat.count (fun i => w ∈ C i) j = k := Nat.count_nth_of_infinite hi k
  have h₀ : ∀ᶠ v in 𝓝 w, ∀ i ∈ Finset.range j, (v ∈ C i ↔ w ∈ C i) :=
    (eventually_all_finite (Finset.range j).finite_toSet).mpr (fun i _ => decision (hc i) w)
  filter_upwards [h₀, (hc j).isOpen.mem_nhds hj] with v hv hjv
  have he : Nat.count (fun i => v ∈ C i) j = k := by
    rw [← hk, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
      Finset.filter_congr hv]
  change Nat.nth (fun i => v ∈ C i) k = j
  rw [← he]
  exact Nat.nth_count hjv

/-- Enumerate countably many allowed options by clopen witnesses. -/
lemma label [SecondCountableTopology W] (A : ℕ → Set W) (h : ∀ i, Visible (A i)) :
    ∃ f : W → ℕ → ℕ, ∀ w, {i | w ∈ A i}.Infinite →
      (∀ k, w ∈ A (f w k)) ∧ Injective (f w) ∧ (∀ i, w ∈ A i → ∃ k, f w k = i) ∧
        ∀ k, ∀ᶠ v in 𝓝 w, f v k = f w k := by
  choose D hd ha hu _ using fun i => split_clopen (A i) (fun _ => True) (by
    intro w hw
    obtain ⟨C,hc,hx,hs⟩ := h i w hw
    exact ⟨C,hc,hx,hs,trivial⟩)
  let C := fun j => D (Nat.unpair j).1 (Nat.unpair j).2
  let digit := fun j => (Nat.unpair j).1
  let Q := fun w j => w ∈ C j
  have he (w : W) : {i | w ∈ A i} = digit '' {j | Q w j} := by
    ext i
    constructor
    · intro hi
      obtain ⟨k,hk⟩ := (ha i w).mp hi
      exact ⟨Nat.pair i k, by simpa [C,Q] using hk, by simp [digit]⟩
    · rintro ⟨j,hj,rfl⟩
      exact (ha _ w).mpr ⟨(Nat.unpair j).2,hj⟩
  have hi (w : W) : Set.InjOn digit {j | Q w j} := by
    intro i hi j hj heq
    have e : (Nat.unpair i).1 = (Nat.unpair j).1 := heq
    have h₁ : w ∈ D (Nat.unpair i).1 (Nat.unpair i).2 := hi
    rw [e] at h₁
    have e' := hu _ w _ _ h₁ hj
    exact (Nat.pair_unpair i).symm.trans (by rw [e,e',Nat.pair_unpair])
  refine ⟨fun w k => digit (Nat.nth (Q w) k), fun w hw => ?_⟩
  rw [he] at hw
  have hq : (Set.ofPred (Q w)).Infinite := Set.Infinite.of_image _ hw
  have hm := Nat.nth_mem_of_infinite hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact (ha _ w).mpr ⟨_,hm k⟩
  · intro k l e
    exact Nat.nth_injective hq (hi w (hm k) (hm l) e)
  · intro i hmem
    obtain ⟨j,hj,rfl⟩ := (Set.ext_iff.mp (he w) i).mp hmem
    exact ⟨Nat.count (Q w) j, congrArg digit (Nat.nth_count (p := Q w) hj)⟩
  · intro k
    exact (nth_stable C (fun _ => hd _ _) hq k).mono (fun _ h' => congrArg digit h')

end Split

section Machine

variable {W : Type} [TopologicalSpace W]

lemma near_res (x : Seq) (n : ℕ) : ∀ᶠ y in 𝓝 x, res y n = res x n := by
  have h := (isOpen_cylinder (fun _ => ℕ) x n).mem_nhds (self_mem_cylinder _ _)
  rw [cylinder_eq_res] at h
  exact h

lemma near_digit (x : Seq) (n : ℕ) : ∀ᶠ y in 𝓝 x, y n = x n :=
  (near_res x (n+1)).mono fun _ h => res_eq_res.mp h (Nat.lt_succ_self _)

lemma local_cont {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
    {f : T → S} {x : T} (h : ∀ᶠ y in 𝓝 x, f y = f x) : ContinuousAt f x :=
  (continuousAt_const (y := f x)).congr (EventuallyEq.symm h)

structure Machine (A : Word → Set W) where
  entry : ∀ w, w ∈ A []
  put : Word → W → ℕ → ℕ
  good : ∀ u w, w ∈ A u → ∀ k, w ∈ A (put u w k :: u)
  inj : ∀ u w, w ∈ A u → Injective (put u w)
  get : ∀ u w, w ∈ A u → ∀ i, w ∈ A (i :: u) → ∃ k, put u w k = i
  stable : ∀ u w, w ∈ A u → ∀ k, ∀ᶠ v in 𝓝 w, put u v k = put u w k

def paths (A : Word → Set W) := {p : W × Seq | ∀ n, p.1 ∈ A (res p.2 n)}

lemma machine_exists [SecondCountableTopology W] {A : Word → Set W}
    (root : ∀ w, w ∈ A []) (vis : ∀ u, Visible (A u))
    (splits : ∀ u w, w ∈ A u → {i | w ∈ A (i :: u)}.Infinite) :
    Nonempty (Machine A) := by
  choose f hf using fun u : Word => label (fun i => A (i :: u)) (fun _ => vis _)
  have he := fun u w hw => hf u w (splits u w hw)
  exact ⟨⟨root, f, fun u w h => (he u w h).1, fun u w h => (he u w h).2.1,
    fun u w h => (he u w h).2.2.1, fun u w h => (he u w h).2.2.2⟩⟩

namespace Machine
variable {A : Word → Set W} (M : Machine A)

def state (w : W) (x : Seq) : ℕ → Word
  | 0 => []
  | n+1 => M.put (state w x n) w (x n) :: state w x n

def output (w : W) (x : Seq) : Seq := fun n => M.put (M.state w x n) w (x n)

def decode (w : W) (y : Seq) : Seq := fun n => invFun (M.put (res y n) w) (y n)

lemma trace (w : W) (x : Seq) (n : ℕ) : res (M.output w x) n = M.state w x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [res_succ, ih]; rfl

lemma valid (w : W) (x : Seq) (n : ℕ) : w ∈ A (M.state w x n) := by
  induction n with
  | zero => exact M.entry w
  | succ n ih => exact M.good _ w ih _

lemma enters (w : W) (x : Seq) : (w,M.output w x) ∈ paths A := by
  intro n
  exact (M.trace w x n).symm ▸ M.valid w x n

lemma left (w : W) (x : Seq) : M.decode w (M.output w x) = x := by
  funext n
  unfold decode
  rw [M.trace]
  exact leftInverse_invFun (M.inj _ _ (M.valid w x n)) _

lemma back {w : W} {y : Seq} (m : ℕ) (h : ∀ n ≤ m, w ∈ A (res y n)) :
    res (M.output w (M.decode w y)) m = res y m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e := ih (fun n hn => h n (Nat.le_succ_of_le hn))
    have h' := M.get _ w (h m (Nat.le_succ m)) (y m) (h _ le_rfl)
    rw [res_succ, e, res_succ]
    have se := (M.trace w (M.decode w y) m).symm.trans e
    unfold output
    rw [se]
    exact congrArg (fun i => i :: res y m) (invFun_eq h')

lemma right {w : W} {y : Seq} (h : (w,y) ∈ paths A) : M.output w (M.decode w y) = y :=
  res_injective (funext fun m => M.back m (fun n _ => h n))

lemma stable_state (p : W × Seq) (n : ℕ) :
    ∀ᶠ q in 𝓝 p, M.state q.1 q.2 n = M.state p.1 p.2 n := by
  induction n with
  | zero => exact Eventually.of_forall (fun _ => rfl)
  | succ n ih =>
    have h := continuous_fst.continuousAt.eventually (M.stable _ _ (M.valid p.1 p.2 n) (p.2 n))
    have g := continuous_snd.continuousAt.eventually (near_digit p.2 n)
    filter_upwards [ih, h, g] with q hq hu hv
    rw [state,state,hq,hv,hu]

lemma forwards : Continuous (fun p : W × Seq => M.output p.1 p.2) := by
  refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun p => local_cont ?_
  filter_upwards [M.stable_state p (i+1)] with q h
  rw [← M.trace, ← M.trace] at h
  exact res_eq_res.mp h (Nat.lt_succ_self i)

lemma backwards : Continuous (fun p : paths A => M.decode p.val.1 p.val.2) := by
  refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun p => local_cont ?_
  let k := M.decode p.val.1 p.val.2 i
  have hk : M.put (res p.val.2 i) p.val.1 k = p.val.2 i :=
    invFun_eq (M.get _ _ (p.prop i) _ (p.prop (i+1)))
  have ht := (continuous_fst.comp continuous_subtype_val).continuousAt.eventually
    (M.stable _ _ (p.prop i) k)
  have hs := (continuous_snd.comp continuous_subtype_val).continuousAt.eventually
    (near_res p.val.2 (i+1))
  filter_upwards [ht,hs] with q hq he
  have he' : res q.val.2 (i+1) = res p.val.2 (i+1) := he
  rw [res_succ, res_succ, List.cons.injEq] at he'
  have hinj := M.inj _ _ (q.prop i)
  dsimp only [comp_apply] at hq
  apply hinj
  change M.put (res q.val.2 i) q.val.1 (invFun _ (q.val.2 i)) =
    M.put (res q.val.2 i) q.val.1 k
  rw [invFun_eq (M.get _ _ (q.prop i) _ (q.prop (i+1))),he'.1,he'.2,hq,hk]

def equiv : (W × Seq) ≃ₜ paths A where
  toFun p := ⟨(p.1, M.output p.1 p.2), M.enters _ _⟩
  invFun p := (p.val.1, M.decode p.val.1 p.val.2)
  left_inv p := Prod.ext rfl (M.left p.1 p.2)
  right_inv p := Subtype.ext (Prod.ext rfl (M.right p.prop))
  continuous_toFun := (continuous_fst.prodMk M.forwards).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk M.backwards

end Machine
end Machine

section Gates

/-- At each later digit the test becomes strictly stronger but can be
tightened by an arbitrarily small amount. -/
def tighten (a : ℝ) (i : ℕ) := a + 2 * (1 - a) / (i + 3 : ℝ)

lemma tighten_gt {a : ℝ} (h : a < 1) (i : ℕ) : a < tighten a i := by
  unfold tighten
  exact lt_add_of_pos_right _ (by have := sub_pos.mpr h; positivity)

lemma tighten_lt {a : ℝ} (h : a < 1) (i : ℕ) : tighten a i < 1 := by
  unfold tighten
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr h.le)]

lemma tighten_slow {a b : ℝ} (h : a < b) : ∀ᶠ i in atTop, tighten a i < b := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * (1 - a) / (b - a))
  filter_upwards [eventually_ge_atTop N] with i hi
  unfold tighten
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  exact (div_lt_iff₀ (sub_pos.mpr h)).mp (lt_of_lt_of_le hN (by
    exact (Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right (by norm_num)))) |>.trans_le
      (le_of_eq (mul_comm _ _))

def threshold (d : ℕ) : Word → ℝ
  | [] => -1
  | i :: u => if d ≤ u.length then tighten (threshold d u) i else -1

lemma threshold_start (d : ℕ) (u : Word) (h : u.length ≤ d) : threshold d u = -1 := by
  cases u with
  | nil => rfl
  | cons i u =>
    rw [threshold,if_neg]
    simpa using h

lemma threshold_lt (d : ℕ) (u : Word) : threshold d u < 1 := by
  induction u with
  | nil => norm_num [threshold]
  | cons i u ih =>
    rw [threshold]
    split
    · exact tighten_lt ih i
    · norm_num

def firstN (u : Word) (k : ℕ) := u.drop (u.length - k)

lemma firstN_cons (i : ℕ) (u : Word) {k : ℕ} (h : k ≤ u.length) :
    firstN (i :: u) k = firstN u k := by
  simp only [firstN,List.length_cons]
  rw [show u.length + 1 - k = (u.length - k) + 1 by omega, List.drop_succ_cons]

lemma firstN_res (x : Seq) {k n : ℕ} (h : k ≤ n) : firstN (res x n) k = res x k := by
  induction n, h using Nat.le_induction with
  | base => simp [firstN]
  | succ n he ih =>
    rw [res_succ, firstN_cons _ _ (by simpa using he),ih]

variable {W : Type} [MetricSpace W]

structure Gate (W : Type) [MetricSpace W] where
  center : W
  radius : ℝ
  hr : 0 < radius
  stem : Seq
  len : ℕ

namespace Gate

def region (g : Gate W) := Metric.ball g.center g.radius ×ˢ cylinder g.stem g.len
def delay (g : Gate W) (i : ℕ) := i + g.len
def level (g : Gate W) (w : W) := dist w g.center / g.radius

lemma region_iff (g : Gate W) (w : W) (x : Seq) :
    (w,x) ∈ g.region ↔ g.level w < 1 ∧ res x g.len = res g.stem g.len := by
  simp only [level, div_lt_one g.hr,region,mem_prod,Metric.mem_ball,cylinder_eq_res,mem_ofPred_eq]

lemma nonneg (g : Gate W) (w : W) : 0 ≤ g.level w :=
  div_nonneg dist_nonneg g.hr.le

def fires (g : Gate W) (X : Set (W × Seq)) (i : ℕ) (u : Word) : Prop :=
  Disjoint g.region X ∧ g.delay i ≤ u.length ∧ firstN u g.len = res g.stem g.len

lemma fires_cons {g : Gate W} {X : Set (W × Seq)} {i j : ℕ} {u : Word}
    (h : g.fires X i u) : g.fires X i (j :: u) := by
  refine ⟨h.1, by simpa using Nat.le_succ_of_le h.2.1, ?_⟩
  rw [firstN_cons _ _ (le_trans (Nat.le_add_left _ _) h.2.1), h.2.2]

lemma fires_seq {g : Gate W} {X : Set (W × Seq)} {i n : ℕ} {x : Seq}
    (h : g.fires X i (res x n)) : g.len ≤ n ∧ res x g.len = res g.stem g.len := by
  have ht : g.len ≤ n := by
    have := h.2.1
    rw [res_length,delay] at this
    omega
  exact ⟨ht,(firstN_res x ht).symm.trans h.2.2⟩

end Gate

def garden (G : ℕ → Gate W) (X : Set (W × Seq)) (u : Word) : Set W :=
  {w | ∀ i, (G i).fires X i u → threshold ((G i).delay i) u < (G i).level w}

variable (G : ℕ → Gate W) (X : Set (W × Seq))

lemma garden_root (w : W) : w ∈ garden G X [] := by
  intro i _
  exact lt_of_lt_of_le (by norm_num [threshold]) ((G i).nonneg w)

lemma garden_mono {w : W} {u : Word} {j : ℕ} (h : w ∈ garden G X (j :: u)) :
    w ∈ garden G X u := by
  intro i hi
  have hh := h i (Gate.fires_cons hi)
  rw [threshold, if_pos hi.2.1] at hh
  exact (tighten_gt (threshold_lt _ _) _).trans hh

lemma length_of_fires {g : Gate W} {u : Word} {i : ℕ} (h : g.fires X i u) :
    i ≤ u.length := le_trans (Nat.le_add_right _ _) h.2.1

lemma garden_split (u : Word) (w : W) (hw : w ∈ garden G X u) :
    {j | w ∈ garden G X (j :: u)}.Infinite := by
  have he (i : ℕ) : ∀ᶠ j in atTop, (G i).fires X i (j :: u) →
      threshold ((G i).delay i) (j :: u) < (G i).level w := by
    by_cases hd : (G i).delay i ≤ u.length
    · by_cases hf : (G i).fires X i u
      · filter_upwards [tighten_slow (hw i hf)] with j hj
        intro _
        rwa [threshold,if_pos hd]
      · refine Eventually.of_forall fun j h => (hf ⟨h.1,hd,?_⟩).elim
        exact (firstN_cons j u (le_trans (Nat.le_add_left _ _) hd)).symm.trans h.2.2
    · refine Eventually.of_forall fun j _ => ?_
      rw [threshold,if_neg hd]
      exact lt_of_lt_of_le (by norm_num) ((G i).nonneg w)
  have he' : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (u.length+2), (G i).fires X i (j :: u) →
      threshold ((G i).delay i) (j :: u) < (G i).level w :=
    (eventually_all_finite (Finset.range (u.length+2)).finite_toSet).mpr (fun i _ => he i)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he'
  refine (Set.Ici_infinite N).mono (fun j hj i hi => hN j hj i ?_ hi)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (length_of_fires _ hi))

def CutBase (W : Type) [MetricSpace W] : Prop :=
  ∀ c : W, ∀ r : ℝ, Visible {w | r < dist w c}

lemma garden_visible (h : CutBase W) (u : Word) : Visible (garden G X u) := by
  intro w hw
  have aux (i : ℕ) : ∃ C : Set W, IsClopen C ∧ w ∈ C ∧
      ∀ v ∈ C, (G i).fires X i u → threshold ((G i).delay i) u < (G i).level v := by
    by_cases hf : (G i).fires X i u
    · have h₀ := (lt_div_iff₀ (G i).hr).mp (hw i hf)
      obtain ⟨C,hc,hx,hs⟩ := h (G i).center _ w h₀
      exact ⟨C,hc,hx,fun v hv _ => (lt_div_iff₀ (G i).hr).mpr (hs hv)⟩
    exact ⟨univ,isClopen_univ,mem_univ _,fun _ _ h' => (hf h').elim⟩
  choose D hd hx hs using aux
  refine ⟨⋂ i ∈ Finset.range (u.length+1), D i,
    isClopen_biInter_finset (fun i _ => hd i), mem_iInter₂.mpr (fun i _ => hx i),?_⟩
  intro v hv i hi
  exact hs i v (mem_iInter₂.mp hv _ (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (length_of_fires _ hi)))) hi

lemma paths_include : X ⊆ paths (garden G X) := by
  rintro ⟨w,x⟩ hx n i hi
  by_contra! h
  have hh := Gate.fires_seq hi
  have ht := lt_of_le_of_lt h (threshold_lt _ _)
  exact Set.disjoint_left.mp hi.1 (((G i).region_iff w x).mpr ⟨ht,hh.2⟩) hx

lemma paths_closed : IsClosed (paths (garden G X)) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨w,x⟩ h
  change ¬∀ n i, (G i).fires X i (res x n) →
    threshold ((G i).delay i) (res x n) < (G i).level w at h
  push Not at h
  obtain ⟨n,i,hi,hle⟩ := h
  have hf : (G i).fires X i (res x (n+1)) := Gate.fires_cons hi
  have hlt : (G i).level w < threshold ((G i).delay i) (res x (n+1)) := by
    rw [res_succ,threshold,if_pos hi.2.1]
    exact lt_of_le_of_lt hle (tighten_gt (threshold_lt _ _) _)
  have hc : Continuous (fun p : W × Seq => (G i).level p.1) :=
    (continuous_fst.dist continuous_const).div_const _
  have h₁ := (isOpen_lt hc (continuous_const
    (y := threshold ((G i).delay i) (res x (n+1))))).mem_nhds
    (show (w,x) ∈ {_p : W × Seq | (G i).level _p.1 <
      threshold ((G i).delay i) (res x (n+1))} from hlt)
  have h₂ : ∀ᶠ p in 𝓝 (w,x), res p.2 (n+1) = res x (n+1) :=
    (continuous_snd.continuousAt (x := (w,x))).eventually (near_res x (n+1))
  filter_upwards [h₁,h₂] with p hp he
  intro hmem
  have hgood := hmem (n+1)
  rw [he] at hgood
  exact not_lt_of_ge (le_of_lt (hgood i hf)) hp

/-- If some test fails, the failed test already certifies disjointness
with X before the offending digit. Thus relabeling back into the tree
does not send any point of the complement to X. -/
lemma rescued (M : Machine (garden G X)) (w : W) (x : Seq)
    (hx : (w,x) ∉ X) : (w,M.output w (M.decode w x)) ∉ X := by
  intro h
  let y := M.output w (M.decode w x)
  have hv : ∀ n, w ∈ garden G X (res x n) := by
    intro n
    induction n with
    | zero => exact garden_root _ _ _
    | succ n ih =>
      have prior : ∀ k ≤ n, w ∈ garden G X (res x k) := by
        intro k hk
        induction n, hk using Nat.le_induction with
        | base => exact ih
        | succ m hm hrec => exact hrec (garden_mono G X ih)
      have e : res y n = res x n := M.back n prior
      intro i hf
      by_cases hd : (G i).delay i ≤ n
      · have hk : (G i).len ≤ n := le_trans (Nat.le_add_left _ _) hd
        have eh : res y (G i).len = res x (G i).len :=
          res_eq_res.mpr fun _ hj => res_eq_res.mp e (lt_of_lt_of_le hj hk)
        by_contra! hle
        have ht := lt_of_le_of_lt hle (threshold_lt _ _)
        exact Set.disjoint_left.mp hf.1 (((G i).region_iff w y).mpr
          ⟨ht,eh.trans (Gate.fires_seq hf).2⟩) h
      · rw [res_succ,threshold,if_neg (by simpa using hd)]
        exact lt_of_lt_of_le (by norm_num) ((G i).nonneg w)
  have he : y = x := M.right hv
  change (w,y) ∈ X at h
  exact hx (he ▸ h)

lemma product_cylinder {U : Set (W × Seq)} (ho : IsOpen U) {w : W} {x : Seq}
    (hu : (w,x) ∈ U) :
    ∃ V : Set W, ∃ n : ℕ, IsOpen V ∧ w ∈ V ∧ V ×ˢ cylinder x n ⊆ U := by
  obtain ⟨V,Z,hv,hz,hw,hx,hs⟩ := isOpen_prod_iff.mp ho w x hu
  obtain ⟨_,⟨y,n,rfl⟩,hxy,hz'⟩ := (isTopologicalBasis_cylinders
    (fun _ => ℕ)).exists_subset_of_mem_open hx hz
  exact ⟨V,n,hv,hw, (Set.prod_mono (Subset.refl _) ((mem_cylinder_iff_eq.mp hxy).subset.trans hz')).trans hs⟩

lemma relative_thin (M : Machine (garden G X)) (h : CutBase W)
    (hc : IsClosed X) (hn : IsNowhereDense X) :
    IsNowhereDense (Subtype.val ⁻¹' X : Set (paths (garden G X))) := by
  rw [(hc.preimage continuous_subtype_val).isNowhereDense_iff]
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨p,hp⟩
  obtain ⟨U,ho,he⟩ := isOpen_induced_iff.mp (isOpen_interior
    (s := (Subtype.val ⁻¹' X : Set (paths (garden G X)))))
  have hu : p.val ∈ U := by exact (show p ∈ Subtype.val ⁻¹' U by rwa [he])
  obtain ⟨V,m,hv,hw,hs⟩ := product_cylinder ho (w := p.val.1) (x := p.val.2) hu
  let D := ⋂ n ∈ Finset.range (m+1), garden G X (res p.val.2 n)
  have hd : IsOpen D := isOpen_biInter_finset (fun _ _ => (garden_visible G X h _).isOpen)
  have hpd : p.val.1 ∈ D := mem_iInter₂.mpr fun n _ => p.prop n
  have hne : ((V ∩ D) ×ˢ cylinder p.val.2 m).Nonempty :=
    ⟨p.val,⟨hw,hpd⟩,self_mem_cylinder _ _⟩
  have hdense := interior_eq_empty_iff_dense_compl.mp (hc.isNowhereDense_iff.mp hn)
  obtain ⟨⟨w,x⟩,hx,⟨hw',hd'⟩,he'⟩ := hdense.exists_mem_open
    ((hv.inter hd).prod (isOpen_cylinder _ _ _)) hne
  let y := M.output w (M.decode w x)
  have back : res y m = res x m := by
    apply M.back
    intro n hn
    have e : res x n = res p.val.2 n := res_eq_res.mpr fun j hj =>
      mem_cylinder_iff.mp he' j (lt_of_lt_of_le hj hn)
    rw [e]
    exact mem_iInter₂.mp hd' n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hy : y ∈ cylinder p.val.2 m := by
    rw [cylinder_eq_res] at he' ⊢
    exact back.trans he'
  let q : paths (garden G X) := ⟨(w,y), M.enters _ _⟩
  have hq : q ∈ Subtype.val ⁻¹' U := hs ⟨hw',hy⟩
  rw [he] at hq
  have hq' := interior_subset hq
  exact rescued G X M w x hx hq'

/-- We need just one box inside each nonempty basic open set. -/
lemma gate_sequence [SecondCountableTopology W] [Nonempty W] :
    ∃ G : ℕ → Gate W, ∀ U : Set (W × Seq), IsOpen U → U.Nonempty →
      ∃ i, (G i).region ⊆ U := by
  obtain ⟨B,hc,hne,hb⟩ := exists_countable_basis (W × Seq)
  obtain ⟨b,hb',_,_⟩ := hb.exists_subset_of_mem_open (mem_univ
    (Classical.arbitrary (W × Seq))) isOpen_univ
  obtain ⟨V,rfl⟩ := hc.exists_eq_range ⟨b,hb'⟩
  have aux (i : ℕ) : ∃ g : Gate W, g.region ⊆ V i := by
    have hv := mem_range_self i (f := V)
    obtain ⟨⟨w,x⟩,hx⟩ := nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem hv hne)
    obtain ⟨D,n,hd,hw,hs⟩ := product_cylinder (hb.isOpen hv) hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hd w hw
    exact ⟨⟨w,r,hr,x,n⟩,(Set.prod_mono hsub (Subset.refl _)).trans hs⟩
  choose G hg using aux
  refine ⟨G, ?_⟩
  rintro U ho ⟨x,hx⟩
  obtain ⟨_,⟨i,rfl⟩,_,hs⟩ := hb.exists_subset_of_mem_open hx ho
  exact ⟨i,(hg i).trans hs⟩

lemma paths_thin (basis : ∀ U : Set (W × Seq), IsOpen U → U.Nonempty →
      ∃ i, (G i).region ⊆ U) (hc : IsClosed X) (hn : IsNowhereDense X) :
    IsNowhereDense (paths (garden G X)) := by
  rw [(paths_closed G X).isNowhereDense_iff]
  apply not_nonempty_iff_eq_empty.mp
  intro hi
  have hdense := interior_eq_empty_iff_dense_compl.mp (hc.isNowhereDense_iff.mp hn)
  obtain ⟨p,hp,hp'⟩ := hdense.exists_mem_open isOpen_interior hi
  obtain ⟨i,hi⟩ := basis _ (isOpen_interior.inter hc.isOpen_compl) ⟨p,hp',hp⟩
  let d := (G i).delay i
  let x := update (G i).stem d 0
  have hlen : (G i).len ≤ d := Nat.le_add_left _ _
  have hx : res x (G i).len = res (G i).stem (G i).len := by
    refine res_eq_res.mpr fun j hj => ?_
    exact update_of_ne (lt_of_lt_of_le hj hlen).ne _ _
  have hf : (G i).fires X i (res x d) := by
    refine ⟨Set.disjoint_left.mpr fun _ h => (hi h).2, ?_, ?_⟩
    · rw [res_length]
    · exact (firstN_res x hlen).trans hx
  have hr : ((G i).center, x) ∈ (G i).region :=
    ((G i).region_iff _ _).mpr ⟨by simp [Gate.level],hx⟩
  have hp := interior_subset (hi hr).1
  have h := hp (d+1) i (Gate.fires_cons hf)
  change threshold d (res x (d+1)) < (G i).level (G i).center at h
  rw [res_succ, threshold, if_pos (by simp),threshold_start d _ (by simp)] at h
  norm_num [x,tighten,Gate.level] at h

/-- A fiber-preserving enlargement for any second countable metric base
where strict distance superlevels are unions of clopens. -/
theorem enlarge_product [SecondCountableTopology W] [Nonempty W]
    (h : CutBase W) (hc : IsClosed X) (hn : IsNowhereDense X) :
    ∃ Y : Set (W × Seq), IsClosed Y ∧ IsNowhereDense Y ∧ X ⊆ Y ∧
      IsNowhereDense (Subtype.val ⁻¹' X : Set Y) ∧
      ∃ e : (W × Seq) ≃ₜ Y, ∀ p, (e p).val.1 = p.1 := by
  obtain ⟨G,hG⟩ := gate_sequence (W := W)
  obtain ⟨M⟩ := machine_exists (garden_root G X) (garden_visible G X h) (garden_split G X)
  exact ⟨_,paths_closed G X, paths_thin G X hG hc hn, paths_include G X,
    relative_thin G X M h hc hn, M.equiv, fun _ => rfl⟩

end Gates

section IrrationalSpace

abbrev P := {x : ℝ // Irrational x}

/-- Strict cuts at rationals are clopen along an irrational-valued map. -/
lemma below {W : Type} [TopologicalSpace W] {f : W → ℝ} (hf : Continuous f)
    (hi : ∀ w, Irrational (f w)) (r : ℚ) : IsClopen {w | f w < r} := by
  refine ⟨?_, isOpen_lt hf continuous_const⟩
  have E : {w | f w < r} = {w | f w ≤ r} := by
    ext w
    change f w < (r:ℝ) ↔ f w ≤ (r:ℝ)
    exact ⟨fun h => le_of_lt h,fun h => lt_of_le_of_ne h ((hi w).ne_rat r)⟩
  rw [E]
  exact isClosed_le hf continuous_const

lemma small_cut {W : Type} [TopologicalSpace W] {f : W → ℝ} (hf : Continuous f)
    (hi : ∀ w, Irrational (f w)) (w : W) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : Set W, IsClopen C ∧ w ∈ C ∧ ∀ z ∈ C, dist (f z) (f w) < δ := by
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (sub_lt_self (f w) hd)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (lt_add_of_pos_right (f w) hd)
  refine ⟨_,(below hf hi b).diff (below hf hi a), ⟨hb, not_lt.mpr ha'.le⟩, ?_⟩
  rintro z ⟨hz,hz'⟩
  change f z < (b:ℝ) at hz
  change ¬ f z < (a:ℝ) at hz'
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

lemma rat_limit {U : Set P} (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ q : ℚ, (q : ℝ) ∈ closure (Subtype.val '' U : Set ℝ) := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨x,hx⟩ := hne
  have hD : Dense (range (Rat.cast : ℚ → ℝ)) := Rat.denseRange_cast
  obtain ⟨_,⟨q,rfl⟩,hq⟩ := hD.exists_mem_open hV ⟨x.val,hx⟩
  refine ⟨q,closure_mono ?_ (dense_irrational.open_subset_closure_inter hV hq)⟩
  rintro y ⟨hy,hi⟩
  exact ⟨⟨y,hi⟩,hy,rfl⟩

/-- At each level split into infinitely many small clopens, avoiding one
prescribed rational and one further rational limit point of the parent. -/
lemma divide (U : Set P) (hu : IsClopen U) (hne : U.Nonempty) (q : ℚ)
    (r : ℝ) (hr : 0 < r) :
    ∃ D : ℕ → Set P, (∀ i, IsClopen (D i) ∧ (D i).Nonempty ∧ D i ⊆ U ∧
        (q:ℝ) ∉ closure (Subtype.val '' D i) ∧
        ∀ x ∈ D i, ∀ y ∈ D i, dist x y ≤ r) ∧
      ∀ x ∈ U, ∃! i, x ∈ D i := by
  obtain ⟨b,hb⟩ := rat_limit hu.isOpen hne
  let good := fun C : Set P => (q:ℝ) ∉ closure (Subtype.val '' C) ∧
    (b:ℝ) ∉ closure (Subtype.val '' C) ∧ ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ r
  have aux (x : P) (hx : x ∈ U) :
      ∃ V : Set P, IsClopen V ∧ x ∈ V ∧ V ⊆ U ∧ good V := by
    let d := min (min (dist (q:ℝ) x.val) (dist (b:ℝ) x.val)) r / 3
    have hd : 0 < d := by
      have hq := dist_pos.mpr (x.prop.ne_rat q).symm
      have hb := dist_pos.mpr (x.prop.ne_rat b).symm
      unfold d
      positivity
    obtain ⟨C,hc,hx',hs⟩ :=
      small_cut (continuous_subtype_val (p := Irrational)) (fun y => y.prop) x hd
    have hcl : closure (Subtype.val '' (U ∩ C) : Set ℝ) ⊆ Metric.closedBall x.val d := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      rintro _ ⟨y,hy,rfl⟩
      exact Metric.mem_closedBall.mpr (hs y hy.2).le
    have hb' : d < dist (q:ℝ) x.val ∧ d < dist (b:ℝ) x.val ∧ 2*d ≤ r := by
      have hle : d * 3 ≤ min (min (dist (q:ℝ) x.val) (dist (b:ℝ) x.val)) r := by
        unfold d; linarith
      rw [le_min_iff,le_min_iff] at hle
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨U ∩ C,hu.inter hc,⟨hx,hx'⟩,inter_subset_left, ?_, ?_, ?_⟩
    · exact fun h => (not_le.mpr hb'.1) (Metric.mem_closedBall.mp (hcl h))
    · exact fun h => (not_le.mpr hb'.2.1) (Metric.mem_closedBall.mp (hcl h))
    · intro a ha z hz
      have h₁ : dist a x < d := hs a ha.2
      have h₂ : dist z x < d := hs z hz.2
      linarith [dist_triangle_right a z x]
  obtain ⟨C,hc,he,hu',hv⟩ := split_clopen U good aux
  let I := {i | (C i).Nonempty}
  have inf : I.Infinite := by
    intro hfin
    have hcl : closure (Subtype.val '' U : Set ℝ) ⊆
        ⋃ i ∈ I, closure (Subtype.val '' C i : Set ℝ) := by
      refine closure_minimal ?_ (hfin.isClosed_biUnion (fun _ _ => isClosed_closure))
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := (he x).mp hx
      exact mem_iUnion₂.mpr ⟨i,⟨x,hi⟩,subset_closure ⟨x,hi,rfl⟩⟩
    obtain ⟨i,hi,hbi⟩ := mem_iUnion₂.mp (hcl hb)
    obtain ⟨V,hV,hs⟩ := hv i hi
    exact hV.2.1 (closure_mono (Set.image_mono hs) hbi)
  have : Infinite I := infinite_coe_iff.mpr inf
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := I)
  refine ⟨fun i => C (e i).val, ?_, ?_⟩
  · intro i
    obtain ⟨V,hV,hs⟩ := hv _ (e i).prop
    refine ⟨hc _,(e i).prop, fun x hx => (he x).mpr ⟨_,hx⟩,?_,?_⟩
    · exact fun h => hV.1 (closure_mono (Set.image_mono hs) h)
    · exact fun x hx y hy => hV.2.2 x (hs hx) y (hs hy)
  · intro x hx
    obtain ⟨i,hi⟩ := (he x).mp hx
    obtain ⟨j,hj⟩ := e.surjective ⟨i,x,hi⟩
    have hj' : x ∈ C (e j).val := by rw [hj]; exact hi
    exact ⟨j,hj',fun k hk => e.injective (Subtype.ext (hu' x _ _ hk hj'))⟩

def mesh (n : ℕ) := 1 / (n + 1 : ℝ)

lemma irr_scheme (q : ℕ → ℚ) :
    ∃ C : Word → Set P, C [] = univ ∧
      (∀ u, IsClopen (C u) ∧ (C u).Nonempty) ∧
      (∀ u i, C (i :: u) ⊆ C u ∧
        (q u.length : ℝ) ∉ closure (Subtype.val '' C (i :: u)) ∧
        ∀ x ∈ C (i :: u), ∀ y ∈ C (i :: u), dist x y ≤ mesh u.length) ∧
      ∀ u x, x ∈ C u → ∃! i, x ∈ C (i :: u) := by
  let V := {U : Set P // IsClopen U ∧ U.Nonempty}
  have hP : (univ : Set P).Nonempty := by
    obtain ⟨x,hx,-⟩ := exists_irrational_btwn (show (0:ℝ) < 1 by norm_num)
    exact ⟨⟨x,hx⟩,mem_univ _⟩
  choose D hd hr using fun n (U : V) => divide U.val U.prop.1 U.prop.2 (q n) (mesh n)
    (by unfold mesh; positivity)
  let f : Word → V := List.rec (motive := fun _ => V)
    ⟨univ,isClopen_univ,hP⟩ (fun i u T => ⟨D u.length T i,
      (hd u.length T i).1, (hd u.length T i).2.1⟩)
  exact ⟨fun u => (f u).val, rfl, fun u => (f u).prop,
    fun u i => (hd u.length (f u) i).2.2, fun u => hr u.length (f u)⟩

lemma cant_space (C : Word → Set P) (q : ℕ → ℚ) (hq : Surjective q)
    (hc : ∀ u, IsClopen (C u) ∧ (C u).Nonempty)
    (hs : ∀ u i, C (i :: u) ⊆ C u ∧
        (q u.length : ℝ) ∉ closure (Subtype.val '' C (i :: u)) ∧
        ∀ x ∈ C (i :: u), ∀ y ∈ C (i :: u), dist x y ≤ mesh u.length) :
    ∃ F : Seq → P, Continuous F ∧ ∀ x n, F x ∈ C (res x n) := by
  let A (u : Word) : Set ℝ := closure (Subtype.val '' C u)
  have ant : CantorScheme.Antitone A := fun u i => closure_mono (Set.image_mono (hs u i).1)
  have cl : CantorScheme.ClosureAntitone A := ant.closureAntitone (fun _ => isClosed_closure)
  have ne (u) : (A u).Nonempty := ((hc u).2.image Subtype.val).mono subset_closure
  have sm : CantorScheme.VanishingDiam A := by
    intro x
    rw [← tendsto_add_atTop_iff_nat 1]
    have ht : Tendsto (fun n => ENNReal.ofReal (mesh n)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero,mesh] using ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall (fun _ => zero_le)) ?_
    refine Eventually.of_forall fun n => ?_
    dsimp only [A]
    rw [res_succ, Metric.ediam_closure]
    apply Metric.ediam_le_of_forall_dist_le
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    change dist a b ≤ mesh n
    simpa using (hs (res x n) (x n)).2.2 a ha b hb
  have htot := cl.map_of_vanishingDiam sm ne
  let f (x : Seq) : (CantorScheme.inducedMap A).1 := ⟨x, by rw [htot]; exact mem_univ _⟩
  let g (x : Seq) := (CantorScheme.inducedMap A).2 (f x)
  have hm (x : Seq) (n) : g x ∈ A (res x n) := CantorScheme.map_mem (f x) n
  have hi (x : Seq) : Irrational (g x) := by
    rintro ⟨r,hr⟩
    obtain ⟨n,rfl⟩ := hq r
    have hh := (hs (res x n) (x n)).2.1
    rw [res_length,hr] at hh
    exact hh (hm x (n+1))
  have hg : Continuous g := sm.map_continuous.comp (continuous_id.subtype_mk _)
  refine ⟨fun x => ⟨g x,hi x⟩,hg.subtype_mk _,?_⟩
  intro x n
  have h := (Topology.IsEmbedding.subtypeVal (p := Irrational)).closure_eq_preimage_closure_image
    (C (res x n))
  rw [(hc _).1.isClosed.closure_eq] at h
  rw [h]
  exact hm x n

lemma irr_baire : Nonempty (P ≃ₜ Seq) := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  obtain ⟨C,h0,hc,hs,hr⟩ := irr_scheme q
  obtain ⟨F,hF,hm⟩ := cant_space C q hq hc hs
  let next := fun (x : P) (u : Word) => if h : x ∈ C u then (hr u x h).choose else 0
  have hn {x : P} {u : Word} (h : x ∈ C u) : x ∈ C (next x u :: u) := by
    rw [show next x u = (hr u x h).choose by simp [next,h]]
    exact (hr u x h).choose_spec.1
  let stem (x : P) : ℕ → Word := Nat.rec [] (fun _ u => next x u :: u)
  let G (x : P) : Seq := fun n => next x (stem x n)
  have he (x : P) (n : ℕ) : res (G x) n = stem x n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [res_succ, ih]
  have hg (x : P) (n : ℕ) : x ∈ C (res (G x) n) := by
    rw [he]
    induction n with
    | zero => change x ∈ C []; rw [h0]; exact mem_univ _
    | succ n ih => exact hn ih
  have hprefix (x : P) (y : Seq) (n : ℕ) (h : x ∈ C (res y n)) :
      res (G x) n = res y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hp := (hs (res y n) (y n)).1 h
      have hb := hg x (n+1)
      rw [res_succ, ih hp] at hb ⊢
      rw [res_succ, (hr _ _ hp).unique hb h]
  have hG : Continuous G := by
    refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun x => local_cont ?_
    filter_upwards [(hc _).1.isOpen.mem_nhds (hg x (i+1))] with y hy
    exact res_eq_res.mp (hprefix y (G x) (i+1) hy) (Nat.lt_succ_self _)
  have hgf (x : Seq) : G (F x) = x :=
    res_injective (funext fun n => hprefix _ _ _ (hm x n))
  have hfg (x : P) : F (G x) = x := by
    have hle (n : ℕ) : dist (F (G x)) x ≤ mesh n := by
      have h := (hs (res (G x) n) (G x n)).2.2 _ (hm _ (n+1)) _ (hg _ (n+1))
      rwa [res_length] at h
    have h' : dist (F (G x)) x ≤ 0 :=
      ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (Eventually.of_forall hle)
    exact dist_eq_zero.mp (le_antisymm h' dist_nonneg)
  exact ⟨⟨⟨G, F, hfg, hgf⟩, hG, hF⟩⟩

end IrrationalSpace

section Hilbert

open OMA.S_mo_386098

abbrev L2 := lp (fun _ : ℕ => ℝ) 2
abbrev E := completeErdosSpace
abbrev Slice (k : ℕ) := {w : L2 // w ∈ E ∧ w k = Real.sqrt 2}

lemma eval_cont (i : ℕ) : Continuous (fun x : L2 => x i) :=
  (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 2 i).continuous

def overwrite (x : L2) (k : ℕ) (r : ℝ) : L2 := x + lp.single 2 k (r - x k)

lemma set_same (x : L2) (k : ℕ) (r : ℝ) : overwrite x k r k = r := by
  simp [overwrite]

lemma set_other (x : L2) {k i : ℕ} (h : i ≠ k) (r : ℝ) : overwrite x k r i = x i := by
  simp [overwrite, Pi.single_eq_of_ne h]

lemma put_mem {x : L2} (hx : x ∈ E) (k : ℕ) {r : ℝ} (hr : Irrational r) :
    overwrite x k r ∈ E := by
  intro i
  by_cases h : i = k
  · subst i; rw [set_same]; exact hr
  rw [set_other _ h]; exact hx i

lemma put_cont {S : Type} [TopologicalSpace S] {f : S → L2} (hf : Continuous f)
    (k : ℕ) {g : S → ℝ} (hg : Continuous g) :
    Continuous (fun x => overwrite (f x) k (g x)) := by
  have hc := (lp.isometry_single (E := fun _ : ℕ => ℝ) (p := 2) k).continuous
  exact hf.add (hc.comp (hg.sub ((eval_cont k).comp hf)))

def project (k : ℕ) (x : E) : Slice k :=
  ⟨overwrite x.val k (Real.sqrt 2), put_mem x.prop k irrational_sqrt_two, set_same _ _ _⟩

lemma slice_nonempty (k : ℕ) : Nonempty (Slice k) := by
  let f (i : ℕ) := Real.sqrt 2 * (1/2 : ℝ)^i
  have sm : Summable (fun i => ‖f i‖ ^ (2 : ENNReal).toReal) := by
    have h := (summable_geometric_of_lt_one
      (show 0 ≤ (1/2:ℝ)^2 by norm_num) (by norm_num)).mul_left (Real.sqrt 2 ^ 2)
    simpa [f,Real.norm_eq_abs,mul_pow,← pow_mul,Nat.mul_comm] using h
  refine ⟨project k ⟨⟨f,memℓp_gen sm⟩, ?_⟩⟩
  intro i
  change Irrational (f i)
  simpa [f] using irrational_sqrt_two.mul_ratCast
    (show (1/2 : ℚ)^i ≠ 0 by positivity)

def coordinate (k : ℕ) : E ≃ₜ (Slice k × P) where
  toFun x := (project k x, ⟨x.val k,x.prop k⟩)
  invFun y := ⟨overwrite y.1.val k y.2.val,put_mem y.1.prop.1 k y.2.prop⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    change overwrite (overwrite x.val k (Real.sqrt 2)) k (x.val k) i = x.val i
    by_cases h : i = k
    · subst i; rw [set_same]
    rw [set_other _ h, set_other _ h]
  right_inv y := by
    apply Prod.ext
    · apply Subtype.ext
      ext i
      change overwrite (overwrite y.1.val k y.2.val) k (Real.sqrt 2) i = y.1.val i
      by_cases h : i = k
      · subst i; rw [set_same, y.1.prop.2]
      rw [set_other _ h, set_other _ h]
    · exact Subtype.ext (set_same _ _ _)
  continuous_toFun := ((put_cont continuous_subtype_val k continuous_const).subtype_mk _).prodMk
    (((eval_cont k).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (put_cont (continuous_subtype_val.comp continuous_fst) k
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

lemma small_topology : SeparableSpace L2 := by
  let f (s : Finset ℕ) (u : ℕ → ℝ) : L2 := ∑ i ∈ s, lp.single 2 i (u i)
  have hc : ∀ s, Continuous (f s) := by
    intro s
    exact continuous_finsetSum s fun i _ =>
      (lp.isometry_single (E := fun _ : ℕ => ℝ) (p := 2) i).continuous.comp (continuous_apply i)
  have hd : Dense (⋃ s, Set.range (f s)) := by
    intro x
    apply mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) x)
    exact Eventually.of_forall (fun s => mem_iUnion.mpr ⟨s,x,rfl⟩)
  exact hd.isSeparable_iff.mp (IsSeparable.iUnion fun s => isSeparable_range (hc s))

/-- A finite collection of coordinate cuts can already certify a strict
lower bound on the Hilbert-space norm. -/
lemma slice_cuts (k : ℕ) : CutBase (Slice k) := by
  intro y r x hx
  change r < dist x y at hx
  by_cases hr : r < 0
  · exact ⟨univ,isClopen_univ,mem_univ _,fun _ _ => hr.trans_le dist_nonneg⟩
  have hsq : r ^ 2 < ‖x.val - y.val‖ ^ 2 := by
    change r < dist x.val y.val at hx
    rw [dist_eq_norm] at hx
    exact pow_lt_pow_left₀ hx (not_lt.mp hr) (by decide)
  have hs : HasSum (fun i => ‖(x.val - y.val) i‖ ^ 2) (‖x.val - y.val‖ ^ 2) := by
    simpa using (lp.hasSum_norm (p := 2) (by norm_num) (x.val - y.val))
  obtain ⟨s,h₁⟩ := (hs.eventually (lt_mem_nhds hsq)).exists
  let f (z : s → ℝ) := ∑ i : s, ‖z i - y.val i.val‖ ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have hfx : r^2 < f (fun i => x.val i.val) := by
    change _ < ∑ i ∈ s, ‖(x.val - y.val) i‖ ^ 2 at h₁
    rw [← Finset.sum_attach] at h₁
    simpa [f,lp.coeFn_sub] using h₁
  obtain ⟨δ,hd,hδ⟩ := Metric.continuous_iff.mp hf _ _ (sub_pos.mpr hfx)
  choose C hc hw hs using fun i => small_cut
    ((eval_cont i).comp (continuous_subtype_val (p := fun z : L2 => z ∈ E ∧ z k = Real.sqrt 2)))
    (fun z => z.prop.1 i) x hd
  refine ⟨⋂ i ∈ s, C i, isClopen_biInter_finset (fun i _ => hc i),
    mem_iInter₂.mpr (fun i _ => hw i), ?_⟩
  intro a ha
  have hfa := hδ (a := fun i : s => a.val i.val)
    ((dist_pi_lt_iff hd).mpr fun i => hs i a (mem_iInter₂.mp ha i i.prop))
  dsimp only [comp_apply] at hfa
  rw [Real.dist_eq] at hfa
  have hle : f (fun i : s => a.val i.val) ≤ ‖a.val - y.val‖ ^ 2 := by
    have hsum := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (a.val - y.val) s
    rw [← Finset.sum_attach] at hsum
    simpa [f,lp.coeFn_sub] using hsum
  change r < dist a.val y.val
  rw [dist_eq_norm]
  by_contra! hlow
  have hi := pow_le_pow_left₀ (norm_nonneg _) hlow 2
  linarith [(abs_lt.mp hfa).1]

lemma pull_thin {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) {X : Set B} (h : IsNowhereDense X) : IsNowhereDense (e ⁻¹' X) := by
  unfold IsNowhereDense at *
  rw [← e.preimage_closure,← e.preimage_interior,h,preimage_empty]

/-- For any preassigned coordinate k the enlargement can be made by
a homeomorphism fixing every coordinate other than k. -/
theorem one_coordinate (k : ℕ) (X : Set E) (hc : IsClosed X) (hn : IsNowhereDense X) :
    ∃ Y : Set E, IsClosed Y ∧ IsNowhereDense Y ∧ X ⊆ Y ∧
      IsNowhereDense (Subtype.val ⁻¹' X : Set Y) ∧
      ∃ f : E ≃ₜ Y, ∀ x : E, ∀ i, i ≠ k → (f x).val.val i = x.val i := by
  obtain ⟨b⟩ := irr_baire
  let e := (coordinate k).trans ((Homeomorph.refl (Slice k)).prodCongr b)
  have he (x : E) : (e x).1 = project k x := rfl
  have hX : IsNowhereDense (e '' X) := by
    rw [e.image_eq_preimage_symm]
    exact pull_thin e.symm hn
  have : Nonempty (Slice k) := slice_nonempty k
  have : SeparableSpace L2 := small_topology
  have : SecondCountableTopology L2 := UniformSpace.secondCountable_of_separable _
  obtain ⟨Z,hz,ht,hsub,hrel,g,hg⟩ := enlarge_product (e '' X) (slice_cuts k)
    (e.isClosed_image.mpr hc) hX
  let Y := e ⁻¹' Z
  let h : Y ≃ₜ Z := e.sets rfl
  let f := (e.trans g).trans h.symm
  refine ⟨Y,e.isClosed_preimage.mpr hz,pull_thin e ht,
    fun x hx => hsub (mem_image_of_mem e hx), ?_, f, ?_⟩
  · have ee : (Subtype.val ⁻¹' X : Set Y) =
        h ⁻¹' (Subtype.val ⁻¹' (e '' X) : Set Z) := by
      ext y
      change y.val ∈ X ↔ e y.val ∈ e '' X
      exact (e.injective.mem_set_image).symm
    rw [ee]
    exact pull_thin h hrel
  · intro x i hi
    have hh : (e (f x).val).1 = (g (e x)).val.1 :=
      congrArg (fun z : Z => z.val.1) (h.apply_symm_apply (g (e x)))
    rw [hg, he, he] at hh
    have hr := congrArg (fun w : Slice k => w.val i) hh
    change overwrite (f x).val.val k (Real.sqrt 2) i = overwrite x.val k (Real.sqrt 2) i at hr
    rwa [set_other _ hi, set_other _ hi] at hr

end Hilbert

end FiberCopy
end

theorem OMA.solution : type_of% @OMA.S_mo_386098.main := by
  intro X hc hn
  obtain ⟨Y,hy,ht,hs,hr,f,_⟩ := FiberCopy.one_coordinate 0 X hc hn
  exact ⟨Y,hy,ht,hs,hr,⟨f.symm⟩⟩
