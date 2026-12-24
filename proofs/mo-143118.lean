import OMAStatements.S_mo_143118
open OMA.S_mo_143118
open Set 
noncomputable section
/- Two simply connected open sets with three labelled overlap components. -/
structure TwoCover (X : Type) [TopologicalSpace X] where
  U : Set X
  V : Set X
  ou : IsOpen U
  ov : IsOpen V
  cov : ∀ x, x ∈ U ∨ x ∈ V
  su : SimplyConnectedSpace U
  sv : SimplyConnectedSpace V
  label : X → Option Bool
  ol : ∀ i, IsOpen ((U ∩ V) ∩ {x | label x = i})
  rep : Option Bool → X
  rep_mem : ∀ i, rep i ∈ U ∩ V
  rep_label : ∀ i, label (rep i) = i
  join : ∀ x ∈ U ∩ V, JoinedIn (U ∩ V) x (rep (label x))

namespace WordTest

open Primrec

private abbrev Letter := Bool × Bool
private abbrev Word := List Letter

private def push (x : Letter) (w : Word) : Word :=
  List.casesOn w [x] fun y t =>
    if x.1 = y.1 ∧ x.2 = !y.2 then t else x :: y :: t

private theorem push_prim : Primrec₂ push := by
  let b (s : Letter × Word) (r : Letter × Word) :=
    if s.1.1 = r.1.1 ∧ s.1.2 = !r.1.2 then r.2 else s.1 :: r.1 :: r.2
  have hb : Primrec₂ b := by
    have hx : Primrec (fun p : (Letter × Word) × (Letter × Word) => p.1.1) :=
      fst.comp fst
    have hy : Primrec (fun p : (Letter × Word) × (Letter × Word) => p.2.1) :=
      fst.comp snd
    have ht : Primrec (fun p : (Letter × Word) × (Letter × Word) => p.2.2) :=
      snd.comp snd
    have hc := PrimrecPred.and (Primrec.eq.comp (fst.comp hx) (fst.comp hy))
      (Primrec.eq.comp (snd.comp hx) (Primrec.not.comp (snd.comp hy)))
    exact Primrec.ite hc ht (list_cons.comp hx (list_cons.comp hy ht))
  exact list_casesOn (f := fun s : Letter × Word => s.2)
    (g := fun s => [s.1]) (h := b) snd (list_cons.comp fst (const [])) hb

private theorem reduction_prim : Primrec (FreeGroup.reduce : Word → Word) := by
  exact list_rec (f := fun w : Word => w) (g := fun _ => ([] : Word))
    (h := fun _ s => push s.1 s.2.2) Primrec.id (const [])
    ((push_prim.comp (fst.comp snd) (snd.comp (snd.comp snd))).to₂)

end WordTest

theorem wpFree {G : Type} [Group G] (e : FreeGroup Bool ≃* G) : SolvableWP G := by
  refine ⟨Bool, inferInstance, inferInstance, e.toMonoidHom, e.surjective, ?_⟩
  apply PrimrecPred.computablePred
  refine (Primrec.eq.comp WordTest.reduction_prim (Primrec.const [])).of_eq ?_
  intro w
  change FreeGroup.reduce w = FreeGroup.reduce ([] : List (Bool × Bool)) ↔
    e (FreeGroup.mk w) = 1
  rw [← map_one e, e.injective.eq_iff, FreeGroup.one_eq_mk]
  exact ⟨FreeGroup.reduce.exact, FreeGroup.reduce.sound⟩


private theorem wpTransfer {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (h : SolvableWP G) : SolvableWP H := by
  obtain ⟨A, hA, cA, π, hπ, hc⟩ := h
  refine ⟨A, hA, cA, e.toMonoidHom.comp π, e.surjective.comp hπ, ?_⟩
  have he : (fun w : List (A × Bool) => (e.toMonoidHom.comp π) (FreeGroup.mk w) = 1) =
      (fun w => π (FreeGroup.mk w) = 1) := by
    funext w
    change (e (π (FreeGroup.mk w)) = 1) = _
    rw [← map_one e, e.injective.eq_iff]
  rw [he]
  exact hc

open Path.Homotopic in
theorem wpProd {X : Type} [TopologicalSpace X] (n : ℕ) (x : X) (v : Fin n → ℂ)
    (h : SolvableWP (FundamentalGroup X x)) :
    SolvableWP (FundamentalGroup (X × (Fin n → ℂ)) (x,v)) := by
  let f : FundamentalGroup (X × (Fin n → ℂ)) (x,v) →* FundamentalGroup X x :=
    FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (x,v)
  let g : FundamentalGroup X x → FundamentalGroup (X × (Fin n → ℂ)) (x,v) :=
    fun p => Path.Homotopic.prod (FundamentalGroup.toPath p) (Path.Homotopic.Quotient.refl v)
  have hgf : Function.LeftInverse g f := by
    intro p
    change Path.Homotopic.prod (projLeft (FundamentalGroup.toPath p)) (Path.Homotopic.Quotient.refl v) =
      FundamentalGroup.toPath p
    rw [Subsingleton.elim (Path.Homotopic.Quotient.refl v)
      (projRight (FundamentalGroup.toPath p))]
    exact prod_projLeft_projRight _
  have hfg : Function.RightInverse g f := by
    intro p
    exact projLeft_prod (FundamentalGroup.toPath p) (Path.Homotopic.Quotient.refl v)
  exact wpTransfer (MulEquiv.ofBijective f ⟨hgf.injective, hfg.surjective⟩).symm h


theorem TwoCover.hl {X : Type} [TopologicalSpace X] (C : TwoCover X) {x y : X}
    (p : Path x y) (hp : ∀ t, p t ∈ C.U ∩ C.V) : C.label x = C.label y := by
  have h : IsLocallyConstant (fun t => C.label (p t)) := by
    refine IsLocallyConstant.iff_isOpen_fiber.mpr fun i => ?_
    have e : (fun t => C.label (p t)) ⁻¹' {i} = p ⁻¹' ((C.U ∩ C.V) ∩ {x | C.label x = i}) := by
      ext t
      exact ⟨fun hi => ⟨hp t, hi⟩, fun hi => hi.2⟩
    rw [e]
    exact (C.ol i).preimage p.continuous
  simpa using h.apply_eq_of_preconnectedSpace 0 1

namespace Slits
variable {a b : ℝ}

def good (a b : ℝ) (z : ℂ) : Prop := z.re ≠ a ∧ z.re ≠ b

def side (a b s : ℝ) (z : ℂ) : Prop := good a b z ∨ 0 < s * z.im

def chart (a b s : ℝ) : Set (P a b) := {z | side a b s z.val}

lemma avoid {z : ℂ} {s : ℝ} (h : side a b s z) :
    z ≠ (a : ℂ) ∧ z ≠ (b : ℂ) := by
  constructor <;> intro he <;> rw [he] at h <;> simp [side, good] at h

def pt {s : ℝ} (z : ℂ) (h : side a b s z) : chart a b s := ⟨⟨z, avoid h⟩, h⟩

lemma chartOpen (a b s : ℝ) : IsOpen (chart a b s) := by
  have hr : Continuous (fun z : P a b => z.val.re) := by fun_prop
  have hi : Continuous (fun z : P a b => s * z.val.im) := by fun_prop
  exact ((isOpen_ne_fun hr (continuous_const (y := a))).inter
    (isOpen_ne_fun hr (continuous_const (y := b)))).union
      (isOpen_lt (continuous_const (y := 0)) hi)

lemma chartCov (z : P a b) : z ∈ chart a b 1 ∨ z ∈ chart a b (-1) := by
  rcases lt_trichotomy z.val.im 0 with h|h|h
  · exact Or.inr (Or.inr (by linarith : 0 < -1 * z.val.im))
  · exact Or.inl (Or.inl ⟨fun e => z.property.1 (Complex.ext e h),
      fun e => z.property.2 (Complex.ext e h)⟩)
  · exact Or.inl (Or.inr (by linarith : 0 < 1 * z.val.im))

lemma chartInt (z : P a b) :
    z ∈ chart a b 1 ∩ chart a b (-1) ↔ good a b z.val := by
  change (good a b z.val ∨ 0 < 1 * z.val.im) ∧
    (good a b z.val ∨ 0 < -1 * z.val.im) ↔ _
  constructor
  · rintro ⟨h|h, k|k⟩ <;> first | assumption | linarith
  · exact fun h => ⟨Or.inl h, Or.inl h⟩

lemma ptCont {T : Type} [TopologicalSpace T] {s : ℝ} {x y : T → ℝ}
    (h : ∀ t, side a b s (Complex.mk (x t) (y t))) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => pt _ (h t)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

lemma vert {s : ℝ} (hs : s ≠ 0) (z : chart a b s) (t : unitInterval) :
    side a b s (Complex.mk z.val.val.re ((1 - t.val) * z.val.val.im + t.val * s)) := by
  rcases (show good a b z.val.val ∨ 0 < s * z.val.val.im from z.property) with h | h
  · exact Or.inl h
  right
  change 0 < s * ((1 - t.val) * z.val.val.im + t.val * s)
  rcases t.property.1.eq_or_lt with ht | ht
  · rw [← ht]
    simpa using h
  · linarith only [mul_nonneg (sub_nonneg.mpr t.property.2) h.le,
        mul_pos ht (sq_pos_of_ne_zero hs)]

lemma horiz {s : ℝ} (hs : s ≠ 0) (x : ℝ) : side a b s (Complex.mk x s) :=
  Or.inr (mul_self_pos.mpr hs)

/-- First slide vertically to height s, then horizontally to the imaginary axis. -/
lemma chartSC (a b s : ℝ) (hs : s ≠ 0) : SimplyConnectedSpace (chart a b s) := by
  suffices ContractibleSpace (chart a b s) from @SimplyConnectedSpace.ofContractible _ _ this
  let f : C(chart a b s, chart a b s) :=
    ⟨fun z => pt _ (horiz hs z.val.val.re), ptCont _ (by fun_prop) (by fun_prop)⟩
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨pt _ (horiz hs 0),
    ContinuousMap.Homotopic.trans (g := f) ?_ ?_⟩
  · refine ⟨⟨⟨fun p => pt _ (vert hs p.2 p.1), ?_⟩, ?_, ?_⟩⟩
    · exact ptCont _ (by fun_prop) (by fun_prop)
    · intro z
      apply Subtype.ext
      apply Subtype.ext
      change Complex.mk z.val.val.re ((1 - (0 : unitInterval).val) * z.val.val.im +
        (0 : unitInterval).val * s) = z.val.val
      simp
    · intro z
      apply Subtype.ext
      apply Subtype.ext
      change Complex.mk z.val.val.re ((1 - (1 : unitInterval).val) * z.val.val.im +
        (1 : unitInterval).val * s) = Complex.mk z.val.val.re s
      simp
  · refine ⟨⟨⟨fun p => pt _ (horiz hs ((1 - p.1.val) * p.2.val.val.re)), ?_⟩, ?_, ?_⟩⟩
    · apply ptCont <;> fun_prop
    · intro z
      apply Subtype.ext
      apply Subtype.ext
      change Complex.mk ((1 - (0 : unitInterval).val) * z.val.val.re) s =
        Complex.mk z.val.val.re s
      simp
    · intro z
      apply Subtype.ext
      apply Subtype.ext
      change Complex.mk ((1 - (1 : unitInterval).val) * z.val.val.re) s = Complex.mk 0 s
      simp
end Slits

namespace Slits
variable {a b : ℝ}

def region (a b : ℝ) : Option Bool → Set ℂ
  | none => {z | a < z.re} ∩ {z | z.re < b}
  | some false => {z | z.re < a}
  | some true => {z | b < z.re}

def mark (a b : ℝ) : Option Bool → ℝ
  | none => (a + b)/2
  | some false => a - 1
  | some true => b + 1

def idx (a b : ℝ) (z : ℂ) : Option Bool :=
  if z.re < a then some false else if b < z.re then some true else none

lemma markMem (h : a < b) (i : Option Bool) :
    (mark a b i : ℂ) ∈ region a b i := by
  rcases i with _|(_|_) <;> simp [mark, region]
  constructor <;> linarith

lemma regionConvex (a b : ℝ) (i : Option Bool) : Convex ℝ (region a b i) := by
  rcases i with _|(_|_)
  · exact (convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)
  · exact convex_halfSpace_re_lt a
  · exact convex_halfSpace_re_gt b

lemma regionOpen (a b : ℝ) (i : Option Bool) : IsOpen (region a b i) := by
  rcases i with _|(_|_)
  · exact (isOpen_lt (continuous_const (y := a)) Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re (continuous_const (y := b)))
  · exact isOpen_lt Complex.continuous_re (continuous_const (y := a))
  · exact isOpen_lt (continuous_const (y := b)) Complex.continuous_re

lemma regionIff (h : a < b) (i : Option Bool) (z : ℂ) :
    z ∈ region a b i ↔ good a b z ∧ idx a b z = i := by
  by_cases ha : z.re < a
  · have hb := ha.trans h
    rcases i with _|(_|_) <;>
      simp [region, idx, good, ha, ha.ne, hb.ne, not_lt.mpr ha.le, not_lt.mpr hb.le]
  by_cases hb : b < z.re
  · have hx := h.trans hb
    rcases i with _|(_|_) <;>
      simp [region, idx, good, ha, hb, hx.ne', hb.ne', not_lt.mpr hb.le]
  rcases i with _|(_|_) <;> simp [region, idx, good, ha, hb]
  exact and_congr (lt_iff_le_and_ne.trans (and_iff_right (le_of_not_gt ha)) |>.trans ne_comm)
    (lt_iff_le_and_ne.trans (and_iff_right (le_of_not_gt hb)))

def point (h : a < b) (i : Option Bool) : P a b :=
  ⟨mark a b i, avoid (s := 1) (Or.inl ((regionIff h i _).mp (markMem h i)).1)⟩

lemma fiberOpen (h : a < b) (i : Option Bool) :
    IsOpen ((chart a b 1 ∩ chart a b (-1)) ∩ {z | idx a b z.val = i}) := by
  have e : ((chart a b 1 ∩ chart a b (-1)) ∩ {z | idx a b z.val = i}) =
      (Subtype.val : P a b → ℂ) ⁻¹' region a b i := by
    ext z
    change (z ∈ chart a b 1 ∩ chart a b (-1) ∧ idx a b z.val = i) ↔ z.val ∈ region a b i
    rw [chartInt, regionIff h]
  rw [e]
  exact (regionOpen a b i).preimage continuous_subtype_val

lemma regionJoin (h : a < b) (x : P a b) (hx : x ∈ chart a b 1 ∩ chart a b (-1)) :
    JoinedIn (chart a b 1 ∩ chart a b (-1)) x (point h (idx a b x.val)) := by
  let i := idx a b x.val
  have hs : region a b i ⊆ {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ (b : ℂ)} :=
    fun z hz => avoid (s := 1) (Or.inl ((regionIff h i z).mp hz).1)
  have hp := ((regionConvex a b i).isPathConnected ⟨_, markMem h i⟩).preimage_coe hs
  have hm : x.val ∈ region a b i := (regionIff h i _).mpr ⟨(chartInt x).mp hx, rfl⟩
  refine (hp.joinedIn x hm (point h i) (markMem h i)).mono ?_
  exact fun z hz => (chartInt z).mpr ((regionIff h i z.val).mp hz).1
end Slits

open Slits in
def slitCover {a b : ℝ} (h : a < b) : TwoCover (P a b) where
  U := Slits.chart a b 1
  V := Slits.chart a b (-1)
  ou := chartOpen _ _ _
  ov := chartOpen _ _ _
  cov := chartCov
  su := chartSC _ _ _ (by norm_num)
  sv := chartSC _ _ _ (by norm_num)
  label := fun z => idx a b z.val
  ol := fiberOpen h
  rep := point h
  rep_mem := fun i => (chartInt _).mpr ((regionIff h i _).mp (markMem h i)).1
  rep_label := fun i => ((regionIff h i _).mp (markMem h i)).2
  join := regionJoin h

lemma slitBase {a b : ℝ} (h : a < b) :
    ((slitCover h).rep none).val = (((a+b)/2 : ℝ) : ℂ) := rfl

/- Transport is computed on a subdivision. The two local rules agree on overlap paths.
A grid subdivision of a homotopy then proves invariance under homotopy relative to endpoints. -/
namespace BranchTransport
open Set
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {G : Type} [Group G]
variable (W : Bool → Set X) (k : Bool → X → G)

def Law (p : I → X) (f : I → G) (d : I) : Prop :=
  ∀ (a b : I), a ≤ b → b ≤ d → ∀ i, (∀ r ∈ Icc a b, p r ∈ W i) →
    f b = f a * ((k i (p a))⁻¹ * k i (p b))

variable (op : ∀ i, IsOpen (W i)) (cov : ∀ x, ∃ i, x ∈ W i)
  (coh : ∀ ⦃x y : X⦄ (p : Path x y) (i j : Bool),
    (∀ t, p t ∈ W i) → (∀ t, p t ∈ W j) →
    (k i x)⁻¹ * k i y = (k j x)⁻¹ * k j y)

include op cov in
theorem mesh {x y : X} (p : Path x y) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ n, t n = 1) ∧
      ∀ n, ∃ i, ∀ r ∈ Icc (t n) (t (n+1)), p r ∈ W i := by
  obtain ⟨t,h,m,⟨n,e⟩,s⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => p ⁻¹' W i) (fun i => (op i).preimage p.continuous)
    (fun r _ => mem_iUnion.mpr (cov (p r)))
  exact ⟨t,h,m,⟨n,e n le_rfl⟩,fun l => by
    obtain ⟨i,hi⟩ := s l
    exact ⟨i,fun _ hr => hi hr⟩⟩

include coh in
theorem step {x y : X} (p : Path x y) (d e : I) (i : Bool)
    (hi : ∀ r ∈ Icc d e, p r ∈ W i)
    (f : I → G) (hf : f 0 = 1) (law : Law W k p f d) :
    ∃ g : I → G, g 0 = 1 ∧ Law W k p g e := by
  let g : I → G := fun r =>
    if r ≤ d then f r else f d * ((k i (p d))⁻¹ * k i (p r))
  have left (r : I) (hr : r ≤ d) : g r = f r := if_pos hr
  have right (r : I) (hr : d ≤ r) :
      g r = f d * ((k i (p d))⁻¹ * k i (p r)) := by
    rcases hr.eq_or_lt with h|h
    · subst r
      simp [g]
    · exact if_neg (not_le.mpr h)
  have after (a b : I) (ha : d ≤ a) (hab : a ≤ b) (hb : b ≤ e) (j : Bool)
      (hj : ∀ r ∈ Icc a b, p r ∈ W j) :
      g b = g a * ((k j (p a))⁻¹ * k j (p b)) := by
    have hq := coh (p.subpath a b) i j
      (fun t => hi (Set.Icc.convexComb a b t) ⟨ha.trans (Set.Icc.le_convexComb hab t),
        (Set.Icc.convexComb_le hab t).trans hb⟩)
      (fun t => hj (Set.Icc.convexComb a b t)
        ⟨Set.Icc.le_convexComb hab t, Set.Icc.convexComb_le hab t⟩)
    rw [right b (ha.trans hab), right a ha, ← hq]
    group
  refine ⟨g,(left 0 bot_le).trans hf,?_⟩
  intro a b hab hb j hj
  rcases le_total b d with h|h
  · rw [left b h, left a (hab.trans h), law a b hab h j hj]
  rcases le_total d a with ha|ha
  · exact after a b ha hab hb j hj
  rw [after d b le_rfl h hb j (fun r hr => hj r ⟨ha.trans hr.1,hr.2⟩),
    left d le_rfl, left a ha,
    law a d ha le_rfl j (fun r hr => hj r ⟨hr.1,hr.2.trans h⟩)]
  group

include op cov coh in
theorem liftExists {x y : X} (p : Path x y) :
    ∃ f : I → G, f 0 = 1 ∧ Law W k p f 1 := by
  obtain ⟨t,h,_,⟨n,e⟩,s⟩ := mesh W op cov p
  rw [← e]
  clear e
  induction n with
  | zero =>
    rw [h]
    refine ⟨fun _ => 1,rfl,?_⟩
    intro a b hab hb i hi
    have he : a = b := le_antisymm hab (hb.trans bot_le)
    simp [he]
  | succ n ih =>
    obtain ⟨i,hi⟩ := s n
    obtain ⟨f,hf,law⟩ := ih
    exact step W k coh p _ _ i hi f hf law

variable (L : ∀ {x y : X}, Path x y → I → G)
    (L0 : ∀ {x y : X} (p : Path x y), L p 0 = 1)
    (LL : ∀ {x y : X} (p : Path x y), Law W k p (L p) 1)

include op cov L0 LL in
theorem compareL {x y u v : X} (p : Path x y) (q : Path u v)
    (r : I → I) (hr : Continuous r) (hm : Monotone r) (he : ∀ t, q (r t) = p t) :
    L q (r 1) = L q (r 0) * L p 1 := by
  obtain ⟨t,h,m,⟨n,e⟩,s⟩ := mesh W op cov p
  have aux (l : ℕ) : L q (r (t l)) = L q (r 0) * L p (t l) := by
    induction l with
    | zero => rw [h,L0,mul_one]
    | succ l ih =>
      obtain ⟨i,hi⟩ := s l
      have hl := m (Nat.le_succ l)
      have hh : ∀ a ∈ Icc (r (t l)) (r (t (l+1))), q a ∈ W i := by
        intro a ha
        obtain ⟨b,hb,rfl⟩ := intermediate_value_Icc hl hr.continuousOn ha
        rw [he]
        exact hi b hb
      rw [LL q _ _ (hm hl) le_top i hh, LL p _ _ hl le_top i hi, he, he, ih, mul_assoc]
  simpa only [e] using aux n

include op cov L0 LL in
theorem concatL {x y z : X} (p : Path x y) (q : Path y z) :
    L (p.trans q) 1 = L p 1 * L q 1 := by
  let a : I → I := fun t => ⟨t.val / 2, by
    constructor <;> linarith [t.property.1,t.property.2]⟩
  let b : I → I := fun t => ⟨(t.val + 1) / 2, by
    constructor <;> linarith [t.property.1,t.property.2]⟩
  have ha := compareL W k op cov L L0 LL p (p.trans q) a
    (by unfold a; fun_prop)
    (fun s t h => show s.val / 2 ≤ t.val / 2 from by linarith [show s.val ≤ t.val from h])
    (fun t => by
      rw [← Path.extend_extends', Path.extend_trans_of_le_half _ _
        (show (a t).val ≤ 1 / 2 from by dsimp [a]; linarith [t.property.2])]
      rw [show 2 * (a t).val = t.val by dsimp [a]; ring, Path.extend_extends'])
  have hb := compareL W k op cov L L0 LL q (p.trans q) b
    (by unfold b; fun_prop)
    (fun s t h => show (s.val + 1) / 2 ≤ (t.val + 1) / 2 from by linarith [show s.val ≤ t.val from h])
    (fun t => by
      rw [← Path.extend_extends', Path.extend_trans_of_half_le _ _
        (show 1 / 2 ≤ (b t).val from by dsimp [b]; linarith [t.property.1])]
      rw [show 2 * (b t).val - 1 = t.val by dsimp [b]; ring, Path.extend_extends'])
  rw [show a 0 = 0 by ext; norm_num [a], L0, one_mul] at ha
  rw [show b 1 = 1 by ext; norm_num [b], show b 0 = a 1 by ext; norm_num [a,b], ha] at hb
  exact hb


include op cov L0 LL in
theorem invariantL {x y : X} (p q : Path x y) (F : p.Homotopy q) :
    L p 1 = L q 1 := by
  obtain ⟨t,h,m,⟨n,e⟩,s⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    (c := fun i => F ⁻¹' W i) (fun i => (op i).preimage F.continuous)
    (fun r _ => mem_iUnion.mpr (cov (F r)))
  have en := e n le_rfl
  let v (r : I) : Path (F (0,r)) (F (1,r)) :=
    { toFun := fun u => F (u,r)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  have row (a : ℕ) : L (F.eval (t a)) 1 = L (F.eval (t (a+1))) 1 := by
    let A := t a
    let B := t (a+1)
    have ab : A ≤ B := m (Nat.le_succ a)
    let D (r : I) := (L (v r) A)⁻¹ * L (v r) B
    have vert (r : I) (i : Bool) (hi : ∀ u ∈ Icc A B, F (u,r) ∈ W i) :
        D r = (k i (F (A,r)))⁻¹ * k i (F (B,r)) := by
      unfold D
      rw [LL (v r) A B ab le_top i hi, inv_mul_cancel_left]
      rfl
    have d0 : D 0 = 1 := by
      obtain ⟨i,hi⟩ := cov x
      rw [vert 0 i (fun u _ => by rw [F.source]; exact hi), F.source, F.source, inv_mul_cancel]
    have d1 : D 1 = 1 := by
      obtain ⟨i,hi⟩ := cov y
      rw [vert 1 i (fun u _ => by rw [F.target]; exact hi), F.target, F.target, inv_mul_cancel]
    have across (b : ℕ) : L (F.eval A) (t b) * D (t b) = L (F.eval B) (t b) := by
      induction b with
      | zero => rw [h,d0,L0,L0,mul_one]
      | succ b ih =>
        obtain ⟨i,hi⟩ := s a b
        have ht : t b ≤ t (b+1) := m (Nat.le_succ b)
        have box : ∀ u ∈ Icc A B, ∀ r ∈ Icc (t b) (t (b+1)), F (u,r) ∈ W i :=
          fun u hu r hr => hi (show (u,r) ∈ _ from ⟨hu,hr⟩)
        have da := vert (t b) i (fun u hu => box u hu _ ⟨le_rfl,ht⟩)
        have db := vert (t (b+1)) i (fun u hu => box u hu _ ⟨ht,le_rfl⟩)
        rw [LL (F.eval A) _ _ ht le_top i (box A ⟨le_rfl,ab⟩),
            LL (F.eval B) _ _ ht le_top i (box B ⟨ab,le_rfl⟩), ← ih, da, db]
        change L (F.eval A) (t b) * ((k i (F (A,t b)))⁻¹ * k i (F (A,t (b+1)))) *
          ((k i (F (A,t (b+1))))⁻¹ * k i (F (B,t (b+1)))) =
          L (F.eval A) (t b) * ((k i (F (A,t b)))⁻¹ * k i (F (B,t b))) *
          ((k i (F (B,t b)))⁻¹ * k i (F (B,t (b+1))))
        group
    simpa only [en,d1,mul_one] using across n
  have allRows (a : ℕ) : L p 1 = L (F.eval (t a)) 1 := by
    induction a with
    | zero => rw [h,F.eval_zero]
    | succ a ih => exact ih.trans (row a)
  simpa only [en,F.eval_one] using allRows n
end BranchTransport


open BranchTransport in
theorem existsTransport {X : Type} [TopologicalSpace X] {U V : Set X}
    (hu : IsOpen U) (hv : IsOpen V) (hc : ∀ x, x ∈ U ∨ x ∈ V) (c : X → FreeGroup Bool)
    (hl : ∀ ⦃x y : X⦄ (p : Path x y), (∀ t, p t ∈ U ∩ V) → c x = c y) :
    ∃ T : ∀ {x y : X}, Path x y → FreeGroup Bool,
      (∀ ⦃x y : X⦄ {p q : Path x y}, p.Homotopic q → T p = T q) ∧
      (∀ ⦃x y z : X⦄ (p : Path x y) (q : Path y z), T (p.trans q) = T p * T q) ∧
      (∀ ⦃x y : X⦄ (p : Path x y), (∀ t, p t ∈ U) → T p = 1) ∧
      (∀ ⦃x y : X⦄ (p : Path x y), (∀ t, p t ∈ V) → T p = (c x)⁻¹ * c y) := by
  let W : Bool → Set X := fun i => if i then V else U
  let k : Bool → X → FreeGroup Bool := fun i => if i then c else fun _ => 1
  have op : ∀ i, IsOpen (W i) := by
    rintro (_|_)
    · exact hu
    · exact hv
  have cov : ∀ x, ∃ i, x ∈ W i := by
    intro x
    rcases hc x with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have coh : ∀ ⦃x y : X⦄ (p : Path x y) (i j : Bool),
      (∀ t, p t ∈ W i) → (∀ t, p t ∈ W j) →
      (k i x)⁻¹ * k i y = (k j x)⁻¹ * k j y := by
    intro x y p i j hi hj
    cases i <;> cases j
    · rfl
    · simp [k, hl p (fun t => ⟨hi t,hj t⟩)]
    · simp [k, hl p (fun t => ⟨hj t,hi t⟩)]
    · rfl
  let L {x y : X} (p : Path x y) := (liftExists W k op cov coh p).choose
  have L0 {x y : X} (p : Path x y) : L p 0 = 1 := (liftExists W k op cov coh p).choose_spec.1
  have LL {x y : X} (p : Path x y) : Law W k p (L p) 1 :=
    (liftExists W k op cov coh p).choose_spec.2
  refine ⟨fun {_ _} p => L p 1,?_,?_,?_,?_⟩
  · rintro x y p q ⟨F⟩
    exact invariantL W k op cov L L0 LL p q F
  · intro x y z p q
    exact concatL W k op cov L L0 LL p q
  · intro x y p hp
    simpa [k,L0] using LL p 0 1 zero_le_one le_rfl false (fun r _ => hp r)
  · intro x y p hp
    simpa [k,L0] using LL p 0 1 zero_le_one le_rfl true (fun r _ => hp r)


namespace TwoCover
open Path.Homotopic.Quotient
variable {X : Type} [TopologicalSpace X] {x y z : X}
private def Inside (p : Path x y) (s : Set X) := ∀ t, p t ∈ s

private lemma appendIn {s : Set X} {p : Path x y} {q : Path y z}
    (hp : Inside p s) (hq : Inside q s) : Inside (p.trans q) s := by
  unfold Inside
  rw [← Set.range_subset_iff, Path.trans_range, Set.union_subset_iff]
  exact ⟨Set.range_subset_iff.mpr hp, Set.range_subset_iff.mpr hq⟩

private lemma uniqueIn {s : Set X} (hs : SimplyConnectedSpace s)
    {p q : Path x y} (hp : Inside p s) (hq : Inside q s) : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
  let a : s := ⟨x, by simpa using hp 0⟩
  let b : s := ⟨y, by simpa using hp 1⟩
  let lift (r : Path x y) (hr : Inside r s) : Path a b :=
    { toFun := fun t => ⟨r t, hr t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  exact Path.Homotopic.Quotient.eq.mpr
    ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))

private lemma connectIn {s : Set X} (hs : SimplyConnectedSpace s)
    (hx : x ∈ s) (hy : y ∈ s) : JoinedIn s x y :=
  (joinedIn_iff_joined hx hy).mpr (PathConnectedSpace.joined _ _)

variable (C : TwoCover X)
abbrev base := C.rep none
def upper (i : Option Bool) : Path C.base (C.rep i) :=
  (connectIn C.su (C.rep_mem none).1 (C.rep_mem i).1).somePath
def lower (i : Option Bool) : Path C.base (C.rep i) :=
  (connectIn C.sv (C.rep_mem none).2 (C.rep_mem i).2).somePath
lemma upIn (i) : Inside (C.upper i) C.U := JoinedIn.somePath_mem _
lemma lowIn (i) : Inside (C.lower i) C.V := JoinedIn.somePath_mem _

def gen (i : Bool) : FundamentalGroup X C.base :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((C.upper (some i)).trans (C.lower (some i)).symm))
def eval : FreeGroup Bool →* FundamentalGroup X C.base := FreeGroup.lift C.gen
def code : Option Bool → FreeGroup Bool
  | none => 1
  | some i => FreeGroup.of i

lemma repEq (i) : Path.Homotopic.Quotient.mk (C.upper i) =
    (C.eval (code i)).toPath.trans (Path.Homotopic.Quotient.mk (C.lower i)) := by
  cases i with
  | none =>
    have hu := uniqueIn C.su (C.upIn none) (q := Path.refl C.base) (fun _ => (C.rep_mem none).1)
    have hv := uniqueIn C.sv (C.lowIn none) (q := Path.refl C.base) (fun _ => (C.rep_mem none).2)
    rw [hu, hv, code, map_one, mk_refl, trans_refl]
    rfl
  | some i =>
    rw [code, eval, FreeGroup.lift_apply_of]
    change _ = (Path.Homotopic.Quotient.mk ((C.upper (some i)).trans (C.lower (some i)).symm)).trans _
    rw [mk_trans, mk_symm, trans_assoc, symm_trans, trans_refl]

/- Two reference paths differ by a word in the chosen loops. -/
private def Rel {x : X} (p q : Path C.base x) :=
  ∃ w, Path.Homotopic.Quotient.mk p = (C.eval w).toPath.trans (Path.Homotopic.Quotient.mk q)

private lemma cross {p q : Path C.base x} (hp : Inside p C.U) (hq : Inside q C.V) :
    C.Rel p q := by
  have hx : x ∈ C.U ∩ C.V := ⟨by simpa using hp 1, by simpa using hq 1⟩
  let j := (C.join x hx).symm
  have hu := uniqueIn C.su hp (appendIn (C.upIn _) (q := j.somePath)
    (fun t => (j.somePath_mem t).1))
  have hv := uniqueIn C.sv hq (appendIn (C.lowIn _) (q := j.somePath)
    (fun t => (j.somePath_mem t).2))
  refine ⟨code (C.label x), ?_⟩
  rw [hu, hv, mk_trans, mk_trans, repEq, trans_assoc]

private lemma flipRel {p q : Path C.base x} (h : C.Rel p q) : C.Rel q p := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w⁻¹, ?_⟩
  rw [hw, map_inv]
  change _ = (C.eval w).toPath.symm.trans _
  rw [← trans_assoc, symm_trans, refl_trans]

private def Small (p : Path x y) := Inside p C.U ∨ Inside p C.V
private lemma switch {p q : Path C.base x} (hp : C.Small p) (hq : C.Small q) :
    C.Rel p q := by
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact ⟨1, by rw [map_one, uniqueIn C.su hp hq]; exact (refl_trans _).symm⟩
  · exact C.cross hp hq
  · exact C.flipRel (C.cross hq hp)
  · exact ⟨1, by rw [map_one, uniqueIn C.sv hp hq]; exact (refl_trans _).symm⟩
end TwoCover

namespace TwoCover
/- Inverse transport gives a left inverse since multiplication in the fundamental group
is composition in reverse path order. -/
theorem injEval {X : Type} [TopologicalSpace X] (C : TwoCover X) :
    Function.Injective C.eval := by
  let c (x : X) := code (C.label x)
  obtain ⟨T,Th,Tm,Tu,Tv⟩ := existsTransport C.ou C.ov C.cov c
    (fun {_ _} p hp => congrArg code (C.hl p hp))
  let R : FundamentalGroup X C.base →* FreeGroup Bool :=
    { toFun := fun l => Quotient.lift (fun p : Path C.base C.base => (T p)⁻¹)
        (fun _ _ h => congrArg Inv.inv (Th h)) l.toPath
      map_one' := by
        change (T (Path.refl C.base))⁻¹ = 1
        rw [Tu _ (fun _ => (C.rep_mem none).1), inv_one]
      map_mul' := by
        intro l m
        obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective l.toPath
        obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective m.toPath
        change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = l at hp
        change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = m at hq
        subst l m
        change (T (q.trans p))⁻¹ = (T p)⁻¹ * (T q)⁻¹
        rw [Tm, mul_inv_rev] }
  have genId (i : Bool) : (R.comp C.eval) (FreeGroup.of i) = FreeGroup.of i := by
    rw [MonoidHom.comp_apply, eval, FreeGroup.lift_apply_of]
    change (T ((C.upper (some i)).trans (C.lower (some i)).symm))⁻¹ = _
    rw [Tm, Tu _ (C.upIn _), Tv _ (fun t => C.lowIn _ (unitInterval.symm t))]
    simp [c,base,C.rep_label,code]
  have left : Function.LeftInverse R C.eval := by
    intro w
    exact (FreeGroup.lift_unique (f := FreeGroup.of) (R.comp C.eval) genId (x := w)).trans
      (FreeGroup.lift_of_apply w)
  exact left.injective
end TwoCover

namespace TwoCover
open Path.Homotopic.Quotient
variable {X : Type} [TopologicalSpace X] {x y z : X} (C : TwoCover X)

/- Close a segment with arbitrary short reference paths from the basepoint.
This condition is stable under concatenation, so subdivision suffices. -/
private def Good (p : Path x y) :=
  ∀ (r : Path C.base x) (s : Path C.base y), C.Small r → C.Small s → C.Rel (r.trans p) s

private lemma smallRef (x : X) : ∃ r : Path C.base x, C.Small r := by
  rcases C.cov x with h|h
  · let j := connectIn C.su (C.rep_mem none).1 h
    exact ⟨j.somePath, Or.inl j.somePath_mem⟩
  · let j := connectIn C.sv (C.rep_mem none).2 h
    exact ⟨j.somePath, Or.inr j.somePath_mem⟩

private lemma goodSmall {p : Path x y} (hp : C.Small p) : C.Good p := by
  intro r s hr hs
  have aux : ∃ t : Path C.base x, C.Small t ∧ C.Small (t.trans p) := by
    rcases hp with h|h
    · let j := connectIn C.su (C.rep_mem none).1 (show x ∈ C.U by simpa using h 0)
      exact ⟨j.somePath, Or.inl j.somePath_mem, Or.inl (appendIn j.somePath_mem h)⟩
    · let j := connectIn C.sv (C.rep_mem none).2 (show x ∈ C.V by simpa using h 0)
      exact ⟨j.somePath, Or.inr j.somePath_mem, Or.inr (appendIn j.somePath_mem h)⟩
  obtain ⟨t,ht,htp⟩ := aux
  obtain ⟨u,hu⟩ := C.switch hr ht
  obtain ⟨v,hv⟩ := C.switch htp hs
  refine ⟨v * u, ?_⟩
  rw [mk_trans, hu, trans_assoc, ← mk_trans, hv, map_mul]
  exact (trans_assoc _ _ _).symm

private lemma goodTrans {p : Path x y} {q : Path y z} (hp : C.Good p) (hq : C.Good q) :
    C.Good (p.trans q) := by
  intro r s hr hs
  obtain ⟨t,ht⟩ := C.smallRef y
  obtain ⟨u,hu⟩ := hp r t hr ht
  obtain ⟨v,hv⟩ := hq t s ht hs
  refine ⟨v * u, ?_⟩
  rw [mk_trans, mk_trans, ← trans_assoc, ← mk_trans, hu, trans_assoc, ← mk_trans, hv, map_mul]
  exact (trans_assoc _ _ _).symm

private lemma goodCast {x' y' : X} {p : Path x y} (hx : x' = x) (hy : y' = y)
    (h : C.Good (p.cast hx hy)) : C.Good p := by
  subst x' y'
  exact h

private lemma goodAll (p : Path x y) : C.Good p := by
  let W : Bool → Set unitInterval := fun i => p ⁻¹' (if i then C.U else C.V)
  have ho : ∀ i, IsOpen (W i) := by
    rintro (_|_)
    · exact C.ov.preimage p.continuous
    · exact C.ou.preimage p.continuous
  have hc : univ ⊆ ⋃ i, W i := by
    intro t _
    rcases C.cov (p t) with h|h
    · exact mem_iUnion.mpr ⟨true,h⟩
    · exact mem_iUnion.mpr ⟨false,h⟩
  obtain ⟨t,h0,hm,⟨N,hN⟩,ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho hc
  have step (n : ℕ) : C.Small (p.subpath (t n) (t (n+1))) := by
    obtain ⟨i,hi⟩ := ht n
    have h : Inside (p.subpath (t n) (t (n+1))) (if i then C.U else C.V) := by
      unfold Inside
      rw [← range_subset_iff, Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ n))]
      exact image_subset_iff.mpr hi
    cases i
    · exact Or.inr h
    · exact Or.inl h
  have all (n : ℕ) : C.Good (p.subpath 0 (t n)) := by
    induction n with
    | zero =>
      rw [h0, Path.subpath_self]
      apply C.goodSmall
      rcases C.cov (p 0) with h|h
      · exact Or.inl fun _ => h
      · exact Or.inr fun _ => h
    | succ n ih =>
      have h := C.goodTrans ih (C.goodSmall (step n))
      intro r s hr hs
      obtain ⟨w,hw⟩ := h r s hr hs
      refine ⟨w, ?_⟩
      have he := Path.Homotopic.Quotient.eq.mpr
        (show Path.Homotopic _ _ from ⟨Path.Homotopy.subpathTransSubpath p 0 (t n) (t (n+1))⟩)
      rw [mk_trans, he] at hw
      rw [mk_trans]
      exact hw
  have h := all N
  rw [hN N le_rfl, Path.subpath_zero_one] at h
  exact C.goodCast p.source p.target h

theorem surjEval : Function.Surjective C.eval := by
  intro g
  obtain ⟨p,hp⟩ := mk_surjective g.toPath
  have h : C.Small (Path.refl C.base) := Or.inl (fun _ => (C.rep_mem none).1)
  obtain ⟨w,hw⟩ := C.goodAll p _ _ h h
  rw [mk_trans, mk_refl, refl_trans, trans_refl, hp] at hw
  exact ⟨w,hw.symm⟩

include C in
theorem solve (x : X) : SolvableWP (FundamentalGroup X x) := by
  obtain ⟨r,_⟩ := C.smallRef x
  exact wpFree ((MulEquiv.ofBijective C.eval ⟨C.injEval,C.surjEval⟩).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath r))
end TwoCover

theorem OMA.solution : type_of% @OMA.S_mo_143118.main := by
  rintro n a b h ⟨x,v⟩
  exact wpProd n x v ((slitCover h).solve x)

