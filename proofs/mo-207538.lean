import OMAStatements.S_mo_207538
open OMA.S_mo_207538 Set MeasureTheory
namespace OMA_Helpers

abbrev Seq := ℕ → ℕ
abbrev Node := (Σ n : ℕ, Fin n → ℕ) × ℕ

def agrees (x : Seq) (p : Node) := ∀ i : Fin p.1.1, x i = p.1.2 i

def branchRel (F : Seq → Table) (p q : Node) :=
  q.1.1 < p.1.1 ∧ (∀ x, agrees x p → agrees x q) ∧
  ∀ x, agrees x p → edge (F x) p.2 q.2

theorem wfBranch {F : Seq → Table} (h : ∀ x, WellFounded (edge (F x))) :
    WellFounded (branchRel F) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f,hf⟩
  have len (n) : n ≤ (f n).1.1 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf n).1)
  have incl (n m : ℕ) (e : n ≤ m) (x) (hx : agrees x (f m)) : agrees x (f n) := by
    induction e with
    | refl => exact hx
    | step e ih => exact ih ((hf _).2.1 x hx)
  let y (n i : ℕ) := if hi : i < (f n).1.1 then (f n).1.2 ⟨i,hi⟩ else 0
  have hy (n) : agrees (y n) (f n) := fun i => by simp [y,i.isLt]
  let x := fun i => y (i+1) i
  have hx (n) : agrees x (f n) := by
    intro i
    let m := n + i.val + 1
    have e := incl n m (by unfold m; omega) _ (hy m) i
    have g := incl (i.val+1) m (by unfold m; omega) _ (hy m)
      ⟨i.val, lt_of_lt_of_le (Nat.lt_succ_self _) (len _)⟩
    change y (i.val+1) i.val = _
    rw [← e, g, show y (i.val+1) i.val = _ from hy (i.val+1)
      ⟨i.val, lt_of_lt_of_le (Nat.lt_succ_self _) (len _)⟩]
  exact (wellFounded_iff_isEmpty_descending_chain.mp (h x)).false
    ⟨fun n => (f n).2,fun n => (hf n).2.2 x (hx _)⟩

theorem uniform {F : Seq → Table} (hc : Continuous F) {x i j}
    (h : edge (F x) i j) (k : ℕ) :
    ∃ n > k, ∀ y : Seq, (∀ t : Fin n, y t = x t) → edge (F y) i j := by
  by_contra! hn
  choose y hy hg using fun n => hn (n+k+1) (by omega)
  have ht : Filter.Tendsto y Filter.atTop (nhds x) := by
    apply tendsto_pi_nhds.mpr
    intro t
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop t] with n he
    exact (hy n ⟨t,by omega⟩).symm
  have H := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hc.continuousAt.tendsto.comp ht) i) j
  obtain ⟨n,he⟩ := (H.eventually (isOpen_discrete {F x i j} |>.mem_nhds (mem_singleton _))).exists
  exact hg n ((show F (y n) i j = F x i j from he).trans h)

def WO := {s : Table | linear s ∧ WellFounded (edge s)}

theorem coded (r : ℕ → ℕ → Prop) [IsWellOrder ℕ r] :
    ∃ s ∈ WO, edge s = r := by
  classical
  let s : Table := fun i j => decide (r i j)
  have he : edge s = r := by funext i j; simp [edge,s]
  refine ⟨s,?_,he⟩
  change linear s ∧ _
  unfold linear
  rw [he]
  exact ⟨⟨fun i => irrefl_of r i,fun _ _ _ => trans_of r,
    fun i j => by have := trichotomous_of r i j; tauto⟩,IsWellFounded.wf⟩

theorem noWO : ¬ MeasurableSet WO := by
  classical
  intro hm
  have : PolishSpace Table := by constructor
  have ha := hm.analyticSet
  rw [AnalyticSet] at ha
  rcases ha with e | ⟨F,hc,hF⟩
  · obtain ⟨s,hs,_⟩ := coded (· < ·)
    rw [e] at hs
    exact hs
  have hw (x) : WellFounded (edge (F x)) :=
    (show F x ∈ WO by rw [← hF]; exact mem_range_self x).2
  let R : Option Node → Option Node → Prop
    | some p, some q => branchRel F p q
    | some _, none => True
    | none, _ => False
  have hR : WellFounded R := by
    have H (p) : Acc R (some p) := by
      induction p using (wfBranch hw).induction with
      | h p ih =>
        constructor
        rintro (_|q) h
        · exact False.elim h
        exact ih q h
    constructor
    rintro (_|p)
    · constructor
      rintro (_|q) h
      · exact False.elim h
      exact H q
    exact H p
  have : Infinite Node := Infinite.of_injective
    (fun n : ℕ => (⟨0,fun _ => 0⟩,n) : ℕ → Node) (fun _ _ e => congrArg Prod.snd e)
  let e : Option Node ≃ ℕ := nonempty_equiv_of_countable.some
  have : IsWellFounded ℕ (InvImage R e.symm) := ⟨InvImage.wf _ hR⟩
  obtain ⟨r,hr,ho⟩ := IsWellFounded.exists_well_order_ge (InvImage R e.symm)
  obtain ⟨s,hs,es⟩ := coded r
  rw [← hF] at hs
  obtain ⟨x,rfl⟩ := hs
  have inc {p q} (h : R p q) : edge (F x) (e p) (e q) := by
    rw [es]
    apply hr
    simpa [InvImage] using h
  have bad (p : Node) (hp : agrees x p) : ¬ edge (F x) (e (some p)) p.2 := by
    induction p using (wfBranch hw).induction with
    | h p ih =>
      intro h
      obtain ⟨n,hn,ht⟩ := uniform hc h p.1.1
      let q : Node := (⟨n,fun i => x i⟩,e (some p))
      have rel : branchRel F q p :=
        ⟨hn,fun y hy i => (hy ⟨i.val,i.isLt.trans hn⟩).trans (hp i),ht⟩
      exact ih q rel (fun _ => rfl) (inc (p := some q) (q := some p) rel)
  exact bad (⟨0,fun _ => 0⟩,e none) (fun i => Fin.elim0 i)
    (inc (q := none) trivial)

section
variable {A : Type} [MeasurableSpace A] {P Q : A → Prop} {I : Type} [Countable I]

abbrev M (P : A → Prop) := MeasurableSet {z | P z}

theorem mand (h : M P) (g : M Q) : M (fun z => P z ∧ Q z) := h.inter g

theorem mor (h : M P) (g : M Q) : M (fun z => P z ∨ Q z) := h.union g

theorem mnot (h : M P) : M (fun z => ¬ P z) := h.compl

theorem mimp (h : M P) (g : M Q) : M (fun z => P z → Q z) := by
  simp only [imp_iff_not_or]
  exact mor (mnot h) g

theorem miff (h : M P) (g : M Q) : M (fun z => P z ↔ Q z) := by
  simp only [iff_iff_implies_and_implies]
  exact mand (mimp h g) (mimp g h)

theorem mall {p : A → I → Prop} (h : ∀ i, M (fun z => p z i)) :
    M (fun z => ∀ i, p z i) := by
  unfold M
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

theorem mex {p : A → I → Prop} (h : ∀ i, M (fun z => p z i)) :
    M (fun z => ∃ i, p z i) := by
  unfold M
  rw [ofPred_exists]
  exact MeasurableSet.iUnion h

theorem mc (p : Prop) : M (fun _ : A => p) := by
  by_cases h : p <;> simp [M,h]

theorem me {B : Type} [MeasurableSpace B] [MeasurableEq B] {f g : A → B}
    (h : Measurable f) (k : Measurable g) : M (fun z => f z = g z) :=
  measurableSet_eq_fun h k

theorem medge {r : A → Table} {i j : A → ℕ} (hr : Measurable r)
    (hi : Measurable i) (hj : Measurable j) : M (fun z => edge (r z) (i z) (j z)) := by
  have e : (fun z => edge (r z) (i z) (j z)) =
      (fun z => ∃ a b, i z = a ∧ j z = b ∧ r z a b = true) := by
    funext z; simp [edge]
  rw [e]
  apply mex; intro a; apply mex; intro b
  exact mand (me hi measurable_const) (mand (me hj measurable_const)
    (me ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hr)) measurable_const))

theorem ml {r : A → Table} (h : Measurable r) : M (fun z => linear (r z)) := by
  unfold linear
  repeat' first
    | apply mand | apply mall; intro i | apply mnot | apply mimp | apply mor
    | exact medge h measurable_const measurable_const | apply mc

variable {b : A → Book}

theorem mb (h : Measurable b) (i v) : M (fun z => before (b z) i v) :=
  medge h.fst ((measurable_pi_apply v).comp h.snd.fst) measurable_const

theorem mm (h : Measurable b) {i j : A → ℕ} (hi : Measurable i) (hj : Measurable j) :
    M (fun z => elem (b z) (i z) (j z)) := medge h.snd.snd.fst hi hj

theorem ms (h : Measurable b) (i a f) : M (fun z => sat (b z) i a f) := by
  induction f generalizing a with
  | eq => simp only [sat]; apply mc
  | mem => simp only [sat]; exact mm h measurable_const measurable_const
  | bot => simp only [sat]; apply mc
  | imp _ _ u v => simp only [sat]; exact mimp (u a) (v a)
  | ex _ u =>
    simp only [sat]
    apply mex; intro v
    exact mand (mb h i v) (u _)

theorem md (h : Measurable b) (i v a f) : M (fun z => defines (b z) i v a f) := by
  unfold defines
  apply mall; intro w
  exact miff (mm h measurable_const measurable_const) (mand (mb h i w) (ms h i _ f))

theorem mpres (h : Measurable b) (i v) : M (fun z => present (b z) i v) :=
  mor (mb h i v) (me ((measurable_pi_apply v).comp h.snd.fst) measurable_const)

theorem mcheck {x : A → Digit} (hx : Measurable x) (h : Measurable b) :
    M (fun z => checks (x z) (b z)) := by
  unfold checks
  repeat' first
    | exact ml h.fst | apply mand | apply mall; intro i | apply mex; intro i
    | apply miff | apply mimp | apply ms h | apply mpres h | apply mb h
    | apply mc | apply mm h <;> fun_prop | apply me <;> fun_prop

end

theorem desc (r : Table) : ¬ WellFounded (edge r) ↔
    ∃ f : Seq, ∀ n, edge r (f (n+1)) (f n) := by
  rw [wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff]
  exact nonempty_subtype

def test (x : Digit) (s : Table) (w : Book × Seq) :=
  ¬ linear s ∨ (∀ n, edge s (w.2 (n+1)) (w.2 n)) ∨
    checks x w.1 ∧ ∀ i j, edge w.1.1 i j → edge s (w.2 i) (w.2 j)

theorem bigTest (x s) : big x s ↔ ∃ w, test x s w := by
  rw [big,desc]
  constructor
  · rintro (h|⟨f,h⟩|⟨b,h,f,g⟩)
    · exact ⟨default,.inl h⟩
    · exact ⟨(default,f),.inr (.inl h)⟩
    exact ⟨(b,f),.inr (.inr ⟨h,g⟩)⟩
  rintro ⟨⟨b,f⟩,h|h|⟨h,g⟩⟩
  · exact .inl h
  · exact .inr (.inl ⟨f,h⟩)
  exact .inr (.inr ⟨b,h,f,g⟩)

theorem mt {A : Type} [MeasurableSpace A] {x : A → Digit} {s : A → Table}
    {w : A → Book × Seq} (hx : Measurable x) (hs : Measurable s) (hw : Measurable w) :
    M (fun z => test (x z) (s z) (w z)) := by
  unfold test
  refine mor (mnot (ml hs)) (mor ?_ (mand (mcheck hx hw.fst) ?_))
  · apply mall; intro n
    apply medge hs <;> fun_prop
  apply mall; intro i; apply mall; intro j
  apply mimp (medge hw.fst.fst measurable_const measurable_const)
  apply medge hs <;> fun_prop

theorem proj {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [PolishSpace (A × B)] [BorelSpace (A × B)]
    (p : A → B → Prop) (h : M (fun z : A × B => p z.1 z.2)) :
    AnalyticSet {z | ∃ w, p z w} := by
  convert h.analyticSet.image_of_continuous continuous_fst using 1
  ext
  simp [Set.mem_image]

abbrev W := (Book × Seq) × (Book × Seq)

set_option synthInstance.maxSize 8192 in
theorem analyticE : AnalyticSet {z : Point × Point | E z.1 z.2} := by
  have : PolishSpace ((Point × Point) × W) := by unfold W; constructor
  let p := fun (z : Point × Point) (w : W) => z.1.1 = z.2.1 ∧
    (z.1.2 = z.2.2 ∨ test z.1.1 z.1.2 w.1 ∧ test z.2.1 z.2.2 w.2)
  have e : {z : Point × Point | E z.1 z.2} = {z | ∃ w, p z w} := by
    ext z
    simp only [mem_ofPred_eq,E,bigTest,p,W,Prod.exists]
    aesop
  rw [e]
  apply proj p
  unfold p
  apply mand
  · apply me <;> fun_prop
  apply mor
  · apply me <;> fun_prop
  apply mand <;> apply mt <;> fun_prop

theorem wo {r : Table} (l : linear r) (w : WellFounded (edge r)) :
    IsWellOrder ℕ (edge r) where
  trichotomous := by
    intro a b h k
    exact (l.2.2 a b).resolve_right (not_or.mpr ⟨h,k⟩)
  wf := w

theorem pull {r s : Table} (w : WellFounded (edge s)) (h : fits r s) :
    WellFounded (edge r) := by
  obtain ⟨f,hf⟩ := h
  exact Subrelation.wf (fun {i j} => hf i j) (InvImage.wf f w)

def small (r s : Table) := linear r ∧ ∃ f : Seq, (∀ i j, edge r i j → edge s (f i) (f j))
  ∧ ∃ k, ∀ i, edge s (f i) k

theorem compareWO {r s : Table} (l : linear r) (w : WellFounded (edge r))
    (l' : linear s) (w' : WellFounded (edge s)) (h : ¬ fits s r) : small r s := by
  have := wo l w
  have := wo l' w'
  have e : Ordinal.type (edge r) < Ordinal.type (edge s) := by
    by_contra! hn
    obtain ⟨f⟩ := Ordinal.type_le_iff'.mp hn
    exact h ⟨f,fun _ _ => f.map_rel_iff.mpr⟩
  obtain ⟨f⟩ := Ordinal.type_lt_iff.mp e
  exact ⟨l,f,fun _ _ => f.map_rel_iff.mpr,f.top,f.lt_top⟩

theorem leastBook {x} (h : constructible x) :
    ∃ b, checks x b ∧ WellFounded (edge b.1) ∧
      ∀ c, checks x c → WellFounded (edge c.1) → fits b.1 c.1 := by
  let B := {b : Book // checks x b ∧ WellFounded (edge b.1)}
  let ord (b : B) := @Ordinal.type ℕ (edge b.val.1) (wo b.property.1.1 b.property.2)
  obtain ⟨b,hb⟩ := h
  obtain ⟨_,⟨a,rfl⟩,hm⟩ := Ordinal.lt_wf.has_min (range ord) ⟨_,⟨b,hb⟩,rfl⟩
  refine ⟨a.val,a.property.1,a.property.2,fun c hc wc => ?_⟩
  have := wo a.property.1.1 a.property.2
  have := wo hc.1 wc
  have e : ord a ≤ ord ⟨c,hc,wc⟩ := le_of_not_gt (hm _ ⟨⟨c,hc,wc⟩,rfl⟩)
  obtain ⟨f⟩ := Ordinal.type_le_iff'.mp e
  exact ⟨f,fun _ _ => f.map_rel_iff.mpr⟩

theorem complement {x} (h : constructible x) :
    ∃ s, ∀ r, ¬ big x r ↔ small r s := by
  obtain ⟨b,hb,wb,hm⟩ := leastBook h
  refine ⟨b.1,fun r => ?_⟩
  constructor
  · intro hn
    unfold big at hn
    push Not at hn
    exact compareWO hn.1 hn.2.1 hb.1 wb (hn.2.2 b hb)
  rintro ⟨l,f,hf,k,hk⟩
  have wr := pull wb (r := r) ⟨f,hf⟩
  rintro (g|g|⟨c,hc,u⟩)
  · exact g l
  · exact g wr
  obtain ⟨d,hd⟩ := hm c hc (pull wr u)
  obtain ⟨g,hg⟩ := u
  have e (i) : ¬ edge b.1 (f (g (d i))) i := by
    induction i using wb.induction with
    | h i ih => exact fun a => ih _ a (hf _ _ (hg _ _ (hd _ _ a)))
  exact e k (hk _)

set_option synthInstance.maxSize 4096 in
theorem mbig {x} (h : constructible x) : M (big x) := by
  have : PolishSpace (Table × (Book × Seq)) := by constructor
  have : PolishSpace (Table × Seq) := by constructor
  apply AnalyticSet.measurableSet_of_compl
  · have e : {r | big x r} = {r | ∃ w, test x r w} := Set.ext fun r => bigTest x r
    rw [e]
    exact proj (test x) (mt measurable_const measurable_fst measurable_snd)
  obtain ⟨s,hs⟩ := complement h
  let p := fun (r : Table) (f : Seq) => linear r ∧
    (∀ i j, edge r i j → edge s (f i) (f j)) ∧ ∃ k, ∀ i, edge s (f i) k
  have e : {r | big x r}ᶜ = {r | ∃ f, p r f} := by
    ext r
    change ¬ big x r ↔ _
    simp only [hs,small,mem_ofPred_eq,p,← exists_and_left]
  rw [e]
  apply proj p
  unfold p
  refine mand (ml measurable_fst) (mand ?_ ?_)
  · apply mall; intro i; apply mall; intro j
    apply mimp (medge measurable_fst measurable_const measurable_const)
    apply medge measurable_const <;> fun_prop
  apply mex; intro k; apply mall; intro i
  apply medge measurable_const <;> fun_prop

theorem good {x} (h : constructible x) (s : Table) : MeasurableSet (cls (x,s)) := by
  have e : cls (x,s) = {q : Point | x = q.1 ∧ (s = q.2 ∨ big x s ∧ big x q.2)} := by
    ext ⟨y,t⟩
    simp [cls,E]
    grind
  rw [e]
  exact mand (me measurable_const measurable_fst)
    (mor (me measurable_const measurable_snd) (mand (mc _) (measurable_snd (mbig h))))

theorem bad {x} (h : ¬ constructible x) :
    ¬ MeasurableSet (cls (x,fun _ _ => false)) := by
  let t : Table := fun _ _ => false
  have ht : big x t := by
    left
    intro l
    simpa [t,edge] using l.2.2 0 1
  have e : WO = (fun s : Table => (x,s)) ⁻¹' (cls (x,t))ᶜ := by
    ext s
    change linear s ∧ WellFounded (edge s) ↔ ¬ E (x,t) (x,s)
    have g : E (x,t) (x,s) ↔ big x s := by
      simp only [E,ht,true_and]
      exact ⟨fun u => u.elim (fun a => a ▸ ht) id,Or.inr⟩
    rw [g,big]
    push Not
    exact ⟨fun ⟨l,w⟩ => ⟨l,w,fun b hb f => h ⟨b,hb,pull w f⟩⟩,fun a => ⟨a.1,a.2.1⟩⟩
  intro hm
  apply noWO
  rw [e]
  exact (measurable_const.prodMk measurable_id) hm.compl

theorem equivE : Equivalence E := by
  constructor
  · exact fun _ => ⟨rfl,.inl rfl⟩
  · rintro ⟨x,s⟩ ⟨y,t⟩
    simp only [E]
    grind
  · rintro ⟨x,s⟩ ⟨y,t⟩ ⟨z,u⟩
    simp only [E]
    grind

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_207538.main := by
  refine ⟨equivE,analyticE,fun x => ⟨good,bad⟩,?_,?_⟩
  · exact fun h x => Classical.byContradiction fun hn => bad hn (h _)
  · rintro h ⟨x,s⟩
    exact good (h x) s
