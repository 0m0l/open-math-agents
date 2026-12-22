import OMAStatements.S_mo_207538
import Mathlib

/-!
# Constructibility detected by Borelness of classes
Source: https://mathoverflow.net/questions/207538
Credit: @Cameron-Lyons

This also addresses Problem 5.11 of O. Drucker, Borel Canonization of
Analytic Sets with Borel Sections (arXiv:1512.06368). Fix a candidate
real x. Among codes of linear orders keep all ill-founded orders and
every order into which some record of x embeds. Checks on a record are
Borel. If x has no well-founded record the complement of this set,
including the linearity test, is precisely WO. If x has a well-founded
record, use a shortest such record. The complement then consists of
linear orders embeddable below an element of its stage order.

We prove nonanalyticity of WO directly. From a hypothetical continuous
enumeration by Baire space, form a countable relation recording possible
decreases along longer data. It is well-founded. Extend it to a well-order
with a new top and follow a name for that very order, getting a contradiction.
-/

namespace OMA.S_mo_207538

open Filter Set Function MeasureTheory PolishSpace
open scoped Topology BigOperators

noncomputable section

/-! ## Countable Borel operations -/

section

variable {X : Type} [MeasurableSpace X]

def B (p : X → Prop) := MeasurableSet {x | p x}

variable {p q : X → Prop}

theorem B.congr (h : B p) (e : ∀ x, p x ↔ q x) : B q :=
  (show p = q from funext fun x => propext (e x)) ▸ h

theorem B.prop (a : Prop) : B (fun _ : X => a) := by
  by_cases h : a <;> simp [B,h]

theorem B.and (h : B p) (k : B q) : B (fun x => p x ∧ q x) :=
  MeasurableSet.inter h k

theorem B.or (h : B p) (k : B q) : B (fun x => p x ∨ q x) :=
  MeasurableSet.union h k

theorem B.neg (h : B p) : B (fun x => ¬ p x) := MeasurableSet.compl h

theorem B.imp (h : B p) (k : B q) : B (fun x => p x → q x) :=
  (h.neg.or k).congr fun _ => or_iff_not_imp_left.trans (by simp)

theorem B.iff (h : B p) (k : B q) : B (fun x => p x ↔ q x) :=
  ((h.imp k).and (k.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

theorem B.all {I : Type} [Countable I] {r : X → I → Prop}
    (h : ∀ i, B (fun x => r x i)) : B (fun x => ∀ i, r x i) := by
  unfold B
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

theorem B.ex {I : Type} [Countable I] {r : X → I → Prop}
    (h : ∀ i, B (fun x => r x i)) : B (fun x => ∃ i, r x i) := by
  unfold B
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

theorem B.same {Y : Type} [MeasurableSpace Y] [MeasurableEq Y] {f g : X → Y}
    (hf : Measurable f) (hg : Measurable g) : B fun x => f x = g x :=
  measurableSet_eq_fun hf hg

end

/-! ## Truth in countable coded structures -/

section

variable {X : Type} [MeasurableSpace X]

theorem B.atIdx {r : X → Table} {m n : X → ℕ}
    (hr : Measurable r) (hm : Measurable m) (hn : Measurable n) :
    B fun x => edge (r x) (m x) (n x) := by
  have h : B fun x => ∃ i j, m x = i ∧ n x = j ∧ edge (r x) i j := by
    apply B.ex
    intro i
    apply B.ex
    intro j
    exact (B.same hm measurable_const).and ((B.same hn measurable_const).and
      (B.same ((hr.eval (a := i)).eval (a := j)) measurable_const))
  exact h.congr fun _ => by simp

theorem bLinear {r : X → Table} (hr : Measurable r) : B fun x => linear (r x) := by
  have h (i j : ℕ) : B fun x => edge (r x) i j :=
    B.atIdx hr measurable_const measurable_const
  exact (B.all fun i => (h i i).neg).and
    ((B.all fun i => B.all fun j => B.all fun k => (h i j).imp ((h j k).imp (h i k))).and
      (B.all fun i => B.all fun j => (B.prop (i = j)).or ((h i j).or (h j i))))

variable {b : X → Book}

theorem bBefore (hb : Measurable b) (i v : ℕ) : B fun x => before (b x) i v :=
  B.atIdx hb.fst hb.snd.fst.eval measurable_const

theorem bPresent (hb : Measurable b) (i v : ℕ) : B fun x => present (b x) i v :=
  (bBefore hb i v).or (B.same hb.snd.fst.eval measurable_const)

theorem bElem (hb : Measurable b) (v w : ℕ) : B fun x => elem (b x) v w :=
  B.atIdx hb.snd.snd.fst measurable_const measurable_const

theorem bSat (hb : Measurable b) (i : ℕ) (a : List ℕ) (f : Formula) :
    B fun x => sat (b x) i a f := by
  induction f generalizing a with
  | eq j k => exact B.prop _
  | mem j k => exact bElem hb _ _
  | bot => exact B.prop _
  | imp _ _ ih ik => exact (ih a).imp (ik a)
  | ex _ ih => exact B.ex fun v => (bBefore hb i v).and (ih (v :: a))

theorem bDefines (hb : Measurable b) (i v : ℕ) (a : List ℕ) (f : Formula) :
    B fun x => defines (b x) i v a f :=
  B.all fun w => (bElem hb w v).iff ((bBefore hb i w).and (bSat hb i (w::a) f))

theorem bParams (hb : Measurable b) (i : ℕ) (a : List ℕ) :
    B fun x => ∀ j ∈ a, before (b x) i j :=
  B.all fun j => (B.prop _).imp (bBefore hb i j)

end

/-! ## The checks do not require testing well-foundedness -/

section

variable {X : Type} [MeasurableSpace X]

theorem bBook {r : X → Digit} {b : X → Book} (hr : Measurable r) (hb : Measurable b) :
    B fun x => checks (r x) (b x) := by
  unfold checks
  refine (bLinear hb.fst).and (B.and ?_ (B.and ?_ (B.and ?_ (B.and ?_ ?_))))
  · exact B.all fun v => B.all fun w =>
      (B.all fun u => (bElem hb u v).iff (bElem hb u w)).imp (B.prop _)
  · exact B.all fun i => B.all fun v => (bPresent hb i v).imp
      (B.ex fun a => (bParams hb i a).and (B.ex fun f => bDefines hb i v a f))
  · exact B.all fun i => B.all fun a => (bParams hb i a).imp
      (B.all fun f => B.ex fun v => (bPresent hb i v).and (bDefines hb i v a f))
  · apply B.all
    intro n
    apply B.all
    intro v
    exact (B.atIdx hb.snd.snd.fst measurable_const hb.snd.snd.snd.fst.eval).iff
      (B.ex fun m => (B.prop (m < n)).and (B.same hb.snd.snd.snd.fst.eval measurable_const))
  · apply B.all
    intro v
    exact (B.atIdx hb.snd.snd.fst measurable_const hb.snd.snd.snd.snd).iff
      (B.ex fun n => (B.same hr.eval measurable_const).and
        (B.same hb.snd.snd.snd.fst.eval measurable_const))

def maps (r s : Table) (f : ℕ → ℕ) := ∀ i j, edge r i j → edge s (f i) (f j)

theorem bMaps {r s : X → Table} {f : X → ℕ → ℕ}
    (hr : Measurable r) (hs : Measurable s) (hf : Measurable f) :
    B fun x => maps (r x) (s x) (f x) :=
  B.all fun _ => B.all fun _ => (B.atIdx hr measurable_const measurable_const).imp
    (B.atIdx hs hf.eval hf.eval)

end

/-! ## The coding spaces -/

instance digit_polish : PolishSpace Digit := ⟨⟩
instance table_polish : PolishSpace Table := ⟨⟩
instance book_polish : PolishSpace Book := ⟨⟩
instance point_polish : PolishSpace Point := ⟨⟩
instance book_borel : BorelSpace Book := by
  have : BorelSpace (Table × (ℕ → ℕ) × ℕ) := Prod.borelSpace
  have : BorelSpace ((ℕ → ℕ) × Table × (ℕ → ℕ) × ℕ) := Prod.borelSpace
  exact Prod.borelSpace

/-! ## Projection and analytic predicates -/

section

variable {X : Type} [TopologicalSpace X]

def A (p : X → Prop) := AnalyticSet {x | p x}

variable {p q : X → Prop}

theorem A.congr (h : A p) (e : ∀ x, p x ↔ q x) : A q :=
  (show p = q from funext fun x => propext (e x)) ▸ h

theorem A.or (h : A p) (k : A q) : A (fun x => p x ∨ q x) := by
  let s : Bool → Set X := fun b => cond b {x | p x} {x | q x}
  have hs : ∀ b, AnalyticSet (s b)
    | true => h
    | false => k
  have he : {x | p x ∨ q x} = ⋃ b, s b := by ext; simp [s,or_comm]
  unfold A
  rw [he]
  exact AnalyticSet.iUnion hs

theorem A.and [T2Space X] (h : A p) (k : A q) : A (fun x => p x ∧ q x) := by
  let s : Bool → Set X := fun b => cond b {x | p x} {x | q x}
  have hs : ∀ b, AnalyticSet (s b)
    | true => h
    | false => k
  have he : {x | p x ∧ q x} = ⋂ b, s b := by ext; simp [s,and_comm]
  unfold A
  rw [he]
  exact AnalyticSet.iInter hs

theorem A.project {Y : Type} [TopologicalSpace Y] {r : X → Y → Prop}
    (h : A fun p : X × Y => r p.1 p.2) : A (fun x => ∃ y, r x y) := by
  have he : {x | ∃ y, r x y} = Prod.fst '' {p : X × Y | r p.1 p.2} := by
    ext
    simp [Set.mem_image]
  unfold A
  rw [he]
  exact AnalyticSet.image_of_continuous h continuous_fst

variable [MeasurableSpace X] [PolishSpace X] [BorelSpace X]

theorem B.toA (h : B p) : A p := MeasurableSet.analyticSet h

theorem aBad {r : X → Table} (hr : Measurable r) :
    A fun x => ¬ WellFounded (edge (r x)) := by
  have h : A fun x => ∃ f : ℕ → ℕ, ∀ n, edge (r x) (f (n+1)) (f n) := by
    apply A.project
    apply B.toA
    exact B.all fun n => B.atIdx (hr.comp measurable_fst) measurable_snd.eval measurable_snd.eval
  apply h.congr
  intro x
  rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff]
  exact nonempty_subtype.symm

theorem aFits {r s : X → Table} (hr : Measurable r) (hs : Measurable s) :
    A fun x => fits (r x) (s x) := by
  unfold fits
  apply A.project
  exact (bMaps (hr.comp measurable_fst) (hs.comp measurable_fst) measurable_snd).toA

theorem aBig {r : X → Digit} {s : X → Table} (hr : Measurable r) (hs : Measurable s) :
    A fun x => big (r x) (s x) := by
  unfold big
  refine (bLinear hs).neg.toA.or ((aBad hs).or ?_)
  apply A.project
  have : PolishSpace (X × Book) := ⟨⟩
  have : BorelSpace (X × Book) := Prod.borelSpace
  exact (bBook (hr.comp measurable_fst) measurable_snd).toA.and
    (aFits measurable_snd.fst (hs.comp measurable_fst))

end

/-! ## One analytic equivalence relation -/

theorem equivE : Equivalence E := by
  refine ⟨fun p => ⟨rfl,.inl rfl⟩,?_,?_⟩
  · rintro ⟨x,r⟩ ⟨y,s⟩ h
    change x = y ∧ (r = s ∨ big x r ∧ big y s) at h
    obtain ⟨rfl,h⟩ := h
    exact ⟨rfl,h.imp Eq.symm And.symm⟩
  · rintro ⟨x,r⟩ ⟨y,s⟩ ⟨z,t⟩ h k
    change x = y ∧ (r = s ∨ big x r ∧ big y s) at h
    change y = z ∧ (s = t ∨ big y s ∧ big z t) at k
    obtain ⟨rfl,h⟩ := h
    obtain ⟨rfl,k⟩ := k
    exact ⟨rfl,by rcases h with rfl | h; exact k
                  rcases k with rfl | k; exact .inr h
                  exact .inr ⟨h.1,k.2⟩⟩

theorem graphE : AnalyticSet {z : Point × Point | E z.1 z.2} := by
  have : PolishSpace (Point × Point) := ⟨⟩
  have : BorelSpace (Point × Point) := Prod.borelSpace
  change A fun z : Point × Point => E z.1 z.2
  exact (B.same measurable_fst.fst measurable_snd.fst).toA.and
    ((B.same measurable_fst.snd measurable_snd.snd).toA.or
      ((aBig measurable_fst.fst measurable_fst.snd).and
        (aBig measurable_snd.fst measurable_snd.snd)))

theorem transfer_wf {r s : Table} (h : fits r s) (hs : WellFounded (edge s)) :
    WellFounded (edge r) := by
  obtain ⟨f,hf⟩ := h
  exact Subrelation.wf (q := edge r) (r := InvImage (edge s) f)
    (fun {_ _} hij => hf _ _ hij) (InvImage.wf f hs)

theorem big_old {x : Digit} (h : ¬ constructible x) (r : Table) :
    ¬ big x r ↔ linear r ∧ WellFounded (edge r) := by
  refine ⟨fun hn => ⟨by_contra fun k => hn (.inl k),
    by_contra fun k => hn (.inr (.inl k))⟩, ?_⟩
  rintro ⟨hl,hw⟩ (k|k|⟨b,hb,hf⟩)
  · exact k hl
  · exact k hw
  · exact h ⟨b,hb,transfer_wf hf hw⟩

/-! ## Comparison with the shortest well-founded record -/

def WO := {r : Table | linear r ∧ WellFounded (edge r)}

theorem ordered {r : Table} (hr : r ∈ WO) : IsWellOrder ℕ (edge r) := by
  have : IsWellFounded ℕ (edge r) := ⟨hr.2⟩
  have : Std.Trichotomous (edge r) := ⟨fun i j h k => by
    rcases hr.1.2.2 i j with h'|h'|h'
    · exact h'
    · exact (h h').elim
    · exact (k h').elim⟩
  exact ⟨⟩

theorem fits_refl (r : Table) : fits r r := ⟨id, fun _ _ => id⟩

theorem fits_trans {r s u : Table} (h : fits r s) (k : fits s u) : fits r u := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨g ∘ f,fun i j h => hg _ _ (hf i j h)⟩

theorem fits_le {r s : Table} [IsWellOrder ℕ (edge r)] [IsWellOrder ℕ (edge s)]
    (h : Ordinal.type (edge r) ≤ Ordinal.type (edge s)) : fits r s := by
  obtain ⟨e⟩ := Ordinal.type_le_iff.mp h
  exact ⟨e.toRelEmbedding,fun _ _ h => e.toRelEmbedding.map_rel_iff.mpr h⟩

def short (r s : Table) : Prop :=
  ∃ f : ℕ → ℕ, maps r s f ∧ ∃ t, ∀ i, edge s (f i) t

theorem short_of_no_fit {r s : Table} (hr : r ∈ WO) (hs : s ∈ WO) (h : ¬ fits s r) :
    short r s := by
  have := ordered hr
  have := ordered hs
  have hlt : Ordinal.type (edge r) < Ordinal.type (edge s) :=
    lt_of_not_ge fun hle => h (fits_le hle)
  obtain ⟨e⟩ := Ordinal.type_lt_iff.mp hlt
  exact ⟨e.toRelEmbedding,fun _ _ hij => e.toRelEmbedding.map_rel_iff.mpr hij,e.top,e.lt_top⟩

theorem short_excludes {r s : Table} (hs : WellFounded (edge s)) (h : short r s) :
    ¬ fits s r := by
  obtain ⟨f,hf,t,ht⟩ := h
  rintro ⟨g,hg⟩
  let D := {k | edge s (f (g k)) k}
  obtain ⟨k,hk,hmin⟩ := hs.has_min D ⟨t,ht _⟩
  exact hmin (f (g k)) (hf _ _ (hg _ _ hk)) hk

theorem least_record {x : Digit} (h : constructible x) :
    ∃ b, checks x b ∧ b.1 ∈ WO ∧ ∀ c, checks x c → WellFounded (edge c.1) → fits b.1 c.1 := by
  let I := {b : Book // checks x b ∧ WellFounded (edge b.1)}
  have hi (i : I) : i.val.1 ∈ WO := ⟨i.2.1.1,i.2.2⟩
  let f : I → Ordinal := fun i => @Ordinal.type ℕ (edge i.val.1) (ordered (hi i))
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,_,hm⟩ := (InvImage.wf f wellFounded_lt).has_min Set.univ ⟨⟨a,ha⟩, trivial⟩
  refine ⟨b.val,b.2.1,hi b,fun c hc hw => ?_⟩
  let d : I := ⟨c,hc,hw⟩
  exact @fits_le b.val.1 c.1 (ordered (hi b)) (ordered (hi d))
    (le_of_not_gt (hm d trivial))

/-! ## All classes over a constructible real are Borel -/

theorem aShort (s : Table) : A fun r => short r s := by
  unfold short
  apply A.project
  apply B.toA
  refine (bMaps measurable_fst measurable_const measurable_snd).and (B.ex fun t => ?_)
  exact B.all fun i => B.atIdx measurable_const measurable_snd.eval measurable_const

theorem big_borel {x : Digit} (h : constructible x) : MeasurableSet {r | big x r} := by
  obtain ⟨b,hb,hwo,hmin⟩ := least_record h
  apply AnalyticSet.measurableSet_of_compl
  · exact aBig measurable_const measurable_id
  · have hh := (bLinear (measurable_id (α := Table))).toA.and (aShort b.1)
    apply hh.congr (q := fun r => ¬ big x r)
    intro r
    constructor
    · rintro ⟨hl,hs⟩
      have hw : WellFounded (edge r) := transfer_wf ⟨hs.choose,hs.choose_spec.1⟩ hwo.2
      rintro (k|k|⟨c,hc,hf⟩)
      · exact k hl
      · exact k hw
      · exact short_excludes hwo.2 hs (fits_trans (hmin c hc (transfer_wf hf hw)) hf)
    · intro hn
      have hr : r ∈ WO :=
        (show linear r ∧ WellFounded (edge r) from
          ⟨by_contra fun h => hn (.inl h),by_contra fun h => hn (.inr (.inl h))⟩)
      exact ⟨hr.1,short_of_no_fit hr hwo (fun h => hn (.inr (.inr ⟨b,hb,h⟩)))⟩

theorem old_classes {x : Digit} (h : constructible x) (s : Table) :
    MeasurableSet (cls (x,s)) := by
  have hh : B (fun q : Point => big x q.2) := (big_borel h).preimage measurable_snd
  have he : B (fun q : Point => x = q.1 ∧ (s = q.2 ∨ big x s ∧ big x q.2)) :=
    (B.same measurable_const measurable_fst).and ((B.same measurable_const measurable_snd).or
      ((B.prop (big x s)).and hh))
  apply he.congr (q := fun q => E (x,s) q)
  rintro ⟨y,t⟩
  simp only [E]
  by_cases hxy : x = y <;> simp [hxy]

/-! ## Nested finite data and the universal descending relation -/

abbrev SeqN := ℕ → ℕ
abbrev Word := List ℕ
abbrev Node := Word × ℕ

def plays (x : SeqN) (a : Word) := ∀ i < a.length, x i = a.getD i 0

def longer (a b : Word) :=
  a.length < b.length ∧ ∀ i < a.length, b.getD i 0 = a.getD i 0

def down (F : SeqN → Table) (b a : Node) : Prop :=
  longer a.1 b.1 ∧ ∀ x, plays x b.1 → edge (F x) b.2 a.2

theorem chain_real {s : ℕ → Word} (h : ∀ n, longer (s n) (s (n+1))) :
    ∃ x : SeqN, ∀ n, plays x (s n) := by
  have hlen : StrictMono fun n => (s n).length :=
    strictMono_nat_of_lt_succ fun n => (h n).1
  have he (i m n : ℕ) (hi : i < (s m).length) (hmn : m ≤ n) :
      (s n).getD i 0 = (s m).getD i 0 := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((h n).2 i (hi.trans_le (hlen.monotone hn))).trans ih
  refine ⟨fun i => (s (i+1)).getD i 0, fun n i hi => ?_⟩
  have hi' : i < (s (i+1)).length := (Nat.lt_succ_self i).trans_le (hlen.id_le _)
  exact (he i _ (max n (i+1)) hi' (le_max_right _ _)).symm.trans
    (he i _ _ hi (le_max_left _ _))

theorem no_chain {X : Type} {r : X → X → Prop}
    (h : ∀ f : ℕ → X, (∀ n, r (f (n+1)) (f n)) → False) :
    WellFounded r :=
  wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun f => h f.val f.2⟩

theorem down_wf {F : SeqN → Table} (h : ∀ x, F x ∈ WO) : WellFounded (down F) := by
  apply no_chain
  intro f hf
  obtain ⟨x,hx⟩ := chain_real (s := fun n => (f n).1) fun n => (hf n).1
  exact (wellFounded_iff_isEmpty_descending_chain.mp (h x).2).false
    ⟨fun n => (f n).2,fun n => (hf n).2 x (hx _)⟩

/-! ## Continuity makes each decrease visible after finitely many digits -/

def word (x : SeqN) (n : ℕ) : Word := (List.range n).map x

theorem word_len (x : SeqN) (n : ℕ) : (word x n).length = n := by simp [word]

theorem plays_word (x : SeqN) (n : ℕ) : plays x (word x n) := by
  intro i hi
  rw [word_len] at hi
  simp [word,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]

theorem realize_step {F : SeqN → Table} (hF : Continuous F) {x : SeqN} {a : Word}
    (ha : plays x a) {i j : ℕ} (h : edge (F x) j i) :
    ∃ b, plays x b ∧ down F (b,j) (a,i) := by
  have cont : Continuous fun y => F y j i :=
    (continuous_apply i).comp ((continuous_apply j).comp hF)
  have ho : IsOpen {y | edge (F y) j i} :=
    (isOpen_discrete ({true} : Set Bool)).preimage cont
  obtain ⟨_,⟨z,n,rfl⟩,hx,hs⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open h ho
  let k := max n (a.length+1)
  have hk : a.length < k := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have he := plays_word x k
  refine ⟨word x k,he,⟨by simpa only [word_len] using hk,?_⟩,?_⟩
  · intro d hd
    exact (he d (by rw [word_len]; exact hd.trans hk)).symm.trans (ha d hd)
  · intro y hy
    apply hs
    rw [PiNat.mem_cylinder_iff] at hx ⊢
    intro d hd
    have hk' : d < (word x k).length := by rw [word_len]; exact hd.trans_le (le_max_left _ _)
    exact (hy d hk').trans ((he d hk').symm.trans (hx d hd))

/-! ## Extending the universal relation and diagonalizing -/

def decodeN (i : ℕ) : Node := Denumerable.ofNat Node (i-1)
def encodeN (v : Node) := Encodable.encode v + 1

theorem decode_encodeN (v : Node) : decodeN (encodeN v) = v := by
  simp only [decodeN,encodeN,Nat.add_sub_cancel,Denumerable.ofNat_encode]

def lifted (F : SeqN → Table) (i j : ℕ) :=
  i ≠ 0 ∧ (j = 0 ∨ down F (decodeN i) (decodeN j))

theorem lifted_wf {F : SeqN → Table} (h : ∀ x, F x ∈ WO) : WellFounded (lifted F) := by
  apply no_chain
  intro f hf
  exact (wellFounded_iff_isEmpty_descending_chain.mp (down_wf h)).false
    ⟨fun n => decodeN (f (n+1)),fun n => ((hf (n+1)).2.resolve_left (hf n).1)⟩

theorem table_cover {r : ℕ → ℕ → Prop} (hr : WellFounded r) :
    ∃ s ∈ WO, ∀ i j, r i j → edge s i j := by
  classical
  have : IsWellFounded ℕ r := ⟨hr⟩
  obtain ⟨u,hu,hw⟩ := IsWellFounded.exists_well_order_ge r
  let s : Table := fun i j => decide (u i j)
  have he : edge s = u := by ext i j; simp [edge,s]
  refine ⟨s,?_,fun i j h => by rw [he]; exact hu i j h⟩
  change linear s ∧ WellFounded (edge s)
  unfold linear
  rw [he]
  refine ⟨⟨fun i => irrefl_of u i,fun i j k a b => trans_of u a b,?_⟩,hw.wf⟩
  intro i j
  rcases trichotomous (r := u) i j with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

theorem diagonal {F : SeqN → Table} (hf : Continuous F) (h : ∀ x, F x ∈ WO) :
    ∃ r ∈ WO, r ∉ range F := by
  obtain ⟨r,hr,he⟩ := table_cover (lifted_wf h)
  refine ⟨r,hr,?_⟩
  rintro ⟨x,rfl⟩
  let D := {v : Node | plays x v.1 ∧ edge (F x) (encodeN v) v.2}
  have h0 : ([],0) ∈ D :=
    ⟨by simp [plays],he _ _ ⟨Nat.succ_ne_zero _,.inl rfl⟩⟩
  obtain ⟨v,hv,hmin⟩ := (down_wf h).has_min D ⟨_,h0⟩
  obtain ⟨a,ha,hd⟩ := realize_step hf hv.1 hv.2
  let w := (a,encodeN v)
  have hw : w ∈ D := by
    refine ⟨ha,he _ _ ⟨Nat.succ_ne_zero _,.inr ?_⟩⟩
    simpa only [w,decode_encodeN] using hd
  exact hmin w hw hd

/-! ## A non-Borel class over every new real -/

theorem no_analytic_wo : ¬ AnalyticSet WO := by
  intro h
  rw [AnalyticSet] at h
  rcases h with h|⟨F,hf,he⟩
  · obtain ⟨r,hr,_⟩ := table_cover (wellFounded_lt (α := ℕ))
    exact Set.notMem_empty r (h ▸ hr)
  · have hall : ∀ x, F x ∈ WO := fun x => he ▸ (mem_range_self x)
    obtain ⟨r,hr,hno⟩ := diagonal hf hall
    exact hno (he.symm ▸ hr)

def base : Table := fun _ _ => false

theorem base_big (x : Digit) : big x base := by
  refine Or.inl fun h => ?_
  simpa [base,edge] using h.2.2 0 1

theorem new_class {x : Digit} (h : ¬ constructible x) :
    ¬ MeasurableSet (cls (x,base)) := by
  intro hm
  have hc : Measurable (fun r : Table => ((x,r) : Point)) :=
    measurable_const.prodMk measurable_id
  have he : (fun r : Table => ((x,r) : Point)) ⁻¹' (cls (x,base))ᶜ = WO := by
    ext r
    change (¬ E (x,base) (x,r)) ↔ _
    rw [show E (x,base) (x,r) ↔ big x r by
      constructor
      · rintro ⟨_,hr|hr⟩
        · change base = r at hr
          subst r
          exact base_big x
        · exact hr.2
      · exact fun a => ⟨rfl,.inr ⟨base_big x,a⟩⟩]
    exact big_old h r
  exact no_analytic_wo (he ▸ (hm.compl.preimage hc).analyticSet)

end

end OMA.S_mo_207538

open OMA.S_mo_207538

theorem OMA.solution : type_of% @OMA.S_mo_207538.main := by
  refine ⟨equivE, graphE, fun x => ⟨old_classes,new_class⟩,?_,?_⟩
  · intro h x
    by_contra hn
    exact new_class hn (h (x,base))
  · exact fun h p => old_classes (h p.1) p.2
