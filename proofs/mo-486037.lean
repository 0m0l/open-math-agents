import OMAStatements.S_mo_486037
import Mathlib

-- Problem: mo-486037
-- Upstream: https://mathoverflow.net/questions/486037
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_486037 Topology
namespace OMA.Aux_mo_486037
noncomputable section
open scoped unitInterval
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

def qm {s : Setoid A} {r : Setoid B} (f : A → B) (hf : Continuous f)
    (h : ∀ a b, s.r a b → r.r (f a) (f b)) : C(Quotient s, Quotient r) :=
  ⟨Quotient.lift (fun x => Quotient.mk r (f x)) (fun a b e => Quotient.sound (h a b e)),
   (continuous_quot_mk.comp hf).quotient_lift _⟩

theorem qc {s : Setoid A} {f : I × Quotient s → B}
    (h : Continuous fun x : I × A => f (x.1, Quotient.mk s x.2)) : Continuous f := by
  let g : A → C(I,B) := fun a => ⟨fun t => f (t, Quotient.mk s a),
    h.comp (continuous_id.prodMk continuous_const)⟩
  have hg : Continuous g := (ContinuousMap.curry
    (⟨_, h.comp continuous_swap⟩ : C(A × I,B))).continuous
  let F : Quotient s → C(I,B) := Quotient.lift g (by
    intro a b e
    ext t
    exact congrArg (fun q => f (t,q)) (Quotient.sound e))
  have hF : Continuous F := hg.quotient_lift _
  convert (hF.comp (continuous_snd : Continuous (@Prod.snd I (Quotient s)))).eval continuous_fst using 1
  funext ⟨t,q⟩
  induction q using Quotient.inductionOn
  rfl

variable {X Y : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]

def sh (e : ∀ i, X i ≃ₜ Y i) : (Σ i, X i) ≃ₜ (Σ i, Y i) where
  toEquiv := Equiv.sigmaCongrRight fun i => (e i).toEquiv
  continuous_toFun := continuous_sigma_iff.mpr fun i => continuous_sigmaMk.comp (e i).continuous
  continuous_invFun := continuous_sigma_iff.mpr fun i => continuous_sigmaMk.comp (e i).symm.continuous

variable {m n k : ℕ}
def forget (p : LabeledOrderedConf n sphereZero k) : OrderedConf n k :=
  ⟨p.val.1,p.property.1⟩
def label (p : OrderedConf n k) : LabeledOrderedConf n sphereZero k :=
  ⟨(p.val, fun _ => true),p.property,fun _ => fun h => Bool.noConfusion h⟩

def lh (n k : ℕ) : LabeledUnorderedConf n sphereZero k ≃ₜ UnorderedConf n k where
  toFun := qm (s := labeledPermSetoid n sphereZero k) (r := confPermSetoid n k)
    forget (by unfold forget; fun_prop) (by rintro a b ⟨perm,h,_⟩; exact ⟨perm,h⟩)
  invFun := qm (s := confPermSetoid n k) (r := labeledPermSetoid n sphereZero k)
    label (by unfold label; fun_prop) (by rintro a b ⟨perm,h⟩; exact ⟨perm,h,fun _ => rfl⟩)
  left_inv := by
    intro q
    refine Quotient.inductionOn q fun p => Quotient.sound ?_
    exact ⟨Equiv.refl _,fun _ => rfl,fun i => (Bool.eq_true_of_not_eq_false (p.property.2 i)).symm⟩
  right_inv := by intro q; exact Quotient.inductionOn q fun _ => rfl
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

def bf (p : LabeledBoundedOrderedConf m sphereZero k) : BoundedOrderedConf m k :=
  ⟨(p.val.1,p.val.2.1),p.property.1,p.property.2.1,p.property.2.2.1⟩
def bl (p : BoundedOrderedConf m k) : LabeledBoundedOrderedConf m sphereZero k :=
  ⟨(p.val.1,p.val.2,fun _ => true),p.property.1,p.property.2.1,p.property.2.2,
    fun _ => fun h => Bool.noConfusion h⟩

def bh (m k : ℕ) : LabeledBoundedUnorderedConf m sphereZero k ≃ₜ BoundedUnorderedConf m k where
  toFun := qm (s := labeledBoundedPermSetoid m sphereZero k) (r := boundedPermSetoid m k)
    bf (by unfold bf; fun_prop) (by rintro a b ⟨e,perm,h,_⟩; exact ⟨e,perm,h⟩)
  invFun := qm (s := boundedPermSetoid m k) (r := labeledBoundedPermSetoid m sphereZero k)
    bl (by unfold bl; fun_prop) (by rintro a b ⟨e,perm,h⟩; exact ⟨e,perm,h,fun _ => rfl⟩)
  left_inv := by
    intro q
    refine Quotient.inductionOn q fun p => Quotient.sound ?_
    exact ⟨rfl,Equiv.refl _,fun _ => rfl,fun i =>
      (Bool.eq_true_of_not_eq_false (p.property.2.2.2 i)).symm⟩
  right_inv := by intro q; exact Quotient.inductionOn q fun _ => rfl
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

def width (a : SegalMonoid m) : ℝ :=
  Quotient.lift (s := boundedPermSetoid m a.1) (fun p : BoundedOrderedConf m a.1 => p.val.1) (fun _ _ h => h.1) a.2

def pts (a : SegalMonoid m) : Set (Fin (m+1) → ℝ) :=
  Quotient.lift (s := boundedPermSetoid m a.1) (fun p : BoundedOrderedConf m a.1 => Set.range p.val.2) (by
    rintro a b ⟨_,e,h⟩
    rw [← show a.val.2 ∘ e = b.val.2 from funext h, Set.range_comp, e.surjective.range_eq,
      Set.image_univ]) a.2

theorem se {a b : SegalMonoid m} (hk : a.1 = b.1) (hw : width a = width b)
    (hp : pts a = pts b) : a = b := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  change i = j at hk
  subst j
  refine congrArg (Sigma.mk i) ?_
  revert hw hp
  refine Quotient.inductionOn₂ a b ?_
  intro p q hw hp
  change Set.range p.val.2 = Set.range q.val.2 at hp
  have h : ∀ i, ∃ j, p.val.2 j = q.val.2 i := fun i =>
    by change q.val.2 i ∈ Set.range p.val.2; rw [hp]; exact Set.mem_range_self _
  choose f hf using h
  have hi : Function.Injective f := by
    intro x y he
    apply q.property.2.1
    rw [← hf, ← hf, he]
  exact Quotient.sound ⟨hw,Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

theorem wm (a b : SegalMonoid m) : width (segalMul a b) = width a + width b := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  exact Quotient.inductionOn₂ a b fun _ _ => rfl

theorem pm (a b : SegalMonoid m) : pts (segalMul a b) =
    pts a ∪ shiftFirstCoord (width a) '' pts b := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  refine Quotient.inductionOn₂ a b ?_
  intro p q
  change Set.range (concatBounded p q).val.2 =
    Set.range p.val.2 ∪ shiftFirstCoord p.val.1 '' Set.range q.val.2
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    refine Fin.addCases (fun l => ?_) (fun l => ?_) u
    · exact Or.inl ⟨l,by simp [concatBounded]⟩
    · exact Or.inr ⟨_,⟨l,rfl⟩,by simp [concatBounded]⟩
  · rintro (⟨l,rfl⟩ | ⟨_,⟨l,rfl⟩,rfl⟩)
    · exact ⟨Fin.castAdd j l,by simp [concatBounded]⟩
    · exact ⟨Fin.natAdd i l,by simp [concatBounded]⟩

theorem laws (m : ℕ) :
    (∀ a b c : SegalMonoid m, segalMul (segalMul a b) c = segalMul a (segalMul b c)) ∧
    (∀ a : SegalMonoid m, segalMul (segalOne m) a = a) ∧
    (∀ a : SegalMonoid m, segalMul a (segalOne m) = a) := by
  have w : width (segalOne m) = 0 := rfl
  have p : pts (segalOne m) = ∅ := Set.range_eq_empty (Fin.elim0 : Fin 0 → Fin (m+1) → ℝ)
  have z : @shiftFirstCoord m 0 = id := by
    funext x j
    by_cases h : j = 0 <;> simp [shiftFirstCoord,h]
  have add (a b : ℝ) : @shiftFirstCoord m (a+b) = shiftFirstCoord a ∘ shiftFirstCoord b := by
    funext x j
    by_cases h : j = 0 <;> simp [shiftFirstCoord,h]; ring
  refine ⟨fun a b c => se (Nat.add_assoc _ _ _) (by simp [wm,add_assoc]) ?_,
    fun a => se (Nat.zero_add _) (by simp [wm,w]) ?_,
    fun a => se (Nat.add_zero _) (by simp [wm,w]) ?_⟩
  · simp only [pm,wm,Set.image_union,Set.union_assoc,Set.image_image,add,Function.comp_def]
  · simp [pm,w,p,z]
  · simp [pm,p]

theorem sc {f : I × (Σ i, X i) → B}
    (h : ∀ i, Continuous fun x : I × X i => f (x.1, ⟨i,x.2⟩)) : Continuous f := by
  let g : (Σ i, X i × I) → B := fun x => f (x.2.2,⟨x.1,x.2.1⟩)
  have hg : Continuous g := continuous_sigma_iff.mpr fun i => (h i).comp continuous_swap
  exact hg.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)

def radius (p : OrderedConf (m+1) k) : ℝ := 1 + ∑ i, |p.val i 0|

theorem rad (p : OrderedConf (m+1) k) : 0 < radius p := by
  unfold radius
  positivity

theorem bound (p : OrderedConf (m+1) k) (i : Fin k) : |p.val i 0| < radius p := by
  have h := Finset.single_le_sum (f := fun j => |p.val j 0|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i)
  unfold radius
  linarith

def shift (p : OrderedConf (m+1) k) (a : ℝ) : OrderedConf (m+1) k :=
  ⟨fun i j => p.val i j + a, by
    intro i j h
    exact p.property (funext fun l => add_right_cancel (congrFun h l))⟩

def dropW (p : BoundedOrderedConf m k) : OrderedConf (m+1) k :=
  ⟨p.val.2,p.property.2.1⟩

def pack (p : OrderedConf (m+1) k) : BoundedOrderedConf m k :=
  ⟨(2 * radius p,(shift p (radius p)).val),by
    refine ⟨by linarith [rad p], (shift p _).property, fun i => ?_⟩
    change 0 < p.val i 0 + radius p ∧ p.val i 0 + radius p < 2 * radius p
    constructor <;> linarith [(abs_lt.mp (bound p i)).1,(abs_lt.mp (bound p i)).2]⟩

def slide (t : I) (p : BoundedOrderedConf m k) : BoundedOrderedConf m k :=
  ⟨((1-t.val)*(2*radius (dropW p)) + t.val*p.val.1,
     (shift (dropW p) ((1-t.val)*radius (dropW p))).val), by
    have ht := t.property.1
    have hs := sub_nonneg.mpr t.property.2
    have hr := rad (dropW p)
    have hw := p.property.1
    refine ⟨by dsimp; positivity, (shift _ _).property, fun i => ?_⟩
    have a := (p.property.2.2 i).1
    have b := (p.property.2.2 i).2
    have c := (abs_lt.mp (bound (dropW p) i)).2
    change p.val.2 i 0 < radius (dropW p) at c
    change 0 < p.val.2 i 0 + (1-t.val)*radius (dropW p) ∧
      p.val.2 i 0 + (1-t.val)*radius (dropW p) < (1-t.val)*(2*radius (dropW p)) + t.val*p.val.1
    refine ⟨by positivity,?_⟩
    rcases lt_or_eq_of_le t.property.2 with l|l
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr b.le),mul_pos (sub_pos.mpr l) (sub_pos.mpr c)]
    · rw [l]; simpa using b⟩

theorem re {p q : OrderedConf (m+1) k} {e : Equiv.Perm (Fin k)}
    (h : ∀ i, p.val (e i) = q.val i) : radius p = radius q := by
  unfold radius
  congr 1
  symm
  exact Finset.sum_equiv e (by simp) (fun i _ => by rw [h])

theorem cp (i : Fin k) (j : Fin n) : Continuous fun p : OrderedConf n k => p.val i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem cr : Continuous (@radius m k) := by
  unfold radius
  exact continuous_const.add (continuous_finsetSum _ fun i _ => (cp i 0).abs)

def down (m k : ℕ) : C(BoundedUnorderedConf m k,UnorderedConf (m+1) k) :=
  qm (s := boundedPermSetoid m k) (r := confPermSetoid (m+1) k) dropW
    (by unfold dropW; fun_prop) (by rintro p q ⟨_,e,h⟩; exact ⟨e,h⟩)
def up (m k : ℕ) : C(UnorderedConf (m+1) k,BoundedUnorderedConf m k) :=
  qm (s := confPermSetoid (m+1) k) (r := boundedPermSetoid m k) pack
    (by
      refine Continuous.subtype_mk (Continuous.prodMk (continuous_const.mul cr) ?_) _
      exact continuous_pi fun i => continuous_pi fun j => (cp i j).add cr) (by
      rintro p q ⟨e,h⟩
      exact ⟨by simp [pack,re h],e,fun i => by simp [pack,shift,h,re h]⟩)

def sl (m k : ℕ) (t : I) : C(BoundedUnorderedConf m k,BoundedUnorderedConf m k) :=
  qm (s := boundedPermSetoid m k) (r := boundedPermSetoid m k) (slide t)
    (by unfold slide shift dropW; have h := @cr m k; have c := @cp (m+1) k; fun_prop) (by
      rintro p q ⟨w,e,h⟩
      have r := re (p := dropW p) (q := dropW q) (e := e) h
      exact ⟨by simp [slide,r,w],e,fun i => by simp [slide,shift,r]; simp [dropW,h]⟩)

def us (m k : ℕ) (t : I) : C(UnorderedConf (m+1) k,UnorderedConf (m+1) k) :=
  qm (s := confPermSetoid (m+1) k) (r := confPermSetoid (m+1) k)
    (fun p => shift p ((1-t.val)*radius p))
    (by
      exact Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j =>
        (cp i j).add (continuous_const.mul cr)) _) (by
      rintro p q ⟨e,h⟩
      exact ⟨e,fun i => by simp [shift,h,re h]⟩)

def seg (m : ℕ) : ContinuousMap.HomotopyEquiv (SegalMonoid m) (ConfSpace (m+1)) where
  toFun := ⟨fun a => ⟨a.1,down m a.1 a.2⟩,continuous_sigma_iff.mpr fun i =>
    continuous_sigmaMk.comp (down m i).continuous⟩
  invFun := ⟨fun a => ⟨a.1,up m a.1 a.2⟩,continuous_sigma_iff.mpr fun i =>
    continuous_sigmaMk.comp (up m i).continuous⟩
  left_inv := by
    refine ⟨⟨⟨fun x => ⟨x.2.1,sl m x.2.1 x.1 x.2.2⟩,?_⟩,?_,?_⟩⟩
    · refine sc (X := BoundedUnorderedConf m) fun i => qc (s := boundedPermSetoid m i) ?_
      apply continuous_sigmaMk.comp
      refine (isQuotientMap_quotient_mk' (s := boundedPermSetoid m i)).continuous.comp (f := fun x : I × BoundedOrderedConf m i => slide x.1 x.2) ?_
      have h := @cr m i
      unfold slide shift dropW
      fun_prop
    · rintro ⟨i,q⟩
      refine Quotient.inductionOn q fun p => congrArg (Sigma.mk i)
        (congrArg (Quotient.mk (boundedPermSetoid m i)) ?_)
      change slide 0 p = pack (dropW p)
      apply Subtype.ext
      simp [slide,pack]
    · rintro ⟨i,q⟩
      refine Quotient.inductionOn q fun p => congrArg (Sigma.mk i)
        (congrArg (Quotient.mk (boundedPermSetoid m i)) ?_)
      change slide 1 p = p
      apply Subtype.ext
      simp [slide,shift,dropW]
  right_inv := by
    refine ⟨⟨⟨fun x => ⟨x.2.1,us m x.2.1 x.1 x.2.2⟩,?_⟩,?_,?_⟩⟩
    · refine sc (X := UnorderedConf (m+1)) fun i => qc (s := confPermSetoid (m+1) i) ?_
      apply continuous_sigmaMk.comp
      refine (isQuotientMap_quotient_mk' (s := confPermSetoid (m+1) i)).continuous.comp (f := fun x : I × OrderedConf (m+1) i => shift x.2 ((1-x.1.val)*radius x.2)) ?_
      have h := @cr m i
      exact Continuous.subtype_mk (continuous_pi fun a => continuous_pi fun j =>
        ((cp a j).comp continuous_snd).add ((continuous_const.sub continuous_fst.subtype_val).mul
          (h.comp continuous_snd))) _
    · rintro ⟨i,q⟩
      refine Quotient.inductionOn q fun p => congrArg (Sigma.mk i)
        (congrArg (Quotient.mk (confPermSetoid (m+1) i)) ?_)
      change shift p ((1-(0 : I).val)*radius p) = dropW (pack p)
      apply Subtype.ext
      simp [dropW,pack,shift]
    · rintro ⟨i,q⟩
      refine Quotient.inductionOn q fun p => congrArg (Sigma.mk i)
        (congrArg (Quotient.mk (confPermSetoid (m+1) i)) ?_)
      change shift p ((1-(1 : I).val)*radius p) = p
      apply Subtype.ext
      simp [shift]

def below (p : OrderedConf 1 k) (i : Fin k) := Finset.univ.filter fun j => p.val j 0 < p.val i 0

def rk (p : OrderedConf 1 k) (i : Fin k) : Fin k :=
  ⟨(below p i).card, by
    have h : below p i ⊂ Finset.univ :=
      ⟨Finset.subset_univ _,fun e => by simpa [below] using e (Finset.mem_univ i)⟩
    simpa using Finset.card_lt_card h⟩

theorem rlt (p : OrderedConf 1 k) {i j : Fin k} (h : p.val i 0 < p.val j 0) :
    rk p i < rk p j := by
  change (below p i).card < (below p j).card
  apply Finset.card_lt_card
  constructor
  · intro l hl
    simp [below] at hl ⊢
    exact hl.trans h
  · intro e
    have hi : i ∈ below p j := by simp [below,h]
    simpa [below] using e hi

theorem pointinj (p : OrderedConf 1 k) : Function.Injective (fun i => p.val i 0) := by
  intro i j h
  apply p.property
  funext l
  fin_cases l
  exact h

theorem rc (i : Fin k) : Continuous fun p : OrderedConf 1 k => ((rk p i).val : ℝ) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h : ∀ᶠ q : OrderedConf 1 k in 𝓝 p, ∀ j, q.val j 0 < q.val i 0 ↔ p.val j 0 < p.val i 0 := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j = i
    · subst j; simp
    have c (l : Fin k) : Continuous (fun q : OrderedConf 1 k => q.val l 0) := cp l 0
    rcases lt_or_gt_of_ne ((pointinj p).ne hj) with l|l
    · filter_upwards [(isOpen_lt (c j) (c i)).eventually_mem l] with q hq
      exact iff_of_true hq l
    · filter_upwards [(isOpen_lt (c i) (c j)).eventually_mem l] with q hq
      exact iff_of_false (not_lt.mpr (le_of_lt hq)) (not_lt.mpr l.le)
  apply (continuousAt_const (y := ((rk p i).val : ℝ))).congr
  filter_upwards [h] with q hq
  simp [rk,below,hq]

def pos (t : I) (p : OrderedConf 1 k) (i : Fin k) : ℝ :=
  (1-t.val)*(rk p i).val + t.val*p.val i 0

theorem plt (t : I) (p : OrderedConf 1 k) {i j : Fin k} (h : p.val i 0 < p.val j 0) :
    pos t p i < pos t p j := by
  have r : ((rk p i).val : ℝ) < (rk p j).val := by exact_mod_cast (rlt p h : (rk p i).val < _)
  unfold pos
  rcases lt_or_eq_of_le t.property.2 with l|l
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left r (sub_pos.mpr l))
      (mul_le_mul_of_nonneg_left h.le t.property.1)
  · simpa [l] using h

def line (t : I) (p : OrderedConf 1 k) : OrderedConf 1 k :=
  ⟨fun i _ => pos t p i, by
    intro i j e
    have d : pos t p i = pos t p j := congrFun e 0
    rcases lt_trichotomy (p.val i 0) (p.val j 0) with l|l|l
    · exact ((plt t p l).ne d).elim
    · exact pointinj p l
    · exact ((plt t p l).ne d.symm).elim⟩

theorem lc : Continuous fun x : I × OrderedConf 1 k => line x.1 x.2 := by
  unfold line pos
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun _ => ?_) _
  exact ((continuous_const.sub continuous_fst.subtype_val).mul ((rc i).comp continuous_snd)).add
    (continuous_fst.subtype_val.mul ((cp i 0).comp continuous_snd))

def std (k : ℕ) : OrderedConf 1 k :=
  ⟨fun i _ => i.val,by
    intro i j h
    have e : (i.val : ℝ) = j.val := congrFun h 0
    exact Fin.ext (by exact_mod_cast e)⟩

def lq (t : I) : C(UnorderedConf 1 k,UnorderedConf 1 k) :=
  qm (s := confPermSetoid 1 k) (r := confPermSetoid 1 k) (line t)
    (lc.comp (continuous_const.prodMk continuous_id)) (by
      rintro p q ⟨e,h⟩
      refine ⟨e,fun i => ?_⟩
      have r : rk p (e i) = rk q i := by
        apply Fin.ext
        change (below p (e i)).card = (below q i).card
        symm
        exact Finset.card_equiv e (by intro j; simp [below,h])
      simp [line,pos,h,r])

def oneD (k : ℕ) : ContinuousMap.HomotopyEquiv (UnorderedConf 1 k) PUnit where
  toFun := ContinuousMap.const _ PUnit.unit
  invFun := ContinuousMap.const _ (Quotient.mk (confPermSetoid 1 k) (std k))
  left_inv := by
    refine ⟨⟨⟨fun x => lq x.1 x.2,qc (s := confPermSetoid 1 k) (continuous_quot_mk.comp lc)⟩,?_,?_⟩⟩
    · intro q
      refine Quotient.inductionOn q fun p => Eq.symm (Quotient.sound ?_)
      have hi : Function.Injective (rk p) := by
        intro i j e
        apply (line 0 p).property
        simp [line,pos,e]
      exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi),
        fun i => by funext l; simp [std,line,pos]⟩
    · intro q
      refine Quotient.inductionOn q fun p => congrArg (Quotient.mk (confPermSetoid 1 k)) ?_
      change line 1 p = p
      apply Subtype.ext
      funext i l
      fin_cases l
      simp [line,pos]
  right_inv := by
    exact ContinuousMap.Homotopic.refl _

abbrev PairConf := OrderedConf 2 2
abbrev PairQ := UnorderedConf 2 2
def z (p : PairConf) (i : Fin 2) : ℂ := ⟨p.val i 0,p.val i 1⟩
def vec (w : ℂ) : Fin 2 → ℝ := ![w.re,w.im]
theorem vz (p : PairConf) (i : Fin 2) : vec (z p i) = p.val i := by
  funext j
  fin_cases j <;> rfl
def delta (p : PairConf) := z p 0 - z p 1
theorem dn (p : PairConf) : delta p ≠ 0 := by
  intro h
  have e := congrArg vec (sub_eq_zero.mp h : z p 0 = z p 1)
  rw [vz,vz] at e
  exact zero_ne_one (p.property e)

def unit (p : PairConf) : Circle :=
  ⟨delta p / (‖delta p‖ : ℂ),by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr (dn p))]⟩

theorem cz (i : Fin 2) : Continuous fun p => z p i :=
  Complex.equivRealProdCLM.symm.continuous.comp ((cp i 0).prodMk (cp i 1))

theorem cu : Continuous unit := by
  have cd : Continuous delta := (cz 0).sub (cz 1)
  exact Continuous.subtype_mk (cd.div (Complex.continuous_ofReal.comp cd.norm)
    (fun p => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (dn p)))) _

def pair (a b : ℂ) (h : a ≠ b) : PairConf :=
  ⟨![vec a,vec b], by
    have ne : vec a ≠ vec b := fun e => h (Complex.ext (congrFun e 0) (congrFun e 1))
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ne,Ne.symm ne]⟩

theorem cpair {a b : A → ℂ} (ha : Continuous a) (hb : Continuous b) (h : ∀ x, a x ≠ b x) :
    Continuous fun x => pair (a x) (b x) (h x) := by
  unfold pair
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  fin_cases i <;> fin_cases j
  · exact Complex.continuous_re.comp ha
  · exact Complex.continuous_im.comp ha
  · exact Complex.continuous_re.comp hb
  · exact Complex.continuous_im.comp hb

def mk2 := Quotient.mk (confPermSetoid 2 2)

theorem swap2 (a b : ℂ) (h : a ≠ b) :
    mk2 (pair a b h) = mk2 (pair b a h.symm) := by
  refine Quotient.sound ⟨Equiv.swap 0 1, fun i => ?_⟩
  fin_cases i <;> rfl


theorem cases2 (p q : PairConf) (h : (confPermSetoid 2 2).r p q) :
    p = q ∨ (z p 0 = z q 1 ∧ z p 1 = z q 0 ∧ (unit p : ℂ) = -(unit q : ℂ)) := by
  obtain ⟨e,h⟩ := h
  have ne := e.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  have a := h 0
  have b := h 1
  have two (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases two (e 0) with h0|h0 <;> rcases two (e 1) with h1|h1 <;> rw [h0] at a ne <;> rw [h1] at b ne
  · exact (ne rfl).elim
  · left
    apply Subtype.ext
    funext i
    fin_cases i
    · exact a
    · exact b
  · right
    have l : z p 0 = z q 1 := by change p.val 0 = q.val 1 at b; simp [z,b]
    have r : z p 1 = z q 0 := by change p.val 1 = q.val 0 at a; simp [z,a]
    have d : delta p = -delta q := by unfold delta; rw [l,r,neg_sub]
    exact ⟨l,r,by simp [unit,d,neg_div]⟩
  · exact (ne rfl).elim

def angle : C(PairQ,Circle) :=
  ⟨Quotient.lift (fun p => unit p ^ 2) (by
    intro p q h
    rcases cases2 p q h with rfl|⟨_,_,u⟩
    · rfl
    · apply Subtype.ext
      simp [u]), (cu.pow 2).quotient_lift _⟩

theorem antip (w : Circle) : (w : ℂ) ≠ -(w : ℂ) := by
  intro h
  apply Circle.coe_ne_zero w
  linear_combination h / 2

def diam : C(Circle,PairQ) :=
  ⟨fun w => mk2 (pair w (-w.val) (antip w)),
    (isQuotientMap_quotient_mk' (s := confPermSetoid 2 2)).continuous.comp
      (cpair continuous_subtype_val continuous_subtype_val.neg antip)⟩

def square : C(Circle,Circle) := ⟨fun w => w^2,continuous_id.pow 2⟩

theorem sqQ : IsQuotientMap square := by
  refine square.continuous.isClosedMap.isQuotientMap square.continuous ?_
  intro w
  obtain ⟨x,rfl⟩ := Circle.exp_surjective w
  refine ⟨Circle.exp (x/2),?_⟩
  change Circle.exp (x/2) ^ 2 = Circle.exp x
  rw [← Circle.exp_nsmul, two_nsmul,add_halves]

theorem factors : Function.FactorsThrough diam square := by
  intro v w h
  have e : (v : ℂ)^2 = (w : ℂ)^2 := by
    rw [← Circle.coe_pow,← Circle.coe_pow]
    exact congrArg (fun x : Circle => (x : ℂ)) h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with l|l
  · rw [Circle.ext l]
  · have a : v = -w := Circle.ext (by rw [Circle.coe_neg,l])
    subst v
    change mk2 (pair _ _ (antip (-w))) = mk2 (pair _ _ (antip w))
    rw [swap2]
    simp

def back : C(Circle,PairQ) := sqQ.lift diam factors

theorem back_sq (w : Circle) : back (w^2) = diam w :=
  DFunLike.congr_fun (sqQ.lift_comp diam factors) w

theorem ud (w : Circle) : unit (pair _ _ (antip w)) = w := by
  have d : delta (pair _ _ (antip w)) = 2 * (w : ℂ) := by
    change (w : ℂ) - -(w : ℂ) = _
    ring
  apply Circle.ext
  change delta _ / (‖delta (pair _ _ (antip w))‖ : ℂ) = _
  rw [d,norm_mul,Circle.norm_coe,mul_one]
  norm_num


def start (t : I) (p : PairConf) : ℂ :=
  (1-(t.val : ℂ))*(unit p : ℂ) + (t.val : ℂ)*z p 0
def stop (t : I) (p : PairConf) : ℂ :=
  (1-(t.val : ℂ))*(-(unit p : ℂ)) + (t.val : ℂ)*z p 1

theorem distinct (t : I) (p : PairConf) : start t p ≠ stop t p := by
  have hr := norm_pos_iff.mpr (dn p)
  have he : delta p = (‖delta p‖ : ℂ)*(unit p : ℂ) := by
    change delta p = _ * (delta p / (‖delta p‖ : ℂ))
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')).symm
  have h : 0 < (1-t.val)*2 + t.val*‖delta p‖ := by
    rcases lt_or_eq_of_le t.property.2 with l|l
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr l) (by norm_num))
        (mul_nonneg t.property.1 hr.le)
    · simpa [l] using hr
  apply sub_ne_zero.mp
  rw [show start t p - stop t p =
      (((1-t.val)*2 + t.val*‖delta p‖ : ℝ) : ℂ)*(unit p : ℂ) by
    unfold start stop
    push_cast
    unfold delta at he ⊢
    linear_combination (t.val : ℂ)*he]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') (Circle.coe_ne_zero _)

def deform (t : I) (p : PairConf) := pair _ _ (distinct t p)

theorem cdef : Continuous fun x : I × PairConf => deform x.1 x.2 := by
  have ct := Complex.continuous_ofReal.comp
    (continuous_fst.subtype_val : Continuous fun x : I × PairConf => x.1.val)
  have cw := (continuous_subtype_val.comp cu).comp (continuous_snd :
    Continuous (@Prod.snd I PairConf))
  exact cpair (((continuous_const.sub ct).mul cw).add (ct.mul ((cz 0).comp continuous_snd)))
    (((continuous_const.sub ct).mul cw.neg).add (ct.mul ((cz 1).comp continuous_snd)))
    (fun x => distinct x.1 x.2)

def dq (t : I) : PairQ → PairQ :=
  Quotient.lift (fun p => mk2 (deform t p)) (by
    intro p q e
    rcases cases2 p q e with rfl|⟨a,b,c⟩
    · rfl
    · unfold deform
      rw [swap2]
      simp [start,stop,a,b,c]
      rfl)

theorem abv (v : Circle) : angle (back (v^2)) = v^2 := by
  rw [back_sq]
  exact congrArg (fun u : Circle => u^2) (ud v)

theorem ab : angle.comp back = ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro w
  obtain ⟨v,rfl⟩ := sqQ.surjective w
  exact abv v

def plane : ContinuousMap.HomotopyEquiv PairQ Circle where
  toFun := angle
  invFun := back
  left_inv := by
    refine ⟨⟨⟨fun x => dq x.1 x.2,qc (s := confPermSetoid 2 2)
      ((isQuotientMap_quotient_mk' (s := confPermSetoid 2 2)).continuous.comp cdef)⟩,?_,?_⟩⟩
    · intro q
      refine Quotient.inductionOn q fun p => ?_
      change mk2 (deform 0 p) = back (unit p ^ 2)
      rw [back_sq]
      change mk2 (deform 0 p) = mk2 (pair _ _ (antip (unit p)))
      simp [deform,start,stop]
    · intro q
      refine Quotient.inductionOn q fun p => congrArg mk2 ?_
      change deform 1 p = p
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [deform,pair,start,stop,vz]
  right_inv := by
    rw [ab]

end
end OMA.Aux_mo_486037

open OMA.Aux_mo_486037

theorem OMA.solution : type_of% @OMA.S_mo_486037.main := by
  refine ⟨fun m => ?_, ⟨fun n => ⟨sh (lh n)⟩,fun m => ⟨sh (bh m),rfl,?_⟩⟩,
    fun k => ⟨oneD k⟩,⟨plane⟩⟩
  · obtain ⟨a,b,c⟩ := laws m
    exact ⟨a,b,c,⟨seg m⟩⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩
    exact Quotient.inductionOn₂ p q fun _ _ => rfl
