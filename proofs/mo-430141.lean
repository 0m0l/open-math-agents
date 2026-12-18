import OMAStatements.S_mo_430141

namespace OMA.S_mo_430141
open FirstOrder
universe u
variable {M : Type u} {S : M → Prop} {R : M → M → Prop} {α : Type} {n : ℕ} {b : Bool}

abbrev BF (b : Bool) (α : Type) (n : ℕ) := (classLanguage b).BoundedFormula α n

def ev (S : M → Prop) (R : M → M → Prop) (f : BF b α n) (v : α → M) (w : Fin n → M) : Prop :=
  letI := classStructure b S R
  f.Realize v w

def mF (x y : α ⊕ Fin n) : BF b α n := .rel (l := 2) () ![.var x, .var y]

def sF (x : α ⊕ Fin n) : BF true α n := .rel (l := 1) () ![.var x]

def up (x : α ⊕ Fin n) : α ⊕ Fin (n+1) := Sum.map id Fin.castSucc x

def topV : α ⊕ Fin (n+1) := .inr (Fin.last n)

def subF (x y : α ⊕ Fin n) : BF b α n := .all ((mF topV (up x)).imp (mF topV (up y)))

def eF (x y : α ⊕ Fin n) : BF b α n := .all ((mF topV (up x)).iff (mF topV (up y)))

def satF (x : α ⊕ Fin n) : BF b α n := .all (.all ((eF (up topV) topV).imp
  ((mF (up topV) (up (up x))).imp (mF topV (up (up x))))))

def trF (x : α ⊕ Fin n) : BF b α n := .all (.all ((mF topV (up topV)).imp
  ((mF (up topV) (up (up x))).imp (mF topV (up (up x))))))

-- Domain objects and their descendants are closed under substitution of coextensional elements.
def gF (x : α ⊕ Fin n) : BF b α n := satF x ⊓
  (subF (up x) topV ⊓ (trF topV ⊓ .all ((mF topV (up topV)).imp (satF topV)))).ex

def same (R : M → M → Prop) (x y : M) := ∀ z, R z x ↔ R z y

def sat (R : M → M → Prop) (x : M) := ∀ y z, same R y z → R y x → R z x

def good (R : M → M → Prop) (x : M) := sat R x ∧ ∃ t,
  (∀ z, R z x → R z t) ∧ (∀ y z, R z y → R y t → R z t) ∧ (∀ z, R z t → sat R z)

@[local simp] theorem realEv (f : BF b α 0) (v : α → M) :
    realizes b S R f v ↔ ev S R f v default := Iff.rfl

@[local simp] theorem evM (x y : α ⊕ Fin n) {v : α → M} {w : Fin n → M} :
    ev S R (mF (b := b) x y) v w ↔ R (Sum.elim v w x) (Sum.elim v w y) := Iff.rfl

@[local simp] theorem evS (x : α ⊕ Fin n) {v : α → M} {w : Fin n → M} :
    ev S R (sF x) v w ↔ S (Sum.elim v w x) := Iff.rfl

@[local simp] theorem evUp (x : α ⊕ Fin n) (v : α → M) (w : Fin n → M) (z : M) :
    Sum.elim v (Fin.snoc w z) (up x) = Sum.elim v w x := by
  cases x <;> simp [up]

@[local simp] theorem evTop (v : α → M) (w : Fin n → M) (z : M) :
    Sum.elim v (Fin.snoc w z) (topV : α ⊕ Fin (n+1)) = z := by simp [topV]

@[local simp] theorem evAnd (f g : BF b α n) (v : α → M) (w : Fin n → M) :
    ev S R (f ⊓ g) v w ↔ ev S R f v w ∧ ev S R g v w := by
  letI := classStructure b S R
  exact Language.BoundedFormula.realize_inf

@[local simp] theorem evImp (f g : BF b α n) (v : α → M) (w : Fin n → M) :
    ev S R (f.imp g) v w ↔ (ev S R f v w → ev S R g v w) := Iff.rfl

@[local simp] theorem evIff (f g : BF b α n) (v : α → M) (w : Fin n → M) :
    ev S R (f.iff g) v w ↔ (ev S R f v w ↔ ev S R g v w) := by
  letI := classStructure b S R
  exact Language.BoundedFormula.realize_iff

@[local simp] theorem evAll (f : BF b α (n+1)) (v : α → M) (w : Fin n → M) :
    ev S R f.all v w ↔ ∀ z, ev S R f v (Fin.snoc w z) := Iff.rfl

@[local simp] theorem evEx (f : BF b α (n+1)) (v : α → M) (w : Fin n → M) :
    ev S R f.ex v w ↔ ∃ z, ev S R f v (Fin.snoc w z) := by
  letI := classStructure b S R
  exact Language.BoundedFormula.realize_ex

@[local simp] theorem evE (x y : α ⊕ Fin n) (v : α → M) (w : Fin n → M) :
    ev S R (eF (b := b) x y) v w ↔ same R (Sum.elim v w x) (Sum.elim v w y) := by
  simp [eF, same]

@[local simp] theorem evG (x : α ⊕ Fin n) (v : α → M) (w : Fin n → M) :
    ev S R (gF (b := b) x) v w ↔ good R (Sum.elim v w x) := by
  simp [gF, trF, satF, subF, good, sat]

def termVar : (classLanguage b).Term α → α
  | .var x => x
  | .func f _ => Empty.elim f

def transF : {n : ℕ} → BF b α n → BF b α n
  | _, .falsum => .falsum
  | _, .equal t s => eF (termVar t) (termVar s)
  | _, .rel r ts => .rel r ts
  | _, .imp f g => .imp (transF f) (transF g)
  | _, .all f => .all ((gF topV).imp (transF f))

theorem good_mem {x y : M} (hy : good R y) (hxy : R x y) : good R x := by
  obtain ⟨_, t, hinc, ht, hs⟩ := hy
  exact ⟨hs x (hinc x hxy), t, fun z hz => ht x z hz (hinc x hxy), ht, hs⟩

theorem good_same {x y : M} (h : same R x y) (hx : good R x) : good R y := by
  obtain ⟨hs, t, hi, ht, hst⟩ := hx
  exact ⟨fun a c hac hay => (h c).mp (hs a c hac ((h a).mpr hay)),
    t, fun z hz => hi z ((h z).mpr hz), ht, hst⟩

abbrev G (R : M → M → Prop) := {x : M // good R x}

def eqG (R : M → M → Prop) : Setoid (G R) where
  r x y := same R x.val y.val
  iseqv := ⟨fun _ _ => Iff.rfl, fun h z => (h z).symm, fun h i z => (h z).trans (i z)⟩

abbrev Q (R : M → M → Prop) := Quotient (eqG R)

def qG (x : G R) : Q R := Quotient.mk (eqG R) x

theorem qGs : Function.Surjective (qG (R := R)) := Quotient.mk_surjective

@[local simp] theorem qGe (x y : G R) : qG x = qG y ↔ same R x.val y.val := Quotient.eq

def qR (R : M → M → Prop) : Q R → Q R → Prop :=
  fun a c => Quotient.liftOn₂ a c (fun (x y : G R) => R x.val y.val) (by
    intro x y x' y' hx hy
    apply propext
    change same R x.val x'.val at hx
    change same R y.val y'.val at hy
    exact ⟨fun h => (hy _).mp (y.property.1 _ _ hx h),
      fun h => y.property.1 _ _ (fun z => (hx z).symm) ((hy _).mpr h)⟩)

def qS (S : M → Prop) (R : M → M → Prop) (h : AckermannModel false S R) : Q R → Prop :=
  fun a => Quotient.liftOn a (fun x : G R => S x.val) (by
    intro x y hxy
    change same R x.val y.val at hxy
    apply propext
    exact ⟨fun hx => h.2.2.1 _ _ hx (.inr fun z hz => (hxy z).mpr hz),
      fun hy => h.2.2.1 _ _ hy (.inr fun z hz => (hxy z).mp hz)⟩)

@[local simp] theorem qR_mk (x y : G R) : qR R (qG x) (qG y) ↔ R x.val y.val := Iff.rfl
@[local simp] theorem qS_mk (h : AckermannModel false S R) (x : G R) :
    qS S R h (qG x) ↔ S x.val := Iff.rfl

@[local simp] theorem evVar (t : (classLanguage b).Term α) (v : α → M) :
    @Language.Term.realize _ _ (classStructure b S R) _ v t = v (termVar t) := by
  cases t with
  | var => rfl
  | func f _ => exact Empty.elim f

@[local simp] theorem sumMapEv {N : Type*} (f : M → N) (v : α → M) (w : Fin n → M)
    (x : α ⊕ Fin n) : Sum.elim (f ∘ v) (f ∘ w) x = f (Sum.elim v w x) := by
  cases x <;> rfl

@[local simp] theorem compSnoc {N : Type*} (f : M → N) (w : Fin n → M) (x : M) :
    f ∘ Fin.snoc w x = Fin.snoc (f ∘ w) (f x) := by
  funext i
  induction i using Fin.lastCases <;> simp

theorem trans_ok (h : AckermannModel false S R) (f : BF b α n)
    (v : α → G R) (w : Fin n → G R) :
    ev S R (transF f) (Subtype.val ∘ v) (Subtype.val ∘ w) ↔
      ev (qS S R h) (qR R) f (qG ∘ v) (qG ∘ w) := by
  induction f with
  | falsum => rfl
  | equal t s =>
    simp only [transF, evE, sumMapEv]
    change _ ↔ _ = _
    simp
  | @rel n l r ts =>
    cases l with
    | zero => exact Empty.elim r
    | succ l =>
      cases l with
      | zero =>
        cases b with
        | false => exact Empty.elim r
        | true =>
          simp only [transF, ev, Language.BoundedFormula.Realize]
          change S _ ↔ qS S R h _
          simp
      | succ l =>
        cases l with
        | zero =>
          simp only [transF, ev, Language.BoundedFormula.Realize]
          change R _ _ ↔ qR R _ _
          simp
        | succ l => exact Empty.elim r
  | imp f g ihf ihg => simp [transF, ihf, ihg]
  | all f ih =>
    simp only [transF, evAll, evImp, evG, evTop]
    constructor
    · intro hh z
      obtain ⟨z, rfl⟩ := qGs z
      have hh' := hh z.val z.property
      rw [← compSnoc Subtype.val] at hh'
      rw [← compSnoc qG]
      exact (ih (Fin.snoc w z)).mp hh'
    · intro hh z hz
      simpa only [compSnoc] using
        (ih (Fin.snoc w ⟨z, hz⟩)).mpr (by simpa only [compSnoc] using hh (qG ⟨z, hz⟩))

theorem collect (h : AckermannModel false S R) (f : BF b (Option (Fin n)) 0)
    (a : Fin n → M) (ha : b = false → ∀ i, S (a i))
    (hs : ∀ x, realizes b S R f (schemeAssignment a x) → S x) :
    ∃ c, (b = false → S c) ∧ ∀ x, R x c ↔ realizes b S R f (schemeAssignment a x) := by
  cases b with
  | false =>
    obtain ⟨c, hc, hm⟩ := h.2.2.2.2 n f a (ha rfl) hs
    exact ⟨c, fun _ => hc, hm⟩
  | true =>
    obtain ⟨c, hm⟩ := h.2.2.2.1 n f a hs
    exact ⟨c, fun h' => Bool.noConfusion h', hm⟩

theorem goodSetClass (h : AckermannModel false S R) :
    ∃ t, ∀ x, R x t ↔ S x ∧ good R x := by
  let f : BF true (Option (Fin 0)) 0 := sF (.inl none) ⊓ gF (.inl none)
  have hm (x : M) : realizes true S R f (schemeAssignment Fin.elim0 x) ↔
      S x ∧ good R x := by simp [f, schemeAssignment]
  obtain ⟨t, ht⟩ := h.2.2.2.1 0 f Fin.elim0 (fun x hx => ((hm x).mp hx).1)
  exact ⟨t, fun x => (ht x).trans (hm x)⟩

-- The class of all good sets provides a single transitive bound after comprehension.
theorem goodFrom (h : AckermannModel false S R) {c : M}
    (hc : sat R c) (hm : ∀ x, R x c → S x ∧ good R x) : good R c := by
  obtain ⟨t, ht⟩ := goodSetClass h
  refine ⟨hc, t, fun z hz => (ht z).mpr (hm z hz), ?_, ?_⟩
  · intro y z hz hy
    obtain ⟨hys, hyg⟩ := (ht y).mp hy
    exact (ht z).mpr ⟨h.2.2.1 z y hys (.inl hz), good_mem hyg hz⟩
  · exact fun z hz => ((ht z).mp hz).2.1

@[local simp] theorem assignComp {A B : Type*} (g : A → B) (a : Fin n → A) (x : A) :
    g ∘ schemeAssignment a x = schemeAssignment (g ∘ a) (g x) := by
  funext i
  cases i <;> rfl

theorem compFin0 {A B : Type*} (g : A → B) :
    g ∘ (Fin.elim0 : Fin 0 → A) = (default : Fin 0 → B) := Subsingleton.elim _ _

theorem lifted_iff (h : AckermannModel false S R) (f : BF b (Option (Fin n)) 0)
    (a : Fin n → G R) (x : M) :
    realizes b S R (gF (.inl none) ⊓ transF f) (schemeAssignment (Subtype.val ∘ a) x) ↔
      ∃ hx : good R x, realizes b (qS S R h) (qR R) f
        (schemeAssignment (qG ∘ a) (qG ⟨x, hx⟩)) := by
  simp only [realEv, evAnd, evG, Sum.elim_inl, schemeAssignment]
  have hh (hx : good R x) := trans_ok h f (schemeAssignment a (⟨x, hx⟩ : G R)) Fin.elim0
  simp only [assignComp, compFin0] at hh
  exact ⟨fun ⟨hg, hf⟩ => ⟨hg, (hh hg).mp hf⟩, fun ⟨hg, hf⟩ => ⟨hg, (hh hg).mpr hf⟩⟩

theorem lifted_collect (h : AckermannModel false S R) (f : BF b (Option (Fin n)) 0)
    (a : Fin n → G R) (ha : b = false → ∀ i, qS S R h (qG (a i)))
    (hb : ∀ z, realizes b (qS S R h) (qR R) f (schemeAssignment (qG ∘ a) z) → qS S R h z) :
    ∃ c : G R, (b = false → qS S R h (qG c)) ∧
      ∀ z, qR R z (qG c) ↔ realizes b (qS S R h) (qR R) f (schemeAssignment (qG ∘ a) z) := by
  let f' : BF b (Option (Fin n)) 0 := gF (.inl none) ⊓ transF f
  have bound (x : M) (hx : realizes b S R f' (schemeAssignment (Subtype.val ∘ a) x)) : S x := by
    obtain ⟨hg, hf⟩ := (lifted_iff h f a x).mp hx
    exact (qS_mk h ⟨x, hg⟩).mp (hb _ hf)
  obtain ⟨c, hsc, hc⟩ := collect h f' (Subtype.val ∘ a)
    (fun hb i => (qS_mk h (a i)).mp (ha hb i)) bound
  have hh (x : M) := (hc x).trans (lifted_iff h f a x)
  have hg : good R c := by
    apply goodFrom h
    · intro x y he hx
      obtain ⟨hg, hf⟩ := (hh x).mp hx
      refine (hh y).mpr ⟨good_same he hg, ?_⟩
      rwa [← (qGe ⟨x, hg⟩ ⟨y, good_same he hg⟩).mpr he]
    · intro x hx
      exact ⟨bound x ((hc x).mp hx), ((hh x).mp hx).choose⟩
  refine ⟨⟨c, hg⟩, hsc, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := qGs z
  rw [qR_mk, hh]
  exact ⟨fun ⟨_, hf⟩ => hf, fun hf => ⟨x.property, hf⟩⟩

theorem quotientModel (h : AckermannModel false S R) : AckermannModel true (qS S R h) (qR R) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, _, _⟩ := lifted_collect h (.falsum : BF true (Option (Fin 0)) 0)
      Fin.elim0 (fun _ i => Fin.elim0 i) (fun _ hf => False.elim hf)
    exact ⟨qG c⟩
  · intro _ x y hc
    obtain ⟨x, rfl⟩ := qGs x
    obtain ⟨y, rfl⟩ := qGs y
    apply (qGe x y).mpr
    intro z
    constructor
    · intro hz
      exact (hc (qG ⟨z, good_mem x.property hz⟩)).mp hz
    · intro hz
      exact (hc (qG ⟨z, good_mem y.property hz⟩)).mpr hz
  · intro x y hy hxy
    obtain ⟨x, rfl⟩ := qGs x
    obtain ⟨y, rfl⟩ := qGs y
    apply (qS_mk h x).mpr
    apply h.2.2.1 _ _ ((qS_mk h y).mp hy)
    rcases hxy with hxy | hxy
    · exact .inl hxy
    · exact .inr fun z hz => hxy (qG ⟨z, good_mem x.property hz⟩) hz
  · intro n f a hb
    let ar : Fin n → G R := fun i => Classical.choose (qGs (a i))
    have har : qG ∘ ar = a := funext fun i => Classical.choose_spec (qGs (a i))
    obtain ⟨c, _, hc⟩ := lifted_collect h f ar (fun hf => Bool.noConfusion hf) (by simpa only [har] using hb)
    exact ⟨qG c, by simpa only [har] using hc⟩
  · intro n f a ha hb
    let ar : Fin n → G R := fun i => Classical.choose (qGs (a i))
    have har : qG ∘ ar = a := funext fun i => Classical.choose_spec (qGs (a i))
    obtain ⟨c, hs, hc⟩ := lifted_collect h f ar (fun _ i => by
      change qS S R h ((qG ∘ ar) i)
      rw [har]
      exact ha i) (by simpa only [har] using hb)
    exact ⟨qG c, hs rfl, by simpa only [har] using hc⟩

end OMA.S_mo_430141

open OMA.S_mo_430141 in
theorem OMA.solution : type_of% @OMA.S_mo_430141.main := by
  refine ⟨1, gF (.inl 0), sF (.inl 0), eF (.inl (.inl 0)) (.inl (.inr 0)),
    mF (.inl (.inl 0)) (.inl (.inr 0)), Nat.zero_lt_one, ?_⟩
  intro M S R h
  dsimp only
  let lift (a : {a : Fin 1 → M // realizes true S R (gF (.inl 0)) a}) : G R :=
    ⟨a.val 0, by simpa [realEv, evG] using a.property⟩
  refine ⟨Q R, qS S R h, qR R, qG ∘ lift, ?_, ?_, ?_, ?_, quotientModel h⟩
  · intro z
    obtain ⟨x, rfl⟩ := qGs z
    exact ⟨⟨fun _ => x.val, by simpa [realEv, evG] using x.property⟩, rfl⟩
  · intro a c
    simp [lift, realEv, evE, qGe]
  · intro a c
    simp [lift, realEv, evM, qR_mk]
  · intro a
    simp [lift, realEv, evS, qS_mk]
