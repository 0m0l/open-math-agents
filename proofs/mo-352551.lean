import OMAStatements.S_mo_352551
import Mathlib

-- Problem: mo-352551
-- Upstream: https://mathoverflow.net/questions/352551
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P352551
open OMA.S_mo_352551

def grp (G : GroupData) : Group G.carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

theorem conj_eq (G : GroupData) (x l g : G.carrier) (hg : G.mul (G.mul l g) (G.inv l) = g) :
    G.mul (G.mul x g) (G.inv x) = G.mul (G.mul (G.mul x l) g) (G.inv (G.mul x l)) := by
  letI := grp G
  change l * g * l⁻¹ = g at hg
  change x * g * x⁻¹ = (x * l) * g * (x * l)⁻¹
  conv_lhs => rw [← hg]
  group

theorem sq_conj (G : GroupData) (l : G.carrier) :
    G.mul (G.mul l (G.mul l l)) (G.inv l) = G.mul l l := by
  letI := grp G
  change l * (l * l) * l⁻¹ = l * l
  group

theorem sq_conj' (G : GroupData) (l : G.carrier) :
    G.mul (G.mul l (G.inv (G.mul l l))) (G.inv l) = G.inv (G.mul l l) := by
  letI := grp G
  change l * (l * l)⁻¹ * l⁻¹ = (l * l)⁻¹
  group

theorem nc_inv (G : GroupData) (g a : G.carrier) (h : InNormalClosure G g a) :
    InNormalClosure G g (G.inv a) := by
  letI := grp G
  induction h with
  | one =>
    have : G.inv G.one = G.one := inv_one (G := G.carrier)
    rw [this]; exact .one
  | conj_pos x =>
    have : G.inv (G.mul (G.mul x g) (G.inv x)) = G.mul (G.mul x (G.inv g)) (G.inv x) := by
      change (x * g * x⁻¹)⁻¹ = x * g⁻¹ * x⁻¹
      group
    rw [this]; exact .conj_neg x
  | conj_neg x =>
    have : G.inv (G.mul (G.mul x (G.inv g)) (G.inv x)) = G.mul (G.mul x g) (G.inv x) := by
      change (x * g⁻¹ * x⁻¹)⁻¹ = x * g * x⁻¹
      group
    rw [this]; exact .conj_pos x
  | @mul a b _ _ ha hb =>
    have : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := mul_inv_rev (G := G.carrier) a b
    rw [this]; exact .mul hb ha

theorem rel_equiv (G : GroupData) (g : G.carrier) : Equivalence (NormQuotRel G g) where
  refl a := by
    unfold NormQuotRel
    rw [G.inv_mul]; exact .one
  symm {a b} h := by
    letI := grp G
    have : G.mul (G.inv a) b = G.inv (G.mul (G.inv b) a) := by
      change a⁻¹ * b = (b⁻¹ * a)⁻¹
      group
    unfold NormQuotRel
    rw [this]; exact nc_inv G g _ h
  trans {a b c} h1 h2 := by
    letI := grp G
    have : G.mul (G.inv c) a = G.mul (G.mul (G.inv c) b) (G.mul (G.inv b) a) := by
      change c⁻¹ * a = (c⁻¹ * b) * (b⁻¹ * a)
      group
    unfold NormQuotRel
    rw [this]; exact .mul h2 h1

theorem quot_rel (G : GroupData) (g a b : G.carrier)
    (h : Quot.mk (NormQuotRel G g) a = Quot.mk (NormQuotRel G g) b) : NormQuotRel G g a b :=
  (rel_equiv G g).eqvGen_iff.1 (Quot.eqvGen_exact h)

theorem down (G : GroupData) (w1 : OrientHom G) (l2 : (kerSubgroup G w1).carrier)
    (h : (kerSubgroup G w1).carrier) (hh : InNormalClosure (kerSubgroup G w1) l2 h) :
    InNormalClosure G l2.1 h.1 := by
  induction hh with
  | one => exact .one
  | conj_pos x => exact .conj_pos x.1
  | conj_neg x => exact .conj_neg x.1
  | mul _ _ ha hb => exact .mul ha hb

theorem up (G : GroupData) (w1 : OrientHom G) (l : G.carrier) (hl : w1.toFun l = true)
    (h2 : w1.toFun (G.mul l l) = false) (g : G.carrier) (hg : InNormalClosure G (G.mul l l) g) :
    ∃ h : w1.toFun g = false, InNormalClosure (kerSubgroup G w1) ⟨G.mul l l, h2⟩ ⟨g, h⟩ := by
  induction hg with
  | one => exact ⟨w1.map_one, .one⟩
  | conj_pos x =>
    cases hx : w1.toFun x with
    | false =>
      have := InNormalClosure.conj_pos (G := kerSubgroup G w1) (g := ⟨G.mul l l, h2⟩) ⟨x, hx⟩
      exact ⟨_, this⟩
    | true =>
      rw [conj_eq G x l _ (sq_conj G l)]
      have hx' : w1.toFun (G.mul x l) = false := by rw [w1.map_mul, hx, hl]; rfl
      have := InNormalClosure.conj_pos (G := kerSubgroup G w1) (g := ⟨G.mul l l, h2⟩) ⟨_, hx'⟩
      exact ⟨_, this⟩
  | conj_neg x =>
    cases hx : w1.toFun x with
    | false =>
      have := InNormalClosure.conj_neg (G := kerSubgroup G w1) (g := ⟨G.mul l l, h2⟩) ⟨x, hx⟩
      exact ⟨_, this⟩
    | true =>
      rw [conj_eq G x l _ (sq_conj' G l)]
      have hx' : w1.toFun (G.mul x l) = false := by rw [w1.map_mul, hx, hl]; rfl
      have := InNormalClosure.conj_neg (G := kerSubgroup G w1) (g := ⟨G.mul l l, h2⟩) ⟨_, hx'⟩
      exact ⟨_, this⟩
  | mul _ _ ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    exact ⟨_, InNormalClosure.mul hp hq⟩

theorem w1_rel (G : GroupData) (w1 : OrientHom G) (l : G.carrier) (hl : w1.toFun l = true)
    (h2 : w1.toFun (G.mul l l) = false) (a b : G.carrier)
    (h : NormQuotRel G (G.mul l l) a b) : w1.toFun a = w1.toFun b := by
  obtain ⟨p, -⟩ := up G w1 l hl h2 _ h
  have q := w1.map_mul (G.inv b) b
  rw [G.inv_mul, w1.map_one] at q
  rw [w1.map_mul] at p
  revert p q
  cases w1.toFun a <;> cases w1.toFun b <;> cases w1.toFun (G.inv b) <;> simp

theorem partA (G : GroupData) (w1 : OrientHom G) (l : G.carrier) (hl : w1.toFun l = true)
    (h2 : w1.toFun (G.mul l l) = false) :
    (∀ h : (kerSubgroup G w1).carrier,
      InNormalClosure (kerSubgroup G w1) ⟨G.mul l l, h2⟩ h ↔ InNormalClosure G (G.mul l l) h.1) ∧
      ∃ (w1Bar : NormQuot G (G.mul l l) → Bool)
        (toKer : NormQuot (kerSubgroup G w1) ⟨G.mul l l, h2⟩ →
          { q : NormQuot G (G.mul l l) // w1Bar q = false }),
        (∀ g : G.carrier, w1Bar (Quot.mk (NormQuotRel G (G.mul l l)) g) = w1.toFun g) ∧
        Function.Injective toKer ∧ Function.Surjective toKer := by
  have key : ∀ h : (kerSubgroup G w1).carrier,
      InNormalClosure (kerSubgroup G w1) ⟨G.mul l l, h2⟩ h ↔
        InNormalClosure G (G.mul l l) h.1 := fun h =>
    ⟨down G w1 _ h, fun hh => (up G w1 l hl h2 _ hh).2⟩
  refine ⟨key, Quot.lift w1.toFun (w1_rel G w1 l hl h2),
    Quot.lift (fun h => ⟨Quot.mk _ h.1, h.2⟩) ?_, fun g => rfl, ?_, ?_⟩
  · intro a b hab
    exact Subtype.ext (Quot.sound ((key _).1 hab))
  · intro x y
    induction x using Quot.ind with | _ a
    induction y using Quot.ind with | _ b
    intro hab
    have h1 := quot_rel G _ _ _ (congrArg Subtype.val hab)
    exact Quot.sound ((key (((kerSubgroup G w1).mul ((kerSubgroup G w1).inv b) a))).2 h1)
  · rintro ⟨q, hq⟩
    induction q using Quot.ind with | _ a
    exact ⟨Quot.mk _ ⟨a, hq⟩, rfl⟩

/-! words in one-vertex complexes -/
section E
variable (X : Oriented2Complex) (v0 : Fin X.numVerts)
  (h : ∀ w, IsPath X.src X.tgt v0 v0 w)

def mk (w : List (EdgeStep X.numEdges)) : Pi1 X v0 := Quot.mk (LoopStep X v0) ⟨w, h w⟩

def E (u v : List (EdgeStep X.numEdges)) : Prop :=
  ∀ p s, mk X v0 h (p ++ (u ++ s)) = mk X v0 h (p ++ (v ++ s))

variable {X v0 h}
theorem E.refl (u) : E X v0 h u u := fun _ _ => rfl
theorem E.symm {u v} (a : E X v0 h u v) : E X v0 h v u := fun p s => (a p s).symm
theorem E.trans {u v w} (a : E X v0 h u v) (b : E X v0 h v w) : E X v0 h u w :=
  fun p s => (a p s).trans (b p s)
theorem E.app {u u' v v'} (a : E X v0 h u u') (b : E X v0 h v v') :
    E X v0 h (u ++ v) (u' ++ v') := fun p s => by
  have h1 := b (p ++ u) s
  have h2 := a p (v' ++ s)
  simp only [List.append_assoc] at *
  exact h1.trans h2
theorem E.cancel (e b) : E X v0 h [(e, b), (e, !b)] [] := fun p s =>
  Quot.sound (LoopStep.cancel p s e b (h _) (h _))
theorem E.face (f) : E X v0 h (X.faceBdry f) [] := fun p s => by
  have : mk X v0 h (p ++ X.faceBdry f ++ s) = mk X v0 h (p ++ s) :=
    Quot.sound (LoopStep.face p s f (h _) (h _))
  rw [List.append_assoc] at this
  exact this
theorem E.inv {e b} (a : E X v0 h [(e, b)] []) : E X v0 h [(e, !b)] [] :=
  (E.app a.symm (E.refl [(e, !b)])).trans (E.cancel e b)

theorem sc (a : ∀ e, E X v0 h [(e, true)] []) : IsSimplyConnected X v0 := by
  have all : ∀ w, E X v0 h w [] := by
    intro w
    induction w with
    | nil => exact E.refl _
    | cons s w ih =>
      obtain ⟨e, b⟩ := s
      have : E X v0 h [(e, b)] [] := by
        cases b
        · exact (a e).inv
        · exact a e
      exact E.app this ih
  intro x
  induction x using Quot.ind with | _ w
  obtain ⟨w, hw⟩ := w
  have := all w [] []
  simp only [List.nil_append, List.append_nil] at this
  exact this
end E

theorem path1 {E : Nat} (s t : Fin E → Fin 1) (u v : Fin 1) (w) : IsPath s t u v w := by
  induction w generalizing u with
  | nil => exact Subsingleton.elim _ _
  | cons a w ih => exact ⟨Subsingleton.elim _ _, ih _⟩

theorem rep_succ {E : Nat} (w : List (EdgeStep E)) (n : Nat) :
    repeatWord w (n + 1) = repeatWord w n ++ w := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    change w ++ repeatWord w (n + 1) = (w ++ repeatWord w n) ++ w
    rw [ih, List.append_assoc]

theorem cf_aux {E : Nat} (w : List (EdgeStep E)) (e : Fin E) (z : Int) :
    w.foldl (fun acc s => acc + if s.1 = e then (if s.2 then 1 else -1) else 0) z
      = z + wordEdgeCoeff w e := by
  unfold wordEdgeCoeff
  induction w generalizing z with
  | nil => simp
  | cons s w ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (0 + _)]
    ring

theorem cf_nil {E : Nat} (e : Fin E) : wordEdgeCoeff [] e = 0 := rfl

theorem cf_cons {E : Nat} (s : EdgeStep E) (w : List (EdgeStep E)) (e : Fin E) :
    wordEdgeCoeff (s :: w) e
      = (if s.1 = e then (if s.2 then 1 else -1) else 0) + wordEdgeCoeff w e := by
  have := cf_aux w e (0 + if s.1 = e then (if s.2 then 1 else -1) else 0)
  refine Eq.trans this ?_
  rw [zero_add]

theorem cf_app {E : Nat} (u w : List (EdgeStep E)) (e : Fin E) :
    wordEdgeCoeff (u ++ w) e = wordEdgeCoeff u e + wordEdgeCoeff w e := by
  induction u with
  | nil => simp [cf_nil]
  | cons s u ih => rw [List.cons_append, cf_cons, cf_cons, ih]; ring

theorem cf_rep {E : Nat} (w : List (EdgeStep E)) (e : Fin E) (n : Nat) :
    wordEdgeCoeff (repeatWord w n) e = n * wordEdgeCoeff w e := by
  induction n with
  | zero => simp [repeatWord, cf_nil]
  | succ n ih => rw [repeatWord, cf_app, ih]; push_cast; ring

/-! solid Klein bottle -/
abbrev M0 := attachDisk solidKleinSpine ⟨0, Nat.zero_lt_one⟩ [(⟨0, Nat.zero_lt_one⟩, true)] ⟨rfl, rfl⟩
abbrev M0' := attachLiftedSingleDisk solidKleinSpine rfl ⟨0, Nat.zero_lt_one⟩ rfl

theorem M0_sc : IsSimplyConnected M0 ⟨0, Nat.zero_lt_one⟩ := by
  refine sc (h := fun w => path1 _ _ _ _ w) ?_
  intro e
  have he : e = (⟨0, Nat.zero_lt_one⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst he
  exact E.face (X := M0) (⟨0, Nat.zero_lt_one⟩ : Fin 1)

theorem M0_b (b : Fin 1 → Int) (e : Fin 1) : bdry2 M0 b e = b 0 := by
  have he : e = 0 := Subsingleton.elim _ _
  subst he
  change 0 + b 0 * 1 = b 0
  ring

theorem M0_h1 : HasTrivialH1 M0 := fun c _ =>
  ⟨fun _ => c (0 : Fin 1), fun e => (M0_b _ e).trans
    (congrArg c (Subsingleton.elim (α := Fin 1) _ _))⟩

theorem M0_h2 : HasTrivialH2 M0 := fun b hb f =>
  (congrArg b (Subsingleton.elim (α := Fin 1) f 0)).trans ((M0_b b 0).symm.trans (hb (0 : Fin 1)))

abbrev v0' : Fin M0'.numVerts := coverVert solidKleinSpine ⟨0, Nat.zero_lt_one⟩ false

theorem M0'_sc : IsSimplyConnected M0' v0' := by
  have all : ∀ (n : Nat) (w : List (EdgeStep 2)) (hw : IsPath M0'.src M0'.tgt v0' v0' w),
      w.length ≤ n → (Quot.mk (LoopStep M0' v0') ⟨w, hw⟩ : Pi1 M0' v0') = pi1One M0' v0' := by
    intro n
    induction n with
    | zero =>
      intro w hw hn
      have : w = [] := List.length_eq_zero_iff.1 (by omega)
      subst this
      rfl
    | succ n ih =>
      intro w hw hn
      match w, hw, hn with
      | [], hw, _ => rfl
      | [(⟨0, _⟩, true)], hw, _ => exact absurd (show (1 : Fin 2) = 0 from hw.2) (by decide)
      | [(⟨0, _⟩, false)], hw, _ => exact absurd (show (1 : Fin 2) = 0 from hw.1) (by decide)
      | [(⟨1, _⟩, true)], hw, _ => exact absurd (show (1 : Fin 2) = 0 from hw.1) (by decide)
      | [(⟨1, _⟩, false)], hw, _ => exact absurd (show (1 : Fin 2) = 0 from hw.2) (by decide)
      | (⟨0, _⟩, false) :: _ :: r, hw, _ => exact absurd (show (1 : Fin 2) = 0 from hw.1) (by decide)
      | (⟨1, _⟩, true) :: _ :: r, hw, _ => exact absurd (show (1 : Fin 2) = 0 from hw.1) (by decide)
      | (⟨0, _⟩, true) :: (⟨0, _⟩, true) :: r, hw, _ => exact absurd (show (0 : Fin 2) = 1 from hw.2.1) (by decide)
      | (⟨0, _⟩, true) :: (⟨1, _⟩, false) :: r, hw, _ => exact absurd (show (0 : Fin 2) = 1 from hw.2.1) (by decide)
      | (⟨1, _⟩, false) :: (⟨0, _⟩, true) :: r, hw, _ => exact absurd (show (0 : Fin 2) = 1 from hw.2.1) (by decide)
      | (⟨1, _⟩, false) :: (⟨1, _⟩, false) :: r, hw, _ => exact absurd (show (0 : Fin 2) = 1 from hw.2.1) (by decide)
      | (⟨0, h0⟩, true) :: (⟨0, _⟩, false) :: r, hw, hn =>
        have hr : IsPath M0'.src M0'.tgt v0' v0' r := hw.2.2
        exact (Quot.sound (LoopStep.cancel (X := M0') (v0 := v0') [] r ⟨0, h0⟩ true hw hr)).trans
          (ih r hr (by simp at hn; omega))
      | (⟨1, h0⟩, false) :: (⟨1, _⟩, true) :: r, hw, hn =>
        have hr : IsPath M0'.src M0'.tgt v0' v0' r := hw.2.2
        exact (Quot.sound (LoopStep.cancel (X := M0') (v0 := v0') [] r ⟨1, h0⟩ false hw hr)).trans
          (ih r hr (by simp at hn; omega))
      | (⟨0, h0⟩, true) :: (⟨1, _⟩, true) :: r, hw, hn =>
        have hr : IsPath M0'.src M0'.tgt v0' v0' r := hw.2.2
        exact (Quot.sound (LoopStep.face (X := M0') (v0 := v0') [] r (0 : Fin 1) hw hr)).trans
          (ih r hr (by simp at hn; omega))
      | (⟨1, h1⟩, false) :: (⟨0, h0⟩, false) :: r, hw, hn =>
        have hr : IsPath M0'.src M0'.tgt v0' v0' r := hw.2.2
        have p2 : IsPath M0'.src M0'.tgt v0' v0'
            ((⟨0, h0⟩, true) :: (⟨0, h0⟩, false) :: r) := ⟨rfl, rfl, hr⟩
        have p4 : IsPath M0'.src M0'.tgt v0' v0'
            ((⟨0, h0⟩, true) :: (⟨1, h1⟩, true) :: (⟨1, h1⟩, false) :: (⟨0, h0⟩, false) :: r) :=
          ⟨rfl, rfl, hw⟩
        have e1 := Quot.sound (LoopStep.face (X := M0') (v0 := v0') []
          ((⟨1, h1⟩, false) :: (⟨0, h0⟩, false) :: r) (0 : Fin 1) p4 hw)
        have e2 := Quot.sound (LoopStep.cancel (X := M0') (v0 := v0') [(⟨0, h0⟩, true)]
          ((⟨0, h0⟩, false) :: r) ⟨1, h1⟩ true p4 p2)
        have e3 := Quot.sound (LoopStep.cancel (X := M0') (v0 := v0') [] r ⟨0, h0⟩ true p2 hr)
        exact e1.symm.trans (e2.trans (e3.trans (ih r hr (by simp at hn; omega))))
  intro x
  induction x using Quot.ind with | _ w
  exact all _ w.1 w.2 le_rfl

theorem M0'_b (b : Fin 1 → Int) (e : Fin 2) : bdry2 M0' b e = b 0 := by
  fin_cases e
  · change 0 + b 0 * 1 = b 0
    ring
  · change 0 + b 0 * 1 = b 0
    ring

theorem M0'_h1 : HasTrivialH1 M0' := by
  intro c hc
  have h0 := hc (0 : Fin 2)
  change (0 + 0 - c (0 : Fin 2)) + c (1 : Fin 2) - 0 = 0 at h0
  refine ⟨fun _ => c (0 : Fin 2), fun e => (M0'_b _ e).trans ?_⟩
  change Fin 2 at e
  fin_cases e
  · rfl
  · change c (0 : Fin 2) = c (1 : Fin 2)
    linarith

theorem M0'_h2 : HasTrivialH2 M0' := fun b hb f =>
  (congrArg b (Subsingleton.elim (α := Fin 1) f 0)).trans ((M0'_b b 0).symm.trans (hb (0 : Fin 2)))

/-! torus knot family -/
abbrev MK (k : Nat) := attachDisk (torusKnotSpine k) ⟨0, Nat.zero_lt_one⟩
  [((⟨0, by decide⟩ : Fin 2), true)] ⟨rfl, rfl⟩
abbrev MK' (k : Nat) := attachLiftedSingleDisk (torusKnotSpine k) rfl (⟨0, by decide⟩ : Fin 2) rfl

theorem MK_sc (k : Nat) : IsSimplyConnected (MK k) ⟨0, Nat.zero_lt_one⟩ := by
  have h : ∀ w, IsPath (MK k).src (MK k).tgt ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ w :=
    fun w => path1 _ _ _ _ w
  have ha : E (MK k) ⟨0, Nat.zero_lt_one⟩ h [((0 : Fin 2), true)] [] :=
    E.face (X := MK k) (1 : Fin 2)
  have ha' : E (MK k) ⟨0, Nat.zero_lt_one⟩ h [((0 : Fin 2), false)] [] := ha.inv
  have hr : E (MK k) ⟨0, Nat.zero_lt_one⟩ h (torusKnotRelator k) [] :=
    E.face (X := MK k) (0 : Fin 2)
  have blk : ∀ n, E (MK k) ⟨0, Nat.zero_lt_one⟩ h
      (repeatWord [((0 : Fin 2), true), ((1 : Fin 2), true)] n ++ [((0 : Fin 2), true)] ++
        repeatWord [((1 : Fin 2), false), ((0 : Fin 2), false)] n) [] := by
    intro n
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [rep_succ [((1 : Fin 2), false), ((0 : Fin 2), false)]]
      have e1 := E.app (E.app (E.refl [((0 : Fin 2), true), ((1 : Fin 2), true)]) ih)
        (E.refl [((1 : Fin 2), false), ((0 : Fin 2), false)])
      have e2 : E (MK k) ⟨0, Nat.zero_lt_one⟩ h
          ([((0 : Fin 2), true)] ++ ([((1 : Fin 2), true), ((1 : Fin 2), false)] ++
            [((0 : Fin 2), false)])) [] :=
        E.app ha (E.app (E.cancel (X := MK k) (1 : Fin 2) true) ha')
      have e3 := e1.trans e2
      have le : ∀ (A B C D F : List (EdgeStep 2)),
          (A ++ B) ++ C ++ (D ++ F) = A ++ (B ++ C ++ D) ++ F := by
        intros; simp only [List.append_assoc]
      exact (congrArg (fun z => E (MK k) ⟨0, Nat.zero_lt_one⟩ h z []) (le _ _ _ _ _)).mpr e3
  have hb1 : E (MK k) ⟨0, Nat.zero_lt_one⟩ h [((1 : Fin 2), false)] (torusKnotRelator k) :=
    E.app (blk k).symm (E.refl (X := MK k) [((1 : Fin 2), false)])
  have hb' : E (MK k) ⟨0, Nat.zero_lt_one⟩ h [((1 : Fin 2), false)] [] := hb1.trans hr
  have hb : E (MK k) ⟨0, Nat.zero_lt_one⟩ h [((1 : Fin 2), true)] [] := hb'.inv
  refine sc (h := h) ?_
  intro e
  change Fin 2 at e
  fin_cases e
  · exact ha
  · exact hb

theorem rel0 (k : Nat) : wordEdgeCoeff (torusKnotRelator k) 0 = 1 := by
  simp [torusKnotRelator, cf_app, cf_rep, cf_cons, cf_nil]
theorem rel1 (k : Nat) : wordEdgeCoeff (torusKnotRelator k) 1 = -1 := by
  simp [torusKnotRelator, cf_app, cf_rep, cf_cons, cf_nil]

theorem MK_b0 (k : Nat) (b : Fin 2 → Int) : bdry2 (MK k) b (0 : Fin 2) = b 0 + b 1 := by
  change 0 + b 0 * wordEdgeCoeff (torusKnotRelator k) 0 + b 1 * 1 = _
  rw [rel0]; ring
theorem MK_b1 (k : Nat) (b : Fin 2 → Int) : bdry2 (MK k) b (1 : Fin 2) = - b 0 := by
  change 0 + b 0 * wordEdgeCoeff (torusKnotRelator k) 1 + b 1 * 0 = _
  rw [rel1]; ring

theorem MK_h1 (k : Nat) : HasTrivialH1 (MK k) := by
  intro c _
  change Fin 2 → Int at c
  refine ⟨(![-c 1, c 0 + c 1] : Fin 2 → Int), fun e => ?_⟩
  change Fin 2 at e
  fin_cases e
  · refine (MK_b0 k _).trans ?_
    simp
  · refine (MK_b1 k _).trans ?_
    simp

theorem MK_h2 (k : Nat) : HasTrivialH2 (MK k) := by
  intro b hb f
  change Fin 2 → Int at b
  have h0 := (MK_b0 k b).symm.trans (hb (0 : Fin 2))
  have h1 := (MK_b1 k b).symm.trans (hb (1 : Fin 2))
  change Fin 2 at f
  fin_cases f
  · change b 0 = 0
    linarith
  · change b 1 = 0
    linarith

/-- the functional -/
def D (w : List (EdgeStep 4)) : Int := wordEdgeCoeff w 2 - wordEdgeCoeff w 3

theorem D_app (u w) : D (u ++ w) = D u + D w := by simp only [D, cf_app]; ring
theorem D_cons (s w) : D (s :: w) = D [s] + D w := D_app [s] w

def L (k : Nat) (sh : Bool) (w : List (EdgeStep 2)) : List (EdgeStep 4) :=
  liftWord (torusKnotSpine k) sh w

theorem L0tf (k w) : L k false (((0 : Fin 2), true) :: w) = ((0 : Fin 4), true) :: L k true w := rfl
theorem L0tt (k w) : L k true (((0 : Fin 2), true) :: w) = ((1 : Fin 4), true) :: L k false w := rfl
theorem L1tf (k w) : L k false (((1 : Fin 2), true) :: w) = ((2 : Fin 4), true) :: L k true w := rfl
theorem L1tt (k w) : L k true (((1 : Fin 2), true) :: w) = ((3 : Fin 4), true) :: L k false w := rfl
theorem L0ff (k w) : L k false (((0 : Fin 2), false) :: w) = ((1 : Fin 4), false) :: L k true w := rfl
theorem L0ft (k w) : L k true (((0 : Fin 2), false) :: w) = ((0 : Fin 4), false) :: L k false w := rfl
theorem L1ff (k w) : L k false (((1 : Fin 2), false) :: w) = ((3 : Fin 4), false) :: L k true w := rfl
theorem L1ft (k w) : L k true (((1 : Fin 2), false) :: w) = ((2 : Fin 4), false) :: L k false w := rfl
theorem d0 (b : Bool) : D [((0 : Fin 4), b)] = 0 := by revert b; decide
theorem d1 (b : Bool) : D [((1 : Fin 4), b)] = 0 := by revert b; decide
theorem d2t : D [((2 : Fin 4), true)] = 1 := by decide
theorem d2f : D [((2 : Fin 4), false)] = -1 := by decide
theorem d3t : D [((3 : Fin 4), true)] = -1 := by decide
theorem d3f : D [((3 : Fin 4), false)] = 1 := by decide
theorem Lnil (k sh) : L k sh [] = [] := rfl

theorem D_lift1 (k n : Nat) (r : List (EdgeStep 2)) (sh : Bool) :
    D (L k sh (repeatWord [((0 : Fin 2), true), ((1 : Fin 2), true)] n ++ r)) =
      (if sh then (n : Int) else -n) + D (L k sh r) := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    cases sh
    · change D (L k false (((0 : Fin 2), true) :: ((1 : Fin 2), true) ::
        (repeatWord [((0 : Fin 2), true), ((1 : Fin 2), true)] n ++ r))) = _
      rw [L0tf, L1tt, D_cons, D_cons _ (L k _ _), ih, d0, d3t]
      push_cast; simp; try ring
    · change D (L k true (((0 : Fin 2), true) :: ((1 : Fin 2), true) ::
        (repeatWord [((0 : Fin 2), true), ((1 : Fin 2), true)] n ++ r))) = _
      rw [L0tt, L1tf, D_cons, D_cons _ (L k _ _), ih, d1, d2t]
      push_cast; simp; try ring

theorem D_lift2 (k n : Nat) (r : List (EdgeStep 2)) (sh : Bool) :
    D (L k sh (repeatWord [((1 : Fin 2), false), ((0 : Fin 2), false)] n ++ r)) =
      (if sh then -(n : Int) else n) + D (L k sh r) := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    cases sh
    · change D (L k false (((1 : Fin 2), false) :: ((0 : Fin 2), false) ::
        (repeatWord [((1 : Fin 2), false), ((0 : Fin 2), false)] n ++ r))) = _
      rw [L1ff, L0ft, D_cons, D_cons _ (L k _ _), ih, d3f, d0]
      push_cast; simp; try ring
    · change D (L k true (((1 : Fin 2), false) :: ((0 : Fin 2), false) ::
        (repeatWord [((1 : Fin 2), false), ((0 : Fin 2), false)] n ++ r))) = _
      rw [L1ft, L0ff, D_cons, D_cons _ (L k _ _), ih, d2f, d1]
      push_cast; simp; try ring

theorem D_rel (k : Nat) (sh : Bool) :
    D (L k sh (torusKnotRelator k)) = if sh then (2 * k + 1 : Int) else -(2 * k + 1) := by
  have e : torusKnotRelator k = repeatWord [((0 : Fin 2), true), ((1 : Fin 2), true)] k ++
      (((0 : Fin 2), true) :: (repeatWord [((1 : Fin 2), false), ((0 : Fin 2), false)] k ++
        [((1 : Fin 2), false)])) := by
    simp [torusKnotRelator]
  rw [e, D_lift1]
  cases sh
  · rw [L0tf, D_cons, D_lift2, L1ft, Lnil, d0, d2f]; simp; try ring
  · rw [L0tt, D_cons, D_lift2, L1ff, Lnil, d1, d3f]; simp; try ring

def red (m : Nat) (hm : 0 < m) (z : Int) : Fin m :=
  ⟨(z % m).toNat, by
    have h1 := Int.emod_lt_of_pos z (show (0 : Int) < m by omega)
    have h2 := Int.emod_nonneg z (show (m : Int) ≠ 0 by omega)
    omega⟩

theorem red_val (m hm z) : ((red m hm z).val : Int) = z % m :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (show (m : Int) ≠ 0 by omega))

theorem red_congr (m : Nat) (hm : 0 < m) {y z : Int} (h : y % m = z % m) : red m hm y = red m hm z := by
  apply Fin.ext
  simp only [red, h]

theorem red_nat (m hm) (r : Fin m) : red m hm (r.val : Int) = r := by
  apply Fin.ext
  have := red_val m hm r.val
  rw [Int.emod_eq_of_lt (by omega) (by have := r.2; omega)] at this
  exact_mod_cast this

theorem D_face (k : Nat) (f : Fin 3) : D ((MK' k).faceBdry f) % ((2 * k + 1 : Nat) : Int) = 0 := by
  apply Int.emod_eq_zero_of_dvd
  fin_cases f
  · change _ ∣ D (L k false (torusKnotRelator k))
    rw [D_rel]
    exact ⟨-1, by simp⟩
  · change _ ∣ D (L k true (torusKnotRelator k))
    rw [D_rel]
    exact ⟨1, by simp⟩
  · change _ ∣ D [((0 : Fin 4), true), ((1 : Fin 4), true)]
    have : D [((0 : Fin 4), true), ((1 : Fin 4), true)] = 0 := by decide
    rw [this]
    exact dvd_zero _

theorem aux3 (x y z : Int) (P Q S : List (EdgeStep 4)) :
    (0 + x * wordEdgeCoeff P 2 + y * wordEdgeCoeff Q 2 + z * wordEdgeCoeff S 2) -
      (0 + x * wordEdgeCoeff P 3 + y * wordEdgeCoeff Q 3 + z * wordEdgeCoeff S 3) =
      x * D P + y * D Q + z * D S := by
  unfold D
  ring

theorem H1s (k : Nat) : H1SurjectsOntoZMod (MK' k) (2 * k + 1) (by omega) := by
  refine ⟨fun c => red _ (by omega) (c (2 : Fin 4) - c (3 : Fin 4)), ?_, ?_, ?_⟩
  · intro c d
    have h := fun z => red_val (2 * k + 1) (by omega) z
    apply Int.ofNat.inj
    change ((red (2 * k + 1) (by omega) _).val : Int) = ((_ % _ : Nat) : Int)
    rw [Int.natCast_mod, Int.natCast_add, h, h, h, ← Int.add_emod]
    congr 1
    ring
  · intro b
    change Fin 3 → Int at b
    have e : bdry2 (MK' k) b (2 : Fin 4) - bdry2 (MK' k) b (3 : Fin 4) =
        b 0 * D ((MK' k).faceBdry (0 : Fin 3)) + b 1 * D ((MK' k).faceBdry (1 : Fin 3)) +
        b 2 * D ((MK' k).faceBdry (2 : Fin 3)) := by
      exact aux3 (b 0) (b 1) (b 2) _ _ _
    have hz : (bdry2 (MK' k) b (2 : Fin 4) - bdry2 (MK' k) b (3 : Fin 4)) %
        ((2 * k + 1 : Nat) : Int) = 0 := by
      rw [e]
      exact Int.emod_eq_zero_of_dvd (dvd_add (dvd_add
        (Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero (D_face k 0)) _)
        (Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero (D_face k 1)) _))
        (Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero (D_face k 2)) _))
    apply Fin.ext
    change ((bdry2 (MK' k) b (2 : Fin 4) - bdry2 (MK' k) b (3 : Fin 4)) %
        ((2 * k + 1 : Nat) : Int)).toNat = 0
    rw [hz]; rfl
  · intro r
    refine ⟨(![0, (r.val : Int), (r.val : Int), 0] : Fin 4 → Int), ?_, ?_⟩
    · intro v
      change Fin 2 at v
      change bdry1 (MK' 0) _ _ = 0
      fin_cases v
      · change (((0 + 0 - 0) + (r.val : Int) - 0) + 0 - (r.val : Int)) + 0 - 0 = 0
        ring
      · change (((0 + 0 - 0) + 0 - (r.val : Int)) + (r.val : Int) - 0) + 0 - 0 = 0
        ring
    · change red _ _ ((r.val : Int) - 0) = r
      rw [sub_zero]
      exact red_nat _ _ r

theorem nH1 (k : Nat) (hk : 1 ≤ k) : ¬ HasTrivialH1 (MK' k) := by
  intro h
  obtain ⟨phi, -, h2, h3⟩ := H1s k
  obtain ⟨c, hc, hr⟩ := h3 ⟨1, by omega⟩
  obtain ⟨b, hb⟩ := h c hc
  have : bdry2 (MK' k) b = c := funext hb
  have h4 := h2 b
  rw [this, hr] at h4
  exact absurd (congrArg Fin.val h4) (by simp)

abbrev vk (k : Nat) : Fin (MK' k).numVerts := coverVert (torusKnotSpine k) ⟨0, Nat.zero_lt_one⟩ false

theorem pathr0 (n : Nat) : IsPath (MK' 0).src (MK' 0).tgt (vk 0) (vk 0)
    (repeatWord [((2 : Fin 4), true), ((1 : Fin 4), true)] n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨rfl, rfl, ih⟩

theorem pathr (k n : Nat) : IsPath (MK' k).src (MK' k).tgt (vk k) (vk k)
    (repeatWord [((2 : Fin 4), true), ((1 : Fin 4), true)] n) := pathr0 n

theorem D_rep (n : Nat) : D (repeatWord [((2 : Fin 4), true), ((1 : Fin 4), true)] n) = n := by
  unfold D
  rw [cf_rep, cf_rep]
  simp [cf_cons, cf_nil]

theorem D_canc (e : Fin 4) (b : Bool) : D [(e, b), (e, !b)] = 0 := by
  revert e b
  decide

theorem D_ins0 (p s : List (EdgeStep 4)) (e : Fin 4) (b : Bool) :
    D (p ++ (e, b) :: (e, !b) :: s) = D (p ++ s) := by
  change D (p ++ ([(e, b), (e, !b)] ++ s)) = D (p ++ s)
  rw [D_app, D_app, D_app, D_canc, zero_add]

theorem D_ins (m : Int) (p f s : List (EdgeStep 4)) (h : D f % m = 0) :
    D (p ++ f ++ s) % m = D (p ++ s) % m := by
  rw [D_app, D_app, D_app]
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h
  rw [hq, show D p + m * q + D s = D p + D s + m * q by ring, Int.add_mul_emod_self_left]

theorem P1s (k : Nat) : Pi1SurjectsOntoZMod (MK' k) (vk k) (2 * k + 1) (by omega) := by
  refine ⟨Quot.lift (fun w => red _ (by omega) (D w.1)) ?_, ?_, ?_⟩
  · intro u v huv
    apply red_congr
    cases huv with
    | cancel p s e b h1 h2 =>
      exact congrArg (fun z : Int => z % ((2 * k + 1 : Nat) : Int)) (D_ins0 p s e b)
    | face p s f h1 h2 => exact D_ins _ p _ s (D_face k f)
  · change red _ _ (D []) = _
    apply Fin.ext
    have : D [] = 0 := rfl
    simp [red, this]
  · intro r
    refine ⟨Quot.mk _ ⟨_, pathr k r.val⟩, ?_⟩
    change red _ _ (D (repeatWord [((2 : Fin 4), true), ((1 : Fin 4), true)] r.val)) = r
    rw [D_rep]
    exact red_nat _ _ r

theorem nsc (k : Nat) (hk : 1 ≤ k) : ¬ IsSimplyConnected (MK' k) (vk k) := by
  intro h
  obtain ⟨phi, h1, h2⟩ := P1s k
  obtain ⟨x, hx⟩ := h2 ⟨1, by omega⟩
  rw [h x, h1] at hx
  exact absurd (congrArg Fin.val hx) (by simp)

theorem final : type_of% @OMA.S_mo_352551.main :=
  ⟨fun G w1 l hl => partA G w1 l hl _,
    ⟨M0_sc, M0_h1, M0_h2, M0'_sc, M0'_h1, M0'_h2⟩,
    fun k hk => ⟨MK_sc k, MK_h1 k, MK_h2 k, nsc k hk, nH1 k hk, P1s k, H1s k⟩⟩

end OMA.P352551

theorem OMA.solution : type_of% @OMA.S_mo_352551.main := by
  exact OMA.P352551.final
