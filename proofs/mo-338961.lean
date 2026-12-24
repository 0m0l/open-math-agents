import OMAStatements.S_mo_338961

/-!
# Explicit generators for the order-168 subgroup in genus three
Source: https://mathoverflow.net/questions/338961/symmetries-of-mcg-in-terms-of-humphries-generators
Credit: @Cameron-Lyons

Write 1,...,6 for the consecutive chain twists and 7 for the
Humphries twist crossing the fourth. Use the based convention in
the statement. Products act from right to left. The two answers are

    4 3 2 1 1 3 2 3 4 3 5 6 7 4 3 5 4 7
   -1 7 4 3 2 1 1 2 3 4 5 6 7 4 3 2 5 4 3 1

Both have order three. I found them by working with a triangulation
of the Klein quartic, reducing its edge paths to six generators and
searching for short twist expressions. The proof below does not
rely on the search, a model of the quartic, or a black-box group
calculation.

First check the twists in the surface group. For composite maps
we give six short words up to a simultaneous change of basepoint.
A certificate is a list of insertions of cyclic shifts of the
surface relator or its inverse, interspersed with free reduction.
This is a one-way verification procedure. No solution of the
word problem or completeness of the reductions is assumed.

The resulting outer automorphisms a,b satisfy
  a³ = b³ = (ab)⁷ = (ab⁻¹)⁴ = (aba⁻¹b⁻¹)³ = 1.
The first acts nontrivially on abelianization. A 24-point coset
enumeration gives the upper bound 168. All transitions are proved
from the relations. A smaller nontrivial image would have order
42, 84 or 126 and a unique Sylow 7-subgroup. Killing that subgroup
kills both generators, an impossibility. Applying the same argument
to quotients proves simplicity.
-/

namespace OMA.S_mo_338961

open Function Set
open scoped Classical BigOperators

noncomputable section

/-! ## Free cancellation and the surface relation -/

def opp (a : Letter) : Letter := (a.1, !a.2)

lemma v_nil : value [] = 1 := (map_one (PresentedGroup.mk rels))

lemma v_append (u v : Word) : value (u ++ v) = value u * value v := by
  unfold value
  rw [← FreeGroup.mul_mk, map_mul]

lemma v_cons (a : Letter) (w : Word) : value (a :: w) = value [a] * value w :=
  v_append [a] w

lemma v_inv (w : Word) : value (FreeGroup.invRev w) = (value w)⁻¹ := by
  unfold value
  rw [← FreeGroup.inv_mk, map_inv]

lemma v_opp (x : Letter) : value [opp x] = (value [x])⁻¹ := v_inv [x]

lemma v_pos (i : Fin 6) : value [(i,true)] = gen i := rfl

lemma v_neg (i : Fin 6) : value [(i,false)] = (gen i)⁻¹ := v_opp (i,true)

lemma boundary_trivial : value boundary = 1 :=
  PresentedGroup.one_of_mem (mem_singleton _)

def pushLetter (a : Letter) : Word → Word
  | [] => [a]
  | b :: t => if opp a = b then t else a :: b :: t

def cancel (w : Word) : Word := w.foldr pushLetter []

lemma push_sound (a : Letter) (v : Word) : value (pushLetter a v) = value [a] * value v := by
  cases v with
  | nil => rw [pushLetter, v_nil, mul_one]
  | cons b t =>
    by_cases e : opp a = b
    · subst b
      rw [pushLetter, if_pos rfl, v_cons _ t, v_opp, mul_inv_cancel_left]
    · rw [pushLetter, if_neg e, v_cons]

lemma cancel_sound (w : Word) : value (cancel w) = value w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    change value (pushLetter a (cancel t)) = _
    rw [push_sound, ih, v_cons _ t]

/-! ## Checking certificates of triviality -/

/-- A move specifies an insertion point, orientation and cyclic offset. -/
abbrev Move := ℕ × Bool × ℕ

def segment (s : Move) : Word :=
  let v := if s.2.1 then boundary else FreeGroup.invRev boundary
  v.drop s.2.2 ++ v.take s.2.2

def edit (w : Word) (s : Move) : Word :=
  w.take s.1 ++ segment s ++ w.drop s.1

def collapse (w : Word) : List Move → Word
  | [] => cancel w
  | m :: ms => collapse (edit (cancel w) m) ms

lemma cyclic_unit {w : Word} (h : value w = 1) (k : ℕ) :
    value (w.drop k ++ w.take k) = 1 := by
  rw [v_append, mul_eq_one_comm, ← v_append, List.take_append_drop, h]

lemma seg_unit (s : Move) : value (segment s) = 1 := by
  apply cyclic_unit
  split
  · exact boundary_trivial
  · rw [v_inv, boundary_trivial, inv_one]

lemma edit_sound (w : Word) (s : Move) : value (edit w s) = value w := by
  rw [edit, v_append, v_append, seg_unit, mul_one, ← v_append, List.take_append_drop]

lemma collapse_sound (w : Word) (ms : List Move) : value (collapse w ms) = value w := by
  induction ms generalizing w with
  | nil => exact cancel_sound w
  | cons s ms ih => rw [collapse, ih, edit_sound, cancel_sound]

def certify (w : Word) (ms : List Move) : Bool := (collapse w ms).isEmpty

lemma checked {w : Word} {ms : List Move} (h : certify w ms = true) : value w = 1 := by
  have he : collapse w ms = [] := List.isEmpty_iff.mp h
  rw [← collapse_sound w ms, he, v_nil]

/-! ## Substitution in the presentation -/

def single (i : Fin 6) : Word := [(i,true)]

def replace (f : Images) (w : Word) : Word :=
  w.flatMap fun p => bif p.2 then f p.1 else FreeGroup.invRev (f p.1)

lemma lift_replace (f : Images) (w : Word) :
    FreeGroup.lift (fun i => value (f i)) (FreeGroup.mk w) = value (replace f w) := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => exact v_nil.symm
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rcases p with ⟨i, _|_⟩ <;> simp [replace, v_append, v_inv]

lemma replace_sound (f : Images) (φ : Surface →* Surface)
    (he : ∀ i, φ (gen i) = value (f i)) (w : Word) :
    value (replace f w) = φ (value w) := by
  rw [← lift_replace]
  exact (FreeGroup.lift_unique (φ.comp (PresentedGroup.mk rels)) (fun i => he i)).symm

lemma respect {f : Images} (h : cancel (replace f boundary) = boundary) :
    ∀ r ∈ rels, FreeGroup.lift (fun i => value (f i)) r = 1 := by
  rintro r (rfl : r = _)
  rw [lift_replace, ← cancel_sound, h, boundary_trivial]

def homOf (f : Images) (h : cancel (replace f boundary) = boundary) : Surface →* Surface :=
  PresentedGroup.toGroup (respect h)

lemma homOf_gen (f : Images) (h : cancel (replace f boundary) = boundary) (i : Fin 6) :
    homOf f h (gen i) = value (f i) := PresentedGroup.toGroup.of _

lemma comp_id (f g : Images) (hf : cancel (replace f boundary) = boundary)
    (hg : cancel (replace g boundary) = boundary)
    (h : ∀ i, cancel (replace f (g i)) = single i) :
    (homOf f hf).comp (homOf g hg) = MonoidHom.id Surface := by
  apply PresentedGroup.ext
  intro i
  change homOf f hf (homOf g hg (gen i)) = gen i
  rw [homOf_gen, ← replace_sound f _ (homOf_gen f hf), ← cancel_sound, h]
  rfl

/-! ## The seven automorphisms and their inverses -/

def opposite (i : Fin 7) (j : Fin 6) : Word :=
  match i.val, j.val with
  | 0, 1 => letters [-1,2]
  | 1, 0 => letters [1,2]
  | 1, 2 => letters [-2,3]
  | 2, 1 => letters [2,3]
  | 2, 3 => letters [-3,4]
  | 3, 2 => letters [3,4]
  | 3, 4 => letters [-4,5]
  | 4, 3 => letters [4,5]
  | 4, 5 => letters [-5,6]
  | 5, 4 => letters [5,6]
  | 6, 3 => letters [-3,-2,-1,2,4]
  | _, _ => single j

set_option maxHeartbeats 1000000 in
lemma twist_checks : ∀ i : Fin 7,
    cancel (replace (standard i) boundary) = boundary ∧
    cancel (replace (opposite i) boundary) = boundary ∧
    (∀ j, cancel (replace (standard i) (opposite i j)) = single j) ∧
    (∀ j, cancel (replace (opposite i) (standard i j)) = single j) := by
  decide +kernel

def twist (i : Fin 7) : MulAut Surface where
  toFun := homOf (standard i) (twist_checks i).1
  invFun := homOf (opposite i) (twist_checks i).2.1
  left_inv x := DFunLike.congr_fun
    (comp_id _ _ (twist_checks i).2.1 (twist_checks i).1 (twist_checks i).2.2.2) x
  right_inv x := DFunLike.congr_fun
    (comp_id _ _ (twist_checks i).1 (twist_checks i).2.1 (twist_checks i).2.2.1) x
  map_mul' := map_mul _

lemma twist_spec : Humphries twist := fun i => homOf_gen _ (twist_checks i).1

lemma unique_twists (T : Fin 7 → MulAut Surface) (h : Humphries T) : T = twist := by
  funext i
  have he : (T i).toMonoidHom = (twist i).toMonoidHom :=
    PresentedGroup.ext (fun j => (h i j).trans (twist_spec i j).symm)
  exact DFunLike.ext _ _ (fun x => DFunLike.congr_fun he x)

/-! ## Computing the action of a twist word -/

/-- The representative may be changed by a simultaneous conjugation. -/
def Acts (x : Outer) (f : Images) : Prop :=
  ∃ φ : MulAut Surface, QuotientGroup.mk φ = x ∧ ∀ i, φ (gen i) = value (f i)

def signed (z : ℤ) : Images :=
  if 0 < z then standard (twistIndex z) else opposite (twistIndex z)

def factor (z : ℤ) : MulAut Surface :=
  if 0 < z then twist (twistIndex z) else (twist (twistIndex z))⁻¹

lemma factor_images (z : ℤ) (j : Fin 6) : factor z (gen j) = value (signed z j) := by
  unfold factor signed
  split
  · exact twist_spec _ _
  · exact homOf_gen _ (twist_checks (twistIndex z)).2.1 j

def raw (w : List ℤ) (i : Fin 6) : Word :=
  w.foldr (fun z v => cancel (replace (signed z) v)) (single i)

lemma read_word (w : List ℤ) : Acts (run twist w) (raw w) := by
  refine ⟨(w.map factor).prod, rfl, ?_⟩
  intro i
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [List.map_cons, List.prod_cons, MulAut.mul_apply, ih]
    change (factor z).toMonoidHom (value (raw w i)) =
      value (cancel (replace (signed z) (raw w i)))
    rw [cancel_sound, replace_sound _ (factor z).toMonoidHom (factor_images z)]

lemma actions_one {x : Outer} (h : Acts x single) : x = 1 := by
  obtain ⟨φ, rfl, hφ⟩ := h
  have e : φ.toMonoidHom = MonoidHom.id Surface :=
    PresentedGroup.ext (fun i => hφ i)
  have e' : φ = 1 := DFunLike.ext _ _ (fun i => DFunLike.congr_fun e i)
  rw [e']
  rfl

/-! ## Multiplication in the outer group -/

def times (f g : Images) (i : Fin 6) : Word := replace f (g i)

lemma times_acts {x y : Outer} {f g : Images} (hf : Acts x f) (hg : Acts y g) :
    Acts (x*y) (times f g) := by
  obtain ⟨φ, rfl, hφ⟩ := hf
  obtain ⟨ψ, rfl, hψ⟩ := hg
  refine ⟨φ * ψ, QuotientGroup.mk_mul _ _ _, fun i => ?_⟩
  rw [MulAut.mul_apply, hψ, times, replace_sound f φ.toMonoidHom hφ]
  rfl

def test (f g : Images) (c : Word) (moves : Fin 6 → List Move) : Prop :=
  ∀ i, certify (c ++ f i ++ FreeGroup.invRev c ++ FreeGroup.invRev (g i)) (moves i) = true

instance (f g : Images) (c : Word) (moves : Fin 6 → List Move) :
    Decidable (test f g c moves) := by unfold test; infer_instance

lemma rebase {x : Outer} {f : Images} (h : Acts x f) (g : Images) (c : Word)
    (moves : Fin 6 → List Move) (ok : test f g c moves) : Acts x g := by
  obtain ⟨φ, rfl, hφ⟩ := h
  refine ⟨MulAut.conj (value c) * φ, ?_, fun i => ?_⟩
  · have hinner : (QuotientGroup.mk (MulAut.conj (value c)) : Outer) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
    rw [QuotientGroup.mk_mul, hinner, one_mul]
  · have he := checked (ok i)
    rw [v_append, v_inv, mul_inv_eq_one, v_append, v_inv, v_append] at he
    rw [MulAut.mul_apply, MulAut.conj_apply, hφ, he]

/-! ## Two short tables up to inner automorphisms -/

def alpha : Images :=
  ![letters [-1,2],
    letters [-1,-5,-4],
    letters [4,5,-6,-5,-4],
    letters [4,5,2,3],
    letters [-3,-2],
    letters [-4,-2,1]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_alpha : Acts (run twist first) alpha := by
  refine rebase (read_word first) alpha (letters [-1,2,4,-3,-1])
    (fun _ => []) ?_
  decide +kernel

def beta : Images :=
  ![letters [3,4,5,2],
    letters [3,4,5,6,2],
    letters [-2,-5,-3,-1,-6,-4],
    letters [-2,1],
    letters [-3],
    letters [3,-4,-3]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_beta : Acts (run twist second) beta := by
  refine rebase (read_word second) beta (letters [3,4,-3,-1])
    ![[], [], [(1,false,9)], [], [], []] ?_
  decide +kernel

/-! ## Certificates for the five relations -/

abbrev x₀ := run twist first
abbrev y₀ := run twist second
abbrev c₀ := (x₀ * y₀) * ((x₀ * x₀) * (y₀ * y₀))
abbrev d₀ := x₀ * (y₀ * y₀)
abbrev t₀ := x₀ * y₀

def a2 : Images :=
  ![letters [-5,-4,-2],
    letters [-5,-4,-2,1],
    letters [-1,2,4],
    letters [-1,-6],
    letters [6,1,4,5],
    letters [-5,-4,-3,4,5]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_a2 : Acts (x₀ * x₀) a2 := by
  refine rebase (times_acts act_alpha act_alpha) a2 (letters [-5,-4])
    (fun _ => []) ?_
  decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_a3 : Acts ((x₀ * x₀) * x₀) single := by
  refine rebase (times_acts act_a2 act_alpha) single []
    (fun _ => []) ?_
  decide +kernel

def b2 : Images :=
  ![letters [-4,-3,-2,4],
    letters [-4,-3,-2],
    letters [-5],
    letters [5,-6,-5],
    letters [5,6,1,2,3,4],
    letters [-4,-3,-2,-1,2,2,3,4]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_b2 : Acts (y₀ * y₀) b2 := by
  refine rebase (times_acts act_beta act_beta) b2 (letters [5,6,2])
    ![[(0,true,5)], [(0,true,5)], [], [], [(2,false,3)], [(0,true,5),(5,false,4)]] ?_
  decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_b3 : Acts ((y₀ * y₀) * y₀) single := by
  refine rebase (times_acts act_b2 act_beta) single []
    ![[], [], [(0,true,1)], [], [], []] ?_
  decide +kernel

def ab : Images :=
  ![letters [-6,-1],
    letters [-6,-4,-2],
    letters [2,4,6,1,-2],
    letters [2,4,5],
    letters [6],
    letters [-6,-5,-4,-3,-2,6]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_ab : Acts t₀ ab := by
  refine rebase (times_acts act_alpha act_beta) ab (letters [-5,-4])
    ![[], [], [(0,true,9)], [], [], []] ?_
  decide +kernel

def ab2 : Images :=
  ![letters [2,3,4,5,6,1],
    letters [-1,2,4,6,1,3],
    letters [-3,-1,-6],
    letters [5],
    letters [-5,-4,-3,-2],
    letters [2,3,-1,-6,-5,-4,-3,-2]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_ab2 : Acts (t₀ * t₀) ab2 := by
  refine rebase (times_acts act_ab act_ab) ab2 (letters [6])
    ![[], [(0,true,8)], [(0,false,10)], [], [], []] ?_
  decide +kernel

def ab3 : Images :=
  ![letters [1,-3,-2,-1],
    letters [1,-3,-2],
    letters [2,3,5],
    letters [6],
    letters [-6,-5,-4,-1],
    letters [1,-2,1,2,3,-1]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_ab3 : Acts ((t₀ * t₀) * t₀) ab3 := by
  refine rebase (times_acts act_ab2 act_ab) ab3 (letters [-6,-5,-4,-3,-2])
    ![[], [(3,true,3)], [(0,false,9),(1,true,1)], [(0,false,9)], [], []] ?_
  decide +kernel

def ab4 : Images :=
  ![letters [-1,2],
    letters [-1,2,-1,-6],
    letters [6,1,-2],
    letters [-5,-4,-3,-2],
    letters [2,3,-2,1],
    letters [-1,2,4,-2,1]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_ab4 : Acts ((t₀ * t₀) * (t₀ * t₀)) ab4 := by
  refine rebase (times_acts act_ab2 act_ab2) ab4 []
    ![[], [(1,false,9)], [], [], [], []] ?_
  decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_ab7 : Acts (((t₀ * t₀) * (t₀ * t₀)) * ((t₀ * t₀) * t₀)) single := by
  refine rebase (times_acts act_ab4 act_ab3) single (letters [-2,1])
    (fun _ => []) ?_
  decide +kernel

def diff : Images :=
  ![letters [6,1,4,5],
    letters [6,1,-3,-2],
    letters [2,3],
    letters [-1,2,4],
    letters [-4,-1,-6],
    letters [6,1,-2,-5,-4,-1,-6]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_diff : Acts d₀ diff := by
  refine rebase (times_acts act_alpha act_b2) diff (letters [2,3])
    (fun _ => []) ?_
  decide +kernel

def diff2 : Images :=
  ![letters [-2,-1,2],
    letters [-2],
    letters [6,1],
    letters [-1,-5,-3],
    letters [-1,-6,-4,-2,1,2],
    letters [3,-2,1,2]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_diff2 : Acts (d₀ * d₀) diff2 := by
  refine rebase (times_acts act_diff act_diff) diff2 (letters [-1,-6])
    ![[], [], [], [(1,false,9)], [], []] ?_
  decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_diff4 : Acts ((d₀ * d₀) * (d₀ * d₀)) single := by
  refine rebase (times_acts act_diff2 act_diff2) single []
    (fun _ => []) ?_
  decide +kernel

def back : Images :=
  ![letters [5],
    letters [5,6,1],
    letters [-1,-6,-5,-4],
    letters [3],
    letters [-3,-2,-5],
    letters [5,1,-5]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_back : Acts ((x₀ * x₀) * (y₀ * y₀)) back := by
  refine rebase (times_acts act_a2 act_b2) back (letters [-1,-6])
    (fun _ => []) ?_
  decide +kernel

def comm : Images :=
  ![letters [6],
    letters [-5,-4,-3,-2,-1],
    letters [1,2,3,-2],
    letters [2,4,6,1,-2],
    letters [2,-1,-6],
    letters [-1,-6]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_comm : Acts c₀ comm := by
  refine rebase (times_acts act_ab act_back) comm []
    (fun _ => []) ?_
  decide +kernel

def comm2 : Images :=
  ![letters [-1,-6],
    letters [5,-6],
    letters [6,-5,6,1,3,5,-6],
    letters [6,-5,4,5],
    letters [-5,-4,-3,-2],
    letters [1]]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_comm2 : Acts (c₀ * c₀) comm2 := by
  refine rebase (times_acts act_comm act_comm) comm2 []
    ![[], [], [(2,true,11)], [(0,false,8)], [], []] ?_
  decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
lemma act_comm3 : Acts ((c₀ * c₀) * c₀) single := by
  refine rebase (times_acts act_comm2 act_comm) single []
    (fun _ => []) ?_
  decide +kernel

/-! ## Nontriviality on homology -/

/-- Project the abelianization to the first coordinate. -/
def charge (j : Fin 6) : Multiplicative ℤ :=
  if j = 0 then Multiplicative.ofAdd 1 else 1

def winding : Surface →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := charge) (by
    rintro w (rfl : w = _)
    rw [FreeGroup.lift_mk]
    decide +kernel)

lemma winding_gen (i : Fin 6) : winding (gen i) = charge i := PresentedGroup.toGroup.of _

lemma nontrivial_action : run twist first ≠ 1 := by
  obtain ⟨φ, hx, he⟩ := act_alpha
  intro e
  obtain ⟨x, ex⟩ := (QuotientGroup.eq_one_iff (N := innerGroup) φ).mp (hx.trans e)
  have h := he 0
  change φ (gen 0) = value [(0,false), (1,true)] at h
  rw [← ex, MulAut.conj_apply, v_cons _ [_], v_neg, v_pos] at h
  have h' := congrArg winding h
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul, map_mul,
    map_inv, winding_gen, winding_gen] at h'
  exact (by decide : charge 0 ≠ (charge 0)⁻¹ * charge 1) h'

/-! ## The abstract relations -/

section

/-- A presentation used only via an upper bound on the size of any image. -/
structure Relations {G : Type*} [Group G] (a b : G) : Prop where
  fst : a^3 = 1
  snd : b^3 = 1
  seven : (a*b)^7 = 1
  four : (a*b⁻¹)^4 = 1
  three : (a*b*a⁻¹*b⁻¹)^3 = 1

variable {G : Type*} [Group G] {a b : G}

lemma cube_inv (h : a^3 = 1) : a⁻¹ = a*a := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h

lemma checked_relations : Relations (run twist first) (run twist second) := by
  have hx : (run twist first)^3 = 1 := by
    simpa only [x₀, pow_succ, pow_zero, one_mul] using actions_one act_a3
  have hy : (run twist second)^3 = 1 := by
    simpa only [y₀, pow_succ, pow_zero, one_mul] using actions_one act_b3
  refine ⟨hx, hy, ?_, ?_, ?_⟩
  · simpa only [t₀, x₀, y₀, pow_succ, pow_zero, one_mul, mul_assoc] using actions_one act_ab7
  · simpa only [d₀, x₀, y₀, cube_inv hy, pow_succ, pow_zero, one_mul, mul_assoc] using
      actions_one act_diff4
  · simpa only [c₀, x₀, y₀, cube_inv hx, cube_inv hy, pow_succ, pow_zero, one_mul, mul_assoc] using
      actions_one act_comm3

lemma Relations.map (h : Relations a b) {H : Type*} [Group H] (f : G →* H) :
    Relations (f a) (f b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← map_inv, ← map_mul, ← map_pow, h.fst, h.snd, h.seven, h.four, h.three, map_one]

end

/-! ## The 24 cosets of the cyclic subgroup -/

/- Enumerate the orbit of a point fixed by BA. A fresh image defines a point.
All remaining transitions are forced along closed paths. The points need
not be distinct. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 2000 in
lemma orbit_table {V : Type*} (A B : Equiv.Perm V) (o : V)
    (r0 : ∀ z, A (A (A z)) = z)
    (r1 : ∀ z, B (B (B z)) = z)
    (r2 : ∀ z, B (A (B (A (B (A (B (A (B (A (B (A (B (A z))))))))))))) = z)
    (r3 : ∀ z, B.symm (A (B.symm (A (B.symm (A (B.symm (A z))))))) = z)
    (r4 : ∀ z, B.symm (A.symm (B (A (B.symm (A.symm (B (A (B.symm (A.symm (B (A z))))))))))) = z)
    (r5 : B (A o) = o) :
    ∃ f : Fin 24 → V, f 0 = o ∧ ∀ i, ∃ j k, A (f i) = f j ∧ B (f i) = f k := by
  let p1 := A o
  have a0 : A o = p1 := rfl
  have b1 : B p1 = o := by
    have h := r5
    rw [a0] at h
    exact h
  have bi0 : B.symm o = p1 := (Equiv.symm_apply_eq _).mpr b1.symm
  let p3 := B o
  have b0 : B o = p3 := rfl
  have bi3 : B.symm p3 = o := (Equiv.symm_apply_eq _).mpr b0.symm
  have b3 : B p3 = p1 := by
    have h := r1 o
    rw [b0] at h
    rw [← Equiv.eq_symm_apply, bi0] at h
    exact h
  have bi1 : B.symm p1 = p3 := (Equiv.symm_apply_eq _).mpr b3.symm
  let p2 := A.symm o
  have ai0 : A.symm o = p2 := rfl
  have a2 : A p2 = o := (Equiv.eq_symm_apply _).mp ai0.symm
  have a1 : A p1 = p2 := by
    have h := r0 o
    rw [a0] at h
    rw [← Equiv.eq_symm_apply, ai0] at h
    exact h
  let p4 := B p2
  have b2 : B p2 = p4 := rfl
  let p5 := B.symm p2
  have bi2 : B.symm p2 = p5 := rfl
  have b5 : B p5 = p2 := (Equiv.eq_symm_apply _).mp bi2.symm
  have b4 : B p4 = p5 := by
    have h := r1 p2
    rw [b2] at h
    rw [← Equiv.eq_symm_apply, bi2] at h
    exact h
  have bi5 : B.symm p5 = p4 := (Equiv.symm_apply_eq _).mpr b4.symm
  let p6 := A p3
  have a3 : A p3 = p6 := rfl
  have ai6 : A.symm p6 = p3 := (Equiv.symm_apply_eq _).mpr a3.symm
  let p7 := A.symm p3
  have ai3 : A.symm p3 = p7 := rfl
  have a7 : A p7 = p3 := (Equiv.eq_symm_apply _).mp ai3.symm
  have a6 : A p6 = p7 := by
    have h := r0 p3
    rw [a3] at h
    rw [← Equiv.eq_symm_apply, ai3] at h
    exact h
  let p8 := A p4
  have a4 : A p4 = p8 := rfl
  let p9 := A.symm p4
  have ai4 : A.symm p4 = p9 := rfl
  have a9 : A p9 = p4 := (Equiv.eq_symm_apply _).mp ai4.symm
  have a8 : A p8 = p9 := by
    have h := r0 p4
    rw [a4] at h
    rw [← Equiv.eq_symm_apply, ai4] at h
    exact h
  have ai9 : A.symm p9 = p8 := (Equiv.symm_apply_eq _).mpr a8.symm
  let p10 := A p5
  have a5 : A p5 = p10 := rfl
  have bi10 : B.symm p10 = p9 := by
    have h := r3 p1
    rw [a1, bi2, a5] at h
    rw [Equiv.symm_apply_eq, b1] at h
    rw [← Equiv.eq_symm_apply, ai0] at h
    rw [Equiv.symm_apply_eq, b2] at h
    rw [← Equiv.eq_symm_apply, ai4] at h
    exact h
  have b9 : B p9 = p10 := (Equiv.eq_symm_apply _).mp bi10.symm
  let p11 := A.symm p5
  have ai5 : A.symm p5 = p11 := rfl
  have a11 : A p11 = p5 := (Equiv.eq_symm_apply _).mp ai5.symm
  have a10 : A p10 = p11 := by
    have h := r0 p5
    rw [a5] at h
    rw [← Equiv.eq_symm_apply, ai5] at h
    exact h
  let p12 := B p6
  have b6 : B p6 = p12 := rfl
  have bi12 : B.symm p12 = p6 := (Equiv.symm_apply_eq _).mpr b6.symm
  let p13 := B.symm p6
  have bi6 : B.symm p6 = p13 := rfl
  have b13 : B p13 = p6 := (Equiv.eq_symm_apply _).mp bi6.symm
  have b12 : B p12 = p13 := by
    have h := r1 p6
    rw [b6] at h
    rw [← Equiv.eq_symm_apply, bi6] at h
    exact h
  let p14 := B p7
  have b7 : B p7 = p14 := rfl
  have a13 : A p13 = p14 := by
    have h := r3 o
    rw [a0, bi1, a3, bi6] at h
    rw [Equiv.symm_apply_eq, b0] at h
    rw [← Equiv.eq_symm_apply, ai3] at h
    rw [Equiv.symm_apply_eq, b7] at h
    exact h
  let p15 := B.symm p7
  have bi7 : B.symm p7 = p15 := rfl
  have b15 : B p15 = p7 := (Equiv.eq_symm_apply _).mp bi7.symm
  have b14 : B p14 = p15 := by
    have h := r1 p7
    rw [b7] at h
    rw [← Equiv.eq_symm_apply, bi7] at h
    exact h
  let p16 := B.symm p8
  have bi8 : B.symm p8 = p16 := rfl
  have b16 : B p16 = p8 := (Equiv.eq_symm_apply _).mp bi8.symm
  let p17 := B.symm p9
  have bi9 : B.symm p9 = p17 := rfl
  have b17 : B p17 = p9 := (Equiv.eq_symm_apply _).mp bi9.symm
  have b10 : B p10 = p17 := by
    have h := r1 p9
    rw [b9] at h
    rw [← Equiv.eq_symm_apply, bi9] at h
    exact h
  let p18 := A.symm p12
  have ai12 : A.symm p12 = p18 := rfl
  have a18 : A p18 = p12 := (Equiv.eq_symm_apply _).mp ai12.symm
  let p19 := A.symm p13
  have ai13 : A.symm p13 = p19 := rfl
  have a19 : A p19 = p13 := (Equiv.eq_symm_apply _).mp ai13.symm
  have a14 : A p14 = p19 := by
    have h := r0 p13
    rw [a13] at h
    rw [← Equiv.eq_symm_apply, ai13] at h
    exact h
  have ai19 : A.symm p19 = p14 := (Equiv.symm_apply_eq _).mpr a14.symm
  let p20 := A p16
  have a16 : A p16 = p20 := rfl
  let p21 := A.symm p16
  have ai16 : A.symm p16 = p21 := rfl
  have a21 : A p21 = p16 := (Equiv.eq_symm_apply _).mp ai16.symm
  have a20 : A p20 = p21 := by
    have h := r0 p16
    rw [a16] at h
    rw [← Equiv.eq_symm_apply, ai16] at h
    exact h
  let p22 := A p17
  have a17 : A p17 = p22 := rfl
  have b22 : B p22 = p19 := by
    have h := r4 p1
    rw [a1, b2, ai4, bi9, a17] at h
    rw [Equiv.symm_apply_eq, b1] at h
    rw [Equiv.symm_apply_eq, a0] at h
    rw [← Equiv.eq_symm_apply, bi1] at h
    rw [← Equiv.eq_symm_apply, ai3] at h
    rw [Equiv.symm_apply_eq, b7] at h
    rw [Equiv.symm_apply_eq, a14] at h
    exact h
  have bi19 : B.symm p19 = p22 := (Equiv.symm_apply_eq _).mpr b22.symm
  let p23 := A.symm p17
  have ai17 : A.symm p17 = p23 := rfl
  have a23 : A p23 = p17 := (Equiv.eq_symm_apply _).mp ai17.symm
  have a22 : A p22 = p23 := by
    have h := r0 p17
    rw [a17] at h
    rw [← Equiv.eq_symm_apply, ai17] at h
    exact h
  have ai23 : A.symm p23 = p22 := (Equiv.symm_apply_eq _).mpr a22.symm
  have b19 : B p19 = p23 := by
    have h := r2 p5
    rw [a5, b10, a17, b22, a19, b13, a6, b7, a14] at h
    rw [← Equiv.eq_symm_apply, bi5] at h
    rw [← Equiv.eq_symm_apply, ai4] at h
    rw [← Equiv.eq_symm_apply, bi9] at h
    rw [← Equiv.eq_symm_apply, ai17] at h
    exact h
  have a12 : A p12 = p15 := by
    have h := r3 p12
    rw [Equiv.symm_apply_eq, b12] at h
    rw [← Equiv.eq_symm_apply, ai13] at h
    rw [Equiv.symm_apply_eq, b19] at h
    rw [← Equiv.eq_symm_apply, ai23] at h
    rw [Equiv.symm_apply_eq, b22] at h
    rw [← Equiv.eq_symm_apply, ai19] at h
    rw [Equiv.symm_apply_eq, b14] at h
    exact h
  have ai15 : A.symm p15 = p12 := (Equiv.symm_apply_eq _).mpr a12.symm
  have a15 : A p15 = p18 := by
    have h := r0 p12
    rw [a12] at h
    rw [← Equiv.eq_symm_apply, ai12] at h
    exact h
  have b23 : B p23 = p22 := by
    have h := r1 p19
    rw [b19] at h
    rw [← Equiv.eq_symm_apply, bi19] at h
    exact h
  have bi22 : B.symm p22 = p23 := (Equiv.symm_apply_eq _).mpr b23.symm
  have b8 : B p8 = p11 := by
    have h := r2 p1
    rw [a1, b2, a4] at h
    rw [← Equiv.eq_symm_apply, bi1] at h
    rw [← Equiv.eq_symm_apply, ai3] at h
    rw [← Equiv.eq_symm_apply, bi7] at h
    rw [← Equiv.eq_symm_apply, ai15] at h
    rw [← Equiv.eq_symm_apply, bi12] at h
    rw [← Equiv.eq_symm_apply, ai6] at h
    rw [← Equiv.eq_symm_apply, bi3] at h
    rw [← Equiv.eq_symm_apply, ai0] at h
    rw [← Equiv.eq_symm_apply, bi2] at h
    rw [← Equiv.eq_symm_apply, ai5] at h
    exact h
  have b20 : B p20 = p18 := by
    have h := r4 p14
    rw [a14, b19, ai23, bi22, a23, b17, ai9, bi8, a16] at h
    rw [Equiv.symm_apply_eq, b14] at h
    rw [Equiv.symm_apply_eq, a15] at h
    exact h
  have b11 : B p11 = p16 := by
    have h := r1 p8
    rw [b8] at h
    rw [← Equiv.eq_symm_apply, bi8] at h
    exact h
  have b18 : B p18 = p21 := by
    have h := r2 p8
    rw [a8, b9, a10, b11, a16, b20, a18, b12, a13, b14, a15] at h
    rw [← Equiv.eq_symm_apply, bi8] at h
    rw [← Equiv.eq_symm_apply, ai16] at h
    exact h
  have bi20 : B.symm p20 = p21 := by
    have h := r3 p4
    rw [a4, bi8, a16] at h
    rw [Equiv.symm_apply_eq, b4] at h
    rw [← Equiv.eq_symm_apply, ai5] at h
    rw [Equiv.symm_apply_eq, b11] at h
    rw [← Equiv.eq_symm_apply, ai16] at h
    exact h
  have b21 : B p21 = p20 := (Equiv.eq_symm_apply _).mp bi20.symm
  let f : Fin 24 → V := ![o, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11,
    p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23]
  refine ⟨f, rfl, ?_⟩
  intro i
  fin_cases i
  · exact ⟨1, 3, a0, b0⟩
  · exact ⟨2, 0, a1, b1⟩
  · exact ⟨0, 4, a2, b2⟩
  · exact ⟨6, 1, a3, b3⟩
  · exact ⟨8, 5, a4, b4⟩
  · exact ⟨10, 2, a5, b5⟩
  · exact ⟨7, 12, a6, b6⟩
  · exact ⟨3, 14, a7, b7⟩
  · exact ⟨9, 11, a8, b8⟩
  · exact ⟨4, 10, a9, b9⟩
  · exact ⟨11, 17, a10, b10⟩
  · exact ⟨5, 16, a11, b11⟩
  · exact ⟨15, 13, a12, b12⟩
  · exact ⟨14, 6, a13, b13⟩
  · exact ⟨19, 15, a14, b14⟩
  · exact ⟨18, 7, a15, b15⟩
  · exact ⟨20, 8, a16, b16⟩
  · exact ⟨22, 9, a17, b17⟩
  · exact ⟨12, 21, a18, b18⟩
  · exact ⟨13, 23, a19, b19⟩
  · exact ⟨21, 18, a20, b20⟩
  · exact ⟨16, 20, a21, b21⟩
  · exact ⟨23, 19, a22, b22⟩
  · exact ⟨17, 22, a23, b23⟩

/-! ## The upper bound on the order -/

section

variable {G : Type*} [Group G] {a b : G}

lemma table_action (h : Relations a b) {V : Type*} [MulAction G V] (o : V)
    (ho : (a*b)⁻¹ • o = o) :
    ∃ f : Fin 24 → V, f 0 = o ∧ ∀ i, ∃ j k, a⁻¹ • f i = f j ∧ b⁻¹ • f i = f k := by
  have fix {g : G} (hg : g = 1) (v : V) : g⁻¹ • v = v := by
    rw [hg, inv_one, one_smul]
  refine orbit_table (MulAction.toPerm a⁻¹) (MulAction.toPerm b⁻¹) o ?_ ?_ ?_ ?_ ?_ ?_
  · intro z
    simpa only [MulAction.toPerm_apply, pow_succ, pow_zero, one_mul, mul_inv_rev, mul_smul]
      using fix h.fst z
  · intro z
    simpa only [MulAction.toPerm_apply, pow_succ, pow_zero, one_mul, mul_inv_rev, mul_smul]
      using fix h.snd z
  · intro z
    simpa only [MulAction.toPerm_apply, pow_succ, pow_zero, one_mul, mul_inv_rev, mul_smul]
      using fix h.seven z
  · intro z
    simpa only [MulAction.toPerm_apply, MulAction.toPerm_symm_apply, pow_succ, pow_zero,
      one_mul, mul_inv_rev, inv_inv, mul_smul] using fix h.four z
  · intro z
    simpa only [MulAction.toPerm_apply, MulAction.toPerm_symm_apply, pow_succ, pow_zero,
      one_mul, mul_inv_rev, inv_inv, mul_smul] using fix h.three z
  · simpa only [MulAction.toPerm_apply, mul_inv_rev, mul_smul] using ho

end

section

variable {G : Type*} [Group G] {a b : G}

lemma bounded_orbit (h : Relations a b) (genAB : Subgroup.closure {a,b} = ⊤)
    {V : Type*} [MulAction G V] (o : V) (ho : (a*b)⁻¹ • o = o) :
    ∃ f : Fin 24 → V, ∀ g : G, g • o ∈ range f := by
  obtain ⟨f, hf, t⟩ := table_action h o ho
  have step (s : G) (hs : s ∈ ({a,b} : Set G)) {v : V} (hv : v ∈ range f) :
      s⁻¹ • v ∈ range f := by
    obtain ⟨i, rfl⟩ := hv
    obtain ⟨j, k, hj, hk⟩ := t i
    rcases hs with rfl | hs
    · exact ⟨j, hj.symm⟩
    · rw [mem_singleton_iff.mp hs]
      exact ⟨k, hk.symm⟩
  refine ⟨f, fun g => ?_⟩
  have hg : g ∈ Subgroup.closure {a,b} := genAB.symm ▸ Subgroup.mem_top _
  induction hg using Subgroup.closure_induction_left with
  | one => rw [one_smul]; exact ⟨0,hf⟩
  | inv_mul_cancel s hs g _ ih => rw [mul_smul]; exact step s hs ih
  | mul_left s hs g _ ih =>
    have e : s^3 = 1 := by
      rcases hs with rfl | hs
      · exact h.fst
      · rw [mem_singleton_iff.mp hs, h.snd]
    have eq : s⁻¹ * s⁻¹ = s := by rw [← mul_inv_rev, ← cube_inv e, inv_inv]
    have h' := step s hs (step s hs ih)
    rwa [← mul_smul, eq, ← mul_smul] at h'

lemma order_bound (h : Relations a b) (genAB : Subgroup.closure {a,b} = ⊤) :
    Finite G ∧ Nat.card G ≤ 168 := by
  let H := Subgroup.zpowers (a*b)
  let o : G ⧸ H := QuotientGroup.mk 1
  have ho : (a*b)⁻¹ • o = o := by
    change (QuotientGroup.mk ((a*b)⁻¹ * 1) : G ⧸ H) = QuotientGroup.mk 1
    rw [mul_one]
    have hi : (a*b)⁻¹ ∈ H := H.inv_mem (Subgroup.mem_zpowers _)
    simpa only [one_mul] using QuotientGroup.mk_mul_of_mem (1 : G) hi
  obtain ⟨f, hf⟩ := bounded_orbit h genAB o ho
  have surj : Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have he := hf g
    change (QuotientGroup.mk (g * 1) : G ⧸ H) ∈ range f at he
    rwa [mul_one] at he
  have _ := Finite.of_surjective f surj
  have hb := Nat.card_le_card_of_surjective f surj
  rw [Nat.card_fin] at hb
  have hc := orderOf_dvd_iff_pow_eq_one.mpr h.seven
  have eq : Nat.card G = Nat.card (G ⧸ H) * orderOf (a*b) := by
    rw [← H.index_mul_card, Subgroup.index_eq_card, Nat.card_zpowers]
  rw [eq]
  refine ⟨?_, Nat.mul_le_mul hb (Nat.le_of_dvd (by decide : 0 < 7) hc)⟩
  refine (Nat.card_pos_iff.mp ?_).2
  rw [eq]
  exact Nat.mul_pos Nat.card_pos (Nat.pos_of_dvd_of_pos hc (by decide))

end

/-! ## The lower bound for every nontrivial image -/

section

variable {G : Type*} [Group G] {a b : G}

lemma Relations.ab_one (h : Relations a b) (he : a*b = 1) : a = 1 := by
  have e := h.four
  rw [inv_eq_of_mul_eq_one_left he, ← pow_two, ← pow_mul] at e
  have d3 := orderOf_dvd_iff_pow_eq_one.mpr h.fst
  have d8 := orderOf_dvd_iff_pow_eq_one.mpr e
  have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp d3
  apply orderOf_eq_one_iff.mp
  rcases this with ht | ht
  · exact ht
  · rw [ht] at d8
    exact (by decide : ¬ 3 ∣ 2*4) d8 |>.elim

lemma Relations.ne_seven (h : Relations a b) (ha : a ≠ 1) : orderOf (a*b) = 7 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact orderOf_eq_prime h.seven (fun e => ha (h.ab_one e))

lemma Relations.even (h : Relations a b) (ha : a ≠ 1) [Finite G] : 2 ∣ Nat.card G := by
  have hn : a*b⁻¹ ≠ 1 := by
    intro he
    have hab := mul_inv_eq_one.mp he
    have d := h.ne_seven ha
    have h6 : (a*b)^3 = 1 := by rw [← hab, ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul, h.fst, one_pow]
    have dd := orderOf_dvd_iff_pow_eq_one.mpr h6
    rw [d] at dd
    exact (by decide : ¬7 ∣ 3) dd
  have d := orderOf_dvd_iff_pow_eq_one.mpr h.four
  have hn' := mt orderOf_eq_one_iff.mp hn
  have hp := Nat.pos_of_dvd_of_pos d (by decide)
  have hu := Nat.le_of_dvd (by decide : 0 < 4) d
  apply dvd_trans _ (orderOf_dvd_natCard (a*b⁻¹))
  have r : orderOf (a*b⁻¹) = 2 ∨ orderOf (a*b⁻¹) = 3 ∨ orderOf (a*b⁻¹) = 4 := by omega
  rcases r with r | r | r
  · rw [r]
  · rw [r] at d
    exact (by decide : ¬3 ∣ 4) d |>.elim
  · rw [r]; decide

end

section

variable {G : Type*} [Group G] {a b : G}

lemma only_one {s i : ℕ} (h : s ∣ i) (hi : i = 6 ∨ i = 12 ∨ i = 18)
    (hs : s ≡ 1 [MOD 7]) : s = 1 := by
  have hle := Nat.le_of_dvd (by omega : 0 < i) h
  change s % 7 = 1 % 7 at hs
  have ht : s = 1 ∨ s = 8 ∨ s = 15 := by omega
  rcases ht with rfl | rfl | rfl <;> omega

/-- The same lower bound will apply in every nontrivial quotient. -/
lemma lower_bound [Finite G] (h : Relations a b) (ha : a ≠ 1) : 168 ≤ Nat.card G := by
  by_contra! hlt
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let H := Subgroup.zpowers (a*b)
  have h7 : Nat.card H = 7 := (Nat.card_zpowers _).trans (h.ne_seven ha)
  have hc := H.index_mul_card
  rw [h7] at hc
  have hpos : 0 < Nat.card G := Nat.card_pos
  have h3 := orderOf_eq_prime h.fst ha
  have hd := orderOf_dvd_natCard a
  rw [h3] at hd
  have h2 := h.even ha
  have hi : H.index = 6 ∨ H.index = 12 ∨ H.index = 18 := by omega
  have hp : IsPGroup 7 H := IsPGroup.of_card (n := 1) (by rw [h7, pow_one])
  let P : Sylow 7 G := hp.toSylow (by omega)
  have h1 : Nat.card (Sylow 7 G) = 1 :=
    only_one P.card_dvd_index hi (card_sylow_modEq_one _ _)
  have _ : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.mp h1).1
  have _ : H.Normal := P.normal_of_subsingleton
  have hq := h.map (QuotientGroup.mk' H)
  have he : QuotientGroup.mk' H a * QuotientGroup.mk' H b = 1 := by
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  have hm : a ∈ H := (QuotientGroup.eq_one_iff _).mp (hq.ab_one he)
  have bad := H.orderOf_dvd_natCard hm
  rw [h3, h7] at bad
  exact (by decide : ¬3 ∣ 7) bad

end

/-! ## Order and simplicity of the subgroup -/

section

variable {G : Type*} [Group G] {a b : G}

lemma kill_second (h : Relations a b) (ha : a = 1) : b = 1 := by
  have he := h.seven
  rw [ha, one_mul, show 7 = 3*2+1 from rfl, pow_succ, pow_mul, h.snd, one_pow,
    one_mul] at he
  exact he

lemma exact_order (h : Relations a b) (ha : a ≠ 1) (hg : Subgroup.closure {a,b} = ⊤) :
    Nat.card G = 168 ∧ IsSimpleGroup G := by
  obtain ⟨hfin, hu⟩ := order_bound h hg
  have eq := le_antisymm hu (lower_bound h ha)
  refine ⟨eq, (isSimpleGroup_iff G).mpr ⟨⟨⟨a,1,ha⟩⟩, ?_⟩⟩
  intro N hN
  have hq := h.map (QuotientGroup.mk' N)
  by_cases hx : QuotientGroup.mk' N a = 1
  · right
    have hy := kill_second hq hx
    apply top_unique
    rw [← hg, Subgroup.closure_le]
    exact pair_subset_iff.mpr ⟨(QuotientGroup.eq_one_iff _).mp hx,
      (QuotientGroup.eq_one_iff _).mp hy⟩
  · left
    have hl := lower_bound hq hx
    have hc := N.index_mul_card
    rw [Subgroup.index_eq_card, eq] at hc
    have hm := Nat.mul_le_mul_right (Nat.card N) hl
    rw [hc] at hm
    have : 0 < Nat.card N := Nat.card_pos
    exact Subgroup.card_eq_one.mp (by omega)

lemma pass_to_subgroup (h : Relations a b) (ha : a ≠ 1) :
    Nat.card (Subgroup.closure {a,b}) = 168 ∧ IsSimpleGroup (Subgroup.closure {a,b}) := by
  let H := Subgroup.closure ({a,b} : Set G)
  let x : H := ⟨a, Subgroup.subset_closure (by simp)⟩
  let y : H := ⟨b, Subgroup.subset_closure (by simp)⟩
  have hrels : Relations x y :=
    ⟨Subtype.ext h.fst, Subtype.ext h.snd, Subtype.ext h.seven,
      Subtype.ext h.four, Subtype.ext h.three⟩
  apply exact_order hrels (fun e => ha (congrArg Subtype.val e))
  apply Subgroup.map_subtype_inj.mp
  rw [MonoidHom.map_closure, Set.image_pair]
  change H = Subgroup.map H.subtype ⊤
  ext z
  constructor
  · intro hz
    exact ⟨⟨z,hz⟩, Subgroup.mem_top _, rfl⟩
  · rintro ⟨w, _, rfl⟩
    exact w.2

end

end

end OMA.S_mo_338961

open OMA.S_mo_338961

theorem OMA.solution : type_of% @OMA.S_mo_338961.main := by
  refine ⟨⟨twist, twist_spec⟩, fun T ht => ?_⟩
  rw [unique_twists T ht]
  exact pass_to_subgroup checked_relations nontrivial_action
