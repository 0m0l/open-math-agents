import OMAStatements.S_mo_160482
import Mathlib
-- Upstream: lefttosolve statements/mo-160482.lean (declaration OMA.S_mo_160482.main)
-- Credit: @TataSatyaPratheek
-- Idea: soundness by induction on derivations; completeness via the Lindenbaum–Tarski matrix: formulas modulo
-- the Leibniz congruence (agreement of derivability in every context), which is reduced by construction and
-- whose designated set is exactly the derivable formulas (Blok–Pigozzi style reduced matrix semantics).

namespace OMA.Sol160482
open OMA.S_mo_160482

/-- the term matrix -/
def T0 (s4 : Bool) : MatrixModel where
  A := F
  pred := F.atom
  N := F.neg
  I := F.arr
  B := F.box
  U := F.univ
  D := Der s4

theorem val_T0 (s4 : Bool) (p : F) : val (T0 s4) p = p := by
  induction p with
  | atom k l => rfl
  | neg p ih => show F.neg (val (T0 s4) p) = _; rw [ih]
  | arr p q ihp ihq => show F.arr (val (T0 s4) p) (val (T0 s4) q) = _; rw [ihp, ihq]
  | box p ih => show F.box (val (T0 s4) p) = _; rw [ih]
  | univ x p ih => show F.univ x (val (T0 s4) p) = _; rw [ih]

def leib (s4 : Bool) (a b : F) : Prop :=
  ∀ c : List Frame, Der s4 (run (T0 s4) c a) ↔ Der s4 (run (T0 s4) c b)

def setoid (s4 : Bool) : Setoid F where
  r := leib s4
  iseqv := ⟨fun _ _ => Iff.rfl, fun h c => (h c).symm, fun h1 h2 c => (h1 c).trans (h2 c)⟩

theorem leib_frame (s4 : Bool) {a b : F} (h : leib s4 a b) (f : Frame) :
    leib s4 (act (T0 s4) a f) (act (T0 s4) b f) := fun c => h (f :: c)

theorem leib_neg (s4 : Bool) {a b : F} (h : leib s4 a b) : leib s4 (F.neg a) (F.neg b) :=
  leib_frame s4 h .n
theorem leib_box (s4 : Bool) {a b : F} (h : leib s4 a b) : leib s4 (F.box a) (F.box b) :=
  leib_frame s4 h .b
theorem leib_univ (s4 : Bool) (x : Nat) {a b : F} (h : leib s4 a b) :
    leib s4 (F.univ x a) (F.univ x b) :=
  leib_frame s4 h (.u x)
theorem leib_arr (s4 : Bool) {a b a' b' : F} (h : leib s4 a b) (h' : leib s4 a' b') :
    leib s4 (F.arr a a') (F.arr b b') := by
  have h1 : leib s4 (F.arr a a') (F.arr b a') := by
    have := leib_frame s4 h (.left a')
    change leib s4 (F.arr a (val (T0 s4) a')) (F.arr b (val (T0 s4) a')) at this
    rwa [val_T0] at this
  have h2 : leib s4 (F.arr b a') (F.arr b b') := by
    have := leib_frame s4 h' (.right b)
    change leib s4 (F.arr (val (T0 s4) b) a') (F.arr (val (T0 s4) b) b') at this
    rwa [val_T0] at this
  exact fun c => (h1 c).trans (h2 c)

/-- the reduced Lindenbaum matrix -/
def QM (s4 : Bool) : MatrixModel where
  A := Quotient (setoid s4)
  pred k l := ⟦F.atom k l⟧
  N := Quotient.map F.neg (fun _ _ h => leib_neg s4 h)
  I := Quotient.map₂ F.arr (fun _ _ h _ _ h' => leib_arr s4 h h')
  B := Quotient.map F.box (fun _ _ h => leib_box s4 h)
  U x := Quotient.map (F.univ x) (fun _ _ h => leib_univ s4 x h)
  D := Quotient.lift (fun a => Der s4 a) (fun _ _ h => propext (h []))

theorem val_QM (s4 : Bool) (p : F) : val (QM s4) p = (⟦p⟧ : Quotient (setoid s4)) := by
  induction p with
  | atom k l => rfl
  | neg p ih => show (QM s4).N (val (QM s4) p) = _; rw [ih]; rfl
  | arr p q ihp ihq => show (QM s4).I (val (QM s4) p) (val (QM s4) q) = _; rw [ihp, ihq]; rfl
  | box p ih => show (QM s4).B (val (QM s4) p) = _; rw [ih]; rfl
  | univ x p ih => show (QM s4).U x (val (QM s4) p) = _; rw [ih]; rfl

theorem run_QM (s4 : Bool) (c : List Frame) (a : F) :
    run (QM s4) c (⟦a⟧ : Quotient (setoid s4)) = ⟦run (T0 s4) c a⟧ := by
  induction c generalizing a with
  | nil => rfl
  | cons f c ih =>
    have hact : act (QM s4) (⟦a⟧ : Quotient (setoid s4)) f = ⟦act (T0 s4) a f⟧ := by
      cases f with
      | n => rfl
      | b => rfl
      | u x => rfl
      | left q =>
        show (QM s4).I ⟦a⟧ (val (QM s4) q) = ⟦F.arr a (val (T0 s4) q)⟧
        rw [val_QM, val_T0]; rfl
      | right p =>
        show (QM s4).I (val (QM s4) p) ⟦a⟧ = ⟦F.arr (val (T0 s4) p) a⟧
        rw [val_QM, val_T0]; rfl
    show run (QM s4) c (act (QM s4) ⟦a⟧ f) = ⟦run (T0 s4) c (act (T0 s4) a f)⟧
    rw [hact]
    exact ih (act (T0 s4) a f)

theorem D_QM (s4 : Bool) (a : F) : (QM s4).D (⟦a⟧ : Quotient (setoid s4)) ↔ Der s4 a := Iff.rfl

end OMA.Sol160482

open OMA.S_mo_160482 OMA.Sol160482 in
theorem OMA.solution : type_of% @OMA.S_mo_160482.main := by
  intro s4 p
  constructor
  · intro hp M hM _
    obtain ⟨hax, hmp, hnec, hgen⟩ := hM
    induction hp with
    | ax h => exact hax _ h
    | mp _ _ ih1 ih2 => exact hmp _ _ ih1 ih2
    | nec _ ih => exact hnec _ ih
    | gen x _ ih => exact hgen x _ ih
  · intro h
    have hadm : admissible s4 (QM s4) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q hq
        rw [val_QM]
        exact Der.ax hq
      · intro a b
        induction a using Quotient.inductionOn
        induction b using Quotient.inductionOn
        exact fun h1 h2 => Der.mp h1 h2
      · intro a
        induction a using Quotient.inductionOn
        exact fun h1 => Der.nec h1
      · intro x a
        induction a using Quotient.inductionOn
        exact fun h1 => Der.gen x h1
    have hred : reduced (QM s4) := by
      intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      intro hab
      apply Quotient.sound
      intro c
      have := hab c
      rwa [run_QM, run_QM] at this
    have := h (QM s4) hadm hred
    rwa [val_QM] at this
