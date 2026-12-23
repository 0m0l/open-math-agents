import OMAStatements.S_mo_51906
import Mathlib

namespace OMA.MO51906

open OMA.S_mo_51906

open OMA.S_mo_51906

def nsmR {R : Type} [CommRing R] (M : RMod R) : ℕ → M.carrier → M.carrier
  | 0, _ => M.zero
  | n + 1, a => M.add (nsmR M n a) a

def zsmR {R : Type} [CommRing R] (M : RMod R) : ℤ → M.carrier → M.carrier
  | Int.ofNat n, a => nsmR M n a
  | Int.negSucc n, a => M.neg (nsmR M (n + 1) a)

instance instACGm {R : Type} [CommRing R] (M : RMod R) : AddCommGroup M.carrier where
  add := M.add
  add_assoc := M.add_assoc
  zero := M.zero
  zero_add := M.zero_add
  add_zero := M.add_zero
  nsmul := nsmR M
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  neg := M.neg
  zsmul := zsmR M
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := fun a => (M.add_comm (M.neg a) a).trans (M.add_neg_cancel a)
  add_comm := M.add_comm

theorem gen_map_zero {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (h : ∀ a b, f (a + b) = f a + f b) : f 0 = 0 := by
  have h0 : f 0 + f 0 = f 0 + 0 := by rw [add_zero, ← h, add_zero]
  exact add_left_cancel h0

theorem gen_map_neg {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (h : ∀ a b, f (a + b) = f a + f b) (a : A) : f (-a) = -f a := by
  have h1 : f a + f (-a) = 0 := by rw [← h, add_neg_cancel, gen_map_zero f h]
  exact eq_neg_of_add_eq_zero_right h1

theorem rlin_zero {R : Type} [CommRing R] (M N : RMod R) (f : M.carrier → N.carrier)
    (h : ∀ a b, f (M.add a b) = N.add (f a) (f b)) : f M.zero = N.zero :=
  gen_map_zero f h

theorem rlin_neg {R : Type} [CommRing R] (M N : RMod R) (f : M.carrier → N.carrier)
    (h : ∀ a b, f (M.add a b) = N.add (f a) (f b)) (a : M.carrier) :
    f (M.neg a) = N.neg (f a) :=
  gen_map_neg f h a

theorem rsmul_zero {R : Type} [CommRing R] (M : RMod R) (r : R) :
    M.smul r M.zero = M.zero :=
  gen_map_zero (fun a => M.smul r a) (M.smul_add r)

theorem radd4 {R : Type} [CommRing R] (M : RMod R) (a b c e : M.carrier) :
    M.add (M.add a b) (M.add c e) = M.add (M.add a c) (M.add b e) :=
  add_add_add_comm a b c e

theorem modSum_append {R : Type} [CommRing R] (M : RMod R) (l1 l2 : List M.carrier) :
    modSum M (l1 ++ l2) = M.add (modSum M l1) (modSum M l2) := by
  induction l1 with
  | nil =>
    show modSum M l2 = M.add M.zero (modSum M l2)
    exact (M.zero_add _).symm
  | cons a l ih =>
    show M.add a (modSum M (l ++ l2)) = M.add (M.add a (modSum M l)) (modSum M l2)
    rw [ih, M.add_assoc]

theorem decomp_smul {R : Type} [CommRing R] (B : BigradedAlg R) (r : R)
    (l : List (B.alg.toMod.carrier × B.alg.toMod.carrier)) :
    B.alg.toMod.smul r (modSum B.alg.toMod (l.map (fun p => B.alg.mul p.1 p.2))) =
      modSum B.alg.toMod
        ((l.map (fun p => (B.alg.toMod.smul r p.1, p.2))).map (fun p => B.alg.mul p.1 p.2)) := by
  induction l with
  | nil =>
    show B.alg.toMod.smul r B.alg.toMod.zero = B.alg.toMod.zero
    exact rsmul_zero B.alg.toMod r
  | cons p l ih =>
    show B.alg.toMod.smul r
        (B.alg.toMod.add (B.alg.mul p.1 p.2) (modSum B.alg.toMod (l.map _))) =
      B.alg.toMod.add (B.alg.mul (B.alg.toMod.smul r p.1) p.2)
        (modSum B.alg.toMod ((l.map _).map _))
    rw [B.alg.toMod.smul_add, ih, B.alg.smul_mul_assoc]

theorem dvb_of_data {R : Type} [CommRing R] (A1 B1 C1 A2 B2 C2 : RMod R)
    (d : DVBMorphData A1 B1 C1 A2 B2 C2)
    (F : A1.carrier × B1.carrier × C1.carrier → A2.carrier × B2.carrier × C2.carrier)
    (hF : ∀ x, F x = evalDVBMorph d x) : IsDVBMorph A1 B1 C1 A2 B2 C2 d.fA d.fB F := by
  have fB0 : d.fB B1.zero = B2.zero := rlin_zero B1 B2 d.fB d.fB_lin.1
  have fA0 : d.fA A1.zero = A2.zero := rlin_zero A1 A2 d.fA d.fA_lin.1
  have fC0 : d.fC C1.zero = C2.zero := rlin_zero C1 C2 d.fC d.fC_lin.1
  have tw0r : ∀ a, d.twist a B1.zero = C2.zero := fun a =>
    rlin_zero B1 C2 (fun b => d.twist a b) (d.twist_bilin.2.2.1 a)
  have tw0l : ∀ b, d.twist A1.zero b = C2.zero := fun b =>
    rlin_zero A1 C2 (fun a => d.twist a b) (fun a1 a2 => d.twist_bilin.1 a1 a2 b)
  refine ⟨fun x => ?_, fun x => ?_, fun a => ?_, fun x y hxy => ?_, fun r x => ?_,
    fun b => ?_, fun x y hxy => ?_, fun r x => ?_⟩
  · exact congrArg (fun p : A2.carrier × B2.carrier × C2.carrier => p.1) (hF x)
  · exact congrArg (fun p : A2.carrier × B2.carrier × C2.carrier => p.2.1) (hF x)
  · rw [hF]
    show (d.fA a, d.fB B1.zero, C2.add (d.fC C1.zero) (d.twist a B1.zero)) =
      (d.fA a, B2.zero, C2.zero)
    rw [fB0, fC0, tw0r, C2.zero_add]
  · rw [hF, hF, hF]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact d.fB_lin.1 x.2.1 y.2.1
    · show C2.add (d.fC (C1.add x.2.2 y.2.2)) (d.twist x.1 (B1.add x.2.1 y.2.1)) =
        C2.add (C2.add (d.fC x.2.2) (d.twist x.1 x.2.1))
          (C2.add (d.fC y.2.2) (d.twist y.1 y.2.1))
      rw [d.fC_lin.1, d.twist_bilin.2.2.1, ← hxy]
      exact radd4 C2 _ _ _ _
  · rw [hF, hF]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact d.fB_lin.2 r x.2.1
    · show C2.add (d.fC (C1.smul r x.2.2)) (d.twist x.1 (B1.smul r x.2.1)) =
        C2.smul r (C2.add (d.fC x.2.2) (d.twist x.1 x.2.1))
      rw [d.fC_lin.2, d.twist_bilin.2.2.2, C2.smul_add]
  · rw [hF]
    show (d.fA A1.zero, d.fB b, C2.add (d.fC C1.zero) (d.twist A1.zero b)) =
      (A2.zero, d.fB b, C2.zero)
    rw [fA0, fC0, tw0l, C2.zero_add]
  · rw [hF, hF, hF]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · exact d.fA_lin.1 x.1 y.1
    · show C2.add (d.fC (C1.add x.2.2 y.2.2)) (d.twist (A1.add x.1 y.1) x.2.1) =
        C2.add (C2.add (d.fC x.2.2) (d.twist x.1 x.2.1))
          (C2.add (d.fC y.2.2) (d.twist y.1 y.2.1))
      rw [d.fC_lin.1, d.twist_bilin.1, ← hxy]
      exact radd4 C2 _ _ _ _
  · rw [hF, hF]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · exact d.fA_lin.2 r x.1
    · show C2.add (d.fC (C1.smul r x.2.2)) (d.twist (A1.smul r x.1) x.2.1) =
        C2.smul r (C2.add (d.fC x.2.2) (d.twist x.1 x.2.1))
      rw [d.fC_lin.2, d.twist_bilin.2.1, C2.smul_add]

theorem data_of_dvb {R : Type} [CommRing R] (A1 B1 C1 A2 B2 C2 : RMod R)
    (fA : A1.carrier → A2.carrier) (fB : B1.carrier → B2.carrier)
    (F : A1.carrier × B1.carrier × C1.carrier → A2.carrier × B2.carrier × C2.carrier)
    (h : IsDVBMorph A1 B1 C1 A2 B2 C2 fA fB F) :
    ∃ d : DVBMorphData A1 B1 C1 A2 B2 C2,
      d.fA = fA ∧ d.fB = fB ∧ ∀ x, F x = evalDVBMorph d x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have g4 : ∀ a b b' c c', (F (a, B1.add b b', C1.add c c')).2.2 =
      C2.add (F (a, b, c)).2.2 (F (a, b', c')).2.2 := fun a b b' c c' =>
    congrArg (fun p : A2.carrier × B2.carrier × C2.carrier => p.2.2)
      (h4 (a, b, c) (a, b', c') rfl)
  have g5 : ∀ r a b c, (F (a, B1.smul r b, C1.smul r c)).2.2 =
      C2.smul r (F (a, b, c)).2.2 := fun r a b c =>
    congrArg (fun p : A2.carrier × B2.carrier × C2.carrier => p.2.2) (h5 r (a, b, c))
  have g7 : ∀ a a' b c c', (F (A1.add a a', b, C1.add c c')).2.2 =
      C2.add (F (a, b, c)).2.2 (F (a', b, c')).2.2 := fun a a' b c c' =>
    congrArg (fun p : A2.carrier × B2.carrier × C2.carrier => p.2.2)
      (h7 (a, b, c) (a', b, c') rfl)
  have g8 : ∀ r a b c, (F (A1.smul r a, b, C1.smul r c)).2.2 =
      C2.smul r (F (a, b, c)).2.2 := fun r a b c =>
    congrArg (fun p : A2.carrier × B2.carrier × C2.carrier => p.2.2) (h8 r (a, b, c))
  have g3 : ∀ a, (F (a, B1.zero, C1.zero)).2.2 = C2.zero := fun a =>
    congrArg (fun p : A2.carrier × B2.carrier × C2.carrier => p.2.2) (h3 a)
  have fA_add : ∀ a a', fA (A1.add a a') = A2.add (fA a) (fA a') := by
    intro a a'
    have e : (F (A1.add a a', B1.zero, C1.add C1.zero C1.zero)).1 =
        A2.add (F (a, B1.zero, C1.zero)).1 (F (a', B1.zero, C1.zero)).1 :=
      congrArg (fun p : A2.carrier × B2.carrier × C2.carrier => p.1)
        (h7 (a, B1.zero, C1.zero) (a', B1.zero, C1.zero) rfl)
    have k1 : (F (A1.add a a', B1.zero, C1.add C1.zero C1.zero)).1 = fA (A1.add a a') := h1 _
    have k2 : (F (a, B1.zero, C1.zero)).1 = fA a := h1 _
    have k3 : (F (a', B1.zero, C1.zero)).1 = fA a' := h1 _
    rw [k1, k2, k3] at e
    exact e
  have fA_smul : ∀ r a, fA (A1.smul r a) = A2.smul r (fA a) := by
    intro r a
    have e : (F (A1.smul r a, B1.zero, C1.smul r C1.zero)).1 =
        A2.smul r (F (a, B1.zero, C1.zero)).1 :=
      congrArg (fun p : A2.carrier × B2.carrier × C2.carrier => p.1)
        (h8 r (a, B1.zero, C1.zero))
    have k1 : (F (A1.smul r a, B1.zero, C1.smul r C1.zero)).1 = fA (A1.smul r a) := h1 _
    have k2 : (F (a, B1.zero, C1.zero)).1 = fA a := h1 _
    rw [k1, k2] at e
    exact e
  have fB_add : ∀ b b', fB (B1.add b b') = B2.add (fB b) (fB b') := by
    intro b b'
    have e : (F (A1.zero, B1.add b b', C1.add C1.zero C1.zero)).2.1 =
        B2.add (F (A1.zero, b, C1.zero)).2.1 (F (A1.zero, b', C1.zero)).2.1 :=
      congrArg (fun p : A2.carrier × B2.carrier × C2.carrier => p.2.1)
        (h4 (A1.zero, b, C1.zero) (A1.zero, b', C1.zero) rfl)
    have k1 : (F (A1.zero, B1.add b b', C1.add C1.zero C1.zero)).2.1 = fB (B1.add b b') :=
      h2 _
    have k2 : (F (A1.zero, b, C1.zero)).2.1 = fB b := h2 _
    have k3 : (F (A1.zero, b', C1.zero)).2.1 = fB b' := h2 _
    rw [k1, k2, k3] at e
    exact e
  have fB_smul : ∀ r b, fB (B1.smul r b) = B2.smul r (fB b) := by
    intro r b
    have e : (F (A1.zero, B1.smul r b, C1.smul r C1.zero)).2.1 =
        B2.smul r (F (A1.zero, b, C1.zero)).2.1 :=
      congrArg (fun p : A2.carrier × B2.carrier × C2.carrier => p.2.1)
        (h5 r (A1.zero, b, C1.zero))
    have k1 : (F (A1.zero, B1.smul r b, C1.smul r C1.zero)).2.1 = fB (B1.smul r b) := h2 _
    have k2 : (F (A1.zero, b, C1.zero)).2.1 = fB b := h2 _
    rw [k1, k2] at e
    exact e
  have fC_add : ∀ c c', (F (A1.zero, B1.zero, C1.add c c')).2.2 =
      C2.add (F (A1.zero, B1.zero, c)).2.2 (F (A1.zero, B1.zero, c')).2.2 := by
    intro c c'
    have e := g4 A1.zero B1.zero B1.zero c c'
    rw [B1.zero_add] at e
    exact e
  have fC_smul : ∀ r c, (F (A1.zero, B1.zero, C1.smul r c)).2.2 =
      C2.smul r (F (A1.zero, B1.zero, c)).2.2 := by
    intro r c
    have e := g5 r A1.zero B1.zero c
    rw [rsmul_zero B1 r] at e
    exact e
  have tw1 : ∀ a1 a2 b, (F (A1.add a1 a2, b, C1.zero)).2.2 =
      C2.add (F (a1, b, C1.zero)).2.2 (F (a2, b, C1.zero)).2.2 := by
    intro a1 a2 b
    have e := g7 a1 a2 b C1.zero C1.zero
    rw [C1.zero_add] at e
    exact e
  have tw2 : ∀ r a b, (F (A1.smul r a, b, C1.zero)).2.2 =
      C2.smul r (F (a, b, C1.zero)).2.2 := by
    intro r a b
    have e := g8 r a b C1.zero
    rw [rsmul_zero C1 r] at e
    exact e
  have tw3 : ∀ a b1 b2, (F (a, B1.add b1 b2, C1.zero)).2.2 =
      C2.add (F (a, b1, C1.zero)).2.2 (F (a, b2, C1.zero)).2.2 := by
    intro a b1 b2
    have e := g4 a b1 b2 C1.zero C1.zero
    rw [C1.zero_add] at e
    exact e
  have tw4 : ∀ r a b, (F (a, B1.smul r b, C1.zero)).2.2 =
      C2.smul r (F (a, b, C1.zero)).2.2 := by
    intro r a b
    have e := g5 r a b C1.zero
    rw [rsmul_zero C1 r] at e
    exact e
  have key : ∀ a b c, (F (a, b, c)).2.2 =
      C2.add (F (A1.zero, B1.zero, c)).2.2 (F (a, b, C1.zero)).2.2 := by
    intro a b c
    have k1 := g4 a B1.zero b c C1.zero
    rw [B1.zero_add, C1.add_zero] at k1
    have k2 := g7 A1.zero a B1.zero c C1.zero
    rw [A1.zero_add, C1.add_zero, g3 a, C2.add_zero] at k2
    rw [k1, k2]
  exact ⟨⟨fA, fB, fun c => (F (A1.zero, B1.zero, c)).2.2, fun a b => (F (a, b, C1.zero)).2.2,
    ⟨fA_add, fA_smul⟩, ⟨fB_add, fB_smul⟩, ⟨fC_add, fC_smul⟩, ⟨tw1, tw2, tw3, tw4⟩⟩, rfl, rfl,
    fun x => Prod.ext (h1 x) (Prod.ext (h2 x) (key x.1 x.2.1 x.2.2))⟩

abbrev T5 : Type := ℤ × ℤ × ℤ × ℤ × ℤ

def a5 (x y : T5) : T5 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2.1 + y.2.2.2.1, x.2.2.2.2 + y.2.2.2.2)

def n5 (x : T5) : T5 := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2.1, -x.2.2.2.2)

def s5 (r : ℤ) (x : T5) : T5 :=
  (r * x.1, r * x.2.1, r * x.2.2.1, r * x.2.2.2.1, r * x.2.2.2.2)

def m5 (x y : T5) : T5 :=
  (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1, x.1 * y.2.2.1 + x.2.2.1 * y.1,
    x.1 * y.2.2.2.1 + x.2.2.2.1 * y.1 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1,
    x.1 * y.2.2.2.2 + x.2.2.2.2 * y.1)

def eu1 (x : T5) : T5 := (0, x.2.1, 0, x.2.2.2.1, x.2.2.2.2)

def eu2 (x : T5) : T5 := (0, 0, x.2.2.1, x.2.2.2.1, x.2.2.2.2)

theorem a5_assoc (a b c : T5) : a5 (a5 a b) c = a5 a (a5 b c) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [a5] <;> ring

theorem a5_comm (a b : T5) : a5 a b = a5 b a := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [a5] <;> ring

theorem a5_zero_left (a : T5) : a5 (0, 0, 0, 0, 0) a = a := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [a5] <;> ring

theorem a5_zero_right (a : T5) : a5 a (0, 0, 0, 0, 0) = a := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [a5] <;> ring

theorem a5_neg (a : T5) : a5 a (n5 a) = (0, 0, 0, 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [a5, n5] <;>
    ring

theorem s5_add (r : ℤ) (a b : T5) : s5 r (a5 a b) = a5 (s5 r a) (s5 r b) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [s5, a5] <;>
    ring

theorem s5_add_left (r s : ℤ) (a : T5) : s5 (r + s) a = a5 (s5 r a) (s5 s a) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [s5, a5] <;>
    ring

theorem s5_mul (r s : ℤ) (a : T5) : s5 (r * s) a = s5 r (s5 s a) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [s5] <;> ring

theorem s5_one (a : T5) : s5 1 a = a := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [s5] <;> ring

theorem s5_neg (r : ℤ) (a : T5) : s5 r (n5 a) = n5 (s5 r a) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [s5, n5] <;>
    ring

theorem s5_comm (r s : ℤ) (a : T5) : s5 r (s5 s a) = s5 s (s5 r a) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [s5] <;> ring

theorem m5_assoc (a b c : T5) : m5 (m5 a b) c = m5 a (m5 b c) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [m5] <;> ring

theorem m5_comm (a b : T5) : m5 a b = m5 b a := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [m5] <;> ring

theorem m5_one (a : T5) : m5 (1, 0, 0, 0, 0) a = a := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [m5] <;> ring

theorem m5_distrib (a b c : T5) : m5 a (a5 b c) = a5 (m5 a b) (m5 a c) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [m5, a5] <;>
    ring

theorem m5_smul (r : ℤ) (a b : T5) : m5 (s5 r a) b = s5 r (m5 a b) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [m5, s5] <;>
    ring

theorem m5_smul_right (r : ℤ) (a b : T5) : m5 a (s5 r b) = s5 r (m5 a b) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [m5, s5] <;>
    ring

theorem eu1_add (a b : T5) : eu1 (a5 a b) = a5 (eu1 a) (eu1 b) := rfl

theorem eu2_add (a b : T5) : eu2 (a5 a b) = a5 (eu2 a) (eu2 b) := rfl

theorem eu1_neg (a : T5) : eu1 (n5 a) = n5 (eu1 a) := rfl

theorem eu2_neg (a : T5) : eu2 (n5 a) = n5 (eu2 a) := rfl

theorem eu1_smul (r : ℤ) (a : T5) : eu1 (s5 r a) = s5 r (eu1 a) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [eu1, s5] <;>
    ring

theorem eu2_smul (r : ℤ) (a : T5) : eu2 (s5 r a) = s5 r (eu2 a) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only [eu2, s5] <;>
    ring

theorem eu1_leib (a b : T5) : eu1 (m5 a b) = a5 (m5 (eu1 a) b) (m5 a (eu1 b)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    simp only [eu1, m5, a5] <;> ring

theorem eu2_leib (a b : T5) : eu2 (m5 a b) = a5 (m5 (eu2 a) b) (m5 a (eu2 b)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    simp only [eu2, m5, a5] <;> ring

def M5 : RMod ℤ where
  carrier := T5
  zero := (0, 0, 0, 0, 0)
  add := a5
  neg := n5
  smul := s5
  add_assoc := a5_assoc
  add_comm := a5_comm
  zero_add := a5_zero_left
  add_zero := a5_zero_right
  add_neg_cancel := a5_neg
  smul_add := s5_add
  add_smul := s5_add_left
  mul_smul := s5_mul
  one_smul := s5_one

def A5 : CAlg ℤ where
  toMod := M5
  one := (1, 0, 0, 0, 0)
  mul := m5
  mul_assoc := m5_assoc
  mul_comm := m5_comm
  one_mul := m5_one
  left_distrib := m5_distrib
  smul_mul_assoc := m5_smul

def H5 (p q : ℕ) (x : T5) : Prop := eu1 x = s5 (p : ℤ) x ∧ eu2 x = s5 (q : ℤ) x

theorem h5_zero (p q : ℕ) : H5 p q (0, 0, 0, 0, 0) := by
  refine ⟨?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
      simp only [eu1, s5] <;> ring
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
      simp only [eu2, s5] <;> ring

theorem h5_add (p q : ℕ) (x y : T5) (hx : H5 p q x) (hy : H5 p q y) : H5 p q (a5 x y) := by
  refine ⟨?_, ?_⟩
  · rw [eu1_add, hx.1, hy.1, s5_add]
  · rw [eu2_add, hx.2, hy.2, s5_add]

theorem h5_neg (p q : ℕ) (x : T5) (hx : H5 p q x) : H5 p q (n5 x) := by
  refine ⟨?_, ?_⟩
  · rw [eu1_neg, hx.1, s5_neg]
  · rw [eu2_neg, hx.2, s5_neg]

theorem h5_smul (p q : ℕ) (r : ℤ) (x : T5) (hx : H5 p q x) : H5 p q (s5 r x) := by
  refine ⟨?_, ?_⟩
  · rw [eu1_smul, hx.1]
    exact s5_comm r _ x
  · rw [eu2_smul, hx.2]
    exact s5_comm r _ x

theorem h5_one : H5 0 0 (1, 0, 0, 0, 0) := ⟨by decide, by decide⟩

theorem h5_mul (p1 q1 p2 q2 : ℕ) (x y : T5) (hx : H5 p1 q1 x) (hy : H5 p2 q2 y) :
    H5 (p1 + p2) (q1 + q2) (m5 x y) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_add, eu1_leib, hx.1, hy.1, m5_smul, m5_smul_right, ← s5_add_left]
  · rw [Nat.cast_add, eu2_leib, hx.2, hy.2, m5_smul, m5_smul_right, ← s5_add_left]

def B5 : BigradedAlg ℤ where
  alg := A5
  E1 := eu1
  E2 := eu2
  H := H5
  E1_der := ⟨⟨eu1_add, eu1_smul⟩, eu1_leib⟩
  E2_der := ⟨⟨eu2_add, eu2_smul⟩, eu2_leib⟩
  E1_E2_comm := fun _ => rfl
  H_zero := h5_zero
  H_add := h5_add
  H_neg := h5_neg
  H_smul := h5_smul
  H_one := h5_one
  H_mul := h5_mul
  H_E1 := fun _ _ _ h => h.1
  H_E2 := fun _ _ _ h => h.2

theorem h11 (x : T5) (h : H5 1 1 x) : x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0 := by
  have h1 : (0 : ℤ) = ((1 : ℕ) : ℤ) * x.1 := congrArg (fun t : T5 => t.1) h.1
  have h2 : (0 : ℤ) = ((1 : ℕ) : ℤ) * x.2.2.1 := congrArg (fun t : T5 => t.2.2.1) h.1
  have h3 : (0 : ℤ) = ((1 : ℕ) : ℤ) * x.2.1 := congrArg (fun t : T5 => t.2.1) h.2
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem h10 (x : T5) (h : H5 1 0 x) : x.1 = 0 ∧ x.2.2.2.2 = 0 := by
  have h1 : (0 : ℤ) = ((1 : ℕ) : ℤ) * x.1 := congrArg (fun t : T5 => t.1) h.1
  have h2 : x.2.2.2.2 = ((0 : ℕ) : ℤ) * x.2.2.2.2 := congrArg (fun t : T5 => t.2.2.2.2) h.2
  refine ⟨?_, ?_⟩ <;> omega

theorem h10_mk (t : ℤ) : H5 1 0 (0, t, 0, 0, 0) := by
  refine ⟨?_, ?_⟩
  · show ((0 : ℤ), t, (0 : ℤ), (0 : ℤ), (0 : ℤ)) =
      (((1 : ℕ) : ℤ) * 0, ((1 : ℕ) : ℤ) * t, ((1 : ℕ) : ℤ) * 0, ((1 : ℕ) : ℤ) * 0,
        ((1 : ℕ) : ℤ) * 0)
    simp
  · show ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) =
      (((0 : ℕ) : ℤ) * 0, ((0 : ℕ) : ℤ) * t, ((0 : ℕ) : ℤ) * 0, ((0 : ℕ) : ℤ) * 0,
        ((0 : ℕ) : ℤ) * 0)
    simp

theorem h01_mk : H5 0 1 (0, 0, 1, 0, 0) := ⟨by decide, by decide⟩

theorem h11_mk (u c : ℤ) : H5 1 1 (0, 0, 0, u, c) := by
  refine ⟨?_, ?_⟩
  · show ((0 : ℤ), (0 : ℤ), (0 : ℤ), u, c) =
      (((1 : ℕ) : ℤ) * 0, ((1 : ℕ) : ℤ) * 0, ((1 : ℕ) : ℤ) * 0, ((1 : ℕ) : ℤ) * u,
        ((1 : ℕ) : ℤ) * c)
    simp
  · show ((0 : ℤ), (0 : ℤ), (0 : ℤ), u, c) =
      (((1 : ℕ) : ℤ) * 0, ((1 : ℕ) : ℤ) * 0, ((1 : ℕ) : ℤ) * 0, ((1 : ℕ) : ℤ) * u,
        ((1 : ℕ) : ℤ) * c)
    simp

theorem decomp_c (l : List (T5 × T5)) (h : ∀ p, p ∈ l → H5 1 0 p.1 ∧ H5 0 1 p.2) :
    (modSum M5 (l.map (fun p => m5 p.1 p.2))).2.2.2.2 = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := h p (List.mem_cons.mpr (Or.inl rfl))
    have ih' := ih (fun q hq => h q (List.mem_cons.mpr (Or.inr hq)))
    have e : (modSum M5 ((p :: l).map (fun p => m5 p.1 p.2))).2.2.2.2 =
        (p.1.1 * p.2.2.2.2.2 + p.1.2.2.2.2 * p.2.1) +
          (modSum M5 (l.map (fun p => m5 p.1 p.2))).2.2.2.2 := rfl
    rw [e, ih', (h10 p.1 hp.1).1, (h10 p.1 hp.1).2]
    ring

def pi5 (x : T5) : ℤ := x.2.2.2.2

def sec0f (c : ℤ) : T5 := (0, 0, 0, 0, c)

def sec1f (c : ℤ) : T5 := (0, 0, 0, c, c)

theorem core5 : IsCoreProj B5 intMod pi5 := by
  refine ⟨⟨fun a b => rfl, fun r a => rfl⟩, fun x hx => ⟨fun h0 => ?_, fun hd => ?_⟩⟩
  · obtain ⟨x0, x1, x2, x3, x4⟩ := x
    have hx' := h11 _ hx
    have k0 : x0 = 0 := hx'.1
    have k1 : x1 = 0 := hx'.2.1
    have k2 : x2 = 0 := hx'.2.2
    have k4 : x4 = 0 := h0
    refine ⟨[((0, x3, 0, 0, 0), (0, 0, 1, 0, 0))], ?_, ?_⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨h10_mk x3, h01_mk⟩
    · show (x0, x1, x2, x3, x4) = a5 (m5 (0, x3, 0, 0, 0) (0, 0, 1, 0, 0)) (0, 0, 0, 0, 0)
      rw [k0, k1, k2, k4]
      simp [a5, m5]
  · obtain ⟨l, hl, rfl⟩ := hd
    exact decomp_c l hl

theorem sec0 : IsCoreSection B5 intMod pi5 sec0f := by
  refine ⟨⟨fun (a b : ℤ) => ?_, fun (r a : ℤ) => ?_⟩, fun c => h11_mk 0 c, fun c => rfl⟩
  · show ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), a + b) =
      ((0 : ℤ) + 0, (0 : ℤ) + 0, (0 : ℤ) + 0, (0 : ℤ) + 0, a + b)
    simp
  · show ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), r * a) = (r * 0, r * 0, r * 0, r * 0, r * a)
    simp

theorem sec1 : IsCoreSection B5 intMod pi5 sec1f := by
  refine ⟨⟨fun (a b : ℤ) => ?_, fun (r a : ℤ) => ?_⟩, fun c => h11_mk c c, fun c => rfl⟩
  · show ((0 : ℤ), (0 : ℤ), (0 : ℤ), a + b, a + b) =
      ((0 : ℤ) + 0, (0 : ℤ) + 0, (0 : ℤ) + 0, a + b, a + b)
    simp
  · show ((0 : ℤ), (0 : ℤ), (0 : ℤ), r * a, r * a) = (r * 0, r * 0, r * 0, r * a, r * a)
    simp

theorem main' : 
    (∀ (R : Type) [CommRing R] (B : BigradedAlg R) (C : RMod R)
       (π : B.alg.toMod.carrier → C.carrier),
      IsCoreProj B C π →
      (∀ x y, Decomp11 B x → Decomp11 B y → Decomp11 B (B.alg.toMod.add x y)) ∧
      (∀ r x, Decomp11 B x → Decomp11 B (B.alg.toMod.smul r x)) ∧
      (∀ s1 s2, IsCoreSection B C π s1 → IsCoreSection B C π s2 →
        ∀ c, B.H 1 1 (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c))) ∧
             Decomp11 B (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c)))) ∧
      (∀ s d, IsCoreSection B C π s → IsRLinear C B.alg.toMod d →
        (∀ c, B.H 1 1 (d c) ∧ Decomp11 B (d c)) →
        IsCoreSection B C π (fun c => B.alg.toMod.add (s c) (d c)))) ∧
    (∀ (R : Type) [CommRing R] (A B C : RMod R),
      (∀ x y z w, x.1 = y.1 → z.1 = w.1 → x.2.1 = z.2.1 → y.2.1 = w.2.1 →
        hAdd A B C (vAdd A B C x y) (vAdd A B C z w) =
          vAdd A B C (hAdd A B C x z) (hAdd A B C y w)) ∧
      (∀ t s x, biScale A B C t s x = hSmul A B C t (vSmul A B C s x) ∧
                biScale A B C t s x = vSmul A B C s (hSmul A B C t x))) ∧
    (∀ (R : Type) [CommRing R] (A1 B1 C1 A2 B2 C2 : RMod R)
       (fA : A1.carrier → A2.carrier) (fB : B1.carrier → B2.carrier)
       (F : A1.carrier × B1.carrier × C1.carrier → A2.carrier × B2.carrier × C2.carrier),
      IsDVBMorph A1 B1 C1 A2 B2 C2 fA fB F ↔
        ∃ d : DVBMorphData A1 B1 C1 A2 B2 C2,
          d.fA = fA ∧ d.fB = fB ∧ (∀ x, F x = evalDVBMorph d x)) ∧
    (∀ (R : Type) [CommRing R] (A1 B1 C1 A2 B2 C2 A3 B3 C3 : RMod R)
       (f : DVBMorphData A1 B1 C1 A2 B2 C2) (g : DVBMorphData A2 B2 C2 A3 B3 C3) x,
      evalDVBMorph (compDVBMorph g f) x = evalDVBMorph g (evalDVBMorph f x)) ∧
    (∃ (B : BigradedAlg Int) (π : B.alg.toMod.carrier → Int) (s0 s1 : Int → B.alg.toMod.carrier),
      IsCoreProj B intMod π ∧
      IsCoreSection B intMod π s0 ∧
      IsCoreSection B intMod π s1 ∧
      s1 1 ≠ s0 1 ∧
      Decomp11 B (B.alg.toMod.add (s1 1) (B.alg.toMod.neg (s0 1)))) ∧
    (∀ (R : Type) [CommRing R] (MA MB MC : RMod R)
       (PA : MA.carrier → MA.carrier) (PB : MB.carrier → MB.carrier) (PC : MC.carrier → MC.carrier),
      IsRLinear MA MA PA → IsRLinear MB MB PB → IsRLinear MC MC PC →
      (∀ a, PA (PA a) = PA a) → (∀ b, PB (PB b) = PB b) → (∀ c, PC (PC c) = PC c) →
      ∀ (d : DVBMorphData MA MB MC MA MB MC),
        (∀ a, PA (d.fA a) = d.fA (PA a)) →
        (∀ b, PB (d.fB b) = d.fB (PB b)) →
        (∀ c, PC (d.fC c) = d.fC (PC c)) →
        (∀ a b, PC (d.twist a b) = d.twist (PA a) (PB b)) →
        ∀ x, PA x.1 = x.1 → PB x.2.1 = x.2.1 → PC x.2.2 = x.2.2 →
          PA (evalDVBMorph d x).1 = (evalDVBMorph d x).1 ∧
          PB (evalDVBMorph d x).2.1 = (evalDVBMorph d x).2.1 ∧
          PC (evalDVBMorph d x).2.2 = (evalDVBMorph d x).2.2)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ B C π hπ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro x y ⟨l1, h1, rfl⟩ ⟨l2, h2, rfl⟩
      refine ⟨l1 ++ l2, fun p hp => (List.mem_append.mp hp).elim (h1 p) (h2 p), ?_⟩
      rw [List.map_append, modSum_append]
    · rintro r x ⟨l, h, rfl⟩
      refine ⟨l.map (fun p => (B.alg.toMod.smul r p.1, p.2)), ?_, decomp_smul B r l⟩
      intro p hp
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      exact ⟨B.H_smul 1 0 r p0.1 (h p0 hp0).1, (h p0 hp0).2⟩
    · intro s1 s2 hs1 hs2 c
      have hH : B.H 1 1 (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c))) :=
        B.H_add 1 1 _ _ (hs2.2.1 c) (B.H_neg 1 1 _ (hs1.2.1 c))
      refine ⟨hH, (hπ.2 _ hH).mp ?_⟩
      rw [hπ.1.1, rlin_neg B.alg.toMod C π hπ.1.1, hs2.2.2 c, hs1.2.2 c]
      exact C.add_neg_cancel c
    · intro s d hs hd hdc
      refine ⟨⟨fun a b => ?_, fun r a => ?_⟩,
        fun c => B.H_add 1 1 _ _ (hs.2.1 c) (hdc c).1, fun c => ?_⟩
      · show B.alg.toMod.add (s (C.add a b)) (d (C.add a b)) =
          B.alg.toMod.add (B.alg.toMod.add (s a) (d a)) (B.alg.toMod.add (s b) (d b))
        rw [hs.1.1, hd.1]
        exact radd4 B.alg.toMod _ _ _ _
      · show B.alg.toMod.add (s (C.smul r a)) (d (C.smul r a)) =
          B.alg.toMod.smul r (B.alg.toMod.add (s a) (d a))
        rw [hs.1.2, hd.2, B.alg.toMod.smul_add]
      · show π (B.alg.toMod.add (s c) (d c)) = c
        rw [hπ.1.1, hs.2.2 c, (hπ.2 (d c) (hdc c).1).mpr (hdc c).2]
        exact C.add_zero c
  · intro R _ A B C
    refine ⟨fun x y z w _ _ _ _ =>
        Prod.ext rfl (Prod.ext rfl (radd4 C x.2.2 y.2.2 z.2.2 w.2.2)),
      fun t s x => ⟨Prod.ext rfl (Prod.ext rfl (C.mul_smul t s x.2.2)),
        Prod.ext rfl (Prod.ext rfl ?_)⟩⟩
    show C.smul (t * s) x.2.2 = C.smul s (C.smul t x.2.2)
    rw [mul_comm t s]
    exact C.mul_smul s t x.2.2
  · intro R _ A1 B1 C1 A2 B2 C2 fA fB F
    constructor
    · exact data_of_dvb A1 B1 C1 A2 B2 C2 fA fB F
    · rintro ⟨d, rfl, rfl, hF⟩
      exact dvb_of_data A1 B1 C1 A2 B2 C2 d F hF
  · intro R _ A1 B1 C1 A2 B2 C2 A3 B3 C3 f g x
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show C3.add (g.fC (f.fC x.2.2))
        (C3.add (g.fC (f.twist x.1 x.2.1)) (g.twist (f.fA x.1) (f.fB x.2.1))) =
      C3.add (g.fC (C2.add (f.fC x.2.2) (f.twist x.1 x.2.1)))
        (g.twist (f.fA x.1) (f.fB x.2.1))
    rw [g.fC_lin.1, C3.add_assoc]
  · refine ⟨B5, pi5, sec0f, sec1f, core5, sec0, sec1, ?_, ?_⟩
    · show ((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ), (1 : ℤ)) ≠
        ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ))
      decide
    · refine ⟨[((0, 1, 0, 0, 0), (0, 0, 1, 0, 0))], ?_, ?_⟩
      · intro p hp
        rw [List.mem_singleton] at hp
        subst hp
        exact ⟨h10_mk 1, h01_mk⟩
      · show (a5 ((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ), (1 : ℤ))
            (n5 ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ))) : T5) =
          a5 (m5 ((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ))
            ((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)))
            ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ))
        decide
  · intro R _ MA MB MC PA PB PC _ _ hPC _ _ _ d hA hB hC hT x hx1 hx2 hx3
    refine ⟨?_, ?_, ?_⟩
    · show PA (d.fA x.1) = d.fA x.1
      rw [hA, hx1]
    · show PB (d.fB x.2.1) = d.fB x.2.1
      rw [hB, hx2]
    · show PC (MC.add (d.fC x.2.2) (d.twist x.1 x.2.1)) =
        MC.add (d.fC x.2.2) (d.twist x.1 x.2.1)
      rw [hPC.1, hC, hT, hx1, hx2, hx3]

end OMA.MO51906

theorem OMA.solution : type_of% @OMA.S_mo_51906.main := by
  exact OMA.MO51906.main'
