import OMAStatements.S_mo_83554
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_83554

theorem kx_ff_0_0_1 (X : SSet) (x : X.obj 2) :
    X.face 0 ⟨0, by decide⟩ (X.face 1 ⟨1, by decide⟩ x) =
      X.face 0 ⟨0, by decide⟩ (X.face 1 ⟨0, by decide⟩ x) :=
  X.face_face 0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x

theorem kx_ff_0_0_2 (X : SSet) (x : X.obj 2) :
    X.face 0 ⟨0, by decide⟩ (X.face 1 ⟨2, by decide⟩ x) =
      X.face 0 ⟨1, by decide⟩ (X.face 1 ⟨0, by decide⟩ x) :=
  X.face_face 0 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) x

theorem kx_ff_0_1_2 (X : SSet) (x : X.obj 2) :
    X.face 0 ⟨1, by decide⟩ (X.face 1 ⟨2, by decide⟩ x) =
      X.face 0 ⟨1, by decide⟩ (X.face 1 ⟨1, by decide⟩ x) :=
  X.face_face 0 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) x

theorem kx_ff_1_0_1 (X : SSet) (x : X.obj 3) :
    X.face 1 ⟨0, by decide⟩ (X.face 2 ⟨1, by decide⟩ x) =
      X.face 1 ⟨0, by decide⟩ (X.face 2 ⟨0, by decide⟩ x) :=
  X.face_face 1 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x

theorem kx_ff_1_0_2 (X : SSet) (x : X.obj 3) :
    X.face 1 ⟨0, by decide⟩ (X.face 2 ⟨2, by decide⟩ x) =
      X.face 1 ⟨1, by decide⟩ (X.face 2 ⟨0, by decide⟩ x) :=
  X.face_face 1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) x

theorem kx_ff_1_0_3 (X : SSet) (x : X.obj 3) :
    X.face 1 ⟨0, by decide⟩ (X.face 2 ⟨3, by decide⟩ x) =
      X.face 1 ⟨2, by decide⟩ (X.face 2 ⟨0, by decide⟩ x) :=
  X.face_face 1 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) x

theorem kx_ff_1_1_2 (X : SSet) (x : X.obj 3) :
    X.face 1 ⟨1, by decide⟩ (X.face 2 ⟨2, by decide⟩ x) =
      X.face 1 ⟨1, by decide⟩ (X.face 2 ⟨1, by decide⟩ x) :=
  X.face_face 1 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) x

theorem kx_ff_1_1_3 (X : SSet) (x : X.obj 3) :
    X.face 1 ⟨1, by decide⟩ (X.face 2 ⟨3, by decide⟩ x) =
      X.face 1 ⟨2, by decide⟩ (X.face 2 ⟨1, by decide⟩ x) :=
  X.face_face 1 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) x

theorem kx_ff_1_2_3 (X : SSet) (x : X.obj 3) :
    X.face 1 ⟨2, by decide⟩ (X.face 2 ⟨3, by decide⟩ x) =
      X.face 1 ⟨2, by decide⟩ (X.face 2 ⟨2, by decide⟩ x) :=
  X.face_face 1 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) x

theorem kx_fd_0_0_0 (X : SSet) (x : X.obj 0) :
    X.face 0 ⟨0, by decide⟩ (X.degen 0 ⟨0, by decide⟩ x) = x :=
  X.face_degen_eq 0 ⟨0, by decide⟩ x

theorem kx_fd_0_1_0 (X : SSet) (x : X.obj 0) :
    X.face 0 ⟨1, by decide⟩ (X.degen 0 ⟨0, by decide⟩ x) = x :=
  X.face_degen_succ 0 ⟨0, by decide⟩ x

theorem kx_fd_1_0_0 (X : SSet) (x : X.obj 1) :
    X.face 1 ⟨0, by decide⟩ (X.degen 1 ⟨0, by decide⟩ x) = x :=
  X.face_degen_eq 1 ⟨0, by decide⟩ x

theorem kx_fd_1_1_0 (X : SSet) (x : X.obj 1) :
    X.face 1 ⟨1, by decide⟩ (X.degen 1 ⟨0, by decide⟩ x) = x :=
  X.face_degen_succ 1 ⟨0, by decide⟩ x

theorem kx_fd_1_2_0 (X : SSet) (x : X.obj 1) :
    X.face 1 ⟨2, by decide⟩ (X.degen 1 ⟨0, by decide⟩ x) = X.degen 0 ⟨0, by decide⟩ (X.face 0 ⟨1, by decide⟩ x) :=
  X.face_degen_gt 0 ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) x

theorem kx_fd_1_0_1 (X : SSet) (x : X.obj 1) :
    X.face 1 ⟨0, by decide⟩ (X.degen 1 ⟨1, by decide⟩ x) = X.degen 0 ⟨0, by decide⟩ (X.face 0 ⟨0, by decide⟩ x) :=
  X.face_degen_lt 0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x

theorem kx_fd_1_1_1 (X : SSet) (x : X.obj 1) :
    X.face 1 ⟨1, by decide⟩ (X.degen 1 ⟨1, by decide⟩ x) = x :=
  X.face_degen_eq 1 ⟨1, by decide⟩ x

theorem kx_fd_1_2_1 (X : SSet) (x : X.obj 1) :
    X.face 1 ⟨2, by decide⟩ (X.degen 1 ⟨1, by decide⟩ x) = x :=
  X.face_degen_succ 1 ⟨1, by decide⟩ x

theorem kx_fd_2_0_0 (X : SSet) (x : X.obj 2) :
    X.face 2 ⟨0, by decide⟩ (X.degen 2 ⟨0, by decide⟩ x) = x :=
  X.face_degen_eq 2 ⟨0, by decide⟩ x

theorem kx_fd_2_1_0 (X : SSet) (x : X.obj 2) :
    X.face 2 ⟨1, by decide⟩ (X.degen 2 ⟨0, by decide⟩ x) = x :=
  X.face_degen_succ 2 ⟨0, by decide⟩ x

theorem kx_fd_2_2_0 (X : SSet) (x : X.obj 2) :
    X.face 2 ⟨2, by decide⟩ (X.degen 2 ⟨0, by decide⟩ x) = X.degen 1 ⟨0, by decide⟩ (X.face 1 ⟨1, by decide⟩ x) :=
  X.face_degen_gt 1 ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) x

theorem kx_fd_2_3_0 (X : SSet) (x : X.obj 2) :
    X.face 2 ⟨3, by decide⟩ (X.degen 2 ⟨0, by decide⟩ x) = X.degen 1 ⟨0, by decide⟩ (X.face 1 ⟨2, by decide⟩ x) :=
  X.face_degen_gt 1 ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) x

theorem kx_fd_2_0_1 (X : SSet) (x : X.obj 2) :
    X.face 2 ⟨0, by decide⟩ (X.degen 2 ⟨1, by decide⟩ x) = X.degen 1 ⟨0, by decide⟩ (X.face 1 ⟨0, by decide⟩ x) :=
  X.face_degen_lt 1 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x

theorem kx_fd_2_1_1 (X : SSet) (x : X.obj 2) :
    X.face 2 ⟨1, by decide⟩ (X.degen 2 ⟨1, by decide⟩ x) = x :=
  X.face_degen_eq 2 ⟨1, by decide⟩ x

theorem kx_fd_2_2_1 (X : SSet) (x : X.obj 2) :
    X.face 2 ⟨2, by decide⟩ (X.degen 2 ⟨1, by decide⟩ x) = x :=
  X.face_degen_succ 2 ⟨1, by decide⟩ x

theorem kx_fd_2_3_1 (X : SSet) (x : X.obj 2) :
    X.face 2 ⟨3, by decide⟩ (X.degen 2 ⟨1, by decide⟩ x) = X.degen 1 ⟨1, by decide⟩ (X.face 1 ⟨2, by decide⟩ x) :=
  X.face_degen_gt 1 ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide) x

theorem kx_fd_2_0_2 (X : SSet) (x : X.obj 2) :
    X.face 2 ⟨0, by decide⟩ (X.degen 2 ⟨2, by decide⟩ x) = X.degen 1 ⟨1, by decide⟩ (X.face 1 ⟨0, by decide⟩ x) :=
  X.face_degen_lt 1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) x

theorem kx_fd_2_1_2 (X : SSet) (x : X.obj 2) :
    X.face 2 ⟨1, by decide⟩ (X.degen 2 ⟨2, by decide⟩ x) = X.degen 1 ⟨1, by decide⟩ (X.face 1 ⟨1, by decide⟩ x) :=
  X.face_degen_lt 1 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) x

theorem kx_fd_2_2_2 (X : SSet) (x : X.obj 2) :
    X.face 2 ⟨2, by decide⟩ (X.degen 2 ⟨2, by decide⟩ x) = x :=
  X.face_degen_eq 2 ⟨2, by decide⟩ x

theorem kx_fd_2_3_2 (X : SSet) (x : X.obj 2) :
    X.face 2 ⟨3, by decide⟩ (X.degen 2 ⟨2, by decide⟩ x) = x :=
  X.face_degen_succ 2 ⟨2, by decide⟩ x

theorem kx_face_degPt (X : SSet) (x0 : X.obj 0) (n : Nat) (i : Fin (n + 2)) :
    X.face n i (degPt X x0 (n + 1)) = degPt X x0 n := by
  induction n with
  | zero =>
    match i with
    | ⟨0, _⟩ => exact X.face_degen_eq 0 ⟨0, by decide⟩ x0
    | ⟨1, _⟩ => exact X.face_degen_succ 0 ⟨0, by decide⟩ x0
  | succ r' ih =>
    match i with
    | ⟨0, _⟩ => exact X.face_degen_eq (r' + 1) ⟨0, by omega⟩ (degPt X x0 (r' + 1))
    | ⟨1, _⟩ => exact X.face_degen_succ (r' + 1) ⟨0, by omega⟩ (degPt X x0 (r' + 1))
    | ⟨q + 2, hq⟩ =>
      have h2 := X.face_degen_gt r' ⟨q + 2, hq⟩ ⟨0, by omega⟩ (show 0 + 1 < q + 2 by omega)
        (degPt X x0 (r' + 1))
      change X.face (r' + 1) ⟨q + 2, hq⟩ (X.degen (r' + 1) ⟨0, by omega⟩ (degPt X x0 (r' + 1))) =
        degPt X x0 (r' + 1)
      rw [h2]
      exact congrArg (X.degen r' ⟨0, by omega⟩) (ih ⟨q + 1, by omega⟩)

theorem kx_degen_degPt (X : SSet) (x0 : X.obj 0) (n : Nat) (i : Fin (n + 1)) :
    X.degen n i (degPt X x0 n) = degPt X x0 (n + 1) := by
  induction n with
  | zero =>
    match i with
    | ⟨0, _⟩ => rfl
  | succ r' ih =>
    cases i with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ v' =>
        have h1 := X.degen_degen r' ⟨0, by omega⟩ ⟨v', by omega⟩ (Nat.zero_le _) (degPt X x0 r')
        rw [ih ⟨v', by omega⟩] at h1
        exact h1.symm

theorem kx_degen0 (X : SSet) (x0 : X.obj 0) (i : Fin 1) : X.degen 0 i x0 = degPt X x0 1 := by
  match i with
  | ⟨0, _⟩ => rfl

theorem kx_degPt_zero (X : SSet) (x0 : X.obj 0) : degPt X x0 0 = x0 := rfl

theorem kx_map_degPt {X Y : SSet} (f : SSetMap X Y) (x0 : X.obj 0) (n : Nat) :
    f.map n (degPt X x0 n) = degPt Y (f.map 0 x0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f.map (n + 1) (X.degen n ⟨0, Nat.zero_lt_succ n⟩ (degPt X x0 n)) =
      Y.degen n ⟨0, Nat.zero_lt_succ n⟩ (degPt Y (f.map 0 x0) n)
    rw [f.map_degen, ih]

theorem kx_pmap_degPt {X Y : PointedSSet} (f : PointedSSetMap X Y) (n : Nat) :
    f.map n (degPt X.sset X.pt n) = degPt Y.sset Y.pt n := by
  rw [kx_map_degPt f.toSSetMap, f.map_pt]

theorem kx_fib_degPt {E B : PointedSSet} (p : PointedSSetMap E B) (n : Nat) :
    (degPt (PointedFiber p).sset (PointedFiber p).pt n).val = degPt E.sset E.pt n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show E.sset.degen n ⟨0, Nat.zero_lt_succ n⟩ (degPt (PointedFiber p).sset (PointedFiber p).pt n).val
      = E.sset.degen n ⟨0, Nat.zero_lt_succ n⟩ (degPt E.sset E.pt n)
    rw [ih]

theorem kx_fib_face {E B : PointedSSet} (p : PointedSSetMap E B) (n : Nat) (i : Fin (n + 2))
    (x : (PointedFiber p).sset.obj (n + 1)) :
    ((PointedFiber p).sset.face n i x).val = E.sset.face n i x.val := rfl

theorem kx_fib_degen {E B : PointedSSet} (p : PointedSSetMap E B) (n : Nat) (i : Fin (n + 1))
    (x : (PointedFiber p).sset.obj n) :
    ((PointedFiber p).sset.degen n i x).val = E.sset.degen n i x.val := rfl

/-- selector for horn data -/
def kx_sel3 {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i.val = 0 then a else if i.val = 1 then b else c

/-- selector for horn data -/
def kx_sel4 {α : Type} (a b c d : α) (i : Fin 4) : α :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

theorem kx_kfill2 {X : SSet} (hX : IsKanComplex X) (k : Fin 3)
    (f : (i : Fin 3) → i ≠ k → X.obj 1)
    (hc : ∀ (i j : Fin 3) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val),
      X.face 0 ⟨i.val, by omega⟩ (f j hj) = X.face 0 ⟨j.val - 1, by omega⟩ (f i hi)) :
    ∃ x : X.obj 2, ∀ (i : Fin 3) (hi : i ≠ k), X.face 1 i x = f i hi := by
  obtain ⟨x, -, hx⟩ := IsKanFibration.fill2 hX k f () (fun _ _ => rfl) hc
  exact ⟨x, hx⟩

theorem kx_kfill3 {X : SSet} (hX : IsKanComplex X) (k : Fin 4)
    (f : (i : Fin 4) → i ≠ k → X.obj 2)
    (hc : ∀ (i j : Fin 4) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val),
      X.face 1 ⟨i.val, by omega⟩ (f j hj) = X.face 1 ⟨j.val - 1, by omega⟩ (f i hi)) :
    ∃ x : X.obj 3, ∀ (i : Fin 4) (hi : i ≠ k), X.face 2 i x = f i hi := by
  obtain ⟨x, -, hx⟩ := IsKanFibration.fill3 hX k f () (fun _ _ => rfl) hc
  exact ⟨x, hx⟩

theorem kx_pi0_refl (X : SSet) (x : X.obj 0) : Pi0Rel X x x :=
  ⟨X.degen 0 ⟨0, by decide⟩ x, X.face_degen_succ 0 ⟨0, by decide⟩ x,
    X.face_degen_eq 0 ⟨0, by decide⟩ x⟩

theorem kx_pi0_eucl {X : SSet} (hX : IsKanComplex X) {x y z : X.obj 0}
    (h1 : Pi0Rel X x y) (h2 : Pi0Rel X x z) : Pi0Rel X y z := by
  obtain ⟨e1, h11, h10⟩ := h1
  obtain ⟨e2, h21, h20⟩ := h2
  obtain ⟨w, hw⟩ := kx_kfill2 hX ⟨0, by decide⟩ (fun i _ => kx_sel3 e1 e2 e1 i) (by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, h11, h21] at hi hj hij ⊢)
  have w1 := hw ⟨1, by decide⟩ (by decide)
  have w2 := hw ⟨2, by decide⟩ (by decide)
  simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2] at w1 w2
  refine ⟨X.face 1 ⟨0, by decide⟩ w, ?_, ?_⟩
  · rw [← kx_ff_0_0_2, w2]; simpa using h10
  · rw [← kx_ff_0_0_1, w1]; simpa using h20

theorem kx_pi0_of_eqv {X : SSet} (hX : IsKanComplex X) {x y : X.obj 0}
    (h : Relation.EqvGen (Pi0Rel X) x y) : Pi0Rel X x y := by
  induction h with
  | rel _ _ h => exact h
  | refl a => exact kx_pi0_refl X a
  | symm a b _ ih => exact kx_pi0_eucl hX ih (kx_pi0_refl X a)
  | trans a b c _ _ ih1 ih2 => exact kx_pi0_eucl hX (kx_pi0_eucl hX ih1 (kx_pi0_refl X a)) ih2

theorem kx_pi1_refl (X : PointedSSet) (e : Loop1 X) : Pi1Rel X e e := by
  refine ⟨X.sset.degen 1 ⟨1, by decide⟩ e.val, kx_fd_1_2_1 _ _, kx_fd_1_1_1 _ _, ?_⟩
  rw [kx_fd_1_0_1, e.property.1, kx_degen0]

theorem kx_pi1_eucl {X : PointedSSet} (hX : IsKanComplex X.sset) {a b c : Loop1 X}
    (h1 : Pi1Rel X a b) (h2 : Pi1Rel X a c) : Pi1Rel X b c := by
  obtain ⟨s1, h12, h11, h10⟩ := h1
  obtain ⟨s2, h22, h21, h20⟩ := h2
  obtain ⟨w, hw⟩ := kx_kfill3 hX ⟨1, by decide⟩
    (fun i _ => kx_sel4 (degPt X.sset X.pt 2) s1 s2 s1 i) (by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, h12, h22, h10, h20] at hi hj hij ⊢)
  have w0 := hw ⟨0, by decide⟩ (by decide)
  have w2 := hw ⟨2, by decide⟩ (by decide)
  have w3 := hw ⟨3, by decide⟩ (by decide)
  simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2] at w0 w2 w3
  refine ⟨X.sset.face 2 ⟨1, by decide⟩ w, ?_, ?_, ?_⟩
  · rw [← kx_ff_1_1_3, w3]; simpa using h11
  · rw [← kx_ff_1_1_2, w2]; simpa using h21
  · rw [kx_ff_1_0_1, w0]; simpa using kx_face_degPt X.sset X.pt 1 ⟨0, by decide⟩

theorem kx_pi1_of_eqv {X : PointedSSet} (hX : IsKanComplex X.sset) {x y : Loop1 X}
    (h : Relation.EqvGen (Pi1Rel X) x y) : Pi1Rel X x y := by
  induction h with
  | rel _ _ h => exact h
  | refl a => exact kx_pi1_refl X a
  | symm a b _ ih => exact kx_pi1_eucl hX ih (kx_pi1_refl X a)
  | trans a b c _ _ ih1 ih2 => exact kx_pi1_eucl hX (kx_pi1_eucl hX ih1 (kx_pi1_refl X a)) ih2

/-- K4: a 2-simplex with `d2 = 1` relates `d0` and `d1`. -/
theorem kx_pi1_k4 {X : PointedSSet} (hX : IsKanComplex X.sset) (a b : Loop1 X)
    (ρ : X.sset.obj 2) (h2 : X.sset.face 1 ⟨2, by decide⟩ ρ = degPt X.sset X.pt 1)
    (h1 : X.sset.face 1 ⟨1, by decide⟩ ρ = b.val) (h0 : X.sset.face 1 ⟨0, by decide⟩ ρ = a.val) :
    Pi1Rel X a b := by
  have ha0 := a.property.1
  have ha1 := a.property.2
  obtain ⟨w, hw⟩ := kx_kfill3 hX ⟨1, by decide⟩
    (fun i _ => kx_sel4 (X.sset.degen 1 ⟨1, by decide⟩ a.val) ρ ρ
      (X.sset.degen 1 ⟨0, by decide⟩ a.val) i) (by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, h2, h1, h0, ha0, ha1] at hi hj hij ⊢)
  have w0 := hw ⟨0, by decide⟩ (by decide)
  have w2 := hw ⟨2, by decide⟩ (by decide)
  have w3 := hw ⟨3, by decide⟩ (by decide)
  simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2] at w0 w2 w3
  refine ⟨X.sset.face 2 ⟨1, by decide⟩ w, ?_, ?_, ?_⟩
  · rw [← kx_ff_1_1_3, w3]; simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2]
  · rw [← kx_ff_1_1_2, w2]; simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, h1]
  · rw [kx_ff_1_0_1, w0]; simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, ha0]


theorem kx_E_kan {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap)
    (hB : IsKanComplex B.sset) : IsKanComplex E.sset := by
  refine ⟨?_, ?_, ?_⟩
  · intro k e _ _
    obtain ⟨b', -, hb'⟩ := IsKanFibration.fill1 hB k (p.map 0 e) () rfl
    obtain ⟨x, -, hx⟩ := hp.fill1 k e b' hb'.symm
    exact ⟨x, rfl, hx⟩
  · intro k f _ _ hc
    obtain ⟨b', -, hb'⟩ := IsKanFibration.fill2 hB k (fun i hi => p.map 1 (f i hi)) ()
      (fun _ _ => rfl) (by
        intro i j hi hj hij
        rw [← p.map_face, ← p.map_face, hc i j hi hj hij])
    obtain ⟨x, -, hx⟩ := hp.fill2 k f b' (fun i hi => (hb' i hi).symm) hc
    exact ⟨x, rfl, hx⟩
  · intro k f _ _ hc
    obtain ⟨b', -, hb'⟩ := IsKanFibration.fill3 hB k (fun i hi => p.map 2 (f i hi)) ()
      (fun _ _ => rfl) (by
        intro i j hi hj hij
        rw [← p.map_face, ← p.map_face, hc i j hi hj hij])
    obtain ⟨x, -, hx⟩ := hp.fill3 k f b' (fun i hi => (hb' i hi).symm) hc
    exact ⟨x, rfl, hx⟩

theorem kx_F_kan {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap) :
    IsKanComplex (PointedFiber p).sset := by
  refine ⟨?_, ?_, ?_⟩
  · intro k e _ _
    obtain ⟨x, hx1, hx2⟩ := hp.fill1 k e.val (degPt B.sset B.pt 1)
      (e.property.trans (kx_face_degPt B.sset B.pt 0 _).symm)
    exact ⟨⟨x, hx1⟩, rfl, Subtype.ext hx2⟩
  · intro k f _ _ hc
    obtain ⟨x, hx1, hx2⟩ := hp.fill2 k (fun i hi => (f i hi).val) (degPt B.sset B.pt 2)
      (fun i hi => (f i hi).property.trans (kx_face_degPt B.sset B.pt 1 i).symm)
      (fun i j hi hj hij => congrArg Subtype.val (hc i j hi hj hij))
    exact ⟨⟨x, hx1⟩, rfl, fun i hi => Subtype.ext (hx2 i hi)⟩
  · intro k f _ _ hc
    obtain ⟨x, hx1, hx2⟩ := hp.fill3 k (fun i hi => (f i hi).val) (degPt B.sset B.pt 3)
      (fun i hi => (f i hi).property.trans (kx_face_degPt B.sset B.pt 2 i).symm)
      (fun i j hi hj hij => congrArg Subtype.val (hc i j hi hj hij))
    exact ⟨⟨x, hx1⟩, rfl, fun i hi => Subtype.ext (hx2 i hi)⟩

/-- a loop in the fiber from an edge of `E` -/
def kx_mkFLoop {E B : PointedSSet} (p : PointedSSetMap E B) (x : E.sset.obj 1)
    (hx : p.map 1 x = degPt B.sset B.pt 1) (h0 : E.sset.face 0 ⟨0, by decide⟩ x = E.pt)
    (h1 : E.sset.face 0 ⟨1, by decide⟩ x = E.pt) : Loop1 (PointedFiber p) :=
  ⟨⟨x, hx⟩, Subtype.ext h0, Subtype.ext h1⟩

theorem kx_pi1F {E B : PointedSSet} (p : PointedSSetMap E B) (l1 l2 : Loop1 (PointedFiber p))
    (ρ : E.sset.obj 2) (hρ : p.map 2 ρ = degPt B.sset B.pt 2)
    (h2 : E.sset.face 1 ⟨2, by decide⟩ ρ = l1.val.val)
    (h1 : E.sset.face 1 ⟨1, by decide⟩ ρ = l2.val.val)
    (h0 : E.sset.face 1 ⟨0, by decide⟩ ρ = degPt E.sset E.pt 1) : Pi1Rel (PointedFiber p) l1 l2 :=
  ⟨⟨ρ, hρ⟩, Subtype.ext h2, Subtype.ext h1, Subtype.ext (h0.trans (kx_fib_degPt p 1).symm)⟩

theorem kx_lift2 {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap)
    (α : Sphere2 B) : ∃ σ : E.sset.obj 2, p.map 2 σ = α.val ∧
      E.sset.face 1 ⟨1, by decide⟩ σ = degPt E.sset E.pt 1 ∧
      E.sset.face 1 ⟨2, by decide⟩ σ = degPt E.sset E.pt 1 := by
  have a1 := α.property.2.1
  have a2 := α.property.2.2
  obtain ⟨σ, hσ, hf⟩ := hp.fill2 ⟨0, by decide⟩ (fun _ _ => degPt E.sset E.pt 1) α.val (by
      intro i hi
      fin_cases i <;> simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, kx_pmap_degPt, a1, a2] at hi ⊢)
    (by intro i j _ _ _; rw [kx_face_degPt, kx_face_degPt])
  exact ⟨σ, hσ, hf ⟨1, by decide⟩ (by decide), hf ⟨2, by decide⟩ (by decide)⟩

/-- chosen lift of a sphere -/
noncomputable def kx_sig {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap) (α : Sphere2 B) : E.sset.obj 2 :=
  Classical.choose (kx_lift2 p hp α)

theorem kx_sig_spec {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap) (α : Sphere2 B) :
    p.map 2 (kx_sig p hp α) = α.val ∧
      E.sset.face 1 ⟨1, by decide⟩ (kx_sig p hp α) = degPt E.sset E.pt 1 ∧
      E.sset.face 1 ⟨2, by decide⟩ (kx_sig p hp α) = degPt E.sset E.pt 1 :=
  Classical.choose_spec (kx_lift2 p hp α)

theorem kx_d0_loop {E B : PointedSSet} (p : PointedSSetMap E B) (σ : E.sset.obj 2)
    (h1 : E.sset.face 1 ⟨1, by decide⟩ σ = degPt E.sset E.pt 1)
    (h2 : E.sset.face 1 ⟨2, by decide⟩ σ = degPt E.sset E.pt 1) :
    E.sset.face 0 ⟨0, by decide⟩ (E.sset.face 1 ⟨0, by decide⟩ σ) = E.pt ∧
    E.sset.face 0 ⟨1, by decide⟩ (E.sset.face 1 ⟨0, by decide⟩ σ) = E.pt := by
  constructor
  · rw [← kx_ff_0_0_1, h1, kx_face_degPt]; rfl
  · rw [← kx_ff_0_0_2, h2, kx_face_degPt]; rfl

theorem kx_sig_fib {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap) (α : Sphere2 B) :
    p.map 1 (E.sset.face 1 ⟨0, by decide⟩ (kx_sig p hp α)) = degPt B.sset B.pt 1 := by
  rw [p.map_face, (kx_sig_spec p hp α).1, α.property.1]

/-- the loop `d0 σ` in the fiber -/
noncomputable def kx_loopOf {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap) (α : Sphere2 B) : Loop1 (PointedFiber p) :=
  kx_mkFLoop p (E.sset.face 1 ⟨0, by decide⟩ (kx_sig p hp α)) (kx_sig_fib p hp α)
    (kx_d0_loop p _ (kx_sig_spec p hp α).2.1 (kx_sig_spec p hp α).2.2).1
    (kx_d0_loop p _ (kx_sig_spec p hp α).2.1 (kx_sig_spec p hp α).2.2).2

theorem kx_W {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap)
    (τ : B.sset.obj 3) (h1τ : B.sset.face 2 ⟨1, by decide⟩ τ = degPt B.sset B.pt 2)
    (h0τ : B.sset.face 2 ⟨0, by decide⟩ τ = degPt B.sset B.pt 2)
    (s3 s2 : E.sset.obj 2) (hs3 : p.map 2 s3 = B.sset.face 2 ⟨3, by decide⟩ τ)
    (hs2 : p.map 2 s2 = B.sset.face 2 ⟨2, by decide⟩ τ)
    (a31 : E.sset.face 1 ⟨1, by decide⟩ s3 = degPt E.sset E.pt 1)
    (a32 : E.sset.face 1 ⟨2, by decide⟩ s3 = degPt E.sset E.pt 1)
    (a21 : E.sset.face 1 ⟨1, by decide⟩ s2 = degPt E.sset E.pt 1)
    (a22 : E.sset.face 1 ⟨2, by decide⟩ s2 = degPt E.sset E.pt 1) :
    ∃ ρ : E.sset.obj 2, p.map 2 ρ = degPt B.sset B.pt 2 ∧
      E.sset.face 1 ⟨2, by decide⟩ ρ = E.sset.face 1 ⟨0, by decide⟩ s3 ∧
      E.sset.face 1 ⟨1, by decide⟩ ρ = E.sset.face 1 ⟨0, by decide⟩ s2 ∧
      E.sset.face 1 ⟨0, by decide⟩ ρ = degPt E.sset E.pt 1 := by
  obtain ⟨w, hwp, hw⟩ := hp.fill3 ⟨0, by decide⟩
    (fun i _ => kx_sel4 s2 (degPt E.sset E.pt 2) s2 s3 i) τ (by
      intro i hi
      fin_cases i <;> simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, kx_pmap_degPt, h1τ, hs2, hs3] at hi ⊢) (by
      intro i j hi hj hij
      fin_cases i <;> fin_cases j <;> simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, a31, a32, a21, a22] at hi hj hij ⊢)
  have w1 := hw ⟨1, by decide⟩ (by decide)
  have w2 := hw ⟨2, by decide⟩ (by decide)
  have w3 := hw ⟨3, by decide⟩ (by decide)
  simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2] at w1 w2 w3
  refine ⟨E.sset.face 2 ⟨0, by decide⟩ w, ?_, ?_, ?_, ?_⟩
  · rw [p.map_face, hwp, h0τ]
  · rw [← kx_ff_1_0_3, w3]
  · rw [← kx_ff_1_0_2, w2]
  · rw [← kx_ff_1_0_1, w1, kx_face_degPt]

theorem kx_d2_wd {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap)
    (α β : Sphere2 B) (h : Pi2Rel B α β) :
    pi1Mk (kx_loopOf p hp α) = pi1Mk (kx_loopOf p hp β) := by
  obtain ⟨τ, h3, h2, h1, h0⟩ := h
  have sa := kx_sig_spec p hp α
  have sb := kx_sig_spec p hp β
  obtain ⟨ρ, hρ, r2, r1, r0⟩ := kx_W p hp τ h1 h0 (kx_sig p hp α) (kx_sig p hp β)
    (sa.1.trans h3.symm) (sb.1.trans h2.symm) sa.2.1 sa.2.2 sb.2.1 sb.2.2
  exact Quot.sound (kx_pi1F p _ _ ρ hρ r2 r1 r0)

/-- connecting map `∂₂` -/
noncomputable def kx_d2 {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap) : Pi2 B → Pi1 (PointedFiber p) :=
  Quot.lift (fun α => pi1Mk (kx_loopOf p hp α)) (fun α β h => kx_d2_wd p hp α β h)


theorem kx_ex1 {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap) :
    IsPointedExact (pi1One (PointedFiber p)) (pi2Map p) (kx_d2 p hp) := by
  intro b
  induction b using Quot.ind with
  | mk α =>
  constructor
  · intro h
    obtain ⟨η, hη2, hη1, hη0⟩ := kx_pi1_of_eqv (kx_F_kan p hp) (Quot.eqvGen_exact h)
    have e2 : E.sset.face 1 ⟨2, by decide⟩ η.val =
        E.sset.face 1 ⟨0, by decide⟩ (kx_sig p hp α) := congrArg Subtype.val hη2
    have e1 : E.sset.face 1 ⟨1, by decide⟩ η.val = degPt E.sset E.pt 1 :=
      (congrArg Subtype.val hη1).trans (kx_fib_degPt p 1)
    have e0 : E.sset.face 1 ⟨0, by decide⟩ η.val = degPt E.sset E.pt 1 :=
      (congrArg Subtype.val hη0).trans (kx_fib_degPt p 1)
    have eP : p.map 2 η.val = degPt B.sset B.pt 2 := η.property
    have sa := kx_sig_spec p hp α
    have sa0 := sa.1
    have sa1 := sa.2.1
    have sa2 := sa.2.2
    have a0 := α.property.1
    have a1 := α.property.2.1
    have a2 := α.property.2.2
    obtain ⟨w, hwp, hw⟩ := hp.fill3 ⟨2, by decide⟩
      (fun i _ => kx_sel4 η.val (degPt E.sset E.pt 2) η.val (kx_sig p hp α) i)
      (B.sset.degen 2 ⟨2, by decide⟩ α.val) (by
        intro i hi
        fin_cases i <;> simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, kx_pmap_degPt, eP, sa0, a0, a1, a2] at hi ⊢) (by
        intro i j hi hj hij
        fin_cases i <;> fin_cases j <;>
          simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, e2, e1, e0, sa1, sa2] at hi hj hij ⊢)
    have w0 := hw ⟨0, by decide⟩ (by decide)
    have w1 := hw ⟨1, by decide⟩ (by decide)
    have w3 := hw ⟨3, by decide⟩ (by decide)
    simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2] at w0 w1 w3
    have q0 : E.sset.face 1 ⟨0, by decide⟩ (E.sset.face 2 ⟨2, by decide⟩ w) =
        degPt E.sset E.pt 1 := by rw [kx_ff_1_0_2, w0, e1]
    have q1 : E.sset.face 1 ⟨1, by decide⟩ (E.sset.face 2 ⟨2, by decide⟩ w) =
        degPt E.sset E.pt 1 := by rw [kx_ff_1_1_2, w1, kx_face_degPt]
    have q2 : E.sset.face 1 ⟨2, by decide⟩ (E.sset.face 2 ⟨2, by decide⟩ w) =
        degPt E.sset E.pt 1 := by rw [← kx_ff_1_2_3, w3, sa2]
    refine ⟨pi2Mk ⟨E.sset.face 2 ⟨2, by decide⟩ w, q0, q1, q2⟩, ?_⟩
    show pi2Mk _ = pi2Mk α
    congr 1
    apply Subtype.ext
    show p.map 2 (E.sset.face 2 ⟨2, by decide⟩ w) = α.val
    rw [p.map_face, hwp, kx_fd_2_2_2]
  · rintro ⟨a, ha⟩
    induction a using Quot.ind with
    | mk α' =>
    have hx : ∀ i : Fin 3, B.sset.face 1 i (p.map 2 α'.val) = degPt B.sset B.pt 1 := by
      intro i
      rw [← p.map_face]
      fin_cases i
      · simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, α'.property.1, kx_pmap_degPt]
      · simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, α'.property.2.1, kx_pmap_degPt]
      · simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, α'.property.2.2, kx_pmap_degPt]
    have hx0 := hx ⟨0, by decide⟩
    have hx1 := hx ⟨1, by decide⟩
    have hx2 := hx ⟨2, by decide⟩
    rw [← ha]
    show pi1Mk _ = pi1Mk _
    let β : Sphere2 B := ⟨p.map 2 α'.val, hx0, hx1, hx2⟩
    have sb := kx_sig_spec p hp β
    obtain ⟨ρ, hρ, r2, r1, r0⟩ := kx_W p hp (B.sset.degen 2 ⟨2, by decide⟩ (p.map 2 α'.val))
      (by simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, hx1]) (by simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, hx0])
      (kx_sig p hp β) α'.val (by rw [sb.1, kx_fd_2_3_2]) (by rw [kx_fd_2_2_2])
      sb.2.1 sb.2.2 α'.property.2.1 α'.property.2.2
    apply Quot.sound
    refine kx_pi1F p _ _ ρ hρ r2 (r1.trans ?_) r0
    rw [α'.property.1]
    exact (kx_fib_degPt p 1).symm

theorem kx_ex2 {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap)
    (hB : IsKanComplex B.sset) :
    IsPointedExact (pi1One E) (kx_d2 p hp) (pi1Map (fiberIncl p)) := by
  have hE := kx_E_kan p hp hB
  have hF := kx_F_kan p hp
  intro y
  induction y using Quot.ind with
  | mk l =>
  constructor
  · intro h
    obtain ⟨η, hη2, hη1, hη0⟩ := kx_pi1_of_eqv hE (Quot.eqvGen_exact h)
    have lp : p.map 1 l.val.val = degPt B.sset B.pt 1 := l.val.property
    have l0 : E.sset.face 0 ⟨0, by decide⟩ l.val.val = E.pt := congrArg Subtype.val l.property.1
    have l1 : E.sset.face 0 ⟨1, by decide⟩ l.val.val = E.pt := congrArg Subtype.val l.property.2
    have hη1' : E.sset.face 1 ⟨1, by decide⟩ η = degPt E.sset E.pt 1 := hη1
    have hη2' : E.sset.face 1 ⟨2, by decide⟩ η = l.val.val := hη2
    have q0 : B.sset.face 1 ⟨0, by decide⟩ (p.map 2 η) = degPt B.sset B.pt 1 := by
      rw [← p.map_face, hη0, kx_pmap_degPt]
    have q1 : B.sset.face 1 ⟨1, by decide⟩ (p.map 2 η) = degPt B.sset B.pt 1 := by
      rw [← p.map_face, hη1', kx_pmap_degPt]
    have q2 : B.sset.face 1 ⟨2, by decide⟩ (p.map 2 η) = degPt B.sset B.pt 1 := by
      rw [← p.map_face, hη2', lp]
    let α : Sphere2 B := ⟨p.map 2 η, q0, q1, q2⟩
    refine ⟨pi2Mk α, ?_⟩
    show pi1Mk (kx_loopOf p hp α) = pi1Mk l
    have sa := kx_sig_spec p hp α
    have sa0 : p.map 2 (kx_sig p hp α) = p.map 2 η := sa.1
    have sa1 := sa.2.1
    have sa2 := sa.2.2
    have lam := kx_d0_loop p (kx_sig p hp α) sa1 sa2
    have lam0 := lam.1
    have lam1 := lam.2
    obtain ⟨w, hwp, hw⟩ := hp.fill3 ⟨3, by decide⟩
      (fun i _ => kx_sel4 (E.sset.degen 1 ⟨1, by decide⟩
          (E.sset.face 1 ⟨0, by decide⟩ (kx_sig p hp α))) η (kx_sig p hp α) η i)
      (B.sset.degen 2 ⟨1, by decide⟩ (p.map 2 η)) (by
        intro i hi
        fin_cases i <;> simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, p.map_face, p.map_degen, sa0, q0, q2] at hi ⊢) (by
        intro i j hi hj hij
        fin_cases i <;> fin_cases j <;>
          simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, hη0, hη1', sa1, sa2, lam0, lam1] at hi hj hij ⊢)
    have w0 := hw ⟨0, by decide⟩ (by decide)
    have w1 := hw ⟨1, by decide⟩ (by decide)
    have w2 := hw ⟨2, by decide⟩ (by decide)
    simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2] at w0 w1 w2
    have hρp : p.map 2 (E.sset.face 2 ⟨3, by decide⟩ w) = degPt B.sset B.pt 2 := by
      rw [p.map_face, hwp]; simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, q2]
    let ρF : (PointedFiber p).sset.obj 2 := ⟨E.sset.face 2 ⟨3, by decide⟩ w, hρp⟩
    apply Quot.sound
    refine kx_pi1_k4 hF _ _ ρF ?_ ?_ ?_
    · apply Subtype.ext
      show E.sset.face 1 ⟨2, by decide⟩ (E.sset.face 2 ⟨3, by decide⟩ w) = _
      rw [kx_ff_1_2_3, w2, sa2, kx_fib_degPt]
    · apply Subtype.ext
      show E.sset.face 1 ⟨1, by decide⟩ (E.sset.face 2 ⟨3, by decide⟩ w) = _
      rw [kx_ff_1_1_3, w1, hη2']
    · apply Subtype.ext
      show E.sset.face 1 ⟨0, by decide⟩ (E.sset.face 2 ⟨3, by decide⟩ w) = _
      rw [kx_ff_1_0_3, w0, kx_fd_1_2_1]
      rfl
  · rintro ⟨a, ha⟩
    rw [← ha]
    induction a using Quot.ind with
    | mk α =>
    show pi1Mk _ = pi1Mk (loop1One E)
    apply Quot.sound
    have sa := kx_sig_spec p hp α
    exact kx_pi1_k4 hE _ _ (kx_sig p hp α) sa.2.2 sa.2.1 rfl

theorem kx_ex3 {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap)
    (hB : IsKanComplex B.sset) :
    IsPointedExact (pi1One B) (pi1Map (fiberIncl p)) (pi1Map p) := by
  intro x
  induction x using Quot.ind with
  | mk e =>
  constructor
  · intro h
    obtain ⟨η, hη2, hη1, hη0⟩ := kx_pi1_of_eqv hB (Quot.eqvGen_exact h)
    have hη1' : B.sset.face 1 ⟨1, by decide⟩ η = degPt B.sset B.pt 1 := hη1
    have hη2' : B.sset.face 1 ⟨2, by decide⟩ η = p.map 1 e.val := hη2
    have e0 := e.property.1
    have e1 := e.property.2
    obtain ⟨σ, hσp, hσ⟩ := hp.fill2 ⟨1, by decide⟩
      (fun i _ => kx_sel3 (degPt E.sset E.pt 1) e.val e.val i) η (by
        intro i hi
        fin_cases i <;> simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, kx_pmap_degPt, hη0, hη2'] at hi ⊢) (by
        intro i j hi hj hij
        fin_cases i <;> fin_cases j <;> simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, e0, e1] at hi hj hij ⊢)
    have s0 := hσ ⟨0, by decide⟩ (by decide)
    have s2 := hσ ⟨2, by decide⟩ (by decide)
    simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2] at s0 s2
    have lp : p.map 1 (E.sset.face 1 ⟨1, by decide⟩ σ) = degPt B.sset B.pt 1 := by
      rw [p.map_face, hσp, hη1']
    have l0 : E.sset.face 0 ⟨0, by decide⟩ (E.sset.face 1 ⟨1, by decide⟩ σ) = E.pt := by
      rw [kx_ff_0_0_1, s0, kx_face_degPt]; rfl
    have l1 : E.sset.face 0 ⟨1, by decide⟩ (E.sset.face 1 ⟨1, by decide⟩ σ) = E.pt := by
      rw [← kx_ff_0_1_2, s2, e1]
    refine ⟨pi1Mk (kx_mkFLoop p _ lp l0 l1), ?_⟩
    show pi1Mk _ = pi1Mk e
    exact (Quot.sound ⟨σ, s2, rfl, s0⟩).symm
  · rintro ⟨a, ha⟩
    rw [← ha]
    induction a using Quot.ind with
    | mk l =>
    show pi1Mk _ = pi1Mk (loop1One B)
    congr 1
    exact Subtype.ext l.val.property


theorem kx_lift1 {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap)
    (l : Loop1 B) : ∃ x : E.sset.obj 1, p.map 1 x = l.val ∧
      E.sset.face 0 ⟨1, by decide⟩ x = E.pt := by
  obtain ⟨x, hx1, hx2⟩ := hp.fill1 ⟨0, by decide⟩ E.pt l.val (p.map_pt.trans l.property.2.symm)
  exact ⟨x, hx1, hx2⟩

/-- chosen lift of a loop -/
noncomputable def kx_lsig {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap) (l : Loop1 B) : E.sset.obj 1 :=
  Classical.choose (kx_lift1 p hp l)

theorem kx_lsig_spec {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap) (l : Loop1 B) :
    p.map 1 (kx_lsig p hp l) = l.val ∧ E.sset.face 0 ⟨1, by decide⟩ (kx_lsig p hp l) = E.pt :=
  Classical.choose_spec (kx_lift1 p hp l)

/-- endpoint of the lift, in the fiber -/
noncomputable def kx_vtx {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap) (l : Loop1 B) : (PointedFiber p).sset.obj 0 :=
  ⟨E.sset.face 0 ⟨0, by decide⟩ (kx_lsig p hp l), by
    show p.map 0 (E.sset.face 0 ⟨0, by decide⟩ (kx_lsig p hp l)) = B.pt
    rw [p.map_face, (kx_lsig_spec p hp l).1, l.property.1]⟩

theorem kx_D1W {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap)
    (σ : B.sset.obj 2) (h0 : B.sset.face 1 ⟨0, by decide⟩ σ = degPt B.sset B.pt 1)
    (x1 x2 : E.sset.obj 1) (hx1 : p.map 1 x1 = B.sset.face 1 ⟨2, by decide⟩ σ)
    (hx2 : p.map 1 x2 = B.sset.face 1 ⟨1, by decide⟩ σ)
    (e1 : E.sset.face 0 ⟨1, by decide⟩ x1 = E.pt) (e2 : E.sset.face 0 ⟨1, by decide⟩ x2 = E.pt)
    (v1 v2 : (PointedFiber p).sset.obj 0)
    (hv1 : v1.val = E.sset.face 0 ⟨0, by decide⟩ x1)
    (hv2 : v2.val = E.sset.face 0 ⟨0, by decide⟩ x2) :
    Pi0Rel (PointedFiber p).sset v1 v2 := by
  obtain ⟨w, hwp, hw⟩ := hp.fill2 ⟨0, by decide⟩ (fun i _ => kx_sel3 x1 x2 x1 i) σ (by
      intro i hi
      fin_cases i <;> simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, hx1, hx2] at hi ⊢) (by
      intro i j hi hj hij
      fin_cases i <;> fin_cases j <;> simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, e1, e2] at hi hj hij ⊢)
  have w1 := hw ⟨1, by decide⟩ (by decide)
  have w2 := hw ⟨2, by decide⟩ (by decide)
  simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2] at w1 w2
  have gp : p.map 1 (E.sset.face 1 ⟨0, by decide⟩ w) = degPt B.sset B.pt 1 := by
    rw [p.map_face, hwp, h0]
  refine ⟨⟨E.sset.face 1 ⟨0, by decide⟩ w, gp⟩, ?_, ?_⟩
  · apply Subtype.ext
    show E.sset.face 0 ⟨1, by decide⟩ (E.sset.face 1 ⟨0, by decide⟩ w) = v1.val
    rw [← kx_ff_0_0_2, w2, hv1]
  · apply Subtype.ext
    show E.sset.face 0 ⟨0, by decide⟩ (E.sset.face 1 ⟨0, by decide⟩ w) = v2.val
    rw [← kx_ff_0_0_1, w1, hv2]

theorem kx_s1_faces {X : PointedSSet} (l : Loop1 X) :
    X.sset.face 1 ⟨0, by decide⟩ (X.sset.degen 1 ⟨1, by decide⟩ l.val) = degPt X.sset X.pt 1 ∧
    X.sset.face 1 ⟨1, by decide⟩ (X.sset.degen 1 ⟨1, by decide⟩ l.val) = l.val ∧
    X.sset.face 1 ⟨2, by decide⟩ (X.sset.degen 1 ⟨1, by decide⟩ l.val) = l.val := by
  refine ⟨?_, kx_fd_1_1_1 _ _, kx_fd_1_2_1 _ _⟩
  rw [kx_fd_1_0_1, l.property.1, kx_degen0]

theorem kx_d1_wd {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap)
    (l1 l2 : Loop1 B) (h : Pi1Rel B l1 l2) :
    pi0Mk (kx_vtx p hp l1) = pi0Mk (kx_vtx p hp l2) := by
  obtain ⟨σ, h2, h1, h0⟩ := h
  have s1 := kx_lsig_spec p hp l1
  have s2 := kx_lsig_spec p hp l2
  exact Quot.sound (kx_D1W p hp σ h0 _ _ (s1.1.trans h2.symm) (s2.1.trans h1.symm) s1.2 s2.2
    _ _ rfl rfl)

/-- connecting map `∂₁` -/
noncomputable def kx_d1 {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap) : Pi1 B → Pi0 (PointedFiber p).sset :=
  Quot.lift (fun l => pi0Mk (kx_vtx p hp l)) (fun l1 l2 h => kx_d1_wd p hp l1 l2 h)

theorem kx_ex4 {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap) :
    IsPointedExact (pi0Mk (PointedFiber p).pt) (pi1Map p) (kx_d1 p hp) := by
  intro b
  induction b using Quot.ind with
  | mk l =>
  constructor
  · intro h
    obtain ⟨γ, g1, g0⟩ := kx_pi0_of_eqv (kx_F_kan p hp) (Quot.eqvGen_exact h)
    have g1' : E.sset.face 0 ⟨1, by decide⟩ γ.val =
        E.sset.face 0 ⟨0, by decide⟩ (kx_lsig p hp l) := congrArg Subtype.val g1
    have g0' : E.sset.face 0 ⟨0, by decide⟩ γ.val = E.pt := congrArg Subtype.val g0
    have gp : p.map 1 γ.val = degPt B.sset B.pt 1 := γ.property
    have s := kx_lsig_spec p hp l
    have s0 := s.1
    have s1 := s.2
    have l0 := l.property.1
    obtain ⟨σ, hσp, hσ⟩ := hp.fill2 ⟨1, by decide⟩
      (fun i _ => kx_sel3 γ.val (kx_lsig p hp l) (kx_lsig p hp l) i)
      (B.sset.degen 1 ⟨1, by decide⟩ l.val) (by
        intro i hi
        fin_cases i <;> simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, gp, s0, l0] at hi ⊢) (by
        intro i j hi hj hij
        fin_cases i <;> fin_cases j <;> simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2, g1'] at hi hj hij ⊢)
    have w0 := hσ ⟨0, by decide⟩ (by decide)
    have w2 := hσ ⟨2, by decide⟩ (by decide)
    simp only [kx_sel3, kx_sel4, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Fin.mk.injEq, ne_eq, not_true_eq_false, not_false_eq_true, kx_face_degPt, kx_degen_degPt, kx_degen0, kx_degPt_zero, kx_fd_0_0_0, kx_fd_0_1_0, kx_fd_1_0_0, kx_fd_1_1_0, kx_fd_1_2_0, kx_fd_1_0_1, kx_fd_1_1_1, kx_fd_1_2_1, kx_fd_2_0_0, kx_fd_2_1_0, kx_fd_2_2_0, kx_fd_2_3_0, kx_fd_2_0_1, kx_fd_2_1_1, kx_fd_2_2_1, kx_fd_2_3_1, kx_fd_2_0_2, kx_fd_2_1_2, kx_fd_2_2_2, kx_fd_2_3_2] at w0 w2
    have q0 : E.sset.face 0 ⟨0, by decide⟩ (E.sset.face 1 ⟨1, by decide⟩ σ) = E.pt := by
      rw [kx_ff_0_0_1, w0, g0']
    have q1 : E.sset.face 0 ⟨1, by decide⟩ (E.sset.face 1 ⟨1, by decide⟩ σ) = E.pt := by
      rw [← kx_ff_0_1_2, w2, s1]
    refine ⟨pi1Mk ⟨E.sset.face 1 ⟨1, by decide⟩ σ, q0, q1⟩, ?_⟩
    show pi1Mk _ = pi1Mk l
    congr 1
    apply Subtype.ext
    show p.map 1 (E.sset.face 1 ⟨1, by decide⟩ σ) = l.val
    rw [p.map_face, hσp, kx_fd_1_1_1]
  · rintro ⟨a, ha⟩
    rw [← ha]
    induction a using Quot.ind with
    | mk e =>
    show pi0Mk _ = pi0Mk _
    let pe : Loop1 B := ⟨p.map 1 e.val, by rw [← p.map_face, e.property.1, p.map_pt],
      by rw [← p.map_face, e.property.2, p.map_pt]⟩
    have s := kx_lsig_spec p hp pe
    have f := kx_s1_faces pe
    apply Quot.sound
    exact kx_D1W p hp (B.sset.degen 1 ⟨1, by decide⟩ pe.val) f.1 (kx_lsig p hp pe) e.val
      (s.1.trans f.2.2.symm) (f.2.1.symm) s.2 e.property.2 _ _ rfl e.property.1.symm

theorem kx_ex5 {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap)
    (hB : IsKanComplex B.sset) :
    IsPointedExact (pi0Mk E.pt) (kx_d1 p hp) (pi0Map (fiberIncl p).toSSetMap) := by
  have hE := kx_E_kan p hp hB
  intro x
  induction x using Quot.ind with
  | mk v =>
  constructor
  · intro h
    have h1 := kx_pi0_of_eqv hE (Quot.eqvGen_exact h)
    obtain ⟨γ, g1, g0⟩ := kx_pi0_eucl hE h1 (kx_pi0_refl E.sset v.val)
    have vp : p.map 0 v.val = B.pt := v.property
    let l : Loop1 B := ⟨p.map 1 γ, by rw [← p.map_face, g0, vp], by
      rw [← p.map_face, g1, p.map_pt]⟩
    refine ⟨pi1Mk l, ?_⟩
    show pi0Mk _ = pi0Mk v
    have s := kx_lsig_spec p hp l
    have f := kx_s1_faces l
    apply Quot.sound
    exact kx_D1W p hp (B.sset.degen 1 ⟨1, by decide⟩ l.val) f.1 (kx_lsig p hp l) γ
      (s.1.trans f.2.2.symm) (f.2.1.symm) s.2 g1 _ _ rfl g0.symm
  · rintro ⟨a, ha⟩
    rw [← ha]
    induction a using Quot.ind with
    | mk l =>
    show pi0Mk _ = pi0Mk E.pt
    have s := kx_lsig_spec p hp l
    exact (Quot.sound ⟨kx_lsig p hp l, s.2, rfl⟩).symm

theorem kx_LES {E B : PointedSSet} (p : PointedSSetMap E B) (hp : IsKanFibration p.toSSetMap)
    (hB : IsKanComplex B.sset) : HasHomotopyLES p :=
  ⟨kx_d2 p hp, kx_d1 p hp, kx_ex1 p hp, kx_ex2 p hp hB, kx_ex3 p hp hB, kx_ex4 p hp,
    kx_ex5 p hp hB⟩


/-- the Mathlib group structure -/
instance kx_grp (A : AbGrp) : AddCommGroup A.Carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  sub a b := A.add a (A.neg b)
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero a := by
    show A.add a A.zero = a
    rw [A.add_comm, A.zero_add]
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl

theorem kx_ga (A : AbGrp) (a b : A.Carrier) : A.add a b = a + b := rfl
theorem kx_gn (A : AbGrp) (a : A.Carrier) : A.neg a = -a := rfl
theorem kx_gz (A : AbGrp) : A.zero = 0 := rfl

theorem kx_c_alt (A : AbGrp) (n : Nat) (c : Cochain1 A n) (i j : Fin (n + 1)) (h : j < i) :
    c.val i j = -(c.val j i) := c.property.2 j i

theorem kx_c_diag (A : AbGrp) (n : Nat) (c : Cochain1 A n) (i : Fin (n + 1)) :
    c.val i i = 0 := c.property.1 i

theorem kx_k_alt1 (A : AbGrp) (n : Nat) (f : Cocycle2 A n) (i j k : Fin (n + 1)) (h : j < i) :
    f.val i j k = -(f.val j i k) := f.property.2.2.2.1 j i k

theorem kx_k_alt2 (A : AbGrp) (n : Nat) (f : Cocycle2 A n) (i j k : Fin (n + 1)) (h : k < j) :
    f.val i j k = -(f.val i k j) := f.property.2.2.2.2.1 i k j

theorem kx_k_d1 (A : AbGrp) (n : Nat) (f : Cocycle2 A n) (i j : Fin (n + 1)) :
    f.val i i j = 0 := f.property.1 i j
theorem kx_k_d2 (A : AbGrp) (n : Nat) (f : Cocycle2 A n) (i j : Fin (n + 1)) :
    f.val i j j = 0 := f.property.2.1 i j
theorem kx_k_d3 (A : AbGrp) (n : Nat) (f : Cocycle2 A n) (i j : Fin (n + 1)) :
    f.val i j i = 0 := f.property.2.2.1 i j

theorem kx_k_coc (A : AbGrp) (n : Nat) (f : Cocycle2 A n) (i j k l : Fin (n + 1)) :
    f.val j k l - f.val i k l + f.val i j l - f.val i j k = 0 := by
  have := f.property.2.2.2.2.2 i j k l
  simp only [kx_ga, kx_gn, kx_gz] at this
  rw [← this]; abel

theorem kx_c1_ext0 (A : AbGrp) (c d : Cochain1 A 0) : c = d := by
  apply Subtype.ext; funext u v
  fin_cases u; fin_cases v
  simp [kx_c_diag]

theorem kx_c1_ext1 (A : AbGrp) (c d : Cochain1 A 1) (h : c.val 0 1 = d.val 0 1) : c = d := by
  apply Subtype.ext; funext u v
  fin_cases u <;> fin_cases v <;> simp [kx_c_diag, kx_c_alt A 1 c 1 0 (by decide),
    kx_c_alt A 1 d 1 0 (by decide), h]

theorem kx_c1_ext2 (A : AbGrp) (c d : Cochain1 A 2) (h01 : c.val 0 1 = d.val 0 1)
    (h02 : c.val 0 2 = d.val 0 2) (h12 : c.val 1 2 = d.val 1 2) : c = d := by
  apply Subtype.ext; funext u v
  fin_cases u <;> fin_cases v <;> simp [kx_c_diag, kx_c_alt A 2 c 1 0 (by decide),
    kx_c_alt A 2 d 1 0 (by decide), kx_c_alt A 2 c 2 0 (by decide),
    kx_c_alt A 2 d 2 0 (by decide), kx_c_alt A 2 c 2 1 (by decide),
    kx_c_alt A 2 d 2 1 (by decide), h01, h02, h12]

theorem kx_k2_ext1 (A : AbGrp) (f g : Cocycle2 A 1) : f = g := by
  apply Subtype.ext; funext u v w
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp [kx_k_d1, kx_k_d2, kx_k_d3]

theorem kx_k2_ext2 (A : AbGrp) (f g : Cocycle2 A 2) (h : f.val 0 1 2 = g.val 0 1 2) :
    f = g := by
  apply Subtype.ext; funext u v w
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    simp [kx_k_d1, kx_k_d2, kx_k_d3, kx_k_alt1 A 2 f, kx_k_alt2 A 2 f, kx_k_alt1 A 2 g,
      kx_k_alt2 A 2 g, h]

theorem kx_k2_ext3 (A : AbGrp) (f g : Cocycle2 A 3) (h012 : f.val 0 1 2 = g.val 0 1 2)
    (h013 : f.val 0 1 3 = g.val 0 1 3) (h023 : f.val 0 2 3 = g.val 0 2 3)
    (h123 : f.val 1 2 3 = g.val 1 2 3) : f = g := by
  apply Subtype.ext; funext u v w
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    simp [kx_k_d1, kx_k_d2, kx_k_d3, kx_k_alt1 A 3 f, kx_k_alt2 A 3 f, kx_k_alt1 A 3 g,
      kx_k_alt2 A 3 g, h012, h013, h023, h123]


/-- cochain from upper-triangular data -/
def kx_mkC (A : AbGrp) (n : Nat) (g : Fin (n + 1) → Fin (n + 1) → A.Carrier) : Cochain1 A n :=
  ⟨fun u v => if u < v then g u v else if v < u then -(g v u) else 0, fun i => by simp [kx_gz], by
    intro i j
    show (if j < i then g j i else if i < j then -(g i j) else 0) =
      -(if i < j then g i j else if j < i then -(g j i) else 0)
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_gt h, kx_gn]
    · subst h; simp [kx_gn, kx_gz]
    · simp [h, not_lt_of_gt h, kx_gn]⟩

theorem kx_mkC_val (A : AbGrp) (n : Nat) (g : Fin (n + 1) → Fin (n + 1) → A.Carrier)
    (u v : Fin (n + 1)) (h : u < v) : (kx_mkC A n g).val u v = g u v := by
  simp [kx_mkC, h]

theorem kx_ekf (A : AbGrp) (n : Nat) (i : Fin (n + 2)) (c : (EK1Pointed A).sset.obj (n + 1))
    (u v : Fin (n + 1)) :
    (((EK1Pointed A).sset.face n i c : Cochain1 A n)).val u v =
      (c : Cochain1 A (n + 1)).val (deltaMap n i u) (deltaMap n i v) := rfl

theorem kx_pmv (A : AbGrp) (n : Nat) (c : (EK1Pointed A).sset.obj n) (u v w : Fin (n + 1)) :
    (((coboundaryMap A).map n c : Cocycle2 A n)).val u v w =
      (c : Cochain1 A n).val v w - (c : Cochain1 A n).val u w + (c : Cochain1 A n).val u v := by
  show A.add _ (A.add (A.neg _) _) = _
  simp only [kx_ga, kx_gn]; abel

theorem kx_k2f (A : AbGrp) (n : Nat) (i : Fin (n + 2)) (f : (K2Pointed A).sset.obj (n + 1))
    (u v w : Fin (n + 1)) :
    (((K2Pointed A).sset.face n i f : Cocycle2 A n)).val u v w =
      (f : Cocycle2 A (n + 1)).val (deltaMap n i u) (deltaMap n i v) (deltaMap n i w) := rfl

theorem kx_cob_fill2 (A : AbGrp) (k : Fin 3)
    (f : (i : Fin 3) → i ≠ k → (EK1Pointed A).sset.obj 1) (b : (K2Pointed A).sset.obj 2) :
    ∃ x : (EK1Pointed A).sset.obj 2, (coboundaryMap A).map 2 x = b ∧
      ∀ (i : Fin 3) (hi : i ≠ k), (EK1Pointed A).sset.face 1 i x = f i hi := by
  let F : Fin 3 → A.Carrier := fun i => if h : i ≠ k then (f i h : Cochain1 A 1).val 0 1 else 0
  let β : A.Carrier := (b : Cocycle2 A 2).val 0 1 2
  let x01 : A.Carrier := if k.val = 2 then β - F 0 + F 1 else F 2
  let x02 : A.Carrier := if k.val = 1 then F 0 + F 2 - β else F 1
  let x12 : A.Carrier := if k.val = 0 then β + F 1 - F 2 else F 0
  let g : Fin 3 → Fin 3 → A.Carrier := fun u v =>
    if u.val = 0 ∧ v.val = 1 then x01 else if u.val = 0 ∧ v.val = 2 then x02 else x12
  refine ⟨kx_mkC A 2 g, ?_, ?_⟩
  · apply kx_k2_ext2
    erw [kx_pmv, kx_mkC_val _ _ _ _ _ (by decide), kx_mkC_val _ _ _ _ _ (by decide),
      kx_mkC_val _ _ _ _ _ (by decide)]
    simp only [g, x01, x02, x12]
    fin_cases k <;> simp <;> abel
  · intro i hi
    apply kx_c1_ext1
    erw [kx_ekf]
    fin_cases k <;> fin_cases i <;> simp [deltaMap] at hi ⊢ <;>
      simp [kx_mkC_val, g, x01, x02, x12, F]


theorem kx_cob_fill3 (A : AbGrp) (k : Fin 4)
    (f : (i : Fin 4) → i ≠ k → (EK1Pointed A).sset.obj 2) (b : (K2Pointed A).sset.obj 3)
    (hpf : ∀ (i : Fin 4) (hi : i ≠ k), (coboundaryMap A).map 2 (f i hi) = (K2Pointed A).sset.face 2 i b)
    (hc : ∀ (i j : Fin 4) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val),
      (EK1Pointed A).sset.face 1 ⟨i.val, by omega⟩ (f j hj) =
      (EK1Pointed A).sset.face 1 ⟨j.val - 1, by omega⟩ (f i hi)) :
    ∃ x : (EK1Pointed A).sset.obj 3, (coboundaryMap A).map 3 x = b ∧
      ∀ (i : Fin 4) (hi : i ≠ k), (EK1Pointed A).sset.face 2 i x = f i hi := by
  have hv : ∀ (a c : Fin 4) (ha : a ≠ k) (hc' : c ≠ k) (hac : a.val < c.val),
      (f c hc' : Cochain1 A 2).val (deltaMap 1 ⟨a.val, by omega⟩ 0) (deltaMap 1 ⟨a.val, by omega⟩ 1) =
      (f a ha : Cochain1 A 2).val (deltaMap 1 ⟨c.val - 1, by omega⟩ 0)
        (deltaMap 1 ⟨c.val - 1, by omega⟩ 1) :=
    fun a c ha hc' hac => congrArg (fun z : Cochain1 A 1 => z.val 0 1) (hc a c ha hc' hac)
  have hpv : ∀ (i : Fin 4) (hi : i ≠ k),
      (f i hi : Cochain1 A 2).val 1 2 - (f i hi : Cochain1 A 2).val 0 2 +
        (f i hi : Cochain1 A 2).val 0 1 =
      (b : Cocycle2 A 3).val (deltaMap 2 i 0) (deltaMap 2 i 1) (deltaMap 2 i 2) := by
    intro i hi
    have : ((coboundaryMap A).map 2 (f i hi) : Cocycle2 A 2).val 0 1 2 =
        ((K2Pointed A).sset.face 2 i b : Cocycle2 A 2).val 0 1 2 := by rw [hpf i hi]
    erw [kx_pmv] at this
    exact this
  have co := kx_k_coc A 3 b 0 1 2 3
  let F : Fin 4 → Fin 3 → Fin 3 → A.Carrier := fun i u v =>
    if h : i ≠ k then (f i h : Cochain1 A 2).val u v else 0
  let x01 : A.Carrier := if k.val = 3 then F 2 0 1 else F 3 0 1
  let x02 : A.Carrier := if k.val = 3 then F 1 0 1 else F 3 0 2
  let x03 : A.Carrier := if k.val = 2 then F 1 0 2 else F 2 0 2
  let x12 : A.Carrier := if k.val = 3 then F 0 0 1 else F 3 1 2
  let x13 : A.Carrier := if k.val = 2 then F 0 0 2 else F 2 1 2
  let x23 : A.Carrier := if k.val = 1 then F 0 1 2 else F 1 1 2
  let g : Fin 4 → Fin 4 → A.Carrier := fun u v =>
    if u.val = 0 ∧ v.val = 1 then x01 else if u.val = 0 ∧ v.val = 2 then x02 else
    if u.val = 0 ∧ v.val = 3 then x03 else if u.val = 1 ∧ v.val = 2 then x12 else
    if u.val = 1 ∧ v.val = 3 then x13 else x23
  fin_cases k
  · -- k = 0
    have v12 := hv ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    have v13 := hv ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide)
    have v23 := hv ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide)
    have p1 := hpv ⟨1, by decide⟩ (by decide)
    have p2 := hpv ⟨2, by decide⟩ (by decide)
    have p3 := hpv ⟨3, by decide⟩ (by decide)
    simp [deltaMap] at v12 v13 v23 p1 p2 p3
    simp only [v12, v13, v23] at p1 p2 p3
    refine ⟨kx_mkC A 3 g, ?_, ?_⟩
    · apply kx_k2_ext3
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v12, v13, v23]
        linear_combination (norm := module) p3
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v12, v13, v23]
        linear_combination (norm := module) p2
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v12, v13, v23]
        linear_combination (norm := module) p1
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v12, v13, v23]
        linear_combination (norm := module) (1 : ℤ) • p1 + (-1 : ℤ) • p2 + (1 : ℤ) • p3 + (-1 : ℤ) • co
    · intro i hi
      fin_cases i <;> simp at hi <;> apply kx_c1_ext2 <;> erw [kx_ekf] <;>
        simp [deltaMap, kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v12, v13, v23]
  · -- k = 1
    have v02 := hv ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    have v03 := hv ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide)
    have v23 := hv ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide)
    have p0 := hpv ⟨0, by decide⟩ (by decide)
    have p2 := hpv ⟨2, by decide⟩ (by decide)
    have p3 := hpv ⟨3, by decide⟩ (by decide)
    simp [deltaMap] at v02 v03 v23 p0 p2 p3
    simp only [v02, v03, v23] at p0 p2 p3
    refine ⟨kx_mkC A 3 g, ?_, ?_⟩
    · apply kx_k2_ext3
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v02, v03, v23]
        linear_combination (norm := module) p3
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v02, v03, v23]
        linear_combination (norm := module) p2
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v02, v03, v23]
        linear_combination (norm := module) (1 : ℤ) • p0 + (1 : ℤ) • p2 + (-1 : ℤ) • p3 + (1 : ℤ) • co
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v02, v03, v23]
        linear_combination (norm := module) p0
    · intro i hi
      fin_cases i <;> simp at hi <;> apply kx_c1_ext2 <;> erw [kx_ekf] <;>
        simp [deltaMap, kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v02, v03, v23]
  · -- k = 2
    have v01 := hv ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide)
    have v03 := hv ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide)
    have v13 := hv ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide)
    have p0 := hpv ⟨0, by decide⟩ (by decide)
    have p1 := hpv ⟨1, by decide⟩ (by decide)
    have p3 := hpv ⟨3, by decide⟩ (by decide)
    simp [deltaMap] at v01 v03 v13 p0 p1 p3
    simp only [v01, v03, v13] at p0 p1 p3
    refine ⟨kx_mkC A 3 g, ?_, ?_⟩
    · apply kx_k2_ext3
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v01, v03, v13]
        linear_combination (norm := module) p3
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v01, v03, v13]
        linear_combination (norm := module) (-1 : ℤ) • p0 + (1 : ℤ) • p1 + (1 : ℤ) • p3 + (-1 : ℤ) • co
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v01, v03, v13]
        linear_combination (norm := module) p1
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v01, v03, v13]
        linear_combination (norm := module) p0
    · intro i hi
      fin_cases i <;> simp at hi <;> apply kx_c1_ext2 <;> erw [kx_ekf] <;>
        simp [deltaMap, kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v01, v03, v13]
  · -- k = 3
    have v01 := hv ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide)
    have v02 := hv ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    have v12 := hv ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    have p0 := hpv ⟨0, by decide⟩ (by decide)
    have p1 := hpv ⟨1, by decide⟩ (by decide)
    have p2 := hpv ⟨2, by decide⟩ (by decide)
    simp [deltaMap] at v01 v02 v12 p0 p1 p2
    simp only [v01, v02, v12] at p0 p1 p2
    refine ⟨kx_mkC A 3 g, ?_, ?_⟩
    · apply kx_k2_ext3
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v01, v02, v12]
        linear_combination (norm := module) (1 : ℤ) • p0 + (-1 : ℤ) • p1 + (1 : ℤ) • p2 + (1 : ℤ) • co
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v01, v02, v12]
        linear_combination (norm := module) p2
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v01, v02, v12]
        linear_combination (norm := module) p1
      · erw [kx_pmv]
        simp [kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v01, v02, v12]
        linear_combination (norm := module) p0
    · intro i hi
      fin_cases i <;> simp at hi <;> apply kx_c1_ext2 <;> erw [kx_ekf] <;>
        simp [deltaMap, kx_mkC_val, g, x01, x02, x03, x12, x13, x23, F, v01, v02, v12]


theorem kx_k2_ext0 (A : AbGrp) (f g : Cocycle2 A 0) : f = g := by
  apply Subtype.ext; funext u v w
  fin_cases u; fin_cases v; fin_cases w
  simp [kx_k_d1]

theorem kx_cob_fib (A : AbGrp) : IsKanFibration (coboundaryMap A).toSSetMap := by
  refine ⟨?_, ?_, ?_⟩
  · intro k e b _
    exact ⟨(EK1Pointed A).sset.degen 0 ⟨0, by decide⟩ e, kx_k2_ext1 A _ _, kx_c1_ext0 A _ _⟩
  · intro k f b _ _
    exact kx_cob_fill2 A k f b
  · intro k f b hpf hc
    exact kx_cob_fill3 A k f b hpf hc

theorem kx_K2_kan (A : AbGrp) : IsKanComplex (K2SSet A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k e _ _
    exact ⟨(K2SSet A).degen 0 ⟨0, by decide⟩ e, rfl, kx_k2_ext0 A _ _⟩
  · intro k f _ _ _
    exact ⟨degPt (K2SSet A) (K2Pointed A).pt 2, rfl, fun i hi => kx_k2_ext1 A _ _⟩
  · intro k f _ _ _
    let Fa : Fin 4 → A.Carrier := fun i =>
      if h : i ≠ k then (f i h : Cocycle2 A 2).val 0 1 2 else 0
    let c12 : A.Carrier := if k.val = 3 then Fa 0 - Fa 1 + Fa 2 else Fa 3
    let c13 : A.Carrier := if k.val = 2 then Fa 1 + Fa 3 - Fa 0 else Fa 2
    let c23 : A.Carrier := if k.val = 1 then Fa 0 + Fa 2 - Fa 3 else Fa 1
    let g : Fin 4 → Fin 4 → A.Carrier := fun u v =>
      if u.val = 1 ∧ v.val = 2 then c12 else if u.val = 1 ∧ v.val = 3 then c13 else
      if u.val = 2 ∧ v.val = 3 then c23 else 0
    refine ⟨(coboundaryMap A).map 3 (kx_mkC A 3 g), rfl, ?_⟩
    intro i hi
    apply kx_k2_ext2
    erw [kx_k2f, kx_pmv]
    fin_cases k <;> fin_cases i <;> simp at hi <;>
      simp [deltaMap, kx_mkC_val, g, c12, c13, c23, Fa] <;> abel

theorem kx_ek_degPt (A : AbGrp) (n : Nat) (u v : Fin (n + 1)) :
    ((degPt (EK1Pointed A).sset (EK1Pointed A).pt n : Cochain1 A n)).val u v = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih _ _

theorem kx_k2_degPt (A : AbGrp) (n : Nat) (u v w : Fin (n + 1)) :
    ((degPt (K2Pointed A).sset (K2Pointed A).pt n : Cocycle2 A n)).val u v w = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih _ _ _

theorem kx_triv2E (A : AbGrp) : ∀ x : Pi2 (EK1Pointed A), x = pi2One (EK1Pointed A) := by
  intro x
  induction x using Quot.ind with
  | mk α =>
  apply congrArg pi2Mk
  apply Subtype.ext
  have h0 := congrArg (fun z : Cochain1 A 1 => z.val 0 1) α.property.1
  have h1 := congrArg (fun z : Cochain1 A 1 => z.val 0 1) α.property.2.1
  have h2 := congrArg (fun z : Cochain1 A 1 => z.val 0 1) α.property.2.2
  simp only [kx_ek_degPt] at h0 h1 h2
  erw [kx_ekf] at h0 h1 h2
  simp [deltaMap] at h0 h1 h2
  apply kx_c1_ext2
  · exact h2.trans (kx_ek_degPt A 2 0 1).symm
  · exact h1.trans (kx_ek_degPt A 2 0 2).symm
  · exact h0.trans (kx_ek_degPt A 2 1 2).symm

theorem kx_triv1E (A : AbGrp) : ∀ x : Pi1 (EK1Pointed A), x = pi1One (EK1Pointed A) := by
  intro x
  induction x using Quot.ind with
  | mk e =>
  apply Quot.sound
  let g : Fin 3 → Fin 3 → A.Carrier := fun u v =>
    if u.val = 0 ∧ v.val = 1 then (e.val : Cochain1 A 1).val 0 1 else 0
  refine ⟨kx_mkC A 2 g, ?_, ?_, ?_⟩
  · apply kx_c1_ext1; erw [kx_ekf]; try simp [deltaMap, kx_mkC_val, g]
  · apply kx_c1_ext1; erw [kx_ekf]; try simp [deltaMap, kx_mkC_val, g, kx_ek_degPt]
  · apply kx_c1_ext1; erw [kx_ekf]; try simp [deltaMap, kx_mkC_val, g, kx_ek_degPt]

theorem kx_triv1B (A : AbGrp) : ∀ x : Pi1 (K2Pointed A), x = pi1One (K2Pointed A) := by
  intro x
  induction x using Quot.ind with
  | mk e =>
  exact congrArg pi1Mk (Subtype.ext (kx_k2_ext1 A _ _))

theorem kx_triv0F (A : AbGrp) : ∀ x : Pi0 (PointedFiber (coboundaryMap A)).sset,
    x = pi0Mk (PointedFiber (coboundaryMap A)).pt := by
  intro x
  induction x using Quot.ind with
  | mk v =>
  exact congrArg pi0Mk (Subtype.ext (kx_c1_ext0 A _ _))


/-- the sphere with value `a` -/
def kx_sph (A : AbGrp) (a : A.Carrier) : Sphere2 (K2Pointed A) :=
  ⟨(coboundaryMap A).map 2 (kx_mkC A 2 (fun u v => if u.val = 1 ∧ v.val = 2 then a else 0)),
    kx_k2_ext1 A _ _, kx_k2_ext1 A _ _, kx_k2_ext1 A _ _⟩

theorem kx_sph_val (A : AbGrp) (a : A.Carrier) :
    ((kx_sph A a).val : Cocycle2 A 2).val 0 1 2 = a := by
  show ((coboundaryMap A).map 2 (kx_mkC A 2 (fun u v => if u.val = 1 ∧ v.val = 2 then a else 0))
    : Cocycle2 A 2).val 0 1 2 = a
  erw [kx_pmv]
  simp [kx_mkC_val]

theorem kx_eB_wd (A : AbGrp) (α β : Sphere2 (K2Pointed A)) (h : Pi2Rel (K2Pointed A) α β) :
    (α.val : Cocycle2 A 2).val 0 1 2 = (β.val : Cocycle2 A 2).val 0 1 2 := by
  obtain ⟨τ, h3, h2, h1, h0⟩ := h
  have e3 := congrArg (fun z : Cocycle2 A 2 => z.val 0 1 2) h3
  have e2 := congrArg (fun z : Cocycle2 A 2 => z.val 0 1 2) h2
  have e1 := congrArg (fun z : Cocycle2 A 2 => z.val 0 1 2) h1
  have e0 := congrArg (fun z : Cocycle2 A 2 => z.val 0 1 2) h0
  simp only [kx_k2_degPt] at e3 e2 e1 e0
  erw [kx_k2f] at e3 e2 e1 e0
  simp [deltaMap] at e3 e2 e1 e0
  have co := kx_k_coc A 3 τ 0 1 2 3
  rw [← e3, ← e2]
  linear_combination (norm := module) e0 - e1 - co

/-- `π₂(K(A,2)) → A` -/
def kx_eB (A : AbGrp) : Pi2 (K2Pointed A) → A.Carrier :=
  Quot.lift (fun α => (α.val : Cocycle2 A 2).val 0 1 2) (fun α β h => kx_eB_wd A α β h)

/-- the loop with value `a` in the fiber -/
def kx_floop (A : AbGrp) (a : A.Carrier) : Loop1 (PointedFiber (coboundaryMap A)) :=
  kx_mkFLoop (coboundaryMap A) (kx_mkC A 1 (fun _ _ => a)) (kx_k2_ext1 A _ _)
    (kx_c1_ext0 A _ _) (kx_c1_ext0 A _ _)

theorem kx_eF_wd (A : AbGrp) (l1 l2 : Loop1 (PointedFiber (coboundaryMap A)))
    (h : Pi1Rel (PointedFiber (coboundaryMap A)) l1 l2) :
    (l1.val.val : Cochain1 A 1).val 0 1 = (l2.val.val : Cochain1 A 1).val 0 1 := by
  obtain ⟨σ, h2, h1, h0⟩ := h
  have e2 := congrArg (fun z : (PointedFiber (coboundaryMap A)).sset.obj 1 =>
    (z.val : Cochain1 A 1).val 0 1) h2
  have e1 := congrArg (fun z : (PointedFiber (coboundaryMap A)).sset.obj 1 =>
    (z.val : Cochain1 A 1).val 0 1) h1
  have e0 := congrArg (fun z : (PointedFiber (coboundaryMap A)).sset.obj 1 =>
    (z.val : Cochain1 A 1).val 0 1) h0
  have ep := congrArg (fun z : Cocycle2 A 2 => z.val 0 1 2) σ.property
  simp only [kx_fib_degPt, kx_ek_degPt, kx_k2_degPt] at e2 e1 e0 ep
  erw [kx_pmv] at ep
  erw [kx_ekf] at e2 e1 e0
  simp [deltaMap] at e2 e1 e0
  rw [← e2, ← e1]
  linear_combination (norm := module) ep - e0

/-- `π₁(F) → A` -/
def kx_eF (A : AbGrp) : Pi1 (PointedFiber (coboundaryMap A)) → A.Carrier :=
  Quot.lift (fun l => (l.val.val : Cochain1 A 1).val 0 1) (fun l1 l2 h => kx_eF_wd A l1 l2 h)

theorem kx_key (A : AbGrp) (a : A.Carrier) :
    kx_eF A (kx_d2 (coboundaryMap A) (kx_cob_fib A) (pi2Mk (kx_sph A a))) = a := by
  have sp := kx_sig_spec (coboundaryMap A) (kx_cob_fib A) (kx_sph A a)
  have ep := congrArg (fun z : Cocycle2 A 2 => z.val 0 1 2) sp.1
  have e1 := congrArg (fun z : Cochain1 A 1 => z.val 0 1) sp.2.1
  have e2 := congrArg (fun z : Cochain1 A 1 => z.val 0 1) sp.2.2
  simp only [kx_ek_degPt] at e1 e2 ep
  rw [kx_sph_val] at ep
  erw [kx_pmv] at ep
  erw [kx_ekf] at e1 e2
  simp [deltaMap] at e1 e2
  show (((EK1Pointed A).sset.face 1 ⟨0, by decide⟩ (kx_sig (coboundaryMap A) (kx_cob_fib A) (kx_sph A a)) : Cochain1 A 1)).val 0 1 = a
  erw [kx_ekf]
  simp [deltaMap]
  linear_combination (norm := module) ep + e1 - e2

/-- the constant pointed map -/
def kx_const (X Y : PointedSSet) : PointedSSetMap X Y where
  map n _ := degPt Y.sset Y.pt n
  map_face n i _ := (kx_face_degPt Y.sset Y.pt n i).symm
  map_degen n i _ := (kx_degen_degPt Y.sset Y.pt n i).symm
  map_pt := rfl

theorem kx_part4 (A : AbGrp) :
      IsKanFibration (coboundaryMap A).toSSetMap ∧
      IsKanComplex (K2SSet A) ∧
      (∀ x : Pi2 (EK1Pointed A), x = pi2One (EK1Pointed A)) ∧
      (∀ x : Pi1 (EK1Pointed A), x = pi1One (EK1Pointed A)) ∧
      (∀ x : Pi1 (K2Pointed A), x = pi1One (K2Pointed A)) ∧
      (∀ x : Pi0 (PointedFiber (coboundaryMap A)).sset,
        x = pi0Mk (PointedFiber (coboundaryMap A)).pt) ∧
      ∃ (d2 : Pi2 (K2Pointed A) → Pi1 (PointedFiber (coboundaryMap A)))
        (d1 : Pi1 (K2Pointed A) → Pi0 (PointedFiber (coboundaryMap A)).sset)
        (eB : Pi2 (K2Pointed A) → A.Carrier)
        (eB_inv : A.Carrier → Pi2 (K2Pointed A))
        (eF : Pi1 (PointedFiber (coboundaryMap A)) → A.Carrier)
        (eF_inv : A.Carrier → Pi1 (PointedFiber (coboundaryMap A))),
        IsPointedExact (pi1One (PointedFiber (coboundaryMap A)))
          (pi2Map (coboundaryMap A)) d2 ∧
        IsPointedExact (pi1One (EK1Pointed A))
          d2 (pi1Map (fiberIncl (coboundaryMap A))) ∧
        IsPointedExact (pi1One (K2Pointed A))
          (pi1Map (fiberIncl (coboundaryMap A))) (pi1Map (coboundaryMap A)) ∧
        IsPointedExact (pi0Mk (PointedFiber (coboundaryMap A)).pt)
          (pi1Map (coboundaryMap A)) d1 ∧
        IsPointedExact (pi0Mk (EK1Pointed A).pt)
          d1 (pi0Map (fiberIncl (coboundaryMap A)).toSSetMap) ∧
        (∀ x, eB_inv (eB x) = x) ∧ (∀ a, eB (eB_inv a) = a) ∧
        (∀ y, eF_inv (eF y) = y) ∧ (∀ a, eF (eF_inv a) = a) ∧
        (∀ a : A.Carrier, eF (d2 (eB_inv a)) = a) := by
  refine ⟨kx_cob_fib A, kx_K2_kan A, kx_triv2E A, kx_triv1E A, kx_triv1B A, kx_triv0F A,
    kx_d2 _ (kx_cob_fib A), kx_d1 _ (kx_cob_fib A), kx_eB A, fun a => pi2Mk (kx_sph A a),
    kx_eF A, fun a => pi1Mk (kx_floop A a), kx_ex1 _ (kx_cob_fib A),
    kx_ex2 _ (kx_cob_fib A) (kx_K2_kan A), kx_ex3 _ (kx_cob_fib A) (kx_K2_kan A),
    kx_ex4 _ (kx_cob_fib A), kx_ex5 _ (kx_cob_fib A) (kx_K2_kan A), ?_, ?_, ?_, ?_, kx_key A⟩
  · intro x
    induction x using Quot.ind with
    | mk α =>
    exact congrArg pi2Mk (Subtype.ext (kx_k2_ext2 A _ _ (kx_sph_val A _)))
  · intro a
    exact kx_sph_val A a
  · intro y
    induction y using Quot.ind with
    | mk l =>
    exact congrArg pi1Mk (Subtype.ext (Subtype.ext (kx_c1_ext1 A _ _
      (kx_mkC_val A 1 _ 0 1 (by decide)))))
  · intro a
    exact kx_mkC_val A 1 _ 0 1 (by decide)

end OMA.S_mo_83554

theorem OMA.solution : type_of% @OMA.S_mo_83554.main := by
  refine ⟨fun p hp hB => ⟨OMA.S_mo_83554.kx_F_kan p hp, OMA.S_mo_83554.kx_LES p hp hB⟩,
    fun P i => ⟨OMA.S_mo_83554.kx_F_kan (P.p i) (P.isFib i),
      OMA.S_mo_83554.kx_LES (P.p i) (P.isFib i) (P.isKanB i)⟩,
    ⟨fun _ => OMA.S_mo_83554.kx_const _ _, fun _ => OMA.S_mo_83554.kx_const _ _,
      fun _ n _ => OMA.S_mo_83554.kx_pmap_degPt _ n⟩,
    OMA.S_mo_83554.kx_part4, ⟨(1 : Int), fun h => Int.one_ne_zero h⟩,
    fun m hm => ⟨⟨1, by omega⟩, fun h => absurd (congrArg Fin.val h) (by
      show (1 : Nat) ≠ 0
      omega)⟩⟩
