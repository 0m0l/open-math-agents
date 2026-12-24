import OMAStatements.S_mo_409609
import Mathlib
-- Credit: @pankajarm
namespace X97w7_409609
open OMA.S_mo_409609

section gen
variable (C : TriangulatedCat)

theorem retract_shift {X A : C.Obj} (h : IsRetract C X A) : IsRetract C (C.shift X) (C.shift A) := by
  obtain ⟨f, s, hfs⟩ := h
  exact ⟨C.shiftMap f, C.shiftMap s, by rw [← C.shiftMap_comp, hfs, C.shiftMap_id]⟩

theorem retract_invShift {X A : C.Obj} (h : IsRetract C X A) :
    IsRetract C (C.invShift X) (C.invShift A) := by
  obtain ⟨f, s, hfs⟩ := h
  exact ⟨C.invShiftMap f, C.invShiftMap s, by rw [← C.invShiftMap_comp, hfs, C.invShiftMap_id]⟩

-- L1: {X | HomZero X Z} closed under ext and retract
theorem L1_ext (Z : C.Obj) {X Y Z' : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z'} {h : C.Hom Z' (C.shift X)}
    (hd : C.IsDistTriangle f g h) (hX : HomZero C X Z) (hZ : HomZero C Z' Z) : HomZero C Y Z := by
  intro k
  obtain ⟨k', hk'⟩ := C.hom_exact_left hd Z k (hX _)
  rw [← hk', hZ k', C.zero_comp]

theorem L1_ret (Z : C.Obj) {X A : C.Obj} (hA : HomZero C A Z) (hr : IsRetract C X A) : HomZero C X Z := by
  obtain ⟨f, s, hfs⟩ := hr
  intro k
  rw [← C.comp_id k, ← hfs, C.comp_assoc, hA (C.comp k f), C.zero_comp]

theorem L2_ext (W : C.Obj) {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)}
    (hd : C.IsDistTriangle f g h) (hX : HomZero C W (C.invShift X)) (hZ : HomZero C W (C.invShift Z)) :
    HomZero C W (C.invShift Y) := by
  intro k
  obtain ⟨h', hd'⟩ := C.dist_triangle_invShift hd
  obtain ⟨k', hk'⟩ := C.hom_exact_right hd' W k (hZ _)
  rw [← hk', hX k', C.comp_zero]

theorem L2_ret (W : C.Obj) {Y A : C.Obj} (hA : HomZero C W (C.invShift A)) (hr : IsRetract C Y A) :
    HomZero C W (C.invShift Y) := by
  obtain ⟨f, s, hfs⟩ := hr
  intro k
  have e : k = C.comp (C.invShiftMap f) (C.comp (C.invShiftMap s) k) := by
    rw [C.comp_assoc, ← C.invShiftMap_comp, hfs, C.invShiftMap_id, C.id_comp]
  rw [e, hA (C.comp (C.invShiftMap s) k), C.comp_zero]

theorem shift_adj (X Z : C.Obj) (h : HomZero C X (C.invShift Z)) : HomZero C (C.shift X) Z := by
  intro f
  apply C.invShiftMap_inj_zero
  have h' : HomZero C (C.invShift (C.shift X)) (C.invShift Z) := by rw [C.invShift_shift]; exact h
  exact h' _

theorem shiftNat_adj (Y1 Y2 : C.Obj) (k : Nat) : ∀ m, HomZero C Y1 (invShiftNat C (k + m) Y2) →
    HomZero C (shiftNat C k Y1) (invShiftNat C m Y2) := by
  induction k with
  | zero => intro m h; rw [Nat.zero_add] at h; exact h
  | succ k ih =>
    intro m h
    apply shift_adj
    apply ih (m + 1)
    have e : k + (m + 1) = k + 1 + m := by omega
    rw [e]; exact h

theorem le0_char (T : TStructure C) (X : C.Obj) :
    T.le0 X ↔ ∀ Y, T.ge0 Y → HomZero C X (C.invShift Y) := by
  constructor
  · intro hX Y hY; exact T.orthog X Y hX hY
  · intro h
    obtain ⟨A, B, f, g, hh, hA, hB, hd⟩ := T.trunc X
    have hg : C.comp g (C.id X) = C.zeroHom X (C.invShift B) := by rw [C.comp_id]; exact h B hB g
    obtain ⟨k', hk'⟩ := C.hom_exact_right hd X (C.id X) hg
    exact T.retract_le0 hA ⟨f, k', hk'⟩

theorem ge0_char (T : TStructure C) (Y : C.Obj) :
    T.ge0 Y ↔ ∀ X, T.le0 X → HomZero C X (C.invShift Y) := by
  constructor
  · intro hY X hX; exact T.orthog X Y hX hY
  · intro h
    obtain ⟨A, B, f, g, hh, hA, hB, hd⟩ := T.trunc (C.invShift Y)
    have hf : C.comp (C.id _) f = C.zeroHom A (C.invShift Y) := by rw [C.id_comp]; exact h A hA f
    obtain ⟨k', hk'⟩ := C.hom_exact_left hd _ (C.id _) hf
    have hr : IsRetract C (C.invShift Y) (C.invShift B) := ⟨k', g, hk'⟩
    have hr2 := retract_shift C hr
    rw [C.shift_invShift, C.shift_invShift] at hr2
    exact T.retract_ge0 hB hr2

theorem le0_ext (T : TStructure C) : IsExtClosed C T.le0 := by
  intro X Y Z f g h hd hX hZ
  rw [le0_char] at hX hZ ⊢
  intro W hW
  exact L1_ext C _ hd (hX W hW) (hZ W hW)

theorem ge0_ext (T : TStructure C) : IsExtClosed C T.ge0 := by
  intro X Y Z f g h hd hX hZ
  rw [ge0_char] at hX hZ ⊢
  intro W hW
  exact L2_ext C W hd (hX W hW) (hZ W hW)

theorem invShiftNat_ge0 (T : TStructure C) (Y : C.Obj) (hY : T.ge0 Y) (n : Nat) :
    T.ge0 (invShiftNat C n Y) := by
  induction n with
  | zero => exact hY
  | succ n ih => exact T.invShift_ge0 _ ih

theorem shiftNat_le0 (T : TStructure C) (Y : C.Obj) (hY : T.le0 Y) (n : Nat) :
    T.le0 (shiftNat C n Y) := by
  induction n with
  | zero => exact hY
  | succ n ih => exact T.shift_le0 _ ih

theorem heart_neg (T : TStructure C) : HasNegExtVanishing C (Heart T) := by
  intro X Y hX hY n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact T.orthog X _ hX.1 (invShiftNat_ge0 C T Y hY.2 m)

theorem part1 (T : TStructure C) (A : C.Obj → Prop) :
       IsExtClosed C T.le0 ∧
       IsExtClosed C T.ge0 ∧
       IsExtClosed C (Heart T) ∧
       HasNegExtVanishing C (Heart T) ∧
       ((∀ X, A X → Heart T X) →
         HasNegExtVanishing C A ∧
         (∀ X, GenAisle C A X → T.le0 X) ∧
         (∀ Y, GenCoAisle C A Y → T.ge0 Y)) := by
  refine ⟨le0_ext C T, ge0_ext C T, fun hd hX hZ => ⟨le0_ext C T hd hX.1 hZ.1, ge0_ext C T hd hX.2 hZ.2⟩,
    heart_neg C T, fun hA => ⟨fun X Y hX hY n hn => heart_neg C T X Y (hA X hX) (hA Y hY) n hn, ?_, ?_⟩⟩
  · intro X hX
    induction hX with
    | base h =>
      obtain ⟨k, Y, hY, rfl⟩ := h
      exact shiftNat_le0 C T Y (hA Y hY).1 k
    | ext hd _ _ ih1 ih2 => exact le0_ext C T hd ih1 ih2
    | retract _ hr ih => exact T.retract_le0 ih hr
  · intro X hX
    induction hX with
    | base h =>
      obtain ⟨k, Y, hY, rfl⟩ := h
      exact invShiftNat_ge0 C T Y (hA Y hY).2 k
    | ext hd _ _ ih1 ih2 => exact ge0_ext C T hd ih1 ih2
    | retract _ hr ih => exact T.retract_ge0 ih hr

theorem gen_orth (A : C.Obj → Prop) (hA : HasNegExtVanishing C A) :
    ∀ X Y, GenAisle C A X → GenCoAisle C A Y → HomZero C X (C.invShift Y) := by
  intro X Y hX hY
  induction hY generalizing X with
  | base h =>
    obtain ⟨l, Y2, hY2, rfl⟩ := h
    induction hX with
    | base h' =>
      obtain ⟨k, Y1, hY1, rfl⟩ := h'
      apply shiftNat_adj C Y1 Y2 k (l + 1)
      exact hA Y1 Y2 hY1 hY2 _ (by omega)
    | ext hd _ _ ih1 ih2 => exact L1_ext C _ hd ih1 ih2
    | retract _ hr ih => exact L1_ret C _ ih hr
  | ext hd _ _ ih1 ih2 => exact L2_ext C X hd (ih1 X hX) (ih2 X hX)
  | retract _ hr ih => exact L2_ret C X (ih X hX) hr

theorem gen_shift (A : C.Obj → Prop) : ∀ X, GenAisle C A X → GenAisle C A (C.shift X) := by
    intro X hX
    induction hX with
    | base h =>
      obtain ⟨k, Y, hY, rfl⟩ := h
      exact ExtRetractClosure.base ⟨k + 1, Y, hY, rfl⟩
    | ext hd _ _ ih1 ih2 =>
      obtain ⟨h', hd'⟩ := C.dist_triangle_shift hd
      exact ExtRetractClosure.ext hd' ih1 ih2
    | retract _ hr ih => exact ExtRetractClosure.retract ih (retract_shift C hr)

theorem gen_invShift (A : C.Obj → Prop) : ∀ X, GenCoAisle C A X → GenCoAisle C A (C.invShift X) := by
    intro X hX
    induction hX with
    | base h =>
      obtain ⟨k, Y, hY, rfl⟩ := h
      exact ExtRetractClosure.base ⟨k + 1, Y, hY, rfl⟩
    | ext hd _ _ ih1 ih2 =>
      obtain ⟨h', hd'⟩ := C.dist_triangle_invShift hd
      exact ExtRetractClosure.ext hd' ih1 ih2
    | retract _ hr ih => exact ExtRetractClosure.retract ih (retract_invShift C hr)

def genT (A : C.Obj → Prop) (hA : HasNegExtVanishing C A)
    (htr : HasTruncations C (GenAisle C A) (GenCoAisle C A)) : TStructure C where
  le0 := GenAisle C A
  ge0 := GenCoAisle C A
  shift_le0 := gen_shift C A
  invShift_ge0 := gen_invShift C A
  orthog := gen_orth C A hA
  trunc := htr
  retract_le0 := fun hA hr => ExtRetractClosure.retract hA hr
  retract_ge0 := fun hA hr => ExtRetractClosure.retract hA hr

theorem part2 (A : C.Obj → Prop) (hA : HasNegExtVanishing C A) :
       (∀ X, GenAisle C A X → GenAisle C A (C.shift X)) ∧
       (∀ Y, GenCoAisle C A Y → GenCoAisle C A (C.invShift Y)) ∧
       (∀ X Y, GenAisle C A X → GenCoAisle C A Y → HomZero C X (C.invShift Y)) ∧
       (∀ X, A X → GenAisle C A X ∧ GenCoAisle C A X) ∧
       (HasTruncations C (GenAisle C A) (GenCoAisle C A) →
         (∃ T : TStructure C,
           (∀ X, T.le0 X ↔ GenAisle C A X) ∧
           (∀ Y, T.ge0 Y ↔ GenCoAisle C A Y) ∧
           (∀ X, A X → Heart T X)) ∧
         (∀ T' : TStructure C, (∀ X, A X → Heart T' X) →
           (∀ X, T'.le0 X ↔ GenAisle C A X) ∧
           (∀ Y, T'.ge0 Y ↔ GenCoAisle C A Y))) := by
  have hbase : ∀ X, A X → GenAisle C A X ∧ GenCoAisle C A X := fun X hX =>
    ⟨ExtRetractClosure.base ⟨0, X, hX, rfl⟩, ExtRetractClosure.base ⟨0, X, hX, rfl⟩⟩
  refine ⟨gen_shift C A, gen_invShift C A, gen_orth C A hA, hbase, fun htr => ⟨⟨genT C A hA htr,
    fun X => Iff.rfl, fun Y => Iff.rfl, hbase⟩, fun T' hT' => ?_⟩⟩
  have p1 := (part1 C T' A).2.2.2.2 hT'
  set T0 := genT C A hA htr
  constructor
  · intro X
    constructor
    · intro hX
      show T0.le0 X
      rw [le0_char]
      intro Y hY
      exact T'.orthog X Y hX (p1.2.2 Y hY)
    · exact p1.2.1 X
  · intro Y
    constructor
    · intro hY
      show T0.ge0 Y
      rw [ge0_char]
      intro X hX
      exact T'.orthog X Y (p1.2.1 X hX) hY
    · exact p1.2.2 Y

end gen

abbrev Cb := BoundedGradedF2

theorem bhom_ext {X Y : BoundedGradedObj} (f g : BoundedGradedHom X Y) (h : f.fn = g.fn) : f = g := by
  cases f; cases g; cases h; rfl

theorem hz_of {X Y : BoundedGradedObj} (h : ∀ (f : BoundedGradedHom X Y) n, f.fn n = false) :
    HomZero Cb X Y := by
  intro f
  apply bhom_ext
  funext n
  exact h f n

theorem supp_invShiftNat (Y : BoundedGradedObj) (n : Nat) (m : Int) :
    (invShiftNat Cb n Y).supp m = Y.supp (m - n) := by
  induction n generalizing m with
  | zero => simp [invShiftNat]
  | succ n ih =>
    show (invShiftNat Cb n Y).supp (m - 1) = _
    rw [ih]; congr 1; push_cast; ring

theorem supp_shiftNat (Y : BoundedGradedObj) (n : Nat) (m : Int) :
    (shiftNat Cb n Y).supp m = Y.supp (m + n) := by
  induction n generalizing m with
  | zero => simp [shiftNat]
  | succ n ih =>
    show (shiftNat Cb n Y).supp (m + 1) = _
    rw [ih]; congr 1; push_cast; ring

theorem closure_supp (P : Cb.Obj → Prop) (Q : Int → Prop)
    (hb : ∀ X : Cb.Obj, P X → ∀ n, X.supp n = true → Q n) (X : Cb.Obj)
    (hX : ExtRetractClosure Cb P X) : ∀ n, X.supp n = true → Q n := by
  induction hX with
  | base h => exact hb _ h
  | @ext X Y Z f g h hd _ _ ih1 ih2 =>
    intro n hn
    cases hf : f.fn n with
    | false => exact ih2 n ((g.valid n ((hd n).2.1 hn hf)).2)
    | true => exact ih1 n ((f.valid n hf).1)
  | @retract X A _ hr ih =>
    intro n hn
    obtain ⟨f, s, hfs⟩ := hr
    have e := congrArg (fun k : BoundedGradedHom X X => k.fn n) hfs
    change (s.fn n && f.fn n) = X.supp n at e
    rw [hn] at e
    have hs : s.fn n = true := by
      cases h1 : s.fn n
      · rw [h1] at e; cases e
      · rfl
    exact ih n (s.valid n hs).2

theorem cl_mono (P : BoundedGradedObj → Prop) (A X : BoundedGradedObj)
    (hA : ExtRetractClosure Cb P A) (h : ∀ n, X.supp n = true → A.supp n = true) :
    ExtRetractClosure Cb P X := by
  refine ExtRetractClosure.retract hA ⟨⟨X.supp, fun n hn => ⟨h n hn, hn⟩⟩, ⟨X.supp, fun n hn => ⟨hn, h n hn⟩⟩, ?_⟩
  apply bhom_ext
  funext n
  show (X.supp n && X.supp n) = X.supp n
  simp

theorem cl_union (P : BoundedGradedObj → Prop) (A B Y : BoundedGradedObj)
    (hA : ExtRetractClosure Cb P A) (hB : ExtRetractClosure Cb P B)
    (h : ∀ n, Y.supp n = true → A.supp n = true ∨ B.supp n = true) :
    ExtRetractClosure Cb P Y := by
  let f : BoundedGradedHom A Y := ⟨fun n => A.supp n && Y.supp n, fun n hn => by
    simp at hn; exact hn⟩
  let g : BoundedGradedHom Y B := ⟨fun n => Y.supp n && !A.supp n, fun n hn => by
    simp at hn
    refine ⟨hn.1, ?_⟩
    rcases h n hn.1 with h1 | h1
    · rw [hn.2] at h1; cases h1
    · exact h1⟩
  let hh : BoundedGradedHom B (bgShift A) := ⟨fun _ => false, fun _ h => by cases h⟩
  refine ExtRetractClosure.ext (f := f) (g := g) (h := hh) ?_ hA hB
  intro n
  show ((A.supp n && Y.supp n) && (Y.supp n && !A.supp n)) = false ∧
    (Y.supp n = true → (A.supp n && Y.supp n) = false → (Y.supp n && !A.supp n) = true) ∧
    (Y.supp n = true → (Y.supp n && !A.supp n) = false → (A.supp n && Y.supp n) = true) ∧
    ((Y.supp n && !A.supp n) && false) = false
  cases A.supp n <;> cases Y.supp n <;> simp

def Iv (a b : Int) : BoundedGradedObj where
  supp n := decide (a ≤ n ∧ n ≤ b)
  lo := a
  hi := b
  bounded n hn := by simpa using hn

theorem deg0_S : deg0Subcat simpleDeg0 := by
  intro n hn; simpa [simpleDeg0] using hn

theorem aisle_Iv (N : Nat) : GenAisle Cb deg0Subcat (Iv (-(N : Int)) 0) := by
  induction N with
  | zero =>
    apply cl_mono _ simpleDeg0 _ (ExtRetractClosure.base ⟨0, simpleDeg0, deg0_S, rfl⟩)
    intro n hn; simp [Iv] at hn; simp [simpleDeg0]; omega
  | succ N ih =>
    apply cl_union _ _ _ _ ih (ExtRetractClosure.base ⟨N + 1, simpleDeg0, deg0_S, rfl⟩)
    intro n hn
    rw [supp_shiftNat]
    simp [Iv, simpleDeg0] at hn ⊢
    omega

theorem coaisle_Iv (N : Nat) : GenCoAisle Cb deg0Subcat (Iv 0 (N : Int)) := by
  induction N with
  | zero =>
    apply cl_mono _ simpleDeg0 _ (ExtRetractClosure.base ⟨0, simpleDeg0, deg0_S, rfl⟩)
    intro n hn; simp [Iv] at hn; simp [simpleDeg0]; omega
  | succ N ih =>
    apply cl_union _ _ _ _ ih (ExtRetractClosure.base ⟨N + 1, simpleDeg0, deg0_S, rfl⟩)
    intro n hn
    rw [supp_invShiftNat]
    simp [Iv, simpleDeg0] at hn ⊢
    omega

def Alo (X : BoundedGradedObj) : BoundedGradedObj where
  supp n := decide (n ≤ 0) && X.supp n
  lo := X.lo
  hi := X.hi
  bounded n hn := by
    simp at hn
    exact X.bounded n hn.2

def Bhi (X : BoundedGradedObj) : BoundedGradedObj where
  supp n := decide (0 ≤ n) && X.supp (n + 1)
  lo := X.lo - 1
  hi := X.hi - 1
  bounded n hn := by
    simp at hn
    have := X.bounded _ hn.2
    omega

theorem trunc_deg0 : HasTruncations Cb (GenAisle Cb deg0Subcat) (GenCoAisle Cb deg0Subcat) := by
  intro X
  refine ⟨Alo X, Bhi X, ⟨(Alo X).supp, fun n hn => ⟨hn, by simp [Alo] at hn; exact hn.2⟩⟩,
    ⟨fun n => decide (1 ≤ n) && X.supp n, fun n hn => by
      simp at hn
      refine ⟨hn.2, ?_⟩
      show (decide (0 ≤ n - 1) && X.supp (n - 1 + 1)) = true
      simp; exact ⟨by omega, hn.2⟩⟩,
    ⟨fun _ => false, fun _ h => by cases h⟩, ?_, ?_, ?_⟩
  · apply cl_mono _ _ _ (aisle_Iv (-X.lo).toNat)
    intro n hn
    simp [Alo] at hn
    have := X.bounded n hn.2
    simp [Iv]; omega
  · apply cl_mono _ _ _ (coaisle_Iv X.hi.toNat)
    intro n hn
    simp [Bhi] at hn
    have := X.bounded _ hn.2
    simp [Iv]; omega
  · intro n
    show ((decide (n ≤ 0) && X.supp n) && (decide (1 ≤ n) && X.supp n)) = false ∧
      (X.supp n = true → (decide (n ≤ 0) && X.supp n) = false → (decide (1 ≤ n) && X.supp n) = true) ∧
      (X.supp n = true → (decide (1 ≤ n) && X.supp n) = false → (decide (n ≤ 0) && X.supp n) = true) ∧
      ((decide (1 ≤ n) && X.supp n) && false) = false
    cases X.supp n <;> by_cases h : n ≤ 0 <;> simp [h] <;> omega

theorem heart_deg0 (X : BoundedGradedObj) :
    (GenAisle Cb deg0Subcat X ∧ GenCoAisle Cb deg0Subcat X) ↔ deg0Subcat X := by
  constructor
  · rintro ⟨h1, h2⟩ n hn
    have a := closure_supp _ (fun n => n ≤ 0) (by
      rintro _ ⟨k, Y, hY, rfl⟩ m hm
      have hm' : Y.supp (m + k) = true := (supp_shiftNat Y k m).symm.trans hm
      have := hY _ hm'; omega) X h1 n hn
    have b := closure_supp _ (fun n => 0 ≤ n) (by
      rintro _ ⟨k, Y, hY, rfl⟩ m hm
      have hm' : Y.supp (m - k) = true := (supp_invShiftNat Y k m).symm.trans hm
      have := hY _ hm'; omega) X h2 n hn
    omega
  · intro h
    exact ⟨ExtRetractClosure.base ⟨0, X, h, rfl⟩, ExtRetractClosure.base ⟨0, X, h, rfl⟩⟩

theorem neg_deg0 : HasNegExtVanishing Cb deg0Subcat := by
  intro X Y hX hY n hn
  apply hz_of
  intro f m
  cases hf : f.fn m with
  | false => rfl
  | true =>
    obtain ⟨h1, h2⟩ := f.valid m hf
    have h2' : Y.supp (m - n) = true := (supp_invShiftNat Y n m).symm.trans h2
    have := hX m h1
    have := hY _ h2'
    omega

theorem bad_neg : ¬ HasNegExtVanishing Cb badTwoDegSubcat := by
  intro h
  have := h simpleDeg0 (bgShift simpleDeg0) (Or.inl rfl) (Or.inr rfl) 1 (by omega)
  let f : BoundedGradedHom simpleDeg0 (invShiftNat Cb 1 (bgShift simpleDeg0)) :=
    ⟨fun n => decide (n = 0), fun n hn => by
      simp at hn; subst hn
      refine ⟨by simp [simpleDeg0], ?_⟩
      rw [supp_invShiftNat]
      simp [bgShift, simpleDeg0]⟩
  have e := congrArg (fun k : BoundedGradedHom _ _ => k.fn 0) (this f)
  simp [f] at e
  exact absurd e (by decide)

theorem zero_neg : HasNegExtVanishing Cb zeroSubcat := by
  intro X Y hX hY n hn
  apply hz_of
  intro f m
  cases hf : f.fn m with
  | false => rfl
  | true =>
    have := (f.valid m hf).1
    rw [hX m] at this
    cases this

theorem zero_notrunc : ¬ HasTruncations Cb (GenAisle Cb zeroSubcat) (GenCoAisle Cb zeroSubcat) := by
  intro h
  obtain ⟨A, B, f, g, hh, hA, hB, hd⟩ := h simpleDeg0
  have a := closure_supp _ (fun _ => False) (by
      rintro _ ⟨k, Y, hY, rfl⟩ m hm
      have hm' : Y.supp (m + k) = true := (supp_shiftNat Y k m).symm.trans hm
      rw [hY] at hm'; cases hm') A hA
  have b := closure_supp _ (fun _ => False) (by
      rintro _ ⟨k, Y, hY, rfl⟩ m hm
      have hm' : Y.supp (m - k) = true := (supp_invShiftNat Y k m).symm.trans hm
      rw [hY] at hm'; cases hm') B hB
  have hS : simpleDeg0.supp 0 = true := by simp [simpleDeg0]
  cases hf : f.fn 0 with
  | true => exact a 0 (f.valid 0 hf).1
  | false =>
    have hg := (hd 0).2.1 hS hf
    have := (g.valid 0 hg).2
    exact b _ this


end X97w7_409609

theorem OMA.solution : type_of% @OMA.S_mo_409609.main := by
  refine ⟨fun C T A => X97w7_409609.part1 C T A, fun C A hA => X97w7_409609.part2 C A hA,
    ⟨X97w7_409609.neg_deg0, X97w7_409609.trunc_deg0, X97w7_409609.heart_deg0⟩,
    X97w7_409609.bad_neg, fun T hT => ?_, X97w7_409609.zero_neg, X97w7_409609.zero_notrunc⟩
  exact X97w7_409609.bad_neg (fun X Y hX hY n hn =>
    X97w7_409609.heart_neg _ T X Y (hT X hX) (hT Y hY) n hn)
