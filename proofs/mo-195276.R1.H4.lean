import OMAReductions.R_mo_195276_R1

-- Step mo-195276.R1.H4: hypothesis H4 of reduction mo-195276.R1
-- Credit: @vavo

open OMA.S_mo_195276
namespace BoundaryParity

private def parity (a b c d : Bool) := a ^^ b ^^ c ^^ d

private structure Lab (n : Nat) where
  val : Fin (n+1) → Fin (n+1) → Fin (n+1) → Bool
  closed : ∀ i j k l, parity (val j k l) (val i k l) (val i j l) (val i j k) = false

private def Q : SSet where
  obj := Lab
  map α x := ⟨fun i j k => x.val (α.toFun i) (α.toFun j) (α.toFun k),
    fun _ _ _ _ => x.closed _ _ _ _⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable {n : Nat} {k : Fin (n+1)}

private def omitAt (j k : Fin (n+1)) : MonoMap n n where
  toFun x := ⟨if x.val = j.val then
    (if j.val < k.val then j.val+1 else j.val-1) else x.val, by repeat' first | omega | split⟩
  monotone := by
    intro x y h
    change x.val ≤ y.val at h
    apply Fin.mk_le_mk.mpr
    repeat' first | omega | split

private theorem fixes {j x : Fin (n+1)} (k : Fin (n+1)) (h : x ≠ j) :
    (omitAt j k).toFun x = x := by
  apply Fin.ext
  simp only [omitAt]
  split <;> omega

private def face {j : Fin (n+1)} (h : j ≠ k) : (horn n k).toSSet.obj n :=
  ⟨omitAt j k, j, h, by
    intro i he
    have e := congrArg Fin.val he
    simp only [omitAt] at e
    repeat' first | omega | split at e⟩


private theorem monoEq {m : Nat} {a b : MonoMap m n} (e : ∀ i, a.toFun i = b.toFun i) :
    a = b := by
  cases a
  cases b
  exact (MonoMap.mk.injEq ..).mpr (funext e)

variable (f : SSetHom (horn n k).toSSet Q)

private def readFace {j : Fin (n+1)} (h : j ≠ k) : Lab n := f.toFun (face h)

private theorem restrict {j : Fin (n+1)} (h : j ≠ k) {m : Nat}
    (x : (horn n k).toSSet.obj m) (miss : ∀ i, x.val.toFun i ≠ j) (a b c : Fin (m+1)) :
    (f.toFun x : Lab m).val a b c =
      (readFace f h).val (x.val.toFun a) (x.val.toFun b) (x.val.toFun c) := by
  have e : (horn n k).toSSet.map x.val (face h) = x :=
    Subtype.ext (monoEq fun i => fixes k (miss i))
  exact congrArg (fun z : Lab m => z.val a b c)
    ((congrArg (fun z => f.toFun z) e.symm).trans (f.naturality x.val (face h)))

private theorem compareFace {i j : Fin (n+1)} (hi : i ≠ k) (hj : j ≠ k)
    (ok : ∀ z, z ≠ i → (omitAt j k).toFun z ≠ i)
    (a b : Fin (n+1)) (ai : a ≠ i) (bi : b ≠ i) (aj : a ≠ j) (bj : b ≠ j) :
    (readFace f hi).val k a b = (readFace f hj).val k a b := by
  let x := (horn n k).toSSet.map (omitAt i k) (face hj)
  have e (z) (zi : z ≠ i) (zj : z ≠ j) : x.val.toFun z = z :=
    (congrArg (omitAt j k).toFun (fixes k zi)).trans (fixes k zj)
  have u (z) : (omitAt i k).toFun z ≠ i := by
    intro he
    have w := congrArg Fin.val he
    simp only [omitAt] at w
    repeat' first | omega | split at w
  have v := restrict f hi x (fun z => ok _ (u z)) k a b
  rw [e k (Ne.symm hi) (Ne.symm hj), e a ai aj, e b bi bj] at v
  have w := congrArg (fun z : Lab n => z.val k a b) (f.naturality (omitAt i k) (face hj))
  change (f.toFun x : Lab n).val k a b =
    (readFace f hj).val ((omitAt i k).toFun k) ((omitAt i k).toFun a) ((omitAt i k).toFun b) at w
  rw [fixes k (Ne.symm hi), fixes k ai, fixes k bi] at w
  exact v.symm.trans w

private theorem overlap {i j : Fin (n+1)} (hi : i ≠ k) (hj : j ≠ k)
    (a b : Fin (n+1)) (ai : a ≠ i) (bi : b ≠ i) (aj : a ≠ j) (bj : b ≠ j) :
    (readFace f hi).val k a b = (readFace f hj).val k a b := by
  by_cases ok : ∀ z, z ≠ i → (omitAt j k).toFun z ≠ i
  · exact compareFace f hi hj ok a b ai bi aj bj
  apply Eq.symm
  refine compareFace f hj hi ?_ a b aj bj ai bi
  intro z hz eq
  apply ok
  intro w hw he
  have p := congrArg Fin.val eq
  have q := congrArg Fin.val he
  simp only [omitAt] at p q
  repeat' first | omega | split at p | split at q

-- Cone each supplied face from k. Give absent pairs potential zero.
private noncomputable def pot (a b : Fin (n+1)) : Bool := by
  classical
  exact decide (∃ (i : Fin (n+1)) (hi : i ≠ k), a ≠ i ∧ b ≠ i ∧
    (readFace f hi).val k a b = true)

private theorem potEq {i : Fin (n+1)} (hi : i ≠ k) {a b} (ai : a ≠ i) (bi : b ≠ i) :
    pot f a b = (readFace f hi).val k a b := by
  classical
  unfold pot
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,aj,bj,e⟩
    exact (overlap f hi hj a b ai bi aj bj).trans e
  · exact fun e => ⟨i,hi,ai,bi,e⟩

private def coboundary (p : Fin (n+1) → Fin (n+1) → Bool) : Lab n where
  val i j l := p j l ^^ p i l ^^ p i j
  closed i j l m := by
    exact (by decide : ∀ a b c d e f : Bool,
      parity (a ^^ b ^^ c) (a ^^ d ^^ e) (b ^^ d ^^ f) (c ^^ e ^^ f) = false)
      (p l m) (p j m) (p j l) (p i m) (p i l) (p i j)

private def extend (r : Lab n) : SSetHom (stdSimplex n) Q where
  toFun α := Q.map α r
  naturality _ _ := rfl


private theorem homEq {X Y : SSet} {u v : SSetHom X Y} (h : ∀ m (x : X.obj m), u.toFun x = v.toFun x) :
    u = v := by
  cases u
  cases v
  exact (SSetHom.mk.injEq ..).mpr (funext fun m => funext (h m))

private theorem qc : IsQuasicat Q := by
  intro n k _ _ f g _
  refine ⟨extend (coboundary (pot f)), ?_, ?_⟩
  · apply homEq
    intro m x
    obtain ⟨j,hj,hx⟩ := x.property
    have e (a b c : Fin (m+1)) :
        (coboundary (pot f)).val (x.val.toFun a) (x.val.toFun b) (x.val.toFun c) =
        (f.toFun x : Lab m).val a b c := by
      rw [restrict f hj x hx]
      simp only [coboundary]
      rw [potEq f hj (hx b) (hx c), potEq f hj (hx a) (hx c), potEq f hj (hx a) (hx b)]
      exact (by decide : ∀ a b c d : Bool, parity a b c d = false → (b ^^ c ^^ d) = a)
        _ _ _ _ ((readFace f hj).closed k _ _ _)
    change (Q.map x.val (coboundary (pot f)) : Lab m) = (f.toFun x : Lab m)
    cases h : (f.toFun x : Lab m)
    rw [h] at e
    exact (Lab.mk.injEq ..).mpr (funext fun a => funext fun b => funext (e a b))
  · apply homEq
    intro m x
    apply monoEq
    intro i
    apply Fin.ext
    omega


private abbrev B := (nerveBoundary 3).toSSet
private abbrev N := nerve (posetCat 3)

private def tag (x y z : Fin 4) : Bool :=
  decide (x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ x ≠ 3 ∧ y ≠ 3 ∧ z ≠ 3)

private theorem tagClosed : ∀ w x y z t : Fin 4, x ≠ w → y ≠ w → z ≠ w → t ≠ w →
    parity (tag y z t) (tag x z t) (tag x y t) (tag x y z) = false := by
  decide +kernel

private def g : SSetHom B Q where
  toFun σ := ⟨fun i j l => tag (σ.val.obj i) (σ.val.obj j) (σ.val.obj l), by
    obtain ⟨w,h⟩ := σ.property
    intro i j l m
    exact tagClosed w _ _ _ _ (h i) (h j) (h l) (h m)⟩
  naturality _ _ := rfl

private def full : N.obj 3 where
  obj i := i
  hom h := ⟨h⟩
  hom_id _ := rfl
  hom_comp _ _ := rfl

private def skip (r : Fin 4) : MonoMap 2 3 where
  toFun i := if i.val < r.val then i.castSucc else i.succ
  monotone := by
    intro i j h
    split <;> split <;> apply Fin.le_def.mpr <;> simp only [Fin.val_succ, Fin.val_castSucc] <;> omega

private def side (r : Fin 4) : B.obj 2 :=
  ⟨N.map (skip r) full, r, by
    intro i
    change (skip r).toFun i ≠ r
    simp only [skip]
    split <;> intro h <;> have z := congrArg Fin.val h <;>
      simp only [Fin.val_succ, Fin.val_castSucc] at z <;> omega⟩

private def score (f : SSetHom B Q) (i : Fin 4) := (f.toFun (side i) : Lab 2).val 0 1 2
private def detect (f : SSetHom B Q) := parity (score f 0) (score f 1) (score f 2) (score f 3)

private theorem vanishes (f : SSetHom N Q) :
    detect (f.comp (nerveBoundary 3).incl) = false := by
  have h (i) : score (f.comp (nerveBoundary 3).incl) i =
      (Q.map (skip i) (f.toFun full) : Lab 2).val 0 1 2 :=
    congrArg (fun v : Lab 2 => v.val 0 1 2) (f.naturality (skip i) full)
  unfold detect
  rw [h,h,h,h]
  exact (f.toFun full : Lab 3).closed 0 1 2 3


-- Vertices 0,2,4 and 1,3,5 are the two ends of a triangular prism.
private def strip (r : Lab 3) := r.val 0 1 3 ^^ r.val 0 2 3
private def edge (i : Fin 3) : MonoMap 3 5 where
  toFun x := if x.val < 2*i.val then x.castSucc.castSucc else x.succ.succ
  monotone := by
    intro x y h
    split <;> split <;> apply Fin.le_def.mpr <;> simp only [Fin.val_succ, Fin.val_castSucc] <;> omega

private theorem prism (r : Lab 5) :
    (r.val 0 2 4 ^^ r.val 1 3 5) =
      (strip (Q.map (edge 0) r) ^^ strip (Q.map (edge 1) r) ^^ strip (Q.map (edge 2) r)) := by
  have flip : ∀ a b c d : Bool, parity a b c d = false → d = (a ^^ b ^^ c) := by decide
  have h₁ := flip _ _ _ _ (r.closed 0 2 4 5)
  have h₂ := flip _ _ _ _ (r.closed 0 2 3 5)
  have h₃ := flip _ _ _ _ (r.closed 0 1 3 5)
  change (r.val 0 2 4 ^^ r.val 1 3 5) =
    ((r.val 2 3 5 ^^ r.val 2 4 5) ^^ (r.val 0 1 5 ^^ r.val 0 4 5) ^^
      (r.val 0 1 3 ^^ r.val 0 2 3))
  rw [h₁, h₃, h₂]
  simp [Bool.xor_left_comm, Bool.xor_comm]

private def layers : MonoMap 5 2 where
  toFun i := ⟨i.val / 2, by omega⟩
  monotone := by intro i j h; apply Fin.mk_le_mk.mpr; omega

private def colors : walkingIso.obj 5 where
  obj i := decide (i.val % 2 = 1)
  hom _ := PUnit.unit
  hom_id _ := rfl
  hom_comp _ _ := rfl

private def base (b : Bool) : MonoMap 2 5 where
  toFun i := ⟨2*i.val + b.toNat, by cases b <;> simp <;> omega⟩
  monotone := by intro i j h; apply Fin.mk_le_mk.mpr; omega


private abbrev P := prodSSet B walkingIso
private def cell (i : Fin 4) : P.obj 5 := (B.map layers (side i), colors)

private theorem colorEq {m : Nat} {a b : walkingIso.obj m} (p : ∀ x, a.obj x = b.obj x) :
    a = b := by
  cases a with
  | mk x h _ _ =>
    cases b with
    | mk y g _ _ =>
      have e : x = y := funext p
      subst y
      have z : @h = @g := by
        funext i j w
        rfl
      cases z
      rfl

private theorem endpoint (i : Fin 4) (b : Bool) :
    P.map (base b) (cell i) = (side i, constWalkingIso b 2) := by
  apply Prod.ext
  · change B.map (base b) (B.map layers (side i)) = side i
    rw [← B.map_comp]
    have e : layers.comp (base b) = MonoMap.id 2 := by
      apply monoEq
      cases b <;> decide
    rw [e, B.map_id]
  · apply colorEq
    change ∀ x, decide (((base b).toFun x).val % 2 = 1) = b
    cases b <;> decide

private theorem boundaryPair (i j : Fin 3) (h : i.val ≤ j.val) :
    P.map (edge i) (cell j.succ) = P.map (edge j) (cell i.castSucc) := by
  apply Prod.ext
  · apply Subtype.ext
    change N.map (edge i) (N.map layers (N.map (skip j.succ) full)) =
      N.map (edge j) (N.map layers (N.map (skip i.castSucc) full))
    simp only [← N.map_comp]
    apply congrArg (fun α => N.map α full)
    apply monoEq
    revert h j i
    decide
  · apply colorEq
    change ∀ x, decide (((edge i).toFun x).val % 2 = 1) = decide (((edge j).toFun x).val % 2 = 1)
    revert h j i
    decide


private theorem cancel : ∀ a b c d e f : Bool,
    parity (a ^^ b ^^ c) (a ^^ d ^^ e) (b ^^ d ^^ f) (c ^^ e ^^ f) = false := by decide

private theorem combine : ∀ a b c d i j l m : Bool,
      parity (a ^^ i) (b ^^ j) (c ^^ l) (d ^^ m) = false → parity a b c d = parity i j l m := by
    decide

private theorem invariant (u v : SSetHom B Q) (h : JoyalHomotopic u v) : detect u = detect v := by
  obtain ⟨H,h₀,h₁⟩ := h
  let r (i : Fin 4) : Lab 5 := H.toFun (cell i)
  let w (i : Fin 4) (j : Fin 3) := strip (Q.map (edge j) (r i))
  have pair (i j : Fin 3) (e : i.val ≤ j.val) : w j.succ i = w i.castSucc j :=
    congrArg strip ((H.naturality (edge i) (cell j.succ)).symm.trans
      ((congrArg (fun z => H.toFun z) (boundaryPair i j e)).trans (H.naturality (edge j) (cell i.castSucc))))
  have delta (i : Fin 4) : (score u i ^^ score v i) = (w i 0 ^^ w i 1 ^^ w i 2) := by
    have z (b : Bool) : Q.map (base b) (r i) =
        H.toFun (side i, constWalkingIso b 2) :=
      (H.naturality (base b) (cell i)).symm.trans (congrArg (fun x => H.toFun x) (endpoint i b))
    have a : (r i).val 0 2 4 = score u i :=
      congrArg (fun l : Lab 2 => l.val 0 1 2) ((z false).trans (h₀ (side i)))
    have b : (r i).val 1 3 5 = score v i :=
      congrArg (fun l : Lab 2 => l.val 0 1 2) ((z true).trans (h₁ (side i)))
    rw [← a, ← b]
    exact prism (r i)
  have p01 : w 1 0 = w 0 0 := pair 0 0 (by decide)
  have p02 : w 2 0 = w 0 1 := pair 0 1 (by decide)
  have p03 : w 3 0 = w 0 2 := pair 0 2 (by decide)
  have p12 : w 2 1 = w 1 1 := pair 1 1 (by decide)
  have p13 : w 3 1 = w 1 2 := pair 1 2 (by decide)
  have p23 : w 3 2 = w 2 2 := pair 2 2 (by decide)
  apply combine
  rw [delta, delta, delta, delta, p01, p02, p03, p12, p13, p23]
  exact cancel _ _ _ _ _ _

private theorem result : OMA.R_mo_195276_R1.H4 :=
  ⟨Q, g, detect, qc, by decide, invariant, vanishes⟩

end BoundaryParity

theorem OMA.solution : OMA.R_mo_195276_R1.H4 := BoundaryParity.result

