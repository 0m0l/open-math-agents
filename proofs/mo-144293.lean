import OMAStatements.S_mo_144293
import Mathlib

open OMA.S_mo_144293

namespace Resolution

variable {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}

lemma cancelCast {U V : Type} (e : U = V) {x y : U} (h : cast e x = cast e y) : x = y := by
  cases e
  exact h

lemma transport {F : Int → Type} (z : ∀ i, F i) {i j : Int} (e : i = j) :
    cast (congrArg F e) (z i) = z j := by
  cases e
  rfl

def trivialMap (M N : GrMod A) : GrHom M N where
  fn := fun _ => N.zero
  map_zero := rfl
  map_add := fun _ _ => (N.zero_add _).symm
  map_smul := fun c _ => (N.smul_zero_right c).symm
  map_act := fun a _ => (N.act_zero_right a).symm
  map_hom := fun n _ _ => N.isHom_zero n

def identity (M : GrMod A) : GrHom M M where
  fn := id
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_act := fun _ _ => rfl
  map_hom := fun _ _ h => h

def residue (A : ConnGradedAlg k C) : GrMod A where
  carrier := k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  act a x := A.aug a * x
  isHom _ _ := True
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_zero_right := mul_zero
  act_zero_right := fun _ => mul_zero _
  act_add_right := fun _ => mul_add _
  act_one := by simp [A.aug_one]
  act_mul := by simp [A.aug_mul, mul_assoc]
  isHom_zero _ := trivial
  isHom_act _ _ _ _ _ _ := trivial

variable {I : GrComplex A} {d : Int}

lemma dimension (L : DerivedLocalCohom A)
    (hz : ∀ M i, ExtZero M I i ↔ KZeroCohom (L.complex M) (-i))
    (hn : ∀ M i, ExtNonzero M I i ↔ KNonzeroCohom (L.complex M) (-i)) :
    HasInjDim I 0 := by
  constructor
  · intro M i hi
    apply (hz M i).mpr
    intro x _
    rw [L.concentrated_nonneg M (-i) (by omega) x]
    exact ⟨(L.complex M).zero _, ((L.complex M).d_zero _).trans
      (transport (L.complex M).zero (Int.sub_add_cancel (-i) 1).symm).symm⟩
  · refine ⟨residue A, (hn _ _).mpr ?_⟩
    rw [neg_zero]
    apply L.h0_detects_torsion (residue A) (1 : k) _ (one_ne_zero : (1 : k) ≠ 0)
    refine ⟨1, fun m a hm ha => ?_⟩
    change A.aug a * 1 = 0
    rw [A.aug_pos m a hm ha, zero_mul]

lemma unique {e : Int} (hd : HasInjDim I d) (he : HasInjDim I e) : d = e := by
  suffices ∀ i j, HasInjDim I i → HasInjDim I j → j ≤ i from
    le_antisymm (this e d he hd) (this d e hd he)
  intro i j hi hj
  by_contra! h
  obtain ⟨M, f, hf, hn⟩ := hj.2
  obtain ⟨g, hg⟩ := hi.1 M j h f hf
  obtain ⟨x, hx⟩ := hn g
  exact hx (hg x)

lemma top (h : IsMinimalComplex I) (t : HasTopDeg I d) : HasInjDim I d := by
  have tz {i j : Int} (e : i = j) := transport (F := fun j => (I.obj j).carrier) (fun j => (I.obj j).zero) e
  constructor
  · intro M i hi f _
    refine ⟨trivialMap M _, fun x => ?_⟩
    rw [t.1 i hi (f.fn x), tz (Int.sub_add_cancel i 1).symm]
    exact (I.d _).map_zero
  · obtain ⟨n, x, hx, ne⟩ := t.2
    refine ⟨I.obj d, identity _, fun y => t.1 _ (by omega) _, fun g => ?_⟩
    by_contra! hg
    simp only [identity, id_eq] at hg
    have gn : g.fn x ≠ (I.obj (d - 1)).zero := by
      intro eg
      have ex := hg x
      rw [eg, (I.d _).map_zero] at ex
      exact ne (cancelCast _ (ex.symm.trans (tz (Int.sub_add_cancel d 1).symm).symm))
    obtain ⟨m, a, _, nz, ker⟩ := h _ n _ (g.map_hom n x hx) gn
    rw [← g.map_act, hg, ← tz (Int.sub_add_cancel d 1).symm] at ker
    have ax := cancelCast _ ker
    apply nz
    rw [← g.map_act, ax, g.map_zero]

lemma vanish (z : ∀ x : (I.obj d).carrier, x = (I.obj d).zero) :
    HasZeroCohom I d := by
  intro x _
  rw [z x]
  refine ⟨(I.obj _).zero, ?_⟩
  rw [(I.d _).map_zero]
  exact (transport (F := fun j => (I.obj j).carrier) (fun j => (I.obj j).zero) (Int.sub_add_cancel d 1).symm).symm

lemma bottom (h : IsMinimalComplex I) (b : HasBottomDeg I d) : HasNonzeroCohom I d := by
  obtain ⟨n, x, hx, ne⟩ := b.2
  obtain ⟨m, a, _, nz, ker⟩ := h d n x hx ne
  refine ⟨_, ker, fun y ey => nz ?_⟩
  rw [b.1 _ (by omega) y, (I.d _).map_zero] at ey
  exact cancelCast _ (ey.symm.trans
    (transport (F := fun j => (I.obj j).carrier) (fun j => (I.obj j).zero)
      (Int.sub_add_cancel d 1).symm).symm)

lemma bound {J : GrComplex A} {e : Int} (b : HasBottomDeg J e)
    (hn : HasNonzeroCohom J d) : e ≤ d := by
  by_contra! lt
  obtain ⟨x, hx, ne⟩ := hn
  obtain ⟨y, hy⟩ := vanish (I := J) (b.1 d lt) x hx
  exact ne y hy

def dual (k : Type) [Field k] : ConnGradedAlg k (k × k) where
  smul c x := (c * x.1, c * x.2)
  one := (1, 0)
  mul x y := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
  isHom n x := n = 0 ∨ x = 0
  aug := Prod.fst
  mul_assoc := by intros; ext <;> dsimp <;> ring
  one_mul := by intro x; simp
  mul_one := by intro x; simp
  mul_add_left := by intros; ext <;> simp <;> ring
  mul_add_right := by intros; ext <;> simp <;> ring
  smul_one := by intro x; simp
  smul_zero := by intro x; simp
  smul_add := by intros; ext <;> simp [mul_add]
  smul_mul_left := by intros; ext <;> dsimp <;> ring
  smul_mul_right := by intros; ext <;> dsimp <;> ring
  isHom_zero _ := Or.inr rfl
  isHom_one := Or.inl rfl
  isHom_mul := by
    rintro m n a b (rfl | rfl) (rfl | rfl) <;> simp
  aug_one := rfl
  aug_add _ _ := rfl
  aug_mul _ _ := rfl
  aug_pos := by
    rintro n a hn (rfl | rfl)
    · omega
    · rfl

def regular (A : ConnGradedAlg k C) : GrMod A where
  carrier := C
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := A.smul
  act := A.mul
  isHom _ _ := True
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_zero_right := by
    intro c
    have h := A.smul_add c 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  act_zero_right := by
    intro a
    have h := A.mul_add_right a 0 0
    rw [zero_add] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  act_add_right := A.mul_add_right
  act_one := A.one_mul
  act_mul := A.mul_assoc
  isHom_zero _ := trivial
  isHom_act _ _ _ _ _ _ := trivial

def emptyMod (A : ConnGradedAlg k C) : GrMod A where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  act _ _ := ()
  isHom _ _ := True
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  neg_add_cancel _ := rfl
  add_comm _ _ := rfl
  smul_zero_right _ := rfl
  act_zero_right _ := rfl
  act_add_right _ _ _ := rfl
  act_one _ := rfl
  act_mul _ _ _ := rfl
  isHom_zero _ := trivial
  isHom_act _ _ _ _ _ _ := trivial

def term (k : Type) [Field k] : Int → GrMod (dual k)
  | .negSucc 0 => regular (dual k)
  | .ofNat 0 => residue (dual k)
  | _ => emptyMod (dual k)

def diff (k : Type) [Field k] : ∀ i, GrHom (term k i) (term k (i + 1))
  | .negSucc 0 =>
    { fn := Prod.fst
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_act := fun _ _ => rfl
      map_hom := fun _ _ _ => trivial }
  | _ => trivialMap _ _

def exampleI (k : Type) [Field k] : GrComplex (dual k) where
  obj := term k
  d := diff k
  d_comp := by
    rintro (n | n) x
    · exact (diff k _).map_zero
    · cases n with
      | zero => rfl
      | succ n => exact (diff k _).map_zero

lemma outside (i : Int) (h : i ≠ -1) (g : i ≠ 0) :
    ∀ x : ((exampleI k).obj i).carrier, x = ((exampleI k).obj i).zero := by
  match i with
  | .ofNat 0 => exact (g rfl).elim
  | .negSucc 0 => exact (h rfl).elim
  | .ofNat (_ + 1) => intro x; rfl
  | .negSucc (_ + 1) => intro x; rfl

lemma minimal (k : Type) [Field k] : IsMinimalComplex (exampleI k) := by
  intro i n x _ ne
  by_cases hi : i = -1
  · subst i
    change k × k at x
    by_cases hx : x.1 = 0
    · refine ⟨0, (dual k).one, (dual k).isHom_one, ?_, ?_⟩
      · exact fun h => ne (((dual k).one_mul x).symm.trans h)
      · change ((dual k).mul (dual k).one x).1 = 0
        rw [(dual k).one_mul, hx]
    · refine ⟨0, (0, 1), Or.inl rfl, ?_, ?_⟩
      · change ((0 : k) * x.1, 0 * x.2 + 1 * x.1) ≠ (0, 0)
        simp [hx]
      · exact zero_mul x.1
  by_cases gi : i = 0
  · subst i
    exact ⟨0, (dual k).one, (dual k).isHom_one,
      by rw [GrMod.act_one]; exact ne, rfl⟩
  exact (ne (outside i hi gi x)).elim

end Resolution

open Resolution

theorem OMA.solution : type_of% @OMA.S_mo_144293.main := by
  have dims : ∀ (k C : Type) [Field k] [AddCommGroup C] (A : ConnGradedAlg k C)
      (R : BimodComplex A) (B : BalancedDualizingComplex A R),
      HasInjDim B.resL 0 ∧ HasInjDim B.resR 0 ∧
      (∀ dL dR : Int, HasInjDim B.resL dL → HasInjDim B.resR dR → dL = dR ∧ dL = 0) := by
    intro k C _ _ A R B
    have l := dimension B.locL B.localDualityL_zero B.localDualityL_nonzero
    have r := dimension B.locR B.localDualityR_zero B.localDualityR_nonzero
    refine ⟨l, r, fun _ _ hl hr => ?_⟩
    exact ⟨(unique hl l).trans (unique r hr), unique hl l⟩
  refine ⟨dims, fun _ _ _ _ _ _ _ => top, ?_, ?_⟩
  · intro k C _ _ A R B a d b e ha hd hb he
    obtain ⟨de, dz⟩ := (dims k C A R B).2.2 d e (top B.minL hd) (top B.minR he)
    have ab : a = b := le_antisymm
      (bound ha ((B.qisL_nonzero b).mpr ((B.qisR_nonzero b).mp (bottom B.minR hb))))
      (bound hb ((B.qisR_nonzero a).mpr ((B.qisL_nonzero a).mp (bottom B.minL ha))))
    exact ⟨de, dz, ab, by rw [de, ab]⟩
  · intro k _
    have bot : HasBottomDeg (exampleI k) (-1) := by
      refine ⟨fun i hi => outside i (by omega) (by omega), 0, ((1 : k), (0 : k)), trivial, ?_⟩
      exact fun h => one_ne_zero (congrArg Prod.fst h : (1 : k) = 0)
    have t : HasTopDeg (exampleI k) 0 :=
      ⟨fun i hi => outside i (by omega) (by omega), 0, (1 : k), trivial, (one_ne_zero : (1 : k) ≠ 0)⟩
    refine ⟨k × k, inferInstance, dual k, exampleI k, minimal k, bot, t,
      bottom (minimal k) bot, ?_, top (minimal k) t⟩
    intro i hi
    by_cases h : i = 0
    · subst i
      intro x _
      exact ⟨(x, (0 : k)), rfl⟩
    exact vanish (I := exampleI k) (outside i hi h)
