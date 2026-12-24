import OMAStatements.S_mo_479396
import Mathlib
-- Credit: @pankajarm

namespace OMA.X479

open OMA.S_mo_479396

instance acg (A : AbGrp) : AddCommGroup A.carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := fun n x => nsmul A n x
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun z x => zsmul A z x
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub := fun a b => A.add a (A.neg b)
  sub_eq_add_neg := fun _ _ => rfl

theorem add_def (A : AbGrp) (x y : A.carrier) : A.add x y = x + y := rfl
theorem zero_def (A : AbGrp) : A.zero = (0 : A.carrier) := rfl
theorem neg_def (A : AbGrp) (x : A.carrier) : A.neg x = -x := rfl
theorem nsmul_def (A : AbGrp) (n : ℕ) (x : A.carrier) : nsmul A n x = n • x := rfl
theorem zsmul_def (A : AbGrp) (n : ℤ) (x : A.carrier) : zsmul A n x = n • x := rfl

/-- AbGrp from a Mathlib additive group. -/
def ofACG (G : Type) [AddCommGroup G] : AbGrp where
  carrier := G
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  add_comm := add_comm

theorem nsmul_ofACG (G : Type) [AddCommGroup G] (n : ℕ) (x : G) :
    nsmul (ofACG G) n x = n • x := by
  induction n with
  | zero => simp [OMA.S_mo_479396.nsmul, ofACG]
  | succ n ih =>
    show (ofACG G).add (nsmul (ofACG G) n x) x = _
    rw [ih, succ_nsmul]; rfl

def toAM {A B : AbGrp} (f : AbHom A B) : A.carrier →+ B.carrier where
  toFun := f.toFun
  map_zero' := by
    have h := f.map_add A.zero A.zero
    rw [A.zero_add] at h
    have : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
      rw [← h, B.add_zero]
    change f.toFun 0 = 0
    have := congrArg (fun t => B.add (B.neg (f.toFun A.zero)) t) this
    simp only [← B.add_assoc, B.add_left_neg, B.zero_add] at this
    exact this
  map_add' := f.map_add

def ofAM {A B : AbGrp} (f : A.carrier →+ B.carrier) : AbHom A B where
  toFun := f
  map_add := f.map_add

@[simp] theorem toAM_apply {A B : AbGrp} (f : AbHom A B) (x : A.carrier) : toAM f x = f.toFun x := rfl

theorem AbHom.ext' {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [AbHom.mk.injEq]
  funext x; exact h x

theorem hom_zero {A B : AbGrp} (f : AbHom A B) : f.toFun 0 = 0 := (toAM f).map_zero
theorem hom_zero' {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := (toAM f).map_zero
theorem hom_add {A B : AbGrp} (f : AbHom A B) (x y : A.carrier) : f.toFun (x + y) = f.toFun x + f.toFun y :=
  f.map_add x y
theorem hom_neg {A B : AbGrp} (f : AbHom A B) (x : A.carrier) : f.toFun (-x) = -f.toFun x :=
  (toAM f).map_neg x
theorem hom_sub {A B : AbGrp} (f : AbHom A B) (x y : A.carrier) : f.toFun (x - y) = f.toFun x - f.toFun y :=
  (toAM f).map_sub x y
theorem hom_nsmul {A B : AbGrp} (f : AbHom A B) (n : ℕ) (x : A.carrier) : f.toFun (n • x) = n • f.toFun x :=
  (toAM f).map_nsmul n x
theorem hom_zsmul {A B : AbGrp} (f : AbHom A B) (n : ℤ) (x : A.carrier) : f.toFun (n • x) = n • f.toFun x :=
  (toAM f).map_zsmul n x

@[simp] theorem comp_apply {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B) (x : A.carrier) :
    (AbHom.comp g f).toFun x = g.toFun (f.toFun x) := rfl
@[simp] theorem id_apply {A : AbGrp} (x : A.carrier) : (AbHom.id A).toFun x = x := rfl
@[simp] theorem zero_apply {A B : AbGrp} (x : A.carrier) : (AbHom.zero A B).toFun x = 0 := rfl

theorem comp_assoc {A B C D : AbGrp} (h : AbHom C D) (g : AbHom B C) (f : AbHom A B) :
    AbHom.comp (AbHom.comp h g) f = AbHom.comp h (AbHom.comp g f) := rfl
@[simp] theorem comp_id {A B : AbGrp} (f : AbHom A B) : AbHom.comp f (AbHom.id A) = f := rfl
@[simp] theorem id_comp {A B : AbGrp} (f : AbHom A B) : AbHom.comp (AbHom.id B) f = f := rfl

/-- `s` acts invertibly. -/
def Inv (T : AbGrp) (s : ℕ) : Prop := Function.Bijective (fun x : T.carrier => s • x)

/-- Divisibility data for predicate P. -/
def Div (P : ℕ → Prop) (T : AbGrp) : Prop := ∀ s, P s → Inv T s

noncomputable def dv {T : AbGrp} {s : ℕ} (h : Inv T s) (x : T.carrier) : T.carrier :=
  Function.surjInv h.2 x

theorem smul_dv {T : AbGrp} {s : ℕ} (h : Inv T s) (x : T.carrier) : s • dv h x = x :=
  Function.surjInv_eq h.2 x

theorem dv_smul {T : AbGrp} {s : ℕ} (h : Inv T s) (x : T.carrier) : dv h (s • x) = x :=
  h.1 (smul_dv h _)

theorem inv_cancel {T : AbGrp} {s : ℕ} (h : Inv T s) {x y : T.carrier} (e : s • x = s • y) : x = y :=
  h.1 e

/-- Homs commute with division. -/
theorem hom_dv {A B : AbGrp} (f : AbHom A B) {s : ℕ} (hA : Inv A s) (hB : Inv B s) (x : A.carrier) :
    f.toFun (dv hA x) = dv hB (f.toFun x) := by
  apply hB.1
  simp only
  rw [smul_dv, ← hom_nsmul, smul_dv]

def P_p (p : ℕ) (s : ℕ) : Prop := 1 ≤ s ∧ Nat.gcd s p = 1
def P_i (p : ℕ) (s : ℕ) : Prop := ∃ k, s = p ^ k
def P_q (s : ℕ) : Prop := 1 ≤ s

noncomputable def mkZModP (p : ℕ) (T : AbGrp) (h : Div (P_p p) T) : ZModP p where
  toAbGrp := T
  divCoprime s hs hg x := dv (h s ⟨hs, hg⟩) x
  nsmul_divCoprime s hs hg x := smul_dv (h s ⟨hs, hg⟩) x
  divCoprime_nsmul s hs hg x := dv_smul (h s ⟨hs, hg⟩) x

noncomputable def mkZInvP (p : ℕ) (T : AbGrp) (h : Div (P_i p) T) : ZInvP p where
  toAbGrp := T
  divP x := dv (h p ⟨1, (pow_one p).symm⟩) x
  nsmul_divP x := smul_dv (h p ⟨1, (pow_one p).symm⟩) x
  divP_nsmul x := dv_smul (h p ⟨1, (pow_one p).symm⟩) x

noncomputable def mkQMod (T : AbGrp) (h : Div P_q T) : QMod where
  toAbGrp := T
  divPos s hs x := dv (h s hs) x
  nsmul_divPos s hs x := smul_dv (h s hs) x
  divPos_nsmul s hs x := dv_smul (h s hs) x

theorem inv_of_div {T : AbGrp} {s : ℕ} (d : T.carrier → T.carrier) (h1 : ∀ x, s • d x = x)
    (h2 : ∀ x, d (s • x) = x) : Inv T s :=
  ⟨fun x y e => by simp only at e; rw [← h2 x, e, h2], fun x => ⟨d x, h1 x⟩⟩

theorem inv_mul {T : AbGrp} {s t : ℕ} (hs : Inv T s) (ht : Inv T t) : Inv T (s * t) := by
  have : (fun x : T.carrier => (s * t) • x) = (fun x => s • x) ∘ (fun x => t • x) := by
    funext x; simp [mul_smul]
  unfold Inv; rw [this]; exact hs.comp ht

theorem inv_one (T : AbGrp) : Inv T 1 := by
  unfold Inv; simp only [one_smul]; exact Function.bijective_id

theorem inv_pow {T : AbGrp} {s : ℕ} (hs : Inv T s) (k : ℕ) : Inv T (s ^ k) := by
  induction k with
  | zero => simpa using inv_one T
  | succ k ih => rw [pow_succ]; exact inv_mul ih hs

theorem div_ZModP {p : ℕ} (N : ZModP p) : Div (P_p p) N.toAbGrp :=
  fun s hs => inv_of_div (N.divCoprime s hs.1 hs.2) (N.nsmul_divCoprime s hs.1 hs.2)
    (N.divCoprime_nsmul s hs.1 hs.2)

theorem div_ZInvP {p : ℕ} (M : ZInvP p) : Div (P_i p) M.toAbGrp := by
  rintro s ⟨k, rfl⟩
  exact inv_pow (inv_of_div M.divP M.nsmul_divP M.divP_nsmul) k

theorem div_QMod (V : QMod) : Div P_q V.toAbGrp :=
  fun s hs => inv_of_div (V.divPos s hs) (V.nsmul_divPos s hs) (V.divPos_nsmul s hs)

theorem div_QMod_p {p : ℕ} (V : QMod) : Div (P_p p) V.toAbGrp :=
  fun s hs => div_QMod V s hs.1

theorem div_QMod_i {p : ℕ} (hp : IsPrime p) (V : QMod) : Div (P_i p) V.toAbGrp := by
  rintro s ⟨k, rfl⟩
  exact div_QMod V _ (Nat.one_le_pow _ _ (by have := hp.1; omega))


theorem inv_ofACG_iff (G : Type) [AddCommGroup G] (s : ℕ) :
    Inv (ofACG G) s ↔ Function.Bijective (fun x : G => s • x) := by
  unfold Inv
  have : (fun x : (ofACG G).carrier => s • x) = (fun x : G => s • x) := by
    funext x; exact nsmul_ofACG G s x
  exact Iff.of_eq (congrArg Function.Bijective this)

/-- Closure hypotheses for the predicate. -/
structure Good (P : ℕ → Prop) : Prop where
  one : P 1
  mul : ∀ s t, P s → P t → P (s * t)

def SP (P : ℕ → Prop) (hP : Good P) : Submonoid ℤ where
  carrier := {z | ∃ s, P s ∧ z = (s : ℤ)}
  one_mem' := ⟨1, hP.one, rfl⟩
  mul_mem' := by
    rintro a b ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s * t, hP.mul s t hs ht, by push_cast; ring⟩

def IsLoc (P : ℕ → Prop) (A L : AbGrp) (ι : AbHom A L) : Prop :=
  Div P L ∧ ∀ T : AbGrp, Div P T → ∀ g : AbHom A T, ∃! h : AbHom L T, AbHom.comp h ι = g

def LocProps (P : ℕ → Prop) (A L : AbGrp) (ι : AbHom A L) : Prop :=
  (∀ x : L.carrier, ∃ s, P s ∧ ∃ a, s • x = ι.toFun a) ∧
  (∀ a, ι.toFun a = 0 → ∃ s, P s ∧ s • a = 0)

section explicit

variable (P : ℕ → Prop) (hP : Good P) (A : AbGrp)

abbrev LM := LocalizedModule (SP P hP) A.carrier

def LocAb : AbGrp := ofACG (LM P hP A)

def sel (s : ℕ) (hs : P s) : SP P hP := ⟨(s : ℤ), s, hs, rfl⟩

noncomputable def nat_of {P : ℕ → Prop} {hP : Good P} (t : SP P hP) : ℕ := Classical.choose t.2

theorem nat_of_spec {P : ℕ → Prop} {hP : Good P} (t : SP P hP) :
    P (nat_of t) ∧ (t : ℤ) = (nat_of t : ℤ) := Classical.choose_spec t.2

theorem nat_of_cast {P : ℕ → Prop} {hP : Good P} (t : SP P hP) : (t : ℤ) = (nat_of t : ℤ) :=
  (nat_of_spec t).2

theorem nat_of_mul {P : ℕ → Prop} {hP : Good P} (t u : SP P hP) : nat_of (t * u) = nat_of t * nat_of u := by
  have h := nat_of_cast (t * u)
  rw [Submonoid.coe_mul, nat_of_cast t, nat_of_cast u] at h
  exact_mod_cast h.symm

theorem nat_of_one {P : ℕ → Prop} {hP : Good P} : nat_of (1 : SP P hP) = 1 := by
  have h := nat_of_cast (1 : SP P hP)
  rw [OneMemClass.coe_one] at h
  exact_mod_cast h.symm

theorem nat_of_sel (P : ℕ → Prop) (hP : Good P) (s : ℕ) (hs : P s) : nat_of (sel P hP s hs) = s := by
  have h := nat_of_cast (sel P hP s hs)
  have h2 : ((sel P hP s hs : SP P hP) : ℤ) = (s : ℤ) := rfl
  rw [h2] at h
  exact_mod_cast h.symm

theorem sp_smul {P : ℕ → Prop} {hP : Good P} (t : SP P hP) (a : A.carrier) :
    t • a = nat_of t • a := by
  rw [Submonoid.smul_def, (nat_of_spec t).2, natCast_zsmul]

def mkL (a : A.carrier) (t : SP P hP) : (LocAb P hP A).carrier := LocalizedModule.mk a t

def locι : AbHom A (LocAb P hP A) where
  toFun a := mkL P hP A a 1
  map_add x y := by
    show LocalizedModule.mk (x + y) 1 = LocalizedModule.mk x 1 + LocalizedModule.mk y 1
    rw [LocalizedModule.mk_add_mk]
    simp

theorem mkL_add_same (a b : A.carrier) (t : SP P hP) :
    mkL P hP A a t + mkL P hP A b t = mkL P hP A (a + b) t := by
  show LocalizedModule.mk a t + LocalizedModule.mk b t = LocalizedModule.mk (a + b) t
  rw [LocalizedModule.mk_add_mk, ← smul_add]
  exact LocalizedModule.mk_cancel_common_left t t (a + b)

theorem mkL_zero (t : SP P hP) : mkL P hP A 0 t = 0 := LocalizedModule.zero_mk t

theorem mkL_nsmul (n : ℕ) (a : A.carrier) (t : SP P hP) :
    n • mkL P hP A a t = mkL P hP A (n • a) t := by
  induction n with
  | zero => rw [zero_smul, zero_smul, mkL_zero]
  | succ n ih => rw [succ_nsmul, ih, mkL_add_same, succ_nsmul]

theorem mkL_cancel (s : ℕ) (hs : P s) (t : SP P hP) (a : A.carrier) :
    mkL P hP A (s • a) (sel P hP s hs * t) = mkL P hP A a t := by
  have := LocalizedModule.mk_cancel_common_left (sel P hP s hs) t a
  rw [sp_smul, nat_of_sel] at this
  exact this

theorem mkL_eq_iff (a b : A.carrier) (t u : SP P hP) :
    mkL P hP A a t = mkL P hP A b u ↔
      ∃ v : SP P hP, nat_of v • nat_of u • a = nat_of v • nat_of t • b := by
  show (LocalizedModule.mk a t : LM P hP A) = LocalizedModule.mk b u ↔ _
  rw [LocalizedModule.mk_eq]
  simp only [sp_smul]

theorem mkL_induct (x : (LocAb P hP A).carrier) : ∃ a t, x = mkL P hP A a t := by
  induction x using LocalizedModule.induction_on with
  | h a t => exact ⟨a, t, rfl⟩

theorem loc_div : Div P (LocAb P hP A) := by
  intro s hs
  constructor
  · intro x y e
    simp only at e
    have e2 : s • (x - y) = 0 := by rw [smul_sub, e, sub_self]
    rw [← sub_eq_zero]
    obtain ⟨a, t, ht⟩ := mkL_induct P hP A (x - y)
    rw [ht, mkL_nsmul, ← mkL_zero P hP A 1, mkL_eq_iff] at e2
    obtain ⟨v, hv⟩ := e2
    rw [ht, ← mkL_zero P hP A 1, mkL_eq_iff]
    refine ⟨v * sel P hP s hs, ?_⟩
    simp only [smul_zero, nat_of_one, one_smul] at hv ⊢
    rw [nat_of_mul, nat_of_sel, mul_comm, mul_smul, smul_comm]
    rw [hv]
  · intro x
    obtain ⟨a, t, rfl⟩ := mkL_induct P hP A x
    exact ⟨mkL P hP A a (sel P hP s hs * t), by
      simp only; rw [mkL_nsmul, mkL_cancel]⟩


theorem loc_props : LocProps P A (LocAb P hP A) (locι P hP A) := by
  constructor
  · intro x
    obtain ⟨a, t, rfl⟩ := mkL_induct P hP A x
    refine ⟨nat_of t, (nat_of_spec t).1, a, ?_⟩
    show _ = mkL P hP A a 1
    rw [mkL_nsmul, mkL_eq_iff]
    exact ⟨1, by simp [nat_of_one]⟩
  · intro a ha
    change mkL P hP A a 1 = 0 at ha
    rw [← mkL_zero P hP A 1, mkL_eq_iff] at ha
    obtain ⟨v, hv⟩ := ha
    refine ⟨nat_of v, (nat_of_spec v).1, ?_⟩
    simpa [nat_of_one] using hv

end explicit

theorem dv_eq_iff {T : AbGrp} {s : ℕ} (h : Inv T s) (x y : T.carrier) : y = dv h x ↔ s • y = x := by
  constructor
  · rintro rfl; exact smul_dv h x
  · intro e; rw [← e, dv_smul]

section crit

variable {P : ℕ → Prop} {A L : AbGrp} {ι : AbHom A L}

theorem crit_key (hP : Good P) (hL : LocProps P A L ι) {T : AbGrp} (hT : Div P T) (g : AbHom A T)
    {x : L.carrier} {s s' : ℕ} (hs : P s) (hs' : P s') {a a' : A.carrier}
    (ha : s • x = ι.toFun a) (ha' : s' • x = ι.toFun a') :
    dv (hT s hs) (g.toFun a) = dv (hT s' hs') (g.toFun a') := by
  have e : ι.toFun (s' • a - s • a') = 0 := by
    rw [hom_sub, hom_nsmul, hom_nsmul, ← ha, ← ha', smul_smul, smul_smul, mul_comm, sub_self]
  obtain ⟨u, hu, hu0⟩ := hL.2 _ e
  have e2 : (u * s') • g.toFun a = (u * s) • g.toFun a' := by
    have := congrArg g.toFun hu0
    rw [hom_zero, smul_sub, hom_sub, hom_nsmul, hom_nsmul, hom_nsmul, hom_nsmul, sub_eq_zero] at this
    rw [mul_smul, mul_smul]; exact this
  have hI := hT _ (hP.mul _ _ (hP.mul _ _ hu hs) hs')
  apply hI.1
  simp only
  calc (u * s * s') • dv (hT s hs) (g.toFun a) = (u * s') • (s • dv (hT s hs) (g.toFun a)) := by
        rw [smul_smul]; ring_nf
    _ = (u * s') • g.toFun a := by rw [smul_dv]
    _ = (u * s) • g.toFun a' := e2
    _ = (u * s * s') • dv (hT s' hs') (g.toFun a') := by
        rw [mul_smul (u * s) s', smul_dv]

noncomputable def critS (hL : LocProps P A L ι) (x : L.carrier) : ℕ := Classical.choose (hL.1 x)
theorem critS_spec (hL : LocProps P A L ι) (x : L.carrier) :
    P (critS hL x) ∧ ∃ a, critS hL x • x = ι.toFun a := Classical.choose_spec (hL.1 x)
noncomputable def critA (hL : LocProps P A L ι) (x : L.carrier) : A.carrier :=
  Classical.choose (critS_spec hL x).2
theorem critA_spec (hL : LocProps P A L ι) (x : L.carrier) :
    critS hL x • x = ι.toFun (critA hL x) := Classical.choose_spec (critS_spec hL x).2

noncomputable def critH (hP : Good P) (hL : LocProps P A L ι) {T : AbGrp} (hT : Div P T) (g : AbHom A T) :
    AbHom L T where
  toFun x := dv (hT _ (critS_spec hL x).1) (g.toFun (critA hL x))
  map_add x y := by
    set s := critS hL x
    set t := critS hL y
    have hs := (critS_spec hL x).1
    have ht := (critS_spec hL y).1
    have e : (s * t) • (L.add x y) = ι.toFun (t • critA hL x + s • critA hL y) := by
      rw [hom_add, hom_nsmul, hom_nsmul, ← critA_spec, ← critA_spec, add_def, smul_add,
        smul_smul, smul_smul, mul_comm t s]
    rw [crit_key hP hL hT g (critS_spec hL _).1 (hP.mul _ _ hs ht) (critA_spec hL _) e]
    rw [add_def, eq_comm, dv_eq_iff, smul_add, hom_add, hom_nsmul, hom_nsmul]
    congr 1
    · rw [mul_comm, mul_smul, smul_dv]
    · rw [mul_smul, smul_dv]

theorem crit (hP : Good P) (hL : LocProps P A L ι) (hD : Div P L) : IsLoc P A L ι := by
  refine ⟨hD, fun T hT g => ⟨critH hP hL hT g, ?_, ?_⟩⟩
  · apply AbHom.ext'
    intro a
    show dv (hT _ (critS_spec hL (ι.toFun a)).1) (g.toFun (critA hL (ι.toFun a))) = g.toFun a
    have e1 : (1 : ℕ) • ι.toFun a = ι.toFun a := one_smul _ _
    rw [crit_key hP hL hT g (critS_spec hL _).1 hP.one (critA_spec hL _) e1]
    rw [eq_comm, dv_eq_iff, one_smul]
  · intro h hh
    apply AbHom.ext'
    intro x
    show _ = dv (hT _ (critS_spec hL x).1) (g.toFun (critA hL x))
    rw [dv_eq_iff, ← hom_nsmul, critA_spec, ← hh]
    rfl

end crit

theorem loc_isLoc (P : ℕ → Prop) (hP : Good P) (A : AbGrp) :
    IsLoc P A (LocAb P hP A) (locι P hP A) :=
  crit hP (loc_props P hP A) (loc_div P hP A)

theorem isLoc_iso {P : ℕ → Prop} {A L L' : AbGrp} {ι : AbHom A L} {ι' : AbHom A L'}
    (h : IsLoc P A L ι) (h' : IsLoc P A L' ι') :
    ∃ φ : AbHom L L', AbHom.comp φ ι = ι' ∧ ∃ ψ : AbHom L' L, AbHom.comp ψ ι' = ι ∧
      AbHom.comp ψ φ = AbHom.id L ∧ AbHom.comp φ ψ = AbHom.id L' := by
  obtain ⟨φ, hφ, -⟩ := h.2 L' h'.1 ι'
  obtain ⟨ψ, hψ, -⟩ := h'.2 L h.1 ι
  refine ⟨φ, hφ, ψ, hψ, ?_, ?_⟩
  · obtain ⟨_, _, hu⟩ := h.2 L h.1 ι
    rw [hu (AbHom.comp ψ φ) (by show AbHom.comp (AbHom.comp ψ φ) ι = ι; rw [comp_assoc, hφ, hψ]),
      hu (AbHom.id L) rfl]
  · obtain ⟨_, _, hu⟩ := h'.2 L' h'.1 ι'
    rw [hu (AbHom.comp φ ψ) (by show AbHom.comp (AbHom.comp φ ψ) ι' = ι'; rw [comp_assoc, hψ, hφ]),
      hu (AbHom.id L') rfl]

theorem isLoc_props {P : ℕ → Prop} (hP : Good P) {A L : AbGrp} {ι : AbHom A L}
    (h : IsLoc P A L ι) : LocProps P A L ι := by
  obtain ⟨φ, hφ, ψ, hψ, h1, h2⟩ := isLoc_iso (loc_isLoc P hP A) h
  obtain ⟨p1, p2⟩ := loc_props P hP A
  constructor
  · intro x
    obtain ⟨s, hs, a, ha⟩ := p1 (ψ.toFun x)
    refine ⟨s, hs, a, ?_⟩
    have := congrArg φ.toFun ha
    rw [hom_nsmul] at this
    have e : φ.toFun (ψ.toFun x) = x := congrArg (fun f => AbHom.toFun f x) h2
    rw [e] at this
    rw [this, ← hφ]; rfl
  · intro a ha
    apply p2
    rw [← hψ]
    show ψ.toFun (ι.toFun a) = 0
    rw [ha, hom_zero]


theorem good_p {p : ℕ} (hp : IsPrime p) : Good (P_p p) :=
  ⟨⟨le_refl 1, Nat.gcd_one_left p⟩, fun s t hs ht =>
    ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := hs.1; omega) (by have := ht.1; omega)),
      Nat.Coprime.mul_left hs.2 ht.2⟩⟩

theorem good_i (p : ℕ) : Good (P_i p) :=
  ⟨⟨0, (pow_zero p).symm⟩, fun s t ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, pow_add]⟩⟩

theorem good_q : Good P_q :=
  ⟨le_refl 1, fun s t hs ht => Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by unfold P_q at hs; omega) (by unfold P_q at ht; omega))⟩

section ext
variable {P : ℕ → Prop} {A L : AbGrp} {ι : AbHom A L}

noncomputable def lext (h : IsLoc P A L ι) {T : AbGrp} (hT : Div P T) (g : AbHom A T) : AbHom L T :=
  Classical.choose (h.2 T hT g)

theorem lext_comp (h : IsLoc P A L ι) {T : AbGrp} (hT : Div P T) (g : AbHom A T) :
    AbHom.comp (lext h hT g) ι = g := (Classical.choose_spec (h.2 T hT g)).1

theorem lext_apply (h : IsLoc P A L ι) {T : AbGrp} (hT : Div P T) (g : AbHom A T) (a : A.carrier) :
    (lext h hT g).toFun (ι.toFun a) = g.toFun a :=
  congrArg (fun f => AbHom.toFun f a) (lext_comp h hT g)

theorem lext_unique (h : IsLoc P A L ι) {T : AbGrp} (hT : Div P T) (g : AbHom A T)
    (k : AbHom L T) (hk : AbHom.comp k ι = g) : k = lext h hT g :=
  (Classical.choose_spec (h.2 T hT g)).2 k hk

theorem lext_eq (h : IsLoc P A L ι) {T : AbGrp} (hT : Div P T) (k k' : AbHom L T)
    (hk : AbHom.comp k ι = AbHom.comp k' ι) : k = k' :=
  (lext_unique h hT _ k hk).trans (lext_unique h hT _ k' rfl).symm

end ext

noncomputable def myLp (p : ℕ) (hp : IsPrime p) : LocAtPFunctor p where
  obj A := mkZModP p (LocAb (P_p p) (good_p hp) A) (loc_div _ _ A)
  unit A := locι (P_p p) (good_p hp) A
  extend A N' g := lext (loc_isLoc (P_p p) (good_p hp) A) (div_ZModP N') g
  extend_unit A N' g := lext_comp _ _ g
  extend_unique A N' g h hh := lext_unique _ _ g h hh
  map {A B} g := lext (loc_isLoc (P_p p) (good_p hp) A) (loc_div _ _ B)
    (AbHom.comp (locι (P_p p) (good_p hp) B) g)
  map_unit g := lext_comp _ _ _

noncomputable def myLi (p : ℕ) : LocInvPFunctor p where
  obj A := mkZInvP p (LocAb (P_i p) (good_i p) A) (loc_div _ _ A)
  unit A := locι (P_i p) (good_i p) A
  extend A N' g := lext (loc_isLoc (P_i p) (good_i p) A) (div_ZInvP N') g
  extend_unit A N' g := lext_comp _ _ g
  extend_unique A N' g h hh := lext_unique _ _ g h hh
  map {A B} g := lext (loc_isLoc (P_i p) (good_i p) A) (loc_div _ _ B)
    (AbHom.comp (locι (P_i p) (good_i p) B) g)
  map_unit g := lext_comp _ _ _

noncomputable def myF (p : ℕ) : RatFunctor p where
  obj M := mkQMod (LocAb P_q good_q M.toAbGrp) (loc_div _ _ _)
  unit M := locι P_q good_q M.toAbGrp
  extend M V' g := lext (loc_isLoc P_q good_q M.toAbGrp) (div_QMod V') g
  extend_unit M V' g := lext_comp _ _ g
  extend_unique M V' g h hh := lext_unique _ _ g h hh
  map {M₁ M₂} g := lext (loc_isLoc P_q good_q M₁.toAbGrp) (loc_div _ _ M₂.toAbGrp)
    (AbHom.comp (locι P_q good_q M₂.toAbGrp) g)
  map_unit g := lext_comp _ _ _
  map_id M := by
    symm
    apply lext_unique
    rfl
  map_comp {M₁ M₂ M₃} g f := by
    symm
    apply lext_unique
    apply AbHom.ext'
    intro x
    show (lext _ _ _).toFun ((lext _ _ _).toFun ((locι P_q good_q M₁.toAbGrp).toFun x)) = _
    erw [lext_apply, comp_apply, lext_apply]
    rfl

/-! Abstract functors are localizations. -/

theorem Lp_isLoc {p : ℕ} (Lp : LocAtPFunctor p) (A : AbGrp) :
    IsLoc (P_p p) A (Lp.obj A).toAbGrp (Lp.unit A) :=
  ⟨div_ZModP _, fun T hT g => ⟨Lp.extend A (mkZModP p T hT) g, Lp.extend_unit A (mkZModP p T hT) g,
    fun h hh => Lp.extend_unique A (mkZModP p T hT) g h hh⟩⟩

theorem Li_isLoc {p : ℕ} (Li : LocInvPFunctor p) (A : AbGrp) :
    IsLoc (P_i p) A (Li.obj A).toAbGrp (Li.unit A) :=
  ⟨div_ZInvP _, fun T hT g => ⟨Li.extend A (mkZInvP p T hT) g, Li.extend_unit A (mkZInvP p T hT) g,
    fun h hh => Li.extend_unique A (mkZInvP p T hT) g h hh⟩⟩

theorem F_isLoc {p : ℕ} (F : RatFunctor p) (M : ZInvP p) :
    IsLoc P_q M.toAbGrp (F.obj M).toAbGrp (F.unit M) :=
  ⟨div_QMod _, fun T hT g => ⟨F.extend M (mkQMod T hT) g, F.extend_unit M (mkQMod T hT) g,
    fun h hh => F.extend_unique M (mkQMod T hT) g h hh⟩⟩

theorem F_map_eq {p : ℕ} (F : RatFunctor p) {M₁ M₂ : ZInvP p} (g : AbHom M₁.toAbGrp M₂.toAbGrp)
    (k : AbHom (F.obj M₁).toAbGrp (F.obj M₂).toAbGrp)
    (hk : AbHom.comp k (F.unit M₁) = AbHom.comp (F.unit M₂) g) : F.map g = k :=
  lext_eq (F_isLoc F M₁) (div_QMod _) _ _ (by rw [F.map_unit, hk])

theorem F_map_zero {p : ℕ} (F : RatFunctor p) (M₁ M₂ : ZInvP p) :
    F.map (AbHom.zero M₁.toAbGrp M₂.toAbGrp) = AbHom.zero _ _ :=
  F_map_eq F _ _ (AbHom.ext' fun x => by simp [hom_zero])


theorem isPrime_prime {p : ℕ} (hp : IsPrime p) : Nat.Prime p := by
  rw [Nat.prime_def_lt]
  refine ⟨hp.1, fun m hm hd => ?_⟩
  obtain ⟨e, he⟩ := hd
  have hp0 : 0 < p := by have := hp.1; omega
  rcases hp.2 m e (by rw [← he]) with h | h
  · have hm0 : m ≠ 0 := by rintro rfl; simp at he; omega
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h) (by omega)
  · have he0 : e ≠ 0 := by rintro rfl; simp at he; omega
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero he0) h
    have h2 : e ≤ p := by
      rw [he]; exact Nat.le_mul_of_pos_left e (Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega))
    have : e = p := le_antisymm h2 h1
    subst this
    have := he
    nlinarith [Nat.pos_of_ne_zero (show m ≠ 0 by rintro rfl; simp at he; omega)]

theorem decomp {p : ℕ} (hp : IsPrime p) (d : ℕ) (hd : 1 ≤ d) : ∃ e n', P_p p n' ∧ d = p ^ e * n' := by
  have hpp := isPrime_prime hp
  obtain ⟨e, n', hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : d ≠ 0) p hpp.one_lt.ne'
  refine ⟨e, n', ⟨?_, ?_⟩, rfl⟩
  · rcases Nat.eq_zero_or_pos n' with h | h
    · subst h; simp at hd
    · exact h
  · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpp).2 hn)

theorem cop_pow {p : ℕ} {s : ℕ} (hs : P_p p s) (k : ℕ) : Nat.Coprime s (p ^ k) :=
  Nat.Coprime.pow_right k hs.2

theorem bez_zero {B : AbGrp} {S T : ℕ} (h : Nat.Coprime S T) {c : B.carrier}
    (h1 : S • c = 0) (h2 : T • c = 0) : c = 0 := by
  obtain ⟨α, β, hab⟩ := Nat.Coprime.isCoprime h
  have h1' : (S : ℤ) • c = 0 := by rw [natCast_zsmul]; exact h1
  have h2' : (T : ℤ) • c = 0 := by rw [natCast_zsmul]; exact h2
  calc c = (α * S + β * T) • c := by rw [hab, one_smul]
    _ = α • ((S : ℤ) • c) + β • ((T : ℤ) • c) := by rw [add_smul, mul_smul, mul_smul]
    _ = 0 := by rw [h1', h2', smul_zero, smul_zero, add_zero]

theorem bez_mk {B : AbGrp} {S T : ℕ} (h : Nat.Coprime S T) {c₁ c₂ : B.carrier}
    (hc : T • c₁ = S • c₂) : ∃ b : B.carrier, S • b = c₁ ∧ T • b = c₂ := by
  obtain ⟨α, β, hab⟩ := Nat.Coprime.isCoprime h
  have hc' : (T : ℤ) • c₁ = (S : ℤ) • c₂ := by rw [natCast_zsmul, natCast_zsmul]; exact hc
  refine ⟨α • c₁ + β • c₂, ?_, ?_⟩
  · rw [← natCast_zsmul]
    calc (S : ℤ) • (α • c₁ + β • c₂) = (α * S) • c₁ + β • ((S : ℤ) • c₂) := by
          rw [smul_add, smul_smul, smul_comm, mul_comm]
      _ = (α * S) • c₁ + β • ((T : ℤ) • c₁) := by rw [hc']
      _ = (α * S + β * T) • c₁ := by rw [add_smul, mul_smul β]
      _ = c₁ := by rw [hab, one_smul]
  · rw [← natCast_zsmul]
    calc (T : ℤ) • (α • c₁ + β • c₂) = α • ((T : ℤ) • c₁) + (β * T) • c₂ := by
          rw [smul_add, smul_smul, smul_smul, mul_comm (T : ℤ) α, mul_smul α, mul_comm (T : ℤ) β]
      _ = α • ((S : ℤ) • c₂) + (β * T) • c₂ := by rw [hc']
      _ = (α * S + β * T) • c₂ := by rw [add_smul, mul_smul α]
      _ = c₂ := by rw [hab, one_smul]


section frac
variable {p : ℕ} {B N M V : AbGrp} {ιN : AbHom B N} {ιM : AbHom B M}
  {ιV : AbHom M V}

theorem frac_uniq (hp : IsPrime p) (hN : IsLoc (P_p p) B N ιN) (hM : IsLoc (P_i p) B M ιM) (b b' : B.carrier)
    (h1 : ιN.toFun b = ιN.toFun b') (h2 : ιM.toFun b = ιM.toFun b') : b = b' := by
  obtain ⟨s, hs, e1⟩ := (isLoc_props (good_p hp) hN).2 (b - b') (by rw [hom_sub, h1, sub_self])
  obtain ⟨t, ⟨k, rfl⟩, e2⟩ := (isLoc_props (good_i p) hM).2 (b - b') (by rw [hom_sub, h2, sub_self])
  exact sub_eq_zero.1 (bez_zero (cop_pow hs k) e1 e2)

theorem frac_ex (hp : IsPrime p) (hN : IsLoc (P_p p) B N ιN) (hM : IsLoc (P_i p) B M ιM) (hV : IsLoc P_q M V ιV)
    (glue : AbHom N V) (hg : AbHom.comp glue ιN = AbHom.comp ιV ιM)
    (x : N.carrier) (y : M.carrier) (hxy : glue.toFun x = ιV.toFun y) :
    ∃ b, ιN.toFun b = x ∧ ιM.toFun b = y := by
  have hgp : ∀ b, glue.toFun (ιN.toFun b) = ιV.toFun (ιM.toFun b) :=
    fun b => congrArg (fun f => AbHom.toFun f b) hg
  obtain ⟨s, hs, b₁, h1⟩ := (isLoc_props (good_p hp) hN).1 x
  obtain ⟨t, ⟨k, rfl⟩, b₂, h2⟩ := (isLoc_props (good_i p) hM).1 y
  have hc : ιV.toFun (ιM.toFun (p ^ k • b₁ - s • b₂)) = 0 := by
    rw [← hgp, hom_sub, hom_sub, hom_nsmul, hom_nsmul, hom_nsmul, hom_nsmul, ← h1, hgp, ← h2,
      hom_nsmul, hom_nsmul, hxy, smul_smul, smul_smul, mul_comm, sub_self]
  obtain ⟨d, hd, hd0⟩ := (isLoc_props good_q hV).2 _ hc
  rw [← hom_nsmul] at hd0
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (isLoc_props (good_i p) hM).2 _ hd0
  obtain ⟨e, n', hn', rfl⟩ := decomp hp d hd
  have hz : (n' * p ^ (j + e)) • (p ^ k • b₁ - s • b₂) = 0 := by
    rw [← hj, smul_smul]; congr 1; ring
  have hS : P_p p (s * n') := (good_p hp).mul _ _ hs hn'
  obtain ⟨b, hb1, hb2⟩ := bez_mk (S := s * n') (T := p ^ (k + (j + e))) (cop_pow hS _)
    (c₁ := n' • b₁) (c₂ := p ^ (j + e) • b₂) (by
      rw [smul_sub, sub_eq_zero, smul_smul, smul_smul] at hz
      rw [smul_smul, smul_smul]
      calc (p ^ (k + (j + e)) * n') • b₁ = (n' * p ^ (j + e) * p ^ k) • b₁ := by congr 1; ring
        _ = (n' * p ^ (j + e) * s) • b₂ := hz
        _ = (s * n' * p ^ (j + e)) • b₂ := by congr 1; ring)
  refine ⟨b, ?_, ?_⟩
  · apply (hN.1 _ hS).1
    simp only
    rw [← hom_nsmul, hb1, hom_nsmul, ← h1, smul_smul, mul_comm]
  · apply (hM.1 _ ⟨k + (j + e), rfl⟩).1
    simp only
    rw [← hom_nsmul, hb2, hom_nsmul, ← h2, smul_smul, ← pow_add, add_comm]

end frac

theorem commaHom_ext {p : ℕ} {F : RatFunctor p} {X Y : CommaObj p F} {f g : CommaHom p F X Y}
    (h1 : f.locMap = g.locMap) (h2 : f.invMap = g.invMap) : f = g := by
  cases f; cases g; simp only at h1 h2; subst h1; subst h2; rfl

section phi
variable {p : ℕ} (F : RatFunctor p) (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p)

def QasP (V : QMod) : ZModP p := V.toZModP p

noncomputable def QasI (hp : IsPrime p) (V : QMod) : ZInvP p := mkZInvP p V.toAbGrp (div_QMod_i hp V)

def glueΦ (A : AbGrp) : AbHom (Lp.obj A).toAbGrp (F.obj (Li.obj A)).toAbGrp :=
  Lp.extend A (QasP (F.obj (Li.obj A))) (AbHom.comp (F.unit (Li.obj A)) (Li.unit A))

def Φ (A : AbGrp) : CommaObj p F := ⟨Lp.obj A, Li.obj A, glueΦ F Lp Li A⟩

theorem glueΦ_comp (A : AbGrp) :
    AbHom.comp (glueΦ F Lp Li A) (Lp.unit A) = AbHom.comp (F.unit (Li.obj A)) (Li.unit A) :=
  Lp.extend_unit _ _ _

theorem glueΦ_apply (A : AbGrp) (a : A.carrier) :
    (glueΦ F Lp Li A).toFun ((Lp.unit A).toFun a) = (F.unit (Li.obj A)).toFun ((Li.unit A).toFun a) :=
  congrArg (fun f => AbHom.toFun f a) (glueΦ_comp F Lp Li A)

theorem Φ_fiber (hp : IsPrime p) (A : AbGrp) : IsFiberProd p F (Φ F Lp Li A) A (Lp.unit A) (Li.unit A) := by
  refine ⟨glueΦ_comp F Lp Li A, fun T g₁ g₂ hg => ?_⟩
  have hpt : ∀ t, ∃ b, (Lp.unit A).toFun b = g₁.toFun t ∧ (Li.unit A).toFun b = g₂.toFun t :=
    fun t => frac_ex hp (Lp_isLoc Lp A) (Li_isLoc Li A) (F_isLoc F _) (glueΦ F Lp Li A)
      (glueΦ_comp F Lp Li A) _ _ (congrArg (fun f => AbHom.toFun f t) hg)
  let u : AbHom T A := {
    toFun := fun t => Classical.choose (hpt t)
    map_add := fun x y => by
      apply frac_uniq hp (Lp_isLoc Lp A) (Li_isLoc Li A)
      · rw [(Lp.unit A).map_add, (Classical.choose_spec (hpt x)).1, (Classical.choose_spec (hpt y)).1,
          (Classical.choose_spec (hpt _)).1, g₁.map_add]; rfl
      · rw [(Li.unit A).map_add, (Classical.choose_spec (hpt x)).2, (Classical.choose_spec (hpt y)).2,
          (Classical.choose_spec (hpt _)).2, g₂.map_add]; rfl }
  refine ⟨u, ⟨AbHom.ext' fun t => (Classical.choose_spec (hpt t)).1,
    AbHom.ext' fun t => (Classical.choose_spec (hpt t)).2⟩, ?_⟩
  rintro v ⟨h1, h2⟩
  apply AbHom.ext'
  intro t
  apply frac_uniq hp (Lp_isLoc Lp A) (Li_isLoc Li A)
  · rw [(Classical.choose_spec (hpt t)).1, ← h1]; rfl
  · rw [(Classical.choose_spec (hpt t)).2, ← h2]; rfl


theorem Lp_mu {A B : AbGrp} (g : AbHom A B) (a : A.carrier) :
    (Lp.map g).toFun ((Lp.unit A).toFun a) = (Lp.unit B).toFun (g.toFun a) :=
  congrArg (fun f => AbHom.toFun f a) (Lp.map_unit g)

theorem Li_mu {A B : AbGrp} (g : AbHom A B) (a : A.carrier) :
    (Li.map g).toFun ((Li.unit A).toFun a) = (Li.unit B).toFun (g.toFun a) :=
  congrArg (fun f => AbHom.toFun f a) (Li.map_unit g)

theorem F_mu {M₁ M₂ : ZInvP p} (g : AbHom M₁.toAbGrp M₂.toAbGrp) (a : M₁.toAbGrp.carrier) :
    (F.map g).toFun ((F.unit M₁).toFun a) = (F.unit M₂).toFun (g.toFun a) :=
  congrArg (fun f => AbHom.toFun f a) (F.map_unit g)

theorem divq_p {T : AbGrp} (h : Div P_q T) : Div (P_p p) T := fun s hs => h s hs.1
theorem divq_i (hp : IsPrime p) {T : AbGrp} (h : Div P_q T) : Div (P_i p) T := by
  rintro s ⟨k, rfl⟩; exact h _ (Nat.one_le_pow _ _ (by have := hp.1; omega))

theorem Φ_isLoc (hp : IsPrime p) (A : AbGrp) :
    IsLoc P_q (Lp.obj A).toAbGrp (F.obj (Li.obj A)).toAbGrp (glueΦ F Lp Li A) := by
  refine ⟨div_QMod _, fun T hT g => ?_⟩
  let g' := lext (Li_isLoc Li A) (divq_i hp hT) (AbHom.comp g (Lp.unit A))
  let h := lext (F_isLoc F (Li.obj A)) hT g'
  refine ⟨h, ?_, ?_⟩
  · apply lext_eq (Lp_isLoc Lp A) (divq_p hT)
    apply AbHom.ext'; intro a
    show h.toFun ((glueΦ F Lp Li A).toFun ((Lp.unit A).toFun a)) = g.toFun ((Lp.unit A).toFun a)
    rw [glueΦ_apply, lext_apply, lext_apply]; rfl
  · intro h' hh'
    apply lext_eq (F_isLoc F (Li.obj A)) hT
    apply lext_eq (Li_isLoc Li A) (divq_i hp hT)
    apply AbHom.ext'; intro a
    show h'.toFun ((F.unit (Li.obj A)).toFun ((Li.unit A).toFun a)) =
      h.toFun ((F.unit (Li.obj A)).toFun ((Li.unit A).toFun a))
    rw [lext_apply, lext_apply, ← glueΦ_apply, ← hh']; rfl

theorem isLocQ_of {N V : AbGrp} {W : QMod} (hW : W.toAbGrp = V) {η : AbHom N W.toAbGrp}
    (h : IsLoc P_q N W.toAbGrp η) : IsLocQ N W η :=
  fun V' g => h.2 V'.toAbGrp (div_QMod V') g

theorem isLoc_ofQ {N : AbGrp} {W : QMod} {η : AbHom N W.toAbGrp}
    (h : IsLocQ N W η) : IsLoc P_q N W.toAbGrp η :=
  ⟨div_QMod W, fun T hT g => h (mkQMod T hT) g⟩

theorem Φ_univ (hp : IsPrime p) (A : AbGrp) : IsUniversalObj p F (Φ F Lp Li A) :=
  fun V' g => (Φ_isLoc F Lp Li hp A).2 V'.toAbGrp (div_QMod V') g

noncomputable def Φ_hom {A B : AbGrp} (hp : IsPrime p) (φ : AbHom A B) :
    CommaHom p F (Φ F Lp Li A) (Φ F Lp Li B) where
  locMap := Lp.map φ
  invMap := Li.map φ
  comm := by
    apply lext_eq (Lp_isLoc Lp A) (div_QMod_p _)
    apply AbHom.ext'; intro a
    show (glueΦ F Lp Li B).toFun ((Lp.map φ).toFun ((Lp.unit A).toFun a)) =
      (F.map (Li.map φ)).toFun ((glueΦ F Lp Li A).toFun ((Lp.unit A).toFun a))
    rw [Lp_mu, glueΦ_apply, glueΦ_apply, F_mu, Li_mu]

theorem Φ_ff (hp : IsPrime p) (A B : AbGrp) :
    Nonempty (AbHom A B ≃ CommaHom p F (Φ F Lp Li A) (Φ F Lp Li B)) := by
  have hfib := Φ_fiber F Lp Li hp B
  have key : ∀ f : CommaHom p F (Φ F Lp Li A) (Φ F Lp Li B),
      AbHom.comp (glueΦ F Lp Li B) (AbHom.comp f.locMap (Lp.unit A)) =
        AbHom.comp (F.unit (Li.obj B)) (AbHom.comp f.invMap (Li.unit A)) := by
    intro f
    apply AbHom.ext'; intro a
    have := congrArg (fun g => AbHom.toFun g ((Lp.unit A).toFun a)) f.comm
    simp only [comp_apply] at this ⊢
    erw [this]
    show (F.map f.invMap).toFun ((glueΦ F Lp Li A).toFun ((Lp.unit A).toFun a)) = _
    rw [glueΦ_apply]; exact F_mu F f.invMap _
  let inv : CommaHom p F (Φ F Lp Li A) (Φ F Lp Li B) → AbHom A B :=
    fun f => Classical.choose (hfib.2 A _ _ (key f))
  have inv_spec : ∀ f, AbHom.comp (Lp.unit B) (inv f) = AbHom.comp f.locMap (Lp.unit A) ∧
      AbHom.comp (Li.unit B) (inv f) = AbHom.comp f.invMap (Li.unit A) :=
    fun f => (Classical.choose_spec (hfib.2 A _ _ (key f))).1
  refine ⟨⟨Φ_hom F Lp Li hp, inv, ?_, ?_⟩⟩
  · intro φ
    have := (Classical.choose_spec (hfib.2 A _ _ (key (Φ_hom F Lp Li hp φ)))).2 φ
      ⟨(Lp.map_unit φ).symm, (Li.map_unit φ).symm⟩
    exact this.symm
  · intro f
    apply commaHom_ext
    · apply lext_eq (Lp_isLoc Lp A) (div_ZModP _)
      show AbHom.comp (Lp.map (inv f)) (Lp.unit A) = _
      rw [Lp.map_unit]; exact (inv_spec f).1
    · apply lext_eq (Li_isLoc Li A) (div_ZInvP _)
      show AbHom.comp (Li.map (inv f)) (Li.unit A) = _
      rw [Li.map_unit]; exact (inv_spec f).2

end phi

theorem part3 {p : ℕ} (F : RatFunctor p) (X : CommaObj p F) (V : QMod)
    (η : AbHom X.locMod.toAbGrp V.toAbGrp) (hη : IsLocQ X.locMod.toAbGrp V η) :
    IsUniversalObj p F X ↔ ∃ h : AbHom V.toAbGrp (F.obj X.invMod).toAbGrp,
      AbHom.comp h η = X.glue ∧ IsAbIso h := by
  constructor
  · intro hu
    obtain ⟨φ, hφ, ψ, -, h1, h2⟩ := isLoc_iso (isLoc_ofQ hη) (isLoc_ofQ hu)
    exact ⟨φ, hφ, ψ, h1, h2⟩
  · rintro ⟨h, hh, ψ, h1, h2⟩ V' g
    obtain ⟨e, he, heu⟩ := hη V' g
    refine ⟨AbHom.comp e ψ, ?_, ?_⟩
    · show AbHom.comp (AbHom.comp e ψ) X.glue = g
      rw [← hh]; apply AbHom.ext'; intro x
      have := congrArg (fun f => AbHom.toFun f (η.toFun x)) h1
      simp only [comp_apply, id_apply] at this ⊢; rw [this]
      exact congrArg (fun f => AbHom.toFun f x) he
    · intro k hk
      have : AbHom.comp k h = e := heu _ (by
        show AbHom.comp (AbHom.comp k h) η = g
        rw [comp_assoc, hh]; exact hk)
      rw [← this, comp_assoc, h2]; rfl


theorem commaIso_of {p : ℕ} {F : RatFunctor p} {X Y : CommaObj p F} (ε : CommaHom p F X Y)
    (ψ₁ : AbHom Y.locMod.toAbGrp X.locMod.toAbGrp) (ψ₂ : AbHom Y.invMod.toAbGrp X.invMod.toAbGrp)
    (a1 : AbHom.comp ψ₁ ε.locMap = AbHom.id _) (a2 : AbHom.comp ε.locMap ψ₁ = AbHom.id _)
    (b1 : AbHom.comp ψ₂ ε.invMap = AbHom.id _) (b2 : AbHom.comp ε.invMap ψ₂ = AbHom.id _) :
    IsCommaIso ε := by
  have comm' : AbHom.comp X.glue ψ₁ = AbHom.comp (F.map ψ₂) Y.glue := by
    have e1 : F.map (AbHom.comp ψ₂ ε.invMap) = AbHom.id _ := by rw [b1, F.map_id]
    rw [F.map_comp] at e1
    apply AbHom.ext'; intro y
    have h1 := congrArg (fun f => AbHom.toFun f (X.glue.toFun (ψ₁.toFun y))) e1
    have h2 := congrArg (fun f => AbHom.toFun f (ψ₁.toFun y)) ε.comm
    have h3 := congrArg (fun f => AbHom.toFun f y) a2
    simp only [comp_apply, id_apply] at h1 h2 h3 ⊢
    rw [← h1, ← h2, h3]
  refine ⟨⟨ψ₁, ψ₂, comm'⟩, commaHom_ext a1 b1, commaHom_ext a2 b2⟩

section esurj
variable {p : ℕ} (F : RatFunctor p) (X : CommaObj p F)

def fpSub : AddSubgroup (X.locMod.toAbGrp.carrier × X.invMod.toAbGrp.carrier) :=
  AddMonoidHom.ker ((toAM X.glue).comp (AddMonoidHom.fst _ _) -
    (toAM (F.unit X.invMod)).comp (AddMonoidHom.snd _ _))

theorem mem_fpSub (x : X.locMod.toAbGrp.carrier × X.invMod.toAbGrp.carrier) :
    x ∈ fpSub F X ↔ X.glue.toFun x.1 = (F.unit X.invMod).toFun x.2 := by
  simp [fpSub, sub_eq_zero]

abbrev fpA : AbGrp := ofACG (fpSub F X)

def fpπ₁ : AbHom (fpA F X) X.locMod.toAbGrp := ⟨fun x => x.1.1, fun _ _ => rfl⟩
def fpπ₂ : AbHom (fpA F X) X.invMod.toAbGrp := ⟨fun x => x.1.2, fun _ _ => rfl⟩

def fpMk (n : X.locMod.toAbGrp.carrier) (m : X.invMod.toAbGrp.carrier)
    (h : X.glue.toFun n = (F.unit X.invMod).toFun m) : (fpA F X).carrier :=
  ⟨(n, m), (mem_fpSub F X _).2 h⟩

theorem fp_nsmul (s : ℕ) (a : (fpA F X).carrier) :
    (s • a).1 = (s • a.1.1, s • a.1.2) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [succ_nsmul]
    show (s • a).1 + a.1 = _
    rw [ih]
    ext <;> simp [succ_nsmul]

theorem fp_ext (a b : (fpA F X).carrier) (h1 : a.1.1 = b.1.1) (h2 : a.1.2 = b.1.2) : a = b :=
  Subtype.ext (Prod.ext h1 h2)

theorem fp_zero : ((0 : (fpA F X).carrier)).1 = (0, 0) := rfl

theorem fp_fiber : IsFiberProd p F X (fpA F X) (fpπ₁ F X) (fpπ₂ F X) := by
  refine ⟨AbHom.ext' fun a => (mem_fpSub F X _).1 a.2, fun T g₁ g₂ hg => ?_⟩
  have hm : ∀ t, X.glue.toFun (g₁.toFun t) = (F.unit X.invMod).toFun (g₂.toFun t) :=
    fun t => congrArg (fun f => AbHom.toFun f t) hg
  refine ⟨⟨fun t => fpMk F X _ _ (hm t), fun x y => fp_ext F X _ _ (g₁.map_add x y) (g₂.map_add x y)⟩,
    ⟨rfl, rfl⟩, ?_⟩
  rintro v ⟨h1, h2⟩
  apply AbHom.ext'; intro t
  apply fp_ext
  · exact (congrArg (fun f => AbHom.toFun f t) h1 : _)
  · exact (congrArg (fun f => AbHom.toFun f t) h2 : _)

theorem fp_loc₁ (hp : IsPrime p) : IsLoc (P_p p) (fpA F X) X.locMod.toAbGrp (fpπ₁ F X) := by
  apply crit (good_p hp) _ (div_ZModP _)
  have hFp := isLoc_props good_q (F_isLoc F X.invMod)
  have hM := div_ZInvP X.invMod
  have hV := div_QMod (F.obj X.invMod)
  constructor
  · intro n
    obtain ⟨d, hd, m, hm⟩ := hFp.1 (X.glue.toFun n)
    obtain ⟨e, n', hn', rfl⟩ := decomp hp d hd
    have hI := hM _ ⟨e, rfl⟩
    have hI' := hV _ (Nat.one_le_pow _ _ (by have := hp.1; omega) : P_q (p ^ e))
    have key : X.glue.toFun (n' • n) = (F.unit X.invMod).toFun (dv hI m) := by
      apply hI'.1
      show p ^ e • X.glue.toFun (n' • n) = p ^ e • (F.unit X.invMod).toFun (dv hI m)
      rw [← hom_nsmul, hom_nsmul, hom_nsmul, smul_smul, hm, ← hom_nsmul, smul_dv]
    exact ⟨n', hn', fpMk F X _ _ key, rfl⟩
  · intro a ha
    have hm := (mem_fpSub F X _).1 a.2
    change a.1.1 = 0 at ha
    rw [ha, hom_zero] at hm
    obtain ⟨d, hd, hd0⟩ := hFp.2 _ hm.symm
    obtain ⟨e, n', hn', rfl⟩ := decomp hp d hd
    refine ⟨n', hn', fp_ext F X _ _ ?_ ?_⟩
    · rw [fp_nsmul]; show n' • a.1.1 = 0; rw [ha, smul_zero]
    · rw [fp_nsmul]; show n' • a.1.2 = 0
      apply (hM _ ⟨e, rfl⟩).1
      show p ^ e • n' • a.1.2 = p ^ e • 0
      rw [smul_smul, hd0, smul_zero]

theorem fp_loc₂ (hp : IsPrime p) (hu : IsUniversalObj p F X) : IsLoc (P_i p) (fpA F X) X.invMod.toAbGrp (fpπ₂ F X) := by
  apply crit (good_i p) _ (div_ZInvP _)
  have hG := isLoc_props good_q (isLoc_ofQ hu)
  have hN := div_ZModP X.locMod
  have hV := div_QMod (F.obj X.invMod)
  constructor
  · intro m
    obtain ⟨d, hd, n, hn⟩ := hG.1 ((F.unit X.invMod).toFun m)
    obtain ⟨e, n', hn', rfl⟩ := decomp hp d hd
    have hI := hN _ hn'
    have hI' := hV _ hn'.1
    have key : X.glue.toFun (dv hI n) = (F.unit X.invMod).toFun (p ^ e • m) := by
      apply hI'.1
      show n' • X.glue.toFun (dv hI n) = n' • (F.unit X.invMod).toFun (p ^ e • m)
      rw [← hom_nsmul, smul_dv, ← hn, hom_nsmul, smul_smul, mul_comm n']
    exact ⟨p ^ e, ⟨e, rfl⟩, fpMk F X _ _ key, rfl⟩
  · intro a ha
    have hm := (mem_fpSub F X _).1 a.2
    change a.1.2 = 0 at ha
    rw [ha, hom_zero] at hm
    obtain ⟨d, hd, hd0⟩ := hG.2 _ hm
    obtain ⟨e, n', hn', rfl⟩ := decomp hp d hd
    refine ⟨p ^ e, ⟨e, rfl⟩, fp_ext F X _ _ ?_ ?_⟩
    · rw [fp_nsmul]; show p ^ e • a.1.1 = 0
      apply (hN _ hn').1
      show n' • p ^ e • a.1.1 = n' • 0
      rw [smul_smul, mul_comm n', hd0, smul_zero]
    · rw [fp_nsmul]; show p ^ e • a.1.2 = 0; rw [ha, smul_zero]

theorem esurj (hp : IsPrime p) (hu : IsUniversalObj p F X) (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p) :
    ∃ (A : AbGrp) (π₁ : AbHom A X.locMod.toAbGrp) (π₂ : AbHom A X.invMod.toAbGrp),
      IsFiberProd p F X A π₁ π₂ ∧ ∃ ε : CommaHom p F (Φ F Lp Li A) X, IsCommaIso ε := by
  refine ⟨fpA F X, fpπ₁ F X, fpπ₂ F X, fp_fiber F X, ?_⟩
  obtain ⟨φ₁, hφ₁, ψ₁, -, a1, a2⟩ := isLoc_iso (Lp_isLoc Lp (fpA F X)) (fp_loc₁ F X hp)
  obtain ⟨φ₂, hφ₂, ψ₂, -, b1, b2⟩ := isLoc_iso (Li_isLoc Li (fpA F X)) (fp_loc₂ F X hp hu)
  have comm : AbHom.comp X.glue φ₁ = AbHom.comp (F.map φ₂) (Φ F Lp Li (fpA F X)).glue := by
    apply lext_eq (Lp_isLoc Lp _) (div_QMod_p _)
    apply AbHom.ext'; intro a
    show X.glue.toFun (φ₁.toFun ((Lp.unit _).toFun a)) =
      (F.map φ₂).toFun ((glueΦ F Lp Li _).toFun ((Lp.unit _).toFun a))
    rw [glueΦ_apply, F_mu]
    have e1 := congrArg (fun f => AbHom.toFun f a) hφ₁
    have e2 := congrArg (fun f => AbHom.toFun f a) hφ₂
    simp only [comp_apply] at e1 e2
    rw [e1, e2]
    show X.glue.toFun a.1.1 = (F.unit X.invMod).toFun a.1.2
    exact (mem_fpSub F X _).1 a.2
  exact ⟨⟨φ₁, φ₂, comm⟩, commaIso_of _ ψ₁ ψ₂ a1 a2 b1 b2⟩

end esurj


theorem ratQ_div : Div P_q (ofACG ℚ) := by
  intro s hs
  rw [inv_ofACG_iff]
  have hs0 : (s : ℚ) ≠ 0 := by unfold P_q at hs; exact_mod_cast (show s ≠ 0 by omega)
  constructor
  · intro x y e
    simp only [nsmul_eq_mul] at e
    exact mul_left_cancel₀ hs0 e
  · intro y
    exact ⟨y / s, by simp only [nsmul_eq_mul]; field_simp⟩

noncomputable def ratQ : QMod := mkQMod (ofACG ℚ) ratQ_div

def toZ (n : intAbGrp.carrier) : ℤ := n

def ζ : AbHom intAbGrp ratQ.toAbGrp where
  toFun n := (show ℚ from ((toZ n : ℤ) : ℚ))
  map_add x y := by
    show ((toZ (intAbGrp.add x y) : ℤ) : ℚ) = ((toZ x : ℤ) : ℚ) + ((toZ y : ℤ) : ℚ)
    exact Int.cast_add (toZ x) (toZ y)

def zOne : intAbGrp.carrier := (1 : ℤ)
def qOne : ratQ.toAbGrp.carrier := (1 : ℚ)

theorem qOne_ne : qOne ≠ 0 := by
  show (1 : ℚ) ≠ 0; norm_num

theorem ζ_one : ζ.toFun zOne = qOne := by
  show (((1 : ℤ) : ℚ)) = 1; simp

section five
variable {p : ℕ} (hp : IsPrime p) (F : RatFunctor p) (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p)

theorem F_zero_triv (x : (F.obj (zeroZInvP p)).toAbGrp.carrier) : x = 0 := by
  have : AbHom.id (F.obj (zeroZInvP p)).toAbGrp = AbHom.zero _ _ := by
    apply lext_eq (F_isLoc F (zeroZInvP p)) (div_QMod _)
    apply AbHom.ext'; intro y
    show (F.unit _).toFun y = 0
    have : y = (zeroZInvP p).toAbGrp.zero := rfl
    rw [this, hom_zero']; rfl
  exact congrArg (fun f => AbHom.toFun f x) this

theorem unit_ne (hp : IsPrime p) :
    (F.unit (Li.obj intAbGrp)).toFun ((Li.unit intAbGrp).toFun zOne) ≠ 0 := by
  intro h
  let g1 := lext (Li_isLoc Li intAbGrp) (divq_i hp (div_QMod ratQ)) ζ
  let g2 := lext (F_isLoc F (Li.obj intAbGrp)) (div_QMod ratQ) g1
  have e : g2.toFun ((F.unit (Li.obj intAbGrp)).toFun ((Li.unit intAbGrp).toFun zOne)) = qOne := by
    rw [lext_apply]; erw [lext_apply]; exact ζ_one
  rw [h, hom_zero] at e
  exact qOne_ne e.symm

theorem lpunit_ne (hp : IsPrime p) : ∀ (g : AbHom (Lp.obj intAbGrp).toAbGrp ratQ.toAbGrp),
    AbHom.comp g (Lp.unit intAbGrp) = ζ → (Lp.unit intAbGrp).toFun zOne ≠ 0 := by
  intro g hg h
  have := congrArg (fun f => AbHom.toFun f zOne) hg
  change g.toFun ((Lp.unit intAbGrp).toFun zOne) = ζ.toFun zOne at this
  rw [h, hom_zero, ζ_one] at this
  exact qOne_ne this.symm

theorem part5_ab (hp : IsPrime p) :
    ¬ IsUniversalObj p F (jShriek p F (Li.obj intAbGrp)) ∧
    ¬ IsUniversalObj p F (iPush p F (Lp.obj intAbGrp)) := by
  constructor
  · intro hu
    obtain ⟨_, _, huniq⟩ := hu (F.obj (Li.obj intAbGrp)) (AbHom.zero _ _)
    have e1 := huniq (AbHom.id _) (AbHom.ext' fun x => by
      show (AbHom.zero _ _).toFun x = 0; rfl)
    have e2 := huniq (AbHom.zero _ _) (AbHom.ext' fun x => rfl)
    apply unit_ne F Li hp
    have := congrArg (fun f => AbHom.toFun f
      ((F.unit (Li.obj intAbGrp)).toFun ((Li.unit intAbGrp).toFun zOne))) (e1.trans e2.symm)
    exact this
  · intro hu
    let g := lext (Lp_isLoc Lp intAbGrp) (div_QMod_p ratQ) ζ
    obtain ⟨h, hh, -⟩ := hu ratQ g
    have := congrArg (fun f => AbHom.toFun f ((Lp.unit intAbGrp).toFun zOne)) hh
    change h.toFun ((iPush p F (Lp.obj intAbGrp)).glue.toFun ((Lp.unit intAbGrp).toFun zOne)) =
      g.toFun ((Lp.unit intAbGrp).toFun zOne) at this
    rw [lext_apply, ζ_one] at this
    have e : (iPush p F (Lp.obj intAbGrp)).glue.toFun ((Lp.unit intAbGrp).toFun zOne) = 0 :=
      F_zero_triv F _
    rw [e, hom_zero] at this
    exact qOne_ne this.symm

theorem part5_cd :
    (∀ h : CommaHom p F (jShriek p F (Li.obj intAbGrp)) (iPush p F (Lp.obj intAbGrp)),
      (∀ x, h.locMap.toFun x = (Lp.obj intAbGrp).zero) ∧ (∀ m, h.invMap.toFun m = PUnit.unit)) ∧
    (∀ h : CommaHom p F (iPush p F (Lp.obj intAbGrp)) (jShriek p F (Li.obj intAbGrp)),
      (∀ x, h.locMap.toFun x = PUnit.unit) ∧ (∀ m, h.invMap.toFun m = (Li.obj intAbGrp).zero)) := by
  refine ⟨fun h => ⟨fun x => ?_, fun _ => rfl⟩, fun h => ⟨fun _ => rfl, fun m => ?_⟩⟩
  · have : x = (zeroZModP p).toAbGrp.zero := rfl
    rw [this]; exact hom_zero' h.locMap
  · have : m = (zeroZInvP p).toAbGrp.zero := rfl
    rw [this]; exact hom_zero' h.invMap


theorem part5_e (hp : IsPrime p) :
    ∃ (X : CommaObj p F) (i : CommaHom p F (jShriek p F (Li.obj intAbGrp)) X)
      (q : CommaHom p F X (iPush p F (Lp.obj intAbGrp))),
      IsUniversalObj p F X ∧ IsCommaSES i q ∧
      ¬ ∃ s : CommaHom p F (iPush p F (Lp.obj intAbGrp)) X,
          CommaHom.comp q s = CommaHom.id p F (iPush p F (Lp.obj intAbGrp)) := by
  let X := Φ F Lp Li intAbGrp
  let i : CommaHom p F (jShriek p F (Li.obj intAbGrp)) X :=
    ⟨AbHom.zero _ _, AbHom.id _, AbHom.ext' fun x => by
      show X.glue.toFun 0 = (F.map (AbHom.id _)).toFun 0
      rw [hom_zero, hom_zero]⟩
  let q : CommaHom p F X (iPush p F (Lp.obj intAbGrp)) :=
    ⟨AbHom.id _, AbHom.zero _ _, AbHom.ext' fun x => F_zero_triv F _ |>.trans (F_zero_triv F _).symm⟩
  refine ⟨X, i, q, Φ_univ F Lp Li hp intAbGrp, ⟨⟨fun x => rfl, fun m => rfl, ?_⟩,
    ⟨fun x => rfl, fun m => rfl, ?_⟩⟩, ?_⟩
  · intro T t ht _
    have ht' : ∀ x, t.locMap.toFun x = 0 := ht
    refine ⟨⟨AbHom.zero _ _, t.invMap, AbHom.ext' fun y => ?_⟩, ?_, ?_⟩
    · have := congrArg (fun f => AbHom.toFun f y) t.comm
      change X.glue.toFun (t.locMap.toFun y) = (F.map t.invMap).toFun (T.glue.toFun y) at this
      rw [ht', hom_zero] at this
      change (0 : (F.obj (Li.obj intAbGrp)).toAbGrp.carrier) = _
      exact this
    · exact commaHom_ext (AbHom.ext' fun x => (ht' x).symm) rfl
    · intro u hu
      have h2 : (CommaHom.comp i u).invMap = t.invMap := congrArg CommaHom.invMap hu
      exact commaHom_ext (f := u) (AbHom.ext' fun x => rfl) h2
  · intro T t _ ht
    have ht' : t.invMap = AbHom.zero _ _ := AbHom.ext' ht
    refine ⟨⟨t.locMap, AbHom.zero _ _, AbHom.ext' fun y => ?_⟩, ?_, ?_⟩
    · have := congrArg (fun f => AbHom.toFun f y) t.comm
      change T.glue.toFun (t.locMap.toFun y) = (F.map t.invMap).toFun (X.glue.toFun y) at this
      rw [ht', F_map_zero] at this
      change T.glue.toFun (t.locMap.toFun y) = (F.map (AbHom.zero _ _)).toFun 0
      rw [this, F_map_zero, hom_zero]; rfl
    · exact commaHom_ext rfl (AbHom.ext' fun m => (ht m).symm)
    · intro u hu
      have h2 : (CommaHom.comp u q).locMap = t.locMap := congrArg CommaHom.locMap hu
      exact commaHom_ext (f := u) h2 (AbHom.ext' fun x =>
        (congrArg u.invMap.toFun (rfl : x = (iPush p F (Lp.obj intAbGrp)).invMod.toAbGrp.zero)).trans
          (hom_zero' u.invMap))
  · rintro ⟨s, hs⟩
    have h1 : s.locMap = AbHom.id _ := congrArg CommaHom.locMap hs
    have := congrArg (fun f => AbHom.toFun f ((Lp.unit intAbGrp).toFun zOne)) s.comm
    change X.glue.toFun (s.locMap.toFun ((Lp.unit intAbGrp).toFun zOne)) =
      (F.map s.invMap).toFun ((AbHom.zero _ _).toFun _) at this
    rw [h1] at this
    change (glueΦ F Lp Li intAbGrp).toFun ((Lp.unit intAbGrp).toFun zOne) =
      (F.map s.invMap).toFun 0 at this
    rw [hom_zero, glueΦ_apply] at this
    exact unit_ne F Li hp this

end five


theorem zsmul_ofACG (G : Type) [AddCommGroup G] (k : ℤ) (x : G) : zsmul (ofACG G) k x = k • x := by
  cases k with
  | ofNat n => show nsmul (ofACG G) n x = _; rw [nsmul_ofACG, Int.ofNat_eq_natCast, natCast_zsmul]
  | negSucc n =>
    show -(nsmul (ofACG G) (n + 1) x) = _
    rw [nsmul_ofACG, negSucc_zsmul]; norm_cast

theorem int_smul (a : ℤ) (b : intAbGrp.carrier) : toZ (a • b) = a * toZ b := by
  have hn : ∀ n : ℕ, toZ (nsmul intAbGrp n b) = n * toZ b := by
    intro n
    induction n with
    | zero => show (0 : ℤ) = ((0 : ℕ) : ℤ) * toZ b; simp
    | succ n ih =>
      show toZ (Int.add (nsmul intAbGrp n b) b) = _
      have : toZ (Int.add (nsmul intAbGrp n b) b) = toZ (nsmul intAbGrp n b) + toZ b := rfl
      rw [this, ih]; push_cast; ring
  cases a with
  | ofNat n => exact hn n
  | negSucc n =>
    show toZ (Int.neg (nsmul intAbGrp (n + 1) b)) = _
    have : toZ (Int.neg (nsmul intAbGrp (n + 1) b)) = -toZ (nsmul intAbGrp (n + 1) b) := rfl
    rw [this, hn, Int.negSucc_eq]; push_cast; ring

def zsm (A : AbGrp) (k : ℤ) : AbHom A A := ⟨fun x => k • x, fun x y => smul_add k x y⟩

section center
variable {p : ℕ} (F : RatFunctor p)

theorem F_map_zsm (M : ZInvP p) (k : ℤ) : F.map (zsm M.toAbGrp k) = zsm (F.obj M).toAbGrp k :=
  F_map_eq F _ _ (AbHom.ext' fun x => (hom_zsmul (F.unit M) k x).symm)

def zc (X : CommaObj p F) (k : ℤ) : CommaHom p F X X :=
  ⟨zsm _ k, zsm _ k, AbHom.ext' fun x => by
    show X.glue.toFun (k • x) = (F.map (zsm _ k)).toFun (X.glue.toFun x)
    rw [F_map_zsm]; exact hom_zsmul _ k x⟩

def zη (k : ℤ) : NatEndId p F :=
  ⟨fun X => zc F X k, fun h => commaHom_ext (AbHom.ext' fun x => (hom_zsmul _ k x).symm)
    (AbHom.ext' fun x => (hom_zsmul _ k x).symm)⟩

def jin (X : CommaObj p F) : CommaHom p F (jShriek p F X.invMod) X :=
  ⟨AbHom.zero _ _, AbHom.id _, AbHom.ext' fun x => by
    show X.glue.toFun 0 = (F.map (AbHom.id _)).toFun 0
    rw [hom_zero, hom_zero]⟩

def iout (X : CommaObj p F) : CommaHom p F X (iPush p F X.locMod) :=
  ⟨AbHom.id _, AbHom.zero _ _, AbHom.ext' fun x => (F_zero_triv F _).trans (F_zero_triv F _).symm⟩

def ζg (A : AbGrp) (m : A.carrier) : AbHom intAbGrp A :=
  ⟨fun n => toZ n • m, fun x y => add_smul (toZ x) (toZ y) m⟩

theorem ζg_one (A : AbGrp) (m : A.carrier) : (ζg A m).toFun zOne = m := one_smul ℤ m

theorem Φ_surj (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p) (hp : IsPrime p) (A B : AbGrp) (f : CommaHom p F (Φ F Lp Li A) (Φ F Lp Li B)) :
    ∃ φ : AbHom A B, Φ_hom F Lp Li hp φ = f := by
  have hfib := Φ_fiber F Lp Li hp B
  have key : AbHom.comp (glueΦ F Lp Li B) (AbHom.comp f.locMap (Lp.unit A)) =
        AbHom.comp (F.unit (Li.obj B)) (AbHom.comp f.invMap (Li.unit A)) := by
    apply AbHom.ext'; intro a
    have := congrArg (fun g => AbHom.toFun g ((Lp.unit A).toFun a)) f.comm
    simp only [comp_apply] at this ⊢
    erw [this]
    show (F.map f.invMap).toFun ((glueΦ F Lp Li A).toFun ((Lp.unit A).toFun a)) = _
    rw [glueΦ_apply]; exact F_mu F f.invMap _
  obtain ⟨u, ⟨h1, h2⟩, -⟩ := hfib.2 A _ _ key
  refine ⟨u, commaHom_ext ?_ ?_⟩
  · apply lext_eq (Lp_isLoc Lp A) (div_ZModP _)
    show AbHom.comp (Lp.map u) (Lp.unit A) = _
    rw [Lp.map_unit]; exact h1
  · apply lext_eq (Li_isLoc Li A) (div_ZInvP _)
    show AbHom.comp (Li.map u) (Li.unit A) = _
    rw [Li.map_unit]; exact h2

theorem center_ex (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p) (hp : IsPrime p) (η : NatEndId p F) :
    ∃ k : ℤ, ∀ X : CommaObj p F, (η.app X).locMap = zsm _ k ∧ (η.app X).invMap = zsm _ k := by
  let X₀ := Φ F Lp Li intAbGrp
  obtain ⟨φ, hφ⟩ := Φ_surj F Lp Li hp intAbGrp intAbGrp (η.app X₀)
  let k := toZ (φ.toFun zOne)
  have hφk : φ = zsm intAbGrp k := by
    apply AbHom.ext'; intro n
    have e1 : n = toZ n • zOne := by
      apply (show Function.Injective toZ from fun a b h => h)
      rw [int_smul]; show toZ n = toZ n * 1; ring
    rw [e1, hom_zsmul]
    show toZ (toZ n • φ.toFun zOne) = toZ (k • (toZ n • zOne))
    rw [int_smul, int_smul, int_smul]
    show toZ n * k = k * (toZ n * 1)
    ring
  have hX₀l : (η.app X₀).locMap = zsm _ k := by
    rw [← hφ, hφk]
    apply lext_eq (Lp_isLoc Lp intAbGrp) (div_ZModP _)
    show AbHom.comp (Lp.map (zsm intAbGrp k)) (Lp.unit intAbGrp) = _
    rw [Lp.map_unit]; exact AbHom.ext' fun x => hom_zsmul _ k x
  have hX₀i : (η.app X₀).invMap = zsm _ k := by
    rw [← hφ, hφk]
    apply lext_eq (Li_isLoc Li intAbGrp) (div_ZInvP _)
    show AbHom.comp (Li.map (zsm intAbGrp k)) (Li.unit intAbGrp) = _
    rw [Li.map_unit]; exact AbHom.ext' fun x => hom_zsmul _ k x
  -- j_! objects
  have hj : ∀ X : CommaObj p F, (η.app X).invMap = (η.app (jShriek p F X.invMod)).invMap := by
    intro X
    exact congrArg CommaHom.invMap (η.natural (jin F X))
  have hi : ∀ X : CommaObj p F, (η.app X).locMap = (η.app (iPush p F X.locMod)).locMap := by
    intro X
    exact (congrArg CommaHom.locMap (η.natural (iout F X))).symm
  have hjZ : (η.app (jShriek p F (Li.obj intAbGrp))).invMap = zsm _ k := by
    exact ((hj X₀).symm.trans hX₀i : _)
  refine ⟨k, fun X => ⟨?_, ?_⟩⟩
  · rw [hi X]
    apply AbHom.ext'; intro n
    let a : CommaHom p F X₀ (iPush p F X.locMod) :=
      ⟨Lp.extend intAbGrp X.locMod (ζg _ n), AbHom.zero _ _,
        AbHom.ext' fun x => (F_zero_triv F _).trans (F_zero_triv F _).symm⟩
    have nat := congrArg (fun f => AbHom.toFun (CommaHom.locMap f) ((Lp.unit intAbGrp).toFun zOne))
      (η.natural a)
    change (η.app (iPush p F X.locMod)).locMap.toFun (a.locMap.toFun ((Lp.unit intAbGrp).toFun zOne)) =
      a.locMap.toFun ((η.app X₀).locMap.toFun ((Lp.unit intAbGrp).toFun zOne)) at nat
    have e : a.locMap.toFun ((Lp.unit intAbGrp).toFun zOne) = n := by
      exact (congrArg (fun f => AbHom.toFun f zOne) (Lp.extend_unit intAbGrp X.locMod (ζg _ n))).trans
        (ζg_one _ n)
    rw [e, hX₀l] at nat
    rw [nat]
    exact (hom_zsmul a.locMap k ((Lp.unit intAbGrp).toFun zOne)).trans (congrArg (fun y => k • y) e)
  · rw [hj X]
    apply AbHom.ext'; intro m
    let b : CommaHom p F (jShriek p F (Li.obj intAbGrp)) (jShriek p F X.invMod) :=
      ⟨AbHom.zero _ _, Li.extend intAbGrp X.invMod (ζg _ m), AbHom.ext' fun x => by
        show (0 : (F.obj X.invMod).toAbGrp.carrier) = (F.map _).toFun 0
        rw [hom_zero]⟩
    have nat := congrArg (fun f => AbHom.toFun (CommaHom.invMap f) ((Li.unit intAbGrp).toFun zOne))
      (η.natural b)
    change (η.app (jShriek p F X.invMod)).invMap.toFun (b.invMap.toFun ((Li.unit intAbGrp).toFun zOne)) =
      b.invMap.toFun ((η.app (jShriek p F (Li.obj intAbGrp))).invMap.toFun
        ((Li.unit intAbGrp).toFun zOne)) at nat
    have e : b.invMap.toFun ((Li.unit intAbGrp).toFun zOne) = m := by
      exact (congrArg (fun f => AbHom.toFun f zOne) (Li.extend_unit intAbGrp X.invMod (ζg _ m))).trans
        (ζg_one _ m)
    rw [e, hjZ] at nat
    rw [nat]
    exact (hom_zsmul b.invMap k ((Li.unit intAbGrp).toFun zOne)).trans (congrArg (fun y => k • y) e)

theorem center_uniq (Lp : LocAtPFunctor p) (hp : IsPrime p) (k k' : ℤ)
    (h : (zsm (Lp.obj intAbGrp).toAbGrp k) = zsm (Lp.obj intAbGrp).toAbGrp k') : k = k' := by
  let g := lext (Lp_isLoc Lp intAbGrp) (div_QMod_p ratQ) ζ
  have e := congrArg (fun f => g.toFun (AbHom.toFun f ((Lp.unit intAbGrp).toFun zOne))) h
  change g.toFun (k • (Lp.unit intAbGrp).toFun zOne) = g.toFun (k' • (Lp.unit intAbGrp).toFun zOne) at e
  rw [hom_zsmul, hom_zsmul, lext_apply, ζ_one] at e
  have h1 : zsmul (ofACG ℚ) k (1 : ℚ) = zsmul (ofACG ℚ) k' (1 : ℚ) := e
  rw [zsmul_ofACG, zsmul_ofACG] at h1
  have h2 : (k : ℚ) = (k' : ℚ) := by
    have h3 : (k • (1 : ℚ)) = k' • (1 : ℚ) := h1
    rwa [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one] at h3
  exact_mod_cast h2

theorem center_part (hp : IsPrime p) :
    Nonempty (NatEndId p F ≃ Int) ∧
      ∀ (η : NatEndId p F), ∃! k : Int,
        ∀ (X : CommaObj p F),
          (∀ x, (η.app X).locMap.toFun x = zsmul X.locMod.toAbGrp k x) ∧
          (∀ m, (η.app X).invMap.toFun m = zsmul X.invMod.toAbGrp k m) := by
  let Lp := myLp p hp
  let Li := myLi p
  have uniq : ∀ η : NatEndId p F, ∀ k k' : ℤ,
      (∀ X : CommaObj p F, (η.app X).locMap = zsm _ k) →
      (∀ X : CommaObj p F, (η.app X).locMap = zsm _ k') → k = k' := by
    intro η k k' h1 h2
    apply center_uniq Lp hp
    have := (h1 (Φ F Lp Li intAbGrp)).symm.trans (h2 (Φ F Lp Li intAbGrp))
    exact this
  have spec := fun η => center_ex F Lp Li hp η
  refine ⟨⟨⟨fun η => Classical.choose (spec η), fun k => zη F k, ?_, ?_⟩⟩, fun η => ?_⟩
  · intro η
    obtain ⟨app, nat⟩ := η
    simp only [zη, NatEndId.mk.injEq]
    funext X
    have hs := Classical.choose_spec (spec ⟨app, nat⟩) X
    exact (commaHom_ext hs.1 hs.2).symm
  · intro k
    exact uniq (zη F k) _ _ (fun X => (Classical.choose_spec (spec (zη F k)) X).1) (fun X => rfl)
  · obtain ⟨k, hk⟩ := spec η
    refine ⟨k, fun X => ⟨fun x => ?_, fun m => ?_⟩, fun k' hk' => ?_⟩
    · rw [(hk X).1]; rfl
    · rw [(hk X).2]; rfl
    · exact uniq η _ _ (fun X => AbHom.ext' fun x => (hk' X).1 x) (fun X => (hk X).1)

end center


section twob
variable {p : ℕ} (F : RatFunctor p)

theorem ses_gen (X : CommaObj p F) : IsCommaSES (jin F X) (iout F X) := by
  refine ⟨⟨fun x => rfl, fun m => rfl, ?_⟩, ⟨fun x => rfl, fun m => rfl, ?_⟩⟩
  · intro T t ht _
    have ht' : ∀ x, t.locMap.toFun x = 0 := ht
    refine ⟨⟨AbHom.zero _ _, t.invMap, AbHom.ext' fun y => ?_⟩, ?_, ?_⟩
    · have := congrArg (fun f => AbHom.toFun f y) t.comm
      change X.glue.toFun (t.locMap.toFun y) = (F.map t.invMap).toFun (T.glue.toFun y) at this
      rw [ht', hom_zero] at this
      change (0 : (F.obj X.invMod).toAbGrp.carrier) = _
      exact this
    · exact commaHom_ext (AbHom.ext' fun x => (ht' x).symm) rfl
    · intro u hu
      have h2 : (CommaHom.comp (jin F X) u).invMap = t.invMap := congrArg CommaHom.invMap hu
      exact commaHom_ext (f := u) (AbHom.ext' fun x => rfl) h2
  · intro T t _ ht
    have ht' : t.invMap = AbHom.zero _ _ := AbHom.ext' ht
    refine ⟨⟨t.locMap, AbHom.zero _ _, AbHom.ext' fun y => ?_⟩, ?_, ?_⟩
    · have := congrArg (fun f => AbHom.toFun f y) t.comm
      change T.glue.toFun (t.locMap.toFun y) = (F.map t.invMap).toFun (X.glue.toFun y) at this
      rw [ht', F_map_zero] at this
      change T.glue.toFun (t.locMap.toFun y) = (F.map (AbHom.zero _ _)).toFun 0
      rw [this, F_map_zero, hom_zero]; rfl
    · exact commaHom_ext rfl (AbHom.ext' fun m => (ht m).symm)
    · intro u hu
      have h2 : (CommaHom.comp u (iout F X)).locMap = t.locMap := congrArg CommaHom.locMap hu
      exact commaHom_ext (f := u) h2 (AbHom.ext' fun x =>
        (congrArg u.invMap.toFun (rfl : x = (iPush p F X.locMod).invMod.toAbGrp.zero)).trans
          (hom_zero' u.invMap))

def kerSub (X : CommaObj p F) : AddSubgroup X.locMod.toAbGrp.carrier := AddMonoidHom.ker (toAM X.glue)

theorem ker_div (X : CommaObj p F) : Div (P_p p) (ofACG (kerSub F X)) := by
  intro s hs
  rw [inv_ofACG_iff]
  have hN := div_ZModP X.locMod s hs
  have hV := div_QMod (F.obj X.invMod) s hs.1
  constructor
  · intro x y e
    apply Subtype.ext
    apply hN.1
    have := congrArg Subtype.val e
    simpa using this
  · intro y
    refine ⟨⟨dv hN y.1, ?_⟩, ?_⟩
    · show toAM X.glue (dv hN y.1) = 0
      rw [toAM_apply, hom_dv X.glue hN hV]
      have : X.glue.toFun y.1 = 0 := y.2
      rw [this]
      apply hV.1; simp only; rw [smul_dv, smul_zero]
    · apply Subtype.ext
      simp only [AddSubgroup.coe_nsmul]
      exact smul_dv hN y.1

noncomputable def iShriekF (X : CommaObj p F) : ZModP p := mkZModP p (ofACG (kerSub F X)) (ker_div F X)

theorem part2b (hp : IsPrime p) :
    (∀ (X : CommaObj p F) (N : ZModP p),
        Nonempty (CommaHom p F X (iPush p F N) ≃ AbHom (iStar p F X).toAbGrp N.toAbGrp)) ∧
     (∃ iShriek : CommaObj p F → ZModP p,
        (∀ (N : ZModP p) (X : CommaObj p F),
          Nonempty (CommaHom p F (iPush p F N) X ≃ AbHom N.toAbGrp (iShriek X).toAbGrp)) ∧
        (∀ (M : ZInvP p) (x : (iShriek (jPush p F M)).carrier),
          x = (iShriek (jPush p F M)).zero)) ∧
     (∀ (M : ZInvP p) (X : CommaObj p F),
        Nonempty (CommaHom p F (jShriek p F M) X ≃ AbHom M.toAbGrp (jPull p F X).toAbGrp)) ∧
     (∀ (X : CommaObj p F) (M : ZInvP p),
        Nonempty (CommaHom p F X (jPush p F M) ≃ AbHom (jPull p F X).toAbGrp M.toAbGrp)) ∧
     (∀ (N₁ N₂ : ZModP p),
        Nonempty (AbHom N₁.toAbGrp N₂.toAbGrp ≃ CommaHom p F (iPush p F N₁) (iPush p F N₂))) ∧
     (∀ (M₁ M₂ : ZInvP p),
        Nonempty (AbHom M₁.toAbGrp M₂.toAbGrp ≃ CommaHom p F (jShriek p F M₁) (jShriek p F M₂)) ∧
        Nonempty (AbHom M₁.toAbGrp M₂.toAbGrp ≃ CommaHom p F (jPush p F M₁) (jPush p F M₂))) ∧
     (∀ (X : CommaObj p F),
        ∃ (i : CommaHom p F (jShriek p F (jPull p F X)) X)
          (q : CommaHom p F X (iPush p F (iStar p F X))),
          IsCommaSES i q) := by
  refine ⟨?_, ⟨iShriekF F, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun X => ⟨jin F X, iout F X, ses_gen F X⟩⟩
  · intro X N
    exact ⟨⟨fun f => f.locMap, fun a => ⟨a, AbHom.zero _ _, AbHom.ext' fun x =>
      (F_zero_triv F _).trans (F_zero_triv F _).symm⟩, fun f => commaHom_ext rfl rfl, fun a => rfl⟩⟩
  · intro N X
    have hc : ∀ f : CommaHom p F (iPush p F N) X, ∀ n, X.glue.toFun (f.locMap.toFun n) = 0 := by
      intro f n
      have := congrArg (fun g => AbHom.toFun g n) f.comm
      change X.glue.toFun (f.locMap.toFun n) = (F.map f.invMap).toFun 0 at this
      rw [this, hom_zero]
    refine ⟨⟨fun f => ⟨fun n => ⟨f.locMap.toFun n, hc f n⟩, fun x y => Subtype.ext (f.locMap.map_add x y)⟩,
      fun g => ⟨⟨fun n => (g.toFun n).1, fun x y => congrArg Subtype.val (g.map_add x y)⟩,
        AbHom.zero _ _, AbHom.ext' fun n => ?_⟩, fun f => ?_, fun g => ?_⟩⟩
    · show X.glue.toFun (g.toFun n).1 = (F.map (AbHom.zero _ _)).toFun 0
      rw [hom_zero]; exact (g.toFun n).2
    · refine commaHom_ext ?_ ?_
      · rfl
      apply AbHom.ext'; intro x
      exact ((congrArg f.invMap.toFun (rfl : x = (iPush p F N).invMod.toAbGrp.zero)).trans
          (hom_zero' f.invMap)).symm
    · rfl
  · intro M x
    apply Subtype.ext
    exact x.2
  · intro M X
    exact ⟨⟨fun f => f.invMap, fun b => ⟨AbHom.zero _ _, b, AbHom.ext' fun x => by
      show X.glue.toFun 0 = (F.map b).toFun 0
      exact (hom_zero _).trans (hom_zero _).symm⟩, fun f => commaHom_ext (AbHom.ext' fun x =>
        ((congrArg f.locMap.toFun (rfl : x = (jShriek p F M).locMod.toAbGrp.zero)).trans
          (hom_zero' f.locMap)).symm) rfl, fun b => rfl⟩⟩
  · intro X M
    exact ⟨⟨fun f => f.invMap, fun b => ⟨AbHom.comp (F.map b) X.glue, b, rfl⟩,
      fun f => commaHom_ext f.comm.symm rfl, fun b => rfl⟩⟩
  · intro N₁ N₂
    exact ⟨⟨fun a => ⟨a, AbHom.zero _ _, AbHom.ext' fun x =>
      (F_zero_triv F _).trans (F_zero_triv F _).symm⟩, fun f => f.locMap, fun a => rfl,
      fun f => commaHom_ext rfl rfl⟩⟩
  · intro M₁ M₂
    refine ⟨⟨⟨fun b => ⟨AbHom.zero _ _, b, AbHom.ext' fun x => by
      show (0 : (F.obj M₂).toAbGrp.carrier) = (F.map b).toFun 0
      rw [hom_zero]⟩, fun f => f.invMap, fun b => rfl, fun f => commaHom_ext rfl rfl⟩⟩,
      ⟨⟨fun b => ⟨F.map b, b, rfl⟩, fun f => f.invMap, fun b => rfl,
        fun f => commaHom_ext f.comm.symm rfl⟩⟩⟩

end twob


section one

def fe (m : ℕ) (hm : 1 ≤ m) (a : ℕ) (ha : a < m) : (finModAbGrp m hm).carrier := (⟨a, ha⟩ : Fin m)

theorem fe_val (m : ℕ) (hm : 1 ≤ m) (x : (finModAbGrp m hm).carrier) :
    x = fe m hm (Fin.val (show Fin m from x)) (show Fin m from x).isLt := rfl

theorem fe_ext (m : ℕ) (hm : 1 ≤ m) (a b : ℕ) (ha : a < m) (hb : b < m) (h : a = b) :
    fe m hm a ha = fe m hm b hb := by subst h; rfl

theorem fin_nsmul (m : ℕ) (hm : 1 ≤ m) (k c : ℕ) (hc : c < m) :
    nsmul (finModAbGrp m hm) k (fe m hm c hc) = fe m hm ((k * c) % m) (Nat.mod_lt _ hm) := by
  induction k with
  | zero => apply Fin.ext; simp [OMA.S_mo_479396.nsmul, finModAbGrp, fe]
  | succ k ih =>
    show (finModAbGrp m hm).add (nsmul (finModAbGrp m hm) k (fe m hm c hc)) (fe m hm c hc) = _
    rw [ih]
    apply Fin.ext
    show ((k * c) % m + c) % m = ((k + 1) * c) % m
    rw [Nat.mod_add_mod, Nat.succ_mul]

theorem tors_fin (m : ℕ) (hm : 1 ≤ m) (x : (finModAbGrp m hm).carrier) : m • x = 0 := by
  show nsmul (finModAbGrp m hm) m x = (finModAbGrp m hm).zero
  rw [fe_val m hm x, fin_nsmul]
  apply Fin.ext
  show (m * Fin.val (show Fin m from x)) % m = 0
  simp

/-- Homs from `ℤ/m` to a `p`-torsion group only see residues mod `p`. -/
theorem hom_mod (p m : ℕ) (hm : 1 ≤ m) (C : AbGrp) (hC : ∀ c : C.carrier, nsmul C p c = C.zero)
    (h : AbHom (finModAbGrp m hm) C) (a : ℕ) (ha : a < m) (ha' : a % p < m) :
    h.toFun (fe m hm a ha) = h.toFun (fe m hm (a % p) ha') := by
  have hq : a / p < m := lt_of_le_of_lt (Nat.div_le_self a p) ha
  have e : fe m hm a ha = (finModAbGrp m hm).add (fe m hm (a % p) ha') (nsmul (finModAbGrp m hm) p (fe m hm (a / p) hq)) := by
    rw [fin_nsmul]
    apply Fin.ext
    show a = (a % p + (p * (a / p)) % m) % m
    rw [Nat.add_mod_mod, Nat.mod_add_div, Nat.mod_eq_of_lt ha]
  rw [e, h.map_add, nsmul_def, hom_nsmul]
  have := hC (h.toFun (fe m hm (a / p) hq))
  rw [nsmul_def] at this
  rw [this]
  exact C.add_zero _

theorem part1 (p n : ℕ) (hp : IsPrime p) (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : 1 ≤ p ^ n) (hdvd : p ∣ p ^ n) :
    let π := powModProj p n hp1 hpn hdvd
    ¬ IsAbIso π ∧
    (∀ (B₁ B₂ : AbGrp) (η₁ : AbHom (finModAbGrp (p ^ n) hpn) B₁) (η₂ : AbHom (finModAbGrp p hp1) B₂),
      IsTensorFp p (finModAbGrp (p ^ n) hpn) B₁ η₁ →
      IsTensorFp p (finModAbGrp p hp1) B₂ η₂ →
      ∃ f : AbHom B₁ B₂, AbHom.comp f η₁ = AbHom.comp η₂ π ∧ IsAbIso f) ∧
    (∀ (M₁ M₂ : ZInvP p) (ι₁ : AbHom (finModAbGrp (p ^ n) hpn) M₁.toAbGrp)
        (ι₂ : AbHom (finModAbGrp p hp1) M₂.toAbGrp),
      IsLocInvP p (finModAbGrp (p ^ n) hpn) M₁ ι₁ →
      IsLocInvP p (finModAbGrp p hp1) M₂ ι₂ →
      ∃ g : AbHom M₁.toAbGrp M₂.toAbGrp, AbHom.comp g ι₁ = AbHom.comp ι₂ π ∧ IsAbIso g) := by
  intro π
  have hp2 := hp.1
  have hpp : p < p ^ n := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
  have h0 : 0 < p ^ n := by omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨g, hg, -⟩
    have e1 := congrArg (fun f => AbHom.toFun f (fe _ hpn 0 h0)) hg
    have e2 := congrArg (fun f => AbHom.toFun f (fe _ hpn p hpp)) hg
    have : π.toFun (fe _ hpn 0 h0) = π.toFun (fe _ hpn p hpp) := by
      apply Fin.ext; show 0 % p = p % p; simp
    change g.toFun (π.toFun _) = _ at e1
    change g.toFun (π.toFun _) = _ at e2
    rw [this] at e1
    have := e1.symm.trans e2
    have := congrArg (fun z => Fin.val (show Fin (p ^ n) from z)) this
    change 0 = p at this
    omega
  · intro B₁ B₂ η₁ η₂ h1 h2
    obtain ⟨f, hf, -⟩ := h1.2 B₂ h2.1 (AbHom.comp η₂ π)
    have hlt : ∀ x : (finModAbGrp p hp1).carrier, Fin.val (show Fin p from x) < p ^ n :=
      fun x => lt_trans (show Fin p from x).isLt hpp
    let η₁' : AbHom (finModAbGrp p hp1) B₁ :=
      ⟨fun x => η₁.toFun (fe _ hpn (Fin.val (show Fin p from x)) (hlt x)), fun x y => by
        have hxy : Fin.val (show Fin p from x) + Fin.val (show Fin p from y) < p ^ n := by
          have := (show Fin p from x).isLt; have := (show Fin p from y).isLt
          have h2p : 2 * p ≤ p ^ n := by
            calc 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
              _ = p ^ 2 := (pow_two p).symm
              _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
          omega
        have e : (finModAbGrp (p ^ n) hpn).add (fe _ hpn _ (hlt x)) (fe _ hpn _ (hlt y)) =
            fe _ hpn _ hxy := Fin.ext (Nat.mod_eq_of_lt hxy)
        refine Eq.trans ?_ (η₁.map_add (fe _ hpn _ (hlt x)) (fe _ hpn _ (hlt y)))
        rw [e, hom_mod p (p ^ n) hpn B₁ h1.1 η₁ _ hxy (lt_trans (Nat.mod_lt _ (by omega)) hpp)]
        rfl⟩
    have hη : AbHom.comp η₁' π = η₁ := by
      apply AbHom.ext'; intro x
      show η₁.toFun (fe _ hpn _ _) = η₁.toFun x
      conv_rhs => rw [fe_val _ hpn x]
      exact (hom_mod p (p ^ n) hpn B₁ h1.1 η₁ _ _ _).symm
    obtain ⟨g, hg, -⟩ := h2.2 B₁ h1.1 η₁'
    refine ⟨f, hf, g, ?_, ?_⟩
    · obtain ⟨_, _, hu⟩ := h1.2 B₁ h1.1 η₁
      rw [hu (AbHom.comp g f) (by
          show AbHom.comp (AbHom.comp g f) η₁ = η₁
          rw [comp_assoc, hf, ← comp_assoc, hg, hη]),
        hu (AbHom.id _) rfl]
    · obtain ⟨_, _, hu⟩ := h2.2 B₂ h2.1 η₂
      rw [hu (AbHom.comp f g) (by
          show AbHom.comp (AbHom.comp f g) η₂ = η₂
          apply AbHom.ext'; intro x
          calc f.toFun (g.toFun (η₂.toFun x)) = f.toFun (η₁'.toFun x) :=
                congrArg f.toFun (congrArg (fun k => AbHom.toFun k x) hg)
            _ = f.toFun (η₁.toFun (fe _ hpn _ (hlt x))) := rfl
            _ = η₂.toFun (π.toFun (fe _ hpn _ (hlt x))) := congrArg (fun k => AbHom.toFun k (fe _ hpn _ (hlt x))) hf
            _ = η₂.toFun x := congrArg η₂.toFun (Fin.ext (Nat.mod_eq_of_lt (show Fin p from x).isLt))),
        hu (AbHom.id _) rfl]
  · intro M₁ M₂ ι₁ ι₂ h1 h2
    have triv : ∀ (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : m = p ^ k) (M : ZInvP p)
        (ι : AbHom (finModAbGrp m hm) M.toAbGrp), IsLocInvP p (finModAbGrp m hm) M ι →
        ∀ y : M.toAbGrp.carrier, y = 0 := by
      intro m hm k hk M ι hι y
      have hI : Inv M.toAbGrp m := by rw [hk]; exact div_ZInvP M _ ⟨k, rfl⟩
      have hz : ι = AbHom.zero _ _ := by
        apply AbHom.ext'; intro x
        apply hI.1
        show m • ι.toFun x = m • 0
        rw [← hom_nsmul, tors_fin, hom_zero, smul_zero]
      obtain ⟨_, _, hu⟩ := hι M (AbHom.zero _ _)
      have := (hu (AbHom.id _) (by rw [hz]; rfl)).trans (hu (AbHom.zero _ _) (by rw [hz]; rfl)).symm
      exact congrArg (fun f => AbHom.toFun f y) this
    have t1 := triv (p ^ n) hpn n rfl M₁ ι₁ h1
    have t2 := triv p hp1 1 (pow_one p).symm M₂ ι₂ h2
    refine ⟨AbHom.zero _ _, AbHom.ext' fun x => (t2 _).trans (t2 _).symm, AbHom.zero _ _,
      AbHom.ext' fun x => (t1 _).trans (t1 _).symm, AbHom.ext' fun x => (t2 _).trans (t2 _).symm⟩

end one


section kq

def kerG {A B : AbGrp} (h : AbHom A B) : AbGrp := ofACG (AddMonoidHom.ker (toAM h))
def kerι {A B : AbGrp} (h : AbHom A B) : AbHom (kerG h) A := ⟨fun x => x.1, fun _ _ => rfl⟩

theorem kerι_h {A B : AbGrp} (h : AbHom A B) (x : (kerG h).carrier) : h.toFun ((kerι h).toFun x) = 0 :=
  x.2

def kerMk {A B : AbGrp} (h : AbHom A B) (a : A.carrier) (ha : h.toFun a = 0) : (kerG h).carrier :=
  (⟨a, ha⟩ : AddMonoidHom.ker (toAM h))

theorem ker_div_gen {P : ℕ → Prop} {A B : AbGrp} (h : AbHom A B) (hA : Div P A) (hB : Div P B) :
    Div P (kerG h) := by
  intro s hs
  unfold kerG
  rw [inv_ofACG_iff]
  constructor
  · intro x y e
    apply Subtype.ext
    apply (hA s hs).1
    have := congrArg Subtype.val e
    simpa using this
  · intro y
    refine ⟨⟨dv (hA s hs) y.1, ?_⟩, ?_⟩
    · show toAM h (dv (hA s hs) y.1) = 0
      rw [toAM_apply, hom_dv h (hA s hs) (hB s hs)]
      have : h.toFun y.1 = 0 := y.2
      rw [this]
      apply (hB s hs).1; simp only; rw [smul_dv, smul_zero]
    · apply Subtype.ext
      simp only [AddSubgroup.coe_nsmul]
      exact smul_dv (hA s hs) y.1

def quoG {B A : AbGrp} (h : AbHom B A) : AbGrp := ofACG (A.carrier ⧸ (toAM h).range)
def quoπ {B A : AbGrp} (h : AbHom B A) : AbHom A (quoG h) :=
  ⟨fun x => (QuotientAddGroup.mk x : A.carrier ⧸ (toAM h).range),
    fun x y => (QuotientAddGroup.mk' (toAM h).range).map_add x y⟩

theorem quoπ_h {B A : AbGrp} (h : AbHom B A) (b : B.carrier) : (quoπ h).toFun (h.toFun b) = 0 := by
  show (QuotientAddGroup.mk (h.toFun b) : A.carrier ⧸ (toAM h).range) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨b, rfl⟩

theorem quo_ind {B A : AbGrp} (h : AbHom B A) (x : (quoG h).carrier) : ∃ a, x = (quoπ h).toFun a :=
  QuotientAddGroup.induction_on (C := fun x => ∃ a, x = (quoπ h).toFun a) x (fun z => ⟨z, rfl⟩)

theorem quo_ext {B A T : AbGrp} (h : AbHom B A) (u v : AbHom (quoG h) T)
    (e : AbHom.comp u (quoπ h) = AbHom.comp v (quoπ h)) : u = v := by
  apply AbHom.ext'; intro x
  obtain ⟨a, rfl⟩ := quo_ind h x
  exact congrArg (fun f => AbHom.toFun f a) e

def quoLift {B A T : AbGrp} (h : AbHom B A) (t : AbHom A T) (ht : ∀ b, t.toFun (h.toFun b) = 0) :
    AbHom (quoG h) T :=
  ⟨QuotientAddGroup.lift (toAM h).range (toAM t) (by
      rintro _ ⟨b, rfl⟩; exact ht b),
    fun x y => (QuotientAddGroup.lift (toAM h).range (toAM t) _).map_add x y⟩

theorem quoLift_mk {B A T : AbGrp} (h : AbHom B A) (t : AbHom A T) (ht : ∀ b, t.toFun (h.toFun b) = 0)
    (a : A.carrier) : (quoLift h t ht).toFun ((quoπ h).toFun a) = t.toFun a :=
  QuotientAddGroup.lift_mk _ _ a

theorem quo_div {P : ℕ → Prop} {B A : AbGrp} (h : AbHom B A) (hB : Div P B) (hA : Div P A) :
    Div P (quoG h) := by
  intro s hs
  unfold quoG
  rw [inv_ofACG_iff]
  constructor
  · intro x y e
    simp only at e
    rw [← sub_eq_zero]
    have e2 : s • (x - y) = 0 := by rw [smul_sub, e, sub_self]
    obtain ⟨z, hz⟩ : ∃ z : A.carrier, x - y = (QuotientAddGroup.mk z : A.carrier ⧸ (toAM h).range) :=
      QuotientAddGroup.induction_on (C := fun w => ∃ z : A.carrier, w = (QuotientAddGroup.mk z : _))
        (x - y) (fun z => ⟨z, rfl⟩)
    rw [hz] at e2 ⊢
    · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at e2
      obtain ⟨b, hb⟩ := e2
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨dv (hB s hs) b, ?_⟩
      rw [toAM_apply, hom_dv h (hB s hs) (hA s hs)]
      rw [toAM_apply] at hb
      rw [hb, dv_smul]
  · intro y
    induction y using QuotientAddGroup.induction_on with
    | H z =>
      refine ⟨(QuotientAddGroup.mk (dv (hA s hs) z) : A.carrier ⧸ (toAM h).range), ?_⟩
      simp only
      rw [← QuotientAddGroup.mk_nsmul]
      exact congrArg _ (smul_dv (hA s hs) z)

variable {p : ℕ} (F : RatFunctor p) {X Y : CommaObj p F} (f : CommaHom p F X Y)

noncomputable abbrev KM : ZInvP p :=
  mkZInvP p (kerG f.invMap) (ker_div_gen f.invMap (div_ZInvP _) (div_ZInvP _))

abbrev ιM : AbHom (KM F f).toAbGrp X.invMod.toAbGrp := kerι f.invMap

def pbSub : AddSubgroup (X.locMod.toAbGrp.carrier × (F.obj (KM F f)).toAbGrp.carrier) where
  carrier := {z | f.locMap.toFun z.1 = 0 ∧ X.glue.toFun z.1 = (F.map (ιM F f)).toFun z.2}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · show f.locMap.toFun (a.1 + b.1) = 0
      rw [hom_add, h1, h3, add_zero]
    · show X.glue.toFun (a.1 + b.1) = (F.map (ιM F f)).toFun (a.2 + b.2)
      rw [hom_add, hom_add, h2, h4]
  zero_mem' := ⟨hom_zero _, by show X.glue.toFun 0 = (F.map (ιM F f)).toFun 0; rw [hom_zero, hom_zero]⟩
  neg_mem' := by
    rintro a ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · show f.locMap.toFun (-a.1) = 0
      rw [hom_neg, h1, neg_zero]
    · show X.glue.toFun (-a.1) = (F.map (ιM F f)).toFun (-a.2)
      rw [hom_neg, hom_neg, h2]

theorem pb_div : Div (P_p p) (ofACG (pbSub F f)) := by
  intro s hs
  rw [inv_ofACG_iff]
  have hN := div_ZModP X.locMod s hs
  have hN' := div_ZModP Y.locMod s hs
  have hV := div_QMod (F.obj (KM F f)) s hs.1
  have hV' := div_QMod (F.obj X.invMod) s hs.1
  constructor
  · intro x y e
    have e2 := congrArg Subtype.val e
    simp only [AddSubgroup.coe_nsmul] at e2
    apply Subtype.ext
    apply Prod.ext
    · apply hN.1; exact congrArg Prod.fst e2
    · apply hV.1; exact congrArg Prod.snd e2
  · intro y
    refine ⟨⟨(dv hN y.1.1, dv hV y.1.2), ?_, ?_⟩, ?_⟩
    · show f.locMap.toFun (dv hN y.1.1) = 0
      rw [hom_dv f.locMap hN hN', y.2.1]
      apply hN'.1; simp only; rw [smul_dv, smul_zero]
    · show X.glue.toFun (dv hN y.1.1) = (F.map (ιM F f)).toFun (dv hV y.1.2)
      rw [hom_dv X.glue hN hV', hom_dv (F.map (ιM F f)) hV hV', y.2.2]
    · apply Subtype.ext
      simp only [AddSubgroup.coe_nsmul]
      exact Prod.ext (smul_dv hN y.1.1) (smul_dv hV y.1.2)

noncomputable abbrev KObj : CommaObj p F :=
  ⟨mkZModP p (ofACG (pbSub F f)) (pb_div F f), KM F f, ⟨fun z => z.1.2, fun _ _ => rfl⟩⟩

noncomputable abbrev kHom : CommaHom p F (KObj F f) X :=
  ⟨⟨fun z => z.1.1, fun _ _ => rfl⟩, ιM F f, AbHom.ext' fun z => z.2.2⟩

theorem kernel_ok : IsCommaKernel (kHom F f) f := by
  refine ⟨fun z => z.2.1, fun m => m.2, fun T t h1 h2 => ?_⟩
  let ui : AbHom T.invMod.toAbGrp (KM F f).toAbGrp :=
    ⟨fun m => kerMk f.invMap (t.invMap.toFun m) (h2 m), fun x y => Subtype.ext (t.invMap.map_add x y)⟩
  have hti : AbHom.comp (ιM F f) ui = t.invMap := rfl
  have mem : ∀ y, (t.locMap.toFun y, (F.map ui).toFun (T.glue.toFun y)) ∈ pbSub F f := by
    intro y
    refine ⟨h1 y, ?_⟩
    have := congrArg (fun g => AbHom.toFun g y) t.comm
    change X.glue.toFun (t.locMap.toFun y) = (F.map t.invMap).toFun (T.glue.toFun y) at this
    show X.glue.toFun (t.locMap.toFun y) = (F.map (ιM F f)).toFun ((F.map ui).toFun (T.glue.toFun y))
    rw [this, ← hti, F.map_comp]; rfl
  let ul : AbHom T.locMod.toAbGrp (KObj F f).locMod.toAbGrp :=
    ⟨fun y => (⟨_, mem y⟩ : pbSub F f), fun x y => by
      apply Subtype.ext
      show (t.locMap.toFun (T.locMod.add x y), (F.map ui).toFun (T.glue.toFun (T.locMod.add x y))) = _
      rw [t.locMap.map_add, T.glue.map_add, (F.map ui).map_add]; rfl⟩
  refine ⟨⟨ul, ui, rfl⟩, commaHom_ext rfl rfl, fun u hu => ?_⟩
  have hl : (CommaHom.comp (kHom F f) u).locMap = t.locMap := congrArg CommaHom.locMap hu
  have hi : (CommaHom.comp (kHom F f) u).invMap = t.invMap := congrArg CommaHom.invMap hu
  have hui : u.invMap = ui := by
    apply AbHom.ext'; intro m
    apply Subtype.ext
    exact congrArg (fun g => AbHom.toFun g m) hi
  apply commaHom_ext _ hui
  apply AbHom.ext'; intro y
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun g => AbHom.toFun g y) hl
  · have := congrArg (fun g => AbHom.toFun g y) u.comm
    change ((u.locMap.toFun y) : pbSub F f).1.2 = (F.map u.invMap).toFun (T.glue.toFun y) at this
    rw [this, hui]

noncomputable abbrev QN : ZModP p := mkZModP p (quoG f.locMap) (quo_div f.locMap (div_ZModP _) (div_ZModP _))
noncomputable abbrev QM : ZInvP p := mkZInvP p (quoG f.invMap) (quo_div f.invMap (div_ZInvP _) (div_ZInvP _))

abbrev πM : AbHom Y.invMod.toAbGrp (QM F f).toAbGrp := quoπ f.invMap

theorem glueQ_ok (x : X.locMod.toAbGrp.carrier) :
    (AbHom.comp (F.map (πM F f)) Y.glue).toFun (f.locMap.toFun x) = 0 := by
  have := congrArg (fun g => AbHom.toFun g x) f.comm
  change Y.glue.toFun (f.locMap.toFun x) = (F.map f.invMap).toFun (X.glue.toFun x) at this
  show (F.map (πM F f)).toFun (Y.glue.toFun (f.locMap.toFun x)) = 0
  rw [this]
  have e : AbHom.comp (πM F f) f.invMap = AbHom.zero _ _ := AbHom.ext' fun m => quoπ_h f.invMap m
  have e2 := congrArg (fun g => AbHom.toFun g (X.glue.toFun x)) (F.map_comp (πM F f) f.invMap)
  simp only [comp_apply] at e2
  rw [← e2, e, F_map_zero]; rfl

noncomputable abbrev QObj : CommaObj p F :=
  ⟨QN F f, QM F f, quoLift f.locMap (AbHom.comp (F.map (πM F f)) Y.glue) (glueQ_ok F f)⟩

noncomputable abbrev qHom : CommaHom p F Y (QObj F f) :=
  ⟨quoπ f.locMap, πM F f, AbHom.ext' fun y => quoLift_mk f.locMap _ (glueQ_ok F f) y⟩

theorem coker_ok : IsCommaCokernel (qHom F f) f := by
  refine ⟨fun x => quoπ_h f.locMap x, fun m => quoπ_h f.invMap m, fun T t h1 h2 => ?_⟩
  let ul : AbHom (QObj F f).locMod.toAbGrp T.locMod.toAbGrp := quoLift f.locMap t.locMap h1
  let ui : AbHom (QObj F f).invMod.toAbGrp T.invMod.toAbGrp := quoLift f.invMap t.invMap h2
  have comm : AbHom.comp T.glue ul = AbHom.comp (F.map ui) (QObj F f).glue := by
    apply quo_ext f.locMap
    apply AbHom.ext'; intro y
    show T.glue.toFun (ul.toFun ((quoπ f.locMap).toFun y)) =
      (F.map ui).toFun ((QObj F f).glue.toFun ((quoπ f.locMap).toFun y))
    have e0 : (QObj F f).glue.toFun ((quoπ f.locMap).toFun y) = (F.map (πM F f)).toFun (Y.glue.toFun y) :=
      quoLift_mk f.locMap _ (glueQ_ok F f) y
    rw [quoLift_mk, e0]
    have := congrArg (fun g => AbHom.toFun g y) t.comm
    change T.glue.toFun (t.locMap.toFun y) = (F.map t.invMap).toFun (Y.glue.toFun y) at this
    rw [this]
    have e1 : AbHom.comp ui (πM F f) = t.invMap := AbHom.ext' fun m => quoLift_mk f.invMap t.invMap h2 m
    have e2 := congrArg (fun g => AbHom.toFun g (Y.glue.toFun y)) (F.map_comp ui (πM F f))
    simp only [comp_apply] at e2
    rw [← e2, e1]
  refine ⟨⟨ul, ui, comm⟩, commaHom_ext (AbHom.ext' fun y => quoLift_mk f.locMap t.locMap h1 y)
    (AbHom.ext' fun m => quoLift_mk f.invMap t.invMap h2 m), fun u hu => ?_⟩
  have hl : (CommaHom.comp u (qHom F f)).locMap = t.locMap := congrArg CommaHom.locMap hu
  have hi : (CommaHom.comp u (qHom F f)).invMap = t.invMap := congrArg CommaHom.invMap hu
  apply commaHom_ext
  · apply quo_ext f.locMap
    exact AbHom.ext' fun y => (congrArg (fun g => AbHom.toFun g y) hl).trans
      (quoLift_mk f.locMap t.locMap h1 y).symm
  · apply quo_ext f.invMap
    exact AbHom.ext' fun y => (congrArg (fun g => AbHom.toFun g y) hi).trans
      (quoLift_mk f.invMap t.invMap h2 y).symm

end kq

end OMA.X479

open OMA.X479 in
theorem OMA.solution : type_of% @OMA.S_mo_479396.main := by
  refine ⟨fun p n hp hn hp1 hpn hdvd => part1 p n hp hn hp1 hpn hdvd, fun p hp => ?_⟩
  refine ⟨⟨myLp p hp⟩, ⟨myLi p⟩, ⟨myF p⟩, fun F => ?_⟩
  refine ⟨fun X Y f => ⟨⟨KObj F f, kHom F f, kernel_ok F f⟩, ⟨QObj F f, qHom F f, coker_ok F f⟩⟩,
    part2b F hp, fun X V η hη => part3 F X V η hη, fun Lp Li => ?_, fun Lp Li => ?_, center_part F hp⟩
  · exact ⟨Φ F Lp Li, fun A => ⟨rfl, rfl, rfl, rfl, fun a => glueΦ_apply F Lp Li A a⟩,
      fun A => Φ_univ F Lp Li hp A, fun A B => Φ_ff F Lp Li hp A B,
      fun A => ⟨_, _, Φ_fiber F Lp Li hp A⟩, fun X hu => esurj F X hp hu Lp Li⟩
  · exact ⟨(part5_ab F Lp Li hp).1, (part5_ab F Lp Li hp).2, (part5_cd F Lp Li).1,
      (part5_cd F Lp Li).2, part5_e F Lp Li hp⟩
