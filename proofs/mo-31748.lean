import OMAStatements.S_mo_31748
import Mathlib

open OMA.S_mo_31748

namespace OMA.P_mo_31748

abbrev groupOf (A : Grp) : Group A.Carrier :=
  letI : Mul A.Carrier := ⟨A.mul⟩
  letI : Inv A.Carrier := ⟨A.inv⟩
  letI : One A.Carrier := ⟨A.one⟩
  Group.ofLeftAxioms A.mul_assoc A.one_mul A.inv_mul

theorem obstruction {G A : Grp} (f : GrpHom G G) (p : GrpHom G A) :
    (∀ g, primaryObstruction f p g = A.one) ↔ ∀ g, p.toFun (f.toFun g) = p.toFun g := by
  letI := groupOf A
  exact ⟨fun H g => mul_inv_eq_one.mp (H g), fun H g => mul_inv_eq_one.mpr (H g)⟩

theorem first : Pillar1TrivialLocalSystem := by
  constructor
  · intro p hp a b
    exact Fin.ext (congrArg (· % p) (Nat.add_comm a.val b.val))
  · intro G A hab p
    letI : CommGroup A.Carrier := { groupOf A with mul_comm := hab }
    have hone : p.toFun G.one = (1 : A.Carrier) :=
      mul_eq_left.mp ((p.map_mul G.one G.one).symm.trans (congrArg p.toFun (G.one_mul G.one)))
    have hinv (g : G.Carrier) : p.toFun (G.inv g) = (p.toFun g)⁻¹ :=
      eq_inv_of_mul_eq_one_left ((p.map_mul _ _).symm.trans ((congrArg p.toFun (G.inv_mul g)).trans hone))
    change (_ ∧ _) ∧ _ ∧ _
    refine ⟨⟨hone, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro g h hg hh
      change p.toFun g = 1 at hg
      change p.toFun h = 1 at hh
      change p.toFun (G.mul g h) = 1
      rw [p.map_mul, hg, hh]
      exact A.one_mul _
    · intro g hg
      change p.toFun g = 1 at hg
      change p.toFun (G.inv g) = 1
      simp [hinv, hg]
    · intro g k hk
      change p.toFun k = 1 at hk
      change p.toFun (G.mul (G.mul g k) (G.inv g)) = 1
      rw [p.map_mul, p.map_mul, hk, hinv]
      change A.mul (A.mul (p.toFun g) A.one) (A.inv (p.toFun g)) = A.one
      rw [A.mul_one, A.mul_inv]
    · intro g a
      change p.toFun g * a * (p.toFun g)⁻¹ = a
      rw [mul_comm (p.toFun g) a, mul_assoc, mul_inv_cancel, mul_one]
    · intro f
      refine ⟨?_, obstruction f p, fun H k hk => ((obstruction f p).mp H k).trans hk⟩
      intro g h
      change p.toFun (f.toFun (G.mul g h)) * (p.toFun (G.mul g h))⁻¹ =
        (p.toFun (f.toFun g) * (p.toFun g)⁻¹) * (p.toFun (f.toFun h) * (p.toFun h)⁻¹)
      have hm (a b : A.Carrier) : A.mul a b = a * b := rfl
      simp only [f.map_mul, p.map_mul, hm, mul_inv_rev]
      ac_rfl

def liftCover {G A : Grp} {C : UnivCoverAction G} {p : GrpHom G A}
    (f : GrpHom G G) (u : C.U → C.U) (hu : ∀ g x, u (C.act g x) = C.act (f.toFun g) (u x))
    (hf : ∀ g, p.toFun (f.toFun g) = p.toFun g) : RegCover C p → RegCover C p :=
  Quot.lift (fun x => Quot.mk (BorelRel C p) (u x.1, x.2)) (by
    intro a b h
    cases h with
    | step g x c =>
      change Quot.mk _ (u (C.act g x), A.mul (p.toFun g) c) = Quot.mk _ (u x, c)
      rw [hu, ← hf g]
      exact Quot.sound (BorelRel.step (f.toFun g) (u x) c))

theorem second : Pillar2CoveringLift := by
  intro G A hab C p D H
  have hf := (obstruction D.f p).mp H
  have hi (g : G.Carrier) : p.toFun (D.fInv.toFun g) = p.toFun g :=
    (hf _).symm.trans (congrArg p.toFun (D.f_right_inv g))
  have he (g : G.Carrier) (x : C.U) :
      D.hHatInv (C.act g x) = C.act (D.fInv.toFun g) (D.hHatInv x) := by
    apply (Function.LeftInverse.injective D.hHat_left_inv)
    rw [D.hHat_right_inv, D.hHat_equiv, D.f_right_inv, D.hHat_right_inv]
  refine ⟨liftCover D.f D.hHat D.hHat_equiv hf, liftCover D.fInv D.hHatInv he hi, ?_, ?_, ?_, ?_, ?_⟩
  · exact Quot.ind (fun _ => rfl)
  · refine Quot.ind fun x => ?_
    change Quot.mk _ (D.hHatInv (D.hHat x.1), x.2) = Quot.mk _ x
    rw [D.hHat_left_inv]
  · refine Quot.ind fun x => ?_
    change Quot.mk _ (D.hHat (D.hHatInv x.1), x.2) = Quot.mk _ x
    rw [D.hHat_right_inv]
  · exact fun b => Quot.ind (fun _ => rfl)
  · exact fun b => Quot.ind (fun _ => rfl)

variable {X Y : Type} {TX : TopSpace X} {TY : TopSpace Y}

theorem natIter (f : X → X) (n : ℕ) (x : X) : iterNat f n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterNat, Function.iterate_succ_apply', ih]

def perm (h : Homeo TX TX) : Equiv.Perm X :=
  ⟨h.toFun, h.invFun, h.left_inv, h.right_inv⟩

def shift (h : Homeo TX TX) := iterInt h.toFun h.invFun

theorem shift_eq (h : Homeo TX TX) (k : ℤ) (x : X) : shift h k x = (perm h ^ k) x := by
  cases k with
  | ofNat n =>
    change shift h (n : ℤ) x = (perm h ^ (n : ℤ)) x
    rw [zpow_natCast]
    exact natIter _ _ _
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact natIter _ _ _

@[simp] theorem shift_zero (h : Homeo TX TX) (x : X) : shift h 0 x = x := rfl

theorem shift_add (h : Homeo TX TX) (i j : ℤ) (x : X) :
    shift h (i + j) x = shift h i (shift h j x) := by
  simp only [shift_eq, zpow_add, Equiv.Perm.mul_apply]

theorem shift_q (h : Homeo TX TX) (k : ℤ) (x : X) :
    zQuotProj h.toFun h.invFun (shift h k x) = zQuotProj h.toFun h.invFun x :=
  Quot.sound (ZOrbitRel.step k x)

theorem orbit (h : Homeo TX TX) {x y : X}
    (H : zQuotProj h.toFun h.invFun x = zQuotProj h.toFun h.invFun y) :
    ∃ k, x = shift h k y := by
  have H' := Quot.eqvGen_exact H
  clear H
  induction H' with
  | rel a b hab => cases hab with | step k x => exact ⟨k, rfl⟩
  | refl a => exact ⟨0, rfl⟩
  | symm a b _ ih =>
    obtain ⟨k, rfl⟩ := ih
    exact ⟨-k, by rw [← shift_add, neg_add_cancel, shift_zero]⟩
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨i, rfl⟩ := ih₁
    obtain ⟨j, rfl⟩ := ih₂
    exact ⟨i + j, shift_add h i j c |>.symm⟩

theorem continuousNat (f : X → X) (H : Continuous TX TX f) (n : ℕ) :
    Continuous TX TX (iterNat f n) := by
  intro U hU
  induction n generalizing U with
  | zero => exact hU
  | succ n ih => exact ih _ (H U hU)

theorem continuousShift (h : Homeo TX TX) (k : ℤ) : Continuous TX TX (shift h k) := by
  cases k with
  | ofNat n => exact continuousNat _ h.cont_to n
  | negSucc n => exact continuousNat _ h.cont_inv (n + 1)

theorem covering (h : Homeo TX TX) (H : ProperlyDiscontinuousZ TX h) :
    IsInfiniteCyclicCover TX h := by
  let q := zQuotProj h.toFun h.invFun
  have sheets (U : X → Prop) (x : X) : imageSet q U (q x) ↔ ∃ k, U (shift h (-k) x) := by
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨k, rfl⟩ := orbit h he
      exact ⟨-k, by simpa using hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, shift_q h (-k) x⟩
  have hopen (U : X → Prop) (hU : TX.IsOpen U) : (quotTop TX h.toFun h.invFun).IsOpen (imageSet q U) := by
    change TX.IsOpen (fun x => imageSet q U (q x))
    simp_rw [sheets]
    exact TX.isOpen_sUnion Int _ fun k => continuousShift h (-k) U hU
  refine ⟨fun _ hw => hw, Quot.ind (fun x => ⟨x, rfl⟩), hopen, ?_, ?_⟩
  · intro x i j he
    obtain ⟨U, hU, hx⟩ := H x
    by_contra hn
    apply hU.2 (i - j) (sub_ne_zero.mpr hn) x hx
    change shift h i x = shift h j x at he
    change U (shift h (i - j) x)
    have hh := congrArg (shift h (-j)) he
    rw [← shift_add, ← shift_add, neg_add_cancel, shift_zero] at hh
    rwa [show i - j = -j + i by omega, hh]
  · refine Quot.ind fun y => ?_
    obtain ⟨U, hU, hy⟩ := H y
    refine ⟨imageSet q U, fun k x => U (shift h (-k) x), hopen U hU.1, ⟨y, hy, rfl⟩,
      fun k => continuousShift h (-k) U hU.1, ?_, sheets U, ?_, ?_⟩
    · intro i j hij x hi hj
      apply hU.2 (i - j) (sub_ne_zero.mpr hij) _ hi
      change U (shift h (i - j) (shift h (-i) x))
      rwa [← shift_add, show i - j + -i = -j by omega]
    · intro k a b ha hb he
      obtain ⟨j, rfl⟩ := orbit h he
      by_cases hj : j = 0
      · simp [hj]
      · exfalso
        apply hU.2 j hj _ hb
        change U (shift h j (shift h (-k) b))
        rwa [← shift_add, add_comm j, shift_add]
    · rintro k z ⟨x, hx, rfl⟩
      refine ⟨shift h k x, ?_, shift_q h k x⟩
      change U (shift h (-k) (shift h k x))
      rwa [← shift_add, neg_add_cancel, shift_zero]

def homeoPow (h : Homeo TX TX) (r : ℕ) : Homeo TX TX where
  toFun := iterNat h.toFun r
  invFun := iterNat h.invFun r
  left_inv := by
    intro x
    simpa only [natIter] using (show Function.LeftInverse h.invFun h.toFun from h.left_inv).iterate r x
  right_inv := by
    intro x
    simpa only [natIter] using (show Function.LeftInverse h.toFun h.invFun from h.right_inv).iterate r x
  cont_to := continuousNat _ h.cont_to r
  cont_inv := continuousNat _ h.cont_inv r

theorem shift_pow (h : Homeo TX TX) (r : ℕ) (k : ℤ) (x : X) :
    shift (homeoPow h r) k x = shift h ((r : ℤ) * k) x := by
  have he : perm (homeoPow h r) = perm h ^ r := Equiv.ext fun x => natIter _ _ _
  rw [shift_eq, shift_eq, he, zpow_mul, zpow_natCast]

theorem iter_cov (f : X → X) (g : Y → Y) (p : X → Y) (H : Function.Semiconj p f g)
    (n : ℕ) (x : X) : p (iterNat f n x) = iterNat g n (p x) := by
  simpa only [natIter] using H.iterate_right n x

theorem third : Pillar3InfiniteCyclicCovering := by
  intro X Y TX TY h r hr p hp L hc H
  let b := homeoPow h r
  have hc' (x : Y) : p (L.invFun x) = b.invFun (p x) := by
    have he := congrArg b.invFun (hc (L.invFun x))
    rw [L.right_inv] at he
    exact (he.trans (b.left_inv _)).symm
  have hs (k : ℤ) (x : Y) : p (shift L k x) = shift b k (p x) := by
    cases k with
    | ofNat n => exact iter_cov _ _ _ hc n x
    | negSucc n => exact iter_cov _ _ _ hc' (n + 1) x
  have HL : ProperlyDiscontinuousZ TY L := by
    intro x
    obtain ⟨U, hU, hx⟩ := H (p x)
    refine ⟨fun y => U (p y), ⟨hp U hU.1, ?_⟩, hx⟩
    intro k hk y hy
    change ¬ U (p (shift L k y))
    rw [hs, shift_pow]
    exact hU.2 _ (mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hr)) hk) _ hy
  refine ⟨HL, covering L HL, ?_⟩
  let q := zQuotProj b.toFun b.invFun
  let pb : ZQuot L.toFun L.invFun → ZQuot b.toFun b.invFun :=
    Quot.lift (fun y => q (p y)) (by
      intro a c Hrel
      cases Hrel with
      | step k =>
        change q (p (shift L k c)) = q (p c)
        rw [hs]
        exact shift_q b k (p c))
  exact ⟨pb, fun _ => rfl, fun W hW => hp _ hW⟩

theorem fourth : Pillar4FiniteOrderPeriod := by
  classical
  intro p d _
  have hpow : powNat p d = p ^ d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [powNat, pow_succ', ih]
  intro T Ti hi _ a
  have hmem : a ∈ Function.periodicPts T := by
    rw [Function.injective_iff_periodicPts_eq_univ.mp (Function.LeftInverse.injective hi)]
    exact Set.mem_univ _
  refine ⟨Function.minimalPeriod T a, Function.minimalPeriod_pos_of_mem_periodicPts hmem, ?_, ?_⟩
  · simpa only [Fintype.card_pi_const, Fintype.card_fin, hpow] using
      (Function.minimalPeriod_le_card (f := T) (x := a))
  · rw [natIter]
    exact Function.isPeriodicPt_minimalPeriod T a

end OMA.P_mo_31748

theorem OMA.solution : type_of% @OMA.S_mo_31748.main :=
  ⟨OMA.P_mo_31748.first, OMA.P_mo_31748.second, OMA.P_mo_31748.third, OMA.P_mo_31748.fourth⟩
