import OMAStatements.S_mo_354166
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.ModEq
import Mathlib.Tactic

namespace OMA.Mo354166
open OMA.S_mo_354166

local instance asGroup (C : Grp) : Group C.Carrier where
  mul := C.mul
  one := C.one
  inv := C.inv
  mul_assoc := C.mul_assoc
  one_mul := C.one_mul
  mul_one := C.mul_one
  inv_mul_cancel := C.inv_mul_cancel
  npow n x := OMA.S_mo_354166.npow C x n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  zpow n x := OMA.S_mo_354166.zpow C x n
  zpow_zero' _ := rfl
  zpow_succ' _ _ := rfl
  zpow_neg' _ _ := rfl

variable {C Q : Grp} {g : C.Carrier} {k : Nat}
variable (e : CentralExtData C g k Q)

private theorem centOrder {G : Grp} {x : G.Carrier}
    (h : HasExactOrder G x k) :
    HasExactOrder (centralizerGrp G x) (centGen G x) k := by
  have hn (n : Nat) :
      (npow (centralizerGrp G x) (centGen G x) n).val = npow G x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change G.mul (npow (centralizerGrp G x) (centGen G x) n).val x = _
      rw [ih]
      rfl
  refine ⟨h.1, fun m => ?_⟩
  have hm : (zpow (centralizerGrp G x) (centGen G x) m).val = zpow G x m := by
    cases m with
    | ofNat n => exact hn n
    | negSucc n => exact congrArg G.inv (hn (n+1))
  rw [← h.2 m, ← hm]
  exact ⟨congrArg Subtype.val, fun hh => Subtype.ext hh⟩

private def projection : C.Carrier →* Q.Carrier where
  toFun := e.proj
  map_one' := e.proj_one
  map_mul' := e.proj_mul

private theorem proj_decode (a : Int) (q : Q.Carrier) :
    e.proj (g ^ a * e.sect q) = q := by
  change projection e (g ^ a * e.sect q) = q
  rw [map_mul, map_zpow]
  change e.proj g ^ a * e.proj (e.sect q) = q
  rw [e.proj_gen, e.proj_sect]
  change (1 : Q.Carrier) ^ a * q = q
  simp

private theorem pow_eq (h : HasExactOrder C g k) (a b : Int) :
    g ^ a = g ^ b ↔ a % (k : Int) = b % (k : Int) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
    ← h.2 (a-b)]
  change g ^ a = g ^ b ↔ g ^ (a-b) = 1
  rw [zpow_sub, mul_inv_eq_one]

private theorem fin_mod (a : Fin k) : (a.val : Int) % (k : Int) = a.val :=
  Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.isLt)

private theorem coord_decode (h : HasExactOrder C g k) (a : Int) (q : Q.Carrier) :
    ((e.coord (g ^ a * e.sect q)).val : Int) = a % (k : Int) := by
  have hd := e.decomp (g ^ a * e.sect q)
  rw [proj_decode e] at hd
  change g ^ a * e.sect q =
    g ^ ((e.coord (g ^ a * e.sect q)).val : Int) * e.sect q at hd
  have hh := (pow_eq h _ _).mp (mul_right_cancel hd)
  rw [fin_mod] at hh
  exact hh.symm

private theorem coord_one (h : HasExactOrder C g k) : (e.coord C.one).val = 0 := by
  have hh := coord_decode e h 0 Q.one
  rw [e.sect_one] at hh
  have he : g ^ (0 : Int) * C.one = C.one := mul_one _
  rw [he, Int.zero_emod] at hh
  exact_mod_cast hh

private theorem omega_left (h : HasExactOrder C g k) (q : Q.Carrier) :
    (extCocycle C g k Q e Q.one q).val = 0 := by
  have hh := coord_decode e h 0 q
  have he : g ^ (0 : Int) * e.sect q = e.sect q := by
    rw [zpow_zero, one_mul]
  rw [he, Int.zero_emod] at hh
  unfold extCocycle
  rw [e.sect_one, C.one_mul]
  exact_mod_cast hh

private theorem omega_right (h : HasExactOrder C g k) (q : Q.Carrier) :
    (extCocycle C g k Q e q Q.one).val = 0 := by
  unfold extCocycle
  rw [e.sect_one, C.mul_one]
  simpa only [extCocycle, e.sect_one, C.one_mul] using omega_left e h q

private abbrev om (a b : Q.Carrier) : Int := (extCocycle C g k Q e a b).val

private theorem sect_mul (a b : Q.Carrier) :
    e.sect a * e.sect b = g ^ (om e a b) * e.sect (Q.mul a b) := by
  have hd := e.decomp (C.mul (e.sect a) (e.sect b))
  rw [e.proj_mul, e.proj_sect, e.proj_sect] at hd
  exact hd

private theorem decode_mul (hc : ∀ x : C.Carrier, Commute g x)
    (a b : Int) (q r : Q.Carrier) :
    (g ^ a * e.sect q) * (g ^ b * e.sect r) =
      g ^ (om e q r + a + b) * e.sect (Q.mul q r) := by
  calc
    _ = (g ^ a * g ^ b) * (e.sect q * e.sect r) := by
      rw [mul_assoc, ← mul_assoc (e.sect q), ← ((hc (e.sect q)).zpow_left b).eq,
        mul_assoc (g ^ b), mul_assoc]
    _ = g ^ (om e q r + a + b) * e.sect (Q.mul q r) := by
      rw [sect_mul e, ← mul_assoc, ← zpow_add, ← zpow_add]
      congr 2
      omega

private theorem omega_cocycle (h : HasExactOrder C g k)
    (hc : ∀ x : C.Carrier, Commute g x) (a b c : Q.Carrier) :
    (om e b c + om e a (Q.mul b c)) % (k : Int) =
      (om e (Q.mul a b) c + om e a b) % (k : Int) := by
  have hh := mul_assoc (e.sect a) (e.sect b) (e.sect c)
  have he (q : Q.Carrier) : g ^ (0 : Int) * e.sect q = e.sect q := by
    rw [zpow_zero, one_mul]
  calc
    _ = ((e.coord (e.sect a * (e.sect b * e.sect c))).val : Int) := by
      rw [sect_mul e b c, ← he a, decode_mul e hc, coord_decode e h]
      congr 1
      omega
    _ = ((e.coord ((e.sect a * e.sect b) * e.sect c)).val : Int) :=
      congrArg (fun x : C.Carrier => ((e.coord x).val : Int)) hh.symm
    _ = _ := by
      rw [sect_mul e a b, ← he c, decode_mul e hc, coord_decode e h, add_zero]

private def omegaMap (h : HasExactOrder C g k) (hc : ∀ x : C.Carrier, Commute g x) :
    SSetMap (classifyingSSet Q) (b2ZModSSet k) where
  app _ x :=
    { val := fun i j l hij hjl => extCocycle C g k Q e (x.val i j hij) (x.val j l hjl)
      norm_left := by intro i j hij; rw [x.diag, omega_left e h]
      norm_right := by intro i j hij; rw [x.diag, omega_right e h]
      cocycle := by
        intro i j l r hij hjl hlr
        rw [← x.comp i j l hij hjl, ← x.comp j l r hjl hlr]
        exact_mod_cast omega_cocycle e h hc (x.val i j hij) (x.val j l hjl) (x.val l r hlr) }
  nat _ _ := rfl

private theorem cls_ext {H : Grp} {n : Nat} {x y : ClassifyingSimplex H n}
    (hv : x.val = y.val) : x = y := by
  cases x
  cases y
  cases hv
  rfl

private theorem face_ext {n : Nat} {x y : B2IntSimplex n}
    (hv : x.val = y.val) : x = y := by
  cases x
  cases y
  cases hv
  rfl

private theorem pull_ext {n : Nat} {x y : FiorenzaPullbackSimplex C g k Q e n}
    (hb : x.base = y.base) (hf : x.face = y.face) (he : x.eta = y.eta) : x = y := by
  cases x
  cases y
  cases hb
  cases hf
  cases he
  rfl

private theorem borel_ext {n : Nat} {x y : BorelQuotSimplex C g n}
    (he : x.edge = y.edge) (hf : x.face = y.face) : x = y := by
  cases x
  cases y
  cases he
  cases hf
  rfl

private def toBorel (h : HasExactOrder C g k) (hc : ∀ x : C.Carrier, Commute g x)
    {n : Nat} (x : FiorenzaPullbackSimplex C g k Q e n) : BorelQuotSimplex C g n where
  edge i j hij := g ^ ((x.eta i j hij).val : Int) * e.sect (x.base.val i j hij)
  edge_diag i := by
    rw [x.eta_diag, x.base.diag, e.sect_one]
    exact (one_mul (1 : C.Carrier))
  face := x.face
  compat i j l hij hjl := by
    change (_ * _) * (_ * _) = g ^ (x.face.val i j l hij hjl) * (_ * _)
    rw [decode_mul e hc, x.base.comp, ← mul_assoc, ← zpow_add]
    congr 1
    apply (pow_eq h _ _).mpr
    exact_mod_cast (x.homotopy i j l hij hjl).symm

private theorem decode_self (x : C.Carrier) :
    g ^ ((e.coord x).val : Int) * e.sect (e.proj x) = x :=
  (e.decomp x).symm

private theorem proj_compat {a b c : C.Carrier} {t : Int}
    (ht : a * b = g ^ t * c) : Q.mul (e.proj a) (e.proj b) = e.proj c := by
  rw [← e.proj_mul]
  change e.proj (a * b) = e.proj c
  rw [ht]
  conv_lhs => rw [← decode_self e c, ← mul_assoc, ← zpow_add, proj_decode e]

private def toPull (h : HasExactOrder C g k) (hc : ∀ x : C.Carrier, Commute g x)
    {n : Nat} (x : BorelQuotSimplex C g n) : FiorenzaPullbackSimplex C g k Q e n where
  base :=
    { val := fun i j hij => e.proj (x.edge i j hij)
      diag := by intro i; rw [x.edge_diag, e.proj_one]
      comp := fun i j l hij hjl => proj_compat e (x.compat i j l hij hjl) }
  face := x.face
  eta i j hij := e.coord (x.edge i j hij)
  eta_diag i := by rw [x.edge_diag, coord_one e h]
  homotopy i j l hij hjl := by
    have hh := x.compat i j l hij hjl
    have hp := proj_compat e hh
    change x.edge i j hij * x.edge j l hjl =
      g ^ (x.face.val i j l hij hjl) * x.edge i l (Nat.le_trans hij hjl) at hh
    rw [← decode_self e (x.edge i j hij), ← decode_self e (x.edge j l hjl),
      ← decode_self e (x.edge i l (Nat.le_trans hij hjl)),
      decode_mul e hc, ← mul_assoc, ← zpow_add, hp] at hh
    have hm := (pow_eq h _ _).mp (mul_right_cancel hh)
    exact_mod_cast hm.symm

private def mainIso (h : HasExactOrder C g k) (hc : ∀ x : C.Carrier, Commute g x) :
    SSetIso (fiorenzaPullbackSSet C g k Q e) (borelQuotSSet C g) where
  toMap := { app := fun _ => toBorel e h hc, nat := fun _ _ => rfl }
  invMap := { app := fun _ => toPull e h hc, nat := fun _ _ => rfl }
  left_inv := by
    intro n x
    apply pull_ext e
    · apply cls_ext
      funext i j hij
      exact proj_decode e _ _
    · rfl
    · funext i j hij
      apply Fin.ext
      have hh := coord_decode e h ((x.eta i j hij).val : Int) (x.base.val i j hij)
      rw [fin_mod] at hh
      exact_mod_cast hh
  right_inv := by
    intro n x
    apply borel_ext
    · funext i j hij
      exact (e.decomp (x.edge i j hij)).symm
    · rfl

private def zeroFace (n : Nat) : B2IntSimplex n where
  val _ _ _ _ _ := 0
  norm_left _ _ _ := rfl
  norm_right _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := rfl

private def zeroBorel {n : Nat} (x : ClassifyingSimplex C n) : BorelQuotSimplex C g n where
  edge := x.val
  edge_diag := x.diag
  face := zeroFace n
  compat i j l hij hjl := (x.comp i j l hij hjl).trans (C.one_mul _).symm

private def fiberTo (h : HasExactOrder C g k) (hc : ∀ x : C.Carrier, Commute g x)
    {n : Nat} (x : (fiberOverZeroSSet
      (fiorenzaPullbackSSet C g k Q e) (fiorenzaProjB2Z C g k Q e)).Simplex n) :
    ClassifyingSimplex C n where
  val := (toBorel e h hc x.val).edge
  diag := (toBorel e h hc x.val).edge_diag
  comp i j l hij hjl := by
    have hh := (toBorel e h hc x.val).compat i j l hij hjl
    change C.mul _ _ = C.mul (zpow C g (x.val.face.val i j l hij hjl)) _ at hh
    rw [show x.val.face.val i j l hij hjl = 0 from x.property i j l hij hjl] at hh
    exact hh.trans (C.one_mul _)

private def fiberIso (h : HasExactOrder C g k) (hc : ∀ x : C.Carrier, Commute g x) :
    SSetIso (fiberOverZeroSSet (fiorenzaPullbackSSet C g k Q e) (fiorenzaProjB2Z C g k Q e))
      (classifyingSSet C) where
  toMap := { app := fun _ => fiberTo e h hc, nat := fun _ _ => rfl }
  invMap :=
    { app := fun _ x => ⟨toPull e h hc (zeroBorel x), fun _ _ _ _ _ => rfl⟩
      nat := fun _ _ => rfl }
  left_inv := by
    intro n x
    apply Subtype.ext
    have he : zeroBorel (g := g) (fiberTo e h hc x) = toBorel e h hc x.val := by
      apply borel_ext
      · rfl
      · apply face_ext
        funext i j l hij hjl
        exact (x.property i j l hij hjl).symm
    change toPull e h hc (zeroBorel (fiberTo e h hc x)) = x.val
    rw [he]
    exact (mainIso e h hc).left_inv n x.val
  right_inv := by
    intro n x
    apply cls_ext
    exact congrArg BorelQuotSimplex.edge ((mainIso e h hc).right_inv n (zeroBorel x))

private def isoComp {X Y Z : SSet} (a : SSetIso X Y) (b : SSetIso Y Z) : SSetIso X Z where
  toMap :=
    { app := fun n x => b.toMap.app n (a.toMap.app n x)
      nat := fun f x => by rw [a.toMap.nat, b.toMap.nat] }
  invMap :=
    { app := fun n x => a.invMap.app n (b.invMap.app n x)
      nat := fun f x => by rw [b.invMap.nat, a.invMap.nat] }
  left_inv := fun n x =>
    (congrArg (a.invMap.app n) (b.left_inv n (a.toMap.app n x))).trans (a.left_inv n x)
  right_inv := fun n x =>
    (congrArg (b.toMap.app n) (a.right_inv n (b.invMap.app n x))).trans (b.right_inv n x)

private def idLift (G : Grp) (x : G.Carrier) : (centralizerGrp G G.one).Carrier :=
  ⟨x, (G.one_mul x).trans (G.mul_one x).symm⟩

private theorem idPower (G : Grp) (t : Int) :
    zpow (centralizerGrp G G.one) (centGen G G.one) t = (centralizerGrp G G.one).one := by
  let H := centralizerGrp G G.one
  change (1 : H.Carrier) ^ t = 1
  exact one_zpow t

private def idBorelTo (G : Grp) {n : Nat}
    (x : BorelQuotSimplex (centralizerGrp G G.one) (centGen G G.one) n) :
    ClassifyingSimplex G n × B2IntSimplex n :=
  ⟨{ val := fun i j hij => (x.edge i j hij).val
     diag := fun i => congrArg Subtype.val (x.edge_diag i)
     comp := by
       intro i j l hij hjl
       have hh := x.compat i j l hij hjl
       rw [idPower, (centralizerGrp G G.one).one_mul] at hh
       exact congrArg Subtype.val hh }, x.face⟩

private def idBorelFrom (G : Grp) {n : Nat} (x : ClassifyingSimplex G n × B2IntSimplex n) :
    BorelQuotSimplex (centralizerGrp G G.one) (centGen G G.one) n where
  edge i j hij := idLift G (x.1.val i j hij)
  edge_diag i := Subtype.ext (x.1.diag i)
  face := x.2
  compat i j l hij hjl := by
    rw [idPower, (centralizerGrp G G.one).one_mul]
    exact Subtype.ext (x.1.comp i j l hij hjl)

private def idIso (G : Grp) :
    SSetIso (borelQuotSSet (centralizerGrp G G.one) (centGen G G.one))
      (prodSSet (classifyingSSet G) b2IntSSet) where
  toMap := { app := fun _ => idBorelTo G, nat := fun _ _ => rfl }
  invMap := { app := fun _ => idBorelFrom G, nat := fun _ _ => rfl }
  left_inv := by
    intro n x
    apply borel_ext
    · funext i j hij
      exact Subtype.ext rfl
    · rfl
  right_inv := by
    intro n x
    exact Prod.ext (cls_ext rfl) rfl

private def triVal {n : Nat} (t : Int) (i j l : Fin (n + 1)) : Int :=
  if i.val < j.val ∧ j.val < l.val then t else 0

private def smallFace {n : Nat} (hn : n ≤ 2) (t : Int) : B2IntSimplex n where
  val i j l _ _ := triVal t i j l
  norm_left := by intros; simp [triVal]
  norm_right := by intros; simp [triVal]
  cocycle i j l r hij hjl hlr := by
    have hh : i = j ∨ j = l ∨ l = r := by omega
    rcases hh with h | h | h
    · subst j
      simp [triVal]
    · subst l
      simp [triVal]
    · subst r
      simp [triVal]

private def smallBase {n : Nat} (hn : n ≤ 2) (q : Q.Carrier) : ClassifyingSimplex Q n where
  val i j _ := if i.val = 0 ∧ i.val < j.val then q else Q.one
  diag := by intros; simp
  comp i j l hij hjl := by
    by_cases h : i = j
    · subst j
      simp [Q.one_mul]
    by_cases h' : j = l
    · subst l
      simp [Q.mul_one]
    have hi : i.val = 0 := by omega
    have hj : j.val ≠ 0 := by omega
    have hij' : i.val < j.val := by omega
    have hil' : i.val < l.val := by omega
    change Q.mul (if i.val = 0 ∧ i.val < j.val then q else Q.one)
      (if j.val = 0 ∧ j.val < l.val then q else Q.one) =
      (if i.val = 0 ∧ i.val < l.val then q else Q.one)
    rw [if_pos ⟨hi, hij'⟩, if_neg (fun h => hj h.1), if_pos ⟨hi, hil'⟩, Q.mul_one]

private def smallEta {n : Nat} (z a b : Fin k) (i j : Fin (n + 1)) : Fin k :=
  if i.val = 0 ∧ j.val = 1 then a else if i.val = 0 ∧ j.val = 2 then b else z

private def smallPull (h : HasExactOrder C g k) {n : Nat} (hn : n ≤ 2)
    (q : Q.Carrier) (a b : Fin k) (t : Int)
    (ht : (t + (b.val : Int)) % (k : Int) = (a.val : Int) % (k : Int)) :
    FiorenzaPullbackSimplex C g k Q e n where
  base := smallBase hn q
  face := smallFace hn t
  eta i j _ := smallEta (e.coord C.one) a b i j
  eta_diag i := by
    unfold smallEta
    rw [if_neg (by omega), if_neg (by omega), coord_one e h]
  homotopy i j l hij hjl := by
    change (triVal t i j l + ((smallEta (e.coord C.one) a b i l).val : Int)) % (k : Int) =
      (((extCocycle C g k Q e ((smallBase hn q).val i j hij) ((smallBase hn q).val j l hjl)).val +
          (smallEta (e.coord C.one) a b i j).val + (smallEta (e.coord C.one) a b j l).val : Nat) : Int) %
        (k : Int)
    by_cases hh : i = j
    · subst j
      have hz : smallEta (e.coord C.one) a b i i = e.coord C.one := by
        unfold smallEta
        rw [if_neg (by omega), if_neg (by omega)]
      rw [(smallBase hn q).diag, omega_left e h, hz, coord_one e h]
      simp [triVal]
    by_cases hh' : j = l
    · subst l
      have hz : smallEta (e.coord C.one) a b j j = e.coord C.one := by
        unfold smallEta
        rw [if_neg (by omega), if_neg (by omega)]
      rw [(smallBase hn q).diag, omega_right e h, hz, coord_one e h]
      simp [triVal]
    have hi : i.val = 0 := by omega
    have hj : j.val = 1 := by omega
    have hl : l.val = 2 := by omega
    have hb : (smallBase hn q).val i j hij = q := by
      change (if i.val = 0 ∧ i.val < j.val then q else Q.one) = q
      rw [if_pos ⟨hi, by omega⟩]
    have hb' : (smallBase hn q).val j l hjl = Q.one := by
      change (if j.val = 0 ∧ j.val < l.val then q else Q.one) = Q.one
      rw [if_neg (by omega)]
    rw [hb, hb']
    simpa [triVal, smallEta, hi, hj, hl, omega_right e h, coord_one e h] using ht

private theorem reachOne (h : HasExactOrder C g k) (q : Q.Carrier) :
    ∃ x : FiorenzaPullbackSimplex C g k Q e 1,
      x.base.val 0 1 (Nat.zero_le _) = q := by
  let z := e.coord C.one
  exact ⟨smallPull e h (by decide) q z z 0 (by rw [zero_add]), rfl⟩

private theorem relateOne (h : HasExactOrder C g k)
    (x y : FiorenzaPullbackSimplex C g k Q e 1) :
    RelHomotopic1 C g k Q e x y ↔
      x.base.val 0 1 (Nat.zero_le _) = y.base.val 0 1 (Nat.zero_le _) := by
  constructor
  · rintro ⟨s, hx, _, hy, _, ho, _⟩
    have hh := s.base.comp 0 1 2 (Nat.zero_le _) (Nat.le_succ _)
    rwa [hx, ho, Q.mul_one, hy] at hh
  · intro hh
    let a := x.eta 0 1 (Nat.zero_le _)
    let b := y.eta 0 1 (Nat.zero_le _)
    have ht : (((a.val : Int) - b.val) + b.val) % (k : Int) = (a.val : Int) % (k : Int) := by
      rw [sub_add_cancel]
    refine ⟨smallPull e h (by decide) (x.base.val 0 1 (Nat.zero_le _)) a b
      ((a.val : Int) - b.val) ht, rfl, rfl, hh, rfl, rfl, ?_⟩
    exact coord_one e h

private def apex (s : Spherical2Simplex C g k Q e) : Int :=
  s.val.face.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _)

private theorem apex_ext {s s' : Spherical2Simplex C g k Q e}
    (ht : apex e s = apex e s') : s = s' := by
  apply Subtype.ext
  apply pull_ext e
  · apply cls_ext
    funext i j hij
    exact (s.property.1 i j hij).trans (s'.property.1 i j hij).symm
  · apply face_ext
    funext i j l hij hjl
    by_cases h : i = j
    · subst j
      rw [s.val.face.norm_left, s'.val.face.norm_left]
    by_cases h' : j = l
    · subst l
      rw [s.val.face.norm_right, s'.val.face.norm_right]
    have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
    have hj : j = 1 := Fin.ext (by change j.val = 1; omega)
    have hl : l = 2 := Fin.ext (by change l.val = 2; omega)
    subst i
    subst j
    subst l
    exact ht
  · funext i j hij
    exact Fin.ext ((s.property.2 i j hij).trans (s'.property.2 i j hij).symm)

private theorem apex_mod (h : HasExactOrder C g k) (s : Spherical2Simplex C g k Q e) :
    apex e s % (k : Int) = 0 := by
  have hh := s.val.homotopy 0 1 2 (Nat.zero_le _) (Nat.le_succ _)
  rw [s.property.1, s.property.1, s.property.2, s.property.2, s.property.2,
    omega_left e h] at hh
  simpa [apex] using hh

private def sphere (h : HasExactOrder C g k) (m : Int) : Spherical2Simplex C g k Q e := by
  let z := e.coord C.one
  have hz : z.val = 0 := coord_one e h
  have hm : ((k : Int) * m) % (k : Int) = 0 :=
    Int.dvd_iff_emod_eq_zero.mp ⟨m, rfl⟩
  have ht : ((k : Int) * m + (z.val : Int)) % (k : Int) = (z.val : Int) % (k : Int) := by
    simpa [hz] using hm
  refine ⟨smallPull e h (by decide) Q.one z z ((k : Int) * m) ht, ?_, ?_⟩
  · intro i j hij
    change (if i.val = 0 ∧ i.val < j.val then Q.one else Q.one) = Q.one
    split <;> rfl
  · intro i j hij
    change (smallEta z z z i j).val = 0
    simp [smallEta, hz]

private theorem sphere_apex (h : HasExactOrder C g k) (m : Int) :
    apex e (sphere e h m) = (k : Int) * m := rfl

private theorem apex_div (h : HasExactOrder C g k) (s : Spherical2Simplex C g k Q e) :
    apex e s = (k : Int) * (apex e s / (k : Int)) := by
  have hh := Int.emod_add_mul_ediv (apex e s) (k : Int)
  rwa [apex_mod e h, zero_add, eq_comm] at hh

private theorem centComm (G : Grp) (g : G.Carrier)
    (x : (centralizerGrp G g).Carrier) : Commute (centGen G g) x :=
  Subtype.ext x.property

end OMA.Mo354166

open OMA.S_mo_354166 OMA.Mo354166

theorem OMA.solution : type_of% @OMA.S_mo_354166.main := by
  intro G g k Q hord e
  have h := centOrder hord
  have hc := centComm G g
  refine ⟨⟨omegaMap e h hc, fun _ _ _ _ _ _ _ => rfl⟩,
    ⟨mainIso e h hc, fun _ _ => rfl⟩, ⟨fiberIso e h hc⟩, ?_,
    ⟨reachOne e h, relateOne e h⟩, ?_⟩
  · intro hg
    subst g
    exact ⟨isoComp (mainIso e h hc) (idIso G)⟩
  · refine ⟨fun s => apex e s / (k : Int), sphere e h, ?_, ?_, apex_div e h⟩
    · intro s
      apply apex_ext e
      rw [sphere_apex, ← apex_div e h]
    · intro m
      change apex e (sphere e h m) / (k : Int) = m
      rw [sphere_apex, Int.mul_ediv_cancel_left]
      have hk := h.1
      omega
