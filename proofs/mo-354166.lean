import OMAStatements.S_mo_354166
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Data.Int.ModEq

/- Crux:
For every C : Grp, g : C.Carrier, k : Nat, Q : Grp,
ext : CentralExtData C g k Q, with HasExactOrder C g k and
(∀ x : C.Carrier, C.mul g x = C.mul x g), for every p q : Q.Carrier
and a b c t : Int, write q4 u e = C.mul (zpow C g e) (ext.sect u).
Then C.mul (q4 p a) (q4 q b) =
  C.mul (zpow C g t) (q4 (Q.mul p q) c) if and only if
  (t + c) % (k : Int) = ((extCocycle C g k Q ext p q).val + a + b) % (k : Int).
-/

open OMA.S_mo_354166

namespace OMA.Mo354166

private abbrev q0 (H : Grp) : Group H.Carrier where
  mul := H.mul
  one := H.one
  inv := H.inv
  mul_assoc := H.mul_assoc
  one_mul := H.one_mul
  mul_one := H.mul_one
  inv_mul_cancel := H.inv_mul_cancel
  npow n x := npow H x n
  zpow n x := zpow H x n

private theorem q1 (H : Grp) (g : H.Carrier) (a b : Int) :
    zpow H g (a + b) = H.mul (zpow H g a) (zpow H g b) := by
  letI := q0 H
  exact zpow_add g a b

private theorem q2 (H : Grp) (g x : H.Carrier) (a : Int)
    (hx : H.mul g x = H.mul x g) :
    H.mul (zpow H g a) x = H.mul x (zpow H g a) := by
  letI := q0 H
  have h : Commute g x := hx
  exact h.zpow_left a

private theorem q3 (H : Grp) (g : H.Carrier) (k : Nat)
    (h : HasExactOrder H g k) (a b : Int) :
    zpow H g a = zpow H g b ↔ a % (k : Int) = b % (k : Int) := by
  have hcancel : zpow H g a = zpow H g b ↔ zpow H g (b - a) = H.one := by
    rw [sub_eq_add_neg, q1]
    have hinv : H.mul (zpow H g a) (zpow H g (-a)) = H.one := by
      rw [← q1, add_neg_cancel]
      rfl
    constructor
    · intro hab
      rw [← hab, hinv]
    · intro hz
      have he := congrArg (fun w => H.mul w (zpow H g a)) hz
      have hrev : H.mul (zpow H g (-a)) (zpow H g a) = H.one := by
        rw [← q1, neg_add_cancel]
        rfl
      simpa only [H.mul_assoc, hrev, H.mul_one, H.one_mul] using he.symm
  change _ ↔ a ≡ b [ZMOD (k : Int)]
  rw [hcancel, h.2, Int.modEq_iff_dvd]

section Extension

variable {C : Grp} {g : C.Carrier} {k : Nat} {Q : Grp}
variable (ext : CentralExtData C g k Q)

private def q4 (q : Q.Carrier) (a : Int) : C.Carrier :=
  C.mul (zpow C g a) (ext.sect q)

private theorem q5 (a : Int) : ext.proj (zpow C g a) = Q.one := by
  letI := q0 C
  letI := q0 Q
  let f : C.Carrier →* Q.Carrier :=
    { toFun := ext.proj, map_one' := ext.proj_one, map_mul' := ext.proj_mul }
  change f (g ^ a) = 1
  rw [map_zpow, show f g = 1 from ext.proj_gen, one_zpow]

private theorem q6 (q : Q.Carrier) (a : Int) : ext.proj (q4 ext q a) = q := by
  rw [q4, ext.proj_mul, q5, ext.proj_sect, Q.one_mul]

private theorem q7 (q : Q.Carrier) : q4 ext q 0 = ext.sect q :=
  C.one_mul _

private theorem q8 (q : Q.Carrier) (a b : Int) :
    C.mul (zpow C g a) (q4 ext q b) = q4 ext q (a + b) := by
  rw [q4, q4, q1, C.mul_assoc]

private theorem q9 (p q : Q.Carrier) :
    C.mul (ext.sect p) (ext.sect q) =
      q4 ext (Q.mul p q) (extCocycle C g k Q ext p q).val := by
  have h := ext.decomp (C.mul (ext.sect p) (ext.sect q))
  rw [ext.proj_mul, ext.proj_sect, ext.proj_sect] at h
  exact h

private theorem q10 (central : ∀ x, C.mul g x = C.mul x g)
    (p q : Q.Carrier) (a b : Int) :
    C.mul (q4 ext p a) (q4 ext q b) =
      q4 ext (Q.mul p q) ((extCocycle C g k Q ext p q).val + a + b) := by
  calc
    _ = C.mul (zpow C g (a + b)) (C.mul (ext.sect p) (ext.sect q)) := by
      simp only [q4, q1, C.mul_assoc]
      rw [← C.mul_assoc (ext.sect p), ← q2 C g _ b (central _), C.mul_assoc]
    _ = _ := by
      rw [q9 ext, q8 ext]
      congr 1
      omega

private theorem q11 (hord : HasExactOrder C g k) (q : Q.Carrier) (a b : Int) :
    q4 ext q a = q4 ext q b ↔ a % (k : Int) = b % (k : Int) := by
  rw [← q3 C g k hord]
  constructor
  · intro h
    have hh := congrArg (fun w => C.mul w (C.inv (ext.sect q))) h
    simpa only [q4, C.mul_assoc, C.mul_inv_cancel, C.mul_one] using hh
  · exact congrArg (fun w => C.mul w (ext.sect q))

private theorem q12 (hord : HasExactOrder C g k)
    (central : ∀ x, C.mul g x = C.mul x g)
    (p q : Q.Carrier) (a b c t : Int) :
    C.mul (q4 ext p a) (q4 ext q b) =
        C.mul (zpow C g t) (q4 ext (Q.mul p q) c) ↔
      (t + c) % (k : Int) = ((extCocycle C g k Q ext p q).val + a + b) % (k : Int) := by
  rw [q10 ext central, q8 ext, q11 ext hord, eq_comm]

private theorem q13 (hord : HasExactOrder C g k) (q : Q.Carrier) (a : Fin k) :
    ext.coord (q4 ext q a.val) = a := by
  have h := ext.decomp (q4 ext q a.val)
  rw [q6 ext] at h
  change q4 ext q a.val = q4 ext q (ext.coord (q4 ext q a.val)).val at h
  have hm := (q11 ext hord q _ _).mp h
  rw [← Int.natCast_mod, ← Int.natCast_mod, Nat.mod_eq_of_lt a.isLt,
    Nat.mod_eq_of_lt (ext.coord _).isLt] at hm
  exact (Fin.ext (Int.ofNat_inj.mp hm)).symm

private theorem q14 (hord : HasExactOrder C g k) : (ext.coord C.one).val = 0 := by
  have h := q13 ext hord Q.one ⟨0, hord.1⟩
  rw [show q4 ext Q.one ((⟨0, hord.1⟩ : Fin k).val : Int) = C.one from
    (q7 ext Q.one).trans ext.sect_one] at h
  exact congrArg Fin.val h

private theorem q15 (hord : HasExactOrder C g k) (q : Q.Carrier) :
    (extCocycle C g k Q ext Q.one q).val = 0 := by
  unfold extCocycle
  rw [ext.sect_one, C.one_mul]
  have h := q13 ext hord q ⟨0, hord.1⟩
  rw [show q4 ext q ((⟨0, hord.1⟩ : Fin k).val : Int) = ext.sect q from q7 ext q] at h
  exact congrArg Fin.val h

private theorem q16 (hord : HasExactOrder C g k) (q : Q.Carrier) :
    (extCocycle C g k Q ext q Q.one).val = 0 := by
  simpa only [extCocycle, ext.sect_one, C.one_mul, C.mul_one] using q15 ext hord q

private theorem q17 (hord : HasExactOrder C g k)
    (central : ∀ x, C.mul g x = C.mul x g) (p q r : Q.Carrier) :
    ((extCocycle C g k Q ext q r).val + (extCocycle C g k Q ext p (Q.mul q r)).val) % k =
    ((extCocycle C g k Q ext (Q.mul p q) r).val + (extCocycle C g k Q ext p q).val) % k := by
  let w := extCocycle C g k Q ext
  have h₁ : C.mul (q4 ext p 0) (C.mul (q4 ext q 0) (q4 ext r 0)) =
      q4 ext (Q.mul p (Q.mul q r)) ((w q r).val + (w p (Q.mul q r)).val : Int) := by
    rw [q10 ext central q r, q10 ext central]
    simp only [w, add_zero, zero_add, add_comm]
  have h₂ : C.mul (C.mul (q4 ext p 0) (q4 ext q 0)) (q4 ext r 0) =
      q4 ext (Q.mul p (Q.mul q r)) ((w (Q.mul p q) r).val + (w p q).val : Int) := by
    rw [q10 ext central p q, q10 ext central, Q.mul_assoc]
    simp only [w, add_zero]
  have h := h₁.symm.trans ((C.mul_assoc _ _ _).symm.trans h₂)
  apply Int.ofNat_inj.mp
  simpa only [Int.natCast_mod, Int.natCast_add] using
    (q11 ext hord _ _ _).mp h

private def q18 (hord : HasExactOrder C g k) (central : ∀ x, C.mul g x = C.mul x g) :
    SSetMap (classifyingSSet Q) (b2ZModSSet k) where
  app _ x :=
    { val := fun i j l hij hjl => extCocycle C g k Q ext (x.val i j hij) (x.val j l hjl)
      norm_left := fun i j hij => by rw [x.diag]; exact q15 ext hord (x.val i j hij)
      norm_right := fun i j hij => by rw [x.diag]; exact q16 ext hord (x.val i j hij)
      cocycle := fun i j l r hij hjl hlr => by
        rw [← x.comp i j l hij hjl, ← x.comp j l r hjl hlr]
        exact q17 ext hord central _ _ _ }
  nat _ _ := rfl

private def q19 (hord : HasExactOrder C g k) (central : ∀ x, C.mul g x = C.mul x g)
    {n : Nat} (x : FiorenzaPullbackSimplex C g k Q ext n) : BorelQuotSimplex C g n where
  edge i j hij := q4 ext (x.base.val i j hij) (x.eta i j hij).val
  edge_diag i := by
    rw [x.base.diag, x.eta_diag]
    exact (q7 ext Q.one).trans ext.sect_one
  face := x.face
  compat i j l hij hjl := by
    rw [← x.base.comp i j l hij hjl]
    apply (q12 ext hord central _ _ _ _ _ _).mpr
    simpa only [Int.natCast_add] using x.homotopy i j l hij hjl

private theorem q20 {n : Nat} (x : BorelQuotSimplex C g n)
    (i j l : Fin (n + 1)) (hij : i ≤ j) (hjl : j ≤ l) :
    Q.mul (ext.proj (x.edge i j hij)) (ext.proj (x.edge j l hjl)) =
      ext.proj (x.edge i l (Nat.le_trans hij hjl)) := by
  have h := congrArg ext.proj (x.compat i j l hij hjl)
  simpa only [ext.proj_mul, q5 ext, Q.one_mul] using h

private def q21 (hord : HasExactOrder C g k) (central : ∀ x, C.mul g x = C.mul x g)
    {n : Nat} (x : BorelQuotSimplex C g n) : FiorenzaPullbackSimplex C g k Q ext n where
  base :=
    { val := fun i j hij => ext.proj (x.edge i j hij)
      diag := fun i => by rw [x.edge_diag, ext.proj_one]
      comp := q20 ext x }
  face := x.face
  eta i j hij := ext.coord (x.edge i j hij)
  eta_diag i := by rw [x.edge_diag]; exact q14 ext hord
  homotopy i j l hij hjl := by
    let a := x.edge i j hij
    let b := x.edge j l hjl
    let c := x.edge i l (Nat.le_trans hij hjl)
    have hproj : Q.mul (ext.proj a) (ext.proj b) = ext.proj c := q20 ext x i j l hij hjl
    have hcomp :
        C.mul (q4 ext (ext.proj a) (ext.coord a).val) (q4 ext (ext.proj b) (ext.coord b).val) =
          C.mul (zpow C g (x.face.val i j l hij hjl))
            (q4 ext (Q.mul (ext.proj a) (ext.proj b)) (ext.coord c).val) := by
      rw [hproj, q4, q4, q4, ← ext.decomp a, ← ext.decomp b, ← ext.decomp c]
      exact x.compat i j l hij hjl
    simpa only [Int.natCast_add] using (q12 ext hord central _ _ _ _ _ _).mp hcomp

private theorem q22 {H : Grp} {n : Nat} {x y : ClassifyingSimplex H n}
    (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem q23 {n : Nat} {x y : B2IntSimplex n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem q24 {n : Nat} {x y : BorelQuotSimplex C g n}
    (he : x.edge = y.edge) (hf : x.face = y.face) : x = y := by
  cases x
  cases y
  cases he
  cases hf
  rfl

private theorem q25 {n : Nat} {x y : FiorenzaPullbackSimplex C g k Q ext n}
    (hb : x.base = y.base) (hf : x.face = y.face) (he : x.eta = y.eta) : x = y := by
  cases x
  cases y
  cases hb
  cases hf
  cases he
  rfl

private def q26 (hord : HasExactOrder C g k) (central : ∀ x, C.mul g x = C.mul x g) :
    SSetIso (fiorenzaPullbackSSet C g k Q ext) (borelQuotSSet C g) where
  toMap := ⟨fun _ => q19 ext hord central, fun _ _ => rfl⟩
  invMap := ⟨fun _ => q21 ext hord central, fun _ _ => rfl⟩
  left_inv _ x := by
    apply q25 ext
    · apply q22
      funext i j hij
      exact q6 ext _ _
    · rfl
    · funext i j hij
      exact q13 ext hord _ _
  right_inv _ x := by
    apply q24
    · funext i j hij
      exact (ext.decomp (x.edge i j hij)).symm
    · rfl

private def q27 (n : Nat) : B2IntSimplex n where
  val _ _ _ _ _ := 0
  norm_left _ _ _ := rfl
  norm_right _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := rfl

private def q28 {n : Nat} (x : BorelQuotSimplex C g n)
    (flat : ∀ i j l hij hjl, x.face.val i j l hij hjl = 0) : ClassifyingSimplex C n where
  val := x.edge
  diag := x.edge_diag
  comp i j l hij hjl := by
    simpa only [flat i j l hij hjl, zpow, npow, C.one_mul] using x.compat i j l hij hjl

private def q29 {n : Nat} (x : ClassifyingSimplex C n) : BorelQuotSimplex C g n where
  edge := x.val
  edge_diag := x.diag
  face := q27 n
  compat i j l hij hjl := by
    change _ = C.mul C.one _
    rw [C.one_mul]
    exact x.comp i j l hij hjl

private def q30 (hord : HasExactOrder C g k) (central : ∀ x, C.mul g x = C.mul x g) :
    SSetIso
      (fiberOverZeroSSet (fiorenzaPullbackSSet C g k Q ext) (fiorenzaProjB2Z C g k Q ext))
      (classifyingSSet C) where
  toMap :=
    { app := fun _ x => q28 (q19 ext hord central x.1) x.2
      nat := fun _ _ => rfl }
  invMap :=
    { app := fun _ x => ⟨q21 ext hord central (q29 x), fun _ _ _ _ _ => rfl⟩
      nat := fun _ _ => Subtype.ext rfl }
  left_inv n x := by
    apply Subtype.ext
    have h : q29 (q28 (q19 ext hord central x.1) x.2) =
        q19 ext hord central x.1 := by
      apply q24
      · rfl
      · apply q23
        funext i j l hij hjl
        exact (x.2 i j l hij hjl).symm
    change q21 ext hord central _ = x.1
    rw [h]
    exact (q26 ext hord central).left_inv n x.1
  right_inv n x := by
    have h := (q26 ext hord central).right_inv n (q29 (g := g) x)
    apply q22
    exact congrArg BorelQuotSimplex.edge h

end Extension

private theorem q31 (G : Grp) (g : G.Carrier) (a : Int) :
    (zpow (centralizerGrp G g) (centGen G g) a).val = zpow G g a := by
  letI := q0 (centralizerGrp G g)
  letI := q0 G
  let f : (centralizerGrp G g).Carrier →* G.Carrier :=
    { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact map_zpow f (centGen G g) a

private theorem q32 (G : Grp) (g : G.Carrier) (k : Nat)
    (hord : HasExactOrder G g k) : HasExactOrder (centralizerGrp G g) (centGen G g) k := by
  refine ⟨hord.1, fun a => ?_⟩
  rw [← hord.2 a, ← q31 G g a]
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

private theorem q33 (G : Grp) (g : G.Carrier) (x : (centralizerGrp G g).Carrier) :
    (centralizerGrp G g).mul (centGen G g) x = (centralizerGrp G g).mul x (centGen G g) :=
  Subtype.ext x.2

private def q34 {X Y Z : SSet} (a : SSetIso X Y) (b : SSetIso Y Z) : SSetIso X Z where
  toMap :=
    { app := fun n x => b.toMap.app n (a.toMap.app n x)
      nat := fun f x => by rw [a.toMap.nat, b.toMap.nat] }
  invMap :=
    { app := fun n x => a.invMap.app n (b.invMap.app n x)
      nat := fun f x => by rw [b.invMap.nat, a.invMap.nat] }
  left_inv n x := by dsimp; rw [b.left_inv, a.left_inv]
  right_inv n x := by dsimp; rw [a.right_inv, b.right_inv]

private theorem q35 (G : Grp) (a : Int) :
    zpow (centralizerGrp G G.one) (centGen G G.one) a = (centralizerGrp G G.one).one := by
  apply Subtype.ext
  change (zpow (centralizerGrp G G.one) (centGen G G.one) a).val = G.one
  rw [q31 G G.one a]
  letI := q0 G
  exact one_zpow a

private def q36 {G : Grp} {n : Nat}
    (x : BorelQuotSimplex (centralizerGrp G G.one) (centGen G G.one) n) :
    ClassifyingSimplex G n where
  val i j hij := (x.edge i j hij).val
  diag i := congrArg Subtype.val (x.edge_diag i)
  comp i j l hij hjl := by
    have h := x.compat i j l hij hjl
    rw [q35 G, (centralizerGrp G G.one).one_mul] at h
    exact congrArg Subtype.val h

private def q37 {G : Grp} {n : Nat} (x : ClassifyingSimplex G n) (u : B2IntSimplex n) :
    BorelQuotSimplex (centralizerGrp G G.one) (centGen G G.one) n where
  edge i j hij := ⟨x.val i j hij, by rw [G.one_mul, G.mul_one]⟩
  edge_diag i := Subtype.ext (x.diag i)
  face := u
  compat i j l hij hjl := by
    rw [q35 G]
    apply Subtype.ext
    change G.mul (x.val i j hij) (x.val j l hjl) = G.mul G.one (x.val i l _)
    rw [G.one_mul]
    exact x.comp i j l hij hjl

private def q38 (G : Grp) :
    SSetIso (borelQuotSSet (centralizerGrp G G.one) (centGen G G.one))
      (prodSSet (classifyingSSet G) b2IntSSet) where
  toMap := ⟨fun _ x => (q36 x, x.face), fun _ _ => rfl⟩
  invMap := ⟨fun _ x => q37 x.1 x.2, fun _ _ => rfl⟩
  left_inv _ x := by
    apply q24
    · funext i j hij
      exact Subtype.ext rfl
    · rfl
  right_inv _ x := by
    apply Prod.ext
    · exact q22 rfl
    · rfl

section LowDimensions

variable {C : Grp} {g : C.Carrier} {k : Nat} {Q : Grp}
variable (ext : CentralExtData C g k Q) (hord : HasExactOrder C g k)

private def q39 {n : Nat} (base : ClassifyingSimplex Q n) (u : B2IntSimplex n)
    (eta : ∀ (i j : Fin (n + 1)), i ≤ j → Fin k)
    (diag : ∀ i, (eta i i (Nat.le_refl _)).val = 0)
    (strict : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l), i ≠ j → j ≠ l →
      (u.val i j l hij hjl + (eta i l (Nat.le_trans hij hjl)).val) % (k : Int) =
        (((extCocycle C g k Q ext (base.val i j hij) (base.val j l hjl)).val +
          (eta i j hij).val + (eta j l hjl).val : Nat) : Int) % (k : Int)) :
    FiorenzaPullbackSimplex C g k Q ext n where
  base := base
  face := u
  eta := eta
  eta_diag := diag
  homotopy i j l hij hjl := by
    by_cases he : i = j
    · subst j
      rw [u.norm_left, base.diag, diag, q15 ext hord]
      simp
    by_cases hf : j = l
    · subst l
      rw [u.norm_right, base.diag, diag, q16 ext hord]
      simp
    exact strict i j l hij hjl he hf

private theorem q40 {n : Nat} {i j : Fin n} (h : i ≤ j) (hne : i ≠ j) : i.val < j.val :=
  Nat.lt_of_le_of_ne h (fun he => hne (Fin.ext he))

private theorem q41 {i j l : Fin (2 + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    (he : i ≠ j) (hf : j ≠ l) : i = 0 ∧ j = 1 ∧ l = 2 := by
  have h₁ := q40 hij he
  have h₂ := q40 hjl hf
  have h₃ := l.isLt
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · change i.val = 0
    omega
  · change j.val = 1
    omega
  · change l.val = 2
    omega

private def q42 (H : Grp) {n : Nat} (v : Fin (n + 1) → H.Carrier) :
    ClassifyingSimplex H n where
  val i j _ := H.mul (H.inv (v i)) (v j)
  diag i := H.inv_mul_cancel (v i)
  comp i j l _ _ := by
    rw [H.mul_assoc, ← H.mul_assoc (v j), H.mul_inv_cancel, H.one_mul]

private def q43 (H : Grp) {n : Nat} (q : H.Carrier) : ClassifyingSimplex H n :=
  q42 H (fun i => if i = 0 then H.one else q)

private theorem q44 (H : Grp) {n : Nat} (q : H.Carrier)
    {j : Fin (n + 1)} (hj : j ≠ 0) (h : 0 ≤ j) :
    (q43 H q).val 0 j h = q := by
  have hinv : H.inv H.one = H.one := (H.mul_one _).symm.trans (H.inv_mul_cancel _)
  simp only [q43, q42, if_pos rfl, if_neg hj, if_true, hinv, H.one_mul]

private theorem q45 (H : Grp) {n : Nat} (q : H.Carrier)
    {i j : Fin (n + 1)} (hi : i ≠ 0) (hj : j ≠ 0) (h : i ≤ j) :
    (q43 H q).val i j h = H.one := by
  simp only [q43, q42, if_neg hi, if_neg hj, H.inv_mul_cancel]

private def q46 (t : Int) : B2IntSimplex 2 := by
  let e (i j : Fin (2 + 1)) : Int := if i = 0 ∧ j = 1 then t else 0
  have diag (i : Fin (2 + 1)) : e i i = 0 := by
    by_cases hi : i = 0 <;> simp [e, hi]
  exact
    { val := fun i j l _ _ => e i j + e j l - e i l
      norm_left := fun i j _ => by rw [diag]; omega
      norm_right := fun i j _ => by rw [diag]; omega
      cocycle := fun _ _ _ _ _ _ _ => by omega }

private theorem q47 (t : Int) :
    (q46 t).val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) = t := by
  simp [q46]

private theorem q48 (u v : B2IntSimplex 2)
    (h : u.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) =
      v.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _)) : u = v := by
  apply q23
  funext i j l hij hjl
  by_cases he : i = j
  · subst j
    rw [u.norm_left, v.norm_left]
  by_cases hf : j = l
  · subst l
    rw [u.norm_right, v.norm_right]
  obtain ⟨rfl, rfl, rfl⟩ := q41 hij hjl he hf
  exact h

include hord in
private theorem q49 (q : Q.Carrier) :
    ∃ x : FiorenzaPullbackSimplex C g k Q ext 1, x.base.val 0 1 (Nat.zero_le _) = q := by
  let x := q39 ext hord (q43 Q q) (q27 1)
    (fun _ _ _ => ⟨0, hord.1⟩) (fun _ => rfl) (by
      intro i j l hij hjl he hf
      have h₁ := q40 hij he
      have h₂ := q40 hjl hf
      have h₃ := l.isLt
      omega)
  exact ⟨x, q44 Q q (by decide) _⟩

include hord in
private theorem q50 (x y : FiorenzaPullbackSimplex C g k Q ext 1) :
    RelHomotopic1 C g k Q ext x y ↔ x.base.val 0 1 (Nat.zero_le _) = y.base.val 0 1 (Nat.zero_le _) := by
  constructor
  · rintro ⟨s, ha, _, hb, _, hc, _⟩
    have h := s.base.comp 0 1 2 (Nat.zero_le _) (Nat.le_succ _)
    rw [ha, hb, hc, Q.mul_one] at h
    exact h
  · intro h
    let p := x.base.val 0 1 (Nat.zero_le _)
    let a := x.eta 0 1 (Nat.zero_le _)
    let b := y.eta 0 1 (Nat.zero_le _)
    let z : Fin k := ⟨0, hord.1⟩
    let e (i j : Fin (2 + 1)) (_ : i ≤ j) :=
      if i = 0 then if j = 1 then a else if j = 2 then b else z else z
    let t : Int := (a.val : Int) - b.val
    let s := q39 ext hord (q43 Q p) (q46 t) e
      (by intro i; by_cases hi : i = 0 <;> simp [e, hi, z]) (by
        intro i j l hij hjl he hf
        obtain ⟨rfl, rfl, rfl⟩ := q41 hij hjl he hf
        rw [q47, q45 Q p (i := 1) (j := 2) (by decide) (by decide),
          q16 ext hord]
        simp [e, z, t])
    exact ⟨s, q44 Q p (by decide) _, rfl,
      (q44 Q p (by decide) _).trans h, rfl,
      q45 Q p (by decide) (by decide) _, rfl⟩

private def q51 (s : Spherical2Simplex C g k Q ext) : Int :=
  s.1.face.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _)

include hord in
private theorem q52 (s : Spherical2Simplex C g k Q ext) :
    (k : Int) ∣ q51 ext s := by
  apply Int.dvd_of_emod_eq_zero
  have h := s.1.homotopy 0 1 2 (Nat.zero_le _) (Nat.le_succ _)
  simpa only [q51, s.2.1, s.2.2, q15 ext hord, Nat.zero_add,
    Int.natCast_zero, add_zero, Int.zero_emod] using h

private def q53 (m : Int) : Spherical2Simplex C g k Q ext := by
  let z : Fin k := ⟨0, hord.1⟩
  let base : ClassifyingSimplex Q 2 :=
    { val := fun _ _ _ => Q.one
      diag := fun _ => rfl
      comp := fun _ _ _ _ _ => Q.one_mul Q.one }
  let s := q39 ext hord base (q46 ((k : Int) * m))
    (fun _ _ _ => z) (fun _ => rfl) (by
      intro i j l hij hjl he hf
      obtain ⟨rfl, rfl, rfl⟩ := q41 hij hjl he hf
      have hm : ((k : Int) * m) % (k : Int) = 0 := Int.emod_eq_zero_of_dvd ⟨m, rfl⟩
      simpa [base, z, q47, q15 ext hord] using hm)
  exact ⟨s, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

include hord in
private theorem q54 :
    ∃ (toInt : Spherical2Simplex C g k Q ext → Int)
      (ofInt : Int → Spherical2Simplex C g k Q ext),
      (∀ s, ofInt (toInt s) = s) ∧ (∀ m, toInt (ofInt m) = m) ∧
      (∀ s, q51 ext s = (k : Int) * toInt s) := by
  let toInt (s : Spherical2Simplex C g k Q ext) := q51 ext s / (k : Int)
  have hmul (s : Spherical2Simplex C g k Q ext) :
      q51 ext s = (k : Int) * toInt s := by
    dsimp [toInt]
    rw [mul_comm]
    exact (Int.ediv_mul_cancel (q52 ext hord s)).symm
  refine ⟨toInt, q53 ext hord, ?_, ?_, hmul⟩
  · intro s
    apply Subtype.ext
    apply q25 ext
    · apply q22
      funext i j hij
      exact (q53 ext hord (toInt s)).2.1 i j hij |>.trans (s.2.1 i j hij).symm
    · apply q48
      exact (q47 ((k : Int) * toInt s)).trans (hmul s).symm
    · funext i j hij
      apply Fin.ext
      exact (q53 ext hord (toInt s)).2.2 i j hij |>.trans (s.2.2 i j hij).symm
  · intro m
    change (q46 ((k : Int) * m)).val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) / (k : Int) = m
    rw [q47]
    have hpos := hord.1
    exact Int.mul_ediv_cancel_left m (by omega)

end LowDimensions

end OMA.Mo354166

open OMA.Mo354166

theorem OMA.solution : type_of% @OMA.S_mo_354166.main := by
  intro G g k Q hord ext
  have hc := q32 G g k hord
  let central := q33 G g
  refine ⟨⟨q18 ext hc central, fun _ _ _ _ _ _ _ => rfl⟩,
    ⟨q26 ext hc central, fun _ _ => rfl⟩, ⟨q30 ext hc central⟩,
    ?_, ⟨q49 ext hc, q50 ext hc⟩, q54 ext hc⟩
  intro hg
  subst g
  exact ⟨q34 (q26 ext hc central) (q38 G)⟩
