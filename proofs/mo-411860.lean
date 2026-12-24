import OMAStatements.S_mo_411860

namespace OMA.S_mo_411860

section Helpers

/-! ### 1. Basic Arithmetic in `Q` and `ContQ` -/

private theorem q_zero_mul (a : Q) : Q.mul Q.zero a = Q.zero := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  show 0 * x.num * 1 = 0 * Int.ofNat (1 * x.den)
  rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]

private theorem q_mul_zero (a : Q) : Q.mul a Q.zero = Q.zero := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  show x.num * 0 * 1 = 0 * Int.ofNat (x.den * 1)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

private theorem q_mul_comm (a b : Q) : Q.mul a b = Q.mul b a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  show x.num * y.num * Int.ofNat (y.den * x.den) =
       y.num * x.num * Int.ofNat (x.den * y.den)
  rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den]

private theorem q_zero_ne_one : Q.zero ≠ Q.one := by
  intro h
  have hq : (0 : Int) * Int.ofNat 1 = (1 : Int) * Int.ofNat 1 := Quotient.exact h
  cases hq

private theorem q_neg_one_ne_one : Q.neg Q.one ≠ Q.one := by
  intro h
  have hq : (-1 : Int) * Int.ofNat 1 = (1 : Int) * Int.ofNat 1 := Quotient.exact h
  cases hq

private theorem contQ_ext {X : Type} {T : TopSpace X} {f g : ContQ T}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr 1
  funext x
  exact h x

private theorem dModHom_ext {M N : DMod} {f g : DModHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr 1
  funext x
  exact h x

private theorem contD_mul_comm (f g : ContQ DTop) :
    (ContQRing DTop).mul f g = (ContQRing DTop).mul g f :=
  contQ_ext fun x => q_mul_comm (f.toFun x) (g.toFun x)

private theorem eDih_mul_self (n : Nat) :
    (ContQRing DTop).mul (eDih n) (eDih n) = eDih n := by
  apply contQ_ext
  intro x
  cases x with
  | o2 => exact q_zero_mul Q.zero
  | dih m =>
    show Q.mul (if m = n then Q.one else Q.zero) (if m = n then Q.one else Q.zero) =
         if m = n then Q.one else Q.zero
    split
    · exact QRing.one_mul Q.one
    · exact q_zero_mul Q.zero

private theorem eDih_mul_ne {m n : Nat} (hne : m ≠ n) :
    (ContQRing DTop).mul (eDih m) (eDih n) = (ContQRing DTop).zero := by
  apply contQ_ext
  intro x
  cases x with
  | o2 => exact q_zero_mul Q.zero
  | dih k =>
    show Q.mul (if k = m then Q.one else Q.zero) (if k = n then Q.one else Q.zero) = Q.zero
    if hkm : k = m then
      subst hkm
      simp only [hne, ↓reduceIte]
      exact q_mul_zero Q.one
    else
      simp only [hkm, ↓reduceIte]
      exact q_zero_mul _

private def scaleDih (n : Nat) (q : Q) : ContQ DTop where
  toFun := fun x =>
    match x with
    | DSpace.o2 => Q.zero
    | DSpace.dih m => if m = n then q else Q.zero
  cont := fun r h => ⟨n + 1, fun m hm => by
    have hne : m ≠ n := by omega
    simp only [hne, ↓reduceIte]
    exact h⟩

private theorem scaleDih_zero (n : Nat) : scaleDih n Q.zero = (ContQRing DTop).zero := by
  apply contQ_ext
  intro x
  cases x with
  | o2 => rfl
  | dih m =>
    show (if m = n then Q.zero else Q.zero) = Q.zero
    split <;> rfl

private theorem scaleDih_add (n : Nat) (q₁ q₂ : Q) :
    scaleDih n (Q.add q₁ q₂) = (ContQRing DTop).add (scaleDih n q₁) (scaleDih n q₂) := by
  apply contQ_ext
  intro x
  cases x with
  | o2 => exact (QRing.zero_add Q.zero).symm
  | dih m =>
    show (if m = n then Q.add q₁ q₂ else Q.zero) =
         Q.add (if m = n then q₁ else Q.zero) (if m = n then q₂ else Q.zero)
    split
    · rfl
    · exact (QRing.zero_add Q.zero).symm

private theorem scaleDih_mul (n : Nat) (q₁ q₂ : Q) :
    scaleDih n (Q.mul q₁ q₂) = (ContQRing DTop).mul (scaleDih n q₁) (scaleDih n q₂) := by
  apply contQ_ext
  intro x
  cases x with
  | o2 => exact (q_zero_mul Q.zero).symm
  | dih m =>
    show (if m = n then Q.mul q₁ q₂ else Q.zero) =
         Q.mul (if m = n then q₁ else Q.zero) (if m = n then q₂ else Q.zero)
    split
    · rfl
    · exact (q_zero_mul Q.zero).symm

private theorem eDih_mul_eq_scaleDih (n : Nat) (f : ContQ DTop) :
    (ContQRing DTop).mul (eDih n) f = scaleDih n (f.toFun (DSpace.dih n)) := by
  apply contQ_ext
  intro x
  cases x with
  | o2 => exact q_zero_mul (f.toFun DSpace.o2)
  | dih m =>
    show Q.mul (if m = n then Q.one else Q.zero) (f.toFun (DSpace.dih m)) =
         if m = n then f.toFun (DSpace.dih n) else Q.zero
    if hmn : m = n then
      subst hmn
      simp only [↓reduceIte]
      exact QRing.one_mul _
    else
      simp only [hmn, ↓reduceIte]
      exact q_zero_mul _

/-! ### 2. Pillar 1: Topology of `FO2`, `D`, `D^circ` and tom Dieck Splitting -/

private theorem pillar1_topology_and_splitting :
    FO2Top.IsOpen (fun x => x = FO2.so2) ∧
    (∀ n : Nat, FO2Top.IsOpen (fun x => x = FO2.dih n)) ∧
    (¬ FO2Top.IsOpen (fun x => x = FO2.o2)) ∧
    (∀ U : FO2 → Prop, FO2Top.IsOpen U → U FO2.o2 → ∃ N : Nat, ∀ n : Nat, N ≤ n → U (FO2.dih n)) ∧
    (ContQRing FO2Top).mul eC eC = eC ∧
    (ContQRing FO2Top).mul eD eD = eD ∧
    (ContQRing FO2Top).mul eC eD = (ContQRing FO2Top).zero ∧
    (ContQRing FO2Top).add eC eD = (ContQRing FO2Top).one ∧
    Nonempty (RingIso (ContQRing FO2Top) (RingProd QRing (ContQRing DTop))) ∧
    (∀ f : DSpace → Q,
      (∃ g : ContQ DTop, g.toFun = f) ↔
      ∃ N : Nat, ∀ n : Nat, N ≤ n → f (DSpace.dih n) = f DSpace.o2) ∧
    Nonempty (RingIso (ContQRing DOpenTop) QSeqRing) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro n h; cases h
  · intro h
    rcases h rfl with ⟨N, hN⟩
    have hcontra := hN N (Nat.le_refl N)
    cases hcontra
  · intro U hU hUo2
    exact hU hUo2
  · apply contQ_ext
    intro x
    cases x with
    | so2 => exact QRing.one_mul Q.one
    | o2 => exact q_zero_mul Q.zero
    | dih _ => exact q_zero_mul Q.zero
  · apply contQ_ext
    intro x
    cases x with
    | so2 => exact q_zero_mul Q.zero
    | o2 => exact QRing.one_mul Q.one
    | dih _ => exact QRing.one_mul Q.one
  · apply contQ_ext
    intro x
    cases x with
    | so2 => exact q_mul_zero Q.one
    | o2 => exact q_zero_mul Q.one
    | dih _ => exact q_zero_mul Q.one
  · apply contQ_ext
    intro x
    cases x with
    | so2 => exact QRing.add_zero Q.one
    | o2 => exact QRing.zero_add Q.one
    | dih _ => exact QRing.zero_add Q.one
  · refine ⟨{
      toHom := {
        toFun := fun f =>
          (f.toFun FO2.so2,
           ⟨fun d => match d with | DSpace.o2 => f.toFun FO2.o2 | DSpace.dih n => f.toFun (FO2.dih n),
            fun q h => f.cont q h⟩)
        map_zero := Prod.ext rfl (contQ_ext fun d => by cases d <;> rfl)
        map_one := Prod.ext rfl (contQ_ext fun d => by cases d <;> rfl)
        map_add := fun _ _ => Prod.ext rfl (contQ_ext fun d => by cases d <;> rfl)
        map_mul := fun _ _ => Prod.ext rfl (contQ_ext fun d => by cases d <;> rfl) }
      invHom := {
        toFun := fun p =>
          ⟨fun x => match x with
            | FO2.so2 => p.1
            | FO2.o2 => p.2.toFun DSpace.o2
            | FO2.dih n => p.2.toFun (DSpace.dih n),
           fun q h => p.2.cont q h⟩
        map_zero := by
          apply contQ_ext; intro x; cases x <;> rfl
        map_one := by
          apply contQ_ext; intro x; cases x <;> rfl
        map_add := fun _ _ => by
          apply contQ_ext; intro x; cases x <;> rfl
        map_mul := fun _ _ => by
          apply contQ_ext; intro x; cases x <;> rfl }
      left_inv := fun f => by
        apply contQ_ext; intro x; cases x <;> rfl
      right_inv := fun p => by
        cases p with
        | mk q g =>
          apply Prod.ext
          · rfl
          · apply contQ_ext; intro d; cases d <;> rfl }⟩
  · intro f
    constructor
    · rintro ⟨g, rfl⟩
      exact g.cont (g.toFun DSpace.o2) rfl
    · rintro ⟨N, hN⟩
      exact ⟨⟨f, fun q h => ⟨N, fun n hn => (hN n hn).trans h⟩⟩, rfl⟩
  · exact ⟨{
      toHom := {
        toFun := fun f => f.toFun
        map_zero := rfl
        map_one := rfl
        map_add := fun _ _ => rfl
        map_mul := fun _ _ => rfl }
      invHom := {
        toFun := fun g => ⟨g, fun _ => trivial⟩
        map_zero := rfl
        map_one := rfl
        map_add := fun _ _ => rfl
        map_mul := fun _ _ => rfl }
      left_inv := fun f => by cases f; rfl
      right_inv := fun _ => rfl }⟩

/-! ### 3. Pillar 2: Universal Greenlees-Barnes Categorical Endomorphism Theorem -/

private theorem endS_comm {C : PreAddCat.{0}} (M : DihedralStableModel C)
    (a b : C.Hom M.S M.S) : C.comp a b = C.comp b a := by
  have h : M.tomDieck.toHom.toFun (C.comp a b) = M.tomDieck.toHom.toFun (C.comp b a) :=
    (M.tomDieck.toHom.map_mul a b).trans
      ((contD_mul_comm _ _).trans (M.tomDieck.toHom.map_mul b a).symm)
  exact (M.tomDieck.left_inv (C.comp a b)).symm.trans
    ((congrArg M.tomDieck.invHom.toFun h).trans (M.tomDieck.left_inv (C.comp b a)))

private theorem split_hom_zero_of_ne {C : PreAddCat.{0}} (M : DihedralStableModel C)
    {n m : Nat} (hne : m ≠ n) (h : C.Hom (M.split n).obj (M.split m).obj) :
    h = C.zero (M.split n).obj (M.split m).obj := by
  let a : C.Hom M.S M.S := C.comp (M.split m).incl (C.comp h (M.split n).retr)
  let em : C.Hom M.S M.S := M.tomDieck.invHom.toFun (eDih m)
  let en : C.Hom M.S M.S := M.tomDieck.invHom.toFun (eDih n)
  have hem_en : C.comp em en = C.zero M.S M.S := by
    have h1 := M.tomDieck.invHom.map_mul (eDih m) (eDih n)
    rw [eDih_mul_ne hne, M.tomDieck.invHom.map_zero] at h1
    exact h1.symm
  have hem_incl : C.comp em (M.split m).incl = (M.split m).incl :=
    (congrArg (fun k => C.comp k (M.split m).incl) (M.split m).incl_retr.symm).trans
      ((C.comp_assoc _ _ _).trans
        ((congrArg (C.comp (M.split m).incl) (M.split m).retr_incl).trans (C.comp_id _)))
  have hretr_en : C.comp (M.split n).retr en = (M.split n).retr :=
    (congrArg (C.comp (M.split n).retr) (M.split n).incl_retr.symm).trans
      ((C.comp_assoc _ _ _).symm.trans
        ((congrArg (fun k => C.comp k (M.split n).retr) (M.split n).retr_incl).trans (C.id_comp _)))
  have ha_eq : a = C.comp em (C.comp a en) := by
    dsimp only [a]
    rw [C.comp_assoc (M.split m).incl, C.comp_assoc h, hretr_en, ← C.comp_assoc em, hem_incl]
  have ha_zero : a = C.zero M.S M.S := by
    rw [ha_eq, endS_comm M a en, ← C.comp_assoc, hem_en, C.zero_comp]
  have hrec : h = C.comp (M.split m).retr (C.comp a (M.split n).incl) := by
    dsimp only [a]
    rw [C.comp_assoc (M.split m).incl, ← C.comp_assoc (M.split m).retr, (M.split m).retr_incl,
        C.id_comp, C.comp_assoc h, (M.split n).retr_incl, C.comp_id]
  rw [hrec, ha_zero, C.zero_comp, C.comp_zero]

private theorem foldl_range_single {C : PreAddCat.{0}} {X Y : C.Obj}
    (N n : Nat) (f : Nat → C.Hom X Y)
    (hz : ∀ m : Nat, m ≠ n → f m = C.zero X Y) :
    (List.range N).foldl (fun acc m => C.add acc (f m)) (C.zero X Y) =
      if n < N then f n else C.zero X Y := by
  induction N with
  | zero =>
    have hnot : ¬ (n < 0) := by omega
    simp only [List.range_zero, List.foldl_nil, hnot, ↓reduceIte]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    dsimp only [List.foldl]
    rw [ih]
    if hkn : n < k then
      have hne : k ≠ n := by omega
      have hlt : n < k + 1 := by omega
      simp only [hkn, hlt, ↓reduceIte, hz k hne, C.add_zero]
    else
      if heq : n = k then
        subst heq
        have hlt : n < n + 1 := by omega
        simp only [hkn, hlt, ↓reduceIte, C.zero_add]
      else
        have hne : k ≠ n := fun h => heq h.symm
        have hlt : ¬ (n < k + 1) := by omega
        simp only [hkn, hlt, ↓reduceIte, hz k hne, C.add_zero]

private def projSplit {C : PreAddCat.{0}} (M : DihedralStableModel C) (n : Nat) :
    C.Hom M.EF.coprod (M.split n).obj :=
  M.EF.desc (fun m =>
    if h : m = n then h ▸ C.id (M.split m).obj else C.zero (M.split m).obj (M.split n).obj)

private theorem projSplit_inj_self {C : PreAddCat.{0}} (M : DihedralStableModel C) (n : Nat) :
    C.comp (projSplit M n) (M.EF.inj n) = C.id (M.split n).obj := by
  dsimp only [projSplit]
  rw [M.EF.desc_inj]
  simp only [↓reduceDIte]

private theorem ef_end_diag {C : PreAddCat.{0}} (M : DihedralStableModel C)
    (beta : C.Hom M.EF.coprod M.EF.coprod) (n : Nat) :
    C.comp beta (M.EF.inj n) =
      C.comp (M.EF.inj n) (C.comp (projSplit M n) (C.comp beta (M.EF.inj n))) := by
  rcases M.EF.compact n (C.comp beta (M.EF.inj n)) with ⟨N, c, hc⟩
  have hz : ∀ m : Nat, m ≠ n →
      C.comp (M.EF.inj m) (c m) = C.zero (M.split n).obj M.EF.coprod := by
    intro m hne
    rw [split_hom_zero_of_ne M hne (c m), C.comp_zero]
  rw [foldl_range_single N n (fun m => C.comp (M.EF.inj m) (c m)) hz] at hc
  let d : C.Hom (M.split n).obj (M.split n).obj :=
    if n < N then c n else C.zero (M.split n).obj (M.split n).obj
  have hd : C.comp beta (M.EF.inj n) = C.comp (M.EF.inj n) d := by
    rw [hc]
    dsimp only [d]
    split
    · rfl
    · exact (C.comp_zero (M.EF.inj n)).symm
  rw [hd, ← C.comp_assoc (projSplit M n), projSplit_inj_self M n, C.id_comp]

private theorem pillar2_universal_categorical (C : PreAddCat.{0}) (M : DihedralStableModel C) :
    ∃ iso : RingIso (EndRing C M.EF.coprod) (ContQRing DOpenTop),
      ∀ (alpha : C.Hom M.S M.S) (beta : C.Hom M.EF.coprod M.EF.coprod),
        C.comp M.toSphere beta = C.comp alpha M.toSphere →
        iso.toHom.toFun beta = restrictDToOpen.toFun (M.tomDieck.toHom.toFun alpha) := by
  let endN : C.Hom M.EF.coprod M.EF.coprod → ∀ n : Nat, C.Hom (M.split n).obj (M.split n).obj :=
    fun beta n => C.comp (projSplit M n) (C.comp beta (M.EF.inj n))
  let liftS : ∀ (n : Nat), C.Hom (M.split n).obj (M.split n).obj → C.Hom M.S M.S :=
    fun n f => C.comp (M.split n).incl (C.comp f (M.split n).retr)
  have hlift_id : ∀ n : Nat,
      liftS n (C.id (M.split n).obj) = M.tomDieck.invHom.toFun (eDih n) := by
    intro n
    dsimp only [liftS]
    rw [C.id_comp, (M.split n).incl_retr]
  have hlift_zero : ∀ n : Nat,
      liftS n (C.zero (M.split n).obj (M.split n).obj) = C.zero M.S M.S := by
    intro n
    dsimp only [liftS]
    rw [C.zero_comp, C.comp_zero]
  have hlift_add : ∀ (n : Nat) (f g : C.Hom (M.split n).obj (M.split n).obj),
      liftS n (C.add f g) = C.add (liftS n f) (liftS n g) := by
    intro n f g
    dsimp only [liftS]
    rw [C.add_comp, C.comp_add]
  have hlift_comp : ∀ (n : Nat) (f g : C.Hom (M.split n).obj (M.split n).obj),
      liftS n (C.comp f g) = C.comp (liftS n f) (liftS n g) := by
    intro n f g
    dsimp only [liftS]
    rw [C.comp_assoc (M.split n).incl, C.comp_assoc f (M.split n).retr,
        ← C.comp_assoc (M.split n).retr (M.split n).incl, (M.split n).retr_incl,
        C.id_comp, C.comp_assoc f]
  have hlift_scale : ∀ (n : Nat) (f : C.Hom (M.split n).obj (M.split n).obj),
      M.tomDieck.toHom.toFun (liftS n f) =
        scaleDih n ((M.tomDieck.toHom.toFun (liftS n f)).toFun (DSpace.dih n)) := by
    intro n f
    have hmul : C.comp (M.tomDieck.invHom.toFun (eDih n)) (liftS n f) = liftS n f := by
      rw [← hlift_id n, ← hlift_comp n, C.id_comp]
    have h1 := congrArg M.tomDieck.toHom.toFun hmul
    have h2 : M.tomDieck.toHom.toFun (C.comp (M.tomDieck.invHom.toFun (eDih n)) (liftS n f)) =
        (ContQRing DTop).mul (eDih n) (M.tomDieck.toHom.toFun (liftS n f)) :=
      (M.tomDieck.toHom.map_mul (M.tomDieck.invHom.toFun (eDih n)) (liftS n f)).trans
        (congrArg (fun k => (ContQRing DTop).mul k (M.tomDieck.toHom.toFun (liftS n f)))
          (M.tomDieck.right_inv (eDih n)))
    exact (h1.symm.trans h2).trans (eDih_mul_eq_scaleDih n _)
  let toFun : C.Hom M.EF.coprod M.EF.coprod → ContQ DOpenTop :=
    fun beta =>
      ⟨fun n => (M.tomDieck.toHom.toFun (liftS n (endN beta n))).toFun (DSpace.dih n),
       fun _ => trivial⟩
  let invFun : ContQ DOpenTop → C.Hom M.EF.coprod M.EF.coprod :=
    fun g =>
      M.EF.desc (fun n =>
        C.comp (M.EF.inj n)
          (C.comp (M.split n).retr
            (C.comp (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) (M.split n).incl)))
  let htoHom : RingHom (EndRing C M.EF.coprod) (ContQRing DOpenTop) :=
    { toFun := toFun
      map_zero := by
        apply contQ_ext; intro n
        show (M.tomDieck.toHom.toFun (liftS n (C.comp (projSplit M n) (C.comp (C.zero _ _) (M.EF.inj n))))).toFun (DSpace.dih n) = Q.zero
        rw [C.zero_comp, C.comp_zero, hlift_zero]
        exact congrArg (fun k => k.toFun (DSpace.dih n)) M.tomDieck.toHom.map_zero
      map_one := by
        apply contQ_ext; intro n
        show (M.tomDieck.toHom.toFun (liftS n (C.comp (projSplit M n) (C.comp (C.id _) (M.EF.inj n))))).toFun (DSpace.dih n) = Q.one
        rw [C.id_comp, projSplit_inj_self, hlift_id]
        have hri : M.tomDieck.toHom.toFun (M.tomDieck.invHom.toFun (eDih n)) = eDih n :=
          M.tomDieck.right_inv _
        rw [hri]
        show (if n = n then Q.one else Q.zero) = Q.one
        simp only [↓reduceIte]
      map_add := fun a b => by
        apply contQ_ext; intro n
        have hend : endN (C.add a b) n = C.add (endN a n) (endN b n) := by
          dsimp only [endN]
          exact (congrArg (C.comp (projSplit M n)) (C.add_comp a b (M.EF.inj n))).trans
            (C.comp_add _ _ _)
        show (M.tomDieck.toHom.toFun (liftS n (endN (C.add a b) n))).toFun (DSpace.dih n) =
             Q.add ((M.tomDieck.toHom.toFun (liftS n (endN a n))).toFun (DSpace.dih n))
                   ((M.tomDieck.toHom.toFun (liftS n (endN b n))).toFun (DSpace.dih n))
        rw [hend, hlift_add]
        exact congrArg (fun k => k.toFun (DSpace.dih n))
          (M.tomDieck.toHom.map_add (liftS n (endN a n)) (liftS n (endN b n)))
      map_mul := fun a b => by
        apply contQ_ext; intro n
        have hend : endN (C.comp a b) n = C.comp (endN a n) (endN b n) := by
          dsimp only [endN]
          calc C.comp (projSplit M n) (C.comp (C.comp a b) (M.EF.inj n))
              = C.comp (projSplit M n) (C.comp a (C.comp b (M.EF.inj n))) :=
                congrArg (C.comp (projSplit M n)) (C.comp_assoc a b (M.EF.inj n))
            _ = C.comp (projSplit M n)
                  (C.comp a (C.comp (M.EF.inj n) (C.comp (projSplit M n) (C.comp b (M.EF.inj n))))) :=
                congrArg (fun k => C.comp (projSplit M n) (C.comp a k)) (ef_end_diag M b n)
            _ = C.comp (projSplit M n)
                  (C.comp (C.comp a (M.EF.inj n)) (C.comp (projSplit M n) (C.comp b (M.EF.inj n)))) :=
                congrArg (C.comp (projSplit M n)) (C.comp_assoc _ _ _).symm
            _ = C.comp (projSplit M n)
                  (C.comp (C.comp (M.EF.inj n) (C.comp (projSplit M n) (C.comp a (M.EF.inj n))))
                    (C.comp (projSplit M n) (C.comp b (M.EF.inj n)))) :=
                congrArg (fun k => C.comp (projSplit M n) (C.comp k _)) (ef_end_diag M a n)
            _ = C.comp (C.comp (projSplit M n) (M.EF.inj n))
                  (C.comp (C.comp (projSplit M n) (C.comp a (M.EF.inj n)))
                    (C.comp (projSplit M n) (C.comp b (M.EF.inj n)))) := by
                rw [C.comp_assoc (M.EF.inj n), ← C.comp_assoc (projSplit M n)]
            _ = C.comp (C.comp (projSplit M n) (C.comp a (M.EF.inj n)))
                  (C.comp (projSplit M n) (C.comp b (M.EF.inj n))) := by
                rw [projSplit_inj_self, C.id_comp]
        show (M.tomDieck.toHom.toFun (liftS n (endN (C.comp a b) n))).toFun (DSpace.dih n) =
             Q.mul ((M.tomDieck.toHom.toFun (liftS n (endN a n))).toFun (DSpace.dih n))
                   ((M.tomDieck.toHom.toFun (liftS n (endN b n))).toFun (DSpace.dih n))
        rw [hend, hlift_comp]
        exact congrArg (fun k => k.toFun (DSpace.dih n))
          (M.tomDieck.toHom.map_mul (liftS n (endN a n)) (liftS n (endN b n))) }
  have hinv_comp_scale : ∀ (n : Nat) (q : Q),
      C.comp (M.split n).incl
        (C.comp (C.comp (M.split n).retr (C.comp (M.tomDieck.invHom.toFun (scaleDih n q)) (M.split n).incl))
                (M.split n).retr) =
      M.tomDieck.invHom.toFun (scaleDih n q) := by
    intro n q
    have h1 : C.comp (M.split n).incl (M.split n).retr = M.tomDieck.invHom.toFun (eDih n) :=
      (M.split n).incl_retr
    have s1 : C.comp (M.split n).incl
          (C.comp (C.comp (M.split n).retr (C.comp (M.tomDieck.invHom.toFun (scaleDih n q)) (M.split n).incl))
                  (M.split n).retr) =
        C.comp (C.comp (M.split n).incl (M.split n).retr)
          (C.comp (M.tomDieck.invHom.toFun (scaleDih n q))
            (C.comp (M.split n).incl (M.split n).retr)) := by
      have ha : C.comp (C.comp (M.split n).retr
          (C.comp (M.tomDieck.invHom.toFun (scaleDih n q)) (M.split n).incl)) (M.split n).retr =
          C.comp (M.split n).retr
            (C.comp (M.tomDieck.invHom.toFun (scaleDih n q)) (C.comp (M.split n).incl (M.split n).retr)) :=
        (C.comp_assoc _ _ _).trans (congrArg (C.comp (M.split n).retr) (C.comp_assoc _ _ _))
      exact (congrArg (C.comp (M.split n).incl) ha).trans (C.comp_assoc _ _ _).symm
    have s2 : C.comp (C.comp (M.split n).incl (M.split n).retr)
          (C.comp (M.tomDieck.invHom.toFun (scaleDih n q))
            (C.comp (M.split n).incl (M.split n).retr)) =
        C.comp (M.tomDieck.invHom.toFun (eDih n))
          (C.comp (M.tomDieck.invHom.toFun (scaleDih n q))
            (M.tomDieck.invHom.toFun (eDih n))) := by rw [h1]
    have s3 : C.comp (M.tomDieck.invHom.toFun (eDih n))
          (C.comp (M.tomDieck.invHom.toFun (scaleDih n q))
            (M.tomDieck.invHom.toFun (eDih n))) =
        M.tomDieck.invHom.toFun
          ((ContQRing DTop).mul (eDih n) ((ContQRing DTop).mul (scaleDih n q) (eDih n))) := by
      have hm1 : C.comp (M.tomDieck.invHom.toFun (scaleDih n q)) (M.tomDieck.invHom.toFun (eDih n)) =
          M.tomDieck.invHom.toFun ((ContQRing DTop).mul (scaleDih n q) (eDih n)) :=
        (M.tomDieck.invHom.map_mul (scaleDih n q) (eDih n)).symm
      have hm2 : C.comp (M.tomDieck.invHom.toFun (eDih n))
          (M.tomDieck.invHom.toFun ((ContQRing DTop).mul (scaleDih n q) (eDih n))) =
          M.tomDieck.invHom.toFun ((ContQRing DTop).mul (eDih n) ((ContQRing DTop).mul (scaleDih n q) (eDih n))) :=
        (M.tomDieck.invHom.map_mul (eDih n) ((ContQRing DTop).mul (scaleDih n q) (eDih n))).symm
      exact (congrArg (C.comp (M.tomDieck.invHom.toFun (eDih n))) hm1).trans hm2
    have s4 : M.tomDieck.invHom.toFun
          ((ContQRing DTop).mul (eDih n) ((ContQRing DTop).mul (scaleDih n q) (eDih n))) =
        M.tomDieck.invHom.toFun (scaleDih n q) := by
      congr 1
      apply contQ_ext; intro x
      cases x with
      | o2 =>
        show Q.mul Q.zero (Q.mul Q.zero Q.zero) = Q.zero
        exact q_zero_mul _
      | dih m =>
        show Q.mul (if m = n then Q.one else Q.zero)
              (Q.mul (if m = n then q else Q.zero) (if m = n then Q.one else Q.zero)) =
             if m = n then q else Q.zero
        split
        · exact (congrArg (Q.mul Q.one) (QRing.mul_one q)).trans (QRing.one_mul q)
        · exact q_zero_mul _
    exact s1.trans (s2.trans (s3.trans s4))
  let hinvHom : RingHom (ContQRing DOpenTop) (EndRing C M.EF.coprod) :=
    { toFun := invFun
      map_zero := by
        apply M.EF.desc_uniq
        intro n
        dsimp only [invFun, EndRing]
        rw [M.EF.desc_inj, C.zero_comp]
        show C.comp (M.EF.inj n)
              (C.comp (M.split n).retr
                (C.comp (M.tomDieck.invHom.toFun (scaleDih n Q.zero)) (M.split n).incl)) =
             C.zero _ _
        have hz : M.tomDieck.invHom.toFun (scaleDih n Q.zero) = C.zero M.S M.S :=
          (congrArg M.tomDieck.invHom.toFun (scaleDih_zero n)).trans M.tomDieck.invHom.map_zero
        exact (congrArg (fun k => C.comp (M.EF.inj n)
          (C.comp (M.split n).retr (C.comp k (M.split n).incl))) hz).trans
          (by rw [C.zero_comp, C.comp_zero, C.comp_zero])
      map_one := by
        apply M.EF.desc_uniq
        intro n
        dsimp only [invFun, EndRing]
        rw [M.EF.desc_inj, C.id_comp]
        have heq : scaleDih n Q.one = eDih n := by
          apply contQ_ext; intro x; cases x <;> rfl
        show C.comp (M.EF.inj n)
              (C.comp (M.split n).retr
                (C.comp (M.tomDieck.invHom.toFun (scaleDih n Q.one)) (M.split n).incl)) =
             M.EF.inj n
        calc C.comp (M.EF.inj n)
              (C.comp (M.split n).retr
                (C.comp (M.tomDieck.invHom.toFun (scaleDih n Q.one)) (M.split n).incl))
            = C.comp (M.EF.inj n)
                (C.comp (M.split n).retr
                  (C.comp (M.tomDieck.invHom.toFun (eDih n)) (M.split n).incl)) :=
              congrArg (fun k => C.comp (M.EF.inj n)
                (C.comp (M.split n).retr (C.comp (M.tomDieck.invHom.toFun k) (M.split n).incl))) heq
          _ = C.comp (M.EF.inj n)
                (C.comp (M.split n).retr
                  (C.comp (C.comp (M.split n).incl (M.split n).retr) (M.split n).incl)) :=
              congrArg (fun k => C.comp (M.EF.inj n)
                (C.comp (M.split n).retr (C.comp k (M.split n).incl))) (M.split n).incl_retr.symm
          _ = M.EF.inj n := by
              rw [C.comp_assoc (M.split n).incl, (M.split n).retr_incl, C.comp_id,
                  (M.split n).retr_incl, C.comp_id]
      map_add := fun f g => by
        apply M.EF.desc_uniq
        intro n
        dsimp only [invFun, EndRing]
        rw [C.add_comp, M.EF.desc_inj, M.EF.desc_inj, M.EF.desc_inj]
        show C.comp (M.EF.inj n)
              (C.comp (M.split n).retr
                (C.comp (M.tomDieck.invHom.toFun (scaleDih n (Q.add (f.toFun n) (g.toFun n)))) (M.split n).incl)) = _
        have hadd : M.tomDieck.invHom.toFun (scaleDih n (Q.add (f.toFun n) (g.toFun n))) =
            C.add (M.tomDieck.invHom.toFun (scaleDih n (f.toFun n)))
              (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) :=
          (congrArg M.tomDieck.invHom.toFun (scaleDih_add n (f.toFun n) (g.toFun n))).trans
            (M.tomDieck.invHom.map_add _ _)
        have h1 : C.comp (M.tomDieck.invHom.toFun (scaleDih n (Q.add (f.toFun n) (g.toFun n)))) (M.split n).incl =
            C.add (C.comp (M.tomDieck.invHom.toFun (scaleDih n (f.toFun n))) (M.split n).incl)
              (C.comp (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) (M.split n).incl) :=
          (congrArg (fun k => C.comp k (M.split n).incl) hadd).trans (C.add_comp _ _ _)
        have h2 : C.comp (M.split n).retr
            (C.comp (M.tomDieck.invHom.toFun (scaleDih n (Q.add (f.toFun n) (g.toFun n)))) (M.split n).incl) =
            C.add (C.comp (M.split n).retr (C.comp (M.tomDieck.invHom.toFun (scaleDih n (f.toFun n))) (M.split n).incl))
              (C.comp (M.split n).retr (C.comp (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) (M.split n).incl)) :=
          (congrArg (C.comp (M.split n).retr) h1).trans (C.comp_add _ _ _)
        exact (congrArg (C.comp (M.EF.inj n)) h2).trans (C.comp_add _ _ _)
      map_mul := fun f g => by
        apply M.EF.desc_uniq
        intro n
        dsimp only [invFun, EndRing]
        rw [C.comp_assoc, M.EF.desc_inj, M.EF.desc_inj, ← C.comp_assoc (M.EF.desc _), M.EF.desc_inj]
        show C.comp (M.EF.inj n)
              (C.comp (M.split n).retr
                (C.comp (M.tomDieck.invHom.toFun (scaleDih n (Q.mul (f.toFun n) (g.toFun n)))) (M.split n).incl)) =
             C.comp (C.comp (M.EF.inj n)
               (C.comp (M.split n).retr
                 (C.comp (M.tomDieck.invHom.toFun (scaleDih n (f.toFun n))) (M.split n).incl)))
               (C.comp (M.split n).retr
                 (C.comp (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) (M.split n).incl))
        have hmul : M.tomDieck.invHom.toFun (scaleDih n (Q.mul (f.toFun n) (g.toFun n))) =
            C.comp (M.tomDieck.invHom.toFun (scaleDih n (f.toFun n)))
              (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) :=
          (congrArg M.tomDieck.invHom.toFun (scaleDih_mul n (f.toFun n) (g.toFun n))).trans
            (M.tomDieck.invHom.map_mul _ _)
        rw [hmul, C.comp_assoc (M.EF.inj n)]
        congr 1
        rw [C.comp_assoc (M.split n).retr]
        congr 1
        have hstep : C.comp (M.split n).incl
            (C.comp (M.split n).retr
              (C.comp (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) (M.split n).incl)) =
            C.comp (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) (M.split n).incl := by
          have hm : C.comp (M.tomDieck.invHom.toFun (eDih n))
              (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) =
              M.tomDieck.invHom.toFun (scaleDih n (g.toFun n)) := by
            refine (M.tomDieck.invHom.map_mul (eDih n) (scaleDih n (g.toFun n))).symm.trans ?_
            congr 1
            apply contQ_ext; intro x; cases x with
            | o2 => exact q_zero_mul Q.zero
            | dih m =>
              show Q.mul (if m = n then Q.one else Q.zero) (if m = n then g.toFun n else Q.zero) =
                   if m = n then g.toFun n else Q.zero
              split
              · exact QRing.one_mul _
              · exact q_zero_mul _
          calc C.comp (M.split n).incl
                (C.comp (M.split n).retr
                  (C.comp (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) (M.split n).incl))
              = C.comp (C.comp (M.split n).incl (M.split n).retr)
                  (C.comp (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) (M.split n).incl) :=
                (C.comp_assoc _ _ _).symm
            _ = C.comp (M.tomDieck.invHom.toFun (eDih n))
                  (C.comp (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) (M.split n).incl) :=
                congrArg (fun k => C.comp k _) (M.split n).incl_retr
            _ = C.comp (C.comp (M.tomDieck.invHom.toFun (eDih n))
                  (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n)))) (M.split n).incl :=
                (C.comp_assoc _ _ _).symm
            _ = C.comp (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) (M.split n).incl :=
                congrArg (fun k => C.comp k (M.split n).incl) hm
        rw [C.comp_assoc (M.tomDieck.invHom.toFun (scaleDih n (f.toFun n))), hstep]
        exact C.comp_assoc _ _ _ }
  have hleft : ∀ beta : C.Hom M.EF.coprod M.EF.coprod, invFun (toFun beta) = beta := by
    intro beta
    apply M.EF.desc_uniq
    intro n
    dsimp only [invFun]
    rw [M.EF.desc_inj, ef_end_diag M beta n]
    congr 1
    have hsc : scaleDih n ((toFun beta).toFun n) = M.tomDieck.toHom.toFun (liftS n (endN beta n)) :=
      (hlift_scale n (endN beta n)).symm
    have hli : M.tomDieck.invHom.toFun (scaleDih n ((toFun beta).toFun n)) = liftS n (endN beta n) :=
      (congrArg M.tomDieck.invHom.toFun hsc).trans (M.tomDieck.left_inv _)
    rw [hli]
    dsimp only [liftS]
    rw [C.comp_assoc (M.split n).incl, ← C.comp_assoc (M.split n).retr, (M.split n).retr_incl,
        C.id_comp, C.comp_assoc, (M.split n).retr_incl, C.comp_id]
  have hright : ∀ g : ContQ DOpenTop, toFun (invFun g) = g := by
    intro g
    apply contQ_ext; intro n
    show (M.tomDieck.toHom.toFun (liftS n (C.comp (projSplit M n) (C.comp (invFun g) (M.EF.inj n))))).toFun (DSpace.dih n) =
         g.toFun n
    dsimp only [invFun]
    rw [M.EF.desc_inj, ← C.comp_assoc (projSplit M n), projSplit_inj_self, C.id_comp]
    dsimp only [liftS]
    have hri : M.tomDieck.toHom.toFun (M.tomDieck.invHom.toFun (scaleDih n (g.toFun n))) =
        scaleDih n (g.toFun n) := M.tomDieck.right_inv _
    rw [hinv_comp_scale n (g.toFun n), hri]
    show (if n = n then g.toFun n else Q.zero) = g.toFun n
    simp only [↓reduceIte]
  refine ⟨⟨htoHom, hinvHom, hleft, hright⟩, ?_⟩
  intro alpha beta hcompat
  apply contQ_ext; intro n
  have h1 := congrArg (fun k => C.comp k (M.EF.inj n)) hcompat
  rw [C.comp_assoc M.toSphere beta, ef_end_diag M beta n, ← C.comp_assoc M.toSphere,
      DihedralStableModel.toSphere, M.EF.desc_inj,
      C.comp_assoc alpha, M.EF.desc_inj] at h1
  have h2 := congrArg (fun k => C.comp k (M.split n).retr) h1
  rw [C.comp_assoc (M.split n).incl, C.comp_assoc alpha, (M.split n).incl_retr] at h2
  have h3 := congrArg (fun k => (M.tomDieck.toHom.toFun k).toFun (DSpace.dih n)) h2
  have hmul : M.tomDieck.toHom.toFun (C.comp alpha (M.tomDieck.invHom.toFun (eDih n))) =
      (ContQRing DTop).mul (M.tomDieck.toHom.toFun alpha) (eDih n) :=
    (M.tomDieck.toHom.map_mul alpha (M.tomDieck.invHom.toFun (eDih n))).trans
      (congrArg ((ContQRing DTop).mul (M.tomDieck.toHom.toFun alpha)) (M.tomDieck.right_inv (eDih n)))
  rw [hmul] at h3
  show (M.tomDieck.toHom.toFun (liftS n (endN beta n))).toFun (DSpace.dih n) =
       (M.tomDieck.toHom.toFun alpha).toFun (DSpace.dih n)
  dsimp only [liftS]
  rw [h3]
  show Q.mul ((M.tomDieck.toHom.toFun alpha).toFun (DSpace.dih n)) (if n = n then Q.one else Q.zero) =
       (M.tomDieck.toHom.toFun alpha).toFun (DSpace.dih n)
  simp only [↓reduceIte]
  exact QRing.mul_one _

/-! ### 4. Pillar 3: Concrete Greenlees Algebraic Model in `DModCat` -/

private def QModAt (n : Nat) : DMod where
  carrier := Q
  zero := Q.zero
  add := Q.add
  neg := Q.neg
  smul := fun r q => Q.mul (r.toFun (DSpace.dih n)) q
  add_assoc := QRing.add_assoc
  zero_add := QRing.zero_add
  add_zero := QRing.add_zero
  add_left_neg := QRing.add_left_neg
  add_comm := QRing.add_comm
  smul_add := fun r => QRing.left_distrib (r.toFun (DSpace.dih n))
  add_smul := fun r s => QRing.right_distrib (r.toFun (DSpace.dih n)) (s.toFun (DSpace.dih n))
  mul_smul := fun r s => QRing.mul_assoc (r.toFun (DSpace.dih n)) (s.toFun (DSpace.dih n))
  one_smul := QRing.one_mul

private def qModIncl (n : Nat) : DModHom (QModAt n) SphereMod where
  toFun := fun q => scaleDih n q
  map_zero := scaleDih_zero n
  map_add := scaleDih_add n
  map_smul := fun r q => by
    apply contQ_ext; intro x
    cases x with
    | o2 => exact (q_mul_zero (r.toFun DSpace.o2)).symm
    | dih m =>
      show (if m = n then Q.mul (r.toFun (DSpace.dih n)) q else Q.zero) =
           Q.mul (r.toFun (DSpace.dih m)) (if m = n then q else Q.zero)
      if hmn : m = n then
        subst hmn; simp only [↓reduceIte]
      else
        simp only [hmn, ↓reduceIte]
        exact (q_mul_zero _).symm

private def qModRetr (n : Nat) : DModHom SphereMod (QModAt n) where
  toFun := fun f => f.toFun (DSpace.dih n)
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def qModInjEF (n : Nat) : DModHom (QModAt n) EFMod where
  toFun := fun q => ⟨scaleDih n q, rfl⟩
  map_zero := Subtype.ext (scaleDih_zero n)
  map_add := fun q₁ q₂ => Subtype.ext (scaleDih_add n q₁ q₂)
  map_smul := fun r q => Subtype.ext ((qModIncl n).map_smul r q)

private theorem ef_fin_sum_eq_self (a : EFMod.carrier) (N : Nat)
    (hN : ∀ n : Nat, N ≤ n → a.1.toFun (DSpace.dih n) = Q.zero) :
    (List.range N).foldl
      (fun acc n => EFMod.add acc ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩)
      EFMod.zero = a := by
  have heval : ∀ (k : Nat) (x : DSpace),
      ((List.range k).foldl
        (fun acc n => EFMod.add acc ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩)
        EFMod.zero).1.toFun x =
      match x with
      | DSpace.o2 => Q.zero
      | DSpace.dih m => if m < k then a.1.toFun (DSpace.dih m) else Q.zero := by
    intro k
    induction k with
    | zero =>
      intro x
      cases x with
      | o2 => rfl
      | dih m =>
        have hnot : ¬ (m < 0) := by omega
        simp only [List.range_zero, List.foldl_nil, hnot, ↓reduceIte]
        rfl
    | succ j ih =>
      intro x
      rw [List.range_succ, List.foldl_append]
      dsimp only [List.foldl]
      show Q.add (((List.range j).foldl _ EFMod.zero).1.toFun x)
                 ((scaleDih j (a.1.toFun (DSpace.dih j))).toFun x) = _
      rw [ih x]
      cases x with
      | o2 => exact QRing.zero_add Q.zero
      | dih m =>
        show Q.add (if m < j then a.1.toFun (DSpace.dih m) else Q.zero)
                   (if m = j then a.1.toFun (DSpace.dih j) else Q.zero) =
             if m < j + 1 then a.1.toFun (DSpace.dih m) else Q.zero
        if hmj : m < j then
          have hne : m ≠ j := by omega
          have hlt : m < j + 1 := by omega
          simp only [hmj, hne, hlt, ↓reduceIte]
          exact QRing.add_zero _
        else
          if heq : m = j then
            subst heq
            have hlt : m < m + 1 := by omega
            simp only [hmj, hlt, ↓reduceIte]
            exact QRing.zero_add _
          else
            have hlt : ¬ (m < j + 1) := by omega
            simp only [hmj, heq, hlt, ↓reduceIte]
            exact QRing.zero_add Q.zero
  apply Subtype.ext
  apply contQ_ext
  intro x
  rw [heval N x]
  cases x with
  | o2 => exact a.2.symm
  | dih m =>
    if hm : m < N then
      simp only [hm, ↓reduceIte]
    else
      simp only [hm, ↓reduceIte]
      exact (hN m (by omega)).symm

private theorem dMod_foldl_add_hom {M N : DMod} (g : DModHom M N)
    (L : List Nat) (f : Nat → M.carrier) (init : M.carrier) :
    g.toFun (L.foldl (fun acc m => M.add acc (f m)) init) =
      L.foldl (fun acc m => N.add acc (g.toFun (f m))) (g.toFun init) := by
  induction L generalizing init with
  | nil => rfl
  | cons a tl ih =>
    dsimp only [List.foldl]
    rw [ih (M.add init (f a)), g.map_add]

private theorem dMod_foldl_smul {M : DMod} (r : ContQ DTop)
    (L : List Nat) (f : Nat → M.carrier) (init : M.carrier) :
    M.smul r (L.foldl (fun acc m => M.add acc (f m)) init) =
      L.foldl (fun acc m => M.add acc (M.smul r (f m))) (M.smul r init) := by
  induction L generalizing init with
  | nil => rfl
  | cons a tl ih =>
    dsimp only [List.foldl]
    rw [ih (M.add init (f a)), M.smul_add]

private theorem dMod_foldl_add_combine {M : DMod}
    (L : List Nat) (f g : Nat → M.carrier) (init₁ init₂ : M.carrier) :
    M.add (L.foldl (fun acc m => M.add acc (f m)) init₁)
          (L.foldl (fun acc m => M.add acc (g m)) init₂) =
      L.foldl (fun acc m => M.add acc (M.add (f m) (g m))) (M.add init₁ init₂) := by
  induction L generalizing init₁ init₂ with
  | nil => rfl
  | cons a tl ih =>
    dsimp only [List.foldl]
    rw [ih (M.add init₁ (f a)) (M.add init₂ (g a))]
    congr 1
    rw [M.add_assoc, ← M.add_assoc (f a), M.add_comm (f a) init₂,
        M.add_assoc init₂, ← M.add_assoc]

private theorem dMod_foldl_range_extend {Y : DMod} (f : Nat → Y.carrier)
    (N₁ N₂ : Nat) (hle : N₁ ≤ N₂) (hz : ∀ n : Nat, N₁ ≤ n → f n = Y.zero) :
    (List.range N₁).foldl (fun acc n => Y.add acc (f n)) Y.zero =
      (List.range N₂).foldl (fun acc n => Y.add acc (f n)) Y.zero := by
  induction N₂ with
  | zero =>
    have h0 : N₁ = 0 := by omega
    subst h0; rfl
  | succ k ih =>
    if hle' : N₁ ≤ k then
      rw [List.range_succ, List.foldl_append]
      dsimp only [List.foldl]
      rw [hz k hle', Y.add_zero]
      exact ih hle'
    else
      have heq : N₁ = k + 1 := by omega
      subst heq; rfl

private theorem dMod_foldl_range_indep {Y : DMod} (f : Nat → Y.carrier)
    (N₁ N₂ : Nat)
    (hz₁ : ∀ n : Nat, N₁ ≤ n → f n = Y.zero)
    (hz₂ : ∀ n : Nat, N₂ ≤ n → f n = Y.zero) :
    (List.range N₁).foldl (fun acc n => Y.add acc (f n)) Y.zero =
      (List.range N₂).foldl (fun acc n => Y.add acc (f n)) Y.zero := by
  exact (dMod_foldl_range_extend f N₁ (Nat.max N₁ N₂) (Nat.le_max_left N₁ N₂) hz₁).trans
    (dMod_foldl_range_extend f N₂ (Nat.max N₁ N₂) (Nat.le_max_right N₁ N₂) hz₂).symm

private noncomputable def efCoprod : CompactCountableCoprod DModCat QModAt where
  coprod := EFMod
  inj := qModInjEF
  desc := fun {Y} f =>
    { toFun := fun a =>
        let N := Classical.choose (a.1.cont Q.zero a.2)
        (List.range N).foldl (fun acc n => Y.add acc ((f n).toFun (a.1.toFun (DSpace.dih n)))) Y.zero
      map_zero := by
        dsimp only
        exact (dMod_foldl_range_indep
          (fun n => (f n).toFun Q.zero)
          (Classical.choose (EFMod.zero.1.cont Q.zero EFMod.zero.2)) 0
          (fun n _ => (f n).map_zero)
          (fun n _ => (f n).map_zero)).trans rfl
      map_add := fun a b => by
        dsimp only
        let Na := Classical.choose (a.1.cont Q.zero a.2)
        let Nb := Classical.choose (b.1.cont Q.zero b.2)
        let Nab := Classical.choose ((EFMod.add a b).1.cont Q.zero (EFMod.add a b).2)
        have hNa : ∀ n, Na ≤ n → a.1.toFun (DSpace.dih n) = Q.zero :=
          Classical.choose_spec (a.1.cont Q.zero a.2)
        have hNb : ∀ n, Nb ≤ n → b.1.toFun (DSpace.dih n) = Q.zero :=
          Classical.choose_spec (b.1.cont Q.zero b.2)
        have hNab : ∀ n, Nab ≤ n → (EFMod.add a b).1.toFun (DSpace.dih n) = Q.zero :=
          Classical.choose_spec ((EFMod.add a b).1.cont Q.zero (EFMod.add a b).2)
        let M := Nat.max Nab (Nat.max Na Nb)
        have h1 : (List.range Nab).foldl
            (fun acc n => Y.add acc ((f n).toFun ((EFMod.add a b).1.toFun (DSpace.dih n)))) Y.zero =
          (List.range M).foldl
            (fun acc n => Y.add acc ((f n).toFun ((EFMod.add a b).1.toFun (DSpace.dih n)))) Y.zero :=
          dMod_foldl_range_extend (Y := Y) _ Nab M (Nat.le_max_left _ _)
            (fun n hn => (congrArg (f n).toFun (hNab n hn)).trans (f n).map_zero)
        have h2 : (List.range Na).foldl
            (fun acc n => Y.add acc ((f n).toFun (a.1.toFun (DSpace.dih n)))) Y.zero =
          (List.range M).foldl
            (fun acc n => Y.add acc ((f n).toFun (a.1.toFun (DSpace.dih n)))) Y.zero :=
          dMod_foldl_range_extend (Y := Y) _ Na M
            (Nat.le_trans (Nat.le_max_left Na Nb) (Nat.le_max_right _ _))
            (fun n hn => (congrArg (f n).toFun (hNa n hn)).trans (f n).map_zero)
        have h3 : (List.range Nb).foldl
            (fun acc n => Y.add acc ((f n).toFun (b.1.toFun (DSpace.dih n)))) Y.zero =
          (List.range M).foldl
            (fun acc n => Y.add acc ((f n).toFun (b.1.toFun (DSpace.dih n)))) Y.zero :=
          dMod_foldl_range_extend (Y := Y) _ Nb M
            (Nat.le_trans (Nat.le_max_right Na Nb) (Nat.le_max_right _ _))
            (fun n hn => (congrArg (f n).toFun (hNb n hn)).trans (f n).map_zero)
        have hfn : (fun n => (f n).toFun ((EFMod.add a b).1.toFun (DSpace.dih n))) =
            (fun n => Y.add ((f n).toFun (a.1.toFun (DSpace.dih n)))
                            ((f n).toFun (b.1.toFun (DSpace.dih n)))) := by
          funext n
          exact (f n).map_add _ _
        have hcomb := dMod_foldl_add_combine (M := Y) (List.range M)
          (fun n => (f n).toFun (a.1.toFun (DSpace.dih n)))
          (fun n => (f n).toFun (b.1.toFun (DSpace.dih n))) Y.zero Y.zero
        rw [Y.zero_add] at hcomb
        have hstep : (List.range M).foldl
            (fun acc n => Y.add acc ((f n).toFun ((EFMod.add a b).1.toFun (DSpace.dih n)))) Y.zero =
            Y.add ((List.range M).foldl (fun acc n => Y.add acc ((f n).toFun (a.1.toFun (DSpace.dih n)))) Y.zero)
                  ((List.range M).foldl (fun acc n => Y.add acc ((f n).toFun (b.1.toFun (DSpace.dih n)))) Y.zero) :=
          (congrArg (fun fn => (List.range M).foldl (fun acc n => Y.add acc (fn n)) Y.zero) hfn).trans hcomb.symm
        exact h1.trans (hstep.trans (congr (congrArg Y.add h2.symm) h3.symm))
      map_smul := fun r a => by
        dsimp only
        let Na := Classical.choose (a.1.cont Q.zero a.2)
        let Nra := Classical.choose ((EFMod.smul r a).1.cont Q.zero (EFMod.smul r a).2)
        have hNa : ∀ n, Na ≤ n → a.1.toFun (DSpace.dih n) = Q.zero :=
          Classical.choose_spec (a.1.cont Q.zero a.2)
        have hNra : ∀ n, Nra ≤ n → (EFMod.smul r a).1.toFun (DSpace.dih n) = Q.zero :=
          Classical.choose_spec ((EFMod.smul r a).1.cont Q.zero (EFMod.smul r a).2)
        let M := Nat.max Nra Na
        have h1 : (List.range Nra).foldl
            (fun acc n => Y.add acc ((f n).toFun ((EFMod.smul r a).1.toFun (DSpace.dih n)))) Y.zero =
          (List.range M).foldl
            (fun acc n => Y.add acc ((f n).toFun ((EFMod.smul r a).1.toFun (DSpace.dih n)))) Y.zero :=
          dMod_foldl_range_extend (Y := Y) _ Nra M (Nat.le_max_left _ _)
            (fun n hn => (congrArg (f n).toFun (hNra n hn)).trans (f n).map_zero)
        have h2 : (List.range Na).foldl
            (fun acc n => Y.add acc ((f n).toFun (a.1.toFun (DSpace.dih n)))) Y.zero =
          (List.range M).foldl
            (fun acc n => Y.add acc ((f n).toFun (a.1.toFun (DSpace.dih n)))) Y.zero :=
          dMod_foldl_range_extend (Y := Y) _ Na M (Nat.le_max_right _ _)
            (fun n hn => (congrArg (f n).toFun (hNa n hn)).trans (f n).map_zero)
        have hzY : Y.smul r Y.zero = Y.zero := by
          have h := Y.smul_add r Y.zero Y.zero
          rw [Y.zero_add] at h
          have h' := congrArg (Y.add (Y.neg (Y.smul r Y.zero))) h
          rw [Y.add_left_neg, ← Y.add_assoc, Y.add_left_neg, Y.zero_add] at h'
          exact h'.symm
        have hfn : (fun n => (f n).toFun ((EFMod.smul r a).1.toFun (DSpace.dih n))) =
            (fun n => Y.smul r ((f n).toFun (a.1.toFun (DSpace.dih n)))) := by
          funext n
          exact (f n).map_smul r _
        have hsm := dMod_foldl_smul (M := Y) r (List.range M)
          (fun n => (f n).toFun (a.1.toFun (DSpace.dih n))) Y.zero
        rw [hzY] at hsm
        have hstep : (List.range M).foldl
            (fun acc n => Y.add acc ((f n).toFun ((EFMod.smul r a).1.toFun (DSpace.dih n)))) Y.zero =
            Y.smul r ((List.range M).foldl (fun acc n => Y.add acc ((f n).toFun (a.1.toFun (DSpace.dih n)))) Y.zero) :=
          (congrArg (fun fn => (List.range M).foldl (fun acc n => Y.add acc (fn n)) Y.zero) hfn).trans hsm.symm
        exact h1.trans (hstep.trans (congrArg (Y.smul r) h2.symm)) }
  desc_inj := fun {Y} f n => by
    apply dModHom_ext
    intro q
    dsimp only [DModCat, qModInjEF]
    let N := Classical.choose ((scaleDih n q).cont Q.zero rfl)
    have hN : ∀ m, N ≤ m → (scaleDih n q).toFun (DSpace.dih m) = Q.zero :=
      Classical.choose_spec ((scaleDih n q).cont Q.zero rfl)
    have h1 := dMod_foldl_range_indep (Y := Y)
      (fun m => (f m).toFun ((scaleDih n q).toFun (DSpace.dih m))) N (n + 1)
      (fun m hm => (congrArg (f m).toFun (hN m hm)).trans (f m).map_zero)
      (fun m hm => by
        have hne : m ≠ n := by omega
        show (f m).toFun (if m = n then q else Q.zero) = Y.zero
        simp only [hne, ↓reduceIte]
        exact (f m).map_zero)
    rw [h1]
    have hzero : ∀ k : Nat, k ≤ n →
        (List.range k).foldl
          (fun acc m => Y.add acc ((f m).toFun ((scaleDih n q).toFun (DSpace.dih m)))) Y.zero =
        Y.zero := by
      intro k hk
      induction k with
      | zero => rfl
      | succ j ih =>
        rw [List.range_succ, List.foldl_append]
        dsimp only [List.foldl]
        rw [ih (by omega)]
        have hne : j ≠ n := by omega
        show Y.add Y.zero ((f j).toFun (if j = n then q else Q.zero)) = Y.zero
        simp only [hne, ↓reduceIte]
        exact (congrArg (Y.add Y.zero) (f j).map_zero).trans (Y.zero_add Y.zero)
    rw [List.range_succ, List.foldl_append]
    dsimp only [List.foldl]
    rw [hzero n (Nat.le_refl n)]
    show Y.add Y.zero ((f n).toFun (if n = n then q else Q.zero)) = (f n).toFun q
    simp only [↓reduceIte, Y.zero_add]
  desc_uniq := fun {Y} g₁ g₂ heq => by
    apply dModHom_ext
    intro a
    rcases a.1.cont Q.zero a.2 with ⟨N, hN⟩
    have hsum := ef_fin_sum_eq_self a N hN
    have hfn : (fun n => g₁.toFun ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩) =
        (fun n => g₂.toFun ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩) := by
      funext n
      exact congrArg (fun k => k.toFun (a.1.toFun (DSpace.dih n))) (heq n)
    have h1 := dMod_foldl_add_hom g₁ (List.range N)
      (fun n => ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩) EFMod.zero
    have h2 := dMod_foldl_add_hom g₂ (List.range N)
      (fun n => ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩) EFMod.zero
    rw [hsum, g₁.map_zero] at h1
    rw [hsum, g₂.map_zero] at h2
    exact h1.trans ((congrArg (fun fn => (List.range N).foldl (fun acc n => Y.add acc (fn n)) Y.zero) hfn).trans h2.symm)
  compact := fun n h => by
    let v : EFMod.carrier := h.toFun Q.one
    rcases v.1.cont Q.zero v.2 with ⟨N, hN⟩
    have hve : EFMod.smul (eDih n) v = v := by
      have h1 := h.map_smul (eDih n) Q.one
      have h2 : (QModAt n).smul (eDih n) Q.one = Q.one := by
        show Q.mul (if n = n then Q.one else Q.zero) Q.one = Q.one
        simp only [↓reduceIte]; exact QRing.one_mul Q.one
      rw [h2] at h1; exact h1.symm
    let c : ∀ m : Nat, DModHom (QModAt n) (QModAt m) := fun m =>
      { toFun := fun q => Q.mul (v.1.toFun (DSpace.dih m)) q
        map_zero := q_mul_zero _
        map_add := fun x y => QRing.left_distrib (v.1.toFun (DSpace.dih m)) x y
        map_smul := fun r q => by
          show Q.mul (v.1.toFun (DSpace.dih m)) (Q.mul (r.toFun (DSpace.dih n)) q) =
               Q.mul (r.toFun (DSpace.dih m)) (Q.mul (v.1.toFun (DSpace.dih m)) q)
          if hmn : m = n then
            subst hmn
            exact (QRing.mul_assoc (v.1.toFun (DSpace.dih m)) (r.toFun (DSpace.dih m)) q).symm.trans
              ((congrArg (fun z => Q.mul z q) (q_mul_comm (v.1.toFun (DSpace.dih m)) (r.toFun (DSpace.dih m)))).trans
                (QRing.mul_assoc (r.toFun (DSpace.dih m)) (v.1.toFun (DSpace.dih m)) q))
          else
            have hvm0 : v.1.toFun (DSpace.dih m) = Q.zero := by
              have hval := congrArg (fun k => k.1.toFun (DSpace.dih m)) hve
              dsimp only [EFMod] at hval
              have hl : Q.mul (if m = n then Q.one else Q.zero) (v.1.toFun (DSpace.dih m)) = Q.zero := by
                simp only [hmn, ↓reduceIte]; exact q_zero_mul _
              exact hval.symm.trans hl
            have hl : Q.mul (v.1.toFun (DSpace.dih m)) (Q.mul (r.toFun (DSpace.dih n)) q) = Q.zero :=
              (congrArg (fun z => Q.mul z _) hvm0).trans (q_zero_mul _)
            have hr : Q.mul (r.toFun (DSpace.dih m)) (Q.mul (v.1.toFun (DSpace.dih m)) q) = Q.zero :=
              (congrArg (fun z => Q.mul (r.toFun (DSpace.dih m)) (Q.mul z q)) hvm0).trans
                ((congrArg (Q.mul (r.toFun (DSpace.dih m))) (q_zero_mul q)).trans (q_mul_zero _))
            exact hl.trans hr.symm }
    refine ⟨N, c, ?_⟩
    apply dModHom_ext
    intro q
    have hq : h.toFun q = EFMod.smul (scaleDih n q) v := by
      have h1 := h.map_smul (scaleDih n q) Q.one
      have h2 : (QModAt n).smul (scaleDih n q) Q.one = q := by
        show Q.mul (if n = n then q else Q.zero) Q.one = q
        simp only [↓reduceIte]
        exact QRing.mul_one q
      rw [h2] at h1
      exact h1
    have hfold_eval : ∀ (k : Nat),
        ((List.range k).foldl
          (fun acc m => DModCat.add acc (DModCat.comp (qModInjEF m) (c m)))
          (DModCat.zero (QModAt n) EFMod)).toFun q =
        (List.range k).foldl
          (fun acc m => EFMod.add acc ⟨scaleDih m (Q.mul (v.1.toFun (DSpace.dih m)) q), rfl⟩)
          EFMod.zero := by
      intro k
      induction k with
      | zero => rfl
      | succ j ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_append]
        dsimp only [List.foldl]
        show EFMod.add (((List.range j).foldl _ (DModCat.zero (QModAt n) EFMod)).toFun q) _ = _
        rw [ih]
        rfl
    rw [hfold_eval N]
    have hv_eq : ∀ m : Nat,
        Q.mul (v.1.toFun (DSpace.dih m)) q = (h.toFun q).1.toFun (DSpace.dih m) := by
      intro m
      rw [hq]
      show Q.mul (v.1.toFun (DSpace.dih m)) q =
           Q.mul (if m = n then q else Q.zero) (v.1.toFun (DSpace.dih m))
      if hmn : m = n then
        subst hmn
        simp only [↓reduceIte]
        exact q_mul_comm _ _
      else
        simp only [hmn, ↓reduceIte, q_zero_mul]
        have hvm0 : v.1.toFun (DSpace.dih m) = Q.zero := by
          have hval := congrArg (fun k => k.1.toFun (DSpace.dih m)) hve
          dsimp only [EFMod] at hval
          have hl : Q.mul (if m = n then Q.one else Q.zero) (v.1.toFun (DSpace.dih m)) = Q.zero := by
            simp only [hmn, ↓reduceIte]; exact q_zero_mul _
          exact hval.symm.trans hl
        exact (congrArg (fun z => Q.mul z q) hvm0).trans (q_zero_mul q)
    have hfn : (fun m => (⟨scaleDih m (Q.mul (v.1.toFun (DSpace.dih m)) q), rfl⟩ : EFMod.carrier)) =
        (fun m => ⟨scaleDih m ((h.toFun q).1.toFun (DSpace.dih m)), rfl⟩) := by
      funext m
      exact Subtype.ext (congrArg (scaleDih m) (hv_eq m))
    have hN' : ∀ m : Nat, N ≤ m → (h.toFun q).1.toFun (DSpace.dih m) = Q.zero := by
      intro m hm
      exact (hv_eq m).symm.trans ((congrArg (fun z => Q.mul z q) (hN m hm)).trans (q_zero_mul q))
    exact (ef_fin_sum_eq_self (h.toFun q) N hN').symm.trans
      (congrArg (fun fn => (List.range N).foldl (fun acc m => EFMod.add acc (fn m)) EFMod.zero) hfn.symm)

private noncomputable def greenleesModel : DihedralStableModel DModCat where
  S := SphereMod
  tomDieck := {
    toHom := {
      toFun := fun phi => phi.toFun (ContQRing DTop).one
      map_zero := rfl
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun phi psi => by
        show phi.toFun (psi.toFun (ContQRing DTop).one) =
             (ContQRing DTop).mul (phi.toFun (ContQRing DTop).one) (psi.toFun (ContQRing DTop).one)
        have h : phi.toFun ((ContQRing DTop).mul (psi.toFun (ContQRing DTop).one) (ContQRing DTop).one) =
            (ContQRing DTop).mul (psi.toFun (ContQRing DTop).one) (phi.toFun (ContQRing DTop).one) :=
          phi.map_smul (psi.toFun (ContQRing DTop).one) (ContQRing DTop).one
        exact (congrArg phi.toFun ((ContQRing DTop).mul_one (psi.toFun (ContQRing DTop).one)).symm).trans
          (h.trans (contD_mul_comm _ _)) }
    invHom := {
      toFun := fun r =>
        { toFun := fun x => (ContQRing DTop).mul r x
          map_zero := by
            apply contQ_ext; intro d; exact q_mul_zero _
          map_add := fun x y => (ContQRing DTop).left_distrib r x y
          map_smul := fun s x =>
            ((ContQRing DTop).mul_assoc r s x).symm.trans
              ((congrArg (fun k => (ContQRing DTop).mul k x) (contD_mul_comm r s)).trans
                ((ContQRing DTop).mul_assoc s r x)) }
      map_zero := by
        apply dModHom_ext; intro x; apply contQ_ext; intro d; exact q_zero_mul _
      map_one := by
        apply dModHom_ext; intro x; exact (ContQRing DTop).one_mul x
      map_add := fun r s => by
        apply dModHom_ext; intro x; exact (ContQRing DTop).right_distrib r s x
      map_mul := fun r s => by
        apply dModHom_ext; intro x; exact (ContQRing DTop).mul_assoc r s x }
    left_inv := fun phi => by
      apply dModHom_ext; intro x
      have h : phi.toFun ((ContQRing DTop).mul x (ContQRing DTop).one) =
          (ContQRing DTop).mul x (phi.toFun (ContQRing DTop).one) :=
        phi.map_smul x (ContQRing DTop).one
      exact (contD_mul_comm (phi.toFun (ContQRing DTop).one) x).trans
        (h.symm.trans (congrArg phi.toFun ((ContQRing DTop).mul_one x)))
    right_inv := fun r => (ContQRing DTop).mul_one r }
  split := fun n =>
    { obj := QModAt n
      incl := qModIncl n
      retr := qModRetr n
      retr_incl := by
        apply dModHom_ext; intro q
        show (if n = n then q else Q.zero) = q
        simp only [↓reduceIte]
      incl_retr := by
        apply dModHom_ext; intro f
        exact (eDih_mul_eq_scaleDih n f).symm }
  EF := efCoprod

private theorem pillar3_concrete_greenlees_model :
    (∃ M : DihedralStableModel DModCat, M.S = SphereMod ∧ M.EF.coprod = EFMod) ∧
    (∀ a b : EFMod.carrier, efIncl.toFun a = efIncl.toFun b → a = b) ∧
    (∀ f : SphereMod.carrier, sphereToEtilde.toFun f = Q.zero ↔ ∃ a : EFMod.carrier, efIncl.toFun a = f) ∧
    (∀ q : Q, ∃ f : SphereMod.carrier, sphereToEtilde.toFun f = q) ∧
    (∀ psi : DModHom EFMod EtildeFMod, psi = DModCat.zero EFMod EtildeFMod) ∧
    (∀ f g : ContQ DTop, restrictDToOpen.toFun f = restrictDToOpen.toFun g → f = g) ∧
    (∃ h : ContQ DOpenTop, ∀ f : ContQ DTop, restrictDToOpen.toFun f ≠ h) := by
  refine ⟨⟨greenleesModel, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Subtype.ext hab
  · intro f
    constructor
    · intro hf
      exact ⟨⟨f, hf⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  · intro q
    exact ⟨⟨fun _ => q, fun r h => ⟨0, fun _ _ => h⟩⟩, rfl⟩
  · intro psi
    apply dModHom_ext
    intro a
    rcases a.1.cont Q.zero a.2 with ⟨N, hN⟩
    have hsum := ef_fin_sum_eq_self a N hN
    have hzero : ∀ k : Nat,
        (List.range k).foldl
          (fun acc n => EtildeFMod.add acc (psi.toFun ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩))
          EtildeFMod.zero = EtildeFMod.zero := by
      intro k
      induction k with
      | zero => rfl
      | succ j ih =>
        rw [List.range_succ, List.foldl_append]
        dsimp only [List.foldl]
        rw [ih]
        have hsmul : EFMod.smul (eDih j) ⟨scaleDih j (a.1.toFun (DSpace.dih j)), rfl⟩ =
            ⟨scaleDih j (a.1.toFun (DSpace.dih j)), rfl⟩ := by
          apply Subtype.ext
          show (ContQRing DTop).mul (eDih j) (scaleDih j (a.1.toFun (DSpace.dih j))) =
               scaleDih j (a.1.toFun (DSpace.dih j))
          rw [eDih_mul_eq_scaleDih]
          apply contQ_ext; intro x; cases x with
          | o2 => rfl
          | dih m =>
            show (if m = j then (if j = j then a.1.toFun (DSpace.dih j) else Q.zero) else Q.zero) =
                 if m = j then a.1.toFun (DSpace.dih j) else Q.zero
            simp only [↓reduceIte]
        have hpsi : psi.toFun ⟨scaleDih j (a.1.toFun (DSpace.dih j)), rfl⟩ = Q.zero :=
          (congrArg psi.toFun hsmul.symm).trans ((psi.map_smul _ _).trans (q_zero_mul _))
        rw [hpsi]
        exact QRing.zero_add Q.zero
    have hstep := dMod_foldl_add_hom psi (List.range N)
      (fun n => ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩) EFMod.zero
    rw [hsum, psi.map_zero] at hstep
    exact hstep.trans (hzero N)
  · intro f g hfg
    apply contQ_ext
    intro x
    have hdih : ∀ n : Nat, f.toFun (DSpace.dih n) = g.toFun (DSpace.dih n) :=
      fun n => congrArg (fun k => k.toFun n) hfg
    cases x with
    | dih n => exact hdih n
    | o2 =>
      rcases f.cont (f.toFun DSpace.o2) rfl with ⟨Nf, hNf⟩
      rcases g.cont (g.toFun DSpace.o2) rfl with ⟨Ng, hNg⟩
      let M := Nat.max Nf Ng
      have hfM := hNf M (Nat.le_max_left Nf Ng)
      have hgM := hNg M (Nat.le_max_right Nf Ng)
      exact hfM.symm.trans ((hdih M).trans hgM)
  · refine ⟨⟨fun n => if n % 2 = 0 then Q.one else Q.neg Q.one, fun _ => trivial⟩, ?_⟩
    intro f hf
    rcases f.cont (f.toFun DSpace.o2) rfl with ⟨N, hN⟩
    have h2N : f.toFun (DSpace.dih (2 * N)) = f.toFun DSpace.o2 := hN (2 * N) (by omega)
    have h2N1 : f.toFun (DSpace.dih (2 * N + 1)) = f.toFun DSpace.o2 := hN (2 * N + 1) (by omega)
    have hev : f.toFun (DSpace.dih (2 * N)) = Q.one := by
      have h := congrArg (fun k => k.toFun (2 * N)) hf
      dsimp only [restrictDToOpen] at h
      have hm : (2 * N) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte] at h
      exact h
    have hod : f.toFun (DSpace.dih (2 * N + 1)) = Q.neg Q.one := by
      have h := congrArg (fun k => k.toFun (2 * N + 1)) hf
      dsimp only [restrictDToOpen] at h
      have hm : ¬ ((2 * N + 1) % 2 = 0) := by omega
      simp only [hm, ↓reduceIte] at h
      exact h
    exact q_neg_one_ne_one (hod.symm.trans (h2N1.trans (h2N.symm.trans hev)))

/-! ### 5. Pillar 4: Geometric Fixed Points Detection -/

private theorem pillar4_geometric_fixed_points :
    (∀ n : Nat,
      (∃ (toQ : PhiDih n EFMod → Q) (fromQ : Q → PhiDih n EFMod),
        (∀ x, fromQ (toQ x) = x) ∧ (∀ q, toQ (fromQ q) = q)) ∧
      (∃ (toQ : PhiDih n SphereMod → Q) (fromQ : Q → PhiDih n SphereMod),
        (∀ x, fromQ (toQ x) = x) ∧ (∀ q, toQ (fromQ q) = q))) ∧
    PhiO2Vanishes EFMod ∧
    (¬ PhiO2Vanishes SphereMod) ∧
    (∀ (phi₁ phi₂ : DModHom EFMod EFMod),
      (∀ n : Nat,
        (phi₁.toFun ⟨eDih n, rfl⟩).1.toFun (DSpace.dih n) =
        (phi₂.toFun ⟨eDih n, rfl⟩).1.toFun (DSpace.dih n)) →
      phi₁ = phi₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    constructor
    · refine ⟨fun x => x.1.1.toFun (DSpace.dih n),
        fun q => ⟨⟨scaleDih n q, rfl⟩, by
          apply Subtype.ext
          show (ContQRing DTop).mul (eDih n) (scaleDih n q) = scaleDih n q
          rw [eDih_mul_eq_scaleDih]
          apply contQ_ext; intro x; cases x with
          | o2 => rfl
          | dih m =>
            show (if m = n then (if n = n then q else Q.zero) else Q.zero) =
                 if m = n then q else Q.zero
            simp only [↓reduceIte]⟩, ?_, ?_⟩
      · intro x
        apply Subtype.ext
        apply Subtype.ext
        have hx := congrArg Subtype.val x.2
        exact (eDih_mul_eq_scaleDih n x.1.1).symm.trans hx
      · intro q
        show (if n = n then q else Q.zero) = q
        simp only [↓reduceIte]
    · refine ⟨fun x => x.1.toFun (DSpace.dih n),
        fun q => ⟨scaleDih n q, by
          show (ContQRing DTop).mul (eDih n) (scaleDih n q) = scaleDih n q
          rw [eDih_mul_eq_scaleDih]
          apply contQ_ext; intro x; cases x with
          | o2 => rfl
          | dih m =>
            show (if m = n then (if n = n then q else Q.zero) else Q.zero) =
                 if m = n then q else Q.zero
            simp only [↓reduceIte]⟩, ?_, ?_⟩
      · intro x
        apply Subtype.ext
        exact (eDih_mul_eq_scaleDih n x.1).symm.trans x.2
      · intro q
        show (if n = n then q else Q.zero) = q
        simp only [↓reduceIte]
  · intro a
    rcases a.1.cont Q.zero a.2 with ⟨N, hN⟩
    let chiN : ContQ DTop :=
      ⟨fun x => match x with | DSpace.o2 => Q.zero | DSpace.dih n => if n < N then Q.one else Q.zero,
       fun q h => ⟨N, fun n hn => by
         have hnot : ¬ (n < N) := by omega
         simp only [hnot, ↓reduceIte]
         exact h⟩⟩
    refine ⟨⟨chiN, rfl⟩, ?_⟩
    apply Subtype.ext
    apply contQ_ext
    intro x
    cases x with
    | o2 => exact (q_zero_mul _).trans a.2.symm
    | dih m =>
      show Q.mul (if m < N then Q.one else Q.zero) (a.1.toFun (DSpace.dih m)) =
           a.1.toFun (DSpace.dih m)
      if hm : m < N then
        simp only [hm, ↓reduceIte]
        exact QRing.one_mul _
      else
        simp only [hm, ↓reduceIte]
        exact (q_zero_mul _).trans (hN m (by omega)).symm
  · intro h
    rcases h (ContQRing DTop).one with ⟨f, hf⟩
    have hval := congrArg (fun k => k.toFun DSpace.o2) hf
    dsimp only [SphereMod] at hval
    have h0 : Q.mul (f.1.toFun DSpace.o2) Q.one = Q.zero := by
      rw [f.2]
      exact q_zero_mul Q.one
    exact q_zero_ne_one (h0.symm.trans hval)
  · intro phi₁ phi₂ hdeg
    apply dModHom_ext
    intro a
    rcases a.1.cont Q.zero a.2 with ⟨N, hN⟩
    have hsum := ef_fin_sum_eq_self a N hN
    have hterm : ∀ n : Nat,
        phi₁.toFun ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩ =
        phi₂.toFun ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩ := by
      intro n
      have hsc : (⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩ : EFMod.carrier) =
          EFMod.smul (scaleDih n (a.1.toFun (DSpace.dih n))) ⟨eDih n, rfl⟩ := by
        apply Subtype.ext
        apply contQ_ext; intro x; cases x with
        | o2 => exact (q_zero_mul Q.zero).symm
        | dih m =>
          show (if m = n then a.1.toFun (DSpace.dih n) else Q.zero) =
               Q.mul (if m = n then a.1.toFun (DSpace.dih n) else Q.zero)
                     (if m = n then Q.one else Q.zero)
          split
          · exact (QRing.mul_one _).symm
          · exact (q_zero_mul Q.zero).symm
      have he_eq : phi₁.toFun ⟨eDih n, rfl⟩ = phi₂.toFun ⟨eDih n, rfl⟩ := by
        have h1 : EFMod.smul (eDih n) (phi₁.toFun ⟨eDih n, rfl⟩) = phi₁.toFun ⟨eDih n, rfl⟩ :=
          (phi₁.map_smul (eDih n) ⟨eDih n, rfl⟩).symm.trans
            (congrArg phi₁.toFun (Subtype.ext (eDih_mul_self n)))
        have h2 : EFMod.smul (eDih n) (phi₂.toFun ⟨eDih n, rfl⟩) = phi₂.toFun ⟨eDih n, rfl⟩ :=
          (phi₂.map_smul (eDih n) ⟨eDih n, rfl⟩).symm.trans
            (congrArg phi₂.toFun (Subtype.ext (eDih_mul_self n)))
        apply Subtype.ext
        have h1' : (ContQRing DTop).mul (eDih n) (phi₁.toFun ⟨eDih n, rfl⟩).1 =
            (phi₁.toFun ⟨eDih n, rfl⟩).1 := congrArg Subtype.val h1
        have h2' : (ContQRing DTop).mul (eDih n) (phi₂.toFun ⟨eDih n, rfl⟩).1 =
            (phi₂.toFun ⟨eDih n, rfl⟩).1 := congrArg Subtype.val h2
        rw [← h1', ← h2', eDih_mul_eq_scaleDih, eDih_mul_eq_scaleDih, hdeg n]
      exact (congrArg phi₁.toFun hsc).trans
        ((phi₁.map_smul _ _).trans
          ((congrArg (EFMod.smul _) he_eq).trans
            ((phi₂.map_smul _ _).symm.trans (congrArg phi₂.toFun hsc.symm))))
    have hfn : (fun n => phi₁.toFun ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩) =
        (fun n => phi₂.toFun ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩) :=
      funext hterm
    have h1 := dMod_foldl_add_hom phi₁ (List.range N)
      (fun n => ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩) EFMod.zero
    have h2 := dMod_foldl_add_hom phi₂ (List.range N)
      (fun n => ⟨scaleDih n (a.1.toFun (DSpace.dih n)), rfl⟩) EFMod.zero
    rw [hsum, phi₁.map_zero] at h1
    rw [hsum, phi₂.map_zero] at h2
    exact h1.trans ((congrArg (fun fn => (List.range N).foldl (fun acc n => EFMod.add acc (fn n)) EFMod.zero) hfn).trans h2.symm)

end Helpers

end OMA.S_mo_411860

theorem OMA.solution : type_of% @OMA.S_mo_411860.main :=
  ⟨OMA.S_mo_411860.pillar1_topology_and_splitting,
   OMA.S_mo_411860.pillar2_universal_categorical,
   OMA.S_mo_411860.pillar3_concrete_greenlees_model,
   OMA.S_mo_411860.pillar4_geometric_fixed_points⟩
