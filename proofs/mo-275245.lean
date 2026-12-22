import OMAStatements.S_mo_275245
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Int.Defs

open OMA.S_mo_275245

namespace OMA.P_mo_275245

lemma map_zero_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  calc f 0 = f 0 + f 0 + -f 0 := (add_neg_cancel_right (f 0) (f 0)).symm
    _ = f (0 + 0) + -f 0 := by rw [hf 0 0]
    _ = f 0 + -f 0 := by rw [add_zero]
    _ = 0 := add_neg_cancel (f 0)

lemma add_hom_zero_neg {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G → H) (hf : ∀ x y, f (x + y) = f x + f y) :
    f 0 = 0 ∧ ∀ x, f (-x) = -f x := by
  have hz : f 0 = 0 := map_zero_of_add f hf
  refine ⟨hz, fun x => ?_⟩
  have h1 : f (-x) + f x = 0 := by
    rw [← hf (-x) x, neg_add_cancel, hz]
  exact eq_neg_of_add_eq_zero_left h1

lemma idempotent_eq_zero {G : Type} [AddCommGroup G] (a : G) (h : a = a + a) : a = 0 := by
  calc a = a + 0 := (add_zero a).symm
    _ = a + (a + -a) := by rw [add_neg_cancel]
    _ = (a + a) + -a := (add_assoc a a (-a)).symm
    _ = a + -a := by rw [← h]
    _ = 0 := add_neg_cancel a

lemma posNeg_add_eq {G : Type} [AddCommGroup G] (a b c d e f : G)
    (heq : a + (e + f) = b + (c + d)) : a + -b = (c + -e) + (d + -f) := by
  calc a + -b = (a + (e + f)) + -(e + f) + -b := by rw [add_neg_cancel_right]
    _ = (b + (c + d)) + (-e + -f) + -b := by rw [heq, neg_add]
    _ = ((c + d) + (-e + -f)) + (b + -b) := by
      rw [add_assoc b, add_comm b, add_assoc]
    _ = ((c + -e) + (d + -f)) + 0 := by
      rw [add_neg_cancel]
      congr 1
      rw [add_assoc c d, add_comm d, add_assoc (-e) (-f) d, add_comm (-f) d,
        ← add_assoc c (-e) (d + -f)]
    _ = (c + -e) + (d + -f) := add_zero _

lemma part1_coneDiff :
    ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
      (dA : A → A) (dB : B → B) (f : A → B),
      (∀ x y, dA (x + y) = dA x + dA y) →
      (∀ x y, dB (x + y) = dB x + dB y) →
      (∀ x y, f (x + y) = f x + f y) →
      ((∀ p : A × B, coneDiff dA dB f (coneDiff dA dB f p) = (0, 0)) ↔
        ((∀ a, dA (dA a) = 0) ∧ (∀ b, dB (dB b) = 0) ∧ (∀ a, f (dA a) + dB (f a) = 0))) := by
  intro A B _ _ dA dB f hdA hdB hf
  have hdA0 : dA 0 = 0 := map_zero_of_add dA hdA
  have hdB0 : dB 0 = 0 := map_zero_of_add dB hdB
  have hf0 : f 0 = 0 := map_zero_of_add f hf
  constructor
  · intro h
    refine ⟨fun a => ?_, fun b => ?_, fun a => ?_⟩
    · exact congrArg Prod.fst (h (a, 0))
    · have h2 := congrArg Prod.snd (h (0, b))
      simpa [coneDiff, hdA0, hf0, hdB] using h2
    · have h2 := congrArg Prod.snd (h (a, 0))
      simpa [coneDiff, hdB0, hdB] using h2
  · rintro ⟨h1, h2, h3⟩ ⟨a, b⟩
    simp only [coneDiff, hdB, h1, h2, ← add_assoc, h3, zero_add, add_zero]

lemma part1_homotopy :
    ∀ (A : Type) [AddCommGroup A] (dA : A → A),
      (∀ x y, dA (x + y) = dA x + dA y) →
      ∀ p : A × A,
        let δ := coneDiff (fun a => -dA a) dA (fun a => a)
        (δ (coneIdHomotopy p)).1 + (coneIdHomotopy (δ p)).1 = p.1 ∧
        (δ (coneIdHomotopy p)).2 + (coneIdHomotopy (δ p)).2 = p.2 := by
  intro A _ dA hdA p
  have hdA0 : dA 0 = 0 := map_zero_of_add dA hdA
  dsimp only [coneDiff, coneIdHomotopy]
  constructor
  · rw [add_comm p.1 (dA p.2), ← add_assoc, neg_add_cancel, zero_add]
  · rw [hdA0, add_zero, add_zero]

lemma evalFree_append {Ob G : Type} [AddCommGroup G] (φ : Ob → G) (l1 l2 : List (Int × Ob)) :
    evalFree φ (l1 ++ l2) = evalFree φ l1 + evalFree φ l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, evalFree, zero_add]
  | cons a as ih => simp only [List.cons_append, evalFree, ih, add_assoc]

lemma zsmulGroup_neg {G : Type} [AddCommGroup G] (c : Int) (g : G) :
    zsmulGroup (-c) g = -zsmulGroup c g := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ n => rfl
  | negSucc n =>
    change nsmulGroup (n + 1) g = -(-(nsmulGroup (n + 1) g))
    exact (neg_neg _).symm

lemma evalFree_negFree {Ob G : Type} [AddCommGroup G] (φ : Ob → G) (l : List (Int × Ob)) :
    evalFree φ (negFree l) = -evalFree φ l := by
  induction l with
  | nil => exact neg_zero.symm
  | cons a as ih =>
    simp only [negFree, evalFree, ih, zsmulGroup_neg, neg_add]

lemma evalFree_singleton_one {Ob G : Type} [AddCommGroup G] (φ : Ob → G) (x : Ob) :
    evalFree φ [(1, x)] = φ x := by
  change nsmulGroup 1 (φ x) + 0 = φ x
  simp only [nsmulGroup, zero_add, add_zero]

lemma k0_add_assoc {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (x y z : K0 Ob Cone) :
    k0Add (k0Add x y) z = k0Add x (k0Add y z) := by
  induction x using Quot.ind with | _ l1 =>
  induction y using Quot.ind with | _ l2 =>
  induction z using Quot.ind with | _ l3 =>
  exact Quot.sound fun G _ φ _ => by
    simp only [evalFree_append, add_assoc]

lemma k0_add_comm {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (x y : K0 Ob Cone) :
    k0Add x y = k0Add y x := by
  induction x using Quot.ind with | _ l1 =>
  induction y using Quot.ind with | _ l2 =>
  exact Quot.sound fun G _ φ _ => by
    simp only [evalFree_append, add_comm]

lemma k0_zero_add {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (x : K0 Ob Cone) :
    k0Add k0Zero x = x := by
  induction x using Quot.ind with | _ l =>
  exact Quot.sound fun G _ φ _ => by
    simp only [evalFree_append, evalFree, zero_add]

lemma k0_add_zero {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (x : K0 Ob Cone) :
    k0Add x k0Zero = x := by
  rw [k0_add_comm, k0_zero_add]

lemma k0_neg_add {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (x : K0 Ob Cone) :
    k0Add (k0Neg x) x = k0Zero := by
  induction x using Quot.ind with | _ l =>
  exact Quot.sound fun G _ φ _ => by
    simp only [evalFree_append, evalFree_negFree, evalFree, neg_add_cancel]

def k0Zsmul {Ob : Type} {Cone : Ob → Ob → Ob → Prop} : Int → K0 Ob Cone → K0 Ob Cone
  | Int.ofNat n, x => k0Nsmul n x
  | Int.negSucc n, x => k0Neg (k0Nsmul (n + 1) x)

instance k0AddCommGroup (Ob : Type) (Cone : Ob → Ob → Ob → Prop) : AddCommGroup (K0 Ob Cone) where
  add := k0Add
  add_assoc := k0_add_assoc
  zero := k0Zero
  zero_add := k0_zero_add
  add_zero := k0_add_zero
  nsmul := k0Nsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := k0Neg
  sub x y := k0Add x (k0Neg y)
  sub_eq_add_neg _ _ := rfl
  zsmul := k0Zsmul
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel := k0_neg_add
  add_comm := k0_add_comm

lemma k0_cone {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (A B C : Ob) (h : Cone A B C) :
    k0Class (Cone := Cone) C = k0Add (k0Class A) (k0Class B) :=
  Quot.sound fun _ _ φ hφ => by
    simp only [evalFree_append, evalFree_singleton_one, hφ A B C h]

lemma k0_shift {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (shift : Ob → Ob) (Z : Ob)
    (hZ : Cone Z Z Z) (hS : ∀ A, Cone A (shift A) Z) (A : Ob) :
    k0Class (Cone := Cone) (shift A) = k0Neg (k0Class A) :=
  Quot.sound fun _ _ φ hφ => by
    have hz0 : φ Z = 0 := idempotent_eq_zero (φ Z) (hφ Z Z Z hZ)
    have hsum : φ A + φ (shift A) = 0 := by
      rw [← hφ A (shift A) Z (hS A), hz0]
    have hneg : φ (shift A) = -φ A := eq_neg_of_add_eq_zero_right hsum
    change evalFree φ [(1, shift A)] = evalFree φ (negFree [(1, A)])
    rw [evalFree_negFree, evalFree_singleton_one, evalFree_singleton_one, hneg]

lemma k0_lift_class {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (φ : Ob → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) (x : Ob) :
    k0Lift φ hφ (k0Class x) = φ x :=
  evalFree_singleton_one φ x

lemma k0_lift_add {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (φ : Ob → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) (x y : K0 Ob Cone) :
    k0Lift φ hφ (k0Add x y) = k0Lift φ hφ x + k0Lift φ hφ y := by
  induction x using Quot.ind with | _ l1 =>
  induction y using Quot.ind with | _ l2 =>
  exact evalFree_append φ l1 l2

def mkK0 {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (l : List (Int × Ob)) : K0 Ob Cone :=
  Quot.mk (K0Rel Ob Cone) l

lemma quot_mk_cons {Ob : Type} {Cone : Ob → Ob → Ob → Prop}
    (c : Int) (x : Ob) (xs : List (Int × Ob)) :
    mkK0 (Cone := Cone) ((c, x) :: xs) =
      k0Add (mkK0 [(c, x)]) (mkK0 xs) :=
  Quot.sound fun _ _ φ _ => by
    rw [evalFree_append]
    simp only [evalFree, add_zero]

lemma quot_mk_singleton_ofNat {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (n : Nat) (x : Ob) :
    mkK0 (Cone := Cone) [(Int.ofNat n, x)] = k0Nsmul n (k0Class x) := by
  induction n with
  | zero =>
    exact Quot.sound fun _ _ φ _ => by
      simp only [evalFree, zsmulGroup, nsmulGroup, zero_add]
  | succ n ih =>
    change mkK0 (Cone := Cone) [(Int.ofNat (n + 1), x)] =
      k0Add (k0Nsmul n (k0Class x)) (k0Class x)
    rw [← ih]
    exact Quot.sound fun _ _ φ _ => by
      rw [evalFree_append, evalFree_singleton_one]
      simp only [evalFree, zsmulGroup, nsmulGroup, add_zero]

lemma quot_mk_singleton_negSucc {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (n : Nat) (x : Ob) :
    mkK0 (Cone := Cone) [(Int.negSucc n, x)] =
      k0Neg (k0Nsmul (n + 1) (k0Class x)) := by
  rw [← quot_mk_singleton_ofNat (n + 1) x]
  exact Quot.sound fun _ _ φ _ => by
    rw [evalFree_negFree]
    simp only [evalFree, zsmulGroup, add_zero]

lemma k0_lift_unique {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (φ : Ob → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B)
    (ψ : K0 Ob Cone → G)
    (hclass : ∀ x : Ob, ψ (k0Class x) = φ x)
    (hadd : ∀ x y, ψ (k0Add x y) = ψ x + ψ y)
    (hneg : ∀ x, ψ (k0Neg x) = -ψ x)
    (hzero : ψ k0Zero = 0) :
    ∀ u, ψ u = k0Lift φ hφ u := by
  have h_nsmul : ∀ (f : K0 Ob Cone → G),
      (∀ x y, f (k0Add x y) = f x + f y) → f k0Zero = 0 →
      ∀ (n : Nat) (u : K0 Ob Cone), f (k0Nsmul n u) = nsmulGroup n (f u) := by
    intro f hfadd hfzero n u
    induction n with
    | zero => exact hfzero
    | succ n ih => simp only [k0Nsmul, nsmulGroup, hfadd, ih]
  have h_lift_zn := add_hom_zero_neg (k0Lift φ hφ) (k0_lift_add φ hφ)
  have h_lift_neg : ∀ u, k0Lift φ hφ (k0Neg u) = -k0Lift φ hφ u := h_lift_zn.2
  have hnsmul := h_nsmul ψ hadd hzero
  have hlnsmul := h_nsmul (k0Lift φ hφ) (k0_lift_add φ hφ) h_lift_zn.1
  intro u
  induction u using Quot.ind with | _ l =>
  change ψ (mkK0 (Cone := Cone) l) = k0Lift φ hφ (mkK0 (Cone := Cone) l)
  induction l with
  | nil => exact hzero.trans h_lift_zn.1.symm
  | cons p xs ih =>
    rcases p with ⟨c, x⟩
    rw [quot_mk_cons, hadd, ih, k0_lift_add]
    congr 1
    cases c with
    | ofNat n =>
      rw [quot_mk_singleton_ofNat, hnsmul, hlnsmul, hclass, k0_lift_class]
    | negSucc n =>
      rw [quot_mk_singleton_negSucc, hneg, h_lift_neg, hnsmul, hlnsmul, hclass, k0_lift_class]

lemma k0_ext {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (f g : K0 Ob Cone → G)
    (hf : ∀ x y, f (x + y) = f x + f y)
    (hg : ∀ x y, g (x + y) = g x + g y)
    (hclass : ∀ a, f (k0Class a) = g (k0Class a)) :
    ∀ u, f u = g u := by
  let φ : Ob → G := fun a => f (k0Class a)
  have hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B := fun A B C h => by
    dsimp only [φ]
    rw [k0_cone A B C h]
    exact hf (k0Class A) (k0Class B)
  have hfzn := add_hom_zero_neg f hf
  have hgzn := add_hom_zero_neg g hg
  have hf_eq := k0_lift_unique φ hφ f (fun _ => rfl) hf hfzn.2 hfzn.1
  have hg_eq := k0_lift_unique φ hφ g (fun a => (hclass a).symm) hg hgzn.2 hgzn.1
  intro u
  rw [hf_eq u, hg_eq u]

lemma part2_k0 :
    ∀ (Ob : Type) (Cone : Ob → Ob → Ob → Prop),
      (∀ x y z : K0 Ob Cone, k0Add (k0Add x y) z = k0Add x (k0Add y z)) ∧
      (∀ x y : K0 Ob Cone, k0Add x y = k0Add y x) ∧
      (∀ x : K0 Ob Cone, k0Add k0Zero x = x ∧ k0Add (k0Neg x) x = k0Zero) ∧
      (∀ A B C : Ob, Cone A B C → k0Class (Cone := Cone) C = k0Add (k0Class A) (k0Class B)) ∧
      (∀ (shift : Ob → Ob) (Z : Ob),
        Cone Z Z Z → (∀ A, Cone A (shift A) Z) →
        ∀ A, k0Class (Cone := Cone) (shift A) = k0Neg (k0Class A)) ∧
      (∀ (G : Type) [AddCommGroup G] (φ : Ob → G)
        (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B),
        (∀ x : Ob, k0Lift φ hφ (k0Class x) = φ x) ∧
        (∀ x y : K0 Ob Cone, k0Lift φ hφ (k0Add x y) = k0Lift φ hφ x + k0Lift φ hφ y) ∧
        (∀ (ψ : K0 Ob Cone → G),
          (∀ x : Ob, ψ (k0Class x) = φ x) →
          (∀ x y, ψ (k0Add x y) = ψ x + ψ y) →
          (∀ x, ψ (k0Neg x) = -ψ x) →
          ψ k0Zero = 0 →
          ∀ u, ψ u = k0Lift φ hφ u)) := by
  intro Ob Cone
  refine ⟨k0_add_assoc, k0_add_comm, fun x => ⟨k0_zero_add x, k0_neg_add x⟩,
    k0_cone, k0_shift, fun G _ φ hφ =>
      ⟨k0_lift_class φ hφ, k0_lift_add φ hφ, k0_lift_unique φ hφ⟩⟩

lemma part3_endo :
    ∀ (Ob FunOb : Type) (Cone : Ob → Ob → Ob → Prop) (FunCone : FunOb → FunOb → FunOb → Prop)
      (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb),
      IsExactEndoSystem Cone FunCone apply idFun comp →
      ∃ (act : K0 FunOb FunCone → K0 Ob Cone → K0 Ob Cone)
        (k0Comp : K0 FunOb FunCone → K0 FunOb FunCone → K0 FunOb FunCone),
        (∀ F X, act (k0Class F) (k0Class X) = k0Class (apply F X)) ∧
        (∀ F G, k0Comp (k0Class F) (k0Class G) = k0Class (comp F G)) ∧
        (∀ α x y, act α (k0Add x y) = k0Add (act α x) (act α y)) ∧
        (∀ α β x, act (k0Add α β) x = k0Add (act α x) (act β x)) ∧
        (∀ x, act (k0Class idFun) x = x) ∧
        (∀ α β x, act (k0Comp α β) x = act α (act β x)) ∧
        (∀ (shiftFun : FunOb) (Z : Ob),
          Cone Z Z Z → (∀ X, Cone X (apply shiftFun X) Z) →
          ∀ x, act (k0Class shiftFun) x = k0Neg x) ∧
        (∀ x : K0 Ob Cone,
          (∀ n : Nat, n ≥ 1 → k0Nsmul n x ≠ k0Zero) →
          ∀ n : Nat, n ≥ 1 → k0Nsmul n (k0Class idFun : K0 FunOb FunCone) ≠ k0Zero) := by
  intro Ob FunOb Cone FunCone apply idFun comp hSys
  rcases hSys with ⟨hApplyCone, hFunCone, hId, hComp, hCompLeft, hCompRight⟩
  let actFun : FunOb → K0 Ob Cone → K0 Ob Cone := fun F =>
    k0Lift (fun X => k0Class (apply F X)) (fun A B C h => k0_cone _ _ _ (hApplyCone F A B C h))
  have hActFun_add : ∀ F x y, actFun F (x + y) = actFun F x + actFun F y :=
    fun F x y => k0_lift_add _ _ x y
  have hActFun_cone : ∀ F G H, FunCone F G H → actFun H = actFun F + actFun G := by
    intro F G H h
    funext x
    exact k0_ext (actFun H) (fun u => actFun F u + actFun G u)
      (hActFun_add H)
      (fun u v => by
        change actFun F (u + v) + actFun G (u + v) =
          (actFun F u + actFun G u) + (actFun F v + actFun G v)
        rw [hActFun_add F u v, hActFun_add G u v]
        rw [add_assoc, add_assoc, ← add_assoc (actFun F v), add_comm (actFun F v) (actFun G u), add_assoc])
      (fun X => by
        change k0Class (apply H X) = k0Add (k0Class (apply F X)) (k0Class (apply G X))
        exact k0_cone _ _ _ (hFunCone F G H h X))
      x
  let act : K0 FunOb FunCone → K0 Ob Cone → K0 Ob Cone := k0Lift actFun hActFun_cone
  let compRight : FunOb → K0 FunOb FunCone → K0 FunOb FunCone := fun G =>
    k0Lift (fun F => k0Class (comp F G)) (fun F1 F2 F3 h => k0_cone _ _ _ (hCompLeft F1 F2 F3 G h))
  have hCompRight_add : ∀ G α β, compRight G (α + β) = compRight G α + compRight G β :=
    fun G α β => k0_lift_add _ _ α β
  have hCompRight_cone : ∀ G1 G2 G3, FunCone G1 G2 G3 → compRight G3 = compRight G1 + compRight G2 := by
    intro G1 G2 G3 h
    funext α
    exact k0_ext (compRight G3) (fun u => compRight G1 u + compRight G2 u)
      (hCompRight_add G3)
      (fun u v => by
        change compRight G1 (u + v) + compRight G2 (u + v) =
          (compRight G1 u + compRight G2 u) + (compRight G1 v + compRight G2 v)
        rw [hCompRight_add G1 u v, hCompRight_add G2 u v]
        rw [add_assoc, add_assoc, ← add_assoc (compRight G1 v), add_comm (compRight G1 v) (compRight G2 u), add_assoc])
      (fun F => by
        change k0Class (comp F G3) = k0Add (k0Class (comp F G1)) (k0Class (comp F G2))
        exact k0_cone _ _ _ (hCompRight F G1 G2 G3 h))
      α
  let k0Comp : K0 FunOb FunCone → K0 FunOb FunCone → K0 FunOb FunCone :=
    fun α β => k0Lift compRight hCompRight_cone β α
  have hAct_class_class : ∀ F X, act (k0Class F) (k0Class X) = k0Class (apply F X) := by
    intro F X
    change actFun F (k0Class X) = k0Class (apply F X)
    exact k0_lift_class _ _ X
  have hComp_class_class : ∀ F G, k0Comp (k0Class F) (k0Class G) = k0Class (comp F G) := by
    intro F G
    change compRight G (k0Class F) = k0Class (comp F G)
    exact k0_lift_class _ _ F
  have hAct_add_left : ∀ α β x, act (k0Add α β) x = k0Add (act α x) (act β x) := by
    intro α β x
    exact congrFun (k0_lift_add actFun hActFun_cone α β) x
  have hAct_add_right : ∀ α x y, act α (k0Add x y) = k0Add (act α x) (act α y) := by
    intro α x y
    exact k0_ext (fun u => act u (k0Add x y)) (fun u => k0Add (act u x) (act u y))
      (fun u v => hAct_add_left u v (k0Add x y))
      (fun u v => by
        have hx := hAct_add_left u v x
        have hy := hAct_add_left u v y
        change k0Add (act (k0Add u v) x) (act (k0Add u v) y) =
          k0Add (k0Add (act u x) (act u y)) (k0Add (act v x) (act v y))
        rw [hx, hy]
        change (act u x + act v x) + (act u y + act v y) =
          (act u x + act u y) + (act v x + act v y)
        rw [add_assoc, add_assoc, ← add_assoc (act v x), add_comm (act v x) (act u y), add_assoc])
      (fun F => by
        have hF : act (k0Class F) = actFun F := k0_lift_class actFun hActFun_cone F
        change act (k0Class F) (x + y) = act (k0Class F) x + act (k0Class F) y
        rw [hF]
        exact hActFun_add F x y)
      α
  have hAct_id : ∀ x, act (k0Class idFun) x = x := by
    intro x
    exact k0_ext (act (k0Class idFun)) id
      (hAct_add_right (k0Class idFun))
      (fun _ _ => rfl)
      (fun X => by rw [hAct_class_class, hId X]; rfl)
      x
  have hComp_add_left : ∀ α1 α2 β, k0Comp (k0Add α1 α2) β = k0Add (k0Comp α1 β) (k0Comp α2 β) := by
    intro α1 α2 β
    exact k0_ext (fun u => k0Comp (k0Add α1 α2) u)
      (fun u => k0Add (k0Comp α1 u) (k0Comp α2 u))
      (fun u v => congrFun (k0_lift_add compRight hCompRight_cone u v) (k0Add α1 α2))
      (fun u v => by
        have hu := congrFun (k0_lift_add compRight hCompRight_cone u v) α1
        have hv := congrFun (k0_lift_add compRight hCompRight_cone u v) α2
        change k0Comp α1 (k0Add u v) + k0Comp α2 (k0Add u v) =
          (k0Comp α1 u + k0Comp α2 u) + (k0Comp α1 v + k0Comp α2 v)
        change k0Comp α1 (k0Add u v) = k0Comp α1 u + k0Comp α1 v at hu
        change k0Comp α2 (k0Add u v) = k0Comp α2 u + k0Comp α2 v at hv
        rw [hu, hv, add_assoc, add_assoc, ← add_assoc (k0Comp α1 v),
          add_comm (k0Comp α1 v) (k0Comp α2 u), add_assoc])
      (fun G => by
        have hG : (fun α => k0Comp α (k0Class G)) = compRight G :=
          k0_lift_class compRight hCompRight_cone G
        change (fun α => k0Comp α (k0Class G)) (α1 + α2) =
          (fun α => k0Comp α (k0Class G)) α1 + (fun α => k0Comp α (k0Class G)) α2
        rw [hG]
        exact hCompRight_add G α1 α2)
      β
  have hComp_add_right : ∀ α β1 β2, k0Comp α (k0Add β1 β2) = k0Add (k0Comp α β1) (k0Comp α β2) := by
    intro α β1 β2
    exact congrFun (k0_lift_add compRight hCompRight_cone β1 β2) α
  have hAct_comp : ∀ α β x, act (k0Comp α β) x = act α (act β x) := by
    intro α β x
    refine k0_ext (fun u => act (k0Comp u β) x) (fun u => act u (act β x))
      (fun u v => by
        rw [show u + v = k0Add u v from rfl, hComp_add_left, hAct_add_left]
        rfl)
      (fun u v => hAct_add_left u v (act β x))
      (fun F => ?_) α
    refine k0_ext (fun u => act (k0Comp (k0Class F) u) x) (fun u => act (k0Class F) (act u x))
      (fun u v => by
        rw [show u + v = k0Add u v from rfl, hComp_add_right, hAct_add_left]
        rfl)
      (fun u v => by
        rw [show u + v = k0Add u v from rfl, hAct_add_left, hAct_add_right]
        rfl)
      (fun G => ?_) β
    refine k0_ext (fun u => act (k0Comp (k0Class F) (k0Class G)) u)
      (fun u => act (k0Class F) (act (k0Class G) u))
      (fun u v => hAct_add_right _ u v)
      (fun u v => by
        rw [show u + v = k0Add u v from rfl, hAct_add_right, hAct_add_right]
        rfl)
      (fun X => by
        rw [hComp_class_class, hAct_class_class, hAct_class_class, hAct_class_class, hComp])
      x
  have hAct_shift : ∀ (shiftFun : FunOb) (Z : Ob),
      Cone Z Z Z → (∀ X, Cone X (apply shiftFun X) Z) →
      ∀ x, act (k0Class shiftFun) x = k0Neg x := by
    intro shiftFun Z hZ hS x
    exact k0_ext (act (k0Class shiftFun)) k0Neg
      (hAct_add_right (k0Class shiftFun))
      (fun u v => neg_add u v)
      (fun X => by
        rw [hAct_class_class]
        exact k0_shift (apply shiftFun) Z hZ hS X)
      x
  have hNonTorsion : ∀ x : K0 Ob Cone,
      (∀ n : Nat, n ≥ 1 → k0Nsmul n x ≠ k0Zero) →
      ∀ n : Nat, n ≥ 1 → k0Nsmul n (k0Class idFun : K0 FunOb FunCone) ≠ k0Zero := by
    intro x hx n hn hzero
    have hact_zero : act k0Zero x = k0Zero :=
      (add_hom_zero_neg (fun α => act α x) (fun u v => hAct_add_left u v x)).1
    have hact_nsmul : ∀ (k : Nat) (α : K0 FunOb FunCone),
        act (k0Nsmul k α) x = k0Nsmul k (act α x) := by
      intro k α
      induction k with
      | zero => exact hact_zero
      | succ k ih =>
        simp only [k0Nsmul, hAct_add_left, ih]
    have hcontra : k0Nsmul n x = k0Zero := by
      calc k0Nsmul n x = k0Nsmul n (act (k0Class idFun) x) := by rw [hAct_id]
        _ = act (k0Nsmul n (k0Class idFun)) x := (hact_nsmul n (k0Class idFun)).symm
        _ = act k0Zero x := by rw [hzero]
        _ = k0Zero := hact_zero
    exact hx n hn hcontra
  exact ⟨act, k0Comp, hAct_class_class, hComp_class_class, hAct_add_right, hAct_add_left,
    hAct_id, hAct_comp, hAct_shift, hNonTorsion⟩

lemma sumFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat n f = sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih (fun i => h _), h _]

lemma sumFinNat_zero (n : Nat) : sumFinNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinNat, ih, add_zero]

lemma sumFinNat_add (n : Nat) (f g : Fin n → Nat) :
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat, ih]
    omega

lemma sumFinNat_mul_left (n : Nat) (c : Nat) (f : Fin n → Nat) :
    sumFinNat n (fun i => c * f i) = c * sumFinNat n f := by
  induction n with
  | zero => simp only [sumFinNat, Nat.mul_zero]
  | succ n ih =>
    simp only [sumFinNat, ih, Nat.mul_add]

lemma sumFinNat_mul_right (n : Nat) (f : Fin n → Nat) (c : Nat) :
    sumFinNat n (fun i => f i * c) = sumFinNat n f * c := by
  induction n with
  | zero => simp only [sumFinNat, Nat.zero_mul]
  | succ n ih =>
    simp only [sumFinNat, ih, Nat.add_mul]

lemma sumFinNat_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumFinNat m (fun i => sumFinNat n (fun j => f i j)) =
      sumFinNat n (fun j => sumFinNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinNat]
    exact (sumFinNat_zero n).symm
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    rw [← sumFinNat_add]

lemma sumFinNat_ite_eq (n : Nat) (i : Fin n) (f : Fin n → Nat) :
    sumFinNat n (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFinNat]
    by_cases h : i.val = n
    · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
      have h0 : sumFinNat n (fun j : Fin n => if i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else 0) = 0 := by
        rw [sumFinNat_congr (fun j => if_neg (fun heq => by
          have : i.val = j.val := congrArg Fin.val heq
          omega))]
        exact sumFinNat_zero n
      rw [h0, Nat.zero_add, if_pos hi, hi]
    · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) h
      let i' : Fin n := ⟨i.val, hlt⟩
      have hne : i ≠ ⟨n, Nat.lt_succ_self n⟩ := fun heq => h (congrArg Fin.val heq)
      have hrec : sumFinNat n (fun j : Fin n => if i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else 0) =
          sumFinNat n (fun j : Fin n => if i' = j then f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else 0) := by
        refine sumFinNat_congr (fun j => ?_)
        by_cases hj : i' = j
        · have hij : i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
            Fin.ext (show i.val = j.val from congrArg Fin.val hj)
          rw [if_pos hij, if_pos hj]
        · have hij : i ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun heq =>
            hj (Fin.ext (congrArg Fin.val (a₁ := i) heq))
          rw [if_neg hij, if_neg hj]
      rw [hrec, ih i' (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩), if_neg hne, Nat.add_zero]

lemma sumFinNat_cast (n : Nat) (f : Fin n → Nat) :
    (sumFinNat n f : Int) = sumFinInt n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat, sumFinInt, Int.natCast_add, ih]

lemma mat_exact_endo (r : Nat) :
    IsExactEndoSystem (VecCone r) (MatCone r) (matApply r) (matId r) (matComp r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M A B C hABC i
    simp only [matApply]
    rw [sumFinNat_congr (fun j => by rw [hABC j, Nat.mul_add])]
    exact sumFinNat_add r _ _
  · intro M N P hMNP v i
    simp only [matApply]
    rw [sumFinNat_congr (fun j => by rw [hMNP i j, Nat.add_mul])]
    exact sumFinNat_add r _ _
  · intro v
    funext i
    simp only [matApply, matId]
    rw [sumFinNat_congr (g := fun j => if i = j then v j else 0) (fun j => by
      by_cases h : i = j
      · rw [if_pos h, if_pos h, Nat.one_mul]
      · rw [if_neg h, if_neg h, Nat.zero_mul])]
    exact sumFinNat_ite_eq r i v
  · intro M N v
    funext i
    simp only [matApply, matComp]
    rw [sumFinNat_congr (fun l => (sumFinNat_mul_right r (fun k => M i k * N k l) (v l)).symm)]
    rw [sumFinNat_swap r r (fun l k => M i k * N k l * v l)]
    refine sumFinNat_congr (fun k => ?_)
    rw [sumFinNat_congr (fun l => Nat.mul_assoc (M i k) (N k l) (v l))]
    exact sumFinNat_mul_left r (M i k) (fun l => N k l * v l)
  · intro F1 F2 F3 G hF i j
    simp only [matComp]
    rw [sumFinNat_congr (fun l => by rw [hF i l, Nat.add_mul])]
    exact sumFinNat_add r _ _
  · intro F G1 G2 G3 hG i j
    simp only [matComp]
    rw [sumFinNat_congr (fun l => by rw [hG l j, Nat.mul_add])]
    exact sumFinNat_add r _ _

lemma int_toNat_sub (z : Int) : (z.toNat : Int) + -((-z).toNat : Int) = z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => rfl
  | negSucc n => rfl

lemma int_add_toNat_eq (a b : Int) :
    (a + b).toNat + (-a).toNat + (-b).toNat = (-(a + b)).toNat + a.toNat + b.toNat := by
  have ha := int_toNat_sub a
  have hb := int_toNat_sub b
  have hab := int_toNat_sub (a + b)
  omega

lemma k0_vec_posNeg_eq (r : Nat) (A B C D : Fin r → Nat) (h : ∀ i, A i + B i = C i + D i) :
    k0Class (Cone := VecCone r) A + k0Class B = k0Class C + k0Class D := by
  have h1 : k0Class (Cone := VecCone r) (fun i => A i + B i) = k0Class A + k0Class B :=
    k0_cone A B (fun i => A i + B i) (fun _ => rfl)
  have h2 : k0Class (Cone := VecCone r) (fun i => C i + D i) = k0Class C + k0Class D :=
    k0_cone C D (fun i => C i + D i) (fun _ => rfl)
  have hfun : (fun i => A i + B i) = (fun i => C i + D i) := funext h
  rw [← h1, hfun, h2]

lemma k0_mat_posNeg_eq (r : Nat) (A B C D : Fin r → Fin r → Nat)
    (h : ∀ i j, A i j + B i j = C i j + D i j) :
    k0Class (Cone := MatCone r) A + k0Class B = k0Class C + k0Class D := by
  have h1 : k0Class (Cone := MatCone r) (fun i j => A i j + B i j) = k0Class A + k0Class B :=
    k0_cone A B (fun i j => A i j + B i j) (fun _ _ => rfl)
  have h2 : k0Class (Cone := MatCone r) (fun i j => C i j + D i j) = k0Class C + k0Class D :=
    k0_cone C D (fun i j => C i j + D i j) (fun _ _ => rfl)
  have hfun : (fun i j => A i j + B i j) = (fun i j => C i j + D i j) :=
    funext (fun i => funext (h i))
  rw [← h1, hfun, h2]

lemma part4_matrix (r : Nat) :
    IsExactEndoSystem (VecCone r) (MatCone r) (matApply r) (matId r) (matComp r) ∧
    ∃ (toVec : K0 (Fin r → Nat) (VecCone r) → (Fin r → Int))
      (fromVec : (Fin r → Int) → K0 (Fin r → Nat) (VecCone r))
      (toMat : K0 (Fin r → Fin r → Nat) (MatCone r) → (Fin r → Fin r → Int))
      (fromMat : (Fin r → Fin r → Int) → K0 (Fin r → Fin r → Nat) (MatCone r)),
      (∀ x, fromVec (toVec x) = x) ∧
      (∀ v, toVec (fromVec v) = v) ∧
      (∀ α, fromMat (toMat α) = α) ∧
      (∀ M, toMat (fromMat M) = M) ∧
      (∀ (M : Fin r → Fin r → Nat) (v : Fin r → Nat),
        toVec (k0Class (Cone := VecCone r) (matApply r M v)) =
          matVecInt r (toMat (k0Class (Cone := MatCone r) M))
            (toVec (k0Class (Cone := VecCone r) v))) ∧
      (∀ (M N : Fin r → Fin r → Nat),
        toMat (k0Class (Cone := MatCone r) (matComp r M N)) =
          matMulInt r (toMat (k0Class (Cone := MatCone r) M))
            (toMat (k0Class (Cone := MatCone r) N))) := by
  refine ⟨mat_exact_endo r, ?_⟩
  let toVec : K0 (Fin r → Nat) (VecCone r) → (Fin r → Int) :=
    k0Lift (fun v i => (v i : Int)) (fun A B C h => funext (fun i => by
      rw [h i, Int.natCast_add]; rfl))
  let fromVec : (Fin r → Int) → K0 (Fin r → Nat) (VecCone r) := fun v =>
    k0Class (fun i => (v i).toNat) + -(k0Class (fun i => (-v i).toNat))
  let toMat : K0 (Fin r → Fin r → Nat) (MatCone r) → (Fin r → Fin r → Int) :=
    k0Lift (fun M i j => (M i j : Int)) (fun A B C h => funext (fun i => funext (fun j => by
      rw [h i j, Int.natCast_add]; rfl)))
  let fromMat : (Fin r → Fin r → Int) → K0 (Fin r → Fin r → Nat) (MatCone r) := fun M =>
    k0Class (fun i j => (M i j).toNat) + -(k0Class (fun i j => (-M i j).toNat))
  have hToVec_add : ∀ x y, toVec (x + y) = toVec x + toVec y :=
    fun x y => k0_lift_add _ _ x y
  have hToVec_neg : ∀ x, toVec (-x) = -toVec x :=
    (add_hom_zero_neg toVec hToVec_add).2
  have hFromVec_add : ∀ u v, fromVec (u + v) = fromVec u + fromVec v := by
    intro u v
    have hsum := k0_vec_posNeg_eq r
      (fun i => (u i + v i).toNat) (fun i => (-u i).toNat + (-v i).toNat)
      (fun i => (-(u i + v i)).toNat) (fun i => (u i).toNat + (v i).toNat)
      (fun i => by
        have := int_add_toNat_eq (u i) (v i)
        omega)
    have hneg_uv : k0Class (Cone := VecCone r) (fun i => (-u i).toNat + (-v i).toNat) =
        k0Class (fun i => (-u i).toNat) + k0Class (fun i => (-v i).toNat) :=
      k0_cone _ _ _ (fun _ => rfl)
    have hpos_uv : k0Class (Cone := VecCone r) (fun i => (u i).toNat + (v i).toNat) =
        k0Class (fun i => (u i).toNat) + k0Class (fun i => (v i).toNat) :=
      k0_cone _ _ _ (fun _ => rfl)
    rw [hneg_uv, hpos_uv] at hsum
    exact posNeg_add_eq _ _ _ _ _ _ hsum
  have hVec_zero : k0Class (Cone := VecCone r) (fun _ => 0) = 0 :=
    idempotent_eq_zero _ (k0_cone _ _ _ (fun _ => rfl))
  have hFromToVec : ∀ x, fromVec (toVec x) = x := by
    refine k0_ext (fun x => fromVec (toVec x)) id
      (fun x y => by rw [hToVec_add, hFromVec_add])
      (fun _ _ => rfl)
      (fun w => ?_)
    dsimp only [id, fromVec, toVec]
    rw [k0_lift_class]
    have hpos : (fun i => ((w i : Int)).toNat) = w := funext (fun i => rfl)
    have hneg : (fun i => (-(w i : Int)).toNat) = fun _ => 0 := funext (fun i => by
      cases h : w i with
      | zero => rfl
      | succ n => rfl)
    rw [hpos, hneg, hVec_zero, neg_zero, add_zero]
  have hToFromVec : ∀ v, toVec (fromVec v) = v := by
    intro v
    funext i
    dsimp only [fromVec]
    rw [hToVec_add, hToVec_neg]
    dsimp only [toVec]
    rw [k0_lift_class, k0_lift_class]
    exact int_toNat_sub (v i)
  have hToMat_add : ∀ α β, toMat (α + β) = toMat α + toMat β :=
    fun α β => k0_lift_add _ _ α β
  have hToMat_neg : ∀ α, toMat (-α) = -toMat α :=
    (add_hom_zero_neg toMat hToMat_add).2
  have hFromMat_add : ∀ M N, fromMat (M + N) = fromMat M + fromMat N := by
    intro M N
    have hsum := k0_mat_posNeg_eq r
      (fun i j => (M i j + N i j).toNat) (fun i j => (-M i j).toNat + (-N i j).toNat)
      (fun i j => (-(M i j + N i j)).toNat) (fun i j => (M i j).toNat + (N i j).toNat)
      (fun i j => by
        have := int_add_toNat_eq (M i j) (N i j)
        omega)
    have hneg_MN : k0Class (Cone := MatCone r) (fun i j => (-M i j).toNat + (-N i j).toNat) =
        k0Class (fun i j => (-M i j).toNat) + k0Class (fun i j => (-N i j).toNat) :=
      k0_cone _ _ _ (fun _ _ => rfl)
    have hpos_MN : k0Class (Cone := MatCone r) (fun i j => (M i j).toNat + (N i j).toNat) =
        k0Class (fun i j => (M i j).toNat) + k0Class (fun i j => (N i j).toNat) :=
      k0_cone _ _ _ (fun _ _ => rfl)
    rw [hneg_MN, hpos_MN] at hsum
    exact posNeg_add_eq _ _ _ _ _ _ hsum
  have hMat_zero : k0Class (Cone := MatCone r) (fun _ _ => 0) = 0 :=
    idempotent_eq_zero _ (k0_cone _ _ _ (fun _ _ => rfl))
  have hFromToMat : ∀ α, fromMat (toMat α) = α := by
    refine k0_ext (fun α => fromMat (toMat α)) id
      (fun α β => by rw [hToMat_add, hFromMat_add])
      (fun _ _ => rfl)
      (fun M => ?_)
    dsimp only [id, fromMat, toMat]
    rw [k0_lift_class]
    have hpos : (fun i j => ((M i j : Int)).toNat) = M := funext (fun i => funext (fun j => rfl))
    have hneg : (fun i j => (-(M i j : Int)).toNat) = fun _ _ => 0 := funext (fun i => funext (fun j => by
      cases h : M i j with
      | zero => rfl
      | succ n => rfl))
    rw [hpos, hneg, hMat_zero, neg_zero, add_zero]
  have hToFromMat : ∀ M, toMat (fromMat M) = M := by
    intro M
    funext i j
    dsimp only [fromMat]
    rw [hToMat_add, hToMat_neg]
    dsimp only [toMat]
    rw [k0_lift_class, k0_lift_class]
    exact int_toNat_sub (M i j)
  refine ⟨toVec, fromVec, toMat, fromMat, hFromToVec, hToFromVec, hFromToMat, hToFromMat, ?_, ?_⟩
  · intro M v
    funext i
    simp only [toVec, toMat, matApply, matVecInt, k0_lift_class, sumFinNat_cast, Int.natCast_mul]
  · intro M N
    funext i j
    simp only [toMat, matComp, matMulInt, k0_lift_class, sumFinNat_cast, Int.natCast_mul]

lemma part5_obstruction :
    ∃ (Ob FunOb : Type) (Cone : Ob → Ob → Ob → Prop) (FunCone : FunOb → FunOb → FunOb → Prop)
      (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb),
      IsExactEndoSystem Cone FunCone apply idFun comp ∧
      (∀ x : K0 Ob Cone, x = k0Zero) ∧
      (k0Class (Cone := FunCone) idFun ≠ k0Zero) := by
  refine ⟨Unit, Unit, (fun _ _ _ => True), (fun _ _ _ => False),
    (fun _ _ => ()), (), (fun _ _ => ()), ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ _ _ => trivial, fun _ _ _ h => False.elim h,
      fun ⟨⟩ => rfl, fun _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  · refine k0_ext id (fun _ => k0Zero) (fun _ _ => rfl) (fun _ _ => (k0_add_zero k0Zero).symm) (fun a => ?_)
    cases a
    exact idempotent_eq_zero _ (k0_cone () () () trivial)
  · intro h
    let φ : Unit → Int := fun _ => 1
    have hφ : ∀ A B C : Unit, False → φ C = φ A + φ B := fun _ _ _ hf => False.elim hf
    have heq := congrArg (k0Lift φ hφ) h
    have hl : k0Lift φ hφ (k0Class (Cone := fun _ _ _ : Unit => False) ()) = 1 :=
      k0_lift_class φ hφ ()
    have hr : k0Lift φ hφ (k0Zero (Ob := Unit) (Cone := fun _ _ _ => False)) = 0 :=
      (add_hom_zero_neg (k0Lift φ hφ) (k0_lift_add φ hφ)).1
    rw [hl, hr] at heq
    exact Int.one_ne_zero heq

end OMA.P_mo_275245

theorem OMA.solution : type_of% @OMA.S_mo_275245.main := by
  exact ⟨⟨OMA.P_mo_275245.part1_coneDiff, OMA.P_mo_275245.part1_homotopy⟩,
    OMA.P_mo_275245.part2_k0, OMA.P_mo_275245.part3_endo,
    OMA.P_mo_275245.part4_matrix, OMA.P_mo_275245.part5_obstruction⟩
