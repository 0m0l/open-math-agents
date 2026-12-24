import OMAStatements.S_mo_30350
import Mathlib.Tactic.Abel

open OMA.S_mo_30350

noncomputable section
namespace DifferentialProof

variable {R S : Type} [CommRing R] [CommRing S]

def D (a b : R) : KaehlerDiff R := Quot.mk _ (.diff a b)

lemma dl (a b c : R) : D (a + b) c = D a c + D b c :=
  Quot.sound (KaehlerRel.add_left a b c)

lemma dr (a b c : R) : D a (b + c) = D a b + D a c :=
  Quot.sound (KaehlerRel.add_right a b c)

lemma dm (a b c : R) : D a (b * c) = D (a * b) c + D (a * c) b :=
  Quot.sound (KaehlerRel.leibniz a b c)

lemma dz (a : R) : D a 0 = 0 := by
  have h := dr a 0 0
  rw [zero_add] at h
  exact left_eq_add.mp h

lemma dn (a b : R) : D (-a) (-b) = D a b := by
  have h := dl (0 : R) 0 (-b)
  rw [zero_add] at h
  have hz : D 0 (-b) = 0 := left_eq_add.mp h
  apply add_right_cancel (b := D a (-b))
  rw [← dl, neg_add_cancel, hz, ← dr, add_neg_cancel, dz]

def evalK : RelK2Expr R → KaehlerDiff R
  | .zero => 0
  | .add a b => evalK a + evalK b
  | .neg a => -evalK a
  | .sym x y _ => D x.eps y.re - D y.eps x.re

def phi (R : Type) [CommRing R] : RelK2Dual R →+ KaehlerDiff R where
  toFun := Quot.lift evalK (by
    intro a b h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ i j => exact i.trans j
    | add_congr _ _ i j => exact congrArg₂ (· + ·) i j
    | neg_congr _ i => exact congrArg Neg.neg i
    | add_assoc _ _ _ => exact add_assoc _ _ _
    | zero_add _ => exact zero_add _
    | add_comm _ _ => exact add_comm _ _
    | neg_add_cancel _ => exact neg_add_cancel _
    | ds1 x y _ _ =>
      simp only [evalK, DualNum.neg, dn]
      abel
    | ds2 x y z hxy hxz _ =>
      by_cases hx : x.re = 0
      · simp [evalK, DualNum.add, DualNum.mul, hx, dz, dr]
      · simp [evalK, DualNum.add, DualNum.mul, hxy.resolve_left hx, hxz.resolve_left hx,
          dz, dl, add_comm]
    | ds3 x y z _ _ _ =>
      simp only [evalK, DualNum.mul, dm, dl, mul_comm]
      abel)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

lemma natural (f : R →+* S) (x : RelK2Dual R) :
    phi S (RelK2Dual.map f x) = KaehlerDiff.map f (phi R x) := by
  refine Quot.inductionOn x fun e => ?_
  induction e with
  | zero => rfl
  | add a b i j =>
    change phi S (RelK2Dual.map f (Quot.mk _ a) + RelK2Dual.map f (Quot.mk _ b)) =
      KaehlerDiff.map f (phi R (Quot.mk _ a) + phi R (Quot.mk _ b))
    rw [map_add, map_add, i, j]
  | neg a i =>
    change phi S (-RelK2Dual.map f (Quot.mk _ a)) = KaehlerDiff.map f (-phi R (Quot.mk _ a))
    rw [map_neg, map_neg, i]
  | sym x y _ =>
    change D (f x.eps) (f y.re) - D (f y.eps) (f x.re) =
      KaehlerDiff.map f (D x.eps y.re - D y.eps x.re)
    rw [map_sub]
    rfl

def L (a b c : R) : RelK2Dual R := Quot.mk _ (.sym ⟨0, a⟩ ⟨b, c⟩ (.inl rfl))
def B (a b c : R) : RelK2Dual R := Quot.mk _ (.sym ⟨a, b⟩ ⟨0, c⟩ (.inr rfl))

lemma swap (a b c : R) : L a b c + B (-b) (-c) (-a) = 0 := by
  have h := Quot.sound (RelK2Rel.ds1 (⟨0, a⟩ : DualNum R) ⟨b, c⟩ (.inl rfl)
    (.inr (by simp [DualNum.neg])))
  simp only [DualNum.neg, neg_zero] at h
  exact h

lemma badd (a b c d : R) : B a b c + B a b d = B a b (c + d) := by
  have h := Quot.sound (RelK2Rel.ds2 (⟨a, b⟩ : DualNum R) ⟨0, c⟩ ⟨0, d⟩
    (.inr rfl) (.inr rfl) (.inr (by simp [DualNum.add, DualNum.mul])))
  simp [DualNum.add, DualNum.mul] at h
  exact h

lemma ladd (a b c d e : R) :
    L a b c + L a d e = L a (b + d) (c + e + a * (b * d)) := by
  have h := Quot.sound (RelK2Rel.ds2 (⟨0, a⟩ : DualNum R) ⟨b, c⟩ ⟨d, e⟩
    (.inl rfl) (.inl rfl) (.inl rfl))
  simp [DualNum.add, DualNum.mul] at h
  exact h

lemma balance (a b c : R) : L (a * b) 0 c + L (a * c) 0 b = 0 := by
  have h := Quot.sound (RelK2Rel.ds3 (⟨a, 0⟩ : DualNum R) ⟨0, b⟩ ⟨0, c⟩
    (.inr (by simp [DualNum.mul])) (.inl (by simp [DualNum.mul]))
    (.inl (by simp [DualNum.mul])))
  simp [DualNum.mul] at h
  have h0 := badd a 0 0 0
  rw [zero_add] at h0
  exact h.symm.trans (left_eq_add.mp h0.symm)

lemma twice (a b : R) : L a 0 b + L a 0 b = 0 := by
  have hs (x y : R) : L x 0 y = -L (x * y) 0 1 := by
    simpa using eq_neg_of_add_eq_zero_left (balance x 1 y)
  have h := balance (1 : R) a b
  rw [one_mul, one_mul, hs a b, hs b a, mul_comm b a] at h
  rw [hs a b]
  exact h

lemma dropEps (T : CommRing2) (a b c : T.carrier) : L a b c = L a b 0 := by
  obtain ⟨u, hu⟩ := T.two_isUnit
  let d := (↑u⁻¹ : T.carrier) * c
  have hd : d + d = c := by
    unfold d
    rw [← two_mul, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
  have hz : L a 0 c = 0 := by
    have h := ladd a 0 d 0 d
    rw [twice, hd] at h
    simpa using h.symm
  have h := ladd a b 0 0 c
  rw [hz] at h
  simpa using h.symm

lemma leftAdd (a b c : R) : L (a + b) c 0 = L a c 0 + L b c 0 := by
  have h (x : R) := eq_neg_of_add_eq_zero_left (swap x c 0)
  rw [h, h a, h b, ← neg_add, badd, neg_add a b]

lemma rightAdd (T : CommRing2) (a b c : T.carrier) :
    L a (b + c) 0 = L a b 0 + L a c 0 := by
  rw [ladd, dropEps T a (b + c) (0 + 0 + a * (b * c))]

lemma product (a b c : R) : L a (b * c) 0 = L (a * b) c 0 + L (a * c) b 0 := by
  have h := Quot.sound (RelK2Rel.ds3 (⟨0, a⟩ : DualNum R) ⟨b, 0⟩ ⟨c, 0⟩
    (.inl rfl) (.inl (by simp [DualNum.mul])) (.inl (by simp [DualNum.mul])))
  simp [DualNum.mul] at h
  exact h

variable {A : Type} [AddCommGroup A]

def evalD (g : R → R → A) : KaehlerExpr R → A
  | .zero => 0
  | .add a b => evalD g a + evalD g b
  | .neg a => -evalD g a
  | .diff a b => g a b

def liftD (g : R → R → A)
    (hl : ∀ a b c, g (a + b) c = g a c + g b c)
    (hr : ∀ a b c, g a (b + c) = g a b + g a c)
    (hm : ∀ a b c, g a (b * c) = g (a * b) c + g (a * c) b) :
    KaehlerDiff R →+ A where
  toFun := Quot.lift (evalD g) (by
    intro a b h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ i j => exact i.trans j
    | add_congr _ _ i j => exact congrArg₂ (· + ·) i j
    | neg_congr _ i => exact congrArg Neg.neg i
    | add_assoc _ _ _ => exact add_assoc _ _ _
    | zero_add _ => exact zero_add _
    | add_comm _ _ => exact add_comm _ _
    | neg_add_cancel _ => exact neg_add_cancel _
    | add_left a b c => exact hl a b c
    | add_right a b c => exact hr a b c
    | leibniz a b c => exact hm a b c)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

def psi (T : CommRing2) : KaehlerDiff T.carrier →+ RelK2Dual T.carrier :=
  liftD (fun a b => L a b 0) leftAdd (rightAdd T) product

lemma reverseB (T : CommRing2) (a b c : T.carrier) : B a b c = -psi T (D c a) := by
  have h := swap (-c) (-a) (-b)
  rw [neg_neg, neg_neg, neg_neg, dropEps T] at h
  rw [← dn c a]
  exact eq_neg_of_add_eq_zero_right h

def localEquiv (T : CommRing2) : RelK2Dual T.carrier ≃+ KaehlerDiff T.carrier where
  toFun := phi T.carrier
  invFun := psi T
  left_inv x := by
    refine Quot.inductionOn x fun e => ?_
    induction e with
    | zero => rfl
    | add a b i j =>
      change psi T (phi T.carrier (Quot.mk _ a + Quot.mk _ b)) = Quot.mk _ a + Quot.mk _ b
      rw [map_add, map_add, i, j]
    | neg a i =>
      change psi T (phi T.carrier (-Quot.mk _ a)) = -Quot.mk _ a
      rw [map_neg, map_neg, i]
    | sym x y h =>
      obtain ⟨a, b⟩ := x
      obtain ⟨c, d⟩ := y
      change a = 0 ∨ c = 0 at h
      rcases h with ha | hc
      · subst a
        change psi T (D b c - D d 0) = L b c d
        rw [dz, sub_zero, dropEps T]
        rfl
      · subst c
        change psi T (D b 0 - D d a) = B a b d
        rw [dz, zero_sub, map_neg, reverseB T]
  right_inv y := by
    refine Quot.inductionOn y fun e => ?_
    induction e with
    | zero => rfl
    | add a b i j =>
      change phi T.carrier (psi T (Quot.mk _ a + Quot.mk _ b)) = Quot.mk _ a + Quot.mk _ b
      rw [map_add, map_add, i, j]
    | neg a i =>
      change phi T.carrier (psi T (-Quot.mk _ a)) = -Quot.mk _ a
      rw [map_neg, map_neg, i]
    | diff a b =>
      change D a b - D (0 : T.carrier) 0 = D a b
      rw [dz, sub_zero]
  map_add' := map_add (phi T.carrier)

open Polynomial

def deriv : KaehlerDiff (Polynomial ℚ) →+ Polynomial ℚ :=
  liftD (fun a b => a * derivative b)
    (fun _ _ _ => add_mul _ _ _)
    (by intros; rw [map_add, mul_add])
    (by intros; rw [derivative_mul, mul_add, add_comm]; simp only [mul_assoc, mul_comm])

lemma exampleX : ∃ x : RelK2Dual (Polynomial ℚ), x ≠ 0 := by
  refine ⟨L 1 X 0, fun h => ?_⟩
  have e : deriv (phi (Polynomial ℚ) (L 1 X 0)) = 1 := by
    change deriv (D (1 : Polynomial ℚ) X - D 0 0) = 1
    rw [dz, sub_zero]
    change (1 : Polynomial ℚ) * derivative X = 1
    simp
  rw [h, map_zero, map_zero] at e
  exact zero_ne_one e

variable {I : Type} (F G : PresheafAb I)

def second : CechH2 (ProdPresheaf F G) →+ CechH2 G where
  toFun := Quot.lift
    (fun β => Quot.mk _ ⟨fun i j k => (β.1 i j k).2,
      fun i j k l => congrArg Prod.snd (β.2 i j k l)⟩)
    (fun _ _ ⟨α, h⟩ => Quot.sound ⟨fun i j => (α i j).2,
      fun i j k => congrArg Prod.snd (h i j k)⟩)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

def pairZ (x : CechZ2 F) (y : CechZ2 G) : CechZ2 (ProdPresheaf F G) :=
  ⟨fun i j k => (x.1 i j k, y.1 i j k),
    fun i j k l => Prod.ext (x.2 i j k l) (y.2 i j k l)⟩

def pairH : CechH2 F → CechH2 G → CechH2 (ProdPresheaf F G) :=
  Quot.lift₂ (fun x y => Quot.mk _ (pairZ F G x y))
    (fun x _ _ ⟨α, h⟩ => Quot.sound ⟨fun i j => (0, α i j), fun i j k => by
      refine Prod.ext ?_ (h i j k)
      change x.1 i j k - x.1 i j k = cechD1 F (fun _ _ => 0) i j k
      simp [cechD1]⟩)
    (fun _ _ y ⟨α, h⟩ => Quot.sound ⟨fun i j => (α i j, 0), fun i j k => by
      refine Prod.ext (h i j k) ?_
      change y.1 i j k - y.1 i j k = cechD1 G (fun _ _ => 0) i j k
      simp [cechD1]⟩)

def splitH : CechH2 (ProdPresheaf F G) ≃+ (CechH2 F × CechH2 G) where
  toFun x := (cechH2Fst F G x, second F G x)
  invFun p := pairH F G p.1 p.2
  left_inv x := Quot.inductionOn x fun _ => rfl
  right_inv p := by
    obtain ⟨x, y⟩ := p
    exact Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  map_add' x y := Prod.ext (map_add (cechH2Fst F G) x y) (map_add (second F G) x y)

variable {F G}

def mapH (η : ∀ s, F.obj s →+ G.obj s)
    (hn : ∀ s t h x, η t (F.res s t h x) = G.res s t h (η s x)) :
    CechH2 F →+ CechH2 G where
  toFun := Quot.lift
    (fun β => Quot.mk _ ⟨fun i j k => η [i, j, k] (β.1 i j k), fun i j k l => by
      have h := congrArg (η [i, j, k, l]) (β.2 i j k l)
      simpa only [cechD2, map_sub, map_add, map_zero, hn] using h⟩)
    (fun _ _ ⟨α, hα⟩ => Quot.sound ⟨fun i j => η [i, j] (α i j), fun i j k => by
      have h := congrArg (η [i, j, k]) (hα i j k)
      simpa only [cechD1, map_sub, map_add, hn] using h⟩)
  map_zero' := by
    apply congrArg (Quot.mk (CechH2Rel G))
    apply Subtype.ext
    funext i j k
    exact map_zero (η [i, j, k])
  map_add' x y := Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
    apply congrArg (Quot.mk (CechH2Rel G))
    apply Subtype.ext
    funext i j k
    exact map_add (η [i, j, k]) (a.1 i j k) (b.1 i j k)

def congrH (e : ∀ s, F.obj s ≃+ G.obj s)
    (hn : ∀ s t h x, e t (F.res s t h x) = G.res s t h (e s x)) :
    CechH2 F ≃+ CechH2 G where
  toFun := mapH (F := F) (G := G) (fun s => (e s).toAddMonoidHom) hn
  invFun := mapH (F := G) (G := F) (fun s => (e s).symm.toAddMonoidHom) (fun s t h y => by
    change (e t).symm (G.res s t h y) = F.res s t h ((e s).symm y)
    apply (e t).injective
    rw [(e t).apply_symm_apply, hn, (e s).apply_symm_apply])
  left_inv x := Quot.inductionOn x fun β => by
    apply congrArg (Quot.mk (CechH2Rel F))
    apply Subtype.ext
    funext i j k
    exact (e [i, j, k]).symm_apply_apply (β.1 i j k)
  right_inv x := Quot.inductionOn x fun β => by
    apply congrArg (Quot.mk (CechH2Rel G))
    apply Subtype.ext
    funext i j k
    exact (e [i, j, k]).apply_symm_apply (β.1 i j k)
  map_add' := map_add (mapH (F := F) (G := G) (fun s => (e s).toAddMonoidHom) hn)

end DifferentialProof
end

open DifferentialProof

theorem OMA.solution : type_of% @OMA.S_mo_30350.main := by
  refine ⟨⟨localEquiv, ?_⟩, ?_, exampleX⟩
  · intro R S f x
    exact natural f x
  intro I O K
  let d := congrH (F := RelK2Presheaf O) (G := KaehlerPresheaf O)
    (fun s => localEquiv (O.obj s)) (fun s t h x => natural (O.res s t h) x)
  let e := (splitH K (RelK2Presheaf O)).trans (AddEquiv.prodCongr (AddEquiv.refl _) d)
  have he : ∀ x, (e x).1 = cechH2Fst K (RelK2Presheaf O) x := fun _ => rfl
  refine ⟨⟨e, he⟩, ?_, ?_⟩
  · intro y
    refine ⟨e.symm (y, 0), ?_⟩
    rw [← he, e.apply_symm_apply]
  constructor
  · intro hinj ω
    have h : cechH2Fst K (RelK2Presheaf O) (e.symm (0, ω)) =
        cechH2Fst K (RelK2Presheaf O) (e.symm (0, 0)) := by
      rw [← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
    exact congrArg Prod.snd (e.symm.injective (hinj h))
  · intro hzero x y hxy
    apply e.injective
    refine Prod.ext ?_ ?_
    · rw [he, he, hxy]
    · rw [hzero (e x).2, hzero (e y).2]
