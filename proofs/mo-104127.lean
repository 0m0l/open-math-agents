import OMAStatements.S_mo_104127

namespace OMA.P_mo_104127

open OMA.S_mo_104127

section GrpHelpers

variable {Qc : Type} (Q : GrpStruct Qc)

private lemma grp_mul_left_cancel {a b c : Qc} (h : Q.mul a b = Q.mul a c) : b = c := by
  have h1 : Q.mul (Q.inv a) (Q.mul a b) = Q.mul (Q.inv a) (Q.mul a c) :=
    congrArg (Q.mul (Q.inv a)) h
  rw [← Q.mul_assoc, ← Q.mul_assoc, Q.inv_mul_cancel, Q.one_mul, Q.one_mul] at h1
  exact h1

private lemma grp_hom_map_one {Hc : Type} {H : GrpStruct Hc} (φ : GrpHom H Q) :
    φ.toFun H.one = Q.one := by
  have h1 : Q.mul (φ.toFun H.one) (φ.toFun H.one) = Q.mul (φ.toFun H.one) Q.one := by
    rw [← φ.map_mul, H.one_mul, Q.mul_one]
  exact grp_mul_left_cancel Q h1

private def conjQ (g x : Qc) : Qc :=
  Q.mul (Q.mul g x) (Q.inv g)

private lemma conjQ_one (g : Qc) : conjQ Q g Q.one = Q.one := by
  unfold conjQ
  rw [Q.mul_one, Q.mul_inv_cancel]

private lemma conjQ_mul_g (g x : Qc) : Q.mul (conjQ Q g x) g = Q.mul g x := by
  unfold conjQ
  rw [Q.mul_assoc, Q.inv_mul_cancel, Q.mul_one]

private lemma conjQ_mul (g x y : Qc) :
    conjQ Q g (Q.mul x y) = Q.mul (conjQ Q g x) (conjQ Q g y) := by
  unfold conjQ
  calc
    Q.mul (Q.mul g (Q.mul x y)) (Q.inv g)
        = Q.mul (Q.mul (Q.mul g x) y) (Q.inv g) := by rw [← Q.mul_assoc g x y]
    _ = Q.mul (Q.mul (Q.mul (Q.mul g x) Q.one) y) (Q.inv g) := by rw [Q.mul_one]
    _ = Q.mul (Q.mul (Q.mul (Q.mul g x) (Q.mul (Q.inv g) g)) y) (Q.inv g) := by
          rw [Q.inv_mul_cancel]
    _ = Q.mul (Q.mul (Q.mul (Q.mul (Q.mul g x) (Q.inv g)) g) y) (Q.inv g) := by
          rw [← Q.mul_assoc (Q.mul g x) (Q.inv g) g]
    _ = Q.mul (Q.mul (Q.mul (Q.mul g x) (Q.inv g)) (Q.mul g y)) (Q.inv g) := by
          rw [Q.mul_assoc (Q.mul (Q.mul g x) (Q.inv g)) g y]
    _ = Q.mul (Q.mul (Q.mul g x) (Q.inv g)) (Q.mul (Q.mul g y) (Q.inv g)) := by
          rw [Q.mul_assoc]

end GrpHelpers

section AbGrpHelpers

variable {Ac : Type} (A : AbGrpStruct Ac)

private lemma ab_mul_one (a : Ac) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

private lemma ab_mul_inv_cancel (a : Ac) : A.mul a (A.inv a) = A.one := by
  rw [A.mul_comm, A.inv_mul_cancel]

private lemma ab_mul_left_cancel {a b c : Ac} (h : A.mul a b = A.mul a c) : b = c := by
  have h1 := congrArg (A.mul (A.inv a)) h
  rw [← A.mul_assoc, ← A.mul_assoc, A.inv_mul_cancel, A.one_mul, A.one_mul] at h1
  exact h1

private lemma ab_mul_right_cancel {a b c : Ac} (h : A.mul a c = A.mul b c) : a = b := by
  rw [A.mul_comm a c, A.mul_comm b c] at h
  exact ab_mul_left_cancel A h

private lemma ab_eq_of_mul_inv_eq_one {a b : Ac} (h : A.mul a (A.inv b) = A.one) : a = b := by
  have h1 : A.mul a (A.inv b) = A.mul b (A.inv b) := by
    rw [h, ab_mul_inv_cancel]
  exact ab_mul_right_cancel A h1

private lemma ab_inv_one : A.inv A.one = A.one := by
  have h : A.mul (A.inv A.one) A.one = A.mul A.one A.one := by
    rw [A.inv_mul_cancel, A.one_mul]
  exact ab_mul_right_cancel A h

private lemma ab_inv_inv (a : Ac) : A.inv (A.inv a) = a := by
  have h : A.mul (A.inv a) (A.inv (A.inv a)) = A.mul (A.inv a) a := by
    rw [ab_mul_inv_cancel, A.inv_mul_cancel]
  exact ab_mul_left_cancel A h

private lemma ab_inv_mul (a b : Ac) : A.inv (A.mul a b) = A.mul (A.inv a) (A.inv b) := by
  have h : A.mul (A.mul a b) (A.inv (A.mul a b)) =
      A.mul (A.mul a b) (A.mul (A.inv a) (A.inv b)) := by
    rw [ab_mul_inv_cancel]
    calc
      A.one = A.mul A.one A.one := (A.one_mul A.one).symm
      _ = A.mul (A.mul a (A.inv a)) (A.mul b (A.inv b)) := by
            rw [ab_mul_inv_cancel, ab_mul_inv_cancel]
      _ = A.mul a (A.mul (A.inv a) (A.mul b (A.inv b))) := by rw [A.mul_assoc]
      _ = A.mul a (A.mul (A.mul (A.inv a) b) (A.inv b)) := by rw [← A.mul_assoc (A.inv a) b]
      _ = A.mul a (A.mul (A.mul b (A.inv a)) (A.inv b)) := by rw [A.mul_comm (A.inv a) b]
      _ = A.mul a (A.mul b (A.mul (A.inv a) (A.inv b))) := by rw [A.mul_assoc b (A.inv a)]
      _ = A.mul (A.mul a b) (A.mul (A.inv a) (A.inv b)) := by rw [← A.mul_assoc]
  exact ab_mul_left_cancel A h

private lemma ab_mul4_swap (a b c d : Ac) :
    A.mul (A.mul a b) (A.mul c d) = A.mul (A.mul a c) (A.mul b d) := by
  calc
    A.mul (A.mul a b) (A.mul c d)
        = A.mul a (A.mul b (A.mul c d)) := by rw [A.mul_assoc]
    _ = A.mul a (A.mul (A.mul b c) d) := by rw [← A.mul_assoc b c d]
    _ = A.mul a (A.mul (A.mul c b) d) := by rw [A.mul_comm b c]
    _ = A.mul a (A.mul c (A.mul b d)) := by rw [A.mul_assoc c b d]
    _ = A.mul (A.mul a c) (A.mul b d) := by rw [← A.mul_assoc]

private lemma ab_mul_cancel_pair {a b c : Ac} :
    A.mul (A.mul a b) (A.inv (A.mul c b)) = A.mul a (A.inv c) := by
  rw [ab_inv_mul, ab_mul4_swap, ab_mul_inv_cancel, ab_mul_one]

private lemma ab_mul_cancel_pair_left {a b c : Ac} :
    A.mul (A.mul a b) (A.inv (A.mul a c)) = A.mul b (A.inv c) := by
  rw [A.mul_comm a b, A.mul_comm a c]
  exact ab_mul_cancel_pair A

private lemma ab_mul_inv_eq_of_cross {u v c neg pos : Ac}
    (h1 : A.mul u neg = A.mul pos v)
    (h2 : A.mul c neg = pos) :
    A.mul u (A.inv v) = c := by
  have h3 : A.mul (A.mul u (A.inv v)) (A.mul v neg) = A.mul c (A.mul v neg) := by
    calc
      A.mul (A.mul u (A.inv v)) (A.mul v neg)
          = A.mul (A.mul u neg) (A.mul (A.inv v) v) := by
              rw [A.mul_comm v neg, ab_mul4_swap]
      _ = A.mul (A.mul pos v) A.one := by rw [h1, A.inv_mul_cancel]
      _ = A.mul pos v := by rw [ab_mul_one]
      _ = A.mul (A.mul c neg) v := by rw [h2]
      _ = A.mul c (A.mul v neg) := by rw [A.mul_assoc, A.mul_comm neg v]
  exact ab_mul_right_cancel A h3

private lemma ab_triplet_cancel (p q r : Ac) :
    A.mul (A.mul (A.mul p (A.inv q)) r) q = A.mul p r := by
  calc
    A.mul (A.mul (A.mul p (A.inv q)) r) q
        = A.mul (A.mul p (A.inv q)) (A.mul r q) := by rw [A.mul_assoc]
    _ = A.mul (A.mul p (A.inv q)) (A.mul q r) := by rw [A.mul_comm r q]
    _ = A.mul (A.mul (A.mul p (A.inv q)) q) r := by rw [← A.mul_assoc]
    _ = A.mul (A.mul p (A.mul (A.inv q) q)) r := by rw [A.mul_assoc p]
    _ = A.mul p r := by rw [A.inv_mul_cancel, ab_mul_one]

private lemma ab_inv_triplet_cancel (p q r : Ac) :
    A.mul (A.inv (A.mul (A.mul p (A.inv q)) r)) (A.mul p r) = q := by
  rw [ab_inv_mul, ab_inv_mul, ab_inv_inv]
  calc
    A.mul (A.mul (A.mul (A.inv p) q) (A.inv r)) (A.mul p r)
        = A.mul (A.mul (A.mul (A.inv p) q) p) (A.mul (A.inv r) r) := by
            rw [ab_mul4_swap]
    _ = A.mul (A.mul q (A.mul (A.inv p) p)) A.one := by
            rw [A.inv_mul_cancel, A.mul_comm (A.inv p) q, A.mul_assoc q (A.inv p) p]
    _ = q := by rw [A.inv_mul_cancel, ab_mul_one, ab_mul_one]

end AbGrpHelpers

section H3Construction

variable {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}

private def oneCochain2 (Q : GrpStruct Qc) (A : AbGrpStruct Ac) : NormCochain2 Q A where
  g := fun _ _ => A.one
  norm1 := fun _ => rfl
  norm2 := fun _ => rfl

private lemma coboundary3_one (x y z : Qc) :
    coboundary3 (oneCochain2 Q A) x y z = A.one := by
  unfold coboundary3 oneCochain2
  simp only [ab_inv_one, A.one_mul]

private def invCochain2 (η : NormCochain2 Q A) : NormCochain2 Q A where
  g := fun x y => A.inv (η.g x y)
  norm1 := fun y => by rw [η.norm1, ab_inv_one]
  norm2 := fun x => by rw [η.norm2, ab_inv_one]

private lemma coboundary3_inv (η : NormCochain2 Q A) (x y z : Qc) :
    coboundary3 (invCochain2 η) x y z = A.inv (coboundary3 η x y z) := by
  unfold coboundary3 invCochain2
  simp only [ab_inv_mul]

private def mulCocycle3 (ω₁ ω₂ : NormCocycle3 Q A) : NormCocycle3 Q A where
  f := fun x y z => A.mul (ω₁.f x y z) (ω₂.f x y z)
  norm1 := fun y z => by rw [ω₁.norm1, ω₂.norm1, A.one_mul]
  norm2 := fun x z => by rw [ω₁.norm2, ω₂.norm2, A.one_mul]
  norm3 := fun x y => by rw [ω₁.norm3, ω₂.norm3, A.one_mul]
  cocycle := fun x y z w => by
    calc
      A.mul (A.mul (A.mul (ω₁.f y z w) (ω₂.f y z w))
                   (A.mul (ω₁.f x (Q.mul y z) w) (ω₂.f x (Q.mul y z) w)))
            (A.mul (ω₁.f x y z) (ω₂.f x y z))
          = A.mul (A.mul (A.mul (ω₁.f y z w) (ω₁.f x (Q.mul y z) w))
                         (A.mul (ω₂.f y z w) (ω₂.f x (Q.mul y z) w)))
                  (A.mul (ω₁.f x y z) (ω₂.f x y z)) := by
              rw [ab_mul4_swap A (ω₁.f y z w) (ω₂.f y z w)]
      _ = A.mul (A.mul (A.mul (ω₁.f y z w) (ω₁.f x (Q.mul y z) w)) (ω₁.f x y z))
                (A.mul (A.mul (ω₂.f y z w) (ω₂.f x (Q.mul y z) w)) (ω₂.f x y z)) := by
            rw [ab_mul4_swap]
      _ = A.mul (A.mul (ω₁.f x y (Q.mul z w)) (ω₁.f (Q.mul x y) z w))
                (A.mul (ω₂.f x y (Q.mul z w)) (ω₂.f (Q.mul x y) z w)) := by
            rw [ω₁.cocycle, ω₂.cocycle]
      _ = A.mul (A.mul (ω₁.f x y (Q.mul z w)) (ω₂.f x y (Q.mul z w)))
                (A.mul (ω₁.f (Q.mul x y) z w) (ω₂.f (Q.mul x y) z w)) := by
            rw [ab_mul4_swap]

private def oneCocycle3 (Q : GrpStruct Qc) (A : AbGrpStruct Ac) : NormCocycle3 Q A where
  f := fun _ _ _ => A.one
  norm1 := fun _ _ => rfl
  norm2 := fun _ _ => rfl
  norm3 := fun _ _ => rfl
  cocycle := fun _ _ _ _ => by simp only [A.one_mul]

private def invCocycle3 (ω : NormCocycle3 Q A) : NormCocycle3 Q A where
  f := fun x y z => A.inv (ω.f x y z)
  norm1 := fun y z => by rw [ω.norm1, ab_inv_one]
  norm2 := fun x z => by rw [ω.norm2, ab_inv_one]
  norm3 := fun x y => by rw [ω.norm3, ab_inv_one]
  cocycle := fun x y z w => by
    rw [← ab_inv_mul, ← ab_inv_mul, ← ab_inv_mul, ω.cocycle]

private lemma h3_eq_of_pointwise {ω₁ ω₂ : NormCocycle3 Q A}
    (h : ∀ x y z : Qc, ω₁.f x y z = ω₂.f x y z) :
    Quot.mk (H3Rel Q A) ω₁ = Quot.mk (H3Rel Q A) ω₂ := by
  apply Quot.sound
  refine ⟨oneCochain2 Q A, fun x y z => ?_⟩
  rw [h x y z, ab_mul_inv_cancel, coboundary3_one]

private def h3Mul (Q : GrpStruct Qc) (A : AbGrpStruct Ac) : H3 Q A → H3 Q A → H3 Q A :=
  Quot.lift
    (fun ω₁ =>
      Quot.lift
        (fun ω₂ => Quot.mk (H3Rel Q A) (mulCocycle3 ω₁ ω₂))
        (fun ω₂ ω₂' hrel => by
          rcases hrel with ⟨η, hη⟩
          apply Quot.sound
          refine ⟨η, fun x y z => ?_⟩
          change A.mul (A.mul (ω₁.f x y z) (ω₂.f x y z))
                       (A.inv (A.mul (ω₁.f x y z) (ω₂'.f x y z))) = coboundary3 η x y z
          rw [ab_mul_cancel_pair_left, hη]))
    (fun ω₁ ω₁' hrel => by
      funext c₂
      refine Quot.inductionOn c₂ (fun ω₂ => ?_)
      rcases hrel with ⟨η, hη⟩
      apply Quot.sound
      refine ⟨η, fun x y z => ?_⟩
      change A.mul (A.mul (ω₁.f x y z) (ω₂.f x y z))
                   (A.inv (A.mul (ω₁'.f x y z) (ω₂.f x y z))) = coboundary3 η x y z
      rw [ab_mul_cancel_pair, hη])

private def h3Inv (Q : GrpStruct Qc) (A : AbGrpStruct Ac) : H3 Q A → H3 Q A :=
  Quot.lift
    (fun ω => Quot.mk (H3Rel Q A) (invCocycle3 ω))
    (fun ω₁ ω₂ hrel => by
      rcases hrel with ⟨η, hη⟩
      apply Quot.sound
      refine ⟨invCochain2 η, fun x y z => ?_⟩
      change A.mul (A.inv (ω₁.f x y z)) (A.inv (A.inv (ω₂.f x y z))) =
        coboundary3 (invCochain2 η) x y z
      rw [coboundary3_inv, ← hη, ab_inv_mul])

private def h3AbGrp (Q : GrpStruct Qc) (A : AbGrpStruct Ac) : AbGrpStruct (H3 Q A) where
  mul := h3Mul Q A
  one := Quot.mk (H3Rel Q A) (oneCocycle3 Q A)
  inv := h3Inv Q A
  mul_assoc := fun a b c => by
    refine Quot.inductionOn a (fun ω₁ => ?_)
    refine Quot.inductionOn b (fun ω₂ => ?_)
    refine Quot.inductionOn c (fun ω₃ => ?_)
    exact h3_eq_of_pointwise (fun x y z => A.mul_assoc _ _ _)
  one_mul := fun a => by
    refine Quot.inductionOn a (fun ω => ?_)
    exact h3_eq_of_pointwise (fun x y z => A.one_mul _)
  mul_comm := fun a b => by
    refine Quot.inductionOn a (fun ω₁ => ?_)
    refine Quot.inductionOn b (fun ω₂ => ?_)
    exact h3_eq_of_pointwise (fun x y z => A.mul_comm _ _)
  inv_mul_cancel := fun a => by
    refine Quot.inductionOn a (fun ω => ?_)
    exact h3_eq_of_pointwise (fun x y z => A.inv_mul_cancel _)

end H3Construction

section PullbackAndConjugacy

variable {Hc Qc Ac : Type} {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}

private def pullbackCocycle3 (φ : GrpHom H Q) (ω : NormCocycle3 Q A) : NormCocycle3 H A where
  f := fun x y z => ω.f (φ.toFun x) (φ.toFun y) (φ.toFun z)
  norm1 := fun y z => by rw [grp_hom_map_one Q φ, ω.norm1]
  norm2 := fun x z => by rw [grp_hom_map_one Q φ, ω.norm2]
  norm3 := fun x y => by rw [grp_hom_map_one Q φ, ω.norm3]
  cocycle := fun x y z w => by
    simp only [φ.map_mul]
    exact ω.cocycle (φ.toFun x) (φ.toFun y) (φ.toFun z) (φ.toFun w)

private def pullbackCochain2 (φ : GrpHom H Q) (η : NormCochain2 Q A) : NormCochain2 H A where
  g := fun x y => η.g (φ.toFun x) (φ.toFun y)
  norm1 := fun y => by rw [grp_hom_map_one Q φ, η.norm1]
  norm2 := fun x => by rw [grp_hom_map_one Q φ, η.norm2]

private lemma coboundary3_pullback (φ : GrpHom H Q) (η : NormCochain2 Q A) (x y z : Hc) :
    coboundary3 (pullbackCochain2 φ η) x y z =
      coboundary3 η (φ.toFun x) (φ.toFun y) (φ.toFun z) := by
  unfold coboundary3 pullbackCochain2
  simp only [φ.map_mul]

private def pullbackH3 (φ : GrpHom H Q) : AbHom (h3AbGrp Q A) (h3AbGrp H A) where
  toFun :=
    Quot.lift
      (fun ω => Quot.mk (H3Rel H A) (pullbackCocycle3 φ ω))
      (fun ω₁ ω₂ hrel => by
        rcases hrel with ⟨η, hη⟩
        apply Quot.sound
        refine ⟨pullbackCochain2 φ η, fun x y z => ?_⟩
        rw [coboundary3_pullback]
        exact hη (φ.toFun x) (φ.toFun y) (φ.toFun z))
  map_mul := fun a b => by
    refine Quot.inductionOn a (fun ω₁ => ?_)
    refine Quot.inductionOn b (fun ω₂ => ?_)
    exact h3_eq_of_pointwise (fun _ _ _ => rfl)

/-- Explicit normalized 2-cochain homotopy implementing inner conjugation invariance on `H³(Q, A)`:
    `η_g(u, v) = ω(g, u, v) · ω(u', g, v)⁻¹ · ω(u', v', g)` where `u' = g · u · g⁻¹`. -/
private def conjHomotopy (ω : NormCocycle3 Q A) (g : Qc) : NormCochain2 Q A where
  g := fun u v =>
    A.mul (A.mul (ω.f g u v) (A.inv (ω.f (conjQ Q g u) g v)))
          (ω.f (conjQ Q g u) (conjQ Q g v) g)
  norm1 := fun v => by
    rw [conjQ_one, ω.norm2, ω.norm1, ω.norm1, ab_inv_one, A.one_mul, A.one_mul]
  norm2 := fun u => by
    rw [conjQ_one, ω.norm3, ω.norm3, ω.norm2, ab_inv_one, A.one_mul, A.one_mul]

/-- Pure commutative-monoid elimination of the three intermediate pentagon terms `t1, t2, t3`. -/
private lemma four_pentagon_combine
    {a1 b1 a2 b2 a3 b3 a4 b4 t1 t2 t3 : Ac}
    (h1 : a1 = A.mul b1 t1)
    (h2 : A.mul a2 t2 = A.mul b2 t1)
    (h3 : A.mul a3 t2 = A.mul b3 t3)
    (h4 : a4 = A.mul b4 t3) :
    A.mul (A.mul a1 b2) (A.mul a3 b4) = A.mul (A.mul b1 a2) (A.mul b3 a4) := by
  have m12 : A.mul a1 b2 = A.mul (A.mul b1 a2) t2 := by
    calc
      A.mul a1 b2 = A.mul (A.mul b1 t1) b2 := by rw [h1]
      _ = A.mul b1 (A.mul b2 t1) := by rw [A.mul_assoc, A.mul_comm t1 b2]
      _ = A.mul b1 (A.mul a2 t2) := by rw [h2]
      _ = A.mul (A.mul b1 a2) t2 := by rw [← A.mul_assoc]
  have m34 : A.mul (A.mul a3 b4) t2 = A.mul b3 a4 := by
    calc
      A.mul (A.mul a3 b4) t2 = A.mul b4 (A.mul a3 t2) := by
        rw [A.mul_comm a3 b4, A.mul_assoc]
      _ = A.mul b4 (A.mul b3 t3) := by rw [h3]
      _ = A.mul b3 (A.mul b4 t3) := by rw [← A.mul_assoc, A.mul_comm b4 b3, A.mul_assoc]
      _ = A.mul b3 a4 := by rw [← h4]
  calc
    A.mul (A.mul a1 b2) (A.mul a3 b4)
        = A.mul (A.mul (A.mul b1 a2) t2) (A.mul a3 b4) := by rw [m12]
    _ = A.mul (A.mul b1 a2) (A.mul (A.mul a3 b4) t2) := by
          rw [A.mul_assoc, A.mul_comm t2]
    _ = A.mul (A.mul b1 a2) (A.mul b3 a4) := by rw [m34]

private lemma conj_coboundary_identity (ω : NormCocycle3 Q A) (g x y z : Qc) :
    A.mul (ω.f x y z) (A.inv (ω.f (conjQ Q g x) (conjQ Q g y) (conjQ Q g z))) =
      coboundary3 (conjHomotopy ω g) x y z := by
  let x' := conjQ Q g x
  let y' := conjQ Q g y
  let z' := conjQ Q g z
  let u := ω.f x y z
  let v := ω.f x' y' z'
  let p1 := ω.f g y z
  let q1 := ω.f y' g z
  let r1 := ω.f y' z' g
  let p2 := ω.f g (Q.mul x y) z
  let q2 := ω.f (conjQ Q g (Q.mul x y)) g z
  let r2 := ω.f (conjQ Q g (Q.mul x y)) z' g
  let p3 := ω.f g x (Q.mul y z)
  let q3 := ω.f x' g (Q.mul y z)
  let r3 := ω.f x' (conjQ Q g (Q.mul y z)) g
  let p4 := ω.f g x y
  let q4 := ω.f x' g y
  let r4 := ω.f x' y' g
  let t1 := ω.f (Q.mul x' g) y z
  let t2 := ω.f x' (Q.mul y' g) z
  let t3 := ω.f x' y' (Q.mul z' g)
  -- Four applications of the 3-cocycle pentagon identity
  have h1 : A.mul (A.mul u p2) p4 = A.mul p3 t1 := by
    have hc := ω.cocycle g x y z
    rw [← conjQ_mul_g Q g x] at hc
    exact hc
  have h2 : A.mul (A.mul p1 q4) t2 = A.mul q3 t1 := by
    have hc := ω.cocycle x' g y z
    rw [← conjQ_mul_g Q g y] at hc
    calc
      A.mul (A.mul p1 q4) t2 = A.mul (A.mul p1 t2) q4 := by
        rw [A.mul_assoc, A.mul_comm q4 t2, ← A.mul_assoc]
      _ = A.mul q3 t1 := hc
  have h3 : A.mul (A.mul q1 r4) t2 = A.mul q2 t3 := by
    have hc := ω.cocycle x' y' g z
    rw [← conjQ_mul_g Q g z, ← conjQ_mul Q g x y] at hc
    calc
      A.mul (A.mul q1 r4) t2 = A.mul (A.mul q1 t2) r4 := by
        rw [A.mul_assoc, A.mul_comm r4 t2, ← A.mul_assoc]
      _ = A.mul t3 q2 := hc
      _ = A.mul q2 t3 := A.mul_comm t3 q2
  have h4 : A.mul (A.mul r1 r3) v = A.mul r2 t3 := by
    have hc := ω.cocycle x' y' z' g
    rw [← conjQ_mul Q g y z, ← conjQ_mul Q g x y] at hc
    calc
      A.mul (A.mul r1 r3) v = A.mul t3 r2 := hc
      _ = A.mul r2 t3 := A.mul_comm t3 r2
  -- Combine the four pentagon equations to eliminate t1, t2, t3
  have hcomb :
      A.mul (A.mul (A.mul (A.mul u p2) p4) q3) (A.mul (A.mul q1 r4) r2) =
      A.mul (A.mul p3 (A.mul p1 q4)) (A.mul q2 (A.mul (A.mul r1 r3) v)) :=
    four_pentagon_combine h1 h2 h3 h4
  -- Rearrange hcomb into u * neg = pos * v
  let neg := A.mul (A.mul q1 (A.mul p2 r2)) (A.mul q3 (A.mul p4 r4))
  let pos := A.mul (A.mul (A.mul p1 r1) q2) (A.mul (A.mul p3 r3) q4)
  have h_uneg : A.mul u neg = A.mul pos v := by
    have hL :
        A.mul (A.mul (A.mul (A.mul u p2) p4) q3) (A.mul (A.mul q1 r4) r2) = A.mul u neg := by
      calc
        A.mul (A.mul (A.mul (A.mul u p2) p4) q3) (A.mul (A.mul q1 r4) r2)
            = A.mul (A.mul u (A.mul p2 (A.mul p4 q3))) (A.mul q1 (A.mul r4 r2)) := by
                rw [A.mul_assoc u p2 p4, A.mul_assoc u (A.mul p2 p4) q3,
                    A.mul_assoc p2 p4 q3, A.mul_assoc q1 r4 r2]
        _ = A.mul u (A.mul (A.mul p2 (A.mul p4 q3)) (A.mul q1 (A.mul r4 r2))) := by
              rw [A.mul_assoc]
        _ = A.mul u (A.mul (A.mul p2 q1) (A.mul (A.mul p4 q3) (A.mul r4 r2))) := by
              rw [ab_mul4_swap]
        _ = A.mul u (A.mul (A.mul p2 q1) (A.mul (A.mul p4 r4) (A.mul q3 r2))) := by
              rw [ab_mul4_swap A p4 q3 r4 r2]
        _ = A.mul u (A.mul (A.mul q1 p2) (A.mul (A.mul r2 q3) (A.mul p4 r4))) := by
              rw [A.mul_comm p2 q1, A.mul_comm (A.mul p4 r4) (A.mul q3 r2), A.mul_comm q3 r2]
        _ = A.mul u (A.mul (A.mul q1 (A.mul p2 r2)) (A.mul q3 (A.mul p4 r4))) := by
              rw [← A.mul_assoc (A.mul q1 p2) (A.mul r2 q3),
                  A.mul_assoc q1 p2 (A.mul r2 q3),
                  ← A.mul_assoc p2 r2 q3,
                  ← A.mul_assoc q1 (A.mul p2 r2) q3,
                  A.mul_assoc (A.mul q1 (A.mul p2 r2)) q3 (A.mul p4 r4)]
    have hR :
        A.mul (A.mul p3 (A.mul p1 q4)) (A.mul q2 (A.mul (A.mul r1 r3) v)) = A.mul pos v := by
      calc
        A.mul (A.mul p3 (A.mul p1 q4)) (A.mul q2 (A.mul (A.mul r1 r3) v))
            = A.mul (A.mul p3 (A.mul p1 q4)) (A.mul (A.mul q2 (A.mul r1 r3)) v) := by
                rw [← A.mul_assoc q2 (A.mul r1 r3) v]
        _ = A.mul (A.mul (A.mul p3 (A.mul p1 q4)) (A.mul q2 (A.mul r1 r3))) v := by
              rw [← A.mul_assoc]
        _ = A.mul (A.mul (A.mul p3 q2) (A.mul (A.mul p1 q4) (A.mul r1 r3))) v := by
              rw [ab_mul4_swap]
        _ = A.mul (A.mul (A.mul p3 q2) (A.mul (A.mul p1 r1) (A.mul q4 r3))) v := by
              rw [ab_mul4_swap A p1 q4 r1 r3]
        _ = A.mul (A.mul (A.mul (A.mul p1 r1) q2) (A.mul (A.mul p3 r3) q4)) v := by
              rw [A.mul_comm p3 q2, ab_mul4_swap A q2 p3 (A.mul p1 r1) (A.mul q4 r3),
                  A.mul_comm q2 (A.mul p1 r1), A.mul_comm q4 r3, ← A.mul_assoc p3 r3 q4]
    rw [← hL, ← hR]
    exact hcomb
  -- Show coboundary3 (conjHomotopy ω g) x y z * neg = pos directly by cancelling each pair
  have h_cneg : A.mul (coboundary3 (conjHomotopy ω g) x y z) neg = pos := by
    unfold coboundary3 conjHomotopy
    change A.mul
        (A.mul (A.mul (A.mul (A.mul p1 (A.inv q1)) r1)
                      (A.inv (A.mul (A.mul p2 (A.inv q2)) r2)))
               (A.mul (A.mul (A.mul p3 (A.inv q3)) r3)
                      (A.inv (A.mul (A.mul p4 (A.inv q4)) r4))))
        (A.mul (A.mul q1 (A.mul p2 r2)) (A.mul q3 (A.mul p4 r4))) =
      A.mul (A.mul (A.mul p1 r1) q2) (A.mul (A.mul p3 r3) q4)
    rw [ab_mul4_swap A
          (A.mul (A.mul (A.mul p1 (A.inv q1)) r1) (A.inv (A.mul (A.mul p2 (A.inv q2)) r2)))
          (A.mul (A.mul (A.mul p3 (A.inv q3)) r3) (A.inv (A.mul (A.mul p4 (A.inv q4)) r4))),
        ab_mul4_swap A (A.mul (A.mul p1 (A.inv q1)) r1) (A.inv (A.mul (A.mul p2 (A.inv q2)) r2)),
        ab_mul4_swap A (A.mul (A.mul p3 (A.inv q3)) r3) (A.inv (A.mul (A.mul p4 (A.inv q4)) r4)),
        ab_triplet_cancel, ab_inv_triplet_cancel,
        ab_triplet_cancel, ab_inv_triplet_cancel]
  exact ab_mul_inv_eq_of_cross A h_uneg h_cneg

private lemma pullback_conj_eq (φ ψ : GrpHom H Q) (g : Qc)
    (hconj : ∀ h : Hc, ψ.toFun h = Q.mul (Q.mul g (φ.toFun h)) (Q.inv g))
    (c : H3 Q A) :
    (pullbackH3 φ).toFun c = (pullbackH3 ψ).toFun c := by
  refine Quot.inductionOn c (fun ω => ?_)
  apply Quot.sound
  refine ⟨pullbackCochain2 φ (conjHomotopy ω g), fun x y z => ?_⟩
  rw [coboundary3_pullback]
  change A.mul (ω.f (φ.toFun x) (φ.toFun y) (φ.toFun z))
               (A.inv (ω.f (ψ.toFun x) (ψ.toFun y) (ψ.toFun z))) =
    coboundary3 (conjHomotopy ω g) (φ.toFun x) (φ.toFun y) (φ.toFun z)
  rw [hconj x, hconj y, hconj z]
  exact conj_coboundary_identity ω g (φ.toFun x) (φ.toFun y) (φ.toFun z)

end PullbackAndConjugacy

section Z2Cohomology

variable {Ac : Type} (A : AbGrpStruct Ac)

private def twoTorsAbGrp : AbGrpStruct (TwoTorsion A) where
  mul := fun x y =>
    ⟨A.mul x.1 y.1, by
      rw [ab_mul4_swap, x.2, y.2, A.one_mul]⟩
  one := ⟨A.one, A.one_mul A.one⟩
  inv := fun x => x
  mul_assoc := fun a b c => Subtype.ext (A.mul_assoc a.1 b.1 c.1)
  one_mul := fun a => Subtype.ext (A.one_mul a.1)
  mul_comm := fun a b => Subtype.ext (A.mul_comm a.1 b.1)
  inv_mul_cancel := fun a => Subtype.ext a.2

private lemma cocycle_z2_sq (ω : NormCocycle3 z2Grp A) :
    A.mul (ω.f true true true) (ω.f true true true) = A.one := by
  have hc := ω.cocycle true true true true
  change A.mul (A.mul (ω.f true true true) (ω.f true z2Grp.one true)) (ω.f true true true) =
    A.mul (ω.f true true z2Grp.one) (ω.f z2Grp.one true true) at hc
  rw [ω.norm2, ab_mul_one, ω.norm3, ω.norm1, A.one_mul] at hc
  exact hc

private lemma coboundary3_z2_ttt (η : NormCochain2 z2Grp A) :
    coboundary3 η true true true = A.one := by
  unfold coboundary3
  change A.mul (A.mul (η.g true true) (A.inv (η.g z2Grp.one true)))
               (A.mul (η.g true z2Grp.one) (A.inv (η.g true true))) = A.one
  rw [η.norm1, η.norm2, ab_inv_one, ab_mul_one, A.one_mul, ab_mul_inv_cancel]

private def h3Z2ToTors : AbHom (h3AbGrp z2Grp A) (twoTorsAbGrp A) where
  toFun :=
    Quot.lift
      (fun ω => ⟨ω.f true true true, cocycle_z2_sq A ω⟩)
      (fun ω₁ ω₂ hrel => by
        rcases hrel with ⟨η, hη⟩
        apply Subtype.ext
        have h1 := hη true true true
        rw [coboundary3_z2_ttt] at h1
        exact ab_eq_of_mul_inv_eq_one A h1)
  map_mul := fun a b => by
    refine Quot.inductionOn a (fun ω₁ => ?_)
    refine Quot.inductionOn b (fun ω₂ => ?_)
    exact Subtype.ext rfl

private def mkZ2Cocycle (a : TwoTorsion A) : NormCocycle3 z2Grp A where
  f := fun x y z =>
    match x, y, z with
    | true, true, true => a.1
    | _, _, _ => A.one
  norm1 := fun y z => by cases y <;> cases z <;> rfl
  norm2 := fun x z => by cases x <;> cases z <;> rfl
  norm3 := fun x y => by cases x <;> cases y <;> rfl
  cocycle := fun x y z w => by
    cases x <;> cases y <;> cases z <;> cases w <;>
      simp only [z2Grp, Bool.xor_false, Bool.xor_true,
        Bool.not_true, Bool.not_false, A.one_mul, ab_mul_one, a.2]

private def torsToH3Z2 : AbHom (twoTorsAbGrp A) (h3AbGrp z2Grp A) where
  toFun := fun a => Quot.mk (H3Rel z2Grp A) (mkZ2Cocycle A a)
  map_mul := fun a b => by
    apply h3_eq_of_pointwise
    intro x y z
    cases x <;> cases y <;> cases z <;>
      simp only [mkZ2Cocycle, mulCocycle3, twoTorsAbGrp, A.one_mul]

private lemma tors_of_to (c : H3 z2Grp A) :
    (torsToH3Z2 A).toFun ((h3Z2ToTors A).toFun c) = c := by
  refine Quot.inductionOn c (fun ω => ?_)
  apply h3_eq_of_pointwise
  intro x y z
  cases x
  · exact (ω.norm1 y z).symm
  · cases y
    · exact (ω.norm2 true z).symm
    · cases z
      · exact (ω.norm3 true true).symm
      · rfl

private lemma to_of_tors (a : TwoTorsion A) :
    (h3Z2ToTors A).toFun ((torsToH3Z2 A).toFun a) = a :=
  Subtype.ext rfl

private lemma h3Z2_two_classes (ζ : Ac) (hζ_ne : ζ ≠ A.one) (hζ_sq : A.mul ζ ζ = A.one)
    (huniq : ∀ a : Ac, A.mul a a = A.one → a = A.one ∨ a = ζ) :
    ∃ c0 c1 : H3 z2Grp A, c0 ≠ c1 ∧ ∀ c : H3 z2Grp A, c = c0 ∨ c = c1 := by
  let a0 : TwoTorsion A := ⟨A.one, A.one_mul A.one⟩
  let a1 : TwoTorsion A := ⟨ζ, hζ_sq⟩
  refine ⟨(torsToH3Z2 A).toFun a0, (torsToH3Z2 A).toFun a1, ?_, ?_⟩
  · intro heq
    have hval := congrArg (fun c => ((h3Z2ToTors A).toFun c).1) heq
    exact hζ_ne hval.symm
  · intro c
    rcases huniq ((h3Z2ToTors A).toFun c).1 ((h3Z2ToTors A).toFun c).2 with h0 | h1
    · left
      rw [← tors_of_to A c]
      exact congrArg (torsToH3Z2 A).toFun (Subtype.ext h0)
    · right
      rw [← tors_of_to A c]
      exact congrArg (torsToH3Z2 A).toFun (Subtype.ext h1)

end Z2Cohomology

end OMA.P_mo_104127

theorem OMA.solution : type_of% @OMA.S_mo_104127.main := by
  constructor
  · intro Hc Qc Ac H Q A
    refine ⟨OMA.P_mo_104127.h3AbGrp Q A, OMA.P_mo_104127.h3AbGrp H A,
      OMA.P_mo_104127.pullbackH3, ?_, ?_, ?_, ?_⟩
    · intro ω₁ ω₂
      exact ⟨OMA.P_mo_104127.mulCocycle3 ω₁ ω₂, fun _ _ _ => rfl, rfl⟩
    · intro ω₁ ω₂
      exact ⟨OMA.P_mo_104127.mulCocycle3 ω₁ ω₂, fun _ _ _ => rfl, rfl⟩
    · intro φ ω
      exact ⟨OMA.P_mo_104127.pullbackCocycle3 φ ω, fun _ _ _ => rfl, rfl⟩
    · intro φ ψ g hconj c
      exact OMA.P_mo_104127.pullback_conj_eq φ ψ g hconj c
  · intro Ac A
    refine ⟨OMA.P_mo_104127.h3AbGrp OMA.S_mo_104127.z2Grp A,
      OMA.P_mo_104127.twoTorsAbGrp A,
      OMA.P_mo_104127.h3Z2ToTors A,
      OMA.P_mo_104127.torsToH3Z2 A,
      fun _ _ => rfl, rfl, fun _ => rfl,
      OMA.P_mo_104127.tors_of_to A,
      OMA.P_mo_104127.to_of_tors A,
      OMA.P_mo_104127.h3Z2_two_classes A⟩
