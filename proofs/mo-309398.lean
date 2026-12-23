import OMAStatements.S_mo_309398

open OMA.S_mo_309398

namespace OMA.S_mo_309398.Proof

/-! ### Basic lemmas for `Grp` and `AbGrp` -/

private lemma grp_mul_inv (G : Grp) (a : G.carrier) : G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.mul a (G.inv a))) (G.mul a (G.inv a)) = G.one := G.inv_mul _
  have h2 : G.mul (G.mul a (G.inv a)) (G.mul a (G.inv a)) = G.mul a (G.inv a) := by
    calc G.mul (G.mul a (G.inv a)) (G.mul a (G.inv a))
        = G.mul a (G.mul (G.inv a) (G.mul a (G.inv a))) := G.mul_assoc _ _ _
      _ = G.mul a (G.mul (G.mul (G.inv a) a) (G.inv a)) := by rw [G.mul_assoc]
      _ = G.mul a (G.mul G.one (G.inv a)) := by rw [G.inv_mul]
      _ = G.mul a (G.inv a) := by rw [G.one_mul]
  calc G.mul a (G.inv a)
      = G.mul G.one (G.mul a (G.inv a)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (G.mul a (G.inv a))) (G.mul a (G.inv a))) (G.mul a (G.inv a)) := by
        rw [h1]
    _ = G.mul (G.inv (G.mul a (G.inv a))) (G.mul (G.mul a (G.inv a)) (G.mul a (G.inv a))) :=
        G.mul_assoc _ _ _
    _ = G.mul (G.inv (G.mul a (G.inv a))) (G.mul a (G.inv a)) := by rw [h2]
    _ = G.one := h1

private lemma grp_mul_one (G : Grp) (a : G.carrier) : G.mul a G.one = a := by
  calc G.mul a G.one
      = G.mul a (G.mul (G.inv a) a) := by rw [G.inv_mul]
    _ = G.mul (G.mul a (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one a := by rw [grp_mul_inv]
    _ = a := G.one_mul a

private lemma grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.inv_mul G.one
  rwa [grp_mul_one] at h

private lemma grp_inv_mul (G : Grp) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    calc G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b)
        = G.mul (G.inv b) (G.mul (G.inv a) (G.mul a b)) := G.mul_assoc _ _ _
      _ = G.mul (G.inv b) (G.mul (G.mul (G.inv a) a) b) := by rw [G.mul_assoc]
      _ = G.mul (G.inv b) (G.mul G.one b) := by rw [G.inv_mul]
      _ = G.mul (G.inv b) b := by rw [G.one_mul]
      _ = G.one := G.inv_mul b
  calc G.inv (G.mul a b)
      = G.mul G.one (G.inv (G.mul a b)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b)) (G.inv (G.mul a b)) := by rw [h]
    _ = G.mul (G.mul (G.inv b) (G.inv a)) (G.mul (G.mul a b) (G.inv (G.mul a b))) := G.mul_assoc _ _ _
    _ = G.mul (G.mul (G.inv b) (G.inv a)) G.one := by rw [grp_mul_inv]
    _ = G.mul (G.inv b) (G.inv a) := grp_mul_one G _

private lemma ab_add_zero (A : AbGrp) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma ab_eq_of_add_neg_eq_zero (A : AbGrp) {a b : A.carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  calc a = A.add a A.zero := (ab_add_zero A a).symm
    _ = A.add a (A.add (A.neg b) b) := by rw [A.add_comm (A.neg b) b, A.add_neg]
    _ = A.add (A.add a (A.neg b)) b := (A.add_assoc _ _ _).symm
    _ = A.add A.zero b := by rw [h]
    _ = b := A.zero_add b

private lemma ab_map_zero {A B : AbGrp} (f : A.carrier → B.carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  have h : f A.zero = B.add (f A.zero) (f A.zero) := by
    have := hf A.zero A.zero
    rwa [A.zero_add] at this
  calc f A.zero
      = B.add (f A.zero) B.zero := (ab_add_zero B _).symm
    _ = B.add (f A.zero) (B.add (f A.zero) (B.neg (f A.zero))) := by rw [B.add_neg]
    _ = B.add (B.add (f A.zero) (f A.zero)) (B.neg (f A.zero)) := (B.add_assoc _ _ _).symm
    _ = B.add (f A.zero) (B.neg (f A.zero)) := by rw [← h]
    _ = B.zero := B.add_neg _

private lemma bd_one (X : CrossedMod) : X.bd X.H.one = X.G.one := by
  have h : X.bd X.H.one = X.G.mul (X.bd X.H.one) (X.bd X.H.one) := by
    have := X.bd_mul X.H.one X.H.one
    rwa [X.H.one_mul] at this
  calc X.bd X.H.one
      = X.G.mul (X.G.inv (X.bd X.H.one)) (X.G.mul (X.bd X.H.one) (X.bd X.H.one)) := by
        rw [← X.G.mul_assoc, X.G.inv_mul, X.G.one_mul]
    _ = X.G.mul (X.G.inv (X.bd X.H.one)) (X.bd X.H.one) := by rw [← h]
    _ = X.G.one := X.G.inv_mul _

private lemma bd_inv (X : CrossedMod) (h : X.H.carrier) :
    X.bd (X.H.inv h) = X.G.inv (X.bd h) := by
  have h1 : X.G.mul (X.bd (X.H.inv h)) (X.bd h) = X.G.one := by
    rw [← X.bd_mul, X.H.inv_mul, bd_one]
  calc X.bd (X.H.inv h)
      = X.G.mul (X.bd (X.H.inv h)) X.G.one := (grp_mul_one X.G _).symm
    _ = X.G.mul (X.bd (X.H.inv h)) (X.G.mul (X.bd h) (X.G.inv (X.bd h))) := by rw [grp_mul_inv]
    _ = X.G.mul (X.G.mul (X.bd (X.H.inv h)) (X.bd h)) (X.G.inv (X.bd h)) := (X.G.mul_assoc _ _ _).symm
    _ = X.G.mul X.G.one (X.G.inv (X.bd h)) := by rw [h1]
    _ = X.G.inv (X.bd h) := X.G.one_mul _

/-! ### Part 1: Homotopy groups of a crossed module -/

private lemma part1 (X : CrossedMod) :
    (∀ h1 h2, X.bd h1 = X.G.one → X.H.mul h1 h2 = X.H.mul h2 h1) ∧
    (∀ g h, ∃ h', X.bd h' = X.G.mul (X.G.mul g (X.bd h)) (X.G.inv g)) ∧
    (∀ g h, X.bd h = X.G.one → X.bd (X.act g h) = X.G.one) := by
  refine ⟨fun h1 h2 hbd => ?_, fun g h => ⟨X.act g h, X.equivar g h⟩, fun g h hbd => ?_⟩
  · have hp := X.peiffer h1 h2
    rw [hbd, X.act_one] at hp
    calc X.H.mul h1 h2
        = X.H.mul (X.H.mul h1 h2) X.H.one := (grp_mul_one X.H _).symm
      _ = X.H.mul (X.H.mul h1 h2) (X.H.mul (X.H.inv h1) h1) := by rw [X.H.inv_mul]
      _ = X.H.mul (X.H.mul (X.H.mul h1 h2) (X.H.inv h1)) h1 := (X.H.mul_assoc _ _ _).symm
      _ = X.H.mul h2 h1 := by rw [← hp]
  · rw [X.equivar, hbd, grp_mul_one, grp_mul_inv]

/-! ### Part 2: Heart equivalence `D_qc(B X)^heart ≃ Rep(π₀(X))` -/

private def pi0Rel (X : CrossedMod) (g1 g2 : X.G.carrier) : Prop :=
  ∃ h : X.H.carrier, X.bd h = X.G.mul g1 (X.G.inv g2)

private lemma pi0Rel_mul_left (X : CrossedMod) {g1 g2 : X.G.carrier} (g3 : X.G.carrier)
    (h : pi0Rel X g1 g2) : pi0Rel X (X.G.mul g1 g3) (X.G.mul g2 g3) := by
  rcases h with ⟨h0, hh0⟩
  refine ⟨h0, ?_⟩
  rw [hh0, grp_inv_mul, X.G.mul_assoc, ← X.G.mul_assoc g3, grp_mul_inv, X.G.one_mul]

private lemma pi0Rel_mul_right (X : CrossedMod) (g1 : X.G.carrier) {g2 g3 : X.G.carrier}
    (h : pi0Rel X g2 g3) : pi0Rel X (X.G.mul g1 g2) (X.G.mul g1 g3) := by
  rcases h with ⟨h0, hh0⟩
  refine ⟨X.act g1 h0, ?_⟩
  rw [X.equivar, hh0, grp_inv_mul, X.G.mul_assoc, X.G.mul_assoc, ← X.G.mul_assoc g1 g2]

private lemma pi0Rel_inv (X : CrossedMod) {g1 g2 : X.G.carrier} (h : pi0Rel X g1 g2) :
    pi0Rel X (X.G.inv g1) (X.G.inv g2) := by
  rcases h with ⟨h0, hh0⟩
  -- g1⁻¹ * (g2⁻¹)⁻¹ = g1⁻¹ * g2 = g1⁻¹ * (g1 * g2⁻¹)⁻¹ * g1 = g1⁻¹ * bd(h0⁻¹) * g1
  refine ⟨X.act (X.G.inv g1) (X.H.inv h0), ?_⟩
  rw [X.equivar, bd_inv, hh0, grp_inv_mul]
  have hinv_inv : ∀ a : X.G.carrier, X.G.inv (X.G.inv a) = a := fun a => by
    calc X.G.inv (X.G.inv a)
        = X.G.mul (X.G.inv (X.G.inv a)) X.G.one := (grp_mul_one X.G _).symm
      _ = X.G.mul (X.G.inv (X.G.inv a)) (X.G.mul (X.G.inv a) a) := by rw [X.G.inv_mul]
      _ = X.G.mul (X.G.mul (X.G.inv (X.G.inv a)) (X.G.inv a)) a := (X.G.mul_assoc _ _ _).symm
      _ = X.G.mul X.G.one a := by rw [X.G.inv_mul]
      _ = a := X.G.one_mul a
  rw [hinv_inv, hinv_inv, X.G.mul_assoc, X.G.mul_assoc, X.G.inv_mul, grp_mul_one]

private def pi0Grp (X : CrossedMod) : Grp where
  carrier := Quot (pi0Rel X)
  one := Quot.mk (pi0Rel X) X.G.one
  mul := Quot.lift
    (fun g1 => Quot.lift
      (fun g2 => Quot.mk (pi0Rel X) (X.G.mul g1 g2))
      (fun _ _ h => Quot.sound (pi0Rel_mul_right X g1 h)))
    (fun _ _ h => funext fun y => Quot.inductionOn y fun g3 =>
      Quot.sound (pi0Rel_mul_left X g3 h))
  inv := Quot.lift
    (fun g => Quot.mk (pi0Rel X) (X.G.inv g))
    (fun _ _ h => Quot.sound (pi0Rel_inv X h))
  mul_assoc := fun a b c =>
    Quot.inductionOn a fun g1 => Quot.inductionOn b fun g2 => Quot.inductionOn c fun g3 =>
      congrArg (Quot.mk (pi0Rel X)) (X.G.mul_assoc g1 g2 g3)
  one_mul := fun a =>
    Quot.inductionOn a fun g => congrArg (Quot.mk (pi0Rel X)) (X.G.one_mul g)
  inv_mul := fun a =>
    Quot.inductionOn a fun g => congrArg (Quot.mk (pi0Rel X)) (X.G.inv_mul g)

private lemma pi0Rel_eqv (X : CrossedMod) : Equivalence (pi0Rel X) where
  refl g := ⟨X.H.one, by rw [bd_one, grp_mul_inv]⟩
  symm := fun {g1 g2} ⟨h, hh⟩ => ⟨X.H.inv h, by
    rw [bd_inv, hh, grp_inv_mul]
    have hinv_inv : X.G.inv (X.G.inv g2) = g2 := by
      calc X.G.inv (X.G.inv g2)
          = X.G.mul (X.G.inv (X.G.inv g2)) (X.G.mul (X.G.inv g2) g2) := by
            rw [X.G.inv_mul, grp_mul_one]
        _ = X.G.mul (X.G.mul (X.G.inv (X.G.inv g2)) (X.G.inv g2)) g2 := (X.G.mul_assoc _ _ _).symm
        _ = g2 := by rw [X.G.inv_mul, X.G.one_mul]
    rw [hinv_inv]⟩
  trans := fun {g1 g2 g3} ⟨h1, hh1⟩ ⟨h2, hh2⟩ => ⟨X.H.mul h1 h2, by
    rw [X.bd_mul, hh1, hh2, X.G.mul_assoc, ← X.G.mul_assoc (X.G.inv g2), X.G.inv_mul, X.G.one_mul]⟩

private lemma pi0_quot_eq_iff (X : CrossedMod) (g1 g2 : X.G.carrier) :
    Quot.mk (pi0Rel X) g1 = Quot.mk (pi0Rel X) g2 ↔ pi0Rel X g1 g2 := by
  constructor
  · intro heq
    let f : Quot (pi0Rel X) → Prop := Quot.lift (fun g => pi0Rel X g1 g)
      (fun a b hab => propext ⟨fun h1 => (pi0Rel_eqv X).trans h1 hab,
        fun h2 => (pi0Rel_eqv X).trans h2 ((pi0Rel_eqv X).symm hab)⟩)
    have h1 : f (Quot.mk (pi0Rel X) g1) := (pi0Rel_eqv X).refl g1
    rw [heq] at h1
    exact h1
  · exact Quot.sound

private lemma part2 (X : CrossedMod) :
    ∃ (Q : Grp) (q : X.G.carrier → Q.carrier),
      (∀ g1 g2, q (X.G.mul g1 g2) = Q.mul (q g1) (q g2)) ∧
      (∀ y : Q.carrier, ∃ g, q g = y) ∧
      (∀ g, q g = Q.one ↔ ∃ h, X.bd h = g) ∧
      (∀ (V : AbGrp) (R : HeartRep X V),
        ∃ RQ : GrpRep Q V,
          (∀ g v, RQ.rho (q g) v = R.rep.rho g v) ∧
          (∀ RQ' : GrpRep Q V,
            (∀ g v, RQ'.rho (q g) v = R.rep.rho g v) →
            ∀ y v, RQ'.rho y v = RQ.rho y v)) ∧
      (∀ (V : AbGrp) (RQ : GrpRep Q V),
        ∃ R : HeartRep X V,
          ∀ g v, R.rep.rho g v = RQ.rho (q g) v) ∧
      (∀ (V1 V2 : AbGrp) (R1 : HeartRep X V1) (R2 : HeartRep X V2)
         (RQ1 : GrpRep Q V1) (RQ2 : GrpRep Q V2),
        (∀ g v, RQ1.rho (q g) v = R1.rep.rho g v) →
        (∀ g v, RQ2.rho (q g) v = R2.rep.rho g v) →
        ∀ f : AbHom V1 V2,
          (∀ g v, f.toFun (R1.rep.rho g v) = R2.rep.rho g (f.toFun v)) ↔
          (∀ y v, f.toFun (RQ1.rho y v) = RQ2.rho y (f.toFun v))) := by
  let Q := pi0Grp X
  let q : X.G.carrier → Q.carrier := Quot.mk (pi0Rel X)
  refine ⟨Q, q, fun _ _ => rfl, fun y => Quot.inductionOn y fun g => ⟨g, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro g
    change Quot.mk (pi0Rel X) g = Quot.mk (pi0Rel X) X.G.one ↔ _
    rw [pi0_quot_eq_iff X g X.G.one]
    simp only [pi0Rel, grp_inv_one, grp_mul_one]
  · intro V R
    let RQ : GrpRep Q V :=
      { rho := Quot.lift R.rep.rho (fun g1 g2 ⟨h, hh⟩ => funext fun v => by
          have hg1 : g1 = X.G.mul (X.bd h) g2 := by
            rw [hh, X.G.mul_assoc, X.G.inv_mul, grp_mul_one]
          rw [hg1, R.rep.rho_mul, R.triv_bd])
        rho_add := fun y u v => Quot.inductionOn y fun g => R.rep.rho_add g u v
        rho_one := fun v => R.rep.rho_one v
        rho_mul := fun y1 y2 v => Quot.inductionOn y1 fun g1 => Quot.inductionOn y2 fun g2 =>
          R.rep.rho_mul g1 g2 v }
    refine ⟨RQ, fun _ _ => rfl, fun RQ' hRQ' y v => Quot.inductionOn y fun g => hRQ' g v⟩
  · intro V RQ
    let R : HeartRep X V :=
      { rep :=
          { rho := fun g v => RQ.rho (q g) v
            rho_add := fun g u v => RQ.rho_add (q g) u v
            rho_one := fun v => RQ.rho_one v
            rho_mul := fun g1 g2 v => RQ.rho_mul (q g1) (q g2) v }
        triv_bd := fun h v => by
          have hq : q (X.bd h) = Q.one := (pi0_quot_eq_iff X (X.bd h) X.G.one).mpr
            ⟨h, by rw [grp_inv_one, grp_mul_one]⟩
          show RQ.rho (q (X.bd h)) v = v
          rw [hq, RQ.rho_one] }
    exact ⟨R, fun _ _ => rfl⟩
  · intro V1 V2 R1 R2 RQ1 RQ2 h1 h2 f
    constructor
    · intro hf y v
      exact Quot.inductionOn y fun g => by rw [h1, h2]; exact hf g v
    · intro hf g v
      rw [← h1, ← h2]
      exact hf (q g) v

/-! ### Part 3: 2-Representations, cohomology descent, `π₁`-monodromy, and Heart embedding -/

private lemma part3ab (X : CrossedMod) (T : TwoRep X) :
    (∀ h v0, ∃ v1, T.d.map.toFun v1 = T.V0.add (T.R0.rho (X.bd h) v0) (T.V0.neg v0)) ∧
    (∀ h v1, T.d.map.toFun v1 = T.V0.zero → T.R1.rho (X.bd h) v1 = v1) ∧
    (∀ a v0, X.bd a = X.G.one → T.d.map.toFun (T.s a v0) = T.V0.zero) ∧
    (∀ a v1, X.bd a = X.G.one → T.s a (T.d.map.toFun v1) = T.V1.zero) ∧
    (∀ a1 a2 v0, X.bd a1 = X.G.one → X.bd a2 = X.G.one →
      T.s (X.H.mul a1 a2) v0 = T.V1.add (T.s a1 v0) (T.s a2 v0)) ∧
    (∀ g a v0, X.bd a = X.G.one →
      T.s (X.act g a) (T.R0.rho g v0) = T.R1.rho g (T.s a v0)) := by
  refine ⟨fun h v0 => ⟨T.s h v0, T.d_s h v0⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h v1 hd
    have h1 := T.s_d h v1
    rw [hd, ab_map_zero (T.s h) (T.s_add h)] at h1
    exact ab_eq_of_add_neg_eq_zero T.V1 h1.symm
  · intro a v0 ha
    rw [T.d_s, ha, T.R0.rho_one, T.V0.add_neg]
  · intro a v1 ha
    rw [T.s_d, ha, T.R1.rho_one, T.V1.add_neg]
  · intro a1 a2 v0 _ ha2
    rw [T.s_mul, ha2, T.R0.rho_one]
  · intro g a v0 _
    exact T.s_equiv g a v0

private def unitAbGrp : AbGrp where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl

private lemma part3c (X : CrossedMod) (V : AbGrp) (R : HeartRep X V) :
    ∃ (T : TwoRep X) (e : V.carrier → T.V0.carrier),
      (∀ x y, e x = e y → x = y) ∧
      (∀ y, ∃ x, e x = y) ∧
      (∀ x y, e (V.add x y) = T.V0.add (e x) (e y)) ∧
      (∀ g v, T.R0.rho g (e v) = e (R.rep.rho g v)) ∧
      (∀ v1 : T.V1.carrier, v1 = T.V1.zero) ∧
      (∀ h v0, T.s h v0 = T.V1.zero) := by
  let R1 : GrpRep X.G unitAbGrp :=
    { rho := fun _ _ => ()
      rho_add := fun _ _ _ => rfl
      rho_one := fun _ => rfl
      rho_mul := fun _ _ _ => rfl }
  let d : RepHom R1 R.rep :=
    { map := { toFun := fun _ => V.zero, map_add := fun _ _ => (V.zero_add V.zero).symm }
      comm := fun g _ => (ab_map_zero (R.rep.rho g) (R.rep.rho_add g)).symm }
  let T : TwoRep X :=
    { V0 := V
      V1 := unitAbGrp
      R0 := R.rep
      R1 := R1
      d := d
      s := fun _ _ => ()
      s_add := fun _ _ _ => rfl
      d_s := fun h v0 => by
        show V.zero = V.add (R.rep.rho (X.bd h) v0) (V.neg v0)
        rw [R.triv_bd, V.add_neg]
      s_d := fun _ _ => rfl
      s_mul := fun _ _ _ => rfl
      s_equiv := fun _ _ _ => rfl }
  exact ⟨T, id, fun _ _ h => h, fun y => ⟨y, rfl⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl⟩

/-! ### Part 4: Explicit twisted group stack witness `X = [ℤ/3 → ℤ/2]` -/

private abbrev z2G : Grp where
  carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl

private def z3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
private def z3Neg (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
private def z3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

private abbrev z3G : Grp where
  carrier := Fin 3
  one := ⟨0, by decide⟩
  mul := z3Add
  inv := z3Neg
  mul_assoc a b c := by revert a b c; decide
  one_mul a := by revert a; decide
  inv_mul a := by revert a; decide

private abbrev z3Ab : AbGrp where
  carrier := Fin 3
  zero := ⟨0, by decide⟩
  add := z3Add
  neg := z3Neg
  add_assoc a b c := by revert a b c; decide
  add_comm a b := by revert a b; decide
  zero_add a := by revert a; decide
  add_neg a := by revert a; decide

private abbrev twistedX : CrossedMod where
  G := z2G
  H := z3G
  bd _ := false
  bd_mul _ _ := rfl
  act g h := if g then z3Neg h else h
  act_one _ := rfl
  act_mul_g g1 g2 h := by revert g1 g2 h; decide
  act_mul_h g h1 h2 := by revert g h1 h2; decide
  equivar g _ := by cases g <;> rfl
  peiffer h1 h2 := by revert h1 h2; decide

private abbrev twistedT : TwoRep twistedX where
  V0 := z3Ab
  V1 := z3Ab
  R0 :=
    { rho := fun _ v => v
      rho_add := fun _ _ _ => rfl
      rho_one := fun _ => rfl
      rho_mul := fun _ _ _ => rfl }
  R1 :=
    { rho := fun g v => if g then z3Neg v else v
      rho_add := fun g u v => by revert g u v; decide
      rho_one := fun _ => rfl
      rho_mul := fun g1 g2 v => by revert g1 g2 v; decide }
  d :=
    { map := { toFun := fun _ => ⟨0, by decide⟩, map_add := fun _ _ => rfl }
      comm := fun g _ => by cases g <;> rfl }
  s := fun h v0 => z3Mul h v0
  s_add h u v := by revert h u v; decide
  d_s h v0 := by revert h v0; decide
  s_d h v1 := by revert h v1; decide
  s_mul h1 h2 v0 := by revert h1 h2 v0; decide
  s_equiv g h v0 := by revert g h v0; decide

private lemma part4 :
    ∃ (X : CrossedMod) (T : TwoRep X),
      (∃ g, g ≠ X.G.one ∧ ∀ h, X.bd h ≠ g) ∧
      (∃ a, a ≠ X.H.one ∧ X.bd a = X.G.one) ∧
      (∃ g a, X.bd a = X.G.one ∧ X.act g a ≠ a) ∧
      (∃ a v0, X.bd a = X.G.one ∧ T.s a v0 ≠ T.V1.zero) ∧
      (∃ g v1, T.d.map.toFun v1 = T.V0.zero ∧ T.R1.rho g v1 ≠ v1) :=
  ⟨twistedX, twistedT,
   ⟨true, by decide, fun _ => Bool.noConfusion⟩,
   ⟨⟨1, by decide⟩, by decide, rfl⟩,
   ⟨true, ⟨1, by decide⟩, rfl, by decide⟩,
   ⟨⟨1, by decide⟩, ⟨1, by decide⟩, rfl, by decide⟩,
   ⟨true, ⟨1, by decide⟩, rfl, by decide⟩⟩

end OMA.S_mo_309398.Proof

theorem OMA.solution : type_of% @OMA.S_mo_309398.main :=
  ⟨OMA.S_mo_309398.Proof.part1,
   OMA.S_mo_309398.Proof.part2,
   OMA.S_mo_309398.Proof.part3ab,
   OMA.S_mo_309398.Proof.part3c,
   OMA.S_mo_309398.Proof.part4⟩
