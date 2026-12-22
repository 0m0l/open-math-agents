import Mathlib.Logic.Basic

namespace OMA.S_mo_392285

/-- An abelian group with explicit operations and axioms. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_zero : ∀ a : Carrier, add a zero = a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero
  add_comm : ∀ a b : Carrier, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- An isomorphism of abelian groups. -/
structure AbIso (A B : AbGrp) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ x : A.Carrier, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : B.Carrier, toHom.toFun (invHom.toFun y) = y

/-- A homomorphism is bijective (hence an isomorphism of abelian groups). -/
def IsBijective {A B : AbGrp} (f : AbHom A B) : Prop :=
  (∀ x y : A.Carrier, f.toFun x = f.toFun y → x = y) ∧
  (∀ y : B.Carrier, ∃ x : A.Carrier, f.toFun x = y)

/-- Exactness of a three-term sequence `A --f--> B --g--> C` at `B`. -/
def IsExact {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ x : A.Carrier, g.toFun (f.toFun x) = C.zero) ∧
  (∀ y : B.Carrier, g.toFun y = C.zero → ∃ x : A.Carrier, f.toFun x = y)

/-- A short exact sequence `0 -> A --f--> B --g--> C -> 0`. -/
def IsShortExact {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ x y : A.Carrier, f.toFun x = f.toFun y → x = y) ∧
  IsExact f g ∧
  (∀ z : C.Carrier, ∃ y : B.Carrier, g.toFun y = z)

/-- An abelian group is trivial if every element equals `zero`. -/
def IsTrivialAb (A : AbGrp) : Prop :=
  ∀ x : A.Carrier, x = A.zero

/-- The kernel `ker(f)` of a homomorphism `f : A -> B`, as a subgroup of `A`. -/
def KerAb {A B : AbGrp} (f : AbHom A B) : AbGrp where
  Carrier := { x : A.Carrier // f.toFun x = B.zero }
  zero := ⟨A.zero, f.map_zero⟩
  add x y := ⟨A.add x.val y.val, by rw [f.map_add, x.property, y.property, B.zero_add]⟩
  neg x := ⟨A.neg x.val, by
    have h1 : B.add (f.toFun (A.neg x.val)) (f.toFun x.val) = B.zero := by
      rw [← f.map_add, A.add_left_neg, f.map_zero]
    rw [x.property, B.add_zero] at h1
    exact h1⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (A.zero_add x.val)
  add_zero x := Subtype.ext (A.add_zero x.val)
  add_left_neg x := Subtype.ext (A.add_left_neg x.val)
  add_comm x y := Subtype.ext (A.add_comm x.val y.val)

/-- The cokernel equivalence relation `x ~ y` iff `x - y ∈ im(f)`. -/
def CokerRel {A B : AbGrp} (f : AbHom A B) (x y : B.Carrier) : Prop :=
  ∃ z : A.Carrier, B.add x (B.neg y) = f.toFun z

/-- The cokernel `coker(f) = B / im(f)` of a homomorphism `f : A -> B`. -/
def CokerAb {A B : AbGrp} (f : AbHom A B) : AbGrp where
  Carrier := Quot (CokerRel f)
  zero := Quot.mk (CokerRel f) B.zero
  add :=
    Quot.lift
      (fun x =>
        Quot.lift
          (fun y => Quot.mk (CokerRel f) (B.add x y))
          (fun y₁ y₂ ⟨z, hz⟩ => Quot.sound ⟨z, by
            have hneg : ∀ u v : B.Carrier, B.neg (B.add u v) = B.add (B.neg u) (B.neg v) := by
              intro u v
              have hsum : B.add (B.add (B.neg u) (B.neg v)) (B.add u v) = B.zero := by
                calc B.add (B.add (B.neg u) (B.neg v)) (B.add u v)
                    = B.add (B.add (B.neg u) u) (B.add (B.neg v) v) := by
                        rw [B.add_assoc, ← B.add_assoc (B.neg v), B.add_comm (B.neg v) u,
                            B.add_assoc u, ← B.add_assoc]
                  _ = B.add B.zero B.zero := by rw [B.add_left_neg, B.add_left_neg]
                  _ = B.zero := B.zero_add B.zero
              calc B.neg (B.add u v)
                  = B.add B.zero (B.neg (B.add u v)) := (B.zero_add _).symm
                _ = B.add (B.add (B.add (B.neg u) (B.neg v)) (B.add u v)) (B.neg (B.add u v)) := by
                      rw [hsum]
                _ = B.add (B.add (B.neg u) (B.neg v)) (B.add (B.add u v) (B.neg (B.add u v))) :=
                      B.add_assoc _ _ _
                _ = B.add (B.add (B.neg u) (B.neg v)) B.zero := by
                      rw [B.add_comm (B.add u v), B.add_left_neg]
                _ = B.add (B.neg u) (B.neg v) := B.add_zero _
            calc B.add (B.add x y₁) (B.neg (B.add x y₂))
                = B.add (B.add x y₁) (B.add (B.neg x) (B.neg y₂)) := by rw [hneg]
              _ = B.add (B.add x (B.neg x)) (B.add y₁ (B.neg y₂)) := by
                    rw [B.add_assoc, ← B.add_assoc y₁, B.add_comm y₁ (B.neg x),
                        B.add_assoc (B.neg x), ← B.add_assoc]
              _ = B.add B.zero (B.add y₁ (B.neg y₂)) := by rw [B.add_comm x, B.add_left_neg]
              _ = B.add y₁ (B.neg y₂) := B.zero_add _
              _ = f.toFun z := hz⟩))
      (fun x₁ x₂ ⟨z, hz⟩ => by
        funext q
        induction q using Quot.ind with
        | _ y =>
          apply Quot.sound
          refine ⟨z, ?_⟩
          have hneg : ∀ u v : B.Carrier, B.neg (B.add u v) = B.add (B.neg u) (B.neg v) := by
            intro u v
            have hsum : B.add (B.add (B.neg u) (B.neg v)) (B.add u v) = B.zero := by
              calc B.add (B.add (B.neg u) (B.neg v)) (B.add u v)
                  = B.add (B.add (B.neg u) u) (B.add (B.neg v) v) := by
                      rw [B.add_assoc, ← B.add_assoc (B.neg v), B.add_comm (B.neg v) u,
                          B.add_assoc u, ← B.add_assoc]
                _ = B.add B.zero B.zero := by rw [B.add_left_neg, B.add_left_neg]
                _ = B.zero := B.zero_add B.zero
            calc B.neg (B.add u v)
                = B.add B.zero (B.neg (B.add u v)) := (B.zero_add _).symm
              _ = B.add (B.add (B.add (B.neg u) (B.neg v)) (B.add u v)) (B.neg (B.add u v)) := by
                    rw [hsum]
              _ = B.add (B.add (B.neg u) (B.neg v)) (B.add (B.add u v) (B.neg (B.add u v))) :=
                    B.add_assoc _ _ _
              _ = B.add (B.add (B.neg u) (B.neg v)) B.zero := by
                    rw [B.add_comm (B.add u v), B.add_left_neg]
              _ = B.add (B.neg u) (B.neg v) := B.add_zero _
          calc B.add (B.add x₁ y) (B.neg (B.add x₂ y))
              = B.add (B.add x₁ y) (B.add (B.neg x₂) (B.neg y)) := by rw [hneg]
            _ = B.add (B.add x₁ (B.neg x₂)) (B.add y (B.neg y)) := by
                  rw [B.add_assoc, ← B.add_assoc y, B.add_comm y (B.neg x₂),
                      B.add_assoc (B.neg x₂), ← B.add_assoc]
            _ = B.add (B.add x₁ (B.neg x₂)) B.zero := by rw [B.add_comm y, B.add_left_neg]
            _ = B.add x₁ (B.neg x₂) := B.add_zero _
            _ = f.toFun z := hz)
  neg :=
    Quot.lift
      (fun x => Quot.mk (CokerRel f) (B.neg x))
      (fun x₁ x₂ ⟨z, hz⟩ => Quot.sound ⟨A.neg z, by
        have hnn : ∀ u : B.Carrier, B.neg (B.neg u) = u := by
          intro u
          calc B.neg (B.neg u)
              = B.add (B.neg (B.neg u)) B.zero := (B.add_zero _).symm
            _ = B.add (B.neg (B.neg u)) (B.add (B.neg u) u) := by rw [B.add_left_neg]
            _ = B.add (B.add (B.neg (B.neg u)) (B.neg u)) u := (B.add_assoc _ _ _).symm
            _ = B.add B.zero u := by rw [B.add_left_neg]
            _ = u := B.zero_add u
        have hfneg : f.toFun (A.neg z) = B.neg (f.toFun z) := by
          have h1 : B.add (f.toFun (A.neg z)) (f.toFun z) = B.zero := by
            rw [← f.map_add, A.add_left_neg, f.map_zero]
          calc f.toFun (A.neg z)
              = B.add (f.toFun (A.neg z)) B.zero := (B.add_zero _).symm
            _ = B.add (f.toFun (A.neg z)) (B.add (f.toFun z) (B.neg (f.toFun z))) := by
                  rw [B.add_comm (f.toFun z), B.add_left_neg]
            _ = B.add (B.add (f.toFun (A.neg z)) (f.toFun z)) (B.neg (f.toFun z)) :=
                  (B.add_assoc _ _ _).symm
            _ = B.add B.zero (B.neg (f.toFun z)) := by rw [h1]
            _ = B.neg (f.toFun z) := B.zero_add _
        have hneg_add : ∀ u v : B.Carrier, B.neg (B.add u v) = B.add (B.neg u) (B.neg v) := by
          intro u v
          have hsum : B.add (B.add (B.neg u) (B.neg v)) (B.add u v) = B.zero := by
            calc B.add (B.add (B.neg u) (B.neg v)) (B.add u v)
                = B.add (B.add (B.neg u) u) (B.add (B.neg v) v) := by
                    rw [B.add_assoc, ← B.add_assoc (B.neg v), B.add_comm (B.neg v) u,
                        B.add_assoc u, ← B.add_assoc]
              _ = B.add B.zero B.zero := by rw [B.add_left_neg, B.add_left_neg]
              _ = B.zero := B.zero_add B.zero
          calc B.neg (B.add u v)
              = B.add B.zero (B.neg (B.add u v)) := (B.zero_add _).symm
            _ = B.add (B.add (B.add (B.neg u) (B.neg v)) (B.add u v)) (B.neg (B.add u v)) := by
                  rw [hsum]
            _ = B.add (B.add (B.neg u) (B.neg v)) (B.add (B.add u v) (B.neg (B.add u v))) :=
                  B.add_assoc _ _ _
            _ = B.add (B.add (B.neg u) (B.neg v)) B.zero := by
                  rw [B.add_comm (B.add u v), B.add_left_neg]
            _ = B.add (B.neg u) (B.neg v) := B.add_zero _
        rw [hfneg, ← hz, hneg_add, hnn]⟩)
  add_assoc a b c := by
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        induction c using Quot.ind with
        | _ z => exact congrArg (Quot.mk (CokerRel f)) (B.add_assoc x y z)
  zero_add a := by
    induction a using Quot.ind with
    | _ x => exact congrArg (Quot.mk (CokerRel f)) (B.zero_add x)
  add_zero a := by
    induction a using Quot.ind with
    | _ x => exact congrArg (Quot.mk (CokerRel f)) (B.add_zero x)
  add_left_neg a := by
    induction a using Quot.ind with
    | _ x => exact congrArg (Quot.mk (CokerRel f)) (B.add_left_neg x)
  add_comm a b := by
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y => exact congrArg (Quot.mk (CokerRel f)) (B.add_comm x y)

/-- A tower `... -> obj 2 -> obj 1 -> obj 0` of abelian groups. -/
structure Tower where
  obj : Nat → AbGrp
  trans : ∀ n : Nat, AbHom (obj (n + 1)) (obj n)

/-- A split-surjective tower: each transition map admits a homomorphism section. -/
structure SplitSurjectiveTower (T : Tower) where
  sec : ∀ n : Nat, AbHom (T.obj n) (T.obj (n + 1))
  right_inv : ∀ (n : Nat) (x : (T.obj n).Carrier), (T.trans n).toFun ((sec n).toFun x) = x

/-- The countable Cartesian product `∏_{n : Nat} F n` of abelian groups. -/
def CountableProd (F : Nat → AbGrp) : AbGrp where
  Carrier := (n : Nat) → (F n).Carrier
  zero n := (F n).zero
  add x y n := (F n).add (x n) (y n)
  neg x n := (F n).neg (x n)
  add_assoc x y z := funext fun n => (F n).add_assoc (x n) (y n) (z n)
  zero_add x := funext fun n => (F n).zero_add (x n)
  add_zero x := funext fun n => (F n).add_zero (x n)
  add_left_neg x := funext fun n => (F n).add_left_neg (x n)
  add_comm x y := funext fun n => (F n).add_comm (x n) (y n)

/-- The Milnor shift-difference operator `id - shift : ∏ T_n -> ∏ T_n`,
    given coordinatewise by `(δ x)_n = x_n - trans_n(x_{n+1})`. -/
def milnorDiff (T : Tower) : AbHom (CountableProd T.obj) (CountableProd T.obj) where
  toFun x n := (T.obj n).add (x n) ((T.obj n).neg ((T.trans n).toFun (x (n + 1))))
  map_zero := funext fun n => by
    have hneg0 : (T.obj n).neg (T.obj n).zero = (T.obj n).zero := by
      calc (T.obj n).neg (T.obj n).zero
          = (T.obj n).add ((T.obj n).neg (T.obj n).zero) (T.obj n).zero :=
              ((T.obj n).add_zero _).symm
        _ = (T.obj n).zero := (T.obj n).add_left_neg _
    change (T.obj n).add (T.obj n).zero ((T.obj n).neg ((T.trans n).toFun (T.obj (n + 1)).zero)) =
      (T.obj n).zero
    rw [(T.trans n).map_zero, hneg0, (T.obj n).zero_add]
  map_add x y := funext fun n => by
    let B := T.obj n
    have hneg : ∀ u v : B.Carrier, B.neg (B.add u v) = B.add (B.neg u) (B.neg v) := by
      intro u v
      have hsum : B.add (B.add (B.neg u) (B.neg v)) (B.add u v) = B.zero := by
        calc B.add (B.add (B.neg u) (B.neg v)) (B.add u v)
            = B.add (B.add (B.neg u) u) (B.add (B.neg v) v) := by
                rw [B.add_assoc, ← B.add_assoc (B.neg v), B.add_comm (B.neg v) u,
                    B.add_assoc u, ← B.add_assoc]
          _ = B.add B.zero B.zero := by rw [B.add_left_neg, B.add_left_neg]
          _ = B.zero := B.zero_add B.zero
      calc B.neg (B.add u v)
          = B.add B.zero (B.neg (B.add u v)) := (B.zero_add _).symm
        _ = B.add (B.add (B.add (B.neg u) (B.neg v)) (B.add u v)) (B.neg (B.add u v)) := by
              rw [hsum]
        _ = B.add (B.add (B.neg u) (B.neg v)) (B.add (B.add u v) (B.neg (B.add u v))) :=
              B.add_assoc _ _ _
        _ = B.add (B.add (B.neg u) (B.neg v)) B.zero := by
              rw [B.add_comm (B.add u v), B.add_left_neg]
        _ = B.add (B.neg u) (B.neg v) := B.add_zero _
    change B.add (B.add (x n) (y n)) (B.neg ((T.trans n).toFun ((T.obj (n + 1)).add (x (n + 1)) (y (n + 1))))) =
      B.add (B.add (x n) (B.neg ((T.trans n).toFun (x (n + 1)))))
            (B.add (y n) (B.neg ((T.trans n).toFun (y (n + 1)))))
    rw [(T.trans n).map_add, hneg]
    rw [B.add_assoc, ← B.add_assoc (y n), B.add_comm (y n) (B.neg _),
        B.add_assoc (B.neg _), ← B.add_assoc]

/-- The inverse limit `lim(T) = ker(id - shift)` of a tower `T`. -/
def TowerLim (T : Tower) : AbGrp := KerAb (milnorDiff T)

/-- The first derived inverse limit `lim^1(T) = coker(id - shift)` of a tower `T`. -/
def TowerLim1 (T : Tower) : AbGrp := CokerAb (milnorDiff T)

/-- A five-term exact segment of the long exact sequence in homology
    `P_{n+1} --d1--> P_{n+1} --bdry--> H_n --j--> P_n --d0--> P_n`
    induced by the homotopy-limit fiber sequence `holim(A_•) -> ∏ A_k -> ∏ A_k`. -/
structure FiberLES where
  P1 : AbGrp
  Hn : AbGrp
  P0 : AbGrp
  d1 : AbHom P1 P1
  bdry : AbHom P1 Hn
  j : AbHom Hn P0
  d0 : AbHom P0 P0
  exact_P1 : IsExact d1 bdry
  exact_Hn : IsExact bdry j
  exact_P0 : IsExact j d0

/--
Milnor exact sequence for homology of towers (e.g. `H_* : Hopf^K_{E_∞} -> grHopf_K`):
1. Whenever homology commutes with countable products on a tower `A_•`, the fiber-sequence
   long exact sequence yields a canonical short exact sequence
   `0 -> lim^1(H_{n+1}(A_•)) -> H_n(holim(A_•)) -> lim(H_n(A_•)) -> 0`.
2. When the tower in degree `n + 1` is split-surjective (Mittag-Leffler), `lim^1` vanishes
   and the canonical map `H_n(holim(A_•)) -> lim(H_n(A_•))` is bijective (an isomorphism).
3. There exists an explicit tower with `lim(T) = 0` and `lim^1(T) ≠ 0`
   (the `×2` tower on `ℤ`, realizing `ℤ_2 / ℤ ≠ 0`).
4. For a general comparison homomorphism `κ : P_0 -> ∏ T_k` intertwining `d_0` with
   `id - shift`, there is a canonical induced homomorphism `ker(d_0) -> lim(T)`, and when
   countable products fail to match (modeled by the restricted/direct-sum sub-product
   `⊕_k ℤ ↪ ∏_k ℤ`), `ker(d_0) = 0` while `lim(T) ≠ 0`, showing product preservation is essential.
-/
theorem main :
    (∀ (T1 T0 : Tower) (L : FiberLES)
       (κ1 : AbIso L.P1 (CountableProd T1.obj))
       (κ0 : AbIso L.P0 (CountableProd T0.obj)),
       (∀ x, κ1.toHom.toFun (L.d1.toFun x) = (milnorDiff T1).toFun (κ1.toHom.toFun x)) →
       (∀ x, κ0.toHom.toFun (L.d0.toFun x) = (milnorDiff T0).toFun (κ0.toHom.toFun x)) →
       ∃ (ι : AbHom (TowerLim1 T1) L.Hn) (π : AbHom L.Hn (TowerLim T0)),
         IsShortExact ι π) ∧
    (∀ (T1 T0 : Tower) (L : FiberLES)
       (κ1 : AbIso L.P1 (CountableProd T1.obj))
       (κ0 : AbIso L.P0 (CountableProd T0.obj)),
       (∀ x, κ1.toHom.toFun (L.d1.toFun x) = (milnorDiff T1).toFun (κ1.toHom.toFun x)) →
       (∀ x, κ0.toHom.toFun (L.d0.toFun x) = (milnorDiff T0).toFun (κ0.toHom.toFun x)) →
       SplitSurjectiveTower T1 →
       IsTrivialAb (TowerLim1 T1) ∧
       ∃ π : AbHom L.Hn (TowerLim T0), IsBijective π) ∧
    (∃ T : Tower, IsTrivialAb (TowerLim T) ∧ ¬ IsTrivialAb (TowerLim1 T)) ∧
    ((∀ (T0 : Tower) (P0 : AbGrp) (d0 : AbHom P0 P0) (κ0 : AbHom P0 (CountableProd T0.obj)),
       (∀ x, κ0.toFun (d0.toFun x) = (milnorDiff T0).toFun (κ0.toFun x)) →
       ∃ φ : AbHom (KerAb d0) (TowerLim T0),
         ∀ x : (KerAb d0).Carrier, (φ.toFun x).val = κ0.toFun x.val) ∧
     (∃ (T0 : Tower) (P0 : AbGrp) (d0 : AbHom P0 P0) (κ0 : AbHom P0 (CountableProd T0.obj)),
       (∀ x, κ0.toFun (d0.toFun x) = (milnorDiff T0).toFun (κ0.toFun x)) ∧
       (∀ x y, κ0.toFun x = κ0.toFun y → x = y) ∧
       IsTrivialAb (KerAb d0) ∧ ¬ IsTrivialAb (TowerLim T0))) := by
  sorry

end OMA.S_mo_392285
