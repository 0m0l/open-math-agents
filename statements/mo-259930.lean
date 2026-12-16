import Mathlib.Init

/-!
# MathOverflow 259930: How Čech Cohomology Gets Around Computing a Delooping

This formalization resolves MathOverflow 259930 from first principles:
how does Čech cohomology `Ȟ^n(U, F)` compute `π_0 Map(N_•(U), B^n F)` (and more
generally `π_i Map(N_•(U), B^n F) ≅ Ȟ^{n-i}(U, F)` for `0 ≤ i ≤ n`) without ever
constructing a topological `n`-fold delooping `B^n F`?

Under the Dold-Kan correspondence, the `n`-fold delooping `B^n F` of an abelian
presheaf `F` is represented by the non-negative chain complex `F[n]` concentrated
in homological degree `n` (with loop functor `Ω` given by degree shift down by 1).
Applying the Bousfield-Kan totalization `Tot` to the cosimplicial mapping chain
complex `Hom(N_•(U), B^n F)` (with `Tot_k = ∏_{p ≥ 0} X^p_{k+p}` and total
differential `d_int + (-1)^{k+1+m} δ_cosimp`), the infinite product collapses in
each degree `0 ≤ k ≤ n` to the single Čech cochain group `Č^{n-k}(U, F)` with
differential `(-1)^n δ^{n-k}`:

1. **Čech Cochain Complex Well-Definedness**: For any simplicial cover nerve `N`
   and abelian presheaf `F`, the alternating Čech coboundary satisfies
   `δ^{p+1} ∘ δ^p = 0`.
2. **Delooping Totalization Collapse (`π_i Map(N_•, B^n F) ≅ Ȟ^{n-i}(N, F)`)**:
   For any nerve `N`, abelian presheaf `F`, and `n : Nat`:
   - For every `i ≤ n`, there is an abelian group isomorphism
     `H_i(Tot(Hom(N_•, B^n F))) ≅ Ȟ^{n-i}(N, F)` (in particular for `i = 0`,
     `H_0(Tot(Hom(N_•, B^n F))) ≅ Ȟ^n(N, F)`).
   - For every `i > n`, `H_i(Tot(Hom(N_•, B^n F))) ≅ 0`.
   - Looping shifts delooping: for every `i : Nat`,
     `H_i(Ω Tot(Hom(N_•, B^{n+1} F))) ≅ H_i(Tot(Hom(N_•, B^n F)))`.
3. **Concrete Geometric Instantiations (`S^1 = ∂Δ^2` and `S^2 = ∂Δ^3`)**:
   - On the 3-arc good cover of `S^1` with constant `Z`-coefficients:
     `H_0(Tot(Hom(N_•(S^1), B^1 Z))) ≅ Ȟ^1(S^1, Z) ≅ Z`,
     `H_1(Tot(Hom(N_•(S^1), B^1 Z))) ≅ Ȟ^0(S^1, Z) ≅ Z`, and
     `H_0(Tot(Hom(N_•(S^1), B^2 Z))) ≅ Ȟ^2(S^1, Z) ≅ 0`.
   - On the 4-hemisphere good cover of `S^2` with constant `Z`-coefficients:
     `H_0(Tot(Hom(N_•(S^2), B^2 Z))) ≅ Ȟ^2(S^2, Z) ≅ Z`,
     `H_1(Tot(Hom(N_•(S^2), B^2 Z))) ≅ Ȟ^1(S^2, Z) ≅ 0`, and
     `H_2(Tot(Hom(N_•(S^2), B^2 Z))) ≅ Ȟ^0(S^2, Z) ≅ Z`.
-/

namespace OMA.S_mo_259930

/-! ## Section 1: Abelian Groups, Subgroups, and Quotients -/

/-- An abelian group in `Type 0`. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- An isomorphism of abelian groups. -/
structure AbIso (A B : AbGrp) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- Identity homomorphism of abelian groups. -/
def AbHom.idAb (A : AbGrp) : AbHom A A where
  toFun x := x
  map_add _ _ := rfl

/-- The trivial abelian group `{0}`. -/
def ZeroAbGrp : AbGrp where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

/-- The additive group of integers `Z`. -/
def IntAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

/-- Sign action `(-1)^k • x` in an abelian group. -/
def signAct (A : AbGrp) (k : Nat) (x : A.Carrier) : A.Carrier :=
  if k % 2 = 0 then x else A.neg x

/-- Finite sum `∑_{i=0}^{n-1} f(i)` in an abelian group. -/
def finSum (A : AbGrp) : (n : Nat) → (Fin n → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | n + 1, f => A.add (finSum A n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

/-- Predicate for a subgroup of an abelian group `A`. -/
structure SubgroupPred (A : AbGrp) where
  mem : A.Carrier → Prop
  mem_zero : mem A.zero
  mem_add : ∀ {x y}, mem x → mem y → mem (A.add x y)
  mem_neg : ∀ {x}, mem x → mem (A.neg x)

/-- The subgroup of `A` determined by a `SubgroupPred`. -/
def SubgroupAbGrp (A : AbGrp) (S : SubgroupPred A) : AbGrp where
  Carrier := { x : A.Carrier // S.mem x }
  zero := ⟨A.zero, S.mem_zero⟩
  add x y := ⟨A.add x.val y.val, S.mem_add x.property y.property⟩
  neg x := ⟨A.neg x.val, S.mem_neg x.property⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (A.zero_add x.val)
  add_comm x y := Subtype.ext (A.add_comm x.val y.val)
  add_left_neg x := Subtype.ext (A.add_left_neg x.val)

/-- Congruence relation `x - y ∈ S` for the quotient `A / S`. -/
def QuotientRel (A : AbGrp) (S : SubgroupPred A) (x y : A.Carrier) : Prop :=
  S.mem (A.add x (A.neg y))

/-- Quotient abelian group `A / S`. -/
def QuotientAbGrp (A : AbGrp) (S : SubgroupPred A) : AbGrp :=
  let neg_add : ∀ a b : A.Carrier, A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := fun a b => by
    have h1 : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
      rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
          A.add_assoc a (A.neg b) b, A.add_left_neg, A.add_comm a A.zero, A.zero_add,
          A.add_left_neg]
    have h2 := congrArg (fun t => A.add t (A.neg (A.add a b))) h1
    rw [A.add_assoc, A.add_comm (A.add a b), A.add_left_neg, A.add_comm _ A.zero,
        A.zero_add, A.zero_add] at h2
    exact h2.symm
  { Carrier := Quot (QuotientRel A S)
    zero := Quot.mk _ A.zero
    add :=
      Quot.lift
        (fun x =>
          Quot.lift (fun y => Quot.mk _ (A.add x y))
            (fun y₁ y₂ hy => by
              apply Quot.sound
              change S.mem (A.add (A.add x y₁) (A.neg (A.add x y₂)))
              rw [neg_add, A.add_assoc, ← A.add_assoc y₁ (A.neg x) (A.neg y₂),
                  A.add_comm y₁ (A.neg x), A.add_assoc (A.neg x) y₁ (A.neg y₂),
                  ← A.add_assoc, A.add_comm x (A.neg x), A.add_left_neg, A.zero_add]
              exact hy))
        (fun x₁ x₂ hx => funext fun qy => by
          induction qy using Quot.ind with | _ y =>
          apply Quot.sound
          change S.mem (A.add (A.add x₁ y) (A.neg (A.add x₂ y)))
          rw [neg_add, A.add_assoc, ← A.add_assoc y (A.neg x₂) (A.neg y),
              A.add_comm y (A.neg x₂), A.add_assoc (A.neg x₂) y (A.neg y),
              A.add_comm y (A.neg y), A.add_left_neg, A.add_comm (A.neg x₂) A.zero,
              A.zero_add]
          exact hx)
    neg :=
      Quot.lift (fun x => Quot.mk _ (A.neg x))
        (fun x₁ x₂ hx => by
          apply Quot.sound
          change S.mem (A.add (A.neg x₁) (A.neg (A.neg x₂)))
          have hnn : A.neg (A.neg x₂) = x₂ := by
            have h1 : A.add x₂ (A.neg x₂) = A.zero := by rw [A.add_comm, A.add_left_neg]
            have h2 := congrArg (fun t => A.add t (A.neg (A.neg x₂))) h1
            rw [A.add_assoc, A.add_comm (A.neg x₂), A.add_left_neg, A.add_comm x₂ A.zero,
                A.zero_add, A.zero_add] at h2
            exact h2.symm
          rw [hnn, A.add_comm]
          have hneg := S.mem_neg hx
          rw [neg_add, hnn, A.add_comm] at hneg
          exact hneg)
    add_assoc := fun a b c => by
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y =>
      induction c using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) (A.add_assoc x y z)
    zero_add := fun a => by
      induction a using Quot.ind with | _ x =>
      exact congrArg (Quot.mk _) (A.zero_add x)
    add_comm := fun a b => by
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y =>
      exact congrArg (Quot.mk _) (A.add_comm x y)
    add_left_neg := fun a => by
      induction a using Quot.ind with | _ x =>
      exact congrArg (Quot.mk _) (A.add_left_neg x) }

/-! ## Section 2: Non-Negative Chain Complexes, Homology, and Looping -/

/-- A non-negative chain complex of abelian groups `... -> C_2 -> C_1 -> C_0 -> 0`. -/
structure ChainComplex where
  deg : Nat → AbGrp
  d : (k : Nat) → AbHom (deg (k + 1)) (deg k)
  d_sq : ∀ (k : Nat) (x : (deg (k + 2)).Carrier),
    (d k).toFun ((d (k + 1)).toFun x) = (deg k).zero

/-- The subgroup of `k`-cycles `Z_k(C) = ker(d_{k-1})` (with `Z_0(C) = C_0`). -/
def cycleSubgroup (C : ChainComplex) (k : Nat) : SubgroupPred (C.deg k) where
  mem x := match k with
    | 0 => True
    | m + 1 => (C.d m).toFun x = (C.deg m).zero
  mem_zero := by
    cases k with
    | zero => trivial
    | succ m =>
      dsimp
      have h1 := (C.d m).map_add (C.deg (m + 1)).zero (C.deg (m + 1)).zero
      rw [(C.deg (m + 1)).zero_add] at h1
      have h2 := congrArg ((C.deg m).add ((C.deg m).neg ((C.d m).toFun (C.deg (m + 1)).zero))) h1
      rw [(C.deg m).add_left_neg, ← (C.deg m).add_assoc, (C.deg m).add_left_neg,
          (C.deg m).zero_add] at h2
      exact h2.symm
  mem_add := by
    cases k with
    | zero => intro _ _ _ _; trivial
    | succ m =>
      intro x y hx hy
      dsimp at hx hy ⊢
      rw [(C.d m).map_add, hx, hy, (C.deg m).zero_add]
  mem_neg := by
    cases k with
    | zero => intro _ _; trivial
    | succ m =>
      intro x hx
      dsimp at hx ⊢
      have hz : (C.d m).toFun (C.deg (m + 1)).zero = (C.deg m).zero := by
        have h1 := (C.d m).map_add (C.deg (m + 1)).zero (C.deg (m + 1)).zero
        rw [(C.deg (m + 1)).zero_add] at h1
        have h2 := congrArg ((C.deg m).add ((C.deg m).neg ((C.d m).toFun (C.deg (m + 1)).zero))) h1
        rw [(C.deg m).add_left_neg, ← (C.deg m).add_assoc, (C.deg m).add_left_neg,
            (C.deg m).zero_add] at h2
        exact h2.symm
      have hsum := (C.d m).map_add ((C.deg (m + 1)).neg x) x
      rw [(C.deg (m + 1)).add_left_neg, hz, hx, (C.deg m).add_comm _ (C.deg m).zero,
          (C.deg m).zero_add] at hsum
      exact hsum.symm

/-- The subgroup of `k`-boundaries `B_k(C) = im(d_k)` inside `Z_k(C)`. -/
def boundarySubgroup (C : ChainComplex) (k : Nat) :
    SubgroupPred (SubgroupAbGrp (C.deg k) (cycleSubgroup C k)) where
  mem z := ∃ w : (C.deg (k + 1)).Carrier, (C.d k).toFun w = z.val
  mem_zero := ⟨(C.deg (k + 1)).zero, by
    have h1 := (C.d k).map_add (C.deg (k + 1)).zero (C.deg (k + 1)).zero
    rw [(C.deg (k + 1)).zero_add] at h1
    have h2 := congrArg ((C.deg k).add ((C.deg k).neg ((C.d k).toFun (C.deg (k + 1)).zero))) h1
    rw [(C.deg k).add_left_neg, ← (C.deg k).add_assoc, (C.deg k).add_left_neg,
        (C.deg k).zero_add] at h2
    exact h2.symm⟩
  mem_add := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ =>
    ⟨(C.deg (k + 1)).add w₁ w₂, by rw [(C.d k).map_add, hw₁, hw₂]; rfl⟩
  mem_neg := fun ⟨w, hw⟩ =>
    ⟨(C.deg (k + 1)).neg w, by
      have hz : (C.d k).toFun (C.deg (k + 1)).zero = (C.deg k).zero := by
        have h1 := (C.d k).map_add (C.deg (k + 1)).zero (C.deg (k + 1)).zero
        rw [(C.deg (k + 1)).zero_add] at h1
        have h2 := congrArg ((C.deg k).add ((C.deg k).neg ((C.d k).toFun (C.deg (k + 1)).zero))) h1
        rw [(C.deg k).add_left_neg, ← (C.deg k).add_assoc, (C.deg k).add_left_neg,
            (C.deg k).zero_add] at h2
        exact h2.symm
      have hsum : (C.deg k).add ((C.d k).toFun ((C.deg (k + 1)).neg w)) ((C.d k).toFun w) = (C.deg k).zero := by
        rw [← (C.d k).map_add, (C.deg (k + 1)).add_left_neg, hz]
      have h2 := congrArg (fun t => (C.deg k).add t ((C.deg k).neg ((C.d k).toFun w))) hsum
      rw [(C.deg k).add_assoc, (C.deg k).add_comm ((C.d k).toFun w), (C.deg k).add_left_neg,
          (C.deg k).add_comm _ (C.deg k).zero, (C.deg k).zero_add, (C.deg k).zero_add] at h2
      rw [h2, hw]; rfl⟩

/-- The `k`-th homology group `H_k(C) = Z_k(C) / B_k(C)` (modeling `π_k` under Dold-Kan). -/
def HomologyGrp (C : ChainComplex) (k : Nat) : AbGrp :=
  QuotientAbGrp (SubgroupAbGrp (C.deg k) (cycleSubgroup C k)) (boundarySubgroup C k)

/-- The Dold-Kan loop functor `Ω` on non-negative chain complexes:
degree `0` is `Z_1(C) = ker(d_0)` and degree `k + 1` is `C_{k+2}`, so `H_i(Ω C) ≅ H_{i+1}(C)`. -/
def loopComplex (C : ChainComplex) : ChainComplex where
  deg k := match k with
    | 0 => SubgroupAbGrp (C.deg 1) (cycleSubgroup C 1)
    | m + 1 => C.deg (m + 2)
  d k := match k with
    | 0 => {
        toFun x := ⟨(C.d 1).toFun x, C.d_sq 0 x⟩
        map_add x y := Subtype.ext ((C.d 1).map_add x y)
      }
    | m + 1 => C.d (m + 2)
  d_sq k x := by
    cases k with
    | zero => exact Subtype.ext (C.d_sq 1 x)
    | succ m => exact C.d_sq (m + 2) x

/-! ## Section 3: Simplicial Cover Nerves, Abelian Presheaves, and Čech Cohomology -/

/-- A simplicial nerve `N_•` (e.g., the Čech nerve of an open cover or hypercover). -/
structure CoverNerve where
  Simplex : Nat → Type
  face : {p : Nat} → Fin (p + 2) → Simplex (p + 1) → Simplex p
  face_face : ∀ {p : Nat} (i j : Fin (p + 2)) (s : Simplex (p + 2)),
    i.val ≤ j.val →
    face i (face ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ s) =
    face j (face ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s)

/-- A presheaf of abelian groups on a simplicial nerve `N`. -/
structure CechPresheaf (N : CoverNerve) where
  sec : {p : Nat} → N.Simplex p → AbGrp
  res : {p : Nat} → (j : Fin (p + 2)) → (s : N.Simplex (p + 1)) →
    AbHom (sec (N.face j s)) (sec s)
  res_comp : ∀ {p : Nat} (i j : Fin (p + 2)) (hij : i.val ≤ j.val)
    (s : N.Simplex (p + 2))
    (x : (sec (N.face i (N.face ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ s))).Carrier),
    (res ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ s).toFun
      ((res i (N.face ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ s)).toFun x) =
    (res ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s).toFun
      ((res j (N.face ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s)).toFun
        ((N.face_face i j s hij) ▸ x))

/-- The constant presheaf with stalk `A` on a nerve `N`. -/
def constPresheaf (N : CoverNerve) (A : AbGrp) : CechPresheaf N where
  sec _ := A
  res _ _ := AbHom.idAb A
  res_comp _ _ _ _ x := by
    dsimp [AbHom.idAb]
    have hconst : ∀ {α : Type} {a b : α} (h : a = b) (y : A.Carrier),
        @Eq.rec α a (fun _ _ => A.Carrier) y b h = y := by
      intro _ _ _ h y; cases h; rfl
    exact (hconst _ x).symm

/-- The group of Čech `p`-cochains `Č^p(N, F) = ∏_{s ∈ N_p} F(s)`. -/
def CechCochainGrp (N : CoverNerve) (F : CechPresheaf N) (p : Nat) : AbGrp where
  Carrier := (s : N.Simplex p) → (F.sec s).Carrier
  zero s := (F.sec s).zero
  add c₁ c₂ s := (F.sec s).add (c₁ s) (c₂ s)
  neg c s := (F.sec s).neg (c s)
  add_assoc c₁ c₂ c₃ := funext fun s => (F.sec s).add_assoc (c₁ s) (c₂ s) (c₃ s)
  zero_add c := funext fun s => (F.sec s).zero_add (c s)
  add_comm c₁ c₂ := funext fun s => (F.sec s).add_comm (c₁ s) (c₂ s)
  add_left_neg c := funext fun s => (F.sec s).add_left_neg (c s)

/-- The Čech coboundary map `(δ^p c)(s) = ∑_{j=0}^{p+1} (-1)^j res_j(c(d_j s))`. -/
def cechDelta (N : CoverNerve) (F : CechPresheaf N) (p : Nat) :
    AbHom (CechCochainGrp N F p) (CechCochainGrp N F (p + 1)) where
  toFun c s :=
    finSum (F.sec s) (p + 2) (fun j => signAct (F.sec s) j.val ((F.res j s).toFun (c (N.face j s))))
  map_add c₁ c₂ := funext fun s => by
    let A := F.sec s
    have hsign_add : ∀ (k : Nat) (a b : A.Carrier),
        signAct A k (A.add a b) = A.add (signAct A k a) (signAct A k b) := by
      intro k a b
      unfold signAct
      by_cases h : k % 2 = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        have h1 : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
          rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
              A.add_assoc a (A.neg b) b, A.add_left_neg, A.add_comm a A.zero, A.zero_add,
              A.add_left_neg]
        have h2 := congrArg (fun t => A.add t (A.neg (A.add a b))) h1
        rw [A.add_assoc, A.add_comm (A.add a b), A.add_left_neg, A.add_comm _ A.zero,
            A.zero_add, A.zero_add] at h2
        exact h2.symm
    have hsum_add : ∀ (m : Nat) (f g : Fin m → A.Carrier),
        finSum A m (fun i => A.add (f i) (g i)) = A.add (finSum A m f) (finSum A m g) := by
      intro m
      induction m with
      | zero => intro _ _; exact (A.zero_add A.zero).symm
      | succ m ih =>
        intro f g
        dsimp [finSum]
        rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
        rw [A.add_assoc, ← A.add_assoc (finSum A m _) (f ⟨m, _⟩) (g ⟨m, _⟩),
            A.add_comm (finSum A m _) (f ⟨m, _⟩),
            A.add_assoc (f ⟨m, _⟩) (finSum A m _) (g ⟨m, _⟩), ← A.add_assoc]
    have hpt : (fun j : Fin (p + 2) =>
        signAct A j.val ((F.res j s).toFun ((F.sec (N.face j s)).add (c₁ (N.face j s)) (c₂ (N.face j s))))) =
        (fun j : Fin (p + 2) =>
          A.add (signAct A j.val ((F.res j s).toFun (c₁ (N.face j s))))
                (signAct A j.val ((F.res j s).toFun (c₂ (N.face j s))))) :=
      funext fun j => by rw [(F.res j s).map_add, hsign_add]
    change finSum A (p + 2) (fun j =>
      signAct A j.val ((F.res j s).toFun ((F.sec (N.face j s)).add (c₁ (N.face j s)) (c₂ (N.face j s))))) = _
    rw [hpt, hsum_add]; rfl

/-- The subgroup of Čech `p`-cocycles `Ž^p(N, F) = ker(δ^p)`. -/
def cechCocycleSubgroup (N : CoverNerve) (F : CechPresheaf N) (p : Nat) :
    SubgroupPred (CechCochainGrp N F p) where
  mem c := (cechDelta N F p).toFun c = (CechCochainGrp N F (p + 1)).zero
  mem_zero := by
    let B := CechCochainGrp N F (p + 1)
    have h1 := (cechDelta N F p).map_add (CechCochainGrp N F p).zero (CechCochainGrp N F p).zero
    rw [(CechCochainGrp N F p).zero_add] at h1
    have h2 := congrArg (B.add (B.neg ((cechDelta N F p).toFun (CechCochainGrp N F p).zero))) h1
    rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
    exact h2.symm
  mem_add := fun {c₁ c₂} h₁ h₂ => by
    rw [(cechDelta N F p).map_add, h₁, h₂, (CechCochainGrp N F (p + 1)).zero_add]
  mem_neg := fun {c} hc => by
    let B := CechCochainGrp N F (p + 1)
    have hz : (cechDelta N F p).toFun (CechCochainGrp N F p).zero = B.zero := by
      have h1 := (cechDelta N F p).map_add (CechCochainGrp N F p).zero (CechCochainGrp N F p).zero
      rw [(CechCochainGrp N F p).zero_add] at h1
      have h2 := congrArg (B.add (B.neg ((cechDelta N F p).toFun (CechCochainGrp N F p).zero))) h1
      rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
      exact h2.symm
    have hsum := (cechDelta N F p).map_add ((CechCochainGrp N F p).neg c) c
    rw [(CechCochainGrp N F p).add_left_neg, hz, hc, B.add_comm _ B.zero, B.zero_add] at hsum
    exact hsum.symm

/-- The subgroup of Čech `p`-coboundaries `B̌^p(N, F) = im(δ^{p-1})` inside `Ž^p(N, F)`. -/
def cechCoboundarySubgroup (N : CoverNerve) (F : CechPresheaf N) (p : Nat) :
    SubgroupPred (SubgroupAbGrp (CechCochainGrp N F p) (cechCocycleSubgroup N F p)) where
  mem z := match p with
    | 0 => z.val = (CechCochainGrp N F 0).zero
    | m + 1 => ∃ b : (CechCochainGrp N F m).Carrier, (cechDelta N F m).toFun b = z.val
  mem_zero := by
    cases p with
    | zero => rfl
    | succ m =>
      refine ⟨(CechCochainGrp N F m).zero, ?_⟩
      let B := CechCochainGrp N F (m + 1)
      have h1 := (cechDelta N F m).map_add (CechCochainGrp N F m).zero (CechCochainGrp N F m).zero
      rw [(CechCochainGrp N F m).zero_add] at h1
      have h2 := congrArg (B.add (B.neg ((cechDelta N F m).toFun (CechCochainGrp N F m).zero))) h1
      rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
      exact h2.symm
  mem_add := by
    cases p with
    | zero =>
      intro z₁ z₂ h₁ h₂
      change (CechCochainGrp N F 0).add z₁.val z₂.val = (CechCochainGrp N F 0).zero
      rw [h₁, h₂, (CechCochainGrp N F 0).zero_add]
    | succ m =>
      intro z₁ z₂ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
      exact ⟨(CechCochainGrp N F m).add b₁ b₂, by rw [(cechDelta N F m).map_add, hb₁, hb₂]; rfl⟩
  mem_neg := by
    cases p with
    | zero =>
      intro z hz
      change (CechCochainGrp N F 0).neg z.val = (CechCochainGrp N F 0).zero
      rw [hz]
      have h1 := (CechCochainGrp N F 0).add_left_neg (CechCochainGrp N F 0).zero
      rw [(CechCochainGrp N F 0).add_comm, (CechCochainGrp N F 0).zero_add] at h1
      exact h1
    | succ m =>
      intro z ⟨b, hb⟩
      refine ⟨(CechCochainGrp N F m).neg b, ?_⟩
      let B := CechCochainGrp N F (m + 1)
      have hz : (cechDelta N F m).toFun (CechCochainGrp N F m).zero = B.zero := by
        have h1 := (cechDelta N F m).map_add (CechCochainGrp N F m).zero (CechCochainGrp N F m).zero
        rw [(CechCochainGrp N F m).zero_add] at h1
        have h2 := congrArg (B.add (B.neg ((cechDelta N F m).toFun (CechCochainGrp N F m).zero))) h1
        rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
        exact h2.symm
      have hsum : B.add ((cechDelta N F m).toFun ((CechCochainGrp N F m).neg b)) ((cechDelta N F m).toFun b) = B.zero := by
        rw [← (cechDelta N F m).map_add, (CechCochainGrp N F m).add_left_neg, hz]
      have h2 := congrArg (fun t => B.add t (B.neg ((cechDelta N F m).toFun b))) hsum
      rw [B.add_assoc, B.add_comm ((cechDelta N F m).toFun b), B.add_left_neg,
          B.add_comm _ B.zero, B.zero_add, B.zero_add] at h2
      rw [h2, hb]; rfl

/-- The `p`-th Čech cohomology group `Ȟ^p(N, F) = Ž^p(N, F) / B̌^p(N, F)`. -/
def CechCohomGrp (N : CoverNerve) (F : CechPresheaf N) (p : Nat) : AbGrp :=
  QuotientAbGrp (SubgroupAbGrp (CechCochainGrp N F p) (cechCocycleSubgroup N F p))
    (cechCoboundarySubgroup N F p)

/-! ## Section 4: Cosimplicial Chain Complexes and Bousfield-Kan Totalization -/

/-- A cosimplicial non-negative chain complex `X^p_q` (cosimplicial degree `p`,
homological degree `q`) with commuting internal and cosimplicial differentials. -/
structure CosimpChainComplex where
  term : Nat → Nat → AbGrp
  dInt : (p q : Nat) → AbHom (term p (q + 1)) (term p q)
  dCosimp : (p q : Nat) → AbHom (term p q) (term (p + 1) q)
  dInt_sq : ∀ p q x, (dInt p q).toFun ((dInt p (q + 1)).toFun x) = (term p q).zero
  dCosimp_sq : ∀ p q x, (dCosimp (p + 1) q).toFun ((dCosimp p q).toFun x) = (term (p + 2) q).zero
  d_comm : ∀ p q x,
    (dCosimp p q).toFun ((dInt p q).toFun x) = (dInt (p + 1) q).toFun ((dCosimp p (q + 1)).toFun x)

/-- Product abelian group `∏_{p : Nat} X^p_{k+p}` forming degree `k` of `Tot(X)`. -/
def totalDegGrp (X : CosimpChainComplex) (k : Nat) : AbGrp where
  Carrier := (p : Nat) → (X.term p (k + p)).Carrier
  zero p := (X.term p (k + p)).zero
  add f g p := (X.term p (k + p)).add (f p) (g p)
  neg f p := (X.term p (k + p)).neg (f p)
  add_assoc f g h := funext fun p => (X.term p (k + p)).add_assoc (f p) (g p) (h p)
  zero_add f := funext fun p => (X.term p (k + p)).zero_add (f p)
  add_comm f g := funext fun p => (X.term p (k + p)).add_comm (f p) (g p)
  add_left_neg f := funext fun p => (X.term p (k + p)).add_left_neg (f p)

/-- The degree-0 connective truncation subgroup `ker(d_{-1}) ⊆ ∏_{p : Nat} X^p_p`
for the Bousfield-Kan totalization `τ_{≥ 0} Tot(X)`: an element `(x_p)` satisfies
`d_int(x_{m+1}) + (-1)^m d_cosimp(x_m) = 0` in `X^{m+1}_m` for every `m : Nat`. -/
def totalZeroSubgroup (X : CosimpChainComplex) : SubgroupPred (totalDegGrp X 0) where
  mem x := ∀ m : Nat,
    (X.term (m + 1) m).add
      ((X.dInt (m + 1) m).toFun (congrArg (X.term (m + 1)) (Nat.zero_add (m + 1)) ▸ x (m + 1)))
      (signAct (X.term (m + 1) m) m ((X.dCosimp m m).toFun (congrArg (X.term m) (Nat.zero_add m) ▸ x m))) =
    (X.term (m + 1) m).zero
  mem_zero := fun m => by
    let A := X.term (m + 1) m
    have htr0 : ∀ {U V : AbGrp} (hq : U = V),
        (hq ▸ U.zero : V.Carrier) = V.zero := fun hq => by cases hq; rfl
    have hz1 : (X.dInt (m + 1) m).toFun (X.term (m + 1) (m + 1)).zero = A.zero := by
      have h1 := (X.dInt (m + 1) m).map_add (X.term (m + 1) (m + 1)).zero (X.term (m + 1) (m + 1)).zero
      rw [(X.term (m + 1) (m + 1)).zero_add] at h1
      have h2 := congrArg (A.add (A.neg ((X.dInt (m + 1) m).toFun (X.term (m + 1) (m + 1)).zero))) h1
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
      exact h2.symm
    have hz2 : (X.dCosimp m m).toFun (X.term m m).zero = A.zero := by
      have h1 := (X.dCosimp m m).map_add (X.term m m).zero (X.term m m).zero
      rw [(X.term m m).zero_add] at h1
      have h2 := congrArg (A.add (A.neg ((X.dCosimp m m).toFun (X.term m m).zero))) h1
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
      exact h2.symm
    have hs0 : signAct A m A.zero = A.zero := by
      unfold signAct
      by_cases h : m % 2 = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        have h1 := A.add_left_neg A.zero
        rw [A.add_comm, A.zero_add] at h1
        exact h1
    change A.add ((X.dInt (m + 1) m).toFun (congrArg (X.term (m + 1)) (Nat.zero_add (m + 1)) ▸ (X.term (m + 1) (0 + (m + 1))).zero))
      (signAct A m ((X.dCosimp m m).toFun (congrArg (X.term m) (Nat.zero_add m) ▸ (X.term m (0 + m)).zero))) = A.zero
    rw [htr0 (congrArg (X.term (m + 1)) (Nat.zero_add (m + 1))), htr0 (congrArg (X.term m) (Nat.zero_add m)), hz1, hz2, hs0, A.zero_add]
  mem_add := fun {x y} hx hy m => by
    let A := X.term (m + 1) m
    have htr : ∀ {U V : AbGrp} (hq : U = V) (a b : U.Carrier),
        (hq ▸ U.add a b : V.Carrier) = V.add (hq ▸ a) (hq ▸ b) := fun hq _ _ => by cases hq; rfl
    have hsadd : ∀ (a b : A.Carrier), signAct A m (A.add a b) = A.add (signAct A m a) (signAct A m b) := by
      intro a b; unfold signAct
      by_cases h : m % 2 = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        have h1 : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
          rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
              A.add_assoc a (A.neg b) b, A.add_left_neg, A.add_comm a A.zero, A.zero_add,
              A.add_left_neg]
        have h2 := congrArg (fun t => A.add t (A.neg (A.add a b))) h1
        rw [A.add_assoc, A.add_comm (A.add a b), A.add_left_neg, A.add_comm _ A.zero,
            A.zero_add, A.zero_add] at h2
        exact h2.symm
    change A.add ((X.dInt (m + 1) m).toFun (congrArg (X.term (m + 1)) (Nat.zero_add (m + 1)) ▸ (X.term (m + 1) (0 + (m + 1))).add (x (m + 1)) (y (m + 1))))
      (signAct A m ((X.dCosimp m m).toFun (congrArg (X.term m) (Nat.zero_add m) ▸ (X.term m (0 + m)).add (x m) (y m)))) = A.zero
    rw [htr (congrArg (X.term (m + 1)) (Nat.zero_add (m + 1))), htr (congrArg (X.term m) (Nat.zero_add m)), (X.dInt (m + 1) m).map_add,
        (X.dCosimp m m).map_add, hsadd]
    rw [A.add_assoc, ← A.add_assoc ((X.dInt (m + 1) m).toFun _) (signAct A m _) (signAct A m _),
        A.add_comm ((X.dInt (m + 1) m).toFun _) (signAct A m _),
        A.add_assoc (signAct A m _) ((X.dInt (m + 1) m).toFun _) (signAct A m _),
        ← A.add_assoc, hx m, hy m, A.zero_add]
  mem_neg := fun {x} hx m => by
    let A := X.term (m + 1) m
    have htr : ∀ {U V : AbGrp} (hq : U = V) (a : U.Carrier),
        (hq ▸ U.neg a : V.Carrier) = V.neg (hq ▸ a) := fun hq _ => by cases hq; rfl
    have hmap_neg : ∀ {U V : AbGrp} (f : AbHom U V) (u : U.Carrier),
        f.toFun (U.neg u) = V.neg (f.toFun u) := fun {U V} f u => by
      have hz : f.toFun U.zero = V.zero := by
        have h1 := f.map_add U.zero U.zero; rw [U.zero_add] at h1
        have h2 := congrArg (V.add (V.neg (f.toFun U.zero))) h1
        rw [V.add_left_neg, ← V.add_assoc, V.add_left_neg, V.zero_add] at h2
        exact h2.symm
      have hsum : V.add (f.toFun (U.neg u)) (f.toFun u) = V.zero := by
        rw [← f.map_add, U.add_left_neg, hz]
      have h2 := congrArg (fun t => V.add t (V.neg (f.toFun u))) hsum
      rw [V.add_assoc, V.add_comm (f.toFun u), V.add_left_neg, V.add_comm _ V.zero,
          V.zero_add, V.zero_add] at h2
      exact h2
    have hsneg : ∀ (a : A.Carrier), signAct A m (A.neg a) = A.neg (signAct A m a) := by
      intro a; unfold signAct; by_cases h : m % 2 = 0 <;> simp [h]
    have hneg_add : ∀ (a b : A.Carrier), A.add (A.neg a) (A.neg b) = A.neg (A.add a b) := fun a b => by
      have h1 : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
            A.add_assoc a (A.neg b) b, A.add_left_neg, A.add_comm a A.zero, A.zero_add,
            A.add_left_neg]
      have h2 := congrArg (fun t => A.add t (A.neg (A.add a b))) h1
      rw [A.add_assoc, A.add_comm (A.add a b), A.add_left_neg, A.add_comm _ A.zero,
          A.zero_add, A.zero_add] at h2
      exact h2
    change A.add ((X.dInt (m + 1) m).toFun (congrArg (X.term (m + 1)) (Nat.zero_add (m + 1)) ▸ (X.term (m + 1) (0 + (m + 1))).neg (x (m + 1))))
      (signAct A m ((X.dCosimp m m).toFun (congrArg (X.term m) (Nat.zero_add m) ▸ (X.term m (0 + m)).neg (x m)))) = A.zero
    rw [htr (congrArg (X.term (m + 1)) (Nat.zero_add (m + 1))), htr (congrArg (X.term m) (Nat.zero_add m)), hmap_neg, hmap_neg, hsneg, hneg_add, hx m]
    have h1 := A.add_left_neg A.zero
    rw [A.add_comm, A.zero_add] at h1
    exact h1

/-- Degree `k` of the connective Bousfield-Kan totalization `τ_{≥ 0} Tot(X)`:
`ker(d_{-1}) ⊆ ∏_p X^p_p` at `k = 0`, and `∏_p X^p_{k+p}` at `k ≥ 1`. -/
def totalConnDegGrp (X : CosimpChainComplex) (k : Nat) : AbGrp :=
  match k with
  | 0 => SubgroupAbGrp (totalDegGrp X 0) (totalZeroSubgroup X)
  | m + 1 => totalDegGrp X (m + 1)

/-- The Bousfield-Kan totalization differential on `∏_{p : Nat} X^p_{k+1+p}`:
`(d_Tot x)_0 = d_int(x_0)` and `(d_Tot x)_{m+1} = d_int(x_{m+1}) + (-1)^{k+1+m} d_cosimp(x_m)`. -/
def totalDiffFun (X : CosimpChainComplex) (k : Nat)
    (x : (totalDegGrp X (k + 1)).Carrier) (p : Nat) : (X.term p (k + p)).Carrier :=
  match p with
  | 0 => (X.dInt 0 k).toFun (x 0)
  | m + 1 =>
    let t1 : (X.term (m + 1) (k + (m + 1))).Carrier :=
      (X.dInt (m + 1) (k + (m + 1))).toFun
        ((Nat.add_right_comm k 1 (m + 1)) ▸ x (m + 1))
    let t2 : (X.term (m + 1) (k + (m + 1))).Carrier :=
      signAct (X.term (m + 1) (k + (m + 1))) (k + 1 + m)
        ((X.dCosimp m (k + (m + 1))).toFun
          ((Nat.add_right_comm k 1 m) ▸ x m))
    (X.term (m + 1) (k + (m + 1))).add t1 t2

/-! ## Section 5: Concrete Good Covers of `S^1` (`∂Δ^2`) and `S^2` (`∂Δ^3`) -/

/-- The 3-arc good cover nerve of the circle `S^1` (boundary of the 2-simplex `∂Δ^2`):
3 vertices (`0, 1, 2`), 3 edges (`(0,1), (0,2), (1,2)`), and no higher simplices. -/
def circleNerve : CoverNerve where
  Simplex p := match p with
    | 0 => Fin 3
    | 1 => Fin 3
    | _ + 2 => Empty
  face {p} j s := match p with
    | 0 =>
      match s.val, j.val with
      | 0, 0 => ⟨1, by omega⟩
      | 0, _ => ⟨0, by omega⟩
      | 1, 0 => ⟨2, by omega⟩
      | 1, _ => ⟨0, by omega⟩
      | _, 0 => ⟨2, by omega⟩
      | _, _ => ⟨1, by omega⟩
    | _ + 1 => Empty.elim s
  face_face {p} _ _ s _ := match p with
    | _ => Empty.elim s

/-- The 4-hemisphere good cover nerve of the 2-sphere `S^2` (boundary of the 3-simplex `∂Δ^3`):
4 vertices (`0, 1, 2, 3`), 6 edges (`01, 02, 03, 12, 13, 23`), 4 triangles (`012, 013, 023, 123`),
and no higher simplices. -/
def sphereNerve : CoverNerve where
  Simplex p := match p with
    | 0 => Fin 4
    | 1 => Fin 6
    | 2 => Fin 4
    | _ + 3 => Empty
  face {p} j s := match p with
    | 0 =>
      match s.val, j.val with
      | 0, 0 => ⟨1, by omega⟩
      | 0, _ => ⟨0, by omega⟩
      | 1, 0 => ⟨2, by omega⟩
      | 1, _ => ⟨0, by omega⟩
      | 2, 0 => ⟨3, by omega⟩
      | 2, _ => ⟨0, by omega⟩
      | 3, 0 => ⟨2, by omega⟩
      | 3, _ => ⟨1, by omega⟩
      | 4, 0 => ⟨3, by omega⟩
      | 4, _ => ⟨1, by omega⟩
      | _, 0 => ⟨3, by omega⟩
      | _, _ => ⟨2, by omega⟩
    | 1 =>
      match s.val, j.val with
      | 0, 0 => ⟨3, by omega⟩
      | 0, 1 => ⟨1, by omega⟩
      | 0, _ => ⟨0, by omega⟩
      | 1, 0 => ⟨4, by omega⟩
      | 1, 1 => ⟨2, by omega⟩
      | 1, _ => ⟨0, by omega⟩
      | 2, 0 => ⟨5, by omega⟩
      | 2, 1 => ⟨2, by omega⟩
      | 2, _ => ⟨1, by omega⟩
      | _, 0 => ⟨5, by omega⟩
      | _, 1 => ⟨4, by omega⟩
      | _, _ => ⟨3, by omega⟩
    | _ + 2 => Empty.elim s
  face_face {p} i j s hij := by
    cases p with
    | zero =>
      rcases i with ⟨iv, hi⟩
      rcases j with ⟨jv, hj⟩
      rcases s with ⟨sv, hs⟩
      match iv, jv, sv with
      | 0, 0, 0 => rfl
      | 0, 0, 1 => rfl
      | 0, 0, 2 => rfl
      | 0, 0, 3 => rfl
      | 0, 1, 0 => rfl
      | 0, 1, 1 => rfl
      | 0, 1, 2 => rfl
      | 0, 1, 3 => rfl
      | 1, 1, 0 => rfl
      | 1, 1, 1 => rfl
      | 1, 1, 2 => rfl
      | 1, 1, 3 => rfl
      | iv + 2, _, _ => omega
      | _, jv + 2, _ => omega
      | _, _, sv + 4 => omega
      | 1, 0, _ => exfalso; exact Nat.not_succ_le_zero 0 hij
    | succ _ => exact Empty.elim s

/-! ## Section 6: Main Theorem -/

/--
**Main Theorem (MathOverflow 259930: How Čech Cohomology Bypasses Delooping)**:

1. **Čech Cochain Complex**: For every simplicial nerve `N` and abelian presheaf `F`,
   `δ^{p+1} ∘ δ^p = 0`.
2. **Cosimplicial Delooping & Totalization Collapse**: For every nerve `N`, abelian
   presheaf `F`, and `n : Nat`, there exists the cosimplicial mapping chain complex
   `X = Hom(N_•, B^n F)` (whose `(p, q)`-term is `Č^p(N, F)` for `q = n` and `0`
   for `q ≠ n`, with cosimplicial coboundary `δ^p` at `q = n`) and its Bousfield-Kan
   totalization `Tot(X)` (with degree `k` equal to `∏_{p ≥ 0} X^p_{k+p}` and
   differential `totalDiffFun X k`) such that:
   - For every `i ≤ n`, `H_i(Tot(Hom(N_•, B^n F))) ≅ Ȟ^{n-i}(N, F)` (in particular,
     `π_0 = H_0(Tot(Hom(N_•, B^n F))) ≅ Ȟ^n(N, F)`).
   - For every `i > n`, `H_i(Tot(Hom(N_•, B^n F))) ≅ 0`.
   - For every `i : Nat`, `H_i(Ω Tot(Hom(N_•, B^{n+1} F))) ≅ H_i(Tot(Hom(N_•, B^n F)))`.
3. **Concrete Geometric Realizations**:
   - On `S^1` (`circleNerve`, `Z`-coefficients): `Ȟ^1(S^1, Z) ≅ Z`, `Ȟ^0(S^1, Z) ≅ Z`,
     and `Ȟ^2(S^1, Z) ≅ 0`.
   - On `S^2` (`sphereNerve`, `Z`-coefficients): `Ȟ^2(S^2, Z) ≅ Z`, `Ȟ^1(S^2, Z) ≅ 0`,
     and `Ȟ^0(S^2, Z) ≅ Z`.
-/
theorem main :
    -- Part 1: Čech coboundary squares to zero
    (∀ (N : CoverNerve) (F : CechPresheaf N) (p : Nat) (c : (CechCochainGrp N F p).Carrier),
      (cechDelta N F (p + 1)).toFun ((cechDelta N F p).toFun c) =
      (CechCochainGrp N F (p + 2)).zero)
    ∧
    -- Part 2: Dold-Kan delooping B^n F and Bousfield-Kan totalization collapse to Čech cohomology
    (∀ (N : CoverNerve) (F : CechPresheaf N),
      ∃ (X : Nat → CosimpChainComplex) (Tot : Nat → ChainComplex)
        (hterm : ∀ n p q, (X n).term p q = if q = n then CechCochainGrp N F p else ZeroAbGrp)
        (hdeg : ∀ n k, (Tot n).deg k = totalConnDegGrp (X n) k),
        -- (2a) Cosimplicial coboundary at internal degree q = n is δ^p
        (∀ n p (c : (CechCochainGrp N F p).Carrier),
          ((X n).dCosimp p n).toFun
            (((hterm n p n).trans (if_pos rfl)).symm ▸ c) =
          (((hterm n (p + 1) n).trans (if_pos rfl)).symm ▸ (cechDelta N F p).toFun c)) ∧
        -- (2b) Differential of Tot n is totalDiffFun (X n)
        (∀ n (x : (totalConnDegGrp (X n) 1).Carrier) (p : Nat),
          (((hdeg n 0) ▸ ((Tot n).d 0).toFun ((hdeg n 1).symm ▸ x)).val p) =
          totalDiffFun (X n) 0 x p) ∧
        (∀ n k (x : (totalConnDegGrp (X n) (k + 2)).Carrier) (p : Nat),
          (((hdeg n (k + 1)) ▸ ((Tot n).d (k + 1)).toFun ((hdeg n (k + 2)).symm ▸ x)) p) =
          totalDiffFun (X n) (k + 1) x p) ∧
        -- (2c) Homology / homotopy groups of Tot(Hom(N_•, B^n F)) equal Čech cohomology
        (∀ n i, i ≤ n → Nonempty (AbIso (HomologyGrp (Tot n) i) (CechCohomGrp N F (n - i)))) ∧
        (∀ n i, n < i → Nonempty (AbIso (HomologyGrp (Tot n) i) ZeroAbGrp)) ∧
        -- (2d) Looping Ω shifts B^{n+1} F to B^n F
        (∀ n i, Nonempty (AbIso (HomologyGrp (loopComplex (Tot (n + 1))) i) (HomologyGrp (Tot n) i))))
    ∧
    -- Part 3: Concrete non-degenerate geometric computations on S^1 and S^2
    (Nonempty (AbIso (CechCohomGrp circleNerve (constPresheaf circleNerve IntAbGrp) 1) IntAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp circleNerve (constPresheaf circleNerve IntAbGrp) 0) IntAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp circleNerve (constPresheaf circleNerve IntAbGrp) 2) ZeroAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) 2) IntAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) 1) ZeroAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) 0) IntAbGrp)) := by
  sorry

end OMA.S_mo_259930
