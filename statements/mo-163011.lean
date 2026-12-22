import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 163011: Homology of the Fixed Points of the Singular Complex of a G-Space

Original question: https://mathoverflow.net/questions/163011

Given a finite group `G` acting on a space `X` (modeled algebraically via its
singular/semi-simplicial `G`-set `S` and `G`-chain complex `C`), we compare:
  * `H_*(S^G)` — homology of the fixed-point subspace/subcomplex,
  * `H'_*(C) = H_*(C^G)` — homology of the `G`-fixed subcomplex of chains,
  * `H_*(C)^G` — `G`-fixed points in homology, and
  * `H_*(S/G)` — homology of the orbit quotient.

`main` establishes:
1. For every finite group `G`, `G`-chain complex `C`, and degree `n`, the canonical
   inclusion map `j_* : H_n(C^G) -> H_n(C)^G` and norm/transfer map
   `tau_* : H_n(C)^G -> H_n(C^G)` satisfy `tau_* (j_* y) = |G| * y` and
   `j_* (tau_* z) = |G| * z`. Hence `ker(j_*)` and `coker(j_*)` are `|G|`-torsion,
   and whenever multiplication by `|G|` is bijective on `C`, `j_*` is a bijection.
2. For every semi-simplicial `G`-set `S` with free `G`-action, the norm map induces
   an additive equivalence `H_n(C(S)^G) ~= H_n(S/G)` in every degree `n`.
3. Over `Z` with `G = Z/2`, concrete non-degenerate finite semi-simplicial `G`-sets
   witness all integral failure modes:
   (a) `iota_* : H_0(S^G) -> H_0(C(S)^G)` need not be surjective (free 2-point action);
   (b) `j_* : H_0(C(S)^G) -> H_0(S)^G` need not be surjective (antipodal action on `S^1`);
   (c) `j_* : H_0(C(S)^G) -> H_0(S)^G` need not be injective (non-zero 2-torsion kernel)
       and `iota_* : H_0(S^G) -> H_0(C(S)^G)` need not be injective (reflection on `S^1`).
-/

namespace OMA.S_mo_163011

/-- A finite group on `Fin order` with `order > 0`. -/
structure FiniteGroup where
  order : Nat
  order_pos : 0 < order
  mul : Fin order → Fin order → Fin order
  one : Fin order
  inv : Fin order → Fin order
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one

/-- An abelian group. -/
structure AbGroup where
  Carrier : Type
  add : Carrier → Carrier → Carrier
  zero : Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero

/-- Homomorphism of abelian groups. -/
structure AbHom (G H : AbGroup) where
  toFun : G.Carrier → H.Carrier
  map_add : ∀ a b, toFun (G.add a b) = H.add (toFun a) (toFun b)

/-- Natural-number scalar multiplication in an abelian group. -/
def nsmul (G : AbGroup) : Nat → G.Carrier → G.Carrier
  | 0, _ => G.zero
  | n + 1, x => G.add (nsmul G n x) x

/-- Sign action `(-1)^k • x` in an abelian group. -/
def signAct (G : AbGroup) (k : Nat) (x : G.Carrier) : G.Carrier :=
  if k % 2 = 0 then x else G.neg x

/-- Finite sum `∑_{i : Fin n} f i` in an abelian group. -/
def finSum (G : AbGroup) : ∀ n, (Fin n → G.Carrier) → G.Carrier
  | 0, _ => G.zero
  | n + 1, f => G.add (finSum G n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

private def ab_add_zero (G : AbGroup) (a : G.Carrier) : G.add a G.zero = a :=
  Eq.trans (G.add_comm a G.zero) (G.zero_add a)

private def ab_add_neg_cancel (G : AbGroup) (a : G.Carrier) : G.add a (G.neg a) = G.zero :=
  Eq.trans (G.add_comm a (G.neg a)) (G.neg_add_cancel a)

private def ab_left_cancel (G : AbGroup) {a b c : G.Carrier} (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add_cancel, G.zero_add, G.zero_add] at h1
  exact h1

private def abHom_map_zero {G H : AbGroup} (f : AbHom G H) : f.toFun G.zero = H.zero := by
  have h := f.map_add G.zero G.zero
  rw [G.zero_add] at h
  have h2 : H.add (f.toFun G.zero) H.zero = H.add (f.toFun G.zero) (f.toFun G.zero) :=
    Eq.trans (ab_add_zero H _) h
  exact (ab_left_cancel H h2).symm

private def abHom_map_neg {G H : AbGroup} (f : AbHom G H) (x : G.Carrier) :
    f.toFun (G.neg x) = H.neg (f.toFun x) := by
  have h : H.add (f.toFun x) (f.toFun (G.neg x)) = H.add (f.toFun x) (H.neg (f.toFun x)) := by
    rw [← f.map_add, ab_add_neg_cancel, abHom_map_zero, ab_add_neg_cancel]
  exact ab_left_cancel H h

private def finSum_add (G : AbGroup) : ∀ n (f g : Fin n → G.Carrier),
    finSum G n (fun i => G.add (f i) (g i)) = G.add (finSum G n f) (finSum G n g)
  | 0, _, _ => (G.zero_add G.zero).symm
  | n + 1, f, g => by
      dsimp only [finSum]
      rw [finSum_add G n]
      rw [G.add_assoc, ← G.add_assoc (finSum G n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)), G.add_comm (finSum G n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)), G.add_assoc, ← G.add_assoc]

private def finSum_hom {G H : AbGroup} (φ : AbHom G H) : ∀ n (f : Fin n → G.Carrier),
    φ.toFun (finSum G n f) = finSum H n (fun i => φ.toFun (f i))
  | 0, _ => abHom_map_zero φ
  | n + 1, f => by
      dsimp only [finSum]
      rw [φ.map_add, finSum_hom φ n]

private def finSum_zero (G : AbGroup) : ∀ n (f : Fin n → G.Carrier),
    (∀ i, f i = G.zero) → finSum G n f = G.zero
  | 0, _, _ => rfl
  | n + 1, f, h => by
      dsimp only [finSum]
      rw [finSum_zero G n _ (fun i => h _), h _, G.zero_add]

private def finSum_congr (G : AbGroup) {n : Nat} {f g : Fin n → G.Carrier} (h : ∀ i, f i = g i) :
    finSum G n f = finSum G n g :=
  congrArg (finSum G n) (funext h)

/-- Non-negatively graded chain complex of abelian groups. -/
structure ChainComplex where
  obj : Nat → AbGroup
  d : ∀ n, AbHom (obj (n + 1)) (obj n)
  d_d : ∀ n x, (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero

/-- Cycle predicate in degree `n`. -/
def IsCycle (C : ChainComplex) : ∀ n, (C.obj n).Carrier → Prop
  | 0, _ => True
  | n + 1, x => (C.d n).toFun x = (C.obj n).zero

/-- Boundary predicate in degree `n`. -/
def IsBoundary (C : ChainComplex) (n : Nat) (x : (C.obj n).Carrier) : Prop :=
  ∃ y : (C.obj (n + 1)).Carrier, (C.d n).toFun y = x

/-- Subgroup of `n`-cycles. -/
def Cycle (C : ChainComplex) (n : Nat) : Type :=
  { x : (C.obj n).Carrier // IsCycle C n x }

/-- Homology equivalence relation on `n`-cycles (`x - y ∈ im d_n`). -/
def homologySetoid (C : ChainComplex) (n : Nat) : Setoid (Cycle C n) where
  r x y := IsBoundary C n ((C.obj n).add x.1 ((C.obj n).neg y.1))
  iseqv := {
    refl := fun x => ⟨(C.obj (n + 1)).zero, by rw [abHom_map_zero, ab_add_neg_cancel]⟩
    symm := fun {x y} ⟨b, hb⟩ => ⟨(C.obj (n + 1)).neg b, by
      rw [abHom_map_neg, hb]
      have h1 : (C.obj n).add ((C.obj n).add x.1 ((C.obj n).neg y.1))
          ((C.obj n).add y.1 ((C.obj n).neg x.1)) = (C.obj n).zero := by
        rw [(C.obj n).add_assoc, ← (C.obj n).add_assoc ((C.obj n).neg y.1),
          (C.obj n).neg_add_cancel, (C.obj n).zero_add, ab_add_neg_cancel]
      have h2 : (C.obj n).add ((C.obj n).add x.1 ((C.obj n).neg y.1))
          ((C.obj n).neg ((C.obj n).add x.1 ((C.obj n).neg y.1))) =
          (C.obj n).add ((C.obj n).add x.1 ((C.obj n).neg y.1))
          ((C.obj n).add y.1 ((C.obj n).neg x.1)) := by
        rw [ab_add_neg_cancel, h1]
      exact ab_left_cancel (C.obj n) h2⟩
    trans := fun {x y z} ⟨b1, hb1⟩ ⟨b2, hb2⟩ => ⟨(C.obj (n + 1)).add b1 b2, by
      rw [(C.d n).map_add, hb1, hb2]
      rw [(C.obj n).add_assoc, ← (C.obj n).add_assoc ((C.obj n).neg y.1),
        (C.obj n).neg_add_cancel, (C.obj n).zero_add]⟩
  }

/-- `n`-th homology group `H_n(C) = Z_n(C) / B_n(C)`. -/
def Homology (C : ChainComplex) (n : Nat) : Type :=
  Quotient (homologySetoid C n)

/-- Canonical quotient map `Z_n(C) → H_n(C)`. -/
def mkHomology (C : ChainComplex) (n : Nat) (x : Cycle C n) : Homology C n :=
  Quotient.mk (homologySetoid C n) x

def cycleZero (C : ChainComplex) : ∀ n, Cycle C n
  | 0 => ⟨(C.obj 0).zero, trivial⟩
  | n + 1 => ⟨(C.obj (n + 1)).zero, abHom_map_zero (C.d n)⟩

def cycleAdd (C : ChainComplex) : ∀ n, Cycle C n → Cycle C n → Cycle C n
  | 0, x, y => ⟨(C.obj 0).add x.1 y.1, trivial⟩
  | n + 1, x, y => ⟨(C.obj (n + 1)).add x.1 y.1, by
      dsimp only [IsCycle]; rw [(C.d n).map_add, x.2, y.2, (C.obj n).zero_add]⟩

def cycleNeg (C : ChainComplex) : ∀ n, Cycle C n → Cycle C n
  | 0, x => ⟨(C.obj 0).neg x.1, trivial⟩
  | n + 1, x => ⟨(C.obj (n + 1)).neg x.1, by
      dsimp only [IsCycle]; rw [abHom_map_neg, x.2]
      have h : (C.obj n).add (C.obj n).zero ((C.obj n).neg (C.obj n).zero) =
          (C.obj n).add (C.obj n).zero (C.obj n).zero := by
        rw [ab_add_neg_cancel, (C.obj n).zero_add]
      exact ab_left_cancel (C.obj n) h⟩

/-- Zero homology class in `H_n(C)`. -/
def homologyZero (C : ChainComplex) (n : Nat) : Homology C n :=
  mkHomology C n (cycleZero C n)

/-- Addition on `H_n(C)`. -/
def homologyAdd (C : ChainComplex) (n : Nat) : Homology C n → Homology C n → Homology C n :=
  Quotient.lift₂ (fun x y => mkHomology C n (cycleAdd C n x y)) (fun x1 y1 x2 y2 ⟨b1, hb1⟩ ⟨b2, hb2⟩ =>
    Quotient.sound ⟨(C.obj (n + 1)).add b1 b2, by
      rw [(C.d n).map_add, hb1, hb2]
      have hneg : ∀ u v : (C.obj n).Carrier,
          (C.obj n).neg ((C.obj n).add u v) = (C.obj n).add ((C.obj n).neg u) ((C.obj n).neg v) := by
        intro u v
        have h : (C.obj n).add ((C.obj n).add u v) ((C.obj n).neg ((C.obj n).add u v)) =
            (C.obj n).add ((C.obj n).add u v) ((C.obj n).add ((C.obj n).neg u) ((C.obj n).neg v)) := by
          rw [ab_add_neg_cancel]
          rw [(C.obj n).add_assoc u v, ← (C.obj n).add_assoc v ((C.obj n).neg u),
            (C.obj n).add_comm v ((C.obj n).neg u), (C.obj n).add_assoc ((C.obj n).neg u),
            ab_add_neg_cancel, ab_add_zero, ab_add_neg_cancel]
        exact ab_left_cancel (C.obj n) h
      have hc1 : (cycleAdd C n x1 y1).1 = (C.obj n).add x1.1 y1.1 := by cases n <;> rfl
      have hc2 : (cycleAdd C n x2 y2).1 = (C.obj n).add x2.1 y2.1 := by cases n <;> rfl
      rw [hc1, hc2, hneg]
      rw [(C.obj n).add_assoc, ← (C.obj n).add_assoc ((C.obj n).neg x2.1),
        (C.obj n).add_comm ((C.obj n).neg x2.1) y1.1, (C.obj n).add_assoc y1.1,
        ← (C.obj n).add_assoc]⟩)

/-- Natural-number scalar multiplication on `H_n(C)`. -/
def homologyNsmul (C : ChainComplex) (n : Nat) : Nat → Homology C n → Homology C n
  | 0, _ => homologyZero C n
  | k + 1, z => homologyAdd C n (homologyNsmul C n k z) z

/-- A chain complex with a left action of a finite group `G` by chain maps. -/
structure GChainComplex (G : FiniteGroup) extends ChainComplex where
  act : Fin G.order → ∀ n, AbHom (obj n) (obj n)
  act_one : ∀ n x, (act G.one n).toFun x = x
  act_mul : ∀ g h n x, (act (G.mul g h) n).toFun x = (act g n).toFun ((act h n).toFun x)
  act_d : ∀ g n x, (d n).toFun ((act g (n + 1)).toFun x) = (act g n).toFun ((d n).toFun x)

/-- The `G`-fixed subgroup `(C_n)^G`. -/
def fixedObj {G : FiniteGroup} (C : GChainComplex G) (n : Nat) : AbGroup where
  Carrier := { x : (C.obj n).Carrier // ∀ g, (C.act g n).toFun x = x }
  add := fun a b => ⟨(C.obj n).add a.1 b.1, fun g => by rw [(C.act g n).map_add, a.2 g, b.2 g]⟩
  zero := ⟨(C.obj n).zero, fun g => abHom_map_zero (C.act g n)⟩
  neg := fun a => ⟨(C.obj n).neg a.1, fun g => by rw [abHom_map_neg, a.2 g]⟩
  add_assoc := fun a b c => Subtype.ext ((C.obj n).add_assoc a.1 b.1 c.1)
  add_comm := fun a b => Subtype.ext ((C.obj n).add_comm a.1 b.1)
  zero_add := fun a => Subtype.ext ((C.obj n).zero_add a.1)
  neg_add_cancel := fun a => Subtype.ext ((C.obj n).neg_add_cancel a.1)

/-- The `G`-fixed subcomplex `C^G`. -/
def fixedComplex {G : FiniteGroup} (C : GChainComplex G) : ChainComplex where
  obj := fixedObj C
  d := fun n => {
    toFun := fun x => ⟨(C.d n).toFun x.1, fun g => by rw [← C.act_d, x.2 g]⟩
    map_add := fun a b => Subtype.ext ((C.d n).map_add a.1 b.1)
  }
  d_d := fun n x => Subtype.ext (C.d_d n x.1)

/-- Induced `G`-action on homology `H_n(C)`. -/
def actHomology {G : FiniteGroup} (C : GChainComplex G) (g : Fin G.order) (n : Nat) :
    Homology C.toChainComplex n → Homology C.toChainComplex n :=
  Quotient.lift
    (fun x => mkHomology C.toChainComplex n
      ⟨(C.act g n).toFun x.1, by
        cases n with
        | zero => trivial
        | succ m => dsimp only [IsCycle]; rw [C.act_d, x.2, abHom_map_zero]⟩)
    (fun x y ⟨b, hb⟩ => Quotient.sound ⟨(C.act g (n + 1)).toFun b, by
      rw [C.act_d, hb, (C.act g n).map_add, abHom_map_neg]⟩)

/-- Fixed points in homology `H_n(C)^G`. -/
def HomologyFixed {G : FiniteGroup} (C : GChainComplex G) (n : Nat) : Type :=
  { z : Homology C.toChainComplex n // ∀ g, actHomology C g n z = z }

/-- Natural-number scalar multiplication on `H_n(C)^G`. -/
def homologyFixedNsmul {G : FiniteGroup} (C : GChainComplex G) (n : Nat) :
    Nat → HomologyFixed C n → HomologyFixed C n
  | 0, _ => ⟨homologyZero C.toChainComplex n, fun g => by
      dsimp only [actHomology, homologyZero, mkHomology]
      apply Quotient.sound
      refine ⟨(C.obj (n + 1)).zero, ?_⟩
      dsimp only
      have h0 : (cycleZero C.toChainComplex n).1 = (C.obj n).zero := by cases n <;> rfl
      rw [h0, abHom_map_zero, abHom_map_zero, ab_add_neg_cancel]⟩
  | k + 1, z => ⟨homologyAdd C.toChainComplex n (homologyFixedNsmul C n k z).1 z.1, fun g => by
      have ih := (homologyFixedNsmul C n k z).2 g
      have hz := z.2 g
      rcases Quotient.exists_rep (homologyFixedNsmul C n k z).1 with ⟨a, ha⟩
      rcases Quotient.exists_rep z.1 with ⟨b, hb⟩
      rw [← ha] at ih ⊢
      rw [← hb] at hz ⊢
      have hadd : ∀ u v : Cycle C.toChainComplex n,
          actHomology C g n (homologyAdd C.toChainComplex n (mkHomology C.toChainComplex n u)
            (mkHomology C.toChainComplex n v)) =
          homologyAdd C.toChainComplex n (actHomology C g n (mkHomology C.toChainComplex n u))
            (actHomology C g n (mkHomology C.toChainComplex n v)) := by
        intro u v
        apply Quotient.sound
        refine ⟨(C.obj (n + 1)).zero, ?_⟩
        cases n with
        | zero =>
            dsimp only [cycleAdd]
            rw [abHom_map_zero, (C.act g 0).map_add, ab_add_neg_cancel]
        | succ m =>
            dsimp only [cycleAdd]
            rw [abHom_map_zero, (C.act g (m + 1)).map_add, ab_add_neg_cancel]
      exact Eq.trans (hadd a b) (congrArg₂ (homologyAdd C.toChainComplex n) ih hz)⟩

/-- Canonical comparison map `j_* : H_n(C^G) → H_n(C)^G` induced by `C^G ↪ C`. -/
def inclHomology {G : FiniteGroup} (C : GChainComplex G) (n : Nat) :
    Homology (fixedComplex C) n → HomologyFixed C n :=
  Quotient.lift
    (fun x => ⟨mkHomology C.toChainComplex n
        ⟨x.1.1, by cases n with | zero => trivial | succ m => exact congrArg Subtype.val x.2⟩,
      fun g => by
        apply Quotient.sound
        refine ⟨(C.obj (n + 1)).zero, ?_⟩
        dsimp only
        rw [abHom_map_zero, x.1.2 g, ab_add_neg_cancel]⟩)
    (fun x y ⟨b, hb⟩ => Subtype.ext (Quotient.sound ⟨b.1, congrArg Subtype.val hb⟩))

/-- Norm/transfer chain map `N(x) = ∑_{g ∈ G} g • x : C_n → (C_n)^G`. -/
def normChain {G : FiniteGroup} (C : GChainComplex G) (n : Nat) (x : (C.obj n).Carrier) :
    (fixedObj C n).Carrier :=
  ⟨finSum (C.obj n) G.order (fun g => (C.act g n).toFun x), fun h => by
    rw [finSum_hom (C.act h n)]
    have hbij : ∀ (f : Fin G.order → (C.obj n).Carrier),
        finSum (C.obj n) G.order (fun g => f (G.mul h g)) = finSum (C.obj n) G.order f := by
      intro f
      -- Reindex finite sum by bijection `g ↦ h * g` on `Fin G.order`
      let mulH : Fin G.order → Fin G.order := fun g => G.mul h g
      let mulHInv : Fin G.order → Fin G.order := fun g => G.mul (G.inv h) g
      have hlinv : ∀ g, mulHInv (mulH g) = g := fun g => by
        dsimp only [mulH, mulHInv]; rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
      have hrinv : ∀ g, mulH (mulHInv g) = g := fun g => by
        dsimp only [mulH, mulHInv]
        have hinv_r : G.mul h (G.inv h) = G.one := by
          have h1 := G.inv_mul_cancel (G.inv h)
          have h2 : G.mul (G.inv (G.inv h)) (G.mul (G.inv h) h) = G.mul (G.inv (G.inv h)) G.one :=
            congrArg (G.mul (G.inv (G.inv h))) (G.inv_mul_cancel h)
          rw [← G.mul_assoc, h1, G.one_mul, G.mul_one] at h2
          exact Eq.trans (congrArg (fun t => G.mul t (G.inv h)) h2) (G.inv_mul_cancel (G.inv h))
        rw [← G.mul_assoc, hinv_r, G.one_mul]
      -- Prove sum invariance under any bijection on `Fin m` via double sum / indicator
      have hind : ∀ (m : Nat) (u v : Fin m → (C.obj n).Carrier)
          (e : Fin m → Fin m) (eInv : Fin m → Fin m),
          (∀ i, eInv (e i) = i) → (∀ i, e (eInv i) = i) → (∀ i, u i = v (e i)) →
          finSum (C.obj n) m u = finSum (C.obj n) m v := by
        intro m u v e eInv hl hr huv
        have hrow : ∀ i : Fin m,
            finSum (C.obj n) m (fun j => if e i = j then v j else (C.obj n).zero) = v (e i) := by
          intro i
          have hgen : ∀ (k : Nat) (hk : k ≤ m) (target : Fin m),
              finSum (C.obj n) k (fun j => if target.val = j.val then v target else (C.obj n).zero) =
              if target.val < k then v target else (C.obj n).zero := by
            intro k hk target
            induction k with
            | zero => rfl
            | succ k ih =>
                dsimp only [finSum]
                rw [ih (Nat.le_of_succ_le hk)]
                by_cases hlt : target.val < k
                · have hne : target.val ≠ k := by omega
                  have hlt2 : target.val < k + 1 := by omega
                  simp [hlt, hne, hlt2, ab_add_zero]
                · by_cases heq : target.val = k
                  · have hlt2 : target.val < k + 1 := by omega
                    simp [heq, (C.obj n).zero_add]
                  · have hlt2 : ¬ target.val < k + 1 := by omega
                    simp [hlt, heq, hlt2, (C.obj n).zero_add]
          have h1 := hgen m (Nat.le_refl m) (e i)
          simp only [(e i).isLt, ↓reduceIte] at h1
          rw [← h1]
          apply finSum_congr
          intro j
          by_cases hEq : e i = j
          · subst hEq; simp
          · have hne : (e i).val ≠ j.val := fun hv => hEq (Fin.ext hv)
            simp [hEq, hne]
        have hcol : ∀ j : Fin m,
            finSum (C.obj n) m (fun i => if e i = j then v j else (C.obj n).zero) = v j := by
          intro j
          have hgen : ∀ (k : Nat) (hk : k ≤ m) (target : Fin m),
              finSum (C.obj n) k (fun i => if target.val = i.val then v j else (C.obj n).zero) =
              if target.val < k then v j else (C.obj n).zero := by
            intro k hk target
            induction k with
            | zero => rfl
            | succ k ih =>
                dsimp only [finSum]
                rw [ih (Nat.le_of_succ_le hk)]
                by_cases hlt : target.val < k
                · have hne : target.val ≠ k := by omega
                  have hlt2 : target.val < k + 1 := by omega
                  simp [hlt, hne, hlt2, ab_add_zero]
                · by_cases heq : target.val = k
                  · have hlt2 : target.val < k + 1 := by omega
                    simp [heq, (C.obj n).zero_add]
                  · have hlt2 : ¬ target.val < k + 1 := by omega
                    simp [hlt, heq, hlt2, (C.obj n).zero_add]
          have h1 := hgen m (Nat.le_refl m) (eInv j)
          simp only [(eInv j).isLt, ↓reduceIte] at h1
          refine Eq.trans (finSum_congr (C.obj n) (fun i => ?_)) h1
          by_cases hEq : e i = j
          · have h2 : eInv j = i := by rw [← hEq, hl]
            simp [hEq, h2]
          · have hne : (eInv j).val ≠ i.val := fun hv => hEq (by rw [← Fin.ext hv, hr])
            simp [hEq, hne]
        have hswap : ∀ (a b : Nat) (F : Fin a → Fin b → (C.obj n).Carrier),
            finSum (C.obj n) a (fun i => finSum (C.obj n) b (fun j => F i j)) =
            finSum (C.obj n) b (fun j => finSum (C.obj n) a (fun i => F i j)) := by
          intro a b F
          induction a with
          | zero => exact (finSum_zero (C.obj n) b _ (fun _ => rfl)).symm
          | succ a ih =>
              dsimp only [finSum]
              rw [ih, ← finSum_add]
        calc finSum (C.obj n) m u
            = finSum (C.obj n) m (fun i => v (e i)) := finSum_congr (C.obj n) huv
          _ = finSum (C.obj n) m (fun i => finSum (C.obj n) m (fun j => if e i = j then v j else (C.obj n).zero)) :=
              finSum_congr (C.obj n) (fun i => (hrow i).symm)
          _ = finSum (C.obj n) m (fun j => finSum (C.obj n) m (fun i => if e i = j then v j else (C.obj n).zero)) :=
              hswap m m _
          _ = finSum (C.obj n) m v := finSum_congr (C.obj n) hcol
      exact hind G.order (fun g => f (mulH g)) f mulH mulHInv hlinv hrinv (fun _ => rfl)
    have hstep : finSum (C.obj n) G.order (fun g => (C.act h n).toFun ((C.act g n).toFun x)) =
        finSum (C.obj n) G.order (fun g => (C.act (G.mul h g) n).toFun x) :=
      finSum_congr (C.obj n) (fun g => (C.act_mul h g n x).symm)
    exact Eq.trans hstep (hbij (fun g => (C.act g n).toFun x))⟩

/-- Transfer map `tau_* : H_n(C)^G → H_n(C^G)` induced by the norm chain map. -/
def transferHomology {G : FiniteGroup} (C : GChainComplex G) (n : Nat) :
    HomologyFixed C n → Homology (fixedComplex C) n := fun z =>
  Quotient.lift
    (fun x => mkHomology (fixedComplex C) n
      ⟨normChain C n x.1, by
        cases n with
        | zero => trivial
        | succ m =>
            dsimp only [IsCycle, fixedComplex, normChain, fixedObj]
            apply Subtype.ext
            dsimp only
            rw [finSum_hom (C.d m)]
            exact finSum_zero (C.obj m) G.order _ (fun g => by rw [C.act_d, x.2, abHom_map_zero])⟩)
    (fun x y (hxy : (homologySetoid C.toChainComplex n).r x y) => by
      rcases hxy with ⟨b, hb⟩
      exact Quotient.sound ⟨normChain C (n + 1) b, by
      apply Subtype.ext
      dsimp only [fixedComplex, normChain, fixedObj]
      rw [finSum_hom (C.d n)]
      have h1 : finSum (C.obj n) G.order (fun g => (C.d n).toFun ((C.act g (n + 1)).toFun b)) =
          finSum (C.obj n) G.order (fun g => (C.obj n).add ((C.act g n).toFun x.1)
            ((C.obj n).neg ((C.act g n).toFun y.1))) :=
        finSum_congr (C.obj n) (fun g => by rw [C.act_d, hb, (C.act g n).map_add, abHom_map_neg])
      rw [h1, finSum_add]
      congr 1
      have hneg : ∀ (k : Nat) (f : Fin k → (C.obj n).Carrier),
          finSum (C.obj n) k (fun i => (C.obj n).neg (f i)) = (C.obj n).neg (finSum (C.obj n) k f) := by
        intro k f
        have h : (C.obj n).add (finSum (C.obj n) k f) (finSum (C.obj n) k (fun i => (C.obj n).neg (f i))) =
            (C.obj n).add (finSum (C.obj n) k f) ((C.obj n).neg (finSum (C.obj n) k f)) := by
          rw [← finSum_add, finSum_zero (C.obj n) k _ (fun i => ab_add_neg_cancel (C.obj n) _),
            ab_add_neg_cancel]
        exact ab_left_cancel (C.obj n) h
      exact hneg G.order (fun g => (C.act g n).toFun y.1)⟩)
    z.1

/-- Semi-simplicial `G`-set (the algebraic model of the singular complex `Sing_*(X)` of a `G`-space). -/
structure GSimplicialSet (G : FiniteGroup) where
  simplex : Nat → Type
  dec : ∀ n, DecidableEq (simplex n)
  face : ∀ n, Fin (n + 2) → simplex (n + 1) → simplex n
  face_face : ∀ n (i : Fin (n + 2)) (j : Fin (n + 2)) (x : simplex (n + 2)),
    i.val ≤ j.val →
    face n i (face (n + 1) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ x) =
      face n j (face (n + 1) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ x)
  act : Fin G.order → ∀ n, simplex n → simplex n
  act_one : ∀ n x, act G.one n x = x
  act_mul : ∀ g h n x, act (G.mul g h) n x = act g n (act h n x)
  act_face : ∀ g n i x, face n i (act g (n + 1) x) = act g n (face n i x)

/-- Coefficient of `a` in a formal integer linear combination `L : List (Int × α)`. -/
def listCoeff {α : Type} [DecidableEq α] : List (Int × α) → α → Int
  | [], _ => 0
  | (c, x) :: rest, a => (if x = a then c else 0) + listCoeff rest a

/-- Equivalence of formal integer linear combinations by coefficients. -/
def freeAbSetoid (α : Type) [DecidableEq α] : Setoid (List (Int × α)) where
  r L1 L2 := ∀ a, listCoeff L1 a = listCoeff L2 a
  iseqv := {
    refl := fun _ _ => rfl
    symm := fun h a => (h a).symm
    trans := fun h1 h2 a => Eq.trans (h1 a) (h2 a)
  }

/-- Free abelian group `Z[α]` on a type `α` with decidable equality. -/
def FreeAb (α : Type) [DecidableEq α] : Type :=
  Quotient (freeAbSetoid α)

private def listCoeff_append {α : Type} [DecidableEq α] :
    ∀ (L1 L2 : List (Int × α)) (a : α), listCoeff (L1 ++ L2) a = listCoeff L1 a + listCoeff L2 a
  | [], _, _ => (Int.zero_add _).symm
  | (c, x) :: rest, L2, a => by
      dsimp only [List.cons_append, listCoeff]
      rw [listCoeff_append rest L2 a, Int.add_assoc]

private def listCoeff_neg {α : Type} [DecidableEq α] :
    ∀ (L : List (Int × α)) (a : α),
      listCoeff (L.map (fun p => (-p.1, p.2))) a = - listCoeff L a
  | [], _ => rfl
  | (c, x) :: rest, a => by
      dsimp only [List.map, listCoeff]
      rw [listCoeff_neg rest a]
      by_cases h : x = a
      · simp [h]; omega
      · simp [h]

/-- Abelian group structure on `FreeAb α`. -/
def freeAbGroup (α : Type) [DecidableEq α] : AbGroup where
  Carrier := FreeAb α
  add := Quotient.lift₂ (fun L1 L2 => Quotient.mk (freeAbSetoid α) (L1 ++ L2))
    (fun _ _ _ _ h1 h2 => Quotient.sound fun a => by
      rw [listCoeff_append, listCoeff_append, h1 a, h2 a])
  zero := Quotient.mk (freeAbSetoid α) []
  neg := Quotient.lift (fun L => Quotient.mk (freeAbSetoid α) (L.map (fun p => (-p.1, p.2))))
    (fun _ _ h => Quotient.sound fun a => by rw [listCoeff_neg, listCoeff_neg, h a])
  add_assoc := fun x y z => by
    rcases Quotient.exists_rep x with ⟨L1, rfl⟩
    rcases Quotient.exists_rep y with ⟨L2, rfl⟩
    rcases Quotient.exists_rep z with ⟨L3, rfl⟩
    exact Quotient.sound fun a => by
      repeat rw [listCoeff_append]
      exact Int.add_assoc _ _ _
  add_comm := fun x y => by
    rcases Quotient.exists_rep x with ⟨L1, rfl⟩
    rcases Quotient.exists_rep y with ⟨L2, rfl⟩
    exact Quotient.sound fun a => by
      rw [listCoeff_append, listCoeff_append]
      exact Int.add_comm _ _
  zero_add := fun x => by
    rcases Quotient.exists_rep x with ⟨L, rfl⟩
    exact Quotient.sound fun a => by
      rw [listCoeff_append]
      exact Int.zero_add _
  neg_add_cancel := fun x => by
    rcases Quotient.exists_rep x with ⟨L, rfl⟩
    exact Quotient.sound fun a => by
      rw [listCoeff_append, listCoeff_neg]
      exact Int.add_left_neg _

/-- Generator `1 • a` in `FreeAb α`. -/
def freeAbGen {α : Type} [DecidableEq α] (a : α) : FreeAb α :=
  Quotient.mk (freeAbSetoid α) [(1, a)]

private def listEval {α : Type} : List (Int × α) → (α → Int) → Int
  | [], _ => 0
  | (c, x) :: rest, φ => c * φ x + listEval rest φ

private def listEraseAll {α : Type} [DecidableEq α] (a : α) : List (Int × α) → List (Int × α)
  | [] => []
  | (c, x) :: rest => if x = a then listEraseAll a rest else (c, x) :: listEraseAll a rest

private def listCoeff_eraseAll_self {α : Type} [DecidableEq α] (a : α) :
    ∀ L : List (Int × α), listCoeff (listEraseAll a L) a = 0
  | [] => rfl
  | (c, x) :: rest => by
      dsimp only [listEraseAll]
      by_cases h : x = a
      · simp only [h, ↓reduceIte]; exact listCoeff_eraseAll_self a rest
      · simp only [h, ↓reduceIte, listCoeff]; rw [listCoeff_eraseAll_self a rest]; rfl

private def listCoeff_eraseAll_ne {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ L : List (Int × α), listCoeff (listEraseAll a L) b = listCoeff L b
  | [] => rfl
  | (c, x) :: rest => by
      dsimp only [listEraseAll, listCoeff]
      by_cases hxa : x = a
      · subst hxa
        simp only [↓reduceIte, hab, Int.zero_add]
        exact listCoeff_eraseAll_ne hab rest
      · simp only [hxa, ↓reduceIte, listCoeff]
        rw [listCoeff_eraseAll_ne hab rest]

private def listEval_eraseAll {α : Type} [DecidableEq α] (a : α) (φ : α → Int) :
    ∀ L : List (Int × α), listEval L φ = listCoeff L a * φ a + listEval (listEraseAll a L) φ
  | [] => by simp [listEval, listCoeff, listEraseAll]
  | (c, x) :: rest => by
      dsimp only [listEval, listCoeff, listEraseAll]
      rw [listEval_eraseAll a φ rest]
      by_cases h : x = a
      · subst h; simp only [↓reduceIte]; rw [Int.add_mul, Int.add_assoc]
      · simp only [h, ↓reduceIte, listEval, Int.zero_add]
        rw [← Int.add_assoc, Int.add_comm (c * φ x), Int.add_assoc]

private def listEraseAll_len_le {α : Type} [DecidableEq α] (a : α) :
    ∀ L : List (Int × α), (listEraseAll a L).length ≤ L.length
  | [] => Nat.le_refl 0
  | (_, x) :: rest => by
      dsimp only [listEraseAll, List.length]
      by_cases h : x = a
      · simp only [h, ↓reduceIte]; exact Nat.le_succ_of_le (listEraseAll_len_le a rest)
      · simp only [h, ↓reduceIte, List.length]; exact Nat.succ_le_succ (listEraseAll_len_le a rest)

private def listEval_eq_of_coeff_eq {α : Type} [DecidableEq α] (φ : α → Int) :
    ∀ (n : Nat) (L1 L2 : List (Int × α)), L1.length + L2.length ≤ n →
      (∀ a, listCoeff L1 a = listCoeff L2 a) → listEval L1 φ = listEval L2 φ
  | 0, L1, L2, hlen, _ => by
      cases L1 with
      | nil => cases L2 with | nil => rfl | cons _ _ => simp at hlen
      | cons _ _ => simp at hlen
  | n + 1, L1, L2, hlen, hcoeff => by
      cases L1 with
      | nil =>
          cases L2 with
          | nil => rfl
          | cons p rest2 =>
              have hc : listCoeff (p :: rest2) p.2 = 0 := (hcoeff p.2).symm
              have h1 := listEval_eraseAll p.2 φ (p :: rest2)
              rw [hc, Int.zero_mul, Int.zero_add] at h1
              rw [h1]
              have hlen2 : ([] : List (Int × α)).length + (listEraseAll p.2 (p :: rest2)).length ≤ n := by
                have hle := listEraseAll_len_le p.2 rest2
                dsimp only [listEraseAll]
                simp only [↓reduceIte, List.length] at hlen ⊢
                omega
              exact listEval_eq_of_coeff_eq φ n [] (listEraseAll p.2 (p :: rest2)) hlen2 (fun a => by
                by_cases ha : p.2 = a
                · subst ha; rw [listCoeff_eraseAll_self]; rfl
                · rw [listCoeff_eraseAll_ne ha, ← hcoeff a])
      | cons p rest1 =>
          have h1 := listEval_eraseAll p.2 φ (p :: rest1)
          have h2 := listEval_eraseAll p.2 φ L2
          rw [h1, h2, hcoeff p.2]
          congr 1
          have hlen2 : (listEraseAll p.2 (p :: rest1)).length + (listEraseAll p.2 L2).length ≤ n := by
            have hle1 := listEraseAll_len_le p.2 rest1
            have hle2 := listEraseAll_len_le p.2 L2
            dsimp only [listEraseAll]
            simp only [↓reduceIte, List.length] at hlen ⊢
            omega
          exact listEval_eq_of_coeff_eq φ n (listEraseAll p.2 (p :: rest1)) (listEraseAll p.2 L2) hlen2 (fun a => by
            by_cases ha : p.2 = a
            · subst ha; rw [listCoeff_eraseAll_self, listCoeff_eraseAll_self]
            · rw [listCoeff_eraseAll_ne ha, listCoeff_eraseAll_ne ha, hcoeff a])

private def listCoeff_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (b : β) :
    ∀ L : List (Int × α),
      listCoeff (L.map (fun p => (p.1, f p.2))) b = listEval L (fun a => if f a = b then 1 else 0)
  | [] => rfl
  | (c, x) :: rest => by
      dsimp only [List.map, listCoeff, listEval]
      rw [listCoeff_map f b rest]
      by_cases h : f x = b
      · simp [h]
      · simp [h]

/-- Functorial induced homomorphism `Z[α] → Z[β]`. -/
def freeAbMap {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) :
    AbHom (freeAbGroup α) (freeAbGroup β) where
  toFun := Quotient.lift (fun L => Quotient.mk (freeAbSetoid β) (L.map (fun p => (p.1, f p.2))))
    (fun L1 L2 h => Quotient.sound fun b => by
      rw [listCoeff_map, listCoeff_map]
      exact listEval_eq_of_coeff_eq (fun a => if f a = b then 1 else 0)
        (L1.length + L2.length) L1 L2 (Nat.le_refl _) h)
  map_add := fun x y => by
    rcases Quotient.exists_rep x with ⟨L1, rfl⟩
    rcases Quotient.exists_rep y with ⟨L2, rfl⟩
    exact Quotient.sound fun b => by
      rw [List.map_append]

private def freeAbMap_comp {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (g : β → γ) (f : α → β) (x : (freeAbGroup α).Carrier) :
    (freeAbMap g).toFun ((freeAbMap f).toFun x) = (freeAbMap (fun a => g (f a))).toFun x := by
  rcases Quotient.exists_rep x with ⟨L, rfl⟩
  exact Quotient.sound fun c => by
    rw [List.map_map]
    rfl

private def freeAbMap_id {α : Type} [DecidableEq α] (x : (freeAbGroup α).Carrier) :
    (freeAbMap (fun a : α => a)).toFun x = x := by
  rcases Quotient.exists_rep x with ⟨L, rfl⟩
  exact Quotient.sound fun a => by
    rw [List.map_id']

private def signAct_add (G : AbGroup) (k : Nat) (a b : G.Carrier) :
    signAct G k (G.add a b) = G.add (signAct G k a) (signAct G k b) := by
  dsimp only [signAct]
  split
  · rfl
  · have h : G.add (G.add a b) (G.neg (G.add a b)) =
        G.add (G.add a b) (G.add (G.neg a) (G.neg b)) := by
      rw [ab_add_neg_cancel, G.add_assoc a b, ← G.add_assoc b (G.neg a),
        G.add_comm b (G.neg a), G.add_assoc (G.neg a), ab_add_neg_cancel,
        ab_add_zero, ab_add_neg_cancel]
    exact ab_left_cancel G h

private def signAct_hom {G H : AbGroup} (φ : AbHom G H) (k : Nat) (x : G.Carrier) :
    φ.toFun (signAct G k x) = signAct H k (φ.toFun x) := by
  dsimp only [signAct]
  split
  · rfl
  · exact abHom_map_neg φ x

private def signAct_add_mul (G : AbGroup) (i j : Nat) (x : G.Carrier) :
    signAct G i (signAct G j x) = signAct G (i + j) x := by
  dsimp only [signAct]
  have hnegneg : ∀ y : G.Carrier, G.neg (G.neg y) = y := fun y => by
    have h : G.add (G.neg y) (G.neg (G.neg y)) = G.add (G.neg y) y := by
      rw [ab_add_neg_cancel, G.neg_add_cancel]
    exact ab_left_cancel G h
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
  · have hij : (i + j) % 2 = 0 := by omega
    simp [hi, hj, hij]
  · have hij : (i + j) % 2 ≠ 0 := by omega
    simp [hi, hj, hij]
  · have hij : (i + j) % 2 ≠ 0 := by omega
    simp [hi, hj, hij]
  · have hij : (i + j) % 2 = 0 := by omega
    simp [hi, hj, hij, hnegneg]

private def signAct_succ_cancel (G : AbGroup) (k : Nat) (x : G.Carrier) :
    G.add (signAct G k x) (signAct G (k + 1) x) = G.zero := by
  dsimp only [signAct]
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 ≠ 0 := by omega
    simp [hk, hk1, ab_add_neg_cancel]
  · have hk1 : (k + 1) % 2 = 0 := by omega
    simp [hk, hk1, G.neg_add_cancel]

private def doubleSum_cancel (G : AbGroup) :
    ∀ (m : Nat) (F : Fin m → Fin (m + 1) → G.Carrier),
      (∀ (i j : Fin m), i.val ≤ j.val →
        G.add (F i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (F j ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = G.zero) →
      finSum G m (fun i => finSum G (m + 1) (fun j => F i j)) = G.zero
  | 0, _, _ => rfl
  | m + 1, F, hpair => by
      change G.add (finSum G m (fun i => finSum G (m + 2) (fun j => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))) (finSum G (m + 2) (fun j => F ⟨m, Nat.lt_succ_self m⟩ j)) = G.zero
      have hsplit : ∀ i : Fin m,
          finSum G (m + 2) (fun j => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) =
          G.add (finSum G (m + 1) (fun j => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
            (F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) := fun _ => rfl
      rw [finSum_congr G hsplit, finSum_add]
      have hih : finSum G m (fun i =>
          finSum G (m + 1) (fun j => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) = G.zero :=
        doubleSum_cancel G m
          (fun i j => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          (fun i j hij => hpair ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij)
      rw [hih, G.zero_add]
      have hlast : finSum G (m + 2) (fun j => F ⟨m, Nat.lt_succ_self m⟩ j) =
          G.add (G.add (finSum G m (fun i => F ⟨m, Nat.lt_succ_self m⟩ ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩))
            (F ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩))
            (F ⟨m, Nat.lt_succ_self m⟩ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) := rfl
      rw [hlast]
      have hdiag : G.add (F ⟨m, Nat.lt_succ_self m⟩ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
          (F ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) = G.zero :=
        hpair ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_self m⟩ (Nat.le_refl m)
      have hborder : G.add
          (finSum G m (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
          (finSum G m (fun i => F ⟨m, Nat.lt_succ_self m⟩ ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩)) = G.zero := by
        rw [← finSum_add]
        exact finSum_zero G m _ (fun i =>
          hpair ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ (Nat.le_of_lt i.isLt))
      rw [← G.add_assoc, ← G.add_assoc, hborder, G.zero_add, G.add_comm, hdiag]

/-- Chain complex `C_*(S) = Z[S_*]` of a semi-simplicial `G`-set `S`. -/
def simplicialGChain {G : FiniteGroup} (S : GSimplicialSet G) : GChainComplex G where
  obj := fun n => @freeAbGroup (S.simplex n) (S.dec n)
  d := fun n =>
    letI := S.dec (n + 1)
    letI := S.dec n
    { toFun := fun x => finSum (freeAbGroup (S.simplex n)) (n + 2)
        (fun i => signAct (freeAbGroup (S.simplex n)) i.val ((freeAbMap (S.face n i)).toFun x))
      map_add := fun a b => by
        rw [← finSum_add]
        exact finSum_congr _ (fun i => by rw [(freeAbMap (S.face n i)).map_add, signAct_add]) }
  d_d := fun n x => by
    let _ := S.dec (n + 2)
    let _ := S.dec (n + 1)
    let _ := S.dec n
    dsimp only
    have h1 : finSum (freeAbGroup (S.simplex n)) (n + 2)
        (fun i => signAct (freeAbGroup (S.simplex n)) i.val
          ((freeAbMap (S.face n i)).toFun
            (finSum (freeAbGroup (S.simplex (n + 1))) (n + 3)
              (fun j => signAct (freeAbGroup (S.simplex (n + 1))) j.val ((freeAbMap (S.face (n + 1) j)).toFun x))))) =
        finSum (freeAbGroup (S.simplex n)) (n + 2)
          (fun i => finSum (freeAbGroup (S.simplex n)) (n + 3)
            (fun j => signAct (freeAbGroup (S.simplex n)) (i.val + j.val)
              ((freeAbMap (fun s => S.face n i (S.face (n + 1) j s))).toFun x))) := by
      apply finSum_congr
      intro i
      rw [finSum_hom (freeAbMap (S.face n i))]
      have hsign_sum : ∀ (k : Nat) (f : Fin k → (freeAbGroup (S.simplex n)).Carrier),
          signAct (freeAbGroup (S.simplex n)) i.val (finSum (freeAbGroup (S.simplex n)) k f) =
          finSum (freeAbGroup (S.simplex n)) k (fun j => signAct (freeAbGroup (S.simplex n)) i.val (f j)) := by
        intro k f
        induction k with
        | zero =>
            dsimp only [finSum, signAct]
            split
            · rfl
            · have h : (freeAbGroup (S.simplex n)).add (freeAbGroup (S.simplex n)).zero
                  ((freeAbGroup (S.simplex n)).neg (freeAbGroup (S.simplex n)).zero) =
                  (freeAbGroup (S.simplex n)).add (freeAbGroup (S.simplex n)).zero
                  (freeAbGroup (S.simplex n)).zero := by
                rw [ab_add_neg_cancel, (freeAbGroup (S.simplex n)).zero_add]
              exact ab_left_cancel (freeAbGroup (S.simplex n)) h
        | succ k ih => dsimp only [finSum]; rw [signAct_add, ih]
      rw [hsign_sum]
      apply finSum_congr
      intro j
      rw [signAct_hom (freeAbMap (S.face n i)), freeAbMap_comp, signAct_add_mul]
    rw [h1]
    exact doubleSum_cancel (freeAbGroup (S.simplex n)) (n + 2) _ (fun i j hij => by
      have hff : (fun s => S.face n i (S.face (n + 1) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ s)) =
          (fun s => S.face n j (S.face (n + 1) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s)) :=
        funext (fun s => S.face_face n i j s hij)
      rw [hff]
      have hdeg : i.val + (j.val + 1) = (j.val + i.val) + 1 := by omega
      rw [hdeg, (freeAbGroup (S.simplex n)).add_comm]
      exact signAct_succ_cancel (freeAbGroup (S.simplex n)) (j.val + i.val) _)
  act := fun g n => letI := S.dec n; freeAbMap (S.act g n)
  act_one := fun n x => by
    let _ := S.dec n
    have h : S.act G.one n = (fun a => a) := funext (S.act_one n)
    change (freeAbMap (S.act G.one n)).toFun x = x
    rw [h]; exact freeAbMap_id x
  act_mul := fun g h n x => by
    let _ := S.dec n
    change (freeAbMap (S.act (G.mul g h) n)).toFun x = (freeAbMap (S.act g n)).toFun ((freeAbMap (S.act h n)).toFun x)
    rw [freeAbMap_comp]
    have hm : S.act (G.mul g h) n = (fun a => S.act g n (S.act h n a)) := funext (S.act_mul g h n)
    rw [hm]
  act_d := fun g n x => by
    let _ := S.dec (n + 1)
    let _ := S.dec n
    change finSum (freeAbGroup (S.simplex n)) (n + 2) (fun i => signAct (freeAbGroup (S.simplex n)) i.val ((freeAbMap (S.face n i)).toFun ((freeAbMap (S.act g (n + 1))).toFun x))) =
      (freeAbMap (S.act g n)).toFun (finSum (freeAbGroup (S.simplex n)) (n + 2) (fun i => signAct (freeAbGroup (S.simplex n)) i.val ((freeAbMap (S.face n i)).toFun x)))
    rw [finSum_hom (freeAbMap (S.act g n))]
    apply finSum_congr
    intro i
    rw [signAct_hom (freeAbMap (S.act g n)), freeAbMap_comp, freeAbMap_comp]
    have hf : (fun a => S.face n i (S.act g (n + 1) a)) = (fun a => S.act g n (S.face n i a)) :=
      funext (S.act_face g n i)
    rw [hf]

/-- Fixed-point semi-simplicial subset `S^G` (models `Sing_*(X^G)`). -/
def fixedSimplicialSet {G : FiniteGroup} (S : GSimplicialSet G) : GSimplicialSet G where
  simplex := fun n => { x : S.simplex n // ∀ g, S.act g n x = x }
  dec := fun n =>
    letI := S.dec n
    fun a b => if h : a.1 = b.1 then isTrue (Subtype.ext h) else isFalse (fun heq => h (congrArg Subtype.val heq))
  face := fun n i x => ⟨S.face n i x.1, fun g => by rw [← S.act_face, x.2 g]⟩
  face_face := fun n i j x hij => Subtype.ext (S.face_face n i j x.1 hij)
  act := fun _ _ x => x
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  act_face := fun _ _ _ _ => rfl

/-- Canonical homomorphism `iota_* : H_n(S^G) → H_n(C(S)^G)`. -/
def fixedSimplicialIncl {G : FiniteGroup} (S : GSimplicialSet G) (n : Nat) :
    Homology (simplicialGChain (fixedSimplicialSet S)).toChainComplex n →
    Homology (fixedComplex (simplicialGChain S)) n :=
  let fval : ∀ k, (fixedSimplicialSet S).simplex k → S.simplex k := fun _ s => s.1
  let inclChain : ∀ k, AbHom ((simplicialGChain (fixedSimplicialSet S)).obj k)
      ((fixedComplex (simplicialGChain S)).obj k) := fun k =>
    letI := S.dec k
    letI := (fixedSimplicialSet S).dec k
    { toFun := fun x => ⟨(freeAbMap (fval k)).toFun x,
        fun g => by
          let x' : (freeAbGroup ((fixedSimplicialSet S).simplex k)).Carrier := x
          change (freeAbMap (S.act g k)).toFun ((freeAbMap (fval k)).toFun x') =
            (freeAbMap (fval k)).toFun x'
          rw [freeAbMap_comp]
          have h : (fun a : (fixedSimplicialSet S).simplex k => S.act g k (fval k a)) = fval k :=
            funext (fun a => a.2 g)
          rw [h]⟩
      map_add := fun a b => Subtype.ext ((freeAbMap (fval k)).map_add a b) }
  let inclComm : ∀ k x, ((fixedComplex (simplicialGChain S)).d k).toFun ((inclChain (k + 1)).toFun x) =
      (inclChain k).toFun (((simplicialGChain (fixedSimplicialSet S)).d k).toFun x) := fun k x => by
    let _ := S.dec (k + 1)
    let _ := S.dec k
    let _ := (fixedSimplicialSet S).dec (k + 1)
    let _ := (fixedSimplicialSet S).dec k
    apply Subtype.ext
    let x' : (freeAbGroup ((fixedSimplicialSet S).simplex (k + 1))).Carrier := x
    change finSum (freeAbGroup (S.simplex k)) (k + 2) (fun i => signAct (freeAbGroup (S.simplex k)) i.val ((freeAbMap (S.face k i)).toFun ((freeAbMap (fval (k + 1))).toFun x'))) =
      (freeAbMap (fval k)).toFun (finSum (freeAbGroup ((fixedSimplicialSet S).simplex k)) (k + 2) (fun i => signAct (freeAbGroup ((fixedSimplicialSet S).simplex k)) i.val ((freeAbMap ((fixedSimplicialSet S).face k i)).toFun x')))
    rw [finSum_hom (freeAbMap (fval k))]
    apply finSum_congr
    intro i
    rw [signAct_hom (freeAbMap (fval k)), freeAbMap_comp, freeAbMap_comp]
    rfl
  Quotient.lift
    (fun x => mkHomology (fixedComplex (simplicialGChain S)) n
      ⟨(inclChain n).toFun x.1, by
        cases n with
        | zero => trivial
        | succ m => dsimp only [IsCycle]; rw [inclComm m x.1, x.2, abHom_map_zero]⟩)
    (fun x y ⟨b, hb⟩ => Quotient.sound ⟨(inclChain (n + 1)).toFun b, by
      rw [inclComm n b, hb, (inclChain n).map_add, abHom_map_neg]⟩)

/-- Orbit equivalence relation on `n`-simplices of `S`. -/
def orbitSetoid {G : FiniteGroup} (S : GSimplicialSet G) (n : Nat) : Setoid (S.simplex n) where
  r x y := ∃ g : Fin G.order, S.act g n x = y
  iseqv := {
    refl := fun x => ⟨G.one, S.act_one n x⟩
    symm := fun {x y} ⟨g, hg⟩ => ⟨G.inv g, by rw [← hg, ← S.act_mul, G.inv_mul_cancel, S.act_one]⟩
    trans := fun {x y z} ⟨g1, h1⟩ ⟨g2, h2⟩ => ⟨G.mul g2 g1, by rw [S.act_mul, h1, h2]⟩
  }

/-- Orbit type `S_n / G`. -/
def Orbit {G : FiniteGroup} (S : GSimplicialSet G) (n : Nat) : Type :=
  Quotient (orbitSetoid S n)

private def finExistsBool : ∀ k, (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, f => f ⟨k, Nat.lt_succ_self k⟩ || finExistsBool k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private def finExistsBool_iff : ∀ k (f : Fin k → Bool),
    finExistsBool k f = true ↔ ∃ i : Fin k, f i = true
  | 0, _ => ⟨fun h => Bool.noConfusion h, fun ⟨i, _⟩ => False.elim (Nat.not_lt_zero i.val i.isLt)⟩
  | k + 1, f => by
      dsimp only [finExistsBool]
      constructor
      · intro h
        cases hlast : f ⟨k, Nat.lt_succ_self k⟩ with
        | true => exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
        | false =>
            rw [hlast, Bool.false_or] at h
            rcases (finExistsBool_iff k _).mp h with ⟨i, hi⟩
            exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · intro ⟨i, hi⟩
        by_cases hlt : i.val < k
        · have hrec : finExistsBool k (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = true :=
            (finExistsBool_iff k _).mpr ⟨⟨i.val, hlt⟩, hi⟩
          rw [hrec, Bool.or_true]
        · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by change i.val = k; have := i.isLt; omega)
          rw [heq] at hi
          rw [hi, Bool.true_or]

/-- Constructive decidable equality on the orbit type `S_n / G`. -/
def orbitDecEq {G : FiniteGroup} (S : GSimplicialSet G) (n : Nat) : DecidableEq (Orbit S n) :=
  letI := S.dec n
  let sameOrbBool : S.simplex n → S.simplex n → Bool := fun x y =>
    finExistsBool G.order (fun g => decide (S.act g n x = y))
  let sameOrb_iff : ∀ x y, sameOrbBool x y = true ↔ ∃ g, S.act g n x = y := fun x y => by
    dsimp only [sameOrbBool]
    rw [finExistsBool_iff]
    constructor
    · intro ⟨g, hg⟩; exact ⟨g, of_decide_eq_true hg⟩
    · intro ⟨g, hg⟩; exact ⟨g, decide_eq_true hg⟩
  let eqBool : Orbit S n → Orbit S n → Bool :=
    Quotient.lift₂ sameOrbBool (fun x1 y1 x2 y2 hx hy => by
      cases h1 : sameOrbBool x1 y1 <;> cases h2 : sameOrbBool x2 y2
      · rfl
      · exfalso
        have hxy2 := (sameOrb_iff x2 y2).mp h2
        have hxy1 := (orbitSetoid S n).iseqv.trans hx ((orbitSetoid S n).iseqv.trans hxy2 ((orbitSetoid S n).iseqv.symm hy))
        rw [(sameOrb_iff x1 y1).mpr hxy1] at h1
        exact Bool.noConfusion h1
      · exfalso
        have hxy1 := (sameOrb_iff x1 y1).mp h1
        have hxy2 := (orbitSetoid S n).iseqv.trans ((orbitSetoid S n).iseqv.symm hx) ((orbitSetoid S n).iseqv.trans hxy1 hy)
        rw [(sameOrb_iff x2 y2).mpr hxy2] at h2
        exact Bool.noConfusion h2
      · rfl)
  fun a b =>
    if h : eqBool a b = true then
      isTrue (by
        rcases Quotient.exists_rep a with ⟨x, rfl⟩
        rcases Quotient.exists_rep b with ⟨y, rfl⟩
        exact Quotient.sound ((sameOrb_iff x y).mp h))
    else
      isFalse (fun hab => h (by
        subst hab
        rcases Quotient.exists_rep a with ⟨x, rfl⟩
        exact (sameOrb_iff x x).mpr ((orbitSetoid S n).iseqv.refl x)))

/-- Orbit quotient semi-simplicial set `S / G` (with trivial `G`-action). -/
def quotientSimplicialSet {G : FiniteGroup} (S : GSimplicialSet G) : GSimplicialSet G where
  simplex := Orbit S
  dec := orbitDecEq S
  face := fun n i => Quotient.lift (fun x => Quotient.mk (orbitSetoid S n) (S.face n i x))
    (fun x y ⟨g, hg⟩ => Quotient.sound ⟨g, by rw [← S.act_face, hg]⟩)
  face_face := fun n i j x hij => by
    rcases Quotient.exists_rep x with ⟨s, rfl⟩
    exact congrArg (Quotient.mk (orbitSetoid S n)) (S.face_face n i j s hij)
  act := fun _ _ x => x
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  act_face := fun _ _ _ _ => rfl

/-- Free `G`-action on a semi-simplicial set `S`. -/
def IsFreeAction {G : FiniteGroup} (S : GSimplicialSet G) : Prop :=
  ∀ n (x : S.simplex n) (g : Fin G.order), S.act g n x = x → g = G.one

/--
Main theorem for MathOverflow 163011:
1. For every finite group `G`, `G`-chain complex `C`, and degree `n`, the canonical
   inclusion `j_* : H_n(C^G) → H_n(C)^G` and transfer `tau_* : H_n(C)^G → H_n(C^G)`
   satisfy `tau_* (j_* y) = |G| * y` and `j_* (tau_* z) = |G| * z`, and whenever
   multiplication by `|G|` is bijective on `C`, `j_*` is bijective.
2. For every semi-simplicial `G`-set `S` with free `G`-action and every degree `n`,
   there is an additive equivalence `H_n(C(S)^G) ≃ H_n(S/G)`.
3. Concrete non-degenerate `Z/2`-simplicial sets over `Z` witness:
   (a) non-surjectivity of `iota_* : H_0(S^G) → H_0(C(S)^G)`,
   (b) non-surjectivity of `j_* : H_0(C(S)^G) → H_0(S)^G`, and
   (c) non-injectivity of both `j_* : H_0(C(S)^G) → H_0(S)^G` (via a non-zero 2-torsion
       class in `ker(j_*)`) and `iota_* : H_0(S^G) → H_0(C(S)^G)`.
-/
theorem main :
    (∀ (G : FiniteGroup) (C : GChainComplex G) (n : Nat),
      (∀ y : Homology (fixedComplex C) n,
        transferHomology C n (inclHomology C n y) = homologyNsmul (fixedComplex C) n G.order y) ∧
      (∀ z : HomologyFixed C n,
        inclHomology C n (transferHomology C n z) = homologyFixedNsmul C n G.order z) ∧
      ((∀ k, Function.Bijective (nsmul (C.obj k) G.order)) →
        Function.Bijective (inclHomology C n))) ∧
    (∀ (G : FiniteGroup) (S : GSimplicialSet G), IsFreeAction S →
      ∀ n, ∃ e : Homology (fixedComplex (simplicialGChain S)) n ≃
          Homology (simplicialGChain (quotientSimplicialSet S)).toChainComplex n,
        ∀ x y, e (homologyAdd (fixedComplex (simplicialGChain S)) n x y) =
          homologyAdd (simplicialGChain (quotientSimplicialSet S)).toChainComplex n (e x) (e y)) ∧
    (∃ (G : FiniteGroup) (S : GSimplicialSet G),
      G.order = 2 ∧ IsFreeAction S ∧
      (∀ a : Homology (simplicialGChain (fixedSimplicialSet S)).toChainComplex 0,
        a = homologyZero (simplicialGChain (fixedSimplicialSet S)).toChainComplex 0) ∧
      ∃ y : Homology (fixedComplex (simplicialGChain S)) 0,
        y ≠ homologyZero (fixedComplex (simplicialGChain S)) 0 ∧
        ∀ a, fixedSimplicialIncl S 0 a ≠ y) ∧
    (∃ (G : FiniteGroup) (S : GSimplicialSet G),
      G.order = 2 ∧ IsFreeAction S ∧
      ∃ z : HomologyFixed (simplicialGChain S) 0,
        (∀ y, inclHomology (simplicialGChain S) 0 y ≠ z) ∧
        ∃ y, inclHomology (simplicialGChain S) 0 y = homologyFixedNsmul (simplicialGChain S) 0 2 z) ∧
    (∃ (G : FiniteGroup) (S : GSimplicialSet G),
      G.order = 2 ∧
      (∃ w : Homology (fixedComplex (simplicialGChain S)) 0,
        w ≠ homologyZero (fixedComplex (simplicialGChain S)) 0 ∧
        (inclHomology (simplicialGChain S) 0 w).1 = homologyZero (simplicialGChain S).toChainComplex 0 ∧
        homologyNsmul (fixedComplex (simplicialGChain S)) 0 2 w =
          homologyZero (fixedComplex (simplicialGChain S)) 0) ∧
      (∃ a : Homology (simplicialGChain (fixedSimplicialSet S)).toChainComplex 0,
        a ≠ homologyZero (simplicialGChain (fixedSimplicialSet S)).toChainComplex 0 ∧
        fixedSimplicialIncl S 0 a = homologyZero (fixedComplex (simplicialGChain S)) 0)) := by
  sorry

end OMA.S_mo_163011
