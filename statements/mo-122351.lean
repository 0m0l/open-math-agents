import Mathlib.Init

/-!
# Grothendieck monodromy theorem for constructible l-adic sheaves (mo-122351)

Formalization of the sheaf-level Grothendieck monodromy filtration for a
constructible sheaf `C` on a finite-type scheme `X` over a residue field `k`,
equipped with an action of the Galois group `G_F` of a local field `F`
compatible with the `G_k = G_F / I`-action on `X_{\overline{k}}`:

1. Given a finite stratification `X = \bigsqcup_{r < m} U_r` on which each
   stratum satisfies the pointwise Grothendieck monodromy property (some
   `G_F`-normal finite-index subgroup `I_r \le I` acts unipotently of bounded
   order `d_r`), the finite intersection `I_0 = \bigcap_r I_r` is a `G_F`-normal
   finite-index subgroup of `I`, and its ascending invariant (socle) filtration
   `0 = C_0 \subset C_1 \subset \dots \subset C_N = C` is a finite `G_F`-equivariant
   subsheaf filtration (preserved by all sheaf transition/cospecialization maps)
   on whose associated graded pieces `C_{n+1} / C_n` the inertia group `I` acts
   through a finite quotient `I / I_0`.
2. Finite-index closure under finite intersections and `G_F`-normal cores
   (turning any subgroup of `I` with finitely many `G_F`-conjugates into a
   `G_F`-normal finite-index subgroup of `I`).
3. Non-vacuous 2-stratum constructible sheaf witness with infinite inertia
   `I = \mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}` acting faithfully (neither
   through a finite quotient nor globally unipotently on `C`), admitting the
   strict 2-step `G_F`-equivariant subsheaf filtration `0 = C_0 \subsetneq C_1 \subsetneq C_2 = C`
   on whose graded pieces `I` acts through `\mathbb{Z}/2\mathbb{Z}`.
-/

namespace OMA.S_mo_122351

/-- First-principles group structure. -/
structure GroupData where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- First-principles abelian group structure for sheaf stalks. -/
structure AbGroupData where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A subgroup of `G`. -/
structure Subgroup (G : GroupData) where
  mem : G.carrier → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a}, mem a → mem (G.inv a)

/-- Normality of a subgroup `H` inside `G`. -/
def IsNormalIn (G : GroupData) (H : Subgroup G) : Prop :=
  ∀ g h, H.mem h → H.mem (G.mul (G.mul g h) (G.inv g))

/-- Subgroup inclusion `H₁ \le H₂`. -/
def SubLe {G : GroupData} (H₁ H₂ : Subgroup G) : Prop :=
  ∀ x, H₁.mem x → H₂.mem x

/-- Constructive finite-index condition for `H \le I`: the coset space `I / H`
    is classified by a map into `Fin q` (with `q > 0`). -/
def HasFiniteIndexIn {G : GroupData} (I H : Subgroup G) : Prop :=
  SubLe H I ∧
  ∃ (q : Nat) (cls : G.carrier → Fin q),
    ∀ x y, I.mem x → I.mem y → (H.mem (G.mul (G.inv x) y) ↔ cls x = cls y)

/-- A stratified `G`-equivariant sheaf of abelian groups on `S` where the
    normal inertia subgroup `I \trianglelefteq G` acts trivially on the base `S`
    (reflecting `G_F \to G_k = G_F / I`). -/
structure ConstructibleSheaf (G : GroupData) (I : Subgroup G) where
  /-- Geometric points / stalk index set of `X_{\overline{k}}`. -/
  pt : Type
  /-- Number of constructible strata. -/
  numStrata : Nat
  /-- Assignment of each point to its constructible stratum. -/
  stratum : pt → Fin numStrata
  /-- Action of `G` on `X_{\overline{k}}`. -/
  actPt : G.carrier → pt → pt
  actPt_one : ∀ s, actPt G.one s = s
  actPt_mul : ∀ g₁ g₂ s, actPt (G.mul g₁ g₂) s = actPt g₁ (actPt g₂ s)
  /-- Inertia acts trivially on `X_{\overline{k}}` (action factors through `G_F \to G_k`). -/
  actPt_inertia : ∀ h, I.mem h → ∀ s, actPt h s = s
  /-- Stalk abelian group at each point `s`. -/
  stalk : pt → AbGroupData
  /-- Compatible `G`-action on stalks: `g : C_s \to C_{g \cdot s}`. -/
  act : ∀ (g : G.carrier) (s : pt), (stalk s).carrier → (stalk (actPt g s)).carrier
  act_zero : ∀ g s, act g s (stalk s).zero = (stalk (actPt g s)).zero
  act_add : ∀ g s u v,
    act g s ((stalk s).add u v) = (stalk (actPt g s)).add (act g s u) (act g s v)
  act_neg : ∀ g s u,
    act g s ((stalk s).neg u) = (stalk (actPt g s)).neg (act g s u)
  act_one : ∀ s u, act G.one s u = Eq.rec (motive := fun s' _ => (stalk s').carrier) u (actPt_one s).symm
  act_mul : ∀ g₁ g₂ s u,
    act (G.mul g₁ g₂) s u =
      Eq.rec (motive := fun s' _ => (stalk s').carrier)
        (act g₁ (actPt g₂ s) (act g₂ s u)) (actPt_mul g₁ g₂ s).symm
  /-- Index type for sheaf transition / cospecialization / `\pi_1`-monodromy morphisms. -/
  edge : Type
  src : edge → pt
  tgt : edge → pt
  trans : ∀ e : edge, (stalk (src e)).carrier → (stalk (tgt e)).carrier
  trans_zero : ∀ e, trans e (stalk (src e)).zero = (stalk (tgt e)).zero
  trans_add : ∀ e u v,
    trans e ((stalk (src e)).add u v) = (stalk (tgt e)).add (trans e u) (trans e v)
  trans_neg : ∀ e u,
    trans e ((stalk (src e)).neg u) = (stalk (tgt e)).neg (trans e u)
  /-- Inertia commutes with all sheaf transition/cospecialization maps. -/
  trans_inertia : ∀ (e : edge) (h : G.carrier) (hh : I.mem h) (u : (stalk (src e)).carrier),
    trans e (Eq.rec (motive := fun s' _ => (stalk s').carrier) (act h (src e) u) (actPt_inertia h hh (src e))) =
      Eq.rec (motive := fun s' _ => (stalk s').carrier) (act h (tgt e) (trans e u)) (actPt_inertia h hh (tgt e))

/-- Endomorphism action of an inertia element `h \in I` on a fixed stalk `C_s`. -/
def inertiaAct {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (h : G.carrier) (hh : I.mem h) (s : C.pt) (u : (C.stalk s).carrier) : (C.stalk s).carrier :=
  Eq.rec (motive := fun s' _ => (C.stalk s').carrier) (C.act h s u) (C.actPt_inertia h hh s)

/-- Ascending `H`-invariant (socle) filtration at stalk `s`:
    `socle 0 = {0}`, `socle (n+1) = { u | \forall h \in H, h \cdot u - u \in socle n }`. -/
def socleMem {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (s : C.pt) :
    Nat → (C.stalk s).carrier → Prop
  | 0, u => u = (C.stalk s).zero
  | n + 1, u =>
      ∀ (h : G.carrier) (hh : H.mem h),
        socleMem C H hHI s n
          ((C.stalk s).add (inertiaAct C h (hHI h hh) s u) ((C.stalk s).neg u))

/-- A `G`-equivariant subsheaf of `C`: a stalkwise subgroup preserved by `G`
    and by all sheaf transition/cospecialization maps. -/
structure Subsheaf {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I) where
  mem : ∀ s : C.pt, (C.stalk s).carrier → Prop
  zero_mem : ∀ s, mem s (C.stalk s).zero
  add_mem : ∀ s {u v}, mem s u → mem s v → mem s ((C.stalk s).add u v)
  neg_mem : ∀ s {u}, mem s u → mem s ((C.stalk s).neg u)
  act_mem : ∀ g s {u}, mem s u → mem (C.actPt g s) (C.act g s u)
  trans_mem : ∀ e {u}, mem (C.src e) u → mem (C.tgt e) (C.trans e u)

/-- A finite filtration `0 = F_0 \subset F_1 \subset \dots \subset F_N = C`
    by `G`-equivariant subsheaves on whose associated graded `I` acts through
    a finite quotient. -/
structure FiniteQuotientFiltration {G : GroupData} {I : Subgroup G}
    (C : ConstructibleSheaf G I) where
  len : Nat
  step : Fin (len + 1) → Subsheaf C
  bot : ∀ s u, (step ⟨0, Nat.zero_lt_succ len⟩).mem s u ↔ u = (C.stalk s).zero
  top : ∀ s u, (step ⟨len, Nat.lt_succ_self len⟩).mem s u
  mono : ∀ (i : Fin len) (s : C.pt) (u : (C.stalk s).carrier),
    (step ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self len)⟩).mem s u →
    (step ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).mem s u
  quotSize : Nat
  quotMap : G.carrier → Fin quotSize
  inertia_factors :
    ∀ (i : Fin len) (s : C.pt) (u : (C.stalk s).carrier),
      (step ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).mem s u →
      ∀ (x y : G.carrier) (hx : I.mem x) (hy : I.mem y),
        quotMap x = quotMap y →
        (step ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self len)⟩).mem s
          ((C.stalk s).add (inertiaAct C y hy s u) ((C.stalk s).neg (inertiaAct C x hx s u)))

/-- Stratumwise Grothendieck monodromy hypothesis: on each constructible stratum `r`,
    some `G`-normal finite-index subgroup `I_r \le I` acts unipotently of order `\le d_r`. -/
def StratumwiseQuasiUnipotent {G : GroupData} {I : Subgroup G}
    (C : ConstructibleSheaf G I) : Prop :=
  ∀ r : Fin C.numStrata,
    ∃ (Hr : Subgroup G) (hHrI : SubLe Hr I) (dr : Nat),
      IsNormalIn G Hr ∧ HasFiniteIndexIn I Hr ∧
      ∀ (s : C.pt), C.stratum s = r → ∀ (u : (C.stalk s).carrier), socleMem C Hr hHrI s dr u

/-- The infinite group `G_w = \mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}` (used as inertia in witness). -/
def zTimesZ2 : GroupData where
  carrier := Int × Bool
  one := (0, false)
  mul := fun x y => (x.1 + y.1, xor x.2 y.2)
  inv := fun x => (-x.1, x.2)
  mul_assoc := by
    intro a b c
    cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 =>
    have h1 : a1 + b1 + c1 = a1 + (b1 + c1) := Int.add_assoc a1 b1 c1
    have h2 : xor (xor a2 b2) c2 = xor a2 (xor b2 c2) := by
      cases a2 <;> cases b2 <;> cases c2 <;> rfl
    exact Prod.ext h1 h2
  one_mul := by
    intro a; cases a with | mk a1 a2 =>
    have h1 : 0 + a1 = a1 := Int.zero_add a1
    have h2 : xor false a2 = a2 := by cases a2 <;> rfl
    exact Prod.ext h1 h2
  mul_one := by
    intro a; cases a with | mk a1 a2 =>
    have h1 : a1 + 0 = a1 := Int.add_zero a1
    have h2 : xor a2 false = a2 := by cases a2 <;> rfl
    exact Prod.ext h1 h2
  mul_left_inv := by
    intro a; cases a with | mk a1 a2 =>
    have h1 : -a1 + a1 = 0 := Int.add_left_neg a1
    have h2 : xor a2 a2 = false := by cases a2 <;> rfl
    exact Prod.ext h1 h2
  mul_right_inv := by
    intro a; cases a with | mk a1 a2 =>
    have h1 : a1 + -a1 = 0 := by rw [Int.add_comm]; exact Int.add_left_neg a1
    have h2 : xor a2 a2 = false := by cases a2 <;> rfl
    exact Prod.ext h1 h2

/-- The full subgroup of `zTimesZ2` (representing `I = G_F` for a totally ramified extension). -/
def fullSubgroup (G : GroupData) : Subgroup G where
  mem := fun _ => True
  one_mem := trivial
  mul_mem := fun _ _ => trivial
  inv_mem := fun _ => trivial

/-- Sign multiplier `(-1)^b` on integers. -/
def boolSign (b : Bool) (x : Int) : Int := if b then -x else x

/-- Additive group `\mathbb{Z}`. -/
def intAbGroup : AbGroupData where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- Additive group `\mathbb{Z} \times \mathbb{Z}`. -/
def int2AbGroup : AbGroupData where
  carrier := Int × Int
  zero := (0, 0)
  add := fun u v => (u.1 + v.1, u.2 + v.2)
  neg := fun u => (-u.1, -u.2)
  add_assoc := by
    intro a b c; exact Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  zero_add := by
    intro a; exact Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  add_zero := by
    intro a; exact Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  add_left_neg := by
    intro a; exact Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
  add_comm := by
    intro a b; exact Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)

/-- Concrete 2-stratum constructible sheaf on `{open, closed}` with infinite inertia
    `I = \mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}` acting as `(-1)^\varepsilon \begin{pmatrix} 1 & a \\ 0 & 1 \end{pmatrix}`
    on the open stratum `\mathbb{Z}^2` and `(-1)^\varepsilon` on the closed stratum `\mathbb{Z}`,
    linked by the equivariant cospecialization map `(x, y) \mapsto y`. -/
def witnessSheaf : ConstructibleSheaf zTimesZ2 (fullSubgroup zTimesZ2) where
  pt := Bool
  numStrata := 2
  stratum := fun s => if s then ⟨1, by decide⟩ else ⟨0, by decide⟩
  actPt := fun _ s => s
  actPt_one := fun _ => rfl
  actPt_mul := fun _ _ _ => rfl
  actPt_inertia := fun _ _ _ => rfl
  stalk := fun s => if s then intAbGroup else int2AbGroup
  act := fun g s =>
    match s with
    | false => fun u => (boolSign g.2 (u.1 + g.1 * u.2), boolSign g.2 u.2)
    | true => fun u => boolSign g.2 u
  act_zero := by
    intro g s
    cases s with
    | false =>
        cases g with | mk a b =>
        cases b <;> show (boolSign _ (0 + a * 0), boolSign _ 0) = (0, 0) <;>
          simp [boolSign]
    | true =>
        cases g with | mk a b =>
        cases b <;> rfl
  act_add := by
    intro g s u v
    cases s with
    | false =>
        cases g with | mk a b =>
        cases u with | mk u1 u2 =>
        cases v with | mk v1 v2 =>
        cases b with
        | false =>
            show ((u1 + v1) + a * (u2 + v2), u2 + v2) = ((u1 + a * u2) + (v1 + a * v2), u2 + v2)
            exact Prod.ext (by rw [Int.mul_add]; omega) rfl
        | true =>
            show (-((u1 + v1) + a * (u2 + v2)), -(u2 + v2)) = (-(u1 + a * u2) + -(v1 + a * v2), -u2 + -v2)
            exact Prod.ext (by rw [Int.mul_add]; omega) (by omega)
    | true =>
        cases g with | mk a b =>
        cases b with
        | false => rfl
        | true => exact @Int.neg_add u v
  act_neg := by
    intro g s u
    cases s with
    | false =>
        cases g with | mk a b =>
        cases u with | mk u1 u2 =>
        cases b with
        | false =>
            show (-u1 + a * (-u2), -u2) = (-(u1 + a * u2), -u2)
            exact Prod.ext (by rw [Int.mul_neg]; omega) rfl
        | true =>
            show (-(-u1 + a * (-u2)), -(-u2)) = (-(-(u1 + a * u2)), -(-u2))
            exact Prod.ext (by rw [Int.mul_neg]; omega) rfl
    | true =>
        cases g with | mk a b =>
        cases b <;> rfl
  act_one := by
    intro s u
    cases s with
    | false =>
        cases u with | mk u1 u2 =>
        show (u1 + 0 * u2, u2) = (u1, u2)
        rw [Int.zero_mul, Int.add_zero]
    | true => rfl
  act_mul := by
    intro g₁ g₂ s u
    cases s with
    | false =>
        cases g₁ with | mk a1 b1 =>
        cases g₂ with | mk a2 b2 =>
        cases u with | mk u1 u2 =>
        cases b1 <;> cases b2 with
        | false =>
            first
            | (show (u1 + (a1 + a2) * u2, u2) = ((u1 + a2 * u2) + a1 * u2, u2)
               exact Prod.ext (by rw [Int.add_mul]; omega) rfl)
            | (show (-(u1 + (a1 + a2) * u2), -u2) = (-((u1 + a2 * u2) + a1 * u2), -u2)
               exact Prod.ext (by rw [Int.add_mul]; omega) rfl)
        | true =>
            first
            | (show (-(u1 + (a1 + a2) * u2), -u2) = (-(u1 + a2 * u2) + a1 * (-u2), -u2)
               exact Prod.ext (by rw [Int.add_mul, Int.mul_neg]; omega) rfl)
            | (show (u1 + (a1 + a2) * u2, u2) = (-(-(u1 + a2 * u2) + a1 * (-u2)), -(-u2))
               exact Prod.ext (by rw [Int.add_mul, Int.mul_neg]; omega) (by omega))
    | true =>
        cases g₁ with | mk a1 b1 =>
        cases g₂ with | mk a2 b2 =>
        cases b1 <;> cases b2 with
        | false => rfl
        | true =>
            first
            | rfl
            | exact (Int.neg_neg u).symm
  edge := Unit
  src := fun _ => false
  tgt := fun _ => true
  trans := fun _ u => u.2
  trans_zero := fun _ => rfl
  trans_add := fun _ _ _ => rfl
  trans_neg := fun _ _ => rfl
  trans_inertia := fun _ _ _ _ => rfl

/--
Main theorem for mo-122351:
Sheaf-level Grothendieck monodromy filtration for constructible sheaves.

1. For every Galois group `G` with normal inertia subgroup `I \trianglelefteq G`
   and every constructible `G`-equivariant sheaf `C` satisfying the stratumwise
   Grothendieck quasi-unipotency property, there exists a finite `G`-equivariant
   subsheaf filtration `0 = C_0 \subset C_1 \subset \dots \subset C_N = C`
   (preserved by all sheaf transition/cospecialization maps) on whose associated
   graded pieces `I` acts through a finite quotient.
2. Normal-core upgrade: if `H \le I` has finite index in `I` and finitely many
   `G`-conjugates (captured by a finite list of conjugating elements covering
   all `G`-conjugates of `H`), then the intersection of its `G`-conjugates is
   a `G`-normal subgroup of `I` of finite index.
3. Non-vacuous 2-stratum constructible witness: `witnessSheaf` satisfies
   `StratumwiseQuasiUnipotent`, has infinite inertia action (does not factor
   through any finite quotient on `C` itself), and admits a strict 2-step
   `FiniteQuotientFiltration`.
-/
theorem main :
    (∀ (G : GroupData) (I : Subgroup G),
      IsNormalIn G I →
      ∀ (C : ConstructibleSheaf G I),
        StratumwiseQuasiUnipotent C →
        Nonempty (FiniteQuotientFiltration C)) ∧
    (∀ (G : GroupData) (I H : Subgroup G),
      IsNormalIn G I →
      HasFiniteIndexIn I H →
      ∀ (cs : List G.carrier),
        (∀ g h, (∀ c ∈ cs, H.mem (G.mul (G.mul c h) (G.inv c))) →
          H.mem (G.mul (G.mul g h) (G.inv g))) →
        ∃ K : Subgroup G, SubLe K H ∧ IsNormalIn G K ∧ HasFiniteIndexIn I K) ∧
    (StratumwiseQuasiUnipotent witnessSheaf ∧
      (¬ ∃ (q : Nat) (f : zTimesZ2.carrier → Fin q),
        ∀ x y, f x = f y →
          ∀ u : (witnessSheaf.stalk false).carrier,
            witnessSheaf.act x false u = witnessSheaf.act y false u) ∧
      ∃ (F : FiniteQuotientFiltration witnessSheaf) (hlen : F.len = 2),
        (∃ u, (F.step ⟨1, by omega⟩).mem false u ∧ u ≠ (witnessSheaf.stalk false).zero) ∧
        (∃ u, ¬ (F.step ⟨1, by omega⟩).mem false u)) := by
  sorry

end OMA.S_mo_122351
