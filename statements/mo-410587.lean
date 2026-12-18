import Mathlib.Init

namespace OMA.S_mo_410587

/-- A group with carrier in `Type`. -/
structure Grp where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one

/-- A group homomorphism. -/
structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- A short exact sequence of groups `1 → N → G → Q → 1`. -/
structure ShortExactSeq (N G Q : Grp) where
  incl : GrpHom N G
  proj : GrpHom G Q
  incl_inj : ∀ a b, incl.toFun a = incl.toFun b → a = b
  proj_surj : ∀ q, ∃ g, proj.toFun g = q
  exact : ∀ g, proj.toFun g = Q.one ↔ ∃ n, incl.toFun n = g

/-- A subgroup of a group `G`. -/
structure Subgroup (G : Grp) where
  mem : G.Carrier → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a}, mem a → mem (G.inv a)

/-- The group structure induced on a subgroup `H ≤ G`. -/
def Subgroup.toGrp {G : Grp} (H : Subgroup G) : Grp where
  Carrier := { x : G.Carrier // H.mem x }
  mul a b := ⟨G.mul a.1 b.1, H.mul_mem a.2 b.2⟩
  one := ⟨G.one, H.one_mem⟩
  inv a := ⟨G.inv a.1, H.inv_mem a.2⟩
  mul_assoc a b c := Subtype.ext (G.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (G.one_mul a.1)
  mul_one a := Subtype.ext (G.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (G.inv_mul_cancel a.1)

/-- A subgroup `H ≤ G` has finite index if finitely many left cosets cover `G`. -/
def FiniteIndex {G : Grp} (H : Subgroup G) : Prop :=
  ∃ l : List G.Carrier, ∀ g : G.Carrier, ∃ r ∈ l, H.mem (G.mul (G.inv r) g)

/-- A left `ℤ[G]`-module (an abelian group equipped with a linear left `G`-action). -/
structure GModule (G : Grp) where
  Carrier : Type
  add : Carrier → Carrier → Carrier
  zero : Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  act : G.Carrier → Carrier → Carrier
  one_act : ∀ x, act G.one x = x
  mul_act : ∀ g h x, act (G.mul g h) x = act g (act h x)
  act_add : ∀ g x y, act g (add x y) = add (act g x) (act g y)

/-- A `ℤ[G]`-module homomorphism. -/
structure GModHom {G : Grp} (M N : GModule G) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_act : ∀ g x, toFun (M.act g x) = N.act g (toFun x)

/-- A short exact sequence of `ℤ[G]`-modules `0 → K → P → M → 0`. -/
structure ShortExactMod {G : Grp} {K P M : GModule G}
    (i : GModHom K P) (q : GModHom P M) : Prop where
  inj : ∀ x y, i.toFun x = i.toFun y → x = y
  surj : ∀ m, ∃ p, q.toFun p = m
  exact : ∀ p, q.toFun p = M.zero ↔ ∃ k, i.toFun k = p

/-- A `ℤ[G]`-module `P` is projective if every morphism out of `P` lifts across surjections. -/
def IsProjective (G : Grp) (P : GModule G) : Prop :=
  ∀ (A B : GModule G) (f : GModHom A B),
    (∀ b, ∃ a, f.toFun a = b) →
    ∀ (g : GModHom P B), ∃ h : GModHom P A, ∀ x, f.toFun (h.toFun x) = g.toFun x

/-- Inductive characterization of projective dimension `≤ n` for a `ℤ[G]`-module. -/
inductive HasProjRes (G : Grp) : GModule G → Nat → Prop where
  | zero {M : GModule G} : IsProjective G M → HasProjRes G M 0
  | succ {M : GModule G} {n : Nat}
      (P K : GModule G) (i : GModHom K P) (q : GModHom P M) :
      IsProjective G P → ShortExactMod i q → HasProjRes G K n → HasProjRes G M (n + 1)

/-- The trivial `ℤ[G]`-module `ℤ`. -/
def trivialZModule (G : Grp) : GModule G where
  Carrier := Int
  add := (· + ·)
  zero := 0
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg
  act _ x := x
  one_act _ := rfl
  mul_act _ _ _ := rfl
  act_add _ _ _ := rfl

/-- Cohomological dimension bound `cd(G) ≤ n`: `ℤ` admits a projective `ℤ[G]`-resolution of length `n`. -/
def cdLe (G : Grp) (n : Nat) : Prop :=
  HasProjRes G (trivialZModule G) n

/-- Virtual cohomological dimension bound `vcd(G) ≤ n`: some finite-index subgroup `H ≤ G` has `cd(H) ≤ n`. -/
def vcdLe (G : Grp) (n : Nat) : Prop :=
  ∃ H : Subgroup G, FiniteIndex H ∧ cdLe H.toGrp n

/-- The infinite cyclic group `(ℤ, +)`. -/
def intGrp : Grp where
  Carrier := Int
  mul := (· + ·)
  one := 0
  inv := (- ·)
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul_cancel := Int.add_left_neg

/-- A `k`-step iterated extension of groups with fiber cohomological dimension `≤ 1`
(modeling the Fadell-Neuwirth tower of a pure surface braid group `PB_k(S_{g,n})`). -/
inductive IteratedCd1Ext : Nat → Grp → Prop where
  | base (G : Grp) : cdLe G 0 → IteratedCd1Ext 0 G
  | step {k : Nat} {N G Q : Grp} :
      ShortExactSeq N G Q → cdLe N 1 → IteratedCd1Ext k Q → IteratedCd1Ext (k + 1) G

/-- Euler characteristic `χ(S_{g,n}) = 2 - 2g - n` of an orientable surface of genus `g` with `n` punctures. -/
def surfaceEulerChar (g n : Nat) : Int :=
  2 - 2 * (g : Int) - (n : Int)

/-- Harer virtual cohomological dimension of the mapping class group `MCG(S_{g,n})`. -/
def harerVcd (g n : Nat) : Nat :=
  match g with
  | 0 => n - 3
  | 1 => if n = 0 then 1 else n
  | _ => if n = 0 then 4 * g - 5 else 4 * g - 4 + n

/-- Exact cohomological dimension of the surface braid group `B_k(S_{g,n})` (for `k ≥ 1`, excluding `S^2`). -/
def surfaceBraidCd (g n k : Nat) : Nat :=
  if n = 0 then
    if g = 0 then 0 else k + 1
  else
    if 2 * g + n = 1 then k - 1 else k

/--
Main theorem answering MO-410587:
1. For every short exact sequence of groups `1 → N → G → Q → 1`, cohomological dimension and
   virtual cohomological dimension satisfy subadditivity:
   `cd(N) ≤ a ∧ cd(Q) ≤ b → cd(G) ≤ a + b` and `cd(N) ≤ a ∧ vcd(Q) ≤ b → vcd(G) ≤ a + b`.
2. The infinite cyclic group satisfies `cd(ℤ) ≤ 1`, and any `k`-step iterated extension of
   `cd ≤ 1` fibers (such as the Fadell-Neuwirth tower for `PB_k(S_{g,n})`) satisfies `cd(G) ≤ k`.
3. For every punctured orientable surface `S_{g,n}` (`n ≥ 1`) in the hyperbolic regime
   `χ(S_{g,n}) < 0` (equivalently `2g + n ≥ 3`) where the Birman exact sequence holds,
   and also for closed surfaces `n = 0, g ≥ 2`, the Harer vcd relation holds with exact equality
   `vcd(MCG(S_{g,n}; k)) = cd(B_k(S_{g,n})) + vcd(MCG(S_{g,n}))` for all `k ≥ 1`;
   in the two non-hyperbolic punctured cases `S_{0,1}` (the plane) and `S_{0,2}` (the annulus),
   the inequality still holds and is strict for `k ≥ 2` (resp. `k ≥ 1`).
-/
theorem main :
    (∀ (N G Q : Grp) (_ : ShortExactSeq N G Q) (a b : Nat),
      (cdLe N a → cdLe Q b → cdLe G (a + b)) ∧
      (cdLe N a → vcdLe Q b → vcdLe G (a + b))) ∧
    (cdLe intGrp 1 ∧
      ∀ (k : Nat) (G : Grp), IteratedCd1Ext k G → cdLe G k) ∧
    ((∀ g n k : Nat, n ≥ 1 → surfaceEulerChar g n < 0 → k ≥ 1 →
        harerVcd g (n + k) = surfaceBraidCd g n k + harerVcd g n) ∧
      (∀ g k : Nat, g ≥ 2 → k ≥ 1 →
        harerVcd g k = surfaceBraidCd g 0 k + harerVcd g 0) ∧
      (∀ n k : Nat, n ≥ 1 → surfaceEulerChar 0 n ≥ 0 → k ≥ 1 →
        harerVcd 0 (n + k) ≤ surfaceBraidCd 0 n k + harerVcd 0 n) ∧
      (∀ k : Nat, k ≥ 2 → harerVcd 0 (1 + k) < surfaceBraidCd 0 1 k + harerVcd 0 1) ∧
      (∀ k : Nat, k ≥ 1 → harerVcd 0 (2 + k) < surfaceBraidCd 0 2 k + harerVcd 0 2)) := by
  sorry

end OMA.S_mo_410587
