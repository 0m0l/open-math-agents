import Mathlib.Init

/-!
# Pull back group cohomology onto a handle decomposition (mo-297983)

Formalization of the explicit cellular pullback of an inhomogeneous group
cohomology class `[\omega] \in H^n(G, A)` onto the Morse/cellular cochain
complex of a handle decomposition `M` along a flat 1-handle assignment
`\phi : \pi_1(M) \to G` (as used in the Dijkgraaf-Witten invariant):

1. General `n`-dimensional pullback along any cellular chain map
   `f_* : C_*(M) \to C_*(BG)` preserves cocycles and coboundaries, hence
   induces a canonical map `H^n(G, A) \to H^n(M, A)`.
2. Chain-homotopic cellular lifts `f_* \simeq f'_*` induce cohomologous
   pullback cocycles differing by an explicit Morse coboundary.
3. Explicit constructive 2-handle filling chain `fill2` from any flat
   1-handle assignment `\phi : H_1 \to G` and attaching word `w` with
   trivial holonomy, matching the cellular 1-boundary exactly and yielding
   an explicit coboundary shift formula.
4. Non-vacuous Dijkgraaf-Witten witness on the standard handle decomposition
   of the 2-torus `T^2` with finite group `V_4 = \mathbb{Z}/2 \times \mathbb{Z}/2`,
   coefficient group `\mathbb{Z}/2 \hookrightarrow U(1)`, and the cup-product
   2-cocycle, whose pullback evaluates to `1` on the 2-handle and is not a
   Morse 2-coboundary.
-/

namespace OMA.S_mo_297983

/-- First-principles group structure on a carrier type. -/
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

/-- First-principles abelian group structure (e.g., discrete `U(1)` or `\mathbb{Z}/2`). -/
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

/-- Natural-number scalar multiplication in an abelian group. -/
def natSmul (A : AbGroupData) : Nat → A.carrier → A.carrier
  | 0, _ => A.zero
  | n + 1, a => A.add a (natSmul A n a)

/-- Integer scalar multiplication in an abelian group. -/
def intSmul (A : AbGroupData) : Int → A.carrier → A.carrier
  | Int.ofNat n, a => natSmul A n a
  | Int.negSucc n, a => A.neg (natSmul A (n + 1) a)

/-- Formal `\mathbb{Z}`-linear combinations on a basis `X`. -/
abbrev Chain (X : Type) : Type := List (Int × X)

/-- Addition of formal chains. -/
def chainAdd {X : Type} (c₁ c₂ : Chain X) : Chain X := c₁ ++ c₂

/-- Negation of a formal chain. -/
def chainNeg {X : Type} (c : Chain X) : Chain X :=
  c.map (fun p => (-p.1, p.2))

/-- Difference of formal chains. -/
def chainSub {X : Type} (c₁ c₂ : Chain X) : Chain X :=
  chainAdd c₁ (chainNeg c₂)

/-- Linear extension of a map `f : X → Chain Y` to `Chain X → Chain Y`. -/
def chainBind {X Y : Type} (f : X → Chain Y) : Chain X → Chain Y
  | [] => []
  | (m, x) :: rest =>
      chainAdd ((f x).map (fun p => (m * p.1, p.2))) (chainBind f rest)

/-- Evaluation of an `A`-valued cochain `\alpha : X → A` on a formal chain. -/
def evalChain (A : AbGroupData) {X : Type} (α : X → A.carrier) : Chain X → A.carrier
  | [] => A.zero
  | (m, x) :: rest => A.add (intSmul A m (α x)) (evalChain A α rest)

/-- Universal-property equality in the free abelian group `\mathbb{Z}[X]`. -/
def ChainEq {X : Type} (c₁ c₂ : Chain X) : Prop :=
  ∀ (A : AbGroupData) (α : X → A.carrier), evalChain A α c₁ = evalChain A α c₂

/-- Inhomogeneous `k`-simplices of the classifying space `BG`: tuples in `G^k`. -/
abbrev BarTuple (G : GroupData) (k : Nat) : Type := Fin k → G.carrier

/-- Alternating sign `(-1)^i`. -/
def altSign (i : Nat) : Int := if i % 2 = 0 then 1 else -1

/-- The `i`-th simplicial face map `d_i : G^{k+1} → G^k` of the inhomogeneous bar complex `BG`. -/
def barFace (G : GroupData) {k : Nat} (i : Fin (k + 2)) (t : BarTuple G (k + 1)) : BarTuple G k :=
  fun j =>
    if i.val = 0 then
      t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    else if j.val + 1 < i.val then
      t ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩
    else if j.val + 1 = i.val then
      G.mul (t ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩)
            (t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    else
      t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Auxiliary builder collecting the alternating sum of faces `d_0, \dots, d_{m-1}`. -/
def barBoundaryAux (G : GroupData) {k : Nat} (t : BarTuple G (k + 1)) :
    (m : Nat) → m ≤ k + 2 → Chain (BarTuple G k)
  | 0, _ => []
  | m + 1, hm =>
      (altSign m, barFace G ⟨m, hm⟩ t) :: barBoundaryAux G t m (Nat.le_of_succ_le hm)

/-- Simplicial boundary `\partial_{k+1}^{BG} : G^{k+1} → C_k(BG)` of the inhomogeneous bar complex. -/
def barBoundary (G : GroupData) (k : Nat) (t : BarTuple G (k + 1)) : Chain (BarTuple G k) :=
  barBoundaryAux G t (k + 2) (Nat.le_refl _)

/-- Inhomogeneous group coboundary `d^k : C^k(G, A) → C^{k+1}(G, A)`. -/
def barCoboundary (G : GroupData) (A : AbGroupData) (k : Nat)
    (ω : BarTuple G k → A.carrier) : BarTuple G (k + 1) → A.carrier :=
  fun t => evalChain A ω (barBoundary G k t)

/-- A group `k`-cochain `\omega : G^k → A` is a cocycle iff `d^k \omega = 0`. -/
def IsGroupCocycle (G : GroupData) (A : AbGroupData) (k : Nat)
    (ω : BarTuple G k → A.carrier) : Prop :=
  ∀ t : BarTuple G (k + 1), barCoboundary G A k ω t = A.zero

/-- A group `(k+1)`-cochain is a coboundary iff `\omega = d^k \eta`. -/
def IsGroupCoboundary (G : GroupData) (A : AbGroupData) (k : Nat)
    (ω : BarTuple G (k + 1) → A.carrier) : Prop :=
  ∃ η : BarTuple G k → A.carrier, ∀ t, ω t = barCoboundary G A k η t

/-- Cellular/Morse chain complex of a handle decomposition `M`. -/
structure HandleComplex where
  cell : Nat → Type
  bdry : (k : Nat) → cell (k + 1) → Chain (cell k)
  bdry_sq : ∀ (k : Nat) (c : cell (k + 2)),
    ChainEq (chainBind (bdry k) (bdry (k + 1) c)) []

/-- Morse/cellular coboundary `\delta^k : C^k(M; A) → C^{k+1}(M; A)`. -/
def morseCoboundary (M : HandleComplex) (A : AbGroupData) (k : Nat)
    (α : M.cell k → A.carrier) : M.cell (k + 1) → A.carrier :=
  fun c => evalChain A α (M.bdry k c)

/-- A Morse `k`-cochain is a cocycle iff `\delta^k \alpha = 0`. -/
def IsMorseCocycle (M : HandleComplex) (A : AbGroupData) (k : Nat)
    (α : M.cell k → A.carrier) : Prop :=
  ∀ c : M.cell (k + 1), morseCoboundary M A k α c = A.zero

/-- A Morse `(k+1)`-cochain is a coboundary iff `\alpha = \delta^k \beta`. -/
def IsMorseCoboundary (M : HandleComplex) (A : AbGroupData) (k : Nat)
    (α : M.cell (k + 1) → A.carrier) : Prop :=
  ∃ β : M.cell k → A.carrier, ∀ c, α c = morseCoboundary M A k β c

/-- Cellular chain map `f_* : C_*(M) → C_*(BG)` lifting `\phi \circ c : M → BG`. -/
structure BarChainMap (M : HandleComplex) (G : GroupData) where
  map : (k : Nat) → M.cell k → Chain (BarTuple G k)
  comm : ∀ (k : Nat) (c : M.cell (k + 1)),
    ChainEq (chainBind (barBoundary G k) (map (k + 1) c))
            (chainBind (map k) (M.bdry k c))

/-- Explicit pullback of a group `k`-cochain `\omega` onto the `k`-handles of `M`. -/
def pullbackCochain {M : HandleComplex} {G : GroupData} (A : AbGroupData)
    (f : BarChainMap M G) (k : Nat) (ω : BarTuple G k → A.carrier) :
    M.cell k → A.carrier :=
  fun c => evalChain A ω (f.map k c)

/-- Chain homotopy `s_* : C_*(M) → C_{*+1}(BG)` between two cellular lifts `f, f'`. -/
structure BarChainHomotopy {M : HandleComplex} {G : GroupData}
    (f f' : BarChainMap M G) where
  hom : (k : Nat) → M.cell k → Chain (BarTuple G (k + 1))
  cond_succ : ∀ (k : Nat) (c : M.cell (k + 1)),
    ChainEq
      (chainSub (f'.map (k + 1) c) (f.map (k + 1) c))
      (chainAdd
        (chainBind (barBoundary G (k + 1)) (hom (k + 1) c))
        (chainBind (hom k) (M.bdry k c)))

/-- 1-tuple in `G^1`. -/
def single1 {α : Type} (a : α) : Fin 1 → α := fun _ => a

/-- 2-tuple in `G^2`. -/
def pair2 {α : Type} (a b : α) : Fin 2 → α := fun i => if i.val = 0 then a else b

/-- Holonomy of a signed 1-handle attaching word under `\phi : H_1 → G`. -/
def wordHolonomy (G : GroupData) {H₁ : Type} (φ : H₁ → G.carrier) :
    List (Bool × H₁) → G.carrier
  | [] => G.one
  | (true, e) :: rest => G.mul (φ e) (wordHolonomy G φ rest)
  | (false, e) :: rest => G.mul (G.inv (φ e)) (wordHolonomy G φ rest)

/-- Cellular 1-chain represented by a signed 1-handle attaching word. -/
def wordToChain {H₁ : Type} : List (Bool × H₁) → Chain H₁
  | [] => []
  | (true, e) :: rest => (1, e) :: wordToChain rest
  | (false, e) :: rest => (-1, e) :: wordToChain rest

/-- Auxiliary telescoping 2-chain in `C_2(BG)` filling an attaching word from prefix `acc`. -/
def fill2Aux (G : GroupData) {H₁ : Type} (φ : H₁ → G.carrier)
    (acc : G.carrier) : List (Bool × H₁) → Chain (BarTuple G 2)
  | [] => []
  | (true, e) :: rest =>
      (1, pair2 acc (φ e)) :: fill2Aux G φ (G.mul acc (φ e)) rest
  | (false, e) :: rest =>
      let acc' := G.mul acc (G.inv (φ e))
      (-1, pair2 acc' (φ e)) :: fill2Aux G φ acc' rest

/-- Explicit 2-handle filling chain `fill2(G, \phi, w) \in C_2(BG)`. -/
def fill2 (G : GroupData) {H₁ : Type} (φ : H₁ → G.carrier)
    (w : List (Bool × H₁)) : Chain (BarTuple G 2) :=
  fill2Aux G φ G.one w

/-- Closed-form evaluation of a 2-cocycle `\omega` on a 2-handle attaching word `w`. -/
def pullback2Handle (G : GroupData) (A : AbGroupData) {H₁ : Type}
    (φ : H₁ → G.carrier) (ω : BarTuple G 2 → A.carrier)
    (w : List (Bool × H₁)) : A.carrier :=
  evalChain A ω (fill2 G φ w)

/-- The cyclic group `\mathbb{Z}/2\mathbb{Z}` (embedded in `U(1)` as `\{\pm 1\}`). -/
def z2AbGroup : AbGroupData where
  carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl

/-- The Klein four-group `V_4 = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}`. -/
def v4Group : GroupData where
  carrier := Bool × Bool
  one := (false, false)
  mul := fun x y => (xor x.1 y.1, xor x.2 y.2)
  inv := id
  mul_assoc := by
    intro a b c; cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 =>
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul := by intro a; cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
  mul_one := by intro a; cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
  mul_left_inv := by intro a; cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
  mul_right_inv := by intro a; cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl

/-- Attaching word `a b a^{-1} b^{-1}` of the 2-handle on the 2-torus `T^2`. -/
def torusWord : List (Bool × Bool) :=
  [(true, false), (true, true), (false, false), (false, true)]

/-- Standard handle decomposition of the 2-torus `T^2` (one 0-handle, two 1-handles, one 2-handle). -/
def torusHandleComplex : HandleComplex where
  cell
    | 0 => Unit
    | 1 => Bool
    | 2 => Unit
    | _ + 3 => Empty
  bdry
    | 0, _ => []
    | 1, _ => wordToChain torusWord
    | _ + 2, c => Empty.elim c
  bdry_sq := by
    intro k c
    cases k with
    | zero =>
        intro A α
        rfl
    | succ k' =>
        exact Empty.elim c

/-- Flat 1-handle assignment `\phi : \pi_1(T^2) \to V_4` sending `a \mapsto (1,0)`, `b \mapsto (0,1)`. -/
def torusPhi : Bool → v4Group.carrier :=
  fun b => if b then (false, true) else (true, false)

/-- Standard cup-product 2-cocycle `\omega((x_1, y_1), (x_2, y_2)) = x_1 y_2` on `V_4`. -/
def v4CupCocycle : BarTuple v4Group 2 → z2AbGroup.carrier :=
  fun t => (t ⟨0, by decide⟩).1 && (t ⟨1, by decide⟩).2

/--
Main theorem for mo-297983:
Concrete cellular/handle-decomposition pullback of group cohomology `H^n(G, A)`
along `\phi \circ c : M \to BG`.

1. Functoriality on Morse/cellular cohomology in every degree `k`:
   pulling back along any cellular lift `f : BarChainMap M G` maps group
   cocycles to Morse cocycles and group coboundaries to Morse coboundaries.
2. Homotopy invariance: any two chain-homotopic lifts `f, f'` pull back every
   group `(k+1)`-cocycle to cohomologous Morse cocycles.
3. Explicit 2-handle filling formula: for any flat 1-handle assignment
   `\phi : H_1 \to G` and attaching word `w` with trivial holonomy, `fill2`
   fills `f_1(\partial_2^M d)` in `C_2(BG)` and evaluates coboundaries directly
   along the 1-handle boundary.
4. Non-vacuous Dijkgraaf-Witten witness on the 2-torus `T^2` with `G = V_4`
   and `A = \mathbb{Z}/2`, producing a provably non-trivial pulled-back class
   in `H^2(T^2, \mathbb{Z}/2)`.
-/
theorem main :
    (∀ (M : HandleComplex) (G : GroupData) (A : AbGroupData)
        (f : BarChainMap M G) (k : Nat),
      (∀ ω : BarTuple G k → A.carrier,
        IsGroupCocycle G A k ω →
        IsMorseCocycle M A k (pullbackCochain A f k ω)) ∧
      (∀ ω : BarTuple G (k + 1) → A.carrier,
        IsGroupCoboundary G A k ω →
        IsMorseCoboundary M A k (pullbackCochain A f (k + 1) ω))) ∧
    (∀ (M : HandleComplex) (G : GroupData) (A : AbGroupData)
        (f f' : BarChainMap M G) (_s : BarChainHomotopy f f')
        (k : Nat) (ω : BarTuple G (k + 1) → A.carrier),
      IsGroupCocycle G A (k + 1) ω →
      IsMorseCoboundary M A k
        (fun c => A.add (pullbackCochain A f' (k + 1) ω c)
                        (A.neg (pullbackCochain A f (k + 1) ω c)))) ∧
    (∀ (G : GroupData) (H₁ : Type) (φ : H₁ → G.carrier) (w : List (Bool × H₁)),
      wordHolonomy G φ w = G.one →
      ChainEq (chainBind (barBoundary G 1) (fill2 G φ w))
              (chainBind (fun e => [(1, single1 (φ e))]) (wordToChain w)) ∧
      (∀ (A : AbGroupData) (η : BarTuple G 1 → A.carrier),
        pullback2Handle G A φ (barCoboundary G A 1 η) w =
          evalChain A (fun e => η (single1 (φ e))) (wordToChain w))) ∧
    (wordHolonomy v4Group torusPhi torusWord = v4Group.one ∧
      IsGroupCocycle v4Group z2AbGroup 2 v4CupCocycle ∧
      ∃ f : BarChainMap torusHandleComplex v4Group,
        (∀ e : Bool, f.map 1 e = [(1, single1 (torusPhi e))]) ∧
        pullbackCochain z2AbGroup f 2 v4CupCocycle () = true ∧
        ¬ IsMorseCoboundary torusHandleComplex z2AbGroup 1
            (pullbackCochain z2AbGroup f 2 v4CupCocycle)) := by
  sorry

end OMA.S_mo_297983
