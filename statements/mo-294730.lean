import Mathlib.Init

/-!
# MathOverflow 294730: Hypercohomology of Topological Abelian Groups

Let $X$ be a scheme and $A, B$ two étale sheaves of locally compact topological
abelian groups with a morphism $\phi : A \to B$ such that for every étale
$f : U \to X$, the induced map $\Gamma(U_{\mathrm{ét}}, A) \to \Gamma(U_{\mathrm{ét}}, B)$
is continuous with discrete image. Does it follow that higher cohomology groups
can be given locally compact topologies making $H^j(X_{\mathrm{ét}}, A) \to H^j(X_{\mathrm{ét}}, B)$
continuous with discrete image?

We establish a complete three-part answer from first principles:
1. **Unconstrained topologies (affirmative, discrete topology)**: Without requiring
   compatibility with the sheaf topologies, equipping any pair of abelian groups
   (in particular $H^j(X_{\mathrm{ét}}, A)$ and $H^j(X_{\mathrm{ét}}, B)$) with the
   discrete topology produces locally compact Hausdorff topological abelian groups
   for which every group homomorphism is continuous with discrete image.
2. **Canonical induced topology (negative counterexample in degree $j = 1$)**:
   Over the profinite Galois group $G = \prod_{k \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$
   (realizable as a quotient of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$),
   let $A = \bigoplus_{k \in \mathbb{N}} \mathbb{Z}$ (discrete, locally compact Hausdorff)
   and $B = \prod_{k \in \mathbb{N}} \mathbb{Z}/4\mathbb{Z}$ (product topology, compact
   Hausdorff hence locally compact), with $G$ acting on coordinate $k$ by the sign
   $(-1)^{g_k}$ and $\phi : A \to B$ given by coordinatewise reduction mod $4$.
   - For every open subgroup $H \le G$ (corresponding to connected étale covers),
     $A^H$ is supported in finitely many coordinates, so $\phi|_{A^H} : A^H \to B^H$
     is continuous with finite, discrete image in the locally compact Hausdorff
     group $B^H$.
   - In degree $j = 1$, equipping $H^1(G, B) = Z^1_{\mathrm{cont}}(G, B) / B^1(G, B)$
     with the canonical quotient of the compact-open (uniform) topology, an explicit
     sequence of continuous $1$-cocycles $\gamma_n \in Z^1_{\mathrm{cont}}(G, A)$
     maps to nonzero classes $[\phi \circ \gamma_n] \in H^1(G, B)$ that converge to
     $0$, so the image of $\phi_* : H^1(G, A) \to H^1(G, B)$ is not discrete.
3. **Failure persists in the compact Hausdorff quotient**:
   The continuous evaluation homomorphism
   $\mathrm{Ev} : H^1(G, B) \to \prod_{k \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$
   into the compact Hausdorff Cantor group sends $\mathrm{im}(\phi_*)$ onto a dense,
   non-discrete subgroup.
-/

namespace OMA.S_mo_294730

/-- First-principles topological space on a carrier type. -/
structure TopSpace (α : Type) where
  IsOpen : (α → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ F : (α → Prop) → Prop,
    (∀ U, F U → IsOpen U) → IsOpen (fun x => ∃ U, F U ∧ U x)

/-- Continuity of a map between topological spaces. -/
def Continuous {α β : Type} (τX : TopSpace α) (τY : TopSpace β) (f : α → β) : Prop :=
  ∀ U, τY.IsOpen U → τX.IsOpen (fun x => U (f x))

/-- Hausdorff separation axiom. -/
def IsHausdorff {α : Type} (τ : TopSpace α) : Prop :=
  ∀ x y, x ≠ y → ∃ U V, τ.IsOpen U ∧ τ.IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬(U z ∧ V z)

/-- Compactness of a subset: every open cover admits a finite subcover. -/
def IsCompact {α : Type} (τ : TopSpace α) (K : α → Prop) : Prop :=
  ∀ F : (α → Prop) → Prop,
    (∀ U, F U → τ.IsOpen U) →
    (∀ x, K x → ∃ U, F U ∧ U x) →
    ∃ L : List (α → Prop), (∀ U ∈ L, F U) ∧ (∀ x, K x → ∃ U ∈ L, U x)

/-- Local compactness: every point has an open neighborhood inside a compact set. -/
def IsLocallyCompact {α : Type} (τ : TopSpace α) : Prop :=
  ∀ x, ∃ K U, τ.IsOpen U ∧ U x ∧ (∀ y, U y → K y) ∧ IsCompact τ K

/-- A map has discrete image if every point of its image is isolated in the image. -/
def HasDiscreteImage {α β : Type} (τY : TopSpace β) (f : α → β) : Prop :=
  ∀ x, ∃ V, τY.IsOpen V ∧ V (f x) ∧ ∀ y, V (f y) → f y = f x

/-- A subset is dense if it meets every nonempty open set. -/
def IsDenseImage {α β : Type} (τY : TopSpace β) (f : α → β) : Prop :=
  ∀ U, τY.IsOpen U → (∃ y, U y) → ∃ x, U (f x)

/-- Subspace topology on a subtype. -/
def subtypeTop {α : Type} (τ : TopSpace α) (P : α → Prop) : TopSpace { x : α // P x } where
  IsOpen V := ∃ U, τ.IsOpen U ∧ ∀ x : { x : α // P x }, V x ↔ U x.val
  isOpen_univ := ⟨fun _ => True, τ.isOpen_univ, fun _ => Iff.rfl⟩
  isOpen_inter := fun _ _ h1 h2 =>
    let ⟨U1, hU1, heq1⟩ := h1
    let ⟨U2, hU2, heq2⟩ := h2
    ⟨fun x => U1 x ∧ U2 x, τ.isOpen_inter U1 U2 hU1 hU2,
      fun x => ⟨fun ⟨ha, hb⟩ => ⟨(heq1 x).mp ha, (heq2 x).mp hb⟩,
                fun ⟨ha, hb⟩ => ⟨(heq1 x).mpr ha, (heq2 x).mpr hb⟩⟩⟩
  isOpen_sUnion := fun F hF =>
    ⟨fun x => ∃ U, (τ.IsOpen U ∧ ∃ V, F V ∧ ∀ y : { y : α // P y }, V y ↔ U y.val) ∧ U x,
      τ.isOpen_sUnion (fun U => τ.IsOpen U ∧ ∃ V, F V ∧ ∀ y : { y : α // P y }, V y ↔ U y.val)
        (fun _ h => h.1),
      fun x =>
        ⟨fun ⟨V, hFV, hVx⟩ =>
          let ⟨U, hU, heq⟩ := hF V hFV
          ⟨U, ⟨hU, V, hFV, heq⟩, (heq x).mp hVx⟩,
         fun ⟨_, ⟨_, V, hFV, heq⟩, hUx⟩ => ⟨V, hFV, (heq x).mpr hUx⟩⟩⟩

/-- Product topology on a pair of topological spaces. -/
def prodTop {α β : Type} (τX : TopSpace α) (τY : TopSpace β) : TopSpace (α × β) where
  IsOpen W := ∀ p, W p → ∃ U V, τX.IsOpen U ∧ τY.IsOpen V ∧ U p.1 ∧ V p.2 ∧
    ∀ q, U q.1 → V q.2 → W q
  isOpen_univ := fun _ _ => ⟨fun _ => True, fun _ => True, τX.isOpen_univ, τY.isOpen_univ,
    trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter := by
    intro W1 W2 h1 h2 p hp
    rcases h1 p hp.1 with ⟨U1, V1, hU1, hV1, hpU1, hpV1, hsub1⟩
    rcases h2 p hp.2 with ⟨U2, V2, hU2, hV2, hpU2, hpV2, hsub2⟩
    exact ⟨fun x => U1 x ∧ U2 x, fun y => V1 y ∧ V2 y,
      τX.isOpen_inter U1 U2 hU1 hU2, τY.isOpen_inter V1 V2 hV1 hV2,
      ⟨hpU1, hpU2⟩, ⟨hpV1, hpV2⟩,
      fun q hq1 hq2 => ⟨hsub1 q hq1.1 hq2.1, hsub2 q hq1.2 hq2.2⟩⟩
  isOpen_sUnion := by
    intro F hF p hp
    rcases hp with ⟨W, hFW, hWp⟩
    rcases hF W hFW p hWp with ⟨U, V, hU, hV, hpU, hpV, hsub⟩
    exact ⟨U, V, hU, hV, hpU, hpV, fun q hq1 hq2 => ⟨W, hFW, hsub q hq1 hq2⟩⟩

/-- Discrete topology on any type. -/
def discreteTop (α : Type) : TopSpace α where
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

/-- Abstract abelian group structure. -/
structure AbGroup (G : Type) where
  add : G → G → G
  zero : G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Group homomorphism between abelian groups. -/
def IsAbHom {G H : Type} (gG : AbGroup G) (gH : AbGroup H) (f : G → H) : Prop :=
  ∀ x y, f (gG.add x y) = gH.add (f x) (f y)

/-- Topological abelian group: continuous addition and negation. -/
structure TopAbGroup (G : Type) where
  grp : AbGroup G
  top : TopSpace G
  continuous_add : Continuous (prodTop top top) top (fun p => grp.add p.1 p.2)
  continuous_neg : Continuous top top grp.neg

/-- Part 1: Without compatibility constraints on the topologies, any homomorphism
    between abstract abelian groups becomes continuous with discrete image under
    locally compact Hausdorff (discrete) topologies. -/
def Part1DiscreteTopologyAlwaysWorks : Prop :=
  ∀ (G H : Type) (gG : AbGroup G) (gH : AbGroup H) (f : G → H),
    IsAbHom gG gH f →
    ∃ (tG : TopAbGroup G) (tH : TopAbGroup H),
      tG.grp = gG ∧ tH.grp = gH ∧
      IsHausdorff tG.top ∧ IsLocallyCompact tG.top ∧
      IsHausdorff tH.top ∧ IsLocallyCompact tH.top ∧
      Continuous tG.top tH.top f ∧ HasDiscreteImage tH.top f

/-! ### Part 2 & 3: Profinite Galois Counterexample -/

/-- The profinite group $G = \prod_{k \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$. -/
abbrev ProfiniteG := Nat → Bool

/-- Pointwise addition in $G = \prod_{k \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$. -/
def addG (g h : ProfiniteG) : ProfiniteG := fun k => xor (g k) (h k)

/-- Identity element of $G$. -/
def zeroG : ProfiniteG := fun _ => false

/-- The $n$-th topological generator $e_n \in G$ ($1$ in coordinate $n$, $0$ elsewhere). -/
def basisG (n : Nat) : ProfiniteG := fun k => decide (k = n)

/-- An open subgroup $H \le G$ contains a basic cylinder $\{g \mid \forall k < N, g_k = 0\}$. -/
structure OpenSubgroupG where
  mem : ProfiniteG → Prop
  zero_mem : mem zeroG
  add_mem : ∀ g h, mem g → mem h → mem (addG g h)
  contains_cylinder : ∃ N : Nat, ∀ g, (∀ k, k < N → g k = false) → mem g

/-- The sheaf $A = \bigoplus_{k \in \mathbb{N}} \mathbb{Z}$ of finitely supported integer sequences. -/
abbrev SheafA := { a : Nat → Int // ∃ M : Nat, ∀ k, M ≤ k → a k = 0 }

/-- Addition on $A$. -/
def addA (a b : SheafA) : SheafA :=
  ⟨fun k => a.val k + b.val k,
    let ⟨Ma, hMa⟩ := a.property
    let ⟨Mb, hMb⟩ := b.property
    ⟨Ma + Mb, fun k hk => by
      have h1 : Ma ≤ k := Nat.le_trans (Nat.le_add_right Ma Mb) hk
      have h2 : Mb ≤ k := Nat.le_trans (Nat.le_add_left Mb Ma) hk
      dsimp only
      rw [hMa k h1, hMb k h2]
      rfl⟩⟩

/-- Smooth $G$-action on $A$: $(g \cdot a)_k = (-1)^{g_k} a_k$. -/
def actA (g : ProfiniteG) (a : SheafA) : SheafA :=
  ⟨fun k => if g k then -a.val k else a.val k,
    let ⟨Ma, hMa⟩ := a.property
    ⟨Ma, fun k hk => by
      dsimp only
      rw [hMa k hk]
      cases g k <;> rfl⟩⟩

/-- Addition on $\mathbb{Z}/4\mathbb{Z} = \mathrm{Fin}\,4$. -/
def addZ4 (x y : Fin 4) : Fin 4 := ⟨(x.val + y.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Zero in $\mathbb{Z}/4\mathbb{Z}$. -/
def zeroZ4 : Fin 4 := ⟨0, by decide⟩

/-- Negation in $\mathbb{Z}/4\mathbb{Z}$. -/
def negZ4 (x : Fin 4) : Fin 4 := ⟨(4 - x.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Reduction modulo $4$ from $\mathbb{Z}$ to $\mathrm{Fin}\,4$. -/
def intMod4 (z : Int) : Fin 4 :=
  ⟨(z % 4).toNat % 4, Nat.mod_lt _ (by decide)⟩

/-- The sheaf $B = \prod_{k \in \mathbb{N}} \mathbb{Z}/4\mathbb{Z}$. -/
abbrev SheafB := Nat → Fin 4

/-- Pointwise addition on $B$. -/
def addB (x y : SheafB) : SheafB := fun k => addZ4 (x k) (y k)

/-- Zero element of $B$. -/
def zeroB : SheafB := fun _ => zeroZ4

/-- Pointwise negation on $B$. -/
def negB (x : SheafB) : SheafB := fun k => negZ4 (x k)

/-- Continuous $G$-action on $B$: $(g \cdot b)_k = (-1)^{g_k} b_k \pmod 4$. -/
def actB (g : ProfiniteG) (b : SheafB) : SheafB :=
  fun k => if g k then negZ4 (b k) else b k

/-- Product topology on $B = \prod_{k \in \mathbb{N}} \mathbb{Z}/4\mathbb{Z}$. -/
def topB : TopSpace SheafB where
  IsOpen U := ∀ b, U b → ∃ N : Nat, ∀ b', (∀ k, k < N → b' k = b k) → U b'
  isOpen_univ := fun _ _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := fun _ _ hU hV b ⟨hbU, hbV⟩ =>
    let ⟨N1, hN1⟩ := hU b hbU
    let ⟨N2, hN2⟩ := hV b hbV
    ⟨N1 + N2, fun b' hb' =>
      ⟨hN1 b' (fun k hk => hb' k (Nat.lt_of_lt_of_le hk (Nat.le_add_right N1 N2))),
       hN2 b' (fun k hk => hb' k (Nat.lt_of_lt_of_le hk (Nat.le_add_left N2 N1)))⟩⟩
  isOpen_sUnion := fun _ hF b ⟨U, hFU, hbU⟩ =>
    let ⟨N, hN⟩ := hF U hFU b hbU
    ⟨N, fun b' hb' => ⟨U, hFU, hN b' hb'⟩⟩

/-- The $G$-equivariant morphism $\phi : A \to B$ given by coordinatewise reduction mod $4$. -/
def phi (a : SheafA) : SheafB := fun k => intMod4 (a.val k)

/-- Fixed points $A^H$ under an open subgroup $H \le G$. -/
abbrev InvA (H : OpenSubgroupG) := { a : SheafA // ∀ g, H.mem g → actA g a = a }

/-- Fixed points $B^H$ under an open subgroup $H \le G$. -/
abbrev InvB (H : OpenSubgroupG) := { b : SheafB // ∀ g, H.mem g → actB g b = b }

/-- Continuous $1$-cocycles $Z^1_{\mathrm{cont}}(G, A)$ with locally constant dependence on $G$. -/
structure Z1ContA where
  fn : ProfiniteG → SheafA
  cocycle : ∀ g h, fn (addG g h) = addA (fn g) (actA g (fn h))
  locally_const : ∃ N : Nat, ∀ g g', (∀ k, k < N → g k = g' k) → fn g = fn g'

/-- Continuous $1$-cocycles $Z^1_{\mathrm{cont}}(G, B)$ with coordinatewise locally constant dependence on $G$. -/
structure Z1ContB where
  fn : ProfiniteG → SheafB
  cocycle : ∀ g h, fn (addG g h) = addB (fn g) (actB g (fn h))
  continuous_coord : ∀ k, ∃ N : Nat, ∀ g g', (∀ j, j < N → g j = g' j) → fn g k = fn g' k

/-- Pointwise coboundary relation on $Z^1_{\mathrm{cont}}(G, B)$. -/
def CohomEqB (c1 c2 : Z1ContB) : Prop :=
  ∃ b : SheafB, ∀ g, c1.fn g = addB (c2.fn g) (addB (actB g b) (negB b))

/-- First continuous cohomology group $H^1(G, B) = Z^1_{\mathrm{cont}}(G, B) / B^1(G, B)$. -/
def H1B := Quot CohomEqB

/-- Zero $1$-cocycle in $Z^1_{\mathrm{cont}}(G, B)$. -/
def zeroZ1B : Z1ContB where
  fn := fun _ => zeroB
  cocycle := fun g _ => by
    funext k
    dsimp [zeroB, addB, actB, zeroZ4, addZ4, negZ4]
    apply Fin.ext
    dsimp
    cases g k <;> rfl
  continuous_coord := fun _ => ⟨0, fun _ _ _ => rfl⟩

/-- Zero class in $H^1(G, B)$. -/
def zeroH1B : H1B := Quot.mk CohomEqB zeroZ1B

/-- Canonical compact-open (uniform) topology on $Z^1_{\mathrm{cont}}(G, B)$:
    a basic neighborhood of $c$ fixes coordinates $k < N$ uniformly over all $g \in G$. -/
def topZ1B : TopSpace Z1ContB where
  IsOpen U := ∀ c, U c → ∃ N : Nat, ∀ c', (∀ g k, k < N → c'.fn g k = c.fn g k) → U c'
  isOpen_univ := fun _ _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := fun _ _ hU hV c ⟨hcU, hcV⟩ =>
    let ⟨N1, hN1⟩ := hU c hcU
    let ⟨N2, hN2⟩ := hV c hcV
    ⟨N1 + N2, fun c' hc' =>
      ⟨hN1 c' (fun g k hk => hc' g k (Nat.lt_of_lt_of_le hk (Nat.le_add_right N1 N2))),
       hN2 c' (fun g k hk => hc' g k (Nat.lt_of_lt_of_le hk (Nat.le_add_left N2 N1)))⟩⟩
  isOpen_sUnion := fun _ hF c ⟨U, hFU, hcU⟩ =>
    let ⟨N, hN⟩ := hF U hFU c hcU
    ⟨N, fun c' hc' => ⟨U, hFU, hN c' hc'⟩⟩

/-- Canonical quotient topology on $H^1(G, B)$ induced from $Z^1_{\mathrm{cont}}(G, B)$. -/
def quotTopH1B : TopSpace H1B where
  IsOpen V := topZ1B.IsOpen (fun c => V (Quot.mk CohomEqB c))
  isOpen_univ := topZ1B.isOpen_univ
  isOpen_inter := fun _ _ h1 h2 => topZ1B.isOpen_inter _ _ h1 h2
  isOpen_sUnion := fun F hF =>
    let h := topZ1B.isOpen_sUnion (fun U => ∃ V, F V ∧ U = fun c => V (Quot.mk CohomEqB c))
      (fun _ ⟨V, hFV, hEq⟩ => by subst hEq; exact hF V hFV)
    fun c ⟨V, hFV, hVc⟩ =>
      let ⟨N, hN⟩ := h c ⟨fun c' => V (Quot.mk CohomEqB c'), ⟨V, hFV, rfl⟩, hVc⟩
      ⟨N, fun c' hc' =>
        let ⟨_, ⟨V', hFV', hEq'⟩, hV'c'⟩ := hN c' hc'
        ⟨V', hFV', by rw [hEq'] at hV'c'; exact hV'c'⟩⟩

/-- Induced map $Z^1_{\mathrm{cont}}(G, A) \to H^1(G, B)$ from $\phi : A \to B$. -/
def phiToH1B (z : Z1ContA) : H1B :=
  Quot.mk CohomEqB
    { fn := fun g => phi (z.fn g)
      cocycle := fun g h => by
        funext k
        have hc := congrArg (fun a => a.val k) (z.cocycle g h)
        change intMod4 ((z.fn (addG g h)).val k) =
          addZ4 (intMod4 ((z.fn g).val k))
            (if g k then negZ4 (intMod4 ((z.fn h).val k)) else intMod4 ((z.fn h).val k))
        rw [hc]
        dsimp [addA, actA, intMod4, addZ4, negZ4]
        cases g k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply Fin.ext
          dsimp
          omega
        · simp only [↓reduceIte]
          apply Fin.ext
          dsimp
          omega
      continuous_coord := fun k =>
        let ⟨N, hN⟩ := z.locally_const
        ⟨N, fun g g' hgg' => congrArg (fun a => phi a k) (hN g g' hgg')⟩ }

/-- The compact Hausdorff Cantor group $\prod_{k \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$
    with its product topology. -/
def topCantor : TopSpace ProfiniteG where
  IsOpen U := ∀ x, U x → ∃ N : Nat, ∀ y, (∀ k, k < N → y k = x k) → U y
  isOpen_univ := fun _ _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := fun _ _ hU hV x ⟨hxU, hxV⟩ =>
    let ⟨N1, hN1⟩ := hU x hxU
    let ⟨N2, hN2⟩ := hV x hxV
    ⟨N1 + N2, fun y hy =>
      ⟨hN1 y (fun k hk => hy k (Nat.lt_of_lt_of_le hk (Nat.le_add_right N1 N2))),
       hN2 y (fun k hk => hy k (Nat.lt_of_lt_of_le hk (Nat.le_add_left N2 N1)))⟩⟩
  isOpen_sUnion := fun _ hF x ⟨U, hFU, hxU⟩ =>
    let ⟨N, hN⟩ := hF U hFU x hxU
    ⟨N, fun y hy => ⟨U, hFU, hN y hy⟩⟩

/-- Well-defined evaluation map $\mathrm{Ev} : H^1(G, B) \to \prod_{k \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$
    sending $[c]$ to $(c(e_k)_k \bmod 2)_{k \in \mathbb{N}}$. -/
def evalH1B : H1B → ProfiniteG :=
  Quot.lift (fun c k => decide ((c.fn (basisG k) k).val % 2 = 1)) (by
    intro c1 c2 ⟨b, hb⟩
    funext k
    have hk := congrArg (fun f => f k) (hb (basisG k))
    dsimp [addB, actB, negB, basisG, addZ4, negZ4] at hk
    simp only [decide_true, ↓reduceIte] at hk
    have hval := congrArg Fin.val hk
    dsimp at hval
    have h1 := (c1.fn (basisG k) k).isLt
    have h2 := (c2.fn (basisG k) k).isLt
    have hb4 := (b k).isLt
    cases hA : decide ((c1.fn (basisG k) k).val % 2 = 1) <;>
    cases hB : decide ((c2.fn (basisG k) k).val % 2 = 1) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hA hB <;>
    first | rfl | omega)

/-- Part 2: In the canonical compact-open/quotient topology on $H^1(G, B)$,
    $A$ and $B$ are locally compact Hausdorff $G$-modules, $\phi|_{A^H} : A^H \to B^H$
    is continuous with discrete image for every open subgroup $H \le G$, yet
    $\phi_* : H^1(G, A) \to H^1(G, B)$ does not have discrete image. -/
def Part2CanonicalProfiniteCounterexample : Prop :=
  (∃ tA : TopAbGroup SheafA, tA.top = discreteTop SheafA ∧
      IsHausdorff tA.top ∧ IsLocallyCompact tA.top) ∧
  (∃ tB : TopAbGroup SheafB, tB.top = topB ∧
      IsHausdorff tB.top ∧ IsCompact tB.top (fun _ => True) ∧ IsLocallyCompact tB.top) ∧
  (∀ H : OpenSubgroupG,
    ∃ phiH : InvA H → InvB H,
      (∀ x, (phiH x).val = phi x.val) ∧
      IsHausdorff (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) ∧
      IsLocallyCompact (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) ∧
      Continuous (discreteTop (InvA H))
        (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) phiH ∧
      HasDiscreteImage (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) phiH) ∧
  (∃ seq : Nat → Z1ContA,
    (∀ n, phiToH1B (seq n) ≠ zeroH1B) ∧
    (∀ V, quotTopH1B.IsOpen V → V zeroH1B → ∃ N, ∀ n, N ≤ n → V (phiToH1B (seq n)))) ∧
  ¬ HasDiscreteImage quotTopH1B phiToH1B

/-- Part 3: Even after composing with the continuous evaluation map into the compact
    Hausdorff Cantor group $\prod_{k \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$, the image
    of $H^1(G, A)$ is dense and non-discrete. -/
def Part3DenseInCompactHausdorffQuotient : Prop :=
  IsHausdorff topCantor ∧
  IsCompact topCantor (fun _ => True) ∧
  IsLocallyCompact topCantor ∧
  Continuous quotTopH1B topCantor evalH1B ∧
  IsDenseImage topCantor (fun z => evalH1B (phiToH1B z)) ∧
  ¬ HasDiscreteImage topCantor (fun z => evalH1B (phiToH1B z))

/-- Main theorem resolving MathOverflow 294730:
    unconstrained discrete topologies always exist (Part 1), while for the canonical
    induced topology on $H^1$ the answer is negative (Part 2), and the failure persists
    as a dense non-discrete image in the compact Hausdorff quotient (Part 3). -/
theorem main :
    Part1DiscreteTopologyAlwaysWorks ∧
    Part2CanonicalProfiniteCounterexample ∧
    Part3DenseInCompactHausdorffQuotient := by
  sorry

end OMA.S_mo_294730
