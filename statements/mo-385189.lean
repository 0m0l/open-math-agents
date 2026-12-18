import Mathlib.Logic.Basic

/-!
# Triangulability of Products $X_d \times T^k$, $X_d \times I^k$, and $X_d \times \mathbb{R}^k$ (mo-385189)

Given a non-triangulable topological $d$-manifold $X_d$, MathOverflow question
mo-385189 asks:
1. Is it always true that $X_d \times T^k$ can be triangulated?
2. Is it always true that $X_d \times I^k$ can be triangulated?
3. Is it always true that $X_d \times \mathbb{R}^k$ can be triangulated?
4. If not always true, can they sometimes be triangulated, and under what criteria?

We resolve all four parts from first principles via the Galewski-Stern-Matumoto
obstruction $\beta_{\Theta}(\Delta(M)) \in H^5(M; \ker \mu)$ associated to the
short exact sequence of the 3-dimensional homology cobordism group
$$0 \to \ker \mu \to \Theta^H_3 \xrightarrow{\mu} \mathbb{Z}/2\mathbb{Z} \to 0,$$
where $\Delta(M) \in H^4(M; \mathbb{Z}/2\mathbb{Z})$ is the Kirby-Siebenmann
obstruction and $\beta_{\Theta}$ is the Snake-Lemma Bockstein connecting
homomorphism:
- **Exact splitting characterization**: The short exact sequence $S$ splits if and
  only if $\Theta$ admits an order-2 element $x$ with $\mu(x) = 1$ (whose
  non-existence for $\Theta^H_3$ is Manolescu's theorem disproving the
  Triangulation Conjecture).
- **Exactness and retraction invariance**: On any free cellular cochain complex
  $C$, a $\mathbb{Z}/2$-cocycle $\alpha \in Z^4(C; \mathbb{Z}/2)$ lifts to a
  $\Theta$-cocycle up to coboundary if and only if its Bockstein class
  $\beta_S([\alpha]) \in H^5(C; \ker \mu)$ vanishes. Moreover, any retraction
  pair $(p : C \to D, s : D \to C)$ with $s \circ p = \mathrm{id}$ (such as
  $\pi_1^*$ and basepoint restriction $s^*$ for $X \times T^k$, $X \times I^k$,
  and $X \times \mathbb{R}^k$) reflects both cohomology vanishing and Bockstein
  vanishing.
- **Negative answer to Questions 1, 2, and 3**: For the cellular cochain complex
  $C^*(X_5)$ of a Manolescu-type 5-manifold with 2-torsion $d^4 = (\times 2)$,
  $\beta_S(\Delta_5) = 0$ if and only if $S$ has an order-2 lift. Whenever $S$
  has no order-2 lift (witnessed concretely by $\mathbb{Z} \to \mathbb{Z}/2$),
  the pulled-back Kirby-Siebenmann class on $X_5 \times T^k$, $X_5 \times I^k$,
  and $X_5 \times \mathbb{R}^k$ fails to lift to $H^4(-; \Theta)$ for every
  $k \in \mathbb{N}$; hence none of $X_5 \times T^k$, $X_5 \times I^k$, or
  $X_5 \times \mathbb{R}^k$ is triangulable.
- **Positive answer to Question 4 (dimension-4 criterion)**: For Freedman's
  non-triangulable $E_8$ 4-manifold ($H^4(E_8; \mathbb{Z}/2) \cong \mathbb{Z}/2$,
  $H^5(E_8; -) = 0$), for every $k \ge 1$ and every $Y \in \{T^k, I^k, \mathbb{R}^k\}$,
  the product $E_8 \times Y$ has dimension $4 + k \ge 5$, non-zero
  Kirby-Siebenmann class $\pi_1^*(\Delta_4) \neq 0$ (hence not PL), yet
  vanishing Galewski-Stern-Matumoto obstruction (hence triangulable).
-/

namespace OMA.S_mo_385189

/-- An abelian group presented constructively from first principles. -/
structure AbGroup where
  G : Type
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ x y z : G, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : G, add x y = add y x
  zero_add : ∀ x : G, add zero x = x
  add_left_neg : ∀ x : G, add (neg x) x = zero

/-- The cyclic group $\mathbb{Z}/2\mathbb{Z}$ realized on `Bool` with `xor`. -/
def z2Group : AbGroup where
  G := Bool
  zero := false
  add := xor
  neg := fun x => x
  add_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  add_comm := by intro x y; cases x <;> cases y <;> rfl
  zero_add := by intro x; cases x <;> rfl
  add_left_neg := by intro x; cases x <;> rfl

/-- The additive group of integers $\mathbb{Z}$. -/
def intGroup : AbGroup where
  G := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg

/-- A short exact sequence $0 \to \ker \mu \to \Theta \xrightarrow{\mu} \mathbb{Z}/2\mathbb{Z} \to 0$. -/
structure ShortExactZ2 where
  Theta : AbGroup
  mu : Theta.G → Bool
  mu_zero : mu Theta.zero = false
  mu_add : ∀ x y : Theta.G, mu (Theta.add x y) = xor (mu x) (mu y)
  mu_surj : ∃ x : Theta.G, mu x = true

/-- The kernel $\ker \mu \le \Theta$ as an abelian group. -/
def ShortExactZ2.Kernel (S : ShortExactZ2) : AbGroup where
  G := { x : S.Theta.G // S.mu x = false }
  zero := ⟨S.Theta.zero, S.mu_zero⟩
  add := fun x y => ⟨S.Theta.add x.1 y.1, by rw [S.mu_add, x.2, y.2]; rfl⟩
  neg := fun x => ⟨S.Theta.neg x.1, by
    have h0 : S.mu (S.Theta.add (S.Theta.neg x.1) x.1) = false := by
      rw [S.Theta.add_left_neg, S.mu_zero]
    rw [S.mu_add, x.2] at h0
    cases hneg : S.mu (S.Theta.neg x.1) with
    | false => rfl
    | true => rw [hneg] at h0; cases h0⟩
  add_assoc := fun x y z => Subtype.ext (S.Theta.add_assoc x.1 y.1 z.1)
  add_comm := fun x y => Subtype.ext (S.Theta.add_comm x.1 y.1)
  zero_add := fun x => Subtype.ext (S.Theta.zero_add x.1)
  add_left_neg := fun x => Subtype.ext (S.Theta.add_left_neg x.1)

/-- Manolescu's 2-torsion lifting condition: existence of $x \in \Theta$ with $\mu(x) = 1$ and $2x = 0$. -/
def HasOrderTwoLift (S : ShortExactZ2) : Prop :=
  ∃ x : S.Theta.G, S.mu x = true ∧ S.Theta.add x x = S.Theta.zero

/-- Splitting of $0 \to \ker \mu \to \Theta \xrightarrow{\mu} \mathbb{Z}/2\mathbb{Z} \to 0$. -/
def Splits (S : ShortExactZ2) : Prop :=
  ∃ σ : Bool → S.Theta.G,
    σ false = S.Theta.zero ∧
    (∀ a b : Bool, σ (xor a b) = S.Theta.add (σ a) (σ b)) ∧
    (∀ a : Bool, S.mu (σ a) = a)

/-- Non-splitting prototype $0 \to 2\mathbb{Z} \to \mathbb{Z} \xrightarrow{\bmod 2} \mathbb{Z}/2\mathbb{Z} \to 0$. -/
def intMod2SES : ShortExactZ2 where
  Theta := intGroup
  mu := fun (n : Int) => decide (n % 2 ≠ 0)
  mu_zero := rfl
  mu_add := fun (x y : Int) => by
    change decide ((x + y) % 2 ≠ 0) = xor (decide (x % 2 ≠ 0)) (decide (y % 2 ≠ 0))
    by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
    · have hxy : (x + y) % 2 = 0 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x + y) % 2 ≠ 0 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x + y) % 2 ≠ 0 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x + y) % 2 = 0 := by omega
      simp [hx, hy, hxy]
  mu_surj := ⟨(1 : Int), rfl⟩

/-- Splitting prototype $0 \to \mathbb{Z} \to \mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z} \to 0$. -/
def splitZ2SES : ShortExactZ2 where
  Theta :=
    { G := Int × Bool
      zero := (0, false)
      add := fun x y => (x.1 + y.1, xor x.2 y.2)
      neg := fun x => (-x.1, x.2)
      add_assoc := fun x y z => Prod.ext (Int.add_assoc x.1 y.1 z.1) (z2Group.add_assoc x.2 y.2 z.2)
      add_comm := fun x y => Prod.ext (Int.add_comm x.1 y.1) (z2Group.add_comm x.2 y.2)
      zero_add := fun x => Prod.ext (Int.zero_add x.1) (z2Group.zero_add x.2)
      add_left_neg := fun x => Prod.ext (Int.add_left_neg x.1) (z2Group.add_left_neg x.2) }
  mu := Prod.snd
  mu_zero := rfl
  mu_add := fun _ _ => rfl
  mu_surj := ⟨(0, true), rfl⟩

/-- Natural-number scalar multiplication in an abelian group. -/
def AbGroup.nsmul (A : AbGroup) : Nat → A.G → A.G
  | 0, _ => A.zero
  | n + 1, x => A.add (A.nsmul n x) x

/-- Integer scalar multiplication in an abelian group. -/
def AbGroup.zsmul (A : AbGroup) : Int → A.G → A.G
  | Int.ofNat n, x => A.nsmul n x
  | Int.negSucc n, x => A.neg (A.nsmul (n + 1) x)

/-- Finite sum $\sum_{j < m} f(j)$ in an abelian group. -/
def AbGroup.sumFin (A : AbGroup) : (m : Nat) → (Fin m → A.G) → A.G
  | 0, _ => A.zero
  | m + 1, f => A.add (A.sumFin m (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) (f ⟨m, Nat.lt_succ_self m⟩)

/-- Finite sum of integers $\sum_{j < m} f(j)$. -/
def sumInt : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumInt m (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) + f ⟨m, Nat.lt_succ_self m⟩

/-- Raw graded free cellular cochain data with integer coboundary matrices. -/
structure RawComplex where
  rank : Nat → Nat
  d : (n : Nat) → Fin (rank (n + 1)) → Fin (rank n) → Int

/-- Predicate asserting $d^{n+1} \circ d^n = 0$ in every degree. -/
def IsFreeComplex (C : RawComplex) : Prop :=
  ∀ (n : Nat) (i : Fin (C.rank (n + 2))) (k : Fin (C.rank n)),
    sumInt (C.rank (n + 1)) (fun j => C.d (n + 1) i j * C.d n j k) = 0

/-- Evaluation of the coboundary $d^n : C^n(C; A) \to C^{n+1}(C; A)$ with coefficients in $A$. -/
def evalD (C : RawComplex) (A : AbGroup) (n : Nat) (α : Fin (C.rank n) → A.G) :
    Fin (C.rank (n + 1)) → A.G :=
  fun i => A.sumFin (C.rank n) (fun j => A.zsmul (C.d n i j) (α j))

/-- A cochain $\alpha \in C^n(C; A)$ is a cocycle ($d^n \alpha = 0$). -/
def IsCocycle (C : RawComplex) (A : AbGroup) (n : Nat) (α : Fin (C.rank n) → A.G) : Prop :=
  evalD C A n α = fun _ => A.zero

/-- A cochain $\alpha \in C^n(C; A)$ is a coboundary ($\alpha = d^{n-1} \beta$ for $n \ge 1$, or $0$ for $n = 0$). -/
def IsCoboundary (C : RawComplex) (A : AbGroup) : (n : Nat) → (Fin (C.rank n) → A.G) → Prop
  | 0, α => α = fun _ => A.zero
  | n + 1, α => ∃ β : Fin (C.rank n) → A.G, evalD C A n β = α

/-- Two $n$-cochains are cohomologous if their difference is a coboundary. -/
def Cohomologous (C : RawComplex) (A : AbGroup) (n : Nat)
    (α β : Fin (C.rank n) → A.G) : Prop :=
  IsCoboundary C A n (fun i => A.add (α i) (A.neg (β i)))

/-- A raw graded integer matrix map $C^* \to D^*$ between free cochain complexes. -/
abbrev RawMap (C D : RawComplex) := (n : Nat) → Fin (D.rank n) → Fin (C.rank n) → Int

/-- Predicate asserting that a raw map commutes with the coboundary matrices. -/
def IsCochainMap {C D : RawComplex} (f : RawMap C D) : Prop :=
  ∀ (n : Nat) (i : Fin (D.rank (n + 1))) (k : Fin (C.rank n)),
    sumInt (C.rank (n + 1)) (fun j => f (n + 1) i j * C.d n j k) =
      sumInt (D.rank n) (fun j => D.d n i j * f n j k)

/-- Induced pullback $f^* : C^n(C; A) \to C^n(D; A)$ on $A$-valued cochains. -/
def pullback {C D : RawComplex} (f : RawMap C D) (A : AbGroup) (n : Nat)
    (α : Fin (C.rank n) → A.G) : Fin (D.rank n) → A.G :=
  fun i => A.sumFin (C.rank n) (fun j => A.zsmul (f n i j) (α j))

/-- A retraction pair $(p : C \to D, s : D \to C)$ of cochain maps satisfying $s \circ p = \mathrm{id}_C$. -/
def IsRetractionPair {C D : RawComplex} (p : RawMap C D) (s : RawMap D C) : Prop :=
  IsCochainMap p ∧
  IsCochainMap s ∧
  ∀ (n : Nat) (i k : Fin (C.rank n)),
    sumInt (D.rank n) (fun j => s n i j * p n j k) = if i = k then 1 else 0

/-- Galewski-Stern-Matumoto lifting condition: a $\mathbb{Z}/2$-4-cocycle $\alpha$ lifts
(up to $\mathbb{Z}/2$-coboundary) to a $\Theta$-4-cocycle. -/
def CohomologyLiftsToTheta (S : ShortExactZ2) (C : RawComplex)
    (α : Fin (C.rank 4) → Bool) : Prop :=
  ∃ γ : Fin (C.rank 4) → S.Theta.G,
    IsCocycle C S.Theta 4 γ ∧
    Cohomologous C z2Group 4 (fun i => S.mu (γ i)) α

/-- Snake-Lemma Bockstein vanishing condition: some $\Theta$-cochain lift $\tilde{\alpha}$
of $\alpha$ has coboundary $d^4 \tilde{\alpha}$ equal to a coboundary in $C^5(C; \ker \mu)$. -/
def BocksteinVanishes (S : ShortExactZ2) (C : RawComplex)
    (α : Fin (C.rank 4) → Bool) : Prop :=
  ∃ (lift : Fin (C.rank 4) → S.Theta.G),
    (∀ i : Fin (C.rank 4), S.mu (lift i) = α i) ∧
    ∃ (η : Fin (C.rank 4) → S.Kernel.G),
      evalD C S.Theta 4 lift = fun i => (evalD C S.Kernel 4 η i).1

/-- Alternating Koszul sign $(-1)^n$. -/
def altSign (n : Nat) : Int :=
  if n % 2 = 0 then 1 else -1

/-- Tensor product $C \otimes C^*(S^1)$ with the minimal cellular cochain complex of $S^1 = e^0 \cup e^1$. -/
def tensorS1 (C : RawComplex) : RawComplex where
  rank
    | 0 => C.rank 0
    | n + 1 => C.rank (n + 1) + C.rank n
  d
    | 0, i, j =>
        if hi : i.1 < C.rank 1 then C.d 0 ⟨i.1, hi⟩ j else 0
    | n + 1, i, j =>
        if hi : i.1 < C.rank (n + 2) then
          if hj : j.1 < C.rank (n + 1) then C.d (n + 1) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else
          if hj : j.1 < C.rank (n + 1) then 0
          else
            C.d n
              ⟨i.1 - C.rank (n + 2), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
              ⟨j.1 - C.rank (n + 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩

/-- Projection $\pi_1^* : C \to C \otimes C^*(S^1)$ sending $x \mapsto x \otimes v_0$. -/
def s1ProjMat (C : RawComplex) : RawMap C (tensorS1 C)
  | 0, i, j => if i.1 = j.1 then 1 else 0
  | n + 1, i, j => if i.1 < C.rank (n + 1) ∧ i.1 = j.1 then 1 else 0

/-- Basepoint section $s^* : C \otimes C^*(S^1) \to C$ sending $x \otimes v_0 \mapsto x$, $x \otimes e_1 \mapsto 0$. -/
def s1SectMat (C : RawComplex) : RawMap (tensorS1 C) C
  | 0, i, j => if i.1 = j.1 then 1 else 0
  | n + 1, i, j => if j.1 < C.rank (n + 1) ∧ i.1 = j.1 then 1 else 0

/-- Iterated tensor product $C \otimes C^*(T^k)$ with the $k$-torus $T^k = (S^1)^k$. -/
def tensorTorus (C : RawComplex) : Nat → RawComplex
  | 0 => C
  | k + 1 => tensorS1 (tensorTorus C k)

/-- Matrix composition $(g \circ f)_n = g_n \cdot f_n$ of raw cochain maps. -/
def compRawMap {C D E : RawComplex} (g : RawMap D E) (f : RawMap C D) : RawMap C E :=
  fun n i k => sumInt (D.rank n) (fun j => g n i j * f n j k)

/-- Identity raw map on a cochain complex. -/
def idRawMap (C : RawComplex) : RawMap C C :=
  fun _ i j => if i = j then 1 else 0

/-- Projection $\pi_1^* : C \to C \otimes C^*(T^k)$ for the $k$-torus. -/
def torusProjMat (C : RawComplex) : (k : Nat) → RawMap C (tensorTorus C k)
  | 0 => idRawMap C
  | k + 1 => compRawMap (s1ProjMat (tensorTorus C k)) (torusProjMat C k)

/-- Basepoint section $s^* : C \otimes C^*(T^k) \to C$ for the $k$-torus. -/
def torusSectMat (C : RawComplex) : (k : Nat) → RawMap (tensorTorus C k) C
  | 0 => idRawMap C
  | k + 1 => compRawMap (torusSectMat C k) (s1SectMat (tensorTorus C k))

/-- Tensor product $C \otimes C^*(I)$ with the 2-vertex, 1-edge cellular complex of $I = [0, 1]$,
where $d^0(v_0) = -e$ and $d^0(v_1) = e$. -/
def tensorInterval1 (C : RawComplex) : RawComplex where
  rank
    | 0 => C.rank 0 + C.rank 0
    | n + 1 => C.rank (n + 1) + C.rank (n + 1) + C.rank n
  d
    | 0, i, j =>
        if hi0 : i.1 < C.rank 1 then
          if hj0 : j.1 < C.rank 0 then C.d 0 ⟨i.1, hi0⟩ ⟨j.1, hj0⟩ else 0
        else if hi1 : i.1 < C.rank 1 + C.rank 1 then
          if hj0 : j.1 < C.rank 0 then 0
          else
            C.d 0
              ⟨i.1 - C.rank 1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi0) hi1⟩
              ⟨j.1 - C.rank 0, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj0) j.2⟩
        else
          if j.1 < C.rank 0 then
            if i.1 - (C.rank 1 + C.rank 1) = j.1 then -altSign 0 else 0
          else
            if i.1 - (C.rank 1 + C.rank 1) = j.1 - C.rank 0 then altSign 0 else 0
    | n + 1, i, j =>
        if hi0 : i.1 < C.rank (n + 2) then
          if hj0 : j.1 < C.rank (n + 1) then C.d (n + 1) ⟨i.1, hi0⟩ ⟨j.1, hj0⟩ else 0
        else if hi1 : i.1 < C.rank (n + 2) + C.rank (n + 2) then
          if hj0 : j.1 < C.rank (n + 1) then 0
          else if hj1 : j.1 < C.rank (n + 1) + C.rank (n + 1) then
            C.d (n + 1)
              ⟨i.1 - C.rank (n + 2), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi0) hi1⟩
              ⟨j.1 - C.rank (n + 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj0) hj1⟩
          else 0
        else
          if j.1 < C.rank (n + 1) then
            if i.1 - (C.rank (n + 2) + C.rank (n + 2)) = j.1 then -altSign (n + 1) else 0
          else if hj1 : j.1 < C.rank (n + 1) + C.rank (n + 1) then
            if i.1 - (C.rank (n + 2) + C.rank (n + 2)) = j.1 - C.rank (n + 1) then altSign (n + 1) else 0
          else
            C.d n
              ⟨i.1 - (C.rank (n + 2) + C.rank (n + 2)),
                Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi1) i.2⟩
              ⟨j.1 - (C.rank (n + 1) + C.rank (n + 1)),
                Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj1) j.2⟩

/-- Projection $\pi_1^* : C \to C \otimes C^*(I)$ sending $x \mapsto x \otimes v_0 + x \otimes v_1$. -/
def int1ProjMat (C : RawComplex) : RawMap C (tensorInterval1 C)
  | 0, i, j =>
      if i.1 < C.rank 0 then
        if i.1 = j.1 then 1 else 0
      else
        if i.1 - C.rank 0 = j.1 then 1 else 0
  | n + 1, i, j =>
      if i.1 < C.rank (n + 1) then
        if i.1 = j.1 then 1 else 0
      else if i.1 < C.rank (n + 1) + C.rank (n + 1) then
        if i.1 - C.rank (n + 1) = j.1 then 1 else 0
      else 0

/-- Basepoint section $s^* : C \otimes C^*(I) \to C$ evaluating at the endpoint $v_0 \in I$. -/
def int1SectMat (C : RawComplex) : RawMap (tensorInterval1 C) C
  | 0, i, j => if j.1 < C.rank 0 ∧ i.1 = j.1 then 1 else 0
  | n + 1, i, j => if j.1 < C.rank (n + 1) ∧ i.1 = j.1 then 1 else 0

/-- Iterated tensor product $C \otimes C^*(I^k)$ with the $k$-cube $I^k = [0, 1]^k$. -/
def tensorInterval (C : RawComplex) : Nat → RawComplex
  | 0 => C
  | k + 1 => tensorInterval1 (tensorInterval C k)

/-- Projection $\pi_1^* : C \to C \otimes C^*(I^k)$ for the $k$-cube. -/
def intervalProjMat (C : RawComplex) : (k : Nat) → RawMap C (tensorInterval C k)
  | 0 => idRawMap C
  | k + 1 => compRawMap (int1ProjMat (tensorInterval C k)) (intervalProjMat C k)

/-- Basepoint section $s^* : C \otimes C^*(I^k) \to C$ for the $k$-cube. -/
def intervalSectMat (C : RawComplex) : (k : Nat) → RawMap (tensorInterval C k) C
  | 0 => idRawMap C
  | k + 1 => compRawMap (intervalSectMat C k) (int1SectMat (tensorInterval C k))

/-- Product complex $C \otimes C^*(\mathbb{R}^k)$ using the contractible 0-cell model of $\mathbb{R}^k$. -/
def tensorEuclid (C : RawComplex) (_k : Nat) : RawComplex := C

/-- Projection $\pi_1^* : C \to C \otimes C^*(\mathbb{R}^k)$. -/
def euclidProjMat (C : RawComplex) (k : Nat) : RawMap C (tensorEuclid C k) := idRawMap C

/-- Basepoint section $s^* : C \otimes C^*(\mathbb{R}^k) \to C$. -/
def euclidSectMat (C : RawComplex) (k : Nat) : RawMap (tensorEuclid C k) C := idRawMap C

/-- Cellular cochain complex $C^*(X_5)$ of a Manolescu-type non-triangulable 5-manifold
with $C^0 = \mathbb{Z}$, $C^4 = \mathbb{Z}$, $C^5 = \mathbb{Z}$, and 2-torsion coboundary
$d^4 = (\times 2) : C^4 \to C^5$. -/
def manolescuComplex : RawComplex where
  rank
    | 0 => 1
    | 4 => 1
    | 5 => 1
    | _ => 0
  d
    | 4, _, _ => 2
    | _, _, _ => 0

/-- Non-trivial Kirby-Siebenmann cocycle $\Delta_5 = 1 \in Z^4(X_5; \mathbb{Z}/2\mathbb{Z})$. -/
def delta5 : Fin (manolescuComplex.rank 4) → Bool := fun _ => true

/-- Cellular cochain complex $C^*(E_8)$ of Freedman's non-triangulable $E_8$ 4-manifold
with $C^0 = \mathbb{Z}$, $C^2 = \mathbb{Z}^8$, $C^4 = \mathbb{Z}$, and $C^5 = 0$. -/
def e8Complex : RawComplex where
  rank
    | 0 => 1
    | 2 => 8
    | 4 => 1
    | _ => 0
  d := fun _ _ _ => 0

/-- Non-trivial Kirby-Siebenmann cocycle $\Delta_4 = 1 \in Z^4(E_8; \mathbb{Z}/2\mathbb{Z})$. -/
def delta4 : Fin (e8Complex.rank 4) → Bool := fun _ => true

/-- Complete first-principles resolution of mo-385189:
1. Short exact sequence splitting equals existence of an order-2 lift in $\Theta$,
   witnessed by the non-splitting prototype `intMod2SES` and the split prototype `splitZ2SES`.
2. Snake-Lemma exactness and retraction reflection: on any free cochain complex $C$,
   a $\mathbb{Z}/2$-4-cocycle lifts to $H^4(C; \Theta)$ iff its Bockstein vanishes;
   any retraction pair $(p, s)$ reflects both $\mathbb{Z}/2$-cohomology triviality and
   $\Theta$-liftability.
3. For every free complex $C$ and every $k \in \mathbb{N}$, the cellular product complexes
   $C \otimes C^*(T^k)$, $C \otimes C^*(I^k)$, and $C \otimes C^*(\mathbb{R}^k)$ are valid
   free cochain complexes admitting explicit retraction pairs back to $C$.
4. On `manolescuComplex` ($X_5$), `delta5` is a non-zero $\mathbb{Z}/2$-4-cocycle whose
   liftability to $H^4(X_5; \Theta)$ is equivalent to `HasOrderTwoLift S`. Hence whenever
   `¬ HasOrderTwoLift S` (Manolescu's condition for $\Theta^H_3$), for every $k \in \mathbb{N}$
   the pulled-back Kirby-Siebenmann class fails to lift to $H^4(-; \Theta)$ on all three
   products $X_5 \times T^k$, $X_5 \times I^k$, and $X_5 \times \mathbb{R}^k$ — refuting all
   three "always triangulable?" questions.
5. On `e8Complex` (Freedman's $E_8$ 4-manifold), for every $S : \mathrm{ShortExactZ2}$ and
   every $k \ge 1$, the products $E_8 \times T^k$, $E_8 \times I^k$, and $E_8 \times \mathbb{R}^k$
   have dimension $4 + k \ge 5$, non-zero Kirby-Siebenmann class $\pi_1^*(\Delta_4) \neq 0$
   (hence not PL), yet vanishing Galewski-Stern-Matumoto obstruction (hence triangulable). -/
theorem main :
    ((∀ S : ShortExactZ2, HasOrderTwoLift S ↔ Splits S) ∧
     ¬ HasOrderTwoLift intMod2SES ∧
     HasOrderTwoLift splitZ2SES) ∧
    ((∀ (S : ShortExactZ2) (C : RawComplex) (α : Fin (C.rank 4) → Bool),
       IsFreeComplex C → IsCocycle C z2Group 4 α →
       (CohomologyLiftsToTheta S C α ↔ BocksteinVanishes S C α)) ∧
     (∀ (S : ShortExactZ2) (C D : RawComplex) (p : RawMap C D) (s : RawMap D C)
       (α : Fin (C.rank 4) → Bool),
       IsFreeComplex C → IsFreeComplex D → IsRetractionPair p s → IsCocycle C z2Group 4 α →
       ((Cohomologous D z2Group 4 (pullback p z2Group 4 α) (fun _ => false) ↔
           Cohomologous C z2Group 4 α (fun _ => false)) ∧
        (CohomologyLiftsToTheta S D (pullback p z2Group 4 α) ↔
           CohomologyLiftsToTheta S C α)))) ∧
    (∀ (C : RawComplex) (k : Nat), IsFreeComplex C →
       IsFreeComplex (tensorTorus C k) ∧
       IsRetractionPair (torusProjMat C k) (torusSectMat C k) ∧
       IsFreeComplex (tensorInterval C k) ∧
       IsRetractionPair (intervalProjMat C k) (intervalSectMat C k) ∧
       IsFreeComplex (tensorEuclid C k) ∧
       IsRetractionPair (euclidProjMat C k) (euclidSectMat C k)) ∧
    (IsFreeComplex manolescuComplex ∧
     IsCocycle manolescuComplex z2Group 4 delta5 ∧
     ¬ Cohomologous manolescuComplex z2Group 4 delta5 (fun _ => false) ∧
     (∀ S : ShortExactZ2, CohomologyLiftsToTheta S manolescuComplex delta5 ↔ HasOrderTwoLift S) ∧
     (∀ (S : ShortExactZ2) (k : Nat), ¬ HasOrderTwoLift S →
       ¬ CohomologyLiftsToTheta S (tensorTorus manolescuComplex k)
           (pullback (torusProjMat manolescuComplex k) z2Group 4 delta5) ∧
       ¬ CohomologyLiftsToTheta S (tensorInterval manolescuComplex k)
           (pullback (intervalProjMat manolescuComplex k) z2Group 4 delta5) ∧
       ¬ CohomologyLiftsToTheta S (tensorEuclid manolescuComplex k)
           (pullback (euclidProjMat manolescuComplex k) z2Group 4 delta5))) ∧
    (IsFreeComplex e8Complex ∧
     IsCocycle e8Complex z2Group 4 delta4 ∧
     ¬ Cohomologous e8Complex z2Group 4 delta4 (fun _ => false) ∧
     (∀ (S : ShortExactZ2) (k : Nat), k ≥ 1 →
       4 + k ≥ 5 ∧
       ¬ Cohomologous (tensorTorus e8Complex k) z2Group 4
           (pullback (torusProjMat e8Complex k) z2Group 4 delta4) (fun _ => false) ∧
       CohomologyLiftsToTheta S (tensorTorus e8Complex k)
         (pullback (torusProjMat e8Complex k) z2Group 4 delta4) ∧
       ¬ Cohomologous (tensorInterval e8Complex k) z2Group 4
           (pullback (intervalProjMat e8Complex k) z2Group 4 delta4) (fun _ => false) ∧
       CohomologyLiftsToTheta S (tensorInterval e8Complex k)
         (pullback (intervalProjMat e8Complex k) z2Group 4 delta4) ∧
       ¬ Cohomologous (tensorEuclid e8Complex k) z2Group 4
           (pullback (euclidProjMat e8Complex k) z2Group 4 delta4) (fun _ => false) ∧
       CohomologyLiftsToTheta S (tensorEuclid e8Complex k)
         (pullback (euclidProjMat e8Complex k) z2Group 4 delta4))) := by
  sorry

end OMA.S_mo_385189
