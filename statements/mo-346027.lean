import Mathlib.Init

/-!
# Problem mo-346027: Computation of Lusztig's character sheaf $K_w^{\mathcal{L}}$ for $\mathrm{GL}_2$

In Lusztig's construction of character sheaves (as studied in Mirković–Vilonen,
*Characteristic Varieties of Character Sheaves*), for $G = \mathrm{GL}_2$ over a finite field
$\mathbb{F}_q$, the trivial local system $\mathcal{L} = \underline{\overline{\mathbb{Q}}_\ell}$
on the maximal torus $T$, and the nontrivial element $w = s$ of the Weyl group $W = S_2$,
we formalize the flag variety $\mathcal{B} = \mathbb{P}^1(\mathbb{F}_q)$, the Bruhat decomposition
of $\mathcal{B} \times \mathcal{B}$ into $\mathcal{O}_1 \sqcup \mathcal{O}_s$, Lusztig's
correspondence spaces $Y_w = \{(g, L) \in G \times \mathcal{B} : (L, g \cdot L) \in \mathcal{O}_w\}$,
the Grothendieck–Lefschetz trace function $t_{Y_w}(g) = \#\pi_w^{-1}(g)(\mathbb{F}_q)$,
and the concrete $q$-dimensional Steinberg representation $\mathrm{St} \subset \mathbb{Z}[\mathbb{P}^1(\mathbb{F}_q)]$.

We assert:
1. Group action of $\mathrm{GL}_2(\mathbb{F}_q)$ on $\mathbb{P}^1(\mathbb{F}_q)$, exact order
   $|\mathrm{GL}_2(\mathbb{F}_q)| = q(q-1)^2(q+1)$, and 2-transitivity (Bruhat orbits $\mathcal{O}_1, \mathcal{O}_s$).
2. The matrix trace of $g \in \mathrm{GL}_2(\mathbb{F}_q)$ on the canonical basis of the Steinberg
   representation equals $\chi_{\mathrm{St}}(g) = \#\mathrm{Fix}_{\mathbb{P}^1(\mathbb{F}_q)}(g) - 1$.
3. Under the function-sheaf correspondence and the excision triangle $Y_s \hookrightarrow G \times \mathcal{B} \hookleftarrow Y_1$,
   the trace function of $K_s^{\mathcal{L}}$ is $t_{Y_s} = q\,\chi_{\mathrm{Triv}} - \chi_{\mathrm{St}}$,
   while $t_{Y_1} = \chi_{\mathrm{Triv}} + \chi_{\mathrm{St}}$, and both are class functions.
4. Exact evaluation of $t_{Y_s}$ and $\chi_{\mathrm{St}}$ on all four conjugacy class types of
   $\mathrm{GL}_2(\mathbb{F}_q)$ (scalar, non-scalar unique eigenvalue, split regular semisimple,
   elliptic regular semisimple).
5. Schur orthogonality relations (proving irreducibility of $\mathrm{St}$), exact inner products
   of $t_{Y_s}$ with $\chi_{\mathrm{Triv}}$ and $\chi_{\mathrm{St}}$, uniqueness of the coefficients
   $(q, -1)$, and Deligne–Lusztig orthogonality for $R_{T_1}^G(1)$ and $R_{T_s}^G(1)$.
-/

namespace OMA.S_mo_346027

/-- A finite field with decidable equality and an explicit duplicate-free enumeration. -/
structure FinField where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  inv : Carrier → Carrier
  decEq : DecidableEq Carrier
  elems : List Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  elems_nodup : elems.Nodup
  elems_complete : ∀ x : Carrier, x ∈ elems

/-- Cardinality $q = |F|$ of the finite field. -/
def q (F : FinField) : Nat := F.elems.length

/-- Determinant of a $2 \times 2$ matrix over `F`. -/
def det2 (F : FinField) (a b c d : F.Carrier) : F.Carrier :=
  F.add (F.mul a d) (F.neg (F.mul b c))

/-- The general linear group $\mathrm{GL}_2(F)$ of invertible $2 \times 2$ matrices over `F`. -/
structure GL2 (F : FinField) where
  a : F.Carrier
  b : F.Carrier
  c : F.Carrier
  d : F.Carrier
  det_ne_zero : det2 F a b c d ≠ F.zero

/-- Identity matrix in $\mathrm{GL}_2(F)$. -/
def gl2One (F : FinField) : GL2 F where
  a := F.one
  b := F.zero
  c := F.zero
  d := F.one
  det_ne_zero := by
    intro h
    have hz : ∀ x, F.mul F.zero x = F.zero := by
      intro x
      have h1 := F.left_distrib x F.zero F.zero
      rw [F.zero_add] at h1
      have h2 := congrArg (F.add (F.neg (F.mul x F.zero))) h1
      rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add, F.mul_comm] at h2
      exact h2.symm
    have hneg0 : F.neg F.zero = F.zero := by
      have h1 := F.add_left_neg F.zero
      rw [F.add_comm, F.zero_add] at h1
      exact h1
    have hd : det2 F F.one F.zero F.zero F.one = F.one := by
      unfold det2
      rw [F.one_mul, hz, hneg0, F.add_comm, F.zero_add]
    rw [hd] at h
    exact F.zero_ne_one h.symm

/-- Matrix multiplication in $\mathrm{GL}_2(F)$. -/
def gl2Mul (F : FinField) (g h : GL2 F) : GL2 F where
  a := F.add (F.mul g.a h.a) (F.mul g.b h.c)
  b := F.add (F.mul g.a h.b) (F.mul g.b h.d)
  c := F.add (F.mul g.c h.a) (F.mul g.d h.c)
  d := F.add (F.mul g.c h.b) (F.mul g.d h.d)
  det_ne_zero := by
    have hmul0 : ∀ x, F.mul x F.zero = F.zero := by
      intro x
      have h1 := F.left_distrib x F.zero F.zero
      rw [F.zero_add] at h1
      have h2 := congrArg (F.add (F.neg (F.mul x F.zero))) h1
      rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
      exact h2.symm
    have hrdist : ∀ x y z, F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
      intro x y z; rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]
    have hadd_zero : ∀ x, F.add x F.zero = x := fun x => by rw [F.add_comm, F.zero_add]
    have hadd_right_neg : ∀ x, F.add x (F.neg x) = F.zero := fun x => by rw [F.add_comm, F.add_left_neg]
    have hneg_add : ∀ x y, F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
      intro x y
      have h1 : F.add (F.add x y) (F.add (F.neg x) (F.neg y)) = F.zero := by
        rw [F.add_assoc, ← F.add_assoc y, F.add_comm y (F.neg x), F.add_assoc (F.neg x),
            hadd_right_neg, hadd_zero, hadd_right_neg]
      have h2 := congrArg (F.add (F.neg (F.add x y))) h1
      rw [← F.add_assoc, F.add_left_neg, F.zero_add, hadd_zero] at h2
      exact h2.symm
    have hmul_neg : ∀ x y, F.mul x (F.neg y) = F.neg (F.mul x y) := by
      intro x y
      have h1 : F.add (F.mul x y) (F.mul x (F.neg y)) = F.zero := by
        rw [← F.left_distrib, hadd_right_neg, hmul0]
      have h2 := congrArg (F.add (F.neg (F.mul x y))) h1
      rw [← F.add_assoc, F.add_left_neg, F.zero_add, hadd_zero] at h2
      exact h2
    have hneg_mul : ∀ x y, F.mul (F.neg x) y = F.neg (F.mul x y) := by
      intro x y; rw [F.mul_comm, hmul_neg, F.mul_comm]
    have hneg_neg : ∀ x, F.neg (F.neg x) = x := by
      intro x
      have h1 := congrArg (F.add (F.neg (F.neg x))) (hadd_right_neg x)
      rw [← F.add_assoc, F.add_comm (F.neg (F.neg x)) x, F.add_assoc, F.add_left_neg, hadd_zero, hadd_zero] at h1
      exact h1.symm
    have hdet_mul : det2 F
        (F.add (F.mul g.a h.a) (F.mul g.b h.c))
        (F.add (F.mul g.a h.b) (F.mul g.b h.d))
        (F.add (F.mul g.c h.a) (F.mul g.d h.c))
        (F.add (F.mul g.c h.b) (F.mul g.d h.d)) =
        F.mul (det2 F g.a g.b g.c g.d) (det2 F h.a h.b h.c h.d) := by
      unfold det2
      rw [F.left_distrib, hrdist, hrdist, F.left_distrib, hrdist, hrdist]
      rw [hneg_add, hneg_add, hneg_add]
      rw [F.left_distrib, hrdist, hrdist, hmul_neg, hmul_neg, hneg_mul, hneg_mul, hneg_neg]
      have s1 : F.mul (F.mul g.a h.a) (F.mul g.c h.b) = F.mul (F.mul g.a h.b) (F.mul g.c h.a) := by
        rw [F.mul_assoc, F.mul_assoc, F.mul_comm h.a, F.mul_assoc, F.mul_comm h.b h.a, ← F.mul_assoc g.c, F.mul_comm (F.mul g.c h.a) h.b]
      have s2 : F.mul (F.mul g.b h.c) (F.mul g.d h.d) = F.mul (F.mul g.b h.d) (F.mul g.d h.c) := by
        rw [F.mul_assoc, F.mul_assoc, F.mul_comm h.c, F.mul_assoc, F.mul_comm h.d h.c, ← F.mul_assoc g.d, F.mul_comm (F.mul g.d h.c) h.d]
      have t1 : F.mul (F.mul g.a h.a) (F.mul g.d h.d) = F.mul (F.mul g.a g.d) (F.mul h.a h.d) := by
        rw [F.mul_assoc, F.mul_assoc, ← F.mul_assoc h.a, F.mul_comm h.a g.d, F.mul_assoc]
      have t2 : F.mul (F.mul g.b h.c) (F.mul g.c h.b) = F.mul (F.mul g.b g.c) (F.mul h.b h.c) := by
        rw [F.mul_assoc, F.mul_assoc, ← F.mul_assoc h.c, F.mul_comm h.c g.c, F.mul_assoc, F.mul_comm h.c h.b]
      have t3 : F.mul (F.mul g.a h.b) (F.mul g.d h.c) = F.mul (F.mul g.a g.d) (F.mul h.b h.c) := by
        rw [F.mul_assoc, F.mul_assoc, ← F.mul_assoc h.b, F.mul_comm h.b g.d, F.mul_assoc]
      have t4 : F.mul (F.mul g.b h.d) (F.mul g.c h.a) = F.mul (F.mul g.b g.c) (F.mul h.a h.d) := by
        rw [F.mul_assoc, F.mul_assoc, ← F.mul_assoc h.d, F.mul_comm h.d g.c, F.mul_assoc, F.mul_comm h.d h.a]
      rw [s1, s2, t1, t2, t3, t4]
      have cancel : ∀ u v w r p q,
          F.add (F.add (F.add u w) (F.add v r)) (F.add (F.add (F.neg u) (F.neg p)) (F.add (F.neg q) (F.neg r))) =
          F.add (F.add v (F.neg p)) (F.add (F.neg q) w) := by
        intro u v w r p q
        have hsum : ∀ a b c d, F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
          intro a b c d
          rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]
        rw [hsum (F.add u w) (F.add v r),
            hsum u w (F.neg u) (F.neg p), hadd_right_neg, F.zero_add,
            hsum v r (F.neg q) (F.neg r), hadd_right_neg, hadd_zero,
            F.add_comm w (F.neg p), hsum (F.neg p) w v (F.neg q),
            F.add_comm (F.neg p) v, F.add_comm w (F.neg q)]
      exact cancel _ _ _ _ _ _
    intro h0
    rw [hdet_mul] at h0
    have h1 := congrArg (F.mul (F.inv (det2 F g.a g.b g.c g.d))) h0
    rw [hmul0, ← F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ g.det_ne_zero, F.one_mul] at h1
    exact h.det_ne_zero h1

/-- Matrix inverse in $\mathrm{GL}_2(F)$. -/
def gl2Inv (F : FinField) (g : GL2 F) : GL2 F where
  a := F.mul (F.inv (det2 F g.a g.b g.c g.d)) g.d
  b := F.mul (F.inv (det2 F g.a g.b g.c g.d)) (F.neg g.b)
  c := F.mul (F.inv (det2 F g.a g.b g.c g.d)) (F.neg g.c)
  d := F.mul (F.inv (det2 F g.a g.b g.c g.d)) g.a
  det_ne_zero := by
    let δ := det2 F g.a g.b g.c g.d
    let δi := F.inv δ
    have hmul0 : ∀ x, F.mul x F.zero = F.zero := by
      intro x
      have h1 := F.left_distrib x F.zero F.zero
      rw [F.zero_add] at h1
      have h2 := congrArg (F.add (F.neg (F.mul x F.zero))) h1
      rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
      exact h2.symm
    have hadd_zero : ∀ x, F.add x F.zero = x := fun x => by rw [F.add_comm, F.zero_add]
    have hadd_right_neg : ∀ x, F.add x (F.neg x) = F.zero := fun x => by rw [F.add_comm, F.add_left_neg]
    have hmul_neg : ∀ x y, F.mul x (F.neg y) = F.neg (F.mul x y) := by
      intro x y
      have h1 : F.add (F.mul x y) (F.mul x (F.neg y)) = F.zero := by
        rw [← F.left_distrib, hadd_right_neg, hmul0]
      have h2 := congrArg (F.add (F.neg (F.mul x y))) h1
      rw [← F.add_assoc, F.add_left_neg, F.zero_add, hadd_zero] at h2
      exact h2
    have hneg_mul : ∀ x y, F.mul (F.neg x) y = F.neg (F.mul x y) := by
      intro x y; rw [F.mul_comm, hmul_neg, F.mul_comm]
    have hneg_neg : ∀ x, F.neg (F.neg x) = x := by
      intro x
      have h1 := congrArg (F.add (F.neg (F.neg x))) (hadd_right_neg x)
      rw [← F.add_assoc, F.add_comm (F.neg (F.neg x)) x, F.add_assoc, F.add_left_neg, hadd_zero, hadd_zero] at h1
      exact h1.symm
    have hd : det2 F (F.mul δi g.d) (F.mul δi (F.neg g.b)) (F.mul δi (F.neg g.c)) (F.mul δi g.a) = δi := by
      unfold det2
      have t1 : F.mul (F.mul δi g.d) (F.mul δi g.a) = F.mul (F.mul δi δi) (F.mul g.a g.d) := by
        rw [F.mul_assoc, F.mul_assoc, ← F.mul_assoc g.d, F.mul_comm g.d δi, F.mul_assoc, F.mul_comm g.d g.a]
      have t2 : F.mul (F.mul δi (F.neg g.b)) (F.mul δi (F.neg g.c)) = F.mul (F.mul δi δi) (F.mul g.b g.c) := by
        rw [hmul_neg, hmul_neg, hneg_mul, hmul_neg, hneg_neg]
        rw [F.mul_assoc, F.mul_assoc, ← F.mul_assoc g.b, F.mul_comm g.b δi, F.mul_assoc]
      rw [t1, t2, ← hmul_neg, ← F.left_distrib]
      change F.mul (F.mul δi δi) δ = δi
      rw [F.mul_assoc, F.mul_comm δi δ, F.mul_inv_cancel δ g.det_ne_zero, F.mul_comm, F.one_mul]
    intro h0
    rw [hd] at h0
    have h1 := F.mul_inv_cancel δ g.det_ne_zero
    change F.mul δ δi = F.one at h1
    rw [h0, hmul0] at h1
    exact F.zero_ne_one h1

/-- Conjugation $h g h^{-1}$ in $\mathrm{GL}_2(F)$. -/
def gl2Conj (F : FinField) (h g : GL2 F) : GL2 F :=
  gl2Mul F (gl2Mul F h g) (gl2Inv F h)

/-- Explicit finite enumeration of all elements of $\mathrm{GL}_2(F)$. -/
def gl2Elems (F : FinField) : List (GL2 F) :=
  F.elems.flatMap fun a =>
    F.elems.flatMap fun b =>
      F.elems.flatMap fun c =>
        F.elems.filterMap fun d =>
          match F.decEq (det2 F a b c d) F.zero with
          | isTrue _ => none
          | isFalse hne => some ⟨a, b, c, d, hne⟩

/-- Order $|\mathrm{GL}_2(F)|$ as an integer. -/
def gl2Order (F : FinField) : Int := Int.ofNat (gl2Elems F).length

/-- The flag variety $\mathcal{B} = \mathbb{P}^1(F)$ of 1-dimensional subspaces of $F^2$:
`pt u` is the line $\langle (u, 1) \rangle$ and `inf` is the line $\langle (1, 0) \rangle$. -/
inductive P1 (F : FinField) where
  | pt (u : F.Carrier) : P1 F
  | inf : P1 F

/-- Decidable equality on $\mathbb{P}^1(F)$. -/
def p1DecEq (F : FinField) : DecidableEq (P1 F)
  | P1.pt u, P1.pt v =>
      match F.decEq u v with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; injection heq with huv; exact h huv)
  | P1.pt _, P1.inf => isFalse (by intro h; cases h)
  | P1.inf, P1.pt _ => isFalse (by intro h; cases h)
  | P1.inf, P1.inf => isTrue rfl

/-- Explicit enumeration of all $q + 1$ points of $\mathbb{P}^1(F)$. -/
def p1Elems (F : FinField) : List (P1 F) :=
  P1.inf :: F.elems.map P1.pt

/-- Left action of $\mathrm{GL}_2(F)$ on $\mathbb{P}^1(F)$ by matrix-vector multiplication on lines. -/
def gl2ActP1 (F : FinField) (g : GL2 F) : P1 F → P1 F
  | P1.inf =>
      match F.decEq g.c F.zero with
      | isTrue _ => P1.inf
      | isFalse _ => P1.pt (F.mul g.a (F.inv g.c))
  | P1.pt u =>
      let num := F.add (F.mul g.a u) g.b
      let den := F.add (F.mul g.c u) g.d
      match F.decEq den F.zero with
      | isTrue _ => P1.inf
      | isFalse _ => P1.pt (F.mul num (F.inv den))

/-- The Weyl group $W = S_2 = \{1, s\}$ of $\mathrm{GL}_2$. -/
inductive WeylElt where
  | id : WeylElt
  | s : WeylElt

/-- Relative position of two flags $(L_1, L_2) \in \mathcal{B} \times \mathcal{B}$:
$w = 1$ means $L_1 = L_2$ (the diagonal orbit $\mathcal{O}_1$),
$w = s$ means $L_1 \neq L_2$ (the open orbit $\mathcal{O}_s$). -/
def inRelPos (F : FinField) (w : WeylElt) (L1 L2 : P1 F) : Prop :=
  match w with
  | WeylElt.id => L1 = L2
  | WeylElt.s => L1 ≠ L2

/-- Decidable relative position on $\mathbb{P}^1(F) \times \mathbb{P}^1(F)$. -/
def inRelPosDec (F : FinField) (w : WeylElt) (L1 L2 : P1 F) : Decidable (inRelPos F w L1 L2) :=
  match w with
  | WeylElt.id => p1DecEq F L1 L2
  | WeylElt.s =>
      match p1DecEq F L1 L2 with
      | isTrue h => isFalse (fun hne => hne h)
      | isFalse h => isTrue h

/-- Grothendieck–Lefschetz trace function of Lusztig's sheaf $K_w^{\underline{\overline{\mathbb{Q}}_\ell}}$:
for $g \in \mathrm{GL}_2(F)$, the number of $\mathbb{F}_q$-points of the fiber
$\pi_w^{-1}(g) = \{L \in \mathbb{P}^1(F) : (L, g \cdot L) \in \mathcal{O}_w\}$. -/
def lusztigFiberCount (F : FinField) (w : WeylElt) (g : GL2 F) : Int :=
  Int.ofNat ((p1Elems F).filter (fun L =>
    match inRelPosDec F w L (gl2ActP1 F g L) with
    | isTrue _ => true
    | isFalse _ => false)).length

/-- The trivial character $\chi_{\mathrm{Triv}} \equiv 1$ of $\mathrm{GL}_2(F)$. -/
def chiTriv (F : FinField) (_g : GL2 F) : Int := 1

/-- The Steinberg character $\chi_{\mathrm{St}}(g) = \#\mathrm{Fix}_{\mathbb{P}^1(F)}(g) - 1$. -/
def chiSt (F : FinField) (g : GL2 F) : Int :=
  lusztigFiberCount F WeylElt.id g - 1

/-- Sum of an integer-valued function over $\mathbb{P}^1(F)$. -/
def p1Sum (F : FinField) (φ : P1 F → Int) : Int :=
  (p1Elems F).foldl (fun acc L => acc + φ L) 0

/-- The $q$-dimensional Steinberg representation $\mathrm{St} = \{\varphi : \mathbb{P}^1(F) \to \mathbb{Z} \mid \sum_{L \in \mathbb{P}^1(F)} \varphi(L) = 0\}$. -/
def SteinbergSpace (F : FinField) : Type :=
  { φ : P1 F → Int // p1Sum F φ = 0 }

/-- Left regular representation of $\mathrm{GL}_2(F)$ on functions $\mathbb{P}^1(F) \to \mathbb{Z}$:
$(g \cdot \varphi)(L) = \varphi(g^{-1} \cdot L)$. -/
def gl2ActFun (F : FinField) (g : GL2 F) (φ : P1 F → Int) : P1 F → Int :=
  fun L => φ (gl2ActP1 F (gl2Inv F g) L)

/-- Canonical basis vector $b_u = \delta_{\mathrm{pt}(u)} - \delta_\infty \in \mathrm{St}$ for $u \in F$. -/
def steinbergBasis (F : FinField) (u : F.Carrier) : P1 F → Int :=
  fun L =>
    (match p1DecEq F L (P1.pt u) with | isTrue _ => (1 : Int) | isFalse _ => 0) -
    (match p1DecEq F L P1.inf with | isTrue _ => (1 : Int) | isFalse _ => 0)

/-- Matrix trace of `gl2ActFun F g` on the canonical basis $\{b_u : u \in F\}$ of `SteinbergSpace F`:
since any $\varphi \in \mathrm{St}$ expands uniquely as $\sum_{u \in F} \varphi(\mathrm{pt}(u)) b_u$,
the $(u, u)$-diagonal entry is $(g \cdot b_u)(\mathrm{pt}(u))$. -/
def steinbergTrace (F : FinField) (g : GL2 F) : Int :=
  F.elems.foldl (fun acc u => acc + gl2ActFun F g (steinbergBasis F u) (P1.pt u)) 0

/-- Characteristic polynomial $\det(\lambda I - g) = \lambda^2 - (a+d)\lambda + (ad-bc)$ evaluated at $\lambda \in F$. -/
def charPolyEval (F : FinField) (g : GL2 F) (lam : F.Carrier) : F.Carrier :=
  F.add (F.add (F.mul lam lam) (F.neg (F.mul (F.add g.a g.d) lam))) (det2 F g.a g.b g.c g.d)

/-- Scalar matrices $\lambda I \in \mathrm{GL}_2(F)$. -/
def isScalar (F : FinField) (g : GL2 F) : Prop :=
  g.b = F.zero ∧ g.c = F.zero ∧ g.a = g.d

/-- Non-scalar matrices with a unique eigenvalue in $F$ (central-times-unipotent conjugacy classes). -/
def isUnipotentType (F : FinField) (g : GL2 F) : Prop :=
  ¬ isScalar F g ∧ ∃ lam : F.Carrier,
    charPolyEval F g lam = F.zero ∧ ∀ mu : F.Carrier, charPolyEval F g mu = F.zero → mu = lam

/-- Split regular semisimple matrices (two distinct eigenvalues in $F$). -/
def isSplitRegSS (F : FinField) (g : GL2 F) : Prop :=
  ∃ lam1 lam2 : F.Carrier, lam1 ≠ lam2 ∧
    charPolyEval F g lam1 = F.zero ∧ charPolyEval F g lam2 = F.zero

/-- Elliptic regular semisimple matrices (characteristic polynomial irreducible over $F$). -/
def isEllipticRegSS (F : FinField) (g : GL2 F) : Prop :=
  ∀ lam : F.Carrier, charPolyEval F g lam ≠ F.zero

/-- Unnormalized $L^2$ inner product $\sum_{g \in \mathrm{GL}_2(F)} f_1(g) f_2(g)$ on integer-valued functions. -/
def classInner (F : FinField) (f1 f2 : GL2 F → Int) : Int :=
  (gl2Elems F).foldl (fun acc g => acc + f1 g * f2 g) 0

/-- Deligne–Lusztig virtual character $R_{T_1}^G(1) = \mathrm{Ind}_B^G(1) = \chi_{\mathrm{Triv}} + \chi_{\mathrm{St}}$. -/
def dlSplit (F : FinField) (g : GL2 F) : Int :=
  chiTriv F g + chiSt F g

/-- Deligne–Lusztig virtual character $R_{T_s}^G(1) = \chi_{\mathrm{Triv}} - \chi_{\mathrm{St}}$. -/
def dlElliptic (F : FinField) (g : GL2 F) : Int :=
  chiTriv F g - chiSt F g

/-- Main theorem (mo-346027): Explicit computation of Lusztig's character sheaf $K_w^{\mathcal{L}}$
for $G = \mathrm{GL}_2(\mathbb{F}_q)$, trivial $\mathcal{L}$, and $w = s \in W$:
under the function-sheaf correspondence, $K_s^{\mathcal{L}}$ evaluates to $q[\mathrm{Triv}] - [\mathrm{St}]$,
verified via the Bruhat decomposition, the concrete Steinberg representation trace, excision on
$G \times \mathbb{P}^1 = Y_1 \sqcup Y_s$, evaluation on all four conjugacy class types,
Schur orthogonality (proving irreducibility of $\mathrm{St}$ and uniqueness of $(q, -1)$),
and Deligne–Lusztig orthogonality. -/
theorem main :
    ∀ (F : FinField),
      -- Part 1: Group action, exact order |GL_2(F_q)| = q(q-1)^2(q+1), and Bruhat 2-transitivity
      ((∀ L : P1 F, gl2ActP1 F (gl2One F) L = L) ∧
       (∀ g h : GL2 F, ∀ L : P1 F,
         gl2ActP1 F (gl2Mul F g h) L = gl2ActP1 F g (gl2ActP1 F h L)) ∧
       ((gl2Elems F).Nodup ∧ (∀ g : GL2 F, g ∈ gl2Elems F) ∧
        gl2Order F = Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) + 1)) ∧
       (∀ L1 L2 : P1 F, ∃ g : GL2 F, gl2ActP1 F g L1 = L2) ∧
       (∀ L1 L2 M1 M2 : P1 F, inRelPos F WeylElt.s L1 L2 → inRelPos F WeylElt.s M1 M2 →
         ∃ g : GL2 F, gl2ActP1 F g L1 = M1 ∧ gl2ActP1 F g L2 = M2)) ∧
      -- Part 2: Concrete Steinberg representation and basis trace identity
      ((∀ (g : GL2 F) (φ : SteinbergSpace F), p1Sum F (gl2ActFun F g φ.1) = 0) ∧
       (∀ u : F.Carrier, p1Sum F (steinbergBasis F u) = 0) ∧
       (∀ g : GL2 F, steinbergTrace F g = chiSt F g)) ∧
      -- Part 3: Function-sheaf correspondence K_s = q[Triv] - [St], excision, and class-function invariance
      ((∀ g : GL2 F, lusztigFiberCount F WeylElt.id g = chiTriv F g + chiSt F g) ∧
       (∀ g : GL2 F, lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) * chiTriv F g - chiSt F g) ∧
       (∀ g : GL2 F, lusztigFiberCount F WeylElt.id g + lusztigFiberCount F WeylElt.s g =
         (Int.ofNat (q F) + 1) * chiTriv F g) ∧
       (∀ (w : WeylElt) (h g : GL2 F),
         lusztigFiberCount F w (gl2Conj F h g) = lusztigFiberCount F w g) ∧
       (∀ h g : GL2 F, chiSt F (gl2Conj F h g) = chiSt F g)) ∧
      -- Part 4: Exhaustive 4-type conjugacy class table of GL_2(F_q)
      ((∀ g : GL2 F, isScalar F g ∨ isUnipotentType F g ∨ isSplitRegSS F g ∨ isEllipticRegSS F g) ∧
       (∀ g : GL2 F, isScalar F g →
         lusztigFiberCount F WeylElt.s g = 0 ∧ chiSt F g = Int.ofNat (q F)) ∧
       (∀ g : GL2 F, isUnipotentType F g →
         lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) ∧ chiSt F g = 0) ∧
       (∀ g : GL2 F, isSplitRegSS F g →
         lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) - 1 ∧ chiSt F g = 1) ∧
       (∀ g : GL2 F, isEllipticRegSS F g →
         lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) + 1 ∧ chiSt F g = -1)) ∧
      -- Part 5: Schur orthogonality, irreducibility of St, and uniqueness of q[Triv] - [St]
      (classInner F (chiTriv F) (chiTriv F) = gl2Order F ∧
       classInner F (chiTriv F) (chiSt F) = 0 ∧
       classInner F (chiSt F) (chiSt F) = gl2Order F ∧
       classInner F (lusztigFiberCount F WeylElt.s) (chiTriv F) = Int.ofNat (q F) * gl2Order F ∧
       classInner F (lusztigFiberCount F WeylElt.s) (chiSt F) = - gl2Order F ∧
       classInner F (lusztigFiberCount F WeylElt.s) (lusztigFiberCount F WeylElt.s) =
         (Int.ofNat (q F) * Int.ofNat (q F) + 1) * gl2Order F ∧
       (∀ c1 c2 : Int,
         (∀ g : GL2 F, lusztigFiberCount F WeylElt.s g = c1 * chiTriv F g + c2 * chiSt F g) →
         c1 = Int.ofNat (q F) ∧ c2 = -1)) ∧
      -- Part 6: Deligne-Lusztig character relation and orthogonality
      ((∀ g : GL2 F, lusztigFiberCount F WeylElt.s g =
          (Int.ofNat (q F) - 1) * chiTriv F g + dlElliptic F g) ∧
       classInner F (dlSplit F) (dlSplit F) = 2 * gl2Order F ∧
       classInner F (dlElliptic F) (dlElliptic F) = 2 * gl2Order F ∧
       classInner F (dlSplit F) (dlElliptic F) = 0) := by
  sorry

end OMA.S_mo_346027
