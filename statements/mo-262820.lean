import Mathlib.Init

/-!
# mo-262820: Relating Inflation Maps from Spectral Sequences in Lower and Higher Dimensions

We formalize from first principles (over `Mathlib.Init`, with zero custom `structure`s) the
cohomological framework of group extensions $1 \to N \to G \xrightarrow{R} Q \to 1$, the
inhomogeneous bar cochain complex $C^\bullet(G, M)$ with trivial $G$-action on an abelian group
$M$, the inflation map $\mathrm{inf}_R^\bullet : C^\bullet(Q, M) \to C^\bullet(G, M)$, the
Alexander–Whitney cup product, the Lyndon–Hochschild–Serre $d_2$-transgression, and explicit
dimension-lifting theorems from dimension $D$ to dimension $D+1$ (both over the same quotient $Q$
and over product quotients $Q' = Q \times Q_0$ with $G' = G \times G_0$), together with a concrete
non-trivial realization on $\mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/4\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$
and $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$.
-/

namespace OMA.S_mo_262820

/-- First-principles group axioms on a carrier type `G`. -/
def IsGroup (G : Type) (e : G) (mul : G → G → G) (inv : G → G) : Prop :=
  (∀ x y w, mul (mul x y) w = mul x (mul y w)) ∧
  (∀ x, mul e x = x) ∧
  (∀ x, mul x e = x) ∧
  (∀ x, mul (inv x) x = e) ∧
  (∀ x, mul x (inv x) = e)

/-- First-principles abelian group axioms on a carrier type `M`. -/
def IsAbGroup (M : Type) (z : M) (add : M → M → M) (neg : M → M) : Prop :=
  (∀ x y w, add (add x y) w = add x (add y w)) ∧
  (∀ x y, add x y = add y x) ∧
  (∀ x, add z x = x) ∧
  (∀ x, add (neg x) x = z)

/-- Group homomorphism predicate. -/
def IsGroupHom {G Q : Type} (mulG : G → G → G) (mulQ : Q → Q → Q) (f : G → Q) : Prop :=
  ∀ x y, f (mulG x y) = mulQ (f x) (f y)

/-- Bilinear pairing `A → B → M` of abelian groups. -/
def IsBilinearPairing {A B M : Type} (addA : A → A → A) (addB : B → B → B)
    (addM : M → M → M) (pair : A → B → M) : Prop :=
  (∀ a1 a2 b, pair (addA a1 a2) b = addM (pair a1 b) (pair a2 b)) ∧
  (∀ a b1 b2, pair a (addB b1 b2) = addM (pair a b1) (pair a b2))

/-- Finite sum over `Fin m`. -/
def finSum {M : Type} (z : M) (add : M → M → M) : {m : Nat} → (Fin m → M) → M
  | 0, _ => z
  | _ + 1, f => add (f ⟨0, Nat.zero_lt_succ _⟩)
                    (finSum z add (fun k => f ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))

/-- Alternating sign `(-1)^k • x` in an abelian group. -/
def altSign {M : Type} (neg : M → M) (k : Nat) (x : M) : M :=
  if k % 2 == 0 then x else neg x

/-- Inhomogeneous bar `n`-cochains `C^n(G, M) = (Fin n → G) → M`. -/
abbrev Cochain (G M : Type) (n : Nat) : Type := (Fin n → G) → M

/-- Simplicial bar face map `∂_i : G^{n+1} → G^n` for `0 ≤ i ≤ n + 1`. -/
def barFace {G : Type} (mulG : G → G → G) (n : Nat) (i : Fin (n + 2))
    (g : Fin (n + 1) → G) (j : Fin n) : G :=
  if i.1 = 0 then
    g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
  else if j.1 + 1 < i.1 then
    g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩
  else if j.1 + 1 = i.1 then
    mulG (g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩)
         (g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
  else
    g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩

/-- Bar coboundary operator `δ^n : C^n(G, M) → C^{n+1}(G, M)` (trivial `G`-action). -/
def coboundary {G M : Type} (mulG : G → G → G) (zM : M) (addM : M → M → M) (negM : M → M)
    (n : Nat) (f : Cochain G M n) : Cochain G M (n + 1) :=
  fun g => finSum zM addM (fun i : Fin (n + 2) => altSign negM i.1 (f (barFace mulG n i g)))

/-- `n`-cocycle predicate: `δ^n f = 0`. -/
def IsCocycle {G M : Type} (mulG : G → G → G) (zM : M) (addM : M → M → M) (negM : M → M)
    (n : Nat) (f : Cochain G M n) : Prop :=
  ∀ g, coboundary mulG zM addM negM n f g = zM

/-- `n`-coboundary predicate (for `n = k + 1`, `f = δ^k c`). -/
def IsCoboundary {G M : Type} (mulG : G → G → G) (zM : M) (addM : M → M → M) (negM : M → M) :
    (n : Nat) → Cochain G M n → Prop
  | 0, f => ∀ g, f g = zM
  | k + 1, f => ∃ c : Cochain G M k, ∀ g, coboundary mulG zM addM negM k c g = f g

/-- Inflation map `inf_R^n : C^n(Q, M) → C^n(G, M)` induced by `R : G → Q`. -/
def infMap {G Q M : Type} (R : G → Q) (n : Nat) (α : Cochain Q M n) : Cochain G M n :=
  fun g => α (fun i => R (g i))

/-- Prefix projection `G^{p+q} → G^p`. -/
def takeTuple {G : Type} (p q : Nat) (g : Fin (p + q) → G) : Fin p → G :=
  fun i => g ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right p q)⟩

/-- Suffix projection `G^{p+q} → G^q`. -/
def dropTuple {G : Type} (p q : Nat) (g : Fin (p + q) → G) : Fin q → G :=
  fun j => g ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩

/-- Alexander–Whitney cup product `C^p(G, A) × C^q(G, B) → C^{p+q}(G, M)`. -/
def cupProd {G A B M : Type} (pair : A → B → M) (p q : Nat)
    (α : Cochain G A p) (β : Cochain G B q) : Cochain G M (p + q) :=
  fun g => pair (α (takeTuple p q g)) (β (dropTuple p q g))

/-- Direct product group operations on `G × H`. -/
def prodMul {G H : Type} (mulG : G → G → G) (mulH : H → H → H) (x y : G × H) : G × H :=
  (mulG x.1 y.1, mulH x.2 y.2)

/-- Product homomorphism `(R1 × R2)(g1, g2) = (R1 g1, R2 g2)`. -/
def prodHom {G1 G2 Q1 Q2 : Type} (R1 : G1 → Q1) (R2 : G2 → Q2) : G1 × G2 → Q1 × Q2 :=
  fun x => (R1 x.1, R2 x.2)

/-- Abelian group of homomorphisms `Hom(N, M) = H^1(N, M)` (trivial `N`-action). -/
abbrev AbHom {N M : Type} (addN : N → N → N) (addM : M → M → M) : Type :=
  { h : N → M // ∀ a b, h (addN a b) = addM (h a) (h b) }

/-- Normalized 2-cocycle predicate `e(eQ, q) = zN` and `e(q, eQ) = zN`. -/
def IsNorm2Cocycle {Q N : Type} (eQ : Q) (mulQ : Q → Q → Q) (zN : N)
    (addN : N → N → N) (negN : N → N) (e : Cochain Q N 2) : Prop :=
  IsCocycle mulQ zN addN negN 2 e ∧
  (∀ q, e (fun i => if i.1 == 0 then eQ else q) = zN) ∧
  (∀ q, e (fun i => if i.1 == 0 then q else eQ) = zN)

/-- Central extension multiplication on `N ×_e Q` induced by a 2-cocycle `e : C^2(Q, N)`. -/
def extMul {Q N : Type} (mulQ : Q → Q → Q) (addN : N → N → N) (e : Cochain Q N 2)
    (x y : N × Q) : N × Q :=
  (addN (addN x.1 y.1) (e (fun i => if i.1 == 0 then x.2 else y.2)), mulQ x.2 y.2)

/-- Central extension inverse on `N ×_e Q`. -/
def extInv {Q N : Type} (invQ : Q → Q) (addN : N → N → N) (negN : N → N) (e : Cochain Q N 2)
    (x : N × Q) : N × Q :=
  (addN (negN x.1) (negN (e (fun i => if i.1 == 0 then x.2 else invQ x.2))), invQ x.2)

/-- Evaluation pairing `Hom(N, M) × N → M` for the LHS `d_2` transgression. -/
def evalPairing {N M : Type} {addN : N → N → N} {addM : M → M → M}
    (h : AbHom addN addM) (n : N) : M := h.1 n

/-- Lyndon–Hochschild–Serre `d_2` differential `d_2(φ) = φ ⌣_ev e : C^k(Q, Hom(N, M)) → C^{k+2}(Q, M)`. -/
def lhsD2 {Q N M : Type} {addN : N → N → N} {addM : M → M → M}
    (e : Cochain Q N 2) (k : Nat) (φ : Cochain Q (AbHom addN addM) k) : Cochain Q M (k + 2) :=
  cupProd (evalPairing (addN := addN) (addM := addM)) k 2 φ e

/-- Concrete cyclic group `ℤ/2ℤ` carried by `Bool` with XOR. -/
def z2Add (a b : Bool) : Bool := xor a b

/-- Concrete non-trivial 2-cocycle `e₂ ∈ Z²(ℤ/2ℤ, ℤ/2ℤ)` defining `ℤ/2 → ℤ/4 → ℤ/2`. -/
def z2Cocycle2 : Cochain Bool Bool 2 :=
  fun g => g ⟨0, by decide⟩ && g ⟨1, by decide⟩

/-- Concrete non-trivial 1-cocycle `β₁ = id ∈ Z¹(ℤ/2ℤ, ℤ/2ℤ)`. -/
def z2Cocycle1 : Cochain Bool Bool 1 :=
  fun g => g ⟨0, by decide⟩

/-- Main theorem for `mo-262820`:
1. **Bar Cochain Complex & Inflation Functoriality**: For any group `G` and abelian group `M`,
   `δ^{n+1} ∘ δ^n = 0`, and for any homomorphism `R : G → Q`, inflation `inf_R` commutes with `δ`,
   preserves cocycles and coboundaries, and is functorial under composition.
2. **Cup Product Leibniz Rule & Dimension-Lifting (`D → D + k`, in particular `D → D + 1`)**:
   The Alexander–Whitney cup product satisfies `δ^{p+q}(α ⌣ β) = δ^p α ⌣ β + (-1)^p (α ⌣ δ^q β)`
   and commutes with inflation. Consequently, if `R : G → Q` trivializes `α_D ∈ Z^D(Q, A)` (i.e.,
   `inf_R^D(α_D) ∈ B^D(G, A)`), then:
   - *(Same `Q`, `D → D + 1`)* For every 1-cocycle `β ∈ Z^1(Q, B)`, `α_D ⌣ β ∈ Z^{D+1}(Q, M)` is
     trivialized by the same `R : G → Q`.
   - *(Product `Q' = Q × Q_0`, `G' = G × G_0`, `D → D + 1`)* For any homomorphism `R_0 : G_0 → Q_0`
     and any 1-cocycle `β ∈ Z^1(Q_0, B)`, the external cup product
     `inf_{pr_1}^D(α_D) ⌣ inf_{pr_2}^1(β) ∈ Z^{D+1}(Q × Q_0, M)` is trivialized by
     `R × R_0 : G × G_0 → Q × Q_0`.
3. **Lyndon–Hochschild–Serre `d_2`-Transgression & Concrete Non-Trivial Realization**:
   - For any central extension `N → N ×_e Q → Q` defined by a normalized 2-cocycle `e ∈ Z^2(Q, N)`,
     `N ×_e Q` is a group, `R = Prod.snd : N ×_e Q → Q` is a surjective homomorphism, `inf_R^2(e)` is
     a coboundary on `N ×_e Q`, and for every `k : Nat` and `φ ∈ Z^k(Q, Hom(N, M))`, the LHS
     differential `d_2(φ) = φ ⌣_ev e` is a `(k + 2)`-cocycle on `Q` whose inflation to `N ×_e Q`
     is a `(k + 2)`-coboundary (`im(d_2) ⊆ ker(inf_R^{k+2})`).
   - *(Concrete `D = 2 → D + 1 = 3` non-trivial realization)* Over `Q = ℤ/2ℤ` with `M = ℤ/2ℤ`
     (2-torsion in `U(1)`) and central extension `G = ℤ/2 ×_{e_2} ℤ/2 ≅ ℤ/4ℤ → ℤ/2ℤ`:
     `e_2 ∈ Z^2(ℤ/2, ℤ/2)` is NOT a coboundary on `ℤ/2` yet becomes a coboundary on `G`;
     `α_3 = e_2 ⌣ β_1 ∈ Z^3(ℤ/2, ℤ/2)` is NOT a coboundary on `ℤ/2` yet becomes a coboundary on `G`;
     and on `Q' = ℤ/2 × ℤ/2` with `G' = G × ℤ/2 → Q'`, the external cup product
     `α'_3 = inf_{pr_1}^2(e_2) ⌣ inf_{pr_2}^1(β_1) ∈ Z^3(Q', ℤ/2)` is NOT a coboundary on `Q'`
     yet becomes a coboundary on `G'`. -/
theorem main :
    -- Part 1: Bar cochain complex δ² = 0 and inflation functoriality
    (∀ (G : Type) (eG : G) (mulG : G → G → G) (invG : G → G)
       (M : Type) (zM : M) (addM : M → M → M) (negM : M → M),
       IsGroup G eG mulG invG →
       IsAbGroup M zM addM negM →
       ∀ (n : Nat) (f : Cochain G M n) (g : Fin (n + 2) → G),
         coboundary mulG zM addM negM (n + 1) (coboundary mulG zM addM negM n f) g = zM) ∧
    (∀ (G Q : Type) (mulG : G → G → G) (mulQ : Q → Q → Q) (R : G → Q)
       (M : Type) (zM : M) (addM : M → M → M) (negM : M → M),
       IsGroupHom mulG mulQ R →
       (∀ (n : Nat) (α : Cochain Q M n) (g : Fin (n + 1) → G),
         coboundary mulG zM addM negM n (infMap R n α) g =
         infMap R (n + 1) (coboundary mulQ zM addM negM n α) g) ∧
       (∀ (n : Nat) (α : Cochain Q M n),
         IsCocycle mulQ zM addM negM n α → IsCocycle mulG zM addM negM n (infMap R n α)) ∧
       (∀ (n : Nat) (α : Cochain Q M n),
         IsCoboundary mulQ zM addM negM n α → IsCoboundary mulG zM addM negM n (infMap R n α))) ∧
    (∀ (G H Q : Type) (R1 : G → H) (R2 : H → Q) (M : Type) (n : Nat) (α : Cochain Q M n) (g : Fin n → G),
       infMap (fun x => R2 (R1 x)) n α g = infMap R1 n (infMap R2 n α) g) ∧
    -- Part 2: Cup product Leibniz rule and dimension lifting D → D + 1 (same Q and product Q × Q_0)
    (∀ (G : Type) (eG : G) (mulG : G → G → G) (invG : G → G)
       (A B M : Type) (zA : A) (addA : A → A → A) (negA : A → A)
       (zB : B) (addB : B → B → B) (negB : B → B)
       (zM : M) (addM : M → M → M) (negM : M → M) (pair : A → B → M),
       IsGroup G eG mulG invG →
       IsAbGroup A zA addA negA →
       IsAbGroup B zB addB negB →
       IsAbGroup M zM addM negM →
       IsBilinearPairing addA addB addM pair →
       ∀ (p q : Nat) (α : Cochain G A p) (β : Cochain G B q) (g : Fin (p + q + 1) → G),
         coboundary mulG zM addM negM (p + q) (cupProd pair p q α β) g =
           addM (cupProd pair (p + 1) q (coboundary mulG zA addA negA p α) β (fun i => g ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.add_right_comm p 1 q)⟩))
                (altSign negM p (cupProd pair p (q + 1) α (coboundary mulG zB addB negB q β) g))) ∧
    (∀ (G Q : Type) (eG : G) (mulG : G → G → G) (invG : G → G)
       (eQ : Q) (mulQ : Q → Q → Q) (invQ : Q → Q) (R : G → Q)
       (A B M : Type) (zA : A) (addA : A → A → A) (negA : A → A)
       (zB : B) (addB : B → B → B) (negB : B → B)
       (zM : M) (addM : M → M → M) (negM : M → M) (pair : A → B → M),
       IsGroup G eG mulG invG →
       IsGroup Q eQ mulQ invQ →
       IsGroupHom mulG mulQ R →
       IsAbGroup A zA addA negA →
       IsAbGroup B zB addB negB →
       IsAbGroup M zM addM negM →
       IsBilinearPairing addA addB addM pair →
       ∀ (D : Nat) (α : Cochain Q A (D + 1)) (β : Cochain Q B 1),
         IsCocycle mulQ zA addA negA (D + 1) α →
         IsCocycle mulQ zB addB negB 1 β →
         IsCoboundary mulG zA addA negA (D + 1) (infMap R (D + 1) α) →
         IsCocycle mulQ zM addM negM (D + 1 + 1) (cupProd pair (D + 1) 1 α β) ∧
         IsCoboundary mulG zM addM negM (D + 1 + 1) (infMap R (D + 1 + 1) (cupProd pair (D + 1) 1 α β))) ∧
    (∀ (G Q G0 Q0 : Type) (eG : G) (mulG : G → G → G) (invG : G → G)
       (eQ : Q) (mulQ : Q → Q → Q) (invQ : Q → Q)
       (eG0 : G0) (mulG0 : G0 → G0 → G0) (invG0 : G0 → G0)
       (eQ0 : Q0) (mulQ0 : Q0 → Q0 → Q0) (invQ0 : Q0 → Q0)
       (R : G → Q) (R0 : G0 → Q0)
       (A B M : Type) (zA : A) (addA : A → A → A) (negA : A → A)
       (zB : B) (addB : B → B → B) (negB : B → B)
       (zM : M) (addM : M → M → M) (negM : M → M) (pair : A → B → M),
       IsGroup G eG mulG invG →
       IsGroup Q eQ mulQ invQ →
       IsGroup G0 eG0 mulG0 invG0 →
       IsGroup Q0 eQ0 mulQ0 invQ0 →
       IsGroupHom mulG mulQ R →
       IsGroupHom mulG0 mulQ0 R0 →
       IsAbGroup A zA addA negA →
       IsAbGroup B zB addB negB →
       IsAbGroup M zM addM negM →
       IsBilinearPairing addA addB addM pair →
       ∀ (D : Nat) (α : Cochain Q A (D + 1)) (β : Cochain Q0 B 1),
         IsCocycle mulQ zA addA negA (D + 1) α →
         IsCocycle mulQ0 zB addB negB 1 β →
         IsCoboundary mulG zA addA negA (D + 1) (infMap R (D + 1) α) →
         let α' := cupProd pair (D + 1) 1 (infMap Prod.fst (D + 1) α) (infMap Prod.snd 1 β)
         IsCocycle (prodMul mulQ mulQ0) zM addM negM (D + 1 + 1) α' ∧
         IsCoboundary (prodMul mulG mulG0) zM addM negM (D + 1 + 1)
           (infMap (prodHom R R0) (D + 1 + 1) α')) ∧
    -- Part 3: LHS d_2-transgression im(d_2) ⊆ ker(inf_R) & concrete non-trivial D=2 → D+1=3 realization
    (∀ (Q N M : Type) (eQ : Q) (mulQ : Q → Q → Q) (invQ : Q → Q)
       (zN : N) (addN : N → N → N) (negN : N → N)
       (zM : M) (addM : M → M → M) (negM : M → M)
       (e : Cochain Q N 2),
       IsGroup Q eQ mulQ invQ →
       IsAbGroup N zN addN negN →
       IsAbGroup M zM addM negM →
       IsNorm2Cocycle eQ mulQ zN addN negN e →
       IsGroup (N × Q) (zN, eQ) (extMul mulQ addN e) (extInv invQ addN negN e) ∧
       IsGroupHom (extMul mulQ addN e) mulQ Prod.snd ∧
       IsCoboundary (extMul mulQ addN e) zN addN negN 2 (infMap Prod.snd 2 e) ∧
       (∀ (k : Nat) (φ : Cochain Q (AbHom addN addM) k),
         (∀ g n, coboundary mulQ zM addM negM k (fun t => (φ t).1 n) g = zM) →
         IsCocycle mulQ zM addM negM (k + 2) (lhsD2 e k φ) ∧
         IsCoboundary (extMul mulQ addN e) zM addM negM (k + 2)
           (infMap Prod.snd (k + 2) (lhsD2 e k φ)))) ∧
    (let Gmul := extMul z2Add z2Add z2Cocycle2
     let α3 := cupProd (fun a b => a && b) 2 1 z2Cocycle2 z2Cocycle1
     let α3' := cupProd (fun a b => a && b) 2 1
                  (infMap (Prod.fst : Bool × Bool → Bool) 2 z2Cocycle2)
                  (infMap (Prod.snd : Bool × Bool → Bool) 1 z2Cocycle1)
     IsCocycle z2Add false z2Add id 2 z2Cocycle2 ∧
     ¬ IsCoboundary z2Add false z2Add id 2 z2Cocycle2 ∧
     IsCoboundary Gmul false z2Add id 2 (infMap Prod.snd 2 z2Cocycle2) ∧
     IsCocycle z2Add false z2Add id 3 α3 ∧
     ¬ IsCoboundary z2Add false z2Add id 3 α3 ∧
     IsCoboundary Gmul false z2Add id 3 (infMap Prod.snd 3 α3) ∧
     IsCocycle (prodMul z2Add z2Add) false z2Add id 3 α3' ∧
     ¬ IsCoboundary (prodMul z2Add z2Add) false z2Add id 3 α3' ∧
     IsCoboundary (prodMul Gmul z2Add) false z2Add id 3
       (infMap (prodHom (Prod.snd : Bool × Bool → Bool) id) 3 α3')) := by
  sorry

end OMA.S_mo_262820
