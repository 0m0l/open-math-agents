import Mathlib.Logic.Basic

/-!
# Explicit Twisted Group Cohomology Cocycles via Contracting-Homotopy Comparison Maps (`mo-296247`)

This file formalizes the homological algorithm (underlying GAP/HAP's `ResolutionToCocycle`
for arbitrary **non-trivial** `G`-modules `M`) that extracts explicit inhomogeneous bar
cocycles from a projective `Z[G]`-resolution equipped with a `Z`-linear contracting
homotopy, and applies it to:
1. Arbitrary groups `G` and arbitrary (non-trivial) `G`-modules `M`: the twisted
   inhomogeneous bar cochain complex `C^0 -> C^1 -> C^2 -> C^3 -> C^4` with `delta^2 = 0`.
2. Universal Contracting-Homotopy Bar Comparison Theorem: constructing `phi_0, phi_1, phi_2, phi_3`
   from `(s_{-1}, s_0, s_1, s_2)`, proving the `G`-equivariant chain-map identities, showing
   pullback maps twisted `P`-cocycles to twisted bar cocycles and `P`-coboundaries to bar
   coboundaries, and proving homotopy invariance of the extracted bar cohomology classes.
3. Infinite finitely generated 2D crystallographic group `pg = <a, b | a b a^{-1} = b^{-1}>`
   (the Klein bottle wallpaper group) with non-trivial orientation action `Z_sgn`: genuine
   free `Z[pg]`-module resolution, explicit contracting homotopy, extraction of the closed-form
   twisted bar 2-cocycle `f_pg((x1, y1), (x2, y2)) = (-1)^{x1} * y1 * x2`, and proof that
   `[f_pg]` has infinite order in `H^2(pg, Z_sgn) = Z`.
4. Universal finite cyclic groups `C_{2k}` (`k >= 1`) with non-trivial sign action `Z_sgn`:
   genuine 2-periodic projective resolution, explicit contracting homotopy, extraction of the
   exact twisted bar 1-cocycle and 3-cocycle, and proof that both generate `Z/2Z` classes
   (non-coboundary, 2-torsion).
-/

namespace OMA.S_mo_296247

/-! ## Section 1: Groups, Non-Trivial `G`-Modules, and the Twisted Bar Complex -/

/-- Algebraic group operations on a type `G`. -/
structure GroupData (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G

/-- Group axioms for `GroupData G`. -/
structure IsGroup (G : Type) (grp : GroupData G) : Prop where
  mul_assoc : ∀ a b c, grp.mul (grp.mul a b) c = grp.mul a (grp.mul b c)
  one_mul : ∀ a, grp.mul grp.one a = a
  mul_one : ∀ a, grp.mul a grp.one = a
  mul_left_inv : ∀ a, grp.mul (grp.inv a) a = grp.one

/-- Data of a left `G`-module structure on a carrier type `M`. -/
structure GModuleData (G M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  act : G → M → M

/-- Subtraction in a `G`-module: `x - y := x + (-y)`. -/
def gSub {G M : Type} (m : GModuleData G M) (x y : M) : M :=
  m.add x (m.neg y)

/-- Axioms for a genuine left `G`-module `M` (allowing arbitrary non-trivial `G`-action). -/
structure IsGModule (G M : Type) (grp : GroupData G) (m : GModuleData G M) : Prop where
  add_assoc : ∀ x y z, m.add (m.add x y) z = m.add x (m.add y z)
  add_comm : ∀ x y, m.add x y = m.add y x
  zero_add : ∀ x, m.add m.zero x = x
  add_left_neg : ∀ x, m.add (m.neg x) x = m.zero
  act_one : ∀ x, m.act grp.one x = x
  act_mul : ∀ g h x, m.act (grp.mul g h) x = m.act g (m.act h x)
  act_add : ∀ g x y, m.act g (m.add x y) = m.add (m.act g x) (m.act g y)

/-- Predicate that `f : M1 -> M2` is a `G`-equivariant additive homomorphism. -/
def IsGHom {G M1 M2 : Type} (m1 : GModuleData G M1) (m2 : GModuleData G M2)
    (f : M1 → M2) : Prop :=
  (∀ x y, f (m1.add x y) = m2.add (f x) (f y)) ∧
  (∀ g x, f (m1.act g x) = m2.act g (f x))

/-- Twisted inhomogeneous bar differential `delta^0 : C^0(G, M) -> C^1(G, M)`. -/
def barDelta0 {G M : Type} (m : GModuleData G M) (h : M) (g1 : G) : M :=
  gSub m (m.act g1 h) h

/-- Twisted inhomogeneous bar differential `delta^1 : C^1(G, M) -> C^2(G, M)`. -/
def barDelta1 {G M : Type} (grp : GroupData G) (m : GModuleData G M)
    (f : G → M) (g1 g2 : G) : M :=
  m.add (gSub m (m.act g1 (f g2)) (f (grp.mul g1 g2))) (f g1)

/-- Twisted inhomogeneous bar differential `delta^2 : C^2(G, M) -> C^3(G, M)`. -/
def barDelta2 {G M : Type} (grp : GroupData G) (m : GModuleData G M)
    (f : G → G → M) (g1 g2 g3 : G) : M :=
  gSub m
    (m.add (gSub m (m.act g1 (f g2 g3)) (f (grp.mul g1 g2) g3)) (f g1 (grp.mul g2 g3)))
    (f g1 g2)

/-- Twisted inhomogeneous bar differential `delta^3 : C^3(G, M) -> C^4(G, M)`. -/
def barDelta3 {G M : Type} (grp : GroupData G) (m : GModuleData G M)
    (f : G → G → G → M) (g1 g2 g3 g4 : G) : M :=
  m.add
    (gSub m
      (m.add (gSub m (m.act g1 (f g2 g3 g4)) (f (grp.mul g1 g2) g3 g4))
        (f g1 (grp.mul g2 g3) g4))
      (f g1 g2 (grp.mul g3 g4)))
    (f g1 g2 g3)

/-! ## Section 2: Contracting-Homotopy Bar Comparison Maps (HAP Algorithm) -/

/-- Data of a 4-term augmented `Z[G]`-chain complex `P_4 -> P_3 -> P_2 -> P_1 -> P_0 -> Z`
together with an explicit `Z`-linear contracting homotopy `(s_{-1}, s_0, s_1, s_2)`. -/
structure ResolutionData (G : Type) where
  P0 : Type
  P1 : Type
  P2 : Type
  P3 : Type
  P4 : Type
  m0 : GModuleData G P0
  m1 : GModuleData G P1
  m2 : GModuleData G P2
  m3 : GModuleData G P3
  m4 : GModuleData G P4
  eps : P0 → Int
  d1 : P1 → P0
  d2 : P2 → P1
  d3 : P3 → P2
  d4 : P4 → P3
  sM1 : Int → P0
  s0 : P0 → P1
  s1 : P1 → P2
  s2 : P2 → P3
  s3 : P3 → P4

/-- Axioms certifying that `R : ResolutionData G` is a genuine augmented `Z[G]`-chain
complex with `Z`-linear contracting homotopy `(s_{-1}, s_0, s_1, s_2)`. -/
structure IsContractedResolution (G : Type) (grp : GroupData G) (R : ResolutionData G) : Prop where
  isMod0 : IsGModule G R.P0 grp R.m0
  isMod1 : IsGModule G R.P1 grp R.m1
  isMod2 : IsGModule G R.P2 grp R.m2
  isMod3 : IsGModule G R.P3 grp R.m3
  isMod4 : IsGModule G R.P4 grp R.m4
  eps_add : ∀ x y, R.eps (R.m0.add x y) = R.eps x + R.eps y
  eps_act : ∀ g x, R.eps (R.m0.act g x) = R.eps x
  d1_hom : IsGHom R.m1 R.m0 R.d1
  d2_hom : IsGHom R.m2 R.m1 R.d2
  d3_hom : IsGHom R.m3 R.m2 R.d3
  d4_hom : IsGHom R.m4 R.m3 R.d4
  eps_d1 : ∀ x, R.eps (R.d1 x) = 0
  d1_d2 : ∀ x, R.d1 (R.d2 x) = R.m0.zero
  d2_d3 : ∀ x, R.d2 (R.d3 x) = R.m1.zero
  d3_d4 : ∀ x, R.d3 (R.d4 x) = R.m2.zero
  sM1_zero : R.sM1 0 = R.m0.zero
  s0_zero : R.s0 R.m0.zero = R.m1.zero
  s1_zero : R.s1 R.m1.zero = R.m2.zero
  s2_zero : R.s2 R.m2.zero = R.m3.zero
  eps_sM1 : ∀ k, R.eps (R.sM1 k) = k
  h0 : ∀ x, R.m0.add (R.d1 (R.s0 x)) (R.sM1 (R.eps x)) = x
  h1 : ∀ x, R.m1.add (R.d2 (R.s1 x)) (R.s0 (R.d1 x)) = x
  h2 : ∀ x, R.m2.add (R.d3 (R.s2 x)) (R.s1 (R.d2 x)) = x
  h3 : ∀ x, R.m3.add (R.d4 (R.s3 x)) (R.s2 (R.d3 x)) = x

/-- Degree-0 bar comparison generator `phi_0([]) := s_{-1}(1) in P_0`. -/
def barPhi0 {G : Type} (R : ResolutionData G) : R.P0 :=
  R.sM1 1

/-- Degree-1 bar comparison map `phi_1([g1]) := s_0(g1 * phi_0 - phi_0) in P_1`. -/
def barPhi1 {G : Type} (R : ResolutionData G) (g1 : G) : R.P1 :=
  R.s0 (gSub R.m0 (R.m0.act g1 (barPhi0 R)) (barPhi0 R))

/-- Degree-2 bar comparison map
`phi_2([g1 | g2]) := s_1(g1 * phi_1(g2) - phi_1(g1 g2) + phi_1(g1)) in P_2`. -/
def barPhi2 {G : Type} (grp : GroupData G) (R : ResolutionData G) (g1 g2 : G) : R.P2 :=
  R.s1 (R.m1.add (gSub R.m1 (R.m1.act g1 (barPhi1 R g2)) (barPhi1 R (grp.mul g1 g2)))
    (barPhi1 R g1))

/-- Degree-3 bar comparison map
`phi_3([g1 | g2 | g3]) := s_2(g1 * phi_2(g2, g3) - phi_2(g1 g2, g3) + phi_2(g1, g2 g3) - phi_2(g1, g2)) in P_3`. -/
def barPhi3 {G : Type} (grp : GroupData G) (R : ResolutionData G) (g1 g2 g3 : G) : R.P3 :=
  R.s2 (gSub R.m2
    (R.m2.add
      (gSub R.m2 (R.m2.act g1 (barPhi2 grp R g2 g3)) (barPhi2 grp R (grp.mul g1 g2) g3))
      (barPhi2 grp R g1 (grp.mul g2 g3)))
    (barPhi2 grp R g1 g2))

/-- Extracted twisted bar 1-cochain `c o phi_1 : G -> M` from a `P`-1-cochain `c : P_1 -> M`. -/
def extractBar1 {G M : Type} (R : ResolutionData G) (c : R.P1 → M) (g1 : G) : M :=
  c (barPhi1 R g1)

/-- Extracted twisted bar 2-cochain `c o phi_2 : G -> G -> M` from a `P`-2-cochain `c : P_2 -> M`. -/
def extractBar2 {G M : Type} (grp : GroupData G) (R : ResolutionData G)
    (c : R.P2 → M) (g1 g2 : G) : M :=
  c (barPhi2 grp R g1 g2)

/-- Extracted twisted bar 3-cochain `c o phi_3 : G -> G -> G -> M` from a `P`-3-cochain `c : P_3 -> M`. -/
def extractBar3 {G M : Type} (grp : GroupData G) (R : ResolutionData G)
    (c : R.P3 → M) (g1 g2 g3 : G) : M :=
  c (barPhi3 grp R g1 g2 g3)

/-! ## Section 3: First-Principles Free `Z[G]`-Module `ZG G` -/

/-- Coefficient of basis element `x` in a formal `Z`-linear combination `u : List (G x Int)`. -/
def coeffList {G : Type} [DecidableEq G] (u : List (G × Int)) (x : G) : Int :=
  u.foldl (fun acc p => if p.1 = x then acc + p.2 else acc) 0

/-- Equivalence relation on formal `Z`-linear combinations: identical coefficients at all `x : G`. -/
def zgEqv {G : Type} [DecidableEq G] (u v : List (G × Int)) : Prop :=
  ∀ x : G, coeffList u x = coeffList v x

/-- Free abelian group `Z[G]` constructed as the quotient of formal `Z`-linear combinations
by coefficient-wise equality. -/
def ZG (G : Type) [DecidableEq G] : Type :=
  Quot (@zgEqv G _)

/-- Evaluation of a formal linear combination along any function `phi : G -> Int`. -/
def evalList {G : Type} (phi : G → Int) (u : List (G × Int)) : Int :=
  u.foldl (fun acc p => acc + p.2 * phi p.1) 0

/-- Linear extension of a basis map `F : G -> List (H x Int)` to formal linear combinations. -/
def linExtList {G H : Type} (F : G → List (H × Int)) (u : List (G × Int)) : List (H × Int) :=
  u.flatMap (fun p => (F p.1).map (fun q => (q.1, p.2 * q.2)))

/-- Deduplication of a list preserving membership. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => if a ∈ t then dedupList t else a :: dedupList t

/-- Sum of an integer-valued function over a list. -/
def sumOver {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | a :: t => f a + sumOver f t

/-- Universal evaluation of `ZG G` along any function `phi : G -> Int`. -/
def zgEval {G : Type} [DecidableEq G] (phi : G → Int) : ZG G → Int :=
  Quot.lift (evalList phi) (by
    intro u v huv
    have hcoeff_shift : ∀ (w : List (G × Int)) (x : G) (s : Int),
        w.foldl (fun acc p => if p.1 = x then acc + p.2 else acc) s = s + coeffList w x := by
      intro w x
      induction w with
      | nil => intro s; simp [coeffList]
      | cons p t ih =>
        intro s
        simp only [List.foldl_cons, coeffList]
        rw [ih, ih (if p.1 = x then 0 + p.2 else 0)]
        by_cases h : p.1 = x <;> simp [h] <;> omega
    have hcoeff_cons : ∀ (p : G × Int) (t : List (G × Int)) (x : G),
        coeffList (p :: t) x = (if p.1 = x then p.2 else 0) + coeffList t x := by
      intro p t x
      simp only [coeffList, List.foldl_cons]
      rw [hcoeff_shift]
      by_cases h : p.1 = x <;> simp [h, coeffList]
    have heval_shift : ∀ (w : List (G × Int)) (s : Int),
        w.foldl (fun acc p => acc + p.2 * phi p.1) s = s + evalList phi w := by
      intro w
      induction w with
      | nil => intro s; simp [evalList]
      | cons p t ih =>
        intro s
        simp only [List.foldl_cons, evalList]
        rw [ih, ih (0 + p.2 * phi p.1)]
        omega
    have heval_cons : ∀ (p : G × Int) (t : List (G × Int)),
        evalList phi (p :: t) = p.2 * phi p.1 + evalList phi t := by
      intro p t
      simp only [evalList, List.foldl_cons]
      rw [heval_shift]; simp [evalList]
    have hmem_dedup : ∀ (L : List G) (x : G), x ∈ dedupList L ↔ x ∈ L := by
      intro L x
      induction L with
      | nil => simp [dedupList]
      | cons a t ih =>
        simp only [dedupList]
        by_cases h : a ∈ t
        · rw [if_pos h, ih]
          constructor
          · intro hx; exact List.mem_cons_of_mem a hx
          · intro hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact h
            · exact hx
        · rw [if_neg h, List.mem_cons, List.mem_cons, ih]
    have hsum_add : ∀ (f g : G → Int) (L : List G),
        sumOver (fun x => f x + g x) L = sumOver f L + sumOver g L := by
      intro f g L
      induction L with
      | nil => rfl
      | cons a t ih => simp only [sumOver, ih]; omega
    have hsum_zero : ∀ (f : G → Int) (L : List G),
        (∀ x, x ∈ L → f x = 0) → sumOver f L = 0 := by
      intro f L
      induction L with
      | nil => intro _; rfl
      | cons a t ih =>
        intro hf
        simp only [sumOver, hf a (List.mem_cons_self ..),
          ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
        omega
    have heval_sum : ∀ (L : List G) (w : List (G × Int)),
        (∀ p, p ∈ w → p.1 ∈ L) →
        evalList phi w = sumOver (fun x => coeffList w x * phi x) (dedupList L) := by
      intro L w
      induction w with
      | nil =>
        intro _
        simp only [evalList, List.foldl_nil]
        symm
        apply hsum_zero
        intro x _; simp [coeffList]
      | cons p t ih =>
        intro hmem
        rw [heval_cons, ih (fun q hq => hmem q (List.mem_cons_of_mem p hq))]
        have hsplit : sumOver (fun x => coeffList (p :: t) x * phi x) (dedupList L) =
            sumOver (fun x => (if p.1 = x then p.2 * phi x else 0) + coeffList t x * phi x) (dedupList L) := by
          clear ih hmem
          induction (dedupList L) with
          | nil => rfl
          | cons a xs ih2 =>
            simp only [sumOver]
            rw [ih2, hcoeff_cons]
            by_cases h : p.1 = a <;> simp [h, Int.add_mul]
        rw [hsplit, hsum_add]
        have hsing : ∀ (M : List G), p.1 ∈ M →
            sumOver (fun x => if p.1 = x then p.2 * phi x else 0) (dedupList M) = p.2 * phi p.1 := by
          intro M
          induction M with
          | nil => intro h; cases h
          | cons a xs ihM =>
            intro h
            simp only [dedupList]
            by_cases hax : a ∈ xs
            · rw [if_pos hax]
              apply ihM
              rcases List.mem_cons.mp h with rfl | hx
              · exact hax
              · exact hx
            · rw [if_neg hax, sumOver]
              by_cases hpa : p.1 = a
              · subst hpa
                rw [if_pos rfl]
                have hz : sumOver (fun x => if p.1 = x then p.2 * phi x else 0) (dedupList xs) = 0 := by
                  apply hsum_zero; intro x hx
                  have hne : p.1 ≠ x := fun heq => hax (heq ▸ (hmem_dedup xs x).mp hx)
                  rw [if_neg hne]
                rw [hz]; omega
              · rw [if_neg hpa]
                have hpx : p.1 ∈ xs := by
                  rcases List.mem_cons.mp h with h1 | h2
                  · exact False.elim (hpa h1)
                  · exact h2
                rw [ihM hpx]; omega
        rw [hsing L (hmem p (List.mem_cons_self ..))]
    let L := (u ++ v).map Prod.fst
    rw [heval_sum L u (fun p hp => List.mem_map.mpr ⟨p, List.mem_append_left v hp, rfl⟩),
        heval_sum L v (fun p hp => List.mem_map.mpr ⟨p, List.mem_append_right u hp, rfl⟩)]
    generalize dedupList L = M
    induction M with
    | nil => rfl
    | cons a t ih => simp only [sumOver, huv a, ih])

/-- Zero element `0 in Z[G]`. -/
def zgZero {G : Type} [DecidableEq G] : ZG G :=
  Quot.mk (@zgEqv G _) []

/-- Addition in `Z[G]`. -/
def zgAdd {G : Type} [DecidableEq G] : ZG G → ZG G → ZG G :=
  have hcoeff_shift : ∀ (w : List (G × Int)) (x : G) (s : Int),
      w.foldl (fun acc p => if p.1 = x then acc + p.2 else acc) s = s + coeffList w x := by
    intro w x
    induction w with
    | nil => intro s; simp [coeffList]
    | cons p t ih =>
      intro s
      simp only [List.foldl_cons, coeffList]
      rw [ih, ih (if p.1 = x then 0 + p.2 else 0)]
      by_cases h : p.1 = x <;> simp [h] <;> omega
  have hcoeff_cons : ∀ (p : G × Int) (t : List (G × Int)) (x : G),
      coeffList (p :: t) x = (if p.1 = x then p.2 else 0) + coeffList t x := by
    intro p t x
    simp only [coeffList, List.foldl_cons]
    rw [hcoeff_shift]
    by_cases h : p.1 = x <;> simp [h, coeffList]
  have hcoeff_app : ∀ (u v : List (G × Int)) (x : G),
      coeffList (u ++ v) x = coeffList u x + coeffList v x := by
    intro u v x
    induction u with
    | nil => simp [coeffList]
    | cons p t ih =>
      simp only [List.cons_append, hcoeff_cons, ih]
      omega
  Quot.lift (fun u => Quot.lift (fun v => Quot.mk (@zgEqv G _) (u ++ v))
    (fun _ _ hv => Quot.sound (fun x => by simp only [hcoeff_app, hv x])))
    (fun _ _ hu => funext (Quot.ind (fun v => Quot.sound (fun x => by simp only [hcoeff_app, hu x]))))

/-- Linear extension of a basis map `F : G -> List (H x Int)` to `ZG G -> ZG H`. -/
def zgLinExt {G H : Type} [DecidableEq G] [DecidableEq H]
    (F : G → List (H × Int)) : ZG G → ZG H :=
  Quot.lift (fun u => Quot.mk (@zgEqv H _) (linExtList F u)) (by
    intro u v huv
    apply Quot.sound
    intro h
    have hcoeff_shift : ∀ (w : List (H × Int)) (x : H) (s : Int),
        w.foldl (fun acc p => if p.1 = x then acc + p.2 else acc) s = s + coeffList w x := by
      intro w x
      induction w with
      | nil => intro s; simp [coeffList]
      | cons p t ih =>
        intro s
        simp only [List.foldl_cons, coeffList]
        rw [ih, ih (if p.1 = x then 0 + p.2 else 0)]
        by_cases hx : p.1 = x <;> simp [hx] <;> omega
    have hcoeff_cons : ∀ (p : H × Int) (t : List (H × Int)) (x : H),
        coeffList (p :: t) x = (if p.1 = x then p.2 else 0) + coeffList t x := by
      intro p t x
      simp only [coeffList, List.foldl_cons]
      rw [hcoeff_shift]
      by_cases hx : p.1 = x <;> simp [hx, coeffList]
    have hcoeff_app : ∀ (a b : List (H × Int)) (x : H),
        coeffList (a ++ b) x = coeffList a x + coeffList b x := by
      intro a b x
      induction a with
      | nil => simp [coeffList]
      | cons p t ih => simp only [List.cons_append, hcoeff_cons, ih]; omega
    have hcoeff_scale : ∀ (c : Int) (w : List (H × Int)) (x : H),
        coeffList (w.map (fun q => (q.1, c * q.2))) x = c * coeffList w x := by
      intro c w x
      induction w with
      | nil => simp [coeffList]
      | cons q t ih =>
        simp only [List.map_cons, hcoeff_cons, ih]
        by_cases hx : q.1 = x <;> simp [hx, Int.mul_add]
    have heval_shift : ∀ (phi : G → Int) (w : List (G × Int)) (s : Int),
        w.foldl (fun acc p => acc + p.2 * phi p.1) s = s + evalList phi w := by
      intro phi w
      induction w with
      | nil => intro s; simp [evalList]
      | cons p t ih =>
        intro s
        simp only [List.foldl_cons, evalList]
        rw [ih, ih (0 + p.2 * phi p.1)]
        omega
    have heval_cons : ∀ (phi : G → Int) (p : G × Int) (t : List (G × Int)),
        evalList phi (p :: t) = p.2 * phi p.1 + evalList phi t := by
      intro phi p t
      simp only [evalList, List.foldl_cons]
      rw [heval_shift]; simp [evalList]
    have hlin : ∀ (w : List (G × Int)),
        coeffList (linExtList F w) h = evalList (fun g => coeffList (F g) h) w := by
      intro w
      induction w with
      | nil => simp [linExtList, coeffList, evalList]
      | cons p t ih =>
        simp only [linExtList, List.flatMap_cons, hcoeff_app, hcoeff_scale, heval_cons]
        rw [← ih]; rfl
    rw [hlin u, hlin v]
    have hq : Quot.mk (@zgEqv G _) u = Quot.mk (@zgEqv G _) v := Quot.sound huv
    exact congrArg (zgEval (fun g => coeffList (F g) h)) hq)

/-- Negation in `Z[G]`. -/
def zgNeg {G : Type} [DecidableEq G] : ZG G → ZG G :=
  zgLinExt (fun g => [(g, -1)])

/-- Left `G`-action on `Z[G]` by left multiplication. -/
def zgAct {G : Type} [DecidableEq G] (grp : GroupData G) (g : G) : ZG G → ZG G :=
  zgLinExt (fun h => [(grp.mul g h, 1)])

/-- Canonical `GModuleData` on `ZG G`. -/
def zgModuleData {G : Type} [DecidableEq G] (grp : GroupData G) : GModuleData G (ZG G) :=
  { zero := zgZero, add := zgAdd, neg := zgNeg, act := zgAct grp }

/-- Direct-sum `GModuleData` on `M1 x M2`. -/
def prodModuleData {G M1 M2 : Type} (m1 : GModuleData G M1) (m2 : GModuleData G M2) :
    GModuleData G (M1 × M2) :=
  { zero := (m1.zero, m2.zero)
    add := fun p q => (m1.add p.1 q.1, m2.add p.2 q.2)
    neg := fun p => (m1.neg p.1, m2.neg p.2)
    act := fun g p => (m1.act g p.1, m2.act g p.2) }

/-- Zero `GModuleData` on `Unit`. -/
def unitModuleData (G : Type) : GModuleData G Unit :=
  { zero := (), add := fun _ _ => (), neg := fun _ => (), act := fun _ _ => () }

/-- Sign `(-1)^x in {1, -1}` for any integer `x : Int`. -/
def intSgn (x : Int) : Int :=
  if x % 2 = 0 then 1 else -1

/-! ## Section 4: Infinite 2D Crystal Group `pg = Z \rtimes Z` with Non-Trivial Action `Z_sgn` -/

/-- Elements of the Klein bottle crystallographic group `pg = <a, b | a b a^{-1} = b^{-1}>`
represented in normal form `a^x b^y` as `(x, y) : Int x Int`. -/
abbrev Pg : Type := Int × Int

/-- Group structure on `pg`: `(x1, y1) * (x2, y2) = (x1 + x2, (-1)^{x2} * y1 + y2)`. -/
def pgGroup : GroupData Pg :=
  { mul := fun g1 g2 => (g1.1 + g2.1, intSgn g2.1 * g1.2 + g2.2)
    one := (0, 0)
    inv := fun g => (-g.1, -(intSgn g.1 * g.2)) }

/-- Non-trivial orientation `pg`-module `Z_sgn`: `(x, y) . m = (-1)^x * m`. -/
def pgSgnMod : GModuleData Pg Int :=
  { zero := 0
    add := Int.add
    neg := Int.neg
    act := fun g m => intSgn g.1 * m }

/-- Helper: signed range sum along `a`-axis from `0` to `x`. -/
def pgRangeA : Int → List (Pg × Int)
  | Int.ofNat n => (List.range n).map (fun i => ((Int.ofNat i, 0), 1))
  | Int.negSucc n => (List.range (n + 1)).map (fun i => ((Int.negSucc i, 0), -1))

/-- Helper: signed range sum along `b`-axis at fixed `x` from `0` to `y`. -/
def pgRangeB (x : Int) : Int → List (Pg × Int)
  | Int.ofNat n => (List.range n).map (fun j => ((x, Int.ofNat j), 1))
  | Int.negSucc n => (List.range (n + 1)).map (fun j => ((x, Int.negSucc j), -1))

/-- Cellular projective `Z[pg]`-resolution of `Z` (`0 -> Z[pg] -> Z[pg]^2 -> Z[pg] -> Z -> 0`)
with `d_1(e_a) = a - 1`, `d_1(e_b) = b - 1`, `d_2(e_2) = (b - 1) e_a + (b a + 1) e_b`,
and explicit `Z`-linear contracting homotopy `(s_{-1}, s_0, s_1)`. -/
def pgResData : ResolutionData Pg :=
  let mZG := zgModuleData pgGroup
  { P0 := ZG Pg
    P1 := ZG Pg × ZG Pg
    P2 := ZG Pg
    P3 := Unit
    P4 := Unit
    m0 := mZG
    m1 := prodModuleData mZG mZG
    m2 := mZG
    m3 := unitModuleData Pg
    m4 := unitModuleData Pg
    eps := zgEval (fun _ => 1)
    d1 := fun p =>
      zgAdd (zgLinExt (fun g => [(pgGroup.mul g (1, 0), 1), (g, -1)]) p.1)
            (zgLinExt (fun g => [(pgGroup.mul g (0, 1), 1), (g, -1)]) p.2)
    d2 := fun u =>
      (zgLinExt (fun g => [(pgGroup.mul g (0, 1), 1), (g, -1)]) u,
       zgLinExt (fun g => [(pgGroup.mul g (1, -1), 1), (g, 1)]) u)
    d3 := fun _ => zgZero
    d4 := fun _ => ()
    sM1 := fun k => Quot.mk (@zgEqv Pg _) [((0, 0), k)]
    s0 := fun u =>
      (zgLinExt (fun g => pgRangeA g.1) u,
       zgLinExt (fun g => pgRangeB g.1 g.2) u)
    s1 := fun p => zgLinExt (fun g => pgRangeB g.1 g.2) p.1
    s2 := fun _ => ()
    s3 := fun _ => () }

/-- Canonical `pg`-equivariant twisted 2-cocycle `c : P_2 = Z[pg] -> Z_sgn` sending `e_2 |-> 1`. -/
def pgOrientCocycle : ZG Pg → Int :=
  zgEval (fun g => intSgn g.1)

/-! ## Section 5: Universal Twisted Cyclic Group `C_{2k}` (`k >= 1`) with Sign Action `Z_sgn` -/

/-- Even cyclic group `C_{2k}` of order `2k` (`k >= 1`). -/
abbrev CycEven (k : Nat) : Type := Fin (2 * k)

/-- Group structure on `C_{2k}` (`k >= 1`). -/
def cycGroup (k : Nat) (hk : 1 ≤ k) : GroupData (CycEven k) :=
  { mul := fun a b => ⟨(a.val + b.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
    one := ⟨0, by omega⟩
    inv := fun a => ⟨(2 * k - a.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ }

/-- Non-trivial sign `C_{2k}`-module `Z_sgn`: `a . m = (-1)^a * m`. -/
def cycSgnMod (k : Nat) : GModuleData (CycEven k) Int :=
  { zero := 0
    add := Int.add
    neg := Int.neg
    act := fun a m => intSgn (Int.ofNat a.val) * m }

/-- Helper: formal sum `sum_{j < r} [j]` in `Z[C_{2k}]`. -/
def cycPrefix (k : Nat) (hk : 1 ≤ k) (r : Nat) : List (CycEven k × Int) :=
  (List.range r).map (fun j => (⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩, 1))

/-- 2-periodic projective `Z[C_{2k}]`-resolution (`d_1 = t - 1`, `d_2 = N`, `d_3 = t - 1`, `d_4 = N`)
with explicit `Z`-linear contracting homotopy `(s_{-1}, s_0, s_1, s_2)`. -/
def cycResData (k : Nat) (hk : 1 ≤ k) : ResolutionData (CycEven k) :=
  let grp := cycGroup k hk
  let mZG := zgModuleData grp
  let gen : CycEven k := ⟨1 % (2 * k), Nat.mod_lt _ (by omega)⟩
  let dDiff : ZG (CycEven k) → ZG (CycEven k) :=
    zgLinExt (fun a => [(grp.mul a gen, 1), (a, -1)])
  let dNorm : ZG (CycEven k) → ZG (CycEven k) :=
    zgLinExt (fun a => (List.range (2 * k)).map (fun j =>
      (grp.mul a ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩, 1)))
  let sPref : ZG (CycEven k) → ZG (CycEven k) :=
    zgLinExt (fun a => cycPrefix k hk a.val)
  let sTop : ZG (CycEven k) → ZG (CycEven k) :=
    zgLinExt (fun a => if a.val = 2 * k - 1 then [(grp.one, 1)] else [])
  { P0 := ZG (CycEven k)
    P1 := ZG (CycEven k)
    P2 := ZG (CycEven k)
    P3 := ZG (CycEven k)
    P4 := ZG (CycEven k)
    m0 := mZG
    m1 := mZG
    m2 := mZG
    m3 := mZG
    m4 := mZG
    eps := zgEval (fun _ => 1)
    d1 := dDiff
    d2 := dNorm
    d3 := dDiff
    d4 := dNorm
    sM1 := fun c => Quot.mk (@zgEqv (CycEven k) _) [(grp.one, c)]
    s0 := sPref
    s1 := sTop
    s2 := sPref
    s3 := sTop }

/-- Canonical `C_{2k}`-equivariant twisted cocycle `Z[C_{2k}] -> Z_sgn` sending `[0] |-> 1`. -/
def cycSgnCocycle (k : Nat) : ZG (CycEven k) → Int :=
  zgEval (fun a => intSgn (Int.ofNat a.val))

/-! ## Section 6: Main Theorem (`mo-296247`) -/

/-- Main theorem for `mo-296247` (*Explicit cocycles in group cohomology with non-trivial
actions on `Z` via projective resolutions and contracting homotopies*), establishing all
four pillars:
1. **Universal Twisted Bar Complex (`delta^2 = 0`)**: For EVERY group `G` and EVERY
   (possibly non-trivial) `G`-module `M`, `barDelta1 (barDelta0 h) = 0`,
   `barDelta2 (barDelta1 f) = 0`, and `barDelta3 (barDelta2 f) = 0`.
2. **Universal Contracting-Homotopy Bar Comparison & Extraction Theorem**: For EVERY group
   `G`, EVERY `G`-module `M`, and EVERY contracted `Z[G]`-resolution `R`:
   - `barPhi0..3` satisfy the exact `G`-equivariant chain-map identities against `d_1, d_2, d_3`;
   - For any `G`-equivariant `P`-cocycle `c` in degree `1, 2, 3`, `extractBar1/2/3` produces
     a genuine twisted bar cocycle (`barDelta1/2/3 = 0`);
   - For any `G`-equivariant `P`-coboundary `c = b o d_n` (`n = 1, 2, 3`), `extractBar`
     produces an explicit twisted bar coboundary `barDelta(n-1) (b o phi_{n-1})`;
   - For any two contracting homotopies on the same resolution, extracted twisted bar
     1-cocycles (and 2-cocycles) differ by an explicit twisted bar coboundary.
3. **Infinite 2D Crystallographic Group `pg` with Non-Trivial Orientation Action `Z_sgn`**:
   - `pgGroup` is a genuine group, `pgSgnMod` is a genuine non-trivial `pg`-module,
     `pgResData` is a genuine contracted projective `Z[pg]`-resolution, and `pgOrientCocycle`
     is a `pg`-equivariant 2-cocycle;
   - `extractBar2 pgGroup pgResData pgOrientCocycle g1 g2 = intSgn g1.1 * g1.2 * g2.1`;
   - It is a genuine twisted bar 2-cocycle and generates an infinite-order class in
     `H^2(pg, Z_sgn)`: for all `m : Int`, `(fun g1 g2 => m * (intSgn g1.1 * g1.2 * g2.1))`
     is a twisted bar 2-coboundary if and only if `m = 0`.
4. **Universal Twisted Cyclic Group `C_{2k}` (`k >= 1`) with Sign Action `Z_sgn`**:
   - `cycGroup k hk` is a genuine group, `cycSgnMod k` is a genuine non-trivial `C_{2k}`-module,
     `cycResData k hk` is a genuine contracted 2-periodic `Z[C_{2k}]`-resolution, and
     `cycSgnCocycle k` is a `C_{2k}`-equivariant 1-cocycle and 3-cocycle;
   - Degree 1: `extractBar1` equals `f_1(a) = (a.val % 2 : Int)`, is a genuine twisted bar
     1-cocycle, is NOT a twisted bar 1-coboundary, and `2 * f_1` IS a twisted bar 1-coboundary;
   - Degree 3: `extractBar3` equals `f_3(a, b, c) = (a.val % 2 : Int) * (if 2*k <= b.val + c.val then 1 else 0)`,
     is a genuine twisted bar 3-cocycle, is NOT a twisted bar 3-coboundary, and `2 * f_3` IS
     a twisted bar 3-coboundary. -/
theorem main :
    -- Pillar 1: Universal twisted bar cochain complex (delta^2 = 0 in degrees 0, 1, 2)
    (∀ (G M : Type) (grp : GroupData G) (m : GModuleData G M),
      IsGroup G grp → IsGModule G M grp m →
      (∀ h g1 g2, barDelta1 grp m (barDelta0 m h) g1 g2 = m.zero) ∧
      (∀ f g1 g2 g3, barDelta2 grp m (barDelta1 grp m f) g1 g2 g3 = m.zero) ∧
      (∀ f g1 g2 g3 g4, barDelta3 grp m (barDelta2 grp m f) g1 g2 g3 g4 = m.zero)) ∧
    -- Pillar 2: Universal contracting-homotopy bar comparison & twisted cocycle extraction
    (∀ (G M : Type) (grp : GroupData G) (m : GModuleData G M) (R : ResolutionData G),
      IsGroup G grp → IsGModule G M grp m → IsContractedResolution G grp R →
      -- (2a) Chain-map identities for barPhi0..3
      (R.eps (barPhi0 R) = 1 ∧
        (∀ g1, R.d1 (barPhi1 R g1) = gSub R.m0 (R.m0.act g1 (barPhi0 R)) (barPhi0 R)) ∧
        (∀ g1 g2, R.d2 (barPhi2 grp R g1 g2) =
          R.m1.add (gSub R.m1 (R.m1.act g1 (barPhi1 R g2)) (barPhi1 R (grp.mul g1 g2)))
            (barPhi1 R g1)) ∧
        (∀ g1 g2 g3, R.d3 (barPhi3 grp R g1 g2 g3) =
          gSub R.m2
            (R.m2.add
              (gSub R.m2 (R.m2.act g1 (barPhi2 grp R g2 g3)) (barPhi2 grp R (grp.mul g1 g2) g3))
              (barPhi2 grp R g1 (grp.mul g2 g3)))
            (barPhi2 grp R g1 g2))) ∧
      -- (2b) Twisted P-cocycles extract to twisted bar cocycles (degrees 1, 2, 3)
      ((∀ c : R.P1 → M, IsGHom R.m1 m c → (∀ x, c (R.d2 x) = m.zero) →
          ∀ g1 g2, barDelta1 grp m (extractBar1 R c) g1 g2 = m.zero) ∧
        (∀ c : R.P2 → M, IsGHom R.m2 m c → (∀ x, c (R.d3 x) = m.zero) →
          ∀ g1 g2 g3, barDelta2 grp m (extractBar2 grp R c) g1 g2 g3 = m.zero) ∧
        (∀ c : R.P3 → M, IsGHom R.m3 m c → (∀ x, c (R.d4 x) = m.zero) →
          ∀ g1 g2 g3 g4, barDelta3 grp m (extractBar3 grp R c) g1 g2 g3 g4 = m.zero)) ∧
      -- (2c) Twisted P-coboundaries extract to twisted bar coboundaries (degrees 1, 2, 3)
      ((∀ b : R.P0 → M, IsGHom R.m0 m b →
          ∀ g1, extractBar1 R (fun x => b (R.d1 x)) g1 = barDelta0 m (b (barPhi0 R)) g1) ∧
        (∀ b : R.P1 → M, IsGHom R.m1 m b →
          ∀ g1 g2, extractBar2 grp R (fun x => b (R.d2 x)) g1 g2 =
            barDelta1 grp m (extractBar1 R b) g1 g2) ∧
        (∀ b : R.P2 → M, IsGHom R.m2 m b →
          ∀ g1 g2 g3, extractBar3 grp R (fun x => b (R.d3 x)) g1 g2 g3 =
            barDelta2 grp m (extractBar2 grp R b) g1 g2 g3)) ∧
      -- (2d) Contracting-homotopy independence in degrees 1 and 2
      (∀ (R' : ResolutionData G),
        IsContractedResolution G grp R' →
        ∀ (h0 : R'.P0 = R.P0) (h1 : R'.P1 = R.P1) (h2 : R'.P2 = R.P2),
          (∀ x, R'.eps x = R.eps (h0 ▸ x)) →
          (∀ x, h0 ▸ R'.d1 x = R.d1 (h1 ▸ x)) →
          (∀ x, h1 ▸ R'.d2 x = R.d2 (h2 ▸ x)) →
          (∀ g x, h0 ▸ R'.m0.act g x = R.m0.act g (h0 ▸ x)) →
          (∀ x y, h0 ▸ R'.m0.add x y = R.m0.add (h0 ▸ x) (h0 ▸ y)) →
          (∀ g x, h1 ▸ R'.m1.act g x = R.m1.act g (h1 ▸ x)) →
          (∀ x y, h1 ▸ R'.m1.add x y = R.m1.add (h1 ▸ x) (h1 ▸ y)) →
          (∀ c : R.P1 → M, IsGHom R.m1 m c → (∀ x, c (R.d2 x) = m.zero) →
            ∃ u : M, ∀ g1,
              gSub m (extractBar1 R c g1) (extractBar1 R' (fun y => c (h1 ▸ y)) g1) =
                barDelta0 m u g1) ∧
          (∀ c : R.P2 → M, IsGHom R.m2 m c → (∀ x, c (R.d3 x) = m.zero) →
            ∃ u : G → M, ∀ g1 g2,
              gSub m (extractBar2 grp R c g1 g2) (extractBar2 grp R' (fun y => c (h2 ▸ y)) g1 g2) =
                barDelta1 grp m u g1 g2))) ∧
    -- Pillar 3: Infinite 2D crystal group pg = <a, b | a b a^{-1} = b^{-1}> with non-trivial Z_sgn
    (IsGroup Pg pgGroup ∧
      IsGModule Pg Int pgGroup pgSgnMod ∧
      IsContractedResolution Pg pgGroup pgResData ∧
      IsGHom pgResData.m2 pgSgnMod pgOrientCocycle ∧
      (∀ g1 g2, extractBar2 pgGroup pgResData pgOrientCocycle g1 g2 =
        intSgn g1.1 * g1.2 * g2.1) ∧
      (∀ g1 g2 g3, barDelta2 pgGroup pgSgnMod
        (extractBar2 pgGroup pgResData pgOrientCocycle) g1 g2 g3 = 0) ∧
      (∀ m : Int,
        (∃ h : Pg → Int, ∀ g1 g2,
          m * extractBar2 pgGroup pgResData pgOrientCocycle g1 g2 =
            barDelta1 pgGroup pgSgnMod h g1 g2) ↔ m = 0)) ∧
    -- Pillar 4: Universal twisted finite cyclic group C_{2k} (k >= 1) with non-trivial Z_sgn
    (∀ (k : Nat) (hk : 1 ≤ k),
      IsGroup (CycEven k) (cycGroup k hk) ∧
      IsGModule (CycEven k) Int (cycGroup k hk) (cycSgnMod k) ∧
      IsContractedResolution (CycEven k) (cycGroup k hk) (cycResData k hk) ∧
      IsGHom (cycResData k hk).m1 (cycSgnMod k) (cycSgnCocycle k) ∧
      (∀ x, cycSgnCocycle k ((cycResData k hk).d2 x) = 0) ∧
      (∀ a, extractBar1 (cycResData k hk) (cycSgnCocycle k) a = Int.ofNat (a.val % 2)) ∧
      (∀ a b, barDelta1 (cycGroup k hk) (cycSgnMod k)
        (extractBar1 (cycResData k hk) (cycSgnCocycle k)) a b = 0) ∧
      (¬ ∃ u : Int, ∀ a,
        extractBar1 (cycResData k hk) (cycSgnCocycle k) a = barDelta0 (cycSgnMod k) u a) ∧
      (∃ u : Int, ∀ a,
        2 * extractBar1 (cycResData k hk) (cycSgnCocycle k) a = barDelta0 (cycSgnMod k) u a) ∧
      (∀ a b c, extractBar3 (cycGroup k hk) (cycResData k hk) (cycSgnCocycle k) a b c =
        Int.ofNat (a.val % 2) * (if 2 * k ≤ b.val + c.val then 1 else 0)) ∧
      (∀ a b c d, barDelta3 (cycGroup k hk) (cycSgnMod k)
        (extractBar3 (cycGroup k hk) (cycResData k hk) (cycSgnCocycle k)) a b c d = 0) ∧
      (¬ ∃ h : CycEven k → CycEven k → Int, ∀ a b c,
        extractBar3 (cycGroup k hk) (cycResData k hk) (cycSgnCocycle k) a b c =
          barDelta2 (cycGroup k hk) (cycSgnMod k) h a b c) ∧
      (∃ h : CycEven k → CycEven k → Int, ∀ a b c,
        2 * extractBar3 (cycGroup k hk) (cycResData k hk) (cycSgnCocycle k) a b c =
          barDelta2 (cycGroup k hk) (cycSgnMod k) h a b c)) := by
  sorry

end OMA.S_mo_296247
