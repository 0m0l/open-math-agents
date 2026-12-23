import Mathlib.Logic.Basic

/-!
# Proof of Merkurjev's Theorem in "The Algebraic and Geometric Theory of Quadratic Forms" (mo-218459)

This file formalizes the homological induction step in Theorem 46.1 of Elman-Karpenko-Merkurjev,
explaining why Proposition 46.4 (that the graded boundary map `∂_n : M_n / M_{n-1} → D_n / D_{n-1}`
is an isomorphism) together with Weil reciprocity (`N ∘ ∂ = 0`) and the induction hypothesis at
level `n - 1` guarantees exactness at **both** the first term `M_n / M_0` and the **second** term
`D_n = ⊕_{deg x ≤ 2n} F(x)*` of
`0 → M_n / M_0 → D_n → F*`,
as well as the full induction over all filtration levels `n` and the passage to the direct limit.
-/

namespace OMA.S_mo_218459

/-- An abelian group written additively. -/
structure AbGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ x y z : G, add (add x y) z = add x (add y z)
  zero_add : ∀ x : G, add zero x = x
  add_left_neg : ∀ x : G, add (neg x) x = zero
  add_comm : ∀ x y : G, add x y = add y x

/-- Subtraction in an abelian group. -/
def AbGroup.sub {G : Type} (A : AbGroup G) (x y : G) : G :=
  A.add x (A.neg y)

/-- A homomorphism of abelian groups. -/
structure AbHom {G H : Type} (A : AbGroup G) (B : AbGroup H) where
  toFun : G → H
  map_add : ∀ x y : G, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- A subgroup of an abelian group `A`. -/
structure AbSubgroup {G : Type} (A : AbGroup G) where
  mem : G → Prop
  zero_mem : mem A.zero
  add_mem : ∀ {x y : G}, mem x → mem y → mem (A.add x y)
  neg_mem : ∀ {x : G}, mem x → mem (A.neg x)

/-- Exactness of `f : A → B` and `g : B → C` at the middle term `B`: `im(f) = ker(g)`. -/
def ExactAt {G H K : Type} {A : AbGroup G} {B : AbGroup H} {C : AbGroup K}
    (f : AbHom A B) (g : AbHom B C) : Prop :=
  ∀ y : H, g.toFun y = C.zero ↔ ∃ x : G, f.toFun x = y

/-- A short exact sequence `0 → A' → A → A'' → 0` of abelian groups. -/
structure ShortExact {G' G G'' : Type} (A' : AbGroup G') (A : AbGroup G) (A'' : AbGroup G'') where
  incl : AbHom A' A
  proj : AbHom A A''
  incl_inj : ∀ x y : G', incl.toFun x = incl.toFun y → x = y
  exact_mid : ExactAt incl proj
  proj_surj : ∀ z : G'', ∃ x : G, proj.toFun x = z

/-- The commutative diagram for one induction step of Theorem 46.1:
    ```
    0 → M_{n-1}/M_0 → M_n/M_0 → M_n/M_{n-1} → 0
             │           │           │
           ∂_{n-1}       ∂          ∂_n
             ↓           ↓           ↓
    0 →   D_{n-1}   →   D_n   →   D_n/D_{n-1} → 0
                         │
                         N
                         ↓
                        F*
    ```
    where `N ∘ ∂ = 0` (Weil reciprocity). -/
structure InductionDiagram {A't At A''t B't Bt B''t Ct : Type}
    (A' : AbGroup A't) (A : AbGroup At) (A'' : AbGroup A''t)
    (B' : AbGroup B't) (B : AbGroup Bt) (B'' : AbGroup B''t)
    (C : AbGroup Ct) where
  top : ShortExact A' A A''
  bot : ShortExact B' B B''
  dPrev : AbHom A' B'
  dCurr : AbHom A B
  dGrad : AbHom A'' B''
  norm : AbHom B C
  comm_left : ∀ x : A't, dCurr.toFun (top.incl.toFun x) = bot.incl.toFun (dPrev.toFun x)
  comm_right : ∀ x : At, bot.proj.toFun (dCurr.toFun x) = dGrad.toFun (top.proj.toFun x)
  weil_recip : ∀ x : At, norm.toFun (dCurr.toFun x) = C.zero

/-- Restriction of the norm map `N : B → C` along `ι : B' → B`. -/
def InductionDiagram.normPrev {A't At A''t B't Bt B''t Ct : Type}
    {A' : AbGroup A't} {A : AbGroup At} {A'' : AbGroup A''t}
    {B' : AbGroup B't} {B : AbGroup Bt} {B'' : AbGroup B''t} {C : AbGroup Ct}
    (D : InductionDiagram A' A A'' B' B B'' C) : AbHom B' C where
  toFun y := D.norm.toFun (D.bot.incl.toFun y)
  map_add x y := by rw [D.bot.incl.map_add, D.norm.map_add]

/-- A filtered complex modeling `M_0 ⊆ M_1 ⊆ … ⊆ K_2 F(C)`, `D_0 ⊆ D_1 ⊆ … ⊆ ⊕_x F(x)*`,
    the tame-symbol boundary `∂ : M → D`, and the norm map `N : D → F*` satisfying Weil
    reciprocity and Proposition 46.4 at every step `n ≥ 1`. -/
structure MerkurjevFiltration {Mt Dt Ft : Type}
    (M : AbGroup Mt) (D : AbGroup Dt) (F : AbGroup Ft) where
  Mfilt : Nat → AbSubgroup M
  Dfilt : Nat → AbSubgroup D
  M_mono : ∀ n : Nat, ∀ x : Mt, (Mfilt n).mem x → (Mfilt (n + 1)).mem x
  D_mono : ∀ n : Nat, ∀ y : Dt, (Dfilt n).mem y → (Dfilt (n + 1)).mem y
  boundary : AbHom M D
  norm : AbHom D F
  boundary_preserves : ∀ n : Nat, ∀ x : Mt, (Mfilt n).mem x → (Dfilt n).mem (boundary.toFun x)
  boundary_zero_M0 : ∀ x : Mt, (Mfilt 0).mem x → boundary.toFun x = D.zero
  weil_recip : ∀ x : Mt, norm.toFun (boundary.toFun x) = F.zero
  D0_exact : ∀ y : Dt, (Dfilt 0).mem y → norm.toFun y = F.zero → y = D.zero
  prop46_4_inj : ∀ n : Nat, ∀ x : Mt,
    (Mfilt (n + 1)).mem x → (Dfilt n).mem (boundary.toFun x) → (Mfilt n).mem x
  prop46_4_surj : ∀ n : Nat, ∀ y : Dt,
    (Dfilt (n + 1)).mem y →
    ∃ x : Mt, (Mfilt (n + 1)).mem x ∧ (Dfilt n).mem (D.sub y (boundary.toFun x))

/-- Main theorem (mo-218459): Exactness of the induction step at both the first and second terms
    in Merkurjev's Theorem 46.1, cokernel invariance, and full filtered/direct-limit exactness. -/
theorem main :
    -- Part 1: Single induction step (direct answer to mo-218459):
    -- Exactness at B' + surjectivity of ∂_n gives exactness at the second term B;
    -- injectivity of ∂_{n-1} + injectivity of ∂_n gives exactness at the first term A;
    -- together with the induced cokernel bijection when ∂_n is an isomorphism.
    (∀ {A't At A''t B't Bt B''t Ct : Type}
       {A' : AbGroup A't} {A : AbGroup At} {A'' : AbGroup A''t}
       {B' : AbGroup B't} {B : AbGroup Bt} {B'' : AbGroup B''t} {C : AbGroup Ct}
       (Δ : InductionDiagram A' A A'' B' B B'' C),
      (ExactAt Δ.dPrev Δ.normPrev →
        (∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) →
        ExactAt Δ.dCurr Δ.norm) ∧
      ((∀ x y : A't, Δ.dPrev.toFun x = Δ.dPrev.toFun y → x = y) →
        (∀ w₁ w₂ : A''t, Δ.dGrad.toFun w₁ = Δ.dGrad.toFun w₂ → w₁ = w₂) →
        (∀ x y : At, Δ.dCurr.toFun x = Δ.dCurr.toFun y → x = y)) ∧
      ((∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) →
        ∀ y : Bt, ∃ y' : B't, ∃ x : At, B.sub y (Δ.bot.incl.toFun y') = Δ.dCurr.toFun x) ∧
      ((∀ w₁ w₂ : A''t, Δ.dGrad.toFun w₁ = Δ.dGrad.toFun w₂ → w₁ = w₂) →
        ∀ y' : B't, (∃ x : At, Δ.dCurr.toFun x = Δ.bot.incl.toFun y') ↔
                    (∃ x' : A't, Δ.dPrev.toFun x' = y'))) ∧
    -- Part 2: Full induction over all filtration levels n ∈ Nat of Merkurjev's Theorem 46.1
    (∀ {Mt Dt Ft : Type} {M : AbGroup Mt} {D : AbGroup Dt} {F : AbGroup Ft}
       (Φ : MerkurjevFiltration M D F) (n : Nat),
      (∀ x : Mt, (Φ.Mfilt n).mem x → (Φ.boundary.toFun x = D.zero ↔ (Φ.Mfilt 0).mem x)) ∧
      (∀ y : Dt, (Φ.Dfilt n).mem y →
        (Φ.norm.toFun y = F.zero ↔ ∃ x : Mt, (Φ.Mfilt n).mem x ∧ Φ.boundary.toFun x = y))) ∧
    -- Part 3: Passage to the direct limit (exhausting filtrations M = ⋃ M_n, D = ⋃ D_n)
    (∀ {Mt Dt Ft : Type} {M : AbGroup Mt} {D : AbGroup Dt} {F : AbGroup Ft}
       (Φ : MerkurjevFiltration M D F),
      (∀ x : Mt, ∃ n : Nat, (Φ.Mfilt n).mem x) →
      (∀ y : Dt, ∃ n : Nat, (Φ.Dfilt n).mem y) →
      (∀ x : Mt, Φ.boundary.toFun x = D.zero ↔ (Φ.Mfilt 0).mem x) ∧
      ExactAt Φ.boundary Φ.norm) ∧
    -- Part 4: Concrete non-trivial realization on Int-graded groups with non-zero norm
    (∃ (M : AbGroup (Int × (Nat → Int))) (D : AbGroup (Int × (Nat → Int))) (F : AbGroup Int)
       (Φ : MerkurjevFiltration M D F),
      (∃ y : Int × (Nat → Int), Φ.norm.toFun y ≠ F.zero) ∧
      (∃ x : Int × (Nat → Int), (Φ.Mfilt 0).mem x ∧ x ≠ M.zero)) := by
  sorry

end OMA.S_mo_218459
