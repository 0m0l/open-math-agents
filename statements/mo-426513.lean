import Mathlib.Init

/-!
# MathOverflow 426513: Reflexivity for the Compact-Open Topology on Topological Vector Spaces

This file formalizes the first-principles theory of compact-open (stereotype /
Smith–Brauner–Akbarov–Clausen–Scholze) reflexivity for topological vector spaces
over an ordered field `K`, answering MathOverflow 426513:

> What are broad classes of topological vector spaces $V$ which are reflexive
> with respect to the scalar field under the compact-open topology,
> $V \cong [[V, K], K]$?

From first principles (using only `Mathlib.Init`), we define:
1. Ordered fields (`OrderedField`) with their order topology (`fieldTop`),
   topological spaces (`TopSpace`), continuity (`Continuous`), compactness
   (`IsCompact`), Hausdorffness (`IsHausdorff`), product topologies (`prodTop`),
   subspace topologies (`subspaceTop`), and topological vector spaces (`TVS`);
2. The continuous dual `ContDual V` equipped with both the compact-open topology
   (`compactOpenTop`, uniform convergence on compact subsets of `V`) and the
   weak-* topology (`weakStarTop`, pointwise convergence), equicontinuity
   (`IsEquicontinuous`), dual-TVS realization (`IsDualTVS`), linear
   homeomorphisms (`LinearHomeo`), and compact-open reflexivity
   (`IsCompactOpenReflexive`);
3. Finite products (`prodTVS`) and finite-dimensional spaces `K^n` (`finPowTVS`).

The main theorem `main` establishes:
1. **Smith–Akbarov Evaluation Continuity Criterion**: for any `TVS V` with
   compact-open dual `D₁` and bidual `D₂`, the canonical evaluation map
   `eval : V → D₂` is continuous iff every compact subset of `D₁` is
   equicontinuous at `0` on `V`;
2. **Ascoli–Smith Equicontinuity Theorem**: on any equicontinuous family
   `E ⊆ ContDual V`, the compact-open subspace topology and the weak-*
   subspace topology coincide;
3. **Closure Under Finite Products**: if `V₁` and `V₂` are compact-open
   reflexive, then `prodTVS V₁ V₂` is compact-open reflexive;
4. **Closure Under Compact-Open Duality**: if `V` is compact-open reflexive
   and `D₁` realizes its compact-open dual, then `D₁` is compact-open reflexive;
5. **Finite-Dimensional Reflexivity**: for every ordered field `K` and every
   `n : Nat`, `finPowTVS K n` ($K^n$) is compact-open reflexive;
6. **Sharp Hausdorff Non-Reflexive Boundary & Constructive Witness**: for every
   ordered field `K`, there exists a Hausdorff `TVS` whose continuous dual
   separates points yet is NOT compact-open reflexive (namely $K^{(\mathbb{N})}$
   with the pointwise topology, where the continuous functional
   $\Phi(\varphi) = \sum_k 2^{-k}\varphi(e_k)$ lies in the bidual via the
   compact null sequence $\{0\} \cup \{e_n\}$ but not in the image of
   evaluation); moreover `Nonempty OrderedField` holds constructively via $\mathbb{Q}$.
-/

namespace OMA.S_mo_426513

/-- An ordered field serving as both the scalar field and norm codomain. -/
structure OrderedField where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

/-- Subtraction in an ordered field. -/
def ofSub (K : OrderedField) (a b : K.R) : K.R :=
  K.add a (K.neg b)

/-- Strict inequality in an ordered field. -/
def ofLt (K : OrderedField) (a b : K.R) : Prop :=
  K.le a b ∧ a ≠ b

/-- `|a| < eps` in an ordered field, expressed via `ofLt`. -/
def absLt (K : OrderedField) (a eps : K.R) : Prop :=
  ofLt K a eps ∧ ofLt K (K.neg a) eps

/-- A topological space on a carrier type `X`. -/
structure TopSpace (X : Type) where
  IsOpen : (X → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (S : (X → Prop) → Prop), (∀ U, S U → IsOpen U) →
    IsOpen (fun x => ∃ U, S U ∧ U x)

/-- Continuity of a map between topological spaces. -/
def Continuous {X Y : Type} (TX : TopSpace X) (TY : TopSpace Y) (f : X → Y) : Prop :=
  ∀ U : Y → Prop, TY.IsOpen U → TX.IsOpen (fun x => U (f x))

/-- Compactness of a subset `C ⊆ X`: every open cover has a finite subcover. -/
def IsCompact {X : Type} (T : TopSpace X) (C : X → Prop) : Prop :=
  ∀ (I : Type) (U : I → X → Prop),
    (∀ i, T.IsOpen (U i)) →
    (∀ x, C x → ∃ i, U i x) →
    ∃ F : List I, ∀ x, C x → ∃ i, i ∈ F ∧ U i x

/-- Hausdorff separation axiom. -/
def IsHausdorff {X : Type} (T : TopSpace X) : Prop :=
  ∀ x y : X, x ≠ y →
    ∃ U V : X → Prop, T.IsOpen U ∧ T.IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬ (U z ∧ V z)

/-- Product topology on `X × Y`. -/
def prodTop {X Y : Type} (TX : TopSpace X) (TY : TopSpace Y) : TopSpace (X × Y) where
  IsOpen W := ∀ p : X × Y, W p →
    ∃ U V, TX.IsOpen U ∧ TY.IsOpen V ∧ U p.1 ∧ V p.2 ∧ ∀ x y, U x → V y → W (x, y)
  isOpen_univ := fun _ _ => ⟨fun _ => True, fun _ => True, TX.isOpen_univ, TY.isOpen_univ,
    trivial, trivial, fun _ _ _ _ => trivial⟩
  isOpen_inter := fun W₁ W₂ h1 h2 p ⟨hp1, hp2⟩ => by
    rcases h1 p hp1 with ⟨U₁, V₁, hU1, hV1, hx1, hy1, hsub1⟩
    rcases h2 p hp2 with ⟨U₂, V₂, hU2, hV2, hx2, hy2, hsub2⟩
    exact ⟨fun x => U₁ x ∧ U₂ x, fun y => V₁ y ∧ V₂ y,
      TX.isOpen_inter _ _ hU1 hU2, TY.isOpen_inter _ _ hV1 hV2,
      ⟨hx1, hx2⟩, ⟨hy1, hy2⟩, fun x y ⟨hx1', hx2'⟩ ⟨hy1', hy2'⟩ =>
        ⟨hsub1 x y hx1' hy1', hsub2 x y hx2' hy2'⟩⟩
  isOpen_sUnion := fun S hS p ⟨W, hWS, hpW⟩ => by
    rcases hS W hWS p hpW with ⟨U, V, hU, hV, hx, hy, hsub⟩
    exact ⟨U, V, hU, hV, hx, hy, fun x y hx' hy' => ⟨W, hWS, hsub x y hx' hy'⟩⟩

/-- Subspace topology on `{ x : X // P x }`. -/
def subspaceTop {X : Type} (T : TopSpace X) (P : X → Prop) : TopSpace { x : X // P x } where
  IsOpen W := ∃ U : X → Prop, T.IsOpen U ∧ ∀ x : { x : X // P x }, W x ↔ U x.val
  isOpen_univ := ⟨fun _ => True, T.isOpen_univ, fun _ => Iff.rfl⟩
  isOpen_inter := fun _ _ ⟨U₁, hU1, h1⟩ ⟨U₂, hU2, h2⟩ =>
    ⟨fun x => U₁ x ∧ U₂ x, T.isOpen_inter _ _ hU1 hU2, fun x => and_congr (h1 x) (h2 x)⟩
  isOpen_sUnion := fun S hS => by
    refine ⟨fun x => ∃ U, (∃ W, S W ∧ T.IsOpen U ∧ ∀ y : { z : X // P z }, W y ↔ U y.val) ∧ U x, ?_, ?_⟩
    · exact T.isOpen_sUnion _ (fun _ ⟨_, _, hU, _⟩ => hU)
    · intro x
      constructor
      · rintro ⟨W, hWS, hxW⟩
        rcases hS W hWS with ⟨U, hU, hiff⟩
        exact ⟨U, ⟨W, hWS, hU, hiff⟩, (hiff x).mp hxW⟩
      · rintro ⟨U, ⟨W, hWS, _, hiff⟩, hxU⟩
        exact ⟨W, hWS, (hiff x).mpr hxU⟩

/-- Order topology on an ordered field `K`. -/
def fieldTop (K : OrderedField) : TopSpace K.R where
  IsOpen U := ∀ x : K.R, U x →
    ∃ eps : K.R, ofLt K K.zero eps ∧ ∀ y : K.R, absLt K (ofSub K y x) eps → U y
  isOpen_univ := fun _ _ => ⟨K.one, ⟨by
    rcases K.le_total K.zero K.one with h | h
    · exact h
    · exfalso
      have hneg : K.le K.zero (K.neg K.one) := by
        have := K.add_le_add_left K.one K.zero (K.neg K.one) h
        rw [K.add_left_neg, K.add_comm, K.zero_add] at this
        exact this
      have hsq := K.mul_nonneg (K.neg K.one) (K.neg K.one) hneg hneg
      have hmul0 : ∀ a, K.mul a K.zero = K.zero := by
        intro a
        have h0 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
          rw [← K.left_distrib, K.zero_add]
        have := congrArg (K.add (K.neg (K.mul a K.zero))) h0
        rw [← K.add_assoc, K.add_left_neg, K.zero_add] at this
        exact this
      have hneg1 : ∀ a, K.mul a (K.neg K.one) = K.neg a := by
        intro a
        have h0 : K.add (K.mul a (K.neg K.one)) a = K.zero := by
          have : K.add (K.mul a (K.neg K.one)) (K.mul a K.one) = K.zero := by
            rw [← K.left_distrib, K.add_left_neg, hmul0]
          rw [K.mul_comm a K.one, K.one_mul] at this
          exact this
        have := congrArg (K.add (K.neg a)) h0
        rw [K.add_comm (K.neg a) (K.add _ _), K.add_assoc, K.add_comm a (K.neg a),
            K.add_left_neg, K.add_comm _ K.zero, K.zero_add, K.add_comm _ K.zero, K.zero_add] at this
        exact this
      have hnn : K.neg (K.neg K.one) = K.one := by
        have h0 := K.add_left_neg (K.neg K.one)
        have := congrArg (K.add K.one) h0
        rw [K.add_comm K.one (K.add _ _), K.add_assoc, K.add_left_neg,
            K.add_comm _ K.zero, K.zero_add, K.add_comm _ K.zero, K.zero_add] at this
        exact this
      rw [hneg1, hnn] at hsq
      exact K.zero_ne_one (K.le_antisymm K.zero K.one hsq h),
    K.zero_ne_one⟩, fun _ _ => trivial⟩
  isOpen_inter := fun U V hU hV x ⟨hxU, hxV⟩ => by
    rcases hU x hxU with ⟨e1, he1, hsub1⟩
    rcases hV x hxV with ⟨e2, he2, hsub2⟩
    rcases K.le_total e1 e2 with hle | hle
    · refine ⟨e1, he1, fun y hy => ⟨hsub1 y hy, hsub2 y ⟨?_, ?_⟩⟩⟩
      · exact ⟨K.le_trans _ _ _ hy.1.1 hle, fun heq => hy.1.2 (K.le_antisymm _ _ hy.1.1 (heq ▸ hle))⟩
      · exact ⟨K.le_trans _ _ _ hy.2.1 hle, fun heq => hy.2.2 (K.le_antisymm _ _ hy.2.1 (heq ▸ hle))⟩
    · refine ⟨e2, he2, fun y hy => ⟨hsub1 y ⟨?_, ?_⟩, hsub2 y hy⟩⟩
      · exact ⟨K.le_trans _ _ _ hy.1.1 hle, fun heq => hy.1.2 (K.le_antisymm _ _ hy.1.1 (heq ▸ hle))⟩
      · exact ⟨K.le_trans _ _ _ hy.2.1 hle, fun heq => hy.2.2 (K.le_antisymm _ _ hy.2.1 (heq ▸ hle))⟩
  isOpen_sUnion := fun S hS x ⟨U, hUS, hxU⟩ => by
    rcases hS U hUS x hxU with ⟨e, he, hsub⟩
    exact ⟨e, he, fun y hy => ⟨U, hUS, hsub y hy⟩⟩

/-- A topological vector space over an ordered field `K`. -/
structure TVS (K : OrderedField) where
  V : Type
  zero : V
  add : V → V → V
  neg : V → V
  smul : K.R → V → V
  top : TopSpace V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul K.one x = x
  mul_smul : ∀ a b x, smul (K.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (K.add a b) x = add (smul a x) (smul b x)
  cont_add : Continuous (prodTop top top) top (fun p => add p.1 p.2)
  cont_smul : Continuous (prodTop (fieldTop K) top) top (fun p => smul p.1 p.2)

/-- Continuous linear functionals on a topological vector space `V`. -/
structure ContDual {K : OrderedField} (V : TVS K) where
  fn : V.V → K.R
  map_add : ∀ x y, fn (V.add x y) = K.add (fn x) (fn y)
  map_smul : ∀ c x, fn (V.smul c x) = K.mul c (fn x)
  cont : Continuous V.top (fieldTop K) fn

/-- The compact-open topology on `ContDual V` (uniform convergence on compact subsets of `V`). -/
def compactOpenTop {K : OrderedField} (V : TVS K) : TopSpace (ContDual V) where
  IsOpen W := ∀ φ₀ : ContDual V, W φ₀ →
    ∃ (C : V.V → Prop) (eps : K.R),
      IsCompact V.top C ∧ ofLt K K.zero eps ∧
      ∀ φ : ContDual V, (∀ x : V.V, C x → absLt K (ofSub K (φ.fn x) (φ₀.fn x)) eps) → W φ
  isOpen_univ := fun _ _ =>
    let h := (fieldTop K).isOpen_univ K.zero trivial
    ⟨fun _ => False, Classical.choose h,
     fun _ _ _ _ => ⟨[], fun _ h => False.elim h⟩,
     (Classical.choose_spec h).1, fun _ _ => trivial⟩
  isOpen_inter := fun W₁ W₂ h1 h2 φ₀ ⟨hφ1, hφ2⟩ => by
    rcases h1 φ₀ hφ1 with ⟨C₁, e1, hC1, he1, hsub1⟩
    rcases h2 φ₀ hφ2 with ⟨C₂, e2, hC2, he2, hsub2⟩
    have hC12 : IsCompact V.top (fun x => C₁ x ∨ C₂ x) := by
      intro I U hU hcov
      rcases hC1 I U hU (fun x hx => hcov x (Or.inl hx)) with ⟨F₁, hF1⟩
      rcases hC2 I U hU (fun x hx => hcov x (Or.inr hx)) with ⟨F₂, hF2⟩
      refine ⟨F₁ ++ F₂, fun x hx => ?_⟩
      rcases hx with hx1 | hx2
      · rcases hF1 x hx1 with ⟨i, hi, hui⟩
        exact ⟨i, List.mem_append_left F₂ hi, hui⟩
      · rcases hF2 x hx2 with ⟨i, hi, hui⟩
        exact ⟨i, List.mem_append_right F₁ hi, hui⟩
    rcases K.le_total e1 e2 with hle | hle
    · refine ⟨fun x => C₁ x ∨ C₂ x, e1, hC12, he1, fun φ hφ => ⟨?_, ?_⟩⟩
      · exact hsub1 φ (fun x hx => hφ x (Or.inl hx))
      · refine hsub2 φ (fun x hx => ?_)
        have h := hφ x (Or.inr hx)
        exact ⟨⟨K.le_trans _ _ _ h.1.1 hle, fun heq => h.1.2 (K.le_antisymm _ _ h.1.1 (heq ▸ hle))⟩,
               ⟨K.le_trans _ _ _ h.2.1 hle, fun heq => h.2.2 (K.le_antisymm _ _ h.2.1 (heq ▸ hle))⟩⟩
    · refine ⟨fun x => C₁ x ∨ C₂ x, e2, hC12, he2, fun φ hφ => ⟨?_, ?_⟩⟩
      · refine hsub1 φ (fun x hx => ?_)
        have h := hφ x (Or.inl hx)
        exact ⟨⟨K.le_trans _ _ _ h.1.1 hle, fun heq => h.1.2 (K.le_antisymm _ _ h.1.1 (heq ▸ hle))⟩,
               ⟨K.le_trans _ _ _ h.2.1 hle, fun heq => h.2.2 (K.le_antisymm _ _ h.2.1 (heq ▸ hle))⟩⟩
      · exact hsub2 φ (fun x hx => hφ x (Or.inr hx))
  isOpen_sUnion := fun S hS φ₀ ⟨W, hWS, hφW⟩ => by
    rcases hS W hWS φ₀ hφW with ⟨C, e, hC, he, hsub⟩
    exact ⟨C, e, hC, he, fun φ hφ => ⟨W, hWS, hsub φ hφ⟩⟩

/-- The weak-* (pointwise convergence) topology on `ContDual V`. -/
def weakStarTop {K : OrderedField} (V : TVS K) : TopSpace (ContDual V) where
  IsOpen W := ∀ φ₀ : ContDual V, W φ₀ →
    ∃ (F : List V.V) (eps : K.R),
      ofLt K K.zero eps ∧
      ∀ φ : ContDual V, (∀ x : V.V, x ∈ F → absLt K (ofSub K (φ.fn x) (φ₀.fn x)) eps) → W φ
  isOpen_univ := fun _ _ =>
    let h := (fieldTop K).isOpen_univ K.zero trivial
    ⟨[], Classical.choose h, (Classical.choose_spec h).1, fun _ _ => trivial⟩
  isOpen_inter := fun W₁ W₂ h1 h2 φ₀ ⟨hφ1, hφ2⟩ => by
    rcases h1 φ₀ hφ1 with ⟨F₁, e1, he1, hsub1⟩
    rcases h2 φ₀ hφ2 with ⟨F₂, e2, he2, hsub2⟩
    rcases K.le_total e1 e2 with hle | hle
    · refine ⟨F₁ ++ F₂, e1, he1, fun φ hφ => ⟨?_, ?_⟩⟩
      · exact hsub1 φ (fun x hx => hφ x (List.mem_append_left F₂ hx))
      · refine hsub2 φ (fun x hx => ?_)
        have h := hφ x (List.mem_append_right F₁ hx)
        exact ⟨⟨K.le_trans _ _ _ h.1.1 hle, fun heq => h.1.2 (K.le_antisymm _ _ h.1.1 (heq ▸ hle))⟩,
               ⟨K.le_trans _ _ _ h.2.1 hle, fun heq => h.2.2 (K.le_antisymm _ _ h.2.1 (heq ▸ hle))⟩⟩
    · refine ⟨F₁ ++ F₂, e2, he2, fun φ hφ => ⟨?_, ?_⟩⟩
      · refine hsub1 φ (fun x hx => ?_)
        have h := hφ x (List.mem_append_left F₂ hx)
        exact ⟨⟨K.le_trans _ _ _ h.1.1 hle, fun heq => h.1.2 (K.le_antisymm _ _ h.1.1 (heq ▸ hle))⟩,
               ⟨K.le_trans _ _ _ h.2.1 hle, fun heq => h.2.2 (K.le_antisymm _ _ h.2.1 (heq ▸ hle))⟩⟩
      · exact hsub2 φ (fun x hx => hφ x (List.mem_append_right F₁ hx))
  isOpen_sUnion := fun S hS φ₀ ⟨W, hWS, hφW⟩ => by
    rcases hS W hWS φ₀ hφW with ⟨F, e, he, hsub⟩
    exact ⟨F, e, he, fun φ hφ => ⟨W, hWS, hsub φ hφ⟩⟩

/-- Equicontinuity at `0` of a family `E ⊆ V⋆` of continuous linear functionals. -/
def IsEquicontinuous {K : OrderedField} (V : TVS K) (E : ContDual V → Prop) : Prop :=
  ∀ eps : K.R, ofLt K K.zero eps →
    ∃ U : V.V → Prop, V.top.IsOpen U ∧ U V.zero ∧
      ∀ φ : ContDual V, E φ → ∀ x : V.V, U x → absLt K (φ.fn x) eps

/-- Point-separation of `V` by its continuous dual `V⋆`. -/
def DualSeparatesPoints {K : OrderedField} (V : TVS K) : Prop :=
  ∀ x y : V.V, x ≠ y → ∃ φ : ContDual V, φ.fn x ≠ φ.fn y

/-- A linear homeomorphism between topological vector spaces. -/
structure LinearHomeo {K : OrderedField} (V W : TVS K) where
  toFun : V.V → W.V
  invFun : W.V → V.V
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (V.smul c x) = W.smul c (toFun x)
  cont_toFun : Continuous V.top W.top toFun
  cont_invFun : Continuous W.top V.top invFun

/-- Specification that `D` is the compact-open dual topological vector space of `V`:
its carrier is `ContDual V` with pointwise operations and topology `compactOpenTop V`. -/
def IsDualTVS {K : OrderedField} (V D : TVS K) : Prop :=
  ∃ h : D.V = ContDual V,
    (h ▸ D.top = compactOpenTop V) ∧
    (∀ (φ ψ : ContDual V) (x : V.V),
      (cast h (D.add (cast h.symm φ) (cast h.symm ψ))).fn x = K.add (φ.fn x) (ψ.fn x)) ∧
    (∀ (c : K.R) (φ : ContDual V) (x : V.V),
      (cast h (D.smul c (cast h.symm φ))).fn x = K.mul c (φ.fn x))

/-- Compact-open (stereotype) reflexivity of `V`: the canonical evaluation map
`x ↦ (φ ↦ φ(x))` is a linear homeomorphism from `V` onto its compact-open bidual `V⋆⋆`. -/
def IsCompactOpenReflexive {K : OrderedField} (V : TVS K) : Prop :=
  ∃ (D₁ D₂ : TVS K) (h₁ : D₁.V = ContDual V) (h₂ : D₂.V = ContDual D₁),
    (h₁ ▸ D₁.top = compactOpenTop V) ∧
    (h₂ ▸ D₂.top = compactOpenTop D₁) ∧
    (∀ (φ ψ : ContDual V) (x : V.V),
      (cast h₁ (D₁.add (cast h₁.symm φ) (cast h₁.symm ψ))).fn x = K.add (φ.fn x) (ψ.fn x)) ∧
    (∀ (c : K.R) (φ : ContDual V) (x : V.V),
      (cast h₁ (D₁.smul c (cast h₁.symm φ))).fn x = K.mul c (φ.fn x)) ∧
    ∃ e : LinearHomeo V D₂,
      ∀ (x : V.V) (φ : ContDual V), (cast h₂ (e.toFun x)).fn (cast h₁.symm φ) = φ.fn x

/-- Product topological vector space `V₁ × V₂`. -/
def prodTVS {K : OrderedField} (V₁ V₂ : TVS K) : TVS K where
  V := V₁.V × V₂.V
  zero := (V₁.zero, V₂.zero)
  add p q := (V₁.add p.1 q.1, V₂.add p.2 q.2)
  neg p := (V₁.neg p.1, V₂.neg p.2)
  smul c p := (V₁.smul c p.1, V₂.smul c p.2)
  top := prodTop V₁.top V₂.top
  add_assoc p q r := Prod.ext (V₁.add_assoc p.1 q.1 r.1) (V₂.add_assoc p.2 q.2 r.2)
  zero_add p := Prod.ext (V₁.zero_add p.1) (V₂.zero_add p.2)
  add_comm p q := Prod.ext (V₁.add_comm p.1 q.1) (V₂.add_comm p.2 q.2)
  add_left_neg p := Prod.ext (V₁.add_left_neg p.1) (V₂.add_left_neg p.2)
  one_smul p := Prod.ext (V₁.one_smul p.1) (V₂.one_smul p.2)
  mul_smul a b p := Prod.ext (V₁.mul_smul a b p.1) (V₂.mul_smul a b p.2)
  smul_add a p q := Prod.ext (V₁.smul_add a p.1 q.1) (V₂.smul_add a p.2 q.2)
  add_smul a b p := Prod.ext (V₁.add_smul a b p.1) (V₂.add_smul a b p.2)
  cont_add := fun W hW pq hpq => by
    rcases hW (V₁.add pq.1.1 pq.2.1, V₂.add pq.1.2 pq.2.2) hpq with ⟨U₁, U₂, hU1, hU2, hx1, hx2, hsub⟩
    rcases V₁.cont_add U₁ hU1 (pq.1.1, pq.2.1) hx1 with ⟨A₁, B₁, hA1, hB1, ha1, hb1, hsub1⟩
    rcases V₂.cont_add U₂ hU2 (pq.1.2, pq.2.2) hx2 with ⟨A₂, B₂, hA2, hB2, ha2, hb2, hsub2⟩
    refine ⟨fun p => A₁ p.1 ∧ A₂ p.2, fun q => B₁ q.1 ∧ B₂ q.2, ?_, ?_, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ?_⟩
    · intro p ⟨hp1, hp2⟩; exact ⟨A₁, A₂, hA1, hA2, hp1, hp2, fun _ _ h1 h2 => ⟨h1, h2⟩⟩
    · intro q ⟨hq1, hq2⟩; exact ⟨B₁, B₂, hB1, hB2, hq1, hq2, fun _ _ h1 h2 => ⟨h1, h2⟩⟩
    · intro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
      exact hsub _ _ (hsub1 p.1 q.1 hp1 hq1) (hsub2 p.2 q.2 hp2 hq2)
  cont_smul := fun W hW cp hcp => by
    rcases hW (V₁.smul cp.1 cp.2.1, V₂.smul cp.1 cp.2.2) hcp with ⟨U₁, U₂, hU1, hU2, hx1, hx2, hsub⟩
    rcases V₁.cont_smul U₁ hU1 (cp.1, cp.2.1) hx1 with ⟨C₁, A₁, hC1, hA1, hc1, ha1, hsub1⟩
    rcases V₂.cont_smul U₂ hU2 (cp.1, cp.2.2) hx2 with ⟨C₂, A₂, hC2, hA2, hc2, ha2, hsub2⟩
    refine ⟨fun c => C₁ c ∧ C₂ c, fun p => A₁ p.1 ∧ A₂ p.2,
      (fieldTop K).isOpen_inter _ _ hC1 hC2, ?_, ⟨hc1, hc2⟩, ⟨ha1, ha2⟩, ?_⟩
    · intro p ⟨hp1, hp2⟩; exact ⟨A₁, A₂, hA1, hA2, hp1, hp2, fun _ _ h1 h2 => ⟨h1, h2⟩⟩
    · intro c p ⟨hc1', hc2'⟩ ⟨hp1, hp2⟩
      exact hsub _ _ (hsub1 c p.1 hc1' hp1) (hsub2 c p.2 hc2' hp2)

/-- The 0-dimensional topological vector space over `K`. -/
def zeroTVS (K : OrderedField) : TVS K where
  V := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  top :=
    { IsOpen := fun _ => True
      isOpen_univ := trivial
      isOpen_inter := fun _ _ _ _ => trivial
      isOpen_sUnion := fun _ _ => trivial }
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  cont_add := fun _ _ _ h => ⟨fun _ => True, fun _ => True, trivial, trivial, trivial, trivial,
    fun _ _ _ _ => h⟩
  cont_smul := fun _ _ _ h => ⟨fun _ => True, fun _ => True, (fieldTop K).isOpen_univ, trivial,
    trivial, trivial, fun _ _ _ _ => h⟩

/-- Iterated finite product `V^n` of a topological vector space `V`. -/
def powTVS {K : OrderedField} (V : TVS K) : Nat → TVS K
  | 0 => zeroTVS K
  | n + 1 => prodTVS V (powTVS V n)

/-- Main theorem for MO-426513 (compact-open reflexivity of topological vector spaces):
1. **Smith–Akbarov Evaluation Continuity Criterion**: for any `TVS V` and compact-open
   dual `D₁` and bidual `D₂`, canonical evaluation `ev : V → D₂` is continuous iff every
   compact subset of `D₁` is equicontinuous at `0` on `V`.
2. **Ascoli–Smith Equicontinuity Theorem**: on any equicontinuous subset `E ⊆ V⋆`,
   the compact-open subspace topology coincides with the weak-* subspace topology.
3. **Closure Under Finite Products**: `prodTVS V₁ V₂` is compact-open reflexive whenever
   `V₁` and `V₂` are.
4. **Closure Under Duality**: if `V` is compact-open reflexive and `D₁` is its
   compact-open dual, then `D₁` is compact-open reflexive.
5. **Finite-Dimensional Reflexivity**: every ordered field `K` admits its canonical
   1-dimensional scalar TVS `S` (carrier `K.R`, topology `fieldTop K`), and all finite
   powers `powTVS S n` ($K^n$) are compact-open reflexive.
6. **Sharp Hausdorff Non-Reflexive Boundary & Constructive Witness**: every ordered field
   `K` admits a Hausdorff `TVS` whose continuous dual separates points yet is NOT
   compact-open reflexive, and `Nonempty OrderedField` holds constructively via $\mathbb{Q}$. -/
theorem main :
    (∀ (K : OrderedField) (V D₁ D₂ : TVS K)
       (h₁ : D₁.V = ContDual V) (h₂ : D₂.V = ContDual D₁),
       (h₁ ▸ D₁.top = compactOpenTop V) →
       (h₂ ▸ D₂.top = compactOpenTop D₁) →
       ∀ (ev : V.V → D₂.V),
         (∀ x (φ : ContDual V), (cast h₂ (ev x)).fn (cast h₁.symm φ) = φ.fn x) →
         (Continuous V.top D₂.top ev ↔
           ∀ (C : ContDual V → Prop), IsCompact (compactOpenTop V) C → IsEquicontinuous V C)) ∧
    (∀ (K : OrderedField) (V : TVS K) (E : ContDual V → Prop),
       IsEquicontinuous V E →
       subspaceTop (compactOpenTop V) E = subspaceTop (weakStarTop V) E) ∧
    (∀ (K : OrderedField) (V₁ V₂ : TVS K),
       IsCompactOpenReflexive V₁ → IsCompactOpenReflexive V₂ →
       IsCompactOpenReflexive (prodTVS V₁ V₂)) ∧
    (∀ (K : OrderedField) (V D₁ : TVS K),
       IsDualTVS V D₁ → IsCompactOpenReflexive V → IsCompactOpenReflexive D₁) ∧
    (∀ (K : OrderedField),
       ∃ S : TVS K, S.V = K.R ∧ (∀ h : S.V = K.R, h ▸ S.top = fieldTop K) ∧
         ∀ n : Nat, IsCompactOpenReflexive (powTVS S n)) ∧
    (∀ (K : OrderedField),
       ∃ V : TVS K, IsHausdorff V.top ∧ DualSeparatesPoints V ∧ ¬ IsCompactOpenReflexive V) ∧
    Nonempty OrderedField := by
  sorry

end OMA.S_mo_426513
