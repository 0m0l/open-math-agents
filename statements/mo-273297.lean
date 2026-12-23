import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

namespace OMA.S_mo_273297

/-!
# The Group Analogue of the James Construction (`mo-273297`)

This file formalizes five core structural theorems comparing the James reduced product `J(X, e)`,
the Graev free topological group `F_G(X, e)`, and Milnor's free simplicial group `F(K)`:

1. **James reduced product `J(X, e)`**: Constructed as the topological quotient of
   `Σ n, Fin n → X` identifying tuples with the same reduced word (dropping basepoints `e`),
   `J(X, e)` is a strict monoid satisfying the universal property for continuous pointed maps
   `(X, e) → (M, 1)` into any topological monoid `M`.
2. **Graev free topological group `F_G(X, e)`**: Constructed as the topological quotient of
   `Σ n, Fin n → X × Bool` (representing finite words in `X ⊔ X⁻¹`) modulo free group reduction
   with `e = 1`, `F_G(X, e)` is a group with continuous inversion, is algebraically isomorphic
   to `FreeGroup {x : X // x ≠ e}`, and satisfies the universal property for continuous pointed
   maps `(X, e) → (G, 1)` into any topological group `G`.
3. **Canonical comparison `ι : J(X, e) → F_G(X, e)` and group completion**: The natural
   inclusion of positive words `ι : J(X, e) → F_G(X, e)` is a continuous injective monoid
   homomorphism commuting with the inclusions of `X`, and every continuous monoid homomorphism
   `J(X, e) → G` into a topological group `G` factors uniquely through `ι`.
4. **Graev word-length filtration, exact reduced-word counting, and the `S⁰` obstruction**:
   The canonical filtration `F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_G(X, e)` is monotone, exhausting, closed under
   inversion, and subadditive under multiplication, with `F_0 = {1}` and
   `F_1 = range(η) ∪ range(inv ∘ η)`. For `d` generators, reduced words of exact length `k ≥ 1`
   number `2 d (2 d - 1)^(k - 1)`. For the disconnected two-point space `S⁰`, `J(S⁰) ≃ ℕ` and
   `F_G(S⁰) ≃ ℤ` while `ι` is not surjective, showing why connectedness is necessary for
   `J(X) → F_G(X)` to be a homotopy equivalence.
5. **Milnor's free simplicial group `F(K)`**: For any pointed simplicial set `K`, the levelwise
   Graev free group `F(K)_n = FreeGroup {x : K_n // x ≠ *_n}` forms a simplicial group
   satisfying the free-forgetful adjunction `PointedSimpHom K G ≃ SimpGroupHom (milnorFK K) G`.
-/

/-! ### Part 1: Pointed spaces and the James reduced product `J(X, e)` -/

/-- A pointed topological space `(X, e)`. -/
structure PointedSpace where
  carrier : Type
  instTop : TopologicalSpace carrier
  pt : carrier

instance (X : PointedSpace) : TopologicalSpace X.carrier := X.instTop

/-- The disjoint union `Σ n : ℕ, Fin n → X` of all finite Cartesian powers of `X`. -/
abbrev JamesRaw (X : PointedSpace) : Type :=
  Σ n : ℕ, Fin n → X.carrier

/-- Dropping all basepoint coordinates from a finite tuple in `X`. -/
noncomputable def jamesReduce (X : PointedSpace) (p : JamesRaw X) : List X.carrier := by
  classical
  exact (List.ofFn p.2).filter (fun x => decide (x ≠ X.pt))

/-- Setoid on `Σ n, Fin n → X` identifying tuples with the same reduced word. -/
noncomputable def jamesSetoid (X : PointedSpace) : Setoid (JamesRaw X) where
  r a b := jamesReduce X a = jamesReduce X b
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun h₁ h₂ => h₁.trans h₂ }

/-- Concatenation of two raw tuples in `JamesRaw X`. -/
def jamesRawAppend {X : PointedSpace} (a b : JamesRaw X) : JamesRaw X :=
  ⟨a.1 + b.1, Fin.append a.2 b.2⟩

/-- The James reduced product `J(X, e)` as a pointed topological space. -/
noncomputable def JamesSpace (X : PointedSpace) : PointedSpace where
  carrier := Quotient (jamesSetoid X)
  instTop := inferInstance
  pt := Quotient.mk (jamesSetoid X) ⟨0, Fin.elim0⟩

/-- The identity element `1 ∈ J(X, e)`. -/
noncomputable def jamesOne (X : PointedSpace) : (JamesSpace X).carrier :=
  (JamesSpace X).pt

/-- Canonical continuous inclusion `X → J(X, e)`. -/
noncomputable def jamesIncl (X : PointedSpace) : C(X.carrier, (JamesSpace X).carrier) :=
  ⟨fun x => Quotient.mk (jamesSetoid X) ⟨1, fun _ => x⟩,
   continuous_quotient_mk'.comp
     (continuous_sigmaMk (i := 1) |>.comp (continuous_pi fun _ => continuous_id))⟩

/-- Monoid multiplication on `J(X, e)`. -/
noncomputable def jamesMul (X : PointedSpace) :
    (JamesSpace X).carrier → (JamesSpace X).carrier → (JamesSpace X).carrier :=
  Quotient.lift₂ (fun a b => Quotient.mk (jamesSetoid X) (jamesRawAppend a b))
    fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound <| by
      change jamesReduce X (jamesRawAppend a₁ b₁) = jamesReduce X (jamesRawAppend a₂ b₂)
      unfold jamesReduce jamesRawAppend
      classical
      rw [List.ofFn_fin_append, List.ofFn_fin_append, List.filter_append, List.filter_append]
      exact congrArg₂ (· ++ ·) ha hb

/-! ### Part 2: The Graev free topological group `F_G(X, e)` -/

/-- The disjoint union `Σ n : ℕ, Fin n → X × Bool` of finite words in `X ⊔ X⁻¹`. -/
abbrev GraevRaw (X : PointedSpace) : Type :=
  Σ n : ℕ, Fin n → X.carrier × Bool

/-- Evaluation of a single signed letter `(x, b)` in `FreeGroup {x : X // x ≠ e}`. -/
noncomputable def graevLetterEval (X : PointedSpace) (l : X.carrier × Bool) :
    FreeGroup {x : X.carrier // x ≠ X.pt} := by
  classical
  exact if h : l.1 = X.pt then 1 else FreeGroup.mk [(⟨l.1, h⟩, l.2)]

/-- Evaluation of a raw signed tuple in `FreeGroup {x : X // x ≠ e}`. -/
noncomputable def graevEvalFree (X : PointedSpace) (p : GraevRaw X) :
    FreeGroup {x : X.carrier // x ≠ X.pt} :=
  (List.ofFn (fun i => graevLetterEval X (p.2 i))).prod

/-- Setoid on `GraevRaw X` identifying signed tuples with the same reduced free group element. -/
noncomputable def graevSetoid (X : PointedSpace) : Setoid (GraevRaw X) where
  r a b := graevEvalFree X a = graevEvalFree X b
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun h₁ h₂ => h₁.trans h₂ }

/-- Concatenation of two raw signed tuples in `GraevRaw X`. -/
def graevRawAppend {X : PointedSpace} (a b : GraevRaw X) : GraevRaw X :=
  ⟨a.1 + b.1, Fin.append a.2 b.2⟩

/-- Formal reversal and sign-flip of a raw signed tuple in `GraevRaw X`. -/
def graevRawInv {X : PointedSpace} (a : GraevRaw X) : GraevRaw X :=
  ⟨a.1, fun i => let p := a.2 i.rev; (p.1, !p.2)⟩

/-- The Graev free topological group `F_G(X, e)` as a pointed topological space. -/
noncomputable def GraevGroup (X : PointedSpace) : PointedSpace where
  carrier := Quotient (graevSetoid X)
  instTop := inferInstance
  pt := Quotient.mk (graevSetoid X) ⟨0, Fin.elim0⟩

/-- The identity element `1 ∈ F_G(X, e)`. -/
noncomputable def graevOne (X : PointedSpace) : (GraevGroup X).carrier :=
  (GraevGroup X).pt

/-- Canonical continuous inclusion `X → F_G(X, e)`. -/
noncomputable def graevIncl (X : PointedSpace) : C(X.carrier, (GraevGroup X).carrier) :=
  ⟨fun x => Quotient.mk (graevSetoid X) ⟨1, fun _ => (x, true)⟩,
   continuous_quotient_mk'.comp
     (continuous_sigmaMk (i := 1) |>.comp
       (continuous_pi fun _ => continuous_id.prodMk continuous_const))⟩

/-- Canonical algebraic map `F_G(X, e) → FreeGroup {x : X // x ≠ e}`. -/
noncomputable def graevToFreeGroup (X : PointedSpace) :
    (GraevGroup X).carrier → FreeGroup {x : X.carrier // x ≠ X.pt} :=
  Quotient.lift (graevEvalFree X) fun _ _ h => h

/-- Group multiplication on `F_G(X, e)`. -/
noncomputable def graevMul (X : PointedSpace) :
    (GraevGroup X).carrier → (GraevGroup X).carrier → (GraevGroup X).carrier :=
  Quotient.lift₂ (fun a b => Quotient.mk (graevSetoid X) (graevRawAppend a b))
    fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound <| by
      change graevEvalFree X (graevRawAppend a₁ b₁) = graevEvalFree X (graevRawAppend a₂ b₂)
      unfold graevEvalFree graevRawAppend
      have h1 : (fun i => graevLetterEval X (Fin.append a₁.2 b₁.2 i)) =
          Fin.append (fun i => graevLetterEval X (a₁.2 i)) (fun i => graevLetterEval X (b₁.2 i)) := by
        funext i
        exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i
      have h2 : (fun i => graevLetterEval X (Fin.append a₂.2 b₂.2 i)) =
          Fin.append (fun i => graevLetterEval X (a₂.2 i)) (fun i => graevLetterEval X (b₂.2 i)) := by
        funext i
        exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i
      rw [h1, h2, List.ofFn_fin_append, List.ofFn_fin_append, List.prod_append, List.prod_append]
      exact congrArg₂ (· * ·) ha hb

/-- Group inversion on `F_G(X, e)`. -/
noncomputable def graevInv (X : PointedSpace) :
    (GraevGroup X).carrier → (GraevGroup X).carrier :=
  Quotient.lift (fun a => Quotient.mk (graevSetoid X) (graevRawInv a))
    fun a b hab => Quotient.sound <| by
      have hinv : ∀ p : GraevRaw X, graevEvalFree X (graevRawInv p) = (graevEvalFree X p)⁻¹ := by
        intro ⟨n, v⟩
        unfold graevEvalFree graevRawInv
        have hletter : ∀ l : X.carrier × Bool,
            graevLetterEval X (l.1, !l.2) = (graevLetterEval X l)⁻¹ := by
          intro ⟨x, b⟩
          unfold graevLetterEval
          classical
          split_ifs with h
          · simp
          · cases b <;> rfl
        induction n with
        | zero => simp
        | succ n ih =>
          have hL : List.ofFn (fun i : Fin (n + 1) =>
              graevLetterEval X ((v i.rev).1, !(v i.rev).2)) =
              graevLetterEval X ((v (Fin.last n)).1, !(v (Fin.last n)).2) ::
                List.ofFn (fun i : Fin n =>
                  graevLetterEval X ((v i.rev.castSucc).1, !(v i.rev.castSucc).2)) := by
            rw [List.ofFn_succ]
            refine congrArg₂ List.cons (by simp)
              (congrArg List.ofFn (funext fun i => by simp [Fin.rev_succ]))
          have hR : List.ofFn (fun i : Fin (n + 1) => graevLetterEval X (v i)) =
              List.ofFn (fun i : Fin n => graevLetterEval X (v i.castSucc)) ++
                [graevLetterEval X (v (Fin.last n))] := by
            rw [List.ofFn_succ', List.concat_eq_append]
          change (List.ofFn (fun i : Fin (n + 1) =>
              graevLetterEval X ((v i.rev).1, !(v i.rev).2))).prod =
            (List.ofFn (fun i : Fin (n + 1) => graevLetterEval X (v i))).prod⁻¹
          rw [hL, hR, List.prod_cons, List.prod_append, List.prod_singleton, mul_inv_rev,
            hletter, ih (fun i => v i.castSucc)]
      change graevEvalFree X (graevRawInv a) = graevEvalFree X (graevRawInv b)
      rw [hinv a, hinv b, hab]

/-! ### Part 3: Canonical comparison `ι : J(X, e) → F_G(X, e)` -/

/-- Canonical positive-word map `ι : J(X, e) → F_G(X, e)`. -/
noncomputable def jamesToGraev (X : PointedSpace) :
    C((JamesSpace X).carrier, (GraevGroup X).carrier) :=
  ⟨Quotient.lift (fun p => Quotient.mk (graevSetoid X) ⟨p.1, fun i => (p.2 i, true)⟩)
    fun a b hab => Quotient.sound <| by
      have hred : ∀ p : JamesRaw X,
          graevEvalFree X ⟨p.1, fun i => (p.2 i, true)⟩ =
            ((jamesReduce X p).map fun x => graevLetterEval X (x, true)).prod := by
        intro ⟨n, v⟩
        unfold graevEvalFree jamesReduce
        classical
        have hmap : List.ofFn (fun i => graevLetterEval X (v i, true)) =
            (List.ofFn v).map (fun x => graevLetterEval X (x, true)) := by
          rw [List.map_ofFn]
          rfl
        rw [hmap]
        induction (List.ofFn v) with
        | nil => simp
        | cons x xs ih =>
          by_cases hx : x = X.pt
          · subst hx
            have h1 : graevLetterEval X (X.pt, true) = 1 := by
              unfold graevLetterEval
              classical
              simp
            simp [h1, ih]
          · simp [hx, ih]
      change graevEvalFree X ⟨a.1, fun i => (a.2 i, true)⟩ =
        graevEvalFree X ⟨b.1, fun i => (b.2 i, true)⟩
      rw [hred a, hred b, hab],
   continuous_quot_lift _
     (continuous_sigma_iff.mpr fun n =>
       continuous_quotient_mk'.comp
         ((continuous_sigmaMk (i := n)).comp
           (continuous_pi fun i => (continuous_apply i).prodMk continuous_const)))⟩

/-! ### Part 4: Graev filtration, reduced-word counting, and `S⁰` -/

/-- The `m`-th stage `F_m(X, e) ⊆ F_G(X, e)` of the Graev word-length filtration. -/
noncomputable def graevFiltration (X : PointedSpace) (m : ℕ) : Set (GraevGroup X).carrier :=
  {q | ∃ (n : ℕ) (v : Fin n → X.carrier × Bool), n ≤ m ∧ q = Quotient.mk (graevSetoid X) ⟨n, v⟩}

/-- The set of elements of `FreeGroup α` whose reduced word has exact length `k`. -/
def freeWordsOfLen (α : Type) [DecidableEq α] (k : ℕ) : Set (FreeGroup α) :=
  {w : FreeGroup α | (FreeGroup.toWord w).length = k}

/-- The disconnected 0-sphere `S⁰ = ({false, true}, false)` with the discrete topology. -/
def sphere0 : PointedSpace where
  carrier := Bool
  instTop := ⊥
  pt := false

/-! ### Part 5: Milnor's free simplicial group `F(K)` -/

/-- A pointed simplicial set `(K, *_n)`. -/
structure PointedSimpSet where
  obj : ℕ → Type
  pt : ∀ n : ℕ, obj n
  map : ∀ {m n : ℕ}, (Fin (m + 1) →o Fin (n + 1)) → obj n → obj m
  map_pt : ∀ {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)), map f (pt n) = pt m
  map_id : ∀ {n : ℕ} (x : obj n), map OrderHom.id x = x
  map_comp : ∀ {k m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (g : Fin (k + 1) →o Fin (m + 1))
    (x : obj n), map (f.comp g) x = map g (map f x)

/-- A simplicial group: a contravariant functor from `Δ` to groups. -/
structure SimpGroup where
  obj : ℕ → Type
  instGrp : ∀ n : ℕ, Group (obj n)
  map : ∀ {m n : ℕ}, (Fin (m + 1) →o Fin (n + 1)) → obj n →* obj m
  map_id : ∀ {n : ℕ} (x : obj n), map OrderHom.id x = x
  map_comp : ∀ {k m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (g : Fin (k + 1) →o Fin (m + 1))
    (x : obj n), map (f.comp g) x = map g (map f x)

instance (G : SimpGroup) (n : ℕ) : Group (G.obj n) := G.instGrp n

/-- A pointed simplicial map from a pointed simplicial set `K` to a simplicial group `G`. -/
structure PointedSimpHom (K : PointedSimpSet) (G : SimpGroup) where
  app : ∀ n : ℕ, K.obj n → G.obj n
  map_pt : ∀ n : ℕ, app n (K.pt n) = 1
  natural : ∀ {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (x : K.obj n),
    app m (K.map f x) = G.map f (app n x)

/-- A morphism of simplicial groups. -/
structure SimpGroupHom (H G : SimpGroup) where
  app : ∀ n : ℕ, H.obj n →* G.obj n
  natural : ∀ {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (x : H.obj n),
    app m (H.map f x) = G.map f (app n x)

/-- Milnor's free simplicial group `F(K)` with `F(K)_n = FreeGroup {x : K_n // x ≠ *_n}`. -/
noncomputable def milnorFK (K : PointedSimpSet) : SimpGroup where
  obj n := FreeGroup {x : K.obj n // x ≠ K.pt n}
  instGrp _ := inferInstance
  map := fun {m n} f =>
    FreeGroup.lift fun x => by
      classical
      exact if h : K.map f x.1 = K.pt m then 1 else FreeGroup.of ⟨K.map f x.1, h⟩
  map_id := fun x => by
    induction x using FreeGroup.induction_on with
    | C1 => exact map_one _
    | of a =>
      simp only [FreeGroup.lift_apply_of]
      classical
      have h : K.map OrderHom.id a.1 ≠ K.pt _ := by
        rw [K.map_id]
        exact a.2
      rw [dif_neg h]
      congr 1
      exact Subtype.ext (K.map_id a.1)
    | inv_of a ih =>
      rw [map_inv, ih]
    | mul a b iha ihb =>
      rw [map_mul, iha, ihb]
  map_comp := fun f g x => by
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of a =>
      simp only [FreeGroup.lift_apply_of]
      classical
      by_cases h1 : K.map f a.1 = K.pt _
      · have h2 : K.map (f.comp g) a.1 = K.pt _ := by
          rw [K.map_comp, h1, K.map_pt]
        rw [dif_pos h2, dif_pos h1, map_one]
      · rw [dif_neg h1, FreeGroup.lift_apply_of]
        by_cases h2 : K.map g (K.map f a.1) = K.pt _
        · have h3 : K.map (f.comp g) a.1 = K.pt _ := by
            rw [K.map_comp]
            exact h2
          rw [dif_pos h3, dif_pos h2]
        · have h3 : K.map (f.comp g) a.1 ≠ K.pt _ := by
            rw [K.map_comp]
            exact h2
          rw [dif_neg h3, dif_neg h2]
          congr 1
          exact Subtype.ext (K.map_comp f g a.1)
    | inv_of a ih =>
      rw [map_inv, map_inv, map_inv, ih]
    | mul a b iha ihb =>
      rw [map_mul, map_mul, map_mul, iha, ihb]

/-- Main theorem: Five structural results on the Graev free topological group `F_G(X, e)`,
the James reduced product `J(X, e)`, and Milnor's free simplicial group `F(K)`. -/
theorem main :
    -- (1) James reduced product J(X, e): strict monoid laws and universal property
    (∀ X : PointedSpace,
      (∀ a b c : (JamesSpace X).carrier,
        jamesMul X (jamesMul X a b) c = jamesMul X a (jamesMul X b c)) ∧
      (∀ a : (JamesSpace X).carrier, jamesMul X (jamesOne X) a = a) ∧
      (∀ a : (JamesSpace X).carrier, jamesMul X a (jamesOne X) = a) ∧
      (∀ (M : Type) [TopologicalSpace M] [Monoid M] [ContinuousMul M]
          (f : C(X.carrier, M)), f X.pt = 1 →
        ∃! F : C((JamesSpace X).carrier, M),
          (∀ x : X.carrier, F (jamesIncl X x) = f x) ∧
          F (jamesOne X) = 1 ∧
          (∀ a b : (JamesSpace X).carrier, F (jamesMul X a b) = F a * F b))) ∧
    -- (2) Graev free topological group F_G(X, e): group laws, continuous inversion,
    --     algebraic isomorphism to FreeGroup {x // x ≠ e}, and universal property
    (∀ X : PointedSpace,
      (∀ a b c : (GraevGroup X).carrier,
        graevMul X (graevMul X a b) c = graevMul X a (graevMul X b c)) ∧
      (∀ a : (GraevGroup X).carrier, graevMul X (graevOne X) a = a) ∧
      (∀ a : (GraevGroup X).carrier, graevMul X a (graevOne X) = a) ∧
      (∀ a : (GraevGroup X).carrier, graevMul X (graevInv X a) a = graevOne X) ∧
      (∀ a : (GraevGroup X).carrier, graevMul X a (graevInv X a) = graevOne X) ∧
      Continuous (graevInv X) ∧
      Function.Bijective (graevToFreeGroup X) ∧
      (∀ a b : (GraevGroup X).carrier,
        graevToFreeGroup X (graevMul X a b) = graevToFreeGroup X a * graevToFreeGroup X b) ∧
      (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
          (f : C(X.carrier, G)), f X.pt = 1 →
        ∃! F : C((GraevGroup X).carrier, G),
          (∀ x : X.carrier, F (graevIncl X x) = f x) ∧
          F (graevOne X) = 1 ∧
          (∀ a b : (GraevGroup X).carrier, F (graevMul X a b) = F a * F b))) ∧
    -- (3) Canonical comparison ι : J(X, e) → F_G(X, e): injective monoid homomorphism
    --     and universal group-completion factorization
    (∀ X : PointedSpace,
      (∀ x : X.carrier, jamesToGraev X (jamesIncl X x) = graevIncl X x) ∧
      jamesToGraev X (jamesOne X) = graevOne X ∧
      (∀ a b : (JamesSpace X).carrier,
        jamesToGraev X (jamesMul X a b) = graevMul X (jamesToGraev X a) (jamesToGraev X b)) ∧
      Function.Injective (jamesToGraev X) ∧
      (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
          (Φ : C((JamesSpace X).carrier, G)),
        Φ (jamesOne X) = 1 →
        (∀ a b : (JamesSpace X).carrier, Φ (jamesMul X a b) = Φ a * Φ b) →
        ∃! Ψ : C((GraevGroup X).carrier, G),
          (∀ a : (JamesSpace X).carrier, Ψ (jamesToGraev X a) = Φ a) ∧
          Ψ (graevOne X) = 1 ∧
          (∀ a b : (GraevGroup X).carrier, Ψ (graevMul X a b) = Ψ a * Ψ b))) ∧
    -- (4) Graev filtration, exact reduced-word counting, and the S⁰ obstruction
    (∀ X : PointedSpace,
      (∀ m n : ℕ, m ≤ n → graevFiltration X m ⊆ graevFiltration X n) ∧
      (⋃ m : ℕ, graevFiltration X m) = Set.univ ∧
      graevFiltration X 0 = {graevOne X} ∧
      graevFiltration X 1 =
        Set.range (graevIncl X) ∪ Set.range (fun x => graevInv X (graevIncl X x)) ∧
      (∀ m : ℕ, ∀ q ∈ graevFiltration X m, graevInv X q ∈ graevFiltration X m) ∧
      (∀ m n : ℕ, ∀ a ∈ graevFiltration X m, ∀ b ∈ graevFiltration X n,
        graevMul X a b ∈ graevFiltration X (m + n))) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α],
      Nonempty (freeWordsOfLen α 0 ≃ Fin 1) ∧
      ∀ k : ℕ, 1 ≤ k →
        Nonempty (freeWordsOfLen α k ≃ Fin (2 * Fintype.card α * (2 * Fintype.card α - 1) ^ (k - 1)))) ∧
    (Nonempty ((JamesSpace sphere0).carrier ≃ ℕ) ∧
      Nonempty ((GraevGroup sphere0).carrier ≃ ℤ) ∧
      graevInv sphere0 (graevIncl sphere0 true) ∉ Set.range (jamesToGraev sphere0)) ∧
    -- (5) Milnor's free simplicial group F(K): universal adjunction
    (∀ (K : PointedSimpSet) (G : SimpGroup),
      Nonempty (PointedSimpHom K G ≃ SimpGroupHom (milnorFK K) G)) := by
  sorry

end OMA.S_mo_273297
