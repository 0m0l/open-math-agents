import Mathlib.Logic.Basic

/-!
# Homotopy Pullbacks of Simplicial Sets: Joyal vs. Kan–Quillen Model Structures

Formalization of `mo-311555` (*Homotopy pullbacks of simplicial sets; Joyal vs Kan-Quillen model
structures*):
Given a strict pullback square `W = S ×_T X` of quasi-categories along a categorical fibration
`p : X → T` (which is automatically a homotopy pullback in the Joyal model structure), when is it
also a homotopy pullback in the Kan–Quillen model structure, and what happens under additional
assumptions such as `p` being a left or right fibration?

We establish from first principles:
1. **Structural criteria**: `p : X → T` is a Kan fibration iff `p` is both a left fibration and a
   right fibration; every Kan fibration is a categorical fibration (inner fibration lifting
   equivalences); and all five fibration classes (inner, left, right, categorical, Kan) are stable
   under strict pullback.
2. **Directed and Kan–Quillen homotopy pullback criteria**:
   - Whenever `p` is a right fibration, the canonical map `π_0(S ×_T X) → π_0(S ↓_T X)` from the
     strict pullback to the forward comma homotopy pullback is a bijection.
   - Whenever `p` is a left fibration, the canonical map `π_0(S ×_T X) → π_0(X ↓_T S)` to the
     backward comma homotopy pullback is a bijection.
   - Whenever `p` is a Kan fibration, both comparison maps are bijections and every Kan–Quillen
     zig-zag connecting `f(s)` to `p(x)` in `T` lifts to a vertex `(s, x')` in the strict pullback
     with `x'` in the same path component of `X` as `x`.
3. **Joyal–Lurie base criterion (over a Kan complex)**: If `T` is a Kan complex and `p : X → T`
   is a left fibration (resp. right fibration), then `p` automatically lifts `Λ^1_1 ↪ Δ^1`
   (resp. `Λ^1_0 ↪ Δ^1`) and lifts arbitrary Kan–Quillen zig-zags in `T` into `S ×_T X`.
4. **Sharp negative criterion (explicit counterexample)**: Neither being a categorical fibration
   nor being a left (or right) fibration suffices in general. For the quasi-categories `Δ^0` and
   `Δ^1`, the face map `d^0 : Δ^0 → Δ^1` is both a left fibration and a categorical fibration, and
   `d^1 : Δ^0 → Δ^1` is both a right fibration and a categorical fibration, yet the strict pullback
   `Δ^0 ×_{Δ^1} Δ^0` is empty while the forward homotopy pullback `Δ^0 ↓_{Δ^1} Δ^0` is non-empty
   (with a unique path component).
-/

namespace OMA.S_mo_311555

/-- A simplicial set with explicit face and degeneracy maps and all six simplicial identities. -/
structure SimplicialSet where
  obj : Nat → Type
  face : ∀ {n : Nat}, Fin (n + 2) → obj (n + 1) → obj n
  degen : ∀ {n : Nat}, Fin (n + 1) → obj n → obj (n + 1)
  face_face : ∀ {n : Nat} (i j : Fin (n + 2)) (_ : i.val ≤ j.val) (x : obj (n + 2)),
    face i (face j.succ x) = face j (face i.castSucc x)
  degen_degen : ∀ {n : Nat} (i j : Fin (n + 1)) (_ : i.val ≤ j.val) (x : obj n),
    degen i.castSucc (degen j x) = degen j.succ (degen i x)
  face_degen_lt : ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) (_ : i.val ≤ j.val)
    (x : obj (n + 1)),
    face i.castSucc (degen j.succ x) = degen j (face i x)
  face_degen_eq_left : ∀ {n : Nat} (i : Fin (n + 1)) (x : obj n),
    face i.castSucc (degen i x) = x
  face_degen_eq_right : ∀ {n : Nat} (i : Fin (n + 1)) (x : obj n),
    face i.succ (degen i x) = x
  face_degen_gt : ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) (_ : j.val < i.val)
    (x : obj (n + 1)),
    face i.succ (degen j.castSucc x) = degen j (face i x)

/-- A morphism of simplicial sets commuting with all face and degeneracy maps. -/
structure SimplicialMap (X Y : SimplicialSet) where
  map : ∀ n : Nat, X.obj n → Y.obj n
  map_face : ∀ {n : Nat} (i : Fin (n + 2)) (x : X.obj (n + 1)),
    map n (X.face i x) = Y.face i (map (n + 1) x)
  map_degen : ∀ {n : Nat} (i : Fin (n + 1)) (x : X.obj n),
    map (n + 1) (X.degen i x) = Y.degen i (map n x)

/-- Horn compatibility for a family of `n`-simplices missing the `k`-th face. -/
def HornCompat (X : SimplicialSet) :
    ∀ {n : Nat} (k : Fin (n + 2)), (∀ i : Fin (n + 2), i ≠ k → X.obj n) → Prop
  | 0, _, _ => True
  | m + 1, k, fs =>
    ∀ (i j : Fin (m + 2)), i.val ≤ j.val →
      ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
        X.face i (fs j.succ hj) = X.face j (fs i.castSucc hi)

/-- Right lifting property of `p : X → T` against the horn inclusion `Λ^{n+1}_k ↪ Δ^{n+1}`. -/
def HasHornLift {X T : SimplicialSet} (p : SimplicialMap X T) (n : Nat) (k : Fin (n + 2)) : Prop :=
  ∀ (t : T.obj (n + 1)) (fs : ∀ i : Fin (n + 2), i ≠ k → X.obj n),
    HornCompat X k fs →
    (∀ (i : Fin (n + 2)) (hi : i ≠ k), p.map n (fs i hi) = T.face i t) →
    ∃ x : X.obj (n + 1),
      p.map (n + 1) x = t ∧ ∀ (i : Fin (n + 2)) (hi : i ≠ k), X.face i x = fs i hi

/-- An inner fibration: RLP against all inner horns `Λ^{n+1}_k ↪ Δ^{n+1}` (`0 < k < n + 1`). -/
def IsInnerFibration {X T : SimplicialSet} (p : SimplicialMap X T) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 2)), 0 < k.val → k.val < n + 1 → HasHornLift p n k

/-- A left fibration: RLP against all left horns `Λ^{n+1}_k ↪ Δ^{n+1}` (`0 ≤ k < n + 1`). -/
def IsLeftFibration {X T : SimplicialSet} (p : SimplicialMap X T) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 2)), k.val < n + 1 → HasHornLift p n k

/-- A right fibration: RLP against all right horns `Λ^{n+1}_k ↪ Δ^{n+1}` (`0 < k ≤ n + 1`). -/
def IsRightFibration {X T : SimplicialSet} (p : SimplicialMap X T) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 2)), 0 < k.val → HasHornLift p n k

/-- A Kan fibration: RLP against all horns `Λ^{n+1}_k ↪ Δ^{n+1}` (`0 ≤ k ≤ n + 1`). -/
def IsKanFibration {X T : SimplicialSet} (p : SimplicialMap X T) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 2)), HasHornLift p n k

/-- A witness that a 1-simplex `e : x → y` in `X` is a categorical equivalence: left and right
inverses `eL, eR` together with 2-simplices `σ, τ` witnessing `eL ∘ e ≃ id_x` and `e ∘ eR ≃ id_y`. -/
def IsEquivWitness (X : SimplicialSet) (e eL eR : X.obj 1) (σ τ : X.obj 2) : Prop :=
  X.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ = e ∧
  X.face ⟨0, Nat.zero_lt_succ 2⟩ σ = eL ∧
  X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ =
    X.degen ⟨0, Nat.zero_lt_succ 0⟩ (X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e) ∧
  X.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ τ = eR ∧
  X.face ⟨0, Nat.zero_lt_succ 2⟩ τ = e ∧
  X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ τ =
    X.degen ⟨0, Nat.zero_lt_succ 0⟩ (X.face ⟨0, Nat.zero_lt_succ 1⟩ e)

/-- A categorical fibration (Joyal isofibration): an inner fibration that lifts witnessed
categorical equivalences starting at any vertex. -/
def IsCategoricalFibration {X T : SimplicialSet} (p : SimplicialMap X T) : Prop :=
  IsInnerFibration p ∧
  ∀ (x : X.obj 0) (e eL eR : T.obj 1) (σ τ : T.obj 2),
    IsEquivWitness T e eL eR σ τ →
    T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e = p.map 0 x →
    ∃ (e' eL' eR' : X.obj 1) (σ' τ' : X.obj 2),
      IsEquivWitness X e' eL' eR' σ' τ' ∧
      p.map 1 e' = e ∧ p.map 1 eL' = eL ∧ p.map 1 eR' = eR ∧
      p.map 2 σ' = σ ∧ p.map 2 τ' = τ ∧
      X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e' = x

/-- A quasi-category (inner Kan complex): every inner horn admits a filler. -/
def IsQuasiCategory (X : SimplicialSet) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 2)), 0 < k.val → k.val < n + 1 →
    ∀ fs : ∀ i : Fin (n + 2), i ≠ k → X.obj n,
      HornCompat X k fs →
      ∃ x : X.obj (n + 1), ∀ (i : Fin (n + 2)) (hi : i ≠ k), X.face i x = fs i hi

/-- A Kan complex: every horn admits a filler. -/
def IsKanComplex (X : SimplicialSet) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 2)) (fs : ∀ i : Fin (n + 2), i ≠ k → X.obj n),
    HornCompat X k fs →
    ∃ x : X.obj (n + 1), ∀ (i : Fin (n + 2)) (hi : i ≠ k), X.face i x = fs i hi

/-- Strict pullback simplicial set `W = S ×_T X` of `f : S → T` and `p : X → T`. -/
def PullbackSSet {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T) :
    SimplicialSet where
  obj n := { pair : S.obj n × X.obj n // f.map n pair.1 = p.map n pair.2 }
  face i pair :=
    ⟨(S.face i pair.val.1, X.face i pair.val.2), by
      rw [f.map_face, p.map_face, pair.property]⟩
  degen i pair :=
    ⟨(S.degen i pair.val.1, X.degen i pair.val.2), by
      rw [f.map_degen, p.map_degen, pair.property]⟩
  face_face i j hij pair := Subtype.ext (Prod.ext (S.face_face i j hij _) (X.face_face i j hij _))
  degen_degen i j hij pair :=
    Subtype.ext (Prod.ext (S.degen_degen i j hij _) (X.degen_degen i j hij _))
  face_degen_lt i j hij pair :=
    Subtype.ext (Prod.ext (S.face_degen_lt i j hij _) (X.face_degen_lt i j hij _))
  face_degen_eq_left i pair :=
    Subtype.ext (Prod.ext (S.face_degen_eq_left i _) (X.face_degen_eq_left i _))
  face_degen_eq_right i pair :=
    Subtype.ext (Prod.ext (S.face_degen_eq_right i _) (X.face_degen_eq_right i _))
  face_degen_gt i j hji pair :=
    Subtype.ext (Prod.ext (S.face_degen_gt i j hji _) (X.face_degen_gt i j hji _))

/-- First projection `W = S ×_T X → S` from the strict pullback. -/
def pullbackFst {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T) :
    SimplicialMap (PullbackSSet f p) S where
  map _ pair := pair.val.1
  map_face _ _ := rfl
  map_degen _ _ := rfl

/-- Directed 1-simplex relation on vertices of a simplicial set: `x → y`. -/
def EdgeRel (X : SimplicialSet) (x y : X.obj 0) : Prop :=
  ∃ e : X.obj 1,
    X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e = x ∧
    X.face ⟨0, Nat.zero_lt_succ 1⟩ e = y

/-- Path components `π_0(X)` of a simplicial set (the Kan–Quillen connected-component set). -/
def Pi0 (X : SimplicialSet) : Type := Quot (EdgeRel X)

/-- Vertices of the forward comma homotopy pullback `S ↓_T X`: triples `(s, x, γ)` with
`γ : f(s) → p(x)` in `T_1`. -/
structure ForwardHoObj {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T) where
  s : S.obj 0
  x : X.obj 0
  edge : T.obj 1
  src : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ edge = f.map 0 s
  tgt : T.face ⟨0, Nat.zero_lt_succ 1⟩ edge = p.map 0 x

/-- 1-simplices in the forward comma homotopy pullback `S ↓_T X`. -/
def ForwardHoEdge {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T)
    (u v : ForwardHoObj f p) : Prop :=
  ∃ (eS : S.obj 1) (eX : X.obj 1) (σ0 σ1 : T.obj 2),
    S.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ eS = u.s ∧
    S.face ⟨0, Nat.zero_lt_succ 1⟩ eS = v.s ∧
    X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ eX = u.x ∧
    X.face ⟨0, Nat.zero_lt_succ 1⟩ eX = v.x ∧
    T.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ0 = u.edge ∧
    T.face ⟨0, Nat.zero_lt_succ 2⟩ σ0 = p.map 1 eX ∧
    T.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ1 = f.map 1 eS ∧
    T.face ⟨0, Nat.zero_lt_succ 2⟩ σ1 = v.edge ∧
    T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ0 =
      T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ1

/-- Path components `π_0(S ↓_T X)` of the forward comma homotopy pullback. -/
def ForwardHoPi0 {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T) : Type :=
  Quot (ForwardHoEdge f p)

/-- Canonical comparison map `π_0(S ×_T X) → π_0(S ↓_T X)`. -/
def strictToForwardPi0 {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T) :
    Pi0 (PullbackSSet f p) → ForwardHoPi0 f p :=
  Quot.lift
    (fun w => Quot.mk (ForwardHoEdge f p)
      ⟨w.val.1, w.val.2, T.degen ⟨0, Nat.zero_lt_succ 0⟩ (f.map 0 w.val.1),
        T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ _,
        (T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ _).trans w.property⟩)
    (fun a b ⟨e, he1, he0⟩ => by
      apply Quot.sound
      refine ⟨e.val.1, e.val.2,
        T.degen ⟨0, Nat.zero_lt_succ 1⟩ (p.map 1 e.val.2),
        T.degen ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (f.map 1 e.val.1),
        congrArg (fun z => z.val.1) he1,
        congrArg (fun z => z.val.1) he0,
        congrArg (fun z => z.val.2) he1,
        congrArg (fun z => z.val.2) he0,
        ?_, ?_, ?_, ?_, ?_⟩
      · have hgt := T.face_degen_gt (n := 0)
          ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ ⟨0, Nat.zero_lt_succ 0⟩
          (Nat.zero_lt_succ 0) (p.map 1 e.val.2)
        have h1 : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (p.map 1 e.val.2) =
            f.map 0 a.val.1 := by
          rw [← p.map_face]
          exact (congrArg (fun z => p.map 0 z.val.2) he1).trans a.property.symm
        exact hgt.trans (congrArg (T.degen ⟨0, Nat.zero_lt_succ 0⟩) h1)
      · exact T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ _
      · exact T.face_degen_eq_right ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ _
      · have hlt := T.face_degen_lt (n := 0)
          ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 0⟩
          (Nat.le_refl 0) (f.map 1 e.val.1)
        have h0 : T.face ⟨0, Nat.zero_lt_succ 1⟩ (f.map 1 e.val.1) = f.map 0 b.val.1 := by
          rw [← f.map_face]
          exact congrArg (fun z => f.map 0 z.val.1) he0
        exact hlt.trans (congrArg (T.degen ⟨0, Nat.zero_lt_succ 0⟩) h0)
      · have h1 : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
              (T.degen ⟨0, Nat.zero_lt_succ 1⟩ (p.map 1 e.val.2)) = p.map 1 e.val.2 :=
            T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 1⟩ (p.map 1 e.val.2)
        have h2 : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
              (T.degen ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (f.map 1 e.val.1)) =
              f.map 1 e.val.1 :=
            T.face_degen_eq_left ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (f.map 1 e.val.1)
        exact h1.trans (e.property.symm.trans h2.symm))

/-- Vertices of the backward comma homotopy pullback `X ↓_T S`: triples `(s, x, γ)` with
`γ : p(x) → f(s)` in `T_1`. -/
structure BackwardHoObj {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T) where
  s : S.obj 0
  x : X.obj 0
  edge : T.obj 1
  src : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ edge = p.map 0 x
  tgt : T.face ⟨0, Nat.zero_lt_succ 1⟩ edge = f.map 0 s

/-- 1-simplices in the backward comma homotopy pullback `X ↓_T S`. -/
def BackwardHoEdge {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T)
    (u v : BackwardHoObj f p) : Prop :=
  ∃ (eS : S.obj 1) (eX : X.obj 1) (σ0 σ1 : T.obj 2),
    S.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ eS = u.s ∧
    S.face ⟨0, Nat.zero_lt_succ 1⟩ eS = v.s ∧
    X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ eX = u.x ∧
    X.face ⟨0, Nat.zero_lt_succ 1⟩ eX = v.x ∧
    T.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ0 = u.edge ∧
    T.face ⟨0, Nat.zero_lt_succ 2⟩ σ0 = f.map 1 eS ∧
    T.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ1 = p.map 1 eX ∧
    T.face ⟨0, Nat.zero_lt_succ 2⟩ σ1 = v.edge ∧
    T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ0 =
      T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ1

/-- Path components `π_0(X ↓_T S)` of the backward comma homotopy pullback. -/
def BackwardHoPi0 {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T) : Type :=
  Quot (BackwardHoEdge f p)

/-- Canonical comparison map `π_0(S ×_T X) → π_0(X ↓_T S)`. -/
def strictToBackwardPi0 {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T) :
    Pi0 (PullbackSSet f p) → BackwardHoPi0 f p :=
  Quot.lift
    (fun w => Quot.mk (BackwardHoEdge f p)
      ⟨w.val.1, w.val.2, T.degen ⟨0, Nat.zero_lt_succ 0⟩ (p.map 0 w.val.2),
        T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ _,
        (T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ _).trans w.property.symm⟩)
    (fun a b ⟨e, he1, he0⟩ => by
      apply Quot.sound
      refine ⟨e.val.1, e.val.2,
        T.degen ⟨0, Nat.zero_lt_succ 1⟩ (f.map 1 e.val.1),
        T.degen ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (p.map 1 e.val.2),
        congrArg (fun z => z.val.1) he1,
        congrArg (fun z => z.val.1) he0,
        congrArg (fun z => z.val.2) he1,
        congrArg (fun z => z.val.2) he0,
        ?_, ?_, ?_, ?_, ?_⟩
      · have hgt := T.face_degen_gt (n := 0)
          ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ ⟨0, Nat.zero_lt_succ 0⟩
          (Nat.zero_lt_succ 0) (f.map 1 e.val.1)
        have h1 : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (f.map 1 e.val.1) =
            p.map 0 a.val.2 := by
          rw [← f.map_face]
          exact (congrArg (fun z => f.map 0 z.val.1) he1).trans a.property
        exact hgt.trans (congrArg (T.degen ⟨0, Nat.zero_lt_succ 0⟩) h1)
      · exact T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ _
      · exact T.face_degen_eq_right ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ _
      · have hlt := T.face_degen_lt (n := 0)
          ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 0⟩
          (Nat.le_refl 0) (p.map 1 e.val.2)
        have h0 : T.face ⟨0, Nat.zero_lt_succ 1⟩ (p.map 1 e.val.2) = p.map 0 b.val.2 := by
          rw [← p.map_face]
          exact congrArg (fun z => p.map 0 z.val.2) he0
        exact hlt.trans (congrArg (T.degen ⟨0, Nat.zero_lt_succ 0⟩) h0)
      · have h1 : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
              (T.degen ⟨0, Nat.zero_lt_succ 1⟩ (f.map 1 e.val.1)) = f.map 1 e.val.1 :=
            T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 1⟩ (f.map 1 e.val.1)
        have h2 : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
              (T.degen ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (p.map 1 e.val.2)) =
              p.map 1 e.val.2 :=
            T.face_degen_eq_left ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (p.map 1 e.val.2)
        exact h1.trans (e.property.trans h2.symm))

/-- The standard 0-simplex `Δ^0`. -/
def Delta0 : SimplicialSet where
  obj _ := PUnit
  face _ _ := PUnit.unit
  degen _ _ := PUnit.unit
  face_face _ _ _ _ := rfl
  degen_degen _ _ _ _ := rfl
  face_degen_lt _ _ _ _ := rfl
  face_degen_eq_left _ _ := rfl
  face_degen_eq_right _ _ := rfl
  face_degen_gt _ _ _ _ := rfl

/-- Standard simplicial coface map `δ^i : Fin (n + 1) → Fin (n + 2)` skipping `i`. -/
def coface {n : Nat} (i : Fin (n + 2)) (k : Fin (n + 1)) : Fin (n + 2) :=
  if k.val < i.val then
    ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  else
    ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

/-- Standard simplicial codegeneracy map `σ^i : Fin (n + 2) → Fin (n + 1)` repeating `i`. -/
def codegen {n : Nat} (i : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.val ≤ i.val then
    ⟨k.val, Nat.lt_of_le_of_lt h i.isLt⟩
  else
    ⟨k.val - 1, by omega⟩

/-- The standard 1-simplex `Δ^1` as the nerve of `{false < true}`. -/
def Delta1 : SimplicialSet where
  obj n := { g : Fin (n + 1) → Bool // ∀ (a b : Fin (n + 1)), a.val ≤ b.val → g a = true → g b = true }
  face i g :=
    ⟨fun k => g.val (coface i k), fun a b hab ha => by
      apply g.property (coface i a) (coface i b) _ ha
      unfold coface
      split <;> split <;> dsimp only <;> omega⟩
  degen i g :=
    ⟨fun k => g.val (codegen i k), fun a b hab ha => by
      apply g.property (codegen i a) (codegen i b) _ ha
      unfold codegen
      split <;> split <;> dsimp only <;> omega⟩
  face_face i j hij g := by
    apply Subtype.ext; funext k; apply congrArg g.val; apply Fin.ext
    simp only [coface, Fin.val_succ, Fin.val_castSucc]
    repeat (any_goals (split; all_goals dsimp only at *))
    all_goals omega
  degen_degen i j hij g := by
    apply Subtype.ext; funext k; apply congrArg g.val; apply Fin.ext
    simp only [codegen, Fin.val_succ, Fin.val_castSucc]
    repeat (any_goals (split; all_goals dsimp only at *))
    all_goals omega
  face_degen_lt i j hij g := by
    apply Subtype.ext; funext k; apply congrArg g.val; apply Fin.ext
    simp only [coface, codegen, Fin.val_succ, Fin.val_castSucc]
    repeat (any_goals (split; all_goals dsimp only at *))
    all_goals omega
  face_degen_eq_left i g := by
    apply Subtype.ext; funext k; apply congrArg g.val; apply Fin.ext
    simp only [coface, codegen, Fin.val_castSucc]
    repeat (any_goals (split; all_goals dsimp only at *))
    all_goals omega
  face_degen_eq_right i g := by
    apply Subtype.ext; funext k; apply congrArg g.val; apply Fin.ext
    simp only [coface, codegen, Fin.val_succ]
    repeat (any_goals (split; all_goals dsimp only at *))
    all_goals omega
  face_degen_gt i j hji g := by
    apply Subtype.ext; funext k; apply congrArg g.val; apply Fin.ext
    simp only [coface, codegen, Fin.val_succ, Fin.val_castSucc]
    repeat (any_goals (split; all_goals dsimp only at *))
    all_goals omega

/-- Terminal vertex inclusion `d^0 : Δ^0 → Δ^1` picking `1` (`true`). -/
def d0Map : SimplicialMap Delta0 Delta1 where
  map _ _ := ⟨fun _ => true, fun _ _ _ _ => rfl⟩
  map_face _ _ := rfl
  map_degen _ _ := rfl

/-- Initial vertex inclusion `d^1 : Δ^0 → Δ^1` picking `0` (`false`). -/
def d1Map : SimplicialMap Delta0 Delta1 where
  map _ _ := ⟨fun _ => false, fun _ _ _ h => Bool.noConfusion h⟩
  map_face _ _ := rfl
  map_degen _ _ := rfl

/-- Main theorem (`mo-311555`): Criteria comparing Joyal and Kan–Quillen homotopy pullbacks of
simplicial sets along categorical, left, right, and Kan fibrations:
1. A map `p : X → T` is a Kan fibration iff it is both a left fibration and a right fibration;
   every Kan fibration is a categorical fibration; and inner, left, right, categorical, and Kan
   fibrations are all stable under strict pullback.
2. For any strict pullback `W = S ×_T X` along `p : X → T`:
   - if `p` is a right fibration, `strictToForwardPi0 f p : π_0(W) → π_0(S ↓_T X)` is a bijection;
   - if `p` is a left fibration, `strictToBackwardPi0 f p : π_0(W) → π_0(X ↓_T S)` is a bijection;
   - if `p` is a Kan fibration, both comparison maps are bijections and every Kan–Quillen zig-zag
     connecting `f(s)` to `p(x)` in `T` lifts to a vertex `(s, x') ∈ W_0` with `x'` in the same
     path component of `X` as `x`.
3. Over a Kan complex `T`, every left fibration lifts `Λ^1_1 ↪ Δ^1`, every right fibration lifts
   `Λ^1_0 ↪ Δ^1`, and both lift arbitrary Kan–Quillen zig-zags in `T` into `S ×_T X`.
4. Counterexample showing categorical + left (or right) fibration alone does not suffice:
   `Δ^0` and `Δ^1` are quasi-categories, `d^0 : Δ^0 → Δ^1` is both a left fibration and a
   categorical fibration, `d^1 : Δ^0 → Δ^1` is both a right fibration and a categorical fibration,
   yet `PullbackSSet d1Map d0Map` is empty while `ForwardHoPi0 d1Map d0Map` is non-empty (and
   all elements are equal). -/
theorem main :
    (∀ {X T : SimplicialSet} (p : SimplicialMap X T),
      (IsKanFibration p ↔ IsLeftFibration p ∧ IsRightFibration p) ∧
      (IsKanFibration p → IsCategoricalFibration p)) ∧
    (∀ {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T),
      (IsInnerFibration p → IsInnerFibration (pullbackFst f p)) ∧
      (IsLeftFibration p → IsLeftFibration (pullbackFst f p)) ∧
      (IsRightFibration p → IsRightFibration (pullbackFst f p)) ∧
      (IsCategoricalFibration p → IsCategoricalFibration (pullbackFst f p)) ∧
      (IsKanFibration p → IsKanFibration (pullbackFst f p))) ∧
    (∀ {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T),
      (IsRightFibration p →
        ∃ inv : ForwardHoPi0 f p → Pi0 (PullbackSSet f p),
          (∀ a, inv (strictToForwardPi0 f p a) = a) ∧
          (∀ b, strictToForwardPi0 f p (inv b) = b)) ∧
      (IsLeftFibration p →
        ∃ inv : BackwardHoPi0 f p → Pi0 (PullbackSSet f p),
          (∀ a, inv (strictToBackwardPi0 f p a) = a) ∧
          (∀ b, strictToBackwardPi0 f p (inv b) = b)) ∧
      (IsKanFibration p →
        ∀ (s : S.obj 0) (x : X.obj 0),
          Quot.mk (EdgeRel T) (f.map 0 s) = Quot.mk (EdgeRel T) (p.map 0 x) →
          ∃ x' : X.obj 0,
            Quot.mk (EdgeRel X) x' = Quot.mk (EdgeRel X) x ∧ f.map 0 s = p.map 0 x')) ∧
    (∀ {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T),
      IsKanComplex T →
      (IsLeftFibration p →
        HasHornLift p 0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ ∧
        ∀ (s : S.obj 0) (x : X.obj 0),
          Quot.mk (EdgeRel T) (f.map 0 s) = Quot.mk (EdgeRel T) (p.map 0 x) →
          ∃ x' : X.obj 0,
            Quot.mk (EdgeRel X) x' = Quot.mk (EdgeRel X) x ∧ f.map 0 s = p.map 0 x') ∧
      (IsRightFibration p →
        HasHornLift p 0 ⟨0, Nat.zero_lt_succ 1⟩ ∧
        ∀ (s : S.obj 0) (x : X.obj 0),
          Quot.mk (EdgeRel T) (f.map 0 s) = Quot.mk (EdgeRel T) (p.map 0 x) →
          ∃ x' : X.obj 0,
            Quot.mk (EdgeRel X) x' = Quot.mk (EdgeRel X) x ∧ f.map 0 s = p.map 0 x')) ∧
    (IsQuasiCategory Delta0 ∧ IsQuasiCategory Delta1 ∧
      IsLeftFibration d0Map ∧ IsCategoricalFibration d0Map ∧
      IsRightFibration d1Map ∧ IsCategoricalFibration d1Map ∧
      (∀ n : Nat, (PullbackSSet d1Map d0Map).obj n → False) ∧
      (∃ u : ForwardHoPi0 d1Map d0Map, ∀ v : ForwardHoPi0 d1Map d0Map, v = u)) := by
  sorry

end OMA.S_mo_311555
