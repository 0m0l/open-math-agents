import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.CompactOpen

open scoped unitInterval Topology

/-!
# The key step in Serre's method on higher homotopy groups (`mo-435823`)

We formalize the homotopy-fiber construction underlying Serre's method of killing
homotopy groups (Whitehead towers):

1. Given a pointed map `φ : X → K`, we construct its homotopy fiber
   `E_φ = HomotopyFiber φ = {(x, γ) ∈ X × P_0 K | γ 1 = φ x}` together with the
   bundle projection `fiberProj φ : E_φ → X`, fiber inclusion
   `fiberIncl φ : Ω K → E_φ`, loop-space shift
   `loopShift K k : π_{k+1}(K) → π_k(Ω K)`, and connecting map
   `connectingMap φ k = loopShift K k ∘ φ_* : π_{k+1}(X) → π_k(Ω K)`.
   We state exactness of the resulting homotopy fiber sequence
   `... → π_{k+1}(X) → π_k(Ω K) → π_k(E_φ) → π_k(X) → ...`
   and the group-homomorphism properties of induced maps and `loopShift`.
2. **Question 1 (Killing `π_n`)**: For `n ≥ 2`, an `(n - 1)`-connected pointed space `X`,
   an Eilenberg–MacLane space `K` of degree `n`, and a pointed map `φ : X → K`
   whose connecting map `π_n(X) → π_{n-1}(Ω K)` is bijective, the homotopy fiber
   `E_φ` is `n`-connected (in particular `π_n(E_φ) = 0`), the projection
   `fiberProj φ` induces bijections `π_k(E_φ) ≃ π_k(X)` for all `k > n`, and the
   fiber `Ω K` is an Eilenberg–MacLane space of degree `n - 1`.
3. **Question 2 (Functoriality and the 5-step Hurewicz diagram)**: Given pointed maps
   `f : X → Y`, `g : K_X → K_Y`, and a basepoint-preserving homotopy
   `H : (φ_Y ∘ f) ≃_* (g ∘ φ_X)`, the explicit homotopy-pullback lift
   `f^E = fiberLift φ_X φ_Y f g H : E_{φ_X} → E_{φ_Y}` satisfies
   `fiberProj φ_Y ∘ f^E = f ∘ fiberProj φ_X` strictly, and for any functorial
   homology theory equipped with a Hurewicz natural transformation that is bijective
   on `n`-connected spaces, the 5-step composite
   `π_{n+1}(X) →[b_X⁻¹] π_{n+1}(E_X) →[h_X] H_{n+1}(E_X) →[H(f^E)] H_{n+1}(E_Y)
    →[h_Y⁻¹] π_{n+1}(E_Y) →[b_Y] π_{n+1}(Y)`
   equals `π_{n+1}(f)`.
-/

namespace OMA.S_mo_435823

/-- A pointed topological space in `Type`. -/
structure PointedSpace where
  carrier : Type
  topology : TopologicalSpace carrier
  pt : carrier

instance (X : PointedSpace) : TopologicalSpace X.carrier := X.topology

/-- A basepoint-preserving continuous map between pointed spaces. -/
structure PointedMap (X Y : PointedSpace) where
  toFun : C(X.carrier, Y.carrier)
  map_pt : toFun X.pt = Y.pt

/-- Composition of pointed maps. -/
def PointedMap.comp {X Y Z : PointedSpace}
    (g : PointedMap Y Z) (f : PointedMap X Y) : PointedMap X Z where
  toFun := g.toFun.comp f.toFun
  map_pt := by simp [f.map_pt, g.map_pt]

/-- Postcomposition of a generalized loop by a pointed map. -/
def PointedMap.genLoopMap {X Y : PointedSpace} (f : PointedMap X Y) (k : ℕ)
    (p : GenLoop (Fin k) X.carrier X.pt) : GenLoop (Fin k) Y.carrier Y.pt :=
  ⟨f.toFun.comp p.1, fun y hy => by
    change f.toFun (p y) = Y.pt
    rw [GenLoop.boundary p y hy, f.map_pt]⟩

/-- The map induced by a pointed map on the `k`-th homotopy group `π_k`. -/
def PointedMap.piMap {X Y : PointedSpace} (f : PointedMap X Y) (k : ℕ) :
    π_ k X.carrier X.pt → π_ k Y.carrier Y.pt :=
  Quotient.lift (fun p => ⟦f.genLoopMap k p⟧) fun p q h => by
    rcases h with ⟨H⟩
    apply Quotient.sound
    exact ⟨{
      toFun := fun tx => f.toFun (H tx)
      continuous_toFun := f.toFun.continuous.comp H.continuous
      map_zero_left := fun y => congrArg f.toFun (H.apply_zero y)
      map_one_left := fun y => congrArg f.toFun (H.apply_one y)
      prop' := fun t y hy => by
        change f.toFun (H (t, y)) = f.toFun (p y)
        exact congrArg f.toFun (H.prop' t y hy)
    }⟩

/-- The based path space `P_0 K = {γ : C(I, K) | γ 0 = k_0}` with constant basepoint. -/
def PathSpace (K : PointedSpace) : PointedSpace where
  carrier := { γ : C(I, K.carrier) // γ 0 = K.pt }
  topology := inferInstance
  pt := ⟨ContinuousMap.const I K.pt, rfl⟩

/-- The based loop space `Ω K = Path k_0 k_0` as a pointed space with basepoint `Path.refl`. -/
def LoopSpacePt (K : PointedSpace) : PointedSpace where
  carrier := Path K.pt K.pt
  topology := inferInstance
  pt := Path.refl K.pt

/-- The homotopy fiber (mapping path space pullback) of `φ : X → K`:
`E_φ = {(x, γ) ∈ X × P_0 K | γ 1 = φ x}`. -/
def HomotopyFiber {X K : PointedSpace} (φ : PointedMap X K) : PointedSpace where
  carrier := { p : X.carrier × (PathSpace K).carrier // p.2.1 1 = φ.toFun p.1 }
  topology := inferInstance
  pt := ⟨(X.pt, (PathSpace K).pt), φ.map_pt.symm⟩

/-- The canonical bundle projection `E_φ → X`, `(x, γ) ↦ x`. -/
def fiberProj {X K : PointedSpace} (φ : PointedMap X K) :
    PointedMap (HomotopyFiber φ) X where
  toFun := ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
  map_pt := rfl

/-- The canonical fiber inclusion `Ω K → E_φ`, `ω ↦ (x_0, ω)`. -/
def fiberIncl {X K : PointedSpace} (φ : PointedMap X K) :
    PointedMap (LoopSpacePt K) (HomotopyFiber φ) where
  toFun :=
    ⟨fun ω => ⟨(X.pt, ⟨ω.toContinuousMap, ω.source⟩), ω.target.trans φ.map_pt.symm⟩,
      Continuous.subtype_mk
        (continuous_const.prodMk (Continuous.subtype_mk continuous_induced_dom _)) _⟩
  map_pt := by
    apply Subtype.ext
    apply Prod.ext rfl
    apply Subtype.ext
    ext t
    rfl

/-- Shift an `(k + 1)`-cube generalized loop in `K` to a `k`-cube generalized loop in `Ω K`
by currying the `0`-th coordinate. -/
def loopShiftGen (K : PointedSpace) (k : ℕ)
    (p : GenLoop (Fin (k + 1)) K.carrier K.pt) :
    GenLoop (Fin k) (LoopSpacePt K).carrier (LoopSpacePt K).pt :=
  ⟨⟨fun y =>
      { toFun := fun t => p (Fin.cons t y)
        continuous_toFun := p.1.continuous.comp
          (continuous_pi fun i => Fin.cases continuous_id (fun _ => continuous_const) i)
        source' := p.2 (Fin.cons 0 y) ⟨0, Or.inl rfl⟩
        target' := p.2 (Fin.cons 1 y) ⟨0, Or.inr rfl⟩ },
    Path.continuous_uncurry_iff.1 <|
      p.1.continuous.comp
        (continuous_pi fun i =>
          Fin.cases continuous_snd (fun j => (continuous_apply j).comp continuous_fst) i)⟩,
    fun y hy => by
      rcases hy with ⟨j, hj⟩
      exact Path.ext (funext fun t => p.2 (Fin.cons t y) ⟨j.succ, hj⟩)⟩

/-- The loop-space shift map `π_{k+1}(K) → π_k(Ω K)`. -/
def loopShift (K : PointedSpace) (k : ℕ) :
    π_ (k + 1) K.carrier K.pt → π_ k (LoopSpacePt K).carrier (LoopSpacePt K).pt :=
  Quotient.lift (fun p => ⟦loopShiftGen K k p⟧) fun p q h => by
    rcases h with ⟨H⟩
    apply Quotient.sound
    refine ⟨{
      toFun := fun ry =>
        { toFun := fun t => H (ry.1, Fin.cons t ry.2)
          continuous_toFun := H.continuous.comp <|
            continuous_const.prodMk
              (continuous_pi fun i => Fin.cases continuous_id (fun _ => continuous_const) i)
          source' := by
            have h0 := H.prop' ry.1 (Fin.cons 0 ry.2) ⟨0, Or.inl rfl⟩
            exact h0.trans (p.2 (Fin.cons 0 ry.2) ⟨0, Or.inl rfl⟩)
          target' := by
            have h1 := H.prop' ry.1 (Fin.cons 1 ry.2) ⟨0, Or.inr rfl⟩
            exact h1.trans (p.2 (Fin.cons 1 ry.2) ⟨0, Or.inr rfl⟩) }
      continuous_toFun := Path.continuous_uncurry_iff.1 <|
        H.continuous.comp <|
          (continuous_fst.comp continuous_fst).prodMk
            (continuous_pi fun i =>
              Fin.cases continuous_snd
                (fun j => (continuous_apply j).comp (continuous_snd.comp continuous_fst)) i)
      map_zero_left := fun y =>
        Path.ext (funext fun t => H.apply_zero (Fin.cons t y))
      map_one_left := fun y =>
        Path.ext (funext fun t => H.apply_one (Fin.cons t y))
      prop' := fun r y hy => by
        rcases hy with ⟨j, hj⟩
        exact Path.ext (funext fun t => H.prop' r (Fin.cons t y) ⟨j.succ, hj⟩)
    }⟩

/-- The connecting map `∂_k : π_{k+1}(X) → π_k(Ω K)` of the homotopy fiber sequence. -/
def connectingMap {X K : PointedSpace} (φ : PointedMap X K) (k : ℕ) :
    π_ (k + 1) X.carrier X.pt → π_ k (LoopSpacePt K).carrier (LoopSpacePt K).pt :=
  fun a => loopShift K k (φ.piMap (k + 1) a)

/-- Explicit path concatenation in `K_Y` from `K_Y.pt` to `φ_Y (f x)` induced by `g` and
a basepoint-preserving homotopy `H : (φ_Y ∘ f) ≃_* (g ∘ φ_X)`. -/
noncomputable def fiberLiftPathFun {X Y K_X K_Y : PointedSpace}
    (φ_X : PointedMap X K_X) (φ_Y : PointedMap Y K_Y)
    (f : PointedMap X Y) (g : PointedMap K_X K_Y)
    (H : (φ_Y.comp f).toFun.HomotopyRel (g.comp φ_X).toFun {X.pt})
    (p : (HomotopyFiber φ_X).carrier) (s : I) : K_Y.carrier :=
  if (s : ℝ) ≤ 1 / 2 then
    g.toFun (p.1.2.1 ⟨min 1 (max 0 (2 * (s : ℝ))),
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩)
  else
    H (unitInterval.symm ⟨min 1 (max 0 (2 * (s : ℝ) - 1)),
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩, p.1.1)

/-- Functorial lift `f^E : E_{φ_X} → E_{φ_Y}` induced by a homotopy-commutative square
`(f, g, H)` with `H : (φ_Y ∘ f) ≃_* (g ∘ φ_X)`. -/
noncomputable def fiberLift {X Y K_X K_Y : PointedSpace}
    (φ_X : PointedMap X K_X) (φ_Y : PointedMap Y K_Y)
    (f : PointedMap X Y) (g : PointedMap K_X K_Y)
    (H : (φ_Y.comp f).toFun.HomotopyRel (g.comp φ_X).toFun {X.pt}) :
    PointedMap (HomotopyFiber φ_X) (HomotopyFiber φ_Y) :=
  have hContPath : Continuous (fun p : (HomotopyFiber φ_X).carrier => p.1.2.1) :=
    (continuous_subtype_val : Continuous fun γ : (PathSpace K_X).carrier => γ.1).comp
      (continuous_snd.comp
        (continuous_subtype_val : Continuous fun p : (HomotopyFiber φ_X).carrier => p.1))
  have hContX : Continuous (fun p : (HomotopyFiber φ_X).carrier => p.1.1) :=
    continuous_fst.comp
      (continuous_subtype_val : Continuous fun p : (HomotopyFiber φ_X).carrier => p.1)
  have hCont : Continuous (fun q : (HomotopyFiber φ_X).carrier × I =>
      fiberLiftPathFun φ_X φ_Y f g H q.1 q.2) := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    · exact g.toFun.continuous.comp <|
        continuous_eval.comp <|
          (hContPath.comp continuous_fst).prodMk
            (Continuous.subtype_mk
              (continuous_const.min (continuous_const.max
                (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))) _)
    · exact H.continuous.comp <|
        (unitInterval.continuous_symm.comp
          (Continuous.subtype_mk
            (continuous_const.min (continuous_const.max
              ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
                continuous_const))) _)).prodMk
          (hContX.comp continuous_fst)
    · intro q hq
      have h1 : (⟨min 1 (max 0 (2 * (q.2 : ℝ))),
          ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : I) = 1 := by
        ext; dsimp; rw [max_eq_right (by linarith), min_eq_right (by linarith)]; linarith
      have h0 : (⟨min 1 (max 0 (2 * (q.2 : ℝ) - 1)),
          ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : I) = 0 := by
        ext; dsimp; rw [max_eq_right (by linarith), min_eq_right (by linarith)]; linarith
      rw [h1, h0, q.1.2, unitInterval.symm_zero]
      exact (H.apply_one q.1.1.1).symm
  have hStart : ∀ p : (HomotopyFiber φ_X).carrier,
      fiberLiftPathFun φ_X φ_Y f g H p 0 = K_Y.pt := fun p => by
    dsimp only [fiberLiftPathFun]
    have h0le : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    rw [if_pos h0le]
    have h0 : (⟨min 1 (max 0 (2 * ((0 : I) : ℝ))),
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : I) = 0 := by
      ext; norm_num
    rw [h0, p.1.2.2, g.map_pt]
  have hEnd : ∀ p : (HomotopyFiber φ_X).carrier,
      fiberLiftPathFun φ_X φ_Y f g H p 1 = φ_Y.toFun (f.toFun p.1.1) := fun p => by
    dsimp only [fiberLiftPathFun]
    have h1nle : ¬ (((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
    rw [if_neg h1nle]
    have h1 : (⟨min 1 (max 0 (2 * ((1 : I) : ℝ) - 1)),
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : I) = 1 := by
      ext; norm_num
    rw [h1, unitInterval.symm_one]
    exact H.apply_zero p.1.1
  { toFun :=
      ⟨fun p =>
        ⟨(f.toFun p.1.1,
          ⟨⟨fun s => fiberLiftPathFun φ_X φ_Y f g H p s,
              hCont.comp (continuous_const.prodMk continuous_id)⟩,
            hStart p⟩),
          hEnd p⟩,
        Continuous.subtype_mk
          ((f.toFun.continuous.comp hContX).prodMk
            (Continuous.subtype_mk
              (ContinuousMap.continuous_of_continuous_uncurry _ hCont) hStart))
          hEnd⟩
    map_pt := by
      refine Subtype.ext (Prod.ext f.map_pt (Subtype.ext ?_))
      ext s
      change fiberLiftPathFun φ_X φ_Y f g H (HomotopyFiber φ_X).pt s = K_Y.pt
      dsimp only [fiberLiftPathFun]
      split_ifs with hs
      · exact g.map_pt
      · have hpt := H.prop'
          (unitInterval.symm ⟨min 1 (max 0 (2 * (s : ℝ) - 1)),
            ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩)
          X.pt rfl
        exact hpt.trans (by simp [PointedMap.comp, f.map_pt, φ_Y.map_pt]) }

/-- A pointed space `X` is `m`-connected if `π_k(X)` is trivial for all `k ≤ m`. -/
def IsConnectedUpTo (X : PointedSpace) (m : ℕ) : Prop :=
  ∀ k ≤ m, Subsingleton (π_ k X.carrier X.pt)

/-- A pointed space `K` is an Eilenberg–MacLane space of degree `n` if `π_k(K)` is trivial
for all `k ≠ n`. -/
def IsEilenbergMacLane (K : PointedSpace) (n : ℕ) : Prop :=
  ∀ k, k ≠ n → Subsingleton (π_ k K.carrier K.pt)

/-- Axiomatic packaging of a functorial homology group `H_{n+1}` equipped with a natural
Hurewicz transformation `π_{n+1}(Z) → H_{n+1}(Z)` that is bijective on `n`-connected spaces. -/
structure HurewiczData (n : ℕ) where
  H : PointedSpace → Type
  HMap : ∀ {X Y : PointedSpace}, PointedMap X Y → H X → H Y
  hurewicz : ∀ Z : PointedSpace, π_ (n + 1) Z.carrier Z.pt → H Z
  hurewicz_natural : ∀ {X Y : PointedSpace} (u : PointedMap X Y)
    (a : π_ (n + 1) X.carrier X.pt),
    HMap u (hurewicz X a) = hurewicz Y (u.piMap (n + 1) a)
  hurewicz_bijective : ∀ Z : PointedSpace,
    IsConnectedUpTo Z n → Function.Bijective (hurewicz Z)

/-- **Main Theorem (`mo-435823`)**:
1. Exactness and group-homomorphism properties of the homotopy fiber sequence
   `Ω K → E_φ → X → K` for every pointed map `φ : X → K`.
2. **Serre's killing-`π_n` construction (Question 1)**: For `n ≥ 2`, an `(n - 1)`-connected
   space `X`, an Eilenberg–MacLane space `K` of degree `n`, and `φ : X → K` with bijective
   connecting map `π_n(X) → π_{n-1}(Ω K)`, the homotopy fiber `E_φ` is `n`-connected,
   `fiberProj φ` induces bijections `π_k(E_φ) ≃ π_k(X)` for all `k > n`, and `Ω K` is an
   Eilenberg–MacLane space of degree `n - 1`.
3. **Functoriality and the 5-step Hurewicz diagram (Question 2)**: For any homotopy-commutative
   square `(f, g, H)` between two such spaces, `f^E = fiberLift φ_X φ_Y f g H` satisfies
   `fiberProj φ_Y ∘ f^E = f ∘ fiberProj φ_X`, and for every `HurewiczData n`, the 5-step
   composition `b_Y ∘ h_Y⁻¹ ∘ HMap(f^E) ∘ h_X ∘ b_X⁻¹` equals `f.piMap (n + 1)`. -/
theorem main :
    -- Part 1: Homotopy fiber sequence exactness & group homomorphism properties
    (∀ (X Y : PointedSpace) (f : PointedMap X Y) (k : ℕ),
      f.piMap (k + 1) 1 = 1 ∧
      ∀ a b, f.piMap (k + 1) (a * b) = f.piMap (k + 1) a * f.piMap (k + 1) b) ∧
    (∀ (K : PointedSpace) (k : ℕ),
      Function.Bijective (loopShift K k) ∧
      (loopShift K (k + 1) 1 = 1 ∧
        ∀ a b, loopShift K (k + 1) (a * b) =
          loopShift K (k + 1) a * loopShift K (k + 1) b)) ∧
    (∀ (X K : PointedSpace) (φ : PointedMap X K) (k : ℕ),
      (∀ a : π_ (k + 1) X.carrier X.pt,
        a ∈ Set.range ((fiberProj φ).piMap (k + 1)) ↔
          connectingMap φ k a = ⟦GenLoop.const⟧) ∧
      (∀ e : π_ (k + 1) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt,
        (fiberProj φ).piMap (k + 1) e = 1 ↔
          e ∈ Set.range ((fiberIncl φ).piMap (k + 1))) ∧
      (∀ w : π_ k (LoopSpacePt K).carrier (LoopSpacePt K).pt,
        (fiberIncl φ).piMap k w = ⟦GenLoop.const⟧ ↔
          w ∈ Set.range (connectingMap φ k))) ∧
    -- Part 2: Serre's killing-π_n theorem (Question 1)
    (∀ (n : ℕ), 2 ≤ n →
      ∀ (X K : PointedSpace) (φ : PointedMap X K),
        IsConnectedUpTo X (n - 1) →
        IsEilenbergMacLane K n →
        Function.Bijective (connectingMap φ (n - 1)) →
        IsConnectedUpTo (HomotopyFiber φ) n ∧
        (∀ k, n < k → Function.Bijective ((fiberProj φ).piMap k)) ∧
        IsEilenbergMacLane (LoopSpacePt K) (n - 1)) ∧
    -- Part 3: Functoriality and 5-step Hurewicz diagram (Question 2)
    (∀ (n : ℕ), 2 ≤ n →
      ∀ (X Y K_X K_Y : PointedSpace)
        (φ_X : PointedMap X K_X) (φ_Y : PointedMap Y K_Y)
        (f : PointedMap X Y) (g : PointedMap K_X K_Y)
        (H : (φ_Y.comp f).toFun.HomotopyRel (g.comp φ_X).toFun {X.pt}),
        IsConnectedUpTo X (n - 1) →
        IsEilenbergMacLane K_X n →
        Function.Bijective (connectingMap φ_X (n - 1)) →
        IsConnectedUpTo Y (n - 1) →
        IsEilenbergMacLane K_Y n →
        Function.Bijective (connectingMap φ_Y (n - 1)) →
        let fE := fiberLift φ_X φ_Y f g H
        (fiberProj φ_Y).comp fE = f.comp (fiberProj φ_X) ∧
        ∀ (HD : HurewiczData n),
          ∃ (b_X : π_ (n + 1) (HomotopyFiber φ_X).carrier (HomotopyFiber φ_X).pt ≃
              π_ (n + 1) X.carrier X.pt)
            (b_Y : π_ (n + 1) (HomotopyFiber φ_Y).carrier (HomotopyFiber φ_Y).pt ≃
              π_ (n + 1) Y.carrier Y.pt)
            (h_X : π_ (n + 1) (HomotopyFiber φ_X).carrier (HomotopyFiber φ_X).pt ≃
              HD.H (HomotopyFiber φ_X))
            (h_Y : π_ (n + 1) (HomotopyFiber φ_Y).carrier (HomotopyFiber φ_Y).pt ≃
              HD.H (HomotopyFiber φ_Y)),
            (∀ e, b_X e = (fiberProj φ_X).piMap (n + 1) e) ∧
            (∀ e, b_Y e = (fiberProj φ_Y).piMap (n + 1) e) ∧
            (∀ e, h_X e = HD.hurewicz (HomotopyFiber φ_X) e) ∧
            (∀ e, h_Y e = HD.hurewicz (HomotopyFiber φ_Y) e) ∧
            (∀ a : π_ (n + 1) X.carrier X.pt,
              b_Y (h_Y.symm (HD.HMap fE (h_X (b_X.symm a)))) = f.piMap (n + 1) a)) := by
  sorry

end OMA.S_mo_435823
