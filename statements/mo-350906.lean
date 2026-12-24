import Mathlib.Algebra.Field.Rat

namespace OMA.S_mo_350906

/-!
# Double Shuffle Lie Algebra and the Correction Term in `π_y` (MathOverflow 350906)

We formalize from first principles the noncommutative formal power series algebras
`ℚ⟨⟨x, y⟩⟩` and `ℚ⟨⟨y_1, y_2, ...⟩⟩` equipped with the coshuffle coproduct `Δ_⧢`
(`x ↦ x ⊗ 1 + 1 ⊗ x`, `y ↦ y ⊗ 1 + 1 ⊗ y`) and the costuffle coproduct `Δ_*`
(`y_i ↦ ∑_{m+n=i} y_m ⊗ y_n` with `y_0 = 1`), the natural projection `π̃_y`, and the
corrected map
`π_y(f) = π̃_y(f) + ∑_{n ≥ 2} (f | x^{n-1} y) ((-1)^{n-1} / n) y_1^n`.

`main` explains precisely how the Extended Double Shuffle (EDS) regularization comparison
`Φ_* = Γ_Φ(y_1) · π̃_y(Φ)` produces the summation term in `π_y` and why it is necessary:
1. `deltaShuffle` and `deltaStuffle` are genuine algebra homomorphisms satisfying the
   exact generator formulas for `Δ_⧢` and `Δ_*`.
2. `piYtilde` satisfies the exact monomial formula on `x^{k_1-1}y⋯x^{k_n-1}yx^{k_{n+1}}`.
3. Passing to first-order infinitesimal deformations `Φ_ε = 1 + ε f` over `ℚ[ε]/(ε²)`
   linearizes the group-like EDS comparison `Φ ↦ Γ_Φ(y_1) · π̃_y(Φ)` into
   `1 + ε π_y(f)`, sending `Δ_⧢`-group-like elements to `Δ_⧢`-primitive elements and
   `Δ_*`-group-like EDS images to `Δ_*`-primitive images `π_y(f)`.
4. Every `Δ_⧢`-primitive series has `(π̃_y f)(y_1^n) = 0` for all `n ≥ 2`, whereas every
   `Δ_*`-primitive series satisfies `g(y_1^2) = -(1/2) g(y_2)`; hence `π̃_y(f)` fails to be
   `Δ_*`-primitive whenever `(f | xy) ≠ 0`.
5. Explicit Lie elements `f_2 = [x, y]` and `f_3 = [x, [x, y]] - [y, [x, y]]` are
   `Δ_⧢`-primitive with `π̃_y(f_i)` non-`Δ_*`-primitive and `π_y(f_i)` `Δ_*`-primitive.
-/

inductive XY where
  | x
  | y
  deriving DecidableEq

abbrev WordXY := List XY

structure YIdx where
  pred : Nat
  deriving DecidableEq

def YIdx.add (a b : YIdx) : YIdx :=
  ⟨a.pred + b.pred + 1⟩

def yGen (k : Nat) : YIdx :=
  ⟨k⟩

def y1 : YIdx :=
  ⟨0⟩

def y2 : YIdx :=
  ⟨1⟩

abbrev WordY := List YIdx

abbrev Series (α : Type) := List α → ℚ

abbrev Tensor (α : Type) := List α × List α → ℚ

def sumRat : List ℚ → ℚ
  | [] => 0
  | a :: l => a + sumRat l

def splits {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: as => ([], a :: as) :: (splits as).map (fun p => (a :: p.1, p.2))

def zeroSeries {α : Type} : Series α :=
  fun _ => 0

def oneSeries {α : Type} : Series α
  | [] => 1
  | _ :: _ => 0

def addSeries {α : Type} (f g : Series α) : Series α :=
  fun w => f w + g w

def subSeries {α : Type} (f g : Series α) : Series α :=
  fun w => f w - g w

def mulSeries {α : Type} (f g : Series α) : Series α :=
  fun w => sumRat ((splits w).map (fun p => f p.1 * g p.2))

def bracketSeries {α : Type} (f g : Series α) : Series α :=
  subSeries (mulSeries f g) (mulSeries g f)

def genSeries {α : Type} [DecidableEq α] (a : α) : Series α :=
  fun w => if w = [a] then 1 else 0

def pureTensor {α : Type} (f g : Series α) : Tensor α :=
  fun uv => f uv.1 * g uv.2

def addTensor {α : Type} (F G : Tensor α) : Tensor α :=
  fun uv => F uv + G uv

def mulTensor {α : Type} (F G : Tensor α) : Tensor α :=
  fun uv =>
    sumRat ((splits uv.1).map (fun p =>
      sumRat ((splits uv.2).map (fun q => F (p.1, q.1) * G (p.2, q.2)))))

def shuffle : WordXY → WordXY → List WordXY
  | [], v => [v]
  | u, [] => [u]
  | a :: u, b :: v =>
      (shuffle u (b :: v)).map (a :: ·) ++ (shuffle (a :: u) v).map (b :: ·)

def deltaShuffle (f : Series XY) : Tensor XY :=
  fun uv => sumRat ((shuffle uv.1 uv.2).map f)

def IsPrimShuffle (f : Series XY) : Prop :=
  deltaShuffle f = addTensor (pureTensor f oneSeries) (pureTensor oneSeries f)

def stuffle : WordY → WordY → List WordY
  | [], v => [v]
  | u, [] => [u]
  | a :: u, b :: v =>
      (stuffle u (b :: v)).map (a :: ·) ++
      (stuffle (a :: u) v).map (b :: ·) ++
      (stuffle u v).map (YIdx.add a b :: ·)

def deltaStuffle (g : Series YIdx) : Tensor YIdx :=
  fun uv => sumRat ((stuffle uv.1 uv.2).map g)

def IsPrimStuffle (g : Series YIdx) : Prop :=
  deltaStuffle g = addTensor (pureTensor g oneSeries) (pureTensor oneSeries g)

def stuffleGenRHS (k : Nat) : Tensor YIdx :=
  fun uv =>
    pureTensor (genSeries (yGen k)) oneSeries uv +
    pureTensor oneSeries (genSeries (yGen k)) uv +
    sumRat ((List.range k).map (fun m =>
      pureTensor (genSeries (yGen m)) (genSeries (yGen (k - 1 - m))) uv))

def encodeGen (g : YIdx) : WordXY :=
  List.replicate g.pred XY.x ++ [XY.y]

def encodeWord (w : WordY) : WordXY :=
  (w.map encodeGen).flatten

def piYtilde (f : Series XY) : Series YIdx :=
  fun w => f (encodeWord w)

def isY1PowerGe2 (w : WordY) : Bool :=
  decide (2 ≤ w.length) && w.all (fun g => decide (g = y1))

def corrTerm (f : Series XY) : Series YIdx :=
  fun w =>
    if isY1PowerGe2 w then
      f (List.replicate (w.length - 1) XY.x ++ [XY.y]) *
        ((-1 : ℚ) ^ (w.length - 1) / (w.length : ℚ))
    else 0

def piY (f : Series XY) : Series YIdx :=
  addSeries (piYtilde f) (corrTerm f)

abbrev DualSeries (α : Type) := Series α × Series α

abbrev DualTensor (α : Type) := Tensor α × Tensor α

def oneDualSeries {α : Type} : DualSeries α :=
  (oneSeries, zeroSeries)

def mulDualSeries {α : Type} (p q : DualSeries α) : DualSeries α :=
  (mulSeries p.1 q.1, addSeries (mulSeries p.1 q.2) (mulSeries p.2 q.1))

def pureDualTensor {α : Type} (p q : DualSeries α) : DualTensor α :=
  (pureTensor p.1 q.1, addTensor (pureTensor p.1 q.2) (pureTensor p.2 q.1))

def powDualSeries {α : Type} (p : DualSeries α) : Nat → DualSeries α
  | 0 => oneDualSeries
  | k + 1 => mulDualSeries p (powDualSeries p k)

def factNat : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factNat k

def expDualSeries {α : Type} (h : DualSeries α) : DualSeries α :=
  (fun w =>
      sumRat ((List.range (w.length + 1)).map (fun k =>
        (powDualSeries h k).1 w / (factNat k : ℚ))),
   fun w =>
      sumRat ((List.range (w.length + 1)).map (fun k =>
        (powDualSeries h k).2 w / (factNat k : ℚ))))

def gammaFactorDual (Phi : DualSeries XY) : DualSeries YIdx :=
  expDualSeries (corrTerm Phi.1, corrTerm Phi.2)

def edsMapDual (Phi : DualSeries XY) : DualSeries YIdx :=
  mulDualSeries (gammaFactorDual Phi) (piYtilde Phi.1, piYtilde Phi.2)

def IsGroupLikeShuffleDual (Phi : DualSeries XY) : Prop :=
  (deltaShuffle Phi.1, deltaShuffle Phi.2) = pureDualTensor Phi Phi

def IsGroupLikeStuffleDual (Psi : DualSeries YIdx) : Prop :=
  (deltaStuffle Psi.1, deltaStuffle Psi.2) = pureDualTensor Psi Psi

def lieX : Series XY :=
  genSeries XY.x

def lieY : Series XY :=
  genSeries XY.y

def f2 : Series XY :=
  bracketSeries lieX lieY

def f3 : Series XY :=
  subSeries (bracketSeries lieX f2) (bracketSeries lieY f2)

theorem main :
    (deltaShuffle oneSeries = pureTensor oneSeries oneSeries ∧
      deltaShuffle lieX = addTensor (pureTensor lieX oneSeries) (pureTensor oneSeries lieX) ∧
      deltaShuffle lieY = addTensor (pureTensor lieY oneSeries) (pureTensor oneSeries lieY) ∧
      (∀ f g : Series XY, deltaShuffle (mulSeries f g) = mulTensor (deltaShuffle f) (deltaShuffle g))) ∧
    (deltaStuffle oneSeries = pureTensor oneSeries oneSeries ∧
      (∀ k : Nat, deltaStuffle (genSeries (yGen k)) = stuffleGenRHS k) ∧
      (∀ f g : Series YIdx, deltaStuffle (mulSeries f g) = mulTensor (deltaStuffle f) (deltaStuffle g))) ∧
    (∀ (w : WordY) (k : Nat),
      piYtilde (fun u => if u = encodeWord w ++ List.replicate k XY.x then 1 else 0) =
        if k = 0 then (fun v => if v = w then 1 else 0) else zeroSeries) ∧
    (∀ f : Series XY,
      (IsGroupLikeShuffleDual (oneSeries, f) ↔ IsPrimShuffle f) ∧
      edsMapDual (oneSeries, f) = (oneSeries, piY f) ∧
      (IsGroupLikeStuffleDual (edsMapDual (oneSeries, f)) ↔ IsPrimStuffle (piY f))) ∧
    ((∀ f : Series XY, IsPrimShuffle f → ∀ n : Nat, 2 ≤ n → piYtilde f (List.replicate n y1) = 0) ∧
      (∀ g : Series YIdx, IsPrimStuffle g → g [y1, y1] = -(1 / 2 : ℚ) * g [y2]) ∧
      (∀ f : Series XY, IsPrimShuffle f → f [XY.x, XY.y] ≠ 0 → ¬ IsPrimStuffle (piYtilde f))) ∧
    ((IsPrimShuffle f2 ∧ ¬ IsPrimStuffle (piYtilde f2) ∧ IsPrimStuffle (piY f2)) ∧
      (IsPrimShuffle f3 ∧ ¬ IsPrimStuffle (piYtilde f3) ∧ IsPrimStuffle (piY f3))) := by
  sorry

end OMA.S_mo_350906
