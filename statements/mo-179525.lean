import Mathlib

/-!
MO 179525. Use the operator norm form of the multiindex estimates:
all vertical slots range over the unit ball (equivalently in finite
dimension expand in an orthonormal basis). Base words are arbitrary
constant directional derivatives. Test on every open subchart with
one bound on the WHOLE subchart.

Use a Euclidean fibre length and a locally flat metric connection given
by germs of horizontal lifts. Only the germ at y=x of y ↦ L x y v
matters. Away from the diagonal the map may even be zero. There is
no global composition law or trivial holonomy requirement.
-/
open Bundle
open scoped Manifold ContDiff Topology
noncomputable section
namespace OMA.S_mo_179525
namespace SymbolTest

variable {H F B G : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def vertical (f : F → G) : List F → F → G
  | [], v => f v
  | w :: ws, v => deriv (fun t : ℝ => vertical f ws (v + t • w)) 0

def baseD (f : H → G) : List H → H → G
  | [], x => f x
  | u :: us, x => deriv (fun t : ℝ => baseD f us (x + t • u)) 0

def weight (m : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  (1 + v ^ 2) ^ ((-m + (k : ℝ)) / 2)

variable (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  (c : H → B)

abbrev Lift := ∀ x y : H, E (c x) → E (c y)
abbrev Radius := ∀ x : H, E (c x) → ℝ
abbrev Frame (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ∀ x : H, F ≃L[ℝ] E (c x)

variable {E c}

/-- Differentiate by moving the argument and all vertical directions
in parallel at each base differentiation. -/
def mixed (T : Lift E c) (a : ∀ b, E b → G) :
    List H → (x : H) → List (E (c x)) → E (c x) → G
  | [], x, ws, v => vertical (a (c x)) ws v
  | u :: us, x, ws, v => deriv (fun t : ℝ =>
      let y := x + t • u
      mixed T a us y (ws.map (T x y)) (T x y v)) 0

variable [TopologicalSpace B] [ChartedSpace H B]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

/-- Smooth family of fibre bases, expressed by the smoothness of
every constant-coordinate section. Values off U are immaterial. -/
def SmoothFrame (U : Set H) (e : Frame E c F) : Prop :=
  ∀ v : F, ContMDiffOn 𝓘(ℝ,H) (𝓘(ℝ,H).prod 𝓘(ℝ,F)) ∞
    (fun x => (⟨c x, e x v⟩ : TotalSpace F E)) U

/- The pointwise Euclidean norm condition makes no smooth choice of
isometries. Locally, horizontal sections are smooth, linear in their
initial values, preserve length and agree upon restarting. -/
variable (F) in
def Connection (U : Set H) (L : Lift E c) (r : Radius E c) : Prop :=
  ∀ x ∈ U, (∃ d : F ≃L[ℝ] E (c x), ∀ w, r x (d w) = ‖w‖) ∧
    ∃ W : Set H, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      (∀ y ∈ W, ∃ l : E (c x) ≃L[ℝ] E (c y), ∀ v, L x y v = l v) ∧
      (∀ v, ContMDiffOn 𝓘(ℝ,H) (𝓘(ℝ,H).prod 𝓘(ℝ,F)) ∞
        (fun y => (⟨c y, L x y v⟩ : TotalSpace F E)) W) ∧
      (∀ y ∈ W, ∀ v, r y (L x y v) = r x v) ∧
      (∀ y ∈ W, ∀ z ∈ W, ∀ v, L y z (L x y v) = L x z v)

def ChartBound (e : Frame E c F) (a : ∀ b, E b → G) (m : ℝ)
    (us : List H) (k : ℕ) (x : H) (C : ℝ) : Prop :=
  ∀ v : F, ∀ ws : List F, ws.length = k → (∀ w ∈ ws, ‖w‖ ≤ 1) →
    weight m k ‖v‖ *
      ‖baseD (fun y => vertical (fun w => a (c y) (e y w)) ws v) us x‖ ≤ C

def FibreBound (L : Lift E c) (r : Radius E c) (a : ∀ b, E b → G) (m : ℝ)
    (us : List H) (k : ℕ) (x : H) (C : ℝ) : Prop :=
  ∀ v : E (c x), ∀ ws : List (E (c x)), ws.length = k → (∀ w ∈ ws, r x w ≤ 1) →
    weight m k (r x v) * ‖mixed L a us x ws v‖ ≤ C

variable (F c) in
def LocalEstimates (D : Set H) (m : ℝ) (a : ∀ b, E b → G) : Prop :=
  ∀ U ⊆ D, IsOpen U → ∀ e : Frame E c F, SmoothFrame U e →
    ∀ us k, ∃ C, ∀ x ∈ U, ChartBound e a m us k x C

variable (F c) in
def Intrinsic (D : Set H) (m : ℝ) (a : ∀ b, E b → G) : Prop :=
  ∀ U ⊆ D, IsOpen U → ∀ L r, Connection (E := E) (c := c) F U L r →
    ∀ us k, ∃ C, ∀ x ∈ U, FibreBound L r a m us k x C

end SymbolTest
open SymbolTest

/-- Open restrictions of a base chart are themselves base charts.
Both tests include the entire chart. No compactness is assumed. -/
theorem main :
    ∀ {H F B G : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B]
      (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
      [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
      [ContMDiffVectorBundle ∞ F E 𝓘(ℝ,H)]
      (a : ∀ b, E b → G),
      ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,F)) 𝓘(ℝ,G) ∞ (fun p : TotalSpace F E => a p.proj p.snd) →
      ∀ (m : ℝ) (c : OpenPartialHomeomorph H B),
      ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ c c.source →
      ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ c.symm c.target →
      (LocalEstimates F c c.source m a ↔ Intrinsic F c c.source m a) := by sorry

end OMA.S_mo_179525
