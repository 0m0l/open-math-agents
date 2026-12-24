import OMAStatements.S_graphene_huckel_peierls_all_minimizers_kekule
import Mathlib

/-!
Every periodic minimiser of the graphene energy is of Kekule type.

1. `Gr.GrWalk`, `Gr.GrLink`: the energy per atom in the statement (an operator on `l^2`) is the limit of energies of finite tori.
2. `Gr.GrRefl`, `Gr.GrTrace`: a reflection inequality for `log det (s + M^2)` that keeps its deficit, and its passage to `|M|`.
3. `Gr.GrBlock`, `Gr.GrRank`: folding a field along a zig-zag line gives block matrices of that form, at a cost of order `1/N`.
   For a minimiser the deficit is zero, so all bonds are at least 1 and the two sides of each line have equal moments.
4. `Gr.Sym`: the moment equations in the three directions leave three-colour patterns and fields constant in each direction.
5. `Gr.GrSwap`, `Gr.GrBloch`, `Gr.GrGain`: exchanging two amplitudes at every other column excludes the second kind, and a
   determinant that is monotone in the product of the amplitudes excludes three different colours.
-/

section

/-! Interfaces for the graphene Hueckel-Peierls proof. The first part is copied from the statement file. -/

namespace Gr

open scoped InnerProductSpace

/-- Atoms of the honeycomb lattice: a cell `x` and a sublattice (`false` = `A`, `true` = `B`). -/
abbrev Atom := (Fin 2 → ℤ) × Bool

/-- The Hilbert space `ℓ²` of the atoms. -/
noncomputable abbrev H := lp (fun _ : Atom => ℂ) 2

/-- The three bond vectors `0, e_1, e_2`. -/
def bondVec (δ : Fin 3) : Fin 2 → ℤ :=
  if δ = 1 then Pi.single 0 1 else if δ = 2 then Pi.single 1 1 else 0

/-- The Kekulé colour offset `κ(0) = 0`, `κ(e_1) = 1`, `κ(e_2) = 2`. -/
def kappa (δ : Fin 3) : ℤ := (δ : ℕ)

/-- The matrix element of the Hückel operator between the atoms `a` and `b`: the amplitude of the
bond joining them, `0` if they are not bonded. -/
noncomputable def hop (t : (Fin 2 → ℤ) → Fin 3 → ℝ) (a b : Atom) : ℂ :=
  ∑ δ : Fin 3,
    ((if a.2 = false ∧ b.2 = true ∧ b.1 = a.1 - bondVec δ then (t a.1 δ : ℂ) else 0) +
      (if a.2 = true ∧ b.2 = false ∧ a.1 = b.1 - bondVec δ then (t b.1 δ : ℂ) else 0))

/-- `t` is `L`-periodic in both lattice directions. -/
def IsPeriodic (L : ℕ) (t : (Fin 2 → ℤ) → Fin 3 → ℝ) : Prop :=
  ∀ x δ (i : Fin 2), t (x + Pi.single i (L : ℤ)) δ = t x δ

/-- `T` is the Hückel operator of `t`: its matrix elements are the bond amplitudes. -/
def IsHuckelOperator (t : (Fin 2 → ℤ) → Fin 3 → ℝ) (T : H →L[ℂ] H) : Prop :=
  ∀ a b : Atom, ⟪lp.single 2 a (1 : ℂ), T (lp.single 2 b (1 : ℂ))⟫_ℂ = hop t a b

/-- The cell `(i, j)` of the `L × L` block. -/
def blockCell {L : ℕ} (p : Fin L × Fin L) : Fin 2 → ℤ :=
  ![(p.1 : ℤ), (p.2 : ℤ)]

/-- `e` is the energy per atom `E_μ(t)` of the `L`-periodic field `t`:
`-Tr_at |T(t)| + μ / (4 L²) ∑_{bonds in an L × L block} (t_b - 1)²`. -/
def IsEnergy (μ : ℝ) (L : ℕ) (t : (Fin 2 → ℤ) → Fin 3 → ℝ) (e : ℝ) : Prop :=
  ∃ T : H →L[ℂ] H, IsHuckelOperator t T ∧
    e = -(1 / (2 * (L : ℝ) ^ 2)) *
          ∑ p : Fin L × Fin L, ∑ s : Bool,
            (⟪lp.single 2 (blockCell p, s) (1 : ℂ),
              cfc (fun z : ℂ => (‖z‖ : ℂ)) T (lp.single 2 (blockCell p, s) (1 : ℂ))⟫_ℂ).re +
        μ / (4 * (L : ℝ) ^ 2) * ∑ p : Fin L × Fin L, ∑ δ : Fin 3, (t (blockCell p) δ - 1) ^ 2

/-- `t` is of Kekulé type: equal to `v` on the bonds of one colour and to `u` on all others. -/
def IsKekule (t : (Fin 2 → ℤ) → Fin 3 → ℝ) : Prop :=
  ∃ (u v : ℝ) (c : ZMod 3), ∀ x δ,
    t x δ = if ((x 0 - x 1 + kappa δ : ℤ) : ZMod 3) = c then v else u

/-! ## Finite tori. Cell (m,h) of ZMod P x ZMod Q stands for x = (m-h, h); m = x_1+x_2 is the column, h = x_2 the height. -/
/-- Hopping fields. -/
abbrev Fld := (Fin 2 → ℤ) → Fin 3 → ℝ
/-- Atoms of the P x Q torus. -/
abbrev TA (P Q : ℕ) := (ZMod P × ZMod Q) × Bool
instance instNeZeroTwoMul (N : ℕ) [NeZero N] : NeZero (2 * N) := ⟨by have := NeZero.ne N; omega⟩
/-- Representative of a torus cell. -/
def cel {P Q : ℕ} (p : ZMod P × ZMod Q) : Fin 2 → ℤ := ![(p.1.val : ℤ) - p.2.val, (p.2.val : ℤ)]
/-- Cell of the B atom joined to A(p) by the bond (p, d). -/
def nb {P Q : ℕ} (d : Fin 3) (p : ZMod P × ZMod Q) : ZMod P × ZMod Q :=
  if d = 0 then p else if d = 1 then (p.1 - 1, p.2) else (p.1 - 1, p.2 - 1)
/-- The field t is invariant under the lattice of the P x Q torus. -/
def TorPer (P Q : ℕ) (t : Fld) : Prop :=
  ∀ x d, t (x + ![(P : ℤ), 0]) d = t x d ∧ t (x + ![-(Q : ℤ), (Q : ℤ)]) d = t x d
/-- Real symmetric Hueckel matrix on the torus (parallel bonds add up). -/
def Tor (P Q : ℕ) (t : Fld) : Matrix (TA P Q) (TA P Q) ℝ := Matrix.of fun a b =>
  ∑ d : Fin 3, ((if a.2 = false ∧ b.2 = true ∧ b.1 = nb d a.1 then t (cel a.1) d else 0) +
    (if a.2 = true ∧ b.2 = false ∧ a.1 = nb d b.1 then t (cel b.1) d else 0))
/-- Trace of f(M), as a sum over the roots of the characteristic polynomial. -/
noncomputable def trF {ι : Type} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  (M.charpoly.roots.map f).sum
/-- log det (s + M^2). -/
noncomputable def ld {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  Real.log (s • (1 : Matrix ι ι ℝ) + M * M).det
/-- Softened absolute value. -/
noncomputable def qe (ε x : ℝ) : ℝ := √(x ^ 2 + ε ^ 2)
noncomputable def elas (P : ℕ) [NeZero P] (t : Fld) : ℝ :=
  ∑ p : ZMod P × ZMod P, ∑ d : Fin 3, (t (cel p) d - 1) ^ 2
/-- Energy per atom on the P x P torus. -/
noncomputable def torE (μ : ℝ) (P : ℕ) [NeZero P] (t : Fld) : ℝ :=
  -(1 / (2 * (P : ℝ) ^ 2)) * trF (fun x => |x|) (Tor P P t) + μ / (4 * (P : ℝ) ^ 2) * elas P t

/-! ## Fields built from t -/
/-- The mirror x -> (-x_2, -x_1); it sends the column m to -m. -/
def refl (x : Fin 2 → ℤ) : Fin 2 → ℤ := ![-x 1, -x 0]
/-- Mirror the half N..2N of the columns onto the half 0..N; cut bonds (columns 0 and N) become K(t). -/
noncomputable def fold (N : ℕ) (K : ℝ → ℝ) (t : Fld) : Fld := fun x d =>
  if d = 0 then
    if (x 0 + x 1) % (2 * N : ℤ) = 0 ∨ (x 0 + x 1) % (2 * N : ℤ) = N then K (t x 0)
    else if (x 0 + x 1) % (2 * N : ℤ) < N then t (refl x) 0 else t x 0
  else if 1 ≤ (x 0 + x 1) % (2 * N : ℤ) ∧ (x 0 + x 1) % (2 * N : ℤ) ≤ N then
    if d = 1 then t (refl x + ![0, 1]) 2 else t (refl x + ![1, 0]) 1
  else t x d
/-- Change the sign of the bonds cut by the lines at the columns N mod 2N. -/
noncomputable def twist (N : ℕ) (t : Fld) : Fld := fun x d =>
  if d = 0 ∧ (x 0 + x 1) % (2 * N : ℤ) = N then - t x d else t x d
/-- Rotation by 120 degrees. -/
def rot (t : Fld) : Fld := fun x d => t ![-x 0 - x 1, x 0] (d + 1)
def trans (v : Fin 2 → ℤ) (t : Fld) : Fld := fun x d => t (x + v) d
/-- Three-colour pattern. -/
def colF (w : ZMod 3 → ℝ) : Fld := fun x d => w ((x 0 - x 1 + kappa d : ℤ) : ZMod 3)
/-- Constant field with the last two amplitudes swapped at even columns. -/
def swapF (k : Fin 3 → ℝ) : Fld := fun x d =>
  if (x 0 + x 1) % 2 = 0 then (if d = 1 then k 2 else if d = 2 then k 1 else k 0) else k d
/-- Cell number h of the cut line at column 0. -/
def lx (h : ℤ) : Fin 2 → ℤ := ![-h, h]
/-- The boundary equations at the cell x, for the line through the bond (x,0). -/
def LineEq (t : Fld) (x : Fin 2 → ℤ) : Prop :=
  t x 1 ^ 2 + t x 2 ^ 2 = t (x + ![1, 0]) 1 ^ 2 + t (x + ![0, 1]) 2 ^ 2 ∧
  t x 1 * t (x + ![-1, 1]) 2 = t (x + ![0, 1]) 2 * t (x + ![0, 1]) 1 ∧
  t x 1 * t (x + ![-1, 0]) 0 ^ 2 * t (x + ![-1, 1]) 2 = t (x + ![0, 1]) 2 * t (x + ![0, 1]) 0 ^ 2 * t (x + ![0, 1]) 1

/-- Weighted number of walks of length k from a to b on the infinite lattice. -/
noncomputable def wk (t : Fld) : ℕ → Atom → Atom → ℝ
  | 0, a, b => if a = b then 1 else 0
  | k + 1, a, b => ∑ d : Fin 3, if a.2 = false then t a.1 d * wk t k (a.1 - bondVec d, true) b
      else t (a.1 + bondVec d) d * wk t k (a.1 + bondVec d, false) b

/-! ## Interfaces -/
/-- I1. Closed walks shorter than the torus do not see that it is finite. -/
def Walk : Prop := ∀ (P Q : ℕ) [NeZero P] [NeZero Q] (t : Fld), TorPer P Q t → ∀ k : ℕ, k < P → k < Q →
  ∀ (p : ZMod P × ZMod Q) (s : Bool), (Tor P Q t ^ k) (p, s) (p, s) = wk t k (cel p, s) (cel p, s)

/-- I2. The energy per atom exists, is unique, and is the limit of torus energies. -/
def Link : Prop := ∀ (μ : ℝ) (L : ℕ) (t : Fld), 1 ≤ L → IsPeriodic L t →
  ∃ e : ℝ, (∀ e' : ℝ, IsEnergy μ L t e' ↔ e' = e) ∧
    ∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ (P : ℕ) [NeZero P], P₀ ≤ P → L ∣ P → |torE μ P t - e| ≤ η

/-- I3. Soft energies per cell on a torus and on a larger torus covering it are exponentially close. -/
def Loc : Prop := ∀ B ε : ℝ, 0 ≤ B → 0 < ε → ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
  ∀ (P Q P' Q' : ℕ) [NeZero P] [NeZero Q] [NeZero P'] [NeZero Q'] (t : Fld), P ∣ P' → Q ∣ Q' → TorPer P Q t →
    (∀ x d, |t x d| ≤ B) →
    |trF (qe ε) (Tor P Q t) / ((P : ℝ) * Q) - trF (qe ε) (Tor P' Q' t) / ((P' : ℝ) * Q')| ≤ C * ρ ^ min P Q

/-- I4. A perturbation of rank r moves the trace of a bounded monotone function of |M| by at most 2 r c. -/
def RankBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M M' : Matrix ι ι ℝ) (r : ℕ) (ψ : ℝ → ℝ) (c : ℝ),
  M.IsHermitian → M'.IsHermitian → (M - M').rank ≤ r → AntitoneOn ψ (Set.Ici 0) → (∀ x, 0 ≤ x → 0 ≤ ψ x ∧ ψ x ≤ c) →
  |trF (fun x => ψ |x|) M - trF (fun x => ψ |x|) M'| ≤ 2 * r * c

/-- I5. From log-determinants to soft absolute values. -/
def LogToSqrt : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M₀ M₁ M₂ : Matrix ι ι ℝ) (Y d ε : ℝ),
  M₀.IsHermitian → M₁.IsHermitian → M₂.IsHermitian → 0 < ε → ε ≤ Y → 0 ≤ d →
  (∀ s : ℝ, 0 < s → 2 * ld s M₀ ≤ ld s M₁ + ld s M₂) →
  (∀ s : ℝ, Y ^ 2 ≤ s → s ≤ 5 * Y ^ 2 → 2 * ld s M₀ + d ≤ ld s M₁ + ld s M₂) →
  2 * trF (qe ε) M₀ + Y * d / 4 ≤ trF (qe ε) M₁ + trF (qe ε) M₂

/-- I6. Reflection inequality for block matrices, and its deficit. -/
def RefPos : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) (G c k : ι → ℝ) (s : ℝ),
  A.IsHermitian → B.IsHermitian → (∀ i, G i = 1 ∨ G i = -1) → (∀ i j, G i * A i j = -(A i j * G j)) →
  (∀ i j, G i * B i j = -(B i j * G j)) → 0 < s →
  ((∀ i, |c i| ≤ k i) →
    2 * ld s (Matrix.fromBlocks A (Matrix.diagonal fun i => c i * G i) (Matrix.diagonal fun i => c i * G i) B) ≤
      ld s (Matrix.fromBlocks A (Matrix.diagonal fun i => k i * G i) (Matrix.diagonal fun i => k i * G i) A) +
      ld s (Matrix.fromBlocks B (Matrix.diagonal fun i => -(k i * G i)) (Matrix.diagonal fun i => -(k i * G i)) B)) ∧
  ((∀ i, 0 ≤ c i) → (∀ i, c i ^ 2 ≤ s) →
    2 * ld s (Matrix.fromBlocks A (Matrix.diagonal fun i => c i * G i) (Matrix.diagonal fun i => c i * G i) B) +
        1 / 2 * ∑ i, ∑ j, c i * c j * (s * ((s • (1 : Matrix ι ι ℝ) + A * A)⁻¹ i j - (s • (1 : Matrix ι ι ℝ) + B * B)⁻¹ i j) ^ 2) ≤
      ld s (Matrix.fromBlocks A (Matrix.diagonal fun i => c i * G i) (Matrix.diagonal fun i => c i * G i) A) +
      ld s (Matrix.fromBlocks B (Matrix.diagonal fun i => -(c i * G i)) (Matrix.diagonal fun i => -(c i * G i)) B))

/-- I7. Different second or fourth moments give different resolvents, uniformly in the size. -/
def ResMoment : Prop := ∀ Λ η : ℝ, 0 < Λ → 0 < η → ∃ Y d : ℝ, Λ ≤ Y ∧ 1 ≤ Y ∧ 0 < d ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ), A.IsHermitian → B.IsHermitian →
    (∀ i, ∑ j, |A i j| ≤ Λ) → (∀ i, ∑ j, |B i j| ≤ Λ) → ∀ i j,
    (η ≤ |(A * A) i j - (B * B) i j| ∨
      ((A * A) i j = (B * B) i j ∧ η ≤ |(A * A * (A * A)) i j - (B * B * (B * B)) i j|)) →
    ∀ s : ℝ, Y ^ 2 ≤ s → s ≤ 5 * Y ^ 2 →
      d ≤ s * ((s • (1 : Matrix ι ι ℝ) + A * A)⁻¹ i j - (s • (1 : Matrix ι ι ℝ) + B * B)⁻¹ i j) ^ 2

/-- Atoms of one half of the ring: N zig-zag chains of 2N atoms. -/
abbrev HI (N : ℕ) := (Fin N × ZMod N) × Bool
/-- The torus matrices of t and of its folding as block matrices, with the boundary moments of the two halves. -/
structure FoldData (N : ℕ) [NeZero N] (t : Fld) (K : ℝ → ℝ) (A B : Matrix (HI N) (HI N) ℝ) (G c k : HI N → ℝ)
    (b : ZMod N → HI N) (e₀ e₁ e₂ : HI N ⊕ HI N ≃ TA (2 * N) N) : Prop where
  symA : A.IsHermitian
  symB : B.IsHermitian
  sgn : ∀ i, G i = 1 ∨ G i = -1
  oddA : ∀ i j, G i * A i j = -(A i j * G j)
  oddB : ∀ i j, G i * B i j = -(B i j * G j)
  rowA : ∀ D : ℝ, (∀ x d, |t x d| ≤ D) → ∀ i, ∑ j, |A i j| ≤ 3 * D
  rowB : ∀ D : ℝ, (∀ x d, |t x d| ≤ D) → ∀ i, ∑ j, |B i j| ≤ 3 * D
  cut : ∀ i, (c i = 0 ∧ k i = 0) ∨ ∃ h : ℤ, c i = t (lx h) 0 ∧ k i = K (t (lx h) 0)
  eq₀ : (Tor (2 * N) N (twist N t)).submatrix e₀ e₀ =
    Matrix.fromBlocks A (Matrix.diagonal fun i => c i * G i) (Matrix.diagonal fun i => c i * G i) B
  eq₁ : (Tor (2 * N) N (twist N (fold N K t))).submatrix e₁ e₁ =
    Matrix.fromBlocks A (Matrix.diagonal fun i => k i * G i) (Matrix.diagonal fun i => k i * G i) A
  eq₂ : (Tor (2 * N) N (twist N (fold N K t))).submatrix e₂ e₂ =
    Matrix.fromBlocks B (Matrix.diagonal fun i => -(k i * G i)) (Matrix.diagonal fun i => -(k i * G i)) B
  inj : Function.Injective b
  cb : ∀ h, c (b h) = t (lx h.val) 0
  dA : ∀ h, (A * A) (b h) (b h) = t (lx h.val) 1 ^ 2 + t (lx h.val) 2 ^ 2
  dB : ∀ h, (B * B) (b h) (b h) = t (lx h.val + ![1, 0]) 1 ^ 2 + t (lx h.val + ![0, 1]) 2 ^ 2
  oA : ∀ h, (A * A) (b h) (b (h + 1)) = t (lx h.val) 1 * t (lx h.val + ![-1, 1]) 2
  oB : ∀ h, (B * B) (b h) (b (h + 1)) = t (lx h.val + ![0, 1]) 2 * t (lx h.val + ![0, 1]) 1
  zA : ∀ h j, j ≠ h → j ≠ h + 1 → h ≠ j + 1 → (A * A) (b h) (b j) = 0
  zB : ∀ h j, j ≠ h → j ≠ h + 1 → h ≠ j + 1 → (B * B) (b h) (b j) = 0
  fA : ∀ h, (A * A * (A * A)) (b h) (b (h + 1)) = ∑ j, (A * A) (b h) (b j) * (A * A) (b j) (b (h + 1)) +
    t (lx h.val) 1 * t (lx h.val + ![-1, 0]) 0 ^ 2 * t (lx h.val + ![-1, 1]) 2
  fB : ∀ h, (B * B * (B * B)) (b h) (b (h + 1)) = ∑ j, (B * B) (b h) (b j) * (B * B) (b j) (b (h + 1)) +
    t (lx h.val + ![0, 1]) 2 * t (lx h.val + ![0, 1]) 0 ^ 2 * t (lx h.val + ![0, 1]) 1

/-- I8. The folded ring is a block matrix. -/
def FoldBlock : Prop := ∀ (N L : ℕ) [NeZero N] (t : Fld) (K : ℝ → ℝ), 3 ≤ N → L ∣ N → IsPeriodic L t →
  ∃ A B G c k b e₀ e₁ e₂, FoldData N t K A B G c k b e₀ e₁ e₂

/-- I9. On a large torus the folded field is a relabelling of t up to a perturbation supported on the cut lines. -/
def FoldRank : Prop := ∀ (N L P : ℕ) [NeZero N] [NeZero P] (t : Fld) (K : ℝ → ℝ), 1 ≤ L → L ∣ N → 2 * N ∣ P → IsPeriodic L t →
  (∃ e : TA P P ≃ TA P P, ((Tor P P (fold N K t)).submatrix e e - Tor P P t).rank * N ≤ 2 * P ^ 2) ∧
  elas P (fold N K t) = elas P t + (P : ℝ) ^ 2 / (N * L) *
    ∑ h ∈ Finset.range L, ((K (t (lx h) 0) - 1) ^ 2 - (t (lx h) 0 - 1) ^ 2)

/-- I10. Gauge, rotation and translation. -/
def Sym : Prop :=
  (∀ (N P : ℕ) [NeZero N] [NeZero P] (t : Fld) (f : ℝ → ℝ), 4 * N ∣ P → trF f (Tor P P (twist N t)) = trF f (Tor P P t)) ∧
  (∀ (μ : ℝ) (P : ℕ) [NeZero P] (t : Fld), IsPeriodic P t → torE μ P (rot t) = torE μ P t) ∧
  (∀ (μ : ℝ) (P : ℕ) [NeZero P] (t : Fld) (v : Fin 2 → ℤ), IsPeriodic P t → torE μ P (trans v t) = torE μ P t)

/-- I11. Swapping two amplitudes at every other column does not change the electronic energy per cell. -/
def Swap : Prop := ∀ k : Fin 3 → ℝ, (∀ d, 0 < k d) → k 1 ≠ k 2 → ∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ (P : ℕ) [NeZero P],
  P₀ ≤ P → 2 ∣ P → |trF (fun x => |x|) (Tor P P (swapF k)) - trF (fun x => |x|) (Tor P P fun _ d => k d)| ≤ η * (P : ℝ) ^ 2

/-- det (s + K K^*) for the three-colour pattern p, q, r at a momentum with 3 - sum exp(i phi_j) = zr - i zi. -/
def cub (s p q r zr zi : ℝ) : ℝ :=
  s ^ 3 + 3 * (p ^ 2 + q ^ 2 + r ^ 2) * s ^ 2 +
    (3 * (p ^ 2 + q ^ 2 + r ^ 2) ^ 2 - 3 * (p * q + q * r + r * p) ^ 2 + 2 * (p + q + r) * (p * q * r) * zr) * s +
    ((p + q + r) * (p ^ 2 + q ^ 2 + r ^ 2 - (p * q + q * r + r * p)) + p * q * r * zr) ^ 2 + (p * q * r * zi) ^ 2
/-- The three phases of the momentum k. -/
noncomputable def ph (P : ℕ) (k : ZMod P × ZMod P) (j : Fin 3) : ℝ :=
  2 * Real.pi / P * (![2 * (k.1.val : ℝ) + k.2.val, -(k.1.val : ℝ) + k.2.val, -(k.1.val : ℝ) - 2 * k.2.val] j)
/-- I12. Bloch diagonalisation of the three-colour patterns (each momentum is counted three times). -/
def BlochCol : Prop := ∀ (P : ℕ) [NeZero P] (w : ZMod 3 → ℝ) (s : ℝ), 3 ∣ P → 0 < s →
  3 * ld s (Tor P P (colF w)) = 2 * ∑ k : ZMod P × ZMod P,
    Real.log (cub s (w 0) (w 1) (w 2) (3 - ∑ j, Real.cos (ph P k j)) (∑ j, Real.sin (ph P k j)))

/-- I13. Three different colour amplitudes are never optimal. -/
def ColGain : Prop := ∀ w : ZMod 3 → ℝ, (∀ j, 0 < w j) → w 0 ≠ w 1 → w 1 ≠ w 2 → w 0 ≠ w 2 →
  ∃ (w' : ZMod 3 → ℝ) (η : ℝ), 0 < η ∧ ∑ j, (w' j - 1) ^ 2 = ∑ j, (w j - 1) ^ 2 ∧
    ∀ (P : ℕ) [NeZero P], 3 ∣ P →
      trF (fun x => |x|) (Tor P P (colF w)) + η * (P : ℝ) ^ 2 ≤ trF (fun x => |x|) (Tor P P (colF w'))

/-- I14. Positive periodic solutions of the boundary equations in the three directions. -/
def Alg : Prop := ∀ (L : ℕ) (t : Fld), 1 ≤ L → IsPeriodic L t → (∀ x d, 0 < t x d) →
  (∀ x, LineEq t x) → (∀ x, LineEq (rot t) x) → (∀ x, LineEq (rot (rot t)) x) →
  (∃ w : ZMod 3 → ℝ, t = colF w) ∨ ∃ k : Fin 3 → ℝ, t = fun _ d => k d

end Gr

end

section

/-! Small shared lemmas, all proved. -/

namespace Gr
open Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Tor_herm (P Q : ℕ) (t : Fld) : (Tor P Q t).IsHermitian := by
  ext a b
  simp only [Tor, conjTranspose_apply, of_apply, star_trivial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [add_comm]
  congr 1 <;> · congr 1; rw [and_left_comm]

theorem trF_eq (f : ℝ → ℝ) {M : Matrix ι ι ℝ} (h : M.IsHermitian) : trF f M = ∑ i, f (h.eigenvalues i) := by
  unfold trF
  rw [h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

theorem trF_submatrix (f : ℝ → ℝ) (M : Matrix ι ι ℝ) (e : κ ≃ ι) : trF f (M.submatrix e e) = trF f M := by
  unfold trF
  rw [← charpoly_reindex e.symm M]
  rfl

theorem trF_add (f g : ℝ → ℝ) (M : Matrix ι ι ℝ) : trF (fun x => f x + g x) M = trF f M + trF g M := by
  unfold trF; exact Multiset.sum_map_add

theorem ld_submatrix (s : ℝ) (M : Matrix ι ι ℝ) (e : κ ≃ ι) : ld s (M.submatrix e e) = ld s M := by
  unfold ld
  have : s • (1 : Matrix κ κ ℝ) + M.submatrix e e * M.submatrix e e = (s • (1 : Matrix ι ι ℝ) + M * M).submatrix e e := by
    rw [submatrix_mul_equiv]
    ext i j
    simp [one_apply]
  rw [this, det_submatrix_equiv_self]

theorem ld_eq (s : ℝ) (hs : 0 < s) {M : Matrix ι ι ℝ} (h : M.IsHermitian) :
    ld s M = ∑ i, Real.log (s + h.eigenvalues i ^ 2) := by
  unfold ld
  have hU : (h.eigenvectorUnitary : Matrix ι ι ℝ) * (star h.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
    Unitary.coe_mul_star_self _
  have hU' : (star h.eigenvectorUnitary : Matrix ι ι ℝ) * (h.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
    Unitary.coe_star_mul_self _
  have e : s • (1 : Matrix ι ι ℝ) + M * M = (h.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i => s + h.eigenvalues i ^ 2) * (star h.eigenvectorUnitary : Matrix ι ι ℝ) := by
    have h1 := h.spectral_theorem
    have h2 : M = (h.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal h.eigenvalues * (star h.eigenvectorUnitary : Matrix ι ι ℝ) := by
      conv_lhs => rw [h1]
      rfl
    have h3 : diagonal (fun i => s + h.eigenvalues i ^ 2) = s • (1 : Matrix ι ι ℝ) + diagonal h.eigenvalues * diagonal h.eigenvalues := by
      rw [diagonal_mul_diagonal, smul_one_eq_diagonal, diagonal_add]
      congr 1; funext i; ring
    rw [h3, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU]
    congr 1
    conv_lhs => rw [h2]
    calc _ = (h.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal h.eigenvalues * ((star h.eigenvectorUnitary : Matrix ι ι ℝ) *
        (h.eigenvectorUnitary : Matrix ι ι ℝ)) * diagonal h.eigenvalues * (star h.eigenvectorUnitary : Matrix ι ι ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU', mul_one]; simp only [Matrix.mul_assoc]
  rw [e, det_mul, det_mul, mul_right_comm, ← det_mul, hU, det_one, one_mul, det_diagonal, Real.log_prod]
  intro i _
  positivity

/-- Eigenvalues are bounded by the largest absolute row sum. -/
theorem eig_le {M : Matrix ι ι ℝ} (h : M.IsHermitian) {D : ℝ} (hD : ∀ i, ∑ j, |M i j| ≤ D) (i : ι) :
    |h.eigenvalues i| ≤ D := by
  have h1 := h.mulVec_eigenvectorBasis i
  set v : ι → ℝ := ⇑(h.eigenvectorBasis i) with hv
  have hne : v ≠ 0 := by
    intro h0
    have h2 := (h.eigenvectorBasis).toBasis.ne_zero i
    apply h2
    ext j
    simpa using congrFun h0 j
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) Finset.univ_nonempty
  have hpos : 0 < |v k| := by
    rcases (abs_nonneg (v k)).lt_or_eq with h3 | h3
    · exact h3
    · exact absurd (funext fun j => abs_eq_zero.1 (le_antisymm (h3 ▸ hk j (Finset.mem_univ j)) (abs_nonneg _))) hne
  have h4 : ∑ j, M k j * v j = h.eigenvalues i * v k := by
    have := congrFun h1 k
    simpa [mulVec, dotProduct] using this
  have h5 : |h.eigenvalues i| * |v k| ≤ D * |v k| := by
    rw [← abs_mul, ← h4]
    calc |∑ j, M k j * v j| ≤ ∑ j, |M k j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |M k j| * |v k| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j, |M k j|) * |v k| := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hD k) (abs_nonneg _)
  exact le_of_mul_le_mul_right h5 hpos

theorem nb_inj {P Q : ℕ} (d : Fin 3) {p q : ZMod P × ZMod Q} (h : nb d p = nb d q) : p = q := by
  unfold nb at h
  split_ifs at h <;> simp_all [Prod.ext_iff]

theorem sum_abs_le {β : Type} [Fintype β] (f : Fin 3 → β → ℝ) (D : ℝ) (key : ∀ d, ∑ b, |f d b| ≤ D) :
    ∑ b, |∑ d, f d b| ≤ 3 * D := by
  calc ∑ b, |∑ d, f d b| ≤ ∑ b, ∑ d, |f d b| := Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d, ∑ b, |f d b| := Finset.sum_comm
    _ ≤ ∑ _d : Fin 3, D := Finset.sum_le_sum fun d _ => key d
    _ = 3 * D := by simp

/-- Row sums of the torus matrix. -/
theorem Tor_row (P Q : ℕ) [NeZero P] [NeZero Q] (t : Fld) {D : ℝ} (h0 : 0 ≤ D) (hD : ∀ x d, |t x d| ≤ D) (a : TA P Q) :
    ∑ b, |Tor P Q t a b| ≤ 3 * D := by
  refine sum_abs_le (fun d (b : TA P Q) => ((if a.2 = false ∧ b.2 = true ∧ b.1 = nb d a.1 then t (cel a.1) d else 0) +
    (if a.2 = true ∧ b.2 = false ∧ a.1 = nb d b.1 then t (cel b.1) d else 0))) D fun d => ?_
  obtain ⟨p, s⟩ := a
  cases s
  · rw [Finset.sum_eq_single (nb d p, true)]
    · simpa using hD _ _
    · rintro ⟨q, s'⟩ - hb
      have : ¬ (s' = true ∧ q = nb d p) := fun h => hb (by rw [h.1, h.2])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hq : ∃ q, p = nb d q
    · obtain ⟨q, rfl⟩ := hq
      rw [Finset.sum_eq_single (q, false)]
      · simpa using hD _ _
      · rintro ⟨q', s'⟩ - hb
        have : ¬ (s' = false ∧ nb d q = nb d q') := fun h => hb (by rw [h.1, nb_inj d h.2])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact h0
      · rintro ⟨q', s'⟩ -
        have : ¬ (s' = false ∧ p = nb d q') := fun h => hq ⟨q', h.2⟩
        simp [this]

end Gr

end

section

namespace Gr.GrTrace

open Gr Matrix Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## RankBound -/

theorem spec {M : Matrix ι ι ℝ} (h : M.IsHermitian) : ∃ U : Matrix ι ι ℝ,
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ Uᵀ * M = diagonal h.eigenvalues * Uᵀ := by
  have hs : star (h.eigenvectorUnitary : Matrix ι ι ℝ) = (h.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨(h.eigenvectorUnitary : Matrix ι ι ℝ), ?_, ?_, ?_⟩
  · rw [← hs]; exact Unitary.coe_mul_star_self _
  · rw [← hs]; exact Unitary.coe_star_mul_self _
  · have h1 : (h.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (h.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
      rw [← hs]; exact Unitary.coe_star_mul_self _
    have h2 : M = (h.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal h.eigenvalues *
        (h.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
      rw [← hs]
      conv_lhs => rw [h.spectral_theorem]
      rfl
    conv_lhs => arg 2; rw [h2]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem dot_orth {U : Matrix ι ι ℝ} (h : U * Uᵀ = 1) (x : ι → ℝ) :
    (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ x := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h, one_mulVec]

theorem norm_M {M U : Matrix ι ι ℝ} {l : ι → ℝ} (h : U * Uᵀ = 1) (hM : Uᵀ * M = diagonal l * Uᵀ) (x : ι → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = ∑ i, l i ^ 2 * (Uᵀ *ᵥ x) i ^ 2 := by
  rw [← dot_orth h (M *ᵥ x), mulVec_mulVec, hM, ← mulVec_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]; ring

theorem count {M M' : Matrix ι ι ℝ} (h : M.IsHermitian) (h' : M'.IsHermitian) (P : ℝ → Prop) [DecidablePred P]
    (hP : ∀ a b : ℝ, 0 ≤ a → a ≤ b → P b → P a) :
    (Finset.univ.filter fun i => P |h.eigenvalues i|).card ≤
      (Finset.univ.filter fun i => P |h'.eigenvalues i|).card + (M - M').rank := by
  set I := Finset.univ.filter fun i => P |h.eigenvalues i| with hI
  set J := Finset.univ.filter fun i => P |h'.eigenvalues i| with hJ
  rcases I.eq_empty_or_nonempty with h0 | hne
  · simp [h0]
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image I (fun i => |h.eigenvalues i|) hne
  set t := |h.eigenvalues i₀| with ht
  have hPt : P t := (Finset.mem_filter.1 hi₀).2
  obtain ⟨U, hU, -, hUM⟩ := spec h
  obtain ⟨V, hV, -, hVM⟩ := spec h'
  let f1 : (ι → ℝ) →ₗ[ℝ] ({i // i ∉ I} → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : {i // i ∉ I} → ι)).comp (Uᵀ).mulVecLin
  let f2 : (ι → ℝ) →ₗ[ℝ] ({i // i ∈ J} → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : {i // i ∈ J} → ι)).comp (Vᵀ).mulVecLin
  let f3 := (M - M').mulVecLin.rangeRestrict
  let φ := f1.prod (f2.prod f3)
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have e1 : ∀ i, i ∉ I → (Uᵀ *ᵥ x) i = 0 := fun i hi =>
      congrFun (congrArg Prod.fst hx) ⟨i, hi⟩
    have e2 : ∀ i, i ∈ J → (Vᵀ *ᵥ x) i = 0 := fun i hi =>
      congrFun (congrArg (fun z => z.2.1) hx) ⟨i, hi⟩
    have e3 : (M - M') *ᵥ x = 0 :=
      congrArg (fun z => (z.2.2 : ι → ℝ)) hx
    have e4 : M *ᵥ x = M' *ᵥ x := by
      rw [sub_mulVec, sub_eq_zero] at e3; exact e3
    by_contra hx0
    have hz : Vᵀ *ᵥ x ≠ 0 := by
      intro hz
      apply hx0
      apply dotProduct_self_eq_zero.1
      rw [← dot_orth hV x, hz, zero_dotProduct]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
    have a1 : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ t ^ 2 * (x ⬝ᵥ x) := by
      rw [norm_M hU hUM, ← dot_orth hU x, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ I
      · have : h.eigenvalues i ^ 2 ≤ t ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmax i hi) 2
        have := mul_le_mul_of_nonneg_right this (sq_nonneg ((Uᵀ *ᵥ x) i))
        nlinarith
      · simp [e1 i hi]
    have big : ∀ i, i ∉ J → t ^ 2 < h'.eigenvalues i ^ 2 := by
      intro i hi
      have : t < |h'.eigenvalues i| := by
        by_contra hc
        apply hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP _ _ (abs_nonneg _) (not_lt.1 hc) hPt⟩
      rw [← sq_abs (h'.eigenvalues i)]
      exact pow_lt_pow_left₀ this (abs_nonneg _) two_ne_zero
    have a2 : t ^ 2 * (x ⬝ᵥ x) < (M' *ᵥ x) ⬝ᵥ (M' *ᵥ x) := by
      rw [norm_M hV hVM, ← dot_orth hV x, dotProduct, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
      · by_cases hi : i ∈ J
        · simp [e2 i hi]
        · have := mul_le_mul_of_nonneg_right (big i hi).le (sq_nonneg ((Vᵀ *ᵥ x) i))
          nlinarith
      · have hjJ : j ∉ J := fun hjJ => hj (e2 j hjJ)
        have hpos : 0 < (Vᵀ *ᵥ x) j ^ 2 := by
          have : (Vᵀ *ᵥ x) j ≠ 0 := hj
          positivity
        have := mul_lt_mul_of_pos_right (big j hjJ) hpos
        nlinarith
    rw [e4] at a1
    exact absurd (lt_of_lt_of_le a2 a1) (lt_irrefl _)
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hd
  have c1 : Fintype.card {i // i ∉ I} = Fintype.card ι - I.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have c2 : Fintype.card {i // i ∈ J} = J.card := Fintype.card_coe J
  have c3 : Module.finrank ℝ (LinearMap.range (M - M').mulVecLin) = (M - M').rank := rfl
  have c4 := Finset.card_le_univ I
  omega

theorem layer (c v : ℝ) (h0 : 0 ≤ v) (hc : v ≤ c) :
    ∫ u in Set.Ioc 0 c, (Set.Iio v).indicator (fun _ => (1 : ℝ)) u = v := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Iio]
  have : Set.Ioc 0 c ∩ Set.Iio v = Set.Ioo 0 v := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, by linarith⟩, b⟩
  rw [this]
  simp [h0]

theorem layer_sum (f g : ι → ℝ) (c k : ℝ) (hc : 0 ≤ c) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ c) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ c)
    (h : ∀ u : ℝ, ((Finset.univ.filter fun i => u < f i).card : ℝ) ≤ (Finset.univ.filter fun i => u < g i).card + k) :
    ∑ i, f i ≤ ∑ i, g i + k * c := by
  have int : ∀ v : ℝ, MeasureTheory.IntegrableOn ((Set.Iio v).indicator (fun _ => (1 : ℝ))) (Set.Ioc 0 c) :=
    fun v => (MeasureTheory.integrableOn_const (by simp)).indicator measurableSet_Iio
  have key : ∀ f : ι → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ c) →
      ∑ i, f i = ∫ u in Set.Ioc 0 c, ∑ i, (Set.Iio (f i)).indicator (fun _ => (1 : ℝ)) u := by
    intro f hf
    rw [MeasureTheory.integral_finsetSum _ fun i _ => int (f i)]
    exact Finset.sum_congr rfl fun i _ => (layer c _ (hf i).1 (hf i).2).symm
  have cnt : ∀ (f : ι → ℝ) (u : ℝ), ∑ i, (Set.Iio (f i)).indicator (fun _ => (1 : ℝ)) u =
      ((Finset.univ.filter fun i => u < f i).card : ℝ) := by
    intro f u
    simp [Set.indicator_apply, Finset.sum_boole]
  have hk : k * c = ∫ _u in Set.Ioc 0 c, k := by
    simp [hc, mul_comm]
  have i1 : MeasureTheory.IntegrableOn (fun u => ∑ i, (Set.Iio (g i)).indicator (fun _ => (1 : ℝ)) u) (Set.Ioc 0 c) :=
    MeasureTheory.integrable_finsetSum _ fun i _ => int (g i)
  have i2 : MeasureTheory.IntegrableOn (fun _ => k) (Set.Ioc 0 c) :=
    MeasureTheory.integrableOn_const (by simp)
  rw [key f hf, key g hg, hk, ← MeasureTheory.integral_add i1 i2]
  refine MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ fun i _ => int (f i)) (i1.add i2) fun u => ?_
  simp only [cnt]
  exact h u

theorem rankBound : RankBound := by
  intro ι _ _ M M' r ψ c hM hM' hr hψ hb
  have hc : 0 ≤ c := (hb 0 le_rfl).1.trans (hb 0 le_rfl).2
  have main : ∀ (M M' : Matrix ι ι ℝ) (hM : M.IsHermitian) (hM' : M'.IsHermitian), (M - M').rank ≤ r →
      ∑ i, ψ |hM.eigenvalues i| ≤ ∑ i, ψ |hM'.eigenvalues i| + r * c := by
    intro M M' hM hM' hr
    refine layer_sum _ _ c r hc (fun i => hb _ (abs_nonneg _)) (fun i => hb _ (abs_nonneg _)) fun u => ?_
    classical
    have key := count hM hM' (fun x => ∀ y, 0 ≤ y → y ≤ x → u < ψ y)
      (fun a b _ hab hPb y hy hya => hPb y hy (hya.trans hab))
    have conv : ∀ z : ℝ, 0 ≤ z → ((∀ y, 0 ≤ y → y ≤ z → u < ψ y) ↔ u < ψ z) := by
      intro z hz
      constructor
      · intro H; exact H z hz le_rfl
      · intro H y hy hyz
        exact lt_of_lt_of_le H (hψ (Set.mem_Ici.2 hy) (Set.mem_Ici.2 hz) hyz)
    have e : ∀ (N : Matrix ι ι ℝ) (hN : N.IsHermitian),
        (Finset.univ.filter fun i => ∀ y, 0 ≤ y → y ≤ |hN.eigenvalues i| → u < ψ y) =
          Finset.univ.filter fun i => u < ψ |hN.eigenvalues i| :=
      fun N hN => Finset.filter_congr fun i _ => conv _ (abs_nonneg _)
    rw [e M hM, e M' hM'] at key
    exact_mod_cast key.trans (Nat.add_le_add_left hr _)
  have h1 := main M M' hM hM' hr
  have hr' : (M' - M).rank ≤ r := by
    have : (M' - M).rank = (M - M').rank := by
      unfold Matrix.rank
      have : (M' - M).mulVecLin = -(M - M').mulVecLin := by
        ext x i
        simp [sub_mulVec]
      rw [this, LinearMap.range_neg]
    omega
  have h2 := main M' M hM' hM hr'
  rw [trF_eq _ hM, trF_eq _ hM', abs_le]
  have : (0 : ℝ) ≤ r * c := mul_nonneg (Nat.cast_nonneg _) hc
  constructor <;> linarith

/-! ## LogToSqrt -/

noncomputable def prim (a R : ℝ) : ℝ := R * Real.log (R ^ 2 + a ^ 2) - 2 * R + 2 * a * Real.arctan (R / a)

theorem prim_deriv (a y : ℝ) (ha : 0 < a) : HasDerivAt (prim a) (Real.log (y ^ 2 + a ^ 2)) y := by
  have hp : 0 < y ^ 2 + a ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + a ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).add_const (a ^ 2)
  have h2 := (hasDerivAt_id y).mul (h1.log hp.ne')
  have h3 := ((hasDerivAt_id y).div_const a).arctan.const_mul (2 * a)
  have h4 := (h2.sub ((hasDerivAt_id y).const_mul 2)).add h3
  refine h4.congr_deriv ?_
  simp only [id]
  have : 1 + (y / a) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem integral_log (a R : ℝ) (ha : 0 < a) : ∫ y in (0 : ℝ)..R, Real.log (y ^ 2 + a ^ 2) = prim a R := by
  have hc : Continuous fun y : ℝ => Real.log (y ^ 2 + a ^ 2) :=
    Continuous.log (by fun_prop) fun y => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => prim_deriv a y ha) (hc.intervalIntegrable _ _)]
  simp [prim]

theorem prim_lim (a : ℝ) (ha : 0 < a) :
    Tendsto (fun R => prim a R - (R * Real.log (R ^ 2) - 2 * R)) atTop (𝓝 (Real.pi * a)) := by
  have l1 : Tendsto (fun R => R * Real.log (1 + a ^ 2 / R ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun R => a ^ 2 / R) ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop 0] with R hR
      refine mul_nonneg hR.le (Real.log_nonneg ?_)
      have : 0 ≤ a ^ 2 / R ^ 2 := by positivity
      linarith
    · filter_upwards [eventually_gt_atTop 0] with R hR
      have h := Real.log_le_sub_one_of_pos (x := 1 + a ^ 2 / R ^ 2) (by positivity)
      have := mul_le_mul_of_nonneg_left h hR.le
      refine this.trans_eq ?_
      field_simp
      ring
  have l2 : Tendsto (fun R => Real.arctan (R / a)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const ha)
  have := l1.add (l2.const_mul (2 * a))
  rw [show Real.pi * a = 0 + 2 * a * (Real.pi / 2) by ring]
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have e : R ^ 2 + a ^ 2 = R ^ 2 * (1 + a ^ 2 / R ^ 2) := by field_simp
  have e2 : Real.log (R ^ 2 + a ^ 2) = Real.log (R ^ 2) + Real.log (1 + a ^ 2 / R ^ 2) := by
    rw [e, Real.log_mul (by positivity) (by positivity)]
  unfold prim
  rw [e2]; ring

theorem logToSqrt : LogToSqrt := by
  intro ι _ _ M₀ M₁ M₂ Y d ε h₀ h₁ h₂ hε hεY hd hpos hgap
  have hY : 0 < Y := lt_of_lt_of_le hε hεY
  have qpos : ∀ x, 0 < qe ε x := fun x => Real.sqrt_pos.2 (by positivity)
  have ldq : ∀ (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (y : ℝ),
      ld (y ^ 2 + ε ^ 2) M = ∑ i, Real.log (y ^ 2 + qe ε (hM.eigenvalues i) ^ 2) := by
    intro M hM y
    rw [ld_eq _ (by positivity) hM]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold qe
    rw [Real.sq_sqrt (by positivity)]
    congr 1; ring
  have cont : ∀ a : ℝ, 0 < a → Continuous fun y : ℝ => Real.log (y ^ 2 + a ^ 2) := fun a ha =>
    Continuous.log (by fun_prop) fun y => by positivity
  have cont' : ∀ (M : Matrix ι ι ℝ), M.IsHermitian → Continuous fun y : ℝ => ld (y ^ 2 + ε ^ 2) M := by
    intro M hM
    simp only [ldq M hM]
    exact continuous_finsetSum _ fun i _ => cont _ (qpos _)
  have intl : ∀ (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (R : ℝ),
      ∫ y in (0 : ℝ)..R, ld (y ^ 2 + ε ^ 2) M = ∑ i, prim (qe ε (hM.eigenvalues i)) R := by
    intro M hM R
    simp only [ldq M hM]
    rw [intervalIntegral.integral_finsetSum fun i _ => (cont _ (qpos _)).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun i _ => integral_log _ _ (qpos _)
  set g : ℝ → ℝ := fun y => ld (y ^ 2 + ε ^ 2) M₁ + ld (y ^ 2 + ε ^ 2) M₂ - 2 * ld (y ^ 2 + ε ^ 2) M₀ with hg
  have gc : Continuous g := ((cont' _ h₁).add (cont' _ h₂)).sub (continuous_const.mul (cont' _ h₀))
  have g0 : ∀ y, 0 ≤ g y := fun y => by
    have := hpos (y ^ 2 + ε ^ 2) (by positivity)
    simp only [hg]; linarith
  have gd : ∀ y ∈ Set.Icc Y (2 * Y), d ≤ g y := by
    intro y hy
    have a : Y ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hY.le hy.1 2
    have b : y ^ 2 ≤ (2 * Y) ^ 2 := pow_le_pow_left₀ (hY.le.trans hy.1) hy.2 2
    have e : ε ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hε.le hεY 2
    have := hgap (y ^ 2 + ε ^ 2) (by nlinarith [sq_nonneg ε]) (by nlinarith)
    simp only [hg]; linarith
  have low : ∀ R, 2 * Y ≤ R → Y * d ≤ ∫ y in (0 : ℝ)..R, g y := by
    intro R hR
    have I : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b := fun a b => gc.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (I 0 Y) (I Y R),
      ← intervalIntegral.integral_add_adjacent_intervals (I Y (2 * Y)) (I (2 * Y) R)]
    have p1 : 0 ≤ ∫ y in (0 : ℝ)..Y, g y := intervalIntegral.integral_nonneg hY.le fun y _ => g0 y
    have p3 : 0 ≤ ∫ y in (2 * Y)..R, g y := intervalIntegral.integral_nonneg hR fun y _ => g0 y
    have p2 : ∫ _y in Y..(2 * Y), d ≤ ∫ y in Y..(2 * Y), g y :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (I _ _) gd
    rw [intervalIntegral.integral_const, smul_eq_mul] at p2
    have : (2 * Y - Y) * d = Y * d := by ring
    linarith
  set T : ℝ → ℝ := fun R => R * Real.log (R ^ 2) - 2 * R with hT
  have lim : ∀ (M : Matrix ι ι ℝ) (hM : M.IsHermitian),
      Tendsto (fun R => ∑ i, (prim (qe ε (hM.eigenvalues i)) R - T R)) atTop (𝓝 (Real.pi * trF (qe ε) M)) := by
    intro M hM
    rw [trF_eq _ hM, Finset.mul_sum]
    exact tendsto_finsetSum _ fun i _ => prim_lim _ (qpos _)
  have L := ((lim M₁ h₁).add (lim M₂ h₂)).sub ((lim M₀ h₀).const_mul 2)
  have final : Y * d ≤ Real.pi * trF (qe ε) M₁ + Real.pi * trF (qe ε) M₂ - 2 * (Real.pi * trF (qe ε) M₀) := by
    refine ge_of_tendsto L ?_
    filter_upwards [eventually_ge_atTop (2 * Y)] with R hR
    refine (low R hR).trans_eq ?_
    have I : ∀ (M : Matrix ι ι ℝ), M.IsHermitian →
        IntervalIntegrable (fun y => ld (y ^ 2 + ε ^ 2) M) MeasureTheory.volume 0 R :=
      fun M hM => (cont' M hM).intervalIntegrable _ _
    simp only [hg]
    rw [intervalIntegral.integral_sub ((I _ h₁).add (I _ h₂)) ((I _ h₀).const_mul 2),
      intervalIntegral.integral_add (I _ h₁) (I _ h₂), intervalIntegral.integral_const_mul,
      intl _ h₁, intl _ h₂, intl _ h₀]
    simp only [Finset.sum_sub_distrib]
    ring
  have hYd : 0 ≤ Y * d := mul_nonneg hY.le hd
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  set X := trF (qe ε) M₁ + trF (qe ε) M₂ - 2 * trF (qe ε) M₀ with hX
  have f2 : Y * d ≤ Real.pi * X := by rw [hX]; linarith
  have hX0 : 0 ≤ X := by
    by_contra hc
    have := mul_neg_of_pos_of_neg hpi0 (not_le.1 hc)
    linarith
  have := mul_le_mul_of_nonneg_right hpi.le hX0
  linarith

end Gr.GrTrace

end

section

/-! P1: closed walks on finite tori, and locality of soft energies. -/

namespace Gr.GrWalk
open Gr Matrix Filter

/-- Lattice cell to torus cell. -/
def proj (P Q : ℕ) (x : Fin 2 → ℤ) : ZMod P × ZMod Q := (((x 0 + x 1 : ℤ) : ZMod P), ((x 1 : ℤ) : ZMod Q))

theorem proj_cel {P Q : ℕ} [NeZero P] [NeZero Q] (p : ZMod P × ZMod Q) : proj P Q (cel p) = p := by
  simp [proj, cel]

theorem proj_sub {P Q : ℕ} (x : Fin 2 → ℤ) (d : Fin 3) : (proj P Q (x - bondVec d)) = nb d (proj P Q x) := by
  fin_cases d <;> simp [proj, nb, bondVec, Prod.ext_iff] <;> ring_nf <;> simp

theorem per_eq {P Q : ℕ} [NeZero P] [NeZero Q] {t : Fld} (h : TorPer P Q t) (x : Fin 2 → ℤ) :
    ∃ v : Fin 2 → ℤ, x = cel (proj P Q x) + v ∧ ∀ y d, t (y + v) d = t y d := by
  set α : ℤ := (x 0 + x 1) / (P : ℤ) with hα
  set β : ℤ := x 1 / (Q : ℤ) with hβ
  refine ⟨α • ![(P : ℤ), 0] + β • ![-(Q : ℤ), (Q : ℤ)], ?_, ?_⟩
  · have h1 : (((x 0 + x 1 : ℤ) : ZMod P).val : ℤ) = (x 0 + x 1) % (P : ℤ) := ZMod.val_intCast _
    have h2 : (((x 1 : ℤ) : ZMod Q).val : ℤ) = x 1 % (Q : ℤ) := ZMod.val_intCast _
    have h3 := Int.emod_add_mul_ediv (x 0 + x 1) P
    have h4 := Int.emod_add_mul_ediv (x 1) Q
    rw [← hα] at h3
    rw [← hβ] at h4
    funext i
    fin_cases i
    · simp only [cel, proj, h1, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero]
      linear_combination h4 - h3
    · simp only [cel, proj, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination -h4
  · intro y d
    have p1 : Function.Periodic (fun z => t z d) ![(P : ℤ), 0] := fun z => (h z d).1
    have p2 : Function.Periodic (fun z => t z d) ![-(Q : ℤ), (Q : ℤ)] := fun z => (h z d).2
    exact (p1.zsmul α).add_period (p2.zsmul β) y

theorem t_cel {P Q : ℕ} [NeZero P] [NeZero Q] {t : Fld} (h : TorPer P Q t) (x : Fin 2 → ℤ) (d : Fin 3) :
    t (cel (proj P Q x)) d = t x d := by
  obtain ⟨v, hv, hp⟩ := per_eq h x
  conv_rhs => rw [hv]
  rw [hp]

/-- The hopping operator on functions on the infinite lattice. -/
def S (t : Fld) (g : Atom → ℝ) : Atom → ℝ := fun a =>
  ∑ d : Fin 3, if a.2 = false then t a.1 d * g (a.1 - bondVec d, true)
    else t (a.1 + bondVec d) d * g (a.1 + bondVec d, false)

theorem wk_S (t : Fld) (b : Atom) (k : ℕ) : (fun a => wk t k a b) = (S t)^[k] (fun a => if a = b then 1 else 0) := by
  induction k with
  | zero => funext a; simp [wk]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext a
    simp only [wk, S]

def lift (P Q : ℕ) (a : Atom) : TA P Q := (proj P Q a.1, a.2)

theorem Tor_S {P Q : ℕ} [NeZero P] [NeZero Q] {t : Fld} (h : TorPer P Q t) (f : TA P Q → ℝ) :
    (Tor P Q t *ᵥ f) ∘ lift P Q = S t (f ∘ lift P Q) := by
  funext a
  obtain ⟨x, s⟩ := a
  simp only [Function.comp_apply, mulVec, dotProduct, Tor, of_apply, S, lift]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  cases s
  · rw [Finset.sum_eq_single (nb d (proj P Q x), true)]
    · simp [t_cel h, proj_sub]
    · rintro ⟨q, s'⟩ - hb
      have : ¬ (s' = true ∧ q = nb d (proj P Q x)) := fun hh => hb (by rw [hh.1, hh.2])
      simp [this]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · have e : nb d (proj P Q (x + bondVec d)) = proj P Q x := by rw [← proj_sub, add_sub_cancel_right]
    rw [Finset.sum_eq_single (proj P Q (x + bondVec d), false)]
    · simp [e, t_cel h]
    · rintro ⟨q, s'⟩ - hb
      have : ¬ (s' = false ∧ proj P Q x = nb d q) := fun hh =>
        hb (by rw [hh.1, nb_inj d (hh.2.symm.trans e.symm)])
      simp [this]
    · intro hh; exact absurd (Finset.mem_univ _) hh

theorem Tor_pow_S {P Q : ℕ} [NeZero P] [NeZero Q] {t : Fld} (h : TorPer P Q t) (k : ℕ) (f : TA P Q → ℝ) :
    (Tor P Q t ^ k *ᵥ f) ∘ lift P Q = (S t)^[k] (f ∘ lift P Q) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, Tor_S h, ih, Function.iterate_succ_apply']

theorem S_local (t : Fld) (k : ℕ) : ∀ (g g' : Atom → ℝ) (a : Atom),
    (∀ b : Atom, |(b.1 0 + b.1 1) - (a.1 0 + a.1 1)| ≤ (k : ℤ) → |b.1 1 - a.1 1| ≤ (k : ℤ) → g b = g' b) →
    (S t)^[k] g a = (S t)^[k] g' a := by
  induction k with
  | zero =>
    intro g g' a h
    exact h a (by simp) (by simp)
  | succ k ih =>
    intro g g' a h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have bv : ∀ d : Fin 3, |bondVec d 0 + bondVec d 1| ≤ 1 ∧ |bondVec d 1| ≤ 1 := by
      intro d; fin_cases d <;> simp [bondVec]
    have step : ∀ (y : Fin 2 → ℤ) (s : Bool), |(y 0 + y 1) - (a.1 0 + a.1 1)| ≤ 1 → |y 1 - a.1 1| ≤ 1 →
        (S t)^[k] g (y, s) = (S t)^[k] g' (y, s) := by
      intro y s h1 h2
      refine ih g g' (y, s) fun b hb1 hb2 => h b ?_ ?_
      · have := abs_sub_le (b.1 0 + b.1 1) (y 0 + y 1) (a.1 0 + a.1 1)
        push_cast
        exact this.trans (add_le_add hb1 h1)
      · have := abs_sub_le (b.1 1) (y 1) (a.1 1)
        push_cast
        exact this.trans (add_le_add hb2 h2)
    have aux : ∀ G G' : Atom → ℝ, (∀ d, G (a.1 - bondVec d, true) = G' (a.1 - bondVec d, true) ∧
        G (a.1 + bondVec d, false) = G' (a.1 + bondVec d, false)) → S t G a = S t G' a := by
      intro G G' hG
      exact Finset.sum_congr rfl fun d _ => by rw [(hG d).1, (hG d).2]
    refine aux _ _ fun d => ?_
    obtain ⟨b1, b2⟩ := bv d
    have e1 : (a.1 - bondVec d) 0 + (a.1 - bondVec d) 1 - (a.1 0 + a.1 1) = -(bondVec d 0 + bondVec d 1) := by
      simp only [Pi.sub_apply]; ring
    have e2 : (a.1 - bondVec d) 1 - a.1 1 = -(bondVec d 1) := by simp only [Pi.sub_apply]; ring
    have e3 : (a.1 + bondVec d) 0 + (a.1 + bondVec d) 1 - (a.1 0 + a.1 1) = bondVec d 0 + bondVec d 1 := by
      simp only [Pi.add_apply]; ring
    have e4 : (a.1 + bondVec d) 1 - a.1 1 = bondVec d 1 := by simp only [Pi.add_apply]; ring
    exact ⟨step (a.1 - bondVec d) true (by rw [e1, abs_neg]; exact b1) (by rw [e2, abs_neg]; exact b2),
      step (a.1 + bondVec d) false (by rw [e3]; exact b1) (by rw [e4]; exact b2)⟩

theorem walk : Walk := by
  intro P Q _ _ t h k hP hQ p s
  set a : Atom := (cel p, s) with ha
  have la : lift P Q a = (p, s) := by simp [lift, ha, proj_cel]
  have h1 := congrFun (Tor_pow_S h k (Pi.single (p, s) 1)) a
  rw [Function.comp_apply, la, mulVec_single_one] at h1
  rw [show (Tor P Q t ^ k) (p, s) (p, s) = (S t)^[k] (Pi.single (p, s) 1 ∘ lift P Q) a from h1,
    show wk t k a a = (S t)^[k] (fun b => if b = a then 1 else 0) a from congrFun (wk_S t a k) a]
  refine S_local t k _ _ a fun b hb1 hb2 => ?_
  rw [Function.comp_apply, Pi.single_apply]
  refine if_congr ⟨fun e => ?_, fun e => by rw [e, la]⟩ rfl rfl
  rw [← la] at e
  simp only [lift, proj, Prod.ext_iff] at e
  obtain ⟨⟨e1, e2⟩, e3⟩ := e
  have key : ∀ (n : ℕ) (u v : ℤ), ((u : ZMod n) = (v : ZMod n)) → |u - v| ≤ (k : ℤ) → k < n → u = v := by
    intro n u v huv hle hk
    have hd : (n : ℤ) ∣ u - v := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [huv, sub_self]
    have := Int.eq_zero_of_abs_lt_dvd hd (by omega)
    omega
  have f1 := key P _ _ e1 hb1 hP
  have f2 := key Q _ _ e2 hb2 hQ
  refine Prod.ext (funext fun i => ?_) e3
  fin_cases i
  · show b.1 0 = a.1 0
    omega
  · exact f2

/-! ### Locality -/

theorem wk_shift {t : Fld} {v : Fin 2 → ℤ} (hv : ∀ y d, t (y + v) d = t y d) (k : ℕ) : ∀ (x y : Fin 2 → ℤ) (s r : Bool),
    wk t k (x + v, s) (y + v, r) = wk t k (x, s) (y, r) := by
  induction k with
  | zero => intro x y s r; simp [wk, Prod.ext_iff]
  | succ k ih =>
    intro x y s r
    simp only [wk]
    refine Finset.sum_congr rfl fun d _ => ?_
    have e1 : x + v - bondVec d = x - bondVec d + v := by abel
    have e2 : x + v + bondVec d = x + bondVec d + v := by abel
    rw [e1, e2, hv, hv, ih, ih]

theorem wk_cel {P Q : ℕ} [NeZero P] [NeZero Q] {t : Fld} (h : TorPer P Q t) (k : ℕ) (x : Fin 2 → ℤ) (s : Bool) :
    wk t k (x, s) (x, s) = wk t k (cel (proj P Q x), s) (cel (proj P Q x), s) := by
  obtain ⟨v, hv, hp⟩ := per_eq h x
  conv_lhs => rw [hv]
  exact wk_shift hp k _ _ _ _

theorem torPer_mul {P Q P' Q' : ℕ} {t : Fld} (hP : P ∣ P') (hQ : Q ∣ Q') (h : TorPer P Q t) : TorPer P' Q' t := by
  obtain ⟨m, rfl⟩ := hP
  obtain ⟨n, rfl⟩ := hQ
  intro x d
  have p1 : Function.Periodic (fun z => t z d) ![(P : ℤ), 0] := fun z => (h z d).1
  have p2 : Function.Periodic (fun z => t z d) ![-(Q : ℤ), (Q : ℤ)] := fun z => (h z d).2
  have e1 : ![((P * m : ℕ) : ℤ), 0] = m • ![(P : ℤ), 0] := by
    funext i; fin_cases i <;> simp [mul_comm]
  have e2 : ![-((Q * n : ℕ) : ℤ), ((Q * n : ℕ) : ℤ)] = n • ![-(Q : ℤ), (Q : ℤ)] := by
    funext i; fin_cases i <;> simp [mul_comm]
  rw [e1, e2]
  exact ⟨p1.nsmul m x, p2.nsmul n x⟩

theorem trace_pow_eig {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (h : M.IsHermitian) (k : ℕ) :
    ∑ i, h.eigenvalues i ^ k = ∑ a, (M ^ k) a a := by
  have hU' : (star h.eigenvectorUnitary : Matrix ι ι ℝ) * (h.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
    Unitary.coe_star_mul_self _
  have hU : (h.eigenvectorUnitary : Matrix ι ι ℝ) * (star h.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
    Unitary.coe_mul_star_self _
  have h2 : M = (h.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal h.eigenvalues * (star h.eigenvectorUnitary : Matrix ι ι ℝ) := by
    conv_lhs => rw [h.spectral_theorem]
    rfl
  have h3 : ∀ n : ℕ, M ^ n = (h.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal h.eigenvalues ^ n *
      (star h.eigenvectorUnitary : Matrix ι ι ℝ) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one, hU]
    | succ n ih =>
      rw [pow_succ, ih]
      conv_lhs => arg 2; rw [h2]
      rw [pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star h.eigenvectorUnitary : Matrix ι ι ℝ), hU', Matrix.one_mul]
  change _ = trace (M ^ k)
  rw [h3, trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul, diagonal_pow, trace_diagonal]
  rfl

theorem sum_red {G K : Type} [AddGroup G] [AddGroup K] [Fintype G] [Fintype K] [DecidableEq K]
    (φ : G →+ K) (hφ : Function.Surjective φ) (f : K → ℝ) :
    (∑ g, f (φ g)) * (Fintype.card K : ℝ) = (∑ y, f y) * (Fintype.card G : ℝ) := by
  set c : ℕ := (Finset.univ.filter fun g => φ g = 0).card with hc
  have key : ∀ F : K → ℝ, ∑ g, F (φ g) = (∑ y, F y) * c := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
      (fun _ _ => Finset.mem_univ _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.1 hg).2]), Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    exact AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ y) (hφ 0)
  have h1 := key (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  rw [key f, h1]; ring

theorem approx (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) : ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * (n - 1) ∧ ∀ x : ℝ, |x| ≤ D → |qe ε x - p.eval x| ≤ C * q ^ n := by
  set E : ℝ := D ^ 2 + ε ^ 2 with hE
  have hEpos : 0 < E := by positivity
  set r : ℝ := D ^ 2 / E with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hEpos, hE]
    have : 0 < ε ^ 2 := by positivity
    linarith
  set r' : ℝ := (r + 1) / 2 with hr'
  have hr'0 : 0 < r' := by rw [hr']; linarith
  have hr'1 : r' < 1 := by rw [hr']; linarith
  have hrr' : r < r' := by rw [hr']; linarith
  set q : ℝ := r / r' with hq
  have hq0 : 0 < q := div_pos hr0 hr'0
  have hq1 : q < 1 := (div_lt_one hr'0).2 hrr'
  set c : ℕ → ℝ := fun j => binomialSeries ℝ (1 / 2 : ℝ) j (fun _ => 1) with hc
  have hs : ∀ y : ℝ, |y| < 1 → HasSum (fun j => y ^ j * c j) ((1 + y) ^ (1 / 2 : ℝ)) := by
    intro y hy
    have h1 := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum (y := y)
      (by
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe,
          coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
        exact hy)
    rw [zero_add] at h1
    refine h1.congr_fun fun j => ?_
    have := (binomialSeries ℝ (1 / 2 : ℝ) j).map_smul_univ (fun _ => y) (fun _ => (1 : ℝ))
    simpa [hc] using this.symm
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ j, |c j| * r' ^ j ≤ M := by
    have h1 := (hs (-r') (by rw [abs_neg, abs_of_pos hr'0]; exact hr'1)).summable.tendsto_atTop_zero.abs
    obtain ⟨M, hM⟩ := h1.bddAbove_range
    refine ⟨M, fun j => ?_⟩
    have := hM ⟨j, rfl⟩
    simpa [abs_mul, abs_pow, abs_of_pos hr'0, mul_comm] using this
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  refine ⟨√E * (M / (1 - q)), q, mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hM0 (by linarith)), hq0, hq1, fun n => ?_⟩
  set Z : Polynomial ℝ := Polynomial.C (D ^ 2 / E) - Polynomial.C (1 / E) * Polynomial.X ^ 2 with hZ
  refine ⟨Polynomial.C (√E) * ∑ j ∈ Finset.range n, Polynomial.C (c j) * (-Z) ^ j, ?_, fun x hx => ?_⟩
  · have hZd : (-Z).natDegree ≤ 2 := by
      rw [Polynomial.natDegree_neg, hZ]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
    have hj' : j ≤ n - 1 := by have := Finset.mem_range.1 hj; omega
    calc j * (-Z).natDegree ≤ (n - 1) * 2 := Nat.mul_le_mul hj' hZd
      _ = 2 * (n - 1) := Nat.mul_comm _ _
  · set z : ℝ := (D ^ 2 - x ^ 2) / E with hz
    have hx2 : x ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hz0 : 0 ≤ z := div_nonneg (by linarith) hEpos.le
    have hzr : z ≤ r := by
      rw [hz, hr]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg x]) hEpos.le
    have hz1 : |-z| < 1 := by rw [abs_neg, abs_of_nonneg hz0]; linarith
    have hqe : qe ε x = √E * (1 + -z) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hEpos.le, qe]
      congr 1
      rw [hz]; field_simp; rw [hE]; ring
    have hev : (Polynomial.C (√E) * ∑ j ∈ Finset.range n, Polynomial.C (c j) * (-Z) ^ j).eval x
        = √E * ∑ j ∈ Finset.range n, (-z) ^ j * c j := by
      have : (-Z).eval x = -z := by
        rw [hZ, hz]; simp only [Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]; ring
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finset_sum, Polynomial.eval_pow, this]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hqe, hev, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have htail := (hasSum_nat_add_iff' n).2 (hs (-z) hz1)
    have hgeo : HasSum (fun j => M * q ^ n * q ^ j) (M * q ^ n * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0.le hq1).mul_left _
    have hb : ∀ j, ‖(-z) ^ (j + n) * c (j + n)‖ ≤ M * q ^ n * q ^ j := by
      intro j
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hz0, mul_assoc, ← pow_add, Nat.add_comm n j]
      have e : r ^ (j + n) = q ^ (j + n) * r' ^ (j + n) := by
        rw [← mul_pow, hq, div_mul_cancel₀ _ hr'0.ne']
      calc z ^ (j + n) * |c (j + n)| ≤ r ^ (j + n) * |c (j + n)| :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz0 hzr _) (abs_nonneg _)
        _ = q ^ (j + n) * (|c (j + n)| * r' ^ (j + n)) := by rw [e]; ring
        _ ≤ q ^ (j + n) * M := mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hq0.le _)
        _ = M * q ^ (j + n) := mul_comm _ _
    have := tsum_of_norm_bounded hgeo hb
    rw [htail.tsum_eq, Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [div_eq_mul_inv]; ring

theorem loc : Loc := by
  intro B ε hB hε
  obtain ⟨C, q, hC, hq0, hq1, hap⟩ := approx (3 * B + 1) ε (by linarith) hε
  refine ⟨4 * C, √q, by linarith, Real.sqrt_pos.2 hq0, ?_, ?_⟩
  · rw [Real.sqrt_lt' one_pos]; simpa using hq1
  intro P Q P' Q' _ _ _ _ t hP hQ ht hb
  set m : ℕ := min P Q with hm
  have hm1 : 1 ≤ m := by
    have := NeZero.ne P
    have := NeZero.ne Q
    omega
  set n : ℕ := (m + 1) / 2 with hn
  obtain ⟨p, hpd, hp⟩ := hap n
  have hdeg : p.natDegree < m := by omega
  have ht' := torPer_mul hP hQ ht
  have hmP : m ≤ P := min_le_left _ _
  have hmQ : m ≤ Q := min_le_right _ _
  have hPP : P ≤ P' := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne P')) hP
  have hQQ : Q ≤ Q' := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q')) hQ
  set W : ℕ → Atom → ℝ := fun k a => wk t k a a with hW
  set F : ZMod P × ZMod Q → ℝ := fun y =>
    ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∑ s : Bool, W k (cel y, s) with hF
  -- polynomial trace on any torus
  have tr : ∀ (R T : ℕ) [NeZero R] [NeZero T], TorPer R T t → m ≤ R → m ≤ T →
      trF (fun x => p.eval x) (Tor R T t) =
        ∑ y : ZMod R × ZMod T, ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∑ s : Bool, W k (cel y, s) := by
    intro R T _ _ hRT hR hT
    have hH := Tor_herm R T t
    rw [trF_eq _ hH]
    simp only [Polynomial.eval_eq_sum_range]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [← Finset.mul_sum, ← Finset.mul_sum, trace_pow_eig hH, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
    exact walk R T t hRT k (by omega) (by omega) y s
  have close : ∀ (R T : ℕ) [NeZero R] [NeZero T], |trF (qe ε) (Tor R T t) / ((R : ℝ) * T) -
      trF (fun x => p.eval x) (Tor R T t) / ((R : ℝ) * T)| ≤ 2 * (C * q ^ n) := by
    intro R T _ _
    have hH := Tor_herm R T t
    have hRT : (0 : ℝ) < (R : ℝ) * T := by
      have h1 : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
      have h2 : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
      positivity
    rw [← sub_div, abs_div, abs_of_pos hRT, div_le_iff₀ hRT, trF_eq _ hH, trF_eq _ hH, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have he : ∀ i, |hH.eigenvalues i| ≤ 3 * B + 1 := fun i =>
      (eig_le hH (fun a => Tor_row R T t hB hb a) i).trans (by linarith)
    refine (Finset.sum_le_sum fun i _ => hp _ (he i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : Fintype.card (TA R T) = R * T * 2 := by
      simp [Fintype.card_prod, ZMod.card]
    rw [this]; push_cast; ring
  have same : trF (fun x => p.eval x) (Tor P Q t) / ((P : ℝ) * Q) =
      trF (fun x => p.eval x) (Tor P' Q' t) / ((P' : ℝ) * Q') := by
    set φ : ZMod P' × ZMod Q' →+ ZMod P × ZMod Q :=
      AddMonoidHom.prodMap (ZMod.castHom hP (ZMod P)).toAddMonoidHom (ZMod.castHom hQ (ZMod Q)).toAddMonoidHom with hφ
    have hsurj : Function.Surjective φ := by
      rintro ⟨a, b⟩
      obtain ⟨a', ha⟩ := ZMod.castHom_surjective hP a
      obtain ⟨b', hb'⟩ := ZMod.castHom_surjective hQ b
      exact ⟨(a', b'), Prod.ext ha hb'⟩
    have hred : ∀ y : ZMod P' × ZMod Q', proj P Q (cel y) = φ y := by
      intro y
      refine Prod.ext ?_ ?_
      · simp [proj, cel, hφ]
      · simp [proj, cel, hφ]
    have big : trF (fun x => p.eval x) (Tor P' Q' t) = ∑ y, F (φ y) := by
      rw [tr P' Q' ht' (le_trans hmP hPP) (le_trans hmQ hQQ)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hF]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← hred]
      exact wk_cel ht k (cel y) s
    have small : trF (fun x => p.eval x) (Tor P Q t) = ∑ y, F y := tr P Q ht hmP hmQ
    rw [big, small]
    have key := sum_red φ hsurj F
    simp only [Fintype.card_prod, ZMod.card] at key
    push_cast at key
    have h1 : (P : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne P
    have h2 : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
    have h3 : (P' : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne P'
    have h4 : (Q' : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q'
    rw [div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)]
    exact key.symm
  have hqn : q ^ n ≤ √q ^ m := by
    have hsq : q ^ n = √q ^ (2 * n) := by rw [pow_mul, Real.sq_sqrt hq0.le]
    rw [hsq]
    refine pow_le_pow_of_le_one (Real.sqrt_nonneg _) ?_ (by omega)
    exact Real.sqrt_le_one.2 hq1.le
  have c1 := close P Q
  have c2 := close P' Q'
  rw [← same] at c2
  rw [abs_sub_comm] at c2
  refine (abs_sub_le _ (trF (fun x => p.eval x) (Tor P Q t) / ((P : ℝ) * Q)) _).trans ?_
  refine (add_le_add c1 c2).trans ?_
  have := mul_le_mul_of_nonneg_left hqn hC
  linarith

end Gr.GrWalk

end

section

/-! I2: the energy per atom exists, is unique, and is the limit of torus energies. -/

namespace Gr.GrLink
open Gr Matrix Polynomial
open scoped InnerProductSpace ENNReal

/-- The atom joined to `a` by the bond of direction `d`. -/
def partner (d : Fin 3) : Atom ≃ Atom where
  toFun a := if a.2 = false then (a.1 - bondVec d, true) else (a.1 + bondVec d, false)
  invFun a := if a.2 = false then (a.1 - bondVec d, true) else (a.1 + bondVec d, false)
  left_inv := by
    rintro ⟨x, s⟩; cases s <;> simp
  right_inv := by
    rintro ⟨x, s⟩; cases s <;> simp

def wt (t : Fld) (d : Fin 3) (a : Atom) : ℝ :=
  if a.2 = false then t a.1 d else t (a.1 + bondVec d) d

theorem wk_succ (t : Fld) (k : ℕ) (a b : Atom) :
    wk t (k + 1) a b = ∑ d : Fin 3, wt t d a * wk t k (partner d a) b := by
  obtain ⟨x, s⟩ := a
  cases s <;> simp [wk, wt, partner]

section shift
variable (w : Atom → ℝ) (σ : Atom ≃ Atom) (B : ℝ)

theorem two_toReal : (2 : ℝ≥0∞).toReal = 2 := by simp

theorem shift_bound (hw : ∀ a, |w a| ≤ B) (f : H) (s : Finset Atom) :
    ∑ a ∈ s, ‖(w a : ℂ) * f (σ a)‖ ^ (2 : ℝ≥0∞).toReal ≤ (B * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hw (0, false))
  have h1 := lp.sum_rpow_le_norm_rpow (p := 2) (by rw [two_toReal]; norm_num) f (s.map σ.toEmbedding)
  rw [Finset.sum_map] at h1
  rw [Real.mul_rpow hB (norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hB _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hw a) ENNReal.toReal_nonneg)
    (Real.rpow_nonneg (norm_nonneg _) _)

theorem shift_mem (hw : ∀ a, |w a| ≤ B) (f : H) : Memℓp (fun a => (w a : ℂ) * f (σ a)) 2 :=
  memℓp_gen' (shift_bound w σ B hw f)

/-- Weighted shift as a bounded operator. -/
noncomputable def shiftOp (hw : ∀ a, |w a| ≤ B) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun a => (w a : ℂ) * f (σ a), shift_mem w σ B hw f⟩
      map_add' := fun f g => by
        ext a
        show (w a : ℂ) * (f (σ a) + g (σ a)) = (w a : ℂ) * f (σ a) + (w a : ℂ) * g (σ a)
        ring
      map_smul' := fun c f => by
        ext a
        show (w a : ℂ) * (c * f (σ a)) = c * ((w a : ℂ) * f (σ a))
        ring } B (fun f => by
      have hB : 0 ≤ B := le_trans (abs_nonneg _) (hw (0, false))
      exact lp.norm_le_of_forall_sum_le (by rw [two_toReal]; norm_num) (mul_nonneg hB (norm_nonneg _))
        (shift_bound w σ B hw f))

theorem shiftOp_apply (hw : ∀ a, |w a| ≤ B) (f : H) (a : Atom) :
    (shiftOp w σ B hw f : Atom → ℂ) a = (w a : ℂ) * f (σ a) := rfl

end shift

noncomputable abbrev e (a : Atom) : H := lp.single 2 a (1 : ℂ)

theorem inner_e (a : Atom) (f : H) : ⟪e a, f⟫_ℂ = f a := by
  rw [lp.inner_single_left]; simp

theorem norm_e (a : Atom) : ‖e a‖ = 1 := by
  rw [lp.norm_single (by norm_num)]; simp

theorem op_ext {T T' : H →L[ℂ] H} (h : ∀ a b, ⟪e a, T (e b)⟫_ℂ = ⟪e a, T' (e b)⟫_ℂ) : T = T' := by
  have h1 : ∀ b, T (e b) = T' (e b) := fun b => by
    ext a
    simpa only [inner_e] using h a b
  ext1 f
  have hs := lp.hasSum_single (p := 2) (by norm_num) f
  have h2 : ∀ b, lp.single 2 b (f b) = f b • e b := fun b => by
    rw [← lp.single_smul]; simp
  simp only [h2] at hs
  have a1 := hs.mapL T
  have a2 := hs.mapL T'
  simp only [map_smul, h1] at a1 a2
  exact a1.unique a2

theorem hop_symm (t : Fld) (a b : Atom) : hop t a b = hop t b a := by
  unfold hop
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [add_comm]
  congr 1 <;> · congr 1; rw [and_left_comm]

theorem hop_conj (t : Fld) (a b : Atom) : (starRingEnd ℂ) (hop t a b) = hop t a b := by
  unfold hop
  simp only [map_sum, map_add, apply_ite (starRingEnd ℂ), Complex.conj_ofReal, map_zero]

theorem huckel_sa {t : Fld} {T : H →L[ℂ] H} (hT : IsHuckelOperator t T) : IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine op_ext fun a b => ?_
  have hT' : ∀ a b, ⟪e a, T (e b)⟫_ℂ = hop t a b := hT
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, hT', hT', hop_conj, hop_symm]

theorem exists_huckel (t : Fld) (B : ℝ) (hB : ∀ x d, |t x d| ≤ B) :
    ∃ T : H →L[ℂ] H, IsHuckelOperator t T ∧
      ∀ (k : ℕ) (a b : Atom), ((T ^ k) (e b) : Atom → ℂ) a = (wk t k a b : ℂ) := by
  have hw : ∀ d a, |wt t d a| ≤ B := fun d a => by
    unfold wt; split_ifs <;> exact hB _ _
  let T : H →L[ℂ] H := ∑ d : Fin 3, shiftOp (wt t d) (partner d) B (hw d)
  have hT : ∀ (f : H) (a : Atom), (T f : Atom → ℂ) a = ∑ d : Fin 3, (wt t d a : ℂ) * f (partner d a) := by
    intro f a
    simp only [T, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, shiftOp_apply]
  have he : ∀ a b : Atom, (e b : Atom → ℂ) a = if a = b then 1 else 0 := fun a b => by
    rw [lp.single_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  refine ⟨T, fun a b => ?_, fun k => ?_⟩
  · show ⟪e a, T (e b)⟫_ℂ = hop t a b
    rw [inner_e, hT]
    unfold hop
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [he]
    obtain ⟨x, s⟩ := a
    obtain ⟨y, r⟩ := b
    cases s <;> cases r <;> simp [wt, partner, Prod.ext_iff]
    · exact if_congr eq_comm rfl rfl
    · have : x + bondVec d = y ↔ x = y - bondVec d := eq_sub_iff_add_eq.symm
      rw [← if_congr this rfl rfl]
      split_ifs with h
      · rw [h]
      · rfl
  · induction k with
    | zero =>
      intro a b
      simp only [pow_zero, one_apply_eq_self, he, wk]
      split_ifs <;> simp
    | succ k ih =>
      intro a b
      obtain ⟨g, hg⟩ : ∃ g : H, g = (T ^ k) (e b) := ⟨_, rfl⟩
      have hg' : ∀ c, (g : Atom → ℂ) c = (wk t k c b : ℂ) := fun c => by rw [hg]; exact ih c b
      rw [pow_succ', wk_succ]
      change (T ((T ^ k) (e b)) : Atom → ℂ) a = _
      rw [← hg, hT]
      push_cast
      exact Finset.sum_congr rfl fun d _ => by rw [hg']
/-- A real polynomial close to the absolute value gives an approximation of the diagonal of `|T|`. -/
theorem op_approx {t : Fld} {T : H →L[ℂ] H} (hT : IsHuckelOperator t T)
    (hk : ∀ (k : ℕ) (a b : Atom), ((T ^ k) (e b) : Atom → ℂ) a = (wk t k a b : ℂ))
    (q : ℝ[X]) (R η : ℝ) (hR : ‖T‖ ≤ R) (hη : 0 ≤ η) (hq : ∀ x ∈ Set.Icc (-R) R, abs (q.eval x - |x|) ≤ η)
    (a : Atom) :
    |(⟪e a, cfc (fun z : ℂ => (‖z‖ : ℂ)) T (e a)⟫_ℂ).re -
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * wk t i a a| ≤ η := by
  have hsa : IsSelfAdjoint T := huckel_sa hT
  have : IsStarNormal T := hsa.isStarNormal
  set Q : ℂ[X] := q.map (algebraMap ℝ ℂ) with hQ
  have hP : ⟪e a, aeval T Q (e a)⟫_ℂ =
      ((∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * wk t i a a : ℝ) : ℂ) := by
    rw [inner_e, aeval_eq_sum_range' (n := q.natDegree + 1)
      (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
    simp only [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply,
      _root_.smul_apply, lp.coeFn_smul, Pi.smul_apply, hk, coeff_map,
      smul_eq_mul, Complex.coe_algebraMap]
    push_cast
    rfl
  have hn : ‖cfc (fun z : ℂ => (‖z‖ : ℂ)) T - aeval T Q‖ ≤ η := by
    rw [← cfc_polynomial Q T, ← cfc_sub (fun z : ℂ => (‖z‖ : ℂ)) Q.eval T
      (by fun_prop) (by fun_prop)]
    refine norm_cfc_le hη fun z hz => ?_
    have hzr : z = (z.re : ℂ) := hsa.mem_spectrum_eq_re hz
    have hzR : |z.re| ≤ R := by
      have : Nontrivial H := ⟨⟨e a, 0, fun h => by simpa [h] using norm_e a⟩⟩
      exact le_trans (Complex.abs_re_le_norm z) (le_trans (spectrum.norm_le_norm_of_mem hz) hR)
    have hev : Q.eval z = ((q.eval z.re : ℝ) : ℂ) := by
      conv_lhs => rw [hzr]
      rw [hQ]
      exact eval_map_apply (algebraMap ℝ ℂ) z.re
    have hnz : ‖z‖ = |z.re| := by
      conv_lhs => rw [hzr]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hev, hnz, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact hq _ (abs_le.1 hzR)
  have h1 : (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * wk t i a a) =
      (⟪e a, aeval T Q (e a)⟫_ℂ).re := by
    rw [hP, Complex.ofReal_re]
  rw [h1, ← Complex.sub_re, ← inner_sub_right, ← _root_.sub_apply]
  refine le_trans (Complex.abs_re_le_norm _) (le_trans (norm_inner_le_norm _ _) ?_)
  rw [norm_e, one_mul]
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  rw [norm_e, mul_one]
  exact hn

theorem trace_aeval {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (h : M.IsHermitian) (q : ℝ[X]) :
    (aeval M q).trace = ∑ i, q.eval (h.eigenvalues i) := by
  have hd : aeval (diagonal h.eigenvalues) q = diagonal (fun i => q.eval (h.eigenvalues i)) := by
    have := aeval_algHom_apply (diagonalAlgHom (n := ι) (α := ℝ) ℝ) h.eigenvalues q
    simp only [diagonalAlgHom_apply] at this
    rw [this]
    congr 1
    funext i
    rw [aeval_pi_apply₂, coe_aeval_eq_eval]
  have h2 : M = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) h.eigenvectorUnitary (diagonal h.eigenvalues) := by
    conv_lhs => rw [h.spectral_theorem]
    rfl
  have h3 : aeval M q = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) h.eigenvectorUnitary
      (aeval (diagonal h.eigenvalues) q) := by
    conv_lhs => rw [h2]
    exact aeval_algHom_apply (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) h.eigenvectorUnitary) _ q
  rw [h3, hd, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    trace_diagonal]

/-- The same approximation for the torus matrix. -/
theorem tor_approx {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (h : M.IsHermitian)
    (q : ℝ[X]) (R η : ℝ) (hR : ∀ i, ∑ j, |M i j| ≤ R) (hq : ∀ x ∈ Set.Icc (-R) R, abs (q.eval x - |x|) ≤ η) :
    |trF (fun x => |x|) M - ∑ a, ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (M ^ i) a a| ≤
      Fintype.card ι * η := by
  have h1 : (∑ a, ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (M ^ i) a a) = (aeval M q).trace := by
    rw [aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.diag, Matrix.sum_apply]
  rw [h1, trace_aeval h, trF_eq _ h, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => η) fun i _ => ?_) (by simp)
  rw [abs_sub_comm]
  exact hq _ (abs_le.1 (eig_le h hR i))

theorem sum_periodic (L M : ℕ) (g : ℕ → ℝ) (hg : ∀ i, g (i + L) = g i) :
    ∑ i ∈ Finset.range (L * M), g i = M * ∑ i ∈ Finset.range L, g i := by
  have h1 : ∀ n i, g (L * n + i) = g i := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih => rw [show L * (n + 1) + i = L * n + i + L by ring, hg, ih]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [h1]
    push_cast
    ring

/-- The average of a periodic function over the torus is its average over the block. -/
theorem avg (L M P : ℕ) [NeZero P] (hP : P = L * M) (F : (Fin 2 → ℤ) → ℝ)
    (hF : ∀ x (n : Fin 2 → ℤ), F (x + fun i => n i * L) = F x) :
    ∑ p : ZMod P × ZMod P, F (cel p) = (M : ℝ) ^ 2 * ∑ p : Fin L × Fin L, F (blockCell p) := by
  have hmod : ∀ x y : Fin 2 → ℤ, (∀ i, (L : ℤ) ∣ y i - x i) → F y = F x := by
    intro x y h
    choose n hn using h
    have : y = x + fun i => n i * L := by
      funext i
      have := hn i
      simp only [Pi.add_apply]
      linear_combination this
    rw [this, hF]
  let G : ℕ → ℕ → ℝ := fun i j => F ![(i : ℤ), (j : ℤ)]
  have hG1 : ∀ i j, G (i + L) j = G i j := fun i j => by
    refine hmod _ _ fun k => ?_
    fin_cases k <;> simp
  have hG2 : ∀ i j, G i (j + L) = G i j := fun i j => by
    refine hmod _ _ fun k => ?_
    fin_cases k <;> simp
  let sh : ZMod P × ZMod P ≃ ZMod P × ZMod P :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 : ∀ p, F (cel p) = G (sh p).1.val (sh p).2.val := by
    intro p
    refine hmod _ _ fun k => ?_
    fin_cases k
    · have hd : (P : ℤ) ∣ ((p.1.val : ℤ) - p.2.val) - ((p.1 - p.2).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp
      have hLP : (L : ℤ) ∣ (P : ℤ) := by exact_mod_cast (Dvd.intro M hP.symm)
      simpa [cel, sh] using hLP.trans hd
    · simp [cel, sh]
  have h2 : ∀ g : ℕ → ℝ, ∑ x : ZMod P, g x.val = ∑ i ∈ Finset.range P, g i := by
    intro g
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne P)
    exact Fin.sum_univ_eq_sum_range g (n + 1)
  rw [Finset.sum_congr rfl fun p _ => h1 p, Equiv.sum_comp sh (fun p => G p.1.val p.2.val),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only
  rw [h2 (fun i => ∑ y : ZMod P, G i y.val)]
  simp only [h2 (G _)]
  have h3 : ∀ i, ∑ j ∈ Finset.range P, G i j = M * ∑ j ∈ Finset.range L, G i j := fun i => by
    rw [hP]; exact sum_periodic L M (G i) (hG2 i)
  simp only [h3]
  rw [← Finset.mul_sum, hP, sum_periodic L M (fun i => ∑ j ∈ Finset.range L, G i j)
    (fun i => by simp only [hG1]), ← mul_assoc, ← sq, ← Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range L, G i j) L]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (G i) L]
  rfl

theorem link (h : Walk) : Link := by
  intro μ L t hL ht
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  -- periodicity
  have per : ∀ (x n : Fin 2 → ℤ) d, t (x + fun i => n i * L) d = t x d := by
    intro x n d
    have hp : ∀ i : Fin 2, Function.Periodic (fun x => t x d) (Pi.single i (L : ℤ)) := fun i x => ht x d i
    have := ((hp 0).zsmul (n 0)).add_period ((hp 1).zsmul (n 1)) x
    have e1 : (fun i => n i * (L : ℤ)) =
        n 0 • Pi.single (0 : Fin 2) (L : ℤ) + n 1 • Pi.single (1 : Fin 2) (L : ℤ) := by
      funext i
      fin_cases i <;> simp
    rw [e1]
    exact this
  -- boundedness
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x d, |t x d| ≤ B := by
    refine ⟨∑ p : Fin L × Fin L, ∑ d : Fin 3, |t (blockCell p) d|,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x d => ?_⟩
    have hL' : (0 : ℤ) < L := by exact_mod_cast hL
    have hlt : ∀ i, (x i % (L : ℤ)).toNat < L := fun i => by
      have h1 := Int.emod_lt_of_pos (x i) hL'
      have h2 := Int.emod_nonneg (x i) hL'.ne'
      omega
    let p : Fin L × Fin L := (⟨_, hlt 0⟩, ⟨_, hlt 1⟩)
    have hx : x = blockCell p + fun i => (x i / L) * L := by
      funext i
      have h2 := Int.emod_nonneg (x i) hL'.ne'
      have h3 := Int.emod_add_ediv_mul (x i) L
      fin_cases i <;> simp [blockCell, p] at h2 h3 ⊢ <;> omega
    have : t x d = t (blockCell p) d := by
      conv_lhs => rw [hx]
      exact per _ _ _
    rw [this]
    exact le_trans (Finset.single_le_sum (f := fun d => |t (blockCell p) d|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ d)) (Finset.single_le_sum (f := fun p => ∑ d : Fin 3, |t (blockCell p) d|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p))
  obtain ⟨T, hT, hk⟩ := exists_huckel t B hB
  set el : ℝ := ∑ p : Fin L × Fin L, ∑ δ : Fin 3, (t (blockCell p) δ - 1) ^ 2 with hel
  set E : Atom → ℝ := fun a => (⟪e a, cfc (fun z : ℂ => (‖z‖ : ℂ)) T (e a)⟫_ℂ).re with hE
  set en : ℝ := -(1 / (2 * (L : ℝ) ^ 2)) * ∑ p : Fin L × Fin L, ∑ s : Bool, E (blockCell p, s) +
      μ / (4 * (L : ℝ) ^ 2) * el with hen
  refine ⟨en, fun e' => ⟨?_, ?_⟩, fun η hη => ?_⟩
  · rintro ⟨T', hT', rfl⟩
    have : T' = T := op_ext fun a b => (hT' a b).trans (hT a b).symm
    subst this
    rfl
  · rintro rfl
    exact ⟨T, hT, rfl⟩
  have hwk : ∀ (n : Fin 2 → ℤ) (k : ℕ) (a b : Atom),
      wk t k (a.1 + fun i => n i * L, a.2) (b.1 + fun i => n i * L, b.2) = wk t k a b := by
    intro n k
    induction k with
    | zero =>
      intro a b
      obtain ⟨x, s⟩ := a
      obtain ⟨y, r⟩ := b
      simp only [wk, Prod.mk.injEq, add_left_inj]
    | succ k ih =>
      intro a b
      rw [wk_succ, wk_succ]
      refine Finset.sum_congr rfl fun d _ => ?_
      obtain ⟨x, s⟩ := a
      cases s
      · have h1 : partner d (x + fun i => n i * L, false) =
            ((partner d (x, false)).1 + fun i => n i * L, (partner d (x, false)).2) := by
          simp [partner, sub_add_eq_add_sub]
        have h2 : wt t d (x + fun i => n i * L, false) = wt t d (x, false) := by
          simp [wt, per]
        rw [h1, h2, ih]
      · have h1 : partner d (x + fun i => n i * L, true) =
            ((partner d (x, true)).1 + fun i => n i * L, (partner d (x, true)).2) := by
          simp [partner, add_right_comm]
        have h2 : wt t d (x + fun i => n i * L, true) = wt t d (x, true) := by
          simp only [wt, Bool.true_eq_false, if_false]
          rw [add_right_comm, per]
        rw [h1, h2, ih]
  set R : ℝ := max ‖T‖ (3 * B) with hR
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-R) R (fun x => |x|)
    continuous_abs.continuousOn (η / 2) (by positivity)
  have hq' : ∀ x ∈ Set.Icc (-R) R, abs (q.eval x - |x|) ≤ η / 2 := fun x hx => (hq x hx).le
  set S : Atom → ℝ := fun a => ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * wk t i a a with hS
  have hop1 : ∀ a, |E a - S a| ≤ η / 2 := fun a =>
    op_approx hT hk q R (η / 2) (le_max_left _ _) (by positivity) hq' a
  refine ⟨q.natDegree + 1, fun P _ hP hLP => ?_⟩
  obtain ⟨M, hPM⟩ := hLP
  have hPR : (P : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne P)
  have hM : (M : ℝ) = P / L := by
    rw [eq_div_iff hL0, hPM]; push_cast; ring
  have htor : TorPer P P t := by
    intro x d
    constructor
    · have : (![(P : ℤ), 0] : Fin 2 → ℤ) = fun i => (![(M : ℤ), 0] : Fin 2 → ℤ) i * L := by
        funext i; fin_cases i <;> simp [hPM, mul_comm]
      rw [this, per]
    · have : (![-(P : ℤ), (P : ℤ)] : Fin 2 → ℤ) = fun i => (![-(M : ℤ), (M : ℤ)] : Fin 2 → ℤ) i * L := by
        funext i; fin_cases i <;> simp [hPM, mul_comm]
      rw [this, per]
  have htr := tor_approx (Tor_herm P P t) q R (η / 2)
    (fun a => le_trans (Tor_row P P t hB0 hB a) (le_max_right _ _)) hq'
  have hdiag : (∑ a : TA P P, ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (Tor P P t ^ i) a a) =
      (M : ℝ) ^ 2 * ∑ p : Fin L × Fin L, ∑ s : Bool, S (blockCell p, s) := by
    have h1 : ∀ a : TA P P, (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (Tor P P t ^ i) a a) =
        S (cel a.1, a.2) := by
      intro a
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < P := lt_of_lt_of_le (Finset.mem_range.1 hi) hP
      rw [h P P t htor i hi' hi' a.1 a.2]
    rw [Finset.sum_congr rfl fun a _ => h1 a, Fintype.sum_prod_type]
    refine avg L M P hPM (fun x => ∑ s : Bool, S (x, s)) fun x n => ?_
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hwk n i (x, s) (x, s)]
  have hela : elas P t = (M : ℝ) ^ 2 * el := by
    refine avg L M P hPM (fun x => ∑ d : Fin 3, (t x d - 1) ^ 2) fun x n => ?_
    simp only [per]
  rw [hdiag] at htr
  have hcard : (Fintype.card (TA P P) : ℝ) = 2 * (P : ℝ) ^ 2 := by
    simp [ZMod.card]; ring
  rw [hcard] at htr
  have hblock : |(∑ p : Fin L × Fin L, ∑ s : Bool, E (blockCell p, s)) -
      ∑ p : Fin L × Fin L, ∑ s : Bool, S (blockCell p, s)| ≤ 2 * (L : ℝ) ^ 2 * (η / 2) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => 2 * (η / 2)) fun p _ => ?_) (le_of_eq ?_)
    · rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum (g := fun _ => η / 2) fun s _ => hop1 _) (by simp)
    · simp; ring
  set X := ∑ p : Fin L × Fin L, ∑ s : Bool, E (blockCell p, s)
  set Y := ∑ p : Fin L × Fin L, ∑ s : Bool, S (blockCell p, s)
  set Z := trF (fun x => |x|) (Tor P P t)
  have key : torE μ P t - en = (X - Y) / (2 * (L : ℝ) ^ 2) - (Z - (M : ℝ) ^ 2 * Y) / (2 * (P : ℝ) ^ 2) := by
    rw [hen]
    unfold torE
    rw [hela, hM]
    change -(1 / (2 * (P : ℝ) ^ 2)) * Z + _ - _ = _
    field_simp
    ring
  rw [key]
  refine le_trans (abs_sub _ _) ?_
  have hL2 : (0 : ℝ) < 2 * (L : ℝ) ^ 2 := by positivity
  have hP2 : (0 : ℝ) < 2 * (P : ℝ) ^ 2 := by positivity
  rw [abs_div, abs_div, abs_of_pos hL2, abs_of_pos hP2]
  have a1 : |X - Y| / (2 * (L : ℝ) ^ 2) ≤ η / 2 := by
    rw [div_le_iff₀ hL2]; linarith
  have a2 : |Z - (M : ℝ) ^ 2 * Y| / (2 * (P : ℝ) ^ 2) ≤ η / 2 := by
    rw [div_le_iff₀ hP2]; linarith
  linarith

end Gr.GrLink

end

section

namespace Gr.GrRefl
open Gr Matrix
open scoped MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tr_eq_transpose {κ μ : Type} (M : Matrix κ μ ℝ) : Mᴴ = Mᵀ :=
  conjTranspose_eq_transpose_of_trivial M

theorem pd_one_add (U : Matrix ι ι ℝ) : (1 + U * Uᵀ).PosDef := by
  have h := posSemidef_self_mul_conjTranspose U
  rw [tr_eq_transpose] at h
  exact PosDef.one.add_posSemidef h

theorem det_sub_le {S F : Matrix ι ι ℝ} (hS : S.PosDef) (hF : F.PosSemidef) (hT : (S - F).PosSemidef) :
    (S - F).det ≤ S.det * Real.exp (-(S⁻¹ * F).trace) ∧ 0 ≤ (S⁻¹ * F).trace := by
  set B := CFC.sqrt S with hB
  have hBB : B * B = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hBh : Bᴴ = B := (CFC.sqrt_nonneg S).posSemidef.1
  have hSdet : 0 < S.det := hS.det_pos
  have hBdet : B.det * B.det = S.det := by rw [← det_mul, hBB]
  have hBu : IsUnit B.det := by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    rw [h, mul_zero] at hBdet
    exact hSdet.ne hBdet
  set R := B⁻¹ with hR
  have hRh : Rᴴ = R := by rw [hR, conjTranspose_nonsing_inv, hBh]
  have hRR : R * R = S⁻¹ := by rw [hR, ← Matrix.mul_inv_rev, hBB]
  have hK : (R * F * R).PosSemidef := by
    have := hF.mul_mul_conjTranspose_same R
    rwa [hRh] at this
  have hH : (R * (S - F) * R).PosSemidef := by
    have := hT.mul_mul_conjTranspose_same R
    rwa [hRh] at this
  have h1 : R * S * R = 1 := by
    have e1 : R * B = 1 := nonsing_inv_mul B hBu
    have e2 : B * R = 1 := mul_nonsing_inv B hBu
    calc R * S * R = (R * B) * (B * R) := by rw [← hBB]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e1, e2, one_mul]
  have h2 : R * (S - F) * R = 1 - R * F * R := by rw [mul_sub, sub_mul, h1]
  have htr : (R * F * R).trace = (S⁻¹ * F).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hRR]
  refine ⟨?_, htr ▸ hK.trace_nonneg⟩
  have h3 : (R * (S - F) * R).det ≤ Real.exp (-(S⁻¹ * F).trace) := by
    have hd := hH.1.det_eq_prod_eigenvalues
    have ht := hH.1.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at hd ht
    have hsum : ∑ i, (hH.1.eigenvalues i - 1) = -(S⁻¹ * F).trace := by
      rw [Finset.sum_sub_distrib, ← ht, h2, trace_sub, htr, trace_one]
      simp
    rw [hd, ← hsum, Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => hH.eigenvalues_nonneg i) fun i _ => ?_
    have := Real.add_one_le_exp (hH.1.eigenvalues i - 1)
    linarith
  have h4 : (R * (S - F) * R).det * S.det = (S - F).det := by
    have : R.det * B.det = 1 := by rw [← det_mul, nonsing_inv_mul B hBu, det_one]
    rw [det_mul, det_mul, ← hBdet]
    linear_combination (S - F).det * (R.det * B.det + 1) * this
  rw [← h4, mul_comm S.det]
  exact mul_le_mul_of_nonneg_right h3 hSdet.le

theorem det_mono {P Q : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : Q.PosSemidef) : P.det ≤ (P + Q).det := by
  have h := det_sub_le (hP.add_posSemidef hQ) hQ (by rw [add_sub_cancel_right]; exact hP.posSemidef)
  rw [add_sub_cancel_right] at h
  refine h.1.trans ?_
  refine mul_le_of_le_one_right (hP.add_posSemidef hQ).det_pos.le ?_
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 h.2)

theorem core (U V : Matrix ι ι ℝ) (hN : (1 + U * Vᵀ).det ≠ 0) :
    2 * Real.log |(1 + U * Vᵀ).det| +
        ((1 + U * Uᵀ)⁻¹ * ((U - V) * (1 + Vᵀ * V)⁻¹ * (U - V)ᵀ)).trace ≤
      Real.log (1 + U * Uᵀ).det + Real.log (1 + V * Vᵀ).det ∧
    0 ≤ ((1 + U * Uᵀ)⁻¹ * ((U - V) * (1 + Vᵀ * V)⁻¹ * (U - V)ᵀ)).trace := by
  set E := U - V with hE
  set M := 1 + V * Vᵀ with hM
  set W := (1 + Vᵀ * V)⁻¹ with hW
  have hMpd : M.PosDef := pd_one_add V
  have hM' : (1 + Vᵀ * V).PosDef := by simpa using pd_one_add Vᵀ
  have hWpd : W.PosDef := hM'.inv
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 hMpd.det_pos.ne'
  have hMT : Mᵀ = M := by rw [hM, transpose_add, transpose_one, transpose_mul, transpose_transpose]
  have hpush : W = 1 - Vᵀ * M⁻¹ * V := by
    refine inv_eq_left_inv ?_
    have h1 : V * (1 + Vᵀ * V) = M * V := by
      rw [hM, mul_add, add_mul, mul_one, one_mul, Matrix.mul_assoc]
    have h2 : Vᵀ * M⁻¹ * V * (1 + Vᵀ * V) = Vᵀ * V := by
      rw [Matrix.mul_assoc, h1, Matrix.mul_assoc, ← Matrix.mul_assoc M⁻¹, nonsing_inv_mul M hMu, one_mul]
    rw [sub_mul, one_mul, h2, add_sub_cancel_right]
  have hN1 : 1 + U * Vᵀ = M + E * Vᵀ := by
    rw [hM, hE, Matrix.sub_mul]; abel
  have hNT : (1 + U * Vᵀ)ᵀ = M + V * Eᵀ := by
    rw [hN1, transpose_add, hMT, transpose_mul, transpose_transpose]
  have hS : 1 + U * Uᵀ = M + V * Eᵀ + E * Vᵀ + E * Eᵀ := by
    have : U = V + E := by rw [hE]; abel
    rw [this, hM, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  set T := (1 + U * Vᵀ) * M⁻¹ * (1 + U * Vᵀ)ᵀ with hTdef
  have hT : (1 + U * Uᵀ) - E * W * Eᵀ = T := by
    have hTe : T = M + V * Eᵀ + E * Vᵀ + E * (Vᵀ * M⁻¹ * V) * Eᵀ := by
      rw [hTdef, hNT, hN1, add_mul, mul_nonsing_inv M hMu, add_mul, one_mul, mul_add,
        Matrix.mul_assoc (E * Vᵀ) M⁻¹ M, nonsing_inv_mul M hMu, mul_one]
      simp only [Matrix.mul_assoc]
      abel
    rw [hTe, hS, hpush]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; abel
  have hF : (E * W * Eᵀ).PosSemidef := by
    have := hWpd.posSemidef.mul_mul_conjTranspose_same E
    rwa [tr_eq_transpose] at this
  have hTpsd : T.PosSemidef := by
    have := hMpd.inv.posSemidef.mul_mul_conjTranspose_same (1 + U * Vᵀ)
    rwa [tr_eq_transpose] at this
  have h := det_sub_le (pd_one_add U) hF (hT ▸ hTpsd)
  rw [hT] at h
  refine ⟨?_, h.2⟩
  have hTdet : T.det = (1 + U * Vᵀ).det ^ 2 / M.det := by
    rw [hTdef, det_mul, det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
    ring
  have hTpos : 0 < T.det := by
    rw [hTdet]; exact div_pos (by positivity) hMpd.det_pos
  have hSpos := (pd_one_add U).det_pos
  have h5 := Real.log_le_log hTpos h.1
  rw [Real.log_mul hSpos.ne' (Real.exp_pos _).ne', Real.log_exp, hTdet,
    Real.log_div (pow_ne_zero 2 hN) hMpd.det_pos.ne', Real.log_pow] at h5
  rw [Real.log_abs]
  push_cast at h5
  linarith

/-- Contraction in the quadratic form sense. -/
def Contr (U : Matrix ι ι ℝ) : Prop := ∀ w : ι → ℝ, (U *ᵥ w) ⬝ᵥ (U *ᵥ w) ≤ w ⬝ᵥ w

theorem half_inv (U : Matrix ι ι ℝ) (h1 : Contr U) (h2 : Contr Uᵀ) (w : ι → ℝ) :
    w ⬝ᵥ w / 2 ≤ w ⬝ᵥ ((1 + U * Uᵀ)⁻¹ *ᵥ w) := by
  set z := (1 + U * Uᵀ)⁻¹ *ᵥ w with hz
  set a := Uᵀ *ᵥ z with ha
  set b := U *ᵥ a with hb
  have hw : w = z + b := by
    have hu : IsUnit (1 + U * Uᵀ).det := isUnit_iff_ne_zero.2 (pd_one_add U).det_pos.ne'
    have : (1 + U * Uᵀ) *ᵥ z = w := by
      rw [hz, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    rw [← this, add_mulVec, one_mulVec, ← mulVec_mulVec]
  have hzb : z ⬝ᵥ b = a ⬝ᵥ a := by
    rw [hb, dotProduct_mulVec, ← mulVec_transpose]
  have hba : b ⬝ᵥ b ≤ a ⬝ᵥ a := h1 a
  have haz : a ⬝ᵥ a ≤ z ⬝ᵥ z := h2 z
  rw [hw, add_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b z, hzb]
  linarith

theorem tr_half {M F : Matrix ι ι ℝ} (hM : ∀ w : ι → ℝ, w ⬝ᵥ w / 2 ≤ w ⬝ᵥ (M *ᵥ w)) (hF : F.PosSemidef) :
    F.trace / 2 ≤ (M * F).trace := by
  obtain ⟨m, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hF
  simp only [star_trivial] at hv
  rw [hv, Matrix.mul_sum, trace_sum, trace_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_vecMulVec, trace_vecMulVec, trace_vecMulVec, dotProduct_comm (M *ᵥ v k)]
  exact hM _

theorem frob (U V : Matrix ι ι ℝ) (h1 : Contr U) (h2 : Contr Uᵀ) (h3 : Contr V) (h4 : Contr Vᵀ) :
    (∑ i, ∑ j, (U i j - V i j) ^ 2) / 4 ≤
      ((1 + U * Uᵀ)⁻¹ * ((U - V) * (1 + Vᵀ * V)⁻¹ * (U - V)ᵀ)).trace := by
  set E := U - V with hE
  set W := (1 + Vᵀ * V)⁻¹ with hW
  have hM' : (1 + Vᵀ * V).PosDef := by simpa using pd_one_add Vᵀ
  have hF : (E * W * Eᵀ).PosSemidef := by
    have := hM'.inv.posSemidef.mul_mul_conjTranspose_same E
    rwa [tr_eq_transpose] at this
  have hA := tr_half (half_inv U h1 h2) hF
  have hB : (∑ i, ∑ j, (U i j - V i j) ^ 2) / 2 ≤ (E * W * Eᵀ).trace := by
    unfold trace
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := half_inv Vᵀ h4 (by rwa [transpose_transpose]) (E i)
    rw [transpose_transpose, ← hW] at h
    have e1 : (E * W * Eᵀ).diag i = E i ⬝ᵥ (W *ᵥ E i) := by
      simp only [diag_apply, mul_apply, dotProduct, mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have e2 : E i ⬝ᵥ E i = ∑ j, (U i j - V i j) ^ 2 := by
      simp only [dotProduct, hE, Matrix.sub_apply, sq]
    rw [e1, ← e2]
    exact h
  linarith

theorem ld_sq (s : ℝ) (hs : 0 < s) {κ : Type} [Fintype κ] [DecidableEq κ] (H Γ : Matrix κ κ ℝ)
    (hH : Hᵀ = H) (hΓ : Γᵀ = Γ) (hΓ2 : Γ * Γ = 1) (hanti : Γ * H = -(H * Γ)) :
    ld s H = 2 * Real.log |(√s • (1 : Matrix κ κ ℝ) + H * Γ).det| ∧
      (√s • (1 : Matrix κ κ ℝ) + H * Γ).det ≠ 0 := by
  set y := √s with hy
  have hy2 : y * y = s := Real.mul_self_sqrt hs.le
  have h1 : (y • (1 : Matrix κ κ ℝ) + H * Γ) * (y • 1 - H * Γ) = s • 1 + H * H := by
    have h2 : H * Γ * (H * Γ) = -(H * H) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Γ, hanti, Matrix.neg_mul, Matrix.mul_assoc H Γ Γ, hΓ2, mul_one,
        Matrix.mul_neg]
    simp only [Matrix.add_mul, Matrix.mul_sub, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_add, smul_smul, hy2]
    abel
  have h3 : (y • (1 : Matrix κ κ ℝ) - H * Γ).det = (y • (1 : Matrix κ κ ℝ) + H * Γ).det := by
    rw [← det_transpose, transpose_sub, transpose_smul, transpose_one, transpose_mul, hH, hΓ, hanti,
      sub_neg_eq_add]
  have h4 : (s • (1 : Matrix κ κ ℝ) + H * H).det = (y • (1 : Matrix κ κ ℝ) + H * Γ).det ^ 2 := by
    rw [← h1, det_mul, h3, sq]
  have h5 : (s • (1 : Matrix κ κ ℝ) + H * H).PosDef := by
    refine (PosDef.one.smul hs).add_posSemidef ?_
    have := posSemidef_self_mul_conjTranspose H
    rwa [tr_eq_transpose, hH] at this
  constructor
  · unfold ld
    rw [h4, Real.log_pow, Real.log_abs]
    norm_num
  · intro h0
    have := h5.det_pos
    rw [h4, h0] at this
    simp at this

section Res
variable {A : Matrix ι ι ℝ} {G : ι → ℝ} {y : ℝ}

theorem anti_T (hA : Aᵀ = A) (hodd : ∀ i j, G i * A i j = -(A i j * G j)) :
    (A * diagonal G)ᵀ = -(A * diagonal G) := by
  ext i j
  rw [transpose_apply, Matrix.neg_apply, mul_diagonal, mul_diagonal, ← hodd, ← congrFun (congrFun hA i) j,
    transpose_apply, mul_comm]

theorem det_res_ne {K : Matrix ι ι ℝ} (hK : Kᵀ = -K) (hy : 0 < y) : (y • (1 : Matrix ι ι ℝ) + K).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  have h1 : v ⬝ᵥ (K *ᵥ v) = 0 := by
    have : v ⬝ᵥ (K *ᵥ v) = -(v ⬝ᵥ (K *ᵥ v)) := by
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hK, neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  have h2 := congrArg (fun w => v ⬝ᵥ w) h0
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, h1, add_zero,
    dotProduct_zero, smul_eq_mul] at h2
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hy.ne' h3
  · exact hv (dotProduct_self_eq_zero.1 h3)

theorem res_bound {K : Matrix ι ι ℝ} (hK : Kᵀ = -K) (hy : 0 < y) (w : ι → ℝ) :
    y ^ 2 * (((y • (1 : Matrix ι ι ℝ) + K)⁻¹ *ᵥ w) ⬝ᵥ ((y • (1 : Matrix ι ι ℝ) + K)⁻¹ *ᵥ w)) ≤ w ⬝ᵥ w := by
  set v := (y • (1 : Matrix ι ι ℝ) + K)⁻¹ *ᵥ w with hv
  have hw : w = y • v + K *ᵥ v := by
    have : (y • (1 : Matrix ι ι ℝ) + K) *ᵥ v = w := by
      rw [hv, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_res_ne hK hy)), one_mulVec]
    rw [← this, add_mulVec, smul_mulVec, one_mulVec]
  have h1 : v ⬝ᵥ (K *ᵥ v) = 0 := by
    have : v ⬝ᵥ (K *ᵥ v) = -(v ⬝ᵥ (K *ᵥ v)) := by
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hK, neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  have h2 : 0 ≤ (K *ᵥ v) ⬝ᵥ (K *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [hw]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (K *ᵥ v) v, h1]
  nlinarith

theorem contr_sand {X : Matrix ι ι ℝ} {r : ι → ℝ} (hy : 0 < y)
    (hX : ∀ w : ι → ℝ, y ^ 2 * ((X *ᵥ w) ⬝ᵥ (X *ᵥ w)) ≤ w ⬝ᵥ w) (hr : ∀ i, r i ^ 2 ≤ y) :
    Contr (diagonal r * X * diagonal r) := by
  intro w
  have key : ∀ u : ι → ℝ, (diagonal r *ᵥ u) ⬝ᵥ (diagonal r *ᵥ u) ≤ y * (u ⬝ᵥ u) := by
    intro u
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mulVec_diagonal]
    have := mul_le_mul_of_nonneg_right (hr i) (mul_self_nonneg (u i))
    nlinarith
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine (key _).trans ?_
  refine le_of_mul_le_mul_left ?_ hy
  calc y * (y * ((X *ᵥ (diagonal r *ᵥ w)) ⬝ᵥ (X *ᵥ (diagonal r *ᵥ w))))
      = y ^ 2 * ((X *ᵥ (diagonal r *ᵥ w)) ⬝ᵥ (X *ᵥ (diagonal r *ᵥ w))) := by ring
    _ ≤ _ := hX _
    _ ≤ _ := key w

end Res

/-- The determinant of the coupling. -/
noncomputable def md (a b : ι → ℝ) (X : Matrix ι ι ℝ) : ℝ := (1 + diagonal a * X * diagonal b * Xᵀ).det

theorem sand_eq (r : ι → ℝ) (X : Matrix ι ι ℝ) :
    (diagonal r * X * diagonal r) * (diagonal r * X * diagonal r)ᵀ =
      diagonal r * (X * diagonal (fun i => r i * r i) * Xᵀ) * diagonal r := by
  rw [← diagonal_mul_diagonal, transpose_mul, transpose_mul, diagonal_transpose]
  simp only [Matrix.mul_assoc]

theorem md_sqrt (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (Z : Matrix ι ι ℝ) :
    (1 + diagonal a * Z).det = (1 + diagonal (fun i => √(a i)) * Z * diagonal (fun i => √(a i))).det := by
  have : diagonal a = diagonal (fun i => √(a i)) * diagonal (fun i => √(a i)) := by
    rw [diagonal_mul_diagonal]
    congr 1; funext i; exact (Real.mul_self_sqrt (ha i)).symm
  rw [this, Matrix.mul_assoc, det_one_add_mul_comm]

theorem md_U (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (X : Matrix ι ι ℝ) :
    md a a X = (1 + (diagonal (fun i => √(a i)) * X * diagonal (fun i => √(a i))) *
      (diagonal (fun i => √(a i)) * X * diagonal (fun i => √(a i)))ᵀ).det := by
  rw [sand_eq]
  have : (fun i => √(a i) * √(a i)) = a := funext fun i => Real.mul_self_sqrt (ha i)
  rw [this, ← md_sqrt a ha]
  simp only [md, Matrix.mul_assoc]

theorem md_pos (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (X : Matrix ι ι ℝ) : 0 < md a a X := by
  rw [md_U a ha]; exact (pd_one_add _).det_pos

theorem det_mono_diag (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {Z Z' : Matrix ι ι ℝ} (hZ : Z.PosSemidef)
    (hZ' : (Z' - Z).PosSemidef) : (1 + diagonal a * Z).det ≤ (1 + diagonal a * Z').det := by
  rw [md_sqrt a ha, md_sqrt a ha Z']
  set D := diagonal (fun i => √(a i)) with hD
  have hDh : Dᴴ = D := by rw [tr_eq_transpose, hD, diagonal_transpose]
  have h1 : (D * Z * D).PosSemidef := by
    have := hZ.mul_mul_conjTranspose_same D
    rwa [hDh] at this
  have h2 : (D * (Z' - Z) * D).PosSemidef := by
    have := hZ'.mul_mul_conjTranspose_same D
    rwa [hDh] at this
  have h3 : 1 + D * Z' * D = (1 + D * Z * D) + D * (Z' - Z) * D := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [h3]
  exact det_mono (PosDef.one.add_posSemidef h1) h2

theorem md_mono (a k : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hak : ∀ i, a i ≤ k i) (X : Matrix ι ι ℝ) :
    md a a X ≤ md k k X := by
  have hk : ∀ i, 0 ≤ k i := fun i => (ha i).trans (hak i)
  have psd : ∀ (d : ι → ℝ), (∀ i, 0 ≤ d i) → ∀ Y : Matrix ι ι ℝ, (Y * diagonal d * Yᵀ).PosSemidef := by
    intro d hd Y
    have := (PosSemidef.diagonal (n := ι) (d := d) hd).mul_mul_conjTranspose_same Y
    rwa [tr_eq_transpose] at this
  have step : ∀ (b : ι → ℝ), (∀ i, 0 ≤ b i) → ∀ Y : Matrix ι ι ℝ, md b a Y ≤ md b k Y := by
    intro b hb Y
    have e : ∀ d : ι → ℝ, md b d Y = (1 + diagonal b * (Y * diagonal d * Yᵀ)).det := fun d => by
      simp only [md, Matrix.mul_assoc]
    rw [e, e]
    refine det_mono_diag b hb (psd a ha Y) ?_
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    exact psd _ (fun i => sub_nonneg.2 (hak i)) Y
  have swap : ∀ (b d : ι → ℝ), md b d X = md d b Xᵀ := by
    intro b d
    unfold md
    rw [transpose_transpose, Matrix.mul_assoc (diagonal b * X), det_one_add_mul_comm]
    simp only [Matrix.mul_assoc]
  calc md a a X ≤ md a k X := step a ha X
    _ = md k a Xᵀ := swap a k
    _ ≤ md k k Xᵀ := step k hk Xᵀ
    _ = md k k X := (swap k k).symm

theorem block_ld (s : ℝ) (hs : 0 < s) (A B : Matrix ι ι ℝ) (G c : ι → ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B)
    (hG : ∀ i, G i = 1 ∨ G i = -1) (hoA : ∀ i j, G i * A i j = -(A i j * G j))
    (hoB : ∀ i j, G i * B i j = -(B i j * G j)) :
    let PA := √s • (1 : Matrix ι ι ℝ) + A * diagonal G
    let PB := √s • (1 : Matrix ι ι ℝ) + B * diagonal G
    let N := 1 + diagonal c * PA⁻¹ * diagonal c * (PB⁻¹)ᵀ
    ld s (fromBlocks A (diagonal fun i => c i * G i) (diagonal fun i => c i * G i) B) =
      2 * Real.log |PA.det * PB.det * N.det| ∧ N.det ≠ 0 := by
  intro PA PB N
  have hy : 0 < √s := Real.sqrt_pos.2 hs
  have hGG : ∀ i, G i * G i = 1 := fun i => by rcases hG i with h | h <;> rw [h] <;> norm_num
  have hQ : (√s • (1 : Matrix ι ι ℝ) - B * diagonal G) = PBᵀ := by
    simp only [PB, transpose_add, transpose_smul, transpose_one, anti_T hB hoB, sub_eq_add_neg]
  have hPA : PA.det ≠ 0 := det_res_ne (anti_T hA hoA) hy
  have hPB : PB.det ≠ 0 := det_res_ne (anti_T hB hoB) hy
  set C := diagonal fun i => c i * G i with hC
  set H := fromBlocks A C C B with hHdef
  set Γ := fromBlocks (diagonal G) 0 0 (diagonal fun i => -G i) with hΓdef
  have hH : Hᵀ = H := by rw [hHdef, fromBlocks_transpose, hA, hB, hC, diagonal_transpose]
  have hΓ : Γᵀ = Γ := by
    rw [hΓdef, fromBlocks_transpose, diagonal_transpose, diagonal_transpose, transpose_zero]
  have hΓ2 : Γ * Γ = 1 := by
    rw [hΓdef, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, diagonal_mul_diagonal, neg_mul_neg, hGG,
      diagonal_one, fromBlocks_one]
  have hCG : C * diagonal (fun i => -G i) = -diagonal c := by
    rw [hC, diagonal_mul_diagonal, diagonal_neg]
    congr 1; funext i
    linear_combination (-(c i)) * hGG i
  have hCG' : C * diagonal G = diagonal c := by
    rw [hC, diagonal_mul_diagonal]
    congr 1; funext i
    linear_combination (c i) * hGG i
  have hBG : B * diagonal (fun i => -G i) = -(B * diagonal G) := by
    rw [← Matrix.mul_neg, diagonal_neg]
  have hHΓ : H * Γ = fromBlocks (A * diagonal G) (-diagonal c) (diagonal c) (-(B * diagonal G)) := by
    rw [hHdef, hΓdef, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, hCG, hCG', hBG]
  have hanti : Γ * H = -(H * Γ) := by
    have : Γ * H = (H * Γ)ᵀ := by rw [transpose_mul, hH, hΓ]
    rw [this, hHΓ, fromBlocks_transpose, fromBlocks_neg, transpose_neg, transpose_neg, diagonal_transpose,
      anti_T hA hoA, anti_T hB hoB]
    simp only [neg_neg]
  have h := ld_sq s hs H Γ hH hΓ hΓ2 hanti
  have hblock : √s • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) + H * Γ =
      fromBlocks PA (-diagonal c) (diagonal c) PBᵀ := by
    rw [hHΓ, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add, ← hQ]
    simp only [smul_zero, zero_add, PA, sub_eq_add_neg]
  have hdet : (fromBlocks PA (-diagonal c) (diagonal c) PBᵀ).det = PA.det * PB.det * N.det := by
    let : Invertible PA := PA.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hPA)
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    have hQu : IsUnit PBᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.2 hPB
    have e : PBᵀ - diagonal c * PA⁻¹ * -diagonal c = N * PBᵀ := by
      simp only [N]
      rw [transpose_nonsing_inv, Matrix.mul_neg, sub_neg_eq_add, add_mul, one_mul,
        Matrix.mul_assoc _ PBᵀ⁻¹, nonsing_inv_mul _ hQu, mul_one]
    rw [e, det_mul, det_transpose]
    ring
  rw [hblock, hdet] at h
  exact ⟨h.1, right_ne_zero_of_mul h.2⟩

theorem refPos : RefPos := by
  intro ι _ _ A B G c k s hAh hBh hG hoA hoB hs
  have hA : Aᵀ = A := by rw [← tr_eq_transpose]; exact hAh
  have hB : Bᵀ = B := by rw [← tr_eq_transpose]; exact hBh
  have hy : 0 < √s := Real.sqrt_pos.2 hs
  set PA := √s • (1 : Matrix ι ι ℝ) + A * diagonal G with hPAd
  set PB := √s • (1 : Matrix ι ι ℝ) + B * diagonal G with hPBd
  set X := PA⁻¹ with hX
  set Y := PB⁻¹ with hY
  have hPA : PA.det ≠ 0 := det_res_ne (anti_T hA hoA) hy
  have hPB : PB.det ≠ 0 := det_res_ne (anti_T hB hoB) hy
  have main := block_ld s hs A B G c hA hB hG hoA hoB
  simp only [← hPAd, ← hPBd, ← hX, ← hY] at main
  have dbl : ∀ (M : Matrix ι ι ℝ), Mᵀ = M → (∀ i j, G i * M i j = -(M i j * G j)) → ∀ d : ι → ℝ,
      let P := √s • (1 : Matrix ι ι ℝ) + M * diagonal G
      0 < md d d P⁻¹ → P.det ≠ 0 → ld s (fromBlocks M (diagonal fun i => d i * G i) (diagonal fun i => d i * G i) M) =
        4 * Real.log |P.det| + 2 * Real.log (md d d P⁻¹) := by
    intro M hM hoM d P hpos hP
    have h := (block_ld s hs M M G d hM hM hG hoM hoM).1
    change ld s _ = 2 * Real.log |P.det * P.det * md d d P⁻¹| at h
    rw [h, abs_mul, abs_mul, Real.log_mul (by positivity) (abs_pos.2 hpos.ne').ne',
      Real.log_mul (abs_pos.2 hP).ne' (abs_pos.2 hP).ne', abs_of_pos hpos]
    ring
  -- the common part
  have gen : ∀ σ : ι → ℝ, (∀ i, σ i * σ i = 1) → ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → (∀ i, c i = σ i * a i) →
      let r := fun i => √(a i)
      let U := diagonal r * X * diagonal r
      let V := diagonal σ * (diagonal r * Y * diagonal r) * diagonal σ
      let t := ((1 + U * Uᵀ)⁻¹ * ((U - V) * (1 + Vᵀ * V)⁻¹ * (U - V)ᵀ)).trace
      2 * ld s (fromBlocks A (diagonal fun i => c i * G i) (diagonal fun i => c i * G i) B) + 2 * t ≤
        4 * Real.log |PA.det| + 4 * Real.log |PB.det| + 2 * Real.log (md a a X) + 2 * Real.log (md a a Y) ∧
      0 ≤ t := by
    intro σ hσ a ha hca r U V t
    have hσσ : diagonal σ * diagonal σ = (1 : Matrix ι ι ℝ) := by
      rw [diagonal_mul_diagonal]; simp only [hσ, diagonal_one]
    have hrr : diagonal r * diagonal r = diagonal a := by
      rw [diagonal_mul_diagonal]; congr 1; funext i; exact Real.mul_self_sqrt (ha i)
    have hcd : diagonal c = diagonal r * diagonal σ * diagonal r := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext i
      rw [hca i, mul_right_comm, Real.mul_self_sqrt (ha i), mul_comm]
    have hVT : Vᵀ = diagonal σ * (diagonal r * Yᵀ * diagonal r) * diagonal σ := by
      simp only [V, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    have hN : (1 + diagonal c * X * diagonal c * Yᵀ).det = (1 + U * Vᵀ).det := by
      have e1 : diagonal c * X * diagonal c * Yᵀ =
          diagonal r * (diagonal σ * diagonal r * X * diagonal r * diagonal σ * diagonal r * Yᵀ) := by
        rw [hcd]; simp only [Matrix.mul_assoc]
      have e2 : (diagonal σ * diagonal r * X * diagonal r * diagonal σ * diagonal r * Yᵀ) * diagonal r =
          diagonal σ * (diagonal r * X * diagonal r * diagonal σ * diagonal r * Yᵀ * diagonal r) := by
        simp only [Matrix.mul_assoc]
      have e3 : (diagonal r * X * diagonal r * diagonal σ * diagonal r * Yᵀ * diagonal r) * diagonal σ = U * Vᵀ := by
        rw [hVT]; simp only [U, Matrix.mul_assoc]
      rw [e1, det_one_add_mul_comm, e2, det_one_add_mul_comm, e3]
    have hSV : (1 + V * Vᵀ).det = md a a Y := by
      have e1 : V * Vᵀ = diagonal σ * ((diagonal r * Y * diagonal r) * (diagonal r * Y * diagonal r)ᵀ * diagonal σ) := by
        have : (diagonal r * Y * diagonal r)ᵀ = diagonal r * Yᵀ * diagonal r := by
          simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
        rw [hVT, this]
        simp only [V, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (diagonal σ) (diagonal σ), hσσ, one_mul]
      rw [e1, det_one_add_mul_comm, Matrix.mul_assoc, hσσ, mul_one, md_U a ha]
    have hSU : (1 + U * Uᵀ).det = md a a X := (md_U a ha X).symm
    have hNne : (1 + U * Vᵀ).det ≠ 0 := hN ▸ main.2
    have h := core U V hNne
    refine ⟨?_, h.2⟩
    have h1 := h.1
    rw [hSU, hSV] at h1
    rw [main.1, hN, abs_mul, abs_mul,
      Real.log_mul (mul_pos (abs_pos.2 hPA) (abs_pos.2 hPB)).ne' (abs_pos.2 hNne).ne',
      Real.log_mul (abs_pos.2 hPA).ne' (abs_pos.2 hPB).ne']
    simp only [t]
    linarith
  constructor
  · intro hck
    set σ : ι → ℝ := fun i => if c i < 0 then -1 else 1 with hσd
    have hσ : ∀ i, σ i * σ i = 1 := fun i => by simp only [hσd]; split_ifs <;> norm_num
    have hca : ∀ i, c i = σ i * |c i| := fun i => by
      simp only [hσd]; split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (not_lt.1 h), one_mul]
    have h := gen σ hσ (fun i => |c i|) (fun i => abs_nonneg _) hca
    have hk : ∀ i, 0 ≤ k i := fun i => (abs_nonneg _).trans (hck i)
    have m1 := md_mono _ k (fun i => abs_nonneg (c i)) hck X
    have m2 := md_mono _ k (fun i => abs_nonneg (c i)) hck Y
    have p1 := md_pos _ (fun i => abs_nonneg (c i)) X
    have p2 := md_pos _ (fun i => abs_nonneg (c i)) Y
    have l1 := Real.log_le_log p1 m1
    have l2 := Real.log_le_log p2 m2
    have eA := dbl A hA hoA k (md_pos k hk X) hPA
    have eB := dbl B hB hoB (fun i => -k i) (by
      have : md (fun i => -k i) (fun i => -k i) Y = md k k Y := by
        simp only [md, ← diagonal_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [← hPBd, ← hY, this]; exact md_pos k hk Y) hPB
    have en : md (fun i => -k i) (fun i => -k i) Y = md k k Y := by
      simp only [md, ← diagonal_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp only [← hPAd, ← hPBd, ← hX, ← hY, en, neg_mul] at eA eB
    rw [eA, eB]
    linarith [h.1, h.2]
  · intro hc0 hcs
    have h := gen (fun _ => 1) (fun _ => one_mul 1) c hc0 (fun i => (one_mul _).symm)
    simp only [diagonal_one, one_mul, mul_one] at h
    set r := fun i => √(c i) with hr
    set U := diagonal r * X * diagonal r with hU
    set V := diagonal r * Y * diagonal r with hV
    have hcy : ∀ i, r i ^ 2 ≤ √s := fun i => by
      rw [hr]; simp only [Real.sq_sqrt (hc0 i)]
      exact Real.le_sqrt_of_sq_le (hcs i)
    have cont : ∀ (M : Matrix ι ι ℝ), Mᵀ = M → (∀ i j, G i * M i j = -(M i j * G j)) →
        let Z := diagonal r * (√s • (1 : Matrix ι ι ℝ) + M * diagonal G)⁻¹ * diagonal r
        Contr Z ∧ Contr Zᵀ := by
      intro M hM hoM Z
      have hK := anti_T hM hoM
      refine ⟨contr_sand hy (res_bound hK hy) hcy, ?_⟩
      have e : Zᵀ = diagonal r * (√s • (1 : Matrix ι ι ℝ) + -(M * diagonal G))⁻¹ * diagonal r := by
        simp only [Z, transpose_mul, diagonal_transpose, transpose_nonsing_inv, transpose_add, transpose_smul,
          transpose_one, hK, Matrix.mul_assoc]
      rw [e]
      exact contr_sand hy (res_bound (by rw [transpose_neg, hK]) hy) hcy
    have cA := cont A hA hoA
    have cB := cont B hB hoB
    simp only [← hPAd, ← hPBd, ← hX, ← hY, ← hU, ← hV] at cA cB
    have hfr := frob U V cA.1 cA.2 cB.1 cB.2
    have ent : ∑ i, ∑ j, c i * c j * (s * ((s • (1 : Matrix ι ι ℝ) + A * A)⁻¹ i j -
        (s • (1 : Matrix ι ι ℝ) + B * B)⁻¹ i j) ^ 2) ≤ ∑ i, ∑ j, (U i j - V i j) ^ 2 := by
      have hGG : ∀ i, G i * G i = 1 := fun i => by rcases hG i with h | h <;> rw [h] <;> norm_num
      have res : ∀ (M : Matrix ι ι ℝ), Mᵀ = M → (∀ i j, G i * M i j = -(M i j * G j)) → ∀ i j,
          let R := (s • (1 : Matrix ι ι ℝ) + M * M)⁻¹
          (G i = G j → (√s • (1 : Matrix ι ι ℝ) + M * diagonal G)⁻¹ i j = √s * R i j) ∧
          (G i ≠ G j → R i j = 0) := by
        intro M hM hoM i j R
        have hMM : (s • (1 : Matrix ι ι ℝ) + M * M).PosDef := by
          refine (PosDef.one.smul hs).add_posSemidef ?_
          have := posSemidef_self_mul_conjTranspose M
          rwa [tr_eq_transpose, hM] at this
        have hu : IsUnit (s • (1 : Matrix ι ι ℝ) + M * M).det := isUnit_iff_ne_zero.2 hMM.det_pos.ne'
        set D := diagonal G with hD
        have hDD : D * D = 1 := by rw [hD, diagonal_mul_diagonal]; simp only [hGG, diagonal_one]
        have hDM : D * M = -(M * D) := by
          ext a b; rw [hD, Matrix.neg_apply, diagonal_mul, mul_diagonal]; exact hoM a b
        have hsq : M * D * (M * D) = -(M * M) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hDM, Matrix.neg_mul, Matrix.mul_assoc M D D, hDD, mul_one,
            Matrix.mul_neg]
        have hX' : (√s • (1 : Matrix ι ι ℝ) + M * D)⁻¹ = (√s • (1 : Matrix ι ι ℝ) - M * D) * R := by
          refine inv_eq_right_inv ?_
          have : (√s • (1 : Matrix ι ι ℝ) + M * D) * (√s • (1 : Matrix ι ι ℝ) - M * D) =
              s • (1 : Matrix ι ι ℝ) + M * M := by
            simp only [Matrix.add_mul, Matrix.mul_sub, hsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
              Matrix.mul_one, smul_add, smul_smul, Real.mul_self_sqrt hs.le]
            abel
          rw [← Matrix.mul_assoc, this, mul_nonsing_inv _ hu]
        have hcomm : ∀ a b, G a ≠ G b → R a b = 0 := by
          intro a b hab
          have h1 : D * (s • (1 : Matrix ι ι ℝ) + M * M) * D = s • (1 : Matrix ι ι ℝ) + M * M := by
            have h2 : D * (M * M) * D = M * M := by
              rw [← Matrix.mul_assoc D, hDM, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc M D M, hDM,
                Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Matrix.mul_assoc, hDD, mul_one]
            rw [mul_add, add_mul, h2, mul_smul_comm, smul_mul_assoc, mul_one, hDD]
          have h3 : D * R * D = R := by
            have hDi : D⁻¹ = D := inv_eq_right_inv hDD
            have := congrArg (·⁻¹) h1
            simp only [Matrix.mul_inv_rev, hDi] at this
            simpa only [R, Matrix.mul_assoc] using this
          have h4 := congrFun (congrFun h3 a) b
          rw [hD, mul_diagonal, diagonal_mul] at h4
          have h5 : G a * G b = -1 := by
            rcases hG a with p | p <;> rcases hG b with q | q <;> rw [p, q] at hab ⊢ <;>
              first | exact absurd rfl hab | norm_num
          have h6 : G a * R a b * G b = -R a b := by linear_combination (R a b) * h5
          rw [h6] at h4
          linarith
        refine ⟨fun hij => ?_, hcomm i j⟩
        rw [hX', Matrix.sub_mul, Matrix.sub_apply, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
        have : (M * D * R) i j = 0 := by
          rw [mul_apply]
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases hl : G l = G j
          · have hil : G i = G l := hij.trans hl.symm
            have h0 : M i l = 0 := by
              have h1 := hoM i l
              rw [hil] at h1
              have h2 : G l * M i l = 0 := by linarith
              exact (mul_eq_zero.1 h2).resolve_left fun h => by simpa [h] using hGG l
            rw [hD, mul_diagonal, h0, zero_mul, zero_mul]
          · rw [hcomm l j hl, mul_zero]
        rw [this, sub_zero]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have eUV : (U i j - V i j) ^ 2 = c i * c j * (X i j - Y i j) ^ 2 := by
        have : U i j - V i j = r i * r j * (X i j - Y i j) := by
          rw [hU, hV, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul]; ring
        rw [this, mul_pow, mul_pow, hr]
        simp only [Real.sq_sqrt (hc0 i), Real.sq_sqrt (hc0 j)]
      rw [eUV]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hc0 i) (hc0 j))
      have rA := res A hA hoA i j
      have rB := res B hB hoB i j
      simp only [← hPAd, ← hPBd, ← hX, ← hY] at rA rB
      by_cases hij : G i = G j
      · rw [rA.1 hij, rB.1 hij, ← mul_sub, mul_pow, Real.sq_sqrt hs.le]
      · rw [rA.2 hij, rB.2 hij, sub_self, zero_pow two_ne_zero, mul_zero]
        exact sq_nonneg _
    have eA := dbl A hA hoA c (md_pos c hc0 X) hPA
    have eB := dbl B hB hoB (fun i => -c i) (by
      have : md (fun i => -c i) (fun i => -c i) Y = md c c Y := by
        simp only [md, ← diagonal_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [← hPBd, ← hY, this]; exact md_pos c hc0 Y) hPB
    have en : md (fun i => -c i) (fun i => -c i) Y = md c c Y := by
      simp only [md, ← diagonal_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp only [← hPAd, ← hPBd, ← hX, ← hY, en, neg_mul] at eA eB
    rw [eA, eB]
    linarith [h.1]

theorem resMoment : ResMoment := by
  intro Λ η hΛ hη
  set Z := max 1 (max (Λ ^ 2) (8 * (Λ ^ 4 + Λ ^ 6) / η)) with hZ
  have hZ1 : 1 ≤ Z := le_max_left _ _
  have hZ2 : Λ ^ 2 ≤ Z := le_trans (le_max_left _ _) (le_max_right _ _)
  have hZ3 : 8 * (Λ ^ 4 + Λ ^ 6) / η ≤ Z := le_trans (le_max_right _ _) (le_max_right _ _)
  have hZ0 : 0 < Z := lt_of_lt_of_le one_pos hZ1
  have hY2 : √Z ^ 2 = Z := Real.sq_sqrt hZ0.le
  refine ⟨√Z, min (η ^ 2 / (4 * (5 * Z) ^ 3)) (η ^ 2 / (4 * (5 * Z) ^ 5)), ?_, ?_, ?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le hZ2
  · exact Real.le_sqrt_of_sq_le (by rwa [one_pow])
  · exact lt_min (by positivity) (by positivity)
  intro ι _ _ A B hAh hBh hrA hrB i j hcase s hs1 hs2
  rw [hY2] at hs1 hs2
  have hs : 0 < s := lt_of_lt_of_le hZ0 hs1
  have expand : ∀ M : Matrix ι ι ℝ, M.IsHermitian → (∀ a, ∑ b, |M a b| ≤ Λ) →
      (s • (1 : Matrix ι ι ℝ) + M * M)⁻¹ i j = (1 : Matrix ι ι ℝ) i j / s - (M * M) i j / s ^ 2 +
        (M * M * (M * M)) i j / s ^ 3 -
        (M * M * (M * M) * (M * M) * (s • (1 : Matrix ι ι ℝ) + M * M)⁻¹) i j / s ^ 3 ∧
      |(M * M * (M * M)) i j| ≤ Λ ^ 4 ∧
      |(M * M * (M * M) * (M * M) * (s • (1 : Matrix ι ι ℝ) + M * M)⁻¹) i j| ≤ Λ ^ 6 / s := by
    intro M hMh hr
    have hM : Mᵀ = M := by rw [← tr_eq_transpose]; exact hMh
    set Q := M * M with hQ
    set R := (s • (1 : Matrix ι ι ℝ) + Q)⁻¹ with hR
    have hQpsd : Q.PosSemidef := by
      have := posSemidef_self_mul_conjTranspose M
      rwa [tr_eq_transpose, hM] at this
    have hu : IsUnit (s • (1 : Matrix ι ι ℝ) + Q).det :=
      isUnit_iff_ne_zero.2 ((PosDef.one.smul hs).add_posSemidef hQpsd).det_pos.ne'
    have hinv : (s • (1 : Matrix ι ι ℝ) + Q) * R = 1 := mul_nonsing_inv _ hu
    have hRe : R = s⁻¹ • (1 : Matrix ι ι ℝ) - s⁻¹ • (Q * R) := by
      rw [← smul_sub]
      have : 1 - Q * R = s • R := by
        rw [← hinv, add_mul, smul_mul_assoc, one_mul, add_sub_cancel_right]
      rw [this, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    have step : ∀ P : Matrix ι ι ℝ, P * R = s⁻¹ • P - s⁻¹ • (P * Q * R) := by
      intro P
      conv_lhs => rw [hRe]
      rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← Matrix.mul_assoc P Q R]
    have hexp : R = s⁻¹ • (1 : Matrix ι ι ℝ) - (s ^ 2)⁻¹ • Q + (s ^ 3)⁻¹ • (Q * Q) -
        (s ^ 3)⁻¹ • (Q * Q * Q * R) := by
      have e1 := step 1
      rw [one_mul, one_mul] at e1
      have e2 := step Q
      have e3 := step (Q * Q)
      calc R = s⁻¹ • (1 : Matrix ι ι ℝ) - s⁻¹ • (Q * R) := e1
        _ = s⁻¹ • (1 : Matrix ι ι ℝ) - s⁻¹ • (s⁻¹ • Q - s⁻¹ • (s⁻¹ • (Q * Q) - s⁻¹ • (Q * Q * Q * R))) := by
          rw [← e3, ← e2]
        _ = _ := by
          simp only [smul_sub, smul_smul, pow_succ, pow_zero, one_mul, _root_.mul_inv, _root_.mul_assoc]
          abel
    have hrow : ∀ (P P' : Matrix ι ι ℝ) (p q : ℝ), 0 ≤ q → (∀ a, ∑ b, |P a b| ≤ p) → (∀ a, ∑ b, |P' a b| ≤ q) →
        ∀ a, ∑ b, |(P * P') a b| ≤ p * q := by
      intro P P' p q hq hP hP' a
      calc ∑ b, |(P * P') a b| ≤ ∑ b, ∑ l, |P a l| * |P' l b| := Finset.sum_le_sum fun b _ => by
            rw [mul_apply]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            simp only [abs_mul]
        _ = ∑ l, |P a l| * ∑ b, |P' l b| := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
        _ ≤ ∑ l, |P a l| * q := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hP' l) (abs_nonneg _)
        _ = (∑ l, |P a l|) * q := by rw [Finset.sum_mul]
        _ ≤ p * q := mul_le_mul_of_nonneg_right (hP a) hq
    have hQr := hrow M M Λ Λ hΛ.le hr hr
    have hQ2 := hrow Q Q _ _ (mul_nonneg hΛ.le hΛ.le) hQr hQr
    have hQ3 := hrow (Q * Q) Q _ _ (mul_nonneg hΛ.le hΛ.le) hQ2 hQr
    have single : ∀ (f : ι → ℝ) (b : ι), |f b| ≤ ∑ l, |f l| := fun f b =>
      Finset.single_le_sum (f := fun l => |f l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
    have hRb : ∀ a, |R a j| ≤ s⁻¹ := by
      intro a
      set v : ι → ℝ := fun l => R l j with hv
      set e : ι → ℝ := Pi.single j 1 with he
      have hev : s • v + Q *ᵥ v = e := by
        funext l
        have h1 := congrFun (congrFun hinv l) j
        rw [add_mul, smul_mul_assoc, one_mul] at h1
        rw [he, Pi.add_apply, Pi.smul_apply, Pi.single_apply, ← one_apply]
        exact h1
      have h1 : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by
        have := hQpsd.dotProduct_mulVec_nonneg v
        rwa [star_trivial] at this
      have h2 := congrArg (fun w => v ⬝ᵥ w) hev
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h2
      have h3 : v ⬝ᵥ e = v j := by rw [he, dotProduct_single, mul_one]
      have h4 : ∀ b, v b * v b ≤ v ⬝ᵥ v := fun b =>
        Finset.single_le_sum (f := fun l => v l * v l) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ b)
      have h5 : s * (v ⬝ᵥ v) ≤ v j := by linarith
      have h6 : s * v j ≤ 1 := by
        rcases le_or_gt (v j) 0 with h | h
        · nlinarith
        · have := mul_le_mul_of_nonneg_left (h4 j) hs.le
          have h7 : (s * v j) * v j ≤ 1 * v j := by nlinarith
          exact le_of_mul_le_mul_right h7 h
      have h8 : 0 ≤ v j := le_trans (mul_nonneg hs.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)) h5
      have h9 : s * (v a * v a) ≤ v j := le_trans (mul_le_mul_of_nonneg_left (h4 a) hs.le) h5
      change |v a| ≤ s⁻¹
      have h10 : (s * |v a|) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, sq_abs]; nlinarith
      have h11 := abs_le_of_sq_le_sq' h10 zero_le_one
      rw [inv_eq_one_div, le_div_iff₀' hs]
      exact h11.2
    refine ⟨?_, ?_, ?_⟩
    · have := congrFun (congrFun hexp i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]; ring
    · refine (single (fun b => (Q * Q) i b) j).trans ((hQ2 i).trans (le_of_eq (by ring)))
    · rw [mul_apply, div_eq_mul_inv]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l, |(Q * Q * Q) i l * R l j| ≤ ∑ l, |(Q * Q * Q) i l| * s⁻¹ := Finset.sum_le_sum fun l _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hRb l) (abs_nonneg _)
        _ = (∑ l, |(Q * Q * Q) i l|) * s⁻¹ := by rw [Finset.sum_mul]
        _ ≤ Λ ^ 6 * s⁻¹ := mul_le_mul_of_nonneg_right ((hQ3 i).trans (le_of_eq (by ring)))
            (inv_nonneg.2 hs.le)
  obtain ⟨eA, bA, tA⟩ := expand A hAh hrA
  obtain ⟨eB, bB, tB⟩ := expand B hBh hrB
  set D := (s • (1 : Matrix ι ι ℝ) + A * A)⁻¹ i j - (s • (1 : Matrix ι ι ℝ) + B * B)⁻¹ i j with hD
  set t := (A * A * (A * A) * (A * A) * (s • (1 : Matrix ι ι ℝ) + A * A)⁻¹) i j -
    (B * B * (B * B) * (B * B) * (s • (1 : Matrix ι ι ℝ) + B * B)⁻¹) i j with ht
  set q := (A * A) i j - (B * B) i j with hq
  set f := (A * A * (A * A)) i j - (B * B * (B * B)) i j with hf
  have hDe : D * s ^ 3 = -(q * s) + f - t := by
    rw [hD, eA, eB, hq, hf, ht]
    field_simp
    ring
  have htb : |t| * s ≤ 2 * Λ ^ 6 := by
    have h1 : |t| ≤ Λ ^ 6 / s + Λ ^ 6 / s := (abs_sub _ _).trans (add_le_add tA tB)
    have h2 := mul_le_mul_of_nonneg_right h1 hs.le
    have h3 : (Λ ^ 6 / s + Λ ^ 6 / s) * s = 2 * Λ ^ 6 := by field_simp; ring
    linarith
  have hfb : |f| ≤ 2 * Λ ^ 4 := (abs_sub _ _).trans (by linarith)
  have hbig : 8 * (Λ ^ 4 + Λ ^ 6) ≤ η * s := by
    have := (div_le_iff₀ hη).1 (hZ3.trans hs1)
    linarith
  have hs1' : 1 ≤ s := hZ1.trans hs1
  have hΛ4 : 0 ≤ Λ ^ 4 := by positivity
  have hΛ6 : 0 ≤ Λ ^ 6 := by positivity
  have concl : ∀ n : ℕ, η / 2 ≤ |D| * s ^ (n + 1) → η ^ 2 / (4 * (5 * Z) ^ (2 * n + 1)) ≤ s * D ^ 2 := by
    intro n h
    have h1 : (η / 2) ^ 2 ≤ (|D| * s ^ (n + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have h2 : (|D| * s ^ (n + 1)) ^ 2 = s * D ^ 2 * s ^ (2 * n + 1) := by
      rw [mul_pow, sq_abs]; ring
    have h3 : s ^ (2 * n + 1) ≤ (5 * Z) ^ (2 * n + 1) := pow_le_pow_left₀ hs.le hs2 _
    have h4 : s * D ^ 2 * s ^ (2 * n + 1) ≤ s * D ^ 2 * (5 * Z) ^ (2 * n + 1) :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hs.le (sq_nonneg _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rcases hcase with h1 | ⟨h0, h2⟩
  · refine (min_le_left _ _).trans (concl 1 ?_)
    have key : |D| * s ^ 2 * s = |-(q * s) + f - t| * 1 := by
      rw [← hDe, abs_mul, abs_of_pos (pow_pos hs 3)]; ring
    have h3 : |q| * s - |f| - |t| ≤ |-(q * s) + f - t| := by
      have e : |-(q * s)| = |q| * s := by rw [abs_neg, abs_mul, abs_of_pos hs]
      have := abs_sub_abs_le_abs_sub (-(q * s)) (t - f)
      rw [e, show -(q * s) - (t - f) = -(q * s) + f - t by ring] at this
      have := abs_sub t f
      linarith
    have h4 : η * s ≤ |q| * s := mul_le_mul_of_nonneg_right h1 hs.le
    have h5 : |t| ≤ 2 * Λ ^ 6 := le_trans (le_mul_of_one_le_right (abs_nonneg _) hs1') htb
    have h6 : η / 2 * s ≤ |D| * s ^ (1 + 1) * s := by
      norm_num only
      rw [key]; linarith only [h3, h4, h5, hfb, hbig, hΛ4, hΛ6]
    exact le_of_mul_le_mul_right h6 hs
  · refine (min_le_right _ _).trans (concl 2 ?_)
    have hq0 : q = 0 := by rw [hq, h0, sub_self]
    have key : |D| * s ^ 3 = |f - t| := by
      have : D * s ^ 3 = f - t := by rw [hDe, hq0]; ring
      rw [← this, abs_mul, abs_of_pos (pow_pos hs 3)]
    have h3 : |f| - |t| ≤ |f - t| := abs_sub_abs_le_abs_sub _ _
    have h4 : |t| ≤ η / 2 := by
      have : |t| * s ≤ η / 2 * s := htb.trans (by linarith only [hbig, hΛ4, hΛ6])
      exact le_of_mul_le_mul_right this hs
    change η / 2 ≤ |D| * s ^ 3
    have h5 : η ≤ |f| := h2
    linarith only [h5, h3, h4, key]

end Gr.GrRefl

end

section

namespace Gr.GrBlock
open Gr Matrix

/-! ## Matrix of a bond weight -/

def Hm {P Q : ℕ} (w : ZMod P × ZMod Q → Fin 3 → ℝ) : Matrix (TA P Q) (TA P Q) ℝ := Matrix.of fun a b =>
  ∑ d : Fin 3, ((if a.2 = false ∧ b.2 = true ∧ b.1 = nb d a.1 then w a.1 d else 0) +
    (if a.2 = true ∧ b.2 = false ∧ a.1 = nb d b.1 then w b.1 d else 0))

theorem Tor_Hm (P Q : ℕ) (t : Fld) : Tor P Q t = Hm (fun p d => t (cel p) d) := rfl

variable {P Q : ℕ}

theorem Hm_ft (w : ZMod P × ZMod Q → Fin 3 → ℝ) (p q : ZMod P × ZMod Q) :
    Hm w (p, false) (q, true) = ∑ d : Fin 3, if q = nb d p then w p d else 0 := by
  simp [Hm]

theorem Hm_symm (w : ZMod P × ZMod Q → Fin 3 → ℝ) (a b : TA P Q) : Hm w a b = Hm w b a := by
  simp only [Hm, of_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [add_comm]
  congr 1 <;> · congr 1; rw [and_left_comm]

theorem Hm_same (w : ZMod P × ZMod Q → Fin 3 → ℝ) (a b : TA P Q) (h : a.2 = b.2) : Hm w a b = 0 := by
  simp only [Hm, of_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [h]
  cases b.2 <;> simp

theorem Hm_congr (w w' : ZMod P × ZMod Q → Fin 3 → ℝ) (a b : TA P Q)
    (h1 : ∀ p d, a = (p, false) → b = (nb d p, true) → w p d = w' p d)
    (h2 : ∀ p d, b = (p, false) → a = (nb d p, true) → w p d = w' p d) : Hm w a b = Hm w' a b := by
  simp only [Hm, of_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  · refine ite_congr rfl (fun h => ?_) fun _ => rfl
    exact h1 _ _ (Prod.ext rfl h.1) (Prod.ext h.2.2 h.2.1)
  · refine ite_congr rfl (fun h => ?_) fun _ => rfl
    exact h2 _ _ (Prod.ext rfl h.2.1) (Prod.ext h.2.2 h.1)

/-! ## The torus of the ring -/

variable {N : ℕ} [NeZero N]

abbrev Cl (N : ℕ) := ZMod (2 * N) × ZMod N

def pr (N : ℕ) : ZMod (2 * N) →+* ZMod N := ZMod.castHom (dvd_mul_left N 2) (ZMod N)
def thc (p : Cl N) : Cl N := (-p.1, p.2 - pr N p.1)
def shc (p : Cl N) : Cl N := (p.1 + (N : ZMod (2 * N)), p.2)
def Th (a : TA (2 * N) N) : TA (2 * N) N := (thc a.1, !a.2)
def sh (a : TA (2 * N) N) : TA (2 * N) N := (shc a.1, a.2)
def hat (i : HI N) : TA (2 * N) N := (((((N + i.1.1.val + cond i.2 0 1 : ℕ)) : ZMod (2 * N)), i.1.2), i.2)
def sg (d : Fin 3) : Fin 3 := Equiv.swap 1 2 d

theorem pr_N : pr N (N : ZMod (2 * N)) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

theorem two_N : (N : ZMod (2 * N)) + N = 0 := by
  have h : ((N + N : ℕ) : ZMod (2 * N)) = 0 := by
    rw [← two_mul]
    exact ZMod.natCast_self _
  rwa [Nat.cast_add] at h

theorem neg_N : -(N : ZMod (2 * N)) = N := neg_eq_of_add_eq_zero_left two_N

theorem thc_thc (p : Cl N) : thc (thc p) = p := by
  ext <;> simp [thc]

theorem thc_inj {p q : Cl N} (h : thc p = thc q) : p = q := by
  rw [← thc_thc p, h, thc_thc]

theorem thc_shc (p : Cl N) : thc (shc p) = shc (thc p) := by
  refine Prod.ext ?_ ?_
  · change -(p.1 + (N : ZMod (2 * N))) = -p.1 + N
    rw [neg_add, neg_N]
  · change p.2 - pr N (p.1 + (N : ZMod (2 * N))) = p.2 - pr N p.1
    rw [map_add, pr_N, add_zero]

theorem Th_sh (a : TA (2 * N) N) : Th (sh a) = sh (Th a) := by
  simp only [Th, sh, thc_shc]

theorem Th_Th (a : TA (2 * N) N) : Th (Th a) = a := by
  simp [Th, thc_thc]

theorem sh_sh (a : TA (2 * N) N) : sh (sh a) = a := by
  simp only [sh, shc, add_assoc, two_N, add_zero]

theorem nb_shc (d : Fin 3) (p : Cl N) : nb d (shc p) = shc (nb d p) := by
  unfold nb shc
  split_ifs <;> simp [sub_add_eq_add_sub]

theorem nb_refl (d : Fin 3) (p : Cl N) : nb d (thc (nb (sg d) p)) = thc p := by
  fin_cases d
  · rfl
  · change nb 1 (thc (nb 2 p)) = thc p
    simp only [nb, thc, if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide),
      if_neg (show (1 : Fin 3) ≠ 0 by decide), if_true, map_sub, map_one, Prod.mk.injEq]
    constructor <;> ring
  · change nb 2 (thc (nb 1 p)) = thc p
    simp only [nb, thc, if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide),
      if_neg (show (1 : Fin 3) ≠ 0 by decide), if_true, map_sub, map_one, Prod.mk.injEq]
    constructor <;> ring

theorem sg_sg (d : Fin 3) : sg (sg d) = d := Equiv.swap_apply_self _ _ _

theorem Hm_sh (w : Cl N → Fin 3 → ℝ) (a b : TA (2 * N) N) :
    Hm w (sh a) (sh b) = Hm (fun p d => w (shc p) d) a b := by
  have inj : ∀ p q : Cl N, shc p = shc q ↔ p = q := fun p q => by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    simp only [shc, Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  simp only [Hm, of_apply, sh, nb_shc, inj]

theorem Hm_Th_ft (w : Cl N → Fin 3 → ℝ) (p q : Cl N) :
    Hm w (Th (p, false)) (Th (q, true)) = Hm (fun p d => w (thc (nb d p)) (sg d)) (p, false) (q, true) := by
  change Hm w (thc p, true) (thc q, false) = _
  rw [Hm_symm, Hm_ft, Hm_ft]
  refine Fintype.sum_equiv (Equiv.swap 1 2) _ _ fun d => ?_
  change _ = if q = nb (sg d) p then w (thc (nb (sg d) p)) (sg (sg d)) else 0
  have key : thc p = nb d (thc q) ↔ q = nb (sg d) p := by
    constructor
    · intro h
      rw [← nb_refl d p] at h
      exact (thc_inj (nb_inj d h)).symm
    · intro h
      rw [h, nb_refl]
  by_cases h : q = nb (sg d) p
  · rw [if_pos h, if_pos (key.2 h), sg_sg, ← h]
  · rw [if_neg h, if_neg (mt key.1 h)]

theorem Hm_Th (w : Cl N → Fin 3 → ℝ) (a b : TA (2 * N) N) :
    Hm w (Th a) (Th b) = Hm (fun p d => w (thc (nb d p)) (sg d)) a b := by
  obtain ⟨p, s⟩ := a
  obtain ⟨q, s'⟩ := b
  cases s <;> cases s'
  · rw [Hm_same, Hm_same] <;> rfl
  · exact Hm_Th_ft w p q
  · rw [Hm_symm, Hm_Th_ft, Hm_symm]
  · rw [Hm_same, Hm_same] <;> rfl

/-! ## Columns -/

theorem col_lt (p : ZMod (2 * N)) : p.val < 2 * N := ZMod.val_lt p

theorem val_N : (N : ZMod (2 * N)).val = N := by
  have := NeZero.ne N
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem val_eq_N {p : ZMod (2 * N)} : p.val = N ↔ p = N :=
  ⟨fun h => ZMod.val_injective _ (by rw [h, val_N]), fun h => by rw [h, val_N]⟩

theorem val_neg' (a : ZMod (2 * N)) : (-a).val = if a.val = 0 then 0 else 2 * N - a.val := by
  rw [ZMod.neg_val]
  simp only [ZMod.val_eq_zero]

theorem val_one' (h : 2 ≤ N) : (1 : ZMod (2 * N)).val = 1 := by
  have : Fact (1 < 2 * N) := ⟨by omega⟩
  exact ZMod.val_one _

theorem val_sub1 (h : 2 ≤ N) (a : ZMod (2 * N)) : (a - 1).val = if a.val = 0 then 2 * N - 1 else a.val - 1 := by
  have h1 := val_one' h
  split_ifs with h0
  · rw [ZMod.val_eq_zero] at h0
    rw [h0, zero_sub, val_neg', h1, if_neg one_ne_zero]
  · rw [ZMod.val_sub (by omega), h1]

theorem hat_col (i : HI N) : (hat i).1.1.val =
    if i.2 = true then N + i.1.1.val else if i.1.1.val + 1 = N then 0 else N + i.1.1.val + 1 := by
  have hj := i.1.1.isLt
  obtain ⟨⟨j, h⟩, s⟩ := i
  cases s
  · change ((N + j.val + 1 : ℕ) : ZMod (2 * N)).val = _
    rw [ZMod.val_natCast]
    simp only [Bool.false_eq_true, if_false]
    split_ifs with h1
    · rw [show N + j.val + 1 = 2 * N by omega, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by dsimp only at hj; omega)
  · change ((N + j.val + 0 : ℕ) : ZMod (2 * N)).val = _
    rw [ZMod.val_natCast]
    simp only [if_true]
    exact Nat.mod_eq_of_lt (by dsimp only at hj; omega)

theorem hat_F (i : HI N) (h : i.2 = false) : (hat i).1.1.val = 0 ∨ N < (hat i).1.1.val := by
  rw [hat_col, h]
  simp only [Bool.false_eq_true, if_false]
  split_ifs <;> omega

theorem hat_T (i : HI N) (h : i.2 = true) : N ≤ (hat i).1.1.val := by
  rw [hat_col, if_pos h]
  omega

theorem Th_F (i : HI N) (h : i.2 = true) : 1 ≤ (Th (hat i)).1.1.val ∧ (Th (hat i)).1.1.val ≤ N := by
  have h1 := hat_T i h
  have h2 := col_lt (hat i).1.1
  change 1 ≤ (-(hat i).1.1).val ∧ (-(hat i).1.1).val ≤ N
  have := NeZero.ne N
  rw [val_neg', if_neg (by omega)]
  omega

theorem Th_T (i : HI N) (h : i.2 = false) : (Th (hat i)).1.1.val < N := by
  have h1 := hat_F i h
  have h2 := col_lt (hat i).1.1
  change (-(hat i).1.1).val < N
  have := NeZero.ne N
  rw [val_neg']
  split_ifs <;> omega

theorem hat_snd (i : HI N) : (hat i).2 = i.2 := rfl

theorem hat_inj : Function.Injective (hat (N := N)) := by
  rintro ⟨⟨j, h⟩, s⟩ ⟨⟨j', h'⟩, s'⟩ e
  simp only [hat, Prod.mk.injEq] at e
  obtain ⟨⟨e1, rfl⟩, rfl⟩ := e
  replace e1 := (ZMod.natCast_eq_natCast_iff _ _ _).1 e1
  have e2 := Nat.ModEq.add_left_cancel' N (Nat.ModEq.add_right_cancel' _ e1)
  have : j.val = j'.val := Nat.ModEq.eq_of_lt_of_lt e2 (by omega) (by omega)
  obtain rfl := Fin.ext this
  rfl

theorem hat_ne_Th (i j : HI N) : hat i ≠ Th (hat j) := by
  intro e
  have e2 : i.2 = !j.2 := congrArg Prod.snd e
  have e1 : (hat i).1.1.val = (Th (hat j)).1.1.val := by rw [e]
  cases hi : i.2
  · have hj : j.2 = true := by simpa [hi] using e2
    have a := hat_F i hi
    have b := Th_F j hj
    omega
  · have hj : j.2 = false := by simpa [hi] using e2
    have a := hat_T i hi
    have b := Th_T j hj
    omega

/-! ## The equivalences -/

theorem base_bij : Function.Bijective (Sum.elim (hat (N := N)) (fun i => Th (hat i))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨Function.Injective.sumElim hat_inj (fun i j h => hat_inj ?_) hat_ne_Th, ?_⟩
  · rw [← Th_Th (hat i), h, Th_Th]
  · simp [ZMod.card]
    ring

noncomputable def e0 : HI N ⊕ HI N ≃ TA (2 * N) N := Equiv.ofBijective _ base_bij

def shE : TA (2 * N) N ≃ TA (2 * N) N := ⟨sh, sh, sh_sh, sh_sh⟩

noncomputable def e2 : HI N ⊕ HI N ≃ TA (2 * N) N := (Equiv.sumComm _ _).trans (e0.trans shE)

theorem e0_l (i : HI N) : e0 (Sum.inl i) = hat i := rfl
theorem e0_r (i : HI N) : e0 (Sum.inr i) = Th (hat i) := rfl
theorem e2_l (i : HI N) : e2 (Sum.inl i) = sh (Th (hat i)) := rfl
theorem e2_r (i : HI N) : e2 (Sum.inr i) = sh (hat i) := rfl

/-! ## The fields -/

def gf (t : Fld) (p : Cl N) (d : Fin 3) : ℝ := t (cel p) d

theorem per_eq (L : ℕ) (t : Fld) (hL : L ∣ N) (ht : IsPeriodic L t) (x y : Fin 2 → ℤ) (d : Fin 3)
    (h : ∀ i, (x i : ZMod N) = y i) : t x d = t y d := by
  have key : ∀ i, (L : ℤ) ∣ x i - y i := fun i =>
    (Int.natCast_dvd_natCast.2 hL).trans ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h i).symm)
  obtain ⟨q0, h0⟩ := key 0
  obtain ⟨q1, h1⟩ := key 1
  have P : ∀ i : Fin 2, Function.Periodic (fun x => t x d) (Pi.single i (L : ℤ)) := fun i x => ht x d i
  have e : x = y + q0 • Pi.single (0 : Fin 2) (L : ℤ) + q1 • Pi.single (1 : Fin 2) (L : ℤ) := by
    funext i
    fin_cases i
    · simp [mul_comm q0, ← h0]
    · simp [mul_comm q1, ← h1]
  rw [e]
  exact ((P 1).zsmul q1 _).trans ((P 0).zsmul q0 _)

theorem gf_of (L : ℕ) (t : Fld) (hL : L ∣ N) (ht : IsPeriodic L t) (x : Fin 2 → ℤ) (p : Cl N) (d : Fin 3)
    (h0 : (x 0 : ZMod N) = pr N p.1 - p.2) (h1 : (x 1 : ZMod N) = p.2) : t x d = gf t p d := by
  refine per_eq L t hL ht _ _ _ fun i => ?_
  have hp : ((p.1.val : ℕ) : ZMod N) = pr N p.1 := by
    rw [pr, ZMod.castHom_apply, ZMod.natCast_val]
  fin_cases i
  · change (x 0 : ZMod N) = (((p.1.val : ℤ) - p.2.val : ℤ) : ZMod N)
    rw [h0]
    push_cast
    rw [hp, ZMod.natCast_zmod_val]
  · change (x 1 : ZMod N) = (((p.2.val : ℤ)) : ZMod N)
    rw [h1]
    push_cast
    rw [ZMod.natCast_zmod_val]

theorem cel_cast (p : Cl N) : ((cel p 0 : ℤ) : ZMod N) = pr N p.1 - p.2 ∧ ((cel p 1 : ℤ) : ZMod N) = p.2 := by
  have hp : ((p.1.val : ℕ) : ZMod N) = pr N p.1 := by
    rw [pr, ZMod.castHom_apply, ZMod.natCast_val]
  constructor
  · change ((((p.1.val : ℤ) - p.2.val : ℤ)) : ZMod N) = _
    push_cast
    rw [hp, ZMod.natCast_zmod_val]
  · change ((((p.2.val : ℤ))) : ZMod N) = _
    push_cast
    rw [ZMod.natCast_zmod_val]

theorem cel_mod (p : Cl N) : (cel p 0 + cel p 1) % (2 * N : ℤ) = (p.1.val : ℤ) := by
  have h : cel p 0 + cel p 1 = (p.1.val : ℤ) := by
    change ((p.1.val : ℤ) - p.2.val) + (p.2.val : ℤ) = _
    ring
  have := col_lt p.1
  rw [h, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast this)]

noncomputable def T0 (t : Fld) (p : Cl N) (d : Fin 3) : ℝ := twist N t (cel p) d
noncomputable def T1 (K : ℝ → ℝ) (t : Fld) (p : Cl N) (d : Fin 3) : ℝ := twist N (fold N K t) (cel p) d

theorem T0_eq (t : Fld) (p : Cl N) (d : Fin 3) :
    T0 t p d = if d = 0 ∧ p.1.val = N then -gf t p d else gf t p d := by
  unfold T0 twist gf
  rw [cel_mod]
  simp only [Nat.cast_inj]

theorem T0_plain (t : Fld) (p : Cl N) (d : Fin 3) (h : d = 0 → p.1.val ≠ N) : T0 t p d = gf t p d := by
  rw [T0_eq, if_neg fun c => h c.1 c.2]

theorem T1_zero (L : ℕ) (K : ℝ → ℝ) (t : Fld) (hL : L ∣ N) (ht : IsPeriodic L t) (p : Cl N) :
    T1 K t p 0 = if p.1.val = 0 then K (gf t p 0) else if p.1.val = N then -K (gf t p 0)
      else if p.1.val < N then gf t (thc p) 0 else gf t p 0 := by
  have hr : t (refl (cel p)) 0 = gf t (thc p) 0 := by
    refine gf_of L t hL ht _ _ _ ?_ ?_
    · change (((-(cel p 1)) : ℤ) : ZMod N) = pr N (-p.1) - (p.2 - pr N p.1)
      rw [Int.cast_neg, (cel_cast p).2, map_neg]
      ring
    · change (((-(cel p 0)) : ℤ) : ZMod N) = p.2 - pr N p.1
      rw [Int.cast_neg, (cel_cast p).1]
      ring
  have hN := NeZero.ne N
  unfold T1 twist fold
  simp only [true_and, if_true, cel_mod, Nat.cast_inj, Nat.cast_lt, Nat.cast_eq_zero, hr]
  change _ = if p.1.val = 0 then K (t (cel p) 0) else if p.1.val = N then -K (t (cel p) 0)
      else if p.1.val < N then gf t (thc p) 0 else t (cel p) 0
  by_cases h0 : p.1.val = 0
  · rw [if_neg (show p.1.val ≠ N by omega), if_pos (Or.inl h0), if_pos h0]
  · by_cases h1 : p.1.val = N
    · rw [if_pos h1, if_pos (Or.inr h1), if_neg h0, if_pos h1]
    · rw [if_neg h1, if_neg (not_or.2 ⟨h0, h1⟩), if_neg h0, if_neg h1]

theorem T1_nz (L : ℕ) (K : ℝ → ℝ) (t : Fld) (hL : L ∣ N) (ht : IsPeriodic L t) (p : Cl N) (d : Fin 3) (hd : d ≠ 0) :
    T1 K t p d = if 1 ≤ p.1.val ∧ p.1.val ≤ N then gf t (thc (nb d p)) (sg d) else gf t p d := by
  have h1 : t (refl (cel p) + ![0, 1]) 2 = gf t (thc (nb 1 p)) 2 := by
    refine gf_of L t hL ht _ _ _ ?_ ?_
    · change (((-(cel p 1) + 0) : ℤ) : ZMod N) = pr N (-(p.1 - 1)) - (p.2 - pr N (p.1 - 1))
      rw [add_zero, Int.cast_neg, (cel_cast p).2, map_neg]
      ring
    · change (((-(cel p 0) + 1) : ℤ) : ZMod N) = p.2 - pr N (p.1 - 1)
      rw [Int.cast_add, Int.cast_neg, (cel_cast p).1, map_sub, map_one, Int.cast_one]
      ring
  have h2 : t (refl (cel p) + ![1, 0]) 1 = gf t (thc (nb 2 p)) 1 := by
    refine gf_of L t hL ht _ _ _ ?_ ?_
    · change (((-(cel p 1) + 1) : ℤ) : ZMod N) = pr N (-(p.1 - 1)) - (p.2 - 1 - pr N (p.1 - 1))
      rw [Int.cast_add, Int.cast_neg, (cel_cast p).2, map_neg, Int.cast_one]
      ring
    · change (((-(cel p 0) + 0) : ℤ) : ZMod N) = p.2 - 1 - pr N (p.1 - 1)
      rw [add_zero, Int.cast_neg, (cel_cast p).1, map_sub, map_one]
      ring
  unfold T1 twist fold
  rw [if_neg fun c => hd c.1, if_neg hd, cel_mod]
  simp only [Nat.cast_le, Nat.one_le_cast]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  fin_cases d
  · exact absurd rfl hd
  · exact h1
  · exact h2

theorem sg_nz (d : Fin 3) (hd : d ≠ 0) : sg d ≠ 0 := by
  revert d
  unfold sg
  decide

theorem T1_refl (L : ℕ) (K : ℝ → ℝ) (t : Fld) (hN : 2 ≤ N) (hL : L ∣ N) (ht : IsPeriodic L t) (p : Cl N) (d : Fin 3) :
    T1 K t (thc (nb d p)) (sg d) = T1 K t p d := by
  have hlt := col_lt p.1
  by_cases hd : d = 0
  · subst hd
    change T1 K t (thc p) 0 = T1 K t p 0
    have hc : (thc p).1.val = if p.1.val = 0 then 0 else 2 * N - p.1.val := val_neg' _
    by_cases h : p.1.val = 0 ∨ p.1.val = N
    · have e : thc p = p := by
        rcases h with h | h
        · rw [ZMod.val_eq_zero] at h
          refine Prod.ext ?_ ?_
          · change -p.1 = p.1
            rw [h, neg_zero]
          · change p.2 - pr N p.1 = p.2
            rw [h, map_zero, sub_zero]
        · rw [val_eq_N] at h
          refine Prod.ext ?_ ?_
          · change -p.1 = p.1
            rw [h, neg_N]
          · change p.2 - pr N p.1 = p.2
            rw [h, pr_N, sub_zero]
      rw [e]
    · have h0 : p.1.val ≠ 0 := fun c => h (Or.inl c)
      have h1 : p.1.val ≠ N := fun c => h (Or.inr c)
      rw [if_neg h0] at hc
      rw [T1_zero L K t hL ht, T1_zero L K t hL ht, hc, thc_thc, if_neg (show 2 * N - p.1.val ≠ 0 by omega),
        if_neg (show 2 * N - p.1.val ≠ N by omega), if_neg h0, if_neg h1]
      by_cases h2 : p.1.val < N
      · rw [if_neg (show ¬ 2 * N - p.1.val < N by omega), if_pos h2]
      · rw [if_pos (show 2 * N - p.1.val < N by omega), if_neg h2]
  · have hc : (thc (nb d p)).1.val = (-(p.1 - 1)).val := by
      have : (nb d p).1 = p.1 - 1 := by
        unfold nb
        rw [if_neg hd]
        split_ifs <;> rfl
      change (-(nb d p).1).val = _
      rw [this]
    have back : thc (nb (sg d) (thc (nb d p))) = p := by
      have := nb_refl (sg d) p
      rw [sg_sg] at this
      rw [this, thc_thc]
    have flip : (1 ≤ (thc (nb d p)).1.val ∧ (thc (nb d p)).1.val ≤ N) ↔ ¬ (1 ≤ p.1.val ∧ p.1.val ≤ N) := by
      rw [hc, val_neg', val_sub1 hN]
      split_ifs <;> omega
    rw [T1_nz L K t hL ht _ _ (sg_nz d hd), T1_nz L K t hL ht _ _ hd, back, sg_sg]
    by_cases h : 1 ≤ p.1.val ∧ p.1.val ≤ N
    · rw [if_neg (fun c => flip.1 c h), if_pos h]
    · rw [if_pos (flip.2 h), if_neg h]

theorem H1_Th (L : ℕ) (K : ℝ → ℝ) (t : Fld) (hN : 2 ≤ N) (hL : L ∣ N) (ht : IsPeriodic L t) (a b : TA (2 * N) N) :
    Hm (T1 K t) (Th a) (Th b) = Hm (T1 K t) a b := by
  rw [Hm_Th]
  congr 1
  congr 1
  funext p d
  exact T1_refl L K t hN hL ht p d

theorem nb_col (hN : 2 ≤ N) (d : Fin 3) (p : Cl N) :
    (nb d p).1.val = if d = 0 then p.1.val else if p.1.val = 0 then 2 * N - 1 else p.1.val - 1 := by
  split_ifs with h h'
  · subst h
    rfl
  all_goals
    have : (nb d p).1 = p.1 - 1 := by
      unfold nb
      rw [if_neg h]
      split_ifs <;> rfl
    rw [this, val_sub1 hN]
    simp [h']

/-- On the half of hat the folded field agrees with the twisted one. -/
theorem H1_hat (L : ℕ) (K : ℝ → ℝ) (t : Fld) (hN : 2 ≤ N) (hL : L ∣ N) (ht : IsPeriodic L t) (i j : HI N) :
    Hm (T1 K t) (hat i) (hat j) = Hm (T0 t) (hat i) (hat j) := by
  have key : ∀ (a b : HI N) (p : Cl N) (d : Fin 3), hat a = (p, false) → hat b = (nb d p, true) → T1 K t p d = T0 t p d := by
    intro a b p d ha hb
    have hlt := col_lt p.1
    have A := hat_F a (by rw [← hat_snd, ha])
    have B := hat_T b (by rw [← hat_snd, hb])
    rw [ha] at A
    rw [hb] at B
    dsimp only at A B
    rw [nb_col hN] at B
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl] at B
      rw [T1_zero L K t hL ht, T0_plain t p 0 (fun _ => by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    · rw [if_neg hd] at B
      rw [T1_nz L K t hL ht p d hd, T0_plain t p d (fun c => absurd c hd), if_neg]
      split_ifs at B <;> omega
  exact Hm_congr _ _ _ _ (fun p d => key i j p d) (fun p d => key j i p d)

theorem gf_shc (L : ℕ) (t : Fld) (hL : L ∣ N) (ht : IsPeriodic L t) (p : Cl N) (d : Fin 3) :
    gf t (shc p) d = gf t p d := by
  refine gf_of L t hL ht _ _ _ ?_ ?_
  · rw [(cel_cast (shc p)).1]
    change pr N (p.1 + (N : ZMod (2 * N))) - p.2 = _
    rw [map_add, pr_N, add_zero]
  · rw [(cel_cast (shc p)).2]
    rfl

theorem col_shc (p : Cl N) : (shc p).1.val = if p.1.val < N then p.1.val + N else p.1.val - N := by
  have hlt := col_lt p.1
  change (p.1 + (N : ZMod (2 * N))).val = _
  rw [ZMod.val_add, val_N]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- On the other half the shifted folded field agrees with the twisted one. -/
theorem H1_sh (L : ℕ) (K : ℝ → ℝ) (t : Fld) (hN : 2 ≤ N) (hL : L ∣ N) (ht : IsPeriodic L t) (i j : HI N) :
    Hm (T1 K t) (sh (Th (hat i))) (sh (Th (hat j))) = Hm (T0 t) (Th (hat i)) (Th (hat j)) := by
  rw [Hm_sh]
  have key : ∀ (a b : HI N) (p : Cl N) (d : Fin 3), Th (hat a) = (p, false) → Th (hat b) = (nb d p, true) →
      T1 K t (shc p) d = T0 t p d := by
    intro a b p d ha hb
    have hlt := col_lt p.1
    have A := Th_F a (by
      have := congrArg Prod.snd ha
      simpa [Th, hat_snd] using this)
    have B := Th_T b (by
      have := congrArg Prod.snd hb
      simpa [Th, hat_snd] using this)
    rw [ha] at A
    rw [hb] at B
    dsimp only at A B
    rw [nb_col hN] at B
    have hs := col_shc p
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl] at B
      rw [if_pos B] at hs
      rw [T1_zero L K t hL ht, T0_plain t p 0 (fun _ => by omega), hs, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), gf_shc L t hL ht]
    · rw [T1_nz L K t hL ht _ d hd, T0_plain t p d (fun c => absurd c hd), if_neg, gf_shc L t hL ht]
      split_ifs at hs <;> omega
  exact Hm_congr _ _ _ _ (fun p d => key i j p d) (fun p d => key j i p d)

/-! ## The cut bonds -/

def Cut (i : HI N) : Prop := (hat i).1.1.val = 0 ∨ (hat i).1.1.val = N

instance (i : HI N) : Decidable (Cut i) := inferInstanceAs (Decidable (_ ∨ _))

theorem thc_cut (p : Cl N) (h : p.1.val = 0 ∨ p.1.val = N) : thc p = p := by
  rcases h with h | h
  · rw [ZMod.val_eq_zero] at h
    refine Prod.ext ?_ ?_
    · change -p.1 = p.1
      rw [h, neg_zero]
    · change p.2 - pr N p.1 = p.2
      rw [h, map_zero, sub_zero]
  · rw [val_eq_N] at h
    refine Prod.ext ?_ ?_
    · change -p.1 = p.1
      rw [h, neg_N]
    · change p.2 - pr N p.1 = p.2
      rw [h, pr_N, sub_zero]

theorem cross (hN : 2 ≤ N) (w : Cl N → Fin 3 → ℝ) (i j : HI N) :
    Hm w (hat i) (Th (hat j)) = if i = j ∧ Cut i then w (hat i).1 0 else 0 := by
  by_cases hs : i.2 = j.2
  swap
  · rw [if_neg (fun c => hs (by rw [c.1])), Hm_same]
    change i.2 = !j.2
    revert hs
    cases i.2 <;> cases j.2 <;> simp
  have hlt := col_lt (hat i).1.1
  cases hi : i.2
  · have hj : j.2 = false := hs ▸ hi
    have A := hat_F i hi
    have B := Th_T j hj
    have ea : hat i = ((hat i).1, false) := Prod.ext rfl hi
    have eb : Th (hat j) = ((Th (hat j)).1, true) := Prod.ext rfl (by simp [Th, hat_snd, hj])
    have z : ∀ d : Fin 3, d ≠ 0 → (Th (hat j)).1 ≠ nb d (hat i).1 := by
      intro d hd e
      have := congrArg (fun p : Cl N => p.1.val) e
      simp only [nb_col hN, if_neg hd] at this
      split_ifs at this <;> omega
    rw [ea, eb, Hm_ft, Fin.sum_univ_three, if_neg (z 1 (by decide)), if_neg (z 2 (by decide)), add_zero, add_zero]
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    change (Th (hat j)).1 = (hat i).1 ↔ i = j ∧ Cut i
    constructor
    · intro e
      have c : (hat i).1.1.val = 0 ∨ (hat i).1.1.val = N := by
        rw [e] at B
        omega
      refine ⟨hat_inj (Prod.ext ?_ hs), c⟩
      change thc (hat j).1 = (hat i).1 at e
      rw [← thc_cut _ c] at e
      exact (thc_inj e).symm
    · rintro ⟨rfl, c⟩
      exact thc_cut _ c
  · have hj : j.2 = true := hs ▸ hi
    have B := hat_T i hi
    have A := Th_F j hj
    have ea : hat i = ((hat i).1, true) := Prod.ext rfl hi
    have eb : Th (hat j) = ((Th (hat j)).1, false) := Prod.ext rfl (by simp [Th, hat_snd, hj])
    have z : ∀ d : Fin 3, d ≠ 0 → (hat i).1 ≠ nb d (Th (hat j)).1 := by
      intro d hd e
      have := congrArg (fun p : Cl N => p.1.val) e
      simp only [nb_col hN, if_neg hd] at this
      split_ifs at this <;> omega
    rw [ea, eb, Hm_symm, Hm_ft, Fin.sum_univ_three, if_neg (z 1 (by decide)), if_neg (z 2 (by decide)), add_zero, add_zero]
    change (if (hat i).1 = (Th (hat j)).1 then w (Th (hat j)).1 0 else 0) = _
    have iff : (hat i).1 = (Th (hat j)).1 ↔ i = j ∧ Cut i := by
      constructor
      · intro e
        have c : (hat i).1.1.val = 0 ∨ (hat i).1.1.val = N := by
          rw [← e] at A
          omega
        refine ⟨hat_inj (Prod.ext ?_ hs), c⟩
        change (hat i).1 = thc (hat j).1 at e
        rw [← thc_cut _ c] at e
        exact thc_inj e
      · rintro ⟨rfl, c⟩
        exact (thc_cut _ c).symm
    by_cases h : (hat i).1 = (Th (hat j)).1
    · rw [if_pos h, if_pos (iff.1 h), h]
    · rw [if_neg h, if_neg (mt iff.2 h)]

/-! ## Moments of a matrix with the boundary row structure -/

theorem sum_two {β : Type} [Fintype β] [DecidableEq β] (x y : β) (a c : ℝ) (f : β → ℝ) :
    ∑ l, ((if l = x then a else 0) + (if l = y then c else 0)) * f l = a * f x + c * f y := by
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem moments {M : Matrix (HI N) (HI N) ℝ} (hM : ∀ i j, M i j = M j i) (hN : 3 ≤ N)
    (b n m : ZMod N → HI N) (hb : Function.Injective b) (hn : Function.Injective n) (hm : Function.Injective m)
    (hmb : ∀ h j, m h ≠ b j)
    (α γ w : ZMod N → ℝ)
    (row : ∀ h l, M (b h) l = (if l = n h then α h else 0) + (if l = n (h - 1) then γ h else 0))
    (row' : ∀ h l, (∀ j, l ≠ b j) → M (n h) l = if l = m h then w h else 0) :
    (∀ h, (M * M) (b h) (b h) = α h ^ 2 + γ h ^ 2) ∧
    (∀ h, (M * M) (b h) (b (h + 1)) = α h * γ (h + 1)) ∧
    (∀ h j, j ≠ h → j ≠ h + 1 → h ≠ j + 1 → (M * M) (b h) (b j) = 0) ∧
    (∀ h, (M * M * (M * M)) (b h) (b (h + 1)) =
      ∑ j, (M * M) (b h) (b j) * (M * M) (b j) (b (h + 1)) + α h * w h ^ 2 * γ (h + 1)) := by
  have : Fact (2 < N) := ⟨by omega⟩
  have : Fact (1 < N) := ⟨by omega⟩
  have h1 : ∀ h : ZMod N, h + 1 ≠ h := fun h c => one_ne_zero (add_left_cancel (c.trans (add_zero h).symm))
  have h2 : ∀ h : ZMod N, h - 1 ≠ h := fun h c => h1 (h - 1) (by rw [sub_add_cancel, c])
  have h3 : ∀ h : ZMod N, h - 1 ≠ h + 1 := fun h c => by
    have e : (2 : ZMod N) = 0 := by linear_combination -c
    have e' : ((2 : ℕ) : ZMod N) = 0 := by exact_mod_cast e
    rw [ZMod.natCast_eq_zero_iff] at e'
    have := Nat.le_of_dvd (by omega) e'
    omega
  have two : ∀ h l, (M * M) (b h) l = α h * M (n h) l + γ h * M (n (h - 1)) l := by
    intro h l
    rw [mul_apply]
    simp only [row]
    exact sum_two _ _ _ _ fun k => M k l
  have nbj : ∀ h j, (M * M) (b h) (b j) =
      α h * ((if h = j then α j else 0) + (if h = j - 1 then γ j else 0)) +
      γ h * ((if h - 1 = j then α j else 0) + (if h - 1 = j - 1 then γ j else 0)) := by
    intro h j
    rw [two, hM (n h), hM (n (h - 1)), row, row]
    simp only [hn.eq_iff]
  refine ⟨fun h => ?_, fun h => ?_, fun h j a c d => ?_, fun h => ?_⟩
  · rw [nbj, if_pos rfl, if_neg (h2 h).symm, if_neg (h2 h), if_pos rfl]
    ring
  · rw [nbj, if_neg (h1 h).symm, if_pos (add_sub_cancel_right h 1).symm, if_neg (h3 h),
      if_neg (show h - 1 ≠ h + 1 - 1 by rw [add_sub_cancel_right]; exact h2 h)]
    ring
  · rw [nbj, if_neg a.symm, if_neg (fun e : h = j - 1 => c (by rw [e, sub_add_cancel])),
      if_neg (fun e : h - 1 = j => d (by rw [← e, sub_add_cancel])),
      if_neg (fun e : h - 1 = j - 1 => a (sub_left_injective e).symm)]
    ring
  · have sym2 : ∀ i j, (M * M) i j = (M * M) j i := by
      intro i j
      rw [mul_apply, mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [hM i k, hM k j, mul_comm]
    rw [mul_apply]
    set S := Finset.univ.image b with hS
    rw [← Finset.sum_add_sum_compl S, hS, Finset.sum_image fun x _ y _ e => hb e]
    congr 1
    have out : ∀ l ∈ (Finset.univ.image b)ᶜ, ∀ h, (M * M) (b h) l =
        (if l = m h then α h * w h else 0) + (if l = m (h - 1) then γ h * w (h - 1) else 0) := by
      intro l hl k
      have hl' : ∀ j, l ≠ b j := fun j e => by
        simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hl
        exact hl j e.symm
      rw [two, row' _ _ hl', row' _ _ hl']
      simp only [mul_ite, mul_zero]
    have mem : ∀ k, m k ∈ (Finset.univ.image b)ᶜ := fun k => by
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j e => hmb k j e.symm
    rw [Finset.sum_eq_single (m h)]
    · rw [sym2 (m h), out _ (mem h), out _ (mem h)]
      simp only [hm.eq_iff, add_sub_cancel_right, if_true]
      rw [if_neg (h2 h).symm, if_neg (h1 h).symm]
      ring
    · intro l hl ne
      rw [sym2 l, out l hl, out l hl]
      simp only [add_sub_cancel_right]
      rw [if_neg ne, zero_add]
      by_cases e : l = m (h - 1)
      · rw [if_pos e, if_neg (show l ≠ m (h + 1) from fun c => h3 h (hm (e.symm.trans c))), if_neg ne]
        ring
      · rw [if_neg e, zero_mul]
    · exact fun c => absurd (mem h) c

/-! ## Assembly -/

theorem foldBlock : FoldBlock := by
  intro N L _ t K hN3 hL ht
  have hN : 2 ≤ N := by omega
  have : Fact (1 < N) := ⟨by omega⟩
  let A : Matrix (HI N) (HI N) ℝ := (Hm (T0 t)).submatrix hat hat
  let B : Matrix (HI N) (HI N) ℝ := (Hm (T0 t)).submatrix (fun i => Th (hat i)) (fun i => Th (hat i))
  let G : HI N → ℝ := fun i => if i.2 = true then -1 else 1
  let c : HI N → ℝ := fun i => if Cut i then gf t (hat i).1 0 else 0
  let k : HI N → ℝ := fun i => if Cut i then K (gf t (hat i).1 0) else 0
  have hsymA : ∀ i j, A i j = A j i := fun i j => Hm_symm _ _ _
  have hsymB : ∀ i j, B i j = B j i := fun i j => Hm_symm _ _ _
  have G2 : ∀ (i j : HI N), i.2 ≠ j.2 → G i = -G j := by
    intro i j h
    revert h
    simp only [G]
    cases i.2 <;> cases j.2 <;> simp
  have cut0 : ∀ i, Cut i → T0 t (hat i).1 0 = c i * G i := by
    intro i h
    have hN0 := NeZero.ne N
    simp only [c, G, if_pos h]
    rw [T0_eq]
    cases hi : i.2
    · have := hat_F i hi
      have h' : (hat i).1.1.val = 0 ∨ (hat i).1.1.val = N := h
      rw [if_neg (by omega), if_neg Bool.false_ne_true, mul_one]
    · have := hat_T i hi
      have h' : (hat i).1.1.val = 0 ∨ (hat i).1.1.val = N := h
      rw [if_pos ⟨rfl, by omega⟩, if_pos rfl, mul_neg_one]
  have cut1 : ∀ i, Cut i → T1 K t (hat i).1 0 = k i * G i := by
    intro i h
    have hN0 := NeZero.ne N
    have h' : (hat i).1.1.val = 0 ∨ (hat i).1.1.val = N := h
    simp only [k, G, if_pos h]
    rw [T1_zero L K t hL ht]
    cases hi : i.2
    · have := hat_F i hi
      have e : (hat i).1.1.val = 0 := by omega
      rw [if_pos e, if_neg Bool.false_ne_true, mul_one]
    · have := hat_T i hi
      have e : (hat i).1.1.val = N := by omega
      rw [if_neg (by omega), if_pos e, if_pos rfl, mul_neg_one]
  have cut2 : ∀ i, Cut i → T1 K t (shc (hat i).1) 0 = -(k i * G i) := by
    intro i h
    have hN0 := NeZero.ne N
    have h' : (hat i).1.1.val = 0 ∨ (hat i).1.1.val = N := h
    have hs := col_shc (hat i).1
    simp only [k, G, if_pos h]
    rw [T1_zero L K t hL ht, gf_shc L t hL ht]
    cases hi : i.2
    · have := hat_F i hi
      have e : (hat i).1.1.val = 0 := by omega
      rw [if_pos (by omega)] at hs
      rw [if_neg (by omega), if_pos (by omega), if_neg Bool.false_ne_true, mul_one]
    · have := hat_T i hi
      have e : (hat i).1.1.val = N := by omega
      rw [if_neg (by omega)] at hs
      rw [if_pos (by omega), if_pos rfl, mul_neg_one, neg_neg]
  have off : ∀ (w : Cl N → Fin 3 → ℝ) (v : HI N → ℝ), (∀ i, Cut i → w (hat i).1 0 = v i) → (∀ i, ¬ Cut i → v i = 0) →
      ∀ i j, Hm w (hat i) (Th (hat j)) = diagonal v i j := by
    intro w v h1 h2 i j
    rw [cross hN, diagonal_apply]
    by_cases e : i = j
    · by_cases h : Cut i
      · rw [if_pos ⟨e, h⟩, if_pos e, h1 i h]
      · rw [if_neg (fun c => h c.2), if_pos e, h2 i h]
    · rw [if_neg (fun c => e c.1), if_neg e]
  have blocks : ∀ (M : Matrix (TA (2 * N) N) (TA (2 * N) N) ℝ) (e : HI N ⊕ HI N ≃ TA (2 * N) N)
      (P R S : Matrix (HI N) (HI N) ℝ),
      (∀ i j, M (e (Sum.inl i)) (e (Sum.inl j)) = P i j) → (∀ i j, M (e (Sum.inl i)) (e (Sum.inr j)) = R i j) →
      (∀ i j, M (e (Sum.inr i)) (e (Sum.inl j)) = R i j) → (∀ i j, M (e (Sum.inr i)) (e (Sum.inr j)) = S i j) →
      M.submatrix e e = fromBlocks P R R S := by
    intro M e P R S h1 h2 h3 h4
    ext a b
    cases a <;> cases b
    · exact h1 _ _
    · exact h2 _ _
    · exact h3 _ _
    · exact h4 _ _
  have dsymm : ∀ (v : HI N → ℝ) i j, diagonal v j i = diagonal v i j := by
    intro v i j
    by_cases h : i = j
    · rw [h]
    · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  have rows : ∀ (f : HI N → TA (2 * N) N), Function.Injective f → ∀ D : ℝ, (∀ x d, |t x d| ≤ D) →
      ∀ i, ∑ j, |Hm (T0 t) (f i) (f j)| ≤ 3 * D := by
    intro f hf D hD i
    have h0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 0)
    have hD' : ∀ x d, |twist N t x d| ≤ D := by
      intro x d
      unfold twist
      split_ifs
      · rw [abs_neg]
        exact hD _ _
      · exact hD _ _
    refine le_trans ?_ (Tor_row (2 * N) N (twist N t) h0 hD' (f i))
    change ∑ j, |Hm (T0 t) (f i) (f j)| ≤ ∑ a, |Hm (T0 t) (f i) a|
    rw [← Finset.sum_image (f := fun a => |Hm (T0 t) (f i) a|) (g := f) (s := Finset.univ) fun x _ y _ e => hf e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  have hatTh : Function.Injective (fun i : HI N => Th (hat i)) := fun i j h => hat_inj (by
    have := congrArg Th h
    simpa only [Th_Th] using this)
  -- boundary atoms
  have lt1 : N - 1 < N := by omega
  have lt2 : N - 2 < N := by omega
  let b : ZMod N → HI N := fun h => ((⟨N - 1, lt1⟩, h), false)
  let n : ZMod N → HI N := fun h => ((⟨N - 1, lt1⟩, h), true)
  let m : ZMod N → HI N := fun h => ((⟨N - 2, lt2⟩, h), false)
  have inj_b : Function.Injective b := fun x y e => by simpa [b] using e
  have inj_n : Function.Injective n := fun x y e => by simpa [n] using e
  have inj_m : Function.Injective m := fun x y e => by simpa [m] using e
  have mb : ∀ h j, m h ≠ b j := by
    intro h j e
    have := congrArg (fun i : HI N => i.1.1.val) e
    simp only [m, b] at this
    omega
  -- the torus cells of the boundary atoms
  have z1 : ((1 : ℕ) : ZMod (2 * N)) = 1 := Nat.cast_one
  have cb0 : ∀ h, hat (b h) = (((0 : ZMod (2 * N)), h), false) := by
    intro h
    have e : N + (N - 1) + 1 = 2 * N := by omega
    change (((((N + (N - 1) + 1 : ℕ)) : ZMod (2 * N)), h), false) = _
    rw [e, ZMod.natCast_self]
  have cn : ∀ h, hat (n h) = (((-1 : ZMod (2 * N)), h), true) := by
    intro h
    have e : N + (N - 1) + 0 + 1 = 2 * N := by omega
    have e' : (((N + (N - 1) + 0 : ℕ)) : ZMod (2 * N)) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      rw [← z1, ← Nat.cast_add, e, ZMod.natCast_self]
    change (((((N + (N - 1) + 0 : ℕ)) : ZMod (2 * N)), h), true) = _
    rw [e']
  have cm : ∀ h, hat (m h) = (((-1 : ZMod (2 * N)), h), false) := by
    intro h
    have e : N + (N - 2) + 1 + 1 = 2 * N := by omega
    have e' : (((N + (N - 2) + 1 : ℕ)) : ZMod (2 * N)) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      rw [← z1, ← Nat.cast_add, e, ZMod.natCast_self]
    change (((((N + (N - 2) + 1 : ℕ)) : ZMod (2 * N)), h), false) = _
    rw [e']
  have tb0 : ∀ h, Th (hat (b h)) = (((0 : ZMod (2 * N)), h), true) := by
    intro h
    rw [cb0]
    simp [Th, thc]
  have tn : ∀ h : ZMod N, Th (hat (n h)) = (((1 : ZMod (2 * N)), h + 1), false) := by
    intro h
    rw [cn]
    simp [Th, thc]
  have tm : ∀ h : ZMod N, Th (hat (m h)) = (((1 : ZMod (2 * N)), h + 1), true) := by
    intro h
    rw [cm]
    simp [Th, thc]
  -- values of the field near the cut line
  have lxc : ∀ (h : ZMod N) (a c' : ℤ) (p : Cl N) (d : Fin 3), pr N p.1 - p.2 = -h + a → p.2 = h + c' →
      gf t p d = t (lx h.val + ![a, c']) d := by
    intro h a c' p d h1 h2
    refine (gf_of L t hL ht _ p d ?_ ?_).symm
    · change (((-(h.val : ℤ) + a : ℤ)) : ZMod N) = _
      rw [h1]
      push_cast
      rw [ZMod.natCast_zmod_val]
    · change ((((h.val : ℤ) + c' : ℤ)) : ZMod N) = _
      rw [h2]
      push_cast
      rw [ZMod.natCast_zmod_val]
  have lx0 : ∀ (h : ZMod N) (p : Cl N) (d : Fin 3), pr N p.1 - p.2 = -h → p.2 = h → gf t p d = t (lx h.val) d := by
    intro h p d h1 h2
    have := lxc h 0 0 p d (by simpa using h1) (by simpa using h2)
    have e : lx h.val + ![(0 : ℤ), 0] = lx h.val := by
      funext i
      fin_cases i <;> simp
    rwa [e] at this
  -- entries in terms of neighbours
  have nb0 : ∀ p : Cl N, nb 0 p = p := fun p => rfl
  have nb1 : ∀ p : Cl N, nb 1 p = (p.1 - 1, p.2) := fun p => by
    rw [nb, if_neg (by decide), if_pos rfl]
  have nb2 : ∀ p : Cl N, nb 2 p = (p.1 - 1, p.2 - 1) := fun p => by
    rw [nb, if_neg (by decide), if_neg (by decide)]
  have one0 : (1 : ZMod (2 * N)) ≠ 0 := fun c => by
    have := val_one' hN
    rw [c, ZMod.val_zero] at this
    omega
  have two0 : (-1 : ZMod (2 * N)) - 1 ≠ 0 := fun c => by
    have h1 := val_sub1 hN (-1 : ZMod (2 * N))
    rw [c, ZMod.val_zero, val_neg', val_one' hN] at h1
    simp only [one_ne_zero, if_false] at h1
    rw [if_neg (by omega)] at h1
    omega
  have colA : ∀ (p : Cl N), p.1 = -1 → p.1.val ≠ N := by
    intro p h
    rw [h, val_neg', val_one' hN, if_neg one_ne_zero]
    omega
  have colB : ∀ (p : Cl N), p.1 = 1 → p.1.val ≠ N := by
    intro p h
    rw [h, val_one' hN]
    omega
  -- rows of A
  have rowAb : ∀ h l, A (b h) l = (if l = n h then t (lx h.val) 1 else 0) + (if l = n (h - 1) then t (lx h.val) 2 else 0) := by
    intro h l
    change Hm (T0 t) (hat (b h)) (hat l) = _
    rw [cb0]
    rcases hl : l.2 with _ | _
    · rw [Hm_same _ _ _ (by rw [hat_snd, hl]), if_neg (fun e => by rw [e] at hl; simp [n] at hl),
        if_neg (fun e => by rw [e] at hl; simp [n] at hl), add_zero]
    · have el : hat l = ((hat l).1, true) := Prod.ext rfl hl
      have i1 : (hat l).1 = ((0 : ZMod (2 * N)) - 1, h) ↔ l = n h := by
        rw [zero_sub]
        refine ⟨fun e => hat_inj (by rw [cn, el, e]), fun e => by rw [e, cn]⟩
      have i2 : (hat l).1 = ((0 : ZMod (2 * N)) - 1, h - 1) ↔ l = n (h - 1) := by
        rw [zero_sub]
        refine ⟨fun e => hat_inj (by rw [cn, el, e]), fun e => by rw [e, cn]⟩
      have i0 : (hat l).1 ≠ ((0 : ZMod (2 * N)), h) := by
        intro e
        have B := hat_T l hl
        rw [e] at B
        dsimp only at B
        rw [ZMod.val_zero] at B
        omega
      rw [el, Hm_ft, Fin.sum_univ_three, nb0, nb1, nb2, if_neg i0, zero_add]
      simp only [i1, i2]
      rw [T0_plain _ _ 1 (fun c => absurd c (by decide)), T0_plain _ _ 2 (fun c => absurd c (by decide)),
        lx0 h _ 1 (by simp) rfl, lx0 h _ 2 (by simp) rfl]
  have rowAn : ∀ h l, (∀ j, l ≠ b j) → A (n h) l = if l = m h then t (lx h.val + ![-1, 0]) 0 else 0 := by
    intro h l hl
    change Hm (T0 t) (hat (n h)) (hat l) = _
    rw [cn]
    rcases hs : l.2 with _ | _
    swap
    · rw [Hm_same _ _ _ (by rw [hat_snd, hs]), if_neg (fun e => by rw [e] at hs; simp [m] at hs)]
    have el : hat l = ((hat l).1, false) := Prod.ext rfl hs
    have z : ∀ (p : Cl N), p.1 = 0 → (hat l).1 ≠ p := by
      intro p hp e
      apply hl p.2
      apply hat_inj
      rw [cb0, el, e, ← hp]
    have i0 : ((-1 : ZMod (2 * N)), h) = nb 0 (hat l).1 ↔ l = m h := by
      rw [nb0]
      refine ⟨fun e => hat_inj (by rw [cm, el, ← e]), fun e => by rw [e, cm]⟩
    have i1 : ¬ ((-1 : ZMod (2 * N)), h) = nb 1 (hat l).1 := by
      intro e
      rw [nb1] at e
      simp only [Prod.mk.injEq] at e
      exact z (0, h) rfl (Prod.ext (by linear_combination -e.1) e.2.symm)
    have i2 : ¬ ((-1 : ZMod (2 * N)), h) = nb 2 (hat l).1 := by
      intro e
      rw [nb2] at e
      simp only [Prod.mk.injEq] at e
      exact z (0, h + 1) rfl (Prod.ext (by linear_combination -e.1) (by linear_combination -e.2))
    rw [el, Hm_symm, Hm_ft, Fin.sum_univ_three, if_neg i1, if_neg i2, add_zero, add_zero]
    simp only [i0]
    by_cases e : l = m h
    · rw [if_pos e, if_pos e, e, cm]
      dsimp only
      rw [T0_plain _ _ 0 (fun _ => colA _ rfl)]
      refine lxc h (-1) 0 _ 0 ?_ (by simp)
      simp only [map_neg, map_one, Int.cast_neg, Int.cast_one]
      ring
    · rw [if_neg e, if_neg e]
  -- rows of B
  have rowBb : ∀ h l, B (b h) l = (if l = n h then t (lx h.val + ![0, 1]) 2 else 0) +
      (if l = n (h - 1) then t (lx h.val + ![1, 0]) 1 else 0) := by
    intro h l
    change Hm (T0 t) (Th (hat (b h))) (Th (hat l)) = _
    rw [tb0]
    rcases hs : l.2 with _ | _
    swap
    · have el : (Th (hat l)).2 = false := by
        simp [Th, hat_snd, hs]
      have i0 : (Th (hat l)).1 ≠ ((0 : ZMod (2 * N)), h) := by
        intro e
        have a := Th_F l hs
        rw [e] at a
        dsimp only at a
        rw [ZMod.val_zero] at a
        omega
      have i1 : ((0 : ZMod (2 * N)), h) = nb 1 (Th (hat l)).1 ↔ l = n (h - 1) := by
        rw [nb1]
        constructor
        · intro e
          simp only [Prod.mk.injEq] at e
          have : Th (hat l) = Th (hat (n (h - 1))) := by
            rw [tn, sub_add_cancel]
            exact Prod.ext (Prod.ext (by linear_combination -e.1) e.2.symm) el
          exact hat_inj (by simpa only [Th_Th] using congrArg Th this)
        · intro e
          rw [e, tn]
          simp
      have i2 : ((0 : ZMod (2 * N)), h) = nb 2 (Th (hat l)).1 ↔ l = n h := by
        rw [nb2]
        constructor
        · intro e
          simp only [Prod.mk.injEq] at e
          have : Th (hat l) = Th (hat (n h)) := by
            rw [tn]
            exact Prod.ext (Prod.ext (by linear_combination -e.1) (by linear_combination -e.2)) el
          exact hat_inj (by simpa only [Th_Th] using congrArg Th this)
        · intro e
          rw [e, tn]
          simp
      have i0' : ¬ ((0 : ZMod (2 * N)), h) = nb 0 (Th (hat l)).1 := fun e => i0 e.symm
      have ea : Th (hat l) = ((Th (hat l)).1, false) := Prod.ext rfl el
      rw [ea, Hm_symm, Hm_ft, Fin.sum_univ_three, if_neg i0', zero_add, add_comm]
      simp only [i1, i2]
      congr 1
      · by_cases e : l = n h
        · rw [if_pos e, if_pos e, e, tn]
          dsimp only
          rw [T0_plain _ _ 2 (fun c => absurd c (by decide))]
          refine lxc h 0 1 _ 2 ?_ (by simp)
          simp only [map_one, Int.cast_zero]
          ring
        · rw [if_neg e, if_neg e]
      · by_cases e : l = n (h - 1)
        · rw [if_pos e, if_pos e, e, tn]
          dsimp only
          rw [T0_plain _ _ 1 (fun c => absurd c (by decide))]
          refine lxc h 1 0 _ 1 ?_ (by simp)
          simp only [map_one, sub_add_cancel, Int.cast_one]
          ring
        · rw [if_neg e, if_neg e]
    · rw [Hm_same _ _ _ (by simp [Th, hat_snd, hs]), if_neg (fun e => by rw [e] at hs; simp [n] at hs),
        if_neg (fun e => by rw [e] at hs; simp [n] at hs), add_zero]
  have rowBn : ∀ h l, (∀ j, l ≠ b j) → B (n h) l = if l = m h then t (lx h.val + ![0, 1]) 0 else 0 := by
    intro h l hl
    change Hm (T0 t) (Th (hat (n h))) (Th (hat l)) = _
    rw [tn]
    rcases hs : l.2 with _ | _
    swap
    · rw [Hm_same _ _ _ (by simp [Th, hat_snd, hs]), if_neg (fun e => by rw [e] at hs; simp [m] at hs)]
    have el : (Th (hat l)).2 = true := by
      simp [Th, hat_snd, hs]
    have ea : Th (hat l) = ((Th (hat l)).1, true) := Prod.ext rfl el
    have z : ∀ (p : Cl N), p.1 = 0 → (Th (hat l)).1 ≠ p := by
      intro p hp e
      apply hl p.2
      have : Th (hat l) = Th (hat (b p.2)) := by
        rw [tb0, ea, e, ← hp]
      exact hat_inj (by simpa only [Th_Th] using congrArg Th this)
    have i0 : (Th (hat l)).1 = nb 0 ((1 : ZMod (2 * N)), h + 1) ↔ l = m h := by
      rw [nb0]
      constructor
      · intro e
        have : Th (hat l) = Th (hat (m h)) := by
          rw [tm, ea, e]
        exact hat_inj (by simpa only [Th_Th] using congrArg Th this)
      · intro e
        rw [e, tm]
    have i1 : ¬ (Th (hat l)).1 = nb 1 ((1 : ZMod (2 * N)), h + 1) := by
      rw [nb1]
      exact z _ (sub_self _)
    have i2 : ¬ (Th (hat l)).1 = nb 2 ((1 : ZMod (2 * N)), h + 1) := by
      rw [nb2]
      exact z _ (sub_self _)
    rw [ea, Hm_ft, Fin.sum_univ_three, if_neg i1, if_neg i2, add_zero, add_zero]
    simp only [i0]
    by_cases e : l = m h
    · rw [if_pos e, if_pos e, T0_plain _ _ 0 (fun _ => colB _ rfl)]
      refine lxc h 0 1 _ 0 ?_ (by simp)
      simp only [map_one, Int.cast_zero]
      ring
    · rw [if_neg e, if_neg e]
  obtain ⟨dA, oA, zA, fA⟩ := moments hsymA hN3 b n m inj_b inj_n inj_m mb _ _ _ rowAb rowAn
  obtain ⟨dB, oB, zB, fB⟩ := moments hsymB hN3 b n m inj_b inj_n inj_m mb _ _ _ rowBb rowBn
  have vs : ∀ h : ZMod N, ((h + 1).val : ZMod N) = h + 1 := fun h => ZMod.natCast_zmod_val _
  have shift : ∀ (h : ZMod N) (a c' a' c'' : ℤ) (d : Fin 3), (a' : ZMod N) = a - 1 → (c'' : ZMod N) = c' + 1 →
      t (lx (h + 1).val + ![a, c']) d = t (lx h.val + ![a', c'']) d := by
    intro h a c' a' c'' d h1 h2
    refine per_eq L t hL ht _ _ _ fun i => ?_
    fin_cases i
    · change (((-((h + 1).val : ℤ) + a : ℤ)) : ZMod N) = (((-(h.val : ℤ) + a' : ℤ)) : ZMod N)
      push_cast
      rw [vs, ZMod.natCast_zmod_val, h1]
      ring
    · change (((((h + 1).val : ℤ) + c' : ℤ)) : ZMod N) = ((((h.val : ℤ) + c'' : ℤ)) : ZMod N)
      push_cast
      rw [vs, ZMod.natCast_zmod_val, h2]
      ring
  have shift0 : ∀ (h : ZMod N) (d : Fin 3), t (lx (h + 1).val) d = t (lx h.val + ![-1, 1]) d := by
    intro h d
    have := shift h 0 0 (-1) 1 d (by simp) (by simp)
    have e : lx (h + 1).val + ![(0 : ℤ), 0] = lx (h + 1).val := by
      funext i
      fin_cases i <;> simp
    rwa [e] at this
  refine ⟨A, B, G, c, k, b, e0, e0, e2, ?_⟩
  refine
    { symA := ?_, symB := ?_, sgn := ?_, oddA := ?_, oddB := ?_, rowA := ?_, rowB := ?_, cut := ?_,
      eq₀ := ?_, eq₁ := ?_, eq₂ := ?_, inj := inj_b, cb := ?_, dA := dA, dB := ?_, oA := ?_, oB := ?_,
      zA := zA, zB := zB, fA := ?_, fB := ?_ }
  · ext i j
    simpa using hsymA j i
  · ext i j
    simpa using hsymB j i
  · intro i
    simp only [G]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro i j
    by_cases h : i.2 = j.2
    · have : A i j = 0 := Hm_same _ _ _ h
      rw [this]
      simp
    · rw [G2 i j h]
      ring
  · intro i j
    by_cases h : i.2 = j.2
    · have : B i j = 0 := Hm_same _ _ _ (by simp [Th, hat_snd, h])
      rw [this]
      simp
    · rw [G2 i j h]
      ring
  · exact rows hat hat_inj
  · exact rows _ hatTh
  · intro i
    by_cases h : Cut i
    · refine Or.inr ⟨((hat i).1.2.val : ℤ), ?_⟩
      have h0 : pr N (hat i).1.1 = 0 := by
        rcases h with h | h
        · rw [ZMod.val_eq_zero] at h
          rw [h, map_zero]
        · rw [val_eq_N] at h
          rw [h, pr_N]
      have : gf t (hat i).1 0 = t (lx ((hat i).1.2.val : ℤ)) 0 :=
        lx0 (hat i).1.2 (hat i).1 0 (by rw [h0, zero_sub]) rfl
      simp only [c, k, if_pos h, this, and_self]
    · exact Or.inl ⟨if_neg h, if_neg h⟩
  · rw [Tor_Hm]
    refine blocks (Hm (T0 t)) e0 A (diagonal fun i => c i * G i) B (fun _ _ => rfl) ?_ ?_ (fun _ _ => rfl)
    · exact off _ _ cut0 (fun i h => by simp only [c, if_neg h, zero_mul])
    · intro i j
      rw [e0_r, e0_l, Hm_symm, off _ _ cut0 (fun i h => by simp only [c, if_neg h, zero_mul]), dsymm]
  · rw [Tor_Hm]
    have o := off (T1 K t) (fun i => k i * G i) cut1 (fun i h => by simp only [k, if_neg h, zero_mul])
    refine blocks (Hm (T1 K t)) e0 A (diagonal fun i => k i * G i) A ?_ o ?_ ?_
    · exact fun i j => H1_hat L K t hN hL ht i j
    · intro i j
      rw [e0_r, e0_l, Hm_symm, o, dsymm]
    · intro i j
      rw [e0_r, e0_r, H1_Th L K t hN hL ht]
      exact H1_hat L K t hN hL ht i j
  · rw [Tor_Hm]
    have o : ∀ i j, Hm (T1 K t) (sh (Th (hat i))) (sh (hat j)) = diagonal (fun i => -(k i * G i)) i j := by
      intro i j
      rw [Hm_symm, Hm_sh, off _ (fun i => -(k i * G i)) cut2 (fun i h => by simp only [k, if_neg h, zero_mul, neg_zero]), dsymm]
    refine blocks (Hm (T1 K t)) e2 B (diagonal fun i => -(k i * G i)) B ?_ o ?_ ?_
    · exact fun i j => H1_sh L K t hN hL ht i j
    · intro i j
      rw [e2_r, e2_l, Hm_symm, o, dsymm]
    · intro i j
      rw [e2_r, e2_r, ← H1_Th L K t hN hL ht, Th_sh, Th_sh]
      exact H1_sh L K t hN hL ht i j
  · intro h
    have hc : Cut (b h) := Or.inl (by rw [cb0]; exact ZMod.val_zero)
    change (if Cut (b h) then gf t (hat (b h)).1 0 else 0) = _
    rw [if_pos hc, cb0]
    exact lx0 h _ 0 (by simp) rfl
  · intro h
    rw [dB]
    ring
  · intro h
    rw [oA, shift0]
  · intro h
    rw [oB, shift h 1 0 0 1 1 (by simp) (by simp)]
  · intro h
    rw [fA, shift0]
  · intro h
    rw [fB, shift h 1 0 0 1 1 (by simp) (by simp)]

end Gr.GrBlock

end

section

/-! I9: on a large torus the folded field is a relabelling of t up to a perturbation on the cut lines. -/

namespace Gr.GrRank
open Gr Matrix

theorem per_coord (L : ℕ) (t : Fld) (ht : IsPeriodic L t) (x : Fin 2 → ℤ) (d : Fin 3) (i : Fin 2) (n : ℤ) :
    t (x + Pi.single i (n * L)) d = t x d := by
  have h : Function.Periodic (fun k : ℤ => t (x + Pi.single i k) d) (L : ℤ) := by
    intro k
    show t (x + Pi.single i (k + L)) d = t (x + Pi.single i k) d
    rw [Pi.single_add, ← add_assoc]
    exact ht _ _ _
  simpa using h.int_mul n 0

theorem per_cast (L : ℕ) (t : Fld) (ht : IsPeriodic L t) (x y : Fin 2 → ℤ) (d : Fin 3)
    (h : ∀ i, (x i : ZMod L) = (y i : ZMod L)) : t x d = t y d := by
  have h' : ∀ i, ∃ n : ℤ, y i - x i = n * L := fun i => by
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h i)
    exact ⟨n, by rw [hn, mul_comm]⟩
  obtain ⟨a, ha⟩ := h' 0
  obtain ⟨b, hb⟩ := h' 1
  have : y = x + Pi.single 0 (a * L) + Pi.single 1 (b * L) := by
    funext i
    fin_cases i <;> simp <;> omega
  rw [this, per_coord L t ht, per_coord L t ht]

theorem sum_mod (M D : ℕ) [NeZero M] (hD : D ∣ M) (f : ℕ → ℝ) :
    ∑ m : ZMod M, f (m.val % D) = (M / D : ℕ) * ∑ k ∈ Finset.range D, f k := by
  have h1 : ∑ m : ZMod M, f (m.val % D) = ∑ k ∈ Finset.range M, f (k % D) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
    exact Fin.sum_univ_eq_sum_range (fun k => f (k % D)) (n + 1)
  have h2 : ∀ q : ℕ, ∑ k ∈ Finset.range (D * q), f (k % D) = q * ∑ k ∈ Finset.range D, f k := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have : ∑ k ∈ Finset.range D, f ((D * q + k) % D) = ∑ k ∈ Finset.range D, f k :=
        Finset.sum_congr rfl fun k hk => by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.1 hk)]
      rw [this]; push_cast; ring
  rw [h1, ← h2, Nat.mul_div_cancel' hD]

section
variable (N P : ℕ) [NeZero N] [NeZero P]

/-- Column of the cell modulo 2N. -/
def col (m : ZMod P) : ℕ := m.val % (2 * N)

theorem col_lt (m : ZMod P) : col N P m < 2 * N :=
  Nat.mod_lt _ (by have := NeZero.ne N; omega)

theorem col_cast (hd : 2 * N ∣ P) (m : ZMod P) : (col N P m : ZMod (2 * N)) = ZMod.castHom hd (ZMod (2 * N)) m := by
  unfold col
  rw [ZMod.natCast_mod, ZMod.castHom_apply, ZMod.natCast_val]

theorem col_eq (hd : 2 * N ∣ P) (m : ZMod P) (k : ℕ) (hk : k < 2 * N)
    (h : ZMod.castHom hd (ZMod (2 * N)) m = (k : ZMod (2 * N))) : col N P m = k := by
  rw [← col_cast N P hd] at h
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (col_lt N P m), ZMod.val_natCast_of_lt hk] at this

theorem col_refl (hd : 2 * N ∣ P) (m : ZMod P) (h : col N P m ≤ N) : col N P ((N : ZMod P) - m) = N - col N P m := by
  have := NeZero.ne N
  refine col_eq N P hd _ _ (by omega) ?_
  rw [map_sub, map_natCast, Nat.cast_sub h, col_cast N P hd]

theorem col_pred (hd : 2 * N ∣ P) (m : ZMod P) (h : 1 ≤ col N P m) : col N P (m - 1) = col N P m - 1 := by
  have := col_lt N P m
  refine col_eq N P hd _ _ (by omega) ?_
  rw [map_sub, map_one, Nat.cast_sub h, col_cast N P hd, Nat.cast_one]

theorem col_succ (hd : 2 * N ∣ P) (m : ZMod P) : col N P (m + 1) = if col N P m + 1 = 2 * N then 0 else col N P m + 1 := by
  have := col_lt N P m
  have := NeZero.ne N
  split_ifs with h
  · refine col_eq N P hd _ _ (by omega) ?_
    rw [map_add, map_one, ← col_cast N P hd, ← Nat.cast_one, ← Nat.cast_add, h, ZMod.natCast_self, Nat.cast_zero]
  · refine col_eq N P hd _ _ (by omega) ?_
    rw [map_add, map_one, Nat.cast_add, col_cast N P hd, Nat.cast_one]

/-- The reflected cell. -/
def th (p : ZMod P × ZMod P) : ZMod P × ZMod P := ((N : ZMod P) - p.1, p.2 - p.1)

theorem th_inj : Function.Injective (th N P) := by
  intro p q h
  simp only [th, Prod.mk.injEq, sub_right_inj] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  exact Prod.ext h1 (sub_left_inj.1 h2)

def sw : Equiv.Perm (Fin 3) := Equiv.swap 1 2

def nbi (d : Fin 3) (q : ZMod P × ZMod P) : ZMod P × ZMod P :=
  if d = 0 then q else if d = 1 then (q.1 + 1, q.2) else (q.1 + 1, q.2 + 1)

def nbr (d : Fin 3) (a : TA P P) : TA P P := if a.2 then (nbi P d a.1, false) else (nb d a.1, true)

/-- The A cell of the bond of direction d at the atom a. -/
def acell (d : Fin 3) (a : TA P P) : ZMod P × ZMod P := if a.2 then nbi P d a.1 else a.1

theorem Tor_apply (u : Fld) (a b : TA P P) :
    Tor P P u a b = ∑ d : Fin 3, if b = nbr P d a then u (cel (acell P d a)) d else 0 := by
  unfold Tor
  rw [of_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  obtain ⟨p, s⟩ := a
  obtain ⟨q, s'⟩ := b
  have key : p = nb d q ↔ q = nbi P d p := by
    unfold nb nbi
    fin_cases d <;> simp [Prod.ext_iff, eq_sub_iff_add_eq, eq_comm]
  cases s <;> cases s' <;> simp [nbr, acell, key]
  split_ifs with h
  · rw [h]
  · rfl

def Reg (a : TA P P) : Prop := if a.2 then col N P a.1.1 < N else 1 ≤ col N P a.1.1 ∧ col N P a.1.1 ≤ N

instance (a : TA P P) : Decidable (Reg N P a) := by unfold Reg; infer_instance

def emap (a : TA P P) : TA P P := if Reg N P a then (th N P a.1, !a.2) else a

theorem reg_th (hd : 2 * N ∣ P) (a : TA P P) (h : Reg N P a) : Reg N P (th N P a.1, !a.2) := by
  obtain ⟨p, s⟩ := a
  cases s <;> simp only [Reg, th, Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] at h ⊢
  · rw [col_refl N P hd _ h.2]; omega
  · rw [col_refl N P hd _ h.le]; omega

theorem emap_inj (hd : 2 * N ∣ P) : Function.Injective (emap N P) := by
  intro a b h
  unfold emap at h
  split_ifs at h with ha hb hb
  · rw [Prod.mk.injEq] at h
    exact Prod.ext (th_inj N P h.1) (Bool.not_inj h.2)
  · exact absurd (h ▸ reg_th N P hd a ha) hb
  · exact absurd (h.symm ▸ reg_th N P hd b hb) ha
  · exact h

theorem reg_nbr (hd : 2 * N ∣ P) (a : TA P P) (h0 : col N P a.1.1 ≠ 0) (hN : col N P a.1.1 ≠ N) (d : Fin 3) :
    Reg N P (nbr P d a) ↔ Reg N P a := by
  obtain ⟨p, s⟩ := a
  simp only at h0 hN
  have hlt := col_lt N P p.1
  have hp := col_pred N P hd p.1 (by omega)
  have hs := col_succ N P hd p.1
  cases s <;> fin_cases d <;> simp [Reg, nbr, nb, nbi, hp, hs] <;> (try split_ifs) <;> omega

theorem nbr_th (d : Fin 3) (a : TA P P) :
    (th N P (nbr P d a).1, !(nbr P d a).2) = nbr P (sw d) (th N P a.1, !a.2) := by
  obtain ⟨p, s⟩ := a
  have h1 : sw 1 = 2 := by decide
  have h2 : sw 2 = 1 := by decide
  have h0 : sw 0 = 0 := by decide
  cases s <;> fin_cases d <;> simp [nbr, nb, nbi, th, h0, h1, h2, Prod.ext_iff] <;> (try constructor) <;> ring

theorem acell_th (d : Fin 3) (a : TA P P) :
    acell P (sw d) (th N P a.1, !a.2) = th N P (nb d (acell P d a)) := by
  obtain ⟨p, s⟩ := a
  have h1 : sw 1 = 2 := by decide
  have h2 : sw 2 = 1 := by decide
  have h0 : sw 0 = 0 := by decide
  cases s <;> fin_cases d <;> simp [acell, nb, nbi, th, h0, h1, h2, Prod.ext_iff] <;> (try constructor) <;> ring

/-- Bonds which are reflected. -/
def Q (d : Fin 3) (p : ZMod P × ZMod P) : Prop :=
  if d = 0 then 0 < col N P p.1 ∧ col N P p.1 < N else 1 ≤ col N P p.1 ∧ col N P p.1 ≤ N

instance (d : Fin 3) (p : ZMod P × ZMod P) : Decidable (Q N P d p) := by unfold Q; infer_instance

theorem mod_col (p : ZMod P × ZMod P) : (cel p 0 + cel p 1) % (2 * N : ℤ) = (col N P p.1 : ℤ) := by
  have : cel p 0 + cel p 1 = (p.1.val : ℤ) := by simp [cel]
  rw [this]
  unfold col
  push_cast
  rfl

theorem cel_cast (L : ℕ) (hL : L ∣ P) (p : ZMod P × ZMod P) :
    (cel p 0 : ZMod L) = ZMod.castHom hL (ZMod L) p.1 - ZMod.castHom hL (ZMod L) p.2 ∧
    (cel p 1 : ZMod L) = ZMod.castHom hL (ZMod L) p.2 := by
  constructor <;> simp [cel]

theorem fold_refl (L : ℕ) (hLN : L ∣ N) (hd : 2 * N ∣ P) (t : Fld) (K : ℝ → ℝ) (ht : IsPeriodic L t)
    (d : Fin 3) (p : ZMod P × ZMod P) (hQ : Q N P d p) :
    fold N K t (cel (th N P (nb d p))) (sw d) = t (cel p) d := by
  have hL : L ∣ P := hLN.trans ((dvd_mul_left N 2).trans hd)
  have hN0 : (N : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hLN
  have h1 : sw 1 = 2 := by decide
  have h2 : sw 2 = 1 := by decide
  have h0 : sw 0 = 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  · simp only [Q, if_true] at hQ
    have hc : col N P (th N P (nb 0 p)).1 = N - col N P p.1 := by
      simp only [th, nb, if_true]; exact col_refl N P hd _ hQ.2.le
    simp only [fold, h0, if_true, mod_col, hc]
    rw [if_neg (by omega), if_pos (by omega)]
    refine per_cast L t ht _ _ _ fun i => ?_
    have hc := cel_cast P L hL
    generalize ZMod.castHom hL (ZMod L) = ψ at hc
    fin_cases i <;> simp [refl, hc, th, nb, hN0] <;> ring
  · simp only [Q, h10, if_false] at hQ
    have hc : col N P (th N P (nb 1 p)).1 = N - (col N P p.1 - 1) := by
      simp only [th, nb, h10, if_false, if_true]
      rw [col_refl N P hd _ (by rw [col_pred N P hd _ hQ.1]; omega), col_pred N P hd _ hQ.1]
    simp only [fold, h1, h20, if_false, mod_col, hc]
    rw [if_pos (by omega), if_neg h21]
    refine per_cast L t ht _ _ _ fun i => ?_
    have hc := cel_cast P L hL
    generalize ZMod.castHom hL (ZMod L) = ψ at hc
    fin_cases i <;> simp [refl, hc, th, nb, hN0] <;> ring
  · simp only [Q, h20, if_false] at hQ
    have hc : col N P (th N P (nb 2 p)).1 = N - (col N P p.1 - 1) := by
      simp only [th, nb, h20, h21, if_false]
      rw [col_refl N P hd _ (by rw [col_pred N P hd _ hQ.1]; omega), col_pred N P hd _ hQ.1]
    simp only [fold, h2, h10, if_false, mod_col, hc]
    rw [if_pos (by omega), if_pos trivial]
    refine per_cast L t ht _ _ _ fun i => ?_
    have hc := cel_cast P L hL
    generalize ZMod.castHom hL (ZMod L) = ψ at hc
    fin_cases i <;> simp [refl, hc, th, nb, hN0] <;> ring

theorem fold_id (t : Fld) (K : ℝ → ℝ) (d : Fin 3) (p : ZMod P × ZMod P) (hQ : ¬ Q N P d p)
    (hb : d = 0 → col N P p.1 ≠ 0 ∧ col N P p.1 ≠ N) : fold N K t (cel p) d = t (cel p) d := by
  unfold Q at hQ
  unfold fold
  simp only [mod_col]
  by_cases h : d = 0
  · subst h
    have := hb rfl
    rw [if_pos rfl] at hQ
    rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h] at hQ
    rw [if_neg h, if_neg (by omega)]

theorem entry (L : ℕ) (hLN : L ∣ N) (hd : 2 * N ∣ P) (t : Fld) (K : ℝ → ℝ) (ht : IsPeriodic L t)
    (e : TA P P ≃ TA P P) (he : ∀ a, e a = emap N P a) (a b : TA P P)
    (h0 : col N P a.1.1 ≠ 0) (hN : col N P a.1.1 ≠ N) :
    Tor P P (fold N K t) (e a) (e b) = Tor P P t a b := by
  rw [Tor_apply, Tor_apply]
  have hlt := col_lt N P a.1.1
  have hp := col_pred N P hd a.1.1 (by omega)
  have hs := col_succ N P hd a.1.1
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  by_cases hR : Reg N P a
  · have hea : e a = (th N P a.1, !a.2) := by rw [he, emap, if_pos hR]
    rw [← Equiv.sum_comp sw]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hnb : e (nbr P d a) = nbr P (sw d) (e a) := by
      rw [he, emap, if_pos ((reg_nbr N P hd a h0 hN d).2 hR), hea]
      exact nbr_th N P d a
    rw [← hnb]
    simp only [e.apply_eq_iff_eq]
    refine if_congr Iff.rfl ?_ rfl
    rw [hea, acell_th]
    refine fold_refl N P L hLN hd t K ht d _ ?_
    obtain ⟨p, s⟩ := a
    simp only at h0 hN hlt hp hs
    cases s <;> fin_cases d <;> simp [Reg, Q, acell, nbi, hs] at hR ⊢ <;> (try split_ifs) <;> omega
  · have hea : e a = a := by rw [he, emap, if_neg hR]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hnb : e (nbr P d a) = nbr P d (e a) := by
      rw [he, emap, if_neg (mt (reg_nbr N P hd a h0 hN d).1 hR), hea]
    rw [← hnb]
    simp only [e.apply_eq_iff_eq]
    refine if_congr Iff.rfl ?_ rfl
    rw [hea]
    refine fold_id N P t K d _ ?_ ?_
    · obtain ⟨p, s⟩ := a
      simp only at h0 hN hlt hp hs
      cases s <;> fin_cases d <;> simp [Reg, Q, acell, nbi, hs] at hR ⊢ <;> (try split_ifs) <;> omega
    · rintro rfl
      have : acell P 0 a = a.1 := by simp [acell, nbi]
      rw [this]
      exact ⟨h0, hN⟩

theorem col_mod (m : ZMod P) : m.val % N = 0 ↔ col N P m = 0 ∨ col N P m = N := by
  have h : m.val % N = col N P m % N := (Nat.mod_mod_of_dvd _ (dvd_mul_left N 2)).symm
  have hlt := col_lt N P m
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [h]
  constructor
  · intro h0
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
    have : k < 2 := Nat.lt_of_mul_lt_mul_left (a := N) (by omega)
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · left; simpa using hk
    · right; simpa using hk
  · rintro (h0 | h0) <;> simp [h0]

theorem count (hNP : N ∣ P) : ∑ m : ZMod P, (if m.val % N = 0 then (1 : ℝ) else 0) = (P / N : ℕ) := by
  rw [sum_mod P N hNP (fun k => if k = 0 then (1 : ℝ) else 0), Finset.sum_ite_eq']
  simp [Nat.pos_of_ne_zero (NeZero.ne N)]

theorem rank_part (L : ℕ) (hLN : L ∣ N) (hd : 2 * N ∣ P) (t : Fld) (K : ℝ → ℝ) (ht : IsPeriodic L t) :
    ∃ e : TA P P ≃ TA P P, ((Tor P P (fold N K t)).submatrix e e - Tor P P t).rank * N ≤ 2 * P ^ 2 := by
  have hNP : N ∣ P := (dvd_mul_left N 2).trans hd
  let e : TA P P ≃ TA P P := Equiv.ofBijective (emap N P) (Finite.injective_iff_bijective.1 (emap_inj N P hd))
  refine ⟨e, ?_⟩
  set M := (Tor P P (fold N K t)).submatrix e e - Tor P P t with hM
  set χ : TA P P → ℝ := fun a => if a.1.1.val % N = 0 then 1 else 0 with hχ
  have hfac : M = diagonal χ * M := by
    ext a b
    rw [diagonal_mul]
    by_cases h : a.1.1.val % N = 0
    · simp [hχ, h]
    · have h' := (col_mod N P a.1.1).not.1 h
      rw [not_or] at h'
      have : M a b = 0 := by
        rw [hM, Matrix.sub_apply, submatrix_apply, entry N P L hLN hd t K ht e (fun _ => rfl) a b h'.1 h'.2, sub_self]
      rw [this, mul_zero]
  have hle : M.rank ≤ (diagonal χ).rank := by
    conv_lhs => rw [hfac]
    exact rank_mul_le_left _ _
  have hcard : ((diagonal χ).rank : ℝ) * N = 2 * (P : ℝ) ^ 2 := by
    rw [rank_diagonal, Fintype.card_subtype, Finset.card_filter]
    push_cast
    have : ∀ a : TA P P, (if χ a ≠ 0 then (1 : ℝ) else 0) = if a.1.1.val % N = 0 then 1 else 0 := by
      intro a
      by_cases h : a.1.1.val % N = 0 <;> simp [hχ, h]
    simp only [this]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hin : ∀ m : ZMod P, (∑ _h : ZMod P, ∑ _s : Bool, (if m.val % N = 0 then (1 : ℝ) else 0)) =
        2 * (P : ℝ) * (if m.val % N = 0 then (1 : ℝ) else 0) := by
      intro m
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, ZMod.card, Fintype.card_bool]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [Finset.sum_congr rfl fun m _ => hin m, ← Finset.mul_sum]
    rw [count N P hNP]
    have : ((P / N : ℕ) : ℝ) * N = P := by exact_mod_cast Nat.div_mul_cancel hNP
    push_cast
    linear_combination 2 * (P : ℝ) * this
  have : (diagonal χ).rank * N = 2 * P ^ 2 := by exact_mod_cast hcard
  exact this ▸ Nat.mul_le_mul_right N hle

def bmap (b : (ZMod P × ZMod P) × Fin 3) : (ZMod P × ZMod P) × Fin 3 :=
  if Q N P b.2 b.1 then (th N P (nb b.2 b.1), sw b.2) else b

theorem Q_th (hd : 2 * N ∣ P) (d : Fin 3) (p : ZMod P × ZMod P) (h : Q N P d p) : Q N P (sw d) (th N P (nb d p)) := by
  have h1 : sw 1 = 2 := by decide
  have h2 : sw 2 = 1 := by decide
  have h0 : sw 0 = 0 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  · simp only [Q, h0, if_true, th, nb] at h ⊢
    rw [col_refl N P hd _ h.2.le]; omega
  · simp only [Q, h1, h10, h20, if_false, if_true, th, nb] at h ⊢
    have hp := col_pred N P hd _ h.1
    rw [col_refl N P hd _ (by omega), hp]; omega
  · simp only [Q, h2, h10, h20, h21, if_false, th, nb] at h ⊢
    have hp := col_pred N P hd _ h.1
    rw [col_refl N P hd _ (by omega), hp]; omega

theorem bmap_inj (hd : 2 * N ∣ P) : Function.Injective (bmap N P) := by
  intro a b h
  unfold bmap at h
  split_ifs at h with ha hb hb
  · rw [Prod.mk.injEq] at h
    have hd' : a.2 = b.2 := sw.injective h.2
    have h1 := th_inj N P h.1
    rw [hd'] at h1
    exact Prod.ext (nb_inj _ h1) hd'
  · exact absurd (h ▸ Q_th N P hd a.2 a.1 ha) hb
  · exact absurd (h.symm ▸ Q_th N P hd b.2 b.1 hb) ha
  · exact h

theorem elas_part (L : ℕ) (hL1 : 1 ≤ L) (hLN : L ∣ N) (hd : 2 * N ∣ P) (t : Fld) (K : ℝ → ℝ) (ht : IsPeriodic L t) :
    elas P (fold N K t) = elas P t + (P : ℝ) ^ 2 / (N * L) *
      ∑ h ∈ Finset.range L, ((K (t (lx h) 0) - 1) ^ 2 - (t (lx h) 0 - 1) ^ 2) := by
  have hNP : N ∣ P := (dvd_mul_left N 2).trans hd
  have hL : L ∣ P := hLN.trans hNP
  set F : ℕ → ℝ := fun h => (K (t (lx h) 0) - 1) ^ 2 - (t (lx h) 0 - 1) ^ 2 with hF
  let β := Equiv.ofBijective (bmap N P) (Finite.injective_iff_bijective.1 (bmap_inj N P hd))
  have key : ∀ b : (ZMod P × ZMod P) × Fin 3, (fold N K t (cel (bmap N P b).1) (bmap N P b).2 - 1) ^ 2 =
      (t (cel b.1) b.2 - 1) ^ 2 + if b.2 = 0 then (if b.1.1.val % N = 0 then F (b.1.2.val % L) else 0) else 0 := by
    rintro ⟨p, d⟩
    have hbd : d = 0 → p.1.val % N = 0 → ¬ Q N P d p := by
      intro h0 h
      rw [col_mod] at h
      simp only [Q, h0, if_true]
      omega
    by_cases hQ : Q N P d p
    · have h1 : (if d = 0 then (if p.1.val % N = 0 then F (p.2.val % L) else 0) else 0) = 0 := by
        split_ifs with h0 h
        · exact absurd hQ (hbd h0 h)
        all_goals rfl
      simp only [bmap, if_pos hQ, fold_refl N P L hLN hd t K ht d p hQ, h1, add_zero]
    · simp only [bmap, if_neg hQ]
      by_cases hc : d = 0 ∧ p.1.val % N = 0
      · obtain ⟨rfl, h⟩ := hc
        have hfold : fold N K t (cel p) 0 = K (t (cel p) 0) := by
          rw [col_mod] at h
          unfold fold
          simp only [mod_col, if_true]
          rw [if_pos (by omega)]
        have hm : ZMod.castHom hL (ZMod L) p.1 = 0 := by
          rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff]
          exact hLN.trans (Nat.dvd_of_mod_eq_zero h)
        have hx : t (cel p) 0 = t (lx (p.2.val % L : ℕ)) 0 := by
          refine per_cast L t ht _ _ _ fun i => ?_
          have h2 : ((p.2.val % L : ℕ) : ZMod L) = ZMod.castHom hL (ZMod L) p.2 := by
            rw [ZMod.natCast_mod, ZMod.castHom_apply, ZMod.natCast_val]
          have h3 : ∀ n : ℕ, ((n : ℤ) : ZMod L) = (n : ZMod L) := fun n => Int.cast_natCast n
          fin_cases i
          · have := (cel_cast P L hL p).1
            simp only [hm, zero_sub] at this
            simp only [lx, Fin.zero_eta, cons_val_zero, this, Int.cast_neg, h3, h2]
          · have := (cel_cast P L hL p).2
            simp only [lx, Fin.mk_one, cons_val_one, cons_val_fin_one, this, h3, h2]
        rw [hfold, if_pos rfl, if_pos h, hF]
        simp only [← hx]
        ring
      · have h1 : (if d = 0 then (if p.1.val % N = 0 then F (p.2.val % L) else 0) else 0) = 0 := by
          split_ifs with h0 h
          · exact absurd ⟨h0, h⟩ hc
          all_goals rfl
        rw [h1, add_zero, fold_id N P t K d p hQ]
        intro h0
        have h := mt (And.intro h0) hc
        rw [col_mod, not_or] at h
        exact h
  have hsum : ∀ u : Fld, elas P u = ∑ b : (ZMod P × ZMod P) × Fin 3, (u (cel b.1) b.2 - 1) ^ 2 := by
    intro u
    unfold elas
    simp only [Fintype.sum_prod_type]
  rw [hsum, hsum, ← Equiv.sum_comp β]
  change ∑ b, (fold N K t (cel (bmap N P b).1) (bmap N P b).2 - 1) ^ 2 = _
  simp only [key]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type]
  have hin : ∀ m : ZMod P, (∑ h : ZMod P, if m.val % N = 0 then F (h.val % L) else 0) =
      (if m.val % N = 0 then (1 : ℝ) else 0) * ((P / L : ℕ) * ∑ h ∈ Finset.range L, F h) := by
    intro m
    split_ifs
    · rw [one_mul, sum_mod P L hL F]
    · simp
  simp only [hin]
  rw [← Finset.sum_mul, count N P hNP]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Nat.cast_div hNP hN', Nat.cast_div hL hL']
  field_simp

end

theorem foldRank : FoldRank := by
  intro N L P _ _ t K hL hLN hd ht
  exact ⟨rank_part N P L hLN hd t K ht, elas_part N P L hL hLN hd t K ht⟩

end Gr.GrRank

end

section

/-! I10 (gauge, rotation, translation) and I14 (the boundary equations). -/

namespace Gr.Sym
open Gr Matrix

/-! ### Gauge -/

def gs (N n : ℕ) : ℝ := (-1) ^ ((n + N - 1) / (2 * N))

lemma gs_sq (N n : ℕ) : gs N n * gs N n = 1 := by
  unfold gs; rw [← mul_pow]; norm_num

lemma gs_mod (N P n : ℕ) [NeZero N] (h : 4 * N ∣ P) : gs N (n % P) = gs N n := by
  have hN := NeZero.ne N
  obtain ⟨m, hm⟩ := h
  have key : ∀ a k : ℕ, gs N (a + 4 * N * k) = gs N a := by
    intro a k
    unfold gs
    have : a + 4 * N * k + N - 1 = (a + N - 1) + (2 * N) * (2 * k) := by
      have : 4 * N * k = 2 * N * (2 * k) := by ring
      omega
    rw [this, Nat.add_mul_div_left _ _ (by omega), pow_add, pow_mul (-1 : ℝ) 2 k]
    norm_num
  conv_rhs => rw [← Nat.mod_add_div n P]
  rw [show P * (n / P) = 4 * N * (m * (n / P)) by rw [hm]; ring, key]

lemma gs_succ (N n : ℕ) [NeZero N] :
    gs N n * gs N (n + 1) = if n % (2 * N) = N then -1 else 1 := by
  have hN := NeZero.ne N
  unfold gs
  have h1 : n + 1 + N - 1 = (n + N - 1) + 1 := by omega
  rw [h1, Nat.succ_div]
  have h2 : (2 * N ∣ n + N - 1 + 1) ↔ n % (2 * N) = N := by
    rw [show n + N - 1 + 1 = n + N by omega, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
      Nat.mod_eq_of_lt (show N < 2 * N by omega)]
    have := Nat.mod_lt n (show 0 < 2 * N by omega)
    constructor
    · intro h
      rcases lt_or_ge (n % (2 * N) + N) (2 * N) with h3 | h3
      · rw [Nat.mod_eq_of_lt h3] at h; omega
      · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at h; omega
    · intro h
      rw [h, show N + N = 2 * N by ring, Nat.mod_self]
  simp only [h2]
  split_ifs
  · rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  · rw [add_zero, ← mul_pow]; norm_num

lemma val_succ_gs (N P : ℕ) [NeZero N] [NeZero P] (h : 4 * N ∣ P) (m : ZMod P) :
    gs N (m - 1 + 1).val = gs N ((m - 1).val + 1) := by
  have : ((m - 1) + 1).val = ((m - 1).val + 1) % P := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [this, gs_mod N P _ h]

theorem gauge (N P : ℕ) [NeZero N] [NeZero P] (t : Fld) (f : ℝ → ℝ) (h : 4 * N ∣ P) :
    trF f (Tor P P (twist N t)) = trF f (Tor P P t) := by
  set σ : TA P P → ℝ := fun a => if a.2 = false then gs N a.1.1.val else gs N (a.1.1.val + 1) with hσ
  have hD : diagonal σ * diagonal σ = (1 : Matrix (TA P P) (TA P P) ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext a
    simp only [hσ]; split_ifs <;> exact gs_sq _ _
  have key : ∀ (d : Fin 3) (p : ZMod P × ZMod P),
      twist N t (cel p) d = σ (p, false) * t (cel p) d * σ (nb d p, true) := by
    intro d p
    have hc : cel p 0 + cel p 1 = (p.1.val : ℤ) := by simp [cel]
    have hiff : (p.1.val : ℤ) % (2 * N : ℤ) = N ↔ p.1.val % (2 * N) = N := by
      constructor <;> intro e <;> exact_mod_cast e
    simp only [twist, hc, hiff, hσ, if_true, Bool.true_eq_false, if_false]
    by_cases hd : d = 0
    · subst hd
      have : nb 0 p = p := by simp [nb]
      rw [this, mul_right_comm, gs_succ]
      by_cases hn : p.1.val % (2 * N) = N <;> simp [hn]
    · have h1 : (nb d p).1 = p.1 - 1 := by
        unfold nb
        rw [if_neg hd]
        split_ifs <;> rfl
      have h2 : gs N ((nb d p).1.val + 1) = gs N p.1.val := by
        rw [h1, ← val_succ_gs N P h, sub_add_cancel]
      rw [h2, mul_right_comm, gs_sq]
      simp [hd]
  have hM : Tor P P (twist N t) = diagonal σ * Tor P P t * diagonal σ := by
    ext a b
    rw [mul_diagonal, diagonal_mul]
    simp only [Tor, of_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    obtain ⟨p, s⟩ := a
    obtain ⟨q, s'⟩ := b
    cases s <;> cases s' <;> simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
      if_false, add_zero, zero_add, mul_zero, zero_mul]
    · split_ifs with hb
      · subst hb; exact key d p
      · simp
    · split_ifs with hb
      · subst hb; rw [key d q]; ring
      · simp
  unfold trF
  rw [hM]
  let U : (Matrix (TA P P) (TA P P) ℝ)ˣ := ⟨diagonal σ, diagonal σ, hD, hD⟩
  have hi : (diagonal σ)⁻¹ = diagonal σ := inv_eq_right_inv hD
  have : (diagonal σ * Tor P P t * diagonal σ).charpoly = (Tor P P t).charpoly := by
    have h2 := Matrix.charpoly_units_conj U (Tor P P t)
    change (diagonal σ * Tor P P t * (diagonal σ)⁻¹).charpoly = _ at h2
    rwa [hi] at h2
  rw [this]

/-! ### Relabellings of the torus -/

lemma per_eq {P : ℕ} {t : Fld} (ht : IsPeriodic P t) (x y : Fin 2 → ℤ)
    (h : ∀ i, (x i : ZMod P) = (y i : ZMod P)) (d : Fin 3) : t x d = t y d := by
  have hp : ∀ i : Fin 2, Function.Periodic (fun z => t z d) (Pi.single i (P : ℤ)) :=
    fun i z => ht z d i
  have hk : ∀ i, ∃ k : ℤ, y i - x i = (P : ℤ) * k := fun i =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h i)
  choose k hk using hk
  have e : y = x + k 0 • Pi.single 0 (P : ℤ) + k 1 • Pi.single 1 (P : ℤ) := by
    funext i
    have := hk i
    fin_cases i <;> simp at this ⊢ <;> linarith
  have h1 := (hp 1).zsmul (k 1) (x + k 0 • Pi.single 0 (P : ℤ))
  have h0 := (hp 0).zsmul (k 0) x
  rw [e, h1, h0]

lemma relabel (μ : ℝ) (P : ℕ) [NeZero P] (t t' : Fld) (ρ β : ZMod P × ZMod P ≃ ZMod P × ZMod P)
    (π : Fin 3 ≃ Fin 3) (hβ : ∀ d p, β (nb d p) = nb (π d) (ρ p))
    (ht : ∀ p d, t' (cel p) d = t (cel (ρ p)) (π d)) : torE μ P t' = torE μ P t := by
  let e : TA P P ≃ TA P P :=
    { toFun := fun a => (cond a.2 (β a.1) (ρ a.1), a.2)
      invFun := fun a => (cond a.2 (β.symm a.1) (ρ.symm a.1), a.2)
      left_inv := by rintro ⟨p, s⟩; cases s <;> simp
      right_inv := by rintro ⟨p, s⟩; cases s <;> simp }
  have hM : Tor P P t' = (Tor P P t).submatrix e e := by
    ext a b
    simp only [Tor, submatrix_apply, of_apply]
    refine Fintype.sum_equiv π _ _ fun d => ?_
    obtain ⟨p, s⟩ := a
    obtain ⟨q, s'⟩ := b
    cases s <;> cases s' <;> simp [e, ← hβ, ht]
  have hel : elas P t' = elas P t := by
    unfold elas
    refine Fintype.sum_equiv ρ _ _ fun p => ?_
    exact Fintype.sum_equiv π _ _ fun d => by rw [ht]
  unfold torE
  rw [hM, trF_submatrix, hel]

lemma cel_cast {P : ℕ} [NeZero P] (p : ZMod P × ZMod P) :
    ((cel p 0 : ℤ) : ZMod P) = p.1 - p.2 ∧ ((cel p 1 : ℤ) : ZMod P) = p.2 := by
  simp [cel]

theorem rotation (μ : ℝ) (P : ℕ) [NeZero P] (t : Fld) (ht : IsPeriodic P t) :
    torE μ P (rot t) = torE μ P t := by
  let ρ : ZMod P × ZMod P ≃ ZMod P × ZMod P :=
    { toFun := fun p => (-p.2, p.1 - p.2)
      invFun := fun p => (p.2 - p.1, -p.1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  let β : ZMod P × ZMod P ≃ ZMod P × ZMod P := ρ.trans (Equiv.addRight (-1, 0))
  refine relabel μ P t (rot t) ρ β (Equiv.addRight 1) (fun d p => ?_) (fun p d => ?_)
  · fin_cases d
    · change β (nb 0 p) = nb 1 (ρ p)
      simp [β, ρ, nb, Prod.ext_iff, sub_eq_add_neg]
    · change β (nb 1 p) = nb 2 (ρ p)
      simp [β, ρ, nb, Prod.ext_iff]
      constructor <;> ring
    · change β (nb 2 p) = nb 0 (ρ p)
      simp [β, ρ, nb, Prod.ext_iff]
      all_goals ring
  · change t _ (d + 1) = t (cel (ρ p)) (d + 1)
    refine per_eq ht _ _ (fun i => ?_) _
    fin_cases i <;> simp [ρ, cel] <;> ring

theorem translation (μ : ℝ) (P : ℕ) [NeZero P] (t : Fld) (v : Fin 2 → ℤ) (ht : IsPeriodic P t) :
    torE μ P (trans v t) = torE μ P t := by
  let ρ : ZMod P × ZMod P ≃ ZMod P × ZMod P :=
    Equiv.addRight (((v 0 + v 1 : ℤ) : ZMod P), ((v 1 : ℤ) : ZMod P))
  refine relabel μ P t (trans v t) ρ ρ (Equiv.refl _) (fun d p => ?_) (fun p d => ?_)
  · fin_cases d <;> refine Prod.ext ?_ ?_ <;> simp [ρ, nb] <;> ring
  · change t (cel p + v) d = t (cel (ρ p)) d
    refine per_eq ht _ _ (fun i => ?_) _
    fin_cases i <;> simp [ρ, cel] <;> ring

theorem sym : Gr.Sym :=
  ⟨fun N P _ _ t f h => gauge N P t f h, fun μ P _ t ht => rotation μ P t ht,
    fun μ P _ t v ht => translation μ P t v ht⟩

/-! ### The boundary equations -/

/-- The linear map of the rotation. -/
def R (x : Fin 2 → ℤ) : Fin 2 → ℤ := ![-x 0 - x 1, x 0]

lemma R3 (x : Fin 2 → ℤ) : R (R (R x)) = x := by
  funext i; fin_cases i <;> simp [R]
  all_goals ring

lemma rot_apply (t : Fld) (x : Fin 2 → ℤ) (d : Fin 3) : rot t x d = t (R x) (d + 1) := rfl

lemma vec_eta (x : Fin 2 → ℤ) : ![x 0, x 1] = x := by
  funext i; fin_cases i <;> rfl

lemma line0 (t : Fld) (hp : ∀ x d, 0 < t x d) (h : ∀ x, LineEq t x) (y : Fin 2 → ℤ) :
    t (y + ![1, 1]) 0 = t y 0 := by
  obtain ⟨-, h2, h3⟩ := h (y + ![1, 0])
  have e1 : y + ![1, 0] + ![-1, 0] = y := by
    funext i; fin_cases i <;> simp <;> rfl
  have e2 : y + ![1, 0] + ![0, 1] = y + ![1, 1] := by
    funext i; fin_cases i <;> simp [add_assoc] <;> rfl
  rw [e1, e2] at h3
  rw [e2] at h2
  have hpos : 0 < t (y + ![1, 1]) 2 * t (y + ![1, 1]) 1 := mul_pos (hp _ _) (hp _ _)
  have hsq : t y 0 ^ 2 = t (y + ![1, 1]) 0 ^ 2 := by
    apply mul_right_cancel₀ hpos.ne'
    linear_combination h3 - t y 0 ^ 2 * h2
  exact ((pow_left_inj₀ (hp _ _).le (hp _ _).le two_ne_zero).1 hsq).symm

theorem alg : Gr.Alg := by
  intro L t hL hper hp h0 h1 h2
  -- the periods of the three bond directions
  have P0 : ∀ y, t (y + ![1, 1]) 0 = t y 0 := line0 t hp h0
  have P1 : ∀ y, t (y + ![-2, 1]) 1 = t y 1 := by
    intro y
    have := line0 (rot t) (fun x d => hp _ _) h1 (R (R y))
    rw [rot_apply, rot_apply, R3] at this
    have e : R (R (R y) + ![1, 1]) = y + ![-2, 1] := by
      funext i; fin_cases i <;> simp [R] <;> ring
    rw [e] at this
    exact this
  have P2 : ∀ y, t (y + ![1, -2]) 2 = t y 2 := by
    intro y
    have := line0 (rot (rot t)) (fun x d => hp _ _) h2 (R y)
    simp only [rot_apply, R3] at this
    have e : R (R (R y + ![1, 1])) = y + ![1, -2] := by
      funext i; fin_cases i <;> simp [R] <;> ring
    rw [e] at this
    exact this
  -- the sum of squared bonds is the same everywhere
  set SA : (Fin 2 → ℤ) → ℝ := fun x => t x 0 ^ 2 + t x 1 ^ 2 + t x 2 ^ 2 with hSA
  set SB : (Fin 2 → ℤ) → ℝ := fun x => t x 0 ^ 2 + t (x + ![1, 0]) 1 ^ 2 + t (x + ![0, 1]) 2 ^ 2 with hSB
  have S0 : ∀ x, SA x = SB x := by
    intro x
    have := (h0 x).1
    simp only [hSA, hSB]; linarith
  have S1 : ∀ y, SA y = SB (y + ![-1, 0]) := by
    intro y
    have := (h1 (R (R y))).1
    simp only [rot_apply] at this
    have e1 : R (R (R y) + ![1, 0]) = y + ![-1, 1] := by
      funext i; fin_cases i <;> simp [R] <;> ring
    have e2 : R (R (R y) + ![0, 1]) = y + ![-1, 0] := by
      funext i; fin_cases i <;> simp [R] <;> ring
    rw [R3, e1, e2] at this
    have e3 : y + ![-1, 0] + ![1, 0] = y := by
      funext i; fin_cases i <;> simp <;> rfl
    have e4 : y + ![-1, 0] + ![0, 1] = y + ![-1, 1] := by
      funext i; fin_cases i <;> simp [add_assoc] <;> rfl
    simp only [hSA, hSB, e3, e4]
    change t y 2 ^ 2 + t y 0 ^ 2 = t (y + ![-1, 1]) 2 ^ 2 + t (y + ![-1, 0]) 0 ^ 2 at this
    linarith
  have S2 : ∀ y, SA y = SB (y + ![0, -1]) := by
    intro y
    have := (h2 (R y)).1
    simp only [rot_apply, R3] at this
    have e1 : R (R (R y + ![1, 0])) = y + ![0, -1] := by
      funext i; fin_cases i <;> simp [R] <;> ring
    have e2 : R (R (R y + ![0, 1])) = y + ![1, -1] := by
      funext i; fin_cases i <;> simp [R] <;> ring
    rw [e1, e2] at this
    have e3 : y + ![0, -1] + ![1, 0] = y + ![1, -1] := by
      funext i; fin_cases i <;> simp [add_assoc] <;> rfl
    have e4 : y + ![0, -1] + ![0, 1] = y := by
      funext i; fin_cases i <;> simp <;> rfl
    simp only [hSA, hSB, e3, e4]
    change t y 0 ^ 2 + t y 1 ^ 2 = t (y + ![0, -1]) 0 ^ 2 + t (y + ![1, -1]) 1 ^ 2 at this
    linarith
  have SAx : ∀ x, SA (x + ![1, 0]) = SA x := by
    intro x
    rw [S1, S0 x]
    congr 1
    funext i; fin_cases i <;> simp <;> rfl
  have SAy : ∀ x, SA (x + ![0, 1]) = SA x := by
    intro x
    rw [S2, S0 x]
    congr 1
    funext i; fin_cases i <;> simp <;> rfl
  have SAc : ∀ x, SA x = SA 0 := by
    have px : Function.Periodic SA ![1, 0] := SAx
    have py : Function.Periodic SA ![0, 1] := SAy
    intro x
    have e : x = 0 + x 0 • ![1, 0] + x 1 • ![0, 1] := by
      funext i; fin_cases i <;> simp <;> rfl
    conv_lhs => rw [e]
    rw [py.zsmul (x 1), px.zsmul (x 0)]
  -- one variable for each direction
  set a : ℤ → ℝ := fun n => t ![n, 0] 0 with ha
  set b : ℤ → ℝ := fun n => t ![n, 0] 1 with hb
  set c : ℤ → ℝ := fun n => t ![0, n] 2 with hc
  have ta : ∀ x, t x 0 = a (x 0 - x 1) := by
    intro x
    have q : Function.Periodic (fun z => t z 0) ![1, 1] := P0
    have e : x = ![x 0 - x 1, 0] + x 1 • ![1, 1] := by
      funext i; fin_cases i <;> simp <;> rfl
    conv_lhs => rw [e]
    exact q.zsmul (x 1) _
  have tb : ∀ x, t x 1 = b (x 0 + 2 * x 1) := by
    intro x
    have q : Function.Periodic (fun z => t z 1) ![-2, 1] := P1
    have e : x = ![x 0 + 2 * x 1, 0] + x 1 • ![-2, 1] := by
      funext i; fin_cases i <;> simp; ring
    conv_lhs => rw [e]
    exact q.zsmul (x 1) _
  have tc : ∀ x, t x 2 = c (2 * x 0 + x 1) := by
    intro x
    have q : Function.Periodic (fun z => t z 2) ![1, -2] := P2
    have e : x = ![0, 2 * x 0 + x 1] + x 0 • ![1, -2] := by
      funext i; fin_cases i <;> simp; ring
    conv_lhs => rw [e]
    exact q.zsmul (x 0) _
  have la : Function.Periodic a (L : ℤ) := by
    intro n
    have e : ![n + (L : ℤ), 0] = ![n, 0] + Pi.single 0 (L : ℤ) := by
      funext i; fin_cases i <;> simp <;> rfl
    simp only [ha, e, hper _ _ _]
  have lb : Function.Periodic b (L : ℤ) := by
    intro n
    have e : ![n + (L : ℤ), 0] = ![n, 0] + Pi.single 0 (L : ℤ) := by
      funext i; fin_cases i <;> simp <;> rfl
    simp only [hb, e, hper _ _ _]
  have lc : Function.Periodic c (L : ℤ) := by
    intro n
    have e : ![0, n + (L : ℤ)] = ![0, n] + Pi.single 1 (L : ℤ) := by
      funext i; fin_cases i <;> simp <;> rfl
    simp only [hc, e, hper _ _ _]
  have sum3 : ∀ n j : ℤ, a n ^ 2 + b (n + 3 * j) ^ 2 + c (2 * n + 3 * j) ^ 2 = SA 0 := by
    intro n j
    rw [← SAc ![n + j, j]]
    simp only [hSA, ta ![n + j, j], tb ![n + j, j], tc ![n + j, j], cons_val_zero, cons_val_one]
    ring_nf
  -- period three
  have FGH : ∀ r p q : ℤ, a (3 * p + r) ^ 2 + b (3 * q + r) ^ 2 + c (3 * (p + q) + 2 * r) ^ 2 = SA 0 := by
    intro r p q
    have := sum3 (3 * p + r) (q - p)
    rw [show 3 * p + r + 3 * (q - p) = 3 * q + r by ring,
      show 2 * (3 * p + r) + 3 * (q - p) = 3 * (p + q) + 2 * r by ring] at this
    exact this
  have per3 : ∀ r : ℤ, (∀ k : ℤ, c (3 * k + 2 * r) ^ 2 = c (2 * r) ^ 2) ∧
      (∀ p : ℤ, a (3 * p + r) ^ 2 = a r ^ 2) ∧ (∀ q : ℤ, b (3 * q + r) ^ 2 = b r ^ 2) := by
    intro r
    set F : ℤ → ℝ := fun p => a (3 * p + r) ^ 2 with hF
    set G : ℤ → ℝ := fun q => b (3 * q + r) ^ 2 with hG
    set H : ℤ → ℝ := fun k => c (3 * k + 2 * r) ^ 2 with hH
    have E : ∀ p q, F p + G q + H (p + q) = SA 0 := FGH r
    set δ := H 0 - H 1 with hδ
    have step : ∀ k, H (k + 1) = H k + -δ := by
      intro k
      have A := E 0 k
      have B := E 1 k
      have C := E 0 0
      have D := E 1 0
      simp only [zero_add, add_zero] at A B C D
      rw [add_comm 1 k] at B
      simp only [hδ]; linarith
    have lin : ∀ n : ℕ, H (n : ℤ) = H 0 - n * δ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, step, ih]; push_cast; ring
    have HL : H (L : ℤ) = H 0 := by
      have q : Function.Periodic c (3 * (L : ℤ)) := by
        have := lc.int_mul 3
        simpa using this
      simp only [hH, mul_zero, zero_add]
      rw [add_comm, q]
    have d0 : δ = 0 := by
      have := lin L
      rw [HL] at this
      have h' : ((L : ℤ) : ℝ) * δ = 0 := by
        have : (L : ℝ) * δ = 0 := by linarith
        exact_mod_cast this
      rcases mul_eq_zero.1 h' with h3 | h3
      · have : (L : ℤ) = 0 := by exact_mod_cast h3
        omega
      · exact h3
    have Hc : ∀ k, H k = H 0 := by
      intro k
      have q : Function.Periodic H 1 := fun k => by rw [step, d0, neg_zero, add_zero]
      have := q.int_mul k 0
      simpa using this
    refine ⟨fun k => ?_, fun p => ?_, fun q => ?_⟩
    · have := Hc k
      simpa [hH] using this
    · have A := E p 0
      have B := E 0 0
      rw [Hc] at A B
      have : F p = F 0 := by linarith
      simpa [hF] using this
    · have A := E 0 q
      have B := E 0 0
      rw [Hc] at A B
      have : G q = G 0 := by linarith
      simpa [hG] using this
  have sqi : ∀ u v : ℝ, 0 < u → 0 < v → u ^ 2 = v ^ 2 → u = v := fun u v hu hv h =>
    (pow_left_inj₀ hu.le hv.le two_ne_zero).1 h
  have pa : Function.Periodic a 3 := by
    intro n
    refine sqi _ _ (hp _ _) (hp _ _) ?_
    have := (per3 n).2.1 1
    rwa [mul_one, add_comm] at this
  have pb : Function.Periodic b 3 := by
    intro n
    refine sqi _ _ (hp _ _) (hp _ _) ?_
    have := (per3 n).2.2 1
    rwa [mul_one, add_comm] at this
  have pc : Function.Periodic c 3 := by
    intro j
    refine sqi _ _ (hp _ _) (hp _ _) ?_
    obtain ⟨k, r, rfl⟩ : ∃ k r : ℤ, j = 3 * k + 2 * r :=
      ⟨j % 2, (j - 3 * (j % 2)) / 2, by omega⟩
    have A := (per3 r).1 k
    have B := (per3 r).1 (k + 1)
    rw [show 3 * k + 2 * r + 3 = 3 * (k + 1) + 2 * r by ring, A, B]
  have md : ∀ (f : ℤ → ℝ), Function.Periodic f 3 → ∀ m n : ℤ, (m : ZMod 3) = (n : ZMod 3) → f m = f n := by
    intro f hf m n h
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub m n 3).1 h
    have := hf.int_mul k m
    simp only [Int.cast_id] at this hk
    rw [show n = m + k * 3 by omega, this]
  -- colours
  set X : Fin 3 → ZMod 3 → ℝ := fun d j => t ![((j - (kappa d : ZMod 3)).val : ℤ), 0] d with hX
  have tX : ∀ x d, t x d = X d ((x 0 - x 1 + kappa d : ℤ) : ZMod 3) := by
    intro x d
    have hn : (((((x 0 - x 1 + kappa d : ℤ) : ZMod 3) - (kappa d : ZMod 3)).val : ℤ) : ZMod 3)
        = ((x 0 - x 1 : ℤ) : ZMod 3) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      push_cast; ring
    simp only [hX]
    generalize ((((x 0 - x 1 + kappa d : ℤ) : ZMod 3) - (kappa d : ZMod 3)).val : ℤ) = n at hn ⊢
    have three : (3 : ZMod 3) = 0 := by decide
    fin_cases d
    · change t x 0 = a n
      rw [ta]
      exact md a pa _ _ hn.symm
    · change t x 1 = b n
      rw [tb]
      refine md b pb _ _ ?_
      rw [hn]; push_cast
      linear_combination (x 1 : ZMod 3) * three
    · change t x 2 = t ![n, 0] 2
      rw [tc, tc ![n, 0]]
      refine md c pc _ _ ?_
      simp only [cons_val_zero, cons_val_one]
      push_cast
      push_cast at hn
      rw [hn]
      linear_combination (x 1 : ZMod 3) * three
  have Xpos : ∀ d j, 0 < X d j := fun d j => hp _ _
  have at3 : ∀ (n : ℤ) (d : Fin 3), t ![n, 0] d = X d ((n : ZMod 3) + (kappa d : ZMod 3)) := by
    intro n d
    rw [tX]
    simp
  have three : (3 : ZMod 3) = 0 := by decide
  have E0 : ∀ j : ZMod 3, X 1 (j + 1) * X 2 j = X 2 (j + 1) * X 1 j := by
    intro j
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
    have h := (h0 ![n, 0]).2.1
    rw [tX ![n, 0] 1, tX (![n, 0] + ![-1, 1]) 2, tX (![n, 0] + ![0, 1]) 2,
      tX (![n, 0] + ![0, 1]) 1] at h
    simp [kappa] at h
    have e1 : (n : ZMod 3) - 1 - 1 + 2 = n := by ring
    have e2 : (n : ZMod 3) - 1 + 2 = n + 1 := by ring
    have e3 : (n : ZMod 3) - 1 + 1 = n := by ring
    have e4 : (n : ZMod 3) + (-1) - 1 + 2 = n := by ring
    have e5 : (n : ZMod 3) + (-1) + 2 = n + 1 := by ring
    have e6 : (n : ZMod 3) + (-1) + 1 = n := by ring
    simpa only [e1, e2, e3, e4, e5, e6] using h
  have E1 : ∀ j : ZMod 3, X 2 (j + 1) * X 0 j = X 0 (j + 1) * X 2 j := by
    intro j
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (j - 1)
    have h := (h1 (R (R ![n, 0]))).2.1
    simp only [rot_apply] at h
    have e1 : R (R (R ![n, 0]) + ![-1, 1]) = ![n, -1] := by
      funext i; fin_cases i <;> simp [R]
    have e2 : R (R (R ![n, 0]) + ![0, 1]) = ![n - 1, 0] := by
      funext i; fin_cases i <;> simp [R]; ring
    rw [R3, e1, e2] at h
    change t ![n, 0] 2 * t ![n, -1] 0 = t ![n - 1, 0] 0 * t ![n - 1, 0] 2 at h
    rw [tX ![n, 0] 2, tX ![n, -1] 0, tX ![n - 1, 0] 0, tX ![n - 1, 0] 2] at h
    simp [kappa, hn] at h
    have f1 : j - 1 + 2 = j + 1 := by ring
    have f2 : j - 1 + 1 = j := by ring
    have f3 : j - 1 - 1 = j + 1 := by linear_combination -three
    have f4 : j + 1 + 2 = j := by linear_combination three
    have f5 : j - 1 + -1 = j + 1 := by linear_combination -three
    simpa only [f1, f2, f3, f4, f5] using h
  set w : ZMod 3 → ℝ := X 2 with hw
  have ratio : ∀ d : Fin 3, (∀ j, X d (j + 1) * w j = X d j * w (j + 1)) →
      ∀ j, X d j = w j * (X d 0 / w 0) := by
    intro d h j
    have hw0 : w 0 ≠ 0 := (Xpos 2 0).ne'
    have key : ∀ n : ℕ, X d (n : ZMod 3) * w 0 = X d 0 * w n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hn : w (n : ZMod 3) ≠ 0 := (Xpos 2 _).ne'
        apply mul_right_cancel₀ hn
        rw [Nat.cast_succ]
        linear_combination w 0 * h n + w (n + 1) * ih
    have := key j.val
    rw [ZMod.natCast_zmod_val] at this
    field_simp
    linear_combination this
  set k : Fin 3 → ℝ := fun d => X d 0 / w 0 with hk
  have Xk : ∀ d j, X d j = w j * k d := by
    intro d j
    fin_cases d
    · exact ratio 0 (fun j => by linear_combination -E1 j) j
    · exact ratio 1 (fun j => by linear_combination E0 j) j
    · exact ratio 2 (fun j => by rw [hw]; ring) j
  have wpos : ∀ j, 0 < w j := fun j => Xpos 2 j
  have kpos : ∀ d, 0 < k d := fun d => div_pos (Xpos d 0) (wpos 0)
  have k2 : k 2 = 1 := div_self (wpos 0).ne'
  have E : ∀ n : ℤ, (w n * k 0) ^ 2 + (w (n + 1) * k 1) ^ 2 + (w (n + 2) * k 2) ^ 2 = SA 0 := by
    intro n
    rw [← SAc ![n, 0]]
    simp only [hSA, at3, ← Xk]
    simp [kappa]
  have F0 := E 0
  have F1 := E 1
  have F2 := E 2
  have g1 : ((1 : ℤ) : ZMod 3) + 2 = 0 := by decide
  have g2 : ((2 : ℤ) : ZMod 3) + 1 = 0 := by decide
  have g3 : ((2 : ℤ) : ZMod 3) + 2 = 1 := by decide
  have g4 : ((1 : ℤ) : ZMod 3) + 1 = 2 := by decide
  have g5 : ((1 : ℤ) : ZMod 3) = 1 := by decide
  have g6 : ((2 : ℤ) : ZMod 3) = 2 := by decide
  have g7 : ((0 : ℤ) : ZMod 3) = 0 := by decide
  rw [g7, zero_add, zero_add] at F0
  rw [g4, g1, g5] at F1
  rw [g2, g3, g6] at F2
  have all3 : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  set u := w 0 ^ 2 - w 1 ^ 2 with hu
  set v := w 1 ^ 2 - w 2 ^ 2 with hv
  set α := k 0 ^ 2 - k 2 ^ 2 with hα
  set β := k 1 ^ 2 - k 2 ^ 2 with hβ
  have L1 : α * u + β * v = 0 := by
    simp only [hu, hv, hα, hβ]; linear_combination F0 - F1
  have L2 : -β * u + (α - β) * v = 0 := by
    simp only [hu, hv, hα, hβ]; linear_combination F1 - F2
  by_cases huv : u = 0 ∧ v = 0
  · right
    have w1 : w 1 = w 0 := by
      refine sqi _ _ (wpos _) (wpos _) ?_
      have := huv.1; rw [hu] at this; linarith
    have w2 : w 2 = w 0 := by
      refine sqi _ _ (wpos _) (wpos _) ?_
      have h3 := huv.1
      have h4 := huv.2
      rw [hu] at h3; rw [hv] at h4; linarith
    refine ⟨fun d => w 0 * k d, ?_⟩
    funext x d
    rw [tX, Xk]
    rcases all3 ((x 0 - x 1 + kappa d : ℤ) : ZMod 3) with h | h | h <;> simp only [h, w1, w2]
  · left
    have det : α ^ 2 - α * β + β ^ 2 = 0 := by
      have du : (α ^ 2 - α * β + β ^ 2) * u = 0 := by linear_combination (α - β) * L1 - β * L2
      have dv : (α ^ 2 - α * β + β ^ 2) * v = 0 := by linear_combination β * L1 + α * L2
      by_contra h
      exact huv ⟨(mul_eq_zero.1 du).resolve_left h, (mul_eq_zero.1 dv).resolve_left h⟩
    have b0 : β = 0 := by
      have : β ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (α - β / 2)]) (sq_nonneg β)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have a0 : α = 0 := by
      rw [b0] at det
      have : α ^ 2 = 0 := by linear_combination det
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have k0 : k 0 = 1 := by
      refine sqi _ _ (kpos _) one_pos ?_
      rw [hα, k2] at a0; linarith
    have k1 : k 1 = 1 := by
      refine sqi _ _ (kpos _) one_pos ?_
      rw [hβ, k2] at b0; linarith
    refine ⟨w, ?_⟩
    funext x d
    rw [tX, Xk]
    have : k d = 1 := by
      fin_cases d
      exacts [k0, k1, k2]
    rw [this, mul_one]
    rfl

end Gr.Sym

end

section

namespace Gr.GrSwap
open Gr Matrix

variable {P : ℕ} [NeZero P]

/-- Block diagonal matrix, one block for each column and sublattice. -/
def bd (F : ZMod P → Matrix (ZMod P) (ZMod P) ℝ) : Matrix (TA P P) (TA P P) ℝ :=
  Matrix.of fun x y => if x.1.1 = y.1.1 ∧ x.2 = y.2 then F x.1.1 x.1.2 y.1.2 else 0

/-- Honeycomb matrix with zig-zag blocks Z. -/
def hm (k0 : ℝ) (Z : ZMod P → Matrix (ZMod P) (ZMod P) ℝ) : Matrix (TA P P) (TA P P) ℝ :=
  Matrix.of fun a b =>
    if a.2 = false ∧ b.2 = true then
      (if b.1.1 = a.1.1 then (if b.1.2 = a.1.2 then k0 else 0) else 0) +
        (if b.1.1 = a.1.1 - 1 then Z a.1.1 a.1.2 b.1.2 else 0)
    else if a.2 = true ∧ b.2 = false then
      (if a.1.1 = b.1.1 then (if a.1.2 = b.1.2 then k0 else 0) else 0) +
        (if a.1.1 = b.1.1 - 1 then Z b.1.1 b.1.2 a.1.2 else 0)
    else 0

/-- Shift of heights. -/
def T : Matrix (ZMod P) (ZMod P) ℝ := Matrix.of fun h g => if g = h - 1 then 1 else 0

theorem T_mulVec (v : ZMod P → ℝ) (h : ZMod P) : (T *ᵥ v) h = v (h - 1) := by
  simp [T, mulVec, dotProduct]

theorem T_orth : (T : Matrix (ZMod P) (ZMod P) ℝ)ᵀ * T = 1 := by
  ext i j
  rw [mul_apply]
  rw [Finset.sum_eq_single (i + 1)]
  · simp [T, one_apply, eq_comm]
  · intro h _ hh
    have : ¬ i = h - 1 := fun e => hh (by rw [e]; ring)
    simp [T, this]
  · simp

omit [NeZero P] in
theorem comb (a b : ℝ) (h g : ZMod P) :
    (a • 1 + b • T : Matrix (ZMod P) (ZMod P) ℝ) h g = (if g = h then a else 0) + (if g = h - 1 then b else 0) := by
  simp [T, one_apply, eq_comm (a := h) (b := g)]

theorem sq_T (v : ZMod P → ℝ) : ∑ h, (T *ᵥ v) h ^ 2 = ∑ h, v h ^ 2 := by
  simp only [T_mulVec]
  exact Equiv.sum_comp (Equiv.subRight (1 : ZMod P)) (fun h => v h ^ 2)

/-- The orthogonal matrix taking the constant zig-zag block to the swapped one. -/
theorem exists_W (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c) :
    ∃ W : Matrix (ZMod P) (ZMod P) ℝ, Wᵀ * W = 1 ∧ Commute W (b • 1 + c • T) ∧
      W * (b • 1 + c • T) = c • 1 + b • T := by
  set R : Matrix (ZMod P) (ZMod P) ℝ := b • 1 + c • T with hR
  set R' : Matrix (ZMod P) (ZMod P) ℝ := c • 1 + b • T with hR'
  have hdet : R.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h2 : ∀ h, b * v h = -(c * (T *ᵥ v) h) := by
      intro h
      have := congrFun h1 h
      simp only [hR, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at this
      linarith
    have h3 : b ^ 2 * ∑ h, v h ^ 2 = c ^ 2 * ∑ h, v h ^ 2 := by
      conv_rhs => rw [← sq_T v]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← mul_pow, ← mul_pow, h2, neg_sq]
    have h4 : b ^ 2 - c ^ 2 ≠ 0 := by
      intro h
      have : (b - c) * (b + c) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · exact hne (by linarith)
      · linarith
    have h5 : ∑ h, v h ^ 2 = 0 := by
      have : (b ^ 2 - c ^ 2) * ∑ h, v h ^ 2 = 0 := by linear_combination h3
      exact (mul_eq_zero.1 this).resolve_left h4
    apply hv
    funext h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).1 h5 h (Finset.mem_univ _)
    simpa using this
  have hu : IsUnit R.det := isUnit_iff_ne_zero.2 hdet
  have hRT : Commute R T := by
    rw [hR]
    exact ((Commute.one_left T).smul_left b).add_left ((Commute.refl T).smul_left c)
  have hRR' : Commute R' R := by
    have h1 : Commute R' T := by
      rw [hR']
      exact ((Commute.one_left T).smul_left c).add_left ((Commute.refl T).smul_left b)
    rw [hR]
    exact ((Commute.one_right R').smul_right b).add_right (h1.smul_right c)
  have hWR : R' * R⁻¹ * R = R' := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  refine ⟨R' * R⁻¹, ?_, ?_, hWR⟩
  · have key : R'ᵀ * R' = Rᵀ * R := by
      simp only [hR, hR', transpose_add, transpose_smul, transpose_one, add_mul, mul_add, smul_mul_assoc,
        mul_smul_comm, Matrix.one_mul, Matrix.mul_one, T_orth, smul_add, smul_smul]
      rw [mul_comm c b]
      abel
    have hu' : IsUnit Rᵀ.det := by rwa [det_transpose]
    rw [transpose_mul, transpose_nonsing_inv, Matrix.mul_assoc, ← Matrix.mul_assoc R'ᵀ, key,
      Matrix.mul_assoc Rᵀ, mul_nonsing_inv _ hu, Matrix.mul_one, nonsing_inv_mul _ hu']
  · change R' * R⁻¹ * R = R * (R' * R⁻¹)
    rw [hWR, ← Matrix.mul_assoc, ← hRR'.eq, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]

theorem bd_mul (F G : ZMod P → Matrix (ZMod P) (ZMod P) ℝ) : bd F * bd G = bd fun m => F m * G m := by
  ext ⟨⟨m, h⟩, s⟩ ⟨⟨m', h'⟩, s'⟩
  simp only [bd, mul_apply, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul, ite_and]
  rw [Finset.sum_eq_single m]
  · by_cases hm : m = m' <;> cases s <;> cases s' <;> simp [hm]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

omit [NeZero P] in
theorem bd_transpose (F : ZMod P → Matrix (ZMod P) (ZMod P) ℝ) : (bd F)ᵀ = bd fun m => (F m)ᵀ := by
  ext ⟨⟨m, h⟩, s⟩ ⟨⟨m', h'⟩, s'⟩
  simp only [bd, transpose_apply, of_apply]
  by_cases hm : m = m'
  · subst hm; simp [eq_comm]
  · simp [hm, Ne.symm hm]

omit [NeZero P] in
theorem bd_one : bd (fun _ : ZMod P => (1 : Matrix (ZMod P) (ZMod P) ℝ)) = 1 := by
  ext ⟨⟨m, h⟩, s⟩ ⟨⟨m', h'⟩, s'⟩
  simp only [bd, of_apply, one_apply, Prod.mk.injEq, ite_and]
  split_ifs <;> simp_all

theorem bd_mul_apply (F : ZMod P → Matrix (ZMod P) (ZMod P) ℝ) (M : Matrix (TA P P) (TA P P) ℝ)
    (m h : ZMod P) (s : Bool) (y : TA P P) :
    (bd F * M) ((m, h), s) y = ∑ g, F m h g * M ((m, g), s) y := by
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m]
  · refine Finset.sum_congr rfl fun g _ => ?_
    cases s <;> simp [bd]
  · intro x _ hx
    simp [bd, Ne.symm hx]
  · simp

theorem mul_bd_apply (F : ZMod P → Matrix (ZMod P) (ZMod P) ℝ) (M : Matrix (TA P P) (TA P P) ℝ)
    (m h : ZMod P) (s : Bool) (x : TA P P) :
    (M * bd F) x ((m, h), s) = ∑ g, M x ((m, g), s) * F m g h := by
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m]
  · refine Finset.sum_congr rfl fun g _ => ?_
    cases s <;> simp [bd]
  · intro y _ hy
    simp [bd, hy]
  · simp

theorem hm_bd_A (k0 : ℝ) (Z F : ZMod P → Matrix (ZMod P) (ZMod P) ℝ) (m h m' h' : ZMod P) :
    (hm k0 Z * bd F) ((m, h), false) ((m', h'), true) =
      (if m' = m then k0 * F m h h' else 0) + (if m' = m - 1 then (Z m * F (m - 1)) h h' else 0) := by
  have e : ∑ g, hm k0 Z ((m, h), false) ((m', g), true) * F m' g h' =
      (if m' = m then k0 * F m' h h' else 0) + (if m' = m - 1 then (Z m * F m') h h' else 0) := by
    simp only [hm, of_apply, mul_apply, and_self, ite_true, add_mul, Finset.sum_add_distrib]
    congr 1 <;> split_ifs <;> simp
  rw [mul_bd_apply, e]
  congr 1 <;> split_ifs with c <;> first | rfl | rw [c]

theorem bd_hm_A (k0 : ℝ) (Z F : ZMod P → Matrix (ZMod P) (ZMod P) ℝ) (m h m' h' : ZMod P) :
    (bd F * hm k0 Z) ((m, h), false) ((m', h'), true) =
      (if m' = m then k0 * F m h h' else 0) + (if m' = m - 1 then (F m * Z m) h h' else 0) := by
  rw [bd_mul_apply]
  simp only [hm, of_apply, mul_apply, and_self, ite_true, mul_add, Finset.sum_add_distrib]
  congr 1 <;> split_ifs <;> simp [mul_comm]

theorem hm_bd_B (k0 : ℝ) (Z F : ZMod P → Matrix (ZMod P) (ZMod P) ℝ) (m h m' h' : ZMod P) :
    (hm k0 Z * bd F) ((m, h), true) ((m', h'), false) =
      (if m' = m then k0 * F m h h' else 0) + (if m' = m + 1 then ((Z (m + 1))ᵀ * F (m + 1)) h h' else 0) := by
  have e : (m = m' - 1) = (m' = m + 1) :=
    propext ⟨fun a => by rw [a]; ring, fun a => by rw [a]; ring⟩
  have e2 : ∑ g, hm k0 Z ((m, h), true) ((m', g), false) * F m' g h' =
      (if m = m' then k0 * F m' h h' else 0) + (if m = m' - 1 then ((Z m')ᵀ * F m') h h' else 0) := by
    simp only [hm, of_apply, mul_apply, transpose_apply, Bool.true_eq_false, false_and, ite_false,
      and_self, ite_true, add_mul, Finset.sum_add_distrib]
    congr 1 <;> split_ifs <;> simp
  rw [mul_bd_apply, e2]
  simp only [e]
  congr 1
  · by_cases c : m' = m
    · subst c; simp
    · simp [c, Ne.symm c]
  · split_ifs with c <;> first | rfl | rw [c]

theorem bd_hm_B (k0 : ℝ) (Z F : ZMod P → Matrix (ZMod P) (ZMod P) ℝ) (m h m' h' : ZMod P) :
    (bd F * hm k0 Z) ((m, h), true) ((m', h'), false) =
      (if m' = m then k0 * F m h h' else 0) + (if m' = m + 1 then (F m * (Z (m + 1))ᵀ) h h' else 0) := by
  have e : (m = m' - 1) = (m' = m + 1) :=
    propext ⟨fun a => by rw [a]; ring, fun a => by rw [a]; ring⟩
  rw [bd_mul_apply]
  simp only [hm, of_apply, mul_apply, transpose_apply, Bool.true_eq_false, false_and, ite_false,
    and_self, ite_true, mul_add, Finset.sum_add_distrib, e]
  congr 1
  · by_cases c : m' = m
    · subst c; simp [mul_comm]
    · simp [c, Ne.symm c]
  · split_ifs with c
    · rw [c]
    · simp
theorem hm_bd_same (k0 : ℝ) (Z F : ZMod P → Matrix (ZMod P) (ZMod P) ℝ) (m h m' h' : ZMod P) (s : Bool) :
    (hm k0 Z * bd F) ((m, h), s) ((m', h'), s) = 0 ∧ (bd F * hm k0 Z) ((m, h), s) ((m', h'), s) = 0 := by
  constructor <;> rw [mul_apply] <;> refine Finset.sum_eq_zero fun x _ => ?_ <;> obtain ⟨y, u⟩ := x <;>
    cases s <;> cases u <;> simp [hm, bd]

omit [NeZero P] in
/-- The torus matrix of a field with constant horizontal bonds, in block form. -/
theorem Tor_hm (t : Fld) (k0 : ℝ) (Z : ZMod P → Matrix (ZMod P) (ZMod P) ℝ)
    (h0 : ∀ p : ZMod P × ZMod P, t (cel p) 0 = k0)
    (hZ : ∀ (m h g : ZMod P), Z m h g =
      (if g = h then t (cel (m, h)) 1 else 0) + (if g = h - 1 then t (cel (m, h)) 2 else 0)) :
    Tor P P t = hm k0 Z := by
  have n0 : ∀ p : ZMod P × ZMod P, nb 0 p = p := fun p => by simp [nb]
  have n1 : ∀ p : ZMod P × ZMod P, nb 1 p = (p.1 - 1, p.2) := fun p => by simp [nb]
  have n2 : ∀ p : ZMod P × ZMod P, nb 2 p = (p.1 - 1, p.2 - 1) := fun p => by
    have a : (2 : Fin 3) ≠ 0 := by decide
    have b : (2 : Fin 3) ≠ 1 := by decide
    simp [nb, a, b]
  ext ⟨⟨m, h⟩, s⟩ ⟨⟨m', h'⟩, s'⟩
  cases s <;> cases s' <;>
    simp [Tor, hm, Fin.sum_univ_three, n0, n1, n2, h0, hZ, Prod.ext_iff, ite_and, add_assoc,
      ite_add_ite]

theorem swap (hRB : RankBound) : Swap := by
  intro k hk hne η hη
  set D : ℝ := 3 * (k 0 + k 1 + k 2) with hD
  have hD0 : 0 ≤ D := by have := hk 0; have := hk 1; have := hk 2; positivity
  obtain ⟨P₀, hP₀⟩ := exists_nat_ge (4 * D / η)
  refine ⟨P₀, fun P _ hP h2 => ?_⟩
  obtain ⟨W, hWo, hWc, hWR⟩ := exists_W (P := P) (k 1) (k 2) (hk 1) (hk 2) hne
  set R : Matrix (ZMod P) (ZMod P) ℝ := k 1 • 1 + k 2 • T with hR
  set f2 : ZMod P →+* ZMod 2 := ZMod.castHom h2 (ZMod 2) with hf2
  have par : ∀ p : ZMod P × ZMod P, ((cel p 0 + cel p 1) % 2 = 0) = (p.1.val % 2 = 0) := by
    intro p
    have : cel p 0 + cel p 1 = (p.1.val : ℤ) := by simp [cel]
    rw [this]
    exact propext (by omega)
  set Z : ZMod P → Matrix (ZMod P) (ZMod P) ℝ := fun m => if m.val % 2 = 0 then W * R else R with hZ
  set F : ZMod P → Matrix (ZMod P) (ZMod P) ℝ := fun m => W ^ (m.val / 2) with hF
  have hC : Tor P P (fun _ d => k d) = hm (k 0) (fun _ => R) := by
    refine Tor_hm _ _ _ (fun _ => rfl) fun m h g => ?_
    rw [hR, comb]
  have hS : Tor P P (swapF k) = hm (k 0) Z := by
    refine Tor_hm _ _ _ (fun p => ?_) fun m h g => ?_
    · simp [swapF]
    · have a : (2 : Fin 3) ≠ 1 := by decide
      simp only [hZ, swapF, par, hWR, a, ite_true, ite_false]
      by_cases he : m.val % 2 = 0
      . rw [if_pos he, if_pos he, if_pos he]; exact comb _ _ _ _
      . rw [if_neg he, if_neg he, if_neg he, hR]; exact comb _ _ _ _
  have hFo : ∀ m, (F m)ᵀ * F m = 1 := by
    intro m
    have : ∀ n : ℕ, (W ^ n)ᵀ * W ^ n = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W ^ n)ᵀ, ih, Matrix.one_mul, hWo]
    exact this _
  have hU : (bd F)ᵀ * bd F = 1 := by
    rw [bd_transpose, bd_mul]
    simp only [hFo]
    exact bd_one
  have hU' : bd F * (bd F)ᵀ = 1 := mul_eq_one_comm.1 hU
  have step : ∀ m : ZMod P, m ≠ 0 → Z m * F (m - 1) = F m * R := by
    intro m hm0
    have hv : m.val ≠ 0 := fun h => hm0 ((ZMod.val_eq_zero m).1 h)
    have h1 : (1 : ZMod P).val = 1 := by
      have : 1 < P := by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne P)) h2
        omega
      have : Fact (1 < P) := ⟨this⟩
      exact ZMod.val_one P
    have hs : (m - 1).val = m.val - 1 := by
      rw [ZMod.val_sub (by omega), h1]
    have hc : ∀ n : ℕ, W ^ n * R = R * W ^ n := fun n => (hWc.pow_left n).eq
    simp only [hZ, hF, hs]
    split_ifs with he
    · have : m.val / 2 = (m.val - 1) / 2 + 1 := by omega
      rw [this, hc, pow_succ', hWc.eq, Matrix.mul_assoc]
    · have : (m.val - 1) / 2 = m.val / 2 := by omega
      rw [this, hc]
  have hZo : ∀ m : ZMod P, m ≠ 0 → (Z m)ᵀ * F m = F (m - 1) * Rᵀ := by
    intro m hm0
    have h1 := congrArg transpose (step m hm0)
    rw [transpose_mul, transpose_mul] at h1
    have h3 : F (m - 1) * (F (m - 1))ᵀ = 1 := mul_eq_one_comm.1 (hFo _)
    have h4 := congrArg (fun X => F (m - 1) * X * F m) h1
    try simp only at h4
    rwa [← Matrix.mul_assoc, h3, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, hFo, Matrix.mul_one] at h4
  set E : Matrix (TA P P) (TA P P) ℝ := hm (k 0) Z * bd F - bd F * hm (k 0) (fun _ => R) with hE
  set χ : TA P P → ℝ := fun a => if a.1.1 = (if a.2 then -1 else 0) then 1 else 0 with hχ
  have hsupp : E = diagonal χ * E := by
    ext a b
    rw [diagonal_mul]
    by_cases ha : a.1.1 = (if a.2 then -1 else 0)
    · simp [hχ, ha]
    · have : E a b = 0 := by
        obtain ⟨⟨m, h⟩, s⟩ := a
        obtain ⟨⟨m', h'⟩, s'⟩ := b
        rw [hE, Matrix.sub_apply]
        cases s <;> cases s'
        · rw [(hm_bd_same _ _ _ _ _ _ _ _).1, (hm_bd_same _ _ _ _ _ _ _ _).2, sub_zero]
        · have h0 : m ≠ 0 := by simpa using ha
          rw [hm_bd_A, bd_hm_A, step m h0, sub_self]
        · have h0 : m + 1 ≠ 0 := fun h => ha (by simpa using eq_neg_of_add_eq_zero_left h)
          have := hZo (m + 1) h0
          rw [add_sub_cancel_right] at this
          rw [hm_bd_B, bd_hm_B, this, sub_self]
        · rw [(hm_bd_same _ _ _ _ _ _ _ _).1, (hm_bd_same _ _ _ _ _ _ _ _).2, sub_zero]
      rw [this, mul_zero]
  set M : Matrix (TA P P) (TA P P) ℝ := hm (k 0) (fun _ => R) with hM
  set M' : Matrix (TA P P) (TA P P) ℝ := (bd F)ᵀ * (hm (k 0) Z * bd F) with hM'
  have hrank : (M - M').rank ≤ 2 * P := by
    have e : M - M' = (-(bd F)ᵀ) * E := by
      rw [hE, Matrix.neg_mul, Matrix.mul_sub, ← Matrix.mul_assoc (bd F)ᵀ (bd F), hU, Matrix.one_mul, neg_sub]
    rw [e]
    refine (rank_mul_le_right _ _).trans ?_
    rw [hsupp]
    refine (rank_mul_le_left _ _).trans ?_
    rw [rank_diagonal]
    have inj : Function.Injective fun a : {a // χ a ≠ 0} => (a.1.1.2, a.1.2) := by
      rintro ⟨⟨⟨m, h⟩, s⟩, ha⟩ ⟨⟨⟨m', h'⟩, s'⟩, hb⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h1 : m = if s then -1 else 0 := by
        by_contra hc
        exact ha (if_neg hc)
      have h3 : m' = if s then -1 else 0 := by
        by_contra hc
        exact hb (if_neg hc)
      subst h1 h3
      rfl
    have := Fintype.card_le_of_injective _ inj
    simpa [mul_comm] using this
  have hch : M'.charpoly = (Tor P P (swapF k)).charpoly := by
    rw [hM', charpoly_mul_comm, Matrix.mul_assoc, hU', Matrix.mul_one, hS]
  have hherm : M.IsHermitian := by rw [← hC]; exact Tor_herm _ _ _
  have hherm' : M'.IsHermitian := by
    have h1 : (hm (k 0) Z).IsHermitian := by rw [← hS]; exact Tor_herm _ _ _
    have := isHermitian_conjTranspose_mul_mul (bd F) h1
    rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] at this
  set ψ : ℝ → ℝ := fun x => max (D - x) 0 with hψ
  have hrb := hRB (TA P P) M M' (2 * P) ψ D hherm hherm' hrank
    (fun x _ y _ hxy => max_le_max (by linarith) le_rfl)
    (fun x hx => ⟨le_max_right _ _, max_le (by linarith) hD0⟩)
  have htr : trF (fun x => ψ |x|) M' = trF (fun x => ψ |x|) (Tor P P (swapF k)) := by
    unfold trF; rw [hch]
  -- on matrices with spectrum in [-D, D] the function is D - |x|
  have lin : ∀ t : Fld, (∀ x d, |t x d| ≤ k 0 + k 1 + k 2) →
      trF (fun x => ψ |x|) (Tor P P t) = (Fintype.card (TA P P) : ℝ) * D - trF (fun x => |x|) (Tor P P t) := by
    intro t ht
    have h := Tor_herm P P t
    have hb : ∀ i, |h.eigenvalues i| ≤ D := fun i =>
      eig_le h (fun a => Tor_row P P t (by have := hk 0; have := hk 1; have := hk 2; positivity) ht a) i
    rw [trF_eq _ h, trF_eq _ h]
    have : ∀ i, ψ |h.eigenvalues i| = D - |h.eigenvalues i| := fun i =>
      max_eq_left (by have := hb i; linarith)
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hk' : ∀ d, |k d| ≤ k 0 + k 1 + k 2 := by
    intro d
    rw [abs_of_pos (hk d)]
    have := hk 0; have := hk 1; have := hk 2
    fin_cases d <;> simp <;> linarith
  have l1 := lin (fun _ d => k d) (fun _ d => hk' d)
  have l2 := lin (swapF k) (fun x d => by
    unfold swapF
    split_ifs <;> exact hk' _)
  rw [htr, ← hC, l1, l2] at hrb
  rw [sub_sub_sub_cancel_left] at hrb
  refine hrb.trans ?_
  have h1 : 4 * D ≤ η * P := by
    have h3 : (P₀ : ℝ) ≤ P := by exact_mod_cast hP
    have := (div_le_iff₀ hη).1 (hP₀.trans h3)
    linarith
  have h4 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) P)
  push_cast
  nlinarith

end Gr.GrSwap

end

section

/-! I12: Bloch diagonalisation of the three-colour patterns. -/

namespace Gr.GrBloch
open Gr Matrix Finset
open scoped ComplexOrder ComplexConjugate

/-! ## Chiral matrices -/
section chiral
variable {n : Type} [Fintype n] [DecidableEq n]

theorem det_pos' (s : ℝ) (hs : 0 < s) (T : Matrix n n ℝ) : 0 < (s • (1 : Matrix n n ℝ) + T * Tᵀ).det := by
  have h : (s • (1 : Matrix n n ℝ) + T * Tᵀ).PosDef := by
    refine (PosDef.one.smul hs).add_posSemidef ?_
    have := posSemidef_self_mul_conjTranspose T
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  exact h.det_pos

theorem det_swap (s : ℝ) (hs : s ≠ 0) (T U : Matrix n n ℝ) :
    (s • (1 : Matrix n n ℝ) + U * T).det = (s • (1 : Matrix n n ℝ) + T * U).det := by
  have h : ∀ X Y : Matrix n n ℝ, s • (1 : Matrix n n ℝ) + X * Y = s • (1 + (s⁻¹ • X) * Y) := by
    intro X Y
    rw [smul_add, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [h U T, h T U, det_smul, det_smul, det_one_add_mul_comm, mul_smul_comm, smul_mul_assoc]

theorem ld_chiral (s : ℝ) (hs : 0 < s) (T : Matrix n n ℝ) :
    ld s (fromBlocks 0 T Tᵀ 0) = 2 * Real.log (s • (1 : Matrix n n ℝ) + T * Tᵀ).det := by
  have h : s • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) + fromBlocks 0 T Tᵀ 0 * fromBlocks 0 T Tᵀ 0 =
      fromBlocks (s • 1 + T * Tᵀ) 0 0 (s • 1 + Tᵀ * T) := by
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp
  unfold ld
  rw [h, det_fromBlocks_zero₂₁, det_swap s hs.ne' T Tᵀ, Real.log_mul (det_pos' s hs T).ne' (det_pos' s hs T).ne']
  ring
end chiral

/-! ## The ring matrices -/
variable {P : ℕ} [NeZero P]

abbrev C (P : ℕ) := ZMod P × ZMod P

def sumE (P : ℕ) : C P ⊕ C P ≃ TA P P where
  toFun := Sum.elim (fun p => (p, false)) (fun p => (p, true))
  invFun a := if a.2 then Sum.inr a.1 else Sum.inl a.1
  left_inv x := by cases x <;> rfl
  right_inv a := by obtain ⟨p, s⟩ := a; cases s <;> rfl

def Th (t : Fld) : Matrix (C P) (C P) ℝ :=
  Matrix.of fun p q => ∑ d : Fin 3, if q = nb d p then t (cel p) d else 0

theorem Tor_blocks (t : Fld) : (Tor P P t).submatrix (sumE P) (sumE P) = fromBlocks 0 (Th t) (Th t)ᵀ 0 := by
  ext a b
  cases a <;> cases b <;> simp [Tor, Th, sumE]

theorem ld_Tor (s : ℝ) (hs : 0 < s) (t : Fld) :
    ld s (Tor P P t) = 2 * Real.log (s • (1 : Matrix (C P) (C P) ℝ) + Th t * (Th t)ᵀ).det := by
  rw [← ld_submatrix s (Tor P P t) (sumE P), Tor_blocks, ld_chiral s hs]

/-! ## The tripled matrix -/
def Bm (P : ℕ) [NeZero P] (w : ZMod 3 → ℝ) : Matrix (C P × ZMod 3) (C P × ZMod 3) ℝ :=
  Matrix.of fun a b => ∑ d : Fin 3,
    if b.1 = nb d a.1 ∧ b.2 = a.2 - (d.val : ZMod 3) then w (a.2 + (d.val : ZMod 3)) else 0

variable (h3 : 3 ∣ P)

def col (p : C P) : ZMod 3 := ZMod.castHom h3 (ZMod 3) p.1 + ZMod.castHom h3 (ZMod 3) p.2

def lift (e : ZMod 3) : C P := ((e.val : ZMod P), 0)

theorem col_sub (q : C P) (e : ZMod 3) : col h3 (q - lift e) = col h3 q - e := by
  simp only [col, lift, Prod.fst_sub, Prod.snd_sub, sub_zero, map_sub, map_natCast, ZMod.natCast_zmod_val]
  ring

theorem col_nb (p : C P) (d : Fin 3) : col h3 (nb d p) = col h3 p - (d.val : ZMod 3) := by
  fin_cases d <;> simp [col, nb, map_sub, ZMod.cast_one h3] <;> ring

theorem nb_sub (p a : C P) (d : Fin 3) : nb d (p - a) = nb d p - a := by
  unfold nb
  split_ifs <;> ext <;> simp [sub_right_comm]

theorem colF_cel (w : ZMod 3 → ℝ) (p : C P) (d : Fin 3) :
    colF w (cel p) d = w (col h3 p + (d.val : ZMod 3)) := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  unfold colF
  congr 1
  simp only [col, cel, kappa, cons_val_zero, cons_val_one, ZMod.castHom_apply, ← ZMod.natCast_val]
  push_cast
  linear_combination (-(p.2.val : ZMod 3)) * h2

def phi : C P × ZMod 3 ≃ C P × ZMod 3 where
  toFun a := (a.1 - lift a.2, col h3 a.1)
  invFun b := (b.1 + lift (b.2 - col h3 b.1), b.2 - col h3 b.1)
  left_inv a := by
    obtain ⟨q, e⟩ := a
    have : col h3 q - col h3 (q - lift e) = e := by rw [col_sub]; ring
    simp only [this, sub_add_cancel]
  right_inv b := by
    obtain ⟨p, c⟩ := b
    have : col h3 (p + lift (c - col h3 p)) = c := by
      have := col_sub h3 (p + lift (c - col h3 p)) (c - col h3 p)
      rw [add_sub_cancel_right] at this
      linear_combination -this
    simp only [add_sub_cancel_right, this]

theorem Bm_phi (w : ZMod 3 → ℝ) :
    (Bm P w).submatrix (phi h3) (phi h3) = blockDiagonal (fun _ : ZMod 3 => Th (colF w)) := by
  ext ⟨p, e⟩ ⟨q, f⟩
  simp only [submatrix_apply, blockDiagonal_apply, phi, Equiv.coe_fn_mk, Bm, Th, of_apply]
  split_ifs with hef
  · subst hef
    refine sum_congr rfl fun d _ => ?_
    rw [colF_cel h3]
    refine if_congr ?_ rfl rfl
    rw [nb_sub, sub_left_inj]
    refine and_iff_left_of_imp fun h => ?_
    rw [h, col_nb]
  · refine sum_eq_zero fun d _ => if_neg fun h => hef ?_
    have := congrArg (col h3) h.1
    rw [nb_sub, col_sub, col_sub, col_nb, h.2] at this
    linear_combination this

theorem det_Bm (w : ZMod 3 → ℝ) (s : ℝ) (h3 : 3 ∣ P) :
    (s • (1 : Matrix (C P × ZMod 3) (C P × ZMod 3) ℝ) + Bm P w * (Bm P w)ᵀ).det =
      (s • (1 : Matrix (C P) (C P) ℝ) + Th (colF w) * (Th (colF w))ᵀ).det ^ 3 := by
  have h : (s • (1 : Matrix (C P × ZMod 3) (C P × ZMod 3) ℝ) + Bm P w * (Bm P w)ᵀ).submatrix (phi h3) (phi h3) =
      blockDiagonal (fun _ : ZMod 3 => s • (1 : Matrix (C P) (C P) ℝ) + Th (colF w) * (Th (colF w))ᵀ) := by
    have e1 : (s • (1 : Matrix (C P × ZMod 3) (C P × ZMod 3) ℝ)).submatrix (phi h3) (phi h3) = s • 1 := by
      ext i j
      simp [one_apply]
    rw [submatrix_add, Pi.add_apply, Pi.add_apply, e1, ← submatrix_mul_equiv (e₂ := phi h3),
      ← transpose_submatrix, Bm_phi, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_one,
      ← blockDiagonal_smul, ← blockDiagonal_add]
    rfl
  rw [← det_submatrix_equiv_self (phi h3), h, det_blockDiagonal, prod_const, card_univ, ZMod.card]

/-! ## Fourier -/
noncomputable def ch (a : ZMod P) : ℂ := ZMod.stdAddChar a
theorem ch_add (a b : ZMod P) : ch (a + b) = ch a * ch b := AddChar.map_add_eq_mul _ _ _
theorem ch_zero : ch (0 : ZMod P) = 1 := AddChar.map_zero_eq_one _
theorem ch_neg_mul (a : ZMod P) : ch (-a) * ch a = 1 := by rw [← ch_add, neg_add_cancel, ch_zero]
theorem ch_ne (a : ZMod P) : ch a ≠ 0 := by
  intro h
  have := ch_neg_mul a
  rw [h, mul_zero] at this
  exact zero_ne_one this
theorem ch_neg (a : ZMod P) : ch (-a) = (ch a)⁻¹ := eq_inv_of_mul_eq_one_left (ch_neg_mul a)
theorem conj_ch (a : ZMod P) : conj (ch a) = (ch a)⁻¹ := by
  have h : ‖ch a‖ = 1 := by
    unfold ch
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  exact (Complex.inv_eq_conj h).symm
theorem sum_ch (a : ZMod P) : ∑ j : ZMod P, ch (j * a) = if a = 0 then (P : ℂ) else 0 := by
  have h := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar P)
  unfold ch
  rw [h]
  split_ifs <;> simp [ZMod.card]

def pr (k p : C P) : ZMod P := k.1 * p.1 + k.2 * p.2
noncomputable def F0 (P : ℕ) [NeZero P] : Matrix (C P) (C P) ℂ := Matrix.of fun p k => ch (pr k p)

theorem F0_det : (F0 P).det ≠ 0 := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P)
  have h : F0 P * (F0 P)ᴴ = ((P : ℂ) * P) • 1 := by
    ext p q
    have e : ∀ k : C P, F0 P p k * (F0 P)ᴴ k q = ch (k.1 * (p.1 - q.1)) * ch (k.2 * (p.2 - q.2)) := by
      intro k
      simp only [F0, conjTranspose_apply, of_apply, RCLike.star_def, conj_ch, ← ch_neg, ← ch_add]
      congr 1; unfold pr; ring
    simp only [mul_apply, e, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, sum_ch, sub_eq_zero,
      Matrix.smul_apply, one_apply, Prod.ext_iff, smul_eq_mul]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, one_apply, Prod.ext_iff]
  intro h0
  have := congrArg Matrix.det h
  rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
  exact pow_ne_zero _ (mul_ne_zero hP hP) this.symm

def del (d : Fin 3) : C P := if d = 0 then 0 else if d = 1 then (-1, 0) else (-1, -1)
theorem nb_del (d : Fin 3) (p : C P) : nb d p = p + del d := by
  unfold nb del
  split_ifs <;> ext <;> simp [sub_eq_add_neg]
noncomputable def u (k : C P) (d : Fin 3) : ℂ := ch (pr k (del d))
theorem ch_nb (k p : C P) (d : Fin 3) : ch (pr k (nb d p)) = ch (pr k p) * u k d := by
  unfold u
  rw [← ch_add, nb_del]
  congr 1; simp only [pr, Prod.fst_add, Prod.snd_add]; ring

noncomputable def K (w : ZMod 3 → ℝ) (k : C P) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  Matrix.of fun c c' => ∑ d : Fin 3,
    if c' = c - (d.val : ZMod 3) then (w (c + (d.val : ZMod 3)) : ℂ) * u k d else 0

noncomputable def FF (P : ℕ) [NeZero P] : Matrix (C P × ZMod 3) (C P × ZMod 3) ℂ :=
  blockDiagonal (fun _ : ZMod 3 => F0 P)
noncomputable def DD (w : ZMod 3 → ℝ) : Matrix (C P × ZMod 3) (C P × ZMod 3) ℂ :=
  (blockDiagonal (K (P := P) w)).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)
noncomputable def Bc (P : ℕ) [NeZero P] (w : ZMod 3 → ℝ) : Matrix (C P × ZMod 3) (C P × ZMod 3) ℂ :=
  (Bm P w).map Complex.ofRealHom

theorem FF_mul (M : C P → Matrix (ZMod 3) (ZMod 3) ℂ) (p k : C P) (c c' : ZMod 3) :
    (FF P * (blockDiagonal M).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)) (p, c) (k, c') =
      ch (pr k p) * M k c c' := by
  rw [mul_apply, Fintype.sum_prod_type, sum_eq_single k, sum_eq_single c]
  · simp [FF, F0, blockDiagonal_apply]
  · intro x _ hx
    simp [FF, blockDiagonal_apply, Ne.symm hx]
  · intro h; exact absurd (mem_univ _) h
  · intro x _ hx
    refine sum_eq_zero fun y _ => ?_
    simp [blockDiagonal_apply, hx]
  · intro h; exact absurd (mem_univ _) h

theorem Bc_FF (w : ZMod 3 → ℝ) : Bc P w * FF P = FF P * DD w := by
  ext ⟨p, c⟩ ⟨k, c'⟩
  unfold DD
  rw [FF_mul, mul_apply, Fintype.sum_prod_type]
  simp only [FF, F0, blockDiagonal_apply, of_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  simp only [Bc, Bm, K, map_apply, of_apply, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_eq_single (nb d p)]
  · simp only [true_and]
    split_ifs
    · rw [ch_nb, Complex.ofRealHom_eq_coe]; ring
    · simp
  · intro q _ hq
    simp [hq]
  · intro h; exact absurd (mem_univ _) h

theorem Bt_FF (w : ZMod 3 → ℝ) : (Bc P w)ᴴ * FF P = FF P * (DD w)ᴴ := by
  ext ⟨p, c⟩ ⟨k, c'⟩
  unfold DD
  rw [conjTranspose_submatrix, blockDiagonal_conjTranspose, FF_mul, mul_apply, Fintype.sum_prod_type]
  simp only [FF, F0, blockDiagonal_apply, of_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  simp only [Bc, Bm, K, conjTranspose_apply, map_apply, of_apply, map_sum, star_sum, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_eq_single (p - del d)]
  · have e : p = nb d (p - del d) := by rw [nb_del, sub_add_cancel]
    have e2 : ch (pr k (p - del d)) = ch (pr k p) * (u k d)⁻¹ := by
      unfold u
      rw [← ch_neg, ← ch_add]
      congr 1; simp only [pr, Prod.fst_sub, Prod.snd_sub]; ring
    simp only [← e, true_and]
    split_ifs
    · rw [e2, Complex.ofRealHom_eq_coe]
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      unfold u
      rw [conj_ch]; ring
    · simp
  · intro q _ hq
    have : ¬ p = nb d q := fun h => hq (by rw [h, nb_del, add_sub_cancel_right])
    simp [this]
  · intro h; exact absurd (mem_univ _) h

/-! ## The 3 x 3 determinant -/
theorem det3 (s p q r : ℝ) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (zr zi : ℝ)
    (hr : (zr : ℂ) = 3 - ((a⁻¹ * b⁻¹ + a * b) + (a ^ 2 * b⁻¹ + b * (a⁻¹) ^ 2) + (b ^ 2 * a⁻¹ + a * (b⁻¹) ^ 2)) / 2)
    (hi : (zi : ℂ) * (2 * Complex.I) =
      (a⁻¹ * b⁻¹ - a * b) + (a ^ 2 * b⁻¹ - b * (a⁻¹) ^ 2) + (b ^ 2 * a⁻¹ - a * (b⁻¹) ^ 2)) :
    ((s : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
      !![(p : ℂ), r * b, q * a; r * a, q, p * b; q * b, p * a, r] *
      !![(p : ℂ), r * a⁻¹, q * b⁻¹; r * b⁻¹, q, p * a⁻¹; q * a⁻¹, p * b⁻¹, r]).det = (cub s p q r zr zi : ℂ) := by
  have hz : (zi : ℂ) ^ 2 = -(((a⁻¹ * b⁻¹ - a * b) + (a ^ 2 * b⁻¹ - b * (a⁻¹) ^ 2) +
      (b ^ 2 * a⁻¹ - a * (b⁻¹) ^ 2)) ^ 2) / 4 := by
    rw [← hi]
    linear_combination ((zi : ℂ) ^ 2) * Complex.I_sq
  have hc : (cub s p q r zr zi : ℂ) = (s : ℂ) ^ 3 + 3 * ((p : ℂ) ^ 2 + q ^ 2 + r ^ 2) * s ^ 2 +
      (3 * ((p : ℂ) ^ 2 + q ^ 2 + r ^ 2) ^ 2 - 3 * ((p : ℂ) * q + q * r + r * p) ^ 2 +
        2 * ((p : ℂ) + q + r) * (p * q * r) * zr) * s +
      (((p : ℂ) + q + r) * (p ^ 2 + q ^ 2 + r ^ 2 - (p * q + q * r + r * p)) + p * q * r * zr) ^ 2 +
      ((p : ℂ) * q * r) ^ 2 * (zi : ℂ) ^ 2 := by
    unfold cub; push_cast; ring
  rw [hc, hz, hr, det_fin_three]
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply]
  field_simp
  ring

theorem ph_exp (k : C P) (j : Fin 3) (m : ZMod P) (z : ℤ) (hz : (z : ZMod P) = m)
    (hph : ph P k j = 2 * Real.pi / P * z) :
    (Real.cos (ph P k j) : ℂ) = (ch m + (ch m)⁻¹) / 2 ∧
    (Real.sin (ph P k j) : ℂ) * (2 * Complex.I) = ch m - (ch m)⁻¹ := by
  have h1 : ch m = Complex.exp ((ph P k j : ℂ) * Complex.I) := by
    rw [← hz, ch, ZMod.stdAddChar_coe, hph]
    congr 1; push_cast; ring
  rw [h1, ← Complex.exp_neg, ← neg_mul, Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.sin]
  refine ⟨rfl, ?_⟩
  linear_combination (Complex.exp (-(ph P k j : ℂ) * Complex.I) - Complex.exp ((ph P k j : ℂ) * Complex.I)) * Complex.I_sq

theorem star_circ (p q r : ℝ) (a b : ℂ) (ha : conj a = a⁻¹) (hb : conj b = b⁻¹) :
    (!![(p : ℂ), r * b, q * a; r * a, q, p * b; q * b, p * a, r] : Matrix (Fin 3) (Fin 3) ℂ)ᴴ =
      !![(p : ℂ), r * a⁻¹, q * b⁻¹; r * b⁻¹, q, p * a⁻¹; q * a⁻¹, p * b⁻¹, r] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb]

theorem det_K (w : ZMod 3 → ℝ) (s : ℝ) (k : C P) :
    ((s : ℂ) • (1 : Matrix (ZMod 3) (ZMod 3) ℂ) + K w k * (K w k)ᴴ).det =
      (cub s (w 0) (w 1) (w 2) (3 - ∑ j, Real.cos (ph P k j)) (∑ j, Real.sin (ph P k j)) : ℂ) := by
  set a := u k 1 with ha
  set b := u k 2 with hb
  have a0 : a ≠ 0 := ch_ne _
  have b0 : b ≠ 0 := ch_ne _
  have u0 : u k 0 = 1 := by
    have : pr k (del (P := P) 0) = 0 := by simp [pr, del]
    rw [u, this, ch_zero]
  have ea : a = ch (-k.1) := by
    rw [ha, u]; congr 1; simp [pr, del]
  have eb : b = ch (-k.1 + -k.2) := by
    rw [hb, u]; congr 1
    have : del (P := P) 2 = (-1, -1) := by
      unfold del; rw [if_neg (by decide), if_neg (by decide)]
    rw [this]; simp [pr]
  have m0 : ch (k.1 + k.1 + k.2) = a⁻¹ * b⁻¹ := by
    rw [ea, eb, ← ch_neg, ← ch_neg, ← ch_add]; congr 1; ring
  have m1 : ch (-k.1 + k.2) = a ^ 2 * b⁻¹ := by
    rw [ea, eb, sq, ← ch_neg, ← ch_add, ← ch_add]; congr 1; ring
  have m2 : ch (-k.1 - k.2 - k.2) = b ^ 2 * a⁻¹ := by
    rw [ea, eb, sq, ← ch_neg, ← ch_add, ← ch_add]; congr 1; ring
  have h0 := ph_exp k 0 (k.1 + k.1 + k.2) (2 * (k.1.val : ℤ) + k.2.val)
    (by push_cast; simp only [ZMod.natCast_zmod_val]; ring) (by simp [ph])
  have h1 := ph_exp k 1 (-k.1 + k.2) (-(k.1.val : ℤ) + k.2.val)
    (by push_cast; simp only [ZMod.natCast_zmod_val]) (by simp [ph])
  have h2 := ph_exp k 2 (-k.1 - k.2 - k.2) (-(k.1.val : ℤ) - 2 * k.2.val)
    (by push_cast; simp only [ZMod.natCast_zmod_val]; ring) (by simp [ph])
  have eK : K w k = !![(w 0 : ℂ), w 2 * b, w 1 * a; w 2 * a, w 1, w 0 * b; w 1 * b, w 0 * a, w 2] := by
    have key : ∀ c c' : Fin 3, (show Matrix (Fin 3) (Fin 3) ℂ from K w k) c c' =
        (if c' = c then (w (show ZMod 3 from c) : ℂ) else 0) +
        (if c' = c - 1 then (w ((show ZMod 3 from c) + 1) : ℂ) * a else 0) +
        (if c' = c - 2 then (w ((show ZMod 3 from c) + 2) : ℂ) * b else 0) := by
      intro c c'
      have v0 : (((0 : Fin 3).val : ℕ) : ZMod 3) = 0 := by decide
      have v1 : (((1 : Fin 3).val : ℕ) : ZMod 3) = 1 := by decide
      have v2 : (((2 : Fin 3).val : ℕ) : ZMod 3) = 2 := by decide
      simp only [K, of_apply, Fin.sum_univ_three, v0, v1, v2, u0, mul_one, ← ha, ← hb, sub_zero, add_zero]
      rfl
    refine Matrix.ext fun (i j : Fin 3) => ?_
    refine (key i j).trans ?_
    fin_cases i <;> fin_cases j <;> simp [show (-1 : Fin 3) = 2 by decide, show (-2 : Fin 3) = 1 by decide,
      show (1 : Fin 3) - 2 = 2 by decide, show (2 : Fin 3) - 1 = 1 by decide] <;> first | rfl | exact Or.inl rfl
  have eH : (K w k)ᴴ = !![(w 0 : ℂ), w 2 * a⁻¹, w 1 * b⁻¹; w 2 * b⁻¹, w 1, w 0 * a⁻¹; w 1 * a⁻¹, w 0 * b⁻¹, w 2] := by
    rw [eK]
    exact star_circ _ _ _ a b (conj_ch _) (conj_ch _)
  rw [eH, eK]
  refine det3 s (w 0) (w 1) (w 2) a b a0 b0 _ _ ?_ ?_
  · push_cast [Fin.sum_univ_three] at h0 h1 h2 ⊢
    rw [h0.1, h1.1, h2.1, m0, m1, m2]
    simp only [mul_inv, inv_inv, inv_pow]
    ring
  · push_cast [Fin.sum_univ_three] at h0 h1 h2 ⊢
    rw [add_mul, add_mul, h0.2, h1.2, h2.2, m0, m1, m2]
    simp only [mul_inv, inv_inv, inv_pow]
    ring

theorem det_Bm_prod (w : ZMod 3 → ℝ) (s : ℝ) :
    (s • (1 : Matrix (C P × ZMod 3) (C P × ZMod 3) ℝ) + Bm P w * (Bm P w)ᵀ).det =
      ∏ k : C P, cub s (w 0) (w 1) (w 2) (3 - ∑ j, Real.cos (ph P k j)) (∑ j, Real.sin (ph P k j)) := by
  have hF : (FF P).det ≠ 0 := by
    rw [FF, det_blockDiagonal, prod_const]
    exact pow_ne_zero _ F0_det
  have hmap : (s • (1 : Matrix (C P × ZMod 3) (C P × ZMod 3) ℝ) + Bm P w * (Bm P w)ᵀ).map Complex.ofRealHom =
      (s : ℂ) • 1 + Bc P w * (Bc P w)ᴴ := by
    have e : (Bc P w)ᴴ = (Bm P w)ᵀ.map Complex.ofRealHom := by
      ext i j; simp [Bc, conjTranspose_apply]
    rw [e, Bc, ← Matrix.map_mul, Matrix.map_add _ (map_add Complex.ofRealHom)]
    congr 1
    ext i j
    simp [one_apply, apply_ite Complex.ofReal]
  have hint : ((s : ℂ) • 1 + Bc P w * (Bc P w)ᴴ) * FF P = FF P * ((s : ℂ) • 1 + DD w * (DD w)ᴴ) := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Matrix.mul_assoc, Bt_FF,
      ← Matrix.mul_assoc, Bc_FF, Matrix.mul_assoc]
  have hdet : ((s : ℂ) • 1 + Bc P w * (Bc P w)ᴴ).det = ((s : ℂ) • 1 + DD (P := P) w * (DD w)ᴴ).det := by
    have := congrArg Matrix.det hint
    rw [det_mul, det_mul, mul_comm (FF P).det] at this
    exact mul_right_cancel₀ hF this
  have hD : (s : ℂ) • 1 + DD (P := P) w * (DD w)ᴴ =
      (blockDiagonal (fun k : C P => (s : ℂ) • 1 + K w k * (K w k)ᴴ)).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    have e1 : ((s : ℂ) • (1 : Matrix (ZMod 3 × C P) (ZMod 3 × C P) ℂ)).submatrix
        (Equiv.prodComm (C P) (ZMod 3)) (Equiv.prodComm (C P) (ZMod 3)) = (s : ℂ) • 1 := by
      ext i j
      simp [one_apply]
    unfold DD
    rw [conjTranspose_submatrix, blockDiagonal_conjTranspose, submatrix_mul_equiv, ← blockDiagonal_mul, ← e1,
      ← blockDiagonal_one, ← blockDiagonal_smul]
    change _ = (blockDiagonal (((s : ℂ) • (1 : C P → Matrix (ZMod 3) (ZMod 3) ℂ)) +
      fun k => K w k * (K w k)ᴴ)).submatrix _ _
    rw [blockDiagonal_add, submatrix_add]
    rfl
  apply Complex.ofReal_injective
  have h1 := RingHom.map_det Complex.ofRealHom
    (s • (1 : Matrix (C P × ZMod 3) (C P × ZMod 3) ℝ) + Bm P w * (Bm P w)ᵀ)
  rw [RingHom.mapMatrix_apply, hmap, hdet, hD, det_submatrix_equiv_self, det_blockDiagonal] at h1
  rw [Complex.ofReal_prod]
  exact h1.trans (prod_congr rfl fun k _ => det_K w s k)

theorem blochCol : BlochCol := by
  intro P _ w s h3 hs
  have h := det_Bm_prod (P := P) w s
  have hpos : 0 < (s • (1 : Matrix (C P × ZMod 3) (C P × ZMod 3) ℝ) + Bm P w * (Bm P w)ᵀ).det := det_pos' s hs _
  have hne := hpos.ne'
  rw [h, prod_ne_zero_iff] at hne
  rw [← Real.log_prod hne, ← h, det_Bm w s h3, Real.log_pow, ld_Tor s hs]
  push_cast
  ring

end Gr.GrBloch

end

section

/-! I13: three different colour amplitudes are never optimal. -/

namespace Gr.GrGain
open Gr

/-- Three distinct positive numbers: the product can be raised keeping the other symmetric functions. -/
theorem roots_sorted (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    ∃ δ x y z : ℝ, 0 < δ ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = a + b + c ∧
      x * y + y * z + z * x = a * b + b * c + c * a ∧ x * y * z = a * b * c + δ := by
  set f : ℝ → ℝ := fun X => (X - a) * (X - b) * (X - c) with hf
  set m := (a + b) / 2 with hm
  set n := (b + c) / 2 with hn
  have h1 : 0 < f m := by
    have e1 : 0 < m - a := by rw [hm]; linarith
    have e2 : m - b < 0 := by rw [hm]; linarith
    have e3 : m - c < 0 := by rw [hm]; linarith
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg e1 e2) e3
  have h2 : f n < 0 := by
    have e1 : 0 < n - a := by rw [hn]; linarith
    have e2 : 0 < n - b := by rw [hn]; linarith
    have e3 : n - c < 0 := by rw [hn]; linarith
    exact mul_neg_of_pos_of_neg (mul_pos e1 e2) e3
  have h3 : 1 ≤ f (c + 1) := by
    have e1 : 1 ≤ c + 1 - a := by linarith
    have e2 : 1 ≤ c + 1 - b := by linarith
    have e3 : c + 1 - c = 1 := by ring
    simp only [hf, e3, mul_one]
    exact one_le_mul_of_one_le_of_one_le e1 e2
  set δ := min (f m) 1 / 2 with hδ
  have hδ0 : 0 < δ := by
    have := lt_min h1 one_pos
    positivity
  have hδm : δ < f m := by
    have := min_le_left (f m) 1
    have := lt_min h1 one_pos
    rw [hδ]; linarith
  have hδ1 : δ < 1 := by
    have := min_le_right (f m) 1
    rw [hδ]; linarith
  set g : ℝ → ℝ := fun X => f X - δ with hg
  have hc : Continuous g := by
    rw [hg, hf]; fun_prop
  have g0 : g 0 < 0 := by
    have : f 0 = -(a * b * c) := by simp only [hf]; ring
    have : 0 < a * b * c := by
      have : 0 < b := by linarith
      have : 0 < c := by linarith
      positivity
    simp only [hg]; linarith
  have gm : 0 < g m := by simp only [hg]; linarith
  have gn : g n < 0 := by simp only [hg]; linarith
  have gc : 0 < g (c + 1) := by simp only [hg]; linarith
  have m0 : 0 ≤ m := by rw [hm]; linarith
  have mn : m ≤ n := by rw [hm, hn]; linarith
  have nc : n ≤ c + 1 := by rw [hn]; linarith
  obtain ⟨x, hx, gx⟩ := intermediate_value_Ioo m0 hc.continuousOn ⟨g0, gm⟩
  obtain ⟨y, hy, gy⟩ := intermediate_value_Ioo' mn hc.continuousOn ⟨gn, gm⟩
  obtain ⟨z, hz, gz⟩ := intermediate_value_Ioo nc hc.continuousOn ⟨gn, gc⟩
  have x0 : 0 < x := hx.1
  have xy : x < y := lt_trans hx.2 hy.1
  have yz : y < z := lt_trans hy.2 hz.1
  simp only [hg, hf] at gx gy gz
  set e1 := a + b + c with he1
  set e2 := a * b + b * c + c * a with he2
  have q : ∀ u v : ℝ, (u - a) * (u - b) * (u - c) - δ = 0 → (v - a) * (v - b) * (v - c) - δ = 0 → u < v →
      u ^ 2 + u * v + v ^ 2 - e1 * (u + v) + e2 = 0 := by
    intro u v hu hv huv
    have : (v - u) * (u ^ 2 + u * v + v ^ 2 - e1 * (u + v) + e2) = 0 := by
      rw [he1, he2]; linear_combination hv - hu
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have qxy := q x y gx gy xy
  have qxz := q x z gx gz (lt_trans xy yz)
  have s1 : x + y + z = e1 := by
    have : (z - y) * (x + y + z - e1) = 0 := by linear_combination qxz - qxy
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have s2 : x * y + y * z + z * x = e2 := by
    linear_combination (x + y) * s1 - qxy
  have s3 : x * y * z = a * b * c + δ := by
    have : (x - a) * (x - b) * (x - c) = x ^ 3 - e1 * x ^ 2 + e2 * x - a * b * c := by
      rw [he1, he2]; ring
    rw [this, ← s1, ← s2] at gx
    linear_combination gx
  exact ⟨δ, x, y, z, hδ0, x0, lt_trans x0 xy, lt_trans x0 (lt_trans xy yz), s1, s2, s3⟩

theorem roots (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (h1 : p ≠ q) (h2 : q ≠ r) (h3 : p ≠ r) :
    ∃ δ x y z : ℝ, 0 < δ ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p + q + r ∧
      x * y + y * z + z * x = p * q + q * r + r * p ∧ x * y * z = p * q * r + δ := by
  have key : ∀ a b c : ℝ, 0 < a → a < b → b < c → a + b + c = p + q + r →
      a * b + b * c + c * a = p * q + q * r + r * p → a * b * c = p * q * r →
      ∃ δ x y z : ℝ, 0 < δ ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p + q + r ∧
        x * y + y * z + z * x = p * q + q * r + r * p ∧ x * y * z = p * q * r + δ := by
    intro a b c ha hab hbc e1 e2 e3
    rw [← e1, ← e2, ← e3]
    exact roots_sorted a b c ha hab hbc
  rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
    rcases lt_or_gt_of_ne h3 with c | c
  all_goals first
    | (exfalso; linarith)
    | exact key p q r hp a b rfl rfl rfl
    | exact key p r q hp c b (by ring) (by ring) (by ring)
    | exact key q p r hq a c (by ring) (by ring) (by ring)
    | exact key q r p hq b c (by ring) (by ring) (by ring)
    | exact key r p q hr c a (by ring) (by ring) (by ring)
    | exact key r q p hr b a (by ring) (by ring) (by ring)

theorem char_sum (P : ℕ) [NeZero P] (c : ZMod P) (hc : c ≠ 0) : ∑ x : ZMod P, ZMod.stdAddChar (c * x) = (0 : ℂ) := by
  have := AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar P)
  rw [if_neg hc] at this
  simpa [mul_comm] using this

theorem cos_sum (P : ℕ) [NeZero P] (a b : ℤ) (h : (a : ZMod P) ≠ 0 ∨ (b : ZMod P) ≠ 0) :
    ∑ k : ZMod P × ZMod P, Real.cos (2 * Real.pi / P * ((a : ℝ) * k.1.val + (b : ℝ) * k.2.val)) = 0 := by
  have e : ∀ k : ZMod P × ZMod P, Real.cos (2 * Real.pi / P * ((a : ℝ) * k.1.val + (b : ℝ) * k.2.val)) =
      (ZMod.stdAddChar ((a : ZMod P) * k.1) * ZMod.stdAddChar ((b : ZMod P) * k.2) : ℂ).re := by
    intro k
    have hk : (a : ZMod P) * k.1 + (b : ZMod P) * k.2 = ((a * (k.1.val : ℤ) + b * (k.2.val : ℤ) : ℤ) : ZMod P) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [← AddChar.map_add_eq_mul, hk, ZMod.stdAddChar_coe, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  simp only [e]
  rw [← Complex.re_sum, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  rcases h with h | h
  · rw [char_sum P _ h, zero_mul, Complex.zero_re]
  · rw [char_sum P _ h, mul_zero, Complex.zero_re]

theorem zr_sum (P : ℕ) [NeZero P] (h3 : 3 ∣ P) :
    ∑ k : ZMod P × ZMod P, (3 - ∑ j, Real.cos (ph P k j)) = 3 * (P : ℝ) ^ 2 := by
  have hP : 3 ≤ P := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne P)) h3
  have : Fact (1 < P) := ⟨by omega⟩
  have one : ((1 : ℤ) : ZMod P) ≠ 0 := by simp
  have none : ((-1 : ℤ) : ZMod P) ≠ 0 := by simp
  have c : ∀ j : Fin 3, ∑ k : ZMod P × ZMod P, Real.cos (ph P k j) = 0 := by
    intro j
    fin_cases j
    · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (cos_sum P 2 1 (Or.inr one))
      simp [ph]
    · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (cos_sum P (-1) 1 (Or.inr one))
      simp [ph]
    · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (cos_sum P (-1) (-2) (Or.inl none))
      simp [ph, sub_eq_add_neg]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp only [c, Finset.sum_const_zero, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

theorem sq_le (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 ≤ x ^ 2 + y ^ 2 + z ^ 2 - (x * y + y * z + z * x) ∧
    0 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 3 * (x * y + y * z + z * x) ^ 2 := by
  have h : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2 - (x * y + y * z + z * x) := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  refine ⟨h, ?_⟩
  have h2 : 0 ≤ x * y + y * z + z * x := by positivity
  have := pow_le_pow_left₀ h2 (sub_nonneg.1 h) 2
  linarith

theorem cub_pos (s x y z zr zi : ℝ) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hr : 0 ≤ zr) :
    0 < cub s x y z zr zi := by
  have h := (sq_le x y z hx hy hz).2
  unfold cub
  have : 0 ≤ 2 * (x + y + z) * (x * y * z) * zr := by positivity
  have : 0 < s ^ 3 := by positivity
  have : 0 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) * s ^ 2 := by positivity
  have : 0 ≤ (3 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 3 * (x * y + y * z + z * x) ^ 2 +
      2 * (x + y + z) * (x * y * z) * zr) * s := mul_nonneg (by linarith) hs.le
  positivity

theorem cub_le (s x y z zr zi : ℝ) (hs : 0 ≤ s) (hs5 : s ≤ 5) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hr : 0 ≤ zr) (hr6 : zr ≤ 6) (hi : |zi| ≤ 3) : cub s x y z zr zi ≤ cub 5 x y z 6 3 := by
  obtain ⟨h1, h2⟩ := sq_le x y z hx hy hz
  have hi2 : (x * y * z * zi) ^ 2 ≤ (x * y * z * 3) ^ 2 := by
    rw [mul_pow, mul_pow _ (3 : ℝ)]
    refine mul_le_mul_of_nonneg_left (sq_le_sq.2 ?_) (sq_nonneg _)
    simpa using hi
  have hc : 0 ≤ (x + y + z) * (x ^ 2 + y ^ 2 + z ^ 2 - (x * y + y * z + z * x)) :=
    mul_nonneg (by positivity) h1
  unfold cub
  gcongr

theorem gain (s p q r x y z δ zr zi : ℝ) (hs : 1 ≤ s) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hδ : 0 < δ) (h1 : x + y + z = p + q + r)
    (h2 : x * y + y * z + z * x = p * q + q * r + r * p) (h3 : x * y * z = p * q * r + δ) (hzr : 0 ≤ zr) :
    2 * (p + q + r) * δ * zr ≤ cub s x y z zr zi - cub s p q r zr zi := by
  have hS : x ^ 2 + y ^ 2 + z ^ 2 = p ^ 2 + q ^ 2 + r ^ 2 := by
    linear_combination (x + y + z + p + q + r) * h1 - 2 * h2
  unfold cub
  rw [hS, h1, h2, h3]
  have hc : 0 ≤ (p + q + r) * (p ^ 2 + q ^ 2 + r ^ 2 - (p * q + q * r + r * p)) :=
    mul_nonneg (by positivity) (sq_le p q r hp hq hr).1
  set c := (p + q + r) * (p ^ 2 + q ^ 2 + r ^ 2 - (p * q + q * r + r * p))
  have hW : 0 < p * q * r := by positivity
  set W := p * q * r
  set E := p + q + r with hE
  have hE0 : 0 ≤ E := by positivity
  have a : 2 * E * δ * zr ≤ 2 * E * δ * zr * s := le_mul_of_one_le_right (by positivity) hs
  have b : (c + W * zr) ^ 2 ≤ (c + (W + δ) * zr) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    gcongr
    linarith
  have d : (W * zi) ^ 2 ≤ ((W + δ) * zi) ^ 2 := by
    rw [mul_pow W, mul_pow (W + δ)]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW.le (le_add_of_nonneg_right hδ.le) 2) (sq_nonneg _)
  linear_combination a + b + d

theorem qe_bounds (ε x : ℝ) (hε : 0 ≤ ε) : |x| ≤ qe ε x ∧ qe ε x ≤ |x| + ε := by
  unfold qe
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · rw [Real.sqrt_le_left (by positivity)]
    have := mul_nonneg (abs_nonneg x) hε
    nlinarith [sq_abs x]

theorem colGain (h1 : BlochCol) (h2 : LogToSqrt) : ColGain := by
  intro w hw n01 n12 n02
  obtain ⟨δ, x, y, z, hδ, hx, hy, hz, e1, e2, e3⟩ :=
    roots (w 0) (w 1) (w 2) (hw 0) (hw 1) (hw 2) n01 n12 n02
  have hp := hw 0
  have hq := hw 1
  have hr := hw 2
  set w' : ZMod 3 → ℝ := ![x, y, z] with hw'
  have w0 : w' 0 = x := rfl
  have w1 : w' 1 = y := rfl
  have w2 : w' 2 = z := rfl
  set K := cub 5 x y z 6 3 with hK
  have hK0 : 0 < K := cub_pos 5 x y z 6 3 (by norm_num) hx hy hz (by norm_num)
  set E := w 0 + w 1 + w 2 with hE
  have hE0 : 0 < E := by positivity
  refine ⟨w', E * δ / K, by positivity, ?_, ?_⟩
  · have s : ∀ v : ZMod 3 → ℝ, ∑ j, (v j - 1) ^ 2 = (v 0 - 1) ^ 2 + (v 1 - 1) ^ 2 + (v 2 - 1) ^ 2 :=
      fun v => Fin.sum_univ_three fun j : Fin 3 => (v j - 1) ^ 2
    rw [s, s, w0, w1, w2]
    linear_combination (x + y + z + w 0 + w 1 + w 2 - 2) * e1 - 2 * e2
  intro P _ h3
  set M := Tor P P (colF w) with hM
  set M' := Tor P P (colF w') with hM'
  have hH : M.IsHermitian := Tor_herm _ _ _
  have hH' : M'.IsHermitian := Tor_herm _ _ _
  have zr0 : ∀ k : ZMod P × ZMod P, 0 ≤ 3 - ∑ j, Real.cos (ph P k j) := fun k => by
    rw [Fin.sum_univ_three]
    linarith [Real.cos_le_one (ph P k 0), Real.cos_le_one (ph P k 1), Real.cos_le_one (ph P k 2)]
  have zr6 : ∀ k : ZMod P × ZMod P, 3 - ∑ j, Real.cos (ph P k j) ≤ 6 := fun k => by
    rw [Fin.sum_univ_three]
    linarith [Real.neg_one_le_cos (ph P k 0), Real.neg_one_le_cos (ph P k 1), Real.neg_one_le_cos (ph P k 2)]
  have zi3 : ∀ k : ZMod P × ZMod P, |∑ j, Real.sin (ph P k j)| ≤ 3 := fun k => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => Real.abs_sin_le_one _).trans ?_
    simp
  have step : ∀ s : ℝ, 0 < s → ∀ k : ZMod P × ZMod P, ∀ g : ℝ,
      2 * E * δ * (3 - ∑ j, Real.cos (ph P k j)) ≤ g → 1 ≤ s → s ≤ 5 →
      g = cub s x y z (3 - ∑ j, Real.cos (ph P k j)) (∑ j, Real.sin (ph P k j)) -
        cub s (w 0) (w 1) (w 2) (3 - ∑ j, Real.cos (ph P k j)) (∑ j, Real.sin (ph P k j)) →
      2 * E * δ / K * (3 - ∑ j, Real.cos (ph P k j)) ≤
        Real.log (cub s x y z (3 - ∑ j, Real.cos (ph P k j)) (∑ j, Real.sin (ph P k j))) -
        Real.log (cub s (w 0) (w 1) (w 2) (3 - ∑ j, Real.cos (ph P k j)) (∑ j, Real.sin (ph P k j))) := by
    intro s hs k g hg _ hs5 hge
    have a := cub_pos s x y z _ (∑ j, Real.sin (ph P k j)) hs hx hy hz (zr0 k)
    have b := cub_pos s (w 0) (w 1) (w 2) _ (∑ j, Real.sin (ph P k j)) hs hp hq hr (zr0 k)
    have c := cub_le s x y z _ _ hs.le hs5 hx hy hz (zr0 k) (zr6 k) (zi3 k)
    rw [← hK] at c
    have l := Real.one_sub_inv_le_log_of_pos (div_pos a b)
    rw [Real.log_div a.ne' b.ne', inv_div, one_sub_div a.ne', ← hge] at l
    refine le_trans ?_ l
    have g0 : 0 ≤ g := le_trans (mul_nonneg (by positivity) (zr0 k)) hg
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hg hK0.le).trans (div_le_div_of_nonneg_left g0 a c)
  have mono : ∀ s : ℝ, 0 < s → ld s M ≤ ld s M' := by
    intro s hs
    have a := h1 P w s h3 hs
    have b := h1 P w' s h3 hs
    rw [← hM] at a
    rw [← hM', w0, w1, w2] at b
    have : ∑ k : ZMod P × ZMod P, Real.log (cub s (w 0) (w 1) (w 2) (3 - ∑ j, Real.cos (ph P k j)) (∑ j, Real.sin (ph P k j)))
        ≤ ∑ k : ZMod P × ZMod P, Real.log (cub s x y z (3 - ∑ j, Real.cos (ph P k j)) (∑ j, Real.sin (ph P k j))) := by
      refine Finset.sum_le_sum fun k _ => Real.log_le_log (cub_pos _ _ _ _ _ _ hs hp hq hr (zr0 k)) ?_
      -- monotone in the product for every positive s
      have hS : x ^ 2 + y ^ 2 + z ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
        linear_combination (x + y + z + w 0 + w 1 + w 2) * e1 - 2 * e2
      unfold cub
      rw [hS, e1, e2, e3]
      have hc : 0 ≤ (w 0 + w 1 + w 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 - (w 0 * w 1 + w 1 * w 2 + w 2 * w 0)) :=
        mul_nonneg (by positivity) (sq_le _ _ _ hp hq hr).1
      have z0 := zr0 k
      have hW : w 0 * w 1 * w 2 ≤ w 0 * w 1 * w 2 + δ := by linarith
      have hW0 : 0 ≤ w 0 * w 1 * w 2 := by positivity
      have d : (w 0 * w 1 * w 2 * ∑ j, Real.sin (ph P k j)) ^ 2 ≤
          ((w 0 * w 1 * w 2 + δ) * ∑ j, Real.sin (ph P k j)) ^ 2 := by
        rw [mul_pow, mul_pow (w 0 * w 1 * w 2 + δ)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW0 hW 2) (sq_nonneg _)
      gcongr
    linarith
  set d := 8 * E * δ * (P : ℝ) ^ 2 / K with hd
  have hd0 : 0 ≤ d := by positivity
  have deficit : ∀ s : ℝ, (1 : ℝ) ^ 2 ≤ s → s ≤ 5 * (1 : ℝ) ^ 2 → 2 * ld s M + d ≤ ld s M' + ld s M' := by
    intro s hs1 hs5
    rw [one_pow] at hs1 hs5
    rw [mul_one] at hs5
    have hs : 0 < s := by linarith
    have a := h1 P w s h3 hs
    have b := h1 P w' s h3 hs
    rw [← hM] at a
    rw [← hM', w0, w1, w2] at b
    have t : ∑ k : ZMod P × ZMod P, 2 * E * δ / K * (3 - ∑ j, Real.cos (ph P k j)) ≤
        ∑ k : ZMod P × ZMod P,
          (Real.log (cub s x y z (3 - ∑ j, Real.cos (ph P k j)) (∑ j, Real.sin (ph P k j))) -
          Real.log (cub s (w 0) (w 1) (w 2) (3 - ∑ j, Real.cos (ph P k j)) (∑ j, Real.sin (ph P k j)))) :=
      Finset.sum_le_sum fun k _ => step s hs k _
        (gain s (w 0) (w 1) (w 2) x y z δ _ _ hs1 hp hq hr hδ e1 e2 e3 (zr0 k)) hs1 hs5 rfl
    rw [← Finset.mul_sum, zr_sum P h3, Finset.sum_sub_distrib] at t
    have : d = 4 / 3 * (2 * E * δ / K * (3 * (P : ℝ) ^ 2)) := by rw [hd]; ring
    linarith
  have card : (Fintype.card (TA P P) : ℝ) = 2 * (P : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast
    ring
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  set ε := min 1 (η / (2 * (P : ℝ) ^ 2)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have main := h2 (TA P P) M M' M' 1 d ε hH hH' hH' hε0 (min_le_left _ _) hd0
    (fun s hs => by linarith [mono s hs]) deficit
  have lo : trF (fun x => |x|) M ≤ trF (qe ε) M := by
    rw [trF_eq _ hH, trF_eq _ hH]
    exact Finset.sum_le_sum fun i _ => (qe_bounds ε _ hε0.le).1
  have hi : trF (qe ε) M' ≤ trF (fun x => |x|) M' + η := by
    rw [trF_eq _ hH', trF_eq _ hH']
    refine (Finset.sum_le_sum fun i _ => (qe_bounds ε (hH'.eigenvalues i) hε0.le).2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (P : ℝ) ^ 2)).1 (min_le_right 1 (η / (2 * (P : ℝ) ^ 2)))
    rw [← hε] at this
    linarith
  have : E * δ / K * (P : ℝ) ^ 2 = d / 8 := by rw [hd]; ring
  linarith

end Gr.GrGain

end

section

namespace Gr
open Matrix

/-! ## Periodicity -/
theorem per_vec {L : ℕ} {t : Fld} (h : IsPeriodic L t) (x : Fin 2 → ℤ) (i j : ℤ) (d : Fin 3) :
    t (x + ![L * i, L * j]) d = t x d := by
  have key : ∀ (k : Fin 2) (n : ℤ) (x : Fin 2 → ℤ), t (x + Pi.single k ((L : ℤ) * n)) d = t x d := by
    intro k n
    induction n using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [mul_add, mul_one, Pi.single_add, ← add_assoc, h, ih]
    | pred n ih =>
      intro x
      have h' := h (x + Pi.single k ((L : ℤ) * (-(n : ℤ) - 1))) d k
      rw [← h', add_assoc, ← Pi.single_add]
      rw [show (L : ℤ) * (-n - 1) + L = L * -n by ring, ih]
  have e : ![(L : ℤ) * i, L * j] = Pi.single 0 ((L : ℤ) * i) + Pi.single 1 ((L : ℤ) * j) := by
    funext k; fin_cases k <;> simp
  rw [e, ← add_assoc, key, key]

theorem per_dvd {L M : ℕ} {t : Fld} (hd : L ∣ M) (h : IsPeriodic L t) : IsPeriodic M t := by
  obtain ⟨q, rfl⟩ := hd
  intro x d i
  have := per_vec h x (if i = 0 then q else 0) (if i = 1 then q else 0) d
  rw [← this]
  congr 2
  funext k; fin_cases i <;> fin_cases k <;> simp

theorem per_shift {L : ℕ} {t : Fld} (h : IsPeriodic L t) {a b : ℤ} (ha : (L : ℤ) ∣ a) (hb : (L : ℤ) ∣ b)
    {x y : Fin 2 → ℤ} (h0 : y 0 = x 0 + a) (h1 : y 1 = x 1 + b) (d : Fin 3) : t y d = t x d := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  rw [← per_vec h x i j d]
  congr 1
  funext k; fin_cases k <;> simp [h0, h1]

theorem bdd_of_per {L : ℕ} (hL : 1 ≤ L) {t : Fld} (h : IsPeriodic L t) : ∃ D : ℝ, ∀ x d, |t x d| ≤ D := by
  have hL0 : (0 : ℤ) < L := by exact_mod_cast hL
  let S : Finset ((ℤ × ℤ) × Fin 3) := ((Finset.Ico (0 : ℤ) L) ×ˢ (Finset.Ico (0 : ℤ) L)) ×ˢ Finset.univ
  refine ⟨∑ p ∈ S, |t ![p.1.1, p.1.2] p.2|, fun x d => ?_⟩
  have e : t x d = t ![x 0 % L, x 1 % L] d :=
    per_shift h (a := L * (x 0 / L)) (b := L * (x 1 / L)) (dvd_mul_right _ _) (dvd_mul_right _ _)
      (by simp [Int.emod_add_mul_ediv]) (by simp [Int.emod_add_mul_ediv]) d
  rw [e]
  refine Finset.single_le_sum (f := fun p : (ℤ × ℤ) × Fin 3 => |t ![p.1.1, p.1.2] p.2|) (fun _ _ => abs_nonneg _)
    (a := ((x 0 % L, x 1 % L), d)) ?_
  simp [S, Int.emod_nonneg _ hL0.ne', Int.emod_lt_of_pos _ hL0]

theorem fold_shift {L N : ℕ} (hN : L ∣ N) {t : Fld} (h : IsPeriodic L t) (K : ℝ → ℝ) {x y : Fin 2 → ℤ} {a b : ℤ}
    (ha : (N : ℤ) ∣ a) (hb : (N : ℤ) ∣ b) (hab : (2 * N : ℤ) ∣ a + b) (h0 : y 0 = x 0 + a) (h1 : y 1 = x 1 + b) (d : Fin 3) :
    fold N K t y d = fold N K t x d ∧ twist N (fold N K t) y d = twist N (fold N K t) x d ∧ twist N t y d = twist N t x d := by
  have hN' : (L : ℤ) ∣ N := by exact_mod_cast hN
  have hm : (y 0 + y 1) % (2 * N : ℤ) = (x 0 + x 1) % (2 * N : ℤ) := by
    obtain ⟨c, hc⟩ := hab
    rw [h0, h1, show x 0 + a + (x 1 + b) = x 0 + x 1 + 2 * N * c by linarith, Int.add_mul_emod_self_left]
  have p1 : ∀ d, t y d = t x d := per_shift h (hN'.trans ha) (hN'.trans hb) h0 h1
  have p2 : ∀ d (v : Fin 2 → ℤ), t (refl y + v) d = t (refl x + v) d := fun d v =>
    per_shift h (a := -b) (b := -a) ((hN'.trans hb).neg_right) ((hN'.trans ha).neg_right)
      (by simp [refl, h1]; ring) (by simp [refl, h0]; ring) d
  have p3 : ∀ d, t (refl y) d = t (refl x) d := fun d => by simpa using p2 d 0
  have e : fold N K t y d = fold N K t x d := by unfold fold; rw [hm]; simp only [p1, p2, p3]
  refine ⟨e, ?_, ?_⟩
  · unfold twist; rw [hm, e]
  · unfold twist; rw [hm, p1]

theorem fold_per {L N : ℕ} (hN : L ∣ N) {t : Fld} (h : IsPeriodic L t) (K : ℝ → ℝ) : IsPeriodic (2 * N) (fold N K t) := by
  intro x d i
  fin_cases i
  · exact (fold_shift hN h K (a := 2 * N) (b := 0) (dvd_mul_left _ _) (dvd_zero _) (by simp) (by simp) (by simp) d).1
  · exact (fold_shift hN h K (a := 0) (b := 2 * N) (dvd_zero _) (dvd_mul_left _ _) (by simp) (by simp) (by simp) d).1

theorem fold_tor {L N : ℕ} (hN : L ∣ N) {t : Fld} (h : IsPeriodic L t) (K : ℝ → ℝ) :
    TorPer (2 * N) N (twist N (fold N K t)) ∧ TorPer (2 * N) N (twist N t) := by
  have h1 := fun x d => fold_shift hN h K (x := x) (y := x + ![((2 * N : ℕ) : ℤ), 0]) (a := 2 * N) (b := 0) (dvd_mul_left _ _)
    (dvd_zero _) (by simp) (by simp) (by simp) d
  have h2 := fun x d => fold_shift hN h K (x := x) (y := x + ![-(N : ℤ), (N : ℤ)]) (a := -N) (b := N) (by simp)
    (dvd_refl _) (by simp) (by simp) (by simp) d
  exact ⟨fun x d => ⟨(h1 x d).2.1, (h2 x d).2.1⟩, fun x d => ⟨(h1 x d).2.2, (h2 x d).2.2⟩⟩

theorem twist_abs (N : ℕ) (t : Fld) (x : Fin 2 → ℤ) (d : Fin 3) : |twist N t x d| = |t x d| := by
  unfold twist; split_ifs <;> simp

theorem fold_bdd (N : ℕ) (K : ℝ → ℝ) (t : Fld) {D D' : ℝ} (h : ∀ x d, |t x d| ≤ D) (h' : ∀ x d, |K (t x d)| ≤ D')
    (x : Fin 2 → ℤ) (d : Fin 3) : |fold N K t x d| ≤ max D D' := by
  unfold fold
  split_ifs <;> first | exact (h _ _).trans (le_max_left _ _) | exact (h' _ _).trans (le_max_right _ _)

/-! ## Minimality on tori -/
def TorMin (μ : ℝ) (L : ℕ) (t : Fld) : Prop := ∀ (L' : ℕ) (t' : Fld), 1 ≤ L' → IsPeriodic L' t' → ∀ η : ℝ, 0 < η →
  ∃ P₀ : ℕ, ∀ (P : ℕ) [NeZero P], P₀ ≤ P → L ∣ P → L' ∣ P → torE μ P t ≤ torE μ P t' + η

theorem torMin_of (hL : Link) {μ : ℝ} {L : ℕ} {t : Fld} {e : ℝ} (h1 : 1 ≤ L) (hp : IsPeriodic L t) (he : IsEnergy μ L t e)
    (hmin : ∀ (L' : ℕ) (t' : Fld) (e' : ℝ), 1 ≤ L' → IsPeriodic L' t' → IsEnergy μ L' t' e' → e ≤ e') : TorMin μ L t := by
  intro L' t' h1' hp' η hη
  obtain ⟨a, ha, ha'⟩ := hL μ L t h1 hp
  obtain ⟨b, hb, hb'⟩ := hL μ L' t' h1' hp'
  have hae : e = a := (ha e).1 he
  have hab : a ≤ b := hae ▸ hmin L' t' b h1' hp' ((hb b).2 rfl)
  obtain ⟨P1, h1⟩ := ha' (η / 2) (by linarith)
  obtain ⟨P2, h2⟩ := hb' (η / 2) (by linarith)
  refine ⟨max P1 P2, fun P _ hP hd hd' => ?_⟩
  have q1 := abs_le.1 (h1 P ((le_max_left _ _).trans hP) hd)
  have q2 := abs_le.1 (h2 P ((le_max_right _ _).trans hP) hd')
  linarith [q1.2, q2.1]

theorem TorMin.congr {μ : ℝ} {L : ℕ} {t t' : Fld} (h : TorMin μ L t)
    (e : ∀ (P : ℕ) [NeZero P], L ∣ P → torE μ P t' = torE μ P t) : TorMin μ L t' := by
  intro L' s h1 hp η hη
  obtain ⟨P0, h0⟩ := h L' s h1 hp η hη
  exact ⟨P0, fun P _ hP hd hd' => by rw [e P hd]; exact h0 P hP hd hd'⟩

theorem TorMin.dvd {μ : ℝ} {L M : ℕ} {t : Fld} (h : TorMin μ L t) (hd : L ∣ M) : TorMin μ M t := by
  intro L' s h1 hp η hη
  obtain ⟨P0, h0⟩ := h L' s h1 hp η hη
  exact ⟨P0, fun P _ hP hd1 hd' => h0 P hP (hd.trans hd1) hd'⟩

theorem rot_per {L : ℕ} {t : Fld} (h : IsPeriodic L t) : IsPeriodic L (rot t) := by
  intro x d i
  unfold rot
  fin_cases i
  · exact per_shift h (a := -L) (b := L) (by simp) (dvd_refl _) (by simp; ring) (by simp) _
  · exact per_shift h (a := -L) (b := 0) (by simp) (dvd_zero _) (by simp; ring) (by simp) _

theorem trans_per {L : ℕ} {t : Fld} (h : IsPeriodic L t) (v : Fin 2 → ℤ) : IsPeriodic L (trans v t) := by
  intro x d i
  unfold trans
  rw [add_right_comm, h]

/-! ## The main inequality -/
noncomputable def psi (ε u : ℝ) : ℝ := √(u ^ 2 + ε ^ 2) - |u|

theorem psi_bd {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 ≤ psi ε u ∧ psi ε u ≤ ε := by
  unfold psi
  constructor
  · rw [sub_nonneg]; exact Real.abs_le_sqrt (by nlinarith)
  · rw [sub_le_iff_le_add]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_abs u, abs_nonneg u]

theorem psi_anti {ε : ℝ} : AntitoneOn (psi ε) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha : 0 ≤ a := ha
  have hb : 0 ≤ b := hb
  unfold psi
  rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have h1 := Real.sqrt_nonneg (a ^ 2 + ε ^ 2)
  have h2 := Real.sq_sqrt (show 0 ≤ a ^ 2 + ε ^ 2 by positivity)
  have h3 : a ≤ √(a ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  have : √(b ^ 2 + ε ^ 2) ≤ √(a ^ 2 + ε ^ 2) + (b - a) := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith
  linarith

theorem qe_split (ε : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    trF (qe ε) M = trF (fun x => |x|) M + trF (fun x => psi ε |x|) M := by
  rw [← trF_add]
  congr 1
  funext x
  simp [qe, psi]

theorem core (hLoc : Loc) (hRB : RankBound) (hLS : LogToSqrt) (hFR : FoldRank) (hSy : Sym) {μ : ℝ} {L : ℕ} {t : Fld}
    (h1 : 1 ≤ L) (hp : IsPeriodic L t) (hmin : TorMin μ L t) (K : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → L ∣ N → ∀ Y d : ℝ, ε ≤ Y → 0 ≤ d →
      (∀ s : ℝ, 0 < s → ld s (Tor (2 * N) N (twist N t)) ≤ ld s (Tor (2 * N) N (twist N (fold N K t)))) →
      (∀ s : ℝ, Y ^ 2 ≤ s → s ≤ 5 * Y ^ 2 →
        2 * ld s (Tor (2 * N) N (twist N t)) + d ≤ 2 * ld s (Tor (2 * N) N (twist N (fold N K t)))) →
      Y * d / (16 * N) ≤
        μ * (∑ h ∈ Finset.range L, ((K (t (lx h) 0) - 1) ^ 2 - (t (lx h) 0 - 1) ^ 2)) / (2 * L) + 5 * ε := by
  obtain ⟨D, hD⟩ := bdd_of_per h1 hp
  obtain ⟨D', hD'⟩ := bdd_of_per h1 (t := fun x d => K (t x d)) (fun x d i => by simp only [hp x d i])
  have hD0 : 0 ≤ max D D' := le_max_of_le_left ((abs_nonneg _).trans (hD 0 0))
  obtain ⟨C, ρ, hC, hρ, hρ1, hloc⟩ := hLoc (max D D') ε hD0 hε
  have htend : Filter.Tendsto (fun n : ℕ => 2 * C * (n * ρ ^ n)) Filter.atTop (nhds (2 * C * 0)) :=
    (tendsto_self_mul_const_pow_of_lt_one hρ.le hρ1).const_mul _
  rw [mul_zero] at htend
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (htend.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)))
  refine ⟨N₀, fun N _ hN hLN Y d hY hd hs1 hs2 => ?_⟩
  set S := fold N K t with hS
  set Γ := ∑ h ∈ Finset.range L, ((K (t (lx h) 0) - 1) ^ 2 - (t (lx h) 0 - 1) ^ 2) with hΓ
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hLr : (0 : ℝ) < L := by exact_mod_cast h1
  obtain ⟨P0, hP0⟩ := hmin (2 * N) S (by omega) (fold_per hLN hp K) (ε / (4 * N)) (by positivity)
  let P := 4 * N * (P0 + 1)
  have hPpos : 0 < P := by positivity
  have : NeZero P := ⟨hPpos.ne'⟩
  have hPr : (0 : ℝ) < P := by exact_mod_cast hPpos
  have d4 : 4 * N ∣ P := dvd_mul_right _ _
  have d2 : 2 * N ∣ P := (Dvd.intro 2 (by ring)).trans d4
  have dN : N ∣ P := (dvd_mul_left N 2).trans d2
  have hPP : P0 ≤ P := by
    have : 1 * (P0 + 1) ≤ 4 * N * (P0 + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hE := hP0 P hPP (hLN.trans dN) d2
  obtain ⟨⟨e, hrk⟩, hel⟩ := hFR N L P t K h1 hLN d2 hp
  -- traces
  have k1 := hLS _ (Tor (2 * N) N (twist N t)) (Tor (2 * N) N (twist N S)) (Tor (2 * N) N (twist N S)) Y d ε
    (Tor_herm _ _ _) (Tor_herm _ _ _) (Tor_herm _ _ _) hε hY hd (fun s hs => by linarith [hs1 s hs])
    (fun s h5 h6 => by linarith [hs2 s h5 h6])
  have hbt : ∀ x d, |twist N t x d| ≤ max D D' := fun x d => by rw [twist_abs]; exact (hD x d).trans (le_max_left _ _)
  have hbS : ∀ x d, |twist N S x d| ≤ max D D' := fun x d => by
    rw [twist_abs]; exact fold_bdd N K t hD (fun x d => hD' x d) x d
  have l1 := hloc (2 * N) N P P (twist N t) d2 dN (fold_tor hLN hp K).2 hbt
  have l2 := hloc (2 * N) N P P (twist N S) d2 dN (fold_tor hLN hp K).1 hbS
  rw [hSy.1 N P _ _ d4] at l1 l2
  rw [show min (2 * N) N = N by omega] at l1 l2
  have r1 := hRB _ ((Tor P P S).submatrix e e) (Tor P P t) _ (psi ε) ε ((Tor_herm P P S).submatrix e) (Tor_herm P P t) le_rfl
    psi_anti (fun x _ => psi_bd hε x)
  rw [trF_submatrix] at r1
  have hrk' : (((Tor P P S).submatrix e e - Tor P P t).rank : ℝ) * N ≤ 2 * (P : ℝ) ^ 2 := by exact_mod_cast hrk
  rw [qe_split ε (Tor P P t)] at l1
  rw [qe_split ε (Tor P P S)] at l2
  unfold torE at hE
  rw [hel] at hE
  have hsmall : 2 * C * (N * ρ ^ N) < ε / 2 := hN₀ N hN
  generalize (((Tor P P S).submatrix e e - Tor P P t).rank : ℝ) = R at r1 hrk'
  generalize trF (fun x => |x|) (Tor P P S) = a2 at *
  generalize trF (fun x => |x|) (Tor P P t) = a1 at *
  generalize trF (fun x => psi ε |x|) (Tor P P S) = b2 at *
  generalize trF (fun x => psi ε |x|) (Tor P P t) = b1 at *
  generalize trF (qe ε) (Tor (2 * N) N (twist N t)) = s1 at *
  generalize trF (qe ε) (Tor (2 * N) N (twist N S)) = s2 at *
  generalize elas P t = E at *
  generalize ρ ^ N = z at *
  push_cast at l1 l2
  have l1' := (abs_le.1 l1).1
  have l2' := (abs_le.1 l2).2
  have r1' := (abs_le.1 r1).2
  -- clear denominators
  have c1 : (s2 - s1) / (2 * N * N) ≤ (a2 - a1 + (b2 - b1)) / (P * P) + 2 * (C * z) := by
    have x1 : (s2 - s1) / (2 * (N : ℝ) * N) = s2 / (2 * N * N) - s1 / (2 * N * N) := by ring
    have x2 : (a2 - a1 + (b2 - b1)) / ((P : ℝ) * P) = (a2 + b2) / (P * P) - (a1 + b1) / (P * P) := by ring
    rw [x1, x2]; linarith
  have c2 : (b2 - b1) / ((P : ℝ) * P) ≤ 4 * ε / N := by
    rw [div_le_div_iff₀ (by positivity) hNr]
    have : R * N * ε ≤ 2 * (P : ℝ) ^ 2 * ε := mul_le_mul_of_nonneg_right hrk' hε.le
    nlinarith [mul_le_mul_of_nonneg_right r1' hNr.le]
  have c3 : (a2 - a1) / ((P : ℝ) * P) ≤ μ * Γ / (2 * N * L) + ε / (2 * N) := by
    have y1 : (a2 - a1) / ((P : ℝ) * P) = 2 * (1 / (2 * (P : ℝ) ^ 2) * a2 - 1 / (2 * (P : ℝ) ^ 2) * a1) := by field_simp
    have y2 : μ / (4 * (P : ℝ) ^ 2) * (E + (P : ℝ) ^ 2 / (N * L) * Γ) = μ / (4 * (P : ℝ) ^ 2) * E + μ * Γ / (4 * N * L) := by
      field_simp
    have y3 : μ * Γ / (2 * N * L) = 2 * (μ * Γ / (4 * N * L)) := by field_simp; ring
    have y4 : ε / (2 * (N : ℝ)) = 2 * (ε / (4 * N)) := by field_simp; ring
    rw [y1, y3, y4]; rw [y2] at hE; linarith
  have c4 : Y * d / (16 * N * N) ≤ (s2 - s1) / (2 * N * N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < (N : ℝ) * N := by positivity
    nlinarith
  have c5 : Y * d / (16 * N * N) ≤ μ * Γ / (2 * N * L) + ε / (2 * N) + 4 * ε / N + 2 * (C * z) := by
    rw [add_div] at c1; linarith
  have c6 := mul_le_mul_of_nonneg_right c5 hNr.le
  have z1 : Y * d / (16 * N * N) * N = Y * d / (16 * N) := by field_simp
  have z2 : (μ * Γ / (2 * N * L) + ε / (2 * N) + 4 * ε / N + 2 * (C * z)) * N = μ * Γ / (2 * L) + ε / 2 + 4 * ε + 2 * C * (N * z) := by
    field_simp
  rw [z1, z2] at c6
  linarith

/-! ## Consequences on one line -/
theorem lx_shift {L : ℕ} {t : Fld} (h : IsPeriodic L t) (a : ℤ) (n : ℕ) (v : Fin 2 → ℤ) (d : Fin 3) :
    t (lx (a + (n * L : ℕ)) + v) d = t (lx a + v) d :=
  per_shift h (a := -(L * n)) (b := L * n) ((dvd_mul_right _ _).neg_right) (dvd_mul_right _ _)
    (by simp [lx]; ring) (by simp [lx]; ring) d

theorem lx0 : lx 0 = 0 := by funext k; fin_cases k <;> simp [lx]

/-- Section 4: a bond of a minimiser is at least 1. -/
theorem ge_one (hLoc : Loc) (hRB : RankBound) (hLS : LogToSqrt) (hFR : FoldRank) (hSy : Sym) (hFB : FoldBlock) (hRP : RefPos)
    {μ : ℝ} (hμ : 0 < μ) {L : ℕ} {t : Fld} (h1 : 1 ≤ L) (hp : IsPeriodic L t) (hmin : TorMin μ L t) : 1 ≤ t 0 0 := by
  by_contra hlt
  push Not at hlt
  set K : ℝ → ℝ := fun c => max |c| 1 with hK
  have hterm : ∀ c : ℝ, (K c - 1) ^ 2 - (c - 1) ^ 2 ≤ 0 := by
    intro c
    simp only [hK]
    rcases le_total |c| 1 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (c - 1)]
    · rw [max_eq_left h]; nlinarith [sq_abs c, le_abs_self c]
  have hstrict : (K (t (lx (0 : ℕ)) 0) - 1) ^ 2 - (t (lx (0 : ℕ)) 0 - 1) ^ 2 < 0 := by
    rw [Nat.cast_zero, lx0]
    simp only [hK]
    rcases le_total |t 0 0| 1 with h | h
    · rw [max_eq_right h]; nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt)]
    · rw [max_eq_left h]
      have : t 0 0 < 0 := by
        by_contra h0
        rw [abs_of_nonneg (not_lt.1 h0)] at h; linarith
      nlinarith [sq_abs (t 0 0), abs_of_neg this]
  have hΓ : ∑ h ∈ Finset.range L, ((K (t (lx h) 0) - 1) ^ 2 - (t (lx h) 0 - 1) ^ 2) < 0 :=
    Finset.sum_neg' (fun i _ => hterm _) ⟨0, Finset.mem_range.2 h1, hstrict⟩
  set Γ := ∑ h ∈ Finset.range L, ((K (t (lx h) 0) - 1) ^ 2 - (t (lx h) 0 - 1) ^ 2) with hG
  have hLr : (0 : ℝ) < L := by exact_mod_cast h1
  have hneg : μ * Γ / (2 * L) < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hμ hΓ) (by positivity)
  set ε := -(μ * Γ / (2 * L)) / 10 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨N₀, hN₀⟩ := core hLoc hRB hLS hFR hSy h1 hp hmin K hε0
  let N := L * (N₀ + 3)
  have hN3 : N₀ + 3 ≤ N := Nat.le_mul_of_pos_left _ h1
  have : NeZero N := ⟨by omega⟩
  obtain ⟨A, B, G, c, k, b, e₀, e₁, e₂, F⟩ := hFB N L t K (by omega) (dvd_mul_right _ _) hp
  have hck : ∀ i, |c i| ≤ k i := by
    intro i
    rcases F.cut i with ⟨h2, h3⟩ | ⟨h, h2, h3⟩
    · rw [h2, h3, abs_zero]
    · rw [h2, h3]; exact le_max_left _ _
  have hs : ∀ s : ℝ, 0 < s → ld s (Tor (2 * N) N (twist N t)) ≤ ld s (Tor (2 * N) N (twist N (fold N K t))) := by
    intro s hs
    have := (hRP _ A B G c k s F.symA F.symB F.sgn F.oddA F.oddB hs).1 hck
    rw [← F.eq₀, ← F.eq₁, ← F.eq₂, ld_submatrix, ld_submatrix, ld_submatrix] at this
    linarith
  have := hN₀ N (by omega) (dvd_mul_right _ _) ε 0 le_rfl le_rfl hs (fun s h2 _ => by
    linarith [hs s (lt_of_lt_of_le (by positivity) h2)])
  rw [mul_zero, zero_div] at this
  linarith

/-- Section 5: moments of the two half-lattices cannot differ. -/
theorem no_gap (hLoc : Loc) (hRB : RankBound) (hLS : LogToSqrt) (hFR : FoldRank) (hSy : Sym) (hFB : FoldBlock) (hRP : RefPos)
    (hRM : ResMoment) {μ : ℝ} {L : ℕ} {t : Fld} (h1 : 1 ≤ L) (hp : IsPeriodic L t) (hmin : TorMin μ L t)
    (hge : ∀ x d, 1 ≤ t x d) {η : ℝ} (hη : 0 < η) (σ : ℕ)
    (H : ∀ (N : ℕ) [NeZero N] (A B : Matrix (HI N) (HI N) ℝ) (G c k : HI N → ℝ) (b : ZMod N → HI N) (e₀ e₁ e₂ : HI N ⊕ HI N ≃ TA (2 * N) N),
      3 ≤ N → L ∣ N → FoldData N t id A B G c k b e₀ e₁ e₂ → ∀ (h h' : ZMod N) (n : ℕ), (h.val : ℤ) = 0 + (n * L : ℕ) → h' = h + σ →
        (η ≤ |(A * A) (b h) (b h') - (B * B) (b h) (b h')| ∨
      ((A * A) (b h) (b h') = (B * B) (b h) (b h') ∧ η ≤ |(A * A * (A * A)) (b h) (b h') - (B * B * (B * B)) (b h) (b h')|))) : False := by
  obtain ⟨D, hD⟩ := bdd_of_per h1 hp
  have hD1 : 1 ≤ D := (hge 0 0).trans ((le_abs_self _).trans (hD 0 0))
  obtain ⟨Y, d₀, hY, hY1, hd₀, hR⟩ := hRM (3 * D) η (by linarith) hη
  have hLr : (0 : ℝ) < L := by exact_mod_cast h1
  have hq : 0 < Y * d₀ / (320 * L) := by positivity
  set ε := min 1 (Y * d₀ / (320 * L)) with hε
  have hε0 : 0 < ε := lt_min one_pos hq
  obtain ⟨N₀, hN₀⟩ := core hLoc hRB hLS hFR hSy h1 hp hmin id hε0
  let q := N₀ + 3
  let N := L * q
  have hN3 : N₀ + 3 ≤ N := Nat.le_mul_of_pos_left _ h1
  have hNe : NeZero N := ⟨by omega⟩
  have hNr : (N : ℝ) = L * q := by simp [N]
  have hqr : (0 : ℝ) < q := by positivity
  obtain ⟨A, B, G, c, k, b, e₀, e₁, e₂, F⟩ := hFB N L t id (by omega) (dvd_mul_right _ _) hp
  have hkc : k = c := by
    funext i
    rcases F.cut i with ⟨h2, h3⟩ | ⟨h, h2, h3⟩ <;> rw [h2, h3]
    rfl
  subst hkc
  have hc0 : ∀ i, 0 ≤ k i := fun i => by
    rcases F.cut i with ⟨h2, -⟩ | ⟨h, h2, -⟩ <;> rw [h2]
    linarith [hge (lx h) 0]
  have hcD : ∀ i, k i ≤ D := fun i => by
    rcases F.cut i with ⟨h2, -⟩ | ⟨h, h2, -⟩ <;> rw [h2]
    · linarith
    · exact (le_abs_self _).trans (hD _ _)
  have hs : ∀ s : ℝ, 0 < s → ld s (Tor (2 * N) N (twist N t)) ≤ ld s (Tor (2 * N) N (twist N (fold N id t))) := by
    intro s hs
    have := (hRP _ A B G k k s F.symA F.symB F.sgn F.oddA F.oddB hs).1 (fun i => (abs_of_nonneg (hc0 i)).le)
    rw [← F.eq₀, ← F.eq₁, ← F.eq₂, ld_submatrix, ld_submatrix, ld_submatrix] at this
    linarith
  -- the points h = n L
  let pt : ℕ → ZMod N := fun n => ((n * L : ℕ) : ZMod N)
  have hval : ∀ n < q, (pt n).val = n * L := fun n hn => by
    simp only [pt]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    calc n * L < q * L := Nat.mul_lt_mul_of_pos_right hn h1
      _ = N := mul_comm _ _
  have hinj : Set.InjOn (fun n => (b (pt n), b (pt n + σ))) (Finset.range q : Set ℕ) := by
    intro m hm n hn hmn
    have h2 := F.inj (Prod.ext_iff.1 hmn).1
    have h3 := congrArg ZMod.val h2
    rw [hval m (by simpa using hm), hval n (by simpa using hn)] at h3
    exact Nat.eq_of_mul_eq_mul_right h1 h3
  have hdef : ∀ s : ℝ, Y ^ 2 ≤ s → s ≤ 5 * Y ^ 2 → 2 * ld s (Tor (2 * N) N (twist N t)) + 1 / 2 * (q * d₀) ≤
      2 * ld s (Tor (2 * N) N (twist N (fold N id t))) := by
    intro s hs1 hs2
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
    have h2 := (hRP _ A B G k k s F.symA F.symB F.sgn F.oddA F.oddB hs0).2 hc0 (fun i =>
      le_trans (by nlinarith [hc0 i, hcD i]) hs1)
    rw [← F.eq₀, ← F.eq₁, ← F.eq₂, ld_submatrix, ld_submatrix, ld_submatrix] at h2
    set f : HI N → HI N → ℝ := fun i j => k i * k j *
      (s * ((s • (1 : Matrix (HI N) (HI N) ℝ) + A * A)⁻¹ i j - (s • (1 : Matrix (HI N) (HI N) ℝ) + B * B)⁻¹ i j) ^ 2) with hf
    have hf0 : ∀ i j, 0 ≤ f i j := fun i j =>
      mul_nonneg (mul_nonneg (hc0 i) (hc0 j)) (mul_nonneg hs0.le (sq_nonneg _))
    have h3 : (q : ℝ) * d₀ ≤ ∑ i, ∑ j, f i j := by
      rw [← Fintype.sum_prod_type' f]
      calc (q : ℝ) * d₀ = ∑ _n ∈ Finset.range q, d₀ := by simp
        _ ≤ ∑ n ∈ Finset.range q, f (b (pt n)) (b (pt n + σ)) := Finset.sum_le_sum fun n hn => by
            have hn := Finset.mem_range.1 hn
            have g1 := hR _ A B F.symA F.symB (F.rowA D hD) (F.rowB D hD) (b (pt n)) (b (pt n + σ))
              (H N A B G k k b e₀ e₁ e₂ (by omega) (dvd_mul_right _ _) F (pt n) _ n (by rw [hval n hn]; simp) rfl) s hs1 hs2
            have g2 : 1 ≤ k (b (pt n)) * k (b (pt n + σ)) := by
              rw [F.cb, F.cb]; exact one_le_mul_of_one_le_of_one_le (hge _ _) (hge _ _)
            simp only [hf]
            nlinarith
        _ = ∑ p ∈ (Finset.range q).image (fun n => (b (pt n), b (pt n + σ))), f p.1 p.2 := by
            rw [Finset.sum_image hinj]
        _ ≤ ∑ p : HI N × HI N, f p.1 p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hf0 _ _
    linarith
  have := hN₀ N (by omega) (dvd_mul_right _ _) Y (1 / 2 * (q * d₀)) ((min_le_left _ _).trans hY1) (by positivity) hs hdef
  simp only [id, sub_self, Finset.sum_const_zero, mul_zero, zero_div, zero_add] at this
  have e1 : Y * (1 / 2 * (q * d₀)) / (16 * N) = 10 * (Y * d₀ / (320 * L)) := by rw [hNr]; field_simp; ring
  rw [e1] at this
  linarith [min_le_right 1 (Y * d₀ / (320 * L))]

/-- Section 6 on one bond. -/
theorem eq12 (hLoc : Loc) (hRB : RankBound) (hLS : LogToSqrt) (hFR : FoldRank) (hSy : Sym) (hFB : FoldBlock) (hRP : RefPos)
    (hRM : ResMoment) {μ : ℝ} {L : ℕ} {t : Fld} (h1 : 1 ≤ L) (hp : IsPeriodic L t) (hmin : TorMin μ L t)
    (hge : ∀ x d, 1 ≤ t x d) :
    t 0 1 ^ 2 + t 0 2 ^ 2 = t (0 + ![1, 0]) 1 ^ 2 + t (0 + ![0, 1]) 2 ^ 2 ∧
    t 0 1 * t (0 + ![-1, 1]) 2 = t (0 + ![0, 1]) 2 * t (0 + ![0, 1]) 1 := by
  have sh : ∀ (z : ℤ) (n : ℕ), z = 0 + (n * L : ℕ) → (∀ v d, t (lx z + v) d = t (0 + v) d) ∧ ∀ d, t (lx z) d = t 0 d := by
    intro z n hz
    have h2 : ∀ v d, t (lx z + v) d = t (0 + v) d := fun v d => by rw [hz, lx_shift hp, lx0]
    exact ⟨h2, fun d => by simpa using h2 0 d⟩
  constructor <;> by_contra hne
  · refine no_gap hLoc hRB hLS hFR hSy hFB hRP hRM h1 hp hmin hge (abs_pos.2 (sub_ne_zero.2 hne)) 0 ?_
    intro N _ A B G c k b e₀ e₁ e₂ _ _ F h h' n hn hh
    obtain ⟨s1, s2⟩ := sh _ n hn
    left
    rw [hh, Nat.cast_zero, add_zero, F.dA, F.dB]
    simp only [s1, s2, le_refl]
  · refine no_gap hLoc hRB hLS hFR hSy hFB hRP hRM h1 hp hmin hge (abs_pos.2 (sub_ne_zero.2 hne)) 1 ?_
    intro N _ A B G c k b e₀ e₁ e₂ _ _ F h h' n hn hh
    obtain ⟨s1, s2⟩ := sh _ n hn
    left
    rw [hh, Nat.cast_one, F.oA, F.oB]
    simp only [s1, s2, le_refl]

theorem TorMin.trans' (hSy : Sym) {μ : ℝ} {L : ℕ} {t : Fld} (hp : IsPeriodic L t) (h : TorMin μ L t) (v : Fin 2 → ℤ) :
    TorMin μ L (trans v t) := h.congr fun P _ hd => hSy.2.2 μ P t v (per_dvd hd hp)

theorem TorMin.rot' (hSy : Sym) {μ : ℝ} {L : ℕ} {t : Fld} (hp : IsPeriodic L t) (h : TorMin μ L t) :
    TorMin μ L (rot t) := h.congr fun P _ hd => hSy.2.1 μ P t (per_dvd hd hp)

theorem lineEq (hLoc : Loc) (hRB : RankBound) (hLS : LogToSqrt) (hFR : FoldRank) (hSy : Sym) (hFB : FoldBlock) (hRP : RefPos)
    (hRM : ResMoment) {μ : ℝ} {L : ℕ} {t : Fld} (h1 : 1 ≤ L) (hp : IsPeriodic L t) (hmin : TorMin μ L t)
    (hge : ∀ x d, 1 ≤ t x d) (x : Fin 2 → ℤ) : LineEq t x := by
  have E : ∀ x, t x 1 ^ 2 + t x 2 ^ 2 = t (x + ![1, 0]) 1 ^ 2 + t (x + ![0, 1]) 2 ^ 2 ∧
      t x 1 * t (x + ![-1, 1]) 2 = t (x + ![0, 1]) 2 * t (x + ![0, 1]) 1 := by
    intro x
    have := eq12 hLoc hRB hLS hFR hSy hFB hRP hRM h1 (trans_per hp x) (hmin.trans' hSy hp x) (fun y d => hge _ d)
    simpa only [trans, zero_add, add_zero, add_comm _ x] using this
  refine ⟨(E x).1, (E x).2, ?_⟩
  -- replace t by its translate
  have E' : ∀ y, trans x t y 1 ^ 2 + trans x t y 2 ^ 2 = trans x t (y + ![1, 0]) 1 ^ 2 + trans x t (y + ![0, 1]) 2 ^ 2 ∧
      trans x t y 1 * trans x t (y + ![-1, 1]) 2 = trans x t (y + ![0, 1]) 2 * trans x t (y + ![0, 1]) 1 := by
    intro y
    have := E (y + x)
    simpa only [trans, add_right_comm _ _ x] using this
  have key : trans x t 0 1 * trans x t (0 + ![-1, 0]) 0 ^ 2 * trans x t (0 + ![-1, 1]) 2 =
      trans x t (0 + ![0, 1]) 2 * trans x t (0 + ![0, 1]) 0 ^ 2 * trans x t (0 + ![0, 1]) 1 := by
    have hp' := trans_per hp x
    by_contra hne
    refine no_gap hLoc hRB hLS hFR hSy hFB hRP hRM h1 hp' (hmin.trans' hSy hp x) (fun y d => hge _ d)
      (abs_pos.2 (sub_ne_zero.2 hne)) 1 ?_
    intro N _ A B G c k b e₀ e₁ e₂ _ _ F h h' n hn hh
    have s1 : ∀ v d, trans x t (lx h.val + v) d = trans x t (0 + v) d := fun v d => by rw [hn, lx_shift hp', lx0]
    have s2 : ∀ d, trans x t (lx h.val) d = trans x t 0 d := fun d => by simpa using s1 0 d
    have sA : ∀ i j, (A * A) i j = (A * A) j i := fun i j => by
      have e : (A * A)ᴴ = A * A := by rw [conjTranspose_mul, F.symA.eq]
      simpa using congrFun (congrFun e j) i
    have sB : ∀ i j, (B * B) i j = (B * B) j i := fun i j => by
      have e : (B * B)ᴴ = B * B := by rw [conjTranspose_mul, F.symB.eq]
      simpa using congrFun (congrFun e j) i
    have all : ∀ i j, (A * A) (b i) (b j) = (B * B) (b i) (b j) := by
      intro i j
      by_cases c1 : j = i
      · rw [c1, F.dA, F.dB]; exact (E' _).1
      by_cases c2 : j = i + 1
      · rw [c2, F.oA, F.oB]; exact (E' _).2
      by_cases c3 : i = j + 1
      · rw [sA, sB, c3, F.oA, F.oB]; exact (E' _).2
      · rw [F.zA i j c1 c2 c3, F.zB i j c1 c2 c3]
    right
    rw [hh, Nat.cast_one]
    refine ⟨all _ _, ?_⟩
    rw [F.fA, F.fB]
    simp only [all, s1, s2, add_sub_add_left_eq_sub, le_refl]
  simpa only [trans, zero_add, add_zero, add_comm _ x] using key

/-- Sections 1 to 7: a minimiser is a three-colour pattern or constant along each direction. -/
theorem shape (hLoc : Loc) (hRB : RankBound) (hLS : LogToSqrt) (hFR : FoldRank) (hSy : Sym) (hFB : FoldBlock) (hRP : RefPos)
    (hRM : ResMoment) (hA : Alg) {μ : ℝ} (hμ : 0 < μ) {L : ℕ} {t : Fld} (h1 : 1 ≤ L) (hp : IsPeriodic L t) (hmin : TorMin μ L t) :
    (∀ x d, 1 ≤ t x d) ∧ ((∃ w : ZMod 3 → ℝ, t = colF w) ∨ ∃ k : Fin 3 → ℝ, t = fun _ d => k d) := by
  have g0 : ∀ (t : Fld), IsPeriodic L t → TorMin μ L t → ∀ x, 1 ≤ t x 0 := fun t hp hm x => by
    have := ge_one hLoc hRB hLS hFR hSy hFB hRP hμ h1 (trans_per hp x) (hm.trans' hSy hp x)
    simpa [trans] using this
  have hp1 := rot_per hp
  have hp2 := rot_per hp1
  have hm1 := hmin.rot' hSy hp
  have hm2 := hm1.rot' hSy hp1
  have hge : ∀ x d, 1 ≤ t x d := by
    intro x d
    fin_cases d
    · exact g0 t hp hmin x
    · have := g0 _ hp1 hm1 ![x 1, -x 0 - x 1]
      have e : ![-(x 1) - (-x 0 - x 1), x 1] = x := by
        funext k; fin_cases k
        · simp only [Fin.zero_eta, cons_val_zero]; ring
        · simp only [Fin.mk_one, cons_val_one, cons_val_fin_one]
      simp only [rot, cons_val_zero, cons_val_one, cons_val_fin_one] at this
      rw [e] at this
      exact this
    · have := g0 _ hp2 hm2 ![-x 0 - x 1, x 0]
      have e : ![-(-(-x 0 - x 1) - x 0) - (-x 0 - x 1), -(-x 0 - x 1) - x 0] = x := by
        funext k; fin_cases k
        · simp only [Fin.zero_eta, cons_val_zero]; ring
        · simp only [Fin.mk_one, cons_val_one, cons_val_fin_one]; ring
      simp only [rot, cons_val_zero, cons_val_one, cons_val_fin_one] at this
      rw [e] at this
      exact this
  have hge1 : ∀ x d, 1 ≤ rot t x d := fun x d => hge _ _
  have hge2 : ∀ x d, 1 ≤ rot (rot t) x d := fun x d => hge1 _ _
  exact ⟨hge, hA L t h1 hp (fun x d => by linarith [hge x d])
    (lineEq hLoc hRB hLS hFR hSy hFB hRP hRM h1 hp hmin hge)
    (lineEq hLoc hRB hLS hFR hSy hFB hRP hRM h1 hp1 hm1 hge1)
    (lineEq hLoc hRB hLS hFR hSy hFB hRP hRM h1 hp2 hm2 hge2)⟩

/-- Section 8. -/
theorem no_const (hLoc : Loc) (hRB : RankBound) (hLS : LogToSqrt) (hFR : FoldRank) (hSy : Sym) (hFB : FoldBlock) (hRP : RefPos)
    (hRM : ResMoment) (hA : Alg) (hSw : Swap) {μ : ℝ} (hμ : 0 < μ) {L : ℕ} (k : Fin 3 → ℝ) (h1 : 1 ≤ L)
    (hmin : TorMin μ L fun _ d => k d) (hk : ∀ d, 1 ≤ k d) (hne : k 1 ≠ k 2) : False := by
  have hSp : IsPeriodic (2 * L) (swapF k) := by
    intro x d i
    unfold swapF
    have : ((x + (Pi.single i ((2 * L : ℕ) : ℤ) : Fin 2 → ℤ)) 0 + (x + (Pi.single i ((2 * L : ℕ) : ℤ) : Fin 2 → ℤ)) 1) % 2 = (x 0 + x 1) % 2 := by
      fin_cases i <;> simp <;> omega
    rw [this]
  have hSm : TorMin μ (2 * L) (swapF k) := by
    intro L' s h2 hs η hη
    obtain ⟨P1, q1⟩ := hmin L' s h2 hs (η / 2) (by linarith)
    obtain ⟨P2, q2⟩ := hSw k (fun d => by linarith [hk d]) hne η hη
    refine ⟨max P1 P2, fun P _ hP hd hd' => ?_⟩
    have r1 := q1 P ((le_max_left _ _).trans hP) ((dvd_mul_left _ _).trans hd) hd'
    have r2 := (abs_le.1 (q2 P ((le_max_right _ _).trans hP) ((dvd_mul_right _ _).trans hd))).1
    have hPr : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
    have he : elas P (swapF k) = elas P fun _ d => k d := by
      unfold elas
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Fin.sum_univ_three, swapF]
      split_ifs <;> simp_all <;> ring
    refine le_trans ?_ (by linarith : torE μ P (fun _ d => k d) + η / 2 ≤ torE μ P s + η)
    unfold torE
    rw [he]
    have : 1 / (2 * (P : ℝ) ^ 2) * (trF (fun x => |x|) (Tor P P fun _ d => k d) - trF (fun x => |x|) (Tor P P (swapF k))) ≤ η / 2 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨-, h⟩ := shape hLoc hRB hLS hFR hSy hFB hRP hRM hA hμ (by omega) hSp hSm
  have v1 : swapF k 0 1 = k 2 := by simp [swapF]
  have v2 : swapF k ![3, 0] 1 = k 1 := by simp [swapF]
  rcases h with ⟨w, hw⟩ | ⟨k', hk'⟩
  · rw [hw] at v1 v2
    simp only [colF, kappa] at v1 v2
    apply hne
    rw [← v1, ← v2]
    congr 1
  · rw [hk'] at v1 v2
    exact hne (v2.symm.trans v1)

theorem final (hL : Link) (hLoc : Loc) (hRB : RankBound) (hLS : LogToSqrt) (hRP : RefPos) (hRM : ResMoment) (hFB : FoldBlock)
    (hFR : FoldRank) (hSy : Sym) (hSw : Swap) (hCG : ColGain) (hA : Alg) :
    ∀ μ : ℝ, 0 < μ → ∀ (L : ℕ) (t : (Fin 2 → ℤ) → Fin 3 → ℝ) (e : ℝ),
      1 ≤ L → IsPeriodic L t → IsEnergy μ L t e →
      (∀ (L' : ℕ) (t' : (Fin 2 → ℤ) → Fin 3 → ℝ) (e' : ℝ),
        1 ≤ L' → IsPeriodic L' t' → IsEnergy μ L' t' e' → e ≤ e') →
      IsKekule t := by
  intro μ hμ L t e h1 hp he hmin
  have hm := torMin_of hL h1 hp he hmin
  obtain ⟨hge, ⟨w, rfl⟩ | ⟨k, rfl⟩⟩ := shape hLoc hRB hLS hFR hSy hFB hRP hRM hA hμ h1 hp hm
  · -- three colours
    have hw : ∀ j, 0 < w j := fun j => by
      have := hge ![((j.val : ℕ) : ℤ), 0] 0
      simp [colF, kappa] at this
      linarith
    have two : w 0 = w 1 ∨ w 1 = w 2 ∨ w 0 = w 2 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨w', η, hη, hel, hg⟩ := hCG w hw hcon.1 hcon.2.1 hcon.2.2
      have hper : IsPeriodic 3 (colF w') := by
        intro x d i
        unfold colF
        congr 1
        rw [ZMod.intCast_eq_intCast_iff]
        fin_cases i <;> simp [Int.modEq_iff_dvd]
      obtain ⟨P0, h0⟩ := hm 3 (colF w') (by norm_num) hper (η / 4) (by linarith)
      let P := 3 * L * (P0 + 1)
      have hP0 : P0 + 1 ≤ P := Nat.le_mul_of_pos_left _ (by omega)
      have : NeZero P := ⟨by omega⟩
      have hd3 : 3 ∣ P := ⟨L * (P0 + 1), by simp only [P]; ring⟩
      have hdL : L ∣ P := ⟨3 * (P0 + 1), by simp only [P]; ring⟩
      have r1 := h0 P (by omega) hdL hd3
      have r2 := hg P hd3
      have hPr : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
      have hE : ∀ u : ZMod 3 → ℝ, elas P (colF u) = ∑ _p : ZMod P × ZMod P, ∑ j, (u j - 1) ^ 2 := by
        intro u
        unfold elas
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [colF, Int.cast_add]
        generalize ((cel p 0 - cel p 1 : ℤ) : ZMod 3) = z
        have hs : ∑ d : Fin 3, (u (z + (kappa d : ℤ)) - 1) ^ 2 = ∑ d : ZMod 3, (u (z + d) - 1) ^ 2 := by
          refine Fintype.sum_congr _ _ fun d => ?_
          congr 3
          fin_cases d <;> rfl
        rw [hs]
        exact Fintype.sum_equiv (Equiv.addLeft z) _ _ fun _ => rfl
      unfold torE at r1
      rw [hE, hE, hel] at r1
      have : 1 / (2 * (P : ℝ) ^ 2) * (η * (P : ℝ) ^ 2) ≤
          1 / (2 * (P : ℝ) ^ 2) * (trF (fun x => |x|) (Tor P P (colF w')) - trF (fun x => |x|) (Tor P P (colF w))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : 1 / (2 * (P : ℝ) ^ 2) * (η * (P : ℝ) ^ 2) = η / 2 := by field_simp
      rw [e2] at this
      linarith
    have all3 : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases two with h | h | h
    · refine ⟨w 0, w 2, 2, fun x d => ?_⟩
      simp only [colF]
      generalize ((x 0 - x 1 + kappa d : ℤ) : ZMod 3) = j
      rcases all3 j with rfl | rfl | rfl <;> simp [h] <;> intro hh <;> exact absurd hh (by decide)
    · refine ⟨w 1, w 0, 0, fun x d => ?_⟩
      simp only [colF]
      generalize ((x 0 - x 1 + kappa d : ℤ) : ZMod 3) = j
      rcases all3 j with rfl | rfl | rfl <;> simp [h] <;> intro hh <;> exact absurd hh (by decide)
    · refine ⟨w 0, w 1, 1, fun x d => ?_⟩
      simp only [colF]
      generalize ((x 0 - x 1 + kappa d : ℤ) : ZMod 3) = j
      rcases all3 j with rfl | rfl | rfl <;> simp [h] <;> intro hh <;> exact absurd hh (by decide)
  · -- constant along each direction
    have hk : ∀ d, 1 ≤ k d := fun d => hge 0 d
    by_cases h12 : k 1 = k 2
    · by_cases h20 : k 2 = k 0
      · refine ⟨k 0, k 0, 0, fun x d => ?_⟩
        rw [ite_self]
        fin_cases d
        · rfl
        · exact h12.trans h20
        · exact h20
      · exfalso
        have hr := hm.rot' hSy hp
        exact no_const hLoc hRB hLS hFR hSy hFB hRP hRM hA hSw hμ (fun d => k (d + 1)) h1 hr (fun d => hk _) h20
    · exact (no_const hLoc hRB hLS hFR hSy hFB hRP hRM hA hSw hμ k h1 hm hk h12).elim

end Gr

end

theorem OMA.solution : type_of% @OMA.S_graphene_huckel_peierls_all_minimizers_kekule.main :=
  Gr.final (Gr.GrLink.link Gr.GrWalk.walk) Gr.GrWalk.loc Gr.GrTrace.rankBound Gr.GrTrace.logToSqrt Gr.GrRefl.refPos
    Gr.GrRefl.resMoment Gr.GrBlock.foldBlock Gr.GrRank.foldRank Gr.Sym.sym (Gr.GrSwap.swap Gr.GrTrace.rankBound)
    (Gr.GrGain.colGain Gr.GrBloch.blochCol Gr.GrTrace.logToSqrt) Gr.Sym.alg
