import Mathlib

/-!
# Spencer symbols and the length of a formally exact compatibility complex

Source: https://mathoverflow.net/questions/499063
Credit: @samuelkahessay

There is no invariant length without a minimality convention. One can
append a split pair by enlarging the last target by a summand, putting
zero in that component and continuing by projection of order zero.
Even the MINIMUM bundle count in the question can change under completion
and is not determined by the sequence of prolonged symbol kernels alone.

Work on the plane with a scalar dependent variable and trivial real bundles.
Use raw partial derivatives, so X and Y are commuting shifts. Each finite
triangle is free Taylor data (realized by its Taylor polynomial). Equalities
modulo EqJ s are equalities of the s-jets at ANY base point. Arrays outside
the indicated triangles are irrelevant. Global surjectivity on arrays in
the last-arrow assertions implies surjectivity for every finite output jet.

* D takes the two pure second derivatives. The kernel at every order from
  two on consists of the box of four free coordinates 1, x, y, xy.
  The homogeneous symbol in degree two therefore has a nonzero xy entry,
  and all higher ones vanish. Thus at g₂ tensor Λ² the Spencer differential
  has zero source (g₃ = 0) and zero target (Λ³ = 0), giving nonzero
  cohomology. The last arrow is the second-order cross difference.
* P is the actual first prolongation j¹D, with the two second derivatives
  and four third derivatives. Its symbol at order three and higher is
  zero, hence involutive. Its two compatibility arrows have order one,
  with ranks 7 and 2. The three systems here are formally integrable,
  as witnessed by the solution jet extensions in Symbols.
* H takes just the four third derivatives. It has the very same zero
  symbol spaces at orders three and above as P. Its one compatibility
  arrow consists of the three adjacent curls. The distinction between
  the two target presentations matters, even though neither has a
  redundant equation at the level of values.

The displayed complexes are shortest. D and H fail surjectivity at
specific finite orders. For P, Short would be necessary for any
three-bundle complex, allowing every order q including zero, every
target rank e and even unrelated linear maps at different jet levels.
This also includes termination after P (q = e = 0). The obstruction uses
rank-nullity on the actual finite-dimensional spaces, and applies to
variable-coefficient compatibility arrows too. No claim is made about
length conventions that remove lower-order equations before counting.
-/

namespace OMA.S_mo_499063

noncomputable section

/-- Taylor coordinates are unnormalised derivatives, first in x, then in y.
Only finite triangles of these arrays enter the exactness assertions. -/
abbrev A := ℕ → ℕ → ℝ
def X (a : A) : A := fun i j => a (i+1) j
def Y (a : A) : A := fun i j => a i (j+1)
def EqJ (n : ℕ) (a b : A) : Prop := ∀ i j, i+j ≤ n → a i j = b i j

/-- A scalar n-jet has one coordinate for each total degree k ≤ n
and x degree i ≤ k. -/
abbrev Ix (n : ℕ) := Σ k : Fin (n+1), Fin (k.val+1)
abbrev Jet (n : ℕ) := Ix n → ℝ
def readJ {n : ℕ} (u : Jet n) : A := fun i j =>
  if h : i+j ≤ n then u ⟨⟨i+j,by omega⟩,⟨i,by change i < (i+j)+1; omega⟩⟩ else 0
def cutJ (s : ℕ) (a : A) : Jet s := fun p => a p.2.val (p.1.val-p.2.val)

/-- First prolongation of the two pure second partials. -/
def multi : Fin 6 → ℕ × ℕ := ![(2,0),(0,2),(3,0),(2,1),(1,2),(0,3)]
def prolong (s : ℕ) : Jet (s+3) →ₗ[ℝ] (Fin 6 → Jet s) where
  toFun u k := cutJ s fun i j => readJ u (i+(multi k).1) (j+(multi k).2)
  map_add' := by
    intro u v
    funext k p
    simp only [Pi.add_apply, cutJ, readJ]
    split <;> simp
  map_smul' := by
    intro c u
    funext k p
    simp only [RingHom.id_apply, Pi.smul_apply, cutJ, readJ]
    split <;> simp

/-- Even arbitrary linear maps on the jet spaces are allowed as a
candidate last arrow of fixed order q and target rank e. -/
def Short (q e : ℕ) : Prop :=
  ∀ s : ℕ, ∃ L : (Fin 6 → Jet (s+q)) →ₗ[ℝ] (Fin e → Jet s),
    LinearMap.range (prolong (s+q)) = LinearMap.ker L ∧ Function.Surjective L

def curl (a b : A) : A := Y a - X b
def cross (a b : A) : A := Y (Y a) - X (X b)

/-- The third order part and the six components of the prolongation,
through output degree n. -/
def Full (n : ℕ) (u c d e f : A) : Prop :=
  EqJ n (X (X (X u))) c ∧ EqJ n (Y (X (X u))) d ∧
  EqJ n (X (Y (Y u))) e ∧ EqJ n (Y (Y (Y u))) f

def Pair (n : ℕ) (u a b : A) : Prop := EqJ n (X (X u)) a ∧ EqJ n (Y (Y u)) b
def Six (n : ℕ) (u a b c d e f : A) : Prop := Pair n u a b ∧ Full n u c d e f

/-- Last two arrows following the prolonged operator. -/
def Seven (n : ℕ) (a b c d e f p q r t l m v : A) : Prop :=
  EqJ n (c - X a) p ∧ EqJ n (d - Y a) q ∧ EqJ n (e - X b) r ∧ EqJ n (f - Y b) t ∧
  EqJ n (curl c d) l ∧ EqJ n (curl d e) m ∧ EqJ n (curl e f) v

def Two (n : ℕ) (p q r t l v w z : A) : Prop :=
  EqJ n (curl p q - l) w ∧ EqJ n (curl r t - v) z

def ComplexD : Prop :=
  (∀ (s : ℕ) (a b : A), (∃ u, Pair (s+2) u a b) ↔ EqJ s (cross a b) 0) ∧
  (∀ w : A, ∃ a b, cross a b = w) ∧
  (∃ a b : A, ¬ ∃ u, Pair 2 u a b)

def ComplexH : Prop :=
  (∀ (s : ℕ) (c d e f : A), (∃ u, Full (s+1) u c d e f) ↔
    EqJ s (curl c d) 0 ∧ EqJ s (curl d e) 0 ∧ EqJ s (curl e f) 0) ∧
  (∀ l m v : A, ∃ c d e f, curl c d = l ∧ curl d e = m ∧ curl e f = v) ∧
  (∃ c d e f : A, ¬ ∃ u, Full 1 u c d e f)

def ComplexP : Prop :=
  (∀ (s : ℕ) (a b c d e f : A), (∃ u, Six (s+1) u a b c d e f) ↔
    Seven s a b c d e f 0 0 0 0 0 0 0) ∧
  (∀ (s : ℕ) (p q r t l m v : A), (∃ a b c d e f, Seven (s+1) a b c d e f p q r t l m v) ↔
    Two s p q r t l v 0 0) ∧
  (∀ w z : A, ∃ p q r t l v, curl p q - l = w ∧ curl r t - v = z)

def Box (n : ℕ) (u : A) : Prop :=
  ∀ i j, i+j ≤ n → 2 ≤ i ∨ 2 ≤ j → u i j = 0
def Quadratic (n : ℕ) (u : A) : Prop :=
  ∀ i j, i+j ≤ n → 3 ≤ i+j → u i j = 0

/-- Kernels at all orders. Their descriptions give extensions to every
higher order by setting all unknown higher entries to zero. -/
def Symbols : Prop :=
  (∀ (s : ℕ) (u : A), Pair s u 0 0 ↔ Box (s+2) u) ∧
  (∀ (s : ℕ) (u : A), Six s u 0 0 0 0 0 0 ↔ Box (s+3) u) ∧
  (∀ (s : ℕ) (u : A), Full s u 0 0 0 0 ↔ Quadratic (s+3) u) ∧
  (∃ u : A, Pair 0 u 0 0 ∧ u 1 1 = 1) ∧
  (∀ (s : ℕ) (u : A), Pair s u 0 0 → ∃ v : A, EqJ (s+2) v u ∧ ∀ t, Pair t v 0 0) ∧
  (∀ (s : ℕ) (u : A), Six s u 0 0 0 0 0 0 →
    ∃ v : A, EqJ (s+3) v u ∧ ∀ t, Six t v 0 0 0 0 0 0) ∧
  (∀ (s : ℕ) (u : A), Full s u 0 0 0 0 →
    ∃ v : A, EqJ (s+3) v u ∧ ∀ t, Full t v 0 0 0 0)

/-- Negative answers, even for minimum length. With the bundle count
in the question the examples D, H, P have minima 3, 3, 4. -/
theorem main :
    Symbols ∧ ComplexD ∧ ComplexH ∧ ComplexP ∧
    (∀ (s : ℕ) (u : Jet (s+3)) (a b c d e f : A),
      prolong s u = ![cutJ s a,cutJ s b,cutJ s c,cutJ s d,cutJ s e,cutJ s f] ↔
      Six s (readJ u) a b c d e f) ∧
    (∀ q e : ℕ, ¬ Short q e) := by
  sorry
end
end OMA.S_mo_499063

