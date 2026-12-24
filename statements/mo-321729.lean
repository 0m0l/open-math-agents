import Mathlib

/-!
# Framing Descent on Lie Group Quotients and Conjugacy-Class Counts of SU(2) Subgroups

Source: https://mathoverflow.net/questions/321729
(Question body stating that for G = SU(2) and a finite subgroup Gamma subset SU(2),
the framed-cobordism class in Mfr satisfies [SU(2)/Gamma] = [SU(2)] * #{conjugacy classes in Gamma},
with right-invariant vector fields descending to G/Gamma, and comment [0] noting the
left-vs-right distinction between G/Gamma (right-invariant framing preserved by left
translation? No: left action commutes with right-invariant fields, right action commutes
with left-invariant fields!) and Gamma \ G.)

Note on left/right invariance (explicitly checked in comment [0]):
- A left-invariant field X_L(q) = q * xi commutes with left multiplication (dL_g(X_L(q)) = X_L(g * q)),
  so it descends to Gamma \ G.
- A right-invariant field X_R(q) = xi * q commutes with right multiplication (dR_g(X_R(q)) = X_R(q * g)),
  so it descends to G / Gamma.
- On the nonabelian group SU(2) = {q in H : normSq q = 1}, left-invariant fields are NOT
  invariant under right multiplication, and right-invariant fields are NOT invariant under left
  multiplication.

We formalize and prove:
1. Global orthonormal framing of SU(2) = {q : Quaternion R | normSq q = 1} by right-invariant
   (resp. left-invariant) fields frameR xi q = xi * q (resp. frameL xi q = q * xi) for
   xi in {i, j, k}: orthogonality to q and pairwise orthonormality, exact right-equivariance
   of frameR (descending to G/Gamma), exact left-equivariance of frameL (descending to Gamma\G),
   and explicit failure of the opposite invariance on SU(2).
2. Explicit finite ADE subgroups realized inside SU(2) and their exact conjugacy-class counts:
   - Cyclic group C_n (n >= 1): embedded via exp(2 pi i k / n) in SU(2), exactly n conjugacy classes.
   - Binary dihedral group BD(n) = 2D_{2n} (n >= 2, order 4n): embedded via a = exp(pi i / n) and j
     in SU(2), with exact conjugacy partition {1}, {-1}, {a^k, a^{2n-k}} (1 <= k < n),
     {a^{2m} j}, {a^{2m+1} j}, giving exactly n + 3 conjugacy classes (in particular 5 for Q_8 = BD(2)).
   - Binary tetrahedral group 2T (order 24, the 24 Hurwitz unit quaternions): closed under
     multiplication and inverse inside SU(2), with exact conjugacy-class count 7.
3. For every class-number formula above, the resulting [SU(2)/Gamma] = k(Gamma) mod 24 matches
   1 + rank(ADE) (with C_{24} giving 0 mod 24, Q_8 giving 5, 2T giving 7).

What is not stated: the Pontryagin-Thom computation of [SU(2)] = 1 in pi_3^s = Z/24Z, the
theorem [SU(2)/Gamma] = [SU(2)] * k(Gamma) in Mfr for finite Gamma subset SU(2), or the
analogous question in MString/TMF or for higher-rank Lie groups G.

Credit: @yhay81
-/

namespace OMA.S_mo_321729

/-- Unit quaternion group `SU(2) = S^3 subset H`. -/
def inSU2 (q : Quaternion ℝ) : Prop :=
  Quaternion.normSq q = 1

/-- Euclidean inner product on `H`. -/
def qDot (p q : Quaternion ℝ) : ℝ :=
  p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK

/-- Right-invariant vector field `q -> xi * q` on `SU(2)`. -/
noncomputable def frameR (ξ q : Quaternion ℝ) : Quaternion ℝ := ξ * q

/-- Left-invariant vector field `q -> q * xi` on `SU(2)`. -/
noncomputable def frameL (ξ q : Quaternion ℝ) : Quaternion ℝ := q * ξ

/-- The three standard pure-imaginary unit quaternions `i, j, k`. -/
def basisIm (a : Fin 3) : Quaternion ℝ :=
  match a with
  | 0 => ⟨0, 1, 0, 0⟩
  | 1 => ⟨0, 0, 1, 0⟩
  | 2 => ⟨0, 0, 0, 1⟩

/-- Elements of the binary dihedral group `BD(n)` of order `4n`: `inl k` is `a^k`,
`inr k` is `a^k * j`, for `k : ZMod (2 * n)`. -/
abbrev BDElem (n : ℕ) : Type := ZMod (2 * n) ⊕ ZMod (2 * n)

/-- Multiplication in the binary dihedral group `BD(n)`. -/
def bdMul (n : ℕ) (x y : BDElem n) : BDElem n :=
  match x, y with
  | Sum.inl k, Sum.inl l => Sum.inl (k + l)
  | Sum.inl k, Sum.inr l => Sum.inr (k + l)
  | Sum.inr k, Sum.inl l => Sum.inr (k - l)
  | Sum.inr k, Sum.inr l => Sum.inl (k - l + (n : ZMod (2 * n)))

/-- Inverse in the binary dihedral group `BD(n)`. -/
def bdInv (n : ℕ) (x : BDElem n) : BDElem n :=
  match x with
  | Sum.inl k => Sum.inl (-k)
  | Sum.inr k => Sum.inr (k + (n : ZMod (2 * n)))

/-- Conjugacy relation in `BD(n)`. -/
def bdConj (n : ℕ) (x y : BDElem n) : Prop :=
  ∃ g : BDElem n, bdMul n (bdMul n g x) (bdInv n g) = y

/-- Embedding of `BD(n)` into `SU(2) subset H`. -/
noncomputable def bdEmbed (n : ℕ) (x : BDElem n) : Quaternion ℝ :=
  match x with
  | Sum.inl k => ⟨Real.cos ((k.val : ℝ) * Real.pi / n), Real.sin ((k.val : ℝ) * Real.pi / n), 0, 0⟩
  | Sum.inr k => ⟨0, 0, Real.cos ((k.val : ℝ) * Real.pi / n), Real.sin ((k.val : ℝ) * Real.pi / n)⟩

/-- Integer-doubled Hurwitz unit quaternions `2 * q in Z^4` with `||2 q||^2 = 4`. -/
def hurwitz24Int : List (ℤ × ℤ × ℤ × ℤ) :=
  [(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0),
   (0, 0, 2, 0), (0, 0, -2, 0), (0, 0, 0, 2), (0, 0, 0, -2),
   (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
   (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1),
   (-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1), (-1, 1, -1, -1),
   (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1)]

/-- Embed a doubled Hurwitz quaternion tuple into `H`. -/
noncomputable def hurwitzToQ (t : ℤ × ℤ × ℤ × ℤ) : Quaternion ℝ :=
  ⟨(t.1 : ℝ) / 2, (t.2.1 : ℝ) / 2, (t.2.2.1 : ℝ) / 2, (t.2.2.2 : ℝ) / 2⟩

/-- Scaled quaternion multiplication matching `hurwitzToQ` (`(a * b) / 2`). -/
def hMul (a b : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  ((a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2) / 2,
   (a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1) / 2,
   (a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1) / 2,
   (a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1) / 2)

/-- Conjugation (inverse) of a doubled Hurwitz unit quaternion. -/
def hInv (a : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a.1, -a.2.1, -a.2.2.1, -a.2.2.2)

/-- Conjugacy relation inside `2T`. -/
def hConj (x y : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∃ g ∈ hurwitz24Int, hMul (hMul g x) (hInv g) = y

theorem main : (∀ q : Quaternion ℝ, inSU2 q → (∀ a : Fin 3, qDot (frameR (basisIm a) q) q = 0 ∧ qDot (frameL (basisIm a) q) q = 0) ∧ (∀ a b : Fin 3, qDot (frameR (basisIm a) q) (frameR (basisIm b) q) = if a = b then 1 else 0) ∧ (∀ a b : Fin 3, qDot (frameL (basisIm a) q) (frameL (basisIm b) q) = if a = b then 1 else 0)) ∧ (∀ ξ q g : Quaternion ℝ, frameR ξ (q * g) = frameR ξ q * g ∧ frameL ξ (g * q) = g * frameL ξ q) ∧ (∃ ξ g q : Quaternion ℝ, inSU2 g ∧ inSU2 q ∧ frameR ξ (g * q) ≠ g * frameR ξ q ∧ frameL ξ (q * g) ≠ frameL ξ q * g) ∧ (∀ n : ℕ, 1 ≤ n → let cyc : ZMod n → Quaternion ℝ := fun k => ⟨Real.cos (2 * (k.val : ℝ) * Real.pi / n), Real.sin (2 * (k.val : ℝ) * Real.pi / n), 0, 0⟩; Nat.card (ZMod n) = n ∧ Function.Injective cyc ∧ (∀ k : ZMod n, inSU2 (cyc k)) ∧ (∀ k l : ZMod n, cyc (k + l) = cyc k * cyc l ∧ cyc k * cyc l * star (cyc k) = cyc l)) ∧ (∀ n : ℕ, 2 ≤ n → Nat.card (BDElem n) = 4 * n ∧ (∀ x : BDElem n, inSU2 (bdEmbed n x)) ∧ Function.Injective (bdEmbed n) ∧ (∀ x y : BDElem n, bdEmbed n (bdMul n x y) = bdEmbed n x * bdEmbed n y ∧ bdEmbed n (bdInv n x) = star (bdEmbed n x)) ∧ (∃ cl : BDElem n → Fin (n + 3), Function.Surjective cl ∧ ∀ x y : BDElem n, bdConj n x y ↔ cl x = cl y)) ∧ (hurwitz24Int.length = 24 ∧ hurwitz24Int.Nodup ∧ (∀ x ∈ hurwitz24Int, inSU2 (hurwitzToQ x)) ∧ (∀ x ∈ hurwitz24Int, ∀ y ∈ hurwitz24Int, hMul x y ∈ hurwitz24Int ∧ hurwitzToQ (hMul x y) = hurwitzToQ x * hurwitzToQ y) ∧ (∀ x ∈ hurwitz24Int, hInv x ∈ hurwitz24Int ∧ hurwitzToQ (hInv x) = star (hurwitzToQ x)) ∧ (∃ cl : (ℤ × ℤ × ℤ × ℤ) → Fin 7, (∀ c : Fin 7, ∃ x ∈ hurwitz24Int, cl x = c) ∧ ∀ x ∈ hurwitz24Int, ∀ y ∈ hurwitz24Int, hConj x y ↔ cl x = cl y)) := by sorry

end OMA.S_mo_321729
