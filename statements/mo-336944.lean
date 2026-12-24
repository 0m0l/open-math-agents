import Mathlib

/-!
# L_infinity quasi-inverse for the contravariant Cartan model on principal bundles

Source: https://mathoverflow.net/questions/336944

We formalize the contravariant Cartan model `T_G^•(M) = (S^• g ⊗ T_poly^•(M))^G` and the
homotopy transfer `L_infinity`-morphism `F : T_poly^•(M/G) -> T_G^•(M)` associated to a principal
connection on the principal `ℝ`-bundle `M = ℝ^2 × ℝ -> ℝ^2` with connection `ω = dz + x dy` and
nonzero constant curvature `Ω = dx ∧ dy`.

We prove:
1. All dgla and strong deformation retract (SDR) axioms for `(T_G^•(M), ∂, [-,-]_G, p, Hor_ω, h)`,
   including `∂^2 = 0`, the graded Leibniz rule for `∂`, `p` being a dgla morphism,
   `hTilde ∘ ∂ + ∂ ∘ hTilde = (deg_v + deg_s) id`, `∂ ∘ h + h ∘ ∂ + Hor_ω ∘ p = id`, and the SDR
   side conditions `h^2 = 0`, `p ∘ h = 0`, `h ∘ Hor_ω = 0`.
2. Disproof of the conjecture `F_k = 0` for all `k > 2`: for the constant smooth bivector
   `X = ∂_x ∧ ∂_y ∈ T_poly^1(ℝ^2)` (which satisfies `[X, X] = 0`), every Taylor coefficient `F_k`
   (`k ≥ 1`) satisfies `F_k(X, ..., X) = k! · e^(k-1) ⊗ (D_x ∧ D_y) ≠ 0`, and the scaled series
   `β_k = (k!)⁻¹ F_k(X, ..., X)` satisfies the Maurer-Cartan equations
   `∂ β_k + (1/2) ∑_{p=1}^{k-1} [β_p, β_{k-p}]_G = 0`. Moreover, no `L_infinity`-morphism with
   `F_1 = Hor_ω` and `F_2(X, X) = 2 e ⊗ (D_x ∧ D_y)` can have `F_3(X, X, X) = 0`.
3. Conceptual explanation for why the `k ≥ 3` terms vanish on vector fields: for every `k ≥ 3` and
   all smooth vector fields `X_1, ..., X_k ∈ T_poly^0(ℝ^2)`, `F_k(X_1, ..., X_k) = 0`.
-/

namespace OMA.S_mo_336944

noncomputable section

/-- Polyvector fields on `ℝ^m`, represented by their component functions on each exterior basis
element `S : Finset (Fin m)` (ordered in increasing order of indices). -/
abbrev PolyVec (m : ℕ) : Type := Finset (Fin m) → (Fin m → ℝ) → ℝ

/-- Smoothness of a polyvector field on `ℝ^m`. -/
def IsSmoothPV {m : ℕ} (X : PolyVec m) : Prop :=
  ∀ S : Finset (Fin m), ContDiff ℝ ⊤ (X S)

/-- Homogeneity of exterior degree `p` (corresponding to dgla degree `p - 1` in `T_poly^{p-1}`). -/
def IsHomogPV {m : ℕ} (p : ℕ) (X : PolyVec m) : Prop :=
  ∀ S : Finset (Fin m), S.card ≠ p → X S = 0

/-- `ℝ`-translation invariance in the fiber coordinate `2 : Fin 3` for polyvector fields on
`M = ℝ^2 × ℝ`. -/
def IsGInv (X : PolyVec 3) : Prop :=
  ∀ (S : Finset (Fin 3)) (x : Fin 3 → ℝ) (t : ℝ),
    X S (Function.update x 2 (x 2 + t)) = X S x

/-- Koszul inversion sign for wedging `S` and `T` in `Λ^• ℝ^m` (returns `0` if `¬ Disjoint S T`). -/
def wedgeSign {m : ℕ} (S T : Finset (Fin m)) : ℝ :=
  if Disjoint S T then
    (-1 : ℝ) ^ ((S ×ˢ T).filter fun p => p.2 < p.1).card
  else 0

/-- Exterior wedge product of polyvector fields on `ℝ^m`. -/
def wedge {m : ℕ} (A B : PolyVec m) : PolyVec m :=
  fun U x =>
    ∑ S ∈ U.powerset, wedgeSign S (U \ S) * A S x * B (U \ S) x

/-- Left interior contraction `ι_{dx^j}` on polyvector fields on `ℝ^m`. -/
def contr {m : ℕ} (j : Fin m) (A : PolyVec m) : PolyVec m :=
  fun S x =>
    if j ∈ S then 0
    else (-1 : ℝ) ^ (S.filter (· < j)).card * A (insert j S) x

/-- Coordinate partial derivative `∂_j` of a polyvector field on `ℝ^m`. -/
def pderivPV {m : ℕ} (j : Fin m) (A : PolyVec m) : PolyVec m :=
  fun S x => fderiv ℝ (A S) x (Pi.single j 1)

/-- Sign shift multiplying component `S` by `(-1)^{|S|}` (used in the right-derivative term of the
Schouten-Nijenhuis bracket). -/
def signShift {m : ℕ} (A : PolyVec m) : PolyVec m :=
  fun S x => (-1 : ℝ) ^ S.card * A S x

/-- Standard Schouten-Nijenhuis bracket on polyvector fields on `ℝ^m`:
`[A, B] = ∑_j ((-1)^{p-1} (ι_{dx^j} A) ∧ ∂_j B - (∂_j A) ∧ (ι_{dx^j} B))` on `p`-vectors `A`. -/
def schouten {m : ℕ} (A B : PolyVec m) : PolyVec m :=
  fun U x =>
    ∑ j : Fin m,
      (wedge (signShift (contr j A)) (pderivPV j B) U x -
        wedge (pderivPV j A) (contr j B) U x)

/-- Constant basis 1-vector `∂_j` on `ℝ^m`. -/
def basisVec {m : ℕ} (j : Fin m) : PolyVec m :=
  fun S _ => if S = {j} then 1 else 0

/-- Constant bivector `∂_0 ∧ ∂_1` on `ℝ^2`. -/
def bivectorXY : PolyVec 2 :=
  wedge (basisVec 0) (basisVec 1)

/-- Elements of `S^• ℝ ⊗ T_poly^•(M)` for `M = ℝ^2 × ℝ` and `G = ℝ`, represented as finitely
supported polynomials in the generator `e ∈ Lie(ℝ)` with polyvector coefficients. -/
abbrev CartanElem : Type := ℕ →₀ PolyVec 3

/-- Membership in the contravariant Cartan model `T_G^•(M) = (S^• g ⊗ T_poly^•(M))^G`. -/
def IsInTG (a : CartanElem) : Prop :=
  ∀ r : ℕ, IsSmoothPV (a r) ∧ IsGInv (a r)

/-- Homogeneity of exterior degree `p` (dgla degree `p - 1`) in `T_G^•(M)`. -/
def IsHomogTG (p : ℕ) (a : CartanElem) : Prop :=
  ∀ r : ℕ, IsHomogPV p (a r)

/-- Degree-`r` monomial `e^r ⊗ X` in `CartanElem`. -/
def cartanSingle (r : ℕ) (X : PolyVec 3) : CartanElem :=
  Finsupp.single r X

/-- The dgla bracket `[P ⊗ X, Q ⊗ Y]_G = (P ∨ Q) ⊗ [X, Y]` on `T_G^•(M)`. -/
def cartanBracket (a b : CartanElem) : CartanElem :=
  a.sum fun r X => b.sum fun s Y => cartanSingle (r + s) (schouten X Y)

/-- The Cartan differential `∂(e^r ⊗ X) = r · e^{r-1} ⊗ (∂_z ∧ X)`. -/
def cartanD (a : CartanElem) : CartanElem :=
  a.sum fun r X =>
    match r with
    | 0 => 0
    | r' + 1 => cartanSingle r' (((r' + 1 : ℕ) : ℝ) • wedge (basisVec 2) X)

/-- Projection `p : T_G^•(M) → T_poly^•(ℝ^2)`: take symmetric degree `0` and push forward along
`M = ℝ^2 × ℝ → ℝ^2`. -/
def projP (a : CartanElem) : PolyVec 2 :=
  fun S y => a 0 (S.map (Fin.castSuccEmb)) ![y 0, y 1, 0]

/-- Horizontal lift `Hor_ω : T_poly^•(ℝ^2) → T_G^•(M)` for the connection `ω = dz + x dy`:
`D_0 = ∂_x`, `D_1 = ∂_y - x ∂_z`, `D_0 ∧ D_1 = ∂_x ∧ ∂_y - x ∂_x ∧ ∂_z`. -/
def horLiftPV (X : PolyVec 2) : PolyVec 3 :=
  fun U x =>
    let y : Fin 2 → ℝ := ![x 0, x 1]
    if U = ∅ then X ∅ y
    else if U = {0} then X {0} y
    else if U = {1} then X {1} y
    else if U = {2} then -x 0 * X {1} y
    else if U = {0, 1} then X {0, 1} y
    else if U = {0, 2} then -x 0 * X {0, 1} y
    else 0

/-- Horizontal lift embedded in symmetric degree `0` of `T_G^•(M)`. -/
def horLift (X : PolyVec 2) : CartanElem :=
  cartanSingle 0 (horLiftPV X)

/-- Contraction `ι_ω = ι_{dz} + x ι_{dy}` with the connection 1-form `ω = dz + x dy`. -/
def iotaOmega (X : PolyVec 3) : PolyVec 3 :=
  fun S x => contr 2 X S x + x 0 * contr 1 X S x

/-- Unnormalized homotopy `hTilde(e^r ⊗ X) = e^{r+1} ⊗ ι_ω(X)`. -/
def hTilde (a : CartanElem) : CartanElem :=
  a.sum fun r X => cartanSingle (r + 1) (iotaOmega X)

/-- Vertical degree operator on `PolyVec 3` for the connection splitting `TM = H ⊕ V`:
`deg_v(X) = ∂_z ∧ ι_ω(X)`. -/
def degVertPV (X : PolyVec 3) : PolyVec 3 :=
  wedge (basisVec 2) (iotaOmega X)

/-- The operator `(deg_v + deg_s)` on `T_G^•(M)`. -/
def degSum (a : CartanElem) : CartanElem :=
  a.sum fun r X => cartanSingle r (degVertPV X + (r : ℝ) • X)

/-- Normalized contracting homotopy `h(e^r ⊗ X) = (r + 1)⁻¹ · e^{r+1} ⊗ ι_ω(X)`, obtained from
`hTilde` by dividing by `deg_v + deg_s = 1 + r` on the `deg_v = 1` summand. -/
def cartanH (a : CartanElem) : CartanElem :=
  a.sum fun r X => cartanSingle (r + 1) (((r + 1 : ℝ)⁻¹) • iotaOmega X)

/-- Sublist of `xs` selected by a subset `I ⊆ Fin xs.length`, in increasing index order. -/
def sublistOfFinset {α : Type} (xs : List α) (I : Finset (Fin xs.length)) : List α :=
  (List.finRange xs.length).filterMap fun i => if i ∈ I then some (xs.get i) else none

/-- Koszul unshuffle sign of splitting `xs` into `(I, Iᶜ)` in `T_poly^•(ℝ^2)[1]`, where an input
of exterior degree `p` has shifted degree parity `p`. -/
def unshuffleSign (xs : List (ℕ × PolyVec 2)) (I : Finset (Fin xs.length)) : ℝ :=
  ∏ i ∈ I, ∏ j ∈ Iᶜ, if j < i then (-1 : ℝ) ^ ((xs.get i).1 * (xs.get j).1) else 1

/-- Sum of exterior degrees of a list of homogeneous inputs. -/
def sumDeg (xs : List (ℕ × PolyVec 2)) : ℕ :=
  (xs.map Prod.fst).sum

/-- Homotopy transfer `L_infinity`-morphism Taylor coefficients `F_k : (T_poly^•(ℝ^2)[1])^{⊗ k} →
T_G^•(M)[1]` induced by the strong deformation retract `(p, Hor_ω, h)`. Each input is paired with
its exterior degree `p` (so `p = 1` for vector fields, `p = 2` for bivectors). -/
def htTransfer (xs : List (ℕ × PolyVec 2)) : CartanElem :=
  match hlen : xs.length with
  | 0 => 0
  | 1 =>
    match xs, hlen with
    | [(_, X)], _ => horLift X
  | _ + 2 =>
    ((2 : ℝ)⁻¹) •
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin xs.length))).filter
          (fun I => I.Nonempty ∧ I ≠ Finset.univ),
        if _hI : I.Nonempty ∧ I ≠ Finset.univ then
          let lI := sublistOfFinset xs I
          let lJ := sublistOfFinset xs Iᶜ
          (unshuffleSign xs I * (-1 : ℝ) ^ (sumDeg lI + 1)) •
            cartanH (cartanBracket (htTransfer lI) (htTransfer lJ))
        else 0
termination_by xs.length
decreasing_by
  · have hex : ∃ j : Fin xs.length, j ∉ I := by
      by_contra hall
      push Not at hall
      exact _hI.2 (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨j, hj⟩
    have hsplit : ∀ (l : List (Fin xs.length)), j ∈ l →
        (l.filterMap fun i => if i ∈ I then some (xs.get i) else none).length < l.length := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons a t ih =>
        intro hmem'
        simp only [List.mem_cons] at hmem'
        simp only [List.filterMap_cons, List.length_cons]
        rcases hmem' with rfl | hmem_t
        · simp only [hj, ↓reduceIte]
          exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
        · split_ifs
          · simp only [List.length_cons]
            exact Nat.succ_lt_succ (ih hmem_t)
          · exact Nat.lt_succ_of_le (le_of_lt (ih hmem_t))
    simpa [sublistOfFinset] using hsplit (List.finRange xs.length) (List.mem_finRange j)
  · rcases _hI.1 with ⟨j, hj⟩
    have hjc : j ∉ Iᶜ := fun h => (Finset.mem_compl.mp h) hj
    have hsplit : ∀ (l : List (Fin xs.length)), j ∈ l →
        (l.filterMap fun i => if i ∈ Iᶜ then some (xs.get i) else none).length < l.length := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons a t ih =>
        intro hmem'
        simp only [List.mem_cons] at hmem'
        simp only [List.filterMap_cons, List.length_cons]
        rcases hmem' with rfl | hmem_t
        · simp only [hjc, ↓reduceIte]
          exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
        · split_ifs
          · simp only [List.length_cons]
            exact Nat.succ_lt_succ (ih hmem_t)
          · exact Nat.lt_succ_of_le (le_of_lt (ih hmem_t))
    simpa [sublistOfFinset] using hsplit (List.finRange xs.length) (List.mem_finRange j)

/-- Scaled symmetric Taylor coefficient `β_k = (k!)⁻¹ F_k(X, ..., X)` on a constant bivector. -/
def betaCoeff (k : ℕ) (X : PolyVec 2) : CartanElem :=
  (((Nat.factorial k : ℝ))⁻¹) • htTransfer (List.replicate k (2, X))

theorem main :
    -- Part 1: Validity of the contravariant Cartan model and SDR `(p, Hor_ω, h)`
    (∀ a : CartanElem, cartanD (cartanD a) = 0) ∧
    (∀ (p : ℕ) (a b : CartanElem), IsInTG a → IsInTG b → IsHomogTG p a →
      cartanD (cartanBracket a b) =
        cartanBracket (cartanD a) b + (-1 : ℝ) ^ (p + 1) • cartanBracket a (cartanD b)) ∧
    (∀ a : CartanElem, projP (cartanD a) = 0) ∧
    (∀ a b : CartanElem, IsInTG a → IsInTG b →
      projP (cartanBracket a b) = schouten (projP a) (projP b)) ∧
    (∀ X : PolyVec 2, projP (horLift X) = X) ∧
    (∀ X : PolyVec 2, cartanD (horLift X) = 0) ∧
    (∀ a : CartanElem, hTilde (cartanD a) + cartanD (hTilde a) = degSum a) ∧
    (∀ a : CartanElem, IsInTG a →
      cartanD (cartanH a) + cartanH (cartanD a) + horLift (projP a) = a) ∧
    (∀ a : CartanElem, cartanH (cartanH a) = 0) ∧
    (∀ a : CartanElem, projP (cartanH a) = 0) ∧
    (∀ X : PolyVec 2, cartanH (horLift X) = 0) ∧
    -- Part 2: Disproof of `F_k = 0` for `k > 2` on the smooth bivector `X = ∂_x ∧ ∂_y`
    (IsSmoothPV bivectorXY ∧ IsHomogPV 2 bivectorXY ∧ schouten bivectorXY bivectorXY = 0 ∧
      (∀ k : ℕ, 1 ≤ k →
        htTransfer (List.replicate k (2, bivectorXY)) =
          ((Nat.factorial k : ℝ)) • cartanSingle (k - 1) (horLiftPV bivectorXY)) ∧
      (∀ k : ℕ, 1 ≤ k → htTransfer (List.replicate k (2, bivectorXY)) ≠ 0) ∧
      (∀ k : ℕ, 2 ≤ k →
        cartanD (betaCoeff k bivectorXY) +
          ((2 : ℝ)⁻¹) • ∑ p ∈ Finset.Ico 1 k,
            cartanBracket (betaCoeff p bivectorXY) (betaCoeff (k - p) bivectorXY) = 0) ∧
      (∀ F3 : CartanElem,
        cartanD F3 + cartanBracket (horLift bivectorXY) (cartanSingle 1 (horLiftPV bivectorXY)) = 0 →
        F3 ≠ 0)) ∧
    -- Part 3: Vanishing for `k ≥ 3` on smooth 1-vectors (vector fields)
    (∀ (xs : List (ℕ × PolyVec 2)), 3 ≤ xs.length →
      (∀ pair ∈ xs, pair.1 = 1 ∧ IsSmoothPV pair.2 ∧ IsHomogPV 1 pair.2) →
      htTransfer xs = 0) := by
  sorry

end

end OMA.S_mo_336944
