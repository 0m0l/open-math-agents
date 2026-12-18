import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.Equiv.Defs

namespace OMA.S_mo_270196

/-!
# Almost Poincaré duality (`mo-270196`)

Source: https://mathoverflow.net/questions/270196

A connected closed `n`-manifold `M` satisfies *almost Poincaré duality in dimension `k`* if for
every integral cohomology class `x ∈ H^k(M; ℤ)`, the mod-2 Poincaré dual `ρ(x) ∩ [M]_2 ∈
H_{n-k}(M; ℤ/2)` admits an integral lift `a ∈ H_{n-k}(M; ℤ)` with `ρ(a) = ρ(x) ∩ [M]_2`.

We formalize from first principles:
1. **Twisted Bockstein / Wu duality**: From the Bockstein exact sequences of
   `0 → ℤ →[×2] ℤ → ℤ/2 → 0`, non-degeneracy of the mod-2 Kronecker pairing, the Cartan formula
   for `Sq¹`, and the Wu formula `⟨Sq¹ z, [M]_2⟩ = ⟨w₁ ∪ z, [M]_2⟩`, we prove that mod-2
   Poincaré duality intertwines the homology Bockstein `β_*^(2)` with `Sq¹ + w₁ ∪ -`.
2. **Necessary Stiefel-Whitney obstruction**: Almost Poincaré duality in dimension `k < n`
   implies `w₁ ∪ ρ(x) = 0` for all `x ∈ H^k(M; ℤ)`.
3. **Sufficient no-2-torsion condition**: If `H_{n-k-1}(M; ℤ)` has no `2`-torsion, then almost
   Poincaré duality holds in dimension `k` (in particular for a closed `4`-manifold in dimension
   `k = 2` whenever `H₁(M; ℤ)` has no `2`-torsion).
4. **Exact criterion under no-4-torsion**: If `H_{n-k-1}(M; ℤ)` has no `4`-torsion (in particular
   for a closed `4`-manifold in dimension `k = 2` when `H₁(M; ℤ)` has no `4`-torsion), then almost
   Poincaré duality holds in dimension `k` if and only if `w₁ ∪ ρ(x) = 0` for all `x ∈ H^k(M; ℤ)`.
5. **Orientability and dimension `0`**: Integral duality commuting with mod-2 reduction implies
   almost Poincaré duality; conversely, almost Poincaré duality in dimension `0` forces `w₁ = 0`.
6. **Explicit cellular verification for `ℝP^{2m}` (`m ≥ 1`)**: Constructing the cellular chain
   and cochain complexes of `ℝP^{2m}` directly and taking `ker / im` quotients, `ℝP^{2m}`
   satisfies almost Poincaré duality in dimension `k ≤ 2m` if and only if `k` is odd or `k = 2m`.
-/

/-- Algebraic cohomology and homology data of a connected closed `n`-manifold equipped with
integral and mod-2 (co)homology, Bockstein exact sequences, mod-2 Poincaré duality, cup product,
non-degenerate Kronecker pairing, and first Stiefel-Whitney / Wu class `w₁`. -/
structure PoincareDualityData (n : ℕ) where
  H_Z : ℕ → Type
  H_Z_coh : ℕ → Type
  H_2 : ℕ → Type
  H_2_coh : ℕ → Type
  instHZ : ∀ k, AddCommGroup (H_Z k)
  instHZcoh : ∀ k, AddCommGroup (H_Z_coh k)
  instH2 : ∀ k, AddCommGroup (H_2 k)
  instH2coh : ∀ k, AddCommGroup (H_2_coh k)
  two_H2 : ∀ k (a : H_2 k), a + a = 0
  two_H2coh : ∀ k (u : H_2_coh k), u + u = 0
  redH : ∀ k, H_Z k →+ H_2 k
  bockH : ∀ k, H_2 (k + 1) →+ H_Z k
  exact_red_bockH : ∀ k (a : H_2 (k + 1)), bockH k a = 0 ↔ ∃ x : H_Z (k + 1), redH (k + 1) x = a
  exact_bock_twoH : ∀ k (x : H_Z k), (∃ a : H_2 (k + 1), bockH k a = x) ↔ x + x = 0
  exact_two_redH : ∀ k (x : H_Z k), redH k x = 0 ↔ ∃ y : H_Z k, y + y = x
  redC : ∀ k, H_Z_coh k →+ H_2_coh k
  bockC : ∀ k, H_2_coh k →+ H_Z_coh (k + 1)
  exact_red_bockC : ∀ k (u : H_2_coh k), bockC k u = 0 ↔ ∃ x : H_Z_coh k, redC k x = u
  pd : ∀ {j k : ℕ}, j + k = n → H_2_coh k ≃+ H_2 j
  cup : ∀ {p q r : ℕ}, p + q = r → H_2_coh p →+ H_2_coh q →+ H_2_coh r
  cup_comm : ∀ {p q r : ℕ} (h1 : p + q = r) (h2 : q + p = r)
    (a : H_2_coh p) (b : H_2_coh q), cup h1 a b = cup h2 b a
  cup_assoc : ∀ {p q r s t u : ℕ} (h1 : p + q = s) (h2 : s + r = u)
    (h3 : q + r = t) (h4 : p + t = u) (a : H_2_coh p) (b : H_2_coh q) (c : H_2_coh r),
    cup h2 (cup h1 a b) c = cup h4 a (cup h3 b c)
  kronecker : ∀ j, H_2_coh j →+ H_2 j →+ ZMod 2
  kronecker_nondeg : ∀ j (a b : H_2 j), (∀ v : H_2_coh j, kronecker j v a = kronecker j v b) → a = b
  evalFund : H_2_coh n →+ ZMod 2
  kronecker_pd : ∀ {j k : ℕ} (h : j + k = n) (v : H_2_coh j) (u : H_2_coh k),
    kronecker j v (pd h u) = evalFund (cup h v u)
  kronecker_bock : ∀ j (v : H_2_coh j) (a : H_2 (j + 1)),
    kronecker j v (redH j (bockH j a)) = kronecker (j + 1) (redC (j + 1) (bockC j v)) a
  cartan_sq1 : ∀ {p q : ℕ} (v : H_2_coh p) (u : H_2_coh q),
    redC (p + q + 1) (bockC (p + q) (cup rfl v u)) =
      cup (by omega : (p + 1) + q = p + q + 1) (redC (p + 1) (bockC p v)) u +
      cup rfl v (redC (q + 1) (bockC q u))
  w1 : H_2_coh 1
  wu_formula : ∀ {m : ℕ} (hm : m + 1 = n) (z : H_2_coh m),
    evalFund (hm ▸ redC (m + 1) (bockC m z)) =
      evalFund (cup (by omega : 1 + m = n) w1 z)
  unit0 : H_2_coh 0
  unit0_lift : ∃ x : H_Z_coh 0, redC 0 x = unit0
  cup_w1_unit0 : cup (Nat.add_comm 1 0) w1 unit0 = w1

instance {n : ℕ} (A : PoincareDualityData n) (k : ℕ) : AddCommGroup (A.H_Z k) := A.instHZ k
instance {n : ℕ} (A : PoincareDualityData n) (k : ℕ) : AddCommGroup (A.H_Z_coh k) := A.instHZcoh k
instance {n : ℕ} (A : PoincareDualityData n) (k : ℕ) : AddCommGroup (A.H_2 k) := A.instH2 k
instance {n : ℕ} (A : PoincareDualityData n) (k : ℕ) : AddCommGroup (A.H_2_coh k) := A.instH2coh k

/-- The mod-2 cohomology Bockstein `Sq¹ = ρ ∘ β : H^k(M; ℤ/2) → H^{k+1}(M; ℤ/2)`. -/
def PoincareDualityData.sq1 {n : ℕ} (A : PoincareDualityData n) (k : ℕ) :
    A.H_2_coh k →+ A.H_2_coh (k + 1) :=
  (A.redC (k + 1)).comp (A.bockC k)

/-- The mod-2 homology Bockstein `β_*^(2) = ρ ∘ β : H_{j+1}(M; ℤ/2) → H_j(M; ℤ/2)`. -/
def PoincareDualityData.sq1H {n : ℕ} (A : PoincareDualityData n) (j : ℕ) :
    A.H_2 (j + 1) →+ A.H_2 j :=
  (A.redH j).comp (A.bockH j)

/-- Almost Poincaré duality in dimension `k` (with `j + k = n`): for every integral cohomology
class `x ∈ H^k(M; ℤ)`, its mod-2 Poincaré dual `ρ(x) ∩ [M]_2 ∈ H_j(M; ℤ/2)` lifts to `H_j(M; ℤ)`. -/
def AlmostPoincareDuality {n : ℕ} (A : PoincareDualityData n) (j k : ℕ) (h : j + k = n) : Prop :=
  ∀ x : A.H_Z_coh k, ∃ a : A.H_Z j, A.pd h (A.redC k x) = A.redH j a

/-- Cellular boundary map `∂_k : C_k(ℝP^{2m}; ℤ) → C_{k-1}(ℝP^{2m}; ℤ)` on the standard CW
structure with one cell in each dimension `0 ≤ k ≤ 2m`. -/
def rpBoundary (m k : ℕ) (x : ℤ) : ℤ :=
  if k % 2 = 0 ∧ 0 < k ∧ k ≤ 2 * m then 2 * x else 0

/-- Cellular coboundary map `δ^k : C^k(ℝP^{2m}; ℤ) → C^{k+1}(ℝP^{2m}; ℤ)`, dual to `∂_{k+1}`. -/
def rpCoboundary (m k : ℕ) (x : ℤ) : ℤ :=
  rpBoundary m (k + 1) x

/-- Integral cellular `k`-cycles of `ℝP^{2m}` (`ker ∂_k` for `0 ≤ k ≤ 2m`). -/
def rpCycles (m k : ℕ) : Type :=
  { x : ℤ // rpBoundary m k x = 0 }

/-- Boundary equivalence relation on cellular `k`-cycles of `ℝP^{2m}` (`x - y ∈ im ∂_{k+1}`). -/
def rpHomSetoid (m k : ℕ) : Setoid (rpCycles m k) where
  r x y := ∃ z : ℤ, rpBoundary m (k + 1) z = x.1 - y.1
  iseqv :=
    { refl := fun x => ⟨0, by simp [rpBoundary]⟩
      symm := fun {x y} ⟨z, hz⟩ => ⟨-z, by
        unfold rpBoundary at hz ⊢
        if h : (k + 1) % 2 = 0 ∧ 0 < k + 1 ∧ k + 1 ≤ 2 * m then
          rw [if_pos h] at hz ⊢; omega
        else
          rw [if_neg h] at hz ⊢; omega⟩
      trans := fun {x y z} ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ => ⟨z₁ + z₂, by
        unfold rpBoundary at h₁ h₂ ⊢
        if h : (k + 1) % 2 = 0 ∧ 0 < k + 1 ∧ k + 1 ≤ 2 * m then
          rw [if_pos h] at h₁ h₂ ⊢; omega
        else
          rw [if_neg h] at h₁ h₂ ⊢; omega⟩ }

/-- Integral cellular homology `H_k(ℝP^{2m}; ℤ) = ker ∂_k / im ∂_{k+1}` (for `k ≤ 2m`). -/
def rpHomZ (m k : ℕ) : Type :=
  Quotient (rpHomSetoid m k)

/-- Mod-2 reduction `ρ_k : H_k(ℝP^{2m}; ℤ) → H_k(ℝP^{2m}; ℤ/2) = ℤ/2`. -/
def rpHomRed (m k : ℕ) : rpHomZ m k → ZMod 2 :=
  Quotient.lift (fun x => (x.1 : ZMod 2)) (fun x y ⟨z, hz⟩ => by
    have heven : ∃ t : ℤ, x.1 - y.1 = 2 * t := by
      unfold rpBoundary at hz
      if h : (k + 1) % 2 = 0 ∧ 0 < k + 1 ∧ k + 1 ≤ 2 * m then
        rw [if_pos h] at hz
        exact ⟨z, hz.symm⟩
      else
        rw [if_neg h] at hz
        exact ⟨0, by omega⟩
    rcases heven with ⟨t, ht⟩
    have hxy : x.1 = y.1 + 2 * t := by omega
    rw [hxy, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, add_zero])

/-- Integral cellular `k`-cocycles of `ℝP^{2m}` (`ker δ^k` for `0 ≤ k ≤ 2m`). -/
def rpCocycles (m k : ℕ) : Type :=
  { x : ℤ // rpCoboundary m k x = 0 }

/-- Coboundary equivalence relation on `rpCocycles m k` handling `k = 0` and `k > 0`. -/
def rpCohomRel (m k : ℕ) (x y : rpCocycles m k) : Prop :=
  if k = 0 then x.1 = y.1 else ∃ z : ℤ, rpCoboundary m (k - 1) z = x.1 - y.1

/-- Setoid for integral cellular cohomology `H^k(ℝP^{2m}; ℤ) = ker δ^k / im δ^{k-1}`. -/
def rpCohomSetoid (m k : ℕ) : Setoid (rpCocycles m k) where
  r := rpCohomRel m k
  iseqv :=
    { refl := fun x => by
        unfold rpCohomRel
        if hk : k = 0 then
          rw [if_pos hk]
        else
          rw [if_neg hk]
          exact ⟨0, by simp [rpCoboundary, rpBoundary]⟩
      symm := fun {x y} h => by
        unfold rpCohomRel at h ⊢
        if hk : k = 0 then
          rw [if_pos hk] at h ⊢
          exact h.symm
        else
          rw [if_neg hk] at h ⊢
          rcases h with ⟨z, hz⟩
          refine ⟨-z, ?_⟩
          unfold rpCoboundary rpBoundary at hz ⊢
          if hc : (k - 1 + 1) % 2 = 0 ∧ 0 < k - 1 + 1 ∧ k - 1 + 1 ≤ 2 * m then
            rw [if_pos hc] at hz ⊢; omega
          else
            rw [if_neg hc] at hz ⊢; omega
      trans := fun {x y z} h₁ h₂ => by
        unfold rpCohomRel at h₁ h₂ ⊢
        if hk : k = 0 then
          rw [if_pos hk] at h₁ h₂ ⊢
          exact h₁.trans h₂
        else
          rw [if_neg hk] at h₁ h₂ ⊢
          rcases h₁ with ⟨z₁, hz₁⟩
          rcases h₂ with ⟨z₂, hz₂⟩
          refine ⟨z₁ + z₂, ?_⟩
          unfold rpCoboundary rpBoundary at hz₁ hz₂ ⊢
          if hc : (k - 1 + 1) % 2 = 0 ∧ 0 < k - 1 + 1 ∧ k - 1 + 1 ≤ 2 * m then
            rw [if_pos hc] at hz₁ hz₂ ⊢; omega
          else
            rw [if_neg hc] at hz₁ hz₂ ⊢; omega }

/-- Integral cellular cohomology `H^k(ℝP^{2m}; ℤ) = ker δ^k / im δ^{k-1}` (for `k ≤ 2m`). -/
def rpCohomZ (m k : ℕ) : Type :=
  Quotient (rpCohomSetoid m k)

/-- Mod-2 reduction `ρ^k : H^k(ℝP^{2m}; ℤ) → H^k(ℝP^{2m}; ℤ/2) = ℤ/2`. -/
def rpCohomRed (m k : ℕ) : rpCohomZ m k → ZMod 2 :=
  Quotient.lift (fun x => (x.1 : ZMod 2)) (fun x y h => by
    change rpCohomRel m k x y at h
    unfold rpCohomRel at h
    if hk : k = 0 then
      rw [if_pos hk] at h
      rw [h]
    else
      rw [if_neg hk] at h
      rcases h with ⟨z, hz⟩
      have heven : ∃ t : ℤ, x.1 - y.1 = 2 * t := by
        unfold rpCoboundary rpBoundary at hz
        if hcond : (k - 1 + 1) % 2 = 0 ∧ 0 < k - 1 + 1 ∧ k - 1 + 1 ≤ 2 * m then
          rw [if_pos hcond] at hz
          exact ⟨z, hz.symm⟩
        else
          rw [if_neg hcond] at hz
          exact ⟨0, by omega⟩
      rcases heven with ⟨t, ht⟩
      have hxy : x.1 = y.1 + 2 * t := by omega
      rw [hxy, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, add_zero])

/-- Main theorem for `mo-270196` (Almost Poincaré duality):
1. Twisted Bockstein / Wu duality: `β_*^(2)(u ∩ [M]_2) = (Sq¹ u + w₁ ∪ u) ∩ [M]_2`.
2. Necessary obstruction: almost Poincaré duality in dimension `k < n` implies `w₁ ∪ ρ(x) = 0`
   for every `x ∈ H^k(M; ℤ)`.
3. Sufficient condition: if `H_{n-k-1}(M; ℤ)` is `2`-torsion-free, almost Poincaré duality holds
   in dimension `k`.
4. Exact criterion under no `4`-torsion: if `H_{n-k-1}(M; ℤ)` has no elements of order `4`, then
   almost Poincaré duality holds in dimension `k` iff `w₁ ∪ ρ(x) = 0` for all `x ∈ H^k(M; ℤ)`.
5. Orientable duality implies almost Poincaré duality, and almost Poincaré duality in dimension
   `0` forces `w₁ = 0`.
6. For every `m ≥ 1` and `k ≤ 2m`, the cellular complexes of `ℝP^{2m}` satisfy `∂² = 0`, `δ² = 0`,
   and `ℝP^{2m}` satisfies almost Poincaré duality in dimension `k` iff `k % 2 = 1 ∨ k = 2 * m`. -/
theorem main :
    (∀ (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h : j + (k + 1) = n)
      (h' : (j + 1) + k = n) (u : A.H_2_coh k),
      A.sq1H j (A.pd h' u) =
        A.pd h (A.sq1 k u + A.cup (Nat.add_comm 1 k) A.w1 u)) ∧
    (∀ (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h' : (j + 1) + k = n),
      AlmostPoincareDuality A (j + 1) k h' →
      ∀ x : A.H_Z_coh k, A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x) = 0) ∧
    (∀ (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h' : (j + 1) + k = n),
      (∀ a : A.H_Z j, a + a = 0 → a = 0) →
      AlmostPoincareDuality A (j + 1) k h') ∧
    (∀ (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h' : (j + 1) + k = n),
      (∀ a : A.H_Z j, (a + a) + (a + a) = 0 → a + a = 0) →
      (AlmostPoincareDuality A (j + 1) k h' ↔
        ∀ x : A.H_Z_coh k, A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x) = 0)) ∧
    (∀ (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h : j + k = n)
      (D : A.H_Z_coh k → A.H_Z j),
      (∀ x, A.redH j (D x) = A.pd h (A.redC k x)) →
      AlmostPoincareDuality A j k h) ∧
    (∀ (n : ℕ) (A : PoincareDualityData n) (j : ℕ) (h' : (j + 1) + 0 = n),
      AlmostPoincareDuality A (j + 1) 0 h' → A.w1 = 0) ∧
    (∀ (m : ℕ), 1 ≤ m →
      (∀ k (x : ℤ), rpBoundary m k (rpBoundary m (k + 1) x) = 0) ∧
      (∀ k (x : ℤ), rpCoboundary m (k + 1) (rpCoboundary m k x) = 0) ∧
      (∀ k, k ≤ 2 * m →
        ((∀ x : rpCohomZ m k, ∃ a : rpHomZ m (2 * m - k),
            rpCohomRed m k x = rpHomRed m (2 * m - k) a) ↔
          (k % 2 = 1 ∨ k = 2 * m)))) := by
  sorry

end OMA.S_mo_270196
