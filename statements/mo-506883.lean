import Mathlib

/-!
# Covering number and Seitz's remark for the Steinberg triality groups `³D₄(q)`

Source: https://mathoverflow.net/questions/506883

In MathOverflow 506883, the author examines the folklore theorem (Arad–Chillag–Moran,
*Groups with a small covering number*, LNM 1112, 1985) that every nontrivial finite group
other than the sporadic Janko group `J₁` has a nontrivial conjugacy class `C` with `C² ≠ G`
(i.e. covering number `cn(G) ≠ 2`). Arad–Chillag–Moran reduced all finite counterexamples
other than `J₁` to the Steinberg triality groups `³D₄(q³)` (modern notation `³D₄(q)`) for odd
prime powers `q`, and ruled them out using an unpublished remark of G. Seitz.

As clarified in the question's edit and comments, closing this gap amounts to proving the
corrected form of Seitz's remark for `G = ³D₄(q)` (`q = p^k` odd) and its consequence
`cn(G) ≠ 2`: there exists a nontrivial element `a ∈ G` such that
1. for every `x ∈ G`, the subgroup `⟨a, x a x⁻¹⟩` is either a `p`-group or embeds into
   `SL₂(𝔽_q)` (note that the comment's quotation `SL₂(p)` is false for `q > p`, while
   embedding into `SL₂(𝔽_q)` is the true statement used in Arad–Chillag–Moran's argument),
   and
2. there exists `g ∈ G` not expressible as a product of two conjugates of `a` in `G`
   (so `C² ≠ G` for the conjugacy class `C = a^G`).

## Construction of `³D₄(q)` via split octonions and triality

Following Springer–Veldkamp (*Octonions, Jordan Algebras and Exceptional Groups*, Ch. 3),
let `K` be a finite field of cardinality `q³` (with `q = p^k`, `p` an odd prime, `k ≥ 1`),
and let `σ : K → K` be the Frobenius automorphism `c ↦ c ^ q` of order `3`, with fixed
subfield `𝔽_q = {c ∈ K | c ^ q = c}`.

On Zorn's vector-matrix realization `SplitOctonion K = K × K × K³ × K³` of the split
octonion algebra over `K`, the simply connected group `Spin₈(K)` is the group of related
triples `(t₁, t₂, t₃) ∈ O(𝕆, N)³` satisfying `t₁(x) · t₂(y) = conj(t₃(conj(x · y)))`
(which automatically forces `det(tᵢ) = 1`), and the triality automorphism is cyclic
permutation `(t₁, t₂, t₃) ↦ (t₂, t₃, t₁)`. Taking fixed points of the twisted Frobenius
`(t₁, t₂, t₃) ↦ (t₂^σ, t₃^σ, t₁^σ)` identifies the Steinberg triality group `³D₄(q)`
canonically with the subgroup `TrialityGroup K q hK` of `SplitOctonion K ≃ₗ[K] SplitOctonion K`
consisting of norm-preserving `K`-linear equivalences `t` satisfying
`t(x) · t^σ(y) = conj(t^(σ²)(conj(x · y)))` for all `x, y ∈ SplitOctonion K`.
-/

namespace OMA.S_mo_506883

/-- Zorn's vector-matrix realization of the split octonion algebra over `K`:
`(a, b, u, v)` represents the Zorn matrix `[[a, u], [v, b]]` with `a, b ∈ K` and `u, v ∈ K³`. -/
abbrev SplitOctonion (K : Type*) := K × K × (Fin 3 → K) × (Fin 3 → K)

/-- Standard dot product on `K³`. -/
def dot3 {K : Type*} [CommRing K] (u v : Fin 3 → K) : K :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product on `K³`. -/
def cross3 {K : Type*} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Zorn's vector-matrix multiplication on `SplitOctonion K`. -/
def octMul {K : Type*} [CommRing K] (x y : SplitOctonion K) : SplitOctonion K :=
  ( x.1 * y.1 + dot3 x.2.2.1 y.2.2.2,
    x.2.1 * y.2.1 + dot3 x.2.2.2 y.2.2.1,
    fun i => x.1 * y.2.2.1 i + y.2.1 * x.2.2.1 i - cross3 x.2.2.2 y.2.2.2 i,
    fun i => y.1 * x.2.2.2 i + x.2.1 * y.2.2.2 i + cross3 x.2.2.1 y.2.2.1 i )

/-- Canonical involution (conjugation) on `SplitOctonion K`. -/
def octConj {K : Type*} [CommRing K] (x : SplitOctonion K) : SplitOctonion K :=
  (x.2.1, x.1, -x.2.2.1, -x.2.2.2)

/-- Split octonion quadratic norm `N(a, b, u, v) = a * b - u · v`. -/
def octNorm {K : Type*} [CommRing K] (x : SplitOctonion K) : K :=
  x.1 * x.2.1 - dot3 x.2.2.1 x.2.2.2

/-- Coordinatewise `q`-th power map on `SplitOctonion K`. -/
def octFrob {K : Type*} [CommRing K] (q : ℕ) (x : SplitOctonion K) : SplitOctonion K :=
  (x.1 ^ q, x.2.1 ^ q, fun i => (x.2.2.1 i) ^ q, fun i => (x.2.2.2 i) ^ q)

/-- The Frobenius-twisted linear map `t^σ` defined via `σ ∘ t ∘ σ²` on `SplitOctonion K`. -/
def frobConj {K : Type*} [CommRing K] (q : ℕ)
    (t : SplitOctonion K ≃ₗ[K] SplitOctonion K) : SplitOctonion K → SplitOctonion K :=
  fun x => octFrob q (t (octFrob (q ^ 2) x))

/-- The twice Frobenius-twisted linear map `t^(σ²)` defined via `σ² ∘ t ∘ σ` on `SplitOctonion K`. -/
def frobConj2 {K : Type*} [CommRing K] (q : ℕ)
    (t : SplitOctonion K ≃ₗ[K] SplitOctonion K) : SplitOctonion K → SplitOctonion K :=
  fun x => octFrob (q ^ 2) (t (octFrob q x))

/-- The fixed subfield `𝔽_q = {c ∈ K | c ^ (p ^ k) = c}` inside a field `K` of characteristic `p`. -/
def fixedSubfield (K : Type*) [Field K] (p k : ℕ) [Fact p.Prime] [CharP K p] : Subfield K where
  carrier := { c : K | c ^ (p ^ k) = c }
  mul_mem' := fun ha hb => by
    change _ ^ (p ^ k) = _ at ha hb ⊢
    rw [mul_pow, ha, hb]
  one_mem' := by
    change (1 : K) ^ (p ^ k) = 1
    exact one_pow _
  add_mem' := fun {a b} ha hb => by
    change a ^ (p ^ k) = a at ha
    change b ^ (p ^ k) = b at hb
    change (a + b) ^ (p ^ k) = a + b
    rw [add_pow_char_pow a b p k, ha, hb]
  zero_mem' := by
    change (0 : K) ^ (p ^ k) = 0
    exact zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  neg_mem' := fun {a} ha => by
    change a ^ (p ^ k) = a at ha
    change (-a) ^ (p ^ k) = -a
    have h0 : (-a + a) ^ (p ^ k) = (-a) ^ (p ^ k) + a ^ (p ^ k) := add_pow_char_pow (-a) a p k
    rw [neg_add_cancel, zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero), ha] at h0
    exact eq_neg_of_add_eq_zero_left h0.symm
  inv_mem' := fun {a} ha => by
    change a ^ (p ^ k) = a at ha
    change a⁻¹ ^ (p ^ k) = a⁻¹
    rw [inv_pow, ha]

/-- The Steinberg triality group `³D₄(q)`, realized as the subgroup of norm-preserving
`K`-linear equivalences `t` of `SplitOctonion K` (with `|K| = q³`) satisfying the twisted
triality identity `t(x) · t^σ(y) = conj(t^(σ²)(conj(x · y)))`. -/
def TrialityGroup (K : Type*) [Field K] [Fintype K] (q : ℕ) (hK : Fintype.card K = q ^ 3) :
    Subgroup (SplitOctonion K ≃ₗ[K] SplitOctonion K) where
  carrier := { t |
    (∀ x, octNorm (t x) = octNorm x) ∧
    (∀ x y, octMul (t x) (frobConj q t y) = octConj (frobConj2 q t (octConj (octMul x y)))) }
  one_mem' := by
    have hpow : ∀ c : K, c ^ (q ^ 3) = c := fun c => by
      have h := FiniteField.pow_card c
      rwa [hK] at h
    have hf12 : ∀ x : SplitOctonion K, octFrob q (octFrob (q ^ 2) x) = x := fun x => by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · change (x.1 ^ q ^ 2) ^ q = x.1
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
      · change (x.2.1 ^ q ^ 2) ^ q = x.2.1
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
      · funext i
        change ((x.2.2.1 i) ^ q ^ 2) ^ q = x.2.2.1 i
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
      · funext i
        change ((x.2.2.2 i) ^ q ^ 2) ^ q = x.2.2.2 i
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
    have hf21 : ∀ x : SplitOctonion K, octFrob (q ^ 2) (octFrob q x) = x := fun x => by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · change (x.1 ^ q) ^ q ^ 2 = x.1
        rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
      · change (x.2.1 ^ q) ^ q ^ 2 = x.2.1
        rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
      · funext i
        change ((x.2.2.1 i) ^ q) ^ q ^ 2 = x.2.2.1 i
        rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
      · funext i
        change ((x.2.2.2 i) ^ q) ^ q ^ 2 = x.2.2.2 i
        rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
    have hconj : ∀ x : SplitOctonion K, octConj (octConj x) = x := fun x => by
      simp [octConj]
    refine ⟨fun _ => rfl, fun x y => ?_⟩
    have h1 : ∀ z : SplitOctonion K, (1 : SplitOctonion K ≃ₗ[K] SplitOctonion K) z = z :=
      fun _ => rfl
    simp only [frobConj, frobConj2, h1, hf12, hf21, hconj]
  mul_mem' := by
    intro t₁ t₂ ht₁ ht₂
    have hpow : ∀ c : K, c ^ (q ^ 3) = c := fun c => by
      have h := FiniteField.pow_card c
      rwa [hK] at h
    have hf12 : ∀ x : SplitOctonion K, octFrob q (octFrob (q ^ 2) x) = x := fun x => by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · change (x.1 ^ q ^ 2) ^ q = x.1
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
      · change (x.2.1 ^ q ^ 2) ^ q = x.2.1
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
      · funext i
        change ((x.2.2.1 i) ^ q ^ 2) ^ q = x.2.2.1 i
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
      · funext i
        change ((x.2.2.2 i) ^ q ^ 2) ^ q = x.2.2.2 i
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
    have hf21 : ∀ x : SplitOctonion K, octFrob (q ^ 2) (octFrob q x) = x := fun x => by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · change (x.1 ^ q) ^ q ^ 2 = x.1
        rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
      · change (x.2.1 ^ q) ^ q ^ 2 = x.2.1
        rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
      · funext i
        change ((x.2.2.1 i) ^ q) ^ q ^ 2 = x.2.2.1 i
        rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
      · funext i
        change ((x.2.2.2 i) ^ q) ^ q ^ 2 = x.2.2.2 i
        rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
    have hconj : ∀ x : SplitOctonion K, octConj (octConj x) = x := fun x => by
      simp [octConj]
    refine ⟨fun x => by rw [LinearEquiv.mul_apply, ht₁.1, ht₂.1], fun x y => ?_⟩
    have hfc1 : frobConj q (t₁ * t₂) y = frobConj q t₁ (frobConj q t₂ y) := by
      simp only [frobConj, LinearEquiv.mul_apply, hf21]
    have hfc2 : ∀ z, frobConj2 q (t₁ * t₂) z = frobConj2 q t₁ (frobConj2 q t₂ z) := fun z => by
      simp only [frobConj2, LinearEquiv.mul_apply, hf12]
    rw [LinearEquiv.mul_apply, hfc1, ht₁.2, ht₂.2, hconj, ← hfc2]
  inv_mem' := by
    intro t ht
    have hpow : ∀ c : K, c ^ (q ^ 3) = c := fun c => by
      have h := FiniteField.pow_card c
      rwa [hK] at h
    have hf12 : ∀ x : SplitOctonion K, octFrob q (octFrob (q ^ 2) x) = x := fun x => by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · change (x.1 ^ q ^ 2) ^ q = x.1
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
      · change (x.2.1 ^ q ^ 2) ^ q = x.2.1
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
      · funext i
        change ((x.2.2.1 i) ^ q ^ 2) ^ q = x.2.2.1 i
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
      · funext i
        change ((x.2.2.2 i) ^ q ^ 2) ^ q = x.2.2.2 i
        rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
    have hf21 : ∀ x : SplitOctonion K, octFrob (q ^ 2) (octFrob q x) = x := fun x => by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · change (x.1 ^ q) ^ q ^ 2 = x.1
        rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
      · change (x.2.1 ^ q) ^ q ^ 2 = x.2.1
        rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
      · funext i
        change ((x.2.2.1 i) ^ q) ^ q ^ 2 = x.2.2.1 i
        rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
      · funext i
        change ((x.2.2.2 i) ^ q) ^ q ^ 2 = x.2.2.2 i
        rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
    have hconj : ∀ x : SplitOctonion K, octConj (octConj x) = x := fun x => by
      simp [octConj]
    refine ⟨fun x => by
      have h := ht.1 (t⁻¹ x)
      change octNorm (t (t.symm x)) = octNorm (t.symm x) at h
      rw [t.apply_symm_apply] at h
      exact h.symm, fun x y => ?_⟩
    have h1 := ht.2 (t⁻¹ x) (frobConj q t⁻¹ y)
    have htx : t (t⁻¹ x) = x := t.apply_symm_apply x
    have hty : frobConj q t (frobConj q t⁻¹ y) = y := by
      simp only [frobConj, hf21]
      change octFrob q (t (t.symm (octFrob (q ^ 2) y))) = y
      rw [t.apply_symm_apply, hf12]
    rw [htx, hty] at h1
    have h2 : frobConj2 q t⁻¹ (octConj (octMul x y)) =
        octConj (octMul (t⁻¹ x) (frobConj q t⁻¹ y)) := by
      rw [h1, hconj]
      simp only [frobConj2, hf12]
      change octFrob (q ^ 2) (t.symm (t (octFrob q _))) = _
      rw [t.symm_apply_apply, hf21]
    rw [h2, hconj]

/-- For every odd prime power `q = p ^ k` and finite field `K` of cardinality `q ^ 3`,
the Steinberg triality group `G = ³D₄(q)` contains a non-identity element `a` such that:
1. for every `x ∈ G`, the subgroup `⟨a, x a x⁻¹⟩` is either a `p`-group or embeds into
   `SL₂(𝔽_q)` (Seitz's corrected remark), and
2. there exists `g ∈ G` that cannot be expressed as the product of two conjugates of `a`
   in `G` (hence `C² ≠ G` for the conjugacy class `C = a^G`, closing the gap in
   Arad–Chillag–Moran's covering-number classification). -/
theorem main :
    ∀ (p k : ℕ) [Fact p.Prime],
      p ≠ 2 → 0 < k →
      ∀ (K : Type) [Field K] [Fintype K] [CharP K p]
        (hK : Fintype.card K = (p ^ k) ^ 3),
        let G := TrialityGroup K (p ^ k) hK
        ∃ a : G, a ≠ 1 ∧
          (∀ x : G,
            IsPGroup p (Subgroup.closure ({a, x * a * x⁻¹} : Set G)) ∨
            ∃ f : Subgroup.closure ({a, x * a * x⁻¹} : Set G) →*
              Matrix.SpecialLinearGroup (Fin 2) (fixedSubfield K p k),
              Function.Injective f) ∧
          (∃ g : G, ∀ y z : G, IsConj a y → IsConj a z → y * z ≠ g) := by
  sorry

end OMA.S_mo_506883
