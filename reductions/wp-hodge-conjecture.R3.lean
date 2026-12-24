import OMAStatements.S_wp_hodge_conjecture
import Mathlib

/-!
# Rational cocycles and support separation

A chain that cannot be moved onto a small algebraic set can be detected
by a rational cocycle. The key point is to separate from the actual set
of representable chains. Passing to its linear span without controlling
unions would only give a sum of separately supported representatives.

The geometric input is a polynomial certificate for generic avoidance.
The remaining period problem is dual. It asks for the values of a
cocycle on smooth cycles, with no choice of a homologous representative.
Rational linearity on the period side is important. Complex linearity
would impose extra restrictions on the rational annihilator.
-/

namespace OMA.R_wp_hodge_conjecture_R3

open OMA.S_wp_hodge_conjecture

/-- Good tuples of hyperplanes contain a nonempty principal open set. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (Y : Set (HSpace n)), SmallSupport n k Y →
    ∃ p : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ, p ≠ 0 ∧
      ∀ L : Fin (k+1) × Fin (n+1) → ℂ, MvPolynomial.eval L p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ j, (∑ i, L (j, i) * z i) ≠ 0

/-- A rational cocycle annihilating cycles on small supports is represented
on smooth cycles by rational linear readings of finitely many off-diagonal
periods. The first condition is the cocycle equation on individual simplices. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    ∀ φ : Simplex (2*k) (HSpace n) → ℚ,
      (∀ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) →
        (∑ i : Fin (2*k+2), (-1 : ℚ) ^ i.val * φ (simplexFace s i)) = 0) →
      (∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n k Y →
        ∀ a : Chain (2*k) (HSpace n), ChainIn Y a → IsCycle a →
          Finsupp.linearCombination ℚ φ a = 0) →
      ∃ (r : ℕ) (ω : Fin r → AmbientForm (HSpace n) (2*k))
        (f : Fin r → (ℂ →ₗ[ℚ] ℚ)),
        (∀ j, OffDiagonalTest X d k (ω j)) ∧
        ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
          Finsupp.linearCombination ℚ φ c = ∑ j, f j (period (ω j) c)

lemma common_projection (generic : H1) {n k : ℕ} {Y Z : Set (HSpace n)}
    (hy : SmallSupport n k Y) (hz : SmallSupport n k Z) :
    SmallSupport n k (Y ∪ Z) := by
  obtain ⟨p, hp, yp⟩ := generic n k Y hy
  obtain ⟨q, hq, zq⟩ := generic n k Z hz
  have existsL : ∃ L, MvPolynomial.eval L (p * q) ≠ 0 := by
    by_contra! he
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro L
    rw [he L, map_zero]
  obtain ⟨L, hL⟩ := existsL
  rw [map_mul] at hL
  refine ⟨?_, fun j i => L (j, i), ?_⟩
  · obtain ⟨A, hA, a⟩ := hy.1
    obtain ⟨B, hB, b⟩ := hz.1
    refine ⟨Set.image2 (· * ·) A B, ?_, ?_⟩
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      obtain ⟨i, hi⟩ := hA u hu
      obtain ⟨j, hj⟩ := hB v hv
      exact ⟨i+j, hi.mul hj⟩
    intro x
    rw [Set.mem_union, a, b]
    constructor
    · rintro (⟨z, hn, e, h⟩ | ⟨z, hn, e, h⟩)
      · refine ⟨z, hn, e, ?_⟩
        rintro _ ⟨u, hu, v, _, rfl⟩
        rw [map_mul, h u hu, zero_mul]
      · refine ⟨z, hn, e, ?_⟩
        rintro _ ⟨u, _, v, hv, rfl⟩
        rw [map_mul, h v hv, mul_zero]
    · rintro ⟨z, hn, e, h⟩
      by_cases ha : ∀ u ∈ A, MvPolynomial.eval z u = 0
      · exact .inl ⟨z, hn, e, ha⟩
      push Not at ha
      obtain ⟨u, hu, hne⟩ := ha
      refine .inr ⟨z, hn, e, fun v hv => ?_⟩
      have hprod := h (u*v) ⟨u, hu, v, hv, rfl⟩
      rw [map_mul] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left hne
  · rintro z hn (h | h)
    · exact yp L (left_ne_zero_of_mul hL) z hn h
    · exact zq L (right_ne_zero_of_mul hL) z hn h

lemma empty_small (n k : ℕ) : SmallSupport n k ∅ := by
  refine ⟨⟨{1}, ?_, ?_⟩, 0, fun _ _ h => h.elim⟩
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    simp

lemma zero_in {E : Type} [TopologicalSpace E] (j : ℕ) (X : Set E) :
    ChainIn X (0 : Chain j E) := by
  intro s hs
  exact (hs rfl).elim

lemma sum_in {E : Type} [TopologicalSpace E] {j : ℕ} {X Y Z : Set E}
    {a b : Chain j E} (ha : ChainIn X a) (hb : ChainIn Y b)
    (hx : X ⊆ Z) (hy : Y ⊆ Z) : ChainIn Z (a + b) := by
  intro s hs t
  by_cases h : a s = 0
  · exact hy (hb s (by simpa [h] using hs) t)
  exact hx (ha s h t)

lemma scale_in {E : Type} [TopologicalSpace E] {j : ℕ} {X : Set E}
    {a : Chain j E} (ha : ChainIn X a) (q : ℚ) : ChainIn X (q • a) := by
  intro s hs t
  apply ha s _ t
  intro h
  exact hs (by simp [h])

lemma cycles_linear {E : Type} [TopologicalSpace E] {j : ℕ}
    {a b : Chain j E} (ha : IsCycle a) (hb : IsCycle b) (q : ℚ) :
    IsCycle (q • a + b) := by
  cases j with
  | zero => trivial
  | succ i =>
    change boundary i a = 0 at ha
    change boundary i b = 0 at hb
    change boundary i _ = 0
    rw [map_add, map_smul, ha, hb, smul_zero, add_zero]

lemma zero_cycle {E : Type} [TopologicalSpace E] (j : ℕ) :
    IsCycle (0 : Chain j E) := by
  cases j with
  | zero => trivial
  | succ i => exact map_zero (boundary i)

/-- A functional on rational chains is determined by its values on simplices. -/
lemma simplex_values {S : Type} (F : (S →₀ ℚ) →ₗ[ℚ] ℚ) :
    Finsupp.linearCombination ℚ (fun s => F (Finsupp.single s 1)) = F := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | single s q =>
    rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem main : H1 → H2 → type_of% @OMA.S_wp_hodge_conjecture.main := by
  intro generic dual n d X smooth k hk c hc hs hz periods
  let M : Submodule ℚ (Chain (2*k) (HSpace n)) :=
    { carrier := {u | ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
        ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = u - a}
      zero_mem' := by
        exact ⟨∅, Set.empty_subset _, empty_small n k, 0, zero_in _ _, zero_cycle _,
          0, zero_in _ _, by simp⟩
      add_mem' := by
        rintro u v ⟨Y, sy, hy, a, ha, za, b, hb, eb⟩ ⟨Z, sz, hz', e, he, ze, f, hf, ef⟩
        refine ⟨Y ∪ Z, Set.union_subset sy sz, common_projection generic hy hz', a + e,
          sum_in ha he Set.subset_union_left Set.subset_union_right, ?_, b + f,
          sum_in hb hf (Set.Subset.refl _) (Set.Subset.refl _), ?_⟩
        · simpa using cycles_linear za ze 1
        · rw [map_add, eb, ef]
          abel
      smul_mem' := by
        rintro q u ⟨Y, sy, hy, a, ha, za, b, hb, eb⟩
        refine ⟨Y, sy, hy, q • a, scale_in ha q, ?_, q • b, scale_in hb q, ?_⟩
        · simpa using cycles_linear za (zero_cycle _) q
        · rw [map_smul, eb, smul_sub] }
  change c ∈ M
  by_contra h
  obtain ⟨F, nonzero, van⟩ := Submodule.exists_le_ker_of_notMem h
  let φ := fun s => F (Finsupp.single s 1)
  have evalφ : Finsupp.linearCombination ℚ φ = F := simplex_values F
  have cocycle : ∀ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) →
      (∑ i : Fin (2*k+2), (-1 : ℚ) ^ i.val * φ (simplexFace s i)) = 0 := by
    intro s hX
    have hin : ChainIn X (Finsupp.single s 1) := by
      intro r hr t
      by_cases e : r = s
      · exact e.symm ▸ hX t
      exact (hr (Finsupp.single_eq_of_ne e)).elim
    have kill : F (boundary (2*k) (Finsupp.single s 1)) = 0 :=
      van ⟨∅, Set.empty_subset _, empty_small n k, 0, zero_in _ _, zero_cycle _,
        Finsupp.single s 1, hin, (sub_zero _).symm⟩
    rw [← evalφ, boundary, Finsupp.linearCombination_single, one_smul, map_sum] at kill
    simpa only [Finsupp.linearCombination_single, smul_eq_mul] using kill
  have annihilator : ∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n k Y →
      ∀ a : Chain (2*k) (HSpace n), ChainIn Y a → IsCycle a →
        Finsupp.linearCombination ℚ φ a = 0 := by
    intro Y sy hy a ha za
    rw [evalφ]
    exact van ⟨Y, sy, hy, a, ha, za, 0, zero_in _ _, by simp⟩
  obtain ⟨r, ω, f, tests, identity⟩ := dual n d X smooth k hk φ cocycle annihilator
  apply nonzero
  rw [← evalφ, identity c hc hs hz]
  exact Finset.sum_eq_zero fun j _ => by rw [periods _ (tests j), map_zero]

end OMA.R_wp_hodge_conjecture_R3
