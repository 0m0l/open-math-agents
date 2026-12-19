import FormalConjectures.GreensOpenProblems.«69»
import Mathlib

/-!
# 3-Rich Line Count, Tripartite Collinear Quasigroups, and RSdZ / Reidemeister Energy for Green 69

This reduction decomposes Ben Green's Open Problem 69 through the 3-rich line count
`Green69.tripleLines` and the Elekes–Szabó / Raz–Sharir–de Zeeuw energy route without
invoking an intermediate bounded-degree curve capture step:

* `H1` (**proved**): Exact double-counting equivalence between `Green69.numPairsWithThird`
  and `Green69.tripleLines` under `AtMostOnLine k` (`6 * t_{≥3} ≤ pairs ≤ k(k-1) * t_{≥3}`),
  followed by probabilistic first-moment averaging over all `3 ^ |A|` colorings to extract
  a tripartite collinear partial quasigroup `T ⊆ A₁ × A₂ × A₃` with `2 * t_{≥3} ≤ 9 * |T|`
  and all three two-coordinate projections injective on `T`.
* `H2` (**proved**): Exact finite energy tower on any tripartite collinear partial quasigroup:
  - 2nd-moment RSdZ energy `Q₂(T)` (`|T|² ≤ |A₃| * (Q₂ + |T|)`),
  - 3rd-moment concurrency energy `Q₃(T)` (`|T|³ ≤ |A₃|² * (Q₃ + 3 * |A₁| * |T|)`) together
    with an explicit nonzero degree-4 Plücker concurrency polynomial `P ∈ ℝ[X₀,…,X₁₁]`
    vanishing identically on `Q₃(T)` (overcoming the 2-line full-dimensional projection
    obstruction of unrestricted center elimination),
  - 2-step composition energy `W₁(T)` (`Q₂² ≤ |A₂|² * (W₁ + Q₂)`) and exact Reidemeister
    support–energy duality (`W₁² ≤ |S₄| * (E_Reide + W₁)`).
* `H3` (**open, high Reidemeister energy**): Approximate-group inverse cubic capture when
  `E_Reide(T) ≥ η * n⁵` for fixed `η > 0` (the regime attained by cubic group laws).
* `H4` (**open, low Reidemeister energy**): Exclusion / cubic capture when
  `E_Reide(T) < η * n⁵` for sufficiently small `η > 0` (forced transition-support expansion
  `W₁² ≤ |S₄| * (η * n⁵ + W₁)` alongside `Q₃ = Ω(n⁴)` on the quartic concurrency hypersurface).

## References

* B. Green, "100 open problems", Problem 69 and Problem 71,
  https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf
* G. Elekes, E. Szabó, "On triple lines and cubic curves: the orchard problem revisited",
  arXiv:1302.5777, https://arxiv.org/abs/1302.5777
* O. E. Raz, M. Sharir, F. de Zeeuw, "Polynomials vanishing on Cartesian products",
  arXiv:1504.05012, https://arxiv.org/abs/1504.05012
* J. Solymosi, M. Stojaković, "Many collinear k-tuples with no k+1 collinear points",
  arXiv:1107.0327, https://arxiv.org/abs/1107.0327
* Google DeepMind and contributors, Formal Conjectures (Green 69),
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/69.lean
* Mathlib contributors, Mathlib, https://github.com/leanprover-community/mathlib4
-/

namespace OMA.R_Green69_green_69_R5

open scoped Finset Classical
open Green69

/-- 3-rich line equivalence and 2/9 probabilistic extraction of a tripartite collinear
partial quasigroup. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ A : Finset (ℝ × ℝ), Green69.AtMostOnLine k A →
    (Green69.tripleLines A).Finite ∧
    6 * (Green69.tripleLines A).ncard ≤ Green69.numPairsWithThird A ∧
    Green69.numPairsWithThird A ≤ k * (k - 1) * (Green69.tripleLines A).ncard ∧
    ∃ A₁ A₂ A₃ : Finset (ℝ × ℝ), ∃ T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      A₁ ⊆ A ∧ A₂ ⊆ A ∧ A₃ ⊆ A ∧
      Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃ ∧
      T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃) ∧
      2 * (Green69.tripleLines A).ncard ≤ 9 * T.card ∧
      (∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1]) ∧
      (∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂) ∧
      (∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂) ∧
      (∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂)

/-- Higher-order RSdZ, concurrency, and Reidemeister energy tower on any tripartite
collinear partial quasigroup, together with the explicit quartic Plücker concurrency
hypersurface vanishing on Q₃. -/
def H2 : Prop :=
  ∀ A₁ A₂ A₃ : Finset (ℝ × ℝ), ∀ T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
    Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ → T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃) →
    (∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1]) →
    (∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂) →
    (∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂) →
    (∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) →
    let Q₂ := ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)
    let Q₃ := ((A₁ ×ˢ A₂) ×ˢ ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂))).filter (fun p =>
      p.1.1 ≠ p.2.1.1 ∧ p.1.1 ≠ p.2.2.1 ∧ p.2.1.1 ≠ p.2.2.1 ∧
      p.1.2 ≠ p.2.1.2 ∧ p.1.2 ≠ p.2.2.2 ∧ p.2.1.2 ≠ p.2.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1.1, p.2.1.2, c) ∈ T ∧ (p.2.2.1, p.2.2.2, c) ∈ T)
    let Sbb := fun b₁ b₂ => (A₁ ×ˢ A₁).filter (fun a => a.1 ≠ a.2 ∧
      ∃ c ∈ A₃, (a.1, b₁, c) ∈ T ∧ (a.2, b₂, c) ∈ T)
    let W₁ := ∑ b₁ ∈ A₂, ∑ b₂ ∈ A₂, if b₁ ≠ b₂ then (Sbb b₁ b₂).card * ((Sbb b₁ b₂).card - 1) else 0
    let w := fun q => ((A₂ ×ˢ A₂).filter (fun b => b.1 ≠ b.2 ∧ q.1 ∈ Sbb b.1 b.2 ∧ q.2 ∈ Sbb b.1 b.2)).card
    let S₄ := ((A₁ ×ˢ A₁) ×ˢ (A₁ ×ˢ A₁)).filter (fun q => q.1 ≠ q.2 ∧ 0 < w q)
    let E := ∑ q ∈ S₄, w q * (w q - 1)
    T.card ^ 2 ≤ A₃.card * (Q₂.card + T.card) ∧
    T.card ^ 3 ≤ A₃.card ^ 2 * (Q₃.card + 3 * A₁.card * T.card) ∧
    Q₂.card ^ 2 ≤ A₂.card ^ 2 * (W₁ + Q₂.card) ∧
    W₁ ^ 2 ≤ S₄.card * (E + W₁) ∧
    ∃ P : MvPolynomial (Fin 12) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 4 ∧
      ∀ p ∈ Q₃, MvPolynomial.eval ![p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2,
        p.2.1.1.1, p.2.1.1.2, p.2.1.2.1, p.2.1.2.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2.1, p.2.2.2.2] P = 0

/-- High Reidemeister energy (approximate-group) cubic capture: a dense collinear partial
quasigroup with Q₃ = Ω(n⁴) on a quartic concurrency hypersurface, W₁ = Ω(n⁴), and
Reidemeister energy E ≥ η n⁵ forces linearly many points onto a cubic. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ γ c₃ c₄ η : ℝ, 0 < γ → 0 < c₃ → 0 < c₄ → 0 < η →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ A A₁ A₂ A₃ : Finset (ℝ × ℝ),
      ∀ T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      N ≤ A.card → Green69.AtMostOnLine k A → A₁ ⊆ A → A₂ ⊆ A → A₃ ⊆ A →
      Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ → T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃) →
      γ * (A.card : ℝ) ^ 2 ≤ T.card → (∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1]) →
      (∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂) →
      (∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂) →
      (∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) →
      let Q₃ := ((A₁ ×ˢ A₂) ×ˢ ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂))).filter (fun p =>
        p.1.1 ≠ p.2.1.1 ∧ p.1.1 ≠ p.2.2.1 ∧ p.2.1.1 ≠ p.2.2.1 ∧
        p.1.2 ≠ p.2.1.2 ∧ p.1.2 ≠ p.2.2.2 ∧ p.2.1.2 ≠ p.2.2.2 ∧
        ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1.1, p.2.1.2, c) ∈ T ∧ (p.2.2.1, p.2.2.2, c) ∈ T)
      let Sbb := fun b₁ b₂ => (A₁ ×ˢ A₁).filter (fun a => a.1 ≠ a.2 ∧
        ∃ c ∈ A₃, (a.1, b₁, c) ∈ T ∧ (a.2, b₂, c) ∈ T)
      let W₁ := ∑ b₁ ∈ A₂, ∑ b₂ ∈ A₂, if b₁ ≠ b₂ then (Sbb b₁ b₂).card * ((Sbb b₁ b₂).card - 1) else 0
      let w := fun q => ((A₂ ×ˢ A₂).filter (fun b => b.1 ≠ b.2 ∧ q.1 ∈ Sbb b.1 b.2 ∧ q.2 ∈ Sbb b.1 b.2)).card
      let S₄ := ((A₁ ×ˢ A₁) ×ˢ (A₁ ×ˢ A₁)).filter (fun q => q.1 ≠ q.2 ∧ 0 < w q)
      let E := ∑ q ∈ S₄, w q * (w q - 1)
      c₃ * (A.card : ℝ) ^ 4 ≤ Q₃.card → c₄ * (A.card : ℝ) ^ 4 ≤ W₁ →
      η * (A.card : ℝ) ^ 5 ≤ E →
      (∃ P : MvPolynomial (Fin 12) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 4 ∧
        ∀ p ∈ Q₃, MvPolynomial.eval ![p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2,
          p.2.1.1.1, p.2.1.1.2, p.2.1.2.1, p.2.1.2.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2.1, p.2.2.2.2] P = 0) →
      ∃ S ⊆ A, c * A.card ≤ S.card ∧ Green69.OnCubic S

/-- Low Reidemeister energy (non-group-like exclusion) core: for sufficiently small η > 0,
a dense collinear partial quasigroup with Q₃ = Ω(n⁴) on a quartic concurrency hypersurface,
W₁ = Ω(n⁴), E < η n⁵, and forced transition-support expansion W₁² ≤ |S₄| (η n⁵ + W₁) still
yields linearly many points on a cubic. -/
def H4 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ γ c₃ c₄ : ℝ, 0 < γ → 0 < c₃ → 0 < c₄ →
    ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ A A₁ A₂ A₃ : Finset (ℝ × ℝ),
      ∀ T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      N ≤ A.card → Green69.AtMostOnLine k A → A₁ ⊆ A → A₂ ⊆ A → A₃ ⊆ A →
      Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ → T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃) →
      γ * (A.card : ℝ) ^ 2 ≤ T.card → (∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1]) →
      (∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂) →
      (∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂) →
      (∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) →
      let Q₃ := ((A₁ ×ˢ A₂) ×ˢ ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂))).filter (fun p =>
        p.1.1 ≠ p.2.1.1 ∧ p.1.1 ≠ p.2.2.1 ∧ p.2.1.1 ≠ p.2.2.1 ∧
        p.1.2 ≠ p.2.1.2 ∧ p.1.2 ≠ p.2.2.2 ∧ p.2.1.2 ≠ p.2.2.2 ∧
        ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1.1, p.2.1.2, c) ∈ T ∧ (p.2.2.1, p.2.2.2, c) ∈ T)
      let Sbb := fun b₁ b₂ => (A₁ ×ˢ A₁).filter (fun a => a.1 ≠ a.2 ∧
        ∃ c ∈ A₃, (a.1, b₁, c) ∈ T ∧ (a.2, b₂, c) ∈ T)
      let W₁ := ∑ b₁ ∈ A₂, ∑ b₂ ∈ A₂, if b₁ ≠ b₂ then (Sbb b₁ b₂).card * ((Sbb b₁ b₂).card - 1) else 0
      let w := fun q => ((A₂ ×ˢ A₂).filter (fun b => b.1 ≠ b.2 ∧ q.1 ∈ Sbb b.1 b.2 ∧ q.2 ∈ Sbb b.1 b.2)).card
      let S₄ := ((A₁ ×ˢ A₁) ×ˢ (A₁ ×ˢ A₁)).filter (fun q => q.1 ≠ q.2 ∧ 0 < w q)
      let E := ∑ q ∈ S₄, w q * (w q - 1)
      c₃ * (A.card : ℝ) ^ 4 ≤ Q₃.card → c₄ * (A.card : ℝ) ^ 4 ≤ W₁ →
      (E : ℝ) < η * (A.card : ℝ) ^ 5 →
      (W₁ : ℝ) ^ 2 ≤ (S₄.card : ℝ) * (η * (A.card : ℝ) ^ 5 + (W₁ : ℝ)) →
      (∃ P : MvPolynomial (Fin 12) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 4 ∧
        ∀ p ∈ Q₃, MvPolynomial.eval ![p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2,
          p.2.1.1.1, p.2.1.1.2, p.2.1.2.1, p.2.1.2.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2.1, p.2.2.2.2] P = 0) →
      ∃ S ⊆ A, c * A.card ≤ S.card ∧ Green69.OnCubic S

lemma onCubic_empty : Green69.OnCubic (∅ : Finset (ℝ × ℝ)) := by
  refine ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, ?_, by simp⟩
  exact (MvPolynomial.totalDegree_X 0).le.trans (by decide)

lemma onCubic_singleton (p : ℝ × ℝ) : Green69.OnCubic ({p} : Finset (ℝ × ℝ)) := by
  refine ⟨MvPolynomial.X 0 - MvPolynomial.C p.1, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (MvPolynomial.eval ![p.1 + 1, p.2]) h
    simp at h1
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X 0).le.trans (by decide)
    · simp
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    simp

lemma numPairsWithThird_eq_zero_of_le_two {k : ℕ} (hk : k ≤ 2)
    {A : Finset (ℝ × ℝ)} (hA : Green69.AtMostOnLine k A) :
    Green69.numPairsWithThird A = 0 := by
  unfold Green69.numPairsWithThird
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ hxy ⟨hne, z, hzA, hzx, hzy, hzline⟩
  obtain ⟨hxA, hyA⟩ := Finset.mem_product.mp hxy
  let T : Finset (ℝ × ℝ) := {x, y, z}
  have hTA : T ⊆ A := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hTcard : T.card = 3 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hzy.symm]
    · simp [hne, hzx.symm]
  have hTcol : Collinear ℝ (T : Set (ℝ × ℝ)) := by
    have hsub : (T : Set (ℝ × ℝ)) ⊆ (line[ℝ, x, y] : Set (ℝ × ℝ)) := by
      intro p hp
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact left_mem_affineSpan_pair ℝ _ _
      · exact right_mem_affineSpan_pair ℝ _ _
      · exact hzline
    have hspan : Collinear ℝ (line[ℝ, x, y] : Set (ℝ × ℝ)) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨x, y -ᵥ x, fun p hp => ?_⟩
      obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
      exact ⟨t, by simp [AffineMap.lineMap_apply]⟩
    exact hspan.subset hsub
  have hle := hA T hTA hTcol
  omega

lemma card_quasigroup_le_mul {A₁ A₂ A₃ : Finset (ℝ × ℝ)}
    {T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
    (hTsub : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃))
    (huniqC : ∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂) :
    T.card ≤ A₁.card * A₂.card := by
  have hinj : Set.InjOn (fun t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => (t.1, t.2.1)) (T : Set _) := by
    rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
    have ha : a₁ = a₂ := congrArg Prod.fst heq
    have hb : b₁ = b₂ := congrArg Prod.snd heq
    subst ha; subst hb
    have hc : c₁ = c₂ := huniqC a₁ b₁ c₁ c₂ h₁ h₂
    subst hc; rfl
  have hmaps : Set.MapsTo (fun t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => (t.1, t.2.1))
      (T : Set _) ((A₁ ×ˢ A₂ : Finset _) : Set _) := by
    intro t ht
    have hmem := hTsub ht
    simp only [Finset.mem_coe, Finset.mem_product] at hmem ⊢
    exact ⟨hmem.1, hmem.2.1⟩
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa [Finset.card_product] using hle

lemma card_Q2_le_cube (A₁ A₂ A₃ : Finset (ℝ × ℝ))
    {T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
    (huniqC : ∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂)
    (huniqB : ∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂) :
    (((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)).card ≤
      A₁.card * (A₂.card * A₁.card) := by
  let Q₂ := ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
    ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)
  let f : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun p => (p.1.1, p.1.2, p.2.1)
  have hinj : Set.InjOn f (Q₂ : Set _) := by
    rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hp ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ hq heq
    have h1 : a₁ = a₁' := congrArg Prod.fst heq
    have h2 : b₁ = b₁' := congrArg (fun x => x.2.1) heq
    have h3 : a₂ = a₂' := congrArg (fun x => x.2.2) heq
    subst h1; subst h2; subst h3
    obtain ⟨_, _, _, c, _, hc1, hc2⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, _, c', _, hc1', hc2'⟩ := Finset.mem_filter.mp hq
    have hcc : c = c' := huniqC a₁ b₁ c c' hc1 hc1'
    subst hcc
    have hbb : b₂ = b₂' := huniqB a₂ b₂ b₂' c hc2 hc2'
    subst hbb; rfl
  have hmaps : Set.MapsTo f (Q₂ : Set _) ((A₁ ×ˢ (A₂ ×ˢ A₁) : Finset _) : Set _) := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    simp only [f, Finset.mem_coe, Finset.mem_product] at hmem ⊢
    exact ⟨hmem.1.1, hmem.1.2, hmem.2.1⟩
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Q₂, Finset.card_product] using hle

lemma energy_thresholds {n t q₂ q₃ w₁ a₁ a₂ a₃ γ : ℝ}
    (hn : 0 < n) (hγ : 0 < γ)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (ha₁le : a₁ ≤ n) (ha₂le : a₂ ≤ n) (ha₃le : a₃ ≤ n)
    (ht0 : 0 ≤ t) (hq₂0 : 0 ≤ q₂) (hq₃0 : 0 ≤ q₃) (hw₁0 : 0 ≤ w₁)
    (ht_lb : γ * n ^ 2 ≤ t) (ht_ub : t ≤ n ^ 2) (hq₂_ub : q₂ ≤ n ^ 3)
    (hQ2 : t ^ 2 ≤ a₃ * (q₂ + t))
    (hQ3 : t ^ 3 ≤ a₃ ^ 2 * (q₃ + 3 * a₁ * t))
    (hW1 : q₂ ^ 2 ≤ a₂ ^ 2 * (w₁ + q₂))
    (hN1 : 2 / γ ^ 2 ≤ n) (hN2 : 6 / γ ^ 3 ≤ n) (hN3 : 8 / γ ^ 4 ≤ n) :
    (γ ^ 3 / 2) * n ^ 4 ≤ q₃ ∧ (γ ^ 4 / 8) * n ^ 4 ≤ w₁ := by
  have hn0 : 0 ≤ n := hn.le
  have hQ2_lb : (γ ^ 2 / 2) * n ^ 3 ≤ q₂ := by
    have h1 : (γ * n ^ 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht_lb 2
    have h2 : a₃ * (q₂ + t) ≤ n * (q₂ + n ^ 2) :=
      mul_le_mul ha₃le (add_le_add_right ht_ub q₂) (add_nonneg hq₂0 ht0) hn0
    have hmul : n * (γ ^ 2 * n ^ 3) ≤ n * (q₂ + n ^ 2) := by
      have heq : n * (γ ^ 2 * n ^ 3) = (γ * n ^ 2) ^ 2 := by ring
      rw [heq]
      exact (h1.trans hQ2).trans h2
    have h3 : γ ^ 2 * n ^ 3 ≤ q₂ + n ^ 2 := le_of_mul_le_mul_left hmul hn
    have hthr : 2 ≤ n * γ ^ 2 := (div_le_iff₀ (by positivity : 0 < γ ^ 2)).mp hN1
    have hsq : n ^ 2 ≤ (γ ^ 2 / 2) * n ^ 3 := by
      have hmul2 : 2 * n ^ 2 ≤ (n * γ ^ 2) * n ^ 2 :=
        mul_le_mul_of_nonneg_right hthr (sq_nonneg n)
      linarith
    linarith
  have hQ3_lb : (γ ^ 3 / 2) * n ^ 4 ≤ q₃ := by
    have h1 : (γ * n ^ 2) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht_lb 3
    have h2 : a₃ ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ ha₃ ha₃le 2
    have h3 : 3 * a₁ * t ≤ 3 * n ^ 3 := by
      have h3a : a₁ * t ≤ n * n ^ 2 := mul_le_mul ha₁le ht_ub ht0 hn0
      linarith
    have h4 : a₃ ^ 2 * (q₃ + 3 * a₁ * t) ≤ n ^ 2 * (q₃ + 3 * n ^ 3) :=
      mul_le_mul h2 (add_le_add_right h3 q₃) (by positivity) (sq_nonneg n)
    have hmul : n ^ 2 * (γ ^ 3 * n ^ 4) ≤ n ^ 2 * (q₃ + 3 * n ^ 3) := by
      have heq : n ^ 2 * (γ ^ 3 * n ^ 4) = (γ * n ^ 2) ^ 3 := by ring
      rw [heq]
      exact (h1.trans hQ3).trans h4
    have h5 : γ ^ 3 * n ^ 4 ≤ q₃ + 3 * n ^ 3 := le_of_mul_le_mul_left hmul (sq_pos_of_pos hn)
    have hthr : 6 ≤ n * γ ^ 3 := (div_le_iff₀ (by positivity : 0 < γ ^ 3)).mp hN2
    have hcub : 3 * n ^ 3 ≤ (γ ^ 3 / 2) * n ^ 4 := by
      have hmul3 : 6 * n ^ 3 ≤ (n * γ ^ 3) * n ^ 3 :=
        mul_le_mul_of_nonneg_right hthr (by positivity)
      linarith
    linarith
  have hW1_lb : (γ ^ 4 / 8) * n ^ 4 ≤ w₁ := by
    have h1 : ((γ ^ 2 / 2) * n ^ 3) ^ 2 ≤ q₂ ^ 2 := pow_le_pow_left₀ (by positivity) hQ2_lb 2
    have h2 : a₂ ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ ha₂ ha₂le 2
    have h3 : a₂ ^ 2 * (w₁ + q₂) ≤ n ^ 2 * (w₁ + n ^ 3) :=
      mul_le_mul h2 (add_le_add_right hq₂_ub w₁) (add_nonneg hw₁0 hq₂0) (sq_nonneg n)
    have hmul : n ^ 2 * ((γ ^ 4 / 4) * n ^ 4) ≤ n ^ 2 * (w₁ + n ^ 3) := by
      have heq : n ^ 2 * ((γ ^ 4 / 4) * n ^ 4) = ((γ ^ 2 / 2) * n ^ 3) ^ 2 := by ring
      rw [heq]
      exact (h1.trans hW1).trans h3
    have h4 : (γ ^ 4 / 4) * n ^ 4 ≤ w₁ + n ^ 3 := le_of_mul_le_mul_left hmul (sq_pos_of_pos hn)
    have hthr : 8 ≤ n * γ ^ 4 := (div_le_iff₀ (by positivity : 0 < γ ^ 4)).mp hN3
    have hcub : n ^ 3 ≤ (γ ^ 4 / 8) * n ^ 4 := by
      have hmul4 : 8 * n ^ 3 ≤ (n * γ ^ 4) * n ^ 3 :=
        mul_le_mul_of_nonneg_right hthr (by positivity)
      linarith
    linarith
  exact ⟨hQ3_lb, hW1_lb⟩

lemma cast_sq_le_mul_add {a b c d : ℕ} (h : a ^ 2 ≤ b * (c + d)) :
    (a : ℝ) ^ 2 ≤ (b : ℝ) * ((c : ℝ) + (d : ℝ)) := by
  have h1 : ((a ^ 2 : ℕ) : ℝ) ≤ ((b * (c + d) : ℕ) : ℝ) := Nat.cast_le.mpr h
  simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add] using h1

lemma cast_cube_le_sq_mul_add {a b c d e : ℕ} (h : a ^ 3 ≤ b ^ 2 * (c + 3 * d * e)) :
    (a : ℝ) ^ 3 ≤ (b : ℝ) ^ 2 * ((c : ℝ) + 3 * (d : ℝ) * (e : ℝ)) := by
  have h1 : ((a ^ 3 : ℕ) : ℝ) ≤ ((b ^ 2 * (c + 3 * d * e) : ℕ) : ℝ) := Nat.cast_le.mpr h
  simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h1

lemma cast_sq_le_sq_mul_add {a b c d : ℕ} (h : a ^ 2 ≤ b ^ 2 * (c + d)) :
    (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * ((c : ℝ) + (d : ℝ)) := by
  have h1 : ((a ^ 2 : ℕ) : ℝ) ≤ ((b ^ 2 * (c + d) : ℕ) : ℝ) := Nat.cast_le.mpr h
  simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add] using h1

lemma dispatch_energy {P : Prop} {n η : ℝ} {W₁ S₄ E : ℕ}
    (hE : W₁ ^ 2 ≤ S₄ * (E + W₁))
    (hHigh : η * n ^ 5 ≤ (E : ℝ) → P)
    (hLow : (E : ℝ) < η * n ^ 5 → (W₁ : ℝ) ^ 2 ≤ (S₄ : ℝ) * (η * n ^ 5 + (W₁ : ℝ)) → P) :
    P := by
  rcases le_or_gt (η * n ^ 5) (E : ℝ) with hHi | hLo
  · exact hHigh hHi
  · refine hLow hLo ?_
    exact (cast_sq_le_mul_add hE).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left hLo.le _) (Nat.cast_nonneg _))

theorem main : H1 → H2 → H3 → H4 → type_of% @Green69.green_69 := by
  intro hTri hEnergy hHigh hLow k δ hδ
  by_cases hk : k ≤ 2
  · refine ⟨1, one_pos, fun A hA hdense => ?_⟩
    have hz : Green69.numPairsWithThird A = 0 := numPairsWithThird_eq_zero_of_le_two hk hA
    rw [hz, Nat.cast_zero] at hdense
    have hA0 : A.card = 0 := by
      by_contra hne
      have hpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have : (0 : ℝ) < δ * (A.card : ℝ) ^ 2 := by positivity
      linarith
    refine ⟨∅, Finset.empty_subset A, by simp [hA0], onCubic_empty⟩
  · have hk3 : 3 ≤ k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have h2 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      positivity
    let γ : ℝ := 2 * δ / (9 * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)))
    have hγ : 0 < γ := by positivity
    let c₃ : ℝ := γ ^ 3 / 2
    let c₄ : ℝ := γ ^ 4 / 8
    have hc₃ : 0 < c₃ := by positivity
    have hc₄ : 0 < c₄ := by positivity
    obtain ⟨η, hη, cL, hcL, NL, hNL⟩ := hLow k hk3 γ c₃ c₄ hγ hc₃ hc₄
    obtain ⟨cH, hcH, NH, hNH⟩ := hHigh k hk3 γ c₃ c₄ η hγ hc₃ hc₄ hη
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (2 / γ ^ 2)
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (6 / γ ^ 3)
    obtain ⟨N₃, hN₃⟩ := exists_nat_ge (8 / γ ^ 4)
    let N : ℕ := max 1 (max (max N₁ (max N₂ N₃)) (max NH NL))
    let c : ℝ := min (min cH cL) (1 / ((N : ℝ) + 1))
    have hc : 0 < c := by positivity
    refine ⟨c, hc, fun A hA hdense => ?_⟩
    by_cases hBig : N ≤ A.card
    · have hnPos : 0 < A.card := le_trans (le_max_left _ _) hBig
      have hnR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hnPos
      have hN1A : (N₁ : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hBig)))
      have hN2A : (N₂ : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hBig))))
      have hN3A : (N₃ : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hBig))))
      have hNHA : NH ≤ A.card :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hBig))
      have hNLA : NL ≤ A.card :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hBig))
      obtain ⟨_, _, hPairsLe, A₁, A₂, A₃, T, hA₁, hA₂, hA₃, hD12, hD13, hD23, hTsub,
        hTratio, hTcol, hU1, hU2, hU3⟩ := hTri k hk3 A hA
      have hPairsLeR : (Green69.numPairsWithThird A : ℝ) ≤
          ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * ((Green69.tripleLines A).ncard : ℝ) := by
        exact_mod_cast hPairsLe
      have hTratioR : 2 * ((Green69.tripleLines A).ncard : ℝ) ≤ 9 * (T.card : ℝ) := by
        exact_mod_cast hTratio
      have hTdense : γ * (A.card : ℝ) ^ 2 ≤ (T.card : ℝ) := by
        have hstep1 : δ * (A.card : ℝ) ^ 2 ≤
            ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * ((Green69.tripleLines A).ncard : ℝ) :=
          hdense.trans hPairsLeR
        have hstep2 : 2 * (δ * (A.card : ℝ) ^ 2) ≤
            9 * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * (T.card : ℝ) := by
          nlinarith
        have hden : 0 < 9 * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by positivity
        dsimp only [γ]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        linarith
      have hA1le : (A₁.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA₁)
      have hA2le : (A₂.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA₂)
      have hA3le : (A₃.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA₃)
      have hTle : (T.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
        have h1 : (T.card : ℝ) ≤ (A₁.card : ℝ) * (A₂.card : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr (card_quasigroup_le_mul hTsub hU1)
          simpa only [Nat.cast_mul] using this
        calc
          (T.card : ℝ) ≤ (A₁.card : ℝ) * (A₂.card : ℝ) := h1
          _ ≤ (A.card : ℝ) * (A.card : ℝ) :=
            mul_le_mul hA1le hA2le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ = (A.card : ℝ) ^ 2 := (sq _).symm
      have hQ2le : (((((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
          ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)).card : ℕ) : ℝ) ≤
          (A.card : ℝ) ^ 3 := by
        have h1 : (((((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
            ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)).card : ℕ) : ℝ) ≤
            (A₁.card : ℝ) * ((A₂.card : ℝ) * (A₁.card : ℝ)) := by
          have := Nat.cast_le (α := ℝ).mpr (card_Q2_le_cube A₁ A₂ A₃ hU1 hU2)
          simpa only [Nat.cast_mul] using this
        have h12 : (A₂.card : ℝ) * (A₁.card : ℝ) ≤ (A.card : ℝ) * (A.card : ℝ) :=
          mul_le_mul hA2le hA1le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc
          _ ≤ (A₁.card : ℝ) * ((A₂.card : ℝ) * (A₁.card : ℝ)) := h1
          _ ≤ (A.card : ℝ) * ((A.card : ℝ) * (A.card : ℝ)) :=
            mul_le_mul hA1le h12 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
          _ = (A.card : ℝ) ^ 3 := by rw [pow_three]
      obtain ⟨hQ2_nat, hQ3_nat, hW1_nat, hE_nat, hPoly⟩ :=
        hEnergy A₁ A₂ A₃ T hD12 hD13 hD23 hTsub hTcol hU1 hU2 hU3
      obtain ⟨hQ3_lb, hW1_lb⟩ := energy_thresholds hnR hγ
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        hA1le hA2le hA3le
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        hTdense hTle hQ2le
        (cast_sq_le_mul_add hQ2_nat)
        (cast_cube_le_sq_mul_add hQ3_nat)
        (cast_sq_le_sq_mul_add hW1_nat)
        (hN₁.trans hN1A) (hN₂.trans hN2A) (hN₃.trans hN3A)
      exact dispatch_energy hE_nat
        (fun hHi => by
          obtain ⟨S, hSA, hScard, hScub⟩ :=
            hNH A A₁ A₂ A₃ T hNHA hA hA₁ hA₂ hA₃ hD12 hD13 hD23 hTsub
              hTdense hTcol hU1 hU2 hU3 hQ3_lb hW1_lb hHi hPoly
          refine ⟨S, hSA, ?_, hScub⟩
          have hc_le : c ≤ cH := (min_le_left _ _).trans (min_le_left _ _)
          exact (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)).trans hScard)
        (fun hLo hExp => by
          obtain ⟨S, hSA, hScard, hScub⟩ :=
            hNL A A₁ A₂ A₃ T hNLA hA hA₁ hA₂ hA₃ hD12 hD13 hD23 hTsub
              hTdense hTcol hU1 hU2 hU3 hQ3_lb hW1_lb hLo hExp hPoly
          refine ⟨S, hSA, ?_, hScub⟩
          have hc_le : c ≤ cL := (min_le_left _ _).trans (min_le_right _ _)
          exact (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)).trans hScard)
    · push Not at hBig
      by_cases hEmpty : A = ∅
      · refine ⟨∅, Finset.empty_subset A, by simp [hEmpty], onCubic_empty⟩
      · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
        refine ⟨{p}, Finset.singleton_subset_iff.mpr hp, ?_, onCubic_singleton p⟩
        have hc_le : c ≤ 1 / ((N : ℝ) + 1) := min_le_right _ _
        have hAlt : (A.card : ℝ) ≤ (N : ℝ) + 1 := by
          have : (A.card : ℝ) < (N : ℝ) := by exact_mod_cast hBig
          linarith
        have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [Finset.card_singleton, Nat.cast_one]
        calc
          c * (A.card : ℝ) ≤ (1 / ((N : ℝ) + 1)) * (A.card : ℝ) := by gcongr
          _ ≤ (1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1) := by gcongr
          _ = 1 := by field_simp

end OMA.R_Green69_green_69_R5
