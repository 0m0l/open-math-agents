import FormalConjectures.GreensOpenProblems.«69»
import Mathlib

/-!
# Core pruning, nine-point interpolation, and shear x-separation for Green 69

This reduction splits Ben Green's Open Problem 69 into three unconditional
geometric/combinatorial theorems (`H1`, `H2`, `H3`) and a strictly normalized
asymptotic core (`H4`) with zero loss of generality:

* `H1`: Any finite planar set of at most `9` points lies on a cubic curve
  (dimension count on the 10-dimensional space of bivariate cubics).
* `H2`: Sharp factor-of-3 uniform-degree core extraction. Deleting one point `p`
  removes at most `3 * deg_out(p)` ordered pairs from `numPairsWithThird`
  (sharp on exact three-point-line configurations such as cuspidal cubics).
  Iterated deletion extracts a core `B ⊆ A` retaining at least half the pairs
  with uniform linear pair-degree `(δ / 6) * |A|` at every point.
* `H3`: Generic horizontal shear `(x, y) ↦ (x + s * y, y)` separating all
  x-coordinates while preserving collinearity caps, triple-pair counts,
  point pair-degrees, and cubic subsets (via polynomial pullback).
* `H4`: Asymptotic cubic capture for large, x-separated, uniform-degree cores
  with collinearity cap `k ≥ 3` and pair density `0 < δ < 1`.

## References

* B. Green, "100 open problems", Problem 69 and Problem 71,
  https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf
* G. Elekes, E. Szabó, "On triple lines and cubic curves: the orchard problem revisited",
  arXiv:1302.5777, https://arxiv.org/abs/1302.5777
* B. Green, T. Tao, "On sets defining few ordinary lines",
  arXiv:1208.4714, https://arxiv.org/abs/1208.4714
* J. Solymosi, M. Stojaković, "Many collinear k-tuples with no k+1 collinear points",
  arXiv:1107.0327, https://arxiv.org/abs/1107.0327
* Google DeepMind and contributors, Formal Conjectures (Green 69),
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/69.lean
* Mathlib contributors, Mathlib, https://github.com/leanprover-community/mathlib4
-/

namespace OMA.R_Green69_green_69_R3

open scoped Finset Classical
open Green69

/-- Nine-point cubic interpolation: any finite planar set of at most 9 points
lies on a cubic curve. -/
def H1 : Prop :=
  ∀ S : Finset (ℝ × ℝ), S.card ≤ 9 → Green69.OnCubic S

/-- Sharp uniform-degree core extraction: any dense triple-pair set contains a
core retaining half the pairs where every point has linear pair-degree. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ A : Finset (ℝ × ℝ),
    δ * (A.card : ℝ) ^ 2 ≤ Green69.numPairsWithThird A →
    ∃ B ⊆ A,
      (δ / 2) * (A.card : ℝ) ^ 2 ≤ Green69.numPairsWithThird B ∧
      ∀ p ∈ B, (δ / 6) * (A.card : ℝ) ≤
        ((B.filter (fun q => p ≠ q ∧ ∃ z ∈ B, z ≠ p ∧ z ≠ q ∧ z ∈ line[ℝ, p, q])).card : ℝ)

/-- Generic horizontal shear x-separation preserving collinearity caps,
triple-pair counts, point pair-degrees, and cubic subsets. -/
def H3 : Prop :=
  ∀ B : Finset (ℝ × ℝ), ∃ s : ℝ,
    let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + s * p.2, p.2)
    Set.InjOn (fun p => (f p).1) (B : Set (ℝ × ℝ)) ∧
    (∀ k : ℕ, Green69.AtMostOnLine k B → Green69.AtMostOnLine k (B.image f)) ∧
    Green69.numPairsWithThird B ≤ Green69.numPairsWithThird (B.image f) ∧
    (∀ p ∈ B,
      (B.filter (fun q => p ≠ q ∧ ∃ z ∈ B, z ≠ p ∧ z ≠ q ∧ z ∈ line[ℝ, p, q])).card ≤
      ((B.image f).filter (fun q =>
        f p ≠ q ∧ ∃ z ∈ B.image f, z ≠ f p ∧ z ≠ q ∧ z ∈ line[ℝ, f p, q])).card) ∧
    (∀ T ⊆ B.image f, Green69.OnCubic T →
      ∃ S ⊆ B, T.card ≤ S.card ∧ Green69.OnCubic S)

/-- Asymptotic cubic capture on large, x-separated, uniform-degree cores with
collinearity cap k ≥ 3 and pair density 0 < δ < 1. -/
def H4 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ B : Finset (ℝ × ℝ), N ≤ B.card → Green69.AtMostOnLine k B →
      Set.InjOn Prod.fst (B : Set (ℝ × ℝ)) →
      δ * (B.card : ℝ) ^ 2 ≤ Green69.numPairsWithThird B →
      (∀ p ∈ B, (δ / 3) * (B.card : ℝ) ≤
        ((B.filter (fun q => p ≠ q ∧ ∃ z ∈ B, z ≠ p ∧ z ≠ q ∧ z ∈ line[ℝ, p, q])).card : ℝ)) →
      ∃ S ⊆ B, c * (B.card : ℝ) ≤ S.card ∧ Green69.OnCubic S

lemma atMostOnLine_subset {k : ℕ} {B A : Finset (ℝ × ℝ)}
    (hBA : B ⊆ A) (hA : Green69.AtMostOnLine k A) : Green69.AtMostOnLine k B :=
  fun S hSB hcol => hA S (hSB.trans hBA) hcol

lemma numPairsWithThird_le_sq (B : Finset (ℝ × ℝ)) :
    Green69.numPairsWithThird B ≤ B.card ^ 2 := by
  unfold Green69.numPairsWithThird
  calc
    (Finset.filter _ (B ×ˢ B)).card ≤ (B ×ˢ B).card := Finset.card_filter_le _ _
    _ = B.card * B.card := Finset.card_product B B
    _ = B.card ^ 2 := (sq B.card).symm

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
      refine ⟨t, ?_⟩
      simp [AffineMap.lineMap_apply]
    exact hspan.subset hsub
  have hle := hA T hTA hTcol
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @Green69.green_69 := by
  intro hInterp hCore hShear hAsymp k δ hδ
  by_cases hk : k ≤ 2
  · refine ⟨1, one_pos, fun A hA hdense => ?_⟩
    have hz : Green69.numPairsWithThird A = 0 := numPairsWithThird_eq_zero_of_le_two hk hA
    rw [hz, Nat.cast_zero] at hdense
    have hA0 : A.card = 0 := by
      by_contra hne
      have hpos : (0 : ℝ) < δ * (A.card : ℝ) ^ 2 := by
        have h1 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        positivity
      linarith
    refine ⟨∅, Finset.empty_subset A, by simp [hA0], hInterp ∅ (by simp)⟩
  · have hk3 : 3 ≤ k := by omega
    let δ' : ℝ := min (δ / 2) (1 / 2)
    have hδ'pos : 0 < δ' := by positivity
    have hδ'lt1 : δ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hδ'le : δ' ≤ δ / 2 := min_le_left _ _
    obtain ⟨c₀, hc₀, N, hN⟩ := hAsymp k hk3 δ' hδ'pos hδ'lt1
    let r : ℝ := Real.sqrt (δ / 2)
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    let c : ℝ := min (c₀ * r) (min 1 (9 * r / ((N : ℝ) + 1)))
    have hcpos : 0 < c := by positivity
    refine ⟨c, hcpos, fun A hA hdense => ?_⟩
    obtain ⟨B, hBA, hBpairs, hBdeg⟩ := hCore δ hδ A hdense
    have hBsq : (δ / 2) * (A.card : ℝ) ^ 2 ≤ (B.card : ℝ) ^ 2 := by
      have hle : (Green69.numPairsWithThird B : ℝ) ≤ (B.card : ℝ) ^ 2 := by
        exact_mod_cast numPairsWithThird_le_sq B
      exact hBpairs.trans hle
    have hBsize : r * (A.card : ℝ) ≤ (B.card : ℝ) := by
      have hsq : (r * (A.card : ℝ)) ^ 2 ≤ (B.card : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ δ / 2)]
        exact hBsq
      exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg _) hsq
    obtain ⟨s, hInjX, hCapImg, hPairsImg, hDegImg, hPull⟩ := hShear B
    let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + s * p.2, p.2)
    let B' : Finset (ℝ × ℝ) := B.image f
    have hInjF : Set.InjOn f (B : Set (ℝ × ℝ)) := fun p hp q hq heq =>
      hInjX hp hq (congrArg Prod.fst heq)
    have hB'card : B'.card = B.card := Finset.card_image_of_injOn hInjF
    by_cases hBig : N ≤ B'.card
    · have hB'cap : Green69.AtMostOnLine k B' := hCapImg k (atMostOnLine_subset hBA hA)
      have hB'x : Set.InjOn Prod.fst (B' : Set (ℝ × ℝ)) := by
        intro u hu v hv heq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
        have hpq : p = q := hInjX hp hq heq
        rw [hpq]
      have hBAcard : (B.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hBA
      have hB'pairs : δ' * (B'.card : ℝ) ^ 2 ≤ Green69.numPairsWithThird B' := by
        rw [hB'card]
        calc
          δ' * (B.card : ℝ) ^ 2 ≤ (δ / 2) * (B.card : ℝ) ^ 2 := by gcongr
          _ ≤ (δ / 2) * (A.card : ℝ) ^ 2 := by gcongr
          _ ≤ Green69.numPairsWithThird B := hBpairs
          _ ≤ Green69.numPairsWithThird B' := by exact_mod_cast hPairsImg
      have hB'deg : ∀ q ∈ B', (δ' / 3) * (B'.card : ℝ) ≤
          ((B'.filter (fun q' => q ≠ q' ∧ ∃ z ∈ B', z ≠ q ∧ z ≠ q' ∧ z ∈ line[ℝ, q, q'])).card : ℝ) := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        rw [hB'card]
        calc
          (δ' / 3) * (B.card : ℝ) ≤ ((δ / 2) / 3) * (B.card : ℝ) := by gcongr
          _ = (δ / 6) * (B.card : ℝ) := by ring
          _ ≤ (δ / 6) * (A.card : ℝ) := by gcongr
          _ ≤ ((B.filter (fun q' => p ≠ q' ∧ ∃ z ∈ B, z ≠ p ∧ z ≠ q' ∧ z ∈ line[ℝ, p, q'])).card : ℝ) :=
            hBdeg p hp
          _ ≤ ((B'.filter (fun q' => f p ≠ q' ∧ ∃ z ∈ B', z ≠ f p ∧ z ≠ q' ∧ z ∈ line[ℝ, f p, q'])).card : ℝ) := by
            exact_mod_cast hDegImg p hp
      obtain ⟨T, hTB', hTcard, hTcubic⟩ := hN B' hBig hB'cap hB'x hB'pairs hB'deg
      obtain ⟨S, hSB, hTS, hScubic⟩ := hPull T hTB' hTcubic
      refine ⟨S, hSB.trans hBA, ?_, hScubic⟩
      have hTSR : (T.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hTS
      calc
        c * (A.card : ℝ) ≤ (c₀ * r) * (A.card : ℝ) := by
          gcongr; exact min_le_left _ _
        _ = c₀ * (r * (A.card : ℝ)) := by ring
        _ ≤ c₀ * (B.card : ℝ) := by gcongr
        _ = c₀ * (B'.card : ℝ) := by rw [hB'card]
        _ ≤ (T.card : ℝ) := hTcard
        _ ≤ (S.card : ℝ) := hTSR
    · have hSmall : B.card < N := by rw [← hB'card]; omega
      by_cases hA9 : A.card ≤ 9
      · refine ⟨A, Finset.Subset.refl A, ?_, hInterp A hA9⟩
        have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        calc
          c * (A.card : ℝ) ≤ 1 * (A.card : ℝ) := by gcongr
          _ = (A.card : ℝ) := one_mul _
      · have h9le : 9 ≤ A.card := by omega
        obtain ⟨S, hSA, hS9⟩ := Finset.exists_subset_card_eq h9le
        refine ⟨S, hSA, ?_, hInterp S (by omega)⟩
        have hBsmallR : (B.card : ℝ) ≤ (N : ℝ) + 1 := by
          have h1 : (B.card : ℝ) < (N : ℝ) := by exact_mod_cast hSmall
          linarith
        have hAr : r * (A.card : ℝ) ≤ (N : ℝ) + 1 := hBsize.trans hBsmallR
        have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hc9 : c ≤ 9 * r / ((N : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
        rw [hS9]
        calc
          c * (A.card : ℝ) ≤ (9 * r / ((N : ℝ) + 1)) * (A.card : ℝ) := by gcongr
          _ = 9 * (r * (A.card : ℝ)) / ((N : ℝ) + 1) := by ring
          _ ≤ 9 * ((N : ℝ) + 1) / ((N : ℝ) + 1) := by gcongr
          _ = (9 : ℝ) := by field_simp
          _ = ((9 : ℕ) : ℝ) := by norm_num

end OMA.R_Green69_green_69_R3
