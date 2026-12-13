import FormalConjectures.GreensOpenProblems.«69»
import Mathlib

/-!
# Melchior's inequality and the Green–Tao ordinary-line dichotomy for Green 69

This reduction splits Ben Green's Open Problem 69 into four hypotheses via
Melchior's inequality (1940) and the ordinary-line dichotomy separating the
Green–Tao linear regime `t₂(A) ≤ K |A|` from the superlinear ordinary-line core:

* `H1` (Full Melchior's inequality, 1940): Every finite non-collinear set
  `A ⊆ ℝ²` satisfies `3 + ∑_{L : |L ∩ A| ≥ 4} (|L ∩ A| - 3) ≤ t₂(A)`.
  In particular, `t₄(A) ≤ t₂(A) - 3`, so every family with `o(n²)` ordinary
  lines automatically has `o(n²)` four-point lines (and `o(n²)` higher-richness
  excess) unconditionally.
* `H2` (Exact line-spectrum & asymptotic-Orchard transfer): Under
  `AtMostOnLine k A` (`k ≥ 3`) and Melchior's inequality, `numPairsWithThird A`
  is the exact complement of `2 * t₂(A)`, rich-line pairs are bounded linearly
  by `k * (k - 1) * (t₂(A) - 3)`, and exact 3-point lines satisfy the Orchard
  saturation lower bound `|A| * (|A| - 1) ≤ 6 * t₃(A) + (k * (k - 1) + 2) * t₂(A)`
  (and `14 * t₄(A) + 6 * t₃(A) + 6 ≤ |A| * (|A| - 1)` when `k = 4`).
* `H3` (Green–Tao linear ordinary-line cubic capture, [GT13, Thm 1.5]):
  Under `AtMostOnLine k A` (`k ≥ 3`) and `t₂(A) ≤ K |A|`, a positive proportion
  of `A` lies on a cubic curve for all sufficiently large `|A|`.
* `H4` (Superlinear ordinary-line core): Cubic capture for `k ≥ 3` and
  `0 < δ < 1` in the superlinear ordinary-line regime `K |A| < t₂(A)`, equipped
  with Melchior's rich-line bound and the exact-triple Orchard saturation bound.

## References

* E. Melchior, "Über Vielseite der projektiven Ebene", Deutsche Mathematik 5
  (1940), 461–475.
* B. Green, T. Tao, "On sets defining few ordinary lines", Discrete Comput.
  Geom. 50 (2013), 409–468, arXiv:1208.4714, https://arxiv.org/abs/1208.4714
* B. Green, "100 open problems", Problems 69 and 71,
  https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf
* G. Elekes, E. Szabó, "On triple lines and cubic curves: the orchard problem
  revisited", arXiv:1302.5777, https://arxiv.org/abs/1302.5777
* J. Solymosi, M. Stojaković, "Many collinear k-tuples with no k+1 collinear
  points", arXiv:1107.0327, https://arxiv.org/abs/1107.0327
* O. E. Raz, M. Sharir, F. de Zeeuw, "Polynomials vanishing on Cartesian
  products: The Elekes–Szabó Theorem revisited", arXiv:1504.05012,
  https://arxiv.org/abs/1504.05012
* Google DeepMind and contributors, Formal Conjectures (Green 69),
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/69.lean
* Mathlib contributors, Mathlib, https://github.com/leanprover-community/mathlib4
-/

namespace OMA.R_Green69_green_69_R4

open scoped Finset Classical Affine
open Green69

/-- Full Melchior's inequality (1940): for every finite non-collinear planar set `A`,
`3 + ∑_{L : |L ∩ A| ≥ 4} (|L ∩ A| - 3) ≤ t₂(A)`. -/
def H1 : Prop :=
  ∀ A : Finset (ℝ × ℝ), ¬ Collinear ℝ (A : Set (ℝ × ℝ)) →
    let Lset := ((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => line[ℝ, pq.1, pq.2])
    3 + ∑ L ∈ Lset.filter (fun L => 4 ≤ (A.filter (fun x => x ∈ L)).card),
          ((A.filter (fun x => x ∈ L)).card - 3) ≤
        (Lset.filter (fun L => (A.filter (fun x => x ∈ L)).card = 2)).card

/-- Exact line-spectrum & asymptotic-Orchard transfer from Melchior's inequality:
exact ordinary-line complement, rich-line pair bound, Orchard saturation for every `k ≥ 3`,
and the sharp `14 * t₄ + 6 * t₃ + 6 ≤ n(n-1)` bound at `k = 4`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ A : Finset (ℝ × ℝ), Green69.AtMostOnLine k A →
    let Lset := ((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => line[ℝ, pq.1, pq.2])
    let t2 := (Lset.filter (fun L => (A.filter (fun x => x ∈ L)).card = 2)).card
    let t3 := (Lset.filter (fun L => (A.filter (fun x => x ∈ L)).card = 3)).card
    let t4 := (Lset.filter (fun L => (A.filter (fun x => x ∈ L)).card = 4)).card
    let ex := ∑ L ∈ Lset.filter (fun L => 4 ≤ (A.filter (fun x => x ∈ L)).card),
      ((A.filter (fun x => x ∈ L)).card - 3)
    3 + ex ≤ t2 →
      Green69.numPairsWithThird A + 2 * t2 = A.card * (A.card - 1) ∧
      (∑ L ∈ Lset.filter (fun L => 4 ≤ (A.filter (fun x => x ∈ L)).card),
        (A.filter (fun x => x ∈ L)).card * ((A.filter (fun x => x ∈ L)).card - 1)) ≤
        k * (k - 1) * (t2 - 3) ∧
      A.card * (A.card - 1) ≤ 6 * t3 + (k * (k - 1) + 2) * t2 ∧
      (k = 4 → 14 * t4 + 6 * t3 + 6 ≤ A.card * (A.card - 1))

/-- Green–Tao linear ordinary-line cubic capture ([GT13, Thm 1.5]): sets with at most `k`
points on any line and at most `K * |A|` ordinary lines place a positive proportion of
their points on a cubic curve. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ K : ℝ, 0 < K → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ A : Finset (ℝ × ℝ), N ≤ A.card → Green69.AtMostOnLine k A →
      let Lset := ((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => line[ℝ, pq.1, pq.2])
      ((Lset.filter (fun L => (A.filter (fun x => x ∈ L)).card = 2)).card : ℝ) ≤ K * (A.card : ℝ) →
      ∃ S ⊆ A, c * (A.card : ℝ) ≤ (S.card : ℝ) ∧ Green69.OnCubic S

/-- Superlinear ordinary-line core: cubic capture for `k ≥ 3` and `0 < δ < 1` when
ordinary lines exceed `K * |A|`, equipped with Melchior's rich-line bound and exact-triple
Orchard saturation. -/
def H4 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ K : ℝ, 0 < K ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ A : Finset (ℝ × ℝ), N ≤ A.card → Green69.AtMostOnLine k A →
        δ * (A.card : ℝ) ^ 2 ≤ Green69.numPairsWithThird A →
        let Lset := ((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => line[ℝ, pq.1, pq.2])
        let t2 := (Lset.filter (fun L => (A.filter (fun x => x ∈ L)).card = 2)).card
        let t3 := (Lset.filter (fun L => (A.filter (fun x => x ∈ L)).card = 3)).card
        let ex := ∑ L ∈ Lset.filter (fun L => 4 ≤ (A.filter (fun x => x ∈ L)).card),
          ((A.filter (fun x => x ∈ L)).card - 3)
        K * (A.card : ℝ) < (t2 : ℝ) →
        3 + ex ≤ t2 →
        A.card * (A.card - 1) ≤ 6 * t3 + (k * (k - 1) + 2) * t2 →
        ∃ S ⊆ A, c * (A.card : ℝ) ≤ (S.card : ℝ) ∧ Green69.OnCubic S

lemma onCubic_empty : Green69.OnCubic (∅ : Finset (ℝ × ℝ)) := by
  refine ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, ?_, by simp⟩
  rw [MvPolynomial.totalDegree_X]
  decide

lemma onCubic_singleton (p : ℝ × ℝ) : Green69.OnCubic ({p} : Finset (ℝ × ℝ)) := by
  refine ⟨MvPolynomial.X 0 - MvPolynomial.C p.1, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (MvPolynomial.eval ![p.1 + 1, 0]) h
    simp at h1
  · calc
      (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C p.1).totalDegree
          ≤ max (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree
              (MvPolynomial.C p.1 : MvPolynomial (Fin 2) ℝ).totalDegree :=
            MvPolynomial.totalDegree_sub _ _
      _ ≤ 3 := by
            rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
            decide
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    simp

lemma not_collinear_of_atMostOnLine {k : ℕ} {A : Finset (ℝ × ℝ)}
    (hA : Green69.AtMostOnLine k A) (hcard : k < A.card) :
    ¬ Collinear ℝ (A : Set (ℝ × ℝ)) := by
  intro hcol
  have hle := hA A (Finset.Subset.refl A) hcol
  omega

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
  intro hMelch hSpec hGT hCore k δ hδ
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
    refine ⟨∅, Finset.empty_subset A, by simp [hA0], onCubic_empty⟩
  · have hk3 : 3 ≤ k := by omega
    let δ' : ℝ := min δ (1 / 2)
    have hδ'pos : 0 < δ' := by positivity
    have hδ'lt1 : δ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hδ'le : δ' ≤ δ := min_le_left _ _
    obtain ⟨K, hKpos, c₄, hc₄pos, N₄, hN₄⟩ := hCore k hk3 δ' hδ'pos hδ'lt1
    obtain ⟨c₃, hc₃pos, N₃, hN₃⟩ := hGT k hk3 K hKpos
    let N : ℕ := max (max N₃ N₄) (k + 1)
    let c : ℝ := min (min c₃ c₄) (1 / ((N : ℝ) + 1))
    have hcpos : 0 < c := by positivity
    refine ⟨c, hcpos, fun A hA hdense => ?_⟩
    by_cases hBig : N ≤ A.card
    · have hN₃A : N₃ ≤ A.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hBig
      have hN₄A : N₄ ≤ A.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hBig
      have hkA : k < A.card := by
        have h1 : k + 1 ≤ A.card := le_trans (le_max_right _ _) hBig
        omega
      let Lset := ((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => line[ℝ, pq.1, pq.2])
      let t2 := (Lset.filter (fun L => (A.filter (fun x => x ∈ L)).card = 2)).card
      by_cases hLin : (t2 : ℝ) ≤ K * (A.card : ℝ)
      · obtain ⟨S, hSA, hScard, hScub⟩ := hN₃ A hN₃A hA hLin
        refine ⟨S, hSA, ?_, hScub⟩
        have hc_le : c ≤ c₃ := (min_le_left _ _).trans (min_le_left _ _)
        calc
          c * (A.card : ℝ) ≤ c₃ * (A.card : ℝ) := by gcongr
          _ ≤ (S.card : ℝ) := hScard
      · have hSuper : K * (A.card : ℝ) < (t2 : ℝ) := lt_of_not_ge hLin
        have hnc : ¬ Collinear ℝ (A : Set (ℝ × ℝ)) := not_collinear_of_atMostOnLine hA hkA
        have hM := hMelch A hnc
        have ⟨_, _, hOrch, _⟩ := hSpec k hk3 A hA hM
        have hdense' : δ' * (A.card : ℝ) ^ 2 ≤ Green69.numPairsWithThird A :=
          le_trans (by gcongr) hdense
        obtain ⟨S, hSA, hScard, hScub⟩ := hN₄ A hN₄A hA hdense' hSuper hM hOrch
        refine ⟨S, hSA, ?_, hScub⟩
        have hc_le : c ≤ c₄ := (min_le_left _ _).trans (min_le_right _ _)
        calc
          c * (A.card : ℝ) ≤ c₄ * (A.card : ℝ) := by gcongr
          _ ≤ (S.card : ℝ) := hScard
    · have hSmall : A.card < N := Nat.lt_of_not_ge hBig
      by_cases hEmpty : A = ∅
      · subst hEmpty
        exact ⟨∅, Finset.Subset.refl ∅, by simp, onCubic_empty⟩
      · obtain ⟨p, hpA⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
        refine ⟨{p}, Finset.singleton_subset_iff.mpr hpA, ?_, onCubic_singleton p⟩
        have hc_le : c ≤ 1 / ((N : ℝ) + 1) := min_le_right _ _
        have hAN : (A.card : ℝ) ≤ (N : ℝ) + 1 := by
          have h1 : (A.card : ℝ) < (N : ℝ) := by exact_mod_cast hSmall
          linarith
        have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        simp only [Finset.card_singleton, Nat.cast_one]
        calc
          c * (A.card : ℝ) ≤ (1 / ((N : ℝ) + 1)) * (A.card : ℝ) := by gcongr
          _ ≤ (1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1) := by gcongr
          _ = 1 := by field_simp

end OMA.R_Green69_green_69_R4
