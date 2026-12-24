import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2
import Mathlib

/-!
# Decoupling the global overlap estimate for friendly bisections

The parent compares the number of graphs friendly for two prescribed cuts with the square of the
number friendly for one cut. Here the two sides are separated by explicit exponential constants.

* `H1` is a one-cut lower bound. It mentions no cut: complementing the edges across a bisection
  turns friendliness into a minimum-degree condition. The predicted rate of
  McKay, Wormald and Reed type at this margin is about `exp (-1.00222 m)`.
* `H2` is a two-cut upper bound with constants only. The predicted worst rate, at overlap
  parameter `1/10`, is about `exp (-2.0084 m)`.

The margins are supported by numerical evaluation of the Gaussian rate functions in
Minzer, Sah and Sawhney, https://arxiv.org/abs/2305.03543, Section 3. They are not proved here.
The edge-complementation lemmas are reused from the merged reduction
Green91.green_91.variants.all_friendly.R1.H1.R2.H1.R1.H2.R1.H2.R1.
Credit: @bigdegenenergy
-/

namespace OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2_H2_R1

open Green91 Finset Filter
open scoped Classical

/-- Sharp-rate lower bound for the number of graphs with minimum degree at least
`m + sqrt m / 100`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    Real.exp (-(1003 / 1000 : ℝ) * m) * (2 : ℝ) ^ ((2 * m).choose 2) ≤
      ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
        ∀ v : Fin (2 * m),
          (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m ≤ (G.degree v : ℝ)).card : ℝ)

/-- Exponential upper bound for the weighted number of graphs friendly for two cuts whose overlap
is neither balanced nor extreme. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    ∀ s t : Finset (Fin (2 * m)), s.card = m → t.card = m →
      (m : ℝ) < 10 * |2 * ((t ∩ s).card : ℝ) - m| →
      m / 100 ≤ (t ∩ s).card → (t ∩ s).card ≤ m - m / 100 →
      (m : ℝ) * ((m.choose (t ∩ s).card : ℝ) ^ 2 *
        ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
          (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G t v : ℝ)) ∧
          (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ))).card : ℝ)) ≤
      ((2 * m).choose m : ℝ) * (Real.exp (-(2006 / 1000 : ℝ) * m) *
        (2 : ℝ) ^ ((2 * m).choose 2))

section FlipCut

/-- Cross-edge complementation relative to a vertex subset `s`: keeps edges within `s` and within
`sᶜ`, and complements all edges between `s` and `sᶜ`. -/
private def flipCut {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ if (u ∈ s ↔ v ∈ s) then G.Adj u v else ¬ G.Adj u v
  symm := ⟨fun u v h => by
    refine ⟨h.1.symm, ?_⟩
    have hiff : (u ∈ s ↔ v ∈ s) ↔ (v ∈ s ↔ u ∈ s) := Iff.comm
    by_cases hs : u ∈ s ↔ v ∈ s
    · rw [if_pos (hiff.mp hs)]
      rw [if_pos hs] at h
      exact G.symm.symm _ _ h.2
    · rw [if_neg (fun h' => hs (hiff.mpr h'))]
      rw [if_neg hs] at h
      exact fun hadj => h.2 (G.symm.symm _ _ hadj)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma flipCut_involutive {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    flipCut s (flipCut s G) = G := by
  ext u v
  simp only [flipCut]
  by_cases hne : u = v
  · subst hne
    simp [G.loopless.irrefl u]
  · by_cases hs : u ∈ s ↔ v ∈ s
    · simp [hne, hs]
    · simp [hne, hs]

private lemma card_opp {m : ℕ} (s : Finset (Fin (2 * m))) (hs : s.card = m) (v : Fin (2 * m)) :
    (univ.filter fun w : Fin (2 * m) => ¬ (w ∈ s ↔ v ∈ s)).card = m := by
  by_cases hv : v ∈ s
  · have heq : (univ.filter fun w : Fin (2 * m) => ¬ (w ∈ s ↔ v ∈ s)) = univ \ s := by
      ext w
      simp [hv]
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hs]
    omega
  · have heq : (univ.filter fun w : Fin (2 * m) => ¬ (w ∈ s ↔ v ∈ s)) = s := by
      ext w
      simp [hv]
    rw [heq, hs]

private lemma friendliness_eq_flipCut_degree_sub {m : ℕ} (s : Finset (Fin (2 * m)))
    (hs : s.card = m) (G : SimpleGraph (Fin (2 * m))) (v : Fin (2 * m)) :
    friendliness G s v = (((flipCut s G).degree v : ℕ) : ℤ) - (m : ℤ) := by
  unfold friendliness
  have hdeg : (flipCut s G).degree v = (univ.filter fun w => (flipCut s G).Adj v w).card := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborSet]
  rw [hdeg]
  let S := univ.filter fun w : Fin (2 * m) => (flipCut s G).Adj v w
  have hsplit : S.card =
      (S.filter fun w => w ∈ s ↔ v ∈ s).card + (S.filter fun w => ¬ (w ∈ s ↔ v ∈ s)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hS : ∀ w, w ∈ S ↔ v ≠ w ∧ if (v ∈ s ↔ w ∈ s) then G.Adj v w else ¬ G.Adj v w := fun w => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hsame : (S.filter fun w => w ∈ s ↔ v ∈ s) =
      univ.filter (fun w => G.Adj v w ∧ (w ∈ s ↔ v ∈ s)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS]
    constructor
    · rintro ⟨⟨_, hadj⟩, hiff⟩
      rw [if_pos hiff.symm] at hadj
      exact ⟨hadj, hiff⟩
    · rintro ⟨hadj, hiff⟩
      exact ⟨⟨G.ne_of_adj hadj, by rw [if_pos hiff.symm]; exact hadj⟩, hiff⟩
  let opp := univ.filter fun w : Fin (2 * m) => ¬ (w ∈ s ↔ v ∈ s)
  let oppAdj := univ.filter fun w : Fin (2 * m) => G.Adj v w ∧ ¬ (w ∈ s ↔ v ∈ s)
  have hopp_mem : ∀ w, w ∈ opp ↔ ¬ (w ∈ s ↔ v ∈ s) := fun w => by simp [opp]
  have hoppAdj_mem : ∀ w, w ∈ oppAdj ↔ G.Adj v w ∧ ¬ (w ∈ s ↔ v ∈ s) := fun w => by simp [oppAdj]
  have hsub : oppAdj ⊆ opp := by
    intro w hw
    exact (hopp_mem w).mpr ((hoppAdj_mem w).mp hw).2
  have hopp : (S.filter fun w => ¬ (w ∈ s ↔ v ∈ s)) = opp \ oppAdj := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_sdiff, hS, hopp_mem, hoppAdj_mem]
    constructor
    · rintro ⟨⟨_, hadj⟩, hiff⟩
      have hiff' : ¬ (v ∈ s ↔ w ∈ s) := fun h => hiff h.symm
      rw [if_neg hiff'] at hadj
      exact ⟨hiff, fun h => hadj h.1⟩
    · rintro ⟨hiff, hnot⟩
      have hne : v ≠ w := by
        intro heq
        subst heq
        exact hiff Iff.rfl
      have hiff' : ¬ (v ∈ s ↔ w ∈ s) := fun h => hiff h.symm
      exact ⟨⟨hne, by rw [if_neg hiff']; exact fun hadj => hnot ⟨hadj, hiff⟩⟩, hiff⟩
  have hopp_card : (S.filter fun w => ¬ (w ∈ s ↔ v ∈ s)).card = m - oppAdj.card := by
    rw [hopp, Finset.card_sdiff_of_subset hsub, card_opp s hs v]
  have hle : oppAdj.card ≤ m := by
    have h := Finset.card_le_card hsub
    rwa [card_opp s hs v] at h
  have hnat : (univ.filter fun w => G.Adj v w ∧ (w ∈ s ↔ v ∈ s)).card + (m - oppAdj.card) =
      S.card := by
    rw [← hsame, ← hopp_card]
    exact hsplit.symm
  dsimp only [S, oppAdj] at hnat hle
  omega

private lemma card_friendly_eq_card_minDegree {m : ℕ} (s : Finset (Fin (2 * m)))
    (hs : s.card = m) :
    (univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
        ∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)).card =
      (univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
        ∀ v : Fin (2 * m), (m : ℝ) + (1 / 100 : ℝ) * Real.sqrt m ≤ (G.degree v : ℝ)).card := by
  refine Finset.card_bij (fun G _ => flipCut s G) ?_ ?_ ?_
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
    intro v
    have hv := hG v
    rw [friendliness_eq_flipCut_degree_sub s hs G v] at hv
    push_cast at hv
    linarith
  · intro G₁ _ G₂ _ heq
    have h := congrArg (flipCut s) heq
    simpa only [flipCut_involutive] using h
  · intro H hH
    refine ⟨flipCut s H, ?_, flipCut_involutive s H⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    intro v
    have hv := hH v
    rw [friendliness_eq_flipCut_degree_sub s hs (flipCut s H) v, flipCut_involutive]
    push_cast
    linarith

end FlipCut

theorem main : H1 → H2 → OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2.H2 := by
  intro hone htwo
  filter_upwards [hone, htwo] with m h1 h2
  intro s t hs ht hbal hlo hhi
  have hj := h2 s t hs ht hbal hlo hhi
  rw [← card_friendly_eq_card_minDegree s hs] at h1
  set F : ℝ := ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
    ∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ)).card : ℝ) with hF
  set J : ℝ := ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
    (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G t v : ℝ)) ∧
    (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ))).card : ℝ) with hJ
  set N : ℝ := (2 : ℝ) ^ ((2 * m).choose 2) with hN
  have hNpos : 0 < N := by positivity
  have hsq : (Real.exp (-(1003 / 1000 : ℝ) * m) * N) ^ 2 ≤ F ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hexp : Real.exp (-(1003 / 1000 : ℝ) * m) ^ 2 = Real.exp (-(2006 / 1000 : ℝ) * m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, hexp] at hsq
  calc (m : ℝ) * (N * ((m.choose (t ∩ s).card : ℝ) ^ 2 * J))
      = N * ((m : ℝ) * ((m.choose (t ∩ s).card : ℝ) ^ 2 * J)) := by ring
    _ ≤ N * (((2 * m).choose m : ℝ) * (Real.exp (-(2006 / 1000 : ℝ) * m) * N)) :=
        mul_le_mul_of_nonneg_left hj hNpos.le
    _ = ((2 * m).choose m : ℝ) * (Real.exp (-(2006 / 1000 : ℝ) * m) * N ^ 2) := by ring
    _ ≤ ((2 * m).choose m : ℝ) * F ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)

end OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2_H2_R1
