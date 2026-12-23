import OMAReductions.R_arxiv_2101_03537_R1
import Mathlib

/-!
# Ordered two-row patterns with a constant row
Credit: @qixingyiguan

Choose the first or last row of the host according to the position of
the constant row. Partition its majority colour in order into b blocks.
Every other row must miss one prescribed bit throughout the corresponding
block. Pigeonholing that block proves H1 with constant 1/(4b).
Transposition also removes the two-column family from H2.
-/

namespace OMA.R_arxiv_2101_03537_R1_H2_R1
open OMA.S_arxiv_2101_03537
open OMA.R_arxiv_2101_03537_R1 (exists_mono_of_mul_le_one has_linear_mono_of_transpose)

/-- Width is arbitrary. No restrictions are needed on the second pattern row. -/
def H1 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ H : Bigraph 2 b,
    (∃ r c, ∀ j, H r j = c) →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c

/-- The residual ordered forests have no constant row on a side of size two,
and the six previously settled patterns stay excluded. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (H : Bigraph a b), (underlyingGraph H).IsAcyclic →
    2 ≤ a → 2 ≤ b →
    ¬ (∀ i j, H i j = false) →
    ¬ (∀ i j, H i j = true) →
    ¬ (a = 2 ∧ b = 2 ∧
        ((∀ i j, H i j = decide (i.val = j.val)) ∨
         (∀ i j, H i j = decide (i.val ≠ j.val)) ∨
         (∀ i j, H i j = decide (i.val = 0)) ∨
         (∀ i j, H i j = decide (i.val = 1)) ∨
         (∀ i j, H i j = decide (j.val = 0)) ∨
         (∀ i j, H i j = decide (j.val = 1)))) →
    (a = 2 → ¬ ∃ r c, ∀ j, H r j = c) →
    (b = 2 → ¬ ∃ s c, ∀ i, H i s = c) →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c

theorem ordered_blocks : H1 := by
  classical
  intro b hb H hc
  obtain ⟨r, c, hr⟩ := hc
  have hp : 0 < (4 : ℝ) * b := by positivity
  refine ⟨(4 * (b : ℝ))⁻¹, by positivity, ?_⟩
  intro m n N G hm hn avoid avoid'
  by_cases small : N ≤ 4 * b
  · apply exists_mono_of_mul_le_one G _ hm hn
    rw [inv_mul_le_iff₀ hp, mul_one]
    exact_mod_cast small
  let t := (N-1) / (4*b)
  let k := t + 1
  have low : 4*b*t ≤ N-1 := Nat.mul_div_le _ _
  have high : N ≤ 4*b*k := by
    have h : (N-1)/(4*b) < k := Nat.lt_succ_self _
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*b)).mp h
    rw [Nat.mul_comm k] at this
    omega
  have need (z : ℕ) (hz : k ≤ z) : (4 * (b : ℝ))⁻¹ * N ≤ z := by
    rw [inv_mul_le_iff₀ hp]
    exact_mod_cast high.trans (Nat.mul_le_mul_left _ hz)
  let e : Fin m := ⟨if r = 0 then 0 else m-1, by split <;> omega⟩
  obtain ⟨d, hd⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (G e)
    (n := (n-1)/2) (by simp only [Fintype.card_bool, Fintype.card_fin]; omega)
  let A := Finset.univ.filter (fun j => G e j = d)
  change (n-1)/2 < A.card at hd
  have room : b*k ≤ A.card := by
    dsimp [k]
    rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_assoc] at low
    omega
  let pos (j : Fin b) (u : Fin k) : Fin A.card :=
    ⟨j.val*k + u.val, by
      have h := Nat.mul_le_mul_right k (show j.val + 1 ≤ b from j.isLt)
      rw [Nat.succ_mul] at h
      omega⟩
  let col (j : Fin b) (u : Fin k) := A.orderEmbOfFin rfl (pos j u)
  have edge (j : Fin b) (u : Fin k) : G e (col j u) = d :=
    (Finset.mem_filter.mp (A.orderEmbOfFin_mem rfl (pos j u))).2
  have mono (u : Fin b → Fin k) : StrictMono (fun j => col j (u j)) := by
    intro j l h
    apply (A.orderEmbOfFin rfl).strictMono
    change j.val*k + (u j).val < l.val*k + (u l).val
    have h' := Nat.mul_le_mul_right k (show j.val + 1 ≤ l.val from h)
    rw [Nat.succ_mul] at h'
    omega
  let P : Bigraph 2 b := if c = d then H else bicomplement H
  have avoidP : ¬ Contains G P := by unfold P; split <;> assumption
  have pr (j) : P r j = d := by
    unfold P
    split
    · exact (hr j).trans (by assumption)
    · rename_i hne
      change (!(H r j)) = d
      rw [hr]
      exact (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) c d hne
  let s : Fin 2 := if r = 0 then 1 else 0
  have miss (i : Fin m) : ∃ j : Fin b, i ≠ e → ∀ u, G i (col j u) = !(P s j) := by
    by_cases hi : i = e
    · exact ⟨⟨0, by omega⟩, fun h => (h hi).elim⟩
    by_contra bad
    have hit (j : Fin b) : ∃ u : Fin k, G i (col j u) = P s j := by
      by_contra! h
      apply bad
      refine ⟨j, fun _ u => ?_⟩
      specialize h u
      exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ h
    choose u hu using hit
    let f : Fin 2 → Fin m := fun l => if l = r then e else i
    have hf : StrictMono f := by
      intro x y h
      have hx : x = 0 := by omega
      have hy : y = 1 := by omega
      subst x y
      unfold f
      have he : e.val = if r = 0 then 0 else m-1 := rfl
      split_ifs at he ⊢ <;> omega
    apply avoidP
    refine ⟨f, _, hf, mono u, ?_⟩
    intro l j
    by_cases h : l = r
    · subst l
      simpa only [f, if_pos rfl, pr] using edge j (u j)
    · have hl : l = s := by unfold s; split <;> omega
      rw [show f l = i from if_neg h, hl]
      exact hu j
  choose badBlock hbad using miss
  let R := Finset.univ.erase e
  have hR : R.card = m - 1 := by simp [R]
  have bound : (Finset.univ : Finset (Fin b)).card * t < R.card := by
    rw [hR, Finset.card_univ, Fintype.card_fin]
    rw [Nat.mul_assoc] at low
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := badBlock) (s := R) (fun _ _ => Finset.mem_univ _) bound
  have inj : Function.Injective (col j) := by
    intro u v he
    have he' : pos j u = pos j v := (A.orderEmbOfFin rfl).injective he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he'))
  refine ⟨R.filter (fun i => badBlock i = j), Finset.univ.image (col j), !(P s j),
    need _ (show k ≤ _ from hj), need _ ?_, ?_⟩
  · simp only [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin, le_refl]
  · intro i hi l hl
    obtain ⟨hir, hij⟩ := Finset.mem_filter.mp hi
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hl
    subst j
    exact hbad i (Finset.mem_erase.mp hir).1 u

theorem main : H1 → H2 → OMA.R_arxiv_2101_03537_R1.H2 := by
  classical
  intro h1 h2 a b H hf ha hb h0 h1' hex
  by_cases row : a = 2 ∧ ∃ r c, ∀ j, H r j = c
  · obtain ⟨rfl, h⟩ := row
    exact h1 b hb H h
  by_cases col : b = 2 ∧ ∃ s c, ∀ i, H i s = c
  · obtain ⟨rfl, h⟩ := col
    exact has_linear_mono_of_transpose (H := H) (h1 a ha (fun j i => H i j) h)
  exact h2 a b H hf ha hb h0 h1' hex
    (fun e h => row ⟨e, h⟩) (fun e h => col ⟨e, h⟩)

end OMA.R_arxiv_2101_03537_R1_H2_R1
