import OMAStatements.S_opg_hoand_reed_conjecture

/-!
# Reduction `opg-hoand-reed-conjecture.R3`

Reduces the Hoàng-Reed conjecture on directed cycles with pairwise-prefix intersection at most `1`:
1. Discharges `k = 0` trivially (`Fin.elim0`).
2. Proves unconditionally `k = 1`: every nonempty finite loopless digraph with minimum outdegree
   `≥ 1` contains a directed cycle of length `ℓ ≥ 2` (constructed via minimal period of an
   out-neighbor orbit using pigeonhole and `Nat.find`).
3. Proves unconditionally `k + 1 ≤ Fintype.card V` from looplessness and `k ≤ outdegree G v`.
4. Splits the remaining `2 ≤ k`, `k + 1 ≤ Fintype.card V` problem into:
   - `H1`: the `k = 2` case (Hoàng-Reed's 2-cycle theorem), and
   - `H2`: the open `3 ≤ k` core.
-/

namespace OMA.R_opg_hoand_reed_conjecture_R4

open OMA.S_opg_hoand_reed_conjecture

private lemma finRotate_val {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) :
    (finRotate ℓ i).val = if i.val + 1 < ℓ then i.val + 1 else 0 := by
  have : NeZero ℓ := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add]
  have h1 : (1 : Fin ℓ).val = 1 := by
    change 1 % ℓ = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have hi := i.isLt
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have heq : i.val + 1 = ℓ := by omega
    rw [heq, Nat.mod_self]

private lemma exists_directedCycle_of_outdegree_ge_one {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, 1 ≤ outdegree G v) :
    ∃ (ℓ : ℕ) (c : Fin ℓ → V), IsDirectedCycle G c := by
  classical
  have hstep : ∀ v : V, ∃ w : V, G.Adj v w := by
    intro v
    have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := by
      have := hdeg v
      unfold outdegree at this
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  let next : V → V := fun v => Classical.choose (hstep v)
  have hnext : ∀ v : V, G.Adj v (next v) := fun v => Classical.choose_spec (hstep v)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let seq : ℕ → V := fun m => next^[m] v₀
  have hseq_step : ∀ m : ℕ, G.Adj (seq m) (seq (m + 1)) := by
    intro m
    show G.Adj (next^[m] v₀) (next^[m + 1] v₀)
    rw [Function.iterate_succ_apply']
    exact hnext _
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, seq i = seq (i + d) := by
    obtain ⟨a, b, hab, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b - a, by omega, a, ?_⟩
      rwa [Nat.add_sub_cancel' (le_of_lt hlt)]
    · refine ⟨a - b, by omega, b, ?_⟩
      rw [Nat.add_sub_cancel' (le_of_lt hgt)]
      exact heq.symm
  let ℓ : ℕ := Nat.find hex
  have hℓ_spec : 0 < ℓ ∧ ∃ i : ℕ, seq i = seq (i + ℓ) := Nat.find_spec hex
  have hℓ_min : ∀ d < ℓ, ¬ (0 < d ∧ ∃ i : ℕ, seq i = seq (i + d)) :=
    fun d hd => Nat.find_min hex hd
  obtain ⟨i₀, hi₀⟩ := hℓ_spec.2
  have hℓ2 : 2 ≤ ℓ := by
    by_contra hlt
    have hℓ1 : ℓ = 1 := by omega
    rw [hℓ1] at hi₀
    have hadj := hseq_step i₀
    rw [← hi₀] at hadj
    exact hloop (seq i₀) hadj
  let c : Fin ℓ → V := fun r => seq (i₀ + r.val)
  refine ⟨ℓ, c, hℓ2, ?_, ?_⟩
  · intro r₁ r₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · apply hℓ_min (r₂.val - r₁.val) (by omega)
      refine ⟨by omega, i₀ + r₁.val, ?_⟩
      have hidx : i₀ + r₁.val + (r₂.val - r₁.val) = i₀ + r₂.val := by omega
      rw [hidx]
      exact heq
    · apply hℓ_min (r₁.val - r₂.val) (by omega)
      refine ⟨by omega, i₀ + r₂.val, ?_⟩
      have hidx : i₀ + r₂.val + (r₁.val - r₂.val) = i₀ + r₁.val := by omega
      rw [hidx]
      exact heq.symm
  · intro r
    dsimp only [c]
    rw [finRotate_val hℓ2 r]
    split_ifs with hlt
    · have hidx : i₀ + (r.val + 1) = (i₀ + r.val) + 1 := by omega
      rw [hidx]
      exact hseq_step (i₀ + r.val)
    · have hidx : i₀ + r.val + 1 = i₀ + ℓ := by omega
      have hadj := hseq_step (i₀ + r.val)
      rw [hidx, ← hi₀] at hadj
      simpa only [Nat.add_zero] using hadj

private lemma k_add_one_le_card {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ}
    (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, k ≤ outdegree G v) :
    k + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsub : Finset.univ.filter (fun w => G.Adj v₀ w) ⊆ Finset.univ.erase v₀ := by
    intro w hw
    rw [Finset.mem_filter] at hw
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
    rintro rfl
    exact hloop w hw.2
  have hle : outdegree G v₀ ≤ (Finset.univ.erase v₀).card := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hle
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hk := hdeg v₀
  omega

/-- The `k = 2` case of the Hoàng-Reed conjecture on loopless digraphs with `3 ≤ |V|`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V → (∀ v, ¬ G.Adj v v) → (∀ v, 2 ≤ outdegree G v) →
    ∃ (len : Fin 2 → ℕ) (C : (j : Fin 2) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin 2, (Set.range (C j) ∩ ⋃ (i : Fin 2) (_ : i < j), Set.range (C i)).ncard ≤ 1

/-- The `3 ≤ k` core of the Hoàng-Reed conjecture on loopless digraphs with `k + 1 ≤ |V|`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 3 ≤ k → k + 1 ≤ Fintype.card V →
    (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_opg_hoand_reed_conjecture.main := by
  intro h2 h3 V _ _ G _ k hloop hdeg
  match k with
  | 0 =>
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | 1 =>
    obtain ⟨ℓ, c, hc⟩ := exists_directedCycle_of_outdegree_ge_one G hloop hdeg
    refine ⟨fun _ => ℓ, fun _ => c, fun _ => hc, ?_⟩
    intro j
    have hempty : (⋃ (i : Fin 1) (_ : i < j), Set.range c) = ∅ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      intro i hi
      have : i.val < j.val := hi
      omega
    rw [hempty, Set.inter_empty, Set.ncard_empty]
    omega
  | 2 =>
    exact h2 V G (k_add_one_le_card G hloop hdeg) hloop hdeg
  | k' + 3 =>
    exact h3 V G (k' + 3) (by omega) (k_add_one_le_card G hloop hdeg) hloop hdeg

end OMA.R_opg_hoand_reed_conjecture_R4
