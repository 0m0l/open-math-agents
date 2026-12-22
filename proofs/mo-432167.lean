import OMAStatements.S_mo_432167
import Mathlib
open Finset
open scoped BigOperators

private theorem counts {R V : Type} [Fintype R] [Fintype V] [DecidableEq V]
    (f g : R → V) (e : ℕ) :
    (∑ v : V, ((univ.filter (fun r => f r = v)).card -
      (univ.filter (fun r => g r = v)).card)) ≤ e ↔
    ∀ a : V → Bool, (univ.filter (fun r => a (f r) = true)).card +
      (univ.filter (fun r => a (g r) = false)).card ≤ Fintype.card R + e := by
  let m (h : R → V) (v : V) := (univ.filter (fun r => h r = v)).card
  let d (v : V) := m f v - m g v
  change (∑ v : V, d v) ≤ e ↔ _
  have game (a : V → Bool) :
      (univ.filter (fun r => a (f r) = true)).card +
      (univ.filter (fun r => a (g r) = false)).card ≤ Fintype.card R + e ↔
      (∑ v ∈ univ.filter (fun v => a v = true), m f v) ≤
        (∑ v ∈ univ.filter (fun v => a v = true), m g v) + e := by
    have fibers (h : R → V) : (∑ v ∈ univ.filter (fun v => a v = true), m h v) =
        (univ.filter (fun r => a (h r) = true)).card := by
      simpa [m] using sum_card_fiberwise_eq_card_filter
        (univ : Finset R) (univ.filter (fun v => a v = true)) h
    rw [fibers f, fibers g]
    have complement : (univ.filter (fun r => a (g r) = true)).card +
        (univ.filter (fun r => a (g r) = false)).card = Fintype.card R := by
      simpa using card_filter_add_card_filter_not (s := (univ : Finset R))
        (fun r => a (g r) = true)
    omega
  constructor
  · intro h a
    apply (game a).mpr
    let t := (univ : Finset V).filter (fun v => a v = true)
    have hm : (∑ v ∈ t, m f v) ≤ ∑ v ∈ t, (m g v + d v) := by
      apply sum_le_sum
      intro v hv
      dsimp [d]
      omega
    rw [sum_add_distrib] at hm
    have hd : (∑ v ∈ t, d v) ≤ ∑ v : V, d v :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
    change (∑ v ∈ t, m f v) ≤ (∑ v ∈ t, m g v) + e
    omega
  · intro h
    let a (v : V) := decide (m g v < m f v)
    let t := (univ : Finset V).filter (fun v => a v = true)
    have hh := (game a).mp (h a)
    change (∑ v ∈ t, m f v) ≤ (∑ v ∈ t, m g v) + e at hh
    have hsum : (∑ v ∈ t, m f v) = ∑ v ∈ t, (m g v + d v) := by
      apply sum_congr rfl
      intro v hv
      have hv' : m g v < m f v := by simpa [t, a] using hv
      dsimp [d]
      omega
    rw [sum_add_distrib] at hsum
    have hd : (∑ v ∈ t, d v) = ∑ v : V, d v := by
      dsimp [t]
      rw [sum_filter]
      apply sum_congr rfl
      intro v hv
      by_cases hv' : m g v < m f v
      · simp [a, hv']
      · simp [a, hv', d, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hv')]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_432167.main := by
  intro N K M R S _ _ _ _ keys docs sign
  dsimp only
  intro p q e
  exact counts (fun r i => sign (p i) (docs i) i r) (fun r i => sign (q i) (docs i) i r) e
