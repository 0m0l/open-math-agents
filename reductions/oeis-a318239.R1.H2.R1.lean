import OMAReductions.R_oeis_a318239_R1
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace OMA.R_oeis_a318239_R1_H2_R1

open OMA.S_oeis_a318239

/-- At the candidate prime, 42 is the least primitive root and all smaller attainable
values have already occurred. -/
def H1 : Prop := IsLeastPrimitiveRoot 42 2494381 ∧
  ∀ j < 42, (∃ q, IsLeastPrimitiveRoot j q) → ∃ q < 2494381, IsLeastPrimitiveRoot j q

private theorem class_table {r : ℕ} (hr : r < 168) (h : jacobiSym 42 r = -1) :
    r ∈ ([5,23,31,37,43,55,59,65,67,71,73,83,
    85,95,97,101,103,109,113,125,131,137,145,163] : List ℕ) := by
  interval_cases r <;> norm_num at h <;> decide

/-- Before the candidate prime, restrict the minimality check to the 24 residue
classes in which 42 can be a primitive root. -/
def H2 : Prop := ∀ q : ℕ, 2 < q → q < 2494381 → q.Prime →
  q % 168 ∈ ([5,23,31,37,43,55,59,65,67,71,73,83,
    85,95,97,101,103,109,113,125,131,137,145,163] : List ℕ) → ¬ IsLeastPrimitiveRoot 42 q

/-- There are no larger squarefree record indices. -/
def H3 : Prop := ∀ k : ℕ, 42 < k → Squarefree k → ¬ IsRecord k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a318239_R1.H2 := by
  intro ⟨hroot, hsmaller⟩ hminimal hupper
  have hrecord : IsRecord 42 := by
    refine ⟨by decide, 2494381, hroot, ?_, hsmaller⟩
    intro q hq hrootq
    have hp := hrootq.1
    have hgt : 2 < q := by
      have hp2 := hp.two_le
      by_contra! h
      have he : q = 2 := by omega
      subst q
      exact (by decide : (42 : ZMod 2)^(2-1 : ℕ) ≠ 1) hrootq.2.2.1.pow_eq_one
    have hpos : 0 < q-1 := by omega
    have hlo : 0 < (q-1)/2 := Nat.div_pos (by omega) (by decide)
    have hhi : (q-1)/2 < q-1 := Nat.div_lt_self hpos (by decide)
    have htest := ((IsPrimitiveRoot.iff hpos).mp hrootq.2.2.1).2 _ hlo hhi
    letI : Fact q.Prime := ⟨hp⟩
    have hodd := hp.eq_two_or_odd.resolve_left (by omega : q ≠ 2)
    have hodd' := hp.eq_two_or_odd'.resolve_left (by omega : q ≠ 2)
    have heq : q/2 = (q-1)/2 := by omega
    have hnc : ((42:ℤ) : ZMod q) = ((42:ℕ) : ZMod q) := Int.cast_natCast 42
    have ha0 : ((42:ℤ) : ZMod q) ≠ 0 := by
      intro hz
      rw [hnc] at hz
      have h := hrootq.2.2.1.pow_eq_one
      rw [hz, zero_pow (Nat.ne_of_gt hpos)] at h
      exact zero_ne_one h
    have hleg : legendreSym q 42 = -1 := by
      apply (legendreSym.eq_neg_one_iff_not_one q ha0).mpr
      intro h1
      have h := legendreSym.eq_pow q 42
      rw [h1, Int.cast_one, heq, hnc] at h
      exact htest h.symm
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right (42 : ℤ) hodd'] at hleg
    change jacobiSym 42 (q % 168) = -1 at hleg
    have hc := class_table (r := q % 168) (Nat.mod_lt _ (by decide)) hleg
    exact hminimal q hgt hq hp hc hrootq
  have hsf : Squarefree (42 : ℕ) :=
    (Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr (by decide +kernel)
  refine ⟨⟨hrecord, hsf⟩, ?_⟩
  intro k hk
  change IsRecord k ∧ Squarefree k at hk
  by_contra! h
  exact hupper k h hk.2 hk.1

end OMA.R_oeis_a318239_R1_H2_R1
