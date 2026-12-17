import OMAReductions.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1

/-!
A spanning regular bipartite factor of degree at least three gives the cut
bisection required by the parent reduction. Orient its edges from one part to
the other. The signed sum of the factor edges crossing any cut is its degree
times the discrepancy of that cut. Taking the entire vertex set proves that
the two parts are equally large.

For the 5-regular form of Tutte's conjecture, see Prałat and Wormald,
*Almost all 5-regular graphs have a 3-flow*, https://doi.org/10.1002/jgt.22478.
-/

namespace OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1_H2_R2

open OMA.S_opg_3_flow_conjecture
open scoped BigOperators

private theorem bisection_of_regular_bipartite_factor {n m : ℕ}
    (tail head : Fin m → Fin n) (d : ℕ) (hd : 3 ≤ d)
    (F : Finset (Fin m)) (X : Finset (Fin n))
    (hpart : ∀ e ∈ F, tail e ∈ X ↔ head e ∉ X)
    (hdegree : ∀ v, (F.filter (fun e => tail e = v)).card +
        (F.filter (fun e => head e = v)).card = d) :
    2 * X.card = n ∧
      ∀ S : Finset (Fin n), 3 * Int.natAbs (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) ≤
        (Finset.univ.filter (fun e =>
          (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card := by
  classical
  let source (e : Fin m) := if tail e ∈ X then tail e else head e
  let target (e : Fin m) := if tail e ∈ X then head e else tail e
  let point (e : Fin m) (v : Fin n) : ℤ :=
    (if source e = v then 1 else 0) - (if target e = v then 1 else 0)
  let flux (S : Finset (Fin n)) (e : Fin m) : ℤ :=
    (if source e ∈ S then 1 else 0) - (if target e ∈ S then 1 else 0)
  let crosses (S : Finset (Fin n)) (e : Fin m) : Prop :=
    (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S)
  have hsource (e : Fin m) (he : e ∈ F) : source e ∈ X := by
    by_cases h : tail e ∈ X
    · simpa [source, h] using h
    · have h' : head e ∈ X := by
        by_contra hn
        exact h ((hpart e he).mpr hn)
      simpa [source, h] using h'
  have htarget (e : Fin m) (he : e ∈ F) : target e ∉ X := by
    by_cases h : tail e ∈ X
    · simpa [target, h] using (hpart e he).mp h
    · simpa [target, h] using h
  have hpoint (e : Fin m) (he : e ∈ F) (v : Fin n) :
      point e v = (if v ∈ X then (1 : ℤ) else -1) *
        ((if tail e = v then (1 : ℤ) else 0) + (if head e = v then 1 else 0)) := by
    have hsums :
        (if source e = v then (1 : ℤ) else 0) + (if target e = v then 1 else 0) =
        (if tail e = v then (1 : ℤ) else 0) + (if head e = v then 1 else 0) := by
      by_cases h : tail e ∈ X <;> simp [source, target, h, add_comm]
    rw [← hsums]
    by_cases hv : v ∈ X
    · have hne : target e ≠ v := fun h => htarget e he (h.symm ▸ hv)
      simp [point, hv, hne]
    · have hne : source e ≠ v := fun h => hv (h ▸ hsource e he)
      by_cases ht : target e = v <;> simp [point, hv, hne, ht]
  have hpoints (v : Fin n) :
      (∑ e ∈ F, point e v) = (if v ∈ X then (1 : ℤ) else -1) * (d : ℤ) := by
    have hdegrees :
        (∑ e ∈ F, ((if tail e = v then (1 : ℤ) else 0) + (if head e = v then 1 else 0))) =
        (d : ℤ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have h : ((F.filter (fun e => tail e = v)).card : ℤ) +
          ((F.filter (fun e => head e = v)).card : ℤ) = (d : ℤ) := by
        exact_mod_cast hdegree v
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h
    rw [← hdegrees, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he => hpoint e he v
  have hflux (S : Finset (Fin n)) :
      (∑ e ∈ F, flux S e) = (d : ℤ) * (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) := by
    calc
      _ = ∑ e ∈ F, ∑ v ∈ S, point e v := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [flux, point, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      _ = ∑ v ∈ S, ∑ e ∈ F, point e v := Finset.sum_comm
      _ = _ := by
        simp_rw [hpoints]
        rw [← Finset.sum_mul]
        have hsign (v : Fin n) : (if v ∈ X then (1 : ℤ) else -1) =
            (if v ∈ X then (2 : ℤ) else 0) - 1 := by
          by_cases h : v ∈ X <;> norm_num [h]
        simp_rw [hsign]
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] <;> ring
  have hcount (S : Finset (Fin n)) :
      (∑ e ∈ F, |flux S e|) = ((F.filter (crosses S)).card : ℤ) := by
    calc
      _ = ∑ e ∈ F, if crosses S e then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases ho : tail e ∈ X <;> by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;>
          norm_num [flux, crosses, source, target, ho, ht, hh]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have habs (a : ℤ) : |a| = (a.natAbs : ℤ) := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha, Int.ofNat_natAbs_of_nonneg ha]
    · rw [abs_of_nonpos ha, Int.ofNat_natAbs_of_nonpos ha]
  have hcut (S : Finset (Fin n)) :
      3 * Int.natAbs (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) ≤
        (Finset.univ.filter (fun e =>
          (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card := by
    have h := Finset.abs_sum_le_sum_abs (flux S) F
    rw [hflux, hcount, habs, Int.natAbs_mul, Int.natAbs_natCast] at h
    have hF : d * Int.natAbs (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) ≤
        (F.filter (crosses S)).card := by
      exact_mod_cast h
    have hcard : (F.filter (crosses S)).card ≤ (Finset.univ.filter (fun e =>
        (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card :=
      Finset.card_le_card fun e he =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2⟩
    exact (Nat.mul_le_mul_right _ hd).trans (hF.trans hcard)
  refine ⟨?_, fun S => hcut S⟩
  have hzero : 3 * Int.natAbs (2 * (X.card : ℤ) - (n : ℤ)) ≤ 0 := by
    simpa [Finset.card_univ] using hcut Finset.univ
  have heq : Int.natAbs (2 * (X.card : ℤ) - (n : ℤ)) = 0 := by omega
  have hb := Int.natAbs_eq_zero.mp heq
  omega

-- The remaining 5-edge-connected instances have no such bipartite factor.
def H1 : Prop :=
  ∀ (n m : ℕ) (tail head : Fin m → Fin n), EdgeConnected tail head 4 →
    (∀ v, (Finset.univ.filter (fun e => tail e = v)).card +
        (Finset.univ.filter (fun e => head e = v)).card = 5) →
    EdgeConnected tail head 5 →
    (¬ ∃ (d : ℕ) (F : Finset (Fin m)) (X : Finset (Fin n)), 3 ≤ d ∧
      (∀ e ∈ F, tail e ∈ X ↔ head e ∉ X) ∧
      (∀ v, (F.filter (fun e => tail e = v)).card +
        (F.filter (fun e => head e = v)).card = d)) →
    ∃ X : Finset (Fin n), 2 * X.card = n ∧
      ∀ S : Finset (Fin n), 3 * Int.natAbs (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) ≤
        (Finset.univ.filter (fun e =>
          (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card

-- The other remaining instances are 4-edge-connected with a cut of size four.
def H2 : Prop :=
  ∀ (n m : ℕ) (tail head : Fin m → Fin n), EdgeConnected tail head 4 →
    (∀ v, (Finset.univ.filter (fun e => tail e = v)).card +
        (Finset.univ.filter (fun e => head e = v)).card = 5) →
    ¬ EdgeConnected tail head 5 →
    (¬ ∃ (d : ℕ) (F : Finset (Fin m)) (X : Finset (Fin n)), 3 ≤ d ∧
      (∀ e ∈ F, tail e ∈ X ↔ head e ∉ X) ∧
      (∀ v, (F.filter (fun e => tail e = v)).card +
        (F.filter (fun e => head e = v)).card = d)) →
    ∃ X : Finset (Fin n), 2 * X.card = n ∧
      ∀ S : Finset (Fin n), 3 * Int.natAbs (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) ≤
        (Finset.univ.filter (fun e =>
          (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n m tail head h4 h5reg
  by_cases hf : ∃ (d : ℕ) (F : Finset (Fin m)) (X : Finset (Fin n)), 3 ≤ d ∧
      (∀ e ∈ F, tail e ∈ X ↔ head e ∉ X) ∧
      (∀ v, (F.filter (fun e => tail e = v)).card +
        (F.filter (fun e => head e = v)).card = d)
  · obtain ⟨d, F, X, hd, hx, hg⟩ := hf
    exact ⟨X, bisection_of_regular_bipartite_factor tail head d hd F X hx hg⟩
  · by_cases h5 : EdgeConnected tail head 5
    · exact h1 n m tail head h4 h5reg h5 hf
    · exact h2 n m tail head h4 h5reg h5 hf

end OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1_H2_R2
