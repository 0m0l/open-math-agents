import OMAStatements.S_mo_512822
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.Finite

open OMA.S_mo_512822 Filter Topology

namespace PrefixContinuity

private theorem comparable {X : ℕ → Bool} {x y : Finset ℕ}
    (hx : IsInitSegOf x X) (hy : IsInitSegOf y X) :
    IsInitSeg x y ∨ IsInitSeg y x := by
  by_cases h : x ⊆ y
  · exact Or.inl ⟨h, fun a ha b hb => hx.2 a ha b (hy.1 b hb)⟩
  right
  refine ⟨?_, fun a ha b hb => hy.2 a ha b (hx.1 b hb)⟩
  intro b hb
  by_contra hbx
  apply h
  intro a ha
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hy.2 b hb a (hx.1 a ha) hab
  · exact hb
  · exact (hbx (hx.2 a ha b (hy.1 b hb) hba)).elim

private theorem stable {X : InfSub} {x : Finset ℕ} (hx : IsInitSegOf x X.1) :
    ∀ᶠ Y : InfSub in 𝓝 X, IsInitSegOf x Y.1 := by
  have he : ∀ᶠ Y : InfSub in 𝓝 X, ∀ a ∈ x, ∀ b ∈ Finset.range (a + 1),
      Y.1 b = X.1 b := by
    refine (eventually_all_finset x).2 fun a _ =>
      (eventually_all_finset (Finset.range (a + 1))).2 fun b _ => ?_
    have hc : Continuous (fun Y : InfSub => Y.1 b) :=
      (continuous_apply b).comp continuous_subtype_val
    exact hc.continuousAt.eventually_mem
      ((isOpen_discrete ({X.1 b} : Set Bool)).mem_nhds (Set.mem_singleton _))
  apply he.mono
  intro Y h
  constructor
  · intro a ha
    exact (h a ha a (Finset.mem_range.mpr (Nat.lt_succ_self a))).trans (hx.1 a ha)
  · intro a ha b hb hba
    exact hx.2 a ha b ((h a ha b (Finset.mem_range.mpr (Nat.lt_succ_of_lt hba))).symm.trans hb) hba

end PrefixContinuity

open PrefixContinuity

theorem OMA.solution : type_of% @OMA.S_mo_512822.main := by
  classical
  intro α hα hinf
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  apply continuous_iff_continuousAt.2
  intro X
  obtain ⟨m, hm, hnm⟩ := (hinf X).exists_gt n
  change inducedIndicator α X.1 m = true at hm
  simp only [inducedIndicator, decide_eq_true_eq] at hm
  obtain ⟨x, hx, hmx⟩ := hm
  apply (continuousAt_const (y := decide (n ∈ α x))).congr
  apply (stable hx).mono
  intro Y hy
  change decide (n ∈ α x) = inducedIndicator α Y.1 n
  rw [Bool.eq_iff_iff]
  simp only [inducedIndicator, decide_eq_true_eq]
  constructor
  · exact fun hn => ⟨x, hy, hn⟩
  · rintro ⟨y, hy', hn⟩
    rcases comparable hy hy' with h | h
    · exact (hα x y h).2 m hmx n hn hnm
    · exact (hα y x h).1 hn
