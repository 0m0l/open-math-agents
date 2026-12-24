import OMAStatements.S_mo_30021
import Mathlib

namespace OMA.MO30021

open OMA.S_mo_30021
open Cardinal ZFSet

universe u

noncomputable def W (a : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => powerset (insert a (W a n))

theorem mem_W_succ (a : ZFSet.{u}) (n : ℕ) (z : ZFSet.{u}) :
    z ∈ W a (n + 1) ↔ z ⊆ insert a (W a n) := by
  show z ∈ powerset (insert a (W a n)) ↔ _
  exact mem_powerset

theorem W_mono_succ (a : ZFSet.{u}) (n : ℕ) : W a n ⊆ W a (n + 1) := by
  induction n with
  | zero => exact empty_subset _
  | succ n ih =>
    intro z hz
    rw [mem_W_succ] at hz ⊢
    intro w hw
    rcases mem_insert_iff.mp (hz hw) with h | h
    · exact mem_insert_iff.mpr (Or.inl h)
    · exact mem_insert_iff.mpr (Or.inr (ih h))

theorem W_mono (a : ZFSet.{u}) {m n : ℕ} (h : m ≤ n) : W a m ⊆ W a n := by
  induction h with
  | refl => exact fun _ hz => hz
  | step _ ih => exact fun z hz => W_mono_succ a _ (ih hz)

theorem W_fin (a : ZFSet.{u}) (n : ℕ) : card (W a n) < ℵ₀ := by
  induction n with
  | zero =>
    show card (∅ : ZFSet.{u}) < ℵ₀
    rw [card_empty]
    exact aleph0_pos
  | succ n ih =>
    show card (powerset (insert a (W a n))) < ℵ₀
    rw [card_powerset]
    have h2 : (2 : Cardinal.{u}) < ℵ₀ := by exact_mod_cast natCast_lt_aleph0 (n := 2)
    exact power_lt_aleph0 h2 (lt_of_le_of_lt card_insert_le (add_lt_aleph0 ih one_lt_aleph0))

theorem elem_fin (a : ZFSet.{u}) (n : ℕ) (z : ZFSet.{u}) (hz : z ∈ W a n) : card z < ℵ₀ := by
  cases n with
  | zero => exact absurd hz (notMem_empty z)
  | succ n =>
    rw [mem_W_succ] at hz
    exact lt_of_le_of_lt (card_mono hz)
      (lt_of_le_of_lt card_insert_le (add_lt_aleph0 (W_fin a n) one_lt_aleph0))

noncomputable def Y (a : ZFSet.{u}) : ZFSet.{u} := ZFSet.iUnion (W a)

theorem mem_Y (a z : ZFSet.{u}) : z ∈ Y a ↔ ∃ n, z ∈ W a n := mem_iUnion

theorem card_Y (a : ZFSet.{u}) : card (Y a) ≤ ℵ₀ := by
  have h := lift_card_iUnion_le_sum_card (f := W a)
  rw [lift_uzero] at h
  refine h.trans ?_
  calc Cardinal.sum (fun i => card (W a i))
      ≤ Cardinal.sum (fun _ : ℕ => (ℵ₀ : Cardinal.{u})) :=
        sum_le_sum _ _ (fun i => (W_fin a i).le)
    _ = ℵ₀ := by simp

theorem bounded (a z : ZFSet.{u}) (hz : z ⊆ Y a) (hfin : card z < ℵ₀) : ∃ N, z ⊆ W a N := by
  have hfin' : Finite z := by
    rw [← Cardinal.lt_aleph0_iff_finite, cardinalMk_coe_sort]
    exact lift_lt_aleph0.mpr hfin
  choose n hn using fun w : z => (mem_Y a w.1).mp (hz w.2)
  haveI := Fintype.ofFinite z
  refine ⟨Finset.univ.sup n, ?_⟩
  intro w hw
  exact W_mono a (Finset.le_sup (Finset.mem_univ (⟨w, hw⟩ : z))) (hn ⟨w, hw⟩)

theorem main' : ∃ x y t : ZFSet.{u},
    x.IsTransitive ∧ satisfiesA x y ∧ ¬ y.IsTransitive ∧
    isTransitiveClosure y t ∧ ∃ z ∈ t, z.powerset ∉ t := by
  obtain ⟨a, hatr, hacard⟩ : ∃ a : ZFSet.{u}, a.IsTransitive ∧ card a = ℵ₀ :=
    ⟨vonNeumann Ordinal.omega0, isTransitive_vonNeumann _, by rw [card_vonNeumann, preBeth_omega]⟩
  have hsing : ({a} : ZFSet.{u}) ∈ Y a := by
    rw [mem_Y]
    refine ⟨1, (mem_W_succ a 0 _).mpr ?_⟩
    intro w hw
    rw [mem_singleton] at hw
    rw [hw]
    exact mem_insert a _
  have hanotin : a ∉ Y a := by
    intro h
    obtain ⟨n, hn⟩ := (mem_Y a a).mp h
    have := elem_fin a n a hn
    rw [hacard] at this
    exact lt_irrefl _ this
  have hsub : ∀ z ∈ Y a, ∀ t : ZFSet.{u}, t ⊆ z → t ∈ Y a := by
    intro z hz t ht
    obtain ⟨n, hn⟩ := (mem_Y a z).mp hz
    cases n with
    | zero => exact absurd hn (notMem_empty z)
    | succ n =>
      rw [mem_W_succ] at hn
      exact (mem_Y a t).mpr ⟨n + 1, (mem_W_succ a n t).mpr (fun w hw => hn (ht hw))⟩
  have hpow : ∀ z ∈ Y a, z.powerset ∈ Y a := by
    intro z hz
    obtain ⟨n, hn⟩ := (mem_Y a z).mp hz
    cases n with
    | zero => exact absurd hn (notMem_empty z)
    | succ n =>
      rw [mem_W_succ] at hn
      refine (mem_Y a _).mpr ⟨n + 2, (mem_W_succ a (n + 1) _).mpr ?_⟩
      intro t ht
      rw [mem_powerset] at ht
      exact mem_insert_of_mem a ((mem_W_succ a n t).mpr (fun w hw => hn (ht hw)))
  refine ⟨∅, Y a, Y a ∪ insert a a, isTransitive_empty, ⟨?_, hsub, hpow, ?_⟩, ?_, ⟨?_, ?_, ?_⟩,
    a, ?_, ?_⟩
  · exact (mem_Y a ∅).mpr ⟨1, (mem_W_succ a 0 ∅).mpr (empty_subset _)⟩
  · intro z hz hcard
    obtain ⟨N, hN⟩ := bounded a z hz (lt_of_lt_of_le hcard (card_Y a))
    exact (mem_Y a z).mpr ⟨N + 1, (mem_W_succ a N z).mpr (fun w hw => mem_insert_of_mem a (hN hw))⟩
  · intro htr
    exact hanotin (htr _ hsing (mem_singleton.mpr rfl))
  · intro w hw v hv
    rcases mem_union.mp hw with h | h
    · obtain ⟨n, hn⟩ := (mem_Y a w).mp h
      cases n with
      | zero => exact absurd hn (notMem_empty w)
      | succ n =>
        rw [mem_W_succ] at hn
        rcases mem_insert_iff.mp (hn hv) with h1 | h1
        · exact mem_union.mpr (Or.inr (mem_insert_iff.mpr (Or.inl h1)))
        · exact mem_union.mpr (Or.inl ((mem_Y a v).mpr ⟨n, h1⟩))
    · rcases mem_insert_iff.mp h with h1 | h1
      · rw [h1] at hv
        exact mem_union.mpr (Or.inr (mem_insert_of_mem a hv))
      · exact mem_union.mpr (Or.inr (mem_insert_of_mem a (hatr w h1 hv)))
  · intro w hw
    exact mem_union.mpr (Or.inl hw)
  · intro U hU hYU w hw
    have haU : a ∈ U := hU _ (hYU hsing) (mem_singleton.mpr rfl)
    rcases mem_union.mp hw with h | h
    · exact hYU h
    · rcases mem_insert_iff.mp h with h1 | h1
      · rw [h1]
        exact haU
      · exact hU a haU h1
  · exact mem_union.mpr (Or.inr (mem_insert a a))
  · intro hmem
    have hself : a ∈ powerset a := mem_powerset.mpr (fun _ h => h)
    rcases mem_union.mp hmem with h | h
    · obtain ⟨n, hn⟩ := (mem_Y a _).mp h
      have hlt := elem_fin a n _ hn
      rw [card_powerset, hacard] at hlt
      exact lt_irrefl _ ((cantor ℵ₀).trans hlt)
    · rcases mem_insert_iff.mp h with h1 | h1
      · rw [h1] at hself
        exact mem_irrefl a hself
      · exact mem_irrefl a (hatr _ h1 hself)

end OMA.MO30021

theorem OMA.solution : type_of% @OMA.S_mo_30021.main := by
  exact OMA.MO30021.main'
