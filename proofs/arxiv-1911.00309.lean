import OMAStatements.S_arxiv_1911_00309
import Mathlib

namespace OMA.S_arxiv_1911_00309.P
open OMA.S_arxiv_1911_00309 FirstOrder Language

lemma realize_multiple {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] {α : Type*}
    (t : orderedGroupLanguage.Term α) (v : α → Γ) (n : ℕ) :
    (multipleTerm t n).realize v = n • t.realize v := by
  induction n with
  | zero => simp only [multipleTerm, zero_smul]; rfl
  | succ n ih =>
    show t.realize v + (multipleTerm t n).realize v = _
    rw [ih, succ_nsmul']

def Hset {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (p : ℕ) :
    AddSubgroup Γ where
  carrier := {x | ∀ y : Γ, 0 ≤ y → y ≤ |x| → ∃ z : Γ, p • z = y}
  zero_mem' := by
    intro y h0 h1
    simp only [abs_zero] at h1
    have : y = 0 := le_antisymm h1 h0
    exact ⟨0, by simp [this]⟩
  add_mem' := by
    intro a b ha hb y h0 h1
    by_cases hy : y ≤ |a|
    · exact ha y h0 hy
    · have hy' : |a| ≤ y := le_of_lt (lt_of_not_ge hy)
      have h2 : y - |a| ≤ |b| := sub_le_iff_le_add'.mpr (h1.trans (abs_add_le a b))
      obtain ⟨z1, hz1⟩ := ha |a| (abs_nonneg a) le_rfl
      obtain ⟨z2, hz2⟩ := hb (y - |a|) (sub_nonneg.mpr hy') h2
      exact ⟨z1 + z2, by rw [nsmul_add, hz1, hz2]; abel⟩
  neg_mem' := by
    intro a ha y h0 h1
    exact ha y h0 (by rwa [abs_neg] at h1)

end OMA.S_arxiv_1911_00309.P

open OMA.S_arxiv_1911_00309 OMA.S_arxiv_1911_00309.P FirstOrder Language in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_00309.main := by
  intro p hp Γ _ _ _
  have hp1 : 1 ≤ p := hp.one_lt.le
  refine ⟨Hset p, ⟨⟨fun a ha b hb c hc => ?_⟩, fun x hx => ?_⟩, fun K hK x hx => ?_, fun x => ?_⟩
  · intro y h0 h1
    have hmax : |c| ≤ max |a| |b| := abs_le_max_abs_abs hc.1 hc.2
    rcases le_max_iff.mp (h1.trans hmax) with h | h
    · exact ha y h0 h
    · exact hb y h0 h
  · obtain ⟨w, hw⟩ := hx |x| (abs_nonneg x) le_rfl
    have hw0 : 0 ≤ w := by
      by_contra hneg
      have hlt : w < 0 := lt_of_not_ge hneg
      have : p • w < 0 := nsmul_neg hlt (by omega)
      rw [hw] at this
      exact absurd (abs_nonneg x) (not_le.mpr this)
    have hwle : w ≤ p • w := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [succ_nsmul]
      exact le_add_of_nonneg_left (nsmul_nonneg hw0 q)
    have hwH : w ∈ Hset (Γ := Γ) p := by
      intro y h0 h1
      rw [abs_of_nonneg hw0] at h1
      exact hx y h0 (h1.trans (hwle.trans (le_of_eq hw)))
    by_cases hx0 : 0 ≤ x
    · exact ⟨w, hwH, by rw [hw, abs_of_nonneg hx0]⟩
    · refine ⟨-w, (Hset p).neg_mem hwH, ?_⟩
      rw [smul_neg, hw, abs_of_neg (lt_of_not_ge hx0), neg_neg]
  · intro y h0 h1
    have hxK : |x| ∈ K := by
      rcases abs_choice x with h | h
      · rw [h]; exact hx
      · rw [h]; exact K.neg_mem hx
    have hyK : y ∈ K := hK.1.out K.zero_mem hxK ⟨h0, h1⟩
    obtain ⟨z, -, hz⟩ := hK.2 y hyK
    exact ⟨z, hz⟩
  · simp [intervalFormula, Formula.Realize, BoundedFormula.Realize, realize_multiple, Fin.snoc]
    constructor
    · intro h y h0 h1
      exact h y h0 (le_abs.mp h1)
    · intro h a h0 h1
      exact h a h0 (le_abs.mpr h1)
