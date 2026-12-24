import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H2_R1
import Mathlib

/-! A lower bound for the reduced coefficient box with explicit constants. -/

namespace ReducedBox
open Filter Finset EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R1.H1.R2.lean#L33-L62 (via LTS Wiki)
lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hinj : Function.Injective f := by
    intro E₁ E₂ h
    cases E₁
    cases E₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let S : Set (ℤ × ℤ) := Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H
  have hS : S.Finite := (Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)
  have himg : (f '' heightLE H) ⊆ S := by
    rintro _ ⟨E, hE, rfl⟩
    have hA3 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE
    have hB2 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE
    have hA : E.A.natAbs ≤ H := by
      have ha1 : E.A.natAbs ≤ E.A.natAbs ^ 3 := by
        rcases Nat.eq_zero_or_pos E.A.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 3 ≠ 0) _
      omega
    have hB : E.B.natAbs ≤ H := by
      have hb1 : E.B.natAbs ≤ E.B.natAbs ^ 2 := by
        rcases Nat.eq_zero_or_pos E.B.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 2 ≠ 0) _
      omega
    dsimp [f]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact (hS.subset himg).of_finite_image hinj.injOn

noncomputable def good (N : ℕ) :=
  (Icc 1 N).filter (fun a => ∀ d : ℕ, 2 ≤ d → ¬ d^4 ∣ a)

theorem good_count (N : ℕ) : N ≤ 2*(good N).card := by
  let E (i : ℕ) := (Icc 1 N).filter (fun a => (i+1)^4 ∣ a)
  have he (i : ℕ) : (E i).card ≤ N/(i+1)^4 := by
    have hc : (Icc 1 (N/(i+1)^4)).card = N/(i+1)^4 := by simp
    rw [← hc]
    apply card_le_card_of_injOn (fun a => a/(i+1)^4)
    · intro a ha
      obtain ⟨hl,hd⟩ := mem_filter.mp ha
      obtain ⟨hpos,hu⟩ := mem_Icc.mp hl
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) (by positivity),Nat.div_le_div_right hu⟩
    · intro a ha b hb h
      exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
        ((congrArg (· * (i+1)^4) h).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
  have sub : Icc 1 N ⊆ good N ∪ (Ico 1 (N+1)).biUnion E := by
    intro a ha
    by_cases h : ∀ d : ℕ, 2 ≤ d → ¬ d^4 ∣ a
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    push Not at h
    obtain ⟨d,hd,hda⟩ := h
    have hh := (Nat.le_self_pow (by decide : 4 ≠ 0) d).trans
      ((Nat.le_of_dvd (mem_Icc.mp ha).1 hda).trans (mem_Icc.mp ha).2)
    refine mem_union_right _ (mem_biUnion.mpr ⟨d-1,mem_Ico.mpr (by omega),?_⟩)
    unfold E
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact mem_filter.mpr ⟨ha,hda⟩
  let f (i : ℕ) := -(N:ℚ)/i
  have ht : 2*(∑ i ∈ Ico 1 (N+1), (E i).card) ≤ N := by
    have hq : (∑ i ∈ Ico 1 (N+1), 2*((E i).card:ℚ)) ≤ N := by
      calc
        _ ≤ ∑ i ∈ Ico 1 (N+1), (f (i+1)-f i) := by
          apply sum_le_sum
          intro i hi
          have hp : (0:ℚ) < i := by exact_mod_cast (mem_Ico.mp hi).1
          have h₁ := (Nat.mul_le_mul_left ((i+1)^4) (he i)).trans (Nat.mul_div_le N _)
          have h₂ : (i+1)^2 * (2*(E i).card) ≤ N := by
            have hh : 2 ≤ (i+1)^2 := by have := (mem_Ico.mp hi).1; nlinarith
            rw [← mul_assoc]
            apply le_trans _ h₁
            exact Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_left ((i+1)^2) hh])
          have h₃ : ((i:ℚ)+1)^2*(2*(E i).card) ≤ N := by exact_mod_cast h₂
          simp only [f,Nat.cast_succ]
          field_simp
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (E i).card) hp.le]
        _ ≤ _ := by
          rw [sum_Ico_sub f (by omega)]
          simp only [f,Nat.cast_one,div_one,neg_div,sub_neg_eq_add]
          exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))
    rw [← mul_sum] at hq
    exact_mod_cast hq
  have hc := (card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hc
  omega


theorem envelope (t : ℕ) : t^5 ≤ 2*(heightLE (27*t^6)).ncard := by
  let f (E : RatEllipticCurve) := (E.A.natAbs,E.B.natAbs)
  let T := good (t^2) ×ˢ Icc 1 (t^3)
  have sub : (T : Set (ℕ × ℕ)) ⊆ f '' (heightLE (27*t^6)) := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨hA,hg⟩ := mem_filter.mp ha
    obtain ⟨ha1,ha2⟩ := mem_Icc.mp hA
    obtain ⟨hb1,hb2⟩ := mem_Icc.mp hb
    change 1 ≤ a at ha1
    change 1 ≤ b at hb1
    have hr (p : ℕ) (hp : p.Prime) : ¬ ((p^4:ℤ) ∣ a ∧ (p^6:ℤ) ∣ b) := by
      intro hd
      exact hg p hp.two_le (by exact_mod_cast hd.1)
    have hpos : 0 < (a:ℤ) := by exact_mod_cast ha1
    let E : RatEllipticCurve := ⟨a,b,hr,by positivity⟩
    refine ⟨E,?_,rfl⟩
    change max (4*(a:ℤ).natAbs^3) (27*(b:ℤ).natAbs^2) ≤ 27*t^6
    simp only [Int.natAbs_natCast,max_le_iff]
    constructor
    · have hhh := Nat.pow_le_pow_left (show a ≤ t^2 from ha2) 3
      rw [← pow_mul] at hhh
      exact Nat.mul_le_mul (by decide) hhh
    · have hhh := Nat.pow_le_pow_left (show b ≤ t^3 from hb2) 2
      rw [← pow_mul] at hhh
      exact Nat.mul_le_mul_left _ hhh
  have hf := heightLE_finite (27*t^6)
  have hh := (Set.ncard_le_ncard sub (hf.image _)).trans (Set.ncard_image_le hf)
  rw [Set.ncard_coe_finset] at hh
  simp only [T,card_product,Nat.card_Icc,Nat.add_sub_cancel] at hh
  calc
    _ = t^2*t^3 := by ring
    _ ≤ 2*(good (t^2)).card*t^3 := Nat.mul_le_mul_right _ (good_count _)
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hh

end ReducedBox

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H2_R1.H1 := ⟨ReducedBox.heightLE_finite,ReducedBox.envelope⟩
