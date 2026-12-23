import OMAStatements.S_mo_437773
import Mathlib

namespace OMA.W437773
open Finset

theorem fiber_card (d s i : ℕ) (S : Finset (Fin d)) (hS : S.card = s) :
    ((powersetCard s (univ : Finset (Fin d))).filter (fun T => (S \ T).card = i)).card ≤
      s.choose i * (d - s).choose i := by
  classical
  have hc : (powersetCard i S ×ˢ powersetCard i Sᶜ).card = s.choose i * (d - s).choose i := by
    rw [card_product, card_powersetCard, card_powersetCard, card_compl, Fintype.card_fin, hS]
  rw [← hc]
  refine card_le_card_of_injOn (fun T => (S \ T, T \ S)) ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
    simp only [mem_coe, mem_product, mem_powersetCard]
    refine ⟨⟨sdiff_subset, hT.2⟩, ⟨?_, ?_⟩⟩
    · intro x hx
      simp only [mem_sdiff] at hx
      simpa using hx.2
    · have h1 := card_sdiff_add_card_inter S T
      have h2 := card_sdiff_add_card_inter T S
      rw [inter_comm] at h2
      omega
  · intro T1 _ T2 _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    ext x
    rw [Finset.ext_iff] at h1 h2
    have a1 := h1 x
    have a2 := h2 x
    simp only [mem_sdiff] at a1 a2
    by_cases hx : x ∈ S <;> tauto

theorem ball_card (d s : ℕ) (ε : ℝ) (S : Finset (Fin d)) (hS : S.card = s) :
    ((powersetCard s (univ : Finset (Fin d))).filter
      (fun T => 2 * ((S \ T).card : ℝ) ≤ ε ^ 2 * s)).card ≤
      ∑ i ∈ (Finset.range (s + 1)).filter (fun i : ℕ => 2 * (i : ℝ) ≤ ε ^ 2 * s),
        s.choose i * (d - s).choose i := by
  classical
  calc _ ≤ (((Finset.range (s + 1)).filter (fun i : ℕ => 2 * (i : ℝ) ≤ ε ^ 2 * s)).biUnion
        (fun i => (powersetCard s (univ : Finset (Fin d))).filter
          (fun T => (S \ T).card = i))).card := by
          apply card_le_card
          intro T hT
          simp only [mem_filter] at hT
          simp only [mem_biUnion, mem_filter, mem_range]
          refine ⟨(S \ T).card, ⟨?_, hT.2⟩, hT.1, rfl⟩
          have := card_le_card (sdiff_subset (s := S) (t := T))
          omega
    _ ≤ _ := card_biUnion_le
    _ ≤ _ := sum_le_sum (fun i _ => fiber_card d s i S hS)

theorem sq_sum (d : ℕ) (a : ℝ) (S T : Finset (Fin d)) :
    ∑ j, ((if j ∈ S then a else 0) - (if j ∈ T then a else 0)) ^ 2 =
      a ^ 2 * ((S.card : ℝ) + T.card - 2 * (S ∩ T).card) := by
  classical
  have : ∀ j, ((if j ∈ S then a else 0) - (if j ∈ T then a else 0)) ^ 2 =
      a ^ 2 * ((if j ∈ S then (1 : ℝ) else 0) + (if j ∈ T then (1 : ℝ) else 0) -
        2 * (if j ∈ S ∩ T then (1 : ℝ) else 0)) := by
    intro j
    by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ T <;>
      simp only [h1, h2, mem_inter, and_self, and_true, and_false, if_true, if_false] <;> ring
  rw [Finset.sum_congr rfl (fun j _ => this j), ← mul_sum, sum_sub_distrib, sum_add_distrib,
    ← mul_sum]
  simp only [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]

end OMA.W437773

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_437773.main := by
  intro d k ε hε s hsk hsd
  classical
  have hvol : ∀ S : Finset (Fin d), S.card = s →
      ((powersetCard s (univ : Finset (Fin d))).filter
        (fun T => 2 * ((S \ T).card : ℝ) ≤ ε ^ 2 * s)).card ≤ OMA.S_mo_437773.volume d s ε := by
    intro S hS
    refine (OMA.W437773.ball_card d s ε S hS).trans (le_of_eq ?_)
    unfold OMA.S_mo_437773.volume
    congr 1
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨{0}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [mem_singleton] at hx
      subst hx
      simp
    · simp
    · have := hvol ∅ (by simp)
      simp only [card_singleton, one_mul, Nat.choose_zero_right]
      refine le_trans ?_ this
      simp
  have hspos : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs0
  set U := powersetCard s (univ : Finset (Fin d)) with hU
  set F := U.powerset.filter (fun C : Finset (Finset (Fin d)) =>
    (C : Set (Finset (Fin d))).Pairwise (fun S T => ε ^ 2 * s < 2 * ((S \ T).card : ℝ))) with hF
  obtain ⟨C, hCF, hCmax⟩ := F.exists_max_image card ⟨∅, by simp [hF]⟩
  simp only [hF, mem_filter, mem_powerset] at hCF
  obtain ⟨hCU, hCpw⟩ := hCF
  have symm_card : ∀ S ∈ U, ∀ T ∈ U, (S \ T).card = (T \ S).card := by
    intro S hS T hT
    simp only [hU, mem_powersetCard] at hS hT
    have h1 := card_sdiff_add_card_inter S T
    have h2 := card_sdiff_add_card_inter T S
    rw [inter_comm] at h2
    omega
  have cover : ∀ T ∈ U, ∃ S ∈ C, 2 * ((S \ T).card : ℝ) ≤ ε ^ 2 * s := by
    intro T hT
    by_contra hcon
    push Not at hcon
    have hTC : T ∉ C := by
      intro hTC
      have := hcon T hTC
      simp at this
      nlinarith [sq_nonneg ε]
    have hmem : insert T C ∈ F := by
      simp only [hF, mem_filter, mem_powerset, coe_insert]
      refine ⟨insert_subset hT hCU, ?_⟩
      rw [Set.pairwise_insert]
      refine ⟨hCpw, fun S hS _ => ⟨?_, hcon S hS⟩⟩
      rw [symm_card T hT S (hCU hS)]
      exact hcon S hS
    have := hCmax _ hmem
    rw [card_insert_of_notMem hTC] at this
    omega
  have hcount : d.choose s ≤ C.card * OMA.S_mo_437773.volume d s ε := by
    have hUcard : U.card = d.choose s := by
      rw [hU, card_powersetCard, card_univ, Fintype.card_fin]
    rw [← hUcard]
    calc U.card ≤ (C.biUnion (fun S => U.filter
          (fun T => 2 * ((S \ T).card : ℝ) ≤ ε ^ 2 * s))).card := by
          apply card_le_card
          intro T hT
          obtain ⟨S, hS, hST⟩ := cover T hT
          simp only [mem_biUnion, mem_filter]
          exact ⟨S, hS, hT, hST⟩
      _ ≤ ∑ S ∈ C, (U.filter (fun T => 2 * ((S \ T).card : ℝ) ≤ ε ^ 2 * s)).card :=
          card_biUnion_le
      _ ≤ ∑ S ∈ C, OMA.S_mo_437773.volume d s ε := by
          apply sum_le_sum
          intro S hS
          have := hCU hS
          simp only [hU, mem_powersetCard] at this
          exact hvol S this.2
      _ = _ := by rw [sum_const, smul_eq_mul]
  set a : ℝ := 1 / Real.sqrt s with ha
  have ha0 : a ≠ 0 := by
    rw [ha]; positivity
  have ha2 : a ^ 2 = 1 / s := by
    rw [ha, div_pow, Real.sq_sqrt hspos.le, one_pow]
  let v : Finset (Fin d) → Fin d → ℝ := fun S j => if j ∈ S then a else 0
  have hinj : Set.InjOn v (C : Set (Finset (Fin d))) := by
    intro S1 _ S2 _ h
    ext j
    have := congrFun h j
    by_cases h1 : j ∈ S1 <;> by_cases h2 : j ∈ S2 <;>
      simp only [v, h1, h2, if_true, if_false] at this <;> simp only [h1, h2, iff_self] <;>
      first | exact absurd this ha0 | exact absurd this.symm ha0
  refine ⟨C.image v, ?_, ?_, ?_⟩
  · intro x hx
    simp only [mem_image] at hx
    obtain ⟨S, hS, rfl⟩ := hx
    have hSc := hCU hS
    simp only [hU, mem_powersetCard] at hSc
    constructor
    · have : (univ.filter (fun i => v S i ≠ 0)) = S := by
        ext j
        by_cases h1 : j ∈ S <;> simp [v, h1, ha0]
      rw [this, hSc.2]
      exact hsk
    · have := OMA.W437773.sq_sum d a S ∅
      simp only [notMem_empty, if_false, sub_zero, card_empty, inter_empty, Nat.cast_zero,
        add_zero, mul_zero] at this
      simp only [v]
      rw [this, ha2, hSc.2]
      field_simp
      rfl
  · intro x hx y hy hxy
    simp only [coe_image, Set.mem_image, mem_coe] at hx hy
    obtain ⟨S, hS, rfl⟩ := hx
    obtain ⟨T, hT, rfl⟩ := hy
    have hST : S ≠ T := by
      rintro rfl
      exact hxy rfl
    have hfar := hCpw hS hT hST
    have hSc := hCU hS
    have hTc := hCU hT
    simp only [hU, mem_powersetCard] at hSc hTc
    have := OMA.W437773.sq_sum d a S T
    simp only [v]
    rw [this, ha2, hSc.2, hTc.2]
    have h1 := card_sdiff_add_card_inter S T
    rw [hSc.2] at h1
    have h1' : ((S ∩ T).card : ℝ) = s - (S \ T).card := by
      have : ((S \ T).card : ℝ) + (S ∩ T).card = s := by exact_mod_cast h1
      linarith
    rw [h1']
    rw [show (1 : ℝ) / s * (s + s - 2 * (s - (S \ T).card)) = 2 * (S \ T).card / s by
      field_simp; ring]
    rw [lt_div_iff₀ hspos]
    exact hfar
  · rw [card_image_of_injOn hinj]
    exact hcount
