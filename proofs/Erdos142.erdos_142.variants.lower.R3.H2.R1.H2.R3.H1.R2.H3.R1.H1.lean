import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R2_H3_R1
import Mathlib
open Finset renaming mem_filter → 𝒜,univ → 𝒝,mem_univ → 𝒞,card_le_card_of_injOn → 𝒠,card_eq_sum_card_fiberwise → 𝒡,sum_le_sum → 𝒢,sum_const → 𝒣,card_univ → 𝒤,sum_filter_add_sum_filter_not → 𝒧,card_le_card → 𝒨,card_filter_le → 𝒩,card_empty → 𝒪


-- Step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3.H1.R2.H3.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3.H1.R2.H3.R1
-- Credit: @futurum-dev

/-! Write d a h = xi (h + a) - xi h. An energy quadruple (x1, x2, x3, x4) is determined by
(a, h, h') = (x1 - x4, x4, x2), and then d a h = d a h'. Let D be the set of shifts a having a value
b taken by d a at least t q / 2 times. For a in D there are at most q^2 pairs (h, h'); for a outside
D each h has fewer than t q / 2 partners h'. So t q^3 <= |D| q^2 + t q^3 / 2, hence |D| >= t q / 2. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R2_H3_R1.H1 := by
  intro q _ ξ t hE
  classical
  rcases le_or_gt t 0 with ht | ht
  · refine ⟨∅, ?_, by simp⟩
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have h1 : t * (q : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht hq
    rw [𝒪             , Nat.cast_zero]
    linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcardq : (𝒝        : Finset (ZMod q)).card = q := by rw [𝒤            , ZMod.card]
  obtain ⟨D, hD⟩ : ∃ D : Finset (ZMod q), D = 𝒝.filter        (fun a => ∃ b : ZMod q,
      t * (q : ℝ) / 2 ≤ (((𝒝        : Finset (ZMod q)).filter
        (fun h => ξ (h + a) - ξ h = b)).card : ℝ)) := ⟨_, rfl⟩
  have key : ∀ S : Finset (ZMod q × ZMod q × ZMod q × ZMod q),
      (∀ r ∈ S, r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2) →
      (S.card : ℝ) ≤ D.card * (q : ℝ) ^ 2 + t * (q : ℝ) ^ 3 / 2 := by
    intro S hS
    obtain ⟨T, hTdef⟩ : ∃ T : Finset (ZMod q × ZMod q × ZMod q), T = 𝒝.filter       
        (fun s => ξ (s.2.1 + s.1) - ξ s.2.1 = ξ (s.2.2 + s.1) - ξ s.2.2) := ⟨_, rfl⟩
    have hmemT : ∀ s : ZMod q × ZMod q × ZMod q,
        s ∈ T ↔ ξ (s.2.1 + s.1) - ξ s.2.1 = ξ (s.2.2 + s.1) - ξ s.2.2 := by
      intro s
      rw [hTdef, 𝒜             ]
      simp
    have hinj : S.card ≤ T.card := by
      apply 𝒠                         (fun r => (r.1 - r.2.2.2, r.2.2.2, r.2.1))
      · intro r hr
        have hr' : r ∈ S := hr
        have h := hS r hr'
        show (r.1 - r.2.2.2, r.2.2.2, r.2.1) ∈ T
        rw [hmemT]
        have e1 : r.2.2.2 + (r.1 - r.2.2.2) = r.1 := by ring
        have e2 : r.2.1 + (r.1 - r.2.2.2) = r.2.2.1 := by linear_combination h.1
        show ξ (r.2.2.2 + (r.1 - r.2.2.2)) - ξ r.2.2.2 = ξ (r.2.1 + (r.1 - r.2.2.2)) - ξ r.2.1
        rw [e1, e2]
        linear_combination h.2
      · intro r hr r' hr' h
        have h1 := hS r hr
        have h1' := hS r' hr'
        simp only [Prod.mk.injEq] at h
        obtain ⟨g1, g2, g3⟩ := h
        have e1 : r.1 = r'.1 := by linear_combination g1 + g2
        have e3 : r.2.2.1 = r'.2.2.1 := by linear_combination e1 + g3 - g2 - h1.1 + h1'.1
        exact Prod.ext e1 (Prod.ext g3 (Prod.ext e3 g2))
    have hfibD : ∀ a : ZMod q, ((T.filter (fun s => s.1 = a)).card : ℝ) ≤ (q : ℝ) * q := by
      intro a
      have h : (T.filter (fun s => s.1 = a)).card
          ≤ (𝒝        : Finset (ZMod q × ZMod q)).card := by
        apply 𝒠                         (fun s => s.2)
        · intro s _
          show s.2 ∈ (𝒝        : Finset (ZMod q × ZMod q))
          exact 𝒞            _
        · intro s hs s' hs' h
          have hs1 : s ∈ T.filter (fun s => s.1 = a) := hs
          have hs1' : s' ∈ T.filter (fun s => s.1 = a) := hs'
          exact Prod.ext ((𝒜.mp              hs1).2.trans (𝒜.mp              hs1').2.symm) h
      rw [𝒤            , Fintype.card_prod, ZMod.card] at h
      exact_mod_cast h
    have hfibN : ∀ a : ZMod q, a ∉ D →
        ((T.filter (fun s => s.1 = a)).card : ℝ) ≤ (q : ℝ) * (t * q / 2) := by
      intro a ha
      have hsmall : ∀ b : ZMod q, (((𝒝        : Finset (ZMod q)).filter
          (fun h => ξ (h + a) - ξ h = b)).card : ℝ) ≤ t * q / 2 := by
        intro b
        by_contra hc
        push_neg at hc
        exact ha (by rw [hD]; exact 𝒜.mpr              ⟨𝒞            _, b, hc.le⟩)
      have h1 : (T.filter (fun s => s.1 = a)).card
          = ∑ h ∈ (𝒝        : Finset (ZMod q)),
            ((T.filter (fun s => s.1 = a)).filter (fun s => s.2.1 = h)).card := 𝒡                              (fun _ _ => 𝒞            _)
      have h2 : ∀ h : ZMod q, (((T.filter (fun s => s.1 = a)).filter
          (fun s => s.2.1 = h)).card : ℝ) ≤ t * q / 2 := by
        intro h
        refine le_trans ?_ (hsmall (ξ (h + a) - ξ h))
        have h3 : ((T.filter (fun s => s.1 = a)).filter (fun s => s.2.1 = h)).card
            ≤ ((𝒝        : Finset (ZMod q)).filter
              (fun h' => ξ (h' + a) - ξ h' = ξ (h + a) - ξ h)).card := by
          apply 𝒠                         (fun s => s.2.2)
          · intro s hs
            have hs1 : s ∈ (T.filter (fun s => s.1 = a)).filter (fun s => s.2.1 = h) := hs
            rw [𝒜             , 𝒜             , hmemT] at hs1
            obtain ⟨⟨hsT, hsa⟩, hsh⟩ := hs1
            show s.2.2 ∈ (𝒝        : Finset (ZMod q)).filter
              (fun h' => ξ (h' + a) - ξ h' = ξ (h + a) - ξ h)
            rw [𝒜             ]
            refine ⟨𝒞            _, ?_⟩
            rw [← hsa, ← hsh]
            exact hsT.symm
          · intro s hs s' hs' hh
            have hs1 : s ∈ (T.filter (fun s => s.1 = a)).filter (fun s => s.2.1 = h) := hs
            have hs1' : s' ∈ (T.filter (fun s => s.1 = a)).filter (fun s => s.2.1 = h) := hs'
            rw [𝒜             , 𝒜             ] at hs1 hs1'
            exact Prod.ext (hs1.1.2.trans hs1'.1.2.symm)
              (Prod.ext (hs1.2.trans hs1'.2.symm) hh)
        exact_mod_cast h3
      rw [h1]
      push_cast
      refine (𝒢              (fun h _ => h2 h)).trans (le_of_eq ?_)
      rw [𝒣            , hcardq, nsmul_eq_mul]
    have hTsum : (T.card : ℝ) = ∑ a : ZMod q, ((T.filter (fun s => s.1 = a)).card : ℝ) := by
      have h := 𝒡                              (f := fun s : ZMod q × ZMod q × ZMod q => s.1)
        (s := T) (t := 𝒝       ) (fun _ _ => 𝒞            _)
      rw [h]
      push_cast
      rfl
    have hsplit := 𝒧                                 (𝒝        : Finset (ZMod q))
      (fun a => a ∈ D) (fun a => ((T.filter (fun s => s.1 = a)).card : ℝ))
    have hpart1 : ∑ a ∈ 𝒝.filter        (fun a => a ∈ D),
        ((T.filter (fun s => s.1 = a)).card : ℝ) ≤ D.card * (q : ℝ) ^ 2 := by
      refine (𝒢              (fun a _ => hfibD a)).trans ?_
      rw [𝒣            , nsmul_eq_mul]
      have hc : ((𝒝.filter        (fun a => a ∈ D)).card : ℝ) ≤ D.card := by
        exact_mod_cast 𝒨                (fun a ha => (𝒜.mp              ha).2)
      nlinarith [mul_le_mul_of_nonneg_right hc (mul_pos hq0 hq0).le]
    have hpart2 : ∑ a ∈ 𝒝.filter        (fun a => ¬ a ∈ D),
        ((T.filter (fun s => s.1 = a)).card : ℝ) ≤ t * (q : ℝ) ^ 3 / 2 := by
      refine (𝒢              (fun a ha => hfibN a (𝒜.mp              ha).2)).trans ?_
      rw [𝒣            , nsmul_eq_mul]
      have hc : ((𝒝.filter        (fun a => ¬ a ∈ D)).card : ℝ) ≤ q := by
        exact_mod_cast (𝒩                  _ _).trans hcardq.le
      have hnn : (0 : ℝ) ≤ (q : ℝ) * (t * q / 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hc hnn]
    have hST : (S.card : ℝ) ≤ T.card := by exact_mod_cast hinj
    rw [hTsum, ← hsplit] at hST
    linarith
  have hfin := le_trans hE (key _ (fun r hr => (𝒜.mp              hr).2))
  refine ⟨D, ?_, fun a ha => ?_⟩
  · by_contra hlt
    push_neg at hlt
    have := mul_lt_mul_of_pos_right hlt (mul_pos hq0 hq0)
    nlinarith
  · rw [hD] at ha
    exact (𝒜.mp              ha).2
