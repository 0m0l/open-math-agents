import OMAReductions.R_mo_479618_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_mo_479618_R3.H2 := by
  intro p hp hq W h0 he B hB
  let D : (d : ℕ) → (Fin (d + 2) → ℝ) → (Fin (d + 1) → Bool) → Fin (d + 1) → ℝ :=
    fun _ x e i => if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|
  have hD : ∀ d x e i, D d x e i =
      if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ| :=
    fun _ _ _ _ => rfl
  have he' : ∀ d x, W (d + 1) x = max (univ.sup' univ_nonempty x)
      (∑ e : Fin (d + 1) → Bool, (∏ i, if e i then p else 1 - p) * W d (D d x e)) := he
  suffices hmain : ∀ (K : ℕ) (d : ℕ) (x : Fin (d + 1) → ℝ), (∀ j, 0 ≤ x j) →
      ∀ (s : Finset ℤ) (i : ℤ → Fin (d + 1)) (k : ℤ → ℕ),
        ∑ a ∈ s, k a = K →
        (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
          (i a).val + 2 ≤ (i b).val ∨ (i b).val + 2 ≤ (i a).val) →
        (∀ a ∈ s, k a ≤ (i a).val ∧ (i a).val + k a ≤ d) →
        (∀ a ∈ s, B ≤ 2 ^ (k a) * x (i a)) →
        B * (1 - ∏ a ∈ s, (1 - p ^ (2 * k a))) ≤ W d x by
    intro d x hx s i k hsep hcone hpeak
    exact hmain (∑ a ∈ s, k a) d x hx s i k rfl hsep hcone hpeak
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
    intro d x hx s i k hK hsep hcone hpeak
    by_cases hs : s.Nonempty
    · by_cases hzero : ∃ a ∈ s, k a = 0
      · obtain ⟨a₀, ha₀, hk₀⟩ := hzero
        have hprod : ∏ a ∈ s, (1 - p ^ (2 * k a)) = 0 :=
          prod_eq_zero ha₀ (by simp [hk₀])
        rw [hprod, sub_zero, mul_one]
        have hB_le : B ≤ x (i a₀) := by
          have := hpeak a₀ ha₀
          simpa [hk₀] using this
        exact hB_le.trans (PascalPeaks.stop he' h0 x (i a₀))
      · push Not at hzero
        have hk_pos : ∀ a ∈ s, 1 ≤ k a := fun a ha => Nat.pos_of_ne_zero (hzero a ha)
        obtain ⟨a₁, ha₁⟩ := hs
        rcases d with _ | _ | n
        · have := hcone a₁ ha₁
          have := hk_pos a₁ ha₁
          omega
        · have := hcone a₁ ha₁
          have := hk_pos a₁ ha₁
          omega
        · classical
          let j_sub : { a : ℤ // a ∈ s } → Fin (n + 1) := fun a =>
            ⟨(i a.1).val - 1, by
              have := hcone a.1 a.2
              have := hk_pos a.1 a.2
              omega⟩
          have hj_val : ∀ a : { a : ℤ // a ∈ s }, (j_sub a).val + 1 = (i a.1).val := by
            intro a
            have := hcone a.1 a.2
            have := hk_pos a.1 a.2
            dsimp [j_sub]
            omega
          have hj_cast : ∀ a : { a : ℤ // a ∈ s }, (j_sub a).castSucc.succ = i a.1 := by
            intro a
            apply Fin.ext
            simpa [Fin.val_succ, Fin.val_castSucc] using hj_val a
          have hj_inj : Function.Injective j_sub := by
            intro a b hab
            by_contra hne
            have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
            have hsep' := hsep a.1 a.2 b.1 b.2 hne'
            have hval : (j_sub a).val = (j_sub b).val := congrArg Fin.val hab
            have := hj_val a
            have := hj_val b
            omega
          choose u_sub hu_val hu_bound using
            fun a : { a : ℤ // a ∈ s } => PascalPeaks.double_choice hD hx (j_sub a)
          have hu_inj : Function.Injective u_sub := by
            intro a b hab
            by_contra hne
            have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
            have hsep' := hsep a.1 a.2 b.1 b.2 hne'
            have hval : (u_sub a).val = (u_sub b).val := congrArg Fin.val hab
            have := hu_val a
            have := hu_val b
            have := hj_val a
            have := hj_val b
            omega
          let j : ℤ → Fin (n + 1) := fun a => if h : a ∈ s then j_sub ⟨a, h⟩ else 0
          let u : ℤ → Fin (n + 2) := fun a => if h : a ∈ s then u_sub ⟨a, h⟩ else 0
          let g_e : { a : ℤ // a ∈ s } → Bool → ℝ :=
            fun a b => if b then 1 - p ^ (2 * (k a.1 - 1) + 1) else 1
          have hstep_e : ∀ e : Fin (n + 2) → Bool,
              B * (1 - ∏ a : { a : ℤ // a ∈ s }, g_e a (e (u_sub a))) ≤ W (n + 1) (D (n + 1) x e) := by
            intro e
            let g_f : { a : ℤ // a ∈ s } → Bool → ℝ :=
              fun a b => if e (u_sub a) then (if b then 1 - p ^ (2 * (k a.1 - 1)) else 1) else 1
            have hstep_f : ∀ f : Fin (n + 1) → Bool,
                B * (1 - ∏ a : { a : ℤ // a ∈ s }, g_f a (f (j_sub a))) ≤
                  W n (D n (D (n + 1) x e) f) := by
              intro f
              let s' : Finset ℤ := s.filter (fun a => e (u a) && f (j a))
              let k' : ℤ → ℕ := fun a => k a - 1
              have hK_lt : ∑ a ∈ s', k' a < K := by
                rw [← hK]
                calc
                  ∑ a ∈ s', k' a ≤ ∑ a ∈ s, k' a :=
                    sum_le_sum_of_subset (filter_subset _ s)
                  _ < ∑ a ∈ s, k a := by
                    apply sum_lt_sum (fun a _ => Nat.sub_le (k a) 1)
                    exact ⟨a₁, ha₁, Nat.sub_lt (hk_pos a₁ ha₁) Nat.zero_lt_one⟩
              have hih := ih (∑ a ∈ s', k' a) hK_lt n (D n (D (n + 1) x e) f)
                (fun r => PascalPeaks.child_nonneg hD (PascalPeaks.child_nonneg hD hx e) f r)
                s' j k' rfl
                (by
                  intro a ha b hb hab
                  have ha' := (mem_filter.mp ha).1
                  have hb' := (mem_filter.mp hb).1
                  have hsep_ab := hsep a ha' b hb' hab
                  have hja : (j_sub ⟨a, ha'⟩).val + 1 = (i a).val := hj_val ⟨a, ha'⟩
                  have hjb : (j_sub ⟨b, hb'⟩).val + 1 = (i b).val := hj_val ⟨b, hb'⟩
                  simp only [j, dif_pos ha', dif_pos hb']
                  omega)
                (by
                  intro a ha
                  have ha' := (mem_filter.mp ha).1
                  have hca := hcone a ha'
                  have hka := hk_pos a ha'
                  have hja : (j_sub ⟨a, ha'⟩).val + 1 = (i a).val := hj_val ⟨a, ha'⟩
                  simp only [j, k', dif_pos ha']
                  omega)
                (by
                  intro a ha
                  have ha' := (mem_filter.mp ha).1
                  have hef : e (u a) = true ∧ f (j a) = true := by
                    simpa [Bool.and_eq_true] using (mem_filter.mp ha).2
                  have he' : e (u_sub ⟨a, ha'⟩) = true := by simpa [u, dif_pos ha'] using hef.1
                  have hf' : f (j_sub ⟨a, ha'⟩) = true := by simpa [j, dif_pos ha'] using hef.2
                  have hdoub := hu_bound ⟨a, ha'⟩ e f he' hf'
                  rw [hj_cast ⟨a, ha'⟩] at hdoub
                  have hka : k a = k' a + 1 := (Nat.sub_add_cancel (hk_pos a ha')).symm
                  have hpk := hpeak a ha'
                  simp only [j, dif_pos ha']
                  calc
                    B ≤ (2 : ℝ) ^ (k a) * x (i a) := hpk
                    _ = (2 : ℝ) ^ (k' a) * (2 * x (i a)) := by
                      rw [hka, pow_succ]
                      ring
                    _ ≤ (2 : ℝ) ^ (k' a) * D n (D (n + 1) x e) f (j_sub ⟨a, ha'⟩) :=
                      mul_le_mul_of_nonneg_left hdoub (by positivity))
              have hprod_eq : (∏ a ∈ s', (1 - p ^ (2 * k' a))) =
                  ∏ a : { a : ℤ // a ∈ s }, g_f a (f (j_sub a)) := by
                rw [prod_filter, ← prod_coe_sort s]
                apply prod_congr rfl
                intro a _
                simp only [g_f, u, j, k', dif_pos a.2]
                cases e (u_sub a) <;> cases f (j_sub a) <;> simp
              rwa [hprod_eq] at hih
            have hexp_f :
                (∑ f : Fin (n + 1) → Bool, (∏ r, if f r then p else 1 - p) *
                  (B * (1 - ∏ a : { a : ℤ // a ∈ s }, g_f a (f (j_sub a))))) =
                B * (1 - ∏ a : { a : ℤ // a ∈ s }, g_e a (e (u_sub a))) := by
              have hrew : ∀ f : Fin (n + 1) → Bool,
                  (∏ r, if f r then p else 1 - p) *
                    (B * (1 - ∏ a : { a : ℤ // a ∈ s }, g_f a (f (j_sub a)))) =
                  B * ((∏ r, if f r then p else 1 - p) -
                    (∏ r, if f r then p else 1 - p) *
                      ∏ a : { a : ℤ // a ∈ s }, g_f a (f (j_sub a))) := by
                intro f; ring
              simp_rw [hrew, ← mul_sum, sum_sub_distrib,
                PascalPeaks.prob_total p (Fin (n + 1)),
                PascalEnergy.individual p j_sub hj_inj g_f]
              congr 2
              apply prod_congr rfl
              intro a _
              simp only [g_f, g_e]
              cases e (u_sub a) with
              | false => simp
              | true =>
                simp only [↓reduceIte, Bool.false_eq_true, pow_succ]
                ring
            calc
              B * (1 - ∏ a : { a : ℤ // a ∈ s }, g_e a (e (u_sub a)))
                  = ∑ f : Fin (n + 1) → Bool, (∏ r, if f r then p else 1 - p) *
                      (B * (1 - ∏ a : { a : ℤ // a ∈ s }, g_f a (f (j_sub a)))) := hexp_f.symm
              _ ≤ ∑ f : Fin (n + 1) → Bool, (∏ r, if f r then p else 1 - p) *
                    W n (D n (D (n + 1) x e) f) :=
                  sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hstep_f f)
                    (PascalPeaks.prob_nonneg hp.le hq f))
              _ ≤ W (n + 1) (D (n + 1) x e) := PascalPeaks.wait_one he' n (D (n + 1) x e)
          have hexp_e :
              (∑ e : Fin (n + 2) → Bool, (∏ r, if e r then p else 1 - p) *
                (B * (1 - ∏ a : { a : ℤ // a ∈ s }, g_e a (e (u_sub a))))) =
              B * (1 - ∏ a ∈ s, (1 - p ^ (2 * k a))) := by
            have hrew : ∀ e : Fin (n + 2) → Bool,
                (∏ r, if e r then p else 1 - p) *
                  (B * (1 - ∏ a : { a : ℤ // a ∈ s }, g_e a (e (u_sub a)))) =
                B * ((∏ r, if e r then p else 1 - p) -
                  (∏ r, if e r then p else 1 - p) *
                    ∏ a : { a : ℤ // a ∈ s }, g_e a (e (u_sub a))) := by
              intro e; ring
            simp_rw [hrew, ← mul_sum, sum_sub_distrib,
              PascalPeaks.prob_total p (Fin (n + 2)),
              PascalEnergy.individual p u_sub hu_inj g_e]
            rw [← prod_coe_sort s]
            congr 2
            apply prod_congr rfl
            intro a _
            have hka : 2 * (k a.1 - 1) + 1 + 1 = 2 * k a.1 := by
              have := hk_pos a.1 a.2
              omega
            simp only [g_e, ↓reduceIte, Bool.false_eq_true]
            rw [← hka, pow_succ]
            ring
          calc
            B * (1 - ∏ a ∈ s, (1 - p ^ (2 * k a)))
                = ∑ e : Fin (n + 2) → Bool, (∏ r, if e r then p else 1 - p) *
                    (B * (1 - ∏ a : { a : ℤ // a ∈ s }, g_e a (e (u_sub a)))) := hexp_e.symm
            _ ≤ ∑ e : Fin (n + 2) → Bool, (∏ r, if e r then p else 1 - p) *
                  W (n + 1) (D (n + 1) x e) :=
                sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hstep_e e)
                  (PascalPeaks.prob_nonneg hp.le hq e))
            _ ≤ W (n + 2) x := PascalPeaks.wait_one he' (n + 1) x
    · rw [not_nonempty_iff_eq_empty] at hs
      rw [hs, prod_empty, sub_self, mul_zero]
      exact (hx 0).trans (PascalPeaks.stop he' h0 x 0)
