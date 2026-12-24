import OMAReductions.R_Erdos312_erdos_312_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace OMA.R_Erdos312_erdos_312_R1_H1_R2

open Multiset


/-- The primes up to t cost at most t by stability. For the others
the weighted prime sum ∑ log p / p up to exp t is O(t) by Chebyshev. -/
def H1 : Prop := ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 1 ≤ t → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p ∧ (p : ℝ) < Real.exp t ∧ A.count p < p ∧
      ((p : ℝ) ≤ t ∨ (A.count p : ℝ) ≤ Real.log p)) →
    (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ D * t

/-- Finite extremal problem on the remaining primes. Every occupied
denominator occurs more than log p times. -/
def H2 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ B : Multiset ℕ,
    (∀ p ∈ B, Nat.Prime p ∧ t < (p : ℝ) ∧ (p : ℝ) < Real.exp t ∧
      Real.log p < (B.count p : ℝ) ∧ B.count p < p) →
    (∀ S ≤ B, (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 → (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 - (Real.exp t)⁻¹) →
    (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ C * t

lemma greedy (A : Multiset ℕ) (δ : ℝ) (hd : 0 < δ)
    (hf : ∀ p ∈ A, (p : ℝ)⁻¹ ≤ δ) (z : ℝ) (hz : 0 ≤ z) (ha : z ≤ (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum) :
    ∃ S ≤ A, z - δ < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧ (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ z := by
  induction A using Multiset.induction_on generalizing z with
  | empty =>
    simp only [map_zero, sum_zero] at ha
    exact ⟨0, le_rfl, by simpa only [map_zero, sum_zero] using sub_neg.mpr (ha.trans_lt hd), by simpa only [map_zero, sum_zero] using hz⟩
  | @cons p A ih =>
    by_cases h : z < (p : ℝ)⁻¹
    · exact ⟨0, zero_le _, by simpa only [map_zero, sum_zero] using sub_neg.mpr (h.trans_le (hf p (mem_cons_self _ _))), by simpa only [map_zero, sum_zero] using hz⟩
    have he (T : Multiset ℕ) : ((p ::ₘ T).map (fun n : ℕ => (n : ℝ)⁻¹)).sum = (p : ℝ)⁻¹ + (T.map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by simp
    rw [he] at ha
    obtain ⟨S, hs, hl, hu⟩ := ih (fun q hq => hf q (mem_cons_of_mem hq))
      (z - (p : ℝ)⁻¹) (sub_nonneg.mpr (le_of_not_gt h)) (by linarith)
    exact ⟨p ::ₘ S, cons_le_cons _ hs, by rw [he]; linarith, by rw [he]; linarith⟩

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R1.H1 := by
  rintro ⟨D,hD,h1⟩ ⟨C,hC,h2⟩
  let M := D + C + 1
  have hm : 0 < M := by unfold M; linarith
  refine ⟨(2*M)⁻¹, by positivity, ?_⟩
  intro K hk A hp hs ha
  change K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum at ha
  let t := (2*M)⁻¹ * K
  change ∃ S ≤ A, 1 - Real.exp (-t) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧ (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1
  have eq : 2*M*t = K := mul_inv_cancel_left₀ (by positivity) K
  by_cases ht : t ≤ 1/2
  · have hf : ∀ p ∈ A, (p : ℝ)⁻¹ ≤ 1/2 := by
      intro p h
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2)
        (Nat.cast_le.mpr (hp p h).two_le)
    exact greedy A _ (Real.exp_pos _) (fun p h => (hf p h).trans
      (by linarith [Real.add_one_le_exp (-t)])) 1 zero_le_one (hk.trans ha).le
  let u := 2*t
  have hu : 1 ≤ u := by unfold u; linarith
  have he : Real.exp (-u) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by unfold u; linarith)
  suffices ∃ S ≤ A, 1 - Real.exp (-u) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧ (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 by
    obtain ⟨S,hS,hl,hr⟩ := this
    exact ⟨S,hS,(sub_le_sub_left he 1).trans_lt hl,hr⟩
  rw [Real.exp_neg]
  let P := fun p : ℕ => (p : ℝ) < Real.exp u
  let F := A.filter P
  let G := A.filter (fun p => ¬ P p)
  have fg : F + G = A := filter_add_not _ _
  have fa : F ≤ A := filter_le _ _
  have ga : G ≤ A := filter_le _ _
  by_cases hg : 1 ≤ (G.map (fun n : ℕ => (n : ℝ)⁻¹)).sum
  · have hf : ∀ p ∈ G, (p : ℝ)⁻¹ ≤ (Real.exp u)⁻¹ := fun p h =>
      inv_anti₀ (Real.exp_pos _) (le_of_not_gt (mem_filter.mp h).2)
    obtain ⟨S,hS,hl,hr⟩ := greedy G _ (by positivity) hf 1 zero_le_one hg
    exact ⟨S,hS.trans ga,hl,hr⟩
  let Q := fun p : ℕ => (p : ℝ) ≤ u ∨ (F.count p : ℝ) ≤ Real.log p
  let L := F.filter Q
  let B := F.filter (fun p => ¬ Q p)
  have lb : L + B = F := filter_add_not _ _
  have ba : B ≤ A := (filter_le _ _).trans fa
  have fs (p : ℕ) (h : p ∈ F) : F.count p < p :=
    (count_le_of_le p fa).trans_lt (hs p (mem_of_le fa h) p (hp p (mem_of_le fa h)) dvd_rfl)
  have hl : (L.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ D*u := by
    apply h1 u hu
    intro p h
    obtain ⟨hf,hq⟩ := mem_filter.mp h
    rw [show L.count p = F.count p from count_filter_of_pos hq]
    exact ⟨hp p (mem_of_le fa hf),(mem_filter.mp hf).2,fs p hf,hq⟩
  by_contra hn
  have hb : (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ C*u := by
    apply h2 u hu
    · intro p h
      obtain ⟨hf,hq⟩ := mem_filter.mp h
      rw [show B.count p = F.count p from count_filter_of_pos (p := fun p => ¬ Q p) hq]
      exact ⟨hp p (mem_of_le fa hf),lt_of_not_ge (fun e => hq (.inl e)),
        (mem_filter.mp hf).2,lt_of_not_ge (fun e => hq (.inr e)),fs p hf⟩
    · intro S hS hle
      exact le_of_not_gt (fun h => hn ⟨S,hS.trans ba,h,hle⟩)
  have total : (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum = (L.map (fun n : ℕ => (n : ℝ)⁻¹)).sum + (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum + (G.map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
    rw [← fg, ← lb]
    simp
  have ke : K = D*u + C*u + u := by
    rw [← eq]
    unfold M u
    ring
  linarith only [total,ke,ha,hl,hb,hg,hu]

end OMA.R_Erdos312_erdos_312_R1_H1_R2
