import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1
import Mathlib

/-!
# Five further speeds beside thirteen consecutive relative speeds

Write the block as M-6 through M+6. If M ≥ 1024, one clearance estimate
for the speed eM controls the whole block on a short interval near h/e.
When M ≤ 1023, split according to whether any of the five further speeds
reaches 1024. In the bounded case, finite sets of rational times suffice.
In the mixed case, a speed at least 1024 admits a uniform estimate on the
length of time it excludes.

Credit: @strickvl.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1

/-- The center and the five further speeds are at most 1023. -/
def H1 : Prop :=
  ∀ m a b c d e : ℕ, 0 < m → m ≤ 1017 →
    0 < a → 0 < b → 0 < c → 0 < d → 0 < e → a ≤ 1023 → b ≤ 1023 → c ≤ 1023 → d ≤ 1023 → e ≤ 1023 →
    ∃ p q : ℕ, 0 < q ∧ ∀ v ∈ List.range' m 13 ++ [a,b,c,d,e],
      q ≤ 19 * ((p*v) % q) ∧ 19 * ((p*v) % q) ≤ 18*q

/-- The center is at least 1024. -/
def H2 : Prop :=
  ∀ M a b c d e : ℕ, 1024 ≤ M → 0 < a → 0 < b → 0 < c → 0 < d → 0 < e →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' (M-6) 13 ++ [a,b,c,d,e],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

/-- The center is at most 1023 and at least one further speed is at least 1024. -/
def H3 : Prop :=
  ∀ M h x y z u : ℕ, 7 ≤ M → M ≤ 1023 → 1024 ≤ h → 0 < x → 0 < y → 0 < z → 0 < u →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' (M-6) 13 ++ [h,x,y,z,u],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

theorem thirteen_with_five : H1 → H2 → H3 → ∀ m a b c d e : ℕ, 0 < m → 0 < a → 0 < b → 0 < c → 0 < d → 0 < e →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 13 ++ [a,b,c,d,e],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  intro small high mixed m a b c d e hm ha hb hc hd he
  by_cases hM : 1024 ≤ m+6
  · simpa using high (m+6) a b c d e hM ha hb hc hd he
  have step (h x y z u : ℕ) (hh : 1024 ≤ h) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) :
      ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 13 ++ [h,x,y,z,u],
        1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
    simpa using mixed (m+6) h x y z u (by omega) (by omega) hh hx hy hz hu
  by_cases ha' : 1024 ≤ a
  · exact step a b c d e ha' hb hc hd he
  by_cases hb' : 1024 ≤ b
  · simpa only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc,or_left_comm,or_comm] using step b a c d e hb' ha hc hd he
  by_cases hc' : 1024 ≤ c
  · simpa only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc,or_left_comm,or_comm] using step c a b d e hc' ha hb hd he
  by_cases hd' : 1024 ≤ d
  · simpa only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc,or_left_comm,or_comm] using step d a b c e hd' ha hb hc he
  by_cases he' : 1024 ≤ e
  · simpa only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc,or_left_comm,or_comm] using step e a b c d he' ha hb hc hd
  obtain ⟨p,q,hq,h⟩ := small m a b c d e hm (by omega) ha hb hc hd he (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨(p:ℝ)/q, by positivity, fun v hv => ?_⟩
  exact (OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1.rational_time_iff p q v 19 hq (by decide)).mpr (h v hv)

theorem main : H1 → H2 → H3 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1.H4 := by
  intro h₁ h₂ h₃ m a b c d hm ha hb hc hd
  obtain ⟨t,ht,h⟩ := thirteen_with_five h₁ h₂ h₃ m a b c d (m+13) hm ha hb hc hd (by omega)
  refine ⟨t,ht,fun v hv => h v ?_⟩
  simp only [List.mem_append,List.mem_range'_1,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
  omega

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1
