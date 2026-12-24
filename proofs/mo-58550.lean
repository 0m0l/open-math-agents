import OMAStatements.S_mo_58550
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_58550

theorem OMA.solution : type_of% @OMA.S_mo_58550.main := by
  constructor
  · intro K hK hc x y z t h a b c
    have hx : x = 0 := by
      by_contra hn
      have ht : t^3 = 1 := by
        apply mul_right_cancel₀ hn
        calc
          t^3*x = t*(t*(t*x)) := by ring
          _ = x := by rw [← a, ← b, ← c]
          _ = 1*x := (one_mul x).symm
      have hy : y^3 = x^3 := by rw [a, mul_pow, ht, one_mul]
      have hz : z^3 = x^3 := by rw [b, mul_pow, ht, one_mul, hy]
      rw [hy,hz] at h
      apply mul_ne_zero (by norm_num : (3 : K) ≠ 0) (pow_ne_zero 3 hn)
      exact (show 3*x^3 = x^3+x^3+x^3 by ring).trans h
    simp [hx, a, b]
  · intro G B D hG hB hD tG tD sep p q continuousQ exp3 witness proper
    obtain ⟨x,hx,hq⟩ := witness
    obtain ⟨y,hy⟩ := proper
    have kill (a : G) (ha : a*a = 1) : q a = 1 := by
      have e := exp3 (q a)
      rw [pow_succ, pow_two, ← map_mul, ha, map_one, one_mul] at e
      exact e
    have hsub : Subgroup.closure {a : G | a*a = 1} ≤ q.ker :=
      (Subgroup.closure_le q.ker).mpr (fun a ha => kill a ha)
    have closed : IsClosed (q.ker : Set G) :=
      isClosed_eq continuousQ continuous_const
    refine ⟨⟨x,hx,fun h => hq (closure_minimal hsub closed h)⟩, ?_⟩
    intro H h he
    subst H
    rcases h with top | two
    · have hy' : y ∈ p.ker := by rw [top]; exact Subgroup.mem_top y
      exact hy hy'
    · exact hq (kill x (two x hx))
