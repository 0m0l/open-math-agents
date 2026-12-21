import OMAStatements.S_mo_512936
import Mathlib
open OMA.S_mo_512936
namespace Work
variable {K : Type} [Field K]
lemma comp (a b c d e f g h : K) (v : V K)
    (h₁ : a*d-b*c ≠ 0) (h₂ : e*h-f*g ≠ 0) :
    act a b c d (act e f g h v) = act (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) v := by
  have hd : (a*e+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e+d*g) = (a*d-b*c)*(e*h-f*g) := by ring
  apply Prod.ext
  · simp only [act, hd]; field_simp <;> ring
  · apply Prod.ext <;> simp only [act, hd] <;> field_simp <;> ring
lemma scalar (s a b c d : K) (v : V K) (hs : s ≠ 0) :
    act (s*a) (s*b) (s*c) (s*d) v = act a b c d v := by
  have hd : s*a*(s*d)-s*b*(s*c) = s^2*(a*d-b*c) := by ring
  by_cases h : a*d-b*c = 0
  · simp [act, hd, h]
  · apply Prod.ext
    · simp only [act, hd]; field_simp <;> ring
    · apply Prod.ext <;> simp only [act, hd] <;> field_simp <;> ring
lemma roots (s a : K) (h : a^2=s*a) : a=0 ∨ a=s := by
  have : a*(a-s)=0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)
end Work
theorem OMA.solution : type_of% @OMA.S_mo_512936.main := by
  classical
  intro K _ _ _
  have two : (2 : K) = 0 := by exact CharP.cast_eq_zero K 2
  refine ⟨Work.comp, Work.scalar, ?_, ?_⟩
  · refine ⟨(1,1,1), by simp, ?_⟩
    intro a b c d hd hf
    obtain ⟨s, hs, ha, hb, hc, he⟩ := hf
    rcases Work.roots s a ha with ha0 | ha0 <;>
      rcases Work.roots s b hb with hb0 | hb0 <;>
      rcases Work.roots s c hc with hc0 | hc0 <;>
      rcases Work.roots s d he with hd0 | hd0 <;>
      simp_all [act, two, pow_two, ← two_mul] <;> linear_combination -two
  · rintro ⟨⟨x,y,z⟩, hn, hall⟩
    have up (t : K) : ∃ s : K, x+y*t+z*t^2=s*x ∧ y=s*y ∧ z=s*z := by
      simpa [act, scale, two] using hall 1 t 0 1 (by simp)
    have lo : ∃ s : K, x=s*x ∧ y=s*y ∧ x+y+z=s*z := by
      simpa [act, scale, two] using hall 1 0 1 1 (by simp)
    have hy : y ≠ 0 := by
      intro hy
      obtain ⟨s, ha, hb, hc⟩ := up 1
      have hz : z = 0 := by
        by_contra hz
        have hs : s = 1 := by apply mul_right_cancel₀ hz; simpa using hc.symm
        simp [hs, hy] at ha
        exact hz ha
      obtain ⟨r, ha, hb, hc⟩ := lo
      have hx : x = 0 := by simpa [hy, hz] using hc
      exact hn (by simp [hx, hy, hz])
    have eqn (t : K) : y*t+z*t^2=0 := by
      obtain ⟨s, ha, hb, hc⟩ := up t
      have hs : s = 1 := by apply mul_right_cancel₀ hy; simpa using hb.symm
      rw [hs] at ha
      linear_combination ha
    have hz : z = -y := by have h := eqn 1; simp only [mul_one, one_pow] at h; linear_combination h
    obtain ⟨t, _, ht⟩ := (Set.infinite_univ (α := K)).exists_notMem_finset {0,1}
    have ht0 : t ≠ 0 := by intro h; exact ht (by simp [h])
    have ht1 : t ≠ 1 := by intro h; exact ht (by simp [h])
    have he := eqn t
    rw [hz] at he
    have hf : y*t*(1-t)=0 := by linear_combination he
    rcases mul_eq_zero.mp hf with h | h
    · exact (mul_ne_zero hy ht0) h
    · exact ht1 (by linear_combination -h)

