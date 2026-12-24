import OMAStatements.S_mo_391235
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_391235.main := by
  intro G W R K _ _ _ _ N p n hp x hx χ ht s hs hn u v b
  intro d
  have hd : ((n (u*v) : N) : G) * ((d : N) : G) = (n u : G) * (n v : G) := by
    show ((n (u*v) : N) : G) * (((n (u*v))⁻¹ * (n u * n v) : N) : G) = _
    simp
  have key : x ((u*v) • b) (s (u*v) b * ((χ b d : K) * 1)) =
      x ((u*v) • b) (s u (v • b) * (s v b * 1)) := by
    rw [← hn, ← ht, mul_smul, ← hn, ← hn]
    calc ((n (u*v) : N) : G) * (((d : N) : G) * x b 1 * ((d : N) : G)⁻¹) * ((n (u*v) : N) : G)⁻¹
        = (((n (u*v) : N) : G) * ((d : N) : G)) * x b 1 *
            (((n (u*v) : N) : G) * ((d : N) : G))⁻¹ := by group
      _ = _ := by rw [hd]; group
  have e := hx _ key
  simp only [mul_one] at e
  refine ⟨e, ?_⟩
  have h2 : ∀ w b, s w b * s w b = 1 := by
    intro w b; rcases hs w b with h | h <;> rw [h] <;> ring
  have : (χ b d : K) = s (u*v) b * (s u (v • b) * s v b) := by
    rw [← e, ← mul_assoc, h2, one_mul]
  rw [this]
  rcases hs (u*v) b with h1 | h1 <;> rcases hs u (v • b) with h3 | h3 <;>
    rcases hs v b with h4 | h4 <;> rw [h1, h3, h4] <;> norm_num
