import OMAStatements.S_mo_138306
import Mathlib

-- Problem: mo-138306
-- Upstream: https://mathoverflow.net/questions/138306
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_138306
namespace OMA.Aux_mo_138306

lemma third (A B x y u m t : ℚ) (h : y ^ 2 = x ^ 3 + A * x + B)
    (ht : t = m ^ 2 - x - u)
    (hm : 2*m*y + m^2*(u-x) = u^2 + u*x + x^2 + A) :
    (m * (x - t) - y)^2 = t^3 + A*t + B := by
  subst t
  linear_combination h + (m^2-x-u-x)*hm

lemma closed (A B : ℚ) (P Q : Option (ℚ × ℚ))
    (h : OnEC A B P) (k : OnEC A B Q) : OnEC A B (ecAdd A P Q) := by
  rcases P with _ | ⟨x,y⟩
  · exact k
  rcases Q with _ | ⟨u,v⟩
  · exact h
  simp only [OnEC] at h k
  rw [ecAdd]
  split
  · rename_i e
    subst u
    split
    · trivial
    rename_i hn
    have hy : y ≠ 0 := by
      intro he
      subst y
      apply hn
      nlinarith
    rw [OnEC]
    apply third A B x y x _ _ h (by ring)
    field_simp
    ring
  · rename_i e
    rw [OnEC]
    apply third A B x y u _ _ h rfl
    have hn := sub_ne_zero.mpr (Ne.symm e)
    field_simp
    linear_combination k - h

lemma projects (A B : ℚ) (R : Option (ℚ × ℚ)) (h : OnParshin A B R) :
    OnEC A B (parshinPi R) := by
  rcases R with _ | ⟨x,z⟩
  · trivial
  simpa [OnEC, parshinPi, OnParshin, ← pow_mul] using h

end OMA.Aux_mo_138306
open OMA.Aux_mo_138306

theorem OMA.solution : type_of% @OMA.S_mo_138306.main := by
  have bez (A B x : ℚ) :
      (27 * B - 18 * A * x) * (x ^ 3 + A * x + B) +
      (6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2) * (3 * x ^ 2 + A) =
        4 * A ^ 3 + 27 * B ^ 2 := by ring
  refine ⟨?_, bez, ?_, closed, projects, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro A B x
    unfold omega2 phi2
    ring
  · intro A B x z hd hz hx he
    have e := bez A B x
    have h : z = 0 := by simpa using he
    apply hd
    rw [weierstrassDisc, ← e, ← hz, hx, h]
    norm_num
  · intro A B x hx R
    rcases R with _ | ⟨u,z⟩
    · simp [parshinPi]
    simp only [OnParshin, parshinPi, Option.some.injEq, Prod.mk.injEq]
    constructor
    · exact fun h => ⟨h.2.1, by simpa using h.2.2⟩
    · rintro ⟨rfl,rfl⟩
      simp [hx]
  · intro A B x z hn hz
    refine ⟨?_, ?_⟩
    · simp only [ne_eq, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨_,h⟩
      exact hn (by linarith)
    intro R
    rcases R with _ | ⟨u,w⟩
    · simp [parshinPi]
    simp only [OnParshin, parshinPi, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨_,rfl,h⟩
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).imp (And.intro rfl) (And.intro rfl)
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [hz]
      rw [← hz]
      ring
  · norm_num [weierstrassDisc]
  · intro R h
    rcases R with _ | ⟨x,y⟩
    · simp [ecDouble, ecAdd]
    rw [OnEC] at h
    simp [ecDouble, ecAdd]
    constructor
    · intro he
      have hy : y = 0 := by linarith
      have hx : x * (x - 5) * (x + 5) = 0 := by rw [hy] at h; linarith
      simp only [mul_eq_zero] at hx
      rcases hx with (e | e) | e <;> grind
    · grind
  · norm_num [ecAdd]
  · norm_num [ecAdd]
  · have hb : OnEC (-25) 0 baseQ0 := by norm_num [OnEC, baseQ0]
    refine ⟨hb, ?_, ?_, ?_, ?_⟩
    · norm_num [OnEC, targetP0]
    · norm_num [ecDouble, ecAdd, baseQ0, targetP0]
    · intro R h
      have k := closed _ _ _ _ (projects _ _ _ h) hb
      exact closed _ _ _ _ k k
    · norm_num [OnParshin, parshinCover, parshinPi, ecDouble, ecAdd, baseQ0, targetP0]
  · intro g
    omega
