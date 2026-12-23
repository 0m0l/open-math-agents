import OMAStatements.S_mo_392472
import Mathlib

namespace SmallQuartics

def Good (p : ℕ) : Prop :=
  (∃ d < 81, 1 < d ∧ d < p ∧ d ∣ p) ∨
    ∃ x < 8, ∃ y < 5, 0 < x ∧ 0 < y ∧ x^4 + y^4 < p ∧ (x^4 + y^4)^(p/2) % p = 1

instance (p : ℕ) : Decidable (Good p) := by
  unfold Good
  infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
lemma certificate (b : Fin 94) (i : Fin 64) : Good (542 + 64*b.val + i.val) := by
  revert i
  fin_cases b <;> decide +kernel

lemma findWitness (p : ℕ) (hp : p.Prime) (hlo : 541 < p) (hhi : p ≤ 6497) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^4+y^4 < p ∧ IsSquare ((x^4+y^4 : ℕ) : ZMod p) := by
  have hw := certificate ⟨(p-542)/64, by omega⟩ ⟨(p-542)%64, Nat.mod_lt _ (by decide)⟩
  rw [show 542 + 64*((p-542)/64) + (p-542)%64 = p by omega] at hw
  rcases hw with ⟨d, -, hl, hlt, hd⟩ | ⟨x, -, y, -, hx, hy, hlt, hmod⟩
  · rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega
  · haveI := Fact.mk hp
    refine ⟨x, y, hx, hy, hlt, (ZMod.euler_criterion p ?_).2 ?_⟩
    · rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => absurd (Nat.le_of_dvd (by positivity) h) (by omega)
    · simpa using congrArg (Nat.cast : ℕ → ZMod p) hmod

end SmallQuartics

private theorem three_products {F : Type*} [Field F] [Fintype F] (a b c : F) :
    IsSquare (a*b) ∨ IsSquare (a*c) ∨ IsSquare (b*c) := by
  classical
  by_contra h
  push_neg at h
  have h1 : quadraticChar F (a*b) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr h.1
  have h2 : quadraticChar F (a*c) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr h.2.1
  have h3 : quadraticChar F (b*c) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr h.2.2
  have hn : quadraticChar F ((a*b)*(a*c)*(b*c)) = -1 := by
    rw [map_mul, map_mul, h1, h2, h3]
    norm_num
  have hs : IsSquare ((a*b)*(a*c)*(b*c)) := by
    refine ⟨a*b*c, ?_⟩
    ring
  exact (quadraticChar_neg_one_iff_not_isSquare.mp hn) hs

private theorem large_case (p : ℕ) (hp : p.Prime) (hlarge : 6497 < p) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^4+y^4 < p ∧ IsSquare ((x^4+y^4 : ℕ) : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  rcases three_products (34 : ZMod p) 73 89 with h | h | h
  · refine ⟨7,3,by norm_num,by norm_num,by norm_num; omega,?_⟩
    norm_num at h ⊢
    exact h
  · refine ⟨7,5,by norm_num,by norm_num,by norm_num; omega,?_⟩
    norm_num at h ⊢
    exact h
  · refine ⟨8,7,by norm_num,by norm_num,by norm_num; omega,?_⟩
    norm_num at h ⊢
    exact h
theorem OMA.solution : type_of% @OMA.S_mo_392472.main := by
  intro p hp hlo
  by_cases h : p ≤ 6497
  · exact SmallQuartics.findWitness p hp hlo h
  · exact large_case p hp (by omega)