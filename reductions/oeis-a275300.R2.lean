import OMAStatements.S_oeis_a275300

/-!
A275300 via Eisenstein norms. Following @wzwzwz9394 (desk #2427663),
use the cube coordinate and the square root of the sum as the two
parameters. H1 lifts a norm independently of any counting estimate.
H2 is the remaining arithmetic problem. At 4, 63 and 124 a single
parameter pair already yields two different ordered tuples.
-/
namespace OMA.R_oeis_a275300_R2
open OMA.S_oeis_a275300

def H1 : Prop :=
  ∀ (n w s : ℕ) (u v : ℤ),
    3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3 →
    ∃ x y z : ℤ, P n x y z w ∧ x+y+z = (s : ℤ)^2

def H2 : Prop :=
  ∀ n : ℕ, n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ) →
    ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧
      (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧
      (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3)

private theorem finite_reps (n : ℕ) :
    {p : ℤ × ℤ × ℤ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2}.Finite := by
  let S := {p : ℤ × ℤ × ℤ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2}
  have fin : S.Finite := by
    apply (Set.finite_Icc (-(n : ℤ),-(n : ℤ),-(n : ℤ),0) ((n : ℤ),(n : ℤ),(n : ℤ),n)).subset
    rintro ⟨x,y,z,w⟩ h
    have e : x^2+y^2+z^2+(w : ℤ)^3 = n := h.1
    have hw : (w : ℤ) ≤ n := by
      have : (w : ℤ) ≤ (w : ℤ)^3 := by
        exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) w
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have b : (0 : ℤ) ≤ (w : ℤ)^3 := by positivity
    have bound (t : ℤ) (ht : t^2 ≤ n) : -(n : ℤ) ≤ t ∧ t ≤ n := by
      constructor <;> nlinarith
    have bx := bound x (by nlinarith [sq_nonneg y,sq_nonneg z])
    have by' := bound y (by nlinarith [sq_nonneg x,sq_nonneg z])
    have bz := bound z (by nlinarith [sq_nonneg x,sq_nonneg y])
    exact ⟨⟨bx.1,by'.1,bz.1,Nat.zero_le w⟩,bx.2,by'.2,bz.2,by exact_mod_cast hw⟩
  exact fin

private theorem more {n : ℕ} (a₁ a₂ : ℤ × ℤ × ℤ × ℕ)
    (h₁ : P n a₁.1 a₁.2.1 a₁.2.2.1 a₁.2.2.2)
    (h₂ : P n a₂.1 a₂.2.1 a₂.2.2.1 a₂.2.2.2)
    (hne : a₁ ≠ a₂) : 1 < a n := by
  exact (Set.one_lt_ncard (finite_reps n)).mpr ⟨a₁,h₁,a₂,h₂,hne⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275300.main := by
  intro lift pairs n
  by_cases h : n ∈ ({0,5,12,20,23,31,47,71,103,148,164} : Finset ℕ)
  · refine ⟨?_, fun _ => h⟩
    apply (Set.ncard_pos (finite_reps n)).mpr
    fin_cases h
    · refine ⟨(0, 0, 0, 0), ?_⟩
      exact show P 0 (0) (0) (0) 0 from by refine ⟨by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
    · refine ⟨(2, 0, -1, 0), ?_⟩
      exact show P 5 (2) (0) (-1) 0 from by refine ⟨by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
    · refine ⟨(3, -1, -1, 1), ?_⟩
      exact show P 12 (3) (-1) (-1) 1 from by refine ⟨by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
    · refine ⟨(3, 1, -3, 1), ?_⟩
      exact show P 20 (3) (1) (-3) 1 from by refine ⟨by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
    · refine ⟨(3, -2, 3, 1), ?_⟩
      exact show P 23 (3) (-2) (3) 1 from by refine ⟨by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
    · refine ⟨(5, 1, -2, 1), ?_⟩
      exact show P 31 (5) (1) (-2) 1 from by refine ⟨by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
    · refine ⟨(6, 1, -3, 1), ?_⟩
      exact show P 47 (6) (1) (-3) 1 from by refine ⟨by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
    · refine ⟨(6, 3, -5, 1), ?_⟩
      exact show P 71 (6) (3) (-5) 1 from by refine ⟨by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
    · refine ⟨(7, 2, 7, 1), ?_⟩
      exact show P 103 (7) (2) (7) 1 from by refine ⟨by norm_num, by norm_num, by norm_num, 4, by norm_num⟩
    · refine ⟨(9, -2, -6, 3), ?_⟩
      exact show P 148 (9) (-2) (-6) 3 from by refine ⟨by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
    · refine ⟨(9, 1, -9, 1), ?_⟩
      exact show P 164 (9) (1) (-9) 1 from by refine ⟨by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  suffices hh : 1 < a n from ⟨by omega, by omega⟩
  by_cases e4 : n = 4
  · subst n
    apply more (1, -1, 1, 1) (1, 1, -1, 1)
    · exact by refine ⟨by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
    · exact by refine ⟨by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
    · decide
  by_cases e63 : n = 63
  · subst n
    apply more (5, 1, -6, 1) (6, -1, -5, 1)
    · exact by refine ⟨by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
    · exact by refine ⟨by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
    · decide
  by_cases e124 : n = 124
  · subst n
    apply more (7, -5, 7, 1) (11, -1, -1, 1)
    · exact by refine ⟨by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
    · exact by refine ⟨by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
    · decide
  obtain ⟨w,s,r,t,ne,⟨u,v,e⟩,⟨i,j,f⟩⟩ := pairs n (by simp at h ⊢; omega)
  obtain ⟨x,y,z,hx,hs⟩ := lift n w s u v e
  obtain ⟨b,c,d,hb,ht⟩ := lift n r t i j f
  apply more (x,y,z,w) (b,c,d,r) hx hb
  intro eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  rcases ne with hn | hn
  · exact hn rfl
  · apply hn
    have eq' : s^2 = t^2 := by exact_mod_cast hs.symm.trans ht
    nlinarith

end OMA.R_oeis_a275300_R2
