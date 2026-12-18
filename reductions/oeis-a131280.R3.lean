import OMAStatements.S_oeis_a131280

-- Reduction oeis-a131280.R3 of oeis-a131280
-- Credit: @yxchen-leo

/-!
# Three pairs of octahedral numbers and regular ternary forms

The source is Pollock's seven-term conjecture in the comment on A131280.
Compare Brady, arXiv:1509.04316, on the three-pair identity, and Jones and
Pall, Acta Math. 70, Table I, on regular diagonal ternaries.

A centre triple need not itself be regular. The certificate below only
asks that its form represent a scaled subform from a fixed list, e.g.
3 x^2 + 4 (y-5z)^2 + 5 (2y+2z)^2 = 3 (x^2 + 8 y^2 + 40 z^2).
The congruence cover, the regularity input and the large finite range
are separate open Lean goals. This file proves how to combine them.
-/

namespace OMA.R_oeis_a131280_R3

theorem oct_scale (a : ℕ) :
    3 * ((a * (2 * a ^ 2 + 1) / 3 : ℕ) : ℤ) =
      (a : ℤ) * (2 * (a : ℤ) ^ 2 + 1) := by
  have h : 3 ∣ a * (2 * a ^ 2 + 1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    generalize (a : ZMod 3) = y
    fin_cases y <;> decide
  exact_mod_cast Nat.mul_div_cancel' h

theorem oct_pair (a x : ℤ) (ha : 0 < a) (hs : a * x^2 < a^3) :
    let f : ℤ → ℕ := fun t => t.toNat * (2 * t.toNat ^ 2 + 1) / 3
    3 * (f (a+x) : ℤ) + 3 * (f (a-x) : ℤ) = 2*a*(2*a^2+1) + 12*a*x^2 := by
  have ht : x^2 < a^2 := lt_of_mul_lt_mul_left (by nlinarith only [hs] : a*x^2 < a*a^2) ha.le
  have hu : |x| < a := by simpa only [abs_of_pos ha] using sq_lt_sq.mp ht
  obtain ⟨hx,hy⟩ := abs_lt.mp hu
  dsimp only
  rw [oct_scale, oct_scale, Int.toNat_of_nonneg (by omega : 0 ≤ a+x),
    Int.toNat_of_nonneg (by omega : 0 ≤ a-x)]
  ring

theorem assemble (n : ℕ) (b u v w x y z : ℤ) (hb : 0 ≤ b)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hsize : u*x^2+v*y^2+w*z^2 < min (u^3) (min (v^3) (w^3)))
    (he : 3*(n : ℤ) = b*(2*b^2+1) +
      2*(u*(2*u^2+1)+v*(2*v^2+1)+w*(2*w^2+1)) + 12*(u*x^2+v*y^2+w*z^2)) :
    ∃ a : Fin 7 → ℕ, ∑ i, a i * (2 * a i ^ 2 + 1) / 3 = n := by
  have h₁ : 0 ≤ u*x^2 := mul_nonneg hu.le (sq_nonneg x)
  have h₂ : 0 ≤ v*y^2 := mul_nonneg hv.le (sq_nonneg y)
  have h₃ : 0 ≤ w*z^2 := mul_nonneg hw.le (sq_nonneg z)
  simp only [lt_min_iff] at hsize
  have p₁ := oct_pair u x hu (by omega)
  have p₂ := oct_pair v y hv (by omega)
  have p₃ := oct_pair w z hw (by omega)
  have p₀ := oct_scale b.toNat
  rw [Int.toNat_of_nonneg hb] at p₀
  refine ⟨![b.toNat, (u+x).toNat, (u-x).toNat, (v+y).toNat, (v-y).toNat,
    (w+z).toNat, (w-z).toNat], ?_⟩
  apply Nat.cast_injective (R := ℤ)
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero,
    add_zero, Nat.cast_add]
  dsimp only at p₁ p₂ p₃
  linarith only [he,p₀,p₁,p₂,p₃]

/-- The finite part, including zero. -/
def H1 : Prop := ∀ n : ℕ, n < 10^300 →
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n

/-- Regularity for the 90 diagonal forms used in the cover. -/
def H2 : Prop :=
  let forms : List (ℤ × ℤ × ℤ) :=
    [(1,1,1), (1,1,2), (1,1,3), (1,1,4), (1,1,5), (1,1,6), (1,1,8),
     (1,1,9), (1,1,12), (1,1,16), (1,2,2), (1,2,3), (1,2,4), (1,2,5),
     (1,2,6), (1,2,8), (1,2,10), (1,2,16), (1,2,32), (1,3,3), (1,3,4),
     (1,3,6), (1,3,9), (1,3,10), (1,3,12), (1,3,18), (1,3,30), (1,4,4),
     (1,4,6), (1,4,8), (1,4,12), (1,4,16), (1,4,36), (1,5,5), (1,5,8),
     (1,5,10), (1,5,25), (1,5,40), (1,6,6), (1,6,9), (1,6,16), (1,6,18),
     (1,6,24), (1,8,8), (1,8,16), (1,8,24), (1,8,32), (1,8,40), (1,8,64),
     (1,9,9), (1,9,12), (1,9,24), (1,10,30), (1,12,12), (1,16,16), (1,16,48),
     (1,24,72), (1,40,120), (1,48,144), (2,2,3), (2,3,3), (2,3,6), (2,3,8),
     (2,3,9), (2,3,12), (2,3,18), (2,3,48), (2,5,6), (2,5,10), (2,5,15),
     (2,6,9), (2,6,15), (3,3,4), (3,3,8), (3,4,4), (3,4,12), (3,4,36),
     (3,8,8), (3,8,12), (3,8,24), (3,8,48), (3,8,72), (3,10,30), (3,16,48),
     (3,40,120), (5,6,15), (5,8,24), (5,8,40), (8,9,24), (8,15,24)]
  ∀ d e f m : ℤ, (d,e,f) ∈ forms → 0 ≤ m →
    (∀ q : ℤ, 0 < q → ∃ x y z : ℤ, q ∣ d*x^2 + e*y^2 + f*z^2 - m) →
    ∃ x y z : ℤ, d*x^2 + e*y^2 + f*z^2 = m

/-- A local cover with a scaled subform and a real size constraint.
The map in the last line can be chosen linear with integer coefficients. -/
def H3 : Prop :=
  let forms : List (ℤ × ℤ × ℤ) :=
    [(1,1,1), (1,1,2), (1,1,3), (1,1,4), (1,1,5), (1,1,6), (1,1,8),
     (1,1,9), (1,1,12), (1,1,16), (1,2,2), (1,2,3), (1,2,4), (1,2,5),
     (1,2,6), (1,2,8), (1,2,10), (1,2,16), (1,2,32), (1,3,3), (1,3,4),
     (1,3,6), (1,3,9), (1,3,10), (1,3,12), (1,3,18), (1,3,30), (1,4,4),
     (1,4,6), (1,4,8), (1,4,12), (1,4,16), (1,4,36), (1,5,5), (1,5,8),
     (1,5,10), (1,5,25), (1,5,40), (1,6,6), (1,6,9), (1,6,16), (1,6,18),
     (1,6,24), (1,8,8), (1,8,16), (1,8,24), (1,8,32), (1,8,40), (1,8,64),
     (1,9,9), (1,9,12), (1,9,24), (1,10,30), (1,12,12), (1,16,16), (1,16,48),
     (1,24,72), (1,40,120), (1,48,144), (2,2,3), (2,3,3), (2,3,6), (2,3,8),
     (2,3,9), (2,3,12), (2,3,18), (2,3,48), (2,5,6), (2,5,10), (2,5,15),
     (2,6,9), (2,6,15), (3,3,4), (3,3,8), (3,4,4), (3,4,12), (3,4,36),
     (3,8,8), (3,8,12), (3,8,24), (3,8,48), (3,8,72), (3,10,30), (3,16,48),
     (3,40,120), (5,6,15), (5,8,24), (5,8,40), (8,9,24), (8,15,24)]
  ∀ n : ℕ, 10^300 ≤ n →
    ∃ b u v w T d e f m : ℤ, 0 ≤ b ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < T ∧
      (d,e,f) ∈ forms ∧ 0 ≤ m ∧ T*m < min (u^3) (min (v^3) (w^3)) ∧
      3*(n : ℤ) = b*(2*b^2+1) +
        2*(u*(2*u^2+1)+v*(2*v^2+1)+w*(2*w^2+1)) + 12*(T*m) ∧
      (∀ q : ℤ, 0 < q → ∃ x y z : ℤ, q ∣ d*x^2 + e*y^2 + f*z^2 - m) ∧
      (∀ x y z : ℤ, ∃ i j k : ℤ, u*i^2+v*j^2+w*k^2 = T*(d*x^2+e*y^2+f*z^2))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a131280.main := by
  intro small regular cover n
  by_cases hn : n < 10^300
  · exact small n hn
  obtain ⟨b,u,v,w,T,d,e,f,m,hb,hu,hv,hw,_,hform,hm,hsize,he,hcong,sub⟩ :=
    cover n (le_of_not_gt hn)
  obtain ⟨x,y,z,rep⟩ := regular d e f m hform hm hcong
  obtain ⟨i,j,k,hit⟩ := sub x y z
  rw [rep] at hit
  exact assemble n b u v w i j k hb hu hv hw (by rw [hit]; exact hsize)
    (by rw [hit]; exact he)

end OMA.R_oeis_a131280_R3
