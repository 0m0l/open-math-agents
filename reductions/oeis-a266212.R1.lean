import OMAStatements.S_oeis_a266212

/-!
Substitute y = v² + A and z = v(v²+B).
When the resulting quartic in v is a square up to a constant,
a single point on a Pell conic generates arbitrarily large triples.
Separately strip all twelfth powers by weighted homogeneity.
-/

namespace OMA.R_oeis_a266212_R1

/-- A Pell family with an arbitrary seed, including both signs of m. -/
def H1 : Prop :=
  ∀ m : ℤ, (∃ A B C D u v : ℤ,
      0 < C ∧ ¬ IsSquare C ∧ 0 < u ∧ 0 ≤ v ∧ u^2-C*v^2 = D ∧
      3*A-2*B = C^2 ∧ 3*A^2-B^2 = 2*C*D ∧ m = D^2-A^3) →
    ∀ N : ℕ, ∃ x y z : ℤ,
      0 < x ∧ 0 < y ∧ 0 < z ∧ N < x+y+z ∧ x^4-y^3+z^2=m

/-- Targets left after removing twelfth powers, zero and the Pell family. -/
def H2 : Prop :=
  ∀ m : ℤ, m ≠ 0 → (∀ k : ℕ, 1 < k → ¬ (k : ℤ)^12 ∣ m) →
    ¬ (∃ A B C D u v : ℤ,
      0 < C ∧ ¬ IsSquare C ∧ 0 < u ∧ 0 ≤ v ∧ u^2-C*v^2 = D ∧
      3*A-2*B = C^2 ∧ 3*A^2-B^2 = 2*C*D ∧ m = D^2-A^3) →
    ∀ N : ℕ, ∃ x y z : ℤ,
      0 < x ∧ 0 < y ∧ 0 < z ∧ N < x+y+z ∧ x^4-y^3+z^2=m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266212.main := by
  intro pell rest
  have large (m : ℤ) : ∀ N : ℕ, ∃ x y z : ℤ,
      0 < x ∧ 0 < y ∧ 0 < z ∧ N < x+y+z ∧ x^4-y^3+z^2=m := by
    induction m using (measure (fun t : ℤ => t.natAbs)).wf.induction with
    | h m ih =>
      by_cases zero : m = 0
      · intro N
        let r := (N : ℤ)+1
        have hr : 0 < r := by unfold r; omega
        refine ⟨4*r^3,8*r^4,16*r^6,by positivity,by positivity,by positivity,?_,?_⟩
        · have a : r ≤ r^3 := le_self_pow₀ (by omega) (by decide)
          have b : 0 < r^4 := by positivity
          have c : 0 < r^6 := by positivity
          unfold r at *
          omega
        · rw [zero]; ring
      by_cases free : ∀ k : ℕ, 1 < k → ¬ (k : ℤ)^12 ∣ m
      · by_cases form : ∃ A B C D u v : ℤ,
      0 < C ∧ ¬ IsSquare C ∧ 0 < u ∧ 0 ≤ v ∧ u^2-C*v^2 = D ∧
      3*A-2*B = C^2 ∧ 3*A^2-B^2 = 2*C*D ∧ m = D^2-A^3
        · exact pell m form
        · exact rest m zero free form
      push Not at free
      obtain ⟨k,hk,t,e⟩ := free
      have small : t.natAbs < m.natAbs := by
        have hne : t ≠ 0 := by intro he; simp [he] at e; contradiction
        rw [e, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hne)
          (one_lt_pow₀ hk (by decide))
      intro N
      obtain ⟨x,y,z,hx,hy,hz,hN,he⟩ := ih t small N
      have kp : 1 ≤ (k : ℤ) := by omega
      refine ⟨(k : ℤ)^3*x,(k : ℤ)^4*y,(k : ℤ)^6*z,by positivity,by positivity,by positivity,?_,?_⟩
      · exact lt_of_lt_of_le hN (add_le_add (add_le_add
          (le_mul_of_one_le_left hx.le (one_le_pow₀ kp))
          (le_mul_of_one_le_left hy.le (one_le_pow₀ kp)))
          (le_mul_of_one_le_left hz.le (one_le_pow₀ kp)))
      · rw [e,← he]; ring
  intro m fin
  obtain ⟨N,hN⟩ := (fin.image (fun t : ℕ × ℕ × ℕ => t.1+t.2.1+t.2.2)).bddAbove
  obtain ⟨x,y,z,hx,hy,hz,gt,e⟩ := large m N
  have mem : (x.toNat,y.toNat,z.toNat) ∈ {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧
      0 < t.2.2 ∧ (t.1 : ℤ)^4 - (t.2.1 : ℤ)^3 + (t.2.2 : ℤ)^2 = m} := by
    exact ⟨by exact Int.lt_toNat.mpr hx,by exact Int.lt_toNat.mpr hy,by exact Int.lt_toNat.mpr hz,
      by simpa only [Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hy.le, Int.toNat_of_nonneg hz.le] using e⟩
  have le : x.toNat+y.toNat+z.toNat ≤ N := hN ⟨_,mem,rfl⟩
  omega

end OMA.R_oeis_a266212_R1
