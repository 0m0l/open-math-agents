import OMAReductions.R_oeis_a385613_R1

/-!
The quadratic starting value on the 1-mod-3 prime branch has an explicit
long even run when the parameter is 2, 4, or 10 times a power of three.
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a385613_R1_H1_R1

open OMA.S_oeis_a385613 Function
open OMA.R_oeis_a385613_R1 (even_step)

theorem strip_exact (r t : ℕ) (ht : Even t) : f^[r] (3^r*t) = t := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterate_succ_apply]
    have he : Even (3^(r+1)*t) := by
      obtain ⟨a, ha⟩ := ht
      exact ⟨3^(r+1)*a, by rw [ha]; ring⟩
    rw [even_step _ he, pow_succ, show 3^r*3*t = (3^r*t)*3 by ring,
      Nat.mul_div_cancel _ (by decide : 0 < 3)]
    exact ih

private theorem starting_value (q b : ℕ) :
    (3*q*b)^2 + 2*(3*q*b)/3 = q*(9*q*b^2+2*b) := by
  rw [show 2*(3*q*b) = (2*q*b)*3 by ring,
    Nat.mul_div_cancel _ (by decide : 0 < 3)]
  ring

private theorem descent_of_tail (j b k : ℕ) (he : Even (9*3^j*b^2 + 2*b))
    (h : f^[k] (9*3^j*b^2+2*b) ≤ 3*(3*3^j*b)+1) :
    ∃ i : ℕ, f^[i] ((3*3^j*b)^2+2*(3*3^j*b)/3) ≤ 3*(3*3^j*b)+1 := by
  exact ⟨k+j, by rwa [starting_value, iterate_add_apply, strip_exact j _ he]⟩

theorem descent_families (u : ℕ)
    (hu : ∃ r : ℕ, u = 2*3^r ∨ u = 4*3^r ∨ u = 10*3^r) :
    ∃ k : ℕ, f^[k] (u^2+2*u/3) ≤ 3*u+1 := by
  obtain ⟨r, hr⟩ := hu
  cases r with
  | zero =>
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
  | succ j =>
    generalize hq : 3^j = q
    have hpos : 0 < q := hq ▸ (by positivity : 0 < 3^j)
    rw [pow_succ, hq] at hr
    rcases hr with rfl | rfl | rfl
    · rw [show 2*(q*3) = 3*q*2 by ring, ← hq]
      apply descent_of_tail j 2 1
      · rw [hq]
        exact ⟨18*q+2, by omega⟩
      · rw [hq]
        change f (9*q*2^2+2*2) ≤ 3*(3*q*2)+1
        rw [even_step _ ⟨18*q+2, by omega⟩]
        omega
    · rw [show 4*(q*3) = 3*q*4 by ring, ← hq]
      apply descent_of_tail j 4 2
      · rw [hq]
        exact ⟨72*q+4, by omega⟩
      · rw [hq]
        change f (f (9*q*4^2+2*4)) ≤ 3*(3*q*4)+1
        have hval : f (9*q*4^2+2*4) = 48*q+2 := by
          rw [even_step _ ⟨72*q+4, by omega⟩]
          omega
        rw [hval, even_step _ ⟨24*q+1, by omega⟩]
        omega
    · rw [show 10*(q*3) = 3*q*10 by ring, ← hq]
      apply descent_of_tail j 10 3
      · rw [hq]
        exact ⟨450*q+10, by omega⟩
      · rw [hq]
        change f (f (f (9*q*10^2+2*10))) ≤ 3*(3*q*10)+1
        have hval : f (9*q*10^2+2*10) = 300*q+6 := by
          rw [even_step _ ⟨450*q+10, by omega⟩]
          omega
        have hval2 : f (300*q+6) = 100*q+2 := by
          rw [even_step _ ⟨150*q+3, by omega⟩]
          omega
        rw [hval, hval2, even_step _ ⟨50*q+1, by omega⟩]
        omega

/-- The residual family with parameter divisible by four. -/
def H1 : Prop :=
  ∀ u : ℕ, 0 < u → (3*u+1).Prime → 3*u+1 ≠ 122827 → 4 ∣ u →
    (¬ ∃ r : ℕ, u = 2*3^r ∨ u = 4*3^r ∨ u = 10*3^r) →
    ∃ k : ℕ, let y := f^[k] (u^2 + 2*u/3); y ≤ 3*u+1 ∨ y = 122827

/-- The residual family with parameter congruent to two modulo four. -/
def H2 : Prop :=
  ∀ u : ℕ, 0 < u → (3*u+1).Prime → 3*u+1 ≠ 122827 → u % 4 = 2 →
    (¬ ∃ r : ℕ, u = 2*3^r ∨ u = 4*3^r ∨ u = 10*3^r) →
    ∃ k : ℕ, let y := f^[k] (u^2 + 2*u/3); y ≤ 3*u+1 ∨ y = 122827

theorem main : H1 → H2 → OMA.R_oeis_a385613_R1.H1 := by
  intro h1 h2 u hu hp hc
  by_cases hf : ∃ r : ℕ, u = 2*3^r ∨ u = 4*3^r ∨ u = 10*3^r
  · obtain ⟨k, hk⟩ := descent_families u hf
    exact ⟨k, Or.inl hk⟩
  · by_cases h4 : 4 ∣ u
    · exact h1 u hu hp hc h4 hf
    · obtain ⟨b, hb⟩ := hp.odd_of_ne_two (by omega)
      exact h2 u hu hp hc (by omega) hf

end OMA.R_oeis_a385613_R1_H1_R1
