import OMAReductions.R_oeis_a351832_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: Zhi-Wei Sun, OEIS A351832, the 6 modulo 16 branch.

Keep the first base bounded by 3. In the exceptional case n-1=r^3
the other shift subtracts 728 from r^3. It misses the preceding
cube modulo 3 and all earlier cubes by size. This verifies H1 below.
H2 is an open prime-values hypothesis, not an invocation of a
prime-producing conjecture as a theorem.
-/
namespace OMA.R_oeis_a351832_R1_H3_R1

def H1 : Prop := ∀ n : ℕ, n % 16 = 6 →
  ∃ x d : ℕ, (x = 1 ∨ x = 3) ∧ x^6 + d = n ∧ d % 8 = 5 ∧ ∀ r : ℕ, d ≠ r^3

def H2 : Prop := ∀ d : ℕ, d % 8 = 5 → (∀ r : ℕ, d ≠ r^3) →
  ∃ y p : ℕ, p.Prime ∧ p % 4 = 1 ∧ y^6 = d + 4*p

lemma cube_gap {r s : ℕ} (hr : 13 ≤ r) : r^3 ≠ s^3 + 728 := by
  intro h
  have lo : (13 : ℕ)^3 ≤ r^3 := Nat.pow_le_pow_left hr _
  have hs : 11 ≤ s := by
    by_contra! hh
    have := Nat.pow_le_pow_left (show s ≤ 10 by omega) 3
    omega
  have sr : s < r := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 3
    omega
  by_cases he : r = s+1
  · rw [he] at h
    ring_nf at h
    omega
  · have hh := Nat.pow_le_pow_left (show s+2 ≤ r by omega) 3
    nlinarith [Nat.pow_le_pow_left hs 2]

lemma small_shift : H1 := by
  intro n hn
  by_cases h : ∃ r : ℕ, n-1 = r^3
  · obtain ⟨r,hr⟩ := h
    have huge : 13 ≤ r := by
      by_contra! hlt
      have hm : r^3 % 16 = 5 := by omega
      interval_cases r <;> norm_num at hm
    have := Nat.pow_le_pow_left huge 3
    refine ⟨3, n-729, Or.inr rfl, by norm_num; omega, by omega, ?_⟩
    intro s he
    exact cube_gap (s := s) huge (by omega)
  · exact ⟨1, n-1, Or.inl rfl, by norm_num; omega, by omega, fun r hr => h ⟨r,hr⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a351832_R1.H3 := by
  intro h₁ h₂ n hn
  obtain ⟨x,d,_,he,hd,hc⟩ := h₁ n hn
  obtain ⟨y,p,hp,hm,hy⟩ := h₂ d hd hc
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  rcases le_total a b with h | h
  · exact ⟨2*b,x,y,2*a,by omega,by nlinarith⟩
  · exact ⟨2*a,x,y,2*b,by omega,by nlinarith⟩

end OMA.R_oeis_a351832_R1_H3_R1
