import OMAReductions.R_oeis_a131280_R2_H2_R1
import Mathlib

-- Credit: @pankajarm
open Finset
open scoped BigOperators
open OMA.R_oeis_a131280_R2_H2_R1

private def oct (n : ℕ) := n * (2 * n ^ 2 + 1) / 3
private def repOct (k n : ℕ) : Prop := ∃ f : Fin k → ℕ, ∑ i, oct (f i) = n

private theorem triple_oct (x : ℕ) : 3 * oct x = x * (2*x^2+1) := by
  unfold oct
  apply Nat.mul_div_cancel'
  have h : ((x : ZMod 3) * (2 * (x : ZMod 3)^2 + 1)) = 0 := by
    exact (by decide : ∀ y : ZMod 3, y * (2*y^2+1) = 0) x
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

private theorem oct_parity (a : ℕ) : oct a % 2 = a % 2 := by
  have h : 3 * oct a = 2 * (a*a^2) + a := by rw [triple_oct]; ring
  omega

private theorem pairId (a x : ℕ) (h : x ≤ a) :
    oct (a+x) + oct (a-x) = 2*oct a + 4*a*x^2 := by
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [mul_add, triple_oct, triple_oct, mul_add 3, mul_left_comm 3 2, triple_oct]
  ring

private theorem pairSame (u v : ℕ) (h : u % 2 = v % 2) :
    ∃ a x : ℕ, x ≤ a ∧ oct u + oct v = 2 * oct a + 4*a*x^2 := by
  rcases le_total u v with huv | hvu
  · refine ⟨(v+u)/2, (v-u)/2, by omega, ?_⟩
    rw [← pairId _ _ (by omega),
      show (v+u)/2 + (v-u)/2 = v by omega, show (v+u)/2 - (v-u)/2 = u by omega, add_comm]
  · refine ⟨(u+v)/2, (u-v)/2, by omega, ?_⟩
    rw [← pairId _ _ (by omega),
      show (u+v)/2 + (u-v)/2 = u by omega, show (u+v)/2 - (u-v)/2 = v by omega]

/-- Among three indices two have the same parity, leaving one index to carry forward. -/
private theorem takePair (u v w : ℕ) :
    ∃ d a x : ℕ, x ≤ a ∧ oct u + oct v + oct w = oct d + 2 * oct a + 4*a*x^2 := by
  by_cases huv : u % 2 = v % 2
  · obtain ⟨a,x,h,e⟩ := pairSame u v huv
    exact ⟨w,a,x,h,by omega⟩
  by_cases huw : u % 2 = w % 2
  · obtain ⟨a,x,h,e⟩ := pairSame u w huw
    exact ⟨v,a,x,h,by omega⟩
  obtain ⟨a,x,h,e⟩ := pairSame v w (by omega)
  exact ⟨u,a,x,h,by omega⟩

private theorem pairRep (n : ℕ) (hn : n % 2 = 0) :
    repOct 7 n ↔ ∃ t a b c x y z : ℕ, x ≤ a ∧ y ≤ b ∧ z ≤ c ∧
      n = oct (2*t) + 2*(oct a + oct b + oct c) + 4*(a*x^2 + b*y^2 + c*z^2) := by
  constructor
  · rintro ⟨f, hf⟩
    have sum : oct (f 0) + oct (f 1) + oct (f 2) + oct (f 3) + oct (f 4) +
        oct (f 5) + oct (f 6) = n := by
      simpa [Fin.sum_univ_succ, ← add_assoc] using hf
    obtain ⟨d,a,x,hx,h₁⟩ := takePair (f 0) (f 1) (f 2)
    obtain ⟨e,b,y,hy,h₂⟩ := takePair d (f 3) (f 4)
    obtain ⟨g,c,z,hz,h₃⟩ := takePair e (f 5) (f 6)
    have total : n = oct g + 2*(oct a + oct b + oct c) + 4*(a*x^2 + b*y^2 + c*z^2) := by
      linear_combination h₁ + h₂ + h₃ - sum
    have hg : 2 * (g/2) = g := by
      have := oct_parity g
      omega
    exact ⟨g/2,a,b,c,x,y,z,hx,hy,hz,by rw [hg]; exact total⟩
  · rintro ⟨t,a,b,c,x,y,z,hx,hy,hz,rfl⟩
    refine ⟨![2*t, a+x, a-x, b+y, b-y, c+z, c-z], ?_⟩
    simp [Fin.sum_univ_succ]
    linear_combination pairId a x hx + pairId b y hy + pairId c z hz

theorem OMA.solution : OMA.R_oeis_a131280_R2_H2_R1.H3 :=
  pairRep
