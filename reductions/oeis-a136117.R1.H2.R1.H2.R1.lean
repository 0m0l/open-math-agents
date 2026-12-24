import OMAReductions.R_oeis_a136117_R1_H2_R1

-- Reduction oeis-a136117.R1.H2.R1.H2.R1 of step oeis-a136117.R1.H2.R1.H2
-- Credit: @bravehon8690

/- Three positive pentagonal progressions. For 8N+1=3t²m with m=3 mod 8,
take a primitive-at-three representation of m and multiply its norm by (3t)².
The matrices below come from enumerating pairs of orthogonal integral rows
of length 3t and completing by a scaled cross product. For each residue triple
the ordered cone is subdivided by linear tests until one matrix works on it.
Each branch checks the inequalities and norm identity directly in Lean.
The three-square argument adapts the parent reduction by replacing 24k+3 by
8k+3. Its auxiliary lemmas are used directly from the imported namespace.
-/

namespace OMA.R_oeis_a136117_R1_H2_R1_H2_R1

open OMA.R_oeis_a136117_R1_H2_R1.PentagonalProgressions

def H1 : Prop := ∀ N : ℕ, 33366 < N → N%3 = 1 → N%9 ≠ 1 →
  N%625 ≠ 78 → N%1681 ≠ 210 →
  N%363 ≠ 136 → N%675 ≠ 253 → N%1323 ≠ 496 →
  ∃ a b c : ℕ, N = OMA.S_oeis_a136117.pentagonal a + OMA.S_oeis_a136117.pentagonal b + OMA.S_oeis_a136117.pentagonal c

def H2 : Prop := ∀ N : ℕ, 33366 < N → N%9 = 1 →
  N%625 ≠ 78 → N%1681 ≠ 210 → N%6561 ≠ 820 →
  N%363 ≠ 136 → N%675 ≠ 253 → N%1323 ≠ 496 →
  ∃ a b c : ℕ, N = OMA.S_oeis_a136117.pentagonal a + OMA.S_oeis_a136117.pentagonal b + OMA.S_oeis_a136117.pentagonal c

theorem squares8 (k : ℕ) : ∃ x y z : ℕ, x^2+y^2+z^2=8*k+3 := by
  obtain ⟨m,s,hsq,hm⟩ := Nat.sq_mul_squarefree (8*k+3)
  have hs : s%2=1 := by
    by_contra h
    obtain ⟨t,rfl⟩ : ∃ t, s=2*t := ⟨s/2,by omega⟩
    have hfour : 8*k+3=4*(t^2*m) := by rw [←hsq]; ring
    omega
  have hs8 : s^2%8=1 := by
    have h : s%8=1 ∨ s%8=3 ∨ s%8=5 ∨ s%8=7 := by omega
    rcases h with h|h|h|h <;> simp [Nat.pow_mod,h]
  have hm8 : m%8=3 := by
    have h := congrArg (fun n : ℕ => n%8) hsq
    simpa only [Nat.mul_mod,hs8,one_mul,Nat.mod_mod] using (show (s^2*m)%8=3 by rw [hsq]; omega)
  obtain ⟨Q,b,c,hQ,hdiv,hpr,he⟩ := exists_aux_three m hm8
  obtain ⟨x,y,z,hw⟩ := three_squares_core m Q b c (by omega) hQ hm hdiv hpr he
  exact ⟨s*x,s*y,s*z,by rw [←hsq,←hw]; ring⟩



set_option maxHeartbeats 12000000 in
theorem rot33 (x y z : ℤ) (hz : 0 ≤ z) (hyz : z ≤ y) (hxy : y ≤ x)
    (hx : x%2=1) (hy : y%2=1) (hw : z%2=1)
    (hp : x%3≠0 ∨ y%3≠0 ∨ z%3≠0) :
    ∃ u v w : ℤ, 0≤u ∧ 0≤v ∧ 0≤w ∧ u%6=5 ∧ v%6=5 ∧ w%6=5 ∧
      u^2+v^2+w^2=1089*(x^2+y^2+z^2) := by
  have odd (a : ℤ) (ha : a%2=1) : a%6=1 ∨ a%6=3 ∨ a%6=5 := by omega
  rcases odd x hx with r₁|r₁|r₁ <;> rcases odd y hy with r₂|r₂|r₂ <;>
    rcases odd z hw with r₃|r₃|r₃
  · by_cases hs4 : 0 ≤ (-1)*x + 1*y + 2*z
    · refine ⟨(-1)*x + 32*y - (8)*z, 8*x + 8*y + 31*z, 32*x - (1)*y - (8)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨7*x + 32*y - (4)*z, 16*x - (7)*y - (28)*z, 28*x - (4)*y + 17*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 4*y + 32*z, 16*x + 28*y - (7)*z, 28*x - (17)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 32*y + 4*z, 16*x - (7)*y + 28*z, 28*x - (4)*y - (17)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 32*y + 4*z, 16*x - (7)*y + 28*z, 28*x - (4)*y - (17)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ 1*x - (2)*y + 1*z
    · refine ⟨17*x + 20*y + 20*z, 20*x - (25)*y + 8*z, 20*x + 8*y - (25)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨(-1)*x + 32*y - (8)*z, 8*x + 8*y + 31*z, 32*x - (1)*y - (8)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 4*y + 32*z, 16*x + 28*y - (7)*z, 28*x - (17)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 4*y + 32*z, 16*x + 28*y - (7)*z, 28*x - (17)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 32*y + 4*z, 16*x - (7)*y + 28*z, 28*x - (4)*y - (17)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ (-1)*x + 1*y + 3*z
    · refine ⟨(-1)*x + 32*y - (8)*z, 8*x + 8*y + 31*z, 32*x - (1)*y - (8)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨7*x + 4*y - (32)*z, 16*x + 28*y + 7*z, 28*x - (17)*y + 4*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ (-1)*x + 1*y + 3*z
    · refine ⟨(-11)*x + 22*y + 22*z, 22*x - (11)*y + 22*z, 22*x + 22*y - (11)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨7*x + 4*y - (32)*z, 16*x + 28*y + 7*z, 28*x - (17)*y + 4*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 32*y + 4*z, 16*x - (7)*y + 28*z, 28*x - (4)*y - (17)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 4*y + 32*z, 16*x + 28*y - (7)*z, 28*x - (17)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 4*y + 32*z, 16*x + 28*y - (7)*z, 28*x - (17)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · omega
  · refine ⟨7*x + 32*y + 4*z, 16*x - (7)*y + 28*z, 28*x - (4)*y - (17)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 32*y + 4*z, 16*x - (7)*y + 28*z, 28*x - (4)*y - (17)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 4*y + 32*z, 16*x + 28*y - (7)*z, 28*x - (17)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ (-1)*x + 1*y + 2*z
    · by_cases hs6 : 0 ≤ 1*x + 1*y - (4)*z
      · refine ⟨(-1)*x + 32*y + 8*z, 8*x + 8*y - (31)*z, 32*x - (1)*y + 8*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
      · refine ⟨(-8)*x + 32*y - (1)*z, (-8)*x - (1)*y + 32*z, 31*x + 8*y + 8*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨7*x + 32*y - (4)*z, 16*x - (7)*y - (28)*z, 28*x - (4)*y + 17*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 4*y + 32*z, 16*x + 28*y - (7)*z, 28*x - (17)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ 1*y - (3)*z
    · by_cases hs6 : 0 ≤ 1*x - (2)*y + 3*z
      · refine ⟨17*x - (20)*y + 20*z, 20*x - (8)*y - (25)*z, 20*x + 25*y + 8*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
      · refine ⟨(-4)*x + 28*y - (17)*z, (-7)*x + 16*y + 28*z, 32*x + 7*y + 4*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · by_cases hs6 : 0 ≤ (-2)*x + 1*y + 3*z
      · refine ⟨(-1)*x - (8)*y + 32*z, 8*x + 31*y + 8*z, 32*x - (8)*y - (1)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
      · refine ⟨17*x - (20)*y + 20*z, 20*x - (8)*y - (25)*z, 20*x + 25*y + 8*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ (-1)*x + 1*y + 2*z
    · refine ⟨(-1)*x + 32*y - (8)*z, 8*x + 8*y + 31*z, 32*x - (1)*y - (8)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨7*x + 32*y - (4)*z, 16*x - (7)*y - (28)*z, 28*x - (4)*y + 17*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ (-1)*x + 1*y + 1*z
    · refine ⟨(-1)*x + 32*y - (8)*z, 8*x + 8*y + 31*z, 32*x - (1)*y - (8)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · by_cases hs6 : 0 ≤ 1*x - (2)*y
      · refine ⟨17*x + 20*y - (20)*z, 20*x - (25)*y - (8)*z, 20*x + 8*y + 25*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
      · refine ⟨(-1)*x + 32*y - (8)*z, 8*x + 8*y + 31*z, 32*x - (1)*y - (8)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 4*y + 32*z, 16*x + 28*y - (7)*z, 28*x - (17)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ 1*y - (3)*z
    · by_cases hs6 : 0 ≤ 1*x - (2)*y + 3*z
      · refine ⟨17*x - (20)*y + 20*z, 20*x - (8)*y - (25)*z, 20*x + 25*y + 8*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
      · refine ⟨(-1)*x + 32*y + 8*z, 8*x + 8*y - (31)*z, 32*x - (1)*y + 8*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · by_cases hs6 : 0 ≤ (-2)*x + 1*y + 3*z
      · refine ⟨(-1)*x - (8)*y + 32*z, 8*x + 31*y + 8*z, 32*x - (8)*y - (1)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
      · refine ⟨17*x - (20)*y + 20*z, 20*x - (8)*y - (25)*z, 20*x + 25*y + 8*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ (-1)*x + 1*y + 2*z
    · refine ⟨(-11)*x + 22*y + 22*z, 22*x - (11)*y + 22*z, 22*x + 22*y - (11)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨7*x + 32*y - (4)*z, 16*x - (7)*y - (28)*z, 28*x - (4)*y + 17*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ 1*x - (2)*y + 1*z
    · refine ⟨17*x + 20*y + 20*z, 20*x - (25)*y + 8*z, 20*x + 8*y - (25)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨(-1)*x + 32*y - (8)*z, 8*x + 8*y + 31*z, 32*x - (1)*y - (8)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨7*x + 4*y + 32*z, 16*x + 28*y - (7)*z, 28*x - (17)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring

set_option maxHeartbeats 12000000 in
theorem rot45 (x y z : ℤ) (hz : 0 ≤ z) (hyz : z ≤ y) (hxy : y ≤ x)
    (hx : x%2=1) (hy : y%2=1) (hw : z%2=1)
    (hp : x%3≠0 ∨ y%3≠0 ∨ z%3≠0) :
    ∃ u v w : ℤ, 0≤u ∧ 0≤v ∧ 0≤w ∧ u%6=5 ∧ v%6=5 ∧ w%6=5 ∧
      u^2+v^2+w^2=2025*(x^2+y^2+z^2) := by
  have odd (a : ℤ) (ha : a%2=1) : a%6=1 ∨ a%6=3 ∨ a%6=5 := by omega
  rcases odd x hx with r₁|r₁|r₁ <;> rcases odd y hy with r₂|r₂|r₂ <;>
    rcases odd z hw with r₃|r₃|r₃
  · refine ⟨20*x + 20*y - (35)*z, 20*x + 29*y + 28*z, 35*x - (28)*y + 4*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨13*x + 16*y + 40*z, 16*x + 37*y - (20)*z, 40*x - (20)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 40*y - (20)*z, 8*x + 19*y + 40*z, 44*x - (8)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨13*x + 16*y + 40*z, 16*x + 37*y - (20)*z, 40*x - (20)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 40*y - (20)*z, 8*x + 19*y + 40*z, 44*x - (8)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ 1*y - (2)*z
    · refine ⟨13*x + 16*y - (40)*z, 16*x + 37*y + 20*z, 40*x - (20)*y + 5*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · by_cases hs6 : 0 ≤ (-1)*x + 2*z
      · refine ⟨(-5)*x - (8)*y + 44*z, (-20)*x + 40*y + 5*z, 40*x + 19*y + 8*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
      · refine ⟨13*x + 16*y - (40)*z, 16*x + 37*y + 20*z, 40*x - (20)*y + 5*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 40*y - (20)*z, 8*x + 19*y + 40*z, 44*x - (8)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ (-1)*x + 1*y + 1*z
    · refine ⟨(-8)*x + 44*y - (5)*z, 19*x + 8*y + 40*z, 40*x + 5*y - (20)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · by_cases hs6 : 0 ≤ 1*x - (4)*y + 2*z
      · refine ⟨13*x - (40)*y + 16*z, 16*x + 20*y + 37*z, 40*x + 5*y - (20)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
      · refine ⟨(-8)*x + 44*y + 5*z, 19*x + 8*y - (40)*z, 40*x + 5*y + 20*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨13*x + 16*y + 40*z, 16*x + 37*y - (20)*z, 40*x - (20)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 40*y - (20)*z, 8*x + 19*y + 40*z, 44*x - (8)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨20*x + 20*y - (35)*z, 20*x + 29*y + 28*z, 35*x - (28)*y + 4*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ 1*y - (2)*z
    · refine ⟨5*x + 40*y + 20*z, 8*x + 19*y - (40)*z, 44*x - (8)*y + 5*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · by_cases hs6 : 0 ≤ (-1)*x + 2*z
      · refine ⟨(-5)*x - (8)*y + 44*z, (-20)*x + 40*y + 5*z, 40*x + 19*y + 8*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
      · refine ⟨13*x + 16*y - (40)*z, 16*x + 37*y + 20*z, 40*x - (20)*y + 5*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨20*x + 20*y + 35*z, 20*x + 29*y - (28)*z, 35*x - (28)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · omega
  · refine ⟨5*x + 40*y - (20)*z, 8*x + 19*y + 40*z, 44*x - (8)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨20*x + 20*y - (35)*z, 20*x + 29*y + 28*z, 35*x - (28)*y + 4*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 40*y - (20)*z, 8*x + 19*y + 40*z, 44*x - (8)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨20*x + 20*y + 35*z, 20*x + 29*y - (28)*z, 35*x - (28)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨20*x + 20*y + 35*z, 20*x + 29*y - (28)*z, 35*x - (28)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 40*y - (20)*z, 8*x + 19*y + 40*z, 44*x - (8)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨13*x + 16*y + 40*z, 16*x + 37*y - (20)*z, 40*x - (20)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 40*y - (20)*z, 8*x + 19*y + 40*z, 44*x - (8)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨13*x + 16*y + 40*z, 16*x + 37*y - (20)*z, 40*x - (20)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨20*x + 20*y + 35*z, 20*x + 29*y - (28)*z, 35*x - (28)*y - (4)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨13*x + 16*y + 40*z, 16*x + 37*y - (20)*z, 40*x - (20)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨20*x + 20*y - (35)*z, 20*x + 29*y + 28*z, 35*x - (28)*y + 4*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 40*y - (20)*z, 8*x + 19*y + 40*z, 44*x - (8)*y - (5)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring

set_option maxHeartbeats 12000000 in
theorem rot63 (x y z : ℤ) (hz : 0 ≤ z) (hyz : z ≤ y) (hxy : y ≤ x)
    (hx : x%2=1) (hy : y%2=1) (hw : z%2=1)
    (hp : x%3≠0 ∨ y%3≠0 ∨ z%3≠0) :
    ∃ u v w : ℤ, 0≤u ∧ 0≤v ∧ 0≤w ∧ u%6=5 ∧ v%6=5 ∧ w%6=5 ∧
      u^2+v^2+w^2=3969*(x^2+y^2+z^2) := by
  have odd (a : ℤ) (ha : a%2=1) : a%6=1 ∨ a%6=3 ∨ a%6=5 := by omega
  rcases odd x hx with r₁|r₁|r₁ <;> rcases odd y hy with r₂|r₂|r₂ <;>
    rcases odd z hw with r₃|r₃|r₃
  · refine ⟨2*x + 22*y + 59*z, 11*x + 58*y - (22)*z, 62*x - (11)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ (-1)*x + 1*y + 1*z
    · refine ⟨(-2)*x + 34*y + 53*z, 43*x - (38)*y + 26*z, 46*x + 37*y - (22)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · by_cases hs6 : 0 ≤ 1*x - (2)*y
      · refine ⟨22*x - (26)*y + 53*z, 37*x - (38)*y - (34)*z, 46*x + 43*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
      · refine ⟨(-2)*x + 34*y + 53*z, 43*x - (38)*y + 26*z, 46*x + 37*y - (22)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 62*y - (10)*z, 38*x + 5*y + 50*z, 50*x - (10)*y - (37)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ (-1)*x + 1*y + 1*z
    · refine ⟨(-2)*x + 53*y + 34*z, 43*x + 26*y - (38)*z, 46*x - (22)*y + 37*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨22*x + 26*y - (53)*z, 37*x + 38*y + 34*z, 46*x - (43)*y - (2)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨2*x + 22*y + 59*z, 11*x + 58*y - (22)*z, 62*x - (11)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨22*x + 26*y + 53*z, 37*x + 38*y - (34)*z, 46*x - (43)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 62*y - (10)*z, 38*x + 5*y + 50*z, 50*x - (10)*y - (37)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨22*x + 26*y + 53*z, 37*x + 38*y - (34)*z, 46*x - (43)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨2*x + 22*y + 59*z, 11*x + 58*y - (22)*z, 62*x - (11)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ (-1)*x + 1*y + 1*z
    · refine ⟨(-22)*x + 46*y + 37*z, 26*x + 43*y - (38)*z, 53*x - (2)*y + 34*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · by_cases hs6 : 0 ≤ 1*x - (2)*y
      · refine ⟨28*x - (56)*y + 7*z, 28*x + 7*y - (56)*z, 49*x + 28*y + 28*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
      · refine ⟨(-22)*x + 46*y + 37*z, 26*x + 43*y - (38)*z, 53*x - (2)*y + 34*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 62*y - (10)*z, 38*x + 5*y + 50*z, 50*x - (10)*y - (37)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨2*x + 22*y + 59*z, 11*x + 58*y - (22)*z, 62*x - (11)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨2*x + 22*y + 59*z, 11*x + 58*y - (22)*z, 62*x - (11)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · omega
  · by_cases hs4 : 0 ≤ 1*y - (2)*z
    · refine ⟨5*x + 62*y + 10*z, 38*x + 5*y - (50)*z, 50*x - (10)*y + 37*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨2*x + 59*y + 22*z, 11*x - (22)*y + 58*z, 62*x + 2*y - (11)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ 1*y - (2)*z
    · refine ⟨5*x + 62*y + 10*z, 38*x + 5*y - (50)*z, 50*x - (10)*y + 37*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨2*x + 59*y + 22*z, 11*x - (22)*y + 58*z, 62*x + 2*y - (11)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨2*x + 22*y + 59*z, 11*x + 58*y - (22)*z, 62*x - (11)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 62*y - (10)*z, 38*x + 5*y + 50*z, 50*x - (10)*y - (37)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 62*y - (10)*z, 38*x + 5*y + 50*z, 50*x - (10)*y - (37)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨2*x + 22*y + 59*z, 11*x + 58*y - (22)*z, 62*x - (11)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨22*x + 26*y + 53*z, 37*x + 38*y - (34)*z, 46*x - (43)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ 1*y - (2)*z
    · refine ⟨5*x + 62*y + 10*z, 38*x + 5*y - (50)*z, 50*x - (10)*y + 37*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨2*x + 59*y + 22*z, 11*x - (22)*y + 58*z, 62*x + 2*y - (11)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨22*x + 26*y + 53*z, 37*x + 38*y - (34)*z, 46*x - (43)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨2*x + 22*y + 59*z, 11*x + 58*y - (22)*z, 62*x - (11)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨2*x + 22*y + 59*z, 11*x + 58*y - (22)*z, 62*x - (11)*y + 2*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · refine ⟨5*x + 62*y - (10)*z, 38*x + 5*y + 50*z, 50*x - (10)*y - (37)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
  · by_cases hs4 : 0 ≤ (-1)*x + 1*y + 1*z
    · refine ⟨(-2)*x + 53*y + 34*z, 43*x + 26*y - (38)*z, 46*x - (22)*y + 37*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring
    · refine ⟨22*x + 26*y - (53)*z, 37*x + 38*y + 34*z, 46*x - (43)*y - (2)*z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | ring

lemma ordered (k : ℕ) : ∃ x y z : ℤ, 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧
    x%2=1 ∧ y%2=1 ∧ z%2=1 ∧ (x%3≠0 ∨ y%3≠0 ∨ z%3≠0) ∧
    x^2+y^2+z^2=8*(k:ℤ)+3 := by
  obtain ⟨a,b,c,habc⟩ := squares8 k
  obtain ⟨u,v,w,prim,hs⟩ := primitive_three (8*k+3) (by omega)
    ⟨a,b,c,by exact_mod_cast habc⟩
  push_cast at hs
  have hp : |u|%3≠0 ∨ |v|%3≠0 ∨ |w|%3≠0 := by
    have h (t : ℤ) (ht : t%3≠0) : |t|%3≠0 := by
      by_cases h0 : 0 ≤ t
      · rw [abs_of_nonneg h0]; exact ht
      · rw [abs_of_neg (by omega : t < 0)]; omega
    exact prim.imp (h u) (Or.imp (h v) (h w))
  have hsq : |u|^2+|v|^2+|w|^2=8*(k:ℤ)+3 := by simpa only [sq_abs] using hs
  have odds : |u|%2=1 ∧ |v|%2=1 ∧ |w|%2=1 := by
    rcases mod_eight |u| with hu|hu|hu <;> rcases mod_eight |v| with hv|hv|hv <;>
      rcases mod_eight |w| with hw|hw|hw <;> omega
  have hu := abs_nonneg u
  have hv := abs_nonneg v
  have hw := abs_nonneg w
  rcases le_total |u| |v| with h|h <;> rcases le_total |u| |w| with g|g <;>
    rcases le_total |v| |w| with j|j
  all_goals first
    | exact ⟨|u|,|v|,|w|,hw,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    | exact ⟨|u|,|w|,|v|,hv,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    | exact ⟨|v|,|u|,|w|,hw,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    | exact ⟨|v|,|w|,|u|,hu,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    | exact ⟨|w|,|u|,|v|,hv,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    | exact ⟨|w|,|v|,|u|,hu,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem transfer (N k s : ℕ)
    (scale : ∀ x y z : ℤ, 0 ≤ z → z ≤ y → y ≤ x →
      x%2=1 → y%2=1 → z%2=1 → (x%3≠0 ∨ y%3≠0 ∨ z%3≠0) →
      ∃ u v w : ℤ, 0≤u ∧ 0≤v ∧ 0≤w ∧ u%6=5 ∧ v%6=5 ∧ w%6=5 ∧
        u^2+v^2+w^2=(s:ℤ)*(x^2+y^2+z^2))
    (h : 24*N+3=s*(8*k+3)) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ N=OMA.S_oeis_a136117.pentagonal a+OMA.S_oeis_a136117.pentagonal b+OMA.S_oeis_a136117.pentagonal c := by
  obtain ⟨x,y,z,hz,hyz,hxy,ox,oy,oz,hp,e⟩ := ordered k
  obtain ⟨u,v,w,hu,hv,hw,ru,rv,rw',he⟩ := scale x y z hz hyz hxy ox oy oz hp
  apply from_squares hu hv hw ru rv rw'
  rw [he,e]
  exact_mod_cast h.symm

theorem three_progressions (N : ℕ) (h : N%363=136 ∨ N%675=253 ∨ N%1323=496) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ N=OMA.S_oeis_a136117.pentagonal a+OMA.S_oeis_a136117.pentagonal b+OMA.S_oeis_a136117.pentagonal c := by
  rcases h with h|h|h
  · exact transfer N (N/363) 1089 rot33 (by omega)
  · exact transfer N (N/675) 2025 rot45 (by omega)
  · exact transfer N (N/1323) 3969 rot63 (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a136117_R1_H2_R1.H2 := by
  intro low high N hN h3 h625 _ h1681 h6561
  by_cases h : N%363=136 ∨ N%675=253 ∨ N%1323=496
  · obtain ⟨a,b,c,_,_,_,he⟩ := three_progressions N h
    exact ⟨a,b,c,he⟩
  · by_cases h9 : N%9=1
    · exact high N hN h9 h625 h1681 h6561 (by omega) (by omega) (by omega)
    · exact low N hN h3 h9 h625 h1681 (by omega) (by omega) (by omega)

end OMA.R_oeis_a136117_R1_H2_R1_H2_R1
