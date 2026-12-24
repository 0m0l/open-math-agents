import OMAStatements.S_oeis_a224241
import Mathlib

/-!
# A cubic exclusion for the forward XOR problem

The finite witness test below includes a sharp first-XOR restriction, an
upper bound on the power of two dividing k and two signed lattice constraints.
For the necessity of the restrictions see the equivalence in main.
H4 remains open. The key point in H3 is that the two root squares lie in
different blocks of length B^3, even in the closest possible case.
-/

namespace OMA.R_oeis_a224241_R2

private theorem sameBlock {u v R r : ℕ} (p : ∃ s : ℕ, R = 2^s)
    (hu : r*R ≤ u) (hu' : u < (r+1)*R)
    (hv : r*R ≤ v) (hv' : v < (r+1)*R) : u ^^^ v < R := by
  obtain ⟨s,rfl⟩ := p
  have h : (u ^^^ v) / 2^s = 0 := by
    rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt_le hu hu',
      Nat.div_eq_of_lt_le hv hv',Nat.xor_self]
  exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^s)).mp
    (by omega : (u ^^^ v) / 2^s < 1) |>.trans_le (by simp)

private theorem crossBlock {u v P : ℕ} (pow : ∃ s : ℕ, P = 2^s)
    (huv : u ≤ v) (high : P ≤ u ^^^ v) :
    (u/P+1)*P ≤ v := by
  have he : u/P*P ≤ u := Nat.div_mul_le_self u P
  have ht : u < (u/P+1)*P := by
    have hp : 0 < P := by obtain ⟨s,rfl⟩ := pow; positivity
    rw [add_mul,one_mul,mul_comm (u/P)]
    have := Nat.mod_add_div u P
    have := Nat.mod_lt u hp
    omega
  by_contra! h
  exact (not_lt.mpr high) (sameBlock pow he ht (he.trans huv) h)

/-- The family from A224242 is excluded by the second forward XOR. -/
def H1 : Prop :=
  ∀ B q x y : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 →
    (B*q)^2 ^^^ (B*q+1)^2 = x^2 → (B*q)^2 ^^^ (B*q+2)^2 = y^2 →
    B^3 ≤ x^2

/-- Root coefficients have strongly constrained difference and sum. -/
def H2 : Prop :=
  ∀ B q x y : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 →
    (B*q)^2 ^^^ (B*q+1)^2 = x^2 → (B*q)^2 ^^^ (B*q+2)^2 = y^2 →
    ∃ a b : ℤ, (x:ℤ)^2 = (1+B*a)^2 ∧ (y:ℤ)^2 = (2+B*b)^2 ∧
      (∃ d : ℤ, 4*(b-a) = B*(2*d+1)) ∧ ∃ t : ℤ, a+b=2*(2*t+1)

/-- Block separation for the constrained lattice of root coefficients. -/
def H3 : Prop :=
  ∀ (B x y : ℕ) (a b : ℤ), 64 ∣ B → 64 ≤ B →
    (x:ℤ)^2 = (1+B*a)^2 → (y:ℤ)^2 = (2+B*b)^2 →
    (∃ d : ℤ, 4*(b-a) = B*(2*d+1)) → (∃ t : ℤ, a+b=2*(2*t+1)) →
    x^2 / (B^3) ≠ y^2 / (B^3)

/-- The remaining restricted search problem. -/
def H4 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N < k ∧ ∃ x y : ℕ, k^2 ^^^ (k+1)^2 = x^2 ∧ k^2 ^^^ (k+2)^2 = y^2 ∧
      ∀ B q : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 → k=B*q →
        B^3 ≤ x^2 ∧ B^3 < 4*(k+1) ∧ ∃ a b : ℤ, (x:ℤ)^2 = (1+B*a)^2 ∧ (y:ℤ)^2 = (2+B*b)^2 ∧
      (∃ d : ℤ, 4*(b-a) = B*(2*d+1)) ∧ ∃ t : ℤ, a+b=2*(2*t+1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a224241.main := by
  intro low liftRoots separate
  have equivalence : (type_of% @OMA.S_oeis_a224241.main) ↔ H4 := by
    constructor
    · intro solution N
      obtain ⟨k,⟨⟨x,hx⟩,⟨y,hy⟩⟩,hk⟩ := Set.infinite_iff_exists_gt.mp solution N
      rw [← sq] at hx hy
      refine ⟨k,hk,x,y,hx,hy,?_⟩
      intro B q pow hb hq eq
      subst k
      have large := low B q x y pow hb hq hx hy
      have lattice := liftRoots B q x y pow hb hq hx hy
      refine ⟨large,?_,lattice⟩
      obtain ⟨a,b,e,f,d,t⟩ := lattice
      obtain ⟨s,hs⟩ := pow
      have dvd : 64 ∣ B := by
        have le : 6 ≤ s := by
          by_contra! h
          have := Nat.pow_le_pow_right (n:=2) (by decide) (show s ≤ 5 by omega)
          omega
        rw [hs]
        exact pow_dvd_pow 2 le
      apply lt_of_not_ge
      intro small
      have ps : B^3=2^(s*3) := by rw [hs,pow_mul]
      let k := B*q
      let m := k^2/(B^3)
      have he : m*B^3 ≤ k^2 := Nat.div_mul_le_self _ _
      have top : (m+1)*B^3 ≤ (k+1)^2 :=
        crossBlock ⟨s*3,ps⟩ (Nat.pow_le_pow_left (by omega : k ≤ k+1) _)
          (by change B^3 ≤ (B*q)^2 ^^^ (B*q+1)^2; rwa [hx])
      change 4*(k+1) ≤ B^3 at small
      have next : (k+2)^2 < (m+1+1)*B^3 := by
        have ht : k^2 < (m+1)*B^3 := by
          have hp : 0 < B^3 := by positivity
          have := Nat.mod_add_div (k^2) (B^3)
          have := Nat.mod_lt (k^2) hp
          unfold m
          rw [add_mul,one_mul,mul_comm (k^2/B^3)]
          omega
        linarith
      have de : (k+1)^2 / (B^3) = (k+2)^2 / (B^3) :=
        (Nat.div_eq_of_lt_le top (by linarith : (k+1)^2 < (m+1+1)*B^3)).trans
          (Nat.div_eq_of_lt_le (by linarith : (m+1)*B^3 ≤ (k+2)^2) next).symm
      apply separate B x y a b dvd hb e f d t
      rw [← hx,← hy,ps,Nat.xor_div_two_pow,Nat.xor_div_two_pow,← ps]
      rw [show (B*q+1)^2 / (B^3) = (B*q+2)^2 / (B^3) from de]
    · intro search
      rw [Set.infinite_iff_exists_gt]
      intro N
      obtain ⟨k,hk,x,y,hx,hy,_⟩ := search N
      exact ⟨k,⟨⟨x,by rw [hx,sq]⟩,⟨y,by rw [hy,sq]⟩⟩,hk⟩
  exact equivalence.mpr

end OMA.R_oeis_a224241_R2
