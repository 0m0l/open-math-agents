import OMAReductions.R_mo_330240_R1

-- Credit: @a458312
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7b0b1652a757c84012c38a01e88ee5ecf22d855/reductions/mo-330240.R1.H1.R2.lean
-- The binary step identities are due to @1-13rm0d and @RGerhardt-Pressmind.
-- This reduction avoids every exponent 2 mod 4 in the hypotheses.
-- The four families together use 14 out of 64 exponent classes.
-- First recover residue 1 by the even part operator and 4n+5.
-- After this, fourth powers can be transported by 4n+3,4n+4,
-- which supply the remaining classes 0,3. Now 4n+2 can be lifted.

namespace OMA.R_mo_330240_R1_H2_R2
open Polynomial OMA.S_mo_330240

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/602a359277cbea9e8b1535fa5bc31043dcda33dc/reductions/mo-330240.R1.lean
private lemma two_zero : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2

-- In characteristic two, the cross terms cancel when the step is doubled.
private lemma double_step (f : ℕ → (ZMod 2)[X]) (u v w : (ZMod 2)[X])
    (h : ∀ n, f (n+4) = u*f n + v*f (n+1) + w*f (n+2)) (n : ℕ) :
    f (n+8) = u^2*f n + v^2*f (n+2) + w^2*f (n+4) := by
  calc
    f (n+8) = u * f (n+4) + v * f (n+5) + w * f (n+6) := h (n+4)
    _ = _ := by
      conv_lhs =>
        rw [h n, h (n+1), h (n+2)]
      ring_nf
      simp [two_zero]

private lemma leap8 (n : ℕ) :
    A (n+8) = X^8*A n + X^4*A (n+2) + X^2*A (n+4) := by
  have h := double_step A (X^4) (X^2) X (fun _ => rfl) n
  simpa only [← pow_mul] using h

-- Decimation at the even indices, before completing the square.
private lemma even_step (n : ℕ) :
    A (2*n) = A (n+1)^2 + (X^2+X)*A n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => norm_num [A] <;> ring_nf <;> grind only [two_zero]
    | n+4 =>
      have h := leap8 (2*n)
      rw [show 2*n+2=2*(n+1) by omega, show 2*n+4=2*(n+2) by omega,
        show 2*n+8=2*(n+4) by omega] at h
      rw [h, ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega),
        show n+4+1=(n+1)+4 by omega, show A (n+1+4) = X^4*A (n+1) + X^2*A (n+1+1) + X*A (n+1+2) by rfl,
        show A (n+4) = X^4*A n + X^2*A (n+1) + X*A (n+2) by rfl]
      simp only [add_pow_char, mul_pow]
      ring

-- The odd subsequence obeys the same doubled recurrence as the even one.
private lemma odd_step (n : ℕ) :
    A (2*n+1) = X * A (n+1)^2 + X^3 * A n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => norm_num [A] <;> ring_nf <;> grind only [two_zero]
    | n+4 =>
      have h := leap8 (2*n+1)
      rw [show 2*n+1+2=2*(n+1)+1 by omega,
        show 2*n+1+4=2*(n+2)+1 by omega,
        show 2*n+1+8=2*(n+4)+1 by omega] at h
      rw [h, ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega),
        show n+4+1=(n+1)+4 by omega,
        show A (n+1+4) = X^4*A (n+1) + X^2*A (n+1+1) + X*A (n+1+2) by rfl,
        show A (n+4) = X^4*A n + X^2*A (n+1) + X*A (n+2) by rfl]
      simp only [add_pow_char, mul_pow]
      ring

private lemma A_even (n : ℕ) : A (2*n) = (A (n+1) + X * A n) ^ 2 + X * A n ^ 2 := by
  rw [even_step, add_pow_char, mul_pow]
  ring

private lemma A_odd (n : ℕ) : A (2*n+1) = X * (A (n+1) + X * A n) ^ 2 := by
  rw [odd_step, add_pow_char, mul_pow]
  ring

private lemma Q_even (n : ℕ) : (A ((2*n)+1) + X * A (2*n)) = (X * A n)^2 := by
  rw [odd_step, even_step]
  ring_nf
  simp [two_zero]

private lemma Q_odd (n : ℕ) : (A ((2*n+1)+1) + X * A (2*n+1)) =
    ((A ((n+1)+1) + X * A (n+1)) + X * (A (n+1) + X * A n))^2 + X * A (n+1)^2 := by
  rw [show 2*n+1+1=2*(n+1) by omega,A_even,A_odd]
  simp only [add_pow_char,mul_pow]
  ring

private lemma sq_odd (p : (ZMod 2)[X]) (k : ℕ) : (p^2).coeff (2*k+1) = 0 := by
  rw [← ZMod.expand_card, coeff_expand (by decide : 0 < 2), if_neg (by omega)]

private lemma Xsq_even (p : (ZMod 2)[X]) (k : ℕ) : (X * p^2).coeff (2*k) = 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [show 2*(k+1)=2*k+1+1 by omega, coeff_X_mul,sq_odd]

/-- All four families omit exponent 2 modulo 4. -/
def H1 : Prop := ∀ j : ℕ, (X : (ZMod 2)[X])^(16*j+12) ∈ Submodule.span (ZMod 2) (Set.range A)
def H2 : Prop := ∀ j : ℕ, j%4 ≠ 3 → (X : (ZMod 2)[X])^(16*j) ∈ Submodule.span (ZMod 2) (Set.range A)
def H3 : Prop := ∀ j : ℕ, j%4 ≠ 3 → (X : (ZMod 2)[X])^(16*j+4) ∈ Submodule.span (ZMod 2) (Set.range A)
def H4 : Prop := ∀ j : ℕ, (X : (ZMod 2)[X])^(16*j+11) ∈ Submodule.span (ZMod 2) (Set.range A)

lemma vanish (p : (ZMod 2)[X]) : p + p = 0 := by
  rw [← two_mul,two_zero,zero_mul]

lemma gen (i : ℕ) : A i ∈ Submodule.span (ZMod 2) (Set.range A) := Submodule.subset_span (Set.mem_range_self _)

lemma cancel {p q : (ZMod 2)[X]} (h : p+q ∈ Submodule.span (ZMod 2) (Set.range A))
    (hp : p ∈ Submodule.span (ZMod 2) (Set.range A)) : q ∈ Submodule.span (ZMod 2) (Set.range A) := by
  have hh := Submodule.add_mem _ hp h
  rw [← add_assoc,vanish,zero_add] at hh
  exact hh

lemma transport {r : ℕ} (h : ∀ i, X^r * (A i)^4 ∈ Submodule.span (ZMod 2) (Set.range A))
    (p : (ZMod 2)[X]) (hp : p ∈ Submodule.span (ZMod 2) (Set.range A)) :
    X^r * p^4 ∈ Submodule.span (ZMod 2) (Set.range A) := by
  induction hp using Submodule.span_induction with
  | mem p e =>
    obtain ⟨i,rfl⟩ := e
    exact h i
  | zero => simp
  | add p q _ _ a b =>
    rw [show (p+q)^4 = p^4+q^4 by
      simp only [show 4=2*2 by rfl, pow_mul, add_pow_char],mul_add]
    exact Submodule.add_mem _ a b
  | smul c p _ e =>
    have : c = 0 ∨ c = 1 := by revert c; decide
    rcases this with rfl | rfl
    · simp
    · simpa only [one_smul] using e

lemma all_powers {r : ℕ} (h : ∀ j : ℕ, (X : (ZMod 2)[X])^(4*j+r) ∈ Submodule.span (ZMod 2) (Set.range A))
    (p : (ZMod 2)[X]) : X^r * p^4 ∈ Submodule.span (ZMod 2) (Set.range A) := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    rw [show (p+q)^4 = p^4+q^4 by
      simp only [show 4=2*2 by rfl, pow_mul, add_pow_char],mul_add]
    exact Submodule.add_mem _ a b
  | monomial n c =>
    have : c = 0 ∨ c = 1 := by revert c; decide
    rcases this with rfl | rfl
    · simp
    · rw [← C_mul_X_pow_eq_monomial,map_one,one_mul,← pow_mul,← pow_add]
      exact (show 4*n+r=r+n*4 by omega) ▸ h n

-- Extract the even terms and multiply by X. On rows this takes A(2n) to
-- A(2n+1), and annihilates each odd row.
lemma even_shift (p : (ZMod 2)[X]) (hp : p ∈ Submodule.span (ZMod 2) (Set.range A)) :
    X * (contract 2 p)^2 ∈ Submodule.span (ZMod 2) (Set.range A) := by
  have sq (f : (ZMod 2)[X]) : contract 2 (f^2) = f := by
    rw [← ZMod.expand_card, contract_expand 2 (by decide : 2 ≠ 0)]
  have odd (f : (ZMod 2)[X]) : contract 2 (X * f^2) = 0 := by
    ext k
    rw [coeff_contract (by decide : 2 ≠ 0),Nat.mul_comm,Xsq_even,coeff_zero]
  have z : contract 2 (0 : (ZMod 2)[X]) = 0 := by
    ext k
    rw [coeff_contract (by decide : 2 ≠ 0),coeff_zero,coeff_zero]
  induction hp using Submodule.span_induction with
  | mem p e =>
    obtain ⟨n,rfl⟩ := e
    by_cases hn : n%2=0
    · rw [show n=2*(n/2) by omega,A_even,contract_add (by decide : 2 ≠ 0),sq,odd,add_zero,
        ← A_odd]
      exact gen _
    · rw [show n=2*(n/2)+1 by omega,A_odd,odd]
      simp
  | zero => simp [z]
  | add p q _ _ a b =>
    rw [contract_add (by decide : 2 ≠ 0),add_pow_char,mul_add]
    exact Submodule.add_mem _ a b
  | smul c p _ e =>
    have : c = 0 ∨ c = 1 := by revert c; decide
    rcases this with rfl | rfl
    · simp [z]
    · simpa only [one_smul] using e

lemma shift_zero (j : ℕ) (h : (X:(ZMod 2)[X])^(4*j) ∈ Submodule.span (ZMod 2) (Set.range A)) :
    (X:(ZMod 2)[X])^(4*j+1) ∈ Submodule.span (ZMod 2) (Set.range A) := by
  have hh := even_shift _ h
  have he : (X:(ZMod 2)[X])^(4*j) = (X^(2*j))^2 := by rw [← pow_mul,show 4*j=2*j*2 by omega]
  have hh' (f : (ZMod 2)[X]) : contract 2 (f^2) = f := by
    rw [← ZMod.expand_card,contract_expand 2 (by decide : 2 ≠ 0)]
  rw [he,hh',← he,← pow_succ'] at hh
  exact hh

lemma five (p : (ZMod 2)[X]) (hp : p ∈ Submodule.span (ZMod 2) (Set.range A)) :
    X^5 * p^4 ∈ Submodule.span (ZMod 2) (Set.range A) := by
  refine transport (fun i => ?_) p hp
  have h := gen (2*(2*i)+1)
  rw [A_odd,Q_even] at h
  convert h using 1
  ring

lemma raise {r n : ℕ} (f : ∀ p : (ZMod 2)[X], p ∈ Submodule.span (ZMod 2) (Set.range A) →
      X^r * p^4 ∈ Submodule.span (ZMod 2) (Set.range A))
    (h : (X:(ZMod 2)[X])^n ∈ Submodule.span (ZMod 2) (Set.range A)) :
    (X:(ZMod 2)[X])^(4*n+r) ∈ Submodule.span (ZMod 2) (Set.range A) := by
  have z := f _ h
  rw [← pow_mul,← pow_add,show r+n*4=4*n+r by omega] at z
  exact z

-- Either 4j is supplied, or j-1 is supplied (or already known from
-- the smaller 1 mod 4 powers). This avoids the entire 8 mod 16 class.
lemma source (a : H1) (b : H2) (c : H3) (d : H4) (j : ℕ)
    (prev : ∀ i < j, (X:(ZMod 2)[X])^(4*i+1) ∈ Submodule.span (ZMod 2) (Set.range A)) :
    (X:(ZMod 2)[X])^(4*j) ∈ Submodule.span (ZMod 2) (Set.range A) ∨
      (∃ i : ℕ, j=i+1 ∧ (X:(ZMod 2)[X])^i ∈ Submodule.span (ZMod 2) (Set.range A)) := by
  by_cases h : j%4=3
  · left
    rw [show 4*j=16*(j/4)+12 by omega]
    exact a _
  by_cases t : j%4=2
  · exact Or.inr ⟨4*(j/4)+1,by omega,prev _ (by omega)⟩
  by_cases u : j/4%4=3
  · by_cases r : j%4=0
    · exact Or.inr ⟨16*(j/16)+11,by omega,d _⟩
    · exact Or.inr ⟨16*(j/16)+12,by omega,a _⟩
  left
  by_cases r : j%4=0
  · rw [show 4*j=16*(j/4) by omega]
    exact b _ u
  · rw [show 4*j=16*(j/4)+4 by omega]
    exact c _ u

lemma ones (a : H1) (b : H2) (c : H3) (d : H4) :
    ∀ j : ℕ, (X:(ZMod 2)[X])^(4*j+1) ∈ Submodule.span (ZMod 2) (Set.range A) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases source a b c d j ih with h | ⟨i,rfl,h⟩
    · exact shift_zero _ h
    · rw [show 4*(i+1)+1=4*i+5 by omega]
      exact raise five h

-- The unused coefficients q,p need no degree bound: whole residue
-- classes will be available when these identities are applied.
lemma fourth (n : ℕ) : ∃ q p : (ZMod 2)[X],
    A (4*n) = X*q^4 + X^3*A n^4 + X^4*A n^4 ∧
    A (4*n+2) = p^4 + X^3*q^4 + X^2*A (n+1)^4 ∧
    A (4*n+3) = X*p^4 + X^3*A (n+1)^4 := by
  let q := A (n+1) + X * A n
  let p := A (n+1+1) + X * A (n+1) + X * q
  refine ⟨q,p,?_,?_,?_⟩
  · rw [show 4*n=2*(2*n) by omega,A_even,Q_even,A_even]
    change ((X*A n)^2)^2 + X*(q^2 + X*A n^2)^2 = _
    rw [add_pow_char]
    ring
  · rw [show 4*n+2=2*(2*n+1) by omega,A_even,Q_odd,A_odd]
    change (p^2+X*A (n+1)^2)^2 + X*(X*q^2)^2 = _
    rw [add_pow_char]
    ring
  · rw [show 4*n+3=2*(2*n+1)+1 by omega,A_odd,Q_odd]
    change X*(p^2+X*A (n+1)^2)^2 = _
    rw [add_pow_char]
    ring

lemma three (one : ∀ j : ℕ, (X:(ZMod 2)[X])^(4*j+1) ∈ Submodule.span (ZMod 2) (Set.range A))
    (p : (ZMod 2)[X]) (hp : p ∈ Submodule.span (ZMod 2) (Set.range A)) :
    X^3*p^4 ∈ Submodule.span (ZMod 2) (Set.range A) := by
  refine transport (fun i => ?_) p hp
  cases i with
  | zero => simp [A]
  | succ n =>
    obtain ⟨_,u,_,_,e⟩ := fourth n
    have hu := gen (4*n+3)
    rw [e] at hu
    exact cancel hu (by simpa only [pow_one] using all_powers one u)

lemma four (one : ∀ j : ℕ, (X:(ZMod 2)[X])^(4*j+1) ∈ Submodule.span (ZMod 2) (Set.range A))
    (p : (ZMod 2)[X]) (hp : p ∈ Submodule.span (ZMod 2) (Set.range A)) :
    X^4*p^4 ∈ Submodule.span (ZMod 2) (Set.range A) := by
  refine transport (fun i => ?_) p hp
  obtain ⟨q,_,e,_,_⟩ := fourth i
  have hh := gen (4*i)
  rw [e] at hh
  apply cancel hh
  exact Submodule.add_mem _ (by simpa only [pow_one] using all_powers one q) (three one _ (gen i))

lemma zeros (a : H1) (b : H2) (c : H3) (d : H4) :
    ∀ j : ℕ, (X:(ZMod 2)[X])^(4*j) ∈ Submodule.span (ZMod 2) (Set.range A) := by
  intro j
  have h := ones a b c d
  rcases source a b c d j (fun i _ => h i) with h' | ⟨i,rfl,hi⟩
  · exact h'
  · rw [show 4*(i+1)=4*i+4 by omega]
    exact raise (four h) hi

lemma threes (zero : ∀ j : ℕ, (X:(ZMod 2)[X])^(4*j) ∈ Submodule.span (ZMod 2) (Set.range A))
    (one : ∀ j : ℕ, (X:(ZMod 2)[X])^(4*j+1) ∈ Submodule.span (ZMod 2) (Set.range A)) (d : H4) :
    ∀ j : ℕ, (X:(ZMod 2)[X])^(4*j+3) ∈ Submodule.span (ZMod 2) (Set.range A) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j%4=2
    · rw [show 4*j+3=16*(j/4)+11 by omega]
      exact d _
    apply raise (three one)
    by_cases u : j%4=0
    · rw [show j=4*(j/4) by omega]
      exact zero _
    by_cases t : j%4=1
    · rw [show j=4*(j/4)+1 by omega]
      exact one _
    simpa only [show 4*(j/4)+3=j by omega] using ih (j/4) (by omega)

lemma two (zero : ∀ j : ℕ, (X:(ZMod 2)[X])^(4*j) ∈ Submodule.span (ZMod 2) (Set.range A))
    (third : ∀ j : ℕ, (X:(ZMod 2)[X])^(4*j+3) ∈ Submodule.span (ZMod 2) (Set.range A))
    (p : (ZMod 2)[X]) (hp : p ∈ Submodule.span (ZMod 2) (Set.range A)) :
    X^2*p^4 ∈ Submodule.span (ZMod 2) (Set.range A) := by
  refine transport (fun i => ?_) p hp
  cases i with
  | zero => simp [A]
  | succ n =>
    obtain ⟨q,u,_,e,_⟩ := fourth n
    have hu := gen (4*n+2)
    rw [e] at hu
    apply cancel hu
    have z (j : ℕ) : (X:(ZMod 2)[X])^(4*j+0) ∈ Submodule.span (ZMod 2) (Set.range A) := zero j
    exact Submodule.add_mem _ (by simpa only [pow_zero, one_mul] using all_powers z u)
      (all_powers third q)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_330240_R1.H2 := by
  intro a b c d
  have zero := zeros a b c d
  have one := ones a b c d
  have third := threes zero one d
  have powers (j : ℕ) : (X:(ZMod 2)[X])^j ∈ Submodule.span (ZMod 2) (Set.range A) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases h : j%4=0
      · rw [show j=4*(j/4) by omega]
        exact zero _
      by_cases u : j%4=1
      · rw [show j=4*(j/4)+1 by omega]
        exact one _
      by_cases t : j%4=3
      · rw [show j=4*(j/4)+3 by omega]
        exact third _
      simpa only [show 4*(j/4)+2=j by omega] using raise (two zero third) (ih (j/4) (by omega))
  intro j
  exact powers _

end OMA.R_mo_330240_R1_H2_R2
