import OMAReductions.R_oeis_a064224_R2_H2_R1

-- Reduction oeis-a064224.R2.H2.R1.H1.R1 of step oeis-a064224.R2.H2.R1.H1
-- Credit: @Deldor14

namespace OMA.R_oeis_a064224_R2_H2_R1_H1_R1

/- The Wilson case of R2 concerns a block of length p-1. For a shorter
   block, keep track of both missing tails, including the sign of the
   upper one. This yields a test involving only two short factorials. -/
lemma reflectedWilson (p : ℕ) [Fact p.Prime] (n b : ℕ) (h : p = n+b+1) :
    (n.factorial : ZMod p) * ((-1 : ZMod p)^b * b.factorial) = -1 := by
  induction b generalizing n with
  | zero =>
    rw [show n = p-1 by omega]
    simp
  | succ b ih =>
    have prev := ih (n+1) (by omega)
    have hz : ((n+1 : ℕ) : ZMod p) + ((b+1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, show n+1+(b+1) = p by omega, ZMod.natCast_self]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    rw [Nat.factorial_succ, Nat.cast_mul] at prev
    rw [eq_neg_of_add_eq_zero_left hz] at prev
    linear_combination prev

lemma complement (k x y p a b : ℕ) (hp : p.Prime) (gap : p = k+a+b+1)
    (start : y ≡ a+1 [MOD p])
    (eq : x*(x+1) = ∏ i ∈ Finset.range k, (y+i)) :
    ((-1 : ZMod p)^b * a.factorial * b.factorial) * (x : ZMod p) * (x+1) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have shift : (y : ZMod p) = ((a+1 : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr start
  have block : (x : ZMod p) * (x+1) = ((a+1).ascFactorial k : ZMod p) := by
    have e := congrArg (fun t : ℕ => (t : ZMod p)) eq
    rw [Nat.ascFactorial_eq_prod_range]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_prod] at e
    rw [shift] at e
    simpa only [Nat.cast_prod, Nat.cast_add, Nat.cast_one] using e
  have tail := reflectedWilson p (a+k) b (by omega)
  rw [← Nat.factorial_mul_ascFactorial, Nat.cast_mul, ← block] at tail
  linear_combination tail

/-- Sieve the starting residue independently of x. The test only needs
    a! and b!, no matter how long the original product is. -/
lemma gapSquare (k x y p a b : ℕ) (hp : p.Prime) (gap : p = k+a+b+1)
    (start : y ≡ a+1 [MOD p])
    (eq : x*(x+1) = ∏ i ∈ Finset.range k, (y+i)) :
    let c := (-1 : ZMod p)^b * a.factorial * b.factorial
    IsSquare (c * (c-4)) := by
  let c := (-1 : ZMod p)^b * a.factorial * b.factorial
  have h : c * (x : ZMod p) * (x+1) = -1 := complement k x y p a b hp gap start eq
  refine ⟨c * (2*(x : ZMod p)+1), ?_⟩
  change c * (c-4) = _
  linear_combination -4*c*h

/-- For p = k+3 the two end positions of a nonwrapping block have
    complement 2. Hence the discriminant would be -1. -/
lemma endpoints (k x y p : ℕ) (hp : p.Prime) (gap : p = k+3) (hk : k%4 = 0)
    (start : y ≡ 1 [MOD p] ∨ y ≡ 3 [MOD p])
    (eq : x*(x+1) = ∏ i ∈ Finset.range k, (y+i)) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have h : 2 * (x : ZMod p) * (x+1) = -1 := by
    rcases start with h | h
    · simpa using complement k x y p 0 2 hp (by omega) h eq
    · simpa using complement k x y p 2 0 hp (by omega) h eq
  have sq : (2*(x : ZMod p)+1)^2 = -1 := by linear_combination 2*h
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one sq (by omega)

/-- The middle position has complement -1. Quadratic reciprocity
    therefore forces p to be a square modulo 5. -/
lemma middle (k x y p : ℕ) (hp : p.Prime) (gap : p = k+3) (hk : 4 ≤ k)
    (start : y ≡ 2 [MOD p])
    (eq : x*(x+1) = ∏ i ∈ Finset.range k, (y+i)) :
    p%5 = 1 ∨ p%5 = 4 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : (-1 : ZMod p) * x * (x+1) = -1 := by
    simpa using complement k x y p 1 1 hp (by omega) start eq
  have sq : IsSquare ((5 : ℕ) : ZMod p) := by
    refine ⟨2*(x : ZMod p)+1, ?_⟩
    push_cast
    linear_combination 4*h
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (p := 5) (q := p) (by decide) (by omega)).mpr sq
  have cases5 : ∀ z : ZMod 5, (z*z).val = 0 ∨ (z*z).val = 1 ∨ (z*z).val = 4 := by decide
  have good := cases5 t
  rw [← ht, ZMod.val_natCast] at good
  refine good.resolve_left fun he => ?_
  have h5 : 5 ∣ p := Nat.dvd_of_mod_eq_zero he
  have := ((Nat.dvd_prime hp).mp h5).resolve_left (by decide)
  omega

lemma wraps (k x y p : ℕ) (hp : p.Prime) (gap : p = k+3) (hk : 4 ≤ k)
    (outside : y%p = 0 ∨ 4 ≤ y%p)
    (eq : x*(x+1) = ∏ i ∈ Finset.range k, (y+i)) :
    p ∣ x ∨ p ∣ x+1 := by
  have lt := Nat.mod_lt y hp.pos
  have witness : ∃ i < k, p ∣ y+i := by
    rcases outside with h | h
    · exact ⟨0, by omega, Nat.dvd_of_mod_eq_zero h⟩
    · refine ⟨p-y%p, by omega, y/p+1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.mod_add_div y p
      omega
  obtain ⟨i,hi,hd⟩ := witness
  apply hp.dvd_mul.mp
  rw [eq]
  exact hd.trans (Finset.dvd_prod_of_mem (fun j => y+j) (Finset.mem_range.mpr hi))

/-- Prime k+3, middle position. -/
def H1 : Prop := ∀ k : ℕ, 4≤k → k%4=0 → k ∉ ({4,6,8,12,16,20} : Finset ℕ) →
    k ∉ ({10,14,24,28} : Finset ℕ) → ∀ x y : ℕ, 1<x → 1<y →
    ¬ ((k+1).Prime ∧ (k+1)%3=2 ∧ y ≡ 1 [MOD k+1]) →
    (k+3).Prime → y%(k+3) = 2 → ((k+3)%5 = 1 ∨ (k+3)%5 = 4) →
    (∀ p a b : ℕ, p.Prime → p ≤ 2*k → p = k+a+b+1 → y ≡ a+1 [MOD p] →
      let c := (-1 : ZMod p)^b * a.factorial * b.factorial
      IsSquare (c * (c-4))) →
    x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i)

/-- Prime k+3, block containing a multiple of k+3. -/
def H2 : Prop := ∀ k : ℕ, 4≤k → k%4=0 → k ∉ ({4,6,8,12,16,20} : Finset ℕ) →
    k ∉ ({10,14,24,28} : Finset ℕ) → ∀ x y : ℕ, 1<x → 1<y →
    ¬ ((k+1).Prime ∧ (k+1)%3=2 ∧ y ≡ 1 [MOD k+1]) →
    (k+3).Prime → (y%(k+3) = 0 ∨ 4 ≤ y%(k+3)) →
    ((k+3) ∣ x ∨ (k+3) ∣ x+1) →
    (∀ p a b : ℕ, p.Prime → p ≤ 2*k → p = k+a+b+1 → y ≡ a+1 [MOD p] →
      let c := (-1 : ZMod p)^b * a.factorial * b.factorial
      IsSquare (c * (c-4))) →
    x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i)

/-- Composite k+3. -/
def H3 : Prop := ∀ k : ℕ, 4≤k → k%4=0 → k ∉ ({4,6,8,12,16,20} : Finset ℕ) →
    k ∉ ({10,14,24,28} : Finset ℕ) → ∀ x y : ℕ, 1<x → 1<y →
    ¬ ((k+1).Prime ∧ (k+1)%3=2 ∧ y ≡ 1 [MOD k+1]) →
    ¬ (k+3).Prime →
    (∀ p a b : ℕ, p.Prime → p ≤ 2*k → p = k+a+b+1 → y ≡ a+1 [MOD p] →
      let c := (-1 : ZMod p)^b * a.factorial * b.factorial
      IsSquare (c * (c-4))) →
    x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a064224_R2_H2_R1.H1 := by
  intro center wide other k hk hk4 old old' x y hx hy base eq
  have sieve : ∀ p a b : ℕ, p.Prime → p ≤ 2*k → p = k+a+b+1 → y ≡ a+1 [MOD p] →
      let c := (-1 : ZMod p)^b * a.factorial * b.factorial
      IsSquare (c * (c-4)) := by
    intro p a b hp _ gap start
    exact gapSquare k x y p a b hp gap start eq
  by_cases hp : (k+3).Prime
  · have one : y%(k+3) ≠ 1 := by
      intro h
      exact endpoints k x y (k+3) hp rfl hk4
        (.inl (show y % (k+3) = 1 % (k+3) by rw [h, Nat.mod_eq_of_lt (by omega : 1 < k+3)])) eq
    have three : y%(k+3) ≠ 3 := by
      intro h
      exact endpoints k x y (k+3) hp rfl hk4
        (.inr (show y % (k+3) = 3 % (k+3) by rw [h, Nat.mod_eq_of_lt (by omega : 3 < k+3)])) eq
    by_cases two : y%(k+3) = 2
    · have h := middle k x y (k+3) hp rfl hk (show y % (k+3) = 2 % (k+3) by rw [two, Nat.mod_eq_of_lt (by omega : 2 < k+3)]) eq
      exact center k hk hk4 old old' x y hx hy base hp two h sieve eq
    · have h : y%(k+3) = 0 ∨ 4 ≤ y%(k+3) := by omega
      exact wide k hk hk4 old old' x y hx hy base hp h
        (wraps k x y (k+3) hp rfl hk h eq) sieve eq
  · exact other k hk hk4 old old' x y hx hy base hp sieve eq

end OMA.R_oeis_a064224_R2_H2_R1_H1_R1
