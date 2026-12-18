import OMAReductions.R_oeis_a402459_R2

/-!
If the exceptional geometric factor is \(p z^2\), the odd repetition
count p is a unit square modulo every divisor of 3^h+1. Odd block
widths additionally force p = 1 mod 8. For even widths use the odd
divisor (3^(2^v₂(h))+1)/2 and quadratic reciprocity to eliminate both
7 and 13, at all widths, without enumeration of the blocks.
-/

open scoped BigOperators
namespace OMA.R_oeis_a402459_R2_H2_R1

private def Q (x n : ℕ) : ℕ := ∑ i ∈ Finset.range n, x^i

private theorem odd_geom_cast {x : ℕ} (hx : (x : ZMod 8)=3) (k : ℕ) :
    (Q x (2*k+1) : ZMod 8) = (4:ZMod 8)*k+1 := by
  have hx2 : (x : ZMod 8)^2 = 1 := by rw [hx]; decide
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    have hindex : (x : ZMod 8)^(2*k+1) = 3 := by
      rw [pow_succ,pow_mul,hx2, one_pow, one_mul, hx]
    have hindex' : (x : ZMod 8)^(2*k+1+1) = 1 := by
      rw [pow_succ,hindex,hx]
      decide
    rw [show 2*(k+1)+1=(2*k+1+1)+1 by omega, Q,
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add,
      Nat.cast_pow,Nat.cast_pow,hindex,hindex']
    change (Q x (2*k+1) : ZMod 8) + 3 + 1 = _
    rw [ih, Nat.cast_succ]
    ring

/-- If an odd-width ternary block is repeated p times, and the geometric
factor is p times a square, the odd repetition count is 1 modulo 8. -/
private theorem repeated_block_square_multiple_mod8 {h p z : ℕ}
    (hh : Odd h) (hp : Odd p) (he : Q (3^h) p = p*z^2) :
    p % 8 = 1 := by
  obtain ⟨k,hk⟩ := hp
  have hx : ((3^h : ℕ) : ZMod 8) = 3 := by
    obtain ⟨m,hm⟩ := hh
    push_cast
    rw [hm,pow_succ,pow_mul,show (3:ZMod 8)^2=1 by decide,one_pow,one_mul]
  have hc := odd_geom_cast hx k
  rw [← hk,he] at hc
  push_cast at hc
  have hz : (4*(k:ZMod 8)+1) = (2*(k:ZMod 8)+1)*(z:ZMod 8)^2 := by
    rw [hk] at hc
    push_cast at hc
    exact hc.symm
  have hf : ∀ a b : ZMod 8, 4*a+1=(2*a+1)*b^2 → 2*a+1=1 := by decide
  have hr := hf (k:ZMod 8) (z:ZMod 8) hz
  have hv : (p:ZMod 8)=1 := by
    rw [hk]; push_cast; exact hr
  exact congrArg ZMod.val hv


/-- An exceptional odd repetition count must be a unit square modulo
every divisor of the block base plus one. No primality assumption on
the modulus is needed. -/
private theorem repeated_block_square_mod_succ {q x p z : ℕ}
    (hq : q ∣ x+1) (hp : Odd p) (he : Q x p = p*z^2) :
    IsSquare (p : ZMod q) ∧ IsUnit (p : ZMod q) := by
  have hx : (x:ZMod q) = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).2 hq
    push_cast at hh
    apply eq_neg_of_add_eq_zero_left
    exact hh
  obtain ⟨k,hk⟩ := hp
  have geom (n : ℕ) : (Q x (2*n+1):ZMod q) = 1 := by
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      have hA : (x:ZMod q)^(2*n+1) = -1 := by
        rw [pow_succ,pow_mul,hx,neg_sq,one_pow,one_pow,one_mul]
      have hB : (x:ZMod q)^(2*n+1+1) = 1 := by rw [pow_succ,hA,hx,neg_mul_neg,one_mul]
      rw [show 2*(n+1)+1=(2*n+1+1)+1 by omega, Q, Finset.sum_range_succ,
        Finset.sum_range_succ,Nat.cast_add,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,hA,hB]
      change (Q x (2*n+1):ZMod q) + -1 + 1 = 1
      rw [ih]; ring
  have hgc := geom k
  rw [← hk,he] at hgc
  push_cast at hgc
  refine ⟨⟨(p:ZMod q)*(z:ZMod q),?_⟩,?_⟩
  · calc
      (p:ZMod q) = (p:ZMod q)*1 := (mul_one _).symm
      _ = (p:ZMod q)*((p:ZMod q)*(z:ZMod q)^2) := by rw [hgc]
      _ = ((p:ZMod q)*(z:ZMod q))*((p:ZMod q)*(z:ZMod q)) := by ring
  · exact IsUnit.of_mul_eq_one _ hgc



private def B (j : ℕ) := 3^(2^(j+1)) / 2 + 1
private theorem B_twice (j : ℕ) : 2*B j = 3^(2^(j+1))+1 := by
  unfold B
  have hodd : 3^(2^(j+1))%2=1 := by rw [Nat.pow_mod]; simp
  omega

private theorem B_mod4 (j : ℕ) : B j % 4 = 1 := by
  have h₈ : 3^(2^(j+1)) % 8 = 1 := by
    have ho : (3^(2^j):ℕ) % 2 = 1 := by rw [Nat.pow_mod]; simp
    have he : ∀ k : Fin 8, k.val % 2 = 1 → k.val^2 % 8=1 := by decide
    have hm : (3^(2^j):ℕ) % 8 % 2 = 1 := by omega
    have ee := he ⟨3^(2^j)%8,Nat.mod_lt _ (by decide)⟩ hm
    rwa [pow_succ, pow_mul, Nat.pow_mod]
  have hb := B_twice j
  omega

private theorem B_mod7 (j : ℕ) : B j % 7 = 5 ∨ B j % 7 = 6 := by
  have ha (i : ℕ) : 3^(2^(i+1))%7=2 ∨ 3^(2^(i+1))%7=4 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show i+1+1=(i+1)+1 by omega, pow_succ,pow_mul,Nat.pow_mod]
      rcases ih with h|h <;> rw [h] <;> decide
  have hd := B_twice j
  rcases ha j with ha|ha <;> omega

private theorem B_mod13 (j : ℕ) : B j % 13 = 2 ∨ B j % 13 = 5 := by
  have ha (i : ℕ) : 3^(2^(i+1))%13=3 ∨ 3^(2^(i+1))%13=9 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [pow_succ,pow_mul,Nat.pow_mod]
      rcases ih with h|h <;> rw [h] <;> decide
  have hd := B_twice j
  rcases ha j with ha|ha <;> omega

private theorem seven_thirteen_nonsquare (p j : ℕ) (hp : p=7 ∨ p=13) :
    ¬ IsSquare (p:ZMod (B j)) := by
  have hodd : Odd p := by rcases hp with rfl|rfl <;> decide
  have hr := jacobiSym.quadratic_reciprocity_one_mod_four' hodd (B_mod4 j)
  have hs : jacobiSym (p:ℤ) (B j) = -1 := by
    rw [hr, jacobiSym.mod_left]
    rcases hp with rfl|rfl
    · norm_cast
      have hm := B_mod7 j
      rcases hm with hm|hm <;> rw [hm] <;> norm_num <;> rfl
    · norm_cast
      have hm := B_mod13 j
      rcases hm with hm|hm <;> rw [hm] <;> norm_num <;> rfl
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hs

/-- Sevenfold and thirteenfold repetitions cannot give the exceptional
square multiple, at any positive ternary block width. -/
private theorem no_seven_or_thirteen {h p z : ℕ}
    (hh : 0 < h) (hp : p=7 ∨ p=13) : Q (3^h) p ≠ p*z^2 := by
  have ho : Odd p := by rcases hp with rfl|rfl <;> decide
  intro H
  rcases Nat.even_or_odd h with he|he
  · obtain ⟨a,m,hm,hf⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hh)
    cases a with
    | zero =>
      simp at hf
      rw [hf] at he
      exact (Nat.not_even_iff_odd.mpr hm) he
    | succ j =>
      have hdiv : B j ∣ 3^h+1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).1
        have h₁ : ((3^(2^(j+1)) : ℕ):ZMod (B j)) = -1 := by
          have hv : (Nat.cast (R:=ZMod (B j)) (3^(2^(j+1))+1)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).2 (show B j ∣ 3^(2^(j+1))+1 from ⟨2, by rw [mul_comm]; exact (B_twice j).symm⟩)
          exact eq_neg_of_add_eq_zero_left (by simpa only [Nat.cast_add,Nat.cast_one] using hv)
        rw [hf,pow_mul]
        push_cast
        push_cast at h₁
        rw [h₁,hm.neg_one_pow]
        ring
      exact seven_thirteen_nonsquare p j hp (repeated_block_square_mod_succ hdiv ho H).1
  · have hm := repeated_block_square_multiple_mod8 he ho H
    rcases hp with rfl|rfl <;> omega



/-- The local certificate excludes two infinite repetition families
and supplies a modulus restriction for every remaining prime. -/
def H1 : Prop := ∀ h p z : ℕ, 0 < h → Odd p → Q (3^h) p = p*z^2 →
  p≠7 ∧ p≠13 ∧ (Odd h → p%8=1) ∧
    ∀ q : ℕ, q ∣ 3^h+1 → IsSquare (p:ZMod q) ∧ IsUnit (p:ZMod q)

/-- The remaining primitive-block obstruction after reciprocal and
modulo-eight filters. -/
def H2 : Prop :=
  ∀ (w : List ℕ) (p : ℕ), w.getLast? = some 1 → (∀ d ∈ w, d ≤ 1) →
    p.Prime → p % 3 = 1 → 3 ^ w.length ≡ 1 [MOD p] →
    (∃ z : ℕ, (∑ i ∈ Finset.range p, (3 ^ w.length) ^ i) = p * z ^ 2) →
    p≠7 → p≠13 → (Odd w.length → p%8=1) →
    (∀ q : ℕ, q ∣ 3^w.length+1 → IsSquare (p:ZMod q) ∧ IsUnit (p:ZMod q)) →
    ¬ ∃ x y : ℕ, Nat.ofDigits 3 w = p * x ^ 2 ∧
      Nat.ofDigits 3 (w.map (· + 1)) = p * y ^ 2

theorem certificate : H1 := by
  intro h p z hpos hodd he
  exact ⟨fun hh => no_seven_or_thirteen hpos (Or.inl hh) he,
    fun hh => no_seven_or_thirteen hpos (Or.inr hh) he,
    fun hh => repeated_block_square_multiple_mod8 hh hodd he,
    fun q hq => repeated_block_square_mod_succ hq hodd he⟩

theorem main : H1 → H2 → OMA.R_oeis_a402459_R2.H2 := by
  intro h₁ h₂ w p hw hds hp hmod hpw hex
  have hl : 0 < w.length := by
    cases w with
    | nil => simp at hw
    | cons _ _ => simp
  have hpo := hp.odd_of_ne_two (by omega)
  obtain ⟨z,hz⟩ := hex
  obtain ⟨h7,h13,h8,hq⟩ := h₁ w.length p z hl hpo hz
  exact h₂ w p hw hds hp hmod hpw ⟨z,hz⟩ h7 h13 h8 hq

end OMA.R_oeis_a402459_R2_H2_R1
