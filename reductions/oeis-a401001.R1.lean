import OMAStatements.S_oeis_a401001

-- Reduction oeis-a401001.R1 of A401001: Numbers k such that the sum of digits of k in base b is not prime for any base b in the range 2 <= b <= floor(sqrt(k)).
-- Credit: @Deldor14
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a401001_R1

private theorem three_digits {b a m u : ℕ} (hb : 1 < b) (ha : 0 < a) (ha' : a < b)
    (hm : m < b) (hu : u < b) :
    Nat.digits b (u+b*(m+b*a)) = [u,m,a] := by
  rw [Nat.digits_add b hb u _ hu (Or.inr (by positivity)),
    Nat.digits_add b hb m a hm (Or.inr (by omega)), Nat.digits_of_lt b a (by omega) ha']

/-- Each pair (a,m) in this triangle gives a prime digit sum in base p+1. -/
private theorem triangle {p a m : ℕ} (hp : p.Prime) (ha : 0 < a) (hm : a+m ≤ p) :
    2 ≤ p+1 ∧ (p+1)^2 ≤ p*(a*(p+2)+m+1) ∧ (Nat.digits (p+1) (p*(a*(p+2)+m+1))).sum.Prime := by
  let u := p-(a+m)
  have he : u+(a+m)=p := Nat.sub_add_cancel hm
  have rep : p*(a*(p+2)+m+1) = u+(p+1)*(m+(p+1)*a) := by nlinarith only [he]
  refine ⟨by have := hp.two_le; omega, ?_, ?_⟩
  · have hh := Nat.mul_le_mul_right ((p+1)^2) (show 1 ≤ a by omega)
    rw [rep]
    nlinarith only [hh, Nat.zero_le u, Nat.zero_le (m*(p+1))]
  · rw [rep, three_digits (by have := hp.two_le; omega) ha (by omega) (by omega) (by omega)]
    simpa [List.sum_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, he] using hp

private theorem zero_digits_value (b : ℕ) (l : List ℕ) (hs : l.sum = 0) : Nat.ofDigits b l=0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.sum_cons] at hs
    rw [Nat.ofDigits_cons, ih (by omega), mul_zero]
    omega

private theorem one_digits_value (b : ℕ) (l : List ℕ) (hs : l.sum = 1) :
    ∃ i : ℕ, Nat.ofDigits b l=b^i := by
  induction l with
  | nil => simp at hs
  | cons x l ih =>
    simp only [List.sum_cons] at hs
    rw [Nat.ofDigits_cons]
    by_cases hz : x=0
    · obtain ⟨i,hi⟩ := ih (by omega)
      exact ⟨i+1,by rw [hz,hi,pow_succ]; ring⟩
    · exact ⟨0,by rw [zero_digits_value _ _ (by omega), mul_zero, pow_zero]; omega⟩

private theorem two_digits_value (b : ℕ) (l : List ℕ) (hs : l.sum = 2) :
    ∃ i j : ℕ, Nat.ofDigits b l=b^i+b^j := by
  induction l with
  | nil => simp at hs
  | cons x l ih =>
    simp only [List.sum_cons] at hs
    rw [Nat.ofDigits_cons]
    by_cases hz : x=0
    · obtain ⟨i,j,hij⟩ := ih (by omega)
      exact ⟨i+1,j+1,by rw [hz,hij,pow_succ,pow_succ]; ring⟩
    · by_cases ho : x=1
      · obtain ⟨i,hi⟩ := one_digits_value b l (by omega)
        exact ⟨0,i+1,by rw [ho,hi,pow_zero,pow_succ]; ring⟩
      · exact ⟨0,0,by rw [zero_digits_value _ _ (by omega), mul_zero, pow_zero]; omega⟩

private theorem sum_pair (b i j : ℕ) (hb : 2 < b) :
    (Nat.digits b (b^i+b^j)).sum=2 := by
  have shift (t m : ℕ) (hm : 0 < m) :
      (Nat.digits b (b^t*m)).sum=(Nat.digits b m).sum := by
    rw [Nat.digits_base_pow_mul (by omega) hm]
    simp
  wlog hij : i ≤ j generalizing i j
  · rw [add_comm]
    exact this j i (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, ← mul_one_add, shift _ _ (by positivity)]
  cases d with
  | zero =>
    simp [Nat.digits_of_lt b 2 (by decide) hb]
  | succ d =>
    have eq : 1+b^(d+1)=1+b*(b^d) := by ring
    rw [eq,Nat.digits_add b (by omega) 1 _ (by omega) (by simp)]
    have hd := shift d 1 (by decide)
    simpa [Nat.digits_of_lt b 1 (by decide) (by omega)] using congrArg (1+·) hd

/-- An odd base gives an even integer a prime digit sum exactly for a sum of two base powers. -/
private theorem witness_iff_two_powers {b k : ℕ} (hb : 2 ≤ b) (ho : Odd b) (he : Even k) :
    (Nat.digits b k).sum.Prime ↔ ∃ i j : ℕ, k=b^i+b^j := by
  have bm : b%2=1 := Nat.odd_iff.mp ho
  constructor
  · intro hp
    have hc := Nat.modEq_digits_sum 2 b bm k
    have div := (hc.dvd_iff (dvd_refl 2)).mp (even_iff_two_dvd.mp he)
    have ds := ((hp.eq_one_or_self_of_dvd 2 div).resolve_left (by decide)).symm
    obtain ⟨i,j,hij⟩ := two_digits_value b (Nat.digits b k) ds
    exact ⟨i,j,by simpa only [Nat.ofDigits_digits] using hij⟩
  · rintro ⟨i,j,rfl⟩
    rw [sum_pair b i j (by omega)]
    decide

/-- For odd inputs, it remains to find a base above two after removing the
three-digit prime-divisor families and all binary witnesses. -/
def H1 : Prop := ∀ k : ℕ, 1650 < k → Odd k →
    ¬ (Nat.digits 2 k).sum.Prime →
    (∀ p a m : ℕ, p.Prime → 0 < a → a+m ≤ p → k ≠ p*(a*(p+2)+m+1)) →
    ∃ b : ℕ, 3 ≤ b ∧ b^2 ≤ k ∧ (Nat.digits b k).sum.Prime

/-- For even inputs also remove sums of two powers in admissible odd bases.
The only remaining possible witnesses are even bases starting at four. -/
def H2 : Prop := ∀ k : ℕ, 1650 < k → Even k →
    ¬ (Nat.digits 2 k).sum.Prime →
    (∀ p a m : ℕ, p.Prime → 0 < a → a+m ≤ p → k ≠ p*(a*(p+2)+m+1)) →
    (∀ b i j : ℕ, 3 ≤ b → b^2 ≤ k → Odd b → k ≠ b^i+b^j) →
    ∃ b : ℕ, Even b ∧ 4 ≤ b ∧ b^2 ≤ k ∧ (Nat.digits b k).sum.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401001.main := by
  intro oddCase evenCase k _ none
  by_contra! above
  have binary := none 2 (by decide) (by omega)
  have outside : ∀ p a m : ℕ, p.Prime → 0 < a → a+m ≤ p → k ≠ p*(a*(p+2)+m+1) := by
    intro p a m hp ha hm eq
    obtain ⟨hb,hs,pr⟩ := triangle hp ha hm
    rw [← eq] at hs pr
    exact none (p+1) hb hs pr
  rcases Nat.even_or_odd k with he | ho
  · have noOdd : ∀ b i j : ℕ, 3 ≤ b → b^2 ≤ k → Odd b → k ≠ b^i+b^j := by
      intro b i j hb hk bodd eq
      exact none b (by omega) hk ((witness_iff_two_powers (by omega) bodd he).mpr ⟨i,j,eq⟩)
    obtain ⟨b,_,hfour,hs,hp⟩ := evenCase k above he binary outside noOdd
    exact none b (by omega) hs hp
  · obtain ⟨b,hthree,hs,hp⟩ := oddCase k above ho binary outside
    exact none b (by omega) hs hp

end OMA.R_oeis_a401001_R1
