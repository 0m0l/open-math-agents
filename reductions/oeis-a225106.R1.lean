import OMAStatements.S_oeis_a225106

/-!
# A225106 via an abc estimate and a prime-square exception

A common prime in the summands would make all three terms powers of
that prime, impossible for distinct summands. Exactly one term is even.
After removing its radical 2, the other two radicals have product at
most n^(5/6), except for two prime squares. The latter either sum to a
multiple of four (impossible here) or differ by a power of two.
The abc estimate is a hypothesis. All exponent comparisons use integers.
-/

namespace OMA.R_oeis_a225106_R1

open OMA.S_oeis_a225106 UniqueFactorizationMonoid

/-- The exceptional difference of prime squares. -/
def H1 : Prop :=
  ∀ p q k : ℕ, p.Prime → q.Prime → 2 ≤ k → p^2 + 2^k = q^2 → q ≤ 5

/-- The abc bound at exponent 7/6, with an unspecified constant. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (a+b)^6 ≤ C * (radical (a*b*(a+b)))^7

lemma positive {a : ℕ} (ha : IsA025475 a) : 0 < a := by
  rcases ha with rfl | ⟨p,m,hp,_,rfl⟩
  · decide
  · exact pow_pos hp.pos _

lemma pure {a p : ℕ} (ha : IsA025475 a) (hp : p.Prime) (h : p ∣ a) :
    ∃ m : ℕ, 2 ≤ m ∧ a = p^m := by
  rcases ha with rfl | ⟨q,m,hq,hm,rfl⟩
  · exact (hp.not_dvd_one h).elim
  have ep := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
  exact ⟨m,hm,by rw [ep]⟩

lemma no_sum {p i j k : ℕ} (hp : p.Prime) (lt : p^i < p^j)
    (eq : p^i + p^j = p^k) : False := by
  have jk : j < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by
    rw [← eq]; exact Nat.lt_add_of_pos_left (pow_pos hp.pos _))
  have h := Nat.pow_le_pow_right hp.pos jk
  rw [pow_succ, ← eq] at h
  nlinarith [Nat.mul_le_mul_left (p^j) hp.two_le]

lemma coprime {a b : ℕ} (ha : IsA025475 a) (hb : IsA025475 b)
    (hn : IsA025475 (a+b)) (ne : a ≠ b) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp pa pb
  obtain ⟨i,_,hi⟩ := pure ha hp pa
  obtain ⟨j,_,hj⟩ := pure hb hp pb
  obtain ⟨k,_,hk⟩ := pure hn hp (dvd_add pa pb)
  rw [hi,hj] at ne hk
  rcases lt_or_gt_of_ne ne with h | h
  · exact no_sum hp h hk
  · exact no_sum hp h ((add_comm _ _).trans hk)

lemma estimates {a : ℕ} (ha : IsA025475 a) :
    (radical a)^2 ≤ a ∧ ((radical a)^3 ≤ a ∨ ∃ p : ℕ, p.Prime ∧ a = p^2) := by
  rcases ha with rfl | ⟨p,m,hp,hm,rfl⟩
  · simp
  rw [radical_pow_of_prime hp.prime (by omega : m ≠ 0), show normalize p = p by simp]
  refine ⟨Nat.pow_le_pow_right hp.pos hm, ?_⟩
  rcases hm.eq_or_lt with rfl | h
  · exact Or.inr ⟨p,hp,rfl⟩
  · exact Or.inl (Nat.pow_le_pow_right hp.pos h)

lemma pair_bound {x y n : ℕ} (hx : IsA025475 x) (hy : IsA025475 y)
    (lx : x ≤ n) (ly : y ≤ n)
    (squares : ∀ p q : ℕ, p.Prime → q.Prime → x = p^2 → y = q^2 → n ≤ 25) :
    n ≤ 25 ∨ (radical x * radical y)^6 ≤ n^5 := by
  obtain ⟨x2,x3⟩ := estimates hx
  obtain ⟨y2,y3⟩ := estimates hy
  rw [mul_pow]
  rcases x3 with h | ⟨p,hp,px⟩
  · right
    calc
      _ = ((radical x)^3)^2 * ((radical y)^2)^3 := by ring
      _ ≤ n^2 * n^3 := Nat.mul_le_mul (Nat.pow_le_pow_left (h.trans lx) _) (Nat.pow_le_pow_left (y2.trans ly) _)
      _ = _ := by ring
  rcases y3 with h | ⟨q,hq,qy⟩
  · right
    calc
      _ = ((radical x)^2)^3 * ((radical y)^3)^2 := by ring
      _ ≤ n^3 * n^2 := Nat.mul_le_mul (Nat.pow_le_pow_left (x2.trans lx) _) (Nat.pow_le_pow_left (h.trans ly) _)
      _ = _ := by ring
  exact Or.inl (squares p q hp hq px qy)

lemma even_rad {x : ℕ} (hx : IsA025475 x) (he : 2 ∣ x) :
    radical x = 2 ∧ ∃ m : ℕ, 2 ≤ m ∧ x = 2^m := by
  obtain ⟨m,hm,rfl⟩ := pure hx Nat.prime_two he
  exact ⟨by rw [radical_pow_of_prime Nat.prime_two.prime (by omega : m ≠ 0)]; simp,
    m, hm, rfl⟩

lemma add_even (h1 : H1) {a b n : ℕ} (ha : IsA025475 a) (hb : IsA025475 b)
    (hn : IsA025475 n) (eq : a+b = n) (he : 2 ∣ a) :
    n ≤ 25 ∨ (radical a * radical b * radical n)^6 ≤ 64 * n^5 := by
  obtain ⟨ra,k,hk,hka⟩ := even_rad ha he
  have pair := pair_bound (n := n) hb hn (by omega) le_rfl (by
    intro p q hp hq px qy
    have l := h1 p q k hp hq hk (by omega)
    rw [qy]; exact Nat.pow_le_pow_left l 2)
  rcases pair with h | h
  · exact Or.inl h
  right
  rw [ra, mul_assoc, mul_pow]
  exact Nat.mul_le_mul_left _ h

lemma rad_bound (h1 : H1) {a b n : ℕ} (ha : IsA025475 a) (hb : IsA025475 b)
    (hn : IsA025475 n) (eq : a+b = n) :
    n ≤ 25 ∨ (radical (a*b*n))^6 ≤ 64 * n^5 := by
  have bound : n ≤ 25 ∨ (radical a * radical b * radical n)^6 ≤ 64 * n^5 := by
    by_cases ea : 2 ∣ a
    · exact add_even h1 ha hb hn eq ea
    by_cases eb : 2 ∣ b
    · rw [mul_comm (radical a)]
      exact add_even h1 hb ha hn (by omega) eb
    obtain ⟨rn,k,hk,hkn⟩ := even_rad hn (by omega)
    have four : 4 ∣ n := hkn ▸ pow_dvd_pow 2 hk
    have pair := pair_bound (n := n) ha hb (by omega) (by omega) (by
      intro p q _ _ px qy
      have odd_sq : ∀ x : ℕ, ¬ 2 ∣ x^2 → x^2 % 4 = 1 := by
        intro x hx
        have ho : ¬ 2 ∣ x := fun h => hx (dvd_pow h (by decide))
        rw [Nat.pow_mod]
        have lt := Nat.mod_lt x (by decide : 0 < 4)
        have h : x%4 = 1 ∨ x%4 = 3 := by omega
        rcases h with h|h <;> rw [h]
      have ap : a%4 = 1 := by rw [px] at ea ⊢; exact odd_sq _ ea
      have bp : b%4 = 1 := by rw [qy] at eb ⊢; exact odd_sq _ eb
      omega)
    rcases pair with h | h
    · exact Or.inl h
    right
    rw [rn, mul_comm _ 2, mul_pow]
    exact Nat.mul_le_mul_left _ h
  refine bound.imp_right fun h => le_trans (Nat.pow_le_pow_left ?_ 6) h
  apply Nat.le_of_dvd (by have := radical_ne_zero (a := a); have := radical_ne_zero (a := b)
                          have := radical_ne_zero (a := n); positivity)
  exact radical_mul_dvd.trans (mul_dvd_mul_right radical_mul_dvd _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225106.main := by
  rintro h1 ⟨C,abc⟩
  apply (Set.finite_Iic (max 25 (C^6 * 64^7))).subset
  rintro n ⟨hn,a,b,ne,ha,hb,rfl⟩
  rcases rad_bound h1 ha hb hn rfl with sm | bd
  · exact le_max_of_le_left sm
  rw [Set.mem_Iic]
  apply le_max_of_le_right
  have ap := positive ha
  have bp := positive hb
  have est := abc a b ap bp (coprime ha hb hn ne)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (a+b)^35 by positivity)
  calc
    _ = ((a+b)^6)^6 := by ring
    _ ≤ (C * (radical (a*b*(a+b)))^7)^6 := Nat.pow_le_pow_left est 6
    _ = C^6 * ((radical (a*b*(a+b)))^6)^7 := by ring
    _ ≤ C^6 * (64 * (a+b)^5)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bd 7)
    _ = _ := by ring

end OMA.R_oeis_a225106_R1
