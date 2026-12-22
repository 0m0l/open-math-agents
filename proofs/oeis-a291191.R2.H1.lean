import OMAReductions.R_oeis_a291191_R2

/-!
# oeis-a291191.R2.H1

Every `n > 1` is `x² + y² + z² + w²` with `x + y ≤ 2(z + w)` and `z + w ≤ 2(x + y)`.

* `n < 1500`: explicit witnesses, packed base 64 into one numeral and checked by the kernel.
* `4 ∣ n`: double a balanced representation of `n / 4` (strong induction).
* otherwise, `x₀ = ⌊√(n/4)⌋ ≥ 19`; both `x = x₀ - 1` and `x = x₀` satisfy `4x² ≤ n ≤ 5x²`, and one of them
  makes `n - x²` neither `≡ 0 (mod 4)` nor `≡ 7 (mod 8)`. Legendre gives `n - x² = a² + b² + c²` with
  `a ≤ b ≤ c`; then `x ≤ c ≤ 2x`, so the pairs `(x, b)` and `(c, a)` are balanced.

-- uses Legendre's three-square theorem (namespace `A291191Legendre`, Dirichlet's method) copied from the
-- merged proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean (via proverW61's proofs/oeis-a306250.R1.H2.R1.H1.lean
-- and proverW64's oeis-a282349.R1.H2.R1.H2.R1.H1, including `sorted_three`), namespace renamed.
-- Reduction by @ddanila (argument of desk note #2436170 by @wzwzwz9394).
-/

namespace A291191Legendre

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

/-- The odd cases: with `c * m = 2 * r + 1`, `c = 1, 3 mod 8` fitting the class of `m`. -/
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

theorem three_squares : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, 0, 0, by rw [h0]; rfl⟩
    by_cases h4 : m % 4 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
      obtain ⟨u, v, w, h⟩ := ih k (by omega) (by
        rintro ⟨s, t, hst⟩
        exact hm ⟨s + 1, t, by rw [hk, hst]; ring⟩)
      exact ⟨2 * u, 2 * v, 2 * w, by rw [hk, ← h]; ring⟩
    · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
      have key : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
        by_cases he : m % 4 = 2
        · exact caseE m he
        · by_cases h3 : m % 8 = 3
          · exact caseO m 1 ((m - 1) / 2) (by omega) (Or.inl rfl) (by omega) (by omega)
          · exact caseO m 3 ((3 * m - 1) / 2) (by omega) (Or.inr rfl) (by omega) (by omega)
      obtain ⟨u, v, w, h⟩ := key
      refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
      apply Int.natCast_inj.mp
      push_cast [Int.natCast_natAbs, sq_abs]
      exact h

theorem sorted_three (n : ℕ) (h4 : n % 4 ≠ 0) (h7 : n % 8 ≠ 7) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ n = a ^ 2 + b ^ 2 + c ^ 2 := by
  have hn : ¬∃ s t : ℕ, n = 4 ^ s * (8 * t + 7) := by
    rintro ⟨s, t, rfl⟩
    cases s with
    | zero => omega
    | succ s => rw [pow_succ] at h4; apply h4; rw [mul_assoc, mul_comm (4 ^ s), mul_assoc]; omega
  obtain ⟨u, v, w, h⟩ := three_squares n hn
  rcases le_total u v with h1 | h1 <;> rcases le_total v w with h2 | h2 <;>
    rcases le_total u w with h3 | h3
  · exact ⟨u, v, w, h1, h2, by rw [← h]⟩
  · exact ⟨u, v, w, h1, h2, by rw [← h]⟩
  · exact ⟨u, w, v, h3, h2, by rw [← h]; ring⟩
  · exact ⟨w, u, v, h3, h1, by rw [← h]; ring⟩
  · exact ⟨v, u, w, h1, h3, by rw [← h]; ring⟩
  · exact ⟨v, w, u, h2, h3, by rw [← h]; ring⟩
  · exact ⟨w, v, u, h2, h1, by rw [← h]; ring⟩
  · exact ⟨w, v, u, h2, h1, by rw [← h]; ring⟩

theorem cor : ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n :=
  fun n h => three_squares n (fun ⟨s, t, e⟩ => h s t e)

end A291191Legendre

namespace OMA.P_oeis_a291191_R2_H1

open A291191Legendre

def Bal (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + y ≤ 2 * (z + w) ∧ z + w ≤ 2 * (x + y)

/-- Packed witnesses for `2 ≤ n < 1500`: digit `4 (n - 2) + i` (base 64) is coordinate `i`. -/
def T : ℕ := 20716701042438931615179608045973982609436639407096704633476251465896240022822663229785764004032465093131479080384737436216343543874134290151498967107719500378838592750432442322098729673909751685342492823228588290295975081913634456687452357366690752872305984492754833064442235717837217167025108194614980291741170085762903131277257182221336086623831590790765605413021443387508013843950801017777330174591751701672740485392975359462494522238302432284734886703561527773649784347988167196376264378875863004665620646970487844929723705622681024890692099732056144253411878499787400313438436269569924073680201854745784353794716267224404811472676047702636874076614963453584593013357113397212586679388324892042307942851006284666670367015752963781373833736215745375137760873257299322076402527073550775962461052079368742863484880923709659653658651732780722754996170281450387715747904765799105712549209391481758686603340771553199360724217970071689073700846827246024181662565794694143139484149746695697334540597974978140200436650551320954073643803420164221455660818164065769418318669361882484705869076050307295601371612986083751841204919816653417492176249773015731621587676370990453270038481023983718117455891179520929475154757249033882771513254443474753591369549867591214924278309179403797117645076610130864079268821827432127615004345816843670144150756412866266631108321088151357590244831197705184341817735783873436445990062433972979189876215120196076481268546992617550780877260569547364689820960485675401615535410144890272740950870938423189943226302398822834340335562053482208156292070963772760540787704658916498215910192945322108317230272108852031349112413852295477031480855289735594322775399849317563806003413560862987239080336986947973017259001525512991804161530751991486095408010108943224777747166508828093295776844391444569575531619514795262589593293154153009116926946582066702061528489384084040430078901190455659408470598628672393158101303317332864080735973220787888355936202588352185806795596551770817667873275863214872911314092541025247233734494860693105949873340158496395849108011698890547966912260158555969486511067231589388252193568290884639149489657392583055111941539518692848500522425196783267112341696413815582759574454661810456925478064354103501929302495224547088421924094713648410169591439030551777003061708369926698142027741462956695131287239022390916517451757176965146288925306307540338342699671530915295490678458055023499794951152023718355831755753236548908133262616947223916009694117409191303307494929412229946119486899761017144208422785715127413775379818246002321422432052314556533928268633149304863006701504270276026821253078423200115482063173672333001902256574755716617853019647865424673375588368583144252227807736607182106834386724535985477183629117880390471561929267170373580183580144999320067027373052059786541160288803996606449043898838363188977163222205810280001186283206607202889299330128561088556890673066955955277966517711729048649351624945874074976269811837916462953197709058876408819897067544421832080772413989740456298590777658967483329985277647660373910332708169575426682666740990745022901644885404747073522413248983474683065092214788845381881283053307805197082713374450539341975271068475891970196036201091755263770096067027934227146739308170381122312302913718448812226698172767642392534920669648071376698985437388486007216813756784920259465848703035840672338568065643552338120295630972102208668869191788986348705231830130364243677935929867586669854897216568781293579222583952606934638091978596300240167983993104747073969573900770428726549978078774388915914115736987250304849112651171069510330164602797897257740753200858893167804521001218026549021361001765003027306984036815125851949535804120157883536349095274975384210264947044898467454672956386604170588820829405588127477187278921612636430016873567115733505809837252109212973116969741217011849226863918882506659277361589733771528065107214906379001389016652900881310789268351292535135076109149383472908084733523724922406269263295020038239779363227520725569964001392835859766226710222569052944215190871012973857615674903751203599526821358819048976091274581373456303203678777943401737228369195599935023982120667012082821341503452697541329108817687424799128612720568599635136439013240252010635900901102017394044240056209001437096096478573917340281853219227760231091526328663344597036806674826163909392487838062645586873926206467341647754193099129266864896516264425848658899782501774557191396098401444582801599822300132862822747062214388677599391071034806106690710754870359035288883491244212113439754008944756428495382416015591989074167788327622792743419170695461326673178238836227144971798599113999028785414158704802033348167544697248886465786106999703481336925560766796146447739485849151775863134033691879063636622704013328492833695684882154916031337072204465788415067344637581161368434149973781330859936974165477567733988154832351913508714773840237757246686303851455148580357510295793361899866727335096839719438590658676627192888134841622338397033065634560523077582777352544457464791896609716851937205184526311726939400231339456965359345647676028170254188186513953849167453510233506547304615619701027481839592370136722942753243122177717161126580663140431396543494994139150175361486258672256113262592386748937213284701618416154899738751813024895365668862426150580152252391699710381855902072186543592660796976593479628402331931592288960393391860176780208135882996271161611805840922933283278025582836372702741777605259982247272993121099645465200243441476049810948408103248427218321536088264887430973111394443735808734750303532465647587861443661046025364431688065627862704871844465160082649759817325879986113110331565109528404566988821032616239023172816078743763786265411344174578974308346345871965876450019306147507587789252810687498611316366415387569245890683031968123800917389126578419938520634475319878430238168930056422290439469664132532880093433760433340854331613106653695181999423232080614678977015812300450048828746335857386454115655874914891090373009083240546047532236393194356671501555448019220125654445498909433916829867317923386119930407209385359826844631009122200160378733437847160194794012959657972911441213255514436897542132258694659225673908085860324806883643662942472547152358861637637375568421605544730742259953985306411472501761370092953560637431672785623361458841780142278786157176006945088669684450754956483558536793675615589863468644573351393103512772793048156533463647622434708866113845624137303806281756410272203050800545061707062429593333133851201976449256761824110949189666187268162870701182591866390479582641825646042478509035282631561536748310624078995368453468662814413226679977603001098655049872294300830913408798757769314550245390191682103706445124811992494973907587677995645854370609198420772566875374587558845280299162561075089010212616126521480157931179212320238663924786640574782476547907434745342807064346458237849909286666165407838560460719979477575935884476261653179212601985460835931037253141877621900627349486781792019336315836426531431302354045336809457924695657562244743600027782713322856896767930992233333033175031833914937547741982637505883797015373114232563053493595857992380054871599279813050308948809884469441656086775435374864065850992872899442134437666092907856034236849721765222574583832323893672455109451321939605961089526774285675109259677631511526972512230647959606600177904677642844289352516823816787840528873951709172836355507801070981406318373626679445374110998735247657675288494995956308661079420830719208733162110594803420609561076032336745115157717278449765678544678693306418263243186966144826592391833130847444808688018167879740455061208697529942611166222260613566432650901686762195615085492992419966430858136980484449704296895051584502579678221253572930833842305573530258081945139782169947150636612725632480471518847067194953980482200684225683922101330736829336706293723263912380195399025148918924875557560954465397239289842579798067909312084532424866558445940419304369809230383538950502508158925040429705950077675105998523589839248303694123439100170773277450861467134937336056744598123230889663656533971446388404895041755232477969901863806278615949098416100246639660579196097626397849786271636858828518038663207470711284070569217917559854183861909477784474947679536486752391290102821602711636174413861900662623513278195716926446323979876880367427818180573809004421468182110454408351206775698966401697529323270735002995506446334270634921110407371579758106926771353662444959583159654946200226247639974178614760608943258865227941335646874217471543024815671916320240641865745372352600501541624690631153869393437031933982269387113623034246725865251556720510514215462573250918562767927919738457961892020364446448151041494543469834668545285502053309491461587526880755728929408527674936879561284533444914925031823015155687573840728136222336780140195209181346959650162237282184431253551950042881959968155294053954397005929570688636157060844803011947269573325299220654544946110056382328890900746853148039669252724038300144255612463277047046007759925869086471667999936124791738097833678195580086483022368953033852542769757663110652017179258630178559969250163864369008110828175852194727535943410996333416447096230156596834220568747182334878382994408052333904891868687370801127216026341834738401388189625578863843440488257834092224258307617249698560683235246570144068970679089274393142640491857917668407545789062106051930340753993013763373062852158044283448896820536254336008328769405427282684046810833033430078472391291262418813080538375842443903001526312476221967610812520288420658256741826902485327506129482632913669514559399308891269611089257877835198266484941105762268876318153895395384778405008167528859682852977077018221613413961037254407952287711901966840567838581080434894184355392229141526418870250054559704533922659428948126864348610516026513225442376355455558243849603381858998593214613662625778473602061707981167168581822598826765933585573274281443057399418911626920427252077635811061364482589211660514113594172538627145167263390787962408832551120800015336395530564757593660673004072514266103946677922032587034540011709957163055654406430336655373684697383983916158288177407210778742120067228841224742271473031529747248793444733695904158968499625811116691403193248145551148285713420529824776882004099678377447748512460451189605377846365747434268860738465011337954718100036711382823032788165829104122360758755717330645108220296000250241432766977237909055606083115345147299727173092375010970045429198567383332012383866147394743225350369219714290505165112486268838238758983368513127723169413169402412529526554416249828933315795959096438118723225396770824423984614461807012547303979024817497545396180645275964446019997422965068554908227356631892152705072081722965333999578024679998291769307028521024

def dg (i : ℕ) : ℕ := T / 64 ^ i % 64

def check (n : ℕ) : Bool :=
  let k := 4 * (n - 2)
  n == dg k ^ 2 + dg (k + 1) ^ 2 + dg (k + 2) ^ 2 + dg (k + 3) ^ 2 &&
    decide (dg k + dg (k + 1) ≤ 2 * (dg (k + 2) + dg (k + 3))) &&
    decide (dg (k + 2) + dg (k + 3) ≤ 2 * (dg k + dg (k + 1)))

theorem check_all : ∀ n < 1500, 1 < n → check n = true := by
  decide +kernel

theorem small (n : ℕ) (h1 : 1 < n) (h2 : n < 1500) : Bal n := by
  have h := check_all n h2 h1
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨e, a⟩, b⟩ := h
  exact ⟨_, _, _, _, e, a, b⟩

def good (n x : ℕ) : Prop := (n - x ^ 2) % 4 ≠ 0 ∧ (n - x ^ 2) % 8 ≠ 7

theorem large (n x : ℕ) (h1 : 4 * x ^ 2 ≤ n) (h2 : n ≤ 5 * x ^ 2) (hg : good n x) : Bal n := by
  obtain ⟨a, b, c, hab, hbc, he⟩ := sorted_three (n - x ^ 2) hg.1 hg.2
  have hx2 : x ^ 2 ≤ n := by omega
  have ha2 : a ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (hab.trans hbc) 2
  have hb2 : b ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hbc 2
  have hxc : x ≤ c := by
    by_contra hc
    push Not at hc
    have := Nat.pow_lt_pow_left hc (by norm_num : (2 : ℕ) ≠ 0)
    omega
  have hc2x : c ≤ 2 * x := by
    by_contra hc
    push Not at hc
    have := Nat.pow_lt_pow_left hc (by norm_num : (2 : ℕ) ≠ 0)
    rw [mul_pow] at this
    omega
  refine ⟨x, b, c, a, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

theorem pick (n y : ℕ) (hn : n % 4 ≠ 0) (hy : (y + 1) ^ 2 ≤ n) : good n y ∨ good n (y + 1) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ y = 4 * q + r :=
    ⟨y / 4, y % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod y 4).symm⟩
  have e1 : (4 * q + r) ^ 2 = 8 * (2 * q ^ 2 + q * r) + r ^ 2 := by ring
  have e2 : (4 * q + r + 1) ^ 2 = 8 * (2 * q ^ 2 + q * r + q) + (r + 1) ^ 2 := by ring
  unfold good
  rw [e1, e2]
  rw [e2] at hy
  interval_cases r <;> (try simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add] at hy ⊢) <;> omega

theorem bal : ∀ n : ℕ, 1 < n → Bal n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hs : n < 1500
    · exact small n hn hs
    by_cases h4 : n % 4 = 0
    · obtain ⟨x, y, z, w, e, h1, h2⟩ := ih (n / 4) (by omega) (by omega)
      refine ⟨2 * x, 2 * y, 2 * z, 2 * w, ?_, by omega, by omega⟩
      rw [show n = 4 * (n / 4) by omega, e]
      ring
    · have hx0 : 19 ≤ Nat.sqrt (n / 4) := Nat.le_sqrt.2 (by omega)
      have ha : Nat.sqrt (n / 4) * Nat.sqrt (n / 4) ≤ n / 4 := Nat.sqrt_le (n / 4)
      have hb : n / 4 < (Nat.sqrt (n / 4) + 1) * (Nat.sqrt (n / 4) + 1) := Nat.lt_succ_sqrt (n / 4)
      obtain ⟨y, hy⟩ : ∃ y, Nat.sqrt (n / 4) = y + 1 := ⟨Nat.sqrt (n / 4) - 1, by omega⟩
      rw [hy] at ha hb hx0
      obtain ⟨s, hs'⟩ : ∃ s, s = (y + 1 + 1) * (y + 1 + 1) := ⟨_, rfl⟩
      rw [← hs'] at hb
      have hns : n < 4 * s := by omega
      obtain ⟨t, ht⟩ : ∃ t, t = (y + 1) * (y + 1) := ⟨_, rfl⟩
      rw [← ht] at ha
      have hnt : 4 * t ≤ n := by omega
      have c1 : 4 * y ^ 2 ≤ n := by nlinarith
      have c2 : n ≤ 5 * y ^ 2 := by nlinarith
      have c3 : 4 * (y + 1) ^ 2 ≤ n := by nlinarith
      have c4 : n ≤ 5 * (y + 1) ^ 2 := by nlinarith
      rcases pick n y h4 (by nlinarith) with hg | hg
      · exact large n y c1 c2 hg
      · exact large n (y + 1) c3 c4 hg

end OMA.P_oeis_a291191_R2_H1

theorem OMA.solution : OMA.R_oeis_a291191_R2.H1 := by
  intro n hn
  obtain ⟨x, y, z, w, e, h1, h2⟩ := OMA.P_oeis_a291191_R2_H1.bal n hn
  exact ⟨x, y, z, w, e, h1, h2⟩
