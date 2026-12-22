import OMAStatements.S_mo_313312
import Mathlib

/-!
# mo-313312: a prime p = 1 (mod 4) with p^2 dividing (product of quadratic residues) + (product of non-residues)

Question: René Gy, https://mathoverflow.net/questions/313312 (2018).

The answer is yes: p = 331914313984493 works. For a prime p = 1 (mod 4) the divisibility is equivalent to
p dividing the Bernoulli number B_((p-1)/2), and to p dividing u in the fundamental unit (t + u sqrt p)/2 of
Q(sqrt p), i.e. to a counterexample to the Ankeny-Artin-Chowla conjecture. The second equivalence is the
classical congruence h u/t = B_((p-1)/2) (mod p) of Ankeny, Artin and Chowla, h being the class number of
Q(sqrt p). Such a prime was found by Andreas Reinhart, *A counterexample to the Conjecture of Ankeny, Artin
and Chowla*, arXiv:2410.21864 (2024).
This file takes from that paper only the number p itself and proves the statement on top of Mathlib. Of the
equivalences above only the direction needed is formalized: from the unit to the Bernoulli number, to the
power sum, to the two products. So the answer to the question is a consequence of Reinhart's counterexample
and classical results, not a new discovery; the contribution of this file is the observation that the
question reduces to that counterexample, and the complete machine-checked proof.

Outline (m = (p-1)/2, everything for a general prime p = 1 mod 4 until the last two sections):
* `ME`  : the truncated exponential `texp` = sum over n < p of X^n/n! has coefficient k^n/n! at X^n in its
  k-th power, for n < p (`E1`); used in `M2`, `MT` and `M4a`.
* `M3a`, `M3b` : in the group ring Z[Z/p], with hQ = prod over nonzero squares a of (1 - [a]) and hN the same
  over non-squares, there are integers Y, Z with hQ + hN = Y (p - N) and hN - hQ = Z g (N the sum of all
  group elements, g the Gauss sum element), and then Z^2 - p Y^2 = -4.
* `M5`  : if x^2 + 1 = p y^2 with p | y (and x not astronomically large), then p | Y  (Pell equation
  v^2 - p w^2 = 1: the square of x + y sqrt p is the n-th power of its fundamental solution for some
  0 < n < p, so p divides w for the fundamental solution, hence for every solution, in particular for the
  sixth power of (Z + Y sqrt p)/2).
* `MT`, `M4a`, `M4b` : if p | Y then, substituting the truncated exponential series for the group elements over
  Z/p, the coefficient of X^m in X/(e^X - 1) vanishes mod p (the Bernoulli condition `BC p`).
* `M2`  : the Bernoulli condition gives p^2 | sum over k < p of k^m.
* `M1`  : that gives p^2 | prodQR p + prodQNR p.
* Finally p = 331914313984493 is proved prime by a Pratt certificate, and a pair (x, y) with x^2 + 1 = p y^2
  and p | y (about 2.3 million digits each) is checked by the kernel from a compact representation with 16
  squaring steps.
-/

namespace AAC

/-- The nonzero squares of `ZMod p` (quadratic character `= 1`). -/
noncomputable def SQ (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter (fun a => quadraticChar (ZMod p) a = 1)

/-- The non-squares of `ZMod p` (quadratic character `= -1`). -/
noncomputable def NSQ (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter (fun a => quadraticChar (ZMod p) a = -1)

/-- `∏_{a ∈ SQ p} (1 - [a])` (over the nonzero squares) in the group ring `ℤ[ℤ/p]`. -/
noncomputable def hQ (p : ℕ) [Fact p.Prime] : AddMonoidAlgebra ℤ (ZMod p) :=
  ∏ a ∈ SQ p, (1 - AddMonoidAlgebra.single a 1)

/-- `∏_{b ∈ NSQ p} (1 - [b])` (over the non-squares) in the group ring `ℤ[ℤ/p]`. -/
noncomputable def hN (p : ℕ) [Fact p.Prime] : AddMonoidAlgebra ℤ (ZMod p) :=
  ∏ b ∈ NSQ p, (1 - AddMonoidAlgebra.single b 1)

/-- The norm element `∑_k [k]` of the group ring. -/
noncomputable def Nel (p : ℕ) [Fact p.Prime] : AddMonoidAlgebra ℤ (ZMod p) :=
  ∑ k : ZMod p, AddMonoidAlgebra.single k 1

/-- The Gauss-sum element `∑_k χ(k) [k]` of the group ring. -/
noncomputable def gel (p : ℕ) [Fact p.Prime] : AddMonoidAlgebra ℤ (ZMod p) :=
  ∑ k : ZMod p, AddMonoidAlgebra.single k (quadraticChar (ZMod p) k)

/-- Truncated exponential `∑_{n<p} X^n / n!` over `ZMod q`. -/
noncomputable def texp (q p : ℕ) : PowerSeries (ZMod q) :=
  PowerSeries.mk fun n => if n < p then ((n.factorial : ZMod q))⁻¹ else 0

/-- `(texp - 1)/X = ∑_{n+1<p} X^n / (n+1)!` over `ZMod q`. -/
noncomputable def Dser (q p : ℕ) : PowerSeries (ZMod q) :=
  PowerSeries.mk fun n => if n + 1 < p then (((n + 1).factorial : ZMod q))⁻¹ else 0

/-- `∏_{a ∈ SQ p} D(aX)` (over the nonzero squares). -/
noncomputable def PQ (p : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) :=
  ∏ a ∈ SQ p, PowerSeries.rescale a (Dser p p)

/-- `∏_{b ∈ NSQ p} D(bX)` (over the non-squares). -/
noncomputable def PN (p : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) :=
  ∏ b ∈ NSQ p, PowerSeries.rescale b (Dser p p)

/-- The Bernoulli condition: the coefficient of `X^((p-1)/2)` in `X/(e^X - 1)` vanishes mod `p`. -/
def BC (p : ℕ) : Prop :=
  ∀ W : PowerSeries (ZMod p), Dser p p * W = 1 → PowerSeries.coeff ((p - 1) / 2) W = 0

/-! ## ME -/

section ME

/-- For `n < p` with `p` prime, `n!` is coprime to `p`. -/
theorem ME_coprime_factorial (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : n < p) :
    Nat.Coprime n.factorial p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, hp.dvd_factorial]
  exact not_le.mpr hn

theorem fact_unit_p (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n < p) :
    (n.factorial : ZMod p) * ((n.factorial : ZMod p))⁻¹ = 1 := by
  exact ZMod.coe_mul_inv_eq_one n.factorial (ME_coprime_factorial p Fact.out n hn)

theorem fact_unit_p2 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n < p) :
    (n.factorial : ZMod (p ^ 2)) * ((n.factorial : ZMod (p ^ 2)))⁻¹ = 1 := by
  exact ZMod.coe_mul_inv_eq_one n.factorial
    (Nat.Coprime.pow_right 2 (ME_coprime_factorial p Fact.out n hn))

/-- The coefficients of the truncated exponential below the truncation point. -/
theorem ME_coeff_texp (q p j : ℕ) (hj : j < p) :
    PowerSeries.coeff j (texp q p) = ((j.factorial : ZMod q))⁻¹ := by
  rw [texp, PowerSeries.coeff_mk, if_pos hj]

/-- `(i+j)! = choose (i+j) i * i! * j!`, cast to `ZMod q`. -/
theorem ME_choose_cast (q i j : ℕ) :
    ((i + j).choose i : ZMod q) * (i.factorial : ZMod q) * (j.factorial : ZMod q) =
      ((i + j).factorial : ZMod q) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial j i
  rw [add_comm j i] at h
  have h2 := congrArg (Nat.cast : ℕ → ZMod q) h
  push_cast at h2
  linear_combination h2

/-- `1/i! * 1/j! = choose (i+j) i * 1/(i+j)!` as soon as the three factorials are units. -/
theorem ME_inv_mul_inv (q p : ℕ)
    (hq : ∀ n < p, (n.factorial : ZMod q) * ((n.factorial : ZMod q))⁻¹ = 1)
    (i j : ℕ) (hij : i + j < p) :
    ((i.factorial : ZMod q))⁻¹ * ((j.factorial : ZMod q))⁻¹ =
      ((i + j).choose i : ZMod q) * (((i + j).factorial : ZMod q))⁻¹ := by
  have e1 := hq i (by omega)
  have e2 := hq j (by omega)
  have e3 := hq (i + j) hij
  have e4 := ME_choose_cast q i j
  linear_combination
    (-(((i.factorial : ZMod q))⁻¹ * ((j.factorial : ZMod q))⁻¹)) * e3
    - (((i.factorial : ZMod q))⁻¹ * ((j.factorial : ZMod q))⁻¹
        * (((i + j).factorial : ZMod q))⁻¹) * e4
    + (((i + j).choose i : ZMod q) * (((i + j).factorial : ZMod q))⁻¹
        * (j.factorial : ZMod q) * ((j.factorial : ZMod q))⁻¹) * e1
    + (((i + j).choose i : ZMod q) * (((i + j).factorial : ZMod q))⁻¹) * e2

theorem E1 (q p : ℕ) (hq : ∀ n < p, (n.factorial : ZMod q) * ((n.factorial : ZMod q))⁻¹ = 1)
    (k n : ℕ) (hn : n < p) :
    PowerSeries.coeff n ((texp q p) ^ k) = (k : ZMod q) ^ n * ((n.factorial : ZMod q))⁻¹ := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have h0 := hq 0 hn
      rw [Nat.factorial_zero, Nat.cast_one, one_mul] at h0
      rw [if_pos rfl, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, h0]
    · have hne : n ≠ 0 := by omega
      rw [if_neg hne, Nat.cast_zero, zero_pow hne, zero_mul]
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hadd := (Commute.all (k : ZMod q) 1).add_pow' n
    rw [Nat.cast_succ, hadd, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    dsimp only at hij ⊢
    subst hij
    rw [ih i (by omega), ME_coeff_texp q p j (by omega), nsmul_eq_mul, one_pow, mul_one]
    have h := ME_inv_mul_inv q p hq i j hn
    linear_combination ((k : ZMod q) ^ i) * h

end ME

/-! ## M1 -/

section M1

/-- The quadratic residues in `[1, p-1]`: the index set of `prodQR`. -/
def M1_QR (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter (fun x => ∃ y ∈ Finset.range p, y ^ 2 % p = x % p)

/-- The quadratic non-residues in `[1, p-1]`: the index set of `prodQNR`. -/
def M1_QNR (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter (fun x => ¬ ∃ y ∈ Finset.range p, y ^ 2 % p = x % p)

theorem M1_prodQR_eq (p : ℕ) : OMA.S_mo_313312.prodQR p = ∏ x ∈ M1_QR p, x := rfl

theorem M1_prodQNR_eq (p : ℕ) : OMA.S_mo_313312.prodQNR p = ∏ x ∈ M1_QNR p, x := rfl

-- Step 1: residues, squares and Euler's criterion

theorem M1_isQR_iff (p : ℕ) [Fact p.Prime] (x : ℕ) :
    (∃ y ∈ Finset.range p, y ^ 2 % p = x % p) ↔ IsSquare (x : ZMod p) := by
  constructor
  · rintro ⟨y, -, hy⟩
    refine ⟨(y : ZMod p), ?_⟩
    have h1 := (ZMod.natCast_eq_natCast_iff' (y ^ 2) x p).2 hy
    rw [← h1]
    push_cast
    ring
  · rintro ⟨r, hr⟩
    refine ⟨r.val, Finset.mem_range.2 (ZMod.val_lt r), ?_⟩
    apply (ZMod.natCast_eq_natCast_iff' (r.val ^ 2) x p).1
    push_cast
    rw [ZMod.natCast_zmod_val, hr]
    ring

theorem M1_mem_QR (p : ℕ) [Fact p.Prime] (x : ℕ) :
    x ∈ M1_QR p ↔ (1 ≤ x ∧ x ≤ p - 1) ∧ IsSquare (x : ZMod p) := by
  simp only [M1_QR, Finset.mem_filter, Finset.mem_Icc, M1_isQR_iff]

theorem M1_mem_QNR (p : ℕ) [Fact p.Prime] (x : ℕ) :
    x ∈ M1_QNR p ↔ (1 ≤ x ∧ x ≤ p - 1) ∧ ¬ IsSquare (x : ZMod p) := by
  simp only [M1_QNR, Finset.mem_filter, Finset.mem_Icc, M1_isQR_iff]

theorem M1_cast_ne_zero (p : ℕ) [Fact p.Prime] (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ p - 1) :
    (x : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h

theorem M1_euler_QR (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) {x : ℕ} (hx : x ∈ M1_QR p) :
    (x : ZMod p) ^ ((p - 1) / 2) = 1 := by
  rw [M1_mem_QR] at hx
  obtain ⟨⟨h1, h2⟩, hsq⟩ := hx
  have hm : (p - 1) / 2 = p / 2 := by omega
  rw [hm]
  exact (ZMod.euler_criterion p (M1_cast_ne_zero p x h1 h2)).1 hsq

theorem M1_euler_QNR (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) {x : ℕ} (hx : x ∈ M1_QNR p) :
    (x : ZMod p) ^ ((p - 1) / 2) = -1 := by
  rw [M1_mem_QNR] at hx
  obtain ⟨⟨h1, h2⟩, hsq⟩ := hx
  have hm : (p - 1) / 2 = p / 2 := by omega
  rw [hm]
  have hne : (x : ZMod p) ≠ 0 := M1_cast_ne_zero p x h1 h2
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hne with h | h
  · exact absurd ((ZMod.euler_criterion p hne).2 h) hsq
  · exact h

-- Step 2: splitting sums and products, counting

theorem M1_range_eq (p : ℕ) (hp : 1 ≤ p) :
    Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

theorem M1_sum_split {M : Type*} [AddCommMonoid M] (p : ℕ) (hp : 1 ≤ p) (f : ℕ → M) :
    ∑ k ∈ Finset.range p, f k = f 0 + (∑ x ∈ M1_QR p, f x + ∑ x ∈ M1_QNR p, f x) := by
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (p - 1) := by
    rw [Finset.mem_Icc]
    omega
  rw [M1_range_eq p hp, Finset.sum_insert h0, M1_QR, M1_QNR,
    Finset.sum_filter_add_sum_filter_not]

theorem M1_card_add (p : ℕ) : (M1_QR p).card + (M1_QNR p).card = p - 1 := by
  rw [M1_QR, M1_QNR, Finset.card_filter_add_card_filter_not, Nat.card_Icc]
  omega

theorem M1_card_eq (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1)
    (h : p ∣ ∑ k ∈ Finset.range p, k ^ ((p - 1) / 2)) :
    (M1_QR p).card = (M1_QNR p).card := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm : (p - 1) / 2 ≠ 0 := by omega
  have h0 := (ZMod.natCast_eq_zero_iff _ p).2 h
  push_cast at h0
  rw [M1_sum_split p (by omega) (fun k => ((k : ℕ) : ZMod p) ^ ((p - 1) / 2))] at h0
  have e1 : ∑ x ∈ M1_QR p, ((x : ℕ) : ZMod p) ^ ((p - 1) / 2) = ((M1_QR p).card : ZMod p) := by
    rw [Finset.sum_congr rfl (fun x hx => M1_euler_QR p h4 hx), Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have e2 : ∑ x ∈ M1_QNR p, ((x : ℕ) : ZMod p) ^ ((p - 1) / 2) = -((M1_QNR p).card : ZMod p) := by
    rw [Finset.sum_congr rfl (fun x hx => M1_euler_QNR p h4 hx), Finset.sum_const,
      nsmul_eq_mul, mul_neg, mul_one]
  rw [e1, e2, Nat.cast_zero, zero_pow hm] at h0
  have h1 : ((M1_QR p).card : ZMod p) = ((M1_QNR p).card : ZMod p) := by
    linear_combination h0
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ p).1 h1
  have h3 := M1_card_add p
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact h2

theorem M1_card_QNR (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1)
    (h : p ∣ ∑ k ∈ Finset.range p, k ^ ((p - 1) / 2)) :
    (M1_QNR p).card = (p - 1) / 2 := by
  have h1 := M1_card_eq p h4 h
  have h3 := M1_card_add p
  omega

-- Step 3: `A + B ≡ 0 (mod p)`

theorem M1_wilson (p : ℕ) [Fact p.Prime] :
    (∏ x ∈ M1_QR p, (x : ZMod p)) * (∏ x ∈ M1_QNR p, (x : ZMod p)) = -1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hI : Finset.Icc 1 (p - 1) = Finset.Ico 1 p := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [M1_QR, M1_QNR, Finset.prod_filter_mul_prod_filter_not, hI]
  exact ZMod.prod_Ico_one_prime p

theorem M1_inv_bij (p : ℕ) [Fact p.Prime] :
    ∏ x ∈ M1_QR p, (x : ZMod p) = ∏ x ∈ M1_QR p, ((x : ZMod p))⁻¹ := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have key : ∀ x ∈ M1_QR p, ((x : ZMod p)⁻¹).val ∈ M1_QR p ∧
      (((((x : ZMod p)⁻¹).val : ℕ) : ZMod p)⁻¹).val = x ∧
      (x : ZMod p) = ((((x : ZMod p)⁻¹).val : ℕ) : ZMod p)⁻¹ := by
    intro x hx
    rw [M1_mem_QR] at hx
    obtain ⟨⟨h1, h2⟩, hsq⟩ := hx
    have hne : (x : ZMod p) ≠ 0 := M1_cast_ne_zero p x h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [M1_mem_QR]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have h5 : ((x : ZMod p)⁻¹).val ≠ 0 := by
          rw [Ne, ZMod.val_eq_zero]
          exact inv_ne_zero hne
        omega
      · have h5 := ZMod.val_lt ((x : ZMod p)⁻¹)
        omega
      · rw [ZMod.natCast_zmod_val]
        exact hsq.inv
    · rw [ZMod.natCast_zmod_val, inv_inv]
      exact ZMod.val_natCast_of_lt (by omega)
    · rw [ZMod.natCast_zmod_val, inv_inv]
  exact Finset.prod_nbij' (fun x => ((x : ZMod p)⁻¹).val) (fun x => ((x : ZMod p)⁻¹).val)
    (fun x hx => (key x hx).1) (fun x hx => (key x hx).1)
    (fun x hx => (key x hx).2.1) (fun x hx => (key x hx).2.1)
    (fun x hx => (key x hx).2.2)

theorem M1_A_sq (p : ℕ) [Fact p.Prime] :
    (∏ x ∈ M1_QR p, (x : ZMod p)) * (∏ x ∈ M1_QR p, (x : ZMod p)) = 1 := by
  have h1 : (∏ x ∈ M1_QR p, (x : ZMod p)) * (∏ x ∈ M1_QR p, ((x : ZMod p))⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro x hx
    rw [M1_mem_QR] at hx
    exact mul_inv_cancel₀ (M1_cast_ne_zero p x hx.1.1 hx.1.2)
  rw [← M1_inv_bij] at h1
  exact h1

theorem M1_dvd_add (p : ℕ) [Fact p.Prime] :
    p ∣ (∏ x ∈ M1_QR p, x) + (∏ x ∈ M1_QNR p, x) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hab := M1_wilson p
  have haa := M1_A_sq p
  linear_combination (∏ x ∈ M1_QR p, (x : ZMod p)) * hab - (∏ x ∈ M1_QNR p, (x : ZMod p)) * haa

theorem M1_not_dvd_B (p : ℕ) [Fact p.Prime] : ¬ p ∣ ∏ x ∈ M1_QNR p, x := by
  intro h
  rw [← ZMod.natCast_eq_zero_iff] at h
  push_cast at h
  have hab := M1_wilson p
  rw [h, mul_zero] at hab
  exact one_ne_zero (neg_eq_zero.1 hab.symm)

-- Step 4: computations in `ZMod (p ^ 2)`

theorem M1_p_mul_p (p : ℕ) : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  rw [← Nat.cast_mul, ← pow_two]
  exact ZMod.natCast_self (p ^ 2)

theorem M1_lift_mul (p : ℕ) (z w : ℤ) (hz : ((z : ℤ) : ZMod p) = 0)
    (hw : ((w : ℤ) : ZMod p) = 0) :
    ((z : ℤ) : ZMod (p ^ 2)) * ((w : ℤ) : ZMod (p ^ 2)) = 0 := by
  obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 hz
  obtain ⟨d, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w p).1 hw
  push_cast
  linear_combination ((c : ZMod (p ^ 2)) * (d : ZMod (p ^ 2))) * M1_p_mul_p p

theorem M1_linear {ι : Type*} {R : Type*} [CommRing R] (s : Finset ι) (a : ι → R)
    (h : ∀ i ∈ s, ∀ j ∈ s, a i * a j = 0) :
    ∏ i ∈ s, (1 + a i) = 1 + ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, add_zero]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      ih (fun j hj k hk => h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))]
    have h1 : a i * ∑ j ∈ s, a j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero
        (fun j hj => h i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj))
    linear_combination h1

theorem M1_Apow (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) :
    (∏ x ∈ M1_QR p, (x : ZMod (p ^ 2))) ^ ((p - 1) / 2) =
      1 + ∑ x ∈ M1_QR p, ((x : ZMod (p ^ 2)) ^ ((p - 1) / 2) - 1) := by
  rw [← Finset.prod_pow]
  have h1 : ∀ x ∈ M1_QR p, (x : ZMod (p ^ 2)) ^ ((p - 1) / 2) =
      1 + ((x : ZMod (p ^ 2)) ^ ((p - 1) / 2) - 1) := by
    intro x _
    ring
  rw [Finset.prod_congr rfl h1]
  apply M1_linear
  intro x hx y hy
  have hx' : ((((x : ℤ) ^ ((p - 1) / 2) - 1 : ℤ)) : ZMod p) = 0 := by
    push_cast
    rw [M1_euler_QR p h4 hx, sub_self]
  have hy' : ((((y : ℤ) ^ ((p - 1) / 2) - 1 : ℤ)) : ZMod p) = 0 := by
    push_cast
    rw [M1_euler_QR p h4 hy, sub_self]
  have h2 := M1_lift_mul p _ _ hx' hy'
  push_cast at h2
  exact h2

theorem M1_Bpow (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (hT : Even (M1_QNR p).card) :
    (∏ x ∈ M1_QNR p, (x : ZMod (p ^ 2))) ^ ((p - 1) / 2) =
      1 + ∑ x ∈ M1_QNR p, (-(x : ZMod (p ^ 2)) ^ ((p - 1) / 2) - 1) := by
  have h0 : ∏ x ∈ M1_QNR p, (-(x : ZMod (p ^ 2)) ^ ((p - 1) / 2)) =
      (∏ x ∈ M1_QNR p, (x : ZMod (p ^ 2))) ^ ((p - 1) / 2) := by
    rw [Finset.prod_neg, hT.neg_one_pow, one_mul, Finset.prod_pow]
  rw [← h0]
  have h1 : ∀ x ∈ M1_QNR p, -(x : ZMod (p ^ 2)) ^ ((p - 1) / 2) =
      1 + (-(x : ZMod (p ^ 2)) ^ ((p - 1) / 2) - 1) := by
    intro x _
    ring
  rw [Finset.prod_congr rfl h1]
  apply M1_linear
  intro x hx y hy
  have hx' : (((-(x : ℤ) ^ ((p - 1) / 2) - 1 : ℤ)) : ZMod p) = 0 := by
    push_cast
    rw [M1_euler_QNR p h4 hx]
    ring
  have hy' : (((-(y : ℤ) ^ ((p - 1) / 2) - 1 : ℤ)) : ZMod p) = 0 := by
    push_cast
    rw [M1_euler_QNR p h4 hy]
    ring
  have h2 := M1_lift_mul p _ _ hx' hy'
  push_cast at h2
  exact h2

theorem M1_pow_eq (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1)
    (h : p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ ((p - 1) / 2)) :
    (∏ x ∈ M1_QR p, (x : ZMod (p ^ 2))) ^ ((p - 1) / 2) =
      (∏ x ∈ M1_QNR p, (x : ZMod (p ^ 2))) ^ ((p - 1) / 2) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm : (p - 1) / 2 ≠ 0 := by omega
  have hdvd : p ∣ ∑ k ∈ Finset.range p, k ^ ((p - 1) / 2) :=
    Dvd.dvd.trans (dvd_pow_self p two_ne_zero) h
  have hcard := M1_card_eq p h4 hdvd
  have hcardT := M1_card_QNR p h4 hdvd
  have hT : Even (M1_QNR p).card := by
    rw [hcardT]
    exact ⟨(p - 1) / 4, by omega⟩
  have h0 := (ZMod.natCast_eq_zero_iff _ (p ^ 2)).2 h
  push_cast at h0
  rw [M1_sum_split p (by omega) (fun k => ((k : ℕ) : ZMod (p ^ 2)) ^ ((p - 1) / 2)),
    Nat.cast_zero, zero_pow hm] at h0
  rw [M1_Apow p h4, M1_Bpow p h4 hT]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  rw [hcard]
  linear_combination h0

theorem M1_binom {R : Type*} [CommRing R] (u v : R) (hv : v * v = 0) (n : ℕ) :
    (u + v) ^ (n + 1) = u ^ (n + 1) + ((n : R) + 1) * u ^ n * v := by
  induction n with
  | zero =>
    push_cast
    ring
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((n : R) + 1) * u ^ n * hv

-- Step 5: conclusion

theorem M1_main (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1)
    (h : p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ ((p - 1) / 2)) :
    p ^ 2 ∣ (∏ x ∈ M1_QR p, x) + (∏ x ∈ M1_QNR p, x) := by
  have hpr : p.Prime := Fact.out
  have hp : 2 ≤ p := hpr.two_le
  obtain ⟨γ, hγ⟩ := M1_dvd_add p
  obtain ⟨n, hn⟩ : ∃ n, (p - 1) / 2 = n + 1 := ⟨(p - 1) / 2 - 1, by omega⟩
  have hneven : Even (n + 1) := by
    rw [← hn]
    exact ⟨(p - 1) / 4, by omega⟩
  have hnodd : Odd n := by
    rcases Nat.even_or_odd n with h1 | h1
    · exact absurd hneven (Nat.not_even_iff_odd.2 h1.add_one)
    · exact h1
  have hpow := M1_pow_eq p h4 h
  rw [hn] at hpow
  have hγ' : (∏ x ∈ M1_QR p, (x : ZMod (p ^ 2))) =
      -(∏ x ∈ M1_QNR p, (x : ZMod (p ^ 2))) + (p : ZMod (p ^ 2)) * (γ : ZMod (p ^ 2)) := by
    have h1 := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hγ
    push_cast at h1
    linear_combination h1
  have hvv : ((p : ZMod (p ^ 2)) * (γ : ZMod (p ^ 2))) *
      ((p : ZMod (p ^ 2)) * (γ : ZMod (p ^ 2))) = 0 := by
    linear_combination ((γ : ZMod (p ^ 2)) * (γ : ZMod (p ^ 2))) * M1_p_mul_p p
  have hbin := M1_binom (-(∏ x ∈ M1_QNR p, (x : ZMod (p ^ 2))))
    ((p : ZMod (p ^ 2)) * (γ : ZMod (p ^ 2))) hvv n
  rw [← hγ', hpow, hneven.neg_pow, hnodd.neg_pow] at hbin
  have hzero : (((n + 1) * (∏ x ∈ M1_QNR p, x) ^ n * (p * γ) : ℕ) : ZMod (p ^ 2)) = 0 := by
    push_cast
    linear_combination hbin
  rw [ZMod.natCast_eq_zero_iff] at hzero
  have h2 : p * p ∣ p * ((n + 1) * (∏ x ∈ M1_QNR p, x) ^ n * γ) := by
    have e : p * ((n + 1) * (∏ x ∈ M1_QNR p, x) ^ n * γ) =
        (n + 1) * (∏ x ∈ M1_QNR p, x) ^ n * (p * γ) := by ring
    rw [e, ← pow_two]
    exact hzero
  have h3 : p ∣ (n + 1) * (∏ x ∈ M1_QNR p, x) ^ n * γ :=
    Nat.dvd_of_mul_dvd_mul_left (by omega) h2
  have h4' : p ∣ γ := by
    rcases (Nat.Prime.dvd_mul hpr).1 h3 with h5 | h5
    · rcases (Nat.Prime.dvd_mul hpr).1 h5 with h6 | h6
      · exact absurd h6 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      · exact absurd (hpr.dvd_of_dvd_pow h6) (M1_not_dvd_B p)
    · exact h5
  obtain ⟨δ, rfl⟩ := h4'
  rw [hγ]
  exact ⟨δ, by ring⟩

theorem M1 (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1)
    (h : p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ ((p - 1) / 2)) :
    p ^ 2 ∣ OMA.S_mo_313312.prodQR p + OMA.S_mo_313312.prodQNR p := by
  rw [M1_prodQR_eq, M1_prodQNR_eq]
  exact M1_main p h4 h

end M1

/-! ## M2 -/

section M2

open PowerSeries

/-- `p ^ 2 = 0` in `ZMod (p ^ 2)`. -/
theorem M2_p_sq_eq_zero (p : ℕ) : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
  have h := ZMod.natCast_self (p ^ 2)
  rw [Nat.cast_pow] at h
  exact h

/-- `p ^ n = 0` in `ZMod (p ^ 2)` for `n ≥ 2`. -/
theorem M2_p_pow_eq_zero (p n : ℕ) (hn : 2 ≤ n) : ((p : ZMod (p ^ 2)) ^ n) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, M2_p_sq_eq_zero, zero_mul]

/-- The inverse of `0!` in `ZMod (p ^ 2)` is `1`. -/
theorem M2_c_zero (p : ℕ) [Fact p.Prime] :
    (((0 : ℕ).factorial : ZMod (p ^ 2)))⁻¹ = 1 := by
  have h := fact_unit_p2 p 0 (Fact.out : p.Prime).pos
  rw [Nat.factorial_zero, Nat.cast_one, one_mul] at h
  rw [Nat.factorial_zero, Nat.cast_one]
  exact h

/-- The inverse of `1!` in `ZMod (p ^ 2)` is `1`. -/
theorem M2_c_one (p : ℕ) [Fact p.Prime] :
    (((1 : ℕ).factorial : ZMod (p ^ 2)))⁻¹ = 1 := by
  have h := fact_unit_p2 p 1 (Fact.out : p.Prime).one_lt
  rw [Nat.factorial_one, Nat.cast_one, one_mul] at h
  rw [Nat.factorial_one, Nat.cast_one]
  exact h

/-- Step 1: `e = 1 + X * D`. -/
theorem M2_texp_eq (p : ℕ) [Fact p.Prime] :
    texp (p ^ 2) p = 1 + X * Dser (p ^ 2) p := by
  ext n
  rcases n with _ | n
  · rw [map_add, coeff_zero_X_mul, add_zero, coeff_zero_one, texp, coeff_mk,
      if_pos (Fact.out : p.Prime).pos]
    exact M2_c_zero p
  · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, texp, Dser,
      coeff_mk, coeff_mk]

/-- Step 2: the coefficients of `N = ∑_{i<p} e^i`. -/
theorem M2_coeff_N (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n < p) :
    coeff n (∑ i ∈ Finset.range p, (texp (p ^ 2) p) ^ i) =
      (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2)) ^ n) * ((n.factorial : ZMod (p ^ 2)))⁻¹ := by
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact E1 (p ^ 2) p (fun k hk => fact_unit_p2 p k hk) i n hn

/-- Step 3a: `e ^ p ≡ 1 + p X` modulo `X ^ p`. -/
theorem M2_coeff_epow (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n < p) :
    coeff n ((texp (p ^ 2) p) ^ p - 1 - C (p : ZMod (p ^ 2)) * X) = 0 := by
  have hE := E1 (p ^ 2) p (fun k hk => fact_unit_p2 p k hk) p n hn
  rw [map_sub, map_sub, hE]
  rcases n with _ | _ | n
  · rw [M2_c_zero, pow_zero, mul_one, coeff_zero_one, sub_self, zero_sub, neg_eq_zero]
    exact coeff_zero_mul_X _
  · rw [zero_add, M2_c_one, pow_one, mul_one, coeff_one, if_neg one_ne_zero, sub_zero]
    have h1 : coeff 1 (C (p : ZMod (p ^ 2)) * X) = (p : ZMod (p ^ 2)) := by
      rw [coeff_C_mul, coeff_one_X, mul_one]
    rw [h1, sub_self]
  · rw [M2_p_pow_eq_zero p (n + 1 + 1) (by omega), zero_mul, coeff_one,
      if_neg (by omega), sub_zero, zero_sub, neg_eq_zero, coeff_C_mul, coeff_X,
      if_neg (by omega), mul_zero]

/-- Step 3b: `N * D ≡ p` modulo `X ^ (p - 1)`. -/
theorem M2_coeff_ND (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n + 1 < p) :
    coeff n ((∑ i ∈ Finset.range p, (texp (p ^ 2) p) ^ i) * Dser (p ^ 2) p
      - C (p : ZMod (p ^ 2))) = 0 := by
  have he : texp (p ^ 2) p - 1 = X * Dser (p ^ 2) p := by
    rw [M2_texp_eq p]
    ring
  have hg := geom_sum_mul (texp (p ^ 2) p) p
  rw [he] at hg
  have h1 : X * ((∑ i ∈ Finset.range p, (texp (p ^ 2) p) ^ i) * Dser (p ^ 2) p
      - C (p : ZMod (p ^ 2))) = (texp (p ^ 2) p) ^ p - 1 - C (p : ZMod (p ^ 2)) * X := by
    rw [← hg]
    ring
  rw [← coeff_succ_X_mul, h1]
  exact M2_coeff_epow p (n + 1) hn

/-- Step 4a: `D` is invertible. -/
theorem M2_D_mul_W (p : ℕ) [Fact p.Prime] :
    Dser (p ^ 2) p * invOfUnit (Dser (p ^ 2) p) 1 = 1 := by
  apply mul_invOfUnit
  rw [Units.val_one, ← coeff_zero_eq_constantCoeff_apply, Dser, coeff_mk,
    if_pos (Fact.out : p.Prime).one_lt]
  exact M2_c_one p

/-- Step 4b: `N ≡ p * W` modulo `X ^ (p - 1)`. -/
theorem M2_coeff_N_eq (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n + 1 < p) :
    coeff n (∑ i ∈ Finset.range p, (texp (p ^ 2) p) ^ i) =
      (p : ZMod (p ^ 2)) * coeff n (invOfUnit (Dser (p ^ 2) p) 1) := by
  have hDW := M2_D_mul_W p
  have h2 : X ^ (p - 1) ∣ (∑ i ∈ Finset.range p, (texp (p ^ 2) p) ^ i) * Dser (p ^ 2) p
      - C (p : ZMod (p ^ 2)) := by
    rw [X_pow_dvd_iff]
    intro k hk
    exact M2_coeff_ND p k (by omega)
  have h3 := Dvd.dvd.mul_right h2 (invOfUnit (Dser (p ^ 2) p) 1)
  rw [X_pow_dvd_iff] at h3
  have h4 := h3 n (by omega)
  have h5 : ((∑ i ∈ Finset.range p, (texp (p ^ 2) p) ^ i) * Dser (p ^ 2) p
      - C (p : ZMod (p ^ 2))) * invOfUnit (Dser (p ^ 2) p) 1
      = (∑ i ∈ Finset.range p, (texp (p ^ 2) p) ^ i)
        - C (p : ZMod (p ^ 2)) * invOfUnit (Dser (p ^ 2) p) 1 := by
    rw [sub_mul, mul_assoc, hDW, mul_one]
  rw [h5, map_sub, coeff_C_mul, sub_eq_zero] at h4
  exact h4

/-- Step 5a: reduction mod `p` maps the inverse of `k!` to the inverse of `k!`. -/
theorem M2_rho_inv_fact (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p) :
    ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (((k.factorial : ZMod (p ^ 2)))⁻¹)
      = ((k.factorial : ZMod p))⁻¹ := by
  have h1 := fact_unit_p2 p k hk
  have h2 := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) h1
  rw [map_mul, map_natCast, map_one] at h2
  have h3 := fact_unit_p p k hk
  calc ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (((k.factorial : ZMod (p ^ 2)))⁻¹)
      = ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (((k.factorial : ZMod (p ^ 2)))⁻¹)
        * ((k.factorial : ZMod p) * ((k.factorial : ZMod p))⁻¹) := by rw [h3, mul_one]
    _ = ((k.factorial : ZMod p) *
        ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (((k.factorial : ZMod (p ^ 2)))⁻¹))
        * ((k.factorial : ZMod p))⁻¹ := by ring
    _ = ((k.factorial : ZMod p))⁻¹ := by rw [h2, one_mul]

/-- Step 5b: reduction mod `p` maps `D` to `D`. -/
theorem M2_map_Dser (p : ℕ) [Fact p.Prime] :
    PowerSeries.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) (Dser (p ^ 2) p)
      = Dser p p := by
  ext n
  rw [coeff_map, Dser, Dser, coeff_mk, coeff_mk]
  split_ifs with h
  · exact M2_rho_inv_fact p (n + 1) h
  · exact map_zero _

/-- Step 5c: an element of `ZMod (p ^ 2)` that vanishes mod `p` is killed by `p`. -/
theorem M2_p_mul_eq_zero (p : ℕ) [Fact p.Prime] (w : ZMod (p ^ 2))
    (hw : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) w = 0) :
    (p : ZMod (p ^ 2)) * w = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have h1 : ((w.val : ℕ) : ZMod (p ^ 2)) = w := ZMod.natCast_zmod_val w
  rw [← h1, map_natCast, ZMod.natCast_eq_zero_iff] at hw
  obtain ⟨t, ht⟩ := hw
  rw [← h1, ht, Nat.cast_mul, ← mul_assoc, ← sq, M2_p_sq_eq_zero, zero_mul]

theorem M2 (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (h : BC p) :
    p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ ((p - 1) / 2) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm : (p - 1) / 2 + 1 < p := by omega
  have hW : Dser p p * PowerSeries.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))
      (invOfUnit (Dser (p ^ 2) p) 1) = 1 := by
    rw [← M2_map_Dser p, ← map_mul, M2_D_mul_W, map_one]
  have h0 := h _ hW
  rw [coeff_map] at h0
  have h1 := M2_p_mul_eq_zero p _ h0
  have h2 := M2_coeff_N_eq p ((p - 1) / 2) hm
  rw [h1, M2_coeff_N p ((p - 1) / 2) (by omega)] at h2
  have h3 : (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2)) ^ ((p - 1) / 2)) = 0 := by
    calc (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2)) ^ ((p - 1) / 2))
        = (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2)) ^ ((p - 1) / 2)) *
          ((((p - 1) / 2).factorial : ZMod (p ^ 2)) *
            ((((p - 1) / 2).factorial : ZMod (p ^ 2)))⁻¹) := by
          rw [fact_unit_p2 p ((p - 1) / 2) (by omega), mul_one]
      _ = ((∑ i ∈ Finset.range p, (i : ZMod (p ^ 2)) ^ ((p - 1) / 2)) *
            ((((p - 1) / 2).factorial : ZMod (p ^ 2)))⁻¹) *
          (((p - 1) / 2).factorial : ZMod (p ^ 2)) := by ring
      _ = 0 := by rw [h2, zero_mul]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  rw [← h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow]

end M2

/-! ## M3a -/

section M3a

/-- The ring endomorphism of the group ring induced by multiplication by `j` on `ZMod p`. -/
noncomputable def M3a_sigma (p : ℕ) [Fact p.Prime] (j : ZMod p) :
    AddMonoidAlgebra ℤ (ZMod p) →+* AddMonoidAlgebra ℤ (ZMod p) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft j)

theorem M3a_sigma_single (p : ℕ) [Fact p.Prime] (j k : ZMod p) (r : ℤ) :
    M3a_sigma p j (AddMonoidAlgebra.single k r) = AddMonoidAlgebra.single (j * k) r := by
  simp only [M3a_sigma, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidHom.coe_mulLeft,
    AddMonoidAlgebra.mapDomain_single]

theorem M3a_sigma_coeff (p : ℕ) [Fact p.Prime] (j : ZMod p) (hj : j ≠ 0)
    (x : AddMonoidAlgebra ℤ (ZMod p)) (k : ZMod p) :
    (M3a_sigma p j x).coeff (j * k) = x.coeff k := by
  have hinj : Function.Injective (fun k : ZMod p => j * k) := mul_right_injective₀ hj
  simp only [M3a_sigma, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_apply hinj _ _

/-- The augmentation of the group ring. -/
noncomputable def M3a_aug (p : ℕ) [Fact p.Prime] : AddMonoidAlgebra ℤ (ZMod p) →+* ℤ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (1 : Multiplicative (ZMod p) →* ℤ)
    (fun _ _ => Commute.all _ _)

theorem M3a_aug_single (p : ℕ) [Fact p.Prime] (k : ZMod p) (r : ℤ) :
    M3a_aug p (AddMonoidAlgebra.single k r) = r := by
  simp only [M3a_aug, AddMonoidAlgebra.liftNCRingHom_single, RingHom.id_apply,
    MonoidHom.one_apply, mul_one]

theorem M3a_p_ne_two (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

theorem M3a_aug_hQ (p : ℕ) [Fact p.Prime] : M3a_aug p (hQ p) = 0 := by
  rw [hQ, map_prod]
  apply Finset.prod_eq_zero (i := (1 : ZMod p))
  · rw [SQ, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, map_one _⟩
  · rw [map_sub, map_one, M3a_aug_single, sub_self]

theorem M3a_aug_hN (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) : M3a_aug p (hN p) = 0 := by
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one (F := ZMod p) (M3a_p_ne_two p h4)
  rw [hN, map_prod]
  apply Finset.prod_eq_zero (i := b)
  · rw [NSQ, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hb⟩
  · rw [map_sub, map_one, M3a_aug_single, sub_self]

theorem M3a_aug_Nel (p : ℕ) [Fact p.Prime] : M3a_aug p (Nel p) = p := by
  rw [Nel, map_sum]
  simp only [M3a_aug_single, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one]

theorem M3a_coeff_Nel (p : ℕ) [Fact p.Prime] (k : ZMod p) : (Nel p).coeff k = 1 := by
  simp only [Nel, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem M3a_coeff_gel (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    (gel p).coeff k = quadraticChar (ZMod p) k := by
  simp only [gel, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem M3a_coeff_intCast_mul (p : ℕ) [Fact p.Prime] (Y : ℤ)
    (x : AddMonoidAlgebra ℤ (ZMod p)) (k : ZMod p) :
    ((Y : AddMonoidAlgebra ℤ (ZMod p)) * x).coeff k = Y * x.coeff k := by
  rw [AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.coeff_single_zero_mul, Int.cast_id]

theorem M3a_coeff_intCast (p : ℕ) [Fact p.Prime] (Y : ℤ) (k : ZMod p) :
    ((Y : AddMonoidAlgebra ℤ (ZMod p))).coeff k = if k = 0 then Y else 0 := by
  rw [AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Int.cast_id]
  by_cases hk : k = 0
  · rw [if_pos hk, if_pos hk.symm]
  · rw [if_neg hk, if_neg (fun h => hk h.symm)]

theorem M3a_sigma_prod (p : ℕ) [Fact p.Prime] (j : ZMod p) (hj : j ≠ 0)
    (s t : Finset (ZMod p)) (hst : ∀ a, a ∈ s ↔ j * a ∈ t) :
    M3a_sigma p j (∏ a ∈ s, (1 - AddMonoidAlgebra.single a 1)) =
      ∏ b ∈ t, (1 - AddMonoidAlgebra.single b 1) := by
  rw [map_prod]
  refine Finset.prod_equiv (Equiv.mulLeft₀ j hj) (fun a => ?_) (fun a _ => ?_)
  · rw [Equiv.mulLeft₀_apply]
    exact hst a
  · rw [map_sub, map_one, M3a_sigma_single, Equiv.mulLeft₀_apply]

theorem M3a_ne_zero_of_one (p : ℕ) [Fact p.Prime] (j : ZMod p)
    (hj : quadraticChar (ZMod p) j = 1) : j ≠ 0 := by
  intro h
  rw [h, quadraticChar_zero] at hj
  exact zero_ne_one hj

theorem M3a_ne_zero_of_neg (p : ℕ) [Fact p.Prime] (j : ZMod p)
    (hj : quadraticChar (ZMod p) j = -1) : j ≠ 0 := by
  intro h
  rw [h, quadraticChar_zero] at hj
  omega

theorem M3a_sigma_hQ_of_one (p : ℕ) [Fact p.Prime] (j : ZMod p)
    (hj : quadraticChar (ZMod p) j = 1) : M3a_sigma p j (hQ p) = hQ p := by
  rw [hQ]
  apply M3a_sigma_prod p j (M3a_ne_zero_of_one p j hj)
  intro a
  simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hj, one_mul]

theorem M3a_sigma_hN_of_one (p : ℕ) [Fact p.Prime] (j : ZMod p)
    (hj : quadraticChar (ZMod p) j = 1) : M3a_sigma p j (hN p) = hN p := by
  rw [hN]
  apply M3a_sigma_prod p j (M3a_ne_zero_of_one p j hj)
  intro a
  simp only [NSQ, Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hj, one_mul]

theorem M3a_sigma_hQ_of_neg (p : ℕ) [Fact p.Prime] (j : ZMod p)
    (hj : quadraticChar (ZMod p) j = -1) : M3a_sigma p j (hQ p) = hN p := by
  rw [hQ, hN]
  apply M3a_sigma_prod p j (M3a_ne_zero_of_neg p j hj)
  intro a
  simp only [SQ, NSQ, Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hj]
  constructor <;> intro h <;> omega

theorem M3a_sigma_hN_of_neg (p : ℕ) [Fact p.Prime] (j : ZMod p)
    (hj : quadraticChar (ZMod p) j = -1) : M3a_sigma p j (hN p) = hQ p := by
  rw [hQ, hN]
  apply M3a_sigma_prod p j (M3a_ne_zero_of_neg p j hj)
  intro a
  simp only [SQ, NSQ, Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hj]
  constructor <;> intro h <;> omega

theorem M3a_s_coeff (p : ℕ) [Fact p.Prime] (j : ZMod p) (hj : j ≠ 0) :
    (hQ p + hN p).coeff j = (hQ p + hN p).coeff 1 := by
  have hfix : M3a_sigma p j (hQ p + hN p) = hQ p + hN p := by
    rcases quadraticChar_dichotomy hj with h | h
    · rw [map_add, M3a_sigma_hQ_of_one p j h, M3a_sigma_hN_of_one p j h]
    · rw [map_add, M3a_sigma_hQ_of_neg p j h, M3a_sigma_hN_of_neg p j h, add_comm]
  have h := M3a_sigma_coeff p j hj (hQ p + hN p) 1
  rw [hfix, mul_one] at h
  exact h

theorem M3a_d_coeff (p : ℕ) [Fact p.Prime] (j : ZMod p) (hj : j ≠ 0) :
    (hN p - hQ p).coeff j = quadraticChar (ZMod p) j * (hN p - hQ p).coeff 1 := by
  have h := M3a_sigma_coeff p j hj (hN p - hQ p) 1
  rw [mul_one] at h
  rcases quadraticChar_dichotomy hj with h1 | h1
  · rw [map_sub, M3a_sigma_hQ_of_one p j h1, M3a_sigma_hN_of_one p j h1] at h
    rw [h1, one_mul]
    exact h
  · rw [map_sub, M3a_sigma_hQ_of_neg p j h1, M3a_sigma_hN_of_neg p j h1] at h
    rw [h1, ← h]
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
    ring

theorem M3a_d_coeff_zero (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) :
    (hN p - hQ p).coeff 0 = 0 := by
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one (F := ZMod p) (M3a_p_ne_two p h4)
  have h := M3a_sigma_coeff p b (M3a_ne_zero_of_neg p b hb) (hN p - hQ p) 0
  rw [mul_zero, map_sub, M3a_sigma_hQ_of_neg p b hb, M3a_sigma_hN_of_neg p b hb] at h
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply] at h ⊢
  omega

theorem M3a_decomp (p : ℕ) [Fact p.Prime] (x : AddMonoidAlgebra ℤ (ZMod p))
    (hx : ∀ j : ZMod p, j ≠ 0 → x.coeff j = x.coeff 1) :
    x = ((x.coeff 0 - x.coeff 1 : ℤ) : AddMonoidAlgebra ℤ (ZMod p)) +
        ((x.coeff 1 : ℤ) : AddMonoidAlgebra ℤ (ZMod p)) * Nel p := by
  ext k
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, M3a_coeff_intCast_mul, M3a_coeff_intCast,
    M3a_coeff_Nel]
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    ring
  · rw [if_neg hk, hx k hk]
    ring

theorem M3a_rel (p : ℕ) [Fact p.Prime] (x : AddMonoidAlgebra ℤ (ZMod p))
    (hx : ∀ j : ZMod p, j ≠ 0 → x.coeff j = x.coeff 1) (h0 : M3a_aug p x = 0) :
    x.coeff 0 - x.coeff 1 = -(x.coeff 1) * p := by
  have h := congrArg (M3a_aug p) (M3a_decomp p x hx)
  rw [h0, map_add, map_mul, map_intCast, map_intCast, M3a_aug_Nel] at h
  simp only [Int.cast_id] at h
  linarith

theorem M3a_final (p : ℕ) [Fact p.Prime] (x : AddMonoidAlgebra ℤ (ZMod p))
    (hx : ∀ j : ZMod p, j ≠ 0 → x.coeff j = x.coeff 1) (h0 : M3a_aug p x = 0) :
    x = ((-(x.coeff 1) : ℤ) : AddMonoidAlgebra ℤ (ZMod p)) *
      ((p : AddMonoidAlgebra ℤ (ZMod p)) - Nel p) := by
  have h1 := M3a_decomp p x hx
  have h2 := M3a_rel p x hx h0
  generalize x.coeff 1 = c at h1 h2 ⊢
  generalize x.coeff 0 = c0 at h1 h2
  rw [h1, h2]
  push_cast
  ring

theorem M3a (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) :
    ∃ Y Z : ℤ,
      hQ p + hN p = (Y : AddMonoidAlgebra ℤ (ZMod p)) * ((p : AddMonoidAlgebra ℤ (ZMod p)) - Nel p) ∧
      hN p - hQ p = (Z : AddMonoidAlgebra ℤ (ZMod p)) * gel p := by
  refine ⟨-((hQ p + hN p).coeff 1), (hN p - hQ p).coeff 1, ?_, ?_⟩
  · apply M3a_final p (hQ p + hN p) (fun j hj => M3a_s_coeff p j hj)
    rw [map_add, M3a_aug_hQ, M3a_aug_hN p h4, add_zero]
  · ext k
    rw [M3a_coeff_intCast_mul, M3a_coeff_gel]
    by_cases hk : k = 0
    · subst hk
      rw [M3a_d_coeff_zero p h4, quadraticChar_zero, mul_zero]
    · rw [M3a_d_coeff p k hk, mul_comm]

end M3a

/-! ## M3b -/

section M3b

/-
Plan. Let `psi = ZMod.stdAddChar` (the standard additive character of `ZMod p` with complex values)
and let `phi` be the ring homomorphism from the group ring to the complex numbers sending `[k]` to
`psi k`. Then `phi Nel = 0`, `phi gel` is the quadratic Gauss sum `g` with `g ^ 2 = p` (as
`p % 4 = 1`), and `phi hQ * phi hN` is the product of `1 - psi k` over all `k ≠ 0`, which equals `p`.
Applying `phi` to the two hypotheses gives `phi hQ + phi hN = Y * p` and `phi hN - phi hQ = Z * g`,
hence `(Y * p) ^ 2 - Z ^ 2 * p = 4 * p`, and the claim follows after dividing by `p`.
-/

/-- The ring homomorphism from the group ring to the complex numbers given by the standard
additive character of `ZMod p`. -/
noncomputable def M3b_phi (p : ℕ) [Fact p.Prime] : AddMonoidAlgebra ℤ (ZMod p) →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom ℂ) (ZMod.stdAddChar (N := p)).toMonoidHom
    (fun _ _ => Commute.all _ _)

theorem M3b_phi_single (p : ℕ) [Fact p.Prime] (k : ZMod p) (r : ℤ) :
    M3b_phi p (AddMonoidAlgebra.single k r) = (r : ℂ) * ZMod.stdAddChar k := by
  unfold M3b_phi
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  rfl

theorem M3b_one_sub_single (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    M3b_phi p (1 - AddMonoidAlgebra.single k 1) = 1 - ZMod.stdAddChar k := by
  rw [map_sub, map_one, M3b_phi_single, Int.cast_one, one_mul]

theorem M3b_char_ne_one (p : ℕ) [Fact p.Prime] :
    (ZMod.stdAddChar (N := p)) ≠ 1 := by
  have h := ZMod.isPrimitive_stdAddChar p (one_ne_zero)
  rwa [AddChar.mulShift_one] at h

-- `phi Nel` is the sum of all values of a nontrivial additive character, hence zero.
theorem M3b_phi_Nel (p : ℕ) [Fact p.Prime] : M3b_phi p (Nel p) = 0 := by
  simp only [Nel, map_sum, M3b_phi_single, Int.cast_one, one_mul]
  exact AddChar.sum_eq_zero_of_ne_one (M3b_char_ne_one p)

-- `phi gel` is the Gauss sum of the quadratic character.
theorem M3b_phi_gel (p : ℕ) [Fact p.Prime] :
    M3b_phi p (gel p) =
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar := by
  simp only [gel, map_sum, M3b_phi_single, gaussSum, MulChar.ringHomComp_apply]
  rfl

-- The square of the Gauss sum is `chi (-1) * p = p`, because `p % 4 = 1`.
theorem M3b_gauss_sq (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) :
    (M3b_phi p (gel p)) ^ 2 = (p : ℂ) := by
  rw [M3b_phi_gel]
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hne : (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective)).mpr (quadraticChar_ne_one hF)
  have hquad : ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)).IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod p)).comp _
  rw [gaussSum_sq hne hquad (ZMod.isPrimitive_stdAddChar p)]
  rw [MulChar.ringHomComp_apply, quadraticChar_neg_one hF, ZMod.card, ZMod.χ₄_nat_one_mod_four h4]
  rw [map_one, one_mul]

theorem M3b_zeta_pow (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ n = ZMod.stdAddChar ((n : ZMod p)) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_one]

-- `psi 1` is a primitive `p`-th root of unity (the standard character is injective).
theorem M3b_zeta_prim (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · rw [M3b_zeta_pow, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · intro l hl
    rw [M3b_zeta_pow, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    have h0 := ZMod.injective_stdAddChar hl
    exact (ZMod.natCast_eq_zero_iff l p).mp h0

-- The product of `1 - psi k` over the nonzero `k` equals `p`
-- (reindex by `k = i + 1`, `i < p - 1`, and use `IsPrimitiveRoot.prod_one_sub_pow_eq_order`).
theorem M3b_prod (p : ℕ) [Fact p.Prime] :
    ∏ k ∈ (Finset.univ : Finset (ZMod p)).erase 0, (1 - (ZMod.stdAddChar k : ℂ)) = p := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) (n + 1) := by
    rw [← hn]
    exact M3b_zeta_prim p
  have h := IsPrimitiveRoot.prod_one_sub_pow_eq_order hprim
  have hcast : (p : ℂ) = n + 1 := by
    rw [hn]
    push_cast
    ring
  rw [hcast, ← h]
  symm
  refine Finset.prod_bij (fun i _ => ((i + 1 : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (Nat.succ_pos i) hdvd
    rw [Finset.mem_range] at hi
    omega
  · intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hij
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · intro k hk
    rw [Finset.mem_erase] at hk
    have hk0 : k.val ≠ 0 := by
      rw [Ne, ZMod.val_eq_zero]
      exact hk.1
    refine ⟨k.val - 1, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hlt := ZMod.val_lt k
      omega
    · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), ZMod.natCast_zmod_val]
  · intro i _
    rw [M3b_zeta_pow]

-- The nonzero residues are the disjoint union of the squares and the non-squares.
theorem M3b_union (p : ℕ) [Fact p.Prime] :
    SQ p ∪ NSQ p = (Finset.univ : Finset (ZMod p)).erase 0 := by
  ext a
  simp only [SQ, NSQ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true]
  constructor
  · rintro (h | h) ha
    · rw [ha, quadraticChar_zero] at h
      omega
    · rw [ha, quadraticChar_zero] at h
      omega
  · intro ha
    exact quadraticChar_dichotomy ha

theorem M3b_disjoint (p : ℕ) [Fact p.Prime] : Disjoint (SQ p) (NSQ p) := by
  rw [SQ, NSQ, Finset.disjoint_filter]
  intro a _ h1 h2
  rw [h1] at h2
  omega

theorem M3b_phi_hQ (p : ℕ) [Fact p.Prime] :
    M3b_phi p (hQ p) = ∏ a ∈ SQ p, (1 - (ZMod.stdAddChar a : ℂ)) := by
  rw [hQ, map_prod]
  exact Finset.prod_congr rfl (fun a _ => M3b_one_sub_single p a)

theorem M3b_phi_hN (p : ℕ) [Fact p.Prime] :
    M3b_phi p (hN p) = ∏ b ∈ NSQ p, (1 - (ZMod.stdAddChar b : ℂ)) := by
  rw [hN, map_prod]
  exact Finset.prod_congr rfl (fun b _ => M3b_one_sub_single p b)

-- `phi hQ * phi hN = p`.
theorem M3b_phi_mul (p : ℕ) [Fact p.Prime] :
    M3b_phi p (hQ p) * M3b_phi p (hN p) = (p : ℂ) := by
  rw [M3b_phi_hQ, M3b_phi_hN, ← Finset.prod_union (M3b_disjoint p), M3b_union, M3b_prod]

theorem M3b (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (Y Z : ℤ)
    (h1 : hQ p + hN p = (Y : AddMonoidAlgebra ℤ (ZMod p)) * ((p : AddMonoidAlgebra ℤ (ZMod p)) - Nel p))
    (h2 : hN p - hQ p = (Z : AddMonoidAlgebra ℤ (ZMod p)) * gel p) :
    Z ^ 2 - (p : ℤ) * Y ^ 2 = -4 := by
  have e1 := congrArg (M3b_phi p) h1
  have e2 := congrArg (M3b_phi p) h2
  simp only [map_add, map_sub, map_mul, map_intCast, map_natCast, M3b_phi_Nel, sub_zero] at e1 e2
  have hg := M3b_gauss_sq p h4
  have hprod := M3b_phi_mul p
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h3 : ((Y : ℂ) * (p : ℂ)) ^ 2 - ((Z : ℂ) * M3b_phi p (gel p)) ^ 2 = 4 * (p : ℂ) := by
    rw [← e1, ← e2, ← hprod]
    ring
  rw [mul_pow, mul_pow, hg] at h3
  have key : ((Z : ℂ) ^ 2 - (p : ℂ) * (Y : ℂ) ^ 2 + 4) * (p : ℂ) = 0 := by
    linear_combination -h3
  have key2 : (Z : ℂ) ^ 2 - (p : ℂ) * (Y : ℂ) ^ 2 + 4 = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h hp0
  have hfin : ((Z ^ 2 - (p : ℤ) * Y ^ 2 : ℤ) : ℂ) = ((-4 : ℤ) : ℂ) := by
    push_cast
    linear_combination key2
  exact_mod_cast hfin

end M3b

/-! ## MT -/

section MT

/-- `X^p` divides `e^p - 1` for the truncated exponential `e` over `ZMod p`. -/
theorem MT_X_pow_dvd (p : ℕ) [Fact p.Prime] :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣ (texp p p) ^ p - 1 := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, E1 p p (fun k hk => fact_unit_p p k hk) p n hn, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    rw [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, inv_one, if_pos rfl, sub_self]
  · rw [ZMod.natCast_self, zero_pow (by omega), zero_mul, if_neg (by omega), sub_zero]

/-- In the quotient by `X^p`, the class of `e` has `p`-th power one. -/
theorem MT_pow_p (p : ℕ) [Fact p.Prime] :
    (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ p}) (texp p p)) ^ p
      = 1 := by
  have h : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ p})
      ((texp p p) ^ p - 1) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact MT_X_pow_dvd p
  rw [map_sub, map_pow, map_one, sub_eq_zero] at h
  exact h

/-- The monoid homomorphism `k ↦ (class of e)^(k.val)`. -/
noncomputable def MT_g (p : ℕ) [Fact p.Prime] :
    Multiplicative (ZMod p) →*
      (PowerSeries (ZMod p) ⧸ Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ p}) where
  toFun k := (Ideal.Quotient.mk _ (texp p p)) ^ (Multiplicative.toAdd k).val
  map_one' := by
    rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ (MT_pow_p p), pow_add]

/-- The ring homomorphism from the group ring to the quotient, sending `[k]` to `e^(k.val)`. -/
noncomputable def MT_Theta (p : ℕ) [Fact p.Prime] :
    AddMonoidAlgebra ℤ (ZMod p) →+*
      (PowerSeries (ZMod p) ⧸ Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ p}) :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _) (MT_g p) (fun _ _ => Commute.all _ _)

theorem MT_Theta_single (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    MT_Theta p (AddMonoidAlgebra.single k 1) =
      (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ p}) (texp p p))
        ^ k.val := by
  unfold MT_Theta
  rw [AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  rfl

theorem MT_Theta_one_sub (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    MT_Theta p (1 - AddMonoidAlgebra.single k 1) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ p})
        (1 - (texp p p) ^ k.val) := by
  rw [map_sub, map_one, MT_Theta_single, map_sub, map_one, map_pow]

theorem MT_Theta_hQ (p : ℕ) [Fact p.Prime] :
    MT_Theta p (hQ p) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ p})
        (∏ a ∈ SQ p, (1 - (texp p p) ^ (a.val))) := by
  unfold hQ
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl (fun a _ => MT_Theta_one_sub p a)

theorem MT_Theta_hN (p : ℕ) [Fact p.Prime] :
    MT_Theta p (hN p) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ p})
        (∏ b ∈ NSQ p, (1 - (texp p p) ^ (b.val))) := by
  unfold hN
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl (fun b _ => MT_Theta_one_sub p b)

/-- The quotient ring has characteristic `p`. -/
theorem MT_natCast_p (p : ℕ) [Fact p.Prime] :
    ((p : ℕ) : PowerSeries (ZMod p) ⧸ Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ p})
      = 0 := by
  have h : ((p : ℕ) : PowerSeries (ZMod p)) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := ZMod p)) p, ZMod.natCast_self, map_zero]
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ p})) p,
    h, map_zero]

theorem MT_intCast_zero (p : ℕ) [Fact p.Prime] (Y : ℤ) (hY : (p : ℤ) ∣ Y) :
    ((Y : ℤ) : PowerSeries (ZMod p) ⧸ Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ p})
      = 0 := by
  obtain ⟨t, rfl⟩ := hY
  rw [Int.cast_mul, Int.cast_natCast, MT_natCast_p, zero_mul]

theorem MT (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (Y : ℤ) (hY : (p : ℤ) ∣ Y)
    (h1 : hQ p + hN p = (Y : AddMonoidAlgebra ℤ (ZMod p)) * ((p : AddMonoidAlgebra ℤ (ZMod p)) - Nel p)) :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      ∏ a ∈ SQ p, (1 - (texp p p) ^ (a.val)) + ∏ b ∈ NSQ p, (1 - (texp p p) ^ (b.val)) := by
  have _ := h4
  have h := congrArg (MT_Theta p) h1
  rw [map_add, map_mul, map_intCast, MT_intCast_zero p Y hY, zero_mul, MT_Theta_hQ, MT_Theta_hN,
    ← map_add, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  exact h

end MT

/-! ## M4a -/

section M4a

/-- Products of factorwise congruent families are congruent. -/
theorem M4a_prod_congr {R : Type*} [CommRing R] (d : R) {ι : Type*} (s : Finset ι)
    (f g : ι → R) (hfg : ∀ i ∈ s, d ∣ f i - g i) :
    d ∣ ∏ i ∈ s, f i - ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, sub_self]
    exact dvd_zero d
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 : d ∣ f a - g a := hfg a (Finset.mem_insert_self a s)
    have h2 : d ∣ ∏ i ∈ s, f i - ∏ i ∈ s, g i :=
      ih (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have h3 : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i
        = (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [h3]
    exact dvd_add (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_left h2 _)

/-- Cancelling a power of `X` in a divisibility of power series. -/
theorem M4a_cancel {R : Type*} [CommRing R] (m k : ℕ) (φ : PowerSeries R)
    (h : (PowerSeries.X : PowerSeries R) ^ (m + k) ∣ PowerSeries.X ^ m * φ) :
    (PowerSeries.X : PowerSeries R) ^ k ∣ φ := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro d hd
  have h1 := h (d + m) (by omega)
  rwa [PowerSeries.coeff_X_pow_mul] at h1

/-- Each factor `1 - e^a` agrees with `-X * (a * D(aX))` modulo `X^p`. -/
theorem M4a_factor (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      (1 - (texp p p) ^ (a.val))
        - (-PowerSeries.X) * (PowerSeries.C a * PowerSeries.rescale a (Dser p p)) := by
  have hp0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  have hE : PowerSeries.coeff n ((texp p p) ^ (a.val))
      = a ^ n * ((n.factorial : ZMod p))⁻¹ := by
    have hE0 := E1 p p (fun k hk => fact_unit_p p k hk) a.val n hn
    rw [ZMod.natCast_zmod_val] at hE0
    exact hE0
  rw [map_sub, map_sub, hE]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_neg,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, inv_one, mul_one, neg_zero, zero_mul, sub_self, sub_zero]
  | succ n =>
    have h1 : PowerSeries.coeff (n + 1)
        ((-PowerSeries.X) * (PowerSeries.C a * PowerSeries.rescale a (Dser p p)))
        = -(a * (a ^ n * ((((n + 1).factorial : ZMod p))⁻¹))) := by
      rw [neg_mul, map_neg, mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_rescale, Dser, PowerSeries.coeff_mk, if_pos hn]
    rw [h1, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
    ring

/-- The product of the linearised factors. -/
theorem M4a_prod_g (p : ℕ) [Fact p.Prime] (s : Finset (ZMod p)) :
    ∏ a ∈ s, ((-PowerSeries.X) * (PowerSeries.C a * PowerSeries.rescale a (Dser p p)))
      = (-(PowerSeries.X : PowerSeries (ZMod p))) ^ s.card
        * (PowerSeries.C (∏ a ∈ s, a) * ∏ a ∈ s, PowerSeries.rescale a (Dser p p)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, map_prod]

/-- The constant coefficient of a product of rescaled copies of `D` is `1`. -/
theorem M4a_constCoeff_prod (p : ℕ) [Fact p.Prime] (s : Finset (ZMod p)) :
    PowerSeries.constantCoeff (∏ a ∈ s, PowerSeries.rescale a (Dser p p)) = 1 := by
  rw [map_prod]
  apply Finset.prod_eq_one
  intro a _
  have h1 : (0 : ℕ) + 1 < p := (Fact.out : p.Prime).one_lt
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, Dser,
    PowerSeries.coeff_mk, if_pos h1, pow_zero, one_mul, zero_add, Nat.factorial_one,
    Nat.cast_one, inv_one]

/-- Both `SQ p` and `NSQ p` have `(p - 1) / 2` elements. -/
theorem M4a_card (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) :
    (SQ p).card = (p - 1) / 2 ∧ (NSQ p).card = (p - 1) / 2 := by
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hsum : ∑ a : ZMod p, quadraticChar (ZMod p) a = 0 := quadraticChar_sum_zero hp2
  have hpt : ∀ a : ZMod p, quadraticChar (ZMod p) a
      = (if quadraticChar (ZMod p) a = 1 then (1 : ℤ) else 0)
        - (if quadraticChar (ZMod p) a = -1 then (1 : ℤ) else 0) := by
    intro a
    by_cases ha : a = 0
    · rw [ha, quadraticChar_zero]
      decide
    · rcases quadraticChar_dichotomy ha with h | h
      · rw [h]
        decide
      · rw [h]
        decide
  have hpt2 : ∀ a : ZMod p, (1 : ℤ)
      = (if quadraticChar (ZMod p) a = 1 then (1 : ℤ) else 0)
        + (if quadraticChar (ZMod p) a = -1 then (1 : ℤ) else 0)
        + (if a = 0 then (1 : ℤ) else 0) := by
    intro a
    by_cases ha : a = 0
    · rw [if_pos ha, ha, quadraticChar_zero]
      decide
    · rcases quadraticChar_dichotomy ha with h | h
      · rw [if_neg ha, h]
        decide
      · rw [if_neg ha, h]
        decide
  have e1 : ((SQ p).card : ℤ) - ((NSQ p).card : ℤ) = 0 := by
    rw [← hsum, SQ, NSQ, Finset.natCast_card_filter, Finset.natCast_card_filter,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun a _ => (hpt a).symm)
  have e2 : ((SQ p).card : ℤ) + ((NSQ p).card : ℤ) + 1 = (p : ℤ) := by
    have h0 : (∑ a : ZMod p, (if a = 0 then (1 : ℤ) else 0)) = 1 := by
      rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod p) (fun _ => (1 : ℤ)),
        if_pos (Finset.mem_univ _)]
    calc ((SQ p).card : ℤ) + ((NSQ p).card : ℤ) + 1
        = (∑ a : ZMod p, (if quadraticChar (ZMod p) a = 1 then (1 : ℤ) else 0))
          + (∑ a : ZMod p, (if quadraticChar (ZMod p) a = -1 then (1 : ℤ) else 0))
          + (∑ a : ZMod p, (if a = 0 then (1 : ℤ) else 0)) := by
          rw [h0, SQ, NSQ, Finset.natCast_card_filter, Finset.natCast_card_filter]
      _ = ∑ a : ZMod p, (1 : ℤ) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun a _ => (hpt2 a).symm)
      _ = (p : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  constructor
  · omega
  · omega

theorem M4a (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1)
    (h : (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      ∏ a ∈ SQ p, (1 - (texp p p) ^ (a.val)) + ∏ b ∈ NSQ p, (1 - (texp p p) ^ (b.val))) :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ ((p - 1) / 2 + 1) ∣ PQ p - PN p := by
  obtain ⟨hcQ, hcN⟩ := M4a_card p h4
  have hm : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  have hp : p = (p - 1) / 2 + ((p - 1) / 2 + 1) := by omega
  have hQ : (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      ∏ a ∈ SQ p, (1 - (texp p p) ^ (a.val))
        - ∏ a ∈ SQ p, ((-PowerSeries.X) * (PowerSeries.C a * PowerSeries.rescale a (Dser p p))) :=
    M4a_prod_congr _ _ _ _ (fun a _ => M4a_factor p a)
  have hN : (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      ∏ b ∈ NSQ p, (1 - (texp p p) ^ (b.val))
        - ∏ b ∈ NSQ p, ((-PowerSeries.X) * (PowerSeries.C b * PowerSeries.rescale b (Dser p p))) :=
    M4a_prod_congr _ _ _ _ (fun a _ => M4a_factor p a)
  rw [M4a_prod_g, hcQ, hm.neg_pow] at hQ
  rw [M4a_prod_g, hcN, hm.neg_pow] at hN
  have h2 : (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      PowerSeries.X ^ ((p - 1) / 2)
        * (PowerSeries.C (∏ a ∈ SQ p, a) * PQ p + PowerSeries.C (∏ b ∈ NSQ p, b) * PN p) := by
    have h5 := dvd_sub (dvd_sub h hQ) hN
    have h6 : PowerSeries.X ^ ((p - 1) / 2)
        * (PowerSeries.C (∏ a ∈ SQ p, a) * PQ p + PowerSeries.C (∏ b ∈ NSQ p, b) * PN p)
        = ∏ a ∈ SQ p, (1 - (texp p p) ^ (a.val)) + ∏ b ∈ NSQ p, (1 - (texp p p) ^ (b.val))
          - (∏ a ∈ SQ p, (1 - (texp p p) ^ (a.val))
            - PowerSeries.X ^ ((p - 1) / 2) * (PowerSeries.C (∏ a ∈ SQ p, a)
              * ∏ a ∈ SQ p, PowerSeries.rescale a (Dser p p)))
          - (∏ b ∈ NSQ p, (1 - (texp p p) ^ (b.val))
            - PowerSeries.X ^ ((p - 1) / 2) * (PowerSeries.C (∏ b ∈ NSQ p, b)
              * ∏ b ∈ NSQ p, PowerSeries.rescale b (Dser p p))) := by
      rw [PQ, PN]
      ring
    rw [h6]
    exact h5
  have h3 : (PowerSeries.X : PowerSeries (ZMod p)) ^ ((p - 1) / 2 + 1) ∣
      PowerSeries.C (∏ a ∈ SQ p, a) * PQ p + PowerSeries.C (∏ b ∈ NSQ p, b) * PN p := by
    apply M4a_cancel ((p - 1) / 2)
    rw [← hp]
    exact h2
  have h7 : (∏ a ∈ SQ p, a) + (∏ b ∈ NSQ p, b) = 0 := by
    have h8 := (PowerSeries.X_pow_dvd_iff.mp h3) 0 (Nat.succ_pos _)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_mul, map_mul,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C, PQ, PN, M4a_constCoeff_prod,
      M4a_constCoeff_prod, mul_one, mul_one] at h8
    exact h8
  have hB : (∏ b ∈ NSQ p, b) = -(∏ a ∈ SQ p, a) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h7
  have hA : (∏ a ∈ SQ p, a) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro a ha h0
    rw [SQ, Finset.mem_filter, h0, quadraticChar_zero] at ha
    exact zero_ne_one ha.2
  rw [hB, map_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub] at h3
  have h9 := Dvd.dvd.mul_left h3 (PowerSeries.C (∏ a ∈ SQ p, a)⁻¹)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h9

end M4a

/-! ## M4b -/

section M4b

/-- Derivative of a rescaled power series. -/
theorem M4b_deriv_rescale {R : Type*} [CommRing R] (a : R) (f : PowerSeries R) :
    PowerSeries.derivative R (PowerSeries.rescale a f) =
      PowerSeries.C a * PowerSeries.rescale a (PowerSeries.derivative R f) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative]
  ring

/-- Logarithmic derivative of a finite product of invertible power series. -/
theorem M4b_logderiv_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f g : ι → PowerSeries R) (hfg : ∀ i ∈ s, f i * g i = 1) :
    PowerSeries.derivative R (∏ i ∈ s, f i) =
      (∏ i ∈ s, f i) * ∑ i ∈ s, PowerSeries.derivative R (f i) * g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, mul_zero]
    exact PowerSeries.derivative_one
  | insert a s ha ih =>
    have h1 := hfg a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, h2, smul_eq_mul,
      smul_eq_mul]
    linear_combination (-((∏ i ∈ s, f i) * PowerSeries.derivative R (f a))) * h1

/-- The derivative of a series divisible by `X^(n+1)` is divisible by `X^n`. -/
theorem M4b_deriv_dvd {R : Type*} [CommRing R] (n : ℕ) (f : PowerSeries R)
    (h : (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣ f) :
    (PowerSeries.X : PowerSeries R) ^ n ∣ PowerSeries.derivative R f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro k hk
  rw [PowerSeries.coeff_derivative, h (k + 1) (by omega), zero_mul]

/-- Derivative of `∏ D(aX)` in terms of `L = D' * W`, where `W` is the inverse of `D`. -/
theorem M4b_deriv_prod {R : Type*} [CommRing R] (s : Finset R)
    (D W : PowerSeries R) (hDW : D * W = 1) :
    PowerSeries.derivative R (∏ a ∈ s, PowerSeries.rescale a D) =
      (∏ a ∈ s, PowerSeries.rescale a D) *
        ∑ a ∈ s, PowerSeries.C a *
          PowerSeries.rescale a (PowerSeries.derivative R D * W) := by
  rw [M4b_logderiv_prod s (fun a => PowerSeries.rescale a D) (fun a => PowerSeries.rescale a W)
    (fun a _ => by rw [← map_mul, hDW, map_one])]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [M4b_deriv_rescale, map_mul, mul_assoc]

/-- `∏ D(aX)` is invertible. -/
theorem M4b_prod_unit {R : Type*} [CommRing R] (s : Finset R)
    (D W : PowerSeries R) (hDW : D * W = 1) :
    (∏ a ∈ s, PowerSeries.rescale a D) * (∏ a ∈ s, PowerSeries.rescale a W) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun a _ => ?_)
  rw [← map_mul, hDW, map_one]

/-- Coefficients of `∑ a * L(aX)`. -/
theorem M4b_coeff_sum {R : Type*} [CommRing R] (s : Finset R) (L : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (∑ a ∈ s, PowerSeries.C a * PowerSeries.rescale a L) =
      (∑ a ∈ s, a ^ (n + 1)) * PowerSeries.coeff n L := by
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, pow_succ]
  ring

/-- Comparing logarithmic derivatives, in general form. -/
theorem M4b_step3 {R : Type*} [CommRing R] (s t : Finset R) (D W : PowerSeries R)
    (hDW : D * W = 1) (k : ℕ)
    (h : (PowerSeries.X : PowerSeries R) ^ (k + 1 + 1) ∣
      ∏ a ∈ s, PowerSeries.rescale a D - ∏ b ∈ t, PowerSeries.rescale b D) :
    ((∑ a ∈ s, a ^ (k + 1)) - (∑ b ∈ t, b ^ (k + 1))) *
      PowerSeries.coeff k (PowerSeries.derivative R D * W) = 0 := by
  have hP := M4b_deriv_prod s D W hDW
  have hQ := M4b_deriv_prod t D W hDW
  have hu := M4b_prod_unit s D W hDW
  have h1 := M4b_deriv_dvd (k + 1) _ h
  rw [Derivation.map_sub, hP, hQ] at h1
  have h2 := Dvd.dvd.mul_right ((pow_dvd_pow (PowerSeries.X : PowerSeries R)
    (Nat.le_succ (k + 1))).trans h)
    (∑ b ∈ t, PowerSeries.C b * PowerSeries.rescale b (PowerSeries.derivative R D * W))
  have h3 := dvd_sub h1 h2
  have h4 := Dvd.dvd.mul_left h3 (∏ a ∈ s, PowerSeries.rescale a W)
  have h5 : (∏ a ∈ s, PowerSeries.rescale a W) *
      ((∏ a ∈ s, PowerSeries.rescale a D) *
          (∑ a ∈ s, PowerSeries.C a * PowerSeries.rescale a (PowerSeries.derivative R D * W)) -
        (∏ b ∈ t, PowerSeries.rescale b D) *
          (∑ b ∈ t, PowerSeries.C b * PowerSeries.rescale b (PowerSeries.derivative R D * W)) -
        (∏ a ∈ s, PowerSeries.rescale a D - ∏ b ∈ t, PowerSeries.rescale b D) *
          (∑ b ∈ t, PowerSeries.C b * PowerSeries.rescale b (PowerSeries.derivative R D * W))) =
      (∑ a ∈ s, PowerSeries.C a * PowerSeries.rescale a (PowerSeries.derivative R D * W)) -
        (∑ b ∈ t, PowerSeries.C b * PowerSeries.rescale b (PowerSeries.derivative R D * W)) := by
    linear_combination
      ((∑ a ∈ s, PowerSeries.C a * PowerSeries.rescale a (PowerSeries.derivative R D * W)) -
        (∑ b ∈ t, PowerSeries.C b * PowerSeries.rescale b (PowerSeries.derivative R D * W))) * hu
  rw [h5, PowerSeries.X_pow_dvd_iff] at h4
  have h6 := h4 k (Nat.lt_succ_self k)
  rw [map_sub, M4b_coeff_sum, M4b_coeff_sum, ← sub_mul] at h6
  exact h6

/-- Euler's criterion in the form needed here. -/
theorem M4b_half (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (a : ZMod p) :
    ((quadraticChar (ZMod p) a : ℤ) : ZMod p) = a ^ ((p - 1) / 2) := by
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have h := quadraticChar_eq_pow_of_char_ne_two' hF a
  rw [ZMod.card] at h
  have h2 : p / 2 = (p - 1) / 2 := by omega
  rw [h2] at h
  exact h

theorem M4b_pow_SQ (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (a : ZMod p) (ha : a ∈ SQ p) :
    a ^ ((p - 1) / 2) = 1 := by
  have h := M4b_half p h4 a
  simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rw [ha, Int.cast_one] at h
  exact h.symm

theorem M4b_pow_NSQ (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (b : ZMod p) (hb : b ∈ NSQ p) :
    b ^ ((p - 1) / 2) = -1 := by
  have h := M4b_half p h4 b
  simp only [NSQ, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rw [hb, Int.cast_neg, Int.cast_one] at h
  exact h.symm

/-- Squares and non-squares together are the `p - 1` nonzero classes. -/
theorem M4b_card (p : ℕ) [Fact p.Prime] : (SQ p).card + (NSQ p).card = p - 1 := by
  have hdisj : Disjoint (SQ p) (NSQ p) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [SQ, NSQ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha] at hb
    exact absurd hb (by decide)
  have hunion : SQ p ∪ NSQ p = Finset.univ.erase 0 := by
    ext a
    simp only [SQ, NSQ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (h | h) ha
      · rw [ha, quadraticChar_zero] at h
        exact absurd h (by decide)
      · rw [ha, quadraticChar_zero] at h
        exact absurd h (by decide)
    · intro ha
      exact quadraticChar_dichotomy ha
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- The bracket `∑_{SQ} a^m - ∑_{NSQ} b^m` equals `p - 1 = -1`. -/
theorem M4b_bracket (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) :
    (∑ a ∈ SQ p, a ^ ((p - 1) / 2)) - (∑ b ∈ NSQ p, b ^ ((p - 1) / 2)) = (-1 : ZMod p) := by
  rw [Finset.sum_congr rfl (fun a ha => M4b_pow_SQ p h4 a ha),
    Finset.sum_congr rfl (fun b hb => M4b_pow_NSQ p h4 b hb)]
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg, mul_one,
    sub_neg_eq_add, ← Nat.cast_add, M4b_card]
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem M4b_fact_ne (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n < p) :
    (n.factorial : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have h2 := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp h
  omega

theorem M4b_coeff_Dser (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n + 1 < p) :
    PowerSeries.coeff n (Dser p p) = (((n + 1).factorial : ZMod p))⁻¹ := by
  rw [Dser, PowerSeries.coeff_mk, if_pos hn]

/-- The differential equation of `D = (e - 1)/X`, truncated:
`X D' = 1 + X D - D` modulo `X^(p-1)`. -/
theorem M4b_XD (p : ℕ) [Fact p.Prime] :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) ∣
      PowerSeries.X * PowerSeries.derivative (ZMod p) (Dser p p) -
        (1 + PowerSeries.X * Dser p p - Dser p p) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rcases n with _ | k
  · rw [map_sub, map_sub, map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_zero_one, M4b_coeff_Dser p 0 (by omega)]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, add_zero, sub_self]
  · rw [map_sub, map_sub, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k),
      M4b_coeff_Dser p (k + 1) (by omega), M4b_coeff_Dser p k (by omega)]
    have h1 : ((k + 1).factorial : ZMod p) ≠ 0 := M4b_fact_ne p (k + 1) (by omega)
    have h2 : ((k + 1 + 1).factorial : ZMod p) ≠ 0 := M4b_fact_ne p (k + 1 + 1) (by omega)
    have h3 : ((k + 1 + 1).factorial : ZMod p) =
        ((k : ZMod p) + 1 + 1) * ((k + 1).factorial : ZMod p) := by
      rw [Nat.factorial_succ (k + 1)]
      push_cast
      ring
    have h5 : (k : ZMod p) + 1 + 1 ≠ 0 := by
      intro h0
      rw [h3, h0, zero_mul] at h2
      exact h2 rfl
    have h6 : (((k + 1).factorial : ZMod p))⁻¹ =
        ((k : ZMod p) + 1 + 1) *
          (((k : ZMod p) + 1 + 1) * ((k + 1).factorial : ZMod p))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h5, one_mul]
    rw [h3]
    linear_combination (-1 : ZMod p) * h6

/-- `coeff k (D' * W) = coeff (k+1) W` in the relevant range. -/
theorem M4b_coeff_LW (p : ℕ) [Fact p.Prime] (W : PowerSeries (ZMod p))
    (hW : Dser p p * W = 1) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < p - 1) :
    PowerSeries.coeff k (PowerSeries.derivative (ZMod p) (Dser p p) * W) =
      PowerSeries.coeff (k + 1) W := by
  obtain ⟨V, hV⟩ := M4b_XD p
  have h1 : PowerSeries.X * (PowerSeries.derivative (ZMod p) (Dser p p) * W) =
      W + PowerSeries.X - 1 + PowerSeries.X ^ (p - 1) * (V * W) := by
    linear_combination W * hV + (PowerSeries.X - 1) * hW
  have h2 := congrArg (PowerSeries.coeff (k + 1)) h1
  rw [PowerSeries.coeff_succ_X_mul, map_add, map_sub, map_add, PowerSeries.coeff_X_pow_mul',
    if_neg (by omega), PowerSeries.coeff_X, if_neg (by omega), PowerSeries.coeff_one,
    if_neg (by omega), add_zero, add_zero, sub_zero] at h2
  exact h2

theorem M4b (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1)
    (h : (PowerSeries.X : PowerSeries (ZMod p)) ^ ((p - 1) / 2 + 1) ∣ PQ p - PN p) : BC p := by
  intro W hW
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨k, hk⟩ : ∃ k, (p - 1) / 2 = k + 1 := ⟨(p - 1) / 2 - 1, by omega⟩
  have h' : (PowerSeries.X : PowerSeries (ZMod p)) ^ (k + 1 + 1) ∣
      ∏ a ∈ SQ p, PowerSeries.rescale a (Dser p p) -
        ∏ b ∈ NSQ p, PowerSeries.rescale b (Dser p p) := by
    rw [hk] at h
    exact h
  have h3 := M4b_step3 (SQ p) (NSQ p) (Dser p p) W hW k h'
  have hb := M4b_bracket p h4
  rw [hk] at hb
  rw [hb, neg_one_mul, neg_eq_zero] at h3
  rw [hk, ← M4b_coeff_LW p W hW k (by omega) (by omega)]
  exact h3

end M4b

/-! ## M5 -/

section M5

/-- `(p : ℤ)` is positive for a prime `p`. -/
theorem M5_d_pos (p : ℕ) [Fact p.Prime] : (0 : ℤ) < (p : ℤ) := by
  exact_mod_cast (Fact.out : p.Prime).pos

/-- `(p : ℤ)` is not a square for a prime `p`. -/
theorem M5_d_nonsq (p : ℕ) [Fact p.Prime] : ¬ IsSquare (p : ℤ) :=
  (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_isSquare

/-- Mod `p`, the `x`-coordinate of a power is the power of the `x`-coordinate. -/
theorem M5_pow_x_cast (p : ℕ) [Fact p.Prime] (a : Pell.Solution₁ (p : ℤ)) (n : ℕ) :
    (((a ^ n).x : ℤ) : ZMod p) = ((a.x : ℤ) : ZMod p) ^ n := by
  induction n with
  | zero => simp only [pow_zero, Pell.Solution₁.x_one, Int.cast_one]
  | succ n ih =>
    rw [pow_succ a n, Pell.Solution₁.x_mul, Int.cast_add, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, ih]
    ring

/-- Mod `p`, the `y`-coordinate of the `(n+1)`-st power is `(n+1) * x^n * y`. -/
theorem M5_pow_y_cast (p : ℕ) [Fact p.Prime] (a : Pell.Solution₁ (p : ℤ)) (n : ℕ) :
    (((a ^ (n + 1)).y : ℤ) : ZMod p) =
      ((n : ZMod p) + 1) * ((a.x : ℤ) : ZMod p) ^ n * ((a.y : ℤ) : ZMod p) := by
  induction n with
  | zero => simp only [zero_add, pow_one, Nat.cast_zero, pow_zero, mul_one, one_mul]
  | succ n ih =>
    rw [pow_succ a (n + 1), Pell.Solution₁.y_mul, Int.cast_add, Int.cast_mul, Int.cast_mul,
      ih, M5_pow_x_cast, Nat.cast_add, Nat.cast_one]
    ring

/-- Growth of the powers of the fundamental solution. -/
theorem M5_pow_x_ge (p : ℕ) [Fact p.Prime] (a : Pell.Solution₁ (p : ℤ))
    (ha : Pell.IsFundamental a) (n : ℕ) :
    (2 : ℤ) ^ n ≤ (a ^ n).x ∧ 0 ≤ (a ^ n).y := by
  induction n with
  | zero =>
    simp only [pow_zero, Pell.Solution₁.x_one, Pell.Solution₁.y_one, le_refl, and_self]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h1 : (1 : ℤ) < a.x := ha.1
    have h2 : (0 : ℤ) < a.y := ha.2.1
    have hd : (0 : ℤ) < (p : ℤ) := M5_d_pos p
    have hpow : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    have hx0 : (0 : ℤ) < (a ^ n).x := lt_of_lt_of_le hpow ih1
    rw [pow_succ a n, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    constructor
    · have h3 : (0 : ℤ) ≤ (p : ℤ) * ((a ^ n).y * a.y) :=
        mul_nonneg hd.le (mul_nonneg ih2 h2.le)
      have h4 : (2 : ℤ) ^ n * 2 ≤ (a ^ n).x * a.x :=
        mul_le_mul ih1 (by linarith) (by norm_num) hx0.le
      rw [pow_succ (2 : ℤ) n]
      linarith
    · exact add_nonneg (mul_nonneg hx0.le h2.le) (mul_nonneg ih2 (by linarith))

/-- If `p` divides the `y`-coordinate of `a`, it divides the `y`-coordinate of all powers. -/
theorem M5_pow_y_dvd (p : ℕ) [Fact p.Prime] (a : Pell.Solution₁ (p : ℤ))
    (h : (p : ℤ) ∣ a.y) (n : ℕ) : (p : ℤ) ∣ (a ^ n).y := by
  induction n with
  | zero => simp only [pow_zero, Pell.Solution₁.y_one, dvd_zero]
  | succ n ih =>
    rw [pow_succ a n, Pell.Solution₁.y_mul]
    exact dvd_add (Dvd.dvd.mul_left h _) (Dvd.dvd.mul_right ih _)

/-- Same for integer powers. -/
theorem M5_zpow_y_dvd (p : ℕ) [Fact p.Prime] (a : Pell.Solution₁ (p : ℤ))
    (h : (p : ℤ) ∣ a.y) (n : ℤ) : (p : ℤ) ∣ (a ^ n).y := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact M5_pow_y_dvd p a h n
  | negSucc n =>
    rw [zpow_negSucc, Pell.Solution₁.y_inv]
    exact (dvd_neg).mpr (M5_pow_y_dvd p a h (n + 1))

/-- If `p` divides the `y`-coordinate of the fundamental solution, it divides the
`y`-coordinate of every solution. -/
theorem M5_all_y_dvd (p : ℕ) [Fact p.Prime] (a₁ : Pell.Solution₁ (p : ℤ))
    (ha₁ : Pell.IsFundamental a₁) (h : (p : ℤ) ∣ a₁.y) (s : Pell.Solution₁ (p : ℤ)) :
    (p : ℤ) ∣ s.y := by
  obtain ⟨n, hn | hn⟩ := ha₁.eq_zpow_or_neg_zpow s
  · rw [hn]
    exact M5_zpow_y_dvd p a₁ h n
  · rw [hn, Pell.Solution₁.y_neg]
    exact (dvd_neg).mpr (M5_zpow_y_dvd p a₁ h n)

/-- The certificate forces `p` to divide the `y`-coordinate of the fundamental solution. -/
theorem M5_fund_y_dvd (p : ℕ) [Fact p.Prime]
    (x y B : ℕ) (hxy : x * x + 1 = p * (y * y)) (hpy : p ∣ y) (hy : 0 < y) (hx : x < 2 ^ B)
    (hB : 2 * B + 2 ≤ p) (a₁ : Pell.Solution₁ (p : ℤ)) (ha₁ : Pell.IsFundamental a₁) :
    (p : ℤ) ∣ a₁.y := by
  have hp : p.Prime := Fact.out
  have hxyZ : (x : ℤ) * x + 1 = (p : ℤ) * ((y : ℤ) * y) := by exact_mod_cast hxy
  have hprop : ((x : ℤ) ^ 2 + (p : ℤ) * (y : ℤ) ^ 2) ^ 2
      - (p : ℤ) * (2 * (x : ℤ) * (y : ℤ)) ^ 2 = 1 := by
    linear_combination ((x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 - 1) * hxyZ
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hyZ : (1 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy
  have hxZ : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
  have hy2 : (1 : ℤ) ≤ (y : ℤ) ^ 2 := by nlinarith
  have hpy2 : (2 : ℤ) ≤ (p : ℤ) * (y : ℤ) ^ 2 := by nlinarith
  have hx2 : (0 : ℤ) ≤ (x : ℤ) ^ 2 := sq_nonneg _
  have hsx : 0 < (Pell.Solution₁.mk ((x : ℤ) ^ 2 + (p : ℤ) * (y : ℤ) ^ 2)
      (2 * (x : ℤ) * (y : ℤ)) hprop).x := by
    rw [Pell.Solution₁.x_mk]
    linarith
  have hsy : 0 ≤ (Pell.Solution₁.mk ((x : ℤ) ^ 2 + (p : ℤ) * (y : ℤ) ^ 2)
      (2 * (x : ℤ) * (y : ℤ)) hprop).y := by
    rw [Pell.Solution₁.y_mk]
    have : (0 : ℤ) ≤ (x : ℤ) * (y : ℤ) := mul_nonneg hxZ (by linarith)
    linarith
  obtain ⟨n, hn⟩ := ha₁.eq_pow_of_nonneg hsx hsy
  have hnx : (a₁ ^ n).x = (x : ℤ) ^ 2 + (p : ℤ) * (y : ℤ) ^ 2 := by
    rw [← hn, Pell.Solution₁.x_mk]
  have hny : (a₁ ^ n).y = 2 * (x : ℤ) * (y : ℤ) := by
    rw [← hn, Pell.Solution₁.y_mk]
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Pell.Solution₁.x_one] at hnx
    linarith
  have hn_lt : n < p := by
    have h1 : (2 : ℤ) ^ n ≤ (a₁ ^ n).x := (M5_pow_x_ge p a₁ ha₁ n).1
    have hxB : (x : ℤ) < (2 : ℤ) ^ B := by exact_mod_cast hx
    have hx2B : (x : ℤ) ^ 2 < ((2 : ℤ) ^ B) ^ 2 := pow_lt_pow_left₀ hxB hxZ two_ne_zero
    have he : (2 : ℤ) ^ (2 * B + 2) = 4 * ((2 : ℤ) ^ B) ^ 2 := by ring
    have hpe : (p : ℤ) * (y : ℤ) ^ 2 = (x : ℤ) ^ 2 + 1 := by
      rw [sq, sq]
      linarith
    have h3 : (2 : ℤ) ^ n < (2 : ℤ) ^ (2 * B + 2) := by
      rw [he]
      linarith
    have h5 : n < 2 * B + 2 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp h3
    omega
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  subst hk
  have hy0 : ((y : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff y p).mpr hpy
  have hcast : (((a₁ ^ (k + 1)).y : ℤ) : ZMod p) = 0 := by
    rw [hny, Int.cast_mul, Int.cast_natCast, hy0, mul_zero]
  rw [M5_pow_y_cast] at hcast
  have hk1 : ((k : ZMod p) + 1) ≠ 0 := by
    have h1 : (((k + 1 : ℕ)) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd (Nat.succ_pos k) hdvd
      omega
    rwa [Nat.cast_add, Nat.cast_one] at h1
  have hX : ((a₁.x : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h : (((a₁.x ^ 2 - (p : ℤ) * a₁.y ^ 2 : ℤ)) : ZMod p) = ((1 : ℤ) : ZMod p) := by
      rw [a₁.prop]
    rw [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, h0,
      Int.cast_one, zero_mul, sub_zero, zero_pow two_ne_zero] at h
    exact zero_ne_one h
  have hXk : ((a₁.x : ℤ) : ZMod p) ^ k ≠ 0 := pow_ne_zero k hX
  have hY0 : ((a₁.y : ℤ) : ZMod p) = 0 := by
    rcases mul_eq_zero.mp hcast with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hk1
      · exact absurd h hXk
    · exact h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hY0

/-- `T * (T^2 - 3)` is even. -/
theorem M5_even1 (T : ℤ) : (2 : ℤ) ∣ T * (T ^ 2 - 3) := by
  rcases Int.even_or_odd T with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (T ^ 2 - 3), by rw [hk]; ring⟩
  · exact ⟨T * (2 * k ^ 2 + 2 * k - 1), by rw [hk]; ring⟩

/-- `Z * Y * ((Z^2 + 2)^2 - 1)` is even. -/
theorem M5_even2 (Z Y : ℤ) : (2 : ℤ) ∣ Z * Y * ((Z ^ 2 + 2) ^ 2 - 1) := by
  rcases Int.even_or_odd Z with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * Y * ((Z ^ 2 + 2) ^ 2 - 1), by rw [hk]; ring⟩
  · exact ⟨Z * Y * ((2 * k ^ 2 + 2 * k + 1) * (Z ^ 2 + 3)), by rw [hk]; ring⟩

/-- From a solution of `Z^2 - p Y^2 = -4` we get a solution of the Pell equation with
`y`-coordinate `Z * Y * ((Z^2 + 2)^2 - 1) / 2` (the sixth power of the unit `(Z + Y √p)/2`). -/
theorem M5_exists_sol (p : ℕ) (Y Z : ℤ) (hZY : Z ^ 2 - (p : ℤ) * Y ^ 2 = -4) :
    ∃ c₁ c₂ : ℤ, c₁ ^ 2 - (p : ℤ) * c₂ ^ 2 = 1 ∧
      2 * c₂ = Z * Y * ((Z ^ 2 + 2) ^ 2 - 1) := by
  have hT : (Z ^ 2 + 2) ^ 2 - (p : ℤ) * (Z * Y) ^ 2 = 4 := by
    linear_combination (Z ^ 2) * hZY
  obtain ⟨c₁, hc₁⟩ := M5_even1 (Z ^ 2 + 2)
  obtain ⟨c₂, hc₂⟩ := M5_even2 Z Y
  refine ⟨c₁, c₂, ?_, hc₂.symm⟩
  have h4 : 4 * (c₁ ^ 2 - (p : ℤ) * c₂ ^ 2) = 4 * 1 := by
    linear_combination (-((Z ^ 2 + 2) * ((Z ^ 2 + 2) ^ 2 - 3) + 2 * c₁)) * hc₁
      + ((p : ℤ) * (Z * Y * ((Z ^ 2 + 2) ^ 2 - 1) + 2 * c₂)) * hc₂
      + ((Z ^ 2 + 2) ^ 2 - 1) ^ 2 * hT
  exact mul_left_cancel₀ (by norm_num) h4

theorem M5 (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (Y Z : ℤ) (hZY : Z ^ 2 - (p : ℤ) * Y ^ 2 = -4)
    (x y B : ℕ) (hxy : x * x + 1 = p * (y * y)) (hpy : p ∣ y) (hy : 0 < y) (hx : x < 2 ^ B)
    (hB : 2 * B + 2 ≤ p) : (p : ℤ) ∣ Y := by
  have hp : p.Prime := Fact.out
  have hp5 : (5 : ℤ) ≤ (p : ℤ) := by
    have h2 := hp.two_le
    have h5 : 5 ≤ p := by omega
    exact_mod_cast h5
  obtain ⟨a₁, ha₁⟩ := Pell.IsFundamental.exists_of_not_isSquare (M5_d_pos p) (M5_d_nonsq p)
  have hfy : (p : ℤ) ∣ a₁.y := M5_fund_y_dvd p x y B hxy hpy hy hx hB a₁ ha₁
  obtain ⟨c₁, c₂, hc, h2c⟩ := M5_exists_sol p Y Z hZY
  have hdvd : (p : ℤ) ∣ c₂ := by
    have h := M5_all_y_dvd p a₁ ha₁ hfy (Pell.Solution₁.mk c₁ c₂ hc)
    rwa [Pell.Solution₁.y_mk] at h
  have hdvd2 : (p : ℤ) ∣ Z * Y * ((Z ^ 2 + 2) ^ 2 - 1) := by
    rw [← h2c]
    exact Dvd.dvd.mul_left hdvd 2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnZ : ¬ (p : ℤ) ∣ Z := by
    intro hZ
    have h4d : (p : ℤ) ∣ 4 := by
      have h1 : (p : ℤ) ∣ Z ^ 2 - (p : ℤ) * Y ^ 2 :=
        dvd_sub (Dvd.dvd.pow hZ two_ne_zero) (dvd_mul_right _ _)
      rw [hZY] at h1
      exact (dvd_neg).mp h1
    have h5 : (p : ℤ) ≤ 4 := Int.le_of_dvd (by norm_num) h4d
    linarith
  have hnT : ¬ (p : ℤ) ∣ (Z ^ 2 + 2) ^ 2 - 1 := by
    intro hT
    have h3 : (p : ℤ) ∣ 3 := by
      have e : (3 : ℤ) = ((Z ^ 2 + 2) ^ 2 - 1) - (p : ℤ) * ((p : ℤ) * Y ^ 4 - 4 * Y ^ 2) := by
        linear_combination (-(Z ^ 2 + (p : ℤ) * Y ^ 2)) * hZY
      rw [e]
      exact dvd_sub hT (dvd_mul_right _ _)
    have h5 : (p : ℤ) ≤ 3 := Int.le_of_dvd (by norm_num) h3
    linarith
  rcases hpZ.dvd_or_dvd hdvd2 with h | h
  · rcases hpZ.dvd_or_dvd h with h | h
    · exact absurd h hnZ
    · exact h
  · exact absurd h hnT

end M5

/-! ### Assembly for a general prime -/

theorem main_of_cert (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1)
    (x y B : ℕ) (hxy : x * x + 1 = p * (y * y)) (hpy : p ∣ y) (hy : 0 < y) (hx : x < 2 ^ B)
    (hB : 2 * B + 2 ≤ p) :
    p ^ 2 ∣ OMA.S_mo_313312.prodQR p + OMA.S_mo_313312.prodQNR p := by
  obtain ⟨Y, Z, h1, h2⟩ := M3a p h4
  have hpell := M3b p h4 Y Z h1 h2
  have hY : (p : ℤ) ∣ Y := M5 p h4 Y Z hpell x y B hxy hpy hy hx hB
  exact M1 p h4 (M2 p h4 (M4b p h4 (M4a p h4 (MT p h4 Y hY h1))))

/-! ### Primality of p = 331914313984493 (Lucas test, with a Pratt certificate) -/

/-- Binary modular exponentiation with fuel: `pmAux m f b e acc % m = acc * b^e % m` when `e < 2^f`. -/
def pmAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc => pmAux m f (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

theorem pmAux_spec (m : ℕ) :
    ∀ f b e acc : ℕ, e < 2 ^ f → pmAux m f b e acc % m = acc * b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [pmAux]
  | succ f ih =>
    intro b e acc he
    have he2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at he
      omega
    have key : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      conv_lhs => rw [← Nat.div_add_mod e 2]
      rw [pow_add, pow_mul, pow_two]
    rw [pmAux, ih _ _ _ he2, key]
    by_cases h : e % 2 = 1
    · rw [if_pos h, h, pow_one]
      have h3 : (acc * b % m) * (b * b % m) ^ (e / 2) ≡ acc * b * (b * b) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul (Nat.mod_modEq _ _) ((Nat.mod_modEq _ _).pow _)
      rw [show acc * ((b * b) ^ (e / 2) * b) = acc * b * (b * b) ^ (e / 2) by ring]
      exact h3
    · have h0 : e % 2 = 0 := by omega
      rw [if_neg h, h0, pow_zero, mul_one]
      exact Nat.ModEq.mul_left _ ((Nat.mod_modEq _ _).pow _)

theorem pm_pow_eq_one (p a e f : ℕ) (he : e < 2 ^ f) (h : pmAux p f a e 1 % p = 1 % p) :
    ((a : ℕ) : ZMod p) ^ e = 1 := by
  have h1 : a ^ e % p = 1 % p := by rw [← h, pmAux_spec p f a e 1 he, one_mul]
  have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p).mpr h1
  simpa using h2

theorem pm_pow_ne_one (p a e f : ℕ) (he : e < 2 ^ f) (h : pmAux p f a e 1 % p ≠ 1 % p) :
    ((a : ℕ) : ZMod p) ^ e ≠ 1 := by
  intro hc
  apply h
  have h2 : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hc
  have h1 := (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p).mp h2
  rw [pmAux_spec p f a e 1 he, one_mul]
  exact h1

theorem prime_q1 : Nat.Prime 2242664283679 := by
  have h4591 : Nat.Prime 4591 := by norm_num
  have h68821 : Nat.Prime 68821 := by norm_num
  refine lucas_primality 2242664283679 ((3 : ℕ) : ZMod 2242664283679) ?_ ?_
  · exact pm_pow_eq_one 2242664283679 3 (2242664283679 - 1) 42 (by norm_num) (by decide +kernel)
  · intro q hq hdvd
    have hfac : (2242664283679 - 1 : ℕ) = 2 * (3 * (7 * (13 * (13 * (4591 * 68821))))) := by norm_num
    rw [hfac] at hdvd
    have hcases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 13 ∨ q = 4591 ∨ q = 68821 := by
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h4591).mp h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq h68821).mp h)))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pm_pow_ne_one 2242664283679 3 _ 42 (by norm_num) (by decide +kernel)
    · exact pm_pow_ne_one 2242664283679 3 _ 42 (by norm_num) (by decide +kernel)
    · exact pm_pow_ne_one 2242664283679 3 _ 42 (by norm_num) (by decide +kernel)
    · exact pm_pow_ne_one 2242664283679 3 _ 42 (by norm_num) (by decide +kernel)
    · exact pm_pow_ne_one 2242664283679 3 _ 42 (by norm_num) (by decide +kernel)
    · exact pm_pow_ne_one 2242664283679 3 _ 42 (by norm_num) (by decide +kernel)

theorem prime_p0 : Nat.Prime 331914313984493 := by
  refine lucas_primality 331914313984493 ((2 : ℕ) : ZMod 331914313984493) ?_ ?_
  · exact pm_pow_eq_one 331914313984493 2 (331914313984493 - 1) 49 (by norm_num) (by decide +kernel)
  · intro q hq hdvd
    have hfac : (331914313984493 - 1 : ℕ) = 2 * (2 * (37 * 2242664283679)) := by norm_num
    rw [hfac] at hdvd
    have hcases : q = 2 ∨ q = 37 ∨ q = 2242664283679 := by
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_q1).mp h))
    rcases hcases with rfl | rfl | rfl
    · exact pm_pow_ne_one 331914313984493 2 _ 49 (by norm_num) (by decide +kernel)
    · exact pm_pow_ne_one 331914313984493 2 _ 49 (by norm_num) (by decide +kernel)
    · exact pm_pow_ne_one 331914313984493 2 _ 49 (by norm_num) (by decide +kernel)

/-! ### The unit certificate

`(x, y) = u16` below satisfies `x^2 + 1 = p y^2` and `p ∣ y` for `p = 331914313984493`; `x` and `y` have about
2.3 million decimal digits. The theorem `cert` checks exactly this, together with `0 < y` and `x < 2^7619870`;
nothing else about the pair is used. That this prime admits such a unit is the discovery of A. Reinhart
(arXiv:2410.21864); the pair itself was recomputed for this file from the continued fraction of `√p`.
Background, computed outside Lean and neither checked nor needed here: `x + y√p` is the least positive
solution of `x^2 - p y^2 = -1` (the convergent at the end of the first period, of length 4453237).
The pair is given in compact representation: `u0` is a convergent of the continued fraction of `√p`, and each
step squares and corrects by a small factor: `u_{i+1} = u_i^2 * (a + b√p) / dd` (the divisions happen to be
exact, which is not needed either: `cert` is checked on the resulting numbers themselves). -/

/-- One step: `(t.1 + t.2 √p)^2 * (a + b √p) / dd`, coordinatewise. -/
def stp (t : ℕ × ℕ) (a b dd : ℕ) : ℕ × ℕ :=
  (((t.1 * t.1 + 331914313984493 * (t.2 * t.2)) * a + 2 * (t.1 * t.2) * 331914313984493 * b) / dd,
   ((t.1 * t.1 + 331914313984493 * (t.2 * t.2)) * b + 2 * (t.1 * t.2) * a) / dd)

def u0 : ℕ × ℕ := (5389238204983375635292115484152899, 295811047199376685204540697)
def u1 : ℕ × ℕ := stp u0 14214340627402 780214 1289669124496
def u2 : ℕ × ℕ := stp u1 46780591284349 2567750 67953956809561
def u3 : ℕ × ℕ := stp u2 113354766786017 6221954 10749604838281
def u4 : ℕ × ℕ := stp u3 39780731046924 2183533 19265260986841
def u5 : ℕ × ℕ := stp u4 37208076915829 2042322 11594971609321
def u6 : ℕ × ℕ := stp u5 160469285855839 8808033 94252040305801
def u7 : ℕ × ℕ := stp u6 40512404150530 2223694 28282783240336
def u8 : ℕ × ℕ := stp u7 352376354419793 19341661 117139854049
def u9 : ℕ × ℕ := stp u8 551715209394198 30283214 13508594563216
def u10 : ℕ × ℕ := stp u9 14722801169241 808123 10556579329921
def u11 : ℕ × ℕ := stp u10 63680926874900 3495396 1162506614416
def u12 : ℕ × ℕ := stp u11 11358479363094 623458 76138468624
def u13 : ℕ × ℕ := stp u12 9561128875491 524803 4865072787481
def u14 : ℕ × ℕ := stp u13 221043246943386 12132890 122396075852176
def u15 : ℕ × ℕ := stp u14 8601526047731 472131 132511288441
def u16 : ℕ × ℕ := stp u15 8531111468578 468266 4318366612624

theorem cert :
    (u16).1 * (u16).1 + 1 = 331914313984493 * ((u16).2 * (u16).2) ∧
      (u16).2 % 331914313984493 = 0 ∧ 0 < (u16).2 ∧ (u16).1 < 2 ^ 7619870 := by
  decide +kernel

end AAC

theorem OMA.solution : type_of% @OMA.S_mo_313312.main := by
  have : Fact (Nat.Prime 331914313984493) := ⟨AAC.prime_p0⟩
  exact ⟨331914313984493, AAC.prime_p0, by norm_num,
    AAC.main_of_cert 331914313984493 (by norm_num) (AAC.u16).1 (AAC.u16).2 7619870 AAC.cert.1
      (Nat.dvd_of_mod_eq_zero AAC.cert.2.1) AAC.cert.2.2.1 AAC.cert.2.2.2 (by norm_num)⟩
