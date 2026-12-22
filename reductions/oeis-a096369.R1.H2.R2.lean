import OMAReductions.R_oeis_a096369_R1

-- Reduction oeis-a096369.R1.H2.R2 of step oeis-a096369.R1.H2
-- Credit: @Valdemar1703

/-!
# Two binary primes cover a row of A096369

Write X = 2^n, Q = 2^(n-floor(2n/5)), E = n^2 sqrt X.
Building on the complementary-pair and final-block criteria of @YhuiYin
(PR 299410), require one member of the pair itself to lie in the final
block (X-Q,X]. This gives two distinct primes covering the whole row
simultaneously for n ≥ 3. See cover_pair.

For n ≥ 100 use character orthogonality modulo Q on the whole row
and the final block. In the block, distinct integers have distinct
residues. Thus the exact second moment for the block, Cauchy-Schwarz
and a uniform bound only for the whole row suffice. The principal
term dominates since E < 10 Q and 50 n^5 Q < X. This gives opposite
residues p,r with r in the block. The carries in p+r handle low bits
and r alone handles high bits.

For 3 ≤ n < 100 use pairs adding to 3 * 2^(n-1), with primality proved
recursively by Lucas certificates. @JasperFrancois handles the two outer
bits in the parent reduction.

## Paper justification of the two remaining inputs

Both estimates follow on Dirichlet GRH. See the verification reports at
https://math.mit.edu/~drew/grh/ (theorems 1 and 5) and
https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/ for this input.
The analytic arguments and GRH have not been formalized in this file.

Let X/2 ≤ x ≤ X and L = log x > 65. For H1 use Schoenfeld (1976),
Theorem 10, (6.3), giving error at most sqrt x L^2 / (8 pi) for x ≥ 599.
This is below E/40 since log 2 < 0.7 and pi > 3.
For H2 a nonprincipal character of modulus Q agrees on all integers with
its primitive ancestor of conductor f dividing Q, since both vanish on
even arguments. In particular 4 ≤ f ≤ x. Apply Ethan Simpson Lee,
https://arxiv.org/pdf/2301.13457v2 , section 4.2, display (26), with
x0 = exp 10 and h = sqrt x L. It applies before imposing x0 ≥ f.
Table 3 gives k1 = 3.10557 and k2 = 2.36179. In (26), g1 < 3.106 and
g2 ≤ 318 + 0.593 L^2 log L + (0.0758 sqrt x + 2.751) L < 0.08 sqrt x L.
The last inequality follows at L = 65 and the residual ratios decrease.
Thus the absolute first difference of the integrated character sum psi1
divided by h is at most (0.20 L + 3.106 + 2.362 + 0.08) sqrt x L,
less than 0.29 sqrt x L^2. The difference from psi(x,chi) costs at most
(h+1) log(x+h) < 1.001 sqrt x L^2. Removing higher prime powers costs
at most sqrt x L, since each prime up to sqrt x contributes at most L.
The resulting bound 1.31 sqrt x L^2 is less than E since log 2 < 0.7.
-/

open Finset OMA.S_oeis_a096369
open scoped BigOperators ComplexConjugate
namespace OMA.R_oeis_a096369_R1_H2_R2


/-- Ordinary Chebyshev bound on one dyadic interval. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 ≤ n → ∀ y : ℕ, 2^(n-1) ≤ y → y ≤ 2^n →
    |(∑ p ∈ (Ioc 0 y).filter Nat.Prime, Real.log p) - (y : ℝ)| ≤
      (n : ℝ)^2 * Real.sqrt (2^n) / 40

/-- Nonprincipal theta sums, needed at only two endpoints. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 ≤ n → ∀ χ : DirichletCharacter ℂ (2^(n-2*n/5)), χ ≠ 1 →
    ∀ y : ℕ, y = 2^(n-1) ∨ y = 2^n →
    ‖∑ p ∈ (Ioc 0 y).filter Nat.Prime, (Real.log p : ℂ) * χ p‖ ≤
      (n : ℝ)^2 * Real.sqrt (2^n)

section Orthogonality

private theorem inv_eq {q : ℕ} {a : ZMod q} (ha : IsUnit a) :
    Ring.inverse a = a⁻¹ := by
  calc
    Ring.inverse a = Ring.inverse a * (a * a⁻¹) := by rw [ZMod.mul_inv_of_unit _ ha, mul_one]
    _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ ha, one_mul]

private theorem at_minus {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖χ (-1)‖ = 1 := by
  have h : ‖χ (-1)‖ * ‖χ (-1)‖ = 1 := by
    rw [← norm_mul, ← map_mul, neg_mul_neg, one_mul, map_one, norm_one]
  nlinarith [norm_nonneg (χ (-1))]

private theorem cancel_pair {q : ℕ} [NeZero q] {p r : ℕ} (hu : IsUnit (p : ZMod q))
    (hbad : ¬ q ∣ p+r) :
    ∑ χ : DirichletCharacter ℂ q, χ⁻¹ p * χ (-1) * χ r = 0 := by
  have hne : (p : ZMod q) ≠ -(r : ZMod q) := by
    intro he
    apply hbad
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, he, neg_add_cancel]
  have ho := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (-(r : ZMod q))
  rw [if_neg hne] at ho
  refine Eq.trans ?_ ho
  refine sum_congr rfl fun χ _ => ?_
  rw [MulChar.inv_apply, inv_eq hu, mul_assoc, ← map_mul, neg_one_mul]


private theorem no_match_sum {q : ℕ} [NeZero q] (P R : Finset ℕ) (w : ℕ → ℝ)
    (hu : ∀ p ∈ P, IsUnit (p : ZMod q))
    (hbad : ∀ p ∈ P, ∀ r ∈ R, ¬ q ∣ p+r) :
    let S := fun χ : DirichletCharacter ℂ q => ∑ p ∈ P, (w p : ℂ) * χ p
    let U := fun χ : DirichletCharacter ℂ q => ∑ p ∈ R, (w p : ℂ) * χ p
    ∑ χ : DirichletCharacter ℂ q, S χ⁻¹ * χ (-1) * U χ = 0 := by
  dsimp only
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun p hp => ?_
  rw [sum_comm]
  refine sum_eq_zero fun r hr => ?_
  have h := cancel_pair (hu p hp) (hbad p hp r hr)
  calc
    _ = ((w p : ℂ) * w r) *
        ∑ χ : DirichletCharacter ℂ q, χ⁻¹ p * χ (-1) * χ r := by
      rw [mul_sum]
      exact sum_congr rfl fun χ _ => by ring
    _ = 0 := by rw [h, mul_zero]


theorem second_moment {q : ℕ} [NeZero q] (R : Finset ℕ) (w : ℕ → ℝ)
    (hu : ∀ p ∈ R, IsUnit (p : ZMod q))
    (hi : ∀ p ∈ R, ∀ r ∈ R, (p : ZMod q) = r → p = r) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ r ∈ R, (w r : ℂ) * χ r‖^2) =
      (q.totient : ℝ) * ∑ r ∈ R, w r ^ 2 := by
  classical
  let S := fun χ : DirichletCharacter ℂ q => ∑ p ∈ R, (w p : ℂ) * χ p
  have hc (χ : DirichletCharacter ℂ q) : S χ⁻¹ = conj (S χ) := by
    dsimp only [S]
    rw [map_sum, ← MulChar.star_eq_inv]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, Complex.conj_ofReal, MulChar.star_apply]
    rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, S χ⁻¹ * S χ := by
      refine sum_congr rfl fun χ _ => ?_
      change ((‖S χ‖ ^ 2 : ℝ) : ℂ) = _
      rw [hc, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = _ := by
      dsimp only [S]
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [sum_comm, sum_eq_single_of_mem p hp]
      · calc
          _ = (w p : ℂ)^2 * ∑ χ : DirichletCharacter ℂ q, χ (p : ZMod q)⁻¹ * χ p := by
            rw [mul_sum]
            refine sum_congr rfl fun χ _ => ?_
            rw [MulChar.inv_apply, inv_eq (hu p hp)]
            ring
          _ = _ := by
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hu p hp), if_pos rfl]
            push_cast
            ring
      · intro r hr hn
        have hne : (p : ZMod q) ≠ r := fun E => hn (hi p hp r hr E).symm
        calc
          _ = ((w p : ℂ) * w r) * ∑ χ : DirichletCharacter ℂ q, χ (p : ZMod q)⁻¹ * χ r := by
            rw [mul_sum]
            refine sum_congr rfl fun χ _ => ?_
            rw [MulChar.inv_apply, inv_eq (hu p hp)]
            ring
          _ = 0 := by
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hu p hp), if_neg hne, mul_zero]


private theorem principal_value {q : ℕ} (P : Finset ℕ) (w : ℕ → ℝ)
    (hu : ∀ p ∈ P, IsUnit (p : ZMod q)) :
    (∑ p ∈ P, (w p : ℂ) * (1 : DirichletCharacter ℂ q) p) =
      ((∑ p ∈ P, w p : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  exact sum_congr rfl fun p hp => by rw [MulChar.one_apply (hu p hp), mul_one]

/-- Force opposite residues in two different sets. The short set need only
be injective mod q. No individual character sum estimate on it is needed. -/
theorem reflected {q : ℕ} [NeZero q] (P R : Finset ℕ) (w : ℕ → ℝ)
    (hu : ∀ p ∈ P, IsUnit (p : ZMod q)) (hv : ∀ r ∈ R, IsUnit (r : ZMod q))
    (hi : ∀ p ∈ R, ∀ r ∈ R, (p : ZMod q) = r → p = r) (E : ℝ)
    (hbig : (q : ℝ) * E^2 * ((q : ℝ) * ∑ r ∈ R, w r ^ 2) <
      ((∑ p ∈ P, w p) * ∑ r ∈ R, w r)^2)
    (hs : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ p ∈ P, (w p : ℂ) * χ p‖ ≤ E) :
    ∃ p ∈ P, ∃ r ∈ R, q ∣ p+r := by
  classical
  by_contra! hbad
  let S := fun χ : DirichletCharacter ℂ q => ∑ p ∈ P, (w p : ℂ) * χ p
  let U := fun χ : DirichletCharacter ℂ q => ∑ r ∈ R, (w r : ℂ) * χ r
  let F := fun χ : DirichletCharacter ℂ q => S χ⁻¹ * χ (-1) * U χ
  have hz : ∑ χ, F χ = 0 := no_match_sum P R w hu hbad
  let A := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  have hc : A.card ≤ q := by
    refine le_trans (card_le_card (erase_subset _ _)) ?_
    rw [card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact Nat.totient_le _
  have he : (∑ χ ∈ A, F χ) = -F 1 := eq_neg_of_add_eq_zero_left
    ((sum_erase_add _ F (mem_univ 1)).trans hz)
  have he1 : ‖F 1‖^2 = ((∑ p ∈ P, w p) * ∑ r ∈ R, w r)^2 := by
    have ho : S 1 = ((∑ p ∈ P, w p : ℝ) : ℂ) := principal_value _ _ hu
    have ho' : U 1 = ((∑ r ∈ R, w r : ℝ) : ℂ) := principal_value _ _ hv
    dsimp only [F]
    rw [inv_one, ho, ho', norm_mul, norm_mul, at_minus, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul, sq_abs]
  have hb (χ) (hχ : χ ∈ A) : ‖F χ‖ ≤ E * ‖U χ‖ := by
    have hn := (mem_erase.mp hχ).1
    dsimp only [F]
    rw [norm_mul, norm_mul, at_minus, mul_one]
    exact mul_le_mul_of_nonneg_right (hs _ (inv_ne_one.mpr hn)) (norm_nonneg _)
  have hd : (∑ χ ∈ A, ‖U χ‖^2) ≤ (q : ℝ) * ∑ r ∈ R, w r ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [show (∑ χ, ‖U χ‖^2) = _ from second_moment R w hv hi]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) (by positivity)
  have ht : (∑ _χ ∈ A, E^2) ≤ (q : ℝ) * E^2 := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
  apply (not_le_of_gt hbig)
  calc
    _ = ‖∑ χ ∈ A, F χ‖^2 := by rw [he, norm_neg, he1]
    _ ≤ (∑ χ ∈ A, E * ‖U χ‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (sum_le_sum hb)) 2
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq A (fun _ => E) (fun χ => ‖U χ‖)
    _ ≤ _ := mul_le_mul ht hd (by positivity) (by positivity)


end Orthogonality

private theorem grows {n : ℕ} (h : 100 ≤ n) :
    ((n : ℝ)^2)^10 < 10^10 * 2^n ∧ (100 * (n : ℝ)^5)^5 < ((2 : ℝ)^n)^2 := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    have h' : (100 : ℝ) ≤ n := by exact_mod_cast h
    have hu : (n : ℝ) + 1 ≤ (101/100 : ℝ)*n := by linarith
    obtain ⟨i, j⟩ := ih
    push_cast
    constructor
    · calc
        _ ≤ (((101/100 : ℝ)*n)^2)^10 := by gcongr
        _ = (101/100 : ℝ)^20 * ((n : ℝ)^2)^10 := by ring
        _ < 2 * (10^10 * 2^n) := by gcongr; norm_num
        _ = _ := by ring
    · calc
        _ ≤ (100 * ((101/100 : ℝ)*n)^5)^5 := by gcongr
        _ = (101/100 : ℝ)^25 * (100 * (n : ℝ)^5)^5 := by ring
        _ < 4 * ((2 : ℝ)^n)^2 := by gcongr; norm_num
        _ = _ := by ring

theorem scale {n : ℕ} (h : 100 ≤ n) :
    let X := (2 : ℝ)^n
    let Q := (2 : ℝ)^(n-2*n/5)
    let E := (n : ℝ)^2 * Real.sqrt X
    E < 10*Q ∧ 50*(n : ℝ)^5*Q < X := by
  obtain ⟨hi,hj⟩ := grows h
  constructor
  · apply lt_of_pow_lt_pow_left₀ 10 (by positivity)
    calc
      _ = ((n:ℝ)^2)^10 * ((2:ℝ)^n)^5 := by
        rw [mul_pow, show Real.sqrt ((2:ℝ)^n)^10 = (Real.sqrt ((2:ℝ)^n)^2)^5 by ring,
            Real.sq_sqrt (by positivity)]
      _ < (10^10 * 2^n) * ((2:ℝ)^n)^5 := mul_lt_mul_of_pos_right hi (by positivity)
      _ = 10^10 * ((2:ℝ)^n)^6 := by ring
      _ ≤ _ := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
  · have hh : (100 * (n:ℝ)^5)^5 < (2 * (2:ℝ)^(2*n/5))^5 := by
      refine hj.trans_le ?_
      rw [← pow_mul, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hu := lt_of_pow_lt_pow_left₀ 5 (by positivity) hh
    calc
      _ < (2:ℝ)^(2*n/5) * 2^(n-2*n/5) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = _ := by rw [← pow_add, show 2*n/5+(n-2*n/5)=n by omega]


private theorem prime_sum_sub {G : Type} [AddCommGroup G] {a b : ℕ} (h : a ≤ b) (f : ℕ → G) :
    (∑ p ∈ (Ioc a b).filter Nat.Prime, f p) =
      (∑ p ∈ (Ioc 0 b).filter Nat.Prime, f p) - ∑ p ∈ (Ioc 0 a).filter Nat.Prime, f p := by
  have hd : Disjoint (Ioc 0 a) (Ioc a b) := disjoint_left.mpr fun p hp hq =>
    (not_lt_of_ge (mem_Ioc.mp hp).2) (mem_Ioc.mp hq).1
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) h, filter_union, sum_union]
  · abel
  · exact hd.mono (filter_subset _ _) (filter_subset _ _)

private theorem theta_min (h : H1) {n a : ℕ} (hn : 100 ≤ n)
    (hl : 2^(n-1) ≤ a) (hh : a ≤ 2^n) :
    (2:ℝ)^n - (a:ℝ) - 2 * ((n:ℝ)^2 * Real.sqrt (2^n) / 40) ≤
      ∑ p ∈ (Ioc a (2^n)).filter Nat.Prime, Real.log p := by
  have ha := (abs_le.mp (h n hn a hl hh)).2
  have hb := (abs_le.mp (h n hn (2^n) (hl.trans hh) le_rfl)).1
  push_cast at hb
  rw [prime_sum_sub hh]
  linarith

private theorem below_top {p n : ℕ} (hn : 100 ≤ n) (hp : p.Prime) (hu : p ≤ 2^n) :
    p < 2^n := by
  refine lt_of_le_of_ne hu ?_
  intro he
  have hh : p = 2 := (Nat.dvd_prime Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show p ∣ 2^n from he ▸ dvd_refl _)) |>.resolve_left hp.ne_one
  have h4 : 4 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n by omega)
  omega

private theorem row_eq {n : ℕ} (hn : 100 ≤ n) :
    (2 : ℕ)^n = 2^(n-1) + 2^(n-1) := by
  conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega), pow_succ]
  ring

private theorem sq_logs (n : ℕ) (R : Finset ℕ) (hb : ∀ r ∈ R, 1 ≤ r ∧ r ≤ 2^n) :
    (∑ r ∈ R, (Real.log r)^2) ≤ (n:ℝ) * ∑ r ∈ R, Real.log r := by
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hl,hu⟩ := hb r hr
  have hh : (1:ℝ) ≤ r := by exact_mod_cast hl
  have h : Real.log r ≤ n := calc
    _ ≤ Real.log ((2:ℝ)^n) := Real.log_le_log (by linarith) (by exact_mod_cast hu)
    _ = n * Real.log 2 := Real.log_pow _ _
    _ ≤ n * (1:ℝ) := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) (by positivity)
    _ = _ := mul_one _
  rw [sq]
  exact mul_le_mul_of_nonneg_right h (Real.log_nonneg hh)

private theorem big_aux (X Q u S T V : ℝ) (hx : 0 < X) (hq : 0 < Q)
    (hd : 50*u^5*Q < X) (hv : V ≤ u*T) (hs : 2*X/5 < S) (ht : Q/2 < T) :
    Q * (2*(u^2 * Real.sqrt X))^2 * (Q * V) < (S*T)^2 := by
  have ht' : 0 < T := by linarith
  calc
    _ ≤ Q * (2*(u^2 * Real.sqrt X))^2 * (Q * (u*T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hq.le) (by positivity)
    _ = (2/25*X*Q*T)*(50*u^5*Q) := by
      rw [mul_pow (2:ℝ), mul_pow (u^2), Real.sq_sqrt hx.le]
      ring
    _ < (2/25*X*Q*T)*X := mul_lt_mul_of_pos_left hd (by positivity)
    _ = (2*X/5)^2 * ((Q/2)*T) := by ring
    _ ≤ S^2 * (T*T) := by gcongr
    _ = _ := by ring


private theorem inj_short {X Q : ℕ} :
    ∀ p ∈ (Ioc (X-Q) X).filter Nat.Prime, ∀ r ∈ (Ioc (X-Q) X).filter Nat.Prime,
        (p : ZMod Q) = r → p = r := by
  let R := (Ioc (X-Q) X).filter Nat.Prime
  have side (p r : ℕ) (hp : p ∈ R) (hr : r ∈ R) (e : (p : ZMod Q) = r) : p ≤ r := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    obtain ⟨hl',hu'⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    by_cases h : r ≤ p
    · have d : Q ∣ p-r := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h, e, sub_self]
      have he := Nat.eq_zero_of_dvd_of_lt d (by omega)
      omega
    · omega
  exact fun p hp r hr e => le_antisymm (side p r hp hr e) (side r p hr hp e.symm)


theorem near_pair (h : H1) (g : H2) {n : ℕ} (hn : 100 ≤ n) :
    ∃ p r : ℕ, p.Prime ∧ 2^(n-1) ≤ p ∧ p < 2^n ∧
      r.Prime ∧ 2^(n-1) ≤ r ∧ r < 2^n ∧ 2^n-2^(n-2*n/5) < r ∧ 2^(n-2*n/5) ∣ p+r := by
  let P := (Ioc (2^(n-1)) (2^n)).filter Nat.Prime
  let Q : ℕ := 2^(n-2*n/5)
  let R := (Ioc (2^n-Q) (2^n)).filter Nat.Prime
  let E := (n : ℝ)^2 * Real.sqrt (2^n)
  have he := row_eq hn
  have hh : (2:ℕ)^(n-1) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : ∀ p ∈ P, IsUnit (p : ZMod Q) := by
    intro p hp
    obtain ⟨hl, hpp⟩ := mem_filter.mp hp
    have hl' := (mem_Ioc.mp hl).1
    have ht : 2 ≤ (2:ℕ)^(n-1) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ n-1 by omega)
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_two_right.mpr (hpp.odd_of_ne_two (by omega))).pow_right _
  have hm : Q ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hl : (2:ℕ)^(n-1) ≤ 2^n-Q := by omega
  have hv : ∀ r ∈ R, IsUnit (r : ZMod Q) := by
    intro r hr
    obtain ⟨hl',hp⟩ := mem_filter.mp hr
    exact hu r (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl.trans_lt (mem_Ioc.mp hl').1,
      (mem_Ioc.mp hl').2⟩,hp⟩)
  have hb : (Q : ℝ) * (2*E)^2 * ((Q : ℝ) * ∑ r ∈ R, (Real.log r)^2) <
      ((∑ p ∈ P, Real.log p) * ∑ r ∈ R, Real.log r)^2 := by
    have ht := theta_min h hn le_rfl hh
    have ha := theta_min h hn hl (Nat.sub_le _ _)
    rw [Nat.cast_sub (hm.trans hh)] at ha
    have he' := congrArg (Nat.cast : ℕ → ℝ) he
    obtain ⟨hq, hd⟩ := scale hn
    have base : 8 * (2:ℝ)^(n-2*n/5) ≤ 2^n := by
      rw [show (8:ℝ)=2^3 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hV := sq_logs n R fun r hr =>
      ⟨(mem_filter.mp hr).2.one_lt.le,(mem_Ioc.mp (mem_filter.mp hr).1).2⟩
    dsimp only [E, R, P, Q] at ha hV ⊢
    push_cast at ht ha he' ⊢
    refine big_aux _ _ _ _ _ _ (by positivity) (by positivity) hd hV ?_ ?_
    · linarith only [ht, he', hq, base, show 0 < (2:ℝ)^n by positivity]
    · linarith only [ha, hq]
  have hs : ∀ χ : DirichletCharacter ℂ Q, χ ≠ 1 →
      ‖∑ p ∈ P, (Real.log p : ℂ) * χ p‖ ≤ 2*E := by
    intro χ hχ
    dsimp only [P]
    rw [prime_sum_sub hh, two_mul]
    refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
    · exact g n hn χ hχ _ (Or.inr rfl)
    · exact g n hn χ hχ _ (Or.inl rfl)
  have : NeZero Q := ⟨by dsimp only [Q]; positivity⟩
  obtain ⟨p,hp,r,hr,hd⟩ := reflected P R (fun x => Real.log x) hu hv
    (inj_short (X := 2^n) (Q := Q)) (2*E) hb hs
  obtain ⟨h1, h2⟩ := mem_filter.mp hp
  obtain ⟨h3, h4⟩ := mem_filter.mp hr
  exact ⟨p,r,h2,(mem_Ioc.mp h1).1.le,below_top hn h2 (mem_Ioc.mp h1).2,
         h4,hl.trans (mem_Ioc.mp h3).1.le,below_top hn h4 (mem_Ioc.mp h3).2,
         (mem_Ioc.mp h3).1,hd⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/299410
-- The next four lemmas are from @YhuiYin, at commit
-- 08756658c683ccc56a66383aad87ca899882cb77, lines 33 through 82.

/-- Carries from the units column force complementary bits up to the
specified modulus. Primality is unnecessary here. -/
lemma complementary {p q k : ℕ} (odd : p % 2 = 1) (hk : 0 < k)
    (hdiv : 2^(k+1) ∣ p + q) :
    (p / 2^k) % 2 + (q / 2^k) % 2 = 1 := by
  rw [pow_succ] at hdiv
  have htwo : 2 ∣ 2^k := dvd_pow_self 2 hk.ne'
  have hpar : p % (2^k * 2) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left 2 (2^k)), odd]
  have hmid : p % (2^k * 2) ≠ 2^k := by
    intro h
    rw [h, Nat.mod_eq_zero_of_dvd htwo] at hpar
    contradiction
  have hsum : p % (2^k * 2) + q % (2^k * 2) = 2^k * 2 := by
    have h := Nat.mod_add_mod_eq (a := p) (b := q) (c := 2^k * 2)
    rw [Nat.mod_eq_zero_of_dvd hdiv] at h
    split at h <;> omega
  have hp := Nat.mod_lt p (by positivity : 0 < 2^k * 2)
  have hq := Nat.mod_lt q (by positivity : 0 < 2^k * 2)
  rw [← Nat.mod_mul_right_div_self p, ← Nat.mod_mul_right_div_self q]
  by_cases h : p % (2^k * 2) < 2^k
  · have e : q % (2^k * 2) / 2^k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [Nat.div_eq_of_lt h, e]
  · have e : p % (2^k * 2) / 2^k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [e, Nat.div_eq_of_lt (show q % (2^k * 2) < 2^k by omega)]

lemma finalBlock {n k r : ℕ} (hk : k < n) (hr : r < 2^n) (h : 2^n - r ≤ 2^k) :
    (r / 2^k) % 2 = 1 := by
  have hd : 0 < 2^n - r := by omega
  have he : r % (2^k * 2) = 2^k * 2 - (2^n - r) := by
    apply (Nat.mod_eq_sub_iff hd (by omega)).2
    rw [Nat.add_sub_of_le hr.le, ← pow_succ]
    exact pow_dvd_pow 2 hk
  rw [← Nat.mod_mul_right_div_self, he]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

lemma count_pos {n k p : ℕ} (hp : p.Prime) (lo : 2^(n-1) ≤ p) (hi : p < 2^n)
    (bit : (p / 2^k) % 2 = 1) : 0 < T n k :=
  Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo, hi⟩, hp, bit⟩⟩

lemma pair_covers {n k p q : ℕ} (hn : 3 ≤ n) (hk : 0 < k)
    (hp : p.Prime) (pl : 2^(n-1) ≤ p) (pu : p < 2^n)
    (hq : q.Prime) (ql : 2^(n-1) ≤ q) (qu : q < 2^n)
    (hs : 2^(k+1) ∣ p + q) : 0 < T n k := by
  have four : 4 ≤ 2^(n-1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n-1 by omega)
  have h := complementary (hp.eq_two_or_odd.resolve_left (by omega)) hk hs
  by_cases b : (p / 2^k) % 2 = 1
  · exact count_pos hp pl pu b
  · exact count_pos hq ql qu (by omega)


/-- A single pair works simultaneously for the entire row.
The bit at position 1 also guarantees that the two primes are distinct. -/
theorem glue {n m p r : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hp : p.Prime) (pl : 2^(n-1) ≤ p)
    (ru : r < 2^n)
    (hnear : 2^n - r ≤ 2^m) (hd : 2^m ∣ p+r) :
    p ≠ r ∧ ∀ k : ℕ, k < n → (p / 2^k) % 2 = 1 ∨ (r / 2^k) % 2 = 1 := by
  have four : 4 ≤ 2^(n-1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n-1 by omega)
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have low (k : ℕ) (hk : 0 < k) (hl : k < m) :
      (p / 2^k) % 2 + (r / 2^k) % 2 = 1 :=
    complementary ho hk ((pow_dvd_pow 2 hl).trans hd)
  constructor
  · intro e
    have := low 1 (by decide) hm
    rw [e] at this
    omega
  · intro k hk
    by_cases h0 : k = 0
    · left
      simpa [h0] using ho
    by_cases h : k < m
    · have := low k (by omega) h
      omega
    · exact Or.inr (finalBlock hk ru (hnear.trans (Nat.pow_le_pow_right (by decide) (by omega))))

/-- Repeated squaring, kept local to the certificate. -/
private theorem binary_pow (p a m t : ℕ) (hm : m < 2 ^ t) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f m => (f (m/2) ^ 2 * a ^ (m%2)) % p) t m : ℕ) : ZMod p) = (a : ZMod p) ^ m := by
  induction t generalizing m with
  | zero =>
    rw [show m = 0 by simpa using hm]
    exact (Nat.cast_one (R := ZMod p)).trans (pow_zero _).symm
  | succ t ih =>
    have h : m/2 < 2^t := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
      (by rwa [← pow_succ])
    dsimp only
    rw [ZMod.natCast_mod]
    push_cast
    rw [ih _ h, ← pow_mul, ← pow_add, show m/2*2+m%2=m by omega]

private theorem factor_in {r : ℕ} (hr : r.Prime) (l : List (ℕ × ℕ))
    (hf : ∀ t ∈ l, Nat.Prime t.1)
    (hd : r ∣ (l.map (fun x => x.1 ^ x.2)).prod) : ∃ t ∈ l, t.1 = r := by
  induction l with
  | nil => exact False.elim (hr.ne_one (Nat.eq_one_of_dvd_one (by simpa using hd)))
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons] at hd
    rcases hr.dvd_mul.mp hd with d | d
    · exact ⟨a, List.mem_cons_self, ((Nat.dvd_prime (hf a List.mem_cons_self)).mp
        (hr.dvd_of_dvd_pow d) |>.resolve_left hr.ne_one).symm⟩
    · obtain ⟨z, hz, e⟩ := ih (fun t ht => hf t (List.mem_cons_of_mem _ ht)) d
      exact ⟨z, List.mem_cons_of_mem _ hz, e⟩

private theorem certificate (p a depth : ℕ) (l : List (ℕ × ℕ))
    (hf : ∀ t ∈ l, Nat.Prime t.1)
    (h : let pow := (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f m => (f (m/2) ^ 2 * a ^ (m%2)) % p) depth)
         p < 2^depth ∧ (l.map (fun x => x.1 ^ x.2)).prod = p-1 ∧ pow (p-1) = 1 ∧
         (l.all fun t => decide (pow ((p-1)/t.1) % p ≠ 1 % p)) = true) :
    Nat.Prime p := by
  obtain ⟨hlt, hp, ha, he⟩ := h
  have hn : p-1 < 2^depth := by omega
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← binary_pow p a (p-1) depth hn, ha, Nat.cast_one]
  intro r hr hd
  rw [← hp] at hd
  obtain ⟨z, hz, rfl⟩ := factor_in hr l hf hd
  have hd' := lt_of_le_of_lt (Nat.div_le_self (p-1) z.1) hn
  rw [← binary_pow p a _ depth hd', ← Nat.cast_one (R := ZMod p), Ne, ZMod.natCast_eq_natCast_iff]
  exact of_decide_eq_true (List.all_eq_true.mp he _ hz)

private theorem more {p e : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (h : ∀ t ∈ l, Nat.Prime t.1) : ∀ t ∈ (p,e) :: l, Nat.Prime t.1 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|hs
  · exact hp
  · exact h t hs

private theorem empty : ∀ t ∈ ([] : List (ℕ × ℕ)), Nat.Prime t.1 := by simp

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := certificate 3 2 2 [(2,1)] (more p2 empty) (by decide +kernel)

private theorem p5 : Nat.Prime 5 :=
  certificate 5 2 3 [(2,2)] (more p2 empty) (by decide +kernel)
private theorem p7 : Nat.Prime 7 :=
  certificate 7 3 3 [(2,1),(3,1)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p11 : Nat.Prime 11 :=
  certificate 11 2 4 [(2,1),(5,1)] (more p2 (more p5 empty)) (by decide +kernel)
private theorem p13 : Nat.Prime 13 :=
  certificate 13 2 4 [(2,2),(3,1)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p17 : Nat.Prime 17 :=
  certificate 17 3 5 [(2,4)] (more p2 empty) (by decide +kernel)
private theorem p19 : Nat.Prime 19 :=
  certificate 19 2 5 [(2,1),(3,2)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p23 : Nat.Prime 23 :=
  certificate 23 5 5 [(2,1),(11,1)] (more p2 (more p11 empty)) (by decide +kernel)
private theorem p29 : Nat.Prime 29 :=
  certificate 29 2 5 [(2,2),(7,1)] (more p2 (more p7 empty)) (by decide +kernel)
private theorem p31 : Nat.Prime 31 :=
  certificate 31 3 5 [(2,1),(3,1),(5,1)] (more p2 (more p3 (more p5 empty))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 :=
  certificate 37 2 6 [(2,2),(3,2)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p41 : Nat.Prime 41 :=
  certificate 41 6 6 [(2,3),(5,1)] (more p2 (more p5 empty)) (by decide +kernel)
private theorem p43 : Nat.Prime 43 :=
  certificate 43 3 6 [(2,1),(3,1),(7,1)] (more p2 (more p3 (more p7 empty))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 :=
  certificate 47 5 6 [(2,1),(23,1)] (more p2 (more p23 empty)) (by decide +kernel)
private theorem p53 : Nat.Prime 53 :=
  certificate 53 2 6 [(2,2),(13,1)] (more p2 (more p13 empty)) (by decide +kernel)
private theorem p59 : Nat.Prime 59 :=
  certificate 59 2 6 [(2,1),(29,1)] (more p2 (more p29 empty)) (by decide +kernel)
private theorem p61 : Nat.Prime 61 :=
  certificate 61 2 6 [(2,2),(3,1),(5,1)] (more p2 (more p3 (more p5 empty))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 :=
  certificate 67 2 7 [(2,1),(3,1),(11,1)] (more p2 (more p3 (more p11 empty))) (by decide +kernel)
private theorem p71 : Nat.Prime 71 :=
  certificate 71 7 7 [(2,1),(5,1),(7,1)] (more p2 (more p5 (more p7 empty))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 :=
  certificate 73 5 7 [(2,3),(3,2)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p79 : Nat.Prime 79 :=
  certificate 79 3 7 [(2,1),(3,1),(13,1)] (more p2 (more p3 (more p13 empty))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 :=
  certificate 83 2 7 [(2,1),(41,1)] (more p2 (more p41 empty)) (by decide +kernel)
private theorem p89 : Nat.Prime 89 :=
  certificate 89 3 7 [(2,3),(11,1)] (more p2 (more p11 empty)) (by decide +kernel)
private theorem p97 : Nat.Prime 97 :=
  certificate 97 5 7 [(2,5),(3,1)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certificate 101 2 7 [(2,2),(5,2)] (more p2 (more p5 empty)) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certificate 103 5 7 [(2,1),(3,1),(17,1)] (more p2 (more p3 (more p17 empty))) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certificate 107 2 7 [(2,1),(53,1)] (more p2 (more p53 empty)) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certificate 109 6 7 [(2,2),(3,3)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certificate 113 3 7 [(2,4),(7,1)] (more p2 (more p7 empty)) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certificate 127 3 7 [(2,1),(3,2),(7,1)] (more p2 (more p3 (more p7 empty))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certificate 131 2 8 [(2,1),(5,1),(13,1)] (more p2 (more p5 (more p13 empty))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certificate 137 3 8 [(2,3),(17,1)] (more p2 (more p17 empty)) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certificate 139 2 8 [(2,1),(3,1),(23,1)] (more p2 (more p3 (more p23 empty))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certificate 149 2 8 [(2,2),(37,1)] (more p2 (more p37 empty)) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certificate 151 6 8 [(2,1),(3,1),(5,2)] (more p2 (more p3 (more p5 empty))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certificate 157 5 8 [(2,2),(3,1),(13,1)] (more p2 (more p3 (more p13 empty))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certificate 163 2 8 [(2,1),(3,4)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certificate 167 5 8 [(2,1),(83,1)] (more p2 (more p83 empty)) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certificate 173 2 8 [(2,2),(43,1)] (more p2 (more p43 empty)) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certificate 179 2 8 [(2,1),(89,1)] (more p2 (more p89 empty)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certificate 181 2 8 [(2,2),(3,2),(5,1)] (more p2 (more p3 (more p5 empty))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certificate 191 19 8 [(2,1),(5,1),(19,1)] (more p2 (more p5 (more p19 empty))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certificate 193 5 8 [(2,6),(3,1)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certificate 197 2 8 [(2,2),(7,2)] (more p2 (more p7 empty)) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certificate 199 3 8 [(2,1),(3,2),(11,1)] (more p2 (more p3 (more p11 empty))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certificate 211 2 8 [(2,1),(3,1),(5,1),(7,1)] (more p2 (more p3 (more p5 (more p7 empty)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certificate 223 3 8 [(2,1),(3,1),(37,1)] (more p2 (more p3 (more p37 empty))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certificate 227 2 8 [(2,1),(113,1)] (more p2 (more p113 empty)) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certificate 229 6 8 [(2,2),(3,1),(19,1)] (more p2 (more p3 (more p19 empty))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certificate 233 3 8 [(2,3),(29,1)] (more p2 (more p29 empty)) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certificate 239 7 8 [(2,1),(7,1),(17,1)] (more p2 (more p7 (more p17 empty))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certificate 241 7 8 [(2,4),(3,1),(5,1)] (more p2 (more p3 (more p5 empty))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certificate 251 6 8 [(2,1),(5,3)] (more p2 (more p5 empty)) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certificate 257 3 9 [(2,8)] (more p2 empty) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certificate 263 5 9 [(2,1),(131,1)] (more p2 (more p131 empty)) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certificate 271 6 9 [(2,1),(3,3),(5,1)] (more p2 (more p3 (more p5 empty))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certificate 281 3 9 [(2,3),(5,1),(7,1)] (more p2 (more p5 (more p7 empty))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certificate 283 3 9 [(2,1),(3,1),(47,1)] (more p2 (more p3 (more p47 empty))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certificate 293 2 9 [(2,2),(73,1)] (more p2 (more p73 empty)) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certificate 307 5 9 [(2,1),(3,2),(17,1)] (more p2 (more p3 (more p17 empty))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certificate 311 17 9 [(2,1),(5,1),(31,1)] (more p2 (more p5 (more p31 empty))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certificate 313 10 9 [(2,3),(3,1),(13,1)] (more p2 (more p3 (more p13 empty))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certificate 331 3 9 [(2,1),(3,1),(5,1),(11,1)] (more p2 (more p3 (more p5 (more p11 empty)))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certificate 337 10 9 [(2,4),(3,1),(7,1)] (more p2 (more p3 (more p7 empty))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certificate 353 3 9 [(2,5),(11,1)] (more p2 (more p11 empty)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certificate 359 7 9 [(2,1),(179,1)] (more p2 (more p179 empty)) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certificate 367 6 9 [(2,1),(3,1),(61,1)] (more p2 (more p3 (more p61 empty))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certificate 373 2 9 [(2,2),(3,1),(31,1)] (more p2 (more p3 (more p31 empty))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certificate 409 21 9 [(2,3),(3,1),(17,1)] (more p2 (more p3 (more p17 empty))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certificate 421 2 9 [(2,2),(3,1),(5,1),(7,1)] (more p2 (more p3 (more p5 (more p7 empty)))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certificate 433 5 9 [(2,4),(3,3)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certificate 443 2 9 [(2,1),(13,1),(17,1)] (more p2 (more p13 (more p17 empty))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certificate 449 3 9 [(2,6),(7,1)] (more p2 (more p7 empty)) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certificate 461 2 9 [(2,2),(5,1),(23,1)] (more p2 (more p5 (more p23 empty))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certificate 479 13 9 [(2,1),(239,1)] (more p2 (more p239 empty)) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certificate 487 3 9 [(2,1),(3,5)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certificate 491 2 9 [(2,1),(5,1),(7,2)] (more p2 (more p5 (more p7 empty))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certificate 499 7 9 [(2,1),(3,1),(83,1)] (more p2 (more p3 (more p83 empty))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certificate 541 2 10 [(2,2),(3,3),(5,1)] (more p2 (more p3 (more p5 empty))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certificate 547 2 10 [(2,1),(3,1),(7,1),(13,1)] (more p2 (more p3 (more p7 (more p13 empty)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certificate 571 3 10 [(2,1),(3,1),(5,1),(19,1)] (more p2 (more p3 (more p5 (more p19 empty)))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certificate 577 5 10 [(2,6),(3,2)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certificate 587 2 10 [(2,1),(293,1)] (more p2 (more p293 empty)) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certificate 599 7 10 [(2,1),(13,1),(23,1)] (more p2 (more p13 (more p23 empty))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certificate 607 3 10 [(2,1),(3,1),(101,1)] (more p2 (more p3 (more p101 empty))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certificate 617 3 10 [(2,3),(7,1),(11,1)] (more p2 (more p7 (more p11 empty))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certificate 653 2 10 [(2,2),(163,1)] (more p2 (more p163 empty)) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certificate 683 5 10 [(2,1),(11,1),(31,1)] (more p2 (more p11 (more p31 empty))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certificate 691 3 10 [(2,1),(3,1),(5,1),(23,1)] (more p2 (more p3 (more p5 (more p23 empty)))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certificate 719 11 10 [(2,1),(359,1)] (more p2 (more p359 empty)) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certificate 733 6 10 [(2,2),(3,1),(61,1)] (more p2 (more p3 (more p61 empty))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certificate 743 5 10 [(2,1),(7,1),(53,1)] (more p2 (more p7 (more p53 empty))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certificate 751 3 10 [(2,1),(3,1),(5,3)] (more p2 (more p3 (more p5 empty))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certificate 761 6 10 [(2,3),(5,1),(19,1)] (more p2 (more p5 (more p19 empty))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certificate 787 2 10 [(2,1),(3,1),(131,1)] (more p2 (more p3 (more p131 empty))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certificate 809 3 10 [(2,3),(101,1)] (more p2 (more p101 empty)) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certificate 821 2 10 [(2,2),(5,1),(41,1)] (more p2 (more p5 (more p41 empty))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certificate 827 2 10 [(2,1),(7,1),(59,1)] (more p2 (more p7 (more p59 empty))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certificate 829 2 10 [(2,2),(3,2),(23,1)] (more p2 (more p3 (more p23 empty))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certificate 881 3 10 [(2,4),(5,1),(11,1)] (more p2 (more p5 (more p11 empty))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certificate 883 2 10 [(2,1),(3,2),(7,2)] (more p2 (more p3 (more p7 empty))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certificate 887 5 10 [(2,1),(443,1)] (more p2 (more p443 empty)) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certificate 907 2 10 [(2,1),(3,1),(151,1)] (more p2 (more p3 (more p151 empty))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certificate 911 17 10 [(2,1),(5,1),(7,1),(13,1)] (more p2 (more p5 (more p7 (more p13 empty)))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certificate 919 7 10 [(2,1),(3,3),(17,1)] (more p2 (more p3 (more p17 empty))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certificate 929 3 10 [(2,5),(29,1)] (more p2 (more p29 empty)) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certificate 937 5 10 [(2,3),(3,2),(13,1)] (more p2 (more p3 (more p13 empty))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certificate 947 2 10 [(2,1),(11,1),(43,1)] (more p2 (more p11 (more p43 empty))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certificate 991 6 10 [(2,1),(3,2),(5,1),(11,1)] (more p2 (more p3 (more p5 (more p11 empty)))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certificate 1033 5 11 [(2,3),(3,1),(43,1)] (more p2 (more p3 (more p43 empty))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certificate 1039 3 11 [(2,1),(3,1),(173,1)] (more p2 (more p3 (more p173 empty))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certificate 1049 3 11 [(2,3),(131,1)] (more p2 (more p131 empty)) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certificate 1051 7 11 [(2,1),(3,1),(5,2),(7,1)] (more p2 (more p3 (more p5 (more p7 empty)))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certificate 1069 6 11 [(2,2),(3,1),(89,1)] (more p2 (more p3 (more p89 empty))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certificate 1091 2 11 [(2,1),(5,1),(109,1)] (more p2 (more p5 (more p109 empty))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certificate 1117 2 11 [(2,2),(3,2),(31,1)] (more p2 (more p3 (more p31 empty))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certificate 1123 2 11 [(2,1),(3,1),(11,1),(17,1)] (more p2 (more p3 (more p11 (more p17 empty)))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certificate 1153 5 11 [(2,7),(3,2)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certificate 1201 11 11 [(2,4),(3,1),(5,2)] (more p2 (more p3 (more p5 empty))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certificate 1223 5 11 [(2,1),(13,1),(47,1)] (more p2 (more p13 (more p47 empty))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certificate 1229 2 11 [(2,2),(307,1)] (more p2 (more p307 empty)) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certificate 1237 2 11 [(2,2),(3,1),(103,1)] (more p2 (more p3 (more p103 empty))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certificate 1249 7 11 [(2,5),(3,1),(13,1)] (more p2 (more p3 (more p13 empty))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certificate 1279 3 11 [(2,1),(3,2),(71,1)] (more p2 (more p3 (more p71 empty))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certificate 1409 3 11 [(2,7),(11,1)] (more p2 (more p11 empty)) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certificate 1427 2 11 [(2,1),(23,1),(31,1)] (more p2 (more p23 (more p31 empty))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certificate 1429 6 11 [(2,2),(3,1),(7,1),(17,1)] (more p2 (more p3 (more p7 (more p17 empty)))) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certificate 1439 7 11 [(2,1),(719,1)] (more p2 (more p719 empty)) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certificate 1487 5 11 [(2,1),(743,1)] (more p2 (more p743 empty)) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certificate 1543 5 11 [(2,1),(3,1),(257,1)] (more p2 (more p3 (more p257 empty))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certificate 1559 19 11 [(2,1),(19,1),(41,1)] (more p2 (more p19 (more p41 empty))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certificate 1621 2 11 [(2,2),(3,4),(5,1)] (more p2 (more p3 (more p5 empty))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certificate 1657 11 11 [(2,3),(3,2),(23,1)] (more p2 (more p3 (more p23 empty))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certificate 1697 3 11 [(2,5),(53,1)] (more p2 (more p53 empty)) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certificate 1759 6 11 [(2,1),(3,1),(293,1)] (more p2 (more p3 (more p293 empty))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certificate 1777 5 11 [(2,4),(3,1),(37,1)] (more p2 (more p3 (more p37 empty))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certificate 1861 2 11 [(2,2),(3,1),(5,1),(31,1)] (more p2 (more p3 (more p5 (more p31 empty)))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certificate 1867 2 11 [(2,1),(3,1),(311,1)] (more p2 (more p3 (more p311 empty))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certificate 1877 2 11 [(2,2),(7,1),(67,1)] (more p2 (more p7 (more p67 empty))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certificate 1879 6 11 [(2,1),(3,1),(313,1)] (more p2 (more p3 (more p313 empty))) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certificate 1949 2 11 [(2,2),(487,1)] (more p2 (more p487 empty)) (by decide +kernel)
private theorem p1979 : Nat.Prime 1979 :=
  certificate 1979 2 11 [(2,1),(23,1),(43,1)] (more p2 (more p23 (more p43 empty))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certificate 1999 3 11 [(2,1),(3,3),(37,1)] (more p2 (more p3 (more p37 empty))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certificate 2017 5 11 [(2,5),(3,2),(7,1)] (more p2 (more p3 (more p7 empty))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certificate 2143 3 12 [(2,1),(3,2),(7,1),(17,1)] (more p2 (more p3 (more p7 (more p17 empty)))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certificate 2237 2 12 [(2,2),(13,1),(43,1)] (more p2 (more p13 (more p43 empty))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certificate 2281 7 12 [(2,3),(3,1),(5,1),(19,1)] (more p2 (more p3 (more p5 (more p19 empty)))) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certificate 2297 5 12 [(2,3),(7,1),(41,1)] (more p2 (more p7 (more p41 empty))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certificate 2389 2 12 [(2,2),(3,1),(199,1)] (more p2 (more p3 (more p199 empty))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certificate 2441 6 12 [(2,3),(5,1),(61,1)] (more p2 (more p5 (more p61 empty))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certificate 2447 5 12 [(2,1),(1223,1)] (more p2 (more p1223 empty)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certificate 2459 2 12 [(2,1),(1229,1)] (more p2 (more p1229 empty)) (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 :=
  certificate 2707 2 12 [(2,1),(3,1),(11,1),(41,1)] (more p2 (more p3 (more p11 (more p41 empty)))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certificate 2767 3 12 [(2,1),(3,1),(461,1)] (more p2 (more p3 (more p461 empty))) (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 :=
  certificate 3041 3 12 [(2,5),(5,1),(19,1)] (more p2 (more p5 (more p19 empty))) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certificate 3119 7 12 [(2,1),(1559,1)] (more p2 (more p1559 empty)) (by decide +kernel)
private theorem p3361 : Nat.Prime 3361 :=
  certificate 3361 22 12 [(2,5),(3,1),(5,1),(7,1)] (more p2 (more p3 (more p5 (more p7 empty)))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certificate 3457 7 12 [(2,7),(3,3)] (more p2 (more p3 empty)) (by decide +kernel)
private theorem p3469 : Nat.Prime 3469 :=
  certificate 3469 2 12 [(2,2),(3,1),(17,2)] (more p2 (more p3 (more p17 empty))) (by decide +kernel)
private theorem p3637 : Nat.Prime 3637 :=
  certificate 3637 2 12 [(2,2),(3,2),(101,1)] (more p2 (more p3 (more p101 empty))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certificate 3917 2 12 [(2,2),(11,1),(89,1)] (more p2 (more p11 (more p89 empty))) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certificate 4001 3 12 [(2,5),(5,3)] (more p2 (more p5 empty)) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certificate 4211 6 13 [(2,1),(5,1),(421,1)] (more p2 (more p5 (more p421 empty))) (by decide +kernel)
private theorem p4337 : Nat.Prime 4337 :=
  certificate 4337 3 13 [(2,4),(271,1)] (more p2 (more p271 empty)) (by decide +kernel)
private theorem p4637 : Nat.Prime 4637 :=
  certificate 4637 2 13 [(2,2),(19,1),(61,1)] (more p2 (more p19 (more p61 empty))) (by decide +kernel)
private theorem p4801 : Nat.Prime 4801 :=
  certificate 4801 7 13 [(2,6),(3,1),(5,2)] (more p2 (more p3 (more p5 empty))) (by decide +kernel)
private theorem p4937 : Nat.Prime 4937 :=
  certificate 4937 3 13 [(2,3),(617,1)] (more p2 (more p617 empty)) (by decide +kernel)
private theorem p4999 : Nat.Prime 4999 :=
  certificate 4999 3 13 [(2,1),(3,1),(7,2),(17,1)] (more p2 (more p3 (more p7 (more p17 empty)))) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  certificate 5081 3 13 [(2,3),(5,1),(127,1)] (more p2 (more p5 (more p127 empty))) (by decide +kernel)
private theorem p6073 : Nat.Prime 6073 :=
  certificate 6073 10 13 [(2,3),(3,1),(11,1),(23,1)] (more p2 (more p3 (more p11 (more p23 empty)))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certificate 6173 2 13 [(2,2),(1543,1)] (more p2 (more p1543 empty)) (by decide +kernel)
private theorem p6563 : Nat.Prime 6563 :=
  certificate 6563 5 13 [(2,1),(17,1),(193,1)] (more p2 (more p17 (more p193 empty))) (by decide +kernel)
private theorem p6689 : Nat.Prime 6689 :=
  certificate 6689 3 13 [(2,5),(11,1),(19,1)] (more p2 (more p11 (more p19 empty))) (by decide +kernel)
private theorem p6703 : Nat.Prime 6703 :=
  certificate 6703 5 13 [(2,1),(3,1),(1117,1)] (more p2 (more p3 (more p1117 empty))) (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 :=
  certificate 7207 3 13 [(2,1),(3,1),(1201,1)] (more p2 (more p3 (more p1201 empty))) (by decide +kernel)
private theorem p7321 : Nat.Prime 7321 :=
  certificate 7321 7 13 [(2,3),(3,1),(5,1),(61,1)] (more p2 (more p3 (more p5 (more p61 empty)))) (by decide +kernel)
private theorem p7351 : Nat.Prime 7351 :=
  certificate 7351 6 13 [(2,1),(3,1),(5,2),(7,2)] (more p2 (more p3 (more p5 (more p7 empty)))) (by decide +kernel)
private theorem p9439 : Nat.Prime 9439 :=
  certificate 9439 22 14 [(2,1),(3,1),(11,2),(13,1)] (more p2 (more p3 (more p11 (more p13 empty)))) (by decide +kernel)
private theorem p9649 : Nat.Prime 9649 :=
  certificate 9649 7 14 [(2,4),(3,2),(67,1)] (more p2 (more p3 (more p67 empty))) (by decide +kernel)
private theorem p9697 : Nat.Prime 9697 :=
  certificate 9697 10 14 [(2,5),(3,1),(101,1)] (more p2 (more p3 (more p101 empty))) (by decide +kernel)
private theorem p9787 : Nat.Prime 9787 :=
  certificate 9787 3 14 [(2,1),(3,1),(7,1),(233,1)] (more p2 (more p3 (more p7 (more p233 empty)))) (by decide +kernel)
private theorem p10993 : Nat.Prime 10993 :=
  certificate 10993 7 14 [(2,4),(3,1),(229,1)] (more p2 (more p3 (more p229 empty))) (by decide +kernel)
private theorem p11161 : Nat.Prime 11161 :=
  certificate 11161 7 14 [(2,3),(3,2),(5,1),(31,1)] (more p2 (more p3 (more p5 (more p31 empty)))) (by decide +kernel)
private theorem p11527 : Nat.Prime 11527 :=
  certificate 11527 5 14 [(2,1),(3,1),(17,1),(113,1)] (more p2 (more p3 (more p17 (more p113 empty)))) (by decide +kernel)
private theorem p12041 : Nat.Prime 12041 :=
  certificate 12041 3 14 [(2,3),(5,1),(7,1),(43,1)] (more p2 (more p5 (more p7 (more p43 empty)))) (by decide +kernel)
private theorem p12241 : Nat.Prime 12241 :=
  certificate 12241 7 14 [(2,4),(3,2),(5,1),(17,1)] (more p2 (more p3 (more p5 (more p17 empty)))) (by decide +kernel)
private theorem p12301 : Nat.Prime 12301 :=
  certificate 12301 2 14 [(2,2),(3,1),(5,2),(41,1)] (more p2 (more p3 (more p5 (more p41 empty)))) (by decide +kernel)
private theorem p12613 : Nat.Prime 12613 :=
  certificate 12613 2 14 [(2,2),(3,1),(1051,1)] (more p2 (more p3 (more p1051 empty))) (by decide +kernel)
private theorem p13109 : Nat.Prime 13109 :=
  certificate 13109 2 14 [(2,2),(29,1),(113,1)] (more p2 (more p29 (more p113 empty))) (by decide +kernel)
private theorem p13829 : Nat.Prime 13829 :=
  certificate 13829 2 14 [(2,2),(3457,1)] (more p2 (more p3457 empty)) (by decide +kernel)
private theorem p14983 : Nat.Prime 14983 :=
  certificate 14983 3 14 [(2,1),(3,1),(11,1),(227,1)] (more p2 (more p3 (more p11 (more p227 empty)))) (by decide +kernel)
private theorem p15061 : Nat.Prime 15061 :=
  certificate 15061 2 14 [(2,2),(3,1),(5,1),(251,1)] (more p2 (more p3 (more p5 (more p251 empty)))) (by decide +kernel)
private theorem p15137 : Nat.Prime 15137 :=
  certificate 15137 3 14 [(2,5),(11,1),(43,1)] (more p2 (more p11 (more p43 empty))) (by decide +kernel)
private theorem p16421 : Nat.Prime 16421 :=
  certificate 16421 2 15 [(2,2),(5,1),(821,1)] (more p2 (more p5 (more p821 empty))) (by decide +kernel)
private theorem p16529 : Nat.Prime 16529 :=
  certificate 16529 3 15 [(2,4),(1033,1)] (more p2 (more p1033 empty)) (by decide +kernel)
private theorem p16603 : Nat.Prime 16603 :=
  certificate 16603 2 15 [(2,1),(3,1),(2767,1)] (more p2 (more p3 (more p2767 empty))) (by decide +kernel)
private theorem p16901 : Nat.Prime 16901 :=
  certificate 16901 2 15 [(2,2),(5,2),(13,2)] (more p2 (more p5 (more p13 empty))) (by decide +kernel)
private theorem p17977 : Nat.Prime 17977 :=
  certificate 17977 5 15 [(2,3),(3,1),(7,1),(107,1)] (more p2 (more p3 (more p7 (more p107 empty)))) (by decide +kernel)
private theorem p18481 : Nat.Prime 18481 :=
  certificate 18481 13 15 [(2,4),(3,1),(5,1),(7,1),(11,1)] (more p2 (more p3 (more p5 (more p7 (more p11 empty))))) (by decide +kernel)
private theorem p18671 : Nat.Prime 18671 :=
  certificate 18671 7 15 [(2,1),(5,1),(1867,1)] (more p2 (more p5 (more p1867 empty))) (by decide +kernel)
private theorem p18749 : Nat.Prime 18749 :=
  certificate 18749 2 15 [(2,2),(43,1),(109,1)] (more p2 (more p43 (more p109 empty))) (by decide +kernel)
private theorem p19819 : Nat.Prime 19819 :=
  certificate 19819 3 15 [(2,1),(3,3),(367,1)] (more p2 (more p3 (more p367 empty))) (by decide +kernel)
private theorem p20399 : Nat.Prime 20399 :=
  certificate 20399 7 15 [(2,1),(7,1),(31,1),(47,1)] (more p2 (more p7 (more p31 (more p47 empty)))) (by decide +kernel)
private theorem p20773 : Nat.Prime 20773 :=
  certificate 20773 2 15 [(2,2),(3,2),(577,1)] (more p2 (more p3 (more p577 empty))) (by decide +kernel)
private theorem p21839 : Nat.Prime 21839 :=
  certificate 21839 11 15 [(2,1),(61,1),(179,1)] (more p2 (more p61 (more p179 empty))) (by decide +kernel)
private theorem p23011 : Nat.Prime 23011 :=
  certificate 23011 7 15 [(2,1),(3,1),(5,1),(13,1),(59,1)] (more p2 (more p3 (more p5 (more p13 (more p59 empty))))) (by decide +kernel)
private theorem p23687 : Nat.Prime 23687 :=
  certificate 23687 5 15 [(2,1),(13,1),(911,1)] (more p2 (more p13 (more p911 empty))) (by decide +kernel)
private theorem p24179 : Nat.Prime 24179 :=
  certificate 24179 2 15 [(2,1),(7,1),(11,1),(157,1)] (more p2 (more p7 (more p11 (more p157 empty)))) (by decide +kernel)
private theorem p24281 : Nat.Prime 24281 :=
  certificate 24281 3 15 [(2,3),(5,1),(607,1)] (more p2 (more p5 (more p607 empty))) (by decide +kernel)
private theorem p24767 : Nat.Prime 24767 :=
  certificate 24767 5 15 [(2,1),(7,1),(29,1),(61,1)] (more p2 (more p7 (more p29 (more p61 empty)))) (by decide +kernel)
private theorem p24851 : Nat.Prime 24851 :=
  certificate 24851 2 15 [(2,1),(5,2),(7,1),(71,1)] (more p2 (more p5 (more p7 (more p71 empty)))) (by decide +kernel)
private theorem p25087 : Nat.Prime 25087 :=
  certificate 25087 3 15 [(2,1),(3,1),(37,1),(113,1)] (more p2 (more p3 (more p37 (more p113 empty)))) (by decide +kernel)
private theorem p25163 : Nat.Prime 25163 :=
  certificate 25163 2 15 [(2,1),(23,1),(547,1)] (more p2 (more p23 (more p547 empty))) (by decide +kernel)
private theorem p26423 : Nat.Prime 26423 :=
  certificate 26423 5 15 [(2,1),(11,1),(1201,1)] (more p2 (more p11 (more p1201 empty))) (by decide +kernel)
private theorem p31477 : Nat.Prime 31477 :=
  certificate 31477 6 15 [(2,2),(3,1),(43,1),(61,1)] (more p2 (more p3 (more p43 (more p61 empty)))) (by decide +kernel)
private theorem p31663 : Nat.Prime 31663 :=
  certificate 31663 3 15 [(2,1),(3,2),(1759,1)] (more p2 (more p3 (more p1759 empty))) (by decide +kernel)
private theorem p31859 : Nat.Prime 31859 :=
  certificate 31859 2 15 [(2,1),(17,1),(937,1)] (more p2 (more p17 (more p937 empty))) (by decide +kernel)
private theorem p32251 : Nat.Prime 32251 :=
  certificate 32251 3 15 [(2,1),(3,1),(5,3),(43,1)] (more p2 (more p3 (more p5 (more p43 empty)))) (by decide +kernel)
private theorem p32621 : Nat.Prime 32621 :=
  certificate 32621 3 15 [(2,2),(5,1),(7,1),(233,1)] (more p2 (more p5 (more p7 (more p233 empty)))) (by decide +kernel)
private theorem p32843 : Nat.Prime 32843 :=
  certificate 32843 2 16 [(2,1),(16421,1)] (more p2 (more p16421 empty)) (by decide +kernel)
private theorem p33289 : Nat.Prime 33289 :=
  certificate 33289 29 16 [(2,3),(3,1),(19,1),(73,1)] (more p2 (more p3 (more p19 (more p73 empty)))) (by decide +kernel)
private theorem p33479 : Nat.Prime 33479 :=
  certificate 33479 17 16 [(2,1),(19,1),(881,1)] (more p2 (more p19 (more p881 empty))) (by decide +kernel)
private theorem p33791 : Nat.Prime 33791 :=
  certificate 33791 7 16 [(2,1),(5,1),(31,1),(109,1)] (more p2 (more p5 (more p31 (more p109 empty)))) (by decide +kernel)
private theorem p35797 : Nat.Prime 35797 :=
  certificate 35797 2 16 [(2,2),(3,1),(19,1),(157,1)] (more p2 (more p3 (more p19 (more p157 empty)))) (by decide +kernel)
private theorem p35969 : Nat.Prime 35969 :=
  certificate 35969 3 16 [(2,7),(281,1)] (more p2 (more p281 empty)) (by decide +kernel)
private theorem p36389 : Nat.Prime 36389 :=
  certificate 36389 3 16 [(2,2),(11,1),(827,1)] (more p2 (more p11 (more p827 empty))) (by decide +kernel)
private theorem p41081 : Nat.Prime 41081 :=
  certificate 41081 3 16 [(2,3),(5,1),(13,1),(79,1)] (more p2 (more p5 (more p13 (more p79 empty)))) (by decide +kernel)
private theorem p42461 : Nat.Prime 42461 :=
  certificate 42461 2 16 [(2,2),(5,1),(11,1),(193,1)] (more p2 (more p5 (more p11 (more p193 empty)))) (by decide +kernel)
private theorem p44179 : Nat.Prime 44179 :=
  certificate 44179 2 16 [(2,1),(3,1),(37,1),(199,1)] (more p2 (more p3 (more p37 (more p199 empty)))) (by decide +kernel)
private theorem p48491 : Nat.Prime 48491 :=
  certificate 48491 2 16 [(2,1),(5,1),(13,1),(373,1)] (more p2 (more p5 (more p13 (more p373 empty)))) (by decide +kernel)
private theorem p48733 : Nat.Prime 48733 :=
  certificate 48733 2 16 [(2,2),(3,1),(31,1),(131,1)] (more p2 (more p3 (more p31 (more p131 empty)))) (by decide +kernel)
private theorem p54941 : Nat.Prime 54941 :=
  certificate 54941 2 16 [(2,2),(5,1),(41,1),(67,1)] (more p2 (more p5 (more p41 (more p67 empty)))) (by decide +kernel)
private theorem p60763 : Nat.Prime 60763 :=
  certificate 60763 3 16 [(2,1),(3,1),(13,1),(19,1),(41,1)] (more p2 (more p3 (more p13 (more p19 (more p41 empty))))) (by decide +kernel)
private theorem p64513 : Nat.Prime 64513 :=
  certificate 64513 5 16 [(2,10),(3,2),(7,1)] (more p2 (more p3 (more p7 empty))) (by decide +kernel)
private theorem p66169 : Nat.Prime 66169 :=
  certificate 66169 14 17 [(2,3),(3,2),(919,1)] (more p2 (more p3 (more p919 empty))) (by decide +kernel)
private theorem p66413 : Nat.Prime 66413 :=
  certificate 66413 2 17 [(2,2),(16603,1)] (more p2 (more p16603 empty)) (by decide +kernel)
private theorem p66683 : Nat.Prime 66683 :=
  certificate 66683 5 17 [(2,1),(7,1),(11,1),(433,1)] (more p2 (more p7 (more p11 (more p433 empty)))) (by decide +kernel)
private theorem p71263 : Nat.Prime 71263 :=
  certificate 71263 5 17 [(2,1),(3,2),(37,1),(107,1)] (more p2 (more p3 (more p37 (more p107 empty)))) (by decide +kernel)
private theorem p77323 : Nat.Prime 77323 :=
  certificate 77323 2 17 [(2,1),(3,1),(7,2),(263,1)] (more p2 (more p3 (more p7 (more p263 empty)))) (by decide +kernel)
private theorem p82163 : Nat.Prime 82163 :=
  certificate 82163 2 17 [(2,1),(41081,1)] (more p2 (more p41081 empty)) (by decide +kernel)
private theorem p86029 : Nat.Prime 86029 :=
  certificate 86029 2 17 [(2,2),(3,1),(67,1),(107,1)] (more p2 (more p3 (more p67 (more p107 empty)))) (by decide +kernel)
private theorem p86423 : Nat.Prime 86423 :=
  certificate 86423 5 17 [(2,1),(7,1),(6173,1)] (more p2 (more p7 (more p6173 empty))) (by decide +kernel)
private theorem p87281 : Nat.Prime 87281 :=
  certificate 87281 3 17 [(2,4),(5,1),(1091,1)] (more p2 (more p5 (more p1091 empty))) (by decide +kernel)
private theorem p87877 : Nat.Prime 87877 :=
  certificate 87877 2 17 [(2,2),(3,2),(2441,1)] (more p2 (more p3 (more p2441 empty))) (by decide +kernel)
private theorem p90469 : Nat.Prime 90469 :=
  certificate 90469 2 17 [(2,2),(3,2),(7,1),(359,1)] (more p2 (more p3 (more p7 (more p359 empty)))) (by decide +kernel)
private theorem p97871 : Nat.Prime 97871 :=
  certificate 97871 7 17 [(2,1),(5,1),(9787,1)] (more p2 (more p5 (more p9787 empty))) (by decide +kernel)
private theorem p106621 : Nat.Prime 106621 :=
  certificate 106621 10 17 [(2,2),(3,1),(5,1),(1777,1)] (more p2 (more p3 (more p5 (more p1777 empty)))) (by decide +kernel)
private theorem p109121 : Nat.Prime 109121 :=
  certificate 109121 3 17 [(2,6),(5,1),(11,1),(31,1)] (more p2 (more p5 (more p11 (more p31 empty)))) (by decide +kernel)
private theorem p129901 : Nat.Prime 129901 :=
  certificate 129901 6 17 [(2,2),(3,1),(5,2),(433,1)] (more p2 (more p3 (more p5 (more p433 empty)))) (by decide +kernel)
private theorem p130439 : Nat.Prime 130439 :=
  certificate 130439 11 17 [(2,1),(7,2),(11,3)] (more p2 (more p7 (more p11 empty))) (by decide +kernel)
private theorem p132233 : Nat.Prime 132233 :=
  certificate 132233 3 18 [(2,3),(16529,1)] (more p2 (more p16529 empty)) (by decide +kernel)
private theorem p132247 : Nat.Prime 132247 :=
  certificate 132247 3 18 [(2,1),(3,3),(31,1),(79,1)] (more p2 (more p3 (more p31 (more p79 empty)))) (by decide +kernel)
private theorem p133157 : Nat.Prime 133157 :=
  certificate 133157 2 18 [(2,2),(33289,1)] (more p2 (more p33289 empty)) (by decide +kernel)
private theorem p162593 : Nat.Prime 162593 :=
  certificate 162593 3 18 [(2,5),(5081,1)] (more p2 (more p5081 empty)) (by decide +kernel)
private theorem p189599 : Nat.Prime 189599 :=
  certificate 189599 7 18 [(2,1),(47,1),(2017,1)] (more p2 (more p47 (more p2017 empty))) (by decide +kernel)
private theorem p189881 : Nat.Prime 189881 :=
  certificate 189881 3 18 [(2,3),(5,1),(47,1),(101,1)] (more p2 (more p5 (more p47 (more p101 empty)))) (by decide +kernel)
private theorem p190321 : Nat.Prime 190321 :=
  certificate 190321 14 18 [(2,4),(3,1),(5,1),(13,1),(61,1)] (more p2 (more p3 (more p5 (more p13 (more p61 empty))))) (by decide +kernel)
private theorem p192383 : Nat.Prime 192383 :=
  certificate 192383 5 18 [(2,1),(43,1),(2237,1)] (more p2 (more p43 (more p2237 empty))) (by decide +kernel)
private theorem p193433 : Nat.Prime 193433 :=
  certificate 193433 3 18 [(2,3),(24179,1)] (more p2 (more p24179 empty)) (by decide +kernel)
private theorem p195743 : Nat.Prime 195743 :=
  certificate 195743 5 18 [(2,1),(97871,1)] (more p2 (more p97871 empty)) (by decide +kernel)
private theorem p220757 : Nat.Prime 220757 :=
  certificate 220757 2 18 [(2,2),(229,1),(241,1)] (more p2 (more p229 (more p241 empty))) (by decide +kernel)
private theorem p248533 : Nat.Prime 248533 :=
  certificate 248533 5 18 [(2,2),(3,1),(139,1),(149,1)] (more p2 (more p3 (more p139 (more p149 empty)))) (by decide +kernel)
private theorem p251969 : Nat.Prime 251969 :=
  certificate 251969 3 18 [(2,6),(31,1),(127,1)] (more p2 (more p31 (more p127 empty))) (by decide +kernel)
private theorem p259643 : Nat.Prime 259643 :=
  certificate 259643 2 18 [(2,1),(131,1),(991,1)] (more p2 (more p131 (more p991 empty))) (by decide +kernel)
private theorem p260969 : Nat.Prime 260969 :=
  certificate 260969 3 18 [(2,3),(32621,1)] (more p2 (more p32621 empty)) (by decide +kernel)
private theorem p264881 : Nat.Prime 264881 :=
  certificate 264881 3 19 [(2,4),(5,1),(7,1),(11,1),(43,1)] (more p2 (more p5 (more p7 (more p11 (more p43 empty))))) (by decide +kernel)
private theorem p295357 : Nat.Prime 295357 :=
  certificate 295357 2 19 [(2,2),(3,1),(151,1),(163,1)] (more p2 (more p3 (more p151 (more p163 empty)))) (by decide +kernel)
private theorem p297889 : Nat.Prime 297889 :=
  certificate 297889 13 19 [(2,5),(3,1),(29,1),(107,1)] (more p2 (more p3 (more p29 (more p107 empty)))) (by decide +kernel)
private theorem p331217 : Nat.Prime 331217 :=
  certificate 331217 3 19 [(2,4),(127,1),(163,1)] (more p2 (more p127 (more p163 empty))) (by decide +kernel)
private theorem p392849 : Nat.Prime 392849 :=
  certificate 392849 3 19 [(2,4),(43,1),(571,1)] (more p2 (more p43 (more p571 empty))) (by decide +kernel)
private theorem p425251 : Nat.Prime 425251 :=
  certificate 425251 7 19 [(2,1),(3,5),(5,3),(7,1)] (more p2 (more p3 (more p5 (more p7 empty)))) (by decide +kernel)
private theorem p476519 : Nat.Prime 476519 :=
  certificate 476519 7 19 [(2,1),(7,1),(101,1),(337,1)] (more p2 (more p7 (more p101 (more p337 empty)))) (by decide +kernel)
private theorem p521551 : Nat.Prime 521551 :=
  certificate 521551 6 19 [(2,1),(3,2),(5,2),(19,1),(61,1)] (more p2 (more p3 (more p5 (more p19 (more p61 empty))))) (by decide +kernel)
private theorem p534241 : Nat.Prime 534241 :=
  certificate 534241 13 20 [(2,5),(3,2),(5,1),(7,1),(53,1)] (more p2 (more p3 (more p5 (more p7 (more p53 empty))))) (by decide +kernel)
private theorem p584917 : Nat.Prime 584917 :=
  certificate 584917 5 20 [(2,2),(3,1),(79,1),(617,1)] (more p2 (more p3 (more p79 (more p617 empty)))) (by decide +kernel)
private theorem p601189 : Nat.Prime 601189 :=
  certificate 601189 10 20 [(2,2),(3,1),(7,1),(17,1),(421,1)] (more p2 (more p3 (more p7 (more p17 (more p421 empty))))) (by decide +kernel)
private theorem p624667 : Nat.Prime 624667 :=
  certificate 624667 2 20 [(2,1),(3,1),(7,1),(107,1),(139,1)] (more p2 (more p3 (more p7 (more p107 (more p139 empty))))) (by decide +kernel)
private theorem p654727 : Nat.Prime 654727 :=
  certificate 654727 3 20 [(2,1),(3,1),(109121,1)] (more p2 (more p3 (more p109121 empty))) (by decide +kernel)
private theorem p718759 : Nat.Prime 718759 :=
  certificate 718759 3 20 [(2,1),(3,2),(73,1),(547,1)] (more p2 (more p3 (more p73 (more p547 empty)))) (by decide +kernel)
private theorem p1038623 : Nat.Prime 1038623 :=
  certificate 1038623 5 20 [(2,1),(13,1),(43,1),(929,1)] (more p2 (more p13 (more p43 (more p929 empty)))) (by decide +kernel)
private theorem p1048273 : Nat.Prime 1048273 :=
  certificate 1048273 11 20 [(2,4),(3,1),(21839,1)] (more p2 (more p3 (more p21839 empty))) (by decide +kernel)
private theorem p1050977 : Nat.Prime 1050977 :=
  certificate 1050977 3 21 [(2,5),(32843,1)] (more p2 (more p32843 empty)) (by decide +kernel)
private theorem p1135171 : Nat.Prime 1135171 :=
  certificate 1135171 2 21 [(2,1),(3,2),(5,1),(12613,1)] (more p2 (more p3 (more p5 (more p12613 empty)))) (by decide +kernel)
private theorem p1154299 : Nat.Prime 1154299 :=
  certificate 1154299 3 21 [(2,1),(3,1),(192383,1)] (more p2 (more p3 (more p192383 empty))) (by decide +kernel)
private theorem p1222483 : Nat.Prime 1222483 :=
  certificate 1222483 2 21 [(2,1),(3,1),(67,1),(3041,1)] (more p2 (more p3 (more p67 (more p3041 empty)))) (by decide +kernel)
private theorem p1273331 : Nat.Prime 1273331 :=
  certificate 1273331 2 21 [(2,1),(5,1),(223,1),(571,1)] (more p2 (more p5 (more p223 (more p571 empty)))) (by decide +kernel)
private theorem p1396757 : Nat.Prime 1396757 :=
  certificate 1396757 2 21 [(2,2),(29,1),(12041,1)] (more p2 (more p29 (more p12041 empty))) (by decide +kernel)
private theorem p1551733 : Nat.Prime 1551733 :=
  certificate 1551733 2 21 [(2,2),(3,1),(7,3),(13,1),(29,1)] (more p2 (more p3 (more p7 (more p13 (more p29 empty))))) (by decide +kernel)
private theorem p1855519 : Nat.Prime 1855519 :=
  certificate 1855519 3 21 [(2,1),(3,1),(7,1),(44179,1)] (more p2 (more p3 (more p7 (more p44179 empty)))) (by decide +kernel)
private theorem p1931299 : Nat.Prime 1931299 :=
  certificate 1931299 10 21 [(2,1),(3,1),(409,1),(787,1)] (more p2 (more p3 (more p409 (more p787 empty)))) (by decide +kernel)
private theorem p1987303 : Nat.Prime 1987303 :=
  certificate 1987303 13 21 [(2,1),(3,1),(331217,1)] (more p2 (more p3 (more p331217 empty))) (by decide +kernel)
private theorem p2000497 : Nat.Prime 2000497 :=
  certificate 2000497 5 21 [(2,4),(3,1),(71,1),(587,1)] (more p2 (more p3 (more p71 (more p587 empty)))) (by decide +kernel)
private theorem p2046787 : Nat.Prime 2046787 :=
  certificate 2046787 2 21 [(2,1),(3,1),(7,1),(48733,1)] (more p2 (more p3 (more p7 (more p48733 empty)))) (by decide +kernel)
private theorem p2087759 : Nat.Prime 2087759 :=
  certificate 2087759 7 21 [(2,1),(19,1),(54941,1)] (more p2 (more p19 (more p54941 empty))) (by decide +kernel)
private theorem p2094751 : Nat.Prime 2094751 :=
  certificate 2094751 3 21 [(2,1),(3,2),(5,3),(7,2),(19,1)] (more p2 (more p3 (more p5 (more p7 (more p19 empty))))) (by decide +kernel)
private theorem p2115937 : Nat.Prime 2115937 :=
  certificate 2115937 7 22 [(2,5),(3,3),(31,1),(79,1)] (more p2 (more p3 (more p31 (more p79 empty)))) (by decide +kernel)
private theorem p2144509 : Nat.Prime 2144509 :=
  certificate 2144509 2 22 [(2,2),(3,1),(173,1),(1033,1)] (more p2 (more p3 (more p173 (more p1033 empty)))) (by decide +kernel)
private theorem p2556607 : Nat.Prime 2556607 :=
  certificate 2556607 5 22 [(2,1),(3,1),(13,1),(73,1),(449,1)] (more p2 (more p3 (more p13 (more p73 (more p449 empty))))) (by decide +kernel)
private theorem p2566411 : Nat.Prime 2566411 :=
  certificate 2566411 10 22 [(2,1),(3,1),(5,1),(7,1),(11,2),(101,1)] (more p2 (more p3 (more p5 (more p7 (more p11 (more p101 empty)))))) (by decide +kernel)
private theorem p2811191 : Nat.Prime 2811191 :=
  certificate 2811191 11 22 [(2,1),(5,1),(197,1),(1427,1)] (more p2 (more p5 (more p197 (more p1427 empty)))) (by decide +kernel)
private theorem p2857763 : Nat.Prime 2857763 :=
  certificate 2857763 2 22 [(2,1),(109,1),(13109,1)] (more p2 (more p109 (more p13109 empty))) (by decide +kernel)
private theorem p2882801 : Nat.Prime 2882801 :=
  certificate 2882801 3 22 [(2,4),(5,2),(7207,1)] (more p2 (more p5 (more p7207 empty))) (by decide +kernel)
private theorem p2986663 : Nat.Prime 2986663 :=
  certificate 2986663 3 22 [(2,1),(3,1),(7,1),(17,1),(47,1),(89,1)] (more p2 (more p3 (more p7 (more p17 (more p47 (more p89 empty)))))) (by decide +kernel)
private theorem p3142793 : Nat.Prime 3142793 :=
  certificate 3142793 3 22 [(2,3),(392849,1)] (more p2 (more p392849 empty)) (by decide +kernel)
private theorem p3229271 : Nat.Prime 3229271 :=
  certificate 3229271 11 22 [(2,1),(5,1),(11,1),(31,1),(947,1)] (more p2 (more p5 (more p11 (more p31 (more p947 empty))))) (by decide +kernel)
private theorem p3251861 : Nat.Prime 3251861 :=
  certificate 3251861 2 22 [(2,2),(5,1),(162593,1)] (more p2 (more p5 (more p162593 empty))) (by decide +kernel)
private theorem p4175519 : Nat.Prime 4175519 :=
  certificate 4175519 29 22 [(2,1),(2087759,1)] (more p2 (more p2087759 empty)) (by decide +kernel)
private theorem p4313921 : Nat.Prime 4313921 :=
  certificate 4313921 3 23 [(2,6),(5,1),(13,1),(17,1),(61,1)] (more p2 (more p5 (more p13 (more p17 (more p61 empty))))) (by decide +kernel)
private theorem p4478083 : Nat.Prime 4478083 :=
  certificate 4478083 2 23 [(2,1),(3,1),(7,1),(106621,1)] (more p2 (more p3 (more p7 (more p106621 empty)))) (by decide +kernel)
private theorem p4963639 : Nat.Prime 4963639 :=
  certificate 4963639 6 23 [(2,1),(3,1),(113,1),(7321,1)] (more p2 (more p3 (more p113 (more p7321 empty)))) (by decide +kernel)
private theorem p5227363 : Nat.Prime 5227363 :=
  certificate 5227363 2 23 [(2,1),(3,3),(7,1),(13829,1)] (more p2 (more p3 (more p7 (more p13829 empty)))) (by decide +kernel)
private theorem p5405971 : Nat.Prime 5405971 :=
  certificate 5405971 3 23 [(2,1),(3,1),(5,1),(79,1),(2281,1)] (more p2 (more p3 (more p5 (more p79 (more p2281 empty))))) (by decide +kernel)
private theorem p5715527 : Nat.Prime 5715527 :=
  certificate 5715527 5 23 [(2,1),(2857763,1)] (more p2 (more p2857763 empty)) (by decide +kernel)
private theorem p5765603 : Nat.Prime 5765603 :=
  certificate 5765603 2 23 [(2,1),(2882801,1)] (more p2 (more p2882801 empty)) (by decide +kernel)
private theorem p6093179 : Nat.Prime 6093179 :=
  certificate 6093179 2 23 [(2,1),(7,1),(13,1),(33479,1)] (more p2 (more p7 (more p13 (more p33479 empty)))) (by decide +kernel)
private theorem p8268991 : Nat.Prime 8268991 :=
  certificate 8268991 3 23 [(2,1),(3,1),(5,1),(19,1),(89,1),(163,1)] (more p2 (more p3 (more p5 (more p19 (more p89 (more p163 empty)))))) (by decide +kernel)
private theorem p8380543 : Nat.Prime 8380543 :=
  certificate 8380543 3 23 [(2,1),(3,1),(1396757,1)] (more p2 (more p3 (more p1396757 empty))) (by decide +kernel)
private theorem p8540801 : Nat.Prime 8540801 :=
  certificate 8540801 3 24 [(2,7),(5,2),(17,1),(157,1)] (more p2 (more p5 (more p17 (more p157 empty)))) (by decide +kernel)
private theorem p8680103 : Nat.Prime 8680103 :=
  certificate 8680103 5 24 [(2,1),(173,1),(25087,1)] (more p2 (more p173 (more p25087 empty))) (by decide +kernel)
private theorem p10832249 : Nat.Prime 10832249 :=
  certificate 10832249 3 24 [(2,3),(7,1),(193433,1)] (more p2 (more p7 (more p193433 empty))) (by decide +kernel)
private theorem p11531207 : Nat.Prime 11531207 :=
  certificate 11531207 5 24 [(2,1),(5765603,1)] (more p2 (more p5765603 empty)) (by decide +kernel)
private theorem p11946653 : Nat.Prime 11946653 :=
  certificate 11946653 2 24 [(2,2),(2986663,1)] (more p2 (more p2986663 empty)) (by decide +kernel)
private theorem p12098809 : Nat.Prime 12098809 :=
  certificate 12098809 11 24 [(2,3),(3,4),(18671,1)] (more p2 (more p3 (more p18671 empty))) (by decide +kernel)
private theorem p12224831 : Nat.Prime 12224831 :=
  certificate 12224831 11 24 [(2,1),(5,1),(1222483,1)] (more p2 (more p5 (more p1222483 empty))) (by decide +kernel)
private theorem p12579277 : Nat.Prime 12579277 :=
  certificate 12579277 5 24 [(2,2),(3,1),(1048273,1)] (more p2 (more p3 (more p1048273 empty))) (by decide +kernel)
private theorem p16625023 : Nat.Prime 16625023 :=
  certificate 16625023 3 24 [(2,1),(3,1),(89,1),(163,1),(191,1)] (more p2 (more p3 (more p89 (more p163 (more p191 empty))))) (by decide +kernel)
private theorem p16999681 : Nat.Prime 16999681 :=
  certificate 16999681 11 25 [(2,8),(3,1),(5,1),(19,1),(233,1)] (more p2 (more p3 (more p5 (more p19 (more p233 empty))))) (by decide +kernel)
private theorem p17360207 : Nat.Prime 17360207 :=
  certificate 17360207 5 25 [(2,1),(8680103,1)] (more p2 (more p8680103 empty)) (by decide +kernel)
private theorem p25021729 : Nat.Prime 25021729 :=
  certificate 25021729 13 25 [(2,5),(3,2),(283,1),(307,1)] (more p2 (more p3 (more p283 (more p307 empty)))) (by decide +kernel)
private theorem p27578269 : Nat.Prime 27578269 :=
  certificate 27578269 2 25 [(2,2),(3,2),(79,1),(9697,1)] (more p2 (more p3 (more p79 (more p9697 empty)))) (by decide +kernel)
private theorem p30796933 : Nat.Prime 30796933 :=
  certificate 30796933 5 25 [(2,2),(3,1),(2566411,1)] (more p2 (more p3 (more p2566411 empty))) (by decide +kernel)
private theorem p33331967 : Nat.Prime 33331967 :=
  certificate 33331967 5 25 [(2,1),(19,1),(43,1),(20399,1)] (more p2 (more p19 (more p43 (more p20399 empty)))) (by decide +kernel)
private theorem p34141697 : Nat.Prime 34141697 :=
  certificate 34141697 3 26 [(2,9),(66683,1)] (more p2 (more p66683 empty)) (by decide +kernel)
private theorem p54970697 : Nat.Prime 54970697 :=
  certificate 54970697 3 26 [(2,3),(11,1),(624667,1)] (more p2 (more p11 (more p624667 empty))) (by decide +kernel)
private theorem p59170721 : Nat.Prime 59170721 :=
  certificate 59170721 21 26 [(2,5),(5,1),(7,1),(23,1),(2297,1)] (more p2 (more p5 (more p7 (more p23 (more p2297 empty))))) (by decide +kernel)
private theorem p64000127 : Nat.Prime 64000127 :=
  certificate 64000127 5 26 [(2,1),(127,1),(251969,1)] (more p2 (more p127 (more p251969 empty))) (by decide +kernel)
private theorem p64165729 : Nat.Prime 64165729 :=
  certificate 64165729 7 26 [(2,5),(3,1),(11,1),(60763,1)] (more p2 (more p3 (more p11 (more p60763 empty)))) (by decide +kernel)
private theorem p66521599 : Nat.Prime 66521599 :=
  certificate 66521599 3 26 [(2,1),(3,1),(11,1),(13,1),(31,1),(41,1),(61,1)] (more p2 (more p3 (more p11 (more p13 (more p31 (more p41 (more p61 empty))))))) (by decide +kernel)
private theorem p69501953 : Nat.Prime 69501953 :=
  certificate 69501953 3 27 [(2,10),(13,1),(23,1),(227,1)] (more p2 (more p13 (more p23 (more p227 empty)))) (by decide +kernel)
private theorem p71679919 : Nat.Prime 71679919 :=
  certificate 71679919 3 27 [(2,1),(3,1),(11946653,1)] (more p2 (more p3 (more p11946653 empty))) (by decide +kernel)
private theorem p75893149 : Nat.Prime 75893149 :=
  certificate 75893149 2 27 [(2,2),(3,2),(89,1),(23687,1)] (more p2 (more p3 (more p89 (more p23687 empty)))) (by decide +kernel)
private theorem p77566609 : Nat.Prime 77566609 :=
  certificate 77566609 17 27 [(2,4),(3,2),(7,2),(10993,1)] (more p2 (more p3 (more p7 (more p10993 empty)))) (by decide +kernel)
private theorem p77693041 : Nat.Prime 77693041 :=
  certificate 77693041 11 27 [(2,4),(3,3),(5,1),(35969,1)] (more p2 (more p3 (more p5 (more p35969 empty)))) (by decide +kernel)
private theorem p90558509 : Nat.Prime 90558509 :=
  certificate 90558509 2 27 [(2,2),(109,1),(229,1),(907,1)] (more p2 (more p109 (more p229 (more p907 empty)))) (by decide +kernel)
private theorem p116014991 : Nat.Prime 116014991 :=
  certificate 116014991 11 27 [(2,1),(5,1),(7,1),(13,1),(23,2),(241,1)] (more p2 (more p5 (more p7 (more p13 (more p23 (more p241 empty)))))) (by decide +kernel)
private theorem p116028827 : Nat.Prime 116028827 :=
  certificate 116028827 2 27 [(2,1),(29,1),(2000497,1)] (more p2 (more p29 (more p2000497 empty))) (by decide +kernel)
private theorem p131824639 : Nat.Prime 131824639 :=
  certificate 131824639 3 27 [(2,1),(3,3),(11,1),(23,1),(9649,1)] (more p2 (more p3 (more p11 (more p23 (more p9649 empty))))) (by decide +kernel)
private theorem p139804673 : Nat.Prime 139804673 :=
  certificate 139804673 3 28 [(2,14),(7,1),(23,1),(53,1)] (more p2 (more p7 (more p23 (more p53 empty)))) (by decide +kernel)
private theorem p146697973 : Nat.Prime 146697973 :=
  certificate 146697973 2 28 [(2,2),(3,1),(12224831,1)] (more p2 (more p3 (more p12224831 empty))) (by decide +kernel)
private theorem p180987109 : Nat.Prime 180987109 :=
  certificate 180987109 2 28 [(2,2),(3,1),(761,1),(19819,1)] (more p2 (more p3 (more p761 (more p19819 empty)))) (by decide +kernel)
private theorem p184781599 : Nat.Prime 184781599 :=
  certificate 184781599 3 28 [(2,1),(3,1),(30796933,1)] (more p2 (more p3 (more p30796933 empty))) (by decide +kernel)
private theorem p214754989 : Nat.Prime 214754989 :=
  certificate 214754989 2 28 [(2,2),(3,1),(7,1),(2556607,1)] (more p2 (more p3 (more p7 (more p2556607 empty)))) (by decide +kernel)
private theorem p226256677 : Nat.Prime 226256677 :=
  certificate 226256677 2 28 [(2,2),(3,1),(599,1),(31477,1)] (more p2 (more p3 (more p599 (more p31477 empty)))) (by decide +kernel)
private theorem p262848511 : Nat.Prime 262848511 :=
  certificate 262848511 14 28 [(2,1),(3,3),(5,1),(487,1),(1999,1)] (more p2 (more p3 (more p5 (more p487 (more p1999 empty))))) (by decide +kernel)
private theorem p272019457 : Nat.Prime 272019457 :=
  certificate 272019457 5 29 [(2,12),(3,2),(47,1),(157,1)] (more p2 (more p3 (more p47 (more p157 empty)))) (by decide +kernel)
private theorem p420394291 : Nat.Prime 420394291 :=
  certificate 420394291 7 29 [(2,1),(3,1),(5,1),(211,1),(66413,1)] (more p2 (more p3 (more p5 (more p211 (more p66413 empty))))) (by decide +kernel)
private theorem p533286911 : Nat.Prime 533286911 :=
  certificate 533286911 11 29 [(2,1),(5,1),(13,1),(47,1),(87281,1)] (more p2 (more p5 (more p13 (more p47 (more p87281 empty))))) (by decide +kernel)
private theorem p558931969 : Nat.Prime 558931969 :=
  certificate 558931969 11 30 [(2,13),(3,3),(7,1),(19,2)] (more p2 (more p3 (more p7 (more p19 empty)))) (by decide +kernel)
private theorem p647415359 : Nat.Prime 647415359 :=
  certificate 647415359 13 30 [(2,1),(103,1),(3142793,1)] (more p2 (more p103 (more p3142793 empty))) (by decide +kernel)
private theorem p776930411 : Nat.Prime 776930411 :=
  certificate 776930411 2 30 [(2,1),(5,1),(77693041,1)] (more p2 (more p5 (more p77693041 empty))) (by decide +kernel)
private theorem p806991347 : Nat.Prime 806991347 :=
  certificate 806991347 2 30 [(2,1),(7,1),(3119,1),(18481,1)] (more p2 (more p7 (more p3119 (more p18481 empty)))) (by decide +kernel)
private theorem p812765923 : Nat.Prime 812765923 :=
  certificate 812765923 2 30 [(2,1),(3,1),(163,1),(307,1),(2707,1)] (more p2 (more p3 (more p163 (more p307 (more p2707 empty))))) (by decide +kernel)
private theorem p865061189 : Nat.Prime 865061189 :=
  certificate 865061189 2 30 [(2,2),(23,1),(107,1),(87877,1)] (more p2 (more p23 (more p107 (more p87877 empty)))) (by decide +kernel)
private theorem p920328823 : Nat.Prime 920328823 :=
  certificate 920328823 3 30 [(2,1),(3,2),(7,1),(97,1),(257,1),(293,1)] (more p2 (more p3 (more p7 (more p97 (more p257 (more p293 empty)))))) (by decide +kernel)
private theorem p1051680767 : Nat.Prime 1051680767 :=
  certificate 1051680767 5 30 [(2,1),(29,1),(31,1),(584917,1)] (more p2 (more p29 (more p31 (more p584917 empty)))) (by decide +kernel)
private theorem p1091174401 : Nat.Prime 1091174401 :=
  certificate 1091174401 13 31 [(2,17),(3,2),(5,2),(37,1)] (more p2 (more p3 (more p5 (more p37 empty)))) (by decide +kernel)
private theorem p1646716739 : Nat.Prime 1646716739 :=
  certificate 1646716739 2 31 [(2,1),(19,1),(479,1),(90469,1)] (more p2 (more p19 (more p479 (more p90469 empty)))) (by decide +kernel)
private theorem p1730122379 : Nat.Prime 1730122379 :=
  certificate 1730122379 2 31 [(2,1),(865061189,1)] (more p2 (more p865061189 empty)) (by decide +kernel)
private theorem p2130051071 : Nat.Prime 2130051071 :=
  certificate 2130051071 7 31 [(2,1),(5,1),(7,2),(61,1),(71263,1)] (more p2 (more p5 (more p7 (more p61 (more p71263 empty))))) (by decide +kernel)
private theorem p2137621687 : Nat.Prime 2137621687 :=
  certificate 2137621687 5 31 [(2,1),(3,1),(137,1),(233,1),(11161,1)] (more p2 (more p3 (more p137 (more p233 (more p11161 empty))))) (by decide +kernel)
private theorem p2225766401 : Nat.Prime 2225766401 :=
  certificate 2225766401 3 32 [(2,15),(5,2),(11,1),(13,1),(19,1)] (more p2 (more p5 (more p11 (more p13 (more p19 empty))))) (by decide +kernel)
private theorem p2783304257 : Nat.Prime 2783304257 :=
  certificate 2783304257 3 32 [(2,6),(197,1),(220757,1)] (more p2 (more p197 (more p220757 empty))) (by decide +kernel)
private theorem p2794257481 : Nat.Prime 2794257481 :=
  certificate 2794257481 13 32 [(2,3),(3,1),(5,1),(7,1),(137,1),(24281,1)] (more p2 (more p3 (more p5 (more p7 (more p137 (more p24281 empty)))))) (by decide +kernel)
private theorem p3467709533 : Nat.Prime 3467709533 :=
  certificate 3467709533 3 32 [(2,2),(7,1),(19,1),(1879,1),(3469,1)] (more p2 (more p7 (more p19 (more p1879 (more p3469 empty))))) (by decide +kernel)
private theorem p4216684543 : Nat.Prime 4216684543 :=
  certificate 4216684543 3 32 [(2,1),(3,1),(7,1),(31,1),(89,1),(36389,1)] (more p2 (more p3 (more p7 (more p31 (more p89 (more p36389 empty)))))) (by decide +kernel)
private theorem p4522377217 : Nat.Prime 4522377217 :=
  certificate 4522377217 10 33 [(2,17),(3,1),(7,1),(31,1),(53,1)] (more p2 (more p3 (more p7 (more p31 (more p53 empty))))) (by decide +kernel)
private theorem p7809680323 : Nat.Prime 7809680323 :=
  certificate 7809680323 7 33 [(2,1),(3,2),(83,1),(5227363,1)] (more p2 (more p3 (more p83 (more p5227363 empty)))) (by decide +kernel)
private theorem p8362524671 : Nat.Prime 8362524671 :=
  certificate 8362524671 13 33 [(2,1),(5,1),(433,1),(1931299,1)] (more p2 (more p5 (more p433 (more p1931299 empty)))) (by decide +kernel)
private theorem p9288155137 : Nat.Prime 9288155137 :=
  certificate 9288155137 5 34 [(2,17),(3,1),(13,1),(23,1),(79,1)] (more p2 (more p3 (more p13 (more p23 (more p79 empty))))) (by decide +kernel)
private theorem p15915794731 : Nat.Prime 15915794731 :=
  certificate 15915794731 2 34 [(2,1),(3,1),(5,1),(11,1),(587,1),(82163,1)] (more p2 (more p3 (more p5 (more p11 (more p587 (more p82163 empty)))))) (by decide +kernel)
private theorem p16481648639 : Nat.Prime 16481648639 :=
  certificate 16481648639 7 34 [(2,1),(7,1),(13,1),(90558509,1)] (more p2 (more p7 (more p13 (more p90558509 empty)))) (by decide +kernel)
private theorem p17895260161 : Nat.Prime 17895260161 :=
  certificate 17895260161 19 35 [(2,18),(3,2),(5,1),(37,1),(41,1)] (more p2 (more p3 (more p5 (more p37 (more p41 empty))))) (by decide +kernel)
private theorem p22771981247 : Nat.Prime 22771981247 :=
  certificate 22771981247 5 35 [(2,1),(7,1),(227,1),(1069,1),(6703,1)] (more p2 (more p7 (more p227 (more p1069 (more p6703 empty))))) (by decide +kernel)
private theorem p28858597147 : Nat.Prime 28858597147 :=
  certificate 28858597147 2 35 [(2,1),(3,2),(17,1),(19,1),(4963639,1)] (more p2 (more p3 (more p17 (more p19 (more p4963639 empty))))) (by decide +kernel)
private theorem p31323869887 : Nat.Prime 31323869887 :=
  certificate 31323869887 3 35 [(2,1),(3,1),(37,1),(71,1),(1987303,1)] (more p2 (more p3 (more p37 (more p71 (more p1987303 empty))))) (by decide +kernel)
private theorem p33644347391 : Nat.Prime 33644347391 :=
  certificate 33644347391 7 35 [(2,1),(5,1),(29,1),(116014991,1)] (more p2 (more p5 (more p29 (more p116014991 empty)))) (by decide +kernel)
private theorem p34536564371 : Nat.Prime 34536564371 :=
  certificate 34536564371 6 36 [(2,1),(5,1),(7,1),(11,1),(17,1),(53,1),(67,1),(743,1)] (more p2 (more p5 (more p7 (more p11 (more p17 (more p53 (more p67 (more p743 empty)))))))) (by decide +kernel)
private theorem p36592680961 : Nat.Prime 36592680961 :=
  certificate 36592680961 13 36 [(2,19),(3,3),(5,1),(11,1),(47,1)] (more p2 (more p3 (more p5 (more p11 (more p47 empty))))) (by decide +kernel)
private theorem p51595642459 : Nat.Prime 51595642459 :=
  certificate 51595642459 2 36 [(2,1),(3,2),(15061,1),(190321,1)] (more p2 (more p3 (more p15061 (more p190321 empty)))) (by decide +kernel)
private theorem p66486534143 : Nat.Prime 66486534143 :=
  certificate 66486534143 5 36 [(2,1),(7,1),(79,1),(2389,1),(25163,1)] (more p2 (more p7 (more p79 (more p2389 (more p25163 empty))))) (by decide +kernel)
private theorem p70465355777 : Nat.Prime 70465355777 :=
  certificate 70465355777 3 37 [(2,20),(17,1),(59,1),(67,1)] (more p2 (more p17 (more p59 (more p67 empty)))) (by decide +kernel)
private theorem p85901995601 : Nat.Prime 85901995601 :=
  certificate 85901995601 3 37 [(2,4),(5,2),(214754989,1)] (more p2 (more p5 (more p214754989 empty))) (by decide +kernel)
private theorem p94108553389 : Nat.Prime 94108553389 :=
  certificate 94108553389 2 37 [(2,2),(3,2),(3637,1),(718759,1)] (more p2 (more p3 (more p3637 (more p718759 empty)))) (by decide +kernel)
private theorem p101896169399 : Nat.Prime 101896169399 :=
  certificate 101896169399 13 37 [(2,1),(4211,1),(12098809,1)] (more p2 (more p4211 (more p12098809 empty))) (by decide +kernel)
private theorem p131549201347 : Nat.Prime 131549201347 :=
  certificate 131549201347 2 37 [(2,1),(3,1),(41,1),(89,1),(499,1),(12041,1)] (more p2 (more p3 (more p41 (more p89 (more p499 (more p12041 empty)))))) (by decide +kernel)
private theorem p135693074431 : Nat.Prime 135693074431 :=
  certificate 135693074431 6 37 [(2,1),(3,2),(5,1),(37,1),(47,1),(61,2),(233,1)] (more p2 (more p3 (more p5 (more p37 (more p47 (more p61 (more p233 empty))))))) (by decide +kernel)
private theorem p150458073089 : Nat.Prime 150458073089 :=
  certificate 150458073089 3 38 [(2,27),(19,1),(59,1)] (more p2 (more p19 (more p59 empty))) (by decide +kernel)
private theorem p158354420599 : Nat.Prime 158354420599 :=
  certificate 158354420599 12 38 [(2,1),(3,2),(11,1),(29,1),(27578269,1)] (more p2 (more p3 (more p11 (more p29 (more p27578269 empty))))) (by decide +kernel)
private theorem p261858787327 : Nat.Prime 261858787327 :=
  certificate 261858787327 3 38 [(2,1),(3,2),(17,1),(79,1),(10832249,1)] (more p2 (more p3 (more p17 (more p79 (more p10832249 empty))))) (by decide +kernel)
private theorem p263757788729 : Nat.Prime 263757788729 :=
  certificate 263757788729 3 38 [(2,3),(7,1),(197,1),(1039,1),(23011,1)] (more p2 (more p7 (more p197 (more p1039 (more p23011 empty))))) (by decide +kernel)
private theorem p285548216321 : Nat.Prime 285548216321 :=
  certificate 285548216321 3 39 [(2,26),(5,1),(23,1),(37,1)] (more p2 (more p5 (more p23 (more p37 empty)))) (by decide +kernel)
private theorem p515426861197 : Nat.Prime 515426861197 :=
  certificate 515426861197 11 39 [(2,2),(3,3),(13,2),(37,1),(617,1),(1237,1)] (more p2 (more p3 (more p13 (more p37 (more p617 (more p1237 empty)))))) (by decide +kernel)
private theorem p539085504511 : Nat.Prime 539085504511 :=
  certificate 539085504511 3 39 [(2,1),(3,2),(5,1),(7,2),(17,1),(19,1),(263,1),(1439,1)] (more p2 (more p3 (more p5 (more p7 (more p17 (more p19 (more p263 (more p1439 empty)))))))) (by decide +kernel)
private theorem p564202690421 : Nat.Prime 564202690421 :=
  certificate 564202690421 2 40 [(2,2),(5,1),(24851,1),(1135171,1)] (more p2 (more p5 (more p24851 (more p1135171 empty)))) (by decide +kernel)
private theorem p571935293441 : Nat.Prime 571935293441 :=
  certificate 571935293441 3 40 [(2,25),(5,1),(7,1),(487,1)] (more p2 (more p5 (more p7 (more p487 empty)))) (by decide +kernel)
private theorem p617984474603 : Nat.Prime 617984474603 :=
  certificate 617984474603 2 40 [(2,1),(11,1),(263,1),(353,1),(443,1),(683,1)] (more p2 (more p11 (more p263 (more p353 (more p443 (more p683 empty)))))) (by decide +kernel)
private theorem p940763930027 : Nat.Prime 940763930027 :=
  certificate 940763930027 2 40 [(2,1),(19,2),(131,1),(1487,1),(6689,1)] (more p2 (more p19 (more p131 (more p1487 (more p6689 empty))))) (by decide +kernel)
private theorem p1077332148223 : Nat.Prime 1077332148223 :=
  certificate 1077332148223 5 40 [(2,1),(3,1),(11,1),(89,1),(12241,1),(14983,1)] (more p2 (more p3 (more p11 (more p89 (more p12241 (more p14983 empty)))))) (by decide +kernel)
private theorem p1180277145601 : Nat.Prime 1180277145601 :=
  certificate 1180277145601 13 41 [(2,25),(3,1),(5,2),(7,1),(67,1)] (more p2 (more p3 (more p5 (more p7 (more p67 empty))))) (by decide +kernel)
private theorem p1417463769713 : Nat.Prime 1417463769713 :=
  certificate 1417463769713 3 41 [(2,4),(109,1),(812765923,1)] (more p2 (more p109 (more p812765923 empty))) (by decide +kernel)
private theorem p1508274141923 : Nat.Prime 1508274141923 :=
  certificate 1508274141923 2 41 [(2,1),(137,1),(331,1),(887,1),(18749,1)] (more p2 (more p137 (more p331 (more p887 (more p18749 empty))))) (by decide +kernel)
private theorem p1905869566889 : Nat.Prime 1905869566889 :=
  certificate 1905869566889 11 41 [(2,3),(7,1),(31,1),(131,1),(8380543,1)] (more p2 (more p7 (more p31 (more p131 (more p8380543 empty))))) (by decide +kernel)
private theorem p1984036414007 : Nat.Prime 1984036414007 :=
  certificate 1984036414007 5 41 [(2,1),(86029,1),(11531207,1)] (more p2 (more p86029 (more p11531207 empty))) (by decide +kernel)
private theorem p2118257737727 : Nat.Prime 2118257737727 :=
  certificate 2118257737727 5 41 [(2,1),(13,2),(19,2),(17360207,1)] (more p2 (more p13 (more p19 (more p17360207 empty)))) (by decide +kernel)
private theorem p2183174454911 : Nat.Prime 2183174454911 :=
  certificate 2183174454911 7 41 [(2,1),(5,1),(281,1),(776930411,1)] (more p2 (more p5 (more p281 (more p776930411 empty)))) (by decide +kernel)
private theorem p2227376750593 : Nat.Prime 2227376750593 :=
  certificate 2227376750593 10 42 [(2,25),(3,1),(7,1),(29,1),(109,1)] (more p2 (more p3 (more p7 (more p29 (more p109 empty))))) (by decide +kernel)
private theorem p2593952601973 : Nat.Prime 2593952601973 :=
  certificate 2593952601973 2 42 [(2,2),(3,1),(53,1),(163,1),(25021729,1)] (more p2 (more p3 (more p53 (more p163 (more p25021729 empty))))) (by decide +kernel)
private theorem p3952559242339 : Nat.Prime 3952559242339 :=
  certificate 3952559242339 2 42 [(2,1),(3,1),(7,1),(94108553389,1)] (more p2 (more p3 (more p7 (more p94108553389 empty)))) (by decide +kernel)
private theorem p4369693016063 : Nat.Prime 4369693016063 :=
  certificate 4369693016063 5 42 [(2,1),(11,2),(42461,1),(425251,1)] (more p2 (more p11 (more p42461 (more p425251 empty)))) (by decide +kernel)
private theorem p4612593549313 : Nat.Prime 4612593549313 :=
  certificate 4612593549313 5 43 [(2,26),(3,2),(7,1),(1091,1)] (more p2 (more p3 (more p7 (more p1091 empty)))) (by decide +kernel)
private theorem p5154268611971 : Nat.Prime 5154268611971 :=
  certificate 5154268611971 2 43 [(2,1),(5,1),(515426861197,1)] (more p2 (more p5 (more p515426861197 empty))) (by decide +kernel)
private theorem p6228006321269 : Nat.Prime 6228006321269 :=
  certificate 6228006321269 2 43 [(2,2),(449,1),(3467709533,1)] (more p2 (more p449 (more p3467709533 empty))) (by decide +kernel)
private theorem p7912733661871 : Nat.Prime 7912733661871 :=
  certificate 7912733661871 3 43 [(2,1),(3,1),(5,1),(263757788729,1)] (more p2 (more p3 (more p5 (more p263757788729 empty)))) (by decide +kernel)
private theorem p8581545983999 : Nat.Prime 8581545983999 :=
  certificate 8581545983999 7 43 [(2,1),(13,1),(409,1),(806991347,1)] (more p2 (more p13 (more p409 (more p806991347 empty)))) (by decide +kernel)
private theorem p9788498903041 : Nat.Prime 9788498903041 :=
  certificate 9788498903041 14 44 [(2,28),(3,1),(5,1),(11,1),(13,1),(17,1)] (more p2 (more p3 (more p5 (more p11 (more p13 (more p17 empty)))))) (by decide +kernel)
private theorem p13099046729467 : Nat.Prime 13099046729467 :=
  certificate 13099046729467 19 44 [(2,1),(3,1),(2183174454911,1)] (more p2 (more p3 (more p2183174454911 empty))) (by decide +kernel)
private theorem p15599492765651 : Nat.Prime 15599492765651 :=
  certificate 15599492765651 2 44 [(2,1),(5,2),(476519,1),(654727,1)] (more p2 (more p5 (more p476519 (more p654727 empty)))) (by decide +kernel)
private theorem p16599780163583 : Nat.Prime 16599780163583 :=
  certificate 16599780163583 5 44 [(2,1),(7,1),(11,1),(929,1),(116028827,1)] (more p2 (more p7 (more p11 (more p929 (more p116028827 empty))))) (by decide +kernel)
private theorem p19555522969601 : Nat.Prime 19555522969601 :=
  certificate 19555522969601 3 45 [(2,29),(5,2),(31,1),(47,1)] (more p2 (more p5 (more p31 (more p47 empty)))) (by decide +kernel)
private theorem p31198985531303 : Nat.Prime 31198985531303 :=
  certificate 31198985531303 5 45 [(2,1),(15599492765651,1)] (more p2 (more p15599492765651 empty)) (by decide +kernel)
private theorem p33221035163647 : Nat.Prime 33221035163647 :=
  certificate 33221035163647 5 45 [(2,1),(3,2),(11,1),(17,1),(23,1),(337,1),(1273331,1)] (more p2 (more p3 (more p11 (more p17 (more p23 (more p337 (more p1273331 empty))))))) (by decide +kernel)
private theorem p37877435816147 : Nat.Prime 37877435816147 :=
  certificate 37877435816147 2 46 [(2,1),(809,1),(1861,1),(12579277,1)] (more p2 (more p809 (more p1861 (more p12579277 empty)))) (by decide +kernel)
private theorem p39467528224769 : Nat.Prime 39467528224769 :=
  certificate 39467528224769 3 46 [(2,30),(7,1),(59,1),(89,1)] (more p2 (more p7 (more p59 (more p89 empty)))) (by decide +kernel)
private theorem p60914057589977 : Nat.Prime 60914057589977 :=
  certificate 60914057589977 3 46 [(2,3),(541,1),(6563,1),(2144509,1)] (more p2 (more p541 (more p6563 (more p2144509 empty)))) (by decide +kernel)
private theorem p66085588041727 : Nat.Prime 66085588041727 :=
  certificate 66085588041727 5 46 [(2,1),(3,1),(11,1),(61,1),(229,1),(71679919,1)] (more p2 (more p3 (more p11 (more p61 (more p229 (more p71679919 empty)))))) (by decide +kernel)
private theorem p77454366474241 : Nat.Prime 77454366474241 :=
  certificate 77454366474241 61 47 [(2,30),(3,2),(5,1),(7,1),(229,1)] (more p2 (more p3 (more p5 (more p7 (more p229 empty))))) (by decide +kernel)
private theorem p133651866058751 : Nat.Prime 133651866058751 :=
  certificate 133651866058751 17 47 [(2,1),(5,4),(13,1),(139,1),(59170721,1)] (more p2 (more p5 (more p13 (more p139 (more p59170721 empty))))) (by decide +kernel)
private theorem p143299436347393 : Nat.Prime 143299436347393 :=
  certificate 143299436347393 5 48 [(2,31),(3,1),(13,1),(29,1),(59,1)] (more p2 (more p3 (more p13 (more p29 (more p59 empty))))) (by decide +kernel)
private theorem p249438779176957 : Nat.Prime 249438779176957 :=
  certificate 249438779176957 2 48 [(2,2),(3,1),(97,1),(331,1),(647415359,1)] (more p2 (more p3 (more p97 (more p331 (more p647415359 empty))))) (by decide +kernel)
private theorem p278913028718591 : Nat.Prime 278913028718591 :=
  certificate 278913028718591 7 48 [(2,1),(5,1),(7,3),(47,1),(1730122379,1)] (more p2 (more p5 (more p7 (more p47 (more p1730122379 empty))))) (by decide +kernel)
private theorem p287655434649601 : Nat.Prime 287655434649601 :=
  certificate 287655434649601 33 49 [(2,32),(3,1),(5,2),(19,1),(47,1)] (more p2 (more p3 (more p5 (more p19 (more p47 empty))))) (by decide +kernel)
private theorem p474373473730427 : Nat.Prime 474373473730427 :=
  certificate 474373473730427 2 49 [(2,1),(6073,1),(132233,1),(295357,1)] (more p2 (more p6073 (more p132233 (more p295357 empty)))) (by decide +kernel)
private theorem p528903764800661 : Nat.Prime 528903764800661 :=
  certificate 528903764800661 2 49 [(2,2),(5,1),(167,1),(158354420599,1)] (more p2 (more p5 (more p167 (more p158354420599 empty)))) (by decide +kernel)
private theorem p554858522960363 : Nat.Prime 554858522960363 :=
  certificate 554858522960363 2 49 [(2,1),(37,1),(1249,1),(31663,1),(189599,1)] (more p2 (more p37 (more p1249 (more p31663 (more p189599 empty))))) (by decide +kernel)
private theorem p556769495482367 : Nat.Prime 556769495482367 :=
  certificate 556769495482367 5 49 [(2,1),(53,1),(109,1),(751,1),(64165729,1)] (more p2 (more p53 (more p109 (more p751 (more p64165729 empty))))) (by decide +kernel)
private theorem p570819183443869 : Nat.Prime 570819183443869 :=
  certificate 570819183443869 6 50 [(2,2),(3,1),(47,1),(1697,1),(2297,1),(259643,1)] (more p2 (more p3 (more p47 (more p1697 (more p2297 (more p259643 empty)))))) (by decide +kernel)
private theorem p625896994111489 : Nat.Prime 625896994111489 :=
  certificate 625896994111489 17 50 [(2,38),(3,2),(11,1),(23,1)] (more p2 (more p3 (more p11 (more p23 empty)))) (by decide +kernel)
private theorem p909058459587529 : Nat.Prime 909058459587529 :=
  certificate 909058459587529 7 50 [(2,3),(3,1),(37877435816147,1)] (more p2 (more p3 (more p37877435816147 empty))) (by decide +kernel)
private theorem p1062952866152447 : Nat.Prime 1062952866152447 :=
  certificate 1062952866152447 5 50 [(2,1),(17,1),(19,1),(37,1),(809,1),(54970697,1)] (more p2 (more p17 (more p19 (more p37 (more p809 (more p54970697 empty)))))) (by decide +kernel)
private theorem p1157579585617921 : Nat.Prime 1157579585617921 :=
  certificate 1157579585617921 13 51 [(2,36),(3,1),(5,1),(1123,1)] (more p2 (more p3 (more p5 (more p1123 empty)))) (by decide +kernel)
private theorem p2220120134909951 : Nat.Prime 2220120134909951 :=
  certificate 2220120134909951 14 51 [(2,1),(5,2),(7,1),(13,1),(181,1),(829,1),(3251861,1)] (more p2 (more p5 (more p7 (more p13 (more p181 (more p829 (more p3251861 empty))))))) (by decide +kernel)
private theorem p2299662929231873 : Nat.Prime 2299662929231873 :=
  certificate 2299662929231873 3 52 [(2,35),(17,1),(31,1),(127,1)] (more p2 (more p17 (more p31 (more p127 empty)))) (by decide +kernel)
private theorem p4230853081428031 : Nat.Prime 4230853081428031 :=
  certificate 4230853081428031 3 52 [(2,1),(3,1),(5,1),(103,2),(2459,1),(5405971,1)] (more p2 (more p3 (more p5 (more p103 (more p2459 (more p5405971 empty)))))) (by decide +kernel)
private theorem p4455736511823871 : Nat.Prime 4455736511823871 :=
  certificate 4455736511823871 3 52 [(2,1),(3,1),(5,1),(7,1),(13,1),(19,1),(85901995601,1)] (more p2 (more p3 (more p5 (more p7 (more p13 (more p19 (more p85901995601 empty))))))) (by decide +kernel)
private theorem p4641038580842497 : Nat.Prime 4641038580842497 :=
  certificate 4641038580842497 10 53 [(2,40),(3,2),(7,1),(67,1)] (more p2 (more p3 (more p7 (more p67 empty)))) (by decide +kernel)
private theorem p8078433529033267 : Nat.Prime 8078433529033267 :=
  certificate 8078433529033267 5 53 [(2,1),(3,1),(7,2),(71,1),(86423,1),(4478083,1)] (more p2 (more p3 (more p7 (more p71 (more p86423 (more p4478083 empty)))))) (by decide +kernel)
private theorem p8869760301268991 : Nat.Prime 8869760301268991 :=
  certificate 8869760301268991 11 53 [(2,1),(5,1),(151,1),(919,1),(1049,1),(6093179,1)] (more p2 (more p5 (more p151 (more p919 (more p1049 (more p6093179 empty)))))) (by decide +kernel)
private theorem p10110421734260737 : Nat.Prime 10110421734260737 :=
  certificate 10110421734260737 5 54 [(2,37),(3,1),(7,1),(31,1),(113,1)] (more p2 (more p3 (more p7 (more p31 (more p113 empty))))) (by decide +kernel)
private theorem p16911176029962239 : Nat.Prime 16911176029962239 :=
  certificate 16911176029962239 7 54 [(2,1),(17,1),(19,1),(199,1),(131549201347,1)] (more p2 (more p17 (more p19 (more p199 (more p131549201347 empty))))) (by decide +kernel)
private theorem p19039583990947067 : Nat.Prime 19039583990947067 :=
  certificate 19039583990947067 2 55 [(2,1),(47,1),(359,1),(564202690421,1)] (more p2 (more p47 (more p359 (more p564202690421 empty)))) (by decide +kernel)
private theorem p20213696642940929 : Nat.Prime 20213696642940929 :=
  certificate 20213696642940929 3 55 [(2,38),(151,1),(487,1)] (more p2 (more p151 (more p487 empty))) (by decide +kernel)
private theorem p20872432844138789 : Nat.Prime 20872432844138789 :=
  certificate 20872432844138789 2 55 [(2,2),(11,1),(474373473730427,1)] (more p2 (more p11 (more p474373473730427 empty))) (by decide +kernel)
private theorem p33829498885505023 : Nat.Prime 33829498885505023 :=
  certificate 33829498885505023 3 55 [(2,1),(3,2),(7,2),(17,1),(59,1),(691,1),(4801,1),(11527,1)] (more p2 (more p3 (more p7 (more p17 (more p59 (more p691 (more p4801 (more p11527 empty)))))))) (by decide +kernel)
private theorem p38140409100107777 : Nat.Prime 38140409100107777 :=
  certificate 38140409100107777 3 56 [(2,39),(7,1),(11,1),(17,1),(53,1)] (more p2 (more p7 (more p11 (more p17 (more p53 empty))))) (by decide +kernel)
private theorem p41864658491570219 : Nat.Prime 41864658491570219 :=
  certificate 41864658491570219 2 56 [(2,1),(3361,1),(6228006321269,1)] (more p2 (more p3361 (more p6228006321269 empty))) (by decide +kernel)
private theorem p69945981956784127 : Nat.Prime 69945981956784127 :=
  certificate 69945981956784127 3 56 [(2,1),(3,3),(23,2),(83,1),(163,1),(180987109,1)] (more p2 (more p3 (more p23 (more p83 (more p163 (more p180987109 empty)))))) (by decide +kernel)
private theorem p76124687549071361 : Nat.Prime 76124687549071361 :=
  certificate 76124687549071361 3 57 [(2,40),(5,1),(61,1),(227,1)] (more p2 (more p5 (more p61 (more p227 empty)))) (by decide +kernel)
private theorem p98147788126163627 : Nat.Prime 98147788126163627 :=
  certificate 98147788126163627 2 57 [(2,1),(179,1),(297889,1),(920328823,1)] (more p2 (more p179 (more p297889 (more p920328823 empty)))) (by decide +kernel)
private theorem p136010840132690749 : Nat.Prime 136010840132690749 :=
  certificate 136010840132690749 2 57 [(2,2),(3,2),(733,1),(5154268611971,1)] (more p2 (more p3 (more p733 (more p5154268611971 empty)))) (by decide +kernel)
private theorem p140048094564712447 : Nat.Prime 140048094564712447 :=
  certificate 140048094564712447 3 57 [(2,1),(3,1),(7,1),(181,1),(809,1),(22771981247,1)] (more p2 (more p3 (more p7 (more p181 (more p809 (more p22771981247 empty)))))) (by decide +kernel)
private theorem p164834385189666817 : Nat.Prime 164834385189666817 :=
  certificate 164834385189666817 10 58 [(2,42),(3,1),(13,1),(31,2)] (more p2 (more p3 (more p13 (more p31 empty)))) (by decide +kernel)
private theorem p267511179037900799 : Nat.Prime 267511179037900799 :=
  certificate 267511179037900799 7 58 [(2,1),(7,1),(11,1),(13,1),(53,1),(73,1),(34536564371,1)] (more p2 (more p7 (more p11 (more p13 (more p53 (more p73 (more p34536564371 empty))))))) (by decide +kernel)
private theorem p310648519166666839 : Nat.Prime 310648519166666839 :=
  certificate 310648519166666839 3 59 [(2,1),(3,1),(59,1),(79,1),(26423,1),(420394291,1)] (more p2 (more p3 (more p59 (more p79 (more p26423 (more p420394291 empty)))))) (by decide +kernel)
private theorem p314680227869491201 : Nat.Prime 314680227869491201 :=
  certificate 314680227869491201 68 59 [(2,43),(3,3),(5,2),(53,1)] (more p2 (more p3 (more p5 (more p53 empty)))) (by decide +kernel)
private theorem p347260331562436079 : Nat.Prime 347260331562436079 :=
  certificate 347260331562436079 7 59 [(2,1),(191,1),(909058459587529,1)] (more p2 (more p191 (more p909058459587529 empty))) (by decide +kernel)
private theorem p355049532102086519 : Nat.Prime 355049532102086519 :=
  certificate 355049532102086519 11 59 [(2,1),(311,1),(570819183443869,1)] (more p2 (more p311 (more p570819183443869 empty))) (by decide +kernel)
private theorem p550010900585644031 : Nat.Prime 550010900585644031 :=
  certificate 550010900585644031 14 59 [(2,1),(5,1),(13,1),(4230853081428031,1)] (more p2 (more p5 (more p13 (more p4230853081428031 empty)))) (by decide +kernel)
private theorem p592364088487575553 : Nat.Prime 592364088487575553 :=
  certificate 592364088487575553 10 60 [(2,47),(3,1),(23,1),(61,1)] (more p2 (more p3 (more p23 (more p61 empty)))) (by decide +kernel)
private theorem p790567544052305441 : Nat.Prime 790567544052305441 :=
  certificate 790567544052305441 6 60 [(2,5),(5,1),(48491,1),(101896169399,1)] (more p2 (more p5 (more p48491 (more p101896169399 empty)))) (by decide +kernel)
private theorem p1043134023165482441 : Nat.Prime 1043134023165482441 :=
  certificate 1043134023165482441 6 60 [(2,3),(5,1),(47,1),(554858522960363,1)] (more p2 (more p5 (more p47 (more p554858522960363 empty)))) (by decide +kernel)
private theorem p1137018168422694911 : Nat.Prime 1137018168422694911 :=
  certificate 1137018168422694911 23 60 [(2,1),(5,1),(11,2),(17,1),(23,1),(151,1),(15915794731,1)] (more p2 (more p5 (more p11 (more p17 (more p23 (more p151 (more p15915794731 empty))))))) (by decide +kernel)
private theorem p1187789217346879489 : Nat.Prime 1187789217346879489 :=
  certificate 1187789217346879489 21 61 [(2,45),(3,2),(11,2),(31,1)] (more p2 (more p3 (more p11 (more p31 empty)))) (by decide +kernel)
private theorem p1718069468050631413 : Nat.Prime 1718069468050631413 :=
  certificate 1718069468050631413 2 61 [(2,2),(3,3),(5715527,1),(2783304257,1)] (more p2 (more p3 (more p5715527 (more p2783304257 empty)))) (by decide +kernel)
private theorem p2270975296473661439 : Nat.Prime 2270975296473661439 :=
  certificate 2270975296473661439 7 61 [(2,1),(53,1),(227,1),(1153,1),(1279,1),(64000127,1)] (more p2 (more p53 (more p227 (more p1153 (more p1279 (more p64000127 empty)))))) (by decide +kernel)
private theorem p2746879113347203073 : Nat.Prime 2746879113347203073 :=
  certificate 2746879113347203073 3 62 [(2,45),(7,1),(19,1),(587,1)] (more p2 (more p7 (more p19 (more p587 empty)))) (by decide +kernel)
private theorem p4170649914293878783 : Nat.Prime 4170649914293878783 :=
  certificate 4170649914293878783 11 62 [(2,1),(3,2),(13,1),(151,1),(191,1),(617984474603,1)] (more p2 (more p3 (more p13 (more p151 (more p191 (more p617984474603 empty)))))) (by decide +kernel)
private theorem p4816881276449456129 : Nat.Prime 4816881276449456129 :=
  certificate 4816881276449456129 3 63 [(2,48),(109,1),(157,1)] (more p2 (more p109 (more p157 empty))) (by decide +kernel)
private theorem p7559050292652690043 : Nat.Prime 7559050292652690043 :=
  certificate 7559050292652690043 2 63 [(2,1),(3,1),(113,1),(1409,1),(7912733661871,1)] (more p2 (more p3 (more p113 (more p1409 (more p7912733661871 empty))))) (by decide +kernel)
private theorem p9018176778832707583 : Nat.Prime 9018176778832707583 :=
  certificate 9018176778832707583 5 63 [(2,1),(3,1),(67,1),(113,1),(1069,1),(2447,1),(75893149,1)] (more p2 (more p3 (more p67 (more p113 (more p1069 (more p2447 (more p75893149 empty))))))) (by decide +kernel)
private theorem p9808699250924584961 : Nat.Prime 9808699250924584961 :=
  certificate 9808699250924584961 3 64 [(2,47),(5,1),(53,1),(263,1)] (more p2 (more p5 (more p53 (more p263 empty)))) (by decide +kernel)
private theorem p10308416808303788479 : Nat.Prime 10308416808303788479 :=
  certificate 10308416808303788479 3 64 [(2,1),(3,1),(1718069468050631413,1)] (more p2 (more p3 (more p1718069468050631413 empty))) (by decide +kernel)
private theorem p17861416859639742463 : Nat.Prime 17861416859639742463 :=
  certificate 17861416859639742463 7 64 [(2,1),(3,3),(29,1),(37,1),(131,1),(1429,1),(1646716739,1)] (more p2 (more p3 (more p29 (more p37 (more p131 (more p1429 (more p1646716739 empty))))))) (by decide +kernel)
private theorem p22103104021180973057 : Nat.Prime 22103104021180973057 :=
  certificate 22103104021180973057 3 65 [(2,49),(7,1),(71,1),(79,1)] (more p2 (more p7 (more p71 (more p79 empty)))) (by decide +kernel)
private theorem p33237128199947681791 : Nat.Prime 33237128199947681791 :=
  certificate 33237128199947681791 6 65 [(2,1),(3,2),(5,1),(11,2),(233,1),(13099046729467,1)] (more p2 (more p3 (more p5 (more p11 (more p233 (more p13099046729467 empty)))))) (by decide +kernel)
private theorem p38585152757450145793 : Nat.Prime 38585152757450145793 :=
  certificate 38585152757450145793 5 66 [(2,49),(3,1),(11,1),(31,1),(67,1)] (more p2 (more p3 (more p11 (more p31 (more p67 empty))))) (by decide +kernel)
private theorem p72095311684807163903 : Nat.Prime 72095311684807163903 :=
  certificate 72095311684807163903 5 66 [(2,1),(19,1),(37,2),(151,1),(293,1),(31323869887,1)] (more p2 (more p19 (more p37 (more p151 (more p293 (more p31323869887 empty)))))) (by decide +kernel)
private theorem p76403567678340464641 : Nat.Prime 76403567678340464641 :=
  certificate 76403567678340464641 37 67 [(2,52),(3,2),(5,1),(13,1),(29,1)] (more p2 (more p3 (more p5 (more p13 (more p29 empty))))) (by decide +kernel)
private theorem p144957361206174154751 : Nat.Prime 144957361206174154751 :=
  certificate 144957361206174154751 11 67 [(2,1),(5,3),(7,1),(71,1),(157,1),(32843,1),(226256677,1)] (more p2 (more p5 (more p7 (more p71 (more p157 (more p32843 (more p226256677 empty))))))) (by decide +kernel)
private theorem p158643800473753092097 : Nat.Prime 158643800473753092097 :=
  certificate 158643800473753092097 5 68 [(2,53),(3,2),(19,1),(103,1)] (more p2 (more p3 (more p19 (more p103 empty)))) (by decide +kernel)
private theorem p284078057295276146687 : Nat.Prime 284078057295276146687 :=
  certificate 284078057295276146687 5 68 [(2,1),(7,1),(29,1),(41,1),(547,1),(31198985531303,1)] (more p2 (more p7 (more p29 (more p41 (more p547 (more p31198985531303 empty)))))) (by decide +kernel)
private theorem p349731532663083237377 : Nat.Prime 349731532663083237377 :=
  certificate 349731532663083237377 3 69 [(2,55),(17,1),(571,1)] (more p2 (more p17 (more p571 empty))) (by decide +kernel)
private theorem p535712182874975240191 : Nat.Prime 535712182874975240191 :=
  certificate 535712182874975240191 12 69 [(2,1),(3,2),(5,1),(7,2),(487,1),(249438779176957,1)] (more p2 (more p3 (more p5 (more p7 (more p487 (more p249438779176957 empty)))))) (by decide +kernel)
private theorem p689510110149677678593 : Nat.Prime 689510110149677678593 :=
  certificate 689510110149677678593 5 70 [(2,53),(3,1),(17,1),(19,1),(79,1)] (more p2 (more p3 (more p17 (more p19 (more p79 empty))))) (by decide +kernel)
private theorem p1081377320926439276543 : Nat.Prime 1081377320926439276543 :=
  certificate 1081377320926439276543 10 70 [(2,1),(11,1),(131,1),(449,1),(17977,1),(77323,1),(601189,1)] (more p2 (more p11 (more p131 (more p449 (more p17977 (more p77323 (more p601189 empty))))))) (by decide +kernel)
private theorem p1417823234688779550721 : Nat.Prime 1417823234688779550721 :=
  certificate 1417823234688779550721 19 71 [(2,54),(3,3),(5,1),(11,1),(53,1)] (more p2 (more p3 (more p5 (more p11 (more p53 empty))))) (by decide +kernel)
private theorem p1990299716199740497429 : Nat.Prime 1990299716199740497429 :=
  certificate 1990299716199740497429 2 71 [(2,2),(3,2),(53,1),(1043134023165482441,1)] (more p2 (more p3 (more p53 (more p1043134023165482441 empty)))) (by decide +kernel)
private theorem p2123951627463454359551 : Nat.Prime 2123951627463454359551 :=
  certificate 2123951627463454359551 13 71 [(2,1),(5,2),(7,1),(17,1),(587,1),(12301,1),(31859,1),(1551733,1)] (more p2 (more p5 (more p7 (more p17 (more p587 (more p12301 (more p31859 (more p1551733 empty)))))))) (by decide +kernel)
private theorem p2702880352362676879361 : Nat.Prime 2702880352362676879361 :=
  certificate 2702880352362676879361 3 72 [(2,57),(5,1),(11,2),(31,1)] (more p2 (more p5 (more p11 (more p31 empty)))) (by decide +kernel)
private theorem p4380669371941790941183 : Nat.Prime 4380669371941790941183 :=
  certificate 4380669371941790941183 3 72 [(2,1),(3,1),(13,1),(17,1),(41,1),(97,1),(883,1),(940763930027,1)] (more p2 (more p3 (more p13 (more p17 (more p41 (more p97 (more p883 (more p940763930027 empty)))))))) (by decide +kernel)
private theorem p5725408191877602082817 : Nat.Prime 5725408191877602082817 :=
  certificate 5725408191877602082817 3 73 [(2,61),(13,1),(191,1)] (more p2 (more p13 (more p191 empty))) (by decide +kernel)
private theorem p8441691256731333558271 : Nat.Prime 8441691256731333558271 :=
  certificate 8441691256731333558271 21 73 [(2,1),(3,1),(5,1),(47,1),(61,1),(98147788126163627,1)] (more p2 (more p3 (more p5 (more p47 (more p61 (more p98147788126163627 empty)))))) (by decide +kernel)
private theorem p9561754498456885395457 : Nat.Prime 9561754498456885395457 :=
  certificate 9561754498456885395457 7 74 [(2,59),(3,2),(19,1),(97,1)] (more p2 (more p3 (more p19 (more p97 empty)))) (by decide +kernel)
private theorem p18772444398760985886719 : Nat.Prime 18772444398760985886719 :=
  certificate 18772444398760985886719 17 74 [(2,1),(101,1),(181,1),(129901,1),(3952559242339,1)] (more p2 (more p101 (more p181 (more p129901 (more p3952559242339 empty))))) (by decide +kernel)
private theorem p20929848764256548290561 : Nat.Prime 20929848764256548290561 :=
  certificate 20929848764256548290561 11 75 [(2,58),(3,1),(5,1),(47,1),(103,1)] (more p2 (more p3 (more p5 (more p47 (more p103 empty))))) (by decide +kernel)
private theorem p35738549030179194273791 : Nat.Prime 35738549030179194273791 :=
  certificate 35738549030179194273791 26 75 [(2,1),(5,1),(47,1),(67,1),(71,1),(2046787,1),(7809680323,1)] (more p2 (more p5 (more p47 (more p67 (more p71 (more p2046787 (more p7809680323 empty))))))) (by decide +kernel)
private theorem p42490922052285345300481 : Nat.Prime 42490922052285345300481 :=
  certificate 42490922052285345300481 22 76 [(2,60),(3,4),(5,1),(7,1),(13,1)] (more p2 (more p3 (more p5 (more p7 (more p13 empty))))) (by decide +kernel)
private theorem p70845873536586139828223 : Nat.Prime 70845873536586139828223 :=
  certificate 70845873536586139828223 7 76 [(2,1),(19,1),(59,1),(89,1),(355049532102086519,1)] (more p2 (more p19 (more p59 (more p89 (more p355049532102086519 empty))))) (by decide +kernel)
private theorem p81257907644690574868481 : Nat.Prime 81257907644690574868481 :=
  certificate 81257907644690574868481 3 77 [(2,64),(5,1),(881,1)] (more p2 (more p5 (more p881 empty))) (by decide +kernel)
private theorem p145415683533052395388927 : Nat.Prime 145415683533052395388927 :=
  certificate 145415683533052395388927 3 77 [(2,1),(3,3),(7,1),(11,1),(13,1),(53,1),(79,1),(1657,1),(4999,1),(77566609,1)] (more p2 (more p3 (more p7 (more p11 (more p13 (more p53 (more p79 (more p1657 (more p4999 (more p77566609 empty)))))))))) (by decide +kernel)
private theorem p179046403822434121678849 : Nat.Prime 179046403822434121678849 :=
  certificate 179046403822434121678849 23 78 [(2,61),(3,1),(11,1),(13,1),(181,1)] (more p2 (more p3 (more p11 (more p13 (more p181 empty))))) (by decide +kernel)
private theorem p274300778533051818835967 : Nat.Prime 274300778533051818835967 :=
  certificate 274300778533051818835967 5 78 [(2,1),(7,1),(59,1),(1069,1),(310648519166666839,1)] (more p2 (more p7 (more p59 (more p1069 (more p310648519166666839 empty))))) (by decide +kernel)
private theorem p380256570649430269624321 : Nat.Prime 380256570649430269624321 :=
  certificate 380256570649430269624321 11 79 [(2,62),(3,1),(5,1),(23,1),(239,1)] (more p2 (more p3 (more p5 (more p23 (more p239 empty))))) (by decide +kernel)
private theorem p503478103792425073004059 : Nat.Prime 503478103792425073004059 :=
  certificate 503478103792425073004059 2 79 [(2,1),(3,1),(17,1),(653,1),(7559050292652690043,1)] (more p2 (more p3 (more p17 (more p653 (more p7559050292652690043 empty))))) (by decide +kernel)
private theorem p526437794061541611405311 : Nat.Prime 526437794061541611405311 :=
  certificate 526437794061541611405311 7 79 [(2,1),(5,1),(7,1),(11,1),(2281,1),(3917,1),(35797,1),(2137621687,1)] (more p2 (more p5 (more p7 (more p11 (more p2281 (more p3917 (more p35797 (more p2137621687 empty)))))))) (by decide +kernel)
private theorem p838127816988993477672961 : Nat.Prime 838127816988993477672961 :=
  certificate 838127816988993477672961 17 80 [(2,64),(3,1),(5,1),(13,1),(233,1)] (more p2 (more p3 (more p5 (more p13 (more p233 empty))))) (by decide +kernel)
private theorem p975260912432950284386303 : Nat.Prime 975260912432950284386303 :=
  certificate 975260912432950284386303 5 80 [(2,1),(103,1),(113,1),(151,1),(195743,1),(1417463769713,1)] (more p2 (more p103 (more p113 (more p151 (more p195743 (more p1417463769713 empty)))))) (by decide +kernel)
private theorem p1445044143758111435390977 : Nat.Prime 1445044143758111435390977 :=
  certificate 1445044143758111435390977 7 81 [(2,73),(3,2),(17,1)] (more p2 (more p3 (more p17 empty))) (by decide +kernel)
private theorem p2181733315085776088727551 : Nat.Prime 2181733315085776088727551 :=
  certificate 2181733315085776088727551 13 81 [(2,1),(5,2),(71,1),(353,1),(1154299,1),(1508274141923,1)] (more p2 (more p5 (more p71 (more p353 (more p1154299 (more p1508274141923 empty)))))) (by decide +kernel)
private theorem p3116060902419164878077953 : Nat.Prime 3116060902419164878077953 :=
  certificate 3116060902419164878077953 3 82 [(2,65),(13,1),(73,1),(89,1)] (more p2 (more p13 (more p73 (more p89 empty)))) (by decide +kernel)
private theorem p4137494015268610170159103 : Nat.Prime 4137494015268610170159103 :=
  certificate 4137494015268610170159103 3 82 [(2,1),(3,1),(13,1),(19,1),(331,1),(443,1),(19039583990947067,1)] (more p2 (more p3 (more p13 (more p19 (more p331 (more p443 (more p19039583990947067 empty))))))) (by decide +kernel)
private theorem p5774716338786627714285569 : Nat.Prime 5774716338786627714285569 :=
  certificate 5774716338786627714285569 3 83 [(2,67),(109,1),(359,1)] (more p2 (more p109 (more p359 empty))) (by decide +kernel)
private theorem p8732393496588922382188543 : Nat.Prime 8732393496588922382188543 :=
  certificate 8732393496588922382188543 3 83 [(2,1),(3,1),(17,1),(19,1),(29,2),(2811191,1),(1905869566889,1)] (more p2 (more p3 (more p17 (more p19 (more p29 (more p2811191 (more p1905869566889 empty))))))) (by decide +kernel)
private theorem p9933202748811119354183681 : Nat.Prime 9933202748811119354183681 :=
  certificate 9933202748811119354183681 6 84 [(2,68),(5,1),(53,1),(127,1)] (more p2 (more p5 (more p53 (more p127 empty)))) (by decide +kernel)
private theorem p19081016921939980838764543 : Nat.Prime 19081016921939980838764543 :=
  certificate 19081016921939980838764543 3 84 [(2,1),(3,1),(7,1),(17,1),(41,1),(1877,1),(347260331562436079,1)] (more p2 (more p3 (more p7 (more p17 (more p41 (more p1877 (more p347260331562436079 empty))))))) (by decide +kernel)
private theorem p23026258970472390061981697 : Nat.Prime 23026258970472390061981697 :=
  certificate 23026258970472390061981697 3 85 [(2,74),(23,1),(53,1)] (more p2 (more p23 (more p53 empty))) (by decide +kernel)
private theorem p35002180371029810323914751 : Nat.Prime 35002180371029810323914751 :=
  certificate 35002180371029810323914751 3 85 [(2,1),(3,1),(5,3),(13,1),(19,1),(239,1),(790567544052305441,1)] (more p2 (more p3 (more p5 (more p13 (more p19 (more p239 (more p790567544052305441 empty))))))) (by decide +kernel)
private theorem p44762721595311008274972673 : Nat.Prime 44762721595311008274972673 :=
  certificate 44762721595311008274972673 5 86 [(2,69),(3,1),(7,1),(23,1),(157,1)] (more p2 (more p3 (more p7 (more p23 (more p157 empty))))) (by decide +kernel)
private theorem p71294157087693392496820223 : Nat.Prime 71294157087693392496820223 :=
  certificate 71294157087693392496820223 5 86 [(2,1),(151,1),(167,1),(937,1),(24767,1),(60914057589977,1)] (more p2 (more p151 (more p167 (more p937 (more p24767 (more p60914057589977 empty)))))) (by decide +kernel)
private theorem p102939325185213243779448833 : Nat.Prime 102939325185213243779448833 :=
  certificate 102939325185213243779448833 3 87 [(2,70),(17,1),(23,1),(223,1)] (more p2 (more p17 (more p23 (more p223 empty)))) (by decide +kernel)
private theorem p129174432180795557764136959 : Nat.Prime 129174432180795557764136959 :=
  certificate 129174432180795557764136959 3 87 [(2,1),(3,1),(29,1),(373,1),(1990299716199740497429,1)] (more p2 (more p3 (more p29 (more p373 (more p1990299716199740497429 empty))))) (by decide +kernel)
private theorem p169651015897092004302028801 : Nat.Prime 169651015897092004302028801 :=
  certificate 169651015897092004302028801 26 88 [(2,72),(3,1),(5,2),(479,1)] (more p2 (more p3 (more p5 (more p479 empty)))) (by decide +kernel)
private theorem p294576498834925598785142783 : Nat.Prime 294576498834925598785142783 :=
  certificate 294576498834925598785142783 7 88 [(2,1),(7,1),(19,1),(151,1),(167,1),(1049,1),(41864658491570219,1)] (more p2 (more p7 (more p19 (more p151 (more p167 (more p1049 (more p41864658491570219 empty))))))) (by decide +kernel)
private theorem p428417809692417083431714817 : Nat.Prime 428417809692417083431714817 :=
  certificate 428417809692417083431714817 3 89 [(2,72),(257,1),(353,1)] (more p2 (more p257 (more p353 empty))) (by decide +kernel)
private theorem p500037219771618122742628351 : Nat.Prime 500037219771618122742628351 :=
  certificate 500037219771618122742628351 6 89 [(2,1),(3,2),(5,2),(13,1),(23,1),(491,1),(146697973,1),(51595642459,1)] (more p2 (more p3 (more p5 (more p13 (more p23 (more p491 (more p146697973 (more p51595642459 empty)))))))) (by decide +kernel)
private theorem p862426901300551826796445697 : Nat.Prime 862426901300551826796445697 :=
  certificate 862426901300551826796445697 3 90 [(2,73),(127,1),(719,1)] (more p2 (more p127 (more p719 empty))) (by decide +kernel)
private theorem p994483157627518585552240639 : Nat.Prime 994483157627518585552240639 :=
  certificate 994483157627518585552240639 7 90 [(2,1),(3,1),(7,1),(11,2),(109,1),(373,1),(1855519,1),(2593952601973,1)] (more p2 (more p3 (more p7 (more p11 (more p109 (more p373 (more p1855519 (more p2593952601973 empty)))))))) (by decide +kernel)
private theorem p1649277049409257851592900609 : Nat.Prime 1649277049409257851592900609 :=
  certificate 1649277049409257851592900609 7 91 [(2,78),(3,1),(17,1),(107,1)] (more p2 (more p3 (more p17 (more p107 empty)))) (by decide +kernel)
private theorem p2064543068446882973104472063 : Nat.Prime 2064543068446882973104472063 :=
  certificate 2064543068446882973104472063 5 91 [(2,1),(181,1),(1439,1),(189881,1),(20872432844138789,1)] (more p2 (more p181 (more p1439 (more p189881 (more p20872432844138789 empty))))) (by decide +kernel)
private theorem p3405166244535780813530202113 : Nat.Prime 3405166244535780813530202113 :=
  certificate 3405166244535780813530202113 3 92 [(2,76),(11,1),(17,1),(241,1)] (more p2 (more p11 (more p17 (more p241 empty)))) (by decide +kernel)
private theorem p4022473991176500835864543231 : Nat.Prime 4022473991176500835864543231 :=
  certificate 4022473991176500835864543231 3 92 [(2,1),(3,1),(5,1),(101,2),(163,1),(2794257481,1),(28858597147,1)] (more p2 (more p3 (more p5 (more p101 (more p163 (more p2794257481 (more p28858597147 empty))))))) (by decide +kernel)
private theorem p5594304230266696505952829441 : Nat.Prime 5594304230266696505952829441 :=
  certificate 5594304230266696505952829441 7 93 [(2,79),(3,1),(5,1),(617,1)] (more p2 (more p3 (more p5 (more p617 empty)))) (by decide +kernel)
private theorem p9260976241157866792836661247 : Nat.Prime 9260976241157866792836661247 :=
  certificate 9260976241157866792836661247 5 93 [(2,1),(17,1),(541,1),(503478103792425073004059,1)] (more p2 (more p17 (more p541 (more p503478103792425073004059 empty)))) (by decide +kernel)
private theorem p11690766022855819605349236737 : Nat.Prime 11690766022855819605349236737 :=
  certificate 11690766022855819605349236737 3 94 [(2,77),(11,1),(13,1),(541,1)] (more p2 (more p11 (more p13 (more p541 empty)))) (by decide +kernel)
private theorem p18019794919993306992229744639 : Nat.Prime 18019794919993306992229744639 :=
  certificate 18019794919993306992229744639 6 94 [(2,1),(3,2),(11,1),(13,1),(113,1),(281,1),(1621,1),(136010840132690749,1)] (more p2 (more p3 (more p11 (more p13 (more p113 (more p281 (more p1621 (more p136010840132690749 empty)))))))) (by decide +kernel)
private theorem p27450171891624673698172108801 : Nat.Prime 27450171891624673698172108801 :=
  certificate 27450171891624673698172108801 26 95 [(2,78),(3,1),(5,2),(7,1),(173,1)] (more p2 (more p3 (more p5 (more p7 (more p173 empty))))) (by decide +kernel)
private theorem p31970949994073579496985853951 : Nat.Prime 31970949994073579496985853951 :=
  certificate 31970949994073579496985853951 17 95 [(2,1),(5,2),(79,1),(113,1),(137,1),(1979,1),(133157,1),(1984036414007,1)] (more p2 (more p5 (more p79 (more p113 (more p137 (more p1979 (more p133157 (more p1984036414007 empty)))))))) (by decide +kernel)
private theorem p57012337190116104564555907073 : Nat.Prime 57012337190116104564555907073 :=
  certificate 57012337190116104564555907073 3 96 [(2,79),(257,1),(367,1)] (more p2 (more p257 (more p367 empty))) (by decide +kernel)
private theorem p61829906581280401825760018431 : Nat.Prime 61829906581280401825760018431 :=
  certificate 61829906581280401825760018431 15 96 [(2,1),(3,1),(5,1),(29,1),(53,1),(101,2),(248533,1),(528903764800661,1)] (more p2 (more p3 (more p5 (more p29 (more p53 (more p101 (more p248533 (more p528903764800661 empty)))))))) (by decide +kernel)
private theorem p81519076942434059879612153857 : Nat.Prime 81519076942434059879612153857 :=
  certificate 81519076942434059879612153857 5 97 [(2,80),(3,1),(7,1),(13,2),(19,1)] (more p2 (more p3 (more p7 (more p13 (more p19 empty))))) (by decide +kernel)
private theorem p156165410600358952901019697151 : Nat.Prime 156165410600358952901019697151 :=
  certificate 156165410600358952901019697151 7 97 [(2,1),(5,2),(19,2),(181,1),(4637,1),(10308416808303788479,1)] (more p2 (more p5 (more p19 (more p181 (more p4637 (more p10308416808303788479 empty)))))) (by decide +kernel)
private theorem p219608628687915077360425107457 : Nat.Prime 219608628687915077360425107457 :=
  certificate 219608628687915077360425107457 5 98 [(2,83),(3,3),(29,2)] (more p2 (more p3 (more p29 empty))) (by decide +kernel)
private theorem p255760346397670948200838594559 : Nat.Prime 255760346397670948200838594559 :=
  certificate 255760346397670948200838594559 7 98 [(2,1),(23,1),(67,1),(499,1),(991,1),(20773,1),(8078433529033267,1)] (more p2 (more p23 (more p67 (more p499 (more p991 (more p20773 (more p8078433529033267 empty))))))) (by decide +kernel)
private theorem p317536455779978499028324188161 : Nat.Prime 317536455779978499028324188161 :=
  certificate 317536455779978499028324188161 3 99 [(2,82),(5,1),(23,1),(571,1)] (more p2 (more p5 (more p23 (more p571 empty)))) (by decide +kernel)
private theorem p633201494391193552094203215871 : Nat.Prime 633201494391193552094203215871 :=
  certificate 633201494391193552094203215871 7 99 [(2,1),(3,1),(5,1),(7,1),(17,2),(29,1),(43,1),(53,1),(61,1),(4337,1),(3229271,1),(184781599,1)] (more p2 (more p3 (more p5 (more p7 (more p17 (more p29 (more p43 (more p53 (more p61 (more p4337 (more p3229271 (more p184781599 empty)))))))))))) (by decide +kernel)

set_option maxHeartbeats 4200000 in
theorem small_pairs (n : ℕ) (hn : 3 ≤ n) (hu : n < 100) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2^(n-1) ≤ p ∧ p < 2^n ∧
      2^(n-1) ≤ q ∧ q < 2^n ∧ p + q = 3 * 2^(n-1) := by
  interval_cases n
  · exact ⟨5, 7, p5, p7, by decide +kernel⟩
  · exact ⟨11, 13, p11, p13, by decide +kernel⟩
  · exact ⟨17, 31, p17, p31, by decide +kernel⟩
  · exact ⟨43, 53, p43, p53, by decide +kernel⟩
  · exact ⟨79, 113, p79, p113, by decide +kernel⟩
  · exact ⟨157, 227, p157, p227, by decide +kernel⟩
  · exact ⟨281, 487, p281, p487, by decide +kernel⟩
  · exact ⟨617, 919, p617, p919, by decide +kernel⟩
  · exact ⟨1123, 1949, p1123, p1949, by decide +kernel⟩
  · exact ⟨2143, 4001, p2143, p4001, by decide +kernel⟩
  · exact ⟨4937, 7351, p4937, p7351, by decide +kernel⟩
  · exact ⟨9439, 15137, p9439, p15137, by decide +kernel⟩
  · exact ⟨16901, 32251, p16901, p32251, by decide +kernel⟩
  · exact ⟨33791, 64513, p33791, p64513, by decide +kernel⟩
  · exact ⟨66169, 130439, p66169, p130439, by decide +kernel⟩
  · exact ⟨132247, 260969, p132247, p260969, by decide +kernel⟩
  · exact ⟨264881, 521551, p264881, p521551, by decide +kernel⟩
  · exact ⟨534241, 1038623, p534241, p1038623, by decide +kernel⟩
  · exact ⟨1050977, 2094751, p1050977, p2094751, by decide +kernel⟩
  · exact ⟨2115937, 4175519, p2115937, p4175519, by decide +kernel⟩
  · exact ⟨4313921, 8268991, p4313921, p8268991, by decide +kernel⟩
  · exact ⟨8540801, 16625023, p8540801, p16625023, by decide +kernel⟩
  · exact ⟨16999681, 33331967, p16999681, p33331967, by decide +kernel⟩
  · exact ⟨34141697, 66521599, p34141697, p66521599, by decide +kernel⟩
  · exact ⟨69501953, 131824639, p69501953, p131824639, by decide +kernel⟩
  · exact ⟨139804673, 262848511, p139804673, p262848511, by decide +kernel⟩
  · exact ⟨272019457, 533286911, p272019457, p533286911, by decide +kernel⟩
  · exact ⟨558931969, 1051680767, p558931969, p1051680767, by decide +kernel⟩
  · exact ⟨1091174401, 2130051071, p1091174401, p2130051071, by decide +kernel⟩
  · exact ⟨2225766401, 4216684543, p2225766401, p4216684543, by decide +kernel⟩
  · exact ⟨4522377217, 8362524671, p4522377217, p8362524671, by decide +kernel⟩
  · exact ⟨9288155137, 16481648639, p9288155137, p16481648639, by decide +kernel⟩
  · exact ⟨17895260161, 33644347391, p17895260161, p33644347391, by decide +kernel⟩
  · exact ⟨36592680961, 66486534143, p36592680961, p66486534143, by decide +kernel⟩
  · exact ⟨70465355777, 135693074431, p70465355777, p135693074431, by decide +kernel⟩
  · exact ⟨150458073089, 261858787327, p150458073089, p261858787327, by decide +kernel⟩
  · exact ⟨285548216321, 539085504511, p285548216321, p539085504511, by decide +kernel⟩
  · exact ⟨571935293441, 1077332148223, p571935293441, p1077332148223, by decide +kernel⟩
  · exact ⟨1180277145601, 2118257737727, p1180277145601, p2118257737727, by decide +kernel⟩
  · exact ⟨2227376750593, 4369693016063, p2227376750593, p4369693016063, by decide +kernel⟩
  · exact ⟨4612593549313, 8581545983999, p4612593549313, p8581545983999, by decide +kernel⟩
  · exact ⟨9788498903041, 16599780163583, p9788498903041, p16599780163583, by decide +kernel⟩
  · exact ⟨19555522969601, 33221035163647, p19555522969601, p33221035163647, by decide +kernel⟩
  · exact ⟨39467528224769, 66085588041727, p39467528224769, p66085588041727, by decide +kernel⟩
  · exact ⟨77454366474241, 133651866058751, p77454366474241, p133651866058751, by decide +kernel⟩
  · exact ⟨143299436347393, 278913028718591, p143299436347393, p278913028718591, by decide +kernel⟩
  · exact ⟨287655434649601, 556769495482367, p287655434649601, p556769495482367, by decide +kernel⟩
  · exact ⟨625896994111489, 1062952866152447, p625896994111489, p1062952866152447, by decide +kernel⟩
  · exact ⟨1157579585617921, 2220120134909951, p1157579585617921, p2220120134909951, by decide +kernel⟩
  · exact ⟨2299662929231873, 4455736511823871, p2299662929231873, p4455736511823871, by decide +kernel⟩
  · exact ⟨4641038580842497, 8869760301268991, p4641038580842497, p8869760301268991, by decide +kernel⟩
  · exact ⟨10110421734260737, 16911176029962239, p10110421734260737, p16911176029962239, by decide +kernel⟩
  · exact ⟨20213696642940929, 33829498885505023, p20213696642940929, p33829498885505023, by decide +kernel⟩
  · exact ⟨38140409100107777, 69945981956784127, p38140409100107777, p69945981956784127, by decide +kernel⟩
  · exact ⟨76124687549071361, 140048094564712447, p76124687549071361, p140048094564712447, by decide +kernel⟩
  · exact ⟨164834385189666817, 267511179037900799, p164834385189666817, p267511179037900799, by decide +kernel⟩
  · exact ⟨314680227869491201, 550010900585644031, p314680227869491201, p550010900585644031, by decide +kernel⟩
  · exact ⟨592364088487575553, 1137018168422694911, p592364088487575553, p1137018168422694911, by decide +kernel⟩
  · exact ⟨1187789217346879489, 2270975296473661439, p1187789217346879489, p2270975296473661439, by decide +kernel⟩
  · exact ⟨2746879113347203073, 4170649914293878783, p2746879113347203073, p4170649914293878783, by decide +kernel⟩
  · exact ⟨4816881276449456129, 9018176778832707583, p4816881276449456129, p9018176778832707583, by decide +kernel⟩
  · exact ⟨9808699250924584961, 17861416859639742463, p9808699250924584961, p17861416859639742463, by decide +kernel⟩
  · exact ⟨22103104021180973057, 33237128199947681791, p22103104021180973057, p33237128199947681791, by decide +kernel⟩
  · exact ⟨38585152757450145793, 72095311684807163903, p38585152757450145793, p72095311684807163903, by decide +kernel⟩
  · exact ⟨76403567678340464641, 144957361206174154751, p76403567678340464641, p144957361206174154751, by decide +kernel⟩
  · exact ⟨158643800473753092097, 284078057295276146687, p158643800473753092097, p284078057295276146687, by decide +kernel⟩
  · exact ⟨349731532663083237377, 535712182874975240191, p349731532663083237377, p535712182874975240191, by decide +kernel⟩
  · exact ⟨689510110149677678593, 1081377320926439276543, p689510110149677678593, p1081377320926439276543, by decide +kernel⟩
  · exact ⟨1417823234688779550721, 2123951627463454359551, p1417823234688779550721, p2123951627463454359551, by decide +kernel⟩
  · exact ⟨2702880352362676879361, 4380669371941790941183, p2702880352362676879361, p4380669371941790941183, by decide +kernel⟩
  · exact ⟨5725408191877602082817, 8441691256731333558271, p5725408191877602082817, p8441691256731333558271, by decide +kernel⟩
  · exact ⟨9561754498456885395457, 18772444398760985886719, p9561754498456885395457, p18772444398760985886719, by decide +kernel⟩
  · exact ⟨20929848764256548290561, 35738549030179194273791, p20929848764256548290561, p35738549030179194273791, by decide +kernel⟩
  · exact ⟨42490922052285345300481, 70845873536586139828223, p42490922052285345300481, p70845873536586139828223, by decide +kernel⟩
  · exact ⟨81257907644690574868481, 145415683533052395388927, p81257907644690574868481, p145415683533052395388927, by decide +kernel⟩
  · exact ⟨179046403822434121678849, 274300778533051818835967, p179046403822434121678849, p274300778533051818835967, by decide +kernel⟩
  · exact ⟨380256570649430269624321, 526437794061541611405311, p380256570649430269624321, p526437794061541611405311, by decide +kernel⟩
  · exact ⟨838127816988993477672961, 975260912432950284386303, p838127816988993477672961, p975260912432950284386303, by decide +kernel⟩
  · exact ⟨1445044143758111435390977, 2181733315085776088727551, p1445044143758111435390977, p2181733315085776088727551, by decide +kernel⟩
  · exact ⟨3116060902419164878077953, 4137494015268610170159103, p3116060902419164878077953, p4137494015268610170159103, by decide +kernel⟩
  · exact ⟨5774716338786627714285569, 8732393496588922382188543, p5774716338786627714285569, p8732393496588922382188543, by decide +kernel⟩
  · exact ⟨9933202748811119354183681, 19081016921939980838764543, p9933202748811119354183681, p19081016921939980838764543, by decide +kernel⟩
  · exact ⟨23026258970472390061981697, 35002180371029810323914751, p23026258970472390061981697, p35002180371029810323914751, by decide +kernel⟩
  · exact ⟨44762721595311008274972673, 71294157087693392496820223, p44762721595311008274972673, p71294157087693392496820223, by decide +kernel⟩
  · exact ⟨102939325185213243779448833, 129174432180795557764136959, p102939325185213243779448833, p129174432180795557764136959, by decide +kernel⟩
  · exact ⟨169651015897092004302028801, 294576498834925598785142783, p169651015897092004302028801, p294576498834925598785142783, by decide +kernel⟩
  · exact ⟨428417809692417083431714817, 500037219771618122742628351, p428417809692417083431714817, p500037219771618122742628351, by decide +kernel⟩
  · exact ⟨862426901300551826796445697, 994483157627518585552240639, p862426901300551826796445697, p994483157627518585552240639, by decide +kernel⟩
  · exact ⟨1649277049409257851592900609, 2064543068446882973104472063, p1649277049409257851592900609, p2064543068446882973104472063, by decide +kernel⟩
  · exact ⟨3405166244535780813530202113, 4022473991176500835864543231, p3405166244535780813530202113, p4022473991176500835864543231, by decide +kernel⟩
  · exact ⟨5594304230266696505952829441, 9260976241157866792836661247, p5594304230266696505952829441, p9260976241157866792836661247, by decide +kernel⟩
  · exact ⟨11690766022855819605349236737, 18019794919993306992229744639, p11690766022855819605349236737, p18019794919993306992229744639, by decide +kernel⟩
  · exact ⟨27450171891624673698172108801, 31970949994073579496985853951, p27450171891624673698172108801, p31970949994073579496985853951, by decide +kernel⟩
  · exact ⟨57012337190116104564555907073, 61829906581280401825760018431, p57012337190116104564555907073, p61829906581280401825760018431, by decide +kernel⟩
  · exact ⟨81519076942434059879612153857, 156165410600358952901019697151, p81519076942434059879612153857, p156165410600358952901019697151, by decide +kernel⟩
  · exact ⟨219608628687915077360425107457, 255760346397670948200838594559, p219608628687915077360425107457, p255760346397670948200838594559, by decide +kernel⟩
  · exact ⟨317536455779978499028324188161, 633201494391193552094203215871, p317536455779978499028324188161, p633201494391193552094203215871, by decide +kernel⟩

theorem small_rows {n k : ℕ} (hn : 3 ≤ n) (hu : n < 100)
    (hk : 0 < k) (hlt : k < n-1) : 0 < T n k := by
  obtain ⟨p,q,hp,hq,pl,pu,ql,qu,hs⟩ := small_pairs n hn hu
  apply pair_covers hn hk hp pl pu hq ql qu
  rw [hs]
  exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hlt) 3

/-- Two distinct primes cover every bit of a row of length at least three. -/
theorem cover_pair (h : H1) (g : H2) {n : ℕ} (hn : 3 ≤ n) :
    ∃ p r : ℕ, p.Prime ∧ 2^(n-1) ≤ p ∧ p < 2^n ∧
      r.Prime ∧ 2^(n-1) ≤ r ∧ r < 2^n ∧ p ≠ r ∧
      ∀ k : ℕ, k < n → (p / 2^k) % 2 = 1 ∨ (r / 2^k) % 2 = 1 := by
  by_cases hu : n < 100
  · obtain ⟨p,r,hp,hr,pl,pu,rl,ru,hs⟩ := small_pairs n hn hu
    refine ⟨p,r,hp,pl,pu,hr,rl,ru,glue (m := n-1) hn (by omega) hp pl ru ?_ ?_⟩
    · have he : (2:ℕ)^n = 2^(n-1) + 2^(n-1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega), pow_succ]
        ring
      omega
    · rw [hs]
      exact dvd_mul_left _ _
  · obtain ⟨p,r,hp,pl,pu,hr,rl,ru,ha,hd⟩ := near_pair h g (le_of_not_gt hu)
    exact ⟨p,r,hp,pl,pu,hr,rl,ru,glue hn (by omega) hp pl ru (by omega) hd⟩

theorem main : H1 → H2 → OMA.R_oeis_a096369_R1.H2 := by
  intro h g n k hn hk hkn
  obtain ⟨p,r,hp,pl,pu,hr,rl,ru,_,hb⟩ := cover_pair h g (show 3 ≤ n by omega)
  rcases hb k (by omega) with a|b
  · exact count_pos hp pl pu a
  · exact count_pos hr rl ru b

end OMA.R_oeis_a096369_R1_H2_R2
