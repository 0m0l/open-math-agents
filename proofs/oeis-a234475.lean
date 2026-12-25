import OMAStatements.S_oeis_a234475
import Mathlib.Tactic.Eval

-- Credit: @Cameron-Lyons
-- Source: OEIS A234475 and Zhi-Wei Sun, Problems on Combinatorial Properties
-- of Primes, Conjecture 4.4(ii), arXiv:1402.6641.
-- Counterexample announced in Left to Solve notes 2993401 and 2994474.

/-
There are 7795 unordered splits of 15595 with both summands greater than two.
For each split we compute both totients and refute primality of q(j)+1 by
a proper divisor or a failure of Fermat's congruence. Here q counts partitions
into distinct parts and j is the product of the totients divided by four.

The expensive step is computing q. All needed indices are even. Let E be the
pentagonal series, Q the series of q, and T the alternating square series.
We prove E(X) Q(X) = E(X^2) from the products in Mathlib. For the required
finite range we certify E(X) E(-X) = E(X^2) T(X^2). Extracting the even
terms gives T(X) sum_i q(2i) X^i = sum_i e(2i) X^i, where e denotes the
coefficients of E. The constant term of T is 1, so the solution is unique.

Each coefficient is represented in base 2^104. One layer holds the digits at
one place for all 3798720 coefficients, in base 2^128. The checked recurrence
between carries is R_k = T F_k + 2^104 R_(k+1), ending with R_70 = 0.
The estimate on the action of T rules out any ambiguity in packed arithmetic.
Two residue tables retain just the positions needed to reconstruct the answer.

The pure computations with eval% supply numerical hints. The kernel checks
the finite identities, all carries and digit bounds, the residue tables at
every queried position, and all 7795 cases. No correctness of the inverse
iteration, the projection hints or the suggested divisors is assumed.
-/

-- The generating functions and the finite coefficient comparison.
namespace Sun15595
open PowerSeries PowerSeries.WithPiTopology Nat.Partition Finset Filter

noncomputable def e (n : ℕ) : ℤ := coeff n (pentagonalSeries ℤ)
noncomputable def q (n : ℕ) : ℕ := (distincts n).card

theorem e_zero : e 0 = 1 := by
  simpa [e, show pentagonal 0 = 0 by decide] using coeff_pentagonalSeries_pentagonal ℤ 0

theorem e_at (k : ℤ) : e (pentagonal k) = (k.negOnePow : ℤ) := by
  simp only [e, coeff_pentagonalSeries_pentagonal, Int.cast_id]

theorem e_outside {n : ℕ} (h : n ∉ Set.range pentagonal) : e n = 0 :=
  coeff_pentagonalSeries_eq_zero ℤ h

theorem double_cont : Continuous (expand (R := ℤ) 2 (by decide)) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, tendsto_iff_coeff_tendsto]
  intro n
  simp only [coeff_expand]
  by_cases h : 2 ∣ n
  · simp only [if_pos h]
    exact (continuous_coeff ℤ (n / 2)).continuousAt
  · simp only [if_neg h]
    exact tendsto_const_nhds

theorem series_eq :
    pentagonalSeries ℤ * PowerSeries.mk (fun n ↦ (q n : ℤ)) =
    expand 2 (by decide) (pentagonalSeries ℤ) := by
  have hq : HasProd (fun n : ℕ ↦ 1 + (X : ℤ⟦X⟧)^(n + 1))
      (PowerSeries.mk (fun n ↦ (q n : ℤ))) := by
    simpa [Finset.sum_range_succ, countRestricted_two, q] using
      hasProd_powerSeriesMk_card_countRestricted ℤ (show 0 < 2 by decide)
  have hp := hasProd_one_sub_X_pow ℤ
  have he := hp.map (expand 2 (by decide)) double_cont
  apply (hp.mul hq).unique
  convert he using 1
  ext1 n
  simp only [Function.comp_apply, map_sub, map_one, map_pow, expand_X]
  rw [← pow_mul, mul_comm 2, pow_mul]
  ring

def cert (v w : ℕ) : Prop :=
  (1 < w ∧ w < v ∧ v % w = 0) ∨ (2 < v ∧ 2^v % v ≠ 2)

theorem cert_sound {v w : ℕ} (h : cert v w) : ¬ v.Prime := by
  intro hp
  rcases h with ⟨hw,hlt,hd⟩ | ⟨hv,hf⟩
  · exact hw.ne' ((Nat.prime_def_lt.mp hp).2 w hlt (Nat.dvd_of_mod_eq_zero hd))
  · let : Fact v.Prime := ⟨hp⟩
    apply hf
    have hx : (2:ℕ)^v % v = 2 % v := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      rw [Nat.cast_pow, ZMod.pow_card]
    exact hx.trans (Nat.mod_eq_of_lt hv)

def index (k : ℕ) : ℕ := k.totient * (15595 - k).totient / 4

end Sun15595

namespace SunCheck
open PowerSeries Finset

noncomputable def enc (B : ℤ) (n : ℕ) (f : ℤ⟦X⟧) : ℤ :=
  (trunc n f).eval B

def agree (n : ℕ) (f g : ℤ⟦X⟧) : Prop := ∀ i < n, coeff i f = coeff i g

theorem enc_eq (B : ℤ) (n : ℕ) (f : ℤ⟦X⟧) :
    enc B n f = ∑ i ∈ range n, coeff i f * B^i := by
  exact eval₂_trunc_eq_sum_range B (RingHom.id ℤ) n f

theorem enc_poly (B : ℤ) (n : ℕ) (p : Polynomial ℤ) :
    enc B n (p : ℤ⟦X⟧) ≡ p.eval B [ZMOD B^n] := by
  have d : Polynomial.X^n ∣ p - trunc n (p : ℤ⟦X⟧) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_sub, coeff_trunc, if_pos hi, Polynomial.coeff_coe, sub_self]
  obtain ⟨v,hv⟩ := d
  rw [Int.modEq_iff_dvd, enc, ← Polynomial.eval_sub, hv, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact dvd_mul_right _ _

theorem enc_mul (B : ℤ) (n : ℕ) (p q : ℤ⟦X⟧) :
    enc B n (p*q) ≡ enc B n p * enc B n q [ZMOD B^n] := by
  have h := enc_poly B n (trunc n p * trunc n q)
  rw [Polynomial.coe_mul, enc, trunc_trunc_mul_trunc, Polynomial.eval_mul] at h
  exact h

theorem enc_add (B : ℤ) (n : ℕ) (p q : ℤ⟦X⟧) :
    enc B n (p+q) = enc B n p + enc B n q := by
  simp [enc,Polynomial.eval_add]
theorem enc_sub (B : ℤ) (n : ℕ) (p q : ℤ⟦X⟧) :
    enc B n (p-q) = enc B n p - enc B n q := by
  simp [enc,Polynomial.eval_sub]

theorem enc_mono (B : ℤ) {m n : ℕ} (h : m ≤ n) (f : ℤ⟦X⟧) :
    enc B m f ≡ enc B n f [ZMOD B^m] := by
  have a := enc_poly B m (trunc n f)
  rw [enc, trunc_trunc_of_le _ h] at a
  exact a

theorem decode {B : ℤ} (hB : 0 < B) {n : ℕ} {f g : ℤ⟦X⟧}
    (h : enc B n f ≡ enc B n g [ZMOD B^n])
    (hb : ∀ i < n, |coeff i g - coeff i f| < B) : agree n f g := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hpre : enc B i f = enc B i g := by
      rw [enc_eq, enc_eq]
      exact sum_congr rfl fun j hj => by
        have hj' := mem_range.mp hj
        rw [ih j hj' (hj'.trans hi)]
    have hd := (enc_mono B hi f).trans
      ((Int.ModEq.of_dvd (pow_dvd_pow B hi) h).trans (enc_mono B hi g).symm)
    have hnext (p : ℤ⟦X⟧) : enc B (i+1) p = enc B i p + coeff i p * B^i := by
      rw [enc_eq,enc_eq,sum_range_succ]
    change enc B (i+1) f ≡ enc B (i+1) g [ZMOD B^(i+1)] at hd
    rw [hnext,hnext,hpre, Int.modEq_iff_dvd, add_sub_add_left_eq_sub, ← sub_mul, pow_succ',
        mul_dvd_mul_iff_right (pow_ne_zero i hB.ne')] at hd
    have hlt := hb i hi
    have hh : (coeff i g - coeff i f).natAbs < B.natAbs := by
      rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hB]
      exact hlt
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hh)).symm

theorem agree.mul {n : ℕ} {p q : ℤ⟦X⟧} (h : agree n p q) (r : ℤ⟦X⟧) :
    agree n (p*r) (q*r) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨u,v⟩ huv
  have eq : u+v=i := by simpa using huv
  exact congrArg (· * coeff v r) (h u (by omega))

theorem agree.cancel {n : ℕ} {p q r : ℤ⟦X⟧} (hr : coeff 0 r = 1)
    (h : agree n (r*p) (r*q)) : agree n p q := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have e := h i hi
    rw [coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
      Finset.sum_range_succ'] at e
    simp only [hr, one_mul, Nat.sub_zero] at e
    refine add_left_cancel (e.trans ?_)
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [ih (i-(j+1)) (by omega) (by omega)]

theorem coeff_prod_bound {n : ℕ} {p q : ℤ⟦X⟧} {C D : ℤ}
    (hp : ∀ i < n, |coeff i p| ≤ C) (hq : ∀ i < n, |coeff i q| ≤ D)
    {i : ℕ} (hi : i < n) : |coeff i (p*q)| ≤ n * (C*D) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (i+1), C*D := by
      apply sum_le_sum
      intro j hj
      have := mem_range.mp hj
      rw [abs_mul]
      exact mul_le_mul (hp j (by omega)) (hq (i-j) (by omega)) (abs_nonneg _)
        ((abs_nonneg _).trans (hp j (by omega)))
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi)
        (mul_nonneg ((abs_nonneg _).trans (hp i hi)) ((abs_nonneg _).trans (hq i hi)))

end SunCheck

namespace SunCheck
open PowerSeries Finset Sun15595

noncomputable def evenPart (f : ℤ⟦X⟧) := PowerSeries.mk (fun i => coeff (2*i) f)
noncomputable abbrev E : ℤ⟦X⟧ := pentagonalSeries ℤ
noncomputable abbrev Q : ℤ⟦X⟧ := PowerSeries.mk (fun n ↦ (q n : ℤ))
noncomputable abbrev lift2 := expand (R := ℤ) 2 (by decide)
noncomputable abbrev Em : ℤ⟦X⟧ := rescale (-1) E

theorem coeffE0 : coeff 0 E = 1 := e_zero

theorem e_le (n : ℕ) : |e n| ≤ 1 := by
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := h
    rw [e_at, Int.abs_negOnePow]
  · rw [e_outside h, abs_zero]
    decide

theorem even_lift_mul (p q : ℤ⟦X⟧) :
    evenPart (lift2 p * q) = p * evenPart q := by
  ext1 n
  rw [evenPart, coeff_mk, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_expand, lift2, ite_mul, zero_mul, evenPart, coeff_mk]
  rw [← sum_filter]
  refine sum_bij' (fun i _ => i/2) (fun i _ => 2*i) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_filter,mem_range]
    omega
  · simp only [mem_filter,mem_range]
    omega
  · simp only [mem_filter,mem_range]
    omega
  · simp only [mem_range]
    omega
  · intro i hi
    have ht := (mem_filter.mp hi).2
    rw [show 2*n-i = 2*(n-i/2) by omega]

theorem recover {n : ℕ} {T : ℤ⟦X⟧}
    (hT : agree (2*n) (E*Em) (lift2 (E*T))) :
    agree n (T * evenPart Q) (evenPart E) := by
  have h := hT.mul Q
  have hq : E * Q = lift2 E := series_eq
  rw [mul_right_comm E Em Q, hq, map_mul, mul_assoc (lift2 E)] at h
  have hu : coeff 0 (lift2 E) = 1 := by
    rw [lift2, coeff_expand, if_pos (dvd_zero _), Nat.zero_div, coeffE0]
  have h' := agree.cancel hu h
  rw [← even_lift_mul]
  intro i hi
  rw [evenPart, evenPart, coeff_mk, coeff_mk, ← h' (2*i) (by omega)]
  rw [Em, coeff_rescale, pow_mul, neg_one_sq, one_pow, one_mul]

theorem unique_even {n : ℕ} {T A : ℤ⟦X⟧}
    (hT : agree (2*n) (E*Em) (lift2 (E*T)))
    (h0 : coeff 0 T = 1)
    (hc : agree n (T*A) (evenPart E)) :
    ∀ i < n, coeff i A = (q (2*i) : ℤ) := by
  have hh : agree n (T*A) (T*evenPart Q) :=
    fun i hi => (hc i hi).trans ((recover hT i hi).symm)
  intro i hi
  rw [agree.cancel h0 hh i hi, evenPart, coeff_mk, Q, coeff_mk]

end SunCheck

namespace SunCheck
open PowerSeries Finset

def evSq : List ℕ := (List.range 974).map (fun j => (2*j+2)^2)
def odSq : List ℕ := (List.range 975).map (fun j => (2*j+1)^2)

noncomputable def sparse (ds : List ℕ) : ℤ⟦X⟧ :=
  (ds.map (fun i => (X : ℤ⟦X⟧)^i)).sum
noncomputable def T : ℤ⟦X⟧ :=
  1 + (sparse evSq + sparse evSq) -
    (sparse odSq + sparse odSq)

theorem sparse_nil : sparse [] = 0 := by simp [sparse]
theorem sparse_cons (d : ℕ) (ds : List ℕ) :
    sparse (d::ds) = X^d + sparse ds := by simp [sparse]
theorem sparse_append (ds es : List ℕ) :
    sparse (ds++es) = sparse ds + sparse es := by simp [sparse,List.sum_append]

theorem sparse_bound (ds : List ℕ) (i : ℕ) :
    |coeff i (sparse ds)| ≤ (ds.length : ℤ) := by
  induction ds with
  | nil => simp [sparse_nil]
  | cons d ds ih =>
    rw [sparse_cons,map_add,coeff_X_pow]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at ih ⊢
    split <;> omega

theorem sparse_zero (ds : List ℕ) (h : 0 ∉ ds) : coeff 0 (sparse ds) = 0 := by
  induction ds with
  | nil => simp [sparse_nil]
  | cons d ds ih =>
    simp only [List.mem_cons,not_or] at h
    rw [sparse_cons,map_add,coeff_X_pow,if_neg h.1,zero_add,ih h.2]


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem len_ev : evSq.length = 974 := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem len_od : odSq.length = 975 := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem pos_ev : 0 ∉ evSq := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem pos_od : 0 ∉ odSq := by decide +kernel

theorem coeffT0 : coeff 0 T = 1 := by
  rw [T,map_sub,map_add,map_add,map_add,sparse_zero _ pos_ev,sparse_zero _ pos_od,coeff_one]
  simp

theorem T_bound (n : ℕ) : |coeff n T| ≤ 3899 := by
  have a := sparse_bound evSq n
  have b := sparse_bound odSq n
  rw [len_ev] at a
  rw [len_od] at b
  rw [T,map_sub,map_add,map_add,map_add,coeff_one]
  rw [abs_le] at a b ⊢
  split <;> omega

theorem T_squares :
    T = 1 + (sparse evSq + sparse evSq) - (sparse odSq + sparse odSq) := by
  rfl

theorem enc_zero (x : ℤ) (n : ℕ) : enc x n 0 = 0 := by simp [enc]
theorem enc_xpow (x : ℤ) (n i : ℕ) : enc x n (X^i) ≡ x^i [ZMOD x^n] := by
  have h := enc_poly x n (Polynomial.X^i)
  rw [Polynomial.coe_pow,Polynomial.coe_X,Polynomial.eval_pow,Polynomial.eval_X] at h
  exact h
theorem enc_one (x : ℤ) (n : ℕ) : enc x n 1 ≡ 1 [ZMOD x^n] := by
  simpa only [pow_zero] using enc_xpow x n 0

end SunCheck

namespace SunCheck
open PowerSeries Finset Sun15595

def digit (b i x : ℕ) : ℕ := x / b ^ i % b
def stripe (b p n : ℕ) : ℕ := (b^n-1)/(b-1)*p

theorem stripe_rec (b p : ℕ) (hb : 1 < b) (n : ℕ) :
    stripe b p (n+1) = p + b * stripe b p n := by
  have pe : b^(n+1) - 1 = (b^n-1)*b + (b-1) := by
    have h1 : 1 ≤ b^n := by exact Nat.one_le_pow _ _ (by omega)
    rw [pow_succ,Nat.sub_mul,one_mul]
    have h2 : b ≤ b^n*b := by simpa using Nat.mul_le_mul_right b h1
    omega
  have dv : b-1 ∣ b^n-1 := Nat.sub_one_dvd_pow_sub_one b n
  obtain ⟨a,ha⟩ := dv
  rw [stripe,stripe,pe, ha,mul_assoc,← Nat.mul_succ, Nat.mul_div_cancel_left _ (by omega),
    Nat.mul_div_cancel_left _ (by omega)]
  rw [Nat.succ_eq_add_one]
  ring

theorem digit_stripe (b p : ℕ) (hb : 1 < b) (hp : p < b) (n i : ℕ) (hi : i < n) :
    digit b i (stripe b p n) = p := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [stripe_rec b p hb n]
    cases i with
    | zero => simp only [digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp]
    | succ i =>
      rw [digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hp,zero_add]
      exact ih _ (by omega)

theorem digit_and (w i a b : ℕ) :
    digit (2^w) i (a &&& b) = digit (2^w) i a &&& digit (2^w) i b := by
  simp only [digit,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem block_sums {M : Type*} [AddCommMonoid M] (b n : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (b*n), f i = ∑ t ∈ range n, ∑ j ∈ range b, f (b*t+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add,mul_one,sum_range_add,sum_range_succ,ih]

theorem digit_sum (b x n : ℕ) (_hb : 0 < b) :
    (∑ j ∈ range n, digit b j x * b^j) + x / b^n * b^n = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,pow_succ,← Nat.div_div_eq_div_mul, mul_comm (b^n) b,
      ← mul_assoc,← add_mul, digit,mul_comm (_ / b) b, Nat.mod_add_div]
    exact ih

def loPent (h : ℕ) := h*(3*h-1)
def hiPent (h : ℕ) := h*(3*h+1)

theorem lo_val (h : ℕ) : loPent h = 2 * pentagonal (h : ℤ) := by
  cases h with
  | zero => decide
  | succ h =>
    rw [← Nat.cast_inj (R := ℤ)]
    rw [loPent,Nat.cast_mul,Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_mul, Nat.cast_ofNat,two_mul_natCast_pentagonal]

theorem hi_val (h : ℕ) : hiPent h = 2 * pentagonal (-(h : ℤ)) := by
  rw [← Nat.cast_inj (R := ℤ)]
  simp only [hiPent,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    two_mul_natCast_pentagonal_neg]

theorem bracket (k : ℤ) :
    3*k.natAbs*k.natAbs ≤ 2*pentagonal k + k.natAbs ∧
    2*pentagonal k ≤ 3*k.natAbs*k.natAbs + k.natAbs := by
  let a := k.natAbs
  have hl : loPent a + a = 3*a*a := by
    unfold loPent
    cases a with
    | zero => rfl
    | succ t =>
      have h : 3*(t+1)-1+1=3*(t+1) := by omega
      nlinarith [congrArg (fun z => (t+1)*z) h]
  have hr : hiPent a = 3*a*a+a := by unfold hiPent; ring
  have h : k = (a : ℤ) ∨ k = -(a : ℤ) := by unfold a; omega
  change 3*a*a ≤ 2*pentagonal k + a ∧ 2*pentagonal k ≤ 3*a*a+a
  rcases h with h|h
  · rw [h,←lo_val]; omega
  · rw [h,←hi_val]; omega

noncomputable def twins (h n : ℕ) : ℤ :=
  (if pentagonal (h : ℤ) = n then 1 else 0) +
  (if h ≠ 0 ∧ pentagonal (-(h : ℤ)) = n then 1 else 0)

theorem twins_zero {h n : ℕ} (hn : ∀ k : ℤ, pentagonal k = n → h ≠ k.natAbs) :
    twins h n = 0 := by
  have hp : pentagonal (h : ℤ) ≠ n := fun e => hn _ e (by simp)
  have hm : pentagonal (-(h : ℤ)) ≠ n := fun e => hn _ e (by simp)
  simp only [twins,hp,hm, and_false, if_false, zero_add]

theorem twins_eq (k : ℤ) : twins k.natAbs (pentagonal k) = 1 := by
  unfold twins
  simp only [pentagonal_inj]
  split_ifs <;> first | rfl | omega

theorem e_sum (n a l : ℕ)
    (hc : ∀ k : ℤ, pentagonal k = n → a ≤ k.natAbs ∧ k.natAbs < a+l) :
    e n = ∑ i ∈ range l, (-1:ℤ)^(a+i) * twins (a+i) n := by
  by_cases hm : n ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := hm
    obtain ⟨ha,hb⟩ := hc k rfl
    rw [sum_eq_single (k.natAbs-a)]
    · rw [show a+(k.natAbs-a) = k.natAbs by omega, twins_eq, mul_one,e_at]
      exact Int.coe_negOnePow ℤ k
    · intro i _ hi
      rw [twins_zero (h := a+i) (n := pentagonal k) (by
        intro j hj
        rw [pentagonal_inj.mp hj]
        omega),mul_zero]
    · intro h
      exact (h (by rw [mem_range]; omega)).elim
  · rw [e_outside hm]
    symm
    refine sum_eq_zero ?_
    intro i _
    rw [twins_zero (h := a+i) (n := n) (fun k hk => (hm ⟨k,hk⟩).elim),mul_zero]


end SunCheck

namespace SunCheck
open PowerSeries Finset Sun15595

def up (v : ℤ) (b : ℕ) : ℤ :=
  if 0 ≤ v then ↑(v.natAbs <<< b) else -↑(v.natAbs <<< b)

theorem up_val (v : ℤ) (b : ℕ) : up v b = v * 2^b := by
  simp only [up, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Int.natCast_natAbs]
  split
  · rw [abs_of_nonneg (by assumption)]
  · rw [abs_of_neg (by omega),neg_mul,neg_neg]

def foldPack (w : ℕ) (f : ℕ → ℕ) (s : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, a, _ => s a
  | d+1, a, m =>
    if m ≤ 1 then s a
    else
      let k := m/2
      foldPack w f s d a k +
        up (foldPack w f s d (a+k) (m-k)) (w*(f (a+k) - f a))

def encode (w : ℕ) (f : ℕ → ℕ) (s : ℕ → ℤ) (m : ℕ) :=
  up (foldPack w f s 13 0 m) (w*f 0)

theorem fold_val (w : ℕ) (f : ℕ → ℕ) (s : ℕ → ℤ) (hf : Monotone f)
    (d a m : ℕ) (hm : 0 < m) (hu : m ≤ 2^d) :
    foldPack w f s d a m * (2^w : ℤ)^(f a) =
      ∑ i ∈ range m, s (a+i) * (2^w : ℤ)^(f (a+i)) := by
  induction d generalizing a m with
  | zero =>
    have : m = 1 := by simp only [pow_zero] at hu; omega
    simp [this,foldPack]
  | succ d ih =>
    rw [foldPack]
    split
    · have : m = 1 := by omega
      simp [this]
    · rw [pow_succ] at hu
      let k := m/2
      have hk : 0 < k := by unfold k; omega
      have hka := ih a k hk (by unfold k; omega)
      have hkb := ih (a+k) (m-k) (by unfold k; omega) (by unfold k; omega)
      have hz : up (foldPack w f s d (a+k) (m-k)) (w*(f (a+k)-f a)) * (2^w:ℤ)^f a =
          foldPack w f s d (a+k) (m-k) * (2^w:ℤ)^f (a+k) := by
        rw [up_val,pow_mul,mul_assoc,←pow_add, Nat.sub_add_cancel (hf (by omega))]
      rw [add_mul,hka,hz,hkb]
      have eq : k+(m-k) = m := by unfold k; omega
      conv => rhs; rw [← eq, sum_range_add]
      simp only [add_assoc]

theorem encode_val (w : ℕ) (f : ℕ → ℕ) (s : ℕ → ℤ) (hf : Monotone f)
    {m : ℕ} (hm : 0 < m) (hu : m ≤ 8192) :
    encode w f s m = ∑ i ∈ range m, s i * (2^w:ℤ)^(f i) := by
  rw [encode,up_val,pow_mul,fold_val w f s hf 13 0 m hm hu]
  simp only [zero_add]

def lowerDeg (h : ℕ) := loPent h / 2
def upperDeg (h : ℕ) := hiPent h / 2

theorem lower_eq (h : ℕ) : lowerDeg h = pentagonal (h : ℤ) := by
  rw [lowerDeg,lo_val,Nat.mul_div_cancel_left _ (by decide)]

theorem upper_eq (h : ℕ) : upperDeg h = pentagonal (-(h : ℤ)) := by
  rw [upperDeg,hi_val,Nat.mul_div_cancel_left _ (by decide)]

theorem lower_mono : Monotone lowerDeg := by
  intro i j h
  rw [lower_eq,lower_eq]
  exact pentagonal_strictMonoOn.monotoneOn (by simp) (by simp) (by exact_mod_cast h)

theorem upper_mono : Monotone upperDeg := by
  intro i j h
  rw [upper_eq,upper_eq]
  exact pentagonal_strictAntiOn.antitoneOn (by simp) (by simp) (by omega)

def sg (alt : Bool) (d i : ℕ) : ℤ :=
  (-1:ℤ)^i * (if alt then (-1:ℤ)^d else 1)

def bot (w : ℕ) (alt : Bool) (m : ℕ) :=
  encode w lowerDeg (fun i => sg alt (lowerDeg i) i) m
def top (w : ℕ) (alt : Bool) (m : ℕ) :=
  encode w upperDeg (fun i => if i = 0 then 0 else sg alt (upperDeg i) i) m

def evenDeg (j : ℕ) := (2*j+2)^2
def oddDeg (j : ℕ) := (2*j+1)^2

def plusSq (w : ℕ) := encode w evenDeg (fun _ => 1) 974
def minusSq (w : ℕ) := encode w oddDeg (fun _ => 1) 975

end SunCheck

namespace SunCheck
open PowerSeries Finset Sun15595

theorem rescale_enc (x : ℤ) (n : ℕ) : enc x n Em = enc (-x) n E := by
  rw [Em,enc_eq,enc_eq]
  apply sum_congr rfl
  intro i _
  rw [coeff_rescale,neg_pow]
  ring

theorem lift_enc (x : ℤ) (n : ℕ) (f : ℤ⟦X⟧) :
    enc x (2*n) (lift2 f) = enc (x^2) n f := by
  rw [lift2,enc_eq,enc_eq, block_sums]
  apply sum_congr rfl
  intro j _
  rw [sum_range_succ, sum_range_one]
  rw [Nat.add_zero,coeff_expand,coeff_expand,if_pos (by omega),if_neg (by omega),
    Nat.mul_div_cancel_left _ (by decide),zero_mul,add_zero,pow_mul]

theorem congr_sum {m : ℤ} {f g : ℕ → ℤ} (n : ℕ)
    (h : ∀ i < n, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ range n, f i) ≡ (∑ i ∈ range n, g i) [ZMOD m] := by
  induction n with
  | zero => simp [Int.ModEq]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem mask_single (x : ℤ) (n k : ℕ) :
    (∑ j ∈ range n, (if k = j then 1 else 0 : ℤ)*x^j) ≡ x^k [ZMOD x^n] := by
  have h := enc_xpow x n k
  rw [enc_eq] at h
  simp only [coeff_X_pow] at h
  simpa only [eq_comm] using h

theorem both_terms (x : ℤ) (n h : ℕ) :
    (∑ j ∈ range n, twins h j*x^j) ≡
      x^(lowerDeg h) + (if h=0 then 0 else x^(upperDeg h)) [ZMOD x^n] := by
  simp only [twins,add_mul,sum_add_distrib,lower_eq,upper_eq]
  refine (mask_single _ _ _).add ?_
  by_cases hh : h = 0
  · simp [hh,Int.ModEq]
  · simp only [if_neg hh,and_iff_right hh]
    exact mask_single _ _ _

theorem e_power (x : ℤ) (n l : ℕ) (hc : ∀ k : ℤ, pentagonal k < n → k.natAbs < l) :
    enc x n E ≡ ∑ i ∈ range l, (-1:ℤ)^i *
      (x^(lowerDeg i)+(if i=0 then 0 else x^(upperDeg i))) [ZMOD x^n] := by
  have eq : enc x n E =
      ∑ j ∈ range n, (∑ i ∈ range l, (-1:ℤ)^i * twins i j) * x^j := by
    rw [enc_eq]
    apply sum_congr rfl
    intro j hj
    have h := e_sum j 0 l (by
      intro k hk
      have := hc k (hk.symm ▸ mem_range.mp hj)
      omega)
    simp only [zero_add] at h
    rw [← h]
    rfl
  rw [eq]
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  apply congr_sum
  intro i _
  rw [← mul_sum]
  exact (both_terms _ _ _).mul_left _

def signedX (w : ℕ) (a : Bool) : ℤ := if a then -(2^w:ℤ) else 2^w

theorem sg_eq (w : ℕ) (a : Bool) (h d : ℕ) :
    sg a d h * ((2:ℤ)^w)^d = (-1:ℤ)^h * (signedX w a)^d := by
  cases a
  · simp [sg,signedX]
  · rw [sg,signedX,if_pos rfl,if_pos rfl,neg_pow ((2:ℤ)^w),mul_assoc]

theorem encode_e (w : ℕ) (a : Bool) (n l : ℕ) (hl : 0 < l) (hu : l ≤ 8192)
    (hc : ∀ k : ℤ, pentagonal k < n → k.natAbs < l) :
    enc (signedX w a) n E ≡ bot w a l + top w a l [ZMOD (signedX w a)^n] := by
  have h := e_power (signedX w a) n l hc
  rw [bot,top,encode_val _ _ _ lower_mono hl hu, encode_val _ _ _ upper_mono hl hu,
    ← sum_add_distrib]
  apply h.trans
  apply congr_sum
  intro i _
  rw [mul_add,sg_eq]
  split <;> simp only [mul_zero,zero_mul,sg_eq,Int.ModEq]

theorem sparse_range (f : ℕ → ℕ) (l : ℕ) :
    sparse ((List.range l).map f) = ∑ i ∈ range l, (X:ℤ⟦X⟧)^(f i) := by
  rw [sparse,List.map_map,← List.sum_toFinset _ (List.nodup_range),List.toFinset_range]
  rfl

theorem enc_squares (x : ℤ) (n l : ℕ) (f : ℕ → ℕ) :
    enc x n (sparse ((List.range l).map f)) ≡
      ∑ i ∈ range l, x^(f i) [ZMOD x^n] := by
  rw [sparse_range]
  induction l with
  | zero => rw [range_zero,sum_empty,sum_empty,enc_zero]
  | succ l ih =>
    rw [sum_range_succ,sum_range_succ,enc_add]
    exact ih.add (enc_xpow _ _ _)

theorem enc_t (w n : ℕ) :
    enc (2^w) n T ≡ 1+(plusSq w+plusSq w)-(minusSq w+minusSq w)
      [ZMOD ((2:ℤ)^w)^n] := by
  have he : Monotone evenDeg := by
    intro i j h
    unfold evenDeg
    exact Nat.pow_le_pow_left (by omega) _
  have ho : Monotone oddDeg := by
    intro i j h
    unfold oddDeg
    exact Nat.pow_le_pow_left (by omega) _
  have hp : enc (2^w) n (sparse evSq) ≡ plusSq w [ZMOD ((2:ℤ)^w)^n] := by
    rw [plusSq,encode_val w evenDeg _ he (by decide) (by decide)]
    simp only [one_mul]
    exact enc_squares _ _ 974 evenDeg
  have hm : enc (2^w) n (sparse odSq) ≡ minusSq w [ZMOD ((2:ℤ)^w)^n] := by
    rw [minusSq,encode_val w oddDeg _ ho (by decide) (by decide)]
    simp only [one_mul]
    exact enc_squares _ _ 975 oddDeg
  rw [T_squares,enc_sub,enc_add,enc_add,enc_add]
  exact ((enc_one _ _).add (hp.add hp)).sub (hm.add hm)
end SunCheck

-- Bounds for sparse convolutions and identities for evaluating even coefficients.
namespace SunCheck
open PowerSeries Finset Sun15595

theorem enc_const_mul (b : ℤ) (n : ℕ) (a : ℤ) (f : ℤ⟦X⟧) :
    enc b n (C a * f) = a * enc b n f := by
  simp only [enc_eq,coeff_C_mul,mul_sum,mul_assoc]

noncomputable def wordSeries (b x : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk (fun i => (digit b i x : ℤ))

theorem wordCoeff (b x i : ℕ) :
    coeff i (wordSeries b x) = (digit b i x : ℤ) := by rw [wordSeries,coeff_mk]

theorem enc_word (b x n : ℕ) (hb : 0 < b) :
    enc (b : ℤ) n (wordSeries b x) ≡ (x:ℤ) [ZMOD (b:ℤ)^n] := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (digit_sum b x n hb)
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] at h
  rw [Int.modEq_iff_dvd,enc_eq]
  simp only [wordCoeff]
  refine ⟨↑(x / b^n), ?_⟩
  rw [mul_comm]
  exact sub_eq_iff_eq_add'.mpr h.symm

theorem sparse_action {D : ℤ} {f : ℤ⟦X⟧} {i : ℕ}
    (hD : 0 ≤ D) (hf : ∀ j ≤ i, |coeff j f| ≤ D) (ds : List ℕ) :
    |coeff i (sparse ds * f)| ≤ (ds.length : ℤ) * D := by
  induction ds with
  | nil => simp [sparse_nil]
  | cons d ds ih =>
    rw [sparse_cons,add_mul,map_add,coeff_X_pow_mul',List.length_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm _ D]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ ih
    split
    · exact hf _ (Nat.sub_le _ _)
    · rwa [abs_zero]

theorem square_bound {D : ℤ} {f : ℤ⟦X⟧} {i : ℕ}
    (hD : 0 ≤ D) (hf : ∀ j ≤ i, |coeff j f| ≤ D) :
    |coeff i (T * f)| ≤ 3899 * D := by
  have e := sparse_action hD hf evSq
  have o := sparse_action hD hf odSq
  rw [len_ev] at e
  rw [len_od] at o
  have s := hf i le_rfl
  rw [T,sub_mul,add_mul,add_mul,add_mul,one_mul,map_sub,map_add,map_add,map_add]
  rw [abs_le] at e o s ⊢
  norm_num only [Nat.cast_ofNat] at e o
  omega

theorem pair_even (x : ℤ) (n : ℕ) (p : ℤ⟦X⟧) :
    enc x (2*n) p + enc (-x) (2*n) p = 2 * enc (x^2) n (evenPart p) := by
  rw [enc_eq,enc_eq,enc_eq,block_sums,block_sums,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_range_succ,sum_range_one,sum_range_succ,sum_range_one]
  simp only [evenPart,coeff_mk,Nat.add_zero,pow_succ,pow_mul]
  ring

theorem pair_congr (x : ℤ) (n : ℕ) (p : ℤ⟦X⟧) (y : ℤ)
    (hp : enc x (2*(n+1)) p + enc (-x) (2*(n+1)) p ≡ 2*y [ZMOD 2*(x^2)^n]) :
    enc (x^2) n (evenPart p) ≡ y [ZMOD (x^2)^n] := by
  rw [pair_even] at hp
  exact (enc_mono _ (Nat.le_succ n) _).trans (Int.ModEq.mul_left_cancel' (by decide) hp)

theorem word_mask_bound (w b x y i n : ℕ)
    (hb : b < 2^w) (hw : 1 < (2:ℕ)^w)
    (hy : y = stripe (2^w) b n) (h : x &&& y = x) (hi : i < n) :
    digit (2^w) i x ≤ b := by
  have e := congrArg (digit (2^w) i) h
  rw [digit_and,hy,digit_stripe _ _ hw hb n i hi] at e
  exact le_trans (le_of_eq e.symm) Nat.and_le_right

theorem scaled_remainder (v y off size : ℕ) (hv : v >>> off <<< off = v) :
    ((v >>> off) * (y &&& ((1:ℕ) <<< (size-off) - 1))) <<< off ≡
      v*y [MOD (1:ℕ) <<< size] := by
  have a : 2^size ∣ 2^(size-off) * (2:ℕ)^off := by
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  simp only [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.ModEq.of_dvd a
  have hh := ((Nat.mod_modEq y (2^(size-off))).mul_left (v >>> off)).mul_right' (2^off)
  rw [mul_right_comm (v >>> off) y,← Nat.shiftLeft_eq (v >>> off) off, hv] at hh
  exact hh

end SunCheck

-- Numerical evaluations at the two opposite arguments and their square.
namespace SunCheck
def nEP0 : ℤ := eval% bot 64 false 2252
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cEP0 : PLift (bot 64 false 2252 = nEP0) := ⟨by decide +kernel⟩

def nEP1 : ℤ := eval% top 64 false 2252
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cEP1 : PLift (top 64 false 2252 = nEP1) := ⟨by decide +kernel⟩

def nEM0 : ℤ := eval% bot 64 true 2252
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cEM0 : PLift (bot 64 true 2252 = nEM0) := ⟨by decide +kernel⟩

def nEM1 : ℤ := eval% top 64 true 2252
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cEM1 : PLift (top 64 true 2252 = nEM1) := ⟨by decide +kernel⟩

def nES0 : ℤ := eval% bot 128 false 1592
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cES0 : PLift (bot 128 false 1592 = nES0) := ⟨by decide +kernel⟩

def nES1 : ℤ := eval% top 128 false 1592
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cES1 : PLift (top 128 false 1592 = nES1) := ⟨by decide +kernel⟩

def nTP : ℤ := eval% plusSq 128
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cTP : PLift (plusSq 128 = nTP) := ⟨by decide +kernel⟩

def nTM : ℤ := eval% minusSq 128
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cTM : PLift (minusSq 128 = nTM) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
def numcheck : PLift (
    (nEP0+nEP1)*(nEM0+nEM1) ≡
    (nES0+nES1)*(1+(nTP+nTP)-(nTM+nTM))
      [ZMOD (↑((1:ℕ) <<< (64*(2*(3798720)))):ℤ)]) := ⟨by decide +kernel⟩

theorem small_power (w n : ℕ) :
    ((↑((1:ℕ) <<< (w*n))) : ℤ) = ((2:ℤ)^w)^n := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

theorem finite_identity :
    (bot 64 false 2252 + top 64 false 2252)*(bot 64 true 2252 + top 64 true 2252) ≡
    (bot 128 false 1592 + top 128 false 1592)*
      (1+(plusSq 128+plusSq 128)-(minusSq 128+minusSq 128))
      [ZMOD ((2:ℤ)^64)^(2*(3798720))] := by
  rw [cEP0.down,cEP1.down,cEM0.down,cEM1.down,cES0.down,cES1.down,cTP.down,cTM.down]
  rw [← small_power]
  exact numcheck.down
end SunCheck

-- The square series identity up to the required degree.
namespace SunCheck
open PowerSeries Sun15595

def m : ℕ := 3798720
def z : ℤ := 2^64

theorem length_large (k : ℤ) (hk : pentagonal k < 2*m) : k.natAbs < 2252 := by
  have h := (bracket k).1
  change pentagonal k < 7597440 at hk
  by_contra! hn
  have h0 : 2252 ≤ k.natAbs := hn
  nlinarith [Nat.mul_le_mul h0 (le_refl k.natAbs)]

theorem length_half (k : ℤ) (hk : pentagonal k < m) : k.natAbs < 1592 := by
  have h := (bracket k).1
  change pentagonal k < 3798720 at hk
  by_contra! hn
  have h0 : 1592 ≤ k.natAbs := hn
  nlinarith [Nat.mul_le_mul h0 (le_refl k.natAbs)]

theorem checked_theta :
    enc z (2*m) (E*Em) ≡ enc z (2*m) (lift2 (E*T)) [ZMOD z^(2*m)] := by
  have hp : enc z (2*m) E ≡ bot 64 false 2252 + top 64 false 2252 [ZMOD z^(2*m)] :=
    encode_e 64 false (2*m) 2252 (by decide) (by decide) length_large
  have hn : enc (-z) (2*m) E ≡ bot 64 true 2252 + top 64 true 2252 [ZMOD (-z)^(2*m)] :=
    encode_e 64 true (2*m) 2252 (by decide) (by decide) length_large
  rw [pow_mul (-z), neg_sq, ← pow_mul z, ← rescale_enc] at hn
  have hz : z ^ 2 = 2 ^ 128 := by rw [z,← pow_mul]
  have hs : enc (2^128) m E ≡ bot 128 false 1592 + top 128 false 1592 [ZMOD ((2:ℤ)^128)^m] :=
    encode_e 128 false m 1592 (by decide) (by decide) length_half
  have ht := enc_t 128 m
  rw [lift_enc,hz]
  apply (enc_mul z _ E Em).trans
  apply (hp.mul hn).trans
  apply finite_identity.trans
  have hr := (enc_mul (2^128) m E T).trans (hs.mul ht)
  rw [show ((2:ℤ)^64)^(2*(3798720)) = ((2:ℤ)^128)^m by
    change z^(2*m) = _
    rw [pow_mul z,hz]]
  exact hr.symm

theorem theta_identity :
    agree (2*(3798720)) (E*Em) (lift2 (E*T)) := by
  apply decode (by decide : 0 < z) checked_theta
  intro i hi
  have hE (j : ℕ) (_ : j < 2*m) : |coeff j E| ≤ 1 := e_le _
  have hEm (j : ℕ) (_ : j < 2*m) : |coeff j Em| ≤ 1 := by
    rw [Em,coeff_rescale,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact e_le _
  have hET : |coeff i (lift2 (E*T))| ≤ (↑(2*m) : ℤ)*(1*3899) := by
    rw [lift2,coeff_expand]
    split
    · exact coeff_prod_bound hE (fun k _ => T_bound k) (by omega)
    · rw [abs_zero]
      positivity
  have h1 := (abs_sub _ _).trans
    (add_le_add hET (coeff_prod_bound hE hEm hi))
  exact h1.trans_lt (by decide +kernel)


theorem length_extra (k : ℤ) (hk : pentagonal k < 2*(m+1)) : k.natAbs < 2252 := by
  have h := (bracket k).1
  change pentagonal k < 7597442 at hk
  by_contra! hn
  have h0 : 2252 ≤ k.natAbs := hn
  nlinarith [Nat.mul_le_mul h0 (le_refl k.natAbs)]

theorem half_series (y : ℤ)
    (h : nEP0+nEP1+(nEM0+nEM1) ≡ 2*y [ZMOD 2*((2:ℤ)^128)^m]) :
    enc (2^128) m (evenPart E) ≡ y [ZMOD ((2:ℤ)^128)^m] := by
  have hp : enc z (2*(m+1)) E ≡ bot 64 false 2252 + top 64 false 2252 [ZMOD z^(2*(m+1))] :=
    encode_e 64 false (2*(m+1)) 2252 (by decide) (by decide) length_extra
  have hn : enc (-z) (2*(m+1)) E ≡ bot 64 true 2252 + top 64 true 2252 [ZMOD (-z)^(2*(m+1))] :=
    encode_e 64 true (2*(m+1)) 2252 (by decide) (by decide) length_extra
  rw [pow_mul (-z),neg_sq,← pow_mul z] at hn
  have hz : z^2 = 2^128 := by rw [z,← pow_mul]
  rw [cEP0.down,cEP1.down] at hp
  rw [cEM0.down,cEM1.down] at hn
  rw [← hz] at h ⊢
  apply pair_congr z
  refine (Int.ModEq.of_dvd ?_ (hp.add hn)).trans h
  rw [pow_mul,pow_succ' (z^2) m,hz]
  exact mul_dvd_mul (by decide : (2:ℤ) ∣ 2^128) (dvd_refl _)

end SunCheck

-- Digit extraction and carry hints. Arrays are used only to suggest selectors.
namespace Shards

def rows : Nat := 3798720
def wide : Nat := 128
def part : Nat := 104
def size := rows * wide
def many (m n : Nat) := (((1:Nat) <<< (wide * n)) - 1) / ((1 <<< wide) - 1) * m
def high : Nat := eval% many (1 <<< 127) rows
def bias : Nat := eval% many 4096 rows
def mask : Nat := eval% many ((1 <<< part)-1) rows
def bottom : Nat := eval% many 8191 (rows / 8)
def adj : Nat := eval% (bias <<< part) - bias

def pow2 (k : Nat) : Nat := 1 <<< k

def series (f : Nat → Nat) (g : Nat → Int) : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | d+1, i, n =>
    if n ≤ 1 then g i else
      let j := n/2
      let s := series f g d i j
      let t := series f g d (i+j) (n-j)
      let shift := wide * (f (i+j) - f i)
      if 0 ≤ t then s + (t.natAbs <<< shift : Nat) else s - (t.natAbs <<< shift : Nat)
def negT (k : Nat) : Int :=
  series (fun i => i*i) (fun i => if i=0 then -1 else if i%2 = 0 then -2 else 2) 14 0 k

def pent (pos : Bool) (k : Nat) := k * (if pos then 3*k+1 else 3*k-1)
def halfE (pos : Bool) : Int :=
  series (fun i => pent pos i / 4)
    (fun i => if (pos && i == 0) || pent pos i % 4 != 0 then 0 else
      if i%2 == 0 then 1 else -1) 14 0 2251

def theta : Nat := eval% (negT 1950).natAbs
def carry0 : Nat := eval% (Int.ofNat bias + (halfE true + halfE false)).toNat
def inverse : Nat → Nat
  | 0 => 1
  | k+1 =>
    let u := inverse k
    let w := 2^k
    let r := min (w+w) part
    let m := many ((1 <<< r)-1) rows
    let e := ((1 + theta*u + high) &&& m) >>> w
    (u + ((e*u &&& many ((1 <<< (r-w))-1) rows) <<< w)) &&& m
def inv : Nat := eval% inverse 7

def unpackRaw (v : Nat) : Nat :=
  let piece := fun i => (v >>> (16*i)) &&& bottom
  let m := size / 8
  let a := fun i => piece i + (piece (i+1) <<< m)
  let b := fun i => a i + (a (i+2) <<< (2*m))
  b 0 + (b 4 <<< (4*m))

def tiny : Nat := eval% many 8191 rows

def unpack (v : Nat) : Nat := unpackRaw v &&& tiny

def pack (v : Nat) : Nat :=
  let m := size / 8
  let piece := fun i => ((v >>> (m*i)) &&& bottom) <<< (16*i)
  piece 0 + piece 1 + piece 2 + piece 3 + piece 4 + piece 5 + piece 6 + piece 7

def rawValue (c skip : Nat) : Nat :=
  let a := ((c + pow2 size - bias) >>> (wide*skip))
  let u := inv &&& (pow2 (size - wide*skip) - 1)
  (a*u + (high >>> (wide*skip))) &&& (mask >>> (wide*skip))

def x (c skip : Nat) : Nat := rawValue c skip <<< (wide*skip)

def full (c v skip : Nat) : Nat :=
  let f := theta &&& (pow2 (size - wide*skip) - 1)
  c + adj + (((v >>> (wide*skip)) * f) <<< (wide*skip))

def a0 : Nat := eval% pack carry0



def spreadMarks (xs : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d+1, i, n =>
    if n ≤ 1 then pow2 128 - 1
    else
      let j := n/2
      let r := 128 * (xs[i+j]! - xs[i]!)
      spreadMarks xs d i j + (spreadMarks xs d (i+j) (n-j) <<< r)

def markSet (xs : Array Nat) : Nat :=
  spreadMarks xs 16 0 xs.size <<< (128*xs[0]!)

def p1 : Nat := 5857
set_option maxRecDepth 30000 in
set_option maxHeartbeats 24000000 in
def mark1 : Nat := eval% markSet #[1948, 2598, 3888, 4152, 5760, 5844, 6480, 6552, 9720, 10320, 10368, 11340, 11685, 14872, 15360, 15564, 17280, 18600, 18624, 18750, 19440, 23328, 23337, 26640, 28080, 29440, 30576, 31680, 34155, 34965, 36246, 37152, 37248, 37960, 38790, 39468, 39852, 41472, 44352, 46530, 47736, 49440, 50310, 51660, 51700, 51840, 52353, 53280, 55440, 56260, 56448, 57024, 57120, 58185, 58320, 58968, 59409, 61440, 61760, 61968, 62104, 64860, 65790, 67896, 67900, 68544, 69498, 70895, 73920, 73968, 76950, 77190, 77280, 79344, 80000, 81000, 81060, 81144, 84000, 85272, 88849, 89088, 89100, 89856, 94016, 94500, 95040, 95940, 98820, 102520, 103488, 103977, 104004, 109512, 109560, 112320, 115200, 115560, 117216, 119880, 120960, 122160, 123120, 123354, 123728, 125580, 126918, 127545, 128232, 129024, 131220, 134064, 134136, 134400, 134575, 135432, 135786, 137592, 138240, 138348, 138708, 138978, 141120, 142857, 144900, 145152, 145440, 145920, 147420, 150500, 152000, 153300, 153360, 153480, 154440, 157920, 161280, 165120, 165600, 166320, 168960, 169344, 172080, 172260, 172800, 173604, 176088, 176400, 176418, 176640, 177408, 178245, 181632, 182736, 182880, 183384, 183552, 184464, 186840, 188601, 189864, 190080, 191100, 194700, 198288, 198588, 199680, 199966, 203200, 204000, 205056, 205800, 206640, 207060, 207360, 207576, 209664, 213528, 216000, 216720, 216999, 217728, 218500, 219168, 220320, 220980, 221616, 221760, 222691, 223104, 223146, 225882, 226548, 226800, 227610, 230400, 233280, 234432, 235008, 238896, 239112, 239400, 239760, 239840, 241920, 242046, 242976, 243984, 246240, 247020, 247296, 247842, 249000, 249480, 250668, 250848, 251328, 252720, 253000, 254976, 258060, 259776, 261360, 261648, 262500, 268320, 270864, 272484, 274176, 274400, 274560, 275100, 275940, 276480, 277200, 277704, 277992, 279000, 283500, 284544, 285120, 286848, 287280, 288260, 289170, 289920, 294000, 294840, 296050, 297440, 298890, 299761, 300240, 300640, 300960, 301701, 302400, 304128, 304920, 305370, 307188, 307350, 308224, 312984, 313159, 316296, 319248, 322272, 322920, 326400, 327600, 328320, 328941, 329560, 330000, 331200, 332800, 333216, 334656, 334972, 334996, 335520, 336600, 337120, 338490, 338976, 341088, 341640, 342720, 343440, 345276, 345600, 348000, 349140, 350560, 350700, 350784, 351360, 353700, 355680, 357984, 358128, 359040, 359568, 362880, 364800, 367416, 368970, 369600, 370440, 371000, 371151, 373248, 374922, 381920, 382536, 383040, 385560, 386100, 387072, 387324, 387816, 388800, 392490, 393120, 394800, 395604, 396576, 396900, 397440, 398736, 399360, 399492, 400896, 401520, 403056, 403200, 403542, 405240, 405504, 405720, 407008, 407550, 407700, 408870, 409860, 410400, 413760, 414720, 417888, 419640, 419760, 420357, 421264, 423360, 423640, 424320, 426384, 427584, 428220, 428652, 428800, 429559, 430560, 431376, 432000, 436800, 438606, 441720, 442800, 443520, 443880, 445440, 445500, 446040, 449280, 449856, 450432, 452400, 452628, 453108, 453180, 456960, 458880, 461376, 462240, 462672, 463428, 463500, 464112, 464640, 464940, 465696, 468288, 468480, 471240, 471600, 471744, 472320, 472896, 473616, 473760, 474432, 475200, 476064, 478800, 479232, 480480, 482400, 482624, 482724, 483840, 484352, 484848, 484968, 486180, 487296, 488268, 489840, 492800, 493000, 494856, 495264, 497664, 497760, 498240, 498960, 504000, 504252, 506016, 507600, 509220, 510408, 510544, 512000, 512820, 514080, 515200, 518400, 518976, 519090, 520416, 521520, 521824, 521856, 522000, 522720, 523460, 524880, 526032, 527040, 527610, 529380, 529540, 529920, 530400, 534528, 534600, 537600, 539784, 541440, 542568, 542880, 543780, 544320, 546300, 546480, 546624, 547992, 552552, 552960, 554688, 557760, 558900, 559104, 560000, 563200, 567216, 568075, 569088, 570240, 572832, 576000, 576240, 577530, 577920, 580140, 580320, 580608, 581400, 582400, 583752, 585630, 586440, 586960, 588000, 590976, 591360, 591786, 591840, 595600, 597408, 597780, 598080, 599616, 601920, 603360, 604032, 605568, 608580, 609840, 611100, 612864, 613914, 614400, 616896, 618240, 619344, 620160, 620844, 620928, 621600, 625347, 625392, 625908, 626688, 626850, 629028, 629400, 630000, 631224, 632100, 632736, 632896, 633600, 635904, 637440, 638976, 641520, 643104, 643200, 645300, 645660, 646464, 647520, 647680, 647976, 648000, 649152, 651510, 651600, 651728, 654264, 654432, 655776, 659568, 660000, 660096, 660480, 660744, 660960, 662400, 663300, 665574, 666468, 669312, 669760, 671328, 671616, 672000, 675840, 678240, 679338, 679620, 681408, 683046, 684000, 684112, 686280, 687744, 688608, 689000, 689040, 689472, 690048, 690240, 692280, 692928, 693000, 693760, 694980, 700326, 702000, 702108, 704425, 704520, 705024, 705504, 706860, 710400, 710424, 710820, 711360, 712000, 712206, 712800, 716800, 717552, 718080, 719400, 720720, 721224, 724032, 725472, 725760, 728640, 731082, 733824, 734400, 739640, 741520, 742560, 745056, 746232, 746592, 747360, 748800, 752220, 752400, 753024, 753760, 756000, 760284, 760725, 761688, 762496, 763200, 763680, 766792, 767040, 767664, 768000, 768625, 771120, 771228, 771456, 771552, 772480, 773388, 773448, 773568, 774480, 774900, 775170, 775656, 777216, 777400, 777810, 778554, 779100, 779130, 780192, 781200, 781488, 781920, 782208, 782691, 783090, 788480, 789210, 789264, 789360, 789480, 790272, 790986, 792000, 793152, 793260, 794880, 794988, 795600, 796068, 798336, 798624, 800550, 801000, 803850, 803880, 804384, 804430, 805701, 806400, 807300, 808032, 808400, 809600, 811440, 812160, 813792, 814234, 814752, 817920, 818064, 819600, 820281, 822360, 823368, 823680, 824880, 825435, 825600, 825792, 826800, 828360, 829062, 831060, 831600, 832680, 834560, 834925, 835920, 838980, 839160, 840600, 840960, 841320, 841806, 841995, 843696, 843939, 844704, 844800, 845821, 845824, 846720, 849024, 849750, 850512, 851652, 851760, 854340, 854904, 855228, 855360, 857304, 858600, 859248, 859880, 861120, 864000, 864612, 865590, 865800, 866760, 867456, 867840, 867888, 870961, 872640, 873828, 874224, 874368, 879984, 880740, 883764, 883872, 885120, 889200, 890000, 890784, 891000, 891100, 892800, 893376, 893520, 893568, 894240, 894400, 896480, 897480, 898560, 899184, 899232, 899640, 900864, 901460, 902070, 902160, 902590, 903528, 903960, 905580, 905760, 905784, 907200, 911875, 912000, 914940, 915066, 916608, 917184, 918528, 922960, 925120, 925616, 926640, 927360, 929600, 933120, 933336, 934500, 935064, 935424, 936768, 936880, 937728, 939600, 940512, 940608, 940800, 942480, 942570, 944298, 944784, 948192, 948480, 949257, 950400, 950976, 951180, 951316, 952224, 952614, 953250, 955200, 956160, 956340, 958986, 959040, 959238, 959616, 960960, 961308, 967680, 968760, 969408, 971520, 973728, 974400, 975744, 976080, 978048, 978432, 979488, 980400, 983200, 983808, 984480, 984960, 985600, 986700, 987984, 988320, 988380, 988992, 989280, 990576, 992800, 994560, 997632, 997861, 997920, 998400, 999600, 999936, 1002240, 1003200, 1003980, 1005696, 1006848, 1008000, 1009152, 1009260, 1010400, 1010880, 1012608, 1013194, 1013760, 1014120, 1015740, 1015770, 1015920, 1016064, 1017600, 1020600, 1020800, 1021644, 1021680, 1024650, 1026432, 1027584, 1028280, 1031472, 1032192, 1038240, 1041012, 1043280, 1043712, 1044225, 1044288, 1045440, 1048320, 1049400, 1050624, 1052352, 1052480, 1052800, 1052806, 1053000, 1053360, 1054272, 1056000, 1056080, 1056132, 1056888, 1057056, 1058400, 1058832, 1059312, 1061106, 1062000, 1062720, 1064016, 1064064, 1064448, 1064826, 1067400, 1068480, 1068960, 1069140, 1069380, 1069848, 1070080, 1074528, 1075680, 1077120, 1077300, 1077624, 1078110, 1079406, 1080000, 1080192, 1081440, 1081668, 1081920, 1082016, 1082628, 1084800, 1086606, 1086750, 1091376, 1092240, 1093680, 1094940, 1095120, 1096536, 1097356, 1097712, 1098570, 1099008, 1099152, 1101600, 1102464, 1103520, 1104000, 1105164, 1105650, 1106820, 1109224, 1110876, 1111968, 1113750, 1116360, 1117800, 1118070, 1118124, 1118240, 1119168, 1119744, 1123200, 1124352, 1125600, 1127808, 1128468, 1128600, 1129842, 1131754, 1132200, 1133440, 1133640, 1135872, 1136476, 1136640, 1137600, 1138752, 1141536, 1141701, 1142400, 1142640, 1145664, 1146108, 1146750, 1147776, 1148160, 1149120, 1149200, 1150464, 1151280, 1152000, 1153152, 1153956, 1154340, 1154736, 1155072, 1155840, 1156320, 1156480, 1158144, 1158624, 1159200, 1161216, 1161450, 1162720, 1164240, 1165056, 1165248, 1165824, 1166400, 1169280, 1169520, 1170084, 1170720, 1174500, 1175040, 1175580, 1176000, 1176120, 1177428, 1177632, 1179360, 1179648, 1179720, 1180179, 1180200, 1181952, 1182720, 1182960, 1185840, 1185888, 1187424, 1188000, 1188432, 1189080, 1189728, 1191240, 1192320, 1193280, 1193600, 1194480, 1195488, 1197228, 1197600, 1199520, 1199904, 1199952, 1200960, 1201200, 1202040, 1202256, 1202880, 1203552, 1204200, 1205568, 1206720, 1208520, 1210560, 1212640, 1214032, 1214720, 1215360, 1216512, 1219200, 1221120, 1221600, 1222092, 1222848, 1223136, 1227096, 1227510, 1227800, 1228800, 1228819, 1229281, 1229580, 1229856, 1232091, 1233792, 1233936, 1235200, 1235520, 1236480, 1237248, 1238400, 1238976, 1240704, 1240800, 1241856, 1242000, 1242360, 1242864, 1243200, 1244160, 1244880, 1247220, 1247400, 1248000, 1249024, 1249500, 1251936, 1252800, 1252960, 1253070, 1254000, 1254144, 1254576, 1255338, 1255520, 1256640, 1256940, 1257120, 1257408, 1257984, 1258560, 1259520, 1259712, 1259874, 1259904, 1260000, 1260720, 1261440, 1262016, 1262028, 1263600, 1264032, 1264770, 1266444, 1266840, 1268190, 1268960, 1269504, 1269760, 1270080, 1270656, 1271911, 1272240, 1272320, 1274640, 1275120, 1276704, 1277100, 1277440, 1279260, 1279872, 1280748, 1281280, 1282176, 1284228, 1284591, 1285020, 1285200, 1286400, 1287000, 1287264, 1287632, 1287936, 1288800, 1288960, 1289400, 1290240, 1290960, 1291224, 1291392, 1292544, 1292976, 1294272, 1294560, 1294800, 1296000, 1297440, 1297800, 1298304, 1299200, 1299258, 1299456, 1301832, 1302480, 1302912, 1304160, 1305600, 1305920, 1307718, 1307988, 1308000, 1308528, 1308744, 1309440, 1309909, 1311552, 1313280, 1313352, 1313400, 1314144, 1314560, 1315200, 1315440, 1316920, 1317000, 1317120, 1318240, 1318800, 1319680, 1320000, 1320704, 1320960, 1321920, 1322496, 1322880, 1324032, 1324260, 1324350, 1324800, 1326240, 1326528, 1326780, 1328352, 1328400, 1328880, 1329048, 1330560, 1330758, 1330992, 1331200, 1331712, 1332450, 1333080, 1334880, 1335600, 1336257, 1336392, 1337280, 1337472, 1338624, 1340352, 1340640, 1342440, 1343680, 1344060, 1346100, 1347192, 1347840, 1347984, 1348491, 1348800, 1349376, 1350720, 1351680, 1351740, 1353240, 1353312, 1353730, 1354080, 1354752, 1354880, 1355850, 1356000, 1356810, 1357860, 1358208, 1359360, 1360320, 1360800, 1362240, 1363230, 1363590, 1365000, 1365120, 1365984, 1366200, 1366632, 1368000, 1369872, 1369984, 1370502, 1370880, 1371510, 1372140, 1372320, 1372800, 1373184, 1373760, 1374480, 1376352, 1376844, 1377792, 1378080, 1379268, 1380000, 1380480, 1380960, 1382400, 1383360, 1384416, 1384448, 1386000, 1387584, 1387908, 1389960, 1390608, 1391040, 1392000, 1392160, 1392498, 1393920, 1394160, 1394820, 1395072, 1395936, 1397088, 1397250, 1398360, 1399200, 1400328, 1401624, 1401792, 1401840, 1402782, 1403424, 1404000, 1404216, 1404480, 1408000, 1409580, 1410336, 1410864, 1411680, 1411776, 1412514, 1413360, 1413504, 1414800, 1415232, 1417248, 1419264, 1421280, 1422720, 1423620, 1424160, 1424640, 1424712, 1425600, 1426320, 1426572, 1426950, 1428000, 1430208, 1430520, 1430784, 1430880, 1431040, 1431120, 1431360, 1432080, 1432640, 1433520, 1433790, 1435200, 1436160, 1436292, 1436400, 1437552, 1437696, 1438200, 1438560, 1439064, 1439100, 1439688, 1439802, 1440720, 1442772, 1443260, 1444608, 1444800, 1445004, 1445472, 1446984, 1447200, 1447680, 1449360, 1450800, 1451520, 1452000, 1452480, 1453632, 1454520, 1454600, 1456000, 1456560, 1457280, 1458000, 1458600, 1459887, 1460160, 1460256, 1460376, 1460480, 1460640, 1461240, 1461600, 1462560, 1462986, 1463040, 1465128, 1465344, 1465560, 1467360, 1468726, 1470000, 1470528, 1470744, 1470924, 1472000, 1472094, 1472976, 1473024, 1473528, 1474080, 1474200, 1475220, 1475712, 1476864, 1477000, 1477044, 1477440, 1478400, 1478412, 1479360, 1480500, 1480752, 1482192, 1482624, 1483680, 1483776, 1483920, 1484032, 1484568, 1485120, 1487640, 1491840, 1492608, 1492650, 1494000, 1494720, 1495584, 1495680, 1496835, 1496880, 1497096, 1497600, 1498816, 1500240, 1501440, 1502820, 1503360, 1503960, 1504440, 1504800, 1505208, 1505280, 1505592, 1505952, 1506960, 1507880, 1507968, 1508352, 1508544, 1509750, 1510400, 1510488, 1511136, 1511424, 1512000, 1512576, 1513512, 1514304, 1514952, 1515480, 1515888, 1516224, 1516800, 1517040, 1517920, 1518048, 1518480, 1518636, 1518720, 1520040, 1520640, 1521664, 1521696, 1522080, 1523520, 1523781, 1523808, 1524096, 1524240, 1524537, 1524800, 1525056, 1527120, 1529600, 1530360, 1530414, 1532500, 1533168, 1533375, 1534680, 1534764, 1535040, 1535872, 1536768, 1537024, 1537200, 1539648, 1540264, 1542240, 1542840, 1543392, 1544032, 1544400, 1545264, 1545376, 1545600, 1546336, 1547676, 1548000, 1548360, 1548720, 1549296, 1551840, 1554480, 1555200, 1555848, 1556280, 1556640, 1557144, 1557248, 1557360, 1558410, 1558656, 1559610, 1560000, 1560384, 1560573, 1560585, 1561560, 1561725, 1561824, 1562400, 1562652, 1562880, 1563840, 1564416, 1564920, 1565304, 1565760, 1566000, 1566576, 1566720, 1567206, 1568484, 1568700, 1568868, 1569360, 1569780, 1569960, 1571130, 1571360, 1571400, 1571700, 1573040, 1573500, 1573520, 1573632, 1574304, 1576344, 1576960, 1577088, 1577600, 1577880, 1578240, 1578288, 1578501, 1578528, 1580544, 1581250, 1582560, 1583820, 1584000, 1584792, 1586304, 1586520, 1586880, 1587024, 1587456, 1587600, 1589280, 1589760, 1592580, 1593504, 1593600, 1593720, 1594368, 1594560, 1595232, 1595790, 1596672, 1598400, 1598520, 1599360, 1600800, 1601280, 1602720, 1603008, 1603800, 1603840, 1603899, 1604526, 1604736, 1605120, 1607200, 1607232, 1608768, 1609152, 1609344, 1610760, 1610928, 1611360, 1611474, 1611792, 1612000, 1612416, 1612800, 1613520, 1614080, 1614600, 1614816, 1615680, 1616384, 1617204, 1617840, 1618848, 1619244, 1619541, 1620000, 1621296, 1622016, 1622160, 1622700, 1623024, 1625400, 1625508, 1626224, 1626240, 1626480, 1627020, 1627500, 1630720, 1632750, 1632960, 1633104, 1633896, 1634521, 1634688, 1634760, 1637370, 1639440, 1639872, 1640394, 1640520, 1641600, 1642680, 1643400, 1644300, 1645056, 1645920, 1646040, 1646631, 1648512, 1648640, 1649340, 1650240, 1650912, 1651104, 1653760, 1654344, 1655964, 1656480, 1656589, 1656600, 1657848, 1658688, 1658880, 1660500, 1660800, 1661157, 1661400, 1662976, 1663200, 1664922, 1664960, 1666080, 1666170, 1667270, 1669248, 1670400, 1671516, 1672560, 1672704, 1673280, 1675080, 1675440, 1675872, 1676080, 1676160, 1676664, 1676700, 1677312, 1678320, 1678890, 1679904, 1680000, 1680180, 1680588, 1680840, 1682856, 1683456, 1683990, 1684800, 1685376, 1686060, 1687200, 1687392, 1687560, 1687770, 1687950, 1688960, 1689120, 1689192, 1689600, 1690752, 1691280, 1691640, 1692121, 1692672, 1693440, 1694088, 1694880, 1696032, 1696500, 1697760, 1698120, 1698564, 1699200, 1699698, 1700352, 1701000, 1701678, 1702080, 1702368, 1702800, 1703028, 1703592, 1704420, 1704960, 1706880, 1707200, 1707300, 1707480, 1709568, 1710240, 1710576, 1712160, 1713600, 1714416, 1716768, 1717200, 1717848, 1719296, 1719540, 1719744, 1720800, 1721376, 1721412, 1723464, 1723680, 1724688, 1725948, 1726186, 1726200, 1726272, 1726992, 1731600, 1731840, 1732104, 1734264, 1734480, 1734912, 1735344, 1735360, 1735488, 1738308, 1739052, 1739178, 1739628, 1739880, 1740375, 1740640, 1740960, 1741344, 1741500, 1741950, 1742244, 1742400, 1744470, 1744848, 1745226, 1746360, 1746576, 1747872, 1747977, 1748736, 1750320, 1750896, 1751040, 1751220, 1752030, 1752768, 1753920, 1754300, 1754500, 1754740, 1754910, 1755264, 1755280, 1755600, 1756800, 1756890, 1757376, 1757700, 1758106, 1759386, 1760616, 1760640, 1762332, 1763190, 1764000, 1766400, 1768548, 1769040, 1769472, 1771056, 1771200, 1771840, 1772496, 1772820, 1773000, 1773576, 1774344, 1775400, 1777248, 1777675, 1778112, 1778760, 1779520, 1780128, 1780704, 1780920, 1781328, 1781640, 1781760, 1782000, 1783848, 1784320, 1785168, 1785240, 1785420, 1785600, 1787364, 1787877, 1788480, 1788679, 1789452, 1789568, 1789644, 1789920, 1790100, 1790400, 1791864, 1792000, 1793880, 1795680, 1796256, 1797120, 1797600, 1798524, 1799550, 1800000, 1800288, 1800960, 1801296, 1803984, 1805760, 1805960, 1806000, 1806564, 1806624, 1806816, 1807740, 1810368, 1810512, 1811250, 1811520, 1812096, 1814256, 1814272, 1814400, 1814700, 1814904, 1816560, 1817088, 1818558, 1818774, 1820160, 1820940, 1821600, 1822080, 1822500, 1823148, 1824768, 1824840, 1825200, 1825880, 1825956, 1826496, 1827360, 1828332, 1830240, 1830309, 1834020, 1835136, 1836000, 1836960, 1836964, 1837080, 1838592, 1838610, 1839264, 1839600, 1839816, 1840320, 1841616, 1842588, 1842885, 1842912, 1843452, 1843776, 1845360, 1845504, 1846728, 1846800, 1847040, 1847664, 1848000, 1848132, 1850240, 1850310, 1850674, 1850688, 1851012, 1851300, 1851984, 1853280, 1853340, 1854000, 1855872, 1855944, 1856448, 1857600, 1857874, 1858560, 1859130, 1859676, 1859760, 1860408, 1861056, 1861344, 1861800, 1862784, 1863108, 1863540, 1864080, 1864296, 1864512, 1864800, 1865472, 1865600, 1865760, 1866150, 1866501, 1867320, 1868400, 1869120, 1869828, 1870128, 1871424, 1871760, 1871848, 1872000, 1872804, 1872936, 1873536, 1873680, 1873872, 1875720, 1876392, 1877040, 1877580, 1877904, 1878021, 1878228, 1878360, 1878912, 1879416, 1879680, 1880064, 1881216, 1881600, 1882440, 1884960, 1885440, 1885520, 1885632, 1886598, 1886976, 1887150, 1888110, 1889568, 1889850, 1891512, 1892400, 1892436, 1893120, 1893204, 1893888, 1894590, 1895040, 1895328, 1895400, 1897200, 1897560, 1898064, 1898316, 1900800, 1901580, 1901988, 1902096, 1902528, 1902600, 1903176, 1903188, 1903572, 1905552, 1908360, 1908720, 1909152, 1909180, 1909332, 1909980, 1911168, 1911870, 1912608, 1912680, 1912896, 1913184, 1913600, 1913715, 1914624, 1914880, 1915650, 1916460, 1916640, 1917000, 1918080, 1918620, 1918728, 1918752, 1919520, 1919700, 1920000, 1921752, 1922112, 1923900, 1924608, 1924689, 1926288, 1928025, 1928136, 1928500, 1929312, 1930400, 1931040, 1931904, 1932000, 1932480, 1932931, 1935252, 1935360, 1935630, 1935864, 1936368, 1936500, 1937210, 1937250, 1937628, 1939200, 1940400, 1941408, 1942200, 1942488, 1943040, 1943109, 1943136, 1944810, 1946160, 1947078, 1947456, 1947999, 1948100, 1949346, 1949970, 1951200, 1952000, 1952424, 1952604, 1952640, 1953000, 1953072, 1953120, 1953504, 1953600, 1954180, 1954368, 1955680, 1956495, 1956864, 1957040, 1957140, 1957176, 1957632, 1958000, 1958320, 1958844, 1959552, 1960068, 1961856, 1961984, 1962240, 1962792, 1963764, 1963800, 1965120, 1965600, 1966560, 1967328, 1967616, 1967832, 1968384, 1969920, 1971270, 1972080, 1972800, 1973268, 1973400, 1973530, 1973790, 1974024, 1974176, 1974336, 1975590, 1975840, 1976832, 1977151, 1977360, 1977576, 1978428, 1979208, 1979640, 1980000, 1980072, 1980160, 1980576, 1981440, 1981584, 1982760, 1984320, 1984400, 1984500, 1985280, 1985310, 1986600, 1987062, 1987200, 1988712, 1989000, 1989120, 1990008, 1990656, 1991430, 1992060, 1992960, 1994400, 1994496, 1994652, 1994928, 1995840, 1996800, 1998744, 1999200, 1999296, 1999344, 1999404, 1999830, 2000000, 2000856, 2003820, 2003904, 2004480, 2007720, 2008314, 2008800, 2009448, 2009700, 2010528, 2010720, 2011044, 2012040, 2013480, 2014740, 2014800, 2015560, 2016256, 2016364, 2017008, 2017080, 2017800, 2017872, 2018304, 2020194, 2020320, 2021760, 2021976, 2022300, 2022592, 2022720, 2025000, 2025540, 2025702, 2026080, 2026861, 2027040, 2027520, 2028600, 2029104, 2029440, 2029500, 2030400, 2030784, 2031480, 2033640, 2035200, 2037312, 2038400, 2038608, 2038630, 2039088, 2039640, 2040192, 2040480, 2040885, 2041200, 2042040, 2042658, 2042964, 2043792, 2044224, 2044416, 2045736, 2046240, 2046720, 2047680, 2048112, 2048760, 2048868, 2049300, 2049840, 2050272, 2050560, 2050632, 2051280, 2052000, 2052120, 2052864, 2052960, 2053296, 2054052, 2054325, 2055078, 2055372, 2056320, 2056400, 2059020, 2059200, 2060016, 2060352, 2060432, 2060640, 2060800, 2061936, 2063880, 2063970, 2064000, 2064426, 2064960, 2065509, 2065908, 2066400, 2066532, 2066688, 2067120, 2067360, 2067696, 2067948, 2068416, 2068560, 2069064, 2069730, 2069760, 2070549, 2070684, 2071104, 2071680, 2071818, 2072304, 2073600, 2073924, 2074128, 2074248, 2075136, 2075700, 2076360, 2076588, 2076624, 2076840, 2077152, 2077920, 2077992, 2079000, 2079480, 2081592, 2082240, 2082288, 2082501, 2082798, 2082960, 2084130, 2084940, 2085912, 2086560, 2086590, 2086920, 2086986, 2087280, 2087575, 2087680, 2088000, 2088072, 2088450, 2088960, 2089260, 2089440, 2089800, 2090000, 2090088, 2090880, 2091600, 2092230, 2092440, 2093040, 2093280, 2093904, 2094309, 2094444, 2094690, 2094876, 2095200, 2095632, 2095794, 2095914, 2096640, 2097360, 2097600, 2097786, 2098512, 2098980, 2099520, 2100096, 2100469, 2100708, 2102430, 2103552, 2104375, 2104440, 2105280, 2105604, 2107140, 2107560, 2107728, 2109360, 2109582, 2109888, 2110482, 2111520, 2112000, 2113020, 2113440, 2114100, 2115330, 2116044, 2116066, 2116400, 2116608, 2116800, 2117760, 2117808, 2117880, 2118690, 2118744, 2118960, 2120808, 2121012, 2121120, 2121600, 2122848, 2123380, 2123520, 2123754, 2124648, 2124800, 2125060, 2125242, 2126880, 2127060, 2127840, 2128560, 2128896, 2129292, 2129736, 2130030, 2131200, 2131920, 2132460, 2132480, 2133432, 2133824, 2133936, 2134080, 2135200, 2135280, 2135808, 2136000, 2136240, 2136420, 2136960, 2137920, 2138112, 2138400, 2138724, 2139420, 2140776, 2142000, 2142288, 2143002, 2143232, 2144340, 2144805, 2145408, 2146032, 2146050, 2146560, 2146950, 2147040, 2147376, 2147832, 2148300, 2148840, 2150064, 2151576, 2152188, 2152800, 2152920, 2153088, 2153580, 2153619, 2154240, 2154690, 2155608, 2156784, 2156904, 2157120, 2157408, 2157480, 2157840, 2158020, 2158464, 2159520, 2160000, 2160582, 2160900, 2161152, 2161984, 2162160, 2163840, 2164824, 2165040, 2165760, 2165784, 2165910, 2166480, 2166528, 2167200, 2167560, 2167776, 2167794, 2167872, 2168496, 2168901, 2169480, 2169600, 2169720, 2169728, 2170272, 2170425, 2171448, 2171520, 2172105, 2172240, 2172420, 2172672, 2173392, 2173824, 2174040, 2174742, 2174976, 2175048, 2175600, 2176500, 2177496, 2177700, 2178560, 2178720, 2178792, 2179944, 2180250, 2181550, 2182400, 2182752, 2182992, 2184000, 2184060, 2184315, 2184540, 2185080, 2185596, 2188080, 2188800, 2189376, 2189600, 2191310, 2191360, 2191365, 2192400, 2192850, 2194560, 2194720, 2194974, 2195370, 2195424, 2197692, 2197800, 2198700, 2198880, 2199120, 2199456, 2199744, 2200230, 2200576, 2201472, 2203200, 2203740, 2203968, 2204118, 2204136, 2205056, 2205144, 2205784, 2207088, 2207440, 2207520, 2208480, 2209680, 2210976, 2211300, 2213244, 2214000, 2214400, 2216160, 2216214, 2216280, 2216970, 2217096, 2217456, 2217600, 2218104, 2219040, 2220240, 2220700, 2220750, 2221440, 2222352, 2222640, 2223760, 2223936, 2224000, 2225340, 2227540, 2227680, 2228240, 2229120, 2229730, 2229984, 2230272, 2230536, 2231064, 2231388, 2231460, 2232000, 2232384, 2232576, 2233665, 2233812, 2234064, 2234880, 2235024, 2235480, 2236680, 2236728, 2237400, 2238600, 2239002, 2239008, 2239104, 2239272, 2239380, 2239488, 2239920, 2240000, 2240364, 2240568, 2241060, 2241120, 2241792, 2243328, 2243700, 2243808, 2244800, 2245320, 2245536, 2245752, 2245760, 2245968, 2246040, 2246400, 2248050, 2248560, 2248764, 2249280, 2249856, 2249860, 2249868, 2250240, 2252160, 2252250, 2252460, 2253312, 2253600, 2253888, 2254068, 2255040, 2255400, 2255526, 2257128, 2257200, 2257632, 2257680, 2257920, 2260080, 2260320, 2260440, 2260524, 2260640, 2261001, 2261840, 2262232, 2262464, 2262528, 2262708, 2263392, 2263560, 2263680, 2264064, 2264304, 2264320, 2265120, 2266500, 2266992, 2267460, 2268000, 2268864, 2270268, 2270520, 2271060, 2271456, 2271780, 2272050, 2272554, 2272896, 2273680, 2273724, 2274270, 2274480, 2275248, 2275560, 2276010, 2276120, 2276832, 2278080, 2279088, 2279340, 2280000, 2280312, 2280840, 2281338, 2281500, 2282000, 2282880, 2283120, 2284848, 2284860, 2285064, 2285360, 2285550, 2285820, 2285880, 2286144, 2286592, 2286738, 2287129, 2287350, 2287488, 2287656, 2287800, 2288088, 2288664, 2290260, 2291520, 2291640, 2292780, 2293200, 2293920, 2294136, 2294688, 2296320, 2296368, 2296800, 2298240, 2298700, 2298780, 2300256, 2300760, 2301012, 2301696, 2301750, 2302020, 2302080, 2302254, 2302320, 2304225, 2304720, 2305080, 2305920, 2307648, 2309472, 2309580, 2310120, 2310336, 2310606, 2311500, 2311680, 2312400, 2312640, 2313360, 2314080, 2314800, 2315394, 2317128, 2318220, 2318400, 2318760, 2318778, 2319192, 2319240, 2319408, 2319435, 2320000, 2320896, 2321856, 2322124, 2322432, 2322540, 2323680, 2324805, 2325024, 2325570, 2326104, 2326170, 2326380, 2326400, 2326860, 2327094, 2327160, 2327508, 2328192, 2328408, 2328768, 2329600, 2331000, 2331648, 2332044, 2332200, 2332672, 2334528, 2335200, 2335464, 2337018, 2337120, 2337444, 2337531, 2337720, 2337984, 2340800, 2341116, 2342844, 2344320, 2345868, 2346138, 2346204, 2346300, 2346432, 2347104, 2347380, 2348400, 2348640, 2349232, 2349600, 2349648, 2349864, 2350080, 2350400, 2351024, 2351104, 2351232, 2352004, 2352141, 2352375, 2352960, 2353176, 2353376, 2353806, 2354016, 2354176, 2354220, 2354688, 2355040, 2355792, 2356452, 2357082, 2357424, 2358720, 2360484, 2360832, 2362800, 2363010, 2363094, 2363328, 2363526, 2363760, 2365308, 2365632, 2366028, 2366208, 2366496, 2367360, 2367600, 2367792, 2368080, 2368566, 2368740, 2368800, 2369304, 2370384, 2370690, 2370708, 2370960, 2371950, 2372664, 2373000, 2373140, 2373462, 2373600, 2374125, 2375100, 2375568, 2376000, 2376540, 2377188, 2377760, 2377998, 2378640, 2379456, 2380140, 2380224, 2380320, 2380368, 2380480, 2381400, 2384640, 2384880, 2386272, 2386752, 2387088, 2387280, 2387880, 2388204, 2389500, 2389728, 2390607, 2390850, 2391120, 2391144, 2391488, 2391984, 2392632, 2393388, 2393820, 2394630, 2395224, 2396601, 2396800, 2397024, 2397200, 2397840, 2398080, 2399040, 2400000, 2400475, 2400840, 2400944, 2401056, 2402136, 2402490, 2403072, 2403180, 2403918, 2404512, 2405160, 2406118, 2406208, 2407590, 2407870, 2408250, 2408400, 2408640, 2409264, 2410560, 2411920, 2412000, 2412886, 2414340, 2414880, 2415600, 2415744, 2416176, 2416950, 2416960, 2417760, 2417856, 2418624, 2419200, 2420280, 2420992, 2421474, 2422224, 2422332, 2423520, 2423648, 2423920, 2424030, 2424168, 2425068, 2425104, 2425212, 2425500, 2425764, 2425806, 2425808, 2425920, 2426112, 2426160, 2426256, 2427300, 2428920, 2429280, 2429640, 2430481, 2431296, 2431620, 2431776, 2431884, 2432190, 2432250, 2433024, 2433060, 2433216, 2433312, 2433564, 2433600, 2433672, 2434320, 2435088, 2435328, 2435400, 2436480, 2438100, 2438424, 2439360, 2441088, 2441376, 2441880, 2442528, 2443050, 2443308, 2446038, 2446080, 2447200, 2448000, 2449152, 2449440, 2449530, 2450448, 2451060, 2451942, 2452440, 2452720, 2453220, 2453280, 2453661, 2454300, 2455560, 2455659, 2456136, 2456960, 2457540, 2457840, 2459160, 2459520, 2460000, 2461536, 2462400, 2463048, 2464308, 2465190, 2465580, 2467584, 2469123, 2469288, 2469600, 2471040, 2472504, 2472846, 2473800, 2475228, 2475684, 2476380, 2476656, 2477250, 2477520, 2478348, 2478648, 2479500, 2479680, 2480868, 2481960, 2482164, 2482920, 2484000, 2484144, 2484240, 2484630, 2486160, 2487240, 2487576, 2489130, 2489760, 2490112, 2490532, 2490960, 2491489, 2492040, 2493120, 2493180, 2493810, 2495178, 2495430, 2495988, 2496352, 2496690, 2497536, 2497800, 2498688, 2498832, 2499120, 2499420, 2500104, 2500719, 2501856, 2502120, 2502324, 2502468, 2503710, 2504568, 2505750, 2506336, 2506816, 2507688, 2508408, 2508625, 2509152, 2509486, 2509504, 2510388, 2510508, 2510892, 2511324, 2512800, 2513160, 2513280, 2513370, 2513484, 2513688, 2513700, 2514096, 2514120, 2516400, 2516736, 2517930, 2518776, 2518992, 2519712, 2519748, 2519856, 2519910, 2520000, 2520672, 2520768, 2521260, 2522016, 2522304, 2522604, 2522880, 2523049, 2523294, 2524302, 2524368, 2525040, 2525250, 2526030, 2526570, 2526720, 2527200, 2528694, 2528820, 2528838, 2529450, 2529540, 2529760, 2529792, 2530000, 2530308, 2530386, 2530440, 2530560, 2530920, 2531028, 2531100, 2531725, 2534420, 2535684, 2538016, 2538480, 2539680, 2540160, 2541960, 2543184, 2544480, 2548677, 2553600, 2556060, 2556450, 2557296, 2559690, 2559840, 2560866, 2561200, 2562840, 2563861, 2567460, 2567862, 2569200, 2572128, 2572416, 2575440, 2575800, 2580480, 2581920, 2582580, 2584755, 2585088, 2587728, 2588601, 2588625, 2592096, 2593080, 2593460, 2594592, 2597385, 2597400, 2604960, 2607840, 2609280, 2610720, 2610960, 2612484, 2613600, 2613780, 2614896, 2616601, 2617032, 2620296, 2620800, 2621808, 2623545, 2624832, 2626832, 2628360, 2629440, 2630340, 2630400, 2630880, 2632448, 2633904, 2634240, 2634360, 2638251, 2640480, 2641320, 2643300, 2643435, 2643840, 2644800, 2644992, 2645496, 2649024, 2650158, 2655400, 2657700, 2661120, 2664960, 2667600, 2670720, 2671200, 2672136, 2672460, 2672880, 2673972, 2678208, 2678400, 2679264, 2680560, 2682720, 2684220, 2685522, 2685800, 2687685, 2688000, 2690496, 2692800, 2695680, 2696250, 2698740, 2699136, 2699510, 2701125, 2701395, 2705600, 2707200, 2709630, 2710422, 2716560, 2727108, 2729376, 2729445, 2736000, 2739456, 2741760, 2744280, 2747040, 2747472, 2751408, 2752912, 2756160, 2756736, 2757888, 2758700, 2759040, 2759184, 2763360, 2765169, 2774232, 2774388, 2777040, 2778048, 2779500, 2779920, 2780050, 2781216, 2781960, 2782080, 2783000, 2784000, 2784870, 2787840, 2788800, 2789640, 2790510, 2791460, 2792119, 2794050, 2794788, 2808720, 2810484, 2814939, 2816520, 2818200, 2822400, 2823912, 2827440, 2829600, 2835360, 2840040, 2840160, 2843280, 2843820, 2846940, 2849175, 2852850, 2857140, 2857701, 2859138, 2860140, 2861568, 2864160, 2868360, 2868606, 2868840, 2869020, 2869440, 2870172, 2871000, 2873592, 2874960, 2875992, 2876580, 2877000, 2877120, 2877952, 2880000, 2888784, 2891574, 2891700, 2892240, 2892720, 2894500, 2896320, 2897664, 2898720, 2898840, 2899320, 2900344, 2900880, 2901600, 2903040, 2903175, 2905014, 2905056, 2906496, 2907840, 2908224, 2910600, 2913834, 2914560, 2915460, 2918916, 2920110, 2921184, 2923200, 2925120, 2925360, 2926656, 2927070, 2927232, 2927400, 2928240, 2929500, 2929628, 2930070, 2931331, 2931552, 2936352, 2936620, 2937330, 2937600, 2939392, 2939760, 2939904, 2940000, 2943864, 2944128, 2945250, 2946240, 2946256, 2946321, 2946672, 2947560, 2949750, 2950560, 2951100, 2953525, 2954880, 2955825, 2955960, 2958930, 2959173, 2960100, 2961000, 2962932, 2965248, 2974592, 2974860, 2975940, 2978010, 2980692, 2983500, 2986276, 2988360, 2990400, 2993310, 2993760, 2994500, 2995200, 2996070, 2996739, 2997576, 2998782, 2998944, 3001152, 3002688, 3002937, 3003000, 3003140, 3003480, 3007750, 3008460, 3009600, 3009708, 3010200, 3010700, 3013200, 3013920, 3014880, 3015600, 3015936, 3016160, 3018240, 3020314, 3020360, 3020976, 3022440, 3024000, 3024384, 3025350, 3025800, 3027024, 3029472, 3032064, 3034080, 3036789, 3040416, 3041400, 3042900, 3043440, 3043656, 3043712, 3044250, 3050682, 3054510, 3054744, 3055557, 3056130, 3058776, 3064320, 3068352, 3068832, 3073000, 3073536, 3074760, 3074960, 3076056, 3079032, 3079188, 3084480, 3088800, 3089529, 3090528, 3090766, 3093420, 3093860, 3098616, 3102060, 3102600, 3104640, 3106675, 3107520, 3108210, 3109176, 3109185, 3109701, 3109920, 3110688, 3110888, 3111136, 3111360, 3114342, 3118164, 3119625, 3120000, 3121170, 3123504, 3124170, 3124224, 3124608, 3124800, 3127104, 3127410, 3128895, 3130380, 3131568, 3132140, 3133440, 3134376, 3136740, 3137400, 3140676, 3141600, 3142410, 3142620, 3144960, 3145800, 3146400, 3151890, 3152416, 3156192, 3157440, 3159464, 3159648, 3159720, 3160080, 3161184, 3161664, 3164000, 3164400, 3166632, 3168165, 3170160, 3171456, 3172608, 3172988, 3174360, 3174501, 3175200, 3177200, 3178560, 3178719, 3179979, 3180600, 3183300, 3183336, 3184332, 3184776, 3185280, 3189264, 3194100, 3194136, 3194832, 3196800, 3197250, 3198465, 3200960, 3201876, 3201968, 3204180, 3205080, 3207120, 3207240, 3208194, 3209010, 3209640, 3210240, 3212874, 3213056, 3215088, 3215520, 3215839, 3217320, 3218125, 3219372, 3219840, 3222414, 3222648, 3223440, 3224232, 3225600, 3228480, 3229050, 3229605, 3231020, 3233952, 3234390, 3235320, 3236251, 3236280, 3237360, 3238488, 3239559, 3240864, 3241460, 3241464, 3241980, 3243240, 3243600, 3244920, 3246912, 3247209, 3249000, 3249792, 3249900, 3250800, 3251832, 3253500, 3253614, 3254340, 3254580, 3258024, 3259308, 3260250, 3260730, 3261024, 3262734, 3267810, 3269910, 3271140, 3280896, 3281850, 3283200, 3285200, 3288901, 3289968, 3294200, 3294720, 3296268, 3296640, 3297240, 3298230, 3298680, 3299040, 3301320, 3302208, 3303300, 3305760, 3310020, 3311397, 3312750, 3314304, 3320491, 3321000, 3321171, 3321864, 3322080, 3322548, 3325280, 3326400, 3327240, 3337950, 3339600, 3340590, 3341250, 3341624, 3345034, 3345056, 3345408, 3345510, 3347136, 3349260, 3354000, 3355192, 3355560, 3356250, 3356724, 3358368, 3358656, 3359925, 3361680, 3364452, 3366000, 3369270, 3369564, 3369600, 3376750, 3379428, 3381504, 3382560, 3383280, 3383424, 3383520, 3384360, 3386336, 3386425, 3387420, 3389001, 3390240, 3390384, 3391400, 3392928, 3396645, 3398900, 3401424, 3403440, 3404568, 3406725, 3407040, 3408831, 3408960, 3409560, 3409920, 3410910, 3411360, 3413880, 3415320, 3415896, 3416112, 3420144, 3420768, 3421548, 3422832, 3423090, 3423924, 3424980, 3427200, 3428100, 3429888, 3430128, 3430560, 3432912, 3433248, 3433785, 3436992, 3438526, 3441180, 3442770, 3442824, 3443328, 3444320, 3444480, 3445416, 3446952, 3447360, 3447960, 3448100, 3451000, 3451680, 3452112, 3452328, 3455232, 3456128, 3457545, 3459456, 3459775, 3459834, 3460380, 3461472, 3462201, 3463680, 3464986, 3472770, 3472896, 3475208, 3480960, 3482784, 3483828, 3486294, 3487536, 3488576, 3489408, 3491136, 3491496, 3495168, 3496680, 3497472, 3500496, 3505920, 3506832, 3510000, 3510272, 3512376, 3512388, 3513132, 3514512, 3514676, 3518541, 3521925, 3522060, 3522960, 3525000, 3526300, 3526740, 3528720, 3535560, 3536761, 3543120, 3543680, 3548875, 3550369, 3552120, 3556224, 3556440, 3557180, 3557304, 3557736, 3559808, 3564000, 3564750, 3566640, 3567984, 3570000, 3573661, 3573801, 3574872, 3578484, 3578580, 3578640, 3579304, 3579660, 3581964, 3584592, 3585600, 3587640, 3590400, 3591600, 3591684, 3593980, 3594750, 3600168, 3602016, 3602880, 3602940, 3603237, 3603864, 3605125, 3605364, 3607128, 3609720, 3610080, 3611520, 3612000, 3612141, 3612840, 3613632, 3613764, 3616012, 3616512, 3616704, 3617976, 3622104, 3623040, 3625545, 3630501, 3634372, 3634425, 3635560, 3638544, 3639900, 3640448, 3642120, 3642576, 3644004, 3650240, 3650746, 3651480, 3652110, 3652677, 3654175, 3655008, 3657368, 3658608, 3659520, 3659760, 3660160, 3661701, 3661875, 3662064, 3665376, 3668280, 3668566, 3670940, 3671865, 3672240, 3673928, 3674697, 3676290, 3680628, 3680775, 3682320, 3686320, 3686376, 3686904, 3689040, 3689595, 3694329, 3697848, 3699000, 3699675, 3700968, 3701376, 3703110, 3704352, 3704400, 3705000, 3705504, 3706185, 3708304, 3710268, 3712752, 3713344, 3715164, 3717945, 3723525, 3729432, 3733744, 3740140, 3744777, 3745614, 3749200, 3749760, 3750201, 3750646, 3751077, 3756316, 3758601, 3759000, 3760428, 3760965, 3765496, 3767625, 3769017, 3771139, 3771625, 3772650, 3773637, 3775800, 3778152, 3778789, 3779358, 3780280, 3782280, 3783078, 3783360, 3784852, 3788092, 3791425, 3791659, 3792201, 3792334, 3793936, 3794505, 3794791, 3795394, 3795792, 3795897, 3797086, 3797157, 3797925, 3798480, 3798501, 3798576]
def p2 : Nat := 5861
set_option maxRecDepth 30000 in
set_option maxHeartbeats 24000000 in
def mark2 : Nat := eval% markSet #[3116, 3120, 7791, 10440, 10560, 10764, 11280, 12460, 14904, 15552, 15576, 20064, 22848, 22950, 23352, 23760, 26460, 27195, 27216, 27720, 29568, 30000, 30720, 31080, 31824, 32832, 36564, 38875, 39840, 41280, 42636, 42768, 43092, 45360, 45588, 47488, 49770, 54000, 54264, 55584, 56320, 57420, 57600, 59040, 61680, 65520, 66528, 67080, 67200, 67230, 67392, 68040, 69120, 72864, 75096, 77760, 79632, 81354, 82432, 82764, 87360, 87480, 90000, 92160, 92484, 92556, 92628, 92700, 93280, 94208, 94464, 97920, 98560, 100152, 101760, 101844, 102312, 103008, 103680, 104400, 104544, 104832, 108360, 109350, 109440, 109800, 110160, 111360, 112860, 113520, 115632, 115860, 116040, 117600, 119124, 121920, 122832, 124740, 125496, 127314, 128180, 128520, 132000, 132480, 133560, 133920, 136080, 138024, 139104, 140580, 142320, 143136, 144320, 144960, 145800, 146601, 147168, 152800, 154224, 155520, 156780, 157248, 157276, 160524, 161920, 163200, 163584, 163760, 163944, 167040, 167904, 168256, 168498, 171072, 171360, 173310, 173400, 174240, 174528, 176000, 180000, 180180, 182875, 183096, 183456, 183600, 183672, 184800, 185600, 188626, 192000, 193408, 194871, 196560, 197964, 200800, 202176, 202496, 203520, 205416, 205920, 206145, 206928, 210600, 211069, 211968, 212000, 213472, 217800, 218592, 222720, 224250, 224640, 226440, 227286, 227460, 227970, 228480, 229290, 236544, 237600, 238644, 239148, 239589, 242112, 242400, 242880, 244296, 245376, 249216, 249312, 250996, 252000, 253440, 255840, 258336, 258480, 259200, 260352, 260568, 261786, 262440, 264384, 264600, 266112, 266400, 267264, 267840, 268272, 269136, 271080, 271620, 272160, 273672, 273792, 275364, 279792, 281568, 282744, 284352, 285360, 286440, 287028, 291840, 294762, 295812, 296800, 297696, 299040, 299520, 301800, 305694, 306900, 306936, 307395, 308880, 309177, 311040, 312871, 313600, 313608, 314240, 315000, 315360, 316512, 318720, 322560, 323400, 324000, 324048, 325728, 326592, 329392, 329868, 330165, 331320, 332640, 335250, 335280, 336000, 338580, 340200, 341040, 341100, 344256, 345000, 345384, 345690, 345780, 346840, 348960, 349920, 352560, 354816, 355200, 355968, 357840, 358272, 358800, 359168, 359424, 359856, 360192, 360288, 363091, 363528, 365146, 368640, 368697, 370557, 370656, 372600, 373824, 374400, 374528, 378144, 378432, 378972, 381024, 381840, 384912, 387200, 388908, 388944, 392700, 393600, 393894, 395760, 396270, 398265, 399168, 401184, 402432, 405600, 405972, 406560, 407052, 407880, 408240, 408480, 409536, 414072, 414624, 415800, 416080, 417024, 417312, 418132, 418176, 419400, 422400, 424032, 424764, 426006, 427518, 427680, 429828, 431520, 431550, 431694, 433800, 433920, 434560, 437880, 438240, 439560, 440160, 440832, 442080, 442368, 450000, 451471, 451494, 451920, 452640, 453600, 454720, 455680, 456000, 456084, 460480, 460800, 461619, 461760, 465264, 466200, 466560, 466830, 467208, 468000, 470400, 471250, 471420, 471961, 472080, 476000, 478224, 479808, 484128, 484176, 484220, 484380, 484704, 485760, 486720, 487188, 487278, 488592, 489888, 490144, 490728, 491400, 493350, 494064, 495720, 496800, 498974, 499200, 500192, 501430, 505530, 507384, 507780, 508005, 508032, 511488, 513216, 513360, 513931, 515088, 515520, 515680, 516096, 516672, 517440, 522072, 522192, 525096, 525690, 527718, 528552, 528768, 530280, 532224, 532672, 532800, 532818, 535176, 535227, 535680, 538200, 541671, 544950, 547456, 548520, 549024, 549120, 552000, 552024, 553320, 554400, 554976, 555984, 556800, 557600, 558000, 558720, 560898, 561600, 562275, 563040, 563600, 564975, 566190, 571200, 571428, 576576, 582912, 583200, 584010, 584640, 585120, 586800, 586880, 589024, 589680, 590400, 591500, 592704, 592752, 593100, 594000, 594432, 594774, 595200, 595944, 596575, 597520, 598290, 600000, 601344, 602112, 604440, 604800, 605070, 605556, 605880, 606528, 608768, 609930, 610344, 611604, 612192, 618624, 619704, 621312, 622080, 623616, 625968, 627264, 629640, 630080, 630201, 632142, 632664, 632772, 634480, 635040, 635580, 638352, 639360, 640800, 643140, 644004, 645120, 646272, 646740, 647280, 648270, 648960, 650160, 653616, 654720, 655200, 656640, 656982, 661248, 662071, 663009, 664110, 664560, 664680, 665280, 666810, 667381, 669024, 670536, 670680, 674934, 675000, 676512, 677160, 677376, 679680, 679728, 680400, 682668, 682732, 683136, 684288, 686070, 687456, 688896, 691200, 692640, 693840, 694200, 694848, 696960, 697200, 698610, 698880, 699192, 699564, 700896, 702720, 703296, 704160, 705120, 705600, 708480, 709632, 711144, 712500, 715065, 715392, 715776, 717301, 717336, 719280, 719304, 720000, 729000, 730080, 730800, 731136, 731808, 732564, 735488, 736560, 737044, 737280, 738144, 738990, 739128, 741312, 741888, 743904, 744744, 746496, 746928, 747040, 748440, 751680, 753270, 755892, 756480, 758160, 760320, 760428, 762300, 764400, 764800, 766656, 768320, 771768, 774180, 776160, 777600, 779520, 779856, 779868, 782496, 784992, 785124, 786176, 787320, 788376, 790128, 791208, 796960, 797328, 798720, 800640, 802560, 804000, 806760, 807360, 808128, 809280, 810540, 811008, 812736, 813096, 813280, 813696, 814080, 814248, 814320, 815868, 816480, 816640, 822528, 822624, 823284, 824040, 824670, 826200, 828800, 829440, 832320, 834120, 835296, 837200, 837540, 839520, 840000, 840160, 842040, 842400, 844560, 845856, 845910, 846360, 847077, 847440, 847548, 848880, 848946, 850080, 852768, 853200, 853440, 853632, 854784, 856152, 857472, 857808, 859200, 859360, 866880, 868140, 868644, 869940, 871080, 871290, 872221, 873600, 874200, 874800, 875700, 876096, 876708, 878220, 879428, 879840, 881280, 882090, 883771, 884520, 884640, 886410, 887040, 888165, 890880, 891072, 891576, 893064, 894960, 895680, 896280, 897750, 897894, 898128, 900000, 902880, 905322, 905520, 908800, 908928, 909144, 910800, 911040, 911232, 912384, 913440, 913500, 915200, 915712, 916992, 917280, 917568, 917792, 918480, 919200, 919320, 919402, 919600, 921600, 922320, 923400, 923520, 925560, 926380, 928080, 930384, 930468, 931328, 931840, 932400, 935550, 936000, 936576, 938718, 939264, 940032, 941160, 941920, 942354, 943488, 944160, 944640, 947394, 948672, 948888, 949560, 950616, 952501, 952560, 952776, 953640, 953856, 955152, 956880, 956928, 957600, 959364, 960000, 960480, 961408, 962220, 963072, 965196, 965520, 966000, 966144, 967104, 969000, 969600, 971661, 972706, 973440, 973560, 974160, 975240, 975456, 976032, 976128, 977256, 978912, 979200, 979776, 981720, 984312, 984636, 986076, 986400, 987840, 988200, 988416, 989184, 991440, 992160, 993600, 994500, 994896, 995328, 1000820, 1002456, 1003017, 1003968, 1004640, 1005372, 1007424, 1008810, 1010592, 1012320, 1012704, 1013796, 1016226, 1016610, 1018080, 1018500, 1018980, 1019304, 1020096, 1020768, 1022400, 1023360, 1023960, 1025280, 1025325, 1026000, 1027026, 1028160, 1029600, 1029744, 1029888, 1030400, 1030860, 1031251, 1032000, 1033344, 1034176, 1035180, 1036800, 1037340, 1037520, 1040256, 1041216, 1042848, 1043172, 1044576, 1046304, 1047384, 1047600, 1049600, 1049760, 1049824, 1051200, 1052160, 1054944, 1057212, 1058148, 1059840, 1062885, 1063920, 1067508, 1068984, 1069200, 1071000, 1071840, 1073088, 1074000, 1075200, 1075320, 1078272, 1078950, 1079859, 1080720, 1081368, 1082400, 1082808, 1082880, 1084050, 1085056, 1085280, 1086976, 1087200, 1088640, 1090080, 1090584, 1090908, 1091904, 1092960, 1093120, 1093608, 1094400, 1095696, 1098000, 1098020, 1098090, 1098200, 1099392, 1101096, 1101120, 1101276, 1102399, 1103760, 1104048, 1104192, 1105272, 1105920, 1108080, 1108728, 1108800, 1110816, 1111808, 1112832, 1113600, 1115136, 1117080, 1117200, 1121040, 1121280, 1121604, 1122000, 1122240, 1123080, 1123668, 1124640, 1124928, 1126944, 1127970, 1128960, 1129464, 1130976, 1131840, 1132620, 1134798, 1136256, 1136520, 1136916, 1137030, 1139712, 1140480, 1140720, 1141920, 1142320, 1143072, 1143744, 1144066, 1145016, 1145820, 1148800, 1149831, 1149876, 1149984, 1151040, 1153980, 1156680, 1156992, 1160640, 1164654, 1166100, 1166336, 1166976, 1167360, 1168398, 1168788, 1170000, 1170288, 1172880, 1174932, 1180000, 1180800, 1182384, 1182600, 1183224, 1185600, 1187730, 1189620, 1190160, 1190592, 1190700, 1193148, 1195200, 1196000, 1196832, 1197000, 1197504, 1197864, 1198080, 1199382, 1199660, 1200128, 1200600, 1200640, 1200744, 1202688, 1203200, 1205280, 1205400, 1205820, 1205881, 1209600, 1210176, 1210880, 1211040, 1211112, 1212288, 1213056, 1214136, 1214374, 1214520, 1215000, 1215680, 1215840, 1217160, 1217832, 1218240, 1218888, 1219230, 1219680, 1221318, 1221888, 1222776, 1222912, 1224960, 1225728, 1227744, 1231200, 1232640, 1233408, 1235000, 1235430, 1237500, 1238688, 1239840, 1243008, 1246080, 1246320, 1246560, 1247040, 1248480, 1248768, 1252416, 1253700, 1254528, 1256904, 1257606, 1258740, 1259973, 1261080, 1263328, 1264896, 1265220, 1265460, 1267141, 1267200, 1268622, 1268864, 1269600, 1269768, 1273536, 1274000, 1275219, 1275840, 1276800, 1278720, 1280640, 1283040, 1283400, 1288224, 1288320, 1289520, 1291290, 1293600, 1297032, 1297296, 1301355, 1301760, 1302336, 1302400, 1304424, 1305018, 1305360, 1305720, 1306000, 1306125, 1306368, 1306800, 1307232, 1307412, 1307904, 1310400, 1310720, 1312128, 1314240, 1314720, 1315008, 1318680, 1319328, 1320480, 1320774, 1324320, 1325280, 1327200, 1328640, 1329120, 1330056, 1334304, 1336320, 1337400, 1337838, 1338600, 1339200, 1339380, 1342656, 1342720, 1343034, 1343232, 1344000, 1344960, 1345680, 1346400, 1346436, 1348488, 1350144, 1350948, 1351566, 1353024, 1355022, 1358280, 1366848, 1368576, 1369962, 1374600, 1374720, 1375320, 1376448, 1377600, 1380240, 1380456, 1381280, 1382656, 1382912, 1384128, 1384320, 1384650, 1386720, 1389600, 1389888, 1392384, 1393200, 1394400, 1395360, 1396800, 1396836, 1397760, 1398600, 1399680, 1401200, 1402128, 1402560, 1403136, 1405920, 1408485, 1408824, 1408950, 1410048, 1410400, 1411200, 1412068, 1412439, 1412568, 1413720, 1414400, 1416960, 1417536, 1420800, 1421160, 1421550, 1423800, 1423840, 1423872, 1425060, 1427076, 1428714, 1429120, 1430280, 1432200, 1433600, 1433898, 1435392, 1436592, 1437408, 1437480, 1439424, 1440000, 1441440, 1441800, 1442756, 1443360, 1445760, 1445840, 1449216, 1449420, 1450656, 1454112, 1456704, 1457664, 1459440, 1460130, 1461888, 1463616, 1463904, 1466080, 1467570, 1467648, 1468584, 1468800, 1470096, 1470180, 1471492, 1473120, 1474560, 1476000, 1478112, 1479168, 1480392, 1484800, 1484880, 1485792, 1486656, 1486800, 1487040, 1487160, 1487700, 1488000, 1488201, 1488240, 1489284, 1489920, 1490016, 1490400, 1492920, 1493100, 1494612, 1494792, 1497440, 1498720, 1502505, 1503600, 1503792, 1503800, 1506000, 1509120, 1509300, 1509600, 1510560, 1512810, 1514160, 1514214, 1515816, 1516320, 1516536, 1517778, 1519632, 1520208, 1520576, 1520694, 1522752, 1530144, 1533312, 1533750, 1533840, 1536480, 1536732, 1539532, 1540392, 1543104, 1543860, 1545000, 1545480, 1547100, 1547672, 1548288, 1549818, 1550000, 1552051, 1552320, 1552344, 1552544, 1554432, 1557000, 1557700, 1559040, 1561608, 1562280, 1562868, 1564362, 1567200, 1567332, 1568160, 1568952, 1570256, 1572480, 1572750, 1574208, 1575840, 1576512, 1577000, 1578720, 1579200, 1580796, 1581600, 1582200, 1583118, 1584128, 1584684, 1585980, 1588480, 1591920, 1592640, 1594080, 1594944, 1595206, 1596160, 1597320, 1597968, 1598688, 1599312, 1599488, 1600000, 1603440, 1605240, 1607040, 1607700, 1608320, 1609632, 1609920, 1611120, 1614888, 1615440, 1616160, 1617030, 1617408, 1618000, 1618320, 1618500, 1618890, 1619968, 1620810, 1620960, 1622052, 1623618, 1624320, 1624632, 1625820, 1626496, 1628640, 1629550, 1630980, 1634364, 1634880, 1635000, 1635480, 1636200, 1642116, 1642368, 1644060, 1647360, 1647702, 1649808, 1651200, 1651584, 1651662, 1651860, 1653120, 1655808, 1656000, 1657656, 1658745, 1661436, 1661580, 1665216, 1668096, 1669296, 1671840, 1675044, 1676544, 1676928, 1679832, 1680960, 1684278, 1684485, 1684980, 1685632, 1687400, 1691550, 1692240, 1692432, 1697280, 1702860, 1704780, 1706562, 1708560, 1710720, 1711360, 1711920, 1713312, 1713636, 1714608, 1714944, 1717776, 1718496, 1719120, 1719360, 1720440, 1722168, 1723392, 1725300, 1727880, 1728000, 1729464, 1729728, 1732230, 1733940, 1734048, 1734510, 1736280, 1738080, 1738152, 1738170, 1738800, 1740420, 1741824, 1744920, 1745088, 1747200, 1749600, 1752000, 1752192, 1752516, 1755000, 1755648, 1755776, 1759968, 1762560, 1763100, 1768068, 1768536, 1769850, 1770624, 1770720, 1770984, 1772928, 1773060, 1774080, 1775616, 1776000, 1777860, 1784160, 1784832, 1784970, 1785828, 1786536, 1787240, 1788000, 1789200, 1790712, 1791396, 1791900, 1793700, 1795500, 1796376, 1798848, 1799280, 1801440, 1801728, 1801800, 1802240, 1802388, 1804000, 1804032, 1805976, 1807280, 1808100, 1808856, 1809870, 1810728, 1812600, 1815210, 1815780, 1815840, 1818180, 1818864, 1818960, 1819584, 1819692, 1821330, 1821765, 1823100, 1823175, 1823808, 1823850, 1827840, 1829088, 1829520, 1830400, 1831248, 1831680, 1832832, 1833312, 1834668, 1835120, 1835460, 1835520, 1837368, 1841268, 1841742, 1843200, 1843380, 1843712, 1843884, 1844064, 1844856, 1845319, 1846152, 1849785, 1850904, 1852200, 1854270, 1854720, 1855216, 1856000, 1857492, 1858950, 1859550, 1861200, 1861380, 1866240, 1866750, 1866978, 1867008, 1867140, 1871100, 1871712, 1874716, 1875456, 1877616, 1878240, 1878272, 1879440, 1879530, 1880376, 1884384, 1886575, 1887840, 1889280, 1890000, 1891440, 1892484, 1892736, 1893600, 1893780, 1894400, 1894752, 1894830, 1896000, 1897344, 1897920, 1901088, 1901571, 1902744, 1904400, 1905120, 1906080, 1906500, 1907424, 1907712, 1908000, 1908900, 1909440, 1912350, 1915200, 1918224, 1920672, 1920960, 1921920, 1922700, 1923264, 1923276, 1924128, 1924230, 1924560, 1925280, 1927800, 1928448, 1929240, 1933470, 1933560, 1933932, 1936872, 1938600, 1938816, 1940598, 1942560, 1943280, 1944000, 1945608, 1946880, 1949001, 1949976, 1950088, 1950480, 1951488, 1955340, 1957824, 1958400, 1963080, 1965285, 1967940, 1968024, 1968288, 1968300, 1970241, 1971090, 1971120, 1971648, 1973160, 1973184, 1976148, 1977336, 1979235, 1981056, 1982232, 1982400, 1983150, 1983492, 1983520, 1983744, 1987776, 1988064, 1989312, 1989504, 1989684, 1990170, 1990800, 1991952, 1992900, 1996488, 1997632, 1998000, 2000790, 2002320, 2002464, 2003400, 2003760, 2004912, 2005680, 2008224, 2009896, 2012670, 2016000, 2017152, 2018016, 2020788, 2021404, 2021508, 2021880, 2021910, 2023272, 2023488, 2023632, 2024568, 2025216, 2026944, 2027304, 2032128, 2033472, 2036736, 2036800, 2038080, 2041632, 2043360, 2044476, 2044800, 2045952, 2050164, 2052160, 2053800, 2053884, 2054640, 2054889, 2054970, 2054976, 2055240, 2055400, 2056230, 2062944, 2065700, 2070360, 2070904, 2071872, 2072592, 2074080, 2074644, 2075904, 2077110, 2078720, 2080050, 2080512, 2081160, 2082024, 2083968, 2085696, 2086080, 2086260, 2087694, 2088144, 2088216, 2091888, 2094336, 2096000, 2097000, 2098548, 2103750, 2103948, 2106000, 2106216, 2109312, 2110666, 2111200, 2112480, 2113311, 2114508, 2114970, 2116944, 2117280, 2118798, 2119680, 2120032, 2120448, 2120580, 2121000, 2121060, 2121210, 2123286, 2124540, 2124900, 2125440, 2126976, 2128680, 2129400, 2129760, 2130720, 2131180, 2131272, 2131591, 2131800, 2132625, 2133990, 2135040, 2136024, 2137080, 2139408, 2139480, 2139984, 2140160, 2140672, 2142720, 2143890, 2144448, 2145052, 2145312, 2145792, 2148120, 2148624, 2149092, 2149200, 2150280, 2150400, 2150550, 2152080, 2152260, 2152332, 2152512, 2153424, 2154600, 2154816, 2156544, 2158182, 2159220, 2159700, 2161520, 2161544, 2162260, 2162376, 2162479, 2162878, 2165184, 2165940, 2166864, 2167704, 2168532, 2169024, 2169504, 2172600, 2173248, 2173770, 2174304, 2177280, 2178800, 2179524, 2179584, 2181600, 2184516, 2185920, 2186184, 2186391, 2186940, 2187000, 2188620, 2189400, 2189808, 2190240, 2194020, 2196480, 2199360, 2200014, 2200905, 2202981, 2203840, 2204496, 2205000, 2205696, 2206720, 2206764, 2208096, 2208294, 2210208, 2211968, 2213100, 2213568, 2214900, 2215200, 2215404, 2215500, 2219520, 2220075, 2223000, 2223288, 2224332, 2225664, 2228226, 2228391, 2230578, 2231040, 2231712, 2232360, 2233260, 2233440, 2234624, 2235600, 2236896, 2237040, 2237290, 2237760, 2238250, 2238720, 2240208, 2242800, 2243696, 2244672, 2247264, 2248000, 2249100, 2249500, 2252800, 2252988, 2253620, 2254560, 2255688, 2256528, 2256576, 2258100, 2261952, 2262888, 2263140, 2264400, 2268480, 2269680, 2274048, 2275482, 2275840, 2275845, 2276456, 2280908, 2280960, 2281536, 2285010, 2285712, 2287120, 2287520, 2292000, 2292192, 2292624, 2293434, 2296725, 2299428, 2299752, 2302344, 2302872, 2303760, 2304324, 2304540, 2305317, 2305440, 2307312, 2308450, 2308464, 2310375, 2311416, 2312112, 2312442, 2312496, 2315040, 2315929, 2316048, 2316414, 2316600, 2317120, 2317536, 2318004, 2318688, 2321040, 2321136, 2321280, 2324070, 2325600, 2328144, 2328480, 2331450, 2332800, 2333448, 2333760, 2337300, 2337780, 2338560, 2339928, 2340030, 2340387, 2342412, 2343954, 2345328, 2345460, 2350140, 2350920, 2352000, 2352240, 2354400, 2355936, 2357100, 2360960, 2361798, 2363904, 2364390, 2371680, 2373948, 2374480, 2374608, 2376192, 2377200, 2378460, 2378880, 2379520, 2382220, 2384200, 2386020, 2387952, 2388000, 2389440, 2390400, 2392320, 2395008, 2397780, 2398396, 2398410, 2400099, 2405376, 2405840, 2406222, 2407680, 2408256, 2410200, 2414280, 2414772, 2417580, 2417976, 2419488, 2423881, 2424240, 2425680, 2426298, 2431998, 2432000, 2437050, 2437876, 2438010, 2444544, 2444904, 2447136, 2450880, 2451600, 2453001, 2453112, 2454192, 2454800, 2455200, 2456320, 2460168, 2461056, 2462472, 2462610, 2464320, 2466568, 2467175, 2471851, 2472768, 2474064, 2476548, 2476980, 2477538, 2479860, 2483478, 2486250, 2488320, 2488486, 2488806, 2490048, 2490334, 2492100, 2499876, 2500794, 2505360, 2505888, 2506140, 2509140, 2509320, 2511000, 2511864, 2512200, 2513835, 2516196, 2517120, 2518536, 2522520, 2523540, 2523609, 2523960, 2526381, 2527668, 2527788, 2528512, 2528768, 2528869, 2529108, 2529120, 2530164, 2530231, 2531596, 2536920, 2539152, 2545920, 2550912, 2558061, 2566080, 2574828, 2575680, 2603832, 2608200, 2608260, 2614857, 2623608, 2638944, 2640825, 2646000, 2649600, 2655488, 2659320, 2664450, 2664648, 2665100, 2668464, 2676960, 2685312, 2692440, 2704428, 2718864, 2720700, 2721552, 2721864, 2732256, 2734290, 2736564, 2737800, 2747304, 2751840, 2758756, 2783074, 2793120, 2794176, 2804116, 2809728, 2815200, 2816640, 2818530, 2818800, 2820096, 2842614, 2847040, 2851080, 2851200, 2857500, 2864925, 2867088, 2867940, 2870640, 2884665, 2890272, 2896101, 2898480, 2903685, 2909940, 2916648, 2917632, 2917728, 2920320, 2920512, 2927268, 2929872, 2934121, 2935100, 2938140, 2942640, 2948400, 2949012, 2958000, 2959740, 2966760, 2977074, 2980224, 3003984, 3010560, 3011904, 3015639, 3017600, 3039192, 3058992, 3061440, 3067680, 3088368, 3089544, 3091572, 3094200, 3101376, 3105900, 3112400, 3116288, 3118080, 3120920, 3122064, 3128202, 3131682, 3132192, 3136050, 3136350, 3143430, 3145260, 3153600, 3159000, 3162624, 3167280, 3168000, 3169680, 3180800, 3188640, 3190396, 3203712, 3211845, 3214905, 3215394, 3218508, 3240000, 3242952, 3254130, 3262720, 3265248, 3269520, 3288300, 3292800, 3297024, 3297424, 3299120, 3309966, 3312000, 3317400, 3322900, 3332340, 3342816, 3352185, 3353071, 3365670, 3367980, 3378816, 3397536, 3401671, 3406788, 3407310, 3418650, 3421572, 3421605, 3422304, 3427182, 3432000, 3437400, 3440640, 3443385, 3478245, 3484800, 3485648, 3486648, 3489465, 3502224, 3507500, 3521180, 3524359, 3559952, 3563100, 3589006, 3591504, 3595950, 3598560, 3599596, 3653496, 3746176, 3764376, 3766560, 3784600, 3791088, 3792360]


abbrev Output := Nat × Nat × Nat

def foldWords (bits : Nat) : Nat → Nat → Nat
  | 0, v => v
  | k+1, v =>
    let s := bits <<< k
    foldWords bits k ((v >>> s) ||| (v &&& (pow2 s - 1)))

def expandWords (bits v : Nat) : Nat → Nat
  | 0 => v
  | k+1 =>
    let u := expandWords bits v k
    u + (u <<< (bits <<< k))

def project (p sel v : Nat) := foldWords (wide*p) 10 (sel &&& v)

def checkWords (p sel v y : Nat) : Bool :=
  decide (y < pow2 (wide*p)) &&
    (((expandWords (wide*p) y 10 ^^^ v) &&& sel) == 0)

def compute (a skip : Nat) : Output :=
  let c := unpack a
  let v := x c skip
  (pack (full c v skip >>> part), project p1 mark1 v, project p2 mark2 v)

def verify (a skip : Nat) (s : Output) : Bool :=
  let c := unpack a
  let v := x c skip
  let f := full c v skip
  (f &&& (pow2 size - 1) == unpack s.1 <<< part) &&
    (v &&& mask == v) &&
    checkWords p1 mark1 v s.2.1 && checkWords p2 mark2 v s.2.2

end Shards

-- The checked integer relation implies a coefficientwise relation for each layer.
namespace Shards
open SunCheck PowerSeries Finset Sun15595

def B : ℕ := 2^wide
def Z : ℤ := 2^wide
def D : ℤ := 2^part
theorem base_cast : (B:ℤ) = Z := by rw [B,Z,Nat.cast_pow,Nat.cast_ofNat]
theorem bpos : 0 < B := by decide
theorem denomA (k n : ℕ) : (pow2 (n*k) : ℤ) = ((2:ℤ)^k)^n := by
  rw [pow2,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm,pow_mul]
theorem denom : (pow2 size : ℤ) = Z^rows := denomA wide rows
theorem many_stripeA (u n : ℕ) : many u n = stripe B u n := by
  simp only [many,stripe,Nat.shiftLeft_eq,one_mul,pow_mul,B]
theorem many_stripe (u : ℕ) : many u rows = stripe B u rows := many_stripeA u rows

theorem sliced (s u v : ℕ) (h : v &&& (pow2 s - 1) = u) : v ≡ u [MOD pow2 s] := by
  rw [← h]
  simp only [pow2,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_modEq _ _).symm

set_option maxHeartbeats 8000000 in
def upper_ok : PLift (mask = many (2^part-1) rows) := ⟨by decide +kernel⟩
set_option maxHeartbeats 8000000 in
def small_ok : PLift (tiny = many 8191 rows) := ⟨by decide +kernel⟩
set_option maxHeartbeats 8000000 in
def bias_ok : PLift (bias = many 4096 rows) := ⟨by decide +kernel⟩
set_option maxHeartbeats 8000000 in
def adj_ok : PLift (adj + bias = bias <<< part) := ⟨by decide +kernel⟩

noncomputable def numer (u : ℕ) := wordSeries B u
noncomputable def remainder (a : ℕ) := numer (unpack a) - numer bias
theorem word_read (u i : ℕ) : coeff i (numer u) = (digit B i u : ℤ) := wordCoeff B u i
theorem word_enc (u : ℕ) : enc Z rows (numer u) ≡ (u:ℤ) [ZMOD Z^rows] := by
  rw [← base_cast]
  exact enc_word B u rows bpos

theorem rem_read (u i : ℕ) (hi : i < rows) : |coeff i (remainder u)| ≤ 4096 := by
  have e : unpack u &&& tiny = unpack u := by rw [unpack,Nat.and_assoc,Nat.and_self]
  have a := word_mask_bound wide 8191 (unpack u) tiny i rows (by decide) (by decide)
    (small_ok.down.trans (many_stripe _)) e hi
  have h : digit B i bias = 4096 := by
    rw [bias_ok.down,many_stripe,digit_stripe _ _ (by decide) (by decide) _ _ hi]
  rw [remainder,map_sub,word_read,word_read,h,abs_le]
  change digit B i (unpack u) ≤ 8191 at a
  omega

theorem val_read (v : ℕ) (h : v &&& mask = v) (i : ℕ) (hi : i < rows) :
    |coeff i (numer v)| ≤ D := by
  have a := word_mask_bound wide (2^part-1) v mask i rows (by decide) (by decide)
    (upper_ok.down.trans (many_stripe _)) h hi
  rw [word_read,abs_of_nonneg (Nat.cast_nonneg _),D]
  exact_mod_cast a.trans (Nat.sub_le _ _)

theorem fix_sign {c u v y r w t m : ℤ} (hr : r+w=w*t)
    (h : c + r + v*y ≡ u*t [ZMOD m]) :
    c-w ≡ (-y)*v + t*(u-w) [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  convert h using 1
  linear_combination hr

theorem num_step (c u skip : ℕ)
    (h : full c (x c skip) skip &&& (pow2 size - 1) = u <<< part) :
    (c:ℤ) - bias ≡ (-(theta:ℤ)) * (x c skip:ℤ) + D * ((u:ℤ)-bias) [ZMOD Z^rows] := by
  have he : x c skip >>> (wide*skip) <<< (wide*skip) = x c skip := by
    rw [x,Nat.shiftLeft_shiftRight]
  have h₁ := sliced size _ _ h
  have h₂ := (scaled_remainder _ theta _ size he).add_left (c+adj)
  have h₃ := Int.natCast_modEq_iff.mpr (h₂.symm.trans h₁)
  rw [show (↑((1:ℕ) <<< size):ℤ) = Z^rows from denom,
      Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.shiftLeft_eq u,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat] at h₃
  have hr := congrArg (Nat.cast : ℕ → ℤ) adj_ok.down
  rw [Nat.cast_add,Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hr
  exact fix_sign hr h₃

set_option maxHeartbeats 250000 in
set_option maxRecDepth 16000 in
theorem word_step (ht : enc Z rows T ≡ -(theta:ℤ) [ZMOD Z^rows])
    (a skip : ℕ) (s : Output) (h : verify a skip s = true) :
    agree rows (remainder a) (T*numer (x (unpack a) skip) + C D * remainder s.1) := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
  let v := x (unpack a) skip
  obtain ⟨⟨⟨eqn, maskOk⟩, _⟩, _⟩ := h
  have hnum := num_step (unpack a) (unpack s.1) skip eqn
  have hw (p : ℕ) : enc Z rows (remainder p) ≡ (unpack p:ℤ) - bias [ZMOD Z^rows] := by
    rw [remainder,enc_sub]
    exact (word_enc _).sub (word_enc _)
  have he : enc Z rows (remainder a) ≡
      enc Z rows (T*numer v + C D * remainder s.1) [ZMOD Z^rows] := by
    rw [enc_add,enc_const_mul]
    apply (hw a).trans
    apply hnum.trans
    exact ((((enc_mul _ _ _ _).trans (ht.mul (word_enc v))).add
      ((hw s.1).mul_left D))).symm
  apply decode (by decide : 0 < Z) he
  intro i hi
  have hb : |coeff i (T*numer v)| ≤ 3899 * D :=
    square_bound (by decide) fun j hj => val_read v maskOk j (hj.trans_lt hi)
  have hs : |coeff i (C D * remainder s.1)| ≤ D * 4096 := by
    rw [coeff_C_mul,abs_mul,abs_of_nonneg (by decide : 0 ≤ D)]
    exact mul_le_mul_of_nonneg_left (rem_read _ _ hi) (by decide)
  rw [map_add]
  exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb hs))
    (rem_read _ _ hi))).trans_lt (by decide +kernel)

end Shards

-- Check the square multiplier and identify the initial carry with the even part of E.
namespace Shards
open SunCheck PowerSeries Sun15595

set_option maxHeartbeats 12000000 in
def eq_negT : PLift (1 + (nTP+nTP) - (nTM+nTM) = -(theta:ℤ)) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 12000000 in
def eq_start : PLift (nEP0+nEP1+(nEM0+nEM1) ≡ 2*((unpack a0:ℤ) - bias)
      [ZMOD 2*(pow2 size:ℤ)]) := ⟨by decide +kernel⟩

theorem valid_theta : enc Z rows T ≡ -(theta:ℤ) [ZMOD Z^rows] := by
  have h := enc_t 128 rows
  rw [cTP.down,cTM.down,eq_negT.down] at h
  exact h

theorem initial : agree rows (remainder a0) (evenPart E) := by
  have he : enc Z rows (evenPart E) ≡ (unpack a0:ℤ) - bias [ZMOD Z^rows] := by
    have h := eq_start.down
    rw [denom] at h
    exact half_series _ h
  have hn := (word_enc (unpack a0)).sub (word_enc bias)
  rw [← enc_sub] at hn
  apply decode (by decide : 0 < Z) (hn.trans he.symm)
  intro i hi
  have h : |coeff i (evenPart E)| ≤ 1 := by rw [evenPart,coeff_mk]; exact e_le _
  exact ((abs_sub _ _).trans (add_le_add h (rem_read a0 i hi))).trans_lt (by decide)

end Shards

-- A verified mask recovers the selected digits from the shorter residue tables.
namespace Shards
open SunCheck

theorem digit_low {b i n : ℕ} (_hb : 0 < b) (hi : i < n) (x : ℕ) :
    digit b i (x % b^n) = digit b i x := by
  rw [digit,digit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self x,
    ← pow_succ,Nat.mod_mod_of_dvd x (pow_dvd_pow b hi)]

theorem digit_append_low {b i n : ℕ} (hb : 0 < b) (hi : i < n) (x y : ℕ) :
    digit b i (x + y * b^n) = digit b i x := by
  rw [← digit_low hb hi, Nat.add_mul_mod_self_right, digit_low hb hi]

theorem digit_append_high {b x n : ℕ} (hb : 0 < b) (hx : x < b^n) (y i : ℕ) :
    digit b (n+i) (x + y * b^n) = digit b i y := by
  rw [digit,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (pow_pos hb _),
    Nat.div_eq_of_lt hx,zero_add,digit]

theorem expand_step (p y k : ℕ) :
    expandWords (wide*p) y (k+1) =
      let u := expandWords (wide*p) y k
      u + u * B^(p*2^k) := by
  simp only [expandWords,Nat.shiftLeft_eq,mul_assoc, pow_mul, B]

theorem repeat_bound (p y : ℕ) (hy : y < B^p) (k : ℕ) :
    expandWords (wide*p) y k < B^(p*2^k) := by
  induction k with
  | zero => simpa only [pow_zero,mul_one,expandWords] using hy
  | succ k ih =>
    rw [expand_step,pow_succ (2:ℕ) k,mul_two, mul_add, pow_add]
    dsimp only
    have h := Nat.mul_le_mul_right (B^(p*2^k)) ih
    rw [Nat.succ_mul] at h
    omega

theorem repeat_digit (p y : ℕ) (hy : y < B^p) (k i : ℕ) (hi : i < p*2^k) :
    digit B i (expandWords (wide*p) y k) = digit B (i%p) y := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,mul_one] at hi
    rw [expandWords,Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [expand_step]
    dsimp only
    rw [pow_succ,mul_two,mul_add] at hi
    by_cases h : i < p*2^k
    · rw [digit_append_low bpos h, ih i h]
    · let i' := i-p*2^k
      have hu : i' < p*2^k := by unfold i'; omega
      have he : i = p*2^k+i' := by unfold i'; omega
      rw [he,digit_append_high bpos (repeat_bound p y hy k),ih i' hu,
        add_comm (p*2^k),Nat.add_mul_mod_self_left]

theorem digit_xor (i a b : ℕ) :
    digit B i (a ^^^ b) = digit B i a ^^^ digit B i b := by
  simp only [digit,B,← pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem mask_agreement (s v y i : ℕ) (hs : digit B i s = B-1)
    (he : (v ^^^ y) &&& s = 0) :
    digit B i v = digit B i y := by
  have h := congrArg (digit B i) he
  rw [show digit B i ((v ^^^ y) &&& s) = digit B i (v ^^^ y) &&& digit B i s
      from digit_and wide i _ _,hs] at h
  have hlt : digit B i (v ^^^ y) < B := Nat.mod_lt _ bpos
  rw [B] at hlt
  rw [B,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hlt] at h
  have hv : digit B i (v ^^^ y) = 0 := h.trans (by simp [digit])
  rw [digit_xor] at hv
  have hj := congrArg (· ^^^ digit B i y) hv
  rwa [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] at hj

def readWord (y i : ℕ) := (y >>> (wide*i)) &&& (pow2 wide - 1)
theorem readWord_eq (y i : ℕ) : readWord y i = digit B i y := by
  rw [readWord,pow2,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow,pow_mul,digit,B]

theorem words_correct (p sel v y i : ℕ) (hv : checkWords p sel v y = true)
    (hs : digit B i sel = B-1) (hi : i < p*2^10) :
    readWord y (i%p) = digit B i v := by
  simp only [checkWords,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  have hy := hv.1
  rw [pow2,Nat.shiftLeft_eq,one_mul,pow_mul] at hy
  rw [readWord_eq, ← repeat_digit p y hy 10 i hi]
  exact mask_agreement _ _ _ _ hs hv.2

end Shards

-- Reconstruct the exact integers by induction from the last carry.
namespace Shards
open SunCheck PowerSeries Sun15595

def selected (side : Bool) (i : ℕ) : Prop :=
  digit B i (if side then mark1 else mark2) = B-1

def oneValue (side : Bool) (i : ℕ) (s : Output) :=
  if side then readWord s.2.1 (i%p1) else readWord s.2.2 (i%p2)

def assemble (side : Bool) (i : ℕ) : List Output → ℕ
  | [] => 0
  | s::ss => oneValue side i s + (assemble side i ss <<< part)

def certified (a : ℕ) (ss : List Output) : Prop :=
  ∃ f : ℤ⟦X⟧, agree rows (remainder a) (T*f) ∧
    ∀ (side : Bool) i, i < rows → selected side i →
      coeff i f = (assemble side i ss : ℤ)

theorem certified_end {a : ℕ} (ha : unpack a = bias) : certified a [] := by
  refine ⟨0, ?_, ?_⟩
  · intro i _
    rw [mul_zero,remainder,ha,sub_self]
  · intro side i _ _
    rw [assemble,map_zero,Nat.cast_zero]

theorem one_read (a skip : ℕ) (s : Output) (hv : verify a skip s = true)
    (side : Bool) (i : ℕ) (hi : i < rows) (hs : selected side i) :
    oneValue side i s = digit B i (x (unpack a) skip) := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at hv
  cases side with
  | false =>
    exact words_correct p2 mark2 _ _ i hv.2 hs (hi.trans_le (by decide))
  | true =>
    exact words_correct p1 mark1 _ _ i hv.1.2 hs (hi.trans_le (by decide))

theorem certified_cons {a skip : ℕ} {s : Output} {ss : List Output}
    (hv : verify a skip s = true) (tail : certified s.1 ss) : certified a (s::ss) := by
  obtain ⟨f,hf,hd⟩ := tail
  let v := x (unpack a) skip
  refine ⟨numer v + C D * f, ?_, ?_⟩
  · intro i hi
    rw [word_step valid_theta a skip s hv i hi,mul_add,mul_left_comm T (C D),
      map_add,map_add,coeff_C_mul,coeff_C_mul,hf i hi]
  · intro side i hi hs
    rw [map_add,word_read,coeff_C_mul,hd side i hi hs,assemble,
      one_read a skip s hv side i hi hs,Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,mul_comm D]
    rfl

theorem exact_read {ss : List Output} (hc : certified a0 ss)
    (side : Bool) (i : ℕ) (hi : i < rows) (hs : selected side i) :
    assemble side i ss = q (2*i) := by
  obtain ⟨f,hf,hd⟩ := hc
  have hu : agree rows (T*f) (evenPart E) := fun j hj =>
    (hf j hj).symm.trans (initial j hj)
  rw [← Nat.cast_inj (R := ℤ), ← hd side i hi hs]
  exact unique_even theta_identity coeffT0 hu i hi

end Shards

-- Store the two selection masks in smaller pieces for efficient lookups.
namespace Shards
open SunCheck

def spanWords : ℕ := 131072
def chunkBits := wide*spanWords
def splitHint : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, u => (u &&& (pow2 chunkBits - 1)) :: splitHint n (u >>> chunkBits)

def splitOK : ℕ → List ℕ → Bool
  | u, [] => u == 0
  | u, x::xs => (u &&& (pow2 chunkBits - 1) == x) && splitOK (u >>> chunkBits) xs

def partRead : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, i => if i < spanWords then readWord x i else partRead xs (i-spanWords)

theorem shorter (v i n : ℕ) (hi : i < n) :
    digit B i (v &&& (pow2 (wide*n)-1)) = digit B i v := by
  rw [pow2,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  exact digit_low bpos hi v

theorem advance (v i n : ℕ) (hi : n ≤ i) :
    digit B (i-n) (v >>> (wide*n)) = digit B i v := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul,B,Nat.div_div_eq_div_mul,
    ← pow_add,Nat.add_sub_of_le hi,digit]

theorem parts_exact {u : ℕ} {xs : List ℕ} (h : splitOK u xs = true) (i : ℕ) :
    partRead xs i = digit B i u := by
  induction xs generalizing u i with
  | nil =>
    simp only [splitOK,beq_iff_eq] at h
    simp [partRead,h,digit]
  | cons x xs ih =>
    simp only [splitOK,Bool.and_eq_true,beq_iff_eq] at h
    rw [partRead]
    split
    · rw [readWord_eq, ← h.1]
      exact shorter _ _ _ (by assumption)
    · rw [ih h.2]
      exact advance _ _ _ (by omega)

def firstMask : List ℕ := eval% splitHint 29 mark1
def secondMask : List ℕ := eval% splitHint 29 mark2
set_option maxHeartbeats 30000000 in
def firstMask_ok : PLift (splitOK mark1 firstMask = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 30000000 in
def secondMask_ok : PLift (splitOK mark2 secondMask = true) := ⟨by decide +kernel⟩

def marked (side : Bool) (i : ℕ) : Bool :=
  partRead (if side then firstMask else secondMask) i == pow2 wide - 1

theorem marked_selected {side : Bool} {i : ℕ} (h : marked side i = true) : selected side i := by
  simp only [marked,beq_iff_eq,pow2,Nat.shiftLeft_eq,one_mul] at h
  cases side with
  | true =>
    change partRead firstMask i = _ at h
    rw [parts_exact firstMask_ok.down] at h
    exact h
  | false =>
    change partRead secondMask i = _ at h
    rw [parts_exact secondMask_ok.down] at h
    exact h

end Shards

-- The totient calculation and exact compositeness tests for a range of splits.
namespace Shards
open SunCheck Sun15595

def phiStep : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n =>
    if n ≤ 1 then n
    else
      let p := Nat.minFac n
      let u := n / p
      (if u%p == 0 then p else p-1) * phiStep k u

theorem phiStep_eq (k n : ℕ) (hn : n ≤ 2^k) : phiStep k n = n.totient := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl|rfl <;> simp [phiStep]
  | succ k ih =>
    rw [phiStep]
    split
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by assumption : n ≤ 1) with rfl|rfl <;> simp
    · let p := Nat.minFac n
      let u := n/p
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have he : p*u=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hu : u ≤ 2^k := by
        have hw : 2*u ≤ p*u := Nat.mul_le_mul_right _ hp.two_le
        rw [pow_succ] at hn
        omega
      change (if u%p == 0 then p else p-1) * phiStep k u = _
      rw [ih u hu]
      conv => rhs; rw [← he]
      split
      · exact (Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero (by simpa using ‹(u%p == 0) = true›))).symm
      · exact (Nat.totient_mul_of_prime_of_not_dvd hp (by
          intro hd
          have : u%p = 0 := Nat.mod_eq_zero_of_dvd hd
          simp_all)).symm


def squares (v a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => let b := squares v a k; b*b % v

theorem squares_eq (v a k : ℕ) : squares v a k ≡ a^(2^k) [MOD v] := by
  induction k with
  | zero => rw [squares,pow_zero,pow_one]
  | succ k ih =>
    rw [squares,pow_succ,pow_mul,sq]
    exact (Nat.mod_modEq _ _).trans (ih.mul ih)

def powermod (v : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e =>
    let a := powermod v k (e >>> 8)
    (squares v a 8 <<< (e%256)) % v

theorem powermod_eq (v : ℕ) (hv : 2 < v) (k e : ℕ) (he : e < 256^k) :
    powermod v k e = 2^e % v := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at he
    rw [powermod,show e=0 by omega,pow_zero,Nat.mod_eq_of_lt (by omega)]
  | succ k ih =>
    rw [pow_succ] at he
    rw [powermod,Nat.shiftRight_eq_div_pow,show (2:ℕ)^8=256 by decide,
      Nat.shiftLeft_eq,ih _ (by omega)]
    have heq : (2:ℕ)^e = (2^(e/256))^256 * 2^(e%256) := by
      rw [← pow_mul, ← pow_add, show e/256*256+e%256=e by omega]
    have hu := Nat.mod_modEq ((2:ℕ)^(e/256)) v
    rw [heq]
    exact ((squares_eq v _ 8).trans (hu.pow 256)).mul_right _

def test (v d : ℕ) : Bool :=
  if d = 0 then
    decide (2 < v) && decide (v < 256^900) && (powermod v 900 v != 2)
  else
    decide (1 < d) && decide (d < v) && (v % d == 0)

theorem test_sound {v d : ℕ} (h : test v d = true) : cert v d := by
  unfold test at h
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    exact Or.inr ⟨h.1.1, by rw [← powermod_eq v h.1.1 900 v h.1.2]; exact h.2⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact Or.inl ⟨h.1.1,h.1.2,h.2⟩


def checkK (a : List Output) (k d : ℕ) : Bool :=
  let i := (phiStep 14 k * phiStep 14 (15595-k)) / 4
  let side := d%2 == 1
  (i%2 == 0) && decide (i/2 < rows) && marked side (i/2) &&
    test (assemble side (i/2) a + 1) (d/2)

def scan (a : List Output) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, d::ds => checkK a k d && scan a (k+1) ds

def good (a : List Output) (lo n : ℕ) : Prop :=
  ∀ k, lo ≤ k → k < lo+n → ∃ d, checkK a k d = true

theorem good_scan {a : List Output} (k : ℕ) (ds : List ℕ) (h : scan a k ds = true) :
    good a k ds.length := by
  induction ds generalizing k with
  | nil =>
    intro t ht he
    simp at he
    omega
  | cons d ds ih =>
    rw [scan,Bool.and_eq_true] at h
    intro t ht he
    rw [List.length_cons] at he
    rcases ht.eq_or_lt with ht|ht
    · exact ⟨d,ht ▸ h.1⟩
    · exact ih (k+1) h.2 t (by omega) (by omega)

theorem good_join {a : List Output} {lo m n : ℕ} (h : good a lo m) (h' : good a (lo+m) n) :
    good a lo (m+n) := by
  intro i hi htop
  by_cases he : i < lo+m
  · exact h i hi he
  · exact h' i (by omega) (by omega)


theorem exact_case (a : List Output) (hv : certified a0 a)
    (hg : good a 3 7795) (k : ℕ) (hk : 3 ≤ k) (hu : k ≤ 7797) :
    ¬ (q (index k) + 1).Prime := by
  obtain ⟨d,hd⟩ := hg k hk (by omega)
  let side := d%2 == 1
  unfold checkK at hd
  simp only [phiStep_eq 14 k (by omega),phiStep_eq 14 (15595-k) (by omega),
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hd
  change ((index k % 2 = 0 ∧ index k / 2 < rows) ∧ marked side (index k/2) = true) ∧
    test (assemble side (index k/2) a + 1) (d/2) = true at hd
  obtain ⟨⟨⟨h0,hb⟩,hm⟩,hx⟩ := hd
  rw [exact_read hv _ _ hb (marked_selected hm),show 2*(index k/2)=index k by omega] at hx
  exact cert_sound (test_sound hx)

theorem finish (a : List Output) (hv : certified a0 a) (hg : good a 3 7795) :
    ¬ (∀ n : ℕ, 5 < n → ∃ k m : ℕ, 2 < k ∧ k ≤ m ∧ k + m = n ∧
      ((Nat.Partition.distincts (Nat.totient k * Nat.totient m / 4)).card + 1).Prime) := by
  intro h
  obtain ⟨k,m,hk,hle,he,hp⟩ := h 15595 (by decide)
  rw [show m = 15595 - k by omega] at hp
  exact exact_case a hv hg k hk (by omega) hp

end Shards

-- The initial zero digits skipped in each multiplication are checked by the equation.
namespace Shards
def layer1 : Output := eval% compute a0 0
set_option maxHeartbeats 50000000 in
def layer1OK : PLift (verify a0 0 layer1 = true) := ⟨by decide +kernel⟩
def layer2 : Output := eval% compute layer1.1 959
set_option maxHeartbeats 50000000 in
def layer2OK : PLift (verify layer1.1 959 layer2 = true) := ⟨by decide +kernel⟩
def layer3 : Output := eval% compute layer2.1 3534
set_option maxHeartbeats 50000000 in
def layer3OK : PLift (verify layer2.1 3534 layer3 = true) := ⟨by decide +kernel⟩
def layer4 : Output := eval% compute layer3.1 7705
set_option maxHeartbeats 50000000 in
def layer4OK : PLift (verify layer3.1 7705 layer4 = true) := ⟨by decide +kernel⟩
def layer5 : Output := eval% compute layer4.1 13466
set_option maxHeartbeats 50000000 in
def layer5OK : PLift (verify layer4.1 13466 layer5 = true) := ⟨by decide +kernel⟩
def layer6 : Output := eval% compute layer5.1 20815
set_option maxHeartbeats 50000000 in
def layer6OK : PLift (verify layer5.1 20815 layer6 = true) := ⟨by decide +kernel⟩
def layer7 : Output := eval% compute layer6.1 29750
set_option maxHeartbeats 50000000 in
def layer7OK : PLift (verify layer6.1 29750 layer7 = true) := ⟨by decide +kernel⟩
def layer8 : Output := eval% compute layer7.1 40270
set_option maxHeartbeats 50000000 in
def layer8OK : PLift (verify layer7.1 40270 layer8 = true) := ⟨by decide +kernel⟩
def layer9 : Output := eval% compute layer8.1 52374
set_option maxHeartbeats 50000000 in
def layer9OK : PLift (verify layer8.1 52374 layer9 = true) := ⟨by decide +kernel⟩
def layer10 : Output := eval% compute layer9.1 66062
set_option maxHeartbeats 50000000 in
def layer10OK : PLift (verify layer9.1 66062 layer10 = true) := ⟨by decide +kernel⟩
def layer11 : Output := eval% compute layer10.1 81332
set_option maxHeartbeats 50000000 in
def layer11OK : PLift (verify layer10.1 81332 layer11 = true) := ⟨by decide +kernel⟩
def layer12 : Output := eval% compute layer11.1 98186
set_option maxHeartbeats 50000000 in
def layer12OK : PLift (verify layer11.1 98186 layer12 = true) := ⟨by decide +kernel⟩
def layer13 : Output := eval% compute layer12.1 116622
set_option maxHeartbeats 50000000 in
def layer13OK : PLift (verify layer12.1 116622 layer13 = true) := ⟨by decide +kernel⟩
def layer14 : Output := eval% compute layer13.1 136640
set_option maxHeartbeats 50000000 in
def layer14OK : PLift (verify layer13.1 136640 layer14 = true) := ⟨by decide +kernel⟩
def layer15 : Output := eval% compute layer14.1 158241
set_option maxHeartbeats 50000000 in
def layer15OK : PLift (verify layer14.1 158241 layer15 = true) := ⟨by decide +kernel⟩
def layer16 : Output := eval% compute layer15.1 181423
set_option maxHeartbeats 50000000 in
def layer16OK : PLift (verify layer15.1 181423 layer16 = true) := ⟨by decide +kernel⟩
def layer17 : Output := eval% compute layer16.1 206187
set_option maxHeartbeats 50000000 in
def layer17OK : PLift (verify layer16.1 206187 layer17 = true) := ⟨by decide +kernel⟩
def layer18 : Output := eval% compute layer17.1 232533
set_option maxHeartbeats 50000000 in
def layer18OK : PLift (verify layer17.1 232533 layer18 = true) := ⟨by decide +kernel⟩
def layer19 : Output := eval% compute layer18.1 260460
set_option maxHeartbeats 50000000 in
def layer19OK : PLift (verify layer18.1 260460 layer19 = true) := ⟨by decide +kernel⟩
def layer20 : Output := eval% compute layer19.1 289969
set_option maxHeartbeats 50000000 in
def layer20OK : PLift (verify layer19.1 289969 layer20 = true) := ⟨by decide +kernel⟩
def layer21 : Output := eval% compute layer20.1 321059
set_option maxHeartbeats 50000000 in
def layer21OK : PLift (verify layer20.1 321059 layer21 = true) := ⟨by decide +kernel⟩
def layer22 : Output := eval% compute layer21.1 353730
set_option maxHeartbeats 50000000 in
def layer22OK : PLift (verify layer21.1 353730 layer22 = true) := ⟨by decide +kernel⟩
def layer23 : Output := eval% compute layer22.1 387982
set_option maxHeartbeats 50000000 in
def layer23OK : PLift (verify layer22.1 387982 layer23 = true) := ⟨by decide +kernel⟩
def layer24 : Output := eval% compute layer23.1 423815
set_option maxHeartbeats 50000000 in
def layer24OK : PLift (verify layer23.1 423815 layer24 = true) := ⟨by decide +kernel⟩
def layer25 : Output := eval% compute layer24.1 461229
set_option maxHeartbeats 50000000 in
def layer25OK : PLift (verify layer24.1 461229 layer25 = true) := ⟨by decide +kernel⟩
def layer26 : Output := eval% compute layer25.1 500225
set_option maxHeartbeats 50000000 in
def layer26OK : PLift (verify layer25.1 500225 layer26 = true) := ⟨by decide +kernel⟩
def layer27 : Output := eval% compute layer26.1 540801
set_option maxHeartbeats 50000000 in
def layer27OK : PLift (verify layer26.1 540801 layer27 = true) := ⟨by decide +kernel⟩
def layer28 : Output := eval% compute layer27.1 582957
set_option maxHeartbeats 50000000 in
def layer28OK : PLift (verify layer27.1 582957 layer28 = true) := ⟨by decide +kernel⟩
def layer29 : Output := eval% compute layer28.1 626695
set_option maxHeartbeats 50000000 in
def layer29OK : PLift (verify layer28.1 626695 layer29 = true) := ⟨by decide +kernel⟩
def layer30 : Output := eval% compute layer29.1 672014
set_option maxHeartbeats 50000000 in
def layer30OK : PLift (verify layer29.1 672014 layer30 = true) := ⟨by decide +kernel⟩
def layer31 : Output := eval% compute layer30.1 718913
set_option maxHeartbeats 50000000 in
def layer31OK : PLift (verify layer30.1 718913 layer31 = true) := ⟨by decide +kernel⟩
def layer32 : Output := eval% compute layer31.1 767392
set_option maxHeartbeats 50000000 in
def layer32OK : PLift (verify layer31.1 767392 layer32 = true) := ⟨by decide +kernel⟩
def layer33 : Output := eval% compute layer32.1 817453
set_option maxHeartbeats 50000000 in
def layer33OK : PLift (verify layer32.1 817453 layer33 = true) := ⟨by decide +kernel⟩
def layer34 : Output := eval% compute layer33.1 869094
set_option maxHeartbeats 50000000 in
def layer34OK : PLift (verify layer33.1 869094 layer34 = true) := ⟨by decide +kernel⟩
def layer35 : Output := eval% compute layer34.1 922315
set_option maxHeartbeats 50000000 in
def layer35OK : PLift (verify layer34.1 922315 layer35 = true) := ⟨by decide +kernel⟩
def layer36 : Output := eval% compute layer35.1 977117
set_option maxHeartbeats 50000000 in
def layer36OK : PLift (verify layer35.1 977117 layer36 = true) := ⟨by decide +kernel⟩
def layer37 : Output := eval% compute layer36.1 1033500
set_option maxHeartbeats 50000000 in
def layer37OK : PLift (verify layer36.1 1033500 layer37 = true) := ⟨by decide +kernel⟩
def layer38 : Output := eval% compute layer37.1 1091463
set_option maxHeartbeats 50000000 in
def layer38OK : PLift (verify layer37.1 1091463 layer38 = true) := ⟨by decide +kernel⟩
def layer39 : Output := eval% compute layer38.1 1151006
set_option maxHeartbeats 50000000 in
def layer39OK : PLift (verify layer38.1 1151006 layer39 = true) := ⟨by decide +kernel⟩
def layer40 : Output := eval% compute layer39.1 1212130
set_option maxHeartbeats 50000000 in
def layer40OK : PLift (verify layer39.1 1212130 layer40 = true) := ⟨by decide +kernel⟩
def layer41 : Output := eval% compute layer40.1 1274835
set_option maxHeartbeats 50000000 in
def layer41OK : PLift (verify layer40.1 1274835 layer41 = true) := ⟨by decide +kernel⟩
def layer42 : Output := eval% compute layer41.1 1339119
set_option maxHeartbeats 50000000 in
def layer42OK : PLift (verify layer41.1 1339119 layer42 = true) := ⟨by decide +kernel⟩
def layer43 : Output := eval% compute layer42.1 1404984
set_option maxHeartbeats 50000000 in
def layer43OK : PLift (verify layer42.1 1404984 layer43 = true) := ⟨by decide +kernel⟩
def layer44 : Output := eval% compute layer43.1 1472430
set_option maxHeartbeats 50000000 in
def layer44OK : PLift (verify layer43.1 1472430 layer44 = true) := ⟨by decide +kernel⟩
def layer45 : Output := eval% compute layer44.1 1541456
set_option maxHeartbeats 50000000 in
def layer45OK : PLift (verify layer44.1 1541456 layer45 = true) := ⟨by decide +kernel⟩
def layer46 : Output := eval% compute layer45.1 1612062
set_option maxHeartbeats 50000000 in
def layer46OK : PLift (verify layer45.1 1612062 layer46 = true) := ⟨by decide +kernel⟩
def layer47 : Output := eval% compute layer46.1 1684248
set_option maxHeartbeats 50000000 in
def layer47OK : PLift (verify layer46.1 1684248 layer47 = true) := ⟨by decide +kernel⟩
def layer48 : Output := eval% compute layer47.1 1758015
set_option maxHeartbeats 50000000 in
def layer48OK : PLift (verify layer47.1 1758015 layer48 = true) := ⟨by decide +kernel⟩
def layer49 : Output := eval% compute layer48.1 1833362
set_option maxHeartbeats 50000000 in
def layer49OK : PLift (verify layer48.1 1833362 layer49 = true) := ⟨by decide +kernel⟩
def layer50 : Output := eval% compute layer49.1 1910289
set_option maxHeartbeats 50000000 in
def layer50OK : PLift (verify layer49.1 1910289 layer50 = true) := ⟨by decide +kernel⟩
def layer51 : Output := eval% compute layer50.1 1988796
set_option maxHeartbeats 50000000 in
def layer51OK : PLift (verify layer50.1 1988796 layer51 = true) := ⟨by decide +kernel⟩
def layer52 : Output := eval% compute layer51.1 2068884
set_option maxHeartbeats 50000000 in
def layer52OK : PLift (verify layer51.1 2068884 layer52 = true) := ⟨by decide +kernel⟩
def layer53 : Output := eval% compute layer52.1 2150552
set_option maxHeartbeats 50000000 in
def layer53OK : PLift (verify layer52.1 2150552 layer53 = true) := ⟨by decide +kernel⟩
def layer54 : Output := eval% compute layer53.1 2233800
set_option maxHeartbeats 50000000 in
def layer54OK : PLift (verify layer53.1 2233800 layer54 = true) := ⟨by decide +kernel⟩
def layer55 : Output := eval% compute layer54.1 2318628
set_option maxHeartbeats 50000000 in
def layer55OK : PLift (verify layer54.1 2318628 layer55 = true) := ⟨by decide +kernel⟩
def layer56 : Output := eval% compute layer55.1 2405037
set_option maxHeartbeats 50000000 in
def layer56OK : PLift (verify layer55.1 2405037 layer56 = true) := ⟨by decide +kernel⟩
def layer57 : Output := eval% compute layer56.1 2493025
set_option maxHeartbeats 50000000 in
def layer57OK : PLift (verify layer56.1 2493025 layer57 = true) := ⟨by decide +kernel⟩
def layer58 : Output := eval% compute layer57.1 2582594
set_option maxHeartbeats 50000000 in
def layer58OK : PLift (verify layer57.1 2582594 layer58 = true) := ⟨by decide +kernel⟩
def layer59 : Output := eval% compute layer58.1 2673743
set_option maxHeartbeats 50000000 in
def layer59OK : PLift (verify layer58.1 2673743 layer59 = true) := ⟨by decide +kernel⟩
def layer60 : Output := eval% compute layer59.1 2766472
set_option maxHeartbeats 50000000 in
def layer60OK : PLift (verify layer59.1 2766472 layer60 = true) := ⟨by decide +kernel⟩
def layer61 : Output := eval% compute layer60.1 2860781
set_option maxHeartbeats 50000000 in
def layer61OK : PLift (verify layer60.1 2860781 layer61 = true) := ⟨by decide +kernel⟩
def layer62 : Output := eval% compute layer61.1 2956671
set_option maxHeartbeats 50000000 in
def layer62OK : PLift (verify layer61.1 2956671 layer62 = true) := ⟨by decide +kernel⟩
def layer63 : Output := eval% compute layer62.1 3054140
set_option maxHeartbeats 50000000 in
def layer63OK : PLift (verify layer62.1 3054140 layer63 = true) := ⟨by decide +kernel⟩
def layer64 : Output := eval% compute layer63.1 3153189
set_option maxHeartbeats 50000000 in
def layer64OK : PLift (verify layer63.1 3153189 layer64 = true) := ⟨by decide +kernel⟩
def layer65 : Output := eval% compute layer64.1 3253819
set_option maxHeartbeats 50000000 in
def layer65OK : PLift (verify layer64.1 3253819 layer65 = true) := ⟨by decide +kernel⟩
def layer66 : Output := eval% compute layer65.1 3356029
set_option maxHeartbeats 50000000 in
def layer66OK : PLift (verify layer65.1 3356029 layer66 = true) := ⟨by decide +kernel⟩
def layer67 : Output := eval% compute layer66.1 3459818
set_option maxHeartbeats 50000000 in
def layer67OK : PLift (verify layer66.1 3459818 layer67 = true) := ⟨by decide +kernel⟩
def layer68 : Output := eval% compute layer67.1 3565188
set_option maxHeartbeats 50000000 in
def layer68OK : PLift (verify layer67.1 3565188 layer68 = true) := ⟨by decide +kernel⟩
def layer69 : Output := eval% compute layer68.1 3672138
set_option maxHeartbeats 50000000 in
def layer69OK : PLift (verify layer68.1 3672138 layer69 = true) := ⟨by decide +kernel⟩
def layer70 : Output := eval% compute layer69.1 3780668
set_option maxHeartbeats 50000000 in
def layer70OK : PLift (verify layer69.1 3780668 layer70 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 40000000 in
def lastOK : PLift (unpack layer70.1 = bias) := ⟨by decide +kernel⟩
end Shards

namespace Shards

def archive : List Output := [layer1, layer2, layer3, layer4, layer5, layer6, layer7, layer8, layer9, layer10, layer11, layer12, layer13, layer14, layer15, layer16, layer17, layer18, layer19, layer20, layer21, layer22, layer23, layer24, layer25, layer26, layer27, layer28, layer29, layer30, layer31, layer32, layer33, layer34, layer35, layer36, layer37, layer38, layer39, layer40, layer41, layer42, layer43, layer44, layer45, layer46, layer47, layer48, layer49, layer50, layer51, layer52, layer53, layer54, layer55, layer56, layer57, layer58, layer59, layer60, layer61, layer62, layer63, layer64, layer65, layer66, layer67, layer68, layer69, layer70]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem assembled : certified a0 archive :=
  certified_cons (s := layer1) layer1OK.down <|
  certified_cons (s := layer2) layer2OK.down <|
  certified_cons (s := layer3) layer3OK.down <|
  certified_cons (s := layer4) layer4OK.down <|
  certified_cons (s := layer5) layer5OK.down <|
  certified_cons (s := layer6) layer6OK.down <|
  certified_cons (s := layer7) layer7OK.down <|
  certified_cons (s := layer8) layer8OK.down <|
  certified_cons (s := layer9) layer9OK.down <|
  certified_cons (s := layer10) layer10OK.down <|
  certified_cons (s := layer11) layer11OK.down <|
  certified_cons (s := layer12) layer12OK.down <|
  certified_cons (s := layer13) layer13OK.down <|
  certified_cons (s := layer14) layer14OK.down <|
  certified_cons (s := layer15) layer15OK.down <|
  certified_cons (s := layer16) layer16OK.down <|
  certified_cons (s := layer17) layer17OK.down <|
  certified_cons (s := layer18) layer18OK.down <|
  certified_cons (s := layer19) layer19OK.down <|
  certified_cons (s := layer20) layer20OK.down <|
  certified_cons (s := layer21) layer21OK.down <|
  certified_cons (s := layer22) layer22OK.down <|
  certified_cons (s := layer23) layer23OK.down <|
  certified_cons (s := layer24) layer24OK.down <|
  certified_cons (s := layer25) layer25OK.down <|
  certified_cons (s := layer26) layer26OK.down <|
  certified_cons (s := layer27) layer27OK.down <|
  certified_cons (s := layer28) layer28OK.down <|
  certified_cons (s := layer29) layer29OK.down <|
  certified_cons (s := layer30) layer30OK.down <|
  certified_cons (s := layer31) layer31OK.down <|
  certified_cons (s := layer32) layer32OK.down <|
  certified_cons (s := layer33) layer33OK.down <|
  certified_cons (s := layer34) layer34OK.down <|
  certified_cons (s := layer35) layer35OK.down <|
  certified_cons (s := layer36) layer36OK.down <|
  certified_cons (s := layer37) layer37OK.down <|
  certified_cons (s := layer38) layer38OK.down <|
  certified_cons (s := layer39) layer39OK.down <|
  certified_cons (s := layer40) layer40OK.down <|
  certified_cons (s := layer41) layer41OK.down <|
  certified_cons (s := layer42) layer42OK.down <|
  certified_cons (s := layer43) layer43OK.down <|
  certified_cons (s := layer44) layer44OK.down <|
  certified_cons (s := layer45) layer45OK.down <|
  certified_cons (s := layer46) layer46OK.down <|
  certified_cons (s := layer47) layer47OK.down <|
  certified_cons (s := layer48) layer48OK.down <|
  certified_cons (s := layer49) layer49OK.down <|
  certified_cons (s := layer50) layer50OK.down <|
  certified_cons (s := layer51) layer51OK.down <|
  certified_cons (s := layer52) layer52OK.down <|
  certified_cons (s := layer53) layer53OK.down <|
  certified_cons (s := layer54) layer54OK.down <|
  certified_cons (s := layer55) layer55OK.down <|
  certified_cons (s := layer56) layer56OK.down <|
  certified_cons (s := layer57) layer57OK.down <|
  certified_cons (s := layer58) layer58OK.down <|
  certified_cons (s := layer59) layer59OK.down <|
  certified_cons (s := layer60) layer60OK.down <|
  certified_cons (s := layer61) layer61OK.down <|
  certified_cons (s := layer62) layer62OK.down <|
  certified_cons (s := layer63) layer63OK.down <|
  certified_cons (s := layer64) layer64OK.down <|
  certified_cons (s := layer65) layer65OK.down <|
  certified_cons (s := layer66) layer66OK.down <|
  certified_cons (s := layer67) layer67OK.down <|
  certified_cons (s := layer68) layer68OK.down <|
  certified_cons (s := layer69) layer69OK.down <|
  certified_cons (s := layer70) layer70OK.down <|
  certified_end lastOK.down

-- A hint encodes the divisor in its upper bits and the table in its low bit.
-- A zero divisor field requests a Fermat check.
def hs3 : List ℕ := [7, 15, 6, 74, 7, 7, 7, 2459, 3023, 10, 13563, 7, 119, 7, 6, 95, 6, 6, 10, 6, 6, 7, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3 : PLift (scan archive 3 hs3 = true) := ⟨by decide +kernel⟩
theorem group3 : good archive 3 24 := good_scan 3 hs3 proof3.down
def hs27 : List ℕ := [34, 47, 46, 106, 7, 15, 83, 37166, 7, 7, 23, 11, 23, 10103, 6, 26, 6, 10, 15, 14, 59, 7, 106, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof27 : PLift (scan archive 27 hs27 = true) := ⟨by decide +kernel⟩
theorem group27 : good archive 27 24 := good_scan 27 hs27 proof27.down
def hs51 : List ℕ := [13814, 1, 1, 159, 35, 6, 22, 27, 7, 6, 27, 6, 23, 62, 23, 11, 10, 1, 58, 6, 11183, 38, 38, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof51 : PLift (scan archive 51 hs51 = true) := ⟨by decide +kernel⟩
theorem group51 : good archive 51 24 := good_scan 51 hs51 proof51.down
def hs75 : List ℕ := [23266, 1, 7, 22, 7, 0, 2070947, 11, 1, 383, 11, 38, 6, 7, 7, 687841398994, 15, 2458, 23, 7, 10, 6, 2275535, 22]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof75 : PLift (scan archive 75 hs75 = true) := ⟨by decide +kernel⟩
theorem group75 : good archive 75 24 := good_scan 75 hs75 proof75.down
def hs99 : List ℕ := [39, 433522, 7, 59, 75, 2654, 11, 6, 34138318, 6, 6, 215, 7, 1007, 6, 7, 7, 123, 243468314, 38, 7, 11, 563, 554]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof99 : PLift (scan archive 99 hs99 = true) := ⟨by decide +kernel⟩
theorem group99 : good archive 99 24 := good_scan 99 hs99 proof99.down
def hs123 : List ℕ := [7, 11, 542, 82, 174020867, 23, 243468314, 11, 7, 83, 2187, 119, 10, 6, 26, 11, 22, 6, 15, 7, 6, 6, 39, 226]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof123 : PLift (scan archive 123 hs123 = true) := ⟨by decide +kernel⟩
theorem group123 : good archive 123 24 := good_scan 123 hs123 proof123.down
def hs147 : List ℕ := [7, 446, 35, 95, 7, 1295, 11, 1, 6, 6, 11, 6, 7, 7, 34, 15, 152163, 10, 6, 6, 6, 158, 26, 38]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof147 : PLift (scan archive 147 hs147 = true) := ⟨by decide +kernel⟩
theorem group147 : good archive 147 24 := good_scan 147 hs147 proof147.down
def hs171 : List ℕ := [6, 33214, 24285159, 22, 7, 6, 14, 10, 6, 1, 7, 23, 7, 731895303, 6, 6, 6, 7, 11, 22, 14, 95, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof171 : PLift (scan archive 171 hs171 = true) := ⟨by decide +kernel⟩
theorem group171 : good archive 171 24 := good_scan 171 hs171 proof171.down
def hs195 : List ℕ := [542, 4358, 47, 1678, 7, 5, 7, 6, 7, 5, 14, 7, 7, 7, 587, 6, 327, 7, 7, 15, 7, 87, 178, 59]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof195 : PLift (scan archive 195 hs195 = true) := ⟨by decide +kernel⟩
theorem group195 : good archive 195 24 := good_scan 195 hs195 proof195.down
def hs219 : List ℕ := [6, 11, 1127, 383, 7, 6, 34, 6, 14, 0, 35, 22, 7, 1198, 6, 35, 22, 15, 7, 1538, 107, 6, 7, 179]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof219 : PLift (scan archive 219 hs219 = true) := ⟨by decide +kernel⟩
theorem group219 : good archive 219 24 := good_scan 219 hs219 proof219.down
def hs243 : List ℕ := [26, 95, 80338, 7, 6, 6, 542966, 3398, 23, 7, 0, 11, 11, 46, 22, 447179, 10, 2906, 327, 62, 422, 7, 7, 1174]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof243 : PLift (scan archive 243 hs243 = true) := ⟨by decide +kernel⟩
theorem group243 : good archive 243 24 := good_scan 243 hs243 proof243.down
def hs267 : List ℕ := [10, 15, 1, 334, 11, 7, 7, 2855, 38, 6, 6, 35, 587, 38, 34922055, 159, 15, 7, 334, 7, 27, 6, 26, 2604586]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof267 : PLift (scan archive 267 hs267 = true) := ⟨by decide +kernel⟩
theorem group267 : good archive 267 24 := good_scan 267 hs267 proof267.down
def hs291 : List ℕ := [39, 478, 0, 0, 326, 6, 7, 2854, 11, 7, 58, 107, 299, 7, 7, 14, 38, 82, 10, 15, 15, 7, 6, 794]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof291 : PLift (scan archive 291 hs291 = true) := ⟨by decide +kernel⟩
theorem group291 : good archive 291 24 := good_scan 291 hs291 proof291.down
def hs315 : List ℕ := [10, 6, 69459, 8843, 7, 41223563, 62, 86, 195, 38, 346, 46, 383, 6, 1, 6, 14, 14, 27, 626, 6, 14, 15, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof315 : PLift (scan archive 315 hs315 = true) := ⟨by decide +kernel⟩
theorem group315 : good archive 315 24 := good_scan 315 hs315 proof315.down
def hs339 : List ℕ := [6, 7, 35, 11, 15, 0, 6, 303, 106, 147, 11, 7, 27, 2903, 6, 4703, 7, 6, 7, 7, 1559498, 14, 11, 11699]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof339 : PLift (scan archive 339 hs339 = true) := ⟨by decide +kernel⟩
theorem group339 : good archive 339 24 := good_scan 339 hs339 proof339.down
def hs363 : List ℕ := [263, 35, 7, 6, 122, 219, 21986, 95, 7, 6, 15, 1836534941423, 3135, 46, 10, 6, 773099, 7, 0, 7, 13151074, 1, 2183, 303]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof363 : PLift (scan archive 363 hs363 = true) := ⟨by decide +kernel⟩
theorem group363 : good archive 363 24 := good_scan 363 hs363 proof363.down
def hs387 : List ℕ := [1, 279, 26, 795, 7, 11, 6, 7, 6, 14, 7, 10, 42494, 22, 59, 5375, 34922055, 6, 10, 7, 7, 7, 263, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof387 : PLift (scan archive 387 hs387 = true) := ⟨by decide +kernel⟩
theorem group387 : good archive 387 24 := good_scan 387 hs387 proof387.down
def hs411 : List ℕ := [279, 8199, 6, 46, 14, 10, 3046906, 7, 202, 7, 22, 2316722, 7, 22, 47, 450455, 6, 27, 14, 39, 6, 10, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof411 : PLift (scan archive 411 hs411 = true) := ⟨by decide +kernel⟩
theorem group411 : good archive 411 24 := good_scan 411 hs411 proof411.down
def hs435 : List ℕ := [39, 74, 6, 106, 63, 11, 34, 562, 502, 6, 7886, 315, 15, 11, 14, 6, 27311426, 53282, 7, 95, 4107, 3924083, 47, 47]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof435 : PLift (scan archive 435 hs435 = true) := ⟨by decide +kernel⟩
theorem group435 : good archive 435 24 := good_scan 435 hs435 proof435.down
def hs459 : List ℕ := [663, 11, 395, 8199, 6, 219, 263, 214, 26, 409835, 23, 3846899643, 7, 1, 227, 11, 22, 27, 58, 7, 598622, 6, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof459 : PLift (scan archive 459 hs459 = true) := ⟨by decide +kernel⟩
theorem group459 : good archive 459 24 := good_scan 459 hs459 proof459.down
def hs483 : List ℕ := [10, 503, 7, 11, 122, 107, 1, 6, 0, 11, 6, 15, 14, 6, 0, 7, 15, 6, 27, 3399, 11, 10, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof483 : PLift (scan archive 483 hs483 = true) := ⟨by decide +kernel⟩
theorem group483 : good archive 483 24 := good_scan 483 hs483 proof483.down
def hs507 : List ℕ := [11, 35, 7, 11, 1, 23, 11, 6, 59735, 122, 7, 6082, 6, 7, 7, 6, 6, 7, 2974, 359, 6, 6, 470318, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof507 : PLift (scan archive 507 hs507 = true) := ⟨by decide +kernel⟩
theorem group507 : good archive 507 24 := good_scan 507 hs507 proof507.down
def hs531 : List ℕ := [718, 214, 23, 6, 6, 202, 15, 6, 1, 7, 146, 758, 899, 18346337427, 46, 6, 11, 11, 11, 3238, 975, 0, 7, 119]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof531 : PLift (scan archive 531 hs531 = true) := ⟨by decide +kernel⟩
theorem group531 : good archive 531 24 := good_scan 531 hs531 proof531.down
def hs555 : List ℕ := [161134, 383, 23, 11, 0, 7, 7, 39, 3326, 6, 80019, 11, 6, 1307, 818, 11, 9631599, 11, 23, 7, 7, 22, 0, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof555 : PLift (scan archive 555 hs555 = true) := ⟨by decide +kernel⟩
theorem group555 : good archive 555 24 := good_scan 555 hs555 proof555.down
def hs579 : List ℕ := [6, 7, 6, 0, 15, 6, 6, 14, 143, 14, 6, 35, 14, 10, 38, 27, 6, 59, 47, 1724962, 6, 11, 11, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof579 : PLift (scan archive 579 hs579 = true) := ⟨by decide +kernel⟩
theorem group579 : good archive 579 24 := good_scan 579 hs579 proof579.down
def hs603 : List ℕ := [6, 11, 1, 159, 26, 207, 14, 409835, 6, 15, 6, 101984594, 6, 1174, 194, 11, 94, 2426, 10, 6, 75, 1, 83, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof603 : PLift (scan archive 603 hs603 = true) := ⟨by decide +kernel⟩
theorem group603 : good archive 603 24 := good_scan 603 hs603 proof603.down
def hs627 : List ℕ := [143, 10, 7, 11, 15, 34, 62, 6, 6, 7, 7, 8927, 3863, 1, 7, 19703, 1, 301814518, 27, 6, 15, 7, 46, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof627 : PLift (scan archive 627 hs627 = true) := ⟨by decide +kernel⟩
theorem group627 : good archive 627 24 := good_scan 627 hs627 proof627.down
def hs651 : List ℕ := [7, 6, 38, 32699, 14, 142, 146, 7, 7, 46, 1, 6, 22, 34, 63, 303, 395407347, 35, 6, 503, 7, 59, 6, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof651 : PLift (scan archive 651 hs651 = true) := ⟨by decide +kernel⟩
theorem group651 : good archive 651 24 := good_scan 651 hs651 proof651.down
def hs675 : List ℕ := [22, 31875, 6, 6, 6, 10, 7, 0, 623, 383450114, 46, 6, 14, 6, 179, 46, 1, 14, 6, 11, 6, 2403, 7, 87]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof675 : PLift (scan archive 675 hs675 = true) := ⟨by decide +kernel⟩
theorem group675 : good archive 675 24 := good_scan 675 hs675 proof675.down
def hs699 : List ℕ := [83, 46, 6, 23, 15, 107, 6, 6, 22, 7642, 2363, 1, 159, 6, 0, 7, 47, 6, 6, 38, 22, 47, 20078, 189375]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof699 : PLift (scan archive 699 hs699 = true) := ⟨by decide +kernel⟩
theorem group699 : good archive 699 24 := good_scan 699 hs699 proof699.down
def hs723 : List ℕ := [1294, 15, 6, 7, 6, 0, 6, 1, 6, 6, 39, 7, 6120726004330954, 14, 3845954795199, 6, 454, 38, 35, 1, 7, 10228319, 6, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof723 : PLift (scan archive 723 hs723 = true) := ⟨by decide +kernel⟩
theorem group723 : good archive 723 24 := good_scan 723 hs723 proof723.down
def hs747 : List ℕ := [10, 6, 7, 34, 7, 5354, 38, 11, 1294, 6, 6, 6, 6938, 6, 35, 887, 15, 7, 7, 6, 122, 11, 39, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof747 : PLift (scan archive 747 hs747 = true) := ⟨by decide +kernel⟩
theorem group747 : good archive 747 24 := good_scan 747 hs747 proof747.down
def hs771 : List ℕ := [14, 14, 6, 6, 6, 7, 15, 14, 10, 382, 6, 59, 1547, 6, 6, 14, 0, 147, 38, 6, 1, 7, 279, 74]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof771 : PLift (scan archive 771 hs771 = true) := ⟨by decide +kernel⟩
theorem group771 : good archive 771 24 := good_scan 771 hs771 proof771.down
def hs795 : List ℕ := [1174, 1740095, 23, 7, 141588675, 23, 1, 15, 6, 10, 23846, 8006, 30435, 6, 7, 39, 179, 2583, 6, 1814366, 6, 4667, 7, 27]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof795 : PLift (scan archive 795 hs795 = true) := ⟨by decide +kernel⟩
theorem group795 : good archive 795 24 := good_scan 795 hs795 proof795.down
def hs819 : List ℕ := [15, 6, 7, 23, 6, 10, 27311426, 26, 46454, 14, 15, 6, 12034187, 15, 14, 22, 1814, 10, 6, 46, 39, 10, 13714, 59]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof819 : PLift (scan archive 819 hs819 = true) := ⟨by decide +kernel⟩
theorem group819 : good archive 819 24 := good_scan 819 hs819 proof819.down
def hs843 : List ℕ := [7, 14, 11, 6, 11, 39, 7, 6, 0, 23, 46, 15, 1, 10, 756458, 9626, 14, 39, 7, 4679, 15, 206, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof843 : PLift (scan archive 843 hs843 = true) := ⟨by decide +kernel⟩
theorem group843 : good archive 843 24 := good_scan 843 hs843 proof843.down
def hs867 : List ℕ := [7, 1, 27, 11, 6, 39, 7, 10378, 14, 86, 53367, 619545256095, 10, 146, 15, 7, 11, 6, 146, 6, 7, 7, 143, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof867 : PLift (scan archive 867 hs867 = true) := ⟨by decide +kernel⟩
theorem group867 : good archive 867 24 := good_scan 867 hs867 proof867.down
def hs891 : List ℕ := [57578, 7, 167, 10, 62, 27, 7, 10, 6, 22, 6, 7, 75, 14, 1203, 23, 7, 10, 15, 6, 7, 6, 6, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof891 : PLift (scan archive 891 hs891 = true) := ⟨by decide +kernel⟩
theorem group891 : good archive 891 24 := good_scan 891 hs891 proof891.down
def hs915 : List ℕ := [7, 15, 6, 39, 14, 298, 39, 7, 6, 15, 383450114, 502, 6, 6, 7, 819, 6, 6, 1, 6, 567, 92943, 40322, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof915 : PLift (scan archive 915 hs915 = true) := ⟨by decide +kernel⟩
theorem group915 : good archive 915 24 := good_scan 915 hs915 proof915.down
def hs939 : List ℕ := [447, 64166, 18419, 6, 7, 39, 6, 1203, 3850348875, 74, 7, 1, 47, 203, 10, 95, 7, 567, 6, 27, 7, 58, 6, 46]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof939 : PLift (scan archive 939 hs939 = true) := ⟨by decide +kernel⟩
theorem group939 : good archive 939 24 := good_scan 939 hs939 proof939.down
def hs963 : List ℕ := [14, 268354, 63, 15, 11, 7347, 7, 159, 22, 14, 11, 6, 6, 7, 398, 47, 75, 7, 35, 26, 39, 23, 0, 94]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof963 : PLift (scan archive 963 hs963 = true) := ⟨by decide +kernel⟩
theorem group963 : good archive 963 24 := good_scan 963 hs963 proof963.down
def hs987 : List ℕ := [6, 7, 74, 111346, 15, 779, 7, 14, 1, 2186, 122, 147, 1, 23, 164889202, 7, 87, 999, 211511918, 508523679418, 6, 7, 1203, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof987 : PLift (scan archive 987 hs987 = true) := ⟨by decide +kernel⟩
theorem group987 : good archive 987 24 := good_scan 987 hs987 proof987.down
def hs1011 : List ℕ := [6, 23, 166, 9358, 166, 16595, 6, 1, 22, 1, 63, 222360938, 7, 6, 254, 1, 13725095, 6, 46, 10, 35, 10, 7, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1011 : PLift (scan archive 1011 hs1011 = true) := ⟨by decide +kernel⟩
theorem group1011 : good archive 1011 24 := good_scan 1011 hs1011 proof1011.down
def hs1035 : List ℕ := [7, 15, 6, 31499, 503, 203, 10, 14, 1, 9447, 159, 7, 14, 35, 6, 6, 47, 22, 23, 74, 18555, 7, 10, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1035 : PLift (scan archive 1035 hs1035 = true) := ⟨by decide +kernel⟩
theorem group1035 : good archive 1035 24 := good_scan 1035 hs1035 proof1035.down
def hs1059 : List ℕ := [27, 10, 0, 6, 279, 30467, 34, 363575, 183243, 8325938, 10, 7, 3845954795199, 20687, 6, 10, 23, 4, 86, 6, 7, 23, 1727, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1059 : PLift (scan archive 1059 hs1059 = true) := ⟨by decide +kernel⟩
theorem group1059 : good archive 1059 24 := good_scan 1059 hs1059 proof1059.down
def hs1083 : List ℕ := [1006, 7, 15, 1322, 27, 22, 226, 6, 106, 1858, 65999, 6, 7, 10, 3975, 7, 74, 10, 6, 23, 95, 147, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1083 : PLift (scan archive 1083 hs1083 = true) := ⟨by decide +kernel⟩
theorem group1083 : good archive 1083 24 := good_scan 1083 hs1083 proof1083.down
def hs1107 : List ℕ := [7, 6, 0, 10, 7, 10, 7, 34, 2986, 7, 6, 899, 6, 6, 47, 27, 7, 1139, 6, 15, 25834, 10, 7, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1107 : PLift (scan archive 1107 hs1107 = true) := ⟨by decide +kernel⟩
theorem group1107 : good archive 1107 24 := good_scan 1107 hs1107 proof1107.down
def hs1131 : List ℕ := [14, 83, 11, 11, 0, 998, 7, 10, 15, 83, 7, 2986, 6, 7, 31283, 39, 7, 15, 22, 7, 147, 7, 134, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1131 : PLift (scan archive 1131 hs1131 = true) := ⟨by decide +kernel⟩
theorem group1131 : good archive 1131 24 := good_scan 1131 hs1131 proof1131.down
def hs1155 : List ℕ := [7, 7, 1934, 39, 359, 7, 10, 14, 7, 0, 4411479239723, 795, 34, 7, 10, 63, 7, 119, 26, 23, 6, 14, 6, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1155 : PLift (scan archive 1155 hs1155 = true) := ⟨by decide +kernel⟩
theorem group1155 : good archive 1155 24 := good_scan 1155 hs1155 proof1155.down
def hs1179 : List ℕ := [6, 6, 10, 27, 74, 3993262094, 6, 59, 623, 22, 27, 6, 314495, 59, 14, 30467, 7, 14, 26, 10, 75, 6, 1, 62]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1179 : PLift (scan archive 1179 hs1179 = true) := ⟨by decide +kernel⟩
theorem group1179 : good archive 1179 24 := good_scan 1179 hs1179 proof1179.down
def hs1203 : List ℕ := [7, 7, 7, 7, 142, 158, 10, 11, 22, 6, 6334, 6, 6, 27, 118191562, 6, 23, 15, 6, 11, 27, 7, 299, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1203 : PLift (scan archive 1203 hs1203 = true) := ⟨by decide +kernel⟩
theorem group1203 : good archive 1203 24 := good_scan 1203 hs1203 proof1203.down
def hs1227 : List ℕ := [46, 19286, 6, 23, 2207, 0, 6, 10, 26, 6, 6, 86, 6, 7, 26, 3566, 7, 7, 178, 27, 6, 7, 1, 58]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1227 : PLift (scan archive 1227 hs1227 = true) := ⟨by decide +kernel⟩
theorem group1227 : good archive 1227 24 := good_scan 1227 hs1227 proof1227.down
def hs1251 : List ℕ := [10, 0, 15, 1419, 38, 1439, 1036307, 222360938, 10, 83, 7, 10, 7, 842, 10, 18555, 1, 15, 22, 27, 26, 6, 23, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1251 : PLift (scan archive 1251 hs1251 = true) := ⟨by decide +kernel⟩
theorem group1251 : good archive 1251 24 := good_scan 1251 hs1251 proof1251.down
def hs1275 : List ℕ := [6, 580054, 11, 14, 7, 7, 142, 10, 7, 1, 7, 6, 7, 46, 26, 4779, 7, 4546, 27, 6, 23, 10, 7466, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1275 : PLift (scan archive 1275 hs1275 = true) := ⟨by decide +kernel⟩
theorem group1275 : good archive 1275 24 := good_scan 1275 hs1275 proof1275.down
def hs1299 : List ℕ := [7, 7, 0, 454, 7, 23, 6, 394, 6, 6, 0, 299, 15, 7, 302, 7, 0, 467, 10, 23, 6, 6, 30467, 167755418]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1299 : PLift (scan archive 1299 hs1299 = true) := ⟨by decide +kernel⟩
theorem group1299 : good archive 1299 24 := good_scan 1299 hs1299 proof1299.down
def hs1323 : List ℕ := [7, 4, 7, 359, 299, 15, 447086, 6, 143, 27, 6, 158, 11, 47, 7, 39, 7, 15, 7, 6, 7, 587, 11, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1323 : PLift (scan archive 1323 hs1323 = true) := ⟨by decide +kernel⟩
theorem group1323 : good archive 1323 24 := good_scan 1323 hs1323 proof1323.down
def hs1347 : List ℕ := [46, 93335487787946, 7, 179, 14, 7, 4835, 7, 46, 6, 39, 34, 23, 14, 6, 3779, 39, 7, 6, 22, 46, 7, 2999, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1347 : PLift (scan archive 1347 hs1347 = true) := ⟨by decide +kernel⟩
theorem group1347 : good archive 1347 24 := good_scan 1347 hs1347 proof1347.down
def hs1371 : List ℕ := [7, 11, 0, 14, 6, 11, 7, 7, 7, 14, 0, 14, 195, 6, 7, 82, 10, 39, 83, 38, 86963, 119, 327579, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1371 : PLift (scan archive 1371 hs1371 = true) := ⟨by decide +kernel⟩
theorem group1371 : good archive 1371 24 := good_scan 1371 hs1371 proof1371.down
def hs1395 : List ℕ := [1, 87, 7, 87, 11, 15, 1, 7, 7, 24902, 3394, 26, 27, 6, 6, 539, 23, 1186, 39, 6, 15, 6, 1418, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1395 : PLift (scan archive 1395 hs1395 = true) := ⟨by decide +kernel⟩
theorem group1395 : good archive 1395 24 := good_scan 1395 hs1395 proof1395.down
def hs1419 : List ℕ := [299, 6, 46, 7, 23, 10, 14, 11, 106, 164889202, 7, 6, 7, 14, 7, 0, 304463, 10, 923, 23, 15, 38, 6, 55307]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1419 : PLift (scan archive 1419 hs1419 = true) := ⟨by decide +kernel⟩
theorem group1419 : good archive 1419 24 := good_scan 1419 hs1419 proof1419.down
def hs1443 : List ℕ := [8027, 14, 2245359, 22, 26, 7, 8006, 23, 106, 7, 7, 14, 1478, 11, 6, 7, 10, 94, 7, 6, 0, 147, 7, 27]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1443 : PLift (scan archive 1443 hs1443 = true) := ⟨by decide +kernel⟩
theorem group1443 : good archive 1443 24 := good_scan 1443 hs1443 proof1443.down
def hs1467 : List ℕ := [35, 10, 2799, 3394, 7, 14, 22, 23, 6, 8027, 6, 1, 7, 15, 38, 27, 10, 39, 7, 6, 15, 22, 0, 2986]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1467 : PLift (scan archive 1467 hs1467 = true) := ⟨by decide +kernel⟩
theorem group1467 : good archive 1467 24 := good_scan 1467 hs1467 proof1467.down
def hs1491 : List ℕ := [10, 35, 15, 139114, 10, 7, 39322, 11, 4995447, 22, 1, 47, 2800186, 195, 74, 107204067, 46, 828089569478, 14, 74, 58, 1538, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1491 : PLift (scan archive 1491 hs1491 = true) := ⟨by decide +kernel⟩
theorem group1491 : good archive 1491 24 := good_scan 1491 hs1491 proof1491.down
def hs1515 : List ℕ := [7, 15, 23, 15, 10, 10, 11, 7, 6, 10, 7, 1018, 6, 27, 23, 10, 7, 0, 34, 167, 7, 47, 10, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1515 : PLift (scan archive 1515 hs1515 = true) := ⟨by decide +kernel⟩
theorem group1515 : good archive 1515 24 := good_scan 1515 hs1515 proof1515.down
def hs1539 : List ℕ := [38, 503, 244688266, 10155, 203, 11, 0, 11, 15, 23, 47, 15, 2607, 107204067, 35, 94, 46, 14, 6, 34, 6, 1478, 7, 215]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1539 : PLift (scan archive 1539 hs1539 = true) := ⟨by decide +kernel⟩
theorem group1539 : good archive 1539 24 := good_scan 1539 hs1539 proof1539.down
def hs1563 : List ℕ := [1100429678, 278, 779, 87, 6, 63, 15, 6, 142, 10, 30467, 7, 1, 10, 23, 1, 6, 35, 142, 39, 275, 27, 118, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1563 : PLift (scan archive 1563 hs1563 = true) := ⟨by decide +kernel⟩
theorem group1563 : good archive 1563 24 := good_scan 1563 hs1563 proof1563.down
def hs1587 : List ℕ := [7, 24902, 23, 7, 7, 23, 6, 75, 2327, 86, 194, 11, 38, 14, 7, 22, 11, 11, 6, 11, 11, 94, 7, 3398]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1587 : PLift (scan archive 1587 hs1587 = true) := ⟨by decide +kernel⟩
theorem group1587 : good archive 1587 24 := good_scan 1587 hs1587 proof1587.down
def hs1611 : List ℕ := [10, 38, 6, 14, 87, 1, 10, 35, 27, 7, 62, 7, 2800186, 255, 11, 194, 10, 11, 39, 14, 262, 1, 47, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1611 : PLift (scan archive 1611 hs1611 = true) := ⟨by decide +kernel⟩
theorem group1611 : good archive 1611 24 := good_scan 1611 hs1611 proof1611.down
def hs1635 : List ℕ := [6, 553258, 39, 3386, 23, 1115, 9035, 123, 39, 194, 10, 7, 158, 7, 586, 6, 14, 32206, 0, 7, 7275, 27, 6, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1635 : PLift (scan archive 1635 hs1635 = true) := ⟨by decide +kernel⟩
theorem group1635 : good archive 1635 24 := good_scan 1635 hs1635 proof1635.down
def hs1659 : List ℕ := [34, 22, 10, 1, 206, 7, 22, 446, 10, 14, 6, 1, 11, 22, 15, 75, 7, 11, 1718, 6, 7, 11, 10, 22]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1659 : PLift (scan archive 1659 hs1659 = true) := ⟨by decide +kernel⟩
theorem group1659 : good archive 1659 24 := good_scan 1659 hs1659 proof1659.down
def hs1683 : List ℕ := [3465241679, 10, 22, 6, 6, 10, 7, 15, 7, 795, 6, 7, 1, 10, 383, 23, 59, 46, 7, 27, 59, 35, 14, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1683 : PLift (scan archive 1683 hs1683 = true) := ⟨by decide +kernel⟩
theorem group1683 : good archive 1683 24 := good_scan 1683 hs1683 proof1683.down
def hs1707 : List ℕ := [1139, 7, 107, 108167, 14, 2602, 38, 6, 7, 7, 10, 772342443151858, 7, 142, 7, 10, 11, 59, 1, 6, 3086339, 454, 6, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1707 : PLift (scan archive 1707 hs1707 = true) := ⟨by decide +kernel⟩
theorem group1707 : good archive 1707 24 := good_scan 1707 hs1707 proof1707.down
def hs1731 : List ℕ := [7, 7, 6, 47, 7, 7, 7, 119, 47, 7, 7, 6, 15, 1955, 7478, 11, 1, 7, 7, 1, 7, 142, 15, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1731 : PLift (scan archive 1731 hs1731 = true) := ⟨by decide +kernel⟩
theorem group1731 : good archive 1731 24 := good_scan 1731 hs1731 proof1731.down
def hs1755 : List ℕ := [10, 7, 7, 7, 7, 1, 7, 11, 38, 142, 7, 35, 7, 74, 0, 1, 46, 1, 47, 13274, 6, 0, 41962, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1755 : PLift (scan archive 1755 hs1755 = true) := ⟨by decide +kernel⟩
theorem group1755 : good archive 1755 24 := good_scan 1755 hs1755 proof1755.down
def hs1779 : List ℕ := [6, 10, 38, 6, 39, 7, 11, 7, 14, 11, 7, 11, 27, 22, 7, 7, 10, 595031747, 6, 6, 7, 638867, 295235, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1779 : PLift (scan archive 1779 hs1779 = true) := ⟨by decide +kernel⟩
theorem group1779 : good archive 1779 24 := good_scan 1779 hs1779 proof1779.down
def hs1803 : List ℕ := [6, 6, 7, 6, 34, 1, 7, 7, 11, 15, 15, 39, 146, 6, 11, 147, 6, 8027, 194, 27, 6, 6, 22, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1803 : PLift (scan archive 1803 hs1803 = true) := ⟨by decide +kernel⟩
theorem group1803 : good archive 1803 24 := good_scan 1803 hs1803 proof1803.down
def hs1827 : List ℕ := [22, 6, 7, 27, 74, 1439, 0, 2607, 7, 315, 59, 2587899, 14, 146, 6, 8199, 1, 15, 10, 6, 167, 6, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1827 : PLift (scan archive 1827 hs1827 = true) := ⟨by decide +kernel⟩
theorem group1827 : good archive 1827 24 := good_scan 1827 hs1827 proof1827.down
def hs1851 : List ℕ := [59, 7, 15, 6, 447, 4, 7, 7, 11, 638867, 7, 7, 146, 6, 14, 10, 1642, 15, 15, 7, 23, 27, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1851 : PLift (scan archive 1851 hs1851 = true) := ⟨by decide +kernel⟩
theorem group1851 : good archive 1851 24 := good_scan 1851 hs1851 proof1851.down
def hs1875 : List ℕ := [1, 11, 1859, 22, 39, 35, 82, 10, 26, 1, 3281896499, 7, 935, 7, 158, 527067, 6, 46, 7, 6, 6, 7, 194, 22]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1875 : PLift (scan archive 1875 hs1875 = true) := ⟨by decide +kernel⟩
theorem group1875 : good archive 1875 24 := good_scan 1875 hs1875 proof1875.down
def hs1899 : List ℕ := [7, 122, 6, 75, 455, 94, 7, 1726, 6, 0, 23, 74, 7, 6, 15, 998, 27359, 1007, 94, 1515, 7, 842, 11, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1899 : PLift (scan archive 1899 hs1899 = true) := ⟨by decide +kernel⟩
theorem group1899 : good archive 1899 24 := good_scan 1899 hs1899 proof1899.down
def hs1923 : List ℕ := [6, 6, 2343, 159, 7, 6, 11, 842, 106, 27, 23, 7, 6, 11, 14, 0, 78227, 7, 298, 62, 27, 7, 82, 0]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1923 : PLift (scan archive 1923 hs1923 = true) := ⟨by decide +kernel⟩
theorem group1923 : good archive 1923 24 := good_scan 1923 hs1923 proof1923.down
def hs1947 : List ℕ := [23, 15, 167, 38, 11, 2192726, 6, 7, 7275, 6, 9664546, 1, 1306, 142, 2273734487, 10, 7, 14, 41255, 1, 7, 6, 1, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1947 : PLift (scan archive 1947 hs1947 = true) := ⟨by decide +kernel⟩
theorem group1947 : good archive 1947 24 := good_scan 1947 hs1947 proof1947.down
def hs1971 : List ℕ := [7, 59, 10, 39, 86, 767, 6, 383, 107, 82, 6, 82, 46, 7, 7, 6, 62, 11, 15, 35, 8796434, 7, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1971 : PLift (scan archive 1971 hs1971 = true) := ⟨by decide +kernel⟩
theorem group1971 : good archive 1971 24 := good_scan 1971 hs1971 proof1971.down
def hs1995 : List ℕ := [23, 6, 7586, 982, 1502, 6, 14, 244951298, 7, 6, 26, 15, 382, 48274, 35, 1, 27, 6, 14, 134, 6, 14, 38, 39]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1995 : PLift (scan archive 1995 hs1995 = true) := ⟨by decide +kernel⟩
theorem group1995 : good archive 1995 24 := good_scan 1995 hs1995 proof1995.down
def hs2019 : List ℕ := [14, 26, 7, 1, 14, 7, 1007, 2446, 22, 94, 26, 6, 6, 6, 0, 0, 422, 7, 1294, 62, 1, 75, 7, 626]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2019 : PLift (scan archive 2019 hs2019 = true) := ⟨by decide +kernel⟩
theorem group2019 : good archive 2019 24 := good_scan 2019 hs2019 proof2019.down
def hs2043 : List ℕ := [14, 122, 7, 7, 14, 7, 10, 142, 7, 83, 6, 1707, 22, 7, 1810827, 29006, 7, 6, 11, 11, 1, 1, 622, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2043 : PLift (scan archive 2043 hs2043 = true) := ⟨by decide +kernel⟩
theorem group2043 : good archive 2043 24 := good_scan 2043 hs2043 proof2043.down
def hs2067 : List ℕ := [6, 58, 7, 30467, 6, 4721381138798615, 23378, 35, 34, 5007, 7, 86, 4078, 7, 7, 74, 15, 2762, 39, 721539, 7, 6, 1139, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2067 : PLift (scan archive 2067 hs2067 = true) := ⟨by decide +kernel⟩
theorem group2067 : good archive 2067 24 := good_scan 2067 hs2067 proof2067.down
def hs2091 : List ℕ := [6814, 6, 6, 86, 15, 1, 7, 2836047, 42326, 39, 803568995, 1864415, 7, 587, 23, 7, 6, 6, 14, 10, 94187, 3862, 6, 512783]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2091 : PLift (scan archive 2091 hs2091 = true) := ⟨by decide +kernel⟩
theorem group2091 : good archive 2091 24 := good_scan 2091 hs2091 proof2091.down
def hs2115 : List ℕ := [422, 159, 15, 7, 15207818, 207454034, 11, 6, 15, 41576026, 27, 7, 0, 6, 6, 7, 26, 6, 178, 10, 147, 27, 1283, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2115 : PLift (scan archive 2115 hs2115 = true) := ⟨by decide +kernel⟩
theorem group2115 : good archive 2115 24 := good_scan 2115 hs2115 proof2115.down
def hs2139 : List ℕ := [6, 11, 7, 6, 83, 7, 15, 10, 6, 6, 6, 6, 75, 6, 6, 15, 27, 1175, 0, 1068946, 1164145789004578, 1, 731200475, 2903]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2139 : PLift (scan archive 2139 hs2139 = true) := ⟨by decide +kernel⟩
theorem group2139 : good archive 2139 24 := good_scan 2139 hs2139 proof2139.down
def hs2163 : List ℕ := [23, 0, 22, 23, 7, 23, 6, 6, 6, 95, 7, 14, 2327, 147, 15, 27, 23, 3759, 18591598, 194, 24503, 0, 581423422, 819]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2163 : PLift (scan archive 2163 hs2163 = true) := ⟨by decide +kernel⟩
theorem group2163 : good archive 2163 24 := good_scan 2163 hs2163 proof2163.down
def hs2187 : List ℕ := [0, 95, 62, 27359, 6, 42626, 7, 11, 7, 1762, 459, 6, 159, 195, 7, 14, 7, 7, 60267, 1, 6, 7, 119, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2187 : PLift (scan archive 2187 hs2187 = true) := ⟨by decide +kernel⟩
theorem group2187 : good archive 2187 24 := good_scan 2187 hs2187 proof2187.down
def hs2211 : List ℕ := [7, 2013502, 6, 7, 6, 143, 11, 14, 7, 7, 6, 7, 22, 7, 23, 6, 7, 7, 3219, 194, 7, 84926, 207454034, 10703]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2211 : PLift (scan archive 2211 hs2211 = true) := ⟨by decide +kernel⟩
theorem group2211 : good archive 2211 24 := good_scan 2211 hs2211 proof2211.down
def hs2235 : List ℕ := [4, 38, 27, 0, 82, 0, 7, 383, 75, 22, 11, 7, 6, 35, 11, 4585739, 47, 6, 14, 86, 15, 1, 1502, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2235 : PLift (scan archive 2235 hs2235 = true) := ⟨by decide +kernel⟩
theorem group2235 : good archive 2235 24 := good_scan 2235 hs2235 proof2235.down
def hs2259 : List ℕ := [7, 6, 6, 23, 7, 14, 11, 7, 10, 515, 6, 23, 6, 107, 6, 898, 22, 10, 7, 62, 11, 58, 3098, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2259 : PLift (scan archive 2259 hs2259 = true) := ⟨by decide +kernel⟩
theorem group2259 : good archive 2259 24 := good_scan 2259 hs2259 proof2259.down
def hs2283 : List ℕ := [46, 11, 23, 6, 263, 7, 7, 167, 7, 437798614882, 0, 399, 22, 107204067, 7, 14, 14, 7, 14, 7, 635, 6, 10, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2283 : PLift (scan archive 2283 hs2283 = true) := ⟨by decide +kernel⟩
theorem group2283 : good archive 2283 24 := good_scan 2283 hs2283 proof2283.down
def hs2307 : List ℕ := [143, 7, 159, 15, 39, 7, 38, 7, 0, 38, 6459, 7, 1, 62, 39, 17846, 122, 47, 4865087, 7, 7, 22, 7, 47]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2307 : PLift (scan archive 2307 hs2307 = true) := ⟨by decide +kernel⟩
theorem group2307 : good archive 2307 24 := good_scan 2307 hs2307 proof2307.down
def hs2331 : List ℕ := [58, 27, 27, 6, 6, 35, 15, 38, 23, 38, 11, 347, 75, 0, 122, 7, 6, 7, 47986, 59, 2595, 147, 1419, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2331 : PLift (scan archive 2331 hs2331 = true) := ⟨by decide +kernel⟩
theorem group2331 : good archive 2331 24 := good_scan 2331 hs2331 proof2331.down
def hs2355 : List ℕ := [779, 58, 10, 7, 6, 190858, 0, 34, 10, 346, 580054, 7, 7, 7, 11, 7, 1, 6, 7, 7, 1, 6, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2355 : PLift (scan archive 2355 hs2355 = true) := ⟨by decide +kernel⟩
theorem group2355 : good archive 2355 24 := good_scan 2355 hs2355 proof2355.down
def hs2379 : List ℕ := [7, 1, 8240006, 0, 11, 6, 779, 6, 7, 1810827, 6, 2038, 27, 23, 10, 7, 5135758, 146, 15, 7, 7, 422, 424342287, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2379 : PLift (scan archive 2379 hs2379 = true) := ⟨by decide +kernel⟩
theorem group2379 : good archive 2379 24 := good_scan 2379 hs2379 proof2379.down
def hs2403 : List ℕ := [7, 7, 75, 1, 63, 6, 38, 35, 123, 6, 178, 6, 554, 7, 3779, 15, 275, 59, 27, 6, 6, 11735, 35, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2403 : PLift (scan archive 2403 hs2403 = true) := ⟨by decide +kernel⟩
theorem group2403 : good archive 2403 24 := good_scan 2403 hs2403 proof2403.down
def hs2427 : List ℕ := [15, 6, 22, 454, 6, 7, 11, 35, 58, 914678, 190858, 22, 0, 35, 26, 47, 7, 23, 22, 9459, 227, 7, 1, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2427 : PLift (scan archive 2427 hs2427 = true) := ⟨by decide +kernel⟩
theorem group2427 : good archive 2427 24 := good_scan 2427 hs2427 proof2427.down
def hs2451 : List ℕ := [95, 7, 14, 15, 7, 64185434, 39, 7, 1, 7, 7, 23, 6, 1502, 6814, 23, 106, 6, 7, 359, 7, 10, 14, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2451 : PLift (scan archive 2451 hs2451 = true) := ⟨by decide +kernel⟩
theorem group2451 : good archive 2451 24 := good_scan 2451 hs2451 proof2451.down
def hs2475 : List ℕ := [23, 26, 6, 47, 6, 278, 14, 7, 15, 5415, 10, 7674998, 11, 7, 7, 58, 26, 302, 15, 7, 39, 23, 2075787, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2475 : PLift (scan archive 2475 hs2475 = true) := ⟨by decide +kernel⟩
theorem group2475 : good archive 2475 24 := good_scan 2475 hs2475 proof2475.down
def hs2499 : List ℕ := [46, 107204067, 7779, 6, 1916975, 6, 15, 6, 0, 38, 10, 7, 39, 27, 26, 778, 7, 15, 23, 22, 11, 14, 15, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2499 : PLift (scan archive 2499 hs2499 = true) := ⟨by decide +kernel⟩
theorem group2499 : good archive 2499 24 := good_scan 2499 hs2499 proof2499.down
def hs2523 : List ℕ := [190858, 15, 866, 7, 7, 195, 7, 14, 7, 1, 10, 10, 30986, 5330998, 94, 23, 7, 998, 7, 10, 6, 482, 262, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2523 : PLift (scan archive 2523 hs2523 = true) := ⟨by decide +kernel⟩
theorem group2523 : good archive 2523 24 := good_scan 2523 hs2523 proof2523.down
def hs2547 : List ℕ := [15, 10, 83, 35, 34, 7, 27, 6, 7, 11, 6, 11603, 915, 6, 7, 34, 275, 1334135782763, 15, 695, 7, 12347, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2547 : PLift (scan archive 2547 hs2547 = true) := ⟨by decide +kernel⟩
theorem group2547 : good archive 2547 24 := good_scan 2547 hs2547 proof2547.down
def hs2571 : List ℕ := [122, 7, 2566, 6, 26518755, 1, 35, 6, 7, 14, 7, 6, 11, 6, 6, 7, 0, 7, 11, 7, 1, 32507, 1, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2571 : PLift (scan archive 2571 hs2571 = true) := ⟨by decide +kernel⟩
theorem group2571 : good archive 2571 24 := good_scan 2571 hs2571 proof2571.down
def hs2595 : List ℕ := [47, 1438, 818, 7, 4619, 27, 15, 7, 1, 11, 7, 7, 538, 47, 0, 1859, 6, 345083, 7, 117814, 58, 11, 46, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2595 : PLift (scan archive 2595 hs2595 = true) := ⟨by decide +kernel⟩
theorem group2595 : good archive 2595 24 := good_scan 2595 hs2595 proof2595.down
def hs2619 : List ℕ := [6, 7, 123, 1788876912623, 1810827, 7, 6, 6, 7, 195, 11, 7, 0, 458, 7, 359, 6, 26, 6, 34, 0, 10, 23, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2619 : PLift (scan archive 2619 hs2619 = true) := ⟨by decide +kernel⟩
theorem group2619 : good archive 2619 24 := good_scan 2619 hs2619 proof2619.down
def hs2643 : List ℕ := [22, 7, 14, 34, 7, 59, 14, 7, 7, 934, 254, 9599, 7, 26, 7, 195, 159, 11, 1, 818, 1233047, 14, 47, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2643 : PLift (scan archive 2643 hs2643 = true) := ⟨by decide +kernel⟩
theorem group2643 : good archive 2643 24 := good_scan 2643 hs2643 proof2643.down
def hs2667 : List ℕ := [278, 1810827, 29794, 39, 27, 6, 75, 32206, 11, 6, 11, 0, 1, 46, 7, 7, 7, 23, 14, 7, 7, 7, 58, 39]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2667 : PLift (scan archive 2667 hs2667 = true) := ⟨by decide +kernel⟩
theorem group2667 : good archive 2667 24 := good_scan 2667 hs2667 proof2667.down
def hs2691 : List ℕ := [7, 27, 27, 7, 10, 0, 7, 135, 14, 34, 27, 7, 31287, 7, 23, 195, 15, 359, 14, 11, 55803, 7, 14, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2691 : PLift (scan archive 2691 hs2691 = true) := ⟨by decide +kernel⟩
theorem group2691 : good archive 2691 24 := good_scan 2691 hs2691 proof2691.down
def hs2715 : List ℕ := [46, 6, 7, 998, 47, 7, 14319, 6, 10, 20059342, 6, 27, 23, 11, 179, 3386, 6, 10, 14, 7, 6, 23, 6, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2715 : PLift (scan archive 2715 hs2715 = true) := ⟨by decide +kernel⟩
theorem group2715 : good archive 2715 24 := good_scan 2715 hs2715 proof2715.down
def hs2739 : List ℕ := [7, 6, 6, 7, 38, 10, 10, 1234341335, 7, 22350555, 62, 218, 1, 0, 1523, 22, 22, 130787, 7, 0, 6, 7275, 6, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2739 : PLift (scan archive 2739 hs2739 = true) := ⟨by decide +kernel⟩
theorem group2739 : good archive 2739 24 := good_scan 2739 hs2739 proof2739.down
def hs2763 : List ℕ := [298, 7, 7, 1875, 11, 7, 1, 7, 14, 9662, 7, 47, 10, 10, 11, 27, 10, 6, 2554228619, 23, 15, 23, 25966, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2763 : PLift (scan archive 2763 hs2763 = true) := ⟨by decide +kernel⟩
theorem group2763 : good archive 2763 24 := good_scan 2763 hs2763 proof2763.down
def hs2787 : List ℕ := [10, 7, 7, 7, 38, 75, 58, 23, 10215, 15, 15, 11, 7, 1139, 95, 34761737619, 4918, 106, 1139, 7, 7, 82, 10, 39]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2787 : PLift (scan archive 2787 hs2787 = true) := ⟨by decide +kernel⟩
theorem group2787 : good archive 2787 24 := good_scan 2787 hs2787 proof2787.down
def hs2811 : List ℕ := [35, 6, 6, 10, 6, 11, 10, 35, 35, 3465241679, 11, 1334135782763, 27, 7, 22, 15, 6, 7, 0, 3087, 118, 458, 10, 0]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2811 : PLift (scan archive 2811 hs2811 = true) := ⟨by decide +kernel⟩
theorem group2811 : good archive 2811 24 := good_scan 2811 hs2811 proof2811.down
def hs2835 : List ℕ := [8027, 7, 159, 1042, 7, 7, 38, 14, 83, 11, 28862, 7, 7, 35, 6, 22, 10, 759, 23, 2406387, 11, 7, 11, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2835 : PLift (scan archive 2835 hs2835 = true) := ⟨by decide +kernel⟩
theorem group2835 : good archive 2835 24 := good_scan 2835 hs2835 proof2835.down
def hs2859 : List ℕ := [2043, 107, 34, 1973184586, 27, 11, 6, 7, 1, 7, 22, 11, 15, 467, 7, 11, 10, 7, 2157905242, 14, 87, 1466, 279, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2859 : PLift (scan archive 2859 hs2859 = true) := ⟨by decide +kernel⟩
theorem group2859 : good archive 2859 24 := good_scan 2859 hs2859 proof2859.down
def hs2883 : List ℕ := [8872046, 6, 15, 6, 47, 7, 7, 7, 7119, 7, 1306, 14, 147, 145954, 7, 6, 47, 3107, 23, 7, 1650013655, 7, 39, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2883 : PLift (scan archive 2883 hs2883 = true) := ⟨by decide +kernel⟩
theorem group2883 : good archive 2883 24 := good_scan 2883 hs2883 proof2883.down
def hs2907 : List ℕ := [7, 15, 6, 67787, 23, 7, 14, 7, 11, 46, 35, 166, 627, 7, 7, 279, 39, 15, 6, 7, 26, 7, 7, 82]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2907 : PLift (scan archive 2907 hs2907 = true) := ⟨by decide +kernel⟩
theorem group2907 : good archive 2907 24 := good_scan 2907 hs2907 proof2907.down
def hs2931 : List ℕ := [7, 6, 15, 39, 7, 34, 1, 7, 35, 74795962, 15, 7, 466, 299, 1, 1294858176862, 278, 59, 0, 22714264235, 7, 15, 7, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2931 : PLift (scan archive 2931 hs2931 = true) := ⟨by decide +kernel⟩
theorem group2931 : good archive 2931 24 := good_scan 2931 hs2931 proof2931.down
def hs2955 : List ℕ := [11, 7, 147387, 7, 7, 1, 911434, 0, 2427, 159, 7, 1, 74, 7, 10, 10, 11, 6, 7, 14, 278, 6, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2955 : PLift (scan archive 2955 hs2955 = true) := ⟨by decide +kernel⟩
theorem group2955 : good archive 2955 24 := good_scan 2955 hs2955 proof2955.down
def hs2979 : List ℕ := [64803, 482, 75, 11, 27, 14, 22, 2042, 1, 11, 46, 7, 6, 6, 7, 7, 1, 22, 11, 7, 14, 2994675, 23, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2979 : PLift (scan archive 2979 hs2979 = true) := ⟨by decide +kernel⟩
theorem group2979 : good archive 2979 24 := good_scan 2979 hs2979 proof2979.down
def hs3003 : List ℕ := [6, 6, 2906, 7, 194, 15, 11, 7, 35, 6, 734, 719, 22, 35, 1, 7, 11, 10, 23, 7, 7, 23, 22, 146]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3003 : PLift (scan archive 3003 hs3003 = true) := ⟨by decide +kernel⟩
theorem group3003 : good archive 3003 24 := good_scan 3003 hs3003 proof3003.down
def hs3027 : List ℕ := [15, 23, 46, 14, 10, 6, 7, 7, 1115, 0, 23, 10, 86, 7, 7, 14, 123716966, 75, 6, 7, 7, 6, 11, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3027 : PLift (scan archive 3027 hs3027 = true) := ⟨by decide +kernel⟩
theorem group3027 : good archive 3027 24 := good_scan 3027 hs3027 proof3027.down
def hs3051 : List ℕ := [7, 82, 1, 48143, 3465241679, 6, 386, 1, 11, 22, 14, 7523, 298, 123, 14, 6, 98372458047, 14, 6, 299, 59, 15, 87, 227]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3051 : PLift (scan archive 3051 hs3051 = true) := ⟨by decide +kernel⟩
theorem group3051 : good archive 3051 24 := good_scan 3051 hs3051 proof3051.down
def hs3075 : List ℕ := [1235, 11, 6, 10, 179, 7, 6, 0, 13595619, 15, 10, 7, 6, 1, 35, 6, 35, 15, 87, 14, 2777935214, 7, 2155486, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3075 : PLift (scan archive 3075 hs3075 = true) := ⟨by decide +kernel⟩
theorem group3075 : good archive 3075 24 := good_scan 3075 hs3075 proof3075.down
def hs3099 : List ℕ := [35, 7, 29475, 6, 14, 87, 6, 34, 4988315, 6, 0, 22, 2273734487, 23, 7, 1775, 158, 109155, 6, 123, 7, 47, 15, 45920555]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3099 : PLift (scan archive 3099 hs3099 = true) := ⟨by decide +kernel⟩
theorem group3099 : good archive 3099 24 := good_scan 3099 hs3099 proof3099.down
def hs3123 : List ℕ := [3969599, 23, 1, 0, 7, 178, 14, 26, 15, 86, 11, 6, 46, 7, 7, 4079, 7, 347, 24503, 59, 7, 6, 14, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3123 : PLift (scan archive 3123 hs3123 = true) := ⟨by decide +kernel⟩
theorem group3123 : good archive 3123 24 := good_scan 3123 hs3123 proof3123.down
def hs3147 : List ℕ := [0, 7, 7, 0, 7, 0, 15, 6, 27, 564602967, 47, 14, 1, 26, 7, 7, 159, 6, 7, 23, 447, 11, 35, 86]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3147 : PLift (scan archive 3147 hs3147 = true) := ⟨by decide +kernel⟩
theorem group3147 : good archive 3147 24 := good_scan 3147 hs3147 proof3147.down
def hs3171 : List ℕ := [6, 14, 7, 15, 7, 7418, 63, 7, 59, 107, 10, 255, 7, 23, 7, 7, 863, 1, 22299, 7, 10, 215, 7, 623]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3171 : PLift (scan archive 3171 hs3171 = true) := ⟨by decide +kernel⟩
theorem group3171 : good archive 3171 24 := good_scan 3171 hs3171 proof3171.down
def hs3195 : List ℕ := [7, 134, 399, 74, 7, 7, 122, 47, 7, 10, 2998, 1854635, 7, 5806, 6, 6, 7, 7, 512783, 47, 7, 1, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3195 : PLift (scan archive 3195 hs3195 = true) := ⟨by decide +kernel⟩
theorem group3195 : good archive 3195 24 := good_scan 3195 hs3195 proof3195.down
def hs3219 : List ℕ := [7, 7, 7, 22, 14, 58, 123, 1282958, 10, 7, 27, 6, 6, 39, 119, 22, 7, 27, 1438, 11, 7, 22, 226, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3219 : PLift (scan archive 3219 hs3219 = true) := ⟨by decide +kernel⟩
theorem group3219 : good archive 3219 24 := good_scan 3219 hs3219 proof3219.down
def hs3243 : List ℕ := [0, 6, 275, 27518, 7, 7, 554, 14, 15, 7, 63, 7, 6, 7, 7331018, 266118298, 22, 6, 7, 6, 7, 38, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3243 : PLift (scan archive 3243 hs3243 = true) := ⟨by decide +kernel⟩
theorem group3243 : good archive 3243 24 := good_scan 3243 hs3243 proof3243.down
def hs3267 : List ℕ := [6, 1, 1, 147, 4487, 23, 6, 6, 11, 82, 7, 1006, 7, 10, 7, 23, 279, 172287, 15, 11, 23, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3267 : PLift (scan archive 3267 hs3267 = true) := ⟨by decide +kernel⟩
theorem group3267 : good archive 3267 24 := good_scan 3267 hs3267 proof3267.down
def hs3291 : List ℕ := [759, 6, 447, 7, 1, 27, 95, 11, 59, 27, 11, 47, 11, 38, 6, 6, 7, 26, 1883, 11, 7, 221333579, 1, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3291 : PLift (scan archive 3291 hs3291 = true) := ⟨by decide +kernel⟩
theorem group3291 : good archive 3291 24 := good_scan 3291 hs3291 proof3291.down
def hs3315 : List ℕ := [6, 7, 107, 15, 6, 18399, 7, 10, 3494, 62, 62, 11, 15, 7, 10, 7, 27, 75, 59, 11, 2043, 7, 23, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3315 : PLift (scan archive 3315 hs3315 = true) := ⟨by decide +kernel⟩
theorem group3315 : good archive 3315 24 := good_scan 3315 hs3315 proof3315.down
def hs3339 : List ℕ := [35, 6, 258166, 15, 11, 10, 6, 7, 7, 327, 10, 27, 7, 215, 32138, 2065997315, 10, 1439, 7, 82, 5379, 6, 8647426, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3339 : PLift (scan archive 3339 hs3339 = true) := ⟨by decide +kernel⟩
theorem group3339 : good archive 3339 24 := good_scan 3339 hs3339 proof3339.down
def hs3363 : List ℕ := [16905159, 15, 6, 7, 10, 10875, 213363, 38, 1, 6, 10, 7, 2818, 7, 557182, 6, 7, 7, 226, 7, 0, 10, 22, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3363 : PLift (scan archive 3363 hs3363 = true) := ⟨by decide +kernel⟩
theorem group3363 : good archive 3363 24 := good_scan 3363 hs3363 proof3363.down
def hs3387 : List ℕ := [6, 7, 7, 6, 6037166, 7, 11, 1995, 15, 3722, 15, 18947315, 7, 302, 15, 17617658, 6, 63, 74, 7, 6, 7, 207, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3387 : PLift (scan archive 3387 hs3387 = true) := ⟨by decide +kernel⟩
theorem group3387 : good archive 3387 24 := good_scan 3387 hs3387 proof3387.down
def hs3411 : List ℕ := [7, 7, 663, 6, 27, 35, 15, 11, 626, 1502, 15, 7, 6, 147, 15, 7, 47, 7, 15, 6, 6, 6, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3411 : PLift (scan archive 3411 hs3411 = true) := ⟨by decide +kernel⟩
theorem group3411 : good archive 3411 24 := good_scan 3411 hs3411 proof3411.down
def hs3435 : List ℕ := [7, 315, 215, 6, 35, 10215, 14, 2247, 35, 11, 7, 10, 1, 7, 11, 6, 27, 5, 1018, 27, 27, 10, 862, 122]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3435 : PLift (scan archive 3435 hs3435 = true) := ⟨by decide +kernel⟩
theorem group3435 : good archive 3435 24 := good_scan 3435 hs3435 proof3435.down
def hs3459 : List ℕ := [7, 206774, 7, 179, 50459, 6, 23, 15, 11, 7, 2906, 39, 14, 1, 4059, 7, 1, 66143, 62, 47, 11, 2194, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3459 : PLift (scan archive 3459 hs3459 = true) := ⟨by decide +kernel⟩
theorem group3459 : good archive 3459 24 := good_scan 3459 hs3459 proof3459.down
def hs3483 : List ℕ := [6, 11, 39, 118, 9134, 123, 7, 15, 18488843, 82, 15, 214, 7, 35, 27, 0, 15, 27, 5379, 10, 7, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3483 : PLift (scan archive 3483 hs3483 = true) := ⟨by decide +kernel⟩
theorem group3483 : good archive 3483 24 := good_scan 3483 hs3483 proof3483.down
def hs3507 : List ℕ := [11, 95, 27, 11, 7, 7, 6, 7, 47, 123, 10, 10, 47, 7275, 15, 7, 7, 2327, 14, 7, 395, 7, 1115, 399]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3507 : PLift (scan archive 3507 hs3507 = true) := ⟨by decide +kernel⟩
theorem group3507 : good archive 3507 24 := good_scan 3507 hs3507 proof3507.down
def hs3531 : List ℕ := [7, 1115, 14, 119, 7, 7, 7, 1479, 0, 27, 6, 363, 6, 159, 7, 7535, 63, 167, 11, 7, 7, 14, 27, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3531 : PLift (scan archive 3531 hs3531 = true) := ⟨by decide +kernel⟩
theorem group3531 : good archive 3531 24 := good_scan 3531 hs3531 proof3531.down
def hs3555 : List ℕ := [14, 14, 7, 7, 7, 7, 6, 613082, 11763, 83, 59, 38, 15, 7, 15, 6, 6, 11, 10, 13743, 14, 6, 27, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3555 : PLift (scan archive 3555 hs3555 = true) := ⟨by decide +kernel⟩
theorem group3555 : good archive 3555 24 := good_scan 3555 hs3555 proof3555.down
def hs3579 : List ℕ := [14, 27, 7, 7, 34, 15, 7, 6, 119, 11, 399, 7, 238851879, 7, 34, 6, 917183186, 322815, 22, 1, 206, 1186, 7, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3579 : PLift (scan archive 3579 hs3579 = true) := ⟨by decide +kernel⟩
theorem group3579 : good archive 3579 24 := good_scan 3579 hs3579 proof3579.down
def hs3603 : List ℕ := [47, 7, 15, 7, 14, 7, 6, 15, 359, 6, 34, 6, 7, 11, 227, 11, 15, 7, 15, 106, 663387, 26, 7, 2062]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3603 : PLift (scan archive 3603 hs3603 = true) := ⟨by decide +kernel⟩
theorem group3603 : good archive 3603 24 := good_scan 3603 hs3603 proof3603.down
def hs3627 : List ℕ := [15, 6198719, 1, 15, 7, 22, 11, 6, 6, 22, 6, 27, 7, 218, 7, 6, 27, 119, 17846, 6, 11, 7, 11, 22]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3627 : PLift (scan archive 3627 hs3627 = true) := ⟨by decide +kernel⟩
theorem group3627 : good archive 3627 24 := good_scan 3627 hs3627 proof3627.down
def hs3651 : List ℕ := [35, 106, 11, 35, 11, 13682, 6, 7, 10, 107204067, 10, 35, 266118298, 123, 6, 1, 1, 11, 615, 22, 19623, 7, 4253478075, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3651 : PLift (scan archive 3651 hs3651 = true) := ⟨by decide +kernel⟩
theorem group3651 : good archive 3651 24 := good_scan 3651 hs3651 proof3651.down
def hs3675 : List ℕ := [7, 27359, 14, 7, 15, 22, 17617658, 39, 7, 11, 11, 7, 843, 23, 10, 7, 1, 7, 7, 11, 145954, 6, 0, 143]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3675 : PLift (scan archive 3675 hs3675 = true) := ⟨by decide +kernel⟩
theorem group3675 : good archive 3675 24 := good_scan 3675 hs3675 proof3675.down
def hs3699 : List ℕ := [82, 302, 75, 0, 63, 8147, 147, 10, 39, 1, 1, 315, 2966, 4955, 10, 874587, 7, 7, 0, 58, 10, 7, 10, 151238]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3699 : PLift (scan archive 3699 hs3699 = true) := ⟨by decide +kernel⟩
theorem group3699 : good archive 3699 24 := good_scan 3699 hs3699 proof3699.down
def hs3723 : List ℕ := [15, 362, 63, 64803, 11, 7, 10, 7, 7, 1, 6, 34, 7, 123, 4059, 158, 1, 39, 11707107, 11, 303, 6, 82, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3723 : PLift (scan archive 3723 hs3723 = true) := ⟨by decide +kernel⟩
theorem group3723 : good archive 3723 24 := good_scan 3723 hs3723 proof3723.down
def hs3747 : List ℕ := [7, 7, 7, 14, 2903, 143, 6, 1083, 22, 7, 47, 143, 11, 6, 35, 14, 174599, 7, 26, 146, 6, 6, 0, 46]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3747 : PLift (scan archive 3747 hs3747 = true) := ⟨by decide +kernel⟩
theorem group3747 : good archive 3747 24 := good_scan 3747 hs3747 proof3747.down
def hs3771 : List ℕ := [10, 7, 59, 7, 146550688875, 47, 707, 7, 7, 4666, 6, 7, 7, 227, 22, 227, 47, 1, 567, 23, 94, 0, 9134, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3771 : PLift (scan archive 3771 hs3771 = true) := ⟨by decide +kernel⟩
theorem group3771 : good archive 3771 24 := good_scan 3771 hs3771 proof3771.down
def hs3795 : List ℕ := [7, 35, 7, 7, 0, 1, 6, 166, 302, 22, 538, 27, 23, 7, 1019, 15, 26, 7381142, 7, 7, 6, 6, 2509632946, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3795 : PLift (scan archive 3795 hs3795 = true) := ⟨by decide +kernel⟩
theorem group3795 : good archive 3795 24 := good_scan 3795 hs3795 proof3795.down
def hs3819 : List ℕ := [14507, 538, 7, 1, 58, 7, 7, 46, 63, 14, 135, 11, 6, 527, 11, 7, 67787, 7, 339601127, 32666, 7, 5275874, 22, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3819 : PLift (scan archive 3819 hs3819 = true) := ⟨by decide +kernel⟩
theorem group3819 : good archive 3819 24 := good_scan 3819 hs3819 proof3819.down
def hs3843 : List ℕ := [1, 27, 7, 7, 6, 107, 7, 7, 35, 6, 10, 1, 30346, 1, 15, 1, 1, 6, 63, 6, 55467, 23, 0, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3843 : PLift (scan archive 3843 hs3843 = true) := ⟨by decide +kernel⟩
theorem group3843 : good archive 3843 24 := good_scan 3843 hs3843 proof3843.down
def hs3867 : List ℕ := [2127, 11, 1, 7, 178, 1, 1737819, 4341747483255, 6, 23, 39, 7, 11, 6814, 15, 11, 15, 759, 7, 6, 1, 11, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3867 : PLift (scan archive 3867 hs3867 = true) := ⟨by decide +kernel⟩
theorem group3867 : good archive 3867 24 := good_scan 3867 hs3867 proof3867.down
def hs3891 : List ℕ := [6, 6, 39, 28559439, 302, 622069402, 99278, 6, 15, 6, 103719, 11, 15, 6, 38, 15, 11, 39, 0, 7, 2139, 59, 15, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3891 : PLift (scan archive 3891 hs3891 = true) := ⟨by decide +kernel⟩
theorem group3891 : good archive 3891 24 := good_scan 3891 hs3891 proof3891.down
def hs3915 : List ℕ := [7, 95, 7, 1479, 6, 7, 7, 6, 7, 7, 812999, 14, 6, 10, 40778, 11, 7, 1235, 23, 6, 6, 6, 23, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3915 : PLift (scan archive 3915 hs3915 = true) := ⟨by decide +kernel⟩
theorem group3915 : good archive 3915 24 := good_scan 3915 hs3915 proof3915.down
def hs3939 : List ℕ := [6, 2799, 23, 119, 15, 7, 1142, 30641559, 1, 14, 0, 10, 7, 7, 11, 23, 7, 6, 2247, 15, 7, 0, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3939 : PLift (scan archive 3939 hs3939 = true) := ⟨by decide +kernel⟩
theorem group3939 : good archive 3939 24 := good_scan 3939 hs3939 proof3939.down
def hs3963 : List ℕ := [1347, 6023, 1, 7, 302, 15, 6, 1, 15, 75, 27, 6, 34, 7, 47, 14507, 7, 7, 7, 27, 4679, 7, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3963 : PLift (scan archive 3963 hs3963 = true) := ⟨by decide +kernel⟩
theorem group3963 : good archive 3963 24 := good_scan 3963 hs3963 proof3963.down
def hs3987 : List ℕ := [10, 11, 26, 7, 11, 7, 35, 188289129635, 7, 0, 6, 14, 7, 347, 7, 11, 11, 38, 6, 315, 11, 29314, 14, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3987 : PLift (scan archive 3987 hs3987 = true) := ⟨by decide +kernel⟩
theorem group3987 : good archive 3987 24 := good_scan 3987 hs3987 proof3987.down
def hs4011 : List ℕ := [4743, 15, 6, 1347, 6, 75, 14, 7, 11, 46, 7, 7, 180104966, 11, 7, 7, 15, 207, 7, 6, 7, 46, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4011 : PLift (scan archive 4011 hs4011 = true) := ⟨by decide +kernel⟩
theorem group4011 : good archive 4011 24 := good_scan 4011 hs4011 proof4011.down
def hs4035 : List ℕ := [6, 11907, 23, 7, 15, 7, 7, 6, 47, 23, 0, 7, 6, 6, 7, 11146, 6, 7, 399, 7, 6, 6, 278, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4035 : PLift (scan archive 4035 hs4035 = true) := ⟨by decide +kernel⟩
theorem group4035 : good archive 4035 24 := good_scan 4035 hs4035 proof4035.down
def hs4059 : List ℕ := [298, 7, 6, 1127, 22, 23, 7, 22, 95, 7, 4434987, 6, 58, 74, 4769481795647, 15, 7, 59, 11, 22, 26954, 6, 15, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4059 : PLift (scan archive 4059 hs4059 = true) := ⟨by decide +kernel⟩
theorem group4059 : good archive 4059 24 := good_scan 4059 hs4059 proof4059.down
def hs4083 : List ℕ := [79359, 566, 38, 31582, 7, 1, 7, 7, 179, 58, 334, 27, 7, 143, 7, 567, 1, 11, 39, 25773782051927, 58, 478, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4083 : PLift (scan archive 4083 hs4083 = true) := ⟨by decide +kernel⟩
theorem group4083 : good archive 4083 24 := good_scan 4083 hs4083 proof4083.down
def hs4107 : List ℕ := [6926, 135, 10, 7, 7, 7, 10, 11, 27, 7, 47, 95, 10, 63, 14, 7, 2065997315, 1, 7, 6, 7, 35, 7, 123]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4107 : PLift (scan archive 4107 hs4107 = true) := ⟨by decide +kernel⟩
theorem group4107 : good archive 4107 24 := good_scan 4107 hs4107 proof4107.down
def hs4131 : List ℕ := [7, 6, 17787, 6, 7, 11, 11, 15, 7, 27, 6, 6, 7, 11, 6125926, 546375, 0, 27, 6, 15, 303, 38, 11, 27]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4131 : PLift (scan archive 4131 hs4131 = true) := ⟨by decide +kernel⟩
theorem group4131 : good archive 4131 24 := good_scan 4131 hs4131 proof4131.down
def hs4155 : List ℕ := [3862, 7, 15, 934, 15, 6, 27, 0, 263, 11, 2799, 27, 15, 47, 11, 11, 6, 11, 22, 15, 7, 7, 11, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4155 : PLift (scan archive 4155 hs4155 = true) := ⟨by decide +kernel⟩
theorem group4155 : good archive 4155 24 := good_scan 4155 hs4155 proof4155.down
def hs4179 : List ℕ := [7, 84782, 35, 7, 894855, 11, 1502, 7, 1354, 7, 1, 2446, 26, 75, 7, 14, 767, 1139, 6, 7, 6, 7, 7, 2475]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4179 : PLift (scan archive 4179 hs4179 = true) := ⟨by decide +kernel⟩
theorem group4179 : good archive 4179 24 := good_scan 4179 hs4179 proof4179.down
def hs4203 : List ℕ := [23, 30854, 74, 227, 47, 14, 75, 74, 15, 38, 0, 7, 11, 207, 39, 315, 803, 7, 63, 61943, 11, 563, 95, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4203 : PLift (scan archive 4203 hs4203 = true) := ⟨by decide +kernel⟩
theorem group4203 : good archive 4203 24 := good_scan 4203 hs4203 proof4203.down
def hs4227 : List ℕ := [38, 7, 7, 35, 26, 28847, 47, 7, 7, 0, 117515, 11, 11, 7, 11, 11, 63, 11, 7, 7, 12963, 11, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4227 : PLift (scan archive 4227 hs4227 = true) := ⟨by decide +kernel⟩
theorem group4227 : good archive 4227 24 := good_scan 4227 hs4227 proof4227.down
def hs4251 : List ℕ := [1, 22, 7, 166, 11, 7, 75, 10, 179, 7, 7, 347, 6, 1, 6, 10, 6, 6, 15, 7, 5079, 215, 7, 95]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4251 : PLift (scan archive 4251 hs4251 = true) := ⟨by decide +kernel⟩
theorem group4251 : good archive 4251 24 := good_scan 4251 hs4251 proof4251.down
def hs4275 : List ℕ := [134, 1, 6, 131734, 63, 534334, 10547843, 22598, 23, 27518, 9867, 47, 6, 86, 15, 6, 10, 14, 6, 7, 29794, 1, 15, 0]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4275 : PLift (scan archive 4275 hs4275 = true) := ⟨by decide +kernel⟩
theorem group4275 : good archive 4275 24 := good_scan 4275 hs4275 proof4275.down
def hs4299 : List ℕ := [195, 23, 7, 6, 330926, 11, 38, 11147, 1419, 1, 35, 7, 83, 6, 26, 10, 6, 7, 7, 1, 10, 143, 458, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4299 : PLift (scan archive 4299 hs4299 = true) := ⟨by decide +kernel⟩
theorem group4299 : good archive 4299 24 := good_scan 4299 hs4299 proof4299.down
def hs4323 : List ℕ := [6, 10, 221333579, 7, 6, 15, 7, 512783, 297168783, 6, 7, 15, 62, 7, 34, 23, 7, 83, 1, 459, 7, 299, 6, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4323 : PLift (scan archive 4323 hs4323 = true) := ⟨by decide +kernel⟩
theorem group4323 : good archive 4323 24 := good_scan 4323 hs4323 proof4323.down
def hs4347 : List ℕ := [35, 59, 7, 8583696553132741299, 122, 219, 27, 608787139994487, 6, 540571286, 7, 11, 7, 7, 75, 11379, 6, 2847, 15, 11, 7, 7, 2259, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4347 : PLift (scan archive 4347 hs4347 = true) := ⟨by decide +kernel⟩
theorem group4347 : good archive 4347 24 := good_scan 4347 hs4347 proof4347.down
def hs4371 : List ℕ := [7, 35, 15, 67823, 10, 35, 6, 15, 27, 52355, 399, 38, 7, 0, 14, 7, 7, 11, 14, 1197227, 59, 7, 7, 47]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4371 : PLift (scan archive 4371 hs4371 = true) := ⟨by decide +kernel⟩
theorem group4371 : good archive 4371 24 := good_scan 4371 hs4371 proof4371.down
def hs4395 : List ℕ := [6, 7, 7, 7, 1815, 11, 23, 7, 7, 46119, 7, 6, 7, 7, 7, 11014, 6, 7, 95, 10, 39, 7, 423, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4395 : PLift (scan archive 4395 hs4395 = true) := ⟨by decide +kernel⟩
theorem group4395 : good archive 4395 24 := good_scan 4395 hs4395 proof4395.down
def hs4419 : List ℕ := [10, 27, 6039, 6, 15, 11, 59, 1613070899, 7, 227, 7, 7, 23, 869123, 1018, 7, 6, 8259, 15, 27, 7, 7, 15, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4419 : PLift (scan archive 4419 hs4419 = true) := ⟨by decide +kernel⟩
theorem group4419 : good archive 4419 24 := good_scan 4419 hs4419 proof4419.down
def hs4443 : List ℕ := [6, 27, 7, 13714, 6, 7, 1, 2099, 1, 10, 6, 7, 7, 27, 214, 347, 11, 7, 1, 83338, 16847, 22, 26, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4443 : PLift (scan archive 4443 hs4443 = true) := ⟨by decide +kernel⟩
theorem group4443 : good archive 4443 24 := good_scan 4443 hs4443 proof4443.down
def hs4467 : List ℕ := [0, 1, 11, 10, 10954, 7, 6, 82, 27779343, 15, 10, 11, 7, 6, 7, 3758, 35, 26, 59, 7, 23, 0, 11, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4467 : PLift (scan archive 4467 hs4467 = true) := ⟨by decide +kernel⟩
theorem group4467 : good archive 4467 24 := good_scan 4467 hs4467 proof4467.down
def hs4491 : List ℕ := [467, 7254855, 6, 7, 278, 7, 23, 99278, 15, 107, 15, 23, 35, 5099, 26, 15, 7, 5, 7, 6, 1, 7, 779, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4491 : PLift (scan archive 4491 hs4491 = true) := ⟨by decide +kernel⟩
theorem group4491 : good archive 4491 24 := good_scan 4491 hs4491 proof4491.down
def hs4515 : List ℕ := [65306, 38, 1, 6, 7, 15, 23, 62, 23, 7, 512783, 47, 7, 0, 399, 86, 14, 7, 8307, 63, 35, 6, 14, 1253927]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4515 : PLift (scan archive 4515 hs4515 = true) := ⟨by decide +kernel⟩
theorem group4515 : good archive 4515 24 := good_scan 4515 hs4515 proof4515.down
def hs4539 : List ℕ := [7, 7, 1623, 7, 14, 10, 143, 47, 11, 106, 123, 1, 7, 6, 7, 11, 7, 7, 6, 87, 6159, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4539 : PLift (scan archive 4539 hs4539 = true) := ⟨by decide +kernel⟩
theorem group4539 : good archive 4539 24 := good_scan 4539 hs4539 proof4539.down
def hs4563 : List ℕ := [35, 6, 2827282, 386, 15, 7, 62, 11, 1, 7, 11, 23, 278, 14, 35, 15, 6, 526, 11, 915, 7, 7, 22, 22]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4563 : PLift (scan archive 4563 hs4563 = true) := ⟨by decide +kernel⟩
theorem group4563 : good archive 4563 24 := good_scan 4563 hs4563 proof4563.down
def hs4587 : List ℕ := [6, 15, 15, 278, 11, 1859, 29074, 6, 15, 15, 6, 6, 11, 10, 75, 11, 7, 1, 47943, 23, 26, 0, 14, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4587 : PLift (scan archive 4587 hs4587 = true) := ⟨by decide +kernel⟩
theorem group4587 : good archive 4587 24 := good_scan 4587 hs4587 proof4587.down
def hs4611 : List ℕ := [6, 14, 11, 95, 278, 7, 6, 10, 11, 3238, 15, 664947, 0, 0, 11, 14, 7, 303, 6, 7, 7, 15, 7, 27]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4611 : PLift (scan archive 4611 hs4611 = true) := ⟨by decide +kernel⟩
theorem group4611 : good archive 4611 24 := good_scan 4611 hs4611 proof4611.down
def hs4635 : List ℕ := [15, 7, 1283, 298, 7, 4434987, 7, 10, 6, 7, 38, 59, 39, 1, 7, 1, 7, 10, 1043, 207, 35, 23, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4635 : PLift (scan archive 4635 hs4635 = true) := ⟨by decide +kernel⟩
theorem group4635 : good archive 4635 24 := good_scan 4635 hs4635 proof4635.down
def hs4659 : List ℕ := [302, 10, 7, 83, 6, 7, 7, 0, 5266, 6, 26, 7, 23, 7, 21507, 14, 10, 22, 39, 7, 6, 26, 26, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4659 : PLift (scan archive 4659 hs4659 = true) := ⟨by decide +kernel⟩
theorem group4659 : good archive 4659 24 := good_scan 4659 hs4659 proof4659.down
def hs4683 : List ℕ := [11, 7, 1, 2018, 7, 38579, 75, 18591598, 15, 894855, 7, 94406483, 39, 47, 6, 197143559, 7, 18827038, 7, 5374, 586, 0, 7, 935]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4683 : PLift (scan archive 4683 hs4683 = true) := ⟨by decide +kernel⟩
theorem group4683 : good archive 4683 24 := good_scan 4683 hs4683 proof4683.down
def hs4707 : List ℕ := [46, 14, 802, 94, 11, 22, 7, 975, 6, 6, 818, 5398, 107, 11, 27, 7, 14, 27, 34, 7, 7, 11, 6135, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4707 : PLift (scan archive 4707 hs4707 = true) := ⟨by decide +kernel⟩
theorem group4707 : good archive 4707 24 := good_scan 4707 hs4707 proof4707.down
def hs4731 : List ℕ := [7, 0, 6, 6, 7, 1227, 27, 23, 521355299, 6, 1, 3326, 7, 3413258, 47, 7, 11, 7, 11, 512783, 7, 26, 65486667255, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4731 : PLift (scan archive 4731 hs4731 = true) := ⟨by decide +kernel⟩
theorem group4731 : good archive 4731 24 := good_scan 4731 hs4731 proof4731.down
def hs4755 : List ℕ := [7, 15, 39, 26, 195, 1623, 7, 719, 6, 63, 0, 7, 6, 7, 192725687, 39, 39, 7, 7, 14979, 1, 7, 6, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4755 : PLift (scan archive 4755 hs4755 = true) := ⟨by decide +kernel⟩
theorem group4755 : good archive 4755 24 := good_scan 4755 hs4755 proof4755.down
def hs4779 : List ℕ := [1, 7, 11, 7, 10264886, 1323, 11, 11, 27, 7, 14, 675, 7, 27, 226, 23, 63, 7, 298, 6, 7, 10215, 82, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4779 : PLift (scan archive 4779 hs4779 = true) := ⟨by decide +kernel⟩
theorem group4779 : good archive 4779 24 := good_scan 4779 hs4779 proof4779.down
def hs4803 : List ℕ := [6, 562, 7, 6, 7, 7, 2854, 143, 27, 10, 6, 7, 7, 15, 15, 7, 58035, 75, 14, 7, 11, 7, 22, 35]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4803 : PLift (scan archive 4803 hs4803 = true) := ⟨by decide +kernel⟩
theorem group4803 : good archive 4803 24 := good_scan 4803 hs4803 proof4803.down
def hs4827 : List ℕ := [7, 197143559, 7, 6, 24287, 15, 11, 215, 167, 0, 35, 83, 7, 7, 74, 7, 26, 47, 278, 699, 39, 7, 15, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4827 : PLift (scan archive 4827 hs4827 = true) := ⟨by decide +kernel⟩
theorem group4827 : good archive 4827 24 := good_scan 4827 hs4827 proof4827.down
def hs4851 : List ℕ := [0, 7, 7, 6, 6, 335, 6585539, 567, 7, 82, 7, 9818, 7, 6, 65486667255, 7, 35, 7, 47, 95, 87, 3620843130625019, 47, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4851 : PLift (scan archive 4851 hs4851 = true) := ⟨by decide +kernel⟩
theorem group4851 : good archive 4851 24 := good_scan 4851 hs4851 proof4851.down
def hs4875 : List ℕ := [87513334, 7, 7, 14, 7, 63, 83, 7, 6, 6, 47, 7, 7, 694, 7, 22, 7, 275, 7, 838, 11, 35, 6, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4875 : PLift (scan archive 4875 hs4875 = true) := ⟨by decide +kernel⟩
theorem group4875 : good archive 4875 24 := good_scan 4875 hs4875 proof4875.down
def hs4899 : List ℕ := [7, 74, 135, 7, 23, 87, 6, 7, 7, 250953519, 6, 7, 7, 7, 7, 7, 6, 1, 7, 10, 11, 143, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4899 : PLift (scan archive 4899 hs4899 = true) := ⟨by decide +kernel⟩
theorem group4899 : good archive 4899 24 := good_scan 4899 hs4899 proof4899.down
def hs4923 : List ℕ := [254, 6, 7, 1113184704854, 6, 1, 95, 7, 10, 7, 86, 5687, 3862, 6, 6, 86, 197143559, 11, 75, 215, 7, 6, 0, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4923 : PLift (scan archive 4923 hs4923 = true) := ⟨by decide +kernel⟩
theorem group4923 : good archive 4923 24 := good_scan 4923 hs4923 proof4923.down
def hs4947 : List ℕ := [7, 1, 22707, 22, 7, 7, 7, 13935, 10, 347, 27, 7, 7, 215, 7, 10, 6, 6, 27, 11, 22, 6, 35, 318695]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4947 : PLift (scan archive 4947 hs4947 = true) := ⟨by decide +kernel⟩
theorem group4947 : good archive 4947 24 := good_scan 4947 hs4947 proof4947.down
def hs4971 : List ℕ := [7, 6, 7, 7, 23, 11, 7, 39, 26, 11, 35, 95, 7, 227, 7, 7, 35, 7, 6, 6, 7, 7, 63, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4971 : PLift (scan archive 4971 hs4971 = true) := ⟨by decide +kernel⟩
theorem group4971 : good archive 4971 24 := good_scan 4971 hs4971 proof4971.down
def hs4995 : List ℕ := [39, 1115, 1, 7, 15, 562, 7, 26, 123, 7, 7, 11, 34, 37607, 11, 107, 6, 1, 43478, 107, 758, 7, 15, 147]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4995 : PLift (scan archive 4995 hs4995 = true) := ⟨by decide +kernel⟩
theorem group4995 : good archive 4995 24 := good_scan 4995 hs4995 proof4995.down
def hs5019 : List ℕ := [1895, 11, 34, 185510115, 7, 27, 1, 7, 95, 10, 7, 6, 7, 7, 11703, 6, 6, 15, 7, 7, 6, 7, 7, 87]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5019 : PLift (scan archive 5019 hs5019 = true) := ⟨by decide +kernel⟩
theorem group5019 : good archive 5019 24 := good_scan 5019 hs5019 proof5019.down
def hs5043 : List ℕ := [74, 10, 15, 63, 23, 7, 0, 512783, 6, 7, 23, 23, 10215, 26, 11, 296807354, 6, 166, 7, 202, 7, 95, 627, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5043 : PLift (scan archive 5043 hs5043 = true) := ⟨by decide +kernel⟩
theorem group5043 : good archive 5043 24 := good_scan 5043 hs5043 proof5043.down
def hs5067 : List ℕ := [83, 7, 1, 482, 1, 1019, 27, 6, 47, 14, 6, 11, 11, 46, 34, 7, 83, 95, 46, 11, 7, 6, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5067 : PLift (scan archive 5067 hs5067 = true) := ⟨by decide +kernel⟩
theorem group5067 : good archive 5067 24 := good_scan 5067 hs5067 proof5067.down
def hs5091 : List ℕ := [11, 7, 7, 1, 635, 11, 134, 6, 10, 194, 25967, 0, 119, 179, 13386639, 218, 7, 11, 226, 26, 7, 7, 75, 24083]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5091 : PLift (scan archive 5091 hs5091 = true) := ⟨by decide +kernel⟩
theorem group5091 : good archive 5091 24 := good_scan 5091 hs5091 proof5091.down
def hs5115 : List ℕ := [11, 27, 119, 75, 15, 26, 23, 66299, 107, 3419, 27, 7, 7, 773438, 383, 11, 0, 34, 11, 38, 1, 7, 7, 35]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5115 : PLift (scan archive 5115 hs5115 = true) := ⟨by decide +kernel⟩
theorem group5115 : good archive 5115 24 := good_scan 5115 hs5115 proof5115.down
def hs5139 : List ℕ := [0, 6, 7, 7, 135, 7, 23, 7, 7, 7, 11, 46, 27, 7, 7, 6, 0, 15, 7, 226, 95, 7, 135, 147]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5139 : PLift (scan archive 5139 hs5139 = true) := ⟨by decide +kernel⟩
theorem group5139 : good archive 5139 24 := good_scan 5139 hs5139 proof5139.down
def hs5163 : List ℕ := [23, 47, 4815406, 7, 27, 135, 7, 0, 49526, 7, 1047, 7, 27, 6, 10942827, 11, 7, 10, 35, 15, 1, 36706, 6, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5163 : PLift (scan archive 5163 hs5163 = true) := ⟨by decide +kernel⟩
theorem group5163 : good archive 5163 24 := good_scan 5163 hs5163 proof5163.down
def hs5187 : List ℕ := [75, 1217746, 7, 35, 38, 6, 6, 383, 7, 1, 7, 23, 975, 302, 7, 6, 11, 36099, 14, 194655, 6, 7, 59, 1351779]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5187 : PLift (scan archive 5187 hs5187 = true) := ⟨by decide +kernel⟩
theorem group5187 : good archive 5187 24 := good_scan 5187 hs5187 proof5187.down
def hs5211 : List ℕ := [7, 19023, 15, 6, 6, 14, 1, 915, 4127, 14, 215, 6, 15, 915, 22, 7, 7, 7, 7, 16905159, 7, 6, 1, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5211 : PLift (scan archive 5211 hs5211 = true) := ⟨by decide +kernel⟩
theorem group5211 : good archive 5211 24 := good_scan 5211 hs5211 proof5211.down
def hs5235 : List ℕ := [26, 6, 95, 14, 887, 63, 22, 47, 47, 330926, 1, 7, 227, 6, 39, 7, 7, 4875, 39, 22, 7, 10, 279, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5235 : PLift (scan archive 5235 hs5235 = true) := ⟨by decide +kernel⟩
theorem group5235 : good archive 5235 24 := good_scan 5235 hs5235 proof5235.down
def hs5259 : List ℕ := [195, 10, 7, 11, 7, 6, 15, 7, 1127, 11, 6, 7, 7, 7, 63, 11, 46, 23, 0, 7, 10, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5259 : PLift (scan archive 5259 hs5259 = true) := ⟨by decide +kernel⟩
theorem group5259 : good archive 5259 24 := good_scan 5259 hs5259 proof5259.down
def hs5283 : List ℕ := [1127, 23, 7, 1351779, 7, 63, 7, 11, 82, 7, 1351779, 10647, 7, 27, 47, 11, 7, 11, 39, 15, 7, 7, 10, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5283 : PLift (scan archive 5283 hs5283 = true) := ⟨by decide +kernel⟩
theorem group5283 : good archive 5283 24 := good_scan 5283 hs5283 proof5283.down
def hs5307 : List ℕ := [7, 15, 7, 10, 7, 7, 6, 7, 27, 0, 7, 15, 11528122, 63, 27, 7, 62, 63, 482, 10, 7, 15, 15, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5307 : PLift (scan archive 5307 hs5307 = true) := ⟨by decide +kernel⟩
theorem group5307 : good archive 5307 24 := good_scan 5307 hs5307 proof5307.down
def hs5331 : List ℕ := [7, 3902927, 226, 6, 7, 7, 11, 7, 7, 6, 11528122, 6, 1955, 7, 7, 7, 14, 215, 7, 766, 27, 1, 38, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5331 : PLift (scan archive 5331 hs5331 = true) := ⟨by decide +kernel⟩
theorem group5331 : good archive 5331 24 := good_scan 5331 hs5331 proof5331.down
def hs5355 : List ℕ := [2065443, 38, 1043343, 7, 6, 1, 7, 7, 15, 11, 278, 7815, 275, 6, 0, 7, 15, 7, 6, 50235, 7, 11, 15, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5355 : PLift (scan archive 5355 hs5355 = true) := ⟨by decide +kernel⟩
theorem group5355 : good archive 5355 24 := good_scan 5355 hs5355 proof5355.down
def hs5379 : List ℕ := [7, 11, 1203, 459, 83, 7, 7, 1659, 15, 14, 7, 0, 15, 7, 0, 6, 11, 14, 7, 27, 7, 63, 70805498, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5379 : PLift (scan archive 5379 hs5379 = true) := ⟨by decide +kernel⟩
theorem group5379 : good archive 5379 24 := good_scan 5379 hs5379 proof5379.down
def hs5403 : List ℕ := [7, 7, 15, 7, 61379, 203, 4059, 7, 35, 27243447, 5, 38, 38, 11, 14, 6, 23, 562, 47, 6, 6, 218, 278, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5403 : PLift (scan archive 5403 hs5403 = true) := ⟨by decide +kernel⟩
theorem group5403 : good archive 5403 24 := good_scan 5403 hs5403 proof5403.down
def hs5427 : List ℕ := [1347, 6, 7, 15, 6, 219, 7, 3419, 23, 39, 0, 69183, 1655, 7, 7, 1, 21598, 335, 74, 7, 11, 707, 7, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5427 : PLift (scan archive 5427 hs5427 = true) := ⟨by decide +kernel⟩
theorem group5427 : good archive 5427 24 := good_scan 5427 hs5427 proof5427.down
def hs5451 : List ℕ := [10, 11, 7, 7, 16187, 15, 22, 7, 8188043123573664767, 38, 0, 7, 0, 7, 38, 7, 11, 11, 35, 27, 7, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5451 : PLift (scan archive 5451 hs5451 = true) := ⟨by decide +kernel⟩
theorem group5451 : good archive 5451 24 := good_scan 5451 hs5451 proof5451.down
def hs5475 : List ℕ := [87513334, 7, 7, 15, 3320223, 38, 10, 394, 1047, 7, 707, 40384715, 2603, 15, 7, 23, 63, 7, 26, 10, 11, 14, 1895, 2986]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5475 : PLift (scan archive 5475 hs5475 = true) := ⟨by decide +kernel⟩
theorem group5475 : good archive 5475 24 := good_scan 5475 hs5475 proof5475.down
def hs5499 : List ℕ := [1, 6, 7, 6, 87, 27, 59, 6, 275, 75, 6, 22, 7, 58035, 11, 27, 7, 7, 6, 7, 6, 87513334, 58, 87]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5499 : PLift (scan archive 5499 hs5499 = true) := ⟨by decide +kernel⟩
theorem group5499 : good archive 5499 24 := good_scan 5499 hs5499 proof5499.down
def hs5523 : List ℕ := [279, 15, 7, 33743, 11, 7, 719, 167, 11, 7, 7, 10, 86, 262, 6, 59, 75, 95, 7, 6, 7, 35, 1, 562]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5523 : PLift (scan archive 5523 hs5523 = true) := ⟨by decide +kernel⟩
theorem group5523 : good archive 5523 24 := good_scan 5523 hs5523 proof5523.down
def hs5547 : List ℕ := [23, 22, 10, 278, 6, 698, 11, 23, 7, 2043, 22, 7, 15, 107, 15, 15, 6, 6, 23, 6, 10, 6, 279, 11847]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5547 : PLift (scan archive 5547 hs5547 = true) := ⟨by decide +kernel⟩
theorem group5547 : good archive 5547 24 := good_scan 5547 hs5547 proof5547.down
def hs5571 : List ℕ := [35, 83, 6, 10, 179, 26, 23, 11490927, 6, 6, 87, 899, 87, 7, 46, 327, 10, 7, 34, 7, 7, 94, 3555, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5571 : PLift (scan archive 5571 hs5571 = true) := ⟨by decide +kernel⟩
theorem group5571 : good archive 5571 24 := good_scan 5571 hs5571 proof5571.down
def hs5595 : List ℕ := [21418, 10, 11, 10, 848354735, 15, 6, 11, 7, 14, 10, 4779, 187743, 803, 7, 7, 35, 15, 147, 11, 5099, 10, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5595 : PLift (scan archive 5595 hs5595 = true) := ⟨by decide +kernel⟩
theorem group5595 : good archive 5595 24 := good_scan 5595 hs5595 proof5595.down
def hs5619 : List ℕ := [37607, 278, 22, 6, 7, 15, 15, 7, 7, 7, 562, 87, 22, 35, 6, 478, 0, 7, 59, 7, 11, 11, 15, 3575]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5619 : PLift (scan archive 5619 hs5619 = true) := ⟨by decide +kernel⟩
theorem group5619 : good archive 5619 24 := good_scan 5619 hs5619 proof5619.down
def hs5643 : List ℕ := [7, 38, 7418, 14, 7, 47, 11, 10215, 9279, 7, 46, 6, 6, 15, 7, 7, 7, 14, 146, 7, 11, 6, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5643 : PLift (scan archive 5643 hs5643 = true) := ⟨by decide +kernel⟩
theorem group5643 : good archive 5643 24 := good_scan 5643 hs5643 proof5643.down
def hs5667 : List ℕ := [27, 7, 23, 0, 6, 15, 7, 118, 11, 7, 119, 7, 7, 7, 15, 10, 46, 68106203, 7, 1438, 23, 6, 6375, 413615]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5667 : PLift (scan archive 5667 hs5667 = true) := ⟨by decide +kernel⟩
theorem group5667 : good archive 5667 24 := good_scan 5667 hs5667 proof5667.down
def hs5691 : List ℕ := [6, 143, 75, 1347, 87513334, 675, 7, 7, 23, 7, 347502687, 1, 7, 227, 7479, 10, 6, 6, 15, 7, 15, 0, 18959, 4307]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5691 : PLift (scan archive 5691 hs5691 = true) := ⟨by decide +kernel⟩
theorem group5691 : good archive 5691 24 := good_scan 5691 hs5691 proof5691.down
def hs5715 : List ℕ := [82, 2062, 167, 7, 15, 11, 35039, 7082, 7, 5, 11, 15, 26, 7, 2447, 14, 1, 39, 7, 9599, 197143559, 7, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5715 : PLift (scan archive 5715 hs5715 = true) := ⟨by decide +kernel⟩
theorem group5715 : good archive 5715 24 := good_scan 5715 hs5715 proof5715.down
def hs5739 : List ℕ := [6, 7, 7, 22, 59, 75, 14, 818, 7, 7, 15, 15, 11, 10, 6, 7, 7, 447, 6, 7, 107, 10215, 159, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5739 : PLift (scan archive 5739 hs5739 = true) := ⟨by decide +kernel⟩
theorem group5739 : good archive 5739 24 := good_scan 5739 hs5739 proof5739.down
def hs5763 : List ℕ := [35, 11, 7, 62, 6, 7, 514, 2273734487, 8595, 7, 262, 23, 146550688875, 11, 1, 7, 11, 0, 7, 27, 23, 2426, 14, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5763 : PLift (scan archive 5763 hs5763 = true) := ⟨by decide +kernel⟩
theorem group5763 : good archive 5763 24 := good_scan 5763 hs5763 proof5763.down
def hs5787 : List ℕ := [11, 6, 7, 15, 316587298, 3495, 4138059, 10, 7, 1895, 7, 7925879, 11, 7, 27, 23, 6, 7, 7, 11, 11, 39, 1, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5787 : PLift (scan archive 5787 hs5787 = true) := ⟨by decide +kernel⟩
theorem group5787 : good archive 5787 24 := good_scan 5787 hs5787 proof5787.down
def hs5811 : List ℕ := [11, 7, 25295, 26, 15, 35, 0, 11, 206, 255, 22, 6, 6, 34, 85568579, 563, 7, 15, 7, 167, 1043271183, 122, 7, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5811 : PLift (scan archive 5811 hs5811 = true) := ⟨by decide +kernel⟩
theorem group5811 : good archive 5811 24 := good_scan 5811 hs5811 proof5811.down
def hs5835 : List ℕ := [58, 7, 255059, 9271547, 6, 1, 6, 1, 7, 6, 6, 167, 7, 7, 15, 2192726, 35, 263, 7, 75, 7, 7, 6, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5835 : PLift (scan archive 5835 hs5835 = true) := ⟨by decide +kernel⟩
theorem group5835 : good archive 5835 24 := good_scan 5835 hs5835 proof5835.down
def hs5859 : List ℕ := [23, 7, 15, 204191674, 562, 7, 7, 87, 3242, 47, 11, 11, 14, 35, 7, 1347, 6, 6, 5639, 7, 114132469455, 7, 6, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5859 : PLift (scan archive 5859 hs5859 = true) := ⟨by decide +kernel⟩
theorem group5859 : good archive 5859 24 := good_scan 5859 hs5859 proof5859.down
def hs5883 : List ℕ := [265715, 899, 11, 903447, 6, 7, 4059, 613082, 11, 322815, 3602151845014, 4875, 2273734487, 1351779, 4703, 39, 87, 6, 35, 698, 63, 27, 215, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5883 : PLift (scan archive 5883 hs5883 = true) := ⟨by decide +kernel⟩
theorem group5883 : good archive 5883 24 := good_scan 5883 hs5883 proof5883.down
def hs5907 : List ℕ := [503, 7, 10942827, 6, 59, 15383, 7, 23, 6, 7, 58, 11, 0, 1, 15, 15, 7, 7, 35, 6, 7, 7, 15, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5907 : PLift (scan archive 5907 hs5907 = true) := ⟨by decide +kernel⟩
theorem group5907 : good archive 5907 24 := good_scan 5907 hs5907 proof5907.down
def hs5931 : List ℕ := [27, 6, 7, 33865787223, 0, 27, 515, 7, 7, 106, 7, 759, 1655, 5927, 296807354, 7, 11, 11, 227, 122, 7, 121479795, 1, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5931 : PLift (scan archive 5931 hs5931 = true) := ⟨by decide +kernel⟩
theorem group5931 : good archive 5931 24 := good_scan 5931 hs5931 proof5931.down
def hs5955 : List ℕ := [7, 14, 7, 12227, 7, 7, 7, 7, 7, 11, 7, 7, 6, 7, 7, 1, 6, 6, 23, 7, 63, 39, 10, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5955 : PLift (scan archive 5955 hs5955 = true) := ⟨by decide +kernel⟩
theorem group5955 : good archive 5955 24 := good_scan 5955 hs5955 proof5955.down
def hs5979 : List ℕ := [14, 255, 27, 7, 82, 1, 6, 205294, 35, 7, 803, 7, 10, 534334, 53426, 26, 15, 7, 59, 567, 7, 14, 7, 35]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5979 : PLift (scan archive 5979 hs5979 = true) := ⟨by decide +kernel⟩
theorem group5979 : good archive 5979 24 := good_scan 5979 hs5979 proof5979.down
def hs6003 : List ℕ := [11, 14, 0, 7, 38, 11, 34, 7, 15, 7, 303, 26, 483, 15, 275, 15, 7479, 10, 11, 7, 15, 278, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6003 : PLift (scan archive 6003 hs6003 = true) := ⟨by decide +kernel⟩
theorem group6003 : good archive 6003 24 := good_scan 6003 hs6003 proof6003.down
def hs6027 : List ℕ := [6, 1, 7, 4199, 6, 11, 22, 0, 7, 7, 11, 383, 10, 278, 7, 15, 1, 1187, 7, 10959, 6, 7, 119, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6027 : PLift (scan archive 6027 hs6027 = true) := ⟨by decide +kernel⟩
theorem group6027 : good archive 6027 24 := good_scan 6027 hs6027 proof6027.down
def hs6051 : List ℕ := [15, 291663802, 7, 27, 143, 7, 7, 1955, 35, 2876607, 6037166, 6, 975, 38, 27, 14, 7, 99119, 14, 7, 8003, 2342, 26, 159]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6051 : PLift (scan archive 6051 hs6051 = true) := ⟨by decide +kernel⟩
theorem group6051 : good archive 6051 24 := good_scan 6051 hs6051 proof6051.down
def hs6075 : List ℕ := [7, 3695, 35, 95, 122447, 1, 38, 1, 11, 7, 7, 23, 11, 6, 539, 22, 35, 539, 7, 7, 1351779, 7119, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6075 : PLift (scan archive 6075 hs6075 = true) := ⟨by decide +kernel⟩
theorem group6075 : good archive 6075 24 := good_scan 6075 hs6075 proof6075.down
def hs6099 : List ℕ := [14, 7, 14, 7, 23, 7, 7, 29482, 1, 7, 7, 7, 7, 7, 7, 7, 1215, 11, 299, 459, 7, 1, 11, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6099 : PLift (scan archive 6099 hs6099 = true) := ⟨by decide +kernel⟩
theorem group6099 : good archive 6099 24 := good_scan 6099 hs6099 proof6099.down
def hs6123 : List ℕ := [34, 15, 35, 6, 269735, 7, 718, 2065997315, 59, 7, 11, 39, 11, 35, 35, 7, 15, 7, 7, 13742, 23, 7, 11, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6123 : PLift (scan archive 6123 hs6123 = true) := ⟨by decide +kernel⟩
theorem group6123 : good archive 6123 24 := good_scan 6123 hs6123 proof6123.down
def hs6147 : List ℕ := [2614, 38, 7, 52715, 7, 1, 1, 15, 7, 62, 45755, 66374703, 7, 6, 6, 3107, 11, 75, 7, 167, 15, 39, 6, 59]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6147 : PLift (scan archive 6147 hs6147 = true) := ⟨by decide +kernel⟩
theorem group6147 : good archive 6147 24 := good_scan 6147 hs6147 proof6147.down
def hs6171 : List ℕ := [7, 2458, 7, 74, 39, 11847, 7, 395, 94, 0, 7, 7, 23, 63, 7, 7, 22, 7, 34, 27, 159, 7, 7, 27]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6171 : PLift (scan archive 6171 hs6171 = true) := ⟨by decide +kernel⟩
theorem group6171 : good archive 6171 24 := good_scan 6171 hs6171 proof6171.down
def hs6195 : List ℕ := [6, 23, 1007, 15, 59, 215, 75, 25967, 47, 6, 15, 11, 11, 22, 359, 82, 58, 7, 147, 46, 6, 6, 14, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6195 : PLift (scan archive 6195 hs6195 = true) := ⟨by decide +kernel⟩
theorem group6195 : good archive 6195 24 := good_scan 6195 hs6195 proof6195.down
def hs6219 : List ℕ := [179, 6, 15, 14, 10, 7, 7, 1239, 7, 14, 1, 7, 10, 1, 7, 14, 7, 23, 1187, 7, 15, 7, 262, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6219 : PLift (scan archive 6219 hs6219 = true) := ⟨by decide +kernel⟩
theorem group6219 : good archive 6219 24 := good_scan 6219 hs6219 proof6219.down
def hs6243 : List ℕ := [5327, 1, 27, 279, 4175, 2207, 4079, 138759, 45615, 7, 23, 14, 15, 7, 22, 6, 6, 1, 15, 15, 39, 10, 6, 747]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6243 : PLift (scan archive 6243 hs6243 = true) := ⟨by decide +kernel⟩
theorem group6243 : good archive 6243 24 := good_scan 6243 hs6243 proof6243.down
def hs6267 : List ℕ := [15, 15, 7, 38, 1380467, 14, 15, 1, 11, 118, 11, 35, 178, 315, 86, 4947, 7, 7, 4619, 423, 7, 11, 1127, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6267 : PLift (scan archive 6267 hs6267 = true) := ⟨by decide +kernel⟩
theorem group6267 : good archive 6267 24 := good_scan 6267 hs6267 proof6267.down
def hs6291 : List ℕ := [7, 7, 11, 6, 2906, 23, 0, 7, 27, 167, 7, 45635, 7, 48675, 7, 7, 7, 7, 1322, 36109563, 7, 42815, 14, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6291 : PLift (scan archive 6291 hs6291 = true) := ⟨by decide +kernel⟩
theorem group6291 : good archive 6291 24 := good_scan 6291 hs6291 proof6291.down
def hs6315 : List ℕ := [1623, 6, 7, 195, 23, 278, 34, 15, 47, 6, 6, 59, 14, 83, 843, 1, 1, 27, 6, 59, 11, 7, 11, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6315 : PLift (scan archive 6315 hs6315 = true) := ⟨by decide +kernel⟩
theorem group6315 : good archive 6315 24 := good_scan 6315 hs6315 proof6315.down
def hs6339 : List ℕ := [7, 7, 1, 0, 159, 7, 6, 423, 9814847, 18827038, 7, 1370199, 0, 11, 35, 1, 143, 14, 15, 7, 7, 11, 35, 614]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6339 : PLift (scan archive 6339 hs6339 = true) := ⟨by decide +kernel⟩
theorem group6339 : good archive 6339 24 := good_scan 6339 hs6339 proof6339.down
def hs6363 : List ℕ := [35, 6, 11, 7, 10, 6, 7, 278, 167, 11093175, 23, 4275, 7, 14, 15, 34718, 7, 197143559, 303, 59, 7, 562, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6363 : PLift (scan archive 6363 hs6363 = true) := ⟨by decide +kernel⟩
theorem group6363 : good archive 6363 24 := good_scan 6363 hs6363 proof6363.down
def hs6387 : List ℕ := [27, 14, 1, 1306, 59, 7, 35, 35, 7, 7, 11, 35, 11, 13882887, 7, 7, 75, 11, 15, 75, 27, 7, 63, 1715]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6387 : PLift (scan archive 6387 hs6387 = true) := ⟨by decide +kernel⟩
theorem group6387 : good archive 6387 24 := good_scan 6387 hs6387 proof6387.down
def hs6411 : List ℕ := [1, 7, 11, 524116527, 1, 7, 887, 11, 10, 11, 6, 23, 119, 15, 27, 15, 7, 11, 47, 38, 1, 6, 17282, 87323]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6411 : PLift (scan archive 6411 hs6411 = true) := ⟨by decide +kernel⟩
theorem group6411 : good archive 6411 24 := good_scan 6411 hs6411 proof6411.down
def hs6435 : List ℕ := [1, 44379, 1, 34634, 6, 15, 7, 7, 1, 1, 7, 483, 17282, 35, 159, 7, 7, 7, 7, 118, 47, 38, 277367, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6435 : PLift (scan archive 6435 hs6435 = true) := ⟨by decide +kernel⟩
theorem group6435 : good archive 6435 24 := good_scan 6435 hs6435 proof6435.down
def hs6459 : List ℕ := [1791567435, 7, 7, 423, 7, 26, 6, 47, 47, 7, 15, 10, 147, 0, 23, 59, 7, 676415, 1514, 7, 10, 386, 7, 219]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6459 : PLift (scan archive 6459 hs6459 = true) := ⟨by decide +kernel⟩
theorem group6459 : good archive 6459 24 := good_scan 6459 hs6459 proof6459.down
def hs6483 : List ℕ := [82, 27998919, 119, 26, 7, 10, 6, 6, 7, 7, 7, 2066, 7, 22, 27, 1, 38, 11, 11, 26, 6, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6483 : PLift (scan archive 6483 hs6483 = true) := ⟨by decide +kernel⟩
theorem group6483 : good archive 6483 24 := good_scan 6483 hs6483 proof6483.down
def hs6507 : List ℕ := [11, 459, 7, 7, 75, 6, 7, 1, 7, 185510115, 48267, 4006539, 119, 11, 87, 91443755, 15, 7, 7, 15, 107, 15, 23194, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6507 : PLift (scan archive 6507 hs6507 = true) := ⟨by decide +kernel⟩
theorem group6507 : good archive 6507 24 := good_scan 6507 hs6507 proof6507.down
def hs6531 : List ℕ := [1, 143, 62, 7, 29038, 39, 17415, 63, 6, 7, 483, 7, 422, 9035, 22, 1, 147, 123, 27, 27, 7, 27, 11, 843]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6531 : PLift (scan archive 6531 hs6531 = true) := ⟨by decide +kernel⟩
theorem group6531 : good archive 6531 24 := good_scan 6531 hs6531 proof6531.down
def hs6555 : List ℕ := [27, 11, 39, 23, 26, 42982, 227, 7, 23, 95, 278, 10, 1347, 7, 15, 7, 179, 7, 130787, 23, 10, 38, 7, 219]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6555 : PLift (scan archive 6555 hs6555 = true) := ⟨by decide +kernel⟩
theorem group6555 : good archive 6555 24 := good_scan 6555 hs6555 proof6555.down
def hs6579 : List ℕ := [48267, 11, 11, 23, 10943, 863, 10762, 10, 6, 7, 7, 27, 7, 7, 203, 26, 6, 15, 5, 6, 5219, 159, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6579 : PLift (scan archive 6579 hs6579 = true) := ⟨by decide +kernel⟩
theorem group6579 : good archive 6579 24 := good_scan 6579 hs6579 proof6579.down
def hs6603 : List ℕ := [14, 46, 7, 59, 539, 41775, 47, 10, 256923, 1, 6, 7, 7, 10, 95, 395, 35, 11, 35, 3695, 15, 7, 27, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6603 : PLift (scan archive 6603 hs6603 = true) := ⟨by decide +kernel⟩
theorem group6603 : good archive 6603 24 := good_scan 6603 hs6603 proof6603.down
def hs6627 : List ℕ := [11, 1, 587, 7, 6, 7, 7, 27, 22, 0, 7, 7, 7, 47, 1503, 6, 14, 11, 22998255, 83, 2019, 6, 7, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6627 : PLift (scan archive 6627 hs6627 = true) := ⟨by decide +kernel⟩
theorem group6627 : good archive 6627 24 := good_scan 6627 hs6627 proof6627.down
def hs6651 : List ℕ := [6, 41715, 34, 7, 7, 35, 7, 7, 23, 22, 567, 7, 7, 3579, 1, 147, 58, 1, 6, 27, 35, 6, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6651 : PLift (scan archive 6651 hs6651 = true) := ⟨by decide +kernel⟩
theorem group6651 : good archive 6651 24 := good_scan 6651 hs6651 proof6651.down
def hs6675 : List ℕ := [135, 6, 1, 63, 34, 63, 14, 82, 7, 7, 10, 255, 6082, 95435, 7, 6, 59, 27, 23, 2043, 11, 6, 11, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6675 : PLift (scan archive 6675 hs6675 = true) := ⟨by decide +kernel⟩
theorem group6675 : good archive 6675 24 := good_scan 6675 hs6675 proof6675.down
def hs6699 : List ℕ := [6, 135, 7, 7, 44007, 15, 0, 915, 38, 7, 7, 7, 7, 83, 15, 7, 15, 95, 89456559914254265755215, 7, 7, 6, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6699 : PLift (scan archive 6699 hs6699 = true) := ⟨by decide +kernel⟩
theorem group6699 : good archive 6699 24 := good_scan 6699 hs6699 proof6699.down
def hs6723 : List ℕ := [6, 23, 6, 6, 7, 2267722, 11, 11, 7, 1, 0, 0, 10, 7, 7, 5774, 7, 6, 10, 7, 15, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6723 : PLift (scan archive 6723 hs6723 = true) := ⟨by decide +kernel⟩
theorem group6723 : good archive 6723 24 := good_scan 6723 hs6723 proof6723.down
def hs6747 : List ℕ := [15, 15, 134, 7, 143, 1094, 6, 6, 15, 14, 7, 27, 11, 39, 7, 0, 7, 7, 46, 7, 10970226416915, 6, 23, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6747 : PLift (scan archive 6747 hs6747 = true) := ⟨by decide +kernel⟩
theorem group6747 : good archive 6747 24 := good_scan 6747 hs6747 proof6747.down
def hs6771 : List ℕ := [1, 219, 35, 7, 7, 15178, 11, 40958, 83, 1623, 11, 2079, 7, 34, 879, 7, 475142, 59, 6, 6, 11, 23, 1143, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6771 : PLift (scan archive 6771 hs6771 = true) := ⟨by decide +kernel⟩
theorem group6771 : good archive 6771 24 := good_scan 6771 hs6771 proof6771.down
def hs6795 : List ℕ := [14, 35, 1, 0, 6, 920741439, 6, 122, 7, 27, 6, 14, 6, 7, 7, 47, 1, 39, 95, 11, 8026, 15, 22, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6795 : PLift (scan archive 6795 hs6795 = true) := ⟨by decide +kernel⟩
theorem group6795 : good archive 6795 24 := good_scan 6795 hs6795 proof6795.down
def hs6819 : List ℕ := [6503, 512783, 2546043, 73174, 6, 7, 6519, 2499, 629328423, 11, 82, 1, 227, 11, 15, 7, 11, 11, 322815, 11, 35, 862, 39, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6819 : PLift (scan archive 6819 hs6819 = true) := ⟨by decide +kernel⟩
theorem group6819 : good archive 6819 24 := good_scan 6819 hs6819 proof6819.down
def hs6843 : List ℕ := [27, 167, 26, 23, 227, 9989319, 123, 0, 11, 7, 7, 7, 202598135, 999, 3567, 7, 7, 3467, 166, 95, 7, 7, 11, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6843 : PLift (scan archive 6843 hs6843 = true) := ⟨by decide +kernel⟩
theorem group6843 : good archive 6843 24 := good_scan 6843 hs6843 proof6843.down
def hs6867 : List ℕ := [7, 7, 7, 179, 95, 63, 254, 10, 15, 27, 75075, 6, 15, 7, 7, 422, 7, 7, 14, 12819495, 15, 125843, 34, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6867 : PLift (scan archive 6867 hs6867 = true) := ⟨by decide +kernel⟩
theorem group6867 : good archive 6867 24 := good_scan 6867 hs6867 proof6867.down
def hs6891 : List ℕ := [11, 7, 423, 10, 15, 23, 26, 47, 11, 7, 92999, 22, 15, 2247, 11, 11, 7, 47, 27, 7, 23, 0, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6891 : PLift (scan archive 6891 hs6891 = true) := ⟨by decide +kernel⟩
theorem group6891 : good archive 6891 24 := good_scan 6891 hs6891 proof6891.down
def hs6915 : List ℕ := [11, 7, 7, 123, 35, 11, 7, 7, 4875, 7, 179, 27, 15, 14, 143, 22, 7, 48719, 11, 935, 1, 6, 14, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6915 : PLift (scan archive 6915 hs6915 = true) := ⟨by decide +kernel⟩
theorem group6915 : good archive 6915 24 := good_scan 6915 hs6915 proof6915.down
def hs6939 : List ℕ := [6, 7, 10647, 22, 119, 23, 221333579, 7, 7, 0, 10, 7, 1347, 143, 27, 26, 11, 15, 118, 7, 7, 4, 6719, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6939 : PLift (scan archive 6939 hs6939 = true) := ⟨by decide +kernel⟩
theorem group6939 : good archive 6939 24 := good_scan 6939 hs6939 proof6939.down
def hs6963 : List ℕ := [7, 46, 387, 15, 38, 7, 7, 1, 7, 15, 6, 11, 2363, 34, 5319, 10, 38, 1382303, 11, 7, 663, 15, 278, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6963 : PLift (scan archive 6963 hs6963 = true) := ⟨by decide +kernel⟩
theorem group6963 : good archive 6963 24 := good_scan 6963 hs6963 proof6963.down
def hs6987 : List ℕ := [7, 22, 7, 6, 23, 446, 10, 95, 15, 167, 7, 23, 2207, 7, 35079, 1, 2999, 39, 394, 63, 207, 107, 1643, 143]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6987 : PLift (scan archive 6987 hs6987 = true) := ⟨by decide +kernel⟩
theorem group6987 : good archive 6987 24 := good_scan 6987 hs6987 proof6987.down
def hs7011 : List ℕ := [6, 10, 142, 195, 87513334, 27, 1, 7, 7, 1, 94, 7, 1282, 1, 39, 26, 94, 47, 423279, 7, 1821983315, 15, 15, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7011 : PLift (scan archive 7011 hs7011 = true) := ⟨by decide +kernel⟩
theorem group7011 : good archive 7011 24 := good_scan 7011 hs7011 proof7011.down
def hs7035 : List ℕ := [94, 6, 166, 7, 95, 74, 23, 31565559, 11, 11, 7, 7, 7, 7, 7, 23, 5906, 527, 6915, 7, 6, 1, 75, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7035 : PLift (scan archive 7035 hs7035 = true) := ⟨by decide +kernel⟩
theorem group7035 : good archive 7035 24 := good_scan 7035 hs7035 proof7035.down
def hs7059 : List ℕ := [35, 6, 256923, 16462, 1, 35, 6, 459, 1007, 387, 59, 7, 6, 6, 6, 0, 6, 7, 59, 5459, 7, 1, 6, 0]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7059 : PLift (scan archive 7059 hs7059 = true) := ⟨by decide +kernel⟩
theorem group7059 : good archive 7059 24 := good_scan 7059 hs7059 proof7059.down
def hs7083 : List ℕ := [7, 7, 7, 2890935, 11, 39, 16527, 7, 138003, 6, 23, 135, 6, 11, 38, 7, 1, 6, 1, 303334, 7, 10, 1370490205803, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7083 : PLift (scan archive 7083 hs7083 = true) := ⟨by decide +kernel⟩
theorem group7083 : good archive 7083 24 := good_scan 7083 hs7083 proof7083.down
def hs7107 : List ℕ := [7, 4035, 7, 67834715, 35, 14, 10, 46, 7, 51994, 18207, 7, 23, 935, 7, 7, 7, 11, 1, 7, 10, 7, 7, 7418]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7107 : PLift (scan archive 7107 hs7107 = true) := ⟨by decide +kernel⟩
theorem group7107 : good archive 7107 24 := good_scan 7107 hs7107 proof7107.down
def hs7131 : List ℕ := [7, 14, 80463, 27, 1, 23435, 15, 6, 1187, 7, 23, 819, 75, 7, 11, 11, 0, 7, 147, 11, 15, 11, 447, 1019]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7131 : PLift (scan archive 7131 hs7131 = true) := ⟨by decide +kernel⟩
theorem group7131 : good archive 7131 24 := good_scan 7131 hs7131 proof7131.down
def hs7155 : List ℕ := [0, 15, 719, 14, 7, 1, 1, 15, 1, 27, 47, 143, 6, 95, 7, 23, 7, 119, 303, 6, 6, 405733655, 7, 1374203]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7155 : PLift (scan archive 7155 hs7155 = true) := ⟨by decide +kernel⟩
theorem group7155 : good archive 7155 24 := good_scan 7155 hs7155 proof7155.down
def hs7179 : List ℕ := [7, 22, 1, 178, 75, 15, 14, 6, 23, 11, 7, 59, 1, 14, 7, 122, 1143, 1, 26, 3449527967, 15, 7, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7179 : PLift (scan archive 7179 hs7179 = true) := ⟨by decide +kernel⟩
theorem group7179 : good archive 7179 24 := good_scan 7179 hs7179 proof7179.down
def hs7203 : List ℕ := [7, 75, 6, 75, 7, 83, 14, 7, 1, 147, 7, 11, 202598135, 7, 6, 7, 6, 7, 14, 7, 35, 10, 298, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7203 : PLift (scan archive 7203 hs7203 = true) := ⟨by decide +kernel⟩
theorem group7203 : good archive 7203 24 := good_scan 7203 hs7203 proof7203.down
def hs7227 : List ℕ := [15, 6, 15, 11, 1, 74, 7, 7, 95, 15, 6, 14, 167, 15, 7, 58, 11, 1124295, 542, 35, 1, 14, 7, 83]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7227 : PLift (scan archive 7227 hs7227 = true) := ⟨by decide +kernel⟩
theorem group7227 : good archive 7227 24 := good_scan 7227 hs7227 proof7227.down
def hs7251 : List ℕ := [83, 8482, 7, 10, 15, 7, 35, 1380467, 107, 10, 205215, 26, 7, 123, 218, 6, 7, 7, 22, 10, 6, 6, 7, 35]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7251 : PLift (scan archive 7251 hs7251 = true) := ⟨by decide +kernel⟩
theorem group7251 : good archive 7251 24 := good_scan 7251 hs7251 proof7251.down
def hs7275 : List ℕ := [14, 107, 7, 27, 10, 35, 46, 1347, 7, 23387087, 7, 107, 14, 322815, 45171719, 238851879, 7, 46, 7, 15, 7, 7, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7275 : PLift (scan archive 7275 hs7275 = true) := ⟨by decide +kernel⟩
theorem group7275 : good archive 7275 24 := good_scan 7275 hs7275 proof7275.down
def hs7299 : List ℕ := [26, 39, 11, 7, 27998919, 11, 0, 47, 1592147255, 7, 7, 1514, 167, 3575, 7, 15, 6, 7, 608469322, 2614, 6, 11, 6, 102959]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7299 : PLift (scan archive 7299 hs7299 = true) := ⟨by decide +kernel⟩
theorem group7299 : good archive 7299 24 := good_scan 7299 hs7299 proof7299.down
def hs7323 : List ℕ := [7, 39, 7, 6, 15, 11, 7, 59, 7, 7, 9875, 9442, 10, 15, 1, 1, 10, 14, 1, 15, 11, 7, 6, 27]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7323 : PLift (scan archive 7323 hs7323 = true) := ⟨by decide +kernel⟩
theorem group7323 : good archive 7323 24 := good_scan 7323 hs7323 proof7323.down
def hs7347 : List ℕ := [6, 7, 7, 10215, 1, 27, 6375, 283420107, 7, 30563979, 555, 15, 1, 7, 7, 7, 7, 15, 6, 18959, 7, 7, 39, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7347 : PLift (scan archive 7347 hs7347 = true) := ⟨by decide +kernel⟩
theorem group7347 : good archive 7347 24 := good_scan 7347 hs7347 proof7347.down
def hs7371 : List ℕ := [15, 119, 27, 0, 35, 447, 1655, 1, 123, 2273734487, 7, 35, 1, 6, 7, 178, 7, 4023, 7667, 11, 6, 7, 59, 143]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7371 : PLift (scan archive 7371 hs7371 = true) := ⟨by decide +kernel⟩
theorem group7371 : good archive 7371 24 := good_scan 7371 hs7371 proof7371.down
def hs7395 : List ℕ := [86, 7, 11, 0, 7, 7, 119, 39, 10, 22, 392542, 39, 7, 135, 15, 7, 6, 14, 7, 7, 39, 7, 10, 46]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7395 : PLift (scan archive 7395 hs7395 = true) := ⟨by decide +kernel⟩
theorem group7395 : good archive 7395 24 := good_scan 7395 hs7395 proof7395.down
def hs7419 : List ℕ := [23, 39, 7, 11, 7, 63, 7, 0, 7, 27, 11, 8039428886833743, 14, 1, 244798, 46, 7, 63, 295103, 10, 23, 38, 10, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7419 : PLift (scan archive 7419 hs7419 = true) := ⟨by decide +kernel⟩
theorem group7419 : good archive 7419 24 := good_scan 7419 hs7419 proof7419.down
def hs7443 : List ℕ := [27, 7, 1, 47, 278, 7, 6, 11, 6, 11, 7, 11, 278, 7, 11, 11, 6, 26, 59, 7, 478846, 7, 7, 83]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7443 : PLift (scan archive 7443 hs7443 = true) := ⟨by decide +kernel⟩
theorem group7443 : good archive 7443 24 := good_scan 7443 hs7443 proof7443.down
def hs7467 : List ℕ := [119, 2183, 7, 6, 7, 4259, 7, 447, 6, 1, 6, 15, 327, 15, 38, 10, 195, 7, 15, 37607, 23, 887, 34, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7467 : PLift (scan archive 7467 hs7467 = true) := ⟨by decide +kernel⟩
theorem group7467 : good archive 7467 24 := good_scan 7467 hs7467 proof7467.down
def hs7491 : List ℕ := [6, 15, 7, 7, 179, 2463, 7, 7, 6, 86, 6, 98207, 0, 11, 265715, 7, 7, 11, 87, 23, 7, 22, 7, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7491 : PLift (scan archive 7491 hs7491 = true) := ⟨by decide +kernel⟩
theorem group7491 : good archive 7491 24 := good_scan 7491 hs7491 proof7491.down
def hs7515 : List ℕ := [75, 6, 7, 7, 7, 42982, 1763, 7418, 14, 6, 1403, 7, 7, 7, 7, 23, 22, 6, 23, 6, 0, 7, 11, 63]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7515 : PLift (scan archive 7515 hs7515 = true) := ⟨by decide +kernel⟩
theorem group7515 : good archive 7515 24 := good_scan 7515 hs7515 proof7515.down
def hs7539 : List ℕ := [215, 14, 7, 15, 1347, 1, 6, 7, 7, 23, 11, 15, 7, 77107406, 6, 11, 7, 1859, 13086519, 7, 455, 7, 47, 24287]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7539 : PLift (scan archive 7539 hs7539 = true) := ⟨by decide +kernel⟩
theorem group7539 : good archive 7539 24 := good_scan 7539 hs7539 proof7539.down
def hs7563 : List ℕ := [59, 1, 7, 6, 7, 792519, 7, 7, 7, 1, 64819187, 4875, 6, 539, 11, 63, 5327, 7, 7, 7, 503, 23, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7563 : PLift (scan archive 7563 hs7563 = true) := ⟨by decide +kernel⟩
theorem group7563 : good archive 7563 24 := good_scan 7563 hs7563 proof7563.down
def hs7587 : List ℕ := [7, 63, 7, 1, 8147, 1, 7, 6, 6, 63, 14, 7, 7, 15, 15, 15, 15, 34568103, 35, 78766, 7, 6375, 226, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7587 : PLift (scan archive 7587 hs7587 = true) := ⟨by decide +kernel⟩
theorem group7587 : good archive 7587 24 := good_scan 7587 hs7587 proof7587.down
def hs7611 : List ℕ := [7, 167, 6, 9039, 6, 107, 135, 7, 7, 46, 23, 7, 7, 6, 6, 7, 23, 7, 27, 10, 7, 11, 6, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7611 : PLift (scan archive 7611 hs7611 = true) := ⟨by decide +kernel⟩
theorem group7611 : good archive 7611 24 := good_scan 7611 hs7611 proof7611.down
def hs7635 : List ℕ := [63, 1295, 47, 7, 7, 7, 7, 22, 7, 22, 7, 7, 14, 7, 1621772675, 58, 143, 7, 7, 6506, 7, 15, 119, 899]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7635 : PLift (scan archive 7635 hs7635 = true) := ⟨by decide +kernel⟩
theorem group7635 : good archive 7635 24 := good_scan 7635 hs7635 proof7635.down
def hs7659 : List ℕ := [82, 7, 15, 1, 7, 12747, 7, 526, 38, 7, 288828963, 0, 106, 6, 7, 15, 298, 20494, 7, 7, 7, 22, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7659 : PLift (scan archive 7659 hs7659 = true) := ⟨by decide +kernel⟩
theorem group7659 : good archive 7659 24 := good_scan 7659 hs7659 proof7659.down
def hs7683 : List ℕ := [6, 7, 23, 6, 7, 23, 11, 14, 328299, 9447, 6, 1, 266118298, 3202, 11, 6, 15, 6, 7, 7, 7, 6, 2603, 975]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7683 : PLift (scan archive 7683 hs7683 = true) := ⟨by decide +kernel⟩
theorem group7683 : good archive 7683 24 := good_scan 7683 hs7683 proof7683.down
def hs7707 : List ℕ := [7, 819, 23, 59, 7, 47, 87, 10, 1143, 7, 7, 46, 6, 15, 1127, 22, 7, 23, 6, 7, 707, 7, 39, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7707 : PLift (scan archive 7707 hs7707 = true) := ⟨by decide +kernel⟩
theorem group7707 : good archive 7707 24 := good_scan 7707 hs7707 proof7707.down
def hs7731 : List ℕ := [6, 11, 7, 134, 6, 11, 14, 15, 135, 15, 7, 6, 7, 59855, 7, 10, 7, 7, 7, 27, 1323, 7, 1, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7731 : PLift (scan archive 7731 hs7731 = true) := ⟨by decide +kernel⟩
theorem group7731 : good archive 7731 24 := good_scan 7731 hs7731 proof7731.down
def hs7755 : List ℕ := [623, 135, 35, 27, 34, 62, 83, 7, 23, 6, 5667275, 219, 346, 15, 7, 39, 7, 11, 95, 105035, 15, 6, 3902927, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7755 : PLift (scan archive 7755 hs7755 = true) := ⟨by decide +kernel⟩
theorem group7755 : good archive 7755 24 := good_scan 7755 hs7755 proof7755.down
def hs7779 : List ℕ := [7, 7, 7, 26, 7, 118479, 35, 59, 3335, 35, 1, 15, 14, 7, 11, 7, 39, 15, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7779 : PLift (scan archive 7779 hs7779 = true) := ⟨by decide +kernel⟩
theorem group7779 : good archive 7779 19 := good_scan 7779 hs7779 proof7779.down
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem coverage3 : good archive 3 7795 :=
  (good_join (good_join (good_join (good_join (good_join (good_join (good_join (good_join group3 group27) (good_join group51 (good_join group75 group99))) (good_join (good_join group123 group147) (good_join group171 (good_join group195 group219)))) (good_join (good_join (good_join group243 group267) (good_join group291 (good_join group315 group339))) (good_join (good_join group363 group387) (good_join group411 (good_join group435 group459))))) (good_join (good_join (good_join (good_join group483 group507) (good_join group531 (good_join group555 group579))) (good_join (good_join group603 group627) (good_join group651 (good_join group675 group699)))) (good_join (good_join (good_join group723 group747) (good_join group771 (good_join group795 group819))) (good_join (good_join group843 group867) (good_join group891 (good_join group915 group939)))))) (good_join (good_join (good_join (good_join (good_join group963 group987) (good_join group1011 (good_join group1035 group1059))) (good_join (good_join group1083 group1107) (good_join group1131 (good_join group1155 group1179)))) (good_join (good_join (good_join group1203 group1227) (good_join group1251 (good_join group1275 group1299))) (good_join (good_join group1323 group1347) (good_join group1371 (good_join group1395 group1419))))) (good_join (good_join (good_join (good_join group1443 group1467) (good_join group1491 (good_join group1515 group1539))) (good_join (good_join group1563 group1587) (good_join group1611 (good_join group1635 group1659)))) (good_join (good_join (good_join group1683 group1707) (good_join group1731 (good_join group1755 group1779))) (good_join (good_join group1803 (good_join group1827 group1851)) (good_join group1875 (good_join group1899 group1923))))))) (good_join (good_join (good_join (good_join (good_join (good_join group1947 group1971) (good_join group1995 (good_join group2019 group2043))) (good_join (good_join group2067 group2091) (good_join group2115 (good_join group2139 group2163)))) (good_join (good_join (good_join group2187 group2211) (good_join group2235 (good_join group2259 group2283))) (good_join (good_join group2307 group2331) (good_join group2355 (good_join group2379 group2403))))) (good_join (good_join (good_join (good_join group2427 group2451) (good_join group2475 (good_join group2499 group2523))) (good_join (good_join group2547 group2571) (good_join group2595 (good_join group2619 group2643)))) (good_join (good_join (good_join group2667 group2691) (good_join group2715 (good_join group2739 group2763))) (good_join (good_join group2787 group2811) (good_join group2835 (good_join group2859 group2883)))))) (good_join (good_join (good_join (good_join (good_join group2907 group2931) (good_join group2955 (good_join group2979 group3003))) (good_join (good_join group3027 group3051) (good_join group3075 (good_join group3099 group3123)))) (good_join (good_join (good_join group3147 group3171) (good_join group3195 (good_join group3219 group3243))) (good_join (good_join group3267 group3291) (good_join group3315 (good_join group3339 group3363))))) (good_join (good_join (good_join (good_join group3387 group3411) (good_join group3435 (good_join group3459 group3483))) (good_join (good_join group3507 group3531) (good_join group3555 (good_join group3579 group3603)))) (good_join (good_join (good_join group3627 group3651) (good_join group3675 (good_join group3699 group3723))) (good_join (good_join group3747 (good_join group3771 group3795)) (good_join group3819 (good_join group3843 group3867)))))))) (good_join (good_join (good_join (good_join (good_join (good_join (good_join group3891 group3915) (good_join group3939 (good_join group3963 group3987))) (good_join (good_join group4011 group4035) (good_join group4059 (good_join group4083 group4107)))) (good_join (good_join (good_join group4131 group4155) (good_join group4179 (good_join group4203 group4227))) (good_join (good_join group4251 group4275) (good_join group4299 (good_join group4323 group4347))))) (good_join (good_join (good_join (good_join group4371 group4395) (good_join group4419 (good_join group4443 group4467))) (good_join (good_join group4491 group4515) (good_join group4539 (good_join group4563 group4587)))) (good_join (good_join (good_join group4611 group4635) (good_join group4659 (good_join group4683 group4707))) (good_join (good_join group4731 group4755) (good_join group4779 (good_join group4803 group4827)))))) (good_join (good_join (good_join (good_join (good_join group4851 group4875) (good_join group4899 (good_join group4923 group4947))) (good_join (good_join group4971 group4995) (good_join group5019 (good_join group5043 group5067)))) (good_join (good_join (good_join group5091 group5115) (good_join group5139 (good_join group5163 group5187))) (good_join (good_join group5211 group5235) (good_join group5259 (good_join group5283 group5307))))) (good_join (good_join (good_join (good_join group5331 group5355) (good_join group5379 (good_join group5403 group5427))) (good_join (good_join group5451 group5475) (good_join group5499 (good_join group5523 group5547)))) (good_join (good_join (good_join group5571 group5595) (good_join group5619 (good_join group5643 group5667))) (good_join (good_join group5691 (good_join group5715 group5739)) (good_join group5763 (good_join group5787 group5811))))))) (good_join (good_join (good_join (good_join (good_join (good_join group5835 group5859) (good_join group5883 (good_join group5907 group5931))) (good_join (good_join group5955 group5979) (good_join group6003 (good_join group6027 group6051)))) (good_join (good_join (good_join group6075 group6099) (good_join group6123 (good_join group6147 group6171))) (good_join (good_join group6195 group6219) (good_join group6243 (good_join group6267 group6291))))) (good_join (good_join (good_join (good_join group6315 group6339) (good_join group6363 (good_join group6387 group6411))) (good_join (good_join group6435 group6459) (good_join group6483 (good_join group6507 group6531)))) (good_join (good_join (good_join group6555 group6579) (good_join group6603 (good_join group6627 group6651))) (good_join (good_join group6675 (good_join group6699 group6723)) (good_join group6747 (good_join group6771 group6795)))))) (good_join (good_join (good_join (good_join (good_join group6819 group6843) (good_join group6867 (good_join group6891 group6915))) (good_join (good_join group6939 group6963) (good_join group6987 (good_join group7011 group7035)))) (good_join (good_join (good_join group7059 group7083) (good_join group7107 (good_join group7131 group7155))) (good_join (good_join group7179 group7203) (good_join group7227 (good_join group7251 group7275))))) (good_join (good_join (good_join (good_join group7299 group7323) (good_join group7347 (good_join group7371 group7395))) (good_join (good_join group7419 group7443) (good_join group7467 (good_join group7491 group7515)))) (good_join (good_join (good_join group7539 group7563) (good_join group7587 (good_join group7611 group7635))) (good_join (good_join group7659 (good_join group7683 group7707)) (good_join group7731 (good_join group7755 group7779)))))))))

end Shards

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a234475.main) := by
  exact Shards.finish Shards.archive Shards.assembled Shards.coverage3
