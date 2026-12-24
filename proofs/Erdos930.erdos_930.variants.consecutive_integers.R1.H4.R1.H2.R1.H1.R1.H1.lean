import OMAReductions.R_Erdos930_erdos_930_variants_consecutive_integers_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Finite verification of the Dusart prime-counting bound from 60,184 to five
million. The segmented sieve from Marcus Buffett's companion five-million
anchor proof (open-math-agents PR 5564) supplies upper bounds for the prime
counts. On each interval we bound the logarithm at the upper endpoint by
the Taylor polynomial for the exponential through degree eight, evaluated
at one thirty-second of the desired bound and raised to the thirty-second power.
The interval lengths are no longer stored: the kernel chooses them adaptively,
growing the length by a sixteenth after each accepted interval (up to 5000) and
shrinking it by a quarter after each rejected one. The states after every 83
attempts are recorded so that each kernel evaluation stays small. -/

namespace Sieve930
def period (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let w := period d k; w ||| (w <<< (d * 2^k))

theorem period_sound (d k i : ℕ) (h : (period d k).testBit i = true) : d ∣ i := by
  induction k generalizing i with
  | zero =>
    change (2^0 : ℕ).testBit i = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    subst i
    exact dvd_zero d
  | succ k ih =>
    simp only [period, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hi,h⟩
    · exact ih _ h
    · have hd := dvd_add (ih _ h) (dvd_mul_right d (2^k))
      rwa [Nat.sub_add_cancel hi] at hd

def bits (a len : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => (if 2 ≤ d ∧ d < a then
      (period d ((len / d + 2).log2 + 1)) >>> (a % d) else 0) ||| bits a len ds

theorem bits_sound {a len i : ℕ} (hp : (a+i).Prime) (ds : List ℕ) :
    (bits a len ds).testBit i = false := by
  induction ds with
  | nil => simp [bits]
  | cons d ds ih =>
    simp only [bits, Nat.testBit_or, ih, Bool.or_false]
    split_ifs with hd
    · simp only [Nat.testBit_shiftRight]
      apply Bool.eq_false_iff.mpr
      intro h
      have hmod := period_sound _ _ _ h
      have hdiv : d ∣ a+i := by
        have h' := dvd_add hmod (dvd_mul_right d (a / d))
        rwa [show a % d + i + d * (a / d) = a+i by
          have := Nat.mod_add_div a d; omega] at h'
      rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
    · simp

def alive (a len : ℕ) (ds : List ℕ) := (2^len - 1) ^^^ ((bits a len ds) % 2^len)

theorem alive_prime {a len i : ℕ} (hi : i < len) (hp : (a+i).Prime) (ds : List ℕ) :
    (alive a len ds).testBit i = true := by
  simp [alive, hi, bits_sound hp ds]

def pc (x n : ℕ) : ℕ := ((Finset.range n).filter (fun i => x.testBit i)).card

theorem pc_split (x n k : ℕ) : pc x (k+n) = pc x k + pc (x >>> k) n := by
  simp only [pc, Finset.card_filter]
  rw [Finset.sum_range_add]
  simp [Nat.testBit_shiftRight]

theorem pc_low (x k : ℕ) : pc x k = pc (x % 2^k) k := by
  unfold pc
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
    decide_eq_true_eq]
  tauto

def nibble : ℕ → ℕ := fun x => (0x4332322132212110 >>> (4*x)) % 16

theorem nibble_ok (x : ℕ) (h : x < 16) : pc x 4 = nibble x := by
  interval_cases x <;> decide

def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => nibble (x%16) + pop n (x >>> 4)

theorem pc_pop (x n : ℕ) : pc x (4*n) = pop n x := by
  induction n generalizing x with
  | zero => simp [pc, pop]
  | succ n ih =>
    rw [show 4*(n+1) = 4+4*n by omega, pc_split, pc_low x 4, show (2:ℕ)^4=16 by decide, nibble_ok _ (Nat.mod_lt _ (by decide)), ih]
    rfl

end Sieve930


namespace Sieve930
open Finset

theorem count_le (a len : ℕ) (ds : List ℕ) :
    ((range len).filter (fun i => (a+i).Prime)).card ≤
    pop ((len+3)/4) (alive a len ds) := by
  rw [← pc_pop]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
  have hin := Finset.mem_range.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), alive_prime hin hp ds⟩

end Sieve930

open Finset Real
namespace Slope930

/-- The numerator of the Taylor polynomial for `exp(x/y)` through degree eight,
with common denominator `8! * y^8`. -/
def E (x y : ℕ) : ℕ :=
  40320*y^8 + 40320*x*y^7 + 20160*x^2*y^6 + 6720*x^3*y^5 +
  1680*x^4*y^4 + 336*x^5*y^3 + 56*x^6*y^2 + 8*x^7*y + x^8

theorem exp_lower (x y : ℕ) (hy : 0<y) :
    (E x y:ℝ)/(40320*(y:ℝ)^8) ≤ exp ((x:ℝ)/y) := by
  have hh := Real.sum_le_exp_of_nonneg (show 0 ≤ (x:ℝ)/y by positivity) 9
  apply le_trans (le_of_eq _) hh
  norm_num [E, Finset.sum_range_succ, Nat.factorial]
  field_simp
  ring

def expTest (a b c : ℕ) : Bool :=
  let x := 10*a+11*c
  let y := 320*c
  decide (0<c ∧ b*(40320*y^8)^32 ≤ (E x y)^32)

theorem logBound {a b c : ℕ} (hb : 0<b) (v : expTest a b c = true) :
    log (b:ℝ) ≤ (a:ℝ)/c + 11/10 := by
  simp only [expTest, decide_eq_true_eq] at v
  let x := 10*a+11*c
  let y := 320*c
  have hc := v.1
  have hy : 0<y := by dsimp [y]; omega
  have hy' : (0:ℝ)<y := by exact_mod_cast hy
  have hc' : (0:ℝ)<c := by exact_mod_cast hc
  apply (Real.log_le_iff_le_exp (by exact_mod_cast hb)).mpr
  have hcast : (b:ℝ)*(40320*(y:ℝ)^8)^32 ≤ (E x y:ℝ)^32 := by
    exact_mod_cast v.2
  have hbnd : (b:ℝ) ≤ ((E x y:ℝ)/(40320*(y:ℝ)^8))^32 := by
    rw [div_pow]
    exact (le_div_iff₀ (by positivity)).mpr hcast
  calc
    _ ≤ _ := hbnd
    _ ≤ (exp ((x:ℝ)/y))^32 := by
      gcongr
      exact exp_lower x y hy
    _ = exp ((a:ℝ)/c+11/10) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [x,y]
      push_cast
      field_simp
      ring

def S (a c : ℕ) : Prop := Nat.count Nat.Prime a ≤ c ∧
  ∀ k : ℕ, 60184 ≤ k → k < a → (k.primeCounting:ℝ)*(log k-11/10) ≤ k

theorem base : S 2 0 := by
  constructor
  · decide
  · omega

theorem step {a b ca cb n : ℕ} (h : S a ca) (hab : a≤b)
    (hn : ((range (b-a)).filter (fun i => (a+i).Prime)).card ≤ n) (hc : ca+n ≤ cb)
    (ht : b ≤ 60184 ∨ expTest a b cb = true) : S b cb := by
  have hc' : Nat.count Nat.Prime b ≤ cb := by
    calc
      _ = Nat.count Nat.Prime a + Nat.count (fun i => (a+i).Prime) (b-a) := by
        nth_rw 1 [← Nat.add_sub_of_le hab]
        rw [Nat.count_add]
      _ ≤ ca+n := Nat.add_le_add h.1 (by simpa only [Nat.count_eq_card_filter_range] using hn)
      _ ≤ _ := hc
  refine ⟨hc',?_⟩
  intro k hk hkb
  by_cases hka : k<a
  · exact h.2 k hk hka
  rcases ht with he | he
  · omega
  have hpos : 0 < cb := by
    simp only [expTest, decide_eq_true_eq] at he
    exact he.1
  have hlog := logBound (by omega) he
  have hlog' : log (k:ℝ) ≤ log (b:ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0<k by omega)) (by exact_mod_cast hkb.le)
  have hp : k.primeCounting ≤ cb :=
    (Nat.count_monotone (p:=Nat.Prime) (show k+1 ≤ b by omega)).trans hc'
  have hp' : (k.primeCounting:ℝ) ≤ cb := by exact_mod_cast hp
  calc
    _ ≤ (k.primeCounting:ℝ) * ((a:ℝ)/cb) := by gcongr; linarith
    _ ≤ (cb:ℝ) * ((a:ℝ)/cb) := by gcongr
    _ = (a:ℝ) := by field_simp
    _ ≤ k := by exact_mod_cast (le_of_not_gt hka)
end Slope930


namespace Slope930
open Sieve930

def PR := (List.range 2237).filter fun d => 2 ≤ d && (List.range 48).all fun e => e < 2 || e == d || d % e != 0

def nc (a c δ : ℕ) := c + pop ((δ + 3) / 4) (alive a δ (PR.filter (· ^ 2 < a + δ)))

/-- `f` attempts from the state `(a, c, δ)`: an interval `[a, a + δ)` is accepted when
the test succeeds, and the next length is adjusted. -/
def go : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, a, c, δ => (a, c, δ)
  | f + 1, a, c, δ => if a + δ ≤ 60184 ∨ expTest a (a + δ) (nc a c δ) then
      go f (a + δ) (nc a c δ) (min 5000 (δ + δ / 16 + 1)) else go f a c (δ * 3 / 4)

theorem rG : ∀ f a c δ, S a c → S (go f a c δ).1 (go f a c δ).2.1
  | 0, _, _, _, h => h
  | f + 1, a, c, δ, h => by
    simp only [go]
    split_ifs with hc
    · exact rG _ _ _ _ (step h (by omega) (by simpa using count_le a δ _) le_rfl hc)
    · exact rG _ _ _ _ h

def CP : List (ℕ × ℕ × ℕ) := [(2, 0, 1), (24074, 2677, 1550), (60857, 6131, 30), (65640, 6556, 125), (74123, 7311, 126), (82103, 8028, 89), (89266, 8645, 208), (95792, 9233, 39), (101436, 9714, 152), (107495, 10234, 133), (120834, 11372, 182), (131705, 12300, 179), (141565, 13143, 129), (151548, 13981, 96), (157031, 14436, 117), (171672, 15638, 325), (189296, 17103, 208), (205406, 18414, 394), (219959, 19613, 263), (232929, 20671, 182), (253691, 22333, 333), (273962, 23954, 298), (298598, 25889, 535), (327686, 28223, 234), (346368, 29685, 303), (363708, 31039, 407), (394655, 33447, 358), (434862, 36551, 439), (473383, 39489, 768), (513087, 42525, 665), (552887, 45540, 820), (600649, 49147, 703), (648647, 52722, 852), (713058, 57534, 724), (781259, 62559, 870), (846982, 67395, 1043), (915469, 72399, 1253), (998110, 78367, 1503), (1102575, 85903, 1792), (1198133, 92803, 1063), (1305334, 100400, 1793), (1434679, 109545, 2128), (1556537, 118124, 1782), (1711960, 128971, 2109), (1893436, 141588, 2492), (2067460, 153593, 2943), (2263747, 167027, 3474), (2497699, 182913, 4088), (2759658, 200639, 4815), (3038335, 219367, 5000), (3368431, 241432, 5000), (3756338, 267149, 5000), (4171338, 294431, 5000), (4586338, 321556, 5000), (5001338, 348602, 5000)]

abbrev P (i : ℕ) := let p := CP.getD i 0; go 83 p.1 p.2.1 p.2.2 = CP.getD (i + 1) 0

set_option maxHeartbeats 0 in
theorem kc (i : Fin 54) : P i := by
  fin_cases i <;> decide +kernel

theorem SE : ∀ i ≤ 54, S (CP.getD i 0).1 (CP.getD i 0).2.1
  | 0, _ => base
  | i + 1, h => by
    rw [← show _ = CP.getD (i + 1) 0 from kc ⟨i, by omega⟩]
    exact rG _ _ _ _ (SE i (by omega))

end Slope930

theorem OMA.solution : OMA.R_Erdos930_erdos_930_variants_consecutive_integers_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro k hk hkt _
  exact (Slope930.SE 54 le_rfl).2 k hk (hkt.trans_le (by decide))
