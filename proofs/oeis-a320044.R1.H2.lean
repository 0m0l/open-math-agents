import OMAReductions.R_oeis_a320044_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from reductions/oeis-a320044.R1.H2.R1.lean

/-!
An explicit sine polynomial of degree 47 approximates the half-interval sign.
After cubing permutes the residues, the sign correlation is p minus four times
the desired count. The two approximation errors cost 3p/20. Expanding the
polynomial twice leaves complete cubic-linear sums, each bounded by p/24 using
one differencing step and the quadratic Gauss identity. The remaining range is
a finite computation.
-/

namespace OMA.R_oeis_a320044_R1_H2_R1

open Finset OMA.S_oeis_a320044

private theorem cube_permutation {p : ℕ} (hp : p.Prime) (hr : p % 12 = 11) :
    ∃ e : Equiv.Perm (Fin p), ∀ x, (e x).val = x.val ^ 3 % p := by
  let : Fact p.Prime := ⟨hp⟩
  let f (x : Fin p) : Fin p := ⟨x.val^3 % p, Nat.mod_lt _ hp.pos⟩
  have restore (x : ZMod p) : (x^3)^((2*p-1)/3) = x := by
    by_cases hz : x = 0
    · rw [hz, zero_pow (by decide : 3 ≠ 0), zero_pow (by omega)]
    rw [← pow_mul, show 3*((2*p-1)/3) = (p-1)*2+1 by omega, pow_succ, pow_mul,
        ZMod.pow_card_sub_one_eq_one hz, one_pow, one_mul]
  have hf : Function.Injective f := by
    intro x y he
    have hval := congrArg Fin.val he
    change x.val^3 % p = y.val^3 % p at hval
    have hpow : (x.val : ZMod p)^3 = (y.val : ZMod p)^3 := by
      rw [← Nat.cast_pow, ← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hval
    have h := congrArg (fun z : ZMod p => z^((2*p-1)/3)) hpow
    change ((x.val : ZMod p)^3)^_ = ((y.val : ZMod p)^3)^_ at h
    rw [restore, restore] at h
    have hv := congrArg ZMod.val h
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] using hv
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ => rfl⟩

private theorem count_as_correlation {p : ℕ} (hr : p % 12 = 11)
    (e : Equiv.Perm (Fin p)) (he : ∀ x, (e x).val = x.val ^ 3 % p)
    (s : Fin p → ℝ) (hs : ∀ x, s x = if 2*x.val < p then 1 else -1) :
    (∑ x, s x * s (e x)) = (p : ℝ) - 4 * cnt 3 p := by
  let low (x : Fin p) : ℝ := if 2*x.val < p then 1 else 0
  let hit (k : ℕ) : ℕ := if 0 < k ∧ 2*k < p ∧ p < 2*(k^3 % p) then 1 else 0
  have hp : 0 < p := by omega
  have point (x : Fin p) : s x * s (e x) =
      1 - 4 * (hit x.val : ℝ) + (2 * low x - 2 * low (e x)) := by
    rw [hs, hs]
    simp only [low, hit, he]
    by_cases hx : x.val = 0
    · simp [hx, hp]
    · have hx' : 0 < x.val := Nat.pos_of_ne_zero hx
      have hn : 2*(x.val^3%p) ≠ p := by omega
      split_ifs <;> push_cast <;> norm_num <;> omega
  have sumhit : (∑ x : Fin p, hit x.val) = cnt 3 p := by
    rw [Fin.sum_univ_eq_sum_range]
    simp only [cnt, card_filter, hit]
  have hsR : (∑ x : Fin p, (hit x.val : ℝ)) = cnt 3 p := by exact_mod_cast sumhit
  simp_rw [point]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← mul_sum, Equiv.sum_comp e low, hsR, sub_self, add_zero]

private theorem weighted_correlation {X I : Type*} [Fintype X] [Fintype I]
    (b : I → X → ℝ) (w : I → ℝ) (e : X → X) (K : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i j, ∑ x, b i x * b j (e x) ≤ K) :
    (∑ x, (∑ i, w i * b i x) * (∑ j, w j * b j (e x))) ≤ (∑ i, w i)^2 * K := by
  calc
    _ = ∑ i, ∑ j, (w i * w j) * ∑ x, b j x * b i (e x) := by
      simp only [sum_mul, mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intros
      ring
    _ ≤ ∑ i, ∑ j, (w i * w j) * K := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j i) (mul_nonneg (hw i) (hw j))
    _ = _ := by simp only [sq, sum_mul, mul_sum, mul_assoc, mul_left_comm]

private theorem sign_transfer {X : Type*} [Fintype X] (s g : X → ℝ) (e : X ≃ X)
    (hs : ∀ x, |s x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    ∑ x, s x * s (e x) ≤ ∑ x, g x * g (e x) + 2 * ∑ x, |s x - g x| := by
  have hpoint (x : X) : s x * s (e x) ≤ g x * g (e x) + |s x - g x| + |s (e x) - g (e x)| := by
    have hfirst := (le_abs_self ((s x - g x) * s (e x))).trans_eq (abs_mul _ _)
    have hsecond := (le_abs_self (g x * (s (e x) - g (e x)))).trans_eq (abs_mul _ _)
    have hthird := mul_le_mul_of_nonneg_left (hs (e x)) (abs_nonneg (s x - g x))
    have hfourth := mul_le_mul_of_nonneg_right (hg x) (abs_nonneg (s (e x) - g (e x)))
    nlinarith
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset X)) => hpoint x)
  simp only [sum_add_distrib] at h
  rw [Equiv.sum_comp e (fun x => |s x - g x|)] at h
  linarith

/-- The finite interval below the threshold for elementary differencing. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 256 ≤ p → p < 400000 → p % 12 = 11 →
    (p+1)/6 ≤ cnt 3 p

/-- A bounded approximation of the half-interval sign by positive odd sine modes. -/
def H2 : Prop := ∀ p : ℕ, 400000 ≤ p → p % 2 = 1 →
    ∃ w : Fin 24 → ℝ,
      let b := fun (i : Fin 24) (x : Fin p) =>
        Real.sin (2 * Real.pi * (2*(i.val : ℝ)+1) * (x.val : ℝ) / (p : ℝ))
      let g := fun x => ∑ i, w i * b i x
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ 52/25 ∧ (∀ x, |g x| ≤ 1) ∧
        ∑ x : Fin p, |(if 2*x.val < p then (1 : ℝ) else -1) - g x| ≤ 3*(p : ℝ)/40

/-- A mixed sine moment of a linear phase and a cubic phase on a prime field. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 400000 ≤ p → ∀ i j : Fin 24,
    ∑ x : Fin p,
      Real.sin (2 * Real.pi * (2*(i.val : ℝ)+1) * (x.val : ℝ) / (p : ℝ)) *
      Real.sin (2 * Real.pi * (2*(j.val : ℝ)+1) * ((x.val^3 % p : ℕ) : ℝ) / (p : ℝ))
      ≤ (p : ℝ)/24

theorem main : H1 → H2 → H3 → OMA.R_oeis_a320044_R1.H2 := by
  intro small approx mixed p hp hlo hr
  by_cases hsmall : p < 400000
  · exact small p hp hlo hsmall hr
  have hlarge : 400000 ≤ p := by omega
  let s (x : Fin p) : ℝ := if 2*x.val < p then 1 else -1
  let b (i : Fin 24) (x : Fin p) : ℝ :=
    Real.sin (2 * Real.pi * (2*(i.val : ℝ)+1) * (x.val : ℝ) / (p : ℝ))
  obtain ⟨w, hw, hmass, hbounded, herr⟩ := approx p hlarge (by omega)
  let g (x : Fin p) : ℝ := ∑ i, w i * b i x
  change (∑ i, w i) ≤ 52/25 at hmass
  change ∀ x, |g x| ≤ 1 at hbounded
  change (∑ x, |s x - g x|) ≤ 3*(p : ℝ)/40 at herr
  obtain ⟨e, he⟩ := cube_permutation hp hr
  have hmix (i j : Fin 24) : ∑ x, b i x * b j (e x) ≤ (p : ℝ)/24 := by
    simpa only [b, he] using mixed p hp hlarge i j
  have hs (x : Fin p) : |s x| ≤ 1 := by simp only [s]; split <;> norm_num
  have hsg := sign_transfer s g e hs hbounded
  have hcg := weighted_correlation b w e ((p : ℝ)/24) hw hmix
  change (∑ x, g x * g (e x)) ≤ (∑ i, w i)^2 * ((p : ℝ)/24) at hcg
  rw [count_as_correlation hr e he s (fun _ => rfl)] at hsg
  have hzero : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have hpzero : 0 ≤ (p : ℝ)/24 := by positivity
  have hconst : (∑ i, w i)^2 ≤ (52/25 : ℝ)^2 := by nlinarith
  have hres : (p : ℝ) ≤ 6 * (cnt 3 p : ℝ) := by
    have := mul_le_mul_of_nonneg_right hconst hpzero
    linarith
  have hnat : p ≤ 6 * cnt 3 p := by exact_mod_cast hres
  omega

end OMA.R_oeis_a320044_R1_H2_R1


-- Adapted from proofs/oeis-a320044.R1.H2.R1.H1.lean
namespace Child0

namespace A320H1

open Finset

def dbl : Nat × Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat × Nat
  | (a, s0, s1, s2, s3) =>
    (2 * a, s0 + (s0 <<< (128 * a)), s1 + ((s1 + a * s0) <<< (128 * a)),
     s2 + ((s2 + 2 * a * s1 + a * a * s0) <<< (128 * a)),
     s3 + ((s3 + 3 * a * s2 + 3 * a * a * s1 + a * a * a * s0) <<< (128 * a)))

def inc : Nat × Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat × Nat
  | (a, s0, s1, s2, s3) =>
    (a + 1, s0 + (1 <<< (128 * a)), s1 + ((a + 1) <<< (128 * a)),
      s2 + (((a + 1) * (a + 1)) <<< (128 * a)), s3 + (((a + 1) * (a + 1) * (a + 1)) <<< (128 * a)))

def build : List Bool → Nat × Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat × Nat
  | [], st => st
  | b :: bs, st => build bs (if b then inc (dbl st) else dbl st)

def bits : List Bool := [true,true,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,false]

def full : Nat × Nat × Nat × Nat × Nat := build bits (0, 0, 0, 0, 0)

def S0 : Nat := full.2.1
def S3 : Nat := full.2.2.2.2

def T (x mx : Nat) : Nat := x &&& ((1 <<< (128 * mx)) - 1)

def cH (A B mx n : Nat) : Nat :=
  (((B * (2 * ((2 ^ 74 + n - 1) / n))) >>> 74) &&& (A >>> (128 * (mx - (n - 1) / 2)))) % (2 ^ 128 - 1)

def side (mx n : Nat) : Bool :=
  Nat.ble ((n - 1) / 2) mx && Nat.ble mx 199998 && Nat.ble 263 n && Nat.blt n 399996 && n % 2 == 1

def okR (A B mx : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | lo, c + 1 => side mx lo && (Nat.gcd lo (Nat.factorial 262) != 1 || Nat.ble ((lo + 1) / 6) (cH A B mx lo)) &&
      okR A B mx (lo + 12) c

/-! lane sums -/

def ls (f : Nat → Nat) (L : Nat) : Nat := ∑ k ∈ range L, f k * 2 ^ (128 * k)

def P (e a : Nat) : Nat := ls (fun k => (k + 1) ^ e) a

theorem ls_zero (f : Nat → Nat) : ls f 0 = 0 := by simp [ls]

theorem ls_succ (f : Nat → Nat) (L : Nat) : ls f (L + 1) = ls f L + f L * 2 ^ (128 * L) := by
  simp [ls, sum_range_succ]

theorem ls_lt (f : Nat → Nat) : ∀ L, (∀ k, k < L → f k < 2 ^ 128) → ls f L < 2 ^ (128 * L) := by
  intro L
  induction L with
  | zero => intro _; simp [ls_zero]
  | succ L ih =>
    intro hf
    rw [ls_succ]
    have h1 := ih (fun k hk => hf k (by omega))
    have h2 : f L + 1 ≤ 2 ^ 128 := hf L (by omega)
    have h3 : 2 ^ (128 * (L + 1)) = 2 ^ 128 * 2 ^ (128 * L) := by
      rw [← pow_add]; ring_nf
    rw [h3]
    calc ls f L + f L * 2 ^ (128 * L) < 2 ^ (128 * L) + f L * 2 ^ (128 * L) := by omega
      _ = (f L + 1) * 2 ^ (128 * L) := by ring
      _ ≤ 2 ^ 128 * 2 ^ (128 * L) := Nat.mul_le_mul_right _ h2

theorem ls_testBit (f : Nat → Nat) : ∀ L, (∀ k, k < L → f k < 2 ^ 128) → ∀ j,
    (ls f L).testBit j = (decide (j / 128 < L) && (f (j / 128)).testBit (j % 128)) := by
  intro L
  induction L with
  | zero => intro _ j; simp [ls_zero]
  | succ L ih =>
    intro hf j
    have hlt := ls_lt f L (fun k hk => hf k (by omega))
    rw [ls_succ, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hj : ¬ j < 128 * L
    · rw [if_neg hj]
      by_cases hj2 : j < 128 * (L + 1)
      · have e1 : j / 128 = L := by omega
        have e2 : j % 128 = j - 128 * L := by omega
        rw [e1, e2]; simp
      · have e1 : ¬ (j / 128 < L + 1) := by omega
        simp only [e1, decide_false, Bool.false_and]
        apply Nat.testBit_eq_false_of_lt
        calc f L < 2 ^ 128 := hf L (by omega)
          _ ≤ 2 ^ (j - 128 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rw [if_pos (by omega), ih (fun k hk => hf k (by omega)) j]
      have e1 : j / 128 < L := by omega
      have e2 : j / 128 < L + 1 := by omega
      simp [e1, e2]

theorem ls_mod (f : Nat → Nat) (L : Nat) : ls f L % (2 ^ 128 - 1) = (∑ k ∈ range L, f k) % (2 ^ 128 - 1) := by
  unfold ls
  rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  apply sum_congr rfl
  intro k _
  have : 2 ^ (128 * k) % (2 ^ 128 - 1) = 1 := by
    rw [pow_mul, Nat.pow_mod]
    have : (2 : Nat) ^ 128 % (2 ^ 128 - 1) = 1 := by norm_num
    rw [this, one_pow]; norm_num
  rw [Nat.mul_mod, this, mul_one, Nat.mod_mod]

theorem P_two (e a : Nat) : P e (2 * a) = P e a + (∑ k ∈ range a, (a + k + 1) ^ e * 2 ^ (128 * k)) * 2 ^ (128 * a) := by
  unfold P ls
  rw [two_mul, sum_range_add, sum_mul]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [mul_add 128 a k, pow_add]; ring

theorem Q1 (a : Nat) : ∑ k ∈ range a, (a + k + 1) ^ 1 * 2 ^ (128 * k) = P 1 a + a * P 0 a := by
  unfold P ls; rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro k _; ring

theorem Q2 (a : Nat) : ∑ k ∈ range a, (a + k + 1) ^ 2 * 2 ^ (128 * k) = P 2 a + 2 * a * P 1 a + a * a * P 0 a := by
  unfold P ls; simp only [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro k _; ring

theorem Q3 (a : Nat) : ∑ k ∈ range a, (a + k + 1) ^ 3 * 2 ^ (128 * k) =
    P 3 a + 3 * a * P 2 a + 3 * a * a * P 1 a + a * a * a * P 0 a := by
  unfold P ls; simp only [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro k _; ring

theorem Q0 (a : Nat) : ∑ k ∈ range a, (a + k + 1) ^ 0 * 2 ^ (128 * k) = P 0 a := by
  unfold P ls; apply sum_congr rfl; intro k _; ring

theorem dbl_ok (a : Nat) : dbl (a, P 0 a, P 1 a, P 2 a, P 3 a) = (2 * a, P 0 (2 * a), P 1 (2 * a), P 2 (2 * a), P 3 (2 * a)) := by
  simp only [dbl, Nat.shiftLeft_eq, P_two, Q0, Q1, Q2, Q3]

theorem inc_ok (a : Nat) : inc (a, P 0 a, P 1 a, P 2 a, P 3 a) = (a + 1, P 0 (a + 1), P 1 (a + 1), P 2 (a + 1), P 3 (a + 1)) := by
  simp only [inc, Nat.shiftLeft_eq, P, ls_succ]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp only <;> ring

theorem build_ok : ∀ (bs : List Bool) (a : Nat), ∃ b, build bs (a, P 0 a, P 1 a, P 2 a, P 3 a) = (b, P 0 b, P 1 b, P 2 b, P 3 b) := by
  intro bs
  induction bs with
  | nil => intro a; exact ⟨a, rfl⟩
  | cons x bs ih =>
    intro a
    cases x
    · simp only [build, Bool.false_eq_true, if_false, dbl_ok]; exact ih _
    · simp only [build, if_true, dbl_ok, inc_ok]; exact ih _

theorem full_fst : full.1 = 199998 := by decide +kernel

theorem full_eq : S0 = P 0 199998 ∧ S3 = P 3 199998 := by
  obtain ⟨b, hb⟩ := build_ok bits 0
  have h0 : ((0 : Nat), P 0 0, P 1 0, P 2 0, P 3 0) = (0, 0, 0, 0, 0) := by simp [P, ls_zero]
  rw [h0] at hb
  have hfull : full = (b, P 0 b, P 1 b, P 2 b, P 3 b) := hb
  have hb1 : b = 199998 := by rw [← full_fst, hfull]
  subst hb1
  exact ⟨by rw [S0, hfull], by rw [S3, hfull]⟩

/-! the per-n arithmetic -/

theorem barrett (y n : Nat) (hn : 0 < n) (hy : y * n ≤ 2 ^ 74) : y * ((2 ^ 74 + n - 1) / n) / 2 ^ 74 = y / n := by
  generalize hs : (2 : Nat) ^ 74 = s at *
  have hs0 : 0 < s := by rw [← hs]; positivity
  set M := (s + n - 1) / n with hM
  have hdm := Nat.div_add_mod (s + n - 1) n
  have hmod := Nat.mod_lt (s + n - 1) hn
  rw [← hM] at hdm
  have hMn1 : s ≤ n * M := by omega
  have hMn2 : n * M ≤ s + n - 1 := by omega
  have hq := Nat.div_add_mod y n
  have hr := Nat.mod_lt y hn
  set q := y / n
  set r := y % n
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_left _ hn
    calc n * (q * s) = (n * q) * s := by ring
      _ ≤ y * s := Nat.mul_le_mul_right _ (by omega)
      _ ≤ y * (n * M) := Nat.mul_le_mul_left _ hMn1
      _ = n * (y * M) := by ring
  · apply Nat.lt_of_mul_lt_mul_left (a := n)
    have h1 : y * (n * M) ≤ y * s + y * (n - 1) := by
      have := Nat.mul_le_mul_left y hMn2
      calc y * (n * M) ≤ y * (s + n - 1) := this
        _ = y * s + y * (n - 1) := by rw [← Nat.mul_add]; congr 1; omega
    have h2 : y * (n - 1) < s := by
      rcases Nat.eq_zero_or_pos y with h | h
      · subst h; simpa using hs0
      · calc y * (n - 1) < y * n := Nat.mul_lt_mul_of_pos_left (by omega) h
          _ ≤ s := hy
    have h3 : (y + 1) * s ≤ n * ((q + 1) * s) := by
      calc (y + 1) * s ≤ (n * q + n) * s := Nat.mul_le_mul_right _ (by omega)
        _ = n * ((q + 1) * s) := by ring
    calc n * (y * M) = y * (n * M) := by ring
      _ < y * s + s := by omega
      _ = (y + 1) * s := by ring
      _ ≤ n * ((q + 1) * s) := h3

theorem par (x n : Nat) (hn : n % 2 = 1) : (2 * x / n) % 2 = if n < 2 * (x % n) then 1 else 0 := by
  have hn0 : 0 < n := by omega
  have hx := Nat.div_add_mod x n
  have hr := Nat.mod_lt x hn0
  have e : 2 * x = 2 * (x % n) + n * (2 * (x / n)) := by
    calc 2 * x = 2 * (n * (x / n) + x % n) := by rw [hx]
      _ = _ := by ring
  rw [e, Nat.add_mul_div_left _ _ hn0]
  split_ifs with h
  · have : 2 * (x % n) / n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]; omega
  · have h2 : 2 * (x % n) < n := by
      rcases Nat.lt_or_ge (2 * (x % n)) n with h' | h'
      · exact h'
      · omega
    have : 2 * (x % n) / n = 0 := Nat.div_eq_of_lt h2
    rw [this]; omega

theorem cnt_eq (n : Nat) (hn : n % 2 = 1) : OMA.S_oeis_a320044.cnt 3 n =
    ∑ k ∈ range ((n - 1) / 2), (if n < 2 * ((k + 1) ^ 3 % n) then 1 else 0) := by
  unfold OMA.S_oeis_a320044.cnt
  rw [card_filter]
  set m := (n - 1) / 2 with hm
  have hr : range n = range ((m + 1) + (n - (m + 1))) := by congr 1; omega
  rw [hr, sum_range_add, sum_range_succ']
  have t1 : ∑ x ∈ range (n - (m + 1)), (if 0 < m + 1 + x ∧ 2 * (m + 1 + x) < n ∧ n < 2 * ((m + 1 + x) ^ 3 % n) then 1 else 0) = 0 := by
    apply sum_eq_zero; intro k _; rw [if_neg]; omega
  rw [t1]
  simp only [lt_self_iff_false, false_and, if_false, add_zero]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  have a1 : 0 < k + 1 := by omega
  have a2 : 2 * (k + 1) < n := by omega
  simp [a1, a2]

theorem cube_lt (k : Nat) (hk : k < 199999) : 2 * (k + 1) ^ 3 < 2 ^ 54 := by
  have : (k + 1) ^ 3 ≤ 199999 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 2 * 199999 ^ 3 < 2 ^ 54 := by norm_num
  omega

theorem T_eq (e mx : Nat) (he : e ≤ 3) (hmx : mx ≤ 199998) : T (P e 199998) mx = P e mx := by
  unfold T
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have hsplit : 199998 = mx + (199998 - mx) := by omega
  unfold P ls
  rw [hsplit, sum_range_add]
  have hlt := ls_lt (fun k => (k + 1) ^ e) mx (by
    intro k hk
    calc (k + 1) ^ e ≤ (k + 1) ^ 3 := Nat.pow_le_pow_right (by omega) he
      _ < 2 ^ 128 := by have := cube_lt k (by omega); omega)
  unfold ls at hlt
  have : ∑ x ∈ range (199998 - mx), (mx + x + 1) ^ e * 2 ^ (128 * (mx + x)) =
      2 ^ (128 * mx) * ∑ x ∈ range (199998 - mx), (mx + x + 1) ^ e * 2 ^ (128 * x) := by
    rw [mul_sum]; apply sum_congr rfl; intro x _; rw [mul_add, pow_add]; ring
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem cH_eq (n mx : Nat) (hn2 : n % 2 = 1) (h3 : 3 ≤ n) (hlt : n < 399996) (hm : (n - 1) / 2 ≤ mx)
    (hmx : mx ≤ 199998) : cH (P 0 mx) (P 3 mx) mx n = OMA.S_oeis_a320044.cnt 3 n := by
  have hn0 : 0 < n := by omega
  set m := (n - 1) / 2 with hm'
  set M := (2 ^ 74 + n - 1) / n with hM
  have hM74 : M ≤ 2 ^ 74 := by
    apply Nat.div_le_of_le_mul; omega
  unfold cH
  rw [← hm', ← hM]
  set c : Nat → Nat := fun k => (k + 1) ^ 3 * (2 * M) with hc
  have hc_lt : ∀ k, k < mx → c k < 2 ^ 128 := by
    intro k hk
    have h1 := cube_lt k (by omega)
    calc c k = (2 * (k + 1) ^ 3) * M := by rw [hc]; ring
      _ < 2 ^ 54 * 2 ^ 74 := by
        rcases Nat.eq_zero_or_pos M with h0 | h0
        · rw [h0]; norm_num
        · calc (2 * (k + 1) ^ 3) * M < 2 ^ 54 * M := Nat.mul_lt_mul_of_pos_right h1 h0
            _ ≤ 2 ^ 54 * 2 ^ 74 := Nat.mul_le_mul_left _ hM74
      _ = 2 ^ 128 := by norm_num
  have hD : P 3 mx * (2 * M) = ls c mx := by
    unfold P ls; rw [sum_mul]; apply sum_congr rfl; intro k _; rw [hc]; ring
  set h : Nat → Nat := fun k => c k / 2 ^ 74 % 2 with hh
  have h1lt : ∀ k, k < mx → (fun k => (k + 1) ^ 0) k < 2 ^ 128 := by intro k _; simp
  have hZ : (ls c mx >>> 74) &&& (P 0 mx >>> (128 * (mx - m))) = ls h m := by
    apply Nat.eq_of_testBit_eq
    intro j
    have hhlt : ∀ k, k < m → h k < 2 ^ 128 := by
      intro k _; have := Nat.mod_lt (c k / 2 ^ 74) (show 0 < 2 by norm_num); rw [hh]; simp only; omega
    rw [Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_shiftRight, P, ls_testBit _ mx h1lt,
      ls_testBit _ m hhlt, ls_testBit _ mx hc_lt]
    have f1 : (128 * (mx - m) + j) / 128 = (mx - m) + j / 128 := by omega
    have f2 : (128 * (mx - m) + j) % 128 = j % 128 := by omega
    rw [f1, f2]
    by_cases hj : j % 128 = 0
    · have e1 : (74 + j) / 128 = j / 128 := by omega
      have e2 : (74 + j) % 128 = 74 := by omega
      rw [e1, e2, hj]
      simp only [pow_zero, hh, Nat.testBit_eq_decide_div_mod_eq]
      by_cases hjm : j / 128 < m
      · have g1 : j / 128 < mx := by omega
        have g2 : mx - m + j / 128 < mx := by omega
        simp [hjm, g1, g2]
      · have g2 : ¬ (mx - m + j / 128 < mx) := by omega
        simp [hjm, g2]
    · have e3 : (1 : Nat).testBit (j % 128) = false := by
        apply Nat.testBit_eq_false_of_lt
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j % 128) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e4 : (h (j / 128)).testBit (j % 128) = false := by
        apply Nat.testBit_eq_false_of_lt
        calc h (j / 128) < 2 := by rw [hh]; exact Nat.mod_lt _ (by norm_num)
          _ ≤ 2 ^ (j % 128) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j % 128) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [pow_zero, e3, e4]; simp
  rw [hD, hZ, ls_mod, cnt_eq n hn2]
  have hsum : ∑ k ∈ range m, h k = ∑ k ∈ range m, (if n < 2 * ((k + 1) ^ 3 % n) then 1 else 0) := by
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    rw [← par _ n hn2, hh, hc]
    simp only
    have hy : 2 * (k + 1) ^ 3 * n ≤ 2 ^ 74 := by
      have h4 : 2 * (k + 1) ^ 3 ≤ 2 * 199999 ^ 3 := by
        have : (k + 1) ^ 3 ≤ 199999 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      calc 2 * (k + 1) ^ 3 * n ≤ 2 * 199999 ^ 3 * 400000 := Nat.mul_le_mul h4 (by omega)
        _ ≤ 2 ^ 74 := by norm_num
    rw [← barrett _ n hn0 hy]
    congr 2; ring
  rw [hsum]
  apply Nat.mod_eq_of_lt
  calc ∑ k ∈ range m, (if n < 2 * ((k + 1) ^ 3 % n) then 1 else 0) ≤ ∑ k ∈ range m, 1 := by
        apply sum_le_sum; intro k _; split_ifs <;> omega
    _ = m := by simp
    _ < 2 ^ 128 - 1 := by omega

def G (lo N : Nat) : Prop := ∀ n, lo ≤ n → n < lo + 12 * N → n % 12 = lo % 12 → n.Prime →
  (n + 1) / 6 ≤ OMA.S_oeis_a320044.cnt 3 n

theorem chunk (lo c mx : Nat) (h : okR (T S0 mx) (T S3 mx) mx lo c = true) : G lo c := by
  revert lo h
  induction c with
  | zero => intro lo _ n h1 h2 _ _; omega
  | succ c ih =>
    intro lo h n h1 h2 h3 hp
    simp only [okR, side, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
      bne_iff_ne, ne_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      obtain ⟨⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩, _⟩ := h
      rcases hF with hg | hF
      · exfalso
        have hnc : ¬ Nat.Coprime lo (Nat.factorial 262) := hg
        rw [hp.coprime_iff_not_dvd, not_not, hp.dvd_factorial] at hnc
        omega
      · rw [full_eq.1, full_eq.2, T_eq 0 mx (by norm_num) hB, T_eq 3 mx (by norm_num) hB,
          cH_eq lo mx hE (by omega) hD hA hB] at hF
        exact hF
    · exact ih (lo + 12) h.2 n (by omega) (by omega) (by omega) hp

theorem G_add (lo a b lo2 : Nat) (h1 : G lo a) (h2 : G lo2 b) (he : lo2 = lo + 12 * a) : G lo (a + b) := by
  intro n hn1 hn2 hn3 hp
  by_cases hc : n < lo + 12 * a
  · exact h1 n hn1 hc hn3 hp
  · subst he; exact h2 n (by omega) (by omega) (by omega) hp

theorem big : G 263 33312 := by
  have t0 : G 263 1000 := chunk 263 1000 6125 (by decide +kernel)
  have t1 : G 263 1623 :=
    G_add 263 1000 623 12263 t0 (chunk 12263 623 9863 (by decide +kernel)) rfl
  have t2 : G 263 2072 :=
    G_add 263 1623 449 19739 t1 (chunk 19739 449 12557 (by decide +kernel)) rfl
  have t3 : G 263 2430 :=
    G_add 263 2072 358 25127 t2 (chunk 25127 358 14705 (by decide +kernel)) rfl
  have t4 : G 263 2770 :=
    G_add 263 2430 340 29423 t3 (chunk 29423 340 16745 (by decide +kernel)) rfl
  have t5 : G 263 3044 :=
    G_add 263 2770 274 33503 t4 (chunk 33503 274 18389 (by decide +kernel)) rfl
  have t6 : G 263 3314 :=
    G_add 263 3044 270 36791 t5 (chunk 36791 270 20009 (by decide +kernel)) rfl
  have t7 : G 263 3585 :=
    G_add 263 3314 271 40031 t6 (chunk 40031 271 21635 (by decide +kernel)) rfl
  have t8 : G 263 3837 :=
    G_add 263 3585 252 43283 t7 (chunk 43283 252 23147 (by decide +kernel)) rfl
  have t9 : G 263 4057 :=
    G_add 263 3837 220 46307 t8 (chunk 46307 220 24467 (by decide +kernel)) rfl
  have t10 : G 263 4257 :=
    G_add 263 4057 200 48947 t9 (chunk 48947 200 25667 (by decide +kernel)) rfl
  have t11 : G 263 4464 :=
    G_add 263 4257 207 51347 t10 (chunk 51347 207 26909 (by decide +kernel)) rfl
  have t12 : G 263 4655 :=
    G_add 263 4464 191 53831 t11 (chunk 53831 191 28055 (by decide +kernel)) rfl
  have t13 : G 263 4843 :=
    G_add 263 4655 188 56123 t12 (chunk 56123 188 29183 (by decide +kernel)) rfl
  have t14 : G 263 5030 :=
    G_add 263 4843 187 58379 t13 (chunk 58379 187 30305 (by decide +kernel)) rfl
  have t15 : G 263 5194 :=
    G_add 263 5030 164 60623 t14 (chunk 60623 164 31289 (by decide +kernel)) rfl
  have t16 : G 263 5368 :=
    G_add 263 5194 174 62591 t15 (chunk 62591 174 32333 (by decide +kernel)) rfl
  have t17 : G 263 5544 :=
    G_add 263 5368 176 64679 t16 (chunk 64679 176 33389 (by decide +kernel)) rfl
  have t18 : G 263 5682 :=
    G_add 263 5544 138 66791 t17 (chunk 66791 138 34217 (by decide +kernel)) rfl
  have t19 : G 263 5830 :=
    G_add 263 5682 148 68447 t18 (chunk 68447 148 35105 (by decide +kernel)) rfl
  have t20 : G 263 6014 :=
    G_add 263 5830 184 70223 t19 (chunk 70223 184 36209 (by decide +kernel)) rfl
  have t21 : G 263 6153 :=
    G_add 263 6014 139 72431 t20 (chunk 72431 139 37043 (by decide +kernel)) rfl
  have t22 : G 263 6292 :=
    G_add 263 6153 139 74099 t21 (chunk 74099 139 37877 (by decide +kernel)) rfl
  have t23 : G 263 6440 :=
    G_add 263 6292 148 75767 t22 (chunk 75767 148 38765 (by decide +kernel)) rfl
  have t24 : G 263 6593 :=
    G_add 263 6440 153 77543 t23 (chunk 77543 153 39683 (by decide +kernel)) rfl
  have t25 : G 263 6732 :=
    G_add 263 6593 139 79379 t24 (chunk 79379 139 40517 (by decide +kernel)) rfl
  have t26 : G 263 6875 :=
    G_add 263 6732 143 81047 t25 (chunk 81047 143 41375 (by decide +kernel)) rfl
  have t27 : G 263 6998 :=
    G_add 263 6875 123 82763 t26 (chunk 82763 123 42113 (by decide +kernel)) rfl
  have t28 : G 263 7132 :=
    G_add 263 6998 134 84239 t27 (chunk 84239 134 42917 (by decide +kernel)) rfl
  have t29 : G 263 7258 :=
    G_add 263 7132 126 85847 t28 (chunk 85847 126 43673 (by decide +kernel)) rfl
  have t30 : G 263 7379 :=
    G_add 263 7258 121 87359 t29 (chunk 87359 121 44399 (by decide +kernel)) rfl
  have t31 : G 263 7494 :=
    G_add 263 7379 115 88811 t30 (chunk 88811 115 45089 (by decide +kernel)) rfl
  have t32 : G 263 7614 :=
    G_add 263 7494 120 90191 t31 (chunk 90191 120 45809 (by decide +kernel)) rfl
  have t33 : G 263 7739 :=
    G_add 263 7614 125 91631 t32 (chunk 91631 125 46559 (by decide +kernel)) rfl
  have t34 : G 263 7848 :=
    G_add 263 7739 109 93131 t33 (chunk 93131 109 47213 (by decide +kernel)) rfl
  have t35 : G 263 7963 :=
    G_add 263 7848 115 94439 t34 (chunk 94439 115 47903 (by decide +kernel)) rfl
  have t36 : G 263 8090 :=
    G_add 263 7963 127 95819 t35 (chunk 95819 127 48665 (by decide +kernel)) rfl
  have t37 : G 263 8197 :=
    G_add 263 8090 107 97343 t36 (chunk 97343 107 49307 (by decide +kernel)) rfl
  have t38 : G 263 8303 :=
    G_add 263 8197 106 98627 t37 (chunk 98627 106 49943 (by decide +kernel)) rfl
  have t39 : G 263 8408 :=
    G_add 263 8303 105 99899 t38 (chunk 99899 105 50573 (by decide +kernel)) rfl
  have t40 : G 263 8495 :=
    G_add 263 8408 87 101159 t39 (chunk 101159 87 51095 (by decide +kernel)) rfl
  have t41 : G 263 8627 :=
    G_add 263 8495 132 102203 t40 (chunk 102203 132 51887 (by decide +kernel)) rfl
  have t42 : G 263 8718 :=
    G_add 263 8627 91 103787 t41 (chunk 103787 91 52433 (by decide +kernel)) rfl
  have t43 : G 263 8810 :=
    G_add 263 8718 92 104879 t42 (chunk 104879 92 52985 (by decide +kernel)) rfl
  have t44 : G 263 8905 :=
    G_add 263 8810 95 105983 t43 (chunk 105983 95 53555 (by decide +kernel)) rfl
  have t45 : G 263 9000 :=
    G_add 263 8905 95 107123 t44 (chunk 107123 95 54125 (by decide +kernel)) rfl
  have t46 : G 263 9094 :=
    G_add 263 9000 94 108263 t45 (chunk 108263 94 54689 (by decide +kernel)) rfl
  have t47 : G 263 9213 :=
    G_add 263 9094 119 109391 t46 (chunk 109391 119 55403 (by decide +kernel)) rfl
  have t48 : G 263 9297 :=
    G_add 263 9213 84 110819 t47 (chunk 110819 84 55907 (by decide +kernel)) rfl
  have t49 : G 263 9397 :=
    G_add 263 9297 100 111827 t48 (chunk 111827 100 56507 (by decide +kernel)) rfl
  have t50 : G 263 9492 :=
    G_add 263 9397 95 113027 t49 (chunk 113027 95 57077 (by decide +kernel)) rfl
  have t51 : G 263 9603 :=
    G_add 263 9492 111 114167 t50 (chunk 114167 111 57743 (by decide +kernel)) rfl
  have t52 : G 263 9679 :=
    G_add 263 9603 76 115499 t51 (chunk 115499 76 58199 (by decide +kernel)) rfl
  have t53 : G 263 9749 :=
    G_add 263 9679 70 116411 t52 (chunk 116411 70 58619 (by decide +kernel)) rfl
  have t54 : G 263 9859 :=
    G_add 263 9749 110 117251 t53 (chunk 117251 110 59279 (by decide +kernel)) rfl
  have t55 : G 263 9947 :=
    G_add 263 9859 88 118571 t54 (chunk 118571 88 59807 (by decide +kernel)) rfl
  have t56 : G 263 10025 :=
    G_add 263 9947 78 119627 t55 (chunk 119627 78 60275 (by decide +kernel)) rfl
  have t57 : G 263 10095 :=
    G_add 263 10025 70 120563 t56 (chunk 120563 70 60695 (by decide +kernel)) rfl
  have t58 : G 263 10167 :=
    G_add 263 10095 72 121403 t57 (chunk 121403 72 61127 (by decide +kernel)) rfl
  have t59 : G 263 10255 :=
    G_add 263 10167 88 122267 t58 (chunk 122267 88 61655 (by decide +kernel)) rfl
  have t60 : G 263 10340 :=
    G_add 263 10255 85 123323 t59 (chunk 123323 85 62165 (by decide +kernel)) rfl
  have t61 : G 263 10420 :=
    G_add 263 10340 80 124343 t60 (chunk 124343 80 62645 (by decide +kernel)) rfl
  have t62 : G 263 10505 :=
    G_add 263 10420 85 125303 t61 (chunk 125303 85 63155 (by decide +kernel)) rfl
  have t63 : G 263 10590 :=
    G_add 263 10505 85 126323 t62 (chunk 126323 85 63665 (by decide +kernel)) rfl
  have t64 : G 263 10678 :=
    G_add 263 10590 88 127343 t63 (chunk 127343 88 64193 (by decide +kernel)) rfl
  have t65 : G 263 10752 :=
    G_add 263 10678 74 128399 t64 (chunk 128399 74 64637 (by decide +kernel)) rfl
  have t66 : G 263 10829 :=
    G_add 263 10752 77 129287 t65 (chunk 129287 77 65099 (by decide +kernel)) rfl
  have t67 : G 263 10909 :=
    G_add 263 10829 80 130211 t66 (chunk 130211 80 65579 (by decide +kernel)) rfl
  have t68 : G 263 10984 :=
    G_add 263 10909 75 131171 t67 (chunk 131171 75 66029 (by decide +kernel)) rfl
  have t69 : G 263 11077 :=
    G_add 263 10984 93 132071 t68 (chunk 132071 93 66587 (by decide +kernel)) rfl
  have t70 : G 263 11148 :=
    G_add 263 11077 71 133187 t69 (chunk 133187 71 67013 (by decide +kernel)) rfl
  have t71 : G 263 11228 :=
    G_add 263 11148 80 134039 t70 (chunk 134039 80 67493 (by decide +kernel)) rfl
  have t72 : G 263 11317 :=
    G_add 263 11228 89 134999 t71 (chunk 134999 89 68027 (by decide +kernel)) rfl
  have t73 : G 263 11383 :=
    G_add 263 11317 66 136067 t72 (chunk 136067 66 68423 (by decide +kernel)) rfl
  have t74 : G 263 11453 :=
    G_add 263 11383 70 136859 t73 (chunk 136859 70 68843 (by decide +kernel)) rfl
  have t75 : G 263 11512 :=
    G_add 263 11453 59 137699 t74 (chunk 137699 59 69197 (by decide +kernel)) rfl
  have t76 : G 263 11598 :=
    G_add 263 11512 86 138407 t75 (chunk 138407 86 69713 (by decide +kernel)) rfl
  have t77 : G 263 11673 :=
    G_add 263 11598 75 139439 t76 (chunk 139439 75 70163 (by decide +kernel)) rfl
  have t78 : G 263 11750 :=
    G_add 263 11673 77 140339 t77 (chunk 140339 77 70625 (by decide +kernel)) rfl
  have t79 : G 263 11812 :=
    G_add 263 11750 62 141263 t78 (chunk 141263 62 70997 (by decide +kernel)) rfl
  have t80 : G 263 11877 :=
    G_add 263 11812 65 142007 t79 (chunk 142007 65 71387 (by decide +kernel)) rfl
  have t81 : G 263 11962 :=
    G_add 263 11877 85 142787 t80 (chunk 142787 85 71897 (by decide +kernel)) rfl
  have t82 : G 263 12039 :=
    G_add 263 11962 77 143807 t81 (chunk 143807 77 72359 (by decide +kernel)) rfl
  have t83 : G 263 12104 :=
    G_add 263 12039 65 144731 t82 (chunk 144731 65 72749 (by decide +kernel)) rfl
  have t84 : G 263 12190 :=
    G_add 263 12104 86 145511 t83 (chunk 145511 86 73265 (by decide +kernel)) rfl
  have t85 : G 263 12253 :=
    G_add 263 12190 63 146543 t84 (chunk 146543 63 73643 (by decide +kernel)) rfl
  have t86 : G 263 12342 :=
    G_add 263 12253 89 147299 t85 (chunk 147299 89 74177 (by decide +kernel)) rfl
  have t87 : G 263 12429 :=
    G_add 263 12342 87 148367 t86 (chunk 148367 87 74699 (by decide +kernel)) rfl
  have t88 : G 263 12498 :=
    G_add 263 12429 69 149411 t87 (chunk 149411 69 75113 (by decide +kernel)) rfl
  have t89 : G 263 12547 :=
    G_add 263 12498 49 150239 t88 (chunk 150239 49 75407 (by decide +kernel)) rfl
  have t90 : G 263 12624 :=
    G_add 263 12547 77 150827 t89 (chunk 150827 77 75869 (by decide +kernel)) rfl
  have t91 : G 263 12667 :=
    G_add 263 12624 43 151751 t90 (chunk 151751 43 76127 (by decide +kernel)) rfl
  have t92 : G 263 12748 :=
    G_add 263 12667 81 152267 t91 (chunk 152267 81 76613 (by decide +kernel)) rfl
  have t93 : G 263 12818 :=
    G_add 263 12748 70 153239 t92 (chunk 153239 70 77033 (by decide +kernel)) rfl
  have t94 : G 263 12884 :=
    G_add 263 12818 66 154079 t93 (chunk 154079 66 77429 (by decide +kernel)) rfl
  have t95 : G 263 12947 :=
    G_add 263 12884 63 154871 t94 (chunk 154871 63 77807 (by decide +kernel)) rfl
  have t96 : G 263 13017 :=
    G_add 263 12947 70 155627 t95 (chunk 155627 70 78227 (by decide +kernel)) rfl
  have t97 : G 263 13082 :=
    G_add 263 13017 65 156467 t96 (chunk 156467 65 78617 (by decide +kernel)) rfl
  have t98 : G 263 13145 :=
    G_add 263 13082 63 157247 t97 (chunk 157247 63 78995 (by decide +kernel)) rfl
  have t99 : G 263 13215 :=
    G_add 263 13145 70 158003 t98 (chunk 158003 70 79415 (by decide +kernel)) rfl
  have t100 : G 263 13275 :=
    G_add 263 13215 60 158843 t99 (chunk 158843 60 79775 (by decide +kernel)) rfl
  have t101 : G 263 13340 :=
    G_add 263 13275 65 159563 t100 (chunk 159563 65 80165 (by decide +kernel)) rfl
  have t102 : G 263 13408 :=
    G_add 263 13340 68 160343 t101 (chunk 160343 68 80573 (by decide +kernel)) rfl
  have t103 : G 263 13459 :=
    G_add 263 13408 51 161159 t102 (chunk 161159 51 80879 (by decide +kernel)) rfl
  have t104 : G 263 13529 :=
    G_add 263 13459 70 161771 t103 (chunk 161771 70 81299 (by decide +kernel)) rfl
  have t105 : G 263 13585 :=
    G_add 263 13529 56 162611 t104 (chunk 162611 56 81635 (by decide +kernel)) rfl
  have t106 : G 263 13657 :=
    G_add 263 13585 72 163283 t105 (chunk 163283 72 82067 (by decide +kernel)) rfl
  have t107 : G 263 13728 :=
    G_add 263 13657 71 164147 t106 (chunk 164147 71 82493 (by decide +kernel)) rfl
  have t108 : G 263 13793 :=
    G_add 263 13728 65 164999 t107 (chunk 164999 65 82883 (by decide +kernel)) rfl
  have t109 : G 263 13863 :=
    G_add 263 13793 70 165779 t108 (chunk 165779 70 83303 (by decide +kernel)) rfl
  have t110 : G 263 13902 :=
    G_add 263 13863 39 166619 t109 (chunk 166619 39 83537 (by decide +kernel)) rfl
  have t111 : G 263 13959 :=
    G_add 263 13902 57 167087 t110 (chunk 167087 57 83879 (by decide +kernel)) rfl
  have t112 : G 263 14028 :=
    G_add 263 13959 69 167771 t111 (chunk 167771 69 84293 (by decide +kernel)) rfl
  have t113 : G 263 14085 :=
    G_add 263 14028 57 168599 t112 (chunk 168599 57 84635 (by decide +kernel)) rfl
  have t114 : G 263 14144 :=
    G_add 263 14085 59 169283 t113 (chunk 169283 59 84989 (by decide +kernel)) rfl
  have t115 : G 263 14192 :=
    G_add 263 14144 48 169991 t114 (chunk 169991 48 85277 (by decide +kernel)) rfl
  have t116 : G 263 14249 :=
    G_add 263 14192 57 170567 t115 (chunk 170567 57 85619 (by decide +kernel)) rfl
  have t117 : G 263 14304 :=
    G_add 263 14249 55 171251 t116 (chunk 171251 55 85949 (by decide +kernel)) rfl
  have t118 : G 263 14362 :=
    G_add 263 14304 58 171911 t117 (chunk 171911 58 86297 (by decide +kernel)) rfl
  have t119 : G 263 14428 :=
    G_add 263 14362 66 172607 t118 (chunk 172607 66 86693 (by decide +kernel)) rfl
  have t120 : G 263 14490 :=
    G_add 263 14428 62 173399 t119 (chunk 173399 62 87065 (by decide +kernel)) rfl
  have t121 : G 263 14542 :=
    G_add 263 14490 52 174143 t120 (chunk 174143 52 87377 (by decide +kernel)) rfl
  have t122 : G 263 14629 :=
    G_add 263 14542 87 174767 t121 (chunk 174767 87 87899 (by decide +kernel)) rfl
  have t123 : G 263 14670 :=
    G_add 263 14629 41 175811 t122 (chunk 175811 41 88145 (by decide +kernel)) rfl
  have t124 : G 263 14725 :=
    G_add 263 14670 55 176303 t123 (chunk 176303 55 88475 (by decide +kernel)) rfl
  have t125 : G 263 14794 :=
    G_add 263 14725 69 176963 t124 (chunk 176963 69 88889 (by decide +kernel)) rfl
  have t126 : G 263 14852 :=
    G_add 263 14794 58 177791 t125 (chunk 177791 58 89237 (by decide +kernel)) rfl
  have t127 : G 263 14924 :=
    G_add 263 14852 72 178487 t126 (chunk 178487 72 89669 (by decide +kernel)) rfl
  have t128 : G 263 14978 :=
    G_add 263 14924 54 179351 t127 (chunk 179351 54 89993 (by decide +kernel)) rfl
  have t129 : G 263 15030 :=
    G_add 263 14978 52 179999 t128 (chunk 179999 52 90305 (by decide +kernel)) rfl
  have t130 : G 263 15098 :=
    G_add 263 15030 68 180623 t129 (chunk 180623 68 90713 (by decide +kernel)) rfl
  have t131 : G 263 15147 :=
    G_add 263 15098 49 181439 t130 (chunk 181439 49 91007 (by decide +kernel)) rfl
  have t132 : G 263 15197 :=
    G_add 263 15147 50 182027 t131 (chunk 182027 50 91307 (by decide +kernel)) rfl
  have t133 : G 263 15250 :=
    G_add 263 15197 53 182627 t132 (chunk 182627 53 91625 (by decide +kernel)) rfl
  have t134 : G 263 15315 :=
    G_add 263 15250 65 183263 t133 (chunk 183263 65 92015 (by decide +kernel)) rfl
  have t135 : G 263 15370 :=
    G_add 263 15315 55 184043 t134 (chunk 184043 55 92345 (by decide +kernel)) rfl
  have t136 : G 263 15420 :=
    G_add 263 15370 50 184703 t135 (chunk 184703 50 92645 (by decide +kernel)) rfl
  have t137 : G 263 15464 :=
    G_add 263 15420 44 185303 t136 (chunk 185303 44 92909 (by decide +kernel)) rfl
  have t138 : G 263 15518 :=
    G_add 263 15464 54 185831 t137 (chunk 185831 54 93233 (by decide +kernel)) rfl
  have t139 : G 263 15572 :=
    G_add 263 15518 54 186479 t138 (chunk 186479 54 93557 (by decide +kernel)) rfl
  have t140 : G 263 15627 :=
    G_add 263 15572 55 187127 t139 (chunk 187127 55 93887 (by decide +kernel)) rfl
  have t141 : G 263 15685 :=
    G_add 263 15627 58 187787 t140 (chunk 187787 58 94235 (by decide +kernel)) rfl
  have t142 : G 263 15749 :=
    G_add 263 15685 64 188483 t141 (chunk 188483 64 94619 (by decide +kernel)) rfl
  have t143 : G 263 15802 :=
    G_add 263 15749 53 189251 t142 (chunk 189251 53 94937 (by decide +kernel)) rfl
  have t144 : G 263 15865 :=
    G_add 263 15802 63 189887 t143 (chunk 189887 63 95315 (by decide +kernel)) rfl
  have t145 : G 263 15923 :=
    G_add 263 15865 58 190643 t144 (chunk 190643 58 95663 (by decide +kernel)) rfl
  have t146 : G 263 15970 :=
    G_add 263 15923 47 191339 t145 (chunk 191339 47 95945 (by decide +kernel)) rfl
  have t147 : G 263 16029 :=
    G_add 263 15970 59 191903 t146 (chunk 191903 59 96299 (by decide +kernel)) rfl
  have t148 : G 263 16085 :=
    G_add 263 16029 56 192611 t147 (chunk 192611 56 96635 (by decide +kernel)) rfl
  have t149 : G 263 16132 :=
    G_add 263 16085 47 193283 t148 (chunk 193283 47 96917 (by decide +kernel)) rfl
  have t150 : G 263 16187 :=
    G_add 263 16132 55 193847 t149 (chunk 193847 55 97247 (by decide +kernel)) rfl
  have t151 : G 263 16245 :=
    G_add 263 16187 58 194507 t150 (chunk 194507 58 97595 (by decide +kernel)) rfl
  have t152 : G 263 16300 :=
    G_add 263 16245 55 195203 t151 (chunk 195203 55 97925 (by decide +kernel)) rfl
  have t153 : G 263 16352 :=
    G_add 263 16300 52 195863 t152 (chunk 195863 52 98237 (by decide +kernel)) rfl
  have t154 : G 263 16394 :=
    G_add 263 16352 42 196487 t153 (chunk 196487 42 98489 (by decide +kernel)) rfl
  have t155 : G 263 16449 :=
    G_add 263 16394 55 196991 t154 (chunk 196991 55 98819 (by decide +kernel)) rfl
  have t156 : G 263 16507 :=
    G_add 263 16449 58 197651 t155 (chunk 197651 58 99167 (by decide +kernel)) rfl
  have t157 : G 263 16558 :=
    G_add 263 16507 51 198347 t156 (chunk 198347 51 99473 (by decide +kernel)) rfl
  have t158 : G 263 16610 :=
    G_add 263 16558 52 198959 t157 (chunk 198959 52 99785 (by decide +kernel)) rfl
  have t159 : G 263 16659 :=
    G_add 263 16610 49 199583 t158 (chunk 199583 49 100079 (by decide +kernel)) rfl
  have t160 : G 263 16712 :=
    G_add 263 16659 53 200171 t159 (chunk 200171 53 100397 (by decide +kernel)) rfl
  have t161 : G 263 16752 :=
    G_add 263 16712 40 200807 t160 (chunk 200807 40 100637 (by decide +kernel)) rfl
  have t162 : G 263 16800 :=
    G_add 263 16752 48 201287 t161 (chunk 201287 48 100925 (by decide +kernel)) rfl
  have t163 : G 263 16849 :=
    G_add 263 16800 49 201863 t162 (chunk 201863 49 101219 (by decide +kernel)) rfl
  have t164 : G 263 16910 :=
    G_add 263 16849 61 202451 t163 (chunk 202451 61 101585 (by decide +kernel)) rfl
  have t165 : G 263 16959 :=
    G_add 263 16910 49 203183 t164 (chunk 203183 49 101879 (by decide +kernel)) rfl
  have t166 : G 263 17004 :=
    G_add 263 16959 45 203771 t165 (chunk 203771 45 102149 (by decide +kernel)) rfl
  have t167 : G 263 17050 :=
    G_add 263 17004 46 204311 t166 (chunk 204311 46 102425 (by decide +kernel)) rfl
  have t168 : G 263 17088 :=
    G_add 263 17050 38 204863 t167 (chunk 204863 38 102653 (by decide +kernel)) rfl
  have t169 : G 263 17132 :=
    G_add 263 17088 44 205319 t168 (chunk 205319 44 102917 (by decide +kernel)) rfl
  have t170 : G 263 17174 :=
    G_add 263 17132 42 205847 t169 (chunk 205847 42 103169 (by decide +kernel)) rfl
  have t171 : G 263 17212 :=
    G_add 263 17174 38 206351 t170 (chunk 206351 38 103397 (by decide +kernel)) rfl
  have t172 : G 263 17268 :=
    G_add 263 17212 56 206807 t171 (chunk 206807 56 103733 (by decide +kernel)) rfl
  have t173 : G 263 17323 :=
    G_add 263 17268 55 207479 t172 (chunk 207479 55 104063 (by decide +kernel)) rfl
  have t174 : G 263 17377 :=
    G_add 263 17323 54 208139 t173 (chunk 208139 54 104387 (by decide +kernel)) rfl
  have t175 : G 263 17422 :=
    G_add 263 17377 45 208787 t174 (chunk 208787 45 104657 (by decide +kernel)) rfl
  have t176 : G 263 17473 :=
    G_add 263 17422 51 209327 t175 (chunk 209327 51 104963 (by decide +kernel)) rfl
  have t177 : G 263 17517 :=
    G_add 263 17473 44 209939 t176 (chunk 209939 44 105227 (by decide +kernel)) rfl
  have t178 : G 263 17564 :=
    G_add 263 17517 47 210467 t177 (chunk 210467 47 105509 (by decide +kernel)) rfl
  have t179 : G 263 17609 :=
    G_add 263 17564 45 211031 t178 (chunk 211031 45 105779 (by decide +kernel)) rfl
  have t180 : G 263 17653 :=
    G_add 263 17609 44 211571 t179 (chunk 211571 44 106043 (by decide +kernel)) rfl
  have t181 : G 263 17704 :=
    G_add 263 17653 51 212099 t180 (chunk 212099 51 106349 (by decide +kernel)) rfl
  have t182 : G 263 17758 :=
    G_add 263 17704 54 212711 t181 (chunk 212711 54 106673 (by decide +kernel)) rfl
  have t183 : G 263 17797 :=
    G_add 263 17758 39 213359 t182 (chunk 213359 39 106907 (by decide +kernel)) rfl
  have t184 : G 263 17849 :=
    G_add 263 17797 52 213827 t183 (chunk 213827 52 107219 (by decide +kernel)) rfl
  have t185 : G 263 17892 :=
    G_add 263 17849 43 214451 t184 (chunk 214451 43 107477 (by decide +kernel)) rfl
  have t186 : G 263 17934 :=
    G_add 263 17892 42 214967 t185 (chunk 214967 42 107729 (by decide +kernel)) rfl
  have t187 : G 263 17980 :=
    G_add 263 17934 46 215471 t186 (chunk 215471 46 108005 (by decide +kernel)) rfl
  have t188 : G 263 18038 :=
    G_add 263 17980 58 216023 t187 (chunk 216023 58 108353 (by decide +kernel)) rfl
  have t189 : G 263 18084 :=
    G_add 263 18038 46 216719 t188 (chunk 216719 46 108629 (by decide +kernel)) rfl
  have t190 : G 263 18122 :=
    G_add 263 18084 38 217271 t189 (chunk 217271 38 108857 (by decide +kernel)) rfl
  have t191 : G 263 18159 :=
    G_add 263 18122 37 217727 t190 (chunk 217727 37 109079 (by decide +kernel)) rfl
  have t192 : G 263 18204 :=
    G_add 263 18159 45 218171 t191 (chunk 218171 45 109349 (by decide +kernel)) rfl
  have t193 : G 263 18235 :=
    G_add 263 18204 31 218711 t192 (chunk 218711 31 109535 (by decide +kernel)) rfl
  have t194 : G 263 18278 :=
    G_add 263 18235 43 219083 t193 (chunk 219083 43 109793 (by decide +kernel)) rfl
  have t195 : G 263 18315 :=
    G_add 263 18278 37 219599 t194 (chunk 219599 37 110015 (by decide +kernel)) rfl
  have t196 : G 263 18387 :=
    G_add 263 18315 72 220043 t195 (chunk 220043 72 110447 (by decide +kernel)) rfl
  have t197 : G 263 18429 :=
    G_add 263 18387 42 220907 t196 (chunk 220907 42 110699 (by decide +kernel)) rfl
  have t198 : G 263 18479 :=
    G_add 263 18429 50 221411 t197 (chunk 221411 50 110999 (by decide +kernel)) rfl
  have t199 : G 263 18532 :=
    G_add 263 18479 53 222011 t198 (chunk 222011 53 111317 (by decide +kernel)) rfl
  have t200 : G 263 18574 :=
    G_add 263 18532 42 222647 t199 (chunk 222647 42 111569 (by decide +kernel)) rfl
  have t201 : G 263 18604 :=
    G_add 263 18574 30 223151 t200 (chunk 223151 30 111749 (by decide +kernel)) rfl
  have t202 : G 263 18672 :=
    G_add 263 18604 68 223511 t201 (chunk 223511 68 112157 (by decide +kernel)) rfl
  have t203 : G 263 18708 :=
    G_add 263 18672 36 224327 t202 (chunk 224327 36 112373 (by decide +kernel)) rfl
  have t204 : G 263 18753 :=
    G_add 263 18708 45 224759 t203 (chunk 224759 45 112643 (by decide +kernel)) rfl
  have t205 : G 263 18793 :=
    G_add 263 18753 40 225299 t204 (chunk 225299 40 112883 (by decide +kernel)) rfl
  have t206 : G 263 18849 :=
    G_add 263 18793 56 225779 t205 (chunk 225779 56 113219 (by decide +kernel)) rfl
  have t207 : G 263 18887 :=
    G_add 263 18849 38 226451 t206 (chunk 226451 38 113447 (by decide +kernel)) rfl
  have t208 : G 263 18925 :=
    G_add 263 18887 38 226907 t207 (chunk 226907 38 113675 (by decide +kernel)) rfl
  have t209 : G 263 18969 :=
    G_add 263 18925 44 227363 t208 (chunk 227363 44 113939 (by decide +kernel)) rfl
  have t210 : G 263 19018 :=
    G_add 263 18969 49 227891 t209 (chunk 227891 49 114233 (by decide +kernel)) rfl
  have t211 : G 263 19059 :=
    G_add 263 19018 41 228479 t210 (chunk 228479 41 114479 (by decide +kernel)) rfl
  have t212 : G 263 19103 :=
    G_add 263 19059 44 228971 t211 (chunk 228971 44 114743 (by decide +kernel)) rfl
  have t213 : G 263 19144 :=
    G_add 263 19103 41 229499 t212 (chunk 229499 41 114989 (by decide +kernel)) rfl
  have t214 : G 263 19183 :=
    G_add 263 19144 39 229991 t213 (chunk 229991 39 115223 (by decide +kernel)) rfl
  have t215 : G 263 19234 :=
    G_add 263 19183 51 230459 t214 (chunk 230459 51 115529 (by decide +kernel)) rfl
  have t216 : G 263 19270 :=
    G_add 263 19234 36 231071 t215 (chunk 231071 36 115745 (by decide +kernel)) rfl
  have t217 : G 263 19314 :=
    G_add 263 19270 44 231503 t216 (chunk 231503 44 116009 (by decide +kernel)) rfl
  have t218 : G 263 19348 :=
    G_add 263 19314 34 232031 t217 (chunk 232031 34 116213 (by decide +kernel)) rfl
  have t219 : G 263 19382 :=
    G_add 263 19348 34 232439 t218 (chunk 232439 34 116417 (by decide +kernel)) rfl
  have t220 : G 263 19430 :=
    G_add 263 19382 48 232847 t219 (chunk 232847 48 116705 (by decide +kernel)) rfl
  have t221 : G 263 19489 :=
    G_add 263 19430 59 233423 t220 (chunk 233423 59 117059 (by decide +kernel)) rfl
  have t222 : G 263 19523 :=
    G_add 263 19489 34 234131 t221 (chunk 234131 34 117263 (by decide +kernel)) rfl
  have t223 : G 263 19557 :=
    G_add 263 19523 34 234539 t222 (chunk 234539 34 117467 (by decide +kernel)) rfl
  have t224 : G 263 19608 :=
    G_add 263 19557 51 234947 t223 (chunk 234947 51 117773 (by decide +kernel)) rfl
  have t225 : G 263 19652 :=
    G_add 263 19608 44 235559 t224 (chunk 235559 44 118037 (by decide +kernel)) rfl
  have t226 : G 263 19697 :=
    G_add 263 19652 45 236087 t225 (chunk 236087 45 118307 (by decide +kernel)) rfl
  have t227 : G 263 19740 :=
    G_add 263 19697 43 236627 t226 (chunk 236627 43 118565 (by decide +kernel)) rfl
  have t228 : G 263 19792 :=
    G_add 263 19740 52 237143 t227 (chunk 237143 52 118877 (by decide +kernel)) rfl
  have t229 : G 263 19824 :=
    G_add 263 19792 32 237767 t228 (chunk 237767 32 119069 (by decide +kernel)) rfl
  have t230 : G 263 19869 :=
    G_add 263 19824 45 238151 t229 (chunk 238151 45 119339 (by decide +kernel)) rfl
  have t231 : G 263 19902 :=
    G_add 263 19869 33 238691 t230 (chunk 238691 33 119537 (by decide +kernel)) rfl
  have t232 : G 263 19949 :=
    G_add 263 19902 47 239087 t231 (chunk 239087 47 119819 (by decide +kernel)) rfl
  have t233 : G 263 19982 :=
    G_add 263 19949 33 239651 t232 (chunk 239651 33 120017 (by decide +kernel)) rfl
  have t234 : G 263 20024 :=
    G_add 263 19982 42 240047 t233 (chunk 240047 42 120269 (by decide +kernel)) rfl
  have t235 : G 263 20068 :=
    G_add 263 20024 44 240551 t234 (chunk 240551 44 120533 (by decide +kernel)) rfl
  have t236 : G 263 20104 :=
    G_add 263 20068 36 241079 t235 (chunk 241079 36 120749 (by decide +kernel)) rfl
  have t237 : G 263 20132 :=
    G_add 263 20104 28 241511 t236 (chunk 241511 28 120917 (by decide +kernel)) rfl
  have t238 : G 263 20182 :=
    G_add 263 20132 50 241847 t237 (chunk 241847 50 121217 (by decide +kernel)) rfl
  have t239 : G 263 20223 :=
    G_add 263 20182 41 242447 t238 (chunk 242447 41 121463 (by decide +kernel)) rfl
  have t240 : G 263 20268 :=
    G_add 263 20223 45 242939 t239 (chunk 242939 45 121733 (by decide +kernel)) rfl
  have t241 : G 263 20304 :=
    G_add 263 20268 36 243479 t240 (chunk 243479 36 121949 (by decide +kernel)) rfl
  have t242 : G 263 20355 :=
    G_add 263 20304 51 243911 t241 (chunk 243911 51 122255 (by decide +kernel)) rfl
  have t243 : G 263 20398 :=
    G_add 263 20355 43 244523 t242 (chunk 244523 43 122513 (by decide +kernel)) rfl
  have t244 : G 263 20445 :=
    G_add 263 20398 47 245039 t243 (chunk 245039 47 122795 (by decide +kernel)) rfl
  have t245 : G 263 20479 :=
    G_add 263 20445 34 245603 t244 (chunk 245603 34 122999 (by decide +kernel)) rfl
  have t246 : G 263 20529 :=
    G_add 263 20479 50 246011 t245 (chunk 246011 50 123299 (by decide +kernel)) rfl
  have t247 : G 263 20567 :=
    G_add 263 20529 38 246611 t246 (chunk 246611 38 123527 (by decide +kernel)) rfl
  have t248 : G 263 20612 :=
    G_add 263 20567 45 247067 t247 (chunk 247067 45 123797 (by decide +kernel)) rfl
  have t249 : G 263 20655 :=
    G_add 263 20612 43 247607 t248 (chunk 247607 43 124055 (by decide +kernel)) rfl
  have t250 : G 263 20693 :=
    G_add 263 20655 38 248123 t249 (chunk 248123 38 124283 (by decide +kernel)) rfl
  have t251 : G 263 20737 :=
    G_add 263 20693 44 248579 t250 (chunk 248579 44 124547 (by decide +kernel)) rfl
  have t252 : G 263 20782 :=
    G_add 263 20737 45 249107 t251 (chunk 249107 45 124817 (by decide +kernel)) rfl
  have t253 : G 263 20814 :=
    G_add 263 20782 32 249647 t252 (chunk 249647 32 125009 (by decide +kernel)) rfl
  have t254 : G 263 20853 :=
    G_add 263 20814 39 250031 t253 (chunk 250031 39 125243 (by decide +kernel)) rfl
  have t255 : G 263 20888 :=
    G_add 263 20853 35 250499 t254 (chunk 250499 35 125453 (by decide +kernel)) rfl
  have t256 : G 263 20913 :=
    G_add 263 20888 25 250919 t255 (chunk 250919 25 125603 (by decide +kernel)) rfl
  have t257 : G 263 20958 :=
    G_add 263 20913 45 251219 t256 (chunk 251219 45 125873 (by decide +kernel)) rfl
  have t258 : G 263 20993 :=
    G_add 263 20958 35 251759 t257 (chunk 251759 35 126083 (by decide +kernel)) rfl
  have t259 : G 263 21042 :=
    G_add 263 20993 49 252179 t258 (chunk 252179 49 126377 (by decide +kernel)) rfl
  have t260 : G 263 21082 :=
    G_add 263 21042 40 252767 t259 (chunk 252767 40 126617 (by decide +kernel)) rfl
  have t261 : G 263 21125 :=
    G_add 263 21082 43 253247 t260 (chunk 253247 43 126875 (by decide +kernel)) rfl
  have t262 : G 263 21157 :=
    G_add 263 21125 32 253763 t261 (chunk 253763 32 127067 (by decide +kernel)) rfl
  have t263 : G 263 21203 :=
    G_add 263 21157 46 254147 t262 (chunk 254147 46 127343 (by decide +kernel)) rfl
  have t264 : G 263 21230 :=
    G_add 263 21203 27 254699 t263 (chunk 254699 27 127505 (by decide +kernel)) rfl
  have t265 : G 263 21265 :=
    G_add 263 21230 35 255023 t264 (chunk 255023 35 127715 (by decide +kernel)) rfl
  have t266 : G 263 21299 :=
    G_add 263 21265 34 255443 t265 (chunk 255443 34 127919 (by decide +kernel)) rfl
  have t267 : G 263 21328 :=
    G_add 263 21299 29 255851 t266 (chunk 255851 29 128093 (by decide +kernel)) rfl
  have t268 : G 263 21383 :=
    G_add 263 21328 55 256199 t267 (chunk 256199 55 128423 (by decide +kernel)) rfl
  have t269 : G 263 21423 :=
    G_add 263 21383 40 256859 t268 (chunk 256859 40 128663 (by decide +kernel)) rfl
  have t270 : G 263 21458 :=
    G_add 263 21423 35 257339 t269 (chunk 257339 35 128873 (by decide +kernel)) rfl
  have t271 : G 263 21488 :=
    G_add 263 21458 30 257759 t270 (chunk 257759 30 129053 (by decide +kernel)) rfl
  have t272 : G 263 21524 :=
    G_add 263 21488 36 258119 t271 (chunk 258119 36 129269 (by decide +kernel)) rfl
  have t273 : G 263 21549 :=
    G_add 263 21524 25 258551 t272 (chunk 258551 25 129419 (by decide +kernel)) rfl
  have t274 : G 263 21584 :=
    G_add 263 21549 35 258851 t273 (chunk 258851 35 129629 (by decide +kernel)) rfl
  have t275 : G 263 21617 :=
    G_add 263 21584 33 259271 t274 (chunk 259271 33 129827 (by decide +kernel)) rfl
  have t276 : G 263 21655 :=
    G_add 263 21617 38 259667 t275 (chunk 259667 38 130055 (by decide +kernel)) rfl
  have t277 : G 263 21690 :=
    G_add 263 21655 35 260123 t276 (chunk 260123 35 130265 (by decide +kernel)) rfl
  have t278 : G 263 21729 :=
    G_add 263 21690 39 260543 t277 (chunk 260543 39 130499 (by decide +kernel)) rfl
  have t279 : G 263 21777 :=
    G_add 263 21729 48 261011 t278 (chunk 261011 48 130787 (by decide +kernel)) rfl
  have t280 : G 263 21822 :=
    G_add 263 21777 45 261587 t279 (chunk 261587 45 131057 (by decide +kernel)) rfl
  have t281 : G 263 21862 :=
    G_add 263 21822 40 262127 t280 (chunk 262127 40 131297 (by decide +kernel)) rfl
  have t282 : G 263 21910 :=
    G_add 263 21862 48 262607 t281 (chunk 262607 48 131585 (by decide +kernel)) rfl
  have t283 : G 263 21944 :=
    G_add 263 21910 34 263183 t282 (chunk 263183 34 131789 (by decide +kernel)) rfl
  have t284 : G 263 21984 :=
    G_add 263 21944 40 263591 t283 (chunk 263591 40 132029 (by decide +kernel)) rfl
  have t285 : G 263 22028 :=
    G_add 263 21984 44 264071 t284 (chunk 264071 44 132293 (by decide +kernel)) rfl
  have t286 : G 263 22058 :=
    G_add 263 22028 30 264599 t285 (chunk 264599 30 132473 (by decide +kernel)) rfl
  have t287 : G 263 22095 :=
    G_add 263 22058 37 264959 t286 (chunk 264959 37 132695 (by decide +kernel)) rfl
  have t288 : G 263 22123 :=
    G_add 263 22095 28 265403 t287 (chunk 265403 28 132863 (by decide +kernel)) rfl
  have t289 : G 263 22158 :=
    G_add 263 22123 35 265739 t288 (chunk 265739 35 133073 (by decide +kernel)) rfl
  have t290 : G 263 22200 :=
    G_add 263 22158 42 266159 t289 (chunk 266159 42 133325 (by decide +kernel)) rfl
  have t291 : G 263 22242 :=
    G_add 263 22200 42 266663 t290 (chunk 266663 42 133577 (by decide +kernel)) rfl
  have t292 : G 263 22284 :=
    G_add 263 22242 42 267167 t291 (chunk 267167 42 133829 (by decide +kernel)) rfl
  have t293 : G 263 22327 :=
    G_add 263 22284 43 267671 t292 (chunk 267671 43 134087 (by decide +kernel)) rfl
  have t294 : G 263 22357 :=
    G_add 263 22327 30 268187 t293 (chunk 268187 30 134267 (by decide +kernel)) rfl
  have t295 : G 263 22410 :=
    G_add 263 22357 53 268547 t294 (chunk 268547 53 134585 (by decide +kernel)) rfl
  have t296 : G 263 22443 :=
    G_add 263 22410 33 269183 t295 (chunk 269183 33 134783 (by decide +kernel)) rfl
  have t297 : G 263 22484 :=
    G_add 263 22443 41 269579 t296 (chunk 269579 41 135029 (by decide +kernel)) rfl
  have t298 : G 263 22509 :=
    G_add 263 22484 25 270071 t297 (chunk 270071 25 135179 (by decide +kernel)) rfl
  have t299 : G 263 22544 :=
    G_add 263 22509 35 270371 t298 (chunk 270371 35 135389 (by decide +kernel)) rfl
  have t300 : G 263 22583 :=
    G_add 263 22544 39 270791 t299 (chunk 270791 39 135623 (by decide +kernel)) rfl
  have t301 : G 263 22622 :=
    G_add 263 22583 39 271259 t300 (chunk 271259 39 135857 (by decide +kernel)) rfl
  have t302 : G 263 22660 :=
    G_add 263 22622 38 271727 t301 (chunk 271727 38 136085 (by decide +kernel)) rfl
  have t303 : G 263 22687 :=
    G_add 263 22660 27 272183 t302 (chunk 272183 27 136247 (by decide +kernel)) rfl
  have t304 : G 263 22722 :=
    G_add 263 22687 35 272507 t303 (chunk 272507 35 136457 (by decide +kernel)) rfl
  have t305 : G 263 22770 :=
    G_add 263 22722 48 272927 t304 (chunk 272927 48 136745 (by decide +kernel)) rfl
  have t306 : G 263 22813 :=
    G_add 263 22770 43 273503 t305 (chunk 273503 43 137003 (by decide +kernel)) rfl
  have t307 : G 263 22845 :=
    G_add 263 22813 32 274019 t306 (chunk 274019 32 137195 (by decide +kernel)) rfl
  have t308 : G 263 22879 :=
    G_add 263 22845 34 274403 t307 (chunk 274403 34 137399 (by decide +kernel)) rfl
  have t309 : G 263 22908 :=
    G_add 263 22879 29 274811 t308 (chunk 274811 29 137573 (by decide +kernel)) rfl
  have t310 : G 263 22943 :=
    G_add 263 22908 35 275159 t309 (chunk 275159 35 137783 (by decide +kernel)) rfl
  have t311 : G 263 22979 :=
    G_add 263 22943 36 275579 t310 (chunk 275579 36 137999 (by decide +kernel)) rfl
  have t312 : G 263 23009 :=
    G_add 263 22979 30 276011 t311 (chunk 276011 30 138179 (by decide +kernel)) rfl
  have t313 : G 263 23034 :=
    G_add 263 23009 25 276371 t312 (chunk 276371 25 138329 (by decide +kernel)) rfl
  have t314 : G 263 23073 :=
    G_add 263 23034 39 276671 t313 (chunk 276671 39 138563 (by decide +kernel)) rfl
  have t315 : G 263 23114 :=
    G_add 263 23073 41 277139 t314 (chunk 277139 41 138809 (by decide +kernel)) rfl
  have t316 : G 263 23138 :=
    G_add 263 23114 24 277631 t315 (chunk 277631 24 138953 (by decide +kernel)) rfl
  have t317 : G 263 23163 :=
    G_add 263 23138 25 277919 t316 (chunk 277919 25 139103 (by decide +kernel)) rfl
  have t318 : G 263 23198 :=
    G_add 263 23163 35 278219 t317 (chunk 278219 35 139313 (by decide +kernel)) rfl
  have t319 : G 263 23220 :=
    G_add 263 23198 22 278639 t318 (chunk 278639 22 139445 (by decide +kernel)) rfl
  have t320 : G 263 23257 :=
    G_add 263 23220 37 278903 t319 (chunk 278903 37 139667 (by decide +kernel)) rfl
  have t321 : G 263 23292 :=
    G_add 263 23257 35 279347 t320 (chunk 279347 35 139877 (by decide +kernel)) rfl
  have t322 : G 263 23328 :=
    G_add 263 23292 36 279767 t321 (chunk 279767 36 140093 (by decide +kernel)) rfl
  have t323 : G 263 23370 :=
    G_add 263 23328 42 280199 t322 (chunk 280199 42 140345 (by decide +kernel)) rfl
  have t324 : G 263 23407 :=
    G_add 263 23370 37 280703 t323 (chunk 280703 37 140567 (by decide +kernel)) rfl
  have t325 : G 263 23430 :=
    G_add 263 23407 23 281147 t324 (chunk 281147 23 140705 (by decide +kernel)) rfl
  have t326 : G 263 23472 :=
    G_add 263 23430 42 281423 t325 (chunk 281423 42 140957 (by decide +kernel)) rfl
  have t327 : G 263 23503 :=
    G_add 263 23472 31 281927 t326 (chunk 281927 31 141143 (by decide +kernel)) rfl
  have t328 : G 263 23540 :=
    G_add 263 23503 37 282299 t327 (chunk 282299 37 141365 (by decide +kernel)) rfl
  have t329 : G 263 23575 :=
    G_add 263 23540 35 282743 t328 (chunk 282743 35 141575 (by decide +kernel)) rfl
  have t330 : G 263 23610 :=
    G_add 263 23575 35 283163 t329 (chunk 283163 35 141785 (by decide +kernel)) rfl
  have t331 : G 263 23645 :=
    G_add 263 23610 35 283583 t330 (chunk 283583 35 141995 (by decide +kernel)) rfl
  have t332 : G 263 23682 :=
    G_add 263 23645 37 284003 t331 (chunk 284003 37 142217 (by decide +kernel)) rfl
  have t333 : G 263 23713 :=
    G_add 263 23682 31 284447 t332 (chunk 284447 31 142403 (by decide +kernel)) rfl
  have t334 : G 263 23744 :=
    G_add 263 23713 31 284819 t333 (chunk 284819 31 142589 (by decide +kernel)) rfl
  have t335 : G 263 23778 :=
    G_add 263 23744 34 285191 t334 (chunk 285191 34 142793 (by decide +kernel)) rfl
  have t336 : G 263 23813 :=
    G_add 263 23778 35 285599 t335 (chunk 285599 35 143003 (by decide +kernel)) rfl
  have t337 : G 263 23853 :=
    G_add 263 23813 40 286019 t336 (chunk 286019 40 143243 (by decide +kernel)) rfl
  have t338 : G 263 23902 :=
    G_add 263 23853 49 286499 t337 (chunk 286499 49 143537 (by decide +kernel)) rfl
  have t339 : G 263 23938 :=
    G_add 263 23902 36 287087 t338 (chunk 287087 36 143753 (by decide +kernel)) rfl
  have t340 : G 263 23980 :=
    G_add 263 23938 42 287519 t339 (chunk 287519 42 144005 (by decide +kernel)) rfl
  have t341 : G 263 24023 :=
    G_add 263 23980 43 288023 t340 (chunk 288023 43 144263 (by decide +kernel)) rfl
  have t342 : G 263 24048 :=
    G_add 263 24023 25 288539 t341 (chunk 288539 25 144413 (by decide +kernel)) rfl
  have t343 : G 263 24074 :=
    G_add 263 24048 26 288839 t342 (chunk 288839 26 144569 (by decide +kernel)) rfl
  have t344 : G 263 24122 :=
    G_add 263 24074 48 289151 t343 (chunk 289151 48 144857 (by decide +kernel)) rfl
  have t345 : G 263 24160 :=
    G_add 263 24122 38 289727 t344 (chunk 289727 38 145085 (by decide +kernel)) rfl
  have t346 : G 263 24188 :=
    G_add 263 24160 28 290183 t345 (chunk 290183 28 145253 (by decide +kernel)) rfl
  have t347 : G 263 24227 :=
    G_add 263 24188 39 290519 t346 (chunk 290519 39 145487 (by decide +kernel)) rfl
  have t348 : G 263 24258 :=
    G_add 263 24227 31 290987 t347 (chunk 290987 31 145673 (by decide +kernel)) rfl
  have t349 : G 263 24279 :=
    G_add 263 24258 21 291359 t348 (chunk 291359 21 145799 (by decide +kernel)) rfl
  have t350 : G 263 24310 :=
    G_add 263 24279 31 291611 t349 (chunk 291611 31 145985 (by decide +kernel)) rfl
  have t351 : G 263 24347 :=
    G_add 263 24310 37 291983 t350 (chunk 291983 37 146207 (by decide +kernel)) rfl
  have t352 : G 263 24392 :=
    G_add 263 24347 45 292427 t351 (chunk 292427 45 146477 (by decide +kernel)) rfl
  have t353 : G 263 24433 :=
    G_add 263 24392 41 292967 t352 (chunk 292967 41 146723 (by decide +kernel)) rfl
  have t354 : G 263 24464 :=
    G_add 263 24433 31 293459 t353 (chunk 293459 31 146909 (by decide +kernel)) rfl
  have t355 : G 263 24504 :=
    G_add 263 24464 40 293831 t354 (chunk 293831 40 147149 (by decide +kernel)) rfl
  have t356 : G 263 24533 :=
    G_add 263 24504 29 294311 t355 (chunk 294311 29 147323 (by decide +kernel)) rfl
  have t357 : G 263 24569 :=
    G_add 263 24533 36 294659 t356 (chunk 294659 36 147539 (by decide +kernel)) rfl
  have t358 : G 263 24609 :=
    G_add 263 24569 40 295091 t357 (chunk 295091 40 147779 (by decide +kernel)) rfl
  have t359 : G 263 24640 :=
    G_add 263 24609 31 295571 t358 (chunk 295571 31 147965 (by decide +kernel)) rfl
  have t360 : G 263 24679 :=
    G_add 263 24640 39 295943 t359 (chunk 295943 39 148199 (by decide +kernel)) rfl
  have t361 : G 263 24709 :=
    G_add 263 24679 30 296411 t360 (chunk 296411 30 148379 (by decide +kernel)) rfl
  have t362 : G 263 24734 :=
    G_add 263 24709 25 296771 t361 (chunk 296771 25 148529 (by decide +kernel)) rfl
  have t363 : G 263 24769 :=
    G_add 263 24734 35 297071 t362 (chunk 297071 35 148739 (by decide +kernel)) rfl
  have t364 : G 263 24804 :=
    G_add 263 24769 35 297491 t363 (chunk 297491 35 148949 (by decide +kernel)) rfl
  have t365 : G 263 24837 :=
    G_add 263 24804 33 297911 t364 (chunk 297911 33 149147 (by decide +kernel)) rfl
  have t366 : G 263 24869 :=
    G_add 263 24837 32 298307 t365 (chunk 298307 32 149339 (by decide +kernel)) rfl
  have t367 : G 263 24907 :=
    G_add 263 24869 38 298691 t366 (chunk 298691 38 149567 (by decide +kernel)) rfl
  have t368 : G 263 24959 :=
    G_add 263 24907 52 299147 t367 (chunk 299147 52 149879 (by decide +kernel)) rfl
  have t369 : G 263 24998 :=
    G_add 263 24959 39 299771 t368 (chunk 299771 39 150113 (by decide +kernel)) rfl
  have t370 : G 263 25030 :=
    G_add 263 24998 32 300239 t369 (chunk 300239 32 150305 (by decide +kernel)) rfl
  have t371 : G 263 25072 :=
    G_add 263 25030 42 300623 t370 (chunk 300623 42 150557 (by decide +kernel)) rfl
  have t372 : G 263 25095 :=
    G_add 263 25072 23 301127 t371 (chunk 301127 23 150695 (by decide +kernel)) rfl
  have t373 : G 263 25140 :=
    G_add 263 25095 45 301403 t372 (chunk 301403 45 150965 (by decide +kernel)) rfl
  have t374 : G 263 25168 :=
    G_add 263 25140 28 301943 t373 (chunk 301943 28 151133 (by decide +kernel)) rfl
  have t375 : G 263 25193 :=
    G_add 263 25168 25 302279 t374 (chunk 302279 25 151283 (by decide +kernel)) rfl
  have t376 : G 263 25219 :=
    G_add 263 25193 26 302579 t375 (chunk 302579 26 151439 (by decide +kernel)) rfl
  have t377 : G 263 25252 :=
    G_add 263 25219 33 302891 t376 (chunk 302891 33 151637 (by decide +kernel)) rfl
  have t378 : G 263 25282 :=
    G_add 263 25252 30 303287 t377 (chunk 303287 30 151817 (by decide +kernel)) rfl
  have t379 : G 263 25308 :=
    G_add 263 25282 26 303647 t378 (chunk 303647 26 151973 (by decide +kernel)) rfl
  have t380 : G 263 25333 :=
    G_add 263 25308 25 303959 t379 (chunk 303959 25 152123 (by decide +kernel)) rfl
  have t381 : G 263 25360 :=
    G_add 263 25333 27 304259 t380 (chunk 304259 27 152285 (by decide +kernel)) rfl
  have t382 : G 263 25387 :=
    G_add 263 25360 27 304583 t381 (chunk 304583 27 152447 (by decide +kernel)) rfl
  have t383 : G 263 25423 :=
    G_add 263 25387 36 304907 t382 (chunk 304907 36 152663 (by decide +kernel)) rfl
  have t384 : G 263 25443 :=
    G_add 263 25423 20 305339 t383 (chunk 305339 20 152783 (by decide +kernel)) rfl
  have t385 : G 263 25478 :=
    G_add 263 25443 35 305579 t384 (chunk 305579 35 152993 (by decide +kernel)) rfl
  have t386 : G 263 25500 :=
    G_add 263 25478 22 305999 t385 (chunk 305999 22 153125 (by decide +kernel)) rfl
  have t387 : G 263 25523 :=
    G_add 263 25500 23 306263 t386 (chunk 306263 23 153263 (by decide +kernel)) rfl
  have t388 : G 263 25563 :=
    G_add 263 25523 40 306539 t387 (chunk 306539 40 153503 (by decide +kernel)) rfl
  have t389 : G 263 25583 :=
    G_add 263 25563 20 307019 t388 (chunk 307019 20 153623 (by decide +kernel)) rfl
  have t390 : G 263 25618 :=
    G_add 263 25583 35 307259 t389 (chunk 307259 35 153833 (by decide +kernel)) rfl
  have t391 : G 263 25645 :=
    G_add 263 25618 27 307679 t390 (chunk 307679 27 153995 (by decide +kernel)) rfl
  have t392 : G 263 25680 :=
    G_add 263 25645 35 308003 t391 (chunk 308003 35 154205 (by decide +kernel)) rfl
  have t393 : G 263 25722 :=
    G_add 263 25680 42 308423 t392 (chunk 308423 42 154457 (by decide +kernel)) rfl
  have t394 : G 263 25739 :=
    G_add 263 25722 17 308927 t393 (chunk 308927 17 154559 (by decide +kernel)) rfl
  have t395 : G 263 25775 :=
    G_add 263 25739 36 309131 t394 (chunk 309131 36 154775 (by decide +kernel)) rfl
  have t396 : G 263 25813 :=
    G_add 263 25775 38 309563 t395 (chunk 309563 38 155003 (by decide +kernel)) rfl
  have t397 : G 263 25835 :=
    G_add 263 25813 22 310019 t396 (chunk 310019 22 155135 (by decide +kernel)) rfl
  have t398 : G 263 25865 :=
    G_add 263 25835 30 310283 t397 (chunk 310283 30 155315 (by decide +kernel)) rfl
  have t399 : G 263 25905 :=
    G_add 263 25865 40 310643 t398 (chunk 310643 40 155555 (by decide +kernel)) rfl
  have t400 : G 263 25933 :=
    G_add 263 25905 28 311123 t399 (chunk 311123 28 155723 (by decide +kernel)) rfl
  have t401 : G 263 25967 :=
    G_add 263 25933 34 311459 t400 (chunk 311459 34 155927 (by decide +kernel)) rfl
  have t402 : G 263 25992 :=
    G_add 263 25967 25 311867 t401 (chunk 311867 25 156077 (by decide +kernel)) rfl
  have t403 : G 263 26025 :=
    G_add 263 25992 33 312167 t402 (chunk 312167 33 156275 (by decide +kernel)) rfl
  have t404 : G 263 26057 :=
    G_add 263 26025 32 312563 t403 (chunk 312563 32 156467 (by decide +kernel)) rfl
  have t405 : G 263 26090 :=
    G_add 263 26057 33 312947 t404 (chunk 312947 33 156665 (by decide +kernel)) rfl
  have t406 : G 263 26128 :=
    G_add 263 26090 38 313343 t405 (chunk 313343 38 156893 (by decide +kernel)) rfl
  have t407 : G 263 26157 :=
    G_add 263 26128 29 313799 t406 (chunk 313799 29 157067 (by decide +kernel)) rfl
  have t408 : G 263 26180 :=
    G_add 263 26157 23 314147 t407 (chunk 314147 23 157205 (by decide +kernel)) rfl
  have t409 : G 263 26207 :=
    G_add 263 26180 27 314423 t408 (chunk 314423 27 157367 (by decide +kernel)) rfl
  have t410 : G 263 26232 :=
    G_add 263 26207 25 314747 t409 (chunk 314747 25 157517 (by decide +kernel)) rfl
  have t411 : G 263 26268 :=
    G_add 263 26232 36 315047 t410 (chunk 315047 36 157733 (by decide +kernel)) rfl
  have t412 : G 263 26295 :=
    G_add 263 26268 27 315479 t411 (chunk 315479 27 157895 (by decide +kernel)) rfl
  have t413 : G 263 26332 :=
    G_add 263 26295 37 315803 t412 (chunk 315803 37 158117 (by decide +kernel)) rfl
  have t414 : G 263 26360 :=
    G_add 263 26332 28 316247 t413 (chunk 316247 28 158285 (by decide +kernel)) rfl
  have t415 : G 263 26395 :=
    G_add 263 26360 35 316583 t414 (chunk 316583 35 158495 (by decide +kernel)) rfl
  have t416 : G 263 26422 :=
    G_add 263 26395 27 317003 t415 (chunk 317003 27 158657 (by decide +kernel)) rfl
  have t417 : G 263 26442 :=
    G_add 263 26422 20 317327 t416 (chunk 317327 20 158777 (by decide +kernel)) rfl
  have t418 : G 263 26473 :=
    G_add 263 26442 31 317567 t417 (chunk 317567 31 158963 (by decide +kernel)) rfl
  have t419 : G 263 26495 :=
    G_add 263 26473 22 317939 t418 (chunk 317939 22 159095 (by decide +kernel)) rfl
  have t420 : G 263 26517 :=
    G_add 263 26495 22 318203 t419 (chunk 318203 22 159227 (by decide +kernel)) rfl
  have t421 : G 263 26554 :=
    G_add 263 26517 37 318467 t420 (chunk 318467 37 159449 (by decide +kernel)) rfl
  have t422 : G 263 26590 :=
    G_add 263 26554 36 318911 t421 (chunk 318911 36 159665 (by decide +kernel)) rfl
  have t423 : G 263 26619 :=
    G_add 263 26590 29 319343 t422 (chunk 319343 29 159839 (by decide +kernel)) rfl
  have t424 : G 263 26647 :=
    G_add 263 26619 28 319691 t423 (chunk 319691 28 160007 (by decide +kernel)) rfl
  have t425 : G 263 26670 :=
    G_add 263 26647 23 320027 t424 (chunk 320027 23 160145 (by decide +kernel)) rfl
  have t426 : G 263 26708 :=
    G_add 263 26670 38 320303 t425 (chunk 320303 38 160373 (by decide +kernel)) rfl
  have t427 : G 263 26747 :=
    G_add 263 26708 39 320759 t426 (chunk 320759 39 160607 (by decide +kernel)) rfl
  have t428 : G 263 26767 :=
    G_add 263 26747 20 321227 t427 (chunk 321227 20 160727 (by decide +kernel)) rfl
  have t429 : G 263 26804 :=
    G_add 263 26767 37 321467 t428 (chunk 321467 37 160949 (by decide +kernel)) rfl
  have t430 : G 263 26832 :=
    G_add 263 26804 28 321911 t429 (chunk 321911 28 161117 (by decide +kernel)) rfl
  have t431 : G 263 26859 :=
    G_add 263 26832 27 322247 t430 (chunk 322247 27 161279 (by decide +kernel)) rfl
  have t432 : G 263 26888 :=
    G_add 263 26859 29 322571 t431 (chunk 322571 29 161453 (by decide +kernel)) rfl
  have t433 : G 263 26923 :=
    G_add 263 26888 35 322919 t432 (chunk 322919 35 161663 (by decide +kernel)) rfl
  have t434 : G 263 26954 :=
    G_add 263 26923 31 323339 t433 (chunk 323339 31 161849 (by decide +kernel)) rfl
  have t435 : G 263 26983 :=
    G_add 263 26954 29 323711 t434 (chunk 323711 29 162023 (by decide +kernel)) rfl
  have t436 : G 263 27012 :=
    G_add 263 26983 29 324059 t435 (chunk 324059 29 162197 (by decide +kernel)) rfl
  have t437 : G 263 27037 :=
    G_add 263 27012 25 324407 t436 (chunk 324407 25 162347 (by decide +kernel)) rfl
  have t438 : G 263 27063 :=
    G_add 263 27037 26 324707 t437 (chunk 324707 26 162503 (by decide +kernel)) rfl
  have t439 : G 263 27088 :=
    G_add 263 27063 25 325019 t438 (chunk 325019 25 162653 (by decide +kernel)) rfl
  have t440 : G 263 27114 :=
    G_add 263 27088 26 325319 t439 (chunk 325319 26 162809 (by decide +kernel)) rfl
  have t441 : G 263 27150 :=
    G_add 263 27114 36 325631 t440 (chunk 325631 36 163025 (by decide +kernel)) rfl
  have t442 : G 263 27180 :=
    G_add 263 27150 30 326063 t441 (chunk 326063 30 163205 (by decide +kernel)) rfl
  have t443 : G 263 27224 :=
    G_add 263 27180 44 326423 t442 (chunk 326423 44 163469 (by decide +kernel)) rfl
  have t444 : G 263 27249 :=
    G_add 263 27224 25 326951 t443 (chunk 326951 25 163619 (by decide +kernel)) rfl
  have t445 : G 263 27269 :=
    G_add 263 27249 20 327251 t444 (chunk 327251 20 163739 (by decide +kernel)) rfl
  have t446 : G 263 27310 :=
    G_add 263 27269 41 327491 t445 (chunk 327491 41 163985 (by decide +kernel)) rfl
  have t447 : G 263 27339 :=
    G_add 263 27310 29 327983 t446 (chunk 327983 29 164159 (by decide +kernel)) rfl
  have t448 : G 263 27374 :=
    G_add 263 27339 35 328331 t447 (chunk 328331 35 164369 (by decide +kernel)) rfl
  have t449 : G 263 27399 :=
    G_add 263 27374 25 328751 t448 (chunk 328751 25 164519 (by decide +kernel)) rfl
  have t450 : G 263 27438 :=
    G_add 263 27399 39 329051 t449 (chunk 329051 39 164753 (by decide +kernel)) rfl
  have t451 : G 263 27455 :=
    G_add 263 27438 17 329519 t450 (chunk 329519 17 164855 (by decide +kernel)) rfl
  have t452 : G 263 27492 :=
    G_add 263 27455 37 329723 t451 (chunk 329723 37 165077 (by decide +kernel)) rfl
  have t453 : G 263 27515 :=
    G_add 263 27492 23 330167 t452 (chunk 330167 23 165215 (by decide +kernel)) rfl
  have t454 : G 263 27542 :=
    G_add 263 27515 27 330443 t453 (chunk 330443 27 165377 (by decide +kernel)) rfl
  have t455 : G 263 27570 :=
    G_add 263 27542 28 330767 t454 (chunk 330767 28 165545 (by decide +kernel)) rfl
  have t456 : G 263 27594 :=
    G_add 263 27570 24 331103 t455 (chunk 331103 24 165689 (by decide +kernel)) rfl
  have t457 : G 263 27634 :=
    G_add 263 27594 40 331391 t456 (chunk 331391 40 165929 (by decide +kernel)) rfl
  have t458 : G 263 27660 :=
    G_add 263 27634 26 331871 t457 (chunk 331871 26 166085 (by decide +kernel)) rfl
  have t459 : G 263 27685 :=
    G_add 263 27660 25 332183 t458 (chunk 332183 25 166235 (by decide +kernel)) rfl
  have t460 : G 263 27733 :=
    G_add 263 27685 48 332483 t459 (chunk 332483 48 166523 (by decide +kernel)) rfl
  have t461 : G 263 27755 :=
    G_add 263 27733 22 333059 t460 (chunk 333059 22 166655 (by decide +kernel)) rfl
  have t462 : G 263 27780 :=
    G_add 263 27755 25 333323 t461 (chunk 333323 25 166805 (by decide +kernel)) rfl
  have t463 : G 263 27805 :=
    G_add 263 27780 25 333623 t462 (chunk 333623 25 166955 (by decide +kernel)) rfl
  have t464 : G 263 27830 :=
    G_add 263 27805 25 333923 t463 (chunk 333923 25 167105 (by decide +kernel)) rfl
  have t465 : G 263 27854 :=
    G_add 263 27830 24 334223 t464 (chunk 334223 24 167249 (by decide +kernel)) rfl
  have t466 : G 263 27889 :=
    G_add 263 27854 35 334511 t465 (chunk 334511 35 167459 (by decide +kernel)) rfl
  have t467 : G 263 27915 :=
    G_add 263 27889 26 334931 t466 (chunk 334931 26 167615 (by decide +kernel)) rfl
  have t468 : G 263 27943 :=
    G_add 263 27915 28 335243 t467 (chunk 335243 28 167783 (by decide +kernel)) rfl
  have t469 : G 263 27969 :=
    G_add 263 27943 26 335579 t468 (chunk 335579 26 167939 (by decide +kernel)) rfl
  have t470 : G 263 28010 :=
    G_add 263 27969 41 335891 t469 (chunk 335891 41 168185 (by decide +kernel)) rfl
  have t471 : G 263 28028 :=
    G_add 263 28010 18 336383 t470 (chunk 336383 18 168293 (by decide +kernel)) rfl
  have t472 : G 263 28052 :=
    G_add 263 28028 24 336599 t471 (chunk 336599 24 168437 (by decide +kernel)) rfl
  have t473 : G 263 28080 :=
    G_add 263 28052 28 336887 t472 (chunk 336887 28 168605 (by decide +kernel)) rfl
  have t474 : G 263 28110 :=
    G_add 263 28080 30 337223 t473 (chunk 337223 30 168785 (by decide +kernel)) rfl
  have t475 : G 263 28137 :=
    G_add 263 28110 27 337583 t474 (chunk 337583 27 168947 (by decide +kernel)) rfl
  have t476 : G 263 28164 :=
    G_add 263 28137 27 337907 t475 (chunk 337907 27 169109 (by decide +kernel)) rfl
  have t477 : G 263 28188 :=
    G_add 263 28164 24 338231 t476 (chunk 338231 24 169253 (by decide +kernel)) rfl
  have t478 : G 263 28207 :=
    G_add 263 28188 19 338519 t477 (chunk 338519 19 169367 (by decide +kernel)) rfl
  have t479 : G 263 28237 :=
    G_add 263 28207 30 338747 t478 (chunk 338747 30 169547 (by decide +kernel)) rfl
  have t480 : G 263 28273 :=
    G_add 263 28237 36 339107 t479 (chunk 339107 36 169763 (by decide +kernel)) rfl
  have t481 : G 263 28298 :=
    G_add 263 28273 25 339539 t480 (chunk 339539 25 169913 (by decide +kernel)) rfl
  have t482 : G 263 28320 :=
    G_add 263 28298 22 339839 t481 (chunk 339839 22 170045 (by decide +kernel)) rfl
  have t483 : G 263 28363 :=
    G_add 263 28320 43 340103 t482 (chunk 340103 43 170303 (by decide +kernel)) rfl
  have t484 : G 263 28389 :=
    G_add 263 28363 26 340619 t483 (chunk 340619 26 170459 (by decide +kernel)) rfl
  have t485 : G 263 28409 :=
    G_add 263 28389 20 340931 t484 (chunk 340931 20 170579 (by decide +kernel)) rfl
  have t486 : G 263 28433 :=
    G_add 263 28409 24 341171 t485 (chunk 341171 24 170723 (by decide +kernel)) rfl
  have t487 : G 263 28468 :=
    G_add 263 28433 35 341459 t486 (chunk 341459 35 170933 (by decide +kernel)) rfl
  have t488 : G 263 28489 :=
    G_add 263 28468 21 341879 t487 (chunk 341879 21 171059 (by decide +kernel)) rfl
  have t489 : G 263 28507 :=
    G_add 263 28489 18 342131 t488 (chunk 342131 18 171167 (by decide +kernel)) rfl
  have t490 : G 263 28533 :=
    G_add 263 28507 26 342347 t489 (chunk 342347 26 171323 (by decide +kernel)) rfl
  have t491 : G 263 28570 :=
    G_add 263 28533 37 342659 t490 (chunk 342659 37 171545 (by decide +kernel)) rfl
  have t492 : G 263 28595 :=
    G_add 263 28570 25 343103 t491 (chunk 343103 25 171695 (by decide +kernel)) rfl
  have t493 : G 263 28627 :=
    G_add 263 28595 32 343403 t492 (chunk 343403 32 171887 (by decide +kernel)) rfl
  have t494 : G 263 28662 :=
    G_add 263 28627 35 343787 t493 (chunk 343787 35 172097 (by decide +kernel)) rfl
  have t495 : G 263 28683 :=
    G_add 263 28662 21 344207 t494 (chunk 344207 21 172223 (by decide +kernel)) rfl
  have t496 : G 263 28712 :=
    G_add 263 28683 29 344459 t495 (chunk 344459 29 172397 (by decide +kernel)) rfl
  have t497 : G 263 28740 :=
    G_add 263 28712 28 344807 t496 (chunk 344807 28 172565 (by decide +kernel)) rfl
  have t498 : G 263 28768 :=
    G_add 263 28740 28 345143 t497 (chunk 345143 28 172733 (by decide +kernel)) rfl
  have t499 : G 263 28794 :=
    G_add 263 28768 26 345479 t498 (chunk 345479 26 172889 (by decide +kernel)) rfl
  have t500 : G 263 28818 :=
    G_add 263 28794 24 345791 t499 (chunk 345791 24 173033 (by decide +kernel)) rfl
  have t501 : G 263 28844 :=
    G_add 263 28818 26 346079 t500 (chunk 346079 26 173189 (by decide +kernel)) rfl
  have t502 : G 263 28875 :=
    G_add 263 28844 31 346391 t501 (chunk 346391 31 173375 (by decide +kernel)) rfl
  have t503 : G 263 28918 :=
    G_add 263 28875 43 346763 t502 (chunk 346763 43 173633 (by decide +kernel)) rfl
  have t504 : G 263 28944 :=
    G_add 263 28918 26 347279 t503 (chunk 347279 26 173789 (by decide +kernel)) rfl
  have t505 : G 263 28977 :=
    G_add 263 28944 33 347591 t504 (chunk 347591 33 173987 (by decide +kernel)) rfl
  have t506 : G 263 29005 :=
    G_add 263 28977 28 347987 t505 (chunk 347987 28 174155 (by decide +kernel)) rfl
  have t507 : G 263 29034 :=
    G_add 263 29005 29 348323 t506 (chunk 348323 29 174329 (by decide +kernel)) rfl
  have t508 : G 263 29055 :=
    G_add 263 29034 21 348671 t507 (chunk 348671 21 174455 (by decide +kernel)) rfl
  have t509 : G 263 29089 :=
    G_add 263 29055 34 348923 t508 (chunk 348923 34 174659 (by decide +kernel)) rfl
  have t510 : G 263 29128 :=
    G_add 263 29089 39 349331 t509 (chunk 349331 39 174893 (by decide +kernel)) rfl
  have t511 : G 263 29145 :=
    G_add 263 29128 17 349799 t510 (chunk 349799 17 174995 (by decide +kernel)) rfl
  have t512 : G 263 29174 :=
    G_add 263 29145 29 350003 t511 (chunk 350003 29 175169 (by decide +kernel)) rfl
  have t513 : G 263 29203 :=
    G_add 263 29174 29 350351 t512 (chunk 350351 29 175343 (by decide +kernel)) rfl
  have t514 : G 263 29229 :=
    G_add 263 29203 26 350699 t513 (chunk 350699 26 175499 (by decide +kernel)) rfl
  have t515 : G 263 29252 :=
    G_add 263 29229 23 351011 t514 (chunk 351011 23 175637 (by decide +kernel)) rfl
  have t516 : G 263 29274 :=
    G_add 263 29252 22 351287 t515 (chunk 351287 22 175769 (by decide +kernel)) rfl
  have t517 : G 263 29295 :=
    G_add 263 29274 21 351551 t516 (chunk 351551 21 175895 (by decide +kernel)) rfl
  have t518 : G 263 29319 :=
    G_add 263 29295 24 351803 t517 (chunk 351803 24 176039 (by decide +kernel)) rfl
  have t519 : G 263 29350 :=
    G_add 263 29319 31 352091 t518 (chunk 352091 31 176225 (by decide +kernel)) rfl
  have t520 : G 263 29377 :=
    G_add 263 29350 27 352463 t519 (chunk 352463 27 176387 (by decide +kernel)) rfl
  have t521 : G 263 29405 :=
    G_add 263 29377 28 352787 t520 (chunk 352787 28 176555 (by decide +kernel)) rfl
  have t522 : G 263 29438 :=
    G_add 263 29405 33 353123 t521 (chunk 353123 33 176753 (by decide +kernel)) rfl
  have t523 : G 263 29457 :=
    G_add 263 29438 19 353519 t522 (chunk 353519 19 176867 (by decide +kernel)) rfl
  have t524 : G 263 29475 :=
    G_add 263 29457 18 353747 t523 (chunk 353747 18 176975 (by decide +kernel)) rfl
  have t525 : G 263 29505 :=
    G_add 263 29475 30 353963 t524 (chunk 353963 30 177155 (by decide +kernel)) rfl
  have t526 : G 263 29532 :=
    G_add 263 29505 27 354323 t525 (chunk 354323 27 177317 (by decide +kernel)) rfl
  have t527 : G 263 29562 :=
    G_add 263 29532 30 354647 t526 (chunk 354647 30 177497 (by decide +kernel)) rfl
  have t528 : G 263 29590 :=
    G_add 263 29562 28 355007 t527 (chunk 355007 28 177665 (by decide +kernel)) rfl
  have t529 : G 263 29614 :=
    G_add 263 29590 24 355343 t528 (chunk 355343 24 177809 (by decide +kernel)) rfl
  have t530 : G 263 29644 :=
    G_add 263 29614 30 355631 t529 (chunk 355631 30 177989 (by decide +kernel)) rfl
  have t531 : G 263 29677 :=
    G_add 263 29644 33 355991 t530 (chunk 355991 33 178187 (by decide +kernel)) rfl
  have t532 : G 263 29700 :=
    G_add 263 29677 23 356387 t531 (chunk 356387 23 178325 (by decide +kernel)) rfl
  have t533 : G 263 29737 :=
    G_add 263 29700 37 356663 t532 (chunk 356663 37 178547 (by decide +kernel)) rfl
  have t534 : G 263 29758 :=
    G_add 263 29737 21 357107 t533 (chunk 357107 21 178673 (by decide +kernel)) rfl
  have t535 : G 263 29779 :=
    G_add 263 29758 21 357359 t534 (chunk 357359 21 178799 (by decide +kernel)) rfl
  have t536 : G 263 29805 :=
    G_add 263 29779 26 357611 t535 (chunk 357611 26 178955 (by decide +kernel)) rfl
  have t537 : G 263 29839 :=
    G_add 263 29805 34 357923 t536 (chunk 357923 34 179159 (by decide +kernel)) rfl
  have t538 : G 263 29862 :=
    G_add 263 29839 23 358331 t537 (chunk 358331 23 179297 (by decide +kernel)) rfl
  have t539 : G 263 29884 :=
    G_add 263 29862 22 358607 t538 (chunk 358607 22 179429 (by decide +kernel)) rfl
  have t540 : G 263 29904 :=
    G_add 263 29884 20 358871 t539 (chunk 358871 20 179549 (by decide +kernel)) rfl
  have t541 : G 263 29918 :=
    G_add 263 29904 14 359111 t540 (chunk 359111 14 179633 (by decide +kernel)) rfl
  have t542 : G 263 29963 :=
    G_add 263 29918 45 359279 t541 (chunk 359279 45 179903 (by decide +kernel)) rfl
  have t543 : G 263 29984 :=
    G_add 263 29963 21 359819 t542 (chunk 359819 21 180029 (by decide +kernel)) rfl
  have t544 : G 263 30029 :=
    G_add 263 29984 45 360071 t543 (chunk 360071 45 180299 (by decide +kernel)) rfl
  have t545 : G 263 30058 :=
    G_add 263 30029 29 360611 t544 (chunk 360611 29 180473 (by decide +kernel)) rfl
  have t546 : G 263 30100 :=
    G_add 263 30058 42 360959 t545 (chunk 360959 42 180725 (by decide +kernel)) rfl
  have t547 : G 263 30125 :=
    G_add 263 30100 25 361463 t546 (chunk 361463 25 180875 (by decide +kernel)) rfl
  have t548 : G 263 30145 :=
    G_add 263 30125 20 361763 t547 (chunk 361763 20 180995 (by decide +kernel)) rfl
  have t549 : G 263 30169 :=
    G_add 263 30145 24 362003 t548 (chunk 362003 24 181139 (by decide +kernel)) rfl
  have t550 : G 263 30208 :=
    G_add 263 30169 39 362291 t549 (chunk 362291 39 181373 (by decide +kernel)) rfl
  have t551 : G 263 30227 :=
    G_add 263 30208 19 362759 t550 (chunk 362759 19 181487 (by decide +kernel)) rfl
  have t552 : G 263 30255 :=
    G_add 263 30227 28 362987 t551 (chunk 362987 28 181655 (by decide +kernel)) rfl
  have t553 : G 263 30283 :=
    G_add 263 30255 28 363323 t552 (chunk 363323 28 181823 (by decide +kernel)) rfl
  have t554 : G 263 30307 :=
    G_add 263 30283 24 363659 t553 (chunk 363659 24 181967 (by decide +kernel)) rfl
  have t555 : G 263 30327 :=
    G_add 263 30307 20 363947 t554 (chunk 363947 20 182087 (by decide +kernel)) rfl
  have t556 : G 263 30360 :=
    G_add 263 30327 33 364187 t555 (chunk 364187 33 182285 (by decide +kernel)) rfl
  have t557 : G 263 30388 :=
    G_add 263 30360 28 364583 t556 (chunk 364583 28 182453 (by decide +kernel)) rfl
  have t558 : G 263 30414 :=
    G_add 263 30388 26 364919 t557 (chunk 364919 26 182609 (by decide +kernel)) rfl
  have t559 : G 263 30437 :=
    G_add 263 30414 23 365231 t558 (chunk 365231 23 182747 (by decide +kernel)) rfl
  have t560 : G 263 30458 :=
    G_add 263 30437 21 365507 t559 (chunk 365507 21 182873 (by decide +kernel)) rfl
  have t561 : G 263 30499 :=
    G_add 263 30458 41 365759 t560 (chunk 365759 41 183119 (by decide +kernel)) rfl
  have t562 : G 263 30528 :=
    G_add 263 30499 29 366251 t561 (chunk 366251 29 183293 (by decide +kernel)) rfl
  have t563 : G 263 30560 :=
    G_add 263 30528 32 366599 t562 (chunk 366599 32 183485 (by decide +kernel)) rfl
  have t564 : G 263 30577 :=
    G_add 263 30560 17 366983 t563 (chunk 366983 17 183587 (by decide +kernel)) rfl
  have t565 : G 263 30608 :=
    G_add 263 30577 31 367187 t564 (chunk 367187 31 183773 (by decide +kernel)) rfl
  have t566 : G 263 30654 :=
    G_add 263 30608 46 367559 t565 (chunk 367559 46 184049 (by decide +kernel)) rfl
  have t567 : G 263 30675 :=
    G_add 263 30654 21 368111 t566 (chunk 368111 21 184175 (by decide +kernel)) rfl
  have t568 : G 263 30693 :=
    G_add 263 30675 18 368363 t567 (chunk 368363 18 184283 (by decide +kernel)) rfl
  have t569 : G 263 30734 :=
    G_add 263 30693 41 368579 t568 (chunk 368579 41 184529 (by decide +kernel)) rfl
  have t570 : G 263 30770 :=
    G_add 263 30734 36 369071 t569 (chunk 369071 36 184745 (by decide +kernel)) rfl
  have t571 : G 263 30799 :=
    G_add 263 30770 29 369503 t570 (chunk 369503 29 184919 (by decide +kernel)) rfl
  have t572 : G 263 30828 :=
    G_add 263 30799 29 369851 t571 (chunk 369851 29 185093 (by decide +kernel)) rfl
  have t573 : G 263 30854 :=
    G_add 263 30828 26 370199 t572 (chunk 370199 26 185249 (by decide +kernel)) rfl
  have t574 : G 263 30884 :=
    G_add 263 30854 30 370511 t573 (chunk 370511 30 185429 (by decide +kernel)) rfl
  have t575 : G 263 30912 :=
    G_add 263 30884 28 370871 t574 (chunk 370871 28 185597 (by decide +kernel)) rfl
  have t576 : G 263 30947 :=
    G_add 263 30912 35 371207 t575 (chunk 371207 35 185807 (by decide +kernel)) rfl
  have t577 : G 263 30965 :=
    G_add 263 30947 18 371627 t576 (chunk 371627 18 185915 (by decide +kernel)) rfl
  have t578 : G 263 30987 :=
    G_add 263 30965 22 371843 t577 (chunk 371843 22 186047 (by decide +kernel)) rfl
  have t579 : G 263 31009 :=
    G_add 263 30987 22 372107 t578 (chunk 372107 22 186179 (by decide +kernel)) rfl
  have t580 : G 263 31048 :=
    G_add 263 31009 39 372371 t579 (chunk 372371 39 186413 (by decide +kernel)) rfl
  have t581 : G 263 31074 :=
    G_add 263 31048 26 372839 t580 (chunk 372839 26 186569 (by decide +kernel)) rfl
  have t582 : G 263 31100 :=
    G_add 263 31074 26 373151 t581 (chunk 373151 26 186725 (by decide +kernel)) rfl
  have t583 : G 263 31134 :=
    G_add 263 31100 34 373463 t582 (chunk 373463 34 186929 (by decide +kernel)) rfl
  have t584 : G 263 31163 :=
    G_add 263 31134 29 373871 t583 (chunk 373871 29 187103 (by decide +kernel)) rfl
  have t585 : G 263 31192 :=
    G_add 263 31163 29 374219 t584 (chunk 374219 29 187277 (by decide +kernel)) rfl
  have t586 : G 263 31213 :=
    G_add 263 31192 21 374567 t585 (chunk 374567 21 187403 (by decide +kernel)) rfl
  have t587 : G 263 31245 :=
    G_add 263 31213 32 374819 t586 (chunk 374819 32 187595 (by decide +kernel)) rfl
  have t588 : G 263 31262 :=
    G_add 263 31245 17 375203 t587 (chunk 375203 17 187697 (by decide +kernel)) rfl
  have t589 : G 263 31287 :=
    G_add 263 31262 25 375407 t588 (chunk 375407 25 187847 (by decide +kernel)) rfl
  have t590 : G 263 31309 :=
    G_add 263 31287 22 375707 t589 (chunk 375707 22 187979 (by decide +kernel)) rfl
  have t591 : G 263 31335 :=
    G_add 263 31309 26 375971 t590 (chunk 375971 26 188135 (by decide +kernel)) rfl
  have t592 : G 263 31360 :=
    G_add 263 31335 25 376283 t591 (chunk 376283 25 188285 (by decide +kernel)) rfl
  have t593 : G 263 31389 :=
    G_add 263 31360 29 376583 t592 (chunk 376583 29 188459 (by decide +kernel)) rfl
  have t594 : G 263 31413 :=
    G_add 263 31389 24 376931 t593 (chunk 376931 24 188603 (by decide +kernel)) rfl
  have t595 : G 263 31427 :=
    G_add 263 31413 14 377219 t594 (chunk 377219 14 188687 (by decide +kernel)) rfl
  have t596 : G 263 31459 :=
    G_add 263 31427 32 377387 t595 (chunk 377387 32 188879 (by decide +kernel)) rfl
  have t597 : G 263 31478 :=
    G_add 263 31459 19 377771 t596 (chunk 377771 19 188993 (by decide +kernel)) rfl
  have t598 : G 263 31498 :=
    G_add 263 31478 20 377999 t597 (chunk 377999 20 189113 (by decide +kernel)) rfl
  have t599 : G 263 31534 :=
    G_add 263 31498 36 378239 t598 (chunk 378239 36 189329 (by decide +kernel)) rfl
  have t600 : G 263 31575 :=
    G_add 263 31534 41 378671 t599 (chunk 378671 41 189575 (by decide +kernel)) rfl
  have t601 : G 263 31590 :=
    G_add 263 31575 15 379163 t600 (chunk 379163 15 189665 (by decide +kernel)) rfl
  have t602 : G 263 31612 :=
    G_add 263 31590 22 379343 t601 (chunk 379343 22 189797 (by decide +kernel)) rfl
  have t603 : G 263 31627 :=
    G_add 263 31612 15 379607 t602 (chunk 379607 15 189887 (by decide +kernel)) rfl
  have t604 : G 263 31657 :=
    G_add 263 31627 30 379787 t603 (chunk 379787 30 190067 (by decide +kernel)) rfl
  have t605 : G 263 31675 :=
    G_add 263 31657 18 380147 t604 (chunk 380147 18 190175 (by decide +kernel)) rfl
  have t606 : G 263 31708 :=
    G_add 263 31675 33 380363 t605 (chunk 380363 33 190373 (by decide +kernel)) rfl
  have t607 : G 263 31729 :=
    G_add 263 31708 21 380759 t606 (chunk 380759 21 190499 (by decide +kernel)) rfl
  have t608 : G 263 31755 :=
    G_add 263 31729 26 381011 t607 (chunk 381011 26 190655 (by decide +kernel)) rfl
  have t609 : G 263 31772 :=
    G_add 263 31755 17 381323 t608 (chunk 381323 17 190757 (by decide +kernel)) rfl
  have t610 : G 263 31804 :=
    G_add 263 31772 32 381527 t609 (chunk 381527 32 190949 (by decide +kernel)) rfl
  have t611 : G 263 31839 :=
    G_add 263 31804 35 381911 t610 (chunk 381911 35 191159 (by decide +kernel)) rfl
  have t612 : G 263 31865 :=
    G_add 263 31839 26 382331 t611 (chunk 382331 26 191315 (by decide +kernel)) rfl
  have t613 : G 263 31882 :=
    G_add 263 31865 17 382643 t612 (chunk 382643 17 191417 (by decide +kernel)) rfl
  have t614 : G 263 31907 :=
    G_add 263 31882 25 382847 t613 (chunk 382847 25 191567 (by decide +kernel)) rfl
  have t615 : G 263 31930 :=
    G_add 263 31907 23 383147 t614 (chunk 383147 23 191705 (by decide +kernel)) rfl
  have t616 : G 263 31949 :=
    G_add 263 31930 19 383423 t615 (chunk 383423 19 191819 (by decide +kernel)) rfl
  have t617 : G 263 31972 :=
    G_add 263 31949 23 383651 t616 (chunk 383651 23 191957 (by decide +kernel)) rfl
  have t618 : G 263 31995 :=
    G_add 263 31972 23 383927 t617 (chunk 383927 23 192095 (by decide +kernel)) rfl
  have t619 : G 263 32018 :=
    G_add 263 31995 23 384203 t618 (chunk 384203 23 192233 (by decide +kernel)) rfl
  have t620 : G 263 32043 :=
    G_add 263 32018 25 384479 t619 (chunk 384479 25 192383 (by decide +kernel)) rfl
  have t621 : G 263 32068 :=
    G_add 263 32043 25 384779 t620 (chunk 384779 25 192533 (by decide +kernel)) rfl
  have t622 : G 263 32093 :=
    G_add 263 32068 25 385079 t621 (chunk 385079 25 192683 (by decide +kernel)) rfl
  have t623 : G 263 32112 :=
    G_add 263 32093 19 385379 t622 (chunk 385379 19 192797 (by decide +kernel)) rfl
  have t624 : G 263 32137 :=
    G_add 263 32112 25 385607 t623 (chunk 385607 25 192947 (by decide +kernel)) rfl
  have t625 : G 263 32163 :=
    G_add 263 32137 26 385907 t624 (chunk 385907 26 193103 (by decide +kernel)) rfl
  have t626 : G 263 32184 :=
    G_add 263 32163 21 386219 t625 (chunk 386219 21 193229 (by decide +kernel)) rfl
  have t627 : G 263 32212 :=
    G_add 263 32184 28 386471 t626 (chunk 386471 28 193397 (by decide +kernel)) rfl
  have t628 : G 263 32235 :=
    G_add 263 32212 23 386807 t627 (chunk 386807 23 193535 (by decide +kernel)) rfl
  have t629 : G 263 32270 :=
    G_add 263 32235 35 387083 t628 (chunk 387083 35 193745 (by decide +kernel)) rfl
  have t630 : G 263 32287 :=
    G_add 263 32270 17 387503 t629 (chunk 387503 17 193847 (by decide +kernel)) rfl
  have t631 : G 263 32309 :=
    G_add 263 32287 22 387707 t630 (chunk 387707 22 193979 (by decide +kernel)) rfl
  have t632 : G 263 32333 :=
    G_add 263 32309 24 387971 t631 (chunk 387971 24 194123 (by decide +kernel)) rfl
  have t633 : G 263 32354 :=
    G_add 263 32333 21 388259 t632 (chunk 388259 21 194249 (by decide +kernel)) rfl
  have t634 : G 263 32383 :=
    G_add 263 32354 29 388511 t633 (chunk 388511 29 194423 (by decide +kernel)) rfl
  have t635 : G 263 32403 :=
    G_add 263 32383 20 388859 t634 (chunk 388859 20 194543 (by decide +kernel)) rfl
  have t636 : G 263 32422 :=
    G_add 263 32403 19 389099 t635 (chunk 389099 19 194657 (by decide +kernel)) rfl
  have t637 : G 263 32442 :=
    G_add 263 32422 20 389327 t636 (chunk 389327 20 194777 (by decide +kernel)) rfl
  have t638 : G 263 32455 :=
    G_add 263 32442 13 389567 t637 (chunk 389567 13 194855 (by decide +kernel)) rfl
  have t639 : G 263 32478 :=
    G_add 263 32455 23 389723 t638 (chunk 389723 23 194993 (by decide +kernel)) rfl
  have t640 : G 263 32500 :=
    G_add 263 32478 22 389999 t639 (chunk 389999 22 195125 (by decide +kernel)) rfl
  have t641 : G 263 32519 :=
    G_add 263 32500 19 390263 t640 (chunk 390263 19 195239 (by decide +kernel)) rfl
  have t642 : G 263 32540 :=
    G_add 263 32519 21 390491 t641 (chunk 390491 21 195365 (by decide +kernel)) rfl
  have t643 : G 263 32565 :=
    G_add 263 32540 25 390743 t642 (chunk 390743 25 195515 (by decide +kernel)) rfl
  have t644 : G 263 32584 :=
    G_add 263 32565 19 391043 t643 (chunk 391043 19 195629 (by decide +kernel)) rfl
  have t645 : G 263 32602 :=
    G_add 263 32584 18 391271 t644 (chunk 391271 18 195737 (by decide +kernel)) rfl
  have t646 : G 263 32624 :=
    G_add 263 32602 22 391487 t645 (chunk 391487 22 195869 (by decide +kernel)) rfl
  have t647 : G 263 32648 :=
    G_add 263 32624 24 391751 t646 (chunk 391751 24 196013 (by decide +kernel)) rfl
  have t648 : G 263 32673 :=
    G_add 263 32648 25 392039 t647 (chunk 392039 25 196163 (by decide +kernel)) rfl
  have t649 : G 263 32689 :=
    G_add 263 32673 16 392339 t648 (chunk 392339 16 196259 (by decide +kernel)) rfl
  have t650 : G 263 32712 :=
    G_add 263 32689 23 392531 t649 (chunk 392531 23 196397 (by decide +kernel)) rfl
  have t651 : G 263 32738 :=
    G_add 263 32712 26 392807 t650 (chunk 392807 26 196553 (by decide +kernel)) rfl
  have t652 : G 263 32754 :=
    G_add 263 32738 16 393119 t651 (chunk 393119 16 196649 (by decide +kernel)) rfl
  have t653 : G 263 32784 :=
    G_add 263 32754 30 393311 t652 (chunk 393311 30 196829 (by decide +kernel)) rfl
  have t654 : G 263 32813 :=
    G_add 263 32784 29 393671 t653 (chunk 393671 29 197003 (by decide +kernel)) rfl
  have t655 : G 263 32834 :=
    G_add 263 32813 21 394019 t654 (chunk 394019 21 197129 (by decide +kernel)) rfl
  have t656 : G 263 32863 :=
    G_add 263 32834 29 394271 t655 (chunk 394271 29 197303 (by decide +kernel)) rfl
  have t657 : G 263 32885 :=
    G_add 263 32863 22 394619 t656 (chunk 394619 22 197435 (by decide +kernel)) rfl
  have t658 : G 263 32904 :=
    G_add 263 32885 19 394883 t657 (chunk 394883 19 197549 (by decide +kernel)) rfl
  have t659 : G 263 32933 :=
    G_add 263 32904 29 395111 t658 (chunk 395111 29 197723 (by decide +kernel)) rfl
  have t660 : G 263 32969 :=
    G_add 263 32933 36 395459 t659 (chunk 395459 36 197939 (by decide +kernel)) rfl
  have t661 : G 263 32998 :=
    G_add 263 32969 29 395891 t660 (chunk 395891 29 198113 (by decide +kernel)) rfl
  have t662 : G 263 33017 :=
    G_add 263 32998 19 396239 t661 (chunk 396239 19 198227 (by decide +kernel)) rfl
  have t663 : G 263 33038 :=
    G_add 263 33017 21 396467 t662 (chunk 396467 21 198353 (by decide +kernel)) rfl
  have t664 : G 263 33060 :=
    G_add 263 33038 22 396719 t663 (chunk 396719 22 198485 (by decide +kernel)) rfl
  have t665 : G 263 33083 :=
    G_add 263 33060 23 396983 t664 (chunk 396983 23 198623 (by decide +kernel)) rfl
  have t666 : G 263 33115 :=
    G_add 263 33083 32 397259 t665 (chunk 397259 32 198815 (by decide +kernel)) rfl
  have t667 : G 263 33145 :=
    G_add 263 33115 30 397643 t666 (chunk 397643 30 198995 (by decide +kernel)) rfl
  have t668 : G 263 33167 :=
    G_add 263 33145 22 398003 t667 (chunk 398003 22 199127 (by decide +kernel)) rfl
  have t669 : G 263 33190 :=
    G_add 263 33167 23 398267 t668 (chunk 398267 23 199265 (by decide +kernel)) rfl
  have t670 : G 263 33208 :=
    G_add 263 33190 18 398543 t669 (chunk 398543 18 199373 (by decide +kernel)) rfl
  have t671 : G 263 33234 :=
    G_add 263 33208 26 398759 t670 (chunk 398759 26 199529 (by decide +kernel)) rfl
  have t672 : G 263 33262 :=
    G_add 263 33234 28 399071 t671 (chunk 399071 28 199697 (by decide +kernel)) rfl
  have t673 : G 263 33297 :=
    G_add 263 33262 35 399407 t672 (chunk 399407 35 199907 (by decide +kernel)) rfl
  have t674 : G 263 33312 :=
    G_add 263 33297 15 399827 t673 (chunk 399827 15 199997 (by decide +kernel)) rfl
  exact t674

end A320H1

open A320H1 in
theorem result : OMA.R_oeis_a320044_R1_H2_R1.H1 := by
  intro p hp h256 hlt h12
  exact big p (by omega) (by omega) (by omega) hp

end Child0

-- Adapted from proofs/oeis-a320044.R1.H2.R1.H2.lean
namespace Child1

-- Credit: @vavo
open Real Finset


-- Integrating the cosine expansion of cos(t)^47 gives these odd sine coefficients.
-- The normalization makes the approximation equal to one at pi/2.
private noncomputable def weights : Fin 24 → ℝ := ![194982739369178378479801875/154742504910672534362390528,
  59794706739881369400472575/154742504910672534362390528,
  30357312652555156772547615/154742504910672534362390528,
  16865173695863975984748675/154742504910672534362390528,
  9369540942146653324860375/154742504910672534362390528,
  5022543890617798490755875/154742504910672534362390528,
  2549906898313651541460675/154742504910672534362390528,
  1211891235542617184221095/154742504910672534362390528,
  1069315796067015162548025/309485009821345068724781056,
  434889199357398511084125/309485009821345068724781056,
  162017544858638660992125/309485009821345068724781056,
  54945080430320937206025/309485009821345068724781056,
  16849824665298420743181/309485009821345068724781056,
  4638340123080145850225/309485009821345068724781056,
  1136435420355389636625/309485009821345068724781056,
  245334693724364512125/309485009821345068724781056,
  46093184881547271975/309485009821345068724781056,
  7419878541907609635/309485009821345068724781056,
  1002686289446974275/309485009821345068724781056,
  110612381364156375/309485009821345068724781056,
  9565150494904875/309485009821345068724781056,
  608017318280775/309485009821345068724781056,
  25260622885095/309485009821345068724781056,
  514589420475/309485009821345068724781056]

private noncomputable def approx (t : ℝ) : ℝ := ∑ i, weights i * sin ((2*(i.val:ℝ)+1)*t)

private theorem sineStep (u t : ℝ) : sin ((u+4)*t) =
    2*(1-2*sin t^2)*sin ((u+2)*t)-sin (u*t) := by
  have h := Real.sin_add_sin ((u+4)*t) (u*t)
  rw [show ((u+4)*t+u*t)/2 = (u+2)*t by ring,
    show ((u+4)*t-u*t)/2 = 2*t by ring, Real.cos_two_mul',
    show cos t^2 = 1-sin t^2 by linarith only [sin_sq_add_cos_sq t]] at h
  linarith only [h]

private noncomputable def sinePoly (s : ℝ) : ℝ := s * (24185702762325 + (s^2) * (-185423721177825 + (s^2) * (1223796559773645 + (s^2) * (-6118982798868225 + (s^2) * (23796044217820875 + (s^2) * (-73984064749952175 + (s^2) * (187805702826801675 + (s^2) * (-395286288806887335 + (s^2) * (697564039070977650 + (s^2) * (-1040227075807598250 + (s^2) * (1317620962689624450 + (s^2) * (-1421780722586037450 + (s^2) * (1308038264779154454 + (s^2) * (-1024816304314152350 + (s^2) * (681528084149805750 + (s^2) * (-382535118200213550 + (s^2) * (179675585821312425 + (s^2) * (-69756403907097765 + (s^2) * (21995262493229025 + (s^2) * (-5491394819497125 + (s^2) * (1044704380294575 + (s^2) * (-142301925555075 + (s^2) * (12361581411855 + (s^2) * -514589420475))))))))))))))))))))))) / 4398046511104

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem approx_poly (t : ℝ) : approx t = sinePoly (sin t) := by
  have h1 : sin (3*t) = sin t * (3 + sin t^2 * (-4)) := by rw [Real.sin_three_mul]; ring
  have h2 : sin (5*t) = sin t * (5 + (sin t^2) * (-20 + (sin t^2) * 16)) := by
    have h := sineStep (1:ℝ) t
    norm_num at h
    rw [h, h1]
    ring
  have h3 : sin (7*t) = sin t * (7 + (sin t^2) * (-56 + (sin t^2) * (112 + (sin t^2) * -64))) := by
    have h := sineStep (3:ℝ) t
    norm_num at h
    rw [h, h2, h1]
    ring
  have h4 : sin (9*t) = sin t * (9 + (sin t^2) * (-120 + (sin t^2) * (432 + (sin t^2) * (-576 + (sin t^2) * 256)))) := by
    have h := sineStep (5:ℝ) t
    norm_num at h
    rw [h, h3, h2]
    ring
  have h5 : sin (11*t) = sin t * (11 + (sin t^2) * (-220 + (sin t^2) * (1232 + (sin t^2) * (-2816 + (sin t^2) * (2816 + (sin t^2) * -1024))))) := by
    have h := sineStep (7:ℝ) t
    norm_num at h
    rw [h, h4, h3]
    ring
  have h6 : sin (13*t) = sin t * (13 + (sin t^2) * (-364 + (sin t^2) * (2912 + (sin t^2) * (-9984 + (sin t^2) * (16640 + (sin t^2) * (-13312 + (sin t^2) * 4096)))))) := by
    have h := sineStep (9:ℝ) t
    norm_num at h
    rw [h, h5, h4]
    ring
  have h7 : sin (15*t) = sin t * (15 + (sin t^2) * (-560 + (sin t^2) * (6048 + (sin t^2) * (-28800 + (sin t^2) * (70400 + (sin t^2) * (-92160 + (sin t^2) * (61440 + (sin t^2) * -16384))))))) := by
    have h := sineStep (11:ℝ) t
    norm_num at h
    rw [h, h6, h5]
    ring
  have h8 : sin (17*t) = sin t * (17 + (sin t^2) * (-816 + (sin t^2) * (11424 + (sin t^2) * (-71808 + (sin t^2) * (239360 + (sin t^2) * (-452608 + (sin t^2) * (487424 + (sin t^2) * (-278528 + (sin t^2) * 65536)))))))) := by
    have h := sineStep (13:ℝ) t
    norm_num at h
    rw [h, h7, h6]
    ring
  have h9 : sin (19*t) = sin t * (19 + (sin t^2) * (-1140 + (sin t^2) * (20064 + (sin t^2) * (-160512 + (sin t^2) * (695552 + (sin t^2) * (-1770496 + (sin t^2) * (2723840 + (sin t^2) * (-2490368 + (sin t^2) * (1245184 + (sin t^2) * -262144))))))))) := by
    have h := sineStep (15:ℝ) t
    norm_num at h
    rw [h, h8, h7]
    ring
  have h10 : sin (21*t) = sin t * (21 + (sin t^2) * (-1540 + (sin t^2) * (33264 + (sin t^2) * (-329472 + (sin t^2) * (1793792 + (sin t^2) * (-5870592 + (sin t^2) * (12042240 + (sin t^2) * (-15597568 + (sin t^2) * (12386304 + (sin t^2) * (-5505024 + (sin t^2) * 1048576)))))))))) := by
    have h := sineStep (17:ℝ) t
    norm_num at h
    rw [h, h9, h8]
    ring
  have h11 : sin (23*t) = sin t * (23 + (sin t^2) * (-2024 + (sin t^2) * (52624 + (sin t^2) * (-631488 + (sin t^2) * (4209920 + (sin t^2) * (-17145856 + (sin t^2) * (44843008 + (sin t^2) * (-76873728 + (sin t^2) * (85917696 + (sin t^2) * (-60293120 + (sin t^2) * (24117248 + (sin t^2) * -4194304))))))))))) := by
    have h := sineStep (19:ℝ) t
    norm_num at h
    rw [h, h10, h9]
    ring
  have h12 : sin (25*t) = sin t * (25 + (sin t^2) * (-2600 + (sin t^2) * (80080 + (sin t^2) * (-1144000 + (sin t^2) * (9152000 + (sin t^2) * (-45260800 + (sin t^2) * (146227200 + (sin t^2) * (-317521920 + (sin t^2) * (466944000 + (sin t^2) * (-458752000 + (sin t^2) * (288358400 + (sin t^2) * (-104857600 + (sin t^2) * 16777216)))))))))))) := by
    have h := sineStep (21:ℝ) t
    norm_num at h
    rw [h, h11, h10]
    ring
  have h13 : sin (27*t) = sin t * (27 + (sin t^2) * (-3276 + (sin t^2) * (117936 + (sin t^2) * (-1976832 + (sin t^2) * (18670080 + (sin t^2) * (-109983744 + (sin t^2) * (428654592 + (sin t^2) * (-1143078912 + (sin t^2) * (2118057984 + (sin t^2) * (-2724986880 + (sin t^2) * (2387607552 + (sin t^2) * (-1358954496 + (sin t^2) * (452984832 + (sin t^2) * -67108864))))))))))))) := by
    have h := sineStep (23:ℝ) t
    norm_num at h
    rw [h, h12, h11]
    ring
  have h14 : sin (29*t) = sin t * (29 + (sin t^2) * (-4060 + (sin t^2) * (168896 + (sin t^2) * (-3281408 + (sin t^2) * (36095488 + (sin t^2) * (-249387008 + (sin t^2) * (1151016960 + (sin t^2) * (-3683254272 + (sin t^2) * (8341487616 + (sin t^2) * (-13463453696 + (sin t^2) * (15386804224 + (sin t^2) * (-12163481600 + (sin t^2) * (6325010432 + (sin t^2) * (-1946157056 + (sin t^2) * 268435456)))))))))))))) := by
    have h := sineStep (25:ℝ) t
    norm_num at h
    rw [h, h13, h12]
    ring
  have h15 : sin (31*t) = sin t * (31 + (sin t^2) * (-4960 + (sin t^2) * (236096 + (sin t^2) * (-5261568 + (sin t^2) * (66646528 + (sin t^2) * (-533172224 + (sin t^2) * (2870927360 + (sin t^2) * (-10827497472 + (sin t^2) * (29297934336 + (sin t^2) * (-57567870976 + (sin t^2) * (82239815680 + (sin t^2) * (-84515225600 + (sin t^2) * (60850962432 + (sin t^2) * (-29125246976 + (sin t^2) * (8321499136 + (sin t^2) * -1073741824))))))))))))))) := by
    have h := sineStep (27:ℝ) t
    norm_num at h
    rw [h, h14, h13]
    ring
  have h16 : sin (33*t) = sin t * (33 + (sin t^2) * (-5984 + (sin t^2) * (323136 + (sin t^2) * (-8186112 + (sin t^2) * (118243840 + (sin t^2) * (-1083543552 + (sin t^2) * (6723526656 + (sin t^2) * (-29455450112 + (sin t^2) * (93564370944 + (sin t^2) * (-218864025600 + (sin t^2) * (379364311040 + (sin t^2) * (-485826232320 + (sin t^2) * (453437816832 + (sin t^2) * (-299708186624 + (sin t^2) * (132875550720 + (sin t^2) * (-35433480192 + (sin t^2) * 4294967296)))))))))))))))) := by
    have h := sineStep (29:ℝ) t
    norm_num at h
    rw [h, h15, h14]
    ring
  have h17 : sin (35*t) = sin t * (35 + (sin t^2) * (-7140 + (sin t^2) * (434112 + (sin t^2) * (-12403200 + (sin t^2) * (202585600 + (sin t^2) * (-2106890240 + (sin t^2) * (14910300160 + (sin t^2) * (-74977509376 + (sin t^2) * (275652608000 + (sin t^2) * (-754417664000 + (sin t^2) * (1551944908800 + (sin t^2) * (-2404594483200 + (sin t^2) * (2789329600512 + (sin t^2) * (-2384042393600 + (sin t^2) * (1456262348800 + (sin t^2) * (-601295421440 + (sin t^2) * (150323855360 + (sin t^2) * -17179869184))))))))))))))))) := by
    have h := sineStep (31:ℝ) t
    norm_num at h
    rw [h, h16, h15]
    ring
  have h18 : sin (37*t) = sin t * (37 + (sin t^2) * (-8436 + (sin t^2) * (573648 + (sin t^2) * (-18356736 + (sin t^2) * (336540160 + (sin t^2) * (-3940579328 + (sin t^2) * (31524634624 + (sin t^2) * (-180140769280 + (sin t^2) * (757650882560 + (sin t^2) * (-2392581734400 + (sin t^2) * (5742196162560 + (sin t^2) * (-10531142369280 + (sin t^2) * (14743599316992 + (sin t^2) * (-15625695002624 + (sin t^2) * (12315818721280 + (sin t^2) * (-6992206757888 + (sin t^2) * (2701534429184 + (sin t^2) * (-635655159808 + (sin t^2) * 68719476736)))))))))))))))))) := by
    have h := sineStep (33:ℝ) t
    norm_num at h
    rw [h, h17, h16]
    ring
  have h19 : sin (39*t) = sin t * (39 + (sin t^2) * (-9880 + (sin t^2) * (746928 + (sin t^2) * (-26604864 + (sin t^2) * (543921664 + (sin t^2) * (-7120429056 + (sin t^2) * (63901286400 + (sin t^2) * (-411402567680 + (sin t^2) * (1960212234240 + (sin t^2) * (-7061349335040 + (sin t^2) * (19502774353920 + (sin t^2) * (-41626474905600 + (sin t^2) * (68822438510592 + (sin t^2) * (-87841744879616 + (sin t^2) * (85678155104256 + (sin t^2) * (-62646392979456 + (sin t^2) * (33221572034560 + (sin t^2) * (-12060268167168 + (sin t^2) * (2680059592704 + (sin t^2) * -274877906944))))))))))))))))))) := by
    have h := sineStep (35:ℝ) t
    norm_num at h
    rw [h, h18, h17]
    ring
  have h20 : sin (41*t) = sin t * (41 + (sin t^2) * (-11480 + (sin t^2) * (959728 + (sin t^2) * (-37840704 + (sin t^2) * (857722624 + (sin t^2) * (-12475965440 + (sin t^2) * (124759654400 + (sin t^2) * (-898269511680 + (sin t^2) * (4808383856640 + (sin t^2) * (-19570965872640 + (sin t^2) * (61508749885440 + (sin t^2) * (-150732904857600 + (sin t^2) * (289407177326592 + (sin t^2) * (-435347548798976 + (sin t^2) * (510407471005696 + (sin t^2) * (-461013199618048 + (sin t^2) * (314327181557760 + (sin t^2) * (-156371169312768 + (sin t^2) * (53532472377344 + (sin t^2) * (-11269994184704 + (sin t^2) * 1099511627776)))))))))))))))))))) := by
    have h := sineStep (37:ℝ) t
    norm_num at h
    rw [h, h19, h18]
    ring
  have h21 : sin (43*t) = sin t * (43 + (sin t^2) * (-13244 + (sin t^2) * (1218448 + (sin t^2) * (-52915456 + (sin t^2) * (1322886400 + (sin t^2) * (-21262392320 + (sin t^2) * (235521884160 + (sin t^2) * (-1884175073280 + (sin t^2) * (11249633525760 + (sin t^2) * (-51314117836800 + (sin t^2) * (181798588907520 + (sin t^2) * (-505874334351360 + (sin t^2) * (1112923535572992 + (sin t^2) * (-1940482062024704 + (sin t^2) * (2676526982103040 + (sin t^2) * (-2901009890279424 + (sin t^2) * (2439485589553152 + (sin t^2) * (-1557990796689408 + (sin t^2) * (729869562413056 + (sin t^2) * (-236394999971840 + (sin t^2) * (47278999994368 + (sin t^2) * -4398046511104))))))))))))))))))))) := by
    have h := sineStep (39:ℝ) t
    norm_num at h
    rw [h, h20, h19]
    ring
  have h22 : sin (45*t) = sin t * (45 + (sin t^2) * (-15180 + (sin t^2) * (1530144 + (sin t^2) * (-72864000 + (sin t^2) * (1999712000 + (sin t^2) * (-35340364800 + (sin t^2) * (431333683200 + (sin t^2) * (-3812168171520 + (sin t^2) * (25227583488000 + (sin t^2) * (-128055803904000 + (sin t^2) * (507344899276800 + (sin t^2) * (-1588210119475200 + (sin t^2) * (3959937231224832 + (sin t^2) * (-7897310717542400 + (sin t^2) * (12604574741299200 + (sin t^2) * (-16047114509352960 + (sin t^2) * (16168683558666240 + (sin t^2) * (-12717552782278656 + (sin t^2) * (7638169839206400 + (sin t^2) * (-3380998255411200 + (sin t^2) * (1039038488248320 + (sin t^2) * (-197912092999680 + (sin t^2) * 17592186044416)))))))))))))))))))))) := by
    have h := sineStep (41:ℝ) t
    norm_num at h
    rw [h, h21, h20]
    ring
  have h23 : sin (47*t) = sin t * (47 + (sin t^2) * (-17296 + (sin t^2) * (1902560 + (sin t^2) * (-98933120 + (sin t^2) * (2967993600 + (sin t^2) * (-57417185280 + (sin t^2) * (768506941440 + (sin t^2) * (-7465496002560 + (sin t^2) * (54454206136320 + (sin t^2) * (-305707823923200 + (sin t^2) * (1345114425262080 + (sin t^2) * (-4699925501706240 + (sin t^2) * (13159791404777472 + (sin t^2) * (-29693888297959424 + (sin t^2) * (54121865370664960 + (sin t^2) * (-79611518093623296 + (sin t^2) * (94086339565191168 + (sin t^2) * (-88551849002532864 + (sin t^2) * (65416681245114368 + (sin t^2) * (-37078280867676160 + (sin t^2) * (15554790998147072 + (sin t^2) * (-4547580092481536 + (sin t^2) * (826832744087552 + (sin t^2) * -70368744177664))))))))))))))))))))))) := by
    have h := sineStep (43:ℝ) t
    norm_num at h
    rw [h, h22, h21]
    ring
  norm_num [approx, weights, Fin.sum_univ_succ, sinePoly, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]; ring

-- The complementary binomial tail is nonnegative for -1 ≤ sin(t) ≤ 1.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem approx_upper (t : ℝ) : approx t ≤ 1 := by
  rw [approx_poly]
  set s := sin t with hs
  have h : 1-sinePoly s = 2*(1-(1+s)/2)^24 * (1 + ((1+s)/2) * (24 + ((1+s)/2) * (300 + ((1+s)/2) * (2600 + ((1+s)/2) * (17550 + ((1+s)/2) * (98280 + ((1+s)/2) * (475020 + ((1+s)/2) * (2035800 + ((1+s)/2) * (7888725 + ((1+s)/2) * (28048800 + ((1+s)/2) * (92561040 + ((1+s)/2) * (286097760 + ((1+s)/2) * (834451800 + ((1+s)/2) * (2310789600 + ((1+s)/2) * (6107086800 + ((1+s)/2) * (15471286560 + ((1+s)/2) * (37711260990 + ((1+s)/2) * (88732378800 + ((1+s)/2) * (202112640600 + ((1+s)/2) * (446775310800 + ((1+s)/2) * (960566918220 + ((1+s)/2) * (2012616400080 + ((1+s)/2) * (4116715363800 + ((1+s)/2) * 8233430727600))))))))))))))))))))))) := by unfold sinePoly; ring
  have hz : 0 ≤ (1+s)/2 := by linarith only [Real.neg_one_le_sin t, hs]
  have hpos : 0 ≤ 2*(1-(1+s)/2)^24 * (1 + ((1+s)/2) * (24 + ((1+s)/2) * (300 + ((1+s)/2) * (2600 + ((1+s)/2) * (17550 + ((1+s)/2) * (98280 + ((1+s)/2) * (475020 + ((1+s)/2) * (2035800 + ((1+s)/2) * (7888725 + ((1+s)/2) * (28048800 + ((1+s)/2) * (92561040 + ((1+s)/2) * (286097760 + ((1+s)/2) * (834451800 + ((1+s)/2) * (2310789600 + ((1+s)/2) * (6107086800 + ((1+s)/2) * (15471286560 + ((1+s)/2) * (37711260990 + ((1+s)/2) * (88732378800 + ((1+s)/2) * (202112640600 + ((1+s)/2) * (446775310800 + ((1+s)/2) * (960566918220 + ((1+s)/2) * (2012616400080 + ((1+s)/2) * (4116715363800 + ((1+s)/2) * 8233430727600))))))))))))))))))))))) := by positivity
  linarith only [h,hpos]

private theorem approx_bounded (t : ℝ) : |approx t| ≤ 1 := by
  apply abs_le.mpr
  have h := approx_upper (-t)
  have hodd : approx (-t) = -approx t := by simp [approx, mul_neg, Finset.sum_neg_distrib]
  rw [hodd] at h
  exact ⟨by linarith, approx_upper t⟩

private theorem sinePrefix (n : ℕ) (d : ℝ) :
    2 * sin d * (∑ x ∈ range n, sin (2*d*x)) = cos d - cos ((2*n-1)*d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    have h := Real.cos_sub_cos ((2*(n:ℝ)-1)*d) ((2*((n:ℝ)+1)-1)*d)
    rw [show (((2*(n:ℝ)-1)*d + (2*((n:ℝ)+1)-1)*d)/2) = 2*d*n by ring,
      show (((2*(n:ℝ)-1)*d - (2*((n:ℝ)+1)-1)*d)/2) = -d by ring, Real.sin_neg] at h
    linarith only [h]

-- Subtract the full-grid sum from twice the positive half-grid sum.
private theorem signedSineMoment (h i : ℕ) (d : ℝ)
    (hd : (2*(h:ℝ)+1)*d = (2*(i:ℝ)+1)*π) :
    sin d * (∑ x ∈ range (2*h+1),
      (if 2*x < 2*h+1 then (1:ℝ) else -1) * sin (2*d*x)) = 1 + cos d := by
  let f := fun x : ℕ => sin (2*d*x)
  have hcut : ∑ x ∈ range (2*h+1), (if 2*x < 2*h+1 then (1:ℝ) else -1) * f x =
      2 * (∑ x ∈ range (h+1), f x) - ∑ x ∈ range (2*h+1), f x := by
    rw [show 2*h+1=h+1+h by omega, sum_range_add _ (h+1) h, sum_range_add f (h+1) h]
    have hl : (∑ x ∈ range (h+1), (if 2*x < h+1+h then (1:ℝ) else -1)*f x) = ∑ x ∈ range (h+1), f x := by
      apply sum_congr rfl
      intro x hx
      have := mem_range.mp hx
      simp [show 2*x < h+1+h by omega]
    have hr : (∑ x ∈ range h, (if 2*(h+1+x) < h+1+h then (1:ℝ) else -1)*f (h+1+x)) = -(∑ x ∈ range h, f (h+1+x)) := by
      simp [show ∀ x : ℕ, ¬2*(h+1+x) < h+1+h by omega]
    rw [hl, hr]
    ring
  change sin d * (∑ x ∈ range (2*h+1), (if 2*x < 2*h+1 then (1:ℝ) else -1)*f x) = _
  rw [hcut]
  have hp := sinePrefix (h+1) d
  have ht := sinePrefix (2*h+1) d
  push_cast at hp ht
  have oddcos : cos ((2*(i:ℝ)+1)*π) = -1 := by
    rw [show (2*(i:ℝ)+1)*π = π + i*(2*π) by ring, cos_add_nat_mul_two_pi, cos_pi]
  rw [show (2*((h:ℝ)+1)-1)*d = (2*(i:ℝ)+1)*π by linarith only [hd], oddcos] at hp
  rw [show (2*(2*(h:ℝ)+1)-1)*d = -d+(2*i+1:ℕ)*(2*π) by push_cast; linarith only [hd],
    cos_add_nat_mul_two_pi, cos_neg] at ht
  dsimp [f]
  linarith only [hp,ht]

private theorem sineMomentLower {p k d S : ℝ} (hp : 400000 ≤ p)
    (hk : 1 ≤ k) (hk' : k ≤ 47) (hd : p*d = π*k)
    (hS : sin d * S = 1 + cos d) : p * (6363/10000) ≤ k*S := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hd0 : 0 < d := pos_of_mul_pos_right (hd.symm ▸ mul_pos pi_pos hk0) hp0.le
  have hpi : π < 22/7 := by linarith only [pi_lt_d4]
  have hdk : p*d ≤ 22/7*k := hd.trans_le (mul_le_mul_of_nonneg_right hpi.le hk0.le)
  have hdsmall : d ≤ 1/1000 := by
    apply le_of_mul_le_mul_left (a := p) _ hp0
    linarith only [hdk,hk',hp]
  have hcos : 1999999/1000000 ≤ 1+cos d := by
    nlinarith only [one_sub_sq_div_two_le_cos (x := d),
      mul_nonneg (sub_nonneg.mpr hdsmall) (show 0 ≤ 1/1000+d by linarith)]
  have hsin : 0 < sin d := sin_pos_of_pos_of_lt_pi hd0 (by linarith only [hdsmall,pi_gt_three])
  have hs0 : 0 ≤ S := by by_contra! hh; linarith only [mul_neg_of_pos_of_neg hsin hh,hS,hcos]
  have hl : 1999999/1000000 ≤ d*S := hcos.trans (hS.symm.le.trans (mul_le_mul_of_nonneg_right (sin_le hd0.le) hs0))
  have hbig := (mul_le_mul_of_nonneg_left hl hp0.le).trans_eq (mul_assoc p d S).symm
  have hprod := mul_le_mul_of_nonneg_right hdk hs0
  linarith only [hbig,hprod,hp]



private theorem weight_nonneg (i : Fin 24) : 0 ≤ weights i := by
  fin_cases i <;> norm_num [weights]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem weight_budget : ∑ i, weights i ≤ 52/25 := by
  norm_num [weights, Fin.sum_univ_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem weight_moment : (37/40:ℝ) ≤ ∑ i : Fin 24,
    weights i * (6363/10000/(2*(i.val:ℝ)+1)) := by
  norm_num [weights, Fin.sum_univ_succ]

private theorem gridMoment (h : ℕ) (hp : 400000 ≤ 2*h+1) (i : Fin 24) :
    (2*(h:ℝ)+1) * (6363/10000/(2*(i.val:ℝ)+1)) ≤
    ∑ x : Fin (2*h+1), (if 2*x.val < 2*h+1 then (1:ℝ) else -1) *
      sin ((2*(i.val:ℝ)+1) * (2*π*x.val/(2*(h:ℝ)+1))) := by
  let p : ℝ := 2*h+1
  let k : ℝ := 2*i.val+1
  let d := π*k/p
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hk0 : 0 < k := by dsimp [k]; positivity
  have hd : p*d = π*k := by dsimp [d]; field_simp
  have hpd : (2*(h:ℝ)+1)*d = (2*(i.val:ℝ)+1)*π := hd.trans (mul_comm ..)
  have hm := signedSineMoment h i.val d hpd
  have hsize : (400000:ℝ) ≤ 2*(h:ℝ)+1 := by exact_mod_cast hp
  have hi : (i.val:ℝ) ≤ 23 := by exact_mod_cast (show i.val ≤ 23 by omega)
  have hmin : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hmax : k ≤ 47 := by dsimp [k]; linarith only [hi]
  have lower := sineMomentLower (p := p) (k := k) hsize hmin hmax hd hm
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => (if 2*x < 2*h+1 then (1:ℝ) else -1) *
    sin ((2*(i.val:ℝ)+1)*(2*π*x/(2*(h:ℝ)+1))))]
  change p*(6363/10000/k) ≤ ∑ x ∈ range (2*h+1), (if 2*x < 2*h+1 then (1:ℝ) else -1) * sin (k*(2*π*x/p))
  simp_rw [show ∀ x : ℕ, k*(2*π*x/p) = 2*d*x from fun x => by dsimp [d]; ring]
  rw [← mul_div_assoc, div_le_iff₀ hk0]
  simpa only [mul_comm k] using lower

-- The registered approximation uses the two halves of the odd cyclic grid.
theorem result : OMA.R_oeis_a320044_R1_H2_R1.H2 := by
  intro p hp ho
  obtain ⟨h, rfl⟩ : ∃ h, p = 2*h+1 := ⟨p/2, by omega⟩
  let P : ℝ := 2*h+1
  let angle (x : Fin (2*h+1)) : ℝ := 2*π*x.val/P
  let sign (x : Fin (2*h+1)) : ℝ := if 2*x.val < 2*h+1 then 1 else -1
  have hb (x : Fin (2*h+1)) :
      (∑ i : Fin 24, weights i * Real.sin (2*π*(2*(i.val:ℝ)+1)*x.val/((2*h+1:ℕ):ℝ))) = approx (angle x) := by
    unfold approx
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    dsimp [angle,P]
    push_cast
    ring
  refine ⟨weights, weight_nonneg, weight_budget, ?_, ?_⟩
  · intro x
    exact (congrArg abs (hb x)).trans_le (approx_bounded (angle x))
  · have identity (x : Fin (2*h+1)) : |sign x - approx (angle x)| = 1-sign x*approx (angle x) := by
      have hb := abs_le.mp (approx_bounded (angle x))
      dsimp [sign]
      split
      · rw [one_mul, abs_of_nonneg (by linarith)]
      · rw [neg_one_mul, abs_of_nonpos (by linarith)]; ring
    have moment : P*(37/40) ≤ ∑ x, sign x*approx (angle x) := by
      calc
        _ ≤ P * ∑ i : Fin 24, weights i * (6363/10000/(2*(i.val:ℝ)+1)) := mul_le_mul_of_nonneg_left weight_moment (by dsimp [P]; positivity)
        _ = ∑ i : Fin 24, weights i * (P*(6363/10000/(2*(i.val:ℝ)+1))) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
        _ ≤ ∑ i : Fin 24, weights i * ∑ x, sign x * sin ((2*(i.val:ℝ)+1)*angle x) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (gridMoment h hp i) (weight_nonneg i)
        _ = _ := by simp only [approx,Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intros; ring
    have loss : ∑ x, |sign x-approx (angle x)| ≤ 3*P/40 := by
      simp_rw [identity]; rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]; dsimp [P] at *; push_cast; linarith only [moment]
    simp_rw [hb]
    simpa only [sign,P,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using loss

end Child1

-- Adapted from proofs/oeis-a320044.R1.H2.R1.H3.lean
namespace Child2

-- Credit: @vavo
open Finset Complex ZMod AddChar
open scoped ComplexConjugate

namespace CubicCorrelation

variable {p : ℕ} [NeZero p]

private theorem conj_character (y : ZMod p) :
    conj (stdAddChar y) = stdAddChar (-y) := by
  rw [stdAddChar_apply, ← Circle.coe_inv_eq_conj, stdAddChar_apply,
    AddChar.map_neg_eq_inv]

private theorem differencing (f : ZMod p → ZMod p) :
    (‖∑ x, stdAddChar (f x)‖ ^ 2 : ℝ) =
    (∑ h : ZMod p, ∑ x : ZMod p, stdAddChar (f (h+x) - f x)).re := by
  have hs : (∑ x, stdAddChar (f x)) * conj (∑ x, stdAddChar (f x)) =
      ∑ h : ZMod p, ∑ x : ZMod p, stdAddChar (f (h+x) - f x) := by
    rw [map_sum, Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    calc
      _ = ∑ y : ZMod p, stdAddChar (f y - f x) := by
        simp only [conj_character, sub_eq_add_neg, map_add_eq_mul]
      _ = _ := (Fintype.sum_equiv (Equiv.addRight x)
          (fun h => stdAddChar (f (h+x) - f x)) (fun y => stdAddChar (f y - f x))
          (fun _ => rfl)).symm
  rw [Complex.mul_conj] at hs
  simpa only [Complex.ofReal_re, Complex.sq_norm] using congrArg Complex.re hs

private theorem linear_sum (a b : ZMod p) (ha : a ≠ 0) :
    ∑ x : ZMod p, stdAddChar (a*x+b) = 0 := by
  simp only [map_add_eq_mul, ← Finset.sum_mul]
  rw [show ∑ x : ZMod p, stdAddChar (a*x) = 0 from
    sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p ha), zero_mul]


private theorem quadratic_sq [Fact p.Prime] (a b c : ZMod p)
    (ha : a ≠ 0) (htwo : (2 : ZMod p) ≠ 0) :
    ‖∑ x : ZMod p, stdAddChar (a*x^2+b*x+c)‖ ^ 2 = (p : ℝ) := by
  rw [differencing (fun x : ZMod p => a*x^2+b*x+c)]
  rw [Finset.sum_eq_single (0 : ZMod p)]
  · simp [ZMod.card]
  · intro h _ hne
    convert linear_sum (2*a*h) (a*h^2+b*h) (mul_ne_zero (mul_ne_zero htwo ha) hne) using 1
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    ring
  · simp

private theorem numerical_bound (x : ℝ) (hx : 400000 ≤ x) :
    x+(x-1)*Real.sqrt x ≤ (x/24)^2 := by
  have h : Real.sqrt x ≤ x/625 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ x-390625 by linarith) (show 0 ≤ x by linarith)]
  have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ x-1 by linarith)
  nlinarith [mul_nonneg (show 0 ≤ x-400000 by linarith) (show 0 ≤ x by linarith)]


private theorem cubic_norm [Fact p.Prime] (a b : ZMod p)
    (ha : a ≠ 0) (htwo : (2 : ZMod p) ≠ 0) (hthree : (3 : ZMod p) ≠ 0)
    (hp : 400000 ≤ (p : ℝ)) :
    ‖∑ x : ZMod p, stdAddChar (a*x^3+b*x)‖ ≤ (p : ℝ)/24 := by
  let C (h : ZMod p) := ∑ x : ZMod p, stdAddChar
    ((a*(h+x)^3+b*(h+x))-(a*x^3+b*x))
  have hz : C 0 = p := by simp [C, ZMod.card]
  have hn (h : ZMod p) (hh : h ≠ 0) : ‖C h‖ = Real.sqrt p := by
    have he : C h = ∑ x : ZMod p, stdAddChar
        ((3*a*h)*x^2 + (3*a*h^2)*x + (a*h^3+b*h)) := by
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      ring
    rw [he, ← Real.sqrt_sq (norm_nonneg _),
      quadratic_sq _ _ _ (mul_ne_zero (mul_ne_zero hthree ha) hh) htwo]
  have hc : (∑ h, C h).re ≤ (p:ℝ) + (p-1)*Real.sqrt p := by
    calc
      _ ≤ ‖∑ h, C h‖ := Complex.re_le_norm _
      _ ≤ ∑ h, ‖C h‖ := norm_sum_le _ _
      _ = _ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hz]
        have hs : ∀ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ‖C h‖ = Real.sqrt p := fun h hh => hn h (Finset.mem_erase.mp hh).1
        rw [Finset.sum_congr rfl hs, Finset.sum_const]
        have hp' : 0 < p := NeZero.pos p
        simp [Finset.card_erase_of_mem, ZMod.card, nsmul_eq_mul, Nat.cast_sub hp']
  have hs := differencing (fun x : ZMod p => a*x^3+b*x)
  change _ = (∑ h, C h).re at hs
  have H := hs.le.trans (hc.trans (numerical_bound _ hp))
  nlinarith [norm_nonneg (∑ x : ZMod p, stdAddChar (a*x^3+b*x))]


private theorem imag_product [Fact p.Prime] (a b : ZMod p) (ha : a ≠ 0)
    (htwo : (2 : ZMod p) ≠ 0) (hthree : (3 : ZMod p) ≠ 0) (hp : 400000 ≤ (p : ℝ)) :
    ∑ x : ZMod p, (stdAddChar (b*x)).im * (stdAddChar (a*x^3)).im ≤ (p : ℝ)/24 := by
  let S (t : ZMod p) := ∑ x : ZMod p, stdAddChar (a*x^3+t*x)
  have step (x : ZMod p) :
      2*((stdAddChar (b*x)).im * (stdAddChar (a*x^3)).im) =
        (stdAddChar (a*x^3+(-b)*x)).re - (stdAddChar (a*x^3+b*x)).re := by
    simp only [neg_mul, map_add_eq_mul, ← conj_character, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have eq : 2*(∑ x : ZMod p, (stdAddChar (b*x)).im * (stdAddChar (a*x^3)).im) =
      (S (-b)).re - (S b).re := by
    simp only [S, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, step]
  have H := (Complex.re_le_norm (S (-b))).trans (cubic_norm a (-b) ha htwo hthree hp)
  have L := (abs_le.mp ((Complex.abs_re_le_norm (S b)).trans (cubic_norm a b ha htwo hthree hp))).1
  linarith

private theorem char_im_nat (n : ℕ) :
    (stdAddChar (n : ZMod p)).im = Real.sin (2 * Real.pi * n / p) := by
  have he := ZMod.stdAddChar_coe (N := p) (n : ℤ)
  rw [Int.cast_natCast] at he
  rw [he]
  push_cast
  rw [show (2 * (Real.pi : ℂ) * I * n / p) =
      ((2 * Real.pi * n / p : ℝ) : ℂ) * I by push_cast; ring]
  simp [Complex.exp_im]

private theorem fin_char (k : Fin p) : (ZMod.finEquiv p k) = (k.val : ZMod p) := by
  cases p with
  | zero => exact Fin.elim0 k
  | succ n =>
    apply Fin.ext
    exact (Nat.mod_eq_of_lt k.isLt).symm


private theorem sine_bound (p : ℕ) (hprime : p.Prime) (hp : 400000 ≤ p) (i j : Fin 24) :
    ∑ x : Fin p,
      Real.sin (2 * Real.pi * (2*(i.val : ℝ)+1) * (x.val : ℝ) / (p : ℝ)) *
      Real.sin (2 * Real.pi * (2*(j.val : ℝ)+1) * ((x.val^3 % p : ℕ) : ℝ) / (p : ℝ))
    ≤ (p : ℝ)/24 := by
  let : Fact p.Prime := ⟨hprime⟩
  let a := 2*j.val+1
  let b := 2*i.val+1
  have small (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hnp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have ha := small a (by dsimp [a]; omega) (by dsimp [a]; have := j.isLt; omega)
  have ht : (2 : ZMod p) ≠ 0 := small 2 (by decide) (by omega)
  have hth : (3 : ZMod p) ≠ 0 := small 3 (by decide) (by omega)
  have H := imag_product (a : ZMod p) (b : ZMod p) ha ht hth (by exact_mod_cast hp)
  refine le_trans (le_of_eq ?_) H
  apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
  intro x
  change _ = (stdAddChar ((b : ZMod p) * ZMod.finEquiv p x)).im *
    (stdAddChar ((a : ZMod p) * (ZMod.finEquiv p x)^3)).im
  rw [fin_char]
  have hmod : ((x.val^3 % p : ℕ) : ZMod p) = (x.val : ZMod p)^3 := by simp
  rw [← hmod, ← Nat.cast_mul, ← Nat.cast_mul, char_im_nat, char_im_nat]
  push_cast
  dsimp [a,b]
  push_cast
  congr 2 <;> ring

end CubicCorrelation

theorem result : OMA.R_oeis_a320044_R1_H2_R1.H3 := CubicCorrelation.sine_bound

end Child2

theorem OMA.solution : OMA.R_oeis_a320044_R1.H2 :=
  OMA.R_oeis_a320044_R1_H2_R1.main Child0.result Child1.result Child2.result
