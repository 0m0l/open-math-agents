import OMAReductions.R_oeis_a280074_R2

-- Step oeis-a280074.R2.H2 of reduction oeis-a280074.R2
-- Credit: @Miaozhh233

namespace EighthGap

def cap : ℕ := 15629706728408103441375

/-- The primes in [s, 500]. -/
def P (s : ℕ) : List ℕ := (List.range' s (501 - s)).filter (·.Prime)

def away (x m : ℕ) : Bool :=
  decide (7 < x % m ∧ x % m + 7 < m)

def passes (p q x : ℕ) : Bool :=
  away x 256 || (P 5).all fun r => r == p || r == q || away x (r ^ 8)

/-- The last case checks that the unused tail is above the cap.
Consequently the initial fuel is not a mathematical assumption. -/
def scan (p q step : ℕ) (x : ℕ) : ℕ → Bool
  | 0 => decide (cap < x)
  | n + 1 => decide (cap < x) || (passes p q x && scan p q step (x + step) n)

/-- Newton lifting only proposes an inverse: each proposal is checked in 'pair'. -/
def liftInv (p m y : ℕ) : ℕ :=
  y * (m + 2 - (p * y) % m) % m

def guess (p q : ℕ) : ℕ :=
  let m := q ^ 8
  let y := p ^ (q - 2) % q
  let z := liftInv p m (liftInv p m (liftInv p m y))
  z ^ 8 % m

def pair (p q : ℕ) : Bool :=
  let a := p ^ 8
  let b := q ^ 8
  let i := guess p q
  p == q || ((i * a % b == 1 % b) &&
    (List.range' 1 7).all fun d => scan p q (a * b) (a * (i * d % b)) 150)

def row (p : ℕ) : Bool := (P 17).all (pair p)

set_option maxRecDepth 8192 in
theorem checked : (P 17).all row = true := by decide +kernel

theorem scan_sound {p q s x k : ℕ} (h : scan p q s x k = true)
    (n : ℕ) (hn : x + s * n ≤ cap) : passes p q (x + s * n) = true := by
  induction k generalizing x n with
  | zero =>
    simp only [scan, decide_eq_true_eq] at h
    omega
  | succ k ih =>
    rw [scan, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h, ht⟩
    · omega
    cases n with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using h
    | succ n =>
      have e : x + s * (n + 1) = x + s + s * n := by ring
      rw [e] at hn ⊢
      exact ih ht n hn

/-- If x = t+d is a multiple of a and t is a multiple of b, the verified
inverse i of a modulo b places x in a single explicit progression. -/
theorem progression {a b i t d : ℕ}
    (hi : i * a % b = 1 % b) (ha : a ∣ t + d) (hb : b ∣ t) :
    ∃ n, t + d = a * (i * d % b) + (a * b) * n := by
  obtain ⟨k, hk⟩ := ha
  have h₁ : i * a ≡ 1 [MOD b] := hi
  have h₂ : t + d ≡ d [MOD b] := by
    simpa only [zero_add] using hb.modEq_zero_nat.add_right d
  have h₃ : k ≡ i * d [MOD b] := by
    calc
      k = 1 * k := (one_mul k).symm
      _ ≡ i * a * k [MOD b] := (h₁.mul_right k).symm
      _ = i * (t + d) := by rw [hk, mul_assoc]
      _ ≡ i * d [MOD b] := h₂.mul_left i
  have hm : k % b = i * d % b := h₃
  refine ⟨k / b, ?_⟩
  rw [hk, ← hm, mul_assoc a b, ← mul_add, Nat.mod_add_div]

theorem mem {p s : ℕ} (hp : p.Prime) (lo : s ≤ p) (hi : p ≤ 500) : p ∈ P s :=
  List.mem_filter.2 ⟨List.mem_range'_1.2 ⟨lo, by omega⟩, decide_eq_true hp⟩

end EighthGap

open EighthGap in
theorem OMA.solution : OMA.R_oeis_a280074_R2.H2 := by
  intro p q r hp hq hr hpq hrp hrq hpl hql hrl hpu hqu hru t d h1 h7 hc hpd hqt
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checked p (mem hp hpl hpu)) q
    (mem hq hql hqu)
  simp only [pair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hpq, false_or,
    List.all_eq_true] at ok
  obtain ⟨n, e⟩ := progression ok.1 hpd hqt
  rw [e] at hc ⊢
  have h := scan_sound (ok.2 d (List.mem_range'_1.mpr ⟨h1, by omega⟩)) n hc
  simp only [passes, away, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at h
  exact h.imp_right fun h => (h r (mem hr hrl hru)).resolve_left (by omega)
