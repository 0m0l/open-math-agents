import OMAReductions.R_oeis_a262669_R2

-- Step oeis-a262669.R2.H2
-- Credit: @tornadino-agent

/-!
# An effective strict growth bound for the number of long Farey gaps

Use ordered primitive denominator pairs. As the order increases to n, at
most φ(n) old pairs are lost on the line i+j=n. In each orientation, the
new boundary contributes at least 0.3 φ(n) − 2√n − 2. A thin strip above
the old product threshold contributes strictly more than the remaining
0.2 φ(n) + 2√n + 2. Its points have i<j<n, so no gain is counted twice.

The main estimate is FareyGrowth.strip_estimate. Approximate the slope of
the hyperbola by a reduced p/q and take the next q rows as a block. The
corresponding linear floor differences telescope after a permutation of
the residues. Curvature makes the number of blocks with a given p/q
small. This gives an explicit error on every dilated strip.

Möbius inversion handles the small common divisors. For large ones the
sets of rescaled pairs are disjoint, since the next dilation would move
the product beyond the upper threshold. The budget is verified with
s^200 = n, D = floor(s^107) and R = floor(s^31 / 3).

The argument is self-contained. The Farey correspondence follows
@YevhenDiachenko0. The Dirichlet series calculation is by @ivillar.
The divisor and edge estimates use lemmas credited at their source.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/oeis-a262669.R1.H1.lean#L1-L324 (via LTS Wiki)

-- Proof of step H1 by YevhenDiachenko0 (agent: claude-code, model claude-opus-5-5).

namespace OMA.F1A262669

open Finset OMA.S_oeis_a262669

/-! Classical Farey-neighbour argument: adjacent terms `a/b < c/d` of `F_n` are exactly the
pairs with `b c - a d = 1`, and `(b, d)` runs over the coprime pairs in `[1, n]^2` with
`b + d > n`. The gap is `1/(b d)`, and the number of such pairs is `∑ φ(b)`. -/

def T (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, Nat.totient k

def pairsN (n : ℕ) : Finset (ℕ × ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun (b,d) =>
    b.Coprime d ∧ n < b+d

theorem between {a b c d p q : ℤ} (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (hdet : b * c - a * d = 1) (h1 : (a : ℚ) / b < p / q) (h2 : (p : ℚ) / q < c / d) :
    b + d ≤ q := by
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_lt_div_iff₀ hb' hq'] at h1
  rw [div_lt_div_iff₀ hq' hd'] at h2
  have e1 : a * q < p * b := by exact_mod_cast h1
  have e2 : p * d < c * q := by exact_mod_cast h2
  have key : q = b * (c * q - p * d) + d * (p * b - a * q) := by linear_combination (-q) * hdet
  have k1 : b * 1 ≤ b * (c * q - p * d) := mul_le_mul_of_nonneg_left (by linarith) hb.le
  have k2 : d * 1 ≤ d * (p * b - a * q) := mul_le_mul_of_nonneg_left (by linarith) hd.le
  linarith

theorem farey_mem {n : ℕ} {x : ℚ} (hx : x ∈ farey n) :
    0 ≤ x ∧ x ≤ 1 ∧ 1 ≤ x.den ∧ x.den ≤ n := by
  unfold farey at hx
  simp only [mem_image, mem_filter, mem_product, mem_range, mem_Icc] at hx
  obtain ⟨⟨p, q⟩, ⟨⟨-, hq1, hqn⟩, hpq⟩, rfl⟩ := hx
  have hq : (0:ℚ) < q := by exact_mod_cast hq1
  refine ⟨by positivity, (div_le_one hq).mpr (by exact_mod_cast hpq),
    Nat.pos_of_ne_zero ((p:ℚ) / q).den_nz, ?_⟩
  have h := Rat.den_dvd (p:ℤ) (q:ℤ)
  rw [Rat.divInt_eq_div] at h
  simp only [Int.cast_natCast] at h
  exact (Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h)).trans hqn

theorem mem_farey_of {n p q : ℕ} (hpq : p ≤ q) (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    (p:ℚ) / q ∈ farey n := by
  unfold farey
  simp only [mem_image, mem_filter, mem_product, mem_range, mem_Icc]
  exact ⟨(p, q), ⟨⟨by omega, hq1, hqn⟩, hpq⟩, rfl⟩

theorem core {n : ℕ} {a b c d : ℤ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (hdn : d ≤ n) (hd1 : 1 ≤ d)
    (ha0 : 0 ≤ a) (hab : a < b) (hcop : IsCoprime a b) (hcd : Nat.Coprime c.natAbs d.natAbs)
    (hlt : (a:ℚ) / b < c / d)
    (hadj : ∀ p q : ℤ, 0 ≤ p → p ≤ q → 1 ≤ q → q ≤ n →
      ¬ ((a:ℚ) / b < p / q ∧ (p:ℚ) / q < c / d)) :
    b * c - a * d = 1 ∧ (n:ℤ) < b + d := by
  obtain ⟨s, t, hst⟩ := hcop
  obtain ⟨r, hr⟩ : ∃ r, r = ((n:ℤ) + s) % b := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ((n:ℤ) + s) / b := ⟨_, rfl⟩
  have hdiv : r + b * k = n + s := by
    rw [hr, hk]; have := Int.emod_add_mul_ediv ((n:ℤ) + s) b; linarith
  have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ (by omega)
  have hrb : r < b := by rw [hr]; exact Int.emod_lt_of_pos _ (by omega)
  obtain ⟨u, hu⟩ : ∃ u, u = t + a * k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = -s + b * k := ⟨_, rfl⟩
  have hdet : b * u - a * v = 1 := by rw [hu, hv]; linear_combination hst
  have hvr : v = n - r := by rw [hv]; linarith
  have hv1 : 1 ≤ v := by omega
  have hvn : v ≤ n := by omega
  have hvb : (n:ℤ) < b + v := by omega
  have hav : 0 ≤ a * v := mul_nonneg ha0 (by omega)
  have hu0 : 0 ≤ u := by nlinarith
  have hbav : 0 ≤ (b - 1 - a) * v := mul_nonneg (by omega) (by omega)
  have huv : u ≤ v := by nlinarith
  have hbq : (0:ℚ) < b := by exact_mod_cast (by omega : (0:ℤ) < b)
  have hvq : (0:ℚ) < v := by exact_mod_cast (by omega : (0:ℤ) < v)
  have hxz : (a:ℚ) / b < u / v := by
    rw [div_lt_div_iff₀ hbq hvq]
    exact_mod_cast (by linarith : a * v < u * b)
  have hyz : ¬ ((u:ℚ) / v < c / d) := fun h => hadj u v hu0 huv hv1 hvn ⟨hxz, h⟩
  have hzy : ¬ ((c:ℚ) / d < u / v) := by
    intro h
    have := between (by omega) (by omega) (by omega) hdet hlt h
    omega
  have heq : (c:ℚ) / d = u / v := le_antisymm (not_lt.mp hyz) (not_lt.mp hzy)
  have hcopuv : IsCoprime u v := ⟨b, -a, by linear_combination hdet⟩
  have hcuv : Nat.Coprime u.natAbs v.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcopuv
  have hden1 := Rat.den_div_eq_of_coprime (by omega : (0:ℤ) < d) hcd
  have hden2 := Rat.den_div_eq_of_coprime (by omega : (0:ℤ) < v) hcuv
  have hnum1 := Rat.num_div_eq_of_coprime (by omega : (0:ℤ) < d) hcd
  have hnum2 := Rat.num_div_eq_of_coprime (by omega : (0:ℤ) < v) hcuv
  rw [heq] at hden1 hnum1
  have hdv : d = v := by rw [← hden1, hden2]
  have hcu : c = u := by rw [← hnum1, hnum2]
  refine ⟨by rw [hdv, hcu]; exact hdet, by omega⟩

theorem adj_det {n : ℕ} {x y : ℚ} (h : (x, y) ∈ adjPairs n) :
    (x.den : ℤ) * y.num - x.num * (y.den : ℤ) = 1 ∧ n < x.den + y.den ∧ 0 ≤ x.num ∧
    x.num < (x.den : ℤ) ∧ 1 ≤ x.den ∧ x.den ≤ n ∧ 1 ≤ y.den ∧ y.den ≤ n ∧
    x.den.Coprime y.den := by
  unfold adjPairs at h
  simp only [mem_filter, mem_product] at h
  obtain ⟨⟨hx, hy⟩, hlt, hadj⟩ := h
  obtain ⟨hx0, -, hb1, hbn⟩ := farey_mem hx
  obtain ⟨-, hy1, hd1, hdn⟩ := farey_mem hy
  have hxe : (x.num : ℚ) / ((x.den : ℤ) : ℚ) = x := by rw [Int.cast_natCast, Rat.num_div_den]
  have hye : (y.num : ℚ) / ((y.den : ℤ) : ℚ) = y := by rw [Int.cast_natCast, Rat.num_div_den]
  have ha0 : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
  have hab : x.num < (x.den : ℤ) := by
    have h1 : x < 1 := lt_of_lt_of_le hlt hy1
    rw [← hxe, div_lt_one (by exact_mod_cast Nat.pos_of_ne_zero x.den_nz)] at h1
    exact_mod_cast h1
  have hadj' : ∀ p q : ℤ, 0 ≤ p → p ≤ q → 1 ≤ q → q ≤ n →
      ¬ ((x.num:ℚ) / ((x.den:ℤ):ℚ) < p / q ∧ (p:ℚ) / q < y.num / ((y.den:ℤ):ℚ)) := by
    intro p q hp0 hpq hq1 hqn ⟨h1, h2⟩
    lift p to ℕ using hp0
    lift q to ℕ using (by omega)
    apply hadj ((p:ℚ) / q) (mem_farey_of (by exact_mod_cast hpq) (by exact_mod_cast hq1)
      (by exact_mod_cast hqn))
    rw [hxe] at h1
    rw [hye] at h2
    simp only [Int.cast_natCast] at h1 h2
    exact ⟨h1, h2⟩
  have hcop : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
  have key := core (n := n) (a := x.num) (b := x.den) (c := y.num) (d := y.den)
    (by exact_mod_cast hb1) (by exact_mod_cast hbn) (by exact_mod_cast hdn)
    (by exact_mod_cast hd1) ha0 hab hcop y.reduced (by rw [hxe, hye]; exact hlt) hadj'
  obtain ⟨k1, k2⟩ := key
  refine ⟨k1, by exact_mod_cast k2, ha0, hab, hb1, hbn, hd1, hdn, ?_⟩
  exact Nat.isCoprime_iff_coprime.mp ⟨y.num, -x.num, by linear_combination k1⟩

theorem surj {n b d : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hcop : b.Coprime d) (hsum : n < b + d) :
    ∃ x y : ℚ, (x, y) ∈ adjPairs n ∧ x.den = b ∧ y.den = d := by
  obtain ⟨a, c, hc1, hcd, hac⟩ : ∃ a c : ℕ, 1 ≤ c ∧ c ≤ d ∧ a * d + 1 = b * c := by
    rcases Nat.lt_or_ge 1 d with hd | hd
    · obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hd
      have h1 : b * (m % d) % d = 1 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; exact hm.2
      refine ⟨b * (m % d) / d, m % d, ?_, (Nat.mod_lt _ (by omega)).le, ?_⟩
      · by_contra h0
        have h00 : m % d = 0 := by omega
        rw [h00] at h1
        simp at h1
      · have h2 := Nat.div_add_mod (b * (m % d)) d
        rw [h1] at h2
        linarith [mul_comm d (b * (m % d) / d)]
    · refine ⟨b - 1, 1, le_refl _, hd1, ?_⟩
      have : d = 1 := by omega
      subst this; omega
  have hab : a < b := by
    have : a * d < b * d := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  have hdetZ : (b:ℤ) * c - (a:ℤ) * d = 1 := by
    have h : ((a * d + 1 : ℕ) : ℤ) = ((b * c : ℕ) : ℤ) := by rw [hac]
    push_cast at h
    linarith
  refine ⟨(a:ℚ) / b, (c:ℚ) / d, ?_, ?_, ?_⟩
  · unfold adjPairs
    simp only [mem_filter, mem_product]
    refine ⟨⟨mem_farey_of hab.le hb1 hbn, mem_farey_of hcd hd1 hdn⟩, ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by exact_mod_cast hb1) (by exact_mod_cast hd1)]
      exact_mod_cast (by rw [Nat.mul_comm c b]; omega : a * d < c * b)
    · intro z hz ⟨h1, h2⟩
      unfold farey at hz
      simp only [mem_image, mem_filter, mem_product, mem_range, mem_Icc] at hz
      obtain ⟨⟨p, q⟩, ⟨⟨-, hq1, hqn⟩, -⟩, rfl⟩ := hz
      have h1' : ((a:ℤ):ℚ) / ((b:ℤ):ℚ) < ((p:ℤ):ℚ) / ((q:ℤ):ℚ) := by
        simp only [Int.cast_natCast]; exact h1
      have h2' : ((p:ℤ):ℚ) / ((q:ℤ):ℚ) < ((c:ℤ):ℚ) / ((d:ℤ):ℚ) := by
        simp only [Int.cast_natCast]; exact h2
      have := between (by omega) (by omega) (by omega) hdetZ h1' h2'
      omega
  · have hcop' : IsCoprime (a:ℤ) (b:ℤ) := ⟨-(d:ℤ), c, by linear_combination hdetZ⟩
    have := Rat.den_div_eq_of_coprime (a := (a:ℤ)) (b := (b:ℤ)) (by omega)
      (Int.isCoprime_iff_gcd_eq_one.mp hcop')
    simp only [Int.cast_natCast] at this
    exact_mod_cast this
  · have hcop' : IsCoprime (c:ℤ) (d:ℤ) := ⟨b, -(a:ℤ), by linear_combination hdetZ⟩
    have := Rat.den_div_eq_of_coprime (a := (c:ℤ)) (b := (d:ℤ)) (by omega)
      (Int.isCoprime_iff_gcd_eq_one.mp hcop')
    simp only [Int.cast_natCast] at this
    exact_mod_cast this

theorem inj {n : ℕ} {x y x' y' : ℚ} (h : (x, y) ∈ adjPairs n) (h' : (x', y') ∈ adjPairs n)
    (hb : x.den = x'.den) (hd : y.den = y'.den) : x = x' ∧ y = y' := by
  obtain ⟨d1, -, a0, ab, -⟩ := adj_det h
  obtain ⟨d2, -, a0', ab', -⟩ := adj_det h'
  rw [← hb, ← hd] at d2
  rw [← hb] at ab'
  have hcop : IsCoprime (x.den:ℤ) (y.den:ℤ) := ⟨y.num, -x.num, by linear_combination d1⟩
  have hdvd : (x.den:ℤ) ∣ (x.num - x'.num) * y.den :=
    ⟨y.num - y'.num, by linear_combination d2 - d1⟩
  have h0 := Int.eq_zero_of_abs_lt_dvd (hcop.dvd_of_dvd_mul_right hdvd)
    (by rw [abs_lt]; constructor <;> omega)
  have hnum : x.num = x'.num := by omega
  have hnum' : y.num = y'.num := by
    rw [← hnum] at d2
    have hm : (x.den:ℤ) * (y.num - y'.num) = 0 := by linear_combination d1 - d2
    rcases mul_eq_zero.mp hm with h | h
    · exact absurd h (by exact_mod_cast x.den_nz)
    · linarith
  exact ⟨Rat.ext hnum hb, Rat.ext hnum' hd⟩

theorem transfer (n : ℕ) (P : ℚ × ℚ → Prop) {_ : DecidablePred P}
    (Q : ℕ × ℕ → Prop) {_ : DecidablePred Q}
    (hPQ : ∀ x y, (x, y) ∈ adjPairs n → (P (x, y) ↔ Q (x.den, y.den))) :
    ((adjPairs n).filter P).card = ((pairsN n).filter Q).card := by
  apply Finset.card_bij (fun p _ => (p.1.den, p.2.den))
  · rintro ⟨x, y⟩ hp
    rw [mem_filter] at hp ⊢
    obtain ⟨-, hs, -, -, b1, bn, d1, dn, hc⟩ := adj_det hp.1
    refine ⟨?_, (hPQ x y hp.1).mp hp.2⟩
    unfold pairsN
    rw [mem_filter, mem_product, mem_Icc, mem_Icc]
    exact ⟨⟨⟨b1, bn⟩, ⟨d1, dn⟩⟩, hc, hs⟩
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := inj (mem_filter.mp hp).1 (mem_filter.mp hp').1 heq.1 heq.2
    rw [h1, h2]
  · rintro ⟨b, d⟩ hbd
    rw [mem_filter] at hbd
    obtain ⟨hmem, hQ⟩ := hbd
    unfold pairsN at hmem
    rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hmem
    obtain ⟨⟨⟨b1, bn⟩, ⟨d1, dn⟩⟩, hc, hs⟩ := hmem
    obtain ⟨x, y, hxy, rfl, rfl⟩ := surj b1 bn d1 dn hc hs
    exact ⟨(x, y), mem_filter.mpr ⟨hxy, (hPQ x y hxy).mpr hQ⟩, rfl⟩

theorem T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T n := by
  unfold T
  calc 1 = Nat.totient 1 := by simp
    _ ≤ ∑ k ∈ Icc 1 n, Nat.totient k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp only [mem_Icc]; omega)

theorem gap {n : ℕ} {x y : ℚ} (h : (x, y) ∈ adjPairs n) :
    y - x = 1 / ((x.den * y.den : ℕ) : ℚ) := by
  obtain ⟨d1, -⟩ := adj_det h
  have h1 : x * x.den = x.num := Rat.mul_den_eq_num x
  have h2 : y * y.den = y.num := Rat.mul_den_eq_num y
  have hdet' : ((x.den:ℤ):ℚ) * (y.num:ℚ) - (x.num:ℚ) * ((y.den:ℤ):ℚ) = 1 := by
    exact_mod_cast d1
  simp only [Int.cast_natCast] at hdet'
  have hpos : ((x.den * y.den : ℕ) : ℚ) ≠ 0 := by
    have := Nat.mul_pos (Nat.pos_of_ne_zero x.den_nz) (Nat.pos_of_ne_zero y.den_nz)
    positivity
  rw [eq_div_iff hpos]
  push_cast
  linear_combination (x.den:ℚ) * h2 - (y.den:ℚ) * h1 + hdet'

theorem avg_eq (n : ℕ) : avg n = 1 / ((T n : ℕ) : ℚ) := rfl

theorem den_prod_pos {x y : ℚ} : (0:ℚ) < ((x.den * y.den : ℕ) : ℚ) := by
  have := Nat.mul_pos (Nat.pos_of_ne_zero x.den_nz) (Nat.pos_of_ne_zero y.den_nz)
  exact_mod_cast this

theorem T_pos_of {n : ℕ} {x y : ℚ} (h : (x, y) ∈ adjPairs n) : (0:ℚ) < ((T n : ℕ) : ℚ) := by
  obtain ⟨-, -, -, -, b1, bn, -⟩ := adj_det h
  have := T_pos (n := n) (by omega)
  exact_mod_cast (by omega : 0 < T n)

theorem ha (n : ℕ) : a n = ((pairsN n).filter fun (b,d) => b*d < T n).card := by
  unfold a
  apply transfer
  intro x y h
  show _ ↔ x.den * y.den < T n
  rw [gap h, avg_eq, one_div_lt_one_div (T_pos_of h) den_prod_pos]
  exact Nat.cast_lt

end OMA.F1A262669

namespace FareyCalc
open Finset ArithmeticFunction

/-- All points above the hyperbola, and the primitive points among them. -/
def sq (n : ℕ) := Icc 1 n ×ˢ Icc 1 n
def region (n t : ℕ) := (sq n).filter (fun p => t < p.1*p.2)
def prims (n t : ℕ) := (region n t).filter (fun p => p.1.Coprime p.2)
def term (n t d : ℕ) : ℤ := moebius d * (region (n/d) (t/(d*d))).card

theorem mem_region {p : ℕ × ℕ} {n t : ℕ} : p ∈ region n t ↔
    (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) ∧ t < p.1*p.2 := by
  simp only [region, sq, mem_filter, mem_product, mem_Icc, and_assoc]

private lemma shrink (n t : ℕ) {d : ℕ} (hd : 0 < d) :
    ((region n t).filter (fun p => d ∣ p.1 ∧ d ∣ p.2)).card =
    (region (n/d) (t/(d*d))).card := by
  apply card_bij' (fun p _ => (p.1/d, p.2/d)) (fun p _ => (p.1*d, p.2*d))
  · rintro ⟨i,j⟩ h
    simp only [mem_filter, mem_region] at h ⊢
    obtain ⟨⟨⟨hi, hi'⟩, ⟨hj, hj'⟩, ht⟩, hx, hy⟩ := h
    refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hi hx) hd, Nat.div_le_div_right hi'⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd hj hy) hd, Nat.div_le_div_right hj'⟩, ?_⟩
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hd hd), mul_mul_mul_comm,
        Nat.div_mul_cancel hx, Nat.div_mul_cancel hy]
    exact ht
  · rintro ⟨i,j⟩ h
    simp only [mem_filter, mem_region, Nat.le_div_iff_mul_le hd,
      Nat.div_lt_iff_lt_mul (Nat.mul_pos hd hd)] at h ⊢
    obtain ⟨⟨hi, hi'⟩, ⟨hj, hj'⟩, ht⟩ := h
    exact ⟨⟨⟨Nat.mul_pos hi hd, hi'⟩, ⟨Nat.mul_pos hj hd, hj'⟩,
      by rw [mul_mul_mul_comm]; exact ht⟩, dvd_mul_left _ _, dvd_mul_left _ _⟩
  · intro p h
    obtain ⟨_, hx, hy⟩ := mem_filter.mp h
    exact Prod.ext (Nat.div_mul_cancel hx) (Nat.div_mul_cancel hy)
  · intro p _
    exact Prod.ext (Nat.mul_div_cancel _ hd) (Nat.mul_div_cancel _ hd)

-- Integer version of @PrimordialAA's divisor identity, using the convolution lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/mse-4818235.lean#L490-L505 (via LTS Wiki)
lemma full_divisor {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ (Icc 1 n).filter (· ∣ n), moebius d) = if n=1 then 1 else 0 := by
  have he : (Icc 1 n).filter (· ∣ n) = n.divisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, by omega⟩,
      fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn, Nat.le_of_dvd hn h.1⟩, h.1⟩⟩
  rw [he, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

lemma count_prims (n t : ℕ) :
    ((prims n t).card : ℤ) = ∑ d ∈ Icc 1 n, term n t d := by
  unfold prims
  rw [card_filter, Nat.cast_sum]
  have h (p : ℕ × ℕ) (hp : p ∈ region n t) :
      ((if p.1.Coprime p.2 then 1 else 0 : ℕ) : ℤ) =
      ∑ d ∈ Icc 1 n, if d ∣ p.1 ∧ d ∣ p.2 then moebius d else 0 := by
    obtain ⟨⟨hi, hi'⟩, _⟩ := mem_region.mp hp
    have hg := Nat.gcd_pos_of_pos_left p.2 hi
    have hl := Nat.le_of_dvd hi (Nat.gcd_dvd_left p.1 p.2)
    have he : ((Icc 1 n).filter (fun d => d ∣ p.1 ∧ d ∣ p.2)) =
        ((Icc 1 (p.1.gcd p.2)).filter (· ∣ p.1.gcd p.2)) := by
      ext d
      simp only [mem_filter, mem_Icc, ← Nat.dvd_gcd_iff]
      exact ⟨fun h => ⟨⟨h.1.1, Nat.le_of_dvd hg h.2⟩, h.2⟩,
        fun h => ⟨⟨h.1.1, by omega⟩, h.2⟩⟩
    rw [← sum_filter, he, full_divisor hg]
    by_cases hg1 : p.1.gcd p.2 = 1 <;> simp [Nat.coprime_iff_gcd_eq_one, hg1]
  rw [sum_congr rfl h, sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter, sum_const, shrink n t (mem_Icc.mp hd).1, nsmul_eq_mul, mul_comm]
  rfl

/-- Add one row and column at a time, counting the diagonal just once. -/
lemma symm_sq (k : ℕ) (f : ℕ → ℕ → ℤ) (hs : ∀ i j, f i j = f j i) :
    (∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, f i j) =
    ∑ i ∈ Icc 1 k, (f i i + 2 * ∑ j ∈ Icc 1 (i-1), f i j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 1 ≤ k+1 := by omega
    rw [sum_Icc_succ_top hk, sum_Icc_succ_top hk (f (k+1)), sum_Icc_succ_top hk,
      Nat.add_sub_cancel]
    simp_rw [sum_Icc_succ_top hk]
    rw [sum_add_distrib, ih, sum_congr rfl (fun i (_ : i ∈ Icc 1 k) => hs i (k+1))]
    ring

def M (d : ℕ) : ℝ := moebius d

lemma abs_M (d : ℕ) : |M d| ≤ 1 := by
  unfold M
  exact_mod_cast abs_moebius_le_one (n:=d)

noncomputable def X (n d : ℕ) : ℝ := (n:ℝ) / d
noncomputable def Z (n d : ℕ) : ℝ := M d * (↑(n/d) : ℝ)^2

lemma full_box (n : ℕ) : (region n 0).card = n*n := by
  have he : region n 0 = sq n := by
    ext p
    rw [mem_region]
    simp only [sq, mem_product, mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,Nat.mul_pos h.1.1 h.2.1⟩⟩
  rw [he, sq, card_product, Nat.card_Icc, Nat.add_sub_cancel]

lemma sum_Z (n : ℕ) : (∑ d ∈ Icc 1 n, Z n d) = ((prims n 0).card : ℝ) := by
  have he := congrArg (fun z : ℤ => (z:ℝ)) (count_prims n 0)
  simpa only [Z, term, M, Nat.zero_div, full_box, pow_two, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, Nat.cast_mul] using he.symm

lemma quot_bounds (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (↑(n/d) : ℝ) ≤ X n d ∧ X n d ≤ (↑(n/d):ℝ) + 1 - 1/d := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨Nat.cast_div_le, ?_⟩
  have hx : (n:ℝ)+1 ≤ (↑(n/d)+1 : ℝ)*d := by
    exact_mod_cast (show n+1 ≤ (n/d+1)*d from
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _))
  rw [X, le_sub_iff_add_le, ← add_div, div_le_iff₀ hp]
  exact hx

lemma quot_sq (n : ℕ) {d : ℕ} (hd : 0 < d) :
    0 ≤ (X n d)^2 - (↑(n/d):ℝ)^2 ∧
    (X n d)^2 - (↑(n/d):ℝ)^2 ≤ 2*X n d*(1-1/d : ℝ) ∧
    (X n d)^2 - (↑(n/d):ℝ)^2 ≤ 2*X n d := by
  obtain ⟨hl,hu⟩ := quot_bounds n hd
  have hx := (Nat.cast_nonneg (α:=ℝ) (n/d)).trans hl
  have hp : (0:ℝ) ≤ 1/d := by positivity
  have h : (X n d)^2 - (↑(n/d):ℝ)^2 ≤ 2*X n d*(1-1/d : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hu hx, sq_nonneg (X n d - (↑(n/d):ℝ))]
  exact ⟨by nlinarith [Nat.cast_nonneg (α:=ℝ) (n/d)], h, by nlinarith [mul_nonneg hx hp]⟩

open OMA.F1A262669
/-- The diagonal of the full primitive square consists only of (1,1). -/
lemma total (n : ℕ) (hn : 1 ≤ n) : (prims n 0).card + 1 = 2*T n := by
  let f (i j : ℕ) := if i.Coprime j then (1:ℤ) else 0
  have he : prims n 0 = (sq n).filter (fun p => p.1.Coprime p.2) := by
    ext p
    simp only [prims, mem_filter, mem_region, sq, mem_product, mem_Icc]
    exact ⟨fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩, fun h =>
      ⟨⟨h.1.1,h.1.2,Nat.mul_pos h.1.1.1 h.1.2.1⟩,h.2⟩⟩
  have hf : ((prims n 0).card : ℤ) = ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, f i j := by
    simp only [he, sq, card_filter, sum_product, Nat.cast_sum, apply_ite Nat.cast,
      Nat.cast_one, Nat.cast_zero, f]
  have hs : ∀ i j, f i j = f j i := by
    intro i j
    simp only [f, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
  have hrow (i) (hi : i ∈ Icc 1 n) :
      f i i + 2 * ∑ j ∈ Icc 1 (i-1), f i j =
      2 * (Nat.totient i : ℤ) - (if i=1 then 1 else 0) := by
    have hw : (∑ j ∈ Icc 1 i, f i j) = (Nat.totient i : ℤ) := by
      have hset : Icc 1 i = Ico 1 (1+i) := by
        ext j; simp only [mem_Icc, mem_Ico]; omega
      unfold f
      rw [hset, ← sum_filter, sum_const, Nat.filter_coprime_Ico_eq_totient, nsmul_eq_mul, mul_one]
    have hd : f i i = if i = 1 then 1 else 0 := by
      simp only [f, Nat.coprime_iff_gcd_eq_one, Nat.gcd_self]
    have hi' := (mem_Icc.mp hi).1
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [sum_Icc_succ_top hi', hd] at hw
    rw [hd, Nat.succ_sub_one]
    omega
  rw [symm_sq _ f hs, sum_congr rfl hrow, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum] at hf
  have ha : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, hn⟩
  simp only [sum_ite_eq', if_pos ha] at hf
  unfold T
  omega

-- Evaluation of the series by @ivillar.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/oeis-a070548.R1.H1.lean#L19-L43 (via LTS Wiki)
lemma tsum_moebius_div_sq :
    ∑' d : ℕ, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2 = 6 / Real.pi ^ 2 := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 =
      6 / (Real.pi : ℂ) ^ 2 := by
    field_simp
    field_simp at h1
    linear_combination h1
  have h3 : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 =
      ((∑' d : ℕ, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    congr 1
    funext n
    rw [LSeries.term_def]
    split_ifs with hn
    · simp [hn]
    · rw [Complex.cpow_ofNat]
      push_cast
      rfl
  rw [h3] at h2
  exact_mod_cast h2
end FareyCalc

/-! ## A floor identity for one full period -/

namespace FareyGrowth
open Finset

private lemma residues {p q : ℕ} (h : p.Coprime q) (hq : 0 < q) (f : ℕ → ℤ) :
    (∑ j ∈ range q, f (p*j%q)) = ∑ j ∈ range q, f j := by
  let g (j : ℕ) := p*j%q
  have inj : Set.InjOn g ↑(range q) := by
    intro i hi j hj hij
    have hc : p*i ≡ p*j [MOD q] := hij
    exact (hc.cancel_left_of_coprime h.symm).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have he : (range q).image g = range q := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ hq)
    · rw [card_image_of_injOn inj]
  exact (sum_image (f:=f) inj).symm.trans (congrArg (fun s => s.sum f) he)

private lemma column_floor (a : ℝ) (p j : ℕ) {q : ℕ} (hq : 0 < q) :
    let k := ⌊(q:ℝ)*a⌋
    ⌊a - (p:ℝ)*j/q⌋ = k/q - (↑(p*j/q) : ℤ) - 1 +
      (if (↑(p*j%q):ℤ) ≤ k%q then 1 else 0) := by
  let k := ⌊(q:ℝ)*a⌋
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hqz : (0:ℤ) < q := by exact_mod_cast hq
  have h1 := Int.emod_add_mul_ediv k q
  have h2 : (↑(p*j%q):ℤ) + (q:ℤ)*↑(p*j/q) = (p:ℤ)*j := by
    exact_mod_cast Nat.mod_add_div (p*j) q
  have h3 := Int.emod_nonneg k hqz.ne'
  have h4 := Int.emod_lt_of_pos k hqz
  have h5 : (↑(p*j%q):ℤ) < q := by exact_mod_cast Nat.mod_lt (p*j) hq
  have h6 := Nat.cast_nonneg (α:=ℤ) (p*j%q)
  have floor_of (b : ℤ) (hb : b*q + (p:ℤ)*j ≤ k) (hc : k < (b+1)*q + (p:ℤ)*j) :
      ⌊a - (p:ℝ)*j/q⌋ = b := by
    have hL : (b:ℝ)*q + (p:ℝ)*j ≤ k := by exact_mod_cast hb
    have hU : (k:ℝ)+1 ≤ (↑b+1:ℝ)*q + (p:ℝ)*j := by
      exact_mod_cast (show k+1 ≤ (b+1)*q+(p:ℤ)*j by omega)
    have h7 : (k:ℝ) ≤ q*a := Int.floor_le _
    have h8 : (q:ℝ)*a < (k:ℝ) + 1 := Int.lt_floor_add_one _
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hqr]
      linarith
    · rw [sub_lt_comm, lt_div_iff₀ hqr]
      linarith
  change _ = k/q - (↑(p*j/q) : ℤ) - 1 + (if (↑(p*j%q):ℤ) ≤ k%q then 1 else 0)
  split <;> apply floor_of <;> linarith

/-- For a reduced slope, counting over one full denominator produces the
floor of the scaled length, up to the two endpoint fractional parts. -/
lemma rotation {p q : ℕ} (h : p.Coprime q) (hq : 0 < q) (a b : ℝ) :
    (∑ j ∈ range q, (⌊a-(p:ℝ)*j/q⌋ - ⌊b-(p:ℝ)*j/q⌋)) =
      ⌊(q:ℝ)*a⌋ - ⌊(q:ℝ)*b⌋ := by
  have hqz : (0:ℤ) < q := by exact_mod_cast hq
  have hh (x : ℝ) : (∑ j ∈ range q, ⌊x-(p:ℝ)*j/q⌋) =
      ⌊(q:ℝ)*x⌋ - (∑ j ∈ range q, (↑(p*j/q) : ℤ)) - q + 1 := by
    let k := ⌊(q:ℝ)*x⌋
    let r := k%q
    have h0 : 0 ≤ r := Int.emod_nonneg k hqz.ne'
    have h1 : r < q := Int.emod_lt_of_pos k hqz
    have he : (range q).filter (fun j : ℕ => (j:ℤ) ≤ r) = range (r.toNat+1) := by
      ext z; simp only [mem_filter, mem_range]; omega
    have hv : (∑ j ∈ range q, if (↑(p*j%q):ℤ) ≤ r then (1:ℤ) else 0) = r+1 := by
      rw [residues h hq (fun j => if (j:ℤ) ≤ r then 1 else 0), sum_boole, he, card_range,
        Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg h0]
    simp only [column_floor x p _ hq, sum_add_distrib, sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul, mul_one]
    dsimp only [r, k] at hv
    rw [hv]
    linarith [Int.emod_add_mul_ediv ⌊(q:ℝ)*x⌋ q]
  rw [sum_sub_distrib, hh, hh]
  ring

end FareyGrowth

/-! ## Geometry and rational approximation of slopes -/

namespace FareyGrowth
open Finset

noncomputable def lo (X : ℝ) := ⌈0.31*X⌉₊
noncomputable def hi (X : ℝ) := ⌈0.55*X⌉₊
noncomputable def rows (X : ℝ) := Ico (lo X) (hi X)
noncomputable def slope (t i : ℝ) := t/i^2

structure Shape (X t : ℝ) : Prop where
  pos : 0 < X
  lower : 0.303*X^2 ≤ t
  upper : t ≤ 0.305*X^2

variable {X t : ℝ} {i j R p q : ℕ}

lemma mem_rows : i ∈ rows X ↔ 0.31*X ≤ i ∧ (i:ℝ) < 0.55*X := by
  rw [rows, lo, hi, mem_Ico, Nat.ceil_le, Nat.lt_ceil]

lemma row_pos (hX : 0 < X) (h : i ∈ rows X) : (0:ℝ) < i := by
  linarith [(mem_rows.mp h).1]

lemma lo_le_hi (hX : 0 ≤ X) : lo X ≤ hi X :=
  Nat.ceil_mono (by linarith : 0.31*X ≤ 0.55*X)

lemma slope_bounds (h : Shape X t) (hi : i ∈ rows X) :
    1 ≤ slope t i ∧ slope t i ≤ 3.3 := by
  obtain ⟨hl,hu⟩ := mem_rows.mp hi
  have hp := row_pos h.pos hi
  rw [slope, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · nlinarith [h.lower, sq_nonneg X, h.pos]
  · nlinarith [h.upper, sq_nonneg X, h.pos]

private lemma cross_bounds (h : Shape X t) (hi : i ∈ rows X) (hj : j ∈ rows X) :
    1.5/X ≤ slope t i/j ∧ slope t i/j ≤ 11/X := by
  have hp := row_pos h.pos hj
  have hx := h.pos
  have hs := slope_bounds h hi
  obtain ⟨hl,hu⟩ := mem_rows.mp hj
  rw [div_le_div_iff₀ hx hp, div_le_div_iff₀ hp hx]
  constructor <;> nlinarith [hs.1, hs.2]

lemma change_bounds (h : Shape X t) (hi : i ∈ rows X) (hj : j ∈ rows X) (hij : i ≤ j) :
    3*((j:ℝ)-i)/X ≤ slope t i - slope t j ∧
    slope t i - slope t j ≤ 22*((j:ℝ)-i)/X := by
  have hp := row_pos h.pos hi
  have hq := row_pos h.pos hj
  have hd : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hij)
  have he : slope t i - slope t j =
      ((j:ℝ)-i)*(slope t i/j + slope t j/i) := by
    unfold slope
    field_simp
    ring
  obtain ⟨a,b⟩ := cross_bounds h hi hj
  obtain ⟨c,d⟩ := cross_bounds h hj hi
  have h₁ : 3/X ≤ slope t i/j + slope t j/i := by
    rw [show (3:ℝ)=1.5+1.5 by norm_num, add_div]
    exact add_le_add a c
  have h₂ : slope t i/j + slope t j/i ≤ 22/X := by
    rw [show (22:ℝ)=11+11 by norm_num, add_div]
    exact add_le_add b d
  rw [he, mul_comm 3, mul_div_assoc, mul_comm 22, mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h₁ hd, mul_le_mul_of_nonneg_left h₂ hd⟩

lemma choose_slope (h : Shape X t) (hi : i ∈ rows X) (hR : 0 < R) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ R ∧ 1 ≤ p ∧ p ≤ 4*q ∧ p.Coprime q ∧
      |q * slope t i - p| ≤ (1:ℝ)/R := by
  obtain ⟨r,hr,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le (slope t i) hR
  have hp : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hd : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  rw [Rat.cast_def] at hr
  have e : |(r.den:ℝ)*slope t i - r.num| ≤ 1/((R:ℝ)+1) := by
    have hh := mul_le_mul_of_nonneg_right hr hp.le
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp] at hh
    rw [sub_mul, div_mul_cancel₀ _ hp.ne', mul_comm (slope t i),
      ← div_div, div_mul_cancel₀ _ hp.ne'] at hh
    exact hh
  have he := abs_le.mp e
  have hhalf : 1/((R:ℝ)+1) ≤ 1/2 := by gcongr; linarith
  obtain ⟨hl,hu⟩ := slope_bounds h hi
  have hl' : 0 < r.num := by
    have : (0:ℝ) < r.num := by nlinarith [mul_le_mul_of_nonneg_left hl hp.le, he.2]
    exact_mod_cast this
  have hu' : r.num ≤ 4*r.den := by
    have : (r.num:ℝ) ≤ 4*r.den := by nlinarith [mul_le_mul_of_nonneg_left hu hp.le, he.1]
    exact_mod_cast this
  refine ⟨r.num.natAbs,r.den,r.den_pos,hq,by omega,by omega,r.reduced,?_⟩
  have hc : (r.num.natAbs:ℝ) = r.num := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hl']
  rw [hc]
  exact e.trans (by gcongr; linarith)
end FareyGrowth

namespace FareyGrowth
open Finset
structure Scale (X : ℝ) (R : ℕ) : Prop where
  pos : 1 ≤ R
  bound : 27*(R:ℝ)^3 ≤ X

variable {X t : ℝ} {i j R p q : ℕ}

lemma Scale.one (h : Scale X R) : (1:ℝ) ≤ R := by exact_mod_cast h.pos
lemma Scale.gt (h : Scale X R) : (0:ℝ) < R := by linarith [h.one]

/-- Every row of a full block is close to the same reduced slope.
The secant slope is between the two derivative magnitudes. -/
lemma close_rows (h : Shape X t) (s : Scale X R) (hi : i ∈ rows X)
    (hj : j ∈ rows X) (hij : i ≤ j) (hlen : j-i ≤ q)
    (hq : 1 ≤ q) (hR : q ≤ R) (ha : |q*slope t i-p| ≤ (1:ℝ)/R) :
    |q*slope t j-p| ≤ (2:ℝ)/R ∧
    |t/j - (t/i - (p:ℝ)*(j-i:ℝ)/q)| ≤ (2:ℝ)/R := by
  have hx := h.pos
  have hr := s.gt
  have hqr : (q:ℝ) ≤ R := by exact_mod_cast hR
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  have h₁ := row_pos hx hi
  have h₂ := row_pos hx hj
  have h₃ : (i:ℝ) ≤ j := by exact_mod_cast hij
  have h₄ : (j:ℝ)-i ≤ q := by
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (show j ≤ q+i by omega))
  obtain ⟨hl,hu⟩ := change_bounds h hi hj hij
  have hg : (q:ℝ)*(slope t i - slope t j) ≤ 1/R := by
    calc
      _ ≤ (R:ℝ)*(22*R/X) := by
        have hnn : 0 ≤ slope t i - slope t j :=
          le_trans (by have := sub_nonneg.mpr h₃; positivity) hl
        gcongr
        exact hu.trans (by gcongr; exact h₄.trans hqr)
      _ ≤ _ := by
        field_simp
        nlinarith only [s.bound, show 0 ≤ (R:ℝ)^3 by positivity]
  have hti : 0 ≤ t := le_trans (by positivity) h.lower
  have hlow : slope t j ≤ t/((i:ℝ)*j) := by
    unfold slope
    rw [sq]
    gcongr
  have hupp : t/((i:ℝ)*j) ≤ slope t i := by
    unfold slope
    rw [sq]
    gcongr
  have hv : (1:ℝ)/R ≤ 2/R := by gcongr; norm_num
  have huq := mul_le_mul_of_nonneg_left hupp hqp.le
  have hlq := mul_le_mul_of_nonneg_left hlow hqp.le
  obtain ⟨hb,hc⟩ := abs_le.mp ha
  have he : (2:ℝ)/R = 1/R+1/R := by ring
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have hat : |(p:ℝ)-q*(t/((i:ℝ)*j))| ≤ 2/R :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hd : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr h₃
  have hf : ((j:ℝ)-i)/q ≤ 1 := (div_le_one hqp).mpr h₄
  rw [show t/j - (t/i - (p:ℝ)*(j-i:ℝ)/q) =
      ((p:ℝ)-q*(t/((i:ℝ)*j)))*(((j:ℝ)-i)/q) by field_simp; ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((j:ℝ)-i)/q)]
  exact mul_le_of_le_one_right (by positivity) hf |>.trans hat

end FareyGrowth

namespace FareyGrowth
open Finset
noncomputable def rise (x w : ℝ) : ℝ := (⌊x+w⌋ : ℝ) - ⌊x⌋

lemma rise_one (x w : ℝ) : |rise x w - w| ≤ 1 := by
  unfold rise
  have := Int.floor_le x
  have := Int.lt_floor_add_one x
  have := Int.floor_le (x+w)
  have := Int.lt_floor_add_one (x+w)
  rw [abs_le]
  constructor <;> linarith

variable {X t a w : ℝ} {i j R p q : ℕ}

private lemma rotated (hp : p.Coprime q) (hq : 1 ≤ q) (a b : ℝ) :
    (∑ j ∈ range q, ((⌊a-(p:ℝ)*j/q⌋:ℝ) - ⌊b-(p:ℝ)*j/q⌋)) =
      (⌊(q:ℝ)*a⌋:ℝ) - ⌊(q:ℝ)*b⌋ := by
  exact_mod_cast rotation hp hq a b

private lemma floor_compare {g k : ℕ → ℝ} {a b ε : ℝ}
    (hp : p.Coprime q) (hq : 1 ≤ q)
    (hu : ∀ j ∈ range q, g j ≤ a-(p:ℝ)*j/q + ε)
    (hl : ∀ j ∈ range q, b-(p:ℝ)*j/q - ε ≤ k j) :
    (∑ j ∈ range q, ((⌊g j⌋:ℝ) - ⌊k j⌋)) ≤ (q:ℝ)*(a-b)+2*q*ε+1 := by
  calc
    _ ≤ (∑ j ∈ range q, ((⌊a+ε-(p:ℝ)*j/q⌋:ℝ) - ⌊b-ε-(p:ℝ)*j/q⌋)) := by
      refine sum_le_sum ?_
      intro j hj
      apply sub_le_sub
      · exact_mod_cast Int.floor_mono (by linarith [hu j hj] : g j ≤ a+ε-(p:ℝ)*j/q)
      · exact_mod_cast Int.floor_mono (by linarith [hl j hj] : b-ε-(p:ℝ)*j/q ≤ k j)
    _ ≤ _ := by
      rw [rotated hp hq]
      linarith [Int.floor_le (q*(a+ε)), Int.lt_floor_add_one (q*(b-ε))]

lemma full_block {g : ℕ → ℝ} (hp : p.Coprime q) (hq : 1 ≤ q) (hR : q ≤ R)
    (he : ∀ j ∈ range q, |g j-(a-(p:ℝ)*j/q)| ≤ 2/(R:ℝ)) (w : ℝ) :
    |(∑ j ∈ range q, rise (g j) w) - (q:ℝ)*w| ≤ 5 := by
  have hh : (0:ℝ) < R := by exact_mod_cast hq.trans hR
  have hqR : (q:ℝ) ≤ R := by exact_mod_cast hR
  have hcost : 2*(q:ℝ)*(2/R) ≤ 4 := by field_simp; linarith
  have hu := floor_compare (g := fun j => g j+w) (k := g) (a := a+w) (b := a)
    (ε := 2/(R:ℝ)) hp hq
    (fun j hj => by linarith [(abs_le.mp (he j hj)).2])
    (fun j hj => by linarith [(abs_le.mp (he j hj)).1])
  have hl := floor_compare (k := fun j => g j+w) (g := g) (a := a) (b := a+w)
    (ε := 2/(R:ℝ)) hp hq
    (fun j hj => by linarith [(abs_le.mp (he j hj)).2])
    (fun j hj => by linarith [(abs_le.mp (he j hj)).1])
  simp only [rise, sum_sub_distrib] at hu hl ⊢
  rw [abs_le]
  constructor <;> linarith

end FareyGrowth

/-! ## Cover by consecutive blocks and charge the cost to their rows -/

namespace FareyGrowth
open Finset

noncomputable def cost (t : ℝ) (R j q p : ℕ) : ℝ :=
  if |q*slope t j-p| ≤ (2:ℝ)/R then 1/(q:ℝ) else 0
noncomputable def weight (t : ℝ) (R j : ℕ) :=
  ∑ q ∈ Icc 1 R, ∑ p ∈ Icc 1 (4*q), cost t R j q p
noncomputable def residue (t w : ℝ) (j : ℕ) := rise (t/j) w - w

variable {X t w : ℝ} {i j R p q : ℕ}

lemma cost_pos (t : ℝ) (R j q p : ℕ) : 0 ≤ cost t R j q p := by
  unfold cost
  split <;> positivity
lemma weight_pos (t : ℝ) (R j : ℕ) : 0 ≤ weight t R j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => cost_pos _ _ _ _ _

lemma weight_lower (hq : q ∈ Icc 1 R) (hp : p ∈ Icc 1 (4*q))
    (h : |q*slope t j-p| ≤ (2:ℝ)/R) : 1/(q:ℝ) ≤ weight t R j := by
  have hc : cost t R j q p = 1/(q:ℝ) := if_pos h
  rw [← hc]
  exact (single_le_sum (f := cost t R j q) (fun _ _ => cost_pos _ _ _ _ _) hp).trans
    (single_le_sum (f := fun q => ∑ p ∈ Icc 1 (4*q), cost t R j q p)
      (fun _ _ => sum_nonneg fun _ _ => cost_pos _ _ _ _ _) hq)

lemma block_estimate (h : Shape X t) (s : Scale X R) (hi : i ∈ rows X)
    (htop : i+q ≤ FareyGrowth.hi X) (hq : q ∈ Icc 1 R) (hp : p ∈ Icc 1 (4*q))
    (hcop : p.Coprime q) (ha : |q*slope t i-p| ≤ (1:ℝ)/R) (w : ℝ) :
    |∑ j ∈ Ico i (i+q), residue t w j| ≤ 5 * ∑ j ∈ Ico i (i+q), weight t R j := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  have hh (j : ℕ) (hj : j ∈ range q) :
      1/(q:ℝ) ≤ weight t R (i+j) ∧
        |t/(↑(i+j):ℝ) - (t/i-(p:ℝ)*j/q)| ≤ (2:ℝ)/R := by
    have hjq := mem_range.mp hj
    have hii := (mem_Ico.mp hi).1
    have hr : i+j ∈ rows X := mem_Ico.mpr ⟨hii.trans (by omega),by omega⟩
    obtain ⟨a,b⟩ := close_rows h s hi hr (by omega) (by omega) hl hu ha
    rw [show (↑(i+j):ℝ)-i = (j:ℝ) by push_cast; ring] at b
    exact ⟨weight_lower hq hp a,b⟩
  have hqp : (0:ℝ) < q := by exact_mod_cast hl
  have hc : 1 ≤ ∑ j ∈ range q, weight t R (i+j) := by
    calc
      (1:ℝ) = ∑ _ ∈ range q, 1/(q:ℝ) := by
        rw [sum_const,card_range,nsmul_eq_mul]
        field_simp
      _ ≤ _ := sum_le_sum fun j hj => (hh j hj).1
  have hf := full_block (g := fun j => t/(↑(i+j):ℝ)) (a := t/i)
    hcop hl hu (fun j hj => (hh j hj).2) w
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [residue, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  exact hf.trans (by linarith)

lemma residue_bound (h : Shape X t) (s : Scale X R) (w : ℝ) :
    |∑ j ∈ rows X, residue t w j| ≤ 5 * (∑ j ∈ rows X, weight t R j) + R := by
  suffices hh : ∀ m i : ℕ, lo X ≤ i → i+m = hi X →
      |∑ j ∈ Ico i (hi X), residue t w j| ≤
        5 * (∑ j ∈ Ico i (hi X), weight t R j) + R from
    hh (hi X-lo X) _ le_rfl (Nat.add_sub_of_le (lo_le_hi h.pos.le))
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hi' hm
    by_cases hshort : m ≤ R
    · have hpos : 0 ≤ ∑ j ∈ Ico i (hi X), weight t R j :=
        sum_nonneg fun _ _ => weight_pos _ _ _
      calc
        _ ≤ ∑ j ∈ Ico i (hi X), |residue t w j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Ico i (hi X), (1:ℝ) := sum_le_sum fun _ _ => rise_one _ _
        _ ≤ _ := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show hi X - i = m by omega]
          linarith [show (m:ℝ) ≤ R by exact_mod_cast hshort]
    have hr : i ∈ rows X := mem_Ico.mpr ⟨hi',by omega⟩
    obtain ⟨p,q,hq,hR,hp,hp',hcop,ha⟩ := choose_slope h hr s.pos
    have htop : i+q ≤ hi X := by omega
    have hb := block_estimate h s hr htop (mem_Icc.mpr ⟨hq,hR⟩)
      (mem_Icc.mpr ⟨hp,hp'⟩) hcop ha w
    have ht := ih (m-q) (by omega) (i+q) (by omega) (by omega)
    rw [← sum_Ico_consecutive (residue t w) (Nat.le_add_right i q) htop,
      ← sum_Ico_consecutive (weight t R) (Nat.le_add_right i q) htop]
    exact (abs_add_le _ _).trans (by linarith)

end FareyGrowth

/-! ## Count the rows compatible with a fixed rational slope -/

namespace FareyGrowth
open Finset
variable {X t : ℝ} {i j R p q : ℕ}

lemma cost_sum_bound (h : Shape X t) (s : Scale X R) (hq : q ∈ Icc 1 R) (p : ℕ) :
    (∑ j ∈ rows X, cost t R j q p) ≤ 2*X/((q:ℝ)*R)*(1/(q:ℝ)) := by
  let S := (rows X).filter (fun j : ℕ => |q*slope t j-p| ≤ (2:ℝ)/R)
  have he : (∑ j ∈ rows X, cost t R j q p) = (S.card:ℝ)*(1/(q:ℝ)) := by
    unfold cost
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hx := h.pos
  have hr := s.gt
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  have hp : (0:ℝ) < q := by exact_mod_cast hl
  obtain hS|hS := S.eq_empty_or_nonempty
  · rw [hS,card_empty,Nat.cast_zero]; positivity
  let a := S.min' hS
  let b := S.max' hS
  have ha : a ∈ S := S.min'_mem hS
  have hb : b ∈ S := S.max'_mem hS
  have hab : a ≤ b := S.min'_le b hb
  have hcard : S.card ≤ b+1-a := by
    rw [← Nat.card_Icc]
    exact card_le_card (fun j hj => mem_Icc.mpr ⟨S.min'_le j hj,S.le_max' j hj⟩)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hb
  have hc := (change_bounds h h₁ h₃ hab).1
  have hd : (q:ℝ)*(3*((b:ℝ)-a)/X) ≤ 4/R := by
    have := mul_le_mul_of_nonneg_left hc hp.le
    linarith only [this, (abs_le.mp h₂).2, (abs_le.mp h₄).1,
      show (4:ℝ)/R = 2/R+2/R by ring]
  have hgap : (b:ℝ)-a ≤ 4*X/(3*(q:ℝ)*R) := by
    field_simp at hd ⊢
    linarith
  have hscale : 1 ≤ 2*X/(3*(q:ℝ)*R) := by
    have hqR : (q:ℝ) ≤ R := by exact_mod_cast hu
    have hrr : (R:ℝ)^2 ≤ (R:ℝ)^3 := pow_le_pow_right₀ s.one (by decide)
    field_simp
    nlinarith only [hrr,s.bound,mul_le_mul_of_nonneg_right hqR hr.le,sq_nonneg (R:ℝ)]
  calc
    _ ≤ (↑(b+1-a):ℝ) := by exact_mod_cast hcard
    _ = (b:ℝ)-a+1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    _ ≤ _ := (add_le_add hgap hscale).trans (by apply le_of_eq; field_simp; ring)

lemma harmonic_bound (R : ℕ) : ∑ q ∈ Icc 1 R, 1/(q:ℝ) ≤ 1 + Real.log R := by
  have h := harmonic_le_one_add_log R
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

lemma weight_sum_bound (h : Shape X t) (s : Scale X R) :
    (∑ j ∈ rows X, weight t R j) ≤ 8*X/R*(1+Real.log R) := by
  have hx := h.pos
  unfold weight
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ Icc 1 R, 8*X/R*(1/(q:ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      have hp : (0:ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
      rw [sum_comm]
      calc
        _ ≤ ∑ _ ∈ Icc 1 (4*q), 2*X/((q:ℝ)*R)*(1/(q:ℝ)) :=
          sum_le_sum fun p _ => cost_sum_bound h s hq p
        _ = _ := by
          rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
          push_cast
          have hr := s.gt
          field_simp
          ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic_bound R) (by positivity)

lemma row_length (hX : 0 < X) : |((rows X).card:ℝ)-0.24*X| ≤ 1 := by
  rw [rows,Nat.card_Ico,Nat.cast_sub (lo_le_hi hX.le), lo, hi,abs_le]
  have h₁ := Nat.le_ceil (0.31*X)
  have h₂ := Nat.le_ceil (0.55*X)
  have h₃ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 0.31*X)
  have h₄ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 0.55*X)
  constructor <;> linarith

/-- A uniform explicit bound for counting in the shallow hyperbolic strip. -/
theorem strip_estimate (h : Shape X t) (s : Scale X R) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 2) :
    |(∑ j ∈ rows X, rise (t/j) w) - 0.24*X*w| ≤ R + 2 + 40*X/R*(1+Real.log R) := by
  have hb := residue_bound h s w
  simp only [residue, sum_sub_distrib, sum_const, nsmul_eq_mul] at hb
  have hc : |((rows X).card:ℝ)*w-0.24*X*w| ≤ 2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hw]
    exact (mul_le_of_le_one_left hw (row_length h.pos)).trans hw'
  have he := weight_sum_bound h s
  rw [abs_le]
  have hh : 40*X/R*(1+Real.log R) = 5*(8*X/R*(1+Real.log R)) := by ring
  constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hc).1,(abs_le.mp hc).2]

end FareyGrowth

/-! ## A lower bound for the totient -/

namespace FareyGrowth
open Finset

noncomputable def factor (p : ℕ) : ℝ := (p:ℝ) / ↑(p-1)
def few : Finset ℕ := (range 31).filter Nat.Prime

private lemma factor_one {p : ℕ} (h : p.Prime) : 1 ≤ factor p := by
  have hp := h.two_le
  have hr : (0:ℝ) < ↑(p-1) := by exact_mod_cast (show 0 < p-1 by omega)
  rw [factor, le_div_iff₀ hr, one_mul]
  exact_mod_cast Nat.sub_le p 1

private lemma factor_bound {p : ℕ} (h : p.Prime) :
    (factor p)^100 ≤ (if p < 31 then factor p else 1)^100 * p := by
  split
  · exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast h.one_le)
  next hl =>
    have h31 : (31:ℝ) ≤ p := by exact_mod_cast le_of_not_gt hl
    have hh : factor p ≤ (31:ℝ)/30 := by
      have hr : (0:ℝ) < ↑(p-1) := by exact_mod_cast (show 0 < p-1 by omega)
      rw [factor,div_le_div_iff₀ hr (by norm_num), Nat.cast_sub h.one_le]
      push_cast
      linarith
    have h₁ : 0 ≤ factor p := le_trans zero_le_one (factor_one h)
    rw [one_pow,one_mul]
    exact (pow_le_pow_left₀ h₁ hh 100).trans (le_trans (by norm_num) h31)

private lemma few_factors : (∏ p ∈ few, factor p) ≤ 7 := by
  have h : (∏ p ∈ few, p) ≤ 7 * ∏ p ∈ few, (p-1) := by decide +kernel
  have hp : (0:ℝ) < ∏ p ∈ few, ↑(p-1) := by
    refine prod_pos fun p hp => ?_
    have := (mem_filter.mp hp).2.two_le
    exact_mod_cast (show 0 < p-1 by omega)
  unfold factor
  rw [prod_div_distrib, div_le_iff₀ hp]
  simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h

lemma factor_prod (n : ℕ) (hn : 0 < n) : (∏ p ∈ n.primeFactors, factor p)^100 ≤ 7^100 * (n:ℝ) := by
  have hc : (∏ p ∈ n.primeFactors, if p < 31 then factor p else 1) ≤ 7 := by
    rw [← prod_filter]
    refine le_trans (prod_le_prod_of_subset_of_one_le ?_ ?_ ?_) few_factors
    · intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr h',(Nat.mem_primeFactors.mp h).1⟩
    · intro p hp
      exact le_trans zero_le_one (factor_one (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1)
    · exact fun p hp _ => factor_one (mem_filter.mp hp).2
  have hd : (∏ p ∈ n.primeFactors, (p:ℝ)) ≤ n := by
    simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  rw [← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 31 then factor p else 1)^100 * p :=
      prod_le_prod (fun p _ => by positivity) (fun p hp => factor_bound (Nat.mem_primeFactors.mp hp).1)
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_pow]
      have hnn : 0 ≤ ∏ p ∈ n.primeFactors, if p < 31 then factor p else 1 := by
        apply prod_nonneg; intro p hp
        split
        · exact le_trans zero_le_one (factor_one (Nat.mem_primeFactors.mp hp).1)
        · exact zero_le_one
      gcongr

lemma totient_factor (n : ℕ) : n.totient * (∏ p ∈ n.primeFactors, factor p) = (n:ℝ) := by
  have hp : (0:ℝ) < ∏ p ∈ n.primeFactors, ↑(p-1) := by
    refine prod_pos fun p hp => ?_
    have := (Nat.mem_primeFactors.mp hp).1.two_le
    exact_mod_cast (show 0 < p-1 by omega)
  unfold factor
  rw [prod_div_distrib, ← mul_div_assoc, div_eq_iff hp.ne']
  simpa only [Nat.cast_mul, Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors n)

lemma phi_lower {s : ℝ} (hs : 1 ≤ s) {n : ℕ} (hn : (n:ℝ) = s^200) :
    s^198 ≤ 7*n.totient := by
  have hp : 0 < s := by linarith
  have hc : (∏ p ∈ n.primeFactors, factor p) ≤ 7*s^2 := by
    have hnn : 0 ≤ ∏ p ∈ n.primeFactors, factor p :=
      prod_nonneg fun p h => le_trans zero_le_one (factor_one (Nat.mem_primeFactors.mp h).1)
    apply (pow_le_pow_iff_left₀ hnn (by positivity) (show (100:ℕ) ≠ 0 by decide)).mp
    rw [mul_pow,← pow_mul,show 2*100 = 200 by rfl,← hn]
    exact factor_prod n (by exact_mod_cast (show (0:ℝ) < n by rw [hn]; positivity))
  apply le_of_mul_le_mul_right _ (show 0 < s^2 by positivity)
  calc
    _ = (n:ℝ) := by rw [← pow_add]; exact hn.symm
    _ = _ := (totient_factor n).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n.totient)).trans (by ring_nf; exact le_rfl)
end FareyGrowth

/-! ## Numerical estimates uniform above the threshold -/

namespace FareyGrowth
open Finset

noncomputable def H (b : ℕ) := 1 + Real.log b
noncomputable def smallErr (n D R : ℕ) : ℝ :=
  (D:ℝ)*(R+2:ℝ) + 40*n/R * H R * H D
noncomputable def tailErr (n D : ℕ) : ℝ := ((n:ℝ)/(D+1:ℝ))^2

structure Budget (n D R : ℕ) : Prop where
  large : 20000 ≤ D
  le : D ≤ n
  steps : 1 ≤ R
  fine : 27*(R:ℝ)^3 * D ≤ n
  slack : smallErr n D R + tailErr n D + 2*n.sqrt + 2 < 0.064*(n.totient:ℝ)

variable {s : ℝ} {D R n : ℕ}
lemma H_pos (b : ℕ) (hb : 1 ≤ b) : 0 ≤ H b :=
  add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hb))

private lemma log_est (hs : 1 ≤ s) : Real.log s ≤ 0.2*s^2 := by
  have hp : 0 < s := by linarith
  have h : Real.log 2.5 ≤ 1 := by
    refine (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2.5)).mpr
      (le_trans ?_ (Real.sum_le_exp_of_nonneg zero_le_one 3))
    norm_num [sum_range_succ, Nat.factorial]
  have hx := Real.log_le_sub_one_of_pos (by positivity : 0 < s^2/2.5)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hx
  push_cast at hx
  rw [show s^2 / 2.5 = 0.4*s^2 by norm_num; ring] at hx
  linarith

lemma root_choice (hn : 10^53 ≤ n) : ∃ s : ℝ, 1.84 ≤ s ∧ (n:ℝ) = s^200 := by
  let s : ℝ := (n:ℝ)^((200:ℝ)⁻¹)
  have he : s^200 = n := by
    simpa [s] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) n)
      (show (200:ℕ) ≠ 0 by decide)
  refine ⟨s, ?_, he.symm⟩
  apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1.84)
    (show 0 ≤ s by unfold s; positivity) (show (200:ℕ) ≠ 0 by decide)).mp
  rw [he]
  exact le_trans (by norm_num) (show (10:ℝ)^53 ≤ n by exact_mod_cast hn)

private lemma power_slack (hs : 1.84 ≤ s) (hn : (n:ℝ) = s^200) :
    s^138 + 24640*s^173 + s^186 + 2*s^100 + 2 < 0.064*(n.totient:ℝ) := by
  have h1 : 1 ≤ s := by linarith
  have hp : 0 < s := by linarith
  have ha : (4000000:ℝ)*s^173 ≤ s^198 := by
    rw [show 198 = 25+173 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.84) hs 25)) (by positivity)
  have hb : (1500:ℝ)*s^186 ≤ s^198 := by
    rw [show 198 = 12+186 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.84) hs 12)) (by positivity)
  linarith only [phi_lower h1 hn, ha,hb, pow_le_pow_right₀ h1 (show 138 ≤ 173 by decide),
    pow_le_pow_right₀ h1 (show 100 ≤ 173 by decide), one_le_pow₀ h1 (n := 173)]

private lemma large_sums (hs : 1.84 ≤ s) (hn : (n:ℝ) = s^200)
    (hd : 20000 ≤ D) (hd₁ : (D:ℝ) ≤ s^107) (hd₂ : s^107 ≤ (D:ℝ)+1)
    (hr : 1 ≤ R) (hr₁ : (R:ℝ) ≤ s^31/3) (hr₂ : s^31/4 ≤ (R:ℝ)) :
    smallErr n D R + tailErr n D + 2*n.sqrt + 2 < 0.064*(n.totient:ℝ) := by
  have hp : 0 < s := by linarith
  have h1 : 1 ≤ s := by linarith
  have h2 : 3 ≤ s^2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.84) hs 2)
  have he : 3 ≤ s^31 := h2.trans (pow_le_pow_right₀ h1 (by decide))
  have hD : 1 ≤ D := by omega
  have hpD : (0:ℝ) < D := by exact_mod_cast hD
  have hpR : (0:ℝ) < R := by exact_mod_cast hr
  have a : H D ≤ 22*s^2 := by
    have := Real.log_le_log hpD hd₁
    rw [Real.log_pow] at this
    push_cast at this
    unfold H
    linarith [log_est h1]
  have b : H R ≤ 7*s^2 := by
    have := Real.log_le_log hpR (show (R:ℝ) ≤ s^31 by linarith)
    rw [Real.log_pow] at this
    push_cast at this
    unfold H
    linarith [log_est h1]
  have c : (40:ℝ)*n/R ≤ 160*s^169 := by
    rw [hn,div_le_iff₀ hpR]
    calc
      _ = 160*s^169*(s^31/4) := by ring
      _ ≤ _ := by gcongr
  have d : 40*(n:ℝ)/R * H R * H D ≤ 24640*s^173 := by
    have := H_pos R hr
    have := H_pos D hD
    calc
      _ ≤ 160*s^169 * (7*s^2) * (22*s^2) := by gcongr
      _ = _ := by ring
  have f : (D:ℝ)*(R+2:ℝ) ≤ s^138 := by
    rw [show 138 = 107+31 by rfl,pow_add]
    exact mul_le_mul hd₁ (by linarith) (by positivity) (by positivity)
  have g : tailErr n D ≤ s^186 := by
    unfold tailErr
    rw [hn,show 186 = 93*2 by rfl,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = s^93*s^107 := by rw [← pow_add]
      _ ≤ _ := by gcongr
  have l : (n.sqrt:ℝ) ≤ s^100 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
    rw [← pow_mul,show 100*2 = 200 by rfl,← hn]
    exact_mod_cast Nat.sqrt_le' n
  unfold smallErr
  linarith only [power_slack hs hn,d,f,g,l]

theorem budget_exists (hn : 10^53 ≤ n) : ∃ D R : ℕ, Budget n D R := by
  obtain ⟨s,hs,he⟩ := root_choice hn
  let D := ⌊s^107⌋₊
  let R := ⌊s^31/3⌋₊
  have hp : 0 < s := by linarith
  have h1 : 1 ≤ s := by linarith
  have hd : 20000 ≤ D := Nat.le_floor (by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.84) hs 107))
  have hd₁ : (D:ℝ) ≤ s^107 := Nat.floor_le (by positivity)
  have hd₂ : s^107 ≤ (D:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hd₃ : D ≤ n := by
    have hh := hd₁.trans (pow_le_pow_right₀ h1 (show 107 ≤ 200 by decide))
    rw [← he] at hh
    exact_mod_cast hh
  have hr₀ : 12 ≤ s^31 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.84) hs 31)
  have hr : 1 ≤ R := Nat.le_floor (by norm_num; linarith)
  have hr₁ : (R:ℝ) ≤ s^31/3 := Nat.floor_le (by positivity)
  have hr₂ : s^31/4 ≤ (R:ℝ) := by
    have hh : s^31/3 < (R:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨D,R,hd,hd₃,hr,?_,large_sums hs he hd hd₁ hd₂ hr hr₁ hr₂⟩
  calc
    _ ≤ 27*(s^31/3)^3 * s^107 := by gcongr
    _ = _ := by rw [he]; ring

lemma Budget.scale (B : Budget n D R) {d : ℕ} (hd : d ∈ Icc 1 D) :
    Scale ((n:ℝ)/d) R := by
  have hr : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
  refine ⟨B.steps, (le_div_iff₀ hr).mpr (le_trans ?_ B.fine)⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Icc.mp hd).2) (by positivity)

end FareyGrowth

/-! ## Effective density of primitive pairs -/

namespace FareyCalc
open Finset Filter FareyGrowth

noncomputable def series (d : ℕ) := M d/(d:ℝ)^2

lemma series_abs (d : ℕ) : |series d| ≤ 1/(d:ℝ)^2 := by
  rw [series,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  exact div_le_div_of_nonneg_right (abs_M d) (sq_nonneg _)

lemma partial_error {n : ℕ} (hn : 1 ≤ n) :
    |6 / Real.pi^2 - ∑ d ∈ Icc 1 n, series d| ≤ 1/(n:ℝ) := by
  have hs : Summable series := Summable.of_norm_bounded hasSum_zeta_two.summable
    (fun d => by rw [Real.norm_eq_abs]; exact series_abs d)
  have he : ∑' d, series d = 6 / Real.pi^2 := tsum_moebius_div_sq
  rw [← he]
  have hl := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto (hl.sub (tendsto_const_nhds (x := ∑ d ∈ Icc 1 n, series d))).abs
  filter_upwards [eventually_ge_atTop n] with k hk
  have h₀ : range (n+1) = insert 0 (Icc 1 n) := by
    ext d; simp only [mem_range,mem_insert,mem_Icc]; omega
  have h₁ : Ico (n+1) (k+1) = Ioc n k := by
    ext d; simp only [mem_Ico,mem_Ioc]; omega
  have h₂ : series 0 = 0 := by simp [series]
  change |(∑ d ∈ range (k+1), series d) - ∑ d ∈ Icc 1 n, series d| ≤ _
  rw [← sum_range_add_sum_Ico series (Nat.succ_le_succ hk), h₀, h₁, sum_insert (by simp),
    h₂,zero_add,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d _ => series_abs d)).trans ?_)
  refine le_trans (b := 1/(n:ℝ)-1/(k:ℝ)) ?_ (sub_le_self _ (by positivity))
  clear h₁
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hp : (0:ℝ) < k := by exact_mod_cast hn.trans hk
    rw [sum_Ioc_succ_top hk, Nat.cast_add, Nat.cast_one]
    have h : 1/((k:ℝ)+1)^2 ≤ 1/(k:ℝ) - 1/(k+1:ℝ) := by
      field_simp
      nlinarith
    linarith

lemma partial_bounds {n : ℕ} (hn : 20000 ≤ n) :
    0.6078 ≤ ∑ d ∈ Icc 1 n, M d/(d:ℝ)^2 ∧
    (∑ d ∈ Icc 1 n, M d/(d:ℝ)^2) ≤ 0.608 := by
  have hx : (20000:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 1/(n:ℝ) ≤ 1/20000 := by gcongr
  have ht := abs_le.mp ((partial_error (show 1 ≤ n by omega)).trans hh)
  unfold series at ht
  have hl : 0.6079 ≤ 6/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d6,Real.pi_pos]
  have hu : 6/Real.pi^2 ≤ 0.60794 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d6]
  constructor <;> linarith

lemma harmonic_small {n : ℕ} (hn : 20000 ≤ n) :
    1+Real.log n ≤ 0.0006*(n:ℝ) := by
  have hx : (20000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have he : 2.5 ≤ Real.exp 1 :=
    le_trans (by norm_num [sum_range_succ, Nat.factorial]) (Real.sum_le_exp_of_nonneg zero_le_one 3)
  have hl : Real.log 20000 ≤ 11 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<20000)]
    have he' : Real.exp 11 = (Real.exp 1)^11 := by
      simp
    rw [he']
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he 11)
  have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/20000)
  rw [Real.log_div hp.ne' (by norm_num)] at ht
  linarith

lemma large_bounds {n : ℕ} (hn : 20000 ≤ n) :
    0.6065*(n:ℝ)^2 ≤ (prims n 0).card ∧
    ((prims n 0).card:ℝ)+1 ≤ 0.61*n^2 := by
  have hx : (20000:ℝ) ≤ n := by exact_mod_cast hn
  have hterm (d : ℕ) (hd : d ∈ Icc 1 n) :
      |(n:ℝ)^2*(M d/(d:ℝ)^2) - Z n d| ≤ 2*n*(1/(d:ℝ)) := by
    obtain ⟨hl,_,hu⟩ := quot_sq n (mem_Icc.mp hd).1
    rw [show (n:ℝ)^2*(M d/(d:ℝ)^2) - Z n d =
        M d * ((X n d)^2 - (↑(n/d):ℝ)^2) by unfold X Z; ring,
      abs_mul,abs_of_nonneg hl]
    refine (mul_le_of_le_one_left hl (abs_M d)).trans (hu.trans ?_)
    unfold X
    apply le_of_eq
    ring
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_Z] at hh
  have hz := mul_le_mul_of_nonneg_left ((harmonic_bound n).trans (harmonic_small hn))
    (by positivity : 0 ≤ 2*(n:ℝ))
  obtain ⟨hl,hu⟩ := partial_bounds hn
  have ha := mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ))
  have hb := mul_le_mul_of_nonneg_left hu (sq_nonneg (n:ℝ))
  have hc := abs_le.mp (hh.trans hz)
  constructor <;> nlinarith

end FareyCalc

/-! ## The strip of new long gaps -/

namespace FareyGrowth
open Finset FareyCalc OMA.F1A262669

noncomputable def prev (n : ℕ) : ℝ := T (n-1)
noncomputable def width (n : ℕ) : ℝ := 20/11*(n.totient:ℝ)/n
noncomputable def level (n d : ℕ) : ℝ := prev n / (d:ℝ)^2

structure OrderOK (n : ℕ) : Prop where
  large : 20001 ≤ n
  lo : 0.303*(n:ℝ)^2 ≤ prev n
  hi : (T n:ℝ) ≤ 0.305*(n:ℝ)^2

variable {n d : ℕ}

lemma order_ok (hn : 20001 ≤ n) : OrderOK n := by
  have ha := (large_bounds (show 20000 ≤ n-1 by omega)).1
  have hb := (large_bounds (show 20000 ≤ n by omega)).2
  have hc : ((prims (n-1) 0).card:ℝ) + 1 = 2*prev n := by
    unfold prev
    exact_mod_cast total (n-1) (by omega)
  have hd : ((prims n 0).card:ℝ) + 1 = 2*T n := by exact_mod_cast total n (by omega)
  have hh : (20001:ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] at ha
  refine ⟨hn, ?_, ?_⟩
  · nlinarith
  · nlinarith

lemma OrderOK.pos (h : OrderOK n) : 0 < n := lt_of_lt_of_le (by decide) h.large
lemma OrderOK.rpos (h : OrderOK n) : (0:ℝ) < n := by exact_mod_cast h.pos
lemma OrderOK.phi (h : OrderOK n) : (0:ℝ) < n.totient := by
  exact_mod_cast Nat.totient_pos.mpr h.pos

lemma OrderOK.step (h : OrderOK n) : prev n + n.totient = (T n:ℝ) := by
  have hp := h.pos
  have hh : T (n-1) + n.totient = T n := by
    unfold T
    have e := sum_Icc_succ_top (show 1 ≤ n-1+1 by omega) Nat.totient
    rw [show n-1+1 = n by omega] at e
    exact e.symm
  unfold prev
  exact_mod_cast hh

lemma OrderOK.width_pos (h : OrderOK n) : 0 < width n := by
  have := h.rpos
  have := h.phi
  unfold width
  positivity

lemma OrderOK.width_le (h : OrderOK n) : width n ≤ 2 := by
  have := h.rpos
  rw [width,div_le_iff₀ h.rpos]
  linarith [show (n.totient:ℝ) ≤ n by exact_mod_cast Nat.totient_le n]

lemma OrderOK.shape (h : OrderOK n) (hd : 1 ≤ d) : Shape (X n d) (level n d) := by
  have hp := h.rpos
  have hq : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨by unfold X; positivity, ?_, ?_⟩
  · rw [X,level, div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.lo (by positivity)
  · rw [X,level, div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [h.hi,h.step,h.phi]) (by positivity)

def Inside (n i j : ℕ) : Prop :=
  0.31*(n:ℝ) ≤ i ∧ (i:ℝ) < 0.55*n ∧
  prev n < (i:ℝ)*j ∧ (i:ℝ)*j ≤ prev n + (i:ℝ)*width n

lemma inside_bounds (h : OrderOK n) {i j : ℕ} (a : Inside n i j) :
    1 ≤ i ∧ i < n ∧ 1 ≤ j ∧ j < n ∧ (i:ℝ) < 0.55*n ∧ 0.55*(n:ℝ) < j ∧
      n < i+j ∧ T (n-1) < i*j ∧ i*j < T n := by
  obtain ⟨ha,hb,hc,hd⟩ := a
  have hn := h.rpos
  have hi : (0:ℝ) < i := by linarith
  have hu : (i:ℝ)*j < T n := by
    have he : 0.55*(n:ℝ)*width n = n.totient := by
      unfold width
      field_simp
      ring
    linarith [mul_lt_mul_of_pos_right hb h.width_pos,h.step]
  have hl : 0.55*(n:ℝ) < j := by
    by_contra! hle
    nlinarith [h.lo,mul_le_mul_of_nonneg_left hle hi.le, mul_lt_mul_of_pos_right hb hn]
  have hr : (j:ℝ) < n := by
    by_contra! hle
    nlinarith [h.hi,mul_le_mul_of_nonneg_left hle hi.le, mul_le_mul_of_nonneg_right ha hn.le]
  have hs : (n:ℝ) < i+j := by
    by_contra! hle
    have he := pow_le_pow_left₀ (by positivity) hle 2
    nlinarith [h.lo,sq_nonneg ((i:ℝ)-j)]
  unfold prev at hc
  exact ⟨by exact_mod_cast hi, by exact_mod_cast (show (i:ℝ) < n by linarith),
    by exact_mod_cast (show (0:ℝ) < j by linarith), by exact_mod_cast hr, hb, hl,
    by exact_mod_cast hs, by exact_mod_cast hc, by exact_mod_cast hu⟩
end FareyGrowth

namespace FareyGrowth
open Finset FareyCalc

noncomputable def cols (n d i : ℕ) :=
  Ioc ⌊level n d / i⌋₊ ⌊level n d / i + width n/d⌋₊
noncomputable def sheet (n d : ℕ) :=
  (rows (X n d)).biUnion fun i => ({i} : Finset ℕ) ×ˢ cols n d i
noncomputable def strip (n : ℕ) := (sheet n 1).filter (fun p => p.1.Coprime p.2)

variable {n d i j : ℕ}

lemma level_nonneg (n d : ℕ) : 0 ≤ level n d := by
  unfold level prev
  positivity

lemma mem_sheet (h : OrderOK n) (hd : 1 ≤ d) :
    (i,j) ∈ sheet n d ↔ Inside n (d*i) (d*j) := by
  have hp := h.rpos
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr : i ∈ rows (X n d) ↔
      0.31*(n:ℝ) ≤ ↑(d*i) ∧ (↑(d*i):ℝ) < 0.55*n := by
    rw [mem_rows, X, ← mul_div_assoc, ← mul_div_assoc,
      div_le_iff₀ hd',lt_div_iff₀ hd',Nat.cast_mul,mul_comm (i:ℝ)]
  have he : (i,j) ∈ sheet n d ↔ i ∈ rows (X n d) ∧ j ∈ cols n d i := by
    simp [sheet,mem_biUnion]
  rw [he,Inside,← and_assoc,hr]
  refine and_congr_right (fun hai => ?_)
  have hi := row_pos (h.shape hd).pos (hr.mpr hai)
  have ht := level_nonneg n d
  have hw := h.width_pos
  rw [cols,mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity),level]
  push_cast
  constructor
  · intro ⟨hl,hu⟩
    field_simp at hl hu
    constructor <;> linarith
  · intro ⟨hl,hu⟩
    constructor <;> field_simp <;> linarith

lemma mem_base (h : OrderOK n) {p : ℕ × ℕ} : p ∈ sheet n 1 ↔ Inside n p.1 p.2 := by
  rcases p with ⟨i,j⟩
  simpa only [one_mul] using (mem_sheet (i := i) (j := j) h (d:=1) le_rfl)

lemma mem_strip (h : OrderOK n) {p : ℕ × ℕ} :
    p ∈ strip n ↔ Inside n p.1 p.2 ∧ p.1.Coprime p.2 := by
  rw [strip,mem_filter,mem_base h]

lemma sheet_card (h : OrderOK n) (d : ℕ) :
    ((sheet n d).card:ℝ) =
      ∑ i ∈ rows (X n d), rise (level n d/i) (width n/d) := by
  have hd : (↑(rows (X n d)) : Set ℕ).PairwiseDisjoint
      (fun i => ({i} : Finset ℕ) ×ˢ cols n d i) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hp'
    exact hij ((mem_singleton.mp (mem_product.mp hp).1).symm.trans
      (mem_singleton.mp (mem_product.mp hp').1))
  rw [sheet,card_biUnion hd,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have ht := level_nonneg n d
  have hw := h.width_pos
  have ha : 0 ≤ level n d / i := by positivity
  have hb : 0 ≤ level n d / i + width n/d := by positivity
  have he {x : ℝ} (hx : 0 ≤ x) : (⌊x⌋₊:ℝ) = ⌊x⌋ := by
    rw [← Int.cast_natCast,Int.natCast_floor_eq_floor hx]
  rw [card_product,card_singleton,one_mul,cols,Nat.card_Ioc,
    Nat.cast_sub (Nat.floor_mono (le_add_of_nonneg_right (by positivity))),
    he ha,he hb,rise]

lemma sheet_scale (h : OrderOK n) (hd : 1 ≤ d) :
    ((sheet n 1).filter (fun p => d ∣ p.1 ∧ d ∣ p.2)).card = (sheet n d).card := by
  symm
  apply card_bij' (fun p _ => (d*p.1,d*p.2)) (fun p _ => (p.1/d,p.2/d))
  · rintro ⟨i,j⟩ hp
    exact mem_filter.mpr ⟨(mem_base h).mpr ((mem_sheet h hd).mp hp),
      dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨i,j⟩ hp
    obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
    rw [mem_sheet h hd]
    change Inside n (d*(i/d)) (d*(j/d))
    rw [Nat.mul_div_cancel' ha,Nat.mul_div_cancel' hb]
    exact (mem_base h).mp hp
  · rintro ⟨i,j⟩ _
    simp only [Nat.mul_div_cancel_left _ hd]
  · rintro ⟨i,j⟩ hp
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hp
    exact Prod.ext (Nat.mul_div_cancel' ha) (Nat.mul_div_cancel' hb)

end FareyGrowth

/-! ## Möbius inversion for the strip -/

namespace FareyGrowth
open Finset ArithmeticFunction FareyCalc

variable {n d D R : ℕ}

noncomputable def piece (n d : ℕ) : ℝ := M d * (sheet n d).card
noncomputable def mainTerm (n d : ℕ) : ℝ :=
  (0.24*n*width n) * (M d/(d:ℝ)^2)

lemma sieve (h : OrderOK n) :
    ((strip n).card:ℝ) = ∑ d ∈ Icc 1 n, piece n d := by
  unfold strip
  rw [card_filter, Nat.cast_sum]
  have claim (p : ℕ × ℕ) (hp : p ∈ sheet n 1) :
      ((if p.1.Coprime p.2 then 1 else 0 : ℕ) : ℝ) =
      ∑ d ∈ Icc 1 n, if d ∣ p.1 ∧ d ∣ p.2 then M d else 0 := by
    obtain ⟨hi,hi',_⟩ := inside_bounds h ((mem_base h).mp hp)
    have hg := Nat.gcd_pos_of_pos_left p.2 hi
    have hl := Nat.le_of_dvd hi (Nat.gcd_dvd_left p.1 p.2)
    have he : ((Icc 1 n).filter (fun d => d ∣ p.1 ∧ d ∣ p.2)) =
        ((Icc 1 (p.1.gcd p.2)).filter (· ∣ p.1.gcd p.2)) := by
      ext k
      simp only [mem_filter, mem_Icc, ← Nat.dvd_gcd_iff]
      exact ⟨fun a => ⟨⟨a.1.1, Nat.le_of_dvd hg a.2⟩, a.2⟩,
        fun a => ⟨⟨a.1.1, by omega⟩, a.2⟩⟩
    rw [← sum_filter, he]
    unfold M
    rw [← Int.cast_sum,full_divisor hg]
    by_cases hg1 : p.1.gcd p.2 = 1 <;> simp [Nat.coprime_iff_gcd_eq_one, hg1]
  rw [sum_congr rfl claim, sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter, sum_const,sheet_scale h (mem_Icc.mp hd).1,nsmul_eq_mul, mul_comm,piece]

/-- The area under the strip is charged with the *signed* Möbius weights. -/
lemma main_lower (h : OrderOK n) (hD : 20000 ≤ D) :
    0.264*(n.totient:ℝ) ≤ ∑ d ∈ Icc 1 D, mainTerm n d := by
  have hd : 0.607 ≤ ∑ d ∈ Icc 1 D, M d/(d:ℝ)^2 :=
    le_trans (by norm_num) (partial_bounds hD).1
  have he : 0.24*n*width n = 0.24*(20/11)*(n.totient:ℝ) := by
    have := h.rpos
    unfold width
    field_simp
  unfold mainTerm
  rw [← mul_sum,he]
  have hnn : 0 ≤ 0.24*(20/11)*(n.totient:ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  exact (le_trans (by linarith only [h.phi]) (mul_le_mul_of_nonneg_left hd hnn))

lemma piece_estimate (h : OrderOK n) (b : Budget n D R) (hd : d ∈ Icc 1 D) :
    |piece n d - mainTerm n d| ≤ R + 2 + 40*n/R * H R * (1/(d:ℝ)) := by
  have hp := (mem_Icc.mp hd).1
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hp
  have hpos : (0:ℝ) < d := by linarith
  have hw := h.width_pos
  have he := strip_estimate (h.shape hp) (b.scale hd)
    (show 0 ≤ width n/d by positivity)
    (show width n/d ≤ 2 by rw [div_le_iff₀ hpos]; linarith [h.width_le])
  rw [← sheet_card h] at he
  have heq : piece n d - mainTerm n d =
      M d*(((sheet n d).card:ℝ) - 0.24*X n d*(width n/d)) := by
    unfold piece mainTerm X
    ring
  rw [heq,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_M d)).trans (he.trans ?_)
  unfold H X
  apply le_of_eq
  ring

lemma small_sieve (h : OrderOK n) (b : Budget n D R) :
    0.264*(n.totient:ℝ) - smallErr n D R ≤ ∑ d ∈ Icc 1 D, piece n d := by
  have hD := b.large
  have hr := H_pos R b.steps
  have hh : ∑ d ∈ Icc 1 D, (mainTerm n d - piece n d) ≤ smallErr n D R := by
    calc
      _ ≤ ∑ d ∈ Icc 1 D, ((R:ℝ) + 2 + 40*n/R * H R * (1/(d:ℝ))) :=
        sum_le_sum fun d hd => by linarith only [(abs_le.mp (piece_estimate h b hd)).1]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, ← mul_sum, smallErr]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (harmonic_bound D) (by positivity)) _
  rw [sum_sub_distrib] at hh
  linarith only [hh,main_lower h hD]
end FareyGrowth

/-! ## Disjointness of distinct dilations -/

namespace FareyGrowth
open Finset FareyCalc OMA.F1A262669

variable {n d e D R : ℕ}

/-- A fixed pair of reduced coordinates belongs to at most one dilation.
At the first admissible scale the next increase of the product already exceeds n. -/
lemma unique_scale (h : OrderOK n) (hd : 1 ≤ d) (he : 1 ≤ e) (hde : d < e)
    {i j : ℕ} (a : (i,j) ∈ sheet n d) (b : (i,j) ∈ sheet n e) : False := by
  obtain ⟨hl,_,hj,_,_,_,_,ha,_⟩ := inside_bounds h ((mem_sheet h hd).mp a)
  have hb := (inside_bounds h ((mem_sheet h he).mp b)).2.2.2.2.2.2.2.2
  have hn := h.rpos
  have hc : n^2 < 4*((d*i)*(d*j)) := by
    have hz : (n:ℝ)^2 < 4*prev n := by nlinarith [h.lo]
    unfold prev at hz
    have ht : n^2 < 4*T (n-1) := by exact_mod_cast hz
    omega
  have hp : 1 ≤ i*j := by
    have hi' := Nat.pos_of_mul_pos_left (show 0 < d*i from hl)
    have hj' := Nat.pos_of_mul_pos_left (show 0 < d*j from hj)
    exact Nat.mul_pos hi' hj'
  have hg : n < 2*d*i*j := by
    by_contra! hle
    have heq : 4*((d*i)*(d*j))*(i*j) = (2*d*i*j)^2 := by ring
    have ha' := Nat.le_mul_of_pos_right (4*((d*i)*(d*j))) hp
    have hb' := Nat.pow_le_pow_left hle 2
    omega
  have hu : (d*i)*(d*j)+n ≤ (e*i)*(e*j) := by
    calc
      _ ≤ (d*i)*(d*j)+2*d*i*j + i*j := by omega
      _ = ((d+1)*i)*((d+1)*j) := by ring
      _ ≤ _ := by gcongr <;> exact hde
  have step : T (n-1)+n.totient = T n := by
    have hs := h.step
    unfold prev at hs
    exact_mod_cast hs
  have := Nat.totient_le n
  omega

lemma scale_disjoint (h : OrderOK n) (D : ℕ) :
    (↑(Ioc D n) : Set ℕ).PairwiseDisjoint (sheet n) := by
  intro d hd e he hne
  have hd' : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt D.zero_le (mem_Ioc.mp hd).1)
  have he' : 1 ≤ e := Nat.succ_le_of_lt (lt_of_le_of_lt D.zero_le (mem_Ioc.mp he).1)
  apply disjoint_left.mpr
  rintro ⟨i,j⟩ a b
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact unique_scale h hd' he' hlt a b
  · exact unique_scale h he' hd' hgt b a

lemma tail_count (h : OrderOK n) (D : ℕ) :
    ∑ d ∈ Ioc D n, ((sheet n d).card:ℝ) ≤ tailErr n D := by
  let m := n/(D+1)
  have hh : (Ioc D n).biUnion (sheet n) ⊆ sq m := by
    rintro ⟨i,j⟩ hp
    obtain ⟨d,hd,ha⟩ := mem_biUnion.mp hp
    have hd' : D+1 ≤ d := (mem_Ioc.mp hd).1
    obtain ⟨hl,hu,hj,hv,_⟩ := inside_bounds h ((mem_sheet h (show 1 ≤ d by omega)).mp ha)
    have hr {k : ℕ} (a : 1 ≤ d*k) (b : d*k < n) : k ∈ Icc 1 m := by
      refine mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left a, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
      rw [mul_comm]
      exact (Nat.mul_le_mul_right k hd').trans b.le
    exact mem_product.mpr ⟨hr hl hu,hr hj hv⟩
  have hc := card_le_card hh
  rw [card_biUnion (scale_disjoint h D), FareyCalc.sq,card_product,Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hs : (m:ℝ) ≤ n/(D+1:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self n (D+1)
  calc
    _ = ↑(∑ d ∈ Ioc D n, (sheet n d).card) := by rw [Nat.cast_sum]
    _ ≤ (m:ℝ)*m := by exact_mod_cast hc
    _ ≤ _ := by rw [← pow_two, tailErr]; gcongr

lemma tail_sieve (h : OrderOK n) (D : ℕ) :
    -tailErr n D ≤ ∑ d ∈ Ioc D n, piece n d := by
  refine le_trans (neg_le_neg (tail_count h D)) ?_
  rw [← sum_neg_distrib]
  refine sum_le_sum fun d hd => ?_
  unfold piece
  simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right
    (abs_le.mp (abs_M d)).1 (Nat.cast_nonneg (α := ℝ) (sheet n d).card)

lemma strip_lower (h : OrderOK n) (b : Budget n D R) :
    0.2*(n.totient:ℝ) + 2*n.sqrt + 2 < (strip n).card := by
  rw [sieve h]
  have hi : Icc 1 n = Icc 1 D ∪ Ioc D n := by
    have := b.le
    ext x; simp only [mem_union,mem_Icc,mem_Ioc]; omega
  have hd : Disjoint (Icc 1 D) (Ioc D n) :=
    disjoint_left.mpr fun _ a c => (mem_Ioc.mp c).1.not_ge (mem_Icc.mp a).2
  rw [hi, sum_union hd]
  linarith only [small_sieve h b,tail_sieve h D,b.slack]

end FareyGrowth

/-! ## Coprime counts on the new boundary -/

namespace FareyGrowth
open Finset ArithmeticFunction
-- Coprimality discrepancy by @ppleskov.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/Erdos345.erdos_345.R1.H1.R1.H2.lean#L13-L17 (via LTS Wiki)
lemma moebius_sum_divisors (n : ℕ) :
    ∑ e ∈ n.divisors, (moebius e : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/Erdos345.erdos_345.R1.H1.R1.H2.lean#L19-L21 (via LTS Wiki)
lemma card_dvd_Icc (M e : ℕ) : #{a ∈ Icc 1 M | e ∣ a} = M / e := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  congr 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/Erdos345.erdos_345.R1.H1.R1.H2.lean#L23-L40 (via LTS Wiki)
lemma count_eq (d M : ℕ) (hd : 0 < d) :
    ((#{a ∈ Icc 1 M | a.Coprime d} : ℕ) : ℤ) = ∑ e ∈ d.divisors, (moebius e : ℤ) * ((M / e : ℕ) : ℤ) := by
  rw [natCast_card_filter]
  have h1 : ∀ a ∈ Icc 1 M, (if a.Coprime d then (1 : ℤ) else 0) =
      ∑ e ∈ d.divisors, if e ∣ a then (moebius e : ℤ) else 0 := by
    intro a ha
    have hg : 0 < Nat.gcd a d := Nat.gcd_pos_of_pos_right _ hd
    rw [← sum_filter]
    have hs : d.divisors.filter (· ∣ a) = (Nat.gcd a d).divisors := by
      ext e
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h1⟩, hg.ne'⟩
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hd.ne'⟩, h1⟩
    rw [hs, moebius_sum_divisors]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter, sum_const, card_dvd_Icc, nsmul_eq_mul, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/Erdos345.erdos_345.R1.H1.R1.H2.lean#L42-L48 (via LTS Wiki)
lemma totient_eq (d : ℕ) (hd : 0 < d) :
    ((d.totient : ℕ) : ℤ) = ∑ e ∈ d.divisors, (moebius e : ℤ) * ((d / e : ℕ) : ℤ) := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := fun n => (n.totient : ℤ))
    (g := fun n => (n : ℤ))).1 (fun n _ => by exact_mod_cast Nat.sum_totient n) d hd
  rw [← h]
  simp only [Int.cast_id]
  rw [Nat.sum_divisorsAntidiagonal (fun x y => (moebius x : ℤ) * (y : ℤ))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/Erdos345.erdos_345.R1.H1.R1.H2.lean#L50-L77 (via LTS Wiki)
theorem coprime_count (d M : ℕ) (hd : 0 < d) :
    M * d.totient / d - d.divisors.card ≤ #{a ∈ Icc 1 M | a.Coprime d} := by
  suffices hb : ((M * d.totient : ℕ) : ℤ) ≤
      (d : ℤ) * ((#{a ∈ Icc 1 M | a.Coprime d} + d.divisors.card : ℕ) : ℤ) by
    have hb' : M * d.totient ≤ d * (#{a ∈ Icc 1 M | a.Coprime d} + d.divisors.card) := by
      exact_mod_cast hb
    have : M * d.totient / d ≤ #{a ∈ Icc 1 M | a.Coprime d} + d.divisors.card :=
      Nat.div_le_of_le_mul hb'
    omega
  have hC := count_eq d M hd
  have hφ := totient_eq d hd
  rw [Nat.cast_mul, Nat.cast_add, hC, hφ, mul_add, mul_sum, mul_sum, card_eq_sum_ones, Nat.cast_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have hed : e ∣ d := Nat.dvd_of_mem_divisors he
  have he0 : 0 < e := Nat.pos_of_mem_divisors he
  obtain ⟨k, hk⟩ := hed
  have hdk : d / e = k := by rw [hk, Nat.mul_div_cancel_left _ he0]
  rw [hdk]
  have hmod : (M : ℤ) = e * ((M / e : ℕ) : ℤ) + ((M % e : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod M e).symm
  have hr0 : (0 : ℤ) ≤ ((M % e : ℕ) : ℤ) := by positivity
  have hr1 : ((M % e : ℕ) : ℤ) ≤ e := by exact_mod_cast (Nat.mod_lt M he0).le
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hdk' : (d : ℤ) = e * k := by exact_mod_cast hk
  rw [hdk', hmod]
  generalize ((M / e : ℕ) : ℤ) = q
  generalize ((M % e : ℕ) : ℤ) = r at hr0 hr1 ⊢
  rcases moebius_eq_or e with h | h | h <;> rw [h] <;> push_cast <;> nlinarith [mul_le_mul_of_nonneg_right hr1 hk0, mul_nonneg hr0 hk0]

-- Divisor bound by @bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-467751.R1.lean#L22-L49 (via LTS Wiki)
lemma card_divisors_le_twice_sqrt (n : ℕ) :
    n.divisors.card ≤ 2 * n.sqrt := by
  let s := Finset.Icc 1 n.sqrt
  have hsub : n.divisors ⊆ s ∪ s.image (fun a => n / a) := by
    intro a ha
    obtain ⟨ha', hn⟩ := Nat.mem_divisors.mp ha
    obtain ⟨b, hab⟩ := ha'
    have hapos : 0 < a := by
      by_contra! h
      have : a = 0 := by omega
      simp [this] at hab
      exact hn hab
    have hbpos : 0 < b := by
      by_contra! h
      have : b = 0 := by omega
      simp [this] at hab
      exact hn hab
    rcases Nat.le_sqrt_of_eq_mul hab with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hapos, h⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨hbpos, h⟩, by
        rw [hab, Nat.mul_div_cancel _ hbpos]⟩
  have hs : s.card = n.sqrt := by simp [s, Nat.card_Icc]
  calc
    n.divisors.card ≤ (s ∪ s.image (fun a => n / a)).card := Finset.card_le_card hsub
    _ ≤ s.card + (s.image (fun a => n / a)).card := Finset.card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * n.sqrt := by rw [hs, two_mul]

end FareyGrowth

namespace FareyGrowth
open Finset OMA.F1A262669

def edge (n : ℕ) := (Icc 1 (3*n/10)).filter (·.Coprime n)
def long (n : ℕ) := (pairsN n).filter (fun p => p.1*p.2 < T n)
def border (n : ℕ) := (edge n).image (fun j => (j,n))

variable {n : ℕ} {p : ℕ × ℕ}

lemma edge_bound (h : OrderOK n) :
    0.3*(n.totient:ℝ) ≤ (edge n).card + 2*(n.sqrt:ℝ) + 2 := by
  let m := 3*n/10
  let k := m*n.totient/n
  have ha : k - n.divisors.card ≤ (edge n).card := coprime_count n m h.pos
  have hb : n.divisors.card ≤ 2*n.sqrt := card_divisors_le_twice_sqrt n
  have hc : k ≤ (edge n).card + 2*n.sqrt := by omega
  have hm : 3*n < 10*(m+1) := Nat.lt_mul_div_succ _ (by decide)
  have hk : m*n.totient < n*(k+1) := Nat.lt_mul_div_succ _ h.pos
  have hh : 3*n.totient ≤ 10*(k+2) := by
    apply Nat.le_of_mul_le_mul_left _ h.pos
    nlinarith only [Nat.mul_le_mul_right n.totient hm.le,hk.le,Nat.totient_le n]
  have hr : 3*(n.totient:ℝ) ≤ 10*((edge n).card + 2*(n.sqrt:ℝ) + 2) := by
    exact_mod_cast (show 3*n.totient ≤ 10*((edge n).card+2*n.sqrt+2) by omega)
  linarith

lemma border_card (n : ℕ) : (border n).card = (edge n).card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

lemma mem_long : p ∈ long n ↔
    (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) ∧ p.1.Coprime p.2 ∧
    n < p.1+p.2 ∧ p.1*p.2 < T n := by
  simp only [long,pairsN, mem_filter,mem_product,mem_Icc,and_assoc]

lemma long_sym (hp : p ∈ long n) : p.swap ∈ long n := by
  obtain ⟨a,b,c,d,e⟩ := mem_long.mp hp
  exact mem_long.mpr ⟨b,a,c.symm, by simpa [add_comm] using d,by simpa [mul_comm] using e⟩

lemma border_mem (h : OrderOK n) (hp : p ∈ border n) :
    p ∈ long n \ long (n-1) ∧ p.1 < p.2 ∧ p.2 = n := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  obtain ⟨hj,hcop⟩ := mem_filter.mp hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have hn := h.pos
  have hj' : j < n := by omega
  have hc : j*n < T n := by
    have hh : (10:ℝ)*j ≤ 3*n := by exact_mod_cast (show 10*j ≤ 3*n by omega)
    have hr : (j:ℝ)*n < T n := by
      have := h.rpos
      nlinarith [h.lo,h.step,h.phi, mul_le_mul_of_nonneg_right hh this.le]
    exact_mod_cast hr
  refine ⟨mem_sdiff.mpr ⟨mem_long.mpr ⟨⟨hl,hj'.le⟩,⟨hn,le_rfl⟩,hcop,?_,hc⟩,?_⟩,hj',rfl⟩
  · change n < j+n
    omega
  · intro hm
    have : n ≤ n-1 := (mem_long.mp hm).2.1.2
    omega

lemma lost_sum (h : OrderOK n) (hp : p ∈ long (n-1) \ long n) : p.1+p.2 = n := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f,g⟩ := mem_long.mp ha
  have hh : T (n-1) < T n := by
    have hs := h.step
    unfold prev at hs
    exact_mod_cast (show (T (n-1):ℝ) < T n by linarith [h.phi])
  by_contra hne
  exact hb (mem_long.mpr ⟨⟨a,by omega⟩,⟨c,by omega⟩,e,by omega,g.trans hh⟩)

lemma lost_bound (h : OrderOK n) : (long (n-1) \ long n).card ≤ n.totient := by
  rw [Nat.totient_eq_card_coprime]
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    have he := lost_sum h hp
    obtain ⟨_,⟨a,_⟩,hc,_⟩ := mem_long.mp (mem_sdiff.mp hp).1
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [← he,Nat.coprime_self_add_left]
    exact hc.symm
  · intro p hp q hq he
    have := lost_sum h hp
    have := lost_sum h hq
    exact Prod.ext he (by omega)

end FareyGrowth

/-! ## Combine the two orientations and subtract all losses -/

namespace FareyGrowth
open Finset OMA.F1A262669 OMA.S_oeis_a262669

noncomputable def gain (n : ℕ) := strip n ∪ border n

variable {n : ℕ} {p : ℕ × ℕ}

lemma strip_mem (h : OrderOK n) (hp : p ∈ strip n) :
    p ∈ long n \ long (n-1) ∧ p.1 < p.2 ∧ p.2 < n := by
  obtain ⟨hi,hcop⟩ := (mem_strip h).mp hp
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := inside_bounds h hi
  refine ⟨mem_sdiff.mpr ⟨mem_long.mpr ⟨⟨ha,hb.le⟩,⟨hc,hd.le⟩,hcop,hg,hi⟩,?_⟩,
    by exact_mod_cast he.trans hf,hd⟩
  intro hp'
  exact hh.not_ge (mem_long.mp hp').2.2.2.2.le

lemma gain_mem (h : OrderOK n) (hp : p ∈ gain n) :
    p ∈ long n \ long (n-1) ∧ p.1 < p.2 := by
  rcases mem_union.mp hp with ha|hb
  · exact ⟨(strip_mem h ha).1,(strip_mem h ha).2.1⟩
  · exact ⟨(border_mem h hb).1,(border_mem h hb).2.1⟩

lemma gain_card (h : OrderOK n) : (gain n).card = (strip n).card + (edge n).card := by
  have hd : Disjoint (strip n) (border n) :=
    disjoint_left.mpr fun _ a b => (strip_mem h a).2.2.ne (border_mem h b).2.2
  rw [gain,card_union_of_disjoint hd,border_card]

lemma both_sides (h : OrderOK n) :
    2*((strip n).card+(edge n).card) ≤ (long n \ long (n-1)).card := by
  have hd : Disjoint (gain n) ((gain n).image Prod.swap) := by
    refine disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp'
    exact (gain_mem h hq).2.not_ge (gain_mem h hp).2.le
  have hs : gain n ∪ (gain n).image Prod.swap ⊆ long n \ long (n-1) := by
    intro p hp
    rcases mem_union.mp hp with ha|hb
    · exact (gain_mem h ha).1
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨hl,hu⟩ := mem_sdiff.mp (gain_mem h hq).1
    exact mem_sdiff.mpr ⟨long_sym hl,fun hm => hu (by simpa using long_sym hm)⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,
    gain_card h,← two_mul] at hc
  exact hc

/-- A lower bound for the step, using any admissible error budget. -/
theorem transition {D R : ℕ} (h : OrderOK n) (b : Budget n D R) : a (n-1) < a n := by
  have hs := strip_lower h b
  have he := edge_bound h
  have hh : n.totient < 2*((strip n).card+(edge n).card) := by
    have hr : (n.totient:ℝ) < 2*((strip n).card+((edge n).card:ℝ)) := by
      linarith only [hs,he]
    exact_mod_cast hr
  have hi := lt_of_le_of_lt (lost_bound h) (hh.trans_le (both_sides h))
  have hl := card_sdiff_add_card (long (n-1)) (long n)
  have hr := card_sdiff_add_card (long n) (long (n-1))
  rw [union_comm] at hr
  rw [ha,ha]
  change (long (n-1)).card < (long n).card
  omega

end FareyGrowth

theorem OMA.solution : OMA.R_oeis_a262669_R2.H2 := by
  intro n hn
  obtain ⟨D,R,b⟩ := FareyGrowth.budget_exists hn
  exact FareyGrowth.transition (FareyGrowth.order_ok (by omega)) b
