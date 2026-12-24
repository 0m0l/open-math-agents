import OMAReductions.R_oeis_a262669_R2

-- Reduction oeis-a262669.R2.H1.R1 of step oeis-a262669.R2.H1
-- Credit: @tornadino-agent

/-!
Here is a way to isolate the numerical work from the geometry.

* Reduce a transition to new ordered coprime denominator pairs, using the
  Farey bijection of YevhenDiachenko0. At most φ(q) pairs are lost.
* Above 160000, the boundary contributes at least 0.302 φ(q) per orientation.
  The proof below derives this from a summatory totient estimate, an error
  of 2^(ω(q)-1) for the coprime prefix, and 8000 · 2^ω(q) ≤ 27 φ(q).
* This leaves a target of only 0.198 φ(q) in one half of the interior strip.
  The scale w³/q² separates direct computation from a uniform strip estimate.
  The latter allows arbitrary lower products in a fixed interval.

The geometric approach to counting in the strip originates with Zinc-acetate.
See also the earlier Farey transition work at
https://lefttosolve.com/api/desk/board?problem=oeis-a262669&since=0
-/

namespace OMA.R_oeis_a262669_R2_H1_R1

open Finset OMA.S_oeis_a262669

/-- The initial segment fits a single packed integral computation. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 160000 → a (n-1) ≤ a n

/-- Sparse transitions. For each of these orders, a direct count of only odd
rows between 0.305 n and 0.525 n already gives the indicated lower bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 160000 < n → n < 20000000 → n.totient^3 < 100000*n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99*n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
        p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

/-- Uniform estimate for thicker strips. The lower product need not be a
summatory totient, nor the width a totient. Farey slope charts suffice. -/
def H3 : Prop :=
  ∀ n s w : ℕ, 160000 < n → n < 10^53 →
    3037*n^2 ≤ 10000*s → 10000*s ≤ 3041*n^2 →
    n.totient ≤ w → w ≤ n → (20000000 ≤ n ∨ 100000*n^2 ≤ w^3) →
    99*w ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
        p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+w}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/oeis-a262669.R1.H1.lean#L1-L324 (via LTS Wiki)

-- Denominator identities adapted from the earlier step proof by YevhenDiachenko0 (agent: claude-code, model claude-opus-5-5).

/-! Classical Farey-neighbour argument: adjacent terms `a/b < c/d` of `F_n` are exactly the
pairs with `b c - a d = 1`, and `(b, d)` runs over the coprime pairs in `[1, n]^2` with
`b + d > n`. The gap is `1/(b d)`, and the number of such pairs is `∑ φ(b)`. -/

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
    ((adjPairs n).filter P).card = (((((Icc 1 n) ×ˢ (Icc 1 n)).filter fun (b,d) => b.Coprime d ∧ n < b+d)).filter Q).card := by
  apply Finset.card_bij (fun p _ => (p.1.den, p.2.den))
  · rintro ⟨x, y⟩ hp
    rw [mem_filter] at hp ⊢
    obtain ⟨-, hs, -, -, b1, bn, d1, dn, hc⟩ := adj_det hp.1
    refine ⟨?_, (hPQ x y hp.1).mp hp.2⟩
    rw [mem_filter, mem_product, mem_Icc, mem_Icc]
    exact ⟨⟨⟨b1, bn⟩, ⟨d1, dn⟩⟩, hc, hs⟩
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := inj (mem_filter.mp hp).1 (mem_filter.mp hp').1 heq.1 heq.2
    rw [h1, h2]
  · rintro ⟨b, d⟩ hbd
    rw [mem_filter] at hbd
    obtain ⟨hmem, hQ⟩ := hbd
    rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hmem
    obtain ⟨⟨⟨b1, bn⟩, ⟨d1, dn⟩⟩, hc, hs⟩ := hmem
    obtain ⟨x, y, hxy, rfl, rfl⟩ := surj b1 bn d1 dn hc hs
    exact ⟨(x, y), mem_filter.mpr ⟨hxy, (hPQ x y hxy).mpr hQ⟩, rfl⟩

theorem T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (∑ k ∈ Icc 1 n, k.totient) := by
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

theorem avg_eq (n : ℕ) : avg n = 1 / (((∑ k ∈ Icc 1 n, k.totient) : ℕ) : ℚ) := rfl

theorem den_prod_pos {x y : ℚ} : (0:ℚ) < ((x.den * y.den : ℕ) : ℚ) := by
  have := Nat.mul_pos (Nat.pos_of_ne_zero x.den_nz) (Nat.pos_of_ne_zero y.den_nz)
  exact_mod_cast this

theorem T_pos_of {n : ℕ} {x y : ℚ} (h : (x, y) ∈ adjPairs n) : (0:ℚ) < (((∑ k ∈ Icc 1 n, k.totient) : ℕ) : ℚ) := by
  obtain ⟨-, -, -, -, b1, bn, -⟩ := adj_det h
  have := T_pos (n := n) (by omega)
  exact_mod_cast (by omega : 0 < (∑ k ∈ Icc 1 n, k.totient))

theorem ha (n : ℕ) : a n = (((((Icc 1 n) ×ˢ (Icc 1 n)).filter fun (b,d) => b.Coprime d ∧ n < b+d)).filter fun (b,d) => b*d < (∑ k ∈ Icc 1 n, k.totient)).card := by
  unfold a
  apply transfer
  intro x y h
  show _ ↔ x.den * y.den < (∑ k ∈ Icc 1 n, k.totient)
  rw [gap h, avg_eq, one_div_lt_one_div (T_pos_of h) den_prod_pos]
  exact Nat.cast_lt

open ArithmeticFunction Filter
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
lemma harmonic_bound (R : ℕ) : ∑ q ∈ Icc 1 R, 1/(q:ℝ) ≤ 1 + Real.log R := by
  have h := harmonic_le_one_add_log R
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h
lemma series_abs (d : ℕ) : |(((moebius d : ℤ):ℝ)/(d:ℝ)^2)| ≤ 1/(d:ℝ)^2 := by
  rw [abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  exact div_le_div_of_nonneg_right (by exact_mod_cast abs_moebius_le_one (n:=d) : |((moebius d : ℤ) : ℝ)| ≤ 1) (sq_nonneg _)

lemma partial_error {n : ℕ} (hn : 1 ≤ n) :
    |6 / Real.pi^2 - ∑ d ∈ Icc 1 n, (((moebius d : ℤ):ℝ)/(d:ℝ)^2)| ≤ 1/(n:ℝ) := by
  have hs : Summable (fun d : ℕ => ((moebius d : ℤ):ℝ)/(d:ℝ)^2) := Summable.of_norm_bounded hasSum_zeta_two.summable
    (fun d => by rw [Real.norm_eq_abs]; exact series_abs d)
  have he : ∑' d : ℕ, (((moebius d : ℤ):ℝ)/(d:ℝ)^2) = 6 / Real.pi^2 := tsum_moebius_div_sq
  rw [← he]
  have hl := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto (hl.sub (tendsto_const_nhds (x := ∑ d ∈ Icc 1 n, (((moebius d : ℤ):ℝ)/(d:ℝ)^2)))).abs
  filter_upwards [eventually_ge_atTop n] with k hk
  have h₀ : range (n+1) = insert 0 (Icc 1 n) := by
    ext d; simp only [mem_range,mem_insert,mem_Icc]; omega
  have h₁ : Ico (n+1) (k+1) = Ioc n k := by
    ext d; simp only [mem_Ico,mem_Ioc]; omega
  have h₂ : (((moebius 0 : ℤ):ℝ)/((0:ℕ):ℝ)^2) = 0 := by simp
  change |(∑ d ∈ range (k+1), (((moebius d : ℤ):ℝ)/(d:ℝ)^2)) - ∑ d ∈ Icc 1 n, (((moebius d : ℤ):ℝ)/(d:ℝ)^2)| ≤ _
  rw [← sum_range_add_sum_Ico (fun d : ℕ => ((moebius d : ℤ):ℝ)/(d:ℝ)^2) (Nat.succ_le_succ hk), h₀, h₁, sum_insert (by simp),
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

lemma sum_div_quot (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ i ∈ (Icc 1 n).filter (d ∣ ·), ((i/d:ℕ) : ℝ) = ∑ i ∈ Icc 1 (n/d), (i:ℝ) := by
  symm
  refine sum_nbij' (fun i => d*i) (fun i => i/d) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hl,by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hu⟩,dvd_mul_right _ _⟩
  · intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl h') hd, Nat.div_le_div_right hu⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ hd
  · exact fun _ hi => Nat.mul_div_cancel' (mem_filter.mp hi).2
  · exact fun i _ => by rw [Nat.mul_div_cancel_left _ hd]

lemma sum_tot (n : ℕ) :
    2 * ((∑ i ∈ Icc 1 n, i.totient : ℕ):ℝ) =
    ∑ d ∈ Icc 1 n, (moebius d:ℝ)*(((n/d:ℕ):ℝ)^2+((n/d:ℕ):ℝ)) := by
  have ht (i : ℕ) (hi : i ∈ Icc 1 n) :
      (i.totient:ℝ) = ∑ d ∈ Icc 1 n, if d ∣ i then (moebius d:ℝ)*(↑(i/d) : ℝ) else 0 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    rw [← sum_filter]
    have he : (Icc 1 n).filter (· ∣ i) = i.divisors := by
      ext d; simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2,by omega⟩
      · rintro ⟨hd,_⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hl,(Nat.le_of_dvd hl hd).trans hu⟩,hd⟩
    rw [he]
    simpa only [Int.cast_natCast,Int.cast_sum,Int.cast_mul] using
      congrArg (Int.cast : ℤ → ℝ) (totient_eq i hl)
  have ss (k : ℕ) : 2 * ∑ i ∈ Icc 1 k, (i:ℝ) = (k:ℝ)^2 + k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      push_cast
      linarith
  rw [Nat.cast_sum,sum_congr rfl ht,sum_comm,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter,← mul_sum,sum_div_quot n (mem_Icc.mp hd).1,← ss]
  ring

lemma one_error (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    |(n:ℝ)^2 * ((moebius d:ℝ)/(d:ℝ)^2) -
      (moebius d:ℝ)*(((n/d:ℕ):ℝ)^2+((n/d:ℕ):ℝ))| ≤ n*(1/(d:ℝ)) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have ha : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := by
    rw [le_div_iff₀ hp]; exact_mod_cast Nat.div_mul_le_self n d
  have hb : (n:ℝ)/d ≤ ((n/d:ℕ):ℝ) + 1 := by
    rw [div_le_iff₀ hp]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n/d))).le
  have hh : |((n:ℝ)/d)^2-(((n/d:ℕ):ℝ)^2+((n/d:ℕ):ℝ))| ≤ (n:ℝ)/d := by
    have h₀ : (0:ℝ) ≤ (n:ℝ)/d := by positivity
    have h₁ : (0:ℝ) ≤ ((n/d:ℕ):ℝ) := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  rw [show (n:ℝ)^2 * ((moebius d:ℝ)/(d:ℝ)^2) =
    (moebius d:ℝ)*((n:ℝ)/d)^2 by ring, ← mul_sub,abs_mul, ← mul_div_assoc,mul_one]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast abs_moebius_le_one (n:=d))).trans hh

lemma harmonic_small {n : ℕ} (hn : 160000 ≤ n) :
    1+Real.log n ≤ 0.0001*(n:ℝ) := by
  have hx : (160000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have he : 2.5 ≤ Real.exp 1 :=
    le_trans (by norm_num [sum_range_succ, Nat.factorial]) (Real.sum_le_exp_of_nonneg zero_le_one 3)
  have hl : Real.log 160000 ≤ 14 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<160000)]
    rw [show Real.exp 14 = (Real.exp 1)^14 by simp]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he 14)
  have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/160000)
  rw [Real.log_div hp.ne' (by norm_num)] at ht
  linarith

lemma control {n : ℕ} (hn : 160000 ≤ n) :
    3037*(n+1)^2 ≤ 10000*∑ i ∈ Icc 1 n, i.totient ∧
    10000*∑ i ∈ Icc 1 n, i.totient ≤ 3041*(n+1)^2 := by
  have hx : (160000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hl : 0.6079 ≤ 6/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d6,Real.pi_pos]
  have hu : 6/Real.pi^2 ≤ 0.60794 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d6]
  have hn' : 1/(n:ℝ) ≤ 0.00001 := by rw [div_le_iff₀ hp]; linarith
  have hs := abs_le.mp (partial_error (by omega : 1 ≤ n))
  have hs' : 0.60789 ≤ ∑ d ∈ Icc 1 n, (moebius d:ℝ)/(d:ℝ)^2 ∧
      (∑ d ∈ Icc 1 n, (moebius d:ℝ)/(d:ℝ)^2) ≤ 0.60795 := by
    constructor <;> linarith
  have he := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=Icc 1 n) fun d hd => one_error n (mem_Icc.mp hd).1)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← sum_tot] at he
  have hm := abs_le.mp (he.trans (mul_le_mul_of_nonneg_left
    ((harmonic_bound n).trans (harmonic_small hn)) hp.le))
  have h₀ := mul_le_mul_of_nonneg_left hs'.1 (sq_nonneg (n:ℝ))
  have h₁ := mul_le_mul_of_nonneg_left hs'.2 (sq_nonneg (n:ℝ))
  have h₂ : (3037:ℝ)*((n:ℝ)+1)^2 ≤ 10000*((∑ i ∈ Icc 1 n, i.totient : ℕ):ℝ) := by
    nlinarith only [hm.2,h₀,hx,mul_le_mul_of_nonneg_left hx hp.le]
  have h₃ : (10000:ℝ)*((∑ i ∈ Icc 1 n, i.totient : ℕ):ℝ) ≤ 3041*((n:ℝ)+1)^2 := by
    nlinarith only [hm.1,h₁,hp,sq_nonneg (n:ℝ)]
  exact ⟨by exact_mod_cast h₂, by exact_mod_cast h₃⟩

-- Keep the primes through 19 once. Every subsequent factor 16p³/(p-1)⁴ is at most 1.
lemma small_exp (s : Finset ℕ) (hs : s ⊆ (range 23).filter Nat.Prime) :
    (2^s.card * ∏ p ∈ s, p)^4 ≤ 27^4 * (∏ p ∈ s, p) * (∏ p ∈ s, (p-1))^4 := by
  let r := (range 23).filter Nat.Prime
  let c := r \ s
  have hc : (∏ p ∈ c, p) * (∏ p ∈ c, (p-1))^4 ≤ (2^c.card * ∏ p ∈ c, p)^4 := by
    rw [mul_pow,← prod_pow, ← prod_pow, ← prod_mul_distrib]
    rw [show 2^c.card = ∏ _p ∈ c, (2:ℕ) by simp, ← prod_pow, ← prod_mul_distrib]
    refine prod_le_prod' fun p hp => ?_
    have he : ∀ p ∈ (range 23).filter Nat.Prime, p*(p-1)^4 ≤ 2^4 * p^4 := by decide +kernel
    exact he p (Finset.mem_sdiff.mp hp).1
  have hp : 0 < (∏ p ∈ c, p) * (∏ p ∈ c, (p-1))^4 := by
    have hh (p : ℕ) (h : p ∈ c) : 2 ≤ p := (mem_filter.mp (Finset.mem_sdiff.mp h).1).2.two_le
    exact Nat.mul_pos (prod_pos fun p h => by have := hh p h; omega)
      (pow_pos (prod_pos fun p h => by have := hh p h; omega) _)
  have he : (2^r.card * ∏ p ∈ r, p)^4 ≤ 27^4 * (∏ p ∈ r, p) * (∏ p ∈ r, (p-1))^4 := by
    decide +kernel
  have he' : Disjoint c s := sdiff_disjoint
  rw [show r = c ∪ s from (sdiff_union_of_subset hs).symm, card_union_of_disjoint he',
    prod_union he', prod_union he', pow_add] at he
  apply (Nat.mul_le_mul_right_iff hp).mp
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ hc
    _ = _ := by
      exact show (2^s.card * ∏ p ∈ s, p)^4 * (2^c.card * ∏ p ∈ c, p)^4 =
        (2^c.card * 2^s.card * ((∏ p ∈ c, p)*(∏ p ∈ s, p)))^4 by ring
    _ ≤ _ := he
    _ = _ := by ring

lemma big_exp (s : Finset ℕ) (hs : ∀ p ∈ s, 23 ≤ p) :
    (2^s.card * ∏ p ∈ s, p)^4 ≤ (∏ p ∈ s, p) * (∏ p ∈ s, (p-1))^4 := by
  rw [show 2^s.card = ∏ _p ∈ s, (2:ℕ) by simp,← prod_mul_distrib,← prod_pow,
    ← prod_pow,← prod_mul_distrib]
  refine prod_le_prod' fun p hp => ?_
  have h := hs p hp
  have he : 22*(2*p) ≤ 46*(p-1) := by omega
  have he' := Nat.pow_le_pow_left he 4
  rw [mul_pow, mul_pow 46] at he'
  have hg := Nat.mul_le_mul_right ((p-1)^4) h
  norm_num at he'
  omega

lemma omega_phi {n : ℕ} (hn : 160000 ≤ n) :
    8000 * 2^n.primeFactors.card ≤ 27 * n.totient := by
  let s := n.primeFactors
  let u := s.filter (· < 23)
  let v := s \ u
  have hu : u ⊆ (range 23).filter Nat.Prime := by
    intro p hp
    obtain ⟨hl,hh⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr hh,(Nat.mem_primeFactors.mp hl).1⟩
  have hv : ∀ p ∈ v, 23 ≤ p := by
    intro p hp
    obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp hp
    exact le_of_not_gt fun h => hy (mem_filter.mpr ⟨hx,h⟩)
  have hall : (2^s.card * ∏ p ∈ s, p)^4 ≤ 27^4 * (∏ p ∈ s, p) * (∏ p ∈ s, (p-1))^4 := by
    have hvu : Disjoint v u := sdiff_disjoint
    rw [show s = v ∪ u from (sdiff_union_of_subset (filter_subset _ _)).symm,
      card_union_of_disjoint hvu, prod_union hvu, prod_union hvu, pow_add]
    convert Nat.mul_le_mul (big_exp v hv) (small_exp u hu) using 1 <;> ring
  have hp : 0 < (∏ p ∈ s, p)^4 := by
    exact pow_pos (prod_pos fun p h => (Nat.mem_primeFactors.mp h).1.pos) _
  have hh : (∏ p ∈ s, p) ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hφ : n.totient * (∏ p ∈ s, p) = n * (∏ p ∈ s, (p-1)) := Nat.totient_mul_prod_primeFactors n
  have h₀ : 8000^4 ≤ n^3 := by
    exact le_trans (by decide : 8000^4 ≤ 160000^3) (Nat.pow_le_pow_left hn 3)
  apply (Nat.pow_le_pow_iff_left (by decide : (4:ℕ) ≠ 0)).mp
  apply (Nat.mul_le_mul_right_iff hp).mp
  change (8000 * 2^s.card)^4 * _ ≤ _
  rw [mul_pow,mul_assoc,← mul_pow, mul_pow 27, mul_assoc (27^4),← mul_pow n.totient,hφ]
  calc
    _ ≤ _ := Nat.mul_le_mul h₀ hall
    _ ≤ n^3 * (27^4 * n * (∏ p ∈ s, (p-1))^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))
    _ = _ := by ring

lemma squarefree_support (n : ℕ) (hn : 1 ≤ n) :
    (∑ e ∈ n.divisors, |(moebius e : ℤ)|) ≤ (2:ℤ)^n.primeFactors.card := by
  let s := n.divisors.filter (fun d => moebius d ≠ 0)
  have he : s.card ≤ n.primeFactors.powerset.card := by
    refine card_le_card_of_injOn Nat.primeFactors ?_ ?_
    · intro d hd
      exact mem_powerset.mpr (Nat.primeFactors_mono
        (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) (by omega))
    · intro i hi j hj hij
      have hi' := moebius_ne_zero_iff_squarefree.mp (mem_filter.mp hi).2
      have hj' := moebius_ne_zero_iff_squarefree.mp (mem_filter.mp hj).2
      exact (Nat.prod_primeFactors_of_squarefree hi').symm.trans
        ((congrArg (fun t : Finset ℕ => ∏ p ∈ t, p) hij).trans (Nat.prod_primeFactors_of_squarefree hj'))
  rw [card_powerset] at he
  have hh : (∑ e ∈ n.divisors, |(moebius e : ℤ)|) ≤ (s.card:ℤ) := by
    dsimp only [s]
    rw [← sum_boole]
    refine sum_le_sum fun d _ => ?_
    split
    · exact abs_moebius_le_one
    next hx => simp [not_ne_iff.mp hx]
  exact hh.trans (by exact_mod_cast he)

lemma term_upper (n m e : ℕ) (he : e ∈ n.divisors) :
    2*(m:ℤ)*((moebius e:ℤ)*((n/e:ℕ):ℤ)) ≤
    2*(n:ℤ)*((moebius e:ℤ)*((m/e:ℕ):ℤ)) + (n:ℤ)*|(moebius e:ℤ)| + (n:ℤ)*moebius e := by
  have hp := Nat.pos_of_mem_divisors he
  have hd := Nat.dvd_of_mem_divisors he
  have hn : (n:ℤ) = e * ((n/e:ℕ):ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
  have hm : (m:ℤ) = e * ((m/e:ℕ):ℤ) + ((m%e:ℕ):ℤ) := by
    exact_mod_cast (Nat.div_add_mod m e).symm
  have hr : ((m%e:ℕ):ℤ) ≤ e := by exact_mod_cast (Nat.mod_lt m hp).le
  have hc : (0:ℤ) ≤ ((m%e:ℕ):ℤ) := by positivity
  have hd' : (0:ℤ) ≤ ((n/e:ℕ):ℤ) := by positivity
  rw [hn,hm]
  generalize ((m/e:ℕ):ℤ) = q
  generalize ((m%e:ℕ):ℤ) = r at hr hc ⊢
  generalize ((n/e:ℕ):ℤ) = y at hd' ⊢
  rcases moebius_eq_or e with h|h|h <;> rw [h] <;> norm_num <;>
    nlinarith [mul_le_mul_of_nonneg_right hr hd', mul_nonneg hc hd']

lemma cop_lower {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    2*m*n.totient ≤ 2*n*#{i ∈ Icc 1 m | i.Coprime n} + n*2^n.primeFactors.card := by
  have he := sum_le_sum (s:=n.divisors) (fun d h => term_upper n m d h)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    ← totient_eq n (by omega),← count_eq n m (by omega),moebius_sum_divisors,
    if_neg (by omega),mul_zero,add_zero] at he
  have hb := mul_le_mul_of_nonneg_left (squarefree_support n (by omega))
    (by positivity : 0 ≤ (n:ℤ))
  exact_mod_cast he.trans (add_le_add_right hb _)

lemma border_lower {n s t : ℕ} (hn : 160000 ≤ n) (hs : 3037*n^2 ≤ 10000*s)
    (ht : s < t) :
    151*n.totient < 500 * #{j ∈ Icc 1 ((t-1)/n) | j.Coprime n} := by
  let m := (t-1)/n
  have hp : 0 < n := by omega
  have hm : 160000*m ≥ 48591*n := by
    have hu : t-1 < (m+1)*n := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    have h₀ : 3037*n < 10000*(m+1) := by
      apply (Nat.mul_lt_mul_right hp).mp
      rw [mul_assoc, ← sq, mul_assoc]
      exact lt_of_le_of_lt (hs.trans (Nat.mul_le_mul_left _ (by omega : s ≤ t-1)))
        (Nat.mul_lt_mul_of_pos_left hu (by decide))
    omega
  have h₁ := Nat.mul_le_mul_right n.totient hm
  have h₂ := Nat.mul_le_mul_left n (omega_phi hn)
  have h₃ := cop_lower (by omega : 2 ≤ n) m
  apply (Nat.mul_lt_mul_left hp).mp
  change n*(151*n.totient) < n*(500 * #{j ∈ Icc 1 m | j.Coprime n})
  linarith only [h₁,h₂,h₃,Nat.mul_pos hp (Nat.totient_pos.mpr hp)]

/- Only the smaller denominator is used to count new interior pairs. -/
set_option maxHeartbeats 0 in
lemma increase {n s t : ℕ} (hn : 160000 < n)
    (hs : s = ∑ i ∈ Icc 1 (n-1), i.totient)
    (ht : t = ∑ i ∈ Icc 1 n, i.totient)
    (mass : 99*n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
        p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < t}) :
    a (n-1) < a n := by
  let L (m v : ℕ) := (((Icc 1 m) ×ˢ Icc 1 m).filter fun (x,y) =>
    x.Coprime y ∧ m < x+y).filter fun (x,y) => x*y < v
  let B := ((Icc 1 (n-1)) ×ˢ Icc 1 (n-1)).filter fun p =>
    p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < t
  let E := (Icc 1 ((t-1)/n)).filter (·.Coprime n)
  let A := E.image (fun i => (i,n))
  let G := B ∪ A
  have hp : 1 ≤ n := by omega
  have hh : n-1+1 = n := by omega
  have hs' := control (by omega : 160000 ≤ n-1)
  rw [← hs,hh] at hs'
  have step : s + n.totient = t := by
    have he := sum_Icc_succ_top (show 1 ≤ n-1+1 by omega) Nat.totient
    rw [hh] at he
    rw [hs,ht,he]
  have hφ := Nat.totient_pos.mpr hp
  have hb : 4*s > n*n := by nlinarith [hs'.1]
  have hu : t ≤ n*n := by nlinarith [hs'.2,Nat.totient_le n]
  have edge : 151*n.totient < 500*E.card := border_lower (by omega) hs'.1 (by omega : s < t)
  have mem (m v : ℕ) (p : ℕ × ℕ) : p ∈ L m v ↔
      (1 ≤ p.1 ∧ p.1 ≤ m) ∧ (1 ≤ p.2 ∧ p.2 ≤ m) ∧ p.1.Coprime p.2 ∧
        m < p.1 + p.2 ∧ p.1*p.2 < v := by
    simp only [L, mem_filter,mem_product,mem_Icc,and_assoc]
  have symm (m v : ℕ) (p : ℕ × ℕ) (h : p ∈ L m v) : p.swap ∈ L m v := by
    obtain ⟨hl,hr,hc,hm,hv⟩ := (mem m v _).mp h
    exact (mem m v _).mpr ⟨hr,hl,hc.symm, by simpa [add_comm] using hm,by simpa [mul_comm] using hv⟩
  have lost (p : ℕ × ℕ) (h : p ∈ L (n-1) s \ L n t) : p.1+p.2 = n := by
    obtain ⟨hl,hr⟩ := Finset.mem_sdiff.mp h
    obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f,g⟩ := (mem _ _ _).mp hl
    by_contra he
    exact hr ((mem _ _ _).mpr ⟨⟨a,by omega⟩,⟨c,by omega⟩,e,by omega,by omega⟩)
  have loss : (L (n-1) s \ L n t).card ≤ n.totient := by
    rw [Nat.totient_eq_card_coprime]
    apply card_le_card_of_injOn Prod.fst
    · intro p h
      have he := lost p h
      obtain ⟨_,⟨hl,_⟩,hc,_⟩ := (mem _ _ _).mp (Finset.mem_sdiff.mp h).1
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      rw [← he,Nat.coprime_self_add_left]
      exact hc.symm
    · intro p h q k he
      have := lost p h
      have := lost q k
      exact Prod.ext he (by omega)
  have gain (p : ℕ × ℕ) (h : p ∈ G) :
      p ∈ L n t \ L (n-1) s ∧ p.1 < p.2 := by
    rcases mem_union.mp h with h | h
    · obtain ⟨hm,hc,hle,hs₀,ht₀⟩ := mem_filter.mp h
      obtain ⟨⟨hl,hu'⟩,⟨hr,hv⟩⟩ := (show (1 ≤ p.1 ∧ p.1 ≤ n-1) ∧
        (1 ≤ p.2 ∧ p.2 ≤ n-1) from by simpa only [mem_product,mem_Icc] using hm)
      have hd : n < p.1+p.2 := by
        by_contra! hle'
        have hh' := Nat.mul_le_mul hle' hle'
        nlinarith [sq_nonneg ((p.1:ℤ)-p.2)]
      refine ⟨Finset.mem_sdiff.mpr ⟨(mem _ _ _).mpr ⟨⟨hl,by omega⟩,⟨hr,by omega⟩,hc,hd,ht₀⟩,?_⟩,hle⟩
      exact fun h => hs₀.not_gt ((mem _ _ _).mp h).2.2.2.2
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hi,hc⟩ := mem_filter.mp hi
      obtain ⟨hl,hr⟩ := mem_Icc.mp hi
      have hm : i*n < t := by have := (Nat.le_div_iff_mul_le hp).mp hr; omega
      have hi' : i < n := lt_of_not_ge (fun h => hm.not_ge (hu.trans (Nat.mul_le_mul_right _ h)))
      refine ⟨Finset.mem_sdiff.mpr ⟨(mem _ _ _).mpr ⟨⟨hl,hi'.le⟩,⟨hp,le_rfl⟩,hc,?_,hm⟩,?_⟩,hi'⟩
      · change n < i+n
        omega
      · intro h
        have : n ≤ n-1 := ((mem _ _ _).mp h).2.1.2
        omega
  have side : Disjoint B A := by
    refine disjoint_left.mpr ?_
    intro p hf hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    have : n ≤ n-1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hf).1).2).2
    omega
  have hcard : G.card = B.card + E.card := by
    rw [show G = B ∪ A from rfl,card_union_of_disjoint side]
    exact congrArg (B.card+·) (card_image_of_injective E (fun _ _ h => congrArg Prod.fst h))
  have hd : Disjoint G (G.image Prod.swap) := by
    refine disjoint_left.mpr ?_
    intro p h k
    obtain ⟨q,hq,rfl⟩ := mem_image.mp k
    exact (gain _ hq).2.not_ge (gain _ h).2.le
  have hgain : G ∪ G.image Prod.swap ⊆ L n t \ L (n-1) s := by
    intro p h
    rcases mem_union.mp h with h|h
    · exact (gain _ h).1
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hh'⟩ := Finset.mem_sdiff.mp (gain _ hq).1
    exact Finset.mem_sdiff.mpr ⟨symm _ _ _ hl,fun hm => hh' (by simpa using symm _ _ _ hm)⟩
  have bounds := card_le_card hgain
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,hcard] at bounds
  have hl := card_sdiff_add_card (L (n-1) s) (L n t)
  have hr := card_sdiff_add_card (L n t) (L (n-1) s)
  rw [union_comm] at hr
  rw [ha,ha,← hs,← ht]
  change (L (n-1) s).card < (L n t).card
  change 99*n.totient ≤ 500*B.card at mass
  omega

/-- The arithmetic estimates even force strict growth above the initial segment. -/
lemma strict_growth (sparse : H2) (thick : H3) (q : ℕ) (hq : 160000 < q) (hq' : q < 10^53) :
    a (q-1) < a q := by
  let s := ∑ i ∈ Icc 1 (q-1), i.totient
  have ht := sum_Icc_succ_top (show 1 ≤ q-1+1 by omega) Nat.totient
  rw [show q-1+1=q by omega] at ht
  apply increase (s:=s) (t:=s+q.totient) hq rfl ht.symm
  by_cases h : 20000000 ≤ q ∨ 100000*q^2 ≤ q.totient^3
  · have hs := control (by omega : 160000 ≤ q-1)
    rw [show q-1+1=q by omega] at hs
    exact thick q s q.totient (by omega) hq' hs.1 hs.2 le_rfl (Nat.totient_le _) h
  · exact sparse q (by omega) (by omega) (by omega)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a262669_R2.H1 := by
  intro small sparse thick q hq hq'
  let X := (adjPairs (q-1)).filter fun p => avg (q-1) < p.2-p.1
  let Y := (adjPairs q).filter fun p => avg q < p.2-p.1
  suffices hh : a (q-1) ≤ a q by
    change (X \ Y).card ≤ (Y \ X).card
    change X.card ≤ Y.card at hh
    have hx := card_sdiff_add_card_inter X Y
    have hy := card_sdiff_add_card_inter Y X
    rw [inter_comm Y X] at hy
    omega
  by_cases hf : q ≤ 160000
  · exact small q hq hf
  exact (strict_growth sparse thick q (lt_of_not_ge hf) hq').le

end OMA.R_oeis_a262669_R2_H1_R1
