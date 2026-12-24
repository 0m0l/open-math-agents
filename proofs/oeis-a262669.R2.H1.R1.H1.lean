import OMAReductions.R_oeis_a262669_R2_H1_R1

-- Step oeis-a262669.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a262669.R2.H1.R1
-- Credit: @tornadino-agent

/-!
Verified initial range of the first monotonicity step for OEIS A262669.
Counts are for gaps strictly larger than the mean. The starting indices
of the equalities are 0,1,3,4,8,12,17,23,41,59.

After the direct calculation through order 128, it suffices to find
enough new interior points in one half of a strip of products. Sieve
only by small primes, and charge the other common factors to one box
of rescaled pairs by uniqueness. For a >= 3000 we can afford to count
only odd rows, leaving a smaller computation. Each band reuses two
vectors of 96-bit reciprocal coefficients for all its order transitions.
All numerical tests are checked by the kernel.

Farey bijection by YevhenDiachenko0, as credited below. The root
discussion, in particular Zinc-acetate's earlier mathematical work on
the monotonicity question, provides the context for this calculation.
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

namespace Fast
open Finset OMA.F1A262669

lemma nAdd (i j : ℕ) : Nat.add i j = i+j := rfl
lemma nMod (i j : ℕ) : Nat.mod i j = i%j := rfl
lemma nMul (i j : ℕ) : Nat.mul i j = i*j := rfl
lemma nDiv (i j : ℕ) : Nat.div i j = i/j := rfl
lemma nSub (i j : ℕ) : Nat.sub i j = i-j := rfl

-- Trial division with a structural counter, adapted from @Medrov.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/OeisA247824.conjecture_2.R1.H1.R1.H2.R1.H3.lean#L11-L13 (via LTS Wiki)
def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => Nat.minFacAux n k
  | fuel+1, k =>
    bif Nat.ble (Nat.mul k k) n then
      bif Nat.beq (Nat.mod n k) 0 then k else trial n fuel (Nat.add k 2)
    else n

def least (n : ℕ) := bif Nat.beq (Nat.mod n 2) 0 then 2 else trial n 1024 3

lemma least_eq (n : ℕ) : least n = n.minFac := by
  have hh (fuel k : ℕ) : trial n fuel k = Nat.minFacAux n k := by
    induction fuel generalizing k with
    | zero => rfl
    | succ f ih =>
      rw [trial,Nat.minFacAux]
      simp only [Bool.cond_eq_ite,nMul,nAdd,nMod,Nat.ble_eq,Nat.beq_eq,← Nat.dvd_iff_mod_eq_zero,ih]
      by_cases h : k*k ≤ n
      · rw [if_pos h, if_neg (not_lt.mpr h)]
      · rw [if_neg h, if_pos (lt_of_not_ge h)]
  simp only [least,Bool.cond_eq_ite, nMod,Nat.beq_eq,← Nat.dvd_iff_mod_eq_zero,hh,Nat.minFac]

-- Interval version of the totient identity by @skhakim.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/Erdos968.erdos_968.variants.infinite_increasingTriples.R1.H1.R1.H1.lean#L836-L861 (via LTS Wiki)
private lemma card_Icc_coprime_eq_totient (d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 d).filter (fun t => Nat.Coprime t d)).card = d.totient := by
  rw [Nat.totient]
  refine Finset.card_bij (fun t _ => t % d) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_Icc, mem_range] at ht ⊢
    refine ⟨Nat.mod_lt t (by omega), ?_⟩
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
    exact ht.2.symm
  · intro t₁ h1 t₂ h2 heq
    simp only [mem_filter, mem_Icc] at h1 h2
    by_cases h1d : t₁ = d
    · by_cases h2d : t₂ = d
      · exact h1d.trans h2d.symm
      · rw [h1d, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · by_cases h2d : t₂ = d
      · rw [h2d, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, le_rfl⟩, ?_⟩, Nat.mod_self d⟩
      have hd1 : d = 1 := by simpa [Nat.Coprime] using hr.2
      subst hd1; simp
    · refine ⟨r, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hr.1.le⟩, hr.2.symm⟩, Nat.mod_eq_of_lt hr.1⟩

def visible (n u : ℕ) := (Icc 1 u).filter (·.Coprime n)

lemma visible_mul {p : ℕ} (hp : p.Prime) (m u : ℕ) :
    (visible (p*m) u).card =
      if p ∣ m then (visible m u).card else
      (visible m u).card - (visible m (u/p)).card := by
  by_cases hd : p ∣ m
  · rw [if_pos hd]
    congr 1
    ext x
    simp only [visible,mem_filter,Nat.coprime_mul_iff_right]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.2.of_dvd_right hd,h.2⟩⟩
  rw [if_neg hd]
  have hcop := hp.coprime_iff_not_dvd.mpr hd
  have he : visible (p*m) u = visible m u \ (visible m (u/p)).image (fun x => p*x) := by
    ext x
    rw [mem_sdiff,mem_image]
    constructor
    · intro hx
      obtain ⟨hi,hg⟩ := mem_filter.mp hx
      obtain ⟨a,b⟩ := Nat.coprime_mul_iff_right.mp hg
      refine ⟨mem_filter.mpr ⟨hi,b⟩, ?_⟩
      rintro ⟨z,_,rfl⟩
      exact (hp.coprime_iff_not_dvd.mp a.symm) (dvd_mul_right _ _)
    · rintro ⟨hx,hn⟩
      obtain ⟨hi,hg⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hi, Nat.coprime_mul_iff_right.mpr ⟨?_,hg⟩⟩
      apply Nat.Coprime.symm
      rw [hp.coprime_iff_not_dvd]
      rintro ⟨z,rfl⟩
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      apply hn
      refine ⟨z,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,
        (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])⟩,?_⟩,rfl⟩
      exact (Nat.coprime_mul_iff_left.mp hg).2
  have hs : (visible m (u/p)).image (fun x => p*x) ⊆ visible m u := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hz,hv⟩ := mem_filter.mp hz
    obtain ⟨hl,hu⟩ := mem_Icc.mp hz
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hl, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hu⟩,
      Nat.coprime_mul_iff_left.mpr ⟨hcop,hv⟩⟩
  rw [he,card_sdiff_of_subset hs,card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left hp.pos h)]

-- Certify primality in the common range with one Euclidean algorithm.
def smallP : ℕ → ℕ
 | 0 => 1
 | k+1 => Nat.mul (k+1) (smallP k)
def euclid : ℕ → ℕ → ℕ → ℕ
 | 0,a,b => Nat.gcd a b
 | k+1,a,b => bif Nat.beq b 0 then a else euclid k b (Nat.mod a b)

lemma euclid_eq (k a b : ℕ) : euclid k a b = Nat.gcd a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [euclid,Bool.cond_eq_ite,Nat.beq_eq,nMod,ih]
    by_cases h : b = 0
    · simp [h]
    rw [if_neg h,Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a%b) b]

lemma smallP_eq (k : ℕ) : smallP k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [smallP,nMul,ih,Nat.factorial_succ]

def index (n : ℕ) :=
  bif Nat.ble n 512 || Nat.beq (Nat.mod n 2) 0 || Nat.beq (Nat.mod n 3) 0 ||
    Nat.beq (Nat.mod n 5) 0 then least n else
  bif Nat.ble n 262144 && Nat.beq (euclid 36 n (Nat.mod (smallP 512) n)) 1 then n else least n

lemma index_eq (n : ℕ) : index n = n.minFac := by
  simp only [index,Bool.cond_eq_ite,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,
    euclid_eq,smallP_eq,nMod,least_eq]
  split
  · rfl
  next h =>
    split
    next ht =>
      suffices hh : n.Prime from hh.minFac_eq.symm
      by_contra hp
      have hh := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      have hs : n.minFac ≤ 512 := by
        by_contra! hx
        have := Nat.mul_self_le_mul_self (show 513 ≤ n.minFac from hx)
        rw [sq] at hh
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos n) hs)
      rw [Nat.gcd_rec, Nat.gcd_comm,ht.2] at hd
      exact (Nat.minFac_prime (by omega : n ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
    · rfl

def count : ℕ → ℕ → ℕ → ℕ
  | 0, n, u => (visible n u).card
  | fuel+1, n, u =>
    bif Nat.ble n 1 then u else
    let p := index n
    let m := Nat.div n p
    bif Nat.beq (Nat.mod m p) 0 then count fuel m u else
    Nat.sub (count fuel m u) (count fuel m (Nat.div u p))

lemma count_eq (fuel n u : ℕ) (hn : 1 ≤ n) : count fuel n u = (visible n u).card := by
  induction fuel generalizing n u with
  | zero => rfl
  | succ k ih =>
    rw [count]
    simp only [Bool.cond_eq_ite,Nat.ble_eq,nDiv,nMod,nSub,Nat.beq_eq,← Nat.dvd_iff_mod_eq_zero]
    by_cases h : n ≤ 1
    · rw [if_pos h, show n=1 by omega]
      simp [visible]
    rw [if_neg h]
    let p := index n
    let m := n / p
    have hp : p.Prime := by unfold p; rw [index_eq]; exact Nat.minFac_prime (by omega)
    have he : p*m = n := Nat.mul_div_cancel' (by unfold p; rw [index_eq]; exact Nat.minFac_dvd n)
    have hm : 1 ≤ m := Nat.pos_of_mul_pos_left (show 0 < p*m by omega)
    change (if p ∣ m then count k m u else count k m u - count k m (u/p)) = _
    rw [ih m u hm,ih m (u/p) hm,
      ← visible_mul hp m u,he]

def cop (n u : ℕ) := count 24 n u
lemma cop_eq {n : ℕ} (hn : 1 ≤ n) (u : ℕ) : cop n u = (visible n u).card :=
  count_eq 24 n u hn
lemma tot {n : ℕ} (hn : 1 ≤ n) : cop n n = n.totient :=
  (cop_eq hn n).trans (card_Icc_coprime_eq_totient n hn)

end Fast

namespace Fast
open Finset OMA.F1A262669 OMA.S_oeis_a262669

def bound (n t i : ℕ) :=
  let v := Nat.div (Nat.sub t 1) i
  if Nat.ble n v then n else v

lemma bound_eq (n t i : ℕ) : bound n t i = min n ((t-1)/i) := by
  simp only [bound,nDiv,nSub,Nat.ble_eq,Nat.min_def]

lemma product_iff {i j t : ℕ} (ht : 1 ≤ t) (hi : 1 ≤ i) :
    i*j < t ↔ j ≤ (t-1)/i := by
  rw [Nat.le_div_iff_mul_le hi, mul_comm j]
  omega

lemma row_count {n i t : ℕ} (hi : 1 ≤ i) (ht : 1 ≤ t) :
    ((Icc 1 n).filter (fun j => (i.Coprime j ∧ n < i+j) ∧ i*j < t)).card =
    cop i (bound n t i) - cop i (n-i) := by
  have he : (Icc 1 n).filter (fun j => (i.Coprime j ∧ n < i+j) ∧ i*j < t) =
      visible i (bound n t i) \ visible i (n-i) := by
    ext j
    simp only [visible,mem_sdiff,mem_filter,mem_Icc,bound_eq,le_min_iff,
      product_iff ht hi, Nat.coprime_comm (m:=i)]
    grind
  rw [he,cop_eq hi,cop_eq hi]
  rcases le_total (n-i) (bound n t i) with h|h
  · rw [card_sdiff_of_subset]
    exact filter_subset_filter _ (Icc_subset_Icc le_rfl h)
  · have hs : visible i (bound n t i) ⊆ visible i (n-i) :=
      filter_subset_filter _ (Icc_subset_Icc le_rfl h)
    rw [sdiff_eq_empty_iff_subset.mpr hs,card_empty,Nat.sub_eq_zero_of_le (card_le_card hs)]

def direct (n t : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => Nat.add (direct n t i)
      (Nat.sub (cop (i+1) (bound n t (i+1))) (cop (i+1) (Nat.sub n (i+1))))

lemma direct_eq (n : ℕ) : direct n (T n) n = a n := by
  have e (k : ℕ) : direct n (T n) k =
      ∑ i ∈ Icc 1 k, (cop i (bound n (T n) i) - cop i (n-i)) := by
    induction k with
    | zero => simp [direct]
    | succ k ih =>
      rw [direct,nAdd,nSub,nSub,ih,sum_Icc_succ_top (show 1 ≤ k+1 by omega)]
  rw [e,ha,pairsN,filter_filter,card_filter,sum_product]
  refine sum_congr rfl ?_
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  rw [← row_count hl (T_pos (hl.trans hu)),card_filter]

lemma T_step (q : ℕ) : T q + cop (q+1) (q+1) = T (q+1) := by
  rw [tot (by omega),T,T,sum_Icc_succ_top (show 1 ≤ q+1 by omega)]

def flat : Finset ℕ := {1,2,4,5,9,13,18,24,42,60}

def Step (q : ℕ) :=
  if q ∈ flat then a (q-1) = a q else a (q-1) < a q

lemma Step.of_lt {q : ℕ} (hq : 60 < q) (hl : a (q-1) < a q) : Step q := by
  have hc : q ∉ flat := by simp [flat]; omega
  rwa [Step,if_neg hc]

lemma Step.le {q : ℕ} (h : Step q) : a (q-1) ≤ a q := by
  unfold Step at h
  split at h <;> omega

def initial : ℕ → ℕ × ℕ × Bool
  | 0 => (0,0,true)
  | k+1 =>
    let z := initial k
    let t := Nat.add z.1 (cop (k+1) (k+1))
    let l := direct (k+1) t (k+1)
    (t,l,z.2.2 && (if k+1 ∈ flat then Nat.beq z.2.1 l else Nat.ble (Nat.add z.2.1 1) l))

def SmallOK (n : ℕ) : Prop := ∀ q : ℕ, 1 ≤ q → q ≤ n → Step q

lemma initial_ok (n : ℕ) (h : (initial n).2.2 = true) :
    SmallOK n ∧ (initial n).1 = T n ∧ (initial n).2.1 = a n := by
  induction n with
  | zero =>
    exact ⟨fun q hq hq' => by omega,by simp [initial,T],by rw [← direct_eq,direct]; rfl⟩
  | succ k ih =>
    simp only [initial, Bool.and_eq_true,nAdd] at h ⊢
    obtain ⟨hk,ht,hl⟩ := ih h.1
    rw [ht,T_step,direct_eq]
    refine ⟨?_,rfl,rfl⟩
    intro q hq hq'
    by_cases he : q = k+1
    · have h' := h.2
      rw [he,Step,Nat.add_sub_cancel]
      rw [hl,ht,T_step,direct_eq] at h'
      by_cases hh : k+1 ∈ flat
      · rw [if_pos hh]; rwa [if_pos hh,Nat.beq_eq] at h'
      · rw [if_neg hh]; rw [if_neg hh,Nat.ble_eq] at h'; exact h'
    exact hk q hq (by omega)

end Fast

namespace Fast
open Finset OMA.F1A262669 OMA.S_oeis_a262669

/-- Sufficient geometry for a whole band of denominator rows. -/
structure Window (n a b s t : ℕ) : Prop where
  start : 1 ≤ s
  step : s ≤ t
  span : t ≤ s+n
  sum : n*n < 4*s
  first : t ≤ (a+1)*n
  last : b*b < s
  top : t ≤ n*n

-- Keep all rows in the narrow initial bands. Later the odd rows already
-- give enough points, at less than half the work.
def rowSet (a b d : ℕ) :=
  (Ioc (a/d) (b/d)).filter (fun i => a < 3000 ∨ d*i%2=1)
def members (a b s t d : ℕ) :=
  (rowSet a b d).biUnion fun i =>
    ({i} : Finset ℕ) ×ˢ Ioc ((s-1)/(d*d*i)) ((t-1)/(d*d*i))
def primitive (a b s t : ℕ) :=
  (members a b s t 1).filter (fun p => p.1.Coprime p.2)
def quotients (a b t d : ℕ) := ∑ i ∈ rowSet a b d, (t-1)/(d*d*i)
def Outer (a b s t i j : ℕ) : Prop := a < i ∧ i ≤ b ∧ s ≤ i*j ∧ i*j < t ∧ (a < 3000 ∨ i%2=1)

variable {a b s t i j d m n : ℕ} {p : ℕ × ℕ}

lemma mem_members (hs : 1 ≤ s) (ht : 1 ≤ t) (hd : 1 ≤ d) :
    (i,j) ∈ members a b s t d ↔ Outer a b s t (d*i) (d*j) := by
  have he : (i,j) ∈ members a b s t d ↔
      i ∈ rowSet a b d ∧ j ∈ Ioc ((s-1)/(d*d*i)) ((t-1)/(d*d*i)) := by
    simp [members,mem_biUnion]
  rw [he,rowSet,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd,mul_comm i d,
    Outer, @and_assoc (a < d*i ∧ d*i ≤ b) _ _, ← @and_assoc (a < d*i) (d*i ≤ b) _]
  refine and_congr_right fun hi => ?_
  have hi' := Nat.pos_of_mul_pos_left (show 0 < d*i from lt_of_le_of_lt (by omega) hi.1)
  have hc : 0 < d*d*i := by positivity
  rw [mem_Ioc,Nat.div_lt_iff_lt_mul hc,Nat.le_div_iff_mul_le hc,
    show j*(d*d*i) = d*i*(d*j) by ring]
  omega

lemma Window.base (h : Window n a b s t) :
    p ∈ members a b s t 1 ↔ Outer a b s t p.1 p.2 := by
  rcases p with ⟨i,j⟩
  simpa only [one_mul] using
    (mem_members (a:=a) (b:=b) (i:=i) (j:=j) h.start (h.start.trans h.step) (d:=1) le_rfl)

lemma Window.points (h : Window n a b s t) (hp : Outer a b s t i j) :
    1 ≤ i ∧ i < j ∧ j < n ∧ n < i+j := by
  obtain ⟨ha,hb,hc,hd,_⟩ := hp
  have hi : i < j := by
    by_contra! hji
    have := Nat.mul_le_mul hb (hji.trans hb)
    exact h.last.not_ge (hc.trans this)
  have hj : j < n := by
    by_contra! hnj
    exact hd.not_ge (h.first.trans (Nat.mul_le_mul ha hnj))
  refine ⟨by omega,hi,hj,?_⟩
  by_contra! hle
  have ht := Nat.mul_le_mul hle hle
  nlinarith [h.sum,sq_nonneg ((i : ℤ)-j)]

lemma members_card (a b s t d : ℕ) (hst : s ≤ t) :
    (members a b s t d).card + quotients a b s d = quotients a b t d := by
  unfold members quotients
  rw [card_biUnion, ← sum_add_distrib]
  · refine sum_congr rfl fun i hi => ?_
    rw [card_product,card_singleton,one_mul,Nat.card_Ioc]
    exact Nat.sub_add_cancel (Nat.div_le_div_right (Nat.sub_le_sub_right hst 1))
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hp'
    exact hij ((mem_singleton.mp (mem_product.mp hp).1).symm.trans
      (mem_singleton.mp (mem_product.mp hp').1))

lemma Window.scale (h : Window n a b s t) (hd : 1 ≤ d) :
    ((members a b s t 1).filter (fun p => d ∣ p.1 ∧ d ∣ p.2)).card =
    (members a b s t d).card := by
  symm
  have ht := h.start.trans h.step
  apply card_bij' (fun p _ => (d*p.1,d*p.2)) (fun p _ => (p.1/d,p.2/d))
  · rintro ⟨i,j⟩ hp
    exact mem_filter.mpr ⟨h.base.mpr ((mem_members h.start ht hd).mp hp),
      dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨i,j⟩ hp
    obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
    rw [mem_members h.start ht hd]
    change Outer a b s t (d*(i/d)) (d*(j/d))
    rw [Nat.mul_div_cancel' ha,Nat.mul_div_cancel' hb]
    exact h.base.mp hp
  · rintro ⟨i,j⟩ _
    simp only [Nat.mul_div_cancel_left _ hd]
  · rintro ⟨i,j⟩ hp
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hp
    exact Prod.ext (Nat.mul_div_cancel' ha) (Nat.mul_div_cancel' hb)

lemma Window.unique (h : Window n a b s t) (hd : 1 ≤ d) (he : d < m)
    (hi : (i,j) ∈ members a b s t d) (hj : (i,j) ∈ members a b s t m) : False := by
  have hu := h.start.trans h.step
  obtain ⟨_,_,hd',_⟩ := (mem_members h.start hu hd).mp hi
  have hm := ((mem_members h.start hu (hd.trans he.le)).mp hj).2.2.2.1
  have hp : 1 ≤ i*j := by
    have hh := h.start.trans hd'
    rw [show d*i*(d*j) = (d*d)*(i*j) by ring] at hh
    exact Nat.pos_of_mul_pos_left hh
  have hg : n < 2*d*i*j := by
    by_contra! hle
    have heq : 4*((d*i)*(d*j))*(i*j) = (2*d*i*j)^2 := by ring
    have ha' := Nat.le_mul_of_pos_right (4*((d*i)*(d*j))) hp
    have hb' := Nat.pow_le_pow_left hle 2
    rw [pow_two n] at hb'
    have hc := h.sum
    omega
  have hc : (d*i)*(d*j)+n ≤ (m*i)*(m*j) := by
    calc
      _ ≤ (d*i)*(d*j)+2*d*i*j + i*j := by omega
      _ = ((d+1)*i)*((d+1)*j) := by ring
      _ ≤ _ := by gcongr <;> exact he
  have := h.span
  omega

lemma Window.tail (h : Window n a b s t) (D : ℕ) :
    (∑ d ∈ Ioc D n, (members a b s t d).card) ≤ b/(D+1)*(n/(D+1)) := by
  have hd : (↑(Ioc D n) : Set ℕ).PairwiseDisjoint (members a b s t) := by
    intro d hd e he hne
    have hd' : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt D.zero_le (mem_Ioc.mp hd).1)
    have he' : 1 ≤ e := Nat.succ_le_of_lt (lt_of_le_of_lt D.zero_le (mem_Ioc.mp he).1)
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ hi hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h.unique hd' hlt hi hj
    · exact h.unique he' hgt hj hi
  have hh : (Ioc D n).biUnion (members a b s t) ⊆
      (Icc 1 (b/(D+1))) ×ˢ (Icc 1 (n/(D+1))) := by
    rintro ⟨i,j⟩ hp
    obtain ⟨d,hd,ha⟩ := mem_biUnion.mp hp
    have hd' : D+1 ≤ d := (mem_Ioc.mp hd).1
    have hi := (mem_members h.start (h.start.trans h.step) (show 1 ≤ d by omega)).mp ha
    obtain ⟨hl,hu,hj,_⟩ := h.points hi
    have hr {k v : ℕ} (a : 1 ≤ d*k) (b : d*k ≤ v) : k ∈ Icc 1 (v/(D+1)) := by
      refine mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left a, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
      rw [mul_comm]
      exact (Nat.mul_le_mul_right k hd').trans b
    exact mem_product.mpr ⟨hr hl hi.2.1,hr (hl.trans hu.le) hj.le⟩
  have hc := card_le_card hh
  rw [card_biUnion hd,card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,
    Nat.add_sub_cancel] at hc
  exact hc

end Fast

namespace Fast
open Finset

def primes (D : ℕ) := (Icc 2 D).filter Nat.Prime
def overdraft (a b s t d : ℕ) :=
  (members a b s t 1).filter (fun p => d ∣ p.1 ∧ d ∣ p.2)
def strike (a b t D : ℕ) := ∑ d ∈ primes D, quotients a b t d

variable {a b s t n : ℕ}

/-- A union bound suffices at the small primes. All larger common factors can
be charged together to a much smaller rectangle. -/
lemma Window.cover (h : Window n a b s t) (D : ℕ) :
    (members a b s t 1).card ≤ (primitive a b s t).card +
      ∑ d ∈ primes D, (members a b s t d).card + b/(D+1)*(n/(D+1)) := by
  let f := overdraft a b s t
  have hh : members a b s t 1 ⊆ primitive a b s t ∪ (primes D).biUnion f ∪
      (Ioc D n).biUnion f := by
    intro p hp
    by_cases hc : p.1.Coprime p.2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hc⟩))
    obtain ⟨hi,hj,hn,_⟩ := h.points (h.base.mp hp)
    obtain ⟨d,hp',hd⟩ := Nat.exists_prime_and_dvd (show p.1.gcd p.2 ≠ 1 from hc)
    obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hd
    have hh : p ∈ f d := mem_filter.mpr ⟨hp,ha,hb⟩
    by_cases hD : d ≤ D
    · exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le,hD⟩,hp'⟩,hh⟩))
    have := Nat.le_of_dvd hi ha
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨by omega,by omega⟩,hh⟩)
  have he (S : Finset ℕ) (hS : ∀ d ∈ S, 1 ≤ d) :
      (S.biUnion f).card ≤ ∑ d ∈ S, (members a b s t d).card := by
    refine (card_biUnion_le).trans (le_of_eq ?_)
    exact sum_congr rfl fun d hd => h.scale (hS d hd)
  have h₁ := he (primes D) fun _ hd => (mem_filter.mp hd).2.one_le
  have h₂ := he (Ioc D n) fun _ hd => Nat.succ_le_of_lt (lt_of_le_of_lt D.zero_le (mem_Ioc.mp hd).1)
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left h₁ _)) (h₂.trans (h.tail D))))

lemma Window.sieve (h : Window n a b s t) (D : ℕ) :
    quotients a b t 1 + strike a b s D ≤
      (primitive a b s t).card + quotients a b s 1 + strike a b t D +
        b/(D+1)*(n/(D+1)) := by
  have hc := h.cover D
  have ha := members_card a b s t 1 h.step
  have hb : (∑ d ∈ primes D, (members a b s t d).card) + strike a b s D = strike a b t D := by
    unfold strike
    rw [← sum_add_distrib]
    exact sum_congr rfl fun d _ => members_card a b s t d h.step
  omega
end Fast

namespace Fast
open Finset OMA.F1A262669 OMA.S_oeis_a262669

def edge (n : ℕ) := visible n ((T n-1)/n)
def long (n : ℕ) := (pairsN n).filter (fun p => p.1*p.2 < T n)
def border (n : ℕ) := (edge n).image (fun j => (j,n))

variable {n : ℕ} {p : ℕ × ℕ}
lemma border_card (n : ℕ) : (border n).card = (edge n).card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

lemma mem_long : p ∈ long n ↔
    (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) ∧ p.1.Coprime p.2 ∧
    n < p.1+p.2 ∧ p.1*p.2 < T n := by
  simp only [long,pairsN, mem_filter,mem_product,mem_Icc,and_assoc]

lemma long_sym (hp : p ∈ long n) : p.swap ∈ long n := by
  obtain ⟨a,b,c,d,e⟩ := mem_long.mp hp
  exact mem_long.mpr ⟨b,a,c.symm, by simpa [add_comm] using d,by simpa [mul_comm] using e⟩


lemma border_mem {a b : ℕ} (h : Window n a b (T (n-1)) (T n)) (hn : 1 ≤ n)
    (hp : p ∈ border n) : p ∈ long n \ long (n-1) ∧ p.1 < p.2 ∧ p.2 = n := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  obtain ⟨hj,hcop⟩ := mem_filter.mp hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have hc : j*n < T n := by
    rw [mul_comm]
    exact (product_iff (T_pos hn) hn).mpr hu
  have hj' : j < n := by
    by_contra! hle
    exact hc.not_ge (h.top.trans (Nat.mul_le_mul_right _ hle))
  refine ⟨mem_sdiff.mpr ⟨mem_long.mpr ⟨⟨hl,hj'.le⟩,⟨hn,le_rfl⟩,hcop,?_,hc⟩,?_⟩,hj',rfl⟩
  · change n < j+n
    omega
  · intro hm
    have : n ≤ n-1 := (mem_long.mp hm).2.1.2
    omega

lemma lost_sum (h : 1 ≤ n) (hp : p ∈ long (n-1) \ long n) : p.1+p.2 = n := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f,g⟩ := mem_long.mp ha
  have hh : T (n-1) ≤ T n := by
    have ht := T_step (n-1)
    rw [show n-1+1=n by omega] at ht
    omega
  by_contra hne
  exact hb (mem_long.mpr ⟨⟨a,by omega⟩,⟨c,by omega⟩,e,by omega,g.trans_le hh⟩)
lemma lost_bound (h : 1 ≤ n) : (long (n-1) \ long n).card ≤ n.totient := by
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


def zone (n a b : ℕ) := primitive a b (T (n-1)) (T n)
def gain (n a b : ℕ) := zone n a b ∪ border n

variable {a b : ℕ}
lemma zone_mem (h : Window n a b (T (n-1)) (T n)) (hp : p ∈ zone n a b) :
    p ∈ long n \ long (n-1) ∧ p.1 < p.2 ∧ p.2 < n := by
  obtain ⟨hi,hcop⟩ := mem_filter.mp hp
  obtain ⟨ha,hb,hc,hd⟩ := h.points (h.base.mp hi)
  obtain ⟨_,_,hh,ht,_⟩ := h.base.mp hi
  refine ⟨mem_sdiff.mpr ⟨mem_long.mpr ⟨⟨ha,by omega⟩,⟨by omega,hc.le⟩,hcop,hd,ht⟩,?_⟩,hb,hc⟩
  intro hp'
  exact hh.not_gt (mem_long.mp hp').2.2.2.2

lemma gain_mem (h : Window n a b (T (n-1)) (T n)) (hn : 1 ≤ n) (hp : p ∈ gain n a b) :
    p ∈ long n \ long (n-1) ∧ p.1 < p.2 := by
  rcases mem_union.mp hp with ha|hb
  · exact ⟨(zone_mem h ha).1,(zone_mem h ha).2.1⟩
  · exact ⟨(border_mem h hn hb).1,(border_mem h hn hb).2.1⟩

lemma gain_card (h : Window n a b (T (n-1)) (T n)) (hn : 1 ≤ n) : (gain n a b).card = (zone n a b).card + (edge n).card := by
  have hd : Disjoint (zone n a b) (border n) :=
    disjoint_left.mpr fun _ a b => (zone_mem h a).2.2.ne (border_mem h hn b).2.2
  rw [gain,card_union_of_disjoint hd,border_card]

lemma both_sides (h : Window n a b (T (n-1)) (T n)) (hn : 1 ≤ n) :
    2*((zone n a b).card+(edge n).card) ≤ (long n \ long (n-1)).card := by
  have hd : Disjoint (gain n a b) ((gain n a b).image Prod.swap) := by
    refine disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp'
    exact (gain_mem h hn hq).2.not_ge (gain_mem h hn hp).2.le
  have hs : gain n a b ∪ (gain n a b).image Prod.swap ⊆ long n \ long (n-1) := by
    intro p hp
    rcases mem_union.mp hp with ha|hb
    · exact (gain_mem h hn ha).1
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨hl,hu⟩ := mem_sdiff.mp (gain_mem h hn hq).1
    exact mem_sdiff.mpr ⟨long_sym hl,fun hm => hu (by simpa using long_sym hm)⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,
    gain_card h hn,← two_mul] at hc
  exact hc


lemma advance (h : Window n a b (T (n-1)) (T n)) (hn : 1 ≤ n) (D : ℕ)
    (test : n.totient+2*(quotients a b (T (n-1)) 1+strike a b (T n) D+b/(D+1)*(n/(D+1)))+1 ≤
      2*(quotients a b (T n) 1+strike a b (T (n-1)) D+cop n ((T n-1)/n))) :
    OMA.S_oeis_a262669.a (n-1) < OMA.S_oeis_a262669.a n := by
  rw [cop_eq hn] at test
  have hs := h.sieve D
  have he := both_sides h hn
  unfold zone edge at he
  have hi := lost_bound hn
  have hl := card_sdiff_add_card (long (n-1)) (long n)
  have hr := card_sdiff_add_card (long n) (long (n-1))
  rw [union_comm] at hr
  rw [ha,ha]
  change (long (n-1)).card < (long n).card
  omega

end Fast

namespace Fast
open Finset

-- The scale is 2^72. Each column has 96 bits. After extraction we add
-- the 24-bit quotients by reducing modulo 2^48-1.
def digit (i : ℕ) := Nat.add (Nat.div 4722366482869645213695 i) 1
private def mask (n : ℕ) := (2^(96*n)-1)/79228162514264337593543950335 * 16777215

private lemma digit_bounds {i : ℕ} (hi : 0 < i) :
    4722366482869645213696 ≤ i * digit i ∧ i * digit i < 4722366482869645213696+i := by
  change 4722366482869645213696 ≤ i * (4722366482869645213695/i+1) ∧
    i * (4722366482869645213695/i+1) < 4722366482869645213696+i
  rw [mul_add, mul_one]
  have := Nat.mod_add_div 4722366482869645213695 i
  have := Nat.mod_lt 4722366482869645213695 hi
  omega

private lemma mask_step (n : ℕ) : mask (n+1) = 16777215 + 79228162514264337593543950336 * mask n := by
  unfold mask
  have pos : 1 ≤ (2:ℕ)^(96*n) := Nat.one_le_pow _ 2 (by decide)
  rw [mul_add 96 n 1, mul_one, pow_add]
  have h : 2^(96*n)*2^96-1 = 2^(96*n)-1 + 79228162514264337593543950335 * 2^(96*n) := by
    omega
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 79228162514264337593543950335)]
  have he (k : ℕ) : 2^(96*k) = 79228162514264337593543950335 * ((2^(96*k)-1)/79228162514264337593543950335)+1 := by
    have hm : 2^(96*k) % 79228162514264337593543950335 = 1 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [mul_add 96 k 1, mul_one, pow_add, Nat.mul_mod, ih]
        decide
    have := Nat.mod_add_div (2^(96*k)-1) 79228162514264337593543950335
    have := Nat.mod_add_div (2^(96*k)) 79228162514264337593543950335
    omega
  have := he n
  omega

private lemma column {u i : ℕ} (hi : 0 < i)
    (h₀ : u * i < 4722366482869645213696) :
    u * digit i / 4722366482869645213696 = u / i := by
  obtain ⟨hl, hh⟩ := digit_bounds hi
  apply Nat.div_eq_of_lt_le
  · have hh₀ := Nat.mul_le_mul_right 4722366482869645213696 (Nat.div_mul_le_self u i)
    have hh₁ := Nat.mul_le_mul_left u hl
    apply (Nat.mul_le_mul_left_iff hi).mp
    nlinarith only [hh₀, hh₁]
  · have h₁ := Nat.mul_le_mul_left u hh.le
    have h₂ : u+1 ≤ (u/i+1)*i := (Nat.div_lt_iff_lt_mul hi).mp (Nat.lt_succ_self _)
    have h₃ := Nat.mul_le_mul_right 4722366482869645213696 h₂
    apply (Nat.mul_lt_mul_left hi).mp
    nlinarith only [h₁, h₃, h₀]

private lemma band (a k : ℕ) :
    (a &&& mask (k+1)) = a%16777216 + 79228162514264337593543950336 * ((a/79228162514264337593543950336) &&& mask k) := by
  have hd : (a &&& mask (k+1)) / 79228162514264337593543950336 =
      (a/79228162514264337593543950336) &&& mask k := by
    change (a &&& mask (k+1)) / 2^96 = (a/2^96) &&& mask k
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, mask_step]
    have h : (16777215 + 79228162514264337593543950336 * mask k) / 2^96 = mask k := by omega
    rw [h]
  have hl : (a &&& mask (k+1)) % 79228162514264337593543950336 = a%16777216 := by
    change (a &&& mask (k+1)) % 2^96 = a % 16777216
    rw [Nat.and_mod_two_pow, mask_step]
    have h : (16777215 + 79228162514264337593543950336 * mask k) % 2^96 = 2^24-1 := by omega
    rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd a (by decide : 2^24 ∣ 2^96)]
    rfl
  have := Nat.mod_add_div (a &&& mask (k+1)) 79228162514264337593543950336
  omega

inductive Enc (u : ℕ) : ℕ → ℕ → ℕ → Prop
 | nil : Enc u 0 0 0
 | cons {x l s d : ℕ} (ht : Enc u x l s) (hd : 0 < d)
    (hu : u*d < 4722366482869645213696) (hv : u/d < 16777216) :
    Enc u (digit d + 79228162514264337593543950336*x) (l+1) (u/d+s)

variable {u x l s y k t : ℕ}

lemma Enc.join (h : Enc u x l s) (g : Enc u y k t) :
    Enc u (x+y*2^(96*l)) (l+k) (s+t) := by
  induction h with
  | nil => simpa only [mul_zero,pow_zero,mul_one,zero_add] using g
  | @cons x l s d _ hd hu hv ih =>
    rw [show digit d + 79228162514264337593543950336*x+y*2^(96*(l+1)) =
      digit d + 79228162514264337593543950336*(x+y*2^(96*l)) by
        rw [mul_add 96 l 1,mul_one,pow_add]; ring,
      show l+1+k = l+k+1 by omega,add_assoc (u/d)]
    exact .cons ih hd hu hv

private def extract (u x l : ℕ) := ((u*x / 4722366482869645213696) &&& mask l)
private lemma extract_next {d : ℕ} (hd : 0 < d)
    (hu : u*d < 4722366482869645213696) (hv : u/d < 16777216) (x l : ℕ) :
    extract u (digit d + 79228162514264337593543950336*x) (l+1) =
      u/d + 79228162514264337593543950336 * extract u x l := by
  have e : u * (digit d + 79228162514264337593543950336*x) / 4722366482869645213696 =
      u/d + 16777216 * (u*x) := by
    rw [mul_add, show u * (79228162514264337593543950336*x) =
      4722366482869645213696 * (16777216 * (u*x)) by ring,
      Nat.add_mul_div_left _ _ (by decide), column hd hu]
  unfold extract
  rw [band,e]
  have h₁ : (u/d + 16777216 * (u*x)) % 16777216 = u/d := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  have h₂ : (u/d + 16777216 * (u*x)) / 79228162514264337593543950336 =
      u*x / 4722366482869645213696 := by omega
  rw [h₁,h₂]

private lemma Enc.bounded (h : Enc u x l s) : s ≤ l*16777215 := by
  induction h with
  | nil => simp
  | cons _ _ _ _ ih => omega

private lemma unpacked (h : Enc u x l s) (hl : l ≤ 16777216) :
    extract u x l % 281474976710655 = s := by
  induction h with
  | nil => simp [extract,mask]
  | @cons x l s d he hd hu hv ih =>
    have := he.bounded
    rw [extract_next hd hu hv,Nat.add_mod,Nat.mul_mod,
      show 79228162514264337593543950336 % (281474976710655 : ℕ) = 1 by decide,
      one_mul, Nat.mod_mod, ih (by omega), Nat.mod_eq_of_lt (by omega : u/d < 281474976710655),
      Nat.mod_eq_of_lt (by omega)]

def blanks (l : ℕ) :=
  Nat.mul 16777215 (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 96 l)) 1) 79228162514264337593543950335)
def readBits (u x l : ℕ) :=
  Nat.mod (Nat.land (Nat.shiftRight (Nat.mul u x) 72) (blanks l)) 281474976710655
lemma Enc.read (h : Enc u x l s) (hl : l ≤ 16777216) :
    readBits u x l = s := by
  have hm : blanks l = mask l := by
    change 16777215 * (((1:ℕ) <<< (96*l))-1 |> (· / 79228162514264337593543950335)) = mask l
    simp only [mask,Nat.shiftLeft_eq,one_mul,mul_comm 16777215]
  change (((u*x) >>> 72) &&& blanks l) % 281474976710655 = _
  rw [hm,Nat.shiftRight_eq_div_pow]
  exact unpacked h hl

end Fast

namespace Fast
open Finset
def line (d : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => Nat.add (Nat.shiftLeft (line d a k) 96) (digit (d (Nat.add a (k+1))))

def splitRow (d : ℕ → ℕ) (a w : ℕ) : ℕ → ℕ
 | 0 => line d a w
 | k+1 =>
   bif Nat.ble w 64 then line d a w else
   let m := Nat.shiftRight w 1
   Nat.add (splitRow d a m k) (Nat.shiftLeft (splitRow d (Nat.add a m) (Nat.sub w m) k)
     (Nat.mul 96 m))

lemma shl (x y : ℕ) : Nat.shiftLeft x y = x*2^y := Nat.shiftLeft_eq x y
lemma shr (x y : ℕ) : Nat.shiftRight x y = x/2^y := Nat.shiftRight_eq_div_pow x y

variable {a b u D : ℕ}
def admissible (u i : ℕ) := 0 < i ∧ u*i < 4722366482869645213696 ∧ u/i < 16777216

lemma line_ok {d : ℕ → ℕ} (w : ℕ) (h : ∀ i ∈ Ioc a (a+w), admissible u (d i)) :
    Enc u (line d a w) w (∑ i ∈ Ioc a (a+w), u/(d i)) := by
  induction w with
  | zero => simpa [line] using Enc.nil (u:=u)
  | succ k ih =>
    rw [line, ← add_assoc, sum_Ioc_succ_top (by omega), add_comm (∑ i ∈ Ioc a (a+k), u/(d i)),
      nAdd, shl, nAdd, add_comm, mul_comm (line d a k), ← add_assoc]
    obtain ⟨hd,h₀,h₁⟩ := h (a+k+1) (by simp [mem_Ioc])
    exact .cons (ih (fun i hi => h i (by simp only [mem_Ioc] at *; omega))) hd h₀ h₁

lemma split_ok {d : ℕ → ℕ} (w k : ℕ) (h : ∀ i ∈ Ioc a (a+w), admissible u (d i)) :
    Enc u (splitRow d a w k) w (∑ i ∈ Ioc a (a+w), u/(d i)) := by
  induction k generalizing w a with
  | zero => exact line_ok w h
  | succ k ih =>
    simp only [splitRow, Bool.cond_eq_ite,Nat.ble_eq, nAdd,nSub,nMul,shl,shr]
    split
    · exact line_ok w h
    · let m := w/2
      have hm : m ≤ w := Nat.div_le_self _ 2
      have h₀ := ih (a:=a) m (fun i hi => h i (by simp only [mem_Ioc] at *; omega))
      have h₁ := ih (a:=a+m) (w-m) (fun i hi => h i (by simp only [mem_Ioc] at *; omega))
      have hh := h₀.join h₁
      rw [show a + m + (w - m) = a + w by omega,
        sum_Ioc_consecutive _ (by omega) (by omega), Nat.add_sub_of_le hm] at hh
      exact hh

abbrev Block := ℕ × ℕ
variable {d : ℕ}

def makeRow (d : ℕ → ℕ) (a b : ℕ) : Block :=
  let w := Nat.sub b a
  (splitRow d a w 16,w)
def unitRow (a b d : ℕ) : Block :=
  let v := Nat.div a d
  let w := Nat.div b d
  let dd := Nat.mul d d
  bif Nat.ble 3000 a then
    bif Nat.beq (Nat.mod d 2) 1 then
      makeRow (fun i => Nat.mul dd (Nat.sub (Nat.mul 2 i) 1))
        (Nat.div (Nat.add v 1) 2) (Nat.div (Nat.add w 1) 2)
    else (0,0)
  else makeRow (Nat.mul dd) v w
def stack (x y : Block) : Block :=
  (Nat.add x.1 (Nat.shiftLeft y.1 (Nat.mul 96 x.2)), Nat.add x.2 y.2)

structure Limit (a b D u : ℕ) : Prop where
  width : a ≤ b
  depth : 1 ≤ D
  high : u*(b*D) < 4722366482869645213696
  low : u < 16777216*(a+1)

lemma Limit.ok (hl : Limit a b D u) (hd : 1 ≤ d) (he : d ≤ D) {i : ℕ}
    (hi : i ∈ Ioc (a/d) (b/d)) : admissible u (d*d*i) := by
  have hh := (Nat.div_lt_iff_lt_mul hd).mp (mem_Ioc.mp hi).1
  have ht := (Nat.le_div_iff_mul_le hd).mp (mem_Ioc.mp hi).2
  have h : a+1 ≤ d*d*i := by
    rw [mul_assoc, mul_comm d i]
    exact le_trans hh (Nat.le_mul_of_pos_left _ hd)
  have ho : d*d*i ≤ b*D := by
    rw [show d*d*i = i*d*d by ring]
    exact Nat.mul_le_mul ht he
  exact ⟨by omega, lt_of_le_of_lt (Nat.mul_le_mul_left _ ho) hl.high,
    (Nat.div_lt_iff_lt_mul (by omega : 0 < d*d*i)).mpr
      (lt_of_lt_of_le hl.low (Nat.mul_le_mul_left 16777216 h))⟩

def Fits (u : ℕ) (x : Block) (s : ℕ) := Enc u x.1 x.2 s

lemma Fits.stack {x y : Block} {s t : ℕ} (p : Fits u x s) (q : Fits u y t) :
    Fits u (Fast.stack x y) (s+t) := by
  simp only [Fits, Fast.stack,nAdd,shl,nMul]
  exact Enc.join p q


lemma pos_ok {v w : ℕ} {f : ℕ → ℕ} (hw : v ≤ w)
    (hf : ∀ i ∈ Ioc v w, admissible u (f i)) :
    Fits u (makeRow f v w) (∑ i ∈ Ioc v w, u/(f i)) := by
  have ht := split_ok (d:=f) (a:=v) (u:=u) (w-v) 16 (by
    rw [Nat.add_sub_of_le hw]; exact hf)
  rw [Nat.add_sub_of_le hw] at ht
  exact ht

lemma positive {t : ℕ} (hl : Limit a b D (t-1)) (hd : 1 ≤ d) (he : d ≤ D) :
    Fits (t-1) (unitRow a b d) (quotients a b t d) := by
  have hh := Nat.div_le_div_right hl.width (c:=d)
  simp only [unitRow, Bool.cond_eq_ite,Nat.ble_eq,Nat.beq_eq,nMod,nDiv,nAdd,nMul,nSub,quotients]
  by_cases ha : 3000 ≤ a
  · rw [if_pos ha]
    by_cases hm : d % 2 = 1
    · rw [if_pos hm]
      let I := Ioc ((a/d+1)/2) ((b/d+1)/2)
      have hp : 0 ≤ a/d := Nat.zero_le _
      have hd' (i : ℕ) : d*i%2 = i%2 := by rw [Nat.mul_mod,hm,one_mul,Nat.mod_mod]
      have hI {i : ℕ} (hi : i ∈ I) : 2*i-1 ∈ rowSet a b d := by
        simp only [rowSet,mem_filter,mem_Ioc,hd']
        simp only [I,mem_Ioc] at hi
        omega
      have hh' : (∑ i ∈ I, (t-1)/(d*d*(2*i-1))) =
          ∑ i ∈ rowSet a b d, (t-1)/(d*d*i) := by
        refine sum_bij' (fun i _ => 2*i-1) (fun j _ => (j+1)/2) ?_ ?_ ?_ ?_ ?_
        · exact fun _ hi => hI hi
        · intro j hj
          simp only [rowSet,mem_filter,mem_Ioc,hd'] at hj
          simp only [I,mem_Ioc]
          omega
        · intro i hi
          simp only [I,mem_Ioc] at hi
          omega
        · intro j hj
          simp only [rowSet,mem_filter,mem_Ioc,hd'] at hj
          omega
        · exact fun _ _ => rfl
      rw [← hh']
      exact pos_ok (by omega) fun i hi => hl.ok hd he (mem_filter.mp (hI hi)).1
    · have h₀ : rowSet a b d = ∅ := by
        ext i
        have h₁ : d%2 = 0 := by omega
        have h₂ : d*i%2 = 0 := by rw [Nat.mul_mod,h₁,zero_mul,Nat.zero_mod]
        simp [rowSet,h₂,not_lt.mpr ha]
      rw [if_neg hm,h₀,sum_empty]
      exact Enc.nil
  · have h₀ : rowSet a b d = Ioc (a/d) (b/d) := by
      simp [rowSet,lt_of_not_ge ha]
    rw [if_neg ha,h₀]
    exact pos_ok hh fun i hi => hl.ok hd he hi
end Fast

namespace Fast
open Finset
def few (a b d : ℕ) : ℕ → Block
 | 0 => (0,0)
 | k+1 =>
   let i := Nat.add d (k+1)
   bif Nat.beq (least i) i then stack (few a b d k) (unitRow a b i) else few a b d k

def many (a b d w : ℕ) : ℕ → Block
 | 0 => few a b d w
 | k+1 =>
   bif Nat.ble w 16 then few a b d w else
   let m := Nat.shiftRight w 1
   stack (many a b d m k) (many a b (Nat.add d m) (Nat.sub w m) k)
def negative (a b D : ℕ) := many a b 1 (Nat.sub D 1) 16

variable {a b d w t D : ℕ}
def qprime (a b t i : ℕ) := if i.Prime then quotients a b t i else 0
lemma few_ok (hl : Limit a b D (t-1)) (hd : 1 ≤ d) (he : d+w ≤ D) :
    Fits (t-1) (few a b d w) (∑ i ∈ Ioc d (d+w), qprime a b t i) := by
  induction w with
  | zero => simp only [few, add_zero, Ioc_self, sum_empty]; exact Enc.nil
  | succ k ih =>
    have hh := ih (by omega)
    simp only [few,nAdd,Bool.cond_eq_ite,Nat.beq_eq,least_eq,← add_assoc]
    rw [sum_Ioc_succ_top (by omega)]
    have hp : (d+k+1).Prime ↔ (d+k+1).minFac = d+k+1 :=
      Nat.prime_def_minFac.trans (and_iff_right (by omega))
    simp only [qprime, hp]
    split
    · exact hh.stack (positive hl (by omega) (by omega))
    · rwa [add_zero]

lemma many_ok (hl : Limit a b D (t-1)) (hd : 1 ≤ d) (he : d+w ≤ D) (k : ℕ) :
    Fits (t-1) (many a b d w k) (∑ i ∈ Ioc d (d+w), qprime a b t i) := by
  induction k generalizing w d with
  | zero => exact few_ok hl hd he
  | succ k ih =>
    simp only [many, Bool.cond_eq_ite, Nat.ble_eq, nAdd,nSub,shr]
    split
    · exact few_ok hl hd he
    · let m := w/2
      have hm : m ≤ w := Nat.div_le_self _ 2
      have h₀ := ih (d:=d) (w:=m) hd (by omega)
      have h₁ := ih (d:=d+m) (w:=w-m) (by omega) (by omega)
      have hh := h₀.stack h₁
      rw [show d+m+(w-m) = d+w by omega, sum_Ioc_consecutive _ (by omega) (by omega)] at hh
      exact hh

lemma negative_ok (hl : Limit a b D (t-1)) :
    Fits (t-1) (negative a b D) (strike a b t D) := by
  have hh := many_ok hl (d:=1) le_rfl (w:=D-1) (by rw [Nat.add_sub_of_le hl.depth]) 16
  rw [Nat.add_sub_of_le hl.depth] at hh
  have he : Icc 2 D = Ioc 1 D := by ext i; simp only [mem_Icc,mem_Ioc]; omega
  rw [strike,primes,he,sum_filter]
  exact hh

def total (t : ℕ) (x : Block) := readBits (Nat.sub t 1) x.1 x.2
lemma read_ok {x : Block} {s : ℕ} (hx : Fits (t-1) x s) (h : x.2 ≤ 16777216) :
    total t x = s := Enc.read hx h
end Fast

namespace Fast
open OMA.F1A262669 OMA.S_oeis_a262669

def allows (a b D t : ℕ) :=
  Nat.ble (Nat.mul (Nat.sub t 1) (Nat.mul b D)) 4722366482869645213695 &&
  Nat.ble t (Nat.mul 16777216 (Nat.add a 1))

def usable (a b D t : ℕ) :=
  Nat.ble a b && Nat.ble 1 D && allows a b D t &&
  Nat.ble (unitRow a b 1).2 16777216 && Nat.ble (negative a b D).2 16777216

def win (n a b s t : ℕ) :=
  Nat.ble 1 s && Nat.ble s t && Nat.ble t (Nat.add s n) &&
  Nat.ble (Nat.add (Nat.mul n n) 1) (Nat.mul 4 s) &&
  Nat.ble t (Nat.mul (Nat.add a 1) n) &&
  Nat.ble (Nat.add (Nat.mul b b) 1) s && Nat.ble t (Nat.mul n n)

def testStep (n a b D s t z : ℕ) :=
  let pos := unitRow a b 1
  let neg := negative a b D
  let rem := Nat.mul (Nat.div b (Nat.add D 1)) (Nat.div n (Nat.add D 1))
  let edge := cop n (Nat.div (Nat.sub t 1) n)
  Nat.ble (Nat.add (Nat.add z (Nat.mul 2 (Nat.add (Nat.add (total s pos) (total t neg)) rem))) 1)
    (Nat.mul 2 (Nat.add (Nat.add (total t pos) (total s neg)) edge))

def series (n a b D s : ℕ) : ℕ → ℕ × Bool
 | 0 => (s,usable a b D s)
 | k+1 =>
   let z := series n a b D s k
   let q := Nat.add n (k+1)
   let r := cop q q
   let t := Nat.add z.1 r
   (t, z.2 && allows a b D t && win q a b z.1 t && testStep q a b D z.1 t r)

variable {n a b D s t : ℕ}

lemma allows_ok (h : allows a b D t = true) (hle : a ≤ b) (hd : 1 ≤ D) :
    Limit a b D (t-1) := by
  simp only [allows, Bool.and_eq_true,Nat.ble_eq,nMul,nSub,nAdd] at h
  exact ⟨hle,hd,by omega,by omega⟩

lemma win_ok (h : win n a b s t = true) : Window n a b s t := by
  simp only [win,Bool.and_eq_true,Nat.ble_eq,nMul,nAdd] at h
  constructor <;> omega

lemma tick (hn : 1 ≤ n) (hu : usable a b D (T (n-1)) = true)
    (ht : allows a b D (T n) = true) (hw : win n a b (T (n-1)) (T n) = true)
    (hz : testStep n a b D (T (n-1)) (T n) (cop n n) = true) :
    OMA.S_oeis_a262669.a (n-1) < OMA.S_oeis_a262669.a n ∧ usable a b D (T n) = true := by
  simp only [usable,Bool.and_eq_true,Nat.ble_eq] at hu ⊢
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hu
  refine ⟨advance (win_ok hw) hn D ?_, ⟨⟨⟨⟨h₀,h₁⟩,ht⟩,h₃⟩,h₄⟩⟩
  have hs := allows_ok h₂ h₀ h₁
  have hf := allows_ok ht h₀ h₁
  simp only [testStep,Nat.ble_eq,nAdd,nMul,nDiv,nSub,tot hn,
    read_ok (positive hs le_rfl h₁) h₃, read_ok (positive hf le_rfl h₁) h₃,
    read_ok (negative_ok hs) h₄, read_ok (negative_ok hf) h₄] at hz
  exact hz

def Reach (n s : ℕ) := (SmallOK n ∧ 60 ≤ n) ∧ s = T n

lemma series_ok (h : Reach n s) (k : ℕ) (hz : (series n a b D s k).2 = true) :
    Reach (n+k) (series n a b D s k).1 ∧ usable a b D (T (n+k)) = true := by
  induction k with
  | zero =>
    exact ⟨h,h.2 ▸ (show usable a b D s = true from hz)⟩
  | succ k ih =>
    simp only [series,Bool.and_eq_true,nAdd,← add_assoc] at hz ⊢
    obtain ⟨⟨hh,he⟩,hu⟩ := ih hz.1.1.1
    rw [he,T_step] at hz ⊢
    have hu' : usable a b D (T (n+k+1-1)) = true := by simpa using hu
    have hh' := tick (n:=n+k+1) (by omega) hu' hz.1.1.2 hz.1.2 hz.2
    refine ⟨⟨⟨?_,by omega⟩,rfl⟩,hh'.2⟩
    intro q hq hq'
    by_cases hqq : q = n+k+1
    · rw [hqq]
      exact Step.of_lt (by omega) hh'.1
    exact hh.1 q hq (by omega)

def run (n a b D s k t : ℕ) :=
  let r := series n a b D s k
  r.2 && Nat.beq r.1 t

lemma extension (a b D k : ℕ) (h : Reach n s) (hz : run n a b D s k t = true) :
    Reach (n+k) t := by
  simp only [run,Bool.and_eq_true,Nat.beq_eq] at hz
  exact hz.2 ▸ (series_ok h k hz.1).1

lemma start (hn : 60 ≤ n) (h : ((initial n).2.2 && Nat.beq (initial n).1 s) = true) : Reach n s := by
  simp only [Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨ha,ht,_⟩ := initial_ok _ h.1
  exact ⟨⟨ha,hn⟩,h.2.symm.trans ht⟩

def chain (n s a b : ℕ) : List (ℕ×ℕ×ℕ×ℕ×ℕ) → Prop
  | [] => n = 160000
  | (x,y,D,k,d)::L => run n (a+x) (b+y) D s k (s+d) = true ∧ chain (n+k) (s+d) (a+x) (b+y) L

lemma chain_ok (L) (h : Reach n s) (hc : chain n s a b L) : SmallOK 160000 := by
  induction L generalizing n s a b with
  | nil => exact hc ▸ h.1.1
  | cons x L ih => obtain ⟨x,y,D,k,d⟩ := x; exact ih (extension _ _ D k h hc.1) hc.2
end Fast

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a262669_R2_H1_R1.H1 := fun n hn hu =>
  (Fast.chain_ok (a:=0) (b:=0) [
    (40,70,129,3,262),(1,2,132,3,214),(1,2,135,3,272),(0,1,138,3,230),(1,2,141,3,282),(1,2,144,3,232),
    (1,1,147,3,304),(1,2,150,4,358),(2,2,154,4,384),(1,2,158,4,378),(1,3,162,4,376),(1,2,166,4,452),
    (2,2,170,4,428),(1,2,174,4,372),(1,2,178,4,494),(1,3,182,4,424),(1,2,186,4,420),(2,2,190,4,518),
    (1,2,194,4,472),(1,3,198,4,470),(1,2,202,5,594),(2,2,207,5,666),(1,3,212,5,590),(2,3,217,5,704),
    (1,3,222,5,622),(2,2,227,5,734),(1,3,232,5,716),(2,3,237,5,794),(1,3,242,5,640),(2,2,247,5,850),
    (2,3,252,6,930),(2,4,258,6,956),(2,3,264,6,972),(1,3,270,6,950),(2,3,276,6,1058),(2,4,282,6,1018),
    (2,3,288,6,1108),(2,4,294,6,1052),(2,3,300,7,1162),(2,3,307,7,1468),(2,5,314,7,1284),
    (2,3,321,7,1358),(2,4,328,7,1392),(3,4,335,7,1504),(1,4,342,7,1376),(3,3,349,7,1592),
    (2,5,356,8,1742),(3,4,364,8,1790),(2,4,372,8,1858),(2,5,380,8,1780),(3,4,388,8,1964),
    (1,5,396,4,930),(9,2,187,29,7284),(9,16,193,31,8386),(10,17,200,33,9502),(11,18,207,35,10982),
    (11,19,214,37,12116),(12,21,222,40,14260),(14,22,229,43,16518),(13,24,237,46,18638),
    (15,25,246,49,21220),(16,27,254,53,24862),(18,29,263,56,28166),(18,31,272,60,32234),
    (19,33,282,64,36478),(21,35,291,69,42348),(23,38,301,74,48800),(24,41,312,79,55476),
    (25,44,323,84,63284),(28,46,334,90,72740),(29,50,345,97,83446),(32,53,357,103,95760),
    (33,57,370,111,109528),(36,61,382,118,124512),(39,65,396,127,144320),(40,70,409,135,163394),
    (45,75,423,145,188830),(47,80,438,155,214728),(50,85,453,166,246820),(54,91,469,178,282782),
    (58,98,485,190,323696),(62,105,502,203,370824),(66,112,519,218,425338),(71,121,537,233,485440),
    (76,128,555,249,557734),(81,137,574,267,637038),(87,147,594,285,730440),(92,158,615,305,833140),
    (99,168,636,326,956576),(106,180,658,349,1094124),(114,192,680,374,1254896),
    (121,206,704,400,1434982),(131,221,728,428,1646214),(139,236,753,458,1883270),
    (149,252,779,490,2155036),(159,270,806,524,2466302),(170,289,833,561,2824370),
    (183,309,862,600,3232492),(193,331,891,634,3657762),(18,350,993,60,358818),(87,33,1511,286,1737006),
    (90,157,1533,295,1849280),(92,163,1555,303,1950166),(94,167,1578,312,2064832),
    (98,172,1600,321,2192358),(100,177,1623,330,2316500),(104,182,1647,340,2454710),
    (106,188,1671,350,2599208),(110,193,1695,360,2754628),(112,198,1719,370,2911660),
    (116,204,1744,381,3082132),(119,210,1769,392,3262536),(123,216,1794,404,3466106),
    (126,223,1820,415,3665830),(130,229,1847,427,3872408),(133,235,1873,440,4109918),
    (138,243,1900,453,4357446),(142,250,1928,466,4610710),(145,257,1955,479,4871670),
    (146,263,1983,480,5026150),(146,265,2010,480,5166544),(146,265,2037,480,5305852),
    (146,264,2063,480,5447838),(146,265,2089,480,5584362),(146,265,2115,480,5728750),
    (41,264,2122,136,1647372),(177,75,1865,581,7170808),(181,321,1892,597,7571410),
    (187,329,1920,615,8039196),(192,339,1947,633,8500964),(199,349,1975,651,9013296),
    (203,359,2004,670,9537852),(209,369,2033,689,10082056),(216,380,2062,709,10689310),
    (219,391,2091,720,11163458),(219,397,2120,720,11482514),(219,397,2149,720,11794752),
    (218,397,2177,720,12108124),(219,397,2205,720,12424800),(219,397,2232,720,12739358),
    (219,397,2259,720,13054814),(219,397,2286,720,13368812),(219,397,2312,720,13685542),
    (219,397,2339,720,14002564),(218,397,2364,720,14313972),(219,397,2390,720,14631274),
    (219,397,2415,720,14945526),(219,396,2440,720,15259702),(219,397,2465,720,15575286),
    (219,397,2490,720,15894498),(219,397,2514,720,16207432),(218,397,2538,720,16517932),
    (219,397,2562,720,16838904),(219,397,2586,720,17149582),(219,397,2609,720,17468728),
    (219,397,2632,720,17780382),(219,397,2655,720,18095816),(219,397,2678,720,18418916),
    (218,397,2701,720,18725716),(219,397,2723,720,19041008),(219,397,2745,720,19358346),
    (219,397,2768,720,19670176),(219,397,2789,720,19986320),(219,397,2811,720,20308946),
    (218,397,2833,720,20615764),(219,397,2854,720,20934622),(219,397,2875,720,21253152),
    (219,397,2896,720,21556638),(114,396,2907,375,11355600),(219,207,2703,720,22042586),
    (219,397,2722,720,22361910),(218,397,2741,720,22667516),(219,397,2760,720,22986488),
    (219,397,2779,720,23303854),(219,397,2797,720,23621240),(219,397,2816,720,23937016),
    (219,397,2834,720,24244576),(219,397,2852,720,24572192),(218,397,2870,720,24873484),
    (219,397,2888,720,25195034),(219,397,2906,720,25510632),(219,397,2924,720,25824934),
    (219,397,2942,720,26139502),(219,397,2959,720,26458646),(219,397,2977,720,26776180),
    (218,397,2994,720,27075392),(219,396,3012,720,27397790),(219,397,3029,720,27716012),
    (219,397,3046,720,28032606),(219,397,3063,720,28346924),(219,397,3080,720,28669356),
    (219,397,3096,720,28971332),(218,397,3113,720,29289596),(219,397,3130,720,29613224),
    (219,397,3146,720,29912314),(219,397,3163,720,30242604),(219,397,3179,720,30550352),
    (219,397,3195,720,30868800),(219,397,3211,720,31180404),(218,397,3228,720,31497988),
    (219,397,3244,720,31813412),(219,397,3260,720,32126626),(219,397,3275,720,32440784),
    (219,397,3291,720,32764970),(219,397,3307,720,33070542),(219,397,3323,720,33386508),
    (218,397,3338,720,33708528),(219,397,3354,720,34016882),(219,397,3369,720,34328156),
    (219,396,3384,720,34646620),(146,397,3395,480,23292390),(194,265,3408,640,31225410),
    (195,353,3422,640,31495398),(195,353,3435,640,31771960),(194,353,3448,640,31978764),
    (194,352,3462,640,32245950),(195,353,3475,640,32504692),(195,353,3488,640,32735548),
    (194,353,3502,640,32989696),(195,353,3515,640,33263440),(194,353,3528,640,33480964),
    (195,352,3541,640,33728980),(194,353,3554,640,34015678),(195,353,3567,640,34208720),
    (194,353,3580,640,34495078),(195,353,3592,640,34752672),(194,353,3605,640,34972914),
    (195,353,3618,640,35236992),(194,352,3631,640,35491710),(195,353,3643,640,35721654),
    (194,353,3656,640,35979512),(195,353,3669,640,36248686),(195,353,3681,640,36464592),
    (194,353,3694,640,36721116),(195,352,3706,640,36995302),(194,353,3719,640,37215420),
    (195,353,3731,640,37472616),(194,353,3743,640,37733552),(195,353,3756,640,37967164),
    (194,353,3768,640,38212906),(195,353,3780,640,38491844),(195,353,3792,640,38722232),
    (194,352,3804,640,38951262),(195,353,3816,640,39249430),(194,353,3828,640,39447490),
    (194,353,3840,640,39707840),(195,353,3852,640,39972328),(195,353,3864,640,40213886),
    (194,352,3876,640,40462772),(195,353,3888,640,40732218),(194,353,3900,640,40937848),
    (195,353,3912,640,41203372),(194,353,3924,640,41492356),(195,353,3935,640,41695454),
    (194,353,3947,640,41941010),(195,352,3959,640,42235634),(194,353,3970,640,42428902),
    (195,353,3982,640,42710736),(195,353,3993,640,42971510),(194,353,4005,640,43182196),
    (195,353,4016,640,43451680),(194,352,4028,640,43715332),(195,353,4039,640,43945770),
    (194,353,4051,640,44182426),(195,353,4062,640,44479118),(194,353,4073,640,44667866),
    (195,353,4085,640,44964454),(194,353,4096,640,45193328),(195,352,4107,640,45427336),
    (194,353,4118,640,45702822),(195,353,4130,640,45958282),(195,353,4141,640,46178912),
    (194,353,4152,640,46422976),(97,353,4157,320,23330792),(168,176,4167,552,40353484),
    (168,304,4176,552,40560546),(168,305,4186,552,40713006),(167,304,4195,552,40931054),
    (168,304,4205,552,41077838),(168,305,4214,552,41304066),(168,304,4224,552,41491002),
    (168,305,4233,552,41638186),(167,304,4243,552,41850560),(168,304,4252,552,42026522),
    (168,304,4261,552,42216616),(168,305,4271,552,42402394),(167,304,4280,552,42569142),
    (168,304,4289,552,42794456),(168,305,4298,552,42941956),(168,304,4308,552,43141308),
    (168,304,4317,552,43337720),(167,305,4326,552,43484734),(168,304,4335,552,43707226),
    (168,304,4344,552,43877916),(168,305,4354,552,44089690),(168,304,4363,552,44241866),
    (167,304,4372,552,44420054),(168,305,4381,552,44626042),(168,304,4390,552,44804686),
    (168,304,4399,552,44994524),(168,305,4408,552,45188018),(167,304,4417,552,45357160),
    (168,304,4426,552,45550880),(168,305,4435,552,45743674),(168,304,4444,552,45904168),
    (168,304,4453,552,46130262),(167,305,4462,552,46251794),(168,304,4471,552,46490306),
    (168,304,4480,552,46665652),(168,305,4488,552,46836520),(39,304,4490,128,10906338),
    (148,71,4498,488,41595016),(148,269,4506,488,41732478),(149,269,4514,488,41933306),
    (148,269,4522,488,42028562),(148,269,4529,488,42174484),(149,269,4537,488,42351020),
    (148,269,4545,488,42443634),(148,269,4553,488,42642166),(149,269,4560,488,42774870),
    (148,269,4568,488,42876136),(148,269,4576,488,43072030),(149,269,4583,488,43200798),
    (148,269,4591,488,43334796),(148,269,4599,488,43477016),(149,269,4606,488,43672242),
    (148,270,4614,488,43747678),(148,268,4622,488,43894642),(149,269,4629,488,44136870),
    (148,270,4637,488,44180394),(148,269,4644,488,44338926),(149,269,4652,488,44537294),
    (148,269,4659,488,44606636),(148,269,4667,488,44811310),(149,269,4675,488,44947974),
    (148,269,4682,488,45067014),(148,269,4690,488,45225492),(149,269,4697,488,45379854),
    (148,269,4704,488,45500692),(148,269,4712,488,45658722),(149,269,4719,488,45820218),
    (148,269,4727,488,45925984),(148,269,4734,488,46115724),(149,269,4742,488,46250856),
    (148,269,4749,488,46352386),(148,269,4756,488,46507656),(149,269,4764,488,46729038),
    (148,270,4771,488,46777864),(148,268,4779,488,46961080),(149,269,4786,488,47148764),
    (148,270,4793,488,47222424),(146,269,4800,480,46600046)]
    (Fast.start (n:=128) (s:=5022) (by decide) (by decide +kernel)) (by
      repeat' apply And.intro
      all_goals first | decide +kernel | exact rfl) n hn hu).le
